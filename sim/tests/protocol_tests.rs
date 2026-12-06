use qntmportal_sim::consensus::{
    ChainParams, ChainState, ValidationError, DEFAULT_COINBASE_MATURITY,
};
use qntmportal_sim::crypto::{
    pool_anchor_marker_hash, tagged_hash, verify_falcon512, verify_wots, FalconKeyPair,
    LegacyKeyPair, WotsKeyPair, FALCON512_PK_SIZE, FALCON512_SIG_SIZE, WOTS_SIG_SIZE,
};
use qntmportal_sim::golomb::{decode_indices, encode_indices, CodecError};
use qntmportal_sim::merkle::{
    legacy_bag_pool_leaf, merkle_leaf_hash, pool_smt_leaf, MerkleTree, SparseMerkleTree,
};
use qntmportal_sim::pool::{
    build_carrier_funding_tx, client_round2_sign_and_prove, PoolCoordinator, PoolError,
    REALISTIC_STARK_PROOF_BYTES,
};
use qntmportal_sim::types::{
    portal_ext_coinbase_script, Block, Hash32, OutPoint, PortalProofEntry, ScriptPubKey,
    Transaction, TxInput, TxOutput, Witness, MAX_MONEY,
};
use rand_chacha::ChaCha20Rng;
use rand_core::SeedableRng;

const SUBSIDY: u64 = 312_500_000; // 3.125 BTC

fn make_coinbase(
    height: u32,
    outputs: Vec<TxOutput>,
    portal_proofs_commitment: Option<Hash32>,
) -> Transaction {
    let mut cb_outs = outputs;
    if let Some(commit) = portal_proofs_commitment {
        cb_outs.push(TxOutput {
            value: 0,
            script_pubkey: portal_ext_coinbase_script(commit),
        });
    }
    Transaction {
        version: 2,
        inputs: vec![TxInput {
            prevout: OutPoint {
                txid: [0u8; 32],
                vout: u32::MAX,
            },
            script_sig: height.to_le_bytes().to_vec(),
            sequence: u32::MAX,
            witness: Witness::Empty,
        }],
        outputs: cb_outs,
        lock_time: 0,
    }
}

fn make_genesis_outpoint(tag: u8) -> OutPoint {
    OutPoint {
        txid: [tag; 32],
        vout: 0,
    }
}

fn make_legacy_spend(
    prevout: OutPoint,
    spent: &TxOutput,
    key: &LegacyKeyPair,
    outputs: Vec<TxOutput>,
) -> Transaction {
    let mut tx = Transaction {
        version: 2,
        inputs: vec![TxInput {
            prevout,
            script_sig: Vec::new(),
            sequence: 0xffff_fffe,
            witness: Witness::Empty,
        }],
        outputs,
        lock_time: 0,
    };
    let sh = tx.legacy_sighash(0, spent);
    key.sign_legacy_input(&mut tx.inputs[0], spent, &sh);
    tx
}

fn make_wots_spend(
    prevout: OutPoint,
    spent: &TxOutput,
    wots: &WotsKeyPair,
    outputs: Vec<TxOutput>,
) -> Transaction {
    let mut tx = Transaction {
        version: 2,
        inputs: vec![TxInput {
            prevout,
            script_sig: Vec::new(),
            sequence: 0xffff_fffe,
            witness: Witness::Empty,
        }],
        outputs,
        lock_time: 0,
    };
    let sh = tx.pq_sighash(0, std::slice::from_ref(spent));
    let wots_sig = wots.sign(&sh);
    tx.inputs[0].witness = Witness::Op2Wots {
        pub_seed: wots.pub_seed,
        wots_sig,
    };
    tx
}

fn make_falcon_spend(
    rng: &mut ChaCha20Rng,
    prevout: OutPoint,
    spent: &TxOutput,
    falcon: &FalconKeyPair,
    outputs: Vec<TxOutput>,
) -> Transaction {
    let mut tx = Transaction {
        version: 2,
        inputs: vec![TxInput {
            prevout,
            script_sig: Vec::new(),
            sequence: 0xffff_fffe,
            witness: Witness::Empty,
        }],
        outputs,
        lock_time: 0,
    };
    let sh = tx.pq_sighash(0, std::slice::from_ref(spent));
    let sig = falcon.sign(rng, &sh);
    tx.inputs[0].witness = Witness::Op3Falcon {
        pubkey: falcon.pk.clone(),
        sig,
    };
    tx
}

fn assert_apply_softfork_implies_legacy(
    state: &mut ChainState,
    block: &Block,
) -> qntmportal_sim::consensus::BlockSummary {
    // Theorem 4a check: every block accepted by SoftForkValid MUST also pass LegacyValid!
    assert!(
        state.validate_block_legacy(block).is_ok(),
        "SoftForkValid block at height {} failed LegacyValid!",
        block.height
    );
    let (summary, _undo) = state
        .apply_block(block)
        .expect("block should pass softfork validation");
    summary
}

// ============================================================================
// 1. Primitive & Codec Unit Tests
// ============================================================================

#[test]
fn test_golomb_rice_roundtrip_and_canonical_rejection() {
    let epoch_size = 1_000_000u32;

    // Empty, singleton, sparse, dense edge cases
    for indices in [
        vec![],
        vec![0],
        vec![999_999],
        vec![0, 1, 2, 3, 4, 5],
        vec![17, 4_200, 51_000, 190_001, 999_999],
        (0..10_000).map(|i| i * 97 + 3).collect::<Vec<u32>>(),
    ] {
        let enc = encode_indices(&indices, epoch_size).unwrap();
        let dec = decode_indices(&enc, epoch_size).unwrap();
        assert_eq!(dec, indices);
    }

    // Reject unsorted / duplicate indices
    assert_eq!(
        encode_indices(&[5, 5], epoch_size),
        Err(CodecError::UnsortedOrDuplicateIndex)
    );
    assert_eq!(
        encode_indices(&[10, 9], epoch_size),
        Err(CodecError::UnsortedOrDuplicateIndex)
    );
    assert_eq!(
        encode_indices(&[epoch_size], epoch_size),
        Err(CodecError::IndexOutOfRange {
            index: epoch_size,
            epoch_size
        })
    );

    // Reject witness malleability (trailing garbage byte or non-zero padding bits)
    let mut enc = encode_indices(&[12, 500, 10_000], epoch_size).unwrap();
    let mut with_extra = enc.clone();
    with_extra.push(0x00);
    assert_eq!(
        decode_indices(&with_extra, epoch_size),
        Err(CodecError::TrailingBytes)
    );
    // Flip LSB of final byte if there are trailing padding bits
    let orig_last = *enc.last().unwrap();
    if orig_last & 1 == 0 {
        *enc.last_mut().unwrap() |= 1;
        assert!(decode_indices(&enc, epoch_size).is_err());
    }
}

#[test]
fn test_wots_plus_and_falcon512_real_crypto() {
    let mut rng = ChaCha20Rng::seed_from_u64(42);
    let op = make_genesis_outpoint(7);
    let seed = tagged_hash("test-seed", b"alice");
    let msg = tagged_hash("test-msg", b"spend-1");
    let bad_msg = tagged_hash("test-msg", b"spend-2");

    // WOTS+ (w=256, 1,088 B sig + 32 B pub_seed)
    let wots = WotsKeyPair::derive(seed, op);
    let wsig = wots.sign(&msg);
    assert_eq!(wsig.len(), WOTS_SIG_SIZE);
    assert!(verify_wots(&wots.pub_seed, &msg, &wsig, &wots.pk_hash));
    assert!(!verify_wots(&wots.pub_seed, &bad_msg, &wsig, &wots.pk_hash));
    let mut tampered = wsig.clone();
    tampered[500] ^= 0x01;
    assert!(!verify_wots(&wots.pub_seed, &msg, &tampered, &wots.pk_hash));
    let mut bad_seed = wots.pub_seed;
    bad_seed[0] ^= 0x80;
    assert!(!verify_wots(&bad_seed, &msg, &wsig, &wots.pk_hash));

    // FN-DSA-512 / Falcon-512 (897 B pk + 666 B sig)
    let falcon = FalconKeyPair::generate(&mut rng);
    assert_eq!(falcon.pk.len(), FALCON512_PK_SIZE);
    let fsig = falcon.sign(&mut rng, &msg);
    assert_eq!(fsig.len(), FALCON512_SIG_SIZE);
    assert!(verify_falcon512(&falcon.pk, &fsig, &msg, &falcon.pk_hash));
    assert!(!verify_falcon512(&falcon.pk, &fsig, &bad_msg, &falcon.pk_hash));
    let mut bad_fsig = fsig.clone();
    bad_fsig[10] ^= 0xff;
    assert!(!verify_falcon512(&falcon.pk, &bad_fsig, &msg, &falcon.pk_hash));
    let mut bad_pk_hash = falcon.pk_hash;
    bad_pk_hash[31] ^= 0x01;
    assert!(!verify_falcon512(&falcon.pk, &fsig, &msg, &bad_pk_hash));
}

#[test]
fn test_merkle_tree_odd_counts_and_tamper_resistance() {
    for n in [1usize, 2, 3, 5, 17, 64, 100] {
        let leaves: Vec<Hash32> = (0..n)
            .map(|i| merkle_leaf_hash(&(i as u64).to_le_bytes()))
            .collect();
        let tree = MerkleTree::from_leaf_hashes(leaves.clone());
        let root = tree.root();
        for (i, leaf) in leaves.iter().enumerate() {
            let proof = tree.proof(i).unwrap();
            assert!(MerkleTree::verify(leaf, &proof, &root));
            let wrong_leaf = merkle_leaf_hash(b"wrong");
            assert!(!MerkleTree::verify(&wrong_leaf, &proof, &root));
        }
    }
}

// ============================================================================
// 2. Full Multi-Pool Lifecycle & Soft-Fork Invariant Test
// ============================================================================

#[test]
fn test_full_lifecycle_multi_pool_sequence_and_softfork_invariant() {
    let mut rng = ChaCha20Rng::seed_from_u64(2027);

    // Timeline:
    // h=1: h_start (Epoch 0 snapshot)
    // h=2..3: Pool 1 & Pool 2 against Epoch 0 (with dropout, overlap, pre-cutoff spend!)
    // h=4: Epoch 1 snapshot (captures Eve's new UTXO created at h=3!)
    // h=5: Pool 3 against Epoch 1 + cutoff h_cut=5
    // h=6: Post-cutoff! Value Partitioning active; OP_3 Falcon NOT yet active (h_pq_active=7)!
    //      Alice ports into OP_2 early (before final PQ scheme activates).
    // h=7: h_pq_active=7! Falcon-512 (OP_3) activates!
    //      Alice bridges OP_2 -> OP_3; Bob runs same-block Tx_portal + CPFP OP_2 -> OP_3!
    // h=8: Native Falcon-512 PQ Tx (OP_3 -> OP_3)!
    let params = ChainParams {
        h_start: 1,
        epoch_interval: 3,
        h_cut: 5,
        h_pq_active: 7,
        block_subsidy: SUBSIDY,
        coinbase_maturity: DEFAULT_COINBASE_MATURITY,
        ..ChainParams::default()
    };

    let satoshi_key = LegacyKeyPair::from_seed_label("satoshi");
    let alice_key = LegacyKeyPair::from_seed_label("alice");
    let bob_key = LegacyKeyPair::from_seed_label("bob");
    let carol_key = LegacyKeyPair::from_seed_label("carol");
    let dave_key = LegacyKeyPair::from_seed_label("dave");
    let eve_key = LegacyKeyPair::from_seed_label("eve");
    let op_key = LegacyKeyPair::from_seed_label("pool-operator");
    let miner_legacy_key = LegacyKeyPair::from_seed_label("miner-legacy");

    let miner_falcon = FalconKeyPair::generate(&mut rng);
    let alice_falcon = FalconKeyPair::generate(&mut rng);
    let bob_falcon = FalconKeyPair::generate(&mut rng);
    let carol_falcon = FalconKeyPair::generate(&mut rng);

    let satoshi_op = make_genesis_outpoint(1);
    let alice_op = make_genesis_outpoint(2);
    let bob_op = make_genesis_outpoint(3);
    let carol_op = make_genesis_outpoint(4);
    let dave_op = make_genesis_outpoint(5);
    let op_fund_op = make_genesis_outpoint(6);

    let mut state = ChainState::new(
        params.clone(),
        vec![
            (
                satoshi_op,
                TxOutput {
                    value: 5_000_000_000, // 50 BTC P2PK (never commits)
                    script_pubkey: satoshi_key.p2pk_script(),
                },
            ),
            (
                alice_op,
                TxOutput {
                    value: 1_000_000_000, // 10 BTC P2WPKH
                    script_pubkey: alice_key.p2wpkh_script(),
                },
            ),
            (
                bob_op,
                TxOutput {
                    value: 2_000_000_000, // 20 BTC P2TR (exposed x-only key!)
                    script_pubkey: bob_key.p2tr_script(),
                },
            ),
            (
                carol_op,
                TxOutput {
                    value: 500_000_000, // 5 BTC P2PKH
                    script_pubkey: carol_key.p2pkh_script(),
                },
            ),
            (
                dave_op,
                TxOutput {
                    value: 800_000_000, // 8 BTC P2WPKH (commits in Pool 1, then spends pre-cutoff!)
                    script_pubkey: dave_key.p2wpkh_script(),
                },
            ),
            (
                op_fund_op,
                TxOutput {
                    value: 100_000_000, // 1 BTC pool operator fee bank
                    script_pubkey: op_key.p2wpkh_script(),
                },
            ),
        ],
    );

    // Block 1 (`h_start`): activates Phase 1 & takes Epoch 0 snapshot.
    // Also funds a carrier UTXO for Pool 1.
    let op_utxo0 = state.utxos[&op_fund_op].output.clone();
    let carrier1_tx = build_carrier_funding_tx(op_fund_op, &op_utxo0, &op_key, 0, 1_000);
    let carrier1_op = OutPoint {
        txid: carrier1_tx.txid(),
        vout: 0,
    };
    let op_change1_op = OutPoint {
        txid: carrier1_tx.txid(),
        vout: 1,
    };
    let b1 = Block {
        height: 1,
        prev_hash: state.tip_hash,
        transactions: vec![
            make_coinbase(
                1,
                vec![TxOutput {
                    value: SUBSIDY + 1_000,
                    script_pubkey: miner_legacy_key.p2wpkh_script(),
                }],
                None,
            ),
            carrier1_tx,
        ],
        portal_proofs: vec![],
    };
    assert_apply_softfork_implies_legacy(&mut state, &b1);
    assert!(state.epochs.contains_key(&0));
    let ep0 = state.epochs[&0].clone();

    // ---------- Pool 1 (Epoch 0): Alice, Bob, Carol (drops out!), Dave ----------
    let mut pool1 = PoolCoordinator::new(&ep0, params.h_cut);
    let alice_idx = ep0.find_index(&alice_op).unwrap();
    let bob_idx = ep0.find_index(&bob_op).unwrap();
    let carol_idx = ep0.find_index(&carol_op).unwrap();
    let dave_idx = ep0.find_index(&dave_op).unwrap();

    let alice_seed = tagged_hash("wallet-seed", b"alice-2027");
    let bob_seed_1 = tagged_hash("wallet-seed", b"bob-2027-p1");
    let carol_seed = tagged_hash("wallet-seed", b"carol-2027");
    let dave_seed = tagged_hash("wallet-seed", b"dave-2027");

    pool1
        .submit_round1(alice_idx, alice_op, WotsKeyPair::derive(alice_seed, alice_op).pk_hash)
        .unwrap();
    pool1
        .submit_round1(bob_idx, bob_op, WotsKeyPair::derive(bob_seed_1, bob_op).pk_hash)
        .unwrap();
    pool1
        .submit_round1(carol_idx, carol_op, WotsKeyPair::derive(carol_seed, carol_op).pk_hash)
        .unwrap();
    pool1
        .submit_round1(dave_idx, dave_op, WotsKeyPair::derive(dave_seed, dave_op).pk_hash)
        .unwrap();

    let (r_pool1, p1_proofs) = pool1.finalize_round1().unwrap();
    assert_eq!(pool1.round1_count(), 4);

    // Round 2: Alice, Bob, Dave prove locally (Carol DROPS OUT!).
    let (alice_bundle, alice_cp) = client_round2_sign_and_prove(
        &ep0,
        alice_idx,
        &alice_key,
        alice_seed,
        r_pool1,
        p1_proofs[&alice_idx].clone(),
        params.h_cut,
    )
    .unwrap();
    let (bob_bundle_1, bob_cp1) = client_round2_sign_and_prove(
        &ep0,
        bob_idx,
        &bob_key,
        bob_seed_1,
        r_pool1,
        p1_proofs[&bob_idx].clone(),
        params.h_cut,
    )
    .unwrap();
    let (_dave_bundle, dave_cp) = client_round2_sign_and_prove(
        &ep0,
        dave_idx,
        &dave_key,
        dave_seed,
        r_pool1,
        p1_proofs[&dave_idx].clone(),
        params.h_cut,
    )
    .unwrap();

    pool1.submit_round2(alice_cp).unwrap();
    pool1.submit_round2(bob_cp1).unwrap();
    pool1.submit_round2(dave_cp).unwrap();
    assert_eq!(pool1.round2_count(), 3); // Carol dropped out cleanly!

    let op_change1_utxo = state.utxos[&op_change1_op].output.clone();
    let (anchor1_tx, _, _) = pool1
        .finalize_anchor_tx(
            carrier1_op,
            0,
            op_change1_op,
            &op_change1_utxo,
            &op_key,
            op_key.p2wpkh_script(),
            5_000,
            REALISTIC_STARK_PROOF_BYTES,
        )
        .unwrap();
    let op_change2_op = OutPoint {
        txid: anchor1_tx.txid(),
        vout: 0,
    };

    // Fund Pool 2 carrier in the same block!
    let anchor1_change_utxo = anchor1_tx.outputs[0].clone();
    let carrier2_tx = build_carrier_funding_tx(op_change2_op, &anchor1_change_utxo, &op_key, 0, 1_000);
    let carrier2_op = OutPoint {
        txid: carrier2_tx.txid(),
        vout: 0,
    };
    let op_change3_op = OutPoint {
        txid: carrier2_tx.txid(),
        vout: 1,
    };

    // Block 2: Anchors Pool 1 (real 150 KB STARK witness!).
    let b2 = Block {
        height: 2,
        prev_hash: state.tip_hash,
        transactions: vec![
            make_coinbase(
                2,
                vec![TxOutput {
                    value: SUBSIDY + 6_000,
                    script_pubkey: miner_legacy_key.p2wpkh_script(),
                }],
                None,
            ),
            anchor1_tx,
            carrier2_tx,
        ],
        portal_proofs: vec![],
    };
    let s2 = assert_apply_softfork_implies_legacy(&mut state, &b2);
    assert_eq!(s2.pool_anchor_count, 1);
    assert_eq!(s2.newly_committed_utxos, 3);
    assert_eq!(state.utxos[&alice_op].first_pool_id(), Some(0));
    assert_eq!(state.utxos[&bob_op].first_pool_id(), Some(0));
    assert_eq!(state.utxos[&dave_op].first_pool_id(), Some(0));
    assert_eq!(state.utxos[&carol_op].first_pool_id(), None); // Dropout stays uncommitted!
    assert_eq!(state.utxos[&satoshi_op].first_pool_id(), None);

    // ---------- Block 3: Dave spends his committed UTXO BEFORE cutoff -> Eve! ----------
    // And Pool 2 anchors against Epoch 0 (Bob overlaps + Carol joins + Dave's now-spent UTXO!).
    let dave_utxo = state.utxos[&dave_op].output.clone();
    let dave_to_eve_tx = make_legacy_spend(
        dave_op,
        &dave_utxo,
        &dave_key,
        vec![TxOutput {
            value: dave_utxo.value - 2_000,
            script_pubkey: eve_key.p2wpkh_script(),
        }],
    );
    let eve_op = OutPoint {
        txid: dave_to_eve_tx.txid(),
        vout: 0,
    };

    let mut pool2 = PoolCoordinator::new(&ep0, params.h_cut);
    let bob_seed_2 = tagged_hash("wallet-seed", b"bob-2027-p2");
    pool2
        .submit_round1(bob_idx, bob_op, WotsKeyPair::derive(bob_seed_2, bob_op).pk_hash)
        .unwrap();
    pool2
        .submit_round1(carol_idx, carol_op, WotsKeyPair::derive(carol_seed, carol_op).pk_hash)
        .unwrap();
    pool2
        .submit_round1(dave_idx, dave_op, WotsKeyPair::derive(dave_seed, dave_op).pk_hash)
        .unwrap();
    let (r_pool2, p2_proofs) = pool2.finalize_round1().unwrap();
    let (_bob_bundle_2, bob_cp2) = client_round2_sign_and_prove(
        &ep0,
        bob_idx,
        &bob_key,
        bob_seed_2,
        r_pool2,
        p2_proofs[&bob_idx].clone(),
        params.h_cut,
    )
    .unwrap();
    let (carol_bundle, carol_cp) = client_round2_sign_and_prove(
        &ep0,
        carol_idx,
        &carol_key,
        carol_seed,
        r_pool2,
        p2_proofs[&carol_idx].clone(),
        params.h_cut,
    )
    .unwrap();
    let (_dave_bundle2, dave_cp2) = client_round2_sign_and_prove(
        &ep0,
        dave_idx,
        &dave_key,
        dave_seed,
        r_pool2,
        p2_proofs[&dave_idx].clone(),
        params.h_cut,
    )
    .unwrap();
    pool2.submit_round2(bob_cp2).unwrap();
    pool2.submit_round2(carol_cp).unwrap();
    pool2.submit_round2(dave_cp2).unwrap();

    let op_change3_utxo = state.utxos[&op_change3_op].output.clone();
    let (anchor2_tx, _, _) = pool2
        .finalize_anchor_tx(
            carrier2_op,
            0,
            op_change3_op,
            &op_change3_utxo,
            &op_key,
            op_key.p2wpkh_script(),
            5_000,
            REALISTIC_STARK_PROOF_BYTES,
        )
        .unwrap();
    let op_change4_op = OutPoint {
        txid: anchor2_tx.txid(),
        vout: 0,
    };

    let b3 = Block {
        height: 3,
        prev_hash: state.tip_hash,
        transactions: vec![
            make_coinbase(
                3,
                vec![TxOutput {
                    value: SUBSIDY + 7_000,
                    script_pubkey: miner_legacy_key.p2wpkh_script(),
                }],
                None,
            ),
            dave_to_eve_tx, // Spends Dave's UTXO BEFORE Pool 2 confirms!
            anchor2_tx,
        ],
        portal_proofs: vec![],
    };
    let s3 = assert_apply_softfork_implies_legacy(&mut state, &b3);
    assert_eq!(s3.newly_committed_utxos, 1); // Carol
    assert_eq!(s3.overlapping_committed_utxos, 1); // Bob (already bound to Pool 1 -> untouched!)
    assert_eq!(s3.skipped_spent_utxos, 1); // Dave (spent earlier in the same block!)
    assert_eq!(state.utxos[&bob_op].first_pool_id(), Some(0)); // First-Pool-Wins preserved!
    assert_eq!(state.utxos[&carol_op].first_pool_id(), Some(1)); // Bound to Pool 2!
    assert!(!state.utxos.contains_key(&dave_op));
    assert_eq!(state.utxos[&eve_op].first_pool_id(), None);

    // ---------- Block 4: Epoch 1 snapshot opens (captures Eve's new UTXO!) ----------
    let op_change4_utxo = state.utxos[&op_change4_op].output.clone();
    let carrier3_tx = build_carrier_funding_tx(op_change4_op, &op_change4_utxo, &op_key, 0, 1_000);
    let carrier3_op = OutPoint {
        txid: carrier3_tx.txid(),
        vout: 0,
    };
    let op_change5_op = OutPoint {
        txid: carrier3_tx.txid(),
        vout: 1,
    };
    let b4 = Block {
        height: 4,
        prev_hash: state.tip_hash,
        transactions: vec![
            make_coinbase(
                4,
                vec![TxOutput {
                    value: SUBSIDY + 1_000,
                    script_pubkey: miner_legacy_key.p2wpkh_script(),
                }],
                None,
            ),
            carrier3_tx,
        ],
        portal_proofs: vec![],
    };
    assert_apply_softfork_implies_legacy(&mut state, &b4);
    assert!(state.epochs.contains_key(&1));
    let ep1 = state.epochs[&1].clone();
    let eve_idx = ep1.find_index(&eve_op).expect("Eve UTXO in Epoch 1");

    // ---------- Block 5 (`h_cut`): Pool 3 commits Eve against Epoch 1! ----------
    let mut pool3 = PoolCoordinator::new(&ep1, params.h_cut);
    let eve_seed = tagged_hash("wallet-seed", b"eve-2027");
    pool3
        .submit_round1(eve_idx, eve_op, WotsKeyPair::derive(eve_seed, eve_op).pk_hash)
        .unwrap();
    let (r_pool3, p3_proofs) = pool3.finalize_round1().unwrap();
    let (eve_bundle, eve_cp) = client_round2_sign_and_prove(
        &ep1,
        eve_idx,
        &eve_key,
        eve_seed,
        r_pool3,
        p3_proofs[&eve_idx].clone(),
        params.h_cut,
    )
    .unwrap();
    pool3.submit_round2(eve_cp).unwrap();
    let op_change5_utxo = state.utxos[&op_change5_op].output.clone();
    let (anchor3_tx, _, _) = pool3
        .finalize_anchor_tx(
            carrier3_op,
            0,
            op_change5_op,
            &op_change5_utxo,
            &op_key,
            op_key.p2wpkh_script(),
            5_000,
            REALISTIC_STARK_PROOF_BYTES,
        )
        .unwrap();
    let b5 = Block {
        height: 5,
        prev_hash: state.tip_hash,
        transactions: vec![
            make_coinbase(
                5,
                vec![TxOutput {
                    value: SUBSIDY + 5_000,
                    script_pubkey: miner_legacy_key.p2wpkh_script(),
                }],
                None,
            ),
            anchor3_tx,
        ],
        portal_proofs: vec![],
    };
    assert_apply_softfork_implies_legacy(&mut state, &b5);
    assert_eq!(state.utxos[&eve_op].first_pool_id(), Some(2)); // Bound to Pool 3!
    assert_eq!(state.pool_sequence.len(), 3);

    // Record exact Clean-eligible supply at cutoff `h_cut = 5`!
    let supply_at_cut = state.supply();
    // Alice (10) + Bob (20) + Carol (5) + Eve (8 - 2000 sats)
    assert_eq!(
        supply_at_cut.committed_legacy,
        1_000_000_000 + 2_000_000_000 + 500_000_000 + 799_998_000
    );
    assert_eq!(supply_at_cut.native_clean_pq, 0);

    // ---------- Block 6 (`h_cut + 1`, BEFORE `h_pq_active = 7`): ----------
    // Alice runs Tx_portal into OP_2 BEFORE Falcon-512 even activates!
    // Miner takes subsidy into OP_2 (since OP_3 isn't active until h=7).
    let miner_wots6 = WotsKeyPair::derive(tagged_hash("miner", b"b6"), make_genesis_outpoint(99));
    let alice_portal_proof = PortalProofEntry {
        txid: alice_bundle.tx_portal.txid(),
        pool_root: alice_bundle.pool_root,
        smt_proof: alice_bundle.pool_smt_proof.clone(),
    };
    let mut b6 = Block {
        height: 6,
        prev_hash: state.tip_hash,
        transactions: vec![
            make_coinbase(
                6,
                vec![TxOutput {
                    value: SUBSIDY,
                    script_pubkey: ScriptPubKey::Op2WotsPortal(miner_wots6.pk_hash),
                }],
                None,
            ),
            alice_bundle.tx_portal.clone(),
        ],
        portal_proofs: vec![alice_portal_proof],
    };
    let commit6 = b6.portal_proofs_commitment();
    b6.transactions[0].outputs.push(TxOutput {
        value: 0,
        script_pubkey: portal_ext_coinbase_script(commit6),
    });
    let s6 = assert_apply_softfork_implies_legacy(&mut state, &b6);
    assert_eq!(s6.portal_tx_count, 1);

    // Verify Theorem 1 (Strict Clean Supply Conservation): clean_after == clean_before + SUBSIDY!
    let supply_6 = state.supply();
    assert_eq!(
        supply_6.total_clean_eligible(),
        supply_at_cut.total_clean_eligible() + SUBSIDY
    );

    // ---------- Block 7 (`h_pq_active = 7`): Falcon-512 (OP_3) activates! ----------
    // 1. Alice bridges her OP_2 output -> OP_3 Falcon-512 via WOTS+!
    // 2. Bob runs SAME-BLOCK `Tx_portal` (0 fee) + CPFP child `OP_2 -> OP_3` WOTS+ paying 10,000 sats fee!
    // 3. Carol & Eve also port + bridge!
    let alice_op2_outpoint = OutPoint {
        txid: alice_bundle.tx_portal.txid(),
        vout: 0,
    };
    let alice_op2_utxo = state.utxos[&alice_op2_outpoint].output.clone();
    let alice_to_falcon_tx = make_wots_spend(
        alice_op2_outpoint,
        &alice_op2_utxo,
        &alice_bundle.wots_key,
        vec![TxOutput {
            value: alice_op2_utxo.value - 5_000,
            script_pubkey: alice_falcon.script_pubkey(),
        }],
    );
    let alice_falcon_op = OutPoint {
        txid: alice_to_falcon_tx.txid(),
        vout: 0,
    };

    // Bob's same-block Portal + CPFP child spend
    let bob_op2_outpoint = OutPoint {
        txid: bob_bundle_1.tx_portal.txid(),
        vout: 0,
    };
    let bob_op2_output = bob_bundle_1.tx_portal.outputs[0].clone();
    let bob_cpfp_tx = make_wots_spend(
        bob_op2_outpoint,
        &bob_op2_output,
        &bob_bundle_1.wots_key,
        vec![TxOutput {
            value: bob_op2_output.value - 10_000,
            script_pubkey: bob_falcon.script_pubkey(),
        }],
    );

    // Carol + Eve portals
    let carol_portal_proof = PortalProofEntry {
        txid: carol_bundle.tx_portal.txid(),
        pool_root: carol_bundle.pool_root,
        smt_proof: carol_bundle.pool_smt_proof.clone(),
    };
    let eve_portal_proof = PortalProofEntry {
        txid: eve_bundle.tx_portal.txid(),
        pool_root: eve_bundle.pool_root,
        smt_proof: eve_bundle.pool_smt_proof.clone(),
    };
    let bob_portal_proof = PortalProofEntry {
        txid: bob_bundle_1.tx_portal.txid(),
        pool_root: bob_bundle_1.pool_root,
        smt_proof: bob_bundle_1.pool_smt_proof.clone(),
    };

    let mut b7 = Block {
        height: 7,
        prev_hash: state.tip_hash,
        transactions: vec![
            make_coinbase(
                7,
                vec![TxOutput {
                    value: SUBSIDY + 15_000,
                    script_pubkey: miner_falcon.script_pubkey(),
                }],
                None,
            ),
            alice_to_falcon_tx,
            bob_bundle_1.tx_portal.clone(),
            bob_cpfp_tx,
            carol_bundle.tx_portal.clone(),
            eve_bundle.tx_portal.clone(),
        ],
        portal_proofs: vec![bob_portal_proof, carol_portal_proof, eve_portal_proof],
    };
    let commit7 = b7.portal_proofs_commitment();
    b7.transactions[0].outputs.push(TxOutput {
        value: 0,
        script_pubkey: portal_ext_coinbase_script(commit7),
    });
    let s7 = assert_apply_softfork_implies_legacy(&mut state, &b7);
    assert_eq!(s7.portal_tx_count, 3);
    assert_eq!(s7.pq_tx_count, 2);
    assert_eq!(s7.pq_fees, 15_000);

    let supply_7 = state.supply();
    assert_eq!(supply_7.committed_legacy, 0); // All committed UTXOs ported!
    assert_eq!(
        supply_7.total_clean_eligible(),
        supply_6.total_clean_eligible() + SUBSIDY
    );

    // ---------- Block 8: Native Falcon-512 PQ Tx (Alice pays Carol in Clean-PQ!) ----------
    let alice_falcon_utxo = state.utxos[&alice_falcon_op].output.clone();
    let pq_payment_tx = make_falcon_spend(
        &mut rng,
        alice_falcon_op,
        &alice_falcon_utxo,
        &alice_falcon,
        vec![
            TxOutput {
                value: 250_000_000, // 2.5 BTC to Carol
                script_pubkey: carol_falcon.script_pubkey(),
            },
            TxOutput {
                value: alice_falcon_utxo.value - 250_000_000 - 3_000, // change to Alice
                script_pubkey: alice_falcon.script_pubkey(),
            },
        ],
    );
    let b8 = Block {
        height: 8,
        prev_hash: state.tip_hash,
        transactions: vec![
            make_coinbase(
                8,
                vec![TxOutput {
                    value: SUBSIDY + 3_000,
                    script_pubkey: miner_falcon.script_pubkey(),
                }],
                None,
            ),
            pq_payment_tx,
        ],
        portal_proofs: vec![],
    };
    let s8 = assert_apply_softfork_implies_legacy(&mut state, &b8);
    assert_eq!(s8.pq_tx_count, 1);
    assert_eq!(s8.pq_fees, 3_000);
    assert_eq!(
        state.supply().total_clean_eligible(),
        supply_7.total_clean_eligible() + SUBSIDY
    );
}

// ============================================================================
// 3. Adversarial Attack & Edge-Case Tests
// ============================================================================

/// Helper that sets up a post-cutoff state (height = 3, h_cut = 3, h_pq_active = 3) with:
/// - Satoshi's uncommitted P2PK UTXO (50 BTC)
/// - Alice's committed P2WPKH UTXO (10 BTC, committed in Pool 1)
/// - Bob's committed P2TR UTXO (20 BTC, committed in Pool 1)
struct PostCutoffFixture {
    state: ChainState,
    rng: ChaCha20Rng,
    satoshi_key: LegacyKeyPair,
    satoshi_op: OutPoint,
    alice_key: LegacyKeyPair,
    alice_op: OutPoint,
    alice_bundle: qntmportal_sim::pool::UserPortalBundle,
    bob_key: LegacyKeyPair,
    bob_op: OutPoint,
    bob_bundle: qntmportal_sim::pool::UserPortalBundle,
    miner_falcon: FalconKeyPair,
    miner_legacy: LegacyKeyPair,
}

fn setup_post_cutoff_fixture() -> PostCutoffFixture {
    let mut rng = ChaCha20Rng::seed_from_u64(999);
    let params = ChainParams {
        h_start: 1,
        epoch_interval: 10,
        h_cut: 3,
        h_pq_active: 3,
        block_subsidy: SUBSIDY,
        coinbase_maturity: DEFAULT_COINBASE_MATURITY,
        ..ChainParams::default()
    };
    let satoshi_key = LegacyKeyPair::from_seed_label("satoshi");
    let alice_key = LegacyKeyPair::from_seed_label("alice");
    let bob_key = LegacyKeyPair::from_seed_label("bob");
    let op_key = LegacyKeyPair::from_seed_label("operator");
    let miner_legacy = LegacyKeyPair::from_seed_label("miner-legacy");
    let miner_falcon = FalconKeyPair::generate(&mut rng);

    let satoshi_op = make_genesis_outpoint(1);
    let alice_op = make_genesis_outpoint(2);
    let bob_op = make_genesis_outpoint(3);
    let op_fund_op = make_genesis_outpoint(4);

    let mut state = ChainState::new(
        params.clone(),
        vec![
            (
                satoshi_op,
                TxOutput {
                    value: 5_000_000_000,
                    script_pubkey: satoshi_key.p2pk_script(),
                },
            ),
            (
                alice_op,
                TxOutput {
                    value: 1_000_000_000,
                    script_pubkey: alice_key.p2wpkh_script(),
                },
            ),
            (
                bob_op,
                TxOutput {
                    value: 2_000_000_000,
                    script_pubkey: bob_key.p2tr_script(),
                },
            ),
            (
                op_fund_op,
                TxOutput {
                    value: 100_000_000,
                    script_pubkey: op_key.p2wpkh_script(),
                },
            ),
        ],
    );

    // Block 1: Epoch 0 + carrier
    let fund_utxo = state.utxos[&op_fund_op].output.clone();
    let carrier_tx = build_carrier_funding_tx(op_fund_op, &fund_utxo, &op_key, 0, 1_000);
    let carrier_op = OutPoint {
        txid: carrier_tx.txid(),
        vout: 0,
    };
    let op_change_op = OutPoint {
        txid: carrier_tx.txid(),
        vout: 1,
    };
    let b1 = Block {
        height: 1,
        prev_hash: state.tip_hash,
        transactions: vec![
            make_coinbase(
                1,
                vec![TxOutput {
                    value: SUBSIDY + 1_000,
                    script_pubkey: miner_legacy.p2wpkh_script(),
                }],
                None,
            ),
            carrier_tx,
        ],
        portal_proofs: vec![],
    };
    assert_apply_softfork_implies_legacy(&mut state, &b1);

    // Block 2: Pool 1 commits Alice & Bob
    let ep0 = state.epochs[&0].clone();
    let mut pool1 = PoolCoordinator::new(&ep0, params.h_cut);
    let alice_idx = ep0.find_index(&alice_op).unwrap();
    let bob_idx = ep0.find_index(&bob_op).unwrap();
    let alice_seed = tagged_hash("s", b"alice");
    let bob_seed = tagged_hash("s", b"bob");
    pool1
        .submit_round1(alice_idx, alice_op, WotsKeyPair::derive(alice_seed, alice_op).pk_hash)
        .unwrap();
    pool1
        .submit_round1(bob_idx, bob_op, WotsKeyPair::derive(bob_seed, bob_op).pk_hash)
        .unwrap();
    let (r_pool1, proofs) = pool1.finalize_round1().unwrap();
    let (alice_bundle, acp) = client_round2_sign_and_prove(
        &ep0,
        alice_idx,
        &alice_key,
        alice_seed,
        r_pool1,
        proofs[&alice_idx].clone(),
        params.h_cut,
    )
    .unwrap();
    let (bob_bundle, bcp) = client_round2_sign_and_prove(
        &ep0,
        bob_idx,
        &bob_key,
        bob_seed,
        r_pool1,
        proofs[&bob_idx].clone(),
        params.h_cut,
    )
    .unwrap();
    pool1.submit_round2(acp).unwrap();
    pool1.submit_round2(bcp).unwrap();

    let op_change_utxo = state.utxos[&op_change_op].output.clone();
    let (anchor_tx, _, _) = pool1
        .finalize_anchor_tx(
            carrier_op,
            0,
            op_change_op,
            &op_change_utxo,
            &op_key,
            op_key.p2wpkh_script(),
            5_000,
            REALISTIC_STARK_PROOF_BYTES,
        )
        .unwrap();
    let b2 = Block {
        height: 2,
        prev_hash: state.tip_hash,
        transactions: vec![
            make_coinbase(
                2,
                vec![TxOutput {
                    value: SUBSIDY + 5_000,
                    script_pubkey: miner_legacy.p2wpkh_script(),
                }],
                None,
            ),
            anchor_tx,
        ],
        portal_proofs: vec![],
    };
    assert_apply_softfork_implies_legacy(&mut state, &b2);

    // Block 3 (`h_cut`): empty cutoff block
    let b3 = Block {
        height: 3,
        prev_hash: state.tip_hash,
        transactions: vec![make_coinbase(
            3,
            vec![TxOutput {
                value: SUBSIDY,
                script_pubkey: miner_falcon.script_pubkey(),
            }],
            None,
        )],
        portal_proofs: vec![],
    };
    assert_apply_softfork_implies_legacy(&mut state, &b3);

    PostCutoffFixture {
        state,
        rng,
        satoshi_key,
        satoshi_op,
        alice_key,
        alice_op,
        alice_bundle,
        bob_key,
        bob_op,
        bob_bundle,
        miner_falcon,
        miner_legacy,
    }
}

#[test]
fn test_attack_fee_laundering_rejected() {
    let f = setup_post_cutoff_fixture();
    let attacker_legacy = LegacyKeyPair::from_seed_label("attacker");

    // Quantum thief cracks Satoshi's P2PK coin (50 BTC) and pays 49.99 BTC as miner fee!
    let satoshi_utxo = f.state.utxos[&f.satoshi_op].output.clone();
    let launder_tx = make_legacy_spend(
        f.satoshi_op,
        &satoshi_utxo,
        &f.satoshi_key,
        vec![TxOutput {
            value: 1_000_000, // 0.01 BTC dust left over
            script_pubkey: attacker_legacy.p2wpkh_script(),
        }],
    );
    let legacy_fee = satoshi_utxo.value - 1_000_000;

    // Colluding miner tries to claim the 49.99 BTC legacy fee in a Clean-PQ coinbase output!
    let bad_block = Block {
        height: 4,
        prev_hash: f.state.tip_hash,
        transactions: vec![
            make_coinbase(
                4,
                vec![TxOutput {
                    value: SUBSIDY + legacy_fee,
                    script_pubkey: f.miner_falcon.script_pubkey(),
                }],
                None,
            ),
            launder_tx.clone(),
        ],
        portal_proofs: vec![],
    };
    assert_eq!(
        f.state.validate_block_softfork(&bad_block),
        Err(ValidationError::CoinbaseCleanOverflow {
            claimed: SUBSIDY + legacy_fee,
            allowed: SUBSIDY,
        })
    );

    // Properly separated coinbase (subsidy -> Clean-PQ, legacy_fee -> Uncommitted Legacy) succeeds!
    let honest_block = Block {
        height: 4,
        prev_hash: f.state.tip_hash,
        transactions: vec![
            make_coinbase(
                4,
                vec![
                    TxOutput {
                        value: SUBSIDY,
                        script_pubkey: f.miner_falcon.script_pubkey(),
                    },
                    TxOutput {
                        value: legacy_fee,
                        script_pubkey: f.miner_legacy.p2wpkh_script(),
                    },
                ],
                None,
            ),
            launder_tx,
        ],
        portal_proofs: vec![],
    };
    assert!(f.state.validate_block_softfork(&honest_block).is_ok());
    assert!(f.state.validate_block_legacy(&honest_block).is_ok());
}

#[test]
fn test_attack_offline_quantum_legacy_theft_rejected() {
    let f = setup_post_cutoff_fixture();
    let attacker = LegacyKeyPair::from_seed_label("quantum-thief");

    // Quantum thief cracks Bob's exposed P2TR key after cutoff while Bob is offline!
    let bob_utxo = f.state.utxos[&f.bob_op].output.clone();
    let theft_tx = make_legacy_spend(
        f.bob_op,
        &bob_utxo,
        &f.bob_key,
        vec![TxOutput {
            value: bob_utxo.value - 10_000,
            script_pubkey: attacker.p2wpkh_script(),
        }],
    );
    let block = Block {
        height: 4,
        prev_hash: f.state.tip_hash,
        transactions: vec![
            make_coinbase(
                4,
                vec![TxOutput {
                    value: SUBSIDY + 10_000,
                    script_pubkey: f.miner_legacy.p2wpkh_script(),
                }],
                None,
            ),
            theft_tx,
        ],
        portal_proofs: vec![],
    };

    // Crucially: an un-upgraded legacy miner thinks this block is valid (poisoning risk!)...
    assert!(f.state.validate_block_legacy(&block).is_ok());
    // ...while upgraded nodes reject it immediately in O(1) via the 1-bit `committed` flag!
    assert_eq!(
        f.state.validate_block_softfork(&block),
        Err(ValidationError::CommittedUtxoLegacySpendRejected {
            tx_idx: 1,
            outpoint: f.bob_op,
        })
    );
}

#[test]
fn test_attack_forged_portal_redirection_rejected() {
    let f = setup_post_cutoff_fixture();

    // Quantum thief cracks Bob's P2TR key and builds a forged Tx_portal redirecting Bob's 20 BTC
    // to the attacker's WOTS+ address using Bob's real pool root `R_pool`.
    let bob_utxo = f.state.utxos[&f.bob_op].output.clone();
    let evil_wots = WotsKeyPair::derive(tagged_hash("evil", b"thief"), f.bob_op);
    let mut forged_portal = Transaction::new_unsigned_portal(
        f.bob_op,
        bob_utxo.value,
        evil_wots.pk_hash,
        f.bob_bundle.pool_root,
        f.state.params.h_cut,
    );
    let sh = forged_portal.legacy_sighash(0, &bob_utxo);
    f.bob_key
        .sign_legacy_input(&mut forged_portal.inputs[0], &bob_utxo, &sh);

    let fake_proof = PortalProofEntry {
        txid: forged_portal.txid(),
        pool_root: f.bob_bundle.pool_root,
        // Even replaying Bob's real Merkle branch fails because the leaf hashes `evil_wots.pk_hash`!
        smt_proof: f.bob_bundle.pool_smt_proof.clone(),
    };
    let mut block = Block {
        height: 4,
        prev_hash: f.state.tip_hash,
        transactions: vec![
            make_coinbase(
                4,
                vec![TxOutput {
                    value: SUBSIDY,
                    script_pubkey: f.miner_falcon.script_pubkey(),
                }],
                None,
            ),
            forged_portal.clone(),
        ],
        portal_proofs: vec![fake_proof],
    };
    let c = block.portal_proofs_commitment();
    block.transactions[0].outputs.push(TxOutput {
        value: 0,
        script_pubkey: portal_ext_coinbase_script(c),
    });

    assert_eq!(
        f.state.validate_block_softfork(&block),
        Err(ValidationError::InvalidPortalMerkleProof {
            tx_idx: 1,
            txid: forged_portal.txid(),
        })
    );
}

#[test]
fn test_attack_legacy_partition_to_pq_and_mixed_inputs_rejected() {
    let mut f = setup_post_cutoff_fixture();
    let attacker_falcon = FalconKeyPair::generate(&mut f.rng);

    // 1. Uncommitted legacy input (Satoshi) -> Clean-PQ (OP_3) output: REJECTED!
    let satoshi_utxo = f.state.utxos[&f.satoshi_op].output.clone();
    let cross_tx = make_legacy_spend(
        f.satoshi_op,
        &satoshi_utxo,
        &f.satoshi_key,
        vec![TxOutput {
            value: satoshi_utxo.value - 5_000,
            script_pubkey: attacker_falcon.script_pubkey(),
        }],
    );
    let b_cross = Block {
        height: 4,
        prev_hash: f.state.tip_hash,
        transactions: vec![
            make_coinbase(
                4,
                vec![TxOutput {
                    value: SUBSIDY,
                    script_pubkey: f.miner_falcon.script_pubkey(),
                }],
                None,
            ),
            cross_tx,
        ],
        portal_proofs: vec![],
    };
    assert_eq!(
        f.state.validate_block_softfork(&b_cross),
        Err(ValidationError::LegacyPartitionToPqOutput { tx_idx: 1 })
    );

    // 2. Clean-PQ input -> Legacy output: REJECTED!
    // First port Alice into OP_2 at height 4.
    let mut b4 = Block {
        height: 4,
        prev_hash: f.state.tip_hash,
        transactions: vec![
            make_coinbase(
                4,
                vec![TxOutput {
                    value: SUBSIDY,
                    script_pubkey: f.miner_falcon.script_pubkey(),
                }],
                None,
            ),
            f.alice_bundle.tx_portal.clone(),
        ],
        portal_proofs: vec![PortalProofEntry {
            txid: f.alice_bundle.tx_portal.txid(),
            pool_root: f.alice_bundle.pool_root,
            smt_proof: f.alice_bundle.pool_smt_proof.clone(),
        }],
    };
    let c4 = b4.portal_proofs_commitment();
    b4.transactions[0].outputs.push(TxOutput {
        value: 0,
        script_pubkey: portal_ext_coinbase_script(c4),
    });
    assert_apply_softfork_implies_legacy(&mut f.state, &b4);

    let alice_op2 = OutPoint {
        txid: f.alice_bundle.tx_portal.txid(),
        vout: 0,
    };
    let alice_op2_utxo = f.state.utxos[&alice_op2].output.clone();

    let pq_to_legacy_tx = make_wots_spend(
        alice_op2,
        &alice_op2_utxo,
        &f.alice_bundle.wots_key,
        vec![TxOutput {
            value: alice_op2_utxo.value - 5_000,
            script_pubkey: f.alice_key.p2wpkh_script(),
        }],
    );
    let b_downgrade = Block {
        height: 5,
        prev_hash: f.state.tip_hash,
        transactions: vec![
            make_coinbase(
                5,
                vec![TxOutput {
                    value: SUBSIDY + 5_000,
                    script_pubkey: f.miner_falcon.script_pubkey(),
                }],
                None,
            ),
            pq_to_legacy_tx,
        ],
        portal_proofs: vec![],
    };
    assert_eq!(
        f.state.validate_block_softfork(&b_downgrade),
        Err(ValidationError::PqTxToLegacyOutput { tx_idx: 1 })
    );

    // 3. Mixed inputs (Clean-PQ + Uncommitted Legacy in one tx): REJECTED!
    let mut mixed_tx = Transaction {
        version: 2,
        inputs: vec![
            TxInput {
                prevout: alice_op2,
                script_sig: Vec::new(),
                sequence: 0xffff_fffe,
                witness: Witness::Empty,
            },
            TxInput {
                prevout: f.satoshi_op,
                script_sig: Vec::new(),
                sequence: 0xffff_fffe,
                witness: Witness::Empty,
            },
        ],
        outputs: vec![TxOutput {
            value: alice_op2_utxo.value + satoshi_utxo.value - 5_000,
            script_pubkey: attacker_falcon.script_pubkey(),
        }],
        lock_time: 0,
    };
    let sh0 = mixed_tx.pq_sighash(0, &[alice_op2_utxo.clone(), satoshi_utxo.clone()]);
    let fresh_alice_wots = WotsKeyPair::derive(tagged_hash("alice", b"wots"), f.alice_op);
    mixed_tx.inputs[0].witness = Witness::Op2Wots {
        pub_seed: fresh_alice_wots.pub_seed,
        wots_sig: fresh_alice_wots.sign(&sh0),
    };
    let sh1 = mixed_tx.legacy_sighash(1, &satoshi_utxo);
    f.satoshi_key
        .sign_legacy_input(&mut mixed_tx.inputs[1], &satoshi_utxo, &sh1);

    let b_mixed = Block {
        height: 5,
        prev_hash: f.state.tip_hash,
        transactions: vec![
            make_coinbase(
                5,
                vec![TxOutput {
                    value: SUBSIDY,
                    script_pubkey: f.miner_falcon.script_pubkey(),
                }],
                None,
            ),
            mixed_tx,
        ],
        portal_proofs: vec![],
    };
    assert_eq!(
        f.state.validate_block_softfork(&b_mixed),
        Err(ValidationError::MixedInputPartitions { tx_idx: 1 })
    );
}

#[test]
fn test_attack_early_portal_broadcast_and_troll_pool_forgeries() {
    let params = ChainParams {
        h_start: 1,
        epoch_interval: 10,
        h_cut: 5,
        h_pq_active: 5,
        block_subsidy: SUBSIDY,
        coinbase_maturity: DEFAULT_COINBASE_MATURITY,
        ..ChainParams::default()
    };
    let satoshi_key = LegacyKeyPair::from_seed_label("satoshi");
    let alice_key = LegacyKeyPair::from_seed_label("alice");
    let troll_key = LegacyKeyPair::from_seed_label("troll");
    let satoshi_op = make_genesis_outpoint(1);
    let alice_op = make_genesis_outpoint(2);
    let mut state = ChainState::new(
        params.clone(),
        vec![
            (
                satoshi_op,
                TxOutput {
                    value: 5_000_000_000,
                    script_pubkey: satoshi_key.p2pk_script(),
                },
            ),
            (
                alice_op,
                TxOutput {
                    value: 1_000_000_000,
                    script_pubkey: alice_key.p2wpkh_script(),
                },
            ),
        ],
    );
    let b1 = Block {
        height: 1,
        prev_hash: state.tip_hash,
        transactions: vec![make_coinbase(
            1,
            vec![TxOutput {
                value: SUBSIDY,
                script_pubkey: alice_key.p2wpkh_script(),
            }],
            None,
        )],
        portal_proofs: vec![],
    };
    assert_apply_softfork_implies_legacy(&mut state, &b1);
    let ep0 = state.epochs[&0].clone();

    let alice_idx = ep0.find_index(&alice_op).unwrap();
    let satoshi_idx = ep0.find_index(&satoshi_op).unwrap();
    let alice_seed = tagged_hash("s", b"alice");
    let troll_seed = tagged_hash("s", b"troll");

    let mut pool = PoolCoordinator::new(&ep0, params.h_cut);
    pool.submit_round1(alice_idx, alice_op, WotsKeyPair::derive(alice_seed, alice_op).pk_hash)
        .unwrap();
    pool.submit_round1(
        satoshi_idx,
        satoshi_op,
        WotsKeyPair::derive(troll_seed, satoshi_op).pk_hash,
    )
    .unwrap();
    let (r_pool, proofs) = pool.finalize_round1().unwrap();

    // 1. Troll tries to grief-freeze Satoshi's UTXO without Satoshi's private key -> REJECTED!
    let troll_attempt = client_round2_sign_and_prove(
        &ep0,
        satoshi_idx,
        &troll_key, // wrong key!
        troll_seed,
        r_pool,
        proofs[&satoshi_idx].clone(),
        params.h_cut,
    );
    assert_eq!(troll_attempt.unwrap_err(), PoolError::InvalidLegacySignature);

    // 2. Evil pool tries to swap R_pool after Round 1 -> Alice catches bad proof BEFORE signing!
    let mut swapped_root = r_pool;
    swapped_root[0] ^= 0xff;
    let swap_attempt = client_round2_sign_and_prove(
        &ep0,
        alice_idx,
        &alice_key,
        alice_seed,
        swapped_root,
        proofs[&alice_idx].clone(),
        params.h_cut,
    );
    assert_eq!(swap_attempt.unwrap_err(), PoolError::InvalidPoolSmtProof);

    // 3. Even if Alice delegated proving and evil pool leaks `Tx_portal` at height = 2 (<= h_cut = 5),
    //    EVEN UN-UPGRADED LEGACY NODES REJECT IT due to Bitcoin's native `nLockTime = h_cut`!
    let (alice_bundle, _) = client_round2_sign_and_prove(
        &ep0,
        alice_idx,
        &alice_key,
        alice_seed,
        r_pool,
        proofs[&alice_idx].clone(),
        params.h_cut,
    )
    .unwrap();
    let early_block = Block {
        height: 2, // <= h_cut = 5
        prev_hash: state.tip_hash,
        transactions: vec![
            make_coinbase(
                2,
                vec![TxOutput {
                    value: SUBSIDY,
                    script_pubkey: alice_key.p2wpkh_script(),
                }],
                None,
            ),
            alice_bundle.tx_portal,
        ],
        portal_proofs: vec![],
    };
    assert_eq!(
        state.validate_block_legacy(&early_block),
        Err(ValidationError::LockTimeNotSatisfied {
            tx_idx: 1,
            lock_time: params.h_cut,
            height: 2,
        })
    );
}

#[test]
fn test_first_pool_wins_blocks_stealth_crqc_override() {
    // Demonstrates First-Pool-Wins defense against a late-2027 stealth CRQC:
    // Bob commits in Pool 1 (Jan 2027). Suppose a stealth CRQC cracks Bob's exposed P2TR key
    // in Dec 2027 (still <= h_cut) and submits a competing commitment in Pool 2.
    // Result: Pool 2 still anchors cleanly (zero DoS!), Bob's `first_pool_id` stays bound to
    // Pool 1 (`Some(0)`), Pool 1's `Tx_portal` SUCCEEDS, and Pool 2's competing `Tx_portal`
    // is REJECTED with `PortalPoolRootMismatch`!
    let mut rng = ChaCha20Rng::seed_from_u64(77);
    let params = ChainParams {
        h_start: 1,
        epoch_interval: 10,
        h_cut: 3,
        h_pq_active: 3,
        block_subsidy: SUBSIDY,
        coinbase_maturity: DEFAULT_COINBASE_MATURITY,
        ..ChainParams::default()
    };
    let bob_key = LegacyKeyPair::from_seed_label("bob");
    let op_key = LegacyKeyPair::from_seed_label("op");
    let miner_falcon = FalconKeyPair::generate(&mut rng);
    let bob_op = make_genesis_outpoint(3);
    let op_op = make_genesis_outpoint(4);

    let mut state = ChainState::new(
        params.clone(),
        vec![
            (
                bob_op,
                TxOutput {
                    value: 2_000_000_000,
                    script_pubkey: bob_key.p2tr_script(),
                },
            ),
            (
                op_op,
                TxOutput {
                    value: 100_000_000,
                    script_pubkey: op_key.p2wpkh_script(),
                },
            ),
        ],
    );

    // Block 1: Epoch 0 + Carrier 1
    let u0 = state.utxos[&op_op].output.clone();
    let c1_tx = build_carrier_funding_tx(op_op, &u0, &op_key, 0, 1_000);
    let c1_op = OutPoint { txid: c1_tx.txid(), vout: 0 };
    let ch1_op = OutPoint { txid: c1_tx.txid(), vout: 1 };
    let b1 = Block {
        height: 1,
        prev_hash: state.tip_hash,
        transactions: vec![
            make_coinbase(1, vec![TxOutput { value: SUBSIDY + 1_000, script_pubkey: op_key.p2wpkh_script() }], None),
            c1_tx,
        ],
        portal_proofs: vec![],
    };
    assert_apply_softfork_implies_legacy(&mut state, &b1);
    let ep0 = state.epochs[&0].clone();
    let bob_idx = ep0.find_index(&bob_op).unwrap();

    // Block 2: Pool 1 commits Bob (honest Jan 2027 commit -> pool_id = 0)
    let mut p1 = PoolCoordinator::new(&ep0, params.h_cut);
    let s1 = tagged_hash("s", b"bob-jan");
    p1.submit_round1(bob_idx, bob_op, WotsKeyPair::derive(s1, bob_op).pk_hash).unwrap();
    let (r1, pr1) = p1.finalize_round1().unwrap();
    let (bundle1, cp1) = client_round2_sign_and_prove(&ep0, bob_idx, &bob_key, s1, r1, pr1[&bob_idx].clone(), params.h_cut).unwrap();
    p1.submit_round2(cp1).unwrap();
    let ch1_u = state.utxos[&ch1_op].output.clone();
    let (a1_tx, _, _) = p1.finalize_anchor_tx(c1_op, 0, ch1_op, &ch1_u, &op_key, op_key.p2wpkh_script(), 5_000, REALISTIC_STARK_PROOF_BYTES).unwrap();
    let ch2_op = OutPoint { txid: a1_tx.txid(), vout: 0 };
    let c2_tx = build_carrier_funding_tx(ch2_op, &a1_tx.outputs[0], &op_key, 0, 1_000);
    let c2_op = OutPoint { txid: c2_tx.txid(), vout: 0 };
    let ch3_op = OutPoint { txid: c2_tx.txid(), vout: 1 };
    let b2 = Block {
        height: 2,
        prev_hash: state.tip_hash,
        transactions: vec![
            make_coinbase(2, vec![TxOutput { value: SUBSIDY + 6_000, script_pubkey: op_key.p2wpkh_script() }], None),
            a1_tx,
            c2_tx,
        ],
        portal_proofs: vec![],
    };
    assert_apply_softfork_implies_legacy(&mut state, &b2);
    assert_eq!(state.utxos[&bob_op].first_pool_id(), Some(0));

    // Block 3 (`h_cut`): Pool 2 commits Bob AGAIN (stealth CRQC competing commit -> pool_id = 1)
    let mut p2 = PoolCoordinator::new(&ep0, params.h_cut);
    let s2 = tagged_hash("s", b"stealth-crqc-dec");
    p2.submit_round1(bob_idx, bob_op, WotsKeyPair::derive(s2, bob_op).pk_hash).unwrap();
    let (r2, pr2) = p2.finalize_round1().unwrap();
    let (bundle2, cp2) = client_round2_sign_and_prove(&ep0, bob_idx, &bob_key, s2, r2, pr2[&bob_idx].clone(), params.h_cut).unwrap();
    p2.submit_round2(cp2).unwrap();
    let ch3_u = state.utxos[&ch3_op].output.clone();
    let (a2_tx, _, _) = p2.finalize_anchor_tx(c2_op, 0, ch3_op, &ch3_u, &op_key, op_key.p2wpkh_script(), 5_000, REALISTIC_STARK_PROOF_BYTES).unwrap();
    let b3 = Block {
        height: 3,
        prev_hash: state.tip_hash,
        transactions: vec![
            make_coinbase(3, vec![TxOutput { value: SUBSIDY + 5_000, script_pubkey: op_key.p2wpkh_script() }], None),
            a2_tx,
        ],
        portal_proofs: vec![],
    };
    let s3 = assert_apply_softfork_implies_legacy(&mut state, &b3);
    assert_eq!(s3.overlapping_committed_utxos, 1);
    assert_eq!(s3.newly_committed_utxos, 0);
    // R2-H4: Zero-effect overlapping anchor succeeds with zero DoS AND consumes ZERO PoolIds!
    assert_eq!(state.pool_roots.len(), 1);
    // First-Pool-Wins invariant: Bob's binding STILL points strictly to Pool 1 (`Some(0)`)!
    assert_eq!(state.utxos[&bob_op].first_pool_id(), Some(0));

    // Pool 1's honest `Tx_portal` SUCCEEDS at height 4!
    let mut blk1 = Block {
        height: 4,
        prev_hash: state.tip_hash,
        transactions: vec![
            make_coinbase(4, vec![TxOutput { value: SUBSIDY, script_pubkey: miner_falcon.script_pubkey() }], None),
            bundle1.tx_portal.clone(),
        ],
        portal_proofs: vec![PortalProofEntry {
            txid: bundle1.tx_portal.txid(),
            pool_root: bundle1.pool_root,
            smt_proof: bundle1.pool_smt_proof.clone(),
        }],
    };
    let c1 = blk1.portal_proofs_commitment();
    blk1.transactions[0].outputs.push(TxOutput { value: 0, script_pubkey: portal_ext_coinbase_script(c1) });
    assert!(state.validate_block_softfork(&blk1).is_ok());

    // Pool 2's competing stealth-CRQC `Tx_portal` is REJECTED with `PortalPoolRootMismatch`!
    let mut blk2 = Block {
        height: 4,
        prev_hash: state.tip_hash,
        transactions: vec![
            make_coinbase(4, vec![TxOutput { value: SUBSIDY, script_pubkey: miner_falcon.script_pubkey() }], None),
            bundle2.tx_portal.clone(),
        ],
        portal_proofs: vec![PortalProofEntry {
            txid: bundle2.tx_portal.txid(),
            pool_root: bundle2.pool_root,
            smt_proof: bundle2.pool_smt_proof.clone(),
        }],
    };
    let c2 = blk2.portal_proofs_commitment();
    blk2.transactions[0].outputs.push(TxOutput { value: 0, script_pubkey: portal_ext_coinbase_script(c2) });
    assert_eq!(
        state.validate_block_softfork(&blk2),
        Err(ValidationError::PortalPoolRootMismatch {
            tx_idx: 1,
            outpoint: bob_op,
            expected_root: r1,
            got_root: r2,
        })
    );
    assert_ne!(
        pool_smt_leaf(bob_idx, &bob_op, &bundle1.wots_key.pk_hash),
        pool_smt_leaf(bob_idx, &bob_op, &bundle2.wots_key.pk_hash)
    );
}

#[test]
fn test_traditional_miner_honest_block_valid_and_pool_after_cutoff_rejected() {
    let mut f = setup_post_cutoff_fixture();
    let supply_before = f.state.supply();

    // 1. Honest un-upgraded traditional miner mines a legacy-only block spending Satoshi's
    //    UNCOMMITTED UTXO, paying `subsidy + legacy_fee` to a legacy coinbase address.
    //    Valid under BOTH LegacyValid AND SoftForkValid (subsidy cleanly stays Legacy-Partitioned)!
    assert!(f.state.utxos[&f.alice_op].is_committed());
    assert!(!f.state.utxos[&f.satoshi_op].is_committed());
    let satoshi_u = f.state.utxos[&f.satoshi_op].output.clone();
    let sat_spend = make_legacy_spend(
        f.satoshi_op,
        &satoshi_u,
        &f.satoshi_key,
        vec![TxOutput {
            value: satoshi_u.value - 2_500,
            script_pubkey: f.satoshi_key.p2wpkh_script(),
        }],
    );
    let trad_block = Block {
        height: 4,
        prev_hash: f.state.tip_hash,
        transactions: vec![
            make_coinbase(
                4,
                vec![TxOutput {
                    value: SUBSIDY + 2_500,
                    script_pubkey: f.miner_legacy.p2wpkh_script(),
                }],
                None,
            ),
            sat_spend,
        ],
        portal_proofs: vec![],
    };
    let s4 = assert_apply_softfork_implies_legacy(&mut f.state, &trad_block);
    assert_eq!(s4.clean_coinbase, 0);
    assert_eq!(s4.legacy_coinbase, SUBSIDY + 2_500);
    // Clean-PQ supply did NOT increase at all!
    assert_eq!(
        f.state.supply().total_clean_eligible(),
        supply_before.total_clean_eligible()
    );
    // 2. Pool anchor attempted AFTER cutoff (`height = 4 > h_cut = 3`) -> REJECTED!
    let ep0 = f.state.epochs[&0].clone();
    let sat_idx = ep0.find_index(&f.satoshi_op).unwrap();
    let sat_seed = tagged_hash("s", b"satoshi-late");
    let mut late_pool = PoolCoordinator::new(&ep0, f.state.params.h_cut);
    late_pool
        .submit_round1(
            sat_idx,
            f.satoshi_op,
            WotsKeyPair::derive(sat_seed, f.satoshi_op).pk_hash,
        )
        .unwrap();
    let (r_late, pr_late) = late_pool.finalize_round1().unwrap();
    let (_, sat_cp) = client_round2_sign_and_prove(
        &ep0,
        sat_idx,
        &f.satoshi_key,
        sat_seed,
        r_late,
        pr_late[&sat_idx].clone(),
        f.state.params.h_cut,
    )
    .unwrap();
    late_pool.submit_round2(sat_cp).unwrap();

    // Find a legacy spendable UTXO to try funding a late carrier (even Satoshi's newly moved UTXO)
    let sat_new_op = OutPoint {
        txid: trad_block.transactions[1].txid(),
        vout: 0,
    };
    let sat_new_u = f.state.utxos[&sat_new_op].output.clone();
    let late_carrier_tx = build_carrier_funding_tx(sat_new_op, &sat_new_u, &f.satoshi_key, 0, 1_000);
    let late_block_carrier = Block {
        height: 5,
        prev_hash: f.state.tip_hash,
        transactions: vec![
            make_coinbase(
                5,
                vec![TxOutput {
                    value: SUBSIDY + 1_000,
                    script_pubkey: f.miner_legacy.p2wpkh_script(),
                }],
                None,
            ),
            late_carrier_tx,
        ],
        portal_proofs: vec![],
    };
    // Creating a PoolAnchorMarker carrier output after cutoff is strictly rejected!
    assert_eq!(
        f.state.validate_block_softfork(&late_block_carrier),
        Err(ValidationError::PoolAnchorAfterCutoff(1))
    );
}

#[test]
fn test_multi_pool_reorg_undo_exact_inversion() {
    let params = ChainParams {
        h_start: 1,
        epoch_interval: 10,
        h_cut: 5,
        h_pq_active: 5,
        block_subsidy: SUBSIDY,
        coinbase_maturity: DEFAULT_COINBASE_MATURITY,
        ..ChainParams::default()
    };
    let alice_key = LegacyKeyPair::from_seed_label("alice");
    let op_key = LegacyKeyPair::from_seed_label("op");
    let alice_op = make_genesis_outpoint(2);
    let op_op = make_genesis_outpoint(4);

    let mut state = ChainState::new(
        params.clone(),
        vec![
            (
                alice_op,
                TxOutput {
                    value: 1_000_000_000,
                    script_pubkey: alice_key.p2wpkh_script(),
                },
            ),
            (
                op_op,
                TxOutput {
                    value: 100_000_000,
                    script_pubkey: op_key.p2wpkh_script(),
                },
            ),
        ],
    );

    // Block 1: Epoch 0 + Carrier
    let u0 = state.utxos[&op_op].output.clone();
    let c1_tx = build_carrier_funding_tx(op_op, &u0, &op_key, 0, 1_000);
    let c1_op = OutPoint { txid: c1_tx.txid(), vout: 0 };
    let ch1_op = OutPoint { txid: c1_tx.txid(), vout: 1 };
    let b1 = Block {
        height: 1,
        prev_hash: state.tip_hash,
        transactions: vec![
            make_coinbase(1, vec![TxOutput { value: SUBSIDY + 1_000, script_pubkey: op_key.p2wpkh_script() }], None),
            c1_tx,
        ],
        portal_proofs: vec![],
    };
    let (_, _undo1) = state.apply_block(&b1).unwrap();

    // Capture exact state at height 1
    let tip_h1 = state.tip_hash;
    let utxo_count_h1 = state.utxos.len();
    assert_eq!(state.utxos[&alice_op].first_pool_id(), None);
    assert!(state.pool_roots.is_empty());

    // Block 2: Anchor Pool 1 committing Alice
    let ep0 = state.epochs[&0].clone();
    let aidx = ep0.find_index(&alice_op).unwrap();
    let aseed = tagged_hash("s", b"alice");
    let mut p1 = PoolCoordinator::new(&ep0, params.h_cut);
    p1.submit_round1(aidx, alice_op, WotsKeyPair::derive(aseed, alice_op).pk_hash).unwrap();
    let (r1, pr1) = p1.finalize_round1().unwrap();
    let (_, cp1) = client_round2_sign_and_prove(&ep0, aidx, &alice_key, aseed, r1, pr1[&aidx].clone(), params.h_cut).unwrap();
    p1.submit_round2(cp1).unwrap();
    let ch1_u = state.utxos[&ch1_op].output.clone();
    let (a1_tx, _, _) = p1.finalize_anchor_tx(c1_op, 0, ch1_op, &ch1_u, &op_key, op_key.p2wpkh_script(), 5_000, REALISTIC_STARK_PROOF_BYTES).unwrap();
    let b2 = Block {
        height: 2,
        prev_hash: state.tip_hash,
        transactions: vec![
            make_coinbase(2, vec![TxOutput { value: SUBSIDY + 5_000, script_pubkey: op_key.p2wpkh_script() }], None),
            a1_tx,
        ],
        portal_proofs: vec![],
    };
    let (_, undo2) = state.apply_block(&b2).unwrap();
    assert_eq!(state.utxos[&alice_op].first_pool_id(), Some(0));
    assert_eq!(state.pool_roots, vec![r1]);
    assert_eq!(state.pool_sequence.len(), 1);

    // Reorg back 1 block -> state MUST match height 1 identically!
    state.revert_block(undo2);
    assert_eq!(state.height, 1);
    assert_eq!(state.tip_hash, tip_h1);
    assert_eq!(state.utxos.len(), utxo_count_h1);
    assert_eq!(state.utxos[&alice_op].first_pool_id(), None);
    assert!(state.pool_roots.is_empty());
    assert!(state.pool_sequence.is_empty());
}

#[test]
fn test_pool_anchor_after_cutoff_directly_rejected() {
    let params = ChainParams {
        h_start: 1,
        epoch_interval: 10,
        h_cut: 2,
        h_pq_active: 2,
        block_subsidy: SUBSIDY,
        coinbase_maturity: DEFAULT_COINBASE_MATURITY,
        ..ChainParams::default()
    };
    let alice_key = LegacyKeyPair::from_seed_label("alice");
    let op_key = LegacyKeyPair::from_seed_label("op");
    let alice_op = make_genesis_outpoint(2);
    let op_op = make_genesis_outpoint(4);

    let mut state = ChainState::new(
        params.clone(),
        vec![
            (
                alice_op,
                TxOutput {
                    value: 1_000_000_000,
                    script_pubkey: alice_key.p2wpkh_script(),
                },
            ),
            (
                op_op,
                TxOutput {
                    value: 100_000_000,
                    script_pubkey: op_key.p2wpkh_script(),
                },
            ),
        ],
    );

    // Block 1: Epoch 0 + pre-funded carrier BEFORE cutoff
    let u0 = state.utxos[&op_op].output.clone();
    let c1_tx = build_carrier_funding_tx(op_op, &u0, &op_key, 0, 1_000);
    let c1_op = OutPoint { txid: c1_tx.txid(), vout: 0 };
    let ch1_op = OutPoint { txid: c1_tx.txid(), vout: 1 };
    let b1 = Block {
        height: 1,
        prev_hash: state.tip_hash,
        transactions: vec![
            make_coinbase(1, vec![TxOutput { value: SUBSIDY + 1_000, script_pubkey: op_key.p2wpkh_script() }], None),
            c1_tx,
        ],
        portal_proofs: vec![],
    };
    assert_apply_softfork_implies_legacy(&mut state, &b1);

    // Block 2 (`h_cut`): empty cutoff block
    let b2 = Block {
        height: 2,
        prev_hash: state.tip_hash,
        transactions: vec![make_coinbase(2, vec![TxOutput { value: SUBSIDY, script_pubkey: op_key.p2wpkh_script() }], None)],
        portal_proofs: vec![],
    };
    assert_apply_softfork_implies_legacy(&mut state, &b2);

    // Block 3 (`h_cut + 1`): try anchoring a valid STARK pool AFTER cutoff -> REJECTED!
    let ep0 = state.epochs[&0].clone();
    let aidx = ep0.find_index(&alice_op).unwrap();
    let aseed = tagged_hash("s", b"alice");
    let mut p1 = PoolCoordinator::new(&ep0, params.h_cut);
    p1.submit_round1(aidx, alice_op, WotsKeyPair::derive(aseed, alice_op).pk_hash).unwrap();
    let (r1, pr1) = p1.finalize_round1().unwrap();
    let (_, cp1) = client_round2_sign_and_prove(&ep0, aidx, &alice_key, aseed, r1, pr1[&aidx].clone(), params.h_cut).unwrap();
    p1.submit_round2(cp1).unwrap();
    let ch1_u = state.utxos[&ch1_op].output.clone();
    let (a1_tx, _, _) = p1.finalize_anchor_tx(c1_op, 0, ch1_op, &ch1_u, &op_key, op_key.p2wpkh_script(), 5_000, REALISTIC_STARK_PROOF_BYTES).unwrap();
    let b3 = Block {
        height: 3,
        prev_hash: state.tip_hash,
        transactions: vec![
            make_coinbase(3, vec![TxOutput { value: SUBSIDY + 5_000, script_pubkey: op_key.p2wpkh_script() }], None),
            a1_tx,
        ],
        portal_proofs: vec![],
    };
    assert_eq!(
        state.validate_block_softfork(&b3),
        Err(ValidationError::PoolAnchorAfterCutoff(1))
    );
}

#[test]
fn test_reorg_same_block_portal_cpfp_leaves_no_ghost_utxo() {
    // Regression test discovered while formalizing Theorem 5b in Lean 4:
    // Reverting a block containing `Tx_portal` (creating `OP_2`) + same-block CPFP child
    // (spending `OP_2`) MUST purge the intrablock `OP_2` output rather than resurrecting it.
    let mut f = setup_post_cutoff_fixture();
    let bob_falcon = FalconKeyPair::generate(&mut f.rng);
    let utxo_keys_before: Vec<OutPoint> = f.state.utxos.keys().copied().collect();
    let tip_before = f.state.tip_hash;
    let height_before = f.state.height;

    let bob_op2_outpoint = OutPoint {
        txid: f.bob_bundle.tx_portal.txid(),
        vout: 0,
    };
    let bob_op2_output = f.bob_bundle.tx_portal.outputs[0].clone();
    let bob_cpfp = make_wots_spend(
        bob_op2_outpoint,
        &bob_op2_output,
        &f.bob_bundle.wots_key,
        vec![TxOutput {
            value: bob_op2_output.value - 10_000,
            script_pubkey: bob_falcon.script_pubkey(),
        }],
    );

    let mut b4 = Block {
        height: 4,
        prev_hash: f.state.tip_hash,
        transactions: vec![
            make_coinbase(
                4,
                vec![TxOutput {
                    value: SUBSIDY + 10_000,
                    script_pubkey: f.miner_falcon.script_pubkey(),
                }],
                None,
            ),
            f.bob_bundle.tx_portal.clone(),
            bob_cpfp,
        ],
        portal_proofs: vec![PortalProofEntry {
            txid: f.bob_bundle.tx_portal.txid(),
            pool_root: f.bob_bundle.pool_root,
            smt_proof: f.bob_bundle.pool_smt_proof.clone(),
        }],
    };
    let c = b4.portal_proofs_commitment();
    b4.transactions[0].outputs.push(TxOutput {
        value: 0,
        script_pubkey: portal_ext_coinbase_script(c),
    });

    let (_, undo4) = f.state.apply_block(&b4).unwrap();
    assert!(!f.state.utxos.contains_key(&f.bob_op));
    assert!(!f.state.utxos.contains_key(&bob_op2_outpoint));

    // Revert the same-block CPFP block -> exact pre-block UTXO set, ZERO ghost OP_2!
    f.state.revert_block(undo4);
    assert_eq!(f.state.height, height_before);
    assert_eq!(f.state.tip_hash, tip_before);
    assert!(!f.state.utxos.contains_key(&bob_op2_outpoint));
    assert_eq!(f.state.utxos[&f.bob_op].first_pool_id(), Some(0));
    let utxo_keys_after: Vec<OutPoint> = f.state.utxos.keys().copied().collect();
    assert_eq!(utxo_keys_after, utxo_keys_before);
}

#[test]
fn test_old_bag_merkle_equivocation_succeeds_vs_new_smt_blocks_malicious_pool_later_spend() {
    // =========================================================================
    // Direct validation of audit finding A-C1 (Old Bag-Merkle vs. New 28-Level SMT):
    //
    // PART A (OLD SCHEME FAILS!):
    //   Under a plain binary Merkle tree `R_pool_old`, a malicious coordinator inserts TWO leaves
    //   for Alice's UTXO:
    //     - Leaf 0: `(alice_op, alice_wots)`  (given to Alice in Round 1 -> Alice verifies!)
    //     - Leaf 1: `(alice_op, evil_wots)`   (hidden "dropout" leaf -> never needs a Round-2 proof!)
    //   Post-Q-Day, a CRQC breaks Alice's legacy key, forges `Tx_portal'` sending Alice's coin to
    //   `evil_wots` under `R_pool_old`, presents Leaf 1's valid Merkle proof, and immediately
    //   spends the resulting OP_2 output to `attacker_falcon`!
    //
    // PART B (NEW 28-LEVEL SMT PASSES — ATTACK 100% IMPOSSIBLE!):
    //   Under the 28-level canonical SMT keyed strictly by `epoch_index`:
    //   1. Slot `alice_idx` can hold ONLY ONE leaf (`alice_wots`).
    //   2. Even if the malicious coordinator hides `(other_idx, alice_op, evil_wots)` in ANOTHER
    //      slot `other_idx != alice_idx` as a dropout leaf in the SAME `R_pool_smt`, post-cutoff
    //      consensus checks the SMT strictly at `bound.epoch_index == alice_idx`!
    //   3. Neither `other_idx`'s proof nor `alice_idx`'s proof can authorize `evil_wots`.
    //   4. Even if the malicious pool publishes Alice's honest `Tx_portal` to `alice_wots`, any
    //      subsequent spend of `(tx_portal.txid(), 0)` without Alice's WOTS secret is rejected!
    // =========================================================================
    let mut rng = ChaCha20Rng::seed_from_u64(4242);
    let attacker_falcon = FalconKeyPair::generate(&mut rng);
    let mut f = setup_post_cutoff_fixture();

    let alice_wots_pk = f.alice_bundle.wots_key.pk_hash;
    let evil_wots = WotsKeyPair::derive(tagged_hash("evil-pool", b"backdoor"), f.alice_op);
    assert_ne!(alice_wots_pk, evil_wots.pk_hash);

    // ---------- PART A: Demonstrate OLD bag-of-leaves Merkle tree attack SUCCEEDS ----------
    let old_leaf_alice = legacy_bag_pool_leaf(&f.alice_op, &alice_wots_pk);
    let old_leaf_evil = legacy_bag_pool_leaf(&f.alice_op, &evil_wots.pk_hash);
    let old_bag_tree = MerkleTree::from_leaf_hashes(vec![old_leaf_alice, old_leaf_evil]);
    let old_r_pool = old_bag_tree.root();

    // Alice honestly verifies her Round-1 branch for Leaf 0 against `old_r_pool` -> PASSES!
    let old_alice_proof = old_bag_tree.proof(0).unwrap();
    assert!(MerkleTree::verify(&old_leaf_alice, &old_alice_proof, &old_r_pool));

    // Post-Q-Day: Malicious pool + CRQC uses hidden dropout Leaf 1 against the EXACT SAME `old_r_pool`!
    let old_evil_proof = old_bag_tree.proof(1).unwrap();
    assert!(MerkleTree::verify(&old_leaf_evil, &old_evil_proof, &old_r_pool));

    // CRQC forges Alice's legacy sig on `evil_portal` paying to `evil_wots`, and pool immediately
    // spends the OP_2 output with `evil_wots` to `attacker_falcon` — BOTH verify under old rules!
    let alice_utxo = f.state.utxos[&f.alice_op].output.clone();
    let mut old_evil_portal = Transaction::new_unsigned_portal(
        f.alice_op,
        alice_utxo.value,
        evil_wots.pk_hash,
        old_r_pool,
        f.state.params.h_cut,
    );
    let old_sh = old_evil_portal.legacy_sighash(0, &alice_utxo);
    f.alice_key
        .sign_legacy_input(&mut old_evil_portal.inputs[0], &alice_utxo, &old_sh);
    let old_op2 = OutPoint {
        txid: old_evil_portal.txid(),
        vout: 0,
    };
    let old_steal_spend = make_wots_spend(
        old_op2,
        &old_evil_portal.outputs[0],
        &evil_wots,
        vec![TxOutput {
            value: alice_utxo.value - 5_000,
            script_pubkey: attacker_falcon.script_pubkey(),
        }],
    );
    let steal_sh = old_steal_spend.pq_sighash(0, std::slice::from_ref(&old_evil_portal.outputs[0]));
    let Witness::Op2Wots { pub_seed, wots_sig } = &old_steal_spend.inputs[0].witness else {
        unreachable!();
    };
    assert!(verify_wots(pub_seed, &steal_sh, wots_sig, &evil_wots.pk_hash));

    // ---------- PART B: Prove NEW 28-level SMT + consensus BLOCKS THE EXACT SAME ATTACK ----------
    // Build a malicious pool that puts Alice's honest leaf at `alice_idx` AND hides a rogue
    // `(evil_slot, alice_op, evil_wots)` dropout leaf at a different unused slot `evil_slot`!
    let alice_idx = f.alice_bundle.epoch_index;
    let evil_slot = 777u32;
    assert_ne!(alice_idx, evil_slot);

    let mut malicious_entries = std::collections::BTreeMap::new();
    malicious_entries.insert(
        alice_idx,
        pool_smt_leaf(alice_idx, &f.alice_op, &alice_wots_pk),
    );
    // Malicious coordinator sneaks a hidden dropout leaf for `f.alice_op -> evil_wots` at `evil_slot`!
    malicious_entries.insert(
        evil_slot,
        pool_smt_leaf(evil_slot, &f.alice_op, &evil_wots.pk_hash),
    );
    let malicious_smt = SparseMerkleTree::from_entries(&malicious_entries).unwrap();
    let mal_root = malicious_smt.root();

    // Alice's honest Round-1 proof verifies at `alice_idx`, AND the hidden dropout proof verifies at `evil_slot`!
    let mal_alice_proof = malicious_smt.proof(alice_idx).unwrap();
    let mal_evil_proof = malicious_smt.proof(evil_slot).unwrap();
    assert!(SparseMerkleTree::verify(
        &pool_smt_leaf(alice_idx, &f.alice_op, &alice_wots_pk),
        &mal_alice_proof,
        &mal_root
    ));
    assert!(SparseMerkleTree::verify(
        &pool_smt_leaf(evil_slot, &f.alice_op, &evil_wots.pk_hash),
        &mal_evil_proof,
        &mal_root
    ));

    // Bind Alice's UTXO in consensus directly to this malicious pool's winning root at `(pool_id=0, alice_idx)`!
    let bound_pid = f.state.utxos[&f.alice_op].first_pool.unwrap().pool_id;
    assert_eq!(f.state.utxos[&f.alice_op].first_pool.unwrap().epoch_index, alice_idx);
    f.state.pool_roots[bound_pid as usize] = mal_root;

    // Post-Q-Day CRQC forges `Tx_portal'` redirecting Alice's coin to `evil_wots` under `mal_root`!
    let mut forged_portal = Transaction::new_unsigned_portal(
        f.alice_op,
        alice_utxo.value,
        evil_wots.pk_hash,
        mal_root,
        f.state.params.h_cut,
    );
    let sh_forged = forged_portal.legacy_sighash(0, &alice_utxo);
    f.alice_key
        .sign_legacy_input(&mut forged_portal.inputs[0], &alice_utxo, &sh_forged);

    // Attempt B1: Supply the hidden dropout's genuine SMT proof at `evil_slot` -> REJECTED!
    let mut blk_b1 = Block {
        height: 4,
        prev_hash: f.state.tip_hash,
        transactions: vec![
            make_coinbase(
                4,
                vec![TxOutput {
                    value: SUBSIDY,
                    script_pubkey: f.miner_falcon.script_pubkey(),
                }],
                None,
            ),
            forged_portal.clone(),
        ],
        portal_proofs: vec![PortalProofEntry {
            txid: forged_portal.txid(),
            pool_root: mal_root,
            smt_proof: mal_evil_proof,
        }],
    };
    let c_b1 = blk_b1.portal_proofs_commitment();
    blk_b1.transactions[0].outputs.push(TxOutput {
        value: 0,
        script_pubkey: portal_ext_coinbase_script(c_b1),
    });
    assert_eq!(
        f.state.validate_block_softfork(&blk_b1),
        Err(ValidationError::InvalidPortalMerkleProof {
            tx_idx: 1,
            txid: forged_portal.txid(),
        })
    );

    // Attempt B2: Supply `alice_idx`'s SMT proof for `evil_wots` -> REJECTED!
    let mut blk_b2 = Block {
        height: 4,
        prev_hash: f.state.tip_hash,
        transactions: vec![
            make_coinbase(
                4,
                vec![TxOutput {
                    value: SUBSIDY,
                    script_pubkey: f.miner_falcon.script_pubkey(),
                }],
                None,
            ),
            forged_portal.clone(),
        ],
        portal_proofs: vec![PortalProofEntry {
            txid: forged_portal.txid(),
            pool_root: mal_root,
            smt_proof: mal_alice_proof.clone(),
        }],
    };
    let c_b2 = blk_b2.portal_proofs_commitment();
    blk_b2.transactions[0].outputs.push(TxOutput {
        value: 0,
        script_pubkey: portal_ext_coinbase_script(c_b2),
    });
    assert_eq!(
        f.state.validate_block_softfork(&blk_b2),
        Err(ValidationError::InvalidPortalMerkleProof {
            tx_idx: 1,
            txid: forged_portal.txid(),
        })
    );

    // Attempt B3: Even if the malicious pool publishes a valid `Tx_portal` to `alice_wots` under
    // `mal_root`, trying to spend that `OP_2` output with `evil_wots` (without Alice's WOTS secret)
    // is REJECTED by OP_2 consensus!
    let mut honest_portal = Transaction::new_unsigned_portal(
        f.alice_op,
        alice_utxo.value,
        alice_wots_pk,
        mal_root,
        f.state.params.h_cut,
    );
    let sh_honest = honest_portal.legacy_sighash(0, &alice_utxo);
    f.alice_key
        .sign_legacy_input(&mut honest_portal.inputs[0], &alice_utxo, &sh_honest);
    let honest_op2 = OutPoint {
        txid: honest_portal.txid(),
        vout: 0,
    };
    let evil_wots_2 = WotsKeyPair::derive(tagged_hash("evil-pool", b"backdoor-2"), f.alice_op);
    let bad_cpfp = make_wots_spend(
        honest_op2,
        &honest_portal.outputs[0],
        &evil_wots_2,
        vec![TxOutput {
            value: alice_utxo.value - 5_000,
            script_pubkey: attacker_falcon.script_pubkey(),
        }],
    );
    let mut blk_b3 = Block {
        height: 4,
        prev_hash: f.state.tip_hash,
        transactions: vec![
            make_coinbase(
                4,
                vec![TxOutput {
                    value: SUBSIDY + 5_000,
                    script_pubkey: f.miner_falcon.script_pubkey(),
                }],
                None,
            ),
            honest_portal.clone(),
            bad_cpfp,
        ],
        portal_proofs: vec![PortalProofEntry {
            txid: honest_portal.txid(),
            pool_root: mal_root,
            smt_proof: mal_alice_proof,
        }],
    };
    let c_b3 = blk_b3.portal_proofs_commitment();
    blk_b3.transactions[0].outputs.push(TxOutput {
        value: 0,
        script_pubkey: portal_ext_coinbase_script(c_b3),
    });
    assert_eq!(
        f.state.validate_block_softfork(&blk_b3),
        Err(ValidationError::InvalidWotsSignature {
            tx_idx: 2,
            input_idx: 0,
        })
    );
}

#[test]
fn test_audit_regressions_overflow_bip30_portal_seq_marker_alias_maturity_and_wots_reuse() {
    let f = setup_post_cutoff_fixture();

    // 1. A-C3: Unchecked u64 coinbase wrap / MAX_MONEY violation -> cleanly rejected!
    let blk_wrap = Block {
        height: 4,
        prev_hash: f.state.tip_hash,
        transactions: vec![make_coinbase(
            4,
            vec![
                TxOutput {
                    value: u64::MAX - 10,
                    script_pubkey: f.miner_falcon.script_pubkey(),
                },
                TxOutput {
                    value: 11,
                    script_pubkey: f.miner_falcon.script_pubkey(),
                },
            ],
            None,
        )],
        portal_proofs: vec![],
    };
    assert_eq!(
        f.state.validate_block_legacy(&blk_wrap),
        Err(ValidationError::MonetaryRangeViolation { tx_idx: 0 })
    );
    assert_eq!(
        f.state.validate_block_softfork(&blk_wrap),
        Err(ValidationError::MonetaryRangeViolation { tx_idx: 0 })
    );
    let blk_over_max = Block {
        height: 4,
        prev_hash: f.state.tip_hash,
        transactions: vec![make_coinbase(
            4,
            vec![TxOutput {
                value: MAX_MONEY + 1,
                script_pubkey: f.miner_falcon.script_pubkey(),
            }],
            None,
        )],
        portal_proofs: vec![],
    };
    assert_eq!(
        f.state.validate_block_softfork(&blk_over_max),
        Err(ValidationError::MonetaryRangeViolation { tx_idx: 0 })
    );

    // 2. A-H5: BIP-30 duplicate coinbase outpoint collision -> rejected before overwrite!
    let existing_cb_op = f
        .state
        .utxos
        .iter()
        .find(|(_, u)| u.is_coinbase && u.creation_height == 3)
        .map(|(op, _)| *op)
        .expect("block 3 coinbase exists");
    let exact_dup_cb = make_coinbase(
        3,
        vec![f.state.utxos[&existing_cb_op].output.clone()],
        None,
    );
    assert_eq!(exact_dup_cb.txid(), existing_cb_op.txid);
    let blk_bip30 = Block {
        height: 4,
        prev_hash: f.state.tip_hash,
        transactions: vec![exact_dup_cb],
        portal_proofs: vec![],
    };
    assert_eq!(
        f.state.validate_block_softfork(&blk_bip30),
        Err(ValidationError::DuplicateOutpoint {
            tx_idx: 0,
            outpoint: existing_cb_op,
        })
    );

    // 3. A-M1: Portal with sequence == u32::MAX -> REJECTED!
    let alice_utxo = f.state.utxos[&f.alice_op].output.clone();
    let mut bad_seq_portal = f.alice_bundle.tx_portal.clone();
    bad_seq_portal.inputs[0].sequence = u32::MAX;
    let sh_bad_seq = bad_seq_portal.legacy_sighash(0, &alice_utxo);
    f.alice_key
        .sign_legacy_input(&mut bad_seq_portal.inputs[0], &alice_utxo, &sh_bad_seq);
    let mut blk_bad_seq = Block {
        height: 4,
        prev_hash: f.state.tip_hash,
        transactions: vec![
            make_coinbase(
                4,
                vec![TxOutput {
                    value: SUBSIDY,
                    script_pubkey: f.miner_falcon.script_pubkey(),
                }],
                None,
            ),
            bad_seq_portal.clone(),
        ],
        portal_proofs: vec![PortalProofEntry {
            txid: bad_seq_portal.txid(),
            pool_root: f.alice_bundle.pool_root,
            smt_proof: f.alice_bundle.pool_smt_proof.clone(),
        }],
    };
    let c_bs = blk_bad_seq.portal_proofs_commitment();
    blk_bad_seq.transactions[0].outputs.push(TxOutput {
        value: 0,
        script_pubkey: portal_ext_coinbase_script(c_bs),
    });
    assert_eq!(
        f.state.validate_block_softfork(&blk_bad_seq),
        Err(ValidationError::InvalidPortalTxStructure(1))
    );

    // 4. Same-bytes / same-verdict invariant for reserved `OP_2 <POOL_ANCHOR_MARKER_HASH>`:
    //    `PoolAnchorMarker` and `Op2WotsPortal(pool_anchor_marker_hash())` serialize identically on
    //    the wire, so they MUST receive the exact same consensus verdict at every height/value!
    assert!(!ScriptPubKey::PoolAnchorMarker.is_clean_pq());
    assert!(!ScriptPubKey::Op2WotsPortal(pool_anchor_marker_hash()).is_clean_pq());
    assert_eq!(
        ScriptPubKey::PoolAnchorMarker.to_bytes(),
        ScriptPubKey::Op2WotsPortal(pool_anchor_marker_hash()).to_bytes()
    );
    let blk_alias = Block {
        height: 4,
        prev_hash: f.state.tip_hash,
        transactions: vec![make_coinbase(
            4,
            vec![TxOutput {
                value: SUBSIDY,
                script_pubkey: ScriptPubKey::Op2WotsPortal(pool_anchor_marker_hash()),
            }],
            None,
        )],
        portal_proofs: vec![],
    };
    let blk_marker = Block {
        height: 4,
        prev_hash: f.state.tip_hash,
        transactions: vec![make_coinbase(
            4,
            vec![TxOutput {
                value: SUBSIDY,
                script_pubkey: ScriptPubKey::PoolAnchorMarker,
            }],
            None,
        )],
        portal_proofs: vec![],
    };
    assert_eq!(
        f.state.validate_block_softfork(&blk_alias),
        f.state.validate_block_softfork(&blk_marker)
    );
    assert_eq!(
        f.state.validate_block_softfork(&blk_alias),
        Err(ValidationError::PoolAnchorAfterCutoff(0))
    );

    // 5. A-H2 & A-L1: Empty MerkleTree & position-bound leaf_index check!
    let empty_mt = MerkleTree::from_leaf_hashes(vec![]);
    assert_eq!(empty_mt.len(), 0);
    assert!(empty_mt.is_empty());
    assert!(empty_mt.proof(0).is_none());

    let leaves: Vec<Hash32> = (0u8..4).map(|i| merkle_leaf_hash(&[i])).collect();
    let mt = MerkleTree::from_leaf_hashes(leaves.clone());
    let mut tampered_proof = mt.proof(1).unwrap();
    assert!(MerkleTree::verify_with_leaf_count(
        &leaves[1],
        &tampered_proof,
        &mt.root(),
        4
    ));
    tampered_proof.leaf_index = 2; // wrong index with original side flags!
    assert!(!MerkleTree::verify(&leaves[1], &tampered_proof, &mt.root()));

    // 6. A-H4: WOTS+ single-use guard & Debug redaction!
    let wots_guard = WotsKeyPair::derive(tagged_hash("guard", b"secret-seed"), f.alice_op);
    let dbg_str = format!("{:?}", wots_guard);
    assert!(dbg_str.contains("[REDACTED]"));
    let d1 = tagged_hash("msg", b"first");
    let d2 = tagged_hash("msg", b"second");
    let s1 = wots_guard.sign_once(&d1).unwrap();
    let s1_retry = wots_guard.sign_once(&d1).unwrap(); // idempotent retry on SAME digest OK!
    assert_eq!(s1, s1_retry);
    assert!(wots_guard.sign_once(&d2).is_err()); // different digest REFUSED!

    // 7. A-H3: Coinbase maturity enforced (depth < 100 rejected)!
    let legacy_cb_op = f
        .state
        .utxos
        .iter()
        .find(|(_, u)| u.is_coinbase && u.output.script_pubkey.is_legacy_spendable())
        .map(|(op, _)| *op)
        .expect("legacy coinbase exists");
    let cb_utxo = f.state.utxos[&legacy_cb_op].output.clone();
    let cb_age = 4 - f.state.utxos[&legacy_cb_op].creation_height;
    let op_key = LegacyKeyPair::from_seed_label("op");
    let immature_spend = make_legacy_spend(
        legacy_cb_op,
        &cb_utxo,
        &op_key,
        vec![TxOutput {
            value: cb_utxo.value - 1_000,
            script_pubkey: op_key.p2wpkh_script(),
        }],
    );
    let blk_immature = Block {
        height: 4,
        prev_hash: f.state.tip_hash,
        transactions: vec![
            make_coinbase(
                4,
                vec![TxOutput {
                    value: SUBSIDY + 1_000,
                    script_pubkey: f.miner_legacy.p2wpkh_script(),
                }],
                None,
            ),
            immature_spend,
        ],
        portal_proofs: vec![],
    };
    assert!(matches!(
        f.state.validate_block_legacy(&blk_immature),
        Err(ValidationError::ImmatureCoinbaseSpend {
            tx_idx: 1,
            age,
            required: 100,
            ..
        }) if age == cb_age
    ));

    // 8. A-M6 & A-M7: Golomb-Rice impossible count rejected before alloc & frozen PoolCoordinator!
    let mut bad_gr = Vec::new();
    bad_gr.extend_from_slice(&1_000_000u32.to_le_bytes()); // epoch_size
    bad_gr.extend_from_slice(&500_000u32.to_le_bytes()); // claims 500k indices
    bad_gr.push(4); // p = 4 -> needs >= 2.5M bits
    bad_gr.push(0x00); // only 1 byte payload!
    assert_eq!(decode_indices(&bad_gr, 1_000_000), Err(CodecError::UnexpectedEof));

    let ep0 = f.state.epochs[&0].clone();
    let mut coord = PoolCoordinator::new(&ep0, f.state.params.h_cut);
    let aidx = ep0.find_index(&f.alice_op).unwrap();
    coord
        .submit_round1(aidx, f.alice_op, f.alice_bundle.wots_key.pk_hash)
        .unwrap();
    let _ = coord.finalize_round1_root().unwrap();
    assert_eq!(
        coord.submit_round1(aidx, f.alice_op, f.alice_bundle.wots_key.pk_hash),
        Err(PoolError::Round1AlreadyClosed)
    );
    assert_eq!(coord.finalize_round1_root(), Err(PoolError::Round1AlreadyClosed));
}

#[test]
fn test_round2_audit_regressions_sequence_wots_clone_smt_vectors_chain_id_and_schedule() {
    use std::collections::BTreeMap;
    use qntmportal_sim::merkle::{SMT_DEPTH, SMT_MAX_LEAVES};
    use qntmportal_sim::pool::{prove_client_circuit, verify_pool_stark_proof_for_chain, default_chain_id};
    use qntmportal_sim::types::{BLOCK_HEADER_WEIGHT, PORTAL_CANONICAL_SEQUENCE, SmtProof};

    let f = setup_post_cutoff_fixture();

    // 1. R2-H1: Portal with alternate non-final sequence (0xfffffffd != 0xfffffffe) MUST be rejected
    //    both in the proving circuit AND in consensus (eliminates CRQC parent-txid malleability &
    //    ensures BIP-68 disable bit 31 is set)!
    let alice_utxo = f.state.utxos[&f.alice_op].output.clone();
    let mut alt_seq_portal = f.alice_bundle.tx_portal.clone();
    assert_eq!(alt_seq_portal.inputs[0].sequence, PORTAL_CANONICAL_SEQUENCE);
    alt_seq_portal.inputs[0].sequence = 0xffff_fffd; // non-final, yet NOT canonical 0xfffffffe!
    let sh_alt = alt_seq_portal.legacy_sighash(0, &alice_utxo);
    f.alice_key
        .sign_legacy_input(&mut alt_seq_portal.inputs[0], &alice_utxo, &sh_alt);
    assert_ne!(alt_seq_portal.txid(), f.alice_bundle.tx_portal.txid());

    let ep0 = f.state.epochs[&0].clone();
    let aidx = ep0.find_index(&f.alice_op).unwrap();
    let ep_proof = ep0.merkle_proof(aidx).unwrap();
    assert_eq!(
        prove_client_circuit(
            &ep0,
            &ep_proof,
            aidx,
            &alt_seq_portal,
            f.alice_bundle.wots_key.pk_hash,
            f.alice_bundle.pool_root,
            &f.alice_bundle.pool_smt_proof,
            f.state.params.h_cut,
        )
        .unwrap_err(),
        PoolError::InvalidPortalStructure
    );

    let mut blk_alt_seq = Block {
        height: 4,
        prev_hash: f.state.tip_hash,
        transactions: vec![
            make_coinbase(
                4,
                vec![TxOutput {
                    value: SUBSIDY,
                    script_pubkey: f.miner_falcon.script_pubkey(),
                }],
                None,
            ),
            alt_seq_portal.clone(),
        ],
        portal_proofs: vec![PortalProofEntry {
            txid: alt_seq_portal.txid(),
            pool_root: f.alice_bundle.pool_root,
            smt_proof: f.alice_bundle.pool_smt_proof.clone(),
        }],
    };
    let c_alt = blk_alt_seq.portal_proofs_commitment();
    blk_alt_seq.transactions[0].outputs.push(TxOutput {
        value: 0,
        script_pubkey: portal_ext_coinbase_script(c_alt),
    });
    assert_eq!(
        f.state.validate_block_softfork(&blk_alt_seq),
        Err(ValidationError::InvalidPortalTxStructure(1))
    );

    // 2. R2-H2: Cloning WotsKeyPair / UserPortalBundle shares ONE atomic single-use guard!
    let w_orig = WotsKeyPair::derive(tagged_hash("r2", b"shared-guard"), f.alice_op);
    let w_clone = w_orig.clone();
    let m1 = tagged_hash("msg", b"one");
    let m2 = tagged_hash("msg", b"two");
    let sig_orig = w_orig.sign_once(&m1).unwrap();
    assert_eq!(w_clone.sign_once(&m1).unwrap(), sig_orig); // same digest OK on clone
    assert!(w_clone.sign_once(&m2).is_err()); // different digest BLOCKED across clones!

    // 3. R2-H3: Block::total_weight includes header framing, and malformed SmtProof shape is rejected
    //    BEFORE allocation or hashing!
    assert!(blk_alt_seq.total_weight() > BLOCK_HEADER_WEIGHT);
    let bad_smt_proof = SmtProof {
        epoch_index: aidx,
        non_empty_mask: 0x0fff_ffff, // claims 28 siblings
        siblings: vec![[0x11; 32]; 29], // 29 > SMT_DEPTH!
    };
    assert!(bad_smt_proof.validate_shape().is_err());
    assert!(bad_smt_proof.try_serialize_canonical().is_err());
    let blk_bad_smt = Block {
        height: 4,
        prev_hash: f.state.tip_hash,
        transactions: vec![make_coinbase(
            4,
            vec![TxOutput {
                value: SUBSIDY,
                script_pubkey: f.miner_falcon.script_pubkey(),
            }],
            None,
        )],
        portal_proofs: vec![PortalProofEntry {
            txid: [0xaa; 32],
            pool_root: f.alice_bundle.pool_root,
            smt_proof: bad_smt_proof,
        }],
    };
    assert_eq!(
        f.state.validate_block_softfork(&blk_bad_smt),
        Err(ValidationError::MissingPortalExtensionCoinbaseCommitment)
    );

    // 4. R2-M1: Simulated STARK binds chain_id AND enforces exact profile byte length!
    let delta = vec![0x01, 0x02, 0x03];
    let mut coord = PoolCoordinator::new(&ep0, f.state.params.h_cut);
    let aseed = tagged_hash("r2-stark", b"a");
    coord
        .submit_round1(aidx, f.alice_op, WotsKeyPair::derive(aseed, f.alice_op).pk_hash)
        .unwrap();
    let (r_p, pr_p) = coord.finalize_round1().unwrap();
    let (_, cp_p) = client_round2_sign_and_prove(
        &ep0,
        aidx,
        &f.alice_key,
        aseed,
        r_p,
        pr_p[&aidx].clone(),
        f.state.params.h_cut,
    )
    .unwrap();
    coord.submit_round2(cp_p).unwrap();
    let op_key = LegacyKeyPair::from_seed_label("stark-op");
    let carrier_op = make_genesis_outpoint(90);
    let fee_op = make_genesis_outpoint(91);
    let fee_utxo = TxOutput {
        value: 50_000,
        script_pubkey: op_key.p2wpkh_script(),
    };
    let (anchor_tx, root_p, _) = coord
        .finalize_anchor_tx(
            carrier_op,
            0,
            fee_op,
            &fee_utxo,
            &op_key,
            op_key.p2wpkh_script(),
            5_000,
            1024,
        )
        .unwrap();
    let Witness::PoolAnchor {
        epoch_id: a_eid,
        bitmask_delta: a_delta,
        stark_proof: a_stark,
        ..
    } = &anchor_tx.inputs[0].witness
    else {
        panic!("expected PoolAnchor witness");
    };
    assert!(verify_pool_stark_proof_for_chain(
        &default_chain_id(),
        *a_eid,
        &ep0.root,
        &root_p,
        a_delta,
        f.state.params.h_cut,
        a_stark,
        1024,
    ));
    // Wrong proof length (profile expects REALISTIC_STARK_PROOF_BYTES) -> REJECTED!
    assert!(!verify_pool_stark_proof_for_chain(
        &default_chain_id(),
        *a_eid,
        &ep0.root,
        &root_p,
        a_delta,
        f.state.params.h_cut,
        a_stark,
        REALISTIC_STARK_PROOF_BYTES,
    ));
    // Wrong chain_id -> REJECTED!
    let other_chain = tagged_hash("QuantumPortal/chain-id", b"testnet-v1");
    assert!(!verify_pool_stark_proof_for_chain(
        &other_chain,
        *a_eid,
        &ep0.root,
        &root_p,
        a_delta,
        f.state.params.h_cut,
        a_stark,
        1024,
    ));
    let _ = delta;

    // 5. R2-M3 & R2-M4 & R2-L4 & R2-L5: Phase schedule bounds, positive-value carrier rejection,
    //    empty coinbase witness check, and accurate pre-activation BlockSummary fees!
    assert!(ChainState::try_new(
        ChainParams {
            h_start: 5,
            h_cut: 5, // invalid: must be h_start < h_cut
            h_pq_active: 5,
            ..ChainParams::default()
        },
        vec![]
    )
    .is_err());
    assert!(ChainState::try_new(
        ChainParams {
            h_start: 1,
            h_cut: 5,
            h_pq_active: 4, // invalid: must be h_pq_active >= h_cut
            ..ChainParams::default()
        },
        vec![]
    )
    .is_err());

    let pre_key = LegacyKeyPair::from_seed_label("pre-active");
    let pre_op = make_genesis_outpoint(99);
    let mut pre_state = ChainState::try_new(
        ChainParams {
            h_start: 5,
            epoch_interval: 5,
            h_cut: 20,
            h_pq_active: 20,
            block_subsidy: SUBSIDY,
            ..ChainParams::default()
        },
        vec![
            (
                pre_op,
                TxOutput {
                    value: 100_000,
                    script_pubkey: pre_key.p2wpkh_script(),
                },
            ),
            // Genesis Op2WotsPortal(marker_hash) canonicalizes to PoolAnchorMarker!
            (
                make_genesis_outpoint(100),
                TxOutput {
                    value: 0,
                    script_pubkey: ScriptPubKey::Op2WotsPortal(pool_anchor_marker_hash()),
                },
            ),
        ],
    )
    .unwrap();
    assert_eq!(
        pre_state.utxos[&make_genesis_outpoint(100)].output.script_pubkey,
        ScriptPubKey::PoolAnchorMarker
    );

    // Non-empty coinbase witness rejected (R2-L4)!
    let mut bad_cb_wit = Block {
        height: 1,
        prev_hash: pre_state.tip_hash,
        transactions: vec![make_coinbase(
            1,
            vec![TxOutput {
                value: SUBSIDY,
                script_pubkey: pre_key.p2wpkh_script(),
            }],
            None,
        )],
        portal_proofs: vec![],
    };
    bad_cb_wit.transactions[0].inputs[0].witness = Witness::P2TR { sig: [0x55; 64] };
    assert_eq!(
        pre_state.validate_block_legacy(&bad_cb_wit),
        Err(ValidationError::InvalidCoinbaseWitness)
    );

    // Pre-activation block summary reports real legacy fees & coinbase (R2-L5)!
    let spend_pre = make_legacy_spend(
        pre_op,
        &pre_state.utxos[&pre_op].output.clone(),
        &pre_key,
        vec![TxOutput {
            value: 97_000,
            script_pubkey: pre_key.p2wpkh_script(),
        }],
    );
    let pre_blk = Block {
        height: 1,
        prev_hash: pre_state.tip_hash,
        transactions: vec![
            make_coinbase(
                1,
                vec![TxOutput {
                    value: SUBSIDY + 3_000,
                    script_pubkey: pre_key.p2wpkh_script(),
                }],
                None,
            ),
            spend_pre,
        ],
        portal_proofs: vec![],
    };
    let (pre_sum, _) = pre_state.apply_block(&pre_blk).unwrap();
    assert_eq!(pre_sum.legacy_tx_count, 1);
    assert_eq!(pre_sum.legacy_fees, 3_000);
    assert_eq!(pre_sum.legacy_coinbase, SUBSIDY + 3_000);

    // Positive-value PoolAnchorMarker rejected during active commit window (R2-M3)!
    let win_state = ChainState::try_new(
        ChainParams {
            h_start: 1,
            epoch_interval: 5,
            h_cut: 10,
            h_pq_active: 10,
            block_subsidy: SUBSIDY,
            ..ChainParams::default()
        },
        vec![],
    )
    .unwrap();
    let pos_marker_blk = Block {
        height: 1,
        prev_hash: win_state.tip_hash,
        transactions: vec![make_coinbase(
            1,
            vec![
                TxOutput {
                    value: 1_000, // non-zero carrier!
                    script_pubkey: ScriptPubKey::PoolAnchorMarker,
                },
                TxOutput {
                    value: SUBSIDY - 1_000,
                    script_pubkey: pre_key.p2wpkh_script(),
                },
            ],
            None,
        )],
        portal_proofs: vec![],
    };
    assert_eq!(
        win_state.validate_block_softfork(&pos_marker_blk),
        Err(ValidationError::InvalidPoolAnchorStructure(0))
    );

    // 6. Explicit 28-level SMT boundary vectors: slots 0, 2^28-1, out-of-range 2^28, mask bit 28!
    let leaf0 = pool_smt_leaf(0, &f.alice_op, &f.alice_bundle.wots_key.pk_hash);
    let max_idx = SMT_MAX_LEAVES - 1;
    let leaf_max = pool_smt_leaf(max_idx, &f.bob_op, &f.bob_bundle.wots_key.pk_hash);
    let mut smt_map = BTreeMap::new();
    smt_map.insert(0u32, leaf0);
    smt_map.insert(max_idx, leaf_max);
    let smt = SparseMerkleTree::from_entries(&smt_map).unwrap();
    let p0 = smt.proof(0).unwrap();
    let pmax = smt.proof(max_idx).unwrap();
    assert!(SparseMerkleTree::verify(&leaf0, &p0, &smt.root()));
    assert!(SparseMerkleTree::verify(&leaf_max, &pmax, &smt.root()));
    // Reject index == 2^28!
    let mut bad_idx_map = BTreeMap::new();
    bad_idx_map.insert(SMT_MAX_LEAVES, leaf0);
    assert!(SparseMerkleTree::from_entries(&bad_idx_map).is_err());
    // Reject mask with bit 28 set!
    let mut bad_mask_p = p0.clone();
    bad_mask_p.non_empty_mask |= 1u32 << SMT_DEPTH;
    bad_mask_p.siblings.push([0x33; 32]);
    assert!(!SparseMerkleTree::verify(&leaf0, &bad_mask_p, &smt.root()));
    // Reject explicitly encoded default empty sibling hash!
    let mut explicit_empty_p = p0.clone();
    explicit_empty_p.non_empty_mask |= 1u32;
    explicit_empty_p.siblings.insert(0, qntmportal_sim::merkle::smt_empty_leaf_hash());
    assert!(!SparseMerkleTree::verify(&leaf0, &explicit_empty_p, &smt.root()));
}

#[test]
fn test_bip_quantum_portal_spec_test_vectors() {
    use std::collections::BTreeMap;
    use qntmportal_sim::golomb::encode_indices;
    use qntmportal_sim::merkle::smt_empty_leaf_hash;
    use qntmportal_sim::pool::EpochSnapshot;

    fn hex_str(bytes: &[u8]) -> String {
        let mut s = String::with_capacity(bytes.len() * 2);
        for &b in bytes {
            use std::fmt::Write;
            let _ = write!(&mut s, "{:02x}", b);
        }
        s
    }

    // Vector 1: Domain-separated tagged constants
    assert_eq!(
        hex_str(&pool_anchor_marker_hash()),
        "ac58f6fa6e5073663da6cd72074006e04c6edcde84a3962d0446d50164ba92f1"
    );
    assert_eq!(
        hex_str(&smt_empty_leaf_hash()),
        "f52f53cd3ca237ae651bf532011098e659890d44af18d0059a116bb6f28ff487"
    );

    // Vector 2: Canonical Epoch Snapshot ordering & root (N_e = 3)
    let op_a = OutPoint { txid: [0x22; 32], vout: 0 };
    let op_b = OutPoint { txid: [0x11; 32], vout: 1 };
    let op_c = OutPoint { txid: [0x11; 32], vout: 0 };
    let ep = EpochSnapshot::build(
        0,
        101,
        vec![
            (op_a, TxOutput { value: 300_000, script_pubkey: ScriptPubKey::P2WPKH([0xaa; 20]) }, 101),
            (op_b, TxOutput { value: 200_000, script_pubkey: ScriptPubKey::P2PKH([0xbb; 20]) }, 100),
            (op_c, TxOutput { value: 100_000, script_pubkey: ScriptPubKey::P2TR([0xcc; 32]) }, 100),
        ],
    );
    assert_eq!(ep.entries[0].outpoint, op_c);
    assert_eq!(ep.entries[1].outpoint, op_b);
    assert_eq!(ep.entries[2].outpoint, op_a);
    assert_eq!(
        hex_str(&ep.root),
        "9d5394fb6be5c6c5b43f7df51df55332026b5871264d5bf7337c6b133b72b55f"
    );

    // Vector 3: Canonical Golomb-Rice Bitmask Delta
    assert_eq!(hex_str(&encode_indices(&[0, 2], 4).unwrap()), "04000000020000000040");
    assert_eq!(
        hex_str(&encode_indices(&[3, 17, 42], 100).unwrap()),
        "6400000003000000041b68"
    );

    // Vector 4: 28-Level Canonical SMT & Compressed Proof
    let wots_alice = WotsKeyPair::derive(tagged_hash("QuantumPortal/test-vector-seed", b"alice-v0"), op_c);
    let wots_bob = WotsKeyPair::derive(tagged_hash("QuantumPortal/test-vector-seed", b"bob-v0"), op_a);
    let leaf0 = pool_smt_leaf(0, &op_c, &wots_alice.pk_hash);
    let leaf2 = pool_smt_leaf(2, &op_a, &wots_bob.pk_hash);
    let mut entries = BTreeMap::new();
    entries.insert(0u32, leaf0);
    entries.insert(2u32, leaf2);
    let smt = SparseMerkleTree::from_entries(&entries).unwrap();
    let proof0 = smt.proof(0).unwrap();
    assert!(SparseMerkleTree::verify(&leaf0, &proof0, &smt.root()));
    assert_eq!(
        hex_str(&wots_alice.pub_seed),
        "e3f29c23963365fc6e850e07409a49273808c5db01af99588866959878f9300e"
    );
    assert_eq!(
        hex_str(&wots_alice.pk_hash),
        "f93a0b52884bf193fdc6db68d5f7552b35825a9152a4c26789a586e24a185752"
    );
    assert_eq!(
        hex_str(&leaf0),
        "abf87515379b1b20a78a5c2a74e5fe5c303779b017858c222af78520d57cfb20"
    );
    assert_eq!(
        hex_str(&smt.root()),
        "880645d23dbb2fd2f0156d233aea1e86259f56040fd45f05b9e26f4b966904fe"
    );
    assert_eq!(proof0.epoch_index, 0);
    assert_eq!(proof0.non_empty_mask, 0x0000_0002);
    assert_eq!(proof0.siblings.len(), 1);
    assert_eq!(
        hex_str(&proof0.serialize_canonical()),
        "0000000002000000015042affe69324e22351de57fbb9d47dbea97ef71bb3154f98d4c670bbe7a527b"
    );

    // Vector 5: Canonical Tx_portal, pq_sighash, and QPRT commitment
    let tx_portal = Transaction::new_unsigned_portal(op_c, 100_000, wots_alice.pk_hash, smt.root(), 980_000);
    let portal_txid = tx_portal.txid();
    assert_eq!(
        hex_str(&tx_portal.serialize_base()),
        "020000000111111111111111111111111111111111111111111111111111111111111111110000000000feffffff02a086010000000000225220f93a0b52884bf193fdc6db68d5f7552b35825a9152a4c26789a586e24a1857520000000000000000226a20880645d23dbb2fd2f0156d233aea1e86259f56040fd45f05b9e26f4b966904fe20f40e00"
    );
    assert_eq!(
        hex_str(&portal_txid),
        "779633b30ca816584be302edccf62234760ce424e1bf755f128c1b82d738e3aa"
    );
    let op2_out = tx_portal.outputs[0].clone();
    let bridge_tx = Transaction {
        version: 2,
        inputs: vec![TxInput {
            prevout: OutPoint { txid: portal_txid, vout: 0 },
            script_sig: Vec::new(),
            sequence: 0xffff_fffe,
            witness: Witness::Empty,
        }],
        outputs: vec![TxOutput { value: 99_000, script_pubkey: ScriptPubKey::Op3PqFalcon([0xdd; 32]) }],
        lock_time: 0,
    };
    let pq_sh = bridge_tx.pq_sighash(0, std::slice::from_ref(&op2_out));
    assert_eq!(
        hex_str(&pq_sh),
        "1931081d747cdaa068b3cf5d91bc1ab5607fdaeb7b764e8e0914ec5dae5703e9"
    );
    let wots_sig = wots_alice.sign_once(&pq_sh).unwrap();
    assert_eq!(wots_sig.len(), 1088);
    assert!(verify_wots(&wots_alice.pub_seed, &pq_sh, &wots_sig, &wots_alice.pk_hash));
    let mut bad_wots_sig = wots_sig.clone();
    bad_wots_sig[0] ^= 0x01;
    assert!(!verify_wots(&wots_alice.pub_seed, &pq_sh, &bad_wots_sig, &wots_alice.pk_hash));
    assert_eq!(
        hex_str(&wots_sig[..32]),
        "4101565beff4c5b568b4fe2e73dbb5c06023b47acecbdcf7857591f0ab949baa"
    );
    let wots_sig_sha256: [u8; 32] = {
        use sha2::{Digest, Sha256};
        Sha256::digest(&wots_sig).into()
    };
    assert_eq!(
        hex_str(&wots_sig_sha256),
        "6009317551bd7cc5e1e8143aef81f86b9d95f427654f04495b49700e93a13815"
    );

    let ext_entry = PortalProofEntry {
        txid: portal_txid,
        pool_root: smt.root(),
        smt_proof: proof0,
    };
    let mut ext_payload = Vec::new();
    ext_payload.extend_from_slice(&1u32.to_le_bytes());
    ext_payload.extend_from_slice(&ext_entry.try_serialize_canonical().unwrap());
    assert_eq!(ext_payload.len(), 109);
    assert_eq!(
        hex_str(&ext_payload),
        "01000000779633b30ca816584be302edccf62234760ce424e1bf755f128c1b82d738e3aa880645d23dbb2fd2f0156d233aea1e86259f56040fd45f05b9e26f4b966904fe0000000002000000015042affe69324e22351de57fbb9d47dbea97ef71bb3154f98d4c670bbe7a527b"
    );
    let blk = Block {
        height: 980_001,
        prev_hash: [0u8; 32],
        transactions: vec![],
        portal_proofs: vec![ext_entry],
    };
    assert_eq!(blk.portal_proofs_serialized_len(), 109);
    let qprt_commit = blk.portal_proofs_commitment();
    assert_eq!(
        hex_str(&qprt_commit),
        "4610e9a94a4a1b63a978cfdbe47cdc7efbdc1de9fa247dbc29041e9084255d34"
    );
    assert_eq!(
        hex_str(&portal_ext_coinbase_script(qprt_commit).to_bytes()),
        "6a24515052544610e9a94a4a1b63a978cfdbe47cdc7efbdc1de9fa247dbc29041e9084255d34"
    );
}

#[test]
fn test_bip3_audit_fixes_regression_suite() {
    use qntmportal_sim::golomb::{decode_indices_bounded, encode_indices, CodecError};
    use qntmportal_sim::types::{
        SmtProof, LOCKTIME_THRESHOLD, MAX_PORTAL_PROOFS_EXTENSION_BYTES,
    };

    // 1. Extension serialized size includes the 4-byte LE32 count prefix, so both
    //    `portal_proofs_serialized_len()` and `try_portal_proofs_commitment()` agree at the exact boundary!
    let empty_blk = Block {
        height: 1,
        prev_hash: [0u8; 32],
        transactions: vec![],
        portal_proofs: vec![],
    };
    assert_eq!(empty_blk.portal_proofs_serialized_len(), 4);
    assert!(empty_blk.try_portal_proofs_commitment().is_ok());

    // Each 0-sibling PortalProofEntry is 64 + 9 = 73 bytes; each 1-sibling entry is 64 + 9 + 32 = 105 bytes.
    // Exact boundary tests:
    // - 13,677 * 73 + 15 * 105 + 4 (count header) = 1,000,000 bytes EXACT -> MUST PASS!
    // - 13,690 * 73 +  6 * 105 + 4 (count header) = 1,000,004 bytes (entry sum = 1,000,000, would pass off-by-4!) -> MUST FAIL!
    let entry_0sib = PortalProofEntry {
        txid: [0x11; 32],
        pool_root: [0x22; 32],
        smt_proof: SmtProof {
            epoch_index: 0,
            non_empty_mask: 0,
            siblings: vec![],
        },
    };
    let entry_1sib = PortalProofEntry {
        txid: [0x33; 32],
        pool_root: [0x22; 32],
        smt_proof: SmtProof {
            epoch_index: 1,
            non_empty_mask: 1,
            siblings: vec![[0x44; 32]],
        },
    };
    let mut entries_over = vec![entry_0sib.clone(); 13_690];
    entries_over.extend(std::iter::repeat(entry_1sib.clone()).take(6));
    let blk_over = Block {
        height: 10,
        prev_hash: [0u8; 32],
        transactions: vec![],
        portal_proofs: entries_over,
    };
    assert_eq!(blk_over.portal_proofs_serialized_len(), 1_000_004);
    assert!(blk_over.portal_proofs_serialized_len() > MAX_PORTAL_PROOFS_EXTENSION_BYTES);
    assert!(blk_over.try_portal_proofs_commitment().is_err());

    let mut entries_exact = vec![entry_0sib.clone(); 13_677];
    entries_exact.extend(std::iter::repeat(entry_1sib.clone()).take(15));
    let blk_exact = Block {
        height: 10,
        prev_hash: [0u8; 32],
        transactions: vec![],
        portal_proofs: entries_exact,
    };
    assert_eq!(blk_exact.portal_proofs_serialized_len(), MAX_PORTAL_PROOFS_EXTENSION_BYTES);
    assert!(blk_exact.try_portal_proofs_commitment().is_ok());

    // 2. Wire-identical `PoolAnchorMarker` vs `Op2WotsPortal(marker_hash)` get IDENTICAL verdicts
    //    during the commit window (0-sat allowed for both; non-zero rejected for both)!
    let key = LegacyKeyPair::from_seed_label("same-verdict-key");
    let win_state = ChainState::try_new(
        ChainParams {
            h_start: 1,
            epoch_interval: 5,
            h_cut: 10,
            h_pq_active: 10,
            block_subsidy: SUBSIDY,
            ..ChainParams::default()
        },
        vec![],
    )
    .unwrap();
    let cb_ok_marker = Block {
        height: 1,
        prev_hash: win_state.tip_hash,
        transactions: vec![make_coinbase(
            1,
            vec![
                TxOutput { value: SUBSIDY, script_pubkey: key.p2wpkh_script() },
                TxOutput { value: 0, script_pubkey: ScriptPubKey::PoolAnchorMarker },
            ],
            None,
        )],
        portal_proofs: vec![],
    };
    let cb_ok_alias = Block {
        height: 1,
        prev_hash: win_state.tip_hash,
        transactions: vec![make_coinbase(
            1,
            vec![
                TxOutput { value: SUBSIDY, script_pubkey: key.p2wpkh_script() },
                TxOutput {
                    value: 0,
                    script_pubkey: ScriptPubKey::Op2WotsPortal(pool_anchor_marker_hash()),
                },
            ],
            None,
        )],
        portal_proofs: vec![],
    };
    assert_eq!(
        cb_ok_marker.transactions[0].serialize_base(),
        cb_ok_alias.transactions[0].serialize_base()
    );
    assert!(win_state.validate_block_softfork(&cb_ok_marker).is_ok());
    assert!(win_state.validate_block_softfork(&cb_ok_alias).is_ok());

    // Commit-window coinbase carrying a matching empty-extension QPRT output is allowed; tampered is rejected!
    let mut cb_qprt_ok = cb_ok_marker.clone();
    let empty_commit = cb_qprt_ok.portal_proofs_commitment();
    cb_qprt_ok.transactions[0].outputs.push(TxOutput {
        value: 0,
        script_pubkey: portal_ext_coinbase_script(empty_commit),
    });
    assert!(win_state.validate_block_softfork(&cb_qprt_ok).is_ok());
    let mut cb_qprt_bad = cb_ok_marker.clone();
    cb_qprt_bad.transactions[0].outputs.push(TxOutput {
        value: 0,
        script_pubkey: portal_ext_coinbase_script([0xaa; 32]),
    });
    assert_eq!(
        win_state.validate_block_softfork(&cb_qprt_bad),
        Err(ValidationError::MissingPortalExtensionCoinbaseCommitment)
    );

    // 3. `decode_indices_bounded` rejects oversized header counts BEFORE decoding/allocation!
    let encoded = encode_indices(&[1, 3, 5, 7, 9], 100).unwrap();
    assert_eq!(
        decode_indices_bounded(&encoded, 100, 4),
        Err(CodecError::CountExceeded { count: 5, max: 4 })
    );
    assert_eq!(
        decode_indices_bounded(&encoded, 100, 5).unwrap(),
        vec![1, 3, 5, 7, 9]
    );

    // 4. `h_cut >= LOCKTIME_THRESHOLD (500_000_000)` rejected at chain construction!
    assert!(ChainState::try_new(
        ChainParams {
            h_start: 1,
            h_cut: LOCKTIME_THRESHOLD,
            h_pq_active: LOCKTIME_THRESHOLD,
            ..ChainParams::default()
        },
        vec![]
    )
    .is_err());

    // 5. `validate_block_softfork` AND `apply_block` BOTH enforce `EpochCapacityExceeded` identically!
    let mut cap_state = ChainState::try_new(
        ChainParams {
            h_start: 1,
            epoch_interval: 5,
            h_cut: 10,
            h_pq_active: 10,
            block_subsidy: SUBSIDY,
            max_epoch_leaves: 2,
            ..ChainParams::default()
        },
        vec![
            (
                make_genesis_outpoint(1),
                TxOutput { value: 10_000, script_pubkey: key.p2wpkh_script() },
            ),
            (
                make_genesis_outpoint(2),
                TxOutput { value: 10_000, script_pubkey: key.p2wpkh_script() },
            ),
        ],
    )
    .unwrap();
    // Block 1 opens Epoch 0 and adds a 3rd eligible coinbase output -> exceeds `max_epoch_leaves = 2`!
    let over_cap_blk = Block {
        height: 1,
        prev_hash: cap_state.tip_hash,
        transactions: vec![make_coinbase(
            1,
            vec![TxOutput { value: SUBSIDY, script_pubkey: key.p2wpkh_script() }],
            None,
        )],
        portal_proofs: vec![],
    };
    assert_eq!(
        cap_state.validate_block_softfork(&over_cap_blk),
        Err(ValidationError::EpochCapacityExceeded)
    );
    assert_eq!(
        cap_state.apply_block(&over_cap_blk).unwrap_err(),
        ValidationError::EpochCapacityExceeded
    );

    // 6. Exhaustive script classification: wrapped P2SH-P2WPKH (`LegacyOther`) is NOT enrolled in
    //    Epoch snapshots, remains 100% spendable on the Legacy Partition post-cutoff, and CANNOT
    //    mix with Clean-PQ inputs or pay Clean-PQ outputs!
    let p2sh_key = LegacyKeyPair::from_seed_label("p2sh-p2wpkh-user");
    let mut rng_pq = ChaCha20Rng::seed_from_u64(999);
    let pq_key = FalconKeyPair::generate(&mut rng_pq);
    let p2sh_op = make_genesis_outpoint(201);
    let p2wpkh_op = make_genesis_outpoint(202);
    let pq_op = make_genesis_outpoint(203);
    let mut cls_state = ChainState::try_new(
        ChainParams {
            h_start: 1,
            epoch_interval: 5,
            h_cut: 2,
            h_pq_active: 2,
            block_subsidy: SUBSIDY,
            ..ChainParams::default()
        },
        vec![
            (
                p2sh_op,
                TxOutput { value: 500_000, script_pubkey: p2sh_key.p2sh_p2wpkh_script() },
            ),
            (
                p2wpkh_op,
                TxOutput { value: 500_000, script_pubkey: p2sh_key.p2wpkh_script() },
            ),
            (
                pq_op,
                TxOutput { value: 500_000, script_pubkey: ScriptPubKey::Op3PqFalcon(pq_key.pk_hash) },
            ),
        ],
    )
    .unwrap();
    // Mine blocks 1 (opens Epoch 0) and 2 (cutoff):
    for h in 1..=2 {
        let b = Block {
            height: h,
            prev_hash: cls_state.tip_hash,
            transactions: vec![make_coinbase(
                h,
                vec![TxOutput { value: SUBSIDY, script_pubkey: p2sh_key.p2sh_p2wpkh_script() }],
                None,
            )],
            portal_proofs: vec![],
        };
        cls_state.apply_block(&b).unwrap();
    }
    // Epoch 0 MUST contain p2wpkh_op, and MUST NOT contain p2sh_op (ineligible LegacyOther)!
    assert!(cls_state.epochs[&0].find_index(&p2wpkh_op).is_some());
    assert!(cls_state.epochs[&0].find_index(&p2sh_op).is_none());

    // Block 3 (post-cutoff): LegacyOther (`p2sh_op`) spending to Clean-PQ is REJECTED!
    let bad_p2sh_to_pq = make_legacy_spend(
        p2sh_op,
        &cls_state.utxos[&p2sh_op].output.clone(),
        &p2sh_key,
        vec![TxOutput { value: 499_000, script_pubkey: ScriptPubKey::Op3PqFalcon(pq_key.pk_hash) }],
    );
    let bad_b3 = Block {
        height: 3,
        prev_hash: cls_state.tip_hash,
        transactions: vec![
            make_coinbase(
                3,
                vec![TxOutput { value: SUBSIDY + 1_000, script_pubkey: p2sh_key.p2wpkh_script() }],
                None,
            ),
            bad_p2sh_to_pq,
        ],
        portal_proofs: vec![],
    };
    assert_eq!(
        cls_state.validate_block_softfork(&bad_b3),
        Err(ValidationError::LegacyPartitionToPqOutput { tx_idx: 1 })
    );

    // Block 3 (post-cutoff): Mixing LegacyOther (`p2sh_op`) + Clean-PQ (`pq_op`) is REJECTED!
    let mut mixed_tx = Transaction {
        version: 2,
        inputs: vec![
            TxInput { prevout: p2sh_op, script_sig: vec![], sequence: u32::MAX, witness: Witness::Empty },
            TxInput { prevout: pq_op, script_sig: vec![], sequence: u32::MAX, witness: Witness::Empty },
        ],
        outputs: vec![TxOutput { value: 999_000, script_pubkey: p2sh_key.p2wpkh_script() }],
        lock_time: 0,
    };
    let sh0 = mixed_tx.legacy_sighash(0, &cls_state.utxos[&p2sh_op].output);
    p2sh_key.sign_legacy_input(&mut mixed_tx.inputs[0], &cls_state.utxos[&p2sh_op].output, &sh0);
    let mixed_b3 = Block {
        height: 3,
        prev_hash: cls_state.tip_hash,
        transactions: vec![
            make_coinbase(
                3,
                vec![TxOutput { value: SUBSIDY + 1_000, script_pubkey: p2sh_key.p2wpkh_script() }],
                None,
            ),
            mixed_tx,
        ],
        portal_proofs: vec![],
    };
    assert_eq!(
        cls_state.validate_block_softfork(&mixed_b3),
        Err(ValidationError::MixedInputPartitions { tx_idx: 1 })
    );

    // Block 3 (post-cutoff): LegacyOther (`p2sh_op`) spending to Legacy succeeds (zero confiscation)!
    let good_p2sh_spend = make_legacy_spend(
        p2sh_op,
        &cls_state.utxos[&p2sh_op].output.clone(),
        &p2sh_key,
        vec![TxOutput { value: 499_000, script_pubkey: p2sh_key.p2wpkh_script() }],
    );
    let good_b3 = Block {
        height: 3,
        prev_hash: cls_state.tip_hash,
        transactions: vec![
            make_coinbase(
                3,
                vec![TxOutput { value: SUBSIDY + 1_000, script_pubkey: p2sh_key.p2wpkh_script() }],
                None,
            ),
            good_p2sh_spend,
        ],
        portal_proofs: vec![],
    };
    assert!(cls_state.apply_block(&good_b3).is_ok());

    // 7. Durable file-backed WOTS one-time guard survives fresh re-derivation (simulating process restart)!
    let guard_dir = std::env::temp_dir().join(format!(
        "qntmportal-wots-guard-test-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&guard_dir);
    let master_seed = tagged_hash("durable-wots-test", b"seed");
    let wots1 = WotsKeyPair::derive(master_seed, p2wpkh_op);
    let digest_a = tagged_hash("msg", b"A");
    let digest_b = tagged_hash("msg", b"B");
    let sig_a1 = wots1.sign_once_durable(&digest_a, &guard_dir).unwrap();
    // Simulate process restart / fresh key derivation for the exact same (master_seed, outpoint):
    let wots2 = WotsKeyPair::derive(master_seed, p2wpkh_op);
    // Idempotent retry on identical digest succeeds:
    let sig_a2 = wots2.sign_once_durable(&digest_a, &guard_dir).unwrap();
    assert_eq!(sig_a1, sig_a2);
    // Distinct digest on fresh re-derived handle MUST fail closed!
    assert!(wots2.sign_once_durable(&digest_b, &guard_dir).is_err());
    let _ = std::fs::remove_dir_all(&guard_dir);
}

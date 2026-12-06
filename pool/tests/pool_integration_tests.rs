use std::io::{Read, Write};
use std::net::TcpStream;
use std::sync::Arc;
use std::thread;

use qntmportal_pool::admission::{AdmissionPolicy, AdmissionTicket, InvoiceBinding};
use qntmportal_pool::client::{
    load_portal_bundle, persist_portal_bundle_atomic, ClientError, PoolClient,
};
use qntmportal_pool::engine::{
    random_bytes_32, EngineError, OperatorFunding, PoolArchive, PoolConfig, PoolEngine,
    SnapshotChainView,
};
use qntmportal_pool::server::PoolServerHandle;
use qntmportal_pool::wire::{PoolPhase, Round1Request, Round2Request};
use qntmportal_sim::consensus::{ChainParams, ChainState, PoolBinding, DEFAULT_COINBASE_MATURITY};
use qntmportal_sim::crypto::{tagged_hash, FalconKeyPair, LegacyKeyPair, WotsKeyPair};
use qntmportal_sim::merkle::{epoch_utxo_leaf, pool_smt_leaf, MerkleTree, SparseMerkleTree};
use qntmportal_sim::pool::{build_carrier_funding_tx, REALISTIC_STARK_PROOF_BYTES};
use qntmportal_sim::types::{
    portal_ext_coinbase_script, Block, MerkleProof, OutPoint, PortalProofEntry, Transaction,
    TxInput, TxOutput, Witness,
};
use rand_chacha::ChaCha20Rng;
use rand_core::SeedableRng;
use sha2::{Digest, Sha256};

const SUBSIDY: u64 = 312_500_000;

fn make_coinbase(height: u32, outputs: Vec<TxOutput>) -> Transaction {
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
        outputs,
        lock_time: 0,
    }
}

fn build_test_chain(num_wallets: u8) -> (ChainState, LegacyKeyPair, OutPoint, OutPoint, Vec<(String, LegacyKeyPair, OutPoint)>) {
    let params = ChainParams {
        h_start: 1,
        epoch_interval: 10,
        h_cut: 3,
        h_pq_active: 4,
        block_subsidy: SUBSIDY,
        coinbase_maturity: DEFAULT_COINBASE_MATURITY,
        ..ChainParams::default()
    };
    let op_key = LegacyKeyPair::from_seed_label("test-operator");
    let op_fund_op = OutPoint { txid: [0xff; 32], vout: 0 };
    let mut genesis = vec![(
        op_fund_op,
        TxOutput {
            value: 100_000_000,
            script_pubkey: op_key.p2wpkh_script(),
        },
    )];
    let mut wallets = Vec::new();
    for i in 0..num_wallets {
        let label = format!("w-{:02}", i);
        let key = LegacyKeyPair::from_seed_label(&label);
        let op = OutPoint { txid: [i + 1; 32], vout: 0 };
        let spk = match i % 4 {
            0 => key.p2pk_script(),
            1 => key.p2pkh_script(),
            2 => key.p2wpkh_script(),
            _ => key.p2tr_script(),
        };
        genesis.push((
            op,
            TxOutput {
                value: 1_000_000 * (i as u64 + 1),
                script_pubkey: spk,
            },
        ));
        wallets.push((label, key, op));
    }

    let mut state = ChainState::new(params, genesis);
    let u0 = state.utxos[&op_fund_op].output.clone();
    let carrier_tx = build_carrier_funding_tx(op_fund_op, &u0, &op_key, 0, 1_000);
    let carrier_op = OutPoint { txid: carrier_tx.txid(), vout: 0 };
    let fee_op = OutPoint { txid: carrier_tx.txid(), vout: 1 };
    let b1 = Block {
        height: 1,
        prev_hash: state.tip_hash,
        transactions: vec![
            make_coinbase(1, vec![TxOutput { value: SUBSIDY + 1_000, script_pubkey: op_key.p2wpkh_script() }]),
            carrier_tx,
        ],
        portal_proofs: vec![],
    };
    state.apply_block(&b1).unwrap();
    (state, op_key, carrier_op, fee_op, wallets)
}

#[test]
fn test_http_pool_full_concurrent_lifecycle_and_consensus_verification() {
    let mut rng = ChaCha20Rng::seed_from_u64(4242);
    let (mut state, op_key, carrier_op, fee_op, wallets) = build_test_chain(20);
    let ep0 = state.epochs[&0].clone();

    let engine = PoolEngine::new(
        PoolConfig {
            session_label: "integration-pool-0".into(),
            chain_id: state.params.chain_id,
            h_cut: state.params.h_cut,
            min_utxo_sats: 10_000,
            max_participants: 50,
            auto_close_round1_at_capacity: false,
            admission_policy: AdmissionPolicy::HashcashPow { difficulty_bits: 10 },
            stark_size_bytes: REALISTIC_STARK_PROOF_BYTES,
        },
        ep0.clone(),
        Arc::new(SnapshotChainView::from_chain_state(&state)),
        OperatorFunding {
            carrier_outpoint: carrier_op,
            carrier_value: 0,
            fee_outpoint: fee_op,
            fee_utxo: state.utxos[&fee_op].output.clone(),
            operator_key: op_key.clone(),
            operator_change_spk: op_key.p2wpkh_script(),
            miner_fee: 5_000,
        },
    );
    let server = PoolServerHandle::start("127.0.0.1:0", engine.clone()).unwrap();
    let addr = server.addr;

    // All 20 wallets join Round 1 concurrently over TCP with real Hashcash PoW.
    let mut r1_threads = Vec::new();
    for (label, _, op) in &wallets {
        let idx = ep0.find_index(op).unwrap();
        let op = *op;
        let seed = tagged_hash("seed", label.as_bytes());
        r1_threads.push(thread::spawn(move || {
            let cli = PoolClient::new(addr);
            cli.join_round1(idx, op, seed, None).unwrap()
        }));
    }
    for t in r1_threads {
        t.join().unwrap();
    }

    let admin = PoolClient::with_admin_token(addr, server.admin_token());
    let info = admin.info().unwrap();
    assert_eq!(info.round1_count, 20);
    assert_eq!(info.phase, PoolPhase::OpenRound1);

    // Unauthenticated client MUST NOT be able to close Round 1 (HTTP 401)!
    let unauth = PoolClient::new(addr);
    assert!(matches!(
        unauth.close_round1().unwrap_err(),
        ClientError::Http { status: 401, .. }
    ));

    let close = admin.close_round1().unwrap();
    assert_eq!(close.phase, PoolPhase::OpenRound2);
    assert_eq!(close.round1_count, 20);

    // 17 wallets complete Round 2 concurrently; last 3 wallets DROP OUT!
    let mut r2_threads = Vec::new();
    let trusted_h_cut = state.params.h_cut;
    for (label, key, op) in wallets.iter().take(17) {
        let idx = ep0.find_index(op).unwrap();
        let key = key.clone();
        let seed = tagged_hash("seed", label.as_bytes());
        let ep_c = ep0.clone();
        r2_threads.push(thread::spawn(move || {
            let cli = PoolClient::new(addr);
            // Prepare & persist locally BEFORE submitting over HTTP!
            let (bundle, req) = cli
                .prepare_round2(&ep_c, idx, &key, seed, trusted_h_cut, None)
                .unwrap();
            let resp = cli.submit_round2(&req).unwrap();
            assert!(resp.accepted);
            bundle
        }));
    }
    let bundles: Vec<_> = r2_threads.into_iter().map(|t| t.join().unwrap()).collect();

    // Unauthenticated client MUST NOT be able to finalize (HTTP 401)!
    assert!(matches!(
        unauth.finalize().unwrap_err(),
        ClientError::Http { status: 401, .. }
    ));

    let fin = admin.finalize().unwrap();
    assert_eq!(fin.round1_admitted, 20);
    assert_eq!(fin.round2_survived, 17);
    assert_eq!(fin.round2_dropouts, 3);
    assert_eq!(fin.stark_proof_bytes, REALISTIC_STARK_PROOF_BYTES);

    // Verify GET /v1/result matches finalize response & public archive JSON exports atomically
    // to a unique temp path AND can independently reconstruct R_pool + SmtProof for redemption!
    let res = admin.result().unwrap();
    assert_eq!(res.anchor_txid, fin.anchor_txid);
    assert_eq!(res.anchor_wtxid, fin.anchor_wtxid);
    let uniq = hex::encode(&random_bytes_32()[..8]);
    let archive_path = std::env::temp_dir().join(format!("qntmportal_test_archive_{}.json", uniq));
    engine.write_archive_json(&archive_path).unwrap();
    let archive_json = std::fs::read_to_string(&archive_path).unwrap();
    let archive: PoolArchive = serde_json::from_str(&archive_json).unwrap();
    let _ = std::fs::remove_file(&archive_path);
    assert_eq!(archive.round1_leaves.len(), 20);
    assert_eq!(archive.survived_indices.len(), 17);
    let reconstructed_smt = archive.reconstruct_smt().unwrap();
    let bnd0 = &bundles[0];
    let reconstructed_proof = reconstructed_smt.proof(bnd0.epoch_index).unwrap();
    assert!(SparseMerkleTree::verify(
        &pool_smt_leaf(bnd0.epoch_index, &bnd0.outpoint, &bnd0.wots_key.pk_hash),
        &reconstructed_proof,
        &bnd0.pool_root
    ));

    let artifact = engine.finalized_artifact().unwrap();
    server.stop();

    // Mine the PoolAnchor tx at height 2 and verify BOTH LegacyValid and SoftForkValid!
    let b2 = Block {
        height: 2,
        prev_hash: state.tip_hash,
        transactions: vec![
            make_coinbase(2, vec![TxOutput { value: SUBSIDY + 5_000, script_pubkey: op_key.p2wpkh_script() }]),
            artifact.anchor_tx,
        ],
        portal_proofs: vec![],
    };
    assert!(state.validate_block_legacy(&b2).is_ok());
    let (s2, _) = state.apply_block(&b2).unwrap();
    assert_eq!(s2.newly_committed_utxos, 17);

    // Survivors have First-Pool-Wins `Some(0)`; dropouts remain `None`!
    for (_, _, op) in wallets.iter().take(17) {
        assert_eq!(state.utxos[op].first_pool_id(), Some(0));
    }
    for (_, _, op) in wallets.iter().skip(17) {
        assert_eq!(state.utxos[op].first_pool_id(), None);
    }

    // Advance past `h_cut = 3` and verify a surviving bundle crosses Portal + Falcon-512 CPFP at height 4!
    let b3 = Block {
        height: 3,
        prev_hash: state.tip_hash,
        transactions: vec![make_coinbase(3, vec![TxOutput { value: SUBSIDY, script_pubkey: op_key.p2wpkh_script() }])],
        portal_proofs: vec![],
    };
    state.apply_block(&b3).unwrap();

    let miner_falcon = FalconKeyPair::generate(&mut rng);
    let user_falcon = FalconKeyPair::generate(&mut rng);
    let bnd = &bundles[0];
    let op2_outpoint = OutPoint { txid: bnd.tx_portal.txid(), vout: 0 };
    let op2_output = bnd.tx_portal.outputs[0].clone();
    let mut cpfp = Transaction {
        version: 2,
        inputs: vec![TxInput {
            prevout: op2_outpoint,
            script_sig: Vec::new(),
            sequence: 0xffff_fffe,
            witness: Witness::Empty,
        }],
        outputs: vec![TxOutput {
            value: op2_output.value - 5_000,
            script_pubkey: user_falcon.script_pubkey(),
        }],
        lock_time: 0,
    };
    let sh = cpfp.pq_sighash(0, std::slice::from_ref(&op2_output));
    cpfp.inputs[0].witness = Witness::Op2Wots {
        pub_seed: bnd.wots_key.pub_seed,
        wots_sig: bnd.wots_key.sign(&sh),
    };
    let mut b4 = Block {
        height: 4,
        prev_hash: state.tip_hash,
        transactions: vec![
            make_coinbase(4, vec![TxOutput { value: SUBSIDY + 5_000, script_pubkey: miner_falcon.script_pubkey() }]),
            bnd.tx_portal.clone(),
            cpfp,
        ],
        portal_proofs: vec![PortalProofEntry {
            txid: bnd.tx_portal.txid(),
            pool_root: bnd.pool_root,
            // Verify redemption works directly with the SMT proof reconstructed from the archive!
            smt_proof: reconstructed_proof,
        }],
    };
    let c4 = b4.portal_proofs_commitment();
    b4.transactions[0].outputs.push(TxOutput {
        value: 0,
        script_pubkey: portal_ext_coinbase_script(c4),
    });
    assert!(state.validate_block_legacy(&b4).is_ok());
    let (s4, _) = state.apply_block(&b4).unwrap();
    assert_eq!(s4.portal_tx_count, 1);
    assert_eq!(s4.pq_tx_count, 1);
}

#[test]
fn test_admission_filters_pow_lightning_dust_spent_and_first_pool_wins() {
    let (mut state, op_key, carrier_op, fee_op, wallets) = build_test_chain(5);
    let ep0 = state.epochs[&0].clone();

    // Mark wallet 0 as already committed in an earlier pool (First-Pool-Wins filter test!)
    state.utxos.get_mut(&wallets[0].2).unwrap().first_pool = Some(PoolBinding {
        pool_id: 0,
        epoch_index: ep0.find_index(&wallets[0].2).unwrap(),
    });
    // Remove wallet 1 from live UTXO set (already-spent filter test!)
    state.utxos.remove(&wallets[1].2);

    let engine = PoolEngine::new(
        PoolConfig {
            session_label: "filter-pool".into(),
            chain_id: state.params.chain_id,
            h_cut: state.params.h_cut,
            // Require >= 3,500,000 sats so wallet 2 (3,000,000 sats) fails dust filter,
            // while wallets 3 & 4 (4M, 5M sats) pass!
            min_utxo_sats: 3_500_000,
            max_participants: 2,
            auto_close_round1_at_capacity: true,
            admission_policy: AdmissionPolicy::PowOrLightning { difficulty_bits: 12 },
            stark_size_bytes: 1024,
        },
        ep0.clone(),
        Arc::new(SnapshotChainView::from_chain_state(&state)),
        OperatorFunding {
            carrier_outpoint: carrier_op,
            carrier_value: 0,
            fee_outpoint: fee_op,
            fee_utxo: state.utxos[&fee_op].output.clone(),
            operator_key: op_key.clone(),
            operator_change_spk: op_key.p2wpkh_script(),
            miner_fee: 5_000,
        },
    );

    // Register one Lightning invoice `payment_hash = SHA256(preimage)` bound to wallet 3's commitment!
    let preimage = [0xab_u8; 32];
    let d = Sha256::digest(preimage);
    let mut payment_hash = [0u8; 32];
    payment_hash.copy_from_slice(&d);
    let w3_seed_bind = tagged_hash("s", b"w3");
    let w3_wots_bind = WotsKeyPair::derive(w3_seed_bind, wallets[3].2);
    assert!(engine.register_lightning_invoice(
        payment_hash,
        Some(InvoiceBinding {
            outpoint: wallets[3].2,
            wots_pk_hash: w3_wots_bind.pk_hash,
        }),
    ));

    let server = PoolServerHandle::start("127.0.0.1:0", engine.clone()).unwrap();
    let cli = PoolClient::new(server.addr);

    // 0. Bearer theft attempt: wallet 4 tries to steal wallet 3's bound Lightning preimage -> HTTP 402!
    let idx4_theft = ep0.find_index(&wallets[4].2).unwrap();
    let err_theft = cli
        .join_round1(
            idx4_theft,
            wallets[4].2,
            tagged_hash("s", b"w4"),
            Some(AdmissionTicket::LightningPreimage {
                preimage_hex: hex::encode(preimage),
            }),
        )
        .unwrap_err();
    assert!(matches!(err_theft, ClientError::Http { status: 402, ref message } if message.contains("InvoiceBindingMismatch")));

    // 1. Already committed under First-Pool-Wins -> HTTP 400!
    //    (Use wallet 0; note wallet 0 has 1M sats so test with a separate high-value bound UTXO below
    //     or check wallet 2 dust first; wallet 0 fails dust unless value >= min_sats. Let's check exact codes!)
    let idx2 = ep0.find_index(&wallets[2].2).unwrap();
    let err_dust = cli
        .join_round1(idx2, wallets[2].2, tagged_hash("s", b"w2"), None)
        .unwrap_err();
    assert!(matches!(err_dust, ClientError::Http { status: 400, ref message } if message.contains("BelowDustThreshold")));

    // 2. Wallet 3 with missing ticket -> HTTP 402!
    let idx3 = ep0.find_index(&wallets[3].2).unwrap();
    let w3_seed = tagged_hash("s", b"w3");
    let w3_wots = WotsKeyPair::derive(w3_seed, wallets[3].2);
    let err_noticket = cli
        .submit_round1(&Round1Request {
            epoch_index: idx3,
            txid: hex::encode(wallets[3].2.txid),
            vout: wallets[3].2.vout,
            wots_pk_hash: hex::encode(w3_wots.pk_hash),
            ticket: AdmissionTicket::None,
        })
        .unwrap_err();
    assert!(matches!(err_noticket, ClientError::Http { status: 402, .. }));

    // 3. Wallet 3 with bogus Lightning preimage -> HTTP 402!
    let err_bad_ln = cli
        .join_round1(
            idx3,
            wallets[3].2,
            w3_seed,
            Some(AdmissionTicket::LightningPreimage {
                preimage_hex: hex::encode([0x11_u8; 32]),
            }),
        )
        .unwrap_err();
    assert!(matches!(err_bad_ln, ClientError::Http { status: 402, .. }));

    // 4. Wallet 3 with VALID Lightning preimage -> ACCEPTED!
    let (_, r1_w3) = cli
        .join_round1(
            idx3,
            wallets[3].2,
            w3_seed,
            Some(AdmissionTicket::LightningPreimage {
                preimage_hex: hex::encode(preimage),
            }),
        )
        .unwrap();
    assert!(r1_w3.accepted);
    assert_eq!(r1_w3.phase, PoolPhase::OpenRound1);

    // 5. Wallet 4 trying to REPLAY wallet 3's spent Lightning preimage -> HTTP 402!
    //    AND re-registering the consumed invoice hash MUST return false (never reopen replay!).
    assert!(!engine.register_lightning_invoice(payment_hash, None));
    let idx4 = ep0.find_index(&wallets[4].2).unwrap();
    let w4_seed = tagged_hash("s", b"w4");
    let err_replay = cli
        .join_round1(
            idx4,
            wallets[4].2,
            w4_seed,
            Some(AdmissionTicket::LightningPreimage {
                preimage_hex: hex::encode(preimage),
            }),
        )
        .unwrap_err();
    assert!(matches!(err_replay, ClientError::Http { status: 402, .. }));

    // 6. Wallet 4 joins with valid Hashcash PoW -> ACCEPTED & auto-closes Round 1 at capacity (max=2)!
    let (_, r1_w4) = cli.join_round1(idx4, wallets[4].2, w4_seed, None).unwrap();
    assert!(r1_w4.accepted);
    assert_eq!(r1_w4.phase, PoolPhase::OpenRound2);

    // 7. Subsequent Round-1 request after auto-close -> HTTP 409 Conflict!
    let err_closed = cli.join_round1(idx2, wallets[2].2, tagged_hash("s", b"late"), None).unwrap_err();
    assert!(matches!(err_closed, ClientError::Http { status: 409, .. }));

    server.stop();

    // 8. Dedicated First-Pool-Wins + already-spent UTXO rejection test with `min_utxo_sats = 1`
    let engine2 = PoolEngine::new(
        PoolConfig {
            session_label: "fpw-filter-pool".into(),
            chain_id: state.params.chain_id,
            h_cut: state.params.h_cut,
            min_utxo_sats: 1,
            max_participants: 10,
            auto_close_round1_at_capacity: false,
            admission_policy: AdmissionPolicy::Open,
            stark_size_bytes: 1024,
        },
        ep0.clone(),
        Arc::new(SnapshotChainView::from_chain_state(&state)),
        OperatorFunding {
            carrier_outpoint: carrier_op,
            carrier_value: 0,
            fee_outpoint: fee_op,
            fee_utxo: state.utxos[&fee_op].output.clone(),
            operator_key: op_key.clone(),
            operator_change_spk: op_key.p2wpkh_script(),
            miner_fee: 5_000,
        },
    );
    let server2 = PoolServerHandle::start("127.0.0.1:0", engine2).unwrap();
    let cli2 = PoolClient::new(server2.addr);

    let idx0 = ep0.find_index(&wallets[0].2).unwrap();
    let err_fpw = cli2
        .join_round1(idx0, wallets[0].2, tagged_hash("s", b"w0"), Some(AdmissionTicket::None))
        .unwrap_err();
    assert!(matches!(err_fpw, ClientError::Http { status: 400, ref message } if message.contains("AlreadyCommittedInEarlierPool")));

    let idx1 = ep0.find_index(&wallets[1].2).unwrap();
    let err_spent = cli2
        .join_round1(idx1, wallets[1].2, tagged_hash("s", b"w1"), Some(AdmissionTicket::None))
        .unwrap_err();
    assert!(matches!(err_spent, ClientError::Http { status: 400, ref message } if message.contains("UtxoNotUnspent")));

    server2.stop();
}

#[test]
fn test_forged_round2_proof_rejected_and_epoch_proof_verified() {
    let (state, op_key, carrier_op, fee_op, wallets) = build_test_chain(3);
    let ep0 = state.epochs[&0].clone();

    let engine = PoolEngine::new(
        PoolConfig {
            session_label: "forge-test".into(),
            chain_id: state.params.chain_id,
            h_cut: state.params.h_cut,
            min_utxo_sats: 1,
            max_participants: 10,
            auto_close_round1_at_capacity: false,
            admission_policy: AdmissionPolicy::Open,
            stark_size_bytes: 1024,
        },
        ep0.clone(),
        Arc::new(SnapshotChainView::from_chain_state(&state)),
        OperatorFunding {
            carrier_outpoint: carrier_op,
            carrier_value: 0,
            fee_outpoint: fee_op,
            fee_utxo: state.utxos[&fee_op].output.clone(),
            operator_key: op_key.clone(),
            operator_change_spk: op_key.p2wpkh_script(),
            miner_fee: 5_000,
        },
    );
    let server = PoolServerHandle::start("127.0.0.1:0", engine).unwrap();
    let cli = PoolClient::with_admin_token(server.addr, server.admin_token());

    // 1. Lightweight client fetches /v1/epoch/{idx}/proof and verifies it against consensus U_epoch!
    let idx0 = ep0.find_index(&wallets[0].2).unwrap();
    let ep_resp = cli.epoch_proof(idx0).unwrap();
    let wire_proof = MerkleProof::try_from(&ep_resp.merkle_proof).unwrap();
    let u0_out = &state.utxos[&wallets[0].2].output;
    let leaf = epoch_utxo_leaf(&wallets[0].2, u0_out.value, &u0_out.script_pubkey);
    assert!(MerkleTree::verify_with_leaf_count(
        &leaf,
        &wire_proof,
        &ep0.root,
        ep0.len()
    ));

    // 2. Join Round 1, close Round 1, then send a FORGED Round-2 STARK attestation over HTTP!
    let seed0 = tagged_hash("s", b"w0");
    let (wots0, _) = cli
        .join_round1(idx0, wallets[0].2, seed0, Some(AdmissionTicket::None))
        .unwrap();
    let close = cli.close_round1().unwrap();

    // 2b. Client rejects tampered expected_h_cut BEFORE signing anything!
    let hcut_err = cli
        .prepare_round2(&ep0, idx0, &wallets[0].1, seed0, state.params.h_cut + 99, None)
        .unwrap_err();
    assert!(matches!(hcut_err, ClientError::ChainParameterMismatch(_)));

    let forged_err = cli
        .submit_round2(&Round2Request {
            epoch_id: ep0.epoch_id,
            epoch_index: idx0,
            txid: hex::encode(wallets[0].2.txid),
            vout: wallets[0].2.vout,
            wots_pk_hash: hex::encode(wots0.pk_hash),
            pool_root: close.pool_root.clone(),
            h_cut: state.params.h_cut,
            stark_attestation: hex::encode([0xde_u8; 32]), // Forged!
        })
        .unwrap_err();
    assert!(matches!(forged_err, ClientError::Http { status: 400, ref message } if message.contains("InvalidClientProof")));

    // 3. Honest client Round-2 proof with mandatory save-before-submit hook still succeeds right afterward!
    let mut saved_bundle = false;
    let (_, r2_ok) = cli
        .complete_round2_with_persist(
            &ep0,
            idx0,
            &wallets[0].1,
            seed0,
            state.params.h_cut,
            None,
            |_bundle| {
                saved_bundle = true;
                Ok(())
            },
        )
        .unwrap();
    assert!(saved_bundle);
    assert!(r2_ok.accepted);
    assert_eq!(r2_ok.round2_count, 1);

    server.stop();
}

#[test]
fn test_pool_security_regressions_route_panic_zero_pow_cap_and_invalid_config() {
    let (state, op_key, carrier_op, fee_op, wallets) = build_test_chain(3);
    let ep0 = state.epochs[&0].clone();

    // 1. A-M10: Invalid operator config rejected fallibly via `try_new` (never panics or poisons lock!)
    let bad_zero_cap = PoolEngine::try_new(
        PoolConfig {
            session_label: "bad-cap".into(),
            chain_id: state.params.chain_id,
            h_cut: state.params.h_cut,
            min_utxo_sats: 1,
            max_participants: 0,
            auto_close_round1_at_capacity: false,
            admission_policy: AdmissionPolicy::Open,
            stark_size_bytes: 1024,
        },
        ep0.clone(),
        Arc::new(SnapshotChainView::from_chain_state(&state)),
        OperatorFunding {
            carrier_outpoint: carrier_op,
            carrier_value: 0,
            fee_outpoint: fee_op,
            fee_utxo: state.utxos[&fee_op].output.clone(),
            operator_key: op_key.clone(),
            operator_change_spk: op_key.p2wpkh_script(),
            miner_fee: 5_000,
        },
    );
    assert!(matches!(bad_zero_cap, Err(EngineError::InvalidConfiguration(_))));

    // 2. A-L3: Zero-difficulty Hashcash policy works cleanly for honest PoolClient!
    let engine = PoolEngine::try_new(
        PoolConfig {
            session_label: "zero-pow-test".into(),
            chain_id: state.params.chain_id,
            h_cut: state.params.h_cut,
            min_utxo_sats: 1,
            max_participants: 10,
            auto_close_round1_at_capacity: false,
            admission_policy: AdmissionPolicy::HashcashPow { difficulty_bits: 0 },
            stark_size_bytes: 1024,
        },
        ep0.clone(),
        Arc::new(SnapshotChainView::from_chain_state(&state)),
        OperatorFunding {
            carrier_outpoint: carrier_op,
            carrier_value: 0,
            fee_outpoint: fee_op,
            fee_utxo: state.utxos[&fee_op].output.clone(),
            operator_key: op_key.clone(),
            operator_change_spk: op_key.p2wpkh_script(),
            miner_fee: 5_000,
        },
    )
    .unwrap();
    let server = PoolServerHandle::start("127.0.0.1:0", engine).unwrap();
    let cli = PoolClient::new(server.addr);
    let idx0 = ep0.find_index(&wallets[0].2).unwrap();
    let (_, r1) = cli
        .join_round1(idx0, wallets[0].2, tagged_hash("s", b"zpow"), None)
        .unwrap();
    assert!(r1.accepted);

    // 3. A-L2 & A-M10: Overlapping route delimiters (`/v1/epoch/proof`, `/v1/round1/proof`)
    //    and conflicting Content-Length headers return clean HTTP 404/400 without panicking!
    for (req_raw, expected_status) in [
        ("GET /v1/epoch/proof HTTP/1.1\r\nHost: localhost\r\n\r\n", "HTTP/1.1 404"),
        ("GET /v1/round1/proof HTTP/1.1\r\nHost: localhost\r\n\r\n", "HTTP/1.1 404"),
        (
            "POST /v1/round1 HTTP/1.1\r\nHost: localhost\r\nContent-Length: 2\r\nContent-Length: 4\r\n\r\n{}",
            "HTTP/1.1 400",
        ),
        (
            "POST /v1/round1 HTTP/1.1\r\nHost: localhost\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n",
            "HTTP/1.1 501",
        ),
    ] {
        let mut s = TcpStream::connect(server.addr).unwrap();
        s.write_all(req_raw.as_bytes()).unwrap();
        let mut resp = String::new();
        s.read_to_string(&mut resp).unwrap();
        assert!(
            resp.starts_with(expected_status),
            "expected {}, got: {}",
            expected_status,
            resp
        );
    }

    // 4. A-M9: Client refuses excessive server-advertised Hashcash difficulty!
    server.stop();
    let engine_hard = PoolEngine::try_new(
        PoolConfig {
            session_label: "hard-pow".into(),
            chain_id: state.params.chain_id,
            h_cut: state.params.h_cut,
            min_utxo_sats: 1,
            max_participants: 10,
            auto_close_round1_at_capacity: false,
            admission_policy: AdmissionPolicy::HashcashPow { difficulty_bits: 30 },
            stark_size_bytes: 1024,
        },
        ep0.clone(),
        Arc::new(SnapshotChainView::from_chain_state(&state)),
        OperatorFunding {
            carrier_outpoint: carrier_op,
            carrier_value: 0,
            fee_outpoint: fee_op,
            fee_utxo: state.utxos[&fee_op].output.clone(),
            operator_key: op_key,
            operator_change_spk: state.utxos[&fee_op].output.script_pubkey.clone(),
            miner_fee: 5_000,
        },
    )
    .unwrap();
    let server_hard = PoolServerHandle::start("127.0.0.1:0", engine_hard).unwrap();
    let cli_capped = PoolClient::new(server_hard.addr).with_max_pow_difficulty(16);
    let err_pow_cap = cli_capped
        .join_round1(idx0, wallets[0].2, tagged_hash("s", b"cap"), None)
        .unwrap_err();
    assert!(matches!(
        err_pow_cap,
        ClientError::PowDifficultyTooHigh {
            advertised: 30,
            max_allowed: 16
        }
    ));
    server_hard.stop();
}

#[test]
fn test_round2_pool_regressions_persist_hook_admin_scope_invoice_conflict_and_http_syntax() {
    use std::net::TcpListener;
    use qntmportal_pool::admission::{try_solve_pow_ticket_from, AdmissionError, InvoiceBinding};

    let (state, op_key, carrier_op, fee_op, wallets) = build_test_chain(3);
    let ep0 = state.epochs[&0].clone();
    let idx0 = ep0.find_index(&wallets[0].2).unwrap();

    // 1. R2-M6: PoolEngine::try_new rejects identical carrier/fee outpoint AND mismatched operator key!
    let dup_outpoint_err = PoolEngine::try_new(
        PoolConfig {
            session_label: "dup-op".into(),
            chain_id: state.params.chain_id,
            h_cut: state.params.h_cut,
            min_utxo_sats: 1,
            max_participants: 10,
            auto_close_round1_at_capacity: false,
            admission_policy: AdmissionPolicy::Open,
            stark_size_bytes: REALISTIC_STARK_PROOF_BYTES,
        },
        ep0.clone(),
        Arc::new(SnapshotChainView::from_chain_state(&state)),
        OperatorFunding {
            carrier_outpoint: fee_op, // same as fee_outpoint!
            carrier_value: 0,
            fee_outpoint: fee_op,
            fee_utxo: state.utxos[&fee_op].output.clone(),
            operator_key: op_key.clone(),
            operator_change_spk: op_key.p2wpkh_script(),
            miner_fee: 5_000,
        },
    );
    assert!(matches!(dup_outpoint_err, Err(EngineError::InvalidConfiguration(_))));

    let wrong_key = LegacyKeyPair::from_seed_label("not-the-operator");
    let wrong_key_err = PoolEngine::try_new(
        PoolConfig {
            session_label: "wrong-key".into(),
            chain_id: state.params.chain_id,
            h_cut: state.params.h_cut,
            min_utxo_sats: 1,
            max_participants: 10,
            auto_close_round1_at_capacity: false,
            admission_policy: AdmissionPolicy::Open,
            stark_size_bytes: REALISTIC_STARK_PROOF_BYTES,
        },
        ep0.clone(),
        Arc::new(SnapshotChainView::from_chain_state(&state)),
        OperatorFunding {
            carrier_outpoint: carrier_op,
            carrier_value: 0,
            fee_outpoint: fee_op,
            fee_utxo: state.utxos[&fee_op].output.clone(),
            operator_key: wrong_key, // does not control fee_utxo!
            operator_change_spk: op_key.p2wpkh_script(),
            miner_fee: 5_000,
        },
    );
    assert!(matches!(wrong_key_err, Err(EngineError::InvalidConfiguration(_))));

    // 2. R2-M8: register_lightning_invoice is idempotent on identical binding and REJECTS
    //    conflicting or weakened (`None`) re-registration on an unspent hash!
    let engine = PoolEngine::try_new(
        PoolConfig {
            session_label: "r2-pool".into(),
            chain_id: state.params.chain_id,
            h_cut: state.params.h_cut,
            min_utxo_sats: 1,
            max_participants: 10,
            auto_close_round1_at_capacity: false,
            admission_policy: AdmissionPolicy::Open,
            stark_size_bytes: REALISTIC_STARK_PROOF_BYTES,
        },
        ep0.clone(),
        Arc::new(SnapshotChainView::from_chain_state(&state)),
        OperatorFunding {
            carrier_outpoint: carrier_op,
            carrier_value: 0,
            fee_outpoint: fee_op,
            fee_utxo: state.utxos[&fee_op].output.clone(),
            operator_key: op_key.clone(),
            operator_change_spk: op_key.p2wpkh_script(),
            miner_fee: 5_000,
        },
    )
    .unwrap();
    let inv_hash = tagged_hash("inv", b"r2");
    let bind_a = InvoiceBinding {
        outpoint: wallets[0].2,
        wots_pk_hash: [0x11; 32],
    };
    let bind_b = InvoiceBinding {
        outpoint: wallets[1].2,
        wots_pk_hash: [0x22; 32],
    };
    assert!(engine.register_lightning_invoice(inv_hash, Some(bind_a)));
    assert!(engine.register_lightning_invoice(inv_hash, Some(bind_a))); // identical retry OK
    assert!(!engine.register_lightning_invoice(inv_hash, None)); // weakening to unbound REJECTED!
    assert!(!engine.register_lightning_invoice(inv_hash, Some(bind_b))); // conflicting REJECTED!

    // 3. R2-H6: Failed durable-save hook in `complete_round2_with_persist` sends ZERO submissions!
    let server = PoolServerHandle::start("127.0.0.1:0", engine).unwrap();
    let admin = PoolClient::with_admin_token(server.addr, server.admin_token());
    let dbg = format!("{:?}", admin);
    assert!(dbg.contains("[REDACTED]"));
    assert!(!dbg.contains(server.admin_token()));

    let seed0 = tagged_hash("s", b"w0-r2");
    let _ = admin.join_round1(idx0, wallets[0].2, seed0, None).unwrap();
    let _ = admin.close_round1().unwrap();
    let persist_err = admin
        .complete_round2_with_persist(
            &ep0,
            idx0,
            &wallets[0].1,
            seed0,
            state.params.h_cut,
            None,
            |_bundle| Err("disk full".into()),
        )
        .unwrap_err();
    assert!(matches!(persist_err, ClientError::PersistFailed(ref m) if m == "disk full"));
    assert_eq!(admin.info().unwrap().round2_count, 0); // zero submissions reached server!

    // 4. R2-L1: Strict HTTP header syntax & Authorization parsing (duplicate auth, space before ':',
    //    leading '+' Content-Length rejected; case-insensitive `bearer` scheme accepted)!
    for (raw_req, expected_prefix) in [
        (
            format!(
                "POST /v1/admin/close-round1 HTTP/1.1\r\nHost: localhost\r\nAuthorization: Bearer {}\r\nAuthorization: Bearer {}\r\nContent-Length: 2\r\n\r\n{{}}",
                server.admin_token(),
                server.admin_token()
            ),
            "HTTP/1.1 400",
        ),
        (
            "GET /v1/info HTTP/1.1\r\nHost : localhost\r\n\r\n".to_string(),
            "HTTP/1.1 400",
        ),
        (
            "POST /v1/round1 HTTP/1.1\r\nHost: localhost\r\nContent-Length: +2\r\n\r\n{}".to_string(),
            "HTTP/1.1 400",
        ),
        (
            format!(
                "POST /v1/admin/close-round1 HTTP/1.1\r\nHost: localhost\r\nAuthorization: bearer {}\r\nContent-Length: 2\r\n\r\n{{}}",
                server.admin_token()
            ),
            // Auth succeeds (not 401!) and hits WrongPhase -> 409 Conflict!
            "HTTP/1.1 409",
        ),
    ] {
        let mut s = TcpStream::connect(server.addr).unwrap();
        s.write_all(raw_req.as_bytes()).unwrap();
        let mut resp = String::new();
        s.read_to_string(&mut resp).unwrap();
        assert!(
            resp.starts_with(expected_prefix),
            "expected {}, got: {}",
            expected_prefix,
            resp
        );
    }

    // 5. R2-H7: Admin PoolClient NEVER attaches Authorization header on public routes (`GET /v1/info`)!
    let spy_listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let spy_addr = spy_listener.local_addr().unwrap();
    let spy_handle = thread::spawn(move || {
        let (mut s, _) = spy_listener.accept().unwrap();
        let mut buf = [0u8; 2048];
        let n = s.read(&mut buf).unwrap();
        let req_text = String::from_utf8_lossy(&buf[..n]).to_string();
        let _ = s.write_all(b"HTTP/1.1 404 Not Found\r\nContent-Length: 2\r\n\r\n{}");
        req_text
    });
    let spy_cli = PoolClient::with_admin_token(spy_addr, "supersecrettoken_0123456789abcdef0123456789");
    let _ = spy_cli.info();
    let captured = spy_handle.join().unwrap();
    assert!(!captured.to_ascii_lowercase().contains("authorization:"));

    // 6. R2-M9: Zero-attempt PoW budget honored distinctly!
    let z_err = try_solve_pow_ticket_from(&[0x11; 32], &wallets[0].2, &[0x22; 32], 12, 0, 0)
        .unwrap_err();
    assert_eq!(z_err, AdmissionError::PowWorkBudgetExceeded { max_attempts: 0 });

    server.stop();
}

#[test]
fn test_custom_chain_id_and_durable_bundle_persistence() {
    let (state, op_key, carrier_op, fee_op, wallets) = build_test_chain(4);
    let ep0 = state.epochs[&0].clone();
    let custom_chain_id = tagged_hash("custom-signet-chain", b"v1");

    // 1. Reject h_cut >= LOCKTIME_THRESHOLD (500_000_000) in PoolEngine::try_new!
    let bad_hcut = PoolEngine::try_new(
        PoolConfig {
            session_label: "bad-hcut".into(),
            chain_id: custom_chain_id,
            h_cut: 500_000_000,
            min_utxo_sats: 1,
            max_participants: 10,
            auto_close_round1_at_capacity: false,
            admission_policy: AdmissionPolicy::Open,
            stark_size_bytes: REALISTIC_STARK_PROOF_BYTES,
        },
        ep0.clone(),
        Arc::new(SnapshotChainView::from_chain_state(&state)),
        OperatorFunding {
            carrier_outpoint: carrier_op,
            carrier_value: 0,
            fee_outpoint: fee_op,
            fee_utxo: state.utxos[&fee_op].output.clone(),
            operator_key: op_key.clone(),
            operator_change_spk: op_key.p2wpkh_script(),
            miner_fee: 5_000,
        },
    );
    assert!(matches!(bad_hcut, Err(EngineError::InvalidConfiguration(_))));

    // 2. Pool configured on `custom_chain_id`: default-chain client is rejected, matching client succeeds!
    let engine = PoolEngine::new(
        PoolConfig {
            session_label: "custom-chain-pool".into(),
            chain_id: custom_chain_id,
            h_cut: state.params.h_cut,
            min_utxo_sats: 1,
            max_participants: 10,
            auto_close_round1_at_capacity: false,
            admission_policy: AdmissionPolicy::Open,
            stark_size_bytes: REALISTIC_STARK_PROOF_BYTES,
        },
        ep0.clone(),
        Arc::new(SnapshotChainView::from_chain_state(&state)),
        OperatorFunding {
            carrier_outpoint: carrier_op,
            carrier_value: 0,
            fee_outpoint: fee_op,
            fee_utxo: state.utxos[&fee_op].output.clone(),
            operator_key: op_key.clone(),
            operator_change_spk: op_key.p2wpkh_script(),
            miner_fee: 5_000,
        },
    );
    let server = PoolServerHandle::start("127.0.0.1:0", engine).unwrap();
    let admin = PoolClient::with_admin_token(server.addr, server.admin_token())
        .with_chain_id(custom_chain_id);

    let (w_idx, w_key, w_op) = (ep0.find_index(&wallets[0].2).unwrap(), &wallets[0].1, wallets[0].2);
    let seed = tagged_hash("durable-seed", b"alice");
    admin.join_round1(w_idx, w_op, seed, None).unwrap();
    admin.close_round1().unwrap();

    // Default-chain client MUST fail chain_id verification before signing!
    let wrong_chain_cli = PoolClient::new(server.addr);
    let err = wrong_chain_cli
        .prepare_round2(&ep0, w_idx, w_key, seed, state.params.h_cut, None)
        .unwrap_err();
    assert!(matches!(err, ClientError::ChainParameterMismatch(_)));

    // Matching custom-chain client persists bundle atomically to disk and succeeds!
    let dir = std::env::temp_dir().join(format!(
        "qntmportal-test-durable-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    let mut saved_path = None;
    let (bundle, r2_resp) = admin
        .complete_round2_with_persist(
            &ep0,
            w_idx,
            w_key,
            seed,
            state.params.h_cut,
            None,
            |b| {
                let p = persist_portal_bundle_atomic(&dir, b)?;
                saved_path = Some(p);
                Ok(())
            },
        )
        .unwrap();
    assert!(r2_resp.accepted);
    let loaded = load_portal_bundle(saved_path.as_ref().unwrap()).unwrap();
    assert_eq!(loaded.epoch_id, bundle.epoch_id);
    assert_eq!(loaded.epoch_index, bundle.epoch_index);
    assert_eq!(loaded.tx_portal_txid, hex::encode(bundle.tx_portal.txid()));
    assert_eq!(loaded.tx_portal_hex, hex::encode(bundle.tx_portal.serialize_full()));
    let _ = std::fs::remove_dir_all(&dir);

    let fin = admin.finalize().unwrap();
    assert_eq!(fin.round2_survived, 1);
    server.stop();
}

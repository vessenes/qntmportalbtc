//! Reference Quantum Portal Signing Pool CLI (`qntmportal-pool`).
//!
//! Subcommands:
//! - `qntmportal-pool demo`  — Spins up a live TCP Signing Pool server with Hashcash PoW + dust +
//!                        First-Pool-Wins filtering, drives concurrent wallet clients + trolls +
//!                        Round-2 dropouts over real HTTP/JSON, mines the resulting soft-fork
//!                        `PoolAnchor` into a `ChainState` block, and executes a post-cutoff
//!                        `Tx_portal` + CPFP `OP_2 -> OP_3` Falcon-512 spend!
//! - `qntmportal-pool serve` — Starts an interactive live HTTP Signing Pool server on localhost
//!                        (default `127.0.0.1:8339`) backed by a simulated Epoch 0 UTXO set.

use std::env;
use std::sync::Arc;
use std::thread;
use std::time::Instant;

use qntmportal_pool::admission::{AdmissionPolicy, AdmissionTicket};
use qntmportal_pool::client::{persist_portal_bundle_atomic, PoolClient};
use qntmportal_pool::engine::{OperatorFunding, PoolConfig, PoolEngine, SnapshotChainView};
use qntmportal_pool::server::PoolServerHandle;
use qntmportal_pool::wire::Round1Request;
use qntmportal_sim::consensus::{ChainParams, ChainState, DEFAULT_COINBASE_MATURITY};
use qntmportal_sim::crypto::{tagged_hash, FalconKeyPair, LegacyKeyPair};
use qntmportal_sim::pool::{build_carrier_funding_tx, REALISTIC_STARK_PROOF_BYTES};
use qntmportal_sim::types::{
    portal_ext_coinbase_script, Block, OutPoint, PortalProofEntry, Transaction, TxInput, TxOutput,
    Witness,
};
use rand_chacha::ChaCha20Rng;
use rand_core::SeedableRng;

const SUBSIDY: u64 = 312_500_000;

fn main() {
    let args: Vec<String> = env::args().collect();
    let cmd = args.get(1).map(String::as_str).unwrap_or("demo");

    match cmd {
        "demo" => run_demo(),
        "serve" => {
            let bind = args
                .get(2)
                .map(String::as_str)
                .unwrap_or("127.0.0.1:8339");
            let allow_remote = args.iter().any(|a| a == "--allow-insecure-remote");
            run_serve(bind, allow_remote);
        }
        _ => {
            eprintln!("Usage:");
            eprintln!("  qntmportal-pool demo                                             # Full live TCP pool + consensus demo");
            eprintln!("  qntmportal-pool serve [127.0.0.1:8339] [--allow-insecure-remote] # Run interactive HTTP pool server");
            std::process::exit(1);
        }
    }
}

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

fn run_demo() {
    println!("=========================================================================");
    println!("  Quantum Portal Reference Signing Pool — Live Networked End-to-End Demo");
    println!("=========================================================================\n");

    let mut rng = ChaCha20Rng::seed_from_u64(2027);
    let params = ChainParams {
        h_start: 1,
        epoch_interval: 10,
        h_cut: 3,
        h_pq_active: 4,
        block_subsidy: SUBSIDY,
        coinbase_maturity: DEFAULT_COINBASE_MATURITY,
        ..ChainParams::default()
    };

    let op_key = LegacyKeyPair::from_seed_label("pool-operator");
    let miner_legacy = LegacyKeyPair::from_seed_label("miner-legacy");
    let miner_falcon = FalconKeyPair::generate(&mut rng);
    let dust_key = LegacyKeyPair::from_seed_label("dust-troll");
    let dropout_key = LegacyKeyPair::from_seed_label("round2-dropout");

    let op_fund_op = OutPoint { txid: [0xff; 32], vout: 0 };
    let dust_op = OutPoint { txid: [0xee; 32], vout: 0 };
    let dropout_op = OutPoint { txid: [0xdd; 32], vout: 0 };

    // Build 12 honest wallets across P2PK, P2PKH, P2WPKH, and P2TR!
    let mut honest_wallets: Vec<(String, LegacyKeyPair, OutPoint)> = Vec::new();
    let mut genesis_utxos = vec![
        (
            op_fund_op,
            TxOutput {
                value: 100_000_000,
                script_pubkey: op_key.p2wpkh_script(),
            },
        ),
        (
            dust_op,
            TxOutput {
                value: 546, // Below 10,000 sat anti-spam dust threshold!
                script_pubkey: dust_key.p2wpkh_script(),
            },
        ),
        (
            dropout_op,
            TxOutput {
                value: 50_000_000,
                script_pubkey: dropout_key.p2tr_script(),
            },
        ),
    ];

    for i in 0u8..12 {
        let label = format!("wallet-{:02}", i);
        let key = LegacyKeyPair::from_seed_label(&label);
        let op = OutPoint { txid: [i + 1; 32], vout: 0 };
        let spk = match i % 4 {
            0 => key.p2pk_script(),
            1 => key.p2pkh_script(),
            2 => key.p2wpkh_script(),
            _ => key.p2tr_script(),
        };
        genesis_utxos.push((
            op,
            TxOutput {
                value: 100_000_000 * (i as u64 + 1),
                script_pubkey: spk,
            },
        ));
        honest_wallets.push((label, key, op));
    }

    let mut state = ChainState::new(params.clone(), genesis_utxos);

    // Block 1 (`h_start`): Epoch 0 snapshot + pool operator funds 0-sat carrier UTXO.
    let op_u0 = state.utxos[&op_fund_op].output.clone();
    let carrier_tx = build_carrier_funding_tx(op_fund_op, &op_u0, &op_key, 0, 1_000);
    let carrier_op = OutPoint { txid: carrier_tx.txid(), vout: 0 };
    let fee_op = OutPoint { txid: carrier_tx.txid(), vout: 1 };
    let b1 = Block {
        height: 1,
        prev_hash: state.tip_hash,
        transactions: vec![
            make_coinbase(1, vec![TxOutput { value: SUBSIDY + 1_000, script_pubkey: miner_legacy.p2wpkh_script() }]),
            carrier_tx,
        ],
        portal_proofs: vec![],
    };
    state.apply_block(&b1).expect("block 1 valid");
    let ep0 = state.epochs[&0].clone();

    // Launch real HTTP/1.1 Signing Pool server on an ephemeral localhost port!
    let config = PoolConfig {
        session_label: "qntmportal-public-pool-2027-01".into(),
        chain_id: params.chain_id,
        h_cut: params.h_cut,
        min_utxo_sats: 10_000,
        max_participants: 100,
        auto_close_round1_at_capacity: false,
        admission_policy: AdmissionPolicy::HashcashPow { difficulty_bits: 12 },
        stark_size_bytes: REALISTIC_STARK_PROOF_BYTES,
    };
    let funding = OperatorFunding {
        carrier_outpoint: carrier_op,
        carrier_value: 0,
        fee_outpoint: fee_op,
        fee_utxo: state.utxos[&fee_op].output.clone(),
        operator_key: op_key.clone(),
        operator_change_spk: op_key.p2wpkh_script(),
        miner_fee: 5_000,
    };
    let engine = PoolEngine::new(
        config,
        ep0.clone(),
        Arc::new(SnapshotChainView::from_chain_state(&state)),
        funding,
    );
    let server = PoolServerHandle::start("127.0.0.1:0", engine.clone()).expect("start HTTP server");
    let addr = server.addr;
    println!("[SERVER] Listening on {} (Epoch 0: {} UTXOs, PoW = 12 bits, dust >= 10,000 sats)",
        server.base_url(), ep0.len());

    // 1. Test anti-spam rejections over real HTTP!
    let admin = PoolClient::with_admin_token(addr, server.admin_token());
    let dust_idx = ep0.find_index(&dust_op).unwrap();
    let dust_res = admin.join_round1(dust_idx, dust_op, tagged_hash("s", b"dust"), None);
    println!("[FILTER] Dust troll (546 sats) -> REJECTED ({})", dust_res.unwrap_err());

    let first_idx = ep0.find_index(&honest_wallets[0].2).unwrap();
    let bad_pow_res = admin.submit_round1(&Round1Request {
        epoch_index: first_idx,
        txid: hex::encode(honest_wallets[0].2.txid),
        vout: honest_wallets[0].2.vout,
        wots_pk_hash: hex::encode([0x42; 32]),
        ticket: AdmissionTicket::None,
    });
    println!("[FILTER] Missing PoW ticket    -> REJECTED ({})", bad_pow_res.unwrap_err());

    // 2. Concurrent Round 1: 12 honest wallets + 1 Round-2 dropout join in parallel threads!
    let t0 = Instant::now();
    let mut handles = Vec::new();
    for (label, _key, op) in &honest_wallets {
        let idx = ep0.find_index(op).unwrap();
        let op = *op;
        let seed = tagged_hash("wallet-seed", label.as_bytes());
        handles.push(thread::spawn(move || {
            let cli = PoolClient::new(addr);
            cli.join_round1(idx, op, seed, None).expect("honest round1")
        }));
    }
    // Dropout joins Round 1 honestly, then goes offline before Round 2.
    let drop_idx = ep0.find_index(&dropout_op).unwrap();
    admin
        .join_round1(drop_idx, dropout_op, tagged_hash("wallet-seed", b"dropout"), None)
        .expect("dropout round1");
    for h in handles {
        let _ = h.join().unwrap();
    }
    let close_resp = admin.close_round1().expect("close round1");
    println!(
        "[ROUND1] {} wallets admitted concurrently in {:.1} ms -> R_pool = {}..{}",
        close_resp.round1_count,
        t0.elapsed().as_secs_f64() * 1_000.0,
        &close_resp.pool_root[..12],
        &close_resp.pool_root[52..]
    );

    // 3. Concurrent Round 2: 12 honest wallets verify Merkle branch, sign Tx_portal locally,
    //    atomically fsync their redemption bundle to disk, and send ONLY ClientProof over HTTP!
    let bundle_dir = std::env::temp_dir().join(format!(
        "qntmportal-demo-bundles-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&bundle_dir);
    let t0 = Instant::now();
    let mut r2_handles = Vec::new();
    for (label, key, op) in &honest_wallets {
        let idx = ep0.find_index(op).unwrap();
        let key = key.clone();
        let seed = tagged_hash("wallet-seed", label.as_bytes());
        let ep_clone = ep0.clone();
        let trusted_h_cut = params.h_cut;
        let trusted_chain_id = params.chain_id;
        let bdir = bundle_dir.clone();
        r2_handles.push(thread::spawn(move || {
            let cli = PoolClient::new(addr).with_chain_id(trusted_chain_id);
            let (bundle, _) = cli
                .complete_round2_with_persist(
                    &ep_clone,
                    idx,
                    &key,
                    seed,
                    trusted_h_cut,
                    None,
                    |bundle| persist_portal_bundle_atomic(&bdir, bundle).map(|_| ()),
                )
                .expect("honest round2");
            bundle
        }));
    }
    let bundles: Vec<_> = r2_handles.into_iter().map(|h| h.join().unwrap()).collect();
    let _ = std::fs::remove_dir_all(&bundle_dir);
    println!(
        "[ROUND2] {} client-side ZK proofs verified in {:.1} ms (1 dropout omitted; 0 Tx_portals sent; bundles fsync'd)",
        bundles.len(),
        t0.elapsed().as_secs_f64() * 1_000.0
    );

    // 4. Aggregation: Finalize into a real consensus-valid soft-fork PoolAnchor tx!
    let fin = admin.finalize().expect("finalize pool");
    println!(
        "[AGGREGATE] Anchor tx {}..{} | {} vB | delta = {} B | STARK = {} B | survived = {} | dropped = {}",
        &fin.anchor_txid[..12],
        &fin.anchor_txid[52..],
        fin.anchor_vbytes,
        fin.bitmask_delta_bytes,
        fin.stark_proof_bytes,
        fin.round2_survived,
        fin.round2_dropouts
    );

    let artifact = engine.finalized_artifact().unwrap();
    server.stop();

    // 5. Mine PoolAnchor at Block 2 (<= h_cut) and verify BOTH LegacyValid & SoftForkValid!
    let b2 = Block {
        height: 2,
        prev_hash: state.tip_hash,
        transactions: vec![
            make_coinbase(2, vec![TxOutput { value: SUBSIDY + 5_000, script_pubkey: miner_legacy.p2wpkh_script() }]),
            artifact.anchor_tx,
        ],
        portal_proofs: vec![],
    };
    assert!(state.validate_block_legacy(&b2).is_ok());
    let (s2, _) = state.apply_block(&b2).expect("PoolAnchor block valid");
    println!(
        "[CHAIN ] Block 2 anchored Pool 0: {} UTXOs bound (First-Pool-Wins) | dropout bound? {}",
        s2.newly_committed_utxos,
        state.utxos[&dropout_op].is_committed()
    );

    // Block 3 (`h_cut`)
    let b3 = Block {
        height: 3,
        prev_hash: state.tip_hash,
        transactions: vec![make_coinbase(3, vec![TxOutput { value: SUBSIDY, script_pubkey: miner_legacy.p2wpkh_script() }])],
        portal_proofs: vec![],
    };
    state.apply_block(&b3).expect("cutoff block");

    // 6. Block 4 (`h_pq_active`): Wallet 00 executes same-block `Tx_portal` + CPFP `OP_2 -> OP_3` Falcon-512!
    let alice_bundle = &bundles[0];
    let alice_falcon = FalconKeyPair::generate(&mut rng);
    let op2_outpoint = OutPoint { txid: alice_bundle.tx_portal.txid(), vout: 0 };
    let op2_output = alice_bundle.tx_portal.outputs[0].clone();
    let mut cpfp_tx = Transaction {
        version: 2,
        inputs: vec![TxInput {
            prevout: op2_outpoint,
            script_sig: Vec::new(),
            sequence: 0xffff_fffe,
            witness: Witness::Empty,
        }],
        outputs: vec![TxOutput {
            value: op2_output.value - 5_000,
            script_pubkey: alice_falcon.script_pubkey(),
        }],
        lock_time: 0,
    };
    let sh = cpfp_tx.pq_sighash(0, std::slice::from_ref(&op2_output));
    cpfp_tx.inputs[0].witness = Witness::Op2Wots {
        pub_seed: alice_bundle.wots_key.pub_seed,
        wots_sig: alice_bundle.wots_key.sign(&sh),
    };
    let mut b4 = Block {
        height: 4,
        prev_hash: state.tip_hash,
        transactions: vec![
            make_coinbase(4, vec![TxOutput { value: SUBSIDY + 5_000, script_pubkey: miner_falcon.script_pubkey() }]),
            alice_bundle.tx_portal.clone(),
            cpfp_tx,
        ],
        portal_proofs: vec![PortalProofEntry {
            txid: alice_bundle.tx_portal.txid(),
            pool_root: alice_bundle.pool_root,
            smt_proof: alice_bundle.pool_smt_proof.clone(),
        }],
    };
    let c4 = b4.portal_proofs_commitment();
    b4.transactions[0].outputs.push(TxOutput {
        value: 0,
        script_pubkey: portal_ext_coinbase_script(c4),
    });
    assert!(state.validate_block_legacy(&b4).is_ok());
    let (s4, _) = state.apply_block(&b4).expect("Portal + Falcon-512 CPFP block valid");
    println!(
        "[PORTAL] Block 4 executed {} Tx_portal + {} OP_2->OP_3 Falcon-512 CPFP (LegacyValid = OK, SoftForkValid = OK)",
        s4.portal_tx_count, s4.pq_tx_count
    );
    println!("\nDemo completed cleanly with 100% consensus verification.");
}

fn run_serve(bind_addr: &str, allow_insecure_remote: bool) {
    let parsed_addr: std::net::SocketAddr = bind_addr.parse().unwrap_or_else(|e| {
        eprintln!("Invalid bind address '{}': {}", bind_addr, e);
        std::process::exit(1);
    });
    if !parsed_addr.ip().is_loopback() && !allow_insecure_remote {
        eprintln!(
            "Refusing to bind plaintext HTTP Signing Pool on non-loopback address {} without --allow-insecure-remote.\n\
             Terminate TLS in a reverse proxy or bind to 127.0.0.1 to protect the operator admin bearer token.",
            parsed_addr
        );
        std::process::exit(1);
    }

    let params = ChainParams {
        h_start: 1,
        epoch_interval: 100,
        h_cut: 100,
        h_pq_active: 100,
        block_subsidy: SUBSIDY,
        coinbase_maturity: DEFAULT_COINBASE_MATURITY,
        ..ChainParams::default()
    };
    let op_key = LegacyKeyPair::from_seed_label("serve-operator");
    let op_fund = OutPoint { txid: [0xff; 32], vout: 0 };
    let mut genesis = vec![(
        op_fund,
        TxOutput {
            value: 100_000_000,
            script_pubkey: op_key.p2wpkh_script(),
        },
    )];
    for i in 0u32..500 {
        let key = LegacyKeyPair::from_seed_label(&format!("utxo-{}", i));
        let mut txid = [0u8; 32];
        txid[..4].copy_from_slice(&i.to_le_bytes());
        genesis.push((
            OutPoint { txid, vout: 0 },
            TxOutput {
                value: 1_000_000,
                script_pubkey: key.p2wpkh_script(),
            },
        ));
    }
    let mut state = ChainState::new(params.clone(), genesis);
    let u0 = state.utxos[&op_fund].output.clone();
    let carrier_tx = build_carrier_funding_tx(op_fund, &u0, &op_key, 0, 1_000);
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
    let ep0 = state.epochs[&0].clone();

    let engine = PoolEngine::new(
        PoolConfig {
            session_label: "qntmportal-serve-0".into(),
            chain_id: params.chain_id,
            h_cut: params.h_cut,
            min_utxo_sats: 10_000,
            max_participants: 100_000,
            auto_close_round1_at_capacity: false,
            admission_policy: AdmissionPolicy::HashcashPow { difficulty_bits: 12 },
            stark_size_bytes: REALISTIC_STARK_PROOF_BYTES,
        },
        ep0,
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
    let server = PoolServerHandle::start(bind_addr, engine).expect("bind server");
    println!("Quantum Portal Signing Pool listening on {}", server.base_url());
    eprintln!(
        "[ADMIN] Operator Bearer Token (keep secret; pass only to /v1/admin/*): {}",
        server.admin_token()
    );
    println!("Try: curl -s {}/v1/info | jq", server.base_url());
    println!("Press Ctrl+C to stop.");
    loop {
        thread::park();
    }
}

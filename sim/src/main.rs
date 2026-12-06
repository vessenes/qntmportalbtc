//! Quantum Portal Interactive Simulator & Scale Benchmark Harness.
//!
//! Runs:
//! 1. Real cryptographic wire-size, SegWit weight/vByte, and CPU timing measurements
//!    (ECDSA P2WPKH, Schnorr P2TR, Tx_portal, OP_2 WOTS+ w=256, OP_3 FN-DSA-512 / Falcon-512).
//! 2. 180,000,000-UTXO Golomb-Rice compressed bitmask benchmarks across realistic pool sizes
//!    (10k, 100k, 1M, 5M, and extrapolated 50M UTXOs across 2027).
//! 3. Steady-state Falcon-512 block capacity analysis (4x SegWit discount vs 8x/16x PQ discount).

use std::collections::BTreeMap;
use std::env;
use std::time::Instant;

use qntmportal_sim::crypto::{
    pool_anchor_marker_hash, tagged_hash, verify_falcon512, verify_wots, FalconKeyPair,
    LegacyKeyPair, WotsKeyPair, FALCON512_PK_SIZE, FALCON512_SIG_SIZE, WOTS_WITNESS_PAYLOAD_SIZE,
};
use qntmportal_sim::golomb::{decode_indices, encode_indices, optimal_rice_param};
use qntmportal_sim::merkle::{
    pool_smt_leaf, smt_empty_leaf_hash, SparseMerkleTree,
};
use qntmportal_sim::pool::{EpochSnapshot, REALISTIC_STARK_PROOF_BYTES};
use qntmportal_sim::types::{
    portal_ext_coinbase_script, Block, OutPoint, PortalProofEntry, ScriptPubKey, Transaction,
    TxInput, TxOutput, Witness,
};
use rand_chacha::ChaCha20Rng;
use rand_core::SeedableRng;

const BLOCK_MAX_WEIGHT: usize = 4_000_000;
const BLOCKS_PER_YEAR: usize = 52_560;
const SIM_UTXO_SET_SIZE: u32 = 180_000_000;

fn main() {
    if env::args().any(|a| a == "--vectors") {
        print_spec_test_vectors();
        return;
    }

    println!("=========================================================================");
    println!("  Quantum Portal Simulator & Benchmark Report (OP_2 WOTS+ | OP_3 FN-DSA-512)");
    println!("=========================================================================\n");

    let (pq_base, pq_wit) = bench_crypto_and_tx_weights();
    bench_golomb_rice_180m_scale();
    bench_steady_state_falcon_throughput(pq_base, pq_wit);
}

fn to_hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write;
        let _ = write!(&mut s, "{:02x}", b);
    }
    s
}

/// Print deterministic hex test vectors referenced in `spec/bip-quantum-portal.md`.
fn print_spec_test_vectors() {
    println!("=== Vector 1: Domain-Separated Tagged Constants ===");
    println!("POOL_ANCHOR_MARKER_HASH = {}", to_hex(&pool_anchor_marker_hash()));
    println!("SMT_EMPTY_LEAF_0        = {}", to_hex(&smt_empty_leaf_hash()));

    println!("\n=== Vector 2: Canonical Epoch Snapshot (N_e = 3) ===");
    let op_a = OutPoint { txid: [0x22; 32], vout: 0 };
    let op_b = OutPoint { txid: [0x11; 32], vout: 1 };
    let op_c = OutPoint { txid: [0x11; 32], vout: 0 };
    let spk_a = ScriptPubKey::P2WPKH([0xaa; 20]);
    let spk_b = ScriptPubKey::P2PKH([0xbb; 20]);
    let spk_c = ScriptPubKey::P2TR([0xcc; 32]);
    // Supplied out of order: canonical sort is (creation_height, txid_wire_bytes, vout) -> [op_c(h=100), op_b(h=100), op_a(h=101)]
    let ep = EpochSnapshot::build(
        0,
        101,
        vec![
            (op_a, TxOutput { value: 300_000, script_pubkey: spk_a }, 101),
            (op_b, TxOutput { value: 200_000, script_pubkey: spk_b }, 100),
            (op_c, TxOutput { value: 100_000, script_pubkey: spk_c }, 100),
        ],
    );
    for rec in &ep.entries {
        println!(
            "  index={} h={} txid={}.. vout={} val={}",
            rec.index,
            rec.creation_height,
            to_hex(&rec.outpoint.txid[..4]),
            rec.outpoint.vout,
            rec.output.value
        );
    }
    println!("U_epoch_0 = {}", to_hex(&ep.root));

    println!("\n=== Vector 3: Exact Golomb-Rice Bitmask Delta ===");
    let gr1 = encode_indices(&[0, 2], 4).unwrap();
    let gr2 = encode_indices(&[3, 17, 42], 100).unwrap();
    println!("indices=[0,2] N_e=4   -> {}", to_hex(&gr1));
    println!("indices=[3,17,42] N_e=100 -> {}", to_hex(&gr2));

    println!("\n=== Vector 4: 28-Level Canonical SMT & Compressed Proof ===");
    let wots_seed = tagged_hash("QuantumPortal/test-vector-seed", b"alice-v0");
    let wots_alice = WotsKeyPair::derive(wots_seed, op_c);
    let wots_bob = WotsKeyPair::derive(tagged_hash("QuantumPortal/test-vector-seed", b"bob-v0"), op_a);
    let leaf0 = pool_smt_leaf(0, &op_c, &wots_alice.pk_hash);
    let leaf2 = pool_smt_leaf(2, &op_a, &wots_bob.pk_hash);
    let mut entries = BTreeMap::new();
    entries.insert(0u32, leaf0);
    entries.insert(2u32, leaf2);
    let smt = SparseMerkleTree::from_entries(&entries).unwrap();
    let proof0 = smt.proof(0).unwrap();
    assert!(SparseMerkleTree::verify(&leaf0, &proof0, &smt.root()));
    println!("alice_wots_pub_seed     = {}", to_hex(&wots_alice.pub_seed));
    println!("alice_wots_pk_hash      = {}", to_hex(&wots_alice.pk_hash));
    println!("smt_leaf_0              = {}", to_hex(&leaf0));
    println!("R_pool                  = {}", to_hex(&smt.root()));
    println!("proof0.epoch_index      = {}", proof0.epoch_index);
    println!("proof0.non_empty_mask   = 0x{:08x}", proof0.non_empty_mask);
    println!("proof0.siblings.len     = {}", proof0.siblings.len());
    println!("proof0.canonical_bytes  = {}", to_hex(&proof0.serialize_canonical()));

    println!("\n=== Vector 5: Canonical Tx_portal, pq_sighash, and QPRT Commitment ===");
    let tx_portal = Transaction::new_unsigned_portal(op_c, 100_000, wots_alice.pk_hash, smt.root(), 980_000);
    let portal_txid = tx_portal.txid();
    let op2_out = tx_portal.outputs[0].clone();
    let op3_dest = ScriptPubKey::Op3PqFalcon([0xdd; 32]);
    let bridge_tx = Transaction {
        version: 2,
        inputs: vec![TxInput {
            prevout: OutPoint { txid: portal_txid, vout: 0 },
            script_sig: Vec::new(),
            sequence: 0xffff_fffe,
            witness: Witness::Empty,
        }],
        outputs: vec![TxOutput { value: 99_000, script_pubkey: op3_dest }],
        lock_time: 0,
    };
    let pq_sh = bridge_tx.pq_sighash(0, std::slice::from_ref(&op2_out));
    let wots_sig = wots_alice.sign_once(&pq_sh).expect("deterministic vector WOTS sig");
    assert!(verify_wots(&wots_alice.pub_seed, &pq_sh, &wots_sig, &wots_alice.pk_hash));
    let mut bad_wots_sig = wots_sig.clone();
    bad_wots_sig[0] ^= 0x01;
    assert!(!verify_wots(&wots_alice.pub_seed, &pq_sh, &bad_wots_sig, &wots_alice.pk_hash));
    let wots_sig_sha256 = {
        use sha2::{Digest, Sha256};
        let d = Sha256::digest(&wots_sig);
        let mut out = [0u8; 32];
        out.copy_from_slice(&d);
        out
    };
    let ext_entry = PortalProofEntry {
        txid: portal_txid,
        pool_root: smt.root(),
        smt_proof: proof0,
    };
    let mut ext_payload = Vec::new();
    ext_payload.extend_from_slice(&1u32.to_le_bytes());
    ext_payload.extend_from_slice(&ext_entry.try_serialize_canonical().unwrap());
    let blk = Block {
        height: 980_001,
        prev_hash: [0u8; 32],
        transactions: vec![],
        portal_proofs: vec![ext_entry],
    };
    let qprt_commit = blk.portal_proofs_commitment();
    let qprt_script = portal_ext_coinbase_script(qprt_commit);
    println!("tx_portal_base_hex      = {}", to_hex(&tx_portal.serialize_base()));
    println!("tx_portal_txid          = {}", to_hex(&portal_txid));
    println!("bridge_pq_sighash       = {}", to_hex(&pq_sh));
    println!("bridge_wots_sig_len     = {}", wots_sig.len());
    println!("bridge_wots_sig_prefix  = {}", to_hex(&wots_sig[..32]));
    println!("bridge_wots_sig_sha256  = {}", to_hex(&wots_sig_sha256));
    println!("portal_ext_payload_len  = {}", ext_payload.len());
    println!("portal_ext_payload_hex  = {}", to_hex(&ext_payload));
    println!("qprt_commitment         = {}", to_hex(&qprt_commit));
    println!("qprt_coinbase_spk       = {}", to_hex(&qprt_script.to_bytes()));
}

fn bench_crypto_and_tx_weights() -> (usize, usize) {
    let mut rng = ChaCha20Rng::seed_from_u64(20270101);
    let legacy_key = LegacyKeyPair::from_seed_label("bench-legacy");
    let op = OutPoint {
        txid: [0x11; 32],
        vout: 0,
    };

    // 1. Baseline 1-in-2-out P2WPKH tx
    let p2wpkh_spent = TxOutput {
        value: 100_000_000,
        script_pubkey: legacy_key.p2wpkh_script(),
    };
    let mut p2wpkh_tx = Transaction {
        version: 2,
        inputs: vec![TxInput {
            prevout: op,
            script_sig: Vec::new(),
            sequence: 0xffff_fffe,
            witness: Witness::Empty,
        }],
        outputs: vec![
            TxOutput {
                value: 50_000_000,
                script_pubkey: legacy_key.p2wpkh_script(),
            },
            TxOutput {
                value: 49_999_000,
                script_pubkey: legacy_key.p2wpkh_script(),
            },
        ],
        lock_time: 0,
    };
    let sh = p2wpkh_tx.legacy_sighash(0, &p2wpkh_spent);
    legacy_key.sign_legacy_input(&mut p2wpkh_tx.inputs[0], &p2wpkh_spent, &sh);

    // 2. Baseline 1-in-2-out P2TR tx
    let p2tr_spent = TxOutput {
        value: 100_000_000,
        script_pubkey: legacy_key.p2tr_script(),
    };
    let mut p2tr_tx = Transaction {
        version: 2,
        inputs: vec![TxInput {
            prevout: op,
            script_sig: Vec::new(),
            sequence: 0xffff_fffe,
            witness: Witness::Empty,
        }],
        outputs: vec![
            TxOutput {
                value: 50_000_000,
                script_pubkey: legacy_key.p2tr_script(),
            },
            TxOutput {
                value: 49_999_000,
                script_pubkey: legacy_key.p2tr_script(),
            },
        ],
        lock_time: 0,
    };
    let sh = p2tr_tx.legacy_sighash(0, &p2tr_spent);
    legacy_key.sign_legacy_input(&mut p2tr_tx.inputs[0], &p2tr_spent, &sh);

    // 3. WOTS+ keygen, sign, verify timing + Tx_portal + OP_2 -> OP_3 bridge tx
    let t0 = Instant::now();
    let wots = WotsKeyPair::derive(tagged_hash("bench", b"wots"), op);
    let wots_keygen_us = t0.elapsed().as_micros();

    let mut portal_tx = Transaction::new_unsigned_portal(
        op,
        p2wpkh_spent.value,
        wots.pk_hash,
        [0xab; 32],
        980_000,
    );
    let psh = portal_tx.legacy_sighash(0, &p2wpkh_spent);
    legacy_key.sign_legacy_input(&mut portal_tx.inputs[0], &p2wpkh_spent, &psh);

    // 4. FN-DSA-512 (Falcon-512) keygen, sign, verify timing
    let t0 = Instant::now();
    let falcon = FalconKeyPair::generate(&mut rng);
    let falcon_keygen_us = t0.elapsed().as_micros();

    let op2_spent = portal_tx.outputs[0].clone();
    let mut bridge_tx = Transaction {
        version: 2,
        inputs: vec![TxInput {
            prevout: OutPoint {
                txid: portal_tx.txid(),
                vout: 0,
            },
            script_sig: Vec::new(),
            sequence: 0xffff_fffe,
            witness: Witness::Empty,
        }],
        outputs: vec![TxOutput {
            value: op2_spent.value - 5_000,
            script_pubkey: falcon.script_pubkey(),
        }],
        lock_time: 0,
    };
    let bsh = bridge_tx.pq_sighash(0, std::slice::from_ref(&op2_spent));
    let t0 = Instant::now();
    let wots_sig = wots.sign(&bsh);
    let wots_sign_us = t0.elapsed().as_micros();
    let t0 = Instant::now();
    assert!(verify_wots(&wots.pub_seed, &bsh, &wots_sig, &wots.pk_hash));
    let wots_verify_us = t0.elapsed().as_micros();
    bridge_tx.inputs[0].witness = Witness::Op2Wots {
        pub_seed: wots.pub_seed,
        wots_sig,
    };

    // 5. Native OP_3 Falcon-512 1-in-2-out PQ Tx
    let op3_spent = bridge_tx.outputs[0].clone();
    let mut pq_tx = Transaction {
        version: 2,
        inputs: vec![TxInput {
            prevout: OutPoint {
                txid: bridge_tx.txid(),
                vout: 0,
            },
            script_sig: Vec::new(),
            sequence: 0xffff_fffe,
            witness: Witness::Empty,
        }],
        outputs: vec![
            TxOutput {
                value: 40_000_000,
                script_pubkey: falcon.script_pubkey(),
            },
            TxOutput {
                value: op3_spent.value - 40_000_000 - 5_000,
                script_pubkey: falcon.script_pubkey(),
            },
        ],
        lock_time: 0,
    };
    let pqsh = pq_tx.pq_sighash(0, std::slice::from_ref(&op3_spent));
    let t0 = Instant::now();
    let fsig = falcon.sign(&mut rng, &pqsh);
    let falcon_sign_us = t0.elapsed().as_micros();
    let t0 = Instant::now();
    assert!(verify_falcon512(&falcon.pk, &fsig, &pqsh, &falcon.pk_hash));
    let falcon_verify_us = t0.elapsed().as_micros();
    pq_tx.inputs[0].witness = Witness::Op3Falcon {
        pubkey: falcon.pk.clone(),
        sig: fsig,
    };

    // Estimate Portal 28-level SMT proof entry overhead for a 1,000,000-leaf pool (~20 non-empty siblings):
    // PortalProofEntry = txid(32) + pool_root(32) + epoch_index(4) + non_empty_mask(4) + len(1) + 20*32 = 713 B
    let smt_proof_1m_bytes = 64 + 4 + 4 + 1 + 20 * 32; // 713 bytes full entry in coinbase extension

    println!("1. TRANSACTION SIZES & CRYPTO TIMINGS (REAL PRIMITIVES)");
    println!("-------------------------------------------------------------------------");
    println!(
        "{:<36} {:>9} {:>9} {:>9} {:>9}",
        "Transaction Type", "Base (B)", "Full (B)", "Weight", "vBytes"
    );
    for (name, tx) in [
        ("Legacy P2WPKH (1-in, 2-out)", &p2wpkh_tx),
        ("Legacy P2TR   (1-in, 2-out)", &p2tr_tx),
        ("Tx_portal (P2WPKH->OP_2+OP_RET)", &portal_tx),
        ("OP_2 -> OP_3 WOTS+ Bridge (1->1)", &bridge_tx),
        ("OP_3 -> OP_3 Falcon-512 (1->2)", &pq_tx),
    ] {
        println!(
            "{:<36} {:>9} {:>9} {:>9} {:>9}",
            name,
            tx.serialize_base().len(),
            tx.serialize_full().len(),
            tx.weight(),
            tx.vsize()
        );
    }
    println!(
        "  + Portal 28-level SMT entry in coinbase ext (1M-leaf pool, ~20 non-empty levels): {} B (prunable)",
        smt_proof_1m_bytes
    );
    println!(
        "  + One-time total first-spend (Tx_portal + OP_2->OP_3 CPFP): {} vB ({} B raw + {} B ext)",
        portal_tx.vsize() + bridge_tx.vsize(),
        portal_tx.serialize_full().len() + bridge_tx.serialize_full().len(),
        smt_proof_1m_bytes
    );
    println!();
    println!(
        "  WOTS+ (w=256, SHA-256, {} B witness): keygen = {:>5} us | sign = {:>4} us | verify = {:>4} us",
        WOTS_WITNESS_PAYLOAD_SIZE, wots_keygen_us, wots_sign_us, wots_verify_us
    );
    println!(
        "  FN-DSA-512 (Falcon-512, {} B pk + {} B sig): keygen = {:>5} us | sign = {:>4} us | verify = {:>4} us\n",
        FALCON512_PK_SIZE, FALCON512_SIG_SIZE, falcon_keygen_us, falcon_sign_us, falcon_verify_us
    );
    let pq_base = pq_tx.serialize_base().len();
    let pq_wit = pq_tx.serialize_full().len() - pq_base;
    (pq_base, pq_wit)
}

fn bench_golomb_rice_180m_scale() {
    println!("2. 180,000,000-UTXO EPOCH BITMASK BENCHMARKS (EXACT GOLOMB-RICE, 0% FP)");
    println!("-------------------------------------------------------------------------");
    println!(
        "{:>10} {:>5} {:>11} {:>8} {:>11} {:>10} {:>10} {:>9}",
        "Pool UTXOs", "p", "Delta (KB)", "B/UTXO", "+STARK(KB)", "Anchor vB", "Enc (ms)", "Dec (ms)"
    );

    let mut per_1m_vbytes = 0usize;
    for &count in &[10_000usize, 100_000, 1_000_000, 5_000_000] {
        // Generate deterministic evenly-jittered sorted subset of [0, 180_000_000).
        let stride = (SIM_UTXO_SET_SIZE as u64) / (count as u64);
        let mut indices = Vec::with_capacity(count);
        let mut x: u64 = 0x9e37_79b9_7f4a_7c15;
        for i in 0..count {
            // Simple xorshift64* jitter within stride bucket
            x ^= x >> 12;
            x ^= x << 25;
            x ^= x >> 27;
            let jitter = (x.wrapping_mul(0x2545_f491_4f6c_dd1d)) % stride.max(1);
            let idx = ((i as u64) * stride + jitter) as u32;
            indices.push(idx);
        }

        let p = optimal_rice_param(SIM_UTXO_SET_SIZE, count);
        let t0 = Instant::now();
        let encoded = encode_indices(&indices, SIM_UTXO_SET_SIZE).unwrap();
        let enc_ms = t0.elapsed().as_secs_f64() * 1_000.0;

        let t0 = Instant::now();
        let decoded = decode_indices(&encoded, SIM_UTXO_SET_SIZE).unwrap();
        let dec_ms = t0.elapsed().as_secs_f64() * 1_000.0;
        assert_eq!(decoded, indices);

        let delta_bytes = encoded.len();
        let total_witness = delta_bytes + REALISTIC_STARK_PROOF_BYTES + 120;
        let anchor_base = 160usize; // 2 inputs + 1 output base bytes
        let anchor_vbytes = (anchor_base * 4 + total_witness + 3) / 4;
        if count == 1_000_000 {
            per_1m_vbytes = anchor_vbytes;
        }

        println!(
            "{:>10} {:>5} {:>11.1} {:>8.2} {:>11.1} {:>10} {:>10.1} {:>9.1}",
            count,
            p,
            delta_bytes as f64 / 1024.0,
            delta_bytes as f64 / count as f64,
            (delta_bytes + REALISTIC_STARK_PROOF_BYTES) as f64 / 1024.0,
            anchor_vbytes,
            enc_ms,
            dec_ms
        );
    }

    let fifty_m_vbytes = per_1m_vbytes * 50;
    let fifty_m_blocks = fifty_m_vbytes as f64 / (BLOCK_MAX_WEIGHT as f64 / 4.0);
    let pct_year = (fifty_m_blocks / BLOCKS_PER_YEAR as f64) * 100.0;
    println!();
    println!(
        "  50M UTXOs (50 x 1M pools): {:.1} MB vBytes = {:.1} full blocks = {:.4}% of 2027 blockspace!",
        fifty_m_vbytes as f64 / (1024.0 * 1024.0),
        fifty_m_blocks,
        pct_year
    );
    println!(
        "  Permanent node RAM (First-Pool-Wins u16 pool_id + u32 epoch_index = 6 B/UTXO over 50M / 180M): {:.1} MiB sparse | {:.1} MiB dense (+ 32 B/pool root)\n",
        (50_000_000.0 * 6.0) / (1024.0 * 1024.0),
        (SIM_UTXO_SET_SIZE as f64 * 6.0) / (1024.0 * 1024.0)
    );
}

fn bench_steady_state_falcon_throughput(base_bytes: usize, wit_bytes: usize) {
    println!("3. STEADY-STATE FALCON-512 (OP_3) BLOCK CAPACITY ANALYSIS");
    println!("-------------------------------------------------------------------------");
    let p2tr_vbytes = 154usize;
    let p2tr_per_block = (BLOCK_MAX_WEIGHT / 4) / p2tr_vbytes;

    println!(
        "  Baseline P2TR (1-in, 2-out, {} vB): ~{} txs/block (~{:.1} tx/s)",
        p2tr_vbytes,
        p2tr_per_block,
        p2tr_per_block as f64 / 600.0
    );

    for (label, wit_divisor) in [
        ("Standard BIP-141 4x witness discount", 4.0f64),
        ("Proposed 8x PQ witness discount (soft-fork incompatible*)", 8.0),
        ("Proposed 16x PQ witness discount (requires max block >4MB)", 16.0),
    ] {
        let eff_vbytes = base_bytes as f64 + (wit_bytes as f64 / wit_divisor);
        let txs_per_block = ((BLOCK_MAX_WEIGHT / 4) as f64 / eff_vbytes).floor() as usize;
        let raw_block_mb = (txs_per_block * (base_bytes + wit_bytes)) as f64 / (1024.0 * 1024.0);
        println!(
            "  {:<58} -> {:>5.0} vB | {:>4} tx/blk ({:.2} tx/s, {:.2} MB raw)",
            label,
            eff_vbytes,
            txs_per_block,
            txs_per_block as f64 / 600.0,
            raw_block_mb
        );
    }
    println!("  *Note: Keeping strict soft-fork compatibility preserves BIP-141 4x witness discount (~3.4x fewer");
    println!("   txs/block than P2TR for Falcon-512) unless paired with future block-level STARK aggregation.");
}

# Quantum Portal (`qntmportalbtc`)

**Non-Confiscatory Post-Quantum Bitcoin Migration via Signing Pools and Dual-Partition Isolation**

A draft Bitcoin Improvement Proposal (**Quantum Portal: Non-Confiscatory PQ Migration**), Rust consensus simulator, reference 2-round Signing Pool implementation, and Lean 4 formal verification suite.

**Author:** Peter Vessenes (`vessenes@gmail.com`)  
**License:** BSD-2-Clause

> **Research Prototype & Draft Status Notice:**
> - **Simulated STARK Backend:** The Signing Pool protocol is designed to be trustless under a sound FRI/STARK proof system, **but this repository currently uses an explicitly documented deterministic STARK simulation stub** (`sim/src/pool.rs`). Successful proof verification in this prototype exercises all surrounding consensus, SMT, and pool state machines, but does **not** yet cryptographically prove legacy-key authorization. Production deployment requires substituting a real FRI/STARK backend.
> - **BIP 360 Coordination:** Both this Draft and Draft BIP 360 (P2MR) currently reference SegWit v2 (`OP_2 <32B>`). Witness version allocation (`OP_2`/`OP_3`) is provisional pending coordination on `bitcoin-dev`.

---

## Core Idea

Quantum Portal decouples Bitcoin's post-quantum upgrade from both **coin confiscation** and **immediate steady-state PQ signature standardization**:

1. **Zero-Confiscation Dual-Partition Value Isolation:** Rather than freezing or burning unmigrated legacy UTXOs after a cutoff height `H_cut`, consensus separates post-cutoff value into two strictly disjoint partitions on one proof-of-work chain: **PQ-Safe** (`OP_2`/`OP_3`, PQ coinbase subsidy, and pre-cutoff pool-committed UTXOs) and **Uncommitted Legacy** (all other spendable scripts—including `P2SH`, `P2WSH`, wrapped SegWit, and un-enrolled single-key outputs—which remain spendable indefinitely under legacy rules, never able to enter the PQ-Safe partition or convert fees into PQ-Safe coinbase outputs).
2. **2-Round Signing Pools (Zero Per-User On-Chain Txs Before Cutoff):** Holders enroll single-key legacy UTXOs (`P2PK`, `P2PKH`, `P2WPKH`, `P2TR`) off-chain without sharing `Tx_portal`, legacy signatures, or hidden public keys. Coordinators publish one soft-fork anchor carrying a **28-level canonical Sparse Merkle Tree root (`R_pool`)** keyed strictly by `epoch_index`, a lossless **Golomb-Rice compressed delta** over canonical Epoch UTXO snapshots, and an aggregated STARK proof—committing an estimated **50 million UTXOs in ~0.031% of a year's blockspace** (assuming a 150 KB STARK profile) while adding 6 packed logical bytes (`u16` `pool_id` + `u32` `epoch_index`) per committed UTXO (~286.1 MiB packed for 50M committed / ~1,030.0 MiB = ~1.01 GiB packed for 180M total UTXOs).
3. **PQ-Scheme-Agnostic Portal Bridge (`OP_2` Tagged-SHA-256 WOTS):** Pre-cutoff commitments bind to a 32-byte pure-SHA-256 **address-tweaked WOTS** (`w=256`, `1,120 B` witness payload) public key hash. After `H_cut`, committed UTXOs cross once via a canonical 1-input, 0-fee, `version=2`, `sequence=0xfffffffe`, `nLockTime=H_cut` **`Tx_portal`** into `OP_2`, and bridge via CPFP into whatever Phase-2 steady-state PQ output (`OP_3`) Bitcoin activates (benchmarked here with **FN-DSA-512 / Falcon-512**).

---

## Repository Layout

| Path | Description |
|---|---|
| [`spec/bip-quantum-portal.md`](spec/bip-quantum-portal.md) | BIP 3-formatted draft specification with architecture, consensus rules, security analysis, BIP 360 & P2P transport disclosures, and deterministic hex test vectors. |
| [`sim/`](sim/) | Rust consensus simulator & benchmark harness (`qntmportal-sim`): real `k256` ECDSA/Schnorr (plus wrapped `P2SH-P2WPKH` `LegacyOther`), real address-tweaked tagged-SHA-256 WOTS with file-backed durable one-time guard (`WotsKeyPair::sign_once_durable`), real `fn-dsa` Falcon-512, bounded exact Golomb-Rice codec (180M-UTXO scale), 28-level canonical SMT, dual validators (`validate_block_legacy` vs `validate_block_softfork`), checked `MAX_MONEY`, BIP 30 freshness, coinbase maturity, and exact reorg undo (`BlockUndo`). *(Uses a documented STARK verifier stub.)* |
| [`pool/`](pool/) | Reference 2-round Signing Pool (`qntmportal-pool`): multi-threaded bounded JSON-over-HTTP/1.1 server parameterized by `chain_id`, fail-closed CSPRNG bearer auth on `/v1/admin/*`, per-read absolute deadlines, resumable Hashcash PoW and conflict-checked single-use Lightning invoice admission, wallet client (`complete_round2_with_persist` invokes a caller-supplied persistence hook before transmitting Round 2, paired with atomic `persist_portal_bundle_atomic` / `load_portal_bundle`; low-level `submit_round2` is transport-only; verifies locally trusted `chain_id`/`H_cut`/`U_epoch` & 28-level SMT proof before signing; never transmits `Tx_portal` or legacy sigs), and atomic public JSON archive export (`PoolArchive::reconstruct_smt`). |
| [`formal/`](formal/) | Lean 4.36.0 machine-checked formal verification suite (`QuantumPortal`, 6 modules, **zero `sorry`s**, **zero custom axioms**): five theorem families proving Zero Quantum Dilution (`no_legacy_fee_laundering`, `zero_quantum_dilution_chain`), STARK-sound Zero Confiscation (`zero_confiscation_block_chain_from_stark_soundness`), generic 28-level SMT collision extraction & **Old-vs-New malicious-pool later-spend attack separation** (`old_scheme_allows_malicious_pool_later_spend` vs `new_smt_scheme_blocks_malicious_pool_later_spend` & `end_to_end_enrolled_chain_requires_owner_wots_for_later_spend`), Soft-Fork Inclusion, Epoch-from-empty reachability, productive/redundant anchor `PoolId` skipping (`productive_redundant_productive_anchor_trace`), and `NoDupKeys`-preserving Reorg Rollback. |

---

## Quickstart

### Prerequisites
- Rust toolchain (`cargo` / `rustc` 1.88+, Edition 2021)
- Optional (for formal proofs): Lean 4.36.0 (`elan` / `lake`)

### Commands

```bash
# Run all Rust consensus, pool, attack-separation, and BIP test-vector suites
cargo test --workspace

# Run the live networked 2-round Signing Pool + consensus end-to-end demo
cargo run -p qntmportal-pool --release -- demo

# Start a local interactive HTTP Signing Pool server on 127.0.0.1:8339
cargo run -p qntmportal-pool --release -- serve 127.0.0.1:8339

# Run simulator crypto timing & 180,000,000-UTXO Golomb-Rice benchmarks
cargo run -p qntmportal-sim --release

# Print deterministic hex test vectors matching spec/bip-quantum-portal.md
cargo run -p qntmportal-sim -- --vectors

# Build & kernel-check all Lean 4 proofs (zero sorrys, zero custom axioms)
cd formal && lake build && lake env leanchecker QuantumPortal
```

---

## Empirical Highlights (`cargo run -p qntmportal-sim --release`)

- **One-Time First Spend (`Tx_portal` + `OP_2 -> OP_3` CPFP):** `163 vB` (simulator compact-ECDSA parent) + `376 vB` = **`539 vB`** (+ `713 B` prunable 28-level SMT proof entry in coinbase `QPRT` extension assuming 20 non-empty siblings typical of a 1M-leaf pool).
- **Steady-State `OP_3` FN-DSA-512 (1-in, 2-out):** `530 vB` (~`1,886` tx/block at BIP 141 4x witness discount; ~`15 us` pure-integer verification measured on Apple Silicon `--release`).
- **Modeled Signing Pool Anchors (180M-UTXO Epoch, assuming 160 base B + 120 witness-overhead B + 150 KB STARK profile):**
  - `100,000` UTXOs → `75,985 vB` (`1.53 B/UTXO` delta)
  - `1,000,000` UTXOs → `328,417 vB` (`1.16 B/UTXO` delta, ~1/3 block)
  - `50,000,000` UTXOs (50 × 1M pools) → `16.4` full blocks (**`0.0312%`** of one year's blockspace)
- **Packed Per-UTXO Binding Width (`First-Pool-Wins`, 6 B logical fields `u16 + u32`):** `286.1 MiB` packed for 50M committed UTXOs / `1,030.0 MiB` (`~1.01 GiB`) packed for 180M total UTXOs + `32 B` per productive pool root *(in-memory Rust `Option<PoolBinding>` structs and map containers carry additional runtime overhead)*.

---

## Simulation & Formal-Model Scope

This repository is a research prototype and draft BIP companion:
- **STARK Verifier Stub:** Consensus in `sim/` verifies a deterministic domain-separated proof stub (`verifier_version`, `chain_id`, `epoch_id`, `U_e`, `R_pool`, `SHA256(bitmask_delta)`, `H_cut`, exact profile byte length). Production Bitcoin deployment requires substituting a sound FRI/STARK circuit and verifier.
- **Legacy Sighash / Wire Model:** `sim/` models simplified legacy sighashes, compact 64-byte ECDSA stacks, and direct `Block.portal_proofs` attachment rather than full Bitcoin Core Script/BIP 143/BIP 341 consensus serialization and P2P sidecar transport.
- **Lean 4 Abstract Model:** Proves protocol-level state-machine and SMT security invariants over `Hash32 := Nat`, unbounded `Nat` satoshis, abstract `computeEpochRoot`, omitted UTXO creation-height tracking, and parameterized cryptographic oracles (with generic collision extraction instantiated by tagged SHA-256), while `sim/` independently tests checked `u64`/`MAX_MONEY` arithmetic, creation-height matching, and real cryptographic primitives.

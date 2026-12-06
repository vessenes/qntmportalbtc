```
  BIP: ?
  Layer: Consensus (soft fork)
  Title: Quantum Portal: Non-Confiscatory PQ Migration
  Authors: Peter Vessenes <vessenes@gmail.com>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-2-Clause
  Version: 0.1.0
  Requires: 141, 143, 340, 341
```

## Abstract

This specification defines **Quantum Portal**, a phased Bitcoin soft fork that enables post-quantum (PQ) migration without confiscating unmigrated coins and without requiring immediate standardization of a final steady-state PQ signature scheme:

1. **Dual-Partition Value Isolation (Zero Confiscation):** After a cutoff height `H_cut`, consensus partitions the transaction graph into two disjoint value pools sharing one proof-of-work chain: **PQ-Safe** (native `OP_2`/`OP_3` outputs, PQ coinbase subsidy, and pre-cutoff pool-committed legacy UTXOs) and **Uncommitted Legacy** (legacy UTXOs that did not enroll before `H_cut`, including non-single-key scripts, which remain spendable under legacy rules indefinitely but cannot enter the PQ-Safe partition or convert fees into PQ-Safe coinbase outputs).
2. **Aggregated Signing Pools (Zero Per-User On-Chain Transactions Before Cutoff):** Holders enroll dormant single-key legacy UTXOs off-chain through permissionless 2-round **Signing Pools**. Each pool publishes one on-chain anchor carrying a 32-byte **28-level canonical Sparse Merkle Tree (SMT) root `R_pool`** (keyed strictly by `epoch_index`), a lossless **Golomb-Rice compressed index delta** over canonical Epoch UTXO snapshots, and an aggregated STARK proof—committing an estimated 50 million UTXOs in ~0.031% of one year's blockspace (under a 150 KB assumed STARK profile) while adding 6 packed bytes (`first_pool_id: u16`, `epoch_index: u32`) of logical state per committed UTXO (~286 MiB packed for 50M committed / ~1,030 MiB = ~1.01 GiB packed for 180M total UTXOs).
3. **PQ-Scheme-Agnostic Portal Bridge (`OP_2` Tagged-SHA-256 WOTS):** Pre-cutoff commitments bind to a 32-byte pure-SHA-256 **address-tweaked Winternitz One-Time Signature (WOTS)** public key hash, allowing Phase 1 (`H_start .. H_cut`) to deploy before Bitcoin selects a permanent steady-state PQ output type (`OP_3`, benchmarked here with FN-DSA-512 / Falcon-512).

*(Draft Status & Open Design Items: This is an early `Draft` specification intended to initiate `bitcoin-dev` review. Three consensus-critical items remain open prior to advancing toward interoperable deployment: (1) coordinating witness version allocation to resolve a wire-encoding collision with Draft BIP 360 on `OP_2 <32B>`, (2) specifying P2P wire transport and weight accounting for the `QPRT` portal-proof extension, and (3) specifying the production FRI/STARK arithmetization and verifier parameters.)*

## Motivation

Bitcoin's post-quantum transition faces three coupled challenges:

1. **Confiscation vs. Supply Dilution:** Millions of BTC reside in outputs with exposed elliptic-curve public keys (`P2PK`, `P2TR`, reused `P2PKH`/`P2WPKH`) or lost keys. Doing nothing risks a Cryptographically Relevant Quantum Computer (CRQC) stealing and flooding exposed coins into the fungible BTC supply. Conversely, freezing or burning unmigrated outputs conflicts with Bitcoin's non-confiscatory property-rights norm.
2. **On-Chain Migration Congestion:** Moving 50–180 million dormant UTXOs on-chain during a bounded pre-quantum migration window would saturate blockspace for months, inflate fees, disrupt cold-storage workflows, and expand the UTXO set.
3. **PQ Signature Scheme Uncertainty:** While NIST has standardized ML-DSA (FIPS 204), SLH-DSA (FIPS 205), and drafted FN-DSA (FIPS 206), consensus on Bitcoin's long-term PQ signature scheme (and possible block-level aggregation) remains unsettled—yet pre-Q-Day ownership commitments must be anchored before a CRQC arrives.

Quantum Portal decouples these three constraints:
- **Dual-Partition Value Isolation** lets markets independently value uncommitted quantum-exposed coins without confiscating any UTXO or splitting proof-of-work.
- **Signing Pools + Golomb-Rice Epoch Deltas + STARK Aggregation** compress millions of UTXO commitments into a small number of blocks with zero per-user on-chain transactions during the commit window.
- **`OP_2` Tagged-SHA-256 WOTS Portal Bridges** rely solely on SHA-256 and Bitcoin's one-time UTXO spend model, deferring the `OP_3` steady-state scheme decision until Phase 2.

## Specification

### Activation Schedule and Network Parameters

Quantum Portal activates across three consensus block heights satisfying `H_start < H_cut <= H_pq_active`, with **`H_cut < 500,000,000`** (`LOCKTIME_THRESHOLD`, required so Bitcoin's `IsFinalTx` unambiguously interprets `nLockTime = H_cut` as a block height rather than a UNIX timestamp):

| Parameter | Status / Scope | Description |
|---|---|---|
| `H_start`, `H_cut`, `H_pq_active` | Consensus (per-network, mainnet TBD) | Phase activation heights (`H_start < H_cut <= H_pq_active`, `H_cut < 500,000,000`). |
| `EPOCH_INTERVAL` | Consensus (per-network, mainnet TBD) | Blocks between consecutive Epoch snapshots (`> 0`; e.g., `4,032` blocks / ~4 weeks on mainnet, `10` blocks in simulator default). |
| `FINAL_SIGNING_BUFFER` | Consensus (per-network, mainnet TBD) | Minimum blocks between the last opened Epoch snapshot and `H_cut` (`H_e + FINAL_SIGNING_BUFFER <= H_cut`; e.g., `4,032` blocks on mainnet, `1` block in simulator default). Because this parameter determines which Epoch snapshots exist, it MUST be fixed as a per-network consensus constant upon activation. |
| `chain_id` | Consensus (per-network) | 32-byte domain separator committed inside STARK proofs (genesis block hash in production networks; `TaggedHash("QuantumPortal/sim-chain-id", "qntmportal-sim-v0")` in the simulator). |
| `REORG_SAFETY_DEPTH` | Local operator pruning policy (non-consensus) | Confirmation depth past `H_cut` after which a full node may locally discard historical `U_e` index tables (recommended policy: `>= 100` blocks). |

| Phase | Block Range | Active Consensus Rules |
|---|---|---|
| **Pre-Activation** | `H < H_start` | Standard Bitcoin consensus; no Quantum Portal rules apply. |
| **Phase 1: Commit Window** | `H_start <= H <= H_cut` | Canonical Epoch UTXO snapshots (`U_0, U_1, ...`); Signing Pool anchor transactions (`Witness::PoolAnchor`); `OP_2` WOTS spend rules; coinbase `QPRT` commitment format enforcement (empty extension only); all legacy UTXOs (including committed ones) remain liquid for normal spending. |
| **Phase 1b: Partition Cutoff** | `H > H_cut` | Signing Pool anchors permanently closed; strict 3-class disjoint transaction graph (`Tx_portal`, `Uncommitted Legacy`, `PQ`); per-input `first_pool != None` check rejects non-portal legacy spends on committed UTXOs; Dual-Partition Coinbase anti-laundering active; `QPRT` portal-proof extension enabled for `Tx_portal`. |
| **Phase 2: Steady-State PQ** | `H >= H_pq_active` | Steady-state PQ output type (`OP_3`, benchmarked in the simulator with FN-DSA-512 / Falcon-512) activates for creation and spending. |

### Post-Cutoff Transaction Graph (`H > H_cut`)

```text
[Legacy UTXOs (first_pool == None)] ──(Legacy Tx)──> [Uncommitted Legacy UTXOs]
                                                               │ (fees ONLY to Legacy coinbase)

[Legacy UTXOs (first_pool == Some(pid, idx))] ──(Tx_portal: 1-in, 0-fee, 28-level SMT proof at idx in pool_roots[pid])──> [OP_2 WOTS (PQ-Safe)]
                                                                                           │
                                        (PQ Coinbase Subsidy + PQ Fees) ──────────────────>├──(PQ Tx: WOTS / Falcon-512)──> [OP_3 Falcon-512 (PQ-Safe)]
                                                                                           v
                                                                               [OP_3 Falcon-512 (PQ-Safe)]
```

No post-cutoff transaction may mix `PQ-Safe`, `Committed-Legacy`, and `Uncommitted-Legacy` inputs. Nodes never require historical ancestry or taint tracing.

### 1. Tagged Hashing and Tree Constructions

Wherever `TaggedHash(tag, msg)` is explicitly named in this specification, it denotes BIP 340 tagged SHA-256:

```text
TaggedHash(tag, msg) = SHA256(SHA256(tag) || SHA256(tag) || msg)
```

Bitcoin transaction IDs use standard double-SHA-256 (`SHA256d`), and sighash component digests plus `SHA256(bitmask_delta)` use plain SHA-256 as specified in their respective sections.

Dense epoch Merkle trees (`U_epoch`) and the 28-level Signing Pool Sparse Merkle Tree (`R_pool`) use distinct leaf, node, and empty-padding domains to prevent second-preimage and odd-tail duplication attacks:

- **Epoch Dense Binary Merkle Tree (`U_epoch`):**
  - `MerkleLeaf(x) = TaggedHash("QuantumPortal/merkle-leaf", x)`
  - `MerkleNode(L, R) = TaggedHash("QuantumPortal/merkle-node", L || R)`
  - `MerkleEmpty = TaggedHash("QuantumPortal/merkle-empty", "")`
  - Empty trees (`N_e = 0`) have root `MerkleEmpty` and admit no inclusion proofs. Non-empty trees pad odd layers on the right with `MerkleEmpty`. Verifiers MUST enforce exact depth `ceil(log2(N_e))`, `leaf_index < N_e`, and bit-directed step placement from `leaf_index`.
- **Pool 28-Level Canonical Sparse Merkle Tree (`R_pool`, fixed capacity `2^28 = 268,435,456` slots):**
  - `SmtEmpty[0] = TaggedHash("QuantumPortal/smt-empty-v0", "")`
  - `SmtEmpty[lvl + 1] = SmtNode(SmtEmpty[lvl], SmtEmpty[lvl])` for `lvl in 0..28`
  - `SmtNode(L, R) = TaggedHash("QuantumPortal/smt-node-v0", L || R)`
  - `SmtLeaf(idx, outpoint, wots_pk_hash) = TaggedHash("QuantumPortal/smt-leaf-v0", idx (4B LE) || outpoint (36B) || wots_pk_hash (32B))`
  - Path placement at level `lvl in 0..28` is dictated strictly by `(idx >> lvl) & 1` (`0` = left child, `1` = right child).
  - **Compressed Wire Proof (`SmtProof`):**
    `epoch_index (4B LE) || non_empty_mask (4B LE) || siblings_len (1B) || siblings (32B * siblings_len)`
    where `siblings` lists the non-default sibling hashes in **strictly ascending tree-level order** (`lvl = 0` at the leaves up to `lvl = 27` below the root) corresponding to set bits `(non_empty_mask >> lvl) & 1 == 1`.
    Verifiers MUST reject unless `epoch_index < 2^28`, `(non_empty_mask >> 28) == 0`, `siblings_len <= 28`, `popcount(non_empty_mask) == siblings_len`, `leaf != SmtEmpty[0]`, and no explicitly supplied sibling at level `lvl` equals `SmtEmpty[lvl]`.

### 2. Canonical Epoch UTXO Snapshots (`U_epoch`) and Enrollment Eligibility

Because Bitcoin's active UTXO set changes every block, Signing Pools reference deterministic consensus snapshots of unspent enrollment-eligible legacy UTXOs:

- **Epoch `0`** closes at `H_start`, capturing all unspent enrollment-eligible legacy UTXOs created in blocks `[0, H_start]`.
- **Epoch `e` (`e >= 1`)** closes at `H_e = H_start + e * EPOCH_INTERVAL` strictly while `H_e < H_cut` and `H_e + FINAL_SIGNING_BUFFER <= H_cut`, capturing all unspent enrollment-eligible legacy UTXOs created in `(H_{e-1}, H_e]`. No snapshot opens at `H_cut`.
- **Enrollment Eligibility (Separate From Post-Cutoff Spend Classification):** Single-key legacy output templates eligible for v0.1 Epoch snapshots and Signing Pool enrollment are strictly:
  - `P2PK` (33-byte compressed or 65-byte uncompressed pubkey in Bitcoin Core; 33-byte compressed in the simulator),
  - `P2PKH` (`OP_DUP OP_HASH160 <20B> OP_EQUALVERIFY OP_CHECKSIG`),
  - `P2WPKH` (`OP_0 <20B>`), and
  - `P2TR` (`OP_1 <32B>`, key-path spend).
  All other spendable scripts (`P2SH`, wrapped SegWit `P2SH-P2WPKH` / `P2SH-P2WSH`, `P2WSH`, bare multisig, non-standard spendable scripts) are excluded from v0.1 single-key pool enrollment (`first_pool` remains `None`) and remain spendable without confiscation on the **Uncommitted Legacy** rail after `H_cut` (see Section 7).
- **Epoch Capacity:** Each epoch holds at most `2^28 = 268,435,456` entries (matching 28-level SMT capacity); any block transition whose epoch snapshot would exceed `2^28` entries MUST be rejected during block validation prior to mutating chain state (future revisions may deterministically partition over-capacity epochs across consecutive IDs).
- **Canonical Ordering:** Entries in Epoch `e` are sorted ascending by `(creation_height, txid_wire_bytes, vout)` where `txid_wire_bytes` is the raw 32-byte internal `COutPoint::hash` order (not reversed display order) and `vout` is numeric `u32`. This ordering is derivable directly from Bitcoin Core's `CoinsView` without historical per-block transaction indices.
- **Leaf Encoding:** For permanent 0-based index `i in [0, N_e - 1]`:
  ```text
  utxo_leaf_i = MerkleLeaf(outpoint_i (36B) || amount_i (8B LE) || len(spk_i) (4B LE) || spk_i)
  ```
- **Post-Cutoff Pruning (Local Policy):** Once `H > H_cut + REORG_SAFETY_DEPTH`, full nodes may locally discard `U_e` index tables while retaining only `first_pool: Option<(PoolId: u16, epoch_index: u32)>` on live legacy UTXOs plus the ordered `pool_roots: Vec<Hash32>` table (capped at `65,535` productive pools).

### 3. Exact Lossless Golomb-Rice Index Codec (`bitmask_delta`)

Each Signing Pool publishes its surviving committed epoch indices as a canonical Golomb-Rice delta stream inside its anchor witness (100% on-chain data availability, 0% false positives):

- **Header (9 bytes):** `epoch_size (4B LE) || count (4B LE) || p (1B)`
  - `epoch_size` MUST equal `N_e` (exact entry count of Epoch `e`).
  - **General Codec vs. Consensus Anchor Profile:** The standalone codec admits `0 <= count <= epoch_size`, whereas the consensus Pool Anchor profile MUST enforce `1 <= count <= epoch_size` (non-empty anchor).
  - `p` is chosen by the encoder and carried in the header; consensus requires `0 <= p <= 30`, making the bitstream strictly canonical for a given `(epoch_size, indices, p)`. The recommended clamped encoder formula is:
    ```text
    p = 0                                                                 if count == 0 or epoch_size <= count
    p = clamp(floor(log2(max(1.0, ln(2) * epoch_size / count))), 0, 30)   otherwise
    ```
- **Payload (MSB-first bitstream):** For strictly increasing indices `idx_0 < idx_1 < ... < idx_{count-1} < epoch_size`, define `delta_0 = idx_0` and `delta_j = idx_j - idx_{j-1} - 1`. Each `delta` encodes as:
  - Unary quotient `q = delta >> p`: `q` one-bits followed by a single `0` stop bit.
  - Binary remainder `r = delta & ((1 << p) - 1)`: `p` bits, MSB-first.
- **Canonicality & Pre-Allocation DoS Bounds:**
  - Before allocating output buffers or decoding any bits, consensus decoders MUST check `count <= remaining_block_anchor_index_budget` (against the block-wide cap `MAX_BLOCK_DECODED_ANCHOR_INDICES = 2,000,000`) AND `count * (1 + p) <= remaining_payload_bits`.
  - During decoding, `q` MUST NOT exceed `max_remaining_delta >> p`.
  - Trailing padding bits in the final byte MUST all be `0`, and no trailing bytes may remain.

### 4. Address-Tweaked Tagged-SHA-256 WOTS Portal Bridge (`OP_2`, Provisional Witness v2)

> **Provisional Witness-Version Allocation Notice (BIP 360 Coordination):**
> Both this Draft and Draft **BIP 360** (Pay-to-Merkle-Root / P2MR) currently reference witness version 2 with a 32-byte witness program (`OP_2 <32B>`, `0x52 0x20 <32B>`). Because an output `scriptPubKey` contains no external discriminator, both proposals cannot simultaneously occupy `OP_2 <32B>` as disjoint top-level programs on mainnet. In this Draft, `OP_2` (and `OP_3` for Phase 2) are provisional placeholders pending coordination with BIP 360 and `bitcoin-dev` (for example, assigning disjoint witness versions such as `OP_3`/`OP_4`, using a disjoint witness program length, or embedding the Portal WOTS script inside a BIP 360 P2MR script tree).

`OP_2 <32-byte pk_hash>` (`0x52 0x20 <32B>`) defines an **address-tweaked tagged-SHA-256 Winternitz One-Time Signature (WOTS)** output with Winternitz parameter `w = 256`, `n = 32` bytes (`l_1 = 32` message bytes, `l_2 = 2` big-endian checksum bytes over `sum(255 - d_i) <= 8160`, total `l = 34` chains). *(Cryptographic Variant Note: This construction draws its per-key/per-step domain separation from WOTS+ / RFC 8391 but replaces RFC 8391 §3.1.2's keyed PRF + per-step XOR bitmask with a single BIP 340 tagged SHA-256 hash; adopting standard RFC 8391 / SLH-DSA WOTS+ chaining is an open standardization refinement for `bitcoin-dev` review.)*

- **Per-UTXO Addressable Tweak (`pub_seed`):** Each keypair uses a unique 32-byte `pub_seed` carried in the witness and committed inside `wots_pk_hash`:
  ```text
  Step(x, pub_seed, chain_i, step_j) = TaggedHash("QuantumPortal/wots-chain", pub_seed (32B) || chain_i (1B) || step_j (1B) || x (32B))
  wots_pk_hash = TaggedHash("QuantumPortal/wots-pk", pub_seed (32B) || endpoint_0 (32B) || ... || endpoint_33 (32B))
  ```
- **Reserved Carrier Program (Canonical Wire Classification):** The 34-byte wire script `0x52 0x20 || POOL_ANCHOR_MARKER_HASH`, where
  ```text
  POOL_ANCHOR_MARKER_HASH = TaggedHash("QuantumPortal/pool-anchor-marker", "v0")
  ```
  is classified strictly from its canonical wire bytes as the Signing Pool anchor carrier marker and is NEVER classified as `PQ-Safe`. Creating any output with wire script `0x52 0x20 || POOL_ANCHOR_MARKER_HASH` with `value != 0` during `H_start <= H <= H_cut`, or with any value after `H_cut`, is INVALID. Any pre-`H_start` positive-value output to this reserved wire script is unspendable under upgraded consensus.
- **Witness Stack (`1,120 B` payload / `1,125 B` serialized stack excluding SegWit marker & flag):** `[ pub_seed (32B), wots_sig (1,088B) ]` with empty `scriptSig`.
- **PQ Sighash (`pq_sighash`):** Computed in O(n) per transaction via shared precomputed plain-SHA-256 component digests:
  ```text
  pq_sighash(tx, input_idx) = TaggedHash("QuantumPortal/pq-sighash-v1",
      version (4B LE) || lock_time (4B LE) || input_count (4B LE) || input_idx (4B LE) ||
      SHA256(concat(prevout_j (36B))) ||
      SHA256(concat(sequence_j (4B LE))) ||
      SHA256(concat(spent_amount_j (8B LE))) ||
      SHA256(concat(len(spent_spk_j) (4B LE) || spent_spk_j)) ||
      SHA256(concat(out_value_k (8B LE) || len(out_spk_k) (4B LE) || out_spk_k)))
  ```

### 5. Trustless 2-Round Signing Pool Protocol

Participants never broadcast individual transactions during the commit window, and the Signing Pool operator never sees `Tx_portal`, legacy signatures, or hidden legacy public keys:

#### Round 1 (Unsigned 28-Level SMT Freeze)
1. For an enrollment-eligible legacy UTXO `outpoint` at index `i` in Epoch `e`, the wallet derives a public-only WOTS commitment (`wots_pk_hash != POOL_ANCHOR_MARKER_HASH`) and submits unsigned `(i, outpoint, wots_pk_hash)` plus any pool anti-spam ticket (Hashcash PoW or Lightning preimage).
2. The coordinator freezes a **28-level canonical SMT (`R_pool`)** placing `SmtLeaf(i, outpoint, wots_pk_hash)` strictly at fixed slot `i`, and serves each participant's compressed `SmtProof` on demand in O(28) lookups.
3. Before touching any private key, the wallet validates the pool's advertised `(chain_id, H_cut, epoch_id, U_e)` against its own locally trusted consensus state and verifies `SmtVerify(SmtLeaf(i, outpoint, wots_pk_hash), smt_proof_at_i, R_pool) == true`.

#### Round 2 (Local Signing and Client-Side ZK Proof)
1. The wallet locally constructs its canonical **version-2, 1-input, 0-fee `Tx_portal`**:
   - `version = 2`, `lock_time = H_cut`
   - `inputs = [ { prevout: outpoint, sequence: 0xfffffffe } ]`
   - `outputs = [ { value: amount, scriptPubKey: OP_2 <wots_pk_hash> }, { value: 0, scriptPubKey: OP_RETURN <R_pool> } ]`
2. The wallet signs `Tx_portal` using its existing legacy signing device with `SIGHASH_ALL` (legacy / BIP 143) or Taproot `SIGHASH_DEFAULT`/`SIGHASH_ALL` (BIP 341), committing to both outputs.
3. Locally, the user's client produces a 1-signature STARK proof `pi_i` proving the **Individual Client Relation** over `(verifier_version, chain_id, epoch_id, U_e, R_pool, H_cut, i)`:
   - `(outpoint, amount, spk)` sits at exact position `i` (depth `ceil(log2(N_e))`) in `U_e` and `spk` is an enrollment-eligible legacy template,
   - `SmtLeaf(i, outpoint, wots_pk_hash)` sits at exact 28-level SMT slot `i` in `R_pool` with `wots_pk_hash != POOL_ANCHOR_MARKER_HASH`,
   - `Tx_portal` matches the exact canonical template (`version == 2`, 1 input, `sequence == 0xfffffffe`, 0 fee, `lock_time == H_cut`, `OP_2 <wots_pk_hash>`, `OP_RETURN <R_pool>`), and
   - a valid `SIGHASH_ALL`/`DEFAULT` legacy ECDSA or BIP 340 Schnorr witness unlocks `spk` over `Tx_portal`'s Bitcoin consensus sighash.
4. The wallet **atomically and durably persists** `(Tx_portal, smt_proof, wots_public_commitment)` to local storage (and retains its durable WOTS master seed / signing guard) **before** transmitting only `pi_i` to the coordinator.

#### Aggregation and Anchor Broadcast (Coordinator Finalization)
1. Round-1 participants who drop out before Round 2 are omitted from `bitmask_delta`. `R_pool` does not change, honest participants never re-sign, and remaining dropout leaves at other slots `j != i` cannot equivocate slot `i`.
2. The coordinator Golomb-Rice encodes the non-empty sorted surviving indices `{i_0, ..., i_{k-1}}` (`1 <= k <= 2,000,000`) into `bitmask_delta` and aggregates all `k` valid client proofs `pi_{i_m}` into one STARK proof `stark_proof` (modeled at an assumed `150 KB` profile size pending concrete prover benchmarks) proving the **Aggregate Pool Relation** over public inputs:
   ```text
   PublicInputs = (verifier_version, chain_id, epoch_id, U_e, R_pool, SHA256(bitmask_delta), H_cut)
   ```
   Specifically, the production aggregate verifier MUST attest that decoding `bitmask_delta` yields a canonical, strictly increasing, non-empty set of `k` epoch positions `{i_0, ..., i_{k-1}}` (binding exact cardinality `k` and every decoded position `i_m`) and that for every `i_m` in that decoded set there exists a valid witness satisfying the Individual Client Relation against `(verifier_version, chain_id, epoch_id, U_e, R_pool, H_cut, i_m)`.
   *(Open Consensus Dependency: The concrete production FRI/STARK arithmetization, field, hash function, proof wire encoding, and verifier parameters remain open in this Draft and MUST be fully specified—with positive and negative verification vectors—before interoperable deployment. The companion simulator currently implements a domain-separated deterministic simulation stub checking public-input bindings and exact profile length; successful verification in the simulator does NOT cryptographically prove legacy-key authorization.)*
3. The coordinator broadcasts one soft-fork **Pool Anchor** transaction at height `H_start <= H <= H_cut` fitting within a consensus-valid block (`anchor_weight + block_header_and_coinbase_headroom <= 4,000,000` WU):
   - **Consensus Input Rules:** Input `0` MUST spend a `0`-sat `OP_2 <POOL_ANCHOR_MARKER_HASH>` carrier output with empty `scriptSig` and witness `[ epoch_id (4B LE), R_pool (32B), bitmask_delta, stark_proof ]`. Any additional inputs (`1..`) MUST spend legacy spendable outputs (typically 1 operator fee input plus 1 operator change output).

### 6. Multi-Pool Sequences and First-Pool-Wins Binding

Arbitrary numbers of independent Signing Pools may confirm sequentially during `H_start <= H <= H_cut`, referencing any closed Epoch `U_e`:

1. Verify `H_start <= H <= H_cut`, check header `count <= remaining_block_anchor_index_budget` prior to decoding non-empty `bitmask_delta` against `N_e` (enforcing block-wide cap `MAX_BLOCK_DECODED_ANCHOR_INDICES = 2,000,000`), and verify `stark_proof` against `(verifier_version, chain_id, epoch_id, U_e, R_pool, SHA256(bitmask_delta), H_cut)`.
2. For each decoded index `i` mapping to epoch record `(outpoint, rec_creation_height)`:
   - If `outpoint` is spent, or its live `creation_height != rec_creation_height`, silently ignore.
   - If `outpoint` is live with matching `creation_height` and `first_pool == None`, collect `(outpoint, i)` into `newly_bound`.
   - If `outpoint` already has `first_pool == Some((earlier_pid, earlier_idx))` (**First-Pool-Wins**), silently ignore without invalidating the newer anchor and without overwriting the earlier binding.
3. **Zero-Effect `PoolId` Protection:** If `newly_bound` is non-empty, require `pool_roots.len() < 65,535`, assign `new_pool_id = pool_roots.len() as u16`, append `R_pool` to `pool_roots`, and bind `utxo.first_pool = Some((new_pool_id, i))` for every `(outpoint, i)` in `newly_bound` (recording transitions in `CBlockUndo`). If `newly_bound` is empty, the anchor remains valid (zero DoS) and consumes no `PoolId`.

### 7. Post-Cutoff Consensus Rules (`H > H_cut`)

#### Exhaustive Raw `scriptPubKey` Classification

To ensure zero ambiguity across the full Bitcoin script space, every output `scriptPubKey` is classified purely from its raw wire bytes:

1. **Unspendable (`OP_RETURN ...`, leading opcode `0x6a`):** Provably unspendable; excluded from the UTXO set.
2. **Reserved Anchor Carrier (`0x52 0x20 || POOL_ANCHOR_MARKER_HASH`, 34 bytes):** Forbidden in any output or input after `H_cut`.
3. **Native PQ-Safe:**
   - `OP_2 <32B>` (`0x52 0x20 <32B>`) where `<32B> != POOL_ANCHOR_MARKER_HASH` (WOTS Portal Bridge),
   - `OP_3 <32B>` (`0x53 0x20 <32B>`) once `H >= H_pq_active`, plus any future activated PQ witness versions.
4. **Legacy (Default Class for All Other Spendable Scripts):** Every other spendable `scriptPubKey`—including `P2PK`, `P2PKH`, `P2WPKH`, `P2TR`, `P2SH`, wrapped SegWit (`P2SH-P2WPKH`, `P2SH-P2WSH`), `P2WSH`, bare multisig, pre-activation spendable scripts, and non-standard spendable scripts—is classified as **Legacy**. Outputs ineligible for v0.1 single-key pool enrollment simply never acquire a `first_pool` binding (`first_pool == None`) and therefore remain spendable indefinitely on the **Uncommitted Legacy** rail without confiscation.

#### Disjoint Post-Cutoff Transaction Classes

For every non-coinbase transaction `tx` in block `B` at height `H > H_cut`:

1. **No Pool Anchors:** Any transaction spending `0x52 0x20 || POOL_ANCHOR_MARKER_HASH` or carrying `Witness::PoolAnchor` is INVALID.
2. **Disjoint Input Classification:** Scanning all inputs of `tx`, each spent UTXO belongs to exactly one class:
   - `PQ-Safe`: Native PQ-Safe scriptPubKey.
   - `Committed-Legacy`: Legacy scriptPubKey with `utxo.first_pool == Some((pid, bound_idx))`.
   - `Uncommitted-Legacy`: Legacy scriptPubKey with `utxo.first_pool == None`.
   Mixing any two classes in one transaction is INVALID.
3. **Class 1 — `Tx_portal` (`Committed-Legacy` input):**
   - After standard legacy validation, per-input `first_pool != None` lookup rejects any non-portal legacy spend in O(1) per input.
   - MUST have `version == 2`, strictly 1 input, `lock_time == H_cut`, **`sequence == 0xfffffffe`**, and exactly 2 outputs: `[ (in.value, OP_2 <wots_pk_hash>), (0, OP_RETURN <R_pool>) ]` (`fee == 0`, `wots_pk_hash != POOL_ANCHOR_MARKER_HASH`).
   - **First-Pool-Wins Root Check:** `R_pool` MUST equal `pool_roots[pid]`.
   - Legacy ECDSA/Schnorr witness MUST verify under standard Bitcoin consensus.
   - The corresponding entry in the block's `QPRT` portal-proof extension MUST verify `SmtLeaf(bound_idx, outpoint, wots_pk_hash)` at exact slot `bound_idx` against `pool_roots[pid]`.
   - Fees are paid via same-block or subsequent CPFP spending the resulting `OP_2` output in a `PQ` transaction.
4. **Class 2 — `Uncommitted-Legacy` Transaction:**
   - MUST NOT create any `PQ-Safe` output.
   - Standard legacy verification applies; fees accrue strictly to `legacy_fees`.
   - Uncommitted UTXOs (including ineligible `P2SH`/`P2WSH`/wrapped SegWit outputs) remain spendable indefinitely without confiscation.
5. **Class 3 — `PQ` Transaction (`PQ-Safe` inputs):**
   - MUST NOT create any Legacy spendable output (nor `OP_3` before `H_pq_active`).
   - Every `OP_2` input verifies tagged-SHA-256 WOTS (`1,120 B` payload) against `pq_sighash`.
   - Every `OP_3` input verifies the activated Phase-2 PQ signature scheme against `pq_sighash`.
   - Fees accrue strictly to `pq_fees`.
6. **Dual-Partition Coinbase Conservation (Anti-Laundering):**
   ```text
   pq_coinbase_value                         <= block_subsidy(H) + sum(pq_fees)
   pq_coinbase_value + legacy_coinbase_value <= block_subsidy(H) + sum(pq_fees) + sum(legacy_fees)
   ```

#### 7.1 Portal Proof Extension (`QPRT`): Commitment, Framing, Weight, and Data Availability

- **Canonical Serialization & Exact Byte Cap:** The prunable `portal_proofs` extension payload serializes as:
  ```text
  ext_payload = count (4B LE) || entry_0 || ... || entry_{count-1}
  entry_k     = txid (32B) || pool_root (32B) || smt_proof_canonical
  ```
  Entries MUST have pairwise distinct `txid`s, MUST stand in exact 1:1 correspondence with the `Tx_portal` transactions in block `B` (ordered canonically by their transaction index in `B`), MUST each satisfy canonical `SmtProof` shape rules prior to hashing, and MUST satisfy:
  ```text
  total_serialized_bytes = 4 + sum(len(entry_k)) <= MAX_PORTAL_PROOFS_EXTENSION_BYTES (1,000,000 bytes)
  ```
- **Coinbase Commitment Rule (Active Starting at `H >= H_start`):** Identify all coinbase outputs whose `scriptPubKey` is an `OP_RETURN` push whose pushed data begins with the 4-byte ASCII magic `QPRT` (`0x51 0x50 0x52 0x54`).
  - Let `ext_commit = TaggedHash("QuantumPortal/portal-proofs-ext-v1", ext_payload)` and `expected_qprt_spk = 0x6a 0x24 0x51 0x50 0x52 0x54 || ext_commit` (38 bytes total).
  - When `portal_proofs` is **non-empty** (only possible for `H > H_cut` with `>= 1` `Tx_portal`), the coinbase MUST contain **exact one** `QPRT`-prefixed output, which MUST have `value == 0` and `scriptPubKey == expected_qprt_spk`.
  - When `portal_proofs` is **empty** (always required for `H_start <= H <= H_cut`, and permitted for `H > H_cut` blocks without portal transactions), the coinbase MUST contain either **zero** `QPRT`-prefixed outputs OR **exact one** `0`-sat output with `scriptPubKey == expected_qprt_spk` (committing to the 4-byte zero count `00000000`).
  - **BIP 141 Coexistence:** The `QPRT` output is an independent coinbase `OP_RETURN` output alongside BIP 141's witness commitment (`0xaa21a9ed`) and does not replace or modify BIP 141's 32-byte witness reserved value in the coinbase witness stack.
- **Transport, Availability, Retention, and Weight (Open Draft P2P Item):**
  - *Data Availability Rule:* An upgraded node MUST NOT connect a block carrying a non-empty `QPRT` commitment unless it has obtained the complete `ext_payload` matching `ext_commit` and verified every contained `SmtProof` (identical in principle to BIP 141 witness availability). Missing or mismatched extension bytes prevent block connection.
  - *Miner Collection & Node Pruning:* Wallets relay `SmtProof` alongside `Tx_portal` (via upgraded P2P transaction/package relay) so miners assemble `ext_payload` when building a candidate block. Nodes MUST retain `ext_payload` for unpruned blocks to serve peers during IBD and reorganizations, and may prune historical `ext_payload` bytes past local pruning depth just as pruned nodes discard historical witness data.
  - *Open Draft Specification Item:* The reference simulator passes `portal_proofs` directly on `Block` and bounds it under the separate `1,000,000`-byte cap outside ordinary `4,000,000`-WU block weight. Exact P2P wire message types (e.g., an upgraded `MSG_PORTAL_BLOCK` / compact-block sidecar service bit), whether `ext_payload` counts toward BIP 141 block weight at witness discount or a dedicated extension budget, and a full Bitcoin-wire block fixture preserving BIP 141 witness commitments remain open for `bitcoin-dev` review prior to promotion from `Draft`.

### 8. Phase-2 Candidate Steady-State Output (`OP_3`: FN-DSA-512 / Falcon-512)

To benchmark end-to-end weight and latency, Phase 2 (`H >= H_pq_active`) can instantiate `OP_3 <32-byte pk_hash>` (`0x53 0x20 <32B>`, provisional witness version) with FN-DSA-512 (draft FIPS 206):
- **Witness Program (34 B):** `OP_3 <TaggedHash("QuantumPortal/falcon512-pk", vk_897B)>`
- **Witness Stack (`1,563 B` payload / `1,570 B` serialized stack excluding marker & flag):** `[ vk (897B), sig (666B) ]` with empty `scriptSig`.
- **Verification:** Pure-integer verification over raw 32-byte `pq_sighash` (`HASH_ID_RAW` / raw-message mode) with domain context `"QuantumPortal/op3-fn-dsa-512"`.
- *Modularity Note:* Because `Tx_portal` targets `OP_2` (SHA-256 WOTS) exclusively, `OP_3` may be specified in a separate companion BIP (or replaced by ML-DSA, SLH-DSA, or STARK-aggregated outputs) with zero changes to Phase 1, Signing Pools, or `Tx_portal`.

## Rationale

### Witness Version Coordination With BIP 360

Draft BIP 360 proposes Pay-to-Merkle-Root (P2MR) on SegWit v2 (`OP_2 <32B>`). Because Quantum Portal's Phase 1 requires only a 32-byte commitment to a SHA-256 WOTS key (plus one reserved marker program) and does not depend specifically on witness version number `2`, this Draft flags the collision upfront so witness version assignment (or P2MR script-tree integration) can be coordinated cleanly across both proposals during `bitcoin-dev` discussion.

### Why First-Pool-Wins + 28-Level SMT Over 1-Bit Union or Plain Binary Merkle Trees

| Property | First-Pool-Wins + 28-Level SMT (Normative) | 1-Bit Union / Plain Merkle Tree |
|---|---|---|
| Full-node UTXO RAM (packed logical width: `u16` pool_id + `u32` epoch_index = 6 B/UTXO) | ~286.1 MiB packed (50M committed) / ~1,030.0 MiB (~1.01 GiB) packed (180M total); in-memory structs add allocator/option overhead | ~21.5 MiB packed |
| Overlapping pools (`P_0`, `P_1`) | Zero DoS; only `P_0`'s `Tx_portal` valid | Zero DoS; either pool's `Tx_portal` valid |
| Malicious pool duplicate-leaf equivocation | **Computationally infeasible under SHA-256 collision resistance:** fixed SMT slot `epoch_index` allows at most one `wots_pk_hash` under `R_pool` (Lean proves distinct valid openings directly yield a collision in `smtNode` or `smtLeaf`) | Vulnerable: crooked pool can hide a second `(outpoint, attacker_wots)` dropout leaf under the same `R_pool` |
| Late-window stealth CRQC pool override | **Blocked:** a late competing pool cannot overwrite an earlier pool binding on a surviving UTXO | Vulnerable: stealth CRQC can register a competing binding |

### Key Protocol Invariants Surfaced During Simulation and Formal Verification

1. **Strict 1-Input `Tx_portal`:** Allowing multi-input `Tx_portal` commitments would cause partial-spend bricking if a user spent one of several batched UTXOs before `H_cut` (invalidating the batched portal while leaving sibling UTXOs locked after `H_cut`). Strictly 1 input per `Tx_portal` eliminates this failure mode.
2. **Strict `sequence == 0xfffffffe`:** Requiring `sequence == 0xfffffffe` (rather than merely `< 0xffffffff`) simultaneously enables Bitcoin's `IsFinalTx` check (`lock_time = H_cut`), sets BIP 68 bit 31 (disabling relative locktime), and eliminates CRQC parent-`txid` malleability across alternative non-final sequences—ensuring SegWit `Tx_portal` parents have a unique non-malleable `txid` even under a CRQC.
3. **`pub_seed` WOTS Tweak Decoupling:** Binding WOTS chain tweaks to a 32-byte witness `pub_seed` committed inside `wots_pk_hash` (rather than the legacy or portal outpoint) enables stateless `OP_2` verification and allows Round 1 key generation before `R_pool` is known.
4. **Modeled Blockspace and Sizing (`cargo run -p qntmportal-sim --release`):**
   - `Tx_portal` (`P2WPKH -> OP_2 + OP_RETURN`, simulator compact 64-byte ECDSA witness): `163 vB` (+ `713 B` prunable SMT extension entry assuming 20 non-empty siblings typical of a 1M-leaf pool).
   - `OP_2 -> OP_3` WOTS CPFP bridge: `376 vB` (`1,120 B` witness payload); combined one-time first spend = `539 vB`.
   - Native `OP_3 -> OP_3` FN-DSA-512 (1-in, 2-out): `530 vB` (~1,886 tx/block at BIP 141 4x witness discount; ~15 us pure-integer verification measured on Apple Silicon `--release`).
   - Modeled 180M-UTXO Golomb-Rice Pool Anchors (assuming 160 base bytes + 120 witness-overhead bytes + 150 KB assumed STARK profile): `100k` UTXOs = `75,985 vB` (below Bitcoin Core's 100k vB `MAX_STANDARD_TX_WEIGHT` threshold, though upgraded relay or direct miner submission is still required for the 0-sat `OP_2` carrier); `1M` UTXOs = `328,417 vB` (~1/3 block); `50M` UTXOs (50 x 1M pools) = `16.4` full blocks (`0.0312%` of one year's blockspace).

## Backward Compatibility

Quantum Portal is designed as a strict soft fork (`SoftForkValid(B) => LegacyValid(B)`):

- **Passive Un-Upgraded Full Nodes:** Every block valid under Quantum Portal satisfies all legacy Bitcoin consensus rules (`OP_2` and `OP_3` are valid SegWit v2/v3 anyone-can-spend witness programs to pre-upgrade nodes, `QPRT` uses standard `OP_RETURN`, and `Tx_portal` carries valid legacy ECDSA/Schnorr witnesses with `nLockTime = H_cut`). Passive un-upgraded nodes remain on the same chain tip without forking.
- **Un-Upgraded Miners After `H_cut`:** An un-upgraded miner mining a legacy-only block spending exclusively uncommitted UTXOs produces a valid block (whose coinbase subsidy lands in the Uncommitted Legacy partition). However, because a post-cutoff legacy transaction spending a *committed* `P2WPKH` UTXO appears standard to an un-upgraded miner's mempool, an attacker can poison and orphan an un-upgraded miner's block after `H_cut`. Miners therefore must upgrade prior to `H_cut` (coordinated via standard soft-fork activation signaling and incentivized by PQ-Safe block subsidies).
- **Carrier Relay Policy:** Bitcoin Core's default dust relay policy rejects spendable 0-satoshi outputs (unlike unspendable `OP_RETURN` outputs, which have a 0-sat dust threshold), and standardness policy rejects spends of unknown witness versions. Funding and spending the 0-sat `OP_2` Signing Pool carrier output therefore requires upgraded relay policy or direct miner submission.
- **Pruned Nodes and Deep Reorgs:** Nodes that locally prune `U_e` tables or historical `QPRT` extensions after `H > H_cut + REORG_SAFETY_DEPTH` require chain replay or an authenticated state snapshot to reorganize across their pruning boundary.

## Security Considerations

| Attack Vector | Mitigation in Quantum Portal |
|---|---|
| **Fee Laundering** (CRQC thief pays 99.9% of stolen uncommitted coin as fee to colluding miner for PQ-Safe coinbase) | Dual-Partition Coinbase enforces `pq_coinbase <= subsidy + pq_fees` (formally proved in Lean 4: `no_legacy_fee_laundering`, `zero_quantum_dilution_chain`). |
| **Offline Post-Cutoff Legacy Theft** | Per-input `first_pool != None` lookup rejects all non-portal spends after `H_cut` even if all legacy ECDSA/Schnorr signatures are broken (`offline_quantum_legacy_theft_impossible`). |
| **Malicious-Pool Duplicate-Leaf Equivocation** | 28-level canonical SMT keyed by `bound.epoch_index` allows at most one `wots_pk_hash` per slot under `pool_roots[pid]`; distinct valid openings extract an explicit hash collision in `smtNode` or `smtLeaf` (`smt_equivocation_extracts_collision`, `new_smt_scheme_blocks_malicious_pool_later_spend`, proved generically over abstract `Hash32` and instantiated with tagged SHA-256). |
| **CRQC Portal Sequence Malleability** | Consensus and circuit strictly require `version == 2` and `sequence == 0xfffffffe`, fixing the non-witness `txid` of SegWit portal parents and disabling BIP 68 relative locktime. |
| **Non-SegWit (`P2PK`/`P2PKH`) `scriptSig` Malleability & WOTS One-Time Safety** | Because `scriptSig` enters `txid` for non-SegWit inputs, wallets holding `P2PK`/`P2PKH` portals SHOULD wait for `Tx_portal` confirmation (accounting for reorg depth) before signing the one-time WOTS CPFP child, and MUST atomically and durably persist the authorized WOTS digest keyed by `wots_pk_hash` (surviving restarts and re-derivations) before releasing any signature on any WOTS spend (including SegWit parents). |
| **Pre-Cutoff Early Portal Leak / Root Swap** | Client-side STARK never transmits `Tx_portal`; native `nLockTime = H_cut` makes early broadcast invalid even on un-upgraded nodes; wallets verify `SmtProof` against trusted `(chain_id, H_cut, U_e)` before signing and atomically persist `UserPortalBundle` before Round-2 submit. |
| **Late-Window Stealth CRQC Competing Pool** | First-Pool-Wins keeps the earliest binding immutable on surviving UTXOs. *(Note: because ordinary legacy spending remains liquid through `H_cut`, a pre-cutoff CRQC with a compromised key could still spend a coin normally prior to `H_cut`.)* |
| **Global `PoolId` Exhaustion (`u16` Cap = 65,535 Productive Pools)** | Zero-effect anchors (`newly_bound == 0`) remain valid (zero DoS) without allocating a `PoolId`. **Residual Limit:** Once `65,535` *productive* pools have allocated IDs, no further productive pool anchors can be accepted (even for unbound UTXOs). Wallets detect exhaustion via `pool_roots.len() == 65,535` and fall back to direct on-chain migration to `OP_2`/`OP_3` prior to `H_cut`. Widening `PoolId` to `u32` (8 packed bytes/UTXO) is an open option if unbounded pool count is preferred. |
| **Troll Grief-Freezing** | Production STARK verifier requires a valid legacy signature unlocking the consensus `U_e` output before any UTXO can be enrolled (`zero_confiscation_block_chain_from_stark_soundness`; conditional on a sound production FRI/STARK backend and an initially unbound, unspent, unauthorized outpoint). |

## Test Vectors

All test vectors below are generated deterministically by `cargo run -p qntmportal-sim -- --vectors` and asserted by `cargo test --workspace` (`sim/tests/protocol_tests.rs`).

**Byte-Order & Key-Derivation Conventions for These Vectors:**
- All 32-byte `txid` values printed below are in **raw internal SHA-256d byte order** (`COutPoint::hash` wire order), NOT the byte-reversed hex display order used by block explorers.
- Wallets may choose any cryptographically sound one-time WOTS secret generation scheme; for reproducibility in Vectors 4 and 5, the reference generator derives per-UTXO secrets deterministically via:
  ```text
  pub_seed = TaggedHash("QuantumPortal/wots-pub-seed", master_seed (32B) || legacy_outpoint (36B))
  sk_i     = TaggedHash("QuantumPortal/wots-sk", master_seed (32B) || pub_seed (32B) || chain_i (1B))
  ```

### Vector 1: Domain-Separated Tagged Constants

- `POOL_ANCHOR_MARKER_HASH = TaggedHash("QuantumPortal/pool-anchor-marker", "v0")`:
  `ac58f6fa6e5073663da6cd72074006e04c6edcde84a3962d0446d50164ba92f1`
- `SmtEmpty[0] = TaggedHash("QuantumPortal/smt-empty-v0", "")`:
  `f52f53cd3ca237ae651bf532011098e659890d44af18d0059a116bb6f28ff487`

### Vector 2: Canonical Epoch Snapshot Ordering and Root (`N_e = 3`)

Given three unspent enrollment-eligible legacy UTXOs supplied out of order:
- `({ txid: 0x22*32, vout: 0 }, value: 300000, P2WPKH(0xaa*20), creation_height: 101)`
- `({ txid: 0x11*32, vout: 1 }, value: 200000, P2PKH(0xbb*20), creation_height: 100)`
- `({ txid: 0x11*32, vout: 0 }, value: 100000, P2TR(0xcc*32), creation_height: 100)`

Canonical `(creation_height, txid_wire_bytes, vout)` order assigns:
- `index 0`: `h=100, txid=11..11, vout=0, value=100000`
- `index 1`: `h=100, txid=11..11, vout=1, value=200000`
- `index 2`: `h=101, txid=22..22, vout=0, value=300000`
- `U_epoch_0`: `9d5394fb6be5c6c5b43f7df51df55332026b5871264d5bf7337c6b133b72b55f`

### Vector 3: Canonical Golomb-Rice Bitmask Delta

- `indices = [0, 2]`, `N_e = 4` (`p = 0`): `04000000020000000040`
- `indices = [3, 17, 42]`, `N_e = 100` (`p = 4`): `6400000003000000041b68`

### Vector 4: 28-Level Canonical SMT and Compressed Proof

Using `master_seed_alice = TaggedHash("QuantumPortal/test-vector-seed", "alice-v0")` on `index 0` (`op_c`) and `master_seed_bob = TaggedHash("QuantumPortal/test-vector-seed", "bob-v0")` on `index 2` (`op_a`):
- `alice_wots_pub_seed`: `e3f29c23963365fc6e850e07409a49273808c5db01af99588866959878f9300e`
- `alice_wots_pk_hash`: `f93a0b52884bf193fdc6db68d5f7552b35825a9152a4c26789a586e24a185752`
- `SmtLeaf(0, op_c, alice_wots_pk_hash)`: `abf87515379b1b20a78a5c2a74e5fe5c303779b017858c222af78520d57cfb20`
- `R_pool`: `880645d23dbb2fd2f0156d233aea1e86259f56040fd45f05b9e26f4b966904fe`
- `proof0` (`epoch_index = 0`, `non_empty_mask = 0x00000002`, `siblings_len = 1` at level `1`):
  `0000000002000000015042affe69324e22351de57fbb9d47dbea97ef71bb3154f98d4c670bbe7a527b`

### Vector 5: Canonical `Tx_portal`, Signed `OP_2` Bridge Spend, and Complete `QPRT` Extension

For unsigned base `Tx_portal` spending `op_c` (`value = 100000`, `version = 2`, `sequence = 0xfffffffe`, `lock_time = 980000`), and `OP_2 -> OP_3` child `bridge_tx` (`version = 2`, 1 input `{ prevout: (txid(Tx_portal), vout: 0), script_sig: empty, sequence: 0xfffffffe }`, 1 output `{ value: 99000, scriptPubKey: OP_3 <0xdd*32> }`, `lock_time = 0`):
- `Tx_portal` unsigned base serialization:
  `020000000111111111111111111111111111111111111111111111111111111111111111110000000000feffffff02a086010000000000225220f93a0b52884bf193fdc6db68d5f7552b35825a9152a4c26789a586e24a1857520000000000000000226a20880645d23dbb2fd2f0156d233aea1e86259f56040fd45f05b9e26f4b966904fe20f40e00`
- `txid(Tx_portal)` (raw internal SHA-256d order): `779633b30ca816584be302edccf62234760ce424e1bf755f128c1b82d738e3aa`
- `pq_sighash(bridge_tx, 0)`: `1931081d747cdaa068b3cf5d91bc1ab5607fdaeb7b764e8e0914ec5dae5703e9`
- Signed `OP_2` WOTS witness (`1,088` bytes, positive verify `== true`; flipping bit `0` of byte `0` verifies `== false`):
  - First 32 bytes (`chain 0`): `4101565beff4c5b568b4fe2e73dbb5c06023b47acecbdcf7857591f0ab949baa`
  - `SHA256(wots_sig)`: `6009317551bd7cc5e1e8143aef81f86b9d95f427654f04495b49700e93a13815`
- Complete 1-entry `QPRT` extension payload (`109` bytes = `4B count || 32B txid || 32B pool_root || 41B proof0`):
  `01000000779633b30ca816584be302edccf62234760ce424e1bf755f128c1b82d738e3aa880645d23dbb2fd2f0156d233aea1e86259f56040fd45f05b9e26f4b966904fe0000000002000000015042affe69324e22351de57fbb9d47dbea97ef71bb3154f98d4c670bbe7a527b`
- `QPRT` extension commitment (`TaggedHash("QuantumPortal/portal-proofs-ext-v1", ext_payload)`):
  `4610e9a94a4a1b63a978cfdbe47cdc7efbdc1de9fa247dbc29041e9084255d34`
- Coinbase `QPRT` `scriptPubKey` (`38` bytes):
  `6a24515052544610e9a94a4a1b63a978cfdbe47cdc7efbdc1de9fa247dbc29041e9084255d34`

## Reference Implementation

The companion prototype simulator, reference 2-round Signing Pool server/client, and Lean 4 formal verification suite live at:

- Repository: [https://github.com/vessenes/qntmportalbtc](https://github.com/vessenes/qntmportalbtc)
- Rust consensus simulator & benchmark harness (`sim/`, crate `qntmportal-sim`): real `k256` ECDSA/Schnorr (including wrapped `P2SH-P2WPKH` `LegacyOther`), real tagged-SHA-256 WOTS (`w=256`) with atomic file-backed durable one-time guard (`sign_once_durable`), real `fn-dsa` Falcon-512, bounded exact Golomb-Rice codec, 28-level canonical SMT, dual validators (`validate_block_legacy` / `validate_block_softfork`), and exact reorg undo. *(Note: the STARK backend in `sim/` is an explicitly documented simulation stub; legacy sighashes use a simulator digest rather than full Bitcoin Core Script/BIP 143/341 execution.)*
- Reference 2-round Signing Pool (`pool/`, crate `qntmportal-pool`): multi-threaded bounded JSON-over-HTTP/1.1 coordinator parameterized by `chain_id`, Hashcash PoW and Lightning preimage admission control, trustless wallet client with `persist_portal_bundle_atomic` and `complete_round2_with_persist`, and independently verifiable JSON archive export.
- Lean 4.36.0 formal verification suite (`formal/`, library `QuantumPortal`, zero `sorry`s, zero custom axioms): five theorem families proving Zero Quantum Dilution (`no_legacy_fee_laundering`, `zero_quantum_dilution_chain`), STARK-sound Zero Confiscation (`zero_confiscation_block_chain_from_stark_soundness`), generic 28-level SMT collision extraction & Old-vs-New malicious-pool attack separation (`smt_equivocation_extracts_collision`, `old_scheme_allows_malicious_pool_later_spend`, `new_smt_scheme_blocks_malicious_pool_later_spend`, `end_to_end_enrolled_chain_requires_owner_wots_for_later_spend`), Soft-Fork Inclusion (`softfork_implies_legacy`, `traditional_miner_conditional_validity`), productive/redundant anchor pool-ID skipping (`productive_redundant_productive_anchor_trace`), and `NoDupKeys`-preserving Reorg Rollback (`reorg_undo_exact_inversion`, `reorg_undo_preserves_noDupKeys`, `reorg_undo_preserves_clean_supply`). *(Model abstractions: `Hash32 := Nat`, unbounded `Nat` satoshis, abstract `computeEpochRoot`, and omitted UTXO creation-height check.)*

## Changelog

* __0.1.0__ (2026-12-06): Initial draft specification prepared for community discussion.

## Copyright

This BIP is licensed under the [BSD-2-Clause License](https://opensource.org/licenses/BSD-2-Clause).

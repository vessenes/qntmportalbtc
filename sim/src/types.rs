use sha2::{Digest, Sha256};

pub type Hash32 = [u8; 32];
pub type Hash20 = [u8; 20];

/// Bitcoin consensus monetary ceiling: 21,000,000 BTC in satoshis.
pub const MAX_MONEY: u64 = 21_000_000 * 100_000_000;

/// BIP-141 consensus maximum block weight (4,000,000 weight units = 1,000,000 vBytes).
pub const MAX_BLOCK_WEIGHT: usize = 4_000_000;

/// Base weight of the 80-byte Bitcoin block header (`80 * 4 = 320` WU).
pub const BLOCK_HEADER_WEIGHT: usize = 80 * 4;

/// Consensus maximum serialized byte length of the soft-fork `portal_proofs` extension per block.
/// At most ~969 bytes/entry (28 siblings), 1,000,000 bytes supports >1,000 portal txs/block while
/// strictly bounding per-block proof verification, allocation, and relay bandwidth.
pub const MAX_PORTAL_PROOFS_EXTENSION_BYTES: usize = 1_000_000;

/// Canonical `nSequence` required on every `Tx_portal` input (`0xfffffffe`).
/// Enforces `nLockTime = h_cut` (non-final), sets BIP-68 bit 31 (disables relative locktime),
/// AND eliminates CRQC parent-txid malleability across alternative non-final sequences!
pub const PORTAL_CANONICAL_SEQUENCE: u32 = 0xffff_fffe;

/// Bitcoin consensus threshold separating height-based `nLockTime` (`< 500_000_000`)
/// from UNIX-timestamp `nLockTime` (`>= 500_000_000`). `h_cut` MUST be strictly below this value.
pub const LOCKTIME_THRESHOLD: u32 = 500_000_000;

/// Canonical Bitcoin outpoint (36 bytes serialized).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct OutPoint {
    pub txid: Hash32,
    pub vout: u32,
}

impl OutPoint {
    pub fn to_bytes(&self) -> [u8; 36] {
        let mut out = [0u8; 36];
        out[..32].copy_from_slice(&self.txid);
        out[32..].copy_from_slice(&self.vout.to_le_bytes());
        out
    }
}

/// Output script types modeled in Quantum Portal.
///
/// Enrollment eligibility (`is_enrollment_eligible`) covers the 4 single-key legacy templates
/// (`P2PK`, `P2PKH`, `P2WPKH`, `P2TR`). Post-cutoff spend classification (`is_legacy_spendable`)
/// additionally includes arbitrary non-PQ legacy scripts (`LegacyOther`, e.g. `P2SH`, `P2WSH`,
/// wrapped SegWit, bare multisig) so zero-confiscation Legacy Partitioning covers the entire
/// spendable Bitcoin script space.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ScriptPubKey {
    /// Early Pay-to-Public-Key (33-byte compressed pubkey; exposed on-chain, e.g. Satoshi-era coins).
    P2PK([u8; 33]),
    /// Legacy Pay-to-Public-Key-Hash (HASH160 of compressed pubkey).
    P2PKH(Hash20),
    /// SegWit v0 Pay-to-Witness-Public-Key-Hash (OP_0 <20B>).
    P2WPKH(Hash20),
    /// SegWit v1 Taproot key-path output (OP_1 <32B x-only pubkey>; exposed on-chain).
    P2TR([u8; 32]),
    /// Non-single-key legacy scriptPubKey (e.g. P2SH, P2SH-P2WPKH, P2WSH, bare multisig).
    /// Ineligible for v0.1 Signing Pool enrollment, but remains fully spendable on the
    /// Legacy Partition after `H_cut` without confiscation and cannot mix with Clean-PQ inputs.
    LegacyOther(Vec<u8>),
    /// Dedicated SegWit v2 Signing Pool Anchor carrier marker (`OP_2 <POOL_ANCHOR_MARKER_HASH>`).
    /// Explicitly separated from `Op2WotsPortal` so it is NEVER classified as Clean-PQ value!
    PoolAnchorMarker,
    /// SegWit v2 Portal Bridge output (`OP_2 <32B WOTS public key hash>`; pure SHA-256, PQ-scheme-agnostic).
    Op2WotsPortal(Hash32),
    /// SegWit v3 Clean-PQ output instantiated with FN-DSA-512 / Falcon-512 (`OP_3 <32B verifying-key hash>`).
    Op3PqFalcon(Hash32),
    /// Unspendable data carrier (`OP_RETURN <bytes>`).
    OpReturn(Vec<u8>),
}

impl ScriptPubKey {
    /// Canonicalize wire-identical reserved script programs on state ingestion.
    /// On the Bitcoin wire, `OP_2 <POOL_ANCHOR_MARKER_HASH>` has one unique 34-byte encoding;
    /// canonicalizing ensures genesis, pre-activation, and active coins never diverge by enum variant.
    pub fn canonicalize_wire(self) -> Self {
        match self {
            ScriptPubKey::Op2WotsPortal(h) if h == crate::crypto::pool_anchor_marker_hash() => {
                ScriptPubKey::PoolAnchorMarker
            }
            other => other,
        }
    }

    /// Returns true strictly for spendable Clean-PQ outputs (excludes `PoolAnchorMarker` and
    /// any wire-aliased `Op2WotsPortal(POOL_ANCHOR_MARKER_HASH)`).
    pub fn is_clean_pq(&self) -> bool {
        match self {
            ScriptPubKey::Op2WotsPortal(h) => *h != crate::crypto::pool_anchor_marker_hash(),
            ScriptPubKey::Op3PqFalcon(_) => true,
            _ => false,
        }
    }

    pub fn is_pool_anchor_marker(&self) -> bool {
        match self {
            ScriptPubKey::PoolAnchorMarker => true,
            ScriptPubKey::Op2WotsPortal(h) => *h == crate::crypto::pool_anchor_marker_hash(),
            _ => false,
        }
    }

    pub fn is_native_segwit_v2_or_v3(&self) -> bool {
        matches!(
            self,
            ScriptPubKey::PoolAnchorMarker
                | ScriptPubKey::Op2WotsPortal(_)
                | ScriptPubKey::Op3PqFalcon(_)
        )
    }

    /// Returns true strictly for single-key legacy script templates eligible for v0.1
    /// Epoch snapshots and Signing Pool enrollment (`P2PK`, `P2PKH`, `P2WPKH`, `P2TR`).
    pub fn is_enrollment_eligible(&self) -> bool {
        matches!(
            self,
            ScriptPubKey::P2PK(_)
                | ScriptPubKey::P2PKH(_)
                | ScriptPubKey::P2WPKH(_)
                | ScriptPubKey::P2TR(_)
        )
    }

    /// Returns true for ALL spendable non-PQ legacy scripts (including `LegacyOther` such as
    /// `P2SH`, `P2WSH`, wrapped SegWit, and bare multisig). Used for post-cutoff Legacy
    /// Partitioning so non-enrolled scripts remain spendable without confiscation.
    pub fn is_legacy_spendable(&self) -> bool {
        self.is_enrollment_eligible() || matches!(self, ScriptPubKey::LegacyOther(_))
    }

    pub fn is_unspendable(&self) -> bool {
        matches!(self, ScriptPubKey::OpReturn(_))
    }

    /// Returns true if the elliptic-curve public key is directly exposed in the scriptPubKey.
    pub fn is_pubkey_exposed(&self) -> bool {
        matches!(self, ScriptPubKey::P2PK(_) | ScriptPubKey::P2TR(_))
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        match self {
            ScriptPubKey::P2PK(pk) => {
                out.push(0x21); // PUSH 33
                out.extend_from_slice(pk);
                out.push(0xac); // OP_CHECKSIG
            }
            ScriptPubKey::P2PKH(h) => {
                out.extend_from_slice(&[0x76, 0xa9, 0x14]);
                out.extend_from_slice(h);
                out.extend_from_slice(&[0x88, 0xac]);
            }
            ScriptPubKey::P2WPKH(h) => {
                out.extend_from_slice(&[0x00, 0x14]);
                out.extend_from_slice(h);
            }
            ScriptPubKey::P2TR(xonly) => {
                out.extend_from_slice(&[0x51, 0x20]);
                out.extend_from_slice(xonly);
            }
            ScriptPubKey::LegacyOther(raw) => {
                out.extend_from_slice(raw);
            }
            ScriptPubKey::PoolAnchorMarker => {
                out.extend_from_slice(&[0x52, 0x20]);
                out.extend_from_slice(&crate::crypto::pool_anchor_marker_hash());
            }
            ScriptPubKey::Op2WotsPortal(h) => {
                out.extend_from_slice(&[0x52, 0x20]);
                out.extend_from_slice(h);
            }
            ScriptPubKey::Op3PqFalcon(h) => {
                out.extend_from_slice(&[0x53, 0x20]);
                out.extend_from_slice(h);
            }
            ScriptPubKey::OpReturn(data) => {
                out.push(0x6a); // OP_RETURN
                push_script_data(&mut out, data);
            }
        }
        out
    }

    pub fn serialized_len(&self) -> usize {
        self.to_bytes().len()
    }
}

/// Canonical Bitcoin Script pushdata encoding (handles direct push, OP_PUSHDATA1/2/4).
fn push_script_data(out: &mut Vec<u8>, data: &[u8]) {
    let len = data.len();
    if len <= 75 {
        out.push(len as u8);
    } else if len <= 0xff {
        out.push(0x4c); // OP_PUSHDATA1
        out.push(len as u8);
    } else if len <= 0xffff {
        out.push(0x4d); // OP_PUSHDATA2
        out.extend_from_slice(&(len as u16).to_le_bytes());
    } else {
        out.push(0x4e); // OP_PUSHDATA4
        out.extend_from_slice(&(len as u32).to_le_bytes());
    }
    out.extend_from_slice(data);
}

/// Witness payload for an input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Witness {
    /// Empty witness (used by non-SegWit inputs like P2PK / P2PKH and coinbase).
    Empty,
    /// SegWit v0 P2WPKH witness: 64-byte compact ECDSA sig + 33-byte compressed pubkey.
    P2WPKH { sig: Vec<u8>, pubkey: [u8; 33] },
    /// SegWit v1 Taproot key-path witness: 64-byte BIP-340 Schnorr signature.
    P2TR { sig: [u8; 64] },
    /// SegWit v2 Portal Bridge witness: 32-byte per-UTXO public seed + 1,088-byte WOTS+ (w=256) sig (1,120 B total).
    Op2Wots {
        pub_seed: [u8; 32],
        wots_sig: Vec<u8>,
    },
    /// SegWit v3 Falcon-512 witness: 897-byte verifying key + 666-byte FN-DSA-512 signature.
    Op3Falcon { pubkey: Vec<u8>, sig: Vec<u8> },
    /// Signing Pool on-chain anchor payload carried in a SegWit witness.
    /// Legacy nodes see an anyone-can-spend witness stack; upgraded nodes verify the STARK
    /// against `(U_epoch, epoch_id, R_pool, SHA256(bitmask_delta), h_cut)` and bind live UTXOs.
    PoolAnchor {
        epoch_id: u32,
        pool_root: Hash32,
        bitmask_delta: Vec<u8>,
        stark_proof: Vec<u8>,
    },
}

impl Witness {
    pub fn is_empty(&self) -> bool {
        matches!(self, Witness::Empty)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        match self {
            Witness::Empty => {
                out.push(0x00);
            }
            Witness::P2WPKH { sig, pubkey } => {
                out.push(0x02);
                push_varbytes(&mut out, sig);
                push_varbytes(&mut out, pubkey);
            }
            Witness::P2TR { sig } => {
                out.push(0x01);
                push_varbytes(&mut out, sig);
            }
            Witness::Op2Wots { pub_seed, wots_sig } => {
                out.push(0x02);
                push_varbytes(&mut out, pub_seed);
                push_varbytes(&mut out, wots_sig);
            }
            Witness::Op3Falcon { pubkey, sig } => {
                out.push(0x02);
                push_varbytes(&mut out, pubkey);
                push_varbytes(&mut out, sig);
            }
            Witness::PoolAnchor {
                epoch_id,
                pool_root,
                bitmask_delta,
                stark_proof,
            } => {
                out.push(0x04);
                push_varbytes(&mut out, &epoch_id.to_le_bytes());
                push_varbytes(&mut out, pool_root);
                push_varbytes(&mut out, bitmask_delta);
                push_varbytes(&mut out, stark_proof);
            }
        }
        out
    }

    pub fn serialized_len(&self) -> usize {
        self.to_bytes().len()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TxInput {
    pub prevout: OutPoint,
    /// Used by non-SegWit inputs (P2PK: sig; P2PKH: sig || pubkey) and coinbase height/extra.
    pub script_sig: Vec<u8>,
    pub sequence: u32,
    pub witness: Witness,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TxOutput {
    pub value: u64,
    pub script_pubkey: ScriptPubKey,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Transaction {
    pub version: u32,
    pub inputs: Vec<TxInput>,
    pub outputs: Vec<TxOutput>,
    pub lock_time: u32,
}

/// Precomputed BIP-341-style shared sighash component digests so multi-input PQ transactions
/// verify in O(n) total hashing rather than O(n^2).
#[derive(Clone, Debug)]
pub struct PqSighashCache {
    version: u32,
    lock_time: u32,
    input_count: usize,
    hash_prevouts: Hash32,
    hash_sequences: Hash32,
    hash_amounts: Hash32,
    hash_scriptpubkeys: Hash32,
    hash_outputs: Hash32,
}

impl PqSighashCache {
    pub fn new(tx: &Transaction, spent_outputs: &[TxOutput]) -> Result<Self, &'static str> {
        if tx.inputs.len() != spent_outputs.len() {
            return Err("pq_sighash: spent_outputs length must equal tx.inputs length");
        }
        let mut h_prev = Sha256::new();
        let mut h_seq = Sha256::new();
        let mut h_amt = Sha256::new();
        let mut h_spk = Sha256::new();
        for (inp, spent) in tx.inputs.iter().zip(spent_outputs.iter()) {
            h_prev.update(inp.prevout.to_bytes());
            h_seq.update(inp.sequence.to_le_bytes());
            h_amt.update(spent.value.to_le_bytes());
            let spk = spent.script_pubkey.to_bytes();
            h_spk.update((spk.len() as u32).to_le_bytes());
            h_spk.update(&spk);
        }
        let mut h_out = Sha256::new();
        for txout in &tx.outputs {
            h_out.update(txout.value.to_le_bytes());
            let ospk = txout.script_pubkey.to_bytes();
            h_out.update((ospk.len() as u32).to_le_bytes());
            h_out.update(&ospk);
        }
        Ok(Self {
            version: tx.version,
            lock_time: tx.lock_time,
            input_count: tx.inputs.len(),
            hash_prevouts: h_prev.finalize().into(),
            hash_sequences: h_seq.finalize().into(),
            hash_amounts: h_amt.finalize().into(),
            hash_scriptpubkeys: h_spk.finalize().into(),
            hash_outputs: h_out.finalize().into(),
        })
    }

    pub fn sighash_for_input(&self, input_idx: usize) -> Result<Hash32, &'static str> {
        if input_idx >= self.input_count {
            return Err("pq_sighash: input_idx out of bounds");
        }
        let mut buf = Vec::with_capacity(4 + 4 + 4 + 4 + 32 * 5);
        buf.extend_from_slice(&self.version.to_le_bytes());
        buf.extend_from_slice(&self.lock_time.to_le_bytes());
        buf.extend_from_slice(&(self.input_count as u32).to_le_bytes());
        buf.extend_from_slice(&(input_idx as u32).to_le_bytes());
        buf.extend_from_slice(&self.hash_prevouts);
        buf.extend_from_slice(&self.hash_sequences);
        buf.extend_from_slice(&self.hash_amounts);
        buf.extend_from_slice(&self.hash_scriptpubkeys);
        buf.extend_from_slice(&self.hash_outputs);
        Ok(crate::crypto::tagged_hash("QuantumPortal/pq-sighash-v1", &buf))
    }
}

impl Transaction {
    pub fn is_coinbase(&self) -> bool {
        self.inputs.len() == 1
            && self.inputs[0].prevout.txid == [0u8; 32]
            && self.inputs[0].prevout.vout == u32::MAX
    }

    pub fn has_witness(&self) -> bool {
        self.inputs.iter().any(|i| !i.witness.is_empty())
    }

    /// Serialize base (non-witness) transaction bytes for `txid` and BIP-141 weight calculation.
    pub fn serialize_base(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.version.to_le_bytes());
        push_varint(&mut out, self.inputs.len() as u64);
        for inp in &self.inputs {
            out.extend_from_slice(&inp.prevout.to_bytes());
            push_varbytes(&mut out, &inp.script_sig);
            out.extend_from_slice(&inp.sequence.to_le_bytes());
        }
        push_varint(&mut out, self.outputs.len() as u64);
        for txout in &self.outputs {
            out.extend_from_slice(&txout.value.to_le_bytes());
            push_varbytes(&mut out, &txout.script_pubkey.to_bytes());
        }
        out.extend_from_slice(&self.lock_time.to_le_bytes());
        out
    }

    /// Serialize full transaction including SegWit marker/flag and witness stacks.
    pub fn serialize_full(&self) -> Vec<u8> {
        if !self.has_witness() {
            return self.serialize_base();
        }
        let mut out = Vec::new();
        out.extend_from_slice(&self.version.to_le_bytes());
        out.extend_from_slice(&[0x00, 0x01]); // SegWit marker & flag
        push_varint(&mut out, self.inputs.len() as u64);
        for inp in &self.inputs {
            out.extend_from_slice(&inp.prevout.to_bytes());
            push_varbytes(&mut out, &inp.script_sig);
            out.extend_from_slice(&inp.sequence.to_le_bytes());
        }
        push_varint(&mut out, self.outputs.len() as u64);
        for txout in &self.outputs {
            out.extend_from_slice(&txout.value.to_le_bytes());
            push_varbytes(&mut out, &txout.script_pubkey.to_bytes());
        }
        for inp in &self.inputs {
            out.extend_from_slice(&inp.witness.to_bytes());
        }
        out.extend_from_slice(&self.lock_time.to_le_bytes());
        out
    }

    /// Double-SHA256 of base serialization (standard Bitcoin txid).
    pub fn txid(&self) -> Hash32 {
        double_sha256(&self.serialize_base())
    }

    /// Double-SHA256 of full serialization (standard Bitcoin wtxid).
    pub fn wtxid(&self) -> Hash32 {
        double_sha256(&self.serialize_full())
    }

    /// BIP-141 transaction weight in weight units (WU): `base_size * 3 + total_size`.
    pub fn weight(&self) -> usize {
        let base = self.serialize_base().len();
        let total = self.serialize_full().len();
        base * 3 + total
    }

    /// BIP-141 virtual size in vBytes: `ceil(weight / 4)`.
    pub fn vsize(&self) -> usize {
        (self.weight() + 3) / 4
    }

    /// Simulator SIGHASH_ALL digest for legacy inputs (P2PK, P2PKH, P2WPKH, P2TR).
    /// Note: production Bitcoin Core integration MUST dispatch per-script legacy / BIP-143 / BIP-341
    /// sighash algorithms with SIGHASH_ALL / Taproot SIGHASH_DEFAULT enforced.
    pub fn legacy_sighash(&self, input_idx: usize, spent: &TxOutput) -> Hash32 {
        assert!(
            input_idx < self.inputs.len(),
            "legacy_sighash: input_idx out of bounds"
        );
        let mut h = Sha256::new();
        h.update(b"QuantumPortal/legacy-sighash-v0");
        h.update(self.version.to_le_bytes());
        h.update(self.lock_time.to_le_bytes());
        h.update((input_idx as u32).to_le_bytes());
        h.update(spent.value.to_le_bytes());
        let spk = spent.script_pubkey.to_bytes();
        h.update((spk.len() as u32).to_le_bytes());
        h.update(&spk);
        h.update((self.inputs.len() as u32).to_le_bytes());
        for inp in &self.inputs {
            h.update(inp.prevout.to_bytes());
            h.update(inp.sequence.to_le_bytes());
        }
        h.update((self.outputs.len() as u32).to_le_bytes());
        for txout in &self.outputs {
            h.update(txout.value.to_le_bytes());
            let ospk = txout.script_pubkey.to_bytes();
            h.update((ospk.len() as u32).to_le_bytes());
            h.update(&ospk);
        }
        let d1 = h.finalize();
        let d2 = Sha256::digest(d1);
        let mut out = [0u8; 32];
        out.copy_from_slice(&d2);
        out
    }

    /// Checked BIP-341-style SIGHASH_ALL digest for Clean-PQ inputs (`OP_2` WOTS+ and `OP_3` FN-DSA-512).
    /// Commits to ALL spent input amounts and scriptPubKeys and rejects mismatched prevout slices.
    pub fn try_pq_sighash(
        &self,
        input_idx: usize,
        spent_outputs: &[TxOutput],
    ) -> Result<Hash32, &'static str> {
        let cache = PqSighashCache::new(self, spent_outputs)?;
        cache.sighash_for_input(input_idx)
    }

    /// Convenience wrapper around `try_pq_sighash` (panics loudly on mismatched prevout slice or index).
    pub fn pq_sighash(&self, input_idx: usize, spent_outputs: &[TxOutput]) -> Hash32 {
        self.try_pq_sighash(input_idx, spent_outputs)
            .expect("valid pq_sighash input_idx and spent_outputs length")
    }

    /// Build the canonical 1-input, 0-fee, `nLockTime = h_cut` Portal transaction.
    /// Strictly 1-input per `Tx_portal` prevents partial-spend bricking.
    pub fn new_unsigned_portal(
        outpoint: OutPoint,
        amount: u64,
        wots_pk_hash: Hash32,
        pool_root: Hash32,
        h_cut: u32,
    ) -> Self {
        Transaction {
            version: 2,
            inputs: vec![TxInput {
                prevout: outpoint,
                script_sig: Vec::new(),
                // Strictly `0xfffffffe`: enforces nLockTime = h_cut, sets BIP-68 disable bit 31,
                // and eliminates CRQC parent-txid malleability via alternate sequence numbers.
                sequence: PORTAL_CANONICAL_SEQUENCE,
                witness: Witness::Empty,
            }],
            outputs: vec![
                TxOutput {
                    value: amount,
                    script_pubkey: ScriptPubKey::Op2WotsPortal(wots_pk_hash),
                },
                TxOutput {
                    value: 0,
                    script_pubkey: ScriptPubKey::OpReturn(pool_root.to_vec()),
                },
            ],
            lock_time: h_cut,
        }
    }
}

/// Binary Merkle inclusion proof (used for the dense canonical Epoch UTXO snapshot `U_epoch`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MerkleProofStep {
    pub sibling: Hash32,
    /// True if `sibling` is the right child; false if `sibling` is the left child.
    pub sibling_is_right: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MerkleProof {
    pub leaf_index: usize,
    pub steps: Vec<MerkleProofStep>,
}

impl MerkleProof {
    pub fn serialized_len(&self) -> usize {
        4 + 1 + self.steps.len() * 32 + (self.steps.len() + 7) / 8
    }
}

/// Canonical compressed inclusion proof for the 28-level Sparse Merkle Tree `R_pool`.
///
/// Keyed strictly by `epoch_index` (`0 .. 2^28`): left/right path directions at every level `0..28`
/// are fixed deterministically by `(epoch_index >> level) & 1`, making it mathematically impossible
/// for a malicious coordinator to commit two distinct `wots_pk_hash` destinations for one UTXO
/// under the same `R_pool`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SmtProof {
    /// Fixed 28-bit leaf key (`epoch_index < 2^28`).
    pub epoch_index: u32,
    /// 28-bit mask: bit `lvl` is 1 iff the sibling at level `lvl` is non-empty (present in `siblings`).
    pub non_empty_mask: u32,
    /// Only the non-empty sibling hashes, in ascending level order (`lvl = 0..28`).
    pub siblings: Vec<Hash32>,
}

impl SmtProof {
    /// Validate canonical compressed proof shape BEFORE serialization or hashing:
    /// - `epoch_index < 2^28`
    /// - upper 4 bits of `non_empty_mask` are zero
    /// - `siblings.len() <= 28` and `non_empty_mask.count_ones() == siblings.len()`
    pub fn validate_shape(&self) -> Result<(), &'static str> {
        if self.epoch_index >= crate::merkle::SMT_MAX_LEAVES {
            return Err("smt_proof: epoch_index exceeds 2^28 capacity");
        }
        if (self.non_empty_mask >> crate::merkle::SMT_DEPTH) != 0 {
            return Err("smt_proof: non_empty_mask has non-zero high bits");
        }
        if self.siblings.len() > crate::merkle::SMT_DEPTH {
            return Err("smt_proof: siblings count exceeds SMT_DEPTH (28)");
        }
        if self.non_empty_mask.count_ones() as usize != self.siblings.len() {
            return Err("smt_proof: siblings count does not match non_empty_mask popcount");
        }
        Ok(())
    }

    /// Checked canonical self-delimiting byte serialization:
    /// `epoch_index (4B LE) || non_empty_mask (4B LE) || siblings_len (1B) || siblings (32B * len)`.
    pub fn try_serialize_canonical(&self) -> Result<Vec<u8>, &'static str> {
        self.validate_shape()?;
        let mut out = Vec::with_capacity(self.serialized_len());
        out.extend_from_slice(&self.epoch_index.to_le_bytes());
        out.extend_from_slice(&self.non_empty_mask.to_le_bytes());
        out.push(self.siblings.len() as u8);
        for sib in &self.siblings {
            out.extend_from_slice(sib);
        }
        Ok(out)
    }

    /// Convenience canonical serializer (panics on malformed proof shape).
    pub fn serialize_canonical(&self) -> Vec<u8> {
        self.try_serialize_canonical()
            .expect("SmtProof must satisfy canonical shape before serialization")
    }

    pub fn serialized_len(&self) -> usize {
        4 + 4 + 1 + self.siblings.len() * 32
    }
}

/// Entry in a block's coinbase-committed `portal_proofs` extension.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PortalProofEntry {
    pub txid: Hash32,
    pub pool_root: Hash32,
    pub smt_proof: SmtProof,
}

impl PortalProofEntry {
    /// Checked canonical self-delimiting wire encoding:
    /// `txid (32B) || pool_root (32B) || smt_proof.try_serialize_canonical()`.
    pub fn try_serialize_canonical(&self) -> Result<Vec<u8>, &'static str> {
        let smt_bytes = self.smt_proof.try_serialize_canonical()?;
        let mut out = Vec::with_capacity(64 + smt_bytes.len());
        out.extend_from_slice(&self.txid);
        out.extend_from_slice(&self.pool_root);
        out.extend_from_slice(&smt_bytes);
        Ok(out)
    }

    pub fn serialize_canonical(&self) -> Vec<u8> {
        self.try_serialize_canonical()
            .expect("PortalProofEntry must satisfy canonical shape")
    }

    pub fn serialized_len(&self) -> usize {
        64 + self.smt_proof.serialized_len()
    }
}

/// A simulated Bitcoin block carrying standard transactions + optional soft-fork portal proofs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub height: u32,
    pub prev_hash: Hash32,
    pub transactions: Vec<Transaction>,
    /// Soft-fork extension data (prunable; committed in coinbase OP_RETURN, ignored by legacy nodes).
    pub portal_proofs: Vec<PortalProofEntry>,
}

impl Block {
    /// Block hash committing to header fields, transaction txid list, AND BIP-141-style witness
    /// commitments (`wtxid` of all non-coinbase txs), so distinct `PoolAnchor` witnesses can never
    /// collide on the same block hash.
    pub fn block_hash(&self) -> Hash32 {
        let mut h = Sha256::new();
        h.update(b"QuantumPortal/block-hash-v1");
        h.update(self.height.to_le_bytes());
        h.update(self.prev_hash);
        h.update((self.transactions.len() as u32).to_le_bytes());
        for tx in &self.transactions {
            h.update(tx.txid());
        }
        // BIP-141-style witness commitment (coinbase wtxid is 32 zero bytes by convention).
        for (i, tx) in self.transactions.iter().enumerate() {
            if i == 0 {
                h.update([0u8; 32]);
            } else {
                h.update(tx.wtxid());
            }
        }
        let d = h.finalize();
        let mut out = [0u8; 32];
        out.copy_from_slice(&d);
        out
    }

    /// BIP-141 base-block weight in weight units: 80-byte header (`320` WU) + tx-count varint
    /// (`varint_len * 4` WU) + sum of all transaction weights.
    pub fn total_weight(&self) -> usize {
        let framing = BLOCK_HEADER_WEIGHT
            .saturating_add(varint_len(self.transactions.len() as u64).saturating_mul(4));
        self.transactions
            .iter()
            .fold(framing, |acc, t| acc.saturating_add(t.weight()))
    }

    /// Checked canonical, length-prefixed `QPRT` portal-proof extension commitment.
    /// Validates every entry's SMT proof shape and enforces `MAX_PORTAL_PROOFS_EXTENSION_BYTES`
    /// on the exact serialized payload (`4 + sum(entry_lengths)`) BEFORE allocating or hashing!
    pub fn try_portal_proofs_commitment(&self) -> Result<Hash32, &'static str> {
        let mut total_bytes: usize = 4; // 4-byte LE32 entry count prefix
        for entry in &self.portal_proofs {
            entry.smt_proof.validate_shape()?;
            total_bytes = total_bytes.saturating_add(entry.serialized_len());
            if total_bytes > MAX_PORTAL_PROOFS_EXTENSION_BYTES {
                return Err("portal_proofs extension exceeds MAX_PORTAL_PROOFS_EXTENSION_BYTES");
            }
        }
        let mut buf = Vec::with_capacity(total_bytes);
        buf.extend_from_slice(&(self.portal_proofs.len() as u32).to_le_bytes());
        for entry in &self.portal_proofs {
            buf.extend_from_slice(&entry.try_serialize_canonical()?);
        }
        Ok(crate::crypto::tagged_hash(
            "QuantumPortal/portal-proofs-ext-v1",
            &buf,
        ))
    }

    /// Canonical, length-prefixed `QPRT` portal-proof extension commitment (convenience wrapper).
    pub fn portal_proofs_commitment(&self) -> Hash32 {
        self.try_portal_proofs_commitment()
            .expect("valid portal_proofs extension shape and size")
    }

    /// Exact total serialized byte length of the `portal_proofs` extension payload:
    /// `4` (LE32 count prefix) + sum of canonical entry byte lengths.
    pub fn portal_proofs_serialized_len(&self) -> usize {
        self.portal_proofs
            .iter()
            .fold(4usize, |acc, e| acc.saturating_add(e.serialized_len()))
    }
}

pub const PORTAL_EXT_MAGIC: [u8; 4] = *b"QPRT";

/// Build the coinbase `OP_RETURN` script committing to `block.portal_proofs` (soft-fork extension).
pub fn portal_ext_coinbase_script(commitment: Hash32) -> ScriptPubKey {
    let mut data = Vec::with_capacity(36);
    data.extend_from_slice(&PORTAL_EXT_MAGIC);
    data.extend_from_slice(&commitment);
    ScriptPubKey::OpReturn(data)
}

pub fn double_sha256(data: &[u8]) -> Hash32 {
    let d1 = Sha256::digest(data);
    let d2 = Sha256::digest(d1);
    let mut out = [0u8; 32];
    out.copy_from_slice(&d2);
    out
}

pub fn varint_len(n: u64) -> usize {
    if n < 0xfd {
        1
    } else if n <= 0xffff {
        3
    } else if n <= 0xffff_ffff {
        5
    } else {
        9
    }
}

pub fn push_varint(out: &mut Vec<u8>, n: u64) {
    if n < 0xfd {
        out.push(n as u8);
    } else if n <= 0xffff {
        out.push(0xfd);
        out.extend_from_slice(&(n as u16).to_le_bytes());
    } else if n <= 0xffff_ffff {
        out.push(0xfe);
        out.extend_from_slice(&(n as u32).to_le_bytes());
    } else {
        out.push(0xff);
        out.extend_from_slice(&n.to_le_bytes());
    }
}

pub fn push_varbytes(out: &mut Vec<u8>, data: &[u8]) {
    push_varint(out, data.len() as u64);
    out.extend_from_slice(data);
}

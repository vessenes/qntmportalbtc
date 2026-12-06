//! Trustless 2-Round Signing Pool and STARK Batch Proof Abstraction.
//!
//! Protocol flow (0 on-chain user transactions in 2027):
//! - Round 1: Users submit ONLY unsigned `(epoch_index, outpoint, wots_pk_hash)` to the pool.
//!            The pool freezes a **28-level canonical Sparse Merkle Tree `R_pool`** keyed strictly
//!            by `epoch_index`, so every UTXO has mathematically AT MOST ONE destination slot under
//!            `R_pool` even when unsigned Round-1 dropouts remain in the tree.
//! - Round 2: Each user verifies their 28-level SMT proof locally at `epoch_index` against `R_pool`,
//!            signs canonical `Tx_portal` (version 2, 1-input, sequence 0xfffffffe, 0-fee,
//!            `OP_2 <wots_pk_hash>`, `OP_RETURN <R_pool>`, `nLockTime = h_cut`), persists the private
//!            `UserPortalBundle` locally BEFORE transmitting, and submits ONLY `ClientProof`
//!            (zero `Tx_portal`, zero legacy sig, zero hidden legacy pubkey on the wire).
//! - Round 3: The pool ignores Round-2 dropouts, encodes the surviving sorted `epoch_index` list
//!            via lossless Golomb-Rice coding (`bitmask_delta`), aggregates the valid `ClientProof`s
//!            into one STARK proof, and publishes a single soft-fork Pool Anchor transaction on-chain.
//!
//! IMPORTANT SIMULATION BOUNDARY NOTICE:
//! This crate's `ClientProof` and `verify_pool_stark_proof` simulate the public-input binding and
//! byte sizing of a FRI/STARK proof without running an arithmetic circuit prover/verifier. They
//! enforce strict canonical proof encoding and replay-domain binding for simulation and consensus
//! testing, while production deployment MUST replace them with a sound FRI/STARK backend.

use std::collections::BTreeMap;
use std::fmt;

use sha2::{Digest, Sha256};

use crate::crypto::{
    pool_anchor_marker_hash, pool_anchor_marker_script, tagged_hash, verify_legacy_input,
    LegacyKeyPair, WotsKeyPair,
};
use crate::golomb::encode_indices;
use crate::merkle::{
    epoch_utxo_leaf, pool_smt_leaf, MerkleTree, SparseMerkleTree, SMT_MAX_LEAVES,
};
use crate::types::{
    Hash32, MerkleProof, OutPoint, ScriptPubKey, SmtProof, Transaction, TxInput, TxOutput,
    Witness, MAX_MONEY,
};

/// Realistic simulated byte size of an aggregated FRI/STARK proof (~150 KB).
pub const REALISTIC_STARK_PROOF_BYTES: usize = 150_000;

/// Maximum simulated proof size accepted by `verify_pool_stark_proof` (bounds DoS verification work).
pub const MAX_SIM_STARK_PROOF_BYTES: usize = 256 * 1024;

/// Protocol/verifier domain version tag committed into proof statements.
pub const STARK_VERIFIER_VERSION: u32 = 1;

/// Default canonical chain identifier for Quantum Portal simulator consensus domain separation.
pub fn default_chain_id() -> Hash32 {
    tagged_hash("QuantumPortal/chain-id", b"qntmportal-sim-mainnet-v1")
}

/// Immutable snapshot of legacy UTXOs belonging to one Epoch (e.g., Epoch 0 at `h_start`).
///
/// Canonically ordered by `(creation_height, outpoint.txid, outpoint.vout)` — 100% derivable
/// from Bitcoin Core's `CoinsView` UTXO set without requiring historical `tx_index_in_block`.
#[derive(Clone, Debug)]
pub struct EpochSnapshot {
    pub epoch_id: u32,
    pub snapshot_height: u32,
    /// Canonically sorted by `(creation_height, outpoint.txid, outpoint.vout)`.
    pub entries: Vec<EpochUtxoRecord>,
    pub tree: MerkleTree,
    pub root: Hash32,
}

#[derive(Clone, Debug)]
pub struct EpochUtxoRecord {
    pub index: u32,
    pub outpoint: OutPoint,
    pub output: TxOutput,
    pub creation_height: u32,
}

impl EpochSnapshot {
    /// Fallibly build a canonical `EpochSnapshot`, rejecting snapshots exceeding the 28-level SMT
    /// capacity (`2^28` leaves) without panicking.
    pub fn try_build(
        epoch_id: u32,
        snapshot_height: u32,
        mut raw_entries: Vec<(OutPoint, TxOutput, u32)>,
    ) -> Result<Self, PoolError> {
        if raw_entries.len() > SMT_MAX_LEAVES as usize {
            return Err(PoolError::EpochCapacityExceeded);
        }
        // Canonical deterministic ordering: (creation_height, outpoint.txid, outpoint.vout)
        // Reproducible directly from Bitcoin Core's CoinsView (no tx_index_in_block needed).
        raw_entries.sort_by(|a, b| {
            (a.2, a.0.txid, a.0.vout).cmp(&(b.2, b.0.txid, b.0.vout))
        });

        let mut entries = Vec::with_capacity(raw_entries.len());
        let mut leaves = Vec::with_capacity(raw_entries.len());
        for (i, (outpoint, output, creation_height)) in raw_entries.into_iter().enumerate() {
            leaves.push(epoch_utxo_leaf(&outpoint, output.value, &output.script_pubkey));
            entries.push(EpochUtxoRecord {
                index: i as u32,
                outpoint,
                output,
                creation_height,
            });
        }
        let tree = MerkleTree::from_leaf_hashes(leaves);
        let root = tree.root();
        Ok(Self {
            epoch_id,
            snapshot_height,
            entries,
            tree,
            root,
        })
    }

    /// Convenience wrapper around `try_build` for tests and fixtures.
    pub fn build(
        epoch_id: u32,
        snapshot_height: u32,
        raw_entries: Vec<(OutPoint, TxOutput, u32)>,
    ) -> Self {
        Self::try_build(epoch_id, snapshot_height, raw_entries)
            .expect("epoch UTXO count exceeds 2^28 SMT capacity")
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn find_index(&self, outpoint: &OutPoint) -> Option<u32> {
        self.entries
            .iter()
            .find(|e| &e.outpoint == outpoint)
            .map(|e| e.index)
    }

    pub fn merkle_proof(&self, index: u32) -> Option<MerkleProof> {
        self.tree.proof(index as usize)
    }
}

/// Public statement + simulated ZK attestation produced locally by a user's wallet.
/// Contains NO `Tx_portal`, NO legacy signature, and NO hidden legacy public key.
#[derive(Clone, Debug)]
pub struct ClientProof {
    pub chain_id: Hash32,
    pub epoch_id: u32,
    pub epoch_index: u32,
    pub outpoint: OutPoint,
    pub wots_pk_hash: Hash32,
    pub pool_root: Hash32,
    pub h_cut: u32,
    /// Simulated public-input statement tag (non-production stub; see module notice).
    attestation: Hash32,
}

impl ClientProof {
    #[allow(clippy::too_many_arguments)]
    fn compute_attestation(
        chain_id: &Hash32,
        epoch_root: &Hash32,
        epoch_id: u32,
        epoch_index: u32,
        outpoint: &OutPoint,
        wots_pk_hash: &Hash32,
        pool_root: &Hash32,
        h_cut: u32,
    ) -> Hash32 {
        let mut h = Sha256::new();
        h.update(b"QuantumPortal/sim-client-stark-v2");
        h.update(STARK_VERIFIER_VERSION.to_le_bytes());
        h.update(chain_id);
        h.update(epoch_root);
        h.update(epoch_id.to_le_bytes());
        h.update(epoch_index.to_le_bytes());
        h.update(outpoint.to_bytes());
        h.update(wots_pk_hash);
        h.update(pool_root);
        h.update(h_cut.to_le_bytes());
        let d = h.finalize();
        let mut out = [0u8; 32];
        out.copy_from_slice(&d);
        out
    }

    pub fn attestation_bytes(&self) -> Hash32 {
        self.attestation
    }

    /// Reconstruct a `ClientProof` received over a network channel in simulation mode
    /// (for the default simulation chain).
    #[allow(clippy::too_many_arguments)]
    pub fn from_wire(
        epoch_id: u32,
        epoch_index: u32,
        outpoint: OutPoint,
        wots_pk_hash: Hash32,
        pool_root: Hash32,
        h_cut: u32,
        attestation: Hash32,
    ) -> Self {
        Self::from_wire_for_chain(
            default_chain_id(),
            epoch_id,
            epoch_index,
            outpoint,
            wots_pk_hash,
            pool_root,
            h_cut,
            attestation,
        )
    }

    /// Reconstruct a `ClientProof` received over a network channel for a specific `chain_id`.
    #[allow(clippy::too_many_arguments)]
    pub fn from_wire_for_chain(
        chain_id: Hash32,
        epoch_id: u32,
        epoch_index: u32,
        outpoint: OutPoint,
        wots_pk_hash: Hash32,
        pool_root: Hash32,
        h_cut: u32,
        attestation: Hash32,
    ) -> Self {
        Self {
            chain_id,
            epoch_id,
            epoch_index,
            outpoint,
            wots_pk_hash,
            pool_root,
            h_cut,
            attestation,
        }
    }

    pub fn verify_statement(&self, epoch_root: &Hash32) -> bool {
        self.verify_statement_for_chain(&self.chain_id, epoch_root)
    }

    pub fn verify_statement_for_chain(&self, expected_chain_id: &Hash32, epoch_root: &Hash32) -> bool {
        if self.chain_id != *expected_chain_id {
            return false;
        }
        let expected = Self::compute_attestation(
            expected_chain_id,
            epoch_root,
            self.epoch_id,
            self.epoch_index,
            &self.outpoint,
            &self.wots_pk_hash,
            &self.pool_root,
            self.h_cut,
        );
        self.attestation == expected
    }
}

/// User's private saved Portal artifact (kept on user's device; NEVER shared with the Signing Pool).
#[derive(Clone)]
pub struct UserPortalBundle {
    pub epoch_id: u32,
    pub epoch_index: u32,
    pub outpoint: OutPoint,
    pub pool_root: Hash32,
    pub wots_key: WotsKeyPair,
    pub tx_portal: Transaction,
    pub pool_smt_proof: SmtProof,
}

impl fmt::Debug for UserPortalBundle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UserPortalBundle")
            .field("epoch_id", &self.epoch_id)
            .field("epoch_index", &self.epoch_index)
            .field("outpoint", &self.outpoint)
            .field("pool_root", &self.pool_root)
            .field("wots_key", &self.wots_key)
            .field("tx_portal_txid", &self.tx_portal.txid())
            .field("pool_smt_proof_siblings", &self.pool_smt_proof.siblings.len())
            .finish()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PoolError {
    EpochCapacityExceeded,
    InvalidEpochIndex,
    InvalidEpochMerkleProof,
    InvalidPoolSmtProof,
    InvalidPortalStructure,
    InvalidLegacySignature,
    ReservedMarkerWotsHash,
    DuplicateRound1Submission,
    Round1AlreadyClosed,
    Round1NotFinalized,
    EmptyPool,
    ClientProofMismatch,
    InvalidOperatorFunding(&'static str),
}

impl fmt::Display for PoolError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self)
    }
}

impl std::error::Error for PoolError {}

/// Local client Round-2 step:
/// 1. Verifies the pool's Round-1 28-level SMT proof at `epoch_index` against `pool_root` BEFORE
///    signing anything (guaranteeing no second WOTS destination can exist for this UTXO in `R_pool`).
/// 2. Signs the canonical version-2, 1-input, 0-fee, `nLockTime = h_cut` `Tx_portal`.
/// 3. Executes the exact STARK circuit checks locally (legacy sig + position-bound `U_epoch` proof
///    + unique-slot `R_pool` SMT proof) and emits `(UserPortalBundle, ClientProof)`.
///
/// The caller MUST durably persist `UserPortalBundle` BEFORE transmitting `ClientProof`!
#[allow(clippy::too_many_arguments)]
pub fn client_round2_sign_and_prove(
    epoch: &EpochSnapshot,
    epoch_index: u32,
    legacy_key: &LegacyKeyPair,
    wots_master_seed: Hash32,
    pool_root: Hash32,
    pool_smt_proof: SmtProof,
    h_cut: u32,
) -> Result<(UserPortalBundle, ClientProof), PoolError> {
    client_round2_sign_and_prove_for_chain(
        default_chain_id(),
        epoch,
        epoch_index,
        legacy_key,
        wots_master_seed,
        pool_root,
        pool_smt_proof,
        h_cut,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn client_round2_sign_and_prove_for_chain(
    chain_id: Hash32,
    epoch: &EpochSnapshot,
    epoch_index: u32,
    legacy_key: &LegacyKeyPair,
    wots_master_seed: Hash32,
    pool_root: Hash32,
    pool_smt_proof: SmtProof,
    h_cut: u32,
) -> Result<(UserPortalBundle, ClientProof), PoolError> {
    let rec = epoch
        .entries
        .get(epoch_index as usize)
        .ok_or(PoolError::InvalidEpochIndex)?;
    let epoch_proof = epoch
        .merkle_proof(epoch_index)
        .ok_or(PoolError::InvalidEpochIndex)?;

    // 1. Derive WOTS+ one-time bridge keypair for this UTXO.
    let wots_key = WotsKeyPair::derive(wots_master_seed, rec.outpoint);
    if wots_key.pk_hash == pool_anchor_marker_hash() {
        return Err(PoolError::ReservedMarkerWotsHash);
    }

    // 2. Verify pool Round-1 28-level SMT inclusion proof at `epoch_index` BEFORE signing anything!
    let p_leaf = pool_smt_leaf(epoch_index, &rec.outpoint, &wots_key.pk_hash);
    if pool_smt_proof.epoch_index != epoch_index
        || !SparseMerkleTree::verify(&p_leaf, &pool_smt_proof, &pool_root)
    {
        return Err(PoolError::InvalidPoolSmtProof);
    }

    // 3. Build and sign canonical 1-input, 0-fee, sequence 0xfffffffe, nLockTime = h_cut `Tx_portal`.
    let mut tx_portal = Transaction::new_unsigned_portal(
        rec.outpoint,
        rec.output.value,
        wots_key.pk_hash,
        pool_root,
        h_cut,
    );
    let sighash = tx_portal.legacy_sighash(0, &rec.output);
    legacy_key
        .try_sign_legacy_input(&mut tx_portal.inputs[0], &rec.output, &sighash)
        .map_err(|_| PoolError::InvalidLegacySignature)?;

    // 4. Execute exact STARK circuit relation locally.
    let proof = prove_client_circuit_for_chain(
        chain_id,
        epoch,
        &epoch_proof,
        epoch_index,
        &tx_portal,
        wots_key.pk_hash,
        pool_root,
        &pool_smt_proof,
        h_cut,
    )?;

    let bundle = UserPortalBundle {
        epoch_id: epoch.epoch_id,
        epoch_index,
        outpoint: rec.outpoint,
        pool_root,
        wots_key,
        tx_portal,
        pool_smt_proof,
    };

    Ok((bundle, proof))
}

/// Exact STARK circuit check for a single UTXO commitment (default chain).
#[allow(clippy::too_many_arguments)]
pub fn prove_client_circuit(
    epoch: &EpochSnapshot,
    epoch_proof: &MerkleProof,
    epoch_index: u32,
    tx_portal: &Transaction,
    wots_pk_hash: Hash32,
    pool_root: Hash32,
    pool_smt_proof: &SmtProof,
    h_cut: u32,
) -> Result<ClientProof, PoolError> {
    prove_client_circuit_for_chain(
        default_chain_id(),
        epoch,
        epoch_proof,
        epoch_index,
        tx_portal,
        wots_pk_hash,
        pool_root,
        pool_smt_proof,
        h_cut,
    )
}

/// Exact STARK circuit check for a single UTXO commitment bound to a specific `chain_id`.
/// Verifies:
/// (a) `(outpoint, amount, scriptPubKey)` at exact position `epoch_index` in `U_epoch` (`depth = ceil_log2(N_e)`)
/// (b) `(epoch_index, outpoint, wots_pk_hash)` at exact 28-level SMT path `epoch_index` in `R_pool`
/// (c) `Tx_portal` exact canonical template (version 2, 1 input, sequence == 0xfffffffe, 0 fee,
///     `OP_2 <wots_pk_hash>`, `OP_RETURN <R_pool>`, `nLockTime == h_cut`)
/// (d) Valid legacy ECDSA/Schnorr signature unlocking `scriptPubKey` over `Tx_portal`'s sighash!
#[allow(clippy::too_many_arguments)]
pub fn prove_client_circuit_for_chain(
    chain_id: Hash32,
    epoch: &EpochSnapshot,
    epoch_proof: &MerkleProof,
    epoch_index: u32,
    tx_portal: &Transaction,
    wots_pk_hash: Hash32,
    pool_root: Hash32,
    pool_smt_proof: &SmtProof,
    h_cut: u32,
) -> Result<ClientProof, PoolError> {
    if wots_pk_hash == pool_anchor_marker_hash() {
        return Err(PoolError::ReservedMarkerWotsHash);
    }
    let rec = epoch
        .entries
        .get(epoch_index as usize)
        .ok_or(PoolError::InvalidEpochIndex)?;

    // (a) Position-bound epoch UTXO Merkle proof check against U_epoch
    let u_leaf = epoch_utxo_leaf(&rec.outpoint, rec.output.value, &rec.output.script_pubkey);
    if epoch_proof.leaf_index != epoch_index as usize
        || !MerkleTree::verify_with_leaf_count(&u_leaf, epoch_proof, &epoch.root, epoch.len())
    {
        return Err(PoolError::InvalidEpochMerkleProof);
    }

    // (b) Unique-slot 28-level SMT proof check against R_pool at exact `epoch_index`
    let p_leaf = pool_smt_leaf(epoch_index, &rec.outpoint, &wots_pk_hash);
    if pool_smt_proof.epoch_index != epoch_index
        || !SparseMerkleTree::verify(&p_leaf, pool_smt_proof, &pool_root)
    {
        return Err(PoolError::InvalidPoolSmtProof);
    }

    // (c) Check exact canonical Tx_portal template:
    // version 2, 1 input, sequence == 0xfffffffe (enforces nLockTime, disables BIP-68, eliminates
    // CRQC sequence-malleability), 0 fee, OP_2 <wots_pk_hash>, OP_RETURN <R_pool>, nLockTime == h_cut.
    if tx_portal.version != 2
        || tx_portal.inputs.len() != 1
        || tx_portal.inputs[0].prevout != rec.outpoint
        || tx_portal.inputs[0].sequence != crate::types::PORTAL_CANONICAL_SEQUENCE
        || tx_portal.lock_time != h_cut
        || tx_portal.outputs.len() != 2
        || tx_portal.outputs[0].value != rec.output.value
        || tx_portal.outputs[0].script_pubkey != ScriptPubKey::Op2WotsPortal(wots_pk_hash)
        || tx_portal.outputs[1].value != 0
        || tx_portal.outputs[1].script_pubkey != ScriptPubKey::OpReturn(pool_root.to_vec())
    {
        return Err(PoolError::InvalidPortalStructure);
    }

    // (d) Check real ECDSA or BIP-340 Schnorr signature
    let sighash = tx_portal.legacy_sighash(0, &rec.output);
    if !verify_legacy_input(&tx_portal.inputs[0], &rec.output, &sighash) {
        return Err(PoolError::InvalidLegacySignature);
    }

    let attestation = ClientProof::compute_attestation(
        &chain_id,
        &epoch.root,
        epoch.epoch_id,
        epoch_index,
        &rec.outpoint,
        &wots_pk_hash,
        &pool_root,
        h_cut,
    );

    Ok(ClientProof {
        chain_id,
        epoch_id: epoch.epoch_id,
        epoch_index,
        outpoint: rec.outpoint,
        wots_pk_hash,
        pool_root,
        h_cut,
        attestation,
    })
}

/// Aggregated STARK proof verifier used by upgraded consensus nodes (simulation stub, default chain
/// and default `REALISTIC_STARK_PROOF_BYTES` profile).
pub fn verify_pool_stark_proof(
    epoch_id: u32,
    epoch_root: &Hash32,
    pool_root: &Hash32,
    bitmask_delta: &[u8],
    h_cut: u32,
    stark_proof: &[u8],
) -> bool {
    verify_pool_stark_proof_for_chain(
        &default_chain_id(),
        epoch_id,
        epoch_root,
        pool_root,
        bitmask_delta,
        h_cut,
        stark_proof,
        REALISTIC_STARK_PROOF_BYTES,
    )
}

/// Aggregated STARK proof verifier bound to explicit `(chain_id, expected_proof_len)` profile.
///
/// Public inputs:
/// `(STARK_VERIFIER_VERSION, chain_id, epoch_id, epoch_root, pool_root, SHA256(bitmask_delta), h_cut)`.
/// Enforces ONE unique canonical byte length (`stark_proof.len() == expected_proof_len`) and exact
/// deterministic filler bytes so one statement has at most ONE valid witness serialization/`wtxid`.
/// Production deployment MUST substitute a real FRI/STARK verifier.
#[allow(clippy::too_many_arguments)]
pub fn verify_pool_stark_proof_for_chain(
    chain_id: &Hash32,
    epoch_id: u32,
    epoch_root: &Hash32,
    pool_root: &Hash32,
    bitmask_delta: &[u8],
    h_cut: u32,
    stark_proof: &[u8],
    expected_proof_len: usize,
) -> bool {
    if expected_proof_len < 32
        || expected_proof_len > MAX_SIM_STARK_PROOF_BYTES
        || stark_proof.len() != expected_proof_len
    {
        return false;
    }
    let h_delta = sha256_bytes(bitmask_delta);
    let expected_tag = compute_pool_stark_tag(
        chain_id,
        epoch_id,
        epoch_root,
        pool_root,
        &h_delta,
        h_cut,
    );
    if stark_proof[..32] != expected_tag {
        return false;
    }
    // Enforce canonical encoding of the simulated FRI filler so trailing garbage cannot pass.
    let mut fill = expected_tag;
    let mut pos = 32;
    while pos < stark_proof.len() {
        fill = sha256_bytes(&fill);
        let take = (stark_proof.len() - pos).min(32);
        if stark_proof[pos..pos + take] != fill[..take] {
            return false;
        }
        pos += take;
    }
    true
}

fn build_sim_stark_proof(tag: Hash32, stark_size_bytes: usize) -> Result<Vec<u8>, PoolError> {
    if stark_size_bytes < 32 || stark_size_bytes > MAX_SIM_STARK_PROOF_BYTES {
        return Err(PoolError::InvalidOperatorFunding(
            "stark_size_bytes must be within 32..=MAX_SIM_STARK_PROOF_BYTES",
        ));
    }
    let mut stark_proof = vec![0u8; stark_size_bytes];
    stark_proof[..32].copy_from_slice(&tag);
    let mut fill = tag;
    let mut pos = 32;
    while pos < stark_size_bytes {
        fill = sha256_bytes(&fill);
        let take = (stark_size_bytes - pos).min(32);
        stark_proof[pos..pos + take].copy_from_slice(&fill[..take]);
        pos += take;
    }
    Ok(stark_proof)
}

fn compute_pool_stark_tag(
    chain_id: &Hash32,
    epoch_id: u32,
    epoch_root: &Hash32,
    pool_root: &Hash32,
    h_delta: &Hash32,
    h_cut: u32,
) -> Hash32 {
    let mut buf = Vec::with_capacity(4 + 32 + 4 + 32 * 3 + 4);
    buf.extend_from_slice(&STARK_VERIFIER_VERSION.to_le_bytes());
    buf.extend_from_slice(chain_id);
    buf.extend_from_slice(&epoch_id.to_le_bytes());
    buf.extend_from_slice(epoch_root);
    buf.extend_from_slice(pool_root);
    buf.extend_from_slice(h_delta);
    buf.extend_from_slice(&h_cut.to_le_bytes());
    tagged_hash("QuantumPortal/sim-pool-stark-tag-v2", &buf)
}

fn sha256_bytes(data: &[u8]) -> Hash32 {
    let d = Sha256::digest(data);
    let mut out = [0u8; 32];
    out.copy_from_slice(&d);
    out
}

/// Trustless Signing Pool Coordinator (runs Rounds 1 & 3; NEVER sees `Tx_portal` or legacy sigs).
/// Uses a frozen 28-level canonical Sparse Merkle Tree (`R_pool`) keyed by `epoch_index`.
/// Session domain fields (`chain_id`, `epoch_id`, `epoch_root`, `epoch_size`, `h_cut`) are immutable.
pub struct PoolCoordinator {
    chain_id: Hash32,
    epoch_id: u32,
    epoch_root: Hash32,
    epoch_size: u32,
    h_cut: u32,
    /// Round-1 entries keyed by `epoch_index` -> `(outpoint, wots_pk_hash)`.
    round1_entries: BTreeMap<u32, (OutPoint, Hash32)>,
    /// Frozen Round-1 28-level Sparse Merkle Tree (`R_pool`).
    pool_tree: Option<SparseMerkleTree>,
    /// Verified Round-2 client proofs (dropouts simply absent here).
    round2_proofs: BTreeMap<u32, ClientProof>,
}

impl PoolCoordinator {
    pub fn new(epoch: &EpochSnapshot, h_cut: u32) -> Self {
        Self::new_for_chain(default_chain_id(), epoch, h_cut)
    }

    pub fn new_for_chain(chain_id: Hash32, epoch: &EpochSnapshot, h_cut: u32) -> Self {
        Self {
            chain_id,
            epoch_id: epoch.epoch_id,
            epoch_root: epoch.root,
            epoch_size: epoch.len() as u32,
            h_cut,
            round1_entries: BTreeMap::new(),
            pool_tree: None,
            round2_proofs: BTreeMap::new(),
        }
    }

    pub fn chain_id(&self) -> Hash32 {
        self.chain_id
    }

    pub fn epoch_id(&self) -> u32 {
        self.epoch_id
    }

    pub fn epoch_root(&self) -> Hash32 {
        self.epoch_root
    }

    pub fn epoch_size(&self) -> u32 {
        self.epoch_size
    }

    pub fn h_cut(&self) -> u32 {
        self.h_cut
    }

    /// Round 1: Accept an unsigned `(epoch_index, outpoint, wots_pk_hash)` submission while open.
    pub fn submit_round1(
        &mut self,
        epoch_index: u32,
        outpoint: OutPoint,
        wots_pk_hash: Hash32,
    ) -> Result<(), PoolError> {
        if self.pool_tree.is_some() {
            return Err(PoolError::Round1AlreadyClosed);
        }
        if epoch_index >= self.epoch_size || epoch_index >= SMT_MAX_LEAVES {
            return Err(PoolError::InvalidEpochIndex);
        }
        if wots_pk_hash == pool_anchor_marker_hash() {
            return Err(PoolError::ReservedMarkerWotsHash);
        }
        if self.round1_entries.contains_key(&epoch_index) {
            return Err(PoolError::DuplicateRound1Submission);
        }
        self.round1_entries
            .insert(epoch_index, (outpoint, wots_pk_hash));
        Ok(())
    }

    /// Close Round 1 irreversibly: freeze the 28-level SMT `R_pool` and return
    /// `(R_pool, map[epoch_index -> SmtProof])`.
    pub fn finalize_round1(&mut self) -> Result<(Hash32, BTreeMap<u32, SmtProof>), PoolError> {
        let root = self.finalize_round1_root()?;
        let mut proofs = BTreeMap::new();
        for &epoch_index in self.round1_entries.keys() {
            if let Some(p) = self.round1_proof(epoch_index) {
                proofs.insert(epoch_index, p);
            }
        }
        Ok((root, proofs))
    }

    /// Close Round 1 irreversibly without eagerly materializing all proofs (`O(k * 28)` memory);
    /// callers can then fetch individual proofs on demand via `round1_proof(epoch_index)`.
    pub fn finalize_round1_root(&mut self) -> Result<Hash32, PoolError> {
        if self.pool_tree.is_some() {
            return Err(PoolError::Round1AlreadyClosed);
        }
        if self.round1_entries.is_empty() {
            return Err(PoolError::EmptyPool);
        }
        let mut smt_leaves = BTreeMap::new();
        for (&epoch_index, &(outpoint, wots_pk_hash)) in &self.round1_entries {
            smt_leaves.insert(epoch_index, pool_smt_leaf(epoch_index, &outpoint, &wots_pk_hash));
        }
        let tree = SparseMerkleTree::from_entries(&smt_leaves)
            .map_err(|_| PoolError::InvalidEpochIndex)?;
        let root = tree.root();
        self.pool_tree = Some(tree);
        Ok(root)
    }

    /// Generate a participant's 28-level SMT inclusion proof on demand (`O(28)` lookups).
    pub fn round1_proof(&self, epoch_index: u32) -> Option<SmtProof> {
        self.pool_tree.as_ref()?.proof(epoch_index)
    }

    pub fn pool_root(&self) -> Option<Hash32> {
        self.pool_tree.as_ref().map(|t| t.root())
    }

    /// Round 2: Accept a client's ZK proof (no `Tx_portal`, no legacy sig, no pubkey!).
    /// Dropouts simply never call this; they are excluded from `bitmask_delta` without altering
    /// `R_pool` or forcing any other participant to re-sign.
    pub fn submit_round2(&mut self, proof: ClientProof) -> Result<(), PoolError> {
        let Some(tree) = &self.pool_tree else {
            return Err(PoolError::Round1NotFinalized);
        };
        let root = tree.root();
        let Some(&(expected_op, expected_wots)) = self.round1_entries.get(&proof.epoch_index)
        else {
            return Err(PoolError::ClientProofMismatch);
        };
        if proof.chain_id != self.chain_id
            || proof.epoch_id != self.epoch_id
            || proof.outpoint != expected_op
            || proof.wots_pk_hash != expected_wots
            || proof.pool_root != root
            || proof.h_cut != self.h_cut
            || !proof.verify_statement_for_chain(&self.chain_id, &self.epoch_root)
        {
            return Err(PoolError::ClientProofMismatch);
        }
        self.round2_proofs.insert(proof.epoch_index, proof);
        Ok(())
    }

    pub fn round1_count(&self) -> usize {
        self.round1_entries.len()
    }

    pub fn round2_count(&self) -> usize {
        self.round2_proofs.len()
    }

    /// Round 3: Aggregate all verified Round-2 proofs into ONE soft-fork Pool Anchor transaction.
    ///
    /// - Input 0 spends a pre-funded 0-sat `OP_2 <POOL_ANCHOR_MARKER>` carrier UTXO.
    /// - Input 1 spends a regular legacy fee UTXO belonging to the pool operator.
    /// - Output 0 returns change to the pool operator.
    #[allow(clippy::too_many_arguments)]
    pub fn finalize_anchor_tx(
        &self,
        carrier_outpoint: OutPoint,
        carrier_value: u64,
        fee_outpoint: OutPoint,
        fee_utxo: &TxOutput,
        operator_key: &LegacyKeyPair,
        operator_change_spk: ScriptPubKey,
        miner_fee: u64,
        stark_size_bytes: usize,
    ) -> Result<(Transaction, Hash32, Vec<u32>), PoolError> {
        let Some(tree) = &self.pool_tree else {
            return Err(PoolError::Round1NotFinalized);
        };
        if self.round2_proofs.is_empty() {
            return Err(PoolError::EmptyPool);
        }
        if carrier_outpoint == fee_outpoint {
            return Err(PoolError::InvalidOperatorFunding(
                "carrier_outpoint and fee_outpoint must be distinct",
            ));
        }
        if carrier_value != 0 {
            return Err(PoolError::InvalidOperatorFunding(
                "pool anchor carrier output must be 0 satoshis",
            ));
        }
        if !fee_utxo.script_pubkey.is_legacy_spendable() {
            return Err(PoolError::InvalidOperatorFunding(
                "operator fee UTXO must be a legacy spendable script",
            ));
        }
        if !operator_key.controls_script(&fee_utxo.script_pubkey) {
            return Err(PoolError::InvalidOperatorFunding(
                "operator_key does not control fee_utxo script_pubkey",
            ));
        }
        if fee_utxo.value > MAX_MONEY || miner_fee > MAX_MONEY {
            return Err(PoolError::InvalidOperatorFunding(
                "operator funding amount exceeds MAX_MONEY",
            ));
        }
        let total_in = carrier_value
            .checked_add(fee_utxo.value)
            .ok_or(PoolError::InvalidOperatorFunding("input value overflow"))?;
        if total_in < miner_fee {
            return Err(PoolError::InvalidOperatorFunding(
                "insufficient pool operator fee balance",
            ));
        }
        let change_val = total_in - miner_fee;
        let pool_root = tree.root();

        // Re-verify that every Round-2 proof matches the frozen session domain and collect sorted indices.
        let mut indices: Vec<u32> = Vec::with_capacity(self.round2_proofs.len());
        for (&idx, proof) in &self.round2_proofs {
            if proof.chain_id != self.chain_id
                || proof.epoch_id != self.epoch_id
                || proof.h_cut != self.h_cut
                || proof.pool_root != pool_root
                || !proof.verify_statement_for_chain(&self.chain_id, &self.epoch_root)
            {
                return Err(PoolError::ClientProofMismatch);
            }
            indices.push(idx);
        }
        let bitmask_delta = encode_indices(&indices, self.epoch_size)
            .map_err(|_| PoolError::InvalidEpochIndex)?;

        let h_delta = sha256_bytes(&bitmask_delta);
        let tag = compute_pool_stark_tag(
            &self.chain_id,
            self.epoch_id,
            &self.epoch_root,
            &pool_root,
            &h_delta,
            self.h_cut,
        );
        let stark_proof = build_sim_stark_proof(tag, stark_size_bytes)?;

        let mut tx = Transaction {
            version: 2,
            inputs: vec![
                TxInput {
                    prevout: carrier_outpoint,
                    script_sig: Vec::new(),
                    sequence: 0xffff_fffe,
                    witness: Witness::PoolAnchor {
                        epoch_id: self.epoch_id,
                        pool_root,
                        bitmask_delta,
                        stark_proof,
                    },
                },
                TxInput {
                    prevout: fee_outpoint,
                    script_sig: Vec::new(),
                    sequence: 0xffff_fffe,
                    witness: Witness::Empty,
                },
            ],
            outputs: vec![TxOutput {
                value: change_val,
                script_pubkey: operator_change_spk,
            }],
            lock_time: 0,
        };

        // Sign Input 1 (pool operator's legacy fee input) and verify the resulting signature!
        let sighash = tx.legacy_sighash(1, fee_utxo);
        operator_key
            .try_sign_legacy_input(&mut tx.inputs[1], fee_utxo, &sighash)
            .map_err(|_| PoolError::InvalidOperatorFunding("failed to sign fee input"))?;
        if !verify_legacy_input(&tx.inputs[1], fee_utxo, &sighash) {
            return Err(PoolError::InvalidOperatorFunding(
                "signed operator fee input failed verification",
            ));
        }

        Ok((tx, pool_root, indices))
    }
}

/// Fallible helper to create a pool anchor carrier funding transaction
/// (normal legacy spend -> 0-sat `OP_2 <POOL_ANCHOR_MARKER>`).
pub fn try_build_carrier_funding_tx(
    funding_outpoint: OutPoint,
    funding_utxo: &TxOutput,
    operator_key: &LegacyKeyPair,
    carrier_value: u64,
    miner_fee: u64,
) -> Result<Transaction, PoolError> {
    if carrier_value != 0 {
        return Err(PoolError::InvalidOperatorFunding(
            "pool anchor carrier output must be 0 satoshis",
        ));
    }
    let spent_total = carrier_value
        .checked_add(miner_fee)
        .ok_or(PoolError::InvalidOperatorFunding("fee overflow"))?;
    if funding_utxo.value < spent_total {
        return Err(PoolError::InvalidOperatorFunding(
            "insufficient operator balance to fund carrier",
        ));
    }
    let change_value = funding_utxo.value - spent_total;
    let mut tx = Transaction {
        version: 2,
        inputs: vec![TxInput {
            prevout: funding_outpoint,
            script_sig: Vec::new(),
            sequence: 0xffff_fffe,
            witness: Witness::Empty,
        }],
        outputs: vec![
            TxOutput {
                value: carrier_value,
                script_pubkey: pool_anchor_marker_script(),
            },
            TxOutput {
                value: change_value,
                script_pubkey: funding_utxo.script_pubkey.clone(),
            },
        ],
        lock_time: 0,
    };
    let sighash = tx.legacy_sighash(0, funding_utxo);
    operator_key
        .try_sign_legacy_input(&mut tx.inputs[0], funding_utxo, &sighash)
        .map_err(|_| PoolError::InvalidOperatorFunding("invalid operator funding script"))?;
    Ok(tx)
}

/// Convenience wrapper for tests.
pub fn build_carrier_funding_tx(
    funding_outpoint: OutPoint,
    funding_utxo: &TxOutput,
    operator_key: &LegacyKeyPair,
    carrier_value: u64,
    miner_fee: u64,
) -> Transaction {
    try_build_carrier_funding_tx(
        funding_outpoint,
        funding_utxo,
        operator_key,
        carrier_value,
        miner_fee,
    )
    .expect("valid carrier funding parameters")
}

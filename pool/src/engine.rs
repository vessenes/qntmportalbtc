//! Thread-safe Quantum Portal Signing Pool Coordinator Engine.
//!
//! Manages the full 3-phase lifecycle (`OpenRound1 -> OpenRound2 -> Finalized`) with:
//! - Anti-spam admission control (`AdmissionGate`: Hashcash PoW and/or bound Lightning preimages)
//! - Live Epoch UTXO filtering (dust check, spent check, First-Pool-Wins already-bound check)
//! - Canonical 28-level Sparse Merkle Tree `R_pool` with on-demand `O(28)` proof generation
//! - Dropout-tolerant Round-2 STARK aggregation & weight-bounded anchor construction
//! - Atomic JSON public archive export (unsigned Round-1 leaves + witness-aware anchor metadata)

use std::collections::{BTreeMap, HashMap};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::{Arc, RwLock, RwLockReadGuard, RwLockWriteGuard};

use qntmportal_sim::consensus::{ChainState, PoolId, MAX_BLOCK_DECODED_ANCHOR_INDICES};
use qntmportal_sim::crypto::{pool_anchor_marker_hash, tagged_hash, LegacyKeyPair};
use qntmportal_sim::merkle::{pool_smt_leaf, SparseMerkleTree};
use qntmportal_sim::pool::{
    default_chain_id, ClientProof, EpochSnapshot, PoolCoordinator, MAX_SIM_STARK_PROOF_BYTES,
};
use qntmportal_sim::types::{
    Hash32, OutPoint, ScriptPubKey, Transaction, TxOutput, Witness, BLOCK_HEADER_WEIGHT,
    LOCKTIME_THRESHOLD, MAX_BLOCK_WEIGHT, MAX_MONEY,
};
use serde::{Deserialize, Serialize};

use crate::admission::{AdmissionError, AdmissionGate, AdmissionPolicy, InvoiceBinding};
use crate::wire::{
    CloseRound1Response, EpochProofResponse, FinalizeResultResponse, PoolInfoResponse, PoolPhase,
    Round1ProofResponse, Round1Request, Round1Response, Round2Request, Round2Response,
    WireMerkleProof, WireSmtProof, decode_hash32, decode_outpoint,
};

/// Maximum surviving indices expanded inline in `FinalizeResultResponse::committed_indices`.
/// Larger pools set `committed_indices_truncated = true` and clients decode the lossless compact
/// `bitmask_delta_hex` (~150 KB for 1M+ UTXOs) so JSON responses never exceed client size caps.
pub const MAX_INLINE_RESULT_INDICES: usize = 50_000;

/// Pluggable view into the live Bitcoin UTXO set (allows swapping `ChainState` for `bitcoind` RPC).
///
/// Implementors querying live RPC SHOULD override `utxo_status` to return an atomic point-in-time
/// `(unspent, first_pool_id)` view at one chain tip; consensus still authoritatively skips spent
/// or previously bound UTXOs if the chain advances before anchor confirmation.
pub trait ChainView: Send + Sync {
    fn is_utxo_unspent(&self, op: &OutPoint) -> bool;
    fn first_pool_id(&self, op: &OutPoint) -> Option<PoolId>;

    /// Atomic point-in-time UTXO lookup: `None` if spent/missing, `Some(first_pool_id)` if live.
    fn utxo_status(&self, op: &OutPoint) -> Option<Option<PoolId>> {
        if !self.is_utxo_unspent(op) {
            None
        } else {
            Some(self.first_pool_id(op))
        }
    }
}

/// Snapshot-backed `ChainView` extracted directly from a `qntmportal_sim::consensus::ChainState`.
#[derive(Clone, Debug)]
pub struct SnapshotChainView {
    live_utxos: HashMap<OutPoint, Option<PoolId>>,
}

impl SnapshotChainView {
    pub fn from_chain_state(state: &ChainState) -> Self {
        let live_utxos = state
            .utxos
            .iter()
            .map(|(op, entry)| (*op, entry.first_pool_id()))
            .collect();
        Self { live_utxos }
    }
}

impl ChainView for SnapshotChainView {
    fn is_utxo_unspent(&self, op: &OutPoint) -> bool {
        self.live_utxos.contains_key(op)
    }

    fn first_pool_id(&self, op: &OutPoint) -> Option<PoolId> {
        self.live_utxos.get(op).copied().flatten()
    }

    fn utxo_status(&self, op: &OutPoint) -> Option<Option<PoolId>> {
        self.live_utxos.get(op).copied()
    }
}

/// Conservative block-framing headroom (80-byte header = 320 WU, tx-count varint = 4 WU,
/// plus 4,000 WU reserved for coinbase tx) required when verifying that a finalized anchor
/// transaction can actually fit inside a consensus-valid 4,000,000-WU block.
pub const MIN_ANCHOR_BLOCK_OVERHEAD_WEIGHT: usize = BLOCK_HEADER_WEIGHT + 4 + 4_000;

/// Pool configuration parameters.
#[derive(Clone, Debug)]
pub struct PoolConfig {
    pub session_label: String,
    pub chain_id: Hash32,
    pub h_cut: u32,
    pub min_utxo_sats: u64,
    pub max_participants: usize,
    pub auto_close_round1_at_capacity: bool,
    pub admission_policy: AdmissionPolicy,
    pub stark_size_bytes: usize,
}

impl PoolConfig {
    pub fn default_chain_id() -> Hash32 {
        default_chain_id()
    }
}

/// Operator UTXOs and key used to fund and sign the single on-chain soft-fork `PoolAnchor` tx.
#[derive(Clone)]
pub struct OperatorFunding {
    pub carrier_outpoint: OutPoint,
    pub carrier_value: u64,
    pub fee_outpoint: OutPoint,
    pub fee_utxo: TxOutput,
    pub operator_key: LegacyKeyPair,
    pub operator_change_spk: ScriptPubKey,
    pub miner_fee: u64,
}

/// Publicly archivable pool record (contains ONLY unsigned Round-1 leaves and finalized metadata;
/// never holds any user's `Tx_portal`, legacy signature, or private key).
///
/// NOTE: Publishing `round1_leaves` discloses which UTXOs attempted Round-1 enrollment (including
/// dropouts). Any participant can call `reconstruct_smt()` to rebuild `R_pool` and regenerate
/// their 28-level `SmtProof` independently of the operator.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PoolArchive {
    pub session_id: String,
    pub epoch_id: u32,
    pub epoch_root: String,
    pub pool_root: String,
    pub anchor_txid: String,
    pub anchor_wtxid: String,
    pub anchor_vbytes: usize,
    pub round1_leaves: Vec<ArchivedLeaf>,
    pub survived_indices: Vec<u32>,
}

impl PoolArchive {
    /// Independently reconstruct the 28-level SMT `R_pool` from the archived Round-1 leaves and
    /// verify that its root matches `self.pool_root`!
    pub fn reconstruct_smt(&self) -> Result<SparseMerkleTree, String> {
        let expected_root = decode_hash32(&self.pool_root)?;
        let mut entries = BTreeMap::new();
        for leaf in &self.round1_leaves {
            let op = decode_outpoint(&leaf.txid, leaf.vout)?;
            let wpk = decode_hash32(&leaf.wots_pk_hash)?;
            if entries
                .insert(leaf.epoch_index, pool_smt_leaf(leaf.epoch_index, &op, &wpk))
                .is_some()
            {
                return Err(format!("duplicate epoch_index {} in archive", leaf.epoch_index));
            }
        }
        let smt = SparseMerkleTree::from_entries(&entries).map_err(|e| e.to_string())?;
        if smt.root() != expected_root {
            return Err("reconstructed SMT root does not match archived pool_root".into());
        }
        Ok(smt)
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ArchivedLeaf {
    pub epoch_index: u32,
    pub txid: String,
    pub vout: u32,
    pub wots_pk_hash: String,
}

#[derive(Clone, Debug)]
pub struct FinalizedPoolArtifact {
    pub anchor_tx: Transaction,
    pub pool_root: Hash32,
    pub committed_indices: Vec<u32>,
    pub response: FinalizeResultResponse,
    /// Pre-serialized immutable JSON response cached at finalization for O(1) public serving.
    pub response_json: Arc<Vec<u8>>,
    pub archive: PoolArchive,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EngineError {
    InvalidConfiguration(String),
    BadRequest(String),
    WrongPhase { expected: PoolPhase, got: PoolPhase },
    PoolAtCapacity { max: usize },
    AdmissionDenied(AdmissionError),
    UnknownEpochIndex(u32),
    OutpointMismatch,
    BelowDustThreshold { amount: u64, min_sats: u64 },
    UtxoNotUnspent,
    AlreadyCommittedInEarlierPool { first_pool_id: PoolId },
    DuplicateParticipant(u32),
    NotAdmittedInRound1(u32),
    InvalidClientProof(String),
    EmptyRound1,
    EmptyRound2,
    AnchorExceedsBlockWeight { weight: usize, max: usize },
    AnchorExceedsIndexBudget { count: usize, max: usize },
    SessionUnhealthy(&'static str),
}

impl EngineError {
    pub fn http_status(&self) -> (u16, &'static str) {
        match self {
            EngineError::WrongPhase { .. } | EngineError::PoolAtCapacity { .. } => {
                (409, "Conflict")
            }
            EngineError::AdmissionDenied(_) => (402, "Payment Required"),
            EngineError::UnknownEpochIndex(_) | EngineError::NotAdmittedInRound1(_) => {
                (404, "Not Found")
            }
            EngineError::SessionUnhealthy(_) => (500, "Internal Server Error"),
            _ => (400, "Bad Request"),
        }
    }
}

impl std::fmt::Display for EngineError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:?}", self)
    }
}

impl std::error::Error for EngineError {}

struct PoolSession {
    session_id: Hash32,
    config: PoolConfig,
    epoch: EpochSnapshot,
    chain_view: Arc<dyn ChainView>,
    admission: AdmissionGate,
    coordinator: PoolCoordinator,
    phase: PoolPhase,
    /// Ordered unsigned Round-1 leaves for archiving (`epoch_index -> (outpoint, wots_pk_hash)`).
    admitted_leaves: BTreeMap<u32, (OutPoint, Hash32)>,
    /// Populated once Round 1 closes (`phase != OpenRound1`).
    pool_root: Option<Hash32>,
    /// Operator funding used once on `finalize()`.
    operator_funding: OperatorFunding,
    /// Populated once Round 3 finalizes (`phase == Finalized`).
    finalized: Option<FinalizedPoolArtifact>,
}

/// Thread-safe handle to a running Quantum Portal Signing Pool session.
#[derive(Clone)]
pub struct PoolEngine {
    inner: Arc<RwLock<PoolSession>>,
}

/// Fail-closed 32-byte OS CSPRNG read from `/dev/urandom` (NO weak clock/PID fallback).
/// Propagates any OS entropy failure so admin tokens and session nonces never silently degrade.
pub fn try_random_bytes_32() -> std::io::Result<Hash32> {
    use std::io::Read;
    let mut buf = [0u8; 32];
    let mut f = std::fs::File::open("/dev/urandom")?;
    f.read_exact(&mut buf)?;
    Ok(buf)
}

/// Convenience helper for tests/callers expecting kernel entropy availability.
pub fn random_bytes_32() -> Hash32 {
    try_random_bytes_32().expect("OS CSPRNG (/dev/urandom) unavailable")
}

struct TempFileCleanupGuard {
    path: Option<PathBuf>,
}

impl TempFileCleanupGuard {
    fn new(path: PathBuf) -> Self {
        Self { path: Some(path) }
    }

    fn disarm(&mut self) {
        self.path = None;
    }
}

impl Drop for TempFileCleanupGuard {
    fn drop(&mut self) {
        if let Some(p) = self.path.take() {
            let _ = std::fs::remove_file(p);
        }
    }
}

impl PoolEngine {
    fn read_session(&self) -> Result<RwLockReadGuard<'_, PoolSession>, EngineError> {
        self.inner
            .read()
            .map_err(|_| EngineError::SessionUnhealthy("pool session lock poisoned"))
    }

    fn write_session(&self) -> Result<RwLockWriteGuard<'_, PoolSession>, EngineError> {
        self.inner
            .write()
            .map_err(|_| EngineError::SessionUnhealthy("pool session lock poisoned"))
    }

    /// Fallibly construct and validate a `PoolEngine`.
    pub fn try_new(
        config: PoolConfig,
        epoch: EpochSnapshot,
        chain_view: Arc<dyn ChainView>,
        operator_funding: OperatorFunding,
    ) -> Result<Self, EngineError> {
        if config.max_participants == 0 {
            return Err(EngineError::InvalidConfiguration(
                "max_participants must be > 0".into(),
            ));
        }
        if config.h_cut == 0 || config.h_cut >= LOCKTIME_THRESHOLD {
            return Err(EngineError::InvalidConfiguration(
                "h_cut must be within 1..LOCKTIME_THRESHOLD (500_000_000)".into(),
            ));
        }
        if config.stark_size_bytes < 32 || config.stark_size_bytes > MAX_SIM_STARK_PROOF_BYTES {
            return Err(EngineError::InvalidConfiguration(
                "stark_size_bytes must be within 32..=MAX_SIM_STARK_PROOF_BYTES".into(),
            ));
        }
        if operator_funding.carrier_outpoint == operator_funding.fee_outpoint {
            return Err(EngineError::InvalidConfiguration(
                "carrier_outpoint and fee_outpoint must be distinct".into(),
            ));
        }
        if operator_funding.carrier_value != 0 {
            return Err(EngineError::InvalidConfiguration(
                "carrier_value must be 0 satoshis".into(),
            ));
        }
        if !operator_funding.fee_utxo.script_pubkey.is_legacy_spendable() {
            return Err(EngineError::InvalidConfiguration(
                "fee_utxo must be a legacy spendable script".into(),
            ));
        }
        if !operator_funding
            .operator_key
            .controls_script(&operator_funding.fee_utxo.script_pubkey)
        {
            return Err(EngineError::InvalidConfiguration(
                "operator_key does not control fee_utxo script_pubkey".into(),
            ));
        }
        if operator_funding.fee_utxo.value > MAX_MONEY
            || operator_funding.miner_fee > MAX_MONEY
            || operator_funding.fee_utxo.value < operator_funding.miner_fee
        {
            return Err(EngineError::InvalidConfiguration(
                "operator fee UTXO cannot cover miner_fee or exceeds MAX_MONEY".into(),
            ));
        }

        // Mix fresh OS-CSPRNG per-session nonce so Hashcash PoW cannot be precomputed across restarts.
        let session_nonce = try_random_bytes_32().map_err(|e| {
            EngineError::InvalidConfiguration(format!("OS CSPRNG unavailable: {}", e))
        })?;
        let mut sid_buf = Vec::new();
        sid_buf.extend_from_slice(&config.chain_id);
        sid_buf.extend_from_slice(config.session_label.as_bytes());
        sid_buf.extend_from_slice(&epoch.epoch_id.to_le_bytes());
        sid_buf.extend_from_slice(&epoch.root);
        sid_buf.extend_from_slice(&config.h_cut.to_le_bytes());
        sid_buf.extend_from_slice(&session_nonce);
        let session_id = tagged_hash("QuantumPortal/pool-session-id-v1", &sid_buf);

        let admission = AdmissionGate::new(session_id, config.admission_policy.clone());
        let coordinator = PoolCoordinator::new_for_chain(config.chain_id, &epoch, config.h_cut);

        let session = PoolSession {
            session_id,
            config,
            epoch,
            chain_view,
            admission,
            coordinator,
            phase: PoolPhase::OpenRound1,
            admitted_leaves: BTreeMap::new(),
            pool_root: None,
            operator_funding,
            finalized: None,
        };
        Ok(Self {
            inner: Arc::new(RwLock::new(session)),
        })
    }

    /// Convenience constructor (panics on invalid operator configuration).
    pub fn new(
        config: PoolConfig,
        epoch: EpochSnapshot,
        chain_view: Arc<dyn ChainView>,
        operator_funding: OperatorFunding,
    ) -> Self {
        Self::try_new(config, epoch, chain_view, operator_funding)
            .expect("valid PoolConfig and OperatorFunding")
    }

    pub fn session_id(&self) -> Hash32 {
        self.inner.read().unwrap().session_id
    }

    /// Register a Lightning invoice `payment_hash = SHA256(preimage)` for paid admission,
    /// optionally bound to a specific `(outpoint, wots_pk_hash)`.
    /// Returns `false` if this `payment_hash` was already consumed.
    pub fn register_lightning_invoice(
        &self,
        payment_hash: Hash32,
        binding: Option<InvoiceBinding>,
    ) -> bool {
        let Ok(mut s) = self.write_session() else {
            return false;
        };
        s.admission.register_invoice(payment_hash, binding)
    }

    pub fn try_info(&self) -> Result<PoolInfoResponse, EngineError> {
        let s = self.read_session()?;
        Ok(PoolInfoResponse {
            session_id: hex::encode(s.session_id),
            chain_id: hex::encode(s.config.chain_id),
            phase: s.phase,
            epoch_id: s.epoch.epoch_id,
            epoch_root: hex::encode(s.epoch.root),
            epoch_size: s.epoch.len() as u32,
            h_cut: s.config.h_cut,
            min_utxo_sats: s.config.min_utxo_sats,
            max_participants: s.config.max_participants,
            admission_policy: s.admission.policy.clone(),
            pow_difficulty_bits: s.admission.pow_difficulty_bits(),
            round1_count: s.coordinator.round1_count(),
            round2_count: s.coordinator.round2_count(),
            pool_root: s.pool_root.map(hex::encode),
        })
    }

    pub fn info(&self) -> PoolInfoResponse {
        self.try_info().expect("pool session healthy")
    }

    /// Serve a UTXO's Epoch Merkle proof so lightweight wallets can verify inclusion against `U_epoch`.
    pub fn epoch_proof(&self, epoch_index: u32) -> Result<EpochProofResponse, EngineError> {
        let s = self.read_session()?;
        let rec = s
            .epoch
            .entries
            .get(epoch_index as usize)
            .ok_or(EngineError::UnknownEpochIndex(epoch_index))?;
        let proof = s
            .epoch
            .merkle_proof(epoch_index)
            .ok_or(EngineError::UnknownEpochIndex(epoch_index))?;
        Ok(EpochProofResponse {
            epoch_id: s.epoch.epoch_id,
            epoch_index,
            epoch_root: hex::encode(s.epoch.root),
            txid: hex::encode(rec.outpoint.txid),
            vout: rec.outpoint.vout,
            amount_sats: rec.output.value,
            merkle_proof: WireMerkleProof::from(&proof),
        })
    }

    /// Round 1: Admit an unsigned `(epoch_index, outpoint, wots_pk_hash)` after checking
    /// phase, capacity, Epoch membership, dust threshold, live UTXO status, First-Pool-Wins
    /// unbound status, and anti-spam admission ticket!
    pub fn submit_round1(&self, req: &Round1Request) -> Result<Round1Response, EngineError> {
        let outpoint = decode_outpoint(&req.txid, req.vout).map_err(EngineError::BadRequest)?;
        let wots_pk_hash = decode_hash32(&req.wots_pk_hash).map_err(EngineError::BadRequest)?;
        if wots_pk_hash == pool_anchor_marker_hash() {
            return Err(EngineError::BadRequest(
                "wots_pk_hash cannot equal reserved POOL_ANCHOR_MARKER hash".into(),
            ));
        }

        // Perform pluggable ChainView lookup outside the write lock to avoid stalling concurrent readers!
        let (chain_view, expected_epoch_outpoint, amount, min_sats) = {
            let s = self.read_session()?;
            if s.phase != PoolPhase::OpenRound1 {
                return Err(EngineError::WrongPhase {
                    expected: PoolPhase::OpenRound1,
                    got: s.phase,
                });
            }
            let rec = s
                .epoch
                .entries
                .get(req.epoch_index as usize)
                .ok_or(EngineError::UnknownEpochIndex(req.epoch_index))?;
            (
                Arc::clone(&s.chain_view),
                rec.outpoint,
                rec.output.value,
                s.config.min_utxo_sats,
            )
        };
        if expected_epoch_outpoint != outpoint {
            return Err(EngineError::OutpointMismatch);
        }
        if amount < min_sats {
            return Err(EngineError::BelowDustThreshold { amount, min_sats });
        }
        match chain_view.utxo_status(&outpoint) {
            None => return Err(EngineError::UtxoNotUnspent),
            Some(Some(pid)) => {
                return Err(EngineError::AlreadyCommittedInEarlierPool { first_pool_id: pid });
            }
            Some(None) => {}
        }

        // Acquire write lock strictly for atomic admission + state update.
        let mut s = self.write_session()?;
        if s.phase != PoolPhase::OpenRound1 {
            return Err(EngineError::WrongPhase {
                expected: PoolPhase::OpenRound1,
                got: s.phase,
            });
        }
        if s.coordinator.round1_count() >= s.config.max_participants {
            return Err(EngineError::PoolAtCapacity {
                max: s.config.max_participants,
            });
        }
        if s.admitted_leaves.contains_key(&req.epoch_index) {
            return Err(EngineError::DuplicateParticipant(req.epoch_index));
        }

        // Verify and consume anti-spam ticket (Hashcash PoW or Lightning preimage).
        s.admission
            .verify_and_consume(&outpoint, &wots_pk_hash, &req.ticket)
            .map_err(EngineError::AdmissionDenied)?;

        s.coordinator
            .submit_round1(req.epoch_index, outpoint, wots_pk_hash)
            .map_err(|_| EngineError::DuplicateParticipant(req.epoch_index))?;
        s.admitted_leaves
            .insert(req.epoch_index, (outpoint, wots_pk_hash));

        // Optional auto-close when capacity is reached.
        if s.config.auto_close_round1_at_capacity
            && s.coordinator.round1_count() >= s.config.max_participants
        {
            Self::close_round1_locked(&mut s)?;
        }

        Ok(Round1Response {
            accepted: true,
            epoch_index: req.epoch_index,
            round1_count: s.coordinator.round1_count(),
            phase: s.phase,
        })
    }

    /// Close Round 1, freeze the 28-level SMT `R_pool`, and transition to `OpenRound2`.
    pub fn close_round1(&self) -> Result<CloseRound1Response, EngineError> {
        let mut s = self.write_session()?;
        Self::close_round1_locked(&mut s)
    }

    fn close_round1_locked(s: &mut PoolSession) -> Result<CloseRound1Response, EngineError> {
        if s.phase != PoolPhase::OpenRound1 {
            return Err(EngineError::WrongPhase {
                expected: PoolPhase::OpenRound1,
                got: s.phase,
            });
        }
        let root = s
            .coordinator
            .finalize_round1_root()
            .map_err(|_| EngineError::EmptyRound1)?;
        s.pool_root = Some(root);
        s.phase = PoolPhase::OpenRound2;
        Ok(CloseRound1Response {
            phase: s.phase,
            pool_root: hex::encode(root),
            round1_count: s.coordinator.round1_count(),
        })
    }

    /// Return a participant's 28-level SMT inclusion proof into `R_pool` (generated on demand in `O(28)`).
    pub fn round1_proof(&self, epoch_index: u32) -> Result<Round1ProofResponse, EngineError> {
        let s = self.read_session()?;
        let Some(root) = s.pool_root else {
            return Err(EngineError::WrongPhase {
                expected: PoolPhase::OpenRound2,
                got: s.phase,
            });
        };
        let proof = s
            .coordinator
            .round1_proof(epoch_index)
            .ok_or(EngineError::NotAdmittedInRound1(epoch_index))?;
        Ok(Round1ProofResponse {
            epoch_index,
            pool_root: hex::encode(root),
            smt_proof: WireSmtProof::from(&proof),
        })
    }

    /// Round 2: Verify and accept a client's ZK proof (zero `Tx_portal` or legacy sig on the wire!).
    pub fn submit_round2(&self, req: &Round2Request) -> Result<Round2Response, EngineError> {
        let outpoint = decode_outpoint(&req.txid, req.vout).map_err(EngineError::BadRequest)?;
        let wots_pk_hash = decode_hash32(&req.wots_pk_hash).map_err(EngineError::BadRequest)?;
        let pool_root = decode_hash32(&req.pool_root).map_err(EngineError::BadRequest)?;
        let attestation =
            decode_hash32(&req.stark_attestation).map_err(EngineError::BadRequest)?;

        let mut s = self.write_session()?;
        if s.phase != PoolPhase::OpenRound2 {
            return Err(EngineError::WrongPhase {
                expected: PoolPhase::OpenRound2,
                got: s.phase,
            });
        }
        let proof = ClientProof::from_wire_for_chain(
            s.coordinator.chain_id(),
            req.epoch_id,
            req.epoch_index,
            outpoint,
            wots_pk_hash,
            pool_root,
            req.h_cut,
            attestation,
        );
        s.coordinator
            .submit_round2(proof)
            .map_err(|e| EngineError::InvalidClientProof(format!("{:?}", e)))?;

        Ok(Round2Response {
            accepted: true,
            epoch_index: req.epoch_index,
            round2_count: s.coordinator.round2_count(),
        })
    }

    /// Round 3: Close Round 2, omit dropouts, Golomb-Rice encode `bitmask_delta`, aggregate
    /// STARK proof, enforce block weight cap, and construct the signed soft-fork `PoolAnchor` tx.
    pub fn finalize(&self) -> Result<FinalizedPoolArtifact, EngineError> {
        let mut s = self.write_session()?;
        if s.phase != PoolPhase::OpenRound2 {
            return Err(EngineError::WrongPhase {
                expected: PoolPhase::OpenRound2,
                got: s.phase,
            });
        }
        let f = &s.operator_funding;
        let (anchor_tx, pool_root, committed_indices) = s
            .coordinator
            .finalize_anchor_tx(
                f.carrier_outpoint,
                f.carrier_value,
                f.fee_outpoint,
                &f.fee_utxo,
                &f.operator_key,
                f.operator_change_spk.clone(),
                f.miner_fee,
                s.config.stark_size_bytes,
            )
            .map_err(|e| match e {
                qntmportal_sim::pool::PoolError::EmptyPool => EngineError::EmptyRound2,
                other => EngineError::InvalidConfiguration(format!("{:?}", other)),
            })?;

        if committed_indices.len() > MAX_BLOCK_DECODED_ANCHOR_INDICES {
            return Err(EngineError::AnchorExceedsIndexBudget {
                count: committed_indices.len(),
                max: MAX_BLOCK_DECODED_ANCHOR_INDICES,
            });
        }

        let anchor_weight = anchor_tx.weight();
        let max_anchor_weight = MAX_BLOCK_WEIGHT.saturating_sub(MIN_ANCHOR_BLOCK_OVERHEAD_WEIGHT);
        if anchor_weight > max_anchor_weight {
            return Err(EngineError::AnchorExceedsBlockWeight {
                weight: anchor_weight,
                max: max_anchor_weight,
            });
        }

        let (bitmask_delta_bytes, bitmask_delta_hex, stark_proof_bytes) =
            match anchor_tx.inputs.first().map(|i| &i.witness) {
                Some(Witness::PoolAnchor {
                    bitmask_delta,
                    stark_proof,
                    ..
                }) => (
                    bitmask_delta.len(),
                    hex::encode(bitmask_delta),
                    stark_proof.len(),
                ),
                _ => {
                    return Err(EngineError::SessionUnhealthy(
                        "internal error: anchor tx missing PoolAnchor witness",
                    ))
                }
            };

        let round1_admitted = s.coordinator.round1_count();
        let round2_survived = committed_indices.len();
        let round2_dropouts = round1_admitted - round2_survived;
        let anchor_txid = hex::encode(anchor_tx.txid());
        let anchor_wtxid = hex::encode(anchor_tx.wtxid());
        let anchor_vbytes = anchor_tx.vsize();

        let (inline_indices, committed_indices_truncated) =
            if committed_indices.len() <= MAX_INLINE_RESULT_INDICES {
                (committed_indices.clone(), false)
            } else {
                (Vec::new(), true)
            };

        let response = FinalizeResultResponse {
            session_id: hex::encode(s.session_id),
            epoch_id: s.epoch.epoch_id,
            pool_root: hex::encode(pool_root),
            anchor_txid: anchor_txid.clone(),
            anchor_wtxid: anchor_wtxid.clone(),
            anchor_vbytes,
            anchor_weight,
            bitmask_delta_bytes,
            bitmask_delta_hex,
            stark_proof_bytes,
            round1_admitted,
            round2_survived,
            round2_dropouts,
            committed_indices: inline_indices,
            committed_indices_truncated,
            anchor_tx_hex: hex::encode(anchor_tx.serialize_full()),
        };
        let response_json = Arc::new(
            serde_json::to_vec(&response)
                .map_err(|_| EngineError::SessionUnhealthy("failed to serialize finalized result"))?,
        );

        let round1_leaves = s
            .admitted_leaves
            .iter()
            .map(|(&epoch_index, &(op, wpk))| ArchivedLeaf {
                epoch_index,
                txid: hex::encode(op.txid),
                vout: op.vout,
                wots_pk_hash: hex::encode(wpk),
            })
            .collect();

        let archive = PoolArchive {
            session_id: hex::encode(s.session_id),
            epoch_id: s.epoch.epoch_id,
            epoch_root: hex::encode(s.epoch.root),
            pool_root: hex::encode(pool_root),
            anchor_txid,
            anchor_wtxid,
            anchor_vbytes,
            round1_leaves,
            survived_indices: committed_indices.clone(),
        };

        let artifact = FinalizedPoolArtifact {
            anchor_tx,
            pool_root,
            committed_indices,
            response,
            response_json,
            archive,
        };
        s.finalized = Some(artifact.clone());
        s.phase = PoolPhase::Finalized;
        Ok(artifact)
    }

    pub fn finalized_result(&self) -> Result<FinalizeResultResponse, EngineError> {
        let s = self.read_session()?;
        s.finalized
            .as_ref()
            .map(|a| a.response.clone())
            .ok_or(EngineError::WrongPhase {
                expected: PoolPhase::Finalized,
                got: s.phase,
            })
    }

    /// Return the pre-serialized immutable JSON bytes for `GET /v1/result` without per-request cloning.
    pub fn finalized_result_json(&self) -> Result<Arc<Vec<u8>>, EngineError> {
        let s = self.read_session()?;
        s.finalized
            .as_ref()
            .map(|a| Arc::clone(&a.response_json))
            .ok_or(EngineError::WrongPhase {
                expected: PoolPhase::Finalized,
                got: s.phase,
            })
    }

    pub fn finalized_artifact(&self) -> Option<FinalizedPoolArtifact> {
        self.read_session().ok()?.finalized.clone()
    }

    /// Atomically persist the public archive (unsigned Round-1 leaves + anchor metadata) to disk
    /// as JSON. Releases the engine read lock BEFORE filesystem I/O, writes to an exclusively
    /// created temp file with RAII error cleanup, fsyncs the file, atomically renames, and fsyncs
    /// the parent directory for crash durability.
    pub fn write_archive_json(&self, path: &Path) -> std::io::Result<()> {
        let archive = {
            let s = self.read_session().map_err(|e| {
                std::io::Error::new(std::io::ErrorKind::Other, e.to_string())
            })?;
            let Some(art) = &s.finalized else {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::InvalidInput,
                    "pool not yet finalized",
                ));
            };
            art.archive.clone()
        };
        let json = serde_json::to_string_pretty(&archive)
            .map_err(|e| std::io::Error::new(std::io::ErrorKind::Other, e))?;

        let parent = match path.parent() {
            Some(p) if !p.as_os_str().is_empty() => p,
            _ => Path::new("."),
        };
        let rand_suffix = hex::encode(&try_random_bytes_32()?[..8]);
        let file_name = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("pool_archive.json");
        let tmp_path = parent.join(format!(".{}.{}.tmp", file_name, rand_suffix));

        let mut tmp_file = std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp_path)?;
        let mut cleanup = TempFileCleanupGuard::new(tmp_path.clone());
        tmp_file.write_all(json.as_bytes())?;
        tmp_file.sync_all()?;
        drop(tmp_file);
        std::fs::rename(&tmp_path, path)?;
        cleanup.disarm();
        if let Ok(dir) = std::fs::File::open(parent) {
            let _ = dir.sync_all();
        }
        Ok(())
    }
}

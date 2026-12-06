//! Quantum Portal Consensus Engine with Dual Validators (Legacy vs. Soft-Fork),
//! First-Pool-Wins `(PoolId, epoch_index)` UTXO Commitment Binding, 28-Level SMT Verification,
//! Multi-Pool Sequences, Checked Monetary Arithmetic (`MAX_MONEY`), BIP-30 Freshness Guard,
//! Dual-Partition Coinbase Accounting, and Exact Reorg Undo Log.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt;

use crate::crypto::{
    pool_anchor_marker_hash, verify_falcon512, verify_legacy_input, verify_wots,
};
use crate::golomb::{decode_indices_bounded, CodecError};
use crate::merkle::{pool_smt_leaf, SparseMerkleTree, SMT_MAX_LEAVES};
use crate::pool::{
    default_chain_id, verify_pool_stark_proof_for_chain, EpochSnapshot, MAX_SIM_STARK_PROOF_BYTES,
    REALISTIC_STARK_PROOF_BYTES,
};
use crate::types::{
    portal_ext_coinbase_script, Block, Hash32, OutPoint, PqSighashCache, ScriptPubKey, TxOutput,
    Witness, LOCKTIME_THRESHOLD, MAX_BLOCK_WEIGHT, MAX_MONEY, MAX_PORTAL_PROOFS_EXTENSION_BYTES,
    PORTAL_CANONICAL_SEQUENCE, PORTAL_EXT_MAGIC,
};

/// Canonical 0-based sequential index of a confirmed Signing Pool anchor (`pool_roots[id]`).
/// Stored as `u16` matching the spec's compact per-UTXO RAM budget (capacity: 65,535 pools).
pub type PoolId = u16;

/// Maximum number of productive Signing Pool anchors accepted across the commit window (`65,535`).
pub const MAX_POOL_COUNT: usize = u16::MAX as usize;

/// Block-wide cap on total Golomb-Rice decoded anchor indices across all PoolAnchor txs in one block
/// (bounds worst-case per-block decode + UTXO lookup + undo work).
pub const MAX_BLOCK_DECODED_ANCHOR_INDICES: usize = 2_000_000;

/// Standard Bitcoin coinbase maturity depth (100 confirmations).
pub const DEFAULT_COINBASE_MATURITY: u32 = 100;

/// Default minimum buffer in blocks between the last opened Epoch snapshot and `h_cut`.
/// On mainnet the BIP specifies `4,032` blocks (~4 weeks); `1` guarantees every opened epoch
/// has at least one subsequent anchor-eligible block (`snapshot_height < h_cut`).
pub const DEFAULT_FINAL_SIGNING_BUFFER: u32 = 1;

#[derive(Clone, Debug)]
pub struct ChainParams {
    /// Height at which Quantum Portal Phase 1 activates (Epoch 0 snapshot + OP_2 WOTS+ + Signing Pools).
    pub h_start: u32,
    /// Number of blocks between Epoch snapshots during the commit window. Must be `> 0`.
    pub epoch_interval: u32,
    /// Cutoff height: last block accepting Signing Pool anchors. Value Partitioning & committed Legacy-Tx
    /// rejection activate strictly at `height > h_cut`. Must be strictly `> h_start`.
    pub h_cut: u32,
    /// Height at which Phase 2 (`OP_3` FN-DSA-512 / Falcon-512) spend rules activate.
    /// Must satisfy `h_pq_active >= h_cut`.
    pub h_pq_active: u32,
    /// Block subsidy in satoshis (e.g. `312_500_000` = 3.125 BTC; must be `<= MAX_MONEY`).
    pub block_subsidy: u64,
    /// Required confirmation depth before coinbase outputs may be spent (Bitcoin standard: 100).
    pub coinbase_maturity: u32,
    /// Domain-separation chain identifier committed inside STARK proof statements.
    pub chain_id: Hash32,
    /// Minimum number of blocks required between an epoch snapshot and `h_cut`
    /// (`snapshot_height + final_signing_buffer <= h_cut` and `snapshot_height < h_cut`).
    pub final_signing_buffer: u32,
    /// Exact byte length of the simulated FRI/STARK proof for this chain profile
    /// (enforces unique witness serialization / `wtxid` per statement).
    pub sim_stark_proof_bytes: usize,
    /// Maximum enrollment-eligible UTXOs permitted in a single Epoch snapshot (default: `2^28`).
    /// Must satisfy `1 <= max_epoch_leaves <= SMT_MAX_LEAVES`.
    pub max_epoch_leaves: u32,
}

impl Default for ChainParams {
    fn default() -> Self {
        Self {
            h_start: 1,
            epoch_interval: 10,
            h_cut: 100,
            h_pq_active: 100,
            block_subsidy: 312_500_000,
            coinbase_maturity: DEFAULT_COINBASE_MATURITY,
            chain_id: default_chain_id(),
            final_signing_buffer: DEFAULT_FINAL_SIGNING_BUFFER,
            sim_stark_proof_bytes: REALISTIC_STARK_PROOF_BYTES,
            max_epoch_leaves: SMT_MAX_LEAVES,
        }
    }
}

/// First-Pool-Wins commitment binding stored on a committed legacy UTXO (6 bytes: `u16 + u32`).
///
/// Storing `epoch_index` alongside `pool_id` lets post-`H_cut` consensus verify the 28-level SMT
/// inclusion proof at the EXACT slot `epoch_index` under `pool_roots[pool_id]` even after the
/// Epoch snapshot tables have been pruned!
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolBinding {
    pub pool_id: PoolId,
    pub epoch_index: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UtxoEntry {
    pub output: TxOutput,
    pub creation_height: u32,
    pub is_coinbase: bool,
    /// First-Pool-Wins commitment binding:
    /// - `None`: uncommitted (permanently Legacy-Partitioned after `h_cut`).
    /// - `Some(binding)`: uniquely bound to `pool_roots[binding.pool_id]` at fixed SMT slot
    ///   `binding.epoch_index` (immutable against all later pools).
    pub first_pool: Option<PoolBinding>,
}

impl UtxoEntry {
    pub fn is_committed(&self) -> bool {
        self.first_pool.is_some()
    }

    pub fn first_pool_id(&self) -> Option<PoolId> {
        self.first_pool.map(|b| b.pool_id)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ValidationError {
    InvalidChainParams(&'static str),
    BadHeight { expected: u32, got: u32 },
    BadPrevHash,
    BlockWeightExceeded { weight: usize, max: usize },
    PortalExtensionExceeded { bytes: usize, max: usize },
    BlockAnchorIndexBudgetExceeded { count: usize, max: usize },
    EpochCapacityExceeded,
    InvalidCoinbaseWitness,
    MissingCoinbase,
    UnexpectedCoinbaseAt(usize),
    EmptyInputs(usize),
    EmptyOutputs(usize),
    DuplicateOutpoint { tx_idx: usize, outpoint: OutPoint },
    ImmatureCoinbaseSpend { tx_idx: usize, outpoint: OutPoint, age: u32, required: u32 },
    LockTimeNotSatisfied { tx_idx: usize, lock_time: u32, height: u32 },
    MissingUtxo { tx_idx: usize, outpoint: OutPoint },
    DoubleSpendInBlock { tx_idx: usize, outpoint: OutPoint },
    MonetaryRangeViolation { tx_idx: usize },
    ValueUnderflow { tx_idx: usize },
    NonEmptySegWitScriptSig { tx_idx: usize, input_idx: usize },
    InvalidLegacySignature { tx_idx: usize, input_idx: usize },
    InvalidWotsSignature { tx_idx: usize, input_idx: usize },
    InvalidFalconSignature { tx_idx: usize, input_idx: usize },
    ReservedMarkerAlias { tx_idx: usize },
    PoolAnchorAfterCutoff(usize),
    PoolCapacityExceeded(usize),
    InvalidPoolAnchorStructure(usize),
    UnknownEpoch { tx_idx: usize, epoch_id: u32 },
    InvalidBitmaskDelta(usize),
    InvalidPoolStarkProof(usize),
    CommittedUtxoLegacySpendRejected { tx_idx: usize, outpoint: OutPoint },
    InvalidPortalTxStructure(usize),
    UnknownPoolRoot { tx_idx: usize, pool_root: Hash32 },
    /// Under First-Pool-Wins, `Tx_portal` referenced a valid pool root that is NOT the UTXO's
    /// bound `first_pool.pool_id` root (blocks a late-2027 stealth-CRQC competing pool).
    PortalPoolRootMismatch {
        tx_idx: usize,
        outpoint: OutPoint,
        expected_root: Hash32,
        got_root: Hash32,
    },
    MissingPortalProof { tx_idx: usize, txid: Hash32 },
    InvalidPortalMerkleProof { tx_idx: usize, txid: Hash32 },
    MissingPortalExtensionCoinbaseCommitment,
    LegacyPartitionToPqOutput { tx_idx: usize },
    MixedInputPartitions { tx_idx: usize },
    PqTxToLegacyOutput { tx_idx: usize },
    PqSchemeNotYetActive { tx_idx: usize, height: u32, h_pq_active: u32 },
    CoinbaseTotalOverflow { claimed: u64, allowed: u64 },
    CoinbaseCleanOverflow { claimed: u64, allowed: u64 },
}

impl fmt::Display for ValidationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self)
    }
}

impl std::error::Error for ValidationError {}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BlockSummary {
    pub height: u32,
    pub legacy_tx_count: usize,
    pub portal_tx_count: usize,
    pub pq_tx_count: usize,
    pub pool_anchor_count: usize,
    pub newly_committed_utxos: usize,
    pub overlapping_committed_utxos: usize,
    pub skipped_spent_utxos: usize,
    pub legacy_fees: u64,
    pub pq_fees: u64,
    pub clean_coinbase: u64,
    pub legacy_coinbase: u64,
}

/// Undo record allowing exact rollback on chain reorganizations.
#[derive(Clone, Debug)]
pub struct BlockUndo {
    pub prev_height: u32,
    pub prev_tip_hash: Hash32,
    pub spent_utxos: Vec<(OutPoint, UtxoEntry)>,
    pub created_outpoints: Vec<OutPoint>,
    /// Outpoints whose `first_pool` transitioned from `None -> Some(binding)` during this block.
    pub bound_utxos: Vec<OutPoint>,
    /// Prior length of `pool_roots` / `pool_sequence` before this block (truncated on revert).
    pub prev_pool_count: usize,
    /// Epoch ID opened at the end of this block, if any.
    pub created_epoch: Option<u32>,
}

/// Supply breakdown for auditing strict Partition Conservation / Zero Quantum Dilution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SupplySnapshot {
    /// Spendable OP_2 + OP_3 Clean-PQ UTXOs.
    pub native_clean_pq: u64,
    /// Committed legacy UTXOs (`first_pool.is_some()`) — eligible to cross Portal into Clean-PQ.
    pub committed_legacy: u64,
    /// Uncommitted legacy UTXOs (`first_pool.is_none()`) — permanently Legacy-Partitioned after `h_cut`.
    pub uncommitted_legacy: u64,
}

impl SupplySnapshot {
    /// Total Clean-eligible supply (native Clean-PQ + committed legacy waiting to port).
    pub fn total_clean_eligible(&self) -> u64 {
        self.native_clean_pq
            .checked_add(self.committed_legacy)
            .expect("supply fits u64")
    }

    pub fn total_all(&self) -> u64 {
        self.total_clean_eligible()
            .checked_add(self.uncommitted_legacy)
            .expect("supply fits u64")
    }
}

/// Checked monetary addition respecting Bitcoin's `MAX_MONEY` bound.
#[inline]
fn checked_money_add(a: u64, b: u64, tx_idx: usize) -> Result<u64, ValidationError> {
    if a > MAX_MONEY || b > MAX_MONEY {
        return Err(ValidationError::MonetaryRangeViolation { tx_idx });
    }
    let sum = a
        .checked_add(b)
        .ok_or(ValidationError::MonetaryRangeViolation { tx_idx })?;
    if sum > MAX_MONEY {
        return Err(ValidationError::MonetaryRangeViolation { tx_idx });
    }
    Ok(sum)
}

/// Pre-validated First-Pool-Wins binding plan computed once in `validate_block_softfork_internal`
/// and consumed directly in `apply_block` (single-pass decode + 100% validation/apply equivalence).
struct ValidatedAnchorPlan {
    epoch_id: u32,
    pool_root: Hash32,
    decoded_count: usize,
    newly_bound: Vec<(OutPoint, u32)>,
}

/// Full consensus state for Quantum Portal simulation.
pub struct ChainState {
    pub params: ChainParams,
    pub height: u32,
    pub tip_hash: Hash32,
    pub utxos: BTreeMap<OutPoint, UtxoEntry>,
    /// Immutable Epoch snapshots keyed by `epoch_id`.
    pub epochs: BTreeMap<u32, EpochSnapshot>,
    /// Ordered table of confirmed pre-cutoff Signing Pool SMT roots indexed by `PoolId` (`0..len`).
    pub pool_roots: Vec<Hash32>,
    /// History of pool anchors confirmed in sequence: `(pool_id, height, epoch_id, R_pool, count)`.
    pub pool_sequence: Vec<(PoolId, u32, u32, Hash32, usize)>,
}

impl ChainState {
    /// Fallibly construct and validate a `ChainState`.
    pub fn try_new(
        params: ChainParams,
        genesis_utxos: Vec<(OutPoint, TxOutput)>,
    ) -> Result<Self, ValidationError> {
        if params.epoch_interval == 0 {
            return Err(ValidationError::InvalidChainParams(
                "epoch_interval must be > 0",
            ));
        }
        if params.h_start >= params.h_cut {
            return Err(ValidationError::InvalidChainParams(
                "h_start must be strictly < h_cut",
            ));
        }
        if params.h_cut >= LOCKTIME_THRESHOLD {
            return Err(ValidationError::InvalidChainParams(
                "h_cut must be strictly < LOCKTIME_THRESHOLD (500_000_000) for height-based nLockTime",
            ));
        }
        if params.h_pq_active < params.h_cut {
            return Err(ValidationError::InvalidChainParams(
                "h_pq_active must be >= h_cut",
            ));
        }
        if params.h_start.saturating_add(params.final_signing_buffer) > params.h_cut {
            return Err(ValidationError::InvalidChainParams(
                "h_start + final_signing_buffer must be <= h_cut",
            ));
        }
        if params.sim_stark_proof_bytes < 32
            || params.sim_stark_proof_bytes > MAX_SIM_STARK_PROOF_BYTES
        {
            return Err(ValidationError::InvalidChainParams(
                "sim_stark_proof_bytes must be within 32..=MAX_SIM_STARK_PROOF_BYTES",
            ));
        }
        if params.max_epoch_leaves == 0 || params.max_epoch_leaves > SMT_MAX_LEAVES {
            return Err(ValidationError::InvalidChainParams(
                "max_epoch_leaves must be within 1..=SMT_MAX_LEAVES (2^28)",
            ));
        }
        if params.block_subsidy > MAX_MONEY {
            return Err(ValidationError::InvalidChainParams(
                "block_subsidy exceeds MAX_MONEY",
            ));
        }

        let mut utxos = BTreeMap::new();
        let mut total_genesis: u64 = 0;
        for (op, mut output) in genesis_utxos {
            total_genesis = checked_money_add(total_genesis, output.value, 0)?;
            // Canonicalize wire-identical reserved marker programs at ingestion.
            output.script_pubkey = output.script_pubkey.canonicalize_wire();
            if utxos.contains_key(&op) {
                return Err(ValidationError::DuplicateOutpoint {
                    tx_idx: 0,
                    outpoint: op,
                });
            }
            utxos.insert(
                op,
                UtxoEntry {
                    output,
                    creation_height: 0,
                    is_coinbase: false,
                    first_pool: None,
                },
            );
        }

        let mut state = Self {
            params,
            height: 0,
            tip_hash: [0u8; 32],
            utxos,
            epochs: BTreeMap::new(),
            pool_roots: Vec::new(),
            pool_sequence: Vec::new(),
        };
        if state.should_open_epoch(0) {
            let snap = state.try_take_epoch_snapshot(0)?;
            state.epochs.insert(0, snap);
        }
        Ok(state)
    }

    pub fn new(params: ChainParams, genesis_utxos: Vec<(OutPoint, TxOutput)>) -> Self {
        Self::try_new(params, genesis_utxos).expect("valid ChainParams and genesis_utxos")
    }

    pub fn supply(&self) -> SupplySnapshot {
        let mut snap = SupplySnapshot {
            native_clean_pq: 0,
            committed_legacy: 0,
            uncommitted_legacy: 0,
        };
        for entry in self.utxos.values() {
            if entry.output.script_pubkey.is_pool_anchor_marker() {
                continue;
            }
            if entry.output.script_pubkey.is_clean_pq() {
                snap.native_clean_pq = snap
                    .native_clean_pq
                    .checked_add(entry.output.value)
                    .expect("clean supply overflow");
            } else if entry.output.script_pubkey.is_legacy_spendable() {
                if entry.is_committed() {
                    snap.committed_legacy = snap
                        .committed_legacy
                        .checked_add(entry.output.value)
                        .expect("committed supply overflow");
                } else {
                    snap.uncommitted_legacy = snap
                        .uncommitted_legacy
                        .checked_add(entry.output.value)
                        .expect("uncommitted supply overflow");
                }
            }
        }
        snap
    }

    pub fn committed_utxo_count(&self) -> usize {
        self.utxos.values().filter(|u| u.is_committed()).count()
    }

    /// Deterministic epoch-opening schedule: opens at `h_start + k * epoch_interval` strictly
    /// while `height < h_cut` and `height + final_signing_buffer <= h_cut`.
    pub fn should_open_epoch(&self, height: u32) -> bool {
        height >= self.params.h_start
            && height < self.params.h_cut
            && height.saturating_add(self.params.final_signing_buffer) <= self.params.h_cut
            && (height - self.params.h_start) % self.params.epoch_interval == 0
    }

    /// Snapshot all currently unspent enrollment-eligible legacy UTXOs (`P2PK`, `P2PKH`, `P2WPKH`,
    /// `P2TR`) created in `(prev_epoch_height, self.height]` (or `[0, self.height]` for Epoch 0)
    /// into an immutable `EpochSnapshot` (fallible on `> max_epoch_leaves`).
    pub fn try_take_epoch_snapshot(&self, epoch_id: u32) -> Result<EpochSnapshot, ValidationError> {
        let min_height = if epoch_id == 0 {
            0
        } else {
            self.epochs
                .get(&(epoch_id - 1))
                .map(|e| e.snapshot_height + 1)
                .unwrap_or(0)
        };
        let raw: Vec<(OutPoint, TxOutput, u32)> = self
            .utxos
            .iter()
            .filter(|(_, e)| {
                e.output.script_pubkey.is_enrollment_eligible()
                    && e.creation_height >= min_height
                    && e.creation_height <= self.height
            })
            .map(|(op, e)| (*op, e.output.clone(), e.creation_height))
            .collect();
        if raw.len() > self.params.max_epoch_leaves as usize {
            return Err(ValidationError::EpochCapacityExceeded);
        }
        EpochSnapshot::try_build(epoch_id, self.height, raw)
            .map_err(|_| ValidationError::EpochCapacityExceeded)
    }

    /// Convenience wrapper for tests.
    pub fn take_epoch_snapshot(&self, epoch_id: u32) -> EpochSnapshot {
        self.try_take_epoch_snapshot(epoch_id)
            .expect("epoch UTXO count within 2^28 capacity")
    }

    /// **Traditional Un-Upgraded Legacy Bitcoin Validator** (`LegacyValid(B)`).
    ///
    /// Knows NOTHING about `first_pool`, `PoolAnchor` STARKs, `OP_2` WOTS+, `OP_3` Falcon-512,
    /// `portal_proofs`, or Dual-Partition Coinbase rules. Treats `OP_2` and `OP_3` as SegWit
    /// anyone-can-spend outputs (exact behavior of un-upgraded SegWit-aware Bitcoin Core nodes,
    /// including empty `scriptSig` on native witness spends, BIP-30 freshness, `MAX_MONEY`,
    /// block weight limit, and coinbase maturity).
    pub fn validate_block_legacy(&self, block: &Block) -> Result<(), ValidationError> {
        let _ = self.validate_block_legacy_totals(block)?;
        Ok(())
    }

    fn validate_block_legacy_totals(&self, block: &Block) -> Result<(u64, u64), ValidationError> {
        if block.height != self.height + 1 {
            return Err(ValidationError::BadHeight {
                expected: self.height + 1,
                got: block.height,
            });
        }
        if block.prev_hash != self.tip_hash {
            return Err(ValidationError::BadPrevHash);
        }
        let block_weight = block.total_weight();
        if block_weight > MAX_BLOCK_WEIGHT {
            return Err(ValidationError::BlockWeightExceeded {
                weight: block_weight,
                max: MAX_BLOCK_WEIGHT,
            });
        }
        if block.transactions.is_empty() || !block.transactions[0].is_coinbase() {
            return Err(ValidationError::MissingCoinbase);
        }
        // Simplified witness-commitment model: coinbase witness must be Empty so distinct
        // unhashed coinbase witness variants cannot share one simulated block hash.
        if !block.transactions[0].inputs[0].witness.is_empty() {
            return Err(ValidationError::InvalidCoinbaseWitness);
        }
        if block.transactions[0].outputs.is_empty() {
            return Err(ValidationError::EmptyOutputs(0));
        }

        // BIP-30 / block-entry freshness tracking across coinbase + all ordinary transactions.
        let mut created_outpoints_seen: BTreeSet<OutPoint> = BTreeSet::new();
        let cb_txid = block.transactions[0].txid();
        let mut coinbase_val: u64 = 0;
        for (vout, out) in block.transactions[0].outputs.iter().enumerate() {
            coinbase_val = checked_money_add(coinbase_val, out.value, 0)?;
            if !out.script_pubkey.is_unspendable() {
                let op = OutPoint {
                    txid: cb_txid,
                    vout: vout as u32,
                };
                if self.utxos.contains_key(&op) || !created_outpoints_seen.insert(op) {
                    return Err(ValidationError::DuplicateOutpoint {
                        tx_idx: 0,
                        outpoint: op,
                    });
                }
            }
        }

        // Track intrablock UTXO mutations on a scratch overlay.
        let mut spent_in_block: BTreeSet<OutPoint> = BTreeSet::new();
        let mut created_in_block: HashMap<OutPoint, (TxOutput, u32, bool)> = HashMap::new();
        let mut total_fees: u64 = 0;

        for (tx_idx, tx) in block.transactions.iter().enumerate().skip(1) {
            if tx.is_coinbase() {
                return Err(ValidationError::UnexpectedCoinbaseAt(tx_idx));
            }
            if tx.inputs.is_empty() {
                return Err(ValidationError::EmptyInputs(tx_idx));
            }
            if tx.outputs.is_empty() {
                return Err(ValidationError::EmptyOutputs(tx_idx));
            }
            // Enforce real Bitcoin `IsFinalTx` nLockTime semantics:
            // when any input has sequence < 0xffffffff and lock_time > 0, tx is final iff lock_time < block.height.
            let locktime_enabled = tx.inputs.iter().any(|i| i.sequence < u32::MAX);
            if locktime_enabled && tx.lock_time > 0 && tx.lock_time >= block.height {
                return Err(ValidationError::LockTimeNotSatisfied {
                    tx_idx,
                    lock_time: tx.lock_time,
                    height: block.height,
                });
            }

            let mut in_sum: u64 = 0;
            for (input_idx, inp) in tx.inputs.iter().enumerate() {
                if !spent_in_block.insert(inp.prevout) {
                    return Err(ValidationError::DoubleSpendInBlock {
                        tx_idx,
                        outpoint: inp.prevout,
                    });
                }
                let (prev_out, creation_height, is_coinbase) =
                    if let Some(u) = created_in_block.get(&inp.prevout) {
                        u.clone()
                    } else if let Some(u) = self.utxos.get(&inp.prevout) {
                        (u.output.clone(), u.creation_height, u.is_coinbase)
                    } else {
                        return Err(ValidationError::MissingUtxo {
                            tx_idx,
                            outpoint: inp.prevout,
                        });
                    };

                // Enforce Bitcoin coinbase maturity rule (default 100 confirmations).
                if is_coinbase {
                    let age = block.height.saturating_sub(creation_height);
                    if age < self.params.coinbase_maturity {
                        return Err(ValidationError::ImmatureCoinbaseSpend {
                            tx_idx,
                            outpoint: inp.prevout,
                            age,
                            required: self.params.coinbase_maturity,
                        });
                    }
                }

                // SegWit-aware traditional node checks:
                // - Legacy scripts verify ECDSA / Schnorr signatures.
                // - Native SegWit v2/v3 outputs require empty scriptSig (BIP-141) and are otherwise
                //   anyone-can-spend to un-upgraded SegWit nodes.
                if prev_out.script_pubkey.is_legacy_spendable() {
                    let sighash = tx.legacy_sighash(input_idx, &prev_out);
                    if !verify_legacy_input(inp, &prev_out, &sighash) {
                        return Err(ValidationError::InvalidLegacySignature { tx_idx, input_idx });
                    }
                } else if prev_out.script_pubkey.is_native_segwit_v2_or_v3() {
                    if !inp.script_sig.is_empty() {
                        return Err(ValidationError::NonEmptySegWitScriptSig { tx_idx, input_idx });
                    }
                } else if prev_out.script_pubkey.is_unspendable() {
                    return Err(ValidationError::InvalidLegacySignature { tx_idx, input_idx });
                }

                in_sum = checked_money_add(in_sum, prev_out.value, tx_idx)?;
            }

            let mut out_sum: u64 = 0;
            for out in &tx.outputs {
                out_sum = checked_money_add(out_sum, out.value, tx_idx)?;
            }
            if out_sum > in_sum {
                return Err(ValidationError::ValueUnderflow { tx_idx });
            }
            total_fees = checked_money_add(total_fees, in_sum - out_sum, tx_idx)?;

            let txid = tx.txid();
            for (vout, out) in tx.outputs.iter().enumerate() {
                if !out.script_pubkey.is_unspendable() {
                    let op = OutPoint {
                        txid,
                        vout: vout as u32,
                    };
                    if self.utxos.contains_key(&op) || !created_outpoints_seen.insert(op) {
                        return Err(ValidationError::DuplicateOutpoint {
                            tx_idx,
                            outpoint: op,
                        });
                    }
                    created_in_block.insert(op, (out.clone(), block.height, false));
                }
            }
        }

        let allowed = checked_money_add(self.params.block_subsidy, total_fees, 0)?;
        if coinbase_val > allowed {
            return Err(ValidationError::CoinbaseTotalOverflow {
                claimed: coinbase_val,
                allowed,
            });
        }
        Ok((total_fees, coinbase_val))
    }

    /// **Upgraded Quantum Portal Soft-Fork Validator** (`SoftForkValid(B)`).
    ///
    /// Strictly tightens `validate_block_legacy`. Returns a `BlockSummary` on success without
    /// mutating `self`; call `apply_block` to commit the state transition and get a `BlockUndo`.
    pub fn validate_block_softfork(&self, block: &Block) -> Result<BlockSummary, ValidationError> {
        let (summary, _decoded_anchors, _opens_epoch) =
            self.validate_block_softfork_internal(block)?;
        Ok(summary)
    }

    /// Internal single-pass soft-fork validator returning `(BlockSummary, ValidatedAnchorPlans, opens_epoch)`
    /// (eliminating double-decoding AND ensuring 100% agreement between `validate_block_softfork` and `apply_block`,
    /// including pre-mutation epoch-capacity checks!).
    fn validate_block_softfork_internal(
        &self,
        block: &Block,
    ) -> Result<(BlockSummary, HashMap<usize, ValidatedAnchorPlan>, Option<u32>), ValidationError> {
        // First, every soft-fork-valid block MUST satisfy all inherited legacy consensus checks.
        let (legacy_total_fees, legacy_coinbase_val) = self.validate_block_legacy_totals(block)?;

        let mut summary = BlockSummary {
            height: block.height,
            ..Default::default()
        };
        let mut validated_anchors: HashMap<usize, ValidatedAnchorPlan> = HashMap::new();

        let phase1_active = block.height >= self.params.h_start;
        // Prior to Phase 1 activation (`height < h_start`), standard Bitcoin consensus applies!
        if !phase1_active {
            summary.legacy_tx_count = block.transactions.len().saturating_sub(1);
            summary.legacy_fees = legacy_total_fees;
            summary.legacy_coinbase = legacy_coinbase_val;
            return Ok((summary, validated_anchors, None));
        }

        let after_cutoff = block.height > self.params.h_cut;
        let pq_active = block.height >= self.params.h_pq_active;
        let reserved_marker_hash = pool_anchor_marker_hash();

        // Classify coinbase outputs uniformly by canonical wire script so wire-identical
        // `PoolAnchorMarker` and `Op2WotsPortal(marker_hash)` ALWAYS receive identical verdicts!
        for out in &block.transactions[0].outputs {
            if !pq_active && matches!(out.script_pubkey, ScriptPubKey::Op3PqFalcon(_)) {
                return Err(ValidationError::PqSchemeNotYetActive {
                    tx_idx: 0,
                    height: block.height,
                    h_pq_active: self.params.h_pq_active,
                });
            }
            if out.script_pubkey.is_pool_anchor_marker() {
                if after_cutoff {
                    return Err(ValidationError::PoolAnchorAfterCutoff(0));
                }
                if out.value != 0 {
                    return Err(ValidationError::InvalidPoolAnchorStructure(0));
                }
            }
        }

        // Validate portal proof extension shape & byte budget BEFORE allocating lookup maps or hashing!
        let ext_bytes = block.portal_proofs_serialized_len();
        if ext_bytes > MAX_PORTAL_PROOFS_EXTENSION_BYTES {
            return Err(ValidationError::PortalExtensionExceeded {
                bytes: ext_bytes,
                max: MAX_PORTAL_PROOFS_EXTENSION_BYTES,
            });
        }
        let commitment = block
            .try_portal_proofs_commitment()
            .map_err(|_| ValidationError::MissingPortalExtensionCoinbaseCommitment)?;

        let mut portal_proof_map: HashMap<Hash32, &crate::types::PortalProofEntry> =
            HashMap::with_capacity(block.portal_proofs.len());
        for entry in &block.portal_proofs {
            if portal_proof_map.insert(entry.txid, entry).is_some() {
                return Err(ValidationError::MissingPortalExtensionCoinbaseCommitment);
            }
        }

        let expected_qprt_spk = portal_ext_coinbase_script(commitment);
        let qprt_outputs: Vec<&TxOutput> = block.transactions[0]
            .outputs
            .iter()
            .filter(|o| matches!(&o.script_pubkey, ScriptPubKey::OpReturn(d) if d.starts_with(&PORTAL_EXT_MAGIC)))
            .collect();

        if !block.portal_proofs.is_empty() {
            // Require EXACTLY ONE canonical zero-sat QPRT output matching the extension commitment.
            if qprt_outputs.len() != 1
                || qprt_outputs[0].value != 0
                || qprt_outputs[0].script_pubkey != expected_qprt_spk
            {
                return Err(ValidationError::MissingPortalExtensionCoinbaseCommitment);
            }
        } else {
            // Empty extension: allow 0 QPRT outputs, or at most 1 matching empty-extension QPRT output.
            if qprt_outputs.len() > 1
                || (qprt_outputs.len() == 1
                    && (qprt_outputs[0].value != 0
                        || qprt_outputs[0].script_pubkey != expected_qprt_spk))
            {
                return Err(ValidationError::MissingPortalExtensionCoinbaseCommitment);
            }
        }

        // Working intrablock UTXO overlay (supports CPFP same-block Portal -> OP_2 -> OP_3 spends!).
        let mut local_utxos: HashMap<OutPoint, UtxoEntry> = HashMap::new();
        let mut spent_in_block: BTreeSet<OutPoint> = BTreeSet::new();
        let mut local_bindings: HashMap<OutPoint, PoolBinding> = HashMap::new();
        let mut local_pool_roots: Vec<Hash32> = Vec::new();
        let mut total_decoded_anchor_indices: usize = 0;

        for (tx_idx, tx) in block.transactions.iter().enumerate().skip(1) {
            // Classify outputs uniformly by canonical wire script (identical verdicts for
            // wire-identical `PoolAnchorMarker` and `Op2WotsPortal(marker_hash)`).
            for out in &tx.outputs {
                if !pq_active && matches!(out.script_pubkey, ScriptPubKey::Op3PqFalcon(_)) {
                    return Err(ValidationError::PqSchemeNotYetActive {
                        tx_idx,
                        height: block.height,
                        h_pq_active: self.params.h_pq_active,
                    });
                }
                if out.script_pubkey.is_pool_anchor_marker() {
                    if after_cutoff {
                        return Err(ValidationError::PoolAnchorAfterCutoff(tx_idx));
                    }
                    if out.value != 0 {
                        return Err(ValidationError::InvalidPoolAnchorStructure(tx_idx));
                    }
                }
            }

            // Resolve all input UTXOs against intrablock overlay + committed state.
            let mut resolved_inputs: Vec<(OutPoint, UtxoEntry)> =
                Vec::with_capacity(tx.inputs.len());
            for inp in &tx.inputs {
                spent_in_block.insert(inp.prevout);
                let mut entry = if let Some(u) = local_utxos.get(&inp.prevout) {
                    u.clone()
                } else {
                    self.utxos
                        .get(&inp.prevout)
                        .ok_or(ValidationError::MissingUtxo {
                            tx_idx,
                            outpoint: inp.prevout,
                        })?
                        .clone()
                };
                if entry.first_pool.is_none() {
                    if let Some(&binding) = local_bindings.get(&inp.prevout) {
                        entry.first_pool = Some(binding);
                    }
                }
                resolved_inputs.push((inp.prevout, entry));
            }

            let mut in_sum: u64 = 0;
            for (_, e) in &resolved_inputs {
                in_sum = checked_money_add(in_sum, e.output.value, tx_idx)?;
            }
            let mut out_sum: u64 = 0;
            for o in &tx.outputs {
                out_sum = checked_money_add(out_sum, o.value, tx_idx)?;
            }
            let fee = in_sum - out_sum;

            // Detect Signing Pool Anchor transaction (Input 0 spends PoolAnchorMarker or Witness::PoolAnchor).
            let is_pool_anchor = resolved_inputs
                .iter()
                .any(|(_, e)| e.output.script_pubkey.is_pool_anchor_marker())
                || tx
                    .inputs
                    .iter()
                    .any(|i| matches!(i.witness, Witness::PoolAnchor { .. }));

            if is_pool_anchor {
                if after_cutoff {
                    return Err(ValidationError::PoolAnchorAfterCutoff(tx_idx));
                }
                // Input 0 must be a 0-sat PoolAnchorMarker carrier with empty scriptSig & Witness::PoolAnchor.
                if !resolved_inputs[0].1.output.script_pubkey.is_pool_anchor_marker()
                    || resolved_inputs[0].1.output.value != 0
                    || !tx.inputs[0].script_sig.is_empty()
                {
                    return Err(ValidationError::InvalidPoolAnchorStructure(tx_idx));
                }
                let Witness::PoolAnchor {
                    epoch_id,
                    pool_root,
                    bitmask_delta,
                    stark_proof,
                } = &tx.inputs[0].witness
                else {
                    return Err(ValidationError::InvalidPoolAnchorStructure(tx_idx));
                };
                // No other input may be a PoolAnchor or Clean-PQ input in an anchor tx.
                for (_, e) in resolved_inputs.iter().skip(1) {
                    if !e.output.script_pubkey.is_legacy_spendable() {
                        return Err(ValidationError::InvalidPoolAnchorStructure(tx_idx));
                    }
                }
                let epoch = self.epochs.get(epoch_id).ok_or(ValidationError::UnknownEpoch {
                    tx_idx,
                    epoch_id: *epoch_id,
                })?;

                // 1. Enforce block-wide decoded index budget BEFORE decoding or allocating memory!
                let remaining_budget =
                    MAX_BLOCK_DECODED_ANCHOR_INDICES.saturating_sub(total_decoded_anchor_indices);
                let indices =
                    decode_indices_bounded(bitmask_delta, epoch.len() as u32, remaining_budget)
                        .map_err(|e| match e {
                            CodecError::CountExceeded { count, .. } => {
                                ValidationError::BlockAnchorIndexBudgetExceeded {
                                    count: total_decoded_anchor_indices.saturating_add(count),
                                    max: MAX_BLOCK_DECODED_ANCHOR_INDICES,
                                }
                            }
                            _ => ValidationError::InvalidBitmaskDelta(tx_idx),
                        })?;
                if indices.is_empty() {
                    return Err(ValidationError::InvalidBitmaskDelta(tx_idx));
                }
                total_decoded_anchor_indices =
                    total_decoded_anchor_indices.saturating_add(indices.len());

                // 2. Verify aggregated STARK proof against
                //    (version, chain_id, epoch_id, U_epoch, R_pool, H(delta), h_cut) and exact profile length.
                if !verify_pool_stark_proof_for_chain(
                    &self.params.chain_id,
                    *epoch_id,
                    &epoch.root,
                    pool_root,
                    bitmask_delta,
                    self.params.h_cut,
                    stark_proof,
                    self.params.sim_stark_proof_bytes,
                ) {
                    return Err(ValidationError::InvalidPoolStarkProof(tx_idx));
                }

                // 3. Apply First-Pool-Wins binding onto live UTXOs matching exact `creation_height`:
                //    - Unbound (`None`) -> bind to `PoolBinding { pool_id, epoch_index }`
                //    - Already bound (`Some(earlier)`) -> silently skip (zero DoS, NEVER overwrite!)
                //    - Spent or recreated at a different `creation_height` -> silently skip
                //    - If `newly_bound` is empty, do NOT allocate a `PoolId` (prevents `u16` pool-ID
                //      exhaustion by redundant/zero-effect anchors while preserving zero-DoS overlap!).
                let mut newly_bound: Vec<(OutPoint, u32)> = Vec::new();
                for &idx in &indices {
                    let rec = &epoch.entries[idx as usize];
                    let op = rec.outpoint;
                    if spent_in_block.contains(&op) {
                        summary.skipped_spent_utxos += 1;
                        continue;
                    }
                    if let Some(u) = self.utxos.get(&op) {
                        if u.creation_height != rec.creation_height {
                            summary.skipped_spent_utxos += 1;
                            continue;
                        }
                        if u.first_pool.is_some() || local_bindings.contains_key(&op) {
                            summary.overlapping_committed_utxos += 1;
                        } else {
                            newly_bound.push((op, idx));
                        }
                    } else {
                        summary.skipped_spent_utxos += 1;
                    }
                }
                if !newly_bound.is_empty() {
                    let next_pool_idx = self.pool_roots.len() + local_pool_roots.len();
                    if next_pool_idx >= MAX_POOL_COUNT {
                        return Err(ValidationError::PoolCapacityExceeded(tx_idx));
                    }
                    let new_pool_id = next_pool_idx as PoolId;
                    for &(op, idx) in &newly_bound {
                        local_bindings.insert(
                            op,
                            PoolBinding {
                                pool_id: new_pool_id,
                                epoch_index: idx,
                            },
                        );
                    }
                    summary.newly_committed_utxos += newly_bound.len();
                    local_pool_roots.push(*pool_root);
                }
                validated_anchors.insert(
                    tx_idx,
                    ValidatedAnchorPlan {
                        epoch_id: *epoch_id,
                        pool_root: *pool_root,
                        decoded_count: indices.len(),
                        newly_bound,
                    },
                );
                summary.pool_anchor_count += 1;
                summary.legacy_fees = checked_money_add(summary.legacy_fees, fee, tx_idx)?;
            } else if !after_cutoff {
                // ============================================================
                // Pre-cutoff (`h_start <= height <= h_cut`):
                // - Legacy UTXOs (even committed!) remain liquid and can spend freely
                //   (including direct migration to OP_2).
                // - OP_2 WOTS+ spend rules strictly enforced.
                // - OP_3 Falcon-512 spend rules strictly enforced once `pq_active`.
                // ============================================================
                let spent_outputs: Vec<TxOutput> =
                    resolved_inputs.iter().map(|(_, e)| e.output.clone()).collect();
                let pq_cache = PqSighashCache::new(tx, &spent_outputs)
                    .expect("spent_outputs matches tx.inputs");
                let mut has_pq_input = false;
                for (input_idx, (_, entry)) in resolved_inputs.iter().enumerate() {
                    match &entry.output.script_pubkey {
                        ScriptPubKey::Op2WotsPortal(expected_pk_hash) => {
                            has_pq_input = true;
                            if !tx.inputs[input_idx].script_sig.is_empty() {
                                return Err(ValidationError::NonEmptySegWitScriptSig {
                                    tx_idx,
                                    input_idx,
                                });
                            }
                            let Witness::Op2Wots { pub_seed, wots_sig } =
                                &tx.inputs[input_idx].witness
                            else {
                                return Err(ValidationError::InvalidWotsSignature {
                                    tx_idx,
                                    input_idx,
                                });
                            };
                            let sighash = pq_cache.sighash_for_input(input_idx).unwrap();
                            if !verify_wots(pub_seed, &sighash, wots_sig, expected_pk_hash) {
                                return Err(ValidationError::InvalidWotsSignature {
                                    tx_idx,
                                    input_idx,
                                });
                            }
                        }
                        ScriptPubKey::Op3PqFalcon(expected_pk_hash) => {
                            if !pq_active {
                                return Err(ValidationError::PqSchemeNotYetActive {
                                    tx_idx,
                                    height: block.height,
                                    h_pq_active: self.params.h_pq_active,
                                });
                            }
                            has_pq_input = true;
                            if !tx.inputs[input_idx].script_sig.is_empty() {
                                return Err(ValidationError::NonEmptySegWitScriptSig {
                                    tx_idx,
                                    input_idx,
                                });
                            }
                            let Witness::Op3Falcon { pubkey, sig } = &tx.inputs[input_idx].witness
                            else {
                                return Err(ValidationError::InvalidFalconSignature {
                                    tx_idx,
                                    input_idx,
                                });
                            };
                            let sighash = pq_cache.sighash_for_input(input_idx).unwrap();
                            if !verify_falcon512(pubkey, sig, &sighash, expected_pk_hash) {
                                return Err(ValidationError::InvalidFalconSignature {
                                    tx_idx,
                                    input_idx,
                                });
                            }
                        }
                        _ => {}
                    }
                }
                if has_pq_input {
                    summary.pq_tx_count += 1;
                    summary.pq_fees = checked_money_add(summary.pq_fees, fee, tx_idx)?;
                } else {
                    summary.legacy_tx_count += 1;
                    summary.legacy_fees = checked_money_add(summary.legacy_fees, fee, tx_idx)?;
                }
            } else {
                // ============================================================
                // Post-cutoff (`height > h_cut`): STRICT VALUE PARTITIONING & 3-TX DAG!
                // 1) Committed Legacy (`first_pool.is_some()`) -> ONLY `Tx_portal`
                // 2) Uncommitted Legacy (`first_pool.is_none()`) -> ONLY `Legacy Tx` (Uncommitted Legacy)
                // 3) Clean-PQ (`OP_2` / `OP_3`)               -> ONLY `PQ Tx` (Clean-PQ)
                // ============================================================
                let any_clean_in = resolved_inputs
                    .iter()
                    .any(|(_, e)| e.output.script_pubkey.is_clean_pq());
                let any_committed_in = resolved_inputs
                    .iter()
                    .any(|(_, e)| e.output.script_pubkey.is_legacy_spendable() && e.is_committed());
                let any_legacy_part_in = resolved_inputs
                    .iter()
                    .any(|(_, e)| e.output.script_pubkey.is_legacy_spendable() && !e.is_committed());

                let classes_present = usize::from(any_clean_in)
                    + usize::from(any_committed_in)
                    + usize::from(any_legacy_part_in);
                if classes_present != 1 {
                    return Err(ValidationError::MixedInputPartitions { tx_idx });
                }

                if any_committed_in {
                    // ---------- CASE 1: `Tx_portal` (strictly version 2, 1-input, nonfinal seq, 0-fee, SMT-bound!) ----------
                    let looks_like_portal = tx.inputs.len() == 1
                        && tx.outputs.len() == 2
                        && matches!(
                            tx.outputs[0].script_pubkey,
                            ScriptPubKey::Op2WotsPortal(h) if h != reserved_marker_hash
                        )
                        && matches!(tx.outputs[1].script_pubkey, ScriptPubKey::OpReturn(_));
                    if !looks_like_portal {
                        return Err(ValidationError::CommittedUtxoLegacySpendRejected {
                            tx_idx,
                            outpoint: resolved_inputs[0].0,
                        });
                    }
                    let (op, ref entry) = resolved_inputs[0];
                    let bound = entry.first_pool.expect("committed input has PoolBinding");
                    let ScriptPubKey::Op2WotsPortal(wots_pk_hash) = tx.outputs[0].script_pubkey
                    else {
                        unreachable!()
                    };
                    let ScriptPubKey::OpReturn(ref pool_root_bytes) = tx.outputs[1].script_pubkey
                    else {
                        unreachable!()
                    };

                    // Enforce canonical template: version == 2, sequence == 0xfffffffe (enforces
                    // nLockTime = h_cut, sets BIP-68 disable bit 31, and eliminates CRQC parent
                    // txid malleability across alternate non-final sequences), exact 1:1 value
                    // conservation (0 fee!), 0-sat OP_RETURN, and nLockTime == h_cut.
                    if tx.version != 2
                        || tx.inputs[0].sequence != PORTAL_CANONICAL_SEQUENCE
                        || tx.outputs[0].value != entry.output.value
                        || tx.outputs[1].value != 0
                        || pool_root_bytes.len() != 32
                        || tx.lock_time != self.params.h_cut
                    {
                        return Err(ValidationError::InvalidPortalTxStructure(tx_idx));
                    }

                    let mut pool_root = [0u8; 32];
                    pool_root.copy_from_slice(pool_root_bytes);

                    // First-Pool-Wins: MUST match the exact `pool_roots[bound.pool_id]`!
                    let expected_root = *self
                        .pool_roots
                        .get(bound.pool_id as usize)
                        .ok_or(ValidationError::UnknownPoolRoot { tx_idx, pool_root })?;
                    if pool_root != expected_root {
                        return Err(ValidationError::PortalPoolRootMismatch {
                            tx_idx,
                            outpoint: op,
                            expected_root,
                            got_root: pool_root,
                        });
                    }

                    // Verify 28-level SMT inclusion proof at EXACT slot `bound.epoch_index`!
                    // Because every `epoch_index` has ONE unique path in the SMT, a malicious pool
                    // CANNOT have sneaked a second destination leaf for this UTXO into `R_pool`.
                    let txid = tx.txid();
                    let proof_entry = portal_proof_map.get(&txid).ok_or(
                        ValidationError::MissingPortalProof { tx_idx, txid },
                    )?;
                    if proof_entry.pool_root != pool_root
                        || proof_entry.smt_proof.epoch_index != bound.epoch_index
                    {
                        return Err(ValidationError::InvalidPortalMerkleProof { tx_idx, txid });
                    }
                    let leaf = pool_smt_leaf(bound.epoch_index, &op, &wots_pk_hash);
                    if !SparseMerkleTree::verify(&leaf, &proof_entry.smt_proof, &pool_root) {
                        return Err(ValidationError::InvalidPortalMerkleProof { tx_idx, txid });
                    }

                    summary.portal_tx_count += 1;
                    // Portal tx strictly has fee == 0.
                } else if any_legacy_part_in {
                    // ---------- CASE 2: `Legacy Tx` (Uncommitted Legacy; zero confiscation, never crosses to Clean) ----------
                    for out in &tx.outputs {
                        if out.script_pubkey.is_clean_pq() {
                            return Err(ValidationError::LegacyPartitionToPqOutput { tx_idx });
                        }
                    }
                    summary.legacy_tx_count += 1;
                    summary.legacy_fees = checked_money_add(summary.legacy_fees, fee, tx_idx)?;
                } else {
                    // ---------- CASE 3: `PQ Tx` (Clean-PQ only -> Clean-PQ only) ----------
                    for out in &tx.outputs {
                        if out.script_pubkey.is_legacy_spendable() {
                            return Err(ValidationError::PqTxToLegacyOutput { tx_idx });
                        }
                    }

                    let spent_outputs: Vec<TxOutput> =
                        resolved_inputs.iter().map(|(_, e)| e.output.clone()).collect();
                    let pq_cache = PqSighashCache::new(tx, &spent_outputs)
                        .expect("spent_outputs matches tx.inputs");
                    for (input_idx, (_, entry)) in resolved_inputs.iter().enumerate() {
                        if !tx.inputs[input_idx].script_sig.is_empty() {
                            return Err(ValidationError::NonEmptySegWitScriptSig {
                                tx_idx,
                                input_idx,
                            });
                        }
                        match &entry.output.script_pubkey {
                            ScriptPubKey::Op2WotsPortal(expected_pk_hash) => {
                                let Witness::Op2Wots { pub_seed, wots_sig } =
                                    &tx.inputs[input_idx].witness
                                else {
                                    return Err(ValidationError::InvalidWotsSignature {
                                        tx_idx,
                                        input_idx,
                                    });
                                };
                                let sighash = pq_cache.sighash_for_input(input_idx).unwrap();
                                if !verify_wots(pub_seed, &sighash, wots_sig, expected_pk_hash) {
                                    return Err(ValidationError::InvalidWotsSignature {
                                        tx_idx,
                                        input_idx,
                                    });
                                }
                            }
                            ScriptPubKey::Op3PqFalcon(expected_pk_hash) => {
                                if !pq_active {
                                    return Err(ValidationError::PqSchemeNotYetActive {
                                        tx_idx,
                                        height: block.height,
                                        h_pq_active: self.params.h_pq_active,
                                    });
                                }
                                let Witness::Op3Falcon { pubkey, sig } =
                                    &tx.inputs[input_idx].witness
                                else {
                                    return Err(ValidationError::InvalidFalconSignature {
                                        tx_idx,
                                        input_idx,
                                    });
                                };
                                let sighash = pq_cache.sighash_for_input(input_idx).unwrap();
                                if !verify_falcon512(pubkey, sig, &sighash, expected_pk_hash) {
                                    return Err(ValidationError::InvalidFalconSignature {
                                        tx_idx,
                                        input_idx,
                                    });
                                }
                            }
                            _ => unreachable!(),
                        }
                    }
                    summary.pq_tx_count += 1;
                    summary.pq_fees = checked_money_add(summary.pq_fees, fee, tx_idx)?;
                }
            }

            // Insert newly created spendable outputs into intrablock overlay (canonicalized on wire).
            let txid = tx.txid();
            for (vout, out) in tx.outputs.iter().enumerate() {
                if !out.script_pubkey.is_unspendable() {
                    let mut canonical_out = out.clone();
                    canonical_out.script_pubkey = canonical_out.script_pubkey.canonicalize_wire();
                    local_utxos.insert(
                        OutPoint {
                            txid,
                            vout: vout as u32,
                        },
                        UtxoEntry {
                            output: canonical_out,
                            creation_height: block.height,
                            is_coinbase: false,
                            first_pool: None,
                        },
                    );
                }
            }
        }

        // Reject unused/extraneous portal proof extension entries.
        if block.portal_proofs.len() != summary.portal_tx_count {
            return Err(ValidationError::MissingPortalExtensionCoinbaseCommitment);
        }

        // ---------- Dual-Partition Coinbase Anti-Laundering Rule (checked MAX_MONEY arithmetic!) ----------
        let mut clean_coinbase: u64 = 0;
        let mut legacy_coinbase: u64 = 0;
        let mut total_coinbase: u64 = 0;
        for out in &block.transactions[0].outputs {
            total_coinbase = checked_money_add(total_coinbase, out.value, 0)?;
            if out.script_pubkey.is_clean_pq() {
                clean_coinbase = checked_money_add(clean_coinbase, out.value, 0)?;
            } else if out.script_pubkey.is_legacy_spendable() {
                legacy_coinbase = checked_money_add(legacy_coinbase, out.value, 0)?;
            }
        }
        summary.clean_coinbase = clean_coinbase;
        summary.legacy_coinbase = legacy_coinbase;

        let allowed_clean = checked_money_add(self.params.block_subsidy, summary.pq_fees, 0)?;
        let allowed_total = checked_money_add(allowed_clean, summary.legacy_fees, 0)?;
        if total_coinbase > allowed_total {
            return Err(ValidationError::CoinbaseTotalOverflow {
                claimed: total_coinbase,
                allowed: allowed_total,
            });
        }
        if after_cutoff && clean_coinbase > allowed_clean {
            return Err(ValidationError::CoinbaseCleanOverflow {
                claimed: clean_coinbase,
                allowed: allowed_clean,
            });
        }

        // Shared pre-mutation epoch-capacity preflight so `validate_block_softfork` and
        // `apply_block` ALWAYS agree if an epoch-opening block exceeds `max_epoch_leaves` (`2^28`).
        let opens_epoch = if self.should_open_epoch(block.height) {
            let epoch_id = (block.height - self.params.h_start) / self.params.epoch_interval;
            let min_height = if epoch_id == 0 {
                0
            } else {
                self.epochs
                    .get(&(epoch_id - 1))
                    .map(|e| e.snapshot_height + 1)
                    .unwrap_or(0)
            };
            let existing_surviving = self
                .utxos
                .iter()
                .filter(|(op, e)| {
                    !spent_in_block.contains(op)
                        && e.output.script_pubkey.is_enrollment_eligible()
                        && e.creation_height >= min_height
                        && e.creation_height <= block.height
                })
                .count();
            let mut created_surviving = 0usize;
            for tx in &block.transactions {
                let txid = tx.txid();
                for (vout, out) in tx.outputs.iter().enumerate() {
                    if out.script_pubkey.is_enrollment_eligible() {
                        let op = OutPoint {
                            txid,
                            vout: vout as u32,
                        };
                        if !spent_in_block.contains(&op) {
                            created_surviving += 1;
                        }
                    }
                }
            }
            if existing_surviving.saturating_add(created_surviving)
                > self.params.max_epoch_leaves as usize
            {
                return Err(ValidationError::EpochCapacityExceeded);
            }
            Some(epoch_id)
        } else {
            None
        };

        Ok((summary, validated_anchors, opens_epoch))
    }

    /// Validate and apply a block under soft-fork rules, returning `(BlockSummary, BlockUndo)`.
    /// Also triggers Epoch snapshots automatically at `h_start + k * epoch_interval` while
    /// `height < h_cut` and `height + final_signing_buffer <= h_cut`.
    pub fn apply_block(
        &mut self,
        block: &Block,
    ) -> Result<(BlockSummary, BlockUndo), ValidationError> {
        let (summary, mut validated_anchors, opens_epoch) =
            self.validate_block_softfork_internal(block)?;

        let mut undo = BlockUndo {
            prev_height: self.height,
            prev_tip_hash: self.tip_hash,
            spent_utxos: Vec::new(),
            created_outpoints: Vec::new(),
            bound_utxos: Vec::new(),
            prev_pool_count: self.pool_roots.len(),
            created_epoch: None,
        };

        // Apply coinbase outputs first (tx_idx = 0, is_coinbase = true).
        let cb_txid = block.transactions[0].txid();
        for (vout, out) in block.transactions[0].outputs.iter().enumerate() {
            if !out.script_pubkey.is_unspendable() {
                let mut canonical_out = out.clone();
                canonical_out.script_pubkey = canonical_out.script_pubkey.canonicalize_wire();
                let op = OutPoint {
                    txid: cb_txid,
                    vout: vout as u32,
                };
                let prev = self.utxos.insert(
                    op,
                    UtxoEntry {
                        output: canonical_out,
                        creation_height: block.height,
                        is_coinbase: true,
                        first_pool: None,
                    },
                );
                debug_assert!(prev.is_none(), "BIP-30 freshness prevents overwrite");
                undo.created_outpoints.push(op);
            }
        }

        // Apply all non-coinbase transactions in order.
        for (tx_idx, tx) in block.transactions.iter().enumerate().skip(1) {
            for inp in &tx.inputs {
                let removed = self.utxos.remove(&inp.prevout).expect("validated utxo");
                undo.spent_utxos.push((inp.prevout, removed));
            }

            // Apply the exact validated First-Pool-Wins binding plan (skips PoolId allocation when
            // `newly_bound` is empty so redundant anchors cannot exhaust the `u16` PoolId space).
            if let Some(plan) = validated_anchors.remove(&tx_idx) {
                if !plan.newly_bound.is_empty() {
                    let new_pool_id = self.pool_roots.len() as PoolId;
                    self.pool_roots.push(plan.pool_root);
                    for (op, idx) in plan.newly_bound {
                        let u = self
                            .utxos
                            .get_mut(&op)
                            .expect("validated live binding target");
                        debug_assert!(u.first_pool.is_none());
                        u.first_pool = Some(PoolBinding {
                            pool_id: new_pool_id,
                            epoch_index: idx,
                        });
                        undo.bound_utxos.push(op);
                    }
                    self.pool_sequence.push((
                        new_pool_id,
                        block.height,
                        plan.epoch_id,
                        plan.pool_root,
                        plan.decoded_count,
                    ));
                }
            }

            let txid = tx.txid();
            for (vout, out) in tx.outputs.iter().enumerate() {
                if !out.script_pubkey.is_unspendable() {
                    let mut canonical_out = out.clone();
                    canonical_out.script_pubkey = canonical_out.script_pubkey.canonicalize_wire();
                    let op = OutPoint {
                        txid,
                        vout: vout as u32,
                    };
                    let prev = self.utxos.insert(
                        op,
                        UtxoEntry {
                            output: canonical_out,
                            creation_height: block.height,
                            is_coinbase: false,
                            first_pool: None,
                        },
                    );
                    debug_assert!(prev.is_none(), "BIP-30 freshness prevents overwrite");
                    undo.created_outpoints.push(op);
                }
            }
        }

        self.height = block.height;
        self.tip_hash = block.block_hash();

        // Trigger canonical Epoch snapshot if scheduled (pre-checked within `2^28` capacity above).
        if let Some(epoch_id) = opens_epoch {
            let snap = self
                .try_take_epoch_snapshot(epoch_id)
                .expect("pre-checked epoch capacity within 2^28");
            self.epochs.insert(epoch_id, snap);
            undo.created_epoch = Some(epoch_id);
        }

        Ok((summary, undo))
    }

    /// Exactly revert a previously applied block (reorg support).
    /// Restores `spent_utxos` BEFORE removing `created_outpoints` so intrablock CPFP outputs
    /// (created and spent within the same block) are cleanly purged rather than resurrected.
    pub fn revert_block(&mut self, undo: BlockUndo) {
        if let Some(eid) = undo.created_epoch {
            self.epochs.remove(&eid);
        }
        // Truncate pool_roots and pool_sequence back to prior count.
        self.pool_roots.truncate(undo.prev_pool_count);
        self.pool_sequence.truncate(undo.prev_pool_count);
        // Restore spent UTXOs first (in reverse order).
        for (op, entry) in undo.spent_utxos.into_iter().rev() {
            self.utxos.insert(op, entry);
        }
        // Then remove ALL outputs created during this block (including intrablock CPFP outputs!).
        for op in undo.created_outpoints.into_iter().rev() {
            self.utxos.remove(&op);
        }
        // Clear First-Pool-Wins bindings that transitioned `None -> Some(binding)` during this block.
        for op in undo.bound_utxos {
            if let Some(u) = self.utxos.get_mut(&op) {
                u.first_pool = None;
            }
        }
        self.height = undo.prev_height;
        self.tip_hash = undo.prev_tip_hash;
    }
}

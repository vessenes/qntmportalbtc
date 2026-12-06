//! Typed JSON wire protocol for the Quantum Portal Signing Pool HTTP API.
//!
//! Notice what NEVER appears in any wire request:
//! - NO `Tx_portal`
//! - NO legacy ECDSA or Schnorr signature
//! - NO legacy public key (for hidden-key `P2PKH` / `P2WPKH` UTXOs)

use qntmportal_sim::types::{Hash32, MerkleProof, MerkleProofStep, OutPoint, SmtProof};
use serde::{Deserialize, Serialize};

use crate::admission::{AdmissionPolicy, AdmissionTicket};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PoolPhase {
    OpenRound1,
    OpenRound2,
    Finalized,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PoolInfoResponse {
    pub session_id: String,
    pub chain_id: String,
    pub phase: PoolPhase,
    pub epoch_id: u32,
    pub epoch_root: String,
    pub epoch_size: u32,
    pub h_cut: u32,
    pub min_utxo_sats: u64,
    pub max_participants: usize,
    pub admission_policy: AdmissionPolicy,
    pub pow_difficulty_bits: u8,
    pub round1_count: usize,
    pub round2_count: usize,
    pub pool_root: Option<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct WireMerkleStep {
    pub sibling: String,
    pub sibling_is_right: bool,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct WireMerkleProof {
    pub leaf_index: usize,
    pub steps: Vec<WireMerkleStep>,
}

impl From<&MerkleProof> for WireMerkleProof {
    fn from(p: &MerkleProof) -> Self {
        Self {
            leaf_index: p.leaf_index,
            steps: p
                .steps
                .iter()
                .map(|s| WireMerkleStep {
                    sibling: hex::encode(s.sibling),
                    sibling_is_right: s.sibling_is_right,
                })
                .collect(),
        }
    }
}

impl TryFrom<&WireMerkleProof> for MerkleProof {
    type Error = String;

    fn try_from(w: &WireMerkleProof) -> Result<Self, Self::Error> {
        let mut steps = Vec::with_capacity(w.steps.len());
        for s in &w.steps {
            steps.push(MerkleProofStep {
                sibling: decode_hash32(&s.sibling)?,
                sibling_is_right: s.sibling_is_right,
            });
        }
        Ok(MerkleProof {
            leaf_index: w.leaf_index,
            steps,
        })
    }
}

/// Wire encoding of a canonical compressed 28-level Sparse Merkle Tree proof (`R_pool`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct WireSmtProof {
    pub epoch_index: u32,
    pub non_empty_mask: u32,
    pub siblings: Vec<String>,
}

impl From<&SmtProof> for WireSmtProof {
    fn from(p: &SmtProof) -> Self {
        Self {
            epoch_index: p.epoch_index,
            non_empty_mask: p.non_empty_mask,
            siblings: p.siblings.iter().map(hex::encode).collect(),
        }
    }
}

impl TryFrom<&WireSmtProof> for SmtProof {
    type Error = String;

    fn try_from(w: &WireSmtProof) -> Result<Self, Self::Error> {
        if w.siblings.len() > qntmportal_sim::merkle::SMT_DEPTH {
            return Err(format!("too many SMT siblings: {}", w.siblings.len()));
        }
        let mut siblings = Vec::with_capacity(w.siblings.len());
        for s in &w.siblings {
            siblings.push(decode_hash32(s)?);
        }
        let proof = SmtProof {
            epoch_index: w.epoch_index,
            non_empty_mask: w.non_empty_mask,
            siblings,
        };
        proof.validate_shape().map_err(|e| e.to_string())?;
        Ok(proof)
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct EpochProofResponse {
    pub epoch_id: u32,
    pub epoch_index: u32,
    pub epoch_root: String,
    pub txid: String,
    pub vout: u32,
    pub amount_sats: u64,
    pub merkle_proof: WireMerkleProof,
}

/// Round-1 unsigned commitment submission.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Round1Request {
    pub epoch_index: u32,
    pub txid: String,
    pub vout: u32,
    pub wots_pk_hash: String,
    pub ticket: AdmissionTicket,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Round1Response {
    pub accepted: bool,
    pub epoch_index: u32,
    pub round1_count: usize,
    pub phase: PoolPhase,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Round1ProofResponse {
    pub epoch_index: u32,
    pub pool_root: String,
    pub smt_proof: WireSmtProof,
}

/// Round-2 client-side ZK proof submission (NEVER contains `Tx_portal` or legacy sig!).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Round2Request {
    pub epoch_id: u32,
    pub epoch_index: u32,
    pub txid: String,
    pub vout: u32,
    pub wots_pk_hash: String,
    pub pool_root: String,
    pub h_cut: u32,
    pub stark_attestation: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Round2Response {
    pub accepted: bool,
    pub epoch_index: u32,
    pub round2_count: usize,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CloseRound1Response {
    pub phase: PoolPhase,
    pub pool_root: String,
    pub round1_count: usize,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FinalizeResultResponse {
    pub session_id: String,
    pub epoch_id: u32,
    pub pool_root: String,
    pub anchor_txid: String,
    pub anchor_wtxid: String,
    pub anchor_vbytes: usize,
    pub anchor_weight: usize,
    pub bitmask_delta_bytes: usize,
    /// Hex-encoded canonical Golomb-Rice `bitmask_delta` (lossless compact encoding of all
    /// surviving `epoch_index` values; stays ~150 KB even for 1M+ participants).
    pub bitmask_delta_hex: String,
    pub stark_proof_bytes: usize,
    pub round1_admitted: usize,
    pub round2_survived: usize,
    pub round2_dropouts: usize,
    /// Inline surviving indices for convenience when `round2_survived <= 50_000`; empty with
    /// `committed_indices_truncated = true` for massive pools so JSON stays well under 8 MiB.
    pub committed_indices: Vec<u32>,
    pub committed_indices_truncated: bool,
    pub anchor_tx_hex: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ErrorResponse {
    pub error: String,
}

pub fn decode_hash32(s: &str) -> Result<Hash32, String> {
    let bytes = hex::decode(s).map_err(|e| format!("invalid hex: {}", e))?;
    if bytes.len() != 32 {
        return Err(format!("expected 32 bytes, got {}", bytes.len()));
    }
    let mut out = [0u8; 32];
    out.copy_from_slice(&bytes);
    Ok(out)
}

pub fn decode_outpoint(txid_hex: &str, vout: u32) -> Result<OutPoint, String> {
    Ok(OutPoint {
        txid: decode_hash32(txid_hex)?,
        vout,
    })
}

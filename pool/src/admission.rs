//! Anti-spam admission tickets for permissionless Signing Pools.
//!
//! Protects public Signing Pools against Round-1 Sybil/bloat DoS using either:
//! 1. **Hashcash SHA-256 Proof-of-Work (`PowTicket`)**: requires `difficulty_bits` leading
//!    zero bits on `SHA256("QuantumPortal/pool-ticket-v0" || session_id || outpoint || wots_pk_hash || nonce)`.
//!    Free, anonymous, Tor-friendly, zero payment setup required.
//! 2. **Lightning / Ecash Preimage Ticket (`PaymentPreimage`)**: proves payment of a pool-issued
//!    invoice `payment_hash = SHA256(preimage)`, permanently replay-protected across retries and
//!    optionally bound to a specific `(outpoint, wots_pk_hash)` commitment.

use std::collections::{HashMap, HashSet};

use qntmportal_sim::types::{Hash32, OutPoint};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum AdmissionTicket {
    /// Free/open pool (testing or private institutional pools).
    None,
    /// Hashcash SHA-256 PoW stamp bound to `(session_id, outpoint, wots_pk_hash)`.
    Pow { nonce: u64 },
    /// Lightning BOLT11/BOLT12 payment preimage (`SHA256(preimage) == invoice_payment_hash`).
    LightningPreimage { preimage_hex: String },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum AdmissionPolicy {
    /// Open admission (no PoW or payment required; still checks Epoch/dust/First-Pool-Wins).
    Open,
    /// Require at least `difficulty_bits` leading zero bits on ticket hash.
    HashcashPow { difficulty_bits: u8 },
    /// Require a valid unused preimage matching an issued Lightning `payment_hash`.
    LightningInvoice,
    /// Accept EITHER a valid Hashcash PoW stamp OR a valid Lightning preimage.
    PowOrLightning { difficulty_bits: u8 },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AdmissionError {
    MissingTicket,
    InsufficientPow { required_bits: u8, got_bits: u8 },
    PowWorkBudgetExceeded { max_attempts: u64 },
    InvalidPreimageHex,
    UnknownOrUsedInvoice,
    InvoiceBindingMismatch,
}

impl std::fmt::Display for AdmissionError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:?}", self)
    }
}

impl std::error::Error for AdmissionError {}

/// Optional commitment binding attached to an issued Lightning invoice to prevent bearer theft.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InvoiceBinding {
    pub outpoint: OutPoint,
    pub wots_pk_hash: Hash32,
}

/// Compute the deterministic ticket digest bound to `(session_id, outpoint, wots_pk_hash, nonce)`.
pub fn pow_ticket_hash(
    session_id: &Hash32,
    outpoint: &OutPoint,
    wots_pk_hash: &Hash32,
    nonce: u64,
) -> Hash32 {
    let mut h = Sha256::new();
    h.update(b"QuantumPortal/pool-ticket-v0");
    h.update(session_id);
    h.update(outpoint.to_bytes());
    h.update(wots_pk_hash);
    h.update(nonce.to_le_bytes());
    let d = h.finalize();
    let mut out = [0u8; 32];
    out.copy_from_slice(&d);
    out
}

/// Count leading zero bits in a 32-byte digest.
pub fn leading_zero_bits(hash: &Hash32) -> u8 {
    let mut count: u8 = 0;
    for &b in hash {
        if b == 0 {
            count = count.saturating_add(8);
        } else {
            count = count.saturating_add(b.leading_zeros() as u8);
            break;
        }
    }
    count
}

/// Maximum outstanding unspent Lightning invoices retained in memory per session.
pub const MAX_UNSPENT_INVOICES: usize = 1_000_000;

/// Bounded, resumable client-side PoW solver with explicit `(start_nonce, max_attempts)` budget
/// and non-wrapping nonce arithmetic. Honors `max_attempts == 0` when `difficulty_bits > 0`.
pub fn try_solve_pow_ticket_from(
    session_id: &Hash32,
    outpoint: &OutPoint,
    wots_pk_hash: &Hash32,
    difficulty_bits: u8,
    start_nonce: u64,
    max_attempts: u64,
) -> Result<AdmissionTicket, AdmissionError> {
    if difficulty_bits == 0 {
        return Ok(AdmissionTicket::Pow { nonce: start_nonce });
    }
    if max_attempts == 0 {
        return Err(AdmissionError::PowWorkBudgetExceeded { max_attempts: 0 });
    }
    for offset in 0..max_attempts {
        let Some(nonce) = start_nonce.checked_add(offset) else {
            return Err(AdmissionError::PowWorkBudgetExceeded {
                max_attempts: offset,
            });
        };
        let h = pow_ticket_hash(session_id, outpoint, wots_pk_hash, nonce);
        if leading_zero_bits(&h) >= difficulty_bits {
            return Ok(AdmissionTicket::Pow { nonce });
        }
    }
    Err(AdmissionError::PowWorkBudgetExceeded { max_attempts })
}

/// Bounded client-side PoW solver starting at nonce `0` with explicit work budget.
pub fn try_solve_pow_ticket(
    session_id: &Hash32,
    outpoint: &OutPoint,
    wots_pk_hash: &Hash32,
    difficulty_bits: u8,
    max_attempts: u64,
) -> Result<AdmissionTicket, AdmissionError> {
    try_solve_pow_ticket_from(
        session_id,
        outpoint,
        wots_pk_hash,
        difficulty_bits,
        0,
        max_attempts,
    )
}

/// Convenience wrapper for low-difficulty test/demo solving (bounded to 16M attempts).
pub fn solve_pow_ticket(
    session_id: &Hash32,
    outpoint: &OutPoint,
    wots_pk_hash: &Hash32,
    difficulty_bits: u8,
) -> AdmissionTicket {
    try_solve_pow_ticket(session_id, outpoint, wots_pk_hash, difficulty_bits, 16_777_216)
        .expect("PoW solved within work budget")
}

/// Server-side admission verifier tracking issued & permanently consumed Lightning invoice hashes.
pub struct AdmissionGate {
    pub session_id: Hash32,
    pub policy: AdmissionPolicy,
    /// Unspent Lightning invoice payment hashes (`SHA256(preimage)`) -> optional commitment binding.
    unspent_invoices: HashMap<Hash32, Option<InvoiceBinding>>,
    /// Permanently consumed payment hashes so invoice re-registration retries can NEVER reopen replay.
    consumed_invoices: HashSet<Hash32>,
}

impl AdmissionGate {
    pub fn new(session_id: Hash32, policy: AdmissionPolicy) -> Self {
        Self {
            session_id,
            policy,
            unspent_invoices: HashMap::new(),
            consumed_invoices: HashSet::new(),
        }
    }

    /// Register a newly paid/issued Lightning invoice `payment_hash` (`SHA256(preimage)`),
    /// optionally bound to a specific `(outpoint, wots_pk_hash)` to prevent bearer transfer.
    /// - Returns `false` if `payment_hash` was already consumed (prevents replay on retry).
    /// - Idempotent (`true`) if `payment_hash` is already registered with the EXACT SAME `binding`.
    /// - Returns `false` if `payment_hash` is already registered with a DIFFERENT `binding`
    ///   (prevents accidentally weakening or reassigning an existing invoice binding) or if the
    ///   outstanding unspent invoice table is full.
    pub fn register_invoice(
        &mut self,
        payment_hash: Hash32,
        binding: Option<InvoiceBinding>,
    ) -> bool {
        if self.consumed_invoices.contains(&payment_hash) {
            return false;
        }
        if let Some(existing) = self.unspent_invoices.get(&payment_hash) {
            return *existing == binding;
        }
        if self.unspent_invoices.len() >= MAX_UNSPENT_INVOICES {
            return false;
        }
        self.unspent_invoices.insert(payment_hash, binding);
        true
    }

    pub fn pow_difficulty_bits(&self) -> u8 {
        match self.policy {
            AdmissionPolicy::HashcashPow { difficulty_bits }
            | AdmissionPolicy::PowOrLightning { difficulty_bits } => difficulty_bits,
            AdmissionPolicy::Open | AdmissionPolicy::LightningInvoice => 0,
        }
    }

    /// Validate and (for Lightning preimages) atomically consume an admission ticket.
    pub fn verify_and_consume(
        &mut self,
        outpoint: &OutPoint,
        wots_pk_hash: &Hash32,
        ticket: &AdmissionTicket,
    ) -> Result<(), AdmissionError> {
        match (&self.policy, ticket) {
            (AdmissionPolicy::Open, _) => Ok(()),
            (AdmissionPolicy::HashcashPow { difficulty_bits }, AdmissionTicket::Pow { nonce }) => {
                let h = pow_ticket_hash(&self.session_id, outpoint, wots_pk_hash, *nonce);
                let got = leading_zero_bits(&h);
                if got < *difficulty_bits {
                    return Err(AdmissionError::InsufficientPow {
                        required_bits: *difficulty_bits,
                        got_bits: got,
                    });
                }
                Ok(())
            }
            (AdmissionPolicy::HashcashPow { .. }, _) => Err(AdmissionError::MissingTicket),
            (
                AdmissionPolicy::LightningInvoice,
                AdmissionTicket::LightningPreimage { preimage_hex },
            ) => self.consume_lightning_preimage(preimage_hex, outpoint, wots_pk_hash),
            (AdmissionPolicy::LightningInvoice, _) => Err(AdmissionError::MissingTicket),
            (
                AdmissionPolicy::PowOrLightning { difficulty_bits },
                AdmissionTicket::Pow { nonce },
            ) => {
                let h = pow_ticket_hash(&self.session_id, outpoint, wots_pk_hash, *nonce);
                let got = leading_zero_bits(&h);
                if got < *difficulty_bits {
                    return Err(AdmissionError::InsufficientPow {
                        required_bits: *difficulty_bits,
                        got_bits: got,
                    });
                }
                Ok(())
            }
            (
                AdmissionPolicy::PowOrLightning { .. },
                AdmissionTicket::LightningPreimage { preimage_hex },
            ) => self.consume_lightning_preimage(preimage_hex, outpoint, wots_pk_hash),
            (AdmissionPolicy::PowOrLightning { .. }, AdmissionTicket::None) => {
                Err(AdmissionError::MissingTicket)
            }
        }
    }

    fn consume_lightning_preimage(
        &mut self,
        preimage_hex: &str,
        outpoint: &OutPoint,
        wots_pk_hash: &Hash32,
    ) -> Result<(), AdmissionError> {
        let bytes = hex::decode(preimage_hex).map_err(|_| AdmissionError::InvalidPreimageHex)?;
        if bytes.len() != 32 {
            return Err(AdmissionError::InvalidPreimageHex);
        }
        let d = Sha256::digest(&bytes);
        let mut payment_hash = [0u8; 32];
        payment_hash.copy_from_slice(&d);
        let Some(binding_opt) = self.unspent_invoices.get(&payment_hash).copied() else {
            return Err(AdmissionError::UnknownOrUsedInvoice);
        };
        if let Some(binding) = binding_opt {
            if binding.outpoint != *outpoint || binding.wots_pk_hash != *wots_pk_hash {
                return Err(AdmissionError::InvoiceBindingMismatch);
            }
        }
        self.unspent_invoices.remove(&payment_hash);
        self.consumed_invoices.insert(payment_hash);
        Ok(())
    }
}

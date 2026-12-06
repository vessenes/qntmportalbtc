//! Trustless HTTP/1.1 Quantum Portal Signing Pool Wallet Client.
//!
//! Enforces strict client-side zero-trust invariants:
//! 1. Round 1 sends ONLY unsigned `(epoch_index, outpoint, wots_pk_hash)` + admission ticket,
//!    bounding client-side PoW work (`max_pow_difficulty_bits`).
//! 2. Before signing anything in Round 2, verifies `/v1/info` against trusted local chain parameters
//!    (`expected_h_cut`, `epoch.epoch_id`, `epoch.root`) AND locally verifies the pool's returned
//!    28-level SMT proof at `epoch_index` against `R_pool` (`SparseMerkleTree::verify`).
//! 3. `prepare_round2` returns `(UserPortalBundle, Round2Request)` BEFORE any network transmit so
//!    the wallet can durably save `UserPortalBundle` prior to calling `submit_round2`.
//! 4. NEVER sends `Tx_portal`, legacy signature, or hidden legacy pubkey to the server!
//! 5. Enforces strict header/body size caps on all HTTP responses to prevent memory-exhaustion DoS.

use std::fmt;
use std::fs::{self, OpenOptions};
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{SocketAddr, TcpStream};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use qntmportal_sim::crypto::{LegacyKeyPair, WotsKeyPair, WotsPublicCommitment};
use qntmportal_sim::merkle::{pool_smt_leaf, SparseMerkleTree};
use qntmportal_sim::pool::{
    client_round2_sign_and_prove_for_chain, default_chain_id, EpochSnapshot, UserPortalBundle,
};
use qntmportal_sim::types::{Hash32, OutPoint, SmtProof};
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};

use crate::admission::{try_solve_pow_ticket_from, AdmissionPolicy, AdmissionTicket};
use crate::wire::{
    CloseRound1Response, EpochProofResponse, ErrorResponse, FinalizeResultResponse,
    PoolInfoResponse, Round1ProofResponse, Round1Request, Round1Response, Round2Request,
    Round2Response, WireSmtProof, decode_hash32,
};

const MAX_CLIENT_LINE_BYTES: usize = 4 * 1024;
const MAX_CLIENT_HEADER_BYTES: usize = 16 * 1024;
const MAX_CLIENT_HEADERS: usize = 64;
const MAX_SMALL_RESPONSE_BYTES: usize = 512 * 1024; // 512 KiB for info/proofs/acks
const MAX_RESULT_RESPONSE_BYTES: usize = 8 * 1024 * 1024; // 8 MiB for finalized anchor hex
const DEFAULT_MAX_POW_DIFFICULTY: u8 = 24;
/// Default attempt budget (`2^27 ≈ 134M`, i.e., 8× expected work at 24 bits -> 99.97% success rate).
const DEFAULT_MAX_POW_ATTEMPTS: u64 = 1u64 << 27;
const CLIENT_RESPONSE_DEADLINE: Duration = Duration::from_secs(20);

#[derive(Debug)]
pub enum ClientError {
    Io(std::io::Error),
    Http { status: u16, message: String },
    Json(String),
    ResponseTooLarge { limit: usize },
    PowDifficultyTooHigh { advertised: u8, max_allowed: u8 },
    PowBudgetExhausted { difficulty_bits: u8, attempts: u64 },
    ChainParameterMismatch(String),
    InvalidPoolSmtProof,
    PersistFailed(String),
    LocalProveFailed(String),
}

impl std::fmt::Display for ClientError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:?}", self)
    }
}

impl std::error::Error for ClientError {}

impl From<std::io::Error> for ClientError {
    fn from(e: std::io::Error) -> Self {
        ClientError::Io(e)
    }
}

/// HTTP/1.1 client communicating with a `PoolServerHandle` over TCP.
///
/// Security:
/// - `Debug` redacts `admin_token`.
/// - `Authorization: Bearer <admin_token>` is attached ONLY to `/v1/admin/*` routes, never leaked
///   on public reads or participant submissions.
#[derive(Clone)]
pub struct PoolClient {
    addr: SocketAddr,
    chain_id: Hash32,
    admin_token: Option<String>,
    max_pow_difficulty_bits: u8,
    max_pow_attempts: u64,
}

impl fmt::Debug for PoolClient {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PoolClient")
            .field("addr", &self.addr)
            .field("chain_id", &hex::encode(self.chain_id))
            .field(
                "admin_token",
                &self.admin_token.as_ref().map(|_| "[REDACTED]"),
            )
            .field("max_pow_difficulty_bits", &self.max_pow_difficulty_bits)
            .field("max_pow_attempts", &self.max_pow_attempts)
            .finish()
    }
}

/// Durable, recoverable on-disk redemption record for a user's `UserPortalBundle`.
/// Contains ONLY the signed `Tx_portal`, public WOTS commitment, and 28-level SMT proof —
/// never stores the user's legacy private key or WOTS master seed.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PersistedPortalBundle {
    pub epoch_id: u32,
    pub epoch_index: u32,
    pub outpoint_txid: String,
    pub outpoint_vout: u32,
    pub pool_root: String,
    pub wots_pub_seed: String,
    pub wots_pk_hash: String,
    pub tx_portal_txid: String,
    pub tx_portal_hex: String,
    pub smt_proof: WireSmtProof,
}

impl PersistedPortalBundle {
    pub fn from_bundle(bundle: &UserPortalBundle) -> Self {
        Self {
            epoch_id: bundle.epoch_id,
            epoch_index: bundle.epoch_index,
            outpoint_txid: hex::encode(bundle.outpoint.txid),
            outpoint_vout: bundle.outpoint.vout,
            pool_root: hex::encode(bundle.pool_root),
            wots_pub_seed: hex::encode(bundle.wots_key.pub_seed),
            wots_pk_hash: hex::encode(bundle.wots_key.pk_hash),
            tx_portal_txid: hex::encode(bundle.tx_portal.txid()),
            tx_portal_hex: hex::encode(bundle.tx_portal.serialize_full()),
            smt_proof: WireSmtProof::from(&bundle.pool_smt_proof),
        }
    }
}

/// Atomically persist a user's `UserPortalBundle` to `<dir>/portal_ep<epoch_id>_idx<epoch_index>.json`
/// via write-temp -> `sync_all` -> atomic `rename` -> directory `sync_all` BEFORE Round-2 submission.
pub fn persist_portal_bundle_atomic(
    dir: &Path,
    bundle: &UserPortalBundle,
) -> Result<PathBuf, String> {
    fs::create_dir_all(dir)
        .map_err(|e| format!("failed to create portal bundle directory: {}", e))?;
    let record = PersistedPortalBundle::from_bundle(bundle);
    let json = serde_json::to_vec_pretty(&record)
        .map_err(|e| format!("failed to serialize portal bundle: {}", e))?;
    let final_path = dir.join(format!(
        "portal_ep{}_idx{}.json",
        bundle.epoch_id, bundle.epoch_index
    ));
    let pid = std::process::id();
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let tmp_path = dir.join(format!(
        ".portal_ep{}_idx{}.{}.{}.tmp",
        bundle.epoch_id, bundle.epoch_index, pid, nanos
    ));
    {
        let mut f = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp_path)
            .map_err(|e| format!("failed to create portal bundle temp file: {}", e))?;
        f.write_all(&json)
            .and_then(|_| f.sync_all())
            .map_err(|e| {
                let _ = fs::remove_file(&tmp_path);
                format!("failed to fsync portal bundle temp file: {}", e)
            })?;
    }
    if let Err(e) = fs::rename(&tmp_path, &final_path) {
        let _ = fs::remove_file(&tmp_path);
        return Err(format!("failed to atomically rename portal bundle: {}", e));
    }
    #[cfg(unix)]
    if let Ok(dir_file) = fs::File::open(dir) {
        let _ = dir_file.sync_all();
    }
    Ok(final_path)
}

/// Load a previously persisted `PersistedPortalBundle` from disk.
pub fn load_portal_bundle(path: &Path) -> Result<PersistedPortalBundle, String> {
    let bytes =
        fs::read(path).map_err(|e| format!("failed to read persisted portal bundle: {}", e))?;
    serde_json::from_slice(&bytes)
        .map_err(|e| format!("failed to parse persisted portal bundle JSON: {}", e))
}

fn is_valid_client_token(tok: &str) -> bool {
    !tok.is_empty()
        && tok.bytes().all(|b| {
            b.is_ascii_alphanumeric()
                || matches!(b, b'-' | b'.' | b'_' | b'~' | b'+' | b'/' | b'=')
        })
}

fn is_valid_client_header_name(name: &str) -> bool {
    !name.is_empty()
        && name.bytes().all(|b| {
            b.is_ascii_alphanumeric()
                || matches!(
                    b,
                    b'!' | b'#'
                        | b'$'
                        | b'%'
                        | b'&'
                        | b'\''
                        | b'*'
                        | b'+'
                        | b'-'
                        | b'.'
                        | b'^'
                        | b'_'
                        | b'`'
                        | b'|'
                        | b'~'
                )
        })
}

fn client_remaining_timeout(deadline: Instant) -> std::io::Result<Duration> {
    let now = Instant::now();
    if now >= deadline {
        return Err(std::io::Error::new(
            std::io::ErrorKind::TimedOut,
            "HTTP client deadline exceeded",
        ));
    }
    Ok(deadline
        .saturating_duration_since(now)
        .max(Duration::from_millis(1)))
}

impl PoolClient {
    pub fn new(addr: SocketAddr) -> Self {
        Self {
            addr,
            chain_id: default_chain_id(),
            admin_token: None,
            max_pow_difficulty_bits: DEFAULT_MAX_POW_DIFFICULTY,
            max_pow_attempts: DEFAULT_MAX_POW_ATTEMPTS,
        }
    }

    pub fn with_admin_token(addr: SocketAddr, admin_token: impl Into<String>) -> Self {
        let tok = admin_token.into();
        assert!(
            is_valid_client_token(&tok),
            "admin_token contains invalid HTTP header characters"
        );
        Self {
            addr,
            chain_id: default_chain_id(),
            admin_token: Some(tok),
            max_pow_difficulty_bits: DEFAULT_MAX_POW_DIFFICULTY,
            max_pow_attempts: DEFAULT_MAX_POW_ATTEMPTS,
        }
    }

    pub fn with_chain_id(mut self, chain_id: Hash32) -> Self {
        self.chain_id = chain_id;
        self
    }

    pub fn with_max_pow_difficulty(mut self, max_bits: u8) -> Self {
        self.max_pow_difficulty_bits = max_bits;
        self
    }

    pub fn with_pow_attempt_budget(mut self, max_attempts: u64) -> Self {
        self.max_pow_attempts = max_attempts;
        self
    }

    pub fn info(&self) -> Result<PoolInfoResponse, ClientError> {
        self.get_json("/v1/info", MAX_SMALL_RESPONSE_BYTES)
    }

    pub fn epoch_proof(&self, epoch_index: u32) -> Result<EpochProofResponse, ClientError> {
        self.get_json(
            &format!("/v1/epoch/{}/proof", epoch_index),
            MAX_SMALL_RESPONSE_BYTES,
        )
    }

    /// Submit a Round-1 request and validate server acknowledgement (`accepted && epoch_index`).
    pub fn submit_round1(&self, req: &Round1Request) -> Result<Round1Response, ClientError> {
        let resp: Round1Response = self.post_json("/v1/round1", req, MAX_SMALL_RESPONSE_BYTES)?;
        if !resp.accepted || resp.epoch_index != req.epoch_index {
            return Err(ClientError::Json(
                "server returned unexpected Round-1 acknowledgement".into(),
            ));
        }
        Ok(resp)
    }

    pub fn close_round1(&self) -> Result<CloseRound1Response, ClientError> {
        self.post_empty("/v1/admin/close-round1", MAX_SMALL_RESPONSE_BYTES)
    }

    pub fn round1_proof(&self, epoch_index: u32) -> Result<Round1ProofResponse, ClientError> {
        self.get_json(
            &format!("/v1/round1/{}/proof", epoch_index),
            MAX_SMALL_RESPONSE_BYTES,
        )
    }

    /// Low-level transport helper that submits a prepared `Round2Request` directly over HTTP
    /// without invoking any persistence hook. Production wallets MUST prefer
    /// `complete_round2_with_persist` (e.g. paired with `persist_portal_bundle_atomic`) so the
    /// redemption bundle is durably saved on disk BEFORE Round-2 transmission.
    pub fn submit_round2(&self, req: &Round2Request) -> Result<Round2Response, ClientError> {
        let resp: Round2Response = self.post_json("/v1/round2", req, MAX_SMALL_RESPONSE_BYTES)?;
        if !resp.accepted || resp.epoch_index != req.epoch_index {
            return Err(ClientError::Json(
                "server returned unexpected Round-2 acknowledgement".into(),
            ));
        }
        Ok(resp)
    }

    pub fn finalize(&self) -> Result<FinalizeResultResponse, ClientError> {
        self.post_empty("/v1/admin/finalize", MAX_RESULT_RESPONSE_BYTES)
    }

    pub fn result(&self) -> Result<FinalizeResultResponse, ClientError> {
        self.get_json("/v1/result", MAX_RESULT_RESPONSE_BYTES)
    }

    /// Complete Round 1 for a user's UTXO starting from `start_nonce`: derives ONLY the public
    /// `WotsPublicCommitment` (never exposing a second live signing handle!), respects client-side
    /// PoW difficulty & attempt budgets, and submits unsigned `(index, op, wots_pk_hash)`.
    pub fn join_round1_from_nonce(
        &self,
        epoch_index: u32,
        outpoint: OutPoint,
        wots_master_seed: Hash32,
        custom_ticket: Option<AdmissionTicket>,
        start_nonce: u64,
    ) -> Result<(WotsPublicCommitment, Round1Response), ClientError> {
        let info = self.info()?;
        let session_id = decode_hash32(&info.session_id).map_err(ClientError::Json)?;
        let wots_pub = WotsKeyPair::derive_public_commitment(wots_master_seed, outpoint);

        let ticket = match custom_ticket {
            Some(t) => t,
            None => match info.admission_policy {
                AdmissionPolicy::Open | AdmissionPolicy::LightningInvoice => AdmissionTicket::None,
                AdmissionPolicy::HashcashPow { difficulty_bits }
                | AdmissionPolicy::PowOrLightning { difficulty_bits } => {
                    if difficulty_bits > self.max_pow_difficulty_bits {
                        return Err(ClientError::PowDifficultyTooHigh {
                            advertised: difficulty_bits,
                            max_allowed: self.max_pow_difficulty_bits,
                        });
                    }
                    try_solve_pow_ticket_from(
                        &session_id,
                        &outpoint,
                        &wots_pub.pk_hash,
                        difficulty_bits,
                        start_nonce,
                        self.max_pow_attempts,
                    )
                    .map_err(|_| ClientError::PowBudgetExhausted {
                        difficulty_bits,
                        attempts: self.max_pow_attempts,
                    })?
                }
            },
        };

        let req = Round1Request {
            epoch_index,
            txid: hex::encode(outpoint.txid),
            vout: outpoint.vout,
            wots_pk_hash: hex::encode(wots_pub.pk_hash),
            ticket,
        };
        let resp = self.submit_round1(&req)?;
        Ok((wots_pub, resp))
    }

    /// Complete Round 1 starting from nonce `0` (returns public `WotsPublicCommitment` only).
    pub fn join_round1(
        &self,
        epoch_index: u32,
        outpoint: OutPoint,
        wots_master_seed: Hash32,
        custom_ticket: Option<AdmissionTicket>,
    ) -> Result<(WotsPublicCommitment, Round1Response), ClientError> {
        self.join_round1_from_nonce(epoch_index, outpoint, wots_master_seed, custom_ticket, 0)
    }

    /// Trustless Round-2 local preparation (Step 1 of 2 — call BEFORE transmitting `Round2Request`!):
    /// 1. Validates `/v1/info` against locally trusted `expected_h_cut`, `epoch.epoch_id`,
    ///    `epoch.root`, and optional pinned `expected_pool_root`.
    /// 2. Fetches `/v1/round1/{epoch_index}/proof` and verifies the 28-level SMT proof at exact
    ///    slot `epoch_index` against `R_pool` BEFORE touching the user's legacy private key!
    /// 3. Signs `Tx_portal` (`nLockTime = expected_h_cut`) and produces `(UserPortalBundle, Round2Request)`.
    ///
    /// Callers SHOULD durably persist `UserPortalBundle` to storage BEFORE calling `submit_round2(&req)`.
    pub fn prepare_round2(
        &self,
        epoch: &EpochSnapshot,
        epoch_index: u32,
        legacy_key: &LegacyKeyPair,
        wots_master_seed: Hash32,
        expected_h_cut: u32,
        expected_pool_root: Option<Hash32>,
    ) -> Result<(UserPortalBundle, Round2Request), ClientError> {
        let info = self.info()?;
        let info_chain_id = decode_hash32(&info.chain_id).map_err(ClientError::Json)?;
        if info_chain_id != self.chain_id {
            return Err(ClientError::ChainParameterMismatch(format!(
                "pool advertised chain_id={} != locally trusted chain_id={}",
                info.chain_id,
                hex::encode(self.chain_id)
            )));
        }
        if info.h_cut != expected_h_cut {
            return Err(ClientError::ChainParameterMismatch(format!(
                "pool advertised h_cut={} != trusted h_cut={}",
                info.h_cut, expected_h_cut
            )));
        }
        if info.epoch_id != epoch.epoch_id {
            return Err(ClientError::ChainParameterMismatch(format!(
                "pool advertised epoch_id={} != local epoch_id={}",
                info.epoch_id, epoch.epoch_id
            )));
        }
        let info_epoch_root = decode_hash32(&info.epoch_root).map_err(ClientError::Json)?;
        if info_epoch_root != epoch.root {
            return Err(ClientError::ChainParameterMismatch(
                "pool advertised epoch_root does not match local consensus EpochSnapshot".into(),
            ));
        }

        let proof_resp = self.round1_proof(epoch_index)?;
        if proof_resp.epoch_index != epoch_index {
            return Err(ClientError::InvalidPoolSmtProof);
        }
        let pool_root = decode_hash32(&proof_resp.pool_root).map_err(ClientError::Json)?;
        if let Some(info_root_hex) = &info.pool_root {
            let info_root = decode_hash32(info_root_hex).map_err(ClientError::Json)?;
            if info_root != pool_root {
                return Err(ClientError::ChainParameterMismatch(
                    "pool_root mismatch between /v1/info and /v1/round1/proof".into(),
                ));
            }
        }
        if let Some(pinned) = expected_pool_root {
            if pinned != pool_root {
                return Err(ClientError::ChainParameterMismatch(
                    "pool_root does not match caller-pinned Round-1 root".into(),
                ));
            }
        }

        let smt_proof = SmtProof::try_from(&proof_resp.smt_proof).map_err(ClientError::Json)?;
        if smt_proof.epoch_index != epoch_index {
            return Err(ClientError::InvalidPoolSmtProof);
        }

        let rec = epoch
            .entries
            .get(epoch_index as usize)
            .ok_or_else(|| ClientError::LocalProveFailed("epoch index out of bounds".into()))?;
        let wots_pub = WotsKeyPair::derive_public_commitment(wots_master_seed, rec.outpoint);

        // Trustless check #1: verify unique-slot 28-level SMT leaf at `epoch_index` BEFORE signing!
        let leaf = pool_smt_leaf(epoch_index, &rec.outpoint, &wots_pub.pk_hash);
        if !SparseMerkleTree::verify(&leaf, &smt_proof, &pool_root) {
            return Err(ClientError::InvalidPoolSmtProof);
        }

        // Local signing & 1-sig ZK proving using TRUSTED `(self.chain_id, expected_h_cut)` (`Tx_portal` stays local!).
        let (bundle, client_proof) = client_round2_sign_and_prove_for_chain(
            self.chain_id,
            epoch,
            epoch_index,
            legacy_key,
            wots_master_seed,
            pool_root,
            smt_proof,
            expected_h_cut,
        )
        .map_err(|e| ClientError::LocalProveFailed(format!("{:?}", e)))?;

        let req = Round2Request {
            epoch_id: client_proof.epoch_id,
            epoch_index: client_proof.epoch_index,
            txid: hex::encode(client_proof.outpoint.txid),
            vout: client_proof.outpoint.vout,
            wots_pk_hash: hex::encode(client_proof.wots_pk_hash),
            pool_root: hex::encode(client_proof.pool_root),
            h_cut: client_proof.h_cut,
            stark_attestation: hex::encode(client_proof.attestation_bytes()),
        };
        Ok((bundle, req))
    }

    /// Safe Round-2 wrapper that prepares, invokes the caller's mandatory fallible durable-save
    /// hook BEFORE transmitting anything over the network, and only then submits `Round2Request`.
    /// If `persist_bundle` fails, zero network requests are sent; if `submit_round2` fails after
    /// persistence, the saved bundle remains safely recoverable by the caller!
    #[allow(clippy::too_many_arguments)]
    pub fn complete_round2_with_persist<F>(
        &self,
        epoch: &EpochSnapshot,
        epoch_index: u32,
        legacy_key: &LegacyKeyPair,
        wots_master_seed: Hash32,
        expected_h_cut: u32,
        expected_pool_root: Option<Hash32>,
        persist_bundle: F,
    ) -> Result<(UserPortalBundle, Round2Response), ClientError>
    where
        F: FnOnce(&UserPortalBundle) -> Result<(), String>,
    {
        let (bundle, req) = self.prepare_round2(
            epoch,
            epoch_index,
            legacy_key,
            wots_master_seed,
            expected_h_cut,
            expected_pool_root,
        )?;
        persist_bundle(&bundle).map_err(ClientError::PersistFailed)?;
        let resp = self.submit_round2(&req)?;
        Ok((bundle, resp))
    }

    fn get_json<T: DeserializeOwned>(
        &self,
        path: &str,
        max_body_bytes: usize,
    ) -> Result<T, ClientError> {
        self.raw_request("GET", path, None, max_body_bytes)
    }

    fn post_empty<T: DeserializeOwned>(
        &self,
        path: &str,
        max_body_bytes: usize,
    ) -> Result<T, ClientError> {
        self.raw_request("POST", path, Some(b"{}"), max_body_bytes)
    }

    fn post_json<Req: Serialize, Resp: DeserializeOwned>(
        &self,
        path: &str,
        body: &Req,
        max_body_bytes: usize,
    ) -> Result<Resp, ClientError> {
        let bytes = serde_json::to_vec(body).map_err(|e| ClientError::Json(e.to_string()))?;
        self.raw_request("POST", path, Some(&bytes), max_body_bytes)
    }

    fn raw_request<Resp: DeserializeOwned>(
        &self,
        method: &str,
        path: &str,
        body: Option<&[u8]>,
        max_body_bytes: usize,
    ) -> Result<Resp, ClientError> {
        let deadline = Instant::now() + CLIENT_RESPONSE_DEADLINE;
        let connect_timeout = client_remaining_timeout(deadline)?.min(Duration::from_secs(5));
        let mut stream = TcpStream::connect_timeout(&self.addr, connect_timeout)?;
        let rem = client_remaining_timeout(deadline)?;
        stream.set_read_timeout(Some(rem))?;
        stream.set_write_timeout(Some(rem))?;

        let body_bytes = body.unwrap_or(&[]);
        // Attach admin Bearer credential ONLY on `/v1/admin/*` routes (never leak on public routes!).
        let auth_hdr = if path.starts_with("/v1/admin/") {
            match &self.admin_token {
                Some(tok) => format!("Authorization: Bearer {}\r\n", tok),
                None => String::new(),
            }
        } else {
            String::new()
        };
        let header = format!(
            "{} {} HTTP/1.1\r\nHost: {}\r\n{}Content-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
            method,
            path,
            self.addr,
            auth_hdr,
            body_bytes.len()
        );
        stream.set_write_timeout(Some(client_remaining_timeout(deadline)?))?;
        stream.write_all(header.as_bytes())?;
        if !body_bytes.is_empty() {
            stream.set_write_timeout(Some(client_remaining_timeout(deadline)?))?;
            stream.write_all(body_bytes)?;
        }
        stream.set_write_timeout(Some(client_remaining_timeout(deadline)?))?;
        stream.flush()?;

        let mut reader = BufReader::new(stream);
        let status_line =
            read_client_line_bounded_with_deadline(&mut reader, MAX_CLIENT_LINE_BYTES, deadline)?
                .ok_or_else(|| ClientError::Json("empty HTTP response".into()))?;
        let mut sl_parts = status_line.split_whitespace();
        let proto = sl_parts.next().unwrap_or("");
        if !proto.starts_with("HTTP/1.") {
            return Err(ClientError::Json(format!(
                "unsupported HTTP version in status line: {}",
                status_line.trim()
            )));
        }
        let status: u16 = sl_parts
            .next()
            .and_then(|s| s.parse().ok())
            .ok_or_else(|| ClientError::Json(format!("bad status line: {}", status_line.trim())))?;

        let mut content_length: Option<usize> = None;
        let mut header_bytes = status_line.len();
        let mut header_count = 0usize;
        loop {
            let Some(line) = read_client_line_bounded_with_deadline(
                &mut reader,
                MAX_CLIENT_LINE_BYTES,
                deadline,
            )?
            else {
                return Err(ClientError::Json(
                    "truncated HTTP response headers".into(),
                ));
            };
            if line == "\r\n" || line == "\n" {
                break;
            }
            header_count += 1;
            header_bytes += line.len();
            if header_count > MAX_CLIENT_HEADERS || header_bytes > MAX_CLIENT_HEADER_BYTES {
                return Err(ClientError::ResponseTooLarge {
                    limit: MAX_CLIENT_HEADER_BYTES,
                });
            }
            let Some((name, val)) = line.split_once(':') else {
                return Err(ClientError::Json("malformed response header".into()));
            };
            if !is_valid_client_header_name(name) {
                return Err(ClientError::Json(
                    "invalid response header field-name syntax".into(),
                ));
            }
            let val = val.trim();
            if name.eq_ignore_ascii_case("transfer-encoding") {
                return Err(ClientError::Json(
                    "Transfer-Encoding responses are not supported".into(),
                ));
            }
            if name.eq_ignore_ascii_case("content-length") {
                if val.is_empty() || !val.bytes().all(|b| b.is_ascii_digit()) {
                    return Err(ClientError::Json("invalid response Content-Length".into()));
                }
                let parsed = val
                    .parse::<usize>()
                    .map_err(|_| ClientError::Json("invalid response Content-Length".into()))?;
                if let Some(prev) = content_length {
                    if prev != parsed {
                        return Err(ClientError::Json(
                            "conflicting response Content-Length headers".into(),
                        ));
                    }
                }
                content_length = Some(parsed);
            }
        }

        let mut resp_body = Vec::new();
        if let Some(len) = content_length {
            if len > max_body_bytes {
                return Err(ClientError::ResponseTooLarge {
                    limit: max_body_bytes,
                });
            }
            resp_body.resize(len, 0);
            read_client_exact_with_deadline(&mut reader, &mut resp_body, deadline)?;
        } else {
            // Bounded read to EOF with per-read absolute deadline enforcement!
            read_client_to_eof_bounded_with_deadline(
                &mut reader,
                &mut resp_body,
                max_body_bytes,
                deadline,
            )?;
        }

        if (200..300).contains(&status) {
            serde_json::from_slice(&resp_body).map_err(|e| ClientError::Json(e.to_string()))
        } else {
            let msg = serde_json::from_slice::<ErrorResponse>(&resp_body)
                .map(|e| e.error)
                .unwrap_or_else(|_| String::from_utf8_lossy(&resp_body).to_string());
            Err(ClientError::Http {
                status,
                message: msg,
            })
        }
    }
}

fn read_client_line_bounded_with_deadline(
    reader: &mut BufReader<TcpStream>,
    max_bytes: usize,
    deadline: Instant,
) -> Result<Option<String>, ClientError> {
    let mut buf = Vec::new();
    loop {
        reader
            .get_ref()
            .set_read_timeout(Some(client_remaining_timeout(deadline)?))?;
        let avail = reader.fill_buf()?;
        if avail.is_empty() {
            if buf.is_empty() {
                return Ok(None);
            }
            return Err(ClientError::Json("truncated HTTP response line".into()));
        }
        if let Some(pos) = avail.iter().position(|&b| b == b'\n') {
            let take = pos + 1;
            if buf.len() + take > max_bytes {
                return Err(ClientError::ResponseTooLarge { limit: max_bytes });
            }
            buf.extend_from_slice(&avail[..take]);
            reader.consume(take);
            let s = String::from_utf8(buf)
                .map_err(|_| ClientError::Json("non-UTF8 HTTP response header".into()))?;
            return Ok(Some(s));
        } else {
            let take = avail.len();
            if buf.len() + take > max_bytes {
                return Err(ClientError::ResponseTooLarge { limit: max_bytes });
            }
            buf.extend_from_slice(avail);
            reader.consume(take);
        }
    }
}

fn read_client_exact_with_deadline(
    reader: &mut BufReader<TcpStream>,
    buf: &mut [u8],
    deadline: Instant,
) -> Result<(), ClientError> {
    let mut offset = 0;
    while offset < buf.len() {
        reader
            .get_ref()
            .set_read_timeout(Some(client_remaining_timeout(deadline)?))?;
        let n = reader.read(&mut buf[offset..])?;
        if n == 0 {
            return Err(ClientError::Json("truncated HTTP response body".into()));
        }
        offset += n;
    }
    Ok(())
}

fn read_client_to_eof_bounded_with_deadline(
    reader: &mut BufReader<TcpStream>,
    out: &mut Vec<u8>,
    max_bytes: usize,
    deadline: Instant,
) -> Result<(), ClientError> {
    let mut chunk = [0u8; 8192];
    loop {
        reader
            .get_ref()
            .set_read_timeout(Some(client_remaining_timeout(deadline)?))?;
        let n = reader.read(&mut chunk)?;
        if n == 0 {
            return Ok(());
        }
        if out.len().saturating_add(n) > max_bytes {
            return Err(ClientError::ResponseTooLarge { limit: max_bytes });
        }
        out.extend_from_slice(&chunk[..n]);
    }
}

use std::fmt;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::Path;
use std::sync::{Arc, Mutex};

use fn_dsa::{
    signature_size, sign_key_size, vrfy_key_size, DomainContext, KeyPairGenerator,
    KeyPairGeneratorStandard, SigningKey as FnDsaSigningKey, SigningKeyStandard,
    VerifyingKey as FnDsaVerifyingKey, VerifyingKeyStandard, FN_DSA_LOGN_512, HASH_ID_RAW,
};
use k256::ecdsa::{
    signature::{Signer as EcdsaSigner, Verifier as EcdsaVerifier},
    Signature as EcdsaSignature, SigningKey as EcdsaSigningKey, VerifyingKey as EcdsaVerifyingKey,
};
use k256::schnorr::{
    Signature as SchnorrSignature, SigningKey as SchnorrSigningKey,
    VerifyingKey as SchnorrVerifyingKey,
};
use rand_core::{CryptoRng, RngCore};
use ripemd::Ripemd160;
use sha2::{Digest, Sha256};

use crate::types::{Hash20, Hash32, OutPoint, ScriptPubKey, TxInput, TxOutput, Witness};

/// BIP-340 style tagged SHA-256 hash: SHA256(SHA256(tag) || SHA256(tag) || data).
pub fn tagged_hash(tag: &str, data: &[u8]) -> Hash32 {
    let tag_hash = Sha256::digest(tag.as_bytes());
    let mut h = Sha256::new();
    h.update(tag_hash);
    h.update(tag_hash);
    h.update(data);
    let d = h.finalize();
    let mut out = [0u8; 32];
    out.copy_from_slice(&d);
    out
}

/// Bitcoin HASH160 = RIPEMD160(SHA256(data)).
pub fn hash160(data: &[u8]) -> Hash20 {
    let sha = Sha256::digest(data);
    let rip = Ripemd160::digest(sha);
    let mut out = [0u8; 20];
    out.copy_from_slice(&rip);
    out
}

// ============================================================================
// Legacy secp256k1 Cryptography (ECDSA + BIP-340 Schnorr)
// ============================================================================

#[derive(Clone)]
pub struct LegacyKeyPair {
    secret_bytes: [u8; 32],
}

impl fmt::Debug for LegacyKeyPair {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LegacyKeyPair")
            .field("secret_bytes", &"[REDACTED]")
            .finish()
    }
}

impl LegacyKeyPair {
    /// Deterministic test/simulation key derivation from a label.
    /// Production wallets MUST use CSPRNG / BIP-32 hardware key derivation.
    pub fn from_seed_label(label: &str) -> Self {
        let secret_bytes = tagged_hash("QuantumPortal/sim-legacy-seed", label.as_bytes());
        Self { secret_bytes }
    }

    pub fn ecdsa_signing_key(&self) -> EcdsaSigningKey {
        EcdsaSigningKey::from_bytes(&self.secret_bytes.into()).expect("valid secp256k1 scalar")
    }

    pub fn schnorr_signing_key(&self) -> SchnorrSigningKey {
        SchnorrSigningKey::from_bytes(&self.secret_bytes.into()).expect("valid schnorr scalar")
    }

    /// 33-byte compressed SEC1 public key (used by P2PK, P2PKH, P2WPKH).
    pub fn compressed_pubkey(&self) -> [u8; 33] {
        let vk = self.ecdsa_signing_key().verifying_key().to_sec1_point(true);
        let mut out = [0u8; 33];
        out.copy_from_slice(vk.as_bytes());
        out
    }

    /// 32-byte BIP-340 x-only public key (used by P2TR).
    pub fn xonly_pubkey(&self) -> [u8; 32] {
        let vk = self.schnorr_signing_key().verifying_key().to_bytes();
        let mut out = [0u8; 32];
        out.copy_from_slice(&vk);
        out
    }

    pub fn p2pk_script(&self) -> ScriptPubKey {
        ScriptPubKey::P2PK(self.compressed_pubkey())
    }

    pub fn p2pkh_script(&self) -> ScriptPubKey {
        ScriptPubKey::P2PKH(hash160(&self.compressed_pubkey()))
    }

    pub fn p2wpkh_script(&self) -> ScriptPubKey {
        ScriptPubKey::P2WPKH(hash160(&self.compressed_pubkey()))
    }

    pub fn p2tr_script(&self) -> ScriptPubKey {
        ScriptPubKey::P2TR(self.xonly_pubkey())
    }

    /// Construct a wrapped `P2SH-P2WPKH` `ScriptPubKey::LegacyOther` (`OP_HASH160 <20B> OP_EQUAL`).
    /// Ineligible for v0.1 single-key pool enrollment, but remains spendable on the Legacy Partition.
    pub fn p2sh_p2wpkh_script(&self) -> ScriptPubKey {
        let mut redeem = [0u8; 22];
        redeem[0] = 0x00;
        redeem[1] = 0x14;
        redeem[2..22].copy_from_slice(&hash160(&self.compressed_pubkey()));
        let sh = hash160(&redeem);
        let mut spk = Vec::with_capacity(23);
        spk.push(0xa9); // OP_HASH160
        spk.push(0x14); // PUSH 20
        spk.extend_from_slice(&sh);
        spk.push(0x87); // OP_EQUAL
        ScriptPubKey::LegacyOther(spk)
    }

    /// Sign a 32-byte sighash using ECDSA (64-byte compact representation).
    pub fn sign_ecdsa(&self, sighash: &Hash32) -> Vec<u8> {
        let sig: EcdsaSignature = self.ecdsa_signing_key().sign(sighash);
        sig.to_bytes().to_vec()
    }

    /// Sign a 32-byte sighash using BIP-340 Schnorr (64-byte signature).
    pub fn sign_schnorr(&self, sighash: &Hash32) -> [u8; 64] {
        let sig: SchnorrSignature = self.schnorr_signing_key().sign(sighash);
        let mut out = [0u8; 64];
        out.copy_from_slice(&sig.to_bytes());
        out
    }

    /// Returns true iff this legacy keypair actually controls the given legacy `scriptPubKey`.
    pub fn controls_script(&self, spk: &ScriptPubKey) -> bool {
        match spk {
            ScriptPubKey::P2PK(pk) => *pk == self.compressed_pubkey(),
            ScriptPubKey::P2PKH(h) | ScriptPubKey::P2WPKH(h) => {
                *h == hash160(&self.compressed_pubkey())
            }
            ScriptPubKey::P2TR(xonly) => *xonly == self.xonly_pubkey(),
            ScriptPubKey::LegacyOther(raw) => {
                let expected = self.p2sh_p2wpkh_script();
                matches!(expected, ScriptPubKey::LegacyOther(ref exp) if exp == raw)
            }
            _ => false,
        }
    }

    /// Fallible signing of a `TxInput` for any supported legacy script type.
    pub fn try_sign_legacy_input(
        &self,
        input: &mut TxInput,
        spent: &TxOutput,
        sighash: &Hash32,
    ) -> Result<(), &'static str> {
        match &spent.script_pubkey {
            ScriptPubKey::P2PK(_) => {
                input.script_sig = self.sign_ecdsa(sighash);
                input.witness = Witness::Empty;
                Ok(())
            }
            ScriptPubKey::P2PKH(_) => {
                let mut ss = self.sign_ecdsa(sighash);
                ss.extend_from_slice(&self.compressed_pubkey());
                input.script_sig = ss;
                input.witness = Witness::Empty;
                Ok(())
            }
            ScriptPubKey::P2WPKH(_) => {
                input.script_sig.clear();
                input.witness = Witness::P2WPKH {
                    sig: self.sign_ecdsa(sighash),
                    pubkey: self.compressed_pubkey(),
                };
                Ok(())
            }
            ScriptPubKey::P2TR(_) => {
                input.script_sig.clear();
                input.witness = Witness::P2TR {
                    sig: self.sign_schnorr(sighash),
                };
                Ok(())
            }
            ScriptPubKey::LegacyOther(raw) => {
                if !self.controls_script(&ScriptPubKey::LegacyOther(raw.clone())) {
                    return Err("try_sign_legacy_input: key does not control LegacyOther script");
                }
                let mut script_sig = Vec::with_capacity(23);
                script_sig.push(0x16); // PUSH 22
                script_sig.push(0x00); // OP_0
                script_sig.push(0x14); // PUSH 20
                script_sig.extend_from_slice(&hash160(&self.compressed_pubkey()));
                input.script_sig = script_sig;
                input.witness = Witness::P2WPKH {
                    sig: self.sign_ecdsa(sighash),
                    pubkey: self.compressed_pubkey(),
                };
                Ok(())
            }
            _ => Err("try_sign_legacy_input called on non-legacy script"),
        }
    }

    /// Populate `script_sig` / `witness` on a `TxInput` for any supported legacy script type.
    pub fn sign_legacy_input(&self, input: &mut TxInput, spent: &TxOutput, sighash: &Hash32) {
        self.try_sign_legacy_input(input, spent, sighash)
            .expect("sign_legacy_input called on non-legacy script");
    }
}

/// Verify a legacy input's ECDSA or BIP-340 Schnorr signature against its spent output.
pub fn verify_legacy_input(input: &TxInput, spent: &TxOutput, sighash: &Hash32) -> bool {
    match &spent.script_pubkey {
        ScriptPubKey::P2PK(pk_bytes) => {
            if !input.witness.is_empty() || input.script_sig.len() != 64 {
                return false;
            }
            verify_ecdsa_raw(pk_bytes, &input.script_sig, sighash)
        }
        ScriptPubKey::P2PKH(expected_h160) => {
            if !input.witness.is_empty() || input.script_sig.len() != 64 + 33 {
                return false;
            }
            let sig_bytes = &input.script_sig[..64];
            let pk_bytes = &input.script_sig[64..97];
            if &hash160(pk_bytes) != expected_h160 {
                return false;
            }
            verify_ecdsa_raw(pk_bytes, sig_bytes, sighash)
        }
        ScriptPubKey::P2WPKH(expected_h160) => {
            if !input.script_sig.is_empty() {
                return false;
            }
            let Witness::P2WPKH { sig, pubkey } = &input.witness else {
                return false;
            };
            if &hash160(pubkey) != expected_h160 {
                return false;
            }
            verify_ecdsa_raw(pubkey, sig, sighash)
        }
        ScriptPubKey::P2TR(xonly_bytes) => {
            if !input.script_sig.is_empty() {
                return false;
            }
            let Witness::P2TR { sig } = &input.witness else {
                return false;
            };
            let Ok(vk) = SchnorrVerifyingKey::from_bytes(xonly_bytes.into()) else {
                return false;
            };
            let Ok(sig_obj) = SchnorrSignature::try_from(sig.as_slice()) else {
                return false;
            };
            vk.verify(sighash, &sig_obj).is_ok()
        }
        ScriptPubKey::LegacyOther(raw) => {
            // Model wrapped P2SH-P2WPKH (`OP_HASH160 <20B> OP_EQUAL`) with full ECDSA verification.
            if raw.len() != 23 || raw[0] != 0xa9 || raw[1] != 0x14 || raw[22] != 0x87 {
                return false;
            }
            if input.script_sig.len() != 23
                || input.script_sig[0] != 0x16
                || input.script_sig[1] != 0x00
                || input.script_sig[2] != 0x14
            {
                return false;
            }
            if hash160(&input.script_sig[1..23]) != raw[2..22] {
                return false;
            }
            let Witness::P2WPKH { sig, pubkey } = &input.witness else {
                return false;
            };
            if hash160(pubkey) != input.script_sig[3..23] {
                return false;
            }
            verify_ecdsa_raw(pubkey, sig, sighash)
        }
        _ => false,
    }
}

fn verify_ecdsa_raw(pk_bytes: &[u8], sig_bytes: &[u8], sighash: &Hash32) -> bool {
    let Ok(vk) = EcdsaVerifyingKey::from_sec1_bytes(pk_bytes) else {
        return false;
    };
    let Ok(sig) = EcdsaSignature::from_slice(sig_bytes) else {
        return false;
    };
    vk.verify(sighash, &sig).is_ok()
}

// ============================================================================
// WOTS+ (SHA-256, w = 256, n = 32, l1 = 32, l2 = 2, l = 34 -> 1,088 B sig)
// Used for OP_2 (SegWit v2) PQ-scheme-agnostic one-time Portal Bridge!
// ============================================================================

pub const WOTS_CHAINS: usize = 34; // 32 message bytes + 2 checksum bytes
pub const WOTS_MAX_STEP: u8 = 255;
pub const WOTS_SIG_SIZE: usize = WOTS_CHAINS * 32; // 1,088 bytes exact!
pub const WOTS_WITNESS_PAYLOAD_SIZE: usize = 32 + WOTS_SIG_SIZE; // 1,120 bytes (32B pub_seed + 1,088B sig)

/// Reserved 32-byte witness-v2 program hash for the Signing Pool Anchor carrier marker.
/// Consensus rejects `Op2WotsPortal(h)` if `h == pool_anchor_marker_hash()` so no portal output
/// can alias the reserved marker bytes.
pub fn pool_anchor_marker_hash() -> Hash32 {
    tagged_hash("QuantumPortal/pool-anchor-marker", b"v0")
}

/// Dedicated `OP_2` marker script used as the carrier output for pre-cutoff Signing Pool anchors.
/// On-wire this serializes as `OP_2 <pool_anchor_marker_hash()>` (anyone-can-spend to legacy nodes),
/// while upgraded consensus treats it as `ScriptPubKey::PoolAnchorMarker` (never Clean-PQ value).
pub fn pool_anchor_marker_script() -> ScriptPubKey {
    ScriptPubKey::PoolAnchorMarker
}

/// Public-only WOTS+ commitment (carries NO signing capability; safe to return from Round 1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WotsPublicCommitment {
    pub pub_seed: Hash32,
    pub pk_hash: Hash32,
}

/// One-time WOTS+ keypair with secret redaction and a shared atomic single-digest signing guard.
///
/// Cloning shares the exact same `Arc<Mutex<Option<Hash32>>>` guard so cloning a keypair or
/// `UserPortalBundle` can NEVER fork authorization state to sign two distinct digests.
/// Production wallets MUST additionally persist the authorized digest to durable storage BEFORE
/// releasing any WOTS+ signature, so crashes/restarts/reorgs never sign a second distinct digest.
pub struct WotsKeyPair {
    master_seed: Hash32,
    pub pub_seed: Hash32,
    pub pk_hash: Hash32,
    signed_digest: Arc<Mutex<Option<Hash32>>>,
}

impl Clone for WotsKeyPair {
    fn clone(&self) -> Self {
        Self {
            master_seed: self.master_seed,
            pub_seed: self.pub_seed,
            pk_hash: self.pk_hash,
            signed_digest: Arc::clone(&self.signed_digest),
        }
    }
}

impl fmt::Debug for WotsKeyPair {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let used = self
            .signed_digest
            .lock()
            .map(|g| g.is_some())
            .unwrap_or(true);
        f.debug_struct("WotsKeyPair")
            .field("master_seed", &"[REDACTED]")
            .field("pub_seed", &self.pub_seed)
            .field("pk_hash", &self.pk_hash)
            .field("used", &used)
            .finish()
    }
}

impl WotsKeyPair {
    /// Derive ONLY the public commitment `(pub_seed, pk_hash)` without constructing a signing handle.
    /// Used in Round 1 so the wallet never exposes a second live signing key handle.
    pub fn derive_public_commitment(
        master_seed: Hash32,
        legacy_outpoint: OutPoint,
    ) -> WotsPublicCommitment {
        let kp = Self::derive(master_seed, legacy_outpoint);
        WotsPublicCommitment {
            pub_seed: kp.pub_seed,
            pk_hash: kp.pk_hash,
        }
    }

    /// Deterministically derive a unique one-time WOTS+ keypair for a specific legacy UTXO.
    ///
    /// The addressable chain tweak uses `pub_seed` (carried in the 32-byte witness prefix
    /// and committed inside `pk_hash`), NOT the legacy outpoint or portal outpoint. This decouples
    /// key generation from `txid(Tx_portal)` (which isn't known until Round 1 produces `R_pool`)
    /// and allows stateless OP_2 verification using only the witness + `expected_pk_hash`.
    pub fn derive(master_seed: Hash32, legacy_outpoint: OutPoint) -> Self {
        let mut seed_input = Vec::with_capacity(32 + 36);
        seed_input.extend_from_slice(&master_seed);
        seed_input.extend_from_slice(&legacy_outpoint.to_bytes());
        let pub_seed = tagged_hash("QuantumPortal/wots-pub-seed", &seed_input);

        let mut pk_preimage = Vec::with_capacity(32 + WOTS_CHAINS * 32);
        pk_preimage.extend_from_slice(&pub_seed);
        for chain_idx in 0..WOTS_CHAINS {
            let sk_i = wots_secret_element(&master_seed, &pub_seed, chain_idx as u8);
            let pk_i = wots_chain_advance(sk_i, &pub_seed, chain_idx as u8, 0, WOTS_MAX_STEP);
            pk_preimage.extend_from_slice(&pk_i);
        }
        let pk_hash = tagged_hash("QuantumPortal/wots-pk", &pk_preimage);
        Self {
            master_seed,
            pub_seed,
            pk_hash,
            signed_digest: Arc::new(Mutex::new(None)),
        }
    }

    /// Produce a 1,088-byte WOTS+ signature over a 32-byte digest with one-time reuse enforcement.
    ///
    /// - First call atomically locks this keypair (and all clones) to `msg_hash`.
    /// - Re-signing the *exact same* `msg_hash` (e.g., retry after network drop) is idempotent.
    /// - Attempting to sign a *different* `msg_hash` returns `Err(...)` to protect one-time security!
    pub fn sign_once(&self, msg_hash: &Hash32) -> Result<Vec<u8>, &'static str> {
        let mut guard = self
            .signed_digest
            .lock()
            .map_err(|_| "WOTS+ signing guard poisoned")?;
        if let Some(prev) = *guard {
            if prev != *msg_hash {
                return Err("WOTS+ one-time key reuse prevented: refusing to sign a different digest");
            }
        } else {
            *guard = Some(*msg_hash);
        }
        drop(guard);
        let digits = wots_digits_with_checksum(msg_hash);
        let mut sig = Vec::with_capacity(WOTS_SIG_SIZE);
        for (chain_idx, &d) in digits.iter().enumerate() {
            let sk_i = wots_secret_element(&self.master_seed, &self.pub_seed, chain_idx as u8);
            let val = wots_chain_advance(sk_i, &self.pub_seed, chain_idx as u8, 0, d);
            sig.extend_from_slice(&val);
        }
        Ok(sig)
    }

    /// Produce a 1,088-byte WOTS signature with an atomic, durable on-disk one-time guard
    /// (`<store_dir>/<hex(pk_hash)>.digest`) persisted and `fsync`'d BEFORE releasing any signature.
    ///
    /// Protects against one-time key reuse across process restarts, wallet restores, and fresh
    /// `WotsKeyPair::derive(...)` calls for the same `(master_seed, outpoint)`:
    /// - Uses atomic `create_new(true)` (`O_CREAT | O_EXCL`) to record `pk_hash -> msg_hash`
    ///   and flushes it to disk (`sync_all`) before computing the signature.
    /// - Re-signing the *exact same* `msg_hash` (e.g., retry after network drop) is idempotent.
    /// - Attempting to sign a *different* `msg_hash` (or encountering a corrupt/unreadable guard
    ///   file) fails closed without releasing signature bytes!
    pub fn sign_once_durable(
        &self,
        msg_hash: &Hash32,
        store_dir: &Path,
    ) -> Result<Vec<u8>, String> {
        fs::create_dir_all(store_dir)
            .map_err(|e| format!("failed to create WOTS durable guard dir: {}", e))?;
        let mut hex_pk = String::with_capacity(64);
        for b in &self.pk_hash {
            hex_pk.push_str(&format!("{:02x}", b));
        }
        let guard_path = store_dir.join(format!("{}.digest", hex_pk));

        // Lock in-memory guard across the durable file check/create so same-process threads serialize.
        let mut guard = self
            .signed_digest
            .lock()
            .map_err(|_| "WOTS signing guard poisoned".to_string())?;
        if let Some(prev) = *guard {
            if prev != *msg_hash {
                return Err(
                    "WOTS one-time key reuse prevented (in-memory guard): refusing to sign a different digest"
                        .to_string(),
                );
            }
        }

        // Fast-path check if guard already exists; otherwise write a fully-flushed temp file and
        // atomically publish it via `hard_link` so `<guard_path>` NEVER exists in a 0-byte or
        // half-written state even under concurrent processes or power loss!
        let check_existing = |path: &Path| -> Result<(), String> {
            let existing = fs::read(path).map_err(|re| {
                format!("failed to read existing WOTS durable guard (fail-closed): {}", re)
            })?;
            if existing.len() != 32 {
                return Err(
                    "corrupt WOTS durable guard file (fail-closed): refusing to sign".to_string(),
                );
            }
            if existing.as_slice() != msg_hash {
                return Err(
                    "WOTS one-time key reuse prevented (durable guard): key already authorized a different digest"
                        .to_string(),
                );
            }
            Ok(())
        };

        if guard_path.exists() {
            check_existing(&guard_path)?;
        } else {
            let pid = std::process::id();
            let nanos = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_nanos())
                .unwrap_or(0);
            let tmp_path = store_dir.join(format!("{}.tmp.{}.{}", hex_pk, pid, nanos));
            {
                let mut f = OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .open(&tmp_path)
                    .map_err(|e| format!("failed to create WOTS guard temp file: {}", e))?;
                f.write_all(msg_hash)
                    .and_then(|_| f.sync_all())
                    .map_err(|e| {
                        let _ = fs::remove_file(&tmp_path);
                        format!("failed to fsync WOTS guard temp file: {}", e)
                    })?;
            }
            let link_res = fs::hard_link(&tmp_path, &guard_path);
            let _ = fs::remove_file(&tmp_path);
            match link_res {
                Ok(()) => {
                    #[cfg(unix)]
                    if let Ok(dir_file) = fs::File::open(store_dir) {
                        let _ = dir_file.sync_all();
                    }
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                    check_existing(&guard_path)?;
                }
                Err(e) => {
                    return Err(format!("failed to atomically commit WOTS durable guard: {}", e));
                }
            }
        }

        *guard = Some(*msg_hash);
        drop(guard);

        let digits = wots_digits_with_checksum(msg_hash);
        let mut sig = Vec::with_capacity(WOTS_SIG_SIZE);
        for (chain_idx, &d) in digits.iter().enumerate() {
            let sk_i = wots_secret_element(&self.master_seed, &self.pub_seed, chain_idx as u8);
            let val = wots_chain_advance(sk_i, &self.pub_seed, chain_idx as u8, 0, d);
            sig.extend_from_slice(&val);
        }
        Ok(sig)
    }

    /// Convenience wrapper that enforces `sign_once` (panics if misused on two distinct digests).
    pub fn sign(&self, msg_hash: &Hash32) -> Vec<u8> {
        self.sign_once(msg_hash)
            .expect("WOTS+ key must never sign two distinct digests")
    }

    pub fn signed_digest(&self) -> Option<Hash32> {
        *self.signed_digest.lock().ok()?
    }
}

/// Verify an OP_2 WOTS+ witness (`pub_seed` + 1,088-byte signature) against `expected_pk_hash`.
pub fn verify_wots(
    pub_seed: &Hash32,
    msg_hash: &Hash32,
    sig: &[u8],
    expected_pk_hash: &Hash32,
) -> bool {
    if sig.len() != WOTS_SIG_SIZE || *expected_pk_hash == pool_anchor_marker_hash() {
        return false;
    }
    let digits = wots_digits_with_checksum(msg_hash);
    let mut pk_preimage = Vec::with_capacity(32 + WOTS_CHAINS * 32);
    pk_preimage.extend_from_slice(pub_seed);
    for (chain_idx, &d) in digits.iter().enumerate() {
        let mut elem = [0u8; 32];
        elem.copy_from_slice(&sig[chain_idx * 32..(chain_idx + 1) * 32]);
        let pk_i = wots_chain_advance(elem, pub_seed, chain_idx as u8, d, WOTS_MAX_STEP - d);
        pk_preimage.extend_from_slice(&pk_i);
    }
    let recovered_pk_hash = tagged_hash("QuantumPortal/wots-pk", &pk_preimage);
    &recovered_pk_hash == expected_pk_hash
}

fn wots_secret_element(master_seed: &Hash32, pub_seed: &Hash32, chain_idx: u8) -> Hash32 {
    let mut buf = [0u8; 65];
    buf[..32].copy_from_slice(master_seed);
    buf[32..64].copy_from_slice(pub_seed);
    buf[64] = chain_idx;
    tagged_hash("QuantumPortal/wots-sk", &buf)
}

fn wots_chain_advance(
    mut current: Hash32,
    pub_seed: &Hash32,
    chain_idx: u8,
    start_step: u8,
    steps: u8,
) -> Hash32 {
    let tag_hash = Sha256::digest(b"QuantumPortal/wots-chain");
    for offset in 0..steps {
        let step_num = start_step.wrapping_add(offset);
        let mut h = Sha256::new();
        h.update(tag_hash);
        h.update(tag_hash);
        h.update(pub_seed);
        h.update([chain_idx, step_num]);
        h.update(current);
        let d = h.finalize();
        current.copy_from_slice(&d);
    }
    current
}

fn wots_digits_with_checksum(msg_hash: &Hash32) -> [u8; WOTS_CHAINS] {
    let mut digits = [0u8; WOTS_CHAINS];
    let mut csum: u16 = 0;
    for i in 0..32 {
        digits[i] = msg_hash[i];
        csum += (WOTS_MAX_STEP - msg_hash[i]) as u16;
    }
    // Max csum = 32 * 255 = 8,160 < 65,536, so 2 big-endian base-256 digits suffice.
    digits[32] = (csum >> 8) as u8;
    digits[33] = (csum & 0xff) as u8;
    digits
}

// ============================================================================
// FN-DSA-512 / Falcon-512 (via provisional `fn-dsa` 0.4.0 crate profile)
// Concrete candidate PQ signature scheme for OP_3 (SegWit v3) Clean-PQ outputs!
// ============================================================================

pub const FALCON512_PK_SIZE: usize = vrfy_key_size(FN_DSA_LOGN_512); // 897 bytes
pub const FALCON512_SK_SIZE: usize = sign_key_size(FN_DSA_LOGN_512); // 1,345 bytes (fn-dsa 0.4.0 format)
pub const FALCON512_SIG_SIZE: usize = signature_size(FN_DSA_LOGN_512); // 666 bytes

const FALCON_DOMAIN_BYTES: &[u8] = b"QuantumPortal/op3-fn-dsa-512";

#[derive(Clone)]
pub struct FalconKeyPair {
    sk: Vec<u8>,
    pub pk: Vec<u8>,
    pub pk_hash: Hash32,
}

impl fmt::Debug for FalconKeyPair {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FalconKeyPair")
            .field("sk", &"[REDACTED]")
            .field("pk_len", &self.pk.len())
            .field("pk_hash", &self.pk_hash)
            .finish()
    }
}

impl FalconKeyPair {
    pub fn generate<R: RngCore + CryptoRng>(rng: &mut R) -> Self {
        let mut kg = KeyPairGeneratorStandard::default();
        let mut sk = vec![0u8; FALCON512_SK_SIZE];
        let mut pk = vec![0u8; FALCON512_PK_SIZE];
        kg.keygen(FN_DSA_LOGN_512, rng, &mut sk, &mut pk);
        let pk_hash = tagged_hash("QuantumPortal/falcon512-pk", &pk);
        Self { sk, pk, pk_hash }
    }

    pub fn script_pubkey(&self) -> ScriptPubKey {
        ScriptPubKey::Op3PqFalcon(self.pk_hash)
    }

    pub fn sign<R: RngCore + CryptoRng>(&self, rng: &mut R, sighash: &Hash32) -> Vec<u8> {
        let mut sk = SigningKeyStandard::decode(&self.sk).expect("valid FN-DSA-512 sk");
        let mut sig = vec![0u8; FALCON512_SIG_SIZE];
        let domain = DomainContext(FALCON_DOMAIN_BYTES);
        sk.sign(rng, &domain, &HASH_ID_RAW, sighash, &mut sig);
        sig
    }
}

/// Verify an OP_3 Falcon-512 witness against `expected_pk_hash` and `sighash`.
pub fn verify_falcon512(
    pubkey: &[u8],
    sig: &[u8],
    sighash: &Hash32,
    expected_pk_hash: &Hash32,
) -> bool {
    if pubkey.len() != FALCON512_PK_SIZE || sig.len() != FALCON512_SIG_SIZE {
        return false;
    }
    let actual_pk_hash = tagged_hash("QuantumPortal/falcon512-pk", pubkey);
    if &actual_pk_hash != expected_pk_hash {
        return false;
    }
    let Some(vk) = VerifyingKeyStandard::decode(pubkey) else {
        return false;
    };
    let domain = DomainContext(FALCON_DOMAIN_BYTES);
    vk.verify(sig, &domain, &HASH_ID_RAW, sighash)
}

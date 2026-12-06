use std::collections::{BTreeMap, HashMap};
use std::sync::OnceLock;

use crate::crypto::tagged_hash;
use crate::types::{Hash32, MerkleProof, MerkleProofStep, OutPoint, ScriptPubKey, SmtProof};

// ============================================================================
// Dense Binary Merkle Tree (used for canonical Epoch UTXO snapshot `U_epoch`)
// ============================================================================

/// Domain-separated Merkle leaf hash (prevents internal-node / leaf confusion).
pub fn merkle_leaf_hash(payload: &[u8]) -> Hash32 {
    tagged_hash("QuantumPortal/merkle-leaf", payload)
}

/// Domain-separated Merkle internal node hash.
pub fn merkle_node_hash(left: &Hash32, right: &Hash32) -> Hash32 {
    let mut buf = [0u8; 64];
    buf[..32].copy_from_slice(left);
    buf[32..].copy_from_slice(right);
    tagged_hash("QuantumPortal/merkle-node", &buf)
}

/// Sentinel hash for empty tree / odd-right padding (distinct from any real leaf or node).
pub fn merkle_empty_hash() -> Hash32 {
    tagged_hash("QuantumPortal/merkle-empty", b"")
}

/// Canonical Epoch UTXO leaf: commits `(outpoint, amount, scriptPubKey)` into `U_epoch`.
pub fn epoch_utxo_leaf(outpoint: &OutPoint, amount: u64, spk: &ScriptPubKey) -> Hash32 {
    let spk_bytes = spk.to_bytes();
    let mut buf = Vec::with_capacity(36 + 8 + 4 + spk_bytes.len());
    buf.extend_from_slice(&outpoint.to_bytes());
    buf.extend_from_slice(&amount.to_le_bytes());
    buf.extend_from_slice(&(spk_bytes.len() as u32).to_le_bytes());
    buf.extend_from_slice(&spk_bytes);
    merkle_leaf_hash(&buf)
}

/// Legacy v0 bag-of-leaves pool leaf (SUPERSEDED by `pool_smt_leaf` + `SparseMerkleTree`).
/// Kept solely for regression tests comparing the vulnerable bag-of-leaves scheme against the
/// collision-resistant 28-level SMT scheme.
pub fn legacy_bag_pool_leaf(outpoint: &OutPoint, wots_pk_hash: &Hash32) -> Hash32 {
    let mut buf = [0u8; 68];
    buf[..36].copy_from_slice(&outpoint.to_bytes());
    buf[36..].copy_from_slice(wots_pk_hash);
    merkle_leaf_hash(&buf)
}

/// Exact tree depth (`ceil(log2(leaf_count))`) for a non-empty dense binary Merkle tree.
pub fn expected_merkle_depth(leaf_count: usize) -> usize {
    if leaf_count <= 1 {
        0
    } else {
        (usize::BITS - (leaf_count - 1).leading_zeros()) as usize
    }
}

/// Domain-separated binary Merkle tree using explicit empty-sentinel padding for odd layers
/// (eliminating Bitcoin's classic CVE-2012-2459 duplicate-tail malleability).
#[derive(Clone, Debug)]
pub struct MerkleTree {
    /// True logical number of leaves (0 for empty tree).
    leaf_count: usize,
    /// `layers[0]` = leaf hashes (or `[empty]` when `leaf_count == 0`), `layers.last()[0]` = root.
    layers: Vec<Vec<Hash32>>,
}

impl MerkleTree {
    pub fn from_leaf_hashes(leaves: Vec<Hash32>) -> Self {
        let leaf_count = leaves.len();
        if leaves.is_empty() {
            return Self {
                leaf_count: 0,
                layers: vec![vec![merkle_empty_hash()]],
            };
        }
        let mut layers = vec![leaves];
        let empty = merkle_empty_hash();
        while layers.last().unwrap().len() > 1 {
            let prev = layers.last().unwrap();
            let mut next = Vec::with_capacity((prev.len() + 1) / 2);
            let mut i = 0;
            while i < prev.len() {
                let left = &prev[i];
                let right = if i + 1 < prev.len() {
                    &prev[i + 1]
                } else {
                    &empty
                };
                next.push(merkle_node_hash(left, right));
                i += 2;
            }
            layers.push(next);
        }
        Self { leaf_count, layers }
    }

    pub fn root(&self) -> Hash32 {
        self.layers.last().unwrap()[0]
    }

    pub fn len(&self) -> usize {
        self.leaf_count
    }

    pub fn is_empty(&self) -> bool {
        self.leaf_count == 0
    }

    pub fn depth(&self) -> usize {
        if self.leaf_count == 0 {
            0
        } else {
            self.layers.len() - 1
        }
    }

    pub fn proof(&self, leaf_index: usize) -> Option<MerkleProof> {
        if leaf_index >= self.leaf_count {
            return None;
        }
        let empty = merkle_empty_hash();
        let mut steps = Vec::with_capacity(self.layers.len().saturating_sub(1));
        let mut idx = leaf_index;
        for layer in &self.layers[..self.layers.len() - 1] {
            if idx % 2 == 0 {
                let sibling = if idx + 1 < layer.len() {
                    layer[idx + 1]
                } else {
                    empty
                };
                steps.push(MerkleProofStep {
                    sibling,
                    sibling_is_right: true,
                });
            } else {
                steps.push(MerkleProofStep {
                    sibling: layer[idx - 1],
                    sibling_is_right: false,
                });
            }
            idx /= 2;
        }
        Some(MerkleProof { leaf_index, steps })
    }

    /// Position-checked Merkle proof verification: verifies that every step direction strictly
    /// matches the corresponding bit of `proof.leaf_index`, that no unverified high bits exist in
    /// `proof.leaf_index`, and that the computed root equals `expected_root`.
    pub fn verify(leaf_hash: &Hash32, proof: &MerkleProof, expected_root: &Hash32) -> bool {
        if proof.steps.len() >= usize::BITS as usize {
            return false;
        }
        if (proof.leaf_index >> proof.steps.len()) != 0 {
            return false;
        }
        let mut cur = *leaf_hash;
        for (lvl, step) in proof.steps.iter().enumerate() {
            let expected_sibling_is_right = ((proof.leaf_index >> lvl) & 1) == 0;
            if step.sibling_is_right != expected_sibling_is_right {
                return false;
            }
            cur = if step.sibling_is_right {
                merkle_node_hash(&cur, &step.sibling)
            } else {
                merkle_node_hash(&step.sibling, &cur)
            };
        }
        &cur == expected_root
    }

    /// Strict Epoch verification: enforces `leaf_index < epoch_size`, exact tree depth
    /// `ceil(log2(epoch_size))`, non-empty epoch, and bit-exact position directions.
    pub fn verify_with_leaf_count(
        leaf_hash: &Hash32,
        proof: &MerkleProof,
        expected_root: &Hash32,
        leaf_count: usize,
    ) -> bool {
        if leaf_count == 0 || proof.leaf_index >= leaf_count {
            return false;
        }
        if proof.steps.len() != expected_merkle_depth(leaf_count) {
            return false;
        }
        Self::verify(leaf_hash, proof, expected_root)
    }
}

// ============================================================================
// Canonical 28-Level Sparse Merkle Tree (SMT) for Signing Pool Root `R_pool`
// ============================================================================

/// Fixed SMT depth: 28 levels -> exact capacity `2^28 = 268,435,456` UTXOs per Epoch.
pub const SMT_DEPTH: usize = 28;
pub const SMT_MAX_LEAVES: u32 = 1u32 << SMT_DEPTH;
const SMT_MASK_VALID_BITS: u32 = (1u32 << SMT_DEPTH) - 1;

/// Domain-separated SMT empty-leaf sentinel.
pub fn smt_empty_leaf_hash() -> Hash32 {
    tagged_hash("QuantumPortal/smt-empty-v0", b"")
}

/// Domain-separated SMT internal node hash.
pub fn smt_node_hash(left: &Hash32, right: &Hash32) -> Hash32 {
    let mut buf = [0u8; 64];
    buf[..32].copy_from_slice(left);
    buf[32..].copy_from_slice(right);
    tagged_hash("QuantumPortal/smt-node-v0", &buf)
}

/// Precomputed constant empty subtree hashes for levels `0..=28`.
/// `empty[0]` = empty leaf, `empty[lvl + 1] = smt_node_hash(empty[lvl], empty[lvl])`.
pub fn smt_empty_subtree_hashes() -> &'static [Hash32; SMT_DEPTH + 1] {
    static CACHE: OnceLock<[Hash32; SMT_DEPTH + 1]> = OnceLock::new();
    CACHE.get_or_init(|| {
        let mut table = [[0u8; 32]; SMT_DEPTH + 1];
        table[0] = smt_empty_leaf_hash();
        for lvl in 0..SMT_DEPTH {
            table[lvl + 1] = smt_node_hash(&table[lvl], &table[lvl]);
        }
        table
    })
}

/// Canonical Signing Pool SMT leaf at slot `epoch_index`:
/// commits `(epoch_index, outpoint, wots_pk_hash)` with dedicated SMT leaf domain separation.
pub fn pool_smt_leaf(epoch_index: u32, outpoint: &OutPoint, wots_pk_hash: &Hash32) -> Hash32 {
    let mut buf = [0u8; 72];
    buf[..4].copy_from_slice(&epoch_index.to_le_bytes());
    buf[4..40].copy_from_slice(&outpoint.to_bytes());
    buf[40..72].copy_from_slice(wots_pk_hash);
    tagged_hash("QuantumPortal/smt-leaf-v0", &buf)
}

/// Fixed-depth 28-level Sparse Merkle Tree keyed strictly by `epoch_index` (`0 .. 2^28`).
///
/// Security property: Because every `epoch_index` maps to ONE fixed bit-addressed path from root
/// to leaf, a malicious pool coordinator CANNOT place two distinct `wots_pk_hash` leaves for the
/// same UTXO under `R_pool` — even when `R_pool` retains unsigned Round-1 dropout leaves!
#[derive(Clone, Debug)]
pub struct SparseMerkleTree {
    /// Populated nodes per level (`0` = leaves keyed by `epoch_index`, `SMT_DEPTH` = root at key `0`).
    levels: Vec<HashMap<u32, Hash32>>,
    root: Hash32,
}

impl SparseMerkleTree {
    /// Build a 28-level Sparse Merkle Tree from unique `(epoch_index -> leaf_hash)` entries.
    /// Complexity: `O(k * SMT_DEPTH)` time and memory for `k` participants (independent of `2^28`).
    pub fn from_entries(entries: &BTreeMap<u32, Hash32>) -> Result<Self, &'static str> {
        let empty = smt_empty_subtree_hashes();
        let mut levels: Vec<HashMap<u32, Hash32>> = Vec::with_capacity(SMT_DEPTH + 1);

        let mut level0 = HashMap::with_capacity(entries.len());
        for (&idx, &leaf_hash) in entries {
            if idx >= SMT_MAX_LEAVES {
                return Err("SMT epoch_index exceeds 2^28 capacity");
            }
            if leaf_hash == empty[0] {
                return Err("SMT leaf_hash cannot equal empty sentinel");
            }
            level0.insert(idx, leaf_hash);
        }
        levels.push(level0);

        for lvl in 0..SMT_DEPTH {
            let cur = &levels[lvl];
            if cur.is_empty() {
                levels.push(HashMap::new());
                continue;
            }
            // Collect unique parent indices deterministically.
            let mut parents: Vec<u32> = cur.keys().map(|&k| k >> 1).collect();
            parents.sort_unstable();
            parents.dedup();

            let mut next = HashMap::with_capacity(parents.len());
            for p in parents {
                let left = cur.get(&(p << 1)).copied().unwrap_or(empty[lvl]);
                let right = cur.get(&((p << 1) | 1)).copied().unwrap_or(empty[lvl]);
                let h = smt_node_hash(&left, &right);
                if h != empty[lvl + 1] {
                    next.insert(p, h);
                }
            }
            levels.push(next);
        }

        let root = levels[SMT_DEPTH].get(&0).copied().unwrap_or(empty[SMT_DEPTH]);
        Ok(Self { levels, root })
    }

    pub fn root(&self) -> Hash32 {
        self.root
    }

    pub fn len(&self) -> usize {
        self.levels[0].len()
    }

    pub fn is_empty(&self) -> bool {
        self.levels[0].is_empty()
    }

    /// Generate a canonical compressed `SmtProof` on demand in `O(28)` lookups.
    pub fn proof(&self, epoch_index: u32) -> Option<SmtProof> {
        if !self.levels[0].contains_key(&epoch_index) {
            return None;
        }
        let empty = smt_empty_subtree_hashes();
        let mut non_empty_mask: u32 = 0;
        let mut siblings = Vec::new();
        for lvl in 0..SMT_DEPTH {
            let sib_key = (epoch_index >> lvl) ^ 1;
            if let Some(&sib_hash) = self.levels[lvl].get(&sib_key) {
                if sib_hash != empty[lvl] {
                    non_empty_mask |= 1u32 << lvl;
                    siblings.push(sib_hash);
                }
            }
        }
        Some(SmtProof {
            epoch_index,
            non_empty_mask,
            siblings,
        })
    }

    /// Verify a canonical compressed 28-level SMT inclusion proof for `leaf_hash` at `proof.epoch_index`.
    ///
    /// Strict checks enforced:
    /// 1. `proof.epoch_index < 2^28`
    /// 2. `proof.non_empty_mask` has zero bits set above bit 27
    /// 3. `proof.siblings.len() == proof.non_empty_mask.count_ones()`
    /// 4. `leaf_hash != smt_empty_leaf_hash()`
    /// 5. No explicit sibling equals `empty[lvl]` (canonical compression!)
    /// 6. Path directions are fixed strictly by `(proof.epoch_index >> lvl) & 1`
    pub fn verify(leaf_hash: &Hash32, proof: &SmtProof, expected_root: &Hash32) -> bool {
        if proof.epoch_index >= SMT_MAX_LEAVES {
            return false;
        }
        if (proof.non_empty_mask & !SMT_MASK_VALID_BITS) != 0 {
            return false;
        }
        if proof.non_empty_mask.count_ones() as usize != proof.siblings.len() {
            return false;
        }
        let empty = smt_empty_subtree_hashes();
        if *leaf_hash == empty[0] {
            return false;
        }

        let mut cur = *leaf_hash;
        let mut sib_idx = 0usize;
        for lvl in 0..SMT_DEPTH {
            let sibling = if ((proof.non_empty_mask >> lvl) & 1) == 1 {
                let s = proof.siblings[sib_idx];
                if s == empty[lvl] {
                    return false; // Non-canonical: empty subtree must be elided via mask bit 0!
                }
                sib_idx += 1;
                s
            } else {
                empty[lvl]
            };
            cur = if ((proof.epoch_index >> lvl) & 1) == 0 {
                smt_node_hash(&cur, &sibling)
            } else {
                smt_node_hash(&sibling, &cur)
            };
        }
        &cur == expected_root
    }
}

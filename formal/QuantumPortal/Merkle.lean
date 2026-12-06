import QuantumPortal.Types

/-!
# Quantum Portal Formal Cryptographic Tree Models — Old Bag-Merkle vs. New 28-Level SMT

Explicitly formalizes BOTH tree constructions side-by-side under standard hash collision resistance
(injectivity of `nodeHash` and `leafHash`, with ZERO custom axioms):

1. **Old Scheme (`bagMerkleVerify`):** Plain binary Merkle tree with caller-supplied direction flags.
   We prove `old_bag_merkle_equivocation_exists`: even with 100% injective hashes, a malicious pool
   can commit BOTH `(op, aliceWots)` and `(op, attackerWots)` under the EXACT SAME root!

2. **New Scheme (`smtVerify`, depth 28):** Canonical 28-level Sparse Merkle Tree keyed strictly by
   `epochIndex` (left/right path directions fixed by `idx % 2` at each level; no direction flags).
   We prove `smt_unique_wots_binding` directly by structural induction on depth from hash
   injectivity — eliminating the unproved `hmerkleBind` assumption from v0!
-/

namespace QuantumPortal

/-- Standard cryptographic collision resistance for internal binary node hashing. -/
def NodeHashInjective (nodeHash : Hash32 → Hash32 → Hash32) : Prop :=
  ∀ a₁ b₁ a₂ b₂, nodeHash a₁ b₁ = nodeHash a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂

/-- Standard cryptographic collision resistance for SMT leaf hashing (injective in `wotsPkHash`). -/
def SmtLeafHashInjective (smtLeafHash : Nat → OutPoint → Hash32 → Hash32) : Prop :=
  ∀ idx op w₁ w₂, smtLeafHash idx op w₁ = smtLeafHash idx op w₂ → w₁ = w₂

-- ============================================================================
-- 1. OLD SCHEME: Plain Bag-of-Leaves Binary Merkle Tree (Vulnerable!)
-- ============================================================================

structure BagMerkleStep where
  sibling : Hash32
  siblingIsRight : Bool
  deriving DecidableEq, Repr

/-- Evaluates a plain binary Merkle branch using caller-supplied `siblingIsRight` flags. -/
def bagMerkleEval (nodeHash : Hash32 → Hash32 → Hash32)
    (cur : Hash32) : List BagMerkleStep → Hash32
  | [] => cur
  | step :: rest =>
    let parent := if step.siblingIsRight
      then nodeHash cur step.sibling
      else nodeHash step.sibling cur
    bagMerkleEval nodeHash parent rest

/-- Old v0 bag-of-leaves membership predicate for `(op, wotsPkHash)` under `root`. -/
def bagMerkleVerify (nodeHash : Hash32 → Hash32 → Hash32)
    (bagLeafHash : OutPoint → Hash32 → Hash32)
    (op : OutPoint) (wotsPkHash : Hash32)
    (proof : List BagMerkleStep) (root : Hash32) : Prop :=
  bagMerkleEval nodeHash (bagLeafHash op wotsPkHash) proof = root

/-- **OLD SCHEME FAILURE LEMMA (Zero Hash Collisions Required!):**
    For ANY hash functions `(nodeHash, bagLeafHash)` (even 100% injective, collision-free ones!),
    ANY outpoint `op`, and ANY two distinct WOTS keys `aliceWots ≠ attackerWots`, a malicious
    coordinator can construct ONE root `maliciousRoot` admitting valid inclusion proofs for BOTH
    `(op, aliceWots)` (shown to Alice in Round 1) AND `(op, attackerWots)` (hidden as a dropout). -/
theorem old_bag_merkle_equivocation_exists
    (nodeHash : Hash32 → Hash32 → Hash32)
    (bagLeafHash : OutPoint → Hash32 → Hash32)
    (op : OutPoint) (aliceWots attackerWots : Hash32) :
    ∃ (maliciousRoot : Hash32) (aliceProof attackerProof : List BagMerkleStep),
      bagMerkleVerify nodeHash bagLeafHash op aliceWots aliceProof maliciousRoot ∧
      bagMerkleVerify nodeHash bagLeafHash op attackerWots attackerProof maliciousRoot := by
  let lAlice := bagLeafHash op aliceWots
  let lAttacker := bagLeafHash op attackerWots
  refine ⟨nodeHash lAlice lAttacker,
    [{ sibling := lAttacker, siblingIsRight := true }],
    [{ sibling := lAlice, siblingIsRight := false }],
    ?_, ?_⟩
  · rfl
  · rfl

-- ============================================================================
-- 2. NEW SCHEME: Canonical 28-Level Sparse Merkle Tree Keyed by `epochIndex`
-- ============================================================================

/-- Fixed SMT depth matching `sim/src/merkle.rs::SMT_DEPTH` (`2^28 = 268,435,456` UTXO capacity). -/
def SMT_DEPTH : Nat := 28

/-- Maximum number of leaves addressable by the 28-level canonical SMT (`2^28`). -/
def SMT_MAX_LEAVES : Nat := 2 ^ SMT_DEPTH

/-- Canonical bit-directed SMT root evaluation walking bottom-up from level 0 to depth `d`.
    Left/right placement at every level is dictated strictly by `idx % 2` (matching
    `(epoch_index >> level) & 1` in Rust) with ZERO caller-supplied direction flags! -/
def smtEval (nodeHash : Hash32 → Hash32 → Hash32) :
    Nat → Nat → Hash32 → List Hash32 → Option Hash32
  | 0, _, cur, [] => some cur
  | d + 1, idx, cur, sib :: rest =>
    let parent := if idx % 2 == 0 then nodeHash cur sib else nodeHash sib cur
    smtEval nodeHash d (idx / 2) parent rest
  | _, _, _, _ => none

/-- New 28-level canonical SMT verification predicate at bounded slot `epochIndex < 2^28`. -/
def smtVerify (nodeHash : Hash32 → Hash32 → Hash32)
    (smtLeafHash : Nat → OutPoint → Hash32 → Hash32)
    (epochIndex : Nat) (op : OutPoint) (wotsPkHash : Hash32)
    (siblings : List Hash32) (root : Hash32) : Prop :=
  epochIndex < SMT_MAX_LEAVES ∧
  smtEval nodeHash SMT_DEPTH epochIndex (smtLeafHash epochIndex op wotsPkHash) siblings = some root

-- ============================================================================
-- 2b. Compressed Wire-Format SMT Decompressor (Faithful to `sim/src/merkle.rs`)
-- ============================================================================

/-- Precomputed empty subtree hash at level `lvl` (`0` = empty leaf, `lvl+1 = H(e_lvl, e_lvl)`). -/
def smtEmptySubtreeHash (nodeHash : Hash32 → Hash32 → Hash32) (emptyLeaf : Hash32) : Nat → Hash32
  | 0 => emptyLeaf
  | lvl + 1 =>
    let prev := smtEmptySubtreeHash nodeHash emptyLeaf lvl
    nodeHash prev prev

/-- Wire-compressed 28-level SMT inclusion proof matching `sim/src/types.rs::SmtProof`. -/
structure CompressedSmtProof where
  epochIndex : Nat
  nonEmptyMask : Nat
  siblings : List Hash32
  deriving DecidableEq, Repr

/-- Checked recursive decompressor expanding a compressed `(nonEmptyMask, siblings)` wire proof
    into an exact 28-sibling list while rejecting:
    - missing or trailing siblings
    - explicitly encoded default empty-subtree hashes (canonical compression invariant). -/
def decompressSmtLevels (nodeHash : Hash32 → Hash32 → Hash32) (emptyLeaf : Hash32) :
    Nat → Nat → Nat → List Hash32 → Option (List Hash32)
  | 0, _, 0, [] => some []
  | 0, _, _, _ => none
  | rem + 1, lvl, mask, sibs =>
    let emptyH := smtEmptySubtreeHash nodeHash emptyLeaf lvl
    if mask % 2 == 1 then
      match sibs with
      | [] => none
      | s :: rest =>
        if s == emptyH then none
        else (decompressSmtLevels nodeHash emptyLeaf rem (lvl + 1) (mask / 2) rest).map (s :: ·)
    else
      (decompressSmtLevels nodeHash emptyLeaf rem (lvl + 1) (mask / 2) sibs).map (emptyH :: ·)

/-- Checked compressed 28-level SMT verification matching `sim/src/merkle.rs::SparseMerkleTree::verify`.
    Rejects `epochIndex ≥ 2^28`, high mask bits (`mask ≥ 2^28`), the empty-leaf sentinel,
    explicitly encoded default empty siblings, and wrong sibling counts! -/
def compressedSmtVerify (nodeHash : Hash32 → Hash32 → Hash32)
    (smtLeafHash : Nat → OutPoint → Hash32 → Hash32) (emptyLeaf : Hash32)
    (op : OutPoint) (wotsPkHash : Hash32)
    (proof : CompressedSmtProof) (root : Hash32) : Prop :=
  proof.epochIndex < SMT_MAX_LEAVES ∧
  proof.nonEmptyMask < SMT_MAX_LEAVES ∧
  smtLeafHash proof.epochIndex op wotsPkHash ≠ emptyLeaf ∧
  ∃ expanded,
    decompressSmtLevels nodeHash emptyLeaf SMT_DEPTH 0 proof.nonEmptyMask proof.siblings = some expanded ∧
    smtEval nodeHash SMT_DEPTH proof.epochIndex
      (smtLeafHash proof.epochIndex op wotsPkHash) expanded = some root

/-- **Wire-to-Expanded Bridge Lemma:** Every accepted compressed wire SMT proof decompresses
    uniquely to an expanded 28-sibling path satisfying `smtVerify`! -/
theorem compressedSmtVerify_implies_smtVerify
    {nodeHash : Hash32 → Hash32 → Hash32}
    {smtLeafHash : Nat → OutPoint → Hash32 → Hash32} {emptyLeaf : Hash32}
    {op : OutPoint} {wotsPkHash root : Hash32} {proof : CompressedSmtProof}
    (hcomp : compressedSmtVerify nodeHash smtLeafHash emptyLeaf op wotsPkHash proof root) :
    ∃ expanded, smtVerify nodeHash smtLeafHash proof.epochIndex op wotsPkHash expanded root := by
  rcases hcomp with ⟨hlt, _, _, expanded, _, heval⟩
  exact ⟨expanded, hlt, heval⟩

/-- **CORE SMT UNIQUENESS THEOREM (Proved by Structural Induction on Depth!):**
    Under `NodeHashInjective nodeHash`, at any fixed `depth` and `idx`, AT MOST ONE leaf hash
    (and sibling path) can verify against `root`. -/
theorem smtEval_unique_leaf
    {nodeHash : Hash32 → Hash32 → Hash32}
    (hinj : NodeHashInjective nodeHash)
    (depth idx : Nat) (leaf₁ leaf₂ : Hash32) (sibs₁ sibs₂ : List Hash32) (root : Hash32)
    (h₁ : smtEval nodeHash depth idx leaf₁ sibs₁ = some root)
    (h₂ : smtEval nodeHash depth idx leaf₂ sibs₂ = some root) :
    leaf₁ = leaf₂ ∧ sibs₁ = sibs₂ := by
  induction depth generalizing idx leaf₁ leaf₂ sibs₁ sibs₂ with
  | zero =>
    cases sibs₁ with
    | cons _ _ => simp [smtEval] at h₁
    | nil =>
      cases sibs₂ with
      | cons _ _ => simp [smtEval] at h₂
      | nil =>
        simp only [smtEval, Option.some.injEq] at h₁ h₂
        exact ⟨h₁.trans h₂.symm, rfl⟩
  | succ d ih =>
    cases sibs₁ with
    | nil => simp [smtEval] at h₁
    | cons s₁ r₁ =>
      cases sibs₂ with
      | nil => simp [smtEval] at h₂
      | cons s₂ r₂ =>
        simp only [smtEval] at h₁ h₂
        have ⟨hp, hr⟩ := ih (idx / 2) _ _ r₁ r₂ h₁ h₂
        by_cases hbit : (idx % 2 == 0) = true
        · simp only [hbit] at hp
          have ⟨hl, hs⟩ := hinj leaf₁ s₁ leaf₂ s₂ hp
          exact ⟨hl, by rw [hs, hr]⟩
        · simp only [hbit] at hp
          have ⟨hs, hl⟩ := hinj s₁ leaf₁ s₂ leaf₂ hp
          exact ⟨hl, by rw [hs, hr]⟩

/-- **SMT WOTS DESTINATION UNIQUENESS (Derived Directly from Hash Collision Resistance!):**
    Replaces the unproved `hmerkleBind` axiom of v0: if Alice verified her Round-1 SMT proof for
    `(epochIndex, op, aliceWots)` against `root`, then ANY verifying SMT proof at `epochIndex`
    against `root` MUST have `wotsPkHash = aliceWots` — regardless of how maliciously the pool
    constructed all other leaves/dropouts in `root`! -/
theorem smt_unique_wots_binding
    {nodeHash : Hash32 → Hash32 → Hash32}
    {smtLeafHash : Nat → OutPoint → Hash32 → Hash32}
    (hnodeInj : NodeHashInjective nodeHash)
    (hleafInj : SmtLeafHashInjective smtLeafHash)
    {epochIndex : Nat} {op : OutPoint} {wots₁ wots₂ root : Hash32}
    {sibs₁ sibs₂ : List Hash32}
    (h₁ : smtVerify nodeHash smtLeafHash epochIndex op wots₁ sibs₁ root)
    (h₂ : smtVerify nodeHash smtLeafHash epochIndex op wots₂ sibs₂ root) :
    wots₁ = wots₂ := by
  have ⟨hleaf, _⟩ := smtEval_unique_leaf hnodeInj SMT_DEPTH epochIndex
    (smtLeafHash epochIndex op wots₁) (smtLeafHash epochIndex op wots₂)
    sibs₁ sibs₂ root h₁.2 h₂.2
  exact hleafInj epochIndex op wots₁ wots₂ hleaf

-- ============================================================================
-- 2c. Concrete Computational Reduction (NO Global Injectivity Assumption!)
-- ============================================================================

/-- Explicit binary node hash collision witness (holds for concrete finite-output SHA-256). -/
def HasNodeHashCollision (nodeHash : Hash32 → Hash32 → Hash32) : Prop :=
  ∃ a₁ b₁ a₂ b₂, (a₁ ≠ a₂ ∨ b₁ ≠ b₂) ∧ nodeHash a₁ b₁ = nodeHash a₂ b₂

/-- Explicit SMT leaf hash collision witness for fixed `(epochIndex, op)`. -/
def HasSmtLeafCollision (smtLeafHash : Nat → OutPoint → Hash32 → Hash32)
    (epochIndex : Nat) (op : OutPoint) : Prop :=
  ∃ w₁ w₂, w₁ ≠ w₂ ∧ smtLeafHash epochIndex op w₁ = smtLeafHash epochIndex op w₂

/-- Constructive depth induction without global injectivity: any two valid `smtEval` paths reaching
    the same root from distinct leaves yield an explicit `nodeHash` collision along the path! -/
theorem smtEval_distinct_leaves_yield_node_collision
    {nodeHash : Hash32 → Hash32 → Hash32}
    (depth idx : Nat) (leaf₁ leaf₂ : Hash32) (sibs₁ sibs₂ : List Hash32) (root : Hash32)
    (hne : leaf₁ ≠ leaf₂)
    (h₁ : smtEval nodeHash depth idx leaf₁ sibs₁ = some root)
    (h₂ : smtEval nodeHash depth idx leaf₂ sibs₂ = some root) :
    HasNodeHashCollision nodeHash := by
  induction depth generalizing idx leaf₁ leaf₂ sibs₁ sibs₂ with
  | zero =>
    cases sibs₁ with
    | cons _ _ => simp [smtEval] at h₁
    | nil =>
      cases sibs₂ with
      | cons _ _ => simp [smtEval] at h₂
      | nil =>
        simp only [smtEval, Option.some.injEq] at h₁ h₂
        exact absurd (h₁.trans h₂.symm) hne
  | succ d ih =>
    cases sibs₁ with
    | nil => simp [smtEval] at h₁
    | cons s₁ r₁ =>
      cases sibs₂ with
      | nil => simp [smtEval] at h₂
      | cons s₂ r₂ =>
        simp only [smtEval] at h₁ h₂
        by_cases hbit : (idx % 2 == 0) = true
        · simp only [hbit, ↓reduceIte] at h₁ h₂
          by_cases hpeq : nodeHash leaf₁ s₁ = nodeHash leaf₂ s₂
          · exact ⟨leaf₁, s₁, leaf₂, s₂, Or.inl hne, hpeq⟩
          · exact ih (idx / 2) (nodeHash leaf₁ s₁) (nodeHash leaf₂ s₂) r₁ r₂ hpeq h₁ h₂
        · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at h₁ h₂
          by_cases hpeq : nodeHash s₁ leaf₁ = nodeHash s₂ leaf₂
          · exact ⟨s₁, leaf₁, s₂, leaf₂, Or.inr hne, hpeq⟩
          · exact ih (idx / 2) (nodeHash s₁ leaf₁) (nodeHash s₂ leaf₂) r₁ r₂ hpeq h₁ h₂

/-- **CONCRETE COMPUTATIONAL SECURITY REDUCTION (Zero Ideal-Hash Assumption!):**
    Valid directly for real finite-output SHA-256 (which is NOT globally injective):
    if ANY adversary produces two verifying 28-level SMT proofs at `(epochIndex, op, root)` for
    distinct WOTS destinations `wots₁ ≠ wots₂`, we constructively extract EITHER an explicit
    `smtLeafHash` collision OR an explicit `nodeHash` collision! -/
theorem smt_equivocation_extracts_collision
    {nodeHash : Hash32 → Hash32 → Hash32}
    {smtLeafHash : Nat → OutPoint → Hash32 → Hash32}
    {epochIndex : Nat} {op : OutPoint} {wots₁ wots₂ root : Hash32}
    {sibs₁ sibs₂ : List Hash32}
    (hne : wots₁ ≠ wots₂)
    (h₁ : smtVerify nodeHash smtLeafHash epochIndex op wots₁ sibs₁ root)
    (h₂ : smtVerify nodeHash smtLeafHash epochIndex op wots₂ sibs₂ root) :
    HasSmtLeafCollision smtLeafHash epochIndex op ∨ HasNodeHashCollision nodeHash := by
  by_cases hleq : smtLeafHash epochIndex op wots₁ = smtLeafHash epochIndex op wots₂
  · exact Or.inl ⟨wots₁, wots₂, hne, hleq⟩
  · exact Or.inr (smtEval_distinct_leaves_yield_node_collision
      SMT_DEPTH epochIndex
      (smtLeafHash epochIndex op wots₁) (smtLeafHash epochIndex op wots₂)
      sibs₁ sibs₂ root hleq h₁.2 h₂.2)

end QuantumPortal

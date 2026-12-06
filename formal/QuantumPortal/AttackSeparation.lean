import QuantumPortal.Types
import QuantumPortal.Merkle
import QuantumPortal.Semantics
import QuantumPortal.Lemmas
import QuantumPortal.Theorems

/-!
# Quantum Portal Formal Attack Separation & Audit-Hardening Theorems

Machine-checked Lean 4 proofs (ZERO `sorry`s, ZERO custom axioms) validating:
1. **`old_scheme_allows_malicious_pool_later_spend`:** Proves CONSTRUCTIVELY that the old
   bag-of-leaves Merkle tree (`R_pool` v0) FAILS against a malicious pool + post-Q-Day CRQC,
   enabling a valid 2-step theft `(tx1 = Tx_portal', tx2 = PQ Tx)` even when hashes are 100%
   collision-free and the attacker cannot forge Alice's WOTS+ key!
2. **`new_smt_scheme_blocks_malicious_pool_later_spend`:** Proves UNIVERSALLY that under the
   new 28-level canonical SMT (`R_pool` v1) + hash collision resistance, NO transaction `tx1`
   created by a malicious pool (even with total CRQC legacy-key forgery) can EVER enable a
   valid subsequent spend `tx2` of Alice's funds at any height `h₂ ≥ hStart`!
3. **`zero_confiscation_block_chain_from_stark_soundness`:** Derives zero confiscation over
   arbitrary `ValidBlockChain`s directly from `StarkSound` + `OwnerAuthorized` (closing T3-H2).
4. **`pool_anchor_reachable_from_empty_epochs`:** Proves a valid `PoolAnchor` binding is
   reachable from `epochRoots = []` via automatic Epoch creation at `hStart` (closing T3-H3).
5. **`applyBlockWithUndo_fst_eq_applyBlock` & `state_equiv_preserves_clean_supply`:**
   Proves literal forward equality between `applyBlockWithUndo` and `applyBlock`, and exact
   supply preservation under `StateEquiv` on key-unique states (closing T3-L2).
-/

namespace QuantumPortal

-- ============================================================================
-- 1. OLD SCHEME MODEL (Bag-of-Leaves Merkle Tree) & CONSTRUCTIVE ATTACK PROOF
-- ============================================================================

/-- Old v0 portal proof entry carrying a plain `BagMerkleStep` path. -/
structure OldBagPortalProofEntry where
  txid : Hash32
  poolRoot : Hash32
  bagProof : List BagMerkleStep
  deriving DecidableEq, Repr

/-- Old v0 `Tx_portal` validity: identical to `IsValidPortalTx` except verifying membership
    in a plain bag-of-leaves binary Merkle tree (`bagMerkleVerify`) instead of a 28-level SMT! -/
def OldBagPortalTx (oracle : CryptoOracle) (bagLeafHash : OutPoint → Hash32 → Hash32)
    (params : ChainParams) (poolRoots : List Hash32)
    (portalProofs : List OldBagPortalProofEntry)
    (u : UtxoSet) (tx : Transaction) : Prop :=
  ∃ inp e bound wotsPkHash expectedRoot proofEntry,
    tx.inputs = [inp] ∧
    lookupUtxo u inp.prevout = some e ∧
    e.output.scriptPubKey.isLegacySpendable = true ∧
    e.firstPool = some bound ∧
    inp.locktimeEnabled = true ∧
    tx.lockTime = params.hCut ∧
    poolRoots[bound.poolId]? = some expectedRoot ∧
    tx.outputs = [
      { value := e.output.value, scriptPubKey := .op2WotsPortal wotsPkHash },
      { value := 0, scriptPubKey := .opReturn expectedRoot }
    ] ∧
    proofEntry ∈ portalProofs ∧
    proofEntry.txid = tx.txid ∧
    proofEntry.poolRoot = expectedRoot ∧
    bagMerkleVerify oracle.nodeHash bagLeafHash inp.prevout wotsPkHash proofEntry.bagProof expectedRoot

/-- Old v0 post-cutoff soft-fork transaction validity using `OldBagPortalTx`. -/
def OldBagSoftForkValidTx (oracle : CryptoOracle) (bagLeafHash : OutPoint → Hash32 → Hash32)
    (params : ChainParams) (h : BlockHeight)
    (poolRoots : List Hash32) (portalProofs : List OldBagPortalProofEntry)
    (u : UtxoSet) (tx : Transaction) (legacyFee pqFee : Satoshis) : Prop :=
  h > params.hCut ∧
  LegacyValidTx oracle h u tx (legacyFee + pqFee) ∧
  isPoolAnchorTx u tx = false ∧
  ((OldBagPortalTx oracle bagLeafHash params poolRoots portalProofs u tx ∧ legacyFee = 0 ∧ pqFee = 0) ∨
   (IsValidLegacyPartitionTx u tx ∧ pqFee = 0) ∨
   (IsValidPqTx oracle params h u tx ∧ legacyFee = 0))

/-- **THEOREM 3d (OLD SCHEME FAILS — Constructive Malicious-Pool Later-Spend Attack):**
    For **EVERY** choice of hash functions `(nodeHash, bagLeafHash)` (even 100% collision-free,
    injective ones!), ANY distinct WOTS keys `aliceWots ≠ attackerWots`, ANY `attackerFalcon`,
    and ANY `fee ≤ val`:
    Even though:
    1. Alice genuinely verifies her Round-1 proof for `(aliceOp, aliceWots)` against `maliciousRoot`, AND
    2. The adversary has **ZERO ability to forge Alice's WOTS+ signature** (`∀ tx i o, ¬ oracle.wotsSigValid tx i o aliceWots`),
    there EXIST a `maliciousRoot`, a post-cutoff `tx1` (spending Alice's committed UTXO), AND a
    subsequent `tx2` (spending `(tx1.txid, 0)` to `attackerFalcon` for `val - fee`) such that
    **BOTH `tx1` and `tx2` pass the old bag-of-leaves scheme's consensus rules!** -/
theorem old_scheme_allows_malicious_pool_later_spend
    (nodeHash : Hash32 → Hash32 → Hash32)
    (bagLeafHash : OutPoint → Hash32 → Hash32)
    (aliceWots attackerWots attackerFalcon : Hash32)
    (hdiff : attackerWots ≠ aliceWots)
    (val fee : Nat) (hfee : fee ≤ val) :
    let params : ChainParams := { hStart := 1, epochInterval := 10, hCut := 5, hPqActive := 5, blockSubsidy := 312500000 }
    let oracle : CryptoOracle := {
      legacySigValid  := fun _ _ _ => True
      wotsSigValid    := fun _ _ _ wpk => wpk ≠ aliceWots
      falconSigValid  := fun _ _ _ _ => True
      nodeHash        := nodeHash
      smtLeafHash     := fun _ op w => bagLeafHash op w
      portalExtCommit := fun _ => 0
      starkValid      := fun _ _ _ _ _ => True
    }
    let aliceOp : OutPoint := { txid := 1, vout := 0 }
    let aliceEntry : UtxoEntry := {
      output := { value := val, scriptPubKey := .p2tr 42 }
      firstPool := some { poolId := 0, epochIndex := 7 }
    }
    let u0 : UtxoSet := [(aliceOp, aliceEntry)]
    ∃ (maliciousRoot : Hash32)
      (aliceRound1Proof : List BagMerkleStep)
      (portalProofs : List OldBagPortalProofEntry)
      (tx1 tx2 : Transaction),
      -- (1) Alice's Round-1 check genuinely passes against `maliciousRoot`!
      bagMerkleVerify nodeHash bagLeafHash aliceOp aliceWots aliceRound1Proof maliciousRoot ∧
      -- (2) Adversary CANNOT forge Alice's WOTS+ signature!
      (∀ tx idx outs, ¬ oracle.wotsSigValid tx idx outs aliceWots) ∧
      -- (3) Malicious pool's post-Q-Day `tx1` (spending Alice's UTXO) is VALID under OLD rules!
      OldBagSoftForkValidTx oracle bagLeafHash params 6 [maliciousRoot] portalProofs u0 tx1 0 0 ∧
      -- (4) Malicious pool's follow-up `tx2` (stealing `val - fee` to `attackerFalcon`) is ALSO VALID!
      let u1 := (applyTx u0 [maliciousRoot] tx1).1
      SoftForkValidTx oracle params 6 [] [maliciousRoot] [] u1 tx2 0 fee ∧
      tx2.outputs = [{ value := val - fee, scriptPubKey := .op3PqFalcon attackerFalcon }] := by
  intro params oracle aliceOp aliceEntry u0
  rcases old_bag_merkle_equivocation_exists nodeHash bagLeafHash aliceOp aliceWots attackerWots with
    ⟨maliciousRoot, aliceProof, attackerProof, haliceOk, hattackerOk⟩
  let tx1 : Transaction := {
    txid := 100
    inputs := [{ prevout := aliceOp, locktimeEnabled := true, witnessTag := 0, poolAnchor := none }]
    outputs := [
      { value := val, scriptPubKey := .op2WotsPortal attackerWots },
      { value := 0, scriptPubKey := .opReturn maliciousRoot }
    ]
    lockTime := 5
  }
  let pe : OldBagPortalProofEntry := {
    txid := 100
    poolRoot := maliciousRoot
    bagProof := attackerProof
  }
  let op2Out : OutPoint := { txid := 100, vout := 0 }
  let tx2 : Transaction := {
    txid := 200
    inputs := [{ prevout := op2Out, locktimeEnabled := false, witnessTag := 0, poolAnchor := none }]
    outputs := [{ value := val - fee, scriptPubKey := .op3PqFalcon attackerFalcon }]
    lockTime := 0
  }
  refine ⟨maliciousRoot, aliceProof, [pe], tx1, tx2, haliceOk, ?_, ?_, ?_, rfl⟩
  · -- Adversary cannot forge Alice's WOTS key
    intro _ _ _ h; exact h rfl
  · -- Step 1: `tx1` is VALID under OLD bag-of-leaves rules!
    refine ⟨by simp [params], ?_, ?_, ?_⟩
    · -- LegacyValidTx for tx1
      refine ⟨by simp [tx1], by simp [tx1], by simp [tx1], ?_, ?_, ?_⟩
      · constructor
        · simp [tx1, createdEntries, Transaction.createdUtxoPairs, Transaction.createdUtxoPairsFrom,
                ScriptPubKey.isUnspendable, NoDupKeys]
        · intro op hop
          simp only [tx1, createdEntries, Transaction.createdUtxoPairs,
            Transaction.createdUtxoPairsFrom, ScriptPubKey.isUnspendable,
            Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at hop
          subst hop
          rfl
      · intro _ _; simp [tx1]
      · refine ⟨[aliceEntry], ?_, ?_, ?_⟩
        · simp [tx1, resolveInputs, u0, lookupUtxo]
        · simp [tx1, Transaction.sumOutputs, sumEntryValues, aliceEntry]
        · intro idx inp e hi he
          cases idx with
          | zero =>
            simp only [tx1, List.getElem?_cons_zero, Option.some.injEq] at hi he
            subst he
            exact ⟨by simp [aliceEntry, ScriptPubKey.isUnspendable], fun _ => trivial⟩
          | succ n => simp [tx1] at hi
    · -- isPoolAnchorTx u0 tx1 = false
      simp [isPoolAnchorTx, tx1, u0, lookupUtxo, aliceEntry, ScriptPubKey.isPoolAnchorMarker]
    · -- OldBagPortalTx holds via hidden dropout leaf `attackerProof`!
      left
      refine ⟨?_, rfl, rfl⟩
      refine ⟨{ prevout := aliceOp, locktimeEnabled := true, witnessTag := 0, poolAnchor := none },
        aliceEntry, { poolId := 0, epochIndex := 7 }, attackerWots, maliciousRoot, pe,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.mem_cons_self .., rfl, rfl, hattackerOk⟩
  · -- Step 2: `tx2` spending `(tx1.txid, 0)` with `attackerWots` is 100% VALID!
    have hu1 : (applyTx u0 [maliciousRoot] tx1).1 =
        [(op2Out, { output := { value := val, scriptPubKey := .op2WotsPortal attackerWots }, firstPool := none })] := rfl
    have hluOp2 : lookupUtxo (applyTx u0 [maliciousRoot] tx1).1 op2Out =
        some { output := { value := val, scriptPubKey := .op2WotsPortal attackerWots }, firstPool := none } := by
      rw [hu1]; rfl
    have hnotPool2 : isPoolAnchorTx (applyTx u0 [maliciousRoot] tx1).1 tx2 = false := by
      rw [hu1]; simp [isPoolAnchorTx, tx2, lookupUtxo, ScriptPubKey.isPoolAnchorMarker]
    constructor
    · -- LegacyValidTx for tx2
      refine ⟨by simp [tx2], by simp [tx2], by simp [tx2], ?_, ?_, ?_⟩
      · constructor
        · simp [tx2, createdEntries, Transaction.createdUtxoPairs, Transaction.createdUtxoPairsFrom,
                ScriptPubKey.isUnspendable, NoDupKeys]
        · intro op hop
          simp only [tx2, createdEntries, Transaction.createdUtxoPairs,
            Transaction.createdUtxoPairsFrom, ScriptPubKey.isUnspendable,
            Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at hop
          subst hop
          rw [hu1]; rfl
      · intro _ hpos; simp [tx2] at hpos
      · refine ⟨[{ output := { value := val, scriptPubKey := .op2WotsPortal attackerWots }, firstPool := none }], ?_, ?_, ?_⟩
        · simp [tx2, resolveInputs, hluOp2]
        · simp [tx2, Transaction.sumOutputs, sumEntryValues]
          exact Nat.sub_add_cancel hfee
        · intro idx inp e hi he
          cases idx with
          | zero =>
            simp only [tx2, List.getElem?_cons_zero, Option.some.injEq] at hi he
            subst he
            exact ⟨by simp [ScriptPubKey.isUnspendable], fun h => by simp [ScriptPubKey.isLegacySpendable] at h⟩
          | succ n => simp [tx2] at hi
    · -- SoftFork post-cutoff Class 3 (IsValidPqTx): succeeds because attacker controls `attackerWots`!
      have hnotle : ¬ (6 : Nat) ≤ params.hCut := by simp [params]
      simp only [hnotle, ↓reduceIte]
      refine ⟨hnotPool2, ?_⟩
      right; right
      refine ⟨⟨?_, ?_⟩, trivial⟩
      · intro o ho
        simp only [tx2, List.mem_singleton] at ho
        subst ho
        refine ⟨rfl, rfl, fun hlt => by simp [params] at hlt⟩
      · refine ⟨[{ output := { value := val, scriptPubKey := .op2WotsPortal attackerWots }, firstPool := none }], ?_, ?_⟩
        · simp [tx2, resolveInputs, hluOp2]
        · intro idx e he
          cases idx with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at he
            subst he
            exact ⟨rfl, hdiff⟩
          | succ n => simp at he

-- ============================================================================
-- 2. NEW 28-LEVEL SMT SCHEME: IMPOSSIBILITY OF MALICIOUS-POOL LATER SPEND!
-- ============================================================================

/-- Helper: after a valid post-cutoff spend `tx1` of Alice's SMT-bound UTXO, `(tx1.txid, 0)` in
    `(applyTx u poolRoots tx1).1` is strictly locked to `OP_2 <aliceWotsPkHash>`! -/
theorem applyTx_portal_creates_alice_op2
    {oracle : CryptoOracle} {params : ChainParams} {h₁ : BlockHeight}
    {epochRoots poolRoots : List Hash32} {portalProofs : List PortalProofEntry}
    {u : UtxoSet} {tx₁ : Transaction} {lf₁ pf₁ : Nat}
    {op : OutPoint} {e : UtxoEntry} {bound : PoolBinding}
    {expectedRoot aliceWotsPkHash : Hash32} {aliceSiblings : List Hash32}
    (hnodeInj : NodeHashInjective oracle.nodeHash)
    (hleafInj : SmtLeafHashInjective oracle.smtLeafHash)
    (hgt₁ : h₁ > params.hCut)
    (hlu : lookupUtxo u op = some e)
    (hleg : e.output.scriptPubKey.isLegacySpendable = true)
    (hbound : e.firstPool = some bound)
    (hroot : poolRoots[bound.poolId]? = some expectedRoot)
    (haliceSmt : smtVerify oracle.nodeHash oracle.smtLeafHash
      bound.epochIndex op aliceWotsPkHash aliceSiblings expectedRoot)
    (hspends₁ : ∃ inp ∈ tx₁.inputs, inp.prevout = op)
    (hvalid₁ : SoftForkValidTx oracle params h₁ epochRoots poolRoots portalProofs u tx₁ lf₁ pf₁) :
    lookupUtxo (applyTx u poolRoots tx₁).1 { txid := tx₁.txid, vout := 0 } =
      some { output := { value := e.output.value, scriptPubKey := .op2WotsPortal aliceWotsPkHash },
             firstPool := none } := by
  have ⟨hout, _, _⟩ :=
    portal_destination_unique_under_smt_collision_resistance
      hnodeInj hleafInj hgt₁ hlu hleg hbound hroot haliceSmt hspends₁ hvalid₁
  have ⟨_, happly⟩ := applyTx_post_cutoff_no_pool hgt₁ hvalid₁
  rw [happly]
  have hcr : createdEntries tx₁ =
      [({ txid := tx₁.txid, vout := 0 },
        { output := { value := e.output.value, scriptPubKey := .op2WotsPortal aliceWotsPkHash },
          firstPool := none })] := by
    unfold createdEntries Transaction.createdUtxoPairs
    rw [hout]
    simp [Transaction.createdUtxoPairsFrom, ScriptPubKey.isUnspendable]
  rw [hcr]
  simp [lookupUtxo]

/-- Helper: at ANY height `h₂ ≥ params.hStart`, NO valid `SoftForkValidTx` can spend an
    `OP_2 <aliceWotsPkHash>` output without a valid WOTS+ signature under `aliceWotsPkHash`! -/
theorem op2_spend_requires_wots_signature
    {oracle : CryptoOracle} {params : ChainParams} {h₂ : BlockHeight}
    {er₂ pr₂ : List Hash32} {pp₂ : List PortalProofEntry}
    {u₂ : UtxoSet} {tx₂ : Transaction} {lf₂ pf₂ : Nat}
    {op₂ : OutPoint} {val : Satoshis} {aliceWotsPkHash : Hash32} {fp : Option PoolBinding}
    (hge : h₂ ≥ params.hStart)
    (hlu₂ : lookupUtxo u₂ op₂ =
      some { output := { value := val, scriptPubKey := .op2WotsPortal aliceWotsPkHash }, firstPool := fp })
    (hspends₂ : ∃ inp ∈ tx₂.inputs, inp.prevout = op₂)
    (hvalid₂ : SoftForkValidTx oracle params h₂ er₂ pr₂ pp₂ u₂ tx₂ lf₂ pf₂) :
    ∃ idx outs, oracle.wotsSigValid tx₂ idx outs aliceWotsPkHash := by
  rcases hspends₂ with ⟨inpS, hinpS, hprevS⟩
  have hsf := hvalid₂.2
  have hexIdx : ∃ (idx : Nat), tx₂.inputs[idx]? = some inpS := by
    clear hsf hvalid₂
    generalize tx₂.inputs = ins at hinpS
    induction ins with
    | nil => cases hinpS
    | cons a as ih =>
      simp only [List.mem_cons] at hinpS
      rcases hinpS with rfl | htl
      · exact ⟨0, rfl⟩
      · rcases ih htl with ⟨i, hi⟩; exact ⟨i + 1, hi⟩
  rcases hexIdx with ⟨idx, hidx⟩
  by_cases hle : h₂ ≤ params.hCut
  · -- Active commit window (`hStart ≤ h₂ ≤ hCut`):
    have hnotlt : ¬ h₂ < params.hStart := Nat.not_lt.mpr hge
    simp only [hle, hnotlt, ↓reduceIte] at hsf
    cases hpa : isPoolAnchorTx u₂ tx₂ with
    | true =>
      exfalso
      rw [hpa] at hsf
      simp only [↓reduceIte] at hsf
      rcases hsf.1 with ⟨_, _, inp0, rest, _, _, hin, ⟨e0, hlu0, hm0, _⟩, _, _, hrest, _, _⟩
      rw [hin] at hinpS
      simp only [List.mem_cons] at hinpS
      rcases hinpS with rfl | htail
      · rw [hprevS, hlu₂] at hlu0
        simp only [Option.some.injEq] at hlu0
        subst hlu0
        simp [ScriptPubKey.isPoolAnchorMarker] at hm0
      · rcases hrest inpS htail with ⟨e', hlu', hleg'⟩
        rw [hprevS, hlu₂] at hlu'
        simp only [Option.some.injEq] at hlu'
        subst hlu'
        simp [ScriptPubKey.isLegacySpendable] at hleg'
    | false =>
      rw [hpa] at hsf
      simp only [Bool.false_eq_true, ↓reduceIte] at hsf
      rcases hsf with ⟨entries, hres, hchecks, _⟩
      rcases resolveInputs_getElem? hres hidx with ⟨e', he', hlu'⟩
      rw [hprevS, hlu₂] at hlu'
      simp only [Option.some.injEq] at hlu'
      subst hlu'
      exact ⟨idx, entries.map (·.output), hchecks idx _ he'⟩
  · -- Post-cutoff (`h₂ > hCut`): must be Class 3 (`IsValidPqTx`), which requires `wotsSigValid`!
    simp only [hle, ↓reduceIte] at hsf
    rcases hsf.2 with ⟨hportal, _, _⟩ | ⟨hcol, _⟩ | ⟨hpq, _⟩
    · exfalso
      rcases hportal with ⟨inp, e', _, _, _, _, hin, hlu', hleg', _⟩
      rw [hin] at hinpS
      simp only [List.mem_singleton] at hinpS
      subst hinpS
      rw [hprevS, hlu₂] at hlu'
      simp only [Option.some.injEq] at hlu'
      subst hlu'
      simp [ScriptPubKey.isLegacySpendable] at hleg'
    · exfalso
      rcases hcol.1 inpS hinpS with ⟨e', hlu', hleg', _⟩
      rw [hprevS, hlu₂] at hlu'
      simp only [Option.some.injEq] at hlu'
      subst hlu'
      simp [ScriptPubKey.isLegacySpendable] at hleg'
    · rcases hpq.2 with ⟨entries, hres, hchecks⟩
      rcases resolveInputs_getElem? hres hidx with ⟨e', he', hlu'⟩
      rw [hprevS, hlu₂] at hlu'
      simp only [Option.some.injEq] at hlu'
      subst hlu'
      exact ⟨idx, entries.map (·.output), (hchecks idx _ he').2⟩

/-- **THEOREM 3e (NEW 28-LEVEL SMT PASSES — Malicious Pool Cannot Enable ANY Later Spend!):**
    Directly answers the exact security test on which the old scheme failed:
    Suppose:
    1. Hash functions are collision resistant (`NodeHashInjective` + `SmtLeafHashInjective`).
    2. Alice's committed legacy UTXO `op` is bound to `bound` under `expectedRoot`, and Alice
       verified her Round-1 28-level SMT proof for `aliceWotsPkHash` at slot `bound.epochIndex`.
    3. The malicious pool controls ALL other leaves/dropouts in `expectedRoot` AND has an
       arbitrary CRQC breaking ALL legacy ECDSA/Schnorr signatures (`oracle.legacySigValid` is
       completely unconstrained!), lacking ONLY the ability to forge Alice's WOTS+ signature
       (`∀ tx idx outs, ¬ oracle.wotsSigValid tx idx outs aliceWotsPkHash`).

    Then for **EVERY** valid post-cutoff transaction `tx₁` spending Alice's UTXO `op`, AND for
    **EVERY** subsequent transaction `tx₂` attempting to spend `(tx₁.txid, 0)` (whether in the
    EXACT SAME block as a CPFP child OR in ANY later state `u₂` preserving that output) at ANY
    height `h₂ ≥ hStart`: **`SoftForkValidTx ... u₂ tx₂ ...` is IMPOSSIBLE (`False`)!** -/
theorem new_smt_scheme_blocks_malicious_pool_later_spend
    {oracle : CryptoOracle} {params : ChainParams} {h₁ h₂ : BlockHeight}
    {er₁ er₂ pr₁ pr₂ : List Hash32}
    {pp₁ pp₂ : List PortalProofEntry}
    {u₀ u₂ : UtxoSet} {tx₁ tx₂ : Transaction} {lf₁ pf₁ lf₂ pf₂ : Nat}
    {op : OutPoint} {e : UtxoEntry} {bound : PoolBinding}
    {expectedRoot aliceWotsPkHash : Hash32} {aliceSiblings : List Hash32}
    (hnodeInj : NodeHashInjective oracle.nodeHash)
    (hleafInj : SmtLeafHashInjective oracle.smtLeafHash)
    (hgt₁ : h₁ > params.hCut)
    (hge₂ : h₂ ≥ params.hStart)
    (hlu₀ : lookupUtxo u₀ op = some e)
    (hleg : e.output.scriptPubKey.isLegacySpendable = true)
    (hbound : e.firstPool = some bound)
    (hroot : pr₁[bound.poolId]? = some expectedRoot)
    (haliceSmt : smtVerify oracle.nodeHash oracle.smtLeafHash
      bound.epochIndex op aliceWotsPkHash aliceSiblings expectedRoot)
    (hnoForgeWots : ∀ tx idx outs, ¬ oracle.wotsSigValid tx idx outs aliceWotsPkHash)
    (hspends₁ : ∃ inp ∈ tx₁.inputs, inp.prevout = op)
    (hvalid₁ : SoftForkValidTx oracle params h₁ er₁ pr₁ pp₁ u₀ tx₁ lf₁ pf₁)
    -- `u₂` is either immediately `(applyTx u₀ pr₁ tx₁).1` (same-block CPFP) or any later UTXO set
    -- still holding `tx₁`'s created `OP_2` output!
    (hu₂_preserves : lookupUtxo u₂ { txid := tx₁.txid, vout := 0 } =
      lookupUtxo (applyTx u₀ pr₁ tx₁).1 { txid := tx₁.txid, vout := 0 })
    (hspends₂ : ∃ inp ∈ tx₂.inputs, inp.prevout = { txid := tx₁.txid, vout := 0 }) :
    ¬ SoftForkValidTx oracle params h₂ er₂ pr₂ pp₂ u₂ tx₂ lf₂ pf₂ := by
  intro hvalid₂
  have hluOp2_u1 :=
    applyTx_portal_creates_alice_op2
      hnodeInj hleafInj hgt₁ hlu₀ hleg hbound hroot haliceSmt hspends₁ hvalid₁
  rw [hluOp2_u1] at hu₂_preserves
  have ⟨idx, outs, hwots⟩ :=
    op2_spend_requires_wots_signature hge₂ hu₂_preserves hspends₂ hvalid₂
  exact hnoForgeWots tx₂ idx outs hwots

-- ============================================================================
-- 3. AUDIT-HARDENING THEOREMS (Closing T3-H2, T3-H3, T3-L2)
-- ============================================================================

/-- STARK Verifier Soundness predicate: every `(op, epochIndex)` pair in a STARK-verified
    pool anchor payload MUST have been genuinely authorized by `op`'s owner! -/
def StarkSound (oracle : CryptoOracle) (ownerAuthorized : OutPoint → Prop) : Prop :=
  ∀ eroot rpool entries hcut proof,
    oracle.starkValid eroot rpool entries hcut proof →
    ∀ p ∈ entries, ownerAuthorized p.1

private theorem zero_confiscation_single_tx
    {oracle : CryptoOracle} {params : ChainParams} {h : BlockHeight}
    {epochRoots poolRoots : List Hash32} {portalProofs : List PortalProofEntry}
    {u : UtxoSet} {tx : Transaction} {lf pf : Nat}
    {ownerAuthorized : OutPoint → Prop} {op : OutPoint} {e : UtxoEntry}
    (hsound : StarkSound oracle ownerAuthorized)
    (hunauth : ¬ ownerAuthorized op)
    (hlu : lookupUtxo u op = some e)
    (hnotSpent : ∀ inp ∈ tx.inputs, inp.prevout ≠ op)
    (hvalid : SoftForkValidTx oracle params h epochRoots poolRoots portalProofs u tx lf pf) :
    lookupUtxo (applyTx u poolRoots tx).1 op = some e := by
  have hnotInMap : op ∉ tx.inputs.map (·.prevout) := by
    intro hm
    rcases List.mem_map.mp hm with ⟨inp, hinp, heq⟩
    exact hnotSpent inp hinp heq
  have hfresh := hvalid.1.2.2.2.1
  have hcrNone : lookupUtxo (createdEntries tx) op = none := by
    apply lookupUtxo_none_of_not_mem
    intro hm
    have hnone := hfresh.2 op hm
    rw [hlu] at hnone; cases hnone
  have hremEq : lookupUtxo (removeUtxos u (tx.inputs.map (·.prevout))) op = some e := by
    rw [lookupUtxo_removeUtxos_not_mem u _ hnotInMap, hlu]
  unfold applyTx
  cases hin : tx.inputs with
  | nil =>
    rw [lookupUtxo_append, hcrNone]
    simpa [hin] using hremEq
  | cons inp0 rest =>
    simp only
    cases hlu0 : lookupUtxo u inp0.prevout with
    | none =>
      rw [lookupUtxo_append, hcrNone]
      simpa [hin] using hremEq
    | some e0 =>
      cases hpa0 : inp0.poolAnchor with
      | none =>
        rw [lookupUtxo_append, hcrNone]
        simpa [hin] using hremEq
      | some payload =>
        by_cases hm0 : e0.output.scriptPubKey.isPoolAnchorMarker = true
        · simp only [hm0, ↓reduceIte]
          by_cases hne : (newlyBoundOutpoints (removeUtxos u ((inp0 :: rest).map (·.prevout))) payload.committedEntries).isEmpty = true
          · simp only [hne, ↓reduceIte]
            rw [lookupUtxo_append, hcrNone]
            simpa [hin] using hremEq
          · simp only [hne, Bool.false_eq_true, ↓reduceIte]
            have hisPa : isPoolAnchorTx u tx = true := by
              unfold isPoolAnchorTx
              rw [hin]
              simp [hpa0]
            have hsf := hvalid.2
            by_cases hle : h ≤ params.hCut
            · simp only [hle, ↓reduceIte] at hsf
              by_cases hlt : h < params.hStart
              · simp only [hlt, ↓reduceIte] at hsf
                have hpaNone := hsf.1 inp0 (by rw [hin]; exact List.mem_cons_self ..)
                rw [hpa0] at hpaNone; cases hpaNone
              · simp only [hlt, ↓reduceIte, hisPa] at hsf
                rcases hsf.1 with ⟨_, _, inp0', rest', payload', eroot, hin', _, hpa0', _, _, _, hstark, _⟩
                rw [hin] at hin'
                simp only [List.cons.injEq] at hin'
                rcases hin' with ⟨rfl, _⟩
                rw [hpa0] at hpa0'
                simp only [Option.some.injEq] at hpa0'
                subst hpa0'
                have hnotMemPayload : ∀ p ∈ payload.committedEntries, p.1 ≠ op := by
                  intro p hp heq
                  have hauth := hsound eroot payload.poolRoot payload.committedEntries params.hCut payload.starkProof hstark p hp
                  rw [heq] at hauth
                  exact hunauth hauth
                rw [lookupUtxo_append, hcrNone, bindFirstPool_preserves_not_mem hnotMemPayload]
                simpa [hin] using hremEq
            · simp only [hle, ↓reduceIte] at hsf
              rw [hisPa] at hsf
              cases hsf.1
        · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
          rw [lookupUtxo_append, hcrNone]
          simpa [hin] using hremEq

private theorem zero_confiscation_txs
    {oracle : CryptoOracle} {params : ChainParams} {h : BlockHeight}
    {epochRoots poolRoots : List Hash32} {portalProofs : List PortalProofEntry}
    {u : UtxoSet} {txs : List Transaction} {lf pf : Nat}
    {ownerAuthorized : OutPoint → Prop} {op : OutPoint} {e : UtxoEntry}
    (hsound : StarkSound oracle ownerAuthorized)
    (hunauth : ¬ ownerAuthorized op)
    (hlu : lookupUtxo u op = some e)
    (hnotSpent : ∀ tx ∈ txs, ∀ inp ∈ tx.inputs, inp.prevout ≠ op)
    (hvalid : SoftForkValidTxs oracle params h epochRoots portalProofs u poolRoots txs lf pf) :
    lookupUtxo (applyTxs u poolRoots txs).1 op = some e := by
  induction hvalid with
  | nil => exact hlu
  | @cons u pr tx rest txLf txPf restLf restPf htx _ ih =>
    simp only [applyTxs]
    have hstep := zero_confiscation_single_tx hsound hunauth hlu
      (hnotSpent tx (List.mem_cons_self ..)) htx
    exact ih hstep (fun t ht => hnotSpent t (List.mem_cons_of_mem tx ht))

/-- **THEOREM 2c (Zero Confiscation Over Valid Blockchains From STARK Soundness — Closing T3-H2):**
    Rather than assuming `op` is absent from pool batches, this theorem derives non-binding by
    induction over ANY `ValidBlockChain` directly from `StarkSound oracle ownerAuthorized`:
    if Alice never authorized enrollment (`¬ ownerAuthorized op`) and never spent `op`, then
    across arbitrarily many valid blocks containing arbitrarily many `PoolAnchor` transactions,
    `op` remains live with `firstPool = none`! -/
theorem zero_confiscation_block_chain_from_stark_soundness
    {oracle : CryptoOracle} {s : ChainState} {bs : List Block}
    {ownerAuthorized : OutPoint → Prop} {op : OutPoint} {e : UtxoEntry}
    (hsound : StarkSound oracle ownerAuthorized)
    (hunauth : ¬ ownerAuthorized op)
    (hlu : lookupUtxo s.utxos op = some e)
    (hunbound : e.firstPool = none)
    (hnotSpent : ∀ b ∈ bs, ∀ tx ∈ b.txs, ∀ inp ∈ tx.inputs, inp.prevout ≠ op)
    (hchain : ValidBlockChain oracle s bs) :
    lookupUtxo (applyBlocks s bs).utxos op = some e ∧ e.firstPool = none := by
  refine ⟨?_, hunbound⟩
  induction hchain with
  | nil => exact hlu
  | @cons s b rest hb _ ih =>
    simp only [applyBlocks]
    rcases hb with ⟨_, _, hcbFresh, _, _, lf, pf, htxs, _, _, _⟩
    have hcbNone : lookupUtxo (createdEntries b.coinbase) op = none := by
      apply lookupUtxo_none_of_not_mem
      intro hm
      have hnone := hcbFresh.2 op hm
      rw [hlu] at hnone; cases hnone
    have hluCb : lookupUtxo (createdEntries b.coinbase ++ s.utxos) op = some e := by
      rw [lookupUtxo_append, hcbNone, hlu]
    have hluAfter : lookupUtxo (applyBlock s b).utxos op = some e := by
      unfold applyBlock
      simp only
      exact zero_confiscation_txs hsound hunauth hluCb
        (hnotSpent b (List.mem_cons_self ..)) htxs
    exact ih hluAfter (fun blk hblk => hnotSpent blk (List.mem_cons_of_mem b hblk))

/-- **THEOREM 5c (Reachability of Pool Anchors From Empty Epochs — Closing T3-H3):**
    Starting from an initial `ChainState` with `epochRoots = []` and `poolRoots = []` (matching
    Rust's `ChainState::new`), there exists a valid 2-block trace `[b1, b2]` where:
    - Block 1 (`height = hStart = 1`) opens Epoch 0 automatically, and
    - Block 2 (`height = 2 ≤ hCut`) executes a valid `PoolAnchor` binding Alice's UTXO to
      `some { poolId := 0, epochIndex := 0 }`! -/
theorem pool_anchor_reachable_from_empty_epochs :
    let params : ChainParams := { hStart := 1, epochInterval := 10, hCut := 5, hPqActive := 5, blockSubsidy := 312500000 }
    let oracle : CryptoOracle := {
      legacySigValid  := fun _ _ _ => True
      wotsSigValid    := fun _ _ _ _ => True
      falconSigValid  := fun _ _ _ _ => True
      nodeHash        := fun a b => a + b
      smtLeafHash     := fun i _ w => i + w
      portalExtCommit := fun _ => 0
      starkValid      := fun _ _ _ _ _ => True
    }
    let aliceOp : OutPoint := { txid := 1, vout := 0 }
    let carrierOp : OutPoint := { txid := 2, vout := 0 }
    let feeOp : OutPoint := { txid := 3, vout := 0 }
    let s0 : ChainState := {
      params := params
      height := 0
      utxos := [
        (aliceOp,   { output := { value := 1000, scriptPubKey := .p2wpkh 11 }, firstPool := none }),
        (carrierOp, { output := { value := 0,    scriptPubKey := .op2PoolAnchorMarker }, firstPool := none }),
        (feeOp,     { output := { value := 500,  scriptPubKey := .p2wpkh 22 }, firstPool := none })
      ]
      poolRoots := []
      epochRoots := []
    }
    ∃ (b1 b2 : Block),
      ValidBlockChain oracle s0 [b1, b2] ∧
      (applyBlocks s0 [b1, b2]).epochRoots.length = 1 ∧
      (applyBlocks s0 [b1, b2]).poolRoots = [999] ∧
      lookupUtxo (applyBlocks s0 [b1, b2]).utxos aliceOp =
        some { output := { value := 1000, scriptPubKey := .p2wpkh 11 },
               firstPool := some { poolId := 0, epochIndex := 0 } } := by
  intro params oracle aliceOp carrierOp feeOp s0
  let cb1 : Transaction := {
    txid := 10
    inputs := []
    outputs := [{ value := 312500000, scriptPubKey := .p2wpkh 99 }]
    lockTime := 0
  }
  let b1 : Block := { height := 1, coinbase := cb1, txs := [], portalProofs := [] }
  let cb2 : Transaction := {
    txid := 20
    inputs := []
    outputs := [{ value := 312500100, scriptPubKey := .p2wpkh 99 }]
    lockTime := 0
  }
  let anchorPayload : PoolAnchorPayload := {
    epochId := 0
    poolRoot := 999
    committedEntries := [(aliceOp, 0)]
    starkProof := 777
  }
  let anchorTx : Transaction := {
    txid := 21
    inputs := [
      { prevout := carrierOp, locktimeEnabled := false, witnessTag := 0, poolAnchor := some anchorPayload },
      { prevout := feeOp,     locktimeEnabled := false, witnessTag := 0, poolAnchor := none }
    ]
    outputs := [{ value := 400, scriptPubKey := .p2wpkh 22 }]
    lockTime := 0
  }
  let b2 : Block := { height := 2, coinbase := cb2, txs := [anchorTx], portalProofs := [] }
  have hb1 : SoftForkValidBlock oracle s0 b1 := by
    refine ⟨rfl, by simp [b1, cb1], ?_, ?_, ?_, 0, 0, SoftForkValidTxs.nil, by simp [b1, cb1, Transaction.sumOutputs, s0, params], ?_, ?_⟩
    · constructor
      · simp [b1, cb1, createdEntries, Transaction.createdUtxoPairs, Transaction.createdUtxoPairsFrom,
              ScriptPubKey.isUnspendable, NoDupKeys]
      · intro op hop
        simp only [b1, cb1, createdEntries, Transaction.createdUtxoPairs, Transaction.createdUtxoPairsFrom,
          ScriptPubKey.isUnspendable, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
          List.mem_singleton] at hop
        subst hop; rfl
    · intro op hop
      simp only [applyBlockWithUndo, applyTxsWithUndo, b1, cb1, createdEntries,
        Transaction.createdUtxoPairs, Transaction.createdUtxoPairsFrom, ScriptPubKey.isUnspendable,
        Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.append_nil,
        List.mem_singleton] at hop
      subst hop; rfl
    · intro _
      unfold ValidPortalExtension
      simp only [b1, cb1, collectPortalTxids, List.filter_cons, ScriptPubKey.isQprtOutput,
        Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.isEmpty_nil]
      exact ⟨List.Pairwise.nil, rfl, (fun _ h => by cases h), Or.inl trivial⟩
    · intro _ o ho
      simp only [b1, cb1, List.mem_singleton] at ho
      subst ho
      exact ⟨(fun hm => by simp [ScriptPubKey.isPoolAnchorMarker] at hm), (fun _ _ heq => by cases heq)⟩
    · intro hgt; simp [b1, s0, params] at hgt
  have hb2 : SoftForkValidBlock oracle (applyBlock s0 b1) b2 := by
    refine ⟨rfl, by simp [b2, cb2], ?_, ?_, ?_, 100, 0, ?_, by simp [b2, cb2, Transaction.sumOutputs, applyBlock, s0, params], ?_, ?_⟩
    · constructor
      · simp [b2, cb2, createdEntries, Transaction.createdUtxoPairs, Transaction.createdUtxoPairsFrom,
              ScriptPubKey.isUnspendable, NoDupKeys]
      · intro op hop
        simp only [b2, cb2, createdEntries, Transaction.createdUtxoPairs, Transaction.createdUtxoPairsFrom,
          ScriptPubKey.isUnspendable, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
          List.mem_singleton] at hop
        subst hop; rfl
    · intro op hop
      change op ∈ [{ txid := 20, vout := 0 }, { txid := 21, vout := 0 }] at hop
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with rfl | rfl <;> rfl
    · intro _
      unfold ValidPortalExtension
      simp only [b2, cb2, collectPortalTxids, isPortalTxAt, applyBlock, s0, params,
        List.filter_cons, ScriptPubKey.isQprtOutput, Bool.false_eq_true, ↓reduceIte,
        List.filter_nil, List.isEmpty_nil]
      have hnotgt : ¬ (2 > 5) := by decide
      simp only [decide_eq_false hnotgt, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨List.Pairwise.nil, rfl, (fun _ h => by cases h), Or.inl trivial⟩
    · apply SoftForkValidTxs.cons _ SoftForkValidTxs.nil
      · constructor
        · -- LegacyValidTx for anchorTx
          refine ⟨by simp [anchorTx], by simp [anchorTx], by decide, ?_, ?_, ?_⟩
          · constructor
            · simp [anchorTx, createdEntries, Transaction.createdUtxoPairs, Transaction.createdUtxoPairsFrom,
                    ScriptPubKey.isUnspendable, NoDupKeys]
            · intro op hop
              simp only [anchorTx, createdEntries, Transaction.createdUtxoPairs, Transaction.createdUtxoPairsFrom,
                ScriptPubKey.isUnspendable, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
                List.mem_singleton] at hop
              subst hop; rfl
          · intro _ hpos; simp [anchorTx] at hpos
          · refine ⟨[
              { output := { value := 0, scriptPubKey := .op2PoolAnchorMarker }, firstPool := none },
              { output := { value := 500, scriptPubKey := .p2wpkh 22 }, firstPool := none }
            ], rfl, rfl, ?_⟩
            intro idx inp e hi he
            cases idx with
            | zero =>
              simp only [anchorTx, List.getElem?_cons_zero, Option.some.injEq] at hi he
              subst he
              exact ⟨by simp [ScriptPubKey.isUnspendable], fun _ => trivial⟩
            | succ n =>
              cases n with
              | zero =>
                simp only [anchorTx, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi he
                subst he
                exact ⟨by simp [ScriptPubKey.isUnspendable], fun _ => trivial⟩
              | succ m => simp [anchorTx] at hi
        · -- IsValidPoolAnchorTx holds against newly created Epoch 0!
          have hle2 : b2.height ≤ (applyBlock s0 b1).params.hCut := by decide
          have hnotlt2 : ¬ b2.height < (applyBlock s0 b1).params.hStart := by decide
          simp only [hle2, hnotlt2, ↓reduceIte]
          refine ⟨⟨by decide, by decide,
            { prevout := carrierOp, locktimeEnabled := false, witnessTag := 0, poolAnchor := some anchorPayload },
            [{ prevout := feeOp, locktimeEnabled := false, witnessTag := 0, poolAnchor := none }],
            anchorPayload, computeEpochRoot 1 (applyBlock s0 b1).utxos,
            rfl, ⟨{ output := { value := 0, scriptPubKey := .op2PoolAnchorMarker }, firstPool := none }, rfl, rfl, rfl⟩,
            rfl, by simp [anchorPayload], ?_, rfl, trivial, fun _ => by decide⟩, trivial, ?_⟩
          · intro inp hinp
            simp only [List.mem_singleton] at hinp
            subst hinp
            exact ⟨{ output := { value := 500, scriptPubKey := .p2wpkh 22 }, firstPool := none }, rfl, rfl⟩
          · intro o ho
            simp only [anchorTx, List.mem_singleton] at ho
            subst ho
            exact ⟨(fun hm => by simp [ScriptPubKey.isPoolAnchorMarker] at hm), (fun _ _ heq => by cases heq)⟩
    · intro _ o ho
      simp only [b2, cb2, List.mem_singleton] at ho
      subst ho
      exact ⟨(fun hm => by simp [ScriptPubKey.isPoolAnchorMarker] at hm), (fun _ _ heq => by cases heq)⟩
    · intro hgt; simp [b2, applyBlock, s0, params] at hgt
  refine ⟨b1, b2, ValidBlockChain.cons hb1 (ValidBlockChain.cons hb2 ValidBlockChain.nil), rfl, rfl, rfl⟩

/-- **THEOREM 5c' (Productive → Redundant → Productive Anchor Trace — Matching Rust `PoolId` Skip):**
    Executes a concrete 3-anchor sequence `[anchor1 (aliceOp), anchor2 (aliceOp redundant!),
    anchor3 (bobOp)]` starting from `poolRoots = []`:
    - `anchor1` binds `aliceOp` to `PoolId = 0` (`poolRoots = [1001]`).
    - `anchor2` targets ONLY already-bound `aliceOp` (zero newly-bound UTXOs) and therefore
      allocates NO `PoolId` (`poolRoots` remains `[1001]`).
    - `anchor3` binds `bobOp` to `PoolId = 1` (`poolRoots = [1001, 1003]`), matching
      `sim/src/consensus.rs`! -/
theorem productive_redundant_productive_anchor_trace :
    let aliceOp : OutPoint := { txid := 1, vout := 0 }
    let bobOp : OutPoint := { txid := 2, vout := 0 }
    let c1 : OutPoint := { txid := 11, vout := 0 }
    let c2 : OutPoint := { txid := 12, vout := 0 }
    let c3 : OutPoint := { txid := 13, vout := 0 }
    let u0 : UtxoSet := [
      (aliceOp, { output := { value := 1000, scriptPubKey := .p2wpkh 11 }, firstPool := none }),
      (bobOp,   { output := { value := 2000, scriptPubKey := .p2wpkh 22 }, firstPool := none }),
      (c1,      { output := { value := 0,    scriptPubKey := .op2PoolAnchorMarker }, firstPool := none }),
      (c2,      { output := { value := 0,    scriptPubKey := .op2PoolAnchorMarker }, firstPool := none }),
      (c3,      { output := { value := 0,    scriptPubKey := .op2PoolAnchorMarker }, firstPool := none })
    ]
    let a1 : Transaction := {
      txid := 101,
      inputs := [{ prevout := c1, locktimeEnabled := false, witnessTag := 0,
                   poolAnchor := some { epochId := 0, poolRoot := 1001, committedEntries := [(aliceOp, 0)], starkProof := 1 } }],
      outputs := [],
      lockTime := 0
    }
    let a2 : Transaction := {
      txid := 102,
      inputs := [{ prevout := c2, locktimeEnabled := false, witnessTag := 0,
                   poolAnchor := some { epochId := 0, poolRoot := 1002, committedEntries := [(aliceOp, 0)], starkProof := 2 } }],
      outputs := [],
      lockTime := 0
    }
    let a3 : Transaction := {
      txid := 103,
      inputs := [{ prevout := c3, locktimeEnabled := false, witnessTag := 0,
                   poolAnchor := some { epochId := 0, poolRoot := 1003, committedEntries := [(bobOp, 1)], starkProof := 3 } }],
      outputs := [],
      lockTime := 0
    }
    let res := applyTxs u0 [] [a1, a2, a3]
    res.2 = [1001, 1003] ∧
    lookupUtxo res.1 aliceOp =
      some { output := { value := 1000, scriptPubKey := .p2wpkh 11 },
             firstPool := some { poolId := 0, epochIndex := 0 } } ∧
    lookupUtxo res.1 bobOp =
      some { output := { value := 2000, scriptPubKey := .p2wpkh 22 },
             firstPool := some { poolId := 1, epochIndex := 1 } } := by
  decide

/-- **THEOREM 5d (Literal Forward Agreement & Supply Preservation Under `StateEquiv` — Closing T3-L2):**
    1. `(applyBlockWithUndo s b).1 = applyBlock s b` definitionally/literally for every `(s, b)`.
    2. Any two key-unique `StateEquiv` states have identical `cleanEligibleSupply`. -/
private theorem applyTxsWithUndo_eq_applyTxs (u : UtxoSet) (pr : List Hash32) (txs : List Transaction) :
    ((applyTxsWithUndo u pr txs).1, (applyTxsWithUndo u pr txs).2.1) = applyTxs u pr txs := by
  induction txs generalizing u pr with
  | nil => rfl
  | cons tx rest ih =>
    simp only [applyTxsWithUndo, applyTxs]
    have h1 : ((applyTxWithUndo u pr tx).1, (applyTxWithUndo u pr tx).2.1) = applyTx u pr tx := by
      unfold applyTxWithUndo applyTx
      cases tx.inputs with
      | nil => rfl
      | cons inp0 r =>
        simp only
        cases lookupUtxo u inp0.prevout with
        | none => rfl
        | some e0 =>
          cases inp0.poolAnchor with
          | none => rfl
          | some payload =>
            by_cases hm : e0.output.scriptPubKey.isPoolAnchorMarker = true
            · simp only [hm, ↓reduceIte]
              by_cases hne : (newlyBoundOutpoints (removeUtxos u ((inp0 :: r).map (·.prevout))) payload.committedEntries).isEmpty = true
              · simp only [hne, ↓reduceIte]
              · simp only [hne, Bool.false_eq_true, ↓reduceIte]
            · simp [hm]
    have hfst : (applyTxWithUndo u pr tx).1 = (applyTx u pr tx).1 := congrArg Prod.fst h1
    have hsnd : (applyTxWithUndo u pr tx).2.1 = (applyTx u pr tx).2 := congrArg Prod.snd h1
    rw [hfst, hsnd]
    exact ih (applyTx u pr tx).1 (applyTx u pr tx).2

theorem applyBlockWithUndo_fst_eq_applyBlock (s : ChainState) (b : Block) :
    (applyBlockWithUndo s b).1 = applyBlock s b := by
  unfold applyBlockWithUndo applyBlock
  have h := applyTxsWithUndo_eq_applyTxs (createdEntries b.coinbase ++ s.utxos) s.poolRoots b.txs
  have h1 : (applyTxsWithUndo (createdEntries b.coinbase ++ s.utxos) s.poolRoots b.txs).1 =
      (applyTxs (createdEntries b.coinbase ++ s.utxos) s.poolRoots b.txs).1 := congrArg Prod.fst h
  have h2 : (applyTxsWithUndo (createdEntries b.coinbase ++ s.utxos) s.poolRoots b.txs).2.1 =
      (applyTxs (createdEntries b.coinbase ++ s.utxos) s.poolRoots b.txs).2 := congrArg Prod.snd h
  simp only [h1, h2]

theorem state_equiv_preserves_clean_supply {s₁ s₂ : ChainState}
    (hnd₁ : NoDupKeys s₁.utxos) (hnd₂ : NoDupKeys s₂.utxos)
    (heq : StateEquiv s₁ s₂) :
    cleanEligibleSupply s₁.utxos = cleanEligibleSupply s₂.utxos :=
  cleanEligibleSupply_eq_of_lookup_equiv hnd₁ hnd₂ heq.2.2.2.2

-- ============================================================================
-- 4. ROUND-2 END-TO-END ENROLLMENT -> WINNING SLOT -> LATER-SPEND BRIDGE
--    (Closing R2-H8 and R2-M11!)
-- ============================================================================

/-- Strengthened STARK Verifier Soundness predicate capturing the full Quantum Portal circuit statement:
    every `(op, epochIndex)` entry certified by `oracle.starkValid` in a pool anchor `rpool` MUST
    have been genuinely authorized by `op`'s owner with a verified 28-level SMT proof at exact
    slot `epochIndex` under `rpool`! -/
def StrongStarkSound (oracle : CryptoOracle)
    (ownerEnrollment : OutPoint → Nat → Hash32 → Hash32 → Prop) : Prop :=
  ∀ eroot rpool entries hcut proof,
    oracle.starkValid eroot rpool entries hcut proof →
    ∀ p ∈ entries, ∃ wotsPkHash sibs,
      ownerEnrollment p.1 p.2 rpool wotsPkHash ∧
      smtVerify oracle.nodeHash oracle.smtLeafHash p.2 p.1 wotsPkHash sibs rpool

private theorem findCommittedEpochIndex_mem {entries : List (OutPoint × Nat)} {op : OutPoint} {idx : Nat}
    (h : findCommittedEpochIndex entries op = some idx) :
    (op, idx) ∈ entries := by
  induction entries with
  | nil => simp [findCommittedEpochIndex] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, i⟩
    simp only [findCommittedEpochIndex] at h
    by_cases hko : (k == op) = true
    · simp only [hko, ↓reduceIte, Option.some.injEq] at h
      have heq : k = op := eq_of_beq hko
      subst heq; subst h
      exact List.mem_cons_self ..
    · simp only [hko, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem (k, i) (ih h)

/-- State invariant: whenever `op` is bound to `some bound` in `(u, poolRoots)`, `poolRoots[bound.poolId]`
    exists and admits an owner-enrolled 28-level SMT proof for `op` at exact slot `bound.epochIndex`! -/
def BindingSoundInv (oracle : CryptoOracle)
    (ownerEnrollment : OutPoint → Nat → Hash32 → Hash32 → Prop)
    (op : OutPoint) (u : UtxoSet) (poolRoots : List Hash32) : Prop :=
  ∀ e bound,
    lookupUtxo u op = some e →
    e.firstPool = some bound →
    ∃ root wots sibs,
      poolRoots[bound.poolId]? = some root ∧
      ownerEnrollment op bound.epochIndex root wots ∧
      smtVerify oracle.nodeHash oracle.smtLeafHash bound.epochIndex op wots sibs root

private theorem bindingSoundInv_step_tx
    {oracle : CryptoOracle} {params : ChainParams} {h : BlockHeight}
    {er pr : List Hash32} {pp : List PortalProofEntry}
    {u : UtxoSet} {tx : Transaction} {lf pf : Nat}
    {ownerEnrollment : OutPoint → Nat → Hash32 → Hash32 → Prop} {op : OutPoint}
    (hsound : StrongStarkSound oracle ownerEnrollment)
    (hinv : BindingSoundInv oracle ownerEnrollment op u pr)
    (hvalid : SoftForkValidTx oracle params h er pr pp u tx lf pf) :
    BindingSoundInv oracle ownerEnrollment op (applyTx u pr tx).1 (applyTx u pr tx).2 := by
  intro e' bound' hlu' hbound'
  have hcrNoneOrNew :
      (lookupUtxo (createdEntries tx) op = some e' ∧ e'.firstPool = none) ∨
      lookupUtxo (createdEntries tx) op = none := by
    cases hcr : lookupUtxo (createdEntries tx) op with
    | none => exact Or.inr rfl
    | some ec =>
      left
      -- Every newly created entry in `createdEntries tx` has `firstPool = none`.
      have hfpNone : ec.firstPool = none := by
        unfold createdEntries at hcr
        generalize tx.createdUtxoPairs = pairs at hcr
        induction pairs with
        | nil => simp [lookupUtxo] at hcr
        | cons p ps ihp =>
          rcases p with ⟨k, out⟩
          simp only [List.map_cons, lookupUtxo] at hcr
          by_cases hk : (k == op) = true
          · simp only [hk, ↓reduceIte, Option.some.injEq] at hcr
            subst hcr; rfl
          · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hcr
            exact ihp hcr
      have heq : ec = e' := by
        have hprefix : ∃ tail, (applyTx u pr tx).1 = createdEntries tx ++ tail := by
          unfold applyTx
          cases tx.inputs with
          | nil => exact ⟨_, rfl⟩
          | cons inp0 r =>
            simp only
            cases lookupUtxo u inp0.prevout with
            | none => exact ⟨_, rfl⟩
            | some e0 =>
              cases inp0.poolAnchor with
              | none => exact ⟨_, rfl⟩
              | some p =>
                by_cases hm : e0.output.scriptPubKey.isPoolAnchorMarker = true
                · simp only [hm, ↓reduceIte]
                  by_cases hne : (newlyBoundOutpoints (removeUtxos u ((inp0 :: r).map (·.prevout))) p.committedEntries).isEmpty = true
                  · simp only [hne, ↓reduceIte]; exact ⟨_, rfl⟩
                  · simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
                · simp only [hm, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
        rcases hprefix with ⟨tail, htail⟩
        rw [htail, lookupUtxo_append, hcr] at hlu'
        exact Option.some.inj hlu'
      subst heq
      exact ⟨rfl, hfpNone⟩
  rcases hcrNoneOrNew with ⟨_, hnone⟩ | hcrNone
  · rw [hbound'] at hnone; cases hnone
  · -- `op` was not created by `tx`; inspect `applyTx` branches!
    have hremLookup : ∀ x, lookupUtxo (removeUtxos u (tx.inputs.map (·.prevout))) op = some x →
        lookupUtxo u op = some x := by
      intro x hrx
      by_cases hm : op ∈ tx.inputs.map (·.prevout)
      · rw [lookupUtxo_removeUtxos_mem u _ hm] at hrx; cases hrx
      · rwa [lookupUtxo_removeUtxos_not_mem u _ hm] at hrx
    unfold applyTx at hlu' ⊢
    cases hin : tx.inputs with
    | nil =>
      rw [hin] at hlu'
      simp only at hlu' ⊢
      rw [lookupUtxo_append, hcrNone] at hlu'
      exact hinv e' bound' (hremLookup e' (by simpa [hin] using hlu')) hbound'
    | cons inp0 rest =>
      rw [hin] at hlu'
      simp only at hlu' ⊢
      cases hlu0 : lookupUtxo u inp0.prevout with
      | none =>
        rw [hlu0] at hlu'
        simp only at hlu' ⊢
        rw [lookupUtxo_append, hcrNone] at hlu'
        exact hinv e' bound' (hremLookup e' (by simpa [hin] using hlu')) hbound'
      | some e0 =>
        rw [hlu0] at hlu'
        cases hpa0 : inp0.poolAnchor with
        | none =>
          rw [hpa0] at hlu'
          simp only at hlu' ⊢
          rw [lookupUtxo_append, hcrNone] at hlu'
          exact hinv e' bound' (hremLookup e' (by simpa [hin] using hlu')) hbound'
        | some payload =>
          rw [hpa0] at hlu'
          simp only at hlu' ⊢
          by_cases hm0 : e0.output.scriptPubKey.isPoolAnchorMarker = true
          · simp only [hm0, ↓reduceIte] at hlu' ⊢
            by_cases hne : (newlyBoundOutpoints (removeUtxos u ((inp0 :: rest).map (·.prevout))) payload.committedEntries).isEmpty = true
            · simp only [hne, ↓reduceIte] at hlu' ⊢
              rw [lookupUtxo_append, hcrNone] at hlu'
              exact hinv e' bound' (hremLookup e' (by simpa [hin] using hlu')) hbound'
            · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hlu' ⊢
              rw [lookupUtxo_append, hcrNone, lookupUtxo_bindFirstPool] at hlu'
              cases hrem : lookupUtxo (removeUtxos u ((inp0 :: rest).map (·.prevout))) op with
              | none => rw [hrem] at hlu'; cases hlu'
              | some eOld =>
                rw [hrem] at hlu'
                simp only [Option.map_some, Option.some.injEq] at hlu'
                have hluU : lookupUtxo u op = some eOld := hremLookup eOld (by simpa [hin] using hrem)
                cases hfpOld : eOld.firstPool with
                | some bOld =>
                  -- Already bound before this anchor (First-Pool-Wins preserves `bOld` and `pr` prefix!).
                  simp only [hfpOld] at hlu'
                  have heqOld : eOld = e' := by
                    cases hfind : findCommittedEpochIndex payload.committedEntries op <;>
                      simpa [hfind] using hlu'
                  subst heqOld
                  have hbeq : bOld = bound' := Option.some.inj (hfpOld.symm.trans hbound')
                  subst hbeq
                  have ⟨root, wots, sibs, hprOld, henroll, hsmt⟩ := hinv eOld bOld hluU hfpOld
                  have hltLen : bOld.poolId < pr.length := by
                    by_cases hlt : bOld.poolId < pr.length
                    · exact hlt
                    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hprOld; cases hprOld
                  refine ⟨root, wots, sibs, ?_, henroll, hsmt⟩
                  rw [List.getElem?_append_left hltLen, hprOld]
                | none =>
                  -- Newly bound by THIS pool anchor! Derive SMT verification from `StrongStarkSound`!
                  cases hfind : findCommittedEpochIndex payload.committedEntries op with
                  | none =>
                    simp only [hfind, hfpOld] at hlu'
                    subst hlu'
                    rw [hbound'] at hfpOld; cases hfpOld
                  | some idx =>
                    simp only [hfind, hfpOld] at hlu'
                    subst hlu'
                    simp only [Option.some.injEq] at hbound'
                    subst hbound'
                    have hisPa : isPoolAnchorTx u tx = true := by
                      unfold isPoolAnchorTx; rw [hin]; simp [hpa0]
                    have hsf := hvalid.2
                    by_cases hle : h ≤ params.hCut
                    · simp only [hle, ↓reduceIte] at hsf
                      by_cases hltStart : h < params.hStart
                      · simp only [hltStart, ↓reduceIte] at hsf
                        have hnone := hsf.1 inp0 (by rw [hin]; exact List.mem_cons_self ..)
                        rw [hpa0] at hnone; cases hnone
                      · simp only [hltStart, ↓reduceIte, hisPa] at hsf
                        rcases hsf.1 with ⟨_, _, inp0', rest', payload', eroot, hin', _, hpa0', _, _, _, hstark, _⟩
                        rw [hin] at hin'
                        simp only [List.cons.injEq] at hin'
                        rcases hin' with ⟨rfl, _⟩
                        rw [hpa0] at hpa0'
                        simp only [Option.some.injEq] at hpa0'
                        subst hpa0'
                        have hmem := findCommittedEpochIndex_mem hfind
                        have ⟨wots, sibs, henroll, hsmt⟩ :=
                          hsound eroot payload.poolRoot payload.committedEntries params.hCut payload.starkProof
                            hstark (op, idx) hmem
                        refine ⟨payload.poolRoot, wots, sibs, ?_, henroll, hsmt⟩
                        simp
                    · simp only [hle, ↓reduceIte] at hsf
                      rw [hisPa] at hsf; cases hsf.1
          · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at hlu' ⊢
            rw [lookupUtxo_append, hcrNone] at hlu'
            exact hinv e' bound' (hremLookup e' (by simpa [hin] using hlu')) hbound'

private theorem bindingSoundInv_step_txs
    {oracle : CryptoOracle} {params : ChainParams} {h : BlockHeight}
    {er pr : List Hash32} {pp : List PortalProofEntry}
    {u : UtxoSet} {txs : List Transaction} {lf pf : Nat}
    {ownerEnrollment : OutPoint → Nat → Hash32 → Hash32 → Prop} {op : OutPoint}
    (hsound : StrongStarkSound oracle ownerEnrollment)
    (hinv : BindingSoundInv oracle ownerEnrollment op u pr)
    (hvalid : SoftForkValidTxs oracle params h er pp u pr txs lf pf) :
    BindingSoundInv oracle ownerEnrollment op (applyTxs u pr txs).1 (applyTxs u pr txs).2 := by
  induction hvalid with
  | nil => exact hinv
  | @cons u pr tx rest _ _ _ _ htx _ ih =>
    simp only [applyTxs]
    exact ih (bindingSoundInv_step_tx hsound hinv htx)

/-- **THEOREM 3f (End-to-End Enrollment-to-Winning-Slot Derivation Over Valid Blockchains — Closing R2-H8!):**
    Starting from ANY chain state `s₀` where `op` is initially unbound (`e₀.firstPool = none`),
    across ANY valid block chain `bs` under `StrongStarkSound oracle ownerEnrollment`:
    if `op` is bound to `some bound` in `s₁ = applyBlocks s₀ bs`, then we **DERIVE** (do NOT
    assume!) that `s₁.poolRoots[bound.poolId]? = some winningRoot` admits an owner-enrolled
    28-level SMT proof `(ownerEnrollment op bound.epochIndex winningRoot aliceWots ∧ smtVerify ...)`! -/
theorem enrolled_winning_binding_derives_smt_over_chain
    {oracle : CryptoOracle} {s₀ : ChainState} {bs : List Block}
    {ownerEnrollment : OutPoint → Nat → Hash32 → Hash32 → Prop}
    {op : OutPoint} {e₀ : UtxoEntry}
    (hsound : StrongStarkSound oracle ownerEnrollment)
    (hlu₀ : lookupUtxo s₀.utxos op = some e₀)
    (hunbound₀ : e₀.firstPool = none)
    (hchain : ValidBlockChain oracle s₀ bs) :
    BindingSoundInv oracle ownerEnrollment op (applyBlocks s₀ bs).utxos (applyBlocks s₀ bs).poolRoots := by
  have hinv0 : BindingSoundInv oracle ownerEnrollment op s₀.utxos s₀.poolRoots := by
    intro e b hlu hb
    rw [hlu₀] at hlu
    simp only [Option.some.injEq] at hlu
    subst hlu
    rw [hunbound₀] at hb; cases hb
  clear hlu₀ hunbound₀ e₀
  induction hchain with
  | nil => exact hinv0
  | @cons s b rest hb _ ih =>
    simp only [applyBlocks]
    apply ih
    rcases hb with ⟨_, _, _, _, _, lf, pf, htxs, _, _, _⟩
    have hinvCb : BindingSoundInv oracle ownerEnrollment op (createdEntries b.coinbase ++ s.utxos) s.poolRoots := by
      intro e bound hlu hbound
      rw [lookupUtxo_append] at hlu
      cases hcb : lookupUtxo (createdEntries b.coinbase) op with
      | none =>
        rw [hcb] at hlu
        exact hinv0 e bound hlu hbound
      | some ec =>
        rw [hcb] at hlu
        simp only [Option.some.injEq] at hlu
        subst hlu
        have hfpNone : ec.firstPool = none := by
          unfold createdEntries at hcb
          generalize b.coinbase.createdUtxoPairs = pairs at hcb
          induction pairs with
          | nil => simp [lookupUtxo] at hcb
          | cons p ps ihp =>
            rcases p with ⟨k, out⟩
            simp only [List.map_cons, lookupUtxo] at hcb
            by_cases hk : (k == op) = true
            · simp only [hk, ↓reduceIte, Option.some.injEq] at hcb
              subst hcb; rfl
            · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hcb
              exact ihp hcb
        rw [hfpNone] at hbound; cases hbound
    exact bindingSoundInv_step_txs hsound hinvCb htxs

/-- **Chain-Level OP_2 Output Preservation Lemma (Closing R2-M11 Chain-History Gap!):**
    Once `op₂` holds a valid `OP_2 <aliceWots>` entry (with `firstPool = none` or any `fp`),
    across ANY subsequent valid block chain `bs` in which `op₂` is not spent, `lookupUtxo` at `op₂`
    preserves `{ value := val, scriptPubKey := .op2WotsPortal aliceWots }`! -/
theorem op2_output_preserved_over_unspent_chain
    {oracle : CryptoOracle} {s : ChainState} {bs : List Block}
    {op₂ : OutPoint} {val : Satoshis} {aliceWots : Hash32} {fp : Option PoolBinding}
    (hlu : lookupUtxo s.utxos op₂ =
      some { output := { value := val, scriptPubKey := .op2WotsPortal aliceWots }, firstPool := fp })
    (hnotSpent : ∀ b ∈ bs, ∀ tx ∈ b.txs, ∀ inp ∈ tx.inputs, inp.prevout ≠ op₂)
    (hchain : ValidBlockChain oracle s bs) :
    ∃ fp', lookupUtxo (applyBlocks s bs).utxos op₂ =
      some { output := { value := val, scriptPubKey := .op2WotsPortal aliceWots }, firstPool := fp' } := by
  induction hchain generalizing fp with
  | nil => exact ⟨fp, hlu⟩
  | @cons s b rest hb _ ih =>
    simp only [applyBlocks]
    rcases hb with ⟨_, _, hcbFresh, _, _, lf, pf, htxs, _, _, _⟩
    have hcbNone : lookupUtxo (createdEntries b.coinbase) op₂ = none := by
      apply lookupUtxo_none_of_not_mem
      intro hm
      have hn := hcbFresh.2 op₂ hm
      rw [hlu] at hn; cases hn
    have hluCb : lookupUtxo (createdEntries b.coinbase ++ s.utxos) op₂ =
        some { output := { value := val, scriptPubKey := .op2WotsPortal aliceWots }, firstPool := fp } := by
      rw [lookupUtxo_append, hcbNone, hlu]
    have hstepTxs : ∀ {u : UtxoSet} {pr : List Hash32} {txs : List Transaction} {lf' pf' : Nat} {fp0 : Option PoolBinding},
        lookupUtxo u op₂ = some { output := { value := val, scriptPubKey := .op2WotsPortal aliceWots }, firstPool := fp0 } →
        (∀ tx ∈ txs, ∀ inp ∈ tx.inputs, inp.prevout ≠ op₂) →
        SoftForkValidTxs oracle s.params b.height s.epochRoots b.portalProofs u pr txs lf' pf' →
        ∃ fp1, lookupUtxo (applyTxs u pr txs).1 op₂ =
          some { output := { value := val, scriptPubKey := .op2WotsPortal aliceWots }, firstPool := fp1 } := by
      intro u pr txs lf' pf' fp0 hlu0 hns hvt
      induction hvt generalizing fp0 with
      | nil => exact ⟨fp0, hlu0⟩
      | @cons u pr tx rest _ _ _ _ htx _ ihtx =>
        simp only [applyTxs]
        have hnsTx := hns tx (List.mem_cons_self ..)
        have hnotIn : op₂ ∉ tx.inputs.map (·.prevout) := by
          intro hm; rcases List.mem_map.mp hm with ⟨inp, hinp, heq⟩; exact hnsTx inp hinp heq
        have hcrNone : lookupUtxo (createdEntries tx) op₂ = none := by
          apply lookupUtxo_none_of_not_mem
          intro hm; have hn := htx.1.2.2.2.1.2 op₂ hm; rw [hlu0] at hn; cases hn
        have hremEq : lookupUtxo (removeUtxos u (tx.inputs.map (·.prevout))) op₂ =
            some { output := { value := val, scriptPubKey := .op2WotsPortal aliceWots }, firstPool := fp0 } := by
          rw [lookupUtxo_removeUtxos_not_mem u _ hnotIn, hlu0]
        have ⟨fpNext, hluNext⟩ : ∃ fpNext, lookupUtxo (applyTx u pr tx).1 op₂ =
            some { output := { value := val, scriptPubKey := .op2WotsPortal aliceWots }, firstPool := fpNext } := by
          unfold applyTx
          cases hin : tx.inputs with
          | nil => exact ⟨fp0, by rw [lookupUtxo_append, hcrNone]; simpa [hin] using hremEq⟩
          | cons inp0 r =>
            simp only
            cases lookupUtxo u inp0.prevout with
            | none => exact ⟨fp0, by rw [lookupUtxo_append, hcrNone]; simpa [hin] using hremEq⟩
            | some e0 =>
              cases inp0.poolAnchor with
              | none => exact ⟨fp0, by rw [lookupUtxo_append, hcrNone]; simpa [hin] using hremEq⟩
              | some payload =>
                by_cases hm : e0.output.scriptPubKey.isPoolAnchorMarker = true
                · simp only [hm, ↓reduceIte]
                  by_cases hne : (newlyBoundOutpoints (removeUtxos u ((inp0 :: r).map (·.prevout))) payload.committedEntries).isEmpty = true
                  · simp only [hne, ↓reduceIte]
                    exact ⟨fp0, by rw [lookupUtxo_append, hcrNone]; simpa [hin] using hremEq⟩
                  · simp only [hne, Bool.false_eq_true, ↓reduceIte]
                    rw [lookupUtxo_append, hcrNone, lookupUtxo_bindFirstPool]
                    have hre : lookupUtxo (removeUtxos u ((inp0 :: r).map (·.prevout))) op₂ =
                        some { output := { value := val, scriptPubKey := .op2WotsPortal aliceWots }, firstPool := fp0 } := by
                      simpa [hin] using hremEq
                    rw [hre]
                    simp only [Option.map_some]
                    cases hfind : findCommittedEpochIndex payload.committedEntries op₂ with
                    | none => exact ⟨fp0, rfl⟩
                    | some idx =>
                      cases fp0 with
                      | none => exact ⟨some { poolId := pr.length, epochIndex := idx }, rfl⟩
                      | some b0 => exact ⟨some b0, rfl⟩
                · simp only [hm, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨fp0, by rw [lookupUtxo_append, hcrNone]; simpa [hin] using hremEq⟩
        exact ihtx hluNext (fun t ht => hns t (List.mem_cons_of_mem tx ht))
    have ⟨fpAfter, hluAfter⟩ := hstepTxs hluCb (hnotSpent b (List.mem_cons_self ..)) htxs
    exact ih hluAfter (fun blk hblk => hnotSpent blk (List.mem_cons_of_mem b hblk))

/-- **THEOREM 3g (END-TO-END ENROLLED-CHAIN SECURITY — Closing R2-H8 + R2-M11 Together!):**
    Full end-to-end chain theorem requiring ZERO winning-slot hypothesis, ZERO `u₂`-preservation
    hypothesis, and NO blanket ban on honest owner spends:
    1. Start from ANY state `s₀` where Alice's legacy UTXO `op` is initially unbound.
    2. Across ANY enrollment blockchain `bs_enroll` (with `StrongStarkSound`), `op` becomes bound
       to `some bound` in `s₁ = applyBlocks s₀ bs_enroll`.
    3. Post-cutoff (`h₁ > hCut`), ANY valid transaction `tx₁` spends `op` (even under a CRQC
       forging all legacy ECDSA/Schnorr signatures!).
    4. Across ANY subsequent waiting blockchain `bs_wait` starting from the post-`tx₁` state in
       which `(tx₁.txid, 0)` is unspent, let `s₂` be the resulting state.
    5. Then ANY valid transaction `tx₂` spending `(tx₁.txid, 0)` at ANY height `h₂ ≥ hStart`
       **MUST carry a valid WOTS+ signature under Alice's owner-enrolled key `aliceWots`**!
       (Thus honest Alice can spend normally, while ANY adversary lacking WOTS+ forgery is blocked!) -/
theorem end_to_end_enrolled_chain_requires_owner_wots_for_later_spend
    {oracle : CryptoOracle} {s₀ : ChainState} {bs_enroll bs_wait : List Block}
    {ownerEnrollment : OutPoint → Nat → Hash32 → Hash32 → Prop}
    {op : OutPoint} {e₀ e₁ : UtxoEntry} {bound : PoolBinding}
    {h₁ h₂ : BlockHeight} {pp₁ pp₂ : List PortalProofEntry}
    {tx₁ tx₂ : Transaction} {lf₁ pf₁ lf₂ pf₂ : Nat}
    (hnodeInj : NodeHashInjective oracle.nodeHash)
    (hleafInj : SmtLeafHashInjective oracle.smtLeafHash)
    (hsound : StrongStarkSound oracle ownerEnrollment)
    (hlu₀ : lookupUtxo s₀.utxos op = some e₀)
    (hunbound₀ : e₀.firstPool = none)
    (henrollChain : ValidBlockChain oracle s₀ bs_enroll)
    (hlu₁ : lookupUtxo (applyBlocks s₀ bs_enroll).utxos op = some e₁)
    (hleg₁ : e₁.output.scriptPubKey.isLegacySpendable = true)
    (hbound₁ : e₁.firstPool = some bound)
    (hgt₁ : h₁ > (applyBlocks s₀ bs_enroll).params.hCut)
    (hspends₁ : ∃ inp ∈ tx₁.inputs, inp.prevout = op)
    (hvalid₁ : SoftForkValidTx oracle (applyBlocks s₀ bs_enroll).params h₁
      (applyBlocks s₀ bs_enroll).epochRoots (applyBlocks s₀ bs_enroll).poolRoots pp₁
      (applyBlocks s₀ bs_enroll).utxos tx₁ lf₁ pf₁)
    (hwaitChain : ValidBlockChain oracle
      { applyBlocks s₀ bs_enroll with utxos := (applyTx (applyBlocks s₀ bs_enroll).utxos (applyBlocks s₀ bs_enroll).poolRoots tx₁).1 }
      bs_wait)
    (hnotSpentWait : ∀ b ∈ bs_wait, ∀ tx ∈ b.txs, ∀ inp ∈ tx.inputs,
      inp.prevout ≠ { txid := tx₁.txid, vout := 0 })
    (hge₂ : h₂ ≥ (applyBlocks s₀ bs_enroll).params.hStart)
    (hspends₂ : ∃ inp ∈ tx₂.inputs, inp.prevout = { txid := tx₁.txid, vout := 0 })
    (hvalid₂ : SoftForkValidTx oracle (applyBlocks s₀ bs_enroll).params h₂
      (applyBlocks
        { applyBlocks s₀ bs_enroll with utxos := (applyTx (applyBlocks s₀ bs_enroll).utxos (applyBlocks s₀ bs_enroll).poolRoots tx₁).1 }
        bs_wait).epochRoots
      (applyBlocks
        { applyBlocks s₀ bs_enroll with utxos := (applyTx (applyBlocks s₀ bs_enroll).utxos (applyBlocks s₀ bs_enroll).poolRoots tx₁).1 }
        bs_wait).poolRoots
      pp₂
      (applyBlocks
        { applyBlocks s₀ bs_enroll with utxos := (applyTx (applyBlocks s₀ bs_enroll).utxos (applyBlocks s₀ bs_enroll).poolRoots tx₁).1 }
        bs_wait).utxos
      tx₂ lf₂ pf₂) :
    ∃ winningRoot aliceWots idx outs,
      (applyBlocks s₀ bs_enroll).poolRoots[bound.poolId]? = some winningRoot ∧
      ownerEnrollment op bound.epochIndex winningRoot aliceWots ∧
      oracle.wotsSigValid tx₂ idx outs aliceWots := by
  -- Step 1: Derive winning root, owner enrollment, AND 28-level SMT proof from `StrongStarkSound`!
  have hinv₁ := enrolled_winning_binding_derives_smt_over_chain hsound hlu₀ hunbound₀ henrollChain
  have ⟨winningRoot, aliceWots, aliceSibs, hroot, henroll, haliceSmt⟩ := hinv₁ e₁ bound hlu₁ hbound₁
  -- Step 2: Portal parent `tx₁` creates `(tx₁.txid, 0)` strictly locked to `OP_2 <aliceWots>`!
  have hluOp2_mid :=
    applyTx_portal_creates_alice_op2
      hnodeInj hleafInj hgt₁ hlu₁ hleg₁ hbound₁ hroot haliceSmt hspends₁ hvalid₁
  -- Step 3: Waiting blockchain `bs_wait` preserves `OP_2 <aliceWots>` up to first spend `tx₂`!
  have ⟨fp', hluOp2_end⟩ :=
    op2_output_preserved_over_unspent_chain hluOp2_mid hnotSpentWait hwaitChain
  -- Step 4: Any valid spend `tx₂` at `h₂ ≥ hStart` MUST present a valid WOTS+ sig for `aliceWots`!
  have ⟨idx, outs, hwots⟩ := op2_spend_requires_wots_signature hge₂ hluOp2_end hspends₂ hvalid₂
  exact ⟨winningRoot, aliceWots, idx, outs, hroot, henroll, hwots⟩

end QuantumPortal

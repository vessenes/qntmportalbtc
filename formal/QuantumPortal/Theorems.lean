import QuantumPortal.Types
import QuantumPortal.Merkle
import QuantumPortal.Semantics
import QuantumPortal.Lemmas

/-!
# Quantum Portal Formal Verification — Main Consensus Security Theorems

Machine-checked Lean 4 proofs (ZERO `sorry`s, ZERO custom axioms) of the five core
protocol theorem families specified in `spec/bip-quantum-portal.md`:

1. **Theorem 1 (`zero_quantum_dilution_block`, `zero_quantum_dilution_chain`, `no_legacy_fee_laundering`):**
   Strict Partition Conservation & Zero Quantum Dilution across arbitrary post-cutoff blockchains.
2. **Theorem 2 (`zero_confiscation_pool_sequence`, `uncommitted_legacy_liveness_post_cutoff`):**
   Zero Confiscation & Uncommitted Uncommitted Legacy Liveness under STARK soundness.
3. **Theorem 3 (`first_pool_wins_immutability`, `offline_quantum_legacy_theft_impossible`,
   `portal_destination_unique_under_merkle_binding`):**
   First-Pool-Wins immutability against late-2027 stealth CRQCs, and impossibility of offline
   quantum theft even against an oracle where ECDSA/Schnorr is completely broken.
4. **Theorem 4 (`softfork_implies_legacy`, `traditional_miner_conditional_validity`):**
   Strict Soft-Fork Inclusion (`SoftForkValid → LegacyValid`) AND exact iff characterization of
   when an un-upgraded traditional miner's block is valid (and when poisoning orphans it).
5. **Theorem 5 (`multi_pool_non_interference`, `reorg_undo_exact_inversion`):**
   Zero Pool-DoS across overlapping/stale multi-pool sequences, and exact reorg rollback
   inversion (`StateEquiv (revertBlock s' undo) s`), including same-block CPFP chains.
-/

namespace QuantumPortal

-- ============================================================================
-- THEOREM 1: Zero Quantum Dilution / Strict Partition Conservation
-- ============================================================================

private theorem sumEntryCleanValues_eq_zero_of_legacy_partition {u : UtxoSet} {ins : List TxInput}
    {entries : List UtxoEntry}
    (hres : resolveInputs u ins = some entries)
    (hcol : ∀ inp ∈ ins, ∃ e,
      lookupUtxo u inp.prevout = some e ∧
      e.output.scriptPubKey.isLegacySpendable = true ∧
      e.firstPool = none) :
    sumEntryCleanValues entries = 0 := by
  unfold sumEntryCleanValues
  suffices ∀ e ∈ entries, e.cleanEligibleValue = 0 by
    clear hres hcol
    induction entries with
    | nil => rfl
    | cons hd tl ih =>
      simp [this hd (List.mem_cons_self ..), ih (fun x hx => this x (List.mem_cons_of_mem hd hx))]
  intro e he
  rcases resolveInputs_mem hres he with ⟨inp, hinp, hlu⟩
  rcases hcol inp hinp with ⟨e', hlu', hleg, hnone⟩
  rw [hlu] at hlu'
  simp only [Option.some.injEq] at hlu'
  subst hlu'
  rcases e with ⟨⟨val, spk⟩, pid⟩
  simp only at hleg hnone ⊢
  subst hnone
  cases spk <;> simp [ScriptPubKey.isLegacySpendable, ScriptPubKey.isCleanPq,
                      UtxoEntry.cleanEligibleValue] at hleg ⊢

private theorem sumCleanOutputs_eq_zero_of_no_clean {tx : Transaction}
    (hno : ∀ o ∈ tx.outputs, o.scriptPubKey.isCleanPq = false ∧ o.scriptPubKey.isPoolAnchorMarker = false) :
    tx.sumCleanOutputs = 0 := by
  unfold Transaction.sumCleanOutputs
  generalize tx.outputs = outs at hno ⊢
  induction outs with
  | nil => rfl
  | cons o os ih =>
    simp only [List.map_cons, List.sum_cons]
    have ho := (hno o (List.mem_cons_self ..)).1
    have hos := ih (fun x hx => hno x (List.mem_cons_of_mem o hx))
    simp [ho, hos]

private theorem sumEntryCleanValues_eq_sumEntryValues_of_clean {entries : List UtxoEntry}
    (hclean : ∀ (idx : Nat) (e : UtxoEntry), entries[idx]? = some e → e.output.scriptPubKey.isCleanPq = true) :
    sumEntryCleanValues entries = sumEntryValues entries := by
  unfold sumEntryCleanValues sumEntryValues
  induction entries with
  | nil => rfl
  | cons e es ih =>
    have he : e.output.scriptPubKey.isCleanPq = true := hclean 0 e rfl
    have hes : ∀ (idx : Nat) (x : UtxoEntry), es[idx]? = some x → x.output.scriptPubKey.isCleanPq = true :=
      fun idx x hx => hclean (idx + 1) x hx
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih hes]
    simp only [UtxoEntry.cleanEligibleValue, he, ↓reduceIte]

/-- Per-transaction post-cutoff clean-supply invariant:
    no post-cutoff transaction can EVER increase `cleanEligibleSupply`, and any `pqFee` paid
    strictly reduces UTXO clean supply by at least `pqFee`. -/
theorem cleanEligibleSupply_applyTx_post_cutoff
    {oracle : CryptoOracle} {params : ChainParams} {h : BlockHeight}
    {epochRoots poolRoots : List Hash32} {portalProofs : List PortalProofEntry}
    {u : UtxoSet} {tx : Transaction} {lf pf : Nat}
    (hnd : NoDupKeys u)
    (hgt : h > params.hCut)
    (hvalid : SoftForkValidTx oracle params h epochRoots poolRoots portalProofs u tx lf pf) :
    NoDupKeys (applyTx u poolRoots tx).1 ∧
    (applyTx u poolRoots tx).2 = poolRoots ∧
    cleanEligibleSupply (applyTx u poolRoots tx).1 + pf ≤ cleanEligibleSupply u := by
  have ⟨hnotpool, happly⟩ := applyTx_post_cutoff_no_pool hgt hvalid
  have hleg := hvalid.1
  have hnd' := applyTx_preserves_noDupKeys (pr := poolRoots) hnd hleg.2.2.2.1
  refine ⟨hnd', by rw [happly], ?_⟩
  rw [happly]
  simp only [cleanEligibleSupply_append, cleanEligibleSupply_createdEntries]
  have hsf := hvalid.2
  have hnotle : ¬ h ≤ params.hCut := Nat.not_le.mpr hgt
  simp only [hnotle, ↓reduceIte] at hsf
  rcases hleg with ⟨_, _, huniq, _, _, entries, hres, hvaleq, _⟩
  have hrem := cleanEligibleSupply_removeUtxos hnd huniq hres
  rcases hsf.2 with ⟨hportal, hlf0, hpf0⟩ | ⟨hcol, hpf0⟩ | ⟨hpq, hlf0⟩
  · -- Case 1: Portal Tx (1-in, 0-fee, 1:1 value conservation from committed legacy -> OP_2)
    rcases hportal with ⟨inp, e, bound, wpk, expRoot, _, hin, hlu, hlegSpk, hbound, _, _, _, _, _, hout, _⟩
    subst hlf0; subst hpf0
    rw [hin] at hres
    rcases resolveInputs_cons hres with ⟨e', restE, rfl, hlu', hrest⟩
    simp only [resolveInputs, Option.some.injEq] at hrest
    subst hrest
    rw [hlu] at hlu'
    simp only [Option.some.injEq] at hlu'
    subst hlu'
    have hcleanIn : sumEntryCleanValues [e] = e.output.value := by
      rcases e with ⟨⟨val, spk⟩, fp⟩
      simp only at hlegSpk hbound ⊢
      subst hbound
      cases spk <;> simp [sumEntryCleanValues, UtxoEntry.cleanEligibleValue,
                          ScriptPubKey.isCleanPq, ScriptPubKey.isLegacySpendable] at hlegSpk ⊢
    have hcleanOut : tx.sumCleanOutputs = e.output.value := by
      simp [Transaction.sumCleanOutputs, hout, ScriptPubKey.isCleanPq]
    rw [hcleanOut]
    rw [hcleanIn] at hrem
    change _ + 0 ≤ _
    rw [Nat.add_zero, hrem]
    exact Nat.le_refl _
  · -- Case 2: Uncommitted Legacy Tx (0 clean in, 0 clean out, 0 pqFee)
    subst hpf0
    have hcleanIn : sumEntryCleanValues entries = 0 :=
      sumEntryCleanValues_eq_zero_of_legacy_partition hres hcol.1
    have hcleanOut : tx.sumCleanOutputs = 0 :=
      sumCleanOutputs_eq_zero_of_no_clean hcol.2
    rw [hcleanOut]
    rw [hcleanIn] at hrem
    rw [hrem]
    exact Nat.le_of_eq (by simp)
  · -- Case 3: Pure Clean-PQ Tx (all inputs clean, clean outputs <= sumOutputs = sumIn - pf)
    subst hlf0
    rcases hpq with ⟨_, entries', hres', hchecks⟩
    rw [hres] at hres'
    simp only [Option.some.injEq] at hres'
    subst hres'
    have hcleanEq : sumEntryCleanValues entries = sumEntryValues entries :=
      sumEntryCleanValues_eq_sumEntryValues_of_clean (fun idx e he => (hchecks idx e he).1)
    have hle : tx.sumCleanOutputs ≤ tx.sumOutputs := sumCleanOutputs_le_sumOutputs tx
    rw [Nat.zero_add] at hvaleq
    rw [hrem, hcleanEq, ← hvaleq]
    have h1 : tx.sumCleanOutputs + cleanEligibleSupply (removeUtxos u (tx.inputs.map (·.prevout))) + pf =
        (tx.sumCleanOutputs + pf) + cleanEligibleSupply (removeUtxos u (tx.inputs.map (·.prevout))) := by
      rw [Nat.add_right_comm]
    rw [h1]
    exact Nat.add_le_add_right (Nat.add_le_add_right hle pf) _

/-- Inductive clean-supply conservation over an entire block's transaction list. -/
theorem cleanEligibleSupply_applyTxs_post_cutoff
    {oracle : CryptoOracle} {params : ChainParams} {h : BlockHeight}
    {epochRoots poolRoots : List Hash32} {portalProofs : List PortalProofEntry}
    {u : UtxoSet} {txs : List Transaction} {lf pf : Nat}
    (hnd : NoDupKeys u)
    (hgt : h > params.hCut)
    (hvalid : SoftForkValidTxs oracle params h epochRoots portalProofs u poolRoots txs lf pf) :
    NoDupKeys (applyTxs u poolRoots txs).1 ∧
    (applyTxs u poolRoots txs).2 = poolRoots ∧
    cleanEligibleSupply (applyTxs u poolRoots txs).1 + pf ≤ cleanEligibleSupply u := by
  induction hvalid with
  | nil =>
    exact ⟨hnd, rfl, by simp [applyTxs]⟩
  | @cons u pr tx rest txLf txPf restLf restPf htx _ ih =>
    have ⟨hnd1, hpr1, hsup1⟩ := cleanEligibleSupply_applyTx_post_cutoff hnd hgt htx
    simp only [applyTxs]
    have ⟨hnd2, hpr2, hsup2⟩ := ih hnd1
    refine ⟨hnd2, ?_, ?_⟩
    · rw [hpr2, hpr1]
    · calc
        cleanEligibleSupply (applyTxs (applyTx u pr tx).1 (applyTx u pr tx).2 rest).1 + (txPf + restPf)
          = (cleanEligibleSupply (applyTxs (applyTx u pr tx).1 (applyTx u pr tx).2 rest).1 + restPf) + txPf := by
              rw [Nat.add_comm txPf restPf, Nat.add_assoc]
        _ ≤ cleanEligibleSupply (applyTx u pr tx).1 + txPf := Nat.add_le_add_right hsup2 txPf
        _ ≤ cleanEligibleSupply u := hsup1

/-- **THEOREM 1a (Zero Quantum Dilution — Single Post-Cutoff Block):**
    Across ANY valid post-cutoff block `b`, `cleanEligibleSupply` can increase by AT MOST
    `blockSubsidy`. No Uncommitted Legacy UTXO value—neither directly nor via miner fees—can ever
    inflate Clean-PQ supply. -/
theorem zero_quantum_dilution_block
    {oracle : CryptoOracle} {s : ChainState} {b : Block}
    (hnd : NoDupKeys s.utxos)
    (hgt : b.height > s.params.hCut)
    (hvalid : SoftForkValidBlock oracle s b) :
    NoDupKeys (applyBlock s b).utxos ∧
    cleanEligibleSupply (applyBlock s b).utxos ≤ cleanEligibleSupply s.utxos + s.params.blockSubsidy := by
  rcases hvalid with ⟨_, _, hcbFresh, _, _, lf, pf, htxs, _, _, hpost⟩
  have hcbClean : b.coinbase.sumCleanOutputs ≤ s.params.blockSubsidy + pf := (hpost hgt).1
  have hndCb : NoDupKeys (createdEntries b.coinbase ++ s.utxos) :=
    noDupKeys_append hcbFresh.1 hnd hcbFresh.2
  have ⟨hndFinal, _, htxSup⟩ := cleanEligibleSupply_applyTxs_post_cutoff hndCb hgt htxs
  refine ⟨hndFinal, ?_⟩
  unfold applyBlock
  simp only
  rw [cleanEligibleSupply_append, cleanEligibleSupply_createdEntries] at htxSup
  have hcomb :
      cleanEligibleSupply (applyTxs (createdEntries b.coinbase ++ s.utxos) s.poolRoots b.txs).1 + pf ≤
      (cleanEligibleSupply s.utxos + s.params.blockSubsidy) + pf := by
    calc
      cleanEligibleSupply (applyTxs (createdEntries b.coinbase ++ s.utxos) s.poolRoots b.txs).1 + pf
        ≤ b.coinbase.sumCleanOutputs + cleanEligibleSupply s.utxos := htxSup
      _ ≤ (s.params.blockSubsidy + pf) + cleanEligibleSupply s.utxos := Nat.add_le_add_right hcbClean _
      _ = (cleanEligibleSupply s.utxos + s.params.blockSubsidy) + pf := by
            rw [Nat.add_comm (s.params.blockSubsidy + pf), Nat.add_assoc]
  exact Nat.le_of_add_le_add_right hcomb

/-- **THEOREM 1b (Zero Quantum Dilution — Arbitrary Multi-Block Post-Cutoff Chain):**
    By induction over ANY sequence of `k` valid post-cutoff blocks, Clean-PQ supply increases
    by at most `k * blockSubsidy`. -/
theorem zero_quantum_dilution_chain
    {oracle : CryptoOracle} {s : ChainState} {bs : List Block}
    (hnd : NoDupKeys s.utxos)
    (hchain : ValidPostCutoffChain oracle s bs) :
    cleanEligibleSupply (applyBlocks s bs).utxos ≤
      cleanEligibleSupply s.utxos + bs.length * s.params.blockSubsidy := by
  induction hchain with
  | nil => simp [applyBlocks]
  | @cons s b rest hgt hb _ ih =>
    have ⟨hnd', hstep⟩ := zero_quantum_dilution_block hnd hgt hb
    have ih' := ih hnd'
    change cleanEligibleSupply (applyBlocks (applyBlock s b) rest).utxos ≤
      cleanEligibleSupply (applyBlock s b).utxos + rest.length * s.params.blockSubsidy at ih'
    simp only [applyBlocks, List.length_cons]
    calc
      cleanEligibleSupply (applyBlocks (applyBlock s b) rest).utxos
        ≤ cleanEligibleSupply (applyBlock s b).utxos + rest.length * s.params.blockSubsidy := ih'
      _ ≤ (cleanEligibleSupply s.utxos + s.params.blockSubsidy) + rest.length * s.params.blockSubsidy :=
            Nat.add_le_add_right hstep _
      _ = cleanEligibleSupply s.utxos + (rest.length + 1) * s.params.blockSubsidy := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (rest.length * s.params.blockSubsidy), Nat.add_assoc]

/-- **THEOREM 1c (Anti-Fee-Laundering):**
    In any post-cutoff block, regardless of arbitrarily large `legacyFees` (e.g., stolen Satoshi
    coins paid 99.9% as miner fees), claiming `cleanCoinbase > blockSubsidy + pqFees` violates
    `SoftForkValidBlock`. -/
theorem no_legacy_fee_laundering
    {oracle : CryptoOracle} {s : ChainState} {b : Block}
    (hgt : b.height > s.params.hCut)
    (hvalid : SoftForkValidBlock oracle s b) :
    ∃ lf pf,
      SoftForkValidTxs oracle s.params b.height s.epochRoots b.portalProofs
        (createdEntries b.coinbase ++ s.utxos) s.poolRoots b.txs lf pf ∧
      b.coinbase.sumCleanOutputs ≤ s.params.blockSubsidy + pf := by
  rcases hvalid with ⟨_, _, _, _, _, lf, pf, htxs, _, _, hpost⟩
  exact ⟨lf, pf, htxs, (hpost hgt).1⟩

-- ============================================================================
-- THEOREM 2: Zero Confiscation / Uncommitted Legacy Liveness
-- ============================================================================

private theorem list_contains_eq_false_of_not_mem {ops : List OutPoint} {op : OutPoint}
    (hnot : op ∉ ops) : ops.contains op = false := by
  cases hc : ops.contains op with
  | false => rfl
  | true => exact absurd (List.contains_iff_mem.mp hc) hnot

private theorem list_contains_eq_true_of_mem {ops : List OutPoint} {op : OutPoint}
    (h : op ∈ ops) : ops.contains op = true :=
  List.contains_iff_mem.mpr h

/-- Applying a single Signing Pool batch leaves any UTXO NOT in `committedEntries`
    completely untouched. -/
theorem bindFirstPool_preserves_not_mem {u : UtxoSet} {entries : List (OutPoint × Nat)}
    {pid : PoolId} {op : OutPoint} (hnot : ∀ p ∈ entries, p.1 ≠ op) :
    lookupUtxo (bindFirstPool u entries pid) op = lookupUtxo u op := by
  rw [lookupUtxo_bindFirstPool]
  cases hlu : lookupUtxo u op with
  | none => rfl
  | some e =>
    have hnone : findCommittedEpochIndex entries op = none :=
      findCommittedEpochIndex_none_of_not_mem hnot
    simp only [Option.map_some, hnone]

/-- **THEOREM 2a (Zero Confiscation Across Arbitrary Multi-Pool Sequences):**
    If no valid pool includes `op` in `committedEntries`, then across ANY sequence of pre-cutoff
    Signing Pool anchors (none of which spends `op`), `op` remains unspent with `firstPool = none`.
    (See `AttackSeparation.lean::zero_confiscation_block_chain_from_stark_soundness` for the
    full block-chain derivation directly from STARK soundness + `OwnerAuthorized`!) -/
theorem zero_confiscation_pool_sequence
    {u : UtxoSet} {op : OutPoint} {e : UtxoEntry}
    (hlu : lookupUtxo u op = some e)
    (hunbound : e.firstPool = none)
    (pools : List (List (OutPoint × Nat) × PoolId))
    (hstarkSound : ∀ p ∈ pools, ∀ entry ∈ p.1, entry.1 ≠ op) :
    lookupUtxo (pools.foldl (fun acc p => bindFirstPool acc p.1 p.2) u) op = some e ∧
    e.firstPool = none := by
  refine ⟨?_, hunbound⟩
  induction pools generalizing u with
  | nil => exact hlu
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    have hnot : ∀ entry ∈ hd.1, entry.1 ≠ op := hstarkSound hd (List.mem_cons_self ..)
    apply ih
    · rw [bindFirstPool_preserves_not_mem hnot]; exact hlu
    · intro p hp; exact hstarkSound p (List.mem_cons_of_mem hd hp)

/-- **THEOREM 2b (Uncommitted Legacy Liveness After Cutoff — Zero Confiscation):**
    Any uncommitted legacy UTXO (`firstPool = none`, such as Satoshi's `P2PK` coins) remains
    validly spendable via a standard `Legacy Tx` at EVERY post-cutoff height `h > hCut`. -/
theorem uncommitted_legacy_liveness_post_cutoff
    {oracle : CryptoOracle} {params : ChainParams} {h : BlockHeight}
    {epochRoots poolRoots : List Hash32} {portalProofs : List PortalProofEntry}
    {u : UtxoSet} {op : OutPoint} {e : UtxoEntry} {destSpk : ScriptPubKey}
    {txid : Hash32} {fee : Nat}
    (hgt : h > params.hCut)
    (hlu : lookupUtxo u op = some e)
    (hleg : e.output.scriptPubKey.isLegacySpendable = true)
    (hunbound : e.firstPool = none)
    (hdestLeg : destSpk.isLegacySpendable = true)
    (hfee : fee ≤ e.output.value)
    (tx : Transaction)
    (htx : tx = {
      txid := txid
      inputs := [{ prevout := op, locktimeEnabled := false, witnessTag := 0, poolAnchor := none }]
      outputs := [{ value := e.output.value - fee, scriptPubKey := destSpk }]
      lockTime := 0
    })
    (hfresh : FreshOutputs u tx)
    (hsig : oracle.legacySigValid tx 0 e.output) :
    SoftForkValidTx oracle params h epochRoots poolRoots portalProofs u tx fee 0 := by
  have hnotUnsp : ¬ e.output.scriptPubKey.isUnspendable := by
    rcases e with ⟨⟨val, spk⟩, pid⟩
    simp only at hleg ⊢
    cases spk <;> simp [ScriptPubKey.isLegacySpendable, ScriptPubKey.isUnspendable] at hleg ⊢
  have hnotMarker : e.output.scriptPubKey.isPoolAnchorMarker = false := by
    rcases e with ⟨⟨val, spk⟩, pid⟩
    simp only at hleg ⊢
    cases spk <;> simp [ScriptPubKey.isLegacySpendable, ScriptPubKey.isPoolAnchorMarker] at hleg ⊢
  have hdestClean : destSpk.isCleanPq = false := by
    cases destSpk <;> simp [ScriptPubKey.isLegacySpendable, ScriptPubKey.isCleanPq] at hdestLeg ⊢
  have hdestMarker : destSpk.isPoolAnchorMarker = false := by
    cases destSpk <;> simp [ScriptPubKey.isLegacySpendable, ScriptPubKey.isPoolAnchorMarker] at hdestLeg ⊢
  have hnotPool : isPoolAnchorTx u tx = false := by
    subst htx
    simp [isPoolAnchorTx, hlu, hnotMarker]
  constructor
  · -- LegacyValidTx
    refine ⟨by rw [htx]; simp, by rw [htx]; simp, by rw [htx]; simp, hfresh, ?_, ?_⟩
    · intro _ hpos; rw [htx] at hpos; simp at hpos
    · refine ⟨[e], ?_, ?_, ?_⟩
      · rw [htx]; simp [resolveInputs, hlu]
      · rw [htx]; simp [Transaction.sumOutputs, sumEntryValues]
        exact Nat.sub_add_cancel hfee
      · intro idx inp e' hi he'
        rw [htx] at hi
        cases idx with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi he'
          subst he'
          exact ⟨hnotUnsp, fun _ => hsig⟩
        | succ n => simp at hi
  · -- SoftFork post-cutoff Uncommitted Legacy branch
    have hnotle : ¬ h ≤ params.hCut := Nat.not_le.mpr hgt
    simp only [hnotle, ↓reduceIte]
    refine ⟨hnotPool, ?_⟩
    right; left
    refine ⟨⟨?_, ?_⟩, trivial⟩
    · intro inp hinp
      rw [htx] at hinp
      simp only [List.mem_singleton] at hinp
      subst hinp
      exact ⟨e, hlu, hleg, hunbound⟩
    · intro o ho
      rw [htx] at ho
      simp only [List.mem_singleton] at ho
      subst ho
      exact ⟨hdestClean, hdestMarker⟩

-- ============================================================================
-- THEOREM 3: First-Pool-Wins Immutability & Offline Quantum Theft Impossibility
-- ============================================================================

/-- **THEOREM 3a (First-Pool-Wins Immutability — Defeats Late-2027 Stealth CRQC):**
    Once `utxo.firstPool = some bound`, NO subsequent sequence of Signing Pools can ever
    overwrite `firstPool` away from `some bound`. -/
theorem first_pool_wins_immutability
    {u : UtxoSet} {op : OutPoint} {e : UtxoEntry} {bound : PoolBinding}
    (hlu : lookupUtxo u op = some e)
    (hbound : e.firstPool = some bound)
    (laterPools : List (List (OutPoint × Nat) × PoolId)) :
    lookupUtxo (laterPools.foldl (fun acc p => bindFirstPool acc p.1 p.2) u) op = some e := by
  induction laterPools generalizing u with
  | nil => exact hlu
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [lookupUtxo_bindFirstPool, hlu]
    simp [hbound]

/-- **THEOREM 3b (Offline Quantum Theft Impossibility):**
    Quantified over **ALL** cryptographic oracles `oracle`—including a quantum-broken oracle
    where `oracle.legacySigValid = fun _ _ _ => True`!
    If a legacy UTXO `op` is bound to `firstPool = some bound` after `hCut`, ANY valid transaction
    spending `op` MUST be a canonical 1-input, 0-fee `Tx_portal` locked to `poolRoots[bound.poolId]`
    with a valid 28-level SMT proof at fixed slot `bound.epochIndex`! -/
theorem offline_quantum_legacy_theft_impossible
    {oracle : CryptoOracle} {params : ChainParams} {h : BlockHeight}
    {epochRoots poolRoots : List Hash32} {portalProofs : List PortalProofEntry}
    {u : UtxoSet} {tx : Transaction} {lf pf : Nat}
    {op : OutPoint} {e : UtxoEntry} {bound : PoolBinding}
    (hgt : h > params.hCut)
    (hlu : lookupUtxo u op = some e)
    (hleg : e.output.scriptPubKey.isLegacySpendable = true)
    (hbound : e.firstPool = some bound)
    (hspends : ∃ inp ∈ tx.inputs, inp.prevout = op)
    (hvalid : SoftForkValidTx oracle params h epochRoots poolRoots portalProofs u tx lf pf) :
    IsValidPortalTx oracle params poolRoots portalProofs u tx ∧
    lf = 0 ∧ pf = 0 ∧
    ∃ (inp : TxInput) (wotsPkHash expectedRoot : Hash32) (proofEntry : PortalProofEntry),
      tx.inputs = [inp] ∧
      inp.prevout = op ∧
      poolRoots[bound.poolId]? = some expectedRoot ∧
      tx.outputs = [
        { value := e.output.value, scriptPubKey := .op2WotsPortal wotsPkHash },
        { value := 0, scriptPubKey := .opReturn expectedRoot }
      ] ∧
      smtVerify oracle.nodeHash oracle.smtLeafHash
        bound.epochIndex op wotsPkHash proofEntry.smtSiblings expectedRoot := by
  have hsf := hvalid.2
  have hnotle : ¬ h ≤ params.hCut := Nat.not_le.mpr hgt
  simp only [hnotle, ↓reduceIte] at hsf
  rcases hspends with ⟨inpS, hinpS, hprevS⟩
  rcases hsf.2 with ⟨hportal, hlf0, hpf0⟩ | ⟨hcol, _⟩ | ⟨hpq, _⟩
  · -- Must be Class 1: Portal Tx bound uniquely to `poolRoots[bound.poolId]` at `bound.epochIndex`!
    refine ⟨hportal, hlf0, hpf0, ?_⟩
    rcases hportal with ⟨inp, e', bound', wpk, expRoot, proofEntry, hin, hlu', _, hbound', _, _, _, _, hpr, hout, _, _, _, hsmt⟩
    rw [hin] at hinpS
    simp only [List.mem_singleton] at hinpS
    subst hinpS
    rw [hprevS] at hlu' hsmt
    rw [hlu] at hlu'
    simp only [Option.some.injEq] at hlu'
    subst hlu'
    rw [hbound] at hbound'
    simp only [Option.some.injEq] at hbound'
    subst hbound'
    exact ⟨inpS, wpk, expRoot, proofEntry, hin, hprevS, hpr, hout, hsmt⟩
  · -- Contradiction: Class 2 (Uncommitted LegacyLegacyTx) requires `firstPool = none`!
    exfalso
    rcases hcol.1 inpS hinpS with ⟨e', hlu', _, hnone⟩
    rw [hprevS, hlu] at hlu'
    simp only [Option.some.injEq] at hlu'
    subst hlu'
    rw [hbound] at hnone
    cases hnone
  · -- Contradiction: Class 3 (PqTx) requires `isCleanPq = true`, impossible for legacy script!
    exfalso
    rcases hpq.2 with ⟨entries, hres, hclean⟩
    have hnotClean : e.output.scriptPubKey.isCleanPq = false := by
      rcases e with ⟨⟨val, spk⟩, fp⟩
      simp only at hleg ⊢
      cases spk <;> simp [ScriptPubKey.isLegacySpendable, ScriptPubKey.isCleanPq] at hleg ⊢
    have hexIdx : ∃ (idx : Nat), tx.inputs[idx]? = some inpS := by
      clear hres hclean hvalid
      generalize tx.inputs = ins at hinpS
      induction ins with
      | nil => cases hinpS
      | cons a as ih =>
        simp only [List.mem_cons] at hinpS
        rcases hinpS with rfl | htl
        · exact ⟨0, rfl⟩
        · rcases ih htl with ⟨i, hi⟩
          exact ⟨i + 1, hi⟩
    rcases hexIdx with ⟨idx, hidx⟩
    rcases resolveInputs_getElem? hres hidx with ⟨e', he', hlu'⟩
    rw [hprevS, hlu] at hlu'
    simp only [Option.some.injEq] at hlu'
    subst hlu'
    have htr := (hclean idx e he').1
    rw [hnotClean] at htr
    cases htr

/-- **THEOREM 3c (Portal Destination Uniqueness Derived From Hash Collision Resistance!):**
    Unlike v0 (which assumed `hmerkleBind` as a hypothesis), this theorem DERIVES destination
    uniqueness directly from standard SHA-256 collision resistance (`NodeHashInjective` +
    `SmtLeafHashInjective`) + Alice's locally verified Round-1 28-level SMT proof `haliceSmt`!
    Even against a malicious coordinator that packs arbitrary hidden dropout leaves into
    `expectedRoot` AND a post-Q-Day CRQC that breaks all legacy signatures, ANY valid post-cutoff
    spend of `op` MUST send 100% of `e.output.value` strictly to `OP_2 <aliceWotsPkHash>`! -/
theorem portal_destination_unique_under_smt_collision_resistance
    {oracle : CryptoOracle} {params : ChainParams} {h : BlockHeight}
    {epochRoots poolRoots : List Hash32} {portalProofs : List PortalProofEntry}
    {u : UtxoSet} {tx : Transaction} {lf pf : Nat}
    {op : OutPoint} {e : UtxoEntry} {bound : PoolBinding}
    {expectedRoot aliceWotsPkHash : Hash32} {aliceSiblings : List Hash32}
    (hnodeInj : NodeHashInjective oracle.nodeHash)
    (hleafInj : SmtLeafHashInjective oracle.smtLeafHash)
    (hgt : h > params.hCut)
    (hlu : lookupUtxo u op = some e)
    (hleg : e.output.scriptPubKey.isLegacySpendable = true)
    (hbound : e.firstPool = some bound)
    (hroot : poolRoots[bound.poolId]? = some expectedRoot)
    (haliceSmt : smtVerify oracle.nodeHash oracle.smtLeafHash
      bound.epochIndex op aliceWotsPkHash aliceSiblings expectedRoot)
    (hspends : ∃ inp ∈ tx.inputs, inp.prevout = op)
    (hvalid : SoftForkValidTx oracle params h epochRoots poolRoots portalProofs u tx lf pf) :
    tx.outputs = [
      { value := e.output.value, scriptPubKey := .op2WotsPortal aliceWotsPkHash },
      { value := 0, scriptPubKey := .opReturn expectedRoot }
    ] ∧ lf = 0 ∧ pf = 0 := by
  have ⟨_, hlf0, hpf0, _, wpk, expRoot', proofEntry, _, _, hpr', hout, hsmt⟩ :=
    offline_quantum_legacy_theft_impossible hgt hlu hleg hbound hspends hvalid
  rw [hroot] at hpr'
  simp only [Option.some.injEq] at hpr'
  subst hpr'
  have hwpk : wpk = aliceWotsPkHash :=
    smt_unique_wots_binding hnodeInj hleafInj hsmt haliceSmt
  subst hwpk
  exact ⟨hout, hlf0, hpf0⟩

-- ============================================================================
-- THEOREM 4: Strict Soft-Fork Compatibility & Conditional Legacy-Miner Safety
-- ============================================================================

private theorem softfork_txs_implies_legacy_txs
    {oracle : CryptoOracle} {params : ChainParams} {h : BlockHeight}
    {epochRoots poolRoots : List Hash32} {portalProofs : List PortalProofEntry}
    {u : UtxoSet} {txs : List Transaction} {lf pf : Nat}
    (hvalid : SoftForkValidTxs oracle params h epochRoots portalProofs u poolRoots txs lf pf) :
    LegacyValidTxs oracle h u poolRoots txs (lf + pf) := by
  induction hvalid with
  | nil => exact LegacyValidTxs.nil
  | @cons u pr tx rest txLf txPf restLf restPf htx _ ih =>
    have hsum : txLf + restLf + (txPf + restPf) = (txLf + txPf) + (restLf + restPf) := by
      rw [Nat.add_assoc, Nat.add_left_comm restLf txPf, ← Nat.add_assoc]
    rw [hsum]
    exact LegacyValidTxs.cons htx.1 ih

/-- **THEOREM 4a (Strict Soft-Fork Inclusion):**
    EVERY block valid under Quantum Portal (`SoftForkValidBlock`) is strictly valid under
    un-upgraded legacy Bitcoin consensus (`LegacyValidBlock`). Passive un-upgraded full nodes
    never fork off the upgraded chain. -/
theorem softfork_implies_legacy
    {oracle : CryptoOracle} {s : ChainState} {b : Block}
    (hvalid : SoftForkValidBlock oracle s b) :
    LegacyValidBlock oracle s b := by
  rcases hvalid with ⟨hh, hcbOut, hcbFresh, hblockFresh, _, lf, pf, htxs, hcbTot, _, _⟩
  refine ⟨hh, hcbOut, hcbFresh, hblockFresh, lf + pf, softfork_txs_implies_legacy_txs htxs, ?_⟩
  rw [← Nat.add_assoc]
  exact hcbTot

/-- Inductive predicate modeling an un-upgraded traditional miner's standard legacy-only
    transaction list (default Bitcoin Core `isStandard()` mempool policy: no pool anchors,
    no `OP_2`/`OP_3` inputs or outputs). -/
inductive LegacyStandardTxs : UtxoSet → List Hash32 → List Transaction → Prop where
  | nil {u pr} : LegacyStandardTxs u pr []
  | cons {u pr tx rest} :
      (∀ inp ∈ tx.inputs, inp.poolAnchor = none ∧
        ∀ e, lookupUtxo u inp.prevout = some e → e.output.scriptPubKey.isLegacySpendable = true) →
      (∀ o ∈ tx.outputs, o.scriptPubKey.isCleanPq = false ∧ o.scriptPubKey.isPoolAnchorMarker = false) →
      LegacyStandardTxs (applyTx u pr tx).1 (applyTx u pr tx).2 rest →
      LegacyStandardTxs u pr (tx :: rest)

/-- Inductive predicate: every input spent across `txs` has `firstPoolId = none` (uncommitted). -/
inductive AllSpentUncommitted : UtxoSet → List Hash32 → List Transaction → Prop where
  | nil {u pr} : AllSpentUncommitted u pr []
  | cons {u pr tx rest} :
      (∀ inp ∈ tx.inputs, ∀ e, lookupUtxo u inp.prevout = some e → e.firstPool = none) →
      AllSpentUncommitted (applyTx u pr tx).1 (applyTx u pr tx).2 rest →
      AllSpentUncommitted u pr (tx :: rest)

private theorem legacy_standard_tx_not_pool {u : UtxoSet} {tx : Transaction}
    (hstdIn : ∀ inp ∈ tx.inputs, inp.poolAnchor = none ∧
      ∀ e, lookupUtxo u inp.prevout = some e → e.output.scriptPubKey.isLegacySpendable = true) :
    isPoolAnchorTx u tx = false := by
  unfold isPoolAnchorTx
  have h1 : (tx.inputs.any fun inp =>
      match lookupUtxo u inp.prevout with
      | some e => e.output.scriptPubKey.isPoolAnchorMarker
      | none => false) = false := by
    rw [List.any_eq_false]
    intro inp hinp
    cases hlu : lookupUtxo u inp.prevout with
    | none => simp
    | some e =>
      have hleg := (hstdIn inp hinp).2 e hlu
      rcases e with ⟨⟨val, spk⟩, pid⟩
      simp only at hleg ⊢
      cases spk <;> simp [ScriptPubKey.isLegacySpendable, ScriptPubKey.isPoolAnchorMarker] at hleg ⊢
  have h2 : (tx.inputs.any fun inp => inp.poolAnchor.isSome) = false := by
    rw [List.any_eq_false]
    intro inp hinp
    have hpa := (hstdIn inp hinp).1
    simp [hpa]
  simp only [Bool.or_eq_false_iff]
  exact ⟨h1, h2⟩

private theorem legacy_standard_txs_softfork_iff
    {oracle : CryptoOracle} {params : ChainParams} {h : BlockHeight}
    {epochRoots poolRoots : List Hash32} {portalProofs : List PortalProofEntry}
    {u : UtxoSet} {txs : List Transaction} {totalFees : Nat}
    (hgt : h > params.hCut)
    (hstd : LegacyStandardTxs u poolRoots txs) :
    (∃ lf pf, lf + pf = totalFees ∧
      SoftForkValidTxs oracle params h epochRoots portalProofs u poolRoots txs lf pf) ↔
    (LegacyValidTxs oracle h u poolRoots txs totalFees ∧
      AllSpentUncommitted u poolRoots txs) := by
  induction hstd generalizing totalFees with
  | nil =>
    constructor
    · rintro ⟨lf, pf, hsum, hsf⟩
      cases hsf
      have hz : totalFees = 0 := by rw [← hsum]
      subst hz
      exact ⟨LegacyValidTxs.nil, AllSpentUncommitted.nil⟩
    · rintro ⟨hleg, _⟩
      cases hleg
      exact ⟨0, 0, rfl, SoftForkValidTxs.nil⟩
  | @cons u pr tx rest hstdIn hstdOut hstdRest ih =>
    constructor
    · rintro ⟨lf, pf, hsum, hsf⟩
      cases hsf with
      | @cons _ _ _ _ txLf txPf restLf restPf htx hrest =>
        have hsf2 := htx.2
        have hnotle : ¬ h ≤ params.hCut := Nat.not_le.mpr hgt
        simp only [hnotle, ↓reduceIte] at hsf2
        have huncomm : ∀ inp ∈ tx.inputs, ∀ e, lookupUtxo u inp.prevout = some e → e.firstPool = none := by
          rcases hsf2.2 with ⟨hportal, _, _⟩ | ⟨hcol, _⟩ | ⟨hpq, _⟩
          · exfalso
            rcases hportal with ⟨_, e, _, wpk, _, _, _, _, _, _, _, _, _, _, _, hout, _⟩
            have hmem : { value := e.output.value, scriptPubKey := .op2WotsPortal wpk } ∈ tx.outputs := by
              rw [hout]; exact List.mem_cons_self ..
            have hbad := (hstdOut _ hmem).1
            simp [ScriptPubKey.isCleanPq] at hbad
          · intro inp hinp e hlu
            rcases hcol.1 inp hinp with ⟨e', hlu', _, hnone⟩
            rw [hlu] at hlu'
            simp only [Option.some.injEq] at hlu'
            subst hlu'
            exact hnone
          · exfalso
            rcases hpq.2 with ⟨entries, hres, hclean⟩
            cases hin : tx.inputs with
            | nil => exact htx.1.1 hin
            | cons inp0 restIn =>
              rw [hin] at hres
              rcases resolveInputs_cons hres with ⟨e0, _, rfl, hlu0, _⟩
              have hleg0 := (hstdIn inp0 (by rw [hin]; exact List.mem_cons_self ..)).2 e0 hlu0
              have hcl0 := (hclean 0 e0 rfl).1
              rcases e0 with ⟨⟨val, spk⟩, pid⟩
              simp only at hleg0 hcl0
              cases spk <;> simp [ScriptPubKey.isLegacySpendable, ScriptPubKey.isCleanPq] at hleg0 hcl0
        have ⟨hrestLeg, hrestUncomm⟩ :=
          (ih (totalFees := restLf + restPf)).mp ⟨restLf, restPf, rfl, hrest⟩
        have hfeeEq : totalFees = (txLf + txPf) + (restLf + restPf) := by
          rw [← hsum, Nat.add_assoc, Nat.add_left_comm restLf txPf, ← Nat.add_assoc]
        rw [hfeeEq]
        exact ⟨LegacyValidTxs.cons htx.1 hrestLeg, AllSpentUncommitted.cons huncomm hrestUncomm⟩
    · rintro ⟨hleg, huncomm⟩
      cases hleg with
      | @cons _ _ _ _ txFee restFees htxLeg hrestLeg =>
        cases huncomm with
        | cons htxUncomm hrestUncomm =>
          have ⟨restLf, restPf, hrestSum, hrestSf⟩ :=
            (ih (totalFees := restFees)).mpr ⟨hrestLeg, hrestUncomm⟩
          have hnotpool := legacy_standard_tx_not_pool hstdIn
          have hnotle : ¬ h ≤ params.hCut := Nat.not_le.mpr hgt
          have htxSf : SoftForkValidTx oracle params h epochRoots pr portalProofs u tx txFee 0 := by
            constructor
            · simpa using htxLeg
            · simp only [hnotle, ↓reduceIte]
              refine ⟨hnotpool, ?_⟩
              right; left
              refine ⟨⟨?_, hstdOut⟩, trivial⟩
              intro inp hinp
              rcases htxLeg with ⟨_, _, _, _, _, entries, hres, _, _⟩
              have hexIdx : ∃ (idx : Nat), tx.inputs[idx]? = some inp := by
                clear hres hstdIn htxUncomm
                generalize tx.inputs = ins at hinp
                induction ins with
                | nil => cases hinp
                | cons a as iha =>
                  simp only [List.mem_cons] at hinp
                  rcases hinp with rfl | htl
                  · exact ⟨0, rfl⟩
                  · rcases iha htl with ⟨i, hi⟩; exact ⟨i + 1, hi⟩
              rcases hexIdx with ⟨idx, hidx⟩
              rcases resolveInputs_getElem? hres hidx with ⟨e, _, hlu⟩
              exact ⟨e, hlu, (hstdIn inp hinp).2 e hlu, htxUncomm inp hinp e hlu⟩
          have hsumEq : (txFee + restLf) + (0 + restPf) = txFee + restFees := by
            rw [Nat.zero_add, Nat.add_assoc, hrestSum]
          exact ⟨txFee + restLf, 0 + restPf, hsumEq, SoftForkValidTxs.cons htxSf hrestSf⟩

private theorem collectPortalTxids_eq_nil_of_uncommitted
    {params : ChainParams} {h : BlockHeight}
    {u : UtxoSet} {pr : List Hash32} {txs : List Transaction}
    (huncomm : AllSpentUncommitted u pr txs) :
    collectPortalTxids params h u pr txs = [] := by
  induction huncomm with
  | nil => rfl
  | @cons u pr tx rest htxUncomm _ ih =>
    simp only [collectPortalTxids, ih]
    have hnotPortal : isPortalTxAt params h u tx = false := by
      unfold isPortalTxAt
      cases hin : tx.inputs with
      | nil => simp
      | cons inp restIn =>
        cases restIn with
        | nil =>
          simp only
          cases hlu : lookupUtxo u inp.prevout with
          | none => simp
          | some e =>
            have hnone := htxUncomm inp (by rw [hin]; exact List.mem_cons_self ..) e hlu
            simp [hnone]
        | cons _ _ => simp
    simp [hnotPortal]

/-- **THEOREM 4b (Conditional Traditional-Miner Validity & Poisoning Boundary):**
    For a post-cutoff legacy-only block `b` built by an un-upgraded miner (legacy-only coinbase
    with no `Clean-PQ` / marker outputs, standard legacy-only txs):
    `SoftForkValidBlock oracle s b ↔ LegacyValidBlock oracle s b ∧ AllSpentUncommitted ...`!
    - **Honest uncommitted traffic:** traditional miners produce 100% valid blocks (whose subsidy
      cleanly stays Uncommitted Legacy).
    - **Poisoning boundary:** the instant an attacker feeds even ONE standard-looking legacy tx
      spending a `firstPoolId ≠ none` UTXO, `SoftForkValidBlock` becomes `False` and the
      un-upgraded miner's block is orphaned by upgraded nodes. -/
theorem traditional_miner_conditional_validity
    {oracle : CryptoOracle} {s : ChainState} {b : Block}
    (hgt : b.height > s.params.hCut)
    (hnoExt : b.portalProofs = [])
    (hcbNoClean : ∀ o ∈ b.coinbase.outputs,
      o.scriptPubKey.isCleanPq = false ∧
      o.scriptPubKey.isPoolAnchorMarker = false ∧
      o.scriptPubKey.isQprtOutput = false)
    (hstd : LegacyStandardTxs (createdEntries b.coinbase ++ s.utxos) s.poolRoots b.txs) :
    SoftForkValidBlock oracle s b ↔
      LegacyValidBlock oracle s b ∧
      AllSpentUncommitted (createdEntries b.coinbase ++ s.utxos) s.poolRoots b.txs := by
  constructor
  · intro hsf
    have hleg := softfork_implies_legacy hsf
    rcases hsf with ⟨_, _, _, _, _, lf, pf, htxs, _, _, _⟩
    have ⟨_, huncomm⟩ :=
      (legacy_standard_txs_softfork_iff (epochRoots := s.epochRoots) (portalProofs := b.portalProofs)
        hgt hstd).mp ⟨lf, pf, rfl, htxs⟩
    exact ⟨hleg, huncomm⟩
  · rintro ⟨hleg, huncomm⟩
    rcases hleg with ⟨hh, hcbOut, hcbFresh, hblockFresh, totalFees, hlegTxs, hcbCap⟩
    have ⟨lf, pf, hsum, hsfTxs⟩ :=
      (legacy_standard_txs_softfork_iff (epochRoots := s.epochRoots) (portalProofs := b.portalProofs)
        hgt hstd).mpr ⟨hlegTxs, huncomm⟩
    have hcbNoClean2 : ∀ o ∈ b.coinbase.outputs,
        o.scriptPubKey.isCleanPq = false ∧ o.scriptPubKey.isPoolAnchorMarker = false :=
      fun o ho => ⟨(hcbNoClean o ho).1, (hcbNoClean o ho).2.1⟩
    have hcbCleanZero : b.coinbase.sumCleanOutputs = 0 := sumCleanOutputs_eq_zero_of_no_clean hcbNoClean2
    have hqprtNil : b.coinbase.outputs.filter (fun o => o.scriptPubKey.isQprtOutput) = [] := by
      rw [List.filter_eq_nil_iff]
      intro o ho
      simp [(hcbNoClean o ho).2.2]
    have hvalidExt : ValidPortalExtension oracle s b := by
      unfold ValidPortalExtension
      dsimp only
      have hportalNil :
          collectPortalTxids s.params b.height (createdEntries b.coinbase ++ s.utxos) s.poolRoots b.txs = [] :=
        collectPortalTxids_eq_nil_of_uncommitted huncomm
      rw [hnoExt, hportalNil, hqprtNil]
      simp only [List.isEmpty_nil, ↓reduceIte]
      exact ⟨List.Pairwise.nil, rfl, (by intro _ h; cases h), Or.inl trivial⟩
    refine ⟨hh, hcbOut, hcbFresh, hblockFresh, (fun _ => hvalidExt), lf, pf, hsfTxs, ?_, ?_, ?_⟩
    · rw [Nat.add_assoc, hsum]; exact hcbCap
    · intro _ o ho
      refine ⟨(fun hm => by rw [(hcbNoClean o ho).2.1] at hm; cases hm), ?_⟩
      intro _ pk heq
      have hfalse := (hcbNoClean o ho).1
      rw [heq] at hfalse
      simp [ScriptPubKey.isCleanPq] at hfalse
    · intro _
      exact ⟨by rw [hcbCleanZero]; exact Nat.zero_le _, fun o ho => (hcbNoClean o ho).2.1⟩

-- ============================================================================
-- THEOREM 5: Multi-Pool Non-Interference (No Pool-DoS) & Reorg Exact Inversion
-- ============================================================================

/-- **THEOREM 5a (Multi-Pool Non-Interference / Zero Pool-DoS):**
    Validity of a Signing Pool anchor `tx` depends ONLY on `tx`'s own carrier & fee inputs and
    the immutable consensus root `epochRoots[epochId]`. Already-bound (`firstPoolId = some _`) or
    already-spent (`lookupUtxo = none`) UTXOs in `payload.committedOutpoints` NEVER invalidate
    subsequent pools! -/
theorem multi_pool_non_interference
    {oracle : CryptoOracle} {params : ChainParams} {h : BlockHeight}
    {epochRoots poolRoots : List Hash32} {u u' : UtxoSet} {tx : Transaction}
    (hagree : ∀ inp ∈ tx.inputs, lookupUtxo u' inp.prevout = lookupUtxo u inp.prevout)
    (hcap : poolRoots.length < MAX_POOL_COUNT)
    (hvalid : IsValidPoolAnchorTx oracle params h epochRoots poolRoots u tx) :
    IsValidPoolAnchorTx oracle params h epochRoots poolRoots u' tx := by
  rcases hvalid with ⟨hge, hle, inp0, rest, payload, eroot, hin, ⟨e0, hlu0, hm0, hv0⟩, hpa0, hne, hrest, hep, hst, _⟩
  refine ⟨hge, hle, inp0, rest, payload, eroot, hin, ?_, hpa0, hne, ?_, hep, hst, fun _ => hcap⟩
  · refine ⟨e0, ?_, hm0, hv0⟩
    rw [hagree inp0 (by rw [hin]; exact List.mem_cons_self ..)]
    exact hlu0
  · intro inp hinp
    rcases hrest inp hinp with ⟨e, hlu, hleg⟩
    refine ⟨e, ?_, hleg⟩
    rw [hagree inp (by rw [hin]; exact List.mem_cons_of_mem inp0 hinp)]
    exact hlu

-- ---------- Clean Characterization of `applyTxWithUndo` (for Theorem 5b) ----------

/-- Clean unified characterization of `applyTxWithUndo u pr tx`. -/
private theorem applyTxWithUndo_cases (u : UtxoSet) (pr : List Hash32) (tx : Transaction) :
    let r := applyTxWithUndo u pr tx
    let uAfter := removeUtxos u (tx.inputs.map (·.prevout))
    let sp := tx.inputs.filterMap fun inp => (lookupUtxo u inp.prevout).map fun e => (inp.prevout, e)
    let cr := (createdEntries tx).map Prod.fst
    (r.1, r.2.1) = applyTx u pr tx ∧
    r.2.2.1 = sp ∧
    r.2.2.2.1 = cr ∧
    ((r.1 = createdEntries tx ++ uAfter ∧ r.2.1 = pr ∧ r.2.2.2.2 = []) ∨
     (∃ payload : PoolAnchorPayload,
        r.1 = createdEntries tx ++ bindFirstPool uAfter payload.committedEntries pr.length ∧
        r.2.1 = pr ++ [payload.poolRoot] ∧
        r.2.2.2.2 = (uAfter.filter fun (op, e) =>
          (findCommittedEpochIndex payload.committedEntries op).isSome && e.firstPool.isNone).map Prod.fst)) := by
  unfold applyTxWithUndo applyTx
  cases hin : tx.inputs with
  | nil =>
    simp
  | cons inp0 rest =>
    simp only
    cases hlu0 : lookupUtxo u inp0.prevout with
    | none => simp
    | some e0 =>
      cases hpa0 : inp0.poolAnchor with
      | none => simp
      | some payload =>
        by_cases hm : e0.output.scriptPubKey.isPoolAnchorMarker = true
        · simp only [hm, ↓reduceIte]
          by_cases hne : (newlyBoundOutpoints (removeUtxos u ((inp0 :: rest).map (·.prevout))) payload.committedEntries).isEmpty = true
          · simp only [hne, ↓reduceIte]
            exact ⟨trivial, trivial, trivial, Or.inl ⟨trivial, trivial, trivial⟩⟩
          · simp only [hne, Bool.false_eq_true, ↓reduceIte]
            exact ⟨trivial, trivial, trivial, Or.inr ⟨payload, rfl, rfl, rfl⟩⟩
        · simp [hm]

private theorem applyTxsWithUndo_poolRoots_prefix (u : UtxoSet) (pr : List Hash32) (txs : List Transaction) :
    ∃ extra, (applyTxsWithUndo u pr txs).2.1 = pr ++ extra := by
  induction txs generalizing u pr with
  | nil => exact ⟨[], (List.append_nil pr).symm⟩
  | cons tx rest ih =>
    simp only [applyTxsWithUndo]
    have hcases := applyTxWithUndo_cases u pr tx
    have ⟨e1, he1⟩ : ∃ e1, (applyTxWithUndo u pr tx).2.1 = pr ++ e1 := by
      rcases hcases.2.2.2 with ⟨_, hpr, _⟩ | ⟨payload, _, hpr, _⟩
      · exact ⟨[], by simp [hpr]⟩
      · exact ⟨[payload.poolRoot], hpr⟩
    have ⟨e2, he2⟩ := ih (applyTxWithUndo u pr tx).1 (applyTxWithUndo u pr tx).2.1
    refine ⟨e1 ++ e2, ?_⟩
    rw [he2, he1, List.append_assoc]

private theorem resolveInputs_mem_prevout {u : UtxoSet} {ins : List TxInput}
    {entries : List UtxoEntry} {op : OutPoint}
    (hres : resolveInputs u ins = some entries) (hm : op ∈ ins.map (·.prevout)) :
    ∃ e, lookupUtxo u op = some e := by
  induction ins generalizing entries with
  | nil => cases hm
  | cons a as ih =>
    rcases resolveInputs_cons hres with ⟨ea, rea, rfl, ha, hrea⟩
    simp only [List.map_cons, List.mem_cons] at hm
    rcases hm with rfl | htl
    · exact ⟨ea, ha⟩
    · exact ih hrea htl

private theorem lookupUtxo_spentPairs_reverse {u : UtxoSet} {ins : List TxInput}
    (huniq : (ins.map (·.prevout)).Pairwise (· ≠ ·))
    {entries : List UtxoEntry} (hres : resolveInputs u ins = some entries) (op : OutPoint) :
    let sp := ins.filterMap fun inp => (lookupUtxo u inp.prevout).map fun e => (inp.prevout, e)
    (op ∈ ins.map (·.prevout) → lookupUtxo sp.reverse op = lookupUtxo u op) ∧
    (op ∉ ins.map (·.prevout) → lookupUtxo sp.reverse op = none) := by
  induction ins generalizing entries with
  | nil =>
    simp [lookupUtxo]
  | cons hd tl ih =>
    rcases resolveInputs_cons hres with ⟨e0, restE, rfl, hhd, htl⟩
    simp only [List.map_cons, List.pairwise_cons] at huniq
    have ⟨ihMem, ihNot⟩ := ih huniq.2 htl
    simp only [List.filterMap_cons, hhd, Option.map_some, List.reverse_cons]
    constructor
    · intro hmem
      simp only [List.map_cons, List.mem_cons] at hmem
      rcases hmem with rfl | hmemTl
      · have hnotTl : hd.prevout ∉ tl.map (·.prevout) := fun hm => huniq.1 hd.prevout hm rfl
        rw [lookupUtxo_append, ihNot hnotTl]
        simp only [lookupUtxo, beq_self_eq_true, ↓reduceIte, hhd]
      · rw [lookupUtxo_append, ihMem hmemTl]
        have ⟨e', he'⟩ := resolveInputs_mem_prevout htl hmemTl
        rw [he']
    · intro hnot
      simp only [List.map_cons, List.mem_cons, not_or] at hnot
      rw [lookupUtxo_append, ihNot hnot.2]
      have hbeq : (hd.prevout == op) = false := beq_false_of_ne (Ne.symm hnot.1)
      simp only [lookupUtxo, hbeq, Bool.false_eq_true, ↓reduceIte]

private theorem mem_newlyBound_iff {u : UtxoSet} {entries : List (OutPoint × Nat)} {op : OutPoint}
    (hnd : NoDupKeys u) :
    op ∈ (u.filter fun (k, e) => (findCommittedEpochIndex entries k).isSome && e.firstPool.isNone).map Prod.fst ↔
    ∃ e idx, lookupUtxo u op = some e ∧ findCommittedEpochIndex entries op = some idx ∧ e.firstPool = none := by
  induction u with
  | nil => simp [lookupUtxo]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    unfold NoDupKeys at hnd
    simp only [List.map_cons, List.pairwise_cons] at hnd
    simp only [List.filter_cons, lookupUtxo]
    by_cases hke : k = op
    · subst hke
      have hnotTl : k ∉ tl.map Prod.fst := fun hm => hnd.1 k hm rfl
      have hluTl : lookupUtxo tl k = none := lookupUtxo_none_of_not_mem hnotTl
      have hnotFilt : k ∉ (tl.filter fun (a, e) => (findCommittedEpochIndex entries a).isSome && e.firstPool.isNone).map Prod.fst := by
        intro hm
        have ⟨_, _, hlu', _, _⟩ := (ih hnd.2).mp hm
        rw [hluTl] at hlu'
        cases hlu'
      by_cases hc : ((findCommittedEpochIndex entries k).isSome && v.firstPool.isNone) = true
      · simp only [hc, ↓reduceIte, List.map_cons, List.mem_cons, beq_self_eq_true, Option.some.injEq]
        constructor
        · intro _
          have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
          cases hf : findCommittedEpochIndex entries k with
          | none => rw [hf] at h1; cases h1
          | some idx => exact ⟨v, idx, rfl, rfl, Option.isNone_iff_eq_none.mp h2⟩
        · intro _; left; trivial
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.some.injEq]
        constructor
        · intro hm; exact absurd hm hnotFilt
        · rintro ⟨e, idx, heq, h1, h2⟩
          subst heq
          have htrue : ((findCommittedEpochIndex entries k).isSome && v.firstPool.isNone) = true := by
            simp only [h1, h2, Option.isSome_some, Option.isNone_none, Bool.and_self]
          exact absurd htrue hc
    · have hbeq : (k == op) = false := beq_false_of_ne hke
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      by_cases hc : ((findCommittedEpochIndex entries k).isSome && v.firstPool.isNone) = true
      · simp only [hc, ↓reduceIte, List.map_cons, List.mem_cons]
        constructor
        · rintro (rfl | htl)
          · exact absurd rfl hke
          · exact (ih hnd.2).mp htl
        · intro h; right; exact (ih hnd.2).mpr h
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact ih hnd.2

private theorem lookupUtxo_none_preserved_through_txs
    {oracle : CryptoOracle} {h : BlockHeight}
    {u : UtxoSet} {pr : List Hash32} {txs : List Transaction} {fees : Nat}
    {op : OutPoint}
    (hnd : NoDupKeys u)
    (hleg : LegacyValidTxs oracle h u pr txs fees)
    (hnone : lookupUtxo u op = none)
    (hnotCreated : op ∉ (applyTxsWithUndo u pr txs).2.2.2.1) :
    let r := applyTxsWithUndo u pr txs
    lookupUtxo r.1 op = none ∧
    lookupUtxo r.2.2.1.reverse op = none ∧
    op ∉ r.2.2.2.2 := by
  induction hleg with
  | nil =>
    simp [applyTxsWithUndo, lookupUtxo, hnone]
  | @cons u pr tx rest txFee restFees htx hrest ih =>
    simp only [applyTxsWithUndo] at hnotCreated ⊢
    have hc1 := applyTxWithUndo_cases u pr tx
    dsimp only at hc1
    rcases hc1 with ⟨h1eq, hsp1_eq, hcr1_eq, h1branch⟩
    simp only [List.mem_append, not_or] at hnotCreated
    have hcr1 : op ∉ (applyTxWithUndo u pr tx).2.2.2.1 := hnotCreated.1
    have hcr2 : op ∉ (applyTxsWithUndo (applyTxWithUndo u pr tx).1 (applyTxWithUndo u pr tx).2.1 rest).2.2.2.1 :=
      hnotCreated.2
    rcases htx with ⟨_, _, huniq, hfresh, _, entries, hres, _, _⟩
    have hnotInTx : op ∉ tx.inputs.map (·.prevout) := by
      intro hm
      have ⟨e, he⟩ := resolveInputs_mem_prevout hres hm
      rw [hnone] at he; cases he
    have hsp1None : lookupUtxo (applyTxWithUndo u pr tx).2.2.1.reverse op = none := by
      rw [hsp1_eq]
      exact (lookupUtxo_spentPairs_reverse huniq hres op).2 hnotInTx
    have hremNone : lookupUtxo (removeUtxos u (tx.inputs.map (·.prevout))) op = none := by
      rw [lookupUtxo_removeUtxos_not_mem u _ hnotInTx]; exact hnone
    have hcrNone : lookupUtxo (createdEntries tx) op = none := by
      apply lookupUtxo_none_of_not_mem
      rw [← hcr1_eq]; exact hcr1
    have hu1None_bd1Not :
        lookupUtxo (applyTxWithUndo u pr tx).1 op = none ∧ op ∉ (applyTxWithUndo u pr tx).2.2.2.2 := by
      rcases h1branch with ⟨hu1, _, hbd1⟩ | ⟨payload, hu1, _, hbd1⟩
      · rw [hu1, hbd1]
        exact ⟨by rw [lookupUtxo_append, hcrNone, hremNone], by simp⟩
      · rw [hu1, hbd1]
        refine ⟨by rw [lookupUtxo_append, hcrNone, lookupUtxo_bindFirstPool, hremNone]; rfl, ?_⟩
        intro hmem
        have hndRem := noDupKeys_removeUtxos hnd (tx.inputs.map (·.prevout))
        have ⟨_, _, hlu', _, _⟩ := (mem_newlyBound_iff hndRem).mp hmem
        rw [hremNone] at hlu'; cases hlu'
    have h1fst : (applyTxWithUndo u pr tx).1 = (applyTx u pr tx).1 := congrArg Prod.fst h1eq
    have h1snd : (applyTxWithUndo u pr tx).2.1 = (applyTx u pr tx).2 := congrArg Prod.snd h1eq
    have hnd1 : NoDupKeys (applyTx u pr tx).1 := applyTx_preserves_noDupKeys (pr := pr) hnd hfresh
    rw [h1fst] at hu1None_bd1Not
    rw [h1fst, h1snd] at hcr2 ⊢
    have ⟨ihU, ihSp, ihBd⟩ := ih hnd1 hu1None_bd1Not.1 hcr2
    refine ⟨ihU, ?_, ?_⟩
    · rw [List.reverse_append, lookupUtxo_append, ihSp, hsp1None]
    · simp only [List.mem_append, not_or]
      exact ⟨hu1None_bd1Not.2, ihBd⟩

private theorem revert_txs_lookup_not_created
    {oracle : CryptoOracle} {h : BlockHeight}
    {u : UtxoSet} {pr : List Hash32} {txs : List Transaction} {fees : Nat}
    {op : OutPoint}
    (hnd : NoDupKeys u)
    (hleg : LegacyValidTxs oracle h u pr txs fees)
    (hopNotCr : op ∉ (applyTxsWithUndo u pr txs).2.2.2.1) :
    let r := applyTxsWithUndo u pr txs
    lookupUtxo (unbindPools (removeUtxos (r.2.2.1.reverse ++ r.1) r.2.2.2.1) r.2.2.2.2) op =
    lookupUtxo u op := by
  induction hleg with
  | nil =>
    simp [applyTxsWithUndo, removeUtxos, lookupUtxo_unbindPools, List.contains, List.elem]
  | @cons u pr tx rest txFee restFees htx hrest ih =>
    simp only [applyTxsWithUndo] at hopNotCr ⊢
    have hc1 := applyTxWithUndo_cases u pr tx
    dsimp only at hc1
    rcases hc1 with ⟨h1eq, hsp1_eq, hcr1_eq, h1branch⟩
    have h1fst : (applyTxWithUndo u pr tx).1 = (applyTx u pr tx).1 := congrArg Prod.fst h1eq
    have h1snd : (applyTxWithUndo u pr tx).2.1 = (applyTx u pr tx).2 := congrArg Prod.snd h1eq
    simp only [List.mem_append, not_or] at hopNotCr
    have hopNotCr1 : op ∉ (applyTxWithUndo u pr tx).2.2.2.1 := hopNotCr.1
    have hopNotCr2 : op ∉ (applyTxsWithUndo (applyTxWithUndo u pr tx).1 (applyTxWithUndo u pr tx).2.1 rest).2.2.2.1 :=
      hopNotCr.2
    rw [lookupUtxo_unbindPools, lookupUtxo_removeUtxos_not_mem _ _ (by simp [hopNotCr1, hopNotCr2])]
    rcases htx with ⟨_, _, huniq, hfresh, _, entries, hres, _, _⟩
    have hnd1 : NoDupKeys (applyTx u pr tx).1 := applyTx_preserves_noDupKeys (pr := pr) hnd hfresh
    have hcrNone : lookupUtxo (createdEntries tx) op = none := by
      apply lookupUtxo_none_of_not_mem; rw [← hcr1_eq]; exact hopNotCr1
    by_cases hspent1 : op ∈ tx.inputs.map (·.prevout)
    · -- Subcase 2a: `op` was spent by `tx` (and never recreated in `rest`).
      have hremNone : lookupUtxo (removeUtxos u (tx.inputs.map (·.prevout))) op = none :=
        lookupUtxo_removeUtxos_mem u _ hspent1
      have hu1None_bd1Not :
          lookupUtxo (applyTxWithUndo u pr tx).1 op = none ∧ op ∉ (applyTxWithUndo u pr tx).2.2.2.2 := by
        rcases h1branch with ⟨hu1, _, hbd1⟩ | ⟨payload, hu1, _, hbd1⟩
        · rw [hu1, hbd1]
          exact ⟨by rw [lookupUtxo_append, hcrNone, hremNone], by simp⟩
        · rw [hu1, hbd1]
          refine ⟨by rw [lookupUtxo_append, hcrNone, lookupUtxo_bindFirstPool, hremNone]; rfl, ?_⟩
          intro hmem
          have hndRem := noDupKeys_removeUtxos hnd (tx.inputs.map (·.prevout))
          have ⟨_, _, hlu', _, _⟩ := (mem_newlyBound_iff hndRem).mp hmem
          rw [hremNone] at hlu'; cases hlu'
      have hrestNone :
          lookupUtxo (applyTxsWithUndo (applyTx u pr tx).1 (applyTx u pr tx).2 rest).1 op = none ∧
          lookupUtxo (applyTxsWithUndo (applyTx u pr tx).1 (applyTx u pr tx).2 rest).2.2.1.reverse op = none ∧
          op ∉ (applyTxsWithUndo (applyTx u pr tx).1 (applyTx u pr tx).2 rest).2.2.2.2 :=
        lookupUtxo_none_preserved_through_txs hnd1 hrest
          (by rw [← h1fst]; exact hu1None_bd1Not.1) (by rw [← h1fst, ← h1snd]; exact hopNotCr2)
      have hsp1Hit : lookupUtxo (applyTxWithUndo u pr tx).2.2.1.reverse op = lookupUtxo u op := by
        rw [hsp1_eq]; exact (lookupUtxo_spentPairs_reverse huniq hres op).1 hspent1
      rw [h1fst, h1snd]
      have hnotBd : ((applyTxWithUndo u pr tx).2.2.2.2 ++
          (applyTxsWithUndo (applyTx u pr tx).1 (applyTx u pr tx).2 rest).2.2.2.2).contains op = false := by
        apply list_contains_eq_false_of_not_mem
        simp only [List.mem_append, not_or]
        exact ⟨hu1None_bd1Not.2, hrestNone.2.2⟩
      rw [List.reverse_append, List.append_assoc, lookupUtxo_append, hrestNone.2.1,
          lookupUtxo_append, hsp1Hit]
      cases hlu : lookupUtxo u op with
      | none => rw [hrestNone.1]; rfl
      | some e =>
        simp only [Option.map_some, hnotBd, Bool.false_eq_true, ↓reduceIte]
    · -- Subcase 2b: `op` was NOT spent by `tx` (may have been bound in `tx` and/or spent in `rest`!).
      have hsp1None : lookupUtxo (applyTxWithUndo u pr tx).2.2.1.reverse op = none := by
        rw [hsp1_eq]; exact (lookupUtxo_spentPairs_reverse huniq hres op).2 hspent1
      have hih := ih hnd1 (by rw [← h1fst, ← h1snd]; exact hopNotCr2)
      dsimp only at hih
      rw [lookupUtxo_unbindPools,
          lookupUtxo_removeUtxos_not_mem _ _ (by rw [← h1fst, ← h1snd]; exact hopNotCr2)] at hih
      rw [h1fst, h1snd]
      -- Drop `sp1.reverse` since `lookupUtxo sp1.reverse op = none`.
      have hspDrop :
          lookupUtxo
            (((applyTxWithUndo u pr tx).2.2.1 ++
              (applyTxsWithUndo (applyTx u pr tx).1 (applyTx u pr tx).2 rest).2.2.1).reverse ++
              (applyTxsWithUndo (applyTx u pr tx).1 (applyTx u pr tx).2 rest).1) op =
          lookupUtxo
            ((applyTxsWithUndo (applyTx u pr tx).1 (applyTx u pr tx).2 rest).2.2.1.reverse ++
              (applyTxsWithUndo (applyTx u pr tx).1 (applyTx u pr tx).2 rest).1) op := by
        rw [List.reverse_append, List.append_assoc, lookupUtxo_append, lookupUtxo_append, lookupUtxo_append]
        cases lookupUtxo (applyTxsWithUndo (applyTx u pr tx).1 (applyTx u pr tx).2 rest).2.2.1.reverse op with
        | some e => rfl
        | none => rw [hsp1None]
      rw [hspDrop]
      have hremEq : lookupUtxo (removeUtxos u (tx.inputs.map (·.prevout))) op = lookupUtxo u op :=
        lookupUtxo_removeUtxos_not_mem u _ hspent1
      have hu1_rel :
          (op ∈ (applyTxWithUndo u pr tx).2.2.2.2 →
            ∃ e idx, lookupUtxo u op = some e ∧ e.firstPool = none ∧
              lookupUtxo (applyTx u pr tx).1 op =
                some { e with firstPool := some { poolId := pr.length, epochIndex := idx } }) ∧
          (op ∉ (applyTxWithUndo u pr tx).2.2.2.2 →
            lookupUtxo (applyTx u pr tx).1 op = lookupUtxo u op) := by
        rw [← h1fst]
        rcases h1branch with ⟨hu1, _, hbd1⟩ | ⟨payload, hu1, _, hbd1⟩
        · rw [hu1, hbd1]
          exact ⟨(fun hm => by cases hm), (fun _ => by rw [lookupUtxo_append, hcrNone, hremEq])⟩
        · rw [hu1, hbd1]
          have hndRem := noDupKeys_removeUtxos hnd (tx.inputs.map (·.prevout))
          constructor
          · intro hmem
            have ⟨e, idx, hluRem, hfind, hnone⟩ := (mem_newlyBound_iff hndRem).mp hmem
            rw [hremEq] at hluRem
            refine ⟨e, idx, hluRem, hnone, ?_⟩
            rw [lookupUtxo_append, hcrNone, lookupUtxo_bindFirstPool, hremEq, hluRem]
            simp only [Option.map_some, hfind, hnone]
          · intro hnotMem
            rw [lookupUtxo_append, hcrNone, lookupUtxo_bindFirstPool, hremEq]
            cases hlu : lookupUtxo u op with
            | none => rfl
            | some e =>
              simp only [Option.map_some]
              cases hfind : findCommittedEpochIndex payload.committedEntries op with
              | none => rfl
              | some idx =>
                cases hfp : e.firstPool with
                | some b => rfl
                | none =>
                  exfalso
                  have hmem := (mem_newlyBound_iff hndRem).mpr
                    ⟨e, idx, by rw [hremEq]; exact hlu, hfind, hfp⟩
                  exact hnotMem hmem
      by_cases hbd1 : op ∈ (applyTxWithUndo u pr tx).2.2.2.2
      · -- `op` was newly bound in `tx` (`u` had `e.firstPool = none`).
        have ⟨e, idx, hluU, hnoneU, hluU1⟩ := hu1_rel.1 hbd1
        rw [hluU1] at hih
        have hcont12 : ((applyTxWithUndo u pr tx).2.2.2.2 ++
            (applyTxsWithUndo (applyTx u pr tx).1 (applyTx u pr tx).2 rest).2.2.2.2).contains op = true :=
          list_contains_eq_true_of_mem (List.mem_append_left _ hbd1)
        cases hlu2 : lookupUtxo
            ((applyTxsWithUndo (applyTx u pr tx).1 (applyTx u pr tx).2 rest).2.2.1.reverse ++
              (applyTxsWithUndo (applyTx u pr tx).1 (applyTx u pr tx).2 rest).1) op with
        | none => rw [hlu2] at hih; cases hih
        | some e2 =>
          rw [hlu2] at hih
          simp only [Option.map_some, Option.some.injEq] at hih
          have hout : e2.output = e.output := by
            by_cases hc2 : (applyTxsWithUndo (applyTx u pr tx).1 (applyTx u pr tx).2 rest).2.2.2.2.contains op = true
            · simp only [hc2, ↓reduceIte] at hih
              have h := congrArg UtxoEntry.output hih
              exact h
            · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hih
              have h := congrArg UtxoEntry.output hih
              exact h
          simp only [Option.map_some, hcont12, ↓reduceIte]
          rw [hluU]
          congr 1
          cases e with
          | mk out pid =>
            simp only at hout hnoneU
            subst hnoneU
            simp [hout]
      · -- `op` was NOT bound in `tx`.
        have hu1Eq := hu1_rel.2 hbd1
        rw [hu1Eq] at hih
        have hcontEq : ((applyTxWithUndo u pr tx).2.2.2.2 ++
            (applyTxsWithUndo (applyTx u pr tx).1 (applyTx u pr tx).2 rest).2.2.2.2).contains op =
            (applyTxsWithUndo (applyTx u pr tx).1 (applyTx u pr tx).2 rest).2.2.2.2.contains op := by
          by_cases hbd2 : op ∈ (applyTxsWithUndo (applyTx u pr tx).1 (applyTx u pr tx).2 rest).2.2.2.2
          · rw [list_contains_eq_true_of_mem (List.mem_append_right _ hbd2),
                list_contains_eq_true_of_mem hbd2]
          · rw [list_contains_eq_false_of_not_mem (by simp [hbd1, hbd2]),
                list_contains_eq_false_of_not_mem hbd2]
        rw [hcontEq]
        exact hih

private theorem not_mem_of_lookupUtxo_none {u : UtxoSet} {op : OutPoint}
    (h : lookupUtxo u op = none) : op ∉ u.map Prod.fst := by
  induction u with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [lookupUtxo] at h
    by_cases heq : (k == op) = true
    · simp only [heq, ↓reduceIte] at h; cases h
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      simp only [List.map_cons, List.mem_cons, not_or]
      refine ⟨?_, ih h⟩
      intro hko; subst hko; simp at heq

private theorem noDupKeys_filterMap_spent {u : UtxoSet} {ins : List TxInput}
    (huniq : (ins.map (·.prevout)).Pairwise (· ≠ ·)) :
    NoDupKeys (ins.filterMap fun inp => (lookupUtxo u inp.prevout).map fun e => (inp.prevout, e)) := by
  induction ins with
  | nil => exact List.Pairwise.nil
  | cons inp rest ih =>
    simp only [List.map_cons, List.pairwise_cons] at huniq
    have htail := ih huniq.2
    simp only [List.filterMap_cons]
    cases hlu : lookupUtxo u inp.prevout with
    | none => exact htail
    | some e =>
      simp only [Option.map_some]
      unfold NoDupKeys at htail ⊢
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, htail⟩
      intro k hk
      rcases List.mem_map.mp hk with ⟨⟨op', e'⟩, hmem, rfl⟩
      rcases List.mem_filterMap.mp hmem with ⟨inp', hinp', hmap⟩
      cases hlu' : lookupUtxo u inp'.prevout with
      | none => rw [hlu'] at hmap; cases hmap
      | some e'' =>
        rw [hlu'] at hmap
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
        rcases hmap with ⟨rfl, _⟩
        exact huniq.1 inp'.prevout (List.mem_map.mpr ⟨inp', hinp', rfl⟩)

private theorem mem_spent_filterMap_implies {u : UtxoSet} {ins : List TxInput} {op : OutPoint}
    (h : op ∈ (ins.filterMap fun inp => (lookupUtxo u inp.prevout).map fun e => (inp.prevout, e)).map Prod.fst) :
    op ∈ ins.map (·.prevout) ∧ lookupUtxo u op ≠ none := by
  rcases List.mem_map.mp h with ⟨⟨op', e'⟩, hmem, rfl⟩
  rcases List.mem_filterMap.mp hmem with ⟨inp, hinp, hmap⟩
  cases hlu : lookupUtxo u inp.prevout with
  | none => rw [hlu] at hmap; cases hmap
  | some e'' =>
    rw [hlu] at hmap
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
    rcases hmap with ⟨rfl, _⟩
    exact ⟨List.mem_map.mpr ⟨inp, hinp, rfl⟩, by rw [hlu]; intro hc; cases hc⟩

private theorem lookupUtxo_applyTx_none_of_none_not_created {u : UtxoSet} {pr : List Hash32}
    {tx : Transaction} {op : OutPoint}
    (hnone : lookupUtxo u op = none)
    (hnotCr : op ∉ (createdEntries tx).map Prod.fst) :
    lookupUtxo (applyTx u pr tx).1 op = none := by
  have hcrNone : lookupUtxo (createdEntries tx) op = none := lookupUtxo_none_of_not_mem hnotCr
  have hremNone : lookupUtxo (removeUtxos u (tx.inputs.map (·.prevout))) op = none := by
    by_cases hm : op ∈ tx.inputs.map (·.prevout)
    · exact lookupUtxo_removeUtxos_mem u _ hm
    · rw [lookupUtxo_removeUtxos_not_mem u _ hm, hnone]
  unfold applyTx
  cases hin : tx.inputs with
  | nil => rw [lookupUtxo_append, hcrNone]; simpa [hin] using hremNone
  | cons inp0 rest =>
    simp only
    cases lookupUtxo u inp0.prevout with
    | none => rw [lookupUtxo_append, hcrNone]; simpa [hin] using hremNone
    | some e0 =>
      cases inp0.poolAnchor with
      | none => rw [lookupUtxo_append, hcrNone]; simpa [hin] using hremNone
      | some payload =>
        by_cases hm : e0.output.scriptPubKey.isPoolAnchorMarker = true
        · simp only [hm, ↓reduceIte]
          by_cases hne : (newlyBoundOutpoints (removeUtxos u ((inp0 :: rest).map (·.prevout))) payload.committedEntries).isEmpty = true
          · simp only [hne, ↓reduceIte]
            rw [lookupUtxo_append, hcrNone]; simpa [hin] using hremNone
          · simp only [hne, Bool.false_eq_true, ↓reduceIte]
            rw [lookupUtxo_append, hcrNone, lookupUtxo_bindFirstPool]
            have h := hremNone; rw [hin] at h; rw [h]; rfl
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]
          rw [lookupUtxo_append, hcrNone]; simpa [hin] using hremNone

private theorem lookupUtxo_applyTxs_none_of_none_not_created {u : UtxoSet} {pr : List Hash32}
    {txs : List Transaction} {op : OutPoint}
    (hnone : lookupUtxo u op = none)
    (hnotCr : op ∉ (applyTxsWithUndo u pr txs).2.2.2.1) :
    lookupUtxo (applyTxsWithUndo u pr txs).1 op = none := by
  induction txs generalizing u pr with
  | nil => exact hnone
  | cons tx rest ih =>
    simp only [applyTxsWithUndo] at hnotCr ⊢
    simp only [List.mem_append, not_or] at hnotCr
    have hcases := applyTxWithUndo_cases u pr tx
    have h1fst : (applyTxWithUndo u pr tx).1 = (applyTx u pr tx).1 := congrArg Prod.fst hcases.1
    have h1snd : (applyTxWithUndo u pr tx).2.1 = (applyTx u pr tx).2 := congrArg Prod.snd hcases.1
    have hcr1 : (applyTxWithUndo u pr tx).2.2.2.1 = (createdEntries tx).map Prod.fst := hcases.2.2.1
    rw [hcr1] at hnotCr
    rw [h1fst, h1snd] at hnotCr ⊢
    exact ih (lookupUtxo_applyTx_none_of_none_not_created hnone hnotCr.1) hnotCr.2

private theorem revert_txs_noDupKeys_and_spent_invariants
    {oracle : CryptoOracle} {h : BlockHeight}
    {u : UtxoSet} {pr : List Hash32} {txs : List Transaction} {totalFees : Nat}
    (hnd : NoDupKeys u)
    (hvalid : LegacyValidTxs oracle h u pr txs totalFees) :
    let res := applyTxsWithUndo u pr txs
    NoDupKeys res.1 ∧
    NoDupKeys (removeUtxos res.2.2.1.reverse res.2.2.2.1) ∧
    (∀ op, op ∈ res.2.2.1.map Prod.fst → op ∉ res.2.2.2.1 →
      lookupUtxo u op ≠ none ∧ lookupUtxo res.1 op = none) := by
  induction hvalid with
  | nil =>
    exact ⟨hnd, List.Pairwise.nil, fun _ hm => by cases hm⟩
  | @cons u pr tx rest txFee restFees htx hrest ih =>
    have hcases := applyTxWithUndo_cases u pr tx
    have h1fst : (applyTxWithUndo u pr tx).1 = (applyTx u pr tx).1 := congrArg Prod.fst hcases.1
    have h1snd : (applyTxWithUndo u pr tx).2.1 = (applyTx u pr tx).2 := congrArg Prod.snd hcases.1
    have hsp1Eq : (applyTxWithUndo u pr tx).2.2.1 =
        tx.inputs.filterMap (fun inp => (lookupUtxo u inp.prevout).map fun e => (inp.prevout, e)) :=
      hcases.2.1
    have hcr1Eq : (applyTxWithUndo u pr tx).2.2.2.1 = (createdEntries tx).map Prod.fst :=
      hcases.2.2.1
    have hnd1 : NoDupKeys (applyTx u pr tx).1 := applyTx_preserves_noDupKeys hnd htx.2.2.2.1
    have ⟨hndFinal, hndSp2, hsp2Inv⟩ := ih hnd1
    dsimp only at hndFinal hndSp2 hsp2Inv ⊢
    simp only [applyTxsWithUndo, h1fst, h1snd, hsp1Eq, hcr1Eq]
    refine ⟨hndFinal, ?_, ?_⟩
    · -- NoDupKeys (removeUtxos (spent₁ ++ spent₂).reverse (cr₁ ++ cr₂))
      rw [List.reverse_append, removeUtxos_append]
      have hcomm : ∀ (w : UtxoSet) (a b : List OutPoint), removeUtxos w (a ++ b) = removeUtxos (removeUtxos w a) b := by
        intro w a b
        induction a generalizing w with
        | nil => rfl
        | cons x xs iha => simp only [List.cons_append, removeUtxos]; exact iha _
      have hcommSwap : ∀ (w : UtxoSet) (a b : List OutPoint),
          removeUtxos (removeUtxos w a) b = removeUtxos (removeUtxos w b) a := by
        intro w a b
        induction a generalizing w with
        | nil => rfl
        | cons x xs iha =>
          simp only [removeUtxos]
          rw [iha]
          have h1 : ∀ (z : UtxoSet) (ys : List OutPoint),
              removeUtxo (removeUtxos z ys) x = removeUtxos (removeUtxo z x) ys := by
            intro z ys
            induction ys generalizing z with
            | nil => rfl
            | cons y ys' ihy =>
              simp only [removeUtxos]
              rw [ihy]
              have hxy : ∀ (q : UtxoSet), removeUtxo (removeUtxo q y) x = removeUtxo (removeUtxo q x) y := by
                intro q
                induction q with
                | nil => rfl
                | cons hd tl ihq =>
                  rcases hd with ⟨k, v⟩
                  simp only [removeUtxo]
                  by_cases hy : (k == y) = true <;> by_cases hx : (k == x) = true <;>
                    simp [hy, hx, removeUtxo, ihq]
              rw [hxy]
          rw [← h1]
      have hndLeft : NoDupKeys (removeUtxos (applyTxsWithUndo (applyTx u pr tx).1 (applyTx u pr tx).2 rest).2.2.1.reverse
          ((createdEntries tx).map Prod.fst ++ (applyTxsWithUndo (applyTx u pr tx).1 (applyTx u pr tx).2 rest).2.2.2.1)) := by
        rw [hcomm, hcommSwap]
        exact noDupKeys_removeUtxos hndSp2 _
      have hndRight : NoDupKeys (removeUtxos
          (tx.inputs.filterMap fun inp => (lookupUtxo u inp.prevout).map fun e => (inp.prevout, e)).reverse
          ((createdEntries tx).map Prod.fst ++ (applyTxsWithUndo (applyTx u pr tx).1 (applyTx u pr tx).2 rest).2.2.2.1)) :=
        noDupKeys_removeUtxos (noDupKeys_reverse (noDupKeys_filterMap_spent htx.2.2.1)) _
      apply noDupKeys_append hndLeft hndRight
      intro op hopL
      by_cases hcr : op ∈ (createdEntries tx).map Prod.fst ++
          (applyTxsWithUndo (applyTx u pr tx).1 (applyTx u pr tx).2 rest).2.2.2.1
      · exact lookupUtxo_removeUtxos_mem _ _ hcr
      · rw [lookupUtxo_removeUtxos_not_mem _ _ hcr]
        simp only [List.mem_append, not_or] at hcr
        have hluNotNone : lookupUtxo (removeUtxos (applyTxsWithUndo (applyTx u pr tx).1 (applyTx u pr tx).2 rest).2.2.1.reverse
            ((createdEntries tx).map Prod.fst ++ (applyTxsWithUndo (applyTx u pr tx).1 (applyTx u pr tx).2 rest).2.2.2.1)) op ≠ none := by
          intro hnone
          exact (not_mem_of_lookupUtxo_none hnone) hopL
        rw [lookupUtxo_removeUtxos_not_mem _ _ (by simp [hcr.1, hcr.2])] at hluNotNone
        have hmemRev : op ∈ (applyTxsWithUndo (applyTx u pr tx).1 (applyTx u pr tx).2 rest).2.2.1.reverse.map Prod.fst := by
          by_cases hm : op ∈ (applyTxsWithUndo (applyTx u pr tx).1 (applyTx u pr tx).2 rest).2.2.1.reverse.map Prod.fst
          · exact hm
          · exact absurd (lookupUtxo_none_of_not_mem hm) hluNotNone
        rw [List.map_reverse, List.mem_reverse] at hmemRev
        have ⟨hlu1Ne, _⟩ := hsp2Inv op hmemRev hcr.2
        apply lookupUtxo_none_of_not_mem
        rw [List.map_reverse, List.mem_reverse]
        intro hmemSp1
        have ⟨hinMap, _⟩ := mem_spent_filterMap_implies hmemSp1
        have hlu1None : lookupUtxo (applyTx u pr tx).1 op = none := by
          have hcrNone := lookupUtxo_none_of_not_mem hcr.1
          have hremNone := lookupUtxo_removeUtxos_mem u (tx.inputs.map (·.prevout)) hinMap
          unfold applyTx
          cases hin : tx.inputs with
          | nil => rw [hin] at hinMap; cases hinMap
          | cons inp0 r =>
            simp only
            cases lookupUtxo u inp0.prevout with
            | none => rw [lookupUtxo_append, hcrNone]; rw [hin] at hremNone; exact hremNone
            | some e0 =>
              cases inp0.poolAnchor with
              | none => rw [lookupUtxo_append, hcrNone]; rw [hin] at hremNone; exact hremNone
              | some p =>
                by_cases hm : e0.output.scriptPubKey.isPoolAnchorMarker = true
                · simp only [hm, ↓reduceIte]
                  by_cases hne : (newlyBoundOutpoints (removeUtxos u ((inp0 :: r).map (·.prevout))) p.committedEntries).isEmpty = true
                  · simp only [hne, ↓reduceIte, lookupUtxo_append, hcrNone]
                    rw [hin] at hremNone; exact hremNone
                  · simp only [hne, Bool.false_eq_true, ↓reduceIte, lookupUtxo_append, hcrNone, lookupUtxo_bindFirstPool]
                    rw [hin] at hremNone; rw [hremNone]; rfl
                · simp only [hm, Bool.false_eq_true, ↓reduceIte, lookupUtxo_append, hcrNone]
                  rw [hin] at hremNone; exact hremNone
        exact hlu1Ne hlu1None
    · -- Spent invariants for `tx :: rest`
      intro op hmemSp hnotCr
      simp only [List.map_append, List.mem_append] at hmemSp
      simp only [List.mem_append, not_or] at hnotCr
      rcases hmemSp with hsp1 | hsp2
      · have ⟨hinMap, hluU⟩ := mem_spent_filterMap_implies hsp1
        refine ⟨hluU, ?_⟩
        have hlu1None : lookupUtxo (applyTx u pr tx).1 op = none := by
          have hcrNone := lookupUtxo_none_of_not_mem hnotCr.1
          have hremNone := lookupUtxo_removeUtxos_mem u (tx.inputs.map (·.prevout)) hinMap
          unfold applyTx
          cases hin : tx.inputs with
          | nil => rw [hin] at hinMap; cases hinMap
          | cons inp0 r =>
            simp only
            cases lookupUtxo u inp0.prevout with
            | none => rw [lookupUtxo_append, hcrNone]; rw [hin] at hremNone; exact hremNone
            | some e0 =>
              cases inp0.poolAnchor with
              | none => rw [lookupUtxo_append, hcrNone]; rw [hin] at hremNone; exact hremNone
              | some p =>
                by_cases hm : e0.output.scriptPubKey.isPoolAnchorMarker = true
                · simp only [hm, ↓reduceIte]
                  by_cases hne : (newlyBoundOutpoints (removeUtxos u ((inp0 :: r).map (·.prevout))) p.committedEntries).isEmpty = true
                  · simp only [hne, ↓reduceIte, lookupUtxo_append, hcrNone]
                    rw [hin] at hremNone; exact hremNone
                  · simp only [hne, Bool.false_eq_true, ↓reduceIte, lookupUtxo_append, hcrNone, lookupUtxo_bindFirstPool]
                    rw [hin] at hremNone; rw [hremNone]; rfl
                · simp only [hm, Bool.false_eq_true, ↓reduceIte, lookupUtxo_append, hcrNone]
                  rw [hin] at hremNone; exact hremNone
        exact lookupUtxo_applyTxs_none_of_none_not_created hlu1None hnotCr.2
      · have ⟨hlu1Ne, hlu2None⟩ := hsp2Inv op hsp2 hnotCr.2
        refine ⟨?_, hlu2None⟩
        intro hluUNone
        exact hlu1Ne (lookupUtxo_applyTx_none_of_none_not_created hluUNone hnotCr.1)

/-- **THEOREM 5b (Exact Reorg Undo Inversion — Zero External Freshness Premise!):**
    For ANY valid block `b` applied to a key-unique state `s`, reverting the generated `BlockUndo`
    produces a state **extensionally identical** to `s` (including same-block CPFP, bind-then-spend,
    pool-root truncation, and epoch-snapshot rollback). Block-entry BIP-30 freshness is derived
    directly from `SoftForkValidBlock`! -/
theorem reorg_undo_exact_inversion
    {oracle : CryptoOracle} {s : ChainState} {b : Block}
    (hnd : NoDupKeys s.utxos)
    (hvalid : SoftForkValidBlock oracle s b) :
    let res := applyBlockWithUndo s b
    StateEquiv (revertBlock res.1 res.2) s := by
  have hleg := softfork_implies_legacy hvalid
  rcases hleg with ⟨_, _, hcbFresh, hblockFresh, totalFees, hlegTxs, _⟩
  unfold applyBlockWithUndo revertBlock StateEquiv
  dsimp only
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · -- Pool roots truncated cleanly back to `s.poolRoots`!
    have ⟨extra, hpr⟩ :=
      applyTxsWithUndo_poolRoots_prefix (createdEntries b.coinbase ++ s.utxos) s.poolRoots b.txs
    rw [hpr]
    exact List.take_left
  · -- Epoch roots truncated cleanly back to `s.epochRoots` (including when block opened a new epoch)!
    by_cases he : shouldOpenEpoch s.params b.height = true
    · simp only [he, ↓reduceIte]; exact List.take_left
    · simp only [he, Bool.false_eq_true, ↓reduceIte]; exact List.take_length
  · -- UTXO lookup equivalence for every `op : OutPoint`!
    intro op
    by_cases hcr : op ∈ (createdEntries b.coinbase).map Prod.fst ++
        (applyTxsWithUndo (createdEntries b.coinbase ++ s.utxos) s.poolRoots b.txs).2.2.2.1
    · -- Created by coinbase or `b.txs` (including same-block CPFP outputs!): purged to `none`.
      rw [lookupUtxo_unbindPools, lookupUtxo_removeUtxos_mem _ _ hcr]
      symm
      exact hblockFresh op hcr
    · -- Pre-existing or absent outpoint not created in `b`: exact inversion!
      simp only [List.mem_append, not_or] at hcr
      have hnotCb : op ∉ (createdEntries b.coinbase).map Prod.fst := hcr.1
      have hnotCr : op ∉ (applyTxsWithUndo (createdEntries b.coinbase ++ s.utxos) s.poolRoots b.txs).2.2.2.1 :=
        hcr.2
      have hndCb : NoDupKeys (createdEntries b.coinbase ++ s.utxos) :=
        noDupKeys_append hcbFresh.1 hnd hcbFresh.2
      have hrev := revert_txs_lookup_not_created (op := op) hndCb hlegTxs hnotCr
      dsimp only at hrev
      rw [lookupUtxo_unbindPools,
          lookupUtxo_removeUtxos_not_mem _ _ (by simp [hnotCb, hnotCr])]
      rw [lookupUtxo_unbindPools, lookupUtxo_removeUtxos_not_mem _ _ hnotCr] at hrev
      rw [hrev, lookupUtxo_append, lookupUtxo_none_of_not_mem hnotCb]

/-- **THEOREM 5b-ii (Reverted State Preserves `NoDupKeys` — Closing R2-H9!):**
    Reverting any valid block applied to a key-unique state `s` ALWAYS yields a key-unique UTXO
    list `NoDupKeys (revertBlock res.1 res.2).utxos`, enabling both iterated multi-block reorg
    induction AND direct clean-supply rollback preservation! -/
theorem reorg_undo_preserves_noDupKeys
    {oracle : CryptoOracle} {s : ChainState} {b : Block}
    (hnd : NoDupKeys s.utxos)
    (hvalid : SoftForkValidBlock oracle s b) :
    let res := applyBlockWithUndo s b
    NoDupKeys (revertBlock res.1 res.2).utxos := by
  have hleg := softfork_implies_legacy hvalid
  rcases hleg with ⟨_, _, hcbFresh, _, totalFees, hlegTxs, _⟩
  have hndCb : NoDupKeys (createdEntries b.coinbase ++ s.utxos) :=
    noDupKeys_append hcbFresh.1 hnd hcbFresh.2
  have ⟨hndFinal, hndSpent, hspentInv⟩ := revert_txs_noDupKeys_and_spent_invariants hndCb hlegTxs
  unfold applyBlockWithUndo revertBlock
  dsimp only
  apply noDupKeys_unbindPools
  rw [removeUtxos_append]
  have hcomm : ∀ (w : UtxoSet) (a b : List OutPoint),
      removeUtxos w (a ++ b) = removeUtxos (removeUtxos w a) b := by
    intro w a b
    induction a generalizing w with
    | nil => rfl
    | cons x xs iha => simp only [List.cons_append, removeUtxos]; exact iha _
  have hcommSwap : ∀ (w : UtxoSet) (a b : List OutPoint),
      removeUtxos (removeUtxos w a) b = removeUtxos (removeUtxos w b) a := by
    intro w a b
    induction a generalizing w with
    | nil => rfl
    | cons x xs iha =>
      simp only [removeUtxos]
      rw [iha]
      have h1 : ∀ (z : UtxoSet) (ys : List OutPoint),
          removeUtxo (removeUtxos z ys) x = removeUtxos (removeUtxo z x) ys := by
        intro z ys
        induction ys generalizing z with
        | nil => rfl
        | cons y ys' ihy =>
          simp only [removeUtxos]
          rw [ihy]
          have hxy : ∀ (q : UtxoSet), removeUtxo (removeUtxo q y) x = removeUtxo (removeUtxo q x) y := by
            intro q
            induction q with
            | nil => rfl
            | cons hd tl ihq =>
              rcases hd with ⟨k, v⟩
              simp only [removeUtxo]
              by_cases hy : (k == y) = true <;> by_cases hx : (k == x) = true <;>
                simp [hy, hx, removeUtxo, ihq]
          rw [hxy]
      rw [← h1]
  have hndLeft : NoDupKeys (removeUtxos
      (applyTxsWithUndo (createdEntries b.coinbase ++ s.utxos) s.poolRoots b.txs).2.2.1.reverse
      ((createdEntries b.coinbase).map Prod.fst ++
        (applyTxsWithUndo (createdEntries b.coinbase ++ s.utxos) s.poolRoots b.txs).2.2.2.1)) := by
    rw [hcomm, hcommSwap]
    exact noDupKeys_removeUtxos hndSpent _
  have hndRight : NoDupKeys (removeUtxos
      (applyTxsWithUndo (createdEntries b.coinbase ++ s.utxos) s.poolRoots b.txs).1
      ((createdEntries b.coinbase).map Prod.fst ++
        (applyTxsWithUndo (createdEntries b.coinbase ++ s.utxos) s.poolRoots b.txs).2.2.2.1)) :=
    noDupKeys_removeUtxos hndFinal _
  apply noDupKeys_append hndLeft hndRight
  intro op hopL
  by_cases hcr : op ∈ (createdEntries b.coinbase).map Prod.fst ++
      (applyTxsWithUndo (createdEntries b.coinbase ++ s.utxos) s.poolRoots b.txs).2.2.2.1
  · exact lookupUtxo_removeUtxos_mem _ _ hcr
  · rw [lookupUtxo_removeUtxos_not_mem _ _ hcr]
    simp only [List.mem_append, not_or] at hcr
    have hluL : lookupUtxo (removeUtxos
        (applyTxsWithUndo (createdEntries b.coinbase ++ s.utxos) s.poolRoots b.txs).2.2.1.reverse
        ((createdEntries b.coinbase).map Prod.fst ++
          (applyTxsWithUndo (createdEntries b.coinbase ++ s.utxos) s.poolRoots b.txs).2.2.2.1)) op ≠ none := by
      intro hn; exact (not_mem_of_lookupUtxo_none hn) hopL
    rw [lookupUtxo_removeUtxos_not_mem _ _ (by simp [hcr.1, hcr.2])] at hluL
    have hmemSp : op ∈ (applyTxsWithUndo (createdEntries b.coinbase ++ s.utxos) s.poolRoots b.txs).2.2.1.map Prod.fst := by
      have hmRev : op ∈ (applyTxsWithUndo (createdEntries b.coinbase ++ s.utxos) s.poolRoots b.txs).2.2.1.reverse.map Prod.fst := by
        by_cases hm : op ∈ (applyTxsWithUndo (createdEntries b.coinbase ++ s.utxos) s.poolRoots b.txs).2.2.1.reverse.map Prod.fst
        · exact hm
        · exact absurd (lookupUtxo_none_of_not_mem hm) hluL
      rwa [List.map_reverse, List.mem_reverse] at hmRev
    exact (hspentInv op hmemSp hcr.2).2

/-- **THEOREM 5b-iii (Direct Reorg Clean-Supply Rollback Corollary — Closing R2-H9!):**
    Composes `reorg_undo_exact_inversion`, `reorg_undo_preserves_noDupKeys`, and
    `cleanEligibleSupply_eq_of_lookup_equiv`: rolling back ANY valid block restores the exact
    pre-block `cleanEligibleSupply` with ZERO external freshness or uniqueness premises! -/
theorem reorg_undo_preserves_clean_supply
    {oracle : CryptoOracle} {s : ChainState} {b : Block}
    (hnd : NoDupKeys s.utxos)
    (hvalid : SoftForkValidBlock oracle s b) :
    let res := applyBlockWithUndo s b
    cleanEligibleSupply (revertBlock res.1 res.2).utxos = cleanEligibleSupply s.utxos :=
  cleanEligibleSupply_eq_of_lookup_equiv
    (reorg_undo_preserves_noDupKeys hnd hvalid)
    hnd
    (reorg_undo_exact_inversion hnd hvalid).2.2.2.2

end QuantumPortal

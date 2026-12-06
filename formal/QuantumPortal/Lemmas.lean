import QuantumPortal.Types
import QuantumPortal.Semantics

/-!
# Quantum Portal Formal Verification — Core UTXO, Supply, and Lookup Lemmas

Self-contained structural lemmas over `UtxoSet`, `NoDupKeys`, `removeUtxos`, `bindFirstPool`,
`unbindPools`, and `cleanEligibleSupply` with zero external dependencies (pure Lean 4 core).
-/

namespace QuantumPortal

-- ============================================================================
-- 1. Lookup & Key-Uniqueness Lemmas
-- ============================================================================

theorem lookupUtxo_none_of_not_mem {u : UtxoSet} {op : OutPoint}
    (h : op ∉ u.map Prod.fst) : lookupUtxo u op = none := by
  induction u with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [lookupUtxo]
    have hne : (k == op) = false := beq_false_of_ne (Ne.symm h.1)
    rw [hne]
    exact ih h.2

theorem lookupUtxo_some_mem {u : UtxoSet} {op : OutPoint} {e : UtxoEntry}
    (h : lookupUtxo u op = some e) : op ∈ u.map Prod.fst := by
  induction u with
  | nil => simp [lookupUtxo] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [lookupUtxo] at h
    by_cases hke : k = op
    · subst hke; simp
    · have hne : (k == op) = false := beq_false_of_ne hke
      rw [hne] at h
      exact List.mem_cons_of_mem k (ih h)

theorem lookupUtxo_append (u₁ u₂ : UtxoSet) (op : OutPoint) :
    lookupUtxo (u₁ ++ u₂) op =
      match lookupUtxo u₁ op with
      | some e => some e
      | none => lookupUtxo u₂ op := by
  induction u₁ with
  | nil => simp [lookupUtxo]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.cons_append, lookupUtxo]
    by_cases hke : k = op
    · subst hke; simp
    · have hne : (k == op) = false := beq_false_of_ne hke
      simp [hne, ih]

theorem lookupUtxo_append_left {u₁ u₂ : UtxoSet} {op : OutPoint} {e : UtxoEntry}
    (h : lookupUtxo u₁ op = some e) : lookupUtxo (u₁ ++ u₂) op = some e := by
  rw [lookupUtxo_append, h]

theorem lookupUtxo_append_right {u₁ u₂ : UtxoSet} {op : OutPoint}
    (h : lookupUtxo u₁ op = none) : lookupUtxo (u₁ ++ u₂) op = lookupUtxo u₂ op := by
  rw [lookupUtxo_append, h]

theorem lookupUtxo_removeUtxo_self (u : UtxoSet) (op : OutPoint) :
    lookupUtxo (removeUtxo u op) op = none := by
  induction u with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [removeUtxo]
    by_cases hke : k = op
    · subst hke; simp [ih]
    · have hbeq : (k == op) = false := beq_false_of_ne hke
      simp [hbeq, lookupUtxo, ih]

theorem lookupUtxo_removeUtxo_ne (u : UtxoSet) {op₁ op₂ : OutPoint} (hne : op₁ ≠ op₂) :
    lookupUtxo (removeUtxo u op₁) op₂ = lookupUtxo u op₂ := by
  induction u with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [removeUtxo]
    by_cases hk1 : k = op₁
    · subst hk1
      have hbeq2 : (k == op₂) = false := beq_false_of_ne hne
      simp [lookupUtxo, hbeq2, ih]
    · have hbeq1 : (k == op₁) = false := beq_false_of_ne hk1
      simp only [hbeq1, Bool.false_eq_true, ↓reduceIte, lookupUtxo]
      by_cases hk2 : k = op₂
      · subst hk2; simp
      · have hbeq2 : (k == op₂) = false := beq_false_of_ne hk2
        simp [hbeq2, ih]

theorem lookupUtxo_removeUtxos_mem (u : UtxoSet) (ops : List OutPoint) {op : OutPoint}
    (h : op ∈ ops) : lookupUtxo (removeUtxos u ops) op = none := by
  induction ops generalizing u with
  | nil => cases h
  | cons hd tl ih =>
    simp only [removeUtxos]
    simp only [List.mem_cons] at h
    rcases h with rfl | htl
    · clear ih
      have hnone : lookupUtxo (removeUtxo u op) op = none := lookupUtxo_removeUtxo_self u op
      generalize removeUtxo u op = u' at hnone ⊢
      induction tl generalizing u' with
      | nil => exact hnone
      | cons x xs ihx =>
        simp only [removeUtxos]
        apply ihx
        by_cases hx : x = op
        · subst hx; exact lookupUtxo_removeUtxo_self u' x
        · rw [lookupUtxo_removeUtxo_ne u' hx, hnone]
    · exact ih (removeUtxo u hd) htl

theorem lookupUtxo_removeUtxos_not_mem (u : UtxoSet) (ops : List OutPoint) {op : OutPoint}
    (h : op ∉ ops) : lookupUtxo (removeUtxos u ops) op = lookupUtxo u op := by
  induction ops generalizing u with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [removeUtxos]
    rw [ih (removeUtxo u hd) h.2]
    exact lookupUtxo_removeUtxo_ne u (Ne.symm h.1)

theorem mem_keys_removeUtxo_imp {u : UtxoSet} {op k : OutPoint}
    (h : k ∈ (removeUtxo u op).map Prod.fst) : k ∈ u.map Prod.fst ∧ k ≠ op := by
  induction u with
  | nil => simp [removeUtxo] at h
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [removeUtxo] at h
    by_cases ha : a = op
    · subst ha
      simp only [beq_self_eq_true, ↓reduceIte] at h
      have ⟨hm, hne⟩ := ih h
      exact ⟨List.mem_cons_of_mem a hm, hne⟩
    · have hbeq : (a == op) = false := beq_false_of_ne ha
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.mem_cons] at h
      rcases h with rfl | htl
      · exact ⟨List.mem_cons_self .., ha⟩
      · have ⟨hm, hne⟩ := ih htl
        exact ⟨List.mem_cons_of_mem a hm, hne⟩

theorem noDupKeys_removeUtxo {u : UtxoSet} (h : NoDupKeys u) (op : OutPoint) :
    NoDupKeys (removeUtxo u op) := by
  induction u with
  | nil => exact List.Pairwise.nil
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    unfold NoDupKeys at h ⊢
    simp only [List.map_cons, List.pairwise_cons] at h
    simp only [removeUtxo]
    by_cases ha : a = op
    · subst ha
      simp only [beq_self_eq_true, ↓reduceIte]
      exact ih h.2
    · have hbeq : (a == op) = false := beq_false_of_ne ha
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.pairwise_cons]
      refine ⟨?_, ih h.2⟩
      intro k hk
      exact h.1 k (mem_keys_removeUtxo_imp hk).1

theorem noDupKeys_removeUtxos {u : UtxoSet} (h : NoDupKeys u) (ops : List OutPoint) :
    NoDupKeys (removeUtxos u ops) := by
  induction ops generalizing u with
  | nil => exact h
  | cons hd tl ih =>
    simp only [removeUtxos]
    exact ih (noDupKeys_removeUtxo h hd)

theorem keys_bindFirstPool (u : UtxoSet) (entries : List (OutPoint × Nat)) (pid : PoolId) :
    (bindFirstPool u entries pid).map Prod.fst = u.map Prod.fst := by
  induction u with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [bindFirstPool, List.map_cons, ih]

theorem noDupKeys_bindFirstPool {u : UtxoSet} (h : NoDupKeys u)
    (entries : List (OutPoint × Nat)) (pid : PoolId) :
    NoDupKeys (bindFirstPool u entries pid) := by
  unfold NoDupKeys at h ⊢
  rw [keys_bindFirstPool]
  exact h

theorem keys_unbindPools (u : UtxoSet) (ops : List OutPoint) :
    (unbindPools u ops).map Prod.fst = u.map Prod.fst := by
  induction u with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [unbindPools, List.map_cons, ih]

theorem noDupKeys_unbindPools {u : UtxoSet} (h : NoDupKeys u) (ops : List OutPoint) :
    NoDupKeys (unbindPools u ops) := by
  unfold NoDupKeys at h ⊢
  rw [keys_unbindPools]
  exact h

theorem noDupKeys_append {u₁ u₂ : UtxoSet}
    (h₁ : NoDupKeys u₁) (h₂ : NoDupKeys u₂)
    (hdisj : ∀ op, op ∈ u₁.map Prod.fst → lookupUtxo u₂ op = none) :
    NoDupKeys (u₁ ++ u₂) := by
  induction u₁ with
  | nil => simpa using h₂
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    unfold NoDupKeys at h₁ ⊢
    simp only [List.cons_append, List.map_cons, List.pairwise_cons] at h₁ ⊢
    refine ⟨?_, ih h₁.2 (fun op hop => hdisj op (List.mem_cons_of_mem k hop))⟩
    intro x hx
    simp only [List.map_append, List.mem_append] at hx
    rcases hx with hxtl | hxu2
    · exact h₁.1 x hxtl
    · intro hkx
      subst hkx
      have hnone := hdisj k (List.mem_cons_self ..)
      have hsome : ∃ e, lookupUtxo u₂ k = some e := by
        clear hnone h₁ h₂ ih hdisj
        induction u₂ with
        | nil => simp at hxu2
        | cons p ps ih2 =>
          rcases p with ⟨a, b⟩
          simp only [List.map_cons, List.mem_cons] at hxu2
          simp only [lookupUtxo]
          by_cases hak : a = k
          · subst hak; exact ⟨b, by simp⟩
          · have hbeq : (a == k) = false := beq_false_of_ne hak
            rw [hbeq]
            rcases hxu2 with hEq | hTail
            · exact absurd hEq.symm hak
            · exact ih2 hTail
      rcases hsome with ⟨e, he⟩
      rw [hnone] at he
      cases he

theorem findCommittedEpochIndex_none_of_not_mem
    {entries : List (OutPoint × Nat)} {op : OutPoint}
    (hnot : ∀ p ∈ entries, p.1 ≠ op) :
    findCommittedEpochIndex entries op = none := by
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, idx⟩
    simp only [findCommittedEpochIndex]
    have hne : k ≠ op := hnot (k, idx) (List.mem_cons_self ..)
    have hbeq : (k == op) = false := beq_false_of_ne hne
    rw [hbeq]
    exact ih (fun p hp => hnot p (List.mem_cons_of_mem _ hp))

theorem findCommittedEpochIndex_some_mem
    {entries : List (OutPoint × Nat)} {op : OutPoint} {idx : Nat}
    (h : findCommittedEpochIndex entries op = some idx) :
    (op, idx) ∈ entries := by
  induction entries with
  | nil => simp [findCommittedEpochIndex] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, i⟩
    simp only [findCommittedEpochIndex] at h
    by_cases hko : k = op
    · subst hko
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self ..
    · have hbeq : (k == op) = false := beq_false_of_ne hko
      rw [hbeq] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem lookupUtxo_bindFirstPool (u : UtxoSet) (entries : List (OutPoint × Nat))
    (pid : PoolId) (op : OutPoint) :
    lookupUtxo (bindFirstPool u entries pid) op =
      (lookupUtxo u op).map fun e =>
        match findCommittedEpochIndex entries op, e.firstPool with
        | some idx, none => { e with firstPool := some { poolId := pid, epochIndex := idx } }
        | _, _ => e := by
  induction u with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [bindFirstPool, lookupUtxo]
    by_cases hke : k = op
    · subst hke; simp only [beq_self_eq_true, ↓reduceIte, Option.map_some]; rfl
    · have hbeq : (k == op) = false := beq_false_of_ne hke
      simp [hbeq, ih]

theorem lookupUtxo_unbindPools (u : UtxoSet) (ops : List OutPoint) (op : OutPoint) :
    lookupUtxo (unbindPools u ops) op =
      (lookupUtxo u op).map fun e =>
        if ops.contains op then { e with firstPool := none } else e := by
  induction u with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [unbindPools, lookupUtxo]
    by_cases hke : k = op
    · subst hke; simp only [beq_self_eq_true, ↓reduceIte, Option.map_some]
    · have hbeq : (k == op) = false := beq_false_of_ne hke
      simp [hbeq, ih]

-- ============================================================================
-- 2. Supply Conservation Lemmas
-- ============================================================================

theorem cleanEligibleSupply_append (u₁ u₂ : UtxoSet) :
    cleanEligibleSupply (u₁ ++ u₂) = cleanEligibleSupply u₁ + cleanEligibleSupply u₂ := by
  simp [cleanEligibleSupply, List.map_append, List.sum_append]

theorem cleanEligibleSupply_removeUtxo {u : UtxoSet} {op : OutPoint} {e : UtxoEntry}
    (hnd : NoDupKeys u) (hl : lookupUtxo u op = some e) :
    cleanEligibleSupply u = e.cleanEligibleValue + cleanEligibleSupply (removeUtxo u op) := by
  induction u with
  | nil => simp [lookupUtxo] at hl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    unfold NoDupKeys at hnd
    simp only [List.map_cons, List.pairwise_cons] at hnd
    simp only [lookupUtxo] at hl
    by_cases hke : k = op
    · subst hke
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hl
      subst hl
      have hnotmem : k ∉ tl.map Prod.fst := fun hm => hnd.1 k hm rfl
      have hfilt : removeUtxo tl k = tl := by
        clear ih hnd
        induction tl with
        | nil => rfl
        | cons p ps ihp =>
          rcases p with ⟨a, b⟩
          simp only [List.map_cons, List.mem_cons, not_or] at hnotmem
          have hbeq : (a == k) = false := beq_false_of_ne (Ne.symm hnotmem.1)
          simp [removeUtxo, hbeq, ihp hnotmem.2]
      simp [cleanEligibleSupply, removeUtxo, hfilt]
    · have hbeq : (k == op) = false := beq_false_of_ne hke
      rw [hbeq] at hl
      have ihtl := ih hnd.2 hl
      simp only [cleanEligibleSupply, removeUtxo, hbeq, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons] at ihtl ⊢
      rw [ihtl]
      exact Nat.add_left_comm ..

theorem resolveInputs_cons {u : UtxoSet} {inp : TxInput} {rest : List TxInput}
    {entries : List UtxoEntry}
    (h : resolveInputs u (inp :: rest) = some entries) :
    ∃ e restE,
      entries = e :: restE ∧
      lookupUtxo u inp.prevout = some e ∧
      resolveInputs u rest = some restE := by
  simp only [resolveInputs] at h
  cases h1 : lookupUtxo u inp.prevout with
  | none => simp [h1] at h
  | some e =>
    cases h2 : resolveInputs u rest with
    | none => simp [h1, h2] at h
    | some restE =>
      simp only [h1, h2, Option.some.injEq] at h
      exact ⟨e, restE, h.symm, rfl, rfl⟩

theorem resolveInputs_removeUtxo_of_not_mem {u : UtxoSet} {op : OutPoint} {ins : List TxInput}
    (hnot : ∀ inp ∈ ins, inp.prevout ≠ op) :
    resolveInputs (removeUtxo u op) ins = resolveInputs u ins := by
  induction ins with
  | nil => rfl
  | cons hd tl ih =>
    simp only [resolveInputs]
    have hne : op ≠ hd.prevout := Ne.symm (hnot hd (List.mem_cons_self ..))
    rw [lookupUtxo_removeUtxo_ne u hne]
    rw [ih (fun i hi => hnot i (List.mem_cons_of_mem hd hi))]

theorem cleanEligibleSupply_removeUtxos {u : UtxoSet} {ins : List TxInput} {entries : List UtxoEntry}
    (hnd : NoDupKeys u)
    (huniq : (ins.map (·.prevout)).Pairwise (· ≠ ·))
    (hres : resolveInputs u ins = some entries) :
    cleanEligibleSupply u =
      sumEntryCleanValues entries + cleanEligibleSupply (removeUtxos u (ins.map (·.prevout))) := by
  induction ins generalizing u entries with
  | nil =>
    simp only [resolveInputs, Option.some.injEq] at hres
    subst hres
    simp [sumEntryCleanValues, removeUtxos]
  | cons hd tl ih =>
    rcases resolveInputs_cons hres with ⟨e, restE, rfl, hhd, htl⟩
    simp only [List.map_cons, List.pairwise_cons] at huniq
    have hstep := cleanEligibleSupply_removeUtxo hnd hhd
    have hnot : ∀ inp ∈ tl, inp.prevout ≠ hd.prevout := by
      intro inp hinp heq
      have hmem : inp.prevout ∈ tl.map (·.prevout) := List.mem_map.mpr ⟨inp, hinp, rfl⟩
      exact huniq.1 inp.prevout hmem heq.symm
    have hres' : resolveInputs (removeUtxo u hd.prevout) tl = some restE := by
      rw [resolveInputs_removeUtxo_of_not_mem hnot]
      exact htl
    have ihtl := ih (noDupKeys_removeUtxo hnd hd.prevout) huniq.2 hres'
    simp only [sumEntryCleanValues, List.map_cons, List.sum_cons, removeUtxos] at ihtl ⊢
    rw [hstep, ihtl]
    exact (Nat.add_assoc ..).symm

private theorem createdEntries_clean_aux (txid : Hash32) (outs : List TxOutput) (startIdx : Nat) :
    cleanEligibleSupply
      ((Transaction.createdUtxoPairsFrom txid outs startIdx).map fun (op, out) =>
        (op, ({ output := out, firstPool := none } : UtxoEntry))) =
    (outs.map fun o => if o.scriptPubKey.isCleanPq then o.value else 0).sum := by
  induction outs generalizing startIdx with
  | nil => rfl
  | cons o os ih =>
    rcases o with ⟨val, spk⟩
    cases spk with
    | opReturn payload =>
      have htail := ih (startIdx + 1)
      simp only [Transaction.createdUtxoPairsFrom, ScriptPubKey.isUnspendable, ↓reduceIte]
      rw [htail]
      simp only [List.map_cons, List.sum_cons]
      change _ = 0 + _
      exact (Nat.zero_add _).symm
    | opReturnQprt commit =>
      have htail := ih (startIdx + 1)
      simp only [Transaction.createdUtxoPairsFrom, ScriptPubKey.isUnspendable, ↓reduceIte]
      rw [htail]
      simp only [List.map_cons, List.sum_cons]
      change _ = 0 + _
      exact (Nat.zero_add _).symm
    | _ =>
      have htail := ih (startIdx + 1)
      change cleanEligibleSupply
          (({ txid := txid, vout := startIdx }, { output := { value := val, scriptPubKey := _ }, firstPool := none }) ::
            ((Transaction.createdUtxoPairsFrom txid os (startIdx + 1)).map fun (op, out) =>
              (op, ({ output := out, firstPool := none } : UtxoEntry)))) =
        (if ({ value := val, scriptPubKey := _ } : TxOutput).scriptPubKey.isCleanPq then val else 0) +
          (os.map fun o => if o.scriptPubKey.isCleanPq then o.value else 0).sum
      rw [cleanEligibleSupply, List.map_cons, List.sum_cons]
      change _ + cleanEligibleSupply _ = _
      rw [htail]
      rfl

/-- Exact identity: newly created spendable entries contribute `tx.sumCleanOutputs` to clean supply. -/
theorem cleanEligibleSupply_createdEntries (tx : Transaction) :
    cleanEligibleSupply (createdEntries tx) = tx.sumCleanOutputs :=
  createdEntries_clean_aux tx.txid tx.outputs 0

theorem sumCleanOutputs_le_sumOutputs (tx : Transaction) :
    tx.sumCleanOutputs ≤ tx.sumOutputs := by
  unfold Transaction.sumCleanOutputs Transaction.sumOutputs
  generalize tx.outputs = outs
  induction outs with
  | nil => simp
  | cons o os ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases hc : o.scriptPubKey.isCleanPq = true
    · simp only [hc, ↓reduceIte]; exact Nat.add_le_add_left ih o.value
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact Nat.add_le_add (Nat.zero_le o.value) ih

theorem applyTx_preserves_noDupKeys {u : UtxoSet} {pr : List Hash32} {tx : Transaction}
    (hnd : NoDupKeys u) (hfresh : FreshOutputs u tx) :
    NoDupKeys (applyTx u pr tx).1 := by
  unfold applyTx
  have hrem : NoDupKeys (removeUtxos u (tx.inputs.map (·.prevout))) :=
    noDupKeys_removeUtxos hnd _
  have hdisjRem : ∀ op, op ∈ (createdEntries tx).map Prod.fst →
      lookupUtxo (removeUtxos u (tx.inputs.map (·.prevout))) op = none := by
    intro op hop
    by_cases hm : op ∈ tx.inputs.map (·.prevout)
    · exact lookupUtxo_removeUtxos_mem u _ hm
    · rw [lookupUtxo_removeUtxos_not_mem u _ hm]
      exact hfresh.2 op hop
  cases h_in : tx.inputs with
  | nil =>
    rw [h_in] at hrem hdisjRem
    exact noDupKeys_append hfresh.1 hrem hdisjRem
  | cons inp0 rest =>
    rw [h_in] at hrem hdisjRem
    simp only
    cases hlu : lookupUtxo u inp0.prevout with
    | none =>
      exact noDupKeys_append hfresh.1 hrem hdisjRem
    | some e0 =>
      cases hpa : inp0.poolAnchor with
      | none =>
        exact noDupKeys_append hfresh.1 hrem hdisjRem
      | some payload =>
        by_cases hm : e0.output.scriptPubKey.isPoolAnchorMarker = true
        · simp only [hm, ↓reduceIte]
          by_cases hne : (newlyBoundOutpoints (removeUtxos u ((inp0 :: rest).map (·.prevout))) payload.committedEntries).isEmpty = true
          · simp only [hne, ↓reduceIte]
            exact noDupKeys_append hfresh.1 hrem hdisjRem
          · simp only [hne, Bool.false_eq_true, ↓reduceIte]
            apply noDupKeys_append hfresh.1 (noDupKeys_bindFirstPool hrem _ _)
            intro op hop
            rw [lookupUtxo_bindFirstPool, hdisjRem op hop]
            rfl
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]
          exact noDupKeys_append hfresh.1 hrem hdisjRem

theorem resolveInputs_length {u : UtxoSet} {ins : List TxInput} {entries : List UtxoEntry}
    (h : resolveInputs u ins = some entries) : entries.length = ins.length := by
  induction ins generalizing entries with
  | nil =>
    simp only [resolveInputs, Option.some.injEq] at h
    subst h; rfl
  | cons hd tl ih =>
    rcases resolveInputs_cons h with ⟨e, restE, rfl, _, htl⟩
    simp [ih htl]

theorem resolveInputs_getElem? {u : UtxoSet} {ins : List TxInput} {entries : List UtxoEntry}
    (h : resolveInputs u ins = some entries) {idx : Nat} {inp : TxInput}
    (hi : ins[idx]? = some inp) :
    ∃ e, entries[idx]? = some e ∧ lookupUtxo u inp.prevout = some e := by
  induction ins generalizing entries idx with
  | nil => simp at hi
  | cons hd tl ih =>
    rcases resolveInputs_cons h with ⟨e, restE, rfl, hhd, htl⟩
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi ⊢
      subst hi
      exact ⟨e, rfl, hhd⟩
    | succ n =>
      simp only [List.getElem?_cons_succ] at hi ⊢
      exact ih htl hi

theorem resolveInputs_mem {u : UtxoSet} {ins : List TxInput} {entries : List UtxoEntry}
    (h : resolveInputs u ins = some entries) {e : UtxoEntry} (he : e ∈ entries) :
    ∃ inp ∈ ins, lookupUtxo u inp.prevout = some e := by
  induction ins generalizing entries with
  | nil =>
    simp only [resolveInputs, Option.some.injEq] at h
    subst h; cases he
  | cons hd tl ih =>
    rcases resolveInputs_cons h with ⟨e0, restE, rfl, hhd, htl⟩
    simp only [List.mem_cons] at he
    rcases he with rfl | hrest
    · exact ⟨hd, List.mem_cons_self .., hhd⟩
    · rcases ih htl hrest with ⟨inp, hinp, hlu⟩
      exact ⟨inp, List.mem_cons_of_mem hd hinp, hlu⟩

theorem applyTx_post_cutoff_no_pool {oracle : CryptoOracle} {params : ChainParams}
    {h : BlockHeight} {epochRoots poolRoots : List Hash32} {portalProofs : List PortalProofEntry}
    {u : UtxoSet} {tx : Transaction} {lf pf : Satoshis}
    (hgt : h > params.hCut)
    (hvalid : SoftForkValidTx oracle params h epochRoots poolRoots portalProofs u tx lf pf) :
    isPoolAnchorTx u tx = false ∧
    applyTx u poolRoots tx = (createdEntries tx ++ removeUtxos u (tx.inputs.map (·.prevout)), poolRoots) := by
  have hnotle : ¬ (h ≤ params.hCut) := Nat.not_le.mpr hgt
  have hsf := hvalid.2
  simp only [hnotle, ↓reduceIte] at hsf
  have hnotpool : isPoolAnchorTx u tx = false := hsf.1
  refine ⟨hnotpool, ?_⟩
  unfold applyTx
  cases hin : tx.inputs with
  | nil => rfl
  | cons inp0 rest =>
    simp only
    cases hlu : lookupUtxo u inp0.prevout with
    | none => rfl
    | some e0 =>
      cases hpa0 : inp0.poolAnchor with
      | none => rfl
      | some payload =>
        exfalso
        unfold isPoolAnchorTx at hnotpool
        rw [hin] at hnotpool
        simp [hpa0] at hnotpool

/-- Exact supply preservation under extensional lookup equivalence for key-unique UTXO sets
    (closing audit finding T3-L2: `StateEquiv` preserves `cleanEligibleSupply` on well-formed states). -/
theorem cleanEligibleSupply_eq_of_lookup_equiv {u₁ u₂ : UtxoSet}
    (hnd₁ : NoDupKeys u₁) (hnd₂ : NoDupKeys u₂)
    (heq : ∀ op, lookupUtxo u₁ op = lookupUtxo u₂ op) :
    cleanEligibleSupply u₁ = cleanEligibleSupply u₂ := by
  induction u₁ generalizing u₂ with
  | nil =>
    have hu2nil : u₂ = [] := by
      cases u₂ with
      | nil => rfl
      | cons hd tl =>
        rcases hd with ⟨k, v⟩
        have h := heq k
        simp [lookupUtxo] at h
    subst hu2nil
    rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    unfold NoDupKeys at hnd₁
    simp only [List.map_cons, List.pairwise_cons] at hnd₁
    have hnotMemTl : k ∉ tl.map Prod.fst := fun hm => hnd₁.1 k hm rfl
    have hlu2 : lookupUtxo u₂ k = some v := by
      have h := heq k
      simp only [lookupUtxo, beq_self_eq_true, ↓reduceIte] at h
      exact h.symm
    have hrem2 := cleanEligibleSupply_removeUtxo hnd₂ hlu2
    have hnd2' := noDupKeys_removeUtxo hnd₂ k
    have heq' : ∀ op, lookupUtxo tl op = lookupUtxo (removeUtxo u₂ k) op := by
      intro op
      by_cases hop : op = k
      · subst hop
        rw [lookupUtxo_none_of_not_mem hnotMemTl, lookupUtxo_removeUtxo_self]
      · rw [lookupUtxo_removeUtxo_ne u₂ (Ne.symm hop)]
        have h := heq op
        have hbeq : (k == op) = false := beq_false_of_ne (Ne.symm hop)
        simp only [lookupUtxo, hbeq, Bool.false_eq_true, ↓reduceIte] at h
        exact h
    have ihtl := ih hnd₁.2 hnd2' heq'
    rw [hrem2]
    simp only [cleanEligibleSupply, List.map_cons, List.sum_cons] at ihtl ⊢
    exact congrArg (v.cleanEligibleValue + ·) ihtl

theorem removeUtxo_append (u₁ u₂ : UtxoSet) (op : OutPoint) :
    removeUtxo (u₁ ++ u₂) op = removeUtxo u₁ op ++ removeUtxo u₂ op := by
  induction u₁ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.cons_append, removeUtxo]
    by_cases h : (k == op) = true
    · simp only [h, ↓reduceIte]; exact ih
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.cons_append, ih]

theorem removeUtxos_append (u₁ u₂ : UtxoSet) (ops : List OutPoint) :
    removeUtxos (u₁ ++ u₂) ops = removeUtxos u₁ ops ++ removeUtxos u₂ ops := by
  induction ops generalizing u₁ u₂ with
  | nil => rfl
  | cons op rest ih =>
    simp only [removeUtxos, removeUtxo_append]
    exact ih (removeUtxo u₁ op) (removeUtxo u₂ op)

theorem noDupKeys_reverse {u : UtxoSet} (hnd : NoDupKeys u) : NoDupKeys u.reverse := by
  unfold NoDupKeys at hnd ⊢
  rw [List.map_reverse]
  exact List.pairwise_reverse.mpr (hnd.imp fun h => Ne.symm h)

end QuantumPortal

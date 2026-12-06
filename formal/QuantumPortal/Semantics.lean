import QuantumPortal.Types
import QuantumPortal.Merkle

/-!
# Quantum Portal Formal Consensus Semantics

Defines:
- Abstract cryptographic verification oracle (`CryptoOracle`) with real 28-level SMT hash functions
  (`nodeHash`, `smtLeafHash`) and zero hidden axioms
- `LegacyValidBlock` (un-upgraded traditional Bitcoin consensus rules)
- `SoftForkValidBlock` (Quantum Portal First-Pool-Wins + 28-level SMT + `QPRT` extension rules)
- Deterministic state transition (`applyBlock`, `applyBlockWithUndo`, `applyBlocks`) including
  automatic Epoch snapshot creation at `hStart + k * epochInterval` (`≤ hCut`)
- Reorg rollback (`revertBlock`) inverting UTXOs, pool roots, and created Epoch snapshots
-/

namespace QuantumPortal

/-- Abstract cryptographic verification interface.
    Keeping cryptographic primitives as explicit fields lets theorems quantify over *all*
    oracles (e.g., Theorem 3 holds even when `legacySigValid` is universally `True`!).
    Critically, `IsValidPortalTx` NO LONGER uses an opaque `merkleVerify` oracle: it executes
    the real recursive 28-level `smtVerify` over `nodeHash` and `smtLeafHash`! -/
structure CryptoOracle where
  legacySigValid  : Transaction → Nat → TxOutput → Prop
  wotsSigValid    : Transaction → Nat → List TxOutput → Hash32 → Prop
  falconSigValid  : Transaction → Nat → List TxOutput → Hash32 → Prop
  nodeHash        : Hash32 → Hash32 → Hash32
  smtLeafHash     : Nat → OutPoint → Hash32 → Hash32
  portalExtCommit : List PortalProofEntry → Hash32
  starkValid      : Hash32 → Hash32 → List (OutPoint × Nat) → BlockHeight → Hash32 → Prop

/-- Resolve all inputs of a transaction against a UTXO set. -/
def resolveInputs (u : UtxoSet) : List TxInput → Option (List UtxoEntry)
  | [] => some []
  | inp :: rest =>
    match lookupUtxo u inp.prevout, resolveInputs u rest with
    | some e, some es => some (e :: es)
    | _, _ => none

/-- Sum of satoshi values of resolved UTXO entries. -/
def sumEntryValues (es : List UtxoEntry) : Satoshis :=
  (es.map fun e => e.output.value).sum

/-- Sum of Clean-PQ-eligible values of resolved UTXO entries. -/
def sumEntryCleanValues (es : List UtxoEntry) : Satoshis :=
  (es.map fun e => e.cleanEligibleValue).sum

/-- Spendable UTXO entries created by a transaction (all freshly unbound: `firstPool := none`). -/
def createdEntries (tx : Transaction) : UtxoSet :=
  tx.createdUtxoPairs.map fun (op, out) => (op, { output := out, firstPool := none })

/-- Freshness condition (enforced by BIP-30 / outpoint uniqueness):
    the newly created spendable outpoints are mutually distinct and not already in `u`. -/
def FreshOutputs (u : UtxoSet) (tx : Transaction) : Prop :=
  NoDupKeys (createdEntries tx) ∧
  ∀ op, op ∈ (createdEntries tx).map Prod.fst → lookupUtxo u op = none

/-- True iff `tx` is structured as a Signing Pool Anchor (Input 0 spends `op2PoolAnchorMarker`
    or any input carries `poolAnchor = some _`). -/
def isPoolAnchorTx (u : UtxoSet) (tx : Transaction) : Bool :=
  (tx.inputs.any fun inp =>
    match lookupUtxo u inp.prevout with
    | some e => e.output.scriptPubKey.isPoolAnchorMarker
    | none => false) ||
  tx.inputs.any fun inp => inp.poolAnchor.isSome

/-- Deterministic predicate matching `sim/src/consensus.rs`: open a new Epoch snapshot at
    `hStart + k * epochInterval` strictly while `h < hCut` and `h + finalSigningBuffer ≤ hCut`. -/
def shouldOpenEpoch (params : ChainParams) (h : BlockHeight) : Bool :=
  decide (params.epochInterval > 0 ∧ params.hStart ≤ h ∧ h < params.hCut ∧
    h + params.finalSigningBuffer ≤ params.hCut ∧
    (h - params.hStart) % params.epochInterval = 0)

/-- Deterministic Epoch root summary for a snapshot closed at `(h, u)`.
    (Proof-level abstraction for the concrete dense Merkle tree over canonical UTXO records.) -/
def computeEpochRoot (h : BlockHeight) (u : UtxoSet) : Hash32 :=
  h * 1000003 + u.length

/-- Outpoints in `uAfterSpend` that are live, unbound (`firstPool = none`), and present in
    `committedEntries`. When empty, a zero-effect anchor allocates NO `PoolId` (matching Rust). -/
def newlyBoundOutpoints (uAfterSpend : UtxoSet) (committedEntries : List (OutPoint × Nat)) :
    List OutPoint :=
  (uAfterSpend.filter fun (op, e) =>
    (findCommittedEpochIndex committedEntries op).isSome && e.firstPool.isNone).map Prod.fst

/-- Apply a single transaction's UTXO and pool-root updates (mirroring `sim/src/consensus.rs`:
    zero-effect anchors that bind no newly-bound live UTXO skip `PoolId` allocation!). -/
def applyTx (u : UtxoSet) (poolRoots : List Hash32) (tx : Transaction) :
    UtxoSet × List Hash32 :=
  let spentOps := tx.inputs.map (·.prevout)
  let uAfterSpend := removeUtxos u spentOps
  let newEntries := createdEntries tx
  match tx.inputs with
  | inp0 :: _ =>
    match lookupUtxo u inp0.prevout, inp0.poolAnchor with
    | some e0, some payload =>
      if e0.output.scriptPubKey.isPoolAnchorMarker then
        let newlyBound := newlyBoundOutpoints uAfterSpend payload.committedEntries
        if newlyBound.isEmpty then
          (newEntries ++ uAfterSpend, poolRoots)
        else
          let newPid := poolRoots.length
          let uBound := bindFirstPool uAfterSpend payload.committedEntries newPid
          (newEntries ++ uBound, poolRoots ++ [payload.poolRoot])
      else
        (newEntries ++ uAfterSpend, poolRoots)
    | _, _ => (newEntries ++ uAfterSpend, poolRoots)
  | [] => (newEntries ++ uAfterSpend, poolRoots)

/-- Apply a single transaction while also recording its `BlockUndo` delta (mirroring `applyTx`). -/
def applyTxWithUndo (u : UtxoSet) (poolRoots : List Hash32) (tx : Transaction) :
    UtxoSet × List Hash32 × List (OutPoint × UtxoEntry) × List OutPoint × List OutPoint :=
  let spentOps := tx.inputs.map (·.prevout)
  let spentPairs := tx.inputs.filterMap fun inp =>
    (lookupUtxo u inp.prevout).map fun e => (inp.prevout, e)
  let uAfterSpend := removeUtxos u spentOps
  let newEntries := createdEntries tx
  let createdOps := newEntries.map Prod.fst
  match tx.inputs with
  | inp0 :: _ =>
    match lookupUtxo u inp0.prevout, inp0.poolAnchor with
    | some e0, some payload =>
      if e0.output.scriptPubKey.isPoolAnchorMarker then
        let newlyBound := newlyBoundOutpoints uAfterSpend payload.committedEntries
        if newlyBound.isEmpty then
          (newEntries ++ uAfterSpend, poolRoots, spentPairs, createdOps, [])
        else
          let newPid := poolRoots.length
          let uBound := bindFirstPool uAfterSpend payload.committedEntries newPid
          (newEntries ++ uBound, poolRoots ++ [payload.poolRoot], spentPairs, createdOps, newlyBound)
      else
        (newEntries ++ uAfterSpend, poolRoots, spentPairs, createdOps, [])
    | _, _ => (newEntries ++ uAfterSpend, poolRoots, spentPairs, createdOps, [])
  | [] => (newEntries ++ uAfterSpend, poolRoots, spentPairs, createdOps, [])

/-- Apply a list of transactions sequentially within a block. -/
def applyTxs (u : UtxoSet) (poolRoots : List Hash32) (txs : List Transaction) :
    UtxoSet × List Hash32 :=
  match txs with
  | [] => (u, poolRoots)
  | tx :: rest =>
    applyTxs (applyTx u poolRoots tx).1 (applyTx u poolRoots tx).2 rest

/-- Apply a list of transactions while accumulating undo logs. -/
def applyTxsWithUndo (u : UtxoSet) (poolRoots : List Hash32) (txs : List Transaction) :
    UtxoSet × List Hash32 × List (OutPoint × UtxoEntry) × List OutPoint × List OutPoint :=
  match txs with
  | [] => (u, poolRoots, [], [], [])
  | tx :: rest =>
    let r1 := applyTxWithUndo u poolRoots tx
    let r2 := applyTxsWithUndo r1.1 r1.2.1 rest
    (r2.1, r2.2.1, r1.2.2.1 ++ r2.2.2.1, r1.2.2.2.1 ++ r2.2.2.2.1, r1.2.2.2.2 ++ r2.2.2.2.2)

/-- Apply a full block to `ChainState` (coinbase outputs first, then `b.txs` in order,
    then trigger an Epoch snapshot if `shouldOpenEpoch s.params b.height`). -/
def applyBlock (s : ChainState) (b : Block) : ChainState :=
  let uWithCb := createdEntries b.coinbase ++ s.utxos
  let res := applyTxs uWithCb s.poolRoots b.txs
  let nextEpochs :=
    if shouldOpenEpoch s.params b.height then
      s.epochRoots ++ [computeEpochRoot b.height res.1]
    else
      s.epochRoots
  { s with
    height := b.height
    utxos := res.1
    poolRoots := res.2
    epochRoots := nextEpochs }

/-- Apply a full block and produce its exact `BlockUndo` record (including epoch undo!). -/
def applyBlockWithUndo (s : ChainState) (b : Block) : ChainState × BlockUndo :=
  let cbEntries := createdEntries b.coinbase
  let cbOps := cbEntries.map Prod.fst
  let uWithCb := cbEntries ++ s.utxos
  let res := applyTxsWithUndo uWithCb s.poolRoots b.txs
  let nextEpochs :=
    if shouldOpenEpoch s.params b.height then
      s.epochRoots ++ [computeEpochRoot b.height res.1]
    else
      s.epochRoots
  let s' := { s with
    height := b.height
    utxos := res.1
    poolRoots := res.2.1
    epochRoots := nextEpochs }
  let undo : BlockUndo := {
    prevHeight := s.height
    spentUtxos := res.2.2.1
    createdOutpoints := cbOps ++ res.2.2.2.1
    boundOutpoints := res.2.2.2.2
    prevPoolCount := s.poolRoots.length
    prevEpochCount := s.epochRoots.length
  }
  (s', undo)

/-- Apply a sequence of blocks inductively. -/
def applyBlocks (s : ChainState) : List Block → ChainState
  | [] => s
  | b :: rest => applyBlocks (applyBlock s b) rest

/-- Clear `firstPool := none` on outpoints bound during a reverted block. -/
def unbindPools (u : UtxoSet) (ops : List OutPoint) : UtxoSet :=
  match u with
  | [] => []
  | (op, e) :: rest =>
    let e' := if ops.contains op then { e with firstPool := none } else e
    (op, e') :: unbindPools rest ops

/-- Exact reorg rollback mirroring `sim/src/consensus.rs::revert_block`.
    Restores `spentUtxos` BEFORE removing `createdOutpoints` so same-block CPFP outputs
    do not leave ghost UTXOs on reorg, and truncates both `poolRoots` and `epochRoots`. -/
def revertBlock (s' : ChainState) (undo : BlockUndo) : ChainState :=
  let u1 := undo.spentUtxos.reverse ++ s'.utxos
  let u2 := removeUtxos u1 undo.createdOutpoints
  let u3 := unbindPools u2 undo.boundOutpoints
  { s' with
    height := undo.prevHeight
    utxos := u3
    poolRoots := s'.poolRoots.take undo.prevPoolCount
    epochRoots := s'.epochRoots.take undo.prevEpochCount }

-- ============================================================================
-- 1. Traditional Un-Upgraded Legacy Bitcoin Consensus (`LegacyValidBlock`)
-- ============================================================================

/-- Single-transaction validity under un-upgraded legacy Bitcoin rules.
    `OP_2` (including `op2PoolAnchorMarker`) and `OP_3` are anyone-can-spend. -/
def LegacyValidTx (oracle : CryptoOracle) (h : BlockHeight) (u : UtxoSet)
    (tx : Transaction) (fee : Satoshis) : Prop :=
  tx.inputs ≠ [] ∧
  tx.outputs ≠ [] ∧
  (tx.inputs.map (·.prevout)).Pairwise (· ≠ ·) ∧
  FreshOutputs u tx ∧
  ((∃ inp ∈ tx.inputs, inp.locktimeEnabled = true) → tx.lockTime > 0 → tx.lockTime < h) ∧
  ∃ entries,
    resolveInputs u tx.inputs = some entries ∧
    tx.sumOutputs + fee = sumEntryValues entries ∧
    ∀ idx inp e,
      tx.inputs[idx]? = some inp →
      entries[idx]? = some e →
      ¬ e.output.scriptPubKey.isUnspendable ∧
      (e.output.scriptPubKey.isLegacySpendable = true → oracle.legacySigValid tx idx e.output)

/-- Inductive legacy validity over an ordered list of block transactions. -/
inductive LegacyValidTxs (oracle : CryptoOracle) (h : BlockHeight) :
    UtxoSet → List Hash32 → List Transaction → Satoshis → Prop where
  | nil {u pr} : LegacyValidTxs oracle h u pr [] 0
  | cons {u pr tx rest fee restFees} :
      LegacyValidTx oracle h u tx fee →
      LegacyValidTxs oracle h (applyTx u pr tx).1 (applyTx u pr tx).2 rest restFees →
      LegacyValidTxs oracle h u pr (tx :: rest) (fee + restFees)

/-- BIP-30 block-entry outpoint freshness (matching `sim/src/consensus.rs::validate_block_legacy`):
    no outpoint created by coinbase or any transaction in `b` may collide with a pre-existing UTXO
    in `s.utxos` (even if spent earlier in the same block!). -/
def BlockFreshOutputs (s : ChainState) (b : Block) : Prop :=
  ∀ op ∈ (applyBlockWithUndo s b).2.createdOutpoints, lookupUtxo s.utxos op = none

/-- Traditional un-upgraded Bitcoin block validity (`LegacyValid(B)`). -/
def LegacyValidBlock (oracle : CryptoOracle) (s : ChainState) (b : Block) : Prop :=
  b.height = s.height + 1 ∧
  b.coinbase.outputs ≠ [] ∧
  FreshOutputs s.utxos b.coinbase ∧
  BlockFreshOutputs s b ∧
  ∃ totalFees,
    LegacyValidTxs oracle b.height (createdEntries b.coinbase ++ s.utxos) s.poolRoots b.txs totalFees ∧
    b.coinbase.sumOutputs ≤ s.params.blockSubsidy + totalFees

-- ============================================================================
-- 2. Upgraded Quantum Portal First-Pool-Wins + 28-Level SMT Soft-Fork Consensus
-- ============================================================================

/-- Class 1 (Post-cutoff): Canonical 1-input, 0-fee, First-Pool-Wins `Tx_portal`
    verified against the **28-level canonical Sparse Merkle Tree** at fixed slot `bound.epochIndex`! -/
def IsValidPortalTx (oracle : CryptoOracle) (params : ChainParams)
    (poolRoots : List Hash32) (portalProofs : List PortalProofEntry)
    (u : UtxoSet) (tx : Transaction) : Prop :=
  ∃ inp e bound wotsPkHash expectedRoot proofEntry,
    tx.inputs = [inp] ∧
    lookupUtxo u inp.prevout = some e ∧
    e.output.scriptPubKey.isLegacySpendable = true ∧
    e.firstPool = some bound ∧
    tx.version = 2 ∧
    inp.locktimeEnabled = true ∧
    inp.sequence = PORTAL_CANONICAL_SEQUENCE ∧
    tx.lockTime = params.hCut ∧
    poolRoots[bound.poolId]? = some expectedRoot ∧
    tx.outputs = [
      { value := e.output.value, scriptPubKey := .op2WotsPortal wotsPkHash },
      { value := 0, scriptPubKey := .opReturn expectedRoot }
    ] ∧
    proofEntry ∈ portalProofs ∧
    proofEntry.txid = tx.txid ∧
    proofEntry.poolRoot = expectedRoot ∧
    smtVerify oracle.nodeHash oracle.smtLeafHash
      bound.epochIndex inp.prevout wotsPkHash proofEntry.smtSiblings expectedRoot

/-- Class 2 (Post-cutoff): Uncommitted `Uncommitted Legacy` legacy transaction (never creates Clean-PQ). -/
def IsValidLegacyPartitionTx (u : UtxoSet) (tx : Transaction) : Prop :=
  (∀ inp ∈ tx.inputs, ∃ e,
    lookupUtxo u inp.prevout = some e ∧
    e.output.scriptPubKey.isLegacySpendable = true ∧
    e.firstPool = none) ∧
  (∀ o ∈ tx.outputs,
    o.scriptPubKey.isCleanPq = false ∧ o.scriptPubKey.isPoolAnchorMarker = false)

/-- Class 3 (Post-cutoff): Pure `Clean-PQ` transaction (`OP_2` WOTS+ / `OP_3` Falcon-512). -/
def IsValidPqTx (oracle : CryptoOracle) (params : ChainParams) (h : BlockHeight)
    (u : UtxoSet) (tx : Transaction) : Prop :=
  (∀ o ∈ tx.outputs,
    o.scriptPubKey.isLegacySpendable = false ∧
    o.scriptPubKey.isPoolAnchorMarker = false ∧
    (h < params.hPqActive → ∀ pk, o.scriptPubKey ≠ .op3PqFalcon pk)) ∧
  ∃ entries,
    resolveInputs u tx.inputs = some entries ∧
    ∀ (idx : Nat) (e : UtxoEntry),
      entries[idx]? = some e →
      e.output.scriptPubKey.isCleanPq = true ∧
      match e.output.scriptPubKey with
      | .op2WotsPortal wpk =>
          oracle.wotsSigValid tx idx (entries.map (·.output)) wpk
      | .op3PqFalcon fpk =>
          h ≥ params.hPqActive ∧ oracle.falconSigValid tx idx (entries.map (·.output)) fpk
      | _ => False

/-- Pre-cutoff Signing Pool Anchor validity (`hStart ≤ h ≤ hCut`).
    Requires 0-sat `op2PoolAnchorMarker` carrier, legacy funding inputs, nonempty committed list,
    known Epoch root, valid STARK proof, and (when binding at least one newly-bound live UTXO)
    `poolRoots.length < MAX_POOL_COUNT` (65,535). -/
def IsValidPoolAnchorTx (oracle : CryptoOracle) (params : ChainParams) (h : BlockHeight)
    (epochRoots poolRoots : List Hash32) (u : UtxoSet) (tx : Transaction) : Prop :=
  params.hStart ≤ h ∧
  h ≤ params.hCut ∧
  ∃ inp0 rest payload eroot,
    tx.inputs = inp0 :: rest ∧
    (∃ e0, lookupUtxo u inp0.prevout = some e0 ∧
      e0.output.scriptPubKey.isPoolAnchorMarker = true ∧
      e0.output.value = 0) ∧
    inp0.poolAnchor = some payload ∧
    payload.committedEntries ≠ [] ∧
    (∀ inp ∈ rest, ∃ e, lookupUtxo u inp.prevout = some e ∧ e.output.scriptPubKey.isLegacySpendable = true) ∧
    epochRoots[payload.epochId]? = some eroot ∧
    oracle.starkValid eroot payload.poolRoot payload.committedEntries params.hCut payload.starkProof ∧
    ((newlyBoundOutpoints (removeUtxos u (tx.inputs.map (·.prevout))) payload.committedEntries).isEmpty = false →
      poolRoots.length < MAX_POOL_COUNT)

/-- Single-transaction validity under Quantum Portal soft-fork rules.
    Notice `LegacyValidTx` is strictly required as the base conjunct, and fees are partitioned
    into `(legacyFee, pqFee)`. Aligns pre-activation (`h < hStart`), active commit window
    (`hStart ≤ h ≤ hCut`), and post-cutoff (`h > hCut`) phases with `sim/src/consensus.rs`. -/
def SoftForkValidTx (oracle : CryptoOracle) (params : ChainParams) (h : BlockHeight)
    (epochRoots : List Hash32) (poolRoots : List Hash32) (portalProofs : List PortalProofEntry)
    (u : UtxoSet) (tx : Transaction) (legacyFee pqFee : Satoshis) : Prop :=
  LegacyValidTx oracle h u tx (legacyFee + pqFee) ∧
  if h ≤ params.hCut then
    if h < params.hStart then
      -- Pre-activation (`h < hStart`): pure legacy Bitcoin rules (no soft-fork pool-anchor
      -- binding semantics exist before Phase 1 activation; matches Rust early return).
      (∀ inp ∈ tx.inputs, inp.poolAnchor = none) ∧ pqFee = 0
    else if isPoolAnchorTx u tx then
      IsValidPoolAnchorTx oracle params h epochRoots poolRoots u tx ∧
      pqFee = 0 ∧
      (∀ o ∈ tx.outputs,
        (o.scriptPubKey.isPoolAnchorMarker = true → o.value = 0) ∧
        (h < params.hPqActive → ∀ pk, o.scriptPubKey ≠ .op3PqFalcon pk))
    else
      -- Active commit window (`hStart ≤ h ≤ hCut`): legacy liquid; OP_2 WOTS+ enforced;
      -- newly created markers must be 0-sat; OP_3 forbidden before `hPqActive`.
      ∃ entries,
        resolveInputs u tx.inputs = some entries ∧
        (∀ (idx : Nat) (e : UtxoEntry),
          entries[idx]? = some e →
          match e.output.scriptPubKey with
          | .op2WotsPortal wpk =>
              oracle.wotsSigValid tx idx (entries.map (·.output)) wpk
          | .op3PqFalcon fpk =>
              h ≥ params.hPqActive ∧ oracle.falconSigValid tx idx (entries.map (·.output)) fpk
          | _ => True) ∧
        (∀ o ∈ tx.outputs,
          (o.scriptPubKey.isPoolAnchorMarker = true → o.value = 0) ∧
          (h < params.hPqActive → ∀ pk, o.scriptPubKey ≠ .op3PqFalcon pk))
  else
    -- Post-cutoff (`h > hCut`): pool anchors forbidden; strict 3-way disjoint DAG!
    isPoolAnchorTx u tx = false ∧
    ((IsValidPortalTx oracle params poolRoots portalProofs u tx ∧ legacyFee = 0 ∧ pqFee = 0) ∨
     (IsValidLegacyPartitionTx u tx ∧ pqFee = 0) ∨
     (IsValidPqTx oracle params h u tx ∧ legacyFee = 0))

/-- Inductive soft-fork validity over an ordered list of block transactions. -/
inductive SoftForkValidTxs (oracle : CryptoOracle) (params : ChainParams) (h : BlockHeight)
    (epochRoots : List Hash32) (portalProofs : List PortalProofEntry) :
    UtxoSet → List Hash32 → List Transaction → Satoshis → Satoshis → Prop where
  | nil {u pr} :
      SoftForkValidTxs oracle params h epochRoots portalProofs u pr [] 0 0
  | cons {u pr tx rest lf pf restLf restPf} :
      SoftForkValidTx oracle params h epochRoots pr portalProofs u tx lf pf →
      SoftForkValidTxs oracle params h epochRoots portalProofs
        (applyTx u pr tx).1 (applyTx u pr tx).2 rest restLf restPf →
      SoftForkValidTxs oracle params h epochRoots portalProofs u pr (tx :: rest) (lf + restLf) (pf + restPf)

/-- Exact portal-transaction discriminator matching `SoftForkValidTx`:
    a transaction takes the `IsValidPortalTx` branch iff `h > params.hCut` and its sole input
    spends a committed legacy UTXO (`firstPool.isSome`). -/
def isPortalTxAt (params : ChainParams) (h : BlockHeight) (u : UtxoSet) (tx : Transaction) : Bool :=
  decide (h > params.hCut) &&
  match tx.inputs with
  | [inp] =>
    match lookupUtxo u inp.prevout with
    | some e => e.output.scriptPubKey.isLegacySpendable && e.firstPool.isSome
    | none => false
  | _ => false

/-- Exact list of txids of all portal transactions executed sequentially in `txs` from `(u, pr)`. -/
def collectPortalTxids (params : ChainParams) (h : BlockHeight) :
    UtxoSet → List Hash32 → List Transaction → List Hash32
  | _, _, [] => []
  | u, pr, tx :: rest =>
    let next := applyTx u pr tx
    let restIds := collectPortalTxids params h next.1 next.2 rest
    if isPortalTxAt params h u tx then tx.txid :: restIds else restIds

/-- Strict tagged coinbase `QPRT` portal-proof extension authentication (mirroring `sim/src/consensus.rs`):
    - Proof entry txids are pairwise distinct.
    - Exact 1-to-1 correspondence between `b.portalProofs` and the actual portal transactions
      executed in `b.txs` (`collectPortalTxids`): pre-cutoff blocks must have `b.portalProofs = []`,
      and post-cutoff blocks cannot attach entries referring to ordinary non-portal transactions.
    - Let `qprtOuts` be all tagged `.opReturnQprt _` outputs in `b.coinbase.outputs`:
      * When `b.portalProofs ≠ []`, `qprtOuts` MUST be EXACTLY ONE 0-sat output committing to
        `oracle.portalExtCommit b.portalProofs`.
      * When `b.portalProofs = []`, `qprtOuts` MUST be empty OR a single 0-sat output committing
        to `oracle.portalExtCommit []` (no multiple/tampered `QPRT` commitments!). -/
def ValidPortalExtension (oracle : CryptoOracle) (s : ChainState) (b : Block) : Prop :=
  let portalTxids := collectPortalTxids s.params b.height (createdEntries b.coinbase ++ s.utxos) s.poolRoots b.txs
  let qprtOuts := b.coinbase.outputs.filter (fun o => o.scriptPubKey.isQprtOutput)
  (b.portalProofs.map (·.txid)).Pairwise (· ≠ ·) ∧
  b.portalProofs.length = portalTxids.length ∧
  (∀ pe ∈ b.portalProofs, pe.txid ∈ portalTxids) ∧
  if b.portalProofs.isEmpty then
    qprtOuts = [] ∨
    qprtOuts = [{ value := 0, scriptPubKey := .opReturnQprt (oracle.portalExtCommit []) }]
  else
    qprtOuts = [{ value := 0, scriptPubKey := .opReturnQprt (oracle.portalExtCommit b.portalProofs) }]

/-- Upgraded Quantum Portal block validity (`SoftForkValid(B)`). -/
def SoftForkValidBlock (oracle : CryptoOracle) (s : ChainState) (b : Block) : Prop :=
  b.height = s.height + 1 ∧
  b.coinbase.outputs ≠ [] ∧
  FreshOutputs s.utxos b.coinbase ∧
  BlockFreshOutputs s b ∧
  (b.height ≥ s.params.hStart → ValidPortalExtension oracle s b) ∧
  ∃ legacyFees pqFees,
    SoftForkValidTxs oracle s.params b.height s.epochRoots b.portalProofs
      (createdEntries b.coinbase ++ s.utxos) s.poolRoots b.txs legacyFees pqFees ∧
    b.coinbase.sumOutputs ≤ s.params.blockSubsidy + legacyFees + pqFees ∧
    (b.height ≥ s.params.hStart →
      ∀ o ∈ b.coinbase.outputs,
        (o.scriptPubKey.isPoolAnchorMarker = true → b.height ≤ s.params.hCut ∧ o.value = 0) ∧
        (b.height < s.params.hPqActive → ∀ pk, o.scriptPubKey ≠ .op3PqFalcon pk)) ∧
    (b.height > s.params.hCut →
      b.coinbase.sumCleanOutputs ≤ s.params.blockSubsidy + pqFees ∧
      (∀ o ∈ b.coinbase.outputs, o.scriptPubKey.isPoolAnchorMarker = false))

/-- Inductive validity of any multi-block chain (pre-cutoff and/or post-cutoff). -/
inductive ValidBlockChain (oracle : CryptoOracle) : ChainState → List Block → Prop where
  | nil {s} : ValidBlockChain oracle s []
  | cons {s b rest} :
      SoftForkValidBlock oracle s b →
      ValidBlockChain oracle (applyBlock s b) rest →
      ValidBlockChain oracle s (b :: rest)

/-- Inductive validity of a multi-block post-cutoff chain. -/
inductive ValidPostCutoffChain (oracle : CryptoOracle) : ChainState → List Block → Prop where
  | nil {s} : ValidPostCutoffChain oracle s []
  | cons {s b rest} :
      b.height > s.params.hCut →
      SoftForkValidBlock oracle s b →
      ValidPostCutoffChain oracle (applyBlock s b) rest →
      ValidPostCutoffChain oracle s (b :: rest)

end QuantumPortal

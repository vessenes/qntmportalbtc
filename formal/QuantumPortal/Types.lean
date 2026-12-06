/-!
# Quantum Portal Formal State Machine — Core Types

Faithful Lean 4 model of the Quantum Portal consensus data structures from `sim/src/types.rs`
and `sim/src/consensus.rs`, using **First-Pool-Wins** with fixed 28-level SMT slot binding
(`firstPool : Option PoolBinding`).
-/

namespace QuantumPortal

abbrev Hash32 := Nat
abbrev PoolId := Nat
abbrev EpochId := Nat
-- Use `Nat` directly for satoshis and block heights so Lean's `omega` sees `HAdd Nat` natively.
abbrev Satoshis := Nat
abbrev BlockHeight := Nat

/-- Canonical Bitcoin outpoint `(txid, vout)`. -/
structure OutPoint where
  txid : Hash32
  vout : Nat
  deriving DecidableEq, Repr

/-- Output script types modeled in Quantum Portal. -/
inductive ScriptPubKey where
  | p2pk (pubkey : Hash32)
  | p2pkh (pkHash : Hash32)
  | p2wpkh (pkHash : Hash32)
  | p2tr (xonly : Hash32)
  | op2WotsPortal (wotsPkHash : Hash32)
  | op2PoolAnchorMarker
  | op3PqFalcon (falconPkHash : Hash32)
  | opReturn (payload : Hash32)
  /-- Dedicated tagged `OP_RETURN <"QPRT" || commit>` coinbase commitment output. -/
  | opReturnQprt (commit : Hash32)
  deriving DecidableEq, Repr

namespace ScriptPubKey

/-- Spendable Clean-PQ outputs (strictly excludes `op2PoolAnchorMarker`). -/
def isCleanPq : ScriptPubKey → Bool
  | .op2WotsPortal _ => true
  | .op3PqFalcon _ => true
  | _ => false

/-- Spendable legacy elliptic-curve outputs (`P2PK`, `P2PKH`, `P2WPKH`, `P2TR`). -/
def isLegacySpendable : ScriptPubKey → Bool
  | .p2pk _ => true
  | .p2pkh _ => true
  | .p2wpkh _ => true
  | .p2tr _ => true
  | _ => false

/-- Provably unspendable `OP_RETURN` data carrier (including tagged `QPRT` commitments). -/
def isUnspendable : ScriptPubKey → Bool
  | .opReturn _ => true
  | .opReturnQprt _ => true
  | _ => false

/-- True strictly for a tagged `QPRT` portal-proof extension coinbase commitment output. -/
def isQprtOutput : ScriptPubKey → Bool
  | .opReturnQprt _ => true
  | _ => false

/-- Dedicated `OP_2 <POOL_ANCHOR_MARKER>` carrier script (anyone-can-spend to legacy nodes). -/
def isPoolAnchorMarker : ScriptPubKey → Bool
  | .op2PoolAnchorMarker => true
  | _ => false

/-- Any SegWit v2/v3 output treated as anyone-can-spend by un-upgraded legacy nodes. -/
def isLegacyAnyoneCanSpend : ScriptPubKey → Bool
  | .op2WotsPortal _ => true
  | .op2PoolAnchorMarker => true
  | .op3PqFalcon _ => true
  | _ => false

end ScriptPubKey

/-- First-Pool-Wins commitment binding stored per committed UTXO (`u16 pool_id + u32 epoch_index`). -/
structure PoolBinding where
  poolId : PoolId
  epochIndex : Nat
  deriving DecidableEq, Repr

/-- Payload attached to a Signing Pool anchor input witness. -/
structure PoolAnchorPayload where
  epochId : EpochId
  poolRoot : Hash32
  /-- Decoded canonical list of `(outpoint, epoch_index)` entries committed by this pool. -/
  committedEntries : List (OutPoint × Nat)
  starkProof : Hash32
  deriving DecidableEq, Repr

/-- Canonical `Tx_portal` input `nSequence` (`0xfffffffe`): enforces `nLockTime = h_cut`, sets
    BIP-68 disable bit 31, and eliminates CRQC parent-txid malleability across alternate sequences. -/
def PORTAL_CANONICAL_SEQUENCE : Nat := 0xfffffffe

/-- Maximum number of productive Signing Pool anchors (`u16::MAX = 65,535`, matching `sim/src/consensus.rs`). -/
def MAX_POOL_COUNT : Nat := 65535

/-- Transaction input (with optional pool-anchor payload for pre-cutoff anchors). -/
structure TxInput where
  prevout : OutPoint
  /-- `sequence < 0xffffffff` activates Bitcoin's native `IsFinalTx` locktime enforcement. -/
  locktimeEnabled : Bool
  witnessTag : Hash32
  poolAnchor : Option PoolAnchorPayload := none
  /-- Explicit 32-bit `nSequence` value (strictly `0xfffffffe` required on `Tx_portal`). -/
  sequence : Nat := PORTAL_CANONICAL_SEQUENCE
  deriving DecidableEq, Repr

/-- Transaction output. -/
structure TxOutput where
  value : Satoshis
  scriptPubKey : ScriptPubKey
  deriving DecidableEq, Repr

/-- Standard Bitcoin transaction (plus canonical txid hash and version). -/
structure Transaction where
  txid : Hash32
  inputs : List TxInput
  outputs : List TxOutput
  lockTime : BlockHeight
  version : Nat := 2
  deriving DecidableEq, Repr

namespace Transaction

def sumOutputs (tx : Transaction) : Satoshis :=
  (tx.outputs.map (·.value)).sum

def sumCleanOutputs (tx : Transaction) : Satoshis :=
  (tx.outputs.map fun o => if o.scriptPubKey.isCleanPq then o.value else 0).sum

def sumLegacyOutputs (tx : Transaction) : Satoshis :=
  (tx.outputs.map fun o => if o.scriptPubKey.isLegacySpendable then o.value else 0).sum

/-- Recursive helper building `(OutPoint, TxOutput)` pairs for spendable outputs starting at `vout`. -/
def createdUtxoPairsFrom (txid : Hash32) : List TxOutput → Nat → List (OutPoint × TxOutput)
  | [], _ => []
  | o :: os, idx =>
    if o.scriptPubKey.isUnspendable then createdUtxoPairsFrom txid os (idx + 1)
    else ({ txid := txid, vout := idx }, o) :: createdUtxoPairsFrom txid os (idx + 1)

/-- Spendable outputs created by `tx`, paired with their canonical `OutPoint`. -/
def createdUtxoPairs (tx : Transaction) : List (OutPoint × TxOutput) :=
  createdUtxoPairsFrom tx.txid tx.outputs 0

end Transaction

/-- Entry in a block's coinbase-committed prunable `portal_proofs` extension.
    Carries the 28-level Sparse Merkle Tree sibling path for `(bound.epochIndex, op, wotsPkHash)`. -/
structure PortalProofEntry where
  txid : Hash32
  poolRoot : Hash32
  smtSiblings : List Hash32
  deriving DecidableEq, Repr

/-- Simulated Bitcoin block: coinbase tx + ordered non-coinbase txs + soft-fork portal extension. -/
structure Block where
  height : BlockHeight
  coinbase : Transaction
  txs : List Transaction
  portalProofs : List PortalProofEntry
  deriving DecidableEq, Repr

/-- Consensus parameters for Quantum Portal phased activation (`hStart < hCut ≤ hPqActive`). -/
structure ChainParams where
  hStart : BlockHeight
  epochInterval : Nat := 1
  hCut : BlockHeight
  hPqActive : BlockHeight
  blockSubsidy : Satoshis
  /-- Minimum buffer in blocks between the last opened Epoch snapshot and `hCut`
      (`h + finalSigningBuffer ≤ hCut`, matching `sim/src/consensus.rs`). -/
  finalSigningBuffer : Nat := 1
  deriving DecidableEq, Repr

/-- UTXO entry carrying the First-Pool-Wins `(poolId, epochIndex)` SMT commitment binding. -/
structure UtxoEntry where
  output : TxOutput
  /-- `none` = uncommitted (Uncommitted Legacy after `hCut`);
      `some b` = uniquely bound to `poolRoots[b.poolId]` at fixed 28-level SMT slot `b.epochIndex`. -/
  firstPool : Option PoolBinding
  deriving DecidableEq, Repr

namespace UtxoEntry

def firstPoolId (e : UtxoEntry) : Option PoolId :=
  e.firstPool.map (·.poolId)

def isCommitted (e : UtxoEntry) : Bool :=
  e.firstPool.isSome

/-- Contribution of a single UTXO to `Clean-PQ`-eligible supply.
    Includes native `OP_2`/`OP_3` Clean-PQ UTXOs AND committed legacy UTXOs (`firstPool ≠ none`). -/
def cleanEligibleValue (e : UtxoEntry) : Satoshis :=
  if e.output.scriptPubKey.isCleanPq then e.output.value
  else if e.output.scriptPubKey.isLegacySpendable && e.firstPool.isSome then e.output.value
  else 0

/-- Contribution of a single UTXO to uncommitted `Uncommitted Legacy` legacy supply. -/
def legacyPartitionValue (e : UtxoEntry) : Satoshis :=
  if e.output.scriptPubKey.isLegacySpendable && e.firstPool.isNone then e.output.value
  else 0

end UtxoEntry

/-- Finite UTXO set represented as a key-unique association list. -/
abbrev UtxoSet := List (OutPoint × UtxoEntry)

def lookupUtxo (u : UtxoSet) (op : OutPoint) : Option UtxoEntry :=
  match u with
  | [] => none
  | (k, v) :: rest => if k == op then some v else lookupUtxo rest op

def removeUtxo (u : UtxoSet) (op : OutPoint) : UtxoSet :=
  match u with
  | [] => []
  | (k, v) :: rest => if k == op then removeUtxo rest op else (k, v) :: removeUtxo rest op

def removeUtxos (u : UtxoSet) (ops : List OutPoint) : UtxoSet :=
  match ops with
  | [] => u
  | op :: rest => removeUtxos (removeUtxo u op) rest

def NoDupKeys (u : UtxoSet) : Prop :=
  (u.map Prod.fst).Pairwise (· ≠ ·)

/-- Total Clean-PQ-eligible supply across the entire UTXO set. -/
def cleanEligibleSupply (u : UtxoSet) : Satoshis :=
  (u.map fun p => p.2.cleanEligibleValue).sum

/-- Total uncommitted Uncommitted Legacy supply across the entire UTXO set. -/
def legacyPartitionSupply (u : UtxoSet) : Satoshis :=
  (u.map fun p => p.2.legacyPartitionValue).sum

/-- Lookup the committed `epoch_index` for `op` in a pool's decoded `(outpoint, epoch_index)` list. -/
def findCommittedEpochIndex (entries : List (OutPoint × Nat)) (op : OutPoint) : Option Nat :=
  match entries with
  | [] => none
  | (k, idx) :: rest => if k == op then some idx else findCommittedEpochIndex rest op

/-- First-Pool-Wins batch binding: sets `firstPool := some { poolId := pid, epochIndex := idx }`
    ONLY on live, unbound UTXOs present in `entries`. -/
def bindFirstPool (u : UtxoSet) (entries : List (OutPoint × Nat)) (pid : PoolId) : UtxoSet :=
  match u with
  | [] => []
  | (op, e) :: rest =>
    let e' := match findCommittedEpochIndex entries op, e.firstPool with
      | some idx, none => { e with firstPool := some { poolId := pid, epochIndex := idx } }
      | _, _ => e
    (op, e') :: bindFirstPool rest entries pid

/-- Full consensus state of Quantum Portal. -/
structure ChainState where
  params : ChainParams
  height : BlockHeight
  utxos : UtxoSet
  /-- Ordered list of confirmed pre-cutoff Signing Pool SMT roots (`poolRoots[pid]`). -/
  poolRoots : List Hash32
  /-- Immutable consensus Epoch roots (`epochRoots[epochId]`). -/
  epochRoots : List Hash32
  deriving Repr

/-- Exact undo record mirroring `sim/src/consensus.rs::BlockUndo`. -/
structure BlockUndo where
  prevHeight : BlockHeight
  spentUtxos : List (OutPoint × UtxoEntry)
  createdOutpoints : List OutPoint
  boundOutpoints : List OutPoint
  prevPoolCount : Nat
  prevEpochCount : Nat
  deriving Repr

/-- Extensional state equivalence (identical height, params, pools, epochs, and UTXO lookup map). -/
def StateEquiv (s₁ s₂ : ChainState) : Prop :=
  s₁.params = s₂.params ∧
  s₁.height = s₂.height ∧
  s₁.poolRoots = s₂.poolRoots ∧
  s₁.epochRoots = s₂.epochRoots ∧
  ∀ op, lookupUtxo s₁.utxos op = lookupUtxo s₂.utxos op

end QuantumPortal

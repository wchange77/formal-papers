module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hardin, "Hardware/Software Co-Assurance
   using the Rust Programming Language and ACL2", arXiv:2205.11709 (v1),
   https://arxiv.org/abs/2205.11709 (EPTCS 359, 2022, pp. 202-216, doi:10.4204/EPTCS.359.16).
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Nodup

/-!
# Array-Based Set (`Arrayset`): Core Types, Mutators, and Invariants

Core definitions for `Arrayset` from Section 5 (, Figures `\ref{aset-add}`,
`\ref{aset-del}`, `\ref{aset-add-acl2}`, ) of David Hardin,
*Hardware/Software Co-Assurance using the Rust Programming Language and ACL2*
(`arXiv:2205.11709v1`, EPTCS 359, 2022).
-/

public section

namespace Papers.arxiv_2205_11709

/-- Array-backed set of capacity `n` storing both used and free lists in `anext` with sentinel
`n` (or any value `≥ n`). -/
@[ext]
structure Arrayset (n : ℕ) where
  /-- Next-index array encoding both the used and free singly-linked lists. -/
  anext : Fin n → ℕ
  /-- Element value array (`i64` in RAR, integers in ACL2). -/
  avals : Fin n → ℤ
  /-- Head index of the free list (`≥ n` when full). -/
  freeHead : ℕ
  /-- Head index of the used list (`≥ n` when empty). -/
  usedHead : ℕ

namespace Arrayset

/-- Default array capacity constant `ARR_SZ = 256`. -/
@[expose] def defaultArrSz : ℕ := 256

variable {n : ℕ}

/-- Update the next-index array at `i` with `v`. -/
@[expose] def setNext (a : Arrayset n) (i : Fin n) (v : ℕ) : Arrayset n :=
  { a with anext := Function.update a.anext i v }

/-- Update the value array at `i` with `v`. -/
@[expose] def setVal (a : Arrayset n) (i : Fin n) (v : ℤ) : Arrayset n :=
  { a with avals := Function.update a.avals i v }

/-- Follow `anext` starting at `idx` for at most `fuel` steps, stopping when `idx ≥ n`. -/
@[expose] def chain (anext : Fin n → ℕ) : ℕ → ℕ → List (Fin n)
  | 0, _ => []
  | fuel + 1, idx =>
    if h : idx < n then
      let i : Fin n := ⟨idx, h⟩
      i :: chain anext fuel (anext i)
    else []

/-- Check whether `chain anext fuel idx` reaches a terminator (`≥ n`) within `fuel` steps. -/
@[expose] def chainTerminates (anext : Fin n → ℕ) : ℕ → ℕ → Prop
  | 0, idx => n ≤ idx
  | fuel + 1, idx =>
    if h : idx < n then chainTerminates anext fuel (anext ⟨idx, h⟩) else True

/-- Indices in the used list (`fuel = n`). -/
@[expose] def usedIndices (a : Arrayset n) : List (Fin n) := chain a.anext n a.usedHead

/-- Indices in the free list (`fuel = n`). -/
@[expose] def freeIndices (a : Arrayset n) : List (Fin n) := chain a.anext n a.freeHead

/-- Integer values along the used list in traversal order. -/
@[expose] def usedVals (a : Arrayset n) : List ℤ := a.usedIndices.map a.avals

/-- Finite set of integers represented by `a`. -/
@[expose] def toFinset (a : Arrayset n) : Finset ℤ := a.usedVals.toFinset

/-- Length of the used list (`aset_len`). -/
@[expose] def len (a : Arrayset n) : ℕ := a.usedIndices.length

/-- Length of the free list (`aset_len_free`). -/
@[expose] def lenFree (a : Arrayset n) : ℕ := a.freeIndices.length

/-- Search for `val` along `anext` starting from `idx` with `fuel` steps. -/
@[expose] def isElementFrom (anext : Fin n → ℕ) (avals : Fin n → ℤ) (val : ℤ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, idx =>
    if h : idx < n then
      let i : Fin n := ⟨idx, h⟩
      if avals i == val then true else isElementFrom anext avals val fuel (anext i)
    else false

/-- Boolean membership predicate `aset_is_element(val, aset)` in RAR. -/
@[expose] def isElement (val : ℤ) (a : Arrayset n) : Bool :=
  isElementFrom a.anext a.avals val n a.usedHead

/-- ACL2-style `{0, 1}` membership function `aset_is_element`. -/
@[expose] def isElementNat (val : ℤ) (a : Arrayset n) : ℕ :=
  if a.isElement val then 1 else 0

/-- Predecessor search helper returning `previ` with `avals[anext[previ]] == val`, or `n`. -/
@[expose] def elementPrevFromAux (anext : Fin n → ℕ) (avals : Fin n → ℤ) (val : ℤ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | fuel + 1, idx =>
    if h : idx < n then
      let nxt := anext ⟨idx, h⟩
      if hn : nxt < n then
        if avals ⟨nxt, hn⟩ == val then idx else elementPrevFromAux anext avals val fuel nxt
      else n
    else n

/-- Predecessor search `aset_element_prev_from(start, val, aset)`. -/
@[expose] def elementPrevFrom (start : ℕ) (val : ℤ) (a : Arrayset n) : ℕ :=
  elementPrevFromAux a.anext a.avals val n start

/-- Initial empty `Arrayset` of capacity `n` (`aset_init`). -/
@[expose] def init (n : ℕ) : Arrayset n where
  anext := fun i => i.val + 1
  avals := fun _ => 0
  freeHead := 0
  usedHead := n

/-- Insertion mutator `aset_add(val, aset)`. -/
@[expose] def add (val : ℤ) (a : Arrayset n) : Arrayset n :=
  let currIndex := a.freeHead
  if hfull : currIndex < n then
    if a.usedHead < n && a.isElement val then a
    else
      let i : Fin n := ⟨currIndex, hfull⟩
      { anext := Function.update a.anext i a.usedHead
        avals := Function.update a.avals i val
        freeHead := a.anext i
        usedHead := currIndex }
  else a

/-- Deletion mutator `aset_del(val, aset)`. -/
@[expose] def del (val : ℤ) (a : Arrayset n) : Arrayset n :=
  if hused : a.usedHead < n then
    let curr : Fin n := ⟨a.usedHead, hused⟩
    if a.avals curr == val then
      { a with
        usedHead := a.anext curr
        anext := Function.update a.anext curr a.freeHead
        freeHead := a.usedHead }
    else
      let prevIdx := a.elementPrevFrom a.usedHead val
      if hprev : prevIdx < n then
        let prev : Fin n := ⟨prevIdx, hprev⟩
        let currIdx := a.anext prev
        if hcurr : currIdx < n then
          let curr' : Fin n := ⟨currIdx, hcurr⟩
          { a with
            anext := Function.update
              (Function.update a.anext prev (a.anext curr')) curr' a.freeHead
            freeHead := currIdx }
        else a
      else a
  else a

/-- Mutator operations on an `Arrayset`: insertion (`add`) or deletion (`del`). -/
inductive Op where
  | add (val : ℤ)
  | del (val : ℤ)

/-- Apply a single mutator operation to an `Arrayset n`. -/
@[expose] def applyOp (a : Arrayset n) : Op → Arrayset n
  | .add v => a.add v
  | .del v => a.del v

/-- Apply a list of mutator operations from left to right. -/
@[expose] def applyOps (a : Arrayset n) (ops : List Op) : Arrayset n := ops.foldl applyOp a

/-- Reference functional specification on `Finset ℤ` with capacity bound `n`. -/
@[expose] def specOp (n : ℕ) (s : Finset ℤ) : Op → Finset ℤ
  | .add v => if s.card < n then insert v s else s
  | .del v => s.erase v

/-- Apply a list of specification operations from left to right. -/
@[expose] def specOps (n : ℕ) (s : Finset ℤ) (ops : List Op) : Finset ℤ :=
  ops.foldl (specOp n) s

/-- The `free-head-used-head-relation` invariant: `freeHead ≠ usedHead`. -/
def FreeHeadUsedHeadRel (a : Arrayset n) : Prop := a.freeHead ≠ a.usedHead

/-- `FreeHeadUsedHeadRel a` iff `a.freeHead ≠ a.usedHead`. -/
theorem freeHeadUsedHeadRel_iff (a : Arrayset n) :
    a.FreeHeadUsedHeadRel ↔ a.freeHead ≠ a.usedHead := Iff.rfl

/-- The `arraysetp` well-formedness predicate on `Arrayset n`. -/
structure IsWellFormed (a : Arrayset n) : Prop where
  freeHead_le : a.freeHead ≤ n
  usedHead_le : a.usedHead ≤ n
  anext_le : ∀ i : Fin n, a.anext i ≤ n
  used_terminates : chainTerminates a.anext n a.usedHead
  free_terminates : chainTerminates a.anext n a.freeHead
  used_nodup : a.usedIndices.Nodup
  free_nodup : a.freeIndices.Nodup
  disjoint_lists : a.usedIndices.Disjoint a.freeIndices

/-- Global duplicate-freeness (`NoDupsAll`): values in the used list have no duplicates. -/
def NoDupsAll (a : Arrayset n) : Prop := a.usedVals.Nodup

/-- `NoDupsAll a` iff `a.usedVals.Nodup`. -/
theorem noDupsAll_iff (a : Arrayset n) : a.NoDupsAll ↔ a.usedVals.Nodup := Iff.rfl

/-- Per-value duplicate-freeness (`no-dups val aset`): `val` occurs at most once in `usedVals`. -/
def NoDups (val : ℤ) (a : Arrayset n) : Prop := a.usedVals.count val ≤ 1

/-- `NoDups val a` iff `a.usedVals.count val ≤ 1`. -/
theorem noDups_iff (val : ℤ) (a : Arrayset n) : a.NoDups val ↔ a.usedVals.count val ≤ 1 :=
  Iff.rfl

/-- The `good-statep` invariant on `val` and `a` from Section 5.3. -/
structure GoodState (val : ℤ) (a : Arrayset n) : Prop where
  wf : a.IsWellFormed
  heads_ne : a.FreeHeadUsedHeadRel
  no_dups : a.NoDups val
  len_add_lenFree : a.len + a.lenFree = n

/-- Strengthened global good-state invariant requiring no duplicate values for any element. -/
structure GoodStateAll (a : Arrayset n) : Prop where
  wf : a.IsWellFormed
  heads_ne : a.FreeHeadUsedHeadRel
  no_dups_all : a.NoDupsAll
  len_add_lenFree : a.len + a.lenFree = n

end Arrayset

end Papers.arxiv_2205_11709

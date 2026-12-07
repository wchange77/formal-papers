module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wannes Tas, Bart Jacobs, "Towards verifying
   unsafe Rust programs against Rust's pointer-aliasing restrictions", arXiv:2603.28326,
   https://arxiv.org/abs/2603.28326. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finsupp.Order
public import Papers.arxiv_2603_28326.Logic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Qify

/-!
# Borrow-Flow Machine State and Kirchhoff Conservation for `λ_PA`

Defines the concrete pointer-aliasing machine state `MachineState` for `λ_PA`, its canonical
fractional-heap interpretation `toFractionalHeap`, its well-formedness invariant
`MachineState.WF`, and the core Kirchhoff borrow-flow conservation theorems underlying the
soundness of Tas and Jacobs (`arXiv:2603.28326`).

## Main definitions

- `MachineState`, `MachineState.empty`: concrete heap, owning-root table, fresh counters,
  active pointer permissions `perm`, and active borrow edges `borrows`.
- `MachineState.inBorrow`, `MachineState.outBorrow`, `MachineState.addrMass`,
  `MachineState.toFractionalHeap`: borrow-flow sums and canonical fractional heap.
- `MachineState.alloc`, `MachineState.dealloc`, `MachineState.writeAddr`,
  `MachineState.doMutBorrow`, `MachineState.doShrBorrow`, `MachineState.endBorrow`:
  primitive state transitions.
- `MachineState.WF`: well-formedness invariant with Kirchhoff permission conservation.

## Main results

- `MachineState.WF.addrMass_eq`: total active permission weight is `1` at each allocated
  address and `0` at each unallocated address.
- `MachineState.WF.shared_perm_lt_one`: no shared reference ever holds full permission `1`.
- `MachineState.WF.live_borrow_lender_perm_lt_one`: no pointer with an active borrow holds full
  permission `1` (Section 3.2 immutability while a borrow is live).
- `MachineState.WF.owning_perm_one_no_borrows`: full permission on an owning root forces all
  other permissions and borrow edges at its address to vanish.
-/

public section

namespace Papers.arxiv_2603_28326

open scoped Papers.arxiv_2603_28326

/-- Concrete operational state of the `λ_PA` pointer-aliasing machine. -/
@[ext]
structure MachineState : Type where
  /-- Concrete memory mapping allocated addresses to stored values. -/
  mem : ℕ → Option Value
  /-- Unique owning pointer associated with each currently allocated address. -/
  owner : ℕ → Option Pointer
  /-- Next fresh memory address (every allocated address is strictly smaller). -/
  nextAddr : ℕ
  /-- Next fresh provenance identifier (every live pointer has `prov.id < nextProv`). -/
  nextProv : ℕ
  /-- Active fractional permission held by each pointer. -/
  perm : Pointer →₀ ℚ≥0
  /-- Active borrow edges `(borrower, lender) ↦ borrowed fraction`. -/
  borrows : (Pointer × Pointer) →₀ ℚ≥0

/-- The empty initial machine state with no allocations, permissions, or borrows. -/
def MachineState.empty : MachineState where
  mem := fun _ ↦ none
  owner := fun _ ↦ none
  nextAddr := 0
  nextProv := 0
  perm := 0
  borrows := 0

/-- Total permission weight currently lent out by pointer `p` to active borrowers. -/
def MachineState.inBorrow (σ : MachineState) (p : Pointer) : ℚ≥0 :=
  σ.borrows.sum fun pair q ↦ if pair.2 = p then q else 0

/-- Total permission weight currently borrowed by pointer `p` from its lenders. -/
def MachineState.outBorrow (σ : MachineState) (p : Pointer) : ℚ≥0 :=
  σ.borrows.sum fun pair q ↦ if pair.1 = p then q else 0

/-- Total active points-to permission weight across all pointers at address `a`. -/
def MachineState.addrMass (σ : MachineState) (a : ℕ) : ℚ≥0 :=
  σ.perm.sum fun p q ↦ if p.address = a then q else 0

/-- Canonical full fractional heap represented by a concrete machine state `σ`. -/
noncomputable def MachineState.toFractionalHeap (σ : MachineState) : FractionalHeap :=
  σ.perm.sum (fun p q ↦
    match σ.mem p.address with
    | some v => Finsupp.single (.pointsTo p v) q
    | none => 0) +
  σ.borrows.sum (fun pair q ↦ Finsupp.single (.refEnd pair.1 pair.2) q)

/-- Fresh owning pointer allocated by `new` in state `σ`. -/
def MachineState.freshOwningPtr (σ : MachineState) : Pointer :=
  ⟨.owning σ.nextProv, σ.nextAddr⟩

/-- Fresh mutable reference allocated by `&mut *` at address `a` in state `σ`. -/
def MachineState.freshMutPtr (σ : MachineState) (a : ℕ) : Pointer :=
  ⟨.mutRef σ.nextProv, a⟩

/-- Fresh shared reference allocated by `&*` at address `a` in state `σ`. -/
def MachineState.freshShrPtr (σ : MachineState) (a : ℕ) : Pointer :=
  ⟨.sharedRef σ.nextProv, a⟩

/-- State transition for allocation `new(v)`. -/
noncomputable def MachineState.alloc (σ : MachineState) (v : Value) : MachineState where
  mem := Function.update σ.mem σ.nextAddr (some v)
  owner := Function.update σ.owner σ.nextAddr (some σ.freshOwningPtr)
  nextAddr := σ.nextAddr + 1
  nextProv := σ.nextProv + 1
  perm := σ.perm + Finsupp.single σ.freshOwningPtr 1
  borrows := σ.borrows

/-- State transition for deallocation `free(p)`. -/
noncomputable def MachineState.dealloc (σ : MachineState) (p : Pointer) : MachineState where
  mem := Function.update σ.mem p.address none
  owner := Function.update σ.owner p.address none
  nextAddr := σ.nextAddr
  nextProv := σ.nextProv
  perm := σ.perm - Finsupp.single p 1
  borrows := σ.borrows

/-- State transition for memory write `*p := v` at address `a`. -/
def MachineState.writeAddr (σ : MachineState) (a : ℕ) (v : Value) : MachineState where
  mem := Function.update σ.mem a (some v)
  owner := σ.owner
  nextAddr := σ.nextAddr
  nextProv := σ.nextProv
  perm := σ.perm
  borrows := σ.borrows

/-- State transition for mutable borrow `&mut *p`. -/
noncomputable def MachineState.doMutBorrow (σ : MachineState) (p : Pointer) : MachineState where
  mem := σ.mem
  owner := σ.owner
  nextAddr := σ.nextAddr
  nextProv := σ.nextProv + 1
  perm := (σ.perm - Finsupp.single p 1) + Finsupp.single (σ.freshMutPtr p.address) 1
  borrows := σ.borrows + Finsupp.single (σ.freshMutPtr p.address, p) 1

/-- State transition for shared borrow `&*p` splitting fraction `q` in half. -/
noncomputable def MachineState.doShrBorrow (σ : MachineState) (p : Pointer) (q : ℚ≥0) :
    MachineState where
  mem := σ.mem
  owner := σ.owner
  nextAddr := σ.nextAddr
  nextProv := σ.nextProv + 1
  perm := (σ.perm - Finsupp.single p (q / (2 : ℚ≥0))) +
    Finsupp.single (σ.freshShrPtr p.address) (q / (2 : ℚ≥0))
  borrows := σ.borrows + Finsupp.single (σ.freshShrPtr p.address, p) (q / (2 : ℚ≥0))

/-- Ghost transition ending fraction `q` of an active borrow `(borrower, lender)`. -/
noncomputable def MachineState.endBorrow (σ : MachineState) (borrower lender : Pointer) (q : ℚ≥0) :
    MachineState where
  mem := σ.mem
  owner := σ.owner
  nextAddr := σ.nextAddr
  nextProv := σ.nextProv
  perm := (σ.perm - Finsupp.single borrower q) + Finsupp.single lender q
  borrows := σ.borrows - Finsupp.single (borrower, lender) q

/-- Well-formedness invariant of a `λ_PA` machine state, enforcing Kirchhoff borrow-flow
conservation, borrow-DAG acyclicity, and strict-fraction bounds on shared references. -/
structure MachineState.WF (σ : MachineState) : Prop where
  /-- Allocated memory addresses and owning roots have identical domains. -/
  mem_iff_owner : ∀ a, (σ.mem a).isSome ↔ (σ.owner a).isSome
  /-- Every allocated address lies strictly below `nextAddr`. -/
  mem_lt_nextAddr : ∀ a v, σ.mem a = some v → a < σ.nextAddr
  /-- Every owning root is an owning pointer at its address with provenance id `< nextProv`. -/
  owner_spec : ∀ a p, σ.owner a = some p →
    p.isOwning ∧ p.address = a ∧ p.prov.id < σ.nextProv
  /-- Every active permission points to an allocated address with provenance id `< nextProv`. -/
  perm_spec : ∀ p, 0 < σ.perm p → (σ.mem p.address).isSome ∧ p.prov.id < σ.nextProv
  /-- Every active borrow edge connects same-address pointers at an allocated address, with a
  non-owning borrower and strictly increasing provenance identifier. -/
  borrows_spec : ∀ p' p, 0 < σ.borrows (p', p) →
    (σ.mem p'.address).isSome ∧ p'.address = p.address ∧
      ¬ p'.isOwning ∧ p.prov.id < p'.prov.id ∧ p'.prov.id < σ.nextProv
  /-- Kirchhoff borrow-flow conservation at every pointer. -/
  kirchhoff : ∀ p : Pointer,
    σ.perm p + σ.inBorrow p =
      σ.outBorrow p + (if σ.owner p.address = some p then 1 else 0)
  /-- Every pointer borrows at most total weight `1`. -/
  outBorrow_le_one : ∀ p : Pointer, σ.outBorrow p ≤ 1
  /-- Every shared reference borrows strictly less than total weight `1`. -/
  shared_outBorrow_lt_one : ∀ p : Pointer, p.isSharedRef → σ.outBorrow p < 1

/-! ### Field Projection API for Transitions -/

@[simp]
theorem MachineState.freshOwningPtr_isOwning (σ : MachineState) :
    σ.freshOwningPtr.isOwning := by
  simp [MachineState.freshOwningPtr]

@[simp]
theorem MachineState.freshOwningPtr_address (σ : MachineState) :
    σ.freshOwningPtr.address = σ.nextAddr := by rfl

@[simp]
theorem MachineState.freshOwningPtr_prov_id (σ : MachineState) :
    σ.freshOwningPtr.prov.id = σ.nextProv := by
  simp [MachineState.freshOwningPtr]

@[simp]
theorem MachineState.freshMutPtr_isMutRef (σ : MachineState) (a : ℕ) :
    (σ.freshMutPtr a).isMutRef := by
  simp [MachineState.freshMutPtr]

@[simp]
theorem MachineState.freshMutPtr_not_isOwning (σ : MachineState) (a : ℕ) :
    ¬ (σ.freshMutPtr a).isOwning := by
  simp [MachineState.freshMutPtr]

@[simp]
theorem MachineState.freshMutPtr_not_isSharedRef (σ : MachineState) (a : ℕ) :
    ¬ (σ.freshMutPtr a).isSharedRef := by
  simp [MachineState.freshMutPtr]

@[simp]
theorem MachineState.freshMutPtr_address (σ : MachineState) (a : ℕ) :
    (σ.freshMutPtr a).address = a := by rfl

@[simp]
theorem MachineState.freshMutPtr_prov_id (σ : MachineState) (a : ℕ) :
    (σ.freshMutPtr a).prov.id = σ.nextProv := by
  simp [MachineState.freshMutPtr]

@[simp]
theorem MachineState.freshShrPtr_isSharedRef (σ : MachineState) (a : ℕ) :
    (σ.freshShrPtr a).isSharedRef := by
  simp [MachineState.freshShrPtr]

@[simp]
theorem MachineState.freshShrPtr_not_isOwning (σ : MachineState) (a : ℕ) :
    ¬ (σ.freshShrPtr a).isOwning := by
  simp [MachineState.freshShrPtr]

@[simp]
theorem MachineState.freshShrPtr_address (σ : MachineState) (a : ℕ) :
    (σ.freshShrPtr a).address = a := by rfl

@[simp]
theorem MachineState.freshShrPtr_prov_id (σ : MachineState) (a : ℕ) :
    (σ.freshShrPtr a).prov.id = σ.nextProv := by
  simp [MachineState.freshShrPtr]

@[simp]
theorem MachineState.empty_mem (a : ℕ) : MachineState.empty.mem a = none := by rfl

@[simp]
theorem MachineState.empty_owner (a : ℕ) : MachineState.empty.owner a = none := by rfl

@[simp]
theorem MachineState.empty_nextAddr : MachineState.empty.nextAddr = 0 := by rfl

@[simp]
theorem MachineState.empty_nextProv : MachineState.empty.nextProv = 0 := by rfl

@[simp]
theorem MachineState.empty_perm : MachineState.empty.perm = 0 := by rfl

@[simp]
theorem MachineState.empty_borrows : MachineState.empty.borrows = 0 := by rfl

@[simp]
theorem MachineState.alloc_mem (σ : MachineState) (v : Value) :
    (σ.alloc v).mem = Function.update σ.mem σ.nextAddr (some v) := by rfl

@[simp]
theorem MachineState.alloc_owner (σ : MachineState) (v : Value) :
    (σ.alloc v).owner = Function.update σ.owner σ.nextAddr (some σ.freshOwningPtr) := by rfl

@[simp]
theorem MachineState.alloc_nextAddr (σ : MachineState) (v : Value) :
    (σ.alloc v).nextAddr = σ.nextAddr + 1 := by rfl

@[simp]
theorem MachineState.alloc_nextProv (σ : MachineState) (v : Value) :
    (σ.alloc v).nextProv = σ.nextProv + 1 := by rfl

@[simp]
theorem MachineState.alloc_perm (σ : MachineState) (v : Value) :
    (σ.alloc v).perm = σ.perm + Finsupp.single σ.freshOwningPtr 1 := by rfl

@[simp]
theorem MachineState.alloc_borrows (σ : MachineState) (v : Value) :
    (σ.alloc v).borrows = σ.borrows := by rfl

@[simp]
theorem MachineState.writeAddr_mem (σ : MachineState) (a : ℕ) (v : Value) :
    (σ.writeAddr a v).mem = Function.update σ.mem a (some v) := by rfl

@[simp]
theorem MachineState.writeAddr_owner (σ : MachineState) (a : ℕ) (v : Value) :
    (σ.writeAddr a v).owner = σ.owner := by rfl

@[simp]
theorem MachineState.writeAddr_perm (σ : MachineState) (a : ℕ) (v : Value) :
    (σ.writeAddr a v).perm = σ.perm := by rfl

@[simp]
theorem MachineState.writeAddr_borrows (σ : MachineState) (a : ℕ) (v : Value) :
    (σ.writeAddr a v).borrows = σ.borrows := by rfl

@[simp]
theorem MachineState.doMutBorrow_mem (σ : MachineState) (p : Pointer) :
    (σ.doMutBorrow p).mem = σ.mem := by rfl

@[simp]
theorem MachineState.doMutBorrow_owner (σ : MachineState) (p : Pointer) :
    (σ.doMutBorrow p).owner = σ.owner := by rfl

@[simp]
theorem MachineState.doMutBorrow_nextAddr (σ : MachineState) (p : Pointer) :
    (σ.doMutBorrow p).nextAddr = σ.nextAddr := by rfl

@[simp]
theorem MachineState.doMutBorrow_nextProv (σ : MachineState) (p : Pointer) :
    (σ.doMutBorrow p).nextProv = σ.nextProv + 1 := by rfl

@[simp]
theorem MachineState.doMutBorrow_perm (σ : MachineState) (p : Pointer) :
    (σ.doMutBorrow p).perm =
      (σ.perm - Finsupp.single p 1) + Finsupp.single (σ.freshMutPtr p.address) 1 := by rfl

@[simp]
theorem MachineState.doMutBorrow_borrows (σ : MachineState) (p : Pointer) :
    (σ.doMutBorrow p).borrows =
      σ.borrows + Finsupp.single (σ.freshMutPtr p.address, p) 1 := by rfl

@[simp]
theorem MachineState.doShrBorrow_mem (σ : MachineState) (p : Pointer) (q : ℚ≥0) :
    (σ.doShrBorrow p q).mem = σ.mem := by rfl

@[simp]
theorem MachineState.doShrBorrow_owner (σ : MachineState) (p : Pointer) (q : ℚ≥0) :
    (σ.doShrBorrow p q).owner = σ.owner := by rfl

@[simp]
theorem MachineState.doShrBorrow_nextAddr (σ : MachineState) (p : Pointer) (q : ℚ≥0) :
    (σ.doShrBorrow p q).nextAddr = σ.nextAddr := by rfl

@[simp]
theorem MachineState.doShrBorrow_nextProv (σ : MachineState) (p : Pointer) (q : ℚ≥0) :
    (σ.doShrBorrow p q).nextProv = σ.nextProv + 1 := by rfl

@[simp]
theorem MachineState.doShrBorrow_perm (σ : MachineState) (p : Pointer) (q : ℚ≥0) :
    (σ.doShrBorrow p q).perm =
      (σ.perm - Finsupp.single p (q / (2 : ℚ≥0))) +
        Finsupp.single (σ.freshShrPtr p.address) (q / (2 : ℚ≥0)) := by rfl

@[simp]
theorem MachineState.doShrBorrow_borrows (σ : MachineState) (p : Pointer) (q : ℚ≥0) :
    (σ.doShrBorrow p q).borrows =
      σ.borrows + Finsupp.single (σ.freshShrPtr p.address, p) (q / (2 : ℚ≥0)) := by rfl

@[simp]
theorem MachineState.endBorrow_mem (σ : MachineState) (p' p : Pointer) (q : ℚ≥0) :
    (σ.endBorrow p' p q).mem = σ.mem := by rfl

@[simp]
theorem MachineState.endBorrow_owner (σ : MachineState) (p' p : Pointer) (q : ℚ≥0) :
    (σ.endBorrow p' p q).owner = σ.owner := by rfl

@[simp]
theorem MachineState.endBorrow_nextAddr (σ : MachineState) (p' p : Pointer) (q : ℚ≥0) :
    (σ.endBorrow p' p q).nextAddr = σ.nextAddr := by rfl

@[simp]
theorem MachineState.endBorrow_nextProv (σ : MachineState) (p' p : Pointer) (q : ℚ≥0) :
    (σ.endBorrow p' p q).nextProv = σ.nextProv := by rfl

@[simp]
theorem MachineState.endBorrow_perm (σ : MachineState) (p' p : Pointer) (q : ℚ≥0) :
    (σ.endBorrow p' p q).perm = (σ.perm - Finsupp.single p' q) + Finsupp.single p q := by rfl

@[simp]
theorem MachineState.endBorrow_borrows (σ : MachineState) (p' p : Pointer) (q : ℚ≥0) :
    (σ.endBorrow p' p q).borrows = σ.borrows - Finsupp.single (p', p) q := by rfl

/-! ### Flow-Sum Update Lemmas and `toFractionalHeap` Evaluation -/

private theorem inBorrow_add_single (b : (Pointer × Pointer) →₀ ℚ≥0)
    (x y p : Pointer) (q : ℚ≥0) :
    (b + Finsupp.single (x, y) q).sum (fun pair r ↦ if pair.2 = p then r else 0) =
      b.sum (fun pair r ↦ if pair.2 = p then r else 0) + (if y = p then q else 0) := by
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> simp)]
  rw [Finsupp.sum_single_index (by simp)]

private theorem outBorrow_add_single (b : (Pointer × Pointer) →₀ ℚ≥0)
    (x y p : Pointer) (q : ℚ≥0) :
    (b + Finsupp.single (x, y) q).sum (fun pair r ↦ if pair.1 = p then r else 0) =
      b.sum (fun pair r ↦ if pair.1 = p then r else 0) + (if x = p then q else 0) := by
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> simp)]
  rw [Finsupp.sum_single_index (by simp)]

private theorem finsupp_sub_add_single {α : Type*}
    (f : α →₀ ℚ≥0) (x : α) (q : ℚ≥0) (hle : q ≤ f x) :
    (f - Finsupp.single x q) + Finsupp.single x q = f := by
  classical
  refine Finsupp.ext fun y ↦ ?_
  rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  by_cases h : x = y
  · subst h
    simp [tsub_add_cancel_of_le hle]
  · simp [h]

/-- Incoming borrow weight after `doMutBorrow p`. -/
theorem MachineState.inBorrow_doMutBorrow (σ : MachineState) (p r : Pointer) :
    (σ.doMutBorrow p).inBorrow r = σ.inBorrow r + (if p = r then 1 else 0) := by
  unfold MachineState.inBorrow
  rw [MachineState.doMutBorrow_borrows]
  exact inBorrow_add_single σ.borrows (σ.freshMutPtr p.address) p r 1

/-- Outgoing borrow weight after `doMutBorrow p`. -/
theorem MachineState.outBorrow_doMutBorrow (σ : MachineState) (p r : Pointer) :
    (σ.doMutBorrow p).outBorrow r =
      σ.outBorrow r + (if σ.freshMutPtr p.address = r then 1 else 0) := by
  unfold MachineState.outBorrow
  rw [MachineState.doMutBorrow_borrows]
  exact outBorrow_add_single σ.borrows (σ.freshMutPtr p.address) p r 1

/-- Incoming borrow weight after `doShrBorrow p q`. -/
theorem MachineState.inBorrow_doShrBorrow (σ : MachineState) (p r : Pointer) (q : ℚ≥0) :
    (σ.doShrBorrow p q).inBorrow r = σ.inBorrow r + (if p = r then q / (2 : ℚ≥0) else 0) := by
  unfold MachineState.inBorrow
  rw [MachineState.doShrBorrow_borrows]
  exact inBorrow_add_single σ.borrows (σ.freshShrPtr p.address) p r (q / (2 : ℚ≥0))

/-- Outgoing borrow weight after `doShrBorrow p q`. -/
theorem MachineState.outBorrow_doShrBorrow (σ : MachineState) (p r : Pointer) (q : ℚ≥0) :
    (σ.doShrBorrow p q).outBorrow r =
      σ.outBorrow r + (if σ.freshShrPtr p.address = r then q / (2 : ℚ≥0) else 0) := by
  unfold MachineState.outBorrow
  rw [MachineState.doShrBorrow_borrows]
  exact outBorrow_add_single σ.borrows (σ.freshShrPtr p.address) p r (q / (2 : ℚ≥0))

/-- Incoming borrow balance equation for `endBorrow p' p q`. -/
theorem MachineState.inBorrow_endBorrow_add (σ : MachineState) {p' p : Pointer} (r : Pointer)
    {q : ℚ≥0} (hbor : q ≤ σ.borrows (p', p)) :
    (σ.endBorrow p' p q).inBorrow r + (if p = r then q else 0) = σ.inBorrow r := by
  unfold MachineState.inBorrow
  rw [MachineState.endBorrow_borrows]
  have h := inBorrow_add_single (σ.borrows - Finsupp.single (p', p) q) p' p r q
  rw [finsupp_sub_add_single σ.borrows (p', p) q hbor] at h
  exact h.symm

/-- Outgoing borrow balance equation for `endBorrow p' p q`. -/
theorem MachineState.outBorrow_endBorrow_add (σ : MachineState) {p' p : Pointer} (r : Pointer)
    {q : ℚ≥0} (hbor : q ≤ σ.borrows (p', p)) :
    (σ.endBorrow p' p q).outBorrow r + (if p' = r then q else 0) = σ.outBorrow r := by
  unfold MachineState.outBorrow
  rw [MachineState.endBorrow_borrows]
  have h := outBorrow_add_single (σ.borrows - Finsupp.single (p', p) q) p' p r q
  rw [finsupp_sub_add_single σ.borrows (p', p) q hbor] at h
  exact h.symm

/-- Pointwise evaluation of `toFractionalHeap` at a `Chunk.pointsTo` chunk. -/
theorem MachineState.toFractionalHeap_pointsTo (σ : MachineState) (p : Pointer) (v : Value) :
    σ.toFractionalHeap (.pointsTo p v) =
      if σ.mem p.address = some v then σ.perm p else 0 := by
  unfold MachineState.toFractionalHeap
  rw [Finsupp.add_apply, Finsupp.sum_apply, Finsupp.sum_apply]
  have hbor :
      σ.borrows.sum (fun pair q ↦ (Finsupp.single (Chunk.refEnd pair.1 pair.2) q)
        (Chunk.pointsTo p v)) = 0 := by
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun pair _ ↦ ?_
    simp
  rw [hbor, add_zero, Finsupp.sum]
  by_cases hp : p ∈ σ.perm.support
  · rw [Finset.sum_eq_single p]
    · cases hmem : σ.mem p.address with
      | none => simp
      | some w =>
        by_cases hvw : w = v
        · subst hvw
          simp
        · simp [hvw]
    · intro x _ hxp
      cases σ.mem x.address with
      | none => simp
      | some w =>
        have hne : Chunk.pointsTo x w ≠ Chunk.pointsTo p v := by
          intro h; cases h; exact hxp rfl
        simp [hne]
    · intro hnot; exact (hnot hp).elim
  · have hzero : σ.perm p = 0 := by simpa [Finsupp.mem_support_iff] using hp
    rw [Finset.sum_eq_zero]
    · simp [hzero]
    · intro x hx
      have hxp : x ≠ p := fun h ↦ hp (h ▸ hx)
      cases σ.mem x.address with
      | none => simp
      | some w =>
        have hne : Chunk.pointsTo x w ≠ Chunk.pointsTo p v := by
          intro h; cases h; exact hxp rfl
        simp [hne]

/-- Pointwise evaluation of `toFractionalHeap` at a `Chunk.refEnd` chunk. -/
theorem MachineState.toFractionalHeap_refEnd (σ : MachineState) (p' p : Pointer) :
    σ.toFractionalHeap (.refEnd p' p) = σ.borrows (p', p) := by
  unfold MachineState.toFractionalHeap
  rw [Finsupp.add_apply, Finsupp.sum_apply, Finsupp.sum_apply]
  have hpts :
      σ.perm.sum (fun x q ↦
        (match σ.mem x.address with
        | some v => Finsupp.single (Chunk.pointsTo x v) q
        | none => 0) (Chunk.refEnd p' p)) = 0 := by
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    cases σ.mem x.address with
    | none => simp
    | some v => simp
  rw [hpts, zero_add, Finsupp.sum]
  by_cases hmem : (p', p) ∈ σ.borrows.support
  · rw [Finset.sum_eq_single (p', p)]
    · simp
    · intro pair _ hne
      have hne' : Chunk.refEnd pair.1 pair.2 ≠ Chunk.refEnd p' p := by
        intro h
        cases h
        exact hne rfl
      simp [hne']
    · intro hnot; exact (hnot hmem).elim
  · have hzero : σ.borrows (p', p) = 0 := by simpa [Finsupp.mem_support_iff] using hmem
    rw [Finset.sum_eq_zero]
    · exact hzero.symm
    · intro pair hpair
      have hne : pair ≠ (p', p) := fun h ↦ hmem (h ▸ hpair)
      have hne' : Chunk.refEnd pair.1 pair.2 ≠ Chunk.refEnd p' p := by
        intro h
        cases h
        exact hne rfl
      simp [hne']

/-- The empty initial state has the empty fractional heap `0`. -/
@[simp]
theorem MachineState.empty_toFractionalHeap : MachineState.empty.toFractionalHeap = 0 := by
  refine Finsupp.ext fun c ↦ ?_
  cases c with
  | pointsTo p v =>
    rw [MachineState.toFractionalHeap_pointsTo]
    simp [MachineState.empty]
  | refEnd p' p =>
    rw [MachineState.toFractionalHeap_refEnd]
    simp [MachineState.empty]

/-- The empty initial state is well-formed. -/
theorem MachineState.empty_wf : MachineState.empty.WF where
  mem_iff_owner a := by simp [MachineState.empty]
  mem_lt_nextAddr a v h := by simp [MachineState.empty] at h
  owner_spec a p h := by simp [MachineState.empty] at h
  perm_spec p h := by simp [MachineState.empty] at h
  borrows_spec p' p h := by simp [MachineState.empty] at h
  kirchhoff p := by simp [MachineState.empty, MachineState.inBorrow, MachineState.outBorrow]
  outBorrow_le_one p := by simp [MachineState.empty, MachineState.outBorrow]
  shared_outBorrow_lt_one p _ := by simp [MachineState.empty, MachineState.outBorrow]

private theorem borrow_le_inBorrow (σ : MachineState) (p' p : Pointer) :
    σ.borrows (p', p) ≤ σ.inBorrow p := by
  unfold MachineState.inBorrow
  rw [Finsupp.sum]
  by_cases hm : (p', p) ∈ σ.borrows.support
  · have hle := Finset.single_le_sum (s := σ.borrows.support)
      (f := fun pair ↦ if pair.2 = p then σ.borrows pair else 0)
      (fun _ _ ↦ zero_le) hm
    simpa using hle
  · have hz : σ.borrows (p', p) = 0 := by simpa [Finsupp.mem_support_iff] using hm
    rw [hz]
    exact zero_le

private theorem borrow_le_outBorrow (σ : MachineState) (p' p : Pointer) :
    σ.borrows (p', p) ≤ σ.outBorrow p' := by
  unfold MachineState.outBorrow
  rw [Finsupp.sum]
  by_cases hm : (p', p) ∈ σ.borrows.support
  · have hle := Finset.single_le_sum (s := σ.borrows.support)
      (f := fun pair ↦ if pair.1 = p' then σ.borrows pair else 0)
      (fun _ _ ↦ zero_le) hm
    simpa using hle
  · have hz : σ.borrows (p', p) = 0 := by simpa [Finsupp.mem_support_iff] using hm
    rw [hz]
    exact zero_le

/-! ### Conservation and Aliasing Consequences of `MachineState.WF` -/

/-- Exact permission-mass conservation per address: summing Kirchhoff's borrow-flow equation
cancels internal borrow edges and gives total points-to weight `1` at every allocated address
and `0` at every unallocated address. -/
theorem MachineState.WF.addrMass_eq {σ : MachineState} (hσ : σ.WF) (a : ℕ) :
    σ.addrMass a = if (σ.owner a).isSome then 1 else 0 := by
  classical
  let S : Finset Pointer :=
    (σ.perm.support.filter fun p ↦ p.address = a) ∪
    ((σ.borrows.support.image Prod.fst).filter fun p ↦ p.address = a) ∪
    ((σ.borrows.support.image Prod.snd).filter fun p ↦ p.address = a) ∪
    (σ.owner a).toFinset
  have hS_addr : ∀ p ∈ S, p.address = a := by
    intro p hp
    simp only [S, Finset.mem_union, Finset.mem_filter, Option.mem_toFinset] at hp
    rcases hp with (((h | h) | h) | h)
    · exact h.2
    · exact h.2
    · exact h.2
    · exact (hσ.owner_spec a p h).2.1
  have hsum_k :
      (∑ p ∈ S, σ.perm p) + (∑ p ∈ S, σ.inBorrow p) =
        (∑ p ∈ S, σ.outBorrow p) +
          (∑ p ∈ S, if σ.owner p.address = some p then (1 : ℚ≥0) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ hσ.kirchhoff p
  have hperm_sum : ∑ p ∈ S, σ.perm p = σ.addrMass a := by
    unfold MachineState.addrMass
    rw [Finsupp.sum, ← Finset.sum_filter]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl hp))
    · intro p hp hnot
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, not_and] at hnot
      by_contra hne
      exact hnot hne (hS_addr p hp)
  have hin_sum :
      ∑ p ∈ S, σ.inBorrow p =
        ∑ pair ∈ σ.borrows.support, if pair.1.address = a then σ.borrows pair else 0 := by
    unfold MachineState.inBorrow
    simp_rw [Finsupp.sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun pair hpair ↦ ?_
    have hpos : 0 < σ.borrows pair :=
      pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hpair)
    have had : pair.1.address = pair.2.address := (hσ.borrows_spec pair.1 pair.2 hpos).2.1
    rw [had]
    by_cases ha : pair.2.address = a
    · have hmem : pair.2 ∈ S := by
        simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
        exact Or.inl (Or.inr ⟨⟨pair, hpair, rfl⟩, ha⟩)
      simp [ha, hmem]
    · have hnot : pair.2 ∉ S := fun hm ↦ ha (hS_addr pair.2 hm)
      simp [ha, hnot]
  have hout_sum :
      ∑ p ∈ S, σ.outBorrow p =
        ∑ pair ∈ σ.borrows.support, if pair.1.address = a then σ.borrows pair else 0 := by
    unfold MachineState.outBorrow
    simp_rw [Finsupp.sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun pair hpair ↦ ?_
    by_cases ha : pair.1.address = a
    · have hmem : pair.1 ∈ S := by
        simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
        exact Or.inl (Or.inl (Or.inr ⟨⟨pair, hpair, rfl⟩, ha⟩))
      simp [ha, hmem]
    · have hnot : pair.1 ∉ S := fun hm ↦ ha (hS_addr pair.1 hm)
      simp [ha, hnot]
  have hown_sum :
      (∑ p ∈ S, if σ.owner p.address = some p then (1 : ℚ≥0) else 0) =
        if (σ.owner a).isSome then 1 else 0 := by
    cases hown : σ.owner a with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [hS_addr p hp, hown]
      simp
    | some p₀ =>
      simp only [Option.isSome_some, ↓reduceIte]
      have hp₀ : p₀ ∈ S := by
        simp only [S, Finset.mem_union, Option.mem_toFinset]
        exact Or.inr hown
      rw [Finset.sum_eq_single p₀]
      · rw [hS_addr p₀ hp₀, hown]
        simp
      · intro p hp hne
        rw [hS_addr p hp, hown]
        simp [Ne.symm hne]
      · intro hnot; exact (hnot hp₀).elim
  rw [hperm_sum, hin_sum, hout_sum, hown_sum] at hsum_k
  rw [add_comm (∑ pair ∈ σ.borrows.support, _)] at hsum_k
  exact add_right_cancel hsum_k

/-- Every pointer's active permission is bounded above by the total mass at its address. -/
theorem MachineState.perm_le_addrMass (σ : MachineState) (p : Pointer) :
    σ.perm p ≤ σ.addrMass p.address := by
  unfold MachineState.addrMass
  rw [Finsupp.sum]
  by_cases hm : p ∈ σ.perm.support
  · have hle := Finset.single_le_sum (s := σ.perm.support)
      (f := fun q ↦ if q.address = p.address then σ.perm q else 0)
      (fun _ _ ↦ zero_le) hm
    simpa using hle
  · have hz : σ.perm p = 0 := by simpa [Finsupp.mem_support_iff] using hm
    rw [hz]
    exact zero_le

/-- In any well-formed state, every pointer holds permission at most `1`. -/
theorem MachineState.WF.perm_le_one {σ : MachineState} (hσ : σ.WF) (p : Pointer) :
    σ.perm p ≤ 1 := by
  have h1 := σ.perm_le_addrMass p
  rw [hσ.addrMass_eq p.address] at h1
  split_ifs at h1
  · exact h1
  · exact le_trans h1 zero_le_one

/-- In any well-formed state, the canonical fractional heap satisfies `Valid` (`≤ 1` on every
chunk). -/
theorem MachineState.WF.toFractionalHeap_valid {σ : MachineState} (hσ : σ.WF) :
    σ.toFractionalHeap.Valid := by
  intro c
  cases c with
  | pointsTo p v =>
    rw [MachineState.toFractionalHeap_pointsTo]
    split_ifs
    · exact hσ.perm_le_one p
    · exact zero_le_one
  | refEnd p' p =>
    rw [MachineState.toFractionalHeap_refEnd]
    exact le_trans (borrow_le_outBorrow σ p' p) (hσ.outBorrow_le_one p')

/-- Whenever a pointer `p` holds full permission `1`, every other pointer at the same address
holds permission `0`. -/
theorem MachineState.WF.perm_one_others_zero {σ : MachineState} (hσ : σ.WF) {p : Pointer}
    (h1 : σ.perm p = 1) {q : Pointer} (haddr : q.address = p.address) (hne : q ≠ p) :
    σ.perm q = 0 := by
  by_contra hnz
  have hp_mem : p ∈ σ.perm.support := Finsupp.mem_support_iff.mpr (by rw [h1]; exact one_ne_zero)
  have hq_mem : q ∈ σ.perm.support := Finsupp.mem_support_iff.mpr hnz
  have hsub : ({p, q} : Finset Pointer) ⊆ σ.perm.support := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle :
      (∑ x ∈ ({p, q} : Finset Pointer), if x.address = p.address then σ.perm x else 0) ≤
        σ.addrMass p.address := by
    unfold MachineState.addrMass
    rw [Finsupp.sum]
    exact Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair (Ne.symm hne), hσ.addrMass_eq] at hle
  simp only [↓reduceIte, haddr, h1] at hle
  have hqpos : 0 < σ.perm q := pos_iff_ne_zero.mpr hnz
  split_ifs at hle <;> (qify at hle hqpos; linarith)

/-- An owning pointer never borrows from another pointer (`outBorrow = 0`). -/
theorem MachineState.WF.owning_outBorrow_zero {σ : MachineState} (hσ : σ.WF) {p : Pointer}
    (hown : p.isOwning) : σ.outBorrow p = 0 := by
  unfold MachineState.outBorrow
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun pair hpair ↦ ?_
  have hpos : 0 < σ.borrows pair := pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hpair)
  have hnot := (hσ.borrows_spec pair.1 pair.2 hpos).2.2.1
  by_cases h : pair.1 = p
  · subst h; exact (hnot hown).elim
  · simp [h]

/-- In any well-formed state, `perm p + inBorrow p ≤ 1` for every pointer `p`. -/
theorem MachineState.WF.perm_add_inBorrow_le_one {σ : MachineState} (hσ : σ.WF) (p : Pointer) :
    σ.perm p + σ.inBorrow p ≤ 1 := by
  rw [hσ.kirchhoff p]
  by_cases hown : σ.owner p.address = some p
  · have ho : p.isOwning := (hσ.owner_spec p.address p hown).1
    simp [hown, hσ.owning_outBorrow_zero ho]
  · simp [hown, hσ.outBorrow_le_one p]

/-- Shared references can never hold full permission `1` in any well-formed state. -/
theorem MachineState.WF.shared_perm_lt_one {σ : MachineState} (hσ : σ.WF) {p : Pointer}
    (hshr : p.isSharedRef) : σ.perm p < 1 := by
  have hnot_own : σ.owner p.address ≠ some p := by
    intro h
    exact Pointer.not_isSharedRef_of_isOwning (hσ.owner_spec p.address p h).1 hshr
  have hk := hσ.kirchhoff p
  simp only [hnot_own, ↓reduceIte, add_zero] at hk
  calc
    σ.perm p ≤ σ.perm p + σ.inBorrow p := le_self_add
    _ = σ.outBorrow p := hk
    _ < 1 := hσ.shared_outBorrow_lt_one p hshr

/-- Whenever any borrow `(p', p)` of `p` is active (`0 < σ.borrows (p', p)`), the lender `p`
cannot hold full permission `1` (`σ.perm p < 1`). -/
theorem MachineState.WF.live_borrow_lender_perm_lt_one {σ : MachineState} (hσ : σ.WF)
    {p' p : Pointer} (hb : 0 < σ.borrows (p', p)) : σ.perm p < 1 := by
  have hin : 0 < σ.inBorrow p := lt_of_lt_of_le hb (borrow_le_inBorrow σ p' p)
  have hle : σ.perm p + σ.inBorrow p ≤ 1 := hσ.perm_add_inBorrow_le_one p
  qify at hin hle ⊢
  linarith

/-- Any owning pointer with positive permission is the unique owning root of its address. -/
theorem MachineState.WF.owning_eq_owner_of_perm_pos {σ : MachineState} (hσ : σ.WF) {p : Pointer}
    (hown : p.isOwning) (hpos : 0 < σ.perm p) : σ.owner p.address = some p := by
  by_contra hne
  have hk := hσ.kirchhoff p
  simp only [hne, ↓reduceIte, hσ.owning_outBorrow_zero hown, add_zero] at hk
  have hin0 : (0 : ℚ≥0) ≤ σ.inBorrow p := zero_le
  qify at hk hpos hin0
  linarith

/-- If an owning pointer `p` holds full permission `1`, then there are zero active borrow edges
at address `p.address`. -/
theorem MachineState.WF.owning_perm_one_no_borrows {σ : MachineState} (hσ : σ.WF) {p : Pointer}
    (hown : p.isOwning) (h1 : σ.perm p = 1) :
    ∀ p₁ p₂, p₁.address = p.address → σ.borrows (p₁, p₂) = 0 := by
  have hroot : σ.owner p.address = some p :=
    hσ.owning_eq_owner_of_perm_pos hown (by rw [h1]; exact zero_lt_one)
  have hout_zero :
      ∀ k : ℕ, ∀ q : Pointer,
        q.address = p.address → σ.nextProv - q.prov.id ≤ k → σ.outBorrow q = 0 := by
    intro k
    induction k with
    | zero =>
      intro q _ hle
      unfold MachineState.outBorrow
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun pair hpair ↦ ?_
      have hpos : 0 < σ.borrows pair := pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hpair)
      have hlt : pair.1.prov.id < σ.nextProv := (hσ.borrows_spec pair.1 pair.2 hpos).2.2.2.2
      by_cases h : pair.1 = q
      · subst h; omega
      · simp [h]
    | succ k ih =>
      intro q haddr hle
      by_cases hqp : q = p
      · subst hqp
        exact hσ.owning_outBorrow_zero hown
      · have hnot_owner : σ.owner q.address ≠ some q := by
          rw [haddr, hroot]
          intro h
          exact hqp (Option.some.inj h).symm
        have hperm_q : σ.perm q = 0 := hσ.perm_one_others_zero h1 haddr hqp
        have hin_q : σ.inBorrow q = 0 := by
          unfold MachineState.inBorrow
          rw [Finsupp.sum]
          refine Finset.sum_eq_zero fun pair hpair ↦ ?_
          have hpos : 0 < σ.borrows pair := pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hpair)
          by_cases h2 : pair.2 = q
          · exfalso
            have hspec := hσ.borrows_spec pair.1 pair.2 hpos
            have hr_addr : pair.1.address = p.address := by rw [hspec.2.1, h2, haddr]
            have hr_lt : pair.2.prov.id < pair.1.prov.id := hspec.2.2.2.1
            have hr_bound : σ.nextProv - pair.1.prov.id ≤ k := by
              rw [h2] at hr_lt
              have := hspec.2.2.2.2
              omega
            have hzr := ih pair.1 hr_addr hr_bound
            have hle_out := borrow_le_outBorrow σ pair.1 pair.2
            rw [hzr] at hle_out
            exact not_lt_of_ge hle_out hpos
          · simp [h2]
        have hk := hσ.kirchhoff q
        simp only [hnot_owner, ↓reduceIte, add_zero, hperm_q, hin_q] at hk
        exact hk.symm
  intro p₁ p₂ haddr
  have hz := hout_zero σ.nextProv p₁ haddr (Nat.sub_le _ _)
  have hle := borrow_le_outBorrow σ p₁ p₂
  rw [hz] at hle
  exact le_antisymm hle zero_le

/-- A pointer with provenance id `≥ nextProv` has permission `0`. -/
theorem MachineState.WF.fresh_perm_zero {σ : MachineState} (hσ : σ.WF) {p : Pointer}
    (hid : σ.nextProv ≤ p.prov.id) : σ.perm p = 0 := by
  by_contra hne
  have hlt := (hσ.perm_spec p (pos_iff_ne_zero.mpr hne)).2
  omega

/-- A pointer with provenance id `≥ nextProv` has incoming borrow weight `0`. -/
theorem MachineState.WF.fresh_inBorrow_zero {σ : MachineState} (hσ : σ.WF) {p : Pointer}
    (hid : σ.nextProv ≤ p.prov.id) : σ.inBorrow p = 0 := by
  unfold MachineState.inBorrow
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun pair hpair ↦ ?_
  have hpos : 0 < σ.borrows pair := pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hpair)
  have hspec := hσ.borrows_spec pair.1 pair.2 hpos
  by_cases h : pair.2 = p
  · subst h; omega
  · simp [h]

/-- A pointer with provenance id `≥ nextProv` has outgoing borrow weight `0`. -/
theorem MachineState.WF.fresh_outBorrow_zero {σ : MachineState} (hσ : σ.WF) {p : Pointer}
    (hid : σ.nextProv ≤ p.prov.id) : σ.outBorrow p = 0 := by
  unfold MachineState.outBorrow
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun pair hpair ↦ ?_
  have hpos : 0 < σ.borrows pair := pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hpair)
  have hspec := hσ.borrows_spec pair.1 pair.2 hpos
  by_cases h : pair.1 = p
  · subst h; omega
  · simp [h]

/-- A pointer with provenance id `≥ nextProv` is not the owning root of any address. -/
theorem MachineState.WF.fresh_owner_ne {σ : MachineState} (hσ : σ.WF) {p : Pointer}
    (hid : σ.nextProv ≤ p.prov.id) : σ.owner p.address ≠ some p := by
  intro h
  have hlt := (hσ.owner_spec p.address p h).2.2
  omega

/-! ### Preservation for `alloc`, `dealloc`, and `writeAddr` -/

/-- Allocation `new(v)` preserves well-formedness. -/
theorem MachineState.WF.alloc {σ : MachineState} (hσ : σ.WF) (v : Value) :
    (σ.alloc v).WF := by
  have hmem_fresh : σ.mem σ.nextAddr = none := by
    cases hm : σ.mem σ.nextAddr with
    | none => rfl
    | some w => exact absurd (hσ.mem_lt_nextAddr σ.nextAddr w hm) (Nat.lt_irrefl _)
  have hown_fresh : σ.owner σ.nextAddr = none := by
    cases ho : σ.owner σ.nextAddr with
    | none => rfl
    | some p =>
      have h1 : (σ.mem σ.nextAddr).isSome := (hσ.mem_iff_owner σ.nextAddr).mpr (by simp [ho])
      simp [hmem_fresh] at h1
  refine
    { mem_iff_owner := fun a ↦ ?_
      mem_lt_nextAddr := fun a w hw ↦ ?_
      owner_spec := fun a p hp ↦ ?_
      perm_spec := fun p hp ↦ ?_
      borrows_spec := fun p' p hp ↦ ?_
      kirchhoff := fun p ↦ ?_
      outBorrow_le_one := fun p ↦ hσ.outBorrow_le_one p
      shared_outBorrow_lt_one := fun p hs ↦ hσ.shared_outBorrow_lt_one p hs }
  · simp only [MachineState.alloc]
    by_cases ha : a = σ.nextAddr
    · subst ha; simp
    · simp [Function.update_of_ne ha, hσ.mem_iff_owner a]
  · simp only [MachineState.alloc] at hw ⊢
    by_cases ha : a = σ.nextAddr
    · omega
    · rw [Function.update_of_ne ha] at hw
      exact Nat.lt_succ_of_lt (hσ.mem_lt_nextAddr a w hw)
  · simp only [MachineState.alloc] at hp ⊢
    by_cases ha : a = σ.nextAddr
    · subst ha
      rw [Function.update_self] at hp
      cases hp
      exact ⟨σ.freshOwningPtr_isOwning, rfl, by simp⟩
    · rw [Function.update_of_ne ha] at hp
      have hs := hσ.owner_spec a p hp
      exact ⟨hs.1, hs.2.1, Nat.lt_succ_of_lt hs.2.2⟩
  · simp only [MachineState.alloc, Finsupp.add_apply, Finsupp.single_apply] at hp ⊢
    by_cases hpf : σ.freshOwningPtr = p
    · subst hpf
      simp
    · simp only [hpf, ↓reduceIte, add_zero] at hp
      have hs := hσ.perm_spec p hp
      have hne : p.address ≠ σ.nextAddr := by
        intro heq
        rw [heq, hmem_fresh] at hs
        simp at hs
      rw [Function.update_of_ne hne]
      exact ⟨hs.1, Nat.lt_succ_of_lt hs.2⟩
  · simp only [MachineState.alloc] at hp ⊢
    have hs := hσ.borrows_spec p' p hp
    have hne : p'.address ≠ σ.nextAddr := by
      intro heq
      rw [heq, hmem_fresh] at hs
      simp at hs
    rw [Function.update_of_ne hne]
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, Nat.lt_succ_of_lt hs.2.2.2.2⟩
  · simp only [MachineState.alloc, MachineState.inBorrow, MachineState.outBorrow,
      Finsupp.add_apply, Finsupp.single_apply]
    by_cases hpf : σ.freshOwningPtr = p
    · subst hpf
      have hp0 := hσ.fresh_perm_zero (p := σ.freshOwningPtr) (by simp)
      have hin0 := hσ.fresh_inBorrow_zero (p := σ.freshOwningPtr) (by simp)
      have hout0 := hσ.fresh_outBorrow_zero (p := σ.freshOwningPtr) (by simp)
      simp only [MachineState.inBorrow, MachineState.outBorrow] at hin0 hout0
      simp [hp0, hin0, hout0]
    · simp only [hpf, ↓reduceIte, add_zero]
      have hk := hσ.kirchhoff p
      simp only [MachineState.inBorrow, MachineState.outBorrow] at hk
      rw [hk]
      by_cases ha : p.address = σ.nextAddr
      · have hne' : some σ.freshOwningPtr ≠ some p := fun h ↦ hpf (Option.some.inj h)
        simp [ha, hown_fresh, hne']
      · simp [Function.update_of_ne ha]

/-- Fractional heap produced by `alloc v`. -/
theorem MachineState.WF.alloc_toFractionalHeap {σ : MachineState} (hσ : σ.WF) (v : Value) :
    (σ.alloc v).toFractionalHeap =
      Finsupp.single (.pointsTo σ.freshOwningPtr v) 1 + σ.toFractionalHeap := by
  have hmem_fresh : σ.mem σ.nextAddr = none := by
    cases hm : σ.mem σ.nextAddr with
    | none => rfl
    | some w => exact absurd (hσ.mem_lt_nextAddr σ.nextAddr w hm) (Nat.lt_irrefl _)
  refine Finsupp.ext fun c ↦ ?_
  cases c with
  | pointsTo p w =>
    rw [MachineState.toFractionalHeap_pointsTo, Finsupp.add_apply,
      MachineState.toFractionalHeap_pointsTo, Finsupp.single_apply]
    simp only [MachineState.alloc, Finsupp.add_apply, Finsupp.single_apply]
    by_cases hp : σ.freshOwningPtr = p
    · subst hp
      have hp0 := hσ.fresh_perm_zero (p := σ.freshOwningPtr) (by simp)
      by_cases hvw : v = w
      · subst hvw; simp [hmem_fresh, hp0]
      · have hne : Chunk.pointsTo σ.freshOwningPtr v ≠ Chunk.pointsTo σ.freshOwningPtr w := by
          intro h; cases h; exact hvw rfl
        simp [hmem_fresh, hvw, hne]
    · have hne_c : Chunk.pointsTo σ.freshOwningPtr v ≠ Chunk.pointsTo p w := by
        intro h; cases h; exact hp rfl
      simp only [hne_c, ↓reduceIte, zero_add, hp, add_zero]
      by_cases ha : p.address = σ.nextAddr
      · have hpz : σ.perm p = 0 := by
          by_contra hnz
          have hm := (hσ.perm_spec p (pos_iff_ne_zero.mpr hnz)).1
          rw [ha, hmem_fresh] at hm
          simp at hm
        simp [ha, hmem_fresh, hpz]
      · simp [Function.update_of_ne ha]
  | refEnd p' p =>
    rw [MachineState.toFractionalHeap_refEnd, Finsupp.add_apply,
      MachineState.toFractionalHeap_refEnd, Finsupp.single_apply]
    simp [MachineState.alloc]

/-- Deallocation `free(p)` preserves well-formedness. -/
theorem MachineState.WF.dealloc {σ : MachineState} (hσ : σ.WF) {p : Pointer}
    (hown : p.isOwning) (h1 : σ.perm p = 1) : (σ.dealloc p).WF := by
  have hroot : σ.owner p.address = some p :=
    hσ.owning_eq_owner_of_perm_pos hown (by rw [h1]; exact zero_lt_one)
  have hnob := hσ.owning_perm_one_no_borrows hown h1
  refine
    { mem_iff_owner := fun a ↦ ?_
      mem_lt_nextAddr := fun a v hv ↦ ?_
      owner_spec := fun a q hq ↦ ?_
      perm_spec := fun q hq ↦ ?_
      borrows_spec := fun p' q hq ↦ ?_
      kirchhoff := fun q ↦ ?_
      outBorrow_le_one := fun q ↦ hσ.outBorrow_le_one q
      shared_outBorrow_lt_one := fun q hs ↦ hσ.shared_outBorrow_lt_one q hs }
  · simp only [MachineState.dealloc]
    by_cases ha : a = p.address
    · subst ha; simp
    · simp [Function.update_of_ne ha, hσ.mem_iff_owner a]
  · simp only [MachineState.dealloc] at hv ⊢
    by_cases ha : a = p.address
    · subst ha; simp at hv
    · rw [Function.update_of_ne ha] at hv
      exact hσ.mem_lt_nextAddr a v hv
  · simp only [MachineState.dealloc] at hq ⊢
    by_cases ha : a = p.address
    · subst ha; simp at hq
    · rw [Function.update_of_ne ha] at hq
      exact hσ.owner_spec a q hq
  · simp only [MachineState.dealloc, Finsupp.tsub_apply, Finsupp.single_apply] at hq ⊢
    by_cases hqp : p = q
    · subst hqp
      simp [h1] at hq
    · simp only [hqp, ↓reduceIte, tsub_zero] at hq
      have hne_addr : q.address ≠ p.address := by
        intro heq
        have hz := hσ.perm_one_others_zero h1 heq (Ne.symm hqp)
        rw [hz] at hq
        exact (lt_irrefl 0) hq
      rw [Function.update_of_ne hne_addr]
      exact hσ.perm_spec q hq
  · simp only [MachineState.dealloc] at hq ⊢
    have hne_addr : p'.address ≠ p.address := by
      intro heq
      rw [hnob p' q heq] at hq
      exact (lt_irrefl 0) hq
    rw [Function.update_of_ne hne_addr]
    exact hσ.borrows_spec p' q hq
  · simp only [MachineState.dealloc, MachineState.inBorrow, MachineState.outBorrow,
      Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hqp : p = q
    · subst hqp
      have hin : σ.inBorrow p = 0 := by
        have hk := hσ.kirchhoff p
        simp only [h1, hroot, ↓reduceIte, hσ.owning_outBorrow_zero hown, zero_add] at hk
        qify at hk ⊢
        linarith
      have hout := hσ.owning_outBorrow_zero hown
      simp only [MachineState.inBorrow, MachineState.outBorrow] at hin hout
      simp [h1, hin, hout]
    · simp only [hqp, ↓reduceIte, tsub_zero]
      have hk := hσ.kirchhoff q
      simp only [MachineState.inBorrow, MachineState.outBorrow] at hk
      rw [hk]
      by_cases ha : q.address = p.address
      · have hne' : some p ≠ some q := fun h ↦ hqp (Option.some.inj h)
        simp [ha, hroot, hne']
      · simp [Function.update_of_ne ha]

/-- Fractional heap produced by `dealloc p` given a frame split
`σ.toFractionalHeap = p ↦^1 v + h_f`. -/
theorem MachineState.WF.dealloc_toFractionalHeap {σ : MachineState} (hσ : σ.WF) {p : Pointer}
    {v : Value} {h_f : FractionalHeap}
    (h1 : σ.perm p = 1) (hmem : σ.mem p.address = some v)
    (hsplit : σ.toFractionalHeap = Finsupp.single (.pointsTo p v) 1 + h_f) :
    (σ.dealloc p).toFractionalHeap = h_f := by
  refine Finsupp.ext fun c ↦ ?_
  cases c with
  | pointsTo q w =>
    have hsp := congrArg (fun f : FractionalHeap ↦ f (.pointsTo q w)) hsplit
    rw [MachineState.toFractionalHeap_pointsTo, Finsupp.add_apply, Finsupp.single_apply] at hsp
    rw [MachineState.toFractionalHeap_pointsTo]
    simp only [MachineState.dealloc, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases ha : q.address = p.address
    · simp only [ha, Function.update_self, reduceCtorEq, ↓reduceIte]
      by_cases hqp : p = q
      · subst hqp
        rw [hmem, h1] at hsp
        by_cases hvw : v = w
        · subst hvw
          simp only [↓reduceIte] at hsp
          qify at hsp ⊢
          linarith
        · have hne_c : Chunk.pointsTo p v ≠ Chunk.pointsTo p w := by
            intro h; cases h; exact hvw rfl
          simp only [Option.some.injEq, hvw, ↓reduceIte, hne_c, zero_add] at hsp
          exact hsp
      · have hne_c : Chunk.pointsTo p v ≠ Chunk.pointsTo q w := by
          intro h; cases h; exact hqp rfl
        have hq0 := hσ.perm_one_others_zero h1 ha (Ne.symm hqp)
        simp only [hq0, hne_c, ↓reduceIte, zero_add] at hsp
        split_ifs at hsp <;> exact hsp
    · have hne_p : p ≠ q := fun h ↦ ha (h ▸ rfl)
      have hne_c : Chunk.pointsTo p v ≠ Chunk.pointsTo q w := by
        intro h; cases h; exact hne_p rfl
      simp only [Function.update_of_ne ha, hne_p, ↓reduceIte, tsub_zero]
      simp only [hne_c, ↓reduceIte, zero_add] at hsp
      exact hsp
  | refEnd p' q =>
    have hsp := congrArg (fun f : FractionalHeap ↦ f (.refEnd p' q)) hsplit
    rw [MachineState.toFractionalHeap_refEnd, Finsupp.add_apply, Finsupp.single_apply] at hsp
    rw [MachineState.toFractionalHeap_refEnd]
    simp only [MachineState.dealloc]
    simpa using hsp

/-- Memory write `writeAddr a v` preserves well-formedness when `a` is already allocated. -/
theorem MachineState.WF.writeAddr {σ : MachineState} (hσ : σ.WF) {a : ℕ} (v : Value)
    (hmem : (σ.mem a).isSome) : (σ.writeAddr a v).WF := by
  have hmem_isSome : ∀ b, ((Function.update σ.mem a (some v)) b).isSome ↔ (σ.mem b).isSome := by
    intro b
    by_cases hb : b = a
    · subst hb; simp [hmem]
    · simp [Function.update_of_ne hb]
  refine
    { mem_iff_owner := fun b ↦ by
        simp only [MachineState.writeAddr, hmem_isSome, hσ.mem_iff_owner]
      mem_lt_nextAddr := fun b w hw ↦ by
        simp only [MachineState.writeAddr] at hw ⊢
        by_cases hb : b = a
        · subst hb
          obtain ⟨v₀, hv₀⟩ := Option.isSome_iff_exists.mp hmem
          exact hσ.mem_lt_nextAddr b v₀ hv₀
        · rw [Function.update_of_ne hb] at hw
          exact hσ.mem_lt_nextAddr b w hw
      owner_spec := hσ.owner_spec
      perm_spec := fun q hq ↦ by
        simp only [MachineState.writeAddr, hmem_isSome]
        exact hσ.perm_spec q hq
      borrows_spec := fun p' q hq ↦ by
        simp only [MachineState.writeAddr, hmem_isSome]
        exact hσ.borrows_spec p' q hq
      kirchhoff := hσ.kirchhoff
      outBorrow_le_one := hσ.outBorrow_le_one
      shared_outBorrow_lt_one := hσ.shared_outBorrow_lt_one }

/-- Fractional heap produced by `writeAddr p.address v`. -/
theorem MachineState.WF.writeAddr_toFractionalHeap {σ : MachineState} (hσ : σ.WF) {p : Pointer}
    {v₀ v : Value} {h_f : FractionalHeap}
    (h1 : σ.perm p = 1) (hmem : σ.mem p.address = some v₀)
    (hsplit : σ.toFractionalHeap = Finsupp.single (.pointsTo p v₀) 1 + h_f) :
    (σ.writeAddr p.address v).toFractionalHeap = Finsupp.single (.pointsTo p v) 1 + h_f := by
  refine Finsupp.ext fun c ↦ ?_
  cases c with
  | pointsTo q w =>
    have hsp := congrArg (fun f : FractionalHeap ↦ f (.pointsTo q w)) hsplit
    rw [MachineState.toFractionalHeap_pointsTo, Finsupp.add_apply, Finsupp.single_apply] at hsp
    rw [MachineState.toFractionalHeap_pointsTo, Finsupp.add_apply, Finsupp.single_apply]
    simp only [MachineState.writeAddr]
    by_cases ha : q.address = p.address
    · simp only [ha, Function.update_self]
      by_cases hqp : p = q
      · subst hqp
        rw [hmem, h1] at hsp
        have hfw : h_f (.pointsTo p w) = 0 := by
          by_cases hv0 : v₀ = w
          · subst hv0
            simp only [↓reduceIte] at hsp
            qify at hsp ⊢
            linarith
          · have hne : Chunk.pointsTo p v₀ ≠ Chunk.pointsTo p w := by
              intro h; cases h; exact hv0 rfl
            simp only [Option.some.injEq, hv0, ↓reduceIte, hne, zero_add] at hsp
            exact hsp.symm
        rw [hfw, add_zero, h1]
        by_cases hvw : v = w
        · subst hvw; simp
        · have hne : Chunk.pointsTo p v ≠ Chunk.pointsTo p w := by
            intro h; cases h; exact hvw rfl
          simp [hvw, hne]
      · have hne_v0 : Chunk.pointsTo p v₀ ≠ Chunk.pointsTo q w := by
          intro h; cases h; exact hqp rfl
        have hne_v : Chunk.pointsTo p v ≠ Chunk.pointsTo q w := by
          intro h; cases h; exact hqp rfl
        have hq0 := hσ.perm_one_others_zero h1 ha (Ne.symm hqp)
        simp only [hq0, hne_v0, ↓reduceIte, zero_add] at hsp
        have hfw : h_f (.pointsTo q w) = 0 := by
          split_ifs at hsp <;> exact hsp.symm
        simp [hq0, hne_v, hfw]
    · have hne_p : p ≠ q := fun h ↦ ha (h ▸ rfl)
      have hne_v0 : Chunk.pointsTo p v₀ ≠ Chunk.pointsTo q w := by
        intro h; cases h; exact hne_p rfl
      have hne_v : Chunk.pointsTo p v ≠ Chunk.pointsTo q w := by
        intro h; cases h; exact hne_p rfl
      simp only [Function.update_of_ne ha, hne_v, ↓reduceIte, zero_add]
      simp only [hne_v0, ↓reduceIte, zero_add] at hsp
      exact hsp
  | refEnd p' q =>
    have hsp := congrArg (fun f : FractionalHeap ↦ f (.refEnd p' q)) hsplit
    rw [MachineState.toFractionalHeap_refEnd, Finsupp.add_apply, Finsupp.single_apply] at hsp
    rw [MachineState.toFractionalHeap_refEnd, Finsupp.add_apply, Finsupp.single_apply]
    simp only [MachineState.writeAddr]
    simpa using hsp

end Papers.arxiv_2603_28326

end

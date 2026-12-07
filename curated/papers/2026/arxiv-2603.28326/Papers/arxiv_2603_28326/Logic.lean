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

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Data.NNRat.Defs
public import Papers.arxiv_2603_28326.Syntax

import Mathlib.Data.Set.Lattice.Indexed

/-!
# Separation Logic, View Shifts, and Hoare Proof Rules for `λ_PA`

Formalizes Section 3 (including Sections 3.1 and 3.2) of Tas and Jacobs, *Towards verifying
unsafe Rust programs against Rust's pointer-aliasing restrictions* (`arXiv:2603.28326`):
assertions as predicates over fractional heaps (fractional multisets `Chunk →₀ ℚ≥0` of
points-to and reference-end resource chunks), separating conjunction, view-shift rules
(`VS-subset`, `VS-transitive`, `VS-frame`, `reference-end`), and Hoare-logic rules
(`val`, `new`, `free`, `read`, `write`, `mutable-borrow`, `shared-borrow`, `let`,
`H-frame`, `H-view-shift-consequence`, `H-exists`).

## Main definitions

- `Chunk`, `FractionalHeap`, `Assertion`: fractional multiset heap semantics.
- `emp`, `pure`, `sepConj` (`∗`), `pointsTo`, `refEnd`, `ex`: assertion connectives.
- `ViewShift` (`⇛`): inductive view-shift relation with `VS-subset`, `VS-transitive`,
  `VS-frame`, and `reference-end`.
- `Hoare`: inductive Hoare-triple derivation system for `λ_PA`.

## Main results

- `sepConj_comm`, `sepConj_assoc`, `emp_sepConj`, `sepConj_emp`: commutative monoid laws.
- `pointsTo_add`, `refEnd_add`: exact fractional splitting and merging from multiset addition.
- `viewShift_pointsTo_split`, `viewShift_pointsTo_merge`, `viewShift_refEnd_chain`: derived
  view-shift rules for fractional permissions and nested borrow chains.
- `hoare_seq`, `hoare_frame_right`, `hoare_pre_vs`, `hoare_post_vs`: derived Hoare rules.
-/

public section

namespace Papers.arxiv_2603_28326

/-- Resource chunks inhabiting fractional heaps in `λ_PA`: points-to chunks `p ↦ v` and
reference-end chunks `p' ⇑ p` (Section 3 of `arXiv:2603.28326`). -/
inductive Chunk : Type
  | pointsTo (p : Pointer) (v : Value)
  | refEnd (borrower : Pointer) (lender : Pointer)
  deriving DecidableEq, Repr

/-- A fractional heap is a finitely supported fractional multiset `Chunk →₀ ℚ≥0` of resources
(Section 3 of `arXiv:2603.28326`). Valid heaps satisfy `h.Valid`, bounding every chunk's
weight in `[0, 1]`. -/
abbrev FractionalHeap : Type := Chunk →₀ ℚ≥0

/-- Validity of a fractional heap: every chunk has multiplicity in `[0, 1]` (Section 3). -/
@[expose]
def FractionalHeap.Valid (h : FractionalHeap) : Prop := ∀ c : Chunk, h c ≤ 1

/-- Assertions are semantic predicates over valid `[0, 1]`-bounded fractional heaps (Section 3). -/
structure Assertion : Type where
  /-- Underlying set of fractional heaps satisfying the assertion. -/
  carrier : Set FractionalHeap
  /-- Every heap satisfying the assertion has chunk weights bounded above by `1`. -/
  valid : ∀ h ∈ carrier, h.Valid

/-- Membership of a fractional heap in an assertion. -/
instance Assertion.instMembership : Membership FractionalHeap Assertion :=
  ⟨fun P h ↦ h ∈ P.carrier⟩

/-- Set inclusion on assertions. -/
instance Assertion.instHasSubset : HasSubset Assertion :=
  ⟨fun P Q ↦ P.carrier ⊆ Q.carrier⟩

/-- The empty (unsatisfiable) assertion. -/
instance Assertion.instEmptyCollection : EmptyCollection Assertion :=
  ⟨⟨∅, fun _ h ↦ h.elim⟩⟩

/-- Extensionality for assertions. -/
@[ext]
theorem Assertion.ext {P Q : Assertion} (h : ∀ x : FractionalHeap, x ∈ P ↔ x ∈ Q) :
    P = Q := by
  cases P
  cases Q
  simp only [Assertion.mk.injEq]
  exact Set.ext h

/-- Reflexivity of assertion inclusion. -/
theorem Assertion.subset_refl (P : Assertion) : P ⊆ P := Set.Subset.refl P.carrier

/-- The empty fractional heap assertion `emp`. -/
def emp : Assertion where
  carrier := {0}
  valid h hh c := by
    rw [Set.mem_singleton_iff.mp hh]
    simp

/-- Pure propositional assertion holding on the empty fractional heap. -/
def pure (φ : Prop) : Assertion where
  carrier := {h | h = 0 ∧ φ}
  valid h hh c := by
    rw [hh.1]
    simp

/-- Separating conjunction `P ∗ Q` defined via `[0, 1]`-bounded fractional multiset addition. -/
def sepConj (P Q : Assertion) : Assertion where
  carrier := {h | h.Valid ∧ ∃ h₁ h₂, h = h₁ + h₂ ∧ h₁ ∈ P ∧ h₂ ∈ Q}
  valid _ hh := hh.1

/-- Scoped infix notation for separating conjunction inside `Papers.arxiv_2603_28326`. -/
scoped infixr:70 " ∗ " => sepConj

/-- Fractional points-to assertion `p ↦^q v`, guarded by `0 < q ∧ q ≤ 1`. -/
def pointsTo (p : Pointer) (q : ℚ≥0) (v : Value) : Assertion where
  carrier := {h | 0 < q ∧ q ≤ 1 ∧ h = Finsupp.single (.pointsTo p v) q}
  valid h hh c := by
    rcases hh with ⟨_, hq1, rfl⟩
    by_cases hc : .pointsTo p v = c
    · simpa [Finsupp.single_apply, hc] using hq1
    · simp [hc]

/-- Fractional reference-end assertion `p' ⇑^q p`, guarded by `0 < q ∧ q ≤ 1`. -/
def refEnd (borrower : Pointer) (q : ℚ≥0) (lender : Pointer) : Assertion where
  carrier := {h | 0 < q ∧ q ≤ 1 ∧ h = Finsupp.single (.refEnd borrower lender) q}
  valid h hh c := by
    rcases hh with ⟨_, hq1, rfl⟩
    by_cases hc : .refEnd borrower lender = c
    · simpa [Finsupp.single_apply, hc] using hq1
    · simp [hc]

/-- Existential quantification over assertions. -/
def ex {α : Type} (P : α → Assertion) : Assertion where
  carrier := ⋃ x, (P x).carrier
  valid h hh := by
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hh
    exact (P x).valid h hx

/-- Shorthand `p ↦ v` for full points-to permission `p ↦^1 v` (Section 3). -/
abbrev pointsToFull (p : Pointer) (v : Value) : Assertion := pointsTo p 1 v

/-- Shorthand `p' ⇑ p` for full reference-end permission `p' ⇑^1 p` (Section 3.1). -/
abbrev refEndFull (borrower lender : Pointer) : Assertion := refEnd borrower 1 lender

/-! ### Semantic Assertion API -/

/-- Membership characterization for `∅`. -/
@[simp]
theorem mem_empty_iff (h : FractionalHeap) : h ∈ (∅ : Assertion) ↔ False := by rfl

/-- Membership characterization for `emp`. -/
@[simp]
theorem mem_emp_iff (h : FractionalHeap) : h ∈ emp ↔ h = 0 := by rfl

/-- The zero fractional heap satisfies `emp`. -/
theorem zero_mem_emp : (0 : FractionalHeap) ∈ emp := by rfl

/-- Membership characterization for `pure`. -/
theorem mem_pure_iff (φ : Prop) (h : FractionalHeap) : h ∈ pure φ ↔ h = 0 ∧ φ := by rfl

/-- `pure True` equals `emp`. -/
@[simp]
theorem pure_true : pure True = emp := by
  ext h
  simp [mem_pure_iff]

/-- `pure False` is empty. -/
@[simp]
theorem pure_false : pure False = ∅ := by
  ext h
  simp [mem_pure_iff]

/-- Membership characterization for separating conjunction `P ∗ Q`. -/
theorem mem_sepConj_iff (P Q : Assertion) (h : FractionalHeap) :
    h ∈ P ∗ Q ↔ h.Valid ∧ ∃ h₁ h₂, h = h₁ + h₂ ∧ h₁ ∈ P ∧ h₂ ∈ Q := by rfl

/-- Membership characterization for `pointsTo`. -/
theorem mem_pointsTo_iff (p : Pointer) (q : ℚ≥0) (v : Value) (h : FractionalHeap) :
    h ∈ pointsTo p q v ↔ 0 < q ∧ q ≤ 1 ∧ h = Finsupp.single (.pointsTo p v) q := by rfl

/-- A singleton points-to heap with `0 < q ≤ 1` satisfies `pointsTo p q v`. -/
theorem single_mem_pointsTo {p : Pointer} {q : ℚ≥0} {v : Value} (hq : 0 < q) (hq1 : q ≤ 1) :
    Finsupp.single (.pointsTo p v) q ∈ pointsTo p q v := by exact ⟨hq, hq1, rfl⟩

/-- Zero-fraction `pointsTo` is unsatisfiable (guards against `Finsupp.single _ 0 = 0`). -/
@[simp]
theorem pointsTo_zero (p : Pointer) (v : Value) : pointsTo p 0 v = ∅ := by
  ext h
  simp [mem_pointsTo_iff p 0 v]

/-- Over-full `pointsTo` (`1 < q`) is unsatisfiable. -/
theorem pointsTo_gt_one {p : Pointer} {q : ℚ≥0} {v : Value} (hq : 1 < q) :
    pointsTo p q v = ∅ := by
  ext h
  simp [mem_pointsTo_iff, not_le.mpr hq]

/-- Membership characterization for `refEnd`. -/
theorem mem_refEnd_iff (p' : Pointer) (q : ℚ≥0) (p : Pointer) (h : FractionalHeap) :
    h ∈ refEnd p' q p ↔ 0 < q ∧ q ≤ 1 ∧ h = Finsupp.single (.refEnd p' p) q := by rfl

/-- A singleton reference-end heap with `0 < q ≤ 1` satisfies `refEnd p' q p`. -/
theorem single_mem_refEnd {p' p : Pointer} {q : ℚ≥0} (hq : 0 < q) (hq1 : q ≤ 1) :
    Finsupp.single (.refEnd p' p) q ∈ refEnd p' q p := by exact ⟨hq, hq1, rfl⟩

/-- Zero-fraction `refEnd` is unsatisfiable. -/
@[simp]
theorem refEnd_zero (p' p : Pointer) : refEnd p' 0 p = ∅ := by
  ext h
  simp [mem_refEnd_iff]

/-- Over-full `refEnd` (`1 < q`) is unsatisfiable. -/
theorem refEnd_gt_one {p' p : Pointer} {q : ℚ≥0} (hq : 1 < q) :
    refEnd p' q p = ∅ := by
  ext h
  simp [mem_refEnd_iff, not_le.mpr hq]

/-- Membership characterization for existential assertions `ex P`. -/
theorem mem_ex_iff {α : Type} (P : α → Assertion) (h : FractionalHeap) :
    h ∈ ex P ↔ ∃ x, h ∈ P x := by
  exact Set.mem_iUnion

/-- Commutativity of separating conjunction. -/
theorem sepConj_comm (P Q : Assertion) : P ∗ Q = Q ∗ P := by
  ext h
  constructor <;>
    · rintro ⟨hv, h₁, h₂, rfl, hp, hq⟩
      exact ⟨hv, h₂, h₁, add_comm h₁ h₂, hq, hp⟩

/-- Associativity of separating conjunction. -/
theorem sepConj_assoc (P Q R : Assertion) : (P ∗ Q) ∗ R = P ∗ (Q ∗ R) := by
  ext h
  constructor
  · rintro ⟨hv, h₁₂, h₃, rfl, ⟨_, h₁, h₂, rfl, hp, hq⟩, hr⟩
    have hv₂₃ : (h₂ + h₃).Valid := fun c ↦ by
      have hle := hv c
      rw [Finsupp.add_apply, Finsupp.add_apply, add_assoc] at hle
      exact le_trans le_add_self hle
    exact ⟨hv, h₁, h₂ + h₃, add_assoc h₁ h₂ h₃, hp, ⟨hv₂₃, h₂, h₃, rfl, hq, hr⟩⟩
  · rintro ⟨hv, h₁, h₂₃, rfl, hp, ⟨_, h₂, h₃, rfl, hq, hr⟩⟩
    have hv₁₂ : (h₁ + h₂).Valid := fun c ↦ by
      have hle := hv c
      rw [Finsupp.add_apply, Finsupp.add_apply, ← add_assoc] at hle
      exact le_trans le_self_add hle
    exact ⟨hv, h₁ + h₂, h₃, (add_assoc h₁ h₂ h₃).symm, ⟨hv₁₂, h₁, h₂, rfl, hp, hq⟩, hr⟩

/-- Left identity of `emp` for separating conjunction. -/
@[simp]
theorem emp_sepConj (P : Assertion) : emp ∗ P = P := by
  ext h
  constructor
  · rintro ⟨_, h₁, h₂, rfl, h1, hp⟩
    rw [mem_emp_iff] at h1
    simpa [h1] using hp
  · intro hp
    exact ⟨P.valid h hp, 0, h, (zero_add h).symm, rfl, hp⟩

/-- Right identity of `emp` for separating conjunction. -/
@[simp]
theorem sepConj_emp (P : Assertion) : P ∗ emp = P := by
  rw [sepConj_comm P emp, emp_sepConj P]

/-- Monotonicity of separating conjunction in both arguments. -/
@[gcongr]
theorem sepConj_mono {P P' Q Q' : Assertion} (hP : P ⊆ P') (hQ : Q ⊆ Q') :
    P ∗ Q ⊆ P' ∗ Q' := by
  rintro h ⟨hv, h₁, h₂, rfl, hp, hq⟩
  exact ⟨hv, h₁, h₂, rfl, hP hp, hQ hq⟩

/-- Membership characterization for `pure φ ∗ P`. -/
theorem mem_pure_sepConj_iff (φ : Prop) (P : Assertion) (h : FractionalHeap) :
    h ∈ pure φ ∗ P ↔ φ ∧ h ∈ P := by
  constructor
  · rintro ⟨_, h₁, h₂, rfl, ⟨rfl, hφ⟩, hp⟩
    simpa using ⟨hφ, hp⟩
  · rintro ⟨hφ, hp⟩
    exact ⟨P.valid h hp, 0, h, (zero_add h).symm, ⟨rfl, hφ⟩, hp⟩

/-- Membership characterization for `P ∗ pure φ`. -/
theorem mem_sepConj_pure_iff (P : Assertion) (φ : Prop) (h : FractionalHeap) :
    h ∈ P ∗ pure φ ↔ h ∈ P ∧ φ := by
  rw [sepConj_comm P (pure φ), mem_pure_sepConj_iff, and_comm]

/-- Left distributivity of `∗` over existential quantification. -/
theorem ex_sepConj {α : Type} (P : α → Assertion) (Q : Assertion) :
    ex P ∗ Q = ex fun x ↦ P x ∗ Q := by
  ext h
  simp only [mem_sepConj_iff, mem_ex_iff]
  constructor
  · rintro ⟨hv, h₁, h₂, rfl, ⟨x, hpx⟩, hq⟩
    exact ⟨x, hv, h₁, h₂, rfl, hpx, hq⟩
  · rintro ⟨x, hv, h₁, h₂, rfl, hpx, hq⟩
    exact ⟨hv, h₁, h₂, rfl, ⟨x, hpx⟩, hq⟩

/-- Right distributivity of `∗` over existential quantification. -/
theorem sepConj_ex {α : Type} (P : Assertion) (Q : α → Assertion) :
    P ∗ ex Q = ex fun x ↦ P ∗ Q x := by
  rw [sepConj_comm, ex_sepConj]
  ext h
  simp only [mem_ex_iff]
  constructor <;> (rintro ⟨x, hx⟩; exact ⟨x, by rwa [sepConj_comm]⟩)

/-- Exact fractional splitting and merging of `pointsTo` chunks under `[0, 1]`-bounded
fractional multiset addition (Section 3.2 of `arXiv:2603.28326`). -/
theorem pointsTo_add {p : Pointer} {q₁ q₂ : ℚ≥0} {v : Value} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    pointsTo p (q₁ + q₂) v = pointsTo p q₁ v ∗ pointsTo p q₂ v := by
  ext h
  simp only [mem_pointsTo_iff, mem_sepConj_iff]
  constructor
  · rintro ⟨_, hq12, rfl⟩
    have hq₁1 : q₁ ≤ 1 := le_trans le_self_add hq12
    have hq₂1 : q₂ ≤ 1 := le_trans le_add_self hq12
    have hv : FractionalHeap.Valid (Finsupp.single (Chunk.pointsTo p v) (q₁ + q₂)) := fun c ↦ by
      by_cases hc : Chunk.pointsTo p v = c
      · simpa [Finsupp.single_apply, hc] using hq12
      · simp [hc]
    refine ⟨hv, Finsupp.single (.pointsTo p v) q₁, Finsupp.single (.pointsTo p v) q₂, ?_,
      ⟨hq₁, hq₁1, rfl⟩, ⟨hq₂, hq₂1, rfl⟩⟩
    exact Finsupp.single_add _ q₁ q₂
  · rintro ⟨hv, h₁, h₂, rfl, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
    have hle : q₁ + q₂ ≤ 1 := by
      simpa [Finsupp.single_add, Finsupp.single_eq_same] using hv (.pointsTo p v)
    exact ⟨add_pos hq₁ hq₂, hle, (Finsupp.single_add _ q₁ q₂).symm⟩

/-- Exact fractional splitting and merging of `refEnd` chunks under `[0, 1]`-bounded
fractional multiset addition. -/
theorem refEnd_add {p' p : Pointer} {q₁ q₂ : ℚ≥0} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    refEnd p' (q₁ + q₂) p = refEnd p' q₁ p ∗ refEnd p' q₂ p := by
  ext h
  simp only [mem_refEnd_iff, mem_sepConj_iff]
  constructor
  · rintro ⟨_, hq12, rfl⟩
    have hq₁1 : q₁ ≤ 1 := le_trans le_self_add hq12
    have hq₂1 : q₂ ≤ 1 := le_trans le_add_self hq12
    have hv : FractionalHeap.Valid (Finsupp.single (Chunk.refEnd p' p) (q₁ + q₂)) := fun c ↦ by
      by_cases hc : Chunk.refEnd p' p = c
      · simpa [Finsupp.single_apply, hc] using hq12
      · simp [hc]
    refine ⟨hv, Finsupp.single (.refEnd p' p) q₁, Finsupp.single (.refEnd p' p) q₂, ?_,
      ⟨hq₁, hq₁1, rfl⟩, ⟨hq₂, hq₂1, rfl⟩⟩
    exact Finsupp.single_add _ q₁ q₂
  · rintro ⟨hv, h₁, h₂, rfl, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
    have hle : q₁ + q₂ ≤ 1 := by
      simpa [Finsupp.single_add, Finsupp.single_eq_same] using hv (.refEnd p' p)
    exact ⟨add_pos hq₁ hq₂, hle, (Finsupp.single_add _ q₁ q₂).symm⟩

/-! ### View Shifts (`P ⇛ Q`) -/

/-- Inductive view-shift relation `P ⇛ Q` of `λ_PA` (Section 3, 3.1, 3.2 of `arXiv:2603.28326`):
`VS-subset`, `VS-transitive`, `VS-frame`, and `reference-end`. -/
inductive ViewShift : Assertion → Assertion → Prop
  | subset {P Q : Assertion} : P ⊆ Q → ViewShift P Q
  | trans {P R Q : Assertion} : ViewShift P R → ViewShift R Q → ViewShift P Q
  | frame {P Q R : Assertion} : ViewShift P Q → ViewShift (R ∗ P) (Q ∗ R)
  | refEnd {p' p : Pointer} {q : ℚ≥0} {v : Value} (hq : 0 < q) (hq1 : q ≤ 1) :
      ViewShift (pointsTo p' q v ∗ refEnd p' q p) (pointsTo p q v)

/-- Scoped infix notation for view shifts inside `Papers.arxiv_2603_28326`. -/
scoped infix:25 " ⇛ " => ViewShift

/-- Reflexivity of view shifts, derived from `VS-subset`. -/
theorem viewShift_refl (P : Assertion) : P ⇛ P :=
  ViewShift.subset (Assertion.subset_refl P)

/-- Left-aligned framing rule for view shifts. -/
theorem viewShift_frame_left {P Q R : Assertion} (h : P ⇛ Q) : R ∗ P ⇛ R ∗ Q :=
  ViewShift.trans (ViewShift.frame h)
    (ViewShift.subset (by rw [sepConj_comm]; exact Assertion.subset_refl _))

/-- Right-aligned framing rule for view shifts. -/
theorem viewShift_frame_right {P Q R : Assertion} (h : P ⇛ Q) : P ∗ R ⇛ Q ∗ R :=
  ViewShift.trans
    (ViewShift.subset (by rw [sepConj_comm]; exact Assertion.subset_refl _)) (ViewShift.frame h)

/-- Parallel composition of view shifts across separating conjunction. -/
theorem viewShift_sepConj {P P' Q Q' : Assertion} (h₁ : P ⇛ P') (h₂ : Q ⇛ Q') :
    P ∗ Q ⇛ P' ∗ Q' :=
  ViewShift.trans (viewShift_frame_right h₁) (viewShift_frame_left h₂)

/-- Fractional splitting of points-to chunks as a view shift. -/
theorem viewShift_pointsTo_split {p : Pointer} {q₁ q₂ : ℚ≥0} {v : Value}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    pointsTo p (q₁ + q₂) v ⇛ pointsTo p q₁ v ∗ pointsTo p q₂ v :=
  ViewShift.subset (by rw [pointsTo_add hq₁ hq₂]; exact Assertion.subset_refl _)

/-- Fractional merging of points-to chunks as a view shift. -/
theorem viewShift_pointsTo_merge {p : Pointer} {q₁ q₂ : ℚ≥0} {v : Value}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    pointsTo p q₁ v ∗ pointsTo p q₂ v ⇛ pointsTo p (q₁ + q₂) v :=
  ViewShift.subset (by rw [pointsTo_add hq₁ hq₂]; exact Assertion.subset_refl _)

/-- Chained ending of a two-level reborrow `p₂ ⇑^q p₁` followed by `p₁ ⇑^q p₀`. -/
theorem viewShift_refEnd_chain {p₂ p₁ p₀ : Pointer} {q : ℚ≥0} {v : Value}
    (hq : 0 < q) (hq1 : q ≤ 1) :
    (pointsTo p₂ q v ∗ refEnd p₂ q p₁) ∗ refEnd p₁ q p₀ ⇛ pointsTo p₀ q v :=
  ViewShift.trans (viewShift_frame_right (ViewShift.refEnd hq hq1)) (ViewShift.refEnd hq hq1)

/-! ### Hoare Triples (`{ P } e { Q }`) -/

/-- Inductive Hoare-triple derivation system of `λ_PA` (Section 3, 3.1, 3.2 of
`arXiv:2603.28326`). Postconditions are value-indexed assertions `Value → Assertion`. -/
inductive Hoare : Assertion → Expr → (Value → Assertion) → Prop
  | val (v : Value) :
      Hoare emp (.pure (.val v)) (fun r ↦ pure (r = v))
  | new (v : Value) :
      Hoare emp (.new (.val v))
        (fun r ↦ ex fun p : Pointer ↦ pure (r = .ptr p ∧ p.isOwning) ∗ pointsTo p 1 v)
  | free {p : Pointer} {v : Value} (hown : p.isOwning) :
      Hoare (pointsTo p 1 v) (.free (.val (.ptr p))) (fun _ ↦ emp)
  | read {p : Pointer} {q : ℚ≥0} {v : Value} (hq : 0 < q) (hq1 : q ≤ 1) :
      Hoare (pointsTo p q v) (.deref (.val (.ptr p)))
        (fun r ↦ pointsTo p q v ∗ pure (r = v))
  | write {p : Pointer} {v₀ v : Value} :
      Hoare (pointsTo p 1 v₀) (.write (.val (.ptr p)) (.val v))
        (fun _ ↦ pointsTo p 1 v)
  | mutBorrow {p : Pointer} {v : Value} :
      Hoare (pointsTo p 1 v) (.mutBorrow (.val (.ptr p)))
        (fun r ↦ ex fun p' : Pointer ↦
          pure (r = .ptr p') ∗ pointsTo p' 1 v ∗ refEnd p' 1 p)
  | shrBorrow {p : Pointer} {q : ℚ≥0} {v : Value} (hq : 0 < q) (hq1 : q ≤ 1) :
      Hoare (pointsTo p q v) (.shrBorrow (.val (.ptr p)))
        (fun r ↦ ex fun p' : Pointer ↦
          pure (r = .ptr p') ∗
            pointsTo p (q / (2 : ℚ≥0)) v ∗ pointsTo p' (q / (2 : ℚ≥0)) v ∗
            refEnd p' (q / (2 : ℚ≥0)) p)
  | letIn {P : Assertion} {x : Var} {e₁ e₂ : Expr} {R Q : Value → Assertion} :
      Hoare P e₁ R →
      (∀ v : Value, Hoare (R v) (e₂.subst x v) Q) →
      Hoare P (.letIn x e₁ e₂) Q
  | frame {P R : Assertion} {e : Expr} {Q : Value → Assertion} :
      Hoare P e Q →
      Hoare (R ∗ P) e (fun r ↦ Q r ∗ R)
  | conseq {P P' : Assertion} {e : Expr} {Q Q' : Value → Assertion} :
      (P ⇛ P') →
      Hoare P' e Q →
      (∀ r : Value, Q r ⇛ Q' r) →
      Hoare P e Q'
  | ex {α : Type} {P : α → Assertion} {e : Expr} {Q : Value → Assertion} :
      (∀ x : α, Hoare (P x) e Q) →
      Hoare (ex P) e Q

/-- Precondition strengthening via a view shift. -/
theorem hoare_pre_vs {P P' : Assertion} {e : Expr} {Q : Value → Assertion}
    (hvs : P ⇛ P') (h : Hoare P' e Q) : Hoare P e Q :=
  Hoare.conseq hvs h (fun r ↦ viewShift_refl (Q r))

/-- Postcondition weakening via a pointwise view shift. -/
theorem hoare_post_vs {P : Assertion} {e : Expr} {Q Q' : Value → Assertion}
    (h : Hoare P e Q) (hvs : ∀ r, Q r ⇛ Q' r) : Hoare P e Q' :=
  Hoare.conseq (viewShift_refl P) h hvs

/-- Precondition strengthening via set inclusion. -/
theorem hoare_pre_subset {P P' : Assertion} {e : Expr} {Q : Value → Assertion}
    (hsub : P ⊆ P') (h : Hoare P' e Q) : Hoare P e Q :=
  hoare_pre_vs (ViewShift.subset hsub) h

/-- Postcondition weakening via pointwise set inclusion. -/
theorem hoare_post_subset {P : Assertion} {e : Expr} {Q Q' : Value → Assertion}
    (h : Hoare P e Q) (hsub : ∀ r, Q r ⊆ Q' r) : Hoare P e Q' :=
  hoare_post_vs h (fun r ↦ ViewShift.subset (hsub r))

/-- Left-aligned Hoare frame rule `{ R ∗ P } e { r. R ∗ Q r }`. -/
theorem hoare_frame_left {P R : Assertion} {e : Expr} {Q : Value → Assertion}
    (h : Hoare P e Q) : Hoare (R ∗ P) e (fun r ↦ R ∗ Q r) :=
  hoare_post_subset (Hoare.frame h) (fun r ↦ by rw [sepConj_comm]; exact Assertion.subset_refl _)

/-- Right-aligned Hoare frame rule `{ P ∗ R } e { r. Q r ∗ R }`. -/
theorem hoare_frame_right {P R : Assertion} {e : Expr} {Q : Value → Assertion}
    (h : Hoare P e Q) : Hoare (P ∗ R) e (fun r ↦ Q r ∗ R) :=
  hoare_pre_subset (by rw [sepConj_comm]; exact Assertion.subset_refl _) (Hoare.frame h)

/-- Derived sequencing rule `{ P } e₁; e₂ { Q }`. -/
theorem hoare_seq {P R : Assertion} {e₁ e₂ : Expr} {Q : Value → Assertion}
    (h₁ : Hoare P e₁ (fun _ ↦ R))
    (h₂ : ∀ v : Value, Hoare R (e₂.subst "_" v) Q) :
    Hoare P (Expr.seq e₁ e₂) Q :=
  Hoare.letIn h₁ h₂

/-- Eliminating a pure hypothesis on the left of a Hoare precondition. -/
theorem hoare_pure_left {φ : Prop} {P : Assertion} {e : Expr} {Q : Value → Assertion}
    (h : φ → Hoare P e Q) : Hoare (pure φ ∗ P) e Q := by
  have hsub : pure φ ∗ P ⊆ ex fun (_ : PLift φ) ↦ P := by
    intro hp (hmem : hp ∈ pure φ ∗ P)
    rw [mem_pure_sepConj_iff] at hmem
    change hp ∈ ex fun (_ : PLift φ) ↦ P
    rw [mem_ex_iff]
    exact ⟨⟨hmem.1⟩, hmem.2⟩
  exact hoare_pre_subset hsub (Hoare.ex fun hp ↦ h hp.down)

/-- Alias for `Hoare.mutBorrow` matching Section 3.1's concise display
`{ p ↦ v } &mut *p { r. ∃ p', r = p' ∗ p' ↦ v ∗ p' ⇑ p }`. -/
theorem hoare_mutBorrow_basic {p : Pointer} {v : Value} :
    Hoare (pointsTo p 1 v) (.mutBorrow (.val (.ptr p)))
      (fun r ↦ ex fun p' : Pointer ↦
        pure (r = .ptr p') ∗ pointsTo p' 1 v ∗ refEnd p' 1 p) :=
  Hoare.mutBorrow

/-- Alias for `Hoare.shrBorrow` matching Section 3.2's concise display. -/
theorem hoare_shrBorrow_basic {p : Pointer} {q : ℚ≥0} {v : Value}
    (hq : 0 < q) (hq1 : q ≤ 1) :
    Hoare (pointsTo p q v) (.shrBorrow (.val (.ptr p)))
      (fun r ↦ ex fun p' : Pointer ↦
        pure (r = .ptr p') ∗
          pointsTo p (q / (2 : ℚ≥0)) v ∗ pointsTo p' (q / (2 : ℚ≥0)) v ∗
          refEnd p' (q / (2 : ℚ≥0)) p) :=
  Hoare.shrBorrow hq hq1

end Papers.arxiv_2603_28326

end

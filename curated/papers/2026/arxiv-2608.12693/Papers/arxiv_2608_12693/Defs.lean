module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Logan Kenwright, Partha Roop, Sobhan
   Chatterjee, Nathan Allen, "Synchronous Observers Revisited for Runtime Verification of Lustre
   Using STL", arXiv:2608.12693, https://arxiv.org/abs/2608.12693. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.Transducers.Transducer
public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Cslib.Foundations.Data.OmegaSequence.Init
public import Cslib.Foundations.Semantics.FLTS.Basic
public import Cslib.Logics.Kleene.Basic
public import Mathlib.Basic.NNReal.Basic

import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Synchronous STL Observers

This module formalizes the foundational definitions of Kenwright, Roop, Chatterjee, and Allen,
*Synchronous Observers Revisited for Runtime Verification of Lustre Using STL* (`arXiv:2608.12693`,
Section 2):

- **Definitions 1–3 (`def:stl-syntax`, `def:stl-semantics`, `def:sstl`)**: Bounded Signal Temporal
  Logic (`STLFormula`) over continuous time `ℝ≥0` and its discrete-time abstraction Synchronous STL
  (`SSTLFormula`) over `ℕ`, together with Boolean satisfaction (`stlSat`, `sstlSat`, `sstlSatBool`)
  and the sampling correspondence on piecewise-constant signals.
- **Definitions 4–5 (`def:sync-program`, `def:sync-observer`)**: Synchronous programs modeled as
  Mealy machines (`MealyMachine`, `SynchronousProgram`) with canonical `Cslib.Automata.Transducer`
  and `Cslib.FLTS` bridges, synchronous observers (`SynchronousObserver`), and parallel composition
  (`parallelCompose`).
- **Definitions 6–8 & Property 1 (`def:three-valued`, `prop:kleene-invariant`, `def:derived-ops`,
  `def:explicit-semantics`)**: Three-valued Kleene verdicts via `Cslib.Logic.Kleene.Value` and the
  `(pos, neg)` pair carrier (`VerdictPair`), LTL₃ universal-continuation semantics (`ltl3Verdict`),
  the Kleene mutual-exclusion invariant (`VerdictPair.Valid`), derived operator identities, and
  explicit enumerated verdicts (`untilPos`, `untilNeg`, `explicitPair`).
-/

public section

namespace Papers.arxiv_2608_12693

universe u u' v w z

open Cslib
open Cslib.Logic

/-! ### Bounded Natural-Number Quantifier Helpers -/

/-- Decidable existential quantifier over the closed integer interval `[a, b]`. -/
def anyIcc (a b : ℕ) (p : ℕ → Bool) : Bool :=
  if a ≤ b then (List.range (b + 1 - a)).any (fun d ↦ p (a + d)) else false

/-- Decidable universal quantifier over the closed integer interval `[a, b]`. -/
def allIcc (a b : ℕ) (p : ℕ → Bool) : Bool :=
  if a ≤ b then (List.range (b + 1 - a)).all (fun d ↦ p (a + d)) else true

/-- Decidable universal quantifier over the half-open integer interval `[a, b)`. -/
def allIco (a b : ℕ) (p : ℕ → Bool) : Bool :=
  (List.range (b - a)).all (fun d ↦ p (a + d))

theorem anyIcc_eq_true_iff (a b : ℕ) (p : ℕ → Bool) :
    anyIcc a b p = true ↔ ∃ i, a ≤ i ∧ i ≤ b ∧ p i = true := by
  unfold anyIcc
  split_ifs with h
  · simp only [List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨d, hd, hp⟩
      exact ⟨a + d, by omega, by omega, hp⟩
    · rintro ⟨i, ha, hb, hp⟩
      exact ⟨i - a, by omega, by rwa [Nat.add_sub_cancel' ha]⟩
  · constructor
    · intro hf; exact absurd hf (by decide)
    · rintro ⟨i, ha, hb, _⟩; omega

theorem allIcc_eq_true_iff (a b : ℕ) (p : ℕ → Bool) :
    allIcc a b p = true ↔ ∀ i, a ≤ i → i ≤ b → p i = true := by
  unfold allIcc
  split_ifs with h
  · simp only [List.all_eq_true, List.mem_range]
    constructor
    · intro hall i ha hb
      have hd : i - a < b + 1 - a := by omega
      simpa [Nat.add_sub_cancel' ha] using hall (i - a) hd
    · intro hall d hd
      exact hall (a + d) (by omega) (by omega)
  · constructor
    · intro _ i ha hb; omega
    · intro _; rfl

theorem allIco_eq_true_iff (a b : ℕ) (p : ℕ → Bool) :
    allIco a b p = true ↔ ∀ i, a ≤ i → i < b → p i = true := by
  unfold allIco
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro hall i ha hb
    have hd : i - a < b - a := by omega
    simpa [Nat.add_sub_cancel' ha] using hall (i - a) hd
  · intro hall d hd
    exact hall (a + d) (by omega) (by omega)

/-! ### Section 2.1: STL Syntax, Boolean Semantics, and Synchronous STL -/

/-- Bounded Signal Temporal Logic (STL) formulas parameterized by atomic predicates `Atom` and a
time domain `Time` (`ℝ≥0` for continuous-time STL, `ℕ` for Synchronous STL; Definition 1,
`def:stl-syntax`, together with `⊤` and `∨` used in Definition 7 and Section 2.4). -/
inductive STLFormula (Atom : Type u) (Time : Type v) where
  /-- Constant truth `⊤`. -/
  | top : STLFormula Atom Time
  /-- Atomic predicate `p`. -/
  | atom (p : Atom) : STLFormula Atom Time
  /-- Boolean negation `¬φ`. -/
  | neg (φ : STLFormula Atom Time) : STLFormula Atom Time
  /-- Boolean conjunction `φ ∧ ψ`. -/
  | and (φ ψ : STLFormula Atom Time) : STLFormula Atom Time
  /-- Boolean disjunction `φ ∨ ψ`. -/
  | or (φ ψ : STLFormula Atom Time) : STLFormula Atom Time
  /-- Bounded always `□_{[a,b]} φ`. -/
  | always (a b : Time) (φ : STLFormula Atom Time) : STLFormula Atom Time
  /-- Bounded eventually `◇_{[a,b]} φ`. -/
  | eventually (a b : Time) (φ : STLFormula Atom Time) : STLFormula Atom Time
  /-- Bounded until `ψ U_{[a,b]} φ`. -/
  | bUntil (a b : Time) (ψ φ : STLFormula Atom Time) : STLFormula Atom Time
  deriving DecidableEq, Repr

/-- Synchronous Signal Temporal Logic (SSTL) formulas with discrete tick bounds in `ℕ`
(Definition 3, `def:sstl`). -/
abbrev SSTLFormula (Atom : Type u) := STLFormula Atom ℕ

namespace STLFormula

/-- An STL formula is well-formed when every temporal interval `[a, b]` satisfies `a ≤ b`. -/
def WellFormed {Atom : Type u} {Time : Type v} [LE Time] : STLFormula Atom Time → Prop
  | .top => True
  | .atom _ => True
  | .neg φ => φ.WellFormed
  | .and φ ψ => φ.WellFormed ∧ ψ.WellFormed
  | .or φ ψ => φ.WellFormed ∧ ψ.WellFormed
  | .always a b φ => a ≤ b ∧ φ.WellFormed
  | .eventually a b φ => a ≤ b ∧ φ.WellFormed
  | .bUntil a b ψ φ => a ≤ b ∧ ψ.WellFormed ∧ φ.WellFormed

@[simp] theorem wellFormed_top {Atom : Type u} {Time : Type v} [LE Time] :
    (STLFormula.top : STLFormula Atom Time).WellFormed := by
  trivial

@[simp] theorem wellFormed_atom {Atom : Type u} {Time : Type v} [LE Time] (p : Atom) :
    (STLFormula.atom p : STLFormula Atom Time).WellFormed := by
  trivial

@[simp] theorem wellFormed_neg_iff {Atom : Type u} {Time : Type v} [LE Time]
    {φ : STLFormula Atom Time} : (STLFormula.neg φ).WellFormed ↔ φ.WellFormed := by
  rfl

theorem wellFormed_and_iff {Atom : Type u} {Time : Type v} [LE Time]
    {φ ψ : STLFormula Atom Time} :
    (STLFormula.and φ ψ).WellFormed ↔ φ.WellFormed ∧ ψ.WellFormed := by
  rfl

theorem wellFormed_or_iff {Atom : Type u} {Time : Type v} [LE Time]
    {φ ψ : STLFormula Atom Time} :
    (STLFormula.or φ ψ).WellFormed ↔ φ.WellFormed ∧ ψ.WellFormed := by
  rfl

theorem wellFormed_always_iff {Atom : Type u} {Time : Type v} [LE Time] {a b : Time}
    {φ : STLFormula Atom Time} :
    (STLFormula.always a b φ).WellFormed ↔ a ≤ b ∧ φ.WellFormed := by
  rfl

theorem wellFormed_eventually_iff {Atom : Type u} {Time : Type v} [LE Time] {a b : Time}
    {φ : STLFormula Atom Time} :
    (STLFormula.eventually a b φ).WellFormed ↔ a ≤ b ∧ φ.WellFormed := by
  rfl

theorem wellFormed_bUntil_iff {Atom : Type u} {Time : Type v} [LE Time] {a b : Time}
    {ψ φ : STLFormula Atom Time} :
    (STLFormula.bUntil a b ψ φ).WellFormed ↔ a ≤ b ∧ ψ.WellFormed ∧ φ.WellFormed := by
  rfl

/-- Decidable well-formedness check for discrete SSTL formulas. -/
instance instDecidablePredWellFormed {Atom : Type u} :
    DecidablePred (WellFormed (Atom := Atom) (Time := ℕ))
  | .top => isTrue wellFormed_top
  | .atom p => isTrue (wellFormed_atom p)
  | .neg φ =>
      @decidable_of_iff _ _ wellFormed_neg_iff.symm (instDecidablePredWellFormed φ)
  | .and φ ψ =>
      @decidable_of_iff _ _ wellFormed_and_iff.symm
        (@instDecidableAnd _ _ (instDecidablePredWellFormed φ) (instDecidablePredWellFormed ψ))
  | .or φ ψ =>
      @decidable_of_iff _ _ wellFormed_or_iff.symm
        (@instDecidableAnd _ _ (instDecidablePredWellFormed φ) (instDecidablePredWellFormed ψ))
  | .always a b φ =>
      @decidable_of_iff _ _ wellFormed_always_iff.symm
        (@instDecidableAnd _ _ (Nat.decLe a b) (instDecidablePredWellFormed φ))
  | .eventually a b φ =>
      @decidable_of_iff _ _ wellFormed_eventually_iff.symm
        (@instDecidableAnd _ _ (Nat.decLe a b) (instDecidablePredWellFormed φ))
  | .bUntil a b ψ φ =>
      @decidable_of_iff _ _ wellFormed_bUntil_iff.symm
        (@instDecidableAnd _ _ (Nat.decLe a b)
          (@instDecidableAnd _ _ (instDecidablePredWellFormed ψ) (instDecidablePredWellFormed φ)))

/-- Nesting depth of temporal operators in an STL formula. -/
def temporalDepth {Atom : Type u} {Time : Type v} : STLFormula Atom Time → ℕ
  | .top => 0
  | .atom _ => 0
  | .neg φ => φ.temporalDepth
  | .and φ ψ => max φ.temporalDepth ψ.temporalDepth
  | .or φ ψ => max φ.temporalDepth ψ.temporalDepth
  | .always _ _ φ => φ.temporalDepth + 1
  | .eventually _ _ φ => φ.temporalDepth + 1
  | .bUntil _ _ ψ φ => max ψ.temporalDepth φ.temporalDepth + 1

/-- Convergence horizon `H(φ)` of a bounded SSTL formula: the maximum tick offset beyond the anchor
tick needed to decide `φ` (Section 4.1 & Lemma 2, `lem:convergence`). For a chain of nested
operators with upper bounds `b₁, …, bₙ`, `horizon` equals `∑ k, b_k`. -/
def horizon {Atom : Type u} : SSTLFormula Atom → ℕ
  | .top => 0
  | .atom _ => 0
  | .neg φ => φ.horizon
  | .and φ ψ => max φ.horizon ψ.horizon
  | .or φ ψ => max φ.horizon ψ.horizon
  | .always _ b φ => b + φ.horizon
  | .eventually _ b φ => b + φ.horizon
  | .bUntil _ b ψ φ => max (b + φ.horizon) (b + ψ.horizon)

@[simp] theorem horizon_top {Atom : Type u} :
    (STLFormula.top : SSTLFormula Atom).horizon = 0 := by rfl

@[simp] theorem horizon_atom {Atom : Type u} (p : Atom) :
    (STLFormula.atom p : SSTLFormula Atom).horizon = 0 := by rfl

@[simp] theorem horizon_neg {Atom : Type u} (φ : SSTLFormula Atom) :
    (STLFormula.neg φ).horizon = φ.horizon := by rfl

@[simp] theorem horizon_and {Atom : Type u} (φ ψ : SSTLFormula Atom) :
    (STLFormula.and φ ψ).horizon = max φ.horizon ψ.horizon := by rfl

@[simp] theorem horizon_or {Atom : Type u} (φ ψ : SSTLFormula Atom) :
    (STLFormula.or φ ψ).horizon = max φ.horizon ψ.horizon := by rfl

@[simp] theorem horizon_always {Atom : Type u} (a b : ℕ) (φ : SSTLFormula Atom) :
    (STLFormula.always a b φ).horizon = b + φ.horizon := by rfl

@[simp] theorem horizon_eventually {Atom : Type u} (a b : ℕ) (φ : SSTLFormula Atom) :
    (STLFormula.eventually a b φ).horizon = b + φ.horizon := by rfl

@[simp] theorem horizon_bUntil {Atom : Type u} (a b : ℕ) (ψ φ : SSTLFormula Atom) :
    (STLFormula.bUntil a b ψ φ).horizon = max (b + φ.horizon) (b + ψ.horizon) := by rfl

/-- When the precondition `ψ` of `ψ U_{[a,b]} φ` is an atomic predicate (or has horizon `0`), the
until horizon simplifies to `b + φ.horizon` (matching `H = ∑ b_k` on chains, Section 4.1). -/
theorem horizon_bUntil_atom {Atom : Type u} (a b : ℕ) (p : Atom) (φ : SSTLFormula Atom) :
    (STLFormula.bUntil a b (.atom p) φ).horizon = b + φ.horizon := by
  simp [horizon]

/-- Substitute a subformula `χ` for every occurrence of atomic predicate `a` in `φ`
(Lemma 3, `lem:substitution`). -/
def substAtom {Atom : Type u} {Time : Type v} [DecidableEq Atom]
    (φ : STLFormula Atom Time) (a : Atom) (χ : STLFormula Atom Time) :
    STLFormula Atom Time :=
  match φ with
  | .top => .top
  | .atom p => if p = a then χ else .atom p
  | .neg ψ => .neg (ψ.substAtom a χ)
  | .and φ₁ φ₂ => .and (φ₁.substAtom a χ) (φ₂.substAtom a χ)
  | .or φ₁ φ₂ => .or (φ₁.substAtom a χ) (φ₂.substAtom a χ)
  | .always lo hi ψ => .always lo hi (ψ.substAtom a χ)
  | .eventually lo hi ψ => .eventually lo hi (ψ.substAtom a χ)
  | .bUntil lo hi ψ₁ ψ₂ => .bUntil lo hi (ψ₁.substAtom a χ) (ψ₂.substAtom a χ)

@[simp] theorem substAtom_top {Atom : Type u} {Time : Type v} [DecidableEq Atom]
    (a : Atom) (χ : STLFormula Atom Time) :
    (STLFormula.top : STLFormula Atom Time).substAtom a χ = .top := by rfl

@[simp] theorem substAtom_atom_self {Atom : Type u} {Time : Type v} [DecidableEq Atom]
    (a : Atom) (χ : STLFormula Atom Time) :
    (STLFormula.atom a).substAtom a χ = χ := by
  simp [substAtom]

@[simp] theorem substAtom_atom_of_ne {Atom : Type u} {Time : Type v} [DecidableEq Atom]
    {p a : Atom} (h : p ≠ a) (χ : STLFormula Atom Time) :
    (STLFormula.atom p).substAtom a χ = .atom p := by
  simp [substAtom, h]

@[simp] theorem substAtom_neg {Atom : Type u} {Time : Type v} [DecidableEq Atom]
    (φ χ : STLFormula Atom Time) (a : Atom) :
    (STLFormula.neg φ).substAtom a χ = .neg (φ.substAtom a χ) := by rfl

@[simp] theorem substAtom_and {Atom : Type u} {Time : Type v} [DecidableEq Atom]
    (φ₁ φ₂ χ : STLFormula Atom Time) (a : Atom) :
    (STLFormula.and φ₁ φ₂).substAtom a χ = .and (φ₁.substAtom a χ) (φ₂.substAtom a χ) := by rfl

@[simp] theorem substAtom_or {Atom : Type u} {Time : Type v} [DecidableEq Atom]
    (φ₁ φ₂ χ : STLFormula Atom Time) (a : Atom) :
    (STLFormula.or φ₁ φ₂).substAtom a χ = .or (φ₁.substAtom a χ) (φ₂.substAtom a χ) := by rfl

@[simp] theorem substAtom_always {Atom : Type u} {Time : Type v} [DecidableEq Atom]
    (lo hi : Time) (φ χ : STLFormula Atom Time) (a : Atom) :
    (STLFormula.always lo hi φ).substAtom a χ = .always lo hi (φ.substAtom a χ) := by rfl

@[simp] theorem substAtom_eventually {Atom : Type u} {Time : Type v} [DecidableEq Atom]
    (lo hi : Time) (φ χ : STLFormula Atom Time) (a : Atom) :
    (STLFormula.eventually lo hi φ).substAtom a χ = .eventually lo hi (φ.substAtom a χ) := by rfl

@[simp] theorem substAtom_bUntil {Atom : Type u} {Time : Type v} [DecidableEq Atom]
    (lo hi : Time) (ψ₁ ψ₂ χ : STLFormula Atom Time) (a : Atom) :
    (STLFormula.bUntil lo hi ψ₁ ψ₂).substAtom a χ =
      .bUntil lo hi (ψ₁.substAtom a χ) (ψ₂.substAtom a χ) := by rfl

/-- Substituting a well-formed formula into a well-formed formula preserves well-formedness. -/
theorem WellFormed.substAtom {Atom : Type u} {Time : Type v} [LE Time] [DecidableEq Atom]
    {φ χ : STLFormula Atom Time} {a : Atom} (hφ : φ.WellFormed) (hχ : χ.WellFormed) :
    (φ.substAtom a χ).WellFormed := by
  induction φ with
  | top => exact wellFormed_top
  | atom p =>
    by_cases h : p = a
    · simp [STLFormula.substAtom, h, hχ]
    · simp [STLFormula.substAtom, h]
  | neg ψ ih => exact ih hφ
  | and φ₁ φ₂ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | or φ₁ φ₂ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | always lo hi ψ ih => exact ⟨hφ.1, ih hφ.2⟩
  | eventually lo hi ψ ih => exact ⟨hφ.1, ih hφ.2⟩
  | bUntil lo hi ψ₁ ψ₂ ih₁ ih₂ => exact ⟨hφ.1, ih₁ hφ.2.1, ih₂ hφ.2.2⟩

/-- Number of `until_leaf` instances produced by unrolling a bounded SSTL formula
(Section 4.1 & Section 4.4, lines 559–564, 731–733). An innermost temporal operator over atomic
predicates produces `1` leaf; an outer temporal operator over a non-atomic child multiplies the
child's leaf count by `(b - a + 1)`; Boolean connectives are additive (`L(A) + L(B)`). -/
def leafCount {Atom : Type u} : SSTLFormula Atom → ℕ
  | .top => 0
  | .atom _ => 0
  | .neg φ => φ.leafCount
  | .and φ ψ => φ.leafCount + ψ.leafCount
  | .or φ ψ => φ.leafCount + ψ.leafCount
  | .always a b φ =>
      match φ with
      | .atom _ => 1
      | .top => 1
      | _ => (b - a + 1) * φ.leafCount
  | .eventually a b φ =>
      match φ with
      | .atom _ => 1
      | .top => 1
      | _ => (b - a + 1) * φ.leafCount
  | .bUntil a b ψ φ =>
      match ψ, φ with
      | .atom _, .atom _ => 1
      | .top, .atom _ => 1
      | .atom _, .top => 1
      | .top, .top => 1
      | .atom _, _ => (b - a + 1) * φ.leafCount
      | .top, _ => (b - a + 1) * φ.leafCount
      | _, _ => (b - a + 1) * φ.leafCount + b * ψ.leafCount

@[simp] theorem leafCount_neg {Atom : Type u} (φ : SSTLFormula Atom) :
    (STLFormula.neg φ).leafCount = φ.leafCount := by rfl

@[simp] theorem leafCount_and {Atom : Type u} (φ ψ : SSTLFormula Atom) :
    (STLFormula.and φ ψ).leafCount = φ.leafCount + ψ.leafCount := by rfl

@[simp] theorem leafCount_or {Atom : Type u} (φ ψ : SSTLFormula Atom) :
    (STLFormula.or φ ψ).leafCount = φ.leafCount + ψ.leafCount := by rfl

@[simp] theorem leafCount_always_atom {Atom : Type u} (a b : ℕ) (p : Atom) :
    (STLFormula.always a b (.atom p)).leafCount = 1 := by rfl

@[simp] theorem leafCount_eventually_atom {Atom : Type u} (a b : ℕ) (p : Atom) :
    (STLFormula.eventually a b (.atom p)).leafCount = 1 := by rfl

@[simp] theorem leafCount_always_eventually {Atom : Type u} (a b c d : ℕ) (φ : SSTLFormula Atom) :
    (STLFormula.always a b (.eventually c d φ)).leafCount =
      (b - a + 1) * (STLFormula.eventually c d φ).leafCount := by rfl

@[simp] theorem leafCount_eventually_always {Atom : Type u} (a b c d : ℕ) (φ : SSTLFormula Atom) :
    (STLFormula.eventually a b (.always c d φ)).leafCount =
      (b - a + 1) * (STLFormula.always c d φ).leafCount := by rfl

@[simp] theorem leafCount_bUntil_atom_eventually {Atom : Type u} (a b c d : ℕ) (p : Atom)
    (φ : SSTLFormula Atom) :
    (STLFormula.bUntil a b (.atom p) (.eventually c d φ)).leafCount =
      (b - a + 1) * (STLFormula.eventually c d φ).leafCount := by rfl

end STLFormula

/-- Continuous-time STL Boolean satisfaction `(s, t) ⊨ φ` over `ℝ≥0` (Definition 2,
`def:stl-semantics`). -/
def stlSat {Atom : Type u} (s : NNReal → Atom → Bool) :
    NNReal → STLFormula Atom NNReal → Prop
  | _, .top => True
  | t, .atom p => s t p = true
  | t, .neg φ => ¬ stlSat s t φ
  | t, .and φ ψ => stlSat s t φ ∧ stlSat s t ψ
  | t, .or φ ψ => stlSat s t φ ∨ stlSat s t ψ
  | t, .always a b φ => ∀ t', t + a ≤ t' → t' ≤ t + b → stlSat s t' φ
  | t, .eventually a b φ => ∃ t', t + a ≤ t' ∧ t' ≤ t + b ∧ stlSat s t' φ
  | t, .bUntil a b ψ φ =>
      ∃ t', t + a ≤ t' ∧ t' ≤ t + b ∧ stlSat s t' φ ∧
        ∀ t'', t ≤ t'' → t'' < t' → stlSat s t'' ψ

theorem stlSat_atom_iff {Atom : Type u} (s : NNReal → Atom → Bool) (t : NNReal) (p : Atom) :
    stlSat s t (.atom p) ↔ s t p = true := by rfl

theorem stlSat_bUntil_iff {Atom : Type u} (s : NNReal → Atom → Bool) (t a b : NNReal)
    (ψ φ : STLFormula Atom NNReal) :
    stlSat s t (.bUntil a b ψ φ) ↔
      ∃ t', t + a ≤ t' ∧ t' ≤ t + b ∧ stlSat s t' φ ∧
        ∀ t'', t ≤ t'' → t'' < t' → stlSat s t'' ψ := by rfl

/-- Discrete-time Synchronous STL (SSTL) Boolean satisfaction `(s, t) ⊨ φ` over infinite traces
`s : ωSequence (Atom → Bool)` and tick indices `t : ℕ` (Definition 3, `def:sstl`). -/
def sstlSat {Atom : Type u} (s : ωSequence (Atom → Bool)) :
    ℕ → SSTLFormula Atom → Prop
  | _, .top => True
  | t, .atom p => s t p = true
  | t, .neg φ => ¬ sstlSat s t φ
  | t, .and φ ψ => sstlSat s t φ ∧ sstlSat s t ψ
  | t, .or φ ψ => sstlSat s t φ ∨ sstlSat s t ψ
  | t, .always a b φ => ∀ t', t + a ≤ t' → t' ≤ t + b → sstlSat s t' φ
  | t, .eventually a b φ => ∃ t', t + a ≤ t' ∧ t' ≤ t + b ∧ sstlSat s t' φ
  | t, .bUntil a b ψ φ =>
      ∃ t', t + a ≤ t' ∧ t' ≤ t + b ∧ sstlSat s t' φ ∧
        ∀ t'', t ≤ t'' → t'' < t' → sstlSat s t'' ψ

/-- Executable Boolean evaluator for discrete-time SSTL satisfaction on infinite traces. -/
def sstlSatBool {Atom : Type u} (s : ωSequence (Atom → Bool)) :
    ℕ → SSTLFormula Atom → Bool
  | _, .top => true
  | t, .atom p => s t p
  | t, .neg φ => !sstlSatBool s t φ
  | t, .and φ ψ => sstlSatBool s t φ && sstlSatBool s t ψ
  | t, .or φ ψ => sstlSatBool s t φ || sstlSatBool s t ψ
  | t, .always a b φ => allIcc (t + a) (t + b) (fun t' ↦ sstlSatBool s t' φ)
  | t, .eventually a b φ => anyIcc (t + a) (t + b) (fun t' ↦ sstlSatBool s t' φ)
  | t, .bUntil a b ψ φ =>
      anyIcc (t + a) (t + b) fun t' ↦
        sstlSatBool s t' φ && allIco t t' (fun t'' ↦ sstlSatBool s t'' ψ)

/-- The executable Boolean evaluator `sstlSatBool` agrees exactly with propositional satisfaction
`sstlSat`. -/
theorem sstlSatBool_eq_true_iff {Atom : Type u} (s : ωSequence (Atom → Bool))
    (t : ℕ) (φ : SSTLFormula Atom) :
    sstlSatBool s t φ = true ↔ sstlSat s t φ := by
  induction φ generalizing t with
  | top => simp [sstlSatBool, sstlSat]
  | atom p => simp [sstlSatBool, sstlSat]
  | neg φ ih =>
    simp only [sstlSatBool, sstlSat, Bool.not_eq_true']
    rw [← ih t]
    cases sstlSatBool s t φ <;> decide
  | and φ ψ ih₁ ih₂ => simp [sstlSatBool, sstlSat, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [sstlSatBool, sstlSat, ih₁, ih₂]
  | always a b φ ih =>
    simp only [sstlSatBool, sstlSat, allIcc_eq_true_iff, ih]
  | eventually a b φ ih =>
    simp only [sstlSatBool, sstlSat, anyIcc_eq_true_iff, ih]
  | bUntil a b ψ φ ihψ ihφ =>
    simp only [sstlSatBool, sstlSat, anyIcc_eq_true_iff, Bool.and_eq_true, allIco_eq_true_iff,
      ihψ, ihφ]

/-- Decidability of discrete SSTL satisfaction. -/
instance instDecidableSstlSat {Atom : Type u} (s : ωSequence (Atom → Bool))
    (t : ℕ) (φ : SSTLFormula Atom) : Decidable (sstlSat s t φ) :=
  decidable_of_iff (sstlSatBool s t φ = true) (sstlSatBool_eq_true_iff s t φ)

/-- Derived operator identity for `◇_{[a,b]} φ` in continuous-time STL (Definition 7,
`eq:ev-from-u`). -/
theorem stlSat_eventually_iff_top_bUntil {Atom : Type u} (s : NNReal → Atom → Bool)
    (t a b : NNReal) (φ : STLFormula Atom NNReal) :
    stlSat s t (.eventually a b φ) ↔ stlSat s t (.bUntil a b .top φ) := by
  simp [stlSat]

/-- Derived operator identity for `□_{[a,b]} φ` in continuous-time STL (Definition 7,
`eq:al-from-u`). -/
theorem stlSat_always_iff_neg_top_bUntil_neg {Atom : Type u} (s : NNReal → Atom → Bool)
    (t a b : NNReal) (φ : STLFormula Atom NNReal) :
    stlSat s t (.always a b φ) ↔ stlSat s t (.neg (.bUntil a b .top (.neg φ))) := by
  simp [stlSat]

/-- Derived operator identity for `◇_{[a,b]} φ` in discrete-time SSTL (Definition 7,
`eq:ev-from-u`). -/
theorem sstlSat_eventually_iff_top_bUntil {Atom : Type u} (s : ωSequence (Atom → Bool))
    (t a b : ℕ) (φ : SSTLFormula Atom) :
    sstlSat s t (.eventually a b φ) ↔ sstlSat s t (.bUntil a b .top φ) := by
  simp [sstlSat]

/-- Derived operator identity for `□_{[a,b]} φ` in discrete-time SSTL (Definition 7,
`eq:al-from-u`). -/
theorem sstlSat_always_iff_neg_top_bUntil_neg {Atom : Type u} (s : ωSequence (Atom → Bool))
    (t a b : ℕ) (φ : SSTLFormula Atom) :
    sstlSat s t (.always a b φ) ↔ sstlSat s t (.neg (.bUntil a b .top (.neg φ))) := by
  simp [sstlSat]

/-- Embed a discrete SSTL formula with integer tick bounds into continuous-time STL by casting
bounds along `ℕ → ℝ≥0`. -/
def embedSSTL {Atom : Type u} : SSTLFormula Atom → STLFormula Atom NNReal
  | .top => .top
  | .atom p => .atom p
  | .neg φ => .neg (embedSSTL φ)
  | .and φ ψ => .and (embedSSTL φ) (embedSSTL ψ)
  | .or φ ψ => .or (embedSSTL φ) (embedSSTL ψ)
  | .always a b φ => .always a b (embedSSTL φ)
  | .eventually a b φ => .eventually a b (embedSSTL φ)
  | .bUntil a b ψ φ => .bUntil a b (embedSSTL ψ) (embedSSTL φ)

/-- Zero-order hold embedding of a discrete trace `s` into a piecewise-constant continuous-time
signal on `ℝ≥0`, constant on each half-open tick interval `[n, n + 1)`. -/
noncomputable def zeroOrderHold {Atom : Type u} (s : ωSequence (Atom → Bool)) :
    NNReal → Atom → Bool :=
  fun t p ↦ s ⌊(t : ℝ)⌋₊ p

@[simp] theorem embedSSTL_atom {Atom : Type u} (p : Atom) :
    embedSSTL (STLFormula.atom p : SSTLFormula Atom) = .atom p := by rfl

@[simp] theorem embedSSTL_bUntil {Atom : Type u} (a b : ℕ) (ψ φ : SSTLFormula Atom) :
    embedSSTL (STLFormula.bUntil a b ψ φ) = .bUntil a b (embedSSTL ψ) (embedSSTL φ) := by rfl

theorem zeroOrderHold_eq_of_floor {Atom : Type u} (s : ωSequence (Atom → Bool))
    {r : NNReal} {n : ℕ} (hr : ⌊(r : ℝ)⌋₊ = n) (p : Atom) :
    zeroOrderHold s r p = s n p := by
  simp [zeroOrderHold, hr]

@[simp] theorem zeroOrderHold_natCast {Atom : Type u} (s : ωSequence (Atom → Bool))
    (n : ℕ) (p : Atom) :
    zeroOrderHold s (n : NNReal) p = s n p := by
  simp [zeroOrderHold]

/-- Predicate characterizing STL formulas built from atoms, Boolean connectives, `□`, and `◇`
(without nested `U`). -/
def STLFormula.UntilFree {Atom : Type u} {Time : Type v} : STLFormula Atom Time → Prop
  | .top => True
  | .atom _ => True
  | .neg φ => φ.UntilFree
  | .and φ ψ => φ.UntilFree ∧ ψ.UntilFree
  | .or φ ψ => φ.UntilFree ∧ ψ.UntilFree
  | .always _ _ φ => φ.UntilFree
  | .eventually _ _ φ => φ.UntilFree
  | .bUntil _ _ _ _ => False

/-- On a zero-order-hold continuous signal (constant on each half-open tick `[n, n + 1)`),
continuous-time STL satisfaction of any `UntilFree` embedded SSTL formula at any real time
`r ∈ [t, t + 1)` agrees with discrete-time SSTL satisfaction at tick `t` (Definition 3,
`def:sstl`). -/
theorem stlSat_zeroOrderHold_iff {Atom : Type u} (s : ωSequence (Atom → Bool))
    {φ : SSTLFormula Atom} (hφ : φ.UntilFree) :
    ∀ (t : ℕ) (r : NNReal), ⌊(r : ℝ)⌋₊ = t →
      (stlSat (zeroOrderHold s) r (embedSSTL φ) ↔ sstlSat s t φ) := by
  induction φ with
  | top => intro _ _ _; simp [embedSSTL, stlSat, sstlSat]
  | atom p =>
    intro t r hr
    simp [embedSSTL, stlSat, sstlSat, zeroOrderHold, hr]
  | neg φ ih =>
    intro t r hr
    simp [embedSSTL, stlSat, sstlSat, ih hφ t r hr]
  | and φ ψ ih₁ ih₂ =>
    intro t r hr
    simp [embedSSTL, stlSat, sstlSat, ih₁ hφ.1 t r hr, ih₂ hφ.2 t r hr]
  | or φ ψ ih₁ ih₂ =>
    intro t r hr
    simp [embedSSTL, stlSat, sstlSat, ih₁ hφ.1 t r hr, ih₂ hφ.2 t r hr]
  | always a b φ ih =>
    intro t r hr
    have htr : (t : ℝ) ≤ r ∧ (r : ℝ) < (t : ℝ) + 1 := by
      have h1 : (t : ℝ) ≤ (r : ℝ) := hr ▸ Nat.floor_le r.coe_nonneg
      have h2 : (r : ℝ) < (t : ℝ) + 1 := by
        have := Nat.lt_floor_add_one (r : ℝ)
        rwa [hr] at this
      exact ⟨h1, h2⟩
    constructor
    · intro h t' hlo hhi
      have hd : t' - t ∈ Set.Icc a b := ⟨by omega, by omega⟩
      have hr' : ⌊((r + ((t' - t : ℕ) : NNReal) : NNReal) : ℝ)⌋₊ = t' := by
        rw [NNReal.coe_add, NNReal.coe_natCast, Nat.floor_add_natCast r.coe_nonneg, hr]
        omega
      have h1 : r + (a : NNReal) ≤ r + ((t' - t : ℕ) : NNReal) := by
        gcongr
        exact_mod_cast hd.1
      have h2 : r + ((t' - t : ℕ) : NNReal) ≤ r + (b : NNReal) := by
        gcongr
        exact_mod_cast hd.2
      exact (ih hφ t' (r + ((t' - t : ℕ) : NNReal)) hr').mp (h _ h1 h2)
    · intro h r' hlo hhi
      set t' := ⌊(r' : ℝ)⌋₊
      have hlo' : t + a ≤ t' := by
        have h1 : ((t + a : ℕ) : ℝ) ≤ (r' : ℝ) := by
          have : (r : ℝ) + (a : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hlo
          push_cast
          linarith [htr.1]
        exact Nat.le_floor h1
      have hhi' : t' ≤ t + b := by
        have h1 : (r' : ℝ) < ((t + b : ℕ) : ℝ) + 1 := by
          have : (r' : ℝ) ≤ (r : ℝ) + (b : ℝ) := by exact_mod_cast hhi
          push_cast
          linarith [htr.2]
        have h2 : (t' : ℝ) < ((t + b + 1 : ℕ) : ℝ) := by
          have := Nat.floor_le r'.coe_nonneg
          push_cast at h1 ⊢
          linarith
        have h3 : t' < t + b + 1 := by exact_mod_cast h2
        omega
      exact (ih hφ t' r' rfl).mpr (h t' hlo' hhi')
  | eventually a b φ ih =>
    intro t r hr
    have htr : (t : ℝ) ≤ r ∧ (r : ℝ) < (t : ℝ) + 1 := by
      have h1 : (t : ℝ) ≤ (r : ℝ) := hr ▸ Nat.floor_le r.coe_nonneg
      have h2 : (r : ℝ) < (t : ℝ) + 1 := by
        have := Nat.lt_floor_add_one (r : ℝ)
        rwa [hr] at this
      exact ⟨h1, h2⟩
    constructor
    · rintro ⟨r', hlo, hhi, hsat⟩
      set t' := ⌊(r' : ℝ)⌋₊
      have hlo' : t + a ≤ t' := by
        have h1 : ((t + a : ℕ) : ℝ) ≤ (r' : ℝ) := by
          have : (r : ℝ) + (a : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hlo
          push_cast
          linarith [htr.1]
        exact Nat.le_floor h1
      have hhi' : t' ≤ t + b := by
        have h1 : (r' : ℝ) < ((t + b : ℕ) : ℝ) + 1 := by
          have : (r' : ℝ) ≤ (r : ℝ) + (b : ℝ) := by exact_mod_cast hhi
          push_cast
          linarith [htr.2]
        have h2 : (t' : ℝ) < ((t + b + 1 : ℕ) : ℝ) := by
          have := Nat.floor_le r'.coe_nonneg
          push_cast at h1 ⊢
          linarith
        have h3 : t' < t + b + 1 := by exact_mod_cast h2
        omega
      exact ⟨t', hlo', hhi', (ih hφ t' r' rfl).mp hsat⟩
    · rintro ⟨t', hlo, hhi, hsat⟩
      have hd : t' - t ∈ Set.Icc a b := ⟨by omega, by omega⟩
      have hr' : ⌊((r + ((t' - t : ℕ) : NNReal) : NNReal) : ℝ)⌋₊ = t' := by
        rw [NNReal.coe_add, NNReal.coe_natCast, Nat.floor_add_natCast r.coe_nonneg, hr]
        omega
      have h1 : r + (a : NNReal) ≤ r + ((t' - t : ℕ) : NNReal) := by
        gcongr
        exact_mod_cast hd.1
      have h2 : r + ((t' - t : ℕ) : NNReal) ≤ r + (b : NNReal) := by
        gcongr
        exact_mod_cast hd.2
      exact ⟨r + ((t' - t : ℕ) : NNReal), h1, h2, (ih hφ t' _ hr').mpr hsat⟩
  | bUntil _ _ _ _ => exact False.elim hφ

/-- At integer tick instants `r = (t : ℝ≥0)`, continuous-time STL satisfaction of a bounded until
`ψ U_{[a,b]} φ` with `UntilFree` subformulas over a zero-order-hold signal agrees exactly with
discrete-time SSTL satisfaction at tick `t` (Definition 3, `def:sstl`). -/
theorem stlSat_zeroOrderHold_bUntil_iff {Atom : Type u} (s : ωSequence (Atom → Bool))
    {ψ φ : SSTLFormula Atom} (hψ : ψ.UntilFree) (hφ : φ.UntilFree) (a b t : ℕ) :
    stlSat (zeroOrderHold s) (t : NNReal) (embedSSTL (.bUntil a b ψ φ)) ↔
      sstlSat s t (.bUntil a b ψ φ) := by
  constructor
  · rintro ⟨r', hlo, hhi, hsatφ, hsatψ⟩
    set t' := ⌊(r' : ℝ)⌋₊
    have hlo' : t + a ≤ t' := by
      have h1 : ((t + a : ℕ) : ℝ) ≤ (r' : ℝ) := by
        push_cast
        exact_mod_cast hlo
      exact Nat.le_floor h1
    have hhi' : t' ≤ t + b := by
      have h1 : (t' : ℝ) ≤ ((t + b : ℕ) : ℝ) := by
        have h2 : (t' : ℝ) ≤ (r' : ℝ) := Nat.floor_le r'.coe_nonneg
        have h3 : (r' : ℝ) ≤ (t : ℝ) + (b : ℝ) := by exact_mod_cast hhi
        push_cast
        linarith
      exact_mod_cast h1
    refine ⟨t', hlo', hhi', (stlSat_zeroOrderHold_iff s hφ t' r' rfl).mp hsatφ,
      fun t'' hge hlt ↦ ?_⟩
    have hge_r : (t : NNReal) ≤ (t'' : NNReal) := by exact_mod_cast hge
    have hlt_r : (t'' : NNReal) < r' := by
      have h1 : (t' : ℝ) ≤ (r' : ℝ) := Nat.floor_le r'.coe_nonneg
      have h2 : (t'' : ℝ) < (t' : ℝ) := by exact_mod_cast hlt
      exact_mod_cast (show (t'' : ℝ) < (r' : ℝ) by linarith)
    exact (stlSat_zeroOrderHold_iff s hψ t'' (t'' : NNReal) (by simp)).mp
      (hsatψ (t'' : NNReal) hge_r hlt_r)
  · rintro ⟨t', hlo, hhi, hsatφ, hsatψ⟩
    have h1 : (t : NNReal) + (a : NNReal) ≤ (t' : NNReal) := by exact_mod_cast hlo
    have h2 : (t' : NNReal) ≤ (t : NNReal) + (b : NNReal) := by exact_mod_cast hhi
    refine ⟨(t' : NNReal), h1, h2,
      (stlSat_zeroOrderHold_iff s hφ t' (t' : NNReal) (by simp)).mpr hsatφ,
      fun r'' hge hlt ↦ ?_⟩
    set t'' := ⌊(r'' : ℝ)⌋₊
    have hge' : t ≤ t'' := by
      have : (t : ℝ) ≤ (r'' : ℝ) := by exact_mod_cast hge
      exact Nat.le_floor this
    have hlt' : t'' < t' := by
      have h3 : (t'' : ℝ) ≤ (r'' : ℝ) := Nat.floor_le r''.coe_nonneg
      have h4 : (r'' : ℝ) < (t' : ℝ) := by exact_mod_cast hlt
      exact_mod_cast (show (t'' : ℝ) < (t' : ℝ) by linarith)
    exact (stlSat_zeroOrderHold_iff s hψ t'' r'' rfl).mpr (hsatψ t'' hge' hlt')

/-! ### Section 2.3: Synchronous Programs and Observers -/

/-- A deterministic Mealy machine `(Q, q₀, In, Out, δ)` modeling a synchronous program
(Definition 4, `def:sync-program`). -/
@[ext] structure MealyMachine (Q : Type u) (In : Type v) (Out : Type w) where
  /-- Initial state `q₀ ∈ Q`. -/
  init : Q
  /-- Transition-and-output function `δ : Q → In → Q × Out`. -/
  step : Q → In → Q × Out

/-- A synchronous program over input variables `I`, output variables `O`, and value domain `V`,
with valuation spaces `Val(I) = I → V` and `Val(O) = O → V` (Definition 4, `def:sync-program`). -/
abbrev SynchronousProgram (Q : Type u) (I : Type v) (O : Type w) (V : Type z) :=
  MealyMachine Q (I → V) (O → V)

/-- Alarm output alphabet `{alarm, ⊥}` for a classical synchronous observer (Definition 5,
`def:sync-observer`). -/
inductive AlarmOutput where
  /-- Alarm raised (property violated or triggered). -/
  | alarm
  /-- No alarm (`⊥`). -/
  | quiet
  deriving DecidableEq, Repr

/-- A synchronous observer of a program with input alphabet `In` and output alphabet `Out`
(Definition 5, `def:sync-observer`). -/
abbrev SynchronousObserver (Q : Type u) (In : Type v) (Out : Type w) (ObsOut : Type z) :=
  MealyMachine Q (In × Out) ObsOut

namespace MealyMachine

/-- State of a Mealy machine after processing a finite list of inputs. -/
def runListState {Q : Type u} {In : Type v} {Out : Type w}
    (M : MealyMachine Q In Out) : Q → List In → Q
  | q, [] => q
  | q, x :: xs => runListState M (M.step q x).1 xs

/-- List of outputs produced by a Mealy machine on a finite list of inputs. -/
def runListOut {Q : Type u} {In : Type v} {Out : Type w}
    (M : MealyMachine Q In Out) : Q → List In → List Out
  | _, [] => []
  | q, x :: xs =>
      let res := M.step q x
      res.2 :: runListOut M res.1 xs

@[simp] theorem runListOut_length {Q : Type u} {In : Type v} {Out : Type w}
    (M : MealyMachine Q In Out) (q : Q) (xs : List In) :
    (M.runListOut q xs).length = xs.length := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih => simp [runListOut, ih]

/-- State of a Mealy machine immediately before tick `n` on an infinite input stream. -/
def stateAt {Q : Type u} {In : Type v} {Out : Type w}
    (M : MealyMachine Q In Out) (s : ωSequence In) : ℕ → Q
  | 0 => M.init
  | n + 1 => (M.step (M.stateAt s n) (s n)).1

/-- Output emitted by a Mealy machine at tick `n` on an infinite input stream. -/
def outputAt {Q : Type u} {In : Type v} {Out : Type w}
    (M : MealyMachine Q In Out) (s : ωSequence In) (n : ℕ) : Out :=
  (M.step (M.stateAt s n) (s n)).2

/-- Infinite output stream produced by a Mealy machine on an infinite input stream. -/
def runStream {Q : Type u} {In : Type v} {Out : Type w}
    (M : MealyMachine Q In Out) (s : ωSequence In) : ωSequence Out :=
  ⟨M.outputAt s⟩

@[simp] theorem stateAt_zero {Q : Type u} {In : Type v} {Out : Type w}
    (M : MealyMachine Q In Out) (s : ωSequence In) :
    M.stateAt s 0 = M.init := by rfl

@[simp] theorem stateAt_succ {Q : Type u} {In : Type v} {Out : Type w}
    (M : MealyMachine Q In Out) (s : ωSequence In) (n : ℕ) :
    M.stateAt s (n + 1) = (M.step (M.stateAt s n) (s n)).1 := by rfl

theorem outputAt_eq {Q : Type u} {In : Type v} {Out : Type w}
    (M : MealyMachine Q In Out) (s : ωSequence In) (n : ℕ) :
    M.outputAt s n = (M.step (M.stateAt s n) (s n)).2 := by rfl

@[simp] theorem runStream_apply {Q : Type u} {In : Type v} {Out : Type w}
    (M : MealyMachine Q In Out) (s : ωSequence In) (n : ℕ) :
    M.runStream s n = M.outputAt s n := by rfl

/-- Underlying deterministic transition system (`Cslib.FLTS`) of a Mealy machine. -/
def toFLTS {Q : Type u} {In : Type v} {Out : Type w}
    (M : MealyMachine Q In Out) : FLTS Q In where
  tr q x := (M.step q x).1

theorem toFLTS_mtr_eq_runListState {Q : Type u} {In : Type v} {Out : Type w}
    (M : MealyMachine Q In Out) (q : Q) (xs : List In) :
    M.toFLTS.mtr q xs = M.runListState q xs := by
  induction xs generalizing q with
  | nil => exact FLTS.mtr_nil_eq
  | cons x xs ih =>
    have hstep : M.toFLTS.mtr q [x] = (M.step q x).1 := by
      rw [show [x] = [] ++ [x] from rfl, FLTS.mtr_concat_eq, FLTS.mtr_nil_eq]
      rfl
    rw [show x :: xs = [x] ++ xs from rfl, FLTS.mtr_append_eq, hstep]
    exact ih (M.step q x).1

/-- Every Mealy machine is a string transducer in the sense of `Cslib.Automata.Transducer`. -/
instance instTransducer {Q : Type u} {In : Type v} {Out : Type v} :
    Cslib.Automata.Transducer (MealyMachine Q In Out) In Out where
  Translates M xs ys := ys = M.runListOut M.init xs

/-- Every Mealy machine is causal: its state before tick `n` depends only on inputs strictly before
`n`, and its output at tick `n` depends only on inputs on ticks `0, …, n`. -/
theorem stateAt_congr {Q : Type u} {In : Type v} {Out : Type w}
    (M : MealyMachine Q In Out) {s₁ s₂ : ωSequence In} {n : ℕ}
    (h : ∀ k < n, s₁ k = s₂ k) :
    M.stateAt s₁ n = M.stateAt s₂ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [stateAt_succ]
    rw [ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

/-- Prefix causality of Mealy machine outputs. -/
theorem outputAt_congr {Q : Type u} {In : Type v} {Out : Type w}
    (M : MealyMachine Q In Out) {s₁ s₂ : ωSequence In} {n : ℕ}
    (h : ∀ k ≤ n, s₁ k = s₂ k) :
    M.outputAt s₁ n = M.outputAt s₂ n := by
  simp only [outputAt]
  rw [M.stateAt_congr (fun k hk ↦ h k (Nat.le_of_lt hk)), h n le_rfl]

/-- Parallel synchronous composition `P || P_φ` of a synchronous program `P` with an observer
`P_φ` watching both inputs and outputs of `P` (Definition 5, `def:sync-observer`). -/
def parallelCompose {Q₁ : Type u} {Q₂ : Type u'} {In : Type v} {Out : Type w} {ObsOut : Type z}
    (P : MealyMachine Q₁ In Out) (Obs : SynchronousObserver Q₂ In Out ObsOut) :
    MealyMachine (Q₁ × Q₂) In (Out × ObsOut) where
  init := (P.init, Obs.init)
  step q x :=
    let resP := P.step q.1 x
    let resObs := Obs.step q.2 (x, resP.2)
    ((resP.1, resObs.1), (resP.2, resObs.2))

/-- The state of `P || P_φ` at tick `n` tracks the exact states of `P` and `P_φ` running in
lock-step. -/
theorem parallelCompose_stateAt {Q₁ : Type u} {Q₂ : Type u'} {In : Type v} {Out : Type w}
    {ObsOut : Type z} (P : MealyMachine Q₁ In Out)
    (Obs : SynchronousObserver Q₂ In Out ObsOut) (s : ωSequence In) (n : ℕ) :
    (P.parallelCompose Obs).stateAt s n =
      (P.stateAt s n, Obs.stateAt (ωSequence.zip Prod.mk s (P.runStream s)) n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [stateAt_succ, ih]
    rfl

/-- The output of `P || P_φ` at every tick `n` is the pair of `P`'s output and the observer's
verdict on `(s, P.runStream s)`. -/
theorem parallelCompose_outputAt {Q₁ : Type u} {Q₂ : Type u'} {In : Type v} {Out : Type w}
    {ObsOut : Type z} (P : MealyMachine Q₁ In Out)
    (Obs : SynchronousObserver Q₂ In Out ObsOut) (s : ωSequence In) (n : ℕ) :
    (P.parallelCompose Obs).outputAt s n =
      (P.outputAt s n, Obs.outputAt (ωSequence.zip Prod.mk s (P.runStream s)) n) := by
  unfold outputAt
  rw [parallelCompose_stateAt]
  rfl

end MealyMachine

/-! ### Section 2.4: Three-Valued (Kleene) Streaming Semantics & Explicit Verdicts -/

/-- The observer's Boolean-pair encoding `(pos, neg) ∈ 𝔹²` of a three-valued Kleene verdict
(Definition 6, `def:three-valued`). -/
@[ext] structure VerdictPair where
  /-- Positive definitive verdict (`def_true`, `⟦φ⟧⁺`). -/
  pos : Bool
  /-- Negative definitive verdict (`def_false`, `⟦φ⟧⁻`). -/
  neg : Bool
  deriving DecidableEq, Repr

namespace VerdictPair

/-- The Kleene mutual-exclusion invariant `pos ∧ neg = false` (Property 1,
`prop:kleene-invariant`). -/
def Valid (v : VerdictPair) : Prop :=
  (v.pos && v.neg) = false

theorem valid_iff {v : VerdictPair} : v.Valid ↔ (v.pos && v.neg) = false := by rfl

instance instDecidablePredValid : DecidablePred Valid :=
  fun v ↦ decidable_of_iff ((v.pos && v.neg) = false) valid_iff.symm

/-- Constant `def_true` pair `(true, false)`. -/
def defTrue : VerdictPair := ⟨true, false⟩

/-- Constant `def_false` pair `(false, true)`. -/
def defFalse : VerdictPair := ⟨false, true⟩

/-- Constant `unknown` pair `(false, false)`. -/
def unknown : VerdictPair := ⟨false, false⟩

/-- Lift a Boolean to a definite `VerdictPair`: `(b, ¬b)`. -/
def ofBool (b : Bool) : VerdictPair := ⟨b, !b⟩

/-- Kleene negation on pairs: swap `pos` and `neg` (Section 2.4, line 355). -/
def kNot (v : VerdictPair) : VerdictPair := ⟨v.neg, v.pos⟩

/-- Kleene conjunction on pairs (Section 2.4, line 345). -/
def kAnd (v w : VerdictPair) : VerdictPair := ⟨v.pos && w.pos, v.neg || w.neg⟩

/-- Kleene disjunction on pairs (Section 2.4, line 350). -/
def kOr (v w : VerdictPair) : VerdictPair := ⟨v.pos || w.pos, v.neg && w.neg⟩

/-- Encode a canonical `Cslib.Logic.Kleene.Value` into its `(pos, neg)` pair. -/
def ofKleene : Kleene.Value → VerdictPair
  | .true => defTrue
  | .false => defFalse
  | .unknown => unknown

/-- Decode a valid `(pos, neg)` pair into `Cslib.Logic.Kleene.Value`. -/
def toKleene (v : VerdictPair) : Kleene.Value :=
  if v.pos then .true else if v.neg then .false else .unknown

@[simp] theorem pos_defTrue : defTrue.pos = true := by rfl
@[simp] theorem neg_defTrue : defTrue.neg = false := by rfl
@[simp] theorem pos_defFalse : defFalse.pos = false := by rfl
@[simp] theorem neg_defFalse : defFalse.neg = true := by rfl
@[simp] theorem pos_unknown : unknown.pos = false := by rfl
@[simp] theorem neg_unknown : unknown.neg = false := by rfl
@[simp] theorem pos_ofBool (b : Bool) : (ofBool b).pos = b := by rfl
@[simp] theorem neg_ofBool (b : Bool) : (ofBool b).neg = !b := by rfl
@[simp] theorem pos_kNot (v : VerdictPair) : v.kNot.pos = v.neg := by rfl
@[simp] theorem neg_kNot (v : VerdictPair) : v.kNot.neg = v.pos := by rfl
@[simp] theorem pos_kAnd (v w : VerdictPair) : (v.kAnd w).pos = (v.pos && w.pos) := by rfl
@[simp] theorem neg_kAnd (v w : VerdictPair) : (v.kAnd w).neg = (v.neg || w.neg) := by rfl
@[simp] theorem pos_kOr (v w : VerdictPair) : (v.kOr w).pos = (v.pos || w.pos) := by rfl
@[simp] theorem neg_kOr (v w : VerdictPair) : (v.kOr w).neg = (v.neg && w.neg) := by rfl
@[simp] theorem kNot_kNot (v : VerdictPair) : v.kNot.kNot = v := by rfl
@[simp] theorem kNot_unknown : unknown.kNot = unknown := by rfl
@[simp] theorem kOr_unknown : unknown.kOr unknown = unknown := by rfl
@[simp] theorem kNot_ofBool (b : Bool) : (ofBool b).kNot = ofBool (!b) := by
  cases b <;> rfl
@[simp] theorem kAnd_ofBool (a b : Bool) : (ofBool a).kAnd (ofBool b) = ofBool (a && b) := by
  cases a <;> cases b <;> rfl
@[simp] theorem kOr_ofBool (a b : Bool) : (ofBool a).kOr (ofBool b) = ofBool (a || b) := by
  cases a <;> cases b <;> rfl
@[simp] theorem ofBool_true : ofBool true = defTrue := by rfl
@[simp] theorem ofBool_false : ofBool false = defFalse := by rfl
@[simp] theorem toKleene_defTrue : defTrue.toKleene = .true := by rfl
@[simp] theorem toKleene_defFalse : defFalse.toKleene = .false := by rfl
@[simp] theorem toKleene_unknown : unknown.toKleene = .unknown := by rfl
@[simp] theorem toKleene_ofBool (b : Bool) : (ofBool b).toKleene = Kleene.Value.ofBool b := by
  cases b <;> rfl

@[simp] theorem ofKleene_true : ofKleene .true = defTrue := by rfl
@[simp] theorem ofKleene_false : ofKleene .false = defFalse := by rfl
@[simp] theorem ofKleene_unknown : ofKleene .unknown = unknown := by rfl

@[simp] theorem valid_defTrue : defTrue.Valid := by rfl
@[simp] theorem valid_defFalse : defFalse.Valid := by rfl
@[simp] theorem valid_unknown : unknown.Valid := by rfl

@[simp] theorem valid_ofBool (b : Bool) : (ofBool b).Valid := by
  cases b <;> rfl

@[simp] theorem valid_ofKleene (k : Kleene.Value) : (ofKleene k).Valid := by
  cases k <;> rfl

@[simp] theorem toKleene_ofKleene (k : Kleene.Value) : (ofKleene k).toKleene = k := by
  cases k <;> rfl

/-- On mutually exclusive pairs (`v.Valid`), `ofKleene` and `toKleene` are mutual inverses
(Section 2.4, lines 332–334). -/
theorem ofKleene_toKleene {v : VerdictPair} (hv : v.Valid) :
    ofKleene v.toKleene = v := by
  rcases v with ⟨p, n⟩
  cases p <;> cases n <;> simp_all [Valid, toKleene, ofKleene, defTrue, defFalse, unknown]

/-- Equivalence between mutually exclusive `(pos, neg)` pairs and `Cslib.Logic.Kleene.Value`. -/
def validEquivKleene : { v : VerdictPair // v.Valid } ≃ Kleene.Value where
  toFun v := v.1.toKleene
  invFun k := ⟨ofKleene k, valid_ofKleene k⟩
  left_inv v := Subtype.ext (ofKleene_toKleene v.2)
  right_inv k := toKleene_ofKleene k

/-- Exactly one of `def_true` (`pos`), `def_false` (`neg`), or `unknown` (`¬pos ∧ ¬neg`) holds
for every mutually exclusive pair. -/
theorem trichotomy {v : VerdictPair} (hv : v.Valid) :
    (v.pos = true ∧ v.neg = false) ∨
    (v.pos = false ∧ v.neg = true) ∨
    (v.pos = false ∧ v.neg = false) := by
  rcases v with ⟨p, n⟩
  cases p <;> cases n <;> simp_all [Valid]

/-- Kleene negation preserves mutual exclusion. -/
theorem Valid.kNot {v : VerdictPair} (hv : v.Valid) : v.kNot.Valid := by
  rcases v with ⟨p, n⟩
  cases p <;> cases n <;> simp_all [Valid, VerdictPair.kNot]

/-- Kleene conjunction preserves mutual exclusion. -/
theorem Valid.kAnd {v w : VerdictPair} (hv : v.Valid) (hw : w.Valid) : (v.kAnd w).Valid := by
  rcases v with ⟨p₁, n₁⟩
  rcases w with ⟨p₂, n₂⟩
  cases p₁ <;> cases n₁ <;> cases p₂ <;> cases n₂ <;> simp_all [Valid, VerdictPair.kAnd]

/-- Kleene disjunction preserves mutual exclusion. -/
theorem Valid.kOr {v w : VerdictPair} (hv : v.Valid) (hw : w.Valid) : (v.kOr w).Valid := by
  rcases v with ⟨p₁, n₁⟩
  rcases w with ⟨p₂, n₂⟩
  cases p₁ <;> cases n₁ <;> cases p₂ <;> cases n₂ <;> simp_all [Valid, VerdictPair.kOr]

@[simp] theorem ofKleene_ofBool (b : Bool) : ofKleene (Kleene.Value.ofBool b) = ofBool b := by
  cases b <;> rfl

@[simp] theorem ofKleene_compl (k : Kleene.Value) : ofKleene kᶜ = (ofKleene k).kNot := by
  cases k <;> rfl

@[simp] theorem ofKleene_inf (a b : Kleene.Value) :
    ofKleene (a ⊓ b) = (ofKleene a).kAnd (ofKleene b) := by
  cases a <;> cases b <;> rfl

@[simp] theorem ofKleene_sup (a b : Kleene.Value) :
    ofKleene (a ⊔ b) = (ofKleene a).kOr (ofKleene b) := by
  cases a <;> cases b <;> rfl

theorem toKleene_kNot {v : VerdictPair} (hv : v.Valid) : v.kNot.toKleene = v.toKleeneᶜ := by
  rcases v with ⟨p, n⟩
  cases p <;> cases n <;> simp_all [Valid, VerdictPair.kNot, toKleene]

theorem toKleene_kAnd {v w : VerdictPair} (hv : v.Valid) (hw : w.Valid) :
    (v.kAnd w).toKleene = v.toKleene ⊓ w.toKleene := by
  rcases v with ⟨p₁, n₁⟩
  rcases w with ⟨p₂, n₂⟩
  cases p₁ <;> cases n₁ <;> cases p₂ <;> cases n₂ <;> simp_all [Valid, VerdictPair.kAnd, toKleene]

theorem toKleene_kOr {v w : VerdictPair} (hv : v.Valid) (hw : w.Valid) :
    (v.kOr w).toKleene = v.toKleene ⊔ w.toKleene := by
  rcases v with ⟨p₁, n₁⟩
  rcases w with ⟨p₂, n₂⟩
  cases p₁ <;> cases n₁ <;> cases p₂ <;> cases n₂ <;> simp_all [Valid, VerdictPair.kOr, toKleene]

/-- Monotonicity in `Cslib.Logic.Kleene.Value.InfoLE` (`⊑`) is equivalent to componentwise
implication on both `pos` and `neg` for mutually exclusive pairs. -/
theorem toKleene_infoLE_iff {v w : VerdictPair} (hv : v.Valid) (hw : w.Valid) :
    Kleene.Value.InfoLE v.toKleene w.toKleene ↔
      (v.pos = true → w.pos = true) ∧ (v.neg = true → w.neg = true) := by
  rcases v with ⟨p₁, n₁⟩
  rcases w with ⟨p₂, n₂⟩
  cases p₁ <;> cases n₁ <;> cases p₂ <;> cases n₂ <;>
    simp_all [Valid, toKleene, Kleene.Value.infoLE_def]

@[simp] theorem toKleene_eq_true_iff {v : VerdictPair} (hv : v.Valid) :
    v.toKleene = .true ↔ v.pos = true := by
  rcases v with ⟨p, n⟩
  cases p <;> cases n <;> simp_all [Valid, toKleene]

@[simp] theorem toKleene_eq_false_iff {v : VerdictPair} (hv : v.Valid) :
    v.toKleene = .false ↔ v.neg = true := by
  rcases v with ⟨p, n⟩
  cases p <;> cases n <;> simp_all [Valid, toKleene]

theorem toKleene_eq_unknown_iff {v : VerdictPair} (hv : v.Valid) :
    v.toKleene = .unknown ↔ v.pos = false ∧ v.neg = false := by
  rcases v with ⟨p, n⟩
  cases p <;> cases n <;> simp_all [Valid, toKleene]

end VerdictPair

/-- Three-valued universal-continuation (LTL₃-style) SSTL semantics `𝒱(φ, t)` over a finite
observed prefix `u` (Definition 6, `def:three-valued`). -/
noncomputable def ltl3Verdict {Atom : Type u} (u : List (Atom → Bool)) (t : ℕ)
    (φ : SSTLFormula Atom) : Kleene.Value :=
  @ite _ (∀ σ : ωSequence (Atom → Bool), sstlSat (u ++ω σ) t φ) (Classical.propDecidable _)
    .true
    (@ite _ (∀ σ : ωSequence (Atom → Bool), ¬ sstlSat (u ++ω σ) t φ) (Classical.propDecidable _)
      .false .unknown)

/-- The `(pos, neg)` verdict pair associated with `ltl3Verdict` (Definition 6,
`def:three-valued`). -/
noncomputable def ltl3Pair {Atom : Type u} (u : List (Atom → Bool)) (t : ℕ)
    (φ : SSTLFormula Atom) : VerdictPair :=
  VerdictPair.ofKleene (ltl3Verdict u t φ)

/-- **Property 1 (`prop:kleene-invariant`)** for the universal-continuation LTL₃ semantics:
`pos` and `neg` are never simultaneously `true`. -/
theorem ltl3Pair_valid {Atom : Type u} (u : List (Atom → Bool)) (t : ℕ) (φ : SSTLFormula Atom) :
    (ltl3Pair u t φ).Valid :=
  VerdictPair.valid_ofKleene _

theorem ltl3Verdict_eq_true_iff {Atom : Type u} (u : List (Atom → Bool)) (t : ℕ)
    (φ : SSTLFormula Atom) :
    ltl3Verdict u t φ = .true ↔ ∀ σ : ωSequence (Atom → Bool), sstlSat (u ++ω σ) t φ := by
  classical
  unfold ltl3Verdict
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h1⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h1⟩

theorem ltl3Verdict_eq_false_iff {Atom : Type u} (u : List (Atom → Bool)) (t : ℕ)
    (φ : SSTLFormula Atom) :
    ltl3Verdict u t φ = .false ↔ ∀ σ : ωSequence (Atom → Bool), ¬ sstlSat (u ++ω σ) t φ := by
  classical
  unfold ltl3Verdict
  split_ifs with h1 h2
  · constructor
    · intro h; exact absurd h (by decide)
    · intro h
      let σ₀ : ωSequence (Atom → Bool) := ⟨fun _ _ ↦ false⟩
      exact absurd (h1 σ₀) (h σ₀)
  · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h2⟩

/-- Congruence of `ltl3Verdict` for continuation-equivalent formulas. -/
theorem ltl3Verdict_congr {Atom : Type u} (u : List (Atom → Bool)) (t : ℕ)
    {φ ψ : SSTLFormula Atom}
    (h : ∀ σ : ωSequence (Atom → Bool), sstlSat (u ++ω σ) t φ ↔ sstlSat (u ++ω σ) t ψ) :
    ltl3Verdict u t φ = ltl3Verdict u t ψ := by
  classical
  unfold ltl3Verdict
  simp [h]

/-- Explicit positive verdict `⟦ψ U_{[a,b]} φ⟧⁺_t` of a bounded until (Definition 8,
`eq:until-pos`). -/
def untilPos (ψPos φPos : ℕ → Bool) (a b t : ℕ) : Bool :=
  anyIcc a b fun i ↦ φPos (t + i) && allIco 0 i (fun j ↦ ψPos (t + j))

/-- Explicit negative verdict `⟦ψ U_{[a,b]} φ⟧⁻_t` of a bounded until with explicit
early-termination and window-expiry disjuncts (Definition 8, `eq:until-neg`). -/
def untilNeg (ψNeg φNeg : ℕ → Bool) (a b t : ℕ) : Bool :=
  (anyIcc 0 b fun k ↦ ψNeg (t + k) && allIcc a (min k b) (fun i ↦ φNeg (t + i))) ||
    allIcc a b (fun i ↦ φNeg (t + i))

/-- Explicit verdict pair of a bounded until computed from child verdict streams. -/
def untilPair (ψ φ : ℕ → VerdictPair) (a b t : ℕ) : VerdictPair :=
  ⟨untilPos (fun k ↦ (ψ k).pos) (fun k ↦ (φ k).pos) a b t,
   untilNeg (fun k ↦ (ψ k).neg) (fun k ↦ (φ k).neg) a b t⟩

@[simp] theorem untilPair_pos (ψ φ : ℕ → VerdictPair) (a b t : ℕ) :
    (untilPair ψ φ a b t).pos = untilPos (fun k ↦ (ψ k).pos) (fun k ↦ (φ k).pos) a b t := by rfl

@[simp] theorem untilPair_neg (ψ φ : ℕ → VerdictPair) (a b t : ℕ) :
    (untilPair ψ φ a b t).neg = untilNeg (fun k ↦ (ψ k).neg) (fun k ↦ (φ k).neg) a b t := by rfl

theorem untilPos_eq_true_iff (ψPos φPos : ℕ → Bool) (a b t : ℕ) :
    untilPos ψPos φPos a b t = true ↔
      ∃ i, a ≤ i ∧ i ≤ b ∧ φPos (t + i) = true ∧ ∀ j < i, ψPos (t + j) = true := by
  simp only [untilPos, anyIcc_eq_true_iff, Bool.and_eq_true, allIco_eq_true_iff]
  constructor
  · rintro ⟨i, ha, hb, hφ, hψ⟩
    exact ⟨i, ha, hb, hφ, fun j hj ↦ hψ j (Nat.zero_le j) hj⟩
  · rintro ⟨i, ha, hb, hφ, hψ⟩
    exact ⟨i, ha, hb, hφ, fun j _ hj ↦ hψ j hj⟩

theorem untilNeg_eq_true_iff (ψNeg φNeg : ℕ → Bool) (a b t : ℕ) :
    untilNeg ψNeg φNeg a b t = true ↔
      (∃ k ≤ b, ψNeg (t + k) = true ∧ ∀ i, a ≤ i → i ≤ min k b → φNeg (t + i) = true) ∨
      (∀ i, a ≤ i → i ≤ b → φNeg (t + i) = true) := by
  simp only [untilNeg, Bool.or_eq_true, anyIcc_eq_true_iff, Bool.and_eq_true, allIcc_eq_true_iff]
  constructor
  · rintro (⟨k, _, hk, hψ, hφ⟩ | hall)
    · exact Or.inl ⟨k, hk, hψ, hφ⟩
    · exact Or.inr hall
  · rintro (⟨k, hk, hψ, hφ⟩ | hall)
    · exact Or.inl ⟨k, Nat.zero_le k, hk, hψ, hφ⟩
    · exact Or.inr hall

/-- `untilNeg` (Definition 8, `eq:until-neg`) is logically equivalent to the strong Kleene
De Morgan dual of `untilPos`: for every candidate offset `i ∈ [a, b]`, either `φ` is definitively
false at `t + i` or some earlier precondition `ψ` at `t + j` (`j < i`) is definitively false. -/
theorem untilNeg_eq_true_iff_kleeneDual (ψNeg φNeg : ℕ → Bool) (a b t : ℕ) :
    untilNeg ψNeg φNeg a b t = true ↔
      ∀ i, a ≤ i → i ≤ b → φNeg (t + i) = true ∨ ∃ j < i, ψNeg (t + j) = true := by
  rw [untilNeg_eq_true_iff]
  constructor
  · rintro (⟨k, hk, hψk, hφk⟩ | hφall) i ha hb
    · by_cases hik : i ≤ k
      · exact Or.inl (hφk i ha (le_min hik hb))
      · exact Or.inr ⟨k, by omega, hψk⟩
    · exact Or.inl (hφall i ha hb)
  · intro h
    by_cases hall : ∀ i, a ≤ i → i ≤ b → φNeg (t + i) = true
    · exact Or.inr hall
    · left
      have hex : ∃ i, a ≤ i ∧ i ≤ b ∧ φNeg (t + i) ≠ true := by
        push Not at hall
        exact hall
      classical
      let i₀ := Nat.find hex
      have hi₀ : a ≤ i₀ ∧ i₀ ≤ b ∧ φNeg (t + i₀) ≠ true := Nat.find_spec hex
      rcases h i₀ hi₀.1 hi₀.2.1 with hφ | ⟨k, hklt, hψk⟩
      · exact absurd hφ hi₀.2.2
      · refine ⟨k, by omega, hψk, fun i ha hle ↦ ?_⟩
        have hilt : i < i₀ := by omega
        have hmin := Nat.find_min hex hilt
        push Not at hmin
        exact hmin ha (by omega)

/-- Mutual exclusion for `untilPair`: whenever child verdict streams satisfy `Valid`, the explicit
until verdict pair also satisfies `Valid`. -/
theorem untilPair_valid {ψ φ : ℕ → VerdictPair}
    (hψ : ∀ k, (ψ k).Valid) (hφ : ∀ k, (φ k).Valid) (a b t : ℕ) :
    (untilPair ψ φ a b t).Valid := by
  simp only [VerdictPair.Valid, untilPair]
  by_contra h
  have hboth : untilPos (fun k ↦ (ψ k).pos) (fun k ↦ (φ k).pos) a b t = true ∧
      untilNeg (fun k ↦ (ψ k).neg) (fun k ↦ (φ k).neg) a b t = true := by
    revert h
    cases untilPos (fun k ↦ (ψ k).pos) (fun k ↦ (φ k).pos) a b t <;>
      cases untilNeg (fun k ↦ (ψ k).neg) (fun k ↦ (φ k).neg) a b t <;> decide
  obtain ⟨i, ha, hb, hφi, hψi⟩ := (untilPos_eq_true_iff _ _ _ _ _).mp hboth.1
  have hneg := (untilNeg_eq_true_iff_kleeneDual _ _ _ _ _).mp hboth.2 i ha hb
  rcases hneg with hφneg | ⟨j, hjlt, hψneg⟩
  · have hv := hφ (t + i)
    simp [VerdictPair.Valid, hφi, hφneg] at hv
  · have hv := hψ (t + j)
    have hψj := hψi j hjlt
    simp [VerdictPair.Valid, hψj, hψneg] at hv

/-- Atomic Kleene verdict environment induced by an infinite Boolean trace `s`:
at observation tick `n`, atom `p` at tick `t` evaluates to `(s t p, ¬s t p)` if `t ≤ n` and to
`unknown = (false, false)` if `t > n` (future ticks not yet observed). -/
def atomEnv {Atom : Type u} (s : ωSequence (Atom → Bool)) :
    Atom → ℕ → ℕ → VerdictPair :=
  fun p t n ↦ if t ≤ n then VerdictPair.ofBool (s t p) else VerdictPair.unknown

theorem atomEnv_valid {Atom : Type u} (s : ωSequence (Atom → Bool)) (p : Atom) (t n : ℕ) :
    (atomEnv s p t n).Valid := by
  unfold atomEnv
  split_ifs <;> simp

@[simp] theorem atomEnv_of_le {Atom : Type u} (s : ωSequence (Atom → Bool)) (p : Atom)
    {t n : ℕ} (h : t ≤ n) : atomEnv s p t n = VerdictPair.ofBool (s t p) := by
  simp [atomEnv, h]

@[simp] theorem atomEnv_of_gt {Atom : Type u} (s : ωSequence (Atom → Bool)) (p : Atom)
    {t n : ℕ} (h : n < t) : atomEnv s p t n = VerdictPair.unknown := by
  simp [atomEnv, Nat.not_le.mpr h]

/-- Explicit three-valued streaming semantics evaluated over a general Kleene verdict environment
`env : Atom → ℕ → ℕ → VerdictPair` (Definitions 7 & 8, `def:derived-ops`, `def:explicit-semantics`).
Here `t` is the anchor tick and `n` is the current observation tick. -/
def explicitPairEnv {Atom : Type u} (env : Atom → ℕ → ℕ → VerdictPair) :
    ℕ → ℕ → SSTLFormula Atom → VerdictPair
  | _, _, .top => VerdictPair.defTrue
  | t, n, .atom p => env p t n
  | t, n, .neg φ => (explicitPairEnv env t n φ).kNot
  | t, n, .and φ ψ => (explicitPairEnv env t n φ).kAnd (explicitPairEnv env t n ψ)
  | t, n, .or φ ψ => (explicitPairEnv env t n φ).kOr (explicitPairEnv env t n ψ)
  | t, n, .always a b φ =>
      (untilPair (fun _ ↦ VerdictPair.defTrue)
        (fun k ↦ (explicitPairEnv env k n φ).kNot) a b t).kNot
  | t, n, .eventually a b φ =>
      untilPair (fun _ ↦ VerdictPair.defTrue)
        (fun k ↦ explicitPairEnv env k n φ) a b t
  | t, n, .bUntil a b ψ φ =>
      untilPair (fun k ↦ explicitPairEnv env k n ψ)
        (fun k ↦ explicitPairEnv env k n φ) a b t

/-- Explicit three-valued streaming verdict pair `(⟦φ⟧⁺_t(n), ⟦φ⟧⁻_t(n))` of a bounded SSTL
formula `φ` anchored at tick `t` and observed at tick `n` on trace `s` (Definition 8,
`def:explicit-semantics`). -/
def explicitPair {Atom : Type u} (s : ωSequence (Atom → Bool)) (t n : ℕ)
    (φ : SSTLFormula Atom) : VerdictPair :=
  explicitPairEnv (atomEnv s) t n φ

/-- Explicit three-valued streaming verdict in `Cslib.Logic.Kleene.Value`. -/
def explicitVal {Atom : Type u} (s : ωSequence (Atom → Bool)) (t n : ℕ)
    (φ : SSTLFormula Atom) : Kleene.Value :=
  (explicitPair s t n φ).toKleene

@[simp] theorem explicitPairEnv_top {Atom : Type u} (env : Atom → ℕ → ℕ → VerdictPair) (t n : ℕ) :
    explicitPairEnv env t n .top = VerdictPair.defTrue := by rfl

@[simp] theorem explicitPairEnv_atom {Atom : Type u} (env : Atom → ℕ → ℕ → VerdictPair)
    (t n : ℕ) (p : Atom) : explicitPairEnv env t n (.atom p) = env p t n := by rfl

@[simp] theorem explicitPairEnv_neg {Atom : Type u} (env : Atom → ℕ → ℕ → VerdictPair)
    (t n : ℕ) (φ : SSTLFormula Atom) :
    explicitPairEnv env t n (.neg φ) = (explicitPairEnv env t n φ).kNot := by rfl

@[simp] theorem explicitPairEnv_and {Atom : Type u} (env : Atom → ℕ → ℕ → VerdictPair)
    (t n : ℕ) (φ ψ : SSTLFormula Atom) :
    explicitPairEnv env t n (.and φ ψ) =
      (explicitPairEnv env t n φ).kAnd (explicitPairEnv env t n ψ) := by rfl

@[simp] theorem explicitPairEnv_or {Atom : Type u} (env : Atom → ℕ → ℕ → VerdictPair)
    (t n : ℕ) (φ ψ : SSTLFormula Atom) :
    explicitPairEnv env t n (.or φ ψ) =
      (explicitPairEnv env t n φ).kOr (explicitPairEnv env t n ψ) := by rfl

@[simp] theorem explicitPairEnv_always {Atom : Type u} (env : Atom → ℕ → ℕ → VerdictPair)
    (t n a b : ℕ) (φ : SSTLFormula Atom) :
    explicitPairEnv env t n (.always a b φ) =
      (untilPair (fun _ ↦ VerdictPair.defTrue)
        (fun k ↦ (explicitPairEnv env k n φ).kNot) a b t).kNot := by rfl

@[simp] theorem explicitPairEnv_eventually {Atom : Type u} (env : Atom → ℕ → ℕ → VerdictPair)
    (t n a b : ℕ) (φ : SSTLFormula Atom) :
    explicitPairEnv env t n (.eventually a b φ) =
      untilPair (fun _ ↦ VerdictPair.defTrue)
        (fun k ↦ explicitPairEnv env k n φ) a b t := by rfl

@[simp] theorem explicitPairEnv_bUntil {Atom : Type u} (env : Atom → ℕ → ℕ → VerdictPair)
    (t n a b : ℕ) (ψ φ : SSTLFormula Atom) :
    explicitPairEnv env t n (.bUntil a b ψ φ) =
      untilPair (fun k ↦ explicitPairEnv env k n ψ)
        (fun k ↦ explicitPairEnv env k n φ) a b t := by rfl

@[simp] theorem explicitPair_top {Atom : Type u} (s : ωSequence (Atom → Bool)) (t n : ℕ) :
    explicitPair s t n .top = VerdictPair.defTrue := by rfl

@[simp] theorem explicitPair_atom {Atom : Type u} (s : ωSequence (Atom → Bool)) (t n : ℕ)
    (p : Atom) : explicitPair s t n (.atom p) = atomEnv s p t n := by rfl

@[simp] theorem explicitPair_neg {Atom : Type u} (s : ωSequence (Atom → Bool)) (t n : ℕ)
    (φ : SSTLFormula Atom) :
    explicitPair s t n (.neg φ) = (explicitPair s t n φ).kNot := by rfl

@[simp] theorem explicitPair_and {Atom : Type u} (s : ωSequence (Atom → Bool)) (t n : ℕ)
    (φ ψ : SSTLFormula Atom) :
    explicitPair s t n (.and φ ψ) = (explicitPair s t n φ).kAnd (explicitPair s t n ψ) := by rfl

@[simp] theorem explicitPair_or {Atom : Type u} (s : ωSequence (Atom → Bool)) (t n : ℕ)
    (φ ψ : SSTLFormula Atom) :
    explicitPair s t n (.or φ ψ) = (explicitPair s t n φ).kOr (explicitPair s t n ψ) := by rfl

@[simp] theorem explicitPair_always {Atom : Type u} (s : ωSequence (Atom → Bool)) (t n a b : ℕ)
    (φ : SSTLFormula Atom) :
    explicitPair s t n (.always a b φ) =
      (untilPair (fun _ ↦ VerdictPair.defTrue)
        (fun k ↦ (explicitPair s k n φ).kNot) a b t).kNot := by rfl

@[simp] theorem explicitPair_eventually {Atom : Type u} (s : ωSequence (Atom → Bool))
    (t n a b : ℕ) (φ : SSTLFormula Atom) :
    explicitPair s t n (.eventually a b φ) =
      untilPair (fun _ ↦ VerdictPair.defTrue) (fun k ↦ explicitPair s k n φ) a b t := by rfl

@[simp] theorem explicitPair_bUntil {Atom : Type u} (s : ωSequence (Atom → Bool))
    (t n a b : ℕ) (ψ φ : SSTLFormula Atom) :
    explicitPair s t n (.bUntil a b ψ φ) =
      untilPair (fun k ↦ explicitPair s k n ψ) (fun k ↦ explicitPair s k n φ) a b t := by rfl

theorem explicitVal_eq_toKleene {Atom : Type u} (s : ωSequence (Atom → Bool)) (t n : ℕ)
    (φ : SSTLFormula Atom) :
    explicitVal s t n φ = (explicitPair s t n φ).toKleene := by rfl

theorem explicitPair_eq_explicitPairEnv {Atom : Type u} (s : ωSequence (Atom → Bool)) (t n : ℕ)
    (φ : SSTLFormula Atom) :
    explicitPair s t n φ = explicitPairEnv (atomEnv s) t n φ := by rfl

@[simp] theorem sstlSatBool_top {Atom : Type u} (s : ωSequence (Atom → Bool)) (t : ℕ) :
    sstlSatBool s t .top = true := by rfl

@[simp] theorem sstlSatBool_atom {Atom : Type u} (s : ωSequence (Atom → Bool)) (t : ℕ)
    (p : Atom) : sstlSatBool s t (.atom p) = s t p := by rfl

@[simp] theorem sstlSatBool_neg {Atom : Type u} (s : ωSequence (Atom → Bool)) (t : ℕ)
    (φ : SSTLFormula Atom) : sstlSatBool s t (.neg φ) = !sstlSatBool s t φ := by rfl

@[simp] theorem sstlSatBool_and {Atom : Type u} (s : ωSequence (Atom → Bool)) (t : ℕ)
    (φ ψ : SSTLFormula Atom) :
    sstlSatBool s t (.and φ ψ) = (sstlSatBool s t φ && sstlSatBool s t ψ) := by rfl

@[simp] theorem sstlSatBool_or {Atom : Type u} (s : ωSequence (Atom → Bool)) (t : ℕ)
    (φ ψ : SSTLFormula Atom) :
    sstlSatBool s t (.or φ ψ) = (sstlSatBool s t φ || sstlSatBool s t ψ) := by rfl

theorem sstlSat_top {Atom : Type u} (s : ωSequence (Atom → Bool)) (t : ℕ) :
    sstlSat s t .top := by trivial

theorem sstlSat_atom_iff {Atom : Type u} (s : ωSequence (Atom → Bool)) (t : ℕ) (p : Atom) :
    sstlSat s t (.atom p) ↔ s t p = true := by rfl

theorem sstlSat_neg_iff {Atom : Type u} (s : ωSequence (Atom → Bool)) (t : ℕ)
    (φ : SSTLFormula Atom) : sstlSat s t (.neg φ) ↔ ¬ sstlSat s t φ := by rfl

theorem sstlSat_and_iff {Atom : Type u} (s : ωSequence (Atom → Bool)) (t : ℕ)
    (φ ψ : SSTLFormula Atom) :
    sstlSat s t (.and φ ψ) ↔ sstlSat s t φ ∧ sstlSat s t ψ := by rfl

theorem sstlSat_or_iff {Atom : Type u} (s : ωSequence (Atom → Bool)) (t : ℕ)
    (φ ψ : SSTLFormula Atom) :
    sstlSat s t (.or φ ψ) ↔ sstlSat s t φ ∨ sstlSat s t ψ := by rfl

theorem sstlSat_always_iff {Atom : Type u} (s : ωSequence (Atom → Bool)) (t a b : ℕ)
    (φ : SSTLFormula Atom) :
    sstlSat s t (.always a b φ) ↔ ∀ t', t + a ≤ t' → t' ≤ t + b → sstlSat s t' φ := by rfl

theorem sstlSat_eventually_iff {Atom : Type u} (s : ωSequence (Atom → Bool)) (t a b : ℕ)
    (φ : SSTLFormula Atom) :
    sstlSat s t (.eventually a b φ) ↔ ∃ t', t + a ≤ t' ∧ t' ≤ t + b ∧ sstlSat s t' φ := by rfl

theorem sstlSat_bUntil_iff {Atom : Type u} (s : ωSequence (Atom → Bool)) (t a b : ℕ)
    (ψ φ : SSTLFormula Atom) :
    sstlSat s t (.bUntil a b ψ φ) ↔
      ∃ t', t + a ≤ t' ∧ t' ≤ t + b ∧ sstlSat s t' φ ∧
        ∀ t'', t ≤ t'' → t'' < t' → sstlSat s t'' ψ := by rfl

end Papers.arxiv_2608_12693

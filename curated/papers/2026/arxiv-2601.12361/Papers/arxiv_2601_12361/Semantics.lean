module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Finkbeiner, Hadar Frenkel, Tim Rohde,
   "Complexity of Model Checking Second-Order Hyperproperties on Finite Structures",
   arXiv:2601.12361, https://arxiv.org/abs/2601.12361. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Papers.arxiv_2601_12361.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Set.Card

/-!
# Full Hyper²LTL, Fixpoint Hyper²LTL_fp, Model Checking Problems, and Encodings

This module completes Section 2 (`Preliminaries`) of Finkbeiner, Frenkel, and Rohde
(`arXiv:2601.12361`), defining full Hyper²LTL, the second-order alternation hierarchy
(`Σ_k`-Hyper²LTL, `Π_k`-Hyper²LTL), the duality transformation `Formula.dual`
(Observation `proofs:hatvarphi`), Fixpoint Hyper²LTL_fp and its unique least fixpoint, the six
model-checking decision problems, and canonical binary encodings for `Cslib.Complexity`.

## Main definitions

* `Formula`, `Formula.satisfies`, `Formula.Closed`, `Formula.models`, `Formula.soQuantifiers`,
  `Formula.soAlternations`, `Formula.outermostSO`, `Formula.IsSigmaK`, `Formula.IsPiK`,
  `Formula.dual`.
* `FixpointRule`, `FpFormula`, `fixpointSol`, `fixpointLfp`, `fixpointStep`,
  `FpFormula.satisfies`, `FpFormula.Closed`, `FpFormula.models`.
* `MCFixpointTree`, `MCFixpointAcyclic`, `MCHyper2Tree`, `MCHyper2Acyclic`,
  `MCFixpointTreeCombined`, `MCHyper2TreeCombined`.
* `encKripke`, `encFinTrace`, `encQFFormula`, `encFormula`, `encFixpointRule`, `encFpFormula`.

## Main results

* `Formula.satisfies_dual_iff`, `Formula.soAlternations_dual`, `Formula.outermostSO_dual`,
  `computableInPolyTime_dual`: full formalization of Observation `proofs:hatvarphi`.
* `fixpointSol_eq_singleton`: uniqueness of `sol(Π, Δ, (X, ∨, φ_fp))`.
* `fixpointIter_eq_lfp`: finite Knaster–Tarski convergence in at most `|T|` iterations.
-/

public section

namespace Papers.arxiv_2601_12361

open Turing.MultiTapeTM

/-! ### Full Hyper²LTL Syntax, Semantics, Alternation Hierarchy, and Duality -/

/-- The reserved special trace-set variable `𝔊`, denoting the set of all traces `T` (Section 2). -/
@[expose]
def globalSetVar : ℕ := 0

/-- Numeric value of `globalSetVar`. -/
theorem globalSetVar_eq : globalSetVar = 0 := rfl

/-- Full Hyper²LTL formulas `φ` (Section 2). -/
inductive Formula where
  /-- Universal second-order trace-set quantification `∀ X. φ`. -/
  | forallSet (setVar : ℕ) (body : Formula)
  /-- Existential second-order trace-set quantification `∃ X. φ`. -/
  | existsSet (setVar : ℕ) (body : Formula)
  /-- Universal first-order trace quantification `∀ π ∈ X. φ`. -/
  | forallTrace (traceVar : ℕ) (setVar : ℕ) (body : Formula)
  /-- Existential first-order trace quantification `∃ π ∈ X. φ`. -/
  | existsTrace (traceVar : ℕ) (setVar : ℕ) (body : Formula)
  /-- Quantifier-free matrix `ψ`. -/
  | qf (ψ : QFFormula)
  deriving DecidableEq, Repr, Inhabited

namespace Formula

/-- Satisfaction relation `ρ, Δ ⊨_T φ` for Hyper²LTL (Section 2). -/
@[expose]
def satisfies (T : Set Trace) (ρ : ℕ → Trace) (Δ : ℕ → Set Trace) : Formula → Prop
  | .forallSet X φ => ∀ A ⊆ T, satisfies T ρ (Function.update Δ X A) φ
  | .existsSet X φ => ∃ A ⊆ T, satisfies T ρ (Function.update Δ X A) φ
  | .forallTrace π X φ => ∀ t ∈ Δ X, satisfies T (Function.update ρ π t) Δ φ
  | .existsTrace π X φ => ∃ t ∈ Δ X, satisfies T (Function.update ρ π t) Δ φ
  | .qf ψ => QFFormula.satisfies ρ ψ

/-- Free trace variables of a Hyper²LTL formula. -/
@[expose]
def freeTraceVars : Formula → List ℕ
  | .forallSet _ φ => φ.freeTraceVars
  | .existsSet _ φ => φ.freeTraceVars
  | .forallTrace π _ φ => φ.freeTraceVars.filter (· != π)
  | .existsTrace π _ φ => φ.freeTraceVars.filter (· != π)
  | .qf ψ => ψ.freeTraceVars

/-- Free trace-set variables of a Hyper²LTL formula. -/
@[expose]
def freeSetVars : Formula → List ℕ
  | .forallSet X φ => φ.freeSetVars.filter (· != X)
  | .existsSet X φ => φ.freeSetVars.filter (· != X)
  | .forallTrace _ X φ => X :: φ.freeSetVars
  | .existsTrace _ X φ => X :: φ.freeSetVars
  | .qf _ => []

/-- A Hyper²LTL formula is closed if it has no free trace variables and no free trace-set
variables other than `𝔊` (`globalSetVar = 0`). -/
@[expose]
def Closed (φ : Formula) : Prop :=
  φ.freeTraceVars = [] ∧ ∀ X ∈ φ.freeSetVars, X = globalSetVar

/-- The initial trace assignment `∅` (totalized with the empty trace). -/
@[expose]
def emptyTraceEnv : ℕ → Trace :=
  fun _ _ ↦ ∅

/-- The initial trace-set assignment `[𝔊 ↦ T]` mapping `globalSetVar` to `T` and all other
variables to `∅`. -/
@[expose]
def initSetEnv (T : Set Trace) : ℕ → Set Trace :=
  fun X ↦ if X = globalSetVar then T else ∅

/-- Model satisfaction `K ⊨ φ` for a Kripke structure `K` and a Hyper²LTL formula `φ`. -/
@[expose]
def models (K : KripkeStructure) (φ : Formula) : Prop :=
  satisfies K.traces emptyTraceEnv (initSetEnv K.traces) φ

/-- Satisfaction equation for `forallSet`. -/
theorem satisfies_forallSet (T : Set Trace) (ρ : ℕ → Trace) (Δ : ℕ → Set Trace)
    (X : ℕ) (φ : Formula) :
    satisfies T ρ Δ (.forallSet X φ) ↔ ∀ A ⊆ T, satisfies T ρ (Function.update Δ X A) φ := Iff.rfl
/-- Satisfaction equation for `existsSet`. -/
theorem satisfies_existsSet (T : Set Trace) (ρ : ℕ → Trace) (Δ : ℕ → Set Trace)
    (X : ℕ) (φ : Formula) :
    satisfies T ρ Δ (.existsSet X φ) ↔ ∃ A ⊆ T, satisfies T ρ (Function.update Δ X A) φ := Iff.rfl
/-- Satisfaction equation for `forallTrace`. -/
theorem satisfies_forallTrace (T : Set Trace) (ρ : ℕ → Trace) (Δ : ℕ → Set Trace)
    (π X : ℕ) (φ : Formula) :
    satisfies T ρ Δ (.forallTrace π X φ) ↔
      ∀ t ∈ Δ X, satisfies T (Function.update ρ π t) Δ φ := Iff.rfl
/-- Satisfaction equation for `existsTrace`. -/
theorem satisfies_existsTrace (T : Set Trace) (ρ : ℕ → Trace) (Δ : ℕ → Set Trace)
    (π X : ℕ) (φ : Formula) :
    satisfies T ρ Δ (.existsTrace π X φ) ↔
      ∃ t ∈ Δ X, satisfies T (Function.update ρ π t) Δ φ := Iff.rfl
/-- Satisfaction equation for `qf`. -/
theorem satisfies_qf (T : Set Trace) (ρ : ℕ → Trace) (Δ : ℕ → Set Trace) (ψ : QFFormula) :
    satisfies T ρ Δ (.qf ψ) ↔ QFFormula.satisfies ρ ψ := Iff.rfl
/-- Free trace variables of `forallSet`. -/
theorem freeTraceVars_forallSet (X : ℕ) (φ : Formula) :
    (forallSet X φ).freeTraceVars = φ.freeTraceVars := rfl
/-- Free trace variables of `existsSet`. -/
theorem freeTraceVars_existsSet (X : ℕ) (φ : Formula) :
    (existsSet X φ).freeTraceVars = φ.freeTraceVars := rfl
/-- Free trace variables of `forallTrace`. -/
theorem freeTraceVars_forallTrace (π X : ℕ) (φ : Formula) :
    (forallTrace π X φ).freeTraceVars = φ.freeTraceVars.filter (· != π) := rfl
/-- Free trace variables of `existsTrace`. -/
theorem freeTraceVars_existsTrace (π X : ℕ) (φ : Formula) :
    (existsTrace π X φ).freeTraceVars = φ.freeTraceVars.filter (· != π) := rfl
/-- Free trace variables of `qf`. -/
theorem freeTraceVars_qf (ψ : QFFormula) : (qf ψ).freeTraceVars = ψ.freeTraceVars := rfl
/-- Free set variables of `forallSet`. -/
theorem freeSetVars_forallSet (X : ℕ) (φ : Formula) :
    (forallSet X φ).freeSetVars = φ.freeSetVars.filter (· != X) := rfl
/-- Free set variables of `existsSet`. -/
theorem freeSetVars_existsSet (X : ℕ) (φ : Formula) :
    (existsSet X φ).freeSetVars = φ.freeSetVars.filter (· != X) := rfl
/-- Free set variables of `forallTrace`. -/
theorem freeSetVars_forallTrace (π X : ℕ) (φ : Formula) :
    (forallTrace π X φ).freeSetVars = X :: φ.freeSetVars := rfl
/-- Free set variables of `existsTrace`. -/
theorem freeSetVars_existsTrace (π X : ℕ) (φ : Formula) :
    (existsTrace π X φ).freeSetVars = X :: φ.freeSetVars := rfl
/-- Free set variables of `qf`. -/
theorem freeSetVars_qf (ψ : QFFormula) : (qf ψ).freeSetVars = [] := rfl
/-- Characterization of `Formula.Closed`. -/
theorem closed_iff (φ : Formula) :
    φ.Closed ↔ φ.freeTraceVars = [] ∧ ∀ X ∈ φ.freeSetVars, X = globalSetVar := Iff.rfl
/-- Pointwise evaluation of `emptyTraceEnv`. -/
theorem emptyTraceEnv_apply (π i : ℕ) : emptyTraceEnv π i = ∅ := rfl
/-- Pointwise evaluation of `initSetEnv`. -/
theorem initSetEnv_apply (T : Set Trace) (X : ℕ) :
    initSetEnv T X = if X = globalSetVar then T else ∅ := rfl
/-- `initSetEnv T` maps `globalSetVar` to `T`. -/
theorem initSetEnv_global (T : Set Trace) : initSetEnv T globalSetVar = T := by
  simp [initSetEnv]
/-- `initSetEnv T` maps any non-global set variable to `∅`. -/
theorem initSetEnv_of_ne (T : Set Trace) {X : ℕ} (hX : X ≠ globalSetVar) :
    initSetEnv T X = ∅ := by
  simp [initSetEnv, hX]
/-- Characterization of `Formula.models`. -/
theorem models_iff (K : KripkeStructure) (φ : Formula) :
    φ.models K ↔ satisfies K.traces emptyTraceEnv (initSetEnv K.traces) φ := Iff.rfl

/-- Satisfaction depends only on free trace variables and free trace-set variables. -/
theorem satisfies_congr {T : Set Trace} {ρ₁ ρ₂ : ℕ → Trace} {Δ₁ Δ₂ : ℕ → Set Trace} {φ : Formula}
    (hρ : ∀ π ∈ φ.freeTraceVars, ρ₁ π = ρ₂ π)
    (hΔ : ∀ X ∈ φ.freeSetVars, Δ₁ X = Δ₂ X) :
    satisfies T ρ₁ Δ₁ φ ↔ satisfies T ρ₂ Δ₂ φ := by
  induction φ generalizing ρ₁ ρ₂ Δ₁ Δ₂ with
  | qf ψ =>
    exact QFFormula.satisfies_congr hρ
  | forallSet X φ ih =>
    refine forall₂_congr fun A _ ↦ ih hρ fun Y hY ↦ ?_
    by_cases hYX : Y = X
    · subst hYX; simp
    · simp only [Function.update_of_ne hYX]
      exact hΔ Y (by simp [freeSetVars, hY, hYX])
  | existsSet X φ ih =>
    refine exists_congr fun A ↦ and_congr_right fun _ ↦ ih hρ fun Y hY ↦ ?_
    by_cases hYX : Y = X
    · subst hYX; simp
    · simp only [Function.update_of_ne hYX]
      exact hΔ Y (by simp [freeSetVars, hY, hYX])
  | forallTrace π X φ ih =>
    have hX : Δ₁ X = Δ₂ X := hΔ X (by simp [freeSetVars])
    rw [satisfies, satisfies, hX]
    refine forall₂_congr fun t _ ↦ ih (fun v hv ↦ ?_) (fun Y hY ↦ hΔ Y (by simp [freeSetVars, hY]))
    by_cases hvπ : v = π
    · subst hvπ; simp
    · simp only [Function.update_of_ne hvπ]
      exact hρ v (by simp [freeTraceVars, hv, hvπ])
  | existsTrace π X φ ih =>
    have hX : Δ₁ X = Δ₂ X := hΔ X (by simp [freeSetVars])
    rw [satisfies, satisfies, hX]
    refine exists_congr fun t ↦ and_congr_right fun _ ↦
      ih (fun v hv ↦ ?_) (fun Y hY ↦ hΔ Y (by simp [freeSetVars, hY]))
    by_cases hvπ : v = π
    · subst hvπ; simp
    · simp only [Function.update_of_ne hvπ]
      exact hρ v (by simp [freeTraceVars, hv, hvπ])

/-- The sequence of second-order quantifiers in `φ` from outermost to innermost (`true` for `∃`,
`false` for `∀`), ignoring all first-order quantifiers (Section 2). -/
@[expose]
def soQuantifiers : Formula → List Bool
  | .forallSet _ φ => false :: φ.soQuantifiers
  | .existsSet _ φ => true :: φ.soQuantifiers
  | .forallTrace _ _ φ => φ.soQuantifiers
  | .existsTrace _ _ φ => φ.soQuantifiers
  | .qf _ => []

/-- Count adjacent alternations (`true ↔ false`) in a list of Boolean quantifier kinds. -/
@[expose]
def countAlternations : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | b₁ :: b₂ :: bs => (if b₁ ≠ b₂ then 1 else 0) + countAlternations (b₂ :: bs)

/-- The number of second-order quantifier alternations of `φ`. -/
@[expose]
def soAlternations (φ : Formula) : ℕ :=
  countAlternations φ.soQuantifiers

/-- The outermost second-order quantifier of `φ` (`some true` for `∃`, `some false` for `∀`,
`none` if `φ` is purely first-order). -/
@[expose]
def outermostSO (φ : Formula) : Option Bool :=
  φ.soQuantifiers.head?

/-- `φ` belongs to `Σ_k`-Hyper²LTL: outermost second-order quantifier is existential (`∃`) and
it has `k` second-order quantifier alternations (Section 2). -/
@[expose]
def IsSigmaK (k : ℕ) (φ : Formula) : Prop :=
  φ.outermostSO = some true ∧ φ.soAlternations = k

/-- `φ` belongs to `Π_k`-Hyper²LTL: outermost second-order quantifier is universal (`∀`) and
it has `k` second-order quantifier alternations (Section 2). -/
@[expose]
def IsPiK (k : ℕ) (φ : Formula) : Prop :=
  φ.outermostSO = some false ∧ φ.soAlternations = k

/-- Dual formula `φ̂` (Observation `proofs:hatvarphi`): every quantifier is replaced by its dual
and the innermost quantifier-free matrix is negated. -/
@[expose]
def dual : Formula → Formula
  | .forallSet X φ => .existsSet X φ.dual
  | .existsSet X φ => .forallSet X φ.dual
  | .forallTrace π X φ => .existsTrace π X φ.dual
  | .existsTrace π X φ => .forallTrace π X φ.dual
  | .qf ψ => .qf (.neg ψ)

/-- Exact semantic duality: `ρ, Δ ⊨_T φ̂ ↔ ¬ (ρ, Δ ⊨_T φ)` (Observation `proofs:hatvarphi`). -/
theorem satisfies_dual_iff (T : Set Trace) (ρ : ℕ → Trace) (Δ : ℕ → Set Trace) (φ : Formula) :
    satisfies T ρ Δ φ.dual ↔ ¬ satisfies T ρ Δ φ := by
  induction φ generalizing ρ Δ with
  | forallSet X φ ih => simp [dual, satisfies, ih]
  | existsSet X φ ih => simp [dual, satisfies, ih]
  | forallTrace π X φ ih => simp [dual, satisfies, ih]
  | existsTrace π X φ ih => simp [dual, satisfies, ih]
  | qf ψ => simp [dual, satisfies]

theorem soQuantifiers_dual (φ : Formula) :
    φ.dual.soQuantifiers = φ.soQuantifiers.map (!·) := by
  induction φ with
  | forallSet _ φ ih => simp [dual, soQuantifiers, ih]
  | existsSet _ φ ih => simp [dual, soQuantifiers, ih]
  | forallTrace _ _ φ ih => simp [dual, soQuantifiers, ih]
  | existsTrace _ _ φ ih => simp [dual, soQuantifiers, ih]
  | qf _ => rfl

theorem countAlternations_map_not (l : List Bool) :
    countAlternations (l.map (!·)) = countAlternations l := by
  induction l with
  | nil => rfl
  | cons b₁ rest ih =>
    cases rest with
    | nil => rfl
    | cons b₂ bs =>
      have hne : ((!b₁) ≠ (!b₂)) ↔ (b₁ ≠ b₂) := by cases b₁ <;> cases b₂ <;> decide
      simp only [List.map_cons, countAlternations, hne]
      rw [← List.map_cons, ih]

/-- Duality preserves the number of second-order quantifier alternations
(Observation `proofs:hatvarphi`). -/
theorem soAlternations_dual (φ : Formula) : φ.dual.soAlternations = φ.soAlternations := by
  rw [soAlternations, soAlternations, soQuantifiers_dual, countAlternations_map_not]

/-- Duality flips the outermost second-order quantifier (Observation `proofs:hatvarphi`). -/
theorem outermostSO_dual (φ : Formula) : φ.dual.outermostSO = φ.outermostSO.map (!·) := by
  rw [outermostSO, outermostSO, soQuantifiers_dual, List.head?_map]

/-- Duality maps `Σ_k`-Hyper²LTL bijectively onto `Π_k`-Hyper²LTL. -/
theorem isSigmaK_dual_iff (k : ℕ) (φ : Formula) : IsSigmaK k φ.dual ↔ IsPiK k φ := by
  simp only [IsSigmaK, IsPiK, outermostSO_dual, soAlternations_dual]
  cases h : φ.outermostSO with
  | none => simp
  | some b => cases b <;> simp

/-- Duality maps `Π_k`-Hyper²LTL bijectively onto `Σ_k`-Hyper²LTL. -/
theorem isPiK_dual_iff (k : ℕ) (φ : Formula) : IsPiK k φ.dual ↔ IsSigmaK k φ := by
  simp only [IsSigmaK, IsPiK, outermostSO_dual, soAlternations_dual]
  cases h : φ.outermostSO with
  | none => simp
  | some b => cases b <;> simp

theorem freeTraceVars_dual (φ : Formula) : φ.dual.freeTraceVars = φ.freeTraceVars := by
  induction φ with
  | forallSet _ φ ih => exact ih
  | existsSet _ φ ih => exact ih
  | forallTrace _ _ φ ih => simp [dual, freeTraceVars, ih]
  | existsTrace _ _ φ ih => simp [dual, freeTraceVars, ih]
  | qf _ => rfl

theorem freeSetVars_dual (φ : Formula) : φ.dual.freeSetVars = φ.freeSetVars := by
  induction φ with
  | forallSet _ φ ih => simp [dual, freeSetVars, ih]
  | existsSet _ φ ih => simp [dual, freeSetVars, ih]
  | forallTrace _ _ φ ih => simp [dual, freeSetVars, ih]
  | existsTrace _ _ φ ih => simp [dual, freeSetVars, ih]
  | qf _ => rfl

theorem closed_dual_iff (φ : Formula) : φ.dual.Closed ↔ φ.Closed := by
  simp [Closed, freeTraceVars_dual, freeSetVars_dual]

/-- `soQuantifiers` on `forallSet`. -/
theorem soQuantifiers_forallSet (X : ℕ) (φ : Formula) :
    (forallSet X φ).soQuantifiers = false :: φ.soQuantifiers := rfl
/-- `soQuantifiers` on `existsSet`. -/
theorem soQuantifiers_existsSet (X : ℕ) (φ : Formula) :
    (existsSet X φ).soQuantifiers = true :: φ.soQuantifiers := rfl
/-- `soQuantifiers` on `forallTrace`. -/
theorem soQuantifiers_forallTrace (π X : ℕ) (φ : Formula) :
    (forallTrace π X φ).soQuantifiers = φ.soQuantifiers := rfl
/-- `soQuantifiers` on `existsTrace`. -/
theorem soQuantifiers_existsTrace (π X : ℕ) (φ : Formula) :
    (existsTrace π X φ).soQuantifiers = φ.soQuantifiers := rfl
/-- `soQuantifiers` on `qf`. -/
theorem soQuantifiers_qf (ψ : QFFormula) : (qf ψ).soQuantifiers = [] := rfl
/-- `countAlternations` on `[]`. -/
theorem countAlternations_nil : countAlternations [] = 0 := rfl
/-- `countAlternations` on a singleton list. -/
theorem countAlternations_singleton (b : Bool) : countAlternations [b] = 0 := rfl
/-- `countAlternations` on a two-or-more-element list. -/
theorem countAlternations_cons_cons (b₁ b₂ : Bool) (bs : List Bool) :
    countAlternations (b₁ :: b₂ :: bs) =
      (if b₁ ≠ b₂ then 1 else 0) + countAlternations (b₂ :: bs) := rfl
/-- Characterization of `soAlternations`. -/
theorem soAlternations_eq (φ : Formula) :
    φ.soAlternations = countAlternations φ.soQuantifiers := rfl
/-- Characterization of `outermostSO`. -/
theorem outermostSO_eq (φ : Formula) : φ.outermostSO = φ.soQuantifiers.head? := rfl
/-- `dual` on `forallSet`. -/
theorem dual_forallSet (X : ℕ) (φ : Formula) : (forallSet X φ).dual = existsSet X φ.dual := rfl
/-- `dual` on `existsSet`. -/
theorem dual_existsSet (X : ℕ) (φ : Formula) : (existsSet X φ).dual = forallSet X φ.dual := rfl
/-- `dual` on `forallTrace`. -/
theorem dual_forallTrace (π X : ℕ) (φ : Formula) :
    (forallTrace π X φ).dual = existsTrace π X φ.dual := rfl
/-- `dual` on `existsTrace`. -/
theorem dual_existsTrace (π X : ℕ) (φ : Formula) :
    (existsTrace π X φ).dual = forallTrace π X φ.dual := rfl
/-- `dual` on `qf`. -/
theorem dual_qf (ψ : QFFormula) : (qf ψ).dual = qf (.neg ψ) := rfl

end Formula

/-! ### Fixpoint Hyper²LTL_fp Syntax, Semantics, and Uniqueness of Least Fixpoint -/

/-- A single fixpoint clause `∀ π₁ ∈ X₁. ... ∀ π_n ∈ X_n. ψ_step → π_M ▷ X` inside `φ_fp`
(Section 2). -/
@[ext]
structure FixpointRule where
  /-- List of trace quantifiers `(π_j, X_j)` for `j = 1, ..., n`. -/
  binders : List (ℕ × ℕ)
  /-- Quantifier-free premise `ψ_step`. -/
  step : QFFormula
  /-- Index `0 ≤ targetIdx < binders.length` selecting the trace `π_M` added to `X`. -/
  targetIdx : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Update a trace assignment `ρ` sequentially with a list of `(π_j, X_j)` binders and
corresponding traces `ts`. -/
@[expose]
def assignBinders (ρ : ℕ → Trace) :
    (binders : List (ℕ × ℕ)) → (Fin binders.length → Trace) → (ℕ → Trace)
  | [], _ => ρ
  | (π, _) :: rest, ts =>
      assignBinders (Function.update ρ π (ts 0)) rest (fun i ↦ ts i.succ)

theorem assignBinders_nil (ρ : ℕ → Trace) (ts : Fin 0 → Trace) :
    assignBinders ρ [] ts = ρ := rfl

theorem assignBinders_cons (ρ : ℕ → Trace) (π X : ℕ) (bs : List (ℕ × ℕ))
    (ts : Fin (bs.length + 1) → Trace) :
    assignBinders ρ ((π, X) :: bs) ts =
      assignBinders (Function.update ρ π (ts 0)) bs (fun i ↦ ts i.succ) := rfl

namespace FixpointRule

/-- Semantics of a single fixpoint clause `r` with respect to candidate set `A` for `X`. -/
@[expose]
def Holds (ρ : ℕ → Trace) (Δ : ℕ → Set Trace) (X : ℕ) (A : Set Trace)
    (r : FixpointRule) : Prop :=
  ∀ (ts : Fin r.binders.length → Trace),
    (∀ i, ts i ∈ Function.update Δ X A (r.binders[i].2)) →
    QFFormula.satisfies (assignBinders ρ r.binders ts) r.step →
    ∀ (hM : r.targetIdx < r.binders.length), ts ⟨r.targetIdx, hM⟩ ∈ A

/-- One Kleene iteration step of a fixpoint rule `r` on current set `A`. -/
@[expose]
def stepSet (ρ : ℕ → Trace) (Δ : ℕ → Set Trace) (X : ℕ) (A : Set Trace)
    (r : FixpointRule) : Set Trace :=
  { t | ∃ (hM : r.targetIdx < r.binders.length) (ts : Fin r.binders.length → Trace),
      (∀ i, ts i ∈ Function.update Δ X A (r.binders[i].2)) ∧
      QFFormula.satisfies (assignBinders ρ r.binders ts) r.step ∧
      ts ⟨r.targetIdx, hM⟩ = t }

theorem holds_iff_stepSet_subset (ρ : ℕ → Trace) (Δ : ℕ → Set Trace) (X : ℕ) (A : Set Trace)
    (r : FixpointRule) :
    r.Holds ρ Δ X A ↔ r.stepSet ρ Δ X A ⊆ A := by
  constructor
  · rintro h t ⟨hM, ts, hts, hsat, rfl⟩
    exact h ts hts hsat hM
  · intro h ts hts hsat hM
    exact h ⟨hM, ts, hts, hsat, rfl⟩

theorem stepSet_mono {ρ : ℕ → Trace} {Δ : ℕ → Set Trace} {X : ℕ} {A B : Set Trace}
    (hAB : A ⊆ B) (r : FixpointRule) :
    r.stepSet ρ Δ X A ⊆ r.stepSet ρ Δ X B := by
  rintro t ⟨hM, ts, hts, hsat, rfl⟩
  refine ⟨hM, ts, fun i ↦ ?_, hsat, rfl⟩
  have hi := hts i
  by_cases hX : r.binders[i].2 = X
  · rw [hX, Function.update_self] at hi ⊢
    exact hAB hi
  · rw [Function.update_of_ne hX] at hi ⊢
    exact hi

/-- A fixpoint rule is well-formed with respect to currently bound trace/set variables and
target set variable `X`. -/
@[expose]
def WellFormed (boundTraces boundSets : List ℕ) (X : ℕ) (r : FixpointRule) : Prop :=
  r.targetIdx < r.binders.length ∧
  (∀ b ∈ r.binders, b.2 = X ∨ b.2 ∈ boundSets) ∧
  (∀ π ∈ r.step.freeTraceVars, π ∈ boundTraces ∨ π ∈ r.binders.map Prod.fst)

/-- Characterization of `FixpointRule.Holds`. -/
theorem holds_iff (ρ : ℕ → Trace) (Δ : ℕ → Set Trace) (X : ℕ) (A : Set Trace) (r : FixpointRule) :
    r.Holds ρ Δ X A ↔
      ∀ (ts : Fin r.binders.length → Trace),
        (∀ i : Fin r.binders.length, ts i ∈ Function.update Δ X A r.binders[i].2) →
        QFFormula.satisfies (assignBinders ρ r.binders ts) r.step →
        ∀ (hM : r.targetIdx < r.binders.length), ts ⟨r.targetIdx, hM⟩ ∈ A := Iff.rfl

/-- Membership characterization of `FixpointRule.stepSet`. -/
theorem mem_stepSet_iff (ρ : ℕ → Trace) (Δ : ℕ → Set Trace) (X : ℕ) (A : Set Trace)
    (r : FixpointRule) (t : Trace) :
    t ∈ r.stepSet ρ Δ X A ↔
      ∃ (hM : r.targetIdx < r.binders.length) (ts : Fin r.binders.length → Trace),
        (∀ i : Fin r.binders.length, ts i ∈ Function.update Δ X A r.binders[i].2) ∧
        QFFormula.satisfies (assignBinders ρ r.binders ts) r.step ∧
        ts ⟨r.targetIdx, hM⟩ = t := Iff.rfl

/-- Characterization of `FixpointRule.WellFormed`. -/
theorem wellFormed_iff (boundTraces boundSets : List ℕ) (X : ℕ) (r : FixpointRule) :
    r.WellFormed boundTraces boundSets X ↔
      r.targetIdx < r.binders.length ∧
      (∀ b ∈ r.binders, b.2 = X ∨ b.2 ∈ boundSets) ∧
      (∀ π ∈ r.step.freeTraceVars, π ∈ boundTraces ∨ π ∈ r.binders.map Prod.fst) := Iff.rfl

end FixpointRule

/-- Satisfaction of a conjunction `φ_fp` of fixpoint rules. -/
@[expose]
def rulesHold (ρ : ℕ → Trace) (Δ : ℕ → Set Trace) (X : ℕ) (A : Set Trace)
    (rules : List FixpointRule) : Prop :=
  ∀ r ∈ rules, r.Holds ρ Δ X A

/-- Characterization of `rulesHold`. -/
theorem rulesHold_iff (ρ : ℕ → Trace) (Δ : ℕ → Set Trace) (X : ℕ) (A : Set Trace)
    (rules : List FixpointRule) :
    rulesHold ρ Δ X A rules ↔ ∀ r ∈ rules, r.Holds ρ Δ X A := Iff.rfl

/-- One Kleene iteration step for a list of fixpoint rules: adds all newly triggered traces
to `A`. -/
@[expose]
def fixpointStep (ρ : ℕ → Trace) (Δ : ℕ → Set Trace) (X : ℕ) (rules : List FixpointRule)
    (A : Set Trace) : Set Trace :=
  A ∪ ⋃ r ∈ rules, r.stepSet ρ Δ X A

/-- Characterization of `fixpointStep`. -/
theorem fixpointStep_eq (ρ : ℕ → Trace) (Δ : ℕ → Set Trace) (X : ℕ) (rules : List FixpointRule)
    (A : Set Trace) :
    fixpointStep ρ Δ X rules A = A ∪ ⋃ r ∈ rules, r.stepSet ρ Δ X A := rfl

theorem rulesHold_iff_fixpointStep_eq (ρ : ℕ → Trace) (Δ : ℕ → Set Trace) (X : ℕ)
    (rules : List FixpointRule) (A : Set Trace) :
    rulesHold ρ Δ X A rules ↔ fixpointStep ρ Δ X rules A = A := by
  constructor
  · intro h
    apply Set.Subset.antisymm
    · refine Set.union_subset Set.Subset.rfl ?_
      refine Set.iUnion₂_subset fun r hr ↦ ?_
      exact (FixpointRule.holds_iff_stepSet_subset ρ Δ X A r).mp (h r hr)
    · exact Set.subset_union_left
  · intro h r hr
    rw [FixpointRule.holds_iff_stepSet_subset]
    intro t ht
    have : t ∈ fixpointStep ρ Δ X rules A :=
      Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨r, hr, ht⟩)
    rwa [h] at this

theorem fixpointStep_mono (ρ : ℕ → Trace) (Δ : ℕ → Set Trace) (X : ℕ)
    (rules : List FixpointRule) :
    Monotone (fixpointStep ρ Δ X rules) := by
  intro A B hAB
  refine Set.union_subset_union hAB ?_
  exact Set.iUnion₂_mono fun r _ ↦ FixpointRule.stepSet_mono hAB r

theorem fixpointStep_subset_T {T : Set Trace} {ρ : ℕ → Trace} {Δ : ℕ → Set Trace} {X : ℕ}
    {rules : List FixpointRule} (hΔ : ∀ Y, Δ Y ⊆ T) {A : Set Trace} (hA : A ⊆ T) :
    fixpointStep ρ Δ X rules A ⊆ T := by
  refine Set.union_subset hA (Set.iUnion₂_subset fun r _ t ht ↦ ?_)
  rcases ht with ⟨hM, ts, hts, _, rfl⟩
  let idx : Fin r.binders.length := ⟨r.targetIdx, hM⟩
  have hmem := hts idx
  by_cases hX : r.binders[idx].2 = X
  · rw [hX, Function.update_self] at hmem
    exact hA hmem
  · rw [Function.update_of_ne hX] at hmem
    exact hΔ _ hmem

/-- The set `sol(ρ, Δ, (X, ∨, φ_fp))` of inclusion-minimal subsets `A ⊆ T` satisfying `φ_fp`
(Section 2). -/
@[expose]
def fixpointSol (T : Set Trace) (ρ : ℕ → Trace) (Δ : ℕ → Set Trace) (X : ℕ)
    (rules : List FixpointRule) : Set (Set Trace) :=
  { A | A ⊆ T ∧ rulesHold ρ Δ X A rules ∧ ∀ A', A' ⊂ A → ¬ rulesHold ρ Δ X A' rules }

/-- The canonical least fixpoint `⋂ { A ⊆ T | rulesHold ρ Δ X A rules }`. -/
@[expose]
def fixpointLfp (T : Set Trace) (ρ : ℕ → Trace) (Δ : ℕ → Set Trace) (X : ℕ)
    (rules : List FixpointRule) : Set Trace :=
  ⋂₀ { A | A ⊆ T ∧ rulesHold ρ Δ X A rules }

theorem fixpointLfp_subset (T : Set Trace) (ρ : ℕ → Trace) (Δ : ℕ → Set Trace) (X : ℕ)
    (rules : List FixpointRule) (hΔ : ∀ Y, Δ Y ⊆ T) :
    fixpointLfp T ρ Δ X rules ⊆ T := by
  have hT : T ∈ { A | A ⊆ T ∧ rulesHold ρ Δ X A rules } := by
    refine ⟨Set.Subset.rfl, fun r _ ts hts _ hM ↦ ?_⟩
    let idx : Fin r.binders.length := ⟨r.targetIdx, hM⟩
    have hmem := hts idx
    by_cases hX : r.binders[idx].2 = X
    · rw [hX, Function.update_self] at hmem
      exact hmem
    · rw [Function.update_of_ne hX] at hmem
      exact hΔ _ hmem
  exact Set.sInter_subset_of_mem hT

theorem rulesHold_fixpointLfp (T : Set Trace) (ρ : ℕ → Trace) (Δ : ℕ → Set Trace) (X : ℕ)
    (rules : List FixpointRule) :
    rulesHold ρ Δ X (fixpointLfp T ρ Δ X rules) rules := by
  intro r hr ts hts hsat hM
  refine Set.mem_sInter.mpr fun A hA ↦ ?_
  refine hA.2 r hr ts (fun i ↦ ?_) hsat hM
  have hi := hts i
  by_cases hX : r.binders[i].2 = X
  · rw [hX, Function.update_self] at hi ⊢
    exact Set.mem_sInter.mp hi A hA
  · rw [Function.update_of_ne hX] at hi ⊢
    exact hi

/-- **Uniqueness of the least fixpoint (Section 2)**: whenever `Δ` assigns subsets of `T`,
`sol(ρ, Δ, (X, ∨, φ_fp))` is the singleton `{ fixpointLfp T ρ Δ X rules }`. -/
theorem fixpointSol_eq_singleton {T : Set Trace} {ρ : ℕ → Trace} {Δ : ℕ → Set Trace}
    (hΔ : ∀ Y, Δ Y ⊆ T) (X : ℕ) (rules : List FixpointRule) :
    fixpointSol T ρ Δ X rules = {fixpointLfp T ρ Δ X rules} := by
  ext A
  simp only [fixpointSol, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hAT, hA, hmin⟩
    have hle : fixpointLfp T ρ Δ X rules ⊆ A := Set.sInter_subset_of_mem ⟨hAT, hA⟩
    by_contra hne
    have hss : fixpointLfp T ρ Δ X rules ⊂ A := ssubset_iff_subset_ne.mpr ⟨hle, hne ∘ Eq.symm⟩
    exact hmin _ hss (rulesHold_fixpointLfp T ρ Δ X rules)
  · rintro rfl
    refine ⟨fixpointLfp_subset T ρ Δ X rules hΔ, rulesHold_fixpointLfp T ρ Δ X rules, ?_⟩
    intro A' hss hA'
    have hle : fixpointLfp T ρ Δ X rules ⊆ A' :=
      Set.sInter_subset_of_mem ⟨hss.1.trans (fixpointLfp_subset T ρ Δ X rules hΔ), hA'⟩
    exact hss.2 hle

/-- Finite Kleene convergence: when `T` is finite of cardinality `n`, iterating `fixpointStep`
`n` times from `∅` yields the unique least fixpoint `fixpointLfp T ρ Δ X rules`. -/
theorem fixpointIter_eq_lfp {T : Set Trace} (hT : T.Finite) {ρ : ℕ → Trace} {Δ : ℕ → Set Trace}
    (hΔ : ∀ Y, Δ Y ⊆ T) (X : ℕ) (rules : List FixpointRule) :
    (fixpointStep ρ Δ X rules)^[T.ncard] ∅ = fixpointLfp T ρ Δ X rules := by
  let F := fixpointStep ρ Δ X rules
  have hmono : Monotone F := fixpointStep_mono ρ Δ X rules
  have hle_lfp : ∀ m, F^[m] ∅ ⊆ fixpointLfp T ρ Δ X rules := by
    intro m
    induction m with
    | zero => exact Set.empty_subset _
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hfix : F (fixpointLfp T ρ Δ X rules) = fixpointLfp T ρ Δ X rules :=
        (rulesHold_iff_fixpointStep_eq ρ Δ X rules _).mp (rulesHold_fixpointLfp T ρ Δ X rules)
      rw [← hfix]
      exact hmono ih
  have hinc : ∀ m, F^[m] ∅ ⊆ F^[m + 1] ∅ := by
    intro m
    induction m with
    | zero => exact Set.empty_subset _
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hmono ih
  have hsubT : ∀ m, F^[m] ∅ ⊆ T :=
    fun m ↦ (hle_lfp m).trans (fixpointLfp_subset T ρ Δ X rules hΔ)
  have hfixed : F (F^[T.ncard] ∅) = F^[T.ncard] ∅ := by
    by_contra hne
    have hstrict : ∀ m ≤ T.ncard, F^[m] ∅ ⊂ F^[m + 1] ∅ := by
      intro m hm
      refine ssubset_iff_subset_ne.mpr ⟨hinc m, fun heq ↦ hne ?_⟩
      have hstep_eq : F (F^[m] ∅) = F^[m] ∅ := by
        rw [← Function.iterate_succ_apply' F m ∅]
        exact heq.symm
      have hconst : ∀ k, F^[m + k] ∅ = F^[m] ∅ := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [← Nat.add_assoc, Function.iterate_succ_apply' F (m + k) ∅, ihk]
          exact hstep_eq
      have h1 : F^[T.ncard] ∅ = F^[m] ∅ := by
        have := hconst (T.ncard - m)
        rwa [Nat.add_sub_cancel' hm] at this
      rw [h1]
      exact hstep_eq
    have hcard : ∀ m ≤ T.ncard + 1, m ≤ (F^[m] ∅).ncard := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hlt : (F^[m] ∅).ncard < (F^[m + 1] ∅).ncard :=
          Set.ncard_lt_ncard (hstrict m (by omega)) (hT.subset (hsubT (m + 1)))
        have := ih (by omega)
        omega
    have hbig := hcard (T.ncard + 1) le_rfl
    have hleT := Set.ncard_le_ncard (hsubT (T.ncard + 1)) hT
    omega
  apply Set.Subset.antisymm (hle_lfp T.ncard)
  exact Set.sInter_subset_of_mem
    ⟨hsubT T.ncard, (rulesHold_iff_fixpointStep_eq ρ Δ X rules _).mpr hfixed⟩

/-- Fixpoint Hyper²LTL_fp formulas (Section 2). -/
inductive FpFormula where
  /-- Least-fixpoint second-order quantifier `(X, ∨, φ_fp). φ`. -/
  | fixpoint (setVar : ℕ) (rules : List FixpointRule) (body : FpFormula)
  /-- Universal first-order trace quantification `∀ π ∈ X. φ`. -/
  | forallTrace (traceVar : ℕ) (setVar : ℕ) (body : FpFormula)
  /-- Existential first-order trace quantification `∃ π ∈ X. φ`. -/
  | existsTrace (traceVar : ℕ) (setVar : ℕ) (body : FpFormula)
  /-- Quantifier-free matrix `ψ`. -/
  | qf (ψ : QFFormula)
  deriving DecidableEq, Repr, Inhabited

namespace FpFormula

/-- Satisfaction relation `ρ, Δ ⊨_T φ` for Fixpoint Hyper²LTL_fp (Section 2). -/
@[expose]
def satisfies (T : Set Trace) (ρ : ℕ → Trace) (Δ : ℕ → Set Trace) : FpFormula → Prop
  | .fixpoint X rules φ =>
      ∃ A ∈ fixpointSol T ρ Δ X rules, satisfies T ρ (Function.update Δ X A) φ
  | .forallTrace π X φ => ∀ t ∈ Δ X, satisfies T (Function.update ρ π t) Δ φ
  | .existsTrace π X φ => ∃ t ∈ Δ X, satisfies T (Function.update ρ π t) Δ φ
  | .qf ψ => QFFormula.satisfies ρ ψ

/-- Under any trace-set assignment `Δ` mapping into subsets of `T`, fixpoint satisfaction
reduces to evaluating the body at the unique least fixpoint `fixpointLfp`. -/
theorem satisfies_fixpoint_iff {T : Set Trace} {ρ : ℕ → Trace} {Δ : ℕ → Set Trace}
    (hΔ : ∀ Y, Δ Y ⊆ T) (X : ℕ) (rules : List FixpointRule) (φ : FpFormula) :
    satisfies T ρ Δ (.fixpoint X rules φ) ↔
      satisfies T ρ (Function.update Δ X (fixpointLfp T ρ Δ X rules)) φ := by
  simp [satisfies, fixpointSol_eq_singleton hΔ]

/-- Well-formedness / closedness check parameterized by bound trace and set variable lists. -/
@[expose]
def WellFormedIn (boundTraces boundSets : List ℕ) : FpFormula → Prop
  | .fixpoint X rules φ =>
      (∀ r ∈ rules, r.WellFormed boundTraces boundSets X) ∧
      φ.WellFormedIn boundTraces (X :: boundSets)
  | .forallTrace π X φ => X ∈ boundSets ∧ φ.WellFormedIn (π :: boundTraces) boundSets
  | .existsTrace π X φ => X ∈ boundSets ∧ φ.WellFormedIn (π :: boundTraces) boundSets
  | .qf ψ => ∀ π ∈ ψ.freeTraceVars, π ∈ boundTraces

/-- A Fixpoint Hyper²LTL_fp formula is closed if all trace variables are bound, all set variables
(other than `𝔊 = 0`) are previously bound, and all fixpoint rules are well-formed. -/
@[expose]
def Closed (φ : FpFormula) : Prop :=
  φ.WellFormedIn [] [globalSetVar]

/-- Model satisfaction `K ⊨ φ` for Fixpoint Hyper²LTL_fp. -/
@[expose]
def models (K : KripkeStructure) (φ : FpFormula) : Prop :=
  satisfies K.traces Formula.emptyTraceEnv (Formula.initSetEnv K.traces) φ

/-- Satisfaction equation for `fixpoint`. -/
theorem satisfies_fixpoint (T : Set Trace) (ρ : ℕ → Trace) (Δ : ℕ → Set Trace)
    (X : ℕ) (rules : List FixpointRule) (φ : FpFormula) :
    satisfies T ρ Δ (.fixpoint X rules φ) ↔
      ∃ A ∈ fixpointSol T ρ Δ X rules, satisfies T ρ (Function.update Δ X A) φ := Iff.rfl
/-- Satisfaction equation for `forallTrace`. -/
theorem satisfies_forallTrace (T : Set Trace) (ρ : ℕ → Trace) (Δ : ℕ → Set Trace)
    (π X : ℕ) (φ : FpFormula) :
    satisfies T ρ Δ (.forallTrace π X φ) ↔
      ∀ t ∈ Δ X, satisfies T (Function.update ρ π t) Δ φ := Iff.rfl
/-- Satisfaction equation for `existsTrace`. -/
theorem satisfies_existsTrace (T : Set Trace) (ρ : ℕ → Trace) (Δ : ℕ → Set Trace)
    (π X : ℕ) (φ : FpFormula) :
    satisfies T ρ Δ (.existsTrace π X φ) ↔
      ∃ t ∈ Δ X, satisfies T (Function.update ρ π t) Δ φ := Iff.rfl
/-- Satisfaction equation for `qf`. -/
theorem satisfies_qf (T : Set Trace) (ρ : ℕ → Trace) (Δ : ℕ → Set Trace) (ψ : QFFormula) :
    satisfies T ρ Δ (.qf ψ) ↔ QFFormula.satisfies ρ ψ := Iff.rfl
/-- `WellFormedIn` on `fixpoint`. -/
theorem wellFormedIn_fixpoint (bt bs : List ℕ) (X : ℕ) (rules : List FixpointRule) (φ : FpFormula) :
    (fixpoint X rules φ).WellFormedIn bt bs ↔
      (∀ r ∈ rules, r.WellFormed bt bs X) ∧ φ.WellFormedIn bt (X :: bs) := Iff.rfl
/-- `WellFormedIn` on `forallTrace`. -/
theorem wellFormedIn_forallTrace (bt bs : List ℕ) (π X : ℕ) (φ : FpFormula) :
    (forallTrace π X φ).WellFormedIn bt bs ↔ X ∈ bs ∧ φ.WellFormedIn (π :: bt) bs := Iff.rfl
/-- `WellFormedIn` on `existsTrace`. -/
theorem wellFormedIn_existsTrace (bt bs : List ℕ) (π X : ℕ) (φ : FpFormula) :
    (existsTrace π X φ).WellFormedIn bt bs ↔ X ∈ bs ∧ φ.WellFormedIn (π :: bt) bs := Iff.rfl
/-- `WellFormedIn` on `qf`. -/
theorem wellFormedIn_qf (bt bs : List ℕ) (ψ : QFFormula) :
    (qf ψ).WellFormedIn bt bs ↔ ∀ π ∈ ψ.freeTraceVars, π ∈ bt := Iff.rfl
/-- Characterization of `FpFormula.Closed`. -/
theorem closed_iff (φ : FpFormula) : φ.Closed ↔ φ.WellFormedIn [] [globalSetVar] := Iff.rfl
/-- Characterization of `FpFormula.models`. -/
theorem models_iff (K : KripkeStructure) (φ : FpFormula) :
    φ.models K ↔ satisfies K.traces Formula.emptyTraceEnv (Formula.initSetEnv K.traces) φ := Iff.rfl

/-- Embed a quantifier-free or first-order HyperLTL formula (with no second-order quantifiers)
into `FpFormula`. -/
@[expose]
def ofHyperLTL : Formula → Option FpFormula
  | .forallSet _ _ => none
  | .existsSet _ _ => none
  | .forallTrace π X φ => (ofHyperLTL φ).map (.forallTrace π X)
  | .existsTrace π X φ => (ofHyperLTL φ).map (.existsTrace π X)
  | .qf ψ => some (.qf ψ)

/-- Embed any `FpFormula` without fixpoint quantifiers into `Formula`. -/
@[expose]
def toFormula? : FpFormula → Option Formula
  | .fixpoint _ _ _ => none
  | .forallTrace π X φ => (toFormula? φ).map (.forallTrace π X)
  | .existsTrace π X φ => (toFormula? φ).map (.existsTrace π X)
  | .qf ψ => some (.qf ψ)

theorem satisfies_ofHyperLTL {T : Set Trace} {ρ : ℕ → Trace} {Δ : ℕ → Set Trace}
    {φ : Formula} {φ' : FpFormula} (h : ofHyperLTL φ = some φ') :
    FpFormula.satisfies T ρ Δ φ' ↔ Formula.satisfies T ρ Δ φ := by
  induction φ generalizing ρ Δ φ' with
  | forallSet _ _ => simp [ofHyperLTL] at h
  | existsSet _ _ => simp [ofHyperLTL] at h
  | forallTrace π X φ ih =>
    simp only [ofHyperLTL, Option.map_eq_some_iff] at h
    rcases h with ⟨ψ', hψ', rfl⟩
    exact forall₂_congr fun t _ ↦ ih hψ'
  | existsTrace π X φ ih =>
    simp only [ofHyperLTL, Option.map_eq_some_iff] at h
    rcases h with ⟨ψ', hψ', rfl⟩
    exact exists_congr fun t ↦ and_congr_right fun _ ↦ ih hψ'
  | qf ψ =>
    simp only [ofHyperLTL, Option.some.injEq] at h
    subst h
    rfl

end FpFormula

/-! ### Model Checking Decision Problems (Section 2, Problem Statement) -/

/-- `MC[Fixpoint, Tree]` for a fixed Fixpoint Hyper²LTL_fp formula `φ` (data complexity). -/
@[expose]
def MCFixpointTree (φ : FpFormula) : Set KripkeStructure :=
  { K | K.IsTreeShaped ∧ φ.models K }

/-- `MC[Fixpoint, Acyclic]` for a fixed Fixpoint Hyper²LTL_fp formula `φ` (data complexity). -/
@[expose]
def MCFixpointAcyclic (φ : FpFormula) : Set KripkeStructure :=
  { K | K.IsAcyclic ∧ φ.models K }

/-- `MC[Hyper²LTL, Tree]` for a fixed Hyper²LTL formula `φ` (data complexity). -/
@[expose]
def MCHyper2Tree (φ : Formula) : Set KripkeStructure :=
  { K | K.IsTreeShaped ∧ φ.models K }

/-- `MC[Hyper²LTL, Acyclic]` for a fixed Hyper²LTL formula `φ` (data complexity). -/
@[expose]
def MCHyper2Acyclic (φ : Formula) : Set KripkeStructure :=
  { K | K.IsAcyclic ∧ φ.models K }

/-- `MC[Fixpoint, Tree]` in the combined input `(K, φ)` (Section 7). -/
@[expose]
def MCFixpointTreeCombined : Set (KripkeStructure × FpFormula) :=
  { p | p.1.IsTreeShaped ∧ p.2.Closed ∧ p.2.models p.1 }

/-- `MC[Hyper²LTL, Tree]` in the combined input `(K, φ)` (Section 7). -/
@[expose]
def MCHyper2TreeCombined : Set (KripkeStructure × Formula) :=
  { p | p.1.IsTreeShaped ∧ p.2.Closed ∧ p.2.models p.1 }

/-- Membership characterization of `MCFixpointTree`. -/
theorem mem_mcFixpointTree_iff (φ : FpFormula) (K : KripkeStructure) :
    K ∈ MCFixpointTree φ ↔ K.IsTreeShaped ∧ φ.models K := Iff.rfl
/-- Membership characterization of `MCFixpointAcyclic`. -/
theorem mem_mcFixpointAcyclic_iff (φ : FpFormula) (K : KripkeStructure) :
    K ∈ MCFixpointAcyclic φ ↔ K.IsAcyclic ∧ φ.models K := Iff.rfl
/-- Membership characterization of `MCHyper2Tree`. -/
theorem mem_mcHyper2Tree_iff (φ : Formula) (K : KripkeStructure) :
    K ∈ MCHyper2Tree φ ↔ K.IsTreeShaped ∧ φ.models K := Iff.rfl
/-- Membership characterization of `MCHyper2Acyclic`. -/
theorem mem_mcHyper2Acyclic_iff (φ : Formula) (K : KripkeStructure) :
    K ∈ MCHyper2Acyclic φ ↔ K.IsAcyclic ∧ φ.models K := Iff.rfl
/-- Membership characterization of `MCFixpointTreeCombined`. -/
theorem mem_mcFixpointTreeCombined_iff (p : KripkeStructure × FpFormula) :
    p ∈ MCFixpointTreeCombined ↔ p.1.IsTreeShaped ∧ p.2.Closed ∧ p.2.models p.1 := Iff.rfl
/-- Membership characterization of `MCHyper2TreeCombined`. -/
theorem mem_mcHyper2TreeCombined_iff (p : KripkeStructure × Formula) :
    p ∈ MCHyper2TreeCombined ↔ p.1.IsTreeShaped ∧ p.2.Closed ∧ p.2.models p.1 := Iff.rfl

/-! ### Binary Encodings for Complexity Theory -/

/-- Canonical binary encoding of `KripkeStructure` as `(init, (edges, labels))`. -/
@[expose]
def encKripke : KripkeStructure ↪ List Bool :=
  ⟨fun K ↦ encPair encNat
      (encPair (encList (encPair encNat encNat)) (encList (encList encNat)))
      (K.init, (K.edges, K.labels)), by
    intro K₁ K₂ h
    have h' := (encPair encNat
      (encPair (encList (encPair encNat encNat)) (encList (encList encNat)))).injective h
    rcases K₁ with ⟨i₁, e₁, l₁⟩
    rcases K₂ with ⟨i₂, e₂, l₂⟩
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl, rfl⟩
    rfl⟩

/-- Evaluation of `encKripke`. -/
theorem encKripke_apply (K : KripkeStructure) :
    encKripke K = encPair encNat
      (encPair (encList (encPair encNat encNat)) (encList (encList encNat)))
      (K.init, (K.edges, K.labels)) := rfl

/-- Canonical binary encoding of a finite stuttering trace `FinTrace`. -/
@[expose]
def encFinTrace : FinTrace ↪ List Bool :=
  encList (encList encNat)

/-- Evaluation of `encFinTrace`. -/
theorem encFinTrace_apply (w : FinTrace) : encFinTrace w = encList (encList encNat) w := rfl

/-- Prefix-order token serialization of a quantifier-free formula `QFFormula`. -/
@[expose]
def QFFormula.tokens : QFFormula → List (ℕ × ℕ × ℕ)
  | .atom a π => [(0, a, π)]
  | .neg ψ => (1, 0, 0) :: ψ.tokens
  | .or ψ₁ ψ₂ => (2, 0, 0) :: ψ₁.tokens ++ ψ₂.tokens
  | .untilOp ψ₁ ψ₂ => (3, 0, 0) :: ψ₁.tokens ++ ψ₂.tokens
  | .next ψ => (4, 0, 0) :: ψ.tokens

/-- Tokens of `atom`. -/
theorem QFFormula.tokens_atom (a π : ℕ) : (QFFormula.atom a π).tokens = [(0, a, π)] := rfl
/-- Tokens of `neg`. -/
theorem QFFormula.tokens_neg (ψ : QFFormula) : (QFFormula.neg ψ).tokens = (1, 0, 0) :: ψ.tokens :=
  rfl
/-- Tokens of `or`. -/
theorem QFFormula.tokens_or (ψ₁ ψ₂ : QFFormula) :
    (QFFormula.or ψ₁ ψ₂).tokens = (2, 0, 0) :: ψ₁.tokens ++ ψ₂.tokens := rfl
/-- Tokens of `untilOp`. -/
theorem QFFormula.tokens_untilOp (ψ₁ ψ₂ : QFFormula) :
    (QFFormula.untilOp ψ₁ ψ₂).tokens = (3, 0, 0) :: ψ₁.tokens ++ ψ₂.tokens := rfl
/-- Tokens of `next`. -/
theorem QFFormula.tokens_next (ψ : QFFormula) :
    (QFFormula.next ψ).tokens = (4, 0, 0) :: ψ.tokens := rfl

theorem QFFormula.tokens_append_inj {ψ₁ ψ₂ : QFFormula} {r₁ r₂ : List (ℕ × ℕ × ℕ)}
    (h : ψ₁.tokens ++ r₁ = ψ₂.tokens ++ r₂) : ψ₁ = ψ₂ ∧ r₁ = r₂ := by
  induction ψ₁ generalizing ψ₂ r₁ r₂ with
  | atom a π =>
    cases ψ₂ <;> simp only [tokens, List.cons_append, List.nil_append, List.cons.injEq,
      Prod.mk.injEq] at h
    · exact ⟨by rw [h.1.2.1, h.1.2.2], h.2⟩
    all_goals omega
  | neg ψ₁ ih =>
    cases ψ₂ <;> simp only [tokens, List.cons_append, List.cons.injEq, Prod.mk.injEq] at h
    · omega
    · obtain ⟨rfl, rfl⟩ := ih h.2
      exact ⟨rfl, rfl⟩
    all_goals omega
  | or ψ₁₁ ψ₁₂ ih₁ ih₂ =>
    cases ψ₂ <;> simp only [tokens, List.cons_append, List.append_assoc, List.cons.injEq,
      Prod.mk.injEq] at h
    · omega
    · omega
    · obtain ⟨rfl, hr⟩ := ih₁ h.2
      obtain ⟨rfl, rfl⟩ := ih₂ hr
      exact ⟨rfl, rfl⟩
    all_goals omega
  | untilOp ψ₁₁ ψ₁₂ ih₁ ih₂ =>
    cases ψ₂ <;> simp only [tokens, List.cons_append, List.append_assoc, List.cons.injEq,
      Prod.mk.injEq] at h
    · omega
    · omega
    · omega
    · obtain ⟨rfl, hr⟩ := ih₁ h.2
      obtain ⟨rfl, rfl⟩ := ih₂ hr
      exact ⟨rfl, rfl⟩
    · omega
  | next ψ₁ ih =>
    cases ψ₂ <;> simp only [tokens, List.cons_append, List.cons.injEq, Prod.mk.injEq] at h
    · omega
    · omega
    · omega
    · omega
    · obtain ⟨rfl, rfl⟩ := ih h.2
      exact ⟨rfl, rfl⟩

theorem QFFormula.tokens_injective : Function.Injective QFFormula.tokens := by
  intro ψ₁ ψ₂ h
  exact (tokens_append_inj (r₁ := []) (r₂ := []) (by simpa using h)).1

/-- Canonical binary encoding of `QFFormula`. -/
@[expose]
def encQFFormula : QFFormula ↪ List Bool :=
  ⟨fun ψ ↦ encList (encPair encNat (encPair encNat encNat)) ψ.tokens,
    (encList _).injective.comp QFFormula.tokens_injective⟩

/-- Quantifier prefix list of a `Formula`. -/
@[expose]
def Formula.quantPrefix : Formula → List (ℕ × ℕ × ℕ)
  | .forallSet X φ => (0, X, 0) :: φ.quantPrefix
  | .existsSet X φ => (1, X, 0) :: φ.quantPrefix
  | .forallTrace π X φ => (2, π, X) :: φ.quantPrefix
  | .existsTrace π X φ => (3, π, X) :: φ.quantPrefix
  | .qf _ => []

/-- Quantifier-free matrix of a `Formula`. -/
@[expose]
def Formula.matrix : Formula → QFFormula
  | .forallSet _ φ => φ.matrix
  | .existsSet _ φ => φ.matrix
  | .forallTrace _ _ φ => φ.matrix
  | .existsTrace _ _ φ => φ.matrix
  | .qf ψ => ψ

/-- `Formula.quantPrefix` on `forallSet`. -/
theorem Formula.quantPrefix_forallSet (X : ℕ) (φ : Formula) :
    (Formula.forallSet X φ).quantPrefix = (0, X, 0) :: φ.quantPrefix := rfl
/-- `Formula.quantPrefix` on `existsSet`. -/
theorem Formula.quantPrefix_existsSet (X : ℕ) (φ : Formula) :
    (Formula.existsSet X φ).quantPrefix = (1, X, 0) :: φ.quantPrefix := rfl
/-- `Formula.quantPrefix` on `forallTrace`. -/
theorem Formula.quantPrefix_forallTrace (π X : ℕ) (φ : Formula) :
    (Formula.forallTrace π X φ).quantPrefix = (2, π, X) :: φ.quantPrefix := rfl
/-- `Formula.quantPrefix` on `existsTrace`. -/
theorem Formula.quantPrefix_existsTrace (π X : ℕ) (φ : Formula) :
    (Formula.existsTrace π X φ).quantPrefix = (3, π, X) :: φ.quantPrefix := rfl
/-- `Formula.quantPrefix` on `qf`. -/
theorem Formula.quantPrefix_qf (ψ : QFFormula) : (Formula.qf ψ).quantPrefix = [] := rfl
/-- `Formula.matrix` on `forallSet`. -/
theorem Formula.matrix_forallSet (X : ℕ) (φ : Formula) :
    (Formula.forallSet X φ).matrix = φ.matrix := rfl
/-- `Formula.matrix` on `existsSet`. -/
theorem Formula.matrix_existsSet (X : ℕ) (φ : Formula) :
    (Formula.existsSet X φ).matrix = φ.matrix := rfl
/-- `Formula.matrix` on `forallTrace`. -/
theorem Formula.matrix_forallTrace (π X : ℕ) (φ : Formula) :
    (Formula.forallTrace π X φ).matrix = φ.matrix := rfl
/-- `Formula.matrix` on `existsTrace`. -/
theorem Formula.matrix_existsTrace (π X : ℕ) (φ : Formula) :
    (Formula.existsTrace π X φ).matrix = φ.matrix := rfl
/-- `Formula.matrix` on `qf`. -/
theorem Formula.matrix_qf (ψ : QFFormula) : (Formula.qf ψ).matrix = ψ := rfl

theorem Formula.pair_injective :
    Function.Injective (fun φ : Formula ↦ (φ.quantPrefix, φ.matrix)) := by
  intro φ₁ φ₂ h
  simp only [Prod.mk.injEq] at h
  induction φ₁ generalizing φ₂ with
  | forallSet X₁ φ₁ ih =>
    cases φ₂ with
    | forallSet X₂ φ₂ =>
      simp only [quantPrefix, matrix, List.cons.injEq, Prod.mk.injEq] at h
      rw [h.1.1.2.1, ih ⟨h.1.2, h.2⟩]
    | existsSet _ _ | forallTrace _ _ _ | existsTrace _ _ _ | qf _ =>
      simp [quantPrefix] at h
  | existsSet X₁ φ₁ ih =>
    cases φ₂ with
    | existsSet X₂ φ₂ =>
      simp only [quantPrefix, matrix, List.cons.injEq, Prod.mk.injEq] at h
      rw [h.1.1.2.1, ih ⟨h.1.2, h.2⟩]
    | forallSet _ _ | forallTrace _ _ _ | existsTrace _ _ _ | qf _ =>
      simp [quantPrefix] at h
  | forallTrace π₁ X₁ φ₁ ih =>
    cases φ₂ with
    | forallTrace π₂ X₂ φ₂ =>
      simp only [quantPrefix, matrix, List.cons.injEq, Prod.mk.injEq] at h
      rw [h.1.1.2.1, h.1.1.2.2, ih ⟨h.1.2, h.2⟩]
    | forallSet _ _ | existsSet _ _ | existsTrace _ _ _ | qf _ =>
      simp [quantPrefix] at h
  | existsTrace π₁ X₁ φ₁ ih =>
    cases φ₂ with
    | existsTrace π₂ X₂ φ₂ =>
      simp only [quantPrefix, matrix, List.cons.injEq, Prod.mk.injEq] at h
      rw [h.1.1.2.1, h.1.1.2.2, ih ⟨h.1.2, h.2⟩]
    | forallSet _ _ | existsSet _ _ | forallTrace _ _ _ | qf _ =>
      simp [quantPrefix] at h
  | qf ψ₁ =>
    cases φ₂ with
    | qf ψ₂ =>
      simp only [matrix] at h
      rw [h.2]
    | forallSet _ _ | existsSet _ _ | forallTrace _ _ _ | existsTrace _ _ _ =>
      simp [quantPrefix] at h

/-- Canonical binary encoding of `Formula`. -/
@[expose]
def encFormula : Formula ↪ List Bool :=
  ⟨fun φ ↦ encPair (encList (encPair encNat (encPair encNat encNat))) encQFFormula
      (φ.quantPrefix, φ.matrix),
    (encPair _ _).injective.comp Formula.pair_injective⟩

/-- Canonical binary encoding of `FixpointRule`. -/
@[expose]
def encFixpointRule : FixpointRule ↪ List Bool :=
  ⟨fun r ↦ encPair (encList (encPair encNat encNat)) (encPair encQFFormula encNat)
      (r.binders, (r.step, r.targetIdx)), by
    intro r₁ r₂ h
    have h' := (encPair (encList (encPair encNat encNat))
      (encPair encQFFormula encNat)).injective h
    rcases r₁ with ⟨b₁, s₁, t₁⟩
    rcases r₂ with ⟨b₂, s₂, t₂⟩
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl, rfl⟩
    rfl⟩

/-- Serialized quantifier prefix of an `FpFormula`: tag `0` for `fixpoint`, `1` for `forallTrace`,
`2` for `existsTrace`. -/
@[expose]
def FpFormula.quantPrefix : FpFormula → List ((ℕ × ℕ × ℕ) × List FixpointRule)
  | .fixpoint X rules φ => ((0, X, 0), rules) :: φ.quantPrefix
  | .forallTrace π X φ => ((1, π, X), []) :: φ.quantPrefix
  | .existsTrace π X φ => ((2, π, X), []) :: φ.quantPrefix
  | .qf _ => []

/-- Quantifier-free matrix of an `FpFormula`. -/
@[expose]
def FpFormula.matrix : FpFormula → QFFormula
  | .fixpoint _ _ φ => φ.matrix
  | .forallTrace _ _ φ => φ.matrix
  | .existsTrace _ _ φ => φ.matrix
  | .qf ψ => ψ

/-- `FpFormula.quantPrefix` on `fixpoint`. -/
theorem FpFormula.quantPrefix_fixpoint (X : ℕ) (rules : List FixpointRule) (φ : FpFormula) :
    (FpFormula.fixpoint X rules φ).quantPrefix = ((0, X, 0), rules) :: φ.quantPrefix := rfl
/-- `FpFormula.quantPrefix` on `forallTrace`. -/
theorem FpFormula.quantPrefix_forallTrace (π X : ℕ) (φ : FpFormula) :
    (FpFormula.forallTrace π X φ).quantPrefix = ((1, π, X), []) :: φ.quantPrefix := rfl
/-- `FpFormula.quantPrefix` on `existsTrace`. -/
theorem FpFormula.quantPrefix_existsTrace (π X : ℕ) (φ : FpFormula) :
    (FpFormula.existsTrace π X φ).quantPrefix = ((2, π, X), []) :: φ.quantPrefix := rfl
/-- `FpFormula.quantPrefix` on `qf`. -/
theorem FpFormula.quantPrefix_qf (ψ : QFFormula) : (FpFormula.qf ψ).quantPrefix = [] := rfl
/-- `FpFormula.matrix` on `fixpoint`. -/
theorem FpFormula.matrix_fixpoint (X : ℕ) (rules : List FixpointRule) (φ : FpFormula) :
    (FpFormula.fixpoint X rules φ).matrix = φ.matrix := rfl
/-- `FpFormula.matrix` on `forallTrace`. -/
theorem FpFormula.matrix_forallTrace (π X : ℕ) (φ : FpFormula) :
    (FpFormula.forallTrace π X φ).matrix = φ.matrix := rfl
/-- `FpFormula.matrix` on `existsTrace`. -/
theorem FpFormula.matrix_existsTrace (π X : ℕ) (φ : FpFormula) :
    (FpFormula.existsTrace π X φ).matrix = φ.matrix := rfl
/-- `FpFormula.matrix` on `qf`. -/
theorem FpFormula.matrix_qf (ψ : QFFormula) : (FpFormula.qf ψ).matrix = ψ := rfl

theorem FpFormula.pair_injective :
    Function.Injective (fun φ : FpFormula ↦ (φ.quantPrefix, φ.matrix)) := by
  intro φ₁ φ₂ h
  simp only [Prod.mk.injEq] at h
  induction φ₁ generalizing φ₂ with
  | fixpoint X₁ r₁ φ₁ ih =>
    cases φ₂ with
    | fixpoint X₂ r₂ φ₂ =>
      simp only [quantPrefix, matrix, List.cons.injEq, Prod.mk.injEq] at h
      rw [h.1.1.1.2.1, h.1.1.2, ih ⟨h.1.2, h.2⟩]
    | forallTrace _ _ _ | existsTrace _ _ _ | qf _ =>
      simp [quantPrefix] at h
  | forallTrace π₁ X₁ φ₁ ih =>
    cases φ₂ with
    | forallTrace π₂ X₂ φ₂ =>
      simp only [quantPrefix, matrix, List.cons.injEq, Prod.mk.injEq] at h
      rw [h.1.1.1.2.1, h.1.1.1.2.2, ih ⟨h.1.2, h.2⟩]
    | fixpoint _ _ _ | existsTrace _ _ _ | qf _ =>
      simp [quantPrefix] at h
  | existsTrace π₁ X₁ φ₁ ih =>
    cases φ₂ with
    | existsTrace π₂ X₂ φ₂ =>
      simp only [quantPrefix, matrix, List.cons.injEq, Prod.mk.injEq] at h
      rw [h.1.1.1.2.1, h.1.1.1.2.2, ih ⟨h.1.2, h.2⟩]
    | fixpoint _ _ _ | forallTrace _ _ _ | qf _ =>
      simp [quantPrefix] at h
  | qf ψ₁ =>
    cases φ₂ with
    | qf ψ₂ =>
      simp only [matrix] at h
      rw [h.2]
    | fixpoint _ _ _ | forallTrace _ _ _ | existsTrace _ _ _ =>
      simp [quantPrefix] at h

/-- Canonical binary encoding of `FpFormula`. -/
@[expose]
def encFpFormula : FpFormula ↪ List Bool :=
  ⟨fun φ ↦ encPair
      (encList (encPair (encPair encNat (encPair encNat encNat)) (encList encFixpointRule)))
      encQFFormula (φ.quantPrefix, φ.matrix),
    (encPair _ _).injective.comp FpFormula.pair_injective⟩

/-! ### Encoding Length Bounds and Polynomial-Time Projections -/

private theorem length_le_encList {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  induction l with
  | nil => simp [encList_nil]
  | cons x xs ih =>
    simp only [encList_cons, List.length_append, List.length_cons, length_frame]
    omega

/-- The number of states of `K` is bounded by the bit-length of `encKripke K`. -/
theorem KripkeStructure.numStates_le_encKripke (K : KripkeStructure) :
    K.numStates ≤ (encKripke K).length := by
  have h1 := length_le_encList (encList encNat) K.labels
  have h2 := length_le_encPair_right (encList (encPair encNat encNat))
    (encList (encList encNat)) (K.edges, K.labels)
  have h3 := length_le_encPair_right encNat
    (encPair (encList (encPair encNat encNat)) (encList (encList encNat)))
    (K.init, (K.edges, K.labels))
  exact h1.trans (h2.trans h3)

/-- The number of edges of `K` is bounded by the bit-length of `encKripke K`. -/
theorem KripkeStructure.length_edges_le_encKripke (K : KripkeStructure) :
    K.edges.length ≤ (encKripke K).length := by
  have h1 := length_le_encList (encPair encNat encNat) K.edges
  have h2 := length_le_encPair_left (encList (encPair encNat encNat))
    (encList (encList encNat)) (K.edges, K.labels)
  have h3 := length_le_encPair_right encNat
    (encPair (encList (encPair encNat encNat)) (encList (encList encNat)))
    (K.init, (K.edges, K.labels))
  exact h1.trans (h2.trans h3)

private theorem computableInPolyTime_kripke_unpack :
    ComputableInPolyTime (fun K : KripkeStructure ↦ (K.init, (K.edges, K.labels)))
      encKripke
      (encPair encNat (encPair (encList (encPair encNat encNat)) (encList (encList encNat)))) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- Polynomial-time projection of `KripkeStructure.init`. -/
theorem computableInPolyTime_kripke_init :
    ComputableInPolyTime KripkeStructure.init encKripke encNat :=
  (ComputableInPolyTime.fst encNat _).comp computableInPolyTime_kripke_unpack

/-- Polynomial-time projection of `KripkeStructure.edges`. -/
theorem computableInPolyTime_kripke_edges :
    ComputableInPolyTime KripkeStructure.edges encKripke (encList (encPair encNat encNat)) :=
  (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd encNat _).comp computableInPolyTime_kripke_unpack)

/-- Polynomial-time projection of `KripkeStructure.labels`. -/
theorem computableInPolyTime_kripke_labels :
    ComputableInPolyTime KripkeStructure.labels encKripke (encList (encList encNat)) :=
  (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd encNat _).comp computableInPolyTime_kripke_unpack)

/-- Polynomial-time projection of `KripkeStructure.numStates` (in unary). -/
theorem computableInPolyTime_kripke_numStates :
    ComputableInPolyTime KripkeStructure.numStates encKripke encUnary :=
  (ComputableInPolyTime.length_list (encList encNat)).comp computableInPolyTime_kripke_labels

/-- Polynomial-time constructor for `KripkeStructure`. -/
theorem computableInPolyTime_kripke_mk {γ : Type} {enc : γ ↪ List Bool}
    {init : γ → ℕ} {edges : γ → List (ℕ × ℕ)} {labels : γ → List (List ℕ)}
    (hi : ComputableInPolyTime init enc encNat)
    (he : ComputableInPolyTime edges enc (encList (encPair encNat encNat)))
    (hl : ComputableInPolyTime labels enc (encList (encList encNat))) :
    ComputableInPolyTime (fun x ↦ KripkeStructure.mk (init x) (edges x) (labels x))
      enc encKripke :=
  (ComputableInPolyTime.of_eq (f := fun p : ℕ × List (ℕ × ℕ) × List (List ℕ) ↦
    KripkeStructure.mk p.1 p.2.1 p.2.2) fun _ ↦ rfl).comp (hi.prod (he.prod hl))

/-- Polynomial-time computability of the duality transformation `Formula.dual`
(Observation `proofs:hatvarphi`). -/
theorem computableInPolyTime_dual :
    ComputableInPolyTime Formula.dual encFormula encFormula := by
  let encTok := encPair encNat (encPair encNat encNat)
  let flipQ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t ↦
    if t.1 = 0 then (1, t.2.1, t.2.2)
    else if t.1 = 1 then (0, t.2.1, t.2.2)
    else if t.1 = 2 then (3, t.2.1, t.2.2)
    else (2, t.2.1, t.2.2)
  have hpref : ∀ φ : Formula, φ.dual.quantPrefix = φ.quantPrefix.map flipQ := by
    intro φ
    induction φ with
    | forallSet X φ ih => simp [Formula.dual, Formula.quantPrefix, flipQ, ih]
    | existsSet X φ ih => simp [Formula.dual, Formula.quantPrefix, flipQ, ih]
    | forallTrace π X φ ih => simp [Formula.dual, Formula.quantPrefix, flipQ, ih]
    | existsTrace π X φ ih => simp [Formula.dual, Formula.quantPrefix, flipQ, ih]
    | qf ψ => rfl
  have hmat : ∀ φ : Formula, φ.dual.matrix.tokens = (1, 0, 0) :: φ.matrix.tokens := by
    intro φ
    induction φ with
    | forallSet _ φ ih => exact ih
    | existsSet _ φ ih => exact ih
    | forallTrace _ _ φ ih => exact ih
    | existsTrace _ _ φ ih => exact ih
    | qf ψ => rfl
  have hunpack : ComputableInPolyTime (fun φ : Formula ↦ (φ.quantPrefix, φ.matrix))
      encFormula (encPair (encList encTok) encQFFormula) :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  have hq : ComputableInPolyTime Formula.quantPrefix encFormula (encList encTok) :=
    (ComputableInPolyTime.fst (encList encTok) encQFFormula).comp hunpack
  have hm : ComputableInPolyTime (fun φ : Formula ↦ φ.matrix.tokens) encFormula (encList encTok) :=
    (ComputableInPolyTime.of_eq (f := QFFormula.tokens) fun _ ↦ rfl).comp
      ((ComputableInPolyTime.snd (encList encTok) encQFFormula).comp hunpack)
  have hflip : ComputableInPolyTime flipQ encTok encTok := by
    have h1 := ComputableInPolyTime.fst encNat (encPair encNat encNat)
    have h2 := (ComputableInPolyTime.fst encNat encNat).comp
      (ComputableInPolyTime.snd encNat (encPair encNat encNat))
    have h3 := (ComputableInPolyTime.snd encNat encNat).comp
      (ComputableInPolyTime.snd encNat (encPair encNat encNat))
    have h23 := h2.prod h3
    have hc : ComputableInPolyTime
        (fun x : ℕ × ℕ × ℕ ↦
          if decide (x.1 = 0) then (1, x.2.1, x.2.2)
          else if decide (x.1 = 1) then (0, x.2.1, x.2.2)
          else if decide (x.1 = 2) then (3, x.2.1, x.2.2)
          else (2, x.2.1, x.2.2))
        encTok encTok :=
      ComputableInPolyTime.ite
        (ComputableInPolyTime.decide_eq' h1 (ComputableInPolyTime.const 0))
        ((ComputableInPolyTime.const (encOut := encNat) 1).prod h23)
        (ComputableInPolyTime.ite
          (ComputableInPolyTime.decide_eq' h1 (ComputableInPolyTime.const 1))
          ((ComputableInPolyTime.const (encOut := encNat) 0).prod h23)
          (ComputableInPolyTime.ite
            (ComputableInPolyTime.decide_eq' h1 (ComputableInPolyTime.const 2))
            ((ComputableInPolyTime.const (encOut := encNat) 3).prod h23)
            ((ComputableInPolyTime.const (encOut := encNat) 2).prod h23)))
    exact hc.of_enc_eq fun x ↦ by
      simp only [flipQ, decide_eq_true_eq]
  have hmap : ComputableInPolyTime (fun φ : Formula ↦ φ.dual.quantPrefix)
      encFormula (encList encTok) :=
    ((ComputableInPolyTime.map hflip).comp hq).of_enc_eq fun φ ↦ by
      simp only [Function.comp_apply, hpref]
  have hcons : ComputableInPolyTime (fun φ : Formula ↦ φ.dual.matrix.tokens)
      encFormula (encList encTok) :=
    (ComputableInPolyTime.cons' (ComputableInPolyTime.const (1, 0, 0)) hm).of_enc_eq fun φ ↦ by
      simp only [hmat]
  have hpair : ComputableInPolyTime (fun φ : Formula ↦ (φ.dual.quantPrefix, φ.dual.matrix.tokens))
      encFormula (encPair (encList encTok) (encList encTok)) :=
    hmap.prod hcons
  exact hpair.of_enc_eq fun φ ↦ by
    rfl

end Papers.arxiv_2601_12361

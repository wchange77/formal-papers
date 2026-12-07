module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Baumeister, Paul Eichler, Swen Jacobs,
   Mouhammad Sakr, Marcus Völp, "Parameterized Verification of Round-based Distributed
   Algorithms via Extended Threshold Automata", arXiv:2406.19880,
   https://arxiv.org/abs/2406.19880. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.Execution
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Extended Threshold Automata, Counter Systems, Abstractions, and Specifications

This module formalizes the core system models and specifications from Baumeister et al.,
*Parameterized Verification of Round-based Distributed Algorithms via Extended Threshold Automata*
(`arXiv:2406.19880`), Sections 2, 3, and 6 (Definitions `def:TA`, `def:countersystem`,
`def:abstractTA`, `def:abstractCS`, `def:gen-coverability`, `def:coverability`, `def:reachability`,
and the `(0, 1)`-counter system of Section 6).

## Main definitions

* `LinearExpr`, `LIAFormula`: Linear integer arithmetic formulas over parameter variables `P`.
* `Threshold`, `GuardAtom`, `Rule`, `ThresholdAutomaton`: Extended threshold automata allowing
  increments, decrements, and resets of shared variables (`def:TA`).
* `Config`, `IsInitialConfig`, `counterSystem`, `CSPath`: Concrete counter system semantics
  (`def:countersystem`) realized as a `Cslib.LTS`.
* `ThresholdDomain`, `AbsGuardAtom`, `AbsRule`, `AbsThresholdAutomaton`: Parametric interval
  abstraction and abstract threshold automata (`def:abstractTA`).
* `AbsConfig`, `IsInitialAbsConfig`, `absCounterSystem`, `ACSPath`: Abstract counter systems
  (`def:abstractCS`) with the WSTS partial order `≲`.
* `ZConfig`, `IsInitialZConfig`, `zCounterSystem`, `ZCSPath`: `(0, 1)`-counter systems
  (Section 6) with the componentwise partial order `≲^z` (Appendix C).
* `GenCoverSpec`, `CoverSpec`, `ReachSpec`: General coverability, coverability, and reachability
  specifications (`def:gen-coverability`, `def:coverability`, `def:reachability`).
-/

public section

namespace Papers.arxiv_2406_19880

universe u v w

/-! ### Linear Integer Arithmetic over Parameters -/

/-- A linear integer expression `const + ∑ i, coeff i * p i` over parameter variables `P`. -/
@[ext]
structure LinearExpr (P : Type w) where
  /-- Constant integer term. -/
  const : ℤ
  /-- Integer coefficient for each parameter variable. -/
  coeff : P → ℤ

/-- Evaluate a linear integer expression at a parameter valuation `p : P → ℕ`. -/
@[expose]
def LinearExpr.eval {P : Type w} [Fintype P] (e : LinearExpr P) (p : P → ℕ) : ℤ :=
  e.const + ∑ i : P, e.coeff i * (p i : ℤ)

@[simp]
theorem LinearExpr.eval_mk {P : Type w} [Fintype P] (c : ℤ) (coeff : P → ℤ) (p : P → ℕ) :
    (LinearExpr.mk c coeff).eval p = c + ∑ i : P, coeff i * (p i : ℤ) := rfl

/-- Quantifier-free linear integer arithmetic formulas over parameter variables `P`,
used to represent resilience conditions `RC` (`def:TA`). -/
inductive LIAFormula (P : Type w) where
  /-- Logical truth `⊤`. -/
  | tt : LIAFormula P
  /-- Logical falsehood `⊥`. -/
  | ff : LIAFormula P
  /-- Inequality `e₁ ≤ e₂`. -/
  | le : LinearExpr P → LinearExpr P → LIAFormula P
  /-- Strict inequality `e₁ < e₂`. -/
  | lt : LinearExpr P → LinearExpr P → LIAFormula P
  /-- Equality `e₁ = e₂`. -/
  | eq : LinearExpr P → LinearExpr P → LIAFormula P
  /-- Negation `¬φ`. -/
  | not : LIAFormula P → LIAFormula P
  /-- Conjunction `φ ∧ ψ`. -/
  | and : LIAFormula P → LIAFormula P → LIAFormula P
  /-- Disjunction `φ ∨ ψ`. -/
  | or : LIAFormula P → LIAFormula P → LIAFormula P

/-- Semantics of a linear integer arithmetic formula at parameter valuation `p : P → ℕ`. -/
@[expose]
def LIAFormula.eval {P : Type w} [Fintype P] : LIAFormula P → (P → ℕ) → Prop
  | .tt, _ => True
  | .ff, _ => False
  | .le e₁ e₂, p => e₁.eval p ≤ e₂.eval p
  | .lt e₁ e₂, p => e₁.eval p < e₂.eval p
  | .eq e₁ e₂, p => e₁.eval p = e₂.eval p
  | .not φ, p => ¬ φ.eval p
  | .and φ ψ, p => φ.eval p ∧ ψ.eval p
  | .or φ ψ, p => φ.eval p ∨ ψ.eval p

@[simp]
theorem LIAFormula.eval_tt {P : Type w} [Fintype P] (p : P → ℕ) :
    (LIAFormula.tt : LIAFormula P).eval p ↔ True := Iff.rfl

@[simp]
theorem LIAFormula.eval_ff {P : Type w} [Fintype P] (p : P → ℕ) :
    (LIAFormula.ff : LIAFormula P).eval p ↔ False := Iff.rfl

@[simp]
theorem LIAFormula.eval_le {P : Type w} [Fintype P] (e₁ e₂ : LinearExpr P) (p : P → ℕ) :
    (LIAFormula.le e₁ e₂).eval p ↔ e₁.eval p ≤ e₂.eval p := Iff.rfl

@[simp]
theorem LIAFormula.eval_lt {P : Type w} [Fintype P] (e₁ e₂ : LinearExpr P) (p : P → ℕ) :
    (LIAFormula.lt e₁ e₂).eval p ↔ e₁.eval p < e₂.eval p := Iff.rfl

@[simp]
theorem LIAFormula.eval_eq {P : Type w} [Fintype P] (e₁ e₂ : LinearExpr P) (p : P → ℕ) :
    (LIAFormula.eq e₁ e₂).eval p ↔ e₁.eval p = e₂.eval p := Iff.rfl

@[simp]
theorem LIAFormula.eval_not {P : Type w} [Fintype P] (φ : LIAFormula P) (p : P → ℕ) :
    (LIAFormula.not φ).eval p ↔ ¬ φ.eval p := Iff.rfl

theorem LIAFormula.eval_and {P : Type w} [Fintype P] (φ ψ : LIAFormula P) (p : P → ℕ) :
    (LIAFormula.and φ ψ).eval p ↔ φ.eval p ∧ ψ.eval p := Iff.rfl

theorem LIAFormula.eval_or {P : Type w} [Fintype P] (φ ψ : LIAFormula P) (p : P → ℕ) :
    (LIAFormula.or φ ψ).eval p ↔ φ.eval p ∨ ψ.eval p := Iff.rfl

/-- Computable decidability of `LIAFormula.eval`. -/
def LIAFormula.decEval {P : Type w} [Fintype P] :
    (φ : LIAFormula P) → (p : P → ℕ) → Decidable (φ.eval p)
  | .tt, _ => isTrue trivial
  | .ff, _ => isFalse id
  | .le e₁ e₂, p => inferInstanceAs (Decidable (e₁.eval p ≤ e₂.eval p))
  | .lt e₁ e₂, p => inferInstanceAs (Decidable (e₁.eval p < e₂.eval p))
  | .eq e₁ e₂, p => inferInstanceAs (Decidable (e₁.eval p = e₂.eval p))
  | .not φ, p => @instDecidableNot _ (φ.decEval p)
  | .and φ ψ, p => @instDecidableAnd _ _ (φ.decEval p) (ψ.decEval p)
  | .or φ ψ, p => @instDecidableOr _ _ (φ.decEval p) (ψ.decEval p)

instance instDecidableLIAFormulaEval {P : Type w} [Fintype P] (φ : LIAFormula P) (p : P → ℕ) :
    Decidable (φ.eval p) :=
  φ.decEval p

/-! ### Thresholds, Guards, Rules, and Threshold Automata (`def:TA`) -/

/-- A linear threshold `a₀ + ∑ i, aᵢ * pᵢ` with rational coefficients (`def:TA`). -/
@[ext]
structure Threshold (P : Type w) where
  /-- Rational constant term `a₀`. -/
  const : ℚ
  /-- Rational coefficient `aᵢ` for each parameter variable. -/
  coeff : P → ℚ

instance instDecidableEqThreshold {P : Type w} [Fintype P] : DecidableEq (Threshold P) :=
  fun a b =>
    if h : a.const = b.const ∧ a.coeff = b.coeff then
      isTrue (Threshold.ext h.1 h.2)
    else
      isFalse (fun hab => h (hab ▸ ⟨rfl, rfl⟩))

/-- The constant threshold `0`. -/
@[expose, simps]
def Threshold.zero {P : Type w} : Threshold P := ⟨0, fun _ => 0⟩

/-- The constant threshold `1`. -/
@[expose, simps]
def Threshold.one {P : Type w} : Threshold P := ⟨1, fun _ => 0⟩

/-- Evaluate a threshold `a₀ + ∑ i, aᵢ * pᵢ` at parameter valuation `p : P → ℕ`. -/
@[expose]
def Threshold.eval {P : Type w} [Fintype P] (θ : Threshold P) (p : P → ℕ) : ℚ :=
  θ.const + ∑ i : P, θ.coeff i * (p i : ℚ)

@[simp]
theorem Threshold.eval_mk {P : Type w} [Fintype P] (c : ℚ) (coeff : P → ℚ) (p : P → ℕ) :
    (Threshold.mk c coeff).eval p = c + ∑ i : P, coeff i * (p i : ℚ) := rfl

@[simp]
theorem Threshold.eval_zero {P : Type w} [Fintype P] (p : P → ℕ) :
    (Threshold.zero : Threshold P).eval p = 0 := by
  simp [Threshold.eval, Threshold.zero]

@[simp]
theorem Threshold.eval_one {P : Type w} [Fintype P] (p : P → ℕ) :
    (Threshold.one : Threshold P).eval p = 1 := by
  simp [Threshold.eval, Threshold.one]

/-- An atomic threshold guard: either a lower guard `θ(p) ≤ x` or an upper guard `θ(p) > x`
(`def:TA`). -/
inductive GuardAtom (Γ : Type v) (P : Type w) where
  /-- Lower guard `θ(p) ≤ x`. -/
  | lower (θ : Threshold P) (var : Γ) : GuardAtom Γ P
  /-- Upper guard `θ(p) > x` (equivalently `x < θ(p)`). -/
  | upper (θ : Threshold P) (var : Γ) : GuardAtom Γ P

instance instDecidableEqGuardAtom {Γ : Type v} {P : Type w} [DecidableEq Γ] [Fintype P] :
    DecidableEq (GuardAtom Γ P) :=
  fun a b => by
    cases a <;> cases b
    · rename_i θ₁ x₁ θ₂ x₂
      by_cases h : θ₁ = θ₂ ∧ x₁ = x₂
      · exact isTrue (by rcases h with ⟨rfl, rfl⟩; rfl)
      · exact isFalse (by rintro ⟨⟩; exact h ⟨rfl, rfl⟩)
    · exact isFalse (by rintro ⟨⟩)
    · exact isFalse (by rintro ⟨⟩)
    · rename_i θ₁ x₁ θ₂ x₂
      by_cases h : θ₁ = θ₂ ∧ x₁ = x₂
      · exact isTrue (by rcases h with ⟨rfl, rfl⟩; rfl)
      · exact isFalse (by rintro ⟨⟩; exact h ⟨rfl, rfl⟩)

/-- The threshold expression occurring in a guard atom. -/
@[expose]
def GuardAtom.threshold {Γ : Type v} {P : Type w} : GuardAtom Γ P → Threshold P
  | .lower θ _ => θ
  | .upper θ _ => θ

/-- The shared variable tested by a guard atom. -/
@[expose]
def GuardAtom.var {Γ : Type v} {P : Type w} : GuardAtom Γ P → Γ
  | .lower _ x => x
  | .upper _ x => x

@[simp]
theorem GuardAtom.var_lower {Γ : Type v} {P : Type w} (θ : Threshold P) (x : Γ) :
    (GuardAtom.lower θ x).var = x := rfl

@[simp]
theorem GuardAtom.var_upper {Γ : Type v} {P : Type w} (θ : Threshold P) (x : Γ) :
    (GuardAtom.upper θ x).var = x := rfl

/-- Evaluate an atomic guard against parameter valuation `p` and shared-variable valuation `g`. -/
@[expose]
def GuardAtom.eval {Γ : Type v} {P : Type w} [Fintype P]
    (a : GuardAtom Γ P) (p : P → ℕ) (g : Γ → ℕ) : Prop :=
  match a with
  | .lower θ x => θ.eval p ≤ (g x : ℚ)
  | .upper θ x => (g x : ℚ) < θ.eval p

@[simp]
theorem GuardAtom.eval_lower {Γ : Type v} {P : Type w} [Fintype P]
    (θ : Threshold P) (x : Γ) (p : P → ℕ) (g : Γ → ℕ) :
    (GuardAtom.lower θ x).eval p g ↔ θ.eval p ≤ (g x : ℚ) := Iff.rfl

@[simp]
theorem GuardAtom.eval_upper {Γ : Type v} {P : Type w} [Fintype P]
    (θ : Threshold P) (x : Γ) (p : P → ℕ) (g : Γ → ℕ) :
    (GuardAtom.upper θ x).eval p g ↔ (g x : ℚ) < θ.eval p := Iff.rfl

/-- Evaluate a conjunction of atomic guards `φ` against `p` and `g`. -/
@[expose]
def Guard.eval {Γ : Type v} {P : Type w} [Fintype P]
    (φ : List (GuardAtom Γ P)) (p : P → ℕ) (g : Γ → ℕ) : Prop :=
  ∀ a ∈ φ, a.eval p g

/-- Evaluate an atomic guard against an integer shared-variable vector `g : Γ → ℤ`
(used when formulating literal difference guards in `Concretize`). -/
@[expose]
def GuardAtom.evalInt {Γ : Type v} {P : Type w} [Fintype P]
    (a : GuardAtom Γ P) (p : P → ℕ) (g : Γ → ℤ) : Prop :=
  match a with
  | .lower θ x => θ.eval p ≤ (g x : ℚ)
  | .upper θ x => (g x : ℚ) < θ.eval p

@[simp]
theorem GuardAtom.evalInt_lower {Γ : Type v} {P : Type w} [Fintype P]
    (θ : Threshold P) (x : Γ) (p : P → ℕ) (g : Γ → ℤ) :
    (GuardAtom.lower θ x).evalInt p g ↔ θ.eval p ≤ (g x : ℚ) := Iff.rfl

@[simp]
theorem GuardAtom.evalInt_upper {Γ : Type v} {P : Type w} [Fintype P]
    (θ : Threshold P) (x : Γ) (p : P → ℕ) (g : Γ → ℤ) :
    (GuardAtom.upper θ x).evalInt p g ↔ (g x : ℚ) < θ.eval p := Iff.rfl

/-- Evaluate a guard conjunction against an integer shared-variable vector `g : Γ → ℤ`. -/
@[expose]
def Guard.evalInt {Γ : Type v} {P : Type w} [Fintype P]
    (φ : List (GuardAtom Γ P)) (p : P → ℕ) (g : Γ → ℤ) : Prop :=
  ∀ a ∈ φ, a.evalInt p g

theorem GuardAtom.eval_iff_evalInt {Γ : Type v} {P : Type w} [Fintype P]
    (a : GuardAtom Γ P) (p : P → ℕ) (g : Γ → ℕ) :
    a.eval p g ↔ a.evalInt p (fun x => (g x : ℤ)) := by
  cases a <;> simp [GuardAtom.eval, GuardAtom.evalInt]

theorem Guard.eval_iff_evalInt {Γ : Type v} {P : Type w} [Fintype P]
    (φ : List (GuardAtom Γ P)) (p : P → ℕ) (g : Γ → ℕ) :
    Guard.eval φ p g ↔ Guard.evalInt φ p (fun x => (g x : ℤ)) := by
  simp only [Guard.eval, Guard.evalInt, GuardAtom.eval_iff_evalInt]

/-- A rule `r = (from, to, φ, uv, τ)` of an extended threshold automaton (`def:TA`). -/
@[ext]
structure Rule (L : Type u) (Γ : Type v) (P : Type w) where
  /-- Source location `from ∈ L`. -/
  fromLoc : L
  /-- Target location `to ∈ L`. -/
  toLoc : L
  /-- Conjunction of lower and upper guards `φ`. -/
  guard : List (GuardAtom Γ P)
  /-- Integer update vector `uv ∈ ℤ^|Γ|`. -/
  update : Γ → ℤ
  /-- Shared variables `τ ⊆ Γ` reset to `0`. -/
  resets : Finset Γ

instance instDecidableEqRule {L : Type u} {Γ : Type v} {P : Type w}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P] : DecidableEq (Rule L Γ P) :=
  fun a b =>
    if h : a.fromLoc = b.fromLoc ∧ a.toLoc = b.toLoc ∧ a.guard = b.guard ∧
        a.update = b.update ∧ a.resets = b.resets then
      isTrue (Rule.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
    else
      isFalse (fun hab => h (hab ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩))

/-- An extended threshold automaton `A = (L, ℐ, Γ, P, ℛ, RC)` (`def:TA`),
where `L`, `Γ`, and `P` are the finite types of locations, shared variables, and parameters. -/
@[ext]
structure ThresholdAutomaton (L : Type u) (Γ : Type v) (P : Type w) where
  /-- Set of initial locations `ℐ ⊆ L`. -/
  initLocs : Finset L
  /-- Finite set of rules `ℛ`. -/
  rules : Finset (Rule L Γ P)
  /-- Resilience condition `RC` over parameter variables `P`. -/
  resilience : LIAFormula P

/-- Admissibility of a parameter vector `p ∈ P_RC` (`def:TA`). -/
@[expose]
def ThresholdAutomaton.Admissible {L : Type u} {Γ : Type v} {P : Type w} [Fintype P]
    (A : ThresholdAutomaton L Γ P) (p : P → ℕ) : Prop :=
  A.resilience.eval p

theorem ThresholdAutomaton.admissible_iff {L : Type u} {Γ : Type v} {P : Type w} [Fintype P]
    {A : ThresholdAutomaton L Γ P} {p : P → ℕ} :
    A.Admissible p ↔ A.resilience.eval p :=
  Iff.rfl

/-- Unit-step shared-variable updates (`uv x ∈ {-1, 0, 1}`), required by the interval-update
semantics of abstract counter systems (`def:abstractCS`). -/
def ThresholdAutomaton.UnitUpdates {L : Type u} {Γ : Type v} {P : Type w}
    (A : ThresholdAutomaton L Γ P) : Prop :=
  ∀ r ∈ A.rules, ∀ x : Γ, r.update x = -1 ∨ r.update x = 0 ∨ r.update x = 1

theorem ThresholdAutomaton.unitUpdates_iff {L : Type u} {Γ : Type v} {P : Type w}
    {A : ThresholdAutomaton L Γ P} :
    A.UnitUpdates ↔ ∀ r ∈ A.rules, ∀ x : Γ, r.update x = -1 ∨ r.update x = 0 ∨ r.update x = 1 :=
  Iff.rfl

/-- Monotonicity condition of Theorems `th:ParamCC-Term` and `th:ParamMC-Term`:
every rule has nonnegative updates (`uv ∈ ℕ^|Γ|`) and empty reset set (`τ = ∅`). -/
def ThresholdAutomaton.IsMonotone {L : Type u} {Γ : Type v} {P : Type w}
    (A : ThresholdAutomaton L Γ P) : Prop :=
  ∀ r ∈ A.rules, (∀ x : Γ, 0 ≤ r.update x) ∧ r.resets = ∅

theorem ThresholdAutomaton.isMonotone_iff {L : Type u} {Γ : Type v} {P : Type w}
    {A : ThresholdAutomaton L Γ P} :
    A.IsMonotone ↔ ∀ r ∈ A.rules, (∀ x : Γ, 0 ≤ r.update x) ∧ r.resets = ∅ :=
  Iff.rfl

/-- One-step control-flow edge relation between locations induced by `A.rules`. -/
def ThresholdAutomaton.ControlFlowEdge {L : Type u} {Γ : Type v} {P : Type w}
    (A : ThresholdAutomaton L Γ P) (l₁ l₂ : L) : Prop :=
  ∃ r ∈ A.rules, r.fromLoc = l₁ ∧ r.toLoc = l₂

theorem ThresholdAutomaton.controlFlowEdge_iff {L : Type u} {Γ : Type v} {P : Type w}
    {A : ThresholdAutomaton L Γ P} {l₁ l₂ : L} :
    A.ControlFlowEdge l₁ l₂ ↔ ∃ r ∈ A.rules, r.fromLoc = l₁ ∧ r.toLoc = l₂ :=
  Iff.rfl

/-- Control-flow acyclicity of `A`: the location graph has no directed cycle. -/
def ThresholdAutomaton.ControlFlowAcyclic {L : Type u} {Γ : Type v} {P : Type w}
    (A : ThresholdAutomaton L Γ P) : Prop :=
  Relation.Acyclic A.ControlFlowEdge

theorem ThresholdAutomaton.controlFlowAcyclic_iff {L : Type u} {Γ : Type v} {P : Type w}
    {A : ThresholdAutomaton L Γ P} :
    A.ControlFlowAcyclic ↔ Relation.Acyclic A.ControlFlowEdge :=
  Iff.rfl

/-! ### Concrete Counter Systems (`def:countersystem`) -/

/-- A concrete counter-system configuration `σ = (k, g, p)` (`def:countersystem`). -/
@[ext]
structure Config (L : Type u) (Γ : Type v) (P : Type w) where
  /-- Process counters `k : L → ℕ`. -/
  k : L → ℕ
  /-- Shared-variable values `g : Γ → ℕ`. -/
  g : Γ → ℕ
  /-- Parameter valuation `p : P → ℕ`. -/
  p : P → ℕ

/-- Counter transition of a single process moving from `fromLoc` to `toLoc`.
Handles both `fromLoc ≠ toLoc` and self-loops `fromLoc = toLoc` uniformly without
truncated natural-number subtraction. -/
def counterStep {L : Type u} [DecidableEq L]
    (k k' : L → ℕ) (fromLoc toLoc : L) : Prop :=
  1 ≤ k fromLoc ∧
  ∀ l : L, k' l + (if l = fromLoc then 1 else 0) = k l + (if l = toLoc then 1 else 0)

theorem counterStep_iff {L : Type u} [DecidableEq L]
    {k k' : L → ℕ} {fromLoc toLoc : L} :
    counterStep k k' fromLoc toLoc ↔
      1 ≤ k fromLoc ∧
      ∀ l : L, k' l + (if l = fromLoc then 1 else 0) = k l + (if l = toLoc then 1 else 0) :=
  Iff.rfl

theorem counterStep_mono {L : Type u} [DecidableEq L] {k₁ k₁' k₂ : L → ℕ} {l₁ l₂ : L}
    (hstep : counterStep k₁ k₁' l₁ l₂) (hle : ∀ l, k₁ l ≤ k₂ l) :
    ∃ k₂' : L → ℕ, counterStep k₂ k₂' l₁ l₂ ∧ ∀ l, k₁' l ≤ k₂' l := by
  refine ⟨fun l => k₂ l + (if l = l₂ then 1 else 0) - (if l = l₁ then 1 else 0), ⟨?_, ?_⟩, ?_⟩
  · exact le_trans hstep.1 (hle l₁)
  · intro l
    have hk₂ : (if l = l₁ then 1 else 0) ≤ k₂ l + (if l = l₂ then 1 else 0) := by
      by_cases hfl : l = l₁
      · subst hfl
        have := le_trans hstep.1 (hle l)
        by_cases htl : l = l₂
        · simp [htl]
        · simp [htl]; omega
      · simp [hfl]
    exact Nat.sub_add_cancel hk₂
  · intro l
    have h₁ := hstep.2 l
    have hl := hle l
    by_cases hfl : l = l₁
    · subst hfl
      have hk := le_trans hstep.1 hl
      by_cases htl : l = l₂
      · subst htl; simp at h₁ ⊢; omega
      · simp [htl] at h₁ ⊢; omega
    · by_cases htl : l = l₂
      · subst htl; simp [hfl] at h₁ ⊢; omega
      · simp [hfl, htl] at h₁ ⊢; omega

theorem counterStep_sum_eq {L : Type u} [Fintype L] [DecidableEq L]
    {k k' : L → ℕ} {l₁ l₂ : L} (hstep : counterStep k k' l₁ l₂) :
    ∑ l : L, k' l = ∑ l : L, k l := by
  have hsum : ∑ l : L, (k' l + if l = l₁ then 1 else 0) =
      ∑ l : L, (k l + if l = l₂ then 1 else 0) :=
    Finset.sum_congr rfl fun l _ => hstep.2 l
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  omega

/-- Initial concrete configurations `Σ₀` (`def:countersystem`). -/
def IsInitialConfig {L : Type u} {Γ : Type v} {P : Type w}
    [Fintype P] (A : ThresholdAutomaton L Γ P) (N : (P → ℕ) → ℕ)
    (σ : Config L Γ P) : Prop :=
  A.Admissible σ.p ∧
  (∀ x : Γ, σ.g x = 0) ∧
  (∑ l ∈ A.initLocs, σ.k l = N σ.p) ∧
  (∀ l : L, l ∉ A.initLocs → σ.k l = 0)

theorem isInitialConfig_iff {L : Type u} {Γ : Type v} {P : Type w}
    [Fintype P] {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ} {σ : Config L Γ P} :
    IsInitialConfig A N σ ↔
      A.Admissible σ.p ∧
      (∀ x : Γ, σ.g x = 0) ∧
      (∑ l ∈ A.initLocs, σ.k l = N σ.p) ∧
      (∀ l : L, l ∉ A.initLocs → σ.k l = 0) :=
  Iff.rfl

/-- The concrete counter system `CS(A)` as a `Cslib.LTS` (`def:countersystem`). -/
def counterSystem {L : Type u} {Γ : Type v} {P : Type w}
    [DecidableEq L] [Fintype P] (A : ThresholdAutomaton L Γ P) :
    Cslib.LTS (Config L Γ P) (Rule L Γ P) where
  Tr σ r σ' :=
    A.Admissible σ.p ∧
    r ∈ A.rules ∧
    σ'.p = σ.p ∧
    counterStep σ.k σ'.k r.fromLoc r.toLoc ∧
    Guard.eval r.guard σ.p σ.g ∧
    ∀ x : Γ, (x ∈ r.resets → σ'.g x = 0) ∧
      (x ∉ r.resets → (σ'.g x : ℤ) = (σ.g x : ℤ) + r.update x)

theorem counterSystem_tr_iff {L : Type u} {Γ : Type v} {P : Type w}
    [DecidableEq L] [Fintype P] {A : ThresholdAutomaton L Γ P}
    {σ σ' : Config L Γ P} {r : Rule L Γ P} :
    (counterSystem A).Tr σ r σ' ↔
      A.Admissible σ.p ∧
      r ∈ A.rules ∧
      σ'.p = σ.p ∧
      counterStep σ.k σ'.k r.fromLoc r.toLoc ∧
      Guard.eval r.guard σ.p σ.g ∧
      ∀ x : Γ, (x ∈ r.resets → σ'.g x = 0) ∧
        (x ∉ r.resets → (σ'.g x : ℤ) = (σ.g x : ℤ) + r.update x) :=
  Iff.rfl

/-- A concrete path in `CS(A)` starting from an initial configuration `σ₀ ∈ Σ₀`
(`def:countersystem`, "Paths of `CS`"), represented via `Cslib.LTS.Execution`. -/
def CSPath {L : Type u} {Γ : Type v} {P : Type w}
    [DecidableEq L] [Fintype P] (A : ThresholdAutomaton L Γ P) (N : (P → ℕ) → ℕ)
    (σ₀ : Config L Γ P) (rs : List (Rule L Γ P)) (σₘ : Config L Γ P)
    (ss : List (Config L Γ P)) : Prop :=
  IsInitialConfig A N σ₀ ∧ (counterSystem A).Execution σ₀ rs σₘ ss

theorem csPath_iff {L : Type u} {Γ : Type v} {P : Type w}
    [DecidableEq L] [Fintype P] {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ}
    {σ₀ σₘ : Config L Γ P} {rs : List (Rule L Γ P)} {ss : List (Config L Γ P)} :
    CSPath A N σ₀ rs σₘ ss ↔
      IsInitialConfig A N σ₀ ∧ (counterSystem A).Execution σ₀ rs σₘ ss :=
  Iff.rfl

/-- Reachability of a configuration `σ` in `CS(A)` from some initial configuration `σ₀ ∈ Σ₀`. -/
def ReachableCS {L : Type u} {Γ : Type v} {P : Type w}
    [DecidableEq L] [Fintype P] (A : ThresholdAutomaton L Γ P) (N : (P → ℕ) → ℕ)
    (σ : Config L Γ P) : Prop :=
  ∃ σ₀ rs, IsInitialConfig A N σ₀ ∧ (counterSystem A).MTr σ₀ rs σ

theorem reachableCS_iff {L : Type u} {Γ : Type v} {P : Type w}
    [DecidableEq L] [Fintype P] {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ}
    {σ : Config L Γ P} :
    ReachableCS A N σ ↔ ∃ σ₀ rs, IsInitialConfig A N σ₀ ∧ (counterSystem A).MTr σ₀ rs σ :=
  Iff.rfl

theorem reachableCS_iff_exists_path {L : Type u} {Γ : Type v} {P : Type w}
    [DecidableEq L] [Fintype P] {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ}
    {σ : Config L Γ P} :
    ReachableCS A N σ ↔ ∃ σ₀ rs ss, CSPath A N σ₀ rs σ ss := by
  constructor
  · rintro ⟨σ₀, rs, hinit, hmtr⟩
    obtain ⟨ss, hex⟩ := Cslib.LTS.Execution.of_mTr hmtr
    exact ⟨σ₀, rs, ss, hinit, hex⟩
  · rintro ⟨σ₀, rs, ss, hinit, hex⟩
    exact ⟨σ₀, rs, hinit, hex.to_mTr⟩

theorem counterSystem_mtr_p_eq {L : Type u} {Γ : Type v} {P : Type w}
    [DecidableEq L] [Fintype P] {A : ThresholdAutomaton L Γ P}
    {σ σ' : Config L Γ P} {rs : List (Rule L Γ P)}
    (h : (counterSystem A).MTr σ rs σ') : σ'.p = σ.p := by
  induction h with
  | refl => rfl
  | stepL htr _ ih => exact ih.trans htr.2.2.1

theorem counterSystem_mtr_sum_eq {L : Type u} {Γ : Type v} {P : Type w}
    [Fintype L] [DecidableEq L] [Fintype P] {A : ThresholdAutomaton L Γ P}
    {σ σ' : Config L Γ P} {rs : List (Rule L Γ P)}
    (h : (counterSystem A).MTr σ rs σ') : ∑ l : L, σ'.k l = ∑ l : L, σ.k l := by
  induction h with
  | refl => rfl
  | stepL htr _ ih => exact ih.trans (counterStep_sum_eq htr.2.2.2.1)

/-! ### Abstract Domain and Abstract Threshold Automata (`def:abstractTA`, `def:abstractCS`) -/

/-- A family of `d + 2` thresholds `d₀, d₁, ..., d_{d+1}` with `d₀ = 0` and `d₁ = 1`,
inducing the finite abstract domain `𝒟 = {I₀, ..., I_{d+1}}` (`sec:abstract-TA`). -/
@[ext]
structure ThresholdDomain (P : Type w) (d : ℕ) where
  /-- Threshold expressions `d₀, d₁, ..., d_{d+1}`. -/
  thresh : Fin (d + 2) → Threshold P
  /-- `d₀ = 0`. -/
  thresh_zero : thresh 0 = Threshold.zero
  /-- `d₁ = 1`. -/
  thresh_one : thresh 1 = Threshold.one

/-- Strict ordering `d₀(p) < d₁(p) < ... < d_{d+1}(p)` for every admissible parameter vector `p`
(`sec:abstract-TA`). -/
def ThresholdDomain.StrictlyOrdered {P : Type w} {d : ℕ} [Fintype P]
    (D : ThresholdDomain P d) (RC : LIAFormula P) : Prop :=
  ∀ p : P → ℕ, RC.eval p → ∀ i j : Fin (d + 2), i < j →
    (D.thresh i).eval p < (D.thresh j).eval p

theorem ThresholdDomain.strictlyOrdered_iff {P : Type w} {d : ℕ} [Fintype P]
    {D : ThresholdDomain P d} {RC : LIAFormula P} :
    D.StrictlyOrdered RC ↔
      ∀ p : P → ℕ, RC.eval p → ∀ i j : Fin (d + 2), i < j →
        (D.thresh i).eval p < (D.thresh j).eval p :=
  Iff.rfl

/-- Consecutive-threshold unit separation `dᵢ(p) + 1 ≤ d_{i+1}(p)` for every admissible `p`.
This automatically holds whenever all thresholds evaluate to integers under strict ordering,
and ensures that unit increments/decrements move by at most one abstract interval. -/
def ThresholdDomain.UnitSeparated {P : Type w} {d : ℕ} [Fintype P]
    (D : ThresholdDomain P d) (RC : LIAFormula P) : Prop :=
  ∀ p : P → ℕ, RC.eval p → ∀ i : Fin (d + 1),
    (D.thresh i.castSucc).eval p + 1 ≤ (D.thresh i.succ).eval p

theorem ThresholdDomain.unitSeparated_iff {P : Type w} {d : ℕ} [Fintype P]
    {D : ThresholdDomain P d} {RC : LIAFormula P} :
    D.UnitSeparated RC ↔
      ∀ p : P → ℕ, RC.eval p → ∀ i : Fin (d + 1),
        (D.thresh i.castSucc).eval p + 1 ≤ (D.thresh i.succ).eval p :=
  Iff.rfl

theorem ThresholdDomain.UnitSeparated.strictlyOrdered {P : Type w} {d : ℕ} [Fintype P]
    {D : ThresholdDomain P d} {RC : LIAFormula P} (hsep : D.UnitSeparated RC) :
    D.StrictlyOrdered RC := by
  intro p hp i j hij
  have hstep : ∀ a b : ℕ, (ha : a < d + 2) → (hb : b < d + 2) → a < b →
      (D.thresh ⟨a, ha⟩).eval p < (D.thresh ⟨b, hb⟩).eval p := by
    intro a b ha hb hab
    induction b with
    | zero => omega
    | succ m ih =>
      have h1 : (D.thresh ⟨m, by omega⟩).eval p + 1 ≤ (D.thresh ⟨m + 1, hb⟩).eval p :=
        hsep p hp ⟨m, by omega⟩
      by_cases hEq : a = m
      · subst hEq; linarith
      · exact lt_trans (ih (by omega) (by omega)) (by linarith)
  exact hstep i.val j.val i.isLt j.isLt hij

/-- Membership `g ∈ I_c(p)` of a natural number `g` in the `c`-th parametric interval
`I_c = [d_c(p), d_{c+1}(p))` (for `c < d + 1`) or `I_{d+1} = [d_{d+1}(p), ∞)`. -/
def ThresholdDomain.InInterval {P : Type w} {d : ℕ} [Fintype P]
    (D : ThresholdDomain P d) (p : P → ℕ) (g : ℕ) (c : Fin (d + 2)) : Prop :=
  (D.thresh c).eval p ≤ (g : ℚ) ∧
  ∀ h : c.val + 1 < d + 2, (g : ℚ) < (D.thresh ⟨c.val + 1, h⟩).eval p

theorem ThresholdDomain.inInterval_iff {P : Type w} {d : ℕ} [Fintype P]
    {D : ThresholdDomain P d} {p : P → ℕ} {g : ℕ} {c : Fin (d + 2)} :
    D.InInterval p g c ↔
      (D.thresh c).eval p ≤ (g : ℚ) ∧
      ∀ h : c.val + 1 < d + 2, (g : ℚ) < (D.thresh ⟨c.val + 1, h⟩).eval p :=
  Iff.rfl

theorem ThresholdDomain.inInterval_zero_iff {P : Type w} {d : ℕ} [Fintype P]
    (D : ThresholdDomain P d) (p : P → ℕ) (g : ℕ) :
    D.InInterval p g 0 ↔ g = 0 := by
  constructor
  · rintro ⟨_, hlt⟩
    have h01 : (0 : Fin (d + 2)).val + 1 < d + 2 := by simp
    have h1 := hlt h01
    have h1' : (⟨(0 : Fin (d + 2)).val + 1, h01⟩ : Fin (d + 2)) = 1 := by
      ext; simp
    rw [h1', D.thresh_one, Threshold.eval_one] at h1
    have hg : (g : ℚ) < 1 := h1
    exact_mod_cast (by norm_cast at hg; omega : g = 0)
  · rintro rfl
    refine ⟨?_, fun h => ?_⟩
    · simp [D.thresh_zero]
    · have h1' : (⟨(0 : Fin (d + 2)).val + 1, h⟩ : Fin (d + 2)) = 1 := by
        ext; simp
      rw [h1', D.thresh_one, Threshold.eval_one]
      norm_num

theorem ThresholdDomain.inInterval_unique {P : Type w} {d : ℕ} [Fintype P]
    {D : ThresholdDomain P d} {RC : LIAFormula P} (hord : D.StrictlyOrdered RC)
    {p : P → ℕ} (hp : RC.eval p) {g : ℕ} {c₁ c₂ : Fin (d + 2)}
    (h₁ : D.InInterval p g c₁) (h₂ : D.InInterval p g c₂) : c₁ = c₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hsucc : c₁.val + 1 < d + 2 := by omega
    have hle : (⟨c₁.val + 1, hsucc⟩ : Fin (d + 2)) ≤ c₂ := by
      change c₁.val + 1 ≤ c₂.val; omega
    have hlt1 : (g : ℚ) < (D.thresh ⟨c₁.val + 1, hsucc⟩).eval p := h₁.2 hsucc
    have hle2 : (D.thresh ⟨c₁.val + 1, hsucc⟩).eval p ≤ (D.thresh c₂).eval p := by
      rcases eq_or_lt_of_le hle with hEq | hLt
      · rw [hEq]
      · exact le_of_lt (hord p hp _ _ hLt)
    linarith [h₂.1]
  · have hsucc : c₂.val + 1 < d + 2 := by omega
    have hle : (⟨c₂.val + 1, hsucc⟩ : Fin (d + 2)) ≤ c₁ := by
      change c₂.val + 1 ≤ c₁.val; omega
    have hlt2 : (g : ℚ) < (D.thresh ⟨c₂.val + 1, hsucc⟩).eval p := h₂.2 hsucc
    have hle1 : (D.thresh ⟨c₂.val + 1, hsucc⟩).eval p ≤ (D.thresh c₁).eval p := by
      rcases eq_or_lt_of_le hle with hEq | hLt
      · rw [hEq]
      · exact le_of_lt (hord p hp _ _ hLt)
    linarith [h₁.1]

/-- Computably select the unique interval index `c ∈ Fin (d + 2)` containing `g : ℕ`
at parameter valuation `p`. -/
def ThresholdDomain.abstractVal {P : Type w} {d : ℕ} [Fintype P]
    (D : ThresholdDomain P d) (p : P → ℕ) (g : ℕ) : Fin (d + 2) :=
  let s : Finset (Fin (d + 2)) :=
    Finset.univ.filter fun c => (D.thresh c).eval p ≤ (g : ℚ)
  if h : s.Nonempty then s.max' h else 0

theorem ThresholdDomain.inInterval_abstractVal {P : Type w} {d : ℕ} [Fintype P]
    (D : ThresholdDomain P d) (p : P → ℕ) (g : ℕ) :
    D.InInterval p g (D.abstractVal p g) := by
  unfold ThresholdDomain.abstractVal
  set s : Finset (Fin (d + 2)) :=
    Finset.univ.filter fun c => (D.thresh c).eval p ≤ (g : ℚ)
  have h0mem : (0 : Fin (d + 2)) ∈ s := by
    simp [s, D.thresh_zero]
  have hne : s.Nonempty := ⟨0, h0mem⟩
  rw [dite_eq_left hne]
  have hmem : s.max' hne ∈ s := Finset.max'_mem s hne
  refine ⟨(Finset.mem_filter.mp hmem).2, fun hsucc => ?_⟩
  by_contra hge
  push Not at hge
  have hmem' : (⟨(s.max' hne).val + 1, hsucc⟩ : Fin (d + 2)) ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
  have hle : (⟨(s.max' hne).val + 1, hsucc⟩ : Fin (d + 2)) ≤ s.max' hne :=
    Finset.le_max' s _ hmem'
  have : (s.max' hne).val + 1 ≤ (s.max' hne).val := hle
  omega

theorem ThresholdDomain.abstractVal_eq_iff {P : Type w} {d : ℕ} [Fintype P]
    {D : ThresholdDomain P d} {RC : LIAFormula P} (hord : D.StrictlyOrdered RC)
    {p : P → ℕ} (hp : RC.eval p) (g : ℕ) (c : Fin (d + 2)) :
    D.abstractVal p g = c ↔ D.InInterval p g c := by
  constructor
  · rintro rfl; exact D.inInterval_abstractVal p g
  · intro hc; exact D.inInterval_unique hord hp (D.inInterval_abstractVal p g) hc

theorem ThresholdDomain.abstractVal_zero {P : Type w} {d : ℕ} [Fintype P]
    {D : ThresholdDomain P d} {RC : LIAFormula P} (hord : D.StrictlyOrdered RC)
    {p : P → ℕ} (hp : RC.eval p) :
    D.abstractVal p 0 = 0 :=
  (D.abstractVal_eq_iff hord hp 0 0).mpr ((D.inInterval_zero_iff p 0).mpr rfl)

/-- Next interval `I_c.next` in `𝒟 = {I₀, ..., I_{d+1}}`, clamped at the top interval `I_{d+1}`. -/
@[expose]
def nextInterval {d : ℕ} (c : Fin (d + 2)) : Fin (d + 2) :=
  if h : c.val + 1 < d + 2 then ⟨c.val + 1, h⟩ else c

/-- Previous interval `I_c.previous` in `𝒟 = {I₀, ..., I_{d+1}}`, clamped at `I₀`. -/
@[expose]
def prevInterval {d : ℕ} (c : Fin (d + 2)) : Fin (d + 2) :=
  ⟨c.val - 1, by omega⟩

theorem le_nextInterval {d : ℕ} (c : Fin (d + 2)) : c ≤ nextInterval c := by
  unfold nextInterval
  split_ifs with h
  · change c.val ≤ c.val + 1; omega
  · exact le_rfl

theorem nextInterval_zero {d : ℕ} : nextInterval (0 : Fin (d + 2)) = 1 := by
  ext
  simp [nextInterval]

theorem nextInterval_val_of_lt {d : ℕ} {c : Fin (d + 2)} (h : c.val + 1 < d + 2) :
    (nextInterval c).val = c.val + 1 := by
  simp [nextInterval, h]

theorem nextInterval_of_not_lt {d : ℕ} {c : Fin (d + 2)} (h : ¬ c.val + 1 < d + 2) :
    nextInterval c = c := by
  simp [nextInterval, h]

@[simp]
theorem prevInterval_val {d : ℕ} (c : Fin (d + 2)) :
    (prevInterval c).val = c.val - 1 := rfl

/-- Abstract interval update relation `c' ∈ c ∔ u` with reset flag (`def:abstractCS`,
clauses 1–4 and the `I₀` omission rule). -/
@[expose]
def absIntervalUpdate {d : ℕ} (u : ℤ) (reset : Bool) (c c' : Fin (d + 2)) : Prop :=
  if reset then
    c' = 0
  else if u = 0 then
    c' = c
  else if u = 1 then
    if c = 0 then c' = nextInterval c else c' = c ∨ c' = nextInterval c
  else if u = -1 then
    if c = 0 then c' = 0 else c' = c ∨ c' = prevInterval c
  else
    False

@[simp]
theorem absIntervalUpdate_reset {d : ℕ} (u : ℤ) (c c' : Fin (d + 2)) :
    absIntervalUpdate u true c c' ↔ c' = 0 := by
  simp [absIntervalUpdate]

@[simp]
theorem absIntervalUpdate_zero {d : ℕ} (c c' : Fin (d + 2)) :
    absIntervalUpdate 0 false c c' ↔ c' = c := by
  simp [absIntervalUpdate]

theorem absIntervalUpdate_one {d : ℕ} (c c' : Fin (d + 2)) :
    absIntervalUpdate 1 false c c' ↔
      if c = 0 then c' = nextInterval c else c' = c ∨ c' = nextInterval c := by
  simp [absIntervalUpdate]

theorem absIntervalUpdate_neg_one {d : ℕ} (c c' : Fin (d + 2)) :
    absIntervalUpdate (-1) false c c' ↔
      if c = 0 then c' = 0 else c' = c ∨ c' = prevInterval c := by
  simp [absIntervalUpdate]

theorem absIntervalUpdate_of_ne {d : ℕ} {u : ℤ} (h0 : u ≠ 0) (h1 : u ≠ 1) (hm1 : u ≠ -1)
    (c c' : Fin (d + 2)) : ¬ absIntervalUpdate u false c c' := by
  simp [absIntervalUpdate, h0, h1, hm1]

instance instDecidableAbsIntervalUpdate {d : ℕ} (u : ℤ) (reset : Bool) (c c' : Fin (d + 2)) :
    Decidable (absIntervalUpdate u reset c c') := by
  unfold absIntervalUpdate
  infer_instance

/-- An atomic abstract guard corresponding to `⋁_{c ≥ j} (x̄ = I_c)` (lower) or
`⋁_{c < j} (x̄ = I_c)` (upper) (`def:abstractTA`). -/
inductive AbsGuardAtom (Γ : Type v) (d : ℕ) where
  /-- Abstract lower guard `j ≤ x̄` (disjunction `⋁_{c = j}^{d+1} x̄ = I_c`). -/
  | lower (idx : Fin (d + 2)) (var : Γ) : AbsGuardAtom Γ d
  /-- Abstract upper guard `x̄ < j` (disjunction `⋁_{c = 0}^{j-1} x̄ = I_c`). -/
  | upper (idx : Fin (d + 2)) (var : Γ) : AbsGuardAtom Γ d

instance instDecidableEqAbsGuardAtom {Γ : Type v} {d : ℕ} [DecidableEq Γ] :
    DecidableEq (AbsGuardAtom Γ d) :=
  fun a b => by
    cases a <;> cases b
    · rename_i i₁ x₁ i₂ x₂
      by_cases h : i₁ = i₂ ∧ x₁ = x₂
      · exact isTrue (by rcases h with ⟨rfl, rfl⟩; rfl)
      · exact isFalse (by rintro ⟨⟩; exact h ⟨rfl, rfl⟩)
    · exact isFalse (by rintro ⟨⟩)
    · exact isFalse (by rintro ⟨⟩)
    · rename_i i₁ x₁ i₂ x₂
      by_cases h : i₁ = i₂ ∧ x₁ = x₂
      · exact isTrue (by rcases h with ⟨rfl, rfl⟩; rfl)
      · exact isFalse (by rintro ⟨⟩; exact h ⟨rfl, rfl⟩)

/-- Evaluate an atomic abstract guard against an abstract shared-variable vector `ḡ`. -/
@[expose]
def AbsGuardAtom.eval {Γ : Type v} {d : ℕ}
    (a : AbsGuardAtom Γ d) (g : Γ → Fin (d + 2)) : Prop :=
  match a with
  | .lower j x => j ≤ g x
  | .upper j x => g x < j

@[simp]
theorem AbsGuardAtom.eval_lower {Γ : Type v} {d : ℕ}
    (j : Fin (d + 2)) (x : Γ) (g : Γ → Fin (d + 2)) :
    (AbsGuardAtom.lower j x).eval g ↔ j ≤ g x := Iff.rfl

@[simp]
theorem AbsGuardAtom.eval_upper {Γ : Type v} {d : ℕ}
    (j : Fin (d + 2)) (x : Γ) (g : Γ → Fin (d + 2)) :
    (AbsGuardAtom.upper j x).eval g ↔ g x < j := Iff.rfl

instance instDecidableAbsGuardAtomEval {Γ : Type v} {d : ℕ}
    (a : AbsGuardAtom Γ d) (g : Γ → Fin (d + 2)) : Decidable (a.eval g) := by
  cases a <;> unfold AbsGuardAtom.eval <;> infer_instance

/-- Evaluate a conjunction of atomic abstract guards `φ̄` against `ḡ`. -/
@[expose]
def AbsGuard.eval {Γ : Type v} {d : ℕ}
    (φ : List (AbsGuardAtom Γ d)) (g : Γ → Fin (d + 2)) : Prop :=
  ∀ a ∈ φ, a.eval g

instance instDecidableAbsGuardEval {Γ : Type v} {d : ℕ}
    (φ : List (AbsGuardAtom Γ d)) (g : Γ → Fin (d + 2)) : Decidable (AbsGuard.eval φ g) := by
  unfold AbsGuard.eval
  infer_instance

/-- An abstract rule `r̄ = (from, to, φ̄, uv, τ)` (`def:abstractTA`). -/
@[ext]
structure AbsRule (L : Type u) (Γ : Type v) (d : ℕ) where
  /-- Source location `from ∈ L`. -/
  fromLoc : L
  /-- Target location `to ∈ L`. -/
  toLoc : L
  /-- Abstract guard `φ̄`. -/
  guard : List (AbsGuardAtom Γ d)
  /-- Update vector `uv ∈ ℤ^|Γ|`. -/
  update : Γ → ℤ
  /-- Reset set `τ ⊆ Γ`. -/
  resets : Finset Γ

instance instDecidableEqAbsRule {L : Type u} {Γ : Type v} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] : DecidableEq (AbsRule L Γ d) :=
  fun a b =>
    if h : a.fromLoc = b.fromLoc ∧ a.toLoc = b.toLoc ∧ a.guard = b.guard ∧
        a.update = b.update ∧ a.resets = b.resets then
      isTrue (AbsRule.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
    else
      isFalse (fun hab => h (hab ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩))

/-- An abstract threshold automaton `Ā = (L, ℐ, Γ̄, ℛ̄)` over `d + 2` abstract intervals
(`def:abstractTA`). -/
@[ext]
structure AbsThresholdAutomaton (L : Type u) (Γ : Type v) (d : ℕ) where
  /-- Initial locations `ℐ ⊆ L`. -/
  initLocs : Finset L
  /-- Finite set of abstract rules `ℛ̄`. -/
  rules : Finset (AbsRule L Γ d)

/-- Monotonicity of an abstract threshold automaton: nonnegative updates and no resets
(hypothesis of Theorems `th:ParamCC-Term` and `th:ParamMC-Term`). -/
def AbsThresholdAutomaton.IsMonotone {L : Type u} {Γ : Type v} {d : ℕ}
    (A : AbsThresholdAutomaton L Γ d) : Prop :=
  ∀ r ∈ A.rules, (∀ x : Γ, 0 ≤ r.update x) ∧ r.resets = ∅

theorem AbsThresholdAutomaton.isMonotone_iff {L : Type u} {Γ : Type v} {d : ℕ}
    {A : AbsThresholdAutomaton L Γ d} :
    A.IsMonotone ↔ ∀ r ∈ A.rules, (∀ x : Γ, 0 ≤ r.update x) ∧ r.resets = ∅ :=
  Iff.rfl

/-- A `ThresholdDomain D` covers a concrete TA `A` if every threshold occurring in any rule's
guard appears in `D.thresh`. -/
def ThresholdDomain.CoversTA {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    (D : ThresholdDomain P d) (A : ThresholdAutomaton L Γ P) : Prop :=
  ∀ r ∈ A.rules, ∀ a ∈ r.guard, ∃ j : Fin (d + 2), D.thresh j = a.threshold

theorem ThresholdDomain.coversTA_iff {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    {D : ThresholdDomain P d} {A : ThresholdAutomaton L Γ P} :
    D.CoversTA A ↔ ∀ r ∈ A.rules, ∀ a ∈ r.guard, ∃ j : Fin (d + 2), D.thresh j = a.threshold :=
  Iff.rfl

/-- Look up the index of a threshold `θ` in `D.thresh` (returning `0` if absent). -/
def ThresholdDomain.indexOf {P : Type w} {d : ℕ} [Fintype P]
    (D : ThresholdDomain P d) (θ : Threshold P) : Fin (d + 2) :=
  let s : Finset (Fin (d + 2)) := Finset.univ.filter fun j => D.thresh j = θ
  if h : s.Nonempty then s.min' h else 0

theorem ThresholdDomain.thresh_indexOf {P : Type w} {d : ℕ} [Fintype P]
    {D : ThresholdDomain P d} {θ : Threshold P} (h : ∃ j : Fin (d + 2), D.thresh j = θ) :
    D.thresh (D.indexOf θ) = θ := by
  unfold ThresholdDomain.indexOf
  obtain ⟨j, hj⟩ := h
  have hne : (Finset.univ.filter fun i : Fin (d + 2) => D.thresh i = θ).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  rw [dite_eq_left hne]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

/-- Abstract a concrete guard atom using `D.indexOf`. -/
@[expose]
def ThresholdDomain.absGuardAtom {Γ : Type v} {P : Type w} {d : ℕ} [Fintype P]
    (D : ThresholdDomain P d) : GuardAtom Γ P → AbsGuardAtom Γ d
  | .lower θ x => .lower (D.indexOf θ) x
  | .upper θ x => .upper (D.indexOf θ) x

@[simp]
theorem ThresholdDomain.absGuardAtom_lower {Γ : Type v} {P : Type w} {d : ℕ} [Fintype P]
    (D : ThresholdDomain P d) (θ : Threshold P) (x : Γ) :
    D.absGuardAtom (.lower θ x) = .lower (D.indexOf θ) x := rfl

@[simp]
theorem ThresholdDomain.absGuardAtom_upper {Γ : Type v} {P : Type w} {d : ℕ} [Fintype P]
    (D : ThresholdDomain P d) (θ : Threshold P) (x : Γ) :
    D.absGuardAtom (.upper θ x) = .upper (D.indexOf θ) x := rfl

/-- Abstract a concrete guard conjunction using `D`. -/
@[expose]
def ThresholdDomain.absGuard {Γ : Type v} {P : Type w} {d : ℕ} [Fintype P]
    (D : ThresholdDomain P d) (φ : List (GuardAtom Γ P)) : List (AbsGuardAtom Γ d) :=
  φ.map D.absGuardAtom

@[simp]
theorem ThresholdDomain.absGuard_nil {Γ : Type v} {P : Type w} {d : ℕ} [Fintype P]
    (D : ThresholdDomain P d) : D.absGuard ([] : List (GuardAtom Γ P)) = [] := rfl

@[simp]
theorem ThresholdDomain.absGuard_cons {Γ : Type v} {P : Type w} {d : ℕ} [Fintype P]
    (D : ThresholdDomain P d) (a : GuardAtom Γ P) (φ : List (GuardAtom Γ P)) :
    D.absGuard (a :: φ) = D.absGuardAtom a :: D.absGuard φ := rfl

/-- Abstract a concrete rule `r` using `D` (`def:abstractTA`). -/
@[expose, simps]
def ThresholdDomain.absRule {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ} [Fintype P]
    (D : ThresholdDomain P d) (r : Rule L Γ P) : AbsRule L Γ d where
  fromLoc := r.fromLoc
  toLoc := r.toLoc
  guard := D.absGuard r.guard
  update := r.update
  resets := r.resets

/-- Construct the abstract threshold automaton `Ā` of a concrete TA `A` with respect to
threshold domain `D` (`def:abstractTA`). -/
@[expose, simps]
def ThresholdAutomaton.toAbsTA {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    (A : ThresholdAutomaton L Γ P) (D : ThresholdDomain P d) : AbsThresholdAutomaton L Γ d where
  initLocs := A.initLocs
  rules := A.rules.image D.absRule

theorem ThresholdDomain.absGuardAtom_eval_iff {Γ : Type v} {P : Type w} {d : ℕ} [Fintype P]
    {D : ThresholdDomain P d} {RC : LIAFormula P} (hord : D.StrictlyOrdered RC)
    {p : P → ℕ} (hp : RC.eval p) {g : Γ → ℕ} {g' : Γ → Fin (d + 2)}
    (hin : ∀ x, D.InInterval p (g x) (g' x))
    {a : GuardAtom Γ P} (hcov : ∃ j, D.thresh j = a.threshold) :
    (D.absGuardAtom a).eval g' ↔ a.eval p g := by
  have hidx : D.thresh (D.indexOf a.threshold) = a.threshold := D.thresh_indexOf hcov
  cases a with
  | lower θ x =>
    simp only [ThresholdDomain.absGuardAtom, AbsGuardAtom.eval, GuardAtom.eval]
    set j : Fin (d + 2) := D.indexOf θ
    have hθ : D.thresh j = θ := hidx
    rw [← hθ]
    constructor
    · intro hle
      have h1 : (D.thresh j).eval p ≤ (D.thresh (g' x)).eval p := by
        rcases eq_or_lt_of_le hle with hEq | hLt
        · rw [hEq]
        · exact le_of_lt (hord p hp _ _ hLt)
      exact le_trans h1 (hin x).1
    · intro hle
      by_contra hlt
      push Not at hlt
      have hsucc : (g' x).val + 1 < d + 2 := by omega
      have h1 : (g x : ℚ) < (D.thresh ⟨(g' x).val + 1, hsucc⟩).eval p := (hin x).2 hsucc
      have h2 : (D.thresh ⟨(g' x).val + 1, hsucc⟩).eval p ≤ (D.thresh j).eval p := by
        have hle' : (⟨(g' x).val + 1, hsucc⟩ : Fin (d + 2)) ≤ j := by
          change (g' x).val + 1 ≤ j.val; omega
        rcases eq_or_lt_of_le hle' with hEq | hLt
        · rw [hEq]
        · exact le_of_lt (hord p hp _ _ hLt)
      linarith
  | upper θ x =>
    simp only [ThresholdDomain.absGuardAtom, AbsGuardAtom.eval, GuardAtom.eval]
    set j : Fin (d + 2) := D.indexOf θ
    have hθ : D.thresh j = θ := hidx
    rw [← hθ]
    constructor
    · intro hlt
      have hsucc : (g' x).val + 1 < d + 2 := by omega
      have h1 : (g x : ℚ) < (D.thresh ⟨(g' x).val + 1, hsucc⟩).eval p := (hin x).2 hsucc
      have h2 : (D.thresh ⟨(g' x).val + 1, hsucc⟩).eval p ≤ (D.thresh j).eval p := by
        have hle' : (⟨(g' x).val + 1, hsucc⟩ : Fin (d + 2)) ≤ j := by
          change (g' x).val + 1 ≤ j.val; omega
        rcases eq_or_lt_of_le hle' with hEq | hLt
        · rw [hEq]
        · exact le_of_lt (hord p hp _ _ hLt)
      linarith
    · intro hlt
      by_contra hle
      push Not at hle
      have h1 : (D.thresh j).eval p ≤ (D.thresh (g' x)).eval p := by
        rcases eq_or_lt_of_le hle with hEq | hLt
        · rw [hEq]
        · exact le_of_lt (hord p hp _ _ hLt)
      linarith [(hin x).1]

theorem ThresholdDomain.absGuard_eval_iff {Γ : Type v} {P : Type w} {d : ℕ} [Fintype P]
    {D : ThresholdDomain P d} {RC : LIAFormula P} (hord : D.StrictlyOrdered RC)
    {p : P → ℕ} (hp : RC.eval p) {g : Γ → ℕ} {g' : Γ → Fin (d + 2)}
    (hin : ∀ x, D.InInterval p (g x) (g' x))
    {φ : List (GuardAtom Γ P)} (hcov : ∀ a ∈ φ, ∃ j, D.thresh j = a.threshold) :
    AbsGuard.eval (D.absGuard φ) g' ↔ Guard.eval φ p g := by
  simp only [AbsGuard.eval, ThresholdDomain.absGuard, List.mem_map, Guard.eval]
  constructor
  · intro h a ha
    exact (D.absGuardAtom_eval_iff hord hp hin (hcov a ha)).mp (h _ ⟨a, ha, rfl⟩)
  · rintro h _ ⟨a, ha, rfl⟩
    exact (D.absGuardAtom_eval_iff hord hp hin (hcov a ha)).mpr (h a ha)

/-! ### Abstract Counter Systems (`def:abstractCS`) -/

/-- An abstract configuration `σ̄ = (k, ḡ)` of `ACS(Ā)` (`def:abstractCS`). -/
@[ext]
structure AbsConfig (L : Type u) (Γ : Type v) (d : ℕ) where
  /-- Process counters `k : L → ℕ`. -/
  k : L → ℕ
  /-- Abstract shared-variable intervals `ḡ : Γ → Fin (d + 2)`. -/
  g : Γ → Fin (d + 2)

instance instDecidableEqAbsConfig {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [Fintype Γ] : DecidableEq (AbsConfig L Γ d) :=
  fun a b =>
    if h : a.k = b.k ∧ a.g = b.g then
      isTrue (AbsConfig.ext h.1 h.2)
    else
      isFalse (fun hab => h (hab ▸ ⟨rfl, rfl⟩))

/-- The WSTS partial order `≲` on abstract configurations (`lem:abcsWSTS`):
`(k, ḡ) ≲ (k', ḡ') ↔ k ≤ k' ∧ ḡ = ḡ'`. -/
instance instPartialOrderAbsConfig {L : Type u} {Γ : Type v} {d : ℕ} :
    PartialOrder (AbsConfig L Γ d) where
  le σ₁ σ₂ := (∀ l : L, σ₁.k l ≤ σ₂.k l) ∧ σ₁.g = σ₂.g
  le_refl σ := ⟨fun _ => le_rfl, rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨fun l => le_trans (h₁₂.1 l) (h₂₃.1 l), h₁₂.2.trans h₂₃.2⟩
  le_antisymm _ _ h₁₂ h₂₁ := AbsConfig.ext (funext fun l => le_antisymm (h₁₂.1 l) (h₂₁.1 l)) h₁₂.2

theorem AbsConfig.le_iff {L : Type u} {Γ : Type v} {d : ℕ} {σ₁ σ₂ : AbsConfig L Γ d} :
    σ₁ ≤ σ₂ ↔ (∀ l : L, σ₁.k l ≤ σ₂.k l) ∧ σ₁.g = σ₂.g :=
  Iff.rfl

instance instDecidableLEAbsConfig {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [Fintype Γ] : DecidableRel (· ≤ · : AbsConfig L Γ d → AbsConfig L Γ d → Prop) :=
  fun σ₁ σ₂ => inferInstanceAs (Decidable ((∀ l : L, σ₁.k l ≤ σ₂.k l) ∧ σ₁.g = σ₂.g))

/-- Initial abstract configurations `Σ̄₀` (`def:abstractCS`). -/
@[expose]
def IsInitialAbsConfig {L : Type u} {Γ : Type v} {d : ℕ}
    (A : AbsThresholdAutomaton L Γ d) (σ : AbsConfig L Γ d) : Prop :=
  (∀ x : Γ, σ.g x = 0) ∧ (∀ l : L, l ∉ A.initLocs → σ.k l = 0)

instance instDecidableIsInitialAbsConfig {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ]
    (A : AbsThresholdAutomaton L Γ d) (σ : AbsConfig L Γ d) :
    Decidable (IsInitialAbsConfig A σ) := by
  unfold IsInitialAbsConfig
  infer_instance

/-- Shared-variable transition relation `ḡ' ∈ ḡ ∔ r̄.uv` (with resets `r̄.τ`). -/
@[expose]
def absSharedStep {L : Type u} {Γ : Type v} {d : ℕ} [DecidableEq Γ]
    (r : AbsRule L Γ d) (g g' : Γ → Fin (d + 2)) : Prop :=
  ∀ x : Γ, absIntervalUpdate (r.update x) (decide (x ∈ r.resets)) (g x) (g' x)

instance instDecidableAbsSharedStep {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype Γ] [DecidableEq Γ] (r : AbsRule L Γ d) (g g' : Γ → Fin (d + 2)) :
    Decidable (absSharedStep r g g') := by
  unfold absSharedStep
  infer_instance

/-- The abstract counter system `ACS(Ā)` as a `Cslib.LTS` (`def:abstractCS`). -/
def absCounterSystem {L : Type u} {Γ : Type v} {d : ℕ} [DecidableEq L] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) :
    Cslib.LTS (AbsConfig L Γ d) (AbsRule L Γ d) where
  Tr σ r σ' :=
    r ∈ A.rules ∧
    counterStep σ.k σ'.k r.fromLoc r.toLoc ∧
    AbsGuard.eval r.guard σ.g ∧
    absSharedStep r σ.g σ'.g

theorem absCounterSystem_tr_iff {L : Type u} {Γ : Type v} {d : ℕ} [DecidableEq L] [DecidableEq Γ]
    {A : AbsThresholdAutomaton L Γ d} {σ σ' : AbsConfig L Γ d} {r : AbsRule L Γ d} :
    (absCounterSystem A).Tr σ r σ' ↔
      r ∈ A.rules ∧
      counterStep σ.k σ'.k r.fromLoc r.toLoc ∧
      AbsGuard.eval r.guard σ.g ∧
      absSharedStep r σ.g σ'.g :=
  Iff.rfl

/-- An abstract path in `ACS(Ā)` starting from an initial abstract configuration `σ̄₀ ∈ Σ̄₀`
(`def:abstractCS`, "Paths of `ACS`"). -/
def ACSPath {L : Type u} {Γ : Type v} {d : ℕ} [DecidableEq L] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d)
    (σ₀ : AbsConfig L Γ d) (rs : List (AbsRule L Γ d)) (σₘ : AbsConfig L Γ d)
    (ss : List (AbsConfig L Γ d)) : Prop :=
  IsInitialAbsConfig A σ₀ ∧ (absCounterSystem A).Execution σ₀ rs σₘ ss

theorem acsPath_iff {L : Type u} {Γ : Type v} {d : ℕ} [DecidableEq L] [DecidableEq Γ]
    {A : AbsThresholdAutomaton L Γ d} {σ₀ σₘ : AbsConfig L Γ d}
    {rs : List (AbsRule L Γ d)} {ss : List (AbsConfig L Γ d)} :
    ACSPath A σ₀ rs σₘ ss ↔
      IsInitialAbsConfig A σ₀ ∧ (absCounterSystem A).Execution σ₀ rs σₘ ss :=
  Iff.rfl

/-- Reachability of an abstract configuration in `ACS(Ā)` from `Σ̄₀`. -/
def ReachableACS {L : Type u} {Γ : Type v} {d : ℕ} [DecidableEq L] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (σ : AbsConfig L Γ d) : Prop :=
  ∃ σ₀ rs, IsInitialAbsConfig A σ₀ ∧ (absCounterSystem A).MTr σ₀ rs σ

theorem reachableACS_iff {L : Type u} {Γ : Type v} {d : ℕ} [DecidableEq L] [DecidableEq Γ]
    {A : AbsThresholdAutomaton L Γ d} {σ : AbsConfig L Γ d} :
    ReachableACS A σ ↔ ∃ σ₀ rs, IsInitialAbsConfig A σ₀ ∧ (absCounterSystem A).MTr σ₀ rs σ :=
  Iff.rfl

theorem reachableACS_iff_exists_path {L : Type u} {Γ : Type v} {d : ℕ}
    [DecidableEq L] [DecidableEq Γ] {A : AbsThresholdAutomaton L Γ d} {σ : AbsConfig L Γ d} :
    ReachableACS A σ ↔ ∃ σ₀ rs ss, ACSPath A σ₀ rs σ ss := by
  constructor
  · rintro ⟨σ₀, rs, hinit, hmtr⟩
    obtain ⟨ss, hex⟩ := Cslib.LTS.Execution.of_mTr hmtr
    exact ⟨σ₀, rs, ss, hinit, hex⟩
  · rintro ⟨σ₀, rs, ss, hinit, hex⟩
    exact ⟨σ₀, rs, hinit, hex.to_mTr⟩

/-! ### `(0, 1)`-Counter Systems (`sec:01-abstraction`, `apx:zcscover`) -/

/-- A `(0, 1)`-configuration `σ^z = (k^z, ḡ)` of `ZCS(Ā)` (`sec:01-abstraction`).
`k l = true` represents `1` (at least one process at `l`), and `k l = false` represents `0`. -/
@[ext]
structure ZConfig (L : Type u) (Γ : Type v) (d : ℕ) where
  /-- Boolean occupancy vector `k^z : L → Bool`. -/
  k : L → Bool
  /-- Abstract shared-variable intervals `ḡ : Γ → Fin (d + 2)`. -/
  g : Γ → Fin (d + 2)

instance instDecidableEqZConfig {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [Fintype Γ] : DecidableEq (ZConfig L Γ d) :=
  fun a b =>
    if h : a.k = b.k ∧ a.g = b.g then
      isTrue (ZConfig.ext h.1 h.2)
    else
      isFalse (fun hab => h (hab ▸ ⟨rfl, rfl⟩))

/-- Equivalence between `ZConfig L Γ d` and `(L → Bool) × (Γ → Fin (d + 2))`. -/
def ZConfig.equivProd (L : Type u) (Γ : Type v) (d : ℕ) :
    ZConfig L Γ d ≃ (L → Bool) × (Γ → Fin (d + 2)) where
  toFun σ := (σ.k, σ.g)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeZConfig {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ] : Fintype (ZConfig L Γ d) :=
  Fintype.ofEquiv _ (ZConfig.equivProd L Γ d).symm

/-- The componentwise order `≲^z` on `(0, 1)`-configurations (Appendix C `apx:zcscover`):
`(k^z, ḡ) ≲^z (k^z', ḡ') ↔ k^z ≤ k^z' ∧ ḡ = ḡ'`. -/
instance instPartialOrderZConfig {L : Type u} {Γ : Type v} {d : ℕ} :
    PartialOrder (ZConfig L Γ d) where
  le σ₁ σ₂ := (∀ l : L, σ₁.k l ≤ σ₂.k l) ∧ σ₁.g = σ₂.g
  le_refl σ := ⟨fun _ => le_rfl, rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨fun l => le_trans (h₁₂.1 l) (h₂₃.1 l), h₁₂.2.trans h₂₃.2⟩
  le_antisymm _ _ h₁₂ h₂₁ := ZConfig.ext (funext fun l => le_antisymm (h₁₂.1 l) (h₂₁.1 l)) h₁₂.2

theorem ZConfig.le_iff {L : Type u} {Γ : Type v} {d : ℕ} {σ₁ σ₂ : ZConfig L Γ d} :
    σ₁ ≤ σ₂ ↔ (∀ l : L, σ₁.k l ≤ σ₂.k l) ∧ σ₁.g = σ₂.g :=
  Iff.rfl

instance instDecidableLEZConfig {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [Fintype Γ] : DecidableRel (· ≤ · : ZConfig L Γ d → ZConfig L Γ d → Prop) :=
  fun σ₁ σ₂ => inferInstanceAs (Decidable ((∀ l : L, σ₁.k l ≤ σ₂.k l) ∧ σ₁.g = σ₂.g))

/-- Initial `(0, 1)`-configurations `Σ₀^z` (`sec:01-abstraction`). -/
@[expose]
def IsInitialZConfig {L : Type u} {Γ : Type v} {d : ℕ}
    (A : AbsThresholdAutomaton L Γ d) (σ : ZConfig L Γ d) : Prop :=
  (∀ x : Γ, σ.g x = 0) ∧ (∀ l : L, σ.k l = true → l ∈ A.initLocs)

instance instDecidableIsInitialZConfig {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ]
    (A : AbsThresholdAutomaton L Γ d) (σ : ZConfig L Γ d) :
    Decidable (IsInitialZConfig A σ) := by
  unfold IsInitialZConfig
  infer_instance

/-- Boolean occupancy step for a rule moving from `fromLoc` to `toLoc` (`sec:01-abstraction`):
`fromLoc` must be occupied (`true`), `toLoc` becomes occupied (`true`), `fromLoc` may become
`false` or stay `true` (when `fromLoc ≠ toLoc`), and all other locations are unchanged. -/
@[expose]
def zCounterStep {L : Type u} (k k' : L → Bool) (fromLoc toLoc : L) : Prop :=
  k fromLoc = true ∧
  k' toLoc = true ∧
  ∀ l : L, l ≠ fromLoc → l ≠ toLoc → k' l = k l

instance instDecidableZCounterStep {L : Type u} [Fintype L] [DecidableEq L]
    (k k' : L → Bool) (fromLoc toLoc : L) : Decidable (zCounterStep k k' fromLoc toLoc) := by
  unfold zCounterStep
  infer_instance

/-- The `(0, 1)`-counter system `ZCS(Ā)` as a `Cslib.LTS` (`sec:01-abstraction`). -/
def zCounterSystem {L : Type u} {Γ : Type v} {d : ℕ} [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) :
    Cslib.LTS (ZConfig L Γ d) (AbsRule L Γ d) where
  Tr σ r σ' :=
    r ∈ A.rules ∧
    zCounterStep σ.k σ'.k r.fromLoc r.toLoc ∧
    AbsGuard.eval r.guard σ.g ∧
    absSharedStep r σ.g σ'.g

theorem zCounterSystem_tr_iff {L : Type u} {Γ : Type v} {d : ℕ} [DecidableEq Γ]
    {A : AbsThresholdAutomaton L Γ d} {σ σ' : ZConfig L Γ d} {r : AbsRule L Γ d} :
    (zCounterSystem A).Tr σ r σ' ↔
      r ∈ A.rules ∧
      zCounterStep σ.k σ'.k r.fromLoc r.toLoc ∧
      AbsGuard.eval r.guard σ.g ∧
      absSharedStep r σ.g σ'.g :=
  Iff.rfl

instance instDecidableZCounterSystemTr {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (σ : ZConfig L Γ d) (r : AbsRule L Γ d)
    (σ' : ZConfig L Γ d) : Decidable ((zCounterSystem A).Tr σ r σ') := by
  rw [zCounterSystem_tr_iff]
  infer_instance

/-- A path in `ZCS(Ā)` starting from an initial `(0, 1)`-configuration `σ₀^z ∈ Σ₀^z`. -/
def ZCSPath {L : Type u} {Γ : Type v} {d : ℕ} [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d)
    (σ₀ : ZConfig L Γ d) (rs : List (AbsRule L Γ d)) (σₘ : ZConfig L Γ d)
    (ss : List (ZConfig L Γ d)) : Prop :=
  IsInitialZConfig A σ₀ ∧ (zCounterSystem A).Execution σ₀ rs σₘ ss

theorem zcsPath_iff {L : Type u} {Γ : Type v} {d : ℕ} [DecidableEq Γ]
    {A : AbsThresholdAutomaton L Γ d} {σ₀ σₘ : ZConfig L Γ d}
    {rs : List (AbsRule L Γ d)} {ss : List (ZConfig L Γ d)} :
    ZCSPath A σ₀ rs σₘ ss ↔
      IsInitialZConfig A σ₀ ∧ (zCounterSystem A).Execution σ₀ rs σₘ ss :=
  Iff.rfl

/-- Reachability of a `(0, 1)`-configuration in `ZCS(Ā)` from `Σ₀^z`. -/
def ReachableZCS {L : Type u} {Γ : Type v} {d : ℕ} [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (σ : ZConfig L Γ d) : Prop :=
  ∃ σ₀ rs, IsInitialZConfig A σ₀ ∧ (zCounterSystem A).MTr σ₀ rs σ

theorem reachableZCS_iff {L : Type u} {Γ : Type v} {d : ℕ} [DecidableEq Γ]
    {A : AbsThresholdAutomaton L Γ d} {σ : ZConfig L Γ d} :
    ReachableZCS A σ ↔ ∃ σ₀ rs, IsInitialZConfig A σ₀ ∧ (zCounterSystem A).MTr σ₀ rs σ :=
  Iff.rfl

theorem reachableZCS_iff_exists_path {L : Type u} {Γ : Type v} {d : ℕ} [DecidableEq Γ]
    {A : AbsThresholdAutomaton L Γ d} {σ : ZConfig L Γ d} :
    ReachableZCS A σ ↔ ∃ σ₀ rs ss, ZCSPath A σ₀ rs σ ss := by
  constructor
  · rintro ⟨σ₀, rs, hinit, hmtr⟩
    obtain ⟨ss, hex⟩ := Cslib.LTS.Execution.of_mTr hmtr
    exact ⟨σ₀, rs, ss, hinit, hex⟩
  · rintro ⟨σ₀, rs, ss, hinit, hex⟩
    exact ⟨σ₀, rs, hinit, hex.to_mTr⟩

/-- Project an abstract configuration `σ̄ = (k, ḡ)` to its `(0, 1)`-abstraction
`σ^z = (k > 0, ḡ)`. -/
@[expose]
def AbsConfig.toZConfig {L : Type u} {Γ : Type v} {d : ℕ}
    (σ : AbsConfig L Γ d) : ZConfig L Γ d where
  k l := decide (0 < σ.k l)
  g := σ.g

@[simp]
theorem AbsConfig.toZConfig_k {L : Type u} {Γ : Type v} {d : ℕ}
    (σ : AbsConfig L Γ d) (l : L) : σ.toZConfig.k l = decide (0 < σ.k l) := rfl

@[simp]
theorem AbsConfig.toZConfig_g {L : Type u} {Γ : Type v} {d : ℕ}
    (σ : AbsConfig L Γ d) : σ.toZConfig.g = σ.g := rfl

/-! ### Specifications (`sec:specs`: `def:gen-coverability`, `def:coverability`,
`def:reachability`) -/

/-- A general coverability specification `Σ_spec ⊆ Σ` (`def:gen-coverability`). -/
abbrev GenCoverSpec (L : Type u) (Γ : Type v) (P : Type w) := Set (Config L Γ P)

/-- A (non-general) coverability specification `L_spec = L_{>0} ⊆ L` (`def:coverability`). -/
abbrev CoverSpec (L : Type u) := Finset L

/-- A reachability specification `L_spec = (L_{=0}, L_{>0})` (`def:reachability`). -/
@[ext]
structure ReachSpec (L : Type u) where
  /-- Locations required to be empty (`L_{=0}`). -/
  zeroLocs : Finset L
  /-- Locations required to be occupied (`L_{>0}`). -/
  posLocs : Finset L

/-- Embed a coverability specification `L_{>0}` as a reachability specification `(∅, L_{>0})`
(Appendix C `apx:zcscover`). -/
@[expose]
def CoverSpec.toReachSpec {L : Type u} (Lpos : CoverSpec L) : ReachSpec L where
  zeroLocs := ∅
  posLocs := Lpos

/-- A counter vector `k : L → ℕ` covers a general coverability specification `Σ_spec`
(`def:gen-coverability`). -/
def CoversSpec {L : Type u} {Γ : Type v} {P : Type w}
    (spec : GenCoverSpec L Γ P) (k : L → ℕ) : Prop :=
  ∃ σ_spec ∈ spec, ∀ l : L, σ_spec.k l ≤ k l

theorem coversSpec_iff {L : Type u} {Γ : Type v} {P : Type w}
    {spec : GenCoverSpec L Γ P} {k : L → ℕ} :
    CoversSpec spec k ↔ ∃ σ_spec ∈ spec, ∀ l : L, σ_spec.k l ≤ k l :=
  Iff.rfl

/-- A counter vector `k : L → ℕ` satisfies a coverability specification `L_{>0}`
(`def:coverability`). -/
def SatisfiesCover {L : Type u} (Lpos : CoverSpec L) (k : L → ℕ) : Prop :=
  ∀ l ∈ Lpos, 0 < k l

theorem satisfiesCover_iff {L : Type u} {Lpos : CoverSpec L} {k : L → ℕ} :
    SatisfiesCover Lpos k ↔ ∀ l ∈ Lpos, 0 < k l :=
  Iff.rfl

/-- A counter vector `k : L → ℕ` satisfies a reachability specification `(L_{=0}, L_{>0})`
(`def:reachability`). -/
def SatisfiesReach {L : Type u} (spec : ReachSpec L) (k : L → ℕ) : Prop :=
  (∀ l ∈ spec.zeroLocs, k l = 0) ∧ (∀ l ∈ spec.posLocs, 0 < k l)

theorem satisfiesReach_iff {L : Type u} {spec : ReachSpec L} {k : L → ℕ} :
    SatisfiesReach spec k ↔ (∀ l ∈ spec.zeroLocs, k l = 0) ∧ (∀ l ∈ spec.posLocs, 0 < k l) :=
  Iff.rfl

/-- A `(0, 1)`-counter vector `k^z : L → Bool` satisfies a reachability specification
(`sec:01-abstraction`). -/
@[expose]
def SatisfiesReachZ {L : Type u} (spec : ReachSpec L) (k : L → Bool) : Prop :=
  (∀ l ∈ spec.zeroLocs, k l = false) ∧ (∀ l ∈ spec.posLocs, k l = true)

instance instDecidableSatisfiesReachZ {L : Type u} (spec : ReachSpec L) (k : L → Bool) :
    Decidable (SatisfiesReachZ spec k) := by
  unfold SatisfiesReachZ
  infer_instance

/-- A `(0, 1)`-counter vector `k^z : L → Bool` satisfies a coverability specification
(Appendix C `apx:zcscover`). -/
def SatisfiesCoverZ {L : Type u} (Lpos : CoverSpec L) (k : L → Bool) : Prop :=
  ∀ l ∈ Lpos, k l = true

theorem satisfiesCoverZ_iff {L : Type u} {Lpos : CoverSpec L} {k : L → Bool} :
    SatisfiesCoverZ Lpos k ↔ ∀ l ∈ Lpos, k l = true :=
  Iff.rfl

theorem satisfiesReach_toReachSpec_iff {L : Type u} (Lpos : CoverSpec L) (k : L → ℕ) :
    SatisfiesReach Lpos.toReachSpec k ↔ SatisfiesCover Lpos k := by
  simp [SatisfiesReach, SatisfiesCover, CoverSpec.toReachSpec]

theorem satisfiesReachZ_toReachSpec_iff {L : Type u} (Lpos : CoverSpec L) (k : L → Bool) :
    SatisfiesReachZ Lpos.toReachSpec k ↔ SatisfiesCoverZ Lpos k := by
  simp [SatisfiesReachZ, SatisfiesCoverZ, CoverSpec.toReachSpec]

theorem satisfiesReachZ_toZConfig_iff {L : Type u} {Γ : Type v} {d : ℕ}
    (spec : ReachSpec L) (σ : AbsConfig L Γ d) :
    SatisfiesReachZ spec σ.toZConfig.k ↔ SatisfiesReach spec σ.k := by
  simp only [SatisfiesReachZ, SatisfiesReach, AbsConfig.toZConfig_k, decide_eq_false_iff_not,
    decide_eq_true_eq, Nat.not_lt, Nat.le_zero]

theorem satisfiesCoverZ_toZConfig_iff {L : Type u} {Γ : Type v} {d : ℕ}
    (Lpos : CoverSpec L) (σ : AbsConfig L Γ d) :
    SatisfiesCoverZ Lpos σ.toZConfig.k ↔ SatisfiesCover Lpos σ.k := by
  simp only [SatisfiesCoverZ, SatisfiesCover, AbsConfig.toZConfig_k, decide_eq_true_eq]

/-- `CS(A)` satisfies a general coverability specification `Σ_spec` (`def:gen-coverability`). -/
def CSCoversSpec {L : Type u} {Γ : Type v} {P : Type w}
    [DecidableEq L] [Fintype P] (A : ThresholdAutomaton L Γ P) (N : (P → ℕ) → ℕ)
    (spec : GenCoverSpec L Γ P) : Prop :=
  ∃ σ, ReachableCS A N σ ∧ CoversSpec spec σ.k

theorem csCoversSpec_iff {L : Type u} {Γ : Type v} {P : Type w}
    [DecidableEq L] [Fintype P] {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ}
    {spec : GenCoverSpec L Γ P} :
    CSCoversSpec A N spec ↔ ∃ σ, ReachableCS A N σ ∧ CoversSpec spec σ.k :=
  Iff.rfl

/-- `CS(A)` satisfies a coverability specification `L_{>0}` (`def:coverability`). -/
def CSSatisfiesCover {L : Type u} {Γ : Type v} {P : Type w}
    [DecidableEq L] [Fintype P] (A : ThresholdAutomaton L Γ P) (N : (P → ℕ) → ℕ)
    (Lpos : CoverSpec L) : Prop :=
  ∃ σ, ReachableCS A N σ ∧ SatisfiesCover Lpos σ.k

theorem csSatisfiesCover_iff {L : Type u} {Γ : Type v} {P : Type w}
    [DecidableEq L] [Fintype P] {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ}
    {Lpos : CoverSpec L} :
    CSSatisfiesCover A N Lpos ↔ ∃ σ, ReachableCS A N σ ∧ SatisfiesCover Lpos σ.k :=
  Iff.rfl

/-- `CS(A)` satisfies a reachability specification `L_spec` (`def:reachability`). -/
def CSSatisfiesReach {L : Type u} {Γ : Type v} {P : Type w}
    [DecidableEq L] [Fintype P] (A : ThresholdAutomaton L Γ P) (N : (P → ℕ) → ℕ)
    (spec : ReachSpec L) : Prop :=
  ∃ σ, ReachableCS A N σ ∧ SatisfiesReach spec σ.k

theorem csSatisfiesReach_iff {L : Type u} {Γ : Type v} {P : Type w}
    [DecidableEq L] [Fintype P] {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ}
    {spec : ReachSpec L} :
    CSSatisfiesReach A N spec ↔ ∃ σ, ReachableCS A N σ ∧ SatisfiesReach spec σ.k :=
  Iff.rfl

end Papers.arxiv_2406_19880

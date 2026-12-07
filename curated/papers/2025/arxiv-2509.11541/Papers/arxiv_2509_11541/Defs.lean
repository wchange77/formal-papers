module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janavi Bhalala and B. Veena S. N. Rao,
   "Neural solver for sixth-order ordinary differential equations", arXiv:2509.11541 (v1),
   https://arxiv.org/abs/2509.11541. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.NumericalAnalysis.NeuralNetwork.PseudoDimension
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Core Problem Formulations and Feedforward Solver Definitions for Sixth-Order ODEs

This module establishes the foundational mathematical structures, boundary-value problem
predicates, optimization and stopping configurations, feedforward neural network (`ANN`)
constructors, and physics-informed collocation loss functionals for `arXiv:2509.11541v1`:

1. **Constrained and unconstrained minimization problems**: nonlinear equality and inequality
   constraint bundles `Papers.arxiv_2509_11541.NonlinearConstraints`, feasible sets,
   constrained and global optimality predicates `Papers.arxiv_2509_11541.IsConstrainedMinimum`
   and `Papers.arxiv_2509_11541.IsGlobalMinimum`, and the canonical unconstrained specialization
   `Papers.arxiv_2509_11541.unconstrainedProblem`.
2. **Sixth-order ODE jets and Lidstone two-point boundary value problems**: the 7-component
   sixth-order jet `Papers.arxiv_2509_11541.jet6`, even-order two-point boundary data
   `Papers.arxiv_2509_11541.LidstoneBoundaryValues`, endpoint trace matching
   `Papers.arxiv_2509_11541.MatchesLidstoneValues`, interior differential operator solutions
   `Papers.arxiv_2509_11541.IsSixthOrderODESolutionOn`, and full boundary value problem
   solutions `Papers.arxiv_2509_11541.IsSixthOrderBVPSolution`.
3. **Training stopping criteria and Adamax optimizer configurations**: stopping configuration
   `Papers.arxiv_2509_11541.SolverStopConfig`, Adamax hyperparameters
   `Papers.arxiv_2509_11541.AdamaxConfig`, their Section 3 benchmark defaults
   `Papers.arxiv_2509_11541.defaultSolverStopConfig` and
   `Papers.arxiv_2509_11541.defaultSolverAdamaxConfig`, and iterative moment state
   `Papers.arxiv_2509_11541.AdamaxState`.
4. **Feedforward architectures and the `[1, 16, 1]` neural solver parameterization**: explicit
   two-hidden-layer (`Papers.arxiv_2509_11541.twoHiddenFFNN`) and single-hidden-layer
   (`Papers.arxiv_2509_11541.singleHiddenFFNN`) constructors on `NeuralNetwork.ANN`,
   architecture predicates `Papers.arxiv_2509_11541.IsTwoHiddenFFNN`,
   `Papers.arxiv_2509_11541.IsSingleHiddenFFNN`, and
   `Papers.arxiv_2509_11541.IsSolverArchitecture`, the 49-parameter template
   `Papers.arxiv_2509_11541.zeroSolverFFNN`, coordinate parameterization
   `Papers.arxiv_2509_11541.solverFFNNOfParams`, and scalar `Real.tanh` realizations
   `Papers.arxiv_2509_11541.evalSolverFFNN` and
   `Papers.arxiv_2509_11541.evalParamSolverFFNN`.
5. **Differential, boundary, and composite physics-informed loss functionals**: interior
   collocation mean-squared residual loss `Papers.arxiv_2509_11541.diffLoss` (built on
   `NeuralNetwork.physicsLoss`), six-term Lidstone boundary loss
   `Papers.arxiv_2509_11541.lidstoneBoundaryLoss`, Section 2 squared-component total loss
   `Papers.arxiv_2509_11541.totalLossSq` ($L = L_d^2 + L_{bc}^2$), Section 3 additive composite
   loss `Papers.arxiv_2509_11541.totalLossSum` ($\mathcal{L} = \mathcal{L}_d + \mathcal{L}_b$),
   and their 49-parameter solver evaluations `Papers.arxiv_2509_11541.paramTotalLossSq` and
   `Papers.arxiv_2509_11541.paramTotalLossSum`.

## Main declarations

- `Papers.arxiv_2509_11541.NonlinearConstraints`,
  `Papers.arxiv_2509_11541.NonlinearConstraints.feasibleSet`,
  `Papers.arxiv_2509_11541.IsConstrainedMinimum`, `Papers.arxiv_2509_11541.IsGlobalMinimum`,
  `Papers.arxiv_2509_11541.unconstrainedProblem`,
  `Papers.arxiv_2509_11541.isConstrainedMinimum_unconstrainedProblem_iff`.
- `Papers.arxiv_2509_11541.jet6`, `Papers.arxiv_2509_11541.LidstoneBoundaryValues`,
  `Papers.arxiv_2509_11541.zeroLidstoneBoundaryValues`,
  `Papers.arxiv_2509_11541.MatchesLidstoneValues`,
  `Papers.arxiv_2509_11541.IsSixthOrderODESolutionOn`,
  `Papers.arxiv_2509_11541.IsSixthOrderBVPSolution`,
  `Papers.arxiv_2509_11541.isSixthOrderBVPSolution_zero_fun`.
- `Papers.arxiv_2509_11541.SolverStopConfig`,
  `Papers.arxiv_2509_11541.defaultSolverStopConfig`,
  `Papers.arxiv_2509_11541.AdamaxConfig`,
  `Papers.arxiv_2509_11541.defaultSolverAdamaxConfig`,
  `Papers.arxiv_2509_11541.defaultSolverAdamaxConfig_valid_bounds`,
  `Papers.arxiv_2509_11541.AdamaxState`, `Papers.arxiv_2509_11541.initAdamaxState`.
- `Papers.arxiv_2509_11541.twoHiddenFFNN`, `Papers.arxiv_2509_11541.singleHiddenFFNN`,
  `Papers.arxiv_2509_11541.IsTwoHiddenFFNN`, `Papers.arxiv_2509_11541.IsSingleHiddenFFNN`,
  `Papers.arxiv_2509_11541.IsSolverArchitecture`, `Papers.arxiv_2509_11541.zeroSolverFFNN`,
  `Papers.arxiv_2509_11541.solverFFNNOfParams`, `Papers.arxiv_2509_11541.evalSolverFFNN`,
  `Papers.arxiv_2509_11541.evalParamSolverFFNN`.
- `Papers.arxiv_2509_11541.diffLoss`, `Papers.arxiv_2509_11541.lidstoneBoundaryLoss`,
  `Papers.arxiv_2509_11541.totalLossSq`, `Papers.arxiv_2509_11541.totalLossSum`,
  `Papers.arxiv_2509_11541.paramTotalLossSq`, `Papers.arxiv_2509_11541.paramTotalLossSum`.

## Source correspondence

From `draft-HO-ODE.tex`:

- Section 2, lines 178–186: `twoHiddenFFNN`, `singleHiddenFFNN`,
  `IsTwoHiddenFFNN`, `IsSingleHiddenFFNN`.
- Section 2.2, lines 240–256: `NonlinearConstraints`, `NonlinearConstraints.feasibleSet`,
  `IsConstrainedMinimum`, `IsGlobalMinimum`, `unconstrainedProblem`,
  `feasibleSet_unconstrainedProblem`, `isConstrainedMinimum_unconstrainedProblem_iff`.
- Section 2.2, lines 263–284: `jet6`, `LidstoneBoundaryValues`,
  `zeroLidstoneBoundaryValues`, `MatchesLidstoneValues`, `IsSixthOrderODESolutionOn`,
  `IsSixthOrderBVPSolution`, `diffLoss`, `lidstoneBoundaryLoss`, `totalLossSq`.
- Section 2.2 and Section 3, lines 287–348: `SolverStopConfig`,
  `defaultSolverStopConfig`, `AdamaxConfig`, `defaultSolverAdamaxConfig`, `AdamaxState`,
  `initAdamaxState`, `IsSolverArchitecture`, `zeroSolverFFNN`, `solverFFNNOfParams`,
  `evalSolverFFNN`, `evalParamSolverFFNN`, `totalLossSum`, `paramTotalLossSq`,
  `paramTotalLossSum`.

## Formalization Notes

- Section 2 (line 178) describes a general feedforward network with two hidden layers
  (`l₁, l₂, l₃, l₄`), whereas Figure 1 (line 184), Eqs. (6)–(7) (lines 228–233), and the
  Section 3 numerical solver (line 316) use a single hidden layer (`[1, 16, 1]`). Both
  `twoHiddenFFNN` (`IsTwoHiddenFFNN`) and `singleHiddenFFNN` (`IsSingleHiddenFFNN`,
  `IsSolverArchitecture`) are formalized explicitly.
-/

@[expose] public section

namespace Papers.arxiv_2509_11541

/-! ### 1. Constrained and Unconstrained Minimization Problems -/

section Minimization

/-- System of `m` nonlinear equality constraints `c_i(x) = r_i` and `z` nonlinear inequality
constraints `c_j(x) ≥ s_j` on `Fin n → ℝ`. -/
@[ext]
structure NonlinearConstraints (n m z : ℕ) where
  /-- Equality constraint functions `c_i : ℝ^n → ℝ` for `i : Fin m`. -/
  eqConstraint : Fin m → (Fin n → ℝ) → ℝ
  /-- Target right-hand sides `r_i` for the equality constraints. -/
  eqTarget : Fin m → ℝ
  /-- Inequality constraint functions `c_j : ℝ^n → ℝ` for `j : Fin z`. -/
  ineqConstraint : Fin z → (Fin n → ℝ) → ℝ
  /-- Lower bounds `s_j` for the inequality constraints `c_j(x) ≥ s_j`. -/
  ineqBound : Fin z → ℝ

namespace NonlinearConstraints

/-- Feasible set `{x ∈ ℝ^n | (∀ i, c_i(x) = r_i) ∧ (∀ j, s_j ≤ c_j(x))}` associated with a
bundle of nonlinear equality and inequality constraints. -/
def feasibleSet {n m z : ℕ} (C : NonlinearConstraints n m z) : Set (Fin n → ℝ) :=
  {x | (∀ i, C.eqConstraint i x = C.eqTarget i) ∧ (∀ j, C.ineqBound j ≤ C.ineqConstraint j x)}

lemma feasibleSet_def {n m z : ℕ} (C : NonlinearConstraints n m z) :
    C.feasibleSet =
      {x | (∀ i, C.eqConstraint i x = C.eqTarget i) ∧
        (∀ j, C.ineqBound j ≤ C.ineqConstraint j x)} := rfl

@[simp, grind =]
lemma mem_feasibleSet_iff {n m z : ℕ} {C : NonlinearConstraints n m z} {x : Fin n → ℝ} :
    x ∈ C.feasibleSet ↔
      (∀ i, C.eqConstraint i x = C.eqTarget i) ∧
        (∀ j, C.ineqBound j ≤ C.ineqConstraint j x) := Iff.rfl

end NonlinearConstraints

/-- `IsConstrainedMinimum Ltilde C xStar` states that `xStar` is feasible for `C` and minimizes
`Ltilde` over all points in `C.feasibleSet`. -/
def IsConstrainedMinimum {n m z : ℕ} (Ltilde : (Fin n → ℝ) → ℝ)
    (C : NonlinearConstraints n m z) (xStar : Fin n → ℝ) : Prop :=
  xStar ∈ C.feasibleSet ∧ ∀ x ∈ C.feasibleSet, Ltilde xStar ≤ Ltilde x

lemma isConstrainedMinimum_def {n m z : ℕ} (Ltilde : (Fin n → ℝ) → ℝ)
    (C : NonlinearConstraints n m z) (xStar : Fin n → ℝ) :
    IsConstrainedMinimum Ltilde C xStar =
      (xStar ∈ C.feasibleSet ∧ ∀ x ∈ C.feasibleSet, Ltilde xStar ≤ Ltilde x) := rfl

@[simp, grind =]
lemma isConstrainedMinimum_iff {n m z : ℕ} {Ltilde : (Fin n → ℝ) → ℝ}
    {C : NonlinearConstraints n m z} {xStar : Fin n → ℝ} :
    IsConstrainedMinimum Ltilde C xStar ↔
      xStar ∈ C.feasibleSet ∧ ∀ x ∈ C.feasibleSet, Ltilde xStar ≤ Ltilde x := Iff.rfl

/-- Equivalence between `IsConstrainedMinimum` and Mathlib's `IsMinOn` on `C.feasibleSet`. -/
theorem isConstrainedMinimum_iff_isMinOn {n m z : ℕ} {Ltilde : (Fin n → ℝ) → ℝ}
    {C : NonlinearConstraints n m z} {xStar : Fin n → ℝ} :
    IsConstrainedMinimum Ltilde C xStar ↔
      xStar ∈ C.feasibleSet ∧ IsMinOn Ltilde C.feasibleSet xStar := Iff.rfl

/-- `IsGlobalMinimum Ltilde xStar` states that `Ltilde xStar ≤ Ltilde x` for all `x ∈ ℝ^n`. -/
def IsGlobalMinimum {n : ℕ} (Ltilde : (Fin n → ℝ) → ℝ) (xStar : Fin n → ℝ) : Prop :=
  ∀ x : Fin n → ℝ, Ltilde xStar ≤ Ltilde x

lemma isGlobalMinimum_def {n : ℕ} (Ltilde : (Fin n → ℝ) → ℝ) (xStar : Fin n → ℝ) :
    IsGlobalMinimum Ltilde xStar = (∀ x : Fin n → ℝ, Ltilde xStar ≤ Ltilde x) := rfl

@[simp, grind =]
lemma isGlobalMinimum_iff {n : ℕ} {Ltilde : (Fin n → ℝ) → ℝ} {xStar : Fin n → ℝ} :
    IsGlobalMinimum Ltilde xStar ↔ ∀ x : Fin n → ℝ, Ltilde xStar ≤ Ltilde x := Iff.rfl

/-- Equivalence between `IsGlobalMinimum` and Mathlib's `IsMinOn` on `Set.univ`. -/
theorem isGlobalMinimum_iff_isMinOn_univ {n : ℕ} {Ltilde : (Fin n → ℝ) → ℝ}
    {xStar : Fin n → ℝ} :
    IsGlobalMinimum Ltilde xStar ↔ IsMinOn Ltilde Set.univ xStar := by
  simp [IsMinOn, IsMinFilter]

/-- Canonical empty constraint set on `Fin n → ℝ` representing an unconstrained minimization
problem (`m = 0` equalities and `z = 0` inequalities). -/
def unconstrainedProblem (n : ℕ) : NonlinearConstraints n 0 0 where
  eqConstraint := Fin.elim0
  eqTarget := Fin.elim0
  ineqConstraint := Fin.elim0
  ineqBound := Fin.elim0

lemma unconstrainedProblem_def (n : ℕ) :
    unconstrainedProblem n = ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩ := rfl

/-- The feasible set of `unconstrainedProblem n` is the entire space `Set.univ`. -/
@[simp, grind =]
theorem feasibleSet_unconstrainedProblem (n : ℕ) :
    (unconstrainedProblem n).feasibleSet = Set.univ := by
  ext x
  simp

/-- Constrained optimality under `unconstrainedProblem n` coincides with `IsGlobalMinimum`. -/
@[grind =]
theorem isConstrainedMinimum_unconstrainedProblem_iff {n : ℕ} {Ltilde : (Fin n → ℝ) → ℝ}
    {xStar : Fin n → ℝ} :
    IsConstrainedMinimum Ltilde (unconstrainedProblem n) xStar ↔ IsGlobalMinimum Ltilde xStar := by
  simp

/-- Non-vacuity and distinction check for constrained versus global minimization: on `ℝ¹` with
constraint `x₀ ≥ 1` and objective `(x₀)²`, `x* = 1` is a constrained minimum while `x = 0` is a
global minimum that is infeasible for the constrained problem. -/
theorem exists_constrainedMinimum_not_globalMinimum :
    ∃ (C : NonlinearConstraints 1 0 1) (Ltilde : (Fin 1 → ℝ) → ℝ) (xStar xGlob : Fin 1 → ℝ),
      IsConstrainedMinimum Ltilde C xStar ∧
      ¬ IsGlobalMinimum Ltilde xStar ∧
      IsGlobalMinimum Ltilde xGlob ∧
      ¬ IsConstrainedMinimum Ltilde C xGlob := by
  refine ⟨⟨Fin.elim0, Fin.elim0, fun _ x ↦ x 0, fun _ ↦ 1⟩, fun x ↦ (x 0) ^ 2,
    fun _ ↦ 1, 0, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨fun i ↦ i.elim0, fun _ ↦ le_rfl⟩, fun x hx ↦ ?_⟩
    have hx1 : 1 ≤ x 0 := hx.2 0
    nlinarith
  · rw [isGlobalMinimum_iff]
    push Not
    exact ⟨0, by norm_num⟩
  · intro x
    simpa using sq_nonneg (x 0)
  · intro h
    have h1 : (1 : ℝ) ≤ 0 := h.1.2 0
    linarith

end Minimization

/-! ### 2. Sixth-Order ODE Jet and Two-Point Lidstone Boundary Value Problem -/

section SixthOrderBVP

/-- Seven-component jet `(y(x), y'(x), y''(x), y'''(x), y^{(4)}(x), y^{(5)}(x), y^{(6)}(x))` of a
scalar function `y : ℝ → ℝ` at `x : ℝ`, indexed by `k : Fin 7`. -/
noncomputable def jet6 (y : ℝ → ℝ) (x : ℝ) : Fin 7 → ℝ :=
  fun k ↦ iteratedDeriv (k : ℕ) y x

lemma jet6_def (y : ℝ → ℝ) (x : ℝ) :
    jet6 y x = fun k : Fin 7 ↦ iteratedDeriv (k : ℕ) y x := rfl

@[simp, grind =]
lemma jet6_apply (y : ℝ → ℝ) (x : ℝ) (k : Fin 7) :
    jet6 y x k = iteratedDeriv (k : ℕ) y x := rfl

lemma jet6_apply_zero (y : ℝ → ℝ) (x : ℝ) : jet6 y x 0 = y x := rfl

lemma jet6_apply_one (y : ℝ → ℝ) (x : ℝ) : jet6 y x 1 = deriv y x := by
  simp [iteratedDeriv_one]

/-- The sixth-order jet of the identically zero function vanishes everywhere. -/
@[simp, grind =]
theorem jet6_zero (x : ℝ) : jet6 0 x = 0 := by
  ext k
  change iteratedDeriv (k : ℕ) (fun _ : ℝ ↦ (0 : ℝ)) x = 0
  simp

/-- Even-order two-point Lidstone boundary data `(y(a), y''(a), y^{(4)}(a), y(b), y''(b),
y^{(4)}(b))` for a sixth-order boundary value problem on `[a, b]`. -/
@[ext]
structure LidstoneBoundaryValues where
  /-- Prescribed value `y(a)` at the left endpoint `a`. -/
  valLeft : ℝ
  /-- Prescribed second derivative `y''(a)` at the left endpoint `a`. -/
  deriv2Left : ℝ
  /-- Prescribed fourth derivative `y^{(4)}(a)` at the left endpoint `a`. -/
  deriv4Left : ℝ
  /-- Prescribed value `y(b)` at the right endpoint `b`. -/
  valRight : ℝ
  /-- Prescribed second derivative `y''(b)` at the right endpoint `b`. -/
  deriv2Right : ℝ
  /-- Prescribed fourth derivative `y^{(4)}(b)` at the right endpoint `b`. -/
  deriv4Right : ℝ

/-- Homogeneous Lidstone boundary values `(0, 0, 0, 0, 0, 0)`. -/
def zeroLidstoneBoundaryValues : LidstoneBoundaryValues :=
  ⟨0, 0, 0, 0, 0, 0⟩

lemma zeroLidstoneBoundaryValues_def :
    zeroLidstoneBoundaryValues = ⟨0, 0, 0, 0, 0, 0⟩ := rfl

@[simp, grind =]
lemma valLeft_zeroLidstoneBoundaryValues : zeroLidstoneBoundaryValues.valLeft = 0 := rfl

@[simp, grind =]
lemma deriv2Left_zeroLidstoneBoundaryValues : zeroLidstoneBoundaryValues.deriv2Left = 0 := rfl

@[simp, grind =]
lemma deriv4Left_zeroLidstoneBoundaryValues : zeroLidstoneBoundaryValues.deriv4Left = 0 := rfl

@[simp, grind =]
lemma valRight_zeroLidstoneBoundaryValues : zeroLidstoneBoundaryValues.valRight = 0 := rfl

@[simp, grind =]
lemma deriv2Right_zeroLidstoneBoundaryValues : zeroLidstoneBoundaryValues.deriv2Right = 0 := rfl

@[simp, grind =]
lemma deriv4Right_zeroLidstoneBoundaryValues : zeroLidstoneBoundaryValues.deriv4Right = 0 := rfl

/-- Predicate asserting that `y : ℝ → ℝ` matches the prescribed even-order Lidstone boundary
values `y, y'', y^{(4)}` at the endpoints `a` and `b`. -/
def MatchesLidstoneValues (a b : ℝ) (bc : LidstoneBoundaryValues) (y : ℝ → ℝ) : Prop :=
  y a = bc.valLeft ∧
  iteratedDeriv 2 y a = bc.deriv2Left ∧
  iteratedDeriv 4 y a = bc.deriv4Left ∧
  y b = bc.valRight ∧
  iteratedDeriv 2 y b = bc.deriv2Right ∧
  iteratedDeriv 4 y b = bc.deriv4Right

lemma matchesLidstoneValues_def (a b : ℝ) (bc : LidstoneBoundaryValues) (y : ℝ → ℝ) :
    MatchesLidstoneValues a b bc y =
      (y a = bc.valLeft ∧
        iteratedDeriv 2 y a = bc.deriv2Left ∧
        iteratedDeriv 4 y a = bc.deriv4Left ∧
        y b = bc.valRight ∧
        iteratedDeriv 2 y b = bc.deriv2Right ∧
        iteratedDeriv 4 y b = bc.deriv4Right) := rfl

@[simp, grind =]
lemma matchesLidstoneValues_iff {a b : ℝ} {bc : LidstoneBoundaryValues} {y : ℝ → ℝ} :
    MatchesLidstoneValues a b bc y ↔
      y a = bc.valLeft ∧
      iteratedDeriv 2 y a = bc.deriv2Left ∧
      iteratedDeriv 4 y a = bc.deriv4Left ∧
      y b = bc.valRight ∧
      iteratedDeriv 2 y b = bc.deriv2Right ∧
      iteratedDeriv 4 y b = bc.deriv4Right := Iff.rfl

/-- The identically zero function satisfies homogeneous Lidstone boundary conditions on `[a, b]`. -/
theorem matchesLidstoneValues_zero_fun (a b : ℝ) :
    MatchesLidstoneValues a b zeroLidstoneBoundaryValues 0 := by
  have hd2 : ∀ x : ℝ, iteratedDeriv 2 (0 : ℝ → ℝ) x = 0 := fun _ ↦ by simp
  have hd4 : ∀ x : ℝ, iteratedDeriv 4 (0 : ℝ → ℝ) x = 0 := fun _ ↦ by simp
  simp [hd2, hd4]

/-- `IsSixthOrderODESolutionOn L_op f a b y` states that `(a, b)` is a nondegenerate open interval
(`a < b`), `y` is `C^6` on `ℝ`, and `L_op x (jet6 y x) = f x` holds for every `x ∈ (a, b)`. -/
def IsSixthOrderODESolutionOn (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ)
    (a b : ℝ) (y : ℝ → ℝ) : Prop :=
  a < b ∧ ContDiff ℝ 6 y ∧ ∀ x ∈ Set.Ioo a b, L_op x (jet6 y x) = f x

lemma isSixthOrderODESolutionOn_def (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ)
    (a b : ℝ) (y : ℝ → ℝ) :
    IsSixthOrderODESolutionOn L_op f a b y =
      (a < b ∧ ContDiff ℝ 6 y ∧ ∀ x ∈ Set.Ioo a b, L_op x (jet6 y x) = f x) := rfl

@[simp, grind =]
lemma isSixthOrderODESolutionOn_iff {L_op : ℝ → (Fin 7 → ℝ) → ℝ} {f : ℝ → ℝ}
    {a b : ℝ} {y : ℝ → ℝ} :
    IsSixthOrderODESolutionOn L_op f a b y ↔
      a < b ∧ ContDiff ℝ 6 y ∧ ∀ x ∈ Set.Ioo a b, L_op x (jet6 y x) = f x := Iff.rfl

/-- Classical solution predicate for a two-point sixth-order Lidstone boundary value problem on
`(a, b)`, combining `IsSixthOrderODESolutionOn` with `MatchesLidstoneValues`. -/
def IsSixthOrderBVPSolution (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ)
    (a b : ℝ) (bc : LidstoneBoundaryValues) (y : ℝ → ℝ) : Prop :=
  IsSixthOrderODESolutionOn L_op f a b y ∧ MatchesLidstoneValues a b bc y

lemma isSixthOrderBVPSolution_def (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ)
    (a b : ℝ) (bc : LidstoneBoundaryValues) (y : ℝ → ℝ) :
    IsSixthOrderBVPSolution L_op f a b bc y =
      (IsSixthOrderODESolutionOn L_op f a b y ∧ MatchesLidstoneValues a b bc y) := rfl

@[simp, grind =]
lemma isSixthOrderBVPSolution_iff {L_op : ℝ → (Fin 7 → ℝ) → ℝ} {f : ℝ → ℝ}
    {a b : ℝ} {bc : LidstoneBoundaryValues} {y : ℝ → ℝ} :
    IsSixthOrderBVPSolution L_op f a b bc y ↔
      IsSixthOrderODESolutionOn L_op f a b y ∧ MatchesLidstoneValues a b bc y := Iff.rfl

/-- Baseline sanity check: `y = 0` solves `y^{(6)} = 0` on `(0, 1)` with homogeneous Lidstone
boundary conditions, whereas the constant function `y = 1` solves the interior ODE `y^{(6)} = 0`
but violates the homogeneous boundary conditions. -/
theorem isSixthOrderBVPSolution_zero_fun :
    IsSixthOrderBVPSolution (fun _ j ↦ j 6) 0 0 1 zeroLidstoneBoundaryValues 0 ∧
      IsSixthOrderODESolutionOn (fun _ j ↦ j 6) 0 0 1 (fun _ ↦ 1) ∧
      ¬ IsSixthOrderBVPSolution (fun _ j ↦ j 6) 0 0 1 zeroLidstoneBoundaryValues (fun _ ↦ 1) := by
  refine ⟨⟨⟨zero_lt_one, contDiff_const, fun x _ ↦ ?_⟩, matchesLidstoneValues_zero_fun 0 1⟩,
    ⟨zero_lt_one, contDiff_const, fun x _ ↦ ?_⟩, ?_⟩
  · simp
  · change iteratedDeriv 6 (fun _ : ℝ ↦ (1 : ℝ)) x = 0
    rw [show (6 : ℕ) = 5 + 1 from rfl, iteratedDeriv_succ', deriv_const']
    simp
  · intro h
    have h0 : (1 : ℝ) = 0 := h.2.1
    exact one_ne_zero h0

end SixthOrderBVP

/-! ### 3. Training Stopping Criteria and Adamax Optimizer Configurations -/

section OptimizerConfigs

/-- Training loop stopping criteria and step-size configuration `(η, ε, maxEpochs)`. -/
@[ext]
structure SolverStopConfig where
  /-- Step size / learning rate `η`. -/
  learningRate : ℝ
  /-- Loss stopping tolerance `ε`. -/
  tol : ℝ
  /-- Maximum number of training epochs. -/
  maxEpochs : ℕ

/-- Section 3 training configuration: learning rate `10⁻³`, loss tolerance `0`, and `13000`
training epochs. -/
noncomputable def defaultSolverStopConfig : SolverStopConfig where
  learningRate := 1 / 1000
  tol := 0
  maxEpochs := 13000

lemma defaultSolverStopConfig_def :
    defaultSolverStopConfig = ⟨1 / 1000, 0, 13000⟩ := rfl

@[simp, grind =]
lemma learningRate_defaultSolverStopConfig :
    defaultSolverStopConfig.learningRate = 1 / 1000 := rfl

@[simp, grind =]
lemma tol_defaultSolverStopConfig :
    defaultSolverStopConfig.tol = 0 := rfl

@[simp, grind =]
lemma maxEpochs_defaultSolverStopConfig :
    defaultSolverStopConfig.maxEpochs = 13000 := rfl

/-- Positivity and nonnegativity bounds for `defaultSolverStopConfig`. -/
theorem defaultSolverStopConfig_bounds :
    0 < defaultSolverStopConfig.learningRate ∧
      0 ≤ defaultSolverStopConfig.tol ∧
      0 < defaultSolverStopConfig.maxEpochs := by
  norm_num

/-- Hyperparameters `(α, β₁, β₂, ε)` for the Adamax first-order Moment / infinity-norm optimizer. -/
@[ext]
structure AdamaxConfig where
  /-- Step size / learning rate `α` (`10⁻³` in Section 3). -/
  lr : ℝ
  /-- Exponential decay rate `β₁ ∈ (0, 1)` for the biased first-moment estimate. -/
  beta1 : ℝ
  /-- Exponential decay rate `β₂ ∈ (0, 1)` for the exponentially weighted infinity norm. -/
  beta2 : ℝ
  /-- Numerical stability constant `ε > 0` in the denominator update. -/
  eps : ℝ

/-- Standard Keras/TensorFlow Adamax configuration with learning rate `10⁻³`, `β₁ = 0.9`,
`β₂ = 0.999`, and `ε = 10⁻⁷`. -/
noncomputable def defaultSolverAdamaxConfig : AdamaxConfig where
  lr := 1 / 1000
  beta1 := 9 / 10
  beta2 := 999 / 1000
  eps := 1 / 10000000

lemma defaultSolverAdamaxConfig_def :
    defaultSolverAdamaxConfig = ⟨1 / 1000, 9 / 10, 999 / 1000, 1 / 10000000⟩ := rfl

@[simp, grind =]
lemma lr_defaultSolverAdamaxConfig :
    defaultSolverAdamaxConfig.lr = 1 / 1000 := rfl

@[simp, grind =]
lemma beta1_defaultSolverAdamaxConfig :
    defaultSolverAdamaxConfig.beta1 = 9 / 10 := rfl

@[simp, grind =]
lemma beta2_defaultSolverAdamaxConfig :
    defaultSolverAdamaxConfig.beta2 = 999 / 1000 := rfl

@[simp, grind =]
lemma eps_defaultSolverAdamaxConfig :
    defaultSolverAdamaxConfig.eps = 1 / 10000000 := rfl

/-- Domain sanity bounds for `defaultSolverAdamaxConfig`: strictly positive learning rate and
numerical epsilon, and decay factors `β₁, β₂ ∈ (0, 1)`. -/
theorem defaultSolverAdamaxConfig_valid_bounds :
    0 < defaultSolverAdamaxConfig.lr ∧
      defaultSolverAdamaxConfig.beta1 ∈ Set.Ioo 0 1 ∧
      defaultSolverAdamaxConfig.beta2 ∈ Set.Ioo 0 1 ∧
      0 < defaultSolverAdamaxConfig.eps := by
  simp only [lr_defaultSolverAdamaxConfig, beta1_defaultSolverAdamaxConfig,
    beta2_defaultSolverAdamaxConfig, eps_defaultSolverAdamaxConfig, Set.mem_Ioo]
  norm_num

/-- Iterative state `(t, θ_t, m_t, u_t)` of the Adamax optimizer on `ℝ^d`. -/
@[ext]
structure AdamaxState (d : ℕ) where
  /-- Iteration counter `t`. -/
  step : ℕ
  /-- Current parameter vector `θ_t ∈ ℝ^d`. -/
  params : Fin d → ℝ
  /-- Biased first-moment estimate `m_t ∈ ℝ^d`. -/
  firstMoment : Fin d → ℝ
  /-- Exponentially weighted infinity-norm accumulator `u_t ∈ ℝ^d`. -/
  infNorm : Fin d → ℝ

/-- Initial Adamax optimizer state at step `0` with initial parameter vector `θ₀` and zero moment
and infinity-norm accumulators. -/
def initAdamaxState {d : ℕ} (θ₀ : Fin d → ℝ) : AdamaxState d where
  step := 0
  params := θ₀
  firstMoment := 0
  infNorm := 0

lemma initAdamaxState_def {d : ℕ} (θ₀ : Fin d → ℝ) :
    initAdamaxState θ₀ = ⟨0, θ₀, 0, 0⟩ := rfl

@[simp, grind =]
lemma step_initAdamaxState {d : ℕ} (θ₀ : Fin d → ℝ) :
    (initAdamaxState θ₀).step = 0 := rfl

@[simp, grind =]
lemma params_initAdamaxState {d : ℕ} (θ₀ : Fin d → ℝ) :
    (initAdamaxState θ₀).params = θ₀ := rfl

@[simp, grind =]
lemma firstMoment_initAdamaxState {d : ℕ} (θ₀ : Fin d → ℝ) :
    (initAdamaxState θ₀).firstMoment = 0 := rfl

@[simp, grind =]
lemma infNorm_initAdamaxState {d : ℕ} (θ₀ : Fin d → ℝ) :
    (initAdamaxState θ₀).infNorm = 0 := rfl

end OptimizerConfigs

/-! ### 4. Feedforward Constructors and Section 3 `[1, 16, 1]` Solver Parameterization -/

section ArchitectureDefs

/-- Construct a two-hidden-layer feedforward neural network with layer widths `[n, h₁, h₂, m]`
from three compatible affine layers `L₁`, `L₂`, and `L₃`. -/
def twoHiddenFFNN {n h₁ h₂ m : ℕ} (L₁ : NeuralNetwork.AffineLayer n h₁)
    (L₂ : NeuralNetwork.AffineLayer h₁ h₂) (L₃ : NeuralNetwork.AffineLayer h₂ m) :
    NeuralNetwork.ANN :=
  ⟨n, m, NeuralNetwork.ANNChain.cons L₁
    (NeuralNetwork.ANNChain.cons L₂ (NeuralNetwork.ANNChain.single L₃))⟩

lemma twoHiddenFFNN_def {n h₁ h₂ m : ℕ} (L₁ : NeuralNetwork.AffineLayer n h₁)
    (L₂ : NeuralNetwork.AffineLayer h₁ h₂) (L₃ : NeuralNetwork.AffineLayer h₂ m) :
    twoHiddenFFNN L₁ L₂ L₃ =
      ⟨n, m, NeuralNetwork.ANNChain.cons L₁
        (NeuralNetwork.ANNChain.cons L₂ (NeuralNetwork.ANNChain.single L₃))⟩ := rfl

@[simp, grind =]
lemma inDim_twoHiddenFFNN {n h₁ h₂ m : ℕ} (L₁ : NeuralNetwork.AffineLayer n h₁)
    (L₂ : NeuralNetwork.AffineLayer h₁ h₂) (L₃ : NeuralNetwork.AffineLayer h₂ m) :
    (twoHiddenFFNN L₁ L₂ L₃).inDim = n := rfl

@[simp, grind =]
lemma outDim_twoHiddenFFNN {n h₁ h₂ m : ℕ} (L₁ : NeuralNetwork.AffineLayer n h₁)
    (L₂ : NeuralNetwork.AffineLayer h₁ h₂) (L₃ : NeuralNetwork.AffineLayer h₂ m) :
    (twoHiddenFFNN L₁ L₂ L₃).outDim = m := rfl

@[simp, grind =]
lemma chain_twoHiddenFFNN {n h₁ h₂ m : ℕ} (L₁ : NeuralNetwork.AffineLayer n h₁)
    (L₂ : NeuralNetwork.AffineLayer h₁ h₂) (L₃ : NeuralNetwork.AffineLayer h₂ m) :
    (twoHiddenFFNN L₁ L₂ L₃).chain =
      NeuralNetwork.ANNChain.cons L₁
        (NeuralNetwork.ANNChain.cons L₂ (NeuralNetwork.ANNChain.single L₃)) := rfl

@[simp, grind =]
lemma dims_twoHiddenFFNN {n h₁ h₂ m : ℕ} (L₁ : NeuralNetwork.AffineLayer n h₁)
    (L₂ : NeuralNetwork.AffineLayer h₁ h₂) (L₃ : NeuralNetwork.AffineLayer h₂ m) :
    (twoHiddenFFNN L₁ L₂ L₃).dims = [n, h₁, h₂, m] := rfl

@[simp, grind =]
lemma length_twoHiddenFFNN {n h₁ h₂ m : ℕ} (L₁ : NeuralNetwork.AffineLayer n h₁)
    (L₂ : NeuralNetwork.AffineLayer h₁ h₂) (L₃ : NeuralNetwork.AffineLayer h₂ m) :
    (twoHiddenFFNN L₁ L₂ L₃).length = 3 := rfl

@[simp, grind =]
lemma hiddenLength_twoHiddenFFNN {n h₁ h₂ m : ℕ} (L₁ : NeuralNetwork.AffineLayer n h₁)
    (L₂ : NeuralNetwork.AffineLayer h₁ h₂) (L₃ : NeuralNetwork.AffineLayer h₂ m) :
    (twoHiddenFFNN L₁ L₂ L₃).hiddenLength = 2 := rfl

@[simp, grind =]
lemma hiddenDim_twoHiddenFFNN {n h₁ h₂ m : ℕ} (L₁ : NeuralNetwork.AffineLayer n h₁)
    (L₂ : NeuralNetwork.AffineLayer h₁ h₂) (L₃ : NeuralNetwork.AffineLayer h₂ m) :
    (twoHiddenFFNN L₁ L₂ L₃).hiddenDim = [h₁, h₂] := rfl

@[simp, grind =]
lemma paramCount_twoHiddenFFNN {n h₁ h₂ m : ℕ} (L₁ : NeuralNetwork.AffineLayer n h₁)
    (L₂ : NeuralNetwork.AffineLayer h₁ h₂) (L₃ : NeuralNetwork.AffineLayer h₂ m) :
    (twoHiddenFFNN L₁ L₂ L₃).paramCount =
      h₁ * (n + 1) + h₂ * (h₁ + 1) + m * (h₂ + 1) := by
  simp [twoHiddenFFNN_def, Nat.add_assoc]

@[simp, grind =]
lemma realize_twoHiddenFFNN {n h₁ h₂ m : ℕ} (L₁ : NeuralNetwork.AffineLayer n h₁)
    (L₂ : NeuralNetwork.AffineLayer h₁ h₂) (L₃ : NeuralNetwork.AffineLayer h₂ m)
    (σ : ℝ → ℝ) (x : Fin n → ℝ) :
    (twoHiddenFFNN L₁ L₂ L₃).realize σ x =
      L₃.eval (NeuralNetwork.multidimAct σ (L₂.eval (NeuralNetwork.multidimAct σ (L₁.eval x)))) :=
  rfl

/-- Construct a single-hidden-layer feedforward neural network with layer widths `[n, h, m]`
from hidden affine layer `L₁` and linear output layer `L₂`. -/
def singleHiddenFFNN {n h m : ℕ} (L₁ : NeuralNetwork.AffineLayer n h)
    (L₂ : NeuralNetwork.AffineLayer h m) : NeuralNetwork.ANN :=
  ⟨n, m, NeuralNetwork.ANNChain.cons L₁ (NeuralNetwork.ANNChain.single L₂)⟩

lemma singleHiddenFFNN_def {n h m : ℕ} (L₁ : NeuralNetwork.AffineLayer n h)
    (L₂ : NeuralNetwork.AffineLayer h m) :
    singleHiddenFFNN L₁ L₂ =
      ⟨n, m, NeuralNetwork.ANNChain.cons L₁ (NeuralNetwork.ANNChain.single L₂)⟩ := rfl

@[simp, grind =]
lemma inDim_singleHiddenFFNN {n h m : ℕ} (L₁ : NeuralNetwork.AffineLayer n h)
    (L₂ : NeuralNetwork.AffineLayer h m) :
    (singleHiddenFFNN L₁ L₂).inDim = n := rfl

@[simp, grind =]
lemma outDim_singleHiddenFFNN {n h m : ℕ} (L₁ : NeuralNetwork.AffineLayer n h)
    (L₂ : NeuralNetwork.AffineLayer h m) :
    (singleHiddenFFNN L₁ L₂).outDim = m := rfl

@[simp, grind =]
lemma chain_singleHiddenFFNN {n h m : ℕ} (L₁ : NeuralNetwork.AffineLayer n h)
    (L₂ : NeuralNetwork.AffineLayer h m) :
    (singleHiddenFFNN L₁ L₂).chain =
      NeuralNetwork.ANNChain.cons L₁ (NeuralNetwork.ANNChain.single L₂) := rfl

@[simp, grind =]
lemma dims_singleHiddenFFNN {n h m : ℕ} (L₁ : NeuralNetwork.AffineLayer n h)
    (L₂ : NeuralNetwork.AffineLayer h m) :
    (singleHiddenFFNN L₁ L₂).dims = [n, h, m] := rfl

@[simp, grind =]
lemma length_singleHiddenFFNN {n h m : ℕ} (L₁ : NeuralNetwork.AffineLayer n h)
    (L₂ : NeuralNetwork.AffineLayer h m) :
    (singleHiddenFFNN L₁ L₂).length = 2 := rfl

@[simp, grind =]
lemma hiddenLength_singleHiddenFFNN {n h m : ℕ} (L₁ : NeuralNetwork.AffineLayer n h)
    (L₂ : NeuralNetwork.AffineLayer h m) :
    (singleHiddenFFNN L₁ L₂).hiddenLength = 1 := rfl

@[simp, grind =]
lemma hiddenDim_singleHiddenFFNN {n h m : ℕ} (L₁ : NeuralNetwork.AffineLayer n h)
    (L₂ : NeuralNetwork.AffineLayer h m) :
    (singleHiddenFFNN L₁ L₂).hiddenDim = [h] := rfl

@[simp, grind =]
lemma paramCount_singleHiddenFFNN {n h m : ℕ} (L₁ : NeuralNetwork.AffineLayer n h)
    (L₂ : NeuralNetwork.AffineLayer h m) :
    (singleHiddenFFNN L₁ L₂).paramCount = h * (n + 1) + m * (h + 1) := rfl

@[simp, grind =]
lemma realize_singleHiddenFFNN {n h m : ℕ} (L₁ : NeuralNetwork.AffineLayer n h)
    (L₂ : NeuralNetwork.AffineLayer h m) (σ : ℝ → ℝ) (x : Fin n → ℝ) :
    (singleHiddenFFNN L₁ L₂).realize σ x = L₂.eval (NeuralNetwork.multidimAct σ (L₁.eval x)) :=
  rfl

/-- Architecture predicate for a two-hidden-layer feedforward network of dimension tuple
`[n, h₁, h₂, m]`. -/
def IsTwoHiddenFFNN (n h₁ h₂ m : ℕ) (Φ : NeuralNetwork.ANN) : Prop :=
  Φ.dims = [n, h₁, h₂, m]

lemma isTwoHiddenFFNN_def (n h₁ h₂ m : ℕ) (Φ : NeuralNetwork.ANN) :
    IsTwoHiddenFFNN n h₁ h₂ m Φ = (Φ.dims = [n, h₁, h₂, m]) := rfl

@[simp, grind =]
lemma isTwoHiddenFFNN_iff {n h₁ h₂ m : ℕ} {Φ : NeuralNetwork.ANN} :
    IsTwoHiddenFFNN n h₁ h₂ m Φ ↔ Φ.dims = [n, h₁, h₂, m] := Iff.rfl

/-- Every network constructed by `twoHiddenFFNN` satisfies `IsTwoHiddenFFNN`. -/
theorem isTwoHiddenFFNN_twoHiddenFFNN {n h₁ h₂ m : ℕ}
    (L₁ : NeuralNetwork.AffineLayer n h₁) (L₂ : NeuralNetwork.AffineLayer h₁ h₂)
    (L₃ : NeuralNetwork.AffineLayer h₂ m) :
    IsTwoHiddenFFNN n h₁ h₂ m (twoHiddenFFNN L₁ L₂ L₃) := rfl

/-- Architecture predicate for a single-hidden-layer feedforward network of dimension tuple
`[n, h, m]`. -/
def IsSingleHiddenFFNN (n h m : ℕ) (Φ : NeuralNetwork.ANN) : Prop :=
  Φ.dims = [n, h, m]

lemma isSingleHiddenFFNN_def (n h m : ℕ) (Φ : NeuralNetwork.ANN) :
    IsSingleHiddenFFNN n h m Φ = (Φ.dims = [n, h, m]) := rfl

@[simp, grind =]
lemma isSingleHiddenFFNN_iff {n h m : ℕ} {Φ : NeuralNetwork.ANN} :
    IsSingleHiddenFFNN n h m Φ ↔ Φ.dims = [n, h, m] := Iff.rfl

/-- Every network constructed by `singleHiddenFFNN` satisfies `IsSingleHiddenFFNN`. -/
theorem isSingleHiddenFFNN_singleHiddenFFNN {n h m : ℕ}
    (L₁ : NeuralNetwork.AffineLayer n h) (L₂ : NeuralNetwork.AffineLayer h m) :
    IsSingleHiddenFFNN n h m (singleHiddenFFNN L₁ L₂) := rfl

/-- Architecture predicate for the Section 3 sixth-order ODE neural solver with 1 spatial input,
16 hidden neurons, and 1 scalar output (`Φ.dims = [1, 16, 1]`). -/
def IsSolverArchitecture (Φ : NeuralNetwork.ANN) : Prop :=
  Φ.dims = [1, 16, 1]

lemma isSolverArchitecture_def (Φ : NeuralNetwork.ANN) :
    IsSolverArchitecture Φ = (Φ.dims = [1, 16, 1]) := rfl

@[simp, grind =]
lemma isSolverArchitecture_iff {Φ : NeuralNetwork.ANN} :
    IsSolverArchitecture Φ ↔ Φ.dims = [1, 16, 1] := Iff.rfl

lemma isSolverArchitecture_iff_isSingleHiddenFFNN {Φ : NeuralNetwork.ANN} :
    IsSolverArchitecture Φ ↔ IsSingleHiddenFFNN 1 16 1 Φ := Iff.rfl

/-- Canonical `[1, 16, 1]` solver network with all weights and biases initialized to `0`. -/
def zeroSolverFFNN : NeuralNetwork.ANN :=
  singleHiddenFFNN (⟨0, 0⟩ : NeuralNetwork.AffineLayer 1 16)
    (⟨0, 0⟩ : NeuralNetwork.AffineLayer 16 1)

lemma zeroSolverFFNN_def :
    zeroSolverFFNN =
      singleHiddenFFNN (⟨0, 0⟩ : NeuralNetwork.AffineLayer 1 16)
        (⟨0, 0⟩ : NeuralNetwork.AffineLayer 16 1) := rfl

@[simp, grind =]
lemma inDim_zeroSolverFFNN : zeroSolverFFNN.inDim = 1 := rfl

@[simp, grind =]
lemma outDim_zeroSolverFFNN : zeroSolverFFNN.outDim = 1 := rfl

@[simp, grind =]
lemma dims_zeroSolverFFNN : zeroSolverFFNN.dims = [1, 16, 1] := rfl

@[simp, grind =]
lemma length_zeroSolverFFNN : zeroSolverFFNN.length = 2 := rfl

/-- `zeroSolverFFNN` satisfies `IsSolverArchitecture`. -/
theorem isSolverArchitecture_zeroSolverFFNN : IsSolverArchitecture zeroSolverFFNN := rfl

/-- The `[1, 16, 1]` solver template `zeroSolverFFNN` has exactly `49` learnable scalar parameters
(`16 * 2 = 32` hidden parameters and `1 * 17 = 17` output parameters). -/
@[simp, grind =]
theorem paramCount_zeroSolverFFNN : zeroSolverFFNN.paramCount = 49 := rfl

/-- Populate a `[1, 16, 1]` solver network from a flat parameter vector `θ : Fin 49 → ℝ`. -/
def solverFFNNOfParams (θ : Fin 49 → ℝ) : NeuralNetwork.ANN :=
  ⟨1, 1, zeroSolverFFNN.chain.ofParams θ⟩

lemma solverFFNNOfParams_def (θ : Fin 49 → ℝ) :
    solverFFNNOfParams θ = ⟨1, 1, zeroSolverFFNN.chain.ofParams θ⟩ := rfl

@[simp, grind =]
lemma inDim_solverFFNNOfParams (θ : Fin 49 → ℝ) :
    (solverFFNNOfParams θ).inDim = 1 := rfl

@[simp, grind =]
lemma outDim_solverFFNNOfParams (θ : Fin 49 → ℝ) :
    (solverFFNNOfParams θ).outDim = 1 := rfl

@[simp, grind =]
lemma chain_solverFFNNOfParams (θ : Fin 49 → ℝ) :
    (solverFFNNOfParams θ).chain = zeroSolverFFNN.chain.ofParams θ := rfl

/-- Explicit decomposition of `solverFFNNOfParams θ` into its 32-parameter hidden affine layer and
17-parameter linear output layer. -/
theorem solverFFNNOfParams_eq_singleHiddenFFNN (θ : Fin 49 → ℝ) :
    solverFFNNOfParams θ =
      singleHiddenFFNN
        (NeuralNetwork.AffineLayer.ofParams (m := 1) (n := 16) fun p ↦ θ (Fin.castAdd 17 p))
        (NeuralNetwork.AffineLayer.ofParams (m := 16) (n := 1) fun q ↦ θ (Fin.natAdd 32 q)) := rfl

@[simp, grind =]
lemma dims_solverFFNNOfParams (θ : Fin 49 → ℝ) :
    (solverFFNNOfParams θ).dims = [1, 16, 1] := rfl

/-- Every network `solverFFNNOfParams θ` satisfies `IsSolverArchitecture`. -/
theorem isSolverArchitecture_solverFFNNOfParams (θ : Fin 49 → ℝ) :
    IsSolverArchitecture (solverFFNNOfParams θ) := rfl

/-- Scalar spatial evaluation `x ↦ y_hat(x)` of an `ANN` with 1 input neuron, `Real.tanh` hidden
activation, and 1 linear output neuron. -/
noncomputable def evalSolverFFNN (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) (x : ℝ) : ℝ :=
  Φ.realizeAt Real.tanh hin hout (fun _ ↦ x) 0

lemma evalSolverFFNN_def (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) :
    evalSolverFFNN Φ hin hout = fun x ↦ Φ.realizeAt Real.tanh hin hout (fun _ ↦ x) 0 := rfl

@[grind =]
lemma evalSolverFFNN_apply (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) (x : ℝ) :
    evalSolverFFNN Φ hin hout x = Φ.realizeAt Real.tanh hin hout (fun _ ↦ x) 0 := rfl

/-- Direct realization formula for `evalSolverFFNN` on `singleHiddenFFNN L₁ L₂` with `1` input and
`1` output neuron. -/
theorem evalSolverFFNN_singleHiddenFFNN {h : ℕ}
    (L₁ : NeuralNetwork.AffineLayer 1 h) (L₂ : NeuralNetwork.AffineLayer h 1) (x : ℝ) :
    evalSolverFFNN (singleHiddenFFNN L₁ L₂) rfl rfl x =
      L₂.eval (NeuralNetwork.multidimAct Real.tanh (L₁.eval (fun _ ↦ x))) 0 := rfl

/-- Scalar spatial evaluation `x ↦ y_hat(x; θ)` of the 49-parameter `[1, 16, 1]` `Real.tanh`
neural solver at parameter vector `θ : Fin 49 → ℝ`. -/
noncomputable def evalParamSolverFFNN (θ : Fin 49 → ℝ) (x : ℝ) : ℝ :=
  evalSolverFFNN (solverFFNNOfParams θ) rfl rfl x

lemma evalParamSolverFFNN_def (θ : Fin 49 → ℝ) :
    evalParamSolverFFNN θ = evalSolverFFNN (solverFFNNOfParams θ) rfl rfl := rfl

@[grind =]
lemma evalParamSolverFFNN_apply (θ : Fin 49 → ℝ) (x : ℝ) :
    evalParamSolverFFNN θ x = evalSolverFFNN (solverFFNNOfParams θ) rfl rfl x := rfl

/-- Direct single-hidden-layer evaluation formula for `evalParamSolverFFNN θ x`. -/
theorem evalParamSolverFFNN_eq_realize (θ : Fin 49 → ℝ) (x : ℝ) :
    evalParamSolverFFNN θ x =
      (NeuralNetwork.AffineLayer.ofParams (m := 16) (n := 1) fun q ↦ θ (Fin.natAdd 32 q)).eval
        (NeuralNetwork.multidimAct Real.tanh
          ((NeuralNetwork.AffineLayer.ofParams (m := 1) (n := 16)
            fun p ↦ θ (Fin.castAdd 17 p)).eval (fun _ ↦ x))) 0 := rfl

/-- Evaluating `zeroSolverFFNN` yields `0` at every spatial coordinate `x`. -/
@[simp, grind =]
theorem evalSolverFFNN_zeroSolverFFNN (x : ℝ) :
    evalSolverFFNN zeroSolverFFNN rfl rfl x = 0 := by
  have heq : evalSolverFFNN zeroSolverFFNN rfl rfl x =
      (⟨0, 0⟩ : NeuralNetwork.AffineLayer 16 1).eval
        (NeuralNetwork.multidimAct Real.tanh
          ((⟨0, 0⟩ : NeuralNetwork.AffineLayer 1 16).eval (fun _ ↦ x))) 0 := rfl
  rw [heq]
  simp [Matrix.zero_mulVec]

/-- Evaluating the parameterized solver at the zero parameter vector `θ = 0` yields `0`. -/
@[simp, grind =]
theorem evalParamSolverFFNN_zero (x : ℝ) :
    evalParamSolverFFNN 0 x = 0 := by
  rw [evalParamSolverFFNN_eq_realize]
  simp [Matrix.mulVec, dotProduct]

end ArchitectureDefs

/-! ### 5. Differential, Boundary, and Composite Physics-Informed Loss Functionals -/

section CollocationLosses

/-- Mean-squared interior differential-equation collocation loss
`L_d = (1 / |ι|) ∑_i (L_op (pts i) (jet6 yHat (pts i)) - f (pts i)) ^ 2`, defined directly via
`NeuralNetwork.physicsLoss`. -/
noncomputable def diffLoss {ι : Type*} [Fintype ι]
    (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ) (pts : ι → ℝ) (yHat : ℝ → ℝ) : ℝ :=
  NeuralNetwork.physicsLoss (fun u x ↦ L_op x (jet6 u x)) f pts yHat

lemma diffLoss_def {ι : Type*} [Fintype ι]
    (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ) (pts : ι → ℝ) (yHat : ℝ → ℝ) :
    diffLoss L_op f pts yHat =
      NeuralNetwork.physicsLoss (fun u x ↦ L_op x (jet6 u x)) f pts yHat := rfl

/-- Six-term squared Lidstone boundary condition loss `L_{bc}` at endpoints `a` and `b` matching
even-order traces `y, y'', y^{(4)}`. -/
noncomputable def lidstoneBoundaryLoss (a b : ℝ) (bc : LidstoneBoundaryValues)
    (yHat : ℝ → ℝ) : ℝ :=
  (yHat a - bc.valLeft) ^ 2 +
  (iteratedDeriv 2 yHat a - bc.deriv2Left) ^ 2 +
  (iteratedDeriv 4 yHat a - bc.deriv4Left) ^ 2 +
  (yHat b - bc.valRight) ^ 2 +
  (iteratedDeriv 2 yHat b - bc.deriv2Right) ^ 2 +
  (iteratedDeriv 4 yHat b - bc.deriv4Right) ^ 2

lemma lidstoneBoundaryLoss_def (a b : ℝ) (bc : LidstoneBoundaryValues) (yHat : ℝ → ℝ) :
    lidstoneBoundaryLoss a b bc yHat =
      (yHat a - bc.valLeft) ^ 2 +
      (iteratedDeriv 2 yHat a - bc.deriv2Left) ^ 2 +
      (iteratedDeriv 4 yHat a - bc.deriv4Left) ^ 2 +
      (yHat b - bc.valRight) ^ 2 +
      (iteratedDeriv 2 yHat b - bc.deriv2Right) ^ 2 +
      (iteratedDeriv 4 yHat b - bc.deriv4Right) ^ 2 := rfl

/-- Section 2 squared-component total loss `L = L_d ^ 2 + L_{bc} ^ 2`. -/
noncomputable def totalLossSq {ι : Type*} [Fintype ι]
    (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ) (pts : ι → ℝ)
    (a b : ℝ) (bc : LidstoneBoundaryValues) (yHat : ℝ → ℝ) : ℝ :=
  diffLoss L_op f pts yHat ^ 2 + lidstoneBoundaryLoss a b bc yHat ^ 2

lemma totalLossSq_def {ι : Type*} [Fintype ι]
    (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ) (pts : ι → ℝ)
    (a b : ℝ) (bc : LidstoneBoundaryValues) (yHat : ℝ → ℝ) :
    totalLossSq L_op f pts a b bc yHat =
      diffLoss L_op f pts yHat ^ 2 + lidstoneBoundaryLoss a b bc yHat ^ 2 := rfl

/-- Section 3 additive composite physics-informed loss `𝓛 = 𝓛_d + 𝓛_b`. -/
noncomputable def totalLossSum {ι : Type*} [Fintype ι]
    (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ) (pts : ι → ℝ)
    (a b : ℝ) (bc : LidstoneBoundaryValues) (yHat : ℝ → ℝ) : ℝ :=
  diffLoss L_op f pts yHat + lidstoneBoundaryLoss a b bc yHat

lemma totalLossSum_def {ι : Type*} [Fintype ι]
    (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ) (pts : ι → ℝ)
    (a b : ℝ) (bc : LidstoneBoundaryValues) (yHat : ℝ → ℝ) :
    totalLossSum L_op f pts a b bc yHat =
      diffLoss L_op f pts yHat + lidstoneBoundaryLoss a b bc yHat := rfl

/-- Parameterized Section 2 squared-component objective `θ ↦ L(evalParamSolverFFNN θ)` on `ℝ^49`. -/
noncomputable def paramTotalLossSq {ι : Type*} [Fintype ι]
    (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ) (pts : ι → ℝ)
    (a b : ℝ) (bc : LidstoneBoundaryValues) (θ : Fin 49 → ℝ) : ℝ :=
  totalLossSq L_op f pts a b bc (evalParamSolverFFNN θ)

lemma paramTotalLossSq_def {ι : Type*} [Fintype ι]
    (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ) (pts : ι → ℝ)
    (a b : ℝ) (bc : LidstoneBoundaryValues) (θ : Fin 49 → ℝ) :
    paramTotalLossSq L_op f pts a b bc θ =
      totalLossSq L_op f pts a b bc (evalParamSolverFFNN θ) := rfl

/-- Parameterized Section 3 additive objective `θ ↦ 𝓛(evalParamSolverFFNN θ)` on `ℝ^49`. -/
noncomputable def paramTotalLossSum {ι : Type*} [Fintype ι]
    (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ) (pts : ι → ℝ)
    (a b : ℝ) (bc : LidstoneBoundaryValues) (θ : Fin 49 → ℝ) : ℝ :=
  totalLossSum L_op f pts a b bc (evalParamSolverFFNN θ)

lemma paramTotalLossSum_def {ι : Type*} [Fintype ι]
    (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ) (pts : ι → ℝ)
    (a b : ℝ) (bc : LidstoneBoundaryValues) (θ : Fin 49 → ℝ) :
    paramTotalLossSum L_op f pts a b bc θ =
      totalLossSum L_op f pts a b bc (evalParamSolverFFNN θ) := rfl

end CollocationLosses

end Papers.arxiv_2509_11541

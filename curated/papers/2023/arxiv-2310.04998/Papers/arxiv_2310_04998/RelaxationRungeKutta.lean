module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Srinivasan, Jose E. Castillo, "High
   Order Mimetic Symplectic Methods For Hamiltonian Systems", arXiv:2310.04998 (v1),
   https://arxiv.org/abs/2310.04998. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2310_04998.MimeticContinuum

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Relaxation Runge–Kutta Methods, Cooper–Sanz-Serna Symplecticity, and Wave Energy Conservation

This module formalizes Section 3.1 ("Relaxation Runge Kutta Scheme", lines 231–262, Eqs. 26–31) of
Srinivasan and Castillo, *High Order Mimetic Symplectic Methods For Hamiltonian Systems*
(`arXiv:2310.04998v1`), under standard Lean axioms.

## Main declarations

- Explicit Runge–Kutta stages, update direction, and classical RK4 tableau:
  - `Papers.«arxiv-2310.04998».explicitRKStageY`,
    `Papers.«arxiv-2310.04998».explicitRKStageK`,
    `Papers.«arxiv-2310.04998».explicitRKDirection`,
    `Papers.«arxiv-2310.04998».explicitRKStep`,
    `Papers.«arxiv-2310.04998».explicitRKStageY_isStageSolution`,
    `Papers.«arxiv-2310.04998».rk4Tableau`,
    `Papers.«arxiv-2310.04998».rk4Tableau_isExplicit`,
    `Papers.«arxiv-2310.04998».rk4Tableau_isNodeConsistent`,
    `Papers.«arxiv-2310.04998».rk4Tableau_sum_weights`.
- Cooper–Sanz-Serna symplecticity matrix and explicit non-symplecticity:
  - `Papers.«arxiv-2310.04998».symplecticRKMatrix`,
    `Papers.«arxiv-2310.04998».IsSymplecticTableau`,
    `Papers.«arxiv-2310.04998».not_isSymplecticTableau_of_isExplicit`.
- Inner-product energy-norm expansion of standard explicit RK steps:
  - `Papers.«arxiv-2310.04998».norm_sq_explicitRKStep_sub`,
    `Papers.«arxiv-2310.04998».norm_sq_explicitRKStep_sub_of_orthogonal`.
- Relaxation Runge–Kutta (RRK) step and exact norm conservation:
  - `Papers.«arxiv-2310.04998».rrkStep`,
    `Papers.«arxiv-2310.04998».rrkGammaExact`,
    `Papers.«arxiv-2310.04998».norm_sq_rrkStep`,
    `Papers.«arxiv-2310.04998».norm_sq_rrkStep_eq`,
    `Papers.«arxiv-2310.04998».norm_rrkStep_le`.
- Semi-discrete wave-equation RRK quadratic energy conservation and Eq. (31) comparison:
  - `Papers.«arxiv-2310.04998».waveEnergyQuad`,
    `Papers.«arxiv-2310.04998».waveEnergyQuad_rrk_eq`,
    `Papers.«arxiv-2310.04998».waveEnergyQuad_rrk_preserved`,
    `Papers.«arxiv-2310.04998».waveEnergyLiteralEq31`,
    `Papers.«arxiv-2310.04998».waveEnergyQuad_literalEq31_ne_at_zero`.
- Bisection root-solver convergence for `RRK-root`:
  - `Papers.«arxiv-2310.04998».bisectionStep`,
    `Papers.«arxiv-2310.04998».bisectionIter`,
    `Papers.«arxiv-2310.04998».bisectionIter_bracket`,
    `Papers.«arxiv-2310.04998».bisectionIter_width`,
    `Papers.«arxiv-2310.04998».bisectionIter_midpoint_dist_le`.

## Source correspondence

- `SymplecticMethods_Report.tex`, Section 3.1 ("Relaxation Runge Kutta Scheme", lines 231–262):
  - Eqs. (26)–(27) (lines 232–236): `explicitRKStageY`, `explicitRKStageK`,
    `explicitRKDirection`, `explicitRKStep`, `explicitRKStageY_isStageSolution`, `rk4Tableau`.
  - Cooper–Sanz-Serna symplecticity criterion (line 237): `symplecticRKMatrix`,
    `IsSymplecticTableau`, `not_isSymplecticTableau_of_isExplicit`.
  - Eq. (28) (lines 241–244): `norm_sq_explicitRKStep_sub`,
    `norm_sq_explicitRKStep_sub_of_orthogonal`.
  - Eq. (29) (lines 245–248): `rrkStep`, `rrkGammaExact`, `norm_sq_rrkStep_eq`,
    `norm_rrkStep_le`.
  - Eqs. (30)–(31) (lines 250–260): `waveEnergyQuad`, `waveEnergyQuad_rrk_eq`,
    `waveEnergyQuad_rrk_preserved`, `waveEnergyQuad_literalEq31_ne_at_zero`.
  - Bisection solver for `RRK-root` (line 261): `bisectionStep`, `bisectionIter`,
    `bisectionIter_bracket`, `bisectionIter_width`, `bisectionIter_midpoint_dist_le`.
  See `README.md` (`## Formalization Notes`) for notes on Eqs. (27) and (31).
-/

public section

namespace Papers.arxiv_2310_04998

open Matrix
open scoped RealInnerProductSpace

/-! ### Part 1: Explicit Runge–Kutta Stages, Update Direction, and Classical RK4 Tableau -/

section ExplicitRK

variable {s : ℕ} {E : Type*}

/-- Structural recursion over natural stage index `k` computing explicit Runge–Kutta stage
states `Y_k` from strictly earlier stages `j.1 < k`. -/
def explicitRKStageYRec [AddCommMonoid E] [Module ℝ E]
    (T : ButcherTableau s) (f : ℝ → E → E) (t dt : ℝ) (u : E) : ℕ → E
  | 0 => u
  | k + 1 =>
    if hk : k + 1 < s then
      let i : Fin s := ⟨k + 1, hk⟩
      u + dt • ∑ j ∈ (Finset.univ.filter (fun j : Fin s ↦ j.1 < k + 1)).attach,
        have _hj : j.1.1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_filter.mp j.2).2
        T.matrix i j.1 • f (t + T.nodes j.1 * dt) (explicitRKStageYRec T f t dt u j.1.1)
    else u

/-- Explicit Runge–Kutta stage state $Y_i = u + \Delta t \sum_{j < i} a_{ij} k_j$ computed
recursively over `i : Fin s`. -/
def explicitRKStageY [AddCommMonoid E] [Module ℝ E]
    (T : ButcherTableau s) (f : ℝ → E → E) (t dt : ℝ) (u : E) (i : Fin s) : E :=
  explicitRKStageYRec T f t dt u i.1

/-- Explicit Runge–Kutta stage slope $k_i = f(t + c_i \Delta t, Y_i)$ at stage `i : Fin s`. -/
def explicitRKStageK [AddCommMonoid E] [Module ℝ E]
    (T : ButcherTableau s) (f : ℝ → E → E) (t dt : ℝ) (u : E) (i : Fin s) : E :=
  f (t + T.nodes i * dt) (explicitRKStageY T f t dt u i)

/-- Definitional unfolding of `explicitRKStageK`. -/
theorem explicitRKStageK_def [AddCommMonoid E] [Module ℝ E]
    (T : ButcherTableau s) (f : ℝ → E → E) (t dt : ℝ) (u : E) :
    explicitRKStageK T f t dt u =
      fun i ↦ f (t + T.nodes i * dt) (explicitRKStageY T f t dt u i) := by rfl

/-- Evaluation formula for `explicitRKStageK` at stage `i : Fin s`. -/
@[simp, grind =]
theorem explicitRKStageK_apply [AddCommMonoid E] [Module ℝ E]
    (T : ButcherTableau s) (f : ℝ → E → E) (t dt : ℝ) (u : E) (i : Fin s) :
    explicitRKStageK T f t dt u i =
      f (t + T.nodes i * dt) (explicitRKStageY T f t dt u i) := by rfl

section StageAlgebra

variable [AddCommMonoid E] [Module ℝ E]

/-- Recursive stage-state identity $Y_i = u + \Delta t \sum_{j < i} a_{ij} k_j$. -/
theorem explicitRKStageY_apply (T : ButcherTableau s) (f : ℝ → E → E) (t dt : ℝ) (u : E)
    (i : Fin s) :
    explicitRKStageY T f t dt u i =
      u + dt • ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j < i),
        T.matrix i j • explicitRKStageK T f t dt u j := by
  rcases i with ⟨_ | k, hk⟩
  · have hemp : Finset.univ.filter (fun j : Fin s ↦ j < ⟨0, hk⟩) = ∅ := by
      ext j
      simp [Fin.lt_def]
    simp [explicitRKStageY, explicitRKStageYRec, hemp]
  · simp only [explicitRKStageY, explicitRKStageYRec, hk, ↓reduceDIte, explicitRKStageK_apply,
      Fin.lt_def]
    congr 2
    exact Finset.sum_attach
      (Finset.univ.filter (fun j : Fin s ↦ j.1 < k + 1))
      (fun j : Fin s ↦
        T.matrix ⟨k + 1, hk⟩ j • f (t + T.nodes j * dt) (explicitRKStageYRec T f t dt u j.1))

/-- First stage state of an explicit Runge–Kutta method equals the initial state `u`. -/
@[simp, grind =]
theorem explicitRKStageY_zero (T : ButcherTableau s) (f : ℝ → E → E) (t dt : ℝ) (u : E)
    (h0 : 0 < s) :
    explicitRKStageY T f t dt u ⟨0, h0⟩ = u := by
  simp [explicitRKStageY, explicitRKStageYRec]

/-- For an explicit Butcher tableau (`a_{ij} = 0` for `i ≤ j`), the stage-state sum extends
over all `j : Fin s`. -/
theorem explicitRKStageY_apply_of_isExplicit {T : ButcherTableau s} (hT : T.IsExplicit)
    (f : ℝ → E → E) (t dt : ℝ) (u : E) (i : Fin s) :
    explicitRKStageY T f t dt u i =
      u + dt • ∑ j : Fin s, T.matrix i j • explicitRKStageK T f t dt u j := by
  rw [explicitRKStageY_apply]
  congr 2
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  rw [Finset.mem_filter, not_and_or] at hj
  have hle : i ≤ j := not_lt.mp (hj.resolve_left (fun h ↦ h (Finset.mem_univ j)))
  rw [hT i j hle, zero_smul]

/-- For an explicit Butcher tableau and an autonomous vector field `fun _ ↦ f t`, the recursive
stage vector `explicitRKStageY` solves `T.IsStageSolution (f t) dt u`. -/
theorem explicitRKStageY_isStageSolution {T : ButcherTableau s} (hT : T.IsExplicit)
    (f : ℝ → E → E) (t dt : ℝ) (u : E) :
    T.IsStageSolution (f t) dt u (explicitRKStageY T (fun _ ↦ f t) t dt u) := by
  rw [ButcherTableau.isStageSolution_iff_forall]
  intro i
  symm
  simpa only [explicitRKStageK_apply] using
    explicitRKStageY_apply_of_isExplicit hT (fun _ ↦ f t) t dt u i

/-- Weighted explicit Runge–Kutta update direction $d = \sum_{i=1}^s b_i k_i$. -/
def explicitRKDirection (T : ButcherTableau s) (f : ℝ → E → E) (t dt : ℝ) (u : E) : E :=
  ∑ i : Fin s, T.weights i • explicitRKStageK T f t dt u i

/-- Definitional unfolding of `explicitRKDirection`. -/
theorem explicitRKDirection_def (T : ButcherTableau s) (f : ℝ → E → E) (t dt : ℝ) (u : E) :
    explicitRKDirection T f t dt u =
      ∑ i : Fin s, T.weights i • explicitRKStageK T f t dt u i := by rfl

/-- Evaluation formula for `explicitRKDirection`. -/
@[simp, grind =]
theorem explicitRKDirection_apply (T : ButcherTableau s) (f : ℝ → E → E) (t dt : ℝ) (u : E) :
    explicitRKDirection T f t dt u =
      ∑ i : Fin s, T.weights i • explicitRKStageK T f t dt u i := by rfl

/-- Standard explicit Runge–Kutta one-step update $u^{n+1} = u^n + \Delta t \sum_{i=1}^s b_i k_i$
(Eq. 26). -/
def explicitRKStep (T : ButcherTableau s) (f : ℝ → E → E) (t dt : ℝ) (u : E) : E :=
  u + dt • explicitRKDirection T f t dt u

/-- Definitional unfolding of `explicitRKStep`. -/
theorem explicitRKStep_def (T : ButcherTableau s) (f : ℝ → E → E) (t dt : ℝ) (u : E) :
    explicitRKStep T f t dt u = u + dt • explicitRKDirection T f t dt u := by rfl

/-- Evaluation formula for `explicitRKStep`. -/
@[simp, grind =]
theorem explicitRKStep_apply (T : ButcherTableau s) (f : ℝ → E → E) (t dt : ℝ) (u : E) :
    explicitRKStep T f t dt u = u + dt • explicitRKDirection T f t dt u := by rfl

/-- On an autonomous right-hand side `fun _ ↦ f t`, `explicitRKStep` coincides with
`ButcherTableau.stageOut` applied to `explicitRKStageY`. -/
theorem explicitRKStep_autonomous_eq_stageOut (T : ButcherTableau s) (f : ℝ → E → E)
    (t dt : ℝ) (u : E) :
    explicitRKStep T (fun _ ↦ f t) t dt u =
      T.stageOut (f t) dt u (explicitRKStageY T (fun _ ↦ f t) t dt u) := by rfl

end StageAlgebra

end ExplicitRK

section ClassicalRK4

/-- Classical 4-stage explicit Runge–Kutta Butcher tableau (`c = [0, 1/2, 1/2, 1]`,
`b = [1/6, 1/3, 1/3, 1/6]`, `a_{1,0} = 1/2`, `a_{2,1} = 1/2`, `a_{3,2} = 1`). -/
noncomputable def rk4Tableau : ButcherTableau 4 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => 1 / 2
    | 2, 1 => 1 / 2
    | 3, 2 => 1
    | _, _ => 0
  weights := fun i ↦
    match i.1 with
    | 0 => 1 / 6
    | 1 => 1 / 3
    | 2 => 1 / 3
    | _ => 1 / 6
  nodes := fun i ↦
    match i.1 with
    | 0 => 0
    | 1 => 1 / 2
    | 2 => 1 / 2
    | _ => 1

/-- Definitional unfolding of `rk4Tableau`. -/
theorem rk4Tableau_def :
    rk4Tableau =
      ⟨Matrix.of fun i j ↦
        match i.1, j.1 with
        | 1, 0 => 1 / 2
        | 2, 1 => 1 / 2
        | 3, 2 => 1
        | _, _ => 0,
      fun i ↦
        match i.1 with
        | 0 => 1 / 6
        | 1 => 1 / 3
        | 2 => 1 / 3
        | _ => 1 / 6,
      fun i ↦
        match i.1 with
        | 0 => 0
        | 1 => 1 / 2
        | 2 => 1 / 2
        | _ => 1⟩ := by rfl

/-- Upper-triangular entries `i ≤ j` of `rk4Tableau.matrix` vanish. -/
@[simp, grind =]
theorem rk4Tableau_matrix_of_le {i j : Fin 4} (hij : i ≤ j) :
    rk4Tableau.matrix i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [rk4Tableau]

/-- Subdiagonal matrix entry `a_{1,0} = 1 / 2` of `rk4Tableau`. -/
@[simp, grind =]
theorem rk4Tableau_matrix_one_zero : rk4Tableau.matrix 1 0 = 1 / 2 := by rfl

/-- Subdiagonal matrix entry `a_{2,1} = 1 / 2` of `rk4Tableau`. -/
@[simp, grind =]
theorem rk4Tableau_matrix_two_one : rk4Tableau.matrix 2 1 = 1 / 2 := by rfl

/-- Subdiagonal matrix entry `a_{3,2} = 1` of `rk4Tableau`. -/
@[simp, grind =]
theorem rk4Tableau_matrix_three_two : rk4Tableau.matrix 3 2 = 1 := by rfl

/-- Quadrature weight `b_0 = 1 / 6` of `rk4Tableau`. -/
@[simp, grind =]
theorem rk4Tableau_weights_zero : rk4Tableau.weights 0 = 1 / 6 := by rfl

/-- Quadrature weight `b_1 = 1 / 3` of `rk4Tableau`. -/
@[simp, grind =]
theorem rk4Tableau_weights_one : rk4Tableau.weights 1 = 1 / 3 := by rfl

/-- Quadrature weight `b_2 = 1 / 3` of `rk4Tableau`. -/
@[simp, grind =]
theorem rk4Tableau_weights_two : rk4Tableau.weights 2 = 1 / 3 := by rfl

/-- Quadrature weight `b_3 = 1 / 6` of `rk4Tableau`. -/
@[simp, grind =]
theorem rk4Tableau_weights_three : rk4Tableau.weights 3 = 1 / 6 := by rfl

/-- Stage node `c_0 = 0` of `rk4Tableau`. -/
@[simp, grind =]
theorem rk4Tableau_nodes_zero : rk4Tableau.nodes 0 = 0 := by rfl

/-- Stage node `c_1 = 1 / 2` of `rk4Tableau`. -/
@[simp, grind =]
theorem rk4Tableau_nodes_one : rk4Tableau.nodes 1 = 1 / 2 := by rfl

/-- Stage node `c_2 = 1 / 2` of `rk4Tableau`. -/
@[simp, grind =]
theorem rk4Tableau_nodes_two : rk4Tableau.nodes 2 = 1 / 2 := by rfl

/-- Stage node `c_3 = 1` of `rk4Tableau`. -/
@[simp, grind =]
theorem rk4Tableau_nodes_three : rk4Tableau.nodes 3 = 1 := by rfl

/-- The classical 4-stage Runge–Kutta tableau `rk4Tableau` is explicit. -/
theorem rk4Tableau_isExplicit : rk4Tableau.IsExplicit :=
  fun _ _ hij ↦ rk4Tableau_matrix_of_le hij

/-- The classical 4-stage Runge–Kutta tableau `rk4Tableau` is node-consistent. -/
theorem rk4Tableau_isNodeConsistent : rk4Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  rw [Fin.sum_univ_four]
  fin_cases i <;> norm_num [rk4Tableau]

/-- The quadrature weights of `rk4Tableau` sum to `1`. -/
theorem rk4Tableau_sum_weights : ∑ i : Fin 4, rk4Tableau.weights i = 1 := by
  rw [Fin.sum_univ_four]
  norm_num [rk4Tableau]

/-- The classical 4-stage Runge–Kutta tableau satisfies all order-3 Butcher conditions. -/
theorem rk4Tableau_isOrderThree : rk4Tableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_four]
  norm_num [rk4Tableau]

end ClassicalRK4

/-! ### Part 2: Cooper–Sanz-Serna Symplecticity Matrix -/

section SymplecticityMatrix

variable {s : ℕ}

/-- Cooper–Sanz-Serna symplecticity matrix $M_{ij} = b_i a_{ij} + b_j a_{ji} - b_i b_j$
associated with an `s`-stage Butcher tableau `T`. -/
def symplecticRKMatrix (T : ButcherTableau s) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j ↦
    T.weights i * T.matrix i j + T.weights j * T.matrix j i - T.weights i * T.weights j

/-- Definitional unfolding of `symplecticRKMatrix`. -/
theorem symplecticRKMatrix_def (T : ButcherTableau s) :
    symplecticRKMatrix T =
      Matrix.of fun i j ↦
        T.weights i * T.matrix i j + T.weights j * T.matrix j i -
          T.weights i * T.weights j := by rfl

/-- Entrywise formula for `symplecticRKMatrix`. -/
@[simp, grind =]
theorem symplecticRKMatrix_apply (T : ButcherTableau s) (i j : Fin s) :
    symplecticRKMatrix T i j =
      T.weights i * T.matrix i j + T.weights j * T.matrix j i -
        T.weights i * T.weights j := by rfl

/-- Cooper–Sanz-Serna symplecticity condition $M = 0$ for a Butcher tableau `T`. -/
def IsSymplecticTableau (T : ButcherTableau s) : Prop :=
  symplecticRKMatrix T = 0

/-- Definitional unfolding of `IsSymplecticTableau`. -/
theorem isSymplecticTableau_def (T : ButcherTableau s) :
    IsSymplecticTableau T = (symplecticRKMatrix T = 0) := by rfl

/-- Entrywise characterization of `IsSymplecticTableau`. -/
@[simp, grind =]
theorem isSymplecticTableau_iff {T : ButcherTableau s} :
    IsSymplecticTableau T ↔
      ∀ i j : Fin s,
        T.weights i * T.matrix i j + T.weights j * T.matrix j i -
          T.weights i * T.weights j = 0 := by
  simp [IsSymplecticTableau, ← Matrix.ext_iff]

/-- The implicit midpoint tableau is symplectic in the sense of Cooper–Sanz-Serna. -/
theorem implicitMidpointTableau_isSymplectic : IsSymplecticTableau implicitMidpointTableau := by
  rw [isSymplecticTableau_iff]
  intro i j
  fin_cases i
  fin_cases j
  norm_num

/-- No explicit Runge–Kutta tableau with at least one nonzero weight can satisfy the
Cooper–Sanz-Serna symplecticity condition `M = 0`, because `M_{ii} = -b_i^2 ≠ 0`. -/
theorem not_isSymplecticTableau_of_isExplicit {T : ButcherTableau s}
    (hT : T.IsExplicit) (hb : ∃ i : Fin s, T.weights i ≠ 0) :
    ¬ IsSymplecticTableau T := by
  intro hM
  obtain ⟨i, hbi⟩ := hb
  have hii := (isSymplecticTableau_iff.mp hM) i i
  rw [hT i i le_rfl] at hii
  have hmul : T.weights i ^ 2 = T.weights i * T.weights i := sq (T.weights i)
  have hsq : T.weights i ^ 2 = 0 := by linarith
  exact hbi (sq_eq_zero_iff.mp hsq)

/-- Corollary for explicit tableaus whose weights sum to `1` (requiring `0 < s` implicitly). -/
theorem not_isSymplecticTableau_of_isExplicit_of_sum_weights_eq_one {T : ButcherTableau s}
    (hT : T.IsExplicit) (hsum : ∑ i : Fin s, T.weights i = 1) :
    ¬ IsSymplecticTableau T := by
  refine not_isSymplecticTableau_of_isExplicit hT ?_
  by_contra! hall
  simp [hall] at hsum

/-- The classical 4-stage explicit Runge–Kutta tableau is not symplectic. -/
theorem not_rk4Tableau_isSymplectic : ¬ IsSymplecticTableau rk4Tableau :=
  not_isSymplecticTableau_of_isExplicit_of_sum_weights_eq_one
    rk4Tableau_isExplicit rk4Tableau_sum_weights

end SymplecticityMatrix

/-! ### Part 3: Inner-Product Norm Expansion of Standard Explicit RK Steps -/

section ExplicitRKNormExpansion

variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner-product energy-norm expansion of a standard explicit Runge–Kutta step (Eq. 28):
$$\|u^{n+1}\|^2 - \|u\|^2 = 2 \Delta t \sum_j b_j \langle y_j, k_j \rangle
  - 2 \Delta t^2 \sum_{i,j} b_i a_{ij} \langle k_j, k_i \rangle
  + \Delta t^2 \sum_{i,j} b_i b_j \langle k_j, k_i \rangle.$$ -/
theorem norm_sq_explicitRKStep_sub {T : ButcherTableau s} (hT : T.IsExplicit)
    (f : ℝ → E → E) (t dt : ℝ) (u : E) :
    ‖explicitRKStep T f t dt u‖ ^ 2 - ‖u‖ ^ 2 =
      2 * dt * ∑ j : Fin s,
        T.weights j * Inner.inner ℝ (explicitRKStageY T f t dt u j)
          (explicitRKStageK T f t dt u j) -
      2 * dt ^ 2 * ∑ i : Fin s, ∑ j : Fin s,
        T.weights i * T.matrix i j *
          Inner.inner ℝ (explicitRKStageK T f t dt u j) (explicitRKStageK T f t dt u i) +
      dt ^ 2 * ∑ i : Fin s, ∑ j : Fin s,
        T.weights i * T.weights j *
          Inner.inner ℝ (explicitRKStageK T f t dt u j) (explicitRKStageK T f t dt u i) := by
  let y := explicitRKStageY T f t dt u
  let k := explicitRKStageK T f t dt u
  let d := explicitRKDirection T f t dt u
  have hy_eq : ∀ j : Fin s, y j = u + dt • ∑ i : Fin s, T.matrix j i • k i :=
    fun j ↦ explicitRKStageY_apply_of_isExplicit hT f t dt u j
  have hstep : ‖explicitRKStep T f t dt u‖ ^ 2 - ‖u‖ ^ 2 =
      2 * dt * Inner.inner ℝ u d + dt ^ 2 * Inner.inner ℝ d d := by
    rw [explicitRKStep_apply, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    have habs : (|dt| * ‖d‖) ^ 2 = dt ^ 2 * ‖d‖ ^ 2 := by
      rw [mul_pow, sq_abs]
    linarith
  have hud : Inner.inner ℝ u d =
      (∑ j : Fin s, T.weights j * Inner.inner ℝ (y j) (k j)) -
        dt * ∑ i : Fin s, ∑ j : Fin s,
          T.weights i * T.matrix i j * Inner.inner ℝ (k j) (k i) := by
    have h1 : Inner.inner ℝ u d = ∑ j : Fin s, T.weights j * Inner.inner ℝ u (k j) := by
      simp only [d, explicitRKDirection_apply, inner_sum, real_inner_smul_right]
      rfl
    have h2 : ∀ j : Fin s, Inner.inner ℝ u (k j) =
        Inner.inner ℝ (y j) (k j) -
          dt * ∑ i : Fin s, T.matrix j i * Inner.inner ℝ (k i) (k j) := by
      intro j
      have hyj := congrArg (fun z ↦ Inner.inner ℝ z (k j)) (hy_eq j)
      simp only [inner_add_left, real_inner_smul_left, sum_inner] at hyj
      linarith
    have h3 : (∑ j : Fin s, T.weights j *
          (Inner.inner ℝ (y j) (k j) -
            dt * ∑ i : Fin s, T.matrix j i * Inner.inner ℝ (k i) (k j))) =
        (∑ j : Fin s, T.weights j * Inner.inner ℝ (y j) (k j)) -
          dt * ∑ j : Fin s, ∑ i : Fin s,
            T.weights j * T.matrix j i * Inner.inner ℝ (k i) (k j) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h1]
    simp_rw [h2]
    exact h3
  have hdd : Inner.inner ℝ d d =
      ∑ i : Fin s, ∑ j : Fin s,
        T.weights i * T.weights j * Inner.inner ℝ (k j) (k i) := by
    simp only [d, explicitRKDirection_apply, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (k i) (k j)]
    ring
  rw [hstep, hud, hdd]
  ring

/-- Specialization of Eq. (28) to conservative systems where every stage slope `k_j` is
orthogonal to its stage state `y_j` (line 244). -/
theorem norm_sq_explicitRKStep_sub_of_orthogonal {T : ButcherTableau s} (hT : T.IsExplicit)
    (f : ℝ → E → E) (t dt : ℝ) (u : E)
    (hcons : ∀ j : Fin s,
      Inner.inner ℝ (explicitRKStageY T f t dt u j) (explicitRKStageK T f t dt u j) = 0) :
    ‖explicitRKStep T f t dt u‖ ^ 2 - ‖u‖ ^ 2 =
      -2 * dt ^ 2 * ∑ i : Fin s, ∑ j : Fin s,
        T.weights i * T.matrix i j *
          Inner.inner ℝ (explicitRKStageK T f t dt u j) (explicitRKStageK T f t dt u i) +
      dt ^ 2 * ∑ i : Fin s, ∑ j : Fin s,
        T.weights i * T.weights j *
          Inner.inner ℝ (explicitRKStageK T f t dt u j) (explicitRKStageK T f t dt u i) := by
  rw [norm_sq_explicitRKStep_sub hT]
  simp only [hcons, mul_zero, Finset.sum_const_zero, zero_sub]
  ring

/-- Equivalent form of Eq. (28) expressing the quadratic step defect via the Cooper–Sanz-Serna
symplecticity matrix `symplecticRKMatrix T`. -/
theorem norm_sq_explicitRKStep_sub_eq_symplecticRKMatrix {T : ButcherTableau s}
    (hT : T.IsExplicit) (f : ℝ → E → E) (t dt : ℝ) (u : E) :
    ‖explicitRKStep T f t dt u‖ ^ 2 - ‖u‖ ^ 2 =
      2 * dt * ∑ j : Fin s,
        T.weights j * Inner.inner ℝ (explicitRKStageY T f t dt u j)
          (explicitRKStageK T f t dt u j) -
      dt ^ 2 * ∑ i : Fin s, ∑ j : Fin s,
        symplecticRKMatrix T i j *
          Inner.inner ℝ (explicitRKStageK T f t dt u j) (explicitRKStageK T f t dt u i) := by
  let k := explicitRKStageK T f t dt u
  have hsym : (∑ i : Fin s, ∑ j : Fin s,
        symplecticRKMatrix T i j * Inner.inner ℝ (k j) (k i)) =
      2 * (∑ i : Fin s, ∑ j : Fin s,
        T.weights i * T.matrix i j * Inner.inner ℝ (k j) (k i)) -
      (∑ i : Fin s, ∑ j : Fin s,
        T.weights i * T.weights j * Inner.inner ℝ (k j) (k i)) := by
    have hsplit : (∑ i : Fin s, ∑ j : Fin s,
          symplecticRKMatrix T i j * Inner.inner ℝ (k j) (k i)) =
        (∑ i : Fin s, ∑ j : Fin s,
          T.weights i * T.matrix i j * Inner.inner ℝ (k j) (k i)) +
        (∑ i : Fin s, ∑ j : Fin s,
          T.weights j * T.matrix j i * Inner.inner ℝ (k j) (k i)) -
        (∑ i : Fin s, ∑ j : Fin s,
          T.weights i * T.weights j * Inner.inner ℝ (k j) (k i)) := by
      simp only [symplecticRKMatrix_apply, add_mul, sub_mul,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hswap : (∑ i : Fin s, ∑ j : Fin s,
          T.weights j * T.matrix j i * Inner.inner ℝ (k j) (k i)) =
        ∑ i : Fin s, ∑ j : Fin s,
          T.weights i * T.matrix i j * Inner.inner ℝ (k j) (k i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm (k i) (k j)]
    rw [hsplit, hswap]
    ring
  rw [norm_sq_explicitRKStep_sub hT, hsym]
  ring

end ExplicitRKNormExpansion

/-! ### Part 4: Relaxation Runge–Kutta Step and Exact Norm Conservation -/

section RelaxationRungeKutta

/-- Relaxation Runge–Kutta (RRK) step update $u^{n+1} = u^n + \gamma \Delta t \, d$ (Eq. 29). -/
def rrkStep {E : Type*} [AddCommMonoid E] [Module ℝ E] (γ dt : ℝ) (u d : E) : E :=
  u + (γ * dt) • d

/-- Definitional unfolding of `rrkStep`. -/
theorem rrkStep_def {E : Type*} [AddCommMonoid E] [Module ℝ E] :
    (rrkStep : ℝ → ℝ → E → E → E) = fun γ dt u d ↦ u + (γ * dt) • d := by rfl

/-- Evaluation formula for `rrkStep`. -/
@[simp, grind =]
theorem rrkStep_apply {E : Type*} [AddCommMonoid E] [Module ℝ E] (γ dt : ℝ) (u d : E) :
    rrkStep γ dt u d = u + (γ * dt) • d := by rfl

/-- Setting `γ = 1` and `d = explicitRKDirection T f t dt u` recovers `explicitRKStep`. -/
theorem rrkStep_one_explicitRKDirection {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : ButcherTableau s) (f : ℝ → E → E) (t dt : ℝ) (u : E) :
    rrkStep 1 dt u (explicitRKDirection T f t dt u) = explicitRKStep T f t dt u := by
  simp [rrkStep, explicitRKStep]

/-- Analytical relaxation parameter $\gamma = -2 \langle u, d \rangle / (\Delta t \|d\|^2)$
preserving the Hilbert-space norm along direction `d`. -/
noncomputable def rrkGammaExact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (dt : ℝ) (u d : E) : ℝ :=
  -2 * Inner.inner ℝ u d / (dt * ‖d‖ ^ 2)

/-- Definitional unfolding of `rrkGammaExact`. -/
theorem rrkGammaExact_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (rrkGammaExact : ℝ → E → E → ℝ) =
      fun dt u d ↦ -2 * Inner.inner ℝ u d / (dt * ‖d‖ ^ 2) := by rfl

/-- Evaluation formula for `rrkGammaExact`. -/
@[simp, grind =]
theorem rrkGammaExact_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (dt : ℝ) (u d : E) :
    rrkGammaExact dt u d = -2 * Inner.inner ℝ u d / (dt * ‖d‖ ^ 2) := by rfl

/-- Quadratic expansion of `‖rrkStep γ dt u d‖ ^ 2`. -/
theorem norm_sq_rrkStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ dt : ℝ) (u d : E) :
    ‖rrkStep γ dt u d‖ ^ 2 =
      ‖u‖ ^ 2 + γ * dt * (γ * dt * ‖d‖ ^ 2 + 2 * Inner.inner ℝ u d) := by
  rw [rrkStep_apply, norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right]
  have habs : (|γ * dt| * ‖d‖) ^ 2 = (γ * dt) ^ 2 * ‖d‖ ^ 2 := by
    rw [mul_pow, sq_abs]
  linarith

/-- Exact squared-norm preservation of the relaxation Runge–Kutta step at `rrkGammaExact dt u d`
whenever `dt ≠ 0` and `d ≠ 0`. -/
theorem norm_sq_rrkStep_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {dt : ℝ} (hdt : dt ≠ 0) (u : E) {d : E} (hd : d ≠ 0) :
    ‖rrkStep (rrkGammaExact dt u d) dt u d‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [norm_sq_rrkStep, rrkGammaExact_apply]
  have hd2 : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
  have hden : dt * ‖d‖ ^ 2 ≠ 0 := mul_ne_zero hdt hd2
  have hcancel :
      -2 * Inner.inner ℝ u d / (dt * ‖d‖ ^ 2) * dt * ‖d‖ ^ 2 + 2 * Inner.inner ℝ u d = 0 := by
    have hmul :
        -2 * Inner.inner ℝ u d / (dt * ‖d‖ ^ 2) * dt * ‖d‖ ^ 2 =
          -2 * Inner.inner ℝ u d / (dt * ‖d‖ ^ 2) * (dt * ‖d‖ ^ 2) := by ring
    rw [hmul, div_mul_cancel₀ _ hden]
    ring
  rw [hcancel, mul_zero, add_zero]

/-- Exact norm preservation `‖rrkStep (rrkGammaExact dt u d) dt u d‖ = ‖u‖` for `dt ≠ 0` and
`d ≠ 0`. -/
theorem norm_rrkStep_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {dt : ℝ} (hdt : dt ≠ 0) (u : E) {d : E} (hd : d ≠ 0) :
    ‖rrkStep (rrkGammaExact dt u d) dt u d‖ = ‖u‖ := by
  have hsq := norm_sq_rrkStep_eq hdt u hd
  nlinarith [norm_nonneg (rrkStep (rrkGammaExact dt u d) dt u d), norm_nonneg u]

/-- Non-expansiveness `‖rrkStep γ dt u d‖ ≤ ‖u‖` whenever the quadratic increment is nonpositive
(Eq. 29, line 248). -/
theorem norm_rrkStep_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ dt : ℝ} {u d : E}
    (h : γ * dt * (γ * dt * ‖d‖ ^ 2 + 2 * Inner.inner ℝ u d) ≤ 0) :
    ‖rrkStep γ dt u d‖ ≤ ‖u‖ := by
  have hsq : ‖rrkStep γ dt u d‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_rrkStep]
    linarith
  nlinarith [norm_nonneg (rrkStep γ dt u d), norm_nonneg u]

end RelaxationRungeKutta

/-! ### Part 5: Semi-Discrete Wave-Equation RRK Energy Formula and Eq. (31) Erratum -/

section WaveEnergyQuadratic

/-- Discrete quadratic energy $E(u, v) = \langle v, v \rangle_Q + \langle G u, G u \rangle_P$
for the semi-discrete wave equation (line 250). -/
def waveEnergyQuad {N : ℕ} (q : Fin (N + 2) → ℝ) (p : Fin (N + 1) → ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ) (u v : Fin (N + 2) → ℝ) : ℝ :=
  quadInner q v v + quadInner p (G *ᵥ u) (G *ᵥ u)

/-- Definitional unfolding of `waveEnergyQuad`. -/
theorem waveEnergyQuad_def {N : ℕ} (q : Fin (N + 2) → ℝ) (p : Fin (N + 1) → ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ) (u v : Fin (N + 2) → ℝ) :
    waveEnergyQuad q p G u v = quadInner q v v + quadInner p (G *ᵥ u) (G *ᵥ u) := by rfl

/-- Evaluation formula for `waveEnergyQuad`. -/
@[simp, grind =]
theorem waveEnergyQuad_apply {N : ℕ} (q : Fin (N + 2) → ℝ) (p : Fin (N + 1) → ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ) (u v : Fin (N + 2) → ℝ) :
    waveEnergyQuad q p G u v = quadInner q v v + quadInner p (G *ᵥ u) (G *ᵥ u) := by rfl

/-- Exact quadratic expansion of `waveEnergyQuad` under an RRK step `(u + γ dt du, v + γ dt dv)`
(corrected Eq. 31). -/
theorem waveEnergyQuad_rrk_eq {N : ℕ} (q : Fin (N + 2) → ℝ) (p : Fin (N + 1) → ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ)
    (u v du dv : Fin (N + 2) → ℝ) (γ dt : ℝ) :
    waveEnergyQuad q p G (u + (γ * dt) • du) (v + (γ * dt) • dv) =
      waveEnergyQuad q p G u v +
        γ ^ 2 * dt ^ 2 * (quadInner q dv dv + quadInner p (G *ᵥ du) (G *ᵥ du)) +
        2 * γ * dt * (quadInner q v dv + quadInner p (G *ᵥ u) (G *ᵥ du)) := by
  have hv : quadInner q (v + (γ * dt) • dv) (v + (γ * dt) • dv) =
      quadInner q v v + γ ^ 2 * dt ^ 2 * quadInner q dv dv +
        2 * γ * dt * quadInner q v dv := by
    rw [quadInner_add_left, quadInner_add_right, quadInner_add_right,
      quadInner_smul_left, quadInner_smul_right, quadInner_smul_left, quadInner_smul_right,
      quadInner_comm q dv v]
    ring
  have hGu : G *ᵥ (u + (γ * dt) • du) = G *ᵥ u + (γ * dt) • (G *ᵥ du) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  have hu : quadInner p (G *ᵥ (u + (γ * dt) • du)) (G *ᵥ (u + (γ * dt) • du)) =
      quadInner p (G *ᵥ u) (G *ᵥ u) + γ ^ 2 * dt ^ 2 * quadInner p (G *ᵥ du) (G *ᵥ du) +
        2 * γ * dt * quadInner p (G *ᵥ u) (G *ᵥ du) := by
    rw [hGu, quadInner_add_left, quadInner_add_right, quadInner_add_right,
      quadInner_smul_left, quadInner_smul_right, quadInner_smul_left, quadInner_smul_right,
      quadInner_comm p (G *ᵥ du) (G *ᵥ u)]
    ring
  rw [waveEnergyQuad_apply, waveEnergyQuad_apply, hv, hu]
  ring

/-- Strict conservation of `waveEnergyQuad` for the analytical relaxation parameter
`γ = -2 * E_cross / (dt * T)` whenever `dt ≠ 0` and `T > 0`. -/
theorem waveEnergyQuad_rrk_preserved {N : ℕ} (q : Fin (N + 2) → ℝ) (p : Fin (N + 1) → ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ)
    (u v du dv : Fin (N + 2) → ℝ) {dt : ℝ} (hdt : dt ≠ 0)
    (hT : 0 < quadInner q dv dv + quadInner p (G *ᵥ du) (G *ᵥ du)) :
    let γ := -2 * (quadInner q v dv + quadInner p (G *ᵥ u) (G *ᵥ du)) /
      (dt * (quadInner q dv dv + quadInner p (G *ᵥ du) (G *ᵥ du)))
    waveEnergyQuad q p G (u + (γ * dt) • du) (v + (γ * dt) • dv) =
      waveEnergyQuad q p G u v := by
  intro γ
  rw [waveEnergyQuad_rrk_eq]
  set T := quadInner q dv dv + quadInner p (G *ᵥ du) (G *ᵥ du)
  set E_cross := quadInner q v dv + quadInner p (G *ᵥ u) (G *ᵥ du)
  have hT_ne : T ≠ 0 := hT.ne'
  have hquad : γ ^ 2 * dt ^ 2 * T + 2 * γ * dt * E_cross = 0 := by
    dsimp only [γ]
    field_simp [hdt, hT_ne]
    ring
  linarith

/-- Literal right-hand side of Eq. (31) (lines 256–259) retaining the spurious additive term
`R = ⟨v, v⟩_Q + ⟨u, u⟩_Q`. -/
def waveEnergyLiteralEq31 {N : ℕ} (q : Fin (N + 2) → ℝ) (p : Fin (N + 1) → ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ)
    (u v du dv : Fin (N + 2) → ℝ) (γ dt : ℝ) : ℝ :=
  waveEnergyQuad q p G u v +
    γ ^ 2 * dt ^ 2 * (quadInner q dv dv + quadInner p (G *ᵥ du) (G *ᵥ du)) +
    2 * γ * dt * (quadInner q v dv + quadInner p (G *ᵥ u) (G *ᵥ du)) +
    (quadInner q v v + quadInner q u u)

/-- Definitional unfolding of `waveEnergyLiteralEq31`. -/
theorem waveEnergyLiteralEq31_def {N : ℕ} (q : Fin (N + 2) → ℝ) (p : Fin (N + 1) → ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ)
    (u v du dv : Fin (N + 2) → ℝ) (γ dt : ℝ) :
    waveEnergyLiteralEq31 q p G u v du dv γ dt =
      waveEnergyQuad q p G u v +
        γ ^ 2 * dt ^ 2 * (quadInner q dv dv + quadInner p (G *ᵥ du) (G *ᵥ du)) +
        2 * γ * dt * (quadInner q v dv + quadInner p (G *ᵥ u) (G *ᵥ du)) +
        (quadInner q v v + quadInner q u u) := by rfl

/-- Evaluation formula for `waveEnergyLiteralEq31`. -/
@[simp, grind =]
theorem waveEnergyLiteralEq31_apply {N : ℕ} (q : Fin (N + 2) → ℝ) (p : Fin (N + 1) → ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ)
    (u v du dv : Fin (N + 2) → ℝ) (γ dt : ℝ) :
    waveEnergyLiteralEq31 q p G u v du dv γ dt =
      waveEnergyQuad q p G u v +
        γ ^ 2 * dt ^ 2 * (quadInner q dv dv + quadInner p (G *ᵥ du) (G *ᵥ du)) +
        2 * γ * dt * (quadInner q v dv + quadInner p (G *ᵥ u) (G *ᵥ du)) +
        (quadInner q v v + quadInner q u u) := by rfl

/-- Counterexample showing that literal Eq. (31) with the spurious `+ R` fails at `γ = 0`
whenever `0 < ⟨v, v⟩_Q + ⟨u, u⟩_Q`. -/
theorem waveEnergyQuad_literalEq31_ne_at_zero {N : ℕ} (q : Fin (N + 2) → ℝ) (p : Fin (N + 1) → ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ)
    (u v du dv : Fin (N + 2) → ℝ) (dt : ℝ)
    (hR : 0 < quadInner q v v + quadInner q u u) :
    waveEnergyQuad q p G (u + ((0 : ℝ) * dt) • du) (v + ((0 : ℝ) * dt) • dv) ≠
      waveEnergyLiteralEq31 q p G u v du dv 0 dt := by
  simp only [zero_mul, zero_smul, add_zero, waveEnergyLiteralEq31, ne_eq]
  linarith

/-- Concrete positive-definite counterexample instantiating `waveEnergyQuad_literalEq31_ne_at_zero`
with `N = 0`, `q = 1`, `p = 1`, `G = 0`, `u = 0`, `v = 1`, and `dt = 1`. -/
theorem exists_waveEnergyQuad_literalEq31_ne_at_zero :
    ∃ (q : Fin 2 → ℝ) (p : Fin 1 → ℝ) (G : Matrix (Fin 1) (Fin 2) ℝ)
      (u v du dv : Fin 2 → ℝ) (dt : ℝ),
      (∀ i, 0 < q i) ∧ (∀ j, 0 < p j) ∧
      waveEnergyQuad q p G (u + ((0 : ℝ) * dt) • du) (v + ((0 : ℝ) * dt) • dv) ≠
        waveEnergyLiteralEq31 q p G u v du dv 0 dt := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, 0, 0, fun _ ↦ 1, 0, 0, 1,
    fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, ?_⟩
  refine waveEnergyQuad_literalEq31_ne_at_zero _ _ _ _ _ _ _ _ ?_
  simp

end WaveEnergyQuadratic

/-! ### Part 6: Bisection Root-Solver Convergence for `RRK-root` -/

section BisectionRootSolver

/-- One step of the bisection root-finding algorithm on a bracket `(a, b)` for `g : ℝ → ℝ`,
bisecting at `m = (a + b) / 2` and retaining `(m, b)` if `g m ≤ 0` and `(a, m)` otherwise. -/
noncomputable def bisectionStep (g : ℝ → ℝ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  let m := (ab.1 + ab.2) / 2
  if g m ≤ 0 then (m, ab.2) else (ab.1, m)

/-- Definitional unfolding of `bisectionStep`. -/
theorem bisectionStep_def (g : ℝ → ℝ) (ab : ℝ × ℝ) :
    bisectionStep g ab =
      let m := (ab.1 + ab.2) / 2
      if g m ≤ 0 then (m, ab.2) else (ab.1, m) := by rfl

/-- `n`-step iteration of `bisectionStep` starting from initial bracket `ab`. -/
noncomputable def bisectionIter (g : ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, ab => ab
  | n + 1, ab => bisectionStep g (bisectionIter g n ab)

/-- Zero-iteration base case of `bisectionIter`. -/
@[simp, grind =]
theorem bisectionIter_zero (g : ℝ → ℝ) (ab : ℝ × ℝ) :
    bisectionIter g 0 ab = ab := by rfl

/-- Step recurrence of `bisectionIter`. -/
@[simp, grind =]
theorem bisectionIter_succ (g : ℝ → ℝ) (n : ℕ) (ab : ℝ × ℝ) :
    bisectionIter g (n + 1) ab = bisectionStep g (bisectionIter g n ab) := by rfl

/-- One bisection step preserves the sign-change bracket invariant `g a ≤ 0 ∧ 0 ≤ g b`. -/
theorem bisectionStep_bracket {g : ℝ → ℝ} {ab : ℝ × ℝ}
    (hbr : g ab.1 ≤ 0 ∧ 0 ≤ g ab.2) :
    g (bisectionStep g ab).1 ≤ 0 ∧ 0 ≤ g (bisectionStep g ab).2 := by
  dsimp only [bisectionStep]
  split_ifs with hm
  · exact ⟨hm, hbr.2⟩
  · exact ⟨hbr.1, le_of_not_ge hm⟩

/-- The sign-change bracket invariant `g a_n ≤ 0 ∧ 0 ≤ g b_n` holds for every iterate
`bisectionIter g n ab`. -/
theorem bisectionIter_bracket (g : ℝ → ℝ) (n : ℕ) {ab : ℝ × ℝ}
    (hbr : g ab.1 ≤ 0 ∧ 0 ≤ g ab.2) :
    g (bisectionIter g n ab).1 ≤ 0 ∧ 0 ≤ g (bisectionIter g n ab).2 := by
  induction n with
  | zero => exact hbr
  | succ n ih => exact bisectionStep_bracket ih

/-- One bisection step preserves endpoint ordering `a ≤ b`. -/
theorem bisectionStep_ordered {g : ℝ → ℝ} {ab : ℝ × ℝ} (hle : ab.1 ≤ ab.2) :
    (bisectionStep g ab).1 ≤ (bisectionStep g ab).2 := by
  dsimp only [bisectionStep]
  split_ifs <;> linarith

/-- Endpoint ordering `a_n ≤ b_n` is preserved for every iterate `bisectionIter g n ab`. -/
theorem bisectionIter_ordered (g : ℝ → ℝ) (n : ℕ) {ab : ℝ × ℝ} (hle : ab.1 ≤ ab.2) :
    (bisectionIter g n ab).1 ≤ (bisectionIter g n ab).2 := by
  induction n with
  | zero => exact hle
  | succ n ih => exact bisectionStep_ordered ih

/-- One bisection step halves the signed bracket width `b - a`. -/
theorem bisectionStep_sub (g : ℝ → ℝ) (ab : ℝ × ℝ) :
    (bisectionStep g ab).2 - (bisectionStep g ab).1 = (1 / 2 : ℝ) * (ab.2 - ab.1) := by
  dsimp only [bisectionStep]
  split_ifs <;> ring

/-- Exact bracket width after `n` bisection iterations:
`|(bisectionIter g n ab).2 - (bisectionIter g n ab).1| = (1 / 2 : ℝ) ^ n * |ab.2 - ab.1|`. -/
theorem bisectionIter_width (g : ℝ → ℝ) (n : ℕ) (ab : ℝ × ℝ) :
    |(bisectionIter g n ab).2 - (bisectionIter g n ab).1| =
      (1 / 2 : ℝ) ^ n * |ab.2 - ab.1| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [bisectionIter_succ, bisectionStep_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ih, pow_succ']
    ring

/-- Midpoint error bound: for any `r ∈ [a_n, b_n]`, the midpoint `mid = (a_n + b_n) / 2`
satisfies `|mid - r| ≤ (1 / 2 : ℝ) ^ (n + 1) * |ab.2 - ab.1|`. -/
theorem bisectionIter_midpoint_dist_le (g : ℝ → ℝ) (n : ℕ) (ab : ℝ × ℝ) {r : ℝ}
    (hr : r ∈ Set.Icc (bisectionIter g n ab).1 (bisectionIter g n ab).2) :
    let mid := ((bisectionIter g n ab).1 + (bisectionIter g n ab).2) / 2
    |mid - r| ≤ (1 / 2 : ℝ) ^ (n + 1) * |ab.2 - ab.1| := by
  intro mid
  obtain ⟨hlo, hhi⟩ := hr
  have hab : (bisectionIter g n ab).1 ≤ (bisectionIter g n ab).2 := hlo.trans hhi
  have habs :
      |(bisectionIter g n ab).2 - (bisectionIter g n ab).1| =
        (bisectionIter g n ab).2 - (bisectionIter g n ab).1 :=
    abs_of_nonneg (sub_nonneg.mpr hab)
  have hmid_abs : |mid - r| ≤
      (1 / 2 : ℝ) * ((bisectionIter g n ab).2 - (bisectionIter g n ab).1) := by
    rw [abs_le]
    constructor <;> dsimp only [mid] <;> linarith
  calc
    |mid - r| ≤ (1 / 2 : ℝ) * ((bisectionIter g n ab).2 - (bisectionIter g n ab).1) := hmid_abs
    _ = (1 / 2 : ℝ) * |(bisectionIter g n ab).2 - (bisectionIter g n ab).1| := by rw [habs]
    _ = (1 / 2 : ℝ) ^ (n + 1) * |ab.2 - ab.1| := by
      rw [bisectionIter_width, pow_succ']
      ring

/-- Intermediate-value existence and midpoint convergence on a continuous sign-changing
bracket `[ab.1, ab.2]`. -/
theorem exists_root_bisectionIter_dist_le {g : ℝ → ℝ} {ab : ℝ × ℝ}
    (hle : ab.1 ≤ ab.2) (hbr : g ab.1 ≤ 0 ∧ 0 ≤ g ab.2)
    (hcont : ContinuousOn g (Set.Icc ab.1 ab.2)) (n : ℕ) :
    ∃ r ∈ Set.Icc (bisectionIter g n ab).1 (bisectionIter g n ab).2,
      g r = 0 ∧
        |((bisectionIter g n ab).1 + (bisectionIter g n ab).2) / 2 - r| ≤
          (1 / 2 : ℝ) ^ (n + 1) * |ab.2 - ab.1| := by
  have hsub : Set.Icc (bisectionIter g n ab).1 (bisectionIter g n ab).2 ⊆ Set.Icc ab.1 ab.2 := by
    induction n with
    | zero => exact Set.Subset.rfl
    | succ n ih =>
      intro x hx
      refine ih ?_
      have hord := bisectionIter_ordered g n hle
      rw [bisectionIter_succ] at hx
      dsimp only [bisectionStep] at hx
      split_ifs at hx with hm
      · exact ⟨by linarith [hx.1], hx.2⟩
      · exact ⟨hx.1, by linarith [hx.2]⟩
  have hbr_n := bisectionIter_bracket g n hbr
  have hivt := intermediate_value_Icc (bisectionIter_ordered g n hle) (hcont.mono hsub)
  obtain ⟨r, hr_mem, hr_zero⟩ := hivt ⟨hbr_n.1, hbr_n.2⟩
  exact ⟨r, hr_mem, hr_zero, bisectionIter_midpoint_dist_le g n ab hr_mem⟩

end BisectionRootSolver

attribute [nolint defsWithUnderscore] explicitRKStageYRec explicitRKStageY explicitRKStageK
  explicitRKDirection explicitRKStep rk4Tableau symplecticRKMatrix IsSymplecticTableau rrkStep
  rrkGammaExact waveEnergyQuad waveEnergyLiteralEq31 bisectionStep bisectionIter

end Papers.arxiv_2310_04998

module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bo Lin, Erick Delage, and Timothy C. Y. Chan, "Conformal Inverse Optimization",
arXiv:2402.01489 (NeurIPS 2024 preprint), https://arxiv.org/abs/2402.01489.
Original paper copyright (c) 2024 Bo Lin, Erick Delage, and Timothy C. Y. Chan, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2402_01489.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Two-Dimensional Motivating Example: Setup and Asymptotic IO Estimation

This module formalizes the two-dimensional linear programming example illustrating the behavior of
classic inverse optimization (IO) using the sub-optimality loss. It establishes the exact forward
optimal sets, sub-optimality loss formulas, verification of bounded inverse feasibility and bounded
divergence, and finite-sample/asymptotic convergence of the empirical sub-optimality estimator to
$\theta_u$.

## Main declarations

* `Papers.arxiv_2402_01489.example2DProblem`, `example2DTheta`, `example2DThetaStar`,
  `example2DDeltaU`, `example2DThetaU`, `example2DThetaSet`, `example2DX01`, `example2DXu0`: the
  parametric 2D forward problem, unit-circle parameter family, boundary parameter $\theta_u$, and
  extreme optimal decisions.
* `Papers.arxiv_2402_01489.example2DProblem_hasBoundedInvFeasSet` and
  `Papers.arxiv_2402_01489.example2D_hasBoundedDivergence`: verification of the bounded inverse
  feasible set and bounded divergence assumptions on the 2D example.
* `Papers.arxiv_2402_01489.example2D_optSet_lt`, `example2D_optSet_gt`,
  `example2D_optSet_thetaU`, `example2D_subOptLoss_x01`, `example2D_subOptLoss_xu0`,
  `example2D_empiricalLoss_eq_zero_iff`: exact forward optimal sets and sub-optimality loss
  formulas showing $\theta_u$ uniquely minimizes the empirical loss once both $(0, 1)$ and $(u, 0)$
  appear.
* `Papers.arxiv_2402_01489.example2DAngleMeasure`, `example2D_prob_lower_bound`,
  `tendsto_example2D_io_est`, `tendsto_example2D_io_est_of_mem_optSet`: uniform angle distribution
  on $(0, \pi / 2)$, finite-sample lower bound, and asymptotic convergence
  $\mathbb{P}(\bar{\theta}_N = \theta_u) \to 1$ for arbitrary `optSet`-valued observed decisions.

## Source correspondence

Formalizes `paper.tex` (`arXiv:2402.01489`):

* Section 2.2 (`subsec:risk_neutral_pipeline`): Example 1 (`ex:2d`, `prob:2d_exp`), Assumptions 2–3
  (`asm:bounded_inv_feas`, `asm:bnd_div`), and Lemma 1 (`lemma:2d_exp_asy_est`).
* Appendix A.1 (`sec:proof_prelim`): proof of Lemma 1 (`lemma:2d_exp_asy_est`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_01489

/-! ### Example 1 Setup: Problem, Parameters, and Decision Points -/

/-- The 2-dimensional linear forward optimization problem parameterized by $u \in \mathbb{R}$, with
linear objective $\theta_1 x_1 + \theta_2 x_2$ and feasible region
$\{x \in \mathbb{R}^2 : u \le x_1 + u x_2,\, 0 \le x_1 \le u,\, 0 \le x_2 \le 2\}$. -/
def example2DProblem (u : ℝ) : ForwardProblem 2 (EuclideanSpace ℝ (Fin 2)) Unit where
  basis i x := x i
  feasible _ := {x | u ≤ x 0 + u * x 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ u ∧ 0 ≤ x 1 ∧ x 1 ≤ 2}

lemma example2DProblem_def (u : ℝ) :
    example2DProblem u =
      { basis := fun i x ↦ x i
        feasible := fun _ ↦ {x | u ≤ x 0 + u * x 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ u ∧ 0 ≤ x 1 ∧ x 1 ≤ 2} } :=
  rfl

@[simp, grind =]
lemma example2DProblem_obj (u : ℝ) (θ x : EuclideanSpace ℝ (Fin 2)) :
    (example2DProblem u).obj θ x = θ 0 * x 0 + θ 1 * x 1 := by
  rw [ForwardProblem.obj_def, Fin.sum_univ_two]
  rfl

@[simp, grind =]
lemma mem_example2DProblem_feasible_iff {u : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ (example2DProblem u).feasible () ↔
      u ≤ x 0 + u * x 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ u ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 :=
  Iff.rfl

/-- The objective of `example2DProblem u` equals the Euclidean inner product `inner ℝ θ x`. -/
lemma example2DProblem_obj_eq_inner (u : ℝ) (θ x : EuclideanSpace ℝ (Fin 2)) :
    (example2DProblem u).obj θ x = inner ℝ θ x := by
  rw [example2DProblem_obj, PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- For every $u \in \mathbb{R}$, `example2DProblem u` satisfies the bounded inverse feasible set
assumption with diameter bound $2$. -/
theorem example2DProblem_hasBoundedInvFeasSet (u : ℝ) :
    (example2DProblem u).HasBoundedInvFeasSet Set.univ 2 := by
  rw [ForwardProblem.hasBoundedInvFeasSet_iff]
  intro _ _ _ _ θ hθ θ' hθ'
  calc
    ‖θ - θ'‖ ≤ ‖θ‖ + ‖θ'‖ := norm_sub_le θ θ'
    _ = 2 := by rw [hθ.2, hθ'.2]; norm_num

/-- The unit parameter vector $(\cos \delta, \sin \delta) \in \mathbb{R}^2$ at angle $\delta$. -/
def example2DTheta (δ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos δ, Real.sin δ]

lemma example2DTheta_def (δ : ℝ) :
    example2DTheta δ = WithLp.toLp 2 ![Real.cos δ, Real.sin δ] := rfl

@[simp, grind =]
lemma example2DTheta_apply_zero (δ : ℝ) : example2DTheta δ 0 = Real.cos δ := rfl

@[simp, grind =]
lemma example2DTheta_apply_one (δ : ℝ) : example2DTheta δ 1 = Real.sin δ := rfl

/-- The ground-truth parameter $\theta^* = (\cos(\pi / 4), \sin(\pi / 4))$. -/
def example2DThetaStar : EuclideanSpace ℝ (Fin 2) :=
  example2DTheta (Real.pi / 4)

lemma example2DThetaStar_def : example2DThetaStar = example2DTheta (Real.pi / 4) := rfl

/-- The critical threshold angle $\delta_u = \arccos(1 / \sqrt{1 + u^2})$. -/
def example2DDeltaU (u : ℝ) : ℝ :=
  Real.arccos (1 / √(1 + u ^ 2))

lemma example2DDeltaU_def (u : ℝ) : example2DDeltaU u = Real.arccos (1 / √(1 + u ^ 2)) := rfl

/-- The critical parameter $\theta_u = (1 / \sqrt{1 + u^2}, u / \sqrt{1 + u^2})$. -/
def example2DThetaU (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / √(1 + u ^ 2), u / √(1 + u ^ 2)]

lemma example2DThetaU_def (u : ℝ) :
    example2DThetaU u = WithLp.toLp 2 ![1 / √(1 + u ^ 2), u / √(1 + u ^ 2)] := rfl

@[simp, grind =]
lemma example2DThetaU_apply_zero (u : ℝ) : example2DThetaU u 0 = 1 / √(1 + u ^ 2) := rfl

@[simp, grind =]
lemma example2DThetaU_apply_one (u : ℝ) : example2DThetaU u 1 = u / √(1 + u ^ 2) := rfl

/-- The open positive-quadrant arc $\{(\cos \delta, \sin \delta) : \delta \in (0, \pi / 2)\}$. -/
def example2DThetaSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  example2DTheta '' Set.Ioo 0 (Real.pi / 2)

lemma example2DThetaSet_def :
    example2DThetaSet = example2DTheta '' Set.Ioo 0 (Real.pi / 2) := rfl

@[simp, grind =]
lemma mem_example2DThetaSet_iff {θ : EuclideanSpace ℝ (Fin 2)} :
    θ ∈ example2DThetaSet ↔ ∃ δ ∈ Set.Ioo 0 (Real.pi / 2), example2DTheta δ = θ :=
  Iff.rfl

/-- The feasible corner decision $(0, 1) \in \mathbb{R}^2$. -/
def example2DX01 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 1]

lemma example2DX01_def : example2DX01 = WithLp.toLp 2 ![0, 1] := rfl

@[simp, grind =]
lemma example2DX01_apply_zero : example2DX01 0 = 0 := rfl

@[simp, grind =]
lemma example2DX01_apply_one : example2DX01 1 = 1 := rfl

/-- The feasible corner decision $(u, 0) \in \mathbb{R}^2$. -/
def example2DXu0 (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u, 0]

lemma example2DXu0_def (u : ℝ) : example2DXu0 u = WithLp.toLp 2 ![u, 0] := rfl

@[simp, grind =]
lemma example2DXu0_apply_zero (u : ℝ) : example2DXu0 u 0 = u := rfl

@[simp, grind =]
lemma example2DXu0_apply_one (u : ℝ) : example2DXu0 u 1 = 0 := rfl

/-! ### Basic Trigonometric and Norm Properties -/

/-- Every parameter on the unit-circle parametrization has Euclidean norm $1$. -/
theorem example2DTheta_norm (δ : ℝ) : ‖example2DTheta δ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]

/-- On $[0, \pi]$, the angle parametrization `example2DTheta` is injective. -/
lemma example2DTheta_injOn : Set.InjOn example2DTheta (Set.Icc 0 Real.pi) := by
  intro δ₁ h₁ δ₂ h₂ hEq
  have hcos : Real.cos δ₁ = Real.cos δ₂ := by
    have h0 := congrArg (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) hEq
    simpa using h0
  exact Real.injOn_cos h₁ h₂ hcos

/-- For $u \ge 0$, the critical vector $\theta_u$ agrees with
`example2DTheta (example2DDeltaU u)`. -/
theorem example2DThetaU_eq_example2DTheta {u : ℝ} (hu : 0 ≤ u) :
    example2DThetaU u = example2DTheta (example2DDeltaU u) := by
  have h1u : 1 ≤ √(1 + u ^ 2) := calc
    (1 : ℝ) = √1 := Real.sqrt_one.symm
    _ ≤ √(1 + u ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
  have hpos : 0 < √(1 + u ^ 2) := lt_of_lt_of_le zero_lt_one h1u
  have hmem1 : 1 / √(1 + u ^ 2) ≤ 1 := div_le_one_of_le₀ h1u hpos.le
  have hcos : Real.cos (example2DDeltaU u) = 1 / √(1 + u ^ 2) := by
    rw [example2DDeltaU_def]
    exact Real.cos_arccos (by linarith [show (0 : ℝ) ≤ 1 / √(1 + u ^ 2) by positivity]) hmem1
  have hsin : Real.sin (example2DDeltaU u) = u / √(1 + u ^ 2) := by
    rw [example2DDeltaU_def, Real.sin_arccos]
    have hsq : (1 : ℝ) - (1 / √(1 + u ^ 2)) ^ 2 = (u / √(1 + u ^ 2)) ^ 2 := by
      have hsq_sqrt : √(1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hpos.ne']
      rw [hsq_sqrt]
      ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  ext i
  fin_cases i
  · simp [hcos]
  · simp [hsin]

/-- The critical vector $\theta_u$ has Euclidean norm $1$ for every $u \in \mathbb{R}$. -/
lemma example2DThetaU_norm (u : ℝ) : ‖example2DThetaU u‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [example2DThetaU_apply_zero, example2DThetaU_apply_one, Real.norm_eq_abs, sq_abs]
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have hsq : √(1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt hpos.le
  have hsum : (1 / √(1 + u ^ 2)) ^ 2 + (u / √(1 + u ^ 2)) ^ 2 = 1 := by
    rw [div_pow, div_pow, one_pow, ← add_div, hsq, div_self hpos.ne']
  rw [hsum, Real.sqrt_one]

/-- For $u > 0$, $\delta_u \in (0, \pi / 2)$. -/
lemma example2DDeltaU_mem_Ioo_zero_pi_div_two {u : ℝ} (hu : 0 < u) :
    example2DDeltaU u ∈ Set.Ioo 0 (Real.pi / 2) := by
  have hpos : 0 < √(1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hgt1 : 1 < √(1 + u ^ 2) := calc
    (1 : ℝ) = √1 := Real.sqrt_one.symm
    _ < √(1 + u ^ 2) := Real.sqrt_lt_sqrt zero_le_one (by nlinarith)
  have hlt1 : 1 / √(1 + u ^ 2) < 1 := (div_lt_one hpos).mpr hgt1
  have hgt0 : 0 < 1 / √(1 + u ^ 2) := div_pos zero_lt_one hpos
  rw [example2DDeltaU_def]
  exact ⟨Real.arccos_pos.mpr hlt1, Real.arccos_lt_pi_div_two.mpr hgt0⟩

/-- For $u > 1$, $\delta_u \in (\pi / 4, \pi / 2)$. -/
theorem example2DDeltaU_mem_Ioo {u : ℝ} (hu : 1 < u) :
    example2DDeltaU u ∈ Set.Ioo (Real.pi / 4) (Real.pi / 2) := by
  have hmem := example2DDeltaU_mem_Ioo_zero_pi_div_two (zero_lt_one.trans hu)
  refine ⟨?_, hmem.2⟩
  have hsqrt_gt : √2 < √(1 + u ^ 2) := Real.sqrt_lt_sqrt zero_le_two (by nlinarith)
  have hdiv_lt : 1 / √(1 + u ^ 2) < 1 / √2 :=
    one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr zero_lt_two) hsqrt_gt
  have h12 : 1 / √2 = √2 / 2 := by
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    field_simp
    linarith
  have hcos_pi4 : Real.cos (Real.pi / 4) = 1 / √2 := by
    rw [Real.cos_pi_div_four, h12]
  have hge0 : -1 ≤ 1 / √(1 + u ^ 2) := by
    linarith [show (0 : ℝ) ≤ 1 / √(1 + u ^ 2) by positivity]
  have hle1 : 1 / √2 ≤ 1 := by
    rw [h12]
    have hs : √2 ≤ 2 := by
      calc
        √2 ≤ √(2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := Real.sqrt_sq zero_le_two
    linarith
  rw [example2DDeltaU_def]
  calc
    Real.pi / 4 = Real.arccos (Real.cos (Real.pi / 4)) :=
      (Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])).symm
    _ = Real.arccos (1 / √2) := by rw [hcos_pi4]
    _ < Real.arccos (1 / √(1 + u ^ 2)) := Real.arccos_lt_arccos hge0 hdiv_lt hle1

/-- For $u > 0$, $\theta_u \in \Theta$. -/
lemma example2DThetaU_mem_example2DThetaSet {u : ℝ} (hu : 0 < u) :
    example2DThetaU u ∈ example2DThetaSet :=
  ⟨example2DDeltaU u, example2DDeltaU_mem_Ioo_zero_pi_div_two hu,
    (example2DThetaU_eq_example2DTheta hu.le).symm⟩

/-! ### Forward Optimal Sets and Sub-Optimality Loss -/

/-- For $u \ge 1$, $(0, 1)$ is feasible for `example2DProblem u`. -/
lemma example2DX01_feasible {u : ℝ} (hu : 1 ≤ u) :
    example2DX01 ∈ (example2DProblem u).feasible () := by
  rw [mem_example2DProblem_feasible_iff]
  simp only [example2DX01_apply_zero, example2DX01_apply_one]
  refine ⟨by linarith, le_rfl, by linarith, zero_le_one, by norm_num⟩

/-- For $u \ge 0$, $(u, 0)$ is feasible for `example2DProblem u`. -/
lemma example2DXu0_feasible {u : ℝ} (hu : 0 ≤ u) :
    example2DXu0 u ∈ (example2DProblem u).feasible () := by
  rw [mem_example2DProblem_feasible_iff]
  simp only [example2DXu0_apply_zero, example2DXu0_apply_one]
  refine ⟨by linarith, hu, le_rfl, le_rfl, by norm_num⟩

private lemma sin_deltaU_sub_eq {u δ : ℝ} (hu : 0 ≤ u) :
    √(1 + u ^ 2) * Real.sin (example2DDeltaU u - δ) = u * Real.cos δ - Real.sin δ := by
  have htheta := example2DThetaU_eq_example2DTheta hu
  have hcos : Real.cos (example2DDeltaU u) = 1 / √(1 + u ^ 2) := by
    simpa using congrArg (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) htheta.symm
  have hsin : Real.sin (example2DDeltaU u) = u / √(1 + u ^ 2) := by
    simpa using congrArg (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) htheta.symm
  have hpos : 0 < √(1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.sin_sub, hsin, hcos]
  field_simp [hpos.ne']

private lemma sin_sub_deltaU_eq {u δ : ℝ} (hu : 0 ≤ u) :
    √(1 + u ^ 2) * Real.sin (δ - example2DDeltaU u) = Real.sin δ - u * Real.cos δ := by
  rw [← neg_sub (example2DDeltaU u) δ, Real.sin_neg, mul_neg, sin_deltaU_sub_eq hu]
  ring

private lemma u_mul_cos_sub_sin_pos {u δ : ℝ} (hu : 0 < u)
    (hδ : δ ∈ Set.Ioo 0 (example2DDeltaU u)) : 0 < u * Real.cos δ - Real.sin δ := by
  have hmem := example2DDeltaU_mem_Ioo_zero_pi_div_two hu
  have hdiff_pos : 0 < example2DDeltaU u - δ := sub_pos.mpr hδ.2
  have hdiff_lt : example2DDeltaU u - δ < Real.pi := by linarith [hδ.1, hmem.2]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hdiff_pos hdiff_lt
  rw [← sin_deltaU_sub_eq hu.le]
  exact mul_pos (Real.sqrt_pos.mpr (by positivity)) hsin

private lemma sin_sub_u_mul_cos_pos {u δ : ℝ} (hu : 0 < u)
    (hδ : δ ∈ Set.Ioo (example2DDeltaU u) (Real.pi / 2)) : 0 < Real.sin δ - u * Real.cos δ := by
  have hmem := example2DDeltaU_mem_Ioo_zero_pi_div_two hu
  have hdiff_pos : 0 < δ - example2DDeltaU u := sub_pos.mpr hδ.1
  have hdiff_lt : δ - example2DDeltaU u < Real.pi := by linarith [hδ.2, hmem.1]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hdiff_pos hdiff_lt
  rw [← sin_sub_deltaU_eq hu.le]
  exact mul_pos (Real.sqrt_pos.mpr (by positivity)) hsin

private lemma u_mul_cos_sub_sin_nonneg {u δ : ℝ} (hu : 0 < u)
    (hδ : δ ∈ Set.Ioc 0 (example2DDeltaU u)) : 0 ≤ u * Real.cos δ - Real.sin δ := by
  rcases eq_or_lt_of_le hδ.2 with rfl | hlt
  · have h := sin_deltaU_sub_eq hu.le (δ := example2DDeltaU u)
    simp only [sub_self, Real.sin_zero, mul_zero] at h
    linarith
  · exact (u_mul_cos_sub_sin_pos hu ⟨hδ.1, hlt⟩).le

private lemma sin_sub_u_mul_cos_nonneg {u δ : ℝ} (hu : 0 < u)
    (hδ : δ ∈ Set.Ico (example2DDeltaU u) (Real.pi / 2)) : 0 ≤ Real.sin δ - u * Real.cos δ := by
  rcases eq_or_lt_of_le hδ.1 with rfl | hlt
  · have h := sin_sub_deltaU_eq hu.le (δ := example2DDeltaU u)
    simp only [sub_self, Real.sin_zero, mul_zero] at h
    linarith
  · exact (sin_sub_u_mul_cos_pos hu ⟨hlt, hδ.2⟩).le

/-- For $u > 1$ and $\delta \in (0, \delta_u]$, the corner $(0, 1)$ is optimal for
$\mathbf{FO}((\cos\delta, \sin\delta), u)$. -/
lemma example2DX01_mem_optSet {u δ : ℝ} (hu : 1 < u) (hδ : δ ∈ Set.Ioc 0 (example2DDeltaU u)) :
    example2DX01 ∈ (example2DProblem u).optSet (example2DTheta δ) () := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hmem := example2DDeltaU_mem_Ioo_zero_pi_div_two hu0
  have hsin_nonneg : 0 ≤ Real.sin δ :=
    (Real.sin_pos_of_pos_of_lt_pi hδ.1 (lt_trans (hδ.2.trans_lt hmem.2)
      (by linarith [Real.pi_pos]))).le
  have hdiff : 0 ≤ u * Real.cos δ - Real.sin δ := u_mul_cos_sub_sin_nonneg hu0 hδ
  rw [ForwardProblem.mem_optSet_iff]
  refine ⟨example2DX01_feasible hu.le, fun y hy ↦ ?_⟩
  rw [mem_example2DProblem_feasible_iff] at hy
  rw [example2DProblem_obj, example2DProblem_obj]
  simp only [example2DTheta_apply_zero, example2DTheta_apply_one,
    example2DX01_apply_zero, example2DX01_apply_one, mul_zero, mul_one, zero_add]
  have hslack : 0 ≤ Real.sin δ * (y 0 + u * y 1 - u) :=
    mul_nonneg hsin_nonneg (sub_nonneg.mpr hy.1)
  have hnonneg : 0 ≤ (u * Real.cos δ - Real.sin δ) * y 0 := mul_nonneg hdiff hy.2.1
  have hid : u * (Real.cos δ * y 0 + Real.sin δ * y 1 - Real.sin δ) =
      (u * Real.cos δ - Real.sin δ) * y 0 + Real.sin δ * (y 0 + u * y 1 - u) := by
    ring
  nlinarith

/-- For $u > 1$ and $\delta \in [\delta_u, \pi / 2)$, the corner $(u, 0)$ is optimal for
$\mathbf{FO}((\cos\delta, \sin\delta), u)$. -/
lemma example2DXu0_mem_optSet {u δ : ℝ} (hu : 1 < u)
    (hδ : δ ∈ Set.Ico (example2DDeltaU u) (Real.pi / 2)) :
    example2DXu0 u ∈ (example2DProblem u).optSet (example2DTheta δ) () := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hmem := example2DDeltaU_mem_Ioo_zero_pi_div_two hu0
  have hcos_nonneg : 0 ≤ Real.cos δ :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1, hδ.1, Real.pi_pos], hδ.2⟩).le
  have hdiff : 0 ≤ Real.sin δ - u * Real.cos δ := sin_sub_u_mul_cos_nonneg hu0 hδ
  rw [ForwardProblem.mem_optSet_iff]
  refine ⟨example2DXu0_feasible hu0.le, fun y hy ↦ ?_⟩
  rw [mem_example2DProblem_feasible_iff] at hy
  rw [example2DProblem_obj, example2DProblem_obj]
  simp only [example2DTheta_apply_zero, example2DTheta_apply_one,
    example2DXu0_apply_zero, example2DXu0_apply_one, mul_zero, add_zero]
  have hslack : 0 ≤ Real.cos δ * (y 0 + u * y 1 - u) :=
    mul_nonneg hcos_nonneg (sub_nonneg.mpr hy.1)
  have hnonneg : 0 ≤ (Real.sin δ - u * Real.cos δ) * y 1 := mul_nonneg hdiff hy.2.2.2.1
  have hid : Real.cos δ * y 0 + Real.sin δ * y 1 - Real.cos δ * u =
      (Real.sin δ - u * Real.cos δ) * y 1 + Real.cos δ * (y 0 + u * y 1 - u) := by
    ring
  linarith

/-- For $u > 1$ and $\delta \in (0, \delta_u)$, the unique forward optimal solution is $(0, 1)$. -/
theorem example2D_optSet_lt {u δ : ℝ} (hu : 1 < u) (hδ : δ ∈ Set.Ioo 0 (example2DDeltaU u)) :
    (example2DProblem u).optSet (example2DTheta δ) () = {example2DX01} := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hmem := example2DDeltaU_mem_Ioo_zero_pi_div_two hu0
  have hsin_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ.1 (lt_trans (hδ.2.trans hmem.2) (by linarith [Real.pi_pos]))
  have hdiff : 0 < u * Real.cos δ - Real.sin δ := u_mul_cos_sub_sin_pos hu0 hδ
  ext y
  rw [ForwardProblem.mem_optSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hy, hmin⟩
    have hle := hmin example2DX01 (example2DX01_feasible hu.le)
    rw [mem_example2DProblem_feasible_iff] at hy
    rw [example2DProblem_obj, example2DProblem_obj] at hle
    simp only [example2DTheta_apply_zero, example2DTheta_apply_one,
      example2DX01_apply_zero, example2DX01_apply_one, mul_zero, mul_one, zero_add] at hle
    have hslack : 0 ≤ Real.sin δ * (y 0 + u * y 1 - u) :=
      mul_nonneg hsin_pos.le (sub_nonneg.mpr hy.1)
    have hid : u * (Real.cos δ * y 0 + Real.sin δ * y 1 - Real.sin δ) =
        (u * Real.cos δ - Real.sin δ) * y 0 + Real.sin δ * (y 0 + u * y 1 - u) := by
      ring
    have hineq : (u * Real.cos δ - Real.sin δ) * y 0 ≤ 0 := by nlinarith
    have hy0_nonpos : y 0 ≤ 0 := nonpos_of_mul_nonpos_right hineq hdiff
    have hy0 : y 0 = 0 := le_antisymm hy0_nonpos hy.2.1
    have hy1_le : y 1 ≤ 1 := by
      have h1 : Real.sin δ * y 1 ≤ Real.sin δ * 1 := by
        rw [hy0, mul_zero, zero_add] at hle
        linarith
      exact le_of_mul_le_mul_left h1 hsin_pos
    have hy1_ge : 1 ≤ y 1 := by
      have h1 : u ≤ u * y 1 := by linarith [hy.1, hy0]
      nlinarith
    have hy1 : y 1 = 1 := le_antisymm hy1_le hy1_ge
    ext i
    fin_cases i <;> simp [hy0, hy1]
  · rintro rfl
    exact example2DX01_mem_optSet hu ⟨hδ.1, hδ.2.le⟩

/-- For $u > 1$ and $\delta \in (\delta_u, \pi / 2)$, the unique forward optimal solution is
$(u, 0)$. -/
theorem example2D_optSet_gt {u δ : ℝ} (hu : 1 < u)
    (hδ : δ ∈ Set.Ioo (example2DDeltaU u) (Real.pi / 2)) :
    (example2DProblem u).optSet (example2DTheta δ) () = {example2DXu0 u} := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hmem := example2DDeltaU_mem_Ioo_zero_pi_div_two hu0
  have hcos_pos : 0 < Real.cos δ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1, hδ.1, Real.pi_pos], hδ.2⟩
  have hdiff : 0 < Real.sin δ - u * Real.cos δ := sin_sub_u_mul_cos_pos hu0 hδ
  ext y
  rw [ForwardProblem.mem_optSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hy, hmin⟩
    have hle := hmin (example2DXu0 u) (example2DXu0_feasible hu0.le)
    rw [mem_example2DProblem_feasible_iff] at hy
    rw [example2DProblem_obj, example2DProblem_obj] at hle
    simp only [example2DTheta_apply_zero, example2DTheta_apply_one,
      example2DXu0_apply_zero, example2DXu0_apply_one, mul_zero, add_zero] at hle
    have hslack : 0 ≤ Real.cos δ * (y 0 + u * y 1 - u) :=
      mul_nonneg hcos_pos.le (sub_nonneg.mpr hy.1)
    have hid : Real.cos δ * y 0 + Real.sin δ * y 1 - Real.cos δ * u =
        (Real.sin δ - u * Real.cos δ) * y 1 + Real.cos δ * (y 0 + u * y 1 - u) := by
      ring
    have hineq : (Real.sin δ - u * Real.cos δ) * y 1 ≤ 0 := by linarith
    have hy1_nonpos : y 1 ≤ 0 := nonpos_of_mul_nonpos_right hineq hdiff
    have hy1 : y 1 = 0 := le_antisymm hy1_nonpos hy.2.2.2.1
    have hy0_le : y 0 ≤ u := by
      have h1 : Real.cos δ * y 0 ≤ Real.cos δ * u := by
        rw [hy1, mul_zero, add_zero] at hle
        exact hle
      exact le_of_mul_le_mul_left h1 hcos_pos
    have hy0_ge : u ≤ y 0 := by
      have h1 := hy.1
      rw [hy1, mul_zero, add_zero] at h1
      exact h1
    have hy0 : y 0 = u := le_antisymm hy0_le hy0_ge
    ext i
    fin_cases i <;> simp [hy0, hy1]
  · rintro rfl
    exact example2DXu0_mem_optSet hu ⟨hδ.1.le, hδ.2⟩

/-- For $u > 1$, the forward optimal solution set for the ground-truth parameter $\theta^*$ is
the singleton $\{(0, 1)\}$. -/
lemma example2D_optSet_thetaStar {u : ℝ} (hu : 1 < u) :
    (example2DProblem u).optSet example2DThetaStar () = {example2DX01} := by
  have hmem := example2DDeltaU_mem_Ioo hu
  rw [example2DThetaStar_def]
  exact example2D_optSet_lt hu ⟨by positivity, hmem.1⟩

/-- For $u > 1$, the forward optimal solution set for $\theta_u$ is the facet joining $(0, 1)$
and $(u, 0)$ along $x_1 + u x_2 = u$. -/
theorem example2D_optSet_thetaU {u : ℝ} (hu : 1 < u) :
    (example2DProblem u).optSet (example2DThetaU u) () =
      {x | ∃ t ∈ Set.Icc (0 : ℝ) 1, x = WithLp.toLp 2 ![u * t, 1 - t]} := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hpos : 0 < √(1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  ext y
  rw [ForwardProblem.mem_optSet_iff]
  constructor
  · rintro ⟨hy, hmin⟩
    have hle := hmin example2DX01 (example2DX01_feasible hu.le)
    rw [mem_example2DProblem_feasible_iff] at hy
    rw [example2DProblem_obj, example2DProblem_obj] at hle
    simp only [example2DThetaU_apply_zero, example2DThetaU_apply_one,
      example2DX01_apply_zero, example2DX01_apply_one, mul_zero, mul_one, zero_add] at hle
    have hnum : (y 0 + u * y 1) / √(1 + u ^ 2) ≤ u / √(1 + u ^ 2) := by
      calc
        (y 0 + u * y 1) / √(1 + u ^ 2)
            = 1 / √(1 + u ^ 2) * y 0 + u / √(1 + u ^ 2) * y 1 := by ring
        _ ≤ u / √(1 + u ^ 2) := hle
    have hle_u : y 0 + u * y 1 ≤ u := (div_le_div_iff_of_pos_right hpos).mp hnum
    have heq_u : y 0 + u * y 1 = u := le_antisymm hle_u hy.1
    refine ⟨y 0 / u, ⟨div_nonneg hy.2.1 hu0.le, (div_le_one hu0).mpr hy.2.2.1⟩, ?_⟩
    have hy0_eq : u * (y 0 / u) = y 0 := mul_div_cancel₀ _ hu0.ne'
    have hy1_eq : 1 - y 0 / u = y 1 := by
      apply mul_left_cancel₀ hu0.ne'
      linarith [mul_sub u 1 (y 0 / u)]
    ext i
    fin_cases i
    · simp [hy0_eq]
    · simp [hy1_eq]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨?_, fun z hz ↦ ?_⟩
    · rw [mem_example2DProblem_feasible_iff]
      refine ⟨by simp; ring_nf; rfl, mul_nonneg hu0.le ht.1, mul_le_of_le_one_right hu0.le ht.2,
        by simp; linarith [ht.2], by simp; linarith [ht.1]⟩
    · rw [mem_example2DProblem_feasible_iff] at hz
      rw [example2DProblem_obj, example2DProblem_obj]
      simp only [example2DThetaU_apply_zero, example2DThetaU_apply_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hlhs : 1 / √(1 + u ^ 2) * (u * t) + u / √(1 + u ^ 2) * (1 - t) =
          u / √(1 + u ^ 2) := by
        ring
      have hrhs : 1 / √(1 + u ^ 2) * z 0 + u / √(1 + u ^ 2) * z 1 =
          (z 0 + u * z 1) / √(1 + u ^ 2) := by
        ring
      rw [hlhs, hrhs]
      exact div_le_div_of_nonneg_right hz.1 hpos.le

/-- When `xMin ∈ P.optSet θ u`, the sub-optimality loss at `xHat` equals
`P.obj θ xHat - P.obj θ xMin`. -/
lemma subOptLoss_eq_sub_of_mem_optSet {d : ℕ} {X U : Type*}
    (P : ForwardProblem d X U) {θ : EuclideanSpace ℝ (Fin d)} {u : U} {xHat xMin : X}
    (hxMin : xMin ∈ P.optSet θ u) :
    P.subOptLoss θ u xHat = P.obj θ xHat - P.obj θ xMin := by
  rw [ForwardProblem.mem_optSet_iff] at hxMin
  rw [ForwardProblem.subOptLoss_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨P.obj θ xHat - P.obj θ xMin, ⟨xMin, hxMin.1, rfl⟩⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact sub_le_sub_left (hxMin.2 y hy) _
  · refine le_csSup ?_ ⟨xMin, hxMin.1, rfl⟩
    refine ⟨P.obj θ xHat - P.obj θ xMin, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact sub_le_sub_left (hxMin.2 y hy) _

/-- Exact formula for the sub-optimality loss at $(0, 1)$ across $\Theta$. -/
theorem example2D_subOptLoss_x01 {u δ : ℝ} (hu : 1 < u) (hδ : δ ∈ Set.Ioo 0 (Real.pi / 2)) :
    (example2DProblem u).subOptLoss (example2DTheta δ) () example2DX01 =
      if δ ≤ example2DDeltaU u then 0 else Real.sin δ - u * Real.cos δ := by
  split_ifs with hle
  · rw [subOptLoss_eq_sub_of_mem_optSet _ (example2DX01_mem_optSet hu ⟨hδ.1, hle⟩), sub_self]
  · push Not at hle
    rw [subOptLoss_eq_sub_of_mem_optSet _ (example2DXu0_mem_optSet hu ⟨hle.le, hδ.2⟩),
      example2DProblem_obj, example2DProblem_obj]
    simp only [example2DTheta_apply_zero, example2DTheta_apply_one,
      example2DX01_apply_zero, example2DX01_apply_one,
      example2DXu0_apply_zero, example2DXu0_apply_one]
    ring

/-- Exact formula for the sub-optimality loss at $(u, 0)$ across $\Theta$. -/
theorem example2D_subOptLoss_xu0 {u δ : ℝ} (hu : 1 < u) (hδ : δ ∈ Set.Ioo 0 (Real.pi / 2)) :
    (example2DProblem u).subOptLoss (example2DTheta δ) () (example2DXu0 u) =
      if δ ≤ example2DDeltaU u then u * Real.cos δ - Real.sin δ else 0 := by
  split_ifs with hle
  · rw [subOptLoss_eq_sub_of_mem_optSet _ (example2DX01_mem_optSet hu ⟨hδ.1, hle⟩),
      example2DProblem_obj, example2DProblem_obj]
    simp only [example2DTheta_apply_zero, example2DTheta_apply_one,
      example2DX01_apply_zero, example2DX01_apply_one,
      example2DXu0_apply_zero, example2DXu0_apply_one]
    ring
  · push Not at hle
    rw [subOptLoss_eq_sub_of_mem_optSet _ (example2DXu0_mem_optSet hu ⟨hle.le, hδ.2⟩), sub_self]

/-- At $\theta_u$, the sub-optimality loss vanishes at $(0, 1)$. -/
lemma example2D_subOptLoss_thetaU_x01 {u : ℝ} (hu : 1 < u) :
    (example2DProblem u).subOptLoss (example2DThetaU u) () example2DX01 = 0 := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  rw [example2DThetaU_eq_example2DTheta hu0.le,
    example2D_subOptLoss_x01 hu (example2DDeltaU_mem_Ioo_zero_pi_div_two hu0)]
  simp

/-- At $\theta_u$, the sub-optimality loss vanishes at $(u, 0)$. -/
lemma example2D_subOptLoss_thetaU_xu0 {u : ℝ} (hu : 1 < u) :
    (example2DProblem u).subOptLoss (example2DThetaU u) () (example2DXu0 u) = 0 := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  rw [example2DThetaU_eq_example2DTheta hu0.le,
    example2D_subOptLoss_xu0 hu (example2DDeltaU_mem_Ioo_zero_pi_div_two hu0)]
  simp only [le_refl, ↓reduceIte]
  have h := sin_deltaU_sub_eq hu0.le (δ := example2DDeltaU u)
  simp only [sub_self, Real.sin_zero, mul_zero] at h
  exact h.symm

/-- For every $\theta \in \Theta$ and feasible decision $x \in \mathcal{X}(u)$, the
sub-optimality loss is nonnegative. -/
lemma example2D_subOptLoss_nonneg {u : ℝ} {θ x : EuclideanSpace ℝ (Fin 2)}
    (hθ : θ ∈ example2DThetaSet) (hx : x ∈ (example2DProblem u).feasible ()) :
    0 ≤ (example2DProblem u).subOptLoss θ () x := by
  rcases hθ with ⟨δ, hδ, rfl⟩
  have hcos : 0 ≤ Real.cos δ := (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, hδ.1], hδ.2⟩).le
  have hsin : 0 ≤ Real.sin δ := (Real.sin_pos_of_pos_of_lt_pi hδ.1
    (lt_trans hδ.2 (by linarith [Real.pi_pos]))).le
  have hbdd : BddBelow ((example2DProblem u).obj (example2DTheta δ) ''
      (example2DProblem u).feasible ()) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_example2DProblem_feasible_iff] at hy
    rw [example2DProblem_obj]
    simp only [example2DTheta_apply_zero, example2DTheta_apply_one]
    exact add_nonneg (mul_nonneg hcos hy.2.1) (mul_nonneg hsin hy.2.2.2.1)
  exact (example2DProblem u).subOptLoss_nonneg hx hbdd

/-- When both $(0, 1)$ and $(u, 0)$ appear with positive counts $N_1, N_2 > 0$, the weighted
empirical sub-optimality loss on $\Theta$ is nonnegative and vanishes uniquely at $\theta_u$. -/
theorem example2D_empiricalLoss_eq_zero_iff {u : ℝ} (hu : 1 < u) {N N₁ N₂ : ℕ}
    (hN : 0 < N) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ example2DThetaSet) :
    0 ≤ ((N₁ : ℝ) / N * (example2DProblem u).subOptLoss θ () example2DX01 +
        (N₂ : ℝ) / N * (example2DProblem u).subOptLoss θ () (example2DXu0 u)) ∧
      (((N₁ : ℝ) / N * (example2DProblem u).subOptLoss θ () example2DX01 +
        (N₂ : ℝ) / N * (example2DProblem u).subOptLoss θ () (example2DXu0 u)) = 0 ↔
        θ = example2DThetaU u) := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have h₁ : 0 ≤ (example2DProblem u).subOptLoss θ () example2DX01 :=
    example2D_subOptLoss_nonneg hθ (example2DX01_feasible hu.le)
  have h₂ : 0 ≤ (example2DProblem u).subOptLoss θ () (example2DXu0 u) :=
    example2D_subOptLoss_nonneg hθ (example2DXu0_feasible hu0.le)
  have hc₁ : 0 < (N₁ : ℝ) / N := div_pos (Nat.cast_pos.mpr hN₁) (Nat.cast_pos.mpr hN)
  have hc₂ : 0 < (N₂ : ℝ) / N := div_pos (Nat.cast_pos.mpr hN₂) (Nat.cast_pos.mpr hN)
  refine ⟨by positivity, ?_⟩
  constructor
  · intro hsum
    rcases hθ with ⟨δ, hδ, rfl⟩
    rw [example2D_subOptLoss_x01 hu hδ, example2D_subOptLoss_xu0 hu hδ] at hsum
    rcases lt_trichotomy δ (example2DDeltaU u) with hlt | rfl | hgt
    · have hpos := u_mul_cos_sub_sin_pos hu0 ⟨hδ.1, hlt⟩
      simp only [hlt.le, ↓reduceIte, mul_zero, zero_add] at hsum
      nlinarith
    · exact (example2DThetaU_eq_example2DTheta hu0.le).symm
    · have hpos := sin_sub_u_mul_cos_pos hu0 ⟨hgt, hδ.2⟩
      simp only [hgt.not_ge, ↓reduceIte, mul_zero, add_zero] at hsum
      nlinarith
  · rintro rfl
    rw [example2D_subOptLoss_thetaU_x01 hu, example2D_subOptLoss_thetaU_xu0 hu]
    ring

/-- Any parameter $\theta \in \Theta$ minimizing the sample average sub-optimality loss over a
finite sample containing both $(0, 1)$ and $(u, 0)$ must equal $\theta_u$. -/
lemma example2D_eq_thetaU_of_minimizes_sample {u : ℝ} (hu : 1 < u) {N : ℕ} (hN : 1 ≤ N)
    {xHat : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ k, xHat k = example2DX01 ∨ xHat k = example2DXu0 u)
    (hx01 : ∃ k, xHat k = example2DX01) (hxu0 : ∃ k, xHat k = example2DXu0 u)
    {θBar : EuclideanSpace ℝ (Fin 2)} (hθBar : θBar ∈ example2DThetaSet)
    (hmin : ∀ θ ∈ example2DThetaSet,
      (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss θBar () (xHat k) ≤
        (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss θ () (xHat k)) :
    θBar = example2DThetaU u := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hθU_mem : example2DThetaU u ∈ example2DThetaSet := example2DThetaU_mem_example2DThetaSet hu0
  have hle_zero := hmin (example2DThetaU u) hθU_mem
  have hzero_rhs :
      (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss (example2DThetaU u) () (xHat k) =
        0 := by
    have hterm : ∀ k : Fin N,
        (example2DProblem u).subOptLoss (example2DThetaU u) () (xHat k) = 0 := by
      intro k
      rcases hx k with hk | hk
      · rw [hk, example2D_subOptLoss_thetaU_x01 hu]
      · rw [hk, example2D_subOptLoss_thetaU_xu0 hu]
    simp [hterm]
  rw [hzero_rhs] at hle_zero
  have hnonneg_k : ∀ k : Fin N,
      0 ≤ (example2DProblem u).subOptLoss θBar () (xHat k) := by
    intro k
    rcases hx k with hk | hk
    · rw [hk]
      exact example2D_subOptLoss_nonneg hθBar (example2DX01_feasible hu.le)
    · rw [hk]
      exact example2D_subOptLoss_nonneg hθBar (example2DXu0_feasible hu0.le)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum_le : ∑ k : Fin N, (example2DProblem u).subOptLoss θBar () (xHat k) ≤ 0 := by
    nlinarith [one_div_pos.mpr hN_pos]
  have hsum_eq : ∑ k : Fin N, (example2DProblem u).subOptLoss θBar () (xHat k) = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg fun k _ ↦ hnonneg_k k)
  have hall_zero : ∀ k ∈ (Finset.univ : Finset (Fin N)),
      (example2DProblem u).subOptLoss θBar () (xHat k) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnonneg_k k).mp hsum_eq
  obtain ⟨k₁, hk₁⟩ := hx01
  obtain ⟨k₂, hk₂⟩ := hxu0
  have h01 : (example2DProblem u).subOptLoss θBar () example2DX01 = 0 := by
    simpa [hk₁] using hall_zero k₁ (Finset.mem_univ k₁)
  have hu0' : (example2DProblem u).subOptLoss θBar () (example2DXu0 u) = 0 := by
    simpa [hk₂] using hall_zero k₂ (Finset.mem_univ k₂)
  have hpair := (example2D_empiricalLoss_eq_zero_iff hu hN one_pos one_pos hθBar).2
  refine hpair.mp ?_
  rw [h01, hu0']
  ring

/-! ### Uniform Angle Distribution and Asymptotic Estimation -/

/-- The uniform probability measure on the angle interval $(0, \pi / 2)$. -/
def example2DAngleMeasure : Measure ℝ :=
  ENNReal.ofReal (2 / Real.pi) • volume.restrict (Set.Ioo 0 (Real.pi / 2))

lemma example2DAngleMeasure_def :
    example2DAngleMeasure =
      ENNReal.ofReal (2 / Real.pi) • volume.restrict (Set.Ioo 0 (Real.pi / 2)) := rfl

instance instIsProbabilityMeasureExample2DAngleMeasure :
    IsProbabilityMeasure example2DAngleMeasure := by
  refine ⟨?_⟩
  rw [example2DAngleMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  have hmul : (2 / Real.pi) * (Real.pi / 2) = 1 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [hmul, ENNReal.ofReal_one]

/-- Under the uniform angle measure on $(0, \pi / 2)$, the angle parametrization `example2DTheta`
satisfies the bounded divergence assumption relative to $\theta^*$. -/
theorem example2D_hasBoundedDivergence :
    HasBoundedDivergence example2DAngleMeasure example2DTheta example2DThetaStar 2 := by
  rw [hasBoundedDivergence_iff]
  have hnorm_int : ‖∫ δ, example2DTheta δ ∂example2DAngleMeasure‖ ≤ 1 := by
    calc
      ‖∫ δ, example2DTheta δ ∂example2DAngleMeasure‖
          ≤ ∫ δ, ‖example2DTheta δ‖ ∂example2DAngleMeasure := norm_integral_le_integral_norm _
      _ = ∫ _, (1 : ℝ) ∂example2DAngleMeasure := by simp [example2DTheta_norm]
      _ = 1 := by simp
  have hstar : ‖example2DThetaStar‖ = 1 := example2DTheta_norm (Real.pi / 4)
  calc
    ‖(∫ δ, example2DTheta δ ∂example2DAngleMeasure) - example2DThetaStar‖
        ≤ ‖∫ δ, example2DTheta δ ∂example2DAngleMeasure‖ + ‖example2DThetaStar‖ :=
      norm_sub_le _ _
    _ ≤ 1 + 1 := by linarith
    _ = 2 := by norm_num

/-- Probability of $(0, \delta_u]$ under the uniform angle measure on $(0, \pi / 2)$. -/
lemma example2DAngleMeasure_Ioc_deltaU {u : ℝ} (hu : 0 < u) :
    example2DAngleMeasure (Set.Ioc 0 (example2DDeltaU u)) =
      ENNReal.ofReal (2 * example2DDeltaU u / Real.pi) := by
  have hmem := example2DDeltaU_mem_Ioo_zero_pi_div_two hu
  rw [example2DAngleMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Ioc]
  have hinter : Set.Ioc 0 (example2DDeltaU u) ∩ Set.Ioo 0 (Real.pi / 2) =
      Set.Ioc 0 (example2DDeltaU u) := by
    ext δ
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo, and_iff_left_iff_imp]
    intro h1
    exact ⟨h1.1, h1.2.trans_lt hmem.2⟩
  rw [hinter, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Probability of the subinterval $(\delta_u, \pi / 2)$ under the uniform angle measure on
$(0, \pi / 2)$. -/
lemma example2DAngleMeasure_Ioo_deltaU {u : ℝ} (hu : 0 < u) :
    example2DAngleMeasure (Set.Ioo (example2DDeltaU u) (Real.pi / 2)) =
      ENNReal.ofReal (1 - 2 * example2DDeltaU u / Real.pi) := by
  have hmem := example2DDeltaU_mem_Ioo_zero_pi_div_two hu
  rw [example2DAngleMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Ioo]
  have hinter : Set.Ioo (example2DDeltaU u) (Real.pi / 2) ∩ Set.Ioo 0 (Real.pi / 2) =
      Set.Ioo (example2DDeltaU u) (Real.pi / 2) :=
    Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_left hmem.1.le)
  rw [hinter, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

private lemma example2DAngleMeasure_Ioo_univ :
    example2DAngleMeasure (Set.Ioo 0 (Real.pi / 2)) = 1 := by
  rw [example2DAngleMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Ioo, Set.inter_self, Real.volume_Ioo, sub_zero,
    ← ENNReal.ofReal_mul (by positivity)]
  have hmul : (2 / Real.pi) * (Real.pi / 2) = 1 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [hmul, ENNReal.ofReal_one]

/-- Measurability and exact probability of drawing a mixed sample in $(0, \pi / 2)^N$ containing
at least one angle $\le \delta_u$ and at least one angle $> \delta_u$. -/
lemma example2D_mixedSample_measureReal {u : ℝ} (hu : 0 < u) {N : ℕ} (hN : 1 ≤ N) :
    let μN : Measure (Fin N → ℝ) := Measure.pi (fun _ : Fin N ↦ example2DAngleMeasure)
    let E : Set (Fin N → ℝ) := {δ | (∀ k, δ k ∈ Set.Ioo 0 (Real.pi / 2)) ∧
      (∃ k, δ k ≤ example2DDeltaU u) ∧ (∃ k, example2DDeltaU u < δ k)}
    MeasurableSet E ∧
      μN.real E = 1 - (2 * example2DDeltaU u / Real.pi) ^ N -
        (1 - 2 * example2DDeltaU u / Real.pi) ^ N := by
  intro μN E
  set S : Set (Fin N → ℝ) := Set.univ.pi (fun _ : Fin N ↦ Set.Ioo 0 (Real.pi / 2))
  set A : Set (Fin N → ℝ) := Set.univ.pi (fun _ : Fin N ↦ Set.Ioc 0 (example2DDeltaU u))
  set B : Set (Fin N → ℝ) :=
    Set.univ.pi (fun _ : Fin N ↦ Set.Ioo (example2DDeltaU u) (Real.pi / 2))
  have hmem := example2DDeltaU_mem_Ioo_zero_pi_div_two hu
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hA_meas : MeasurableSet A := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hE_eq : E = S \ (A ∪ B) := by
    ext δ
    simp only [E, S, A, B, Set.mem_sdiff, Set.mem_union, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioc]
    constructor
    · rintro ⟨hS, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
      refine ⟨hS, ?_⟩
      rintro (hA | hB)
      · exact (hA k₂).2.not_gt hk₂
      · exact (hB k₁).1.not_ge hk₁
    · rintro ⟨hS, hnot⟩
      push Not at hnot
      have hA' : ∃ k, ¬ (0 < δ k ∧ δ k ≤ example2DDeltaU u) := by
        simpa [not_forall] using hnot.1
      have hB' : ∃ k, ¬ (example2DDeltaU u < δ k ∧ δ k < Real.pi / 2) := by
        simpa [not_forall] using hnot.2
      refine ⟨hS, ?_, ?_⟩
      · obtain ⟨k, hk⟩ := hB'
        exact ⟨k, le_of_not_gt fun hgt ↦ hk ⟨hgt, (hS k).2⟩⟩
      · obtain ⟨k, hk⟩ := hA'
        exact ⟨k, lt_of_not_ge fun hle ↦ hk ⟨(hS k).1, hle⟩⟩
  have hE_meas : MeasurableSet E := hE_eq ▸ hS_meas.diff (hA_meas.union hB_meas)
  have hA_sub : A ⊆ S := Set.pi_mono fun _ _ x hx ↦ ⟨hx.1, hx.2.trans_lt hmem.2⟩
  have hB_sub : B ⊆ S := Set.pi_mono fun _ _ x hx ↦ ⟨hmem.1.trans hx.1, hx.2⟩
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro δ hA hB
    have hk0 : Fin N := ⟨0, hN⟩
    have h1 := hA hk0 (Set.mem_univ _)
    have h2 := hB hk0 (Set.mem_univ _)
    exact h1.2.not_gt h2.1
  have hμS : μN S = 1 := by
    rw [Measure.pi_pi]
    simp [example2DAngleMeasure_Ioo_univ]
  have hp1_nonneg : 0 ≤ 2 * example2DDeltaU u / Real.pi := by
    have := hmem.1
    positivity
  have hp2_nonneg : 0 ≤ 1 - 2 * example2DDeltaU u / Real.pi := by
    have : 2 * example2DDeltaU u / Real.pi < 1 := by
      rw [div_lt_one Real.pi_pos]
      linarith [hmem.2]
    linarith
  have hμA : μN A = ENNReal.ofReal ((2 * example2DDeltaU u / Real.pi) ^ N) := by
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      example2DAngleMeasure_Ioc_deltaU hu, ← ENNReal.ofReal_pow hp1_nonneg]
  have hμB : μN B = ENNReal.ofReal ((1 - 2 * example2DDeltaU u / Real.pi) ^ N) := by
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      example2DAngleMeasure_Ioo_deltaU hu, ← ENNReal.ofReal_pow hp2_nonneg]
  have hμAB : μN (A ∪ B) = μN A + μN B := measure_union hAB_disj hB_meas
  have hμE : μN E = 1 - (ENNReal.ofReal ((2 * example2DDeltaU u / Real.pi) ^ N) +
      ENNReal.ofReal ((1 - 2 * example2DDeltaU u / Real.pi) ^ N)) := by
    rw [hE_eq, measure_sdiff (Set.union_subset hA_sub hB_sub)
      (hA_meas.union hB_meas).nullMeasurableSet (measure_ne_top _ _), hμS, hμAB, hμA, hμB]
  refine ⟨hE_meas, ?_⟩
  rw [measureReal_def, hμE]
  have hp_sum_le : (2 * example2DDeltaU u / Real.pi) ^ N +
      (1 - 2 * example2DDeltaU u / Real.pi) ^ N ≤ 1 := by
    have hpow1 : (2 * example2DDeltaU u / Real.pi) ^ N ≤ 2 * example2DDeltaU u / Real.pi :=
      pow_le_of_le_one hp1_nonneg (by linarith) (by omega)
    have hpow2 : (1 - 2 * example2DDeltaU u / Real.pi) ^ N ≤
        1 - 2 * example2DDeltaU u / Real.pi :=
      pow_le_of_le_one hp2_nonneg (by linarith) (by omega)
    linarith
  have hadd : ENNReal.ofReal ((2 * example2DDeltaU u / Real.pi) ^ N) +
      ENNReal.ofReal ((1 - 2 * example2DDeltaU u / Real.pi) ^ N) =
      ENNReal.ofReal ((2 * example2DDeltaU u / Real.pi) ^ N +
        (1 - 2 * example2DDeltaU u / Real.pi) ^ N) :=
    (ENNReal.ofReal_add (pow_nonneg hp1_nonneg _) (pow_nonneg hp2_nonneg _)).symm
  rw [hadd, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity), ENNReal.toReal_ofReal
    (by linarith)]
  ring

/-- Every mixed sample of angles in $(0, \pi / 2)^N$ containing both $\delta_{k_1} \le \delta_u$
and $\delta_{k_2} > \delta_u$ forces any empirical sub-optimality IO minimizer to equal
$\theta_u$. -/
lemma example2D_mixedSample_subset_eq_thetaU {u : ℝ} (hu : 1 < u) {N : ℕ} (hN : 1 ≤ N)
    (θBar : (Fin N → ℝ) → EuclideanSpace ℝ (Fin 2))
    (hmin : ∀ δ : Fin N → ℝ, (∀ k, δ k ∈ Set.Ioo 0 (Real.pi / 2)) →
      θBar δ ∈ example2DThetaSet ∧ ∀ θ ∈ example2DThetaSet,
        (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss (θBar δ) ()
          (if δ k ≤ example2DDeltaU u then example2DX01 else example2DXu0 u) ≤
        (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss θ ()
          (if δ k ≤ example2DDeltaU u then example2DX01 else example2DXu0 u)) :
    {δ | (∀ k, δ k ∈ Set.Ioo 0 (Real.pi / 2)) ∧
      (∃ k, δ k ≤ example2DDeltaU u) ∧ (∃ k, example2DDeltaU u < δ k)} ⊆
      {δ | θBar δ = example2DThetaU u} := by
  rintro δ ⟨hS, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
  obtain ⟨hθ_mem, hθ_min⟩ := hmin δ hS
  refine example2D_eq_thetaU_of_minimizes_sample hu hN ?_ ?_ ?_ hθ_mem hθ_min
  · intro k
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · refine ⟨k₁, ?_⟩
    simp [hk₁]
  · refine ⟨k₂, ?_⟩
    simp [hk₂.not_ge]

/-- Finite-sample lower bound on the probability that an empirical sub-optimality IO estimator
equals $\theta_u$. -/
theorem example2D_prob_lower_bound {u : ℝ} (hu : 1 < u) {N : ℕ} (hN : 1 ≤ N)
    (θBar : (Fin N → ℝ) → EuclideanSpace ℝ (Fin 2))
    (hmin : ∀ δ : Fin N → ℝ, (∀ k, δ k ∈ Set.Ioo 0 (Real.pi / 2)) →
      θBar δ ∈ example2DThetaSet ∧ ∀ θ ∈ example2DThetaSet,
        (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss (θBar δ) ()
          (if δ k ≤ example2DDeltaU u then example2DX01 else example2DXu0 u) ≤
        (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss θ ()
          (if δ k ≤ example2DDeltaU u then example2DX01 else example2DXu0 u)) :
    1 - (2 * example2DDeltaU u / Real.pi) ^ N - (1 - 2 * example2DDeltaU u / Real.pi) ^ N ≤
      (Measure.pi fun _ : Fin N ↦ example2DAngleMeasure).real
        {δ | θBar δ = example2DThetaU u} := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  obtain ⟨-, hE_eq⟩ := example2D_mixedSample_measureReal hu0 hN
  rw [← hE_eq]
  exact measureReal_mono (example2D_mixedSample_subset_eq_thetaU hu hN θBar hmin)

/-- The non-mixed sample tail probability $(2\delta_u / \pi)^N + (1 - 2\delta_u / \pi)^N$ vanishes
as $N \to \infty$ for $u > 0$. -/
lemma tendsto_example2D_tail_prob {u : ℝ} (hu : 0 < u) :
    Tendsto (fun N : ℕ ↦ (2 * example2DDeltaU u / Real.pi) ^ N +
        (1 - 2 * example2DDeltaU u / Real.pi) ^ N)
      atTop (nhds 0) := by
  have hmem := example2DDeltaU_mem_Ioo_zero_pi_div_two hu
  have hdu_pos : 0 < example2DDeltaU u := hmem.1
  have hp1_nonneg : 0 ≤ 2 * example2DDeltaU u / Real.pi := by positivity
  have hp1_lt : 2 * example2DDeltaU u / Real.pi < 1 := by
    rw [div_lt_one Real.pi_pos]
    linarith [hmem.2]
  have hp2_nonneg : 0 ≤ 1 - 2 * example2DDeltaU u / Real.pi := by linarith
  have hp2_lt : 1 - 2 * example2DDeltaU u / Real.pi < 1 := by
    have hp1_pos : 0 < 2 * example2DDeltaU u / Real.pi := by positivity
    linarith
  have ht1 : Tendsto (fun N : ℕ ↦ (2 * example2DDeltaU u / Real.pi) ^ N) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hp1_nonneg hp1_lt
  have ht2 : Tendsto (fun N : ℕ ↦ (1 - 2 * example2DDeltaU u / Real.pi) ^ N) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hp2_nonneg hp2_lt
  simpa using ht1.add ht2

/-- Asymptotic convergence of the empirical sub-optimality IO estimator to $\theta_u$ with
probability approaching $1$ as the sample size $N \to \infty$. -/
theorem tendsto_example2D_io_est {u : ℝ} (hu : 1 < u)
    (θBar : ∀ N : ℕ, (Fin N → ℝ) → EuclideanSpace ℝ (Fin 2))
    (hmin : ∀ N : ℕ, 1 ≤ N → ∀ δ : Fin N → ℝ, (∀ k, δ k ∈ Set.Ioo 0 (Real.pi / 2)) →
      θBar N δ ∈ example2DThetaSet ∧ ∀ θ ∈ example2DThetaSet,
        (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss (θBar N δ) ()
          (if δ k ≤ example2DDeltaU u then example2DX01 else example2DXu0 u) ≤
        (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss θ ()
          (if δ k ≤ example2DDeltaU u then example2DX01 else example2DXu0 u)) :
    Tendsto (fun N : ℕ ↦
        (Measure.pi fun _ : Fin N ↦ example2DAngleMeasure).real
          {δ | θBar N δ = example2DThetaU u})
      atTop (nhds 1) := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hlow_lim :
      Tendsto (fun N : ℕ ↦ 1 - ((2 * example2DDeltaU u / Real.pi) ^ N +
          (1 - 2 * example2DDeltaU u / Real.pi) ^ N)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_example2D_tail_prob hu0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hlb := example2D_prob_lower_bound hu hN (θBar N) (hmin N hN)
    linarith
  · filter_upwards with N
    exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)

/-- Every singleton has measure zero under `example2DAngleMeasure`. -/
lemma example2DAngleMeasure_singleton (x : ℝ) : example2DAngleMeasure {x} = 0 := by
  rw [example2DAngleMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_singleton x)]
  have h0 : volume ({x} ∩ Set.Ioo (0 : ℝ) (Real.pi / 2)) = 0 :=
    measure_mono_null Set.inter_subset_left Real.volume_singleton
  rw [h0, mul_zero]

/-- Almost every angle under `example2DAngleMeasure` lies in $(0, \pi / 2)$ and avoids the
tie-breaking boundary angle $\delta_u$. -/
lemma example2DAngleMeasure_ae_ne_deltaU (u : ℝ) :
    ∀ᵐ δ ∂example2DAngleMeasure, δ ∈ Set.Ioo 0 (Real.pi / 2) ∧ δ ≠ example2DDeltaU u := by
  have h1 : ∀ᵐ δ ∂example2DAngleMeasure, δ ∈ Set.Ioo 0 (Real.pi / 2) := by
    rw [ae_iff, example2DAngleMeasure_def, smul_apply, smul_eq_mul]
    change _ * (volume.restrict (Set.Ioo 0 (Real.pi / 2))) (Set.Ioo 0 (Real.pi / 2))ᶜ = 0
    rw [Measure.restrict_apply measurableSet_Ioo.compl, Set.compl_inter_self, measure_empty,
      mul_zero]
  have h2 : ∀ᵐ δ ∂example2DAngleMeasure, δ ≠ example2DDeltaU u := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using
      example2DAngleMeasure_singleton (example2DDeltaU u)
  filter_upwards [h1, h2] with δ hδ1 hδ2
  exact ⟨hδ1, hδ2⟩

/-- Finite-sample lower bound on $\mathbb{P}(\bar{\theta}_N = \theta_u)$ for any observed-decision
selector `xHat` taking values in `optSet` (independent of tie-breaking at $\delta_u$). -/
theorem example2D_prob_lower_bound_of_mem_optSet {u : ℝ} (hu : 1 < u) {N : ℕ} (hN : 1 ≤ N)
    (xHat : (Fin N → ℝ) → Fin N → EuclideanSpace ℝ (Fin 2))
    (hxHat : ∀ δ : Fin N → ℝ, ∀ k : Fin N, δ k ∈ Set.Ioo 0 (Real.pi / 2) →
      xHat δ k ∈ (example2DProblem u).optSet (example2DTheta (δ k)) ())
    (θBar : (Fin N → ℝ) → EuclideanSpace ℝ (Fin 2))
    (hmin : ∀ δ : Fin N → ℝ, (∀ k, δ k ∈ Set.Ioo 0 (Real.pi / 2)) →
      θBar δ ∈ example2DThetaSet ∧ ∀ θ ∈ example2DThetaSet,
        (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss (θBar δ) () (xHat δ k) ≤
        (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss θ () (xHat δ k)) :
    1 - (2 * example2DDeltaU u / Real.pi) ^ N - (1 - 2 * example2DDeltaU u / Real.pi) ^ N ≤
      (Measure.pi fun _ : Fin N ↦ example2DAngleMeasure).real
        {δ | θBar δ = example2DThetaU u} := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  let μN : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ example2DAngleMeasure
  let E : Set (Fin N → ℝ) := {δ | (∀ k, δ k ∈ Set.Ioo 0 (Real.pi / 2)) ∧
    (∃ k, δ k ≤ example2DDeltaU u) ∧ (∃ k, example2DDeltaU u < δ k)}
  let Z : Set (Fin N → ℝ) := ⋃ k : Fin N, (fun δ : Fin N → ℝ ↦ δ k) ⁻¹' {example2DDeltaU u}
  obtain ⟨_, hE_eq⟩ := example2D_mixedSample_measureReal hu0 hN
  have hZ_null : μN Z = 0 := by
    refine measure_iUnion_null fun k ↦ ?_
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ example2DAngleMeasure) k
    rw [hmp.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
    exact example2DAngleMeasure_singleton (example2DDeltaU u)
  have hEZ_eq : μN.real (E \ Z) = μN.real E := by
    rw [measureReal_def, measureReal_def, measure_sdiff_null hZ_null]
  have hsub : E \ Z ⊆ {δ | θBar δ = example2DThetaU u} := by
    rintro δ ⟨⟨hS, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩, hnotZ⟩
    have hne_k : ∀ k : Fin N, δ k ≠ example2DDeltaU u := fun k hk_eq ↦
      hnotZ (Set.mem_iUnion.mpr ⟨k, hk_eq⟩)
    obtain ⟨hθ_mem, hθ_min⟩ := hmin δ hS
    refine example2D_eq_thetaU_of_minimizes_sample hu hN ?_ ?_ ?_ hθ_mem hθ_min
    · intro k
      rcases lt_or_gt_of_ne (hne_k k) with hlt | hgt
      · left
        have hmem := hxHat δ k (hS k)
        rwa [example2D_optSet_lt hu ⟨(hS k).1, hlt⟩, Set.mem_singleton_iff] at hmem
      · right
        have hmem := hxHat δ k (hS k)
        rwa [example2D_optSet_gt hu ⟨hgt, (hS k).2⟩, Set.mem_singleton_iff] at hmem
    · refine ⟨k₁, ?_⟩
      have hlt : δ k₁ < example2DDeltaU u := lt_of_le_of_ne hk₁ (hne_k k₁)
      have hmem := hxHat δ k₁ (hS k₁)
      rwa [example2D_optSet_lt hu ⟨(hS k₁).1, hlt⟩, Set.mem_singleton_iff] at hmem
    · refine ⟨k₂, ?_⟩
      have hmem := hxHat δ k₂ (hS k₂)
      rwa [example2D_optSet_gt hu ⟨hk₂, (hS k₂).2⟩, Set.mem_singleton_iff] at hmem
  rw [← hE_eq, ← hEZ_eq]
  exact measureReal_mono hsub

/-- Asymptotic convergence $\mathbb{P}(\bar{\theta}_N = \theta_u) \to 1$ as $N \to \infty$ for any
observed-decision selector `xHat` valued in `optSet` (independent of tie-breaking at $\delta_u$). -/
theorem tendsto_example2D_io_est_of_mem_optSet {u : ℝ} (hu : 1 < u)
    (xHat : ∀ N : ℕ, (Fin N → ℝ) → Fin N → EuclideanSpace ℝ (Fin 2))
    (hxHat : ∀ N : ℕ, ∀ δ : Fin N → ℝ, ∀ k : Fin N, δ k ∈ Set.Ioo 0 (Real.pi / 2) →
      xHat N δ k ∈ (example2DProblem u).optSet (example2DTheta (δ k)) ())
    (θBar : ∀ N : ℕ, (Fin N → ℝ) → EuclideanSpace ℝ (Fin 2))
    (hmin : ∀ N : ℕ, 1 ≤ N → ∀ δ : Fin N → ℝ, (∀ k, δ k ∈ Set.Ioo 0 (Real.pi / 2)) →
      θBar N δ ∈ example2DThetaSet ∧ ∀ θ ∈ example2DThetaSet,
        (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss (θBar N δ) () (xHat N δ k) ≤
        (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss θ () (xHat N δ k)) :
    Tendsto (fun N : ℕ ↦
        (Measure.pi fun _ : Fin N ↦ example2DAngleMeasure).real
          {δ | θBar N δ = example2DThetaU u})
      atTop (nhds 1) := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hlow_lim :
      Tendsto (fun N : ℕ ↦ 1 - ((2 * example2DDeltaU u / Real.pi) ^ N +
          (1 - 2 * example2DDeltaU u / Real.pi) ^ N)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_example2D_tail_prob hu0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hlb := example2D_prob_lower_bound_of_mem_optSet hu hN (xHat N) (hxHat N) (θBar N)
      (hmin N hN)
    linarith
  · filter_upwards with N
    exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)

/-- Explicit non-vacuity witness for the empirical sub-optimality IO estimator: for every $u > 1$,
there exist an `optSet`-valued decision selector `xHat` and an adversarial empirical IO minimizer
`θBar` in `example2DThetaSet` that strictly avoids $\theta_u$ on all one-sided samples yet still
satisfies $\mathbb{P}(\bar{\theta}_N = \theta_u) \to 1$ as $N \to \infty$. -/
theorem exists_example2D_io_minimizer_witness {u : ℝ} (hu : 1 < u) :
    ∃ (xHat : ∀ N : ℕ, (Fin N → ℝ) → Fin N → EuclideanSpace ℝ (Fin 2))
      (θBar : ∀ N : ℕ, (Fin N → ℝ) → EuclideanSpace ℝ (Fin 2)),
      (∀ N δ k, δ k ∈ Set.Ioo 0 (Real.pi / 2) →
        xHat N δ k ∈ (example2DProblem u).optSet (example2DTheta (δ k)) ()) ∧
      (∀ N, 1 ≤ N → ∀ δ, (∀ k, δ k ∈ Set.Ioo 0 (Real.pi / 2)) →
        θBar N δ ∈ example2DThetaSet ∧ ∀ θ ∈ example2DThetaSet,
          (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss (θBar N δ) ()
            (xHat N δ k) ≤
          (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss θ () (xHat N δ k)) ∧
      (∀ N, 1 ≤ N → ∀ δ, (∀ k, δ k ≤ example2DDeltaU u) → θBar N δ ≠ example2DThetaU u) ∧
      (∀ N, 1 ≤ N → ∀ δ, (∀ k, example2DDeltaU u < δ k) → θBar N δ ≠ example2DThetaU u) ∧
      Tendsto (fun N : ℕ ↦
          (Measure.pi fun _ : Fin N ↦ example2DAngleMeasure).real
            {δ | θBar N δ = example2DThetaU u})
        atTop (nhds 1) := by
  classical
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hdu := example2DDeltaU_mem_Ioo_zero_pi_div_two hu0
  let δ₁ : ℝ := example2DDeltaU u / 2
  let δ₂ : ℝ := (example2DDeltaU u + Real.pi / 2) / 2
  have hδ₁ : δ₁ ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by dsimp [δ₁]; linarith [hdu.1],
    by dsimp [δ₁]; linarith [hdu.1, hdu.2, Real.pi_pos]⟩
  have hδ₁_lt : δ₁ < example2DDeltaU u := by dsimp [δ₁]; linarith [hdu.1]
  have hδ₂ : δ₂ ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by dsimp [δ₂]; linarith [hdu.1, hdu.2, Real.pi_pos],
    by dsimp [δ₂]; linarith [hdu.1, hdu.2, Real.pi_pos]⟩
  have hδ₂_gt : example2DDeltaU u < δ₂ := by dsimp [δ₂]; linarith [hdu.2]
  let xHat : ∀ N : ℕ, (Fin N → ℝ) → Fin N → EuclideanSpace ℝ (Fin 2) :=
    fun _ δ k ↦ if δ k ≤ example2DDeltaU u then example2DX01 else example2DXu0 u
  let θBar : ∀ N : ℕ, (Fin N → ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun N δ ↦
      if ∀ k : Fin N, δ k ≤ example2DDeltaU u then example2DTheta δ₁
      else if ∀ k : Fin N, example2DDeltaU u < δ k then example2DTheta δ₂
      else example2DThetaU u
  have hxHat : ∀ N δ k, δ k ∈ Set.Ioo 0 (Real.pi / 2) →
      xHat N δ k ∈ (example2DProblem u).optSet (example2DTheta (δ k)) () := by
    intro N δ k hδ
    dsimp only [xHat]
    split_ifs with hle
    · exact example2DX01_mem_optSet hu ⟨hδ.1, hle⟩
    · push Not at hle
      exact example2DXu0_mem_optSet hu ⟨hle.le, hδ.2⟩
  have hmin : ∀ N, 1 ≤ N → ∀ δ, (∀ k, δ k ∈ Set.Ioo 0 (Real.pi / 2)) →
      θBar N δ ∈ example2DThetaSet ∧ ∀ θ ∈ example2DThetaSet,
        (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss (θBar N δ) ()
          (xHat N δ k) ≤
        (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss θ () (xHat N δ k) := by
    intro N _ δ _
    have hrhs_nonneg : ∀ θ ∈ example2DThetaSet,
        0 ≤ (1 / (N : ℝ)) * ∑ k : Fin N, (example2DProblem u).subOptLoss θ () (xHat N δ k) := by
      intro θ hθ
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ ?_)
      dsimp only [xHat]
      split_ifs
      · exact example2D_subOptLoss_nonneg hθ (example2DX01_feasible hu.le)
      · exact example2D_subOptLoss_nonneg hθ (example2DXu0_feasible hu0.le)
    dsimp only [θBar]
    split_ifs with hAllLe hAllGt
    · refine ⟨⟨δ₁, hδ₁, rfl⟩, fun θ hθ ↦ ?_⟩
      have hzero : ∀ k : Fin N,
          (example2DProblem u).subOptLoss (example2DTheta δ₁) () (xHat N δ k) = 0 := by
        intro k
        dsimp only [xHat]
        simp only [hAllLe k, ↓reduceIte]
        rw [example2D_subOptLoss_x01 hu hδ₁]
        simp [hδ₁_lt.le]
      simp_rw [hzero, Finset.sum_const_zero, mul_zero]
      exact hrhs_nonneg θ hθ
    · refine ⟨⟨δ₂, hδ₂, rfl⟩, fun θ hθ ↦ ?_⟩
      have hzero : ∀ k : Fin N,
          (example2DProblem u).subOptLoss (example2DTheta δ₂) () (xHat N δ k) = 0 := by
        intro k
        dsimp only [xHat]
        simp only [(hAllGt k).not_ge, ↓reduceIte]
        rw [example2D_subOptLoss_xu0 hu hδ₂]
        simp [hδ₂_gt.not_ge]
      simp_rw [hzero, Finset.sum_const_zero, mul_zero]
      exact hrhs_nonneg θ hθ
    · refine ⟨example2DThetaU_mem_example2DThetaSet hu0, fun θ hθ ↦ ?_⟩
      have hzero : ∀ k : Fin N,
          (example2DProblem u).subOptLoss (example2DThetaU u) () (xHat N δ k) = 0 := by
        intro k
        dsimp only [xHat]
        split_ifs
        · exact example2D_subOptLoss_thetaU_x01 hu
        · exact example2D_subOptLoss_thetaU_xu0 hu
      simp_rw [hzero, Finset.sum_const_zero, mul_zero]
      exact hrhs_nonneg θ hθ
  have hne₁ : example2DTheta δ₁ ≠ example2DThetaU u := by
    intro hEq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq
    rw [example2DThetaU_eq_example2DTheta hu0.le] at h0
    simp only [example2DTheta_apply_zero] at h0
    have hlt := Real.strictAntiOn_cos
      ⟨hδ₁.1.le, by linarith [hδ₁.2, Real.pi_pos]⟩
      ⟨hdu.1.le, by linarith [hdu.2, Real.pi_pos]⟩ hδ₁_lt
    exact hlt.ne' h0
  have hne₂ : example2DTheta δ₂ ≠ example2DThetaU u := by
    intro hEq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq
    rw [example2DThetaU_eq_example2DTheta hu0.le] at h0
    simp only [example2DTheta_apply_zero] at h0
    have hlt := Real.strictAntiOn_cos
      ⟨hdu.1.le, by linarith [hdu.2, Real.pi_pos]⟩
      ⟨hδ₂.1.le, by linarith [hδ₂.2, Real.pi_pos]⟩ hδ₂_gt
    exact hlt.ne h0
  refine ⟨xHat, θBar, hxHat, hmin, ?_, ?_,
    tendsto_example2D_io_est_of_mem_optSet hu xHat hxHat θBar hmin⟩
  · intro N _ δ hAllLe
    dsimp only [θBar]
    split_ifs
    exact hne₁
  · intro N hN δ hAllGt
    have hnotLe : ¬ ∀ k : Fin N, δ k ≤ example2DDeltaU u := by
      intro hAllLe
      exact (hAllGt ⟨0, hN⟩).not_ge (hAllLe ⟨0, hN⟩)
    dsimp only [θBar]
    split_ifs
    exact hne₂

end Papers.arxiv_2402_01489

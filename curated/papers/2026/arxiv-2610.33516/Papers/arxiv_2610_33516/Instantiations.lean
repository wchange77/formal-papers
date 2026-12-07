module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Zozoulenko, Daniel Falkowski, Thomas
   Cass, Lukas Gonon, "Affine-invariant Cubic Newton with Weak Learners", arXiv:2610.33516 (v1),
   https://arxiv.org/abs/2610.33516. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2610_33516.AdaptiveAndCoordDescent
public import Papers.arxiv_2610_33516.AlternativeTreeAngle
public import Papers.arxiv_2610_33516.ConvergenceRates

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Papers.arxiv_2610_33516.DualityAndReduction
import Papers.arxiv_2610_33516.SSCAndTaylor

/-!
# Concrete Loss, Weak-Learner, and Stochastic Tree-Alignment Instantiations

This module instantiates the general affine-invariant cubic Newton (`weak-AICN`), Newton
Coordinate Descent, and stochastic tree-alignment frameworks on concrete non-degenerate objectives,
operators, and probability spaces under standard Lean axioms:

1. **Empirical `ℓ₂`-regularized binary logistic loss & tree-boosting `weak-AICN`**:
   scalar regularity, two-sided curvature `μ ≤ l''(z) ≤ 1/4 + μ`, `(1/4)`-Lipschitz Hessian,
   semi-strong self-concordance (`IsSemiStronglySelfConcordant`), global strong convexity,
   minimizer existence, general Hessian-dominance bridge
   (`hasHessianDominance_of_strongConvex_smooth`), tree weak-Newton and `weak-AICN` existence on
   `treeClass J X`, global/linear rates, and a two-sample depth-1 non-degeneracy witness.
2. **Non-diagonal quadratic loss & Newton Coordinate Descent on `ℝ²`**:
   symmetric operator `nonDiagOp2D` with eigenvalues `1` and `3` (`κ = 3`), exact Newton step
   `(2/3, -1/3)`, coordinate weak-Newton step `(1/2, 0)`, exact Hessian cosine angle `√3 / 2`,
   and strict improvement over the Rayleigh condition-number lower bound `1 / √6`.
3. **Non-identity metric proxy model and depth-1 weighted dyadic tree benchmark on `n = 4`**:
   diagonal operator `nonIdDiagOp4` with weights `(1, 2, 3, 4)`, i.i.d. `Uniform([0, 1]²)` metric
   model `nonIdMetricModel`, Beta minorant and expectation bounds (`≥ 1 / 2` at `J = 1`, `= 1` at
   `J = 2`), and exact weighted leaf averages `7 / 3` and `30 / 7`.
4. **Gaussian signal-plus-noise alignment instantiation**:
   product Gaussian space `Fin 4 → ℝ`, canonical `nonIdDiagOp4`-orthonormal frame, tree signal
   `sig4`, and noncentral/null tree alignment bounds yielding `𝔼[Θ₁(x; sig4 + ε | H₄)²] ≥ 1 / 2`.

## Main declarations

* `Papers.«arxiv-2610.33516».regLogisticLoss` &
  `Papers.«arxiv-2610.33516».isSemiStronglySelfConcordant_regLogisticLoss`: scalar regularized
  logistic loss and SSC constant `1 / (4 * μ ^ (3 / 2))`.
* `Papers.«arxiv-2610.33516».empRegLogisticLoss`,
  `Papers.«arxiv-2610.33516».hasHessianDominance_of_strongConvex_smooth`, &
  `Papers.«arxiv-2610.33516».exists_isMinOn_quadraticModel_treeClass`: empirical regularized
  logistic risk, Hessian-dominance bridge, and tree weak-Newton existence.
* `Papers.«arxiv-2610.33516».empRegLogisticLoss_tree_global_rate`,
  `Papers.«arxiv-2610.33516».empRegLogisticLoss_tree_local_linear`,
  `Papers.«arxiv-2610.33516».empRegLogisticLoss_tree_hessDominatedLinear`, &
  `Papers.«arxiv-2610.33516».empRegLogisticLoss_sample2_witness`: tree-boosting convergence rates
  and two-sample non-degeneracy witness.
* `Papers.«arxiv-2610.33516».nonDiagOp2D`, `Papers.«arxiv-2610.33516».nonDiagQuadLoss`,
  `Papers.«arxiv-2610.33516».weakCosineAngle_nonDiagOp2D_coordWeakLearners`, &
  `Papers.«arxiv-2610.33516».cond_bound_lt_weakCosineAngle_nonDiagOp2D`: 2D non-diagonal quadratic
  and Newton Coordinate Descent instantiation.
* `Papers.«arxiv-2610.33516».nonIdDiagOp4`, `Papers.«arxiv-2610.33516».nonIdMetricModel`,
  `Papers.«arxiv-2610.33516».nonIdMetricModel_le_integral_proxyTreeCosine_sq`, &
  `Papers.«arxiv-2610.33516».dyadicTree_sample4_eq`: non-identity metric proxy model and depth-1
  dyadic tree benchmark.
* `Papers.«arxiv-2610.33516».gaussianProdMeasure4`,
  `Papers.«arxiv-2610.33516».instantiation_alternative_tree_angle_bound`, &
  `Papers.«arxiv-2610.33516».instantiation_alternative_tree_angle_zero_signal`: product Gaussian
  signal-plus-noise alignment instantiation.

## Source correspondence

Read against `references.tex` (`arXiv:2610.33516v1`):

* Sections 3–4.1 (`\label{thm:aicn_global_rate}`, `\label{thm:local_linear}`,
  `\label{thm:hessDominatedLinear}`, `\label{thm:ssc_inheritance}`): regularized logistic risk
  and tree-boosting `weak-AICN` instantiations.
* Section 4.1 & Appendices F–G (`\label{thm:tree-dyadic-lower-bound}`,
  `\label{thm:tree-average-main}`, `\label{alg:dyadic-tree-benchmark}`): non-identity metric
  model and depth-1 dyadic tree benchmark.
* Section 4.2 & Appendix D (`\label{alg:NewtonCoordinateDescent}`,
  `\label{prop:coordinate_descent_lower_bound}`): 2D non-diagonal quadratic instantiation of Newton
  Coordinate Descent.
* Appendix H (`\label{thm:alternative_tree_angle}`): Gaussian signal-plus-noise alignment.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Gradient NNReal

noncomputable section

namespace Papers.arxiv_2610_33516

section EmpiricalDiagHelpers

/-- Diagonal continuous linear operator `(empDiagCLM d u)_i = d_i u_i` on `EmpiricalVec n`. -/
def empDiagCLM {n : ℕ} (d : Fin n → ℝ) : EmpiricalVec n →L[ℝ] EmpiricalVec n :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun i ↦ d i * u.ofFun i⟩
      map_add' := fun u v ↦ by ext i; simp [mul_add]
      map_smul' := fun c u ↦ by ext i; simp; ring }
    (∑ i : Fin n, |d i|)
    (fun u ↦ by
      have hM : 0 ≤ ∑ i : Fin n, |d i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg u)), mul_pow, norm_sq_eq,
        norm_sq_eq, mul_left_comm ((∑ i, |d i|) ^ 2) (n : ℝ)⁻¹ _]
      conv_rhs => rw [Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hn0
      have hi : |d i| ≤ ∑ j : Fin n, |d j| :=
        Finset.single_le_sum (f := fun j : Fin n ↦ |d j|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ i)
      have hi2 : d i ^ 2 ≤ (∑ j : Fin n, |d j|) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      exact (by ring : (d i * u.ofFun i) ^ 2 = d i ^ 2 * u.ofFun i ^ 2).trans_le
        (mul_le_mul_of_nonneg_right hi2 (sq_nonneg _)))

/-- Coordinate evaluation of `empDiagCLM d u`. -/
@[simp] theorem empDiagCLM_apply_ofFun {n : ℕ} (d : Fin n → ℝ) (u : EmpiricalVec n) (i : Fin n) :
    (empDiagCLM d u).ofFun i = d i * u.ofFun i := rfl

private lemma isSelfAdjoint_empDiagCLM {n : ℕ} (d : Fin n → ℝ) : IsSelfAdjoint (empDiagCLM d) := by
  apply LinearMap.IsSymmetric.isSelfAdjoint
  intro u v
  simp only [ContinuousLinearMap.coe_coe, inner_eq, empDiagCLM_apply_ofFun]
  exact congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ by ring)

private lemma le_inner_empDiagCLM {n : ℕ} {d : Fin n → ℝ} {μ : ℝ} (hd : ∀ i, μ ≤ d i)
    (u : EmpiricalVec n) : μ * ‖u‖ ^ 2 ≤ ⟪empDiagCLM d u, u⟫_ℝ := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  rw [norm_sq_eq, inner_eq, mul_left_comm μ (n : ℝ)⁻¹ _, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hn0
  rw [empDiagCLM_apply_ofFun]
  exact (mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)).trans_eq (by ring)

private lemma inner_empDiagCLM_le {n : ℕ} {d : Fin n → ℝ} {S : ℝ} (hd : ∀ i, d i ≤ S)
    (u : EmpiricalVec n) : ⟪empDiagCLM d u, u⟫_ℝ ≤ S * ‖u‖ ^ 2 := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  rw [norm_sq_eq, inner_eq, mul_left_comm S (n : ℝ)⁻¹ _]
  conv_rhs => rw [Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hn0
  rw [empDiagCLM_apply_ofFun]
  exact (by ring : d i * u.ofFun i * u.ofFun i = d i * u.ofFun i ^ 2).trans_le
    (mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _))

private lemma isStrictlyPositive_empDiagCLM {n : ℕ} {d : Fin n → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hd : ∀ i, μ ≤ d i) : IsStrictlyPositive (empDiagCLM d) :=
  isStrictlyPositive_of_coercive (isSelfAdjoint_empDiagCLM d) hμ (le_inner_empDiagCLM hd)

end EmpiricalDiagHelpers

section RegLogisticAndTreeBoosting

/-- Scalar `ℓ₂`-regularized binary logistic loss `log(1 + exp z) - y z + (μ / 2) z²`. -/
def regLogisticLoss (μ y z : ℝ) : ℝ :=
  Real.log (1 + Real.exp z) - y * z + (μ / 2) * z ^ 2

/-- Unfolding lemma for `regLogisticLoss`. -/
theorem regLogisticLoss_def (μ y z : ℝ) :
    regLogisticLoss μ y z = Real.log (1 + Real.exp z) - y * z + (μ / 2) * z ^ 2 := rfl

/-- Pointwise derivative witness for `regLogisticLoss μ y`. -/
theorem hasDerivAt_regLogisticLoss (μ y z : ℝ) :
    HasDerivAt (regLogisticLoss μ y) (Real.exp z / (1 + Real.exp z) - y + μ * z) z := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + Real.exp s))
      (Real.exp z / (1 + Real.exp z)) z := by
    simpa using ((Real.hasDerivAt_exp z).const_add 1).log (by positivity : 0 < 1 + Real.exp z).ne'
  have h2 : HasDerivAt (fun s : ℝ ↦ y * s) y z := by simpa using (hasDerivAt_id z).const_mul y
  have h3 : HasDerivAt (fun s : ℝ ↦ (μ / 2) * s ^ 2) (μ * z) z := by
    convert (hasDerivAt_pow 2 z).const_mul (μ / 2) using 1; ring
  exact (h1.sub h2).add h3

/-- Global differentiability of `regLogisticLoss μ y`. -/
theorem differentiable_regLogisticLoss (μ y : ℝ) : Differentiable ℝ (regLogisticLoss μ y) :=
  fun z ↦ (hasDerivAt_regLogisticLoss μ y z).differentiableAt

/-- Explicit first derivative `deriv (regLogisticLoss μ y) z = exp z / (1 + exp z) - y + μ z`. -/
theorem deriv_regLogisticLoss (μ y z : ℝ) :
    deriv (regLogisticLoss μ y) z = Real.exp z / (1 + Real.exp z) - y + μ * z :=
  (hasDerivAt_regLogisticLoss μ y z).deriv

/-- Pointwise second-derivative witness for `regLogisticLoss μ y`. -/
theorem hasDerivAt_deriv_regLogisticLoss (μ y z : ℝ) :
    HasDerivAt (deriv (regLogisticLoss μ y)) (Real.exp z / (1 + Real.exp z) ^ 2 + μ) z := by
  rw [show deriv (regLogisticLoss μ y) = fun s : ℝ ↦ Real.exp s / (1 + Real.exp s) - y + μ * s
    from funext (deriv_regLogisticLoss μ y)]
  have hpos : 0 < 1 + Real.exp z := by positivity
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp s / (1 + Real.exp s))
      (Real.exp z / (1 + Real.exp z) ^ 2) z := by
    convert (Real.hasDerivAt_exp z).div ((Real.hasDerivAt_exp z).const_add 1) hpos.ne' using 1
    field_simp [hpos.ne']; ring
  exact (h1.sub_const y).add (by simpa using (hasDerivAt_id z).const_mul μ)

/-- Global differentiability of `deriv (regLogisticLoss μ y)`. -/
theorem differentiable_deriv_regLogisticLoss (μ y : ℝ) :
    Differentiable ℝ (deriv (regLogisticLoss μ y)) :=
  fun z ↦ (hasDerivAt_deriv_regLogisticLoss μ y z).differentiableAt

/-- Explicit second derivative `deriv (deriv (regLogisticLoss μ y)) z = exp z / (1 + exp z)² + μ`.
-/
theorem deriv_deriv_regLogisticLoss (μ y z : ℝ) :
    deriv (deriv (regLogisticLoss μ y)) z = Real.exp z / (1 + Real.exp z) ^ 2 + μ :=
  (hasDerivAt_deriv_regLogisticLoss μ y z).deriv

/-- Curvature lower bound `μ ≤ deriv (deriv (regLogisticLoss μ y)) z`. -/
theorem le_deriv_deriv_regLogisticLoss (μ y z : ℝ) :
    μ ≤ deriv (deriv (regLogisticLoss μ y)) z := by
  rw [deriv_deriv_regLogisticLoss]
  linarith [show 0 ≤ Real.exp z / (1 + Real.exp z) ^ 2 by positivity]

/-- Strict positivity of the second derivative of `regLogisticLoss μ y` when `0 < μ`. -/
theorem deriv_deriv_regLogisticLoss_pos {μ : ℝ} (hμ : 0 < μ) (y z : ℝ) :
    0 < deriv (deriv (regLogisticLoss μ y)) z :=
  hμ.trans_le (le_deriv_deriv_regLogisticLoss μ y z)

private lemma exp_div_one_add_sq_le_quarter (z : ℝ) :
    Real.exp z / (1 + Real.exp z) ^ 2 ≤ 1 / 4 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (1 - Real.exp z)]

/-- Curvature upper bound `deriv (deriv (regLogisticLoss μ y)) z ≤ 1 / 4 + μ`. -/
theorem deriv_deriv_regLogisticLoss_le (μ y z : ℝ) :
    deriv (deriv (regLogisticLoss μ y)) z ≤ 1 / 4 + μ := by
  rw [deriv_deriv_regLogisticLoss]
  linarith [exp_div_one_add_sq_le_quarter z]

private lemma hasDerivAt_logisticCurvature (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp u / (1 + Real.exp u) ^ 2)
      (Real.exp s * (1 - Real.exp s) / (1 + Real.exp s) ^ 3) s := by
  have hpos : 0 < 1 + Real.exp s := by positivity
  have hd_den : HasDerivAt (fun u : ℝ ↦ (1 + Real.exp u) ^ 2)
      (2 * (1 + Real.exp s) * Real.exp s) s := by
    convert ((Real.hasDerivAt_exp s).const_add 1).pow 2 using 1; ring
  convert (Real.hasDerivAt_exp s).div hd_den (pow_ne_zero 2 hpos.ne') using 1
  field_simp [hpos.ne']; ring

/-- Lipschitz continuity of the second derivative of `regLogisticLoss μ y` with constant `1 / 4`.
-/
theorem abs_deriv_deriv_regLogisticLoss_sub_le (μ y z t : ℝ) :
    |deriv (deriv (regLogisticLoss μ y)) (z + t) - deriv (deriv (regLogisticLoss μ y)) z| ≤
      (1 / 4 : ℝ) * |t| := by
  have hbound : ∀ s ∈ (Set.univ : Set ℝ),
      ‖deriv (fun u : ℝ ↦ Real.exp u / (1 + Real.exp u) ^ 2) s‖ ≤ (1 / 4 : ℝ) := by
    intro s _
    have hpos : 0 < 1 + Real.exp s := by positivity
    rw [Real.norm_eq_abs, (hasDerivAt_logisticCurvature s).deriv, abs_div, abs_mul,
      abs_of_pos (Real.exp_pos s), abs_of_pos (pow_pos hpos 3)]
    have habs_sub : |1 - Real.exp s| ≤ 1 + Real.exp s :=
      abs_le.mpr ⟨by linarith [Real.exp_pos s], by linarith [Real.exp_pos s]⟩
    calc
      Real.exp s * |1 - Real.exp s| / (1 + Real.exp s) ^ 3 ≤
          (Real.exp s * (1 + Real.exp s)) / (1 + Real.exp s) ^ 3 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs_sub (Real.exp_nonneg s))
          (pow_nonneg hpos.le 3)
      _ = Real.exp s / (1 + Real.exp s) ^ 2 := by field_simp [hpos.ne']
      _ ≤ 1 / 4 := exp_div_one_add_sq_le_quarter s
  have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun s _ ↦ (hasDerivAt_logisticCurvature s).differentiableAt) hbound
    (Set.mem_univ z) (Set.mem_univ (z + t))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at hmvt
  rw [deriv_deriv_regLogisticLoss, deriv_deriv_regLogisticLoss]
  simpa only [add_sub_add_right_eq_sub] using hmvt

/-- Semi-strong self-concordance of `regLogisticLoss μ y` with constant `1 / (4 * μ ^ (3 / 2))`.
-/
theorem isSemiStronglySelfConcordant_regLogisticLoss {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    IsSemiStronglySelfConcordant (regLogisticLoss μ y) (1 / (4 * μ ^ (3 / 2 : ℝ))) := by
  refine isSemiStronglySelfConcordant_real_of_deriv2_pos (differentiable_regLogisticLoss μ y)
    (differentiable_deriv_regLogisticLoss μ y) (deriv_deriv_regLogisticLoss_pos hμ y)
    (by positivity) fun z t ↦ ?_
  let d2 : ℝ := deriv (deriv (regLogisticLoss μ y)) z
  have hμ_le : μ ≤ d2 := le_deriv_deriv_regLogisticLoss μ y z
  have hd2_pos : 0 < d2 := hμ.trans_le hμ_le
  have hμ_pow : μ ^ (3 / 2 : ℝ) ≤ d2 * Real.sqrt d2 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hμ, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    exact mul_le_mul hμ_le (Real.sqrt_le_sqrt hμ_le) (Real.sqrt_nonneg μ) hd2_pos.le
  refine (div_le_div_of_nonneg_right (abs_deriv_deriv_regLogisticLoss_sub_le μ y z t)
    hd2_pos.le).trans ?_
  rw [div_le_iff₀ hd2_pos,
    show 1 / (4 * μ ^ (3 / 2 : ℝ)) * |t| * Real.sqrt d2 * d2 =
      (|t| * (d2 * Real.sqrt d2)) / (4 * μ ^ (3 / 2 : ℝ)) by ring,
    le_div_iff₀ (by positivity : 0 < 4 * μ ^ (3 / 2 : ℝ))]
  linarith [mul_le_mul_of_nonneg_left hμ_pow (abs_nonneg t)]

private lemma regLogisticLoss_sub_ge (μ y z z₀ : ℝ) :
    regLogisticLoss μ y z₀ + deriv (regLogisticLoss μ y) z₀ * (z - z₀) + (μ / 2) * (z - z₀) ^ 2 ≤
      regLogisticLoss μ y z := by
  have hconv := convexOn_univ_of_deriv2_nonneg (differentiable_regLogisticLoss 0 y)
    (differentiable_deriv_regLogisticLoss 0 y) (le_deriv_deriv_regLogisticLoss 0 y)
  have htan : regLogisticLoss 0 y z₀ + deriv (regLogisticLoss 0 y) z₀ * (z - z₀) ≤
      regLogisticLoss 0 y z := by
    rcases lt_trichotomy z₀ z with hlt | rfl | hgt
    · have hs := hconv.deriv_le_slope (Set.mem_univ z₀) (Set.mem_univ z) hlt
        (differentiable_regLogisticLoss 0 y z₀)
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hs; linarith
    · simp
    · have hs := hconv.slope_le_deriv (Set.mem_univ z) (Set.mem_univ z₀) hgt
        (differentiable_regLogisticLoss 0 y z₀)
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at hs; linarith
  simp only [regLogisticLoss_def, deriv_regLogisticLoss, zero_mul, add_zero, zero_div]
    at htan ⊢
  nlinarith [show (μ / 2) * z ^ 2 = (μ / 2) * z₀ ^ 2 + (μ * z₀) * (z - z₀) +
    (μ / 2) * (z - z₀) ^ 2 by ring]

/-- Empirical `ℓ₂`-regularized binary logistic risk
`L(F) = n⁻¹ ∑_{i=1}^n (log(1 + exp(F_i)) - y_i F_i + (μ / 2) F_i²)` on `EmpiricalVec n`. -/
def empRegLogisticLoss (n : ℕ) (μ : ℝ) (y : Fin n → ℝ) (F : EmpiricalVec n) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, regLogisticLoss μ (y i) (F.ofFun i)

/-- Unfolding lemma for `empRegLogisticLoss`. -/
theorem empRegLogisticLoss_def (n : ℕ) (μ : ℝ) (y : Fin n → ℝ) (F : EmpiricalVec n) :
    empRegLogisticLoss n μ y F = (n : ℝ)⁻¹ * ∑ i : Fin n, regLogisticLoss μ (y i) (F.ofFun i) :=
  rfl

/-- Semi-strong self-concordance of `empRegLogisticLoss n μ y` with constant
`√n / (4 * μ ^ (3 / 2))`. -/
theorem isSemiStronglySelfConcordant_empRegLogisticLoss {n : ℕ} (hn : 0 < n) {μ : ℝ} (hμ : 0 < μ)
    (y : Fin n → ℝ) :
    IsSemiStronglySelfConcordant (empRegLogisticLoss n μ y)
      (Real.sqrt n * (1 / (4 * μ ^ (3 / 2 : ℝ)))) :=
  isSemiStronglySelfConcordant_empiricalRisk hn (fun i z ↦ regLogisticLoss μ (y i) z)
    (1 / (4 * μ ^ (3 / 2 : ℝ))) (fun i ↦ isSemiStronglySelfConcordant_regLogisticLoss hμ (y i))

private def empCoordCLM {n : ℕ} (i : Fin n) : EmpiricalVec n →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.ofFun i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (Real.sqrt n)
    (fun u ↦ by
      rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg n) (norm_nonneg u)),
        sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), norm_sq_eq]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Fin.elim0 i
      · rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
        exact Finset.single_le_sum (f := fun j : Fin n ↦ u.ofFun j ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

private def empBasisVec {n : ℕ} (i : Fin n) : EmpiricalVec n :=
  ⟨Pi.single (M := fun _ : Fin n ↦ ℝ) i 1⟩

private lemma empBasisVec_ofFun {n : ℕ} (i j : Fin n) :
    (empBasisVec i).ofFun j = if j = i then 1 else 0 := by
  simp [empBasisVec, Pi.single_apply]

private lemma empVec_eq_sum_basis {n : ℕ} (u : EmpiricalVec n) :
    u = ∑ i : Fin n, u.ofFun i • empBasisVec i := by
  ext j
  change (empCoordCLM j) u = (empCoordCLM j) (∑ i : Fin n, u.ofFun i • empBasisVec i)
  rw [map_sum]
  simp [empCoordCLM, empBasisVec_ofFun]

private lemma hasFDerivAt_comp_empCoordCLM {n : ℕ} (f : ℝ → ℝ) (i : Fin n)
    (F : EmpiricalVec n) (hf : HasDerivAt f (deriv f (F.ofFun i)) (F.ofFun i)) :
    HasFDerivAt (fun G : EmpiricalVec n ↦ f (G.ofFun i))
      ((deriv f (F.ofFun i)) • empCoordCLM i) F := by
  have heq : (deriv f (F.ofFun i)) • empCoordCLM i =
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv f (F.ofFun i))) ∘L empCoordCLM i := by
    ext v; simp [empCoordCLM, mul_comm]
  rw [heq]
  exact hf.hasFDerivAt.comp F (empCoordCLM i).hasFDerivAt

/-- Pointwise gradient witness for `empRegLogisticLoss n μ y`. -/
theorem hasGradientAt_empRegLogisticLoss (n : ℕ) (μ : ℝ) (y : Fin n → ℝ) (F : EmpiricalVec n) :
    HasGradientAt (empRegLogisticLoss n μ y)
      ⟨fun i ↦ deriv (regLogisticLoss μ (y i)) (F.ofFun i)⟩ F := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm :
      ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasFDerivAt (fun G : EmpiricalVec n ↦ regLogisticLoss μ (y i) (G.ofFun i))
          ((deriv (regLogisticLoss μ (y i)) (F.ofFun i)) • empCoordCLM i) F := fun i _ ↦
    hasFDerivAt_comp_empCoordCLM (regLogisticLoss μ (y i)) i F
      (by rw [deriv_regLogisticLoss]; exact hasDerivAt_regLogisticLoss μ (y i) (F.ofFun i))
  have hsum :
      HasFDerivAt (fun G : EmpiricalVec n ↦ ∑ i : Fin n, regLogisticLoss μ (y i) (G.ofFun i))
        (∑ i : Fin n, (deriv (regLogisticLoss μ (y i)) (F.ofFun i)) • empCoordCLM i) F := by
    have hfun : (fun G : EmpiricalVec n ↦ ∑ i : Fin n, regLogisticLoss μ (y i) (G.ofFun i)) =
        ∑ i : Fin n, fun G : EmpiricalVec n ↦ regLogisticLoss μ (y i) (G.ofFun i) := by
      ext G; simp only [Finset.sum_apply]
    rw [hfun]
    exact HasFDerivAt.sum hterm
  refine (hsum.const_smul (n : ℝ)⁻¹).congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, inner_eq, smul_apply, sum_apply,
    smul_eq_mul, empCoordCLM]
  rfl

/-- Explicit gradient `∇ (empRegLogisticLoss n μ y) F`. -/
theorem gradient_empRegLogisticLoss (n : ℕ) (μ : ℝ) (y : Fin n → ℝ) (F : EmpiricalVec n) :
    ∇ (empRegLogisticLoss n μ y) F = ⟨fun i ↦ deriv (regLogisticLoss μ (y i)) (F.ofFun i)⟩ :=
  (hasGradientAt_empRegLogisticLoss n μ y F).gradient

/-- Explicit Hessian operator `TauCeti.hessianOperator (empRegLogisticLoss n μ y) F`. -/
theorem hessianOperator_empRegLogisticLoss (n : ℕ) (μ : ℝ) (y : Fin n → ℝ) (F : EmpiricalVec n) :
    TauCeti.hessianOperator (empRegLogisticLoss n μ y) F =
      empDiagCLM (fun i ↦ deriv (deriv (regLogisticLoss μ (y i))) (F.ofFun i)) := by
  have hgrad_fun :
      ∇ (empRegLogisticLoss n μ y) =
        ∑ i : Fin n, fun G : EmpiricalVec n ↦
          deriv (regLogisticLoss μ (y i)) (G.ofFun i) • empBasisVec i := by
    ext G j
    rw [gradient_empRegLogisticLoss n μ y G]
    have hsum : (∑ i : Fin n, fun H : EmpiricalVec n ↦
        deriv (regLogisticLoss μ (y i)) (H.ofFun i) • empBasisVec i) G =
        ∑ i : Fin n, deriv (regLogisticLoss μ (y i)) (G.ofFun i) • empBasisVec i := by
      simp only [Finset.sum_apply]
    rw [hsum, ← empVec_eq_sum_basis ⟨fun i ↦ deriv (regLogisticLoss μ (y i)) (G.ofFun i)⟩]
  have hterm :
      ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasFDerivAt (fun G : EmpiricalVec n ↦ deriv (regLogisticLoss μ (y i)) (G.ofFun i) •
            empBasisVec i)
          ((deriv (deriv (regLogisticLoss μ (y i))) (F.ofFun i) • empCoordCLM i).smulRight
            (empBasisVec i)) F := fun i _ ↦
    (hasFDerivAt_comp_empCoordCLM (deriv (regLogisticLoss μ (y i))) i F
      (by rw [deriv_deriv_regLogisticLoss]
          exact hasDerivAt_deriv_regLogisticLoss μ (y i) (F.ofFun i))).smul_const (empBasisVec i)
  rw [← TauCeti.fderiv_gradient, hgrad_fun, (HasFDerivAt.sum hterm).fderiv]
  ext v j
  rw [empDiagCLM_apply_ofFun, sum_apply]
  change (empCoordCLM j) (∑ i : Fin n, _) = _
  rw [map_sum]
  simp [empCoordCLM, empBasisVec_ofFun]

/-- Global `μ`-strong convexity inequality for `empRegLogisticLoss n μ y`. -/
theorem empRegLogisticLoss_sub_ge (n : ℕ) (μ : ℝ) (y : Fin n → ℝ) (F F₀ : EmpiricalVec n) :
    empRegLogisticLoss n μ y F₀ + ⟪∇ (empRegLogisticLoss n μ y) F₀, F - F₀⟫_ℝ +
        (μ / 2) * ‖F - F₀‖ ^ 2 ≤
      empRegLogisticLoss n μ y F := by
  rw [empRegLogisticLoss_def, empRegLogisticLoss_def, gradient_empRegLogisticLoss, inner_eq,
    norm_sq_eq]
  dsimp only
  rw [show (μ / 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (F - F₀).ofFun i ^ 2) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (μ / 2) * (F.ofFun i - F₀.ofFun i) ^ 2 by
    rw [mul_left_comm (μ / 2) (n : ℝ)⁻¹ _, Finset.mul_sum]; rfl, ← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sub_ofFun]
  exact regLogisticLoss_sub_ge μ (y i) (F.ofFun i) (F₀.ofFun i)

private lemma gradient_eq_zero_of_isMinOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : E → ℝ} {x : E}
    (hMin : IsMinOn L Set.univ x) : ∇ L x = 0 := by
  have hf0 : fderiv ℝ L x = 0 := (hMin.isLocalMin Filter.univ_mem).fderiv_eq_zero
  have hdual := toDual_gradient (f := L) (x := x)
  rw [hf0] at hdual
  exact (InnerProductSpace.toDual ℝ E).injective (by simpa using hdual)

/-- Strong convexity around any global minimizer `Fstar` of `empRegLogisticLoss n μ y`. -/
theorem empRegLogisticLoss_stronglyConvex (n : ℕ) (μ : ℝ) (y : Fin n → ℝ) {Fstar : EmpiricalVec n}
    (hMin : IsMinOn (empRegLogisticLoss n μ y) Set.univ Fstar) (F : EmpiricalVec n) :
    (μ / 2) * ‖F - Fstar‖ ^ 2 ≤ empRegLogisticLoss n μ y F - empRegLogisticLoss n μ y Fstar := by
  have hsub := empRegLogisticLoss_sub_ge n μ y F Fstar
  rw [gradient_eq_zero_of_isMinOn hMin, inner_zero_left, add_zero] at hsub
  linarith

/-- `(1 / 4 + μ)`-smoothness of `empRegLogisticLoss n μ y`. -/
theorem empRegLogisticLoss_smooth (n : ℕ) (μ : ℝ) (y : Fin n → ℝ) (F v : EmpiricalVec n) :
    ⟪TauCeti.hessianOperator (empRegLogisticLoss n μ y) F v, v⟫_ℝ ≤ (1 / 4 + μ) * ‖v‖ ^ 2 := by
  rw [hessianOperator_empRegLogisticLoss]
  exact inner_empDiagCLM_le (fun i ↦ deriv_deriv_regLogisticLoss_le μ (y i) (F.ofFun i)) v

/-- Existence of a global minimizer `Fstar` for `empRegLogisticLoss n μ y` when `0 < μ`. -/
theorem exists_isMinOn_empRegLogisticLoss (n : ℕ) {μ : ℝ} (hμ : 0 < μ) (y : Fin n → ℝ) :
    ∃ Fstar : EmpiricalVec n, IsMinOn (empRegLogisticLoss n μ y) Set.univ Fstar := by
  let L := empRegLogisticLoss n μ y
  let R : ℝ := 2 * ‖∇ L 0‖ / μ + 1
  have hR_pos : 0 < R := by positivity
  let K : Set (EmpiricalVec n) := Metric.closedBall 0 R
  have hL_diff : Differentiable ℝ L :=
    fun F ↦ (hasGradientAt_empRegLogisticLoss n μ y F).differentiableAt
  obtain ⟨Fstar, _, hFstar_min⟩ := (isCompact_closedBall 0 R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hL_diff.continuous.continuousOn
  refine ⟨Fstar, fun F _ ↦ ?_⟩
  by_cases hFK : F ∈ K
  · exact hFstar_min hFK
  · have hF0_le : L Fstar ≤ L 0 := hFstar_min (Metric.mem_closedBall_self hR_pos.le)
    have hR_lt : R < ‖F‖ :=
      lt_of_not_ge fun hle ↦ hFK (by simpa [K, Metric.mem_closedBall, dist_zero_right] using hle)
    have hgrad_le : ‖∇ L 0‖ ≤ (μ / 2) * ‖F‖ := by
      linarith [(div_lt_iff₀ hμ).mp (lt_trans (lt_add_of_pos_right _ zero_lt_one) hR_lt)]
    have hsc := empRegLogisticLoss_sub_ge n μ y F 0
    change L 0 + ⟪∇ L 0, F - 0⟫_ℝ + (μ / 2) * ‖F - 0‖ ^ 2 ≤ L F at hsc
    rw [sub_zero] at hsc
    have hquad_ge : ‖∇ L 0‖ * ‖F‖ ≤ (μ / 2) * ‖F‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right hgrad_le (norm_nonneg F)).trans_eq (by ring)
    exact hF0_le.trans (by linarith [neg_le_of_abs_le (abs_real_inner_le_norm (∇ L 0) F)])

/-- Strong convexity from a uniform Hessian quadratic lower bound for any SSC loss. -/
theorem strongConvex_of_hessian_lower_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : E → ℝ} {cSsc μ : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc)
    (hμ : ∀ x v, μ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator L x v, v⟫_ℝ) (x y : E) :
    L x + ⟪∇ L x, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ L y := by
  let u : E := y - x
  let g : ℝ → ℝ := fun t ↦ L (x + t • u) - ((μ / 2) * ‖u‖ ^ 2) * t ^ 2
  have hγ : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ x + τ • u) u t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const u).const_add x
  have hg1 : ∀ t : ℝ, HasDerivAt g (⟪∇ L (x + t • u), u⟫_ℝ - (μ * ‖u‖ ^ 2) * t) t := by
    intro t
    have h1 : HasDerivAt (fun τ : ℝ ↦ L (x + τ • u)) ⟪∇ L (x + t • u), u⟫_ℝ t := by
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        (hL.hasGradientAt (x + t • u)).hasFDerivAt.comp_hasDerivAt t (hγ t)
    have h2 : HasDerivAt (fun τ : ℝ ↦ ((μ / 2) * ‖u‖ ^ 2) * τ ^ 2) ((μ * ‖u‖ ^ 2) * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul ((μ / 2) * ‖u‖ ^ 2) using 1; ring
    exact h1.sub h2
  have hg2 : ∀ t : ℝ, HasDerivAt (deriv g)
      (⟪TauCeti.hessianOperator L (x + t • u) u, u⟫_ℝ - μ * ‖u‖ ^ 2) t := by
    intro t
    rw [show deriv g = fun τ : ℝ ↦ ⟪∇ L (x + τ • u), u⟫_ℝ - (μ * ‖u‖ ^ 2) * τ
      from funext fun τ ↦ (hg1 τ).deriv]
    have hgrad_γ := (hL.contDiff.contDiffAt (x := x + t • u)).hasDerivAt_gradient_comp (hγ t)
    have h1 : HasDerivAt (fun τ : ℝ ↦ ⟪∇ L (x + τ • u), u⟫_ℝ)
        ⟪TauCeti.hessianOperator L (x + t • u) u, u⟫_ℝ t := by
      convert (innerSL ℝ u).hasFDerivAt.comp_hasDerivAt t hgrad_γ using 1
      · funext τ; dsimp only [Function.comp_def]; rw [innerSL_apply_apply, real_inner_comm]
      · rw [innerSL_apply_apply, real_inner_comm]
    exact h1.sub (by simpa using (hasDerivAt_id t).const_mul (μ * ‖u‖ ^ 2))
  have hg_conv : ConvexOn ℝ Set.univ g :=
    convexOn_univ_of_deriv2_nonneg (fun t ↦ (hg1 t).differentiableAt)
      (fun t ↦ (hg2 t).differentiableAt) fun t ↦ by
        change 0 ≤ deriv (deriv g) t; rw [(hg2 t).deriv]; exact sub_nonneg.mpr (hμ (x + t • u) u)
  have hsl := hg_conv.deriv_le_slope (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) zero_lt_one
    ((hg1 0).differentiableAt)
  rw [(hg1 0).deriv, slope_def_field] at hsl
  simp only [g, zero_smul, add_zero, mul_zero, sub_zero, one_smul, one_pow, mul_one, div_one]
    at hsl
  rw [show x + u = y from add_sub_cancel x y] at hsl; linarith

private lemma isStrictlyPositive_smul_one_hilbert {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S : ℝ} (hS : 0 < S) :
    IsStrictlyPositive (S • (1 : E →L[ℝ] E)) := by
  refine isStrictlyPositive_of_coercive ?_ hS fun v ↦ ?_
  · apply LinearMap.IsSymmetric.isSelfAdjoint
    intro u w; simp [real_inner_smul_left, real_inner_smul_right]
  · simp [real_inner_smul_left]

private lemma ringInverse_smul_one_hilbert {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : ℝ} (hS : S ≠ 0) :
    Ring.inverse (S • (1 : E →L[ℝ] E)) = S⁻¹ • (1 : E →L[ℝ] E) := by
  refine Ring.inverse_unit ⟨S • (1 : E →L[ℝ] E), S⁻¹ • (1 : E →L[ℝ] E), ?_, ?_⟩
  · rw [smul_mul_smul_comm, mul_inv_cancel₀ hS, one_smul, mul_one]
  · rw [smul_mul_smul_comm, inv_mul_cancel₀ hS, one_smul, mul_one]

private lemma bddBelow_and_sInf_range_of_isMinOn {α : Type*} {L : α → ℝ} {Fstar : α}
    (hMin : IsMinOn L Set.univ Fstar) :
    BddBelow (Set.range L) ∧ sInf (Set.range L) = L Fstar := by
  have hbdd : BddBelow (Set.range L) :=
    ⟨L Fstar, by rintro _ ⟨x, rfl⟩; exact hMin (Set.mem_univ x)⟩
  exact ⟨hbdd, le_antisymm (csInf_le hbdd ⟨Fstar, rfl⟩)
    (le_csInf ⟨L Fstar, ⟨Fstar, rfl⟩⟩ (by rintro _ ⟨x, rfl⟩; exact hMin (Set.mem_univ x)))⟩

/-- **General Hessian-dominance bridge**: any SSC loss `L` that is `μ`-strongly convex and
`S`-smooth with global minimizer `Fstar` satisfies `HasHessianDominance L F (2 * μ / S)` along
every sequence `F : ℕ → E`. -/
theorem hasHessianDominance_of_strongConvex_smooth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : E → ℝ} {cSsc μ S : ℝ} {Fstar : E}
    (hL : IsSemiStronglySelfConcordant L cSsc) (hμ₀ : 0 < μ)
    (hμ : ∀ x y, L x + ⟪∇ L x, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ L y)
    (hS₀ : 0 < S) (hS : ∀ x v, ⟪TauCeti.hessianOperator L x v, v⟫_ℝ ≤ S * ‖v‖ ^ 2)
    (hMin : IsMinOn L Set.univ Fstar) (F : ℕ → E) :
    HasHessianDominance L F (2 * μ / S) := by
  obtain ⟨hbdd, hsInf⟩ := bddBelow_and_sInf_range_of_isMinOn hMin
  refine ⟨by positivity, hbdd, fun k ↦ ?_⟩
  let x : E := F k; let Hx : E →L[ℝ] E := TauCeti.hessianOperator L x; let gx : E := ∇ L x
  have hHx : IsStrictlyPositive Hx := hL.isStrictlyPositive_hessian x
  have hsc := hμ x Fstar
  rw [show ⟪gx, Fstar - x⟫_ℝ = -⟪gx, x - Fstar⟫_ℝ by rw [← inner_neg_right, neg_sub],
    norm_sub_rev Fstar x] at hsc
  have hexpand :
      (μ / 2) * ‖(x - Fstar) - μ⁻¹ • gx‖ ^ 2 =
        (μ / 2) * ‖x - Fstar‖ ^ 2 - ⟪gx, x - Fstar⟫_ℝ + (1 / (2 * μ)) * ‖gx‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm gx (x - Fstar), norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hμ₀.ne']
  have hpl : L x - L Fstar ≤ (1 / (2 * μ)) * ‖gx‖ ^ 2 := by
    linarith [show 0 ≤ (μ / 2) * ‖(x - Fstar) - μ⁻¹ • gx‖ ^ 2 by positivity]
  let HS : E →L[ℝ] E := S • (1 : E →L[ℝ] E)
  have hle_op : ∀ v : E, ⟪Hx v, v⟫_ℝ ≤ ⟪HS v, v⟫_ℝ := fun v ↦ (hS x v).trans_eq (by
    dsimp only [HS]; rw [smul_apply, one_apply_eq_self, real_inner_smul_left,
      real_inner_self_eq_norm_sq])
  have hinv := loewner_inv_quadratic_le hHx (isStrictlyPositive_smul_one_hilbert hS₀) hle_op gx
  have hinv_HS : ⟪Ring.inverse HS gx, gx⟫_ℝ = S⁻¹ * ‖gx‖ ^ 2 := by
    dsimp only [HS]; rw [ringInverse_smul_one_hilbert hS₀.ne', smul_apply, one_apply_eq_self,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [hinv_HS, real_inner_comm gx (Ring.inverse Hx gx), ← hessianInner_def,
    ← hessianDualNorm_sq hHx gx] at hinv
  have hgrad_sq : ‖gx‖ ^ 2 ≤ S * hessianDualNorm Hx gx ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hinv hS₀.le
    rwa [← mul_assoc, mul_inv_cancel₀ hS₀.ne', one_mul] at hmul
  rw [hsInf, hessianNorm_exactNewtonStep hHx gx]
  refine (mul_le_mul_of_nonneg_left
    (hpl.trans (mul_le_mul_of_nonneg_left hgrad_sq (by positivity)))
    (by positivity : 0 ≤ 2 * μ / S)).trans_eq ?_
  field_simp [hμ₀.ne', hS₀.ne']

/-- Corollary of `hasHessianDominance_of_strongConvex_smooth` under two-sided Hessian bounds. -/
theorem hasHessianDominance_of_hessian_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : E → ℝ} {cSsc μ S : ℝ} {Fstar : E}
    (hL : IsSemiStronglySelfConcordant L cSsc) (hμ₀ : 0 < μ)
    (hμ : ∀ x v, μ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator L x v, v⟫_ℝ)
    (hS₀ : 0 < S) (hS : ∀ x v, ⟪TauCeti.hessianOperator L x v, v⟫_ℝ ≤ S * ‖v‖ ^ 2)
    (hMin : IsMinOn L Set.univ Fstar) (F : ℕ → E) :
    HasHessianDominance L F (2 * μ / S) :=
  hasHessianDominance_of_strongConvex_smooth hL hμ₀
    (strongConvex_of_hessian_lower_bound hL hμ) hS₀ hS hMin F

/-- Hessian dominance of `empRegLogisticLoss n μ y` with constant `2 * μ / (1 / 4 + μ)`. -/
theorem hasHessianDominance_empRegLogisticLoss {n : ℕ} (hn : 0 < n) {μ : ℝ} (hμ : 0 < μ)
    (y : Fin n → ℝ) {Fstar : EmpiricalVec n}
    (hMin : IsMinOn (empRegLogisticLoss n μ y) Set.univ Fstar) (F : ℕ → EmpiricalVec n) :
    HasHessianDominance (empRegLogisticLoss n μ y) F (2 * μ / (1 / 4 + μ)) :=
  hasHessianDominance_of_strongConvex_smooth
    (isSemiStronglySelfConcordant_empRegLogisticLoss hn hμ y) hμ
    (fun x z ↦ empRegLogisticLoss_sub_ge n μ y z x) (by positivity)
    (empRegLogisticLoss_smooth n μ y) hMin F

private lemma hessianNorm_eq_empMetricNorm {n : ℕ} (H : EmpiricalVec n →L[ℝ] EmpiricalVec n)
    (u : EmpiricalVec n) : hessianNorm H u = empMetricNorm H u := by
  rw [hessianNorm_def, hessianInner_def, empMetricNorm_def, empMetricInner_def]

/-- The `H`-orthogonal projection of `exactNewtonStep H g` onto a submodule `V` minimizes
`quadraticModel H g` over `V`. -/
theorem isMinOn_quadraticModel_empMetricProj {n : ℕ}
    {H : EmpiricalVec n →L[ℝ] EmpiricalVec n} (hH : IsStrictlyPositive H)
    (V : Submodule ℝ (EmpiricalVec n)) (g : EmpiricalVec n) :
    IsMinOn (quadraticModel H g) (V : Set (EmpiricalVec n))
      (empMetricProj H V (exactNewtonStep H g)) := by
  intro v hv
  change quadraticModel H g (empMetricProj H V (exactNewtonStep H g)) ≤ quadraticModel H g v
  rw [quadraticModel_eq_half_hessianNorm_sub hH g, quadraticModel_eq_half_hessianNorm_sub hH g,
    show empMetricProj H V (exactNewtonStep H g) - exactNewtonStep H g =
      -(exactNewtonStep H g - empMetricProj H V (exactNewtonStep H g)) by abel,
    show v - exactNewtonStep H g = -(exactNewtonStep H g - v) by abel,
    hessianNorm_neg, hessianNorm_neg, hessianNorm_eq_empMetricNorm, hessianNorm_eq_empMetricNorm,
    empMetricNorm_sub_sq_eq_proj_add hH V (exactNewtonStep H g) hv]
  linarith [sq_nonneg (empMetricNorm H (empMetricProj H V (exactNewtonStep H g) - v))]

/-- Existence of a depth-`J` decision-tree weak-Newton step minimizing `quadraticModel H g` over
`treeClass J X`. -/
theorem exists_isMinOn_quadraticModel_treeClass (n p J : ℕ)
    {H : EmpiricalVec n →L[ℝ] EmpiricalVec n} (hH : IsStrictlyPositive H)
    (X : Fin n → Fin p → ℝ) (g : EmpiricalVec n) :
    ∃ f ∈ treeClass J X, IsMinOn (quadraticModel H g) (treeClass J X) f := by
  let cand : TreeTemplate n p J → EmpiricalVec n :=
    fun B ↦ empMetricProj H (leafSubspace (B.toTree X) X) (exactNewtonStep H g)
  obtain ⟨BStar, _, hBStar⟩ := Finset.exists_min_image Finset.univ
    (fun B ↦ quadraticModel H g (cand B)) ⟨TreeTemplate.leaf, Finset.mem_univ _⟩
  refine ⟨cand BStar, ?_, fun v hv ↦ ?_⟩
  · rw [mem_treeClass_iff_exists_leafSubspace]
    exact ⟨BStar.toTree X, BStar.toTree_depth_le X, mem_empMetricProj hH _ _⟩
  · rw [mem_treeClass_iff_exists_leafSubspace] at hv
    rcases hv with ⟨T, hT, hvT⟩
    obtain ⟨B, hB⟩ := TreeTemplate.exists_template_leafSubspace_eq X T hT
    exact (hBStar B (Finset.mem_univ B)).trans
      (isMinOn_quadraticModel_empMetricProj hH (leafSubspace (B.toTree X) X) g (hB ▸ hvT))

/-- Existence of a `weak-AICN` iterate sequence for `empRegLogisticLoss n μ y` over `treeClass J X`
from any initial point `F₀`. -/
theorem exists_weakAICNSeq_treeClass {n : ℕ} (hn : 0 < n) {μ : ℝ} (hμ : 0 < μ) (y : Fin n → ℝ)
    (p J : ℕ) (X : Fin n → Fin p → ℝ) {cEst : ℝ}
    (hc : Real.sqrt n * (1 / (4 * μ ^ (3 / 2 : ℝ))) ≤ cEst) (η : ℝ) (F₀ : EmpiricalVec n) :
    ∃ F : ℕ → EmpiricalVec n,
      F 0 = F₀ ∧ IsWeakAICNSeq (empRegLogisticLoss n μ y) (treeClass J X) cEst η F := by
  let L := empRegLogisticLoss n μ y
  have hL := isSemiStronglySelfConcordant_empRegLogisticLoss hn hμ y
  have hex : ∀ x : EmpiricalVec n,
      ∃ f ∈ treeClass J X,
        IsMinOn (quadraticModel (TauCeti.hessianOperator L x) (∇ L x)) (treeClass J X) f :=
    fun x ↦ exists_isMinOn_quadraticModel_treeClass n p J (hL.isStrictlyPositive_hessian x) X
      (∇ L x)
  let chooseWN : EmpiricalVec n → EmpiricalVec n := fun x ↦ Classical.choose (hex x)
  let F : ℕ → EmpiricalVec n := Nat.rec F₀ fun _ x ↦
    x + η • (weakAICNAlpha cEst (hessianNorm (TauCeti.hessianOperator L x) (chooseWN x)) •
      chooseWN x)
  refine ⟨F, rfl, fun k ↦ ?_⟩
  let x := F k
  have hf_mem : chooseWN x ∈ treeClass J X := (Classical.choose_spec (hex x)).1
  have hf_min : IsMinOn (quadraticModel (TauCeti.hessianOperator L x) (∇ L x)) (treeClass J X)
      (chooseWN x) := (Classical.choose_spec (hex x)).2
  refine ⟨weakAICNAlpha cEst (hessianNorm (TauCeti.hessianOperator L x) (chooseWN x)) • chooseWN x,
    (isScalable_treeClass J X) _ hf_mem _, ?_, rfl⟩
  exact isMinOn_cubicModel_of_isMinOn_quadraticModel (hL.isStrictlyPositive_hessian x)
    (isScalable_treeClass J X) (∇ L x) (hL.pos.le.trans hc) hf_mem hf_min

/-- Bounded local radius for `empRegLogisticLoss n μ y` along any `weak-AICN` sequence on
`treeClass J X`. -/
theorem hasBoundedLocalRadius_empRegLogisticLoss {n : ℕ} (hn : 0 < n) {μ : ℝ} (hμ : 0 < μ)
    (y : Fin n → ℝ) (p J : ℕ) (X : Fin n → Fin p → ℝ) {cEst η : ℝ}
    (hc : Real.sqrt n * (1 / (4 * μ ^ (3 / 2 : ℝ))) ≤ cEst) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    {F : ℕ → EmpiricalVec n}
    (hSeq : IsWeakAICNSeq (empRegLogisticLoss n μ y) (treeClass J X) cEst η F)
    {Fstar : EmpiricalVec n} (hMin : IsMinOn (empRegLogisticLoss n μ y) Set.univ Fstar) :
    HasBoundedLocalRadius (empRegLogisticLoss n μ y) F Fstar
      (Real.sqrt (1 / 4 + μ) *
        Real.sqrt ((2 / μ) * (empRegLogisticLoss n μ y (F 0) - empRegLogisticLoss n μ y Fstar))) :=
  hasBoundedLocalRadius_of_smooth (isSemiStronglySelfConcordant_empRegLogisticLoss hn hμ y)
    (isScalable_treeClass J X) hc hη₀ hη₁ hSeq hμ
    (empRegLogisticLoss_stronglyConvex n μ y hMin) (by positivity)
    (empRegLogisticLoss_smooth n μ y)

/-- Global two-phase convergence rate of tree-boosting `weak-AICN` on `empRegLogisticLoss n μ y`.
-/
theorem empRegLogisticLoss_tree_global_rate {n : ℕ} (hn : 0 < n) {μ : ℝ} (hμ : 0 < μ)
    (y : Fin n → ℝ) (p J : ℕ) (X : Fin n → Fin p → ℝ) {cEst η : ℝ}
    (hc : Real.sqrt n * (1 / (4 * μ ^ (3 / 2 : ℝ))) ≤ cEst) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    {F : ℕ → EmpiricalVec n}
    (hSeq : IsWeakAICNSeq (empRegLogisticLoss n μ y) (treeClass J X) cEst η F)
    {Fstar : EmpiricalVec n} (hMin : IsMinOn (empRegLogisticLoss n μ y) Set.univ Fstar) :
    let L := empRegLogisticLoss n μ y
    let D := Real.sqrt (1 / 4 + μ) * Real.sqrt ((2 / μ) * (L (F 0) - L Fstar))
    (∀ k, 0 ≤ L (F k) - L Fstar ∧ L (F (k + 1)) - L Fstar ≤ L (F k) - L Fstar) ∧
    ∀ k₀ : ℕ, L (F k₀) - L Fstar ≤ cEst * D ^ 3 →
      (∀ j < k₀, cEst * D ^ 3 < L (F j) - L Fstar) →
      (L (F 0) - L Fstar ≤ cEst * D ^ 3 → k₀ = 0) ∧
      (1 < k₀ → 0 < D ∧ 0 < avgThetaSq L (treeClass J X) F 0 (k₀ - 1) ∧
        (k₀ : ℝ) < (3 / (2 * η * avgThetaSq L (treeClass J X) F 0 (k₀ - 1))) *
          Real.log ((L (F 0) - L Fstar) / (cEst * D ^ 3)) + 1) ∧
      (∀ k, 1 ≤ k → k < k₀ → L (F k) - L Fstar ≤ (L (F 0) - L Fstar) *
        Real.exp (-(2 / 3 : ℝ) * η * (k : ℝ) * avgThetaSq L (treeClass J X) F 0 k)) ∧
      (∀ k, k₀ < k → avgThetaSq L (treeClass J X) F k₀ k ^ 2 * (L (F k) - L Fstar) ≤
        9 * cEst * D ^ 3 / (η ^ 2 * ((k : ℝ) - (k₀ : ℝ)) ^ 2)) ∧
      (∀ k, k₀ < k → 0 < avgThetaSq L (treeClass J X) F k₀ k → L (F k) - L Fstar ≤
        9 * cEst * D ^ 3 /
          (η ^ 2 * avgThetaSq L (treeClass J X) F k₀ k ^ 2 * ((k : ℝ) - (k₀ : ℝ)) ^ 2)) :=
  thm_aicn_global_rate (isSemiStronglySelfConcordant_empRegLogisticLoss hn hμ y)
    (isScalable_treeClass J X) hc hη₀ hη₁ hSeq hMin
    (hasBoundedLocalRadius_empRegLogisticLoss hn hμ y p J X hc hη₀ hη₁ hSeq hMin)

/-- Local linear convergence rate of tree-boosting `weak-AICN` on `empRegLogisticLoss n μ y`. -/
theorem empRegLogisticLoss_tree_local_linear {n : ℕ} (hn : 0 < n) {μ : ℝ} (hμ : 0 < μ)
    (y : Fin n → ℝ) (p J : ℕ) (X : Fin n → Fin p → ℝ) {cEst η : ℝ}
    (hc : Real.sqrt n * (1 / (4 * μ ^ (3 / 2 : ℝ))) ≤ cEst) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    {F : ℕ → EmpiricalVec n}
    (hSeq : IsWeakAICNSeq (empRegLogisticLoss n μ y) (treeClass J X) cEst η F)
    {Fstar : EmpiricalVec n} (hMin : IsMinOn (empRegLogisticLoss n μ y) Set.univ Fstar)
    {k : ℕ} (hk : 1 ≤ k)
    (hloc : ∀ t < k,
      hessianDualNorm (TauCeti.hessianOperator (empRegLogisticLoss n μ y) (F t))
          (∇ (empRegLogisticLoss n μ y) (F t)) ≤
        weakCosineAngle (TauCeti.hessianOperator (empRegLogisticLoss n μ y) (F t))
          (treeClass J X) (∇ (empRegLogisticLoss n μ y) (F t)) / (6 * cEst)) :
    let L := empRegLogisticLoss n μ y
    let D := Real.sqrt (1 / 4 + μ) * Real.sqrt ((2 / μ) * (L (F 0) - L Fstar))
    L (F k) - L Fstar ≤ hessianDualNorm (TauCeti.hessianOperator L (F k)) (∇ L (F k)) * D ∧
    hessianDualNorm (TauCeti.hessianOperator L (F k)) (∇ L (F k)) * D ≤
      hessianDualNorm (TauCeti.hessianOperator L (F 0)) (∇ L (F 0)) * D *
        Real.exp (-(k : ℝ) * ((1 / (k : ℝ)) * ∑ t ∈ Finset.range k, (1 / 4 : ℝ) * η *
          weakAICNAlpha cEst (maxDirectionalImprovement (TauCeti.hessianOperator L (F t))
            (treeClass J X) (∇ L (F t))) *
          weakCosineAngle (TauCeti.hessianOperator L (F t)) (treeClass J X) (∇ L (F t)) ^ 2)) :=
  thm_local_linear (isSemiStronglySelfConcordant_empRegLogisticLoss hn hμ y)
    (isScalable_treeClass J X) hc hη₀ hη₁ hSeq
    (hasBoundedLocalRadius_empRegLogisticLoss hn hμ y p J X hc hη₀ hη₁ hSeq hMin) hk hloc

/-- Global linear convergence rate of tree-boosting `weak-AICN` on `empRegLogisticLoss n μ y`. -/
theorem empRegLogisticLoss_tree_hessDominatedLinear {n : ℕ} (hn : 0 < n) {μ : ℝ} (hμ : 0 < μ)
    (y : Fin n → ℝ) (p J : ℕ) (X : Fin n → Fin p → ℝ) {cEst η : ℝ}
    (hc : Real.sqrt n * (1 / (4 * μ ^ (3 / 2 : ℝ))) ≤ cEst) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    {F : ℕ → EmpiricalVec n}
    (hSeq : IsWeakAICNSeq (empRegLogisticLoss n μ y) (treeClass J X) cEst η F)
    {Fstar : EmpiricalVec n} (hMin : IsMinOn (empRegLogisticLoss n μ y) Set.univ Fstar) (k : ℕ) :
    let L := empRegLogisticLoss n μ y
    L (F (k + 1)) - sInf (Set.range L) ≤
      (1 - (2 * μ / (1 / 4 + μ)) * η *
        weakCosineAngle (TauCeti.hessianOperator L (F k)) (treeClass J X) (∇ L (F k)) ^ 2 *
        (1 - η / 2) * weakAICNAlpha cEst (maxDirectionalImprovement
          (TauCeti.hessianOperator L (F k)) (treeClass J X) (∇ L (F k)))) *
        (L (F k) - sInf (Set.range L)) :=
  thm_hessDominatedLinear (isSemiStronglySelfConcordant_empRegLogisticLoss hn hμ y)
    (isScalable_treeClass J X) hc hη₀ hη₁ hSeq
    (hasHessianDominance_empRegLogisticLoss hn hμ y hMin F) k

/-- Two-point 1D sample configuration `x₀ = 0, x₁ = 1`. -/
def sample2 : Fin 2 → Fin 1 → ℝ := fun i _ ↦ (i : ℝ)

/-- Unfolding lemma for `sample2`. -/
theorem sample2_def (i : Fin 2) (j : Fin 1) : sample2 i j = (i : ℝ) := rfl

/-- Binary labels `y₀ = 1, y₁ = 0`. -/
def labels2 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0

/-- Unfolding lemma for `labels2`. -/
theorem labels2_def (i : Fin 2) : labels2 i = if i = 0 then 1 else 0 := rfl

/-- Pairwise distinctness of the first coordinates of `sample2`. -/
theorem injective_sample2 :
    Function.Injective (fun i : Fin 2 ↦ sample2 i ⟨0, Nat.zero_lt_one⟩) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [sample2_def] at hij ⊢

/-- On `sample2`, the depth-1 dyadic tree leaf subspace spans all of `EmpiricalVec 2`. -/
theorem leafSubspace_dyadicTree_sample2_eq_top :
    leafSubspace (dyadicTree Nat.zero_lt_one sample2 1) sample2 = ⊤ :=
  leafSubspace_dyadicTree_eq_top Nat.zero_lt_one injective_sample2 (by norm_num : 2 ≤ 2 ^ 1)

/-- On `sample2`, depth-1 decision trees represent every vector in `EmpiricalVec 2`. -/
theorem treeClass_one_sample2_eq_univ : treeClass 1 sample2 = Set.univ := by
  ext v
  simp only [Set.mem_univ, iff_true]
  rw [mem_treeClass_iff_exists_leafSubspace]
  refine ⟨dyadicTree Nat.zero_lt_one sample2 1, dyadicTree_depth_le Nat.zero_lt_one sample2 1, ?_⟩
  rw [leafSubspace_dyadicTree_sample2_eq_top]
  exact Submodule.mem_top

/-- Nonzero initial gradient of `empRegLogisticLoss 2 1 labels2` at `0`. -/
theorem grad_empRegLogisticLoss_sample2_zero_ne_zero :
    ∇ (empRegLogisticLoss 2 1 labels2) 0 ≠ 0 := by
  intro h0
  have hc := congrArg (fun u : EmpiricalVec 2 ↦ u.ofFun 0) h0
  rw [gradient_empRegLogisticLoss, zero_ofFun] at hc
  dsimp only at hc
  rw [zero_ofFun, deriv_regLogisticLoss, labels2_def] at hc
  simp only [↓reduceIte, Real.exp_zero, mul_zero, add_zero] at hc
  norm_num at hc

/-- Exact unit initial weak cosine angle at `0` for `empRegLogisticLoss 2 1 labels2` over
`treeClass 1 sample2`. -/
theorem weakCosineAngle_empRegLogisticLoss_sample2_zero :
    weakCosineAngle (TauCeti.hessianOperator (empRegLogisticLoss 2 1 labels2) 0)
      (treeClass 1 sample2) (∇ (empRegLogisticLoss 2 1 labels2) 0) = 1 := by
  have hL := isSemiStronglySelfConcordant_empRegLogisticLoss (by norm_num : 0 < 2)
    zero_lt_one labels2
  rw [treeClass_one_sample2_eq_univ]
  exact weakCosineAngle_univ (hL.isStrictlyPositive_hessian 0)
    grad_empRegLogisticLoss_sample2_zero_ne_zero

/-- Non-degeneracy witness for `n = 2`, `p = 1`, `μ = 1`, `J = 1`: the global minimizer `Fstar`
is nonzero, the initial optimality gap `L 0 - L Fstar` is strictly positive, and the first
`weak-AICN` step achieves strictly positive objective decrease `L 0 - L (F 1) > 0`. -/
theorem empRegLogisticLoss_sample2_witness {Fstar : EmpiricalVec 2}
    (hMin : IsMinOn (empRegLogisticLoss 2 1 labels2) Set.univ Fstar)
    {cEst η : ℝ} (hc : Real.sqrt 2 * (1 / (4 * (1 : ℝ) ^ (3 / 2 : ℝ))) ≤ cEst)
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) {F : ℕ → EmpiricalVec 2} (hF0 : F 0 = 0)
    (hSeq : IsWeakAICNSeq (empRegLogisticLoss 2 1 labels2) (treeClass 1 sample2) cEst η F) :
    Fstar ≠ 0 ∧
      0 < empRegLogisticLoss 2 1 labels2 0 - empRegLogisticLoss 2 1 labels2 Fstar ∧
      0 < empRegLogisticLoss 2 1 labels2 0 - empRegLogisticLoss 2 1 labels2 (F 1) := by
  let L := empRegLogisticLoss 2 1 labels2
  have hFstar_ne : Fstar ≠ 0 := by
    rintro rfl
    exact grad_empRegLogisticLoss_sample2_zero_ne_zero (gradient_eq_zero_of_isMinOn hMin)
  have hgap_pos : 0 < L 0 - L Fstar := by
    have hnorm_pos : 0 < ‖(0 : EmpiricalVec 2) - Fstar‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hFstar_ne.symm)
    exact (by positivity : 0 < ((1 : ℝ) / 2) * ‖(0 : EmpiricalVec 2) - Fstar‖ ^ 2).trans_le
      (empRegLogisticLoss_stronglyConvex 2 1 labels2 hMin 0)
  have hlin := empRegLogisticLoss_tree_hessDominatedLinear (by norm_num : 0 < 2) zero_lt_one
    labels2 1 1 sample2 hc hη₀ hη₁ hSeq hMin 0
  dsimp only at hlin
  rw [(bddBelow_and_sInf_range_of_isMinOn hMin).2, hF0,
    weakCosineAngle_empRegLogisticLoss_sample2_zero] at hlin
  have hL_ssc := isSemiStronglySelfConcordant_empRegLogisticLoss (by norm_num : 0 < 2)
    zero_lt_one labels2
  have hα_pos : 0 < weakAICNAlpha cEst
      (maxDirectionalImprovement (TauCeti.hessianOperator L 0) (treeClass 1 sample2) (∇ L 0)) :=
    weakAICNAlpha_pos (hL_ssc.pos.trans_le hc).le
      (maxDirectionalImprovement_nonneg (hL_ssc.isStrictlyPositive_hessian 0)
        (isScalable_treeClass 1 sample2) (∇ L 0))
  let ρ₀ := (2 * (1 : ℝ) / (1 / 4 + 1)) * η * 1 ^ 2 * (1 - η / 2) *
    weakAICNAlpha cEst
      (maxDirectionalImprovement (TauCeti.hessianOperator L 0) (treeClass 1 sample2) (∇ L 0))
  have hρ_pos : 0 < ρ₀ := by
    have hhalf : 0 < 1 - η / 2 := by linarith
    dsimp only [ρ₀]; positivity
  have hlt : (1 - ρ₀) * (L 0 - L Fstar) < L 0 - L Fstar := by
    simpa using mul_lt_mul_of_pos_right (by linarith : 1 - ρ₀ < 1) hgap_pos
  exact ⟨hFstar_ne, hgap_pos, by linarith [hlin.trans_lt hlt]⟩

end RegLogisticAndTreeBoosting

section NonDiagQuadratic2D

/-- Underlying linear map `(v₀, v₁) ↦ (2 v₀ + v₁, v₀ + 2 v₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
def nonDiagLinear2D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![2 * v.ofLp 0 + v.ofLp 1, v.ofLp 0 + 2 * v.ofLp 1]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp <;> ring

/-- Symmetric `2 × 2` operator with matrix `[[2, 1], [1, 2]]` (eigenvalues `1` and `3`) on
`EuclideanSpace ℝ (Fin 2)`. -/
def nonDiagOp2D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous nonDiagLinear2D 3 fun v ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg v)),
      mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    change (2 * v.ofLp 0 + v.ofLp 1) ^ 2 + (v.ofLp 0 + 2 * v.ofLp 1) ^ 2 ≤
      3 ^ 2 * (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2)
    nlinarith [sq_nonneg (v.ofLp 0 - v.ofLp 1)]

/-- Coordinate evaluation of `nonDiagOp2D` at index `0`. -/
@[simp] theorem nonDiagOp2D_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    (nonDiagOp2D v).ofLp 0 = 2 * v.ofLp 0 + v.ofLp 1 := rfl

/-- Coordinate evaluation of `nonDiagOp2D` at index `1`. -/
@[simp] theorem nonDiagOp2D_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    (nonDiagOp2D v).ofLp 1 = v.ofLp 0 + 2 * v.ofLp 1 := rfl

private lemma nonDiagOp2D_ofLp (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (nonDiagOp2D v).ofLp i =
      if i = 0 then 2 * v.ofLp 0 + v.ofLp 1 else v.ofLp 0 + 2 * v.ofLp 1 := by
  fin_cases i <;> rfl

/-- Standard first basis vector `b = (1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
def vecB2D : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

/-- Unfolding lemma for `vecB2D`. -/
theorem vecB2D_def : vecB2D = EuclideanSpace.single 0 1 := rfl

/-- Quadratic objective `L_quad(x) = (1 / 2) ⟪x, nonDiagOp2D x⟫ - ⟪b, x⟫` on
`EuclideanSpace ℝ (Fin 2)`. -/
def nonDiagQuadLoss (b x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, nonDiagOp2D x⟫_ℝ - ⟪b, x⟫_ℝ

/-- Unfolding lemma for `nonDiagQuadLoss`. -/
theorem nonDiagQuadLoss_def (b x : EuclideanSpace ℝ (Fin 2)) :
    nonDiagQuadLoss b x = (1 / 2 : ℝ) * ⟪x, nonDiagOp2D x⟫_ℝ - ⟪b, x⟫_ℝ := rfl

private lemma inner_nonDiagOp2D (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪nonDiagOp2D u, v⟫_ℝ =
      (2 * u.ofLp 0 + u.ofLp 1) * v.ofLp 0 + (u.ofLp 0 + 2 * u.ofLp 1) * v.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, nonDiagOp2D_apply_zero, nonDiagOp2D_apply_one]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Self-adjointness of `nonDiagOp2D`. -/
theorem isSelfAdjoint_nonDiagOp2D : IsSelfAdjoint nonDiagOp2D :=
  LinearMap.IsSymmetric.isSelfAdjoint fun u v ↦ by
    change ⟪nonDiagOp2D u, v⟫_ℝ = ⟪u, nonDiagOp2D v⟫_ℝ
    rw [inner_nonDiagOp2D, real_inner_comm, inner_nonDiagOp2D]; ring

/-- Coercivity lower bound `1 * ‖v‖² ≤ ⟪nonDiagOp2D v, v⟫`. -/
theorem one_mul_norm_sq_le_nonDiagOp2D (v : EuclideanSpace ℝ (Fin 2)) :
    1 * ‖v‖ ^ 2 ≤ ⟪nonDiagOp2D v, v⟫_ℝ := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, inner_nonDiagOp2D]
  nlinarith [sq_nonneg (v.ofLp 0 + v.ofLp 1)]

/-- Smoothness upper bound `⟪nonDiagOp2D v, v⟫ ≤ 3 * ‖v‖²`. -/
theorem nonDiagOp2D_inner_le_three_mul_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪nonDiagOp2D v, v⟫_ℝ ≤ 3 * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, inner_nonDiagOp2D]
  nlinarith [sq_nonneg (v.ofLp 0 - v.ofLp 1)]

/-- Strict positivity of `nonDiagOp2D`. -/
theorem isStrictlyPositive_nonDiagOp2D : IsStrictlyPositive nonDiagOp2D :=
  isStrictlyPositive_of_coercive isSelfAdjoint_nonDiagOp2D zero_lt_one
    one_mul_norm_sq_le_nonDiagOp2D

/-- Pointwise gradient witness for `nonDiagQuadLoss b`. -/
theorem hasGradientAt_nonDiagQuadLoss (b x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (nonDiagQuadLoss b) (nonDiagOp2D x - b) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hquad_raw := (hasFDerivAt_id x).inner ℝ nonDiagOp2D.hasFDerivAt
  have hquad :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ⟪y, nonDiagOp2D y⟫_ℝ)
        (innerSL ℝ (nonDiagOp2D x)) x := by
    refine (hquad_raw.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    rw [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul, id_eq]
    dsimp only
    have hsym : ⟪x, nonDiagOp2D v⟫_ℝ = ⟪nonDiagOp2D x, v⟫_ℝ :=
      (isSelfAdjoint_nonDiagOp2D.isSymmetric x v).symm
    rw [hsym, real_inner_comm v (nonDiagOp2D x)]; ring
  refine (hquad.sub (innerSL ℝ b).hasFDerivAt).congr_fderiv ?_
  ext v
  rw [sub_apply, toDual_apply_apply, innerSL_apply_apply, innerSL_apply_apply, inner_sub_left]

/-- Explicit gradient `∇ (nonDiagQuadLoss b) x = nonDiagOp2D x - b`. -/
theorem gradient_nonDiagQuadLoss (b x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (nonDiagQuadLoss b) x = nonDiagOp2D x - b :=
  (hasGradientAt_nonDiagQuadLoss b x).gradient

/-- Explicit constant Hessian operator
`TauCeti.hessianOperator (nonDiagQuadLoss b) x = nonDiagOp2D`. -/
theorem hessianOperator_nonDiagQuadLoss (b x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.hessianOperator (nonDiagQuadLoss b) x = nonDiagOp2D := by
  have hgrad_fun : ∇ (nonDiagQuadLoss b) = fun y ↦ nonDiagOp2D y - b :=
    funext (gradient_nonDiagQuadLoss b)
  rw [← TauCeti.fderiv_gradient, hgrad_fun]
  exact (nonDiagOp2D.hasFDerivAt.sub_const b).fderiv

private lemma inner_nonDiagOp2D_nonneg (z : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ ⟪z, nonDiagOp2D z⟫_ℝ := by
  rw [real_inner_comm]
  exact (one_mul_norm_sq_le_nonDiagOp2D z).trans' (by positivity)

/-- Semi-strong self-concordance of `nonDiagQuadLoss b` for every `cSsc > 0`. -/
theorem isSemiStronglySelfConcordant_nonDiagQuadLoss (b : EuclideanSpace ℝ (Fin 2)) {cSsc : ℝ}
    (hc : 0 < cSsc) : IsSemiStronglySelfConcordant (nonDiagQuadLoss b) cSsc := by
  have hconv : ConvexOn ℝ Set.univ (nonDiagQuadLoss b) := by
    refine ⟨convex_univ, fun x _ y _ a c ha hc' hac ↦ ?_⟩
    have hc_eq : c = 1 - a := by linarith
    subst hc_eq
    simp only [smul_eq_mul, nonDiagQuadLoss_def]
    have hsym : ⟪x, nonDiagOp2D y⟫_ℝ = ⟪y, nonDiagOp2D x⟫_ℝ := by
      rw [real_inner_comm]; exact isSelfAdjoint_nonDiagOp2D.isSymmetric y x
    have hquad_nonneg : 0 ≤ (1 / 2 : ℝ) * (a * (1 - a)) * ⟪x - y, nonDiagOp2D (x - y)⟫_ℝ :=
      mul_nonneg (by positivity) (inner_nonDiagOp2D_nonneg (x - y))
    have hquad_id :
        a * ((1 / 2 : ℝ) * ⟪x, nonDiagOp2D x⟫_ℝ) +
            (1 - a) * ((1 / 2 : ℝ) * ⟪y, nonDiagOp2D y⟫_ℝ) -
          (1 / 2 : ℝ) * ⟪a • x + (1 - a) • y, nonDiagOp2D (a • x + (1 - a) • y)⟫_ℝ =
        (1 / 2 : ℝ) * (a * (1 - a)) * ⟪x - y, nonDiagOp2D (x - y)⟫_ℝ := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, map_sub, inner_sub_left, inner_sub_right, hsym]
      ring
    have hlin_eq : a * ⟪b, x⟫_ℝ + (1 - a) * ⟪b, y⟫_ℝ = ⟪b, a • x + (1 - a) • y⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith
  refine ⟨hc, hconv, fun x ↦ (hasGradientAt_nonDiagQuadLoss b x).differentiableAt,
    fun x ↦ by
      have hgrad_fun : ∇ (nonDiagQuadLoss b) = fun y ↦ nonDiagOp2D y - b :=
        funext (gradient_nonDiagQuadLoss b)
      rw [hgrad_fun]
      exact (nonDiagOp2D.hasFDerivAt.sub_const b).differentiableAt,
    fun x ↦ by rw [hessianOperator_nonDiagQuadLoss]; exact isStrictlyPositive_nonDiagOp2D,
    fun F f ↦ ?_⟩
  rw [hessianOperator_nonDiagQuadLoss, hessianOperator_nonDiagQuadLoss, sub_self, affOpNorm_zero]
  exact mul_nonneg hc.le (hessianNorm_nonneg _ _)

/-- Global minimizer `Ring.inverse nonDiagOp2D b` for `nonDiagQuadLoss b`. -/
theorem isMinOn_nonDiagQuadLoss (b : EuclideanSpace ℝ (Fin 2)) :
    IsMinOn (nonDiagQuadLoss b) Set.univ (Ring.inverse nonDiagOp2D b) := by
  let xStar := Ring.inverse nonDiagOp2D b
  have hxStar : nonDiagOp2D xStar = b := H_inverse_apply isStrictlyPositive_nonDiagOp2D b
  intro x _
  change nonDiagQuadLoss b xStar ≤ nonDiagQuadLoss b x
  rw [nonDiagQuadLoss_def, nonDiagQuadLoss_def]
  have hsym : ⟪xStar, nonDiagOp2D x⟫_ℝ = ⟪x, nonDiagOp2D xStar⟫_ℝ := by
    rw [real_inner_comm]; exact isSelfAdjoint_nonDiagOp2D.isSymmetric x xStar
  have hid :
      (1 / 2 : ℝ) * ⟪x, nonDiagOp2D x⟫_ℝ - ⟪b, x⟫_ℝ -
        ((1 / 2 : ℝ) * ⟪xStar, nonDiagOp2D xStar⟫_ℝ - ⟪b, xStar⟫_ℝ) =
      (1 / 2 : ℝ) * ⟪x - xStar, nonDiagOp2D (x - xStar)⟫_ℝ := by
    rw [show ⟪b, x⟫_ℝ = ⟪x, nonDiagOp2D xStar⟫_ℝ by rw [← hxStar, real_inner_comm],
      show ⟪b, xStar⟫_ℝ = ⟪xStar, nonDiagOp2D xStar⟫_ℝ by rw [← hxStar, real_inner_comm]]
    simp only [map_sub, inner_sub_left, inner_sub_right, hsym]
    ring
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ⟪x - xStar, nonDiagOp2D (x - xStar)⟫_ℝ :=
    mul_nonneg (by positivity) (inner_nonDiagOp2D_nonneg (x - xStar))
  linarith

/-- Hessian dominance of `nonDiagQuadLoss b` with constant `2 / 3`. -/
theorem hasHessianDominance_nonDiagQuadLoss (b : EuclideanSpace ℝ (Fin 2))
    (F : ℕ → EuclideanSpace ℝ (Fin 2)) :
    HasHessianDominance (nonDiagQuadLoss b) F (2 / 3) := by
  have hdom := hasHessianDominance_of_hessian_bounds
    (isSemiStronglySelfConcordant_nonDiagQuadLoss b zero_lt_one) zero_lt_one
    (fun x v ↦ by rw [hessianOperator_nonDiagQuadLoss]; exact one_mul_norm_sq_le_nonDiagOp2D v)
    (by norm_num : (0 : ℝ) < 3)
    (fun x v ↦ by
      rw [hessianOperator_nonDiagQuadLoss]; exact nonDiagOp2D_inner_le_three_mul_norm_sq v)
    (isMinOn_nonDiagQuadLoss b) F
  simpa only [mul_one] using hdom

/-- Exact Newton step at `x₀ = 0` for `nonDiagQuadLoss vecB2D` equals `(2 / 3, -1 / 3)`. -/
theorem exactNewtonStep_nonDiagOp2D_neg_vecB2D :
    exactNewtonStep nonDiagOp2D (-vecB2D) = WithLp.toLp 2 ![2 / 3, -1 / 3] := by
  let xN : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / 3, -1 / 3]
  have hAxN : nonDiagOp2D xN = vecB2D := by
    ext i
    rw [nonDiagOp2D_ofLp, vecB2D_def]
    fin_cases i <;> simp [xN] <;> norm_num
  rw [exactNewtonStep_def, map_neg, neg_neg, ← hAxN,
    inverse_H_apply isStrictlyPositive_nonDiagOp2D xN]

private lemma inner_nonDiagOp2D_single (i : Fin 2) :
    ⟪nonDiagOp2D (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ = 2 := by
  rw [EuclideanSpace.inner_single_right, nonDiagOp2D_ofLp]; fin_cases i <;> simp

/-- Coordinate `0` maximizes `|(-vecB2D)_i| / √(H_{ii})` for `nonDiagOp2D`. -/
theorem isMaxOn_coord_abs_nonDiagOp2D_neg_vecB2D :
    IsMaxOn (fun i : Fin 2 ↦
      |(-vecB2D).ofLp i| / Real.sqrt ⟪nonDiagOp2D (EuclideanSpace.single i 1),
        EuclideanSpace.single i 1⟫_ℝ) Set.univ 0 := by
  intro i _
  change |(-vecB2D).ofLp i| / Real.sqrt ⟪nonDiagOp2D (EuclideanSpace.single i 1),
      EuclideanSpace.single i 1⟫_ℝ ≤
    |(-vecB2D).ofLp 0| / Real.sqrt ⟪nonDiagOp2D (EuclideanSpace.single 0 1),
      EuclideanSpace.single 0 1⟫_ℝ
  rw [inner_nonDiagOp2D_single i, inner_nonDiagOp2D_single 0, vecB2D_def]
  fin_cases i <;> simp

/-- Newton Coordinate Descent step `coordNewtonStep nonDiagOp2D (-vecB2D) 0` minimizes
`quadraticModel nonDiagOp2D (-vecB2D)` over `coordWeakLearners 2`. -/
theorem isMinOn_quadraticModel_coordNewtonStep_nonDiagOp2D :
    IsMinOn (quadraticModel nonDiagOp2D (-vecB2D)) (coordWeakLearners 2)
      (coordNewtonStep nonDiagOp2D (-vecB2D) 0) :=
  isMinOn_quadraticModel_coordNewtonStep isStrictlyPositive_nonDiagOp2D (-vecB2D)
    isMaxOn_coord_abs_nonDiagOp2D_neg_vecB2D

/-- Explicit evaluation `coordNewtonStep nonDiagOp2D (-vecB2D) 0 = (1 / 2, 0)`. -/
theorem coordNewtonStep_nonDiagOp2D_neg_vecB2D :
    coordNewtonStep nonDiagOp2D (-vecB2D) 0 = WithLp.toLp 2 ![1 / 2, 0] := by
  rw [coordNewtonStep_def, inner_nonDiagOp2D_single 0]
  ext i
  fin_cases i <;> simp [vecB2D_def]

/-- Exact Hessian cosine angle `Θ(nonDiagOp2D, coordWeakLearners 2, -vecB2D) = √3 / 2`. -/
theorem weakCosineAngle_nonDiagOp2D_coordWeakLearners :
    weakCosineAngle nonDiagOp2D (coordWeakLearners 2) (-vecB2D) = Real.sqrt 3 / 2 := by
  have hA := isStrictlyPositive_nonDiagOp2D
  have hδ : maxDirectionalImprovement nonDiagOp2D (coordWeakLearners 2) (-vecB2D) =
      1 / Real.sqrt 2 := by
    rw [maxDirectionalImprovement_coordWeakLearners (by norm_num : 0 < 2) hA (-vecB2D)]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · rw [inner_nonDiagOp2D_single, vecB2D_def]
      fin_cases i <;> simp
    · have h0 := Finset.le_sup' (fun i : Fin 2 ↦
        |(-vecB2D).ofLp i| / Real.sqrt ⟪nonDiagOp2D (EuclideanSpace.single i 1),
          EuclideanSpace.single i 1⟫_ℝ) (Finset.mem_univ (0 : Fin 2))
      refine h0.trans_eq' ?_
      rw [inner_nonDiagOp2D_single 0, vecB2D_def]; simp
  have hdual : hessianDualNorm nonDiagOp2D (-vecB2D) = Real.sqrt (2 / 3) := by
    rw [← hessianNorm_exactNewtonStep hA (-vecB2D), exactNewtonStep_nonDiagOp2D_neg_vecB2D,
      hessianNorm_def, hessianInner_def, real_inner_comm, inner_nonDiagOp2D]
    congr 1
    change (2 * (2 / 3 : ℝ) + (-1 / 3)) * (2 / 3) + ((2 / 3) + 2 * (-1 / 3)) * (-1 / 3) = 2 / 3
    norm_num
  rw [weakCosineAngle_def, ite_eq_right (by rw [hdual]; positivity), hδ, hdual]
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
    rw [div_pow, div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num)

/-- Exact Hessian cosine angle between `exactNewtonStep nonDiagOp2D (-vecB2D)` and
`coordNewtonStep nonDiagOp2D (-vecB2D) 0` equals `√3 / 2`. -/
theorem cosineAngle_nonDiagOp2D_coordNewtonStep :
    cosineAngle nonDiagOp2D (exactNewtonStep nonDiagOp2D (-vecB2D))
      (coordNewtonStep nonDiagOp2D (-vecB2D) 0) = Real.sqrt 3 / 2 := by
  rw [cosineAngle_eq_weakCosineAngle_of_isMinOn_quadraticModel isStrictlyPositive_nonDiagOp2D
    (isScalable_coordWeakLearners 2) (-vecB2D) (coordNewtonStep_mem_coordWeakLearners _ _ 0)
    isMinOn_quadraticModel_coordNewtonStep_nonDiagOp2D]
  exact weakCosineAngle_nonDiagOp2D_coordWeakLearners

/-- On `nonDiagOp2D` (`d = 2, μ = 1, L = 3`), the Newton Coordinate Descent cosine angle `√3 / 2`
strictly exceeds the Rayleigh condition-number lower bound `1 / √(2 * (3 / 1)) = 1 / √6`. -/
theorem cond_bound_lt_weakCosineAngle_nonDiagOp2D :
    1 / Real.sqrt ((2 : ℝ) * (3 / 1)) <
      weakCosineAngle nonDiagOp2D (coordWeakLearners 2) (-vecB2D) := by
  rw [weakCosineAngle_nonDiagOp2D_coordWeakLearners]
  exact (sq_lt_sq₀ (by positivity) (by positivity)).mp (by
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num)

end NonDiagQuadratic2D

section NonIdMetricAndDyadicBenchmark

/-- Non-identity diagonal strictly positive operator `H₄` with weights `(1, 2, 3, 4)` on
`EmpiricalVec 4`. -/
def nonIdDiagOp4 : EmpiricalVec 4 →L[ℝ] EmpiricalVec 4 :=
  empDiagCLM (fun i : Fin 4 ↦ (i : ℝ) + 1)

/-- Unfolding lemma for `nonIdDiagOp4`. -/
theorem nonIdDiagOp4_def : nonIdDiagOp4 = empDiagCLM (fun i : Fin 4 ↦ (i : ℝ) + 1) := rfl

/-- Coordinate evaluation of `nonIdDiagOp4 u`. -/
@[simp] theorem nonIdDiagOp4_apply_ofFun (u : EmpiricalVec 4) (i : Fin 4) :
    (nonIdDiagOp4 u).ofFun i = ((i : ℝ) + 1) * u.ofFun i := rfl

/-- Strict positivity of `nonIdDiagOp4`. -/
theorem isStrictlyPositive_nonIdDiagOp4 : IsStrictlyPositive nonIdDiagOp4 :=
  isStrictlyPositive_empDiagCLM zero_lt_one (fun i ↦ by simp)

/-- `nonIdDiagOp4` is strictly distinct from the identity operator on `EmpiricalVec 4`. -/
theorem nonIdDiagOp4_ne_one : nonIdDiagOp4 ≠ (1 : EmpiricalVec 4 →L[ℝ] EmpiricalVec 4) := by
  intro h1
  have hc := congrArg (fun T : EmpiricalVec 4 →L[ℝ] EmpiricalVec 4 ↦ (T ⟨fun _ ↦ 1⟩).ofFun 1) h1
  simp only [nonIdDiagOp4_apply_ofFun, one_apply_eq_self, Fin.val_one, Nat.cast_one, mul_one] at hc
  norm_num at hc

/-- Concrete non-identity metric model on `n = 4, p = 2` with deterministic metric operator
`A(ω₀) = nonIdDiagOp4` and i.i.d. `Uniform([0, 1]²)` samples `X`. -/
def nonIdMetricModel : MetricModel 4 2 (by norm_num) where
  Ω₀ := Fin 4 → Fin 2 → ℝ
  P₀ := Measure.pi fun _ : Fin 4 ↦ Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1
  X := id
  measurable_X := measurable_id
  ae_injective_X := by
    let μ := Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1
    exact ae_injective_first_coord_uniformBox (by norm_num : 0 < 2)
      (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id)
      (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩)
  A := fun _ ↦ nonIdDiagOp4
  measurable_A := measurable_const
  ae_isStrictlyPositive_A := Filter.Eventually.of_forall fun _ ↦ isStrictlyPositive_nonIdDiagOp4

/-- Distributional proxy CDF identity for `nonIdMetricModel`. -/
theorem nonIdMetricModel_measureReal_proxyTreeCosine_le (J : ℕ) (t : ℝ) :
    (nonIdMetricModel.prob (by norm_num : 0 < 4)).real
        {ω | nonIdMetricModel.proxyTreeCosine J ω ≤ t} =
      ∫ ω₀, (uniformMetricSphereMeasure (nonIdMetricModel.A ω₀)).real
        {u | empiricalTreeCosine J (nonIdMetricModel.X ω₀) u (nonIdMetricModel.A ω₀) ≤ t}
        ∂nonIdMetricModel.P₀ :=
  nonIdMetricModel.measureReal_proxyTreeCosine_le (by norm_num : 0 < 4) J t

/-- Existence of a `Beta(1, 1)` random variable stochastically minorizing
`nonIdMetricModel.proxyTreeCosine 1 ^ 2`. -/
theorem nonIdMetricModel_exists_hasLaw_beta_le_proxyTreeCosine_sq :
    ∃ Z : nonIdMetricModel.Ω₀ × EmpiricalVec 4 → ℝ,
      HasLaw Z (betaMeasure ((2 : ℝ) ^ 1 / 2) (((4 : ℝ) - (2 : ℝ) ^ 1) / 2))
        (nonIdMetricModel.prob (by norm_num : 0 < 4)) ∧
      ∀ᵐ ω ∂nonIdMetricModel.prob (by norm_num : 0 < 4),
        Z ω ≤ nonIdMetricModel.proxyTreeCosine 1 ω ^ 2 :=
  nonIdMetricModel.exists_hasLaw_beta_le_proxyTreeCosine_sq (by norm_num : 0 < 4)
    (by norm_num : 2 ^ 1 < 4)

/-- Dyadic expectation lower bound `1 / 2 ≤ 𝔼[(Θ^{prox, Q}_{4,2,1})²]` for `nonIdMetricModel`. -/
theorem nonIdMetricModel_le_integral_proxyTreeCosine_sq :
    (1 / 2 : ℝ) ≤
      ∫ ω, nonIdMetricModel.proxyTreeCosine 1 ω ^ 2
        ∂nonIdMetricModel.prob (by norm_num : 0 < 4) :=
  (by norm_num : (1 / 2 : ℝ) ≤ min ((2 : ℝ) ^ 1) ((4 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)).trans
    (nonIdMetricModel.le_integral_proxyTreeCosine_sq (by norm_num : 2 ≤ 4) 1)

/-- Gamma-ratio first-moment proxy cosine lower bound at `J = 1` for `nonIdMetricModel`. -/
theorem nonIdMetricModel_gamma_ratio_le_integral_proxyTreeCosine :
    (Real.Gamma (((2 : ℝ) ^ 1 + 1) / 2) * Real.Gamma ((4 : ℝ) / 2)) /
        (Real.Gamma ((2 : ℝ) ^ 1 / 2) * Real.Gamma (((4 : ℝ) + 1) / 2)) ≤
      ∫ ω, nonIdMetricModel.proxyTreeCosine 1 ω ∂nonIdMetricModel.prob (by norm_num : 0 < 4) :=
  nonIdMetricModel.gamma_ratio_le_integral_proxyTreeCosine (by norm_num : 2 ≤ 4)
    (by norm_num : 2 ^ 1 < 4)

/-- Exact unit second moment `𝔼[(Θ^{prox, Q}_{4,2,2})²] = 1` in the over-parameterized regime
`4 ≤ 2²`. -/
theorem nonIdMetricModel_integral_proxyTreeCosine_sq_eq_one_of_le_two_pow :
    ∫ ω, nonIdMetricModel.proxyTreeCosine 2 ω ^ 2
      ∂nonIdMetricModel.prob (by norm_num : 0 < 4) = 1 :=
  nonIdMetricModel.integral_proxyTreeCosine_sq_eq_one_of_le_two_pow (by norm_num : 0 < 4)
    (by norm_num : 4 ≤ 2 ^ 2)

/-- Four-sample configuration `((0, 0), (1/4, 1), (3/4, 0), (1, 1))` in `ℝ²`. -/
def sample4 : Fin 4 → Fin 2 → ℝ := ![![0, 0], ![1 / 4, 1], ![3 / 4, 0], ![1, 1]]

/-- Unfolding lemma for `sample4`. -/
theorem sample4_def : sample4 = ![![0, 0], ![1 / 4, 1], ![3 / 4, 0], ![1, 1]] := rfl

/-- Target empirical vector `t = (1, 3, 2, 6)` in `EmpiricalVec 4`. -/
def target4 : EmpiricalVec 4 := ⟨![1, 3, 2, 6]⟩

/-- Unfolding lemma for `target4`. -/
theorem target4_def : target4 = ⟨![1, 3, 2, 6]⟩ := rfl

/-- Depth-1 axis-aligned decision tree splitting coordinate `0` at threshold `1 / 2`. -/
def splitTree1 : AxisAlignedTree 2 := .split ⟨0, Nat.zero_lt_two⟩ (1 / 2) (.leaf 0) (.leaf 0)

/-- Unfolding lemma for `splitTree1`. -/
theorem splitTree1_def :
    splitTree1 = .split ⟨0, Nat.zero_lt_two⟩ (1 / 2) (.leaf 0) (.leaf 0) := rfl

/-- Pairwise distinctness of the first coordinates of `sample4`. -/
theorem injective_sample4 :
    Function.Injective (fun i : Fin 4 ↦ sample4 i ⟨0, Nat.zero_lt_two⟩) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [sample4_def] at hij ⊢ <;> norm_num at hij

private lemma strictMono_sample4_first :
    StrictMono (fun i : Fin 4 ↦ sample4 i ⟨0, Nat.zero_lt_two⟩) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [sample4_def] at hij ⊢ <;> norm_num

private lemma sort_sample4_apply (k : Fin 4) :
    Tuple.sort (fun i : Fin 4 ↦ sample4 i ⟨0, Nat.zero_lt_two⟩) k = k := by
  let f : Fin 4 → ℝ := fun i ↦ sample4 i ⟨0, Nat.zero_lt_two⟩
  let σ : Equiv.Perm (Fin 4) := Tuple.sort f
  have hσ_mono : StrictMono σ := fun a b hab ↦
    lt_of_le_of_ne (strictMono_sample4_first.le_iff_le.mp (Tuple.monotone_sort f hab.le))
      (σ.injective.ne hab.ne)
  have hle_self : ∀ j : Fin 4, j ≤ σ j := by
    intro ⟨m, hm⟩
    induction m with
    | zero => exact Fin.zero_le _
    | succ m ih =>
        have hlt : σ ⟨m, by omega⟩ < σ ⟨m + 1, hm⟩ :=
          hσ_mono (Nat.lt_succ_self m : (⟨m, by omega⟩ : Fin 4) < ⟨m + 1, hm⟩)
        have h1 : m ≤ (σ ⟨m, by omega⟩).1 := ih (by omega)
        have h2 : (σ ⟨m, by omega⟩).1 < (σ ⟨m + 1, hm⟩).1 := hlt
        change m + 1 ≤ (σ ⟨m + 1, hm⟩).1; omega
  have hsum : ∑ j : Fin 4, (σ j).1 = ∑ j : Fin 4, j.1 := by
    simpa using Equiv.sum_comp σ (fun j : Fin 4 ↦ j.1)
  have heq_val : ∀ j : Fin 4, (σ j).1 = j.1 := by
    by_contra hne; push Not at hne; obtain ⟨j₀, hj₀⟩ := hne
    have hsum_lt : ∑ j : Fin 4, j.1 < ∑ j : Fin 4, (σ j).1 :=
      Finset.sum_lt_sum (f := fun j : Fin 4 ↦ j.1) (fun j _ ↦ hle_self j)
        ⟨j₀, Finset.mem_univ j₀, lt_of_le_of_ne (hle_self j₀) hj₀.symm⟩
    omega
  exact Fin.ext (heq_val k)

/-- Explicit computation `dyadicTree Nat.zero_lt_two sample4 1 = splitTree1`. -/
theorem dyadicTree_sample4_eq : dyadicTree Nat.zero_lt_two sample4 1 = splitTree1 := by
  change dyadicTreeAux Nat.zero_lt_two 1 4 _ = splitTree1
  rw [dyadicTreeAux_succ]
  simp only [Nat.reduceLeDiff, ↓reduceDIte, dyadicTreeAux_zero, sort_sample4_apply]
  rw [splitTree1_def]; congr 1
  change ((1 / 4 : ℝ) + (3 / 4 : ℝ)) / 2 = 1 / 2; norm_num

private lemma leafPath_dyadicTree_sample4_eq_iff (k i : Fin 4) :
    (dyadicTree Nat.zero_lt_two sample4 1).leafPath (sample4 k) =
      (dyadicTree Nat.zero_lt_two sample4 1).leafPath (sample4 i) ↔
    ((k = 0 ∨ k = 1) ∧ (i = 0 ∨ i = 1)) ∨ ((k = 2 ∨ k = 3) ∧ (i = 2 ∨ i = 3)) := by
  rw [dyadicTree_sample4_eq, splitTree1_def]
  fin_cases k <;> fin_cases i <;>
    simp [sample4_def, AxisAlignedTree.leafPath_split] <;> norm_num

private lemma dyadicFit_nonIdDiagOp4_sample4_apply (i : Fin 4) :
    (dyadicFit Nat.zero_lt_two nonIdDiagOp4 sample4 target4 1).ofFun i =
      (∑ k : Fin 4, if ((k = 0 ∨ k = 1) ∧ (i = 0 ∨ i = 1)) ∨
          ((k = 2 ∨ k = 3) ∧ (i = 2 ∨ i = 3)) then ((k : ℝ) + 1) * target4.ofFun k else 0) /
      (∑ k : Fin 4, if ((k = 0 ∨ k = 1) ∧ (i = 0 ∨ i = 1)) ∨
          ((k = 2 ∨ k = 3) ∧ (i = 2 ∨ i = 3)) then ((k : ℝ) + 1) else 0) := by
  rw [dyadicFit_eq_weighted_avg_of_diag Nat.zero_lt_two isStrictlyPositive_nonIdDiagOp4
    (a := fun k : Fin 4 ↦ (k : ℝ) + 1) (fun k ↦ by positivity)
    (fun u k ↦ nonIdDiagOp4_apply_ofFun u k) sample4 target4 1 i]
  simp only [Finset.sum_filter, leafPath_dyadicTree_sample4_eq_iff]

private lemma dyadicFit_nonIdDiagOp4_sample4_of_left {i : Fin 4} (hi : i = 0 ∨ i = 1) :
    (dyadicFit Nat.zero_lt_two nonIdDiagOp4 sample4 target4 1).ofFun i = 7 / 3 := by
  rw [dyadicFit_nonIdDiagOp4_sample4_apply i, Fin.sum_univ_four, Fin.sum_univ_four]
  rcases hi with rfl | rfl <;> (simp [target4_def]; norm_num)

private lemma dyadicFit_nonIdDiagOp4_sample4_of_right {i : Fin 4} (hi : i = 2 ∨ i = 3) :
    (dyadicFit Nat.zero_lt_two nonIdDiagOp4 sample4 target4 1).ofFun i = 30 / 7 := by
  rw [dyadicFit_nonIdDiagOp4_sample4_apply i, Fin.sum_univ_four, Fin.sum_univ_four]
  rcases hi with rfl | rfl <;> (simp [target4_def]; norm_num)

/-- Left-leaf weighted average `(1 * 1 + 2 * 3) / (1 + 2) = 7 / 3` at sample `0`. -/
theorem dyadicFit_nonIdDiagOp4_sample4_left_zero :
    (dyadicFit Nat.zero_lt_two nonIdDiagOp4 sample4 target4 1).ofFun 0 = 7 / 3 :=
  dyadicFit_nonIdDiagOp4_sample4_of_left (Or.inl rfl)

/-- Left-leaf weighted average `(1 * 1 + 2 * 3) / (1 + 2) = 7 / 3` at sample `1`. -/
theorem dyadicFit_nonIdDiagOp4_sample4_left_one :
    (dyadicFit Nat.zero_lt_two nonIdDiagOp4 sample4 target4 1).ofFun 1 = 7 / 3 :=
  dyadicFit_nonIdDiagOp4_sample4_of_left (Or.inr rfl)

/-- Right-leaf weighted average `(3 * 2 + 4 * 6) / (3 + 4) = 30 / 7` at sample `2`. -/
theorem dyadicFit_nonIdDiagOp4_sample4_right_two :
    (dyadicFit Nat.zero_lt_two nonIdDiagOp4 sample4 target4 1).ofFun 2 = 30 / 7 :=
  dyadicFit_nonIdDiagOp4_sample4_of_right (Or.inl rfl)

/-- Right-leaf weighted average `(3 * 2 + 4 * 6) / (3 + 4) = 30 / 7` at sample `3`. -/
theorem dyadicFit_nonIdDiagOp4_sample4_right_three :
    (dyadicFit Nat.zero_lt_two nonIdDiagOp4 sample4 target4 1).ofFun 3 = 30 / 7 :=
  dyadicFit_nonIdDiagOp4_sample4_of_right (Or.inr rfl)

end NonIdMetricAndDyadicBenchmark

section GaussianSignalPlusNoise

/-- Nonzero tree-aligned signal `t = (1, 1, 2, 2)` in `leafSubspace splitTree1 sample4`. -/
def sig4 : EmpiricalVec 4 := ⟨![1, 1, 2, 2]⟩

/-- Unfolding lemma for `sig4`. -/
theorem sig4_def : sig4 = ⟨![1, 1, 2, 2]⟩ := rfl

/-- Nonzeroness of `sig4`. -/
theorem sig4_ne_zero : sig4 ≠ 0 := by
  intro h0; have hc := congrArg (fun u : EmpiricalVec 4 ↦ u.ofFun 0) h0; simp [sig4_def] at hc

/-- Membership of `sig4` in `leafSubspace splitTree1 sample4`. -/
theorem sig4_mem_leafSubspace : sig4 ∈ leafSubspace splitTree1 sample4 := by
  rw [mem_leafSubspace]; intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [splitTree1_def, sample4_def, sig4_def, AxisAlignedTree.leafPath_split] at hij ⊢ <;>
    norm_num at hij

/-- Exact dimension `finrank ℝ (leafSubspace splitTree1 sample4) = 2 ^ 1`. -/
theorem finrank_leafSubspace_splitTree1 :
    Module.finrank ℝ (leafSubspace splitTree1 sample4) = 2 ^ 1 := by
  rw [← dyadicTree_sample4_eq, finrank_leafSubspace_dyadicTree Nat.zero_lt_two injective_sample4 1]
  norm_num

/-- Canonical `nonIdDiagOp4`-orthonormal basis of `EmpiricalVec 4`. -/
def stdFrame4 : Fin 4 → EmpiricalVec 4 :=
  fun i ↦ (nonIdDiagOp4 ^ (-(1 / 2 : ℝ))) ((toEuclidean 4).symm (EuclideanSpace.single i 1))

/-- Unfolding lemma for `stdFrame4`. -/
theorem stdFrame4_def (i : Fin 4) :
    stdFrame4 i =
      (nonIdDiagOp4 ^ (-(1 / 2 : ℝ))) ((toEuclidean 4).symm (EuclideanSpace.single i 1)) := rfl

/-- Orthonormality of `stdFrame4` with respect to `nonIdDiagOp4`. -/
theorem isEmpOrthonormal_stdFrame4 : IsEmpOrthonormal nonIdDiagOp4 stdFrame4 :=
  isEmpOrthonormal_std isStrictlyPositive_nonIdDiagOp4

/-- Product Gaussian probability measure on `Fin 4 → ℝ` with component variance `σ²`. -/
def gaussianProdMeasure4 (σ : ℝ) : Measure (Fin 4 → ℝ) :=
  Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩

/-- Unfolding lemma for `gaussianProdMeasure4`. -/
theorem gaussianProdMeasure4_def (σ : ℝ) :
    gaussianProdMeasure4 σ = Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ :=
  rfl

/-- Product Gaussian measure `gaussianProdMeasure4 σ` is a probability measure. -/
instance instIsProbabilityMeasureGaussianProdMeasure4 (σ : ℝ) :
    IsProbabilityMeasure (gaussianProdMeasure4 σ) :=
  @Measure.pi.instIsProbabilityMeasure (Fin 4) (fun _ ↦ ℝ) inferInstance
    (fun _ ↦ inferInstance) (fun _ ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)
    (fun _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)

/-- Independence of the coordinate random variables `ω ↦ ω i` under `gaussianProdMeasure4 σ`. -/
theorem iIndepFun_coord_gaussianProdMeasure4 (σ : ℝ) :
    iIndepFun (fun (i : Fin 4) (ω : Fin 4 → ℝ) ↦ ω i) (gaussianProdMeasure4 σ) := by
  rw [gaussianProdMeasure4_def]
  exact @iIndepFun_pi (Fin 4) inferInstance (fun _ ↦ ℝ) (fun _ ↦ inferInstance)
    (fun _ ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)
    (fun _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)
    (fun _ ↦ ℝ) (fun _ ↦ inferInstance) (fun _ ↦ id) (fun _ ↦ aemeasurable_id)

/-- Marginal Gaussian law `𝒩(0, σ²)` of each coordinate `ω ↦ ω i` under `gaussianProdMeasure4 σ`.
-/
theorem hasLaw_coord_gaussianProdMeasure4 (σ : ℝ) (i : Fin 4) :
    HasLaw (fun ω : Fin 4 → ℝ ↦ ω i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)
      (gaussianProdMeasure4 σ) := by
  rw [gaussianProdMeasure4_def]
  exact ⟨(measurable_pi_apply i).aemeasurable,
    (@measurePreserving_eval (Fin 4) (fun _ ↦ ℝ) inferInstance (fun _ ↦ inferInstance)
      (fun _ ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)
      (fun _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)
      i).map_eq⟩

/-- Concrete instantiation of `alternative_tree_angle_bound` on `gaussianProdMeasure4 σ`,
establishing chi-squared decomposition, projection independence, and the expected squared cosine
lower bound `𝔼[Θ₁(sample4; sig4 + ε | nonIdDiagOp4)²] ≥ 1 / 2`. -/
theorem instantiation_alternative_tree_angle_bound {σ : ℝ} (hσ : 0 < σ) :
    let P := gaussianProdMeasure4 σ
    let ε : (Fin 4 → ℝ) → EmpiricalVec 4 := fun ω ↦ ∑ i : Fin 4, ω i • stdFrame4 i
    let ε_V : (Fin 4 → ℝ) → EmpiricalVec 4 :=
      fun ω ↦ empMetricProj nonIdDiagOp4 (leafSubspace splitTree1 sample4) (ε ω)
    let ε_perp : (Fin 4 → ℝ) → EmpiricalVec 4 := fun ω ↦ ε ω - ε_V ω
    let A : (Fin 4 → ℝ) → ℝ := fun ω ↦ empMetricNorm nonIdDiagOp4 (ε_V ω) ^ 2
    let B : (Fin 4 → ℝ) → ℝ := fun ω ↦ empMetricNorm nonIdDiagOp4 (ε_perp ω) ^ 2
    let fN : (Fin 4 → ℝ) → EmpiricalVec 4 := fun ω ↦ sig4 + ε ω
    HasLaw (fun ω ↦ (σ ^ 2)⁻¹ * A ω) (TauCeti.Probability.chiSquaredMeasure ((2 : ℝ) ^ 1)) P ∧
    HasLaw (fun ω ↦ (σ ^ 2)⁻¹ * B ω)
      (TauCeti.Probability.chiSquaredMeasure ((4 : ℝ) - (2 : ℝ) ^ 1)) P ∧
    IndepFun ε_V ε_perp P ∧
    (1 / 2 : ℝ) ≤ ∫ ω, empiricalTreeCosine 1 sample4 (fN ω) nonIdDiagOp4 ^ 2 ∂P := by
  dsimp only
  rcases alternative_tree_angle_bound (by norm_num : 2 ^ 1 < 4) sample4
    isStrictlyPositive_nonIdDiagOp4 splitTree1 (by simp [splitTree1_def])
    finrank_leafSubspace_splitTree1 sig4_mem_leafSubspace hσ isEmpOrthonormal_stdFrame4
    (iIndepFun_coord_gaussianProdMeasure4 σ) (hasLaw_coord_gaussianProdMeasure4 σ) with
    ⟨hA, hB, hind, h1, h2, h3⟩
  have hhalf : (2 : ℝ) ^ 1 / (4 : ℝ) = 1 / 2 := by norm_num
  exact ⟨hA, hB, hind, by linarith⟩

/-- Concrete null-signal specialization of `alternative_tree_angle_zero_signal` on
`gaussianProdMeasure4 σ`. -/
theorem instantiation_alternative_tree_angle_zero_signal {σ : ℝ} (hσ : 0 < σ) :
    let P := gaussianProdMeasure4 σ
    let ε : (Fin 4 → ℝ) → EmpiricalVec 4 := fun ω ↦ ∑ i : Fin 4, ω i • stdFrame4 i
    let ε_V : (Fin 4 → ℝ) → EmpiricalVec 4 :=
      fun ω ↦ empMetricProj nonIdDiagOp4 (leafSubspace splitTree1 sample4) (ε ω)
    let ε_perp : (Fin 4 → ℝ) → EmpiricalVec 4 := fun ω ↦ ε ω - ε_V ω
    let A : (Fin 4 → ℝ) → ℝ := fun ω ↦ empMetricNorm nonIdDiagOp4 (ε_V ω) ^ 2
    let B : (Fin 4 → ℝ) → ℝ := fun ω ↦ empMetricNorm nonIdDiagOp4 (ε_perp ω) ^ 2
    let Z : (Fin 4 → ℝ) → ℝ := fun ω ↦ A ω / (A ω + B ω)
    HasLaw Z (betaMeasure ((2 : ℝ) ^ 1 / 2) (((4 : ℝ) - (2 : ℝ) ^ 1) / 2)) P ∧
      ∀ ω : Fin 4 → ℝ, Z ω ≤ empiricalTreeCosine 1 sample4 (ε ω) nonIdDiagOp4 ^ 2 :=
  alternative_tree_angle_zero_signal (by norm_num : 2 ^ 1 < 4) sample4
    isStrictlyPositive_nonIdDiagOp4 splitTree1 (by simp [splitTree1_def])
    finrank_leafSubspace_splitTree1 hσ isEmpOrthonormal_stdFrame4
    (iIndepFun_coord_gaussianProdMeasure4 σ) (hasLaw_coord_gaussianProdMeasure4 σ)

end GaussianSignalPlusNoise

end Papers.arxiv_2610_33516

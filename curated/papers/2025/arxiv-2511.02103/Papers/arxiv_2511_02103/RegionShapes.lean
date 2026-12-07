module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boyu Pang, Kostas Margellos, "Efficient
   Quantification of Time-Series Prediction Error: Optimal Selection Conformal Prediction",
   arXiv:2511.02103, https://arxiv.org/abs/2511.02103. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2511_02103.Defs
public import Papers.arxiv_2511_02103.EllipsoidNorm

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Conformal Region Shapes, Step-Wise Efficiency Metrics, and Test-Set Evaluation

This module formalizes under standard Lean axioms the norm-ball conformal region shapes,
step-wise diameter and Lebesgue volume efficiency functionals, one-dimensional volume-to-width
equivalence, and test-set empirical coverage and volume evaluation metrics (including the expected
test-coverage lower bound from marginal validity) in Boyu Pang and Kostas Margellos, *"Efficient
Quantification of Time-Series Prediction Error: Optimal Selection Conformal Prediction"*
(`arXiv:2511.02103`):

1. **Norm-ball and ellipsoid region shapes**:
   Closed-ball characterizations and Lebesgue volume formulas in $\ell_2$ (`EuclideanSpace`),
   $\ell_1$ (`PiLp 1`), $\ell_\infty$ (`Fin d → ℝ` hyper-rectangles), and Mahalanobis ellipsoids
   (`EllipsoidVec S`).
2. **Step-wise diameter and Lebesgue volume efficiency metrics**:
   Total step-wise diameter `sumStepDiameters` and total step-wise Lebesgue volume
   `sumStepVolumes`, equivalence of `IsMoreEfficient sumStepDiameters` on closed norm balls with
   strict comparison of `averageRadius`, and the one-dimensional identity equating total Lebesgue
   volume and total width (`sumStepVolumes_dim_one_eq_two_mul_sum` and
   `sumStepVolumes_dim_one_eq_sumStepDiameters`).
3. **Test-set empirical coverage and volume metrics**:
   Empirical coverage `empiricalTestCoverage` and average volume `empiricalTestVolume` over finite
   test splits, together with `integral_empiricalTestCoverage` and
   `le_integral_empiricalTestCoverage` linking marginal coverage $(1 - \varepsilon)$ to expected
   empirical test coverage.

## Main declarations

* `Papers.arxiv_2511_02103.mem_closedBall_l2_iff`, `Papers.arxiv_2511_02103.closedBall_l2_eq`
* `Papers.arxiv_2511_02103.mem_closedBall_l1_iff`, `Papers.arxiv_2511_02103.closedBall_l1_eq`
* `Papers.arxiv_2511_02103.closedBall_linf_eq_pi_Icc`
* `Papers.arxiv_2511_02103.volume_real_closedBall_linf`
* `Papers.arxiv_2511_02103.volume_real_closedBall_l2_dim_two`
* `Papers.arxiv_2511_02103.volume_real_closedBall_l2_dim_three`
* `Papers.arxiv_2511_02103.closedBall_ellipsoidNorm_eq_image`
* `Papers.arxiv_2511_02103.sumStepDiameters`
* `Papers.arxiv_2511_02103.isMoreEfficient_sumStepDiameters_closedBall_iff`
* `Papers.arxiv_2511_02103.sumStepVolumes`
* `Papers.arxiv_2511_02103.sumStepVolumes_dim_one_eq_two_mul_sum`
* `Papers.arxiv_2511_02103.sumStepVolumes_dim_one_eq_sumStepDiameters`
* `Papers.arxiv_2511_02103.empiricalTestCoverage`
* `Papers.arxiv_2511_02103.integral_empiricalTestCoverage`
* `Papers.arxiv_2511_02103.le_integral_empiricalTestCoverage`
* `Papers.arxiv_2511_02103.empiricalTestVolume`

## Source correspondence

* Efficiency comparison (`\label{efficiency}`, Section II-B):
  `sumStepDiameters`, `isMoreEfficient_sumStepDiameters_closedBall_iff`, `sumStepVolumes`.
* Norm-ball shapes of conformal prediction regions (Section III-B):
  `mem_closedBall_l2_iff`, `closedBall_l2_eq`, `mem_closedBall_l1_iff`, `closedBall_l1_eq`,
  `closedBall_linf_eq_pi_Icc`, `closedBall_ellipsoidNorm_eq_image`.
* Test-set empirical coverage and volume metrics (Appendix D-A, equations (13)–(14)):
  `empiricalTestCoverage`, `integral_empiricalTestCoverage`, `le_integral_empiricalTestCoverage`,
  `empiricalTestVolume`.
* One-dimensional equivalence of total Lebesgue volume and total width (Appendix D-B):
  `volume_real_closedBall_dim_one`, `diam_closedBall_dim_one`,
  `sumStepVolumes_dim_one_eq_two_mul_sum`, `sumStepVolumes_dim_one_eq_sumStepDiameters`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_02103

open MeasureTheory
open scoped ENNReal

/-! ### 1. Norm-Ball and Ellipsoid Region Shapes ($\ell_2$, $\ell_1$, $\ell_\infty$, Ellipsoid) -/

section NormBallShapes

/-- Membership in a closed Euclidean $\ell_2$ ball in `EuclideanSpace ℝ (Fin d)` of nonnegative
radius `r` is equivalent to the sum-of-squares bound $\sum_{j=0}^{d-1} (x_j - c_j)^2 \le r^2$. -/
theorem mem_closedBall_l2_iff {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    x ∈ Metric.closedBall c r ↔ ∑ j : Fin d, (x j - c j) ^ 2 ≤ r ^ 2 := by
  rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
  have hsum : (∑ j : Fin d, ‖(x - c) j‖ ^ 2) = ∑ j : Fin d, (x j - c j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hsum, Real.sqrt_le_left hr]

/-- Set characterization of closed $\ell_2$ Euclidean balls in `EuclideanSpace ℝ (Fin d)`. -/
theorem closedBall_l2_eq {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall c r =
      {x : EuclideanSpace ℝ (Fin d) | ∑ j : Fin d, (x j - c j) ^ 2 ≤ r ^ 2} :=
  Set.ext fun x ↦ mem_closedBall_l2_iff c x hr

/-- Membership in a closed $\ell_1$ ball (cross-polytope) in `PiLp 1 (fun _ : Fin d ↦ ℝ)` is
equivalent to $\sum_{j=0}^{d-1} |x_j - c_j| \le r$. -/
theorem mem_closedBall_l1_iff {d : ℕ} (c x : PiLp 1 (fun _ : Fin d ↦ ℝ)) (r : ℝ) :
    x ∈ Metric.closedBall c r ↔ ∑ j : Fin d, |x j - c j| ≤ r := by
  rw [Metric.mem_closedBall, dist_eq_norm, PiLp.norm_eq_sum (by norm_num)]
  simp [Real.norm_eq_abs]

/-- Set characterization of closed $\ell_1$ cross-polytope balls in
`PiLp 1 (fun _ : Fin d ↦ ℝ)`. -/
theorem closedBall_l1_eq {d : ℕ} (c : PiLp 1 (fun _ : Fin d ↦ ℝ)) (r : ℝ) :
    Metric.closedBall c r =
      {x : PiLp 1 (fun _ : Fin d ↦ ℝ) | ∑ j : Fin d, |x j - c j| ≤ r} :=
  Set.ext fun x ↦ mem_closedBall_l1_iff c x r

/-- In the $\ell_\infty$ sup-norm space `Fin d → ℝ`, every closed ball of nonnegative radius `r` is
the axis-aligned hyper-cube $\prod_{j=0}^{d-1} [c_j - r, c_j + r]$. -/
theorem closedBall_linf_eq_pi_Icc {d : ℕ} (c : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall c r = Set.pi Set.univ fun j : Fin d ↦ Set.Icc (c j - r) (c j + r) := by
  rw [closedBall_pi c hr]
  ext x
  simp [Real.closedBall_eq_Icc]

/-- Coordinatewise characterization of membership in an $\ell_\infty$ closed ball of nonnegative
radius `r`. -/
theorem mem_closedBall_linf_iff {d : ℕ} (c x : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    x ∈ Metric.closedBall c r ↔ ∀ j : Fin d, c j - r ≤ x j ∧ x j ≤ c j + r := by
  rw [closedBall_linf_eq_pi_Icc c hr]
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]

/-- Lebesgue volume of an $\ell_\infty$ hyper-cube closed ball of nonnegative radius `r` in
`Fin d → ℝ` equals $(2r)^d$. -/
theorem volume_real_closedBall_linf {d : ℕ} (c : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    MeasureTheory.volume.real (Metric.closedBall c r) = (2 * r) ^ d := by
  rw [MeasureTheory.measureReal_def, closedBall_linf_eq_pi_Icc c hr, MeasureTheory.volume_pi_pi]
  have hIcc : ∀ j : Fin d, MeasureTheory.volume (Set.Icc (c j - r) (c j + r)) =
      ENNReal.ofReal (2 * r) := by
    intro j
    rw [Real.volume_Icc]
    congr 1
    ring
  simp_rw [hIcc]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (by positivity), ENNReal.toReal_ofReal (by positivity)]

/-- Area (two-dimensional Lebesgue measure) of a closed Euclidean $\ell_2$ disk in
`EuclideanSpace ℝ (Fin 2)` of nonnegative radius `r` equals $\pi r^2$. -/
theorem volume_real_closedBall_l2_dim_two (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    MeasureTheory.volume.real (Metric.closedBall c r) = Real.pi * r ^ 2 := by
  rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_closedBall_fin_two,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r),
    ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg r) Real.pi_nonneg), mul_comm]

/-- Volume (three-dimensional Lebesgue measure) of a closed Euclidean $\ell_2$ ball in
`EuclideanSpace ℝ (Fin 3)` of nonnegative radius `r` equals $\frac{4}{3} \pi r^3$. -/
theorem volume_real_closedBall_l2_dim_three (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) :
    MeasureTheory.volume.real (Metric.closedBall c r) = (4 / 3) * Real.pi * r ^ 3 := by
  have hpi : 0 ≤ Real.pi * 4 / 3 := by positivity
  rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_closedBall_fin_three,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr 3),
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hr 3) hpi)]
  ring

/-- For positive-definite `S`, the coordinate ellipsoid region
$\{v \in \mathbb{R}^d \mid \|v - c\|_S \le r\}$ is the image under `EllipsoidVec.toVec` of the
closed metric ball of radius `r` centered at `EllipsoidVec.ofVec c` in `EllipsoidVec S`. -/
theorem closedBall_ellipsoidNorm_eq_image {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    [Fact S.PosDef] (c : Fin d → ℝ) (r : ℝ) :
    {v : Fin d → ℝ | ellipsoidNorm S (v - c) ≤ r} =
      EllipsoidVec.toVec '' Metric.closedBall (EllipsoidVec.ofVec (S := S) c) r := by
  ext v
  simp only [Set.mem_ofPred, Set.mem_image, mem_closedBall_ellipsoidVec_iff]
  exact ⟨fun hv ↦ ⟨EllipsoidVec.ofVec v, hv, rfl⟩, by rintro ⟨x, hx, rfl⟩; exact hx⟩

end NormBallShapes

/-! ### 2. Step-Wise Diameter, Step-Wise Volume, and One-Dimensional Equivalence -/

section EfficiencyAndMetrics

/-- Step-wise sum of metric diameters $\sum_{t=0}^{T-1} \mathrm{diam}(\mathcal{C}_t)$ across a
horizon of $T$ decoupled prediction regions. -/
noncomputable def sumStepDiameters {T : ℕ} {E : Type*} [PseudoMetricSpace E]
    (C : Fin T → Set E) : ℝ :=
  ∑ t : Fin T, Metric.diam (C t)

/-- Definitional expansion of `sumStepDiameters`. -/
theorem sumStepDiameters_def {T : ℕ} {E : Type*} [PseudoMetricSpace E] (C : Fin T → Set E) :
    sumStepDiameters C = ∑ t : Fin T, Metric.diam (C t) := by
  rfl

/-- `sumStepDiameters` is always nonnegative. -/
theorem sumStepDiameters_nonneg {T : ℕ} {E : Type*} [PseudoMetricSpace E] (C : Fin T → Set E) :
    0 ≤ sumStepDiameters C := by
  exact Finset.sum_nonneg fun _ _ ↦ Metric.diam_nonneg

/-- In any nontrivial real normed space (including `EuclideanSpace ℝ (Fin d)` for $d \ge 1$,
`PiLp 1`, `Fin d → ℝ`, and `EllipsoidVec S`), the step-wise sum of diameters of closed norm balls
of nonnegative radii $\rho_t$ equals $2 \sum_{t=0}^{T-1} \rho_t$. -/
theorem sumStepDiameters_closedBall {T : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (hatY : Fin T → E) {ρ : Fin T → ℝ} (hρ : ∀ t, 0 ≤ ρ t) :
    sumStepDiameters (fun t ↦ Metric.closedBall (hatY t) (ρ t)) = 2 * ∑ t : Fin T, ρ t := by
  rw [sumStepDiameters, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  exact Metric.diam_closedBall_eq (hatY t) (hρ t)

/-- Over a positive horizon $T \ge 1$ in a nontrivial real normed space, strict efficiency
improvement with respect to `sumStepDiameters` between two closed norm-ball predictors of
nonnegative step radii $\rho_1, \rho_2$ is equivalent to `averageRadius ρ₁ < averageRadius ρ₂`. -/
theorem isMoreEfficient_sumStepDiameters_closedBall_iff {T : ℕ} [NeZero T] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (hatY : Fin T → E) {ρ₁ ρ₂ : Fin T → ℝ}
    (hρ₁ : ∀ t, 0 ≤ ρ₁ t) (hρ₂ : ∀ t, 0 ≤ ρ₂ t) :
    IsMoreEfficient sumStepDiameters hatY
      (fun y t ↦ Metric.closedBall (y t) (ρ₁ t))
      (fun y t ↦ Metric.closedBall (y t) (ρ₂ t)) ↔
      averageRadius ρ₁ < averageRadius ρ₂ := by
  rw [isMoreEfficient_iff, sumStepDiameters_closedBall hatY hρ₁,
    sumStepDiameters_closedBall hatY hρ₂, averageRadius_lt_iff]
  constructor <;> intro h <;> linarith

/-- Step-wise sum of finite Lebesgue volumes $\sum_{t=0}^{T-1} \mathrm{vol}(\mathcal{C}_t)$ across
a horizon of $T$ decoupled Euclidean prediction regions in $\mathbb{R}^d$. -/
noncomputable def sumStepVolumes {T d : ℕ}
    (C : Fin T → Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ t : Fin T, MeasureTheory.volume.real (C t)

/-- Definitional expansion of `sumStepVolumes`. -/
theorem sumStepVolumes_def {T d : ℕ} (C : Fin T → Set (EuclideanSpace ℝ (Fin d))) :
    sumStepVolumes C = ∑ t : Fin T, MeasureTheory.volume.real (C t) := by
  rfl

/-- `sumStepVolumes` is always nonnegative. -/
theorem sumStepVolumes_nonneg {T d : ℕ} (C : Fin T → Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ sumStepVolumes C := by
  exact Finset.sum_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg

/-- Monotonicity of `sumStepVolumes` under step-wise inclusion when the outer regions have finite
Lebesgue measure (e.g., bounded subsets of $\mathbb{R}^d$). -/
theorem sumStepVolumes_mono {T d : ℕ} {C₁ C₂ : Fin T → Set (EuclideanSpace ℝ (Fin d))}
    (hsub : ∀ t, C₁ t ⊆ C₂ t) (hfin : ∀ t, MeasureTheory.volume (C₂ t) ≠ ⊤) :
    sumStepVolumes C₁ ≤ sumStepVolumes C₂ := by
  exact Finset.sum_le_sum fun t _ ↦ MeasureTheory.measureReal_mono (hsub t) (hfin t)

/-- In dimension $d = 1$, a closed ball of nonnegative radius `r` in `EuclideanSpace ℝ (Fin 1)` has
Lebesgue measure $2r$. -/
theorem volume_real_closedBall_dim_one (c : EuclideanSpace ℝ (Fin 1)) {r : ℝ} (hr : 0 ≤ r) :
    MeasureTheory.volume.real (Metric.closedBall c r) = 2 * r := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 2 * 0 + 1 := by simp
  have hdf : Nat.doubleFactorial 1 = 1 := rfl
  rw [MeasureTheory.measureReal_def, InnerProductSpace.volume_closedBall_of_dim_odd hdim c r]
  simp only [finrank_euclideanSpace_fin, hdf, pow_one, pow_zero, zero_add, Nat.cast_one, one_mul,
    div_one]
  rw [← ENNReal.ofReal_mul hr, ENNReal.toReal_ofReal (by positivity), mul_comm]

/-- In dimension $d = 1$, a closed ball of nonnegative radius `r` in `EuclideanSpace ℝ (Fin 1)` has
metric diameter $2r$. -/
theorem diam_closedBall_dim_one (c : EuclideanSpace ℝ (Fin 1)) {r : ℝ} (hr : 0 ≤ r) :
    Metric.diam (Metric.closedBall c r) = 2 * r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 1)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  exact Metric.diam_closedBall_eq c hr

/-- For $d = 1$, the total step-wise Lebesgue volume of closed balls of nonnegative radii $\rho_t$
equals twice the radius sum $2 \sum_{t=0}^{T-1} \rho_t$ (total width). -/
theorem sumStepVolumes_dim_one_eq_two_mul_sum {T : ℕ}
    (hatY : Fin T → EuclideanSpace ℝ (Fin 1)) {ρ : Fin T → ℝ} (hρ : ∀ t, 0 ≤ ρ t) :
    sumStepVolumes (fun t ↦ Metric.closedBall (hatY t) (ρ t)) = 2 * ∑ t : Fin T, ρ t := by
  rw [sumStepVolumes, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  exact volume_real_closedBall_dim_one (hatY t) (hρ t)

/-- In dimension $d = 1$, total step-wise Lebesgue volume coincides identically with total
step-wise metric diameter (width) on closed balls of nonnegative radii. -/
theorem sumStepVolumes_dim_one_eq_sumStepDiameters {T : ℕ}
    (hatY : Fin T → EuclideanSpace ℝ (Fin 1)) {ρ : Fin T → ℝ} (hρ : ∀ t, 0 ≤ ρ t) :
    sumStepVolumes (fun t ↦ Metric.closedBall (hatY t) (ρ t)) =
      sumStepDiameters (fun t ↦ Metric.closedBall (hatY t) (ρ t)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 1)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  rw [sumStepVolumes_dim_one_eq_two_mul_sum hatY hρ, sumStepDiameters_closedBall hatY hρ]

end EfficiencyAndMetrics

/-! ### 3. Test-Set Empirical Coverage and Volume Evaluation Metrics -/

section TestEvaluationMetrics

/-- Empirical coverage $\frac{1}{M} \sum_{i=1}^M \mathbb{I}(Y_i \in \Gamma(X_i))$ of a set-valued
predictor $\Gamma$ on a test dataset of size $M$ (meaningful for `[NeZero M]`). -/
noncomputable def empiricalTestCoverage {M : ℕ} {X Y : Type*}
    (Γ : X → Set Y) (Xtest : Fin M → X) (Ytest : Fin M → Y) : ℝ :=
  ((@Finset.filter (Fin M) (fun i ↦ Ytest i ∈ Γ (Xtest i))
    (Classical.decPred _) Finset.univ).card : ℝ) / (M : ℝ)

/-- Expansion formula for `empiricalTestCoverage` under any `DecidablePred` instance on membership.
-/
theorem empiricalTestCoverage_def {M : ℕ} {X Y : Type*}
    (Γ : X → Set Y) (Xtest : Fin M → X) (Ytest : Fin M → Y)
    [DecidablePred fun i : Fin M ↦ Ytest i ∈ Γ (Xtest i)] :
    empiricalTestCoverage Γ Xtest Ytest =
      ((Finset.univ.filter fun i : Fin M ↦ Ytest i ∈ Γ (Xtest i)).card : ℝ) / (M : ℝ) := by
  unfold empiricalTestCoverage
  congr 3
  exact Finset.filter_congr_decidable Finset.univ
    (fun i : Fin M ↦ Ytest i ∈ Γ (Xtest i)) (Classical.decPred _)

/-- Indicator-sum representation
$\frac{1}{M} \sum_{i=1}^M \mathbb{I}_{\Gamma(X_i)}(Y_i)$ of `empiricalTestCoverage`. -/
theorem empiricalTestCoverage_eq_sum_indicator {M : ℕ} {X Y : Type*}
    (Γ : X → Set Y) (Xtest : Fin M → X) (Ytest : Fin M → Y) :
    empiricalTestCoverage Γ Xtest Ytest =
      (∑ i : Fin M, (Γ (Xtest i)).indicator (1 : Y → ℝ) (Ytest i)) / (M : ℝ) := by
  classical
  rw [empiricalTestCoverage_def]
  congr 1
  simp [Set.indicator_apply, Finset.sum_boole]

/-- `empiricalTestCoverage` is always nonnegative. -/
theorem empiricalTestCoverage_nonneg {M : ℕ} {X Y : Type*}
    (Γ : X → Set Y) (Xtest : Fin M → X) (Ytest : Fin M → Y) :
    0 ≤ empiricalTestCoverage Γ Xtest Ytest := by
  classical
  rw [empiricalTestCoverage_def]
  positivity

/-- `empiricalTestCoverage` is bounded above by `1`. -/
theorem empiricalTestCoverage_le_one {M : ℕ} {X Y : Type*} [NeZero M]
    (Γ : X → Set Y) (Xtest : Fin M → X) (Ytest : Fin M → Y) :
    empiricalTestCoverage Γ Xtest Ytest ≤ 1 := by
  classical
  rw [empiricalTestCoverage_def]
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  rw [div_le_one hM]
  have hcard : (Finset.univ.filter fun i : Fin M ↦ Ytest i ∈ Γ (Xtest i)).card ≤ M :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin M)
  exact_mod_cast hcard

/-- Pointwise larger prediction sets achieve at least as high `empiricalTestCoverage`. -/
theorem empiricalTestCoverage_mono {M : ℕ} {X Y : Type*}
    {Γ₁ Γ₂ : X → Set Y} (hΓ : ∀ x, Γ₁ x ⊆ Γ₂ x) (Xtest : Fin M → X) (Ytest : Fin M → Y) :
    empiricalTestCoverage Γ₁ Xtest Ytest ≤ empiricalTestCoverage Γ₂ Xtest Ytest := by
  classical
  rw [empiricalTestCoverage_def, empiricalTestCoverage_def]
  have hsub : (Finset.univ.filter fun i : Fin M ↦ Ytest i ∈ Γ₁ (Xtest i)).card ≤
      (Finset.univ.filter fun i : Fin M ↦ Ytest i ∈ Γ₂ (Xtest i)).card := by
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hΓ (Xtest i) hi
  gcongr

@[simp, grind =]
theorem empiricalTestCoverage_univ {M : ℕ} {X Y : Type*} [NeZero M]
    (Xtest : Fin M → X) (Ytest : Fin M → Y) :
    empiricalTestCoverage (fun _ ↦ Set.univ) Xtest Ytest = 1 := by
  classical
  rw [empiricalTestCoverage_def]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  simp [hM]

@[simp, grind =]
theorem empiricalTestCoverage_empty {M : ℕ} {X Y : Type*}
    (Xtest : Fin M → X) (Ytest : Fin M → Y) :
    empiricalTestCoverage (fun _ ↦ (∅ : Set Y)) Xtest Ytest = 0 := by
  classical
  rw [empiricalTestCoverage_def]
  simp

/-- Under any finite measure `P`, the Bochner expectation of `empiricalTestCoverage` over
measurable test-containment events equals the average of the individual containment measures
$\frac{1}{M} \sum_{i=0}^{M-1} P(Y_{\mathrm{test}, i} \in \Gamma(X_{\mathrm{test}, i}))$. -/
theorem integral_empiricalTestCoverage {M : ℕ} {Ω X Y : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    {Γ : Ω → X → Set Y} {Xtest : Fin M → Ω → X} {Ytest : Fin M → Ω → Y}
    (h_meas : ∀ i, MeasurableSet {ω | Ytest i ω ∈ Γ ω (Xtest i ω)}) :
    (∫ ω, empiricalTestCoverage (Γ ω) (fun i ↦ Xtest i ω) (fun i ↦ Ytest i ω) ∂P) =
      (∑ i : Fin M, P.real {ω | Ytest i ω ∈ Γ ω (Xtest i ω)}) / (M : ℝ) := by
  let A : Fin M → Set Ω := fun i ↦ {ω | Ytest i ω ∈ Γ ω (Xtest i ω)}
  have h_eq : (fun ω ↦ empiricalTestCoverage (Γ ω) (fun i ↦ Xtest i ω) (fun i ↦ Ytest i ω)) =
      fun ω ↦ (∑ i : Fin M, (A i).indicator (fun _ ↦ (1 : ℝ)) ω) / (M : ℝ) := by
    ext ω
    rw [empiricalTestCoverage_eq_sum_indicator]
    congr 1
  have h_sum_int : ∀ s : Finset (Fin M),
      Integrable (fun ω ↦ ∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℝ)) ω) P ∧
        (∫ ω, (∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℝ)) ω) ∂P) =
          ∑ i ∈ s, ∫ ω, (A i).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      have ha_int : Integrable ((A a).indicator (fun _ ↦ (1 : ℝ))) P :=
        (integrable_const (1 : ℝ)).indicator (h_meas a)
      have h_fun : (fun ω ↦ ∑ i ∈ Finset.cons a s ha, (A i).indicator (fun _ ↦ (1 : ℝ)) ω) =
          fun ω ↦ (A a).indicator (fun _ ↦ (1 : ℝ)) ω +
            ∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℝ)) ω := by
        ext ω; exact Finset.sum_cons ha
      rw [h_fun, Finset.sum_cons]
      exact ⟨ha_int.add ih.1, by rw [integral_add ha_int ih.1, ih.2]⟩
  rw [h_eq, integral_div, (h_sum_int Finset.univ).2]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa using integral_indicator_const (1 : ℝ) (h_meas i)

/-- Expected empirical test coverage lower bound: on a probability space `(Ω, P)`, if each test
pair `(Xtest i, Ytest i)` has measurable containment event and marginal coverage at least
$1 - \varepsilon$, then the expected `empiricalTestCoverage` across the $M$-sample test set is at
least $1 - \varepsilon$. -/
theorem le_integral_empiricalTestCoverage {M : ℕ} {Ω X Y : Type*} [NeZero M] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℝ}
    {Γ : Ω → X → Set Y} {Xtest : Fin M → Ω → X} {Ytest : Fin M → Ω → Y}
    (h_meas : ∀ i, MeasurableSet {ω | Ytest i ω ∈ Γ ω (Xtest i ω)})
    (h_cov : ∀ i, 1 - ε ≤ P.real {ω | Ytest i ω ∈ Γ ω (Xtest i ω)}) :
    1 - ε ≤ ∫ ω, empiricalTestCoverage (Γ ω) (fun i ↦ Xtest i ω) (fun i ↦ Ytest i ω) ∂P := by
  rw [integral_empiricalTestCoverage P h_meas]
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  rw [le_div_iff₀ hM_pos]
  calc
    (1 - ε) * (M : ℝ) = ∑ _i : Fin M, (1 - ε) := by simp; ring
    _ ≤ ∑ i : Fin M, P.real {ω | Ytest i ω ∈ Γ ω (Xtest i ω)} :=
      Finset.sum_le_sum fun i _ ↦ h_cov i

/-- Expected empirical test coverage lower bound phrased directly in terms of `IsValidPredictor`. -/
theorem le_integral_empiricalTestCoverage_of_isValidPredictor
    {M : ℕ} {Ω X Y : Type*} [NeZero M] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℝ}
    {Γ : Ω → X → Set Y} {Xtest : Fin M → Ω → X} {Ytest : Fin M → Ω → Y}
    (h_meas : ∀ i, MeasurableSet {ω | Ytest i ω ∈ Γ ω (Xtest i ω)})
    (h_valid : ∀ i, IsValidPredictor P ε Γ (Ytest i) (Xtest i)) :
    1 - ε ≤ ∫ ω, empiricalTestCoverage (Γ ω) (fun i ↦ Xtest i ω) (fun i ↦ Ytest i ω) ∂P :=
  le_integral_empiricalTestCoverage h_meas fun i ↦ (isValidPredictor_iff.mp (h_valid i))

/-- Empirical average volume $\frac{1}{M} \sum_{i=1}^M \mathrm{vol}(X_i)$ across a test dataset of
size $M$ (meaningful for `[NeZero M]`). -/
noncomputable def empiricalTestVolume {M : ℕ} {X : Type*}
    (vol : X → ℝ) (Xtest : Fin M → X) : ℝ :=
  (∑ i : Fin M, vol (Xtest i)) / (M : ℝ)

/-- Definitional expansion of `empiricalTestVolume`. -/
theorem empiricalTestVolume_def {M : ℕ} {X : Type*}
    (vol : X → ℝ) (Xtest : Fin M → X) :
    empiricalTestVolume vol Xtest = (∑ i : Fin M, vol (Xtest i)) / (M : ℝ) := by
  rfl

/-- `empiricalTestVolume` is nonnegative whenever the per-sample volume functional is nonnegative
on the test inputs. -/
theorem empiricalTestVolume_nonneg {M : ℕ} {X : Type*}
    {vol : X → ℝ} {Xtest : Fin M → X} (hvol : ∀ i, 0 ≤ vol (Xtest i)) :
    0 ≤ empiricalTestVolume vol Xtest := by
  rw [empiricalTestVolume_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ hvol i) (Nat.cast_nonneg M)

/-- Pointwise monotonicity of `empiricalTestVolume`. -/
theorem empiricalTestVolume_mono {M : ℕ} {X : Type*}
    {vol₁ vol₂ : X → ℝ} {Xtest : Fin M → X} (hvol : ∀ i, vol₁ (Xtest i) ≤ vol₂ (Xtest i)) :
    empiricalTestVolume vol₁ Xtest ≤ empiricalTestVolume vol₂ Xtest := by
  rw [empiricalTestVolume_def, empiricalTestVolume_def]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hvol i) (Nat.cast_nonneg M)

@[simp]
theorem empiricalTestVolume_const {M : ℕ} {X : Type*} [NeZero M]
    (c : ℝ) (Xtest : Fin M → X) :
    empiricalTestVolume (fun _ ↦ c) Xtest = c := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  simp [empiricalTestVolume, mul_div_cancel_left₀ c hM]

end TestEvaluationMetrics

end Papers.arxiv_2511_02103

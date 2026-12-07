module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boyu Pang, Kostas Margellos, "Efficient
   Quantification of Time-Series Prediction Error: Optimal Selection Conformal Prediction",
   arXiv:2511.02103v4, https://arxiv.org/abs/2511.02103. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02103.Defs
public import Papers.arxiv_2511_02103.InductiveConformal
public import Papers.arxiv_2511_02103.EllipsoidNorm
public import Papers.arxiv_2511_02103.RegionShapes
public import Papers.arxiv_2511_02103.Optimization
public import Papers.arxiv_2511_02103.FastOptimization
public import Papers.arxiv_2511_02103.OSCP

/-!
# Time-Varying Adaptive Ellipsoid OSCP (`OSCP-Ell`) and Joint Non-Vacuity

This module formalizes under standard Lean axioms the locally adaptive time-varying Mahalanobis
ellipsoid conformal prediction method (`OSCP-Ell`), its geometric properties, finite-sample
marginal validity when both the $T$ per-step covariance matrices and the optimal step-radius
parameters are estimated on $D_{\mathrm{cal}, 1}$, empirical average-radius optimality, and a
joint multi-dimensional temporally correlated stochastic non-vacuity model from Boyu Pang and
Kostas Margellos, *"Efficient Quantification of Time-Series Prediction Error: Optimal Selection
Conformal Prediction"* (`arXiv:2511.02103v4`).

## Main declarations

- `Papers.arxiv_2511_02103.ellipsoidResidualSeries`,
  `Papers.arxiv_2511_02103.stepEmpiricalRegCov`,
  `Papers.arxiv_2511_02103.stepEmpiricalCenteredRegCov`: time-varying ellipsoid residual series
  and per-step uncentered and centered ridge-regularized empirical covariance matrices.
- `Papers.arxiv_2511_02103.oscpEllScore`, `Papers.arxiv_2511_02103.oscpEllStepRegion`,
  `Papers.arxiv_2511_02103.oscpEllRegion`, `Papers.arxiv_2511_02103.oscpEllRegion_geometry`:
  time-varying `OSCP-Ell` score and decoupled ellipsoidal regions (closed, bounded, convex, and
  nonempty whenever each step matrix is positive definite).
- `Papers.arxiv_2511_02103.oscpEll_validity_fastAlgo`,
  `Papers.arxiv_2511_02103.oscpEll_centered_validity_fastAlgo`: end-to-end $(1 - \varepsilon)$
  marginal validity when both step covariances and `oscpFastAlgo` radii are learned on
  $D_{\mathrm{cal}, 1}$ and recalibrated on $D_{\mathrm{cal}, 2}$.
- `Papers.arxiv_2511_02103.oscpEll_empirical_region_eq`,
  `Papers.arxiv_2511_02103.isLeast_averageRadius_empirical_oscpEll`: empirical quantile vanishing,
  bounded convex ellipsoidal region recovery, and minimum average radius of `OSCP-Ell` on
  $D_{\mathrm{cal}, 1}$ for positive-definite per-step covariance matrices.
- `Papers.arxiv_2511_02103.exists_joint_oscp_and_oscpEll_timeSeries`: $2$-dimensional, $2$-step
  temporally dependent stochastic trajectory model simultaneously witnessing exchangeability,
  Euclidean `OSCP-l₂` validity and empirical optimality, and adaptive `OSCP-Ell` validity.

## Source correspondence

- `Final_arXiv_version.tex` (`arXiv:2511.02103v4`): Section II-A, Section III-B (Theorem 1,
  Theorem 2), and Appendix C-D.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2511_02103

open Matrix MeasureTheory
open scoped ENNReal

/-! ### Time-Varying Ellipsoid Residual Series and Per-Step Covariance Estimation -/

section AdaptiveCovariance

/-- Time-varying Mahalanobis / ellipsoid residual series
$\tilde{e}_t = \sqrt{\tilde{Y}_t^\top S_t^{-1} \tilde{Y}_t}$ induced by per-step $d \times d$
matrices `S : Fin T → Matrix (Fin d) (Fin d) ℝ`. -/
noncomputable def ellipsoidResidualSeries {T d : ℕ}
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (tildeY : Fin T → Fin d → ℝ) : Fin T → ℝ :=
  fun t ↦ ellipsoidNorm (S t) (tildeY t)
lemma ellipsoidResidualSeries_def {T d : ℕ}
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (tildeY : Fin T → Fin d → ℝ) :
    ellipsoidResidualSeries S tildeY = fun t ↦ ellipsoidNorm (S t) (tildeY t) := by rfl
@[simp, grind =] lemma ellipsoidResidualSeries_apply {T d : ℕ}
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (tildeY : Fin T → Fin d → ℝ) (t : Fin T) :
    ellipsoidResidualSeries S tildeY t = ellipsoidNorm (S t) (tildeY t) := by rfl
lemma ellipsoidResidualSeries_nonneg {T d : ℕ}
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (tildeY : Fin T → Fin d → ℝ) (t : Fin T) :
    0 ≤ ellipsoidResidualSeries S tildeY t := ellipsoidNorm_nonneg (S t) (tildeY t)

@[continuity, fun_prop]
lemma continuous_ellipsoidResidualSeries {T d : ℕ} (S : Fin T → Matrix (Fin d) (Fin d) ℝ) :
    Continuous (ellipsoidResidualSeries S) :=
  continuous_pi fun t ↦ (continuous_ellipsoidNorm (S t)).comp (continuous_apply t)
@[fun_prop]
lemma measurable_ellipsoidResidualSeries {T d : ℕ} (S : Fin T → Matrix (Fin d) (Fin d) ℝ) :
    Measurable (ellipsoidResidualSeries S) := (continuous_ellipsoidResidualSeries S).measurable

/-- Per-step uncentered ridge-regularized empirical covariance matrix fitted individually at each
horizon step $t \in \mathrm{Fin}\,T$ from first-stage calibration residuals `Dcal₁`. -/
noncomputable def stepEmpiricalRegCov {n₁ T d : ℕ}
    (δ : ℝ) (Dcal₁ : Fin n₁ → Fin T → Fin d → ℝ) (t : Fin T) : Matrix (Fin d) (Fin d) ℝ :=
  empiricalRegCov δ (fun i ↦ Dcal₁ i t)
lemma stepEmpiricalRegCov_def {n₁ T d : ℕ} (δ : ℝ) (Dcal₁ : Fin n₁ → Fin T → Fin d → ℝ) :
    stepEmpiricalRegCov δ Dcal₁ = fun t ↦ empiricalRegCov δ (fun i ↦ Dcal₁ i t) := by rfl
@[simp, grind =] lemma stepEmpiricalRegCov_apply {n₁ T d : ℕ}
    (δ : ℝ) (Dcal₁ : Fin n₁ → Fin T → Fin d → ℝ) (t : Fin T) :
    stepEmpiricalRegCov δ Dcal₁ t = empiricalRegCov δ (fun i ↦ Dcal₁ i t) := by rfl

/-- For any $\delta > 0$, `stepEmpiricalRegCov δ Dcal₁ t` is strictly positive definite at every
horizon step `t`. -/
theorem posDef_stepEmpiricalRegCov {n₁ T d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (Dcal₁ : Fin n₁ → Fin T → Fin d → ℝ) (t : Fin T) : (stepEmpiricalRegCov δ Dcal₁ t).PosDef :=
  posDef_empiricalRegCov hδ (fun i ↦ Dcal₁ i t)

/-- Joint Borel measurability of `(Dcal₁, tildeY) ↦ ellipsoidResidualSeries (stepEmpiricalRegCov δ
Dcal₁) tildeY` for $\delta > 0$. -/
@[fun_prop]
theorem measurable_ellipsoidResidualSeries_stepEmpiricalRegCov
    {n₁ T d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Measurable fun p : (Fin n₁ → Fin T → Fin d → ℝ) × (Fin T → Fin d → ℝ) ↦
      ellipsoidResidualSeries (stepEmpiricalRegCov δ p.1) p.2 := by
  refine Measurable.of_eval fun t ↦ ?_
  simp only [ellipsoidResidualSeries_apply, stepEmpiricalRegCov_apply]
  exact Measurable.ellipsoidNorm_empiricalRegCov hδ
    (Measurable.of_eval fun i ↦ (measurable_pi_apply t).comp ((measurable_pi_apply i).comp
      measurable_fst)) ((measurable_pi_apply t).comp measurable_snd)

/-- Per-step mean-centered ridge-regularized empirical covariance matrix fitted individually at
each horizon step $t \in \mathrm{Fin}\,T$ from first-stage calibration residuals `Dcal₁`. -/
noncomputable def stepEmpiricalCenteredRegCov {n₁ T d : ℕ}
    (δ : ℝ) (Dcal₁ : Fin n₁ → Fin T → Fin d → ℝ) (t : Fin T) : Matrix (Fin d) (Fin d) ℝ :=
  empiricalCenteredRegCov δ (fun i ↦ Dcal₁ i t)
lemma stepEmpiricalCenteredRegCov_def {n₁ T d : ℕ} (δ : ℝ) (Dcal₁ : Fin n₁ → Fin T → Fin d → ℝ) :
    stepEmpiricalCenteredRegCov δ Dcal₁ =
      fun t ↦ empiricalCenteredRegCov δ (fun i ↦ Dcal₁ i t) := by rfl
@[simp, grind =] lemma stepEmpiricalCenteredRegCov_apply {n₁ T d : ℕ}
    (δ : ℝ) (Dcal₁ : Fin n₁ → Fin T → Fin d → ℝ) (t : Fin T) :
    stepEmpiricalCenteredRegCov δ Dcal₁ t = empiricalCenteredRegCov δ (fun i ↦ Dcal₁ i t) := by rfl

/-- For any $\delta > 0$, `stepEmpiricalCenteredRegCov δ Dcal₁ t` is strictly positive definite at
every horizon step `t`. -/
theorem posDef_stepEmpiricalCenteredRegCov {n₁ T d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (Dcal₁ : Fin n₁ → Fin T → Fin d → ℝ) (t : Fin T) :
    (stepEmpiricalCenteredRegCov δ Dcal₁ t).PosDef :=
  posDef_empiricalCenteredRegCov hδ (fun i ↦ Dcal₁ i t)

/-- Joint Borel measurability of `(Dcal₁, tildeY) ↦ ellipsoidResidualSeries
(stepEmpiricalCenteredRegCov δ Dcal₁) tildeY` for $\delta > 0$. -/
@[fun_prop]
theorem measurable_ellipsoidResidualSeries_stepEmpiricalCenteredRegCov
    {n₁ T d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Measurable fun p : (Fin n₁ → Fin T → Fin d → ℝ) × (Fin T → Fin d → ℝ) ↦
      ellipsoidResidualSeries (stepEmpiricalCenteredRegCov δ p.1) p.2 := by
  refine Measurable.of_eval fun t ↦ ?_
  simp only [ellipsoidResidualSeries_apply, stepEmpiricalCenteredRegCov_apply]
  exact Measurable.ellipsoidNorm_empiricalCenteredRegCov hδ
    (Measurable.of_eval fun i ↦ (measurable_pi_apply t).comp ((measurable_pi_apply i).comp
      measurable_fst)) ((measurable_pi_apply t).comp measurable_snd)

end AdaptiveCovariance

/-! ### Time-Varying `OSCP-Ell` Score, Regions, and Geometric Properties -/

section EllipsoidRegions

/-- Time-varying `OSCP-Ell` non-conformity score
$\max_{0 \le t < T} (\|\tilde{Y}_t\|_{S_t} - r_t)$ built on `oscpSeriesScore` and
`ellipsoidResidualSeries`. -/
noncomputable def oscpEllScore {T d : ℕ} [NeZero T]
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (r : Fin T → ℝ) (tildeY : Fin T → Fin d → ℝ) : ℝ :=
  oscpSeriesScore r (ellipsoidResidualSeries S tildeY)

lemma oscpEllScore_def {T d : ℕ} [NeZero T]
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (r : Fin T → ℝ) (tildeY : Fin T → Fin d → ℝ) :
    oscpEllScore S r tildeY = oscpSeriesScore r (ellipsoidResidualSeries S tildeY) := by rfl

@[simp, grind =]
lemma oscpEllScore_le_iff {T d : ℕ} [NeZero T]
    {S : Fin T → Matrix (Fin d) (Fin d) ℝ} {r : Fin T → ℝ}
    {tildeY : Fin T → Fin d → ℝ} {q : ℝ} :
    oscpEllScore S r tildeY ≤ q ↔
      ∀ t : Fin T, ellipsoidNorm (S t) (tildeY t) ≤ q + r t := by simp [oscpEllScore_def]

/-- Per-step `OSCP-Ell` ellipsoidal prediction region
$\mathcal{C}_t = \{y \in \mathbb{R}^d \mid \|y - \hat{Y}_t\|_{S_t} \le R^{[p_2]} + r_t\}$. -/
noncomputable def oscpEllStepRegion {n₂ T d : ℕ} [NeZero T]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂)
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (r : Fin T → ℝ)
    (Dcal₂ : Fin n₂ → Fin T → Fin d → ℝ) (hatY : Fin T → Fin d → ℝ) (t : Fin T) :
    Set (Fin d → ℝ) :=
  {y | ellipsoidNorm (S t) (y - hatY t) ≤
    oscpSeriesCalibratedRadii p₂ hp₂ hpn₂ r (fun j ↦ ellipsoidResidualSeries S (Dcal₂ j)) t}

lemma oscpEllStepRegion_def {n₂ T d : ℕ} [NeZero T]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂)
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (r : Fin T → ℝ)
    (Dcal₂ : Fin n₂ → Fin T → Fin d → ℝ) (hatY : Fin T → Fin d → ℝ) (t : Fin T) :
    oscpEllStepRegion p₂ hp₂ hpn₂ S r Dcal₂ hatY t =
      {y | ellipsoidNorm (S t) (y - hatY t) ≤
        oscpSeriesCalibratedRadii p₂ hp₂ hpn₂ r
          (fun j ↦ ellipsoidResidualSeries S (Dcal₂ j)) t} := by rfl

@[simp, grind =]
lemma mem_oscpEllStepRegion_iff {n₂ T d : ℕ} [NeZero T]
    {p₂ : ℕ} {hp₂ : 1 ≤ p₂} {hpn₂ : p₂ ≤ n₂}
    {S : Fin T → Matrix (Fin d) (Fin d) ℝ} {r : Fin T → ℝ}
    {Dcal₂ : Fin n₂ → Fin T → Fin d → ℝ} {hatY : Fin T → Fin d → ℝ}
    {t : Fin T} {y : Fin d → ℝ} :
    y ∈ oscpEllStepRegion p₂ hp₂ hpn₂ S r Dcal₂ hatY t ↔
      ellipsoidNorm (S t) (y - hatY t) ≤
        oscpSeriesQuantile p₂ hp₂ hpn₂ r (fun j ↦ ellipsoidResidualSeries S (Dcal₂ j)) + r t := by
  simp [oscpEllStepRegion_def]

/-- Decoupled trajectory `OSCP-Ell` prediction region $\bigotimes_{t=0}^{T-1} \mathcal{C}_t$. -/
noncomputable def oscpEllRegion {n₂ T d : ℕ} [NeZero T]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂)
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (r : Fin T → ℝ)
    (Dcal₂ : Fin n₂ → Fin T → Fin d → ℝ) (hatY : Fin T → Fin d → ℝ) :
    Set (Fin T → Fin d → ℝ) :=
  decoupledRegion (oscpEllStepRegion p₂ hp₂ hpn₂ S r Dcal₂ hatY)

lemma oscpEllRegion_def {n₂ T d : ℕ} [NeZero T]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂)
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (r : Fin T → ℝ)
    (Dcal₂ : Fin n₂ → Fin T → Fin d → ℝ) (hatY : Fin T → Fin d → ℝ) :
    oscpEllRegion p₂ hp₂ hpn₂ S r Dcal₂ hatY =
      decoupledRegion (oscpEllStepRegion p₂ hp₂ hpn₂ S r Dcal₂ hatY) := by rfl

@[simp, grind =]
lemma mem_oscpEllRegion_iff {n₂ T d : ℕ} [NeZero T]
    {p₂ : ℕ} {hp₂ : 1 ≤ p₂} {hpn₂ : p₂ ≤ n₂}
    {S : Fin T → Matrix (Fin d) (Fin d) ℝ} {r : Fin T → ℝ}
    {Dcal₂ : Fin n₂ → Fin T → Fin d → ℝ} {hatY y : Fin T → Fin d → ℝ} :
    y ∈ oscpEllRegion p₂ hp₂ hpn₂ S r Dcal₂ hatY ↔
      ∀ t : Fin T, ellipsoidNorm (S t) (y t - hatY t) ≤
        oscpSeriesQuantile p₂ hp₂ hpn₂ r (fun j ↦ ellipsoidResidualSeries S (Dcal₂ j)) + r t := by
  simp [oscpEllRegion_def]

/-- Exact agreement between `oscpEllRegion` and `icpRegion` induced by `oscpEllScore S r`. -/
theorem oscpEllRegion_eq_icpRegion {n₂ T d : ℕ} [NeZero T]
    {ε : ℝ} (hε : ε < 1) (hp₂ : conformalRank ε n₂ ≤ n₂)
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (r : Fin T → ℝ)
    (Dcal₂ : Fin n₂ → Fin T → Fin d → ℝ) (hatY : Fin T → Fin d → ℝ) :
    oscpEllRegion (conformalRank ε n₂) (one_le_conformalRank hε) hp₂ S r Dcal₂ hatY =
      icpRegion ε (oscpEllScore S r) Dcal₂ hatY := by
  ext y
  rw [mem_oscpEllRegion_iff, icpRegion_of_le hε hp₂, Set.mem_ofPred_eq, oscpEllScore_le_iff,
    oscpSeriesQuantile_def]
  simp only [oscpEllScore_def, residualSeq_apply]

private lemma isClosed_oscpEllStepRegion {n₂ T d : ℕ} [NeZero T]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂)
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (r : Fin T → ℝ)
    (Dcal₂ : Fin n₂ → Fin T → Fin d → ℝ) (hatY : Fin T → Fin d → ℝ) (t : Fin T) :
    IsClosed (oscpEllStepRegion p₂ hp₂ hpn₂ S r Dcal₂ hatY t) := by
  rw [oscpEllStepRegion_def]
  exact isClosed_le ((continuous_ellipsoidNorm (S t)).comp (continuous_id.sub continuous_const))
    continuous_const

private lemma oscpEllStepRegion_nonempty {n₂ T d : ℕ} [NeZero T]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂)
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (r : Fin T → ℝ)
    (Dcal₂ : Fin n₂ → Fin T → Fin d → ℝ) (hatY : Fin T → Fin d → ℝ) (t : Fin T) :
    (oscpEllStepRegion p₂ hp₂ hpn₂ S r Dcal₂ hatY t).Nonempty :=
  ⟨hatY t, by
    rw [mem_oscpEllStepRegion_iff, sub_self, ellipsoidNorm_zero, ← oscpSeriesCalibratedRadii_apply]
    exact oscpSeriesCalibratedRadii_nonneg p₂ hp₂ hpn₂ r
      (fun j s ↦ ellipsoidResidualSeries_nonneg S (Dcal₂ j) s) t⟩

/-- When `S t` is positive definite, the step region `oscpEllStepRegion` at step `t` is bounded. -/
theorem isBounded_oscpEllStepRegion {n₂ T d : ℕ} [NeZero T]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂)
    {S : Fin T → Matrix (Fin d) (Fin d) ℝ} {t : Fin T} (hSt : (S t).PosDef)
    (r : Fin T → ℝ) (Dcal₂ : Fin n₂ → Fin T → Fin d → ℝ) (hatY : Fin T → Fin d → ℝ) :
    Bornology.IsBounded (oscpEllStepRegion p₂ hp₂ hpn₂ S r Dcal₂ hatY t) := by
  let _ : Fact (S t).PosDef := ⟨hSt⟩
  rw [oscpEllStepRegion_def, closedBall_ellipsoidNorm_eq_image (S := S t),
    show (EllipsoidVec.toVec (S := S t)) =
      ⇑(ellipsoidVecContinuousLinearEquiv (S t)).toContinuousLinearMap by funext x; simp]
  exact (ellipsoidVecContinuousLinearEquiv (S t)).toContinuousLinearMap.lipschitzWith
    |>.isBounded_image Metric.isBounded_closedBall

/-- When `S t` is positive definite, the step region `oscpEllStepRegion` at step `t` is convex. -/
theorem convex_oscpEllStepRegion {n₂ T d : ℕ} [NeZero T]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂)
    {S : Fin T → Matrix (Fin d) (Fin d) ℝ} {t : Fin T} (hSt : (S t).PosDef)
    (r : Fin T → ℝ) (Dcal₂ : Fin n₂ → Fin T → Fin d → ℝ) (hatY : Fin T → Fin d → ℝ) :
    Convex ℝ (oscpEllStepRegion p₂ hp₂ hpn₂ S r Dcal₂ hatY t) := by
  let _ : Fact (S t).PosDef := ⟨hSt⟩
  rw [oscpEllStepRegion_def, closedBall_ellipsoidNorm_eq_image (S := S t),
    show (EllipsoidVec.toVec (S := S t)) =
      ⇑(ellipsoidVecLinearEquiv (S t)).toLinearMap by funext x; simp]
  exact (convex_closedBall _ _).linear_image (ellipsoidVecLinearEquiv (S t)).toLinearMap

/-- Whenever every step matrix `S t` is positive definite, each per-step `oscpEllStepRegion` and
the full trajectory `oscpEllRegion` are closed, bounded, convex, and nonempty. -/
theorem oscpEllRegion_geometry {n₂ T d : ℕ} [NeZero T]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂)
    {S : Fin T → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ t : Fin T, (S t).PosDef)
    (r : Fin T → ℝ) (Dcal₂ : Fin n₂ → Fin T → Fin d → ℝ) (hatY : Fin T → Fin d → ℝ) :
    (∀ t : Fin T,
        IsClosed (oscpEllStepRegion p₂ hp₂ hpn₂ S r Dcal₂ hatY t) ∧
        Bornology.IsBounded (oscpEllStepRegion p₂ hp₂ hpn₂ S r Dcal₂ hatY t) ∧
        Convex ℝ (oscpEllStepRegion p₂ hp₂ hpn₂ S r Dcal₂ hatY t) ∧
        (oscpEllStepRegion p₂ hp₂ hpn₂ S r Dcal₂ hatY t).Nonempty) ∧
      IsClosed (oscpEllRegion p₂ hp₂ hpn₂ S r Dcal₂ hatY) ∧
      Bornology.IsBounded (oscpEllRegion p₂ hp₂ hpn₂ S r Dcal₂ hatY) ∧
      Convex ℝ (oscpEllRegion p₂ hp₂ hpn₂ S r Dcal₂ hatY) ∧
      (oscpEllRegion p₂ hp₂ hpn₂ S r Dcal₂ hatY).Nonempty := by
  refine ⟨fun t ↦ ⟨isClosed_oscpEllStepRegion p₂ hp₂ hpn₂ S r Dcal₂ hatY t,
    isBounded_oscpEllStepRegion p₂ hp₂ hpn₂ (hS t) r Dcal₂ hatY,
    convex_oscpEllStepRegion p₂ hp₂ hpn₂ (hS t) r Dcal₂ hatY,
    oscpEllStepRegion_nonempty p₂ hp₂ hpn₂ S r Dcal₂ hatY t⟩, ?_⟩
  rw [oscpEllRegion_def]
  refine ⟨isClosed_decoupledRegion fun t ↦
      isClosed_oscpEllStepRegion p₂ hp₂ hpn₂ S r Dcal₂ hatY t,
    isBounded_decoupledRegion fun t ↦
      isBounded_oscpEllStepRegion p₂ hp₂ hpn₂ (hS t) r Dcal₂ hatY,
    convex_decoupledRegion fun t ↦
      convex_oscpEllStepRegion p₂ hp₂ hpn₂ (hS t) r Dcal₂ hatY,
    ⟨hatY, mem_decoupledRegion_iff.mpr fun t ↦ ?_⟩⟩
  rw [mem_oscpEllStepRegion_iff, sub_self, ellipsoidNorm_zero, ← oscpSeriesCalibratedRadii_apply]
  exact oscpSeriesCalibratedRadii_nonneg p₂ hp₂ hpn₂ r
    (fun j s ↦ ellipsoidResidualSeries_nonneg S (Dcal₂ j) s) t

end EllipsoidRegions

/-! ### Finite-Sample Marginal Validity and Empirical Optimality of Adaptive `OSCP-Ell` -/

section AdaptiveValidityAndOptimality

private lemma oscpEll_validity_of_covEstimator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n₁ n₂ T d : ℕ} [NeZero T]
    {covEst : (Fin n₁ → Fin T → Fin d → ℝ) → Fin T → Matrix (Fin d) (Fin d) ℝ}
    (hCov_meas : Measurable fun p : (Fin n₁ → Fin T → Fin d → ℝ) × (Fin T → Fin d → ℝ) ↦
      ellipsoidResidualSeries (covEst p.1) p.2)
    {Dcal₁ : Ω → Fin n₁ → Fin T → Fin d → ℝ} {Dcal₂ : Ω → Fin n₂ → Fin T → Fin d → ℝ}
    {Ynew hatYnew : Ω → Fin T → Fin d → ℝ}
    (hDcal₁ : AEMeasurable Dcal₁ P) (hDcal₂ : AEMeasurable Dcal₂ P)
    (hRes : AEMeasurable (fun ω ↦ residualSeq (Ynew ω) (hatYnew ω)) P)
    (hExch : IsExchangeableCollection
      (fun ω ↦ Fin.append (Dcal₁ ω) (Fin.snoc (Dcal₂ ω) (residualSeq (Ynew ω) (hatYnew ω)))) P)
    {ε : ℝ} (hε : ε < 1)
    (hp₁ : conformalRank ε n₁ ≤ n₁) (hp₂ : conformalRank ε n₂ ≤ n₂) :
    (1 - ε ≤ P.real {ω | ∀ t : Fin T,
        Ynew ω t ∈ oscpEllStepRegion (conformalRank ε n₂) (one_le_conformalRank hε) hp₂
          (covEst (Dcal₁ ω))
          (oscpFastAlgo (conformalRank ε n₁) (one_le_conformalRank hε) hp₁
            (fun i ↦ ellipsoidResidualSeries (covEst (Dcal₁ ω)) (Dcal₁ ω i)))
          (Dcal₂ ω) (hatYnew ω) t}) ∧
      IsValidPredictor P ε
        (fun ω hatY ↦ oscpEllRegion (conformalRank ε n₂) (one_le_conformalRank hε) hp₂
          (covEst (Dcal₁ ω))
          (oscpFastAlgo (conformalRank ε n₁) (one_le_conformalRank hε) hp₁
            (fun i ↦ ellipsoidResidualSeries (covEst (Dcal₁ ω)) (Dcal₁ ω i)))
          (Dcal₂ ω) hatY)
        Ynew hatYnew := by
  let r_fn : (Fin n₁ → Fin T → Fin d → ℝ) → (Fin T → ℝ) := fun d₁ ↦
    oscpFastAlgo (conformalRank ε n₁) (one_le_conformalRank hε) hp₁
      (fun i ↦ ellipsoidResidualSeries (covEst d₁) (d₁ i))
  have hr_meas : Measurable r_fn :=
    (measurable_oscpFastAlgo _ _ _).comp
      (Measurable.of_eval fun i ↦ hCov_meas.comp (measurable_id.prodMk (measurable_pi_apply i)))
  let Φ : (Fin n₁ → Fin T → Fin d → ℝ) × (Fin T → Fin d → ℝ) → ℝ :=
    fun p ↦ oscpEllScore (covEst p.1) (r_fn p.1) p.2
  have hΦ : Measurable Φ :=
    measurable_oscpSeriesScore_pair.comp ((hr_meas.comp measurable_fst).prodMk hCov_meas)
  have hScoreExch := IsExchangeableCollection.splitCalTestScore hDcal₁ hDcal₂ hRes hExch hΦ
  have hS : AEMeasurable (fun ω (j : Fin n₂) ↦ Φ (Dcal₁ ω, Dcal₂ ω j)) P :=
    AEMeasurable.of_eval fun j ↦
      hΦ.comp_aemeasurable (hDcal₁.prodMk ((measurable_pi_apply j).comp_aemeasurable hDcal₂))
  have hSnew : AEMeasurable (fun ω ↦ Φ (Dcal₁ ω, residualSeq (Ynew ω) (hatYnew ω))) P :=
    hΦ.comp_aemeasurable (hDcal₁.prodMk hRes)
  have hValid : IsValidPredictor P ε
      (fun ω hatY ↦ oscpEllRegion (conformalRank ε n₂) (one_le_conformalRank hε) hp₂
        (covEst (Dcal₁ ω)) (r_fn (Dcal₁ ω)) (Dcal₂ ω) hatY) Ynew hatYnew := by
    rw [isValidPredictor_iff]
    simp only [oscpEllRegion_eq_icpRegion hε hp₂, icpRegion_of_le hε hp₂, Set.mem_ofPred_eq]
    exact icp_score_validity hS hSnew hScoreExch hε hp₂
  exact ⟨isValidPredictor_decoupled_iff.mp (by simpa only [oscpEllRegion_def] using hValid),
    hValid⟩

/-- End-to-end $(1 - \varepsilon)$ marginal validity of adaptive `OSCP-Ell` with uncentered
per-step regularized empirical covariances `stepEmpiricalRegCov δ` ($\delta > 0$) and
`oscpFastAlgo` fitted jointly on $D_{\mathrm{cal}, 1}$. -/
theorem oscpEll_validity_fastAlgo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n₁ n₂ T d : ℕ} [NeZero T] {δ : ℝ} (hδ : 0 < δ)
    {Dcal₁ : Ω → Fin n₁ → Fin T → Fin d → ℝ} {Dcal₂ : Ω → Fin n₂ → Fin T → Fin d → ℝ}
    {Ynew hatYnew : Ω → Fin T → Fin d → ℝ}
    (hDcal₁ : AEMeasurable Dcal₁ P) (hDcal₂ : AEMeasurable Dcal₂ P)
    (hRes : AEMeasurable (fun ω ↦ residualSeq (Ynew ω) (hatYnew ω)) P)
    (hExch : IsExchangeableCollection
      (fun ω ↦ Fin.append (Dcal₁ ω) (Fin.snoc (Dcal₂ ω) (residualSeq (Ynew ω) (hatYnew ω)))) P)
    {ε : ℝ} (hε : ε < 1)
    (hp₁ : conformalRank ε n₁ ≤ n₁) (hp₂ : conformalRank ε n₂ ≤ n₂) :
    (1 - ε ≤ P.real {ω | ∀ t : Fin T,
        Ynew ω t ∈ oscpEllStepRegion (conformalRank ε n₂) (one_le_conformalRank hε) hp₂
          (stepEmpiricalRegCov δ (Dcal₁ ω))
          (oscpFastAlgo (conformalRank ε n₁) (one_le_conformalRank hε) hp₁
            (fun i ↦ ellipsoidResidualSeries (stepEmpiricalRegCov δ (Dcal₁ ω)) (Dcal₁ ω i)))
          (Dcal₂ ω) (hatYnew ω) t}) ∧
      IsValidPredictor P ε
        (fun ω hatY ↦ oscpEllRegion (conformalRank ε n₂) (one_le_conformalRank hε) hp₂
          (stepEmpiricalRegCov δ (Dcal₁ ω))
          (oscpFastAlgo (conformalRank ε n₁) (one_le_conformalRank hε) hp₁
            (fun i ↦ ellipsoidResidualSeries (stepEmpiricalRegCov δ (Dcal₁ ω)) (Dcal₁ ω i)))
          (Dcal₂ ω) hatY)
        Ynew hatYnew :=
  oscpEll_validity_of_covEstimator (measurable_ellipsoidResidualSeries_stepEmpiricalRegCov hδ)
    hDcal₁ hDcal₂ hRes hExch hε hp₁ hp₂

/-- End-to-end $(1 - \varepsilon)$ marginal validity of adaptive `OSCP-Ell` with mean-centered
per-step regularized empirical covariances `stepEmpiricalCenteredRegCov δ` ($\delta > 0$) and
`oscpFastAlgo` fitted jointly on $D_{\mathrm{cal}, 1}$. -/
theorem oscpEll_centered_validity_fastAlgo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n₁ n₂ T d : ℕ} [NeZero T] {δ : ℝ} (hδ : 0 < δ)
    {Dcal₁ : Ω → Fin n₁ → Fin T → Fin d → ℝ} {Dcal₂ : Ω → Fin n₂ → Fin T → Fin d → ℝ}
    {Ynew hatYnew : Ω → Fin T → Fin d → ℝ}
    (hDcal₁ : AEMeasurable Dcal₁ P) (hDcal₂ : AEMeasurable Dcal₂ P)
    (hRes : AEMeasurable (fun ω ↦ residualSeq (Ynew ω) (hatYnew ω)) P)
    (hExch : IsExchangeableCollection
      (fun ω ↦ Fin.append (Dcal₁ ω) (Fin.snoc (Dcal₂ ω) (residualSeq (Ynew ω) (hatYnew ω)))) P)
    {ε : ℝ} (hε : ε < 1)
    (hp₁ : conformalRank ε n₁ ≤ n₁) (hp₂ : conformalRank ε n₂ ≤ n₂) :
    (1 - ε ≤ P.real {ω | ∀ t : Fin T,
        Ynew ω t ∈ oscpEllStepRegion (conformalRank ε n₂) (one_le_conformalRank hε) hp₂
          (stepEmpiricalCenteredRegCov δ (Dcal₁ ω))
          (oscpFastAlgo (conformalRank ε n₁) (one_le_conformalRank hε) hp₁
            (fun i ↦ ellipsoidResidualSeries
              (stepEmpiricalCenteredRegCov δ (Dcal₁ ω)) (Dcal₁ ω i)))
          (Dcal₂ ω) (hatYnew ω) t}) ∧
      IsValidPredictor P ε
        (fun ω hatY ↦ oscpEllRegion (conformalRank ε n₂) (one_le_conformalRank hε) hp₂
          (stepEmpiricalCenteredRegCov δ (Dcal₁ ω))
          (oscpFastAlgo (conformalRank ε n₁) (one_le_conformalRank hε) hp₁
            (fun i ↦ ellipsoidResidualSeries
              (stepEmpiricalCenteredRegCov δ (Dcal₁ ω)) (Dcal₁ ω i)))
          (Dcal₂ ω) hatY)
        Ynew hatYnew :=
  oscpEll_validity_of_covEstimator
    (measurable_ellipsoidResidualSeries_stepEmpiricalCenteredRegCov hδ)
    hDcal₁ hDcal₂ hRes hExch hε hp₁ hp₂

private lemma oscpEll_empirical_quantile_eq_zero_aux {n₁ T d : ℕ} [NeZero T]
    (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (Dcal₁ : Fin n₁ → Fin T → Fin d → ℝ) :
    oscpSeriesQuantile p₁ hp₁ hpn₁
      (oscpFastAlgo p₁ hp₁ hpn₁ (fun i ↦ ellipsoidResidualSeries S (Dcal₁ i)))
      (fun i ↦ ellipsoidResidualSeries S (Dcal₁ i)) = 0 := by
  obtain ⟨_, hOpt⟩ :=
    exists_isMilpOptimal_oscpFastAlgo p₁ hp₁ hpn₁ (fun i ↦ ellipsoidResidualSeries S (Dcal₁ i))
  exact oscpSeriesQuantile_eq_zero_of_isMilpOptimal hp₁ hpn₁ hOpt

/-- Empirical quantile vanishing and bounded convex ellipsoidal region recovery for `OSCP-Ell`
under positive-definite step covariance matrices `S`: calibrating on $D_{\mathrm{cal}, 1}$ with
`oscpFastAlgo` yields $R^{[p_1]} = 0$, recovers `{y | ellipsoidNorm (S t) (y - hatY t) ≤ rStar t}`
at every step `t`, and produces a bounded convex trajectory region. -/
theorem oscpEll_empirical_region_eq {n₁ T d : ℕ} [NeZero T]
    (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    {S : Fin T → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ t : Fin T, (S t).PosDef)
    (Dcal₁ : Fin n₁ → Fin T → Fin d → ℝ) (hatY : Fin T → Fin d → ℝ) :
    let rStar := oscpFastAlgo p₁ hp₁ hpn₁ (fun i ↦ ellipsoidResidualSeries S (Dcal₁ i))
    oscpSeriesQuantile p₁ hp₁ hpn₁ rStar (fun i ↦ ellipsoidResidualSeries S (Dcal₁ i)) = 0 ∧
      (∀ t : Fin T, oscpEllStepRegion p₁ hp₁ hpn₁ S rStar Dcal₁ hatY t =
        {y | ellipsoidNorm (S t) (y - hatY t) ≤ rStar t}) ∧
      oscpEllRegion p₁ hp₁ hpn₁ S rStar Dcal₁ hatY =
        decoupledRegion (fun t ↦ {y | ellipsoidNorm (S t) (y - hatY t) ≤ rStar t}) ∧
      Bornology.IsBounded (oscpEllRegion p₁ hp₁ hpn₁ S rStar Dcal₁ hatY) ∧
      Convex ℝ (oscpEllRegion p₁ hp₁ hpn₁ S rStar Dcal₁ hatY) := by
  dsimp only
  let rStar := oscpFastAlgo p₁ hp₁ hpn₁ (fun i ↦ ellipsoidResidualSeries S (Dcal₁ i))
  have hq : oscpSeriesQuantile p₁ hp₁ hpn₁ rStar
      (fun i ↦ ellipsoidResidualSeries S (Dcal₁ i)) = 0 :=
    oscpEll_empirical_quantile_eq_zero_aux p₁ hp₁ hpn₁ S Dcal₁
  have hstep : ∀ t : Fin T,
      oscpEllStepRegion p₁ hp₁ hpn₁ S rStar Dcal₁ hatY t =
        {y | ellipsoidNorm (S t) (y - hatY t) ≤ rStar t} := fun t ↦ by
    rw [oscpEllStepRegion_def, oscpSeriesCalibratedRadii_apply, hq, zero_add]
  have hgeom := (oscpEllRegion_geometry p₁ hp₁ hpn₁ hS rStar Dcal₁ hatY).2
  refine ⟨hq, hstep, ?_, hgeom.2.1, hgeom.2.2.1⟩
  rw [oscpEllRegion_def]; congr 1; funext t; exact hstep t

/-- Empirical average-radius minimization for `OSCP-Ell`: for positive-definite step covariance
matrices `S`, `oscpFastAlgo` yields a bounded convex empirical ellipsoidal region on
$D_{\mathrm{cal}, 1}$ whose `averageRadius` is the least among all inductive conformal predictors
`icpRegion` on $D_{\mathrm{cal}, 1}$ of decoupled `S`-ellipsoid norm-ball shape. -/
theorem isLeast_averageRadius_empirical_oscpEll {n₁ T d : ℕ} [NeZero T]
    {ε : ℝ} (hε : ε < 1) (hp₁ : conformalRank ε n₁ ≤ n₁)
    {S : Fin T → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ t : Fin T, (S t).PosDef)
    (Dcal₁ : Fin n₁ → Fin T → Fin d → ℝ) :
    let p₁ := conformalRank ε n₁
    let rStar := oscpFastAlgo p₁ (one_le_conformalRank hε) hp₁
      (fun i ↦ ellipsoidResidualSeries S (Dcal₁ i))
    Bornology.IsBounded (oscpEllRegion p₁ (one_le_conformalRank hε) hp₁ S rStar Dcal₁ 0) ∧
      Convex ℝ (oscpEllRegion p₁ (one_le_conformalRank hε) hp₁ S rStar Dcal₁ 0) ∧
      IsLeast
        {avg : ℝ | ∃ (A : (Fin T → Fin d → ℝ) → ℝ) (r : Fin T → ℝ),
          (∀ hatY : Fin T → Fin d → ℝ, icpRegion ε A Dcal₁ hatY =
            decoupledRegion fun t ↦ {y | ellipsoidNorm (S t) (y - hatY t) ≤ r t}) ∧
          avg = averageRadius r}
        (averageRadius rStar) := by
  classical
  dsimp only
  let p₁ := conformalRank ε n₁
  let e : Fin n₁ → Fin T → ℝ := fun i ↦ ellipsoidResidualSeries S (Dcal₁ i)
  let rStar := oscpFastAlgo p₁ (one_le_conformalRank hε) hp₁ e
  have hreg := oscpEll_empirical_region_eq p₁ (one_le_conformalRank hε) hp₁ hS Dcal₁
  have hgeom0 := hreg 0
  refine ⟨hgeom0.2.2.2.1, hgeom0.2.2.2.2, ⟨⟨oscpEllScore S rStar, rStar, fun hatY ↦ ?_, rfl⟩, ?_⟩⟩
  · rw [← oscpEllRegion_eq_icpRegion hε hp₁ S rStar Dcal₁ hatY]
    exact (hreg hatY).2.2.1
  · rintro _ ⟨A, r, hA_eq, rfl⟩
    obtain ⟨bStar, hOpt⟩ := exists_isMilpOptimal_oscpFastAlgo p₁ (one_le_conformalRank hε) hp₁ e
    have hcal : Dcal₁ = fun j ↦ residualSeq (Dcal₁ j) (0 : Fin T → Fin d → ℝ) := by
      ext j t k; simp
    have hcard_icp := card_cal_mem_icpRegion_ge hε hp₁ A Dcal₁ (fun _ ↦ 0)
    have hfilter_eq :
        (Finset.univ.filter fun i : Fin n₁ ↦
          Dcal₁ i ∈ icpRegion ε A (fun j ↦ residualSeq (Dcal₁ j) 0) 0) =
          Finset.univ.filter fun i : Fin n₁ ↦ ∀ t : Fin T, e i t ≤ r t := by
      ext i
      rw [← hcal, hA_eq 0]
      simp [e]
    have hcard' : p₁ ≤ (Finset.univ.filter fun i : Fin n₁ ↦ ∀ t : Fin T, e i t ≤ r t).card := by
      simpa only [Finset.filter_congr_decidable, ← hfilter_eq] using hcard_icp
    obtain ⟨b, hb⟩ := (exists_isMilpFeasible_iff_card_ge e p₁ r).mpr hcard'
    exact averageRadius_le_iff_milpObjective_le.mpr ((isMilpOptimal_iff.mp hOpt).2 r b hb)

end AdaptiveValidityAndOptimality

/-! ### Joint Multi-Dimensional Temporally Correlated Stochastic Non-Vacuity Model -/

section JointNonVacuity

private def correlatedTraj2D (u₁ u₂ : ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun t k ↦ if t = 0 then (if k = 0 then u₁ else u₂) else (if k = 0 then u₁ + u₂ else u₁ - u₂)

private lemma measurable_correlatedTraj2D :
    Measurable fun q : ℝ × ℝ ↦ correlatedTraj2D q.1 q.2 := by
  refine Measurable.of_eval fun t ↦ Measurable.of_eval fun k ↦ ?_
  by_cases ht : t = 0 <;> by_cases hk : k = 0 <;> simp only [correlatedTraj2D, ht, hk, ↓reduceIte]
  · exact measurable_fst
  · exact measurable_snd
  · exact measurable_fst.add measurable_snd
  · exact measurable_fst.sub measurable_snd

/-- Coordinate-to-Euclidean trajectory lift `Fin 2 → Fin 2 → ℝ` to
`Fin 2 → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def toEuclidTraj2D (y : Fin 2 → Fin 2 → ℝ) :
    Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun t ↦ WithLp.toLp 2 (y t)

private lemma measurable_toEuclidTraj2D : Measurable toEuclidTraj2D :=
  (continuous_pi fun t ↦ (PiLp.continuous_toLp 2 _).comp (continuous_apply t)).measurable

private lemma unitCubeMeasure_coord_mem_Icc (idx : Fin 5) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ProbabilityTheory.unitCubeMeasure (Fin 5) {u : Fin 5 → ℝ | u idx ∈ Set.Icc a b} ≠ 0 := by
  have h_eq : {u : Fin 5 → ℝ | u idx ∈ Set.Icc a b} =
      Set.univ.pi (fun j : Fin 5 ↦ if j = idx then Set.Icc a b else Set.univ) := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun hu j ↦ by split_ifs with hj <;> [exact hj ▸ hu; trivial],
      fun hu ↦ by simpa using hu idx⟩
  rw [h_eq, ProbabilityTheory.unitCubeMeasure_univ_pi]
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
  split_ifs with hj
  · rw [Set.inter_eq_left.mpr (Set.Icc_subset_Icc ha hb), Real.volume_Icc]
    exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)
  · rw [Set.univ_inter, Real.volume_Icc]; norm_num

/-- Joint intended-domain non-vacuity witness: on a continuous $2$-dimensional ($d = 2$), $2$-step
($T = 2$) stochastic trajectory model with $n_1 = 2$, $n_2 = 2$, and $\varepsilon = 1 / 2$, there
exists a probability space carrying measurable trajectories `(Dcal₁, Dcal₂, Ynew, hatYnew)` with
$\mathrm{conformalRank}(1 / 2, 2) = 2$, $5$-trajectory exchangeability, genuine temporal
dependence across horizon steps (`¬ IndepFun`), Euclidean `OSCP-l₂` validity and empirical
`IsLeast` average-radius optimality, and adaptive `OSCP-Ell` validity with positive-definite
per-step empirical covariance matrices. -/
theorem exists_joint_oscp_and_oscpEll_timeSeries :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Dcal₁ Dcal₂ : Ω → Fin 2 → Fin 2 → Fin 2 → ℝ)
      (Ynew hatYnew : Ω → Fin 2 → Fin 2 → ℝ),
      let ε : ℝ := 1 / 2
      have hε : ε < 1 := by norm_num
      have hp : conformalRank ε 2 ≤ 2 := by rw [conformalRank_le_self_iff]; norm_num [ε]
      conformalRank ε 2 = 2 ∧
      IsExchangeableCollection
        (fun ω ↦ Fin.append (Dcal₁ ω) (Fin.snoc (Dcal₂ ω) (residualSeq (Ynew ω) (hatYnew ω)))) P ∧
      ¬ ProbabilityTheory.IndepFun
          (fun ω ↦ residualSeq (Ynew ω) (hatYnew ω) 0)
          (fun ω ↦ residualSeq (Ynew ω) (hatYnew ω) 1) P ∧
      IsValidPredictor P ε
        (fun ω hatY ↦ oscpRegion (conformalRank ε 2) (one_le_conformalRank hε) hp
          (oscpFastAlgo (conformalRank ε 2) (one_le_conformalRank hε) hp
            (fun i ↦ normedResidualSeries (toEuclidTraj2D (Dcal₁ ω i))))
          (fun j ↦ toEuclidTraj2D (Dcal₂ ω j)) hatY)
        (fun ω ↦ toEuclidTraj2D (Ynew ω))
        (fun ω ↦ toEuclidTraj2D (hatYnew ω)) ∧
      (∀ ω : Ω, IsLeast
        {avg : ℝ | ∃ (A : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → ℝ) (r : Fin 2 → ℝ),
          (∀ hatY, icpRegion ε A (fun i ↦ toEuclidTraj2D (Dcal₁ ω i)) hatY =
            normBallProduct hatY r) ∧
          avg = averageRadius r}
        (averageRadius (oscpFastAlgo (conformalRank ε 2) (one_le_conformalRank hε) hp
          (fun i ↦ normedResidualSeries (toEuclidTraj2D (Dcal₁ ω i)))))) ∧
      (∀ (ω : Ω) (t : Fin 2), (stepEmpiricalCenteredRegCov 1 (Dcal₁ ω) t).PosDef) ∧
      IsValidPredictor P ε
        (fun ω hatY ↦ oscpEllRegion (conformalRank ε 2) (one_le_conformalRank hε) hp
          (stepEmpiricalCenteredRegCov 1 (Dcal₁ ω))
          (oscpFastAlgo (conformalRank ε 2) (one_le_conformalRank hε) hp
            (fun i ↦ ellipsoidResidualSeries
              (stepEmpiricalCenteredRegCov 1 (Dcal₁ ω)) (Dcal₁ ω i)))
          (Dcal₂ ω) hatY)
        Ynew hatYnew := by
  let μ : Measure (Fin 5 → ℝ) := ProbabilityTheory.unitCubeMeasure (Fin 5)
  let Ω := (Fin 5 → ℝ) × (Fin 5 → ℝ)
  let P : Measure Ω := μ.prod μ
  let X : Ω → Fin 5 → Fin 2 → Fin 2 → ℝ := fun ω k ↦ correlatedTraj2D (ω.1 k) (ω.2 k)
  have hX_meas : Measurable X := by
    refine Measurable.of_eval fun k ↦ ?_
    change Measurable ((fun q : ℝ × ℝ ↦ correlatedTraj2D q.1 q.2) ∘
      fun ω : Ω ↦ (ω.1 k, ω.2 k))
    exact measurable_correlatedTraj2D.comp
      (((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd))
  have hX_exch : IsExchangeableCollection X P := by
    rw [isExchangeableCollection_iff]; intro σ
    let permVec : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fun v k ↦ v (σ k)
    have hperm_meas : Measurable permVec := Measurable.of_eval fun k ↦ measurable_pi_apply (σ k)
    have hμ_perm : Measure.map permVec μ = μ := by
      simpa [permVec, μ] using ProbabilityTheory.isExchangeable_id_unitCubeMeasure (Fin 5) σ
    have hprod_perm : Measure.map (Prod.map permVec permVec) P = P := by
      rw [← Measure.map_prod_map μ μ hperm_meas hperm_meas, hμ_perm]
    have hcomp : (fun ω k ↦ X ω (σ k)) = X ∘ Prod.map permVec permVec := rfl
    rw [hcomp, ← Measure.map_map hX_meas (hperm_meas.prodMap hperm_meas), hprod_perm]
  let Dcal₁ : Ω → Fin 2 → Fin 2 → Fin 2 → ℝ := fun ω i ↦ X ω (Fin.castAdd 3 i)
  let Dcal₂ : Ω → Fin 2 → Fin 2 → Fin 2 → ℝ := fun ω j ↦ X ω (Fin.natAdd 2 j.castSucc)
  let Ynew : Ω → Fin 2 → Fin 2 → ℝ := fun ω ↦ X ω (Fin.last 4)
  let hatYnew : Ω → Fin 2 → Fin 2 → ℝ := fun _ ↦ 0
  have hDcal₁ : Measurable Dcal₁ :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply (Fin.castAdd 3 i)).comp hX_meas
  have hDcal₂ : Measurable Dcal₂ :=
    Measurable.of_eval fun j ↦ (measurable_pi_apply (Fin.natAdd 2 j.castSucc)).comp hX_meas
  have hRes_eq : (fun ω ↦ residualSeq (Ynew ω) (hatYnew ω)) = Ynew := by
    ext ω t k; simp [Ynew, hatYnew]
  have hYnew : Measurable Ynew := (measurable_pi_apply (Fin.last 4)).comp hX_meas
  have hAppendEq :
      (fun ω ↦ Fin.append (Dcal₁ ω) (Fin.snoc (Dcal₂ ω) (residualSeq (Ynew ω) (hatYnew ω)))) =
        X := by
    ext ω k t coord; rw [congr_fun hRes_eq ω]
    refine Fin.addCases (fun i ↦ by simp [Dcal₁]) (fun m ↦ Fin.lastCases ?_ (fun j ↦ ?_) m) k
    · rw [Fin.append_right, Fin.snoc_last]; simp [Ynew]
    · simp [Dcal₂]
  have hSplitExch : IsExchangeableCollection
      (fun ω ↦ Fin.append (Dcal₁ ω) (Fin.snoc (Dcal₂ ω) (residualSeq (Ynew ω) (hatYnew ω)))) P := by
    rwa [hAppendEq]
  have hRank : conformalRank (1 / 2 : ℝ) 2 = 2 := by
    rw [conformalRank_def]
    exact (Nat.ceil_eq_iff (by positivity)).mpr (by norm_num)
  have hp : conformalRank (1 / 2 : ℝ) 2 ≤ 2 := hRank.le
  have hε : (1 / 2 : ℝ) < 1 := by norm_num
  have hNotIndep : ¬ ProbabilityTheory.IndepFun
      (fun ω ↦ residualSeq (Ynew ω) (hatYnew ω) 0)
      (fun ω ↦ residualSeq (Ynew ω) (hatYnew ω) 1) P := by
    intro hIndep
    let A₀ : Set (Fin 2 → ℝ) :=
      {y | y 0 ∈ Set.Icc (0 : ℝ) (1 / 3) ∧ y 1 ∈ Set.Icc (0 : ℝ) (1 / 3)}
    let A₁ : Set (Fin 2 → ℝ) := {y | (1 : ℝ) ≤ y 0}
    have hA₀ : MeasurableSet A₀ :=
      (isClosed_Icc.preimage (continuous_apply 0)).measurableSet.inter
        (isClosed_Icc.preimage (continuous_apply 1)).measurableSet
    have hA₁ : MeasurableSet A₁ := (isClosed_Ici.preimage (continuous_apply 0)).measurableSet
    have hmul :=
      (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hIndep) A₀ A₁ hA₀ hA₁
    have hinter_empty :
        ((fun ω : Ω ↦ residualSeq (Ynew ω) (hatYnew ω) 0) ⁻¹' A₀) ∩
          ((fun ω : Ω ↦ residualSeq (Ynew ω) (hatYnew ω) 1) ⁻¹' A₁) = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
      intro h0 h1
      simp only [A₀, A₁, Set.mem_ofPred_eq, Set.mem_Icc, Ynew, hatYnew, X, correlatedTraj2D,
        residualSeq_apply, Pi.zero_apply, sub_zero] at h0 h1
      norm_num at h0 h1; linarith
    have hpre₀ :
        ((fun ω : Ω ↦ residualSeq (Ynew ω) (hatYnew ω) 0) ⁻¹' A₀) =
          {u : Fin 5 → ℝ | u (Fin.last 4) ∈ Set.Icc (0 : ℝ) (1 / 3)} ×ˢ
            {v : Fin 5 → ℝ | v (Fin.last 4) ∈ Set.Icc (0 : ℝ) (1 / 3)} := by
      ext ω; rw [Set.mem_preimage, Set.mem_prod]; simp [A₀, Ynew, hatYnew, X, correlatedTraj2D]
    have hsub₁ :
        {u : Fin 5 → ℝ | u (Fin.last 4) ∈ Set.Icc (1 / 2 : ℝ) 1} ×ˢ
          {v : Fin 5 → ℝ | v (Fin.last 4) ∈ Set.Icc (1 / 2 : ℝ) 1} ⊆
          (fun ω : Ω ↦ residualSeq (Ynew ω) (hatYnew ω) 1) ⁻¹' A₁ := by
      intro ω hω
      simp only [Set.mem_prod, Set.mem_ofPred_eq, Set.mem_Icc] at hω
      simp only [Set.mem_preimage, A₁, Set.mem_ofPred_eq, Ynew, hatYnew, X, correlatedTraj2D,
        residualSeq_apply, Pi.zero_apply, sub_zero]
      norm_num at hω ⊢; linarith
    have hP₀_ne : P ((fun ω : Ω ↦ residualSeq (Ynew ω) (hatYnew ω) 0) ⁻¹' A₀) ≠ 0 := by
      rw [hpre₀, Measure.prod_prod]
      have h13 := unitCubeMeasure_coord_mem_Icc (Fin.last 4)
        (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num)
      exact mul_ne_zero h13 h13
    have hP₁_ne : P ((fun ω : Ω ↦ residualSeq (Ynew ω) (hatYnew ω) 1) ⁻¹' A₁) ≠ 0 := by
      have h12 := unitCubeMeasure_coord_mem_Icc (Fin.last 4)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (le_refl 1)
      have hprod_ne : P ({u : Fin 5 → ℝ | u (Fin.last 4) ∈ Set.Icc (1 / 2 : ℝ) 1} ×ˢ
          {v : Fin 5 → ℝ | v (Fin.last 4) ∈ Set.Icc (1 / 2 : ℝ) 1}) ≠ 0 := by
        rw [Measure.prod_prod]; exact mul_ne_zero h12 h12
      exact fun h0 ↦ hprod_ne (measure_mono_null hsub₁ h0)
    rw [hinter_empty, measure_empty] at hmul
    exact mul_ne_zero hP₀_ne hP₁_ne hmul.symm
  have hEuclidExch : IsExchangeableCollection
      (fun ω ↦ Fin.append (fun i ↦ toEuclidTraj2D (Dcal₁ ω i))
        (Fin.snoc (fun j ↦ toEuclidTraj2D (Dcal₂ ω j))
          (residualSeq (toEuclidTraj2D (Ynew ω)) (toEuclidTraj2D (hatYnew ω))))) P := by
    have hMap := hX_exch.map hX_meas.aemeasurable measurable_toEuclidTraj2D
    have hEq :
        (fun ω ↦ Fin.append (fun i ↦ toEuclidTraj2D (Dcal₁ ω i))
          (Fin.snoc (fun j ↦ toEuclidTraj2D (Dcal₂ ω j))
            (residualSeq (toEuclidTraj2D (Ynew ω)) (toEuclidTraj2D (hatYnew ω))))) =
          fun ω k ↦ toEuclidTraj2D (X ω k) := by
      ext ω k t coord
      refine Fin.addCases (fun i ↦ by simp [toEuclidTraj2D, Dcal₁])
        (fun m ↦ Fin.lastCases ?_ (fun j ↦ ?_) m) k
      · rw [Fin.append_right, Fin.snoc_last]; simp [toEuclidTraj2D, Ynew, hatYnew]
      · simp [toEuclidTraj2D, Dcal₂]
    rwa [hEq]
  have hDcal₁_euclid : AEMeasurable (fun ω i ↦ toEuclidTraj2D (Dcal₁ ω i)) P :=
    (Measurable.of_eval fun i ↦
      measurable_toEuclidTraj2D.comp ((measurable_pi_apply i).comp hDcal₁)).aemeasurable
  have hDcal₂_euclid : AEMeasurable (fun ω j ↦ toEuclidTraj2D (Dcal₂ ω j)) P :=
    (Measurable.of_eval fun j ↦
      measurable_toEuclidTraj2D.comp ((measurable_pi_apply j).comp hDcal₂)).aemeasurable
  have hRes_euclid : AEMeasurable
      (fun ω ↦ residualSeq (toEuclidTraj2D (Ynew ω)) (toEuclidTraj2D (hatYnew ω))) P := by
    have hEq : (fun ω ↦ residualSeq (toEuclidTraj2D (Ynew ω)) (toEuclidTraj2D (hatYnew ω))) =
        fun ω ↦ toEuclidTraj2D (Ynew ω) := by ext ω t coord; simp [toEuclidTraj2D, hatYnew]
    rw [hEq]; exact (measurable_toEuclidTraj2D.comp hYnew).aemeasurable
  have hValidL2 :=
    (oscp_validity_fastAlgo hDcal₁_euclid hDcal₂_euclid hRes_euclid hEuclidExch hε hp hp).2
  have hValidEll :=
    (oscpEll_centered_validity_fastAlgo (by norm_num : (0 : ℝ) < 1)
      hDcal₁.aemeasurable hDcal₂.aemeasurable
      (by rw [hRes_eq]; exact hYnew.aemeasurable) hSplitExch hε hp hp).2
  exact ⟨Ω, inferInstance, P, inferInstance, Dcal₁, Dcal₂, Ynew, hatYnew,
    hRank, hSplitExch, hNotIndep, hValidL2,
    fun ω ↦ isLeast_averageRadius_empirical_cp_region_fastAlgo hε hp
      (fun i ↦ toEuclidTraj2D (Dcal₁ ω i)),
    fun ω t ↦ posDef_stepEmpiricalCenteredRegCov (by norm_num : (0 : ℝ) < 1) (Dcal₁ ω) t,
    hValidEll⟩

end JointNonVacuity

end Papers.arxiv_2511_02103

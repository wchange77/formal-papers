module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling Peng, Xiaohui Liu, Heng Lian,
   "Functional Adaptive Huber Linear Regression", arXiv:2409.11053,
   https://arxiv.org/abs/2409.11053, DOI: https://doi.org/10.1137/24m171125x. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.TraceClassSpectral
public import PaperLib.Statistics.Robust.HuberLoss

/-!
# Functional Adaptive Huber Linear Regression: Core Definitions and Estimator

Formalizes the saturated rate parameters $\check{\kappa} = \min(\kappa, 1)$,
$\check{r} = \min(r, 1/2)$, effective moment bound
$v_{\check{\kappa}} = v_\kappa^{(1+\check{\kappa})/(1+\kappa)}$, convergence rate $\omega_n$,
empirical and Rademacher covariance operators $\Gamma_n, \Gamma_{n,\sigma}$, Tikhonov-penalized
adaptive Huber estimator $\hat{f}$, and unified prediction-$L^2$ norm equivalence for
`arXiv:2409.11053` (`manuscript.tex`, Section 2).

## Main declarations

* `Papers.arxiv_2409_11053.flrCheckKappa`,
  `Papers.arxiv_2409_11053.flrCheckR`,
  `Papers.arxiv_2409_11053.flrMomentBound`,
  `Papers.arxiv_2409_11053.flrRate`: saturated exponents, effective moment constant,
  and convergence rate $\omega_n$.
* `Papers.arxiv_2409_11053.flrSampleCov`,
  `Papers.arxiv_2409_11053.flrRademacherCov`,
  `Papers.arxiv_2409_11053.flrHuberEstimator`: empirical covariance operator,
  Rademacher-symmetrized empirical covariance operator, and Tikhonov-penalized adaptive Huber
  estimator $\hat{f}$.
* `Papers.arxiv_2409_11053.norm_cfcSqrt_add_smul_equiv`: unified prediction-$L^2$ norm
  equivalence.

## Source correspondence

From `manuscript.tex` (`arXiv:2409.11053`):
* Lines 138–164: `flrHuberEstimator`, `flrSampleCov`, `flrRademacherCov`.
* Line 196: `norm_cfcSqrt_add_smul_equiv`, `flrCheckKappa`, `flrCheckR`, `flrMomentBound`.
*  (line 198): `flrRate`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.AdaptiveHuber Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2409_11053

/-! ### 1. Saturated exponents, effective moment bound, and convergence rate -/

section Parameters

/-- Saturated noise moment exponent $\check{\kappa} := \min(\kappa, 1)$. -/
noncomputable def flrCheckKappa (κ : ℝ) : ℝ := min κ 1

/-- Definitional formula for `flrCheckKappa`. -/
theorem flrCheckKappa_def (κ : ℝ) : flrCheckKappa κ = min κ 1 := rfl

/-- Saturated smoothness exponent $\check{r} := \min(r, 1/2)$. -/
noncomputable def flrCheckR (r : ℝ) : ℝ := min r (1 / 2)

/-- Definitional formula for `flrCheckR`. -/
theorem flrCheckR_def (r : ℝ) : flrCheckR r = min r (1 / 2) := rfl

/-- Effective saturated noise moment constant
$v_{\check{\kappa}} := v_\kappa^{(1 + \check{\kappa}) / (1 + \kappa)}$. -/
noncomputable def flrMomentBound (κ v : ℝ) : ℝ :=
  v ^ ((1 + flrCheckKappa κ) / (1 + κ))

/-- Definitional formula for `flrMomentBound`. -/
theorem flrMomentBound_def (κ v : ℝ) :
    flrMomentBound κ v = v ^ ((1 + flrCheckKappa κ) / (1 + κ)) := rfl

@[simp, grind =]
theorem flrCheckKappa_of_le_one {κ : ℝ} (hκ : κ ≤ 1) : flrCheckKappa κ = κ :=
  min_eq_left hκ

@[simp, grind =]
theorem flrCheckKappa_of_one_le {κ : ℝ} (hκ : 1 ≤ κ) : flrCheckKappa κ = 1 :=
  min_eq_right hκ

/-- Nonnegativity of `flrCheckKappa`. -/
theorem flrCheckKappa_nonneg {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ flrCheckKappa κ :=
  le_min hκ zero_le_one

/-- Positivity of `flrCheckKappa`. -/
theorem flrCheckKappa_pos {κ : ℝ} (hκ : 0 < κ) : 0 < flrCheckKappa κ :=
  lt_min hκ zero_lt_one

/-- Upper bound `flrCheckKappa κ ≤ 1`. -/
theorem flrCheckKappa_le_one (κ : ℝ) : flrCheckKappa κ ≤ 1 :=
  min_le_right κ 1

@[grind =]
theorem flrCheckR_of_le {r : ℝ} (hr : r ≤ 1 / 2) : flrCheckR r = r :=
  min_eq_left hr

@[grind =]
theorem flrCheckR_of_ge {r : ℝ} (hr : 1 / 2 ≤ r) : flrCheckR r = 1 / 2 :=
  min_eq_right hr

/-- Nonnegativity of `flrCheckR`. -/
theorem flrCheckR_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ flrCheckR r :=
  le_min hr (by norm_num)

/-- Upper bound `flrCheckR r ≤ 1 / 2`. -/
theorem flrCheckR_le_half (r : ℝ) : flrCheckR r ≤ 1 / 2 :=
  min_le_right r (1 / 2)

@[simp, grind =]
theorem flrMomentBound_of_le_one {κ : ℝ} (v : ℝ) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) :
    flrMomentBound κ v = v := by
  rw [flrMomentBound_def, flrCheckKappa_of_le_one hκ₁,
    div_self (by linarith : 1 + κ ≠ 0), Real.rpow_one]

/-- Evaluation of `flrMomentBound` for `1 ≤ κ`. -/
theorem flrMomentBound_of_one_le {κ v : ℝ} (hκ : 1 ≤ κ) :
    flrMomentBound κ v = v ^ (2 / (1 + κ)) := by
  rw [flrMomentBound_def, flrCheckKappa_of_one_le hκ]
  norm_num

/-- Nonnegativity of `flrMomentBound`. -/
theorem flrMomentBound_nonneg {κ v : ℝ} (hv : 0 ≤ v) : 0 ≤ flrMomentBound κ v :=
  Real.rpow_nonneg hv _

/-- Positivity of `flrMomentBound`. -/
theorem flrMomentBound_pos {κ v : ℝ} (hv : 0 < v) : 0 < flrMomentBound κ v :=
  Real.rpow_pos_of_pos hv _

/-- Target convergence rate
$\omega_n := \sqrt{v_{\check{\kappa}} \gamma^{1 - \check{\kappa}} \frac{\mathcal{N}(\lambda)}{n}}
+ \lambda^{\check{r} + 1/2} + v_{\check{\kappa}} \gamma^{-\check{\kappa}}$. -/
noncomputable def flrRate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Γ : H →L[ℝ] H) (n : ℕ) (lam γ κ v r : ℝ) : ℝ :=
  Real.sqrt (flrMomentBound κ v * γ ^ (1 - flrCheckKappa κ) * Γ.effectiveDimension lam / n) +
    lam ^ (flrCheckR r + 1 / 2) + flrMomentBound κ v * γ ^ (-flrCheckKappa κ)

/-- Definitional formula for `flrRate`. -/
theorem flrRate_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Γ : H →L[ℝ] H) (n : ℕ) (lam γ κ v r : ℝ) :
    flrRate Γ n lam γ κ v r =
      Real.sqrt (flrMomentBound κ v * γ ^ (1 - flrCheckKappa κ) * Γ.effectiveDimension lam / n) +
        lam ^ (flrCheckR r + 1 / 2) + flrMomentBound κ v * γ ^ (-flrCheckKappa κ) := rfl

section RateProps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Nonnegativity of `flrRate`. -/
theorem flrRate_nonneg (Γ : H →L[ℝ] H) (n : ℕ) (lam γ κ v r : ℝ)
    (hlam : 0 ≤ lam) (hγ : 0 ≤ γ) (hv : 0 ≤ v) :
    0 ≤ flrRate Γ n lam γ κ v r := by
  rw [flrRate_def]
  have h1 : 0 ≤ Real.sqrt (flrMomentBound κ v * γ ^ (1 - flrCheckKappa κ) *
      Γ.effectiveDimension lam / n) := Real.sqrt_nonneg _
  have h2 : 0 ≤ lam ^ (flrCheckR r + 1 / 2) := Real.rpow_nonneg hlam _
  have h3 : 0 ≤ flrMomentBound κ v * γ ^ (-flrCheckKappa κ) :=
    mul_nonneg (flrMomentBound_nonneg hv) (Real.rpow_nonneg hγ _)
  linarith

/-- Strict positivity of `flrRate` when `0 < lam`. -/
theorem flrRate_pos (Γ : H →L[ℝ] H) (n : ℕ) {lam γ κ v : ℝ} (r : ℝ)
    (hlam : 0 < lam) (hγ : 0 ≤ γ) (hv : 0 ≤ v) :
    0 < flrRate Γ n lam γ κ v r := by
  rw [flrRate_def]
  have h1 : 0 ≤ Real.sqrt (flrMomentBound κ v * γ ^ (1 - flrCheckKappa κ) *
      Γ.effectiveDimension lam / n) := Real.sqrt_nonneg _
  have h2 : 0 < lam ^ (flrCheckR r + 1 / 2) := Real.rpow_pos_of_pos hlam _
  have h3 : 0 ≤ flrMomentBound κ v * γ ^ (-flrCheckKappa κ) :=
    mul_nonneg (flrMomentBound_nonneg hv) (Real.rpow_nonneg hγ _)
  linarith

/-- Variance term is bounded by `flrRate`. -/
theorem sqrt_effDim_le_flrRate (Γ : H →L[ℝ] H) (n : ℕ) {lam γ κ v : ℝ} (r : ℝ)
    (hlam : 0 ≤ lam) (hγ : 0 ≤ γ) (hv : 0 ≤ v) :
    Real.sqrt (flrMomentBound κ v * γ ^ (1 - flrCheckKappa κ) * Γ.effectiveDimension lam / n) ≤
      flrRate Γ n lam γ κ v r := by
  rw [flrRate_def]
  have h2 : 0 ≤ lam ^ (flrCheckR r + 1 / 2) := Real.rpow_nonneg hlam _
  have h3 : 0 ≤ flrMomentBound κ v * γ ^ (-flrCheckKappa κ) :=
    mul_nonneg (flrMomentBound_nonneg hv) (Real.rpow_nonneg hγ _)
  linarith

/-- Regularization bias term is bounded by `flrRate`. -/
theorem lam_rpow_le_flrRate (Γ : H →L[ℝ] H) (n : ℕ) {lam γ κ v : ℝ} (r : ℝ)
    (hγ : 0 ≤ γ) (hv : 0 ≤ v) :
    lam ^ (flrCheckR r + 1 / 2) ≤ flrRate Γ n lam γ κ v r := by
  rw [flrRate_def]
  have h1 : 0 ≤ Real.sqrt (flrMomentBound κ v * γ ^ (1 - flrCheckKappa κ) *
      Γ.effectiveDimension lam / n) := Real.sqrt_nonneg _
  have h3 : 0 ≤ flrMomentBound κ v * γ ^ (-flrCheckKappa κ) :=
    mul_nonneg (flrMomentBound_nonneg hv) (Real.rpow_nonneg hγ _)
  linarith

/-- Huber truncation bias term is bounded by `flrRate`. -/
theorem huberBias_le_flrRate (Γ : H →L[ℝ] H) (n : ℕ) {lam γ κ v : ℝ} (r : ℝ) (hlam : 0 ≤ lam) :
    flrMomentBound κ v * γ ^ (-flrCheckKappa κ) ≤ flrRate Γ n lam γ κ v r := by
  rw [flrRate_def]
  have h1 : 0 ≤ Real.sqrt (flrMomentBound κ v * γ ^ (1 - flrCheckKappa κ) *
      Γ.effectiveDimension lam / n) := Real.sqrt_nonneg _
  have h2 : 0 ≤ lam ^ (flrCheckR r + 1 / 2) := Real.rpow_nonneg hlam _
  linarith

end RateProps

end Parameters

/-! ### 2. Empirical covariance operators and adaptive Huber estimator -/

section EmpiricalOperators

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Empirical covariance operator $\Gamma_n := n^{-1} \sum_{i=1}^n X_i \otimes X_i$ on $H$. -/
noncomputable def flrSampleCov {n : ℕ} (X : Fin n → Ω → H) (ω : Ω) : H →L[ℝ] H :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne ℝ (X i ω) (X i ω)

/-- Definitional formula for `flrSampleCov`. -/
theorem flrSampleCov_def {n : ℕ} (X : Fin n → Ω → H) (ω : Ω) :
    flrSampleCov X ω = (n : ℝ)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne ℝ (X i ω) (X i ω) :=
  rfl

/-- Rademacher-weighted empirical covariance operator
$\Gamma_{n,\sigma} := n^{-1} \sum_{i=1}^n \sigma_i (X_i \otimes X_i)$ on $H$. -/
noncomputable def flrRademacherCov {n : ℕ} (X : Fin n → Ω → H) (σ : Fin n → ℝ) (ω : Ω) :
    H →L[ℝ] H :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, σ i • InnerProductSpace.rankOne ℝ (X i ω) (X i ω)

/-- Definitional formula for `flrRademacherCov`. -/
theorem flrRademacherCov_def {n : ℕ} (X : Fin n → Ω → H) (σ : Fin n → ℝ) (ω : Ω) :
    flrRademacherCov X σ ω =
      (n : ℝ)⁻¹ • ∑ i : Fin n, σ i • InnerProductSpace.rankOne ℝ (X i ω) (X i ω) := rfl

@[simp, grind =]
theorem flrSampleCov_apply {n : ℕ} (X : Fin n → Ω → H) (ω : Ω) (f : H) :
    flrSampleCov X ω f = (n : ℝ)⁻¹ • ∑ i : Fin n, ⟪X i ω, f⟫_ℝ • X i ω := by
  simp [flrSampleCov_def, InnerProductSpace.rankOne_apply]

@[simp, grind =]
theorem flrRademacherCov_apply {n : ℕ} (X : Fin n → Ω → H) (σ : Fin n → ℝ) (ω : Ω) (f : H) :
    flrRademacherCov X σ ω f = (n : ℝ)⁻¹ • ∑ i : Fin n, (σ i * ⟪X i ω, f⟫_ℝ) • X i ω := by
  rw [flrRademacherCov_def, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, InnerProductSpace.rankOne_apply, smul_smul]

/-- Bilinear form of the empirical covariance operator. -/
theorem inner_flrSampleCov {n : ℕ} (X : Fin n → Ω → H) (ω : Ω) (f g : H) :
    ⟪flrSampleCov X ω f, g⟫_ℝ = (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i ω, f⟫_ℝ * ⟪X i ω, g⟫_ℝ := by
  rw [flrSampleCov_apply, inner_smul_left, RCLike.conj_to_real, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real]

/-- Bilinear form of the Rademacher empirical covariance operator. -/
theorem inner_flrRademacherCov {n : ℕ} (X : Fin n → Ω → H) (σ : Fin n → ℝ) (ω : Ω) (f g : H) :
    ⟪flrRademacherCov X σ ω f, g⟫_ℝ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, σ i * ⟪X i ω, f⟫_ℝ * ⟪X i ω, g⟫_ℝ := by
  rw [flrRademacherCov_apply, inner_smul_left, RCLike.conj_to_real, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real, mul_assoc]

/-- Symmetry of `flrSampleCov`. -/
theorem isSymmetric_flrSampleCov {n : ℕ} (X : Fin n → Ω → H) (ω : Ω) :
    (flrSampleCov X ω : H →ₗ[ℝ] H).IsSymmetric := fun f g ↦ by
  simp only [ContinuousLinearMap.coe_coe, real_inner_comm (flrSampleCov X ω g) f,
    inner_flrSampleCov]
  exact congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Symmetry of `flrRademacherCov`. -/
theorem isSymmetric_flrRademacherCov {n : ℕ} (X : Fin n → Ω → H) (σ : Fin n → ℝ) (ω : Ω) :
    (flrRademacherCov X σ ω : H →ₗ[ℝ] H).IsSymmetric := fun f g ↦ by
  simp only [ContinuousLinearMap.coe_coe, real_inner_comm (flrRademacherCov X σ ω g) f,
    inner_flrRademacherCov]
  exact congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Positivity of `flrSampleCov`. -/
theorem nonneg_flrSampleCov {n : ℕ} (X : Fin n → Ω → H) (ω : Ω) : 0 ≤ flrSampleCov X ω := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  refine ⟨isSymmetric_flrSampleCov X ω, fun f ↦ ?_⟩
  rw [inner_flrSampleCov]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)

section Complete

variable [CompleteSpace H]

/-- Self-adjointness of `flrSampleCov`. -/
theorem isSelfAdjoint_flrSampleCov {n : ℕ} (X : Fin n → Ω → H) (ω : Ω) :
    IsSelfAdjoint (flrSampleCov X ω) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_flrSampleCov X ω)

/-- Self-adjointness of `flrRademacherCov`. -/
theorem isSelfAdjoint_flrRademacherCov {n : ℕ} (X : Fin n → Ω → H) (σ : Fin n → ℝ) (ω : Ω) :
    IsSelfAdjoint (flrRademacherCov X σ ω) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_flrRademacherCov X σ ω)

/-- `flrSampleCov` belongs to the trace-class operator ideal. -/
theorem flrSampleCov_mem_traceClass {n : ℕ} (X : Fin n → Ω → H) (ω : Ω) :
    flrSampleCov X ω ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
  rw [flrSampleCov_def]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
    ContinuousLinearMap.rankOne_mem_traceClass (X i ω) (X i ω))

/-- `flrRademacherCov` belongs to the trace-class operator ideal. -/
theorem flrRademacherCov_mem_traceClass {n : ℕ} (X : Fin n → Ω → H) (σ : Fin n → ℝ) (ω : Ω) :
    flrRademacherCov X σ ω ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
  rw [flrRademacherCov_def]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (ContinuousLinearMap.rankOne_mem_traceClass (X i ω) (X i ω)))

/-- The penalized adaptive Huber functional linear regression estimator
$\hat{f} := \arg\min_{f \in H} \frac{1}{n} \sum_{i=1}^n H_\gamma(y_i - \langle X_i, f \rangle)
+ \lambda \|f\|^2$. -/
noncomputable def flrHuberEstimator {n : ℕ} (γ lam : ℝ) (X : Fin n → Ω → H) (y : Fin n → Ω → ℝ)
    (ω : Ω) : H :=
  huberEmpiricalMinimizer γ lam (fun i ↦ X i ω) (fun i ↦ y i ω) Finset.univ

/-- Definitional formula for `flrHuberEstimator`. -/
theorem flrHuberEstimator_def {n : ℕ} (γ lam : ℝ) (X : Fin n → Ω → H) (y : Fin n → Ω → ℝ)
    (ω : Ω) :
    flrHuberEstimator γ lam X y ω =
      huberEmpiricalMinimizer γ lam (fun i ↦ X i ω) (fun i ↦ y i ω) Finset.univ := rfl

/-- First-order optimality normal equation for `flrHuberEstimator`. -/
theorem flrHuberEstimator_normal_eq {n : ℕ} {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam)
    (X : Fin n → Ω → H) (y : Fin n → Ω → ℝ) (ω : Ω) :
    (n : ℝ)⁻¹ • ∑ i : Fin n,
        (-huberDeriv γ (y i ω - ⟪X i ω, flrHuberEstimator γ lam X y ω⟫_ℝ)) • X i ω +
      (2 * lam) • flrHuberEstimator γ lam X y ω = 0 := by
  simpa [flrHuberEstimator_def] using
    huberEmpiricalMinimizer_normal_eq hγ hlam (fun i ↦ X i ω) (fun i ↦ y i ω) Finset.univ

/-- Finite-sample $L^2$ energy bound for `flrHuberEstimator`:
$\lambda \|\hat{f}\|^2 \le n^{-1} \sum_{i=1}^n \gamma |y_i|$. -/
theorem norm_sq_flrHuberEstimator_le {n : ℕ} {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam)
    (X : Fin n → Ω → H) (y : Fin n → Ω → ℝ) (ω : Ω) :
    lam * ‖flrHuberEstimator γ lam X y ω‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, γ * |y i ω| := by
  simpa [flrHuberEstimator_def] using
    norm_sq_huberEmpiricalMinimizer_le hγ hlam (fun i ↦ X i ω) (fun i ↦ y i ω) Finset.univ

/-- Borel measurability of `flrHuberEstimator` in $\omega$ on a separable complete Hilbert space. -/
theorem measurable_flrHuberEstimator [MeasurableSpace Ω] [MeasurableSpace H]
    [SecondCountableTopology H] [BorelSpace H] {n : ℕ} {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam)
    {X : Fin n → Ω → H} {y : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hy : ∀ i, Measurable (y i)) :
    Measurable (flrHuberEstimator γ lam X y) := by
  have hp : Measurable (fun ω : Ω ↦ (fun i : Fin n ↦ X i ω, fun i : Fin n ↦ y i ω)) :=
    (measurable_pi_iff.mpr hX).prodMk (measurable_pi_iff.mpr hy)
  have hcomp :
      flrHuberEstimator γ lam X y =
        (fun p : (Fin n → H) × (Fin n → ℝ) ↦
            huberEmpiricalMinimizer γ lam p.1 p.2 Finset.univ) ∘
          (fun ω : Ω ↦ (fun i : Fin n ↦ X i ω, fun i : Fin n ↦ y i ω)) :=
    funext fun _ ↦ flrHuberEstimator_def ..
  rw [hcomp]
  exact (measurable_huberEmpiricalMinimizer (H := H) (ι := Fin n) hγ hlam Finset.univ).comp hp

end Complete

end EmpiricalOperators

/-! ### 3. Unified prediction and $L^2$ error equivalence -/

section NormEquiv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Unified prediction and $L^2$ error equivalence (`line 196`):
$\|\Gamma^{1/2} f\| + \sqrt{\lambda} \|f\| \asymp \|(\Gamma + \lambda I)^{1/2} f\|$. -/
theorem norm_cfcSqrt_add_smul_equiv {Γ : H →L[ℝ] H} (hΓ : 0 ≤ Γ) {lam : ℝ} (hlam : 0 ≤ lam)
    (f : H) :
    ‖CFC.sqrt Γ f‖ + Real.sqrt lam * ‖f‖ ≤
        Real.sqrt 2 * ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) f‖ ∧
      ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) f‖ ≤ ‖CFC.sqrt Γ f‖ + Real.sqrt lam * ‖f‖ :=
  ⟨ContinuousLinearMap.norm_cfcSqrt_add_sqrt_mul_le hΓ hlam f,
    ContinuousLinearMap.norm_cfcSqrt_add_smul_le hΓ hlam f⟩

end NormEquiv

end Papers.arxiv_2409_11053

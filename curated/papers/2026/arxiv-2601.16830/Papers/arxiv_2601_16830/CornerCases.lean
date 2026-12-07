module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Thompson, Miles McCrory,
   "Uncertainty propagation through trained multi-layer perceptrons: Exact analytical results",
   arXiv:2601.16830 (v1), https://arxiv.org/abs/2601.16830. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16830.AnalyticalResults

import TauCeti.Analysis.Matrix.PosSemidef.FinTwo
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Extension of Analytical Results to Corner Cases and End-to-End Closed Form (Appendix B)

## Source correspondence
- Source file: `paper.tex` (`arXiv:2601.16830v1`)
- Appendix B.1 (`\label{rho1_proof}`, lines 290–307: the case of `σ_i = 0` or `σ_j = 0`):
  - Zero-variance univariate moments (lines 292–297): `integral_X_coord_of_stdDev_zero`,
    `integral_X_coord_sq_of_stdDev_zero`
  - Zero-variance limits as `σ → 0^+` (line 298): `tendsto_rectifiedMean_stdDev_zero`,
    `tendsto_rectifiedSecondMoment_stdDev_zero`
  - Zero-variance bivariate cross-moments (`σ_i = σ_j = 0`, `σ_i = 0 ∧ σ_j > 0`,
    `σ_i > 0 ∧ σ_j = 0`, lines 300–306):
    `integral_X_mul_X_of_stdDev_zero_zero`, `integral_X_mul_X_of_stdDev_zero_left`,
    `integral_X_mul_X_of_stdDev_zero_right`
- Appendix B.2 (`\label{rho1_proof}`, lines 308–399: the case of `|ρ_{ij}| = 1`):
  - Lemma 2 (`\label{rho_pm1_lem}`, Equation (10), lines 312–318):
    `ae_eq_W_of_abs_corr_eq_one`
  - Lemma 3 (`\label{epsilon_lem}`, Equations (11)–(18), lines 322–358):
    `perturbedHiddenWj`, `perturbedStdDev`, `perturbedCorr`, `perturbedOmegaThreshold`,
    `perturbedHiddenWjOmegaThreshold`, `perturbedHiddenWj_moments_and_corr`,
    `perturbedHiddenWjOmegaThreshold_eq_perturbedOmegaThreshold`, `perturbedOmegaThreshold_eq`,
    `perturbedOmegaThreshold_sub_isBigO`, `perturbedHiddenWjOmegaThreshold_sub_isBigO`
  - Lemma 4 (unnumbered lemma at line 363, Equations (19)–(20), lines 363–377):
    `tendsto_bivariateStdNormalCDF_corr_one`, `tendsto_bivariateStdNormalCDF_corr_neg_one`,
    `bivariateStdNormalCDF_corr_one`, `bivariateStdNormalCDF_corr_neg_one`
  - Heaviside function `H(x)` (lines 380–382) and Equation (23) (`\label{omega_lim}`, line 394):
    `heavisideH`, `tendsto_stdNormalCDF_perturbedOmegaThreshold`,
    `tendsto_stdNormalCDF_perturbedHiddenWjOmegaThreshold`
  - Theorem 3 (`\label{rho1}`, Equations (21)–(22),
    lines 384–395):
    `integral_X_mul_X_of_corr_one`, `integral_X_mul_X_of_corr_neg_one`,
    `SingleHiddenLayerMLP.integral_X_mul_X_of_corr_one`,
    `SingleHiddenLayerMLP.integral_X_mul_X_of_corr_neg_one`
  - Diagonal reduction remark (`μ_i = μ_j` and `σ_i = σ_j`, line 398):
    `integral_X_mul_X_of_corr_one_eq_secondMoment`
- End-to-end closed-form MLP uncertainty propagation across all variance/correlation regimes and
  intended-domain non-vacuity witness:
  `SingleHiddenLayerMLP.closedFormHiddenMean`, `SingleHiddenLayerMLP.closedFormHiddenCrossMoment`,
  `SingleHiddenLayerMLP.closedFormHiddenCov`, `SingleHiddenLayerMLP.integral_Y_eq_closedForm`,
  `SingleHiddenLayerMLP.variance_Y_eq_closedForm`,
  `exists_trained_mlp_uncertainty_propagation_witness`

## Formalization Notes
None.
-/

@[expose] public section

open Asymptotics MeasureTheory ProbabilityTheory Filter Topology Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Matrix BigOperators

namespace Papers.arxiv_2601_16830

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### 1. Appendix B.1: Degenerate Variance Corner Cases (`σ_i = 0` or `σ_j = 0`, lines 290–307) -/

private lemma var_eq_zero_of_hiddenStdDev_eq_zero {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) {i : Fin p} (hσ : hiddenStdDev S i = 0) :
    S i i = 0 := by
  rw [← hiddenStdDev_sq hS i, hσ, sq, zero_mul]

/-- When `σ_i = 0`, passing a deterministic `μ_i` through ReLU yields
`𝔼[X_i] = if 0 < μ_i then μ_i else 0 = max(μ_i, 0)`. -/
theorem integral_X_coord_of_stdDev_zero {p : ℕ} {W : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i : Fin p}
    (hσ : hiddenStdDev S i = 0) :
    ∫ ω, relu (W ω i) ∂P = (if 0 < μ i then μ i else 0) ∧
      ∫ ω, relu (W ω i) ∂P = relu (μ i) := by
  have hi : S i i = 0 := var_eq_zero_of_hiddenStdDev_eq_zero hS hσ
  have h0 := (integral_max_zero_coord_of_var_zero hW hS hi).1
  have hite : max (μ i) 0 = if 0 < μ i then μ i else 0 := by
    split_ifs with h
    · exact max_eq_left h.le
    · exact max_eq_right (not_lt.mp h)
  simp only [relu_def, h0, hite, and_self]

/-- When `σ_i = 0`, the second moment of `X_i` is
`𝔼[X_i^2] = if 0 < μ_i then μ_i^2 else 0 = (max(μ_i, 0))^2`. -/
theorem integral_X_coord_sq_of_stdDev_zero {p : ℕ} {W : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i : Fin p}
    (hσ : hiddenStdDev S i = 0) :
    ∫ ω, (relu (W ω i)) ^ 2 ∂P = (if 0 < μ i then μ i ^ 2 else 0) ∧
      ∫ ω, (relu (W ω i)) ^ 2 ∂P = (relu (μ i)) ^ 2 := by
  have hi : S i i = 0 := var_eq_zero_of_hiddenStdDev_eq_zero hS hσ
  have h0 := (integral_max_zero_coord_of_var_zero hW hS hi).2
  have hite : (max (μ i) 0) ^ 2 = if 0 < μ i then μ i ^ 2 else 0 := by
    split_ifs with h
    · rw [max_eq_left h.le]
    · rw [max_eq_right (not_lt.mp h), zero_pow two_ne_zero]
  simp only [relu_def, h0, hite, and_self]

/-- Limit of the positive-variance rectified mean expression as `σ → 0^+`:
`σ φ(μ_i / σ) + μ_i Φ(μ_i / σ) → if 0 < μ_i then μ_i else 0`. -/
theorem tendsto_rectifiedMean_stdDev_zero (μᵢ : ℝ) :
    Tendsto (fun σ : ℝ ↦ σ * stdNormalPDF (μᵢ / σ) + μᵢ * stdNormalCDF (μᵢ / σ))
      (𝓝[>] 0) (𝓝 (if 0 < μᵢ then μᵢ else 0)) := by
  have hite : max μᵢ 0 = if 0 < μᵢ then μᵢ else 0 := by
    split_ifs with h
    · exact max_eq_left h.le
    · exact max_eq_right (not_lt.mp h)
  rw [← hite]
  exact tendsto_rectifiedGaussian_mean_zero_var μᵢ

/-- Limit of the positive-variance rectified second-moment expression as `σ → 0^+`:
`μ_i σ φ(μ_i / σ) + (μ_i^2 + σ^2) Φ(μ_i / σ) → if 0 < μ_i then μ_i^2 else 0`. -/
theorem tendsto_rectifiedSecondMoment_stdDev_zero (μᵢ : ℝ) :
    Tendsto (fun σ : ℝ ↦
      μᵢ * σ * stdNormalPDF (μᵢ / σ) + (μᵢ ^ 2 + σ ^ 2) * stdNormalCDF (μᵢ / σ))
      (𝓝[>] 0) (𝓝 (if 0 < μᵢ then μᵢ ^ 2 else 0)) := by
  have hite : (max μᵢ 0) ^ 2 = if 0 < μᵢ then μᵢ ^ 2 else 0 := by
    split_ifs with h
    · rw [max_eq_left h.le]
    · rw [max_eq_right (not_lt.mp h), zero_pow two_ne_zero]
  rw [← hite]
  exact tendsto_rectifiedGaussian_secondMoment_zero_var μᵢ

/-- When `σ_i = 0` and `σ_j = 0`,
`𝔼[X_i X_j] = if (0 < μ_i ∧ 0 < μ_j) then μ_i μ_j else 0 = max(μ_i, 0) max(μ_j, 0)`. -/
theorem integral_X_mul_X_of_stdDev_zero_zero {p : ℕ} {W : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i j : Fin p}
    (hσᵢ : hiddenStdDev S i = 0) (hσⱼ : hiddenStdDev S j = 0) :
    ∫ ω, relu (W ω i) * relu (W ω j) ∂P =
      (if 0 < μ i ∧ 0 < μ j then μ i * μ j else 0) ∧
    ∫ ω, relu (W ω i) * relu (W ω j) ∂P = relu (μ i) * relu (μ j) := by
  have hi : S i i = 0 := var_eq_zero_of_hiddenStdDev_eq_zero hS hσᵢ
  have hj : S j j = 0 := var_eq_zero_of_hiddenStdDev_eq_zero hS hσⱼ
  have h0 := integral_max_zero_mul_max_zero_of_var_zero_zero hW hS hi hj
  have hite : max (μ i) 0 * max (μ j) 0 = if 0 < μ i ∧ 0 < μ j then μ i * μ j else 0 := by
    split_ifs with h
    · rw [max_eq_left h.1.le, max_eq_left h.2.le]
    · rcases not_and_or.mp h with h1 | h2
      · rw [max_eq_right (not_lt.mp h1), zero_mul]
      · rw [max_eq_right (not_lt.mp h2), mul_zero]
  simp only [relu_def, h0, hite, and_self]

/-- When `σ_i = 0` and `σ_j > 0`,
`𝔼[X_i X_j] = if 0 < μ_i then μ_i [σ_j φ(μ_j / σ_j) + μ_j Φ(μ_j / σ_j)] else 0`. -/
theorem integral_X_mul_X_of_stdDev_zero_left {p : ℕ} {W : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i j : Fin p}
    (hσᵢ : hiddenStdDev S i = 0) (hσⱼ : 0 < hiddenStdDev S j) :
    let σⱼ := hiddenStdDev S j
    ∫ ω, relu (W ω i) * relu (W ω j) ∂P =
      if 0 < μ i then
        μ i * (σⱼ * stdNormalPDF (μ j / σⱼ) + μ j * stdNormalCDF (μ j / σⱼ))
      else 0 := by
  have hi : S i i = 0 := var_eq_zero_of_hiddenStdDev_eq_zero hS hσᵢ
  have hj : 0 < S j j := by rw [← hiddenStdDev_sq hS j]; exact sq_pos_of_pos hσⱼ
  have h0 := integral_max_zero_mul_max_zero_of_var_zero_left hW hS hi hj
  dsimp only
  simp_rw [relu_def, h0, hiddenStdDev_def, stdNormalPDF_def, stdNormalCDF_def]
  split_ifs with h
  · rw [max_eq_left h.le]
  · rw [max_eq_right (not_lt.mp h), zero_mul]

/-- Symmetric case when `σ_i > 0` and `σ_j = 0`:
`𝔼[X_i X_j] = if 0 < μ_j then [σ_i φ(μ_i / σ_i) + μ_i Φ(μ_i / σ_i)] μ_j else 0`. -/
theorem integral_X_mul_X_of_stdDev_zero_right {p : ℕ} {W : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i j : Fin p}
    (hσᵢ : 0 < hiddenStdDev S i) (hσⱼ : hiddenStdDev S j = 0) :
    let σᵢ := hiddenStdDev S i
    ∫ ω, relu (W ω i) * relu (W ω j) ∂P =
      if 0 < μ j then
        (σᵢ * stdNormalPDF (μ i / σᵢ) + μ i * stdNormalCDF (μ i / σᵢ)) * μ j
      else 0 := by
  have hi : 0 < S i i := by rw [← hiddenStdDev_sq hS i]; exact sq_pos_of_pos hσᵢ
  have hj : S j j = 0 := var_eq_zero_of_hiddenStdDev_eq_zero hS hσⱼ
  have h0 := integral_max_zero_mul_max_zero_of_var_zero_right hW hS hi hj
  dsimp only
  simp_rw [relu_def, h0, hiddenStdDev_def, stdNormalPDF_def, stdNormalCDF_def]
  split_ifs with h
  · rw [max_eq_left h.le]
  · rw [max_eq_right (not_lt.mp h), mul_zero]

/-! ### 2. Appendix B.2: Perfect Correlation (`|ρ_{ij}| = 1`) and Lemmas 2–4 (lines 308–399) -/

/-- Almost-sure affine linear dependence of `W_j` on `W_i` when `σ_i, σ_j > 0` and `|ρ_{ij}| = 1`:
`W_j = (ρ_{ij} σ_j / σ_i) (W_i - μ_i) + μ_j` almost surely. -/
theorem ae_eq_W_of_abs_corr_eq_one {p : ℕ} {W : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i j : Fin p}
    (hσᵢ : 0 < hiddenStdDev S i) (hσⱼ : 0 < hiddenStdDev S j)
    (hρ : |hiddenCorr S i j| = 1) :
    let σᵢ := hiddenStdDev S i
    let σⱼ := hiddenStdDev S j
    let ρ := hiddenCorr S i j
    (fun ω ↦ W ω j) =ᵐ[P] fun ω ↦ (ρ * σⱼ / σᵢ) * (W ω i - μ i) + μ j := by
  have hi : 0 < S i i := by rw [← hiddenStdDev_sq hS i]; exact sq_pos_of_pos hσᵢ
  have hj : 0 < S j j := by rw [← hiddenStdDev_sq hS j]; exact sq_pos_of_pos hσⱼ
  exact ae_eq_of_abs_corr_eq_one hW hS hi hj hρ

/-- Gaussian perturbation `W_j(ε) := (ρ_{ij} σ_j / σ_i) (W_i - μ_i) + μ_j + ε Z`. -/
noncomputable def perturbedHiddenWj (μᵢ μⱼ σᵢ σⱼ ρ ε : ℝ) (Wᵢ Z : Ω → ℝ) (ω : Ω) : ℝ :=
  (ρ * σⱼ / σᵢ) * (Wᵢ ω - μᵢ) + μⱼ + ε * Z ω

omit [MeasurableSpace Ω] in
@[simp]
theorem perturbedHiddenWj_def (μᵢ μⱼ σᵢ σⱼ ρ ε : ℝ) (Wᵢ Z : Ω → ℝ) (ω : Ω) :
    perturbedHiddenWj μᵢ μⱼ σᵢ σⱼ ρ ε Wᵢ Z ω =
      (ρ * σⱼ / σᵢ) * (Wᵢ ω - μᵢ) + μⱼ + ε * Z ω :=
  rfl

/-- Perturbed standard deviation `σ̂_j(ε) = √(σ_j^2 + ε^2)`. -/
noncomputable def perturbedStdDev (σⱼ ε : ℝ) : ℝ :=
  √(σⱼ ^ 2 + ε ^ 2)

@[simp]
theorem perturbedStdDev_def (σⱼ ε : ℝ) :
    perturbedStdDev σⱼ ε = √(σⱼ ^ 2 + ε ^ 2) :=
  rfl

/-- Perturbed correlation `ρ̂_{ij}(ε) = (ρ_{ij} σ_j) / √(σ_j^2 + ε^2)`. -/
noncomputable def perturbedCorr (σⱼ ρ ε : ℝ) : ℝ :=
  (ρ * σⱼ) / √(σⱼ ^ 2 + ε ^ 2)

@[simp]
theorem perturbedCorr_def (σⱼ ρ ε : ℝ) :
    perturbedCorr σⱼ ρ ε = (ρ * σⱼ) / √(σⱼ ^ 2 + ε ^ 2) :=
  rfl

/-- Perturbed threshold `ω̂_{ij}(ε) = (μ_i σ̂_j(ε) - ρ̂_{ij}(ε) μ_j σ_i) /
(σ_i σ̂_j(ε) √(1 - ρ̂_{ij}(ε)^2))`. -/
noncomputable def perturbedOmegaThreshold (μᵢ μⱼ σᵢ σⱼ ρ ε : ℝ) : ℝ :=
  let σHatⱼ := perturbedStdDev σⱼ ε
  let ρHat := (ρ * σᵢ * σⱼ) / (σᵢ * σHatⱼ)
  (μᵢ * σHatⱼ - ρHat * μⱼ * σᵢ) / (σᵢ * σHatⱼ * √(1 - ρHat ^ 2))

/-- Moment-defined perturbed threshold `ω̂_{ij}(ε)` directly from Equations (12)–(14)
(`\label{muj_sigmaj_def}`–`\label{omegaij_def}`) applied to the perturbed random variable
`W_j(ε) = perturbedHiddenWj μᵢ μⱼ σᵢ σⱼ ρ ε Wᵢ Z`. -/
noncomputable def perturbedHiddenWjOmegaThreshold (μᵢ μⱼ σᵢ σⱼ ρ ε : ℝ)
    (Wᵢ Z : Ω → ℝ) (P : Measure Ω) : ℝ :=
  let Wⱼε := perturbedHiddenWj μᵢ μⱼ σᵢ σⱼ ρ ε Wᵢ Z
  let μHatⱼ := ∫ ω, Wⱼε ω ∂P
  let σHatⱼ := √(Var[Wⱼε; P])
  let covHatᵢⱼ := cov[Wᵢ, Wⱼε; P]
  let ρHat := covHatᵢⱼ / (σᵢ * σHatⱼ)
  (μᵢ * σHatⱼ - ρHat * μHatⱼ * σᵢ) / (σᵢ * σHatⱼ * √(1 - ρHat ^ 2))

/-- Mean, variance, second cross-moment, covariance, and correlation of the perturbed Gaussian
variable `W_j(ε)` when `W_i ~ N(μ_i, σ_i^2)`, `Z ~ N(0, 1)` is independent of `W_i`, `|ρ| = 1`,
and `ε > 0`. -/
theorem perturbedHiddenWj_moments_and_corr {Wᵢ Z : Ω → ℝ} {μᵢ μⱼ σᵢ σⱼ ρ ε : ℝ}
    (hWi : HasLaw Wᵢ (gaussianReal μᵢ ⟨σᵢ ^ 2, sq_nonneg σᵢ⟩) P)
    (hZ : HasLaw Z (gaussianReal 0 1) P) (hIndep : IndepFun Wᵢ Z P)
    (hσᵢ : 0 < σᵢ) (hσⱼ : 0 < σⱼ) (hρ : |ρ| = 1) (hε : 0 < ε) :
    let Wⱼε := perturbedHiddenWj μᵢ μⱼ σᵢ σⱼ ρ ε Wᵢ Z
    HasLaw Wⱼε (gaussianReal μⱼ ⟨σⱼ ^ 2 + ε ^ 2, by positivity⟩) P ∧
      (∫ ω, Wⱼε ω ∂P = μⱼ) ∧
      (Var[Wⱼε; P] = σⱼ ^ 2 + ε ^ 2) ∧
      (cov[Wᵢ, Wⱼε; P] = ρ * σᵢ * σⱼ) ∧
      (∫ ω, Wᵢ ω * Wⱼε ω ∂P = ρ * σᵢ * σⱼ + μᵢ * μⱼ) ∧
      (cov[Wᵢ, Wⱼε; P] / (σᵢ * √(Var[Wⱼε; P])) = perturbedCorr σⱼ ρ ε) := by
  dsimp only
  have hmain :=
    hasLaw_perturbedGaussian_and_covariance (μⱼ := μⱼ) hWi hZ hIndep hσᵢ hσⱼ hρ hε
  dsimp only at hmain
  rcases hmain with ⟨hlaw, hmean, hvar, hcov⟩
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let vᵢ : ℝ≥0 := ⟨σᵢ ^ 2, sq_nonneg σᵢ⟩
  have hWi_law' : HasLaw Wᵢ (gaussianReal μᵢ vᵢ) P := hWi
  have hWi_mean : ∫ ω, Wᵢ ω ∂P = μᵢ := by
    rw [hWi_law'.integral_eq, integral_id_gaussianReal]
  have hWi_mem2 : MemLp Wᵢ 2 P :=
    hWi_law'.memLp (memLp_id_gaussianReal' 2 (by simp))
  have hWj_mem2 : MemLp (perturbedHiddenWj μᵢ μⱼ σᵢ σⱼ ρ ε Wᵢ Z) 2 P :=
    hlaw.memLp (memLp_id_gaussianReal' 2 (by simp))
  have hcov_sub := covariance_eq_sub hWi_mem2 hWj_mem2
  dsimp only [Pi.mul_apply] at hcov_sub
  have hprod : ∫ ω, Wᵢ ω * perturbedHiddenWj μᵢ μⱼ σᵢ σⱼ ρ ε Wᵢ Z ω ∂P =
      ρ * σᵢ * σⱼ + μᵢ * μⱼ := by
    change cov[Wᵢ, perturbedHiddenWj μᵢ μⱼ σᵢ σⱼ ρ ε Wᵢ Z; P] = _ at hcov
    change ∫ ω, perturbedHiddenWj μᵢ μⱼ σᵢ σⱼ ρ ε Wᵢ Z ω ∂P = μⱼ at hmean
    rw [hcov, hWi_mean, hmean] at hcov_sub
    linarith [hcov_sub]
  have hcorr : cov[Wᵢ, perturbedHiddenWj μᵢ μⱼ σᵢ σⱼ ρ ε Wᵢ Z; P] /
      (σᵢ * √(Var[perturbedHiddenWj μᵢ μⱼ σᵢ σⱼ ρ ε Wᵢ Z; P])) =
      perturbedCorr σⱼ ρ ε := by
    change cov[Wᵢ, perturbedHiddenWj μᵢ μⱼ σᵢ σⱼ ρ ε Wᵢ Z; P] = _ at hcov
    change Var[perturbedHiddenWj μᵢ μⱼ σᵢ σⱼ ρ ε Wᵢ Z; P] = _ at hvar
    rw [hcov, hvar, perturbedCorr_def]
    field_simp [hσᵢ.ne']
  exact ⟨hlaw, hmean, hvar, hcov, hprod, hcorr⟩

/-- The moment-defined perturbed threshold `perturbedHiddenWjOmegaThreshold` equals the closed-form
algebraic threshold `perturbedOmegaThreshold` for `ε > 0`. -/
theorem perturbedHiddenWjOmegaThreshold_eq_perturbedOmegaThreshold {Wᵢ Z : Ω → ℝ}
    {μᵢ μⱼ σᵢ σⱼ ρ ε : ℝ}
    (hWi : HasLaw Wᵢ (gaussianReal μᵢ ⟨σᵢ ^ 2, sq_nonneg σᵢ⟩) P)
    (hZ : HasLaw Z (gaussianReal 0 1) P) (hIndep : IndepFun Wᵢ Z P)
    (hσᵢ : 0 < σᵢ) (hσⱼ : 0 < σⱼ) (hρ : |ρ| = 1) (hε : 0 < ε) :
    perturbedHiddenWjOmegaThreshold μᵢ μⱼ σᵢ σⱼ ρ ε Wᵢ Z P =
      perturbedOmegaThreshold μᵢ μⱼ σᵢ σⱼ ρ ε := by
  have hmom := perturbedHiddenWj_moments_and_corr (μⱼ := μⱼ) hWi hZ hIndep hσᵢ hσⱼ hρ hε
  dsimp only at hmom
  rcases hmom with ⟨_, hmean, hvar, hcov, _, _⟩
  simp only [perturbedHiddenWjOmegaThreshold, perturbedOmegaThreshold, perturbedStdDev,
    hmean, hvar, hcov]

/-- Closed-form algebraic expression for the perturbed threshold `ω̂_{ij}(ε)` for `ε > 0`:
`ω̂_{ij}(ε) = (1 / (σ_i ε)) (μ_i √(σ_j^2 + ε^2) - ρ_{ij} μ_j σ_i σ_j / √(σ_j^2 + ε^2))`. -/
theorem perturbedOmegaThreshold_eq {μᵢ μⱼ σᵢ σⱼ ρ ε : ℝ}
    (hσᵢ : 0 < σᵢ) (hσⱼ : 0 < σⱼ) (hρ : |ρ| = 1) (hε : 0 < ε) :
    perturbedOmegaThreshold μᵢ μⱼ σᵢ σⱼ ρ ε =
      (1 / (σᵢ * ε)) *
        (μᵢ * √(σⱼ ^ 2 + ε ^ 2) - ρ * μⱼ * σᵢ * σⱼ / √(σⱼ ^ 2 + ε ^ 2)) :=
  perturbedThreshold_eq (μᵢ := μᵢ) (μⱼ := μⱼ) hσᵢ hσⱼ hρ hε

/-- First-order `O(ε)` asymptotic expansion of the perturbed threshold `ω̂_{ij}(ε)` as `ε → 0^+`:
`ω̂_{ij}(ε) - (1 / (σ_i ε)) (μ_i σ_j - ρ_{ij} μ_j σ_i) = O(ε)`. -/
theorem perturbedOmegaThreshold_sub_isBigO (μᵢ μⱼ σᵢ σⱼ ρ : ℝ)
    (hσᵢ : 0 < σᵢ) (hσⱼ : 0 < σⱼ) (hρ : |ρ| = 1) :
    (fun ε : ℝ ↦
      perturbedOmegaThreshold μᵢ μⱼ σᵢ σⱼ ρ ε -
        (1 / (σᵢ * ε)) * (μᵢ * σⱼ - ρ * μⱼ * σᵢ)) =O[𝓝[>] 0] id := by
  refine (perturbedThreshold_sub_isBigO μᵢ μⱼ σᵢ σⱼ ρ hσᵢ hσⱼ hρ).congr' ?_
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [perturbedOmegaThreshold_eq hσᵢ hσⱼ hρ hε]

/-- Lemma 3 (`\label{epsilon_lem}`, Equation (15)) stated directly for the moment-defined
perturbed threshold `ω̂_{ij}(ε)` of `W_j(ε)`. -/
theorem perturbedHiddenWjOmegaThreshold_sub_isBigO {Wᵢ Z : Ω → ℝ} {μᵢ μⱼ σᵢ σⱼ ρ : ℝ}
    (hWi : HasLaw Wᵢ (gaussianReal μᵢ ⟨σᵢ ^ 2, sq_nonneg σᵢ⟩) P)
    (hZ : HasLaw Z (gaussianReal 0 1) P) (hIndep : IndepFun Wᵢ Z P)
    (hσᵢ : 0 < σᵢ) (hσⱼ : 0 < σⱼ) (hρ : |ρ| = 1) :
    (fun ε : ℝ ↦
      perturbedHiddenWjOmegaThreshold μᵢ μⱼ σᵢ σⱼ ρ ε Wᵢ Z P -
        (1 / (σᵢ * ε)) * (μᵢ * σⱼ - ρ * μⱼ * σᵢ)) =O[𝓝[>] 0] id := by
  refine (perturbedOmegaThreshold_sub_isBigO μᵢ μⱼ σᵢ σⱼ ρ hσᵢ hσⱼ hρ).congr' ?_
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [perturbedHiddenWjOmegaThreshold_eq_perturbedOmegaThreshold hWi hZ hIndep hσᵢ hσⱼ hρ hε]

/-- Limit of the standard bivariate normal CDF `Φ_2(μ_i / σ_i, μ_j / σ_j; ρ)` as `ρ → 1^-`:
converges to `Φ(min(μ_i / σ_i, μ_j / σ_j))`. -/
theorem tendsto_bivariateStdNormalCDF_corr_one (μᵢ μⱼ σᵢ σⱼ : ℝ) :
    Tendsto (fun ρ : ℝ ↦ bivariateStdNormalCDF (μᵢ / σᵢ) (μⱼ / σⱼ) ρ)
      (𝓝[<] 1) (𝓝 (stdNormalCDF (min (μᵢ / σᵢ) (μⱼ / σⱼ)))) :=
  tendsto_bivariateStdGaussianCDF_one (μᵢ / σᵢ) (μⱼ / σⱼ)

/-- Limit of the standard bivariate normal CDF `Φ_2(μ_i / σ_i, μ_j / σ_j; ρ)` as `ρ → -1^+`:
converges to `max(Φ(μ_i / σ_i) + Φ(μ_j / σ_j) - 1, 0)`. -/
theorem tendsto_bivariateStdNormalCDF_corr_neg_one (μᵢ μⱼ σᵢ σⱼ : ℝ) :
    Tendsto (fun ρ : ℝ ↦ bivariateStdNormalCDF (μᵢ / σᵢ) (μⱼ / σⱼ) ρ)
      (𝓝[>] (-1))
      (𝓝 (max (stdNormalCDF (μᵢ / σᵢ) + stdNormalCDF (μⱼ / σⱼ) - 1) 0)) :=
  tendsto_bivariateStdGaussianCDF_neg_one (μᵢ / σᵢ) (μⱼ / σⱼ)

/-- Exact evaluation of `Φ_2(μ_i / σ_i, μ_j / σ_j; 1) = Φ(min(μ_i / σ_i, μ_j / σ_j))`. -/
@[simp]
theorem bivariateStdNormalCDF_corr_one (μᵢ μⱼ σᵢ σⱼ : ℝ) :
    bivariateStdNormalCDF (μᵢ / σᵢ) (μⱼ / σⱼ) 1 =
      stdNormalCDF (min (μᵢ / σᵢ) (μⱼ / σⱼ)) :=
  bivariateStdGaussianCDF_one (μᵢ / σᵢ) (μⱼ / σⱼ)

/-- Exact evaluation of
`Φ_2(μ_i / σ_i, μ_j / σ_j; -1) = max(Φ(μ_i / σ_i) + Φ(μ_j / σ_j) - 1, 0)`. -/
@[simp]
theorem bivariateStdNormalCDF_corr_neg_one (μᵢ μⱼ σᵢ σⱼ : ℝ) :
    bivariateStdNormalCDF (μᵢ / σᵢ) (μⱼ / σⱼ) (-1) =
      max (stdNormalCDF (μᵢ / σᵢ) + stdNormalCDF (μⱼ / σⱼ) - 1) 0 :=
  bivariateStdGaussianCDF_neg_one (μᵢ / σᵢ) (μⱼ / σⱼ)

/-- Symmetric Heaviside step function `H(x)` taking `1` for `x > 0`, `1 / 2` for `x = 0`, and `0`
for `x < 0`. -/
noncomputable def heavisideH (x : ℝ) : ℝ :=
  symmHeaviside x

theorem heavisideH_def (x : ℝ) :
    heavisideH x = if 0 < x then 1 else if x = 0 then 1 / 2 else 0 :=
  rfl

@[simp]
theorem heavisideH_pos {x : ℝ} (hx : 0 < x) : heavisideH x = 1 :=
  symmHeaviside_pos hx

@[simp]
theorem heavisideH_zero : heavisideH 0 = 1 / 2 :=
  symmHeaviside_zero

@[simp]
theorem heavisideH_neg {x : ℝ} (hx : x < 0) : heavisideH x = 0 :=
  symmHeaviside_neg hx

/-- Limit of `Φ(ω̂_{ij}(ε))` as `ε → 0^+`: converges to `H(μ_i σ_j - ρ_{ij} μ_j σ_i)`. -/
theorem tendsto_stdNormalCDF_perturbedOmegaThreshold (μᵢ μⱼ σᵢ σⱼ ρ : ℝ)
    (hσᵢ : 0 < σᵢ) (hσⱼ : 0 < σⱼ) (hρ : |ρ| = 1) :
    Tendsto (fun ε : ℝ ↦ stdNormalCDF (perturbedOmegaThreshold μᵢ μⱼ σᵢ σⱼ ρ ε))
      (𝓝[>] 0) (𝓝 (heavisideH (μᵢ * σⱼ - ρ * μⱼ * σᵢ))) := by
  refine (tendsto_cdf_perturbedThreshold μᵢ μⱼ σᵢ σⱼ ρ hσᵢ hσⱼ hρ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [stdNormalCDF_def, perturbedOmegaThreshold_eq hσᵢ hσⱼ hρ hε]

/-- Equation (23) stated directly for the moment-defined perturbed threshold
`ω̂_{ij}(ε)` of `W_j(ε)`: `Φ(ω̂_{ij}(ε)) → H(μ_i σ_j - ρ_{ij} μ_j σ_i)` as `ε → 0^+`. -/
theorem tendsto_stdNormalCDF_perturbedHiddenWjOmegaThreshold {Wᵢ Z : Ω → ℝ}
    {μᵢ μⱼ σᵢ σⱼ ρ : ℝ}
    (hWi : HasLaw Wᵢ (gaussianReal μᵢ ⟨σᵢ ^ 2, sq_nonneg σᵢ⟩) P)
    (hZ : HasLaw Z (gaussianReal 0 1) P) (hIndep : IndepFun Wᵢ Z P)
    (hσᵢ : 0 < σᵢ) (hσⱼ : 0 < σⱼ) (hρ : |ρ| = 1) :
    Tendsto (fun ε : ℝ ↦
      stdNormalCDF (perturbedHiddenWjOmegaThreshold μᵢ μⱼ σᵢ σⱼ ρ ε Wᵢ Z P))
      (𝓝[>] 0) (𝓝 (heavisideH (μᵢ * σⱼ - ρ * μⱼ * σᵢ))) := by
  refine (tendsto_stdNormalCDF_perturbedOmegaThreshold μᵢ μⱼ σᵢ σⱼ ρ hσᵢ hσⱼ hρ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [perturbedHiddenWjOmegaThreshold_eq_perturbedOmegaThreshold hWi hZ hIndep hσᵢ hσⱼ hρ hε]

/-- Exact bivariate rectified normal cross-moment when `σ_i, σ_j > 0` and `ρ_{ij} = 1`:
`𝔼[X_i X_j] = H(μ_i σ_j - μ_j σ_i) μ_i σ_j φ(μ_j / σ_j) +
[1 - H(μ_i σ_j - μ_j σ_i)] μ_j σ_i φ(μ_i / σ_i) +
(μ_i μ_j + σ_i σ_j) Φ(min(μ_i / σ_i, μ_j / σ_j))`. -/
theorem integral_X_mul_X_of_corr_one {p : ℕ} {W : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i j : Fin p}
    (hσᵢ : 0 < hiddenStdDev S i) (hσⱼ : 0 < hiddenStdDev S j)
    (hρ : hiddenCorr S i j = 1) :
    let σᵢ := hiddenStdDev S i
    let σⱼ := hiddenStdDev S j
    ∫ ω, relu (W ω i) * relu (W ω j) ∂P =
      heavisideH (μ i * σⱼ - μ j * σᵢ) * μ i * σⱼ * stdNormalPDF (μ j / σⱼ) +
        (1 - heavisideH (μ i * σⱼ - μ j * σᵢ)) * μ j * σᵢ * stdNormalPDF (μ i / σᵢ) +
        (μ i * μ j + σᵢ * σⱼ) * stdNormalCDF (min (μ i / σᵢ) (μ j / σⱼ)) := by
  have hi : 0 < S i i := by rw [← hiddenStdDev_sq hS i]; exact sq_pos_of_pos hσᵢ
  have hj : 0 < S j j := by rw [← hiddenStdDev_sq hS j]; exact sq_pos_of_pos hσⱼ
  simpa [relu_def, heavisideH, hiddenStdDev_def, stdNormalPDF_def, stdNormalCDF_def] using
    integral_max_zero_mul_max_zero_of_corr_one hW hS hi hj hρ

/-- Exact bivariate rectified normal cross-moment when `σ_i, σ_j > 0` and `ρ_{ij} = -1`:
`𝔼[X_i X_j] = H(μ_i σ_j + μ_j σ_i) [μ_i σ_j φ(μ_j / σ_j) + μ_j σ_i φ(μ_i / σ_i)] +
(μ_i μ_j - σ_i σ_j) max(Φ(μ_i / σ_i) + Φ(μ_j / σ_j) - 1, 0)`. -/
theorem integral_X_mul_X_of_corr_neg_one {p : ℕ} {W : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i j : Fin p}
    (hσᵢ : 0 < hiddenStdDev S i) (hσⱼ : 0 < hiddenStdDev S j)
    (hρ : hiddenCorr S i j = -1) :
    let σᵢ := hiddenStdDev S i
    let σⱼ := hiddenStdDev S j
    ∫ ω, relu (W ω i) * relu (W ω j) ∂P =
      heavisideH (μ i * σⱼ + μ j * σᵢ) *
          (μ i * σⱼ * stdNormalPDF (μ j / σⱼ) + μ j * σᵢ * stdNormalPDF (μ i / σᵢ)) +
        (μ i * μ j - σᵢ * σⱼ) *
          max (stdNormalCDF (μ i / σᵢ) + stdNormalCDF (μ j / σⱼ) - 1) 0 := by
  have hi : 0 < S i i := by rw [← hiddenStdDev_sq hS i]; exact sq_pos_of_pos hσᵢ
  have hj : 0 < S j j := by rw [← hiddenStdDev_sq hS j]; exact sq_pos_of_pos hσⱼ
  simpa [relu_def, heavisideH, hiddenStdDev_def, stdNormalPDF_def, stdNormalCDF_def] using
    integral_max_zero_mul_max_zero_of_corr_neg_one hW hS hi hj hρ

/-- Equal-parameter specialization of the `ρ_{ij} = 1` cross-moment formula when `μ_i = μ_j` and
`σ_i = σ_j`, recovering the univariate second moment formula
`μ_i σ_i φ(μ_i / σ_i) + (μ_i^2 + σ_i^2) Φ(μ_i / σ_i)`. -/
theorem integral_X_mul_X_of_corr_one_eq_secondMoment {p : ℕ}
    {W : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i j : Fin p}
    (hσᵢ : 0 < hiddenStdDev S i) (hσⱼ : 0 < hiddenStdDev S j)
    (hρ : hiddenCorr S i j = 1) (hμ : μ i = μ j)
    (hσ : hiddenStdDev S i = hiddenStdDev S j) :
    let σᵢ := hiddenStdDev S i
    ∫ ω, relu (W ω i) * relu (W ω j) ∂P =
      μ i * σᵢ * stdNormalPDF (μ i / σᵢ) + (μ i ^ 2 + σᵢ ^ 2) * stdNormalCDF (μ i / σᵢ) := by
  have hi : 0 < S i i := by rw [← hiddenStdDev_sq hS i]; exact sq_pos_of_pos hσᵢ
  have hj : 0 < S j j := by rw [← hiddenStdDev_sq hS j]; exact sq_pos_of_pos hσⱼ
  have hS_eq : S i i = S j j := by
    rw [← hiddenStdDev_sq hS i, ← hiddenStdDev_sq hS j, hσ]
  dsimp only
  rw [hiddenStdDev_sq hS i]
  simpa [relu_def, hiddenStdDev_def, stdNormalPDF_def, stdNormalCDF_def] using
    integral_max_zero_mul_max_zero_of_corr_one_diag hW hS hi hj hρ hμ hS_eq

/-! ### 3. Complete End-to-End Closed-Form MLP Propagation Across All Regimes -/

namespace SingleHiddenLayerMLP

variable {m p : ℕ} (net : SingleHiddenLayerMLP m p)

/-- Closed-form cross-moment `𝔼[X_i X_j]` for the MLP hidden layer when `ρ_{ij} = 1` and
`σ_i, σ_j > 0`. -/
theorem integral_X_mul_X_of_corr_one {V : Ω → EuclideanSpace ℝ (Fin m)}
    {lam : EuclideanSpace ℝ (Fin m)} {Lam : Matrix (Fin m) (Fin m) ℝ}
    (hV : HasLaw V (multivariateGaussian lam Lam) P) (hLam : Lam.PosSemidef) {i j : Fin p}
    (hσᵢ : 0 < net.hiddenStdDev Lam i) (hσⱼ : 0 < net.hiddenStdDev Lam j)
    (hρ : net.hiddenCorr Lam i j = 1) :
    let μ := net.hiddenMean lam
    let σᵢ := net.hiddenStdDev Lam i
    let σⱼ := net.hiddenStdDev Lam j
    ∫ ω, net.X V ω i * net.X V ω j ∂P =
      heavisideH (μ i * σⱼ - μ j * σᵢ) * μ i * σⱼ * stdNormalPDF (μ j / σⱼ) +
        (1 - heavisideH (μ i * σⱼ - μ j * σᵢ)) * μ j * σᵢ * stdNormalPDF (μ i / σᵢ) +
        (μ i * μ j + σᵢ * σⱼ) * stdNormalCDF (min (μ i / σᵢ) (μ j / σⱼ)) :=
  Papers.arxiv_2601_16830.integral_X_mul_X_of_corr_one
    (net.hasLaw_W hV hLam) (net.posSemidef_hiddenCov hLam) hσᵢ hσⱼ hρ

/-- Closed-form cross-moment `𝔼[X_i X_j]` for the MLP hidden layer when `ρ_{ij} = -1` and
`σ_i, σ_j > 0`. -/
theorem integral_X_mul_X_of_corr_neg_one {V : Ω → EuclideanSpace ℝ (Fin m)}
    {lam : EuclideanSpace ℝ (Fin m)} {Lam : Matrix (Fin m) (Fin m) ℝ}
    (hV : HasLaw V (multivariateGaussian lam Lam) P) (hLam : Lam.PosSemidef) {i j : Fin p}
    (hσᵢ : 0 < net.hiddenStdDev Lam i) (hσⱼ : 0 < net.hiddenStdDev Lam j)
    (hρ : net.hiddenCorr Lam i j = -1) :
    let μ := net.hiddenMean lam
    let σᵢ := net.hiddenStdDev Lam i
    let σⱼ := net.hiddenStdDev Lam j
    ∫ ω, net.X V ω i * net.X V ω j ∂P =
      heavisideH (μ i * σⱼ + μ j * σᵢ) *
          (μ i * σⱼ * stdNormalPDF (μ j / σⱼ) + μ j * σᵢ * stdNormalPDF (μ i / σᵢ)) +
        (μ i * μ j - σᵢ * σⱼ) *
          max (stdNormalCDF (μ i / σᵢ) + stdNormalCDF (μ j / σⱼ) - 1) 0 :=
  Papers.arxiv_2601_16830.integral_X_mul_X_of_corr_neg_one
    (net.hasLaw_W hV hLam) (net.posSemidef_hiddenCov hLam) hσᵢ hσⱼ hρ

/-- Exact closed-form rectified hidden-layer mean vector `γ(λ, Λ) ∈ ℝ^p` combining Theorem 1
(`σ_i > 0`) and Appendix B.1 (`σ_i = 0`). -/
noncomputable def closedFormHiddenMean (lam : EuclideanSpace ℝ (Fin m))
    (Lam : Matrix (Fin m) (Fin m) ℝ) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun i ↦
    let μᵢ := net.hiddenMean lam i
    let σᵢ := net.hiddenStdDev Lam i
    if 0 < σᵢ then
      σᵢ * stdNormalPDF (μᵢ / σᵢ) + μᵢ * stdNormalCDF (μᵢ / σᵢ)
    else
      relu μᵢ

/-- Exact closed-form rectified hidden-layer cross-moment `𝔼[X_i X_j]` combining Theorem 2
(`|ρ_{ij}| < 1`), Appendix B.1 (`σ_i = 0` or `σ_j = 0`), and Theorem 3 (`ρ_{ij} = ±1`). -/
noncomputable def closedFormHiddenCrossMoment (lam : EuclideanSpace ℝ (Fin m))
    (Lam : Matrix (Fin m) (Fin m) ℝ) (i j : Fin p) : ℝ :=
  let μ := net.hiddenMean lam
  let σᵢ := net.hiddenStdDev Lam i
  let σⱼ := net.hiddenStdDev Lam j
  let ρ := net.hiddenCorr Lam i j
  if 0 < σᵢ then
    if 0 < σⱼ then
      if |ρ| < 1 then
        let ωᵢⱼ := net.omegaThreshold lam Lam i j
        let ωⱼᵢ := net.omegaThreshold lam Lam j i
        μ j * σᵢ * stdNormalPDF (μ i / σᵢ) * stdNormalCDF ωⱼᵢ +
          μ i * σⱼ * stdNormalPDF (μ j / σⱼ) * stdNormalCDF ωᵢⱼ +
          σᵢ * σⱼ * (1 - ρ ^ 2) * bivariateStdNormalPDF (μ i / σᵢ) (μ j / σⱼ) ρ +
          (μ i * μ j + ρ * σᵢ * σⱼ) * bivariateStdNormalCDF (μ i / σᵢ) (μ j / σⱼ) ρ
      else if 0 ≤ ρ then
        heavisideH (μ i * σⱼ - μ j * σᵢ) * μ i * σⱼ * stdNormalPDF (μ j / σⱼ) +
          (1 - heavisideH (μ i * σⱼ - μ j * σᵢ)) * μ j * σᵢ * stdNormalPDF (μ i / σᵢ) +
          (μ i * μ j + σᵢ * σⱼ) * stdNormalCDF (min (μ i / σᵢ) (μ j / σⱼ))
      else
        heavisideH (μ i * σⱼ + μ j * σᵢ) *
            (μ i * σⱼ * stdNormalPDF (μ j / σⱼ) + μ j * σᵢ * stdNormalPDF (μ i / σᵢ)) +
          (μ i * μ j - σᵢ * σⱼ) *
            max (stdNormalCDF (μ i / σᵢ) + stdNormalCDF (μ j / σⱼ) - 1) 0
    else
      (σᵢ * stdNormalPDF (μ i / σᵢ) + μ i * stdNormalCDF (μ i / σᵢ)) * relu (μ j)
  else
    if 0 < σⱼ then
      relu (μ i) * (σⱼ * stdNormalPDF (μ j / σⱼ) + μ j * stdNormalCDF (μ j / σⱼ))
    else
      relu (μ i) * relu (μ j)

/-- Exact closed-form rectified hidden-layer covariance matrix `Γ(λ, Λ) ∈ ℝ^{p × p}` with entries
`Γ_{ij} = 𝔼[X_i X_j] - γ_i γ_j`. -/
noncomputable def closedFormHiddenCov (lam : EuclideanSpace ℝ (Fin m))
    (Lam : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  let γ := net.closedFormHiddenMean lam Lam
  Matrix.of fun i j ↦ net.closedFormHiddenCrossMoment lam Lam i j - γ i * γ j

/-- The rectified hidden-layer mean vector `net.hiddenRectifiedMean V P` equals the closed-form
vector `net.closedFormHiddenMean lam Lam` for any `V ~ N(λ, Λ)` with `Λ` positive semidefinite. -/
theorem hiddenRectifiedMean_eq_closedForm {V : Ω → EuclideanSpace ℝ (Fin m)}
    {lam : EuclideanSpace ℝ (Fin m)} {Lam : Matrix (Fin m) (Fin m) ℝ}
    (hV : HasLaw V (multivariateGaussian lam Lam) P) (hLam : Lam.PosSemidef) :
    net.hiddenRectifiedMean V P = net.closedFormHiddenMean lam Lam := by
  have hS := net.posSemidef_hiddenCov hLam
  ext i
  simp only [hiddenRectifiedMean_apply, closedFormHiddenMean]
  change ∫ ω, net.X V ω i ∂P =
    if 0 < net.hiddenStdDev Lam i then
      net.hiddenStdDev Lam i * stdNormalPDF (net.hiddenMean lam i / net.hiddenStdDev Lam i) +
        net.hiddenMean lam i * stdNormalCDF (net.hiddenMean lam i / net.hiddenStdDev Lam i)
    else
      relu (net.hiddenMean lam i)
  split_ifs with hσ
  · exact net.hiddenRectifiedMean_of_pos hV hLam hσ
  · have hσ_nonneg : 0 ≤ net.hiddenStdDev Lam i := Real.sqrt_nonneg _
    have hσ0 : net.hiddenStdDev Lam i = 0 := le_antisymm (not_lt.mp hσ) hσ_nonneg
    exact (integral_X_coord_of_stdDev_zero (net.hasLaw_W hV hLam) hS hσ0).2

/-- Every rectified hidden-layer cross-moment `∫ ω, net.X V ω i * net.X V ω j ∂P` equals
`net.closedFormHiddenCrossMoment lam Lam i j` for any `V ~ N(λ, Λ)` with `Λ` positive
semidefinite. -/
theorem integral_X_mul_X_eq_closedForm {V : Ω → EuclideanSpace ℝ (Fin m)}
    {lam : EuclideanSpace ℝ (Fin m)} {Lam : Matrix (Fin m) (Fin m) ℝ}
    (hV : HasLaw V (multivariateGaussian lam Lam) P) (hLam : Lam.PosSemidef) (i j : Fin p) :
    ∫ ω, net.X V ω i * net.X V ω j ∂P = net.closedFormHiddenCrossMoment lam Lam i j := by
  have hW := net.hasLaw_W hV hLam
  have hS := net.posSemidef_hiddenCov hLam
  unfold closedFormHiddenCrossMoment
  dsimp only
  split_ifs with hσᵢ hσⱼ hρ hρ_nonneg hσⱼ'
  · exact net.integral_X_mul_X_of_abs_corr_lt_one hV hLam hσᵢ hσⱼ hρ
  · have hi : 0 < net.hiddenCov Lam i i := by
      rw [← hiddenStdDev_sq hS i]; exact sq_pos_of_pos hσᵢ
    have hj : 0 < net.hiddenCov Lam j j := by
      rw [← hiddenStdDev_sq hS j]; exact sq_pos_of_pos hσⱼ
    have hle : |net.hiddenCorr Lam i j| ≤ 1 :=
      abs_corr_le_one_of_posSemidef hS i j hi hj
    have habs1 : |net.hiddenCorr Lam i j| = 1 := le_antisymm hle (not_lt.mp hρ)
    have hρ1 : net.hiddenCorr Lam i j = 1 := by
      rwa [abs_of_nonneg hρ_nonneg] at habs1
    exact net.integral_X_mul_X_of_corr_one hV hLam hσᵢ hσⱼ hρ1
  · have hi : 0 < net.hiddenCov Lam i i := by
      rw [← hiddenStdDev_sq hS i]; exact sq_pos_of_pos hσᵢ
    have hj : 0 < net.hiddenCov Lam j j := by
      rw [← hiddenStdDev_sq hS j]; exact sq_pos_of_pos hσⱼ
    have hle : |net.hiddenCorr Lam i j| ≤ 1 :=
      abs_corr_le_one_of_posSemidef hS i j hi hj
    have habs1 : |net.hiddenCorr Lam i j| = 1 := le_antisymm hle (not_lt.mp hρ)
    have hρ_neg1 : net.hiddenCorr Lam i j = -1 := by
      rw [abs_of_neg (not_le.mp hρ_nonneg)] at habs1
      linarith
    exact net.integral_X_mul_X_of_corr_neg_one hV hLam hσᵢ hσⱼ hρ_neg1
  · have hσⱼ0 : net.hiddenStdDev Lam j = 0 :=
      le_antisymm (not_lt.mp hσⱼ) (Real.sqrt_nonneg _)
    have hr := integral_X_mul_X_of_stdDev_zero_right hW hS hσᵢ hσⱼ0
    dsimp only at hr
    change ∫ ω, relu (net.W V ω i) * relu (net.W V ω j) ∂P = _
    rw [hr]
    split_ifs with hμ
    · rw [relu_of_nonneg hμ.le]; rfl
    · rw [relu_of_nonpos (not_lt.mp hμ), mul_zero]
  · have hσᵢ0 : net.hiddenStdDev Lam i = 0 :=
      le_antisymm (not_lt.mp hσᵢ) (Real.sqrt_nonneg _)
    have hl := integral_X_mul_X_of_stdDev_zero_left hW hS hσᵢ0 hσⱼ'
    dsimp only at hl
    change ∫ ω, relu (net.W V ω i) * relu (net.W V ω j) ∂P = _
    rw [hl]
    split_ifs with hμ
    · rw [relu_of_nonneg hμ.le]; rfl
    · rw [relu_of_nonpos (not_lt.mp hμ), zero_mul]
  · have hσᵢ0 : net.hiddenStdDev Lam i = 0 :=
      le_antisymm (not_lt.mp hσᵢ) (Real.sqrt_nonneg _)
    have hσⱼ0 : net.hiddenStdDev Lam j = 0 :=
      le_antisymm (not_lt.mp hσⱼ') (Real.sqrt_nonneg _)
    exact (integral_X_mul_X_of_stdDev_zero_zero hW hS hσᵢ0 hσⱼ0).2

/-- The rectified hidden-layer covariance matrix `net.hiddenRectifiedCov V P` equals the
closed-form matrix `net.closedFormHiddenCov lam Lam` for any `V ~ N(λ, Λ)` with `Λ` positive
semidefinite. -/
theorem hiddenRectifiedCov_eq_closedForm {V : Ω → EuclideanSpace ℝ (Fin m)}
    {lam : EuclideanSpace ℝ (Fin m)} {Lam : Matrix (Fin m) (Fin m) ℝ}
    (hV : HasLaw V (multivariateGaussian lam Lam) P) (hLam : Lam.PosSemidef) :
    net.hiddenRectifiedCov V P = net.closedFormHiddenCov lam Lam := by
  ext i j
  rw [net.hiddenRectifiedCov_apply (net.hasLaw_W hV hLam) (net.posSemidef_hiddenCov hLam) i j,
    net.integral_X_mul_X_eq_closedForm hV hLam i j,
    net.hiddenRectifiedMean_eq_closedForm hV hLam]
  rfl

/-- End-to-end closed-form output expectation `𝔼[Y] = β^T γ(λ, Λ) + d` of a trained
single-hidden-layer ReLU MLP under Gaussian input `V ~ N(λ, Λ)`. -/
theorem integral_Y_eq_closedForm {V : Ω → EuclideanSpace ℝ (Fin m)}
    {lam : EuclideanSpace ℝ (Fin m)} {Lam : Matrix (Fin m) (Fin m) ℝ}
    (hV : HasLaw V (multivariateGaussian lam Lam) P) (hLam : Lam.PosSemidef) :
    ∫ ω, net.Y V ω ∂P = ⟪net.β, net.closedFormHiddenMean lam Lam⟫ + net.d := by
  rw [net.integral_Y hV hLam, net.hiddenRectifiedMean_eq_closedForm hV hLam]

/-- End-to-end closed-form output variance `Var(Y) = β^T Γ(λ, Λ) β` of a trained
single-hidden-layer ReLU MLP under Gaussian input `V ~ N(λ, Λ)`. -/
theorem variance_Y_eq_closedForm {V : Ω → EuclideanSpace ℝ (Fin m)}
    {lam : EuclideanSpace ℝ (Fin m)} {Lam : Matrix (Fin m) (Fin m) ℝ}
    (hV : HasLaw V (multivariateGaussian lam Lam) P) (hLam : Lam.PosSemidef) :
    Var[net.Y V; P] = ⟪net.β, (net.closedFormHiddenCov lam Lam).toEuclideanLin net.β⟫ := by
  rw [net.variance_Y hV hLam, net.hiddenRectifiedCov_eq_closedForm hV hLam]

end SingleHiddenLayerMLP

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

/-- Non-vacuity witness on a concrete 2-input, 2-hidden-unit trained ReLU MLP with correlated
bivariate Gaussian input: all hypotheses of Theorems 1 and 2 (`σ_1 = 2 > 0`, `σ_2 = 3 > 0`,
`ρ_{12} = 1 / 2` with `|ρ_{12}| < 1`) are jointly satisfied and the end-to-end MLP output mean
and variance equal the exact closed-form analytical expressions. -/
theorem exists_trained_mlp_uncertainty_propagation_witness :
    ∃ (net : SingleHiddenLayerMLP 2 2)
      (lam : EuclideanSpace ℝ (Fin 2)) (Lam : Matrix (Fin 2) (Fin 2) ℝ),
      Lam.PosDef ∧
      0 < net.hiddenStdDev Lam 0 ∧
      0 < net.hiddenStdDev Lam 1 ∧
      net.hiddenCorr Lam 0 1 = 1 / 2 ∧
      |net.hiddenCorr Lam 0 1| < 1 ∧
      (∫ v, net.eval v ∂multivariateGaussian lam Lam =
        ⟪net.β, net.closedFormHiddenMean lam Lam⟫ + net.d) ∧
      (Var[net.eval; multivariateGaussian lam Lam] =
        ⟪net.β, (net.closedFormHiddenCov lam Lam).toEuclideanLin net.β⟫) := by
  let net : SingleHiddenLayerMLP 2 2 :=
    { A := !![1, 1; 0, 1]
      c := WithLp.toLp 2 ![1, -1]
      β := WithLp.toLp 2 ![2, -1]
      d := 1 / 2 }
  let lam : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -2]
  let Lam : Matrix (Fin 2) (Fin 2) ℝ := !![4, -1; -1, 7]
  have hLam_psd : Lam.PosSemidef :=
    (Matrix.posSemidef_fin_two_ofReal_iff (𝕜 := ℝ) 4 (-1) 7).mpr (by norm_num)
  have hLam_pd : Lam.PosDef := by
    refine hLam_psd.posDef_iff_det_ne_zero.mpr ?_
    rw [Matrix.det_fin_two]
    norm_num [Lam]
  have hcov_eq : net.hiddenCov Lam = !![4, 3; 3, 9] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SingleHiddenLayerMLP.hiddenCov_def, net, Lam, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hσ0 : net.hiddenStdDev Lam 0 = 2 := by
    rw [net.hiddenStdDev_def, hcov_eq, show (!![4, 3; 3, 9] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
      2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hσ1 : net.hiddenStdDev Lam 1 = 3 := by
    rw [net.hiddenStdDev_def, hcov_eq, show (!![4, 3; 3, 9] : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hρ : net.hiddenCorr Lam 0 1 = 1 / 2 := by
    rw [net.hiddenCorr_def, hcov_eq, hσ0, hσ1]
    norm_num
  have hlaw : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian lam Lam) (multivariateGaussian lam Lam) := HasLaw.id
  refine ⟨net, lam, Lam, hLam_pd, by linarith, by linarith, hρ, by rw [hρ]; norm_num,
    net.integral_Y_eq_closedForm hlaw hLam_psd,
    net.variance_Y_eq_closedForm hlaw hLam_psd⟩

end Papers.arxiv_2601_16830

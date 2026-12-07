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

public import Papers.arxiv_2601_16830.Architecture

import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Analytical Uncertainty Propagation Results and Appendix A Proofs (§4 & Appendix A)

## Source correspondence
- Source file: `paper.tex` (`arXiv:2601.16830v1`)
- Section 4 (`\label{analytical_results}`, lines 142–178):
  - Standard normal pdf `φ` and cdf `Φ` (line 142): `stdNormalPDF`, `stdNormalCDF`
  - Standard deviation `σ_i = √(Σ_{ii})` (`σ_i^2 = Σ_{ii}`, line 142): `hiddenStdDev`,
    `SingleHiddenLayerMLP.hiddenStdDev`
  - Theorem 1 (`\label{thrm:xi}`, Equations (1)–(2),
    lines 145–151): `integral_X_coord_of_pos`, `integral_X_coord_sq_of_pos`,
    `SingleHiddenLayerMLP.hiddenRectifiedMean_of_pos`,
    `SingleHiddenLayerMLP.integral_X_sq_of_pos`,
    `SingleHiddenLayerMLP.hiddenRectifiedCov_diag_of_pos`
  - Correlation `ρ_{ij} = Σ_{ij} / (σ_i σ_j)` and standard bivariate normal pdf `φ_2` and cdf `Φ_2`
    (lines 153–154): `hiddenCorr`, `bivariateStdNormalPDF`, `bivariateStdNormalCDF`
  - Transformed threshold `ω_{ij}` (Equation (3), lines 155–157):
    `omegaThreshold`, `unitOmegaThreshold`, `SingleHiddenLayerMLP.omegaThreshold`
  - Theorem 2 (`\label{thrm:xixj}`, Equation (4), lines 159–167):
    `integral_X_mul_X_of_abs_corr_lt_one`,
    `SingleHiddenLayerMLP.integral_X_mul_X_of_abs_corr_lt_one`,
    `SingleHiddenLayerMLP.hiddenRectifiedCov_of_abs_corr_lt_one`
  - Zero-correlation factorization (`ρ_{ij} = 0`, lines 173–175):
    `integral_X_mul_X_of_corr_zero`, `SingleHiddenLayerMLP.integral_X_mul_X_of_corr_zero`,
    `SingleHiddenLayerMLP.hiddenRectifiedCov_of_corr_zero`
- Appendix A (`\label{proofs}`, lines 247–287):
  - Lemma 1 (`\label{lem:conprob}`, Equation (5), lines 252–267) and
    standardized Gaussian pair steps (Equations (6)–(7)): `hasLaw_standardized_hidden_pair`,
    `prob_W_pos_inter_pos_eq_standardized`, `prob_X_pos_inter_pos`,
    `SingleHiddenLayerMLP.prob_X_pos_inter_pos`
  - Conditional cross-moments (Equations (8)–(9),
    lines 269–285) and law of total expectation:
    `condIntegral_X_mul_X_unit_var`, `condIntegral_X_mul_X_of_abs_corr_lt_one`,
    `integral_X_mul_X_eq_condIntegral_mul_prob`,
    `SingleHiddenLayerMLP.condIntegral_X_mul_X_of_abs_corr_lt_one`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Matrix BigOperators

namespace Papers.arxiv_2601_16830

/-! ### 1. Standard Normal PDF/CDF, Correlation, and Thresholds (§4, lines 142–157) -/

/-- The standard univariate normal probability density function `φ(x) = (2π)^{-1/2} exp(-x^2 / 2)`.
-/
noncomputable def stdNormalPDF (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x

theorem stdNormalPDF_def (x : ℝ) : stdNormalPDF x = gaussianPDFReal 0 1 x :=
  rfl

/-- The standard univariate normal cumulative distribution function `Φ(x) = ℙ(Z ≤ x)` for
`Z ~ N(0, 1)`. -/
noncomputable def stdNormalCDF (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x

theorem stdNormalCDF_def (x : ℝ) : stdNormalCDF x = cdf (gaussianReal 0 1) x :=
  rfl

/-- The standard bivariate normal probability density function `φ_2(x_1, x_2; ρ)` with zero mean,
unit variance, and correlation `ρ`. -/
noncomputable def bivariateStdNormalPDF (x₁ x₂ ρ : ℝ) : ℝ :=
  bivariateStdGaussianPDF x₁ x₂ ρ

theorem bivariateStdNormalPDF_def (x₁ x₂ ρ : ℝ) :
    bivariateStdNormalPDF x₁ x₂ ρ = bivariateStdGaussianPDF x₁ x₂ ρ :=
  rfl

/-- The standard bivariate normal cumulative distribution function `Φ_2(x_1, x_2; ρ)` with zero
mean, unit variance, and correlation `ρ`. -/
noncomputable def bivariateStdNormalCDF (x₁ x₂ ρ : ℝ) : ℝ :=
  bivariateStdGaussianCDF x₁ x₂ ρ

theorem bivariateStdNormalCDF_def (x₁ x₂ ρ : ℝ) :
    bivariateStdNormalCDF x₁ x₂ ρ = bivariateStdGaussianCDF x₁ x₂ ρ :=
  rfl

/-- Coordinate standard deviation `σ_i = √(Σ_{ii})` of a covariance matrix `Σ`. -/
noncomputable def hiddenStdDev {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) : ℝ :=
  √(S i i)

@[simp]
theorem hiddenStdDev_def {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) :
    hiddenStdDev S i = √(S i i) :=
  rfl

/-- For any positive-semidefinite covariance matrix `Σ`, `(σ_i)^2 = Σ_{ii}`. -/
theorem hiddenStdDev_sq {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (i : Fin p) :
    (hiddenStdDev S i) ^ 2 = S i i :=
  Real.sq_sqrt hS.diag_nonneg

/-- Correlation coefficient `ρ_{ij} = Σ_{ij} / (σ_i σ_j)` between coordinates `i` and `j` of a
covariance matrix `Σ`. -/
noncomputable def hiddenCorr {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) : ℝ :=
  S i j / (hiddenStdDev S i * hiddenStdDev S j)

@[simp]
theorem hiddenCorr_def {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    hiddenCorr S i j = S i j / (√(S i i) * √(S j j)) :=
  rfl

/-- Symmetry of the correlation coefficient `ρ_{ij} = ρ_{ji}` for a positive-semidefinite
covariance matrix `Σ`. -/
theorem hiddenCorr_symm {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (i j : Fin p) :
    hiddenCorr S i j = hiddenCorr S j i := by
  have hsymm : S j i = S i j := by simpa using hS.isHermitian.apply i j
  simp only [hiddenCorr_def, hsymm, mul_comm (√(S i i)) (√(S j j))]

/-- Transformed threshold `ω_{ij} = (μ_i σ_j - ρ_{ij} μ_j σ_i) / (σ_i σ_j √(1 - ρ_{ij}^2))`. -/
noncomputable def omegaThreshold {p : ℕ} (μ : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) : ℝ :=
  let σᵢ := hiddenStdDev S i
  let σⱼ := hiddenStdDev S j
  let ρ := hiddenCorr S i j
  (μ i * σⱼ - ρ * μ j * σᵢ) / (σᵢ * σⱼ * √(1 - ρ ^ 2))

@[simp]
theorem omegaThreshold_def {p : ℕ} (μ : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    omegaThreshold μ S i j =
      (μ i * √(S j j) - (S i j / (√(S i i) * √(S j j))) * μ j * √(S i i)) /
        (√(S i i) * √(S j j) * √(1 - (S i j / (√(S i i) * √(S j j))) ^ 2)) :=
  rfl

/-- Unit-variance transformed threshold `ω̃_{ij} = (μ_i - ρ_{ij} μ_j) / √(1 - ρ_{ij}^2)`. -/
noncomputable def unitOmegaThreshold (μᵢ μⱼ ρ : ℝ) : ℝ :=
  (μᵢ - ρ * μⱼ) / √(1 - ρ ^ 2)

@[simp]
theorem unitOmegaThreshold_def (μᵢ μⱼ ρ : ℝ) :
    unitOmegaThreshold μᵢ μⱼ ρ = (μᵢ - ρ * μⱼ) / √(1 - ρ ^ 2) :=
  rfl

/-- Rescaling identity relating the general-variance threshold `ω_{ij}` to the unit-variance
threshold `ω̃_{ij}` at standardized means `μ_i / σ_i` and `μ_j / σ_j`. -/
theorem omegaThreshold_eq_unitOmegaThreshold {p : ℕ} (μ : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} {i j : Fin p} (hi : 0 < S i i) (hj : 0 < S j j) :
    omegaThreshold μ S i j =
      unitOmegaThreshold (μ i / hiddenStdDev S i) (μ j / hiddenStdDev S j) (hiddenCorr S i j) := by
  have hσᵢ : √(S i i) ≠ 0 := (Real.sqrt_pos.mpr hi).ne'
  have hσⱼ : √(S j j) ≠ 0 := (Real.sqrt_pos.mpr hj).ne'
  simp only [omegaThreshold_def, unitOmegaThreshold_def, hiddenStdDev_def, hiddenCorr_def]
  field_simp [hσᵢ, hσⱼ]

/-! ### 2. Theorem 1: Univariate Rectified Gaussian Moments (§4) -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- First moment of a rectified Gaussian coordinate `X_i = max(W_i, 0)` when `σ_i > 0`:
`𝔼[X_i] = σ_i φ(μ_i / σ_i) + μ_i Φ(μ_i / σ_i)`. -/
theorem integral_X_coord_of_pos {p : ℕ} {W : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i : Fin p}
    (hσ : 0 < hiddenStdDev S i) :
    let σᵢ := hiddenStdDev S i
    ∫ ω, relu (W ω i) ∂P =
      σᵢ * stdNormalPDF (μ i / σᵢ) + μ i * stdNormalCDF (μ i / σᵢ) := by
  have hi : 0 < S i i := by
    rw [← hiddenStdDev_sq hS i]
    exact sq_pos_of_pos hσ
  simpa [relu_def, hiddenStdDev_def, stdNormalPDF_def, stdNormalCDF_def] using
    integral_max_zero_coord_of_hasLaw_multivariateGaussian hW hS hi

/-- Second moment of a rectified Gaussian coordinate `X_i = max(W_i, 0)` when `σ_i > 0`:
`𝔼[X_i^2] = μ_i σ_i φ(μ_i / σ_i) + (μ_i^2 + σ_i^2) Φ(μ_i / σ_i)`. -/
theorem integral_X_coord_sq_of_pos {p : ℕ} {W : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i : Fin p}
    (hσ : 0 < hiddenStdDev S i) :
    let σᵢ := hiddenStdDev S i
    ∫ ω, (relu (W ω i)) ^ 2 ∂P =
      μ i * σᵢ * stdNormalPDF (μ i / σᵢ) + (μ i ^ 2 + σᵢ ^ 2) * stdNormalCDF (μ i / σᵢ) := by
  have hi : 0 < S i i := by
    rw [← hiddenStdDev_sq hS i]
    exact sq_pos_of_pos hσ
  dsimp only
  rw [hiddenStdDev_sq hS i]
  simpa [relu_def, hiddenStdDev_def, stdNormalPDF_def, stdNormalCDF_def] using
    integral_sq_max_zero_coord_of_hasLaw_multivariateGaussian hW hS hi

/-! ### 3. Appendix A: Lemma 1 and Conditional Cross-Moments (`\label{proofs}`, lines 247–287) -/

/-- Standardized pair `((W_i - μ_i) / σ_i, (W_j - μ_j) / σ_j)` has standard bivariate normal law
with correlation `ρ_{ij}` when `σ_i, σ_j > 0`. -/
theorem hasLaw_standardized_hidden_pair {p : ℕ} {W : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i j : Fin p}
    (hσᵢ : 0 < hiddenStdDev S i) (hσⱼ : 0 < hiddenStdDev S j) :
    let σᵢ := hiddenStdDev S i
    let σⱼ := hiddenStdDev S j
    HasLaw (fun ω ↦ ((W ω i - μ i) / σᵢ, (W ω j - μ j) / σⱼ))
      (bivariateStdNormal (hiddenCorr S i j)) P := by
  have hi : 0 < S i i := by rw [← hiddenStdDev_sq hS i]; exact sq_pos_of_pos hσᵢ
  have hj : 0 < S j j := by rw [← hiddenStdDev_sq hS j]; exact sq_pos_of_pos hσⱼ
  exact hasLaw_standardized_pair_of_hasLaw_multivariateGaussian hW hS i j hi hj

/-- Standardization step in the proof of Lemma 1:
`ℙ(W_i > 0 ∩ W_j > 0) = ℙ(V_i > -μ_i / σ_i ∩ V_j > -μ_j / σ_j) = Φ_2(μ_i / σ_i, μ_j / σ_j; ρ_{ij})`.
-/
theorem prob_W_pos_inter_pos_eq_standardized {p : ℕ} {W : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i j : Fin p}
    (hσᵢ : 0 < hiddenStdDev S i) (hσⱼ : 0 < hiddenStdDev S j) :
    let σᵢ := hiddenStdDev S i
    let σⱼ := hiddenStdDev S j
    let Vᵢ : Ω → ℝ := fun ω ↦ (W ω i - μ i) / σᵢ
    let Vⱼ : Ω → ℝ := fun ω ↦ (W ω j - μ j) / σⱼ
    P.real {ω | 0 < W ω i ∧ 0 < W ω j} =
      P.real {ω | -(μ i / σᵢ) < Vᵢ ω ∧ -(μ j / σⱼ) < Vⱼ ω} ∧
    P.real {ω | -(μ i / σᵢ) < Vᵢ ω ∧ -(μ j / σⱼ) < Vⱼ ω} =
      bivariateStdNormalCDF (μ i / σᵢ) (μ j / σⱼ) (hiddenCorr S i j) := by
  dsimp only
  have hi : 0 < S i i := by rw [← hiddenStdDev_sq hS i]; exact sq_pos_of_pos hσᵢ
  have hj : 0 < S j j := by rw [← hiddenStdDev_sq hS j]; exact sq_pos_of_pos hσⱼ
  have hset : {ω | 0 < W ω i ∧ 0 < W ω j} =
      {ω | -(μ i / hiddenStdDev S i) < (W ω i - μ i) / hiddenStdDev S i ∧
        -(μ j / hiddenStdDev S j) < (W ω j - μ j) / hiddenStdDev S j} := by
    ext ω
    change (0 < W ω i ∧ 0 < W ω j) ↔
      (-(μ i / hiddenStdDev S i) < (W ω i - μ i) / hiddenStdDev S i ∧
        -(μ j / hiddenStdDev S j) < (W ω j - μ j) / hiddenStdDev S j)
    rw [← neg_div, ← neg_div, div_lt_div_iff_of_pos_right hσᵢ,
      div_lt_div_iff_of_pos_right hσⱼ]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  refine ⟨congrArg P.real hset, ?_⟩
  rw [← hset]
  simpa [bivariateStdNormalCDF_def, hiddenStdDev_def, hiddenCorr_def] using
    measureReal_gt_and_gt_of_hasLaw_multivariateGaussian hW hS i j hi hj 0 0

/-- Joint positivity probability of two rectified Gaussian coordinates when `σ_i, σ_j > 0`:
`ℙ(X_i > 0 ∩ X_j > 0) = Φ_2(μ_i / σ_i, μ_j / σ_j; ρ_{ij})`. -/
theorem prob_X_pos_inter_pos {p : ℕ} {W : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i j : Fin p}
    (hσᵢ : 0 < hiddenStdDev S i) (hσⱼ : 0 < hiddenStdDev S j) :
    let σᵢ := hiddenStdDev S i
    let σⱼ := hiddenStdDev S j
    P.real {ω | 0 < relu (W ω i) ∧ 0 < relu (W ω j)} =
      bivariateStdNormalCDF (μ i / σᵢ) (μ j / σⱼ) (hiddenCorr S i j) := by
  dsimp only
  have hset : {ω | 0 < relu (W ω i) ∧ 0 < relu (W ω j)} = {ω | 0 < W ω i ∧ 0 < W ω j} := by
    ext ω
    simp [relu_def]
  rw [hset]
  exact (prob_W_pos_inter_pos_eq_standardized hW hS hσᵢ hσⱼ).1.trans
    (prob_W_pos_inter_pos_eq_standardized hW hS hσᵢ hσⱼ).2

private lemma omegaThreshold_swap {p : ℕ} (μ : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (i j : Fin p) :
    (μ j * √(S i i) - S i j / (√(S i i) * √(S j j)) * μ i * √(S j j)) /
      (√(S i i) * √(S j j) * √(1 - (S i j / (√(S i i) * √(S j j))) ^ 2)) =
    omegaThreshold μ S j i := by
  have hsymm : S j i = S i j := by simpa using hS.isHermitian.apply i j
  simp only [omegaThreshold_def, hsymm, mul_comm (√(S j j)) (√(S i i))]

/-- Conditional cross-moment `𝔼[X_i X_j | X_i > 0 ∩ X_j > 0]` for `σ_i, σ_j > 0` and
`|ρ_{ij}| < 1`. -/
theorem condIntegral_X_mul_X_of_abs_corr_lt_one {p : ℕ} {W : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i j : Fin p}
    (hσᵢ : 0 < hiddenStdDev S i) (hσⱼ : 0 < hiddenStdDev S j)
    (hρ : |hiddenCorr S i j| < 1) :
    let σᵢ := hiddenStdDev S i
    let σⱼ := hiddenStdDev S j
    let ρ := hiddenCorr S i j
    let ωᵢⱼ := omegaThreshold μ S i j
    let ωⱼᵢ := omegaThreshold μ S j i
    ∫ ω, relu (W ω i) * relu (W ω j)
        ∂(P[|{ω | 0 < relu (W ω i) ∧ 0 < relu (W ω j)}]) =
      μ i * μ j + ρ * σᵢ * σⱼ +
        (μ j * σᵢ * stdNormalPDF (μ i / σᵢ) * stdNormalCDF ωⱼᵢ +
          μ i * σⱼ * stdNormalPDF (μ j / σⱼ) * stdNormalCDF ωᵢⱼ +
          σᵢ * σⱼ * (1 - ρ ^ 2) * bivariateStdNormalPDF (μ i / σᵢ) (μ j / σⱼ) ρ) /
          bivariateStdNormalCDF (μ i / σᵢ) (μ j / σⱼ) ρ := by
  have hi : 0 < S i i := by rw [← hiddenStdDev_sq hS i]; exact sq_pos_of_pos hσᵢ
  have hj : 0 < S j j := by rw [← hiddenStdDev_sq hS j]; exact sq_pos_of_pos hσⱼ
  have hcond := condIntegral_max_zero_mul_max_zero_of_abs_lt_one hW hS hi hj hρ
  dsimp only at hcond ⊢
  have hωji := omegaThreshold_swap μ hS i j
  simpa only [relu_def, hiddenStdDev_def, hiddenCorr_def, omegaThreshold_def, stdNormalPDF_def,
    stdNormalCDF_def, bivariateStdNormalPDF_def, bivariateStdNormalCDF_def, hωji] using hcond

/-- Unit-variance specialization (`σ_i^2 = σ_j^2 = 1`) of the conditional cross-moment
`𝔼[X_i X_j | X_i > 0 ∩ X_j > 0]` for `|ρ_{ij}| < 1`. -/
theorem condIntegral_X_mul_X_unit_var {p : ℕ} {W : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i j : Fin p}
    (hi : S i i = 1) (hj : S j j = 1) (hρ : |S i j| < 1) :
    let ρ := S i j
    let ωTildeᵢⱼ := unitOmegaThreshold (μ i) (μ j) ρ
    let ωTildeⱼᵢ := unitOmegaThreshold (μ j) (μ i) ρ
    ∫ ω, relu (W ω i) * relu (W ω j)
        ∂(P[|{ω | 0 < relu (W ω i) ∧ 0 < relu (W ω j)}]) =
      μ i * μ j + ρ +
        (μ j * stdNormalPDF (μ i) * stdNormalCDF ωTildeⱼᵢ +
          μ i * stdNormalPDF (μ j) * stdNormalCDF ωTildeᵢⱼ +
          (1 - ρ ^ 2) * bivariateStdNormalPDF (μ i) (μ j) ρ) /
          bivariateStdNormalCDF (μ i) (μ j) ρ := by
  have hσᵢ : 0 < hiddenStdDev S i := by simp [hiddenStdDev_def, hi]
  have hσⱼ : 0 < hiddenStdDev S j := by simp [hiddenStdDev_def, hj]
  have hρ' : |hiddenCorr S i j| < 1 := by simpa [hiddenCorr_def, hi, hj] using hρ
  have hmain := condIntegral_X_mul_X_of_abs_corr_lt_one hW hS hσᵢ hσⱼ hρ'
  dsimp only at hmain ⊢
  have hsymm : S j i = S i j := by simpa using hS.isHermitian.apply i j
  simpa [hiddenStdDev_def, hiddenCorr_def, omegaThreshold_def, unitOmegaThreshold_def,
    hi, hj, hsymm] using hmain

/-- Law of total expectation reduction for the rectified cross-moment:
`𝔼[X_i X_j] = 𝔼[X_i X_j | X_i > 0 ∩ X_j > 0] · ℙ(X_i > 0 ∩ X_j > 0)` when `σ_i, σ_j > 0` and
`|ρ_{ij}| < 1`. -/
theorem integral_X_mul_X_eq_condIntegral_mul_prob {p : ℕ} {W : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i j : Fin p}
    (hσᵢ : 0 < hiddenStdDev S i) (hσⱼ : 0 < hiddenStdDev S j)
    (hρ : |hiddenCorr S i j| < 1) :
    ∫ ω, relu (W ω i) * relu (W ω j) ∂P =
      (∫ ω, relu (W ω i) * relu (W ω j)
        ∂(P[|{ω | 0 < relu (W ω i) ∧ 0 < relu (W ω j)}])) *
        P.real {ω | 0 < relu (W ω i) ∧ 0 < relu (W ω j)} := by
  have hi : 0 < S i i := by rw [← hiddenStdDev_sq hS i]; exact sq_pos_of_pos hσᵢ
  have hj : 0 < S j j := by rw [← hiddenStdDev_sq hS j]; exact sq_pos_of_pos hσⱼ
  have hωji := omegaThreshold_swap μ hS i j
  have hcross := integral_max_zero_mul_max_zero_of_abs_lt_one hW hS hi hj hρ
  dsimp only at hcross
  rw [condIntegral_X_mul_X_of_abs_corr_lt_one hW hS hσᵢ hσⱼ hρ,
    prob_X_pos_inter_pos hW hS hσᵢ hσⱼ]
  dsimp only
  have hpos : 0 < bivariateStdNormalCDF (μ i / hiddenStdDev S i) (μ j / hiddenStdDev S j)
      (hiddenCorr S i j) :=
    bivariateStdGaussianCDF_pos _ _ hρ
  have halg : ∀ (a b c : ℝ), c ≠ 0 → (a + b / c) * c = b + a * c := fun a b c hc ↦ by
    field_simp
    ring
  rw [halg _ _ _ hpos.ne']
  simpa only [relu_def, hiddenStdDev_def, hiddenCorr_def, omegaThreshold_def, stdNormalPDF_def,
    stdNormalCDF_def, bivariateStdNormalPDF_def, bivariateStdNormalCDF_def, hωji] using hcross

/-! ### 4. Theorem 2 & Uncorrelated Reduction (§4, lines 159–175) -/

/-- Exact bivariate rectified normal cross-moment when `σ_i, σ_j > 0` and `|ρ_{ij}| < 1`:
`𝔼[X_i X_j] = μ_j σ_i φ(μ_i / σ_i) Φ(ω_{ji}) + μ_i σ_j φ(μ_j / σ_j) Φ(ω_{ij}) +
σ_i σ_j (1 - ρ_{ij}^2) φ_2(μ_i / σ_i, μ_j / σ_j; ρ_{ij}) +
(μ_i μ_j + ρ_{ij} σ_i σ_j) Φ_2(μ_i / σ_i, μ_j / σ_j; ρ_{ij})`. -/
theorem integral_X_mul_X_of_abs_corr_lt_one {p : ℕ} {W : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i j : Fin p}
    (hσᵢ : 0 < hiddenStdDev S i) (hσⱼ : 0 < hiddenStdDev S j)
    (hρ : |hiddenCorr S i j| < 1) :
    let σᵢ := hiddenStdDev S i
    let σⱼ := hiddenStdDev S j
    let ρ := hiddenCorr S i j
    let ωᵢⱼ := omegaThreshold μ S i j
    let ωⱼᵢ := omegaThreshold μ S j i
    ∫ ω, relu (W ω i) * relu (W ω j) ∂P =
      μ j * σᵢ * stdNormalPDF (μ i / σᵢ) * stdNormalCDF ωⱼᵢ +
        μ i * σⱼ * stdNormalPDF (μ j / σⱼ) * stdNormalCDF ωᵢⱼ +
        σᵢ * σⱼ * (1 - ρ ^ 2) * bivariateStdNormalPDF (μ i / σᵢ) (μ j / σⱼ) ρ +
        (μ i * μ j + ρ * σᵢ * σⱼ) * bivariateStdNormalCDF (μ i / σᵢ) (μ j / σⱼ) ρ := by
  have hi : 0 < S i i := by rw [← hiddenStdDev_sq hS i]; exact sq_pos_of_pos hσᵢ
  have hj : 0 < S j j := by rw [← hiddenStdDev_sq hS j]; exact sq_pos_of_pos hσⱼ
  have hωji := omegaThreshold_swap μ hS i j
  have hcross := integral_max_zero_mul_max_zero_of_abs_lt_one hW hS hi hj hρ
  dsimp only at hcross ⊢
  simpa only [relu_def, hiddenStdDev_def, hiddenCorr_def, omegaThreshold_def, stdNormalPDF_def,
    stdNormalCDF_def, bivariateStdNormalPDF_def, bivariateStdNormalCDF_def, hωji] using hcross

/-- In the special case `ρ_{ij} = 0` with `σ_i, σ_j > 0`, the cross-moment expression factors into
the product of univariate rectified Gaussian means:
`𝔼[X_i X_j] = [σ_i φ(μ_i / σ_i) + μ_i Φ(μ_i / σ_i)] [σ_j φ(μ_j / σ_j) + μ_j Φ(μ_j / σ_j)] =
𝔼[X_i] 𝔼[X_j]`. -/
theorem integral_X_mul_X_of_corr_zero {p : ℕ} {W : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i j : Fin p}
    (hσᵢ : 0 < hiddenStdDev S i) (hσⱼ : 0 < hiddenStdDev S j)
    (hρ : hiddenCorr S i j = 0) :
    let σᵢ := hiddenStdDev S i
    let σⱼ := hiddenStdDev S j
    ∫ ω, relu (W ω i) * relu (W ω j) ∂P =
      (σᵢ * stdNormalPDF (μ i / σᵢ) + μ i * stdNormalCDF (μ i / σᵢ)) *
        (σⱼ * stdNormalPDF (μ j / σⱼ) + μ j * stdNormalCDF (μ j / σⱼ)) ∧
    ∫ ω, relu (W ω i) * relu (W ω j) ∂P =
      (∫ ω, relu (W ω i) ∂P) * (∫ ω, relu (W ω j) ∂P) := by
  have hi : 0 < S i i := by rw [← hiddenStdDev_sq hS i]; exact sq_pos_of_pos hσᵢ
  have hj : 0 < S j j := by rw [← hiddenStdDev_sq hS j]; exact sq_pos_of_pos hσⱼ
  have hij : S i j = 0 := by
    have hdenom : hiddenStdDev S i * hiddenStdDev S j ≠ 0 := (mul_pos hσᵢ hσⱼ).ne'
    exact (div_eq_zero_iff.mp hρ).resolve_right hdenom
  have hprod := integral_max_zero_mul_max_zero_eq_mul_of_corr_zero hW hS hi hj hij
  have h1 := integral_X_coord_of_pos hW hS hσᵢ
  have h2 := integral_X_coord_of_pos hW hS hσⱼ
  dsimp only at h1 h2 ⊢
  simp_rw [relu_def] at h1 h2 ⊢
  exact ⟨by rw [hprod, h1, h2], hprod⟩

/-! ### 5. Specialization to Single-Hidden-Layer ReLU MLPs (§3–§4) -/

namespace SingleHiddenLayerMLP

variable {m p : ℕ} (net : SingleHiddenLayerMLP m p)

/-- Hidden unit standard deviation `σ_i = √(Σ_{ii})` where `Σ = A^T Λ A`. -/
noncomputable def hiddenStdDev (Lam : Matrix (Fin m) (Fin m) ℝ) (i : Fin p) : ℝ :=
  Papers.arxiv_2601_16830.hiddenStdDev (net.hiddenCov Lam) i

theorem hiddenStdDev_def (Lam : Matrix (Fin m) (Fin m) ℝ) (i : Fin p) :
    net.hiddenStdDev Lam i = √(net.hiddenCov Lam i i) :=
  rfl

/-- Correlation `ρ_{ij} = Σ_{ij} / (σ_i σ_j)` between hidden pre-activations `W_i` and `W_j`. -/
noncomputable def hiddenCorr (Lam : Matrix (Fin m) (Fin m) ℝ) (i j : Fin p) : ℝ :=
  Papers.arxiv_2601_16830.hiddenCorr (net.hiddenCov Lam) i j

theorem hiddenCorr_def (Lam : Matrix (Fin m) (Fin m) ℝ) (i j : Fin p) :
    net.hiddenCorr Lam i j =
      net.hiddenCov Lam i j / (net.hiddenStdDev Lam i * net.hiddenStdDev Lam j) :=
  rfl

/-- Transformed threshold `ω_{ij}` for the MLP hidden layer under input distribution `N(λ, Λ)`. -/
noncomputable def omegaThreshold (lam : EuclideanSpace ℝ (Fin m))
    (Lam : Matrix (Fin m) (Fin m) ℝ) (i j : Fin p) : ℝ :=
  Papers.arxiv_2601_16830.omegaThreshold (net.hiddenMean lam) (net.hiddenCov Lam) i j

/-- Closed-form rectified hidden mean `γ_i = 𝔼[X_i] = σ_i φ(μ_i / σ_i) + μ_i Φ(μ_i / σ_i)` for
Gaussian input `V ~ N(λ, Λ)` when `σ_i > 0`. -/
theorem hiddenRectifiedMean_of_pos {V : Ω → EuclideanSpace ℝ (Fin m)}
    {lam : EuclideanSpace ℝ (Fin m)} {Lam : Matrix (Fin m) (Fin m) ℝ}
    (hV : HasLaw V (multivariateGaussian lam Lam) P) (hLam : Lam.PosSemidef) {i : Fin p}
    (hσ : 0 < net.hiddenStdDev Lam i) :
    let μᵢ := net.hiddenMean lam i
    let σᵢ := net.hiddenStdDev Lam i
    net.hiddenRectifiedMean V P i =
      σᵢ * stdNormalPDF (μᵢ / σᵢ) + μᵢ * stdNormalCDF (μᵢ / σᵢ) :=
  integral_X_coord_of_pos (net.hasLaw_W hV hLam) (net.posSemidef_hiddenCov hLam) hσ

/-- Closed-form rectified hidden second moment
`𝔼[X_i^2] = μ_i σ_i φ(μ_i / σ_i) + (μ_i^2 + σ_i^2) Φ(μ_i / σ_i)` for Gaussian input `V ~ N(λ, Λ)`
when `σ_i > 0`. -/
theorem integral_X_sq_of_pos {V : Ω → EuclideanSpace ℝ (Fin m)}
    {lam : EuclideanSpace ℝ (Fin m)} {Lam : Matrix (Fin m) (Fin m) ℝ}
    (hV : HasLaw V (multivariateGaussian lam Lam) P) (hLam : Lam.PosSemidef) {i : Fin p}
    (hσ : 0 < net.hiddenStdDev Lam i) :
    let μᵢ := net.hiddenMean lam i
    let σᵢ := net.hiddenStdDev Lam i
    ∫ ω, (net.X V ω i) ^ 2 ∂P =
      μᵢ * σᵢ * stdNormalPDF (μᵢ / σᵢ) + (μᵢ ^ 2 + σᵢ ^ 2) * stdNormalCDF (μᵢ / σᵢ) :=
  integral_X_coord_sq_of_pos (net.hasLaw_W hV hLam) (net.posSemidef_hiddenCov hLam) hσ

/-- Closed-form diagonal rectified hidden variance entry `Γ_{ii} = 𝔼[X_i^2] - γ_i^2` for Gaussian
input `V ~ N(λ, Λ)` when `σ_i > 0`. -/
theorem hiddenRectifiedCov_diag_of_pos {V : Ω → EuclideanSpace ℝ (Fin m)}
    {lam : EuclideanSpace ℝ (Fin m)} {Lam : Matrix (Fin m) (Fin m) ℝ}
    (hV : HasLaw V (multivariateGaussian lam Lam) P) (hLam : Lam.PosSemidef) {i : Fin p}
    (hσ : 0 < net.hiddenStdDev Lam i) :
    let μᵢ := net.hiddenMean lam i
    let σᵢ := net.hiddenStdDev Lam i
    net.hiddenRectifiedCov V P i i =
      (μᵢ * σᵢ * stdNormalPDF (μᵢ / σᵢ) + (μᵢ ^ 2 + σᵢ ^ 2) * stdNormalCDF (μᵢ / σᵢ)) -
        (σᵢ * stdNormalPDF (μᵢ / σᵢ) + μᵢ * stdNormalCDF (μᵢ / σᵢ)) ^ 2 := by
  dsimp only
  rw [net.hiddenRectifiedCov_diag (net.hasLaw_W hV hLam) (net.posSemidef_hiddenCov hLam) i,
    net.integral_X_sq_of_pos hV hLam hσ, net.hiddenRectifiedMean_of_pos hV hLam hσ]

/-- Joint positivity probability `ℙ(X_i > 0 ∩ X_j > 0) = Φ_2(μ_i / σ_i, μ_j / σ_j; ρ_{ij})` for the
MLP hidden units when `σ_i, σ_j > 0`. -/
theorem prob_X_pos_inter_pos {V : Ω → EuclideanSpace ℝ (Fin m)}
    {lam : EuclideanSpace ℝ (Fin m)} {Lam : Matrix (Fin m) (Fin m) ℝ}
    (hV : HasLaw V (multivariateGaussian lam Lam) P) (hLam : Lam.PosSemidef) {i j : Fin p}
    (hσᵢ : 0 < net.hiddenStdDev Lam i) (hσⱼ : 0 < net.hiddenStdDev Lam j) :
    let μ := net.hiddenMean lam
    let σᵢ := net.hiddenStdDev Lam i
    let σⱼ := net.hiddenStdDev Lam j
    P.real {ω | 0 < net.X V ω i ∧ 0 < net.X V ω j} =
      bivariateStdNormalCDF (μ i / σᵢ) (μ j / σⱼ) (net.hiddenCorr Lam i j) :=
  Papers.arxiv_2601_16830.prob_X_pos_inter_pos
    (net.hasLaw_W hV hLam) (net.posSemidef_hiddenCov hLam) hσᵢ hσⱼ

/-- Conditional cross-moment `𝔼[X_i X_j | X_i > 0 ∩ X_j > 0]` for the MLP hidden units when
`σ_i, σ_j > 0` and `|ρ_{ij}| < 1`. -/
theorem condIntegral_X_mul_X_of_abs_corr_lt_one {V : Ω → EuclideanSpace ℝ (Fin m)}
    {lam : EuclideanSpace ℝ (Fin m)} {Lam : Matrix (Fin m) (Fin m) ℝ}
    (hV : HasLaw V (multivariateGaussian lam Lam) P) (hLam : Lam.PosSemidef) {i j : Fin p}
    (hσᵢ : 0 < net.hiddenStdDev Lam i) (hσⱼ : 0 < net.hiddenStdDev Lam j)
    (hρ : |net.hiddenCorr Lam i j| < 1) :
    let μ := net.hiddenMean lam; let ρ := net.hiddenCorr Lam i j
    let σᵢ := net.hiddenStdDev Lam i; let σⱼ := net.hiddenStdDev Lam j
    let ωᵢⱼ := net.omegaThreshold lam Lam i j; let ωⱼᵢ := net.omegaThreshold lam Lam j i
    ∫ ω, net.X V ω i * net.X V ω j
        ∂(P[|{ω | 0 < net.X V ω i ∧ 0 < net.X V ω j}]) =
      μ i * μ j + ρ * σᵢ * σⱼ +
        (μ j * σᵢ * stdNormalPDF (μ i / σᵢ) * stdNormalCDF ωⱼᵢ +
          μ i * σⱼ * stdNormalPDF (μ j / σⱼ) * stdNormalCDF ωᵢⱼ +
          σᵢ * σⱼ * (1 - ρ ^ 2) * bivariateStdNormalPDF (μ i / σᵢ) (μ j / σⱼ) ρ) /
          bivariateStdNormalCDF (μ i / σᵢ) (μ j / σⱼ) ρ :=
  Papers.arxiv_2601_16830.condIntegral_X_mul_X_of_abs_corr_lt_one
    (net.hasLaw_W hV hLam) (net.posSemidef_hiddenCov hLam) hσᵢ hσⱼ hρ

/-- Closed-form cross-moment `𝔼[X_i X_j]` for the MLP hidden units when `σ_i, σ_j > 0` and
`|ρ_{ij}| < 1`. -/
theorem integral_X_mul_X_of_abs_corr_lt_one {V : Ω → EuclideanSpace ℝ (Fin m)}
    {lam : EuclideanSpace ℝ (Fin m)} {Lam : Matrix (Fin m) (Fin m) ℝ}
    (hV : HasLaw V (multivariateGaussian lam Lam) P) (hLam : Lam.PosSemidef) {i j : Fin p}
    (hσᵢ : 0 < net.hiddenStdDev Lam i) (hσⱼ : 0 < net.hiddenStdDev Lam j)
    (hρ : |net.hiddenCorr Lam i j| < 1) :
    let μ := net.hiddenMean lam; let ρ := net.hiddenCorr Lam i j
    let σᵢ := net.hiddenStdDev Lam i; let σⱼ := net.hiddenStdDev Lam j
    let ωᵢⱼ := net.omegaThreshold lam Lam i j; let ωⱼᵢ := net.omegaThreshold lam Lam j i
    ∫ ω, net.X V ω i * net.X V ω j ∂P =
      μ j * σᵢ * stdNormalPDF (μ i / σᵢ) * stdNormalCDF ωⱼᵢ +
        μ i * σⱼ * stdNormalPDF (μ j / σⱼ) * stdNormalCDF ωᵢⱼ +
        σᵢ * σⱼ * (1 - ρ ^ 2) * bivariateStdNormalPDF (μ i / σᵢ) (μ j / σⱼ) ρ +
        (μ i * μ j + ρ * σᵢ * σⱼ) * bivariateStdNormalCDF (μ i / σᵢ) (μ j / σⱼ) ρ :=
  Papers.arxiv_2601_16830.integral_X_mul_X_of_abs_corr_lt_one
    (net.hasLaw_W hV hLam) (net.posSemidef_hiddenCov hLam) hσᵢ hσⱼ hρ

/-- Closed-form covariance entry `Γ_{ij} = 𝔼[X_i X_j] - γ_i γ_j` for the MLP hidden units when
`σ_i, σ_j > 0` and `|ρ_{ij}| < 1`. -/
theorem hiddenRectifiedCov_of_abs_corr_lt_one {V : Ω → EuclideanSpace ℝ (Fin m)}
    {lam : EuclideanSpace ℝ (Fin m)} {Lam : Matrix (Fin m) (Fin m) ℝ}
    (hV : HasLaw V (multivariateGaussian lam Lam) P) (hLam : Lam.PosSemidef) {i j : Fin p}
    (hσᵢ : 0 < net.hiddenStdDev Lam i) (hσⱼ : 0 < net.hiddenStdDev Lam j)
    (hρ : |net.hiddenCorr Lam i j| < 1) :
    let μ := net.hiddenMean lam; let ρ := net.hiddenCorr Lam i j
    let σᵢ := net.hiddenStdDev Lam i; let σⱼ := net.hiddenStdDev Lam j
    let ωᵢⱼ := net.omegaThreshold lam Lam i j; let ωⱼᵢ := net.omegaThreshold lam Lam j i
    net.hiddenRectifiedCov V P i j =
      (μ j * σᵢ * stdNormalPDF (μ i / σᵢ) * stdNormalCDF ωⱼᵢ +
        μ i * σⱼ * stdNormalPDF (μ j / σⱼ) * stdNormalCDF ωᵢⱼ +
        σᵢ * σⱼ * (1 - ρ ^ 2) * bivariateStdNormalPDF (μ i / σᵢ) (μ j / σⱼ) ρ +
        (μ i * μ j + ρ * σᵢ * σⱼ) * bivariateStdNormalCDF (μ i / σᵢ) (μ j / σⱼ) ρ) -
      (σᵢ * stdNormalPDF (μ i / σᵢ) + μ i * stdNormalCDF (μ i / σᵢ)) *
        (σⱼ * stdNormalPDF (μ j / σⱼ) + μ j * stdNormalCDF (μ j / σⱼ)) := by
  dsimp only
  rw [net.hiddenRectifiedCov_apply (net.hasLaw_W hV hLam) (net.posSemidef_hiddenCov hLam) i j,
    net.integral_X_mul_X_of_abs_corr_lt_one hV hLam hσᵢ hσⱼ hρ,
    net.hiddenRectifiedMean_of_pos hV hLam hσᵢ,
    net.hiddenRectifiedMean_of_pos hV hLam hσⱼ]

/-- Uncorrelated reduction (`ρ_{ij} = 0`) for the MLP hidden units:
`𝔼[X_i X_j] = 𝔼[X_i] 𝔼[X_j]` and `Γ_{ij} = 0`. -/
theorem integral_X_mul_X_of_corr_zero {V : Ω → EuclideanSpace ℝ (Fin m)}
    {lam : EuclideanSpace ℝ (Fin m)} {Lam : Matrix (Fin m) (Fin m) ℝ}
    (hV : HasLaw V (multivariateGaussian lam Lam) P) (hLam : Lam.PosSemidef) {i j : Fin p}
    (hσᵢ : 0 < net.hiddenStdDev Lam i) (hσⱼ : 0 < net.hiddenStdDev Lam j)
    (hρ : net.hiddenCorr Lam i j = 0) :
    ∫ ω, net.X V ω i * net.X V ω j ∂P =
      net.hiddenRectifiedMean V P i * net.hiddenRectifiedMean V P j :=
  (Papers.arxiv_2601_16830.integral_X_mul_X_of_corr_zero
    (net.hasLaw_W hV hLam) (net.posSemidef_hiddenCov hLam) hσᵢ hσⱼ hρ).2

/-- When `ρ_{ij} = 0` and `σ_i, σ_j > 0`, the rectified hidden covariance entry `Γ_{ij}` vanishes.
-/
theorem hiddenRectifiedCov_of_corr_zero {V : Ω → EuclideanSpace ℝ (Fin m)}
    {lam : EuclideanSpace ℝ (Fin m)} {Lam : Matrix (Fin m) (Fin m) ℝ}
    (hV : HasLaw V (multivariateGaussian lam Lam) P) (hLam : Lam.PosSemidef) {i j : Fin p}
    (hσᵢ : 0 < net.hiddenStdDev Lam i) (hσⱼ : 0 < net.hiddenStdDev Lam j)
    (hρ : net.hiddenCorr Lam i j = 0) :
    net.hiddenRectifiedCov V P i j = 0 := by
  rw [net.hiddenRectifiedCov_apply (net.hasLaw_W hV hLam) (net.posSemidef_hiddenCov hLam) i j,
    net.integral_X_mul_X_of_corr_zero hV hLam hσᵢ hσⱼ hρ, sub_self]

end SingleHiddenLayerMLP

end Papers.arxiv_2601_16830

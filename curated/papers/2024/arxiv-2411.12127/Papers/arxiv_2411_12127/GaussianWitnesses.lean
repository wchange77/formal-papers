module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Friedbaum, Sudarshan Adiga, Ravi
   Tandon, "Fine-Grained Uncertainty Quantification via Collisions", arXiv:2411.12127,
   https://arxiv.org/abs/2411.12127, DOI: https://doi.org/10.1109/tit.2026.3675977. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PaperLib.Statistics.Bayesian.NaiveBayes
public import Papers.arxiv_2411_12127.PosteriorEstimation

/-!
# Gaussian Case Studies and Joint Non-Vacuity Witness

Concrete univariate and multivariate isotropic Gaussian instantiations from Friedbaum, Adiga, and
Tandon, *"Fine-Grained Uncertainty Quantification via Collisions"* (`arXiv:2411.12127`):

1. **Univariate symmetric Gaussians $\mathcal{N}(\pm \mu, 1)$**: `gaussianSymmetricMixture`,
exact hyperbolic-secant representation
   `S_{0, 1}(\mu) = \frac{1}{2} e^{-\mu^2 / 2} \int \frac{\phi(x)}{\cosh(\mu x)}\,dx`, attainment
   `S_{0, 1}(0) = 1 / 2` (`D_{\mathrm{collision}} = 0`), and strict separation
   `0 < S_{0, 1}(\mu) < 1 / 2` (`0 < D_{\mathrm{collision}} < 1`) for `\mu \ne 0`.
2. **Multivariate isotropic Gaussian mixtures $\mathcal{N}(\mu_k, I_d)$**:
`isotropicGaussianPDF`, `isotropicGaussianMixture`, exact
   posterior and collision-matrix integral formulas, and Synthetic Scenario A (`d = 4, K = 3`,
   `\mu_1 = 0.25\cdot\mathbf{1}, \mu_2 = -0.25\cdot\mathbf{1}, \mu_3 = 1.25\cdot\mathbf{1}`).
3. **Joint non-vacuity witness (`joint_main_theorems_witness`)**: a concrete well-separated
   `d = 4, K = 3` uniform-prior isotropic Gaussian mixture in `EuclideanSpace ℝ (Fin 4)` jointly
   satisfying the hypotheses and conclusions of double stochasticity, strict diagonal dominance,
   unique Gramian recovery, Theorem 3 /
   Algorithm 2 posterior inversion, Lemma 4 error
   stability, and Theorem 2 PAC generalization.

## Main declarations

* `Papers.arxiv_2411_12127.gaussianSymmetricMixture`,
  `Papers.arxiv_2411_12127.collisionMatrix_gaussianSymmetricMixture_zero_one_eq_cosh`,
  `Papers.arxiv_2411_12127.collisionMatrix_gaussianSymmetricMixture_zero`,
  `Papers.arxiv_2411_12127.collisionMatrix_gaussianSymmetricMixture_pos`,
  `Papers.arxiv_2411_12127.collisionMatrix_gaussianSymmetricMixture_lt_half_of_ne_zero`.
* `Papers.arxiv_2411_12127.isotropicGaussianPDF`,
  `Papers.arxiv_2411_12127.integral_isotropicGaussianPDF_eq_one`,
  `Papers.arxiv_2411_12127.isotropicGaussianMixture`,
  `Papers.arxiv_2411_12127.scenarioAMeansThree`,
  `Papers.arxiv_2411_12127.collisionMatrix_scenarioAMixtureThree_mem_doublyStochastic`.
* `Papers.arxiv_2411_12127.joint_main_theorems_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2411.12127`):

* `\label{fig:C-Distance}` (lines 325–343): `gaussianSymmetricMixture`,
  `collisionMatrix_gaussianSymmetricMixture_zero_one_eq_cosh`,
  `collisionMatrix_gaussianSymmetricMixture_zero`,
  `collisionMatrix_gaussianSymmetricMixture_pos`,
  `collisionMatrix_gaussianSymmetricMixture_lt_half_of_ne_zero`.
* `\label{app:synth_details}` (lines 1123–1138): `isotropicGaussianPDF`,
  `integral_isotropicGaussianPDF_eq_one`, `isotropicGaussianMixture`, `scenarioAMeansThree`,
  `scenarioAMixtureThree`, `collisionMatrix_scenarioAMixtureThree_mem_doublyStochastic`.
* Joint non-vacuity across `\label{thm:collision_properties}`,
  `\label{lemma:error_bound}`: `joint_main_theorems_witness`.
-/

public section
namespace Papers.arxiv_2411_12127

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Matrix Matrix.Norms.Operator

/-! ### Section 2.3 (Figure 2): Univariate symmetric Gaussians `𝒩(±μ, 1)` -/

section UnivariateSymmetricGaussian

/-- Uniform-prior binary Gaussian mixture on `ℝ × Fin 2` with class densities `𝒩(μ, 1)` and
`𝒩(-μ, 1)`. -/
noncomputable def gaussianSymmetricMixture (μ : ℝ) : Measure (ℝ × Fin 2) :=
  mixtureJointMeasure volume ![(1 / 2 : ℝ), 1 / 2] ![gaussianPDFReal μ 1, gaussianPDFReal (-μ) 1]

lemma gaussianSymmetricMixture_def (μ : ℝ) :
    gaussianSymmetricMixture μ =
      mixtureJointMeasure volume ![(1 / 2 : ℝ), 1 / 2]
        ![gaussianPDFReal μ 1, gaussianPDFReal (-μ) 1] := by rfl

/-- `gaussianSymmetricMixture μ` is a probability measure for every `μ : ℝ`. -/
theorem isProbabilityMeasure_gaussianSymmetricMixture (μ : ℝ) :
    IsProbabilityMeasure (gaussianSymmetricMixture μ) := by
  have hπ_nn : ∀ k : Fin 2, 0 ≤ ![(1 / 2 : ℝ), 1 / 2] k := fun k ↦ by fin_cases k <;> norm_num
  have hπ_sum : ∑ k : Fin 2, ![(1 / 2 : ℝ), 1 / 2] k = 1 := by simp [Fin.sum_univ_two]; norm_num
  have hf_nn : ∀ (k : Fin 2) x, 0 ≤ ![gaussianPDFReal μ 1, gaussianPDFReal (-μ) 1] k x :=
    fun k x ↦ by fin_cases k <;> exact gaussianPDFReal_nonneg _ _ x
  have hf_int : ∀ k : Fin 2, ∫ x, ![gaussianPDFReal μ 1, gaussianPDFReal (-μ) 1] k x = 1 :=
    fun k ↦ by fin_cases k <;> exact integral_gaussianPDFReal_eq_one _ one_ne_zero
  rw [gaussianSymmetricMixture_def]
  exact isProbabilityMeasure_mixtureJointMeasure hπ_nn hπ_sum hf_nn hf_int

/-- Off-diagonal collision probability `S_{0, 1}(μ)` for `𝒩(μ, 1)` and `𝒩(-μ, 1)`. -/
theorem collisionMatrix_gaussianSymmetricMixture_zero_one (μ : ℝ) :
    collisionMatrix (gaussianSymmetricMixture μ) 0 1 =
      ∫ x : ℝ, gaussianPDFReal μ 1 x * gaussianPDFReal (-μ) 1 x /
        (gaussianPDFReal μ 1 x + gaussianPDFReal (-μ) 1 x) := by
  rw [gaussianSymmetricMixture_def]
  exact collisionMatrix_binary_uniform_zero_one
    (measurable_gaussianPDFReal μ 1) (measurable_gaussianPDFReal (-μ) 1)
    (gaussianPDFReal_nonneg μ 1) (gaussianPDFReal_nonneg (-μ) 1)
    (integral_gaussianPDFReal_eq_one μ one_ne_zero)
    (integral_gaussianPDFReal_eq_one (-μ) one_ne_zero)

private lemma gaussianPDFReal_shift_eq (μ x : ℝ) :
    gaussianPDFReal μ 1 x = Real.exp (-μ ^ 2 / 2) * Real.exp (μ * x) * gaussianPDFReal 0 1 x := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have hsq : -(x - μ) ^ 2 / 2 = -μ ^ 2 / 2 + μ * x + -x ^ 2 / 2 := by ring
  rw [hsq, Real.exp_add, Real.exp_add]
  ring

private lemma gaussianPDFReal_pair_ratio_eq_cosh (μ x : ℝ) :
    gaussianPDFReal μ 1 x * gaussianPDFReal (-μ) 1 x /
        (gaussianPDFReal μ 1 x + gaussianPDFReal (-μ) 1 x) =
      (Real.exp (-μ ^ 2 / 2) / 2) * (gaussianPDFReal 0 1 x / Real.cosh (μ * x)) := by
  have hpos₀ : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hexp_pos : 0 < Real.exp (-μ ^ 2 / 2) := Real.exp_pos _
  have hcosh_pos : 0 < Real.cosh (μ * x) := Real.cosh_pos _
  have h1 := gaussianPDFReal_shift_eq μ x
  have h2 : gaussianPDFReal (-μ) 1 x =
      Real.exp (-μ ^ 2 / 2) * Real.exp (-(μ * x)) * gaussianPDFReal 0 1 x := by
    simpa [neg_sq, neg_mul] using gaussianPDFReal_shift_eq (-μ) x
  rw [h1, h2, Real.cosh_eq]
  have hsum_ne : Real.exp (μ * x) + Real.exp (-(μ * x)) ≠ 0 := by positivity
  field_simp [hpos₀.ne', hexp_pos.ne', hcosh_pos.ne', hsum_ne]
  rw [← Real.exp_add]
  ring_nf
  simp

/-- Closed-form hyperbolic-secant representation of `S_{0, 1}(μ)` for `𝒩(±μ, 1)`. -/
theorem collisionMatrix_gaussianSymmetricMixture_zero_one_eq_cosh (μ : ℝ) :
    collisionMatrix (gaussianSymmetricMixture μ) 0 1 =
      (Real.exp (-μ ^ 2 / 2) / 2) * ∫ x : ℝ, gaussianPDFReal 0 1 x / Real.cosh (μ * x) := by
  rw [collisionMatrix_gaussianSymmetricMixture_zero_one]
  simp_rw [gaussianPDFReal_pair_ratio_eq_cosh]
  rw [integral_const_mul]

/-- At `μ = 0`, `S_{0, 1}(0) = 1 / 2` and the collision divergence between `𝒩(0, 1)` and
`𝒩(0, 1)` vanishes. -/
theorem collisionMatrix_gaussianSymmetricMixture_zero :
    collisionMatrix (gaussianSymmetricMixture 0) 0 1 = 1 / 2 ∧
      InformationTheory.collisionDiv
        (volume.withDensity (ENNReal.ofReal ∘ gaussianPDFReal 0 1))
        (volume.withDensity (ENNReal.ofReal ∘ gaussianPDFReal (-0) 1)) = 0 := by
  have hS : collisionMatrix (gaussianSymmetricMixture 0) 0 1 = 1 / 2 := by
    rw [collisionMatrix_gaussianSymmetricMixture_zero_one_eq_cosh]
    simp [integral_gaussianPDFReal_eq_one 0 one_ne_zero]
  refine ⟨hS, ?_⟩
  have hdiv := one_sub_two_mul_collisionMatrix_binary_uniform_eq_collisionDiv
    (μ := (volume : Measure ℝ))
    (measurable_gaussianPDFReal 0 1) (measurable_gaussianPDFReal (-0) 1)
    (gaussianPDFReal_nonneg 0 1) (gaussianPDFReal_nonneg (-0) 1)
    (integral_gaussianPDFReal_eq_one 0 one_ne_zero)
    (integral_gaussianPDFReal_eq_one (-0) one_ne_zero)
  rw [← gaussianSymmetricMixture_def, hS] at hdiv
  simp only [neg_zero] at hdiv ⊢
  linarith

private lemma one_le_cosh_real (y : ℝ) : 1 ≤ Real.cosh y := by
  rw [Real.cosh_eq]
  linarith [Real.add_one_le_exp y, Real.add_one_le_exp (-y)]

/-- For every `μ : ℝ`, `0 < S_{0, 1}(μ)` and `D_collision(𝒩(μ, 1), 𝒩(-μ, 1)) < 1`. -/
theorem collisionMatrix_gaussianSymmetricMixture_pos (μ : ℝ) :
    0 < collisionMatrix (gaussianSymmetricMixture μ) 0 1 ∧
      InformationTheory.collisionDiv
        (volume.withDensity (ENNReal.ofReal ∘ gaussianPDFReal μ 1))
        (volume.withDensity (ENNReal.ofReal ∘ gaussianPDFReal (-μ) 1)) < 1 := by
  have hpos_pt : ∀ x : ℝ, 0 < gaussianPDFReal 0 1 x / Real.cosh (μ * x) := fun x ↦
    div_pos (gaussianPDFReal_pos 0 1 x one_ne_zero) (Real.cosh_pos _)
  have hint : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 x / Real.cosh (μ * x)) :=
    (integrable_gaussianPDFReal 0 1).mono'
      ((measurable_gaussianPDFReal 0 1).div (Real.measurable_cosh.comp (measurable_const.mul
        measurable_id))).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (hpos_pt x).le]
        exact div_le_self (gaussianPDFReal_nonneg 0 1 x) (one_le_cosh_real _))
  have hsupp : Function.support (fun x : ℝ ↦ gaussianPDFReal 0 1 x / Real.cosh (μ * x)) =
      Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (hpos_pt x).ne'
  have hint_pos : 0 < ∫ x : ℝ, gaussianPDFReal 0 1 x / Real.cosh (μ * x) :=
    (integral_pos_iff_support_of_nonneg (fun x ↦ (hpos_pt x).le) hint).mpr
      (by rw [hsupp]; simp)
  have hS_pos : 0 < collisionMatrix (gaussianSymmetricMixture μ) 0 1 := by
    rw [collisionMatrix_gaussianSymmetricMixture_zero_one_eq_cosh]
    exact mul_pos (div_pos (Real.exp_pos _) zero_lt_two) hint_pos
  refine ⟨hS_pos, ?_⟩
  have hdiv := one_sub_two_mul_collisionMatrix_binary_uniform_eq_collisionDiv
    (μ := (volume : Measure ℝ))
    (measurable_gaussianPDFReal μ 1) (measurable_gaussianPDFReal (-μ) 1)
    (gaussianPDFReal_nonneg μ 1) (gaussianPDFReal_nonneg (-μ) 1)
    (integral_gaussianPDFReal_eq_one μ one_ne_zero)
    (integral_gaussianPDFReal_eq_one (-μ) one_ne_zero)
  rw [← gaussianSymmetricMixture_def] at hdiv
  linarith

/-- For every `μ ≠ 0`, `S_{0, 1}(μ) < 1 / 2` and `0 < D_collision(𝒩(μ, 1), 𝒩(-μ, 1))`. -/
theorem collisionMatrix_gaussianSymmetricMixture_lt_half_of_ne_zero {μ : ℝ} (hμ : μ ≠ 0) :
    collisionMatrix (gaussianSymmetricMixture μ) 0 1 < 1 / 2 ∧
      0 < InformationTheory.collisionDiv
        (volume.withDensity (ENNReal.ofReal ∘ gaussianPDFReal μ 1))
        (volume.withDensity (ENNReal.ofReal ∘ gaussianPDFReal (-μ) 1)) := by
  have hle : collisionMatrix (gaussianSymmetricMixture μ) 0 1 ≤ 1 / 2 := by
    rw [gaussianSymmetricMixture_def]
    exact collisionMatrix_binary_uniform_le_half
      (measurable_gaussianPDFReal μ 1) (measurable_gaussianPDFReal (-μ) 1)
      (gaussianPDFReal_nonneg μ 1) (gaussianPDFReal_nonneg (-μ) 1)
      (integral_gaussianPDFReal_eq_one μ one_ne_zero)
      (integral_gaussianPDFReal_eq_one (-μ) one_ne_zero)
  have hne : collisionMatrix (gaussianSymmetricMixture μ) 0 1 ≠ 1 / 2 := by
    intro heq
    rw [gaussianSymmetricMixture_def] at heq
    have hmeas_eq := (collisionMatrix_binary_uniform_eq_half_iff_eq
      (measurable_gaussianPDFReal μ 1) (measurable_gaussianPDFReal (-μ) 1)
      (gaussianPDFReal_nonneg μ 1) (gaussianPDFReal_nonneg (-μ) 1)
      (integral_gaussianPDFReal_eq_one μ one_ne_zero)
      (integral_gaussianPDFReal_eq_one (-μ) one_ne_zero)).mp heq
    have hae_enn := (withDensity_eq_iff_of_sigmaFinite
      (measurable_gaussianPDFReal μ 1).ennreal_ofReal.aemeasurable
      (measurable_gaussianPDFReal (-μ) 1).ennreal_ofReal.aemeasurable).mp hmeas_eq
    have hae : (fun x : ℝ ↦ gaussianPDFReal μ 1 x - gaussianPDFReal (-μ) 1 x) =ᵐ[volume] 0 :=
      hae_enn.mono fun x hx ↦ sub_eq_zero.mpr <|
        (ENNReal.ofReal_eq_ofReal_iff (gaussianPDFReal_nonneg μ 1 x)
          (gaussianPDFReal_nonneg (-μ) 1 x)).mp hx
    have hcont : Continuous (fun x : ℝ ↦ gaussianPDFReal μ 1 x - gaussianPDFReal (-μ) 1 x) := by
      unfold gaussianPDFReal
      fun_prop
    have hopen : IsOpen {x : ℝ | gaussianPDFReal μ 1 x - gaussianPDFReal (-μ) 1 x ≠ 0} :=
      isOpen_ne_fun hcont continuous_const
    have hzero_set : {x : ℝ | gaussianPDFReal μ 1 x - gaussianPDFReal (-μ) 1 x ≠ 0} = ∅ :=
      (hopen.measure_eq_zero_iff volume).mp (ae_iff.mp hae)
    have h1 : gaussianPDFReal μ 1 1 - gaussianPDFReal (-μ) 1 1 = 0 := by
      by_contra h1_ne
      have hmem : (1 : ℝ) ∈ {x : ℝ | gaussianPDFReal μ 1 x - gaussianPDFReal (-μ) 1 x ≠ 0} :=
        h1_ne
      rw [hzero_set] at hmem
      exact Set.notMem_empty 1 hmem
    have h1_eq := sub_eq_zero.mp h1
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one] at h1_eq
    have hinv : ((√(2 * Real.pi))⁻¹ : ℝ) ≠ 0 := by positivity
    have hexp := Real.exp_injective (mul_left_cancel₀ hinv h1_eq)
    have : μ = 0 := by linarith
    exact hμ this
  have hlt : collisionMatrix (gaussianSymmetricMixture μ) 0 1 < 1 / 2 := lt_of_le_of_ne hle hne
  refine ⟨hlt, ?_⟩
  have hdiv := one_sub_two_mul_collisionMatrix_binary_uniform_eq_collisionDiv
    (μ := (volume : Measure ℝ))
    (measurable_gaussianPDFReal μ 1) (measurable_gaussianPDFReal (-μ) 1)
    (gaussianPDFReal_nonneg μ 1) (gaussianPDFReal_nonneg (-μ) 1)
    (integral_gaussianPDFReal_eq_one μ one_ne_zero)
    (integral_gaussianPDFReal_eq_one (-μ) one_ne_zero)
  rw [← gaussianSymmetricMixture_def] at hdiv
  linarith

end UnivariateSymmetricGaussian

/-! ### Appendix 6.4.1: Multivariate isotropic Gaussian mixtures `𝒩(μ_k, I_d)` -/

section MultivariateIsotropicGaussian

/-- Density of the `d`-dimensional isotropic Gaussian `𝒩(μ, I_d)` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def isotropicGaussianPDF {d : ℕ} (μ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  diagonalGaussianPDFReal (fun i ↦ μ.ofLp i) (fun _ ↦ 1) (fun i ↦ x.ofLp i)

lemma isotropicGaussianPDF_def {d : ℕ} (μ x : EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianPDF μ x =
      diagonalGaussianPDFReal (fun i ↦ μ.ofLp i) (fun _ ↦ 1) (fun i ↦ x.ofLp i) := by rfl

lemma measurable_isotropicGaussianPDF {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) :
    Measurable (isotropicGaussianPDF μ) := by
  unfold isotropicGaussianPDF
  rw [diagonalGaussianPDFReal_def]
  fun_prop

lemma isotropicGaussianPDF_nonneg {d : ℕ} (μ x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ isotropicGaussianPDF μ x :=
  diagonalGaussianPDFReal_nonneg _ _ _

lemma isotropicGaussianPDF_pos {d : ℕ} (μ x : EuclideanSpace ℝ (Fin d)) :
    0 < isotropicGaussianPDF μ x :=
  diagonalGaussianPDFReal_pos _ (fun _ ↦ one_ne_zero) _

lemma isotropicGaussianPDF_eq_exp {d : ℕ} (μ x : EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianPDF μ x =
      (√(2 * Real.pi))⁻¹ ^ d * Real.exp (-‖x - μ‖ ^ 2 / 2) := by
  rw [isotropicGaussianPDF_def, diagonalGaussianPDFReal_eq_prod_exp]
  have hprod : (∏ _ : Fin d, (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹) =
      (√(2 * Real.pi))⁻¹ ^ d := by
    simp [Finset.prod_const, Fintype.card_fin]
  have hnorm : ∑ i : Fin d, (x.ofLp i - μ.ofLp i) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) =
      ‖x - μ‖ ^ 2 / 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, NNReal.coe_one, mul_one, ← Finset.sum_div]
  rw [hprod, hnorm, neg_div]

/-- Every isotropic Gaussian density `isotropicGaussianPDF μ` integrates to `1` over
`EuclideanSpace ℝ (Fin d)`. -/
theorem integral_isotropicGaussianPDF_eq_one {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d), isotropicGaussianPDF μ x = 1 := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hcomp : ∀ x : EuclideanSpace ℝ (Fin d),
      isotropicGaussianPDF μ x =
        diagonalGaussianPDFReal (fun i ↦ μ.ofLp i) (fun _ ↦ 1)
          ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm x) := fun x ↦ by
    simp [isotropicGaussianPDF_def, MeasurableEquiv.toLp_symm_apply]
  simp_rw [hcomp]
  rw [hmp.integral_comp']
  exact integral_diagonalGaussianPDFReal_fin_eq_one _ (fun _ ↦ one_ne_zero)

/-- `K`-class isotropic Gaussian mixture on `EuclideanSpace ℝ (Fin d) × Fin K` with priors `π` and
class means `μ`. -/
noncomputable def isotropicGaussianMixture {d K : ℕ} (π : Fin K → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d) × Fin K) :=
  mixtureJointMeasure volume π (fun k ↦ isotropicGaussianPDF (μ k))

lemma isotropicGaussianMixture_def {d K : ℕ} (π : Fin K → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianMixture π μ =
      mixtureJointMeasure volume π (fun k ↦ isotropicGaussianPDF (μ k)) := by rfl

/-- `isotropicGaussianMixture π μ` is a probability measure whenever `π` lies on the simplex. -/
theorem isProbabilityMeasure_isotropicGaussianMixture {d K : ℕ} {π : Fin K → ℝ}
    (hπ_nn : ∀ k, 0 ≤ π k) (hπ_sum : ∑ k, π k = 1)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (isotropicGaussianMixture π μ) := by
  rw [isotropicGaussianMixture_def]
  exact isProbabilityMeasure_mixtureJointMeasure hπ_nn hπ_sum
    (fun k x ↦ isotropicGaussianPDF_nonneg (μ k) x)
    (fun k ↦ integral_isotropicGaussianPDF_eq_one (μ k))

/-- Uniform-prior collision matrix formula for `isotropicGaussianMixture`
(`\eqref{eqn:element_expanded}`). -/
theorem collisionMatrix_isotropicGaussianMixture_uniform {d K : ℕ}
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i j : Fin K) :
    collisionMatrix (isotropicGaussianMixture (fun _ : Fin K ↦ (K : ℝ)⁻¹) μ) i j =
      ∫ x : EuclideanSpace ℝ (Fin d),
        isotropicGaussianPDF (μ i) x * isotropicGaussianPDF (μ j) x /
          ∑ k : Fin K, isotropicGaussianPDF (μ k) x := by
  rw [isotropicGaussianMixture_def]
  exact collisionMatrix_mixtureJointMeasure_euclidean_uniform
    (fun k ↦ measurable_isotropicGaussianPDF (μ k))
    (fun k x ↦ isotropicGaussianPDF_nonneg (μ k) x)
    (fun k ↦ integral_isotropicGaussianPDF_eq_one (μ k)) i j

/-- Synthetic Scenario A (`d = 4, K = 3`) means from Appendix 6.4.1:
`μ_1 = 0.25 · 1`, `μ_2 = -0.25 · 1`, `μ_3 = 1.25 · 1`. -/
noncomputable def scenarioAMeansThree : Fin 3 → EuclideanSpace ℝ (Fin 4)
  | 0 => WithLp.toLp 2 fun _ : Fin 4 ↦ (1 / 4 : ℝ)
  | 1 => WithLp.toLp 2 fun _ : Fin 4 ↦ (-1 / 4 : ℝ)
  | 2 => WithLp.toLp 2 fun _ : Fin 4 ↦ (5 / 4 : ℝ)

/-- Uniform-prior `K = 3, d = 4` isotropic Gaussian mixture for Synthetic Scenario A. -/
noncomputable def scenarioAMixtureThree : Measure (EuclideanSpace ℝ (Fin 4) × Fin 3) :=
  isotropicGaussianMixture (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) scenarioAMeansThree

lemma scenarioAMixtureThree_def :
    scenarioAMixtureThree =
      isotropicGaussianMixture (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) scenarioAMeansThree := by rfl

/-- `scenarioAMixtureThree` is a probability measure whose collision matrix is symmetric and doubly
stochastic. -/
theorem collisionMatrix_scenarioAMixtureThree_mem_doublyStochastic :
    IsProbabilityMeasure scenarioAMixtureThree ∧
      collisionMatrix scenarioAMixtureThree ∈ doublyStochastic ℝ (Fin 3) := by
  have hπ_nn : ∀ k : Fin 3, 0 ≤ (1 / 3 : ℝ) := fun _ ↦ by norm_num
  have hπ_sum : ∑ _ : Fin 3, (1 / 3 : ℝ) = 1 := by simp
  have hprob : IsProbabilityMeasure scenarioAMixtureThree :=
    isProbabilityMeasure_isotropicGaussianMixture hπ_nn hπ_sum scenarioAMeansThree
  refine ⟨hprob, collisionMatrix_mem_doublyStochastic_of_uniform scenarioAMixtureThree fun k ↦ ?_⟩
  rw [scenarioAMixtureThree_def, isotropicGaussianMixture_def,
    classPrior_mixtureJointMeasure (μ := (volume : Measure (EuclideanSpace ℝ (Fin 4))))
      (f := fun j ↦ isotropicGaussianPDF (d := 4) (scenarioAMeansThree j))
      (hπ_nn k) (fun x ↦ isotropicGaussianPDF_nonneg (d := 4) (scenarioAMeansThree k) x)
      (integral_isotropicGaussianPDF_eq_one (d := 4) (scenarioAMeansThree k)), Fintype.card_fin]
  norm_num

end MultivariateIsotropicGaussian

/-! ### Joint non-vacuity witness across all main theorems -/

section JointWitness

private lemma isotropicGaussianPDF_mul_le_exp_mid {d : ℕ}
    (μ₁ μ₂ x : EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianPDF μ₁ x * isotropicGaussianPDF μ₂ x /
        (isotropicGaussianPDF μ₁ x + isotropicGaussianPDF μ₂ x) ≤
      (1 / 2 : ℝ) * Real.exp (-‖μ₁ - μ₂‖ ^ 2 / 8) *
        isotropicGaussianPDF ((1 / 2 : ℝ) • (μ₁ + μ₂)) x := by
  have hf₁ := isotropicGaussianPDF_pos μ₁ x
  have hf₂ := isotropicGaussianPDF_pos μ₂ x
  have hamgm : isotropicGaussianPDF μ₁ x * isotropicGaussianPDF μ₂ x /
      (isotropicGaussianPDF μ₁ x + isotropicGaussianPDF μ₂ x) ≤
      (1 / 2 : ℝ) * √(isotropicGaussianPDF μ₁ x * isotropicGaussianPDF μ₂ x) := by
    have hsum : 2 * √(isotropicGaussianPDF μ₁ x * isotropicGaussianPDF μ₂ x) ≤
        isotropicGaussianPDF μ₁ x + isotropicGaussianPDF μ₂ x := by
      nlinarith [sq_nonneg (√(isotropicGaussianPDF μ₁ x) - √(isotropicGaussianPDF μ₂ x)),
        Real.sq_sqrt hf₁.le, Real.sq_sqrt hf₂.le, Real.sqrt_mul hf₁.le (isotropicGaussianPDF μ₂ x)]
    rw [div_le_iff₀ (add_pos hf₁ hf₂)]
    have hsq : √(isotropicGaussianPDF μ₁ x * isotropicGaussianPDF μ₂ x) *
        √(isotropicGaussianPDF μ₁ x * isotropicGaussianPDF μ₂ x) =
        isotropicGaussianPDF μ₁ x * isotropicGaussianPDF μ₂ x :=
      Real.mul_self_sqrt (mul_nonneg hf₁.le hf₂.le)
    nlinarith [Real.sqrt_nonneg (isotropicGaussianPDF μ₁ x * isotropicGaussianPDF μ₂ x)]
  have hgeom : √(isotropicGaussianPDF μ₁ x * isotropicGaussianPDF μ₂ x) =
      Real.exp (-‖μ₁ - μ₂‖ ^ 2 / 8) *
        isotropicGaussianPDF ((1 / 2 : ℝ) • (μ₁ + μ₂)) x := by
    rw [isotropicGaussianPDF_eq_exp μ₁ x, isotropicGaussianPDF_eq_exp μ₂ x,
      isotropicGaussianPDF_eq_exp ((1 / 2 : ℝ) • (μ₁ + μ₂)) x]
    set c : ℝ := (√(2 * Real.pi))⁻¹ ^ d
    have hc_nn : 0 ≤ c := by positivity
    have hmul : c * Real.exp (-‖x - μ₁‖ ^ 2 / 2) * (c * Real.exp (-‖x - μ₂‖ ^ 2 / 2)) =
        (c * Real.exp ((-‖x - μ₁‖ ^ 2 - ‖x - μ₂‖ ^ 2) / 4)) ^ 2 := by
      have hexp : Real.exp (-‖x - μ₁‖ ^ 2 / 2) * Real.exp (-‖x - μ₂‖ ^ 2 / 2) =
          (Real.exp ((-‖x - μ₁‖ ^ 2 - ‖x - μ₂‖ ^ 2) / 4)) ^ 2 := by
        rw [← Real.exp_add, pow_two (Real.exp _), ← Real.exp_add]
        congr 1; ring
      calc c * Real.exp (-‖x - μ₁‖ ^ 2 / 2) * (c * Real.exp (-‖x - μ₂‖ ^ 2 / 2))
          = c ^ 2 * (Real.exp (-‖x - μ₁‖ ^ 2 / 2) * Real.exp (-‖x - μ₂‖ ^ 2 / 2)) := by ring
        _ = (c * Real.exp ((-‖x - μ₁‖ ^ 2 - ‖x - μ₂‖ ^ 2) / 4)) ^ 2 := by rw [hexp]; ring
    rw [hmul, Real.sqrt_sq (mul_nonneg hc_nn (Real.exp_nonneg _))]
    have hpar : (-‖x - μ₁‖ ^ 2 - ‖x - μ₂‖ ^ 2) / 4 =
        -‖μ₁ - μ₂‖ ^ 2 / 8 + -‖x - (1 / 2 : ℝ) • (μ₁ + μ₂)‖ ^ 2 / 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, sub_eq_add_neg,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      rw [Finset.sum_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hpar, Real.exp_add]
    ring
  exact hamgm.trans_eq (by rw [hgeom]; ring)

private lemma collisionMatrix_isotropicGaussianMixture_uniform_offDiag_le {d K : ℕ}
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) {i j : Fin K} (hij : i ≠ j) :
    collisionMatrix (isotropicGaussianMixture (fun _ : Fin K ↦ (K : ℝ)⁻¹) μ) i j ≤
      (1 / 2 : ℝ) * Real.exp (-‖μ i - μ j‖ ^ 2 / 8) := by
  rw [collisionMatrix_isotropicGaussianMixture_uniform]
  have hint_rhs : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * Real.exp (-‖μ i - μ j‖ ^ 2 / 8) *
        isotropicGaussianPDF ((1 / 2 : ℝ) • (μ i + μ j)) x) := by
    have h1 : Integrable (isotropicGaussianPDF ((1 / 2 : ℝ) • (μ i + μ j))) := by
      by_contra hnot
      have h0 := integral_undef hnot
      linarith [integral_isotropicGaussianPDF_eq_one ((1 / 2 : ℝ) • (μ i + μ j))]
    exact h1.const_mul _
  have hint_lhs : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      isotropicGaussianPDF (μ i) x * isotropicGaussianPDF (μ j) x /
        ∑ k : Fin K, isotropicGaussianPDF (μ k) x) := by
    refine hint_rhs.mono'
      (((measurable_isotropicGaussianPDF (μ i)).mul (measurable_isotropicGaussianPDF (μ j))).div
        (Finset.measurable_sum Finset.univ fun k _ ↦
          measurable_isotropicGaussianPDF (μ k))).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have hnn : 0 ≤ isotropicGaussianPDF (μ i) x * isotropicGaussianPDF (μ j) x /
        ∑ k : Fin K, isotropicGaussianPDF (μ k) x := by
      refine div_nonneg (mul_nonneg (isotropicGaussianPDF_nonneg _ _)
        (isotropicGaussianPDF_nonneg _ _)) (Finset.sum_nonneg fun k _ ↦
          isotropicGaussianPDF_nonneg _ _)
    rw [Real.norm_of_nonneg hnn]
    have hsum_ge : isotropicGaussianPDF (μ i) x + isotropicGaussianPDF (μ j) x ≤
        ∑ k : Fin K, isotropicGaussianPDF (μ k) x := by
      have hpair : ∑ k ∈ ({i, j} : Finset (Fin K)), isotropicGaussianPDF (μ k) x ≤
          ∑ k : Fin K, isotropicGaussianPDF (μ k) x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦
          isotropicGaussianPDF_nonneg _ _
      rwa [Finset.sum_pair hij] at hpair
    exact (div_le_div_of_nonneg_left
      (mul_nonneg (isotropicGaussianPDF_nonneg _ _) (isotropicGaussianPDF_nonneg _ _))
      (add_pos (isotropicGaussianPDF_pos _ _) (isotropicGaussianPDF_pos _ _)) hsum_ge).trans
      (isotropicGaussianPDF_mul_le_exp_mid (μ i) (μ j) x)
  calc
    ∫ x : EuclideanSpace ℝ (Fin d),
        isotropicGaussianPDF (μ i) x * isotropicGaussianPDF (μ j) x /
          ∑ k : Fin K, isotropicGaussianPDF (μ k) x
      ≤ ∫ x : EuclideanSpace ℝ (Fin d),
          (1 / 2 : ℝ) * Real.exp (-‖μ i - μ j‖ ^ 2 / 8) *
            isotropicGaussianPDF ((1 / 2 : ℝ) • (μ i + μ j)) x := by
        refine integral_mono hint_lhs hint_rhs fun x ↦ ?_
        have hsum_ge : isotropicGaussianPDF (μ i) x + isotropicGaussianPDF (μ j) x ≤
            ∑ k : Fin K, isotropicGaussianPDF (μ k) x := by
          have hpair : ∑ k ∈ ({i, j} : Finset (Fin K)), isotropicGaussianPDF (μ k) x ≤
              ∑ k : Fin K, isotropicGaussianPDF (μ k) x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦
              isotropicGaussianPDF_nonneg _ _
          rwa [Finset.sum_pair hij] at hpair
        exact (div_le_div_of_nonneg_left
          (mul_nonneg (isotropicGaussianPDF_nonneg _ _) (isotropicGaussianPDF_nonneg _ _))
          (add_pos (isotropicGaussianPDF_pos _ _) (isotropicGaussianPDF_pos _ _)) hsum_ge).trans
          (isotropicGaussianPDF_mul_le_exp_mid (μ i) (μ j) x)
    _ = (1 / 2 : ℝ) * Real.exp (-‖μ i - μ j‖ ^ 2 / 8) := by
        rw [integral_const_mul, integral_isotropicGaussianPDF_eq_one, mul_one]

/-- Well-separated `d = 4, K = 3` means `μ₀ = 0`, `μ₁ = 4 e₀`, `μ₂ = 4 e₁` in
`EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def separatedGaussianMeansThree : Fin 3 → EuclideanSpace ℝ (Fin 4)
  | 0 => 0
  | 1 => WithLp.toLp 2 ![4, 0, 0, 0]
  | 2 => WithLp.toLp 2 ![0, 4, 0, 0]

/-- **Joint non-vacuity witness across all main theorems**: on the concrete `d = 4, K = 3`
uniform-prior isotropic Gaussian mixture `D := isotropicGaussianMixture (fun _ ↦ 1 / 3)
separatedGaussianMeansThree` on `EuclideanSpace ℝ (Fin 4) × Fin 3`:
1. `D` is a probability measure with uniform class priors `1 / 3`.
2. `collisionMatrix D` is symmetric and doubly stochastic.
3. `collisionMatrix D` is strictly row diagonally dominant with dominance factor `ε = 1 / 2 < 1`
   and `linftyCondNumber ≤ 3`.
4. `collisionMatrix D` is uniquely recovered from `collisionGramian D` among symmetric doubly
   stochastic matrices.
5. `posteriorProb D 0` is recovered by `(collisionMatrix D)⁻¹ *ᵥ expectedSimVec D 0` and
   Algorithm 2, and satisfies the Lemma 4 perturbation
   stability bound.
6. The singleton pairwise verifier class `{posteriorSim D}` with clamped `L_1` loss satisfies the
   covering-number PAC generalization bound. -/
theorem joint_main_theorems_witness :
    let π : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let D := isotropicGaussianMixture π separatedGaussianMeansThree
    let S := collisionMatrix D
    let G := collisionGramian D
    let V : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun p ↦ posteriorSim D p.1 p.2
    let ℓ : Bool → ℝ → ℝ := fun b y ↦ max 0 (min 1 (if b then 1 - y else y))
    IsProbabilityMeasure D ∧
      (∀ k : Fin 3, classPrior D k = 1 / 3) ∧
      S ∈ doublyStochastic ℝ (Fin 3) ∧
      (∀ i : Fin 3, S.offDiagRowSum i ≤ (1 / 2 : ℝ) * S i i) ∧
      S.IsStrictlyRowDiagDominant ∧
      S.linftyCondNumber ≤ 3 ∧
      (∀ L : Matrix (Fin 3) (Fin 3) ℝ, L.IsRowDiagDominant → L.IsSymm →
        penalizedGramianObjective 1 G L = 0 → L = S) ∧
      posteriorProb D 0 = S⁻¹ *ᵥ expectedSimVec D 0 ∧
      estimatePosterior S (expectedSimVec D 0) = posteriorProb D 0 ∧
      (IsUnit S ∧
        ‖estimatePosterior S (expectedSimVec D 0) - posteriorProb D 0‖ ≤
          2 * ((1 + (1 / 2 : ℝ)) / (1 - 1 / 2)) *
            (‖S - S‖ + ‖expectedSimVec D 0 - expectedSimVec D 0‖ /
              ‖expectedSimVec D 0‖)) ∧
      1 - (1 / 10 : ℝ) ≤ (stratifiedSampleMeasure (classCondMeasure D) 10).real
        {sample | sSup ((fun W ↦ |contrastiveEmpiricalRisk 10 ℓ W sample -
            contrastiveRisk D ℓ W|) '' ({V} : Set _)) ≤
          8 * 1 * 0 + 4 * 1 * √(Real.log (2 * 1 / (1 / 10 : ℝ)) /
            (2 * ((Fintype.card (Fin 3) : ℝ) * (10 : ℝ))))} := by
  dsimp only
  set π : Fin 3 → ℝ := fun _ ↦ 1 / 3
  set D := isotropicGaussianMixture π separatedGaussianMeansThree
  set S := collisionMatrix D
  set G := collisionGramian D
  set V : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
    fun p ↦ posteriorSim D p.1 p.2
  set ℓ : Bool → ℝ → ℝ := fun b y ↦ max 0 (min 1 (if b then 1 - y else y))
  have hπ_pos : ∀ k : Fin 3, 0 < π k := fun _ ↦ by norm_num [π]
  have hπ_nn : ∀ k : Fin 3, 0 ≤ π k := fun k ↦ (hπ_pos k).le
  have hπ_sum : ∑ k : Fin 3, π k = 1 := by simp [π]
  have hprob : IsProbabilityMeasure D :=
    isProbabilityMeasure_isotropicGaussianMixture hπ_nn hπ_sum separatedGaussianMeansThree
  have hunif : ∀ k : Fin 3, classPrior D k = 1 / 3 := fun k ↦ by
    change classPrior (isotropicGaussianMixture π separatedGaussianMeansThree) k = 1 / 3
    rw [isotropicGaussianMixture_def,
      classPrior_mixtureJointMeasure (μ := (volume : Measure (EuclideanSpace ℝ (Fin 4))))
        (f := fun j ↦ isotropicGaussianPDF (d := 4) (separatedGaussianMeansThree j))
        (hπ_nn k) (fun _ ↦ isotropicGaussianPDF_nonneg (d := 4) (separatedGaussianMeansThree k) _)
        (integral_isotropicGaussianPDF_eq_one (d := 4) (separatedGaussianMeansThree k))]
  have hS_ds : S ∈ doublyStochastic ℝ (Fin 3) :=
    collisionMatrix_mem_doublyStochastic_of_uniform D fun k ↦ by
      rw [hunif k, Fintype.card_fin]; norm_num
  have hdist : ∀ i j : Fin 3, i ≠ j →
      (16 : ℝ) ≤ ‖separatedGaussianMeansThree i - separatedGaussianMeansThree j‖ ^ 2 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [separatedGaussianMeansThree, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] <;>
      norm_num
  have hexp_le : Real.exp (-2 : ℝ) ≤ 1 / 3 := by
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) h3).trans_eq (by norm_num)
  have hoff_le : ∀ i j : Fin 3, i ≠ j → S i j ≤ 1 / 6 := fun i j hij ↦ by
    have h1 := collisionMatrix_isotropicGaussianMixture_uniform_offDiag_le
      separatedGaussianMeansThree hij
    have hπ_eq : π = fun _ : Fin 3 ↦ (3 : ℝ)⁻¹ := by ext; norm_num [π]
    change collisionMatrix (isotropicGaussianMixture π separatedGaussianMeansThree) i j ≤ 1 / 6
    rw [hπ_eq]
    have h2 : Real.exp (-‖separatedGaussianMeansThree i - separatedGaussianMeansThree j‖ ^ 2 / 8) ≤
        Real.exp (-2 : ℝ) :=
      Real.exp_le_exp.mpr (by linarith [hdist i j hij])
    linarith
  have hoff_sum : ∀ i : Fin 3, S.offDiagRowSum i ≤ 1 / 3 := fun i ↦ by
    rw [Matrix.offDiagRowSum_def]
    have hnn : ∀ j : Fin 3, ‖S i j‖ = S i j := fun j ↦
      Real.norm_of_nonneg (collisionMatrix_nonneg D i j)
    simp_rw [hnn]
    have hcard : (Finset.univ.erase i).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    calc
      ∑ j ∈ Finset.univ.erase i, S i j ≤ ∑ _ ∈ Finset.univ.erase i, (1 / 6 : ℝ) :=
        Finset.sum_le_sum fun j hj ↦ hoff_le i j (Finset.ne_of_mem_erase hj).symm
      _ = 1 / 3 := by simp [hcard]; norm_num
  have hdiag_ge : ∀ i : Fin 3, (2 / 3 : ℝ) ≤ S i i := fun i ↦ by
    have hrow : ∑ j : Fin 3, collisionMatrix D i j = 1 :=
      sum_collisionMatrix_row_eq_one D (i := i) (by rw [hunif i]; norm_num)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hrow
    have hsum_i := hoff_sum i
    rw [Matrix.offDiagRowSum_def] at hsum_i
    have hnn : ∀ j : Fin 3, ‖S i j‖ = S i j := fun j ↦
      Real.norm_of_nonneg (collisionMatrix_nonneg D i j)
    simp_rw [hnn] at hsum_i
    change collisionMatrix D i i + ∑ x ∈ Finset.univ.erase i, collisionMatrix D i x = 1 at hrow
    linarith
  have hdom : ∀ i : Fin 3, S.offDiagRowSum i ≤ (1 / 2 : ℝ) * S i i := fun i ↦ by
    linarith [hoff_sum i, hdiag_ge i]
  have hstrict : S.IsStrictlyRowDiagDominant := fun i ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (collisionMatrix_nonneg D i i)]
    linarith [hoff_sum i, hdiag_ge i]
  have hcond : S.linftyCondNumber ≤ 3 := by
    have hle := collisionMatrix_linftyCondNumber_le D
      (fun k ↦ by rw [hunif k]; norm_num) (by norm_num) (by norm_num) hdom
    linarith
  have hgram : ∀ L : Matrix (Fin 3) (Fin 3) ℝ, L.IsRowDiagDominant → L.IsSymm →
      penalizedGramianObjective 1 G L = 0 → L = S :=
    (unique_minimizer_gramianFitObjective_of_uniform D
      (fun k ↦ by rw [hunif k, Fintype.card_fin]; norm_num) hstrict zero_lt_one).2.2.2
  have hinv : posteriorProb D 0 = S⁻¹ *ᵥ expectedSimVec D 0 :=
    posteriorProb_eq_inv_collisionMatrix_mulVec D hstrict 0
  have hest : estimatePosterior S (expectedSimVec D 0) = posteriorProb D 0 :=
    estimatePosterior_eq_posteriorProb D hstrict 0
  have herr := posterior_estimate_error_bound D (ε := 1 / 2)
    (fun k ↦ by rw [hunif k]; norm_num) (by norm_num) (by norm_num) hdom
    (Shat := S) (by simp [S]) (expectedSimVec D 0) 0
  have hpac := contrastive_pac_bound_covering D
    (fun k ↦ by rw [hunif k]; norm_num) (by simp) (by norm_num : 2 ≤ 10)
    (Ω := Set.univ) (fun _ ↦ ae_of_all _ fun _ ↦ Set.mem_univ _)
    (ℓ := ℓ) (L := 1) (Bℓ := 1) (by norm_num)
    (fun b y₁ y₂ ↦ by
      have hmin : ∀ a b' : ℝ, |min 1 a - min 1 b'| ≤ |a - b'| := fun a b' ↦ by
        rcases le_total a 1 with ha | ha <;> rcases le_total b' 1 with hb | hb
        · simp [ha, hb]
        · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]
          linarith
        · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]
          linarith
        · simp [ha, hb]
      have hclamp : ∀ a b' : ℝ, |max 0 (min 1 a) - max 0 (min 1 b')| ≤ |a - b'| := fun a b' ↦ by
        rw [max_comm 0 (min 1 a), max_comm 0 (min 1 b')]
        exact (abs_max_sub_max_le_abs (min 1 a) (min 1 b') 0).trans (hmin a b')
      cases b <;> simp only [ℓ, Bool.false_eq_true, ↓reduceIte, one_mul]
      · exact hclamp y₁ y₂
      · exact (hclamp (1 - y₁) (1 - y₂)).trans_eq (by
          rw [show (1 - y₁) - (1 - y₂) = -(y₁ - y₂) by ring, abs_neg]))
    (by norm_num)
    (fun b y ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩)
    (𝒱 := ({V} : Set _))
    (fun W hW ↦ by rw [Set.mem_singleton_iff.mp hW]; exact measurable_posteriorSim D)
    (η := 0) (M := 1) (by norm_num) (by norm_num)
    (by
      rw [supCoveringNumber_singleton _ le_rfl V, ENNReal.ofReal_one]
      simp)
    (δ := 1 / 10) (by norm_num) (by norm_num)
  refine ⟨hprob, hunif, hS_ds, hdom, hstrict, hcond, hgram, hinv, hest, herr, hpac⟩

end JointWitness

end Papers.arxiv_2411_12127

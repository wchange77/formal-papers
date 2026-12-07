module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuntong Gu, Xiangming meng, Zhiyuan Lin,
   Sheng Wu, Linling Kuang, "Generative Spectrum Cartography: Unified Reconstruction and Active
   Sensing via Diffusion Models", arXiv:2512.20108 (v2), https://arxiv.org/abs/2512.20108v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20108.ObservationModels.QuantizedChannel
public import Papers.arxiv_2512_20108.QuantizedInference.MeanFormulas
public import Papers.arxiv_2512_20108.QuantizedInference.ScalarChannel

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Posterior Inference under Extended-Real Quantized Observations

This module formalizes multivariate closed-form Bayesian posterior inference under extended-real
quantized observations $-\infty = \tau_0 < \tau_1 < \dots < \tau_B = +\infty$ (Sections II-A2,
III, and Appendix B of *Generative Spectrum Cartography: Unified Reconstruction and Active Sensing
via Diffusion Models*, `arXiv:2512.20108v2`), under standard Lean axioms, re-exporting
`Papers.arxiv_2512_20108.QuantizedInference.MeanFormulas` and
`Papers.arxiv_2512_20108.QuantizedInference.ScalarChannel` together with exact bridges to
`Papers.arxiv_2512_20108.linearObsMeasure` and `Papers.arxiv_2512_20108.quantizedObsMeasure`.

## Main declarations

* `quantizedMaskLikelihood`, `multivariateGaussian_smul_one_eq_map_pi`,
  `measureReal_linearObsMeasure_maskMatrix_inQuantBin`,
  `measureReal_linearObsMeasure_maskMatrix_vectorQuantize_eq`,
  `measureReal_quantizedObsMeasure_eq_quantizedMaskLikelihood`: joint likelihood over an observed
  mask $S$ and exact extended-real bridges from `linearObsMeasure` and `quantizedObsMeasure`.
* `quantizedMaskPartition`, `quantizedMaskPartition_eq_prod`, `quantizedPosteriorMeasure`,
  `quantCoordFactor`, `quantizedPosteriorMeasure_eq_map_pi`,
  `integral_id_quantizedPosteriorMeasure`, `quantizedPosteriorMean_unique_mmse`,
  `thm_quantized_mmse_posterior_mean`: multivariate Bayesian posterior measure, coordinate product
  factorization, Bochner expectation, and unique MMSE optimality.

## Source correspondence

* Section II-A2 (`IEEE_TAES_regular_template_latex.tex`, `lines 202–221`):
  `quantizedMaskLikelihood`,
  `measureReal_linearObsMeasure_maskMatrix_inQuantBin`,
  `measureReal_linearObsMeasure_maskMatrix_vectorQuantize_eq`,
  `measureReal_quantizedObsMeasure_eq_quantizedMaskLikelihood`.
* Section III (`IEEE_TAES_regular_template_latex.tex`, `lines 659–690`) and Appendix B (`lines
  1518–1586`):
  `quantPixelDelta`, `quantCorrectionVec`, `quantizedPosteriorMean`, `quantizedMaskPartition`,
  `quantizedPosteriorMeasure`, `quantizedPosteriorMeasure_eq_map_pi`,
  `integral_id_quantizedPosteriorMeasure`, `quantizedPosteriorMean_unique_mmse`,
  `thm_quantized_mmse_posterior_mean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder NNReal ENNReal

namespace Papers.arxiv_2512_20108

open scoped Papers.arxiv_2512_20108

/-! ### Vectorized Quantized Posterior Measure and MMSE Optimality -/

/-- Joint quantized observation likelihood $p(\mathbf{y} \mid \mathbf{x}_0) = \prod_{i \in S}
p(y_i \mid x_{0,i})$ on `EuclideanSpace ℝ ι` over observed mask $S$. -/
def quantizedMaskLikelihood {ι : Type*} (S : Finset ι) (σ_e : ℝ)
    (l u : ι → EReal) (x0 : EuclideanSpace ℝ ι) : ℝ :=
  ∏ i ∈ S, quantizedCoordLikelihood σ_e (l i) (u i) (x0 i)

lemma quantizedMaskLikelihood_def {ι : Type*} (S : Finset ι) (σ_e : ℝ)
    (l u : ι → EReal) (x0 : EuclideanSpace ℝ ι) :
    quantizedMaskLikelihood S σ_e l u x0 =
      ∏ i ∈ S, quantizedCoordLikelihood σ_e (l i) (u i) (x0 i) := by rfl

lemma quantizedMaskLikelihood_nonneg {ι : Type*} (S : Finset ι) {σ_e : ℝ} (hσ : 0 < σ_e)
    {l u : ι → EReal} (hlu : ∀ i ∈ S, l i ≤ u i) (x0 : EuclideanSpace ℝ ι) :
    0 ≤ quantizedMaskLikelihood S σ_e l u x0 := by
  rw [quantizedMaskLikelihood_def]
  exact Finset.prod_nonneg fun i hi ↦ quantizedCoordLikelihood_nonneg hσ (hlu i hi) (x0 i)

lemma quantizedMaskLikelihood_le_one {ι : Type*} (S : Finset ι) {σ_e : ℝ} (hσ : 0 < σ_e)
    {l u : ι → EReal} (hlu : ∀ i ∈ S, l i ≤ u i) (x0 : EuclideanSpace ℝ ι) :
    quantizedMaskLikelihood S σ_e l u x0 ≤ 1 := by
  rw [quantizedMaskLikelihood_def]
  exact Finset.prod_le_one₀ (fun i hi ↦ quantizedCoordLikelihood_nonneg hσ (hlu i hi) (x0 i))
    (fun i hi ↦ quantizedCoordLikelihood_le_one hσ (hlu i hi) (x0 i))

lemma measurable_quantizedMaskLikelihood {ι : Type*} (S : Finset ι) (σ_e : ℝ) (l u : ι → EReal) :
    Measurable (quantizedMaskLikelihood S σ_e l u) := by
  unfold quantizedMaskLikelihood
  exact Finset.measurable_prod S fun i _ ↦
    (measurable_quantizedCoordLikelihood σ_e (l i) (u i)).comp
      (by fun_prop : Measurable fun x0 : EuclideanSpace ℝ ι ↦ x0 i)

/-- Any isotropic multivariate Gaussian $\mathcal{N}(\boldsymbol{\mu}, \gamma_t^2 \mathbf{I})$ on
`EuclideanSpace ℝ ι` is the pushforward under `WithLp.toLp 2` of the product of coordinate
Gaussians $\mathcal{N}(\mu_i, \gamma_t^2)$, uniformly for all $\gamma_t \in \mathbb{R}$. -/
theorem multivariateGaussian_smul_one_eq_map_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x0Hat : EuclideanSpace ℝ ι) (γ_t : ℝ) :
    ProbabilityTheory.multivariateGaussian x0Hat ((γ_t ^ 2) • (1 : Matrix ι ι ℝ)) =
      (Measure.pi fun i : ι ↦ ProbabilityTheory.gaussianReal (x0Hat i) (γ_t ^ 2).toNNReal).map
        (WithLp.toLp 2) := by
  have h1 := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one x0Hat γ_t
  rw [ProbabilityTheory.multivariateGaussian_zero_one, smul_zero, add_zero] at h1
  let f : ι → ℝ → ℝ := fun i t ↦ x0Hat i + γ_t * t
  have hshift : (Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1).map
      (fun z i ↦ f i (z i)) =
      Measure.pi fun i : ι ↦ ProbabilityTheory.gaussianReal (x0Hat i) (γ_t ^ 2).toNNReal := by
    rw [Measure.pi_map_pi (fun i ↦ by fun_prop)]; congr 1; funext i; dsimp only [f]
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    simp only [mul_zero, add_zero, mul_one]
    congr 1; exact NNReal.coe_injective (by simp [sq_nonneg γ_t])
  rw [← h1, ← ProbabilityTheory.map_pi_eq_stdGaussian, ← hshift,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  refine congrArg (fun g ↦ (Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1).map g) ?_
  funext z; ext i; rfl

/-- Exact bridge from `linearObsMeasure` to `quantizedMaskLikelihood`: under
$\mathbf{r} \sim \mathcal{N}(\mathbf{H}_S \mathbf{x}_0, \sigma_e^2 \mathbf{I})$, the probability
that $r_i \in (l_i, u_i]$ for all $i \in S$ equals `quantizedMaskLikelihood S σ_e l u x0`. -/
theorem measureReal_linearObsMeasure_maskMatrix_inQuantBin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (σ_e : ℝ) (l u : ι → EReal) (x0 : EuclideanSpace ℝ ι) :
    (linearObsMeasure (maskMatrix S) σ_e x0).real {r | ∀ i ∈ S, inQuantBin (l i) (u i) (r i)} =
      quantizedMaskLikelihood S σ_e l u x0 := by
  let E : Set (EuclideanSpace ℝ ι) := {r | ∀ i ∈ S, inQuantBin (l i) (u i) (r i)}
  have hE_meas : MeasurableSet E := by
    rw [show E = ⋂ i ∈ S, (fun r : EuclideanSpace ℝ ι ↦ r i) ⁻¹'
        (Real.toEReal ⁻¹' Set.Ioc (l i) (u i)) by ext r; simp [E]]
    exact Finset.measurableSet_biInter S fun i _ ↦
      (measurableSet_Ioc.preimage measurable_coe_real_ereal).preimage
        (by fun_prop : Measurable fun r : EuclideanSpace ℝ ι ↦ r i)
  let t : ι → Set ℝ := fun i ↦ if i ∈ S then Real.toEReal ⁻¹' Set.Ioc (l i) (u i) else Set.univ
  have hpre : (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) ⁻¹' E = Set.univ.pi t := by
    ext r; simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, inQuantBin_def, Set.mem_univ_pi, t]
    exact ⟨fun h i ↦ by by_cases hi : i ∈ S <;> simp [hi, h], fun h i hi ↦ by simpa [hi] using h i⟩
  change (linearObsMeasure (maskMatrix S) σ_e x0).real E = _
  rw [linearObsMeasure_def, multivariateGaussian_smul_one_eq_map_pi,
    map_measureReal_apply (by fun_prop) hE_meas, hpre, Measure.real, Measure.pi_pi,
    ENNReal.toReal_prod]
  simp_rw [show ∀ i : ι, ((ProbabilityTheory.gaussianReal ((maskMatrix S).toEuclideanLin x0 i)
        (σ_e ^ 2).toNNReal) (t i)).toReal =
      if i ∈ S then quantizedCoordLikelihood σ_e (l i) (u i) (x0 i) else 1 from fun i ↦ by
    by_cases hi : i ∈ S <;>
      simp [t, hi, toEuclideanLin_maskMatrix_apply, quantizedCoordLikelihood_def, Measure.real]]
  rw [Finset.prod_ite_mem Finset.univ S, Finset.univ_inter, ← quantizedMaskLikelihood_def]

/-- Exact bridge from `linearObsMeasure` to `quantizedMaskLikelihood` via `vectorQuantize`: for
strictly monotone extended-real thresholds spanning $[-\infty, +\infty]$ and injective levels, the
probability that `vectorQuantize` outputs `levels (b i)` on $S$ equals `quantizedMaskLikelihood`.
-/
theorem measureReal_linearObsMeasure_maskMatrix_vectorQuantize_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι] {B : ℕ} {thresholds : Fin (B + 1) → EReal}
    {levels : Fin B → ℝ} (hmono : StrictMono thresholds) (hbot : thresholds 0 = ⊥)
    (htop : thresholds (Fin.last B) = ⊤) (hinj : Function.Injective levels)
    (S : Finset ι) (b : ι → Fin B) (σ_e : ℝ) (x0 : EuclideanSpace ℝ ι) :
    (linearObsMeasure (maskMatrix S) σ_e x0).real
        {r | ∀ i ∈ S, vectorQuantize thresholds levels r i = levels (b i)} =
      quantizedMaskLikelihood S σ_e
        (fun i ↦ thresholds (b i).castSucc) (fun i ↦ thresholds (b i).succ) x0 := by
  rw [show {r : EuclideanSpace ℝ ι |
          ∀ i ∈ S, vectorQuantize thresholds levels r i = levels (b i)} =
        {r | ∀ i ∈ S, inQuantBin (thresholds (b i).castSucc) (thresholds (b i).succ) (r i)} by
      ext r; simp only [Set.mem_ofPred_eq, vectorQuantize_apply]
      exact forall₂_congr fun i _ ↦ scalarQuantize_eq_levels_iff hmono hbot htop hinj (b i) (r i),
    measureReal_linearObsMeasure_maskMatrix_inQuantBin]

private lemma measurableSet_quantizedLevelEvent {ι : Type*} {B : ℕ}
    (S : Finset ι) (levels : Fin B → ℝ) (b : ι → Fin B) :
    MeasurableSet {y : EuclideanSpace ℝ ι | ∀ i ∈ S, y i = levels (b i)} := by
  rw [show {y : EuclideanSpace ℝ ι | ∀ i ∈ S, y i = levels (b i)} =
      ⋂ i ∈ S, (fun y : EuclideanSpace ℝ ι ↦ y i) ⁻¹' {levels (b i)} by ext y; simp]
  exact Finset.measurableSet_biInter S fun i _ ↦ (measurableSet_singleton _).preimage
    (by fun_prop : Measurable fun y : EuclideanSpace ℝ ι ↦ y i)

/-- Exact bridge from `quantizedObsMeasure` to `quantizedMaskLikelihood`: for strictly monotone
extended-real thresholds spanning $[-\infty, +\infty]$ and injective levels, the probability of
observing `levels (b i)` on $S$ under `quantizedObsMeasure` equals `quantizedMaskLikelihood`. -/
theorem measureReal_quantizedObsMeasure_eq_quantizedMaskLikelihood
    {ι : Type*} [Fintype ι] [DecidableEq ι] {B : ℕ} {thresholds : Fin (B + 1) → EReal}
    {levels : Fin B → ℝ} (hmono : StrictMono thresholds) (hbot : thresholds 0 = ⊥)
    (htop : thresholds (Fin.last B) = ⊤) (hinj : Function.Injective levels)
    (S : Finset ι) (b : ι → Fin B) (σ_e : ℝ) (x0 : EuclideanSpace ℝ ι) :
    (quantizedObsMeasure thresholds levels (maskMatrix S) σ_e x0).real
        {y | ∀ i ∈ S, y i = levels (b i)} =
      quantizedMaskLikelihood S σ_e
        (fun i ↦ thresholds (b i).castSucc) (fun i ↦ thresholds (b i).succ) x0 := by
  rw [quantizedObsMeasure_def, map_measureReal_apply (measurable_vectorQuantize thresholds levels)
    (measurableSet_quantizedLevelEvent S levels b)]
  exact measureReal_linearObsMeasure_maskMatrix_vectorQuantize_eq hmono hbot htop hinj S b σ_e x0

/-- Multivariate normalizing constant of the quantized Bayesian posterior over
`EuclideanSpace ℝ ι`. -/
def quantizedMaskPartition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (γ_t σ_e : ℝ) (l u : ι → EReal) (x0Hat : EuclideanSpace ℝ ι) : ℝ :=
  ∫ x0, quantizedMaskLikelihood S σ_e l u x0
    ∂(ProbabilityTheory.multivariateGaussian x0Hat ((γ_t ^ 2) • (1 : Matrix ι ι ℝ)))

lemma quantizedMaskPartition_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (γ_t σ_e : ℝ) (l u : ι → EReal) (x0Hat : EuclideanSpace ℝ ι) :
    quantizedMaskPartition S γ_t σ_e l u x0Hat =
      ∫ x0, quantizedMaskLikelihood S σ_e l u x0
        ∂(ProbabilityTheory.multivariateGaussian x0Hat ((γ_t ^ 2) • (1 : Matrix ι ι ℝ))) := by rfl

/-- Product factorization of the multivariate quantized normalizing constant: $C = \prod_{i \in S}
C_i$. -/
theorem quantizedMaskPartition_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (γ_t σ_e : ℝ) (l u : ι → EReal) (x0Hat : EuclideanSpace ℝ ι) :
    quantizedMaskPartition S γ_t σ_e l u x0Hat =
      ∏ i ∈ S, quantCoordPartition (x0Hat i) γ_t σ_e (l i) (u i) := by
  let f : ι → ℝ → ℝ := fun i y ↦ if i ∈ S then quantizedCoordLikelihood σ_e (l i) (u i) y else 1
  rw [quantizedMaskPartition_def, multivariateGaussian_smul_one_eq_map_pi,
    integral_map (by fun_prop) (measurable_quantizedMaskLikelihood S σ_e l u).aestronglyMeasurable,
    show (fun x : ι → ℝ ↦ quantizedMaskLikelihood S σ_e l u (WithLp.toLp 2 x)) =
        fun x : ι → ℝ ↦ ∏ i : ι, f i (x i) from funext fun x ↦ by
      rw [quantizedMaskLikelihood_def, Finset.prod_ite_mem Finset.univ S, Finset.univ_inter],
    MeasureTheory.integral_fintype_prod_eq_prod f]
  simp_rw [show ∀ i : ι,
      ∫ y, f i y ∂(ProbabilityTheory.gaussianReal (x0Hat i) (γ_t ^ 2).toNNReal) =
        if i ∈ S then quantCoordPartition (x0Hat i) γ_t σ_e (l i) (u i) else 1 from
    fun i ↦ by by_cases hi : i ∈ S <;> simp [f, hi, quantCoordPartition_def]]
  rw [Finset.prod_ite_mem Finset.univ S, Finset.univ_inter]

theorem quantizedMaskPartition_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (γ_t : ℝ) {σ_e : ℝ} (hσ : 0 < σ_e) (l u : ι → EReal)
    (hlu : ∀ i ∈ S, l i < u i) (x0Hat : EuclideanSpace ℝ ι) :
    0 < quantizedMaskPartition S γ_t σ_e l u x0Hat := by
  rw [quantizedMaskPartition_eq_prod]
  exact Finset.prod_pos fun i hi ↦ quantCoordPartition_pos (x0Hat i) γ_t hσ (hlu i hi)

/-- Full multivariate Bayesian posterior measure $p(\mathbf{x}_0 \mid \mathbf{x}_t, \mathbf{y})$
under quantized observations on `EuclideanSpace ℝ ι`. -/
def quantizedPosteriorMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (γ_t σ_e : ℝ) (l u : ι → EReal)
    (x0Hat : EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  (ProbabilityTheory.multivariateGaussian x0Hat ((γ_t ^ 2) • (1 : Matrix ι ι ℝ))).withDensity
    (fun x0 ↦ ENNReal.ofReal
      (quantizedMaskLikelihood S σ_e l u x0 / quantizedMaskPartition S γ_t σ_e l u x0Hat))

lemma quantizedPosteriorMeasure_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (γ_t σ_e : ℝ) (l u : ι → EReal) (x0Hat : EuclideanSpace ℝ ι) :
    quantizedPosteriorMeasure S γ_t σ_e l u x0Hat =
      (ProbabilityTheory.multivariateGaussian x0Hat ((γ_t ^ 2) • (1 : Matrix ι ι ℝ))).withDensity
        (fun x0 ↦ ENNReal.ofReal
          (quantizedMaskLikelihood S σ_e l u x0 /
            quantizedMaskPartition S γ_t σ_e l u x0Hat)) := by rfl

/-- Coordinatewise posterior factor measure: `quantCoordPosteriorMeasure` on $S$, and the
unaltered Gaussian prior $\mathcal{N}((\hat{\mathbf{x}}_{0|t})_i, \gamma_t^2)$ outside $S$. -/
def quantCoordFactor {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (γ_t σ_e : ℝ) (l u : ι → EReal) (x0Hat : EuclideanSpace ℝ ι) (i : ι) : Measure ℝ :=
  if i ∈ S then quantCoordPosteriorMeasure (x0Hat i) γ_t σ_e (l i) (u i)
  else ProbabilityTheory.gaussianReal (x0Hat i) (γ_t ^ 2).toNNReal

lemma quantCoordFactor_def {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (γ_t σ_e : ℝ) (l u : ι → EReal) (x0Hat : EuclideanSpace ℝ ι) (i : ι) :
    quantCoordFactor S γ_t σ_e l u x0Hat i =
      if i ∈ S then quantCoordPosteriorMeasure (x0Hat i) γ_t σ_e (l i) (u i)
      else ProbabilityTheory.gaussianReal (x0Hat i) (γ_t ^ 2).toNNReal := by rfl

private lemma isProbabilityMeasure_quantCoordFactor {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (γ_t : ℝ) {σ_e : ℝ} (hσ : 0 < σ_e) (l u : ι → EReal)
    (hlu : ∀ i ∈ S, l i < u i) (x0Hat : EuclideanSpace ℝ ι) (i : ι) :
    IsProbabilityMeasure (quantCoordFactor S γ_t σ_e l u x0Hat i) := by
  by_cases hi : i ∈ S <;> simp only [quantCoordFactor_def, hi, ↓reduceIte]
  · exact isProbabilityMeasure_quantCoordPosteriorMeasure (x0Hat i) γ_t hσ (hlu i hi)
  · infer_instance

/-- **Coordinate factorization of the quantized posterior**: `quantizedPosteriorMeasure` equals
the pushforward under `WithLp.toLp 2` of `Measure.pi (quantCoordFactor ...)`, retaining the prior
distribution on unobserved coordinates $i \notin S$. -/
theorem quantizedPosteriorMeasure_eq_map_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (γ_t : ℝ) {σ_e : ℝ} (hσ : 0 < σ_e) (l u : ι → EReal)
    (hlu : ∀ i ∈ S, l i < u i) (x0Hat : EuclideanSpace ℝ ι) :
    quantizedPosteriorMeasure S γ_t σ_e l u x0Hat =
      (Measure.pi (quantCoordFactor S γ_t σ_e l u x0Hat)).map (WithLp.toLp 2) := by
  let μ_coord (i : ι) : Measure ℝ := ProbabilityTheory.gaussianReal (x0Hat i) (γ_t ^ 2).toNNReal
  let w (i : ι) (y : ℝ) : ℝ≥0∞ := if i ∈ S then ENNReal.ofReal
    (quantizedCoordLikelihood σ_e (l i) (u i) y /
      quantCoordPartition (x0Hat i) γ_t σ_e (l i) (u i)) else 1
  have hw_meas (i : ι) : Measurable (w i) := by
    by_cases hi : i ∈ S <;> simp only [w, hi, ↓reduceIte]
    · exact ((measurable_quantizedCoordLikelihood σ_e (l i) (u i)).div_const _).ennreal_ofReal
    · exact measurable_const
  have hfactor (i : ι) : quantCoordFactor S γ_t σ_e l u x0Hat i = (μ_coord i).withDensity (w i) :=
    by by_cases hi : i ∈ S <;> simp [quantCoordFactor_def, quantCoordPosteriorMeasure_def, μ_coord,
      w, hi]
  have hprob (i : ι) : IsProbabilityMeasure ((μ_coord i).withDensity (w i)) := by
    rw [← hfactor i]; exact isProbabilityMeasure_quantCoordFactor S γ_t hσ l u hlu x0Hat i
  have hpi : Measure.pi (quantCoordFactor S γ_t σ_e l u x0Hat) =
      (Measure.pi μ_coord).withDensity (fun x ↦ ∏ i, w i (x i)) := by
    rw [funext hfactor]; exact TauCeti.pi_withDensity μ_coord hw_meas
  have hcomp : (fun x : ι → ℝ ↦ ENNReal.ofReal (quantizedMaskLikelihood S σ_e l u
        (WithLp.toLp 2 x) / quantizedMaskPartition S γ_t σ_e l u x0Hat)) =
      fun x : ι → ℝ ↦ ∏ i, w i (x i) := by
    funext x
    let g (i : ι) : ℝ := if i ∈ S then quantizedCoordLikelihood σ_e (l i) (u i) (x i) /
      quantCoordPartition (x0Hat i) γ_t σ_e (l i) (u i) else 1
    have hg_nn (i : ι) : 0 ≤ g i := by
      by_cases hi : i ∈ S <;> simp only [g, hi, ↓reduceIte]
      · exact div_nonneg (quantizedCoordLikelihood_nonneg hσ (hlu i hi).le _)
          (quantCoordPartition_pos (x0Hat i) γ_t hσ (hlu i hi)).le
      · exact zero_le_one
    simp_rw [show ∀ i : ι, w i (x i) = ENNReal.ofReal (g i) from
      fun i ↦ by by_cases hi : i ∈ S <;> simp [w, g, hi],
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hg_nn i)]
    refine congrArg ENNReal.ofReal ?_
    dsimp only [g]
    rw [Finset.prod_ite_mem Finset.univ S, Finset.univ_inter, Finset.prod_div_distrib,
      ← quantizedMaskPartition_eq_prod S γ_t σ_e l u x0Hat, ← quantizedMaskLikelihood_def]
  rw [hpi, quantizedPosteriorMeasure_def, multivariateGaussian_smul_one_eq_map_pi]
  ext A hA
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  rw [withDensity_apply _ hA, setLIntegral_map hA
    ((measurable_quantizedMaskLikelihood S σ_e l u).div_const _).ennreal_ofReal hmeas_toLp,
    Measure.map_apply hmeas_toLp hA, withDensity_apply _ (hmeas_toLp hA)]
  exact setLIntegral_congr_fun (hmeas_toLp hA) fun x _ ↦ congrFun hcomp x

theorem isProbabilityMeasure_quantizedPosteriorMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (γ_t : ℝ) {σ_e : ℝ} (hσ : 0 < σ_e) (l u : ι → EReal)
    (hlu : ∀ i ∈ S, l i < u i) (x0Hat : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (quantizedPosteriorMeasure S γ_t σ_e l u x0Hat) := by
  rw [quantizedPosteriorMeasure_eq_map_pi S γ_t hσ l u hlu x0Hat]
  have := isProbabilityMeasure_quantCoordFactor S γ_t hσ l u hlu x0Hat; infer_instance

theorem memLp_two_id_quantizedPosteriorMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (γ_t : ℝ) {σ_e : ℝ} (hσ : 0 < σ_e) (l u : ι → EReal)
    (hlu : ∀ i ∈ S, l i < u i) (x0Hat : EuclideanSpace ℝ ι) :
    MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2
      (quantizedPosteriorMeasure S γ_t σ_e l u x0Hat) := by
  let μ := ProbabilityTheory.multivariateGaussian x0Hat ((γ_t ^ 2) • (1 : Matrix ι ι ℝ))
  have hCpos : 0 < quantizedMaskPartition S γ_t σ_e l u x0Hat :=
    quantizedMaskPartition_pos S γ_t hσ l u hlu x0Hat
  have hle : quantizedPosteriorMeasure S γ_t σ_e l u x0Hat ≤
      ENNReal.ofReal (1 / quantizedMaskPartition S γ_t σ_e l u x0Hat) • μ := by
    rw [quantizedPosteriorMeasure_def, ← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun x0 ↦ ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right
        (quantizedMaskLikelihood_le_one S hσ (fun i hi ↦ (hlu i hi).le) x0) hCpos.le))
  exact ((IsGaussian.memLp_two_id (μ := μ)).smul_measure ENNReal.ofReal_lt_top.ne).mono_measure hle

theorem integrable_id_quantizedPosteriorMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (γ_t : ℝ) {σ_e : ℝ} (hσ : 0 < σ_e) (l u : ι → EReal)
    (hlu : ∀ i ∈ S, l i < u i) (x0Hat : EuclideanSpace ℝ ι) :
    Integrable (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (quantizedPosteriorMeasure S γ_t σ_e l u x0Hat) := by
  have := isProbabilityMeasure_quantizedPosteriorMeasure S γ_t hσ l u hlu x0Hat
  exact (memLp_two_id_quantizedPosteriorMeasure S γ_t hσ l u hlu x0Hat).integrable (by norm_num)

theorem integrable_norm_sq_sub_quantizedPosteriorMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (γ_t : ℝ) {σ_e : ℝ} (hσ : 0 < σ_e) (l u : ι → EReal)
    (hlu : ∀ i ∈ S, l i < u i) (x0Hat xEst : EuclideanSpace ℝ ι) :
    Integrable (fun x0 ↦ ‖x0 - xEst‖ ^ 2) (quantizedPosteriorMeasure S γ_t σ_e l u x0Hat) := by
  have := isProbabilityMeasure_quantizedPosteriorMeasure S γ_t hσ l u hlu x0Hat
  exact ((memLp_two_id_quantizedPosteriorMeasure S γ_t hσ l u hlu x0Hat).sub
    (memLp_const xEst)).integrable_norm_pow two_ne_zero

/-- Bochner expectation of the multivariate quantized Bayesian posterior equals the closed-form
vector expression `quantizedPosteriorMean`. -/
theorem integral_id_quantizedPosteriorMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (γ_t : ℝ) {σ_e : ℝ} (hσ : 0 < σ_e) (l u : ι → EReal)
    (hlu : ∀ i ∈ S, l i < u i) (x0Hat : EuclideanSpace ℝ ι) :
    ∫ x0, x0 ∂(quantizedPosteriorMeasure S γ_t σ_e l u x0Hat) =
      quantizedPosteriorMean (maskMatrix S) γ_t σ_e l u x0Hat := by
  have hInt := integrable_id_quantizedPosteriorMeasure S γ_t hσ l u hlu x0Hat
  have := isProbabilityMeasure_quantCoordFactor S γ_t hσ l u hlu x0Hat
  ext i
  rw [show (∫ x0, x0 ∂(quantizedPosteriorMeasure S γ_t σ_e l u x0Hat)) i =
        ∫ x0, x0 i ∂(quantizedPosteriorMeasure S γ_t σ_e l u x0Hat) by
      simpa using ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hInt).symm,
    quantizedPosteriorMeasure_eq_map_pi S γ_t hσ l u hlu x0Hat,
    integral_map (by fun_prop)
      (by fun_prop : Continuous fun x0 : EuclideanSpace ℝ ι ↦ x0 i).aestronglyMeasurable,
    show ∫ x : ι → ℝ, (WithLp.toLp 2 x) i ∂(Measure.pi (quantCoordFactor S γ_t σ_e l u x0Hat)) =
      ∫ y, y ∂(quantCoordFactor S γ_t σ_e l u x0Hat i) from MeasureTheory.integral_eval]
  by_cases hi : i ∈ S <;> simp only [quantCoordFactor_def, hi, ↓reduceIte]
  · rw [integral_id_quantCoordPosteriorMeasure (x0Hat i) γ_t hσ (hlu i hi),
      quantizedPosteriorMean_maskMatrix_apply_of_mem γ_t σ_e l u x0Hat hi, quantPixelDelta_apply]
  · rw [ProbabilityTheory.integral_id_gaussianReal,
      quantizedPosteriorMean_maskMatrix_apply_of_notMem γ_t σ_e l u x0Hat hi]

private lemma integral_norm_sq_sub_eq_add_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (γ_t : ℝ) {σ_e : ℝ} (hσ : 0 < σ_e) (l u : ι → EReal)
    (hlu : ∀ i ∈ S, l i < u i) (x0Hat xEst : EuclideanSpace ℝ ι) :
    let P := quantizedPosteriorMeasure S γ_t σ_e l u x0Hat
    let xPost := quantizedPosteriorMean (maskMatrix S) γ_t σ_e l u x0Hat
    ∫ x0, ‖x0 - xEst‖ ^ 2 ∂P = (∫ x0, ‖x0 - xPost‖ ^ 2 ∂P) + ‖xPost - xEst‖ ^ 2 := by
  intro P xPost
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_quantizedPosteriorMeasure S γ_t hσ l u hlu x0Hat
  have hInt : Integrable (fun x0 ↦ x0) P :=
    integrable_id_quantizedPosteriorMeasure S γ_t hσ l u hlu x0Hat
  have hMean : ∫ x0, x0 ∂P = xPost := integral_id_quantizedPosteriorMeasure S γ_t hσ l u hlu x0Hat
  let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := innerSL ℝ (xPost - xEst)
  have hInt1 : Integrable (fun x0 ↦ ‖x0 - xPost‖ ^ 2) P :=
    integrable_norm_sq_sub_quantizedPosteriorMeasure S γ_t hσ l u hlu x0Hat xPost
  have hsub : Integrable (fun x0 ↦ x0 - xPost) P := hInt.sub (integrable_const xPost)
  have hCross (x0 : EuclideanSpace ℝ ι) : 2 * ⟪x0 - xPost, xPost - xEst⟫ = 2 * L (x0 - xPost) := by
    simp only [L, innerSL_apply_apply, real_inner_comm]
  have hIntCross : Integrable (fun x0 ↦ 2 * ⟪x0 - xPost, xPost - xEst⟫) P :=
    ((L.integrable_comp hsub).const_mul 2).congr (ae_of_all _ fun x0 ↦ (hCross x0).symm)
  have hInt12 : Integrable (fun x0 ↦ ‖x0 - xPost‖ ^ 2 + 2 * ⟪x0 - xPost, xPost - xEst⟫) P :=
    hInt1.add hIntCross
  have hInt3 : Integrable (fun _ : EuclideanSpace ℝ ι ↦ ‖xPost - xEst‖ ^ 2) P :=
    integrable_const _
  have hCrossZero : ∫ x0, 2 * ⟪x0 - xPost, xPost - xEst⟫ ∂P = 0 := by
    simp_rw [hCross]
    rw [integral_const_mul, L.integral_comp_comm hsub,
      integral_sub hInt (integrable_const xPost), hMean, integral_const, probReal_univ, one_smul,
      sub_self, map_zero, mul_zero]
  have hexp : (fun x0 ↦ ‖x0 - xEst‖ ^ 2) =
      fun x0 ↦ (‖x0 - xPost‖ ^ 2 + 2 * ⟪x0 - xPost, xPost - xEst⟫) + ‖xPost - xEst‖ ^ 2 := by
    funext x0; rw [show x0 - xEst = (x0 - xPost) + (xPost - xEst) by abel, norm_add_sq_real]
  rw [hexp, integral_add hInt12 hInt3, integral_add hInt1 hIntCross, hCrossZero, add_zero,
    integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- **Unique MMSE optimality of `quantizedPosteriorMean`**: the closed-form quantized posterior
mean uniquely minimizes $\mathbb{E}[\|\mathbf{x}_0 - \hat{\mathbf{x}}\|^2 \mid \mathbf{x}_t,
\mathbf{y}]$ over all estimators $\hat{\mathbf{x}} \in \mathbb{R}^\iota$. -/
theorem quantizedPosteriorMean_unique_mmse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (γ_t : ℝ) {σ_e : ℝ} (hσ : 0 < σ_e) (l u : ι → EReal)
    (hlu : ∀ i ∈ S, l i < u i) (x0Hat xEst : EuclideanSpace ℝ ι) :
    let P := quantizedPosteriorMeasure S γ_t σ_e l u x0Hat
    let xPost := quantizedPosteriorMean (maskMatrix S) γ_t σ_e l u x0Hat
    ∫ x0, ‖x0 - xPost‖ ^ 2 ∂P ≤ ∫ x0, ‖x0 - xEst‖ ^ 2 ∂P ∧
      (∫ x0, ‖x0 - xEst‖ ^ 2 ∂P = ∫ x0, ‖x0 - xPost‖ ^ 2 ∂P ↔ xEst = xPost) := by
  intro P xPost
  have hpyth := integral_norm_sq_sub_eq_add_norm_sq S γ_t hσ l u hlu x0Hat xEst
  dsimp only at hpyth; rw [hpyth]
  refine ⟨le_add_of_nonneg_right (sq_nonneg _), ?_⟩
  rw [add_eq_left, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]

/-- **Closed-form posterior mean under quantized observations**: for any finite grid $\iota$,
observed pixel subset $S \subseteq \iota$ with mask $\mathbf{H} = \mathbf{H}_S$, prior mean
$\hat{\mathbf{x}}_{0|t}$, prior standard deviation $\gamma_t$, observation noise standard
deviation $\sigma_e > 0$, and non-empty extended-real quantization bins $l_i < u_i$ for
$i \in S$:
1. The Bayesian posterior measure `quantizedPosteriorMeasure S γ_t σ_e l u x0Hat` is a probability
   measure on `EuclideanSpace ℝ ι` equal to the coordinate product of `quantCoordPosteriorMeasure`
   on $S$ and the Gaussian prior on $\iota \setminus S$;
2. Its Bochner expectation $\mathbb{E}[\mathbf{x}_0 \mid \mathbf{x}_t, \mathbf{y}]$ equals
   $\hat{\mathbf{x}}_{0|t} + (\gamma_t^2 / s) \mathbf{H}_S^T \boldsymbol{\Delta}$;
3. It uniquely minimizes the posterior MSE $\mathbb{E}[\|\mathbf{x}_0 - \hat{\mathbf{x}}\|^2
   \mid \mathbf{x}_t, \mathbf{y}]$ among all estimators $\hat{\mathbf{x}} \in \mathbb{R}^\iota$. -/
theorem thm_quantized_mmse_posterior_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (γ_t : ℝ) {σ_e : ℝ} (hσ : 0 < σ_e) (l u : ι → EReal)
    (hlu : ∀ i ∈ S, l i < u i) (x0Hat : EuclideanSpace ℝ ι) :
    let P := quantizedPosteriorMeasure S γ_t σ_e l u x0Hat
    let s := aggregateNoiseStd γ_t σ_e
    let xPost := x0Hat + (γ_t ^ 2 / s) •
      (maskMatrix S)ᵀ.toEuclideanLin (quantPixelDelta l u x0Hat s)
    IsProbabilityMeasure P ∧
      P = (Measure.pi (quantCoordFactor S γ_t σ_e l u x0Hat)).map (WithLp.toLp 2) ∧
      ∫ x0, x0 ∂P = xPost ∧
      (∀ xEst : EuclideanSpace ℝ ι,
        ∫ x0, ‖x0 - xPost‖ ^ 2 ∂P ≤ ∫ x0, ‖x0 - xEst‖ ^ 2 ∂P ∧
          (∫ x0, ‖x0 - xEst‖ ^ 2 ∂P = ∫ x0, ‖x0 - xPost‖ ^ 2 ∂P ↔ xEst = xPost)) := by
  intro P s xPost
  have hxPost : xPost = quantizedPosteriorMean (maskMatrix S) γ_t σ_e l u x0Hat :=
    (quantizedPosteriorMean_maskMatrix S γ_t σ_e l u x0Hat).symm
  refine ⟨isProbabilityMeasure_quantizedPosteriorMeasure S γ_t hσ l u hlu x0Hat,
    quantizedPosteriorMeasure_eq_map_pi S γ_t hσ l u hlu x0Hat, ?_, ?_⟩
  · rw [hxPost]; exact integral_id_quantizedPosteriorMeasure S γ_t hσ l u hlu x0Hat
  · intro xEst; rw [hxPost]; exact quantizedPosteriorMean_unique_mmse S γ_t hσ l u hlu x0Hat xEst

end Papers.arxiv_2512_20108

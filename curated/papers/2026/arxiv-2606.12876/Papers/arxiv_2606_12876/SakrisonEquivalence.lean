module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liza Babaoglu, Shuangyi Chen, Ashish
   Khisti, "Multi-Bitwidth Quantization for LLMs Using Additive Codebooks", arXiv:2606.12876
   (v2), https://arxiv.org/abs/2606.12876v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.RateDistortion.BasicExtra
public import PaperLib.InformationTheory.RateDistortion.GaussianExt
public import Papers.arxiv_2606_12876.MatrixPullback
public import Papers.arxiv_2606_12876.PseudoInverse
public import Papers.arxiv_2606_12876.WaterFilling

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Sakrison Weighted MSE Rate-Distortion Equivalence

Formalizes **Theorem 4** (`\label{thm:Sakrison}`, Appendix F.1, lines 1828–2346) of Liza Babaoglu,
Shuangyi Chen, and Ashish Khisti, *"Multi-Bitwidth Quantization for LLMs Using Additive
Codebooks"*, `arXiv:2606.12876v2`, under standard Lean axioms: exact equality of WMSE and output
MSE rate-distortion functions and their closed-form Gaussian reverse water-filling characterization
for arbitrary deterministic data matrices `X` (without eigenvalue positivity guards).

## Main definitions

- `wmseDist`, `mseDist`

## Main results

- `rateDistortion_wmse_eq_rateDistortion_outputMSE`,
  `rateDistortionBits_wmse_eq_rateDistortionBits_outputMSE`,
  `rateDistortion_wmse_eq_waterFillRate_of_waterLevel`, `rateDistortion_wmse_eq_waterFillRate`,
  `rateDistortionBits_wmse_eq_waterFillRateBase2`, `rateDistortion_wmse_ne_top`,
  `rateDistortion_wmse_eq_zero_of_trace_le`, `waterFillRate_le_of_sum_le_nonneg`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix InformationTheory
open InformationTheory.RateDistortion
open scoped BigOperators ENNReal NNReal Topology Papers.arxiv_2606_12876

namespace Papers.arxiv_2606_12876

private lemma isProb_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → Y} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance

/-! ### 1. Rate-Distortion Equivalence (`rateDistortion` & `rateDistortionBits`) -/

section RateDistortionEquivalence

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

/-- Weighted MSE distortion cost `d_WMSE(W, W_hat) = ‖(W - W_hat) * X‖_F^2`. -/
def wmseDist (X : Matrix κ ν ℝ) (W W_hat : Matrix ι κ ℝ) : ℝ := rawWMSE W W_hat X

/-- Standard matrix Frobenius MSE distortion cost `d_MSE(Y, Y_hat) = ‖Y - Y_hat‖_F^2`. -/
def mseDist (Y Y_hat : Matrix ι ν ℝ) : ℝ := frobeniusSq (Y - Y_hat)

/-- Definitional unfolding of `wmseDist`. -/
theorem wmseDist_def (X : Matrix κ ν ℝ) (W W_hat : Matrix ι κ ℝ) :
    wmseDist X W W_hat = rawWMSE W W_hat X := by rfl

/-- Definitional unfolding of `mseDist`. -/
theorem mseDist_def (Y Y_hat : Matrix ι ν ℝ) : mseDist Y Y_hat = frobeniusSq (Y - Y_hat) := by rfl

private lemma measurable_mul_const {ι' κ' ν' : Type*} [Finite ι'] [Fintype κ'] [Finite ν']
    (X : Matrix κ' ν' ℝ) : Measurable (fun W : Matrix ι' κ' ℝ ↦ W * X) :=
  (continuous_id.matrix_mul continuous_const).measurable

private lemma measurable_frobeniusSq_pair {α : Type*} [MeasurableSpace α]
    {f g : α → Matrix ι ν ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ frobeniusSq (f a - g a)) := by
  have hF : Measurable (frobeniusSq (ι := ι) (κ := ν)) := by
    rw [show frobeniusSq (ι := ι) (κ := ν) = fun A ↦ ∑ i : ι, ∑ j : ν, (A i j) ^ 2 from
      funext frobeniusSq_def]
    exact (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      ((continuous_apply j).comp (continuous_apply i)).pow 2).measurable
  exact hF.comp ((Measurable.of_eval_matrix _ fun _ _ ↦
    (Matrix.measurable_apply.comp measurable_fst).sub
      (Matrix.measurable_apply.comp measurable_snd)).comp (hf.prodMk hg))

private lemma measurable_rawWMSE_pair {α : Type*} [MeasurableSpace α] (X : Matrix κ ν ℝ)
    {f g : α → Matrix ι κ ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ rawWMSE (f a) (g a) X) := by
  rw [show (fun a ↦ rawWMSE (f a) (g a) X) = fun a ↦ frobeniusSq (f a * X - g a * X) from
    funext fun a ↦ by rw [rawWMSE_def, Matrix.sub_mul]]
  exact measurable_frobeniusSq_pair ((measurable_mul_const X).comp hf)
    ((measurable_mul_const X).comp hg)

/-- Joint measurability of `mseDist`. -/
theorem measurable_mseDist : Measurable (Function.uncurry (mseDist (ι := ι) (ν := ν))) :=
  show Measurable (Function.uncurry fun Y Y_hat : Matrix ι ν ℝ ↦ frobeniusSq (Y - Y_hat)) from
    measurable_frobeniusSq_pair measurable_fst measurable_snd

/-- Joint measurability of `wmseDist X`. -/
theorem measurable_wmseDist (X : Matrix κ ν ℝ) :
    Measurable (Function.uncurry (wmseDist (ι := ι) X)) :=
  show Measurable (Function.uncurry fun W W_hat : Matrix ι κ ℝ ↦ rawWMSE W W_hat X) from
    measurable_rawWMSE_pair X measurable_fst measurable_snd

private lemma mutualInfo_compProd_comap_le
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace.CountablyGenerated γ] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → β} (hf : Measurable f) (κ : Kernel β γ) [IsMarkovKernel κ] :
    mutualInfo (μ ⊗ₘ κ.comap f hf) ≤ mutualInfo (μ.map f ⊗ₘ κ) := by
  have : IsProbabilityMeasure (μ.map f) := isProb_map hf.aemeasurable
  let ν₂ : Measure γ := (μ.map f ⊗ₘ κ).snd
  have : IsProbabilityMeasure ν₂ := by dsimp only [ν₂]; infer_instance
  have h1 : mutualInfo (μ ⊗ₘ κ.comap f hf) ≤ klDiv (μ ⊗ₘ κ.comap f hf) (μ.prod ν₂) := by
    simpa [Measure.fst_compProd] using mutualInfo_le_klDiv_fst_prod (μ ⊗ₘ κ.comap f hf) ν₂
  have h2 : klDiv (μ ⊗ₘ κ.comap f hf) (μ.prod ν₂) =
      klDiv (μ.map f ⊗ₘ κ) ((μ.map f).prod ν₂) := by
    rw [← Measure.compProd_const, ← Measure.compProd_const, TauCeti.klDiv_compProd_right,
      TauCeti.klDiv_compProd_right]
    simp only [Kernel.comap_apply, Kernel.const_apply]
    exact (lintegral_map (by simpa [Kernel.const_apply] using
      (Kernel.measurable_klDiv (κ := κ) (η := Kernel.const β ν₂))) hf).symm
  exact h1.trans (h2.trans (by rw [mutualInfo_def, Measure.fst_compProd])).le

private lemma expectedDistortion_comap_eq {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f)
    (κ : Kernel β γ) [IsMarkovKernel κ] {ρ : β → γ → ℝ} (hρ : Measurable (Function.uncurry ρ)) :
    expectedDistortion (fun a c ↦ ρ (f a) c) (μ ⊗ₘ κ.comap f hf) =
      expectedDistortion ρ (μ.map f ⊗ₘ κ) := by
  have : IsProbabilityMeasure (μ.map f) := isProb_map hf.aemeasurable
  have hρ_enn : Measurable (fun p : β × γ ↦ ENNReal.ofReal (ρ p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp hρ
  have hf_enn : Measurable (fun p : α × γ ↦ ENNReal.ofReal (ρ (f p.1) p.2)) :=
    hρ_enn.comp (hf.prodMap measurable_id)
  rw [expectedDistortion_def, expectedDistortion_def,
    Measure.lintegral_compProd hf_enn, Measure.lintegral_compProd hρ_enn]
  simp only [Kernel.comap_apply]
  exact (lintegral_map (Measurable.lintegral_kernel_prod_right' hρ_enn) hf).symm

/-- **Theorem 4 (Part 1 & 2) — Exact WMSE Rate-Distortion Equivalence (nats)**. -/
theorem rateDistortion_wmse_eq_rateDistortion_outputMSE
    (μ_W : Measure (Matrix ι κ ℝ)) [IsProbabilityMeasure μ_W] (X : Matrix κ ν ℝ) (D : ℝ) :
    rateDistortion μ_W (fun W W_hat ↦ rawWMSE W W_hat X) D =
      rateDistortion (μ_W.map (· * X)) (fun Y Y_hat ↦ frobeniusSq (Y - Y_hat)) D := by
  classical
  have : StandardBorelSpace (Matrix ι ν ℝ) := inferInstanceAs (StandardBorelSpace (ι → ν → ℝ))
  have hmeas_mul : Measurable (fun W : Matrix ι κ ℝ ↦ W * X) := measurable_mul_const X
  have : IsProbabilityMeasure (μ_W.map (· * X)) := isProb_map hmeas_mul.aemeasurable
  refine le_antisymm ?_ ?_
  · rw [rateDistortion_eq_iInf_kernel (μ_W.map (· * X))]
    refine le_iInf₂ fun κ_Y hκ_Y ↦ le_iInf fun hdist_Y ↦ ?_
    let κ_comap := κ_Y.comap (· * X) hmeas_mul
    have hmeas_pinv : Measurable (fun Y_hat : Matrix ι ν ℝ ↦ Y_hat * pseudoInv X) :=
      measurable_mul_const (pseudoInv X)
    let π_W := (μ_W ⊗ₘ κ_comap).map (Prod.map id (· * pseudoInv X))
    have : IsProbabilityMeasure π_W := isProb_map (measurable_id.prodMap hmeas_pinv).aemeasurable
    have hfst : π_W.fst = μ_W := by
      rw [Measure.fst, Measure.map_map measurable_fst (measurable_id.prodMap hmeas_pinv)]
      exact Measure.fst_compProd μ_W κ_comap
    have hdist_W : expectedDistortion (fun W W_hat ↦ rawWMSE W W_hat X) π_W ≤ ENNReal.ofReal D := by
      rw [expectedDistortion_map _ measurable_id hmeas_pinv
        (measurable_rawWMSE_pair X measurable_fst measurable_snd)]
      exact ((expectedDistortion_mono_cost (fun W Y_hat ↦ rawWMSE_pullback_le W Y_hat X) _).trans
        (expectedDistortion_comap_eq μ_W hmeas_mul κ_Y
          (ρ := fun Y Y_hat ↦ frobeniusSq (Y - Y_hat))
          (measurable_frobeniusSq_pair measurable_fst measurable_snd)).le).trans hdist_Y
    exact (rateDistortion_le_of_coupling π_W hfst hdist_W).trans
      ((mutualInfo_map_prodMap_le (μ_W ⊗ₘ κ_comap) measurable_id hmeas_pinv).trans
        (mutualInfo_compProd_comap_le μ_W hmeas_mul κ_Y))
  · rw [le_rateDistortion_iff]
    intro π hprob hfst hdist
    let π' := π.map (Prod.map (· * X) (· * X))
    have : IsProbabilityMeasure π' := isProb_map (hmeas_mul.prodMap hmeas_mul).aemeasurable
    have hfst' : π'.fst = μ_W.map (· * X) := by
      rw [Measure.fst, Measure.map_map measurable_fst (hmeas_mul.prodMap hmeas_mul),
        show Prod.fst ∘ Prod.map (· * X) (· * X) = (· * X) ∘ Prod.fst from rfl,
        ← Measure.map_map hmeas_mul measurable_fst, ← Measure.fst, hfst]
    have hdist' : expectedDistortion (fun Y Y_hat ↦ frobeniusSq (Y - Y_hat)) π' ≤
        ENNReal.ofReal D := by
      rw [expectedDistortion_map π hmeas_mul hmeas_mul
        (measurable_frobeniusSq_pair measurable_fst measurable_snd),
        show (fun W W_hat : Matrix ι κ ℝ ↦ frobeniusSq (W * X - W_hat * X)) =
          (fun W W_hat ↦ rawWMSE W W_hat X) from
          funext₂ fun W W_hat ↦ by rw [rawWMSE_def, Matrix.sub_mul]]
      exact hdist
    exact (rateDistortion_le_of_coupling π' hfst' hdist').trans
      (mutualInfo_map_prodMap_le π hmeas_mul hmeas_mul)

/-- **Theorem 4 (Part 1 & 2) — Exact WMSE Rate-Distortion Equivalence (bits)**. -/
theorem rateDistortionBits_wmse_eq_rateDistortionBits_outputMSE
    (μ_W : Measure (Matrix ι κ ℝ)) [IsProbabilityMeasure μ_W] (X : Matrix κ ν ℝ) (D : ℝ) :
    rateDistortionBits μ_W (fun W W_hat ↦ rawWMSE W W_hat X) D =
      rateDistortionBits (μ_W.map (· * X)) (fun Y Y_hat ↦ frobeniusSq (Y - Y_hat)) D := by
  rw [rateDistortionBits_def, rateDistortionBits_def,
    rateDistortion_wmse_eq_rateDistortion_outputMSE]

end RateDistortionEquivalence

/-! ### 3. Exact Reverse Water-Filling Closed Form for Gaussian `W` -/

section GaussianWaterFilling

variable (ι : Type*) {κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq ν]

private lemma half_sum_posLog_eq_waterFillRate {α : Type*} [Fintype α] (lam : α → ℝ)
    {μ : ℝ} (hμ : 0 < μ) :
    2⁻¹ * ∑ i : α, posLog (lam i / InformationTheory.RateDistortion.waterFillDistortion lam μ i) =
      waterFillRate lam μ := by
  rw [Finset.mul_sum, waterFillRate_eq_sum_componentRate]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [InformationTheory.RateDistortion.waterFillDistortion_apply]
  rcases lt_or_ge μ (lam i) with h | h
  · rw [min_eq_left h.le, waterFillComponentRate_of_lt h,
      posLog_of_one_le ((one_le_div hμ).mpr h.le)]
  · rw [min_eq_right h, waterFillComponentRate_of_le h]
    by_cases h0 : lam i = 0
    · rw [h0]; simp
    · rw [div_self h0, posLog_of_le_one zero_le_one le_rfl, mul_zero]

private lemma rateDistortion_outputMSE_eq_multivariateGaussian [DecidableEq κ]
    (σ_w : ℝ) (X : Matrix κ ν ℝ) (D : ℝ) :
    rateDistortion ((iidGaussianMatrixMeasure ι κ σ_w).map (· * X))
        (fun Y Y_hat ↦ frobeniusSq (Y - Y_hat)) D =
      rateDistortion (multivariateGaussian (0 : EuclideanSpace ℝ (ν × ι))
          (outputCovMatrix ι σ_w X))
        squaredEuclideanDistortion D := by
  let e : Matrix ι ν ℝ ≃ᵐ EuclideanSpace ℝ (ν × ι) := TauCeti.matrixVecMeasurableEquiv 2
  have hlaw : ((iidGaussianMatrixMeasure ι κ σ_w).map (· * X)).map e =
      multivariateGaussian (0 : EuclideanSpace ℝ (ν × ι)) (outputCovMatrix ι σ_w X) := by
    rw [Measure.map_map e.measurable (measurable_mul_const X),
      show (⇑e ∘ (· * X)) = fun W : Matrix ι κ ℝ ↦ WithLp.toLp 2 (W * X).vec from by
        ext W p; simp [e, TauCeti.matrixVecMeasurableEquiv_apply]]
    exact map_vec_mul_iidGaussianMatrixMeasure ι σ_w X
  rw [← hlaw]
  exact (rateDistortion_map _ e e _ (measurable_frobeniusSq_pair measurable_fst measurable_snd)
    squaredEuclideanDistortion (fun Y Y_hat ↦ by
      rw [squaredEuclideanDistortion_apply, frobeniusSq_eq_norm_toLp_vec_sq, Matrix.vec_sub,
        WithLp.toLp_sub]; simp [e, TauCeti.matrixVecMeasurableEquiv_apply]) D).symm

/-- **Theorem 4 (Closed-Form Reverse Water-Filling in Nats, Explicit Water Level)**. -/
theorem rateDistortion_wmse_eq_waterFillRate_of_waterLevel [DecidableEq κ]
    (σ_w : ℝ) (X : Matrix κ ν ℝ) {D μ : ℝ} (hD : 0 < D) (hμ : 0 < μ)
    (hlevel : waterFillTotalDistortion (outputEigenvalues ι σ_w X) μ = D) :
    rateDistortion (iidGaussianMatrixMeasure ι κ σ_w) (fun W W_hat ↦ rawWMSE W W_hat X) D =
      ENNReal.ofReal (waterFillRate (outputEigenvalues ι σ_w X) μ) := by
  rw [rateDistortion_wmse_eq_rateDistortion_outputMSE,
    rateDistortion_outputMSE_eq_multivariateGaussian,
    rateDistortion_multivariateGaussian_of_waterFill 0 (posSemidef_outputCovMatrix ι σ_w X) hD (by
      simpa [InformationTheory.RateDistortion.waterFillDistortion_apply,
        waterFillTotalDistortion_def, waterFillDistortion_def, outputEigenvalues_def] using hlevel)]
  congr 1
  simpa only [← outputEigenvalues_def] using
    half_sum_posLog_eq_waterFillRate (outputEigenvalues ι σ_w X) hμ

/-- **Theorem 4 (Closed-Form Reverse Water-Filling in Bits, Explicit Water Level)**. -/
theorem rateDistortionBits_wmse_eq_waterFillRateBase2_of_waterLevel [DecidableEq κ]
    (σ_w : ℝ) (X : Matrix κ ν ℝ) {D μ : ℝ} (hD : 0 < D) (hμ : 0 < μ)
    (hlevel : waterFillTotalDistortion (outputEigenvalues ι σ_w X) μ = D) :
    rateDistortionBits (iidGaussianMatrixMeasure ι κ σ_w) (fun W W_hat ↦ rawWMSE W W_hat X) D =
      ENNReal.ofReal (waterFillRateBase2 (outputEigenvalues ι σ_w X) μ) := by
  rw [rateDistortionBits_def,
    rateDistortion_wmse_eq_waterFillRate_of_waterLevel ι σ_w X hD hμ hlevel,
    waterFillRateBase2_eq_div_log_two, ENNReal.ofReal_div_of_pos (Real.log_pos one_lt_two)]

/-- **Theorem 4 (Universal Closed-Form Reverse Water-Filling in Nats)**. -/
theorem rateDistortion_wmse_eq_waterFillRate [DecidableEq κ]
    (σ_w : ℝ) (X : Matrix κ ν ℝ) {D : ℝ} (hD : 0 < D) :
    rateDistortion (iidGaussianMatrixMeasure ι κ σ_w) (fun W W_hat ↦ rawWMSE W W_hat X) D =
      ENNReal.ofReal (waterFillRate (outputEigenvalues ι σ_w X)
        (waterFillLevel (outputEigenvalues ι σ_w X) D)) := by
  rw [rateDistortion_wmse_eq_rateDistortion_outputMSE,
    rateDistortion_outputMSE_eq_multivariateGaussian]
  have hPSD := posSemidef_outputCovMatrix ι σ_w X
  by_cases hS : 0 < ∑ p : ν × ι, outputEigenvalues ι σ_w X p
  · rw [rateDistortion_multivariateGaussian 0 hPSD hD]; congr 1
    simpa only [← outputEigenvalues_def] using
      half_sum_posLog_eq_waterFillRate (outputEigenvalues ι σ_w X)
        (waterFillLevel_pos (outputEigenvalues_nonneg ι σ_w X) hD hS)
  · have hS0 : ∑ p : ν × ι, outputEigenvalues ι σ_w X p = 0 :=
      le_antisymm (not_lt.mp hS) (Finset.sum_nonneg fun p _ ↦ outputEigenvalues_nonneg ι σ_w X p)
    rw [rateDistortion_multivariateGaussian_eq_zero_of_trace_le 0 hPSD (by
      rw [trace_outputCovMatrix_eq_sum_outputEigenvalues, hS0]; exact hD.le),
      waterFillRate_eq_sum_componentRate, Finset.sum_eq_zero fun p _ ↦ by
        rw [(Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
          outputEigenvalues_nonneg ι σ_w X q).mp hS0 p (Finset.mem_univ p)]
        exact waterFillComponentRate_of_le (waterFillLevel_nonneg _ D), ENNReal.ofReal_zero]

/-- **Theorem 4 (Universal Closed-Form Reverse Water-Filling in Bits)**. -/
theorem rateDistortionBits_wmse_eq_waterFillRateBase2 [DecidableEq κ]
    (σ_w : ℝ) (X : Matrix κ ν ℝ) {D : ℝ} (hD : 0 < D) :
    rateDistortionBits (iidGaussianMatrixMeasure ι κ σ_w) (fun W W_hat ↦ rawWMSE W W_hat X) D =
      ENNReal.ofReal (waterFillRateBase2 (outputEigenvalues ι σ_w X)
        (waterFillLevel (outputEigenvalues ι σ_w X) D)) := by
  rw [rateDistortionBits_def, rateDistortion_wmse_eq_waterFillRate ι σ_w X hD,
    waterFillRateBase2_eq_div_log_two, ENNReal.ofReal_div_of_pos (Real.log_pos one_lt_two)]

omit [DecidableEq ν] in
/-- Finiteness of the Gaussian WMSE rate-distortion function for every `D > 0`. -/
theorem rateDistortion_wmse_ne_top [DecidableEq κ] (σ_w : ℝ) (X : Matrix κ ν ℝ) {D : ℝ}
    (hD : 0 < D) :
    rateDistortion (iidGaussianMatrixMeasure ι κ σ_w) (fun W W_hat ↦ rawWMSE W W_hat X) D ≠ ∞ := by
  classical
  exact rateDistortion_wmse_eq_waterFillRate ι σ_w X hD ▸ ENNReal.ofReal_ne_top

omit [DecidableEq ν] in
/-- Finiteness of the Gaussian WMSE rate-distortion function in bits for every `D > 0`. -/
theorem rateDistortionBits_wmse_ne_top [DecidableEq κ] (σ_w : ℝ) (X : Matrix κ ν ℝ) {D : ℝ}
    (hD : 0 < D) :
    rateDistortionBits (iidGaussianMatrixMeasure ι κ σ_w) (fun W W_hat ↦ rawWMSE W W_hat X) D ≠
      ∞ := by
  classical
  exact rateDistortionBits_wmse_eq_waterFillRateBase2 ι σ_w X hD ▸ ENNReal.ofReal_ne_top

omit [DecidableEq ν] in
/-- Above total output variance, the Gaussian WMSE rate-distortion function vanishes. -/
theorem rateDistortion_wmse_eq_zero_of_trace_le [DecidableEq κ] (σ_w : ℝ) (X : Matrix κ ν ℝ)
    {D : ℝ} (hD : (outputCovMatrix ι σ_w X).trace ≤ D) :
    rateDistortion (iidGaussianMatrixMeasure ι κ σ_w) (fun W W_hat ↦ rawWMSE W W_hat X) D = 0 := by
  classical
  rw [rateDistortion_wmse_eq_rateDistortion_outputMSE,
    rateDistortion_outputMSE_eq_multivariateGaussian]
  exact rateDistortion_multivariateGaussian_eq_zero_of_trace_le 0
    (posSemidef_outputCovMatrix ι σ_w X) hD

omit [DecidableEq ν] in
/-- Above total output variance, the Gaussian WMSE rate-distortion function in bits vanishes. -/
theorem rateDistortionBits_wmse_eq_zero_of_trace_le [DecidableEq κ] (σ_w : ℝ) (X : Matrix κ ν ℝ)
    {D : ℝ} (hD : (outputCovMatrix ι σ_w X).trace ≤ D) :
    rateDistortionBits (iidGaussianMatrixMeasure ι κ σ_w) (fun W W_hat ↦ rawWMSE W W_hat X) D =
      0 := by
  rw [rateDistortionBits_def, rateDistortion_wmse_eq_zero_of_trace_le ι σ_w X hD,
    ENNReal.zero_div]

/-- **KKT Reverse Water-Filling Optimality Without Strict Eigenvalue Positivity**. -/
theorem waterFillRate_le_of_sum_le_nonneg {α : Type*} [Fintype α] {lam D : α → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hlam : ∀ p, 0 ≤ lam p) (hD_nonneg : ∀ p, 0 ≤ D p) (hD_le : ∀ p, D p ≤ lam p)
    (hD_pos : ∀ p, 0 < lam p → 0 < D p) (hsum : ∑ p : α, D p ≤ waterFillTotalDistortion lam μ) :
    waterFillRate lam μ ≤ (2 : ℝ)⁻¹ * ∑ p : α, Real.log (lam p / D p) := by
  rw [waterFillRate_eq_sum_log_div_waterFillDistortion]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← sub_nonpos, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum (g := fun p ↦ (D p - waterFillDistortion μ (lam p)) / μ)
    fun p _ ↦ ?_).trans (by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← waterFillTotalDistortion_def]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsum) hμ.le)
  rcases (hlam p).eq_or_lt with h0 | hpos
  · rw [← h0, le_antisymm (h0 ▸ hD_le p) (hD_nonneg p), waterFillDistortion_of_le hμ.le]; simp
  · have hDp : 0 < D p := hD_pos p hpos
    have hDs_pos : 0 < waterFillDistortion μ (lam p) := waterFillDistortion_pos hμ hpos
    rw [show Real.log (lam p / waterFillDistortion μ (lam p)) - Real.log (lam p / D p) =
        Real.log (D p / waterFillDistortion μ (lam p)) from by
      rw [← Real.log_div (div_pos hpos hDs_pos).ne' (div_pos hpos hDp).ne']
      congr 1; field_simp [hpos.ne', hDp.ne', hDs_pos.ne']]
    exact log_div_waterFillDistortion_le hμ hpos hDp (hD_le p)

/-- Base-2 KKT reverse water-filling optimality for arbitrary nonnegative spectra. -/
theorem waterFillRateBase2_le_of_sum_le_nonneg {α : Type*} [Fintype α] {lam D : α → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hlam : ∀ p, 0 ≤ lam p) (hD_nonneg : ∀ p, 0 ≤ D p) (hD_le : ∀ p, D p ≤ lam p)
    (hD_pos : ∀ p, 0 < lam p → 0 < D p) (hsum : ∑ p : α, D p ≤ waterFillTotalDistortion lam μ) :
    waterFillRateBase2 lam μ ≤ (2 : ℝ)⁻¹ * ∑ p : α, Real.logb 2 (lam p / D p) := by
  rw [waterFillRateBase2_eq_div_log_two,
    show (2 : ℝ)⁻¹ * ∑ p : α, Real.logb 2 (lam p / D p) =
      ((2 : ℝ)⁻¹ * ∑ p : α, Real.log (lam p / D p)) / Real.log 2 from by
      simp only [Real.logb, ← Finset.sum_div, mul_div_assoc]]
  exact div_le_div_of_nonneg_right
    (waterFillRate_le_of_sum_le_nonneg hμ hlam hD_nonneg hD_le hD_pos hsum)
    (Real.log_nonneg one_le_two)

end GaussianWaterFilling

end Papers.arxiv_2606_12876

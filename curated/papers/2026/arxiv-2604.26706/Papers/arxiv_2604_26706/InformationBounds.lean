module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantan Banerjee, "A Leakage Bound for
   Confidence Sets after Black-Box Selection", arXiv:2604.26706v1,
   https://arxiv.org/abs/2604.26706. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Information-Theoretic and Matrix-Analytic Leakage Bounds for Screening Mechanisms

Formalizes the information-theoretic and matrix-analytic pillars supporting the Gaussian noisy
screening bound (Proposition 2, Section 4 and Appendix A) and the finite-message
compressed-screening bound (Proposition 3, Appendix B) in Sayantan Banerjee, *A Leakage Bound for
Confidence Sets after Black-Box Selection* (`paper.tex`, `arXiv:2604.26706v1`).

## Main declarations

* Randomized data processing inequality (Section 4, Appendix A, Appendix B):
  `Papers.arxiv_2604_26706.mutualInfoRV_comp_pair_le_of_indepFun`,
  `Papers.arxiv_2604_26706.mutualInfoRV_comp₂_le_of_indepFun`.
* Additive-noise Markov sufficiency (Appendix A, lines 487–496):
  `Papers.arxiv_2604_26706.mutualInfoRV_add_eq_mutualInfoRV_comp`.
* Matrix positivity, determinant ratio, and Gaussian channel mutual information bound
  (Proposition 2, Appendix A, lines 497–524):
  `Papers.arxiv_2604_26706.posDef_sq_smul_one`,
  `Papers.arxiv_2604_26706.posDef_add_smul_one_of_posSemidef`,
  `Papers.arxiv_2604_26706.posDef_one_add_inv_sq_smul_of_posSemidef`,
  `Papers.arxiv_2604_26706.det_add_smul_one_div_det_smul_one`,
  `Papers.arxiv_2604_26706.det_one_add_inv_sq_smul_pos`,
  `Papers.arxiv_2604_26706.one_le_det_one_add_inv_sq_smul`,
  `Papers.arxiv_2604_26706.mutualInfoRV_add_gaussian_le`,
  `Papers.arxiv_2604_26706.mutualInfoRV_add_gaussian_ne_top`.
* Log-determinant trace inequality and Popoviciu bounded-interval covariance trace bound
  (Section 4 lines 306–311, Appendix A lines 536–555):
  `Papers.arxiv_2604_26706.log_det_one_add_smul_le_card_mul_log`,
  `Papers.arxiv_2604_26706.memLp_two_of_mem_Icc`,
  `Papers.arxiv_2604_26706.trace_covMatrix_le_of_mem_Icc`.
* Finite deterministic mutual information identity (Appendix B, lines 601–604):
  `Papers.arxiv_2604_26706.mutualInfoRV_comp_eq_shannonEntropyRVReal`.

## Source correspondence

* Section 4 and Appendix A (lines 482–496) in `paper.tex`:
  `Papers.arxiv_2604_26706.mutualInfoRV_comp_pair_le_of_indepFun`,
  `Papers.arxiv_2604_26706.mutualInfoRV_comp₂_le_of_indepFun`,
  `Papers.arxiv_2604_26706.mutualInfoRV_add_eq_mutualInfoRV_comp`.
* Proposition 2 and Appendix A (lines 497–555) in `paper.tex`:
  `Papers.arxiv_2604_26706.posDef_sq_smul_one`,
  `Papers.arxiv_2604_26706.posDef_add_smul_one_of_posSemidef`,
  `Papers.arxiv_2604_26706.posDef_one_add_inv_sq_smul_of_posSemidef`,
  `Papers.arxiv_2604_26706.det_add_smul_one_div_det_smul_one`,
  `Papers.arxiv_2604_26706.det_one_add_inv_sq_smul_pos`,
  `Papers.arxiv_2604_26706.one_le_det_one_add_inv_sq_smul`,
  `Papers.arxiv_2604_26706.mutualInfoRV_add_gaussian_le`,
  `Papers.arxiv_2604_26706.mutualInfoRV_add_gaussian_ne_top`,
  `Papers.arxiv_2604_26706.log_det_one_add_smul_le_card_mul_log`.
* Section 4 (lines 306–311) in `paper.tex`:
  `Papers.arxiv_2604_26706.memLp_two_of_mem_Icc`,
  `Papers.arxiv_2604_26706.trace_covMatrix_le_of_mem_Icc`.
* Appendix B and Proposition 3 (lines 596–604) in `paper.tex`:
  `Papers.arxiv_2604_26706.mutualInfoRV_comp_eq_shannonEntropyRVReal`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2604_26706

/-! ### 1. Randomized Data Processing Inequality -/

section RandomizedDPI

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- **Randomized data processing inequality** (paired form): if $U$ is independent of $(W, D)$
and $\mathcal{A} : \mathcal{W} \times \mathcal{U} \to \mathcal{S}$ is measurable, then the mutual
information between $\mathcal{A}(W, U)$ and $D$ does not exceed the mutual information between
$W$ and $D$. -/
theorem mutualInfoRV_comp_pair_le_of_indepFun
    {𝒲 𝒰 𝒟 𝒮 Ω : Type*} [MeasurableSpace 𝒲] [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒟] [MeasurableSpace 𝒮] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → 𝒲} {U : Ω → 𝒰} {D : Ω → 𝒟} {A : 𝒲 × 𝒰 → 𝒮}
    (hW : AEMeasurable W P) (hU : AEMeasurable U P) (hD : AEMeasurable D P)
    (hA : Measurable A) (hind : IndepFun U (fun ω ↦ (W ω, D ω)) P) :
    mutualInfoRV (fun ω ↦ A (W ω, U ω)) D P ≤ mutualInfoRV W D P := by
  have hdpi : mutualInfoRV (A ∘ fun ω ↦ (W ω, U ω)) (id ∘ D) P ≤
      mutualInfoRV (fun ω ↦ (W ω, U ω)) D P :=
    InformationTheory.mutualInfoRV_comp_le (hW.prodMk hU) hD hA measurable_id
  refine hdpi.trans_eq ?_
  let e₁ : (𝒲 × 𝒟) × 𝒰 ≃ᵐ 𝒲 × (𝒟 × 𝒰) := MeasurableEquiv.prodAssoc
  let e₂ : 𝒲 × (𝒟 × 𝒰) ≃ᵐ 𝒲 × (𝒰 × 𝒟) :=
    (MeasurableEquiv.refl 𝒲).prodCongr MeasurableEquiv.prodComm
  let e₃ : 𝒲 × (𝒰 × 𝒟) ≃ᵐ (𝒲 × 𝒰) × 𝒟 := MeasurableEquiv.prodAssoc.symm
  let e : (𝒲 × 𝒟) × 𝒰 ≃ᵐ (𝒲 × 𝒰) × 𝒟 := (e₁.trans e₂).trans e₃
  have hind_WU : IndepFun W U P := (hind.comp measurable_id measurable_fst).symm
  have hmap_joint : P.map (fun ω ↦ ((W ω, U ω), D ω)) =
      ((P.map fun ω ↦ (W ω, D ω)).prod (P.map U)).map e := by
    have hprod : P.map (fun ω ↦ ((W ω, D ω), U ω)) =
        (P.map fun ω ↦ (W ω, D ω)).prod (P.map U) :=
      (indepFun_iff_map_prod_eq_prod_map_map (hW.prodMk hD) hU).mp hind.symm
    rw [← hprod, AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
      ((hW.prodMk hD).prodMk hU)]
    rfl
  have hmap_prod : (P.map fun ω ↦ (W ω, U ω)).prod (P.map D) =
      (((P.map W).prod (P.map D)).prod (P.map U)).map e := by
    have hWU : P.map (fun ω ↦ (W ω, U ω)) = (P.map W).prod (P.map U) :=
      (indepFun_iff_map_prod_eq_prod_map_map hW hU).mp hind_WU
    rw [hWU]
    have h1 : (((P.map W).prod (P.map D)).prod (P.map U)).map e₁ =
        (P.map W).prod ((P.map D).prod (P.map U)) :=
      Measure.prodAssoc_prod
    have h2 : ((P.map W).prod ((P.map D).prod (P.map U))).map e₂ =
        (P.map W).prod ((P.map U).prod (P.map D)) := by
      have he₂ : (⇑e₂ : 𝒲 × (𝒟 × 𝒰) → 𝒲 × (𝒰 × 𝒟)) = Prod.map id Prod.swap := rfl
      rw [he₂, ← Measure.map_prod_map (P.map W) ((P.map D).prod (P.map U))
        measurable_id measurable_swap, Measure.map_id, Measure.prod_swap]
    have h3 : ((P.map W).prod ((P.map U).prod (P.map D))).map e₃ =
        ((P.map W).prod (P.map U)).prod (P.map D) := by
      have hassoc := congrArg (Measure.map e₃)
        (Measure.prodAssoc_prod (μ := P.map W) (ν := P.map U) (τ := P.map D))
      have he₃ : (e₃ : 𝒲 × (𝒰 × 𝒟) → (𝒲 × 𝒰) × 𝒟) = MeasurableEquiv.prodAssoc.symm := rfl
      rw [he₃, MeasurableEquiv.map_symm_map] at hassoc
      exact hassoc.symm
    rw [show (⇑e : (𝒲 × 𝒟) × 𝒰 → (𝒲 × 𝒰) × 𝒟) = e₃ ∘ (e₂ ∘ e₁) from rfl,
      ← Measure.map_map e₃.measurable (e₂.measurable.comp e₁.measurable),
      ← Measure.map_map e₂.measurable e₁.measurable, h1, h2, h3]
  have hfst_WD : (P.map fun ω ↦ (W ω, D ω)).fst = P.map W :=
    Measure.fst_map_prodMk₀ hW hD
  have hsnd_WD : (P.map fun ω ↦ (W ω, D ω)).snd = P.map D :=
    Measure.snd_map_prodMk₀ hW hD
  have hfst_WU : (P.map fun ω ↦ ((W ω, U ω), D ω)).fst = P.map fun ω ↦ (W ω, U ω) :=
    Measure.fst_map_prodMk₀ (hW.prodMk hU) hD
  have hsnd_WU : (P.map fun ω ↦ ((W ω, U ω), D ω)).snd = P.map D :=
    Measure.snd_map_prodMk₀ (hW.prodMk hU) hD
  rw [mutualInfoRV_def, mutualInfo_def, hfst_WU, hsnd_WU, hmap_joint, hmap_prod,
    klDiv_map_measurableEquiv _ _ e, Measure.klDiv_prod_left (P.map U), measure_univ, one_mul,
    ← hfst_WD, ← hsnd_WD, ← mutualInfo_def, ← mutualInfoRV_def]

/-- **Randomized data processing inequality** (curried form): if $U$ is independent of $(W, D)$
and $\mathcal{A} : \mathcal{W} \to \mathcal{U} \to \mathcal{S}$ is jointly measurable, then
$I_P(\mathcal{A}(W, U); D) \le I_P(W; D)$. -/
theorem mutualInfoRV_comp₂_le_of_indepFun
    {𝒲 𝒰 𝒟 𝒮 Ω : Type*} [MeasurableSpace 𝒲] [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒟] [MeasurableSpace 𝒮] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → 𝒲} {U : Ω → 𝒰} {D : Ω → 𝒟} {A : 𝒲 → 𝒰 → 𝒮}
    (hW : AEMeasurable W P) (hU : AEMeasurable U P) (hD : AEMeasurable D P)
    (hA : Measurable (Function.uncurry A)) (hind : IndepFun U (fun ω ↦ (W ω, D ω)) P) :
    mutualInfoRV (fun ω ↦ A (W ω) (U ω)) D P ≤ mutualInfoRV W D P := by
  change mutualInfoRV (fun ω ↦ Function.uncurry A (W ω, U ω)) D P ≤ mutualInfoRV W D P
  exact mutualInfoRV_comp_pair_le_of_indepFun hW hU hD hA hind

end RandomizedDPI

/-! ### 2. Additive-Noise Markov Sufficiency -/

section AdditiveNoiseSufficiency

private noncomputable def shiftKernel {q : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin q)))
    [SFinite μ] :
    Kernel (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q)) where
  toFun t := μ.map (fun x ↦ t + x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) ↦
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 + p.2)) :=
      (measurable_one.indicator hs).comp (by fun_prop)
    have heq : (fun t ↦ (μ.map (fun x ↦ t + x)) s) =
        fun t ↦ ∫⁻ x, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t + x) ∂μ := by
      funext t
      rw [Measure.map_apply (by fun_prop) hs, ← lintegral_indicator_one (hs.preimage (by fun_prop))]
      rfl
    rw [heq]
    exact hmeas.lintegral_prod_right'

private lemma shiftKernel_apply {q : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin q)))
    [SFinite μ] (t : EuclideanSpace ℝ (Fin q)) :
    shiftKernel μ t = μ.map (fun x ↦ t + x) := rfl

private instance instIsMarkovKernelShiftKernel {q : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin q))) [IsProbabilityMeasure μ] :
    IsMarkovKernel (shiftKernel μ) :=
  ⟨fun t ↦ by rw [shiftKernel_apply]; infer_instance⟩

private lemma map_prod_add_eq_compProd {q : ℕ} {𝒟 Ω : Type*}
    [MeasurableSpace 𝒟] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → 𝒟} {T : 𝒟 → EuclideanSpace ℝ (Fin q)} {ξ : Ω → EuclideanSpace ℝ (Fin q)}
    (hD : AEMeasurable D P) (hT : Measurable T) (hξ : AEMeasurable ξ P)
    (hind : IndepFun ξ D P) :
    P.map (fun ω ↦ (D ω, T (D ω) + ξ ω)) =
      (P.map D) ⊗ₘ ((shiftKernel (P.map ξ)).comap T hT) := by
  let f : 𝒟 × EuclideanSpace ℝ (Fin q) → 𝒟 × EuclideanSpace ℝ (Fin q) :=
    fun p ↦ (p.1, T p.1 + p.2)
  have hf : Measurable f := measurable_fst.prodMk ((hT.comp measurable_fst).add measurable_snd)
  have hprod : P.map (fun ω ↦ (D ω, ξ ω)) = (P.map D).prod (P.map ξ) :=
    (indepFun_iff_map_prod_eq_prod_map_map hD hξ).mp hind.symm
  have hmap : P.map (fun ω ↦ (D ω, T (D ω) + ξ ω)) = ((P.map D).prod (P.map ξ)).map f := by
    rw [← hprod, AEMeasurable.map_map_of_aemeasurable hf.aemeasurable (hD.prodMk hξ)]
    rfl
  rw [hmap]
  ext s hs
  rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs), Measure.compProd_apply hs]
  refine lintegral_congr fun d ↦ ?_
  rw [Kernel.comap_apply, shiftKernel_apply,
    Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  rfl

private lemma map_comp_prod_add_eq_compProd {q : ℕ} {𝒟 Ω : Type*}
    [MeasurableSpace 𝒟] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → 𝒟} {T : 𝒟 → EuclideanSpace ℝ (Fin q)} {ξ : Ω → EuclideanSpace ℝ (Fin q)}
    (hD : AEMeasurable D P) (hT : Measurable T) (hξ : AEMeasurable ξ P)
    (hind : IndepFun ξ D P) :
    P.map (fun ω ↦ (T (D ω), T (D ω) + ξ ω)) =
      (P.map (T ∘ D)) ⊗ₘ shiftKernel (P.map ξ) := by
  have hTD : AEMeasurable (T ∘ D) P := hT.comp_aemeasurable hD
  have hind_TD : IndepFun ξ (T ∘ D) P := hind.comp measurable_id hT
  have h := map_prod_add_eq_compProd hTD measurable_id hξ hind_TD
  simpa using h

/-- **Additive-noise Markov sufficiency**: for any measurable map
$T : \mathcal{D} \to \mathbb{R}^q$ and noise $\xi$ independent of $D$, the noisy summary
$W = T(D) + \xi$ satisfies $I_P(T(D) + \xi; D) = I_P(T(D) + \xi; T(D))$. -/
theorem mutualInfoRV_add_eq_mutualInfoRV_comp
    {q : ℕ} {𝒟 Ω : Type*} [MeasurableSpace 𝒟] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → 𝒟} {T : 𝒟 → EuclideanSpace ℝ (Fin q)} {ξ : Ω → EuclideanSpace ℝ (Fin q)}
    (hD : AEMeasurable D P) (hT : Measurable T) (hξ : AEMeasurable ξ P)
    (hind : IndepFun ξ D P) :
    mutualInfoRV (fun ω ↦ T (D ω) + ξ ω) D P =
      mutualInfoRV (fun ω ↦ T (D ω) + ξ ω) (T ∘ D) P := by
  have hTD : AEMeasurable (T ∘ D) P := hT.comp_aemeasurable hD
  have hW : AEMeasurable (fun ω ↦ T (D ω) + ξ ω) P := hTD.add hξ
  rw [mutualInfoRV_comm hW hD, mutualInfoRV_comm hW hTD]
  let κ := shiftKernel (P.map ξ)
  let μW := P.map fun ω ↦ T (D ω) + ξ ω
  have hfst_D : (P.map fun ω ↦ (D ω, T (D ω) + ξ ω)).fst = P.map D :=
    Measure.fst_map_prodMk₀ hD hW
  have hsnd_D : (P.map fun ω ↦ (D ω, T (D ω) + ξ ω)).snd = μW :=
    Measure.snd_map_prodMk₀ hD hW
  have hfst_T : (P.map fun ω ↦ ((T ∘ D) ω, T (D ω) + ξ ω)).fst = P.map (T ∘ D) :=
    Measure.fst_map_prodMk₀ hTD hW
  have hsnd_T : (P.map fun ω ↦ ((T ∘ D) ω, T (D ω) + ξ ω)).snd = μW :=
    Measure.snd_map_prodMk₀ hTD hW
  have hmap_T : P.map (T ∘ D) = (P.map D).map T :=
    (AEMeasurable.map_map_of_aemeasurable hT.aemeasurable hD).symm
  rw [mutualInfoRV_def, mutualInfo_def, hfst_D, hsnd_D,
    map_prod_add_eq_compProd hD hT hξ hind, ← Measure.compProd_const]
  rw [mutualInfoRV_def, mutualInfo_def, hfst_T, hsnd_T]
  change _ = klDiv (P.map fun ω ↦ (T (D ω), T (D ω) + ξ ω)) ((P.map (T ∘ D)).prod μW)
  rw [map_comp_prod_add_eq_compProd hD hT hξ hind, ← Measure.compProd_const]
  rw [TauCeti.klDiv_compProd_right, TauCeti.klDiv_compProd_right, hmap_T]
  have hmeas_kl : Measurable fun t : EuclideanSpace ℝ (Fin q) ↦
      klDiv (κ t) (Kernel.const (EuclideanSpace ℝ (Fin q)) μW t) :=
    ProbabilityTheory.Kernel.measurable_klDiv κ (Kernel.const _ μW)
  rw [lintegral_map hmeas_kl hT]
  refine lintegral_congr fun d ↦ ?_
  simp [κ, Kernel.comap_apply, Kernel.const_apply]

end AdditiveNoiseSufficiency

/-! ### 3. Gaussian Channel Mutual Information Bound -/

section GaussianChannel

/-- Scaled identity covariance $\tau^2 I_q$ is positive definite whenever $\tau \ne 0$. -/
theorem posDef_sq_smul_one {q : ℕ} {τ : ℝ} (hτ : τ ≠ 0) :
    (τ ^ 2 • (1 : Matrix (Fin q) (Fin q) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (sq_pos_of_ne_zero hτ)

/-- Adding $\tau^2 I_q$ ($\tau \ne 0$) to a positive-semidefinite matrix yields a positive-definite
matrix. -/
theorem posDef_add_smul_one_of_posSemidef {q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ}
    (hS : S.PosSemidef) {τ : ℝ} (hτ : τ ≠ 0) :
    (S + τ ^ 2 • (1 : Matrix (Fin q) (Fin q) ℝ)).PosDef :=
  (posDef_sq_smul_one hτ).posSemidef_add hS

/-- For any positive-semidefinite $S$ and $\tau \in \mathbb{R}$, $I_q + \tau^{-2} S$ is positive
definite. -/
theorem posDef_one_add_inv_sq_smul_of_posSemidef {q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ}
    (hS : S.PosSemidef) (τ : ℝ) :
    (1 + τ⁻¹ ^ 2 • S).PosDef :=
  Matrix.PosDef.one.add_posSemidef (hS.smul (sq_nonneg τ⁻¹))

/-- Determinant ratio identity $\det(S + \tau^2 I_q) / \det(\tau^2 I_q) = \det(I_q + \tau^{-2} S)$
for $\tau \ne 0$. -/
theorem det_add_smul_one_div_det_smul_one {q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ)
    {τ : ℝ} (hτ : τ ≠ 0) :
    (S + τ ^ 2 • (1 : Matrix (Fin q) (Fin q) ℝ)).det /
        (τ ^ 2 • (1 : Matrix (Fin q) (Fin q) ℝ)).det =
      (1 + τ⁻¹ ^ 2 • S).det := by
  have hfactor : S + τ ^ 2 • (1 : Matrix (Fin q) (Fin q) ℝ) =
      (τ ^ 2 • (1 : Matrix (Fin q) (Fin q) ℝ)) * (1 + τ⁻¹ ^ 2 • S) := by
    simp [smul_smul, inv_pow, hτ, add_comm]
  have hdet_ne : (τ ^ 2 • (1 : Matrix (Fin q) (Fin q) ℝ)).det ≠ 0 :=
    (posDef_sq_smul_one hτ).det_pos.ne'
  rw [hfactor, Matrix.det_mul, mul_div_cancel_left₀ _ hdet_ne]

/-- Strict positivity of $\det(I_q + \tau^{-2} S)$ for positive-semidefinite $S$. -/
theorem det_one_add_inv_sq_smul_pos {q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ}
    (hS : S.PosSemidef) (τ : ℝ) :
    0 < (1 + τ⁻¹ ^ 2 • S).det :=
  (posDef_one_add_inv_sq_smul_of_posSemidef hS τ).det_pos

/-- Lower bound $1 \le \det(I_q + \tau^{-2} S)$ for positive-semidefinite $S$. -/
theorem one_le_det_one_add_inv_sq_smul {q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ}
    (hS : S.PosSemidef) (τ : ℝ) :
    1 ≤ (1 + τ⁻¹ ^ 2 • S).det :=
  (hS.smul (sq_nonneg τ⁻¹)).one_le_det_one_add

private noncomputable def gaussianShiftKernel (q : ℕ) (τ : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q)) where
  toFun t := multivariateGaussian t (τ ^ 2 • (1 : Matrix (Fin q) (Fin q) ℝ))
  measurable' := measurable_multivariateGaussian.comp (measurable_id.prodMk measurable_const)

private lemma gaussianShiftKernel_apply {q : ℕ} (τ : ℝ) (t : EuclideanSpace ℝ (Fin q)) :
    gaussianShiftKernel q τ t =
      multivariateGaussian t (τ ^ 2 • (1 : Matrix (Fin q) (Fin q) ℝ)) := rfl

private instance instIsMarkovKernelGaussianShiftKernel (q : ℕ) (τ : ℝ) :
    IsMarkovKernel (gaussianShiftKernel q τ) :=
  ⟨fun t ↦ by rw [gaussianShiftKernel_apply]; infer_instance⟩

private lemma shiftKernel_eq_gaussianShiftKernel {q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → EuclideanSpace ℝ (Fin q)} {τ : ℝ}
    (hτ : τ ≠ 0)
    (hξ : HasLaw ξ (multivariateGaussian 0 (τ ^ 2 • (1 : Matrix (Fin q) (Fin q) ℝ))) P) :
    shiftKernel (P.map ξ) = gaussianShiftKernel q τ := by
  ext t s hs
  rw [shiftKernel_apply, gaussianShiftKernel_apply, hξ.map_eq]
  have hS₁ : (τ ^ 2 • (1 : Matrix (Fin q) (Fin q) ℝ)).PosSemidef :=
    (posDef_sq_smul_one hτ).posSemidef
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin q)) hS₁ (1 : Matrix (Fin q) (Fin q) ℝ) t
  have hfun : (fun x : EuclideanSpace ℝ (Fin q) ↦
      (1 : Matrix (Fin q) (Fin q) ℝ).toEuclideanLin x + t) = fun x ↦ t + x := by
    funext x
    simp [add_comm]
  have hmean : (1 : Matrix (Fin q) (Fin q) ℝ).toEuclideanLin 0 + t = t := by simp
  have hcov : (1 : Matrix (Fin q) (Fin q) ℝ) * (τ ^ 2 • 1) *
      (1 : Matrix (Fin q) (Fin q) ℝ).transpose = τ ^ 2 • 1 := by
    simp
  rw [hfun, hmean, hcov] at haff
  rw [haff]

/-- **Gaussian channel mutual information bound**: for $T(D) \in \mathbb{R}^q$ square-integrable
with covariance $\Sigma_T = \mathrm{cov}_P(T(D))$ and independent additive Gaussian noise
$\xi \sim N(0, \tau^2 I_q)$ ($\tau \ne 0$),
$I_P(T(D) + \xi; T(D)) \le \frac{1}{2} \log \det(I_q + \tau^{-2} \Sigma_T)$. -/
theorem mutualInfoRV_add_gaussian_le
    {q : ℕ} {𝒟 Ω : Type*} [MeasurableSpace 𝒟] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → 𝒟} {T : 𝒟 → EuclideanSpace ℝ (Fin q)} {ξ : Ω → EuclideanSpace ℝ (Fin q)}
    {τ : ℝ} (hτ : τ ≠ 0) (hD : AEMeasurable D P) (hT : Measurable T)
    (hMem : MemLp (T ∘ D) 2 P)
    (hξ : HasLaw ξ (multivariateGaussian 0 (τ ^ 2 • (1 : Matrix (Fin q) (Fin q) ℝ))) P)
    (hind : IndepFun ξ D P) :
    mutualInfoRV (fun ω ↦ T (D ω) + ξ ω) (T ∘ D) P ≤
      ENNReal.ofReal (2⁻¹ * Real.log (1 + τ⁻¹ ^ 2 • TauCeti.covMatrix (P.map (T ∘ D))).det) := by
  let E := EuclideanSpace ℝ (Fin q)
  let Y : Ω → E := T ∘ D
  let W : Ω → E := fun ω ↦ T (D ω) + ξ ω
  have hYm : AEMeasurable Y P := hT.comp_aemeasurable hD
  have hW : AEMeasurable W P := hYm.add hξ.aemeasurable
  let μT : Measure E := P.map Y
  let mT : E := ∫ t, t ∂μT
  let covT : Matrix (Fin q) (Fin q) ℝ := TauCeti.covMatrix μT
  let S₁ : Matrix (Fin q) (Fin q) ℝ := τ ^ 2 • (1 : Matrix (Fin q) (Fin q) ℝ)
  let S₂ : Matrix (Fin q) (Fin q) ℝ := covT + S₁
  have hμT_mem : MemLp id 2 μT := (memLp_map_measure_iff aestronglyMeasurable_id hYm).2 hMem
  have hcov_psd : covT.PosSemidef := TauCeti.posSemidef_covMatrix μT hμT_mem
  have hS₁_pd : S₁.PosDef := posDef_sq_smul_one hτ
  have hS₂_pd : S₂.PosDef := posDef_add_smul_one_of_posSemidef hcov_psd hτ
  let κ := gaussianShiftKernel q τ
  let ν₂ : Measure E := multivariateGaussian mT S₂
  have hjoint : P.map (fun ω ↦ (Y ω, W ω)) = μT ⊗ₘ κ := by
    change P.map (fun ω ↦ (T (D ω), T (D ω) + ξ ω)) = μT ⊗ₘ κ
    rw [map_comp_prod_add_eq_compProd hD hT hξ.aemeasurable hind,
      shiftKernel_eq_gaussianShiftKernel hτ hξ]
  have hmi_comm : mutualInfoRV W Y P = mutualInfo (μT ⊗ₘ κ) := by
    rw [mutualInfoRV_comm hW hYm, mutualInfoRV_def, hjoint]
  have hle_kl : mutualInfo (μT ⊗ₘ κ) ≤ klDiv (μT ⊗ₘ κ) (μT ⊗ₘ Kernel.const E ν₂) := by
    calc mutualInfo (μT ⊗ₘ κ)
        ≤ klDiv (μT ⊗ₘ κ) ((μT ⊗ₘ κ).fst.prod ν₂) :=
          InformationTheory.mutualInfo_le_klDiv_fst_prod (μT ⊗ₘ κ) ν₂
      _ = klDiv (μT ⊗ₘ κ) (μT ⊗ₘ Kernel.const E ν₂) := by
          rw [Measure.fst_compProd, Measure.compProd_const]
  rw [hmi_comm]
  refine hle_kl.trans ?_
  rw [TauCeti.klDiv_compProd_right]
  let f : E → ℝ := fun t ↦ 2⁻¹ * (Real.log (S₂.det / S₁.det) - (Fintype.card (Fin q) : ℝ) +
    (S₂⁻¹ * S₁).trace + ⟪t - mT, S₂⁻¹.toEuclideanLin (t - mT)⟫)
  have hkl_eq : ∀ t : E,
      klDiv (κ t) (Kernel.const E ν₂ t) = ENNReal.ofReal (f t) := fun t ↦ by
    rw [Kernel.const_apply, gaussianShiftKernel_apply]
    have hquad : ⟪mT - t, S₂⁻¹.toEuclideanLin (mT - t)⟫ =
        ⟪t - mT, S₂⁻¹.toEuclideanLin (t - mT)⟫ := by
      have h : mT - t = -(t - mT) := by abel
      rw [h, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    rw [InformationTheory.klDiv_multivariateGaussian t mT hS₁_pd hS₂_pd, hquad]
  have hf_nonneg : ∀ t : E, 0 ≤ f t := fun t ↦ by
    have hquad : ⟪mT - t, S₂⁻¹.toEuclideanLin (mT - t)⟫ =
        ⟪t - mT, S₂⁻¹.toEuclideanLin (t - mT)⟫ := by
      have h : mT - t = -(t - mT) := by abel
      rw [h, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    have htoReal := InformationTheory.toReal_klDiv_multivariateGaussian t mT hS₁_pd hS₂_pd
    rw [hquad] at htoReal
    dsimp only [f]
    rw [← htoReal]
    exact ENNReal.toReal_nonneg
  have hf_int : Integrable f μT := by
    have hq := InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two hμT_mem S₂⁻¹ mT
    exact ((integrable_const _).add hq).const_mul _
  have hint_eq : ∫ t, f t ∂μT = 2⁻¹ * Real.log (1 + τ⁻¹ ^ 2 • covT).det := by
    have hq_int := InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
      hμT_mem S₂⁻¹ mT
    have hquad_exp : ∫ t, ⟪t - mT, S₂⁻¹.toEuclideanLin (t - mT)⟫ ∂μT = (S₂⁻¹ * covT).trace := by
      rw [InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add hμT_mem
        hS₂_pd.inv.isHermitian mT]
      have hm : ∫ y, y ∂μT = mT := rfl
      rw [hm, sub_self, map_zero, inner_zero_right, add_zero]
    rw [integral_const_mul, integral_add (integrable_const _) hq_int, integral_const,
      probReal_univ, one_smul, hquad_exp]
    have hinv : S₂⁻¹ * S₂ = 1 :=
      Matrix.nonsing_inv_mul S₂ (isUnit_iff_ne_zero.mpr hS₂_pd.det_pos.ne')
    have htr : (S₂⁻¹ * S₁).trace + (S₂⁻¹ * covT).trace = (Fintype.card (Fin q) : ℝ) := by
      rw [← Matrix.trace_add, ← Matrix.mul_add, add_comm S₁ covT]
      change (S₂⁻¹ * S₂).trace = _
      rw [hinv, Matrix.trace_one]
    have hdet : S₂.det / S₁.det = (1 + τ⁻¹ ^ 2 • covT).det :=
      det_add_smul_one_div_det_smul_one covT hτ
    rw [hdet]
    linarith
  simp_rw [hkl_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall hf_nonneg), hint_eq]

/-- Finiteness of the Gaussian channel mutual information $I_P(T(D) + \xi; T(D))$. -/
theorem mutualInfoRV_add_gaussian_ne_top
    {q : ℕ} {𝒟 Ω : Type*} [MeasurableSpace 𝒟] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → 𝒟} {T : 𝒟 → EuclideanSpace ℝ (Fin q)} {ξ : Ω → EuclideanSpace ℝ (Fin q)}
    {τ : ℝ} (hτ : τ ≠ 0) (hD : AEMeasurable D P) (hT : Measurable T)
    (hMem : MemLp (T ∘ D) 2 P)
    (hξ : HasLaw ξ (multivariateGaussian 0 (τ ^ 2 • (1 : Matrix (Fin q) (Fin q) ℝ))) P)
    (hind : IndepFun ξ D P) :
    mutualInfoRV (fun ω ↦ T (D ω) + ξ ω) (T ∘ D) P ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (mutualInfoRV_add_gaussian_le hτ hD hT hMem hξ hind)

end GaussianChannel

/-! ### 4. Log-Determinant Trace Inequality & Popoviciu Trace Bound -/

section TraceBounds

/-- **Log-determinant trace inequality**: for positive-semidefinite $S \in \mathbb{R}^{q \times q}$,
$\tau \ne 0$, and $\mathrm{tr}(S) \le v$,
$\log \det(I_q + \tau^{-2} S) \le q \log(1 + v / (q \tau^2))$. -/
theorem log_det_one_add_smul_le_card_mul_log
    {q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ} (hS : S.PosSemidef)
    {τ v : ℝ} (hτ : τ ≠ 0) (hv : S.trace ≤ v) :
    Real.log (1 + τ⁻¹ ^ 2 • S).det ≤ (q : ℝ) * Real.log (1 + v / ((q : ℝ) * τ ^ 2)) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  let A : Matrix (Fin q) (Fin q) ℝ := 1 + τ⁻¹ ^ 2 • S
  have hA_pd : A.PosDef := posDef_one_add_inv_sq_smul_of_posSemidef hS τ
  have hdet_le : A.det ≤ (A.trace / Fintype.card (Fin q)) ^ Fintype.card (Fin q) :=
    hA_pd.posSemidef.det_le_trace_div_card_pow
  rw [Fintype.card_fin] at hdet_le
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hτ_pos : 0 < τ ^ 2 := sq_pos_of_ne_zero hτ
  have hS_tr_nonneg : 0 ≤ S.trace :=
    Finset.sum_nonneg fun i _ ↦ hS.diag_nonneg
  have hA_tr : A.trace = (q : ℝ) + τ⁻¹ ^ 2 * S.trace := by
    dsimp [A]
    rw [Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul, smul_eq_mul]
  have htr_div_le : A.trace / (q : ℝ) ≤ 1 + v / ((q : ℝ) * τ ^ 2) := by
    rw [hA_tr, add_div, div_self hq_pos.ne']
    have hmul : τ⁻¹ ^ 2 * S.trace ≤ τ⁻¹ ^ 2 * v :=
      mul_le_mul_of_nonneg_left hv (sq_nonneg _)
    have hdiv : τ⁻¹ ^ 2 * v / (q : ℝ) = v / ((q : ℝ) * τ ^ 2) := by
      rw [inv_pow]
      field_simp [hq_pos.ne', hτ_pos.ne']
    rw [← hdiv]
    gcongr
  have hA_tr_nonneg : 0 ≤ A.trace / (q : ℝ) := by
    rw [hA_tr]
    positivity
  have hpow_le : A.det ≤ (1 + v / ((q : ℝ) * τ ^ 2)) ^ q :=
    hdet_le.trans (pow_le_pow_left₀ hA_tr_nonneg htr_div_le q)
  calc Real.log A.det
      ≤ Real.log ((1 + v / ((q : ℝ) * τ ^ 2)) ^ q) :=
        Real.log_le_log hA_pd.det_pos hpow_le
    _ = (q : ℝ) * Real.log (1 + v / ((q : ℝ) * τ ^ 2)) :=
        Real.log_pow _ _

/-- An almost-everywhere measurable $\mathbb{R}^q$-valued random vector whose coordinates lie
almost everywhere in bounded intervals $[a_j, b_j]$ belongs to $L^2(P)$. -/
theorem memLp_two_of_mem_Icc
    {q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → EuclideanSpace ℝ (Fin q)} (hY : AEMeasurable Y P) {a b : Fin q → ℝ}
    (hbd : ∀ j, ∀ᵐ ω ∂P, Y ω j ∈ Set.Icc (a j) (b j)) :
    MemLp Y 2 P := by
  have hall : ∀ᵐ ω ∂P, ∀ j : Fin q, Y ω j ∈ Set.Icc (a j) (b j) :=
    ae_all_iff.mpr hbd
  let C : ℝ := Real.sqrt (∑ j : Fin q, (max |a j| |b j|) ^ 2)
  refine MemLp.of_bound hY.aestronglyMeasurable C ?_
  filter_upwards [hall] with ω hω
  have hsq : ‖Y ω‖ ^ 2 ≤ ∑ j : Fin q, (max |a j| |b j|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have habs : |Y ω j| ≤ max |a j| |b j| := abs_le_max_abs_abs (hω j).1 (hω j).2
    simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  calc ‖Y ω‖ = Real.sqrt (‖Y ω‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ C := Real.sqrt_le_sqrt hsq

/-- **Popoviciu covariance trace bound**: if each coordinate $Y_j$ of an almost-everywhere
measurable random vector $Y : \Omega \to \mathbb{R}^q$ lies $P$-almost everywhere in $[a_j, b_j]$
with $b_j - a_j \le B_j$, then $\mathrm{tr}\{\mathrm{cov}_P(Y)\} \le \frac{1}{4}\sum_{j=1}^q B_j^2$.
-/
theorem trace_covMatrix_le_of_mem_Icc
    {q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → EuclideanSpace ℝ (Fin q)} (hY : AEMeasurable Y P) {a b B : Fin q → ℝ}
    (hbd : ∀ j, ∀ᵐ ω ∂P, Y ω j ∈ Set.Icc (a j) (b j)) (hB : ∀ j, b j - a j ≤ B j) :
    (TauCeti.covMatrix (P.map Y)).trace ≤ (1 / 4 : ℝ) * ∑ j : Fin q, B j ^ 2 := by
  have hcoord : ∀ j : Fin q,
      TauCeti.covMatrix (P.map Y) j j ≤ (1 / 4 : ℝ) * B j ^ 2 := fun j ↦ by
    have hproj : Measurable (fun z : EuclideanSpace ℝ (Fin q) ↦ z j) := by fun_prop
    have hvar_eq : TauCeti.covMatrix (P.map Y) j j = Var[fun ω ↦ Y ω j; P] := by
      rw [TauCeti.covMatrix_apply, covariance_self hproj.aemeasurable,
        variance_map hproj.aemeasurable hY]
      rfl
    have hpop : Var[fun ω ↦ Y ω j; P] ≤ ((b j - a j) / 2) ^ 2 :=
      variance_le_sq_of_bounded (hbd j) (hproj.comp_aemeasurable hY)
    obtain ⟨ω₀, hω₀⟩ := (hbd j).exists
    have hba_nonneg : 0 ≤ b j - a j := sub_nonneg.mpr (hω₀.1.trans hω₀.2)
    have hsq_le : (b j - a j) ^ 2 ≤ B j ^ 2 := pow_le_pow_left₀ hba_nonneg (hB j) 2
    rw [hvar_eq]
    calc Var[fun ω ↦ Y ω j; P]
        ≤ ((b j - a j) / 2) ^ 2 := hpop
      _ = (1 / 4 : ℝ) * (b j - a j) ^ 2 := by ring
      _ ≤ (1 / 4 : ℝ) * B j ^ 2 := by gcongr
  rw [Matrix.trace]
  calc ∑ j : Fin q, (TauCeti.covMatrix (P.map Y)).diag j
      ≤ ∑ j : Fin q, (1 / 4 : ℝ) * B j ^ 2 := Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = (1 / 4 : ℝ) * ∑ j : Fin q, B j ^ 2 := (Finset.mul_sum _ _ _).symm

end TraceBounds

/-! ### 5. Finite Deterministic Mutual Information Identity -/

section FiniteDeterministic

/-- **Finite deterministic mutual information identity**: for any measurable map
$\varphi : \mathcal{D} \to \mathcal{W}$ into a finite measurable singleton space $\mathcal{W}$,
$I_P(\varphi(D); D) = H_P(\varphi(D))$. -/
theorem mutualInfoRV_comp_eq_shannonEntropyRVReal
    {𝒟 𝒲 Ω : Type*} [MeasurableSpace 𝒟] [MeasurableSpace 𝒲] [Fintype 𝒲]
    [MeasurableSingletonClass 𝒲] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → 𝒟} {φ : 𝒟 → 𝒲} (hD : AEMeasurable D P) (hφ : Measurable φ) :
    mutualInfoRV (φ ∘ D) D P = ENNReal.ofReal (shannonEntropyRVReal (φ ∘ D) P) := by
  classical
  let W : Ω → 𝒲 := φ ∘ D
  have hW : AEMeasurable W P := hφ.comp_aemeasurable hD
  have hWD : AEMeasurable (fun ω ↦ (W ω, D ω)) P := hW.prodMk hD
  let ρ : Measure (𝒲 × 𝒟) := P.map fun ω ↦ (W ω, D ω)
  let μW : Measure 𝒲 := P.map W
  let μD : Measure 𝒟 := P.map D
  have hfst : ρ.fst = μW := Measure.fst_map_prodMk₀ hW hD
  have hsnd : ρ.snd = μD := Measure.snd_map_prodMk₀ hW hD
  have hμW_D : μW = μD.map φ := by
    rw [show μW = P.map (φ ∘ D) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable hD]
  let S_eq : Set (𝒲 × 𝒟) := {p | φ p.2 = p.1}
  have hS_eq_meas : MeasurableSet S_eq := by
    have heq : S_eq = ⋃ w : 𝒲, ({w} ×ˢ (φ ⁻¹' {w})) := by
      ext ⟨w, d⟩
      simp [S_eq, eq_comm]
    rw [heq]
    exact MeasurableSet.iUnion fun w ↦
      (measurableSet_singleton w).prod (hφ (measurableSet_singleton w))
  let g : 𝒲 × 𝒟 → ℝ≥0∞ := fun p ↦
    if φ p.2 = p.1 ∧ μW {p.1} ≠ 0 then (μW {p.1})⁻¹ else 0
  have hg_meas : Measurable g := by
    have hS_ne_meas : MeasurableSet {p : 𝒲 × 𝒟 | μW {p.1} ≠ 0} :=
      (measurable_fst (MeasurableSet.of_discrete (s := {w : 𝒲 | μW {w} ≠ 0})))
    have hval_meas : Measurable fun p : 𝒲 × 𝒟 ↦ (μW {p.1})⁻¹ :=
      (Measurable.of_discrete (f := fun w : 𝒲 ↦ (μW {w})⁻¹)).comp measurable_fst
    exact Measurable.ite (hS_eq_meas.inter hS_ne_meas) hval_meas measurable_const
  have hρ_eq : ρ = (μW.prod μD).withDensity g := by
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    have hLHS : ρ (A ×ˢ B) = μD (B ∩ φ ⁻¹' A) := by
      rw [Measure.map_apply_of_aemeasurable hWD (hA.prod hB),
        Measure.map_apply_of_aemeasurable hD (hB.inter (hφ hA))]
      congr 1
      ext ω
      simp [W, and_comm]
    have hRHS : ((μW.prod μD).withDensity g) (A ×ˢ B) = μD (B ∩ φ ⁻¹' A) := by
      rw [withDensity_apply g (hA.prod hB), setLIntegral_prod _ hg_meas.aemeasurable]
      have hinner : ∀ w : 𝒲,
          ∫⁻ d in B, g (w, d) ∂μD =
            if μW {w} = 0 then 0 else (μW {w})⁻¹ * μD (B ∩ φ ⁻¹' {w}) := fun w ↦ by
        by_cases hw : μW {w} = 0
        · have hg0 : (fun d ↦ g (w, d)) = fun _ ↦ 0 := by
            funext d
            simp [g, hw]
          simp [hw, hg0]
        · have hg_ind : (fun d ↦ g (w, d)) = (φ ⁻¹' {w}).indicator (fun _ ↦ (μW {w})⁻¹) := by
            funext d
            by_cases hφd : φ d = w <;> simp [g, hφd, hw]
          rw [ite_eq_right hw, hg_ind, lintegral_indicator (hφ (measurableSet_singleton w)),
            Measure.restrict_restrict (hφ (measurableSet_singleton w)),
            setLIntegral_const, inter_comm, mul_comm]
      simp_rw [hinner]
      rw [← lintegral_indicator hA, lintegral_fintype]
      have hterm : ∀ w : 𝒲,
          A.indicator (fun w ↦ if μW {w} = 0 then 0 else (μW {w})⁻¹ * μD (B ∩ φ ⁻¹' {w})) w *
            μW {w} =
          if w ∈ A then μD (B ∩ φ ⁻¹' {w}) else 0 := fun w ↦ by
        by_cases hwA : w ∈ A
        · rw [indicator_of_mem hwA]
          by_cases hw : μW {w} = 0
          · have hzero : μD (B ∩ φ ⁻¹' {w}) = 0 := by
              refine le_antisymm ?_ zero_le
              calc μD (B ∩ φ ⁻¹' {w}) ≤ μD (φ ⁻¹' {w}) := measure_mono inter_subset_right
                _ = μW {w} := by rw [hμW_D, Measure.map_apply hφ (measurableSet_singleton w)]
                _ = 0 := hw
            simp [hw, hzero]
          · rw [ite_eq_right hw, ite_eq_left hwA, mul_assoc, mul_comm (μD _), ← mul_assoc,
              ENNReal.inv_mul_cancel hw (measure_ne_top μW _), one_mul]
        · rw [indicator_of_notMem hwA, zero_mul, ite_eq_right hwA]
      simp_rw [hterm]
      rw [← Finset.sum_filter (p := fun w ↦ w ∈ A)]
      have hdisj : (Finset.univ.filter (· ∈ A) : Set 𝒲).PairwiseDisjoint
          fun w ↦ B ∩ φ ⁻¹' {w} := fun w₁ _ w₂ _ hne ↦ by
        refine Set.disjoint_left.2 fun d hd₁ hd₂ ↦ hne ?_
        have h1 : φ d = w₁ := hd₁.2
        have h2 : φ d = w₂ := hd₂.2
        exact h1.symm.trans h2
      rw [← measure_biUnion_finset hdisj fun w _ ↦ hB.inter (hφ (measurableSet_singleton w))]
      congr 1
      ext d
      simp
    rw [hLHS, hRHS]
  have hac : ρ ≪ μW.prod μD := by
    rw [hρ_eq]
    exact withDensity_absolutelyContinuous (μW.prod μD) g
  have hrn : ρ.rnDeriv (μW.prod μD) =ᵐ[ρ] g := by
    refine hac.ae_le ?_
    rw [hρ_eq]
    exact Measure.rnDeriv_withDensity (μW.prod μD) hg_meas
  have hae_supp : ∀ᵐ p ∂ρ, φ p.2 = p.1 ∧ μW {p.1} ≠ 0 := by
    rw [ae_iff]
    have hS_ne_meas : MeasurableSet {p : 𝒲 × 𝒟 | μW {p.1} ≠ 0} :=
      measurable_fst (MeasurableSet.of_discrete (s := {w : 𝒲 | μW {w} ≠ 0}))
    have hpre_meas : MeasurableSet {p : 𝒲 × 𝒟 | ¬ (φ p.2 = p.1 ∧ μW {p.1} ≠ 0)} :=
      (hS_eq_meas.inter hS_ne_meas).compl
    rw [Measure.map_apply_of_aemeasurable hWD hpre_meas]
    have hpre : (fun ω ↦ (W ω, D ω)) ⁻¹' {p | ¬ (φ p.2 = p.1 ∧ μW {p.1} ≠ 0)} =
        W ⁻¹' {w : 𝒲 | μW {w} = 0} := by
      ext ω
      simp [W]
    rw [hpre, ← Measure.map_apply_of_aemeasurable hW MeasurableSet.of_discrete]
    change μW {w : 𝒲 | μW {w} = 0} = 0
    rw [← (Set.toFinite {w : 𝒲 | μW {w} = 0}).coe_toFinset, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    simpa using (Set.toFinite _).mem_toFinset.mp hw
  have hllr_ae : llr ρ (μW.prod μD) =ᵐ[ρ] fun p ↦ -Real.log (μW.real {p.1}) := by
    filter_upwards [hrn, hae_supp] with p hrnp hp
    rw [llr_def]
    dsimp only
    rw [hrnp]
    have hgp : g p = (μW {p.1})⁻¹ := ite_eq_left hp
    have hw_pos : 0 < μW.real {p.1} := ENNReal.toReal_pos hp.2 (measure_ne_top μW _)
    rw [hgp, ENNReal.toReal_inv, ← Measure.real, Real.log_inv]
  have hint_fn : Integrable (fun p : 𝒲 × 𝒟 ↦ -Real.log (μW.real {p.1})) ρ := by
    have h_eq : (fun p : 𝒲 × 𝒟 ↦ -Real.log (μW.real {p.1})) =
        (fun w : 𝒲 ↦ -Real.log (μW.real {w})) ∘ Prod.fst := rfl
    rw [h_eq]
    refine Integrable.comp_measurable (μ := ρ) ?_ measurable_fst
    change Integrable (fun w : 𝒲 ↦ -Real.log (μW.real {w})) ρ.fst
    rw [hfst]
    exact Integrable.of_finite
  have hint_llr : Integrable (llr ρ (μW.prod μD)) ρ :=
    (integrable_congr hllr_ae).mpr hint_fn
  have hint_val : ∫ p, llr ρ (μW.prod μD) p ∂ρ = shannonEntropyRVReal (φ ∘ D) P := by
    rw [integral_congr_ae hllr_ae]
    rw [← integral_map (φ := Prod.fst) (f := fun w : 𝒲 ↦ -Real.log (μW.real {w}))
      measurable_fst.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    change ∫ w, -Real.log (μW.real {w}) ∂ρ.fst = _
    rw [hfst, integral_fintype Integrable.of_finite, shannonEntropyRVReal_def,
      shannonEntropyReal_def]
    change ∑ w : 𝒲, μW.real {w} • (-Real.log (μW.real {w})) = _
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [μW, W, smul_eq_mul, Real.negMulLog]
  rw [mutualInfoRV_def, mutualInfo_def, hfst, hsnd,
    klDiv_of_ac_of_integrable hac hint_llr, hint_val, probReal_univ, probReal_univ,
    add_sub_cancel_right]

end FiniteDeterministic

end Papers.arxiv_2604_26706

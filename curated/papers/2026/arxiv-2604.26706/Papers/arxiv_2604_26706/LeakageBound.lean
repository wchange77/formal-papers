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

public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2604_26706.Basic

import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Total-Variation and Mutual-Information Leakage Bounds and Sharpness

Formalizes the mutual-information bound Eq. (3) (Section 2, lines 127–133, under the countably
generated / countable hypothesis shown necessary in `Papers.arxiv_2604_26706.Basic`), the main
leakage theorem (Section 3, Theorem 1, lines 155–209), the sample-splitting and asymptotic-sequence
corollaries (Section 4, lines 316–340), and the three-point sharpness construction (Section 3 and
Appendix A, Proposition 1, lines 215–258 and 423–479) for Sayantan Banerjee, *A Leakage Bound for
Confidence Sets after Black-Box Selection* (`paper.tex`, `arXiv:2604.26706v1`).

## Main declarations

* Kernel total-variation measurability and Section 2 Eq. (3):
  `Papers.arxiv_2604_26706.measurable_etvDist_kernel`,
  `Papers.arxiv_2604_26706.measurable_probTvDist_kernel`,
  `Papers.arxiv_2604_26706.tvLeakageENNReal_sq_le_half_mutualInfoRV`,
  `Papers.arxiv_2604_26706.tvLeakage_le_sqrt_half_mutualInfoRV`,
  `Papers.arxiv_2604_26706.tvLeakageENNReal_eq_zero_of_indepFun`,
  `Papers.arxiv_2604_26706.tvLeakage_eq_zero_of_indepFun`.
* Theorem 1 (Section 3):
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_le_add_tvLeakageENNReal`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_le_add_tvLeakage_of_aestronglyMeasurable`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_le_add_tvLeakage`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_le_add_tvLeakage_condDistrib`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_ennreal_le_add_sqrt_mutualInfoRV`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_le_add_sqrt_mutualInfoRV`.
* Sample-splitting and asymptotic-sequence corollaries (Section 4, lines 316–340):
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_le_of_indepFun`,
  `Papers.arxiv_2604_26706.iSup_selectedNoncoverageProb_le_of_mutualInfoRV_le`,
  `Papers.arxiv_2604_26706.forall_pos_eventually_iSup_selectedNoncoverageProb_le_add`.
* Sharpness construction and Proposition 1 (Section 3 and Appendix A):
  `Papers.arxiv_2604_26706.sharpnessSelMeasure`, `Papers.arxiv_2604_26706.sharpnessCondKernel`,
  `Papers.arxiv_2604_26706.sharpnessMarginal`, `Papers.arxiv_2604_26706.sharpnessJointMeasure`,
  `Papers.arxiv_2604_26706.sharpnessTarget`, `Papers.arxiv_2604_26706.sharpnessCI`,
  `Papers.arxiv_2604_26706.isMarkovKernel_sharpnessCondKernel`,
  `Papers.arxiv_2604_26706.isProbabilityMeasure_sharpnessMarginal`,
  `Papers.arxiv_2604_26706.isProbabilityMeasure_sharpnessJointMeasure`,
  `Papers.arxiv_2604_26706.hasCondDistrib_sharpnessJointMeasure`,
  `Papers.arxiv_2604_26706.probTvDist_sharpnessCondKernel_zero`,
  `Papers.arxiv_2604_26706.probTvDist_sharpnessCondKernel_one`,
  `Papers.arxiv_2604_26706.hasFixedNoncoverage_sharpness`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_sharpness_eq_add_probTvDist`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_sharpness_eq_add_tvLeakage`,
  `Papers.arxiv_2604_26706.sharpness_noncoverage_attains_tvLeakage`.

## Source correspondence

* Section 2, line 115 and Eq. (3) in `paper.tex`:
  `Papers.arxiv_2604_26706.measurable_etvDist_kernel`,
  `Papers.arxiv_2604_26706.measurable_probTvDist_kernel`,
  `Papers.arxiv_2604_26706.tvLeakageENNReal_sq_le_half_mutualInfoRV`,
  `Papers.arxiv_2604_26706.tvLeakage_le_sqrt_half_mutualInfoRV`,
  `Papers.arxiv_2604_26706.tvLeakageENNReal_eq_zero_of_indepFun`,
  `Papers.arxiv_2604_26706.tvLeakage_eq_zero_of_indepFun`.
* Theorem 1 (Section 3, lines 155–209) in `paper.tex`:
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_le_add_tvLeakageENNReal`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_le_add_tvLeakage_of_aestronglyMeasurable`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_le_add_tvLeakage`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_le_add_tvLeakage_condDistrib`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_ennreal_le_add_sqrt_mutualInfoRV`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_le_add_sqrt_mutualInfoRV`.
* Sample splitting and uniform sequence bound (Section 4, lines 316–340) in `paper.tex`:
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_le_of_indepFun`,
  `Papers.arxiv_2604_26706.iSup_selectedNoncoverageProb_le_of_mutualInfoRV_le`,
  `Papers.arxiv_2604_26706.forall_pos_eventually_iSup_selectedNoncoverageProb_le_add`.
* Proposition 1 (Section 3 and Appendix A, lines 215–258 and 423–479) in `paper.tex`:
  `Papers.arxiv_2604_26706.sharpnessSelMeasure`, `Papers.arxiv_2604_26706.sharpnessCondKernel`,
  `Papers.arxiv_2604_26706.sharpnessMarginal`, `Papers.arxiv_2604_26706.sharpnessJointMeasure`,
  `Papers.arxiv_2604_26706.sharpnessTarget`, `Papers.arxiv_2604_26706.sharpnessCI`,
  `Papers.arxiv_2604_26706.probTvDist_sharpnessCondKernel_zero`,
  `Papers.arxiv_2604_26706.probTvDist_sharpnessCondKernel_one`,
  `Papers.arxiv_2604_26706.hasFixedNoncoverage_sharpness`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_sharpness_eq_add_probTvDist`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_sharpness_eq_add_tvLeakage`,
  `Papers.arxiv_2604_26706.sharpness_noncoverage_attains_tvLeakage`.

## Formalization notes

* The mutual-information leakage inequality of Eq. (3) in Section 2 requires countably generated
  $\mathcal{D}$ or countable $\mathcal{S}$ (`MeasurableSpace.CountableOrCountablyGenerated 𝒮 𝒟`);
  see `Papers.arxiv_2604_26706.Basic` for the counterexample without this assumption. In Section 3,
  the second inequality of Theorem 1 (`selectedNoncoverageProb_ennreal_le_add_sqrt_mutualInfoRV`,
  `selectedNoncoverageProb_le_add_sqrt_mutualInfoRV`) holds on arbitrary measurable spaces by
  applying Pinsker's inequality directly to the joint law against the product of its marginals.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2604_26706

/-! ### Kernel total-variation measurability and conditional Pinsker -/

section KernelTVMeasurability

/-- For finite kernels `κ, η` into a countably generated target (or from a countable source),
the extended total-variation distance `s ↦ etvDist (κ s) (η s)` is measurable. -/
@[fun_prop]
theorem measurable_etvDist_kernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    Measurable fun s ↦ etvDist (κ s) (η s) := by
  have heq : (fun s ↦ etvDist (κ s) (η s)) = fun s ↦
      (∫⁻ x, ENNReal.ofReal |1 - (Kernel.rnDeriv κ η s x).toReal| ∂(η s)) +
        Kernel.singularPart κ η s Set.univ := by
    funext s
    rw [etvDist_eq_lintegral_eNorm_rnDeriv_add_singularPart,
      Kernel.singularPart_eq_singularPart_measure]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := s)] with x hx
    rw [hx, Real.eNorm_eq_ofReal_abs]
  rw [heq]
  have hmeas_integrand :
      Measurable (Function.uncurry fun s x ↦
        ENNReal.ofReal |1 - (Kernel.rnDeriv κ η s x).toReal|) :=
    (continuous_abs.measurable.comp
      (measurable_const.sub (Kernel.measurable_rnDeriv κ η).ennreal_toReal)).ennreal_ofReal
  exact (Measurable.lintegral_kernel_prod_right hmeas_integrand).add
    (Kernel.measurable_coe (Kernel.singularPart κ η) .univ)

/-- For finite kernels `κ, η` into a countably generated target (or from a countable source),
the normalized total-variation distance `s ↦ probTvDist (κ s) (η s)` is measurable. -/
@[fun_prop]
theorem measurable_probTvDist_kernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    Measurable fun s ↦ probTvDist (κ s) (η s) := by
  have heq : (fun s ↦ probTvDist (κ s) (η s)) =
      fun s ↦ (1 / 2 : ℝ) * (etvDist (κ s) (η s)).toReal := by
    funext s
    rw [probTvDist_def, tvDist]
  rw [heq]
  exact measurable_const.mul (measurable_etvDist_kernel κ η).ennreal_toReal

end KernelTVMeasurability

section ConditionalPinsker

private lemma ofReal_probTvDist_eq_etvDist_div_two {β : Type*} [MeasurableSpace β]
    (μ ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ENNReal.ofReal (probTvDist μ ν) = etvDist μ ν / 2 := by
  rw [probTvDist_def, ENNReal.ofReal_mul (by norm_num), ofReal_tvDist, one_div,
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, mul_comm, div_eq_mul_inv]

private lemma isProbabilityMeasure_map_ae {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → α} (hf : AEMeasurable f P) :
    IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf .univ, Set.preimage_univ, measure_univ]⟩

private lemma isProbabilityMeasure_map_of_hasCondDistrib {𝒮 𝒟 Ω : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒟] [MeasurableSpace Ω]
    {K : Kernel 𝒮 𝒟} {Sstar : Ω → 𝒮} {D : Ω → 𝒟} {P : Measure Ω}
    [IsProbabilityMeasure P] (hK : HasCondDistrib D Sstar K P) :
    IsProbabilityMeasure (P.map Sstar) ∧ IsProbabilityMeasure (P.map D) :=
  ⟨isProbabilityMeasure_map_ae hK.aemeasurable_fst,
    isProbabilityMeasure_map_ae hK.aemeasurable_snd⟩

/-- **Conditional Pinsker inequality (extended-real squared form)**: under
`CountableOrCountablyGenerated 𝒮 𝒟`, for any regular conditional distribution
`HasCondDistrib D Sstar K P`, the squared extended total-variation leakage is at most half the
mutual information `mutualInfoRV Sstar D P / 2`. -/
theorem tvLeakageENNReal_sq_le_half_mutualInfoRV
    {𝒮 𝒟 Ω : Type*} [MeasurableSpace 𝒮] [MeasurableSpace 𝒟] [MeasurableSpace Ω]
    [MeasurableSpace.CountableOrCountablyGenerated 𝒮 𝒟]
    {K : Kernel 𝒮 𝒟} {Sstar : Ω → 𝒮} {D : Ω → 𝒟} {P : Measure Ω}
    [IsProbabilityMeasure P] [IsMarkovKernel K] (hK : HasCondDistrib D Sstar K P) :
    tvLeakageENNReal K Sstar D P ^ 2 ≤ mutualInfoRV Sstar D P / 2 := by
  have ⟨hPS, hPD⟩ := isProbabilityMeasure_map_of_hasCondDistrib hK
  have hmi : mutualInfoRV Sstar D P = ∫⁻ s, klDiv (K s) (P.map D) ∂(P.map Sstar) := by
    rw [mutualInfoRV_def, mutualInfo_def, Measure.fst_map_prodMk₀ hK.aemeasurable_fst
      hK.aemeasurable_snd, Measure.snd_map_prodMk₀ hK.aemeasurable_fst hK.aemeasurable_snd,
      hK.map_eq, ← Measure.compProd_const]
    exact TauCeti.klDiv_compProd_right
  have hjensen :
      (∫⁻ s, ENNReal.ofReal (probTvDist (K s) (P.map D)) ∂(P.map Sstar)) ^ 2 ≤
        ∫⁻ s, ENNReal.ofReal (probTvDist (K s) (P.map D)) ^ 2 ∂(P.map Sstar) := by
    have h := TauCeti.rpow_lintegral_le_measure_univ_rpow_mul (μ := P.map Sstar)
      (u := fun s ↦ ENNReal.ofReal (probTvDist (K s) (P.map D))) (r := 2) one_le_two
    simp only [ENNReal.rpow_two, measure_univ, show (2 : ℝ) - 1 = 1 by norm_num,
      ENNReal.one_rpow, one_mul] at h
    exact h
  have hpt : ∀ s : 𝒮, ENNReal.ofReal (probTvDist (K s) (P.map D)) ^ 2 ≤
      klDiv (K s) (P.map D) / 2 := by
    intro s
    rw [ofReal_probTvDist_eq_etvDist_div_two]
    have hpin : etvDist (K s) (P.map D) ^ 2 ≤ 2 * klDiv (K s) (P.map D) :=
      TauCeti.etvDist_sq_le_two_mul_klDiv
    calc (etvDist (K s) (P.map D) / 2) ^ 2
        = etvDist (K s) (P.map D) ^ 2 / 4 := by
          rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow,
            show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num, ← div_eq_mul_inv]
      _ ≤ (2 * klDiv (K s) (P.map D)) / 4 := by gcongr
      _ = klDiv (K s) (P.map D) / 2 := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm (2 : ℝ≥0∞), mul_assoc]
          congr 1
          rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
            ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
            ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [tvLeakageENNReal_def]
  calc (∫⁻ s, ENNReal.ofReal (probTvDist (K s) (P.map D)) ∂(P.map Sstar)) ^ 2
      ≤ ∫⁻ s, ENNReal.ofReal (probTvDist (K s) (P.map D)) ^ 2 ∂(P.map Sstar) := hjensen
    _ ≤ ∫⁻ s, klDiv (K s) (P.map D) / 2 ∂(P.map Sstar) := lintegral_mono hpt
    _ = (∫⁻ s, klDiv (K s) (P.map D) ∂(P.map Sstar)) / 2 := by
          simp_rw [div_eq_mul_inv]
          exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr two_ne_zero)
    _ = mutualInfoRV Sstar D P / 2 := by rw [hmi]

/-- **Conditional Pinsker inequality (real-valued form)**: under
`CountableOrCountablyGenerated 𝒮 𝒟` and finite mutual information `mutualInfoRV Sstar D P ≠ ∞`,
`tvLeakage K Sstar D P ≤ Real.sqrt ((mutualInfoRV Sstar D P).toReal / 2)`. -/
theorem tvLeakage_le_sqrt_half_mutualInfoRV
    {𝒮 𝒟 Ω : Type*} [MeasurableSpace 𝒮] [MeasurableSpace 𝒟] [MeasurableSpace Ω]
    [MeasurableSpace.CountableOrCountablyGenerated 𝒮 𝒟]
    {K : Kernel 𝒮 𝒟} {Sstar : Ω → 𝒮} {D : Ω → 𝒟} {P : Measure Ω}
    [IsProbabilityMeasure P] [IsMarkovKernel K] (hK : HasCondDistrib D Sstar K P)
    (hfin : mutualInfoRV Sstar D P ≠ ∞) :
    tvLeakage K Sstar D P ≤ Real.sqrt ((mutualInfoRV Sstar D P).toReal / 2) := by
  have hPD : IsProbabilityMeasure (P.map D) := isProbabilityMeasure_map_ae hK.aemeasurable_snd
  have hmeas_tv : Measurable fun s ↦ probTvDist (K s) (P.map D) :=
    measurable_probTvDist_kernel K (Kernel.const 𝒮 (P.map D))
  have hsq : tvLeakage K Sstar D P ^ 2 ≤ (mutualInfoRV Sstar D P).toReal / 2 := by
    have h := ENNReal.toReal_mono (ENNReal.div_ne_top hfin two_ne_zero)
      (tvLeakageENNReal_sq_le_half_mutualInfoRV hK)
    rw [ENNReal.toReal_pow, toReal_tvLeakageENNReal K Sstar D P hmeas_tv.aestronglyMeasurable,
      ENNReal.toReal_div, ENNReal.toReal_ofNat] at h
    exact h
  calc tvLeakage K Sstar D P
      = Real.sqrt (tvLeakage K Sstar D P ^ 2) :=
        (Real.sqrt_sq (tvLeakage_nonneg K Sstar D P)).symm
    _ ≤ Real.sqrt ((mutualInfoRV Sstar D P).toReal / 2) := Real.sqrt_le_sqrt hsq

/-- Extended total-variation leakage vanishes when $S^\star$ and $D$ are independent under $P$
(requiring `CountableOrCountablyGenerated 𝒮 𝒟` for arbitrary regular conditional kernels). -/
theorem tvLeakageENNReal_eq_zero_of_indepFun
    {𝒮 𝒟 Ω : Type*} [MeasurableSpace 𝒮] [MeasurableSpace 𝒟] [MeasurableSpace Ω]
    [MeasurableSpace.CountableOrCountablyGenerated 𝒮 𝒟]
    {K : Kernel 𝒮 𝒟} {Sstar : Ω → 𝒮} {D : Ω → 𝒟} {P : Measure Ω}
    [IsProbabilityMeasure P] [IsMarkovKernel K] (hK : HasCondDistrib D Sstar K P)
    (hind : Sstar ⟂ᵢ[P] D) :
    tvLeakageENNReal K Sstar D P = 0 := by
  have hmi : mutualInfoRV Sstar D P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun hK.aemeasurable_fst hK.aemeasurable_snd).mpr hind
  have hsq : tvLeakageENNReal K Sstar D P ^ 2 ≤ 0 := by
    simpa [hmi] using tvLeakageENNReal_sq_le_half_mutualInfoRV hK
  exact sq_eq_zero_iff.mp (le_antisymm hsq zero_le)

/-- Real-valued total-variation leakage vanishes when $S^\star$ and $D$ are independent under $P$
(requiring `CountableOrCountablyGenerated 𝒮 𝒟` for arbitrary regular conditional kernels). -/
theorem tvLeakage_eq_zero_of_indepFun
    {𝒮 𝒟 Ω : Type*} [MeasurableSpace 𝒮] [MeasurableSpace 𝒟] [MeasurableSpace Ω]
    [MeasurableSpace.CountableOrCountablyGenerated 𝒮 𝒟]
    {K : Kernel 𝒮 𝒟} {Sstar : Ω → 𝒮} {D : Ω → 𝒟} {P : Measure Ω}
    [IsProbabilityMeasure P] [IsMarkovKernel K] (hK : HasCondDistrib D Sstar K P)
    (hind : Sstar ⟂ᵢ[P] D) :
    tvLeakage K Sstar D P = 0 := by
  have hmi : mutualInfoRV Sstar D P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun hK.aemeasurable_fst hK.aemeasurable_snd).mpr hind
  have hle := tvLeakage_le_sqrt_half_mutualInfoRV hK (by simp [hmi])
  rw [hmi, ENNReal.toReal_zero, zero_div, Real.sqrt_zero] at hle
  exact le_antisymm hle (tvLeakage_nonneg K Sstar D P)

end ConditionalPinsker

/-! ### Theorem 1: Main selected-target leakage bounds -/

section MainTheorem

private lemma nonneg_alpha_of_hasFixedNoncoverage {𝒮 𝒟 Θ Ω : Type*} [MeasurableSpace Ω]
    {θ : 𝒮 → Θ} {C : 𝒮 → 𝒟 → Set Θ} {Sstar : Ω → 𝒮} {D : Ω → 𝒟} {P : Measure Ω}
    {α : ℝ} [IsProbabilityMeasure P] (hcov : HasFixedNoncoverage θ C D P α) :
    0 ≤ α := by
  have hne : (Set.univ : Set Ω).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    have huniv : P Set.univ = 1 := measure_univ
    simp [h] at huniv
  obtain ⟨ω₀, -⟩ := hne
  exact measureReal_nonneg.trans (hasFixedNoncoverage_iff.mp hcov (Sstar ω₀))

/-- **Selected-target total-variation leakage bound (`ℝ≥0∞` form)**: on arbitrary measurable
spaces, for any regular conditional distribution `HasCondDistrib D Sstar K P`,
`ENNReal.ofReal (selectedNoncoverageProb θ C Sstar D P)` is at most
`ENNReal.ofReal α + tvLeakageENNReal K Sstar D P`. -/
theorem selectedNoncoverageProb_le_add_tvLeakageENNReal
    {𝒮 𝒟 Θ Ω : Type*} [MeasurableSpace 𝒮] [MeasurableSpace 𝒟] [MeasurableSpace Ω]
    {θ : 𝒮 → Θ} {C : 𝒮 → 𝒟 → Set Θ} {Sstar : Ω → 𝒮} {D : Ω → 𝒟}
    {K : Kernel 𝒮 𝒟} {P : Measure Ω} {α : ℝ}
    [IsProbabilityMeasure P] [IsMarkovKernel K]
    (hK : HasCondDistrib D Sstar K P)
    (hm : MeasurableSet (noncoverageProdSet θ C))
    (hcov : HasFixedNoncoverage θ C D P α) :
    ENNReal.ofReal (selectedNoncoverageProb θ C Sstar D P) ≤
      ENNReal.ofReal α + tvLeakageENNReal K Sstar D P := by
  have ⟨hPS, hPD⟩ := isProbabilityMeasure_map_of_hasCondDistrib hK
  have hα : 0 ≤ α := nonneg_alpha_of_hasFixedNoncoverage (Sstar := Sstar) hcov
  have hpt : ∀ s : 𝒮,
      K s {d | θ s ∉ C s d} ≤ ENNReal.ofReal α + ENNReal.ofReal (probTvDist (K s) (P.map D)) := by
    intro s
    have hEs : MeasurableSet {d | θ s ∉ C s d} := by
      simpa [preimage_mk_noncoverageProdSet] using hm.preimage measurable_prodMk_left
    have htv := abs_measureReal_sub_le_probTvDist (K s) (P.map D) hEs
    have hdiff : (K s).real {d | θ s ∉ C s d} - (P.map D).real {d | θ s ∉ C s d} ≤
        probTvDist (K s) (P.map D) :=
      (le_abs_self _).trans htv
    have hmap : (P.map D).real {d | θ s ∉ C s d} ≤ α :=
      hcov.measureReal_map_le hK.aemeasurable_snd hEs
    have hle : (K s).real {d | θ s ∉ C s d} ≤ α + probTvDist (K s) (P.map D) := by linarith
    calc K s {d | θ s ∉ C s d}
        = ENNReal.ofReal ((K s).real {d | θ s ∉ C s d}) :=
          (ofReal_measureReal (measure_ne_top (K s) _)).symm
      _ ≤ ENNReal.ofReal (α + probTvDist (K s) (P.map D)) := ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal α + ENNReal.ofReal (probTvDist (K s) (P.map D)) :=
          ENNReal.ofReal_add hα (probTvDist_nonneg _ _)
  rw [selectedNoncoverageProb_eq_lintegral_condDistrib hK hm, tvLeakageENNReal_def]
  calc ∫⁻ s, K s {d | θ s ∉ C s d} ∂(P.map Sstar)
      ≤ ∫⁻ s, (ENNReal.ofReal α + ENNReal.ofReal (probTvDist (K s) (P.map D)))
          ∂(P.map Sstar) := lintegral_mono hpt
    _ = ∫⁻ _, ENNReal.ofReal α ∂(P.map Sstar) +
          ∫⁻ s, ENNReal.ofReal (probTvDist (K s) (P.map D)) ∂(P.map Sstar) :=
        lintegral_add_left measurable_const _
    _ = ENNReal.ofReal α +
          ∫⁻ s, ENNReal.ofReal (probTvDist (K s) (P.map D)) ∂(P.map Sstar) := by
        simp [lintegral_const, measure_univ]

/-- **Selected-target total-variation leakage bound (`ℝ` form with explicit a.e. measurability)**:
on arbitrary measurable spaces, if `s ↦ probTvDist (K s) (P.map D)` is `P.map Sstar`-a.e.
strongly measurable, then `selectedNoncoverageProb θ C Sstar D P ≤ α + tvLeakage K Sstar D P`. -/
theorem selectedNoncoverageProb_le_add_tvLeakage_of_aestronglyMeasurable
    {𝒮 𝒟 Θ Ω : Type*} [MeasurableSpace 𝒮] [MeasurableSpace 𝒟] [MeasurableSpace Ω]
    {θ : 𝒮 → Θ} {C : 𝒮 → 𝒟 → Set Θ} {Sstar : Ω → 𝒮} {D : Ω → 𝒟}
    {K : Kernel 𝒮 𝒟} {P : Measure Ω} {α : ℝ}
    [IsProbabilityMeasure P] [IsMarkovKernel K]
    (hK : HasCondDistrib D Sstar K P)
    (hm : MeasurableSet (noncoverageProdSet θ C))
    (hcov : HasFixedNoncoverage θ C D P α)
    (hm_tv : AEStronglyMeasurable (fun s ↦ probTvDist (K s) (P.map D)) (P.map Sstar)) :
    selectedNoncoverageProb θ C Sstar D P ≤ α + tvLeakage K Sstar D P := by
  have hα : 0 ≤ α := nonneg_alpha_of_hasFixedNoncoverage (Sstar := Sstar) hcov
  have h := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, tvLeakageENNReal_ne_top K Sstar D P⟩)
    (selectedNoncoverageProb_le_add_tvLeakageENNReal hK hm hcov)
  rw [ENNReal.toReal_ofReal (selectedNoncoverageProb_nonneg θ C Sstar D P),
    ENNReal.toReal_add ENNReal.ofReal_ne_top (tvLeakageENNReal_ne_top K Sstar D P),
    ENNReal.toReal_ofReal hα, toReal_tvLeakageENNReal K Sstar D P hm_tv] at h
  exact h

/-- **Selected-target total-variation leakage bound (`ℝ` form)**: under
`CountableOrCountablyGenerated 𝒮 𝒟`, selected-target noncoverage is bounded by
`α + tvLeakage K Sstar D P`. -/
theorem selectedNoncoverageProb_le_add_tvLeakage
    {𝒮 𝒟 Θ Ω : Type*} [MeasurableSpace 𝒮] [MeasurableSpace 𝒟] [MeasurableSpace Ω]
    [MeasurableSpace.CountableOrCountablyGenerated 𝒮 𝒟]
    {θ : 𝒮 → Θ} {C : 𝒮 → 𝒟 → Set Θ} {Sstar : Ω → 𝒮} {D : Ω → 𝒟}
    {K : Kernel 𝒮 𝒟} {P : Measure Ω} {α : ℝ}
    [IsProbabilityMeasure P] [IsMarkovKernel K]
    (hK : HasCondDistrib D Sstar K P)
    (hm : MeasurableSet (noncoverageProdSet θ C))
    (hcov : HasFixedNoncoverage θ C D P α) :
    selectedNoncoverageProb θ C Sstar D P ≤ α + tvLeakage K Sstar D P := by
  have hPD : IsProbabilityMeasure (P.map D) := isProbabilityMeasure_map_ae hK.aemeasurable_snd
  exact selectedNoncoverageProb_le_add_tvLeakage_of_aestronglyMeasurable hK hm hcov
    (measurable_probTvDist_kernel K (Kernel.const 𝒮 (P.map D))).aestronglyMeasurable

/-- **Selected-target total-variation leakage bound (canonical `condDistrib` form)**: when `𝒟` is a
nonempty standard Borel space, `selectedNoncoverageProb` is bounded by `α` plus the total-variation
leakage of `ProbabilityTheory.condDistrib D Sstar P`. -/
theorem selectedNoncoverageProb_le_add_tvLeakage_condDistrib
    {𝒮 𝒟 Θ Ω : Type*} [MeasurableSpace 𝒮] [MeasurableSpace 𝒟] [MeasurableSpace Ω]
    [StandardBorelSpace 𝒟] [Nonempty 𝒟]
    {θ : 𝒮 → Θ} {C : 𝒮 → 𝒟 → Set Θ} {Sstar : Ω → 𝒮} {D : Ω → 𝒟}
    {P : Measure Ω} {α : ℝ} [IsProbabilityMeasure P]
    (hS : AEMeasurable Sstar P) (hD : AEMeasurable D P)
    (hm : MeasurableSet (noncoverageProdSet θ C))
    (hcov : HasFixedNoncoverage θ C D P α) :
    selectedNoncoverageProb θ C Sstar D P ≤
      α + tvLeakage (condDistrib D Sstar P) Sstar D P := by
  have hK : HasCondDistrib D Sstar (condDistrib D Sstar P) P :=
    ⟨hS.prodMk hD, (compProd_map_condDistrib hS hD).symm⟩
  exact selectedNoncoverageProb_le_add_tvLeakage hK hm hcov

/-- **Selected-target mutual-information leakage bound (`ℝ` form)**: on arbitrary measurable spaces,
without requiring `StandardBorelSpace` or `CountableOrCountablyGenerated`, when
`mutualInfoRV Sstar D P ≠ ∞`,
`selectedNoncoverageProb θ C Sstar D P ≤ α + Real.sqrt ((mutualInfoRV Sstar D P).toReal / 2)`. -/
theorem selectedNoncoverageProb_le_add_sqrt_mutualInfoRV
    {𝒮 𝒟 Θ Ω : Type*} [MeasurableSpace 𝒮] [MeasurableSpace 𝒟] [MeasurableSpace Ω]
    {θ : 𝒮 → Θ} {C : 𝒮 → 𝒟 → Set Θ} {Sstar : Ω → 𝒮} {D : Ω → 𝒟}
    {P : Measure Ω} {α : ℝ} [IsProbabilityMeasure P]
    (hS : AEMeasurable Sstar P) (hD : AEMeasurable D P)
    (hm : MeasurableSet (noncoverageProdSet θ C))
    (hcov : HasFixedNoncoverage θ C D P α)
    (hfin : mutualInfoRV Sstar D P ≠ ∞) :
    selectedNoncoverageProb θ C Sstar D P ≤
      α + Real.sqrt ((mutualInfoRV Sstar D P).toReal / 2) := by
  have hPS : IsProbabilityMeasure (P.map Sstar) := isProbabilityMeasure_map_ae hS
  have hPD : IsProbabilityMeasure (P.map D) := isProbabilityMeasure_map_ae hD
  have hPSD : IsProbabilityMeasure (P.map fun ω ↦ (Sstar ω, D ω)) :=
    isProbabilityMeasure_map_ae (hS.prodMk hD)
  have hα : 0 ≤ α := nonneg_alpha_of_hasFixedNoncoverage (Sstar := Sstar) hcov
  let ρ : Measure (𝒮 × 𝒟) := P.map fun ω ↦ (Sstar ω, D ω)
  let π : Measure (𝒮 × 𝒟) := (P.map Sstar).prod (P.map D)
  have hpi_eq : π = ρ.fst.prod ρ.snd := by
    simp only [ρ, π, Measure.fst_map_prodMk₀ hS hD, Measure.snd_map_prodMk₀ hS hD]
  have hkl_eq : klDiv ρ π = mutualInfoRV Sstar D P := by
    rw [mutualInfoRV_def, mutualInfo_def, ← hpi_eq]
  have hsel_eq : selectedNoncoverageProb θ C Sstar D P = ρ.real (noncoverageProdSet θ C) := by
    rw [selectedNoncoverageProb_def, noncoverageEvent_eq_preimage, measureReal_def,
      ← Measure.map_apply_of_aemeasurable (hS.prodMk hD) hm]
    rfl
  have hpi_le : π.real (noncoverageProdSet θ C) ≤ α := by
    have hle_enn : π (noncoverageProdSet θ C) ≤ ENNReal.ofReal α := by
      rw [Measure.prod_apply hm]
      calc ∫⁻ s, (P.map D) (Prod.mk s ⁻¹' noncoverageProdSet θ C) ∂(P.map Sstar)
          ≤ ∫⁻ _, ENNReal.ofReal α ∂(P.map Sstar) := by
            refine lintegral_mono fun s ↦ ?_
            have hEs : MeasurableSet {d | θ s ∉ C s d} := by
              simpa [preimage_mk_noncoverageProdSet] using hm.preimage measurable_prodMk_left
            rw [preimage_mk_noncoverageProdSet, ← ofReal_measureReal (measure_ne_top (P.map D) _)]
            exact ENNReal.ofReal_le_ofReal (hcov.measureReal_map_le hD hEs)
        _ = ENNReal.ofReal α := by simp [lintegral_const, measure_univ]
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    rwa [ENNReal.toReal_ofReal hα] at hreal
  have htv_diff : ρ.real (noncoverageProdSet θ C) - π.real (noncoverageProdSet θ C) ≤
      probTvDist ρ π :=
    (le_abs_self _).trans (abs_measureReal_sub_le_probTvDist ρ π hm)
  have hpin : probTvDist ρ π ≤ Real.sqrt ((mutualInfoRV Sstar D P).toReal / 2) := by
    rw [← hkl_eq]
    exact probTvDist_le_sqrt_half_klDiv (hkl_eq.symm ▸ hfin)
  rw [hsel_eq]
  linarith

/-- **Selected-target mutual-information leakage bound (`ℝ≥0∞` form)**: holds on arbitrary
measurable spaces without `CountableOrCountablyGenerated` or finiteness of mutual information. -/
theorem selectedNoncoverageProb_ennreal_le_add_sqrt_mutualInfoRV
    {𝒮 𝒟 Θ Ω : Type*} [MeasurableSpace 𝒮] [MeasurableSpace 𝒟] [MeasurableSpace Ω]
    {θ : 𝒮 → Θ} {C : 𝒮 → 𝒟 → Set Θ} {Sstar : Ω → 𝒮} {D : Ω → 𝒟}
    {P : Measure Ω} {α : ℝ} [IsProbabilityMeasure P]
    (hS : AEMeasurable Sstar P) (hD : AEMeasurable D P)
    (hm : MeasurableSet (noncoverageProdSet θ C))
    (hcov : HasFixedNoncoverage θ C D P α) :
    ENNReal.ofReal (selectedNoncoverageProb θ C Sstar D P) ≤
      ENNReal.ofReal α + (mutualInfoRV Sstar D P / 2) ^ (1 / 2 : ℝ) := by
  by_cases hfin : mutualInfoRV Sstar D P = ∞
  · rw [hfin, ENNReal.top_div_of_ne_top (by simp), ENNReal.top_rpow_of_pos (by norm_num),
      add_top]
    exact le_top
  · have hα : 0 ≤ α := nonneg_alpha_of_hasFixedNoncoverage (Sstar := Sstar) hcov
    have hreal := selectedNoncoverageProb_le_add_sqrt_mutualInfoRV hS hD hm hcov hfin
    calc ENNReal.ofReal (selectedNoncoverageProb θ C Sstar D P)
        ≤ ENNReal.ofReal (α + Real.sqrt ((mutualInfoRV Sstar D P).toReal / 2)) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal α + ENNReal.ofReal (Real.sqrt ((mutualInfoRV Sstar D P).toReal / 2)) :=
          ENNReal.ofReal_add hα (Real.sqrt_nonneg _)
      _ = ENNReal.ofReal α + (mutualInfoRV Sstar D P / 2) ^ (1 / 2 : ℝ) := by
          congr 1
          have hdiv_ne : mutualInfoRV Sstar D P / 2 ≠ ∞ := ENNReal.div_ne_top hfin two_ne_zero
          rw [Real.sqrt_eq_rpow,
            ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ← ENNReal.toReal_ofNat 2, ← ENNReal.toReal_div, ENNReal.ofReal_toReal hdiv_ne]

end MainTheorem

/-! ### Sample splitting and asymptotic sequence corollaries -/

section Corollaries

/-- **Sample-splitting bound**: when the selected object $S^\star$ is independent of the
inferential data $D$, selected-target noncoverage is at most the nominal fixed-target level
$\alpha$. -/
theorem selectedNoncoverageProb_le_of_indepFun
    {𝒮 𝒟 Θ Ω : Type*} [MeasurableSpace 𝒮] [MeasurableSpace 𝒟] [MeasurableSpace Ω]
    {θ : 𝒮 → Θ} {C : 𝒮 → 𝒟 → Set Θ} {Sstar : Ω → 𝒮} {D : Ω → 𝒟}
    {P : Measure Ω} {α : ℝ} [IsProbabilityMeasure P]
    (hS : AEMeasurable Sstar P) (hD : AEMeasurable D P)
    (hind : Sstar ⟂ᵢ[P] D)
    (hm : MeasurableSet (noncoverageProdSet θ C))
    (hcov : HasFixedNoncoverage θ C D P α) :
    selectedNoncoverageProb θ C Sstar D P ≤ α := by
  have hmi : mutualInfoRV Sstar D P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun hS hD).mpr hind
  have hle := selectedNoncoverageProb_le_add_sqrt_mutualInfoRV hS hD hm hcov (by simp [hmi])
  simpa [hmi] using hle

/-- **Uniform mutual-information selected-target bound over a model family $\mathcal{P}$**:
if `HasFixedNoncoverage (θ p) C D (P p) α` and `mutualInfoRV Sstar D (P p) ≤ ENNReal.ofReal η`
uniformly in `p : ℳ` (with `0 ≤ η` and `[Nonempty ℳ]`), then
`⨆ p : ℳ, selectedNoncoverageProb (θ p) C Sstar D (P p) ≤ α + Real.sqrt (η / 2)`. -/
theorem iSup_selectedNoncoverageProb_le_of_mutualInfoRV_le
    {ℳ 𝒮 𝒟 Θ Ω : Type*} [Nonempty ℳ]
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒟] [MeasurableSpace Ω]
    {θ : ℳ → 𝒮 → Θ} {C : 𝒮 → 𝒟 → Set Θ} {Sstar : Ω → 𝒮} {D : Ω → 𝒟}
    {P : ℳ → Measure Ω} {α η : ℝ} [∀ p, IsProbabilityMeasure (P p)]
    (hη : 0 ≤ η)
    (hS : ∀ p, AEMeasurable Sstar (P p)) (hD : ∀ p, AEMeasurable D (P p))
    (hm : ∀ p, MeasurableSet (noncoverageProdSet (θ p) C))
    (hcov : ∀ p, HasFixedNoncoverage (θ p) C D (P p) α)
    (hmi : ∀ p, mutualInfoRV Sstar D (P p) ≤ ENNReal.ofReal η) :
    (⨆ p : ℳ, selectedNoncoverageProb (θ p) C Sstar D (P p)) ≤ α + Real.sqrt (η / 2) := by
  refine ciSup_le fun p ↦ ?_
  have hfin : mutualInfoRV Sstar D (P p) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hmi p)
  have hbound := selectedNoncoverageProb_le_add_sqrt_mutualInfoRV (hS p) (hD p) (hm p) (hcov p) hfin
  have hle_real : (mutualInfoRV Sstar D (P p)).toReal ≤ η := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmi p)
    rwa [ENNReal.toReal_ofReal hη] at h
  have hsqrt : Real.sqrt ((mutualInfoRV Sstar D (P p)).toReal / 2) ≤ Real.sqrt (η / 2) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hle_real (by norm_num))
  linarith

/-- **Asymptotic validity under vanishing information**: along a sequence of models where the
uniform fixed-target error excess `r m → 0` and uniform mutual information upper bound `η m → 0`
(`0 ≤ η m`), the supremum over `p : ℳ` of selected-target noncoverage is eventually bounded by
`α + ε` for every `ε > 0`. -/
theorem forall_pos_eventually_iSup_selectedNoncoverageProb_le_add
    {ℳ : Type*} [Nonempty ℳ]
    {Ω 𝒮 𝒟 Θ : ℕ → Type*}
    [∀ m, MeasurableSpace (Ω m)] [∀ m, MeasurableSpace (𝒮 m)] [∀ m, MeasurableSpace (𝒟 m)]
    {θ : ∀ m, ℳ → 𝒮 m → Θ m} {C : ∀ m, 𝒮 m → 𝒟 m → Set (Θ m)}
    {Sstar : ∀ m, Ω m → 𝒮 m} {D : ∀ m, Ω m → 𝒟 m}
    {P : ∀ m, ℳ → Measure (Ω m)} [∀ m p, IsProbabilityMeasure (P m p)]
    {α : ℝ} {r η : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0))
    (hη_nonneg : ∀ m, 0 ≤ η m) (hη : Tendsto η atTop (𝓝 0))
    (hS : ∀ m p, AEMeasurable (Sstar m) (P m p)) (hD : ∀ m p, AEMeasurable (D m) (P m p))
    (hm : ∀ m p, MeasurableSet (noncoverageProdSet (θ m p) (C m)))
    (hcov : ∀ m p, HasFixedNoncoverage (θ m p) (C m) (D m) (P m p) (α + r m))
    (hmi : ∀ m p, mutualInfoRV (Sstar m) (D m) (P m p) ≤ ENNReal.ofReal (η m)) :
    ∀ ε > 0, ∀ᶠ m in atTop,
      (⨆ p : ℳ, selectedNoncoverageProb (θ m p) (C m) (Sstar m) (D m) (P m p)) ≤ α + ε := by
  have hsqrt : Tendsto (fun m ↦ Real.sqrt (η m / 2)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = Real.sqrt (0 / 2) := by simp
    rw [h0]
    exact (Real.continuous_sqrt.tendsto (0 / 2)).comp (hη.div_const 2)
  have htot : Tendsto (fun m ↦ r m + Real.sqrt (η m / 2)) atTop (𝓝 0) := by
    simpa using hr.add hsqrt
  intro ε hε
  filter_upwards [htot.eventually (gt_mem_nhds hε)] with m hm_lt
  have hsup := iSup_selectedNoncoverageProb_le_of_mutualInfoRV_le (hη_nonneg m) (hS m) (hD m)
    (hm m) (hcov m) (hmi m)
  linarith

end Corollaries

/-! ### Proposition 1: Sharpness construction on a three-point sample space -/

section Sharpness

/-- Uniform probability measure on `Fin 2`, assigning mass `2⁻¹` to `0` and `1`. -/
noncomputable def sharpnessSelMeasure : Measure (Fin 2) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1

/-- Definitional unfolding of `sharpnessSelMeasure`. -/
theorem sharpnessSelMeasure_def :
    sharpnessSelMeasure = (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 := rfl

@[simp, grind =]
theorem sharpnessSelMeasure_singleton (j : Fin 2) : sharpnessSelMeasure {j} = (2 : ℝ≥0∞)⁻¹ := by
  fin_cases j <;> simp [sharpnessSelMeasure_def]

/-- `sharpnessSelMeasure` is a probability measure on `Fin 2`. -/
instance instIsProbabilityMeasureSharpnessSelMeasure :
    IsProbabilityMeasure sharpnessSelMeasure where
  measure_univ := by
    have huniv : (Set.univ : Set (Fin 2)) = {0} ∪ {1} := by ext j; fin_cases j <;> simp
    rw [huniv, measure_union (by simp) (measurableSet_singleton 1),
      sharpnessSelMeasure_singleton, sharpnessSelMeasure_singleton, ENNReal.inv_two_add_inv_two]

/-- Conditional law kernel `sharpnessCondKernel α δ : Kernel (Fin 2) (Fin 3)` with weights
`(α + δ, α - δ, 1 - 2α)` at `0` and `(α - δ, α + δ, 1 - 2α)` at `1`. -/
noncomputable def sharpnessCondKernel (α δ : ℝ) : Kernel (Fin 2) (Fin 3) :=
  Kernel.mk
    (fun j ↦ if j = 0 then
        ENNReal.ofReal (α + δ) • Measure.dirac 0 + ENNReal.ofReal (α - δ) • Measure.dirac 1 +
          ENNReal.ofReal (1 - 2 * α) • Measure.dirac 2
      else
        ENNReal.ofReal (α - δ) • Measure.dirac 0 + ENNReal.ofReal (α + δ) • Measure.dirac 1 +
          ENNReal.ofReal (1 - 2 * α) • Measure.dirac 2)
    (measurable_of_finite _)

/-- Definitional unfolding of `sharpnessCondKernel`. -/
theorem sharpnessCondKernel_def (α δ : ℝ) :
    sharpnessCondKernel α δ =
      Kernel.mk
        (fun j ↦ if j = 0 then
            ENNReal.ofReal (α + δ) • Measure.dirac 0 + ENNReal.ofReal (α - δ) • Measure.dirac 1 +
              ENNReal.ofReal (1 - 2 * α) • Measure.dirac 2
          else
            ENNReal.ofReal (α - δ) • Measure.dirac 0 + ENNReal.ofReal (α + δ) • Measure.dirac 1 +
              ENNReal.ofReal (1 - 2 * α) • Measure.dirac 2)
        (measurable_of_finite _) := rfl

/-- Evaluation of `sharpnessCondKernel α δ` at `0`. -/
@[grind =]
theorem sharpnessCondKernel_zero (α δ : ℝ) :
    sharpnessCondKernel α δ 0 =
      ENNReal.ofReal (α + δ) • Measure.dirac 0 + ENNReal.ofReal (α - δ) • Measure.dirac 1 +
        ENNReal.ofReal (1 - 2 * α) • Measure.dirac 2 := by simp [sharpnessCondKernel_def]

/-- Evaluation of `sharpnessCondKernel α δ` at `1`. -/
@[grind =]
theorem sharpnessCondKernel_one (α δ : ℝ) :
    sharpnessCondKernel α δ 1 =
      ENNReal.ofReal (α - δ) • Measure.dirac 0 + ENNReal.ofReal (α + δ) • Measure.dirac 1 +
        ENNReal.ofReal (1 - 2 * α) • Measure.dirac 2 := by simp [sharpnessCondKernel_def]

@[simp, grind =] theorem sharpnessCondKernel_zero_singleton_zero (α δ : ℝ) :
    sharpnessCondKernel α δ 0 {0} = ENNReal.ofReal (α + δ) := by
  simp [sharpnessCondKernel_zero]
@[simp, grind =] theorem sharpnessCondKernel_zero_singleton_one (α δ : ℝ) :
    sharpnessCondKernel α δ 0 {1} = ENNReal.ofReal (α - δ) := by
  simp [sharpnessCondKernel_zero]
@[simp, grind =] theorem sharpnessCondKernel_zero_singleton_two (α δ : ℝ) :
    sharpnessCondKernel α δ 0 {2} = ENNReal.ofReal (1 - 2 * α) := by
  simp [sharpnessCondKernel_zero]
@[simp, grind =] theorem sharpnessCondKernel_one_singleton_zero (α δ : ℝ) :
    sharpnessCondKernel α δ 1 {0} = ENNReal.ofReal (α - δ) := by
  simp [sharpnessCondKernel_one]
@[simp, grind =] theorem sharpnessCondKernel_one_singleton_one (α δ : ℝ) :
    sharpnessCondKernel α δ 1 {1} = ENNReal.ofReal (α + δ) := by
  simp [sharpnessCondKernel_one]
@[simp, grind =] theorem sharpnessCondKernel_one_singleton_two (α δ : ℝ) :
    sharpnessCondKernel α δ 1 {2} = ENNReal.ofReal (1 - 2 * α) := by
  simp [sharpnessCondKernel_one]

/-- `sharpnessCondKernel α δ` is a finite kernel for all real parameters `α, δ`. -/
instance instIsFiniteKernelSharpnessCondKernel (α δ : ℝ) :
    IsFiniteKernel (sharpnessCondKernel α δ) := by
  refine ⟨ENNReal.ofReal (α + δ) + ENNReal.ofReal (α - δ) + ENNReal.ofReal (1 - 2 * α),
    by simp, fun j ↦ ?_⟩
  fin_cases j
  · dsimp
    rw [sharpnessCondKernel_zero, add_apply, add_apply, smul_apply, smul_apply, smul_apply]
    simp_rw [smul_eq_mul, measure_univ, mul_one]
    exact le_rfl
  · dsimp
    rw [sharpnessCondKernel_one, add_apply, add_apply, smul_apply, smul_apply, smul_apply]
    simp_rw [smul_eq_mul, measure_univ, mul_one]
    rw [add_comm (ENNReal.ofReal (α - δ))]

/-- Under `0 ≤ α ≤ 1/2` and `0 ≤ δ ≤ α`, `sharpnessCondKernel α δ` is a Markov kernel. -/
theorem isMarkovKernel_sharpnessCondKernel {α δ : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2)
    (hδ0 : 0 ≤ δ) (hδα : δ ≤ α) :
    IsMarkovKernel (sharpnessCondKernel α δ) := by
  refine ⟨fun j ↦ ⟨?_⟩⟩
  have hsum : ENNReal.ofReal (α + δ) + ENNReal.ofReal (α - δ) + ENNReal.ofReal (1 - 2 * α) = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith),
      ← ENNReal.ofReal_add (by linarith) (by linarith),
      show α + δ + (α - δ) + (1 - 2 * α) = 1 by ring, ENNReal.ofReal_one]
  fin_cases j
  · dsimp
    rw [sharpnessCondKernel_zero, add_apply, add_apply, smul_apply, smul_apply, smul_apply]
    simp_rw [smul_eq_mul, measure_univ, mul_one]
    exact hsum
  · dsimp
    rw [sharpnessCondKernel_one, add_apply, add_apply, smul_apply, smul_apply, smul_apply]
    simp_rw [smul_eq_mul, measure_univ, mul_one]
    rw [add_comm (ENNReal.ofReal (α - δ)), hsum]

/-- Marginal law `sharpnessMarginal α δ : Measure (Fin 3)` obtained by mixing the two
conditional laws with equal weights `1 / 2`. -/
noncomputable def sharpnessMarginal (α δ : ℝ) : Measure (Fin 3) :=
  (2⁻¹ : ℝ≥0∞) • sharpnessCondKernel α δ 0 + (2⁻¹ : ℝ≥0∞) • sharpnessCondKernel α δ 1

/-- Definitional unfolding of `sharpnessMarginal`. -/
theorem sharpnessMarginal_def (α δ : ℝ) :
    sharpnessMarginal α δ =
      (2⁻¹ : ℝ≥0∞) • sharpnessCondKernel α δ 0 + (2⁻¹ : ℝ≥0∞) • sharpnessCondKernel α δ 1 := rfl

/-- `sharpnessMarginal α δ` is a finite measure for all real parameters `α, δ`. -/
instance instIsFiniteMeasureSharpnessMarginal (α δ : ℝ) :
    IsFiniteMeasure (sharpnessMarginal α δ) := by
  refine ⟨?_⟩
  rw [sharpnessMarginal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) (measure_lt_top _ _),
    ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩

/-- Under `0 ≤ α ≤ 1/2` and `0 ≤ δ ≤ α`, `sharpnessMarginal α δ` is a probability measure. -/
theorem isProbabilityMeasure_sharpnessMarginal {α δ : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2)
    (hδ0 : 0 ≤ δ) (hδα : δ ≤ α) :
    IsProbabilityMeasure (sharpnessMarginal α δ) := by
  have hmk := isMarkovKernel_sharpnessCondKernel hα0 hα hδ0 hδα
  refine ⟨?_⟩
  rw [sharpnessMarginal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, ENNReal.inv_two_add_inv_two]

private lemma inv_two_mul_ofReal_add_inv_two_mul_ofReal {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal x + (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal y =
      ENNReal.ofReal ((x + y) / 2) := by
  rw [← mul_add, ← ENNReal.ofReal_add hx hy,
    show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- `sharpnessMarginal α δ` assigns mass `α` to `{0}` when `0 ≤ α` and `0 ≤ δ ≤ α`. -/
theorem sharpnessMarginal_singleton_zero {α δ : ℝ} (hα0 : 0 ≤ α) (hδ0 : 0 ≤ δ) (hδα : δ ≤ α) :
    sharpnessMarginal α δ {0} = ENNReal.ofReal α := by
  rw [sharpnessMarginal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    sharpnessCondKernel_zero_singleton_zero, sharpnessCondKernel_one_singleton_zero,
    inv_two_mul_ofReal_add_inv_two_mul_ofReal (by linarith) (by linarith)]
  congr 1; ring

/-- `sharpnessMarginal α δ` assigns mass `α` to `{1}` when `0 ≤ α` and `0 ≤ δ ≤ α`. -/
theorem sharpnessMarginal_singleton_one {α δ : ℝ} (hα0 : 0 ≤ α) (hδ0 : 0 ≤ δ) (hδα : δ ≤ α) :
    sharpnessMarginal α δ {1} = ENNReal.ofReal α := by
  rw [sharpnessMarginal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    sharpnessCondKernel_zero_singleton_one, sharpnessCondKernel_one_singleton_one,
    inv_two_mul_ofReal_add_inv_two_mul_ofReal (by linarith) (by linarith)]
  congr 1; ring

/-- `sharpnessMarginal α δ` assigns mass `1 - 2 * α` to `{2}` when `α ≤ 1/2`. -/
theorem sharpnessMarginal_singleton_two {α δ : ℝ} (hα : α ≤ 1 / 2) :
    sharpnessMarginal α δ {2} = ENNReal.ofReal (1 - 2 * α) := by
  rw [sharpnessMarginal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    sharpnessCondKernel_zero_singleton_two, sharpnessCondKernel_one_singleton_two,
    inv_two_mul_ofReal_add_inv_two_mul_ofReal (by linarith) (by linarith)]
  congr 1; ring

/-- Real-valued singleton mass `(sharpnessMarginal α δ).real {0} = α`. -/
theorem sharpnessMarginal_real_singleton_zero {α δ : ℝ} (hα0 : 0 ≤ α) (hδ0 : 0 ≤ δ)
    (hδα : δ ≤ α) : (sharpnessMarginal α δ).real {0} = α := by
  rw [measureReal_def, sharpnessMarginal_singleton_zero hα0 hδ0 hδα, ENNReal.toReal_ofReal hα0]

/-- Real-valued singleton mass `(sharpnessMarginal α δ).real {1} = α`. -/
theorem sharpnessMarginal_real_singleton_one {α δ : ℝ} (hα0 : 0 ≤ α) (hδ0 : 0 ≤ δ)
    (hδα : δ ≤ α) : (sharpnessMarginal α δ).real {1} = α := by
  rw [measureReal_def, sharpnessMarginal_singleton_one hα0 hδ0 hδα, ENNReal.toReal_ofReal hα0]

/-- Real-valued singleton mass `(sharpnessMarginal α δ).real {2} = 1 - 2 * α`. -/
theorem sharpnessMarginal_real_singleton_two {α δ : ℝ} (hα : α ≤ 1 / 2) :
    (sharpnessMarginal α δ).real {2} = 1 - 2 * α := by
  rw [measureReal_def, sharpnessMarginal_singleton_two hα, ENNReal.toReal_ofReal (by linarith)]

/-- Joint probability measure `sharpnessJointMeasure α δ : Measure (Fin 2 × Fin 3)` with uniform
first marginal on `Fin 2` and conditional kernel `sharpnessCondKernel α δ`. -/
noncomputable def sharpnessJointMeasure (α δ : ℝ) : Measure (Fin 2 × Fin 3) :=
  sharpnessSelMeasure ⊗ₘ sharpnessCondKernel α δ

/-- Definitional unfolding of `sharpnessJointMeasure`. -/
theorem sharpnessJointMeasure_def (α δ : ℝ) :
    sharpnessJointMeasure α δ = sharpnessSelMeasure ⊗ₘ sharpnessCondKernel α δ := rfl

/-- `sharpnessJointMeasure α δ` is a finite measure for all real parameters `α, δ`. -/
instance instIsFiniteMeasureSharpnessJointMeasure (α δ : ℝ) :
    IsFiniteMeasure (sharpnessJointMeasure α δ) := by
  rw [sharpnessJointMeasure_def]; infer_instance

/-- Under `0 ≤ α ≤ 1/2` and `0 ≤ δ ≤ α`, `sharpnessJointMeasure α δ` is a probability measure. -/
theorem isProbabilityMeasure_sharpnessJointMeasure {α δ : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2)
    (hδ0 : 0 ≤ δ) (hδα : δ ≤ α) : IsProbabilityMeasure (sharpnessJointMeasure α δ) := by
  have hmk := isMarkovKernel_sharpnessCondKernel hα0 hα hδ0 hδα
  rw [sharpnessJointMeasure_def]; infer_instance

private lemma map_fst_sharpnessJointMeasure {α δ : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2)
    (hδ0 : 0 ≤ δ) (hδα : δ ≤ α) :
    (sharpnessJointMeasure α δ).map Prod.fst = sharpnessSelMeasure := by
  have hmk := isMarkovKernel_sharpnessCondKernel hα0 hα hδ0 hδα
  change (sharpnessJointMeasure α δ).fst = sharpnessSelMeasure
  rw [sharpnessJointMeasure_def, Measure.fst_compProd]

/-- The first marginal of `sharpnessJointMeasure α δ` assigns mass `2⁻¹` to each `{j}`. -/
theorem map_fst_sharpnessJointMeasure_singleton {α δ : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2)
    (hδ0 : 0 ≤ δ) (hδα : δ ≤ α) (j : Fin 2) :
    (sharpnessJointMeasure α δ).map Prod.fst {j} = (2 : ℝ≥0∞)⁻¹ := by
  rw [map_fst_sharpnessJointMeasure hα0 hα hδ0 hδα, sharpnessSelMeasure_singleton]

/-- The first marginal of `sharpnessJointMeasure α δ` assigns real mass `1 / 2` to each `{j}`. -/
theorem map_fst_sharpnessJointMeasure_real_singleton {α δ : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2)
    (hδ0 : 0 ≤ δ) (hδα : δ ≤ α) (j : Fin 2) :
    ((sharpnessJointMeasure α δ).map Prod.fst).real {j} = 1 / 2 := by
  rw [measureReal_def, map_fst_sharpnessJointMeasure_singleton hα0 hα hδ0 hδα]; norm_num

/-- The second marginal of `sharpnessJointMeasure α δ` equals `sharpnessMarginal α δ`. -/
@[simp, grind =]
theorem map_snd_sharpnessJointMeasure (α δ : ℝ) :
    (sharpnessJointMeasure α δ).map Prod.snd = sharpnessMarginal α δ := by
  ext s hs
  rw [sharpnessJointMeasure_def, Measure.map_apply measurable_snd hs,
    Measure.compProd_apply (hs.preimage measurable_snd)]
  have hpre : ∀ j : Fin 2, Prod.mk j ⁻¹' (Prod.snd ⁻¹' s) = s := fun _ ↦ rfl
  simp_rw [hpre]
  rw [sharpnessSelMeasure_def, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac, sharpnessMarginal_def,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

/-- `sharpnessCondKernel α δ` is a regular conditional distribution of `Prod.snd` given `Prod.fst`
under `sharpnessJointMeasure α δ`. -/
theorem hasCondDistrib_sharpnessJointMeasure {α δ : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2)
    (hδ0 : 0 ≤ δ) (hδα : δ ≤ α) :
    HasCondDistrib Prod.snd Prod.fst (sharpnessCondKernel α δ) (sharpnessJointMeasure α δ) := by
  refine ⟨(measurable_fst.prodMk measurable_snd).aemeasurable, ?_⟩
  have hid : (fun p : Fin 2 × Fin 3 ↦ (p.1, p.2)) = id := rfl
  rw [hid, Measure.map_id, map_fst_sharpnessJointMeasure hα0 hα hδ0 hδα,
    sharpnessJointMeasure_def]

/-- Exact total-variation distance `probTvDist (sharpnessCondKernel α δ 0) (sharpnessMarginal α δ)`
equals `δ` when `0 ≤ α ≤ 1/2` and `0 ≤ δ ≤ α`. -/
theorem probTvDist_sharpnessCondKernel_zero {α δ : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2)
    (hδ0 : 0 ≤ δ) (hδα : δ ≤ α) :
    probTvDist (sharpnessCondKernel α δ 0) (sharpnessMarginal α δ) = δ := by
  rw [probTvDist_eq_half_sum_abs, Fin.sum_univ_three]
  simp only [measureReal_def, sharpnessCondKernel_zero_singleton_zero,
    sharpnessCondKernel_zero_singleton_one, sharpnessCondKernel_zero_singleton_two,
    sharpnessMarginal_singleton_zero hα0 hδ0 hδα,
    sharpnessMarginal_singleton_one hα0 hδ0 hδα,
    sharpnessMarginal_singleton_two hα, sub_self, abs_zero, add_zero]
  simp_rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ α + δ),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ α - δ), ENNReal.toReal_ofReal hα0]
  have habs1 : |α + δ - α| = δ := by simpa using abs_of_nonneg hδ0
  have habs2 : |α - δ - α| = δ := by
    rw [show α - δ - α = -δ by ring, abs_neg, abs_of_nonneg hδ0]
  rw [habs1, habs2]; ring

/-- Exact total-variation distance `probTvDist (sharpnessCondKernel α δ 1) (sharpnessMarginal α δ)`
equals `δ` when `0 ≤ α ≤ 1/2` and `0 ≤ δ ≤ α`. -/
theorem probTvDist_sharpnessCondKernel_one {α δ : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2)
    (hδ0 : 0 ≤ δ) (hδα : δ ≤ α) :
    probTvDist (sharpnessCondKernel α δ 1) (sharpnessMarginal α δ) = δ := by
  rw [probTvDist_eq_half_sum_abs, Fin.sum_univ_three]
  simp only [measureReal_def, sharpnessCondKernel_one_singleton_zero,
    sharpnessCondKernel_one_singleton_one, sharpnessCondKernel_one_singleton_two,
    sharpnessMarginal_singleton_zero hα0 hδ0 hδα,
    sharpnessMarginal_singleton_one hα0 hδ0 hδα,
    sharpnessMarginal_singleton_two hα, sub_self, abs_zero, add_zero]
  simp_rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ α - δ),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ α + δ), ENNReal.toReal_ofReal hα0]
  have habs1 : |α - δ - α| = δ := by
    rw [show α - δ - α = -δ by ring, abs_neg, abs_of_nonneg hδ0]
  have habs2 : |α + δ - α| = δ := by simpa using abs_of_nonneg hδ0
  rw [habs1, habs2]; ring

/-- Constant target map `sharpnessTarget : Fin 2 → ℝ := 0` for the three-point sharpness
construction. -/
def sharpnessTarget : Fin 2 → ℝ := 0

/-- Definitional unfolding of `sharpnessTarget`. -/
theorem sharpnessTarget_def : sharpnessTarget = (0 : Fin 2 → ℝ) := rfl

@[simp, grind =] theorem sharpnessTarget_apply (j : Fin 2) : sharpnessTarget j = 0 := rfl

/-- Confidence sets `sharpnessCI : Fin 2 → Fin 3 → Set ℝ` for the three-point sharpness
construction: `C₀(0) = ∅, C₀(d ≠ 0) = {0}` and `C₁(1) = ∅, C₁(d ≠ 1) = {0}`. -/
def sharpnessCI (j : Fin 2) (d : Fin 3) : Set ℝ :=
  if d.val = j.val then ∅ else {0}

/-- Definitional unfolding of `sharpnessCI`. -/
theorem sharpnessCI_def (j : Fin 2) (d : Fin 3) :
    sharpnessCI j d = if d.val = j.val then ∅ else {0} := rfl

@[simp, grind =] theorem sharpnessCI_zero_zero : sharpnessCI 0 0 = ∅ := by simp [sharpnessCI_def]
@[simp, grind =] theorem sharpnessCI_zero_one : sharpnessCI 0 1 = {0} := by simp [sharpnessCI_def]
@[simp, grind =] theorem sharpnessCI_zero_two : sharpnessCI 0 2 = {0} := by simp [sharpnessCI_def]
@[simp, grind =] theorem sharpnessCI_one_zero : sharpnessCI 1 0 = {0} := by simp [sharpnessCI_def]
@[simp, grind =] theorem sharpnessCI_one_one : sharpnessCI 1 1 = ∅ := by simp [sharpnessCI_def]
@[simp, grind =] theorem sharpnessCI_one_two : sharpnessCI 1 2 = {0} := by simp [sharpnessCI_def]

private lemma fiber_sharpnessCI_zero :
    {d : Fin 3 | sharpnessTarget 0 ∉ sharpnessCI 0 d} = ({0} : Set (Fin 3)) := by
  ext d; fin_cases d <;> simp

private lemma fiber_sharpnessCI_one :
    {d : Fin 3 | sharpnessTarget 1 ∉ sharpnessCI 1 d} = ({1} : Set (Fin 3)) := by
  ext d; fin_cases d <;> simp

/-- Under `sharpnessJointMeasure α δ`, the fixed-target noncoverage probability for each
`j : Fin 2` equals `α` exactly. -/
theorem sharpnessJointMeasure_real_noncoverage_eq {α δ : ℝ} (hα0 : 0 ≤ α)
    (hδ0 : 0 ≤ δ) (hδα : δ ≤ α) (j : Fin 2) :
    (sharpnessJointMeasure α δ).real {p | sharpnessTarget j ∉ sharpnessCI j p.2} = α := by
  have hpre : {p : Fin 2 × Fin 3 | sharpnessTarget j ∉ sharpnessCI j p.2} =
      Prod.snd ⁻¹' {d : Fin 3 | sharpnessTarget j ∉ sharpnessCI j d} := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply measurable_snd (by measurability),
    map_snd_sharpnessJointMeasure, ← measureReal_def]
  fin_cases j
  · change (sharpnessMarginal α δ).real {d | sharpnessTarget 0 ∉ sharpnessCI 0 d} = α
    rw [fiber_sharpnessCI_zero, sharpnessMarginal_real_singleton_zero hα0 hδ0 hδα]
  · change (sharpnessMarginal α δ).real {d | sharpnessTarget 1 ∉ sharpnessCI 1 d} = α
    rw [fiber_sharpnessCI_one, sharpnessMarginal_real_singleton_one hα0 hδ0 hδα]

/-- `sharpnessTarget` and `sharpnessCI` satisfy `HasFixedNoncoverage` at level `α` under
`sharpnessJointMeasure α δ`. -/
theorem hasFixedNoncoverage_sharpness {α δ : ℝ} (hα0 : 0 ≤ α) (hδ0 : 0 ≤ δ) (hδα : δ ≤ α) :
    HasFixedNoncoverage sharpnessTarget sharpnessCI Prod.snd (sharpnessJointMeasure α δ) α := by
  rw [hasFixedNoncoverage_iff]
  intro j
  exact (sharpnessJointMeasure_real_noncoverage_eq hα0 hδ0 hδα j).le

/-- Exact evaluation of `tvLeakage` for the sharpness construction:
`tvLeakage (sharpnessCondKernel α δ) Prod.fst Prod.snd (sharpnessJointMeasure α δ) = δ`. -/
theorem tvLeakage_sharpness {α δ : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2)
    (hδ0 : 0 ≤ δ) (hδα : δ ≤ α) :
    tvLeakage (sharpnessCondKernel α δ) Prod.fst Prod.snd (sharpnessJointMeasure α δ) = δ := by
  rw [tvLeakage_def, map_snd_sharpnessJointMeasure,
    map_fst_sharpnessJointMeasure hα0 hα hδ0 hδα, integral_fintype Integrable.of_finite,
    Fin.sum_univ_two]
  simp only [measureReal_def, sharpnessSelMeasure_singleton, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul, probTvDist_sharpnessCondKernel_zero hα0 hα hδ0 hδα,
    probTvDist_sharpnessCondKernel_one hα0 hα hδ0 hδα]
  ring

/-- Exact evaluation of `selectedNoncoverageProb` in the three-point sharpness construction,
yielding `α + δ`. -/
theorem selectedNoncoverageProb_sharpness_eq {α δ : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2)
    (hδ0 : 0 ≤ δ) (hδα : δ ≤ α) :
    selectedNoncoverageProb sharpnessTarget sharpnessCI Prod.fst Prod.snd
      (sharpnessJointMeasure α δ) = α + δ := by
  have hK := hasCondDistrib_sharpnessJointMeasure hα0 hα hδ0 hδα
  have hm : MeasurableSet (noncoverageProdSet sharpnessTarget sharpnessCI) :=
    measurableSet_noncoverageProdSet_of_countable fun _ ↦ by measurability
  rw [selectedNoncoverageProb_eq_integral_hasCondDistrib hK hm,
    map_fst_sharpnessJointMeasure hα0 hα hδ0 hδα, integral_fintype Integrable.of_finite,
    Fin.sum_univ_two]
  simp only [measureReal_def, sharpnessSelMeasure_singleton, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul, fiber_sharpnessCI_zero, fiber_sharpnessCI_one,
    sharpnessCondKernel_zero_singleton_zero, sharpnessCondKernel_one_singleton_one,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ α + δ)]
  ring

/-- Selected-target noncoverage in the three-point sharpness construction equals `α` plus the
equal-weighted average of `probTvDist (sharpnessCondKernel α δ j) (sharpnessMarginal α δ)`. -/
theorem selectedNoncoverageProb_sharpness_eq_add_probTvDist {α δ : ℝ} (hα0 : 0 ≤ α)
    (hα : α ≤ 1 / 2) (hδ0 : 0 ≤ δ) (hδα : δ ≤ α) :
    selectedNoncoverageProb sharpnessTarget sharpnessCI Prod.fst Prod.snd
        (sharpnessJointMeasure α δ) =
      α + (1 / 2 : ℝ) * probTvDist (sharpnessCondKernel α δ 0) (sharpnessMarginal α δ) +
        (1 / 2 : ℝ) * probTvDist (sharpnessCondKernel α δ 1) (sharpnessMarginal α δ) := by
  rw [selectedNoncoverageProb_sharpness_eq hα0 hα hδ0 hδα,
    probTvDist_sharpnessCondKernel_zero hα0 hα hδ0 hδα,
    probTvDist_sharpnessCondKernel_one hα0 hα hδ0 hδα]
  ring

/-- Selected-target noncoverage in the three-point sharpness construction attains the
total-variation leakage upper bound `α + tvLeakage`. -/
theorem selectedNoncoverageProb_sharpness_eq_add_tvLeakage {α δ : ℝ} (hα0 : 0 ≤ α)
    (hα : α ≤ 1 / 2) (hδ0 : 0 ≤ δ) (hδα : δ ≤ α) :
    selectedNoncoverageProb sharpnessTarget sharpnessCI Prod.fst Prod.snd
        (sharpnessJointMeasure α δ) =
      α + tvLeakage (sharpnessCondKernel α δ) Prod.fst Prod.snd (sharpnessJointMeasure α δ) := by
  rw [selectedNoncoverageProb_sharpness_eq hα0 hα hδ0 hδα,
    tvLeakage_sharpness hα0 hα hδ0 hδα]

/-- **Sharpness of the total-variation leakage bound**: for any `0 < α ≤ 1 / 2` and `0 ≤ δ ≤ α`,
the canonical three-point joint measure `sharpnessJointMeasure α δ` with uniform selection on
`Fin 2` and conditional kernel `sharpnessCondKernel α δ` satisfies exact fixed-target noncoverage
`α`, `probTvDist` leakage `δ` in both branches, and selected-target noncoverage equal to
`α + tvLeakage = α + δ`. -/
theorem sharpness_noncoverage_attains_tvLeakage {α δ : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 2)
    (hδ0 : 0 ≤ δ) (hδα : δ ≤ α) :
    IsProbabilityMeasure (sharpnessJointMeasure α δ) ∧
      IsProbabilityMeasure (sharpnessMarginal α δ) ∧
      IsMarkovKernel (sharpnessCondKernel α δ) ∧
      HasCondDistrib Prod.snd Prod.fst (sharpnessCondKernel α δ) (sharpnessJointMeasure α δ) ∧
      (sharpnessJointMeasure α δ).map Prod.snd = sharpnessMarginal α δ ∧
      (∀ j : Fin 2, ((sharpnessJointMeasure α δ).map Prod.fst).real {j} = 1 / 2) ∧
      (sharpnessMarginal α δ).real {0} = α ∧ (sharpnessMarginal α δ).real {1} = α ∧
      (sharpnessMarginal α δ).real {2} = 1 - 2 * α ∧
      probTvDist (sharpnessCondKernel α δ 0) (sharpnessMarginal α δ) = δ ∧
      probTvDist (sharpnessCondKernel α δ 1) (sharpnessMarginal α δ) = δ ∧
      HasFixedNoncoverage sharpnessTarget sharpnessCI Prod.snd (sharpnessJointMeasure α δ) α ∧
      (∀ j : Fin 2,
        (sharpnessJointMeasure α δ).real {p | sharpnessTarget j ∉ sharpnessCI j p.2} = α) ∧
      selectedNoncoverageProb sharpnessTarget sharpnessCI Prod.fst Prod.snd
          (sharpnessJointMeasure α δ) =
        α + (1 / 2 : ℝ) * probTvDist (sharpnessCondKernel α δ 0) (sharpnessMarginal α δ) +
          (1 / 2 : ℝ) * probTvDist (sharpnessCondKernel α δ 1) (sharpnessMarginal α δ) ∧
      selectedNoncoverageProb sharpnessTarget sharpnessCI Prod.fst Prod.snd
          (sharpnessJointMeasure α δ) =
        α + tvLeakage (sharpnessCondKernel α δ) Prod.fst Prod.snd (sharpnessJointMeasure α δ) ∧
      selectedNoncoverageProb sharpnessTarget sharpnessCI Prod.fst Prod.snd
          (sharpnessJointMeasure α δ) = α + δ := by
  exact ⟨isProbabilityMeasure_sharpnessJointMeasure hα0.le hα hδ0 hδα,
    isProbabilityMeasure_sharpnessMarginal hα0.le hα hδ0 hδα,
    isMarkovKernel_sharpnessCondKernel hα0.le hα hδ0 hδα,
    hasCondDistrib_sharpnessJointMeasure hα0.le hα hδ0 hδα, map_snd_sharpnessJointMeasure α δ,
    map_fst_sharpnessJointMeasure_real_singleton hα0.le hα hδ0 hδα,
    sharpnessMarginal_real_singleton_zero hα0.le hδ0 hδα,
    sharpnessMarginal_real_singleton_one hα0.le hδ0 hδα, sharpnessMarginal_real_singleton_two hα,
    probTvDist_sharpnessCondKernel_zero hα0.le hα hδ0 hδα,
    probTvDist_sharpnessCondKernel_one hα0.le hα hδ0 hδα,
    hasFixedNoncoverage_sharpness hα0.le hδ0 hδα,
    sharpnessJointMeasure_real_noncoverage_eq hα0.le hδ0 hδα,
    selectedNoncoverageProb_sharpness_eq_add_probTvDist hα0.le hα hδ0 hδα,
    selectedNoncoverageProb_sharpness_eq_add_tvLeakage hα0.le hα hδ0 hδα,
    selectedNoncoverageProb_sharpness_eq hα0.le hα hδ0 hδα⟩

end Sharpness

end Papers.arxiv_2604_26706

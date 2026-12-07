module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kaan Buyukkalayci, Kyle Pak, Merve Karakas, Xinlin Li, and Christina Fragouli,
"Top-P Sensor Selection for Target Localization", arXiv:2604.07020 (v2),
https://arxiv.org/abs/2604.07020. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2604_07020.Model
public import Mathlib.Probability.CDF
import Papers.arxiv_2604_07020.TopPError
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Relations
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# One-Dimensional Integral Representation for Top-P Error (`arXiv:2604.07020`, Corollary 1)

Formalizes Corollary 1 (`\label{app:cor}`) of Kaan Buyukkalayci, Kyle Pak, Merve Karakas,
Xinlin Li, and Christina Fragouli, *Top-P Sensor Selection for Target Localization*
(`arXiv:2604.07020v2`), expressing the top-`p` error probability `P_e^{(p)}` under independent
Gaussian sensor noise as an average of one-dimensional integrals over the real line, and proving
equivalence with the multivariate Gaussian orthant representation `topPErrorFormula` under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2604.07020».topPErrorOneDimIntegrand`,
  `Papers.«arxiv-2604.07020».topPErrorOneDimFormula`,
  `Papers.«arxiv-2604.07020».integrable_topPErrorOneDimIntegrand`: one-dimensional integrand,
  integrability over `ℝ`, and error probability expression in Corollary 1.
* `Papers.«arxiv-2604.07020».cond_topMeasuredSensors_eq_oneDimIntegral`: conditional probability
  `P(\widehat K = K(h) \mid h)` expressed as the one-dimensional integral of
  `topPErrorOneDimIntegrand` (Appendix B).
* `Papers.«arxiv-2604.07020».topPErrorFormula_eq_oneDimFormula`: equality of the multivariate
  orthant formula `topPErrorFormula` (Theorem 1) and `topPErrorOneDimFormula` (Corollary 1).
* `Papers.«arxiv-2604.07020».topPError_oneDim_normalized`,
  `Papers.«arxiv-2604.07020».topPError_oneDim_rawModel`: Corollary 1 for both the normalized and
  raw log-distance path-loss measurement models under a uniform prior over `H`.
* `Papers.«arxiv-2604.07020».exists_topPError_corollary_nondegenerate`: joint non-vacuity witness
  establishing simultaneous satisfiability of Theorem 1 and Corollary 1 on a concrete 2D, 3-sensor
  product probability space.

## Source correspondence

* Section III.B (`\textbf{Corollary 1.}`): `topPErrorOneDimIntegrand`, `topPErrorOneDimFormula`,
  `integrable_topPErrorOneDimIntegrand`, `topPErrorFormula_eq_oneDimFormula`,
  `topPError_oneDim_normalized`, `topPError_oneDim_rawModel`,
  `exists_topPError_corollary_nondegenerate`.
* Appendix B (`\label{app:cor}`): `cond_topMeasuredSensors_eq_oneDimIntegral`.

-/

public section

namespace Papers.arxiv_2604_07020

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal

/-! ### One-Dimensional Integral Definitions -/

section OneDimDefs

/-- One-dimensional integrand for the conditional correct-selection probability `P(\widehat K =
K(h) \mid h)` in Corollary 1. -/
noncomputable def topPErrorOneDimIntegrand {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d)) (σTilde : Fin s → ℝ)
    (h : EuclideanSpace ℝ (Fin d)) (p : ℕ) (v : ℝ) : ℝ :=
  let K := closestSensors sensorPos h p
  (∏ i ∈ K, (1 - cdf (gaussianReal 0 1) ((v - logDistMean sensorPos h i) / σTilde i))) *
    ∑ j ∈ Finset.univ \ K,
      (σTilde j)⁻¹ * gaussianPDFReal 0 1 ((v - logDistMean sensorPos h j) / σTilde j) *
        ∏ l ∈ (Finset.univ \ K).erase j,
          cdf (gaussianReal 0 1) ((v - logDistMean sensorPos h l) / σTilde l)

/-- Definitional equation for `topPErrorOneDimIntegrand`. -/
theorem topPErrorOneDimIntegrand_def {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d)) (σTilde : Fin s → ℝ)
    (h : EuclideanSpace ℝ (Fin d)) (p : ℕ) (v : ℝ) :
    topPErrorOneDimIntegrand sensorPos σTilde h p v =
      let K := closestSensors sensorPos h p
      (∏ i ∈ K, (1 - cdf (gaussianReal 0 1) ((v - logDistMean sensorPos h i) / σTilde i))) *
        ∑ j ∈ Finset.univ \ K,
          (σTilde j)⁻¹ * gaussianPDFReal 0 1 ((v - logDistMean sensorPos h j) / σTilde j) *
            ∏ l ∈ (Finset.univ \ K).erase j,
              cdf (gaussianReal 0 1) ((v - logDistMean sensorPos h l) / σTilde l) := by
  rfl

/-- One-dimensional integral formula for the top-`p` error probability `P_e^{(p)}` under a
uniform prior over `H` (Corollary 1). -/
noncomputable def topPErrorOneDimFormula {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d))) (σTilde : Fin s → ℝ) (p : ℕ) : ℝ :=
  1 - (∑ h ∈ H, ∫ v : ℝ, topPErrorOneDimIntegrand sensorPos σTilde h p v) / (H.card : ℝ)

/-- Definitional equation for `topPErrorOneDimFormula`. -/
theorem topPErrorOneDimFormula_def {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d))) (σTilde : Fin s → ℝ) (p : ℕ) :
    topPErrorOneDimFormula sensorPos H σTilde p =
      1 - (∑ h ∈ H, ∫ v : ℝ, topPErrorOneDimIntegrand sensorPos σTilde h p v) /
        (H.card : ℝ) := by
  rfl

end OneDimDefs

/-! ### Private Calculus and Law Helpers for Appendix B -/

section Helpers

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℝ → ℝ)
    (f' : ι → ℝ → ℝ) (x : ℝ) (hf : ∀ i ∈ S, HasDerivAt (f i) (f' i x) x) :
    HasDerivAt (fun t => ∏ i ∈ S, f i t) (∑ j ∈ S, f' j x * ∏ l ∈ S.erase j, f l x) x := by
  induction S using Finset.induction_on with
  | empty =>
    simp [hasDerivAt_const]
  | insert a S ha ih =>
    have hfa : HasDerivAt (f a) (f' a x) x := hf a (Finset.mem_insert_self a S)
    have hfS : HasDerivAt (fun t => ∏ i ∈ S, f i t)
        (∑ j ∈ S, f' j x * ∏ l ∈ S.erase j, f l x) x :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod : HasDerivAt (fun t => f a t * ∏ i ∈ S, f i t)
        (f' a x * (∏ i ∈ S, f i x) + f a x * ∑ j ∈ S, f' j x * ∏ l ∈ S.erase j, f l x) x :=
      hfa.mul hfS
    have hfun : (fun t => ∏ i ∈ insert a S, f i t) = fun t => f a t * ∏ i ∈ S, f i t := by
      ext t; exact Finset.prod_insert ha
    rw [hfun, Finset.sum_insert ha, Finset.erase_insert ha]
    convert hprod using 2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_ne : a ≠ j := fun heq => ha (heq ▸ hj)
    rw [Finset.erase_insert_of_ne hj_ne, Finset.prod_insert (by simp [ha])]
    ring

private lemma hasDerivAt_stdGaussianCdf_affine (μ σ : ℝ) (v : ℝ) :
    HasDerivAt (fun t => cdf (gaussianReal 0 1) ((t - μ) / σ))
      (σ⁻¹ * gaussianPDFReal 0 1 ((v - μ) / σ)) v := by
  have haff : HasDerivAt (fun t : ℝ => (t - μ) / σ) σ⁻¹ v := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id v).sub_const μ).mul_const σ⁻¹
  have hcdf : HasDerivAt (cdf (gaussianReal 0 1))
      (gaussianPDFReal 0 1 ((v - μ) / σ)) ((v - μ) / σ) :=
    TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero ((v - μ) / σ)
  have hcomp : HasDerivAt ((cdf (gaussianReal 0 1)) ∘ fun t : ℝ => (t - μ) / σ)
      (gaussianPDFReal 0 1 ((v - μ) / σ) * σ⁻¹) v :=
    hcdf.comp v haff
  simpa [Function.comp_def, mul_comm] using hcomp

private lemma finset_prod_le_one {ι : Type*} (S : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ S, 0 ≤ f i) (h1 : ∀ i ∈ S, f i ≤ 1) :
    ∏ i ∈ S, f i ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha]
    exact (mul_le_mul_of_nonneg_left
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
      (h0 a (Finset.mem_insert_self a T))).trans
      ((mul_one _).trans_le (h1 a (Finset.mem_insert_self a T)))

private lemma tendsto_finset_prod_atBot {ι : Type*} {S : Finset ι}
    (hS : S.Nonempty) {f : ι → ℝ → ℝ} (h0 : ∀ i ∈ S, ∀ x, 0 ≤ f i x)
    (h1 : ∀ i ∈ S, ∀ x, f i x ≤ 1) (htend : ∀ i ∈ S, Tendsto (f i) atBot (𝓝 0)) :
    Tendsto (fun x => ∏ i ∈ S, f i x) atBot (𝓝 0) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hS
  have hbound : ∀ x, ‖∏ i ∈ S, f i x‖ ≤ ‖f i₀ x‖ := by
    intro x
    have hprod_nonneg : 0 ≤ ∏ i ∈ S, f i x := Finset.prod_nonneg fun i hi => h0 i hi x
    rw [Real.norm_of_nonneg hprod_nonneg, Real.norm_of_nonneg (h0 i₀ hi₀ x),
      ← Finset.mul_prod_erase S (fun i => f i x) hi₀]
    have herase_le : ∏ i ∈ S.erase i₀, f i x ≤ 1 :=
      finset_prod_le_one (S.erase i₀) (fun i hi => h0 i (Finset.mem_of_mem_erase hi) x)
        (fun i hi => h1 i (Finset.mem_of_mem_erase hi) x)
    exact mul_le_of_le_one_right (h0 i₀ hi₀ x) herase_le
  exact squeeze_zero_norm hbound (tendsto_zero_iff_norm_tendsto_zero.mp (htend i₀ hi₀))

private lemma measure_withDensity_ofReal_eq_of_cdf {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ x, 0 ≤ f x) {F : ℝ → ℝ} (hF_deriv : ∀ x, HasDerivAt F (f x) x)
    (hF_bot : Tendsto F atBot (𝓝 0)) (hF_top : Tendsto F atTop (𝓝 1))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ_cdf : (cdf μ : ℝ → ℝ) = F) :
    μ = volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
  have hmono : Monotone F := monotone_of_deriv_nonneg (fun x => (hF_deriv x).differentiableAt)
    (fun x => by rw [(hF_deriv x).deriv]; exact hf_nn x)
  have hF_nonneg : ∀ x, 0 ≤ F x := fun x => hmono.le_of_tendsto hF_bot x
  have hF_le_one : ∀ x, F x ≤ 1 := fun x => hmono.ge_of_tendsto hF_top x
  have hint_ab : ∀ a b : ℝ, ∫ t in a..b, f t = F b - F a := fun a b =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hF_deriv x) (hf_cont.intervalIntegrable a b)
  have hint_norm : ∀ n : ℕ, (∫ t in (-(n : ℝ))..(n : ℝ), ‖f t‖) ≤ 1 := by
    intro n
    have hle : -(n : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [intervalIntegral.integral_of_le hle]
    have hcongr : (∫ t in Set.Ioc (-(n : ℝ)) (n : ℝ), ‖f t‖) =
        ∫ t in Set.Ioc (-(n : ℝ)) (n : ℝ), f t :=
      setIntegral_congr_fun measurableSet_Ioc fun t _ => Real.norm_of_nonneg (hf_nn t)
    rw [hcongr, ← intervalIntegral.integral_of_le hle, hint_ab]
    linarith [hF_nonneg (-(n : ℝ)), hF_le_one (n : ℝ)]
  have hf_int : Integrable f := integrable_of_intervalIntegral_norm_bounded (I := 1)
    (fun _ => hf_cont.integrableOn_Ioc)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    tendsto_natCast_atTop_atTop (Filter.Eventually.of_forall hint_norm)
  have hint_Iic : ∀ b : ℝ, ∫ t in Set.Iic b, f t = F b := by
    intro b
    have h := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' (a := b)
      (fun x _ => hF_deriv x) hf_int.integrableOn hF_bot
    simpa using h
  have hint_univ : ∫ t : ℝ, f t = 1 := by
    have hlim := MeasureTheory.tendsto_setIntegral_of_monotone
      (fun n : ℕ => measurableSet_Iic (a := (n : ℝ)))
      (fun m n hmn => Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hmn))
      hf_int.integrableOn
    have hunion : (⋃ n : ℕ, Set.Iic (n : ℝ)) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
      exact exists_nat_ge x
    rw [hunion, setIntegral_univ] at hlim
    have hlim' : Tendsto (fun n : ℕ => ∫ t in Set.Iic (n : ℝ), f t) atTop (𝓝 1) := by
      simp_rw [hint_Iic]
      exact hF_top.comp tendsto_natCast_atTop_atTop
    exact tendsto_nhds_unique hlim hlim'
  let ν : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (f x))
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn
        (Filter.Eventually.of_forall hf_nn),
      setIntegral_univ, hint_univ, ENNReal.ofReal_one]
  refine (Measure.cdf_eq_iff μ ν).mp ?_
  ext b
  have hμb : cdf μ b = F b := congr_fun hμ_cdf b
  have hν_Iic : ν (Set.Iic b) = ENNReal.ofReal (∫ t in Set.Iic b, f t) := by
    rw [withDensity_apply _ (measurableSet_Iic (a := b)),
      ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn
        (Filter.Eventually.of_forall hf_nn)]
  rw [hμb, cdf_eq_real, measureReal_def, hν_Iic, hint_Iic b,
    ENNReal.toReal_ofReal (hF_nonneg b)]

end Helpers

/-! ### Conditional Correct-Selection Probability as a 1D Integral (Appendix B) -/

section ConditionalOneDim

/-- Conditional on `ℓ = h`, the probability that the top-`p` measured sensors coincide with the
`p` closest sensors equals the one-dimensional integral of `topPErrorOneDimIntegrand`
(Appendix B, `\label{app:cor}`). -/
theorem cond_topMeasuredSensors_eq_oneDimIntegral {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {d s : ℕ} (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) {p : ℕ} (hp_pos : 0 < p) (hp_lt : p < s)
    (σTilde : Fin s → ℝ) (hσ : ∀ i, 0 < σTilde i) (Z : Fin s → Ω → ℝ)
    (hZ_indep : iIndepFun Z Q)
    (hZ_law : ∀ i, HasLaw (Z i)
      (gaussianReal (logDistMean sensorPos h i) ⟨σTilde i ^ 2, sq_nonneg _⟩) Q) :
    Q.real {ω | topMeasuredSensors (fun i => Z i ω) p = closestSensors sensorPos h p} =
      ∫ v : ℝ, topPErrorOneDimIntegrand sensorPos σTilde h p v := by
  have : IsProbabilityMeasure Q := hZ_indep.isProbabilityMeasure
  set K : Finset (Fin s) := closestSensors sensorPos h p
  set Kc : Finset (Fin s) := Finset.univ \ K
  set μ : Fin s → ℝ := logDistMean sensorPos h
  have hK_card : K.card = min p s := card_closestSensors sensorPos h p
  have hK_ne : K.Nonempty := Finset.card_pos.mp (by rw [hK_card]; omega)
  have hKc_ne : Kc.Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ, Fintype.card_fin,
      hK_card]
    omega
  -- Measurable representatives `Z'` of `Z` so block σ-algebra measurability holds strictly.
  let Z' : Fin s → Ω → ℝ := fun i => (hZ_law i).aemeasurable.mk (Z i)
  have hZ'_meas : ∀ i, Measurable (Z' i) := fun i => (hZ_law i).aemeasurable.measurable_mk
  have hZ_ae : ∀ i, Z i =ᵐ[Q] Z' i := fun i => (hZ_law i).aemeasurable.ae_eq_mk
  have hZ'_indep : iIndepFun Z' Q := (iIndepFun_congr hZ_ae).mp hZ_indep
  have hZ'_law : ∀ i, HasLaw (Z' i) (gaussianReal (μ i) ⟨σTilde i ^ 2, sq_nonneg _⟩) Q :=
    fun i => (hZ_law i).congr (hZ_ae i).symm
  let U : Ω → ℝ := fun ω => K.inf' hK_ne (fun i => Z' i ω)
  let V : Ω → ℝ := fun ω => Kc.sup' hKc_ne (fun j => Z' j ω)
  -- Step 1: Under continuous Gaussian laws, `{topMeasuredSensors Z p = K} =ᵐ[Q] {V < U}`.
  have hae_Z : ∀ᵐ ω ∂Q, (fun i => Z i ω) = (fun i => Z' i ω) := by
    have hall : ∀ᵐ ω ∂Q, ∀ i, Z i ω = Z' i ω := ae_all_iff.mpr hZ_ae
    filter_upwards [hall] with ω hω
    exact funext hω
  have hinj' : ∀ᵐ ω ∂Q, Function.Injective (fun i => Z' i ω) :=
    ae_injective_of_iIndepFun_gaussianReal hZ'_indep hZ'_law hσ
  have hevent_ae :
      ({ω | topMeasuredSensors (fun i => Z i ω) p = K} : Set Ω) =ᵐ[Q] {ω | V ω < U ω} := by
    filter_upwards [hae_Z, hinj'] with ω hZω hinjω
    rw [hZω]
    exact topMeasuredSensors_eq_iff_sup'_lt_inf' hinjω hK_card hK_ne hKc_ne
  have : Nonempty ↥K := hK_ne.to_subtype
  have : Nonempty ↥Kc := hKc_ne.to_subtype
  have hK_inf_eq : ∀ ω, K.inf' hK_ne (fun i => Z' i ω) =
      Finset.univ.inf' Finset.univ_nonempty fun i : ↥K => Z' i.1 ω := by
    intro ω
    refine le_antisymm ?_ ?_
    · rw [Finset.le_inf'_iff]
      intro i _
      exact Finset.inf'_le (fun k => Z' k ω) i.2
    · rw [Finset.le_inf'_iff]
      intro i hi
      exact Finset.inf'_le (fun k : ↥K => Z' k.1 ω) (Finset.mem_univ ⟨i, hi⟩)
  have hKc_sup_eq : ∀ ω, Kc.sup' hKc_ne (fun j => Z' j ω) =
      Finset.univ.sup' Finset.univ_nonempty fun j : ↥Kc => Z' j.1 ω := by
    intro ω
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro j hj
      exact Finset.le_sup' (fun k : ↥Kc => Z' k.1 ω) (Finset.mem_univ ⟨j, hj⟩)
    · rw [Finset.sup'_le_iff]
      intro j _
      exact Finset.le_sup' (fun k => Z' k ω) j.2
  -- Step 2: `U` and `V` are independent via disjoint blocks `K` and `Kc`.
  have hU_block : Measurable[TauCeti.Probability.blockSigma Z' (K : Set (Fin s))] U := by
    have heq : U = fun ω => ⨅ i : ↥K, Z' i.1 ω := by
      ext ω
      dsimp [U]
      rw [hK_inf_eq ω, ← Finset.inf'_univ_eq_ciInf]
    rw [heq]
    refine Measurable.iInf fun i => ?_
    exact TauCeti.Probability.measurable_blockSigma_of_mem (Finset.mem_coe.mpr i.2)
  have hV_block : Measurable[TauCeti.Probability.blockSigma Z' (Kc : Set (Fin s))] V := by
    have heq : V = fun ω => ⨆ j : ↥Kc, Z' j.1 ω := by
      ext ω
      dsimp [V]
      rw [hKc_sup_eq ω, ← Finset.sup'_univ_eq_ciSup]
    rw [heq]
    refine Measurable.iSup fun j => ?_
    exact TauCeti.Probability.measurable_blockSigma_of_mem (Finset.mem_coe.mpr j.2)
  have hUV_indep : IndepFun U V Q := by
    refine TauCeti.Probability.indepFun_of_measurable_blockSigma
      (Z := Z') (S := (K : Set (Fin s))) (T := (Kc : Set (Fin s)))
      (hZ'_indep.precomp Subtype.val_injective)
      (fun i _ => hZ'_meas i) ?_ hU_block hV_block
    rw [Finset.disjoint_coe]
    exact Finset.disjoint_sdiff
  have hU_meas : Measurable U :=
    hU_block.mono (TauCeti.Probability.blockSigma_le _ fun i _ => hZ'_meas i) le_rfl
  have hV_meas : Measurable V :=
    hV_block.mono (TauCeti.Probability.blockSigma_le _ fun i _ => hZ'_meas i) le_rfl
  -- Step 3: Condition on `V` via Fubini on `(Q.map U).prod (Q.map V)`.
  have hUV_prod : Q.map (fun ω => (U ω, V ω)) = (Q.map U).prod (Q.map V) :=
    hUV_indep.map_prod_eq_prod_map_map hU_meas.aemeasurable hV_meas.aemeasurable
  have hlt_meas : MeasurableSet {q : ℝ × ℝ | q.2 < q.1} :=
    isOpen_lt continuous_snd continuous_fst |>.measurableSet
  have hsec_eq : ∀ v : ℝ, (fun u : ℝ => (u, v)) ⁻¹' {q : ℝ × ℝ | q.2 < q.1} = Set.Ioi v := by
    intro v; ext u; simp
  have hQ_enn : Q {ω | V ω < U ω} = ∫⁻ v, (Q.map U) (Set.Ioi v) ∂(Q.map V) := by
    have hpre : {ω | V ω < U ω} = (fun ω => (U ω, V ω)) ⁻¹' {q : ℝ × ℝ | q.2 < q.1} := rfl
    rw [hpre, ← Measure.map_apply (hU_meas.prodMk hV_meas) hlt_meas, hUV_prod,
      Measure.prod_apply_symm hlt_meas]
    simp_rw [hsec_eq]
  let vVar : Fin s → ℝ≥0 := fun i => ⟨σTilde i ^ 2, sq_nonneg _⟩
  have hvVar_ne : ∀ i, vVar i ≠ 0 := fun i =>
    Subtype.coe_ne_coe.mp (sq_pos_of_pos (hσ i)).ne'
  have hvVar_sqrt : ∀ i, √((vVar i : ℝ)) = σTilde i := fun i => Real.sqrt_sq (hσ i).le
  have (i : Fin s) : IsProbabilityMeasure (gaussianReal (μ i) (vVar i)) :=
    instIsProbabilityMeasureGaussianReal _ _
  have hU_prob : IsProbabilityMeasure (Q.map U) :=
    ⟨by rw [Measure.map_apply hU_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hV_prob : IsProbabilityMeasure (Q.map V) :=
    ⟨by rw [Measure.map_apply hV_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hQ_real : Q.real {ω | V ω < U ω} = ∫ v, (Q.map U).real (Set.Ioi v) ∂(Q.map V) := by
    have hslice_meas : Measurable (fun v : ℝ => (Q.map U) (Set.Ioi v)) := by
      have heq : (fun v : ℝ => (Q.map U) (Set.Ioi v)) =
          fun v => 1 - ENNReal.ofReal (cdf (Q.map U) v) := by
        ext v
        rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ofReal_cdf]
      rw [heq]
      exact measurable_const.sub
        (ENNReal.measurable_ofReal.comp (monotone_cdf (Q.map U)).measurable)
    have hslice_nn : 0 ≤ᵐ[Q.map V] fun v => (Q.map U).real (Set.Ioi v) :=
      Filter.Eventually.of_forall fun _ => measureReal_nonneg
    have hslice_aem : AEStronglyMeasurable (fun v => (Q.map U).real (Set.Ioi v)) (Q.map V) :=
      (ENNReal.measurable_toReal.comp hslice_meas).aestronglyMeasurable
    rw [measureReal_def, hQ_enn, integral_eq_lintegral_of_nonneg_ae hslice_nn hslice_aem]
    congr 1
    refine lintegral_congr fun v => ?_
    exact (ENNReal.ofReal_toReal (measure_ne_top (Q.map U) (Set.Ioi v))).symm
  -- Step 4: Identify `(Q.map U).real (Set.Ioi v)` via `measureReal_setOf_lt_min_indep`.
  have hU_tail : ∀ v : ℝ, (Q.map U).real (Set.Ioi v) =
      ∏ i ∈ K, (1 - cdf (gaussianReal 0 1) ((v - μ i) / σTilde i)) := by
    intro v
    have hmap_apply : (Q.map U).real (Set.Ioi v) =
        Q.real {ω | v < Finset.univ.inf' Finset.univ_nonempty fun i : ↥K => Z' i.1 ω} := by
      rw [map_measureReal_apply hU_meas measurableSet_Ioi]
      congr 1
      ext ω
      simp [U, hK_inf_eq ω]
    rw [hmap_apply, TauCeti.Probability.measureReal_setOf_lt_min_indep
      (μs := fun i : ↥K => gaussianReal (μ i.1) (vVar i.1))
      (hZ'_indep.precomp Subtype.val_injective) (fun i : ↥K => hZ'_law i.1) v,
      ← Finset.prod_coe_sort K]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (μ i) (hvVar_ne i) v,
      hvVar_sqrt i]
  -- Step 5: Identify `Q.map V` via its CDF `F_V` and density `f_V`.
  let F_V : ℝ → ℝ := fun v => ∏ j ∈ Kc, cdf (gaussianReal 0 1) ((v - μ j) / σTilde j)
  let f_V : ℝ → ℝ := fun v =>
    ∑ j ∈ Kc, (σTilde j)⁻¹ * gaussianPDFReal 0 1 ((v - μ j) / σTilde j) *
      ∏ l ∈ Kc.erase j, cdf (gaussianReal 0 1) ((v - μ l) / σTilde l)
  have hV_cdf : (cdf (Q.map V) : ℝ → ℝ) = F_V := by
    ext v
    have heq : (Q.map fun ω => Finset.univ.sup' Finset.univ_nonempty fun j : ↥Kc => Z' j.1 ω) =
        Q.map V := by
      congr 1
      ext ω
      simp [V, hKc_sup_eq ω]
    rw [← heq, TauCeti.Probability.cdf_max_indep
      (μs := fun j : ↥Kc => gaussianReal (μ j.1) (vVar j.1))
      (hZ'_indep.precomp Subtype.val_injective) (fun j : ↥Kc => hZ'_law j.1) v,
      Finset.prod_coe_sort Kc (fun j => cdf (gaussianReal (μ j) (vVar j)) v)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (μ j) (hvVar_ne j) v,
      hvVar_sqrt j]
  have hf_V_cont : Continuous f_V := by
    dsimp [f_V]
    have hpdf_cont : ∀ j : Fin s,
        Continuous (fun v => gaussianPDFReal 0 1 ((v - μ j) / σTilde j)) := by
      intro j
      simp_rw [gaussianPDFReal_def]
      fun_prop
    have hcdf_base : Continuous (cdf (gaussianReal 0 1)) :=
      continuous_iff_continuousAt.mpr fun x =>
        (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
    have hcdf_cont : ∀ l : Fin s,
        Continuous (fun v => cdf (gaussianReal 0 1) ((v - μ l) / σTilde l)) :=
      fun l => hcdf_base.comp (by fun_prop)
    fun_prop
  have hf_V_nn : ∀ v, 0 ≤ f_V v := by
    intro v
    refine Finset.sum_nonneg fun j _ => ?_
    refine mul_nonneg (mul_nonneg (inv_nonneg.mpr (hσ j).le) (gaussianPDFReal_nonneg _ _ _)) ?_
    exact Finset.prod_nonneg fun l _ => cdf_nonneg _ _
  have hF_V_deriv : ∀ v, HasDerivAt F_V (f_V v) v := fun v =>
    hasDerivAt_finset_prod Kc
      (fun j t => cdf (gaussianReal 0 1) ((t - μ j) / σTilde j))
      (fun j t => (σTilde j)⁻¹ * gaussianPDFReal 0 1 ((t - μ j) / σTilde j)) v
      (fun j _ => hasDerivAt_stdGaussianCdf_affine (μ j) (σTilde j) v)
  have hF_V_bot : Tendsto F_V atBot (𝓝 0) := by
    refine tendsto_finset_prod_atBot hKc_ne
      (fun j _ x => cdf_nonneg _ _) (fun j _ x => cdf_le_one _ _) (fun j _ => ?_)
    have haff : Tendsto (fun x : ℝ => (x - μ j) / σTilde j) atBot atBot :=
      Tendsto.atBot_div_const (hσ j) <| by
        simpa [sub_eq_add_neg] using
          tendsto_atBot_add_const_right (f := fun x : ℝ => x) (l := atBot) (-μ j) tendsto_id
    exact (tendsto_cdf_atBot (gaussianReal 0 1)).comp haff
  have hF_V_top : Tendsto F_V atTop (𝓝 1) := by
    have hind : ∀ T : Finset (Fin s),
        Tendsto (fun v => ∏ j ∈ T, cdf (gaussianReal 0 1) ((v - μ j) / σTilde j))
          atTop (𝓝 (∏ _j ∈ T, (1 : ℝ))) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih =>
        simp_rw [Finset.prod_insert ha]
        have ha_tend : Tendsto (fun v => cdf (gaussianReal 0 1) ((v - μ a) / σTilde a))
            atTop (𝓝 1) := by
          have haff : Tendsto (fun x : ℝ => (x - μ a) / σTilde a) atTop atTop :=
            Tendsto.atTop_div_const (hσ a) <| by
              simpa [sub_eq_add_neg] using
                tendsto_atTop_add_const_right (f := fun x : ℝ => x) (l := atTop) (-μ a) tendsto_id
          exact (tendsto_cdf_atTop (gaussianReal 0 1)).comp haff
        exact ha_tend.mul ih
    simpa using hind Kc
  have hV_law : Q.map V = volume.withDensity (fun v => ENNReal.ofReal (f_V v)) :=
    measure_withDensity_ofReal_eq_of_cdf hf_V_cont hf_V_nn hF_V_deriv hF_V_bot hF_V_top hV_cdf
  -- Step 6: Conclude via `measureReal_congr` and `integral_withDensity_ofReal`.
  rw [measureReal_congr hevent_ae, hQ_real, hV_law,
    TauCeti.Probability.integral_withDensity_ofReal hf_V_cont.measurable.aemeasurable
      (Filter.Eventually.of_forall hf_V_nn)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm, hU_tail v]
  rfl

end ConditionalOneDim

/-! ### Integrability, Orthant Equivalence, Corollary 1, and Joint Witness -/

section EquivalenceAndCorollary

/-- For positive sensor noise standard deviations `0 < σTilde i`, the one-dimensional integrand
`topPErrorOneDimIntegrand sensorPos σTilde h p` is integrable over `ℝ`. -/
theorem integrable_topPErrorOneDimIntegrand {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d)) {σTilde : Fin s → ℝ}
    (hσ : ∀ i, 0 < σTilde i) (h : EuclideanSpace ℝ (Fin d)) (p : ℕ) :
    Integrable (topPErrorOneDimIntegrand sensorPos σTilde h p) := by
  set K : Finset (Fin s) := closestSensors sensorPos h p
  set Kc : Finset (Fin s) := Finset.univ \ K
  set μ : Fin s → ℝ := logDistMean sensorPos h
  let F_V : ℝ → ℝ := fun v => ∏ j ∈ Kc, cdf (gaussianReal 0 1) ((v - μ j) / σTilde j)
  let f_V : ℝ → ℝ := fun v =>
    ∑ j ∈ Kc, (σTilde j)⁻¹ * gaussianPDFReal 0 1 ((v - μ j) / σTilde j) *
      ∏ l ∈ Kc.erase j, cdf (gaussianReal 0 1) ((v - μ l) / σTilde l)
  let g : ℝ → ℝ := fun v => ∏ i ∈ K, (1 - cdf (gaussianReal 0 1) ((v - μ i) / σTilde i))
  have hcdf_base : Continuous (cdf (gaussianReal 0 1)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  have hcdf_cont : ∀ l : Fin s,
      Continuous (fun v => cdf (gaussianReal 0 1) ((v - μ l) / σTilde l)) :=
    fun l => hcdf_base.comp (by fun_prop)
  have hpdf_cont : ∀ j : Fin s,
      Continuous (fun v => gaussianPDFReal 0 1 ((v - μ j) / σTilde j)) := by
    intro j
    simp_rw [gaussianPDFReal_def]
    fun_prop
  have hf_V_cont : Continuous f_V := by dsimp [f_V]; fun_prop
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hf_V_nn : ∀ v, 0 ≤ f_V v := fun v =>
    Finset.sum_nonneg fun j _ => mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (hσ j).le) (gaussianPDFReal_nonneg _ _ _))
      (Finset.prod_nonneg fun l _ => cdf_nonneg _ _)
  have hF_V_deriv : ∀ v, HasDerivAt F_V (f_V v) v := fun v =>
    hasDerivAt_finset_prod Kc
      (fun j t => cdf (gaussianReal 0 1) ((t - μ j) / σTilde j))
      (fun j t => (σTilde j)⁻¹ * gaussianPDFReal 0 1 ((t - μ j) / σTilde j)) v
      (fun j _ => hasDerivAt_stdGaussianCdf_affine (μ j) (σTilde j) v)
  have hF_V_nn : ∀ v, 0 ≤ F_V v := fun v => Finset.prod_nonneg fun _ _ => cdf_nonneg _ _
  have hF_V_le : ∀ v, F_V v ≤ 1 := fun v =>
    finset_prod_le_one Kc (fun _ _ => cdf_nonneg _ _) (fun _ _ => cdf_le_one _ _)
  have hint_ab : ∀ a b : ℝ, ∫ t in a..b, f_V t = F_V b - F_V a := fun a b =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hF_V_deriv x) (hf_V_cont.intervalIntegrable a b)
  have hint_norm : ∀ n : ℕ, (∫ t in (-(n : ℝ))..(n : ℝ), ‖f_V t‖) ≤ 1 := by
    intro n
    have hle : -(n : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [intervalIntegral.integral_of_le hle]
    have hcongr : (∫ t in Set.Ioc (-(n : ℝ)) (n : ℝ), ‖f_V t‖) =
        ∫ t in Set.Ioc (-(n : ℝ)) (n : ℝ), f_V t :=
      setIntegral_congr_fun measurableSet_Ioc fun t _ => Real.norm_of_nonneg (hf_V_nn t)
    rw [hcongr, ← intervalIntegral.integral_of_le hle, hint_ab]
    linarith [hF_V_nn (-(n : ℝ)), hF_V_le (n : ℝ)]
  have hf_V_int : Integrable f_V := integrable_of_intervalIntegral_norm_bounded (I := 1)
    (fun _ => hf_V_cont.integrableOn_Ioc)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    tendsto_natCast_atTop_atTop (Filter.Eventually.of_forall hint_norm)
  have hg_nn : ∀ v, 0 ≤ g v := fun v =>
    Finset.prod_nonneg fun _ _ => sub_nonneg.mpr (cdf_le_one _ _)
  have hg_le : ∀ v, g v ≤ 1 := fun v =>
    finset_prod_le_one K (fun _ _ => sub_nonneg.mpr (cdf_le_one _ _))
      (fun _ _ => sub_le_self 1 (cdf_nonneg _ _))
  have hg_norm : ∀ᵐ v ∂(volume : Measure ℝ), ‖g v‖ ≤ 1 :=
    Filter.Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (hg_nn v)]
      exact hg_le v
  exact hf_V_int.bdd_mul hg_cont.aestronglyMeasurable hg_norm

/-- Equivalence of the multivariate Gaussian orthant representation `topPErrorFormula` (Theorem 1)
and the one-dimensional integral representation `topPErrorOneDimFormula` (Corollary 1) for
`0 < p < s` and positive sensor noise standard deviations. -/
theorem topPErrorFormula_eq_oneDimFormula {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d)))
    {σTilde : Fin s → ℝ} (hσ : ∀ i, 0 < σTilde i)
    {p : ℕ} (hp_pos : 0 < p) (hp_lt : p < s) :
    topPErrorFormula sensorPos H σTilde p =
      topPErrorOneDimFormula sensorPos H σTilde p := by
  rw [topPErrorFormula_def, topPErrorOneDimFormula_def]
  congr 2
  refine Finset.sum_congr rfl fun h _ => ?_
  let ν : Fin s → Measure ℝ := fun i =>
    gaussianReal (logDistMean sensorPos h i) ⟨σTilde i ^ 2, sq_nonneg _⟩
  have (i : Fin s) : IsProbabilityMeasure (ν i) := instIsProbabilityMeasureGaussianReal _ _
  let Q : Measure (Fin s → ℝ) := Measure.pi ν
  let Z : Fin s → (Fin s → ℝ) → ℝ := fun i ω => ω i
  have hZ_law : ∀ i, HasLaw (Z i) (ν i) Q := fun i =>
    (MeasureTheory.measurePreserving_eval ν i).hasLaw
  have hZ_indep : iIndepFun Z Q := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hZ_law i).aemeasurable)]
    have hid : Q.map (fun ω i => Z i ω) = Q := Measure.map_id
    have hpi : (Measure.pi fun i => Q.map (Z i)) = Q :=
      congrArg Measure.pi (funext fun i => (hZ_law i).map_eq)
    exact hid.trans hpi.symm
  have horth := cond_topMeasuredSensors_eq_gaussianOrthantProb sensorPos h p σTilde hσ Z
    hZ_indep hZ_law
  have hone := cond_topMeasuredSensors_eq_oneDimIntegral sensorPos h hp_pos hp_lt σTilde hσ Z
    hZ_indep hZ_law
  exact horth.symm.trans hone

/-- Corollary 1 for normalized RSS measurements: under a uniform discrete prior over `H`,
independent Gaussian sensor noises with `0 < σTilde i`, and `0 < p < s`, the top-`p` error
probability equals `topPErrorOneDimFormula sensorPos H σTilde p`. -/
theorem topPError_oneDim_normalized {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d s : ℕ} (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d))) (hH : H.Nonempty)
    (σTilde : Fin s → ℝ) {p : ℕ} (hp_pos : 0 < p) (hp_lt : p < s)
    (ℓ : Ω → EuclideanSpace ℝ (Fin d)) (tildeZ epsTilde : Fin s → Ω → ℝ)
    (hℓ : HasLaw ℓ (Measure.uniformOfFinset H) P)
    (htildeZ : ∀ i ω, tildeZ i ω = logDistMean sensorPos (ℓ ω) i + epsTilde i ω)
    (hσ : ∀ i, 0 < σTilde i)
    (heps : ∀ i, HasLaw (epsTilde i) (gaussianReal 0 ⟨σTilde i ^ 2, sq_nonneg _⟩) P)
    (heps_indep : iIndepFun epsTilde P)
    (hindep : IndepFun ℓ (fun ω i => epsTilde i ω) P) :
    P.real {ω | topMeasuredSensors (fun i => tildeZ i ω) p ≠ closestSensors sensorPos (ℓ ω) p} =
      topPErrorOneDimFormula sensorPos H σTilde p :=
  (topPError_normalized sensorPos H hH σTilde p ℓ tildeZ epsTilde hℓ htildeZ hσ heps heps_indep
    hindep).trans (topPErrorFormula_eq_oneDimFormula sensorPos H hσ hp_pos hp_lt)

/-- Corollary 1 for the raw log-distance path-loss RSS measurement model after per-sensor affine
normalization `normalizeRss`, for `0 < p < s`. -/
theorem topPError_oneDim_rawModel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d s : ℕ} (P0 η σ : Fin s → ℝ) (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d))) (hH : H.Nonempty)
    {p : ℕ} (hp_pos : 0 < p) (hp_lt : p < s)
    (ℓ : Ω → EuclideanSpace ℝ (Fin d)) (z eps : Fin s → Ω → ℝ)
    (hℓ : HasLaw ℓ (Measure.uniformOfFinset H) P)
    (hz : ∀ i ω, z i ω = rawRssMean P0 η sensorPos (ℓ ω) i + eps i ω)
    (hη : ∀ i, 0 < η i) (hσ : ∀ i, 0 < σ i)
    (heps : ∀ i, HasLaw (eps i) (gaussianReal 0 ⟨σ i ^ 2, sq_nonneg _⟩) P)
    (heps_indep : iIndepFun eps P)
    (hindep : IndepFun ℓ (fun ω i => eps i ω) P) :
    P.real {ω | topMeasuredSensors (fun i => normalizeRss (P0 i) (η i) (z i ω)) p ≠
        closestSensors sensorPos (ℓ ω) p} =
      topPErrorOneDimFormula sensorPos H (fun i => normalizedNoiseStd (σ i) (η i)) p := by
  have hσTilde : ∀ i, 0 < normalizedNoiseStd (σ i) (η i) := fun i => by
    rw [normalizedNoiseStd_def]
    exact div_pos (hσ i) (hη i)
  exact (topPError_rawModel P0 η σ sensorPos H hH p ℓ z eps hℓ hz hη hσ heps heps_indep
    hindep).trans (topPErrorFormula_eq_oneDimFormula sensorPos H hσTilde hp_pos hp_lt)

/-- Joint non-vacuity witness on a concrete 2D, 3-sensor product probability space with `p = 1`
satisfying `DistinctSensorDistances`, positive sensor distances, positive path-loss slopes and
noise variances, and both the Theorem 1 and Corollary 1 error probability characterizations. -/
theorem exists_topPError_corollary_nondegenerate :
    ∃ (sensorPos : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (H : Finset (EuclideanSpace ℝ (Fin 2)))
      (P : Measure (EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ)))
      (P0 η σ : Fin 3 → ℝ)
      (ℓ : EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 2))
      (eps z : Fin 3 → EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ) → ℝ),
      let σTilde : Fin 3 → ℝ := fun i => normalizedNoiseStd (σ i) (η i)
      IsProbabilityMeasure P ∧
      H.Nonempty ∧
      DistinctSensorDistances sensorPos H ∧
      (∀ h ∈ H, ∀ i, 0 < ‖h - sensorPos i‖) ∧
      (∀ i, 0 < η i) ∧
      (∀ i, 0 < σ i) ∧
      (∀ h ∈ H, Integrable (topPErrorOneDimIntegrand sensorPos σTilde h 1)) ∧
      P.real {ω | topMeasuredSensors (fun i => normalizeRss (P0 i) (η i) (z i ω)) 1 ≠
          closestSensors sensorPos (ℓ ω) 1} =
        topPErrorFormula sensorPos H σTilde 1 ∧
      P.real {ω | topMeasuredSensors (fun i => normalizeRss (P0 i) (η i) (z i ω)) 1 ≠
          closestSensors sensorPos (ℓ ω) 1} =
        topPErrorOneDimFormula sensorPos H σTilde 1 := by
  obtain ⟨sensorPos, H, P, P0, η, σ, ℓ, eps, z, hProb, hH, hdist, hpos, hη, hσ,
    hℓ, heps, heps_indep, hindep, hz⟩ := exists_pathLoss_model_nondegenerate
  have hσTilde : ∀ i, 0 < normalizedNoiseStd (σ i) (η i) := fun i => by
    rw [normalizedNoiseStd_def]
    exact div_pos (hσ i) (hη i)
  refine ⟨sensorPos, H, P, P0, η, σ, ℓ, eps, z, hProb, hH, hdist, hpos, hη, hσ,
    fun h _ => integrable_topPErrorOneDimIntegrand sensorPos hσTilde h 1,
    topPError_rawModel P0 η σ sensorPos H hH 1 ℓ z eps hℓ hz hη hσ heps heps_indep hindep,
    topPError_oneDim_rawModel P0 η σ sensorPos H hH Nat.one_pos (by decide) ℓ z eps
      hℓ hz hη hσ heps heps_indep hindep⟩

end EquivalenceAndCorollary

end Papers.arxiv_2604_07020

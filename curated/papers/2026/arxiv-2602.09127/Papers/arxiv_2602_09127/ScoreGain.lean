module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei You, "Epistemic Throughput: Fundamental
   Limits of Attention-Constrained Inference", arXiv:2602.09127 (v1),
   https://arxiv.org/abs/2602.09127v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Papers.arxiv_2602_09127.BenchmarkModel
public import Papers.arxiv_2602_09127.ChannelEnrichment
public import Papers.arxiv_2602_09127.Converse
public import Papers.arxiv_2602_09127.ConverseTradeoff
public import Papers.arxiv_2602_09127.Defs
public import Papers.arxiv_2602_09127.InformationTools
public import Papers.arxiv_2602_09127.OrderQuantiles

/-!
# Exact Information Gain of Deterministic Policies and Kernel Optimality

Exact information-gain identity
$\mathrm{H}(\Theta) - D(K, B) = I_{\mathrm{ver}} \sum_{i=1}^K \mathbb{P}(S_i = 1, T_i = 1)$ for
deterministic screening-based policies under `IsDecoupledClaimChannel`, specialization to
`topBScorePolicy`, and reduction from `minBayesRisk` to `policyBayesRisk` for
`arXiv:2602.09127v1`.

## Main declarations

- `Papers.arxiv_2602_09127.entropyBits_sub_policyBayesRisk_eq_verifInfo_mul_hits`,
  `Papers.arxiv_2602_09127.entropyBits_sub_policyBayesRisk_topBScorePolicy`: exact decoupled
  information-gain identity (`eq:gain-Iver-app` in `thm:score-achievability`).
- `Papers.arxiv_2602_09127.kernelBayesRisk_topBScorePolicy_eq`,
  `Papers.arxiv_2602_09127.minBayesRisk_le_topBScorePolicy`: deterministic kernel realization
  of `topBScorePolicy` and inequality $D^\star(K, B) \le D_{\mathrm{top}}(K, B)$ (`cor:tight-sqrt`).

## Source correspondence

- `sections/appendices.tex`: exact information-gain identity `\label{eq:gain-Iver-app}`
  (lines 333–368) and minimum-risk comparison for `\label{cor:tight-sqrt}` (lines 486–491).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide source notes.
-/

public section

namespace Papers.arxiv_2602_09127

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

section DecoupledGainAndKernelComparison

private lemma cond_eq_inter_cond' {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (ProbabilityTheory.cond P A)[|B] = ProbabilityTheory.cond P (A ∩ B) :=
  ProbabilityTheory.cond_cond_eq_cond_inter hA hB P

private lemma entropyBits_eq_of_map_eq' {Ω₁ Ω₂ 𝓣₀ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [Fintype 𝓣₀] [MeasurableSpace 𝓣₀] (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)
    {X₁ : Ω₁ → 𝓣₀} {X₂ : Ω₂ → 𝓣₀} (h : P₁.map X₁ = P₂.map X₂) :
    entropyBits X₁ P₁ = entropyBits X₂ P₂ := by
  rw [entropyBits_def, entropyBits_def, shannonEntropyRVReal_def, shannonEntropyRVReal_def, h]

private lemma cond_map_fst_and_indepFun_of_indepFun' {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {B : Set β} {A : Set Ω} (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y P) (hB : MeasurableSet B) (hpre : Y ⁻¹' B = A) (hPA : P A ≠ 0) :
    (ProbabilityTheory.cond P A).map X = P.map X ∧
      IndepFun X Y (ProbabilityTheory.cond P A) := by
  subst hpre; have hmYB := hY hB; have _ := ProbabilityTheory.cond_isProbabilityMeasure hPA
  have hprod : ∀ {U : Set α} {V : Set β}, MeasurableSet U → MeasurableSet V →
      (ProbabilityTheory.cond P (Y ⁻¹' B)) (X ⁻¹' U ∩ Y ⁻¹' V) =
        P (X ⁻¹' U) * (ProbabilityTheory.cond P (Y ⁻¹' B)) (Y ⁻¹' V) := fun {U V} hU hV ↦ by
    rw [ProbabilityTheory.cond_apply hmYB, ProbabilityTheory.cond_apply hmYB,
      show Y ⁻¹' B ∩ (X ⁻¹' U ∩ Y ⁻¹' V) = X ⁻¹' U ∩ Y ⁻¹' (B ∩ V) by ext; simp [and_left_comm],
      hind.measure_inter_preimage_eq_mul U (B ∩ V) hU (hB.inter hV),
      show Y ⁻¹' (B ∩ V) = Y ⁻¹' B ∩ Y ⁻¹' V from rfl]; ring
  have hmap : (ProbabilityTheory.cond P (Y ⁻¹' B)).map X = P.map X := by
    ext U hU; rw [Measure.map_apply hX hU, Measure.map_apply hX hU]
    simpa using hprod hU MeasurableSet.univ
  refine ⟨hmap, indepFun_iff_measure_inter_preimage_eq_mul.2 fun U V hU hV ↦ ?_⟩
  rw [hprod hU hV, show (ProbabilityTheory.cond P (Y ⁻¹' B)) (X ⁻¹' U) = P (X ⁻¹' U) by
    simpa [Measure.map_apply hX hU] using congrArg (fun μ : Measure α ↦ μ U) hmap]

private lemma indepFun_theta_verif_screen_cond_true' {Ω 𝓣₀ 𝓩 𝓥 : Type*} [MeasurableSpace Ω]
    [Finite 𝓣₀] [MeasurableSpace 𝓣₀] [MeasurableSingletonClass 𝓣₀]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Ω → 𝓣₀} {T : Ω → Bool} {Z : Ω → 𝓩} {V : Ω → 𝓥}
    (hΘ : Measurable Θ) (hT : Measurable T) (hZ : Measurable Z) (hV : Measurable V)
    (hind_TZ : IndepFun Θ (fun ω ↦ (T ω, Z ω)) P)
    (hV_cond : ∀ θ : 𝓣₀, IndepFun V Z (ProbabilityTheory.cond P {ω | Θ ω = θ ∧ T ω = true}))
    (hPT : P {ω | T ω = true} ≠ 0) :
    let P₁ := ProbabilityTheory.cond P {ω | T ω = true}
    P₁.map Θ = P.map Θ ∧ IndepFun (fun ω ↦ (Θ ω, V ω)) Z P₁ := by
  classical
  let _ := Fintype.ofFinite 𝓣₀; intro P₁
  obtain ⟨hmapΘ, hind_TZ₁⟩ := cond_map_fst_and_indepFun_of_indepFun' hΘ (hT.prodMk hZ) hind_TZ
    ((measurableSet_singleton true).prod MeasurableSet.univ)
    (by ext ω; simp : (fun ω ↦ (T ω, Z ω)) ⁻¹' (({true} : Set Bool) ×ˢ Set.univ) = {ω | T ω = true})
    hPT
  have _ := ProbabilityTheory.cond_isProbabilityMeasure hPT
  have hind_ΘZ₁ : IndepFun Θ Z P₁ := hind_TZ₁.comp measurable_id measurable_snd
  refine ⟨hmapΘ, (indepFun_iff_map_prod_eq_prod_map_map (hΘ.prodMk hV).aemeasurable
    hZ.aemeasurable).2 (Measure.ext_prod fun {E C} hE hC ↦ ?_)⟩
  have hν : (P₁.restrict (Z ⁻¹' C)).map (fun ω ↦ (Θ ω, V ω)) =
      P₁ (Z ⁻¹' C) • (P₁.map (fun ω ↦ (Θ ω, V ω))) := by
    refine Measure.ext_prod fun {A₀ D} _ hD ↦ ?_
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter (fun t : 𝓣₀ ↦ t ∈ A₀)))
        (fun θ : 𝓣₀ ↦ ({θ} : Set 𝓣₀) ×ˢ D) :=
      fun _ _ _ _ h ↦ Set.disjoint_left.2 fun _ h₁ h₂ ↦ h (h₁.1.symm.trans h₂.1)
    have hm_r : ∀ θ : 𝓣₀, MeasurableSet (({θ} : Set 𝓣₀) ×ˢ D) :=
      fun θ ↦ (measurableSet_singleton θ).prod hD
    rw [show A₀ ×ˢ D = ⋃ θ ∈ Finset.univ.filter (fun t : 𝓣₀ ↦ t ∈ A₀), ({θ} : Set 𝓣₀) ×ˢ D by
        ext; simp [Set.mem_prod],
      measure_biUnion_finset hdisj fun θ _ ↦ hm_r θ,
      measure_biUnion_finset hdisj fun θ _ ↦ hm_r θ]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [Measure.map_apply (hΘ.prodMk hV) (hm_r θ), Measure.restrict_apply ((hΘ.prodMk hV) (hm_r θ)),
      smul_apply, smul_eq_mul, Measure.map_apply (hΘ.prodMk hV) (hm_r θ),
      show (fun ω ↦ (Θ ω, V ω)) ⁻¹' (({θ} : Set 𝓣₀) ×ˢ D) = Θ ⁻¹' {θ} ∩ V ⁻¹' D by ext; simp]
    by_cases h0 : P₁ (Θ ⁻¹' {θ}) = 0
    · rw [measure_mono_null (fun _ (h : _ ∈ (Θ ⁻¹' {θ} ∩ V ⁻¹' D) ∩ Z ⁻¹' C) ↦ h.1.1) h0,
        measure_mono_null Set.inter_subset_left h0, mul_zero]
    · have hmT := hT (measurableSet_singleton true); have hmΘ := hΘ (measurableSet_singleton θ)
      have hcond_eq : P₁[|Θ ⁻¹' {θ}] = ProbabilityTheory.cond P {ω | Θ ω = θ ∧ T ω = true} := by
        rw [show P₁ = P[|T ⁻¹' {true}] from rfl, cond_eq_inter_cond' P hmT hmΘ]; congr 1; ext
        simp [and_comm]
      have hVZ := (hV_cond θ).measure_inter_preimage_eq_mul D C hD hC
      rw [← hcond_eq, show P₁[|Θ ⁻¹' {θ}] (Z ⁻¹' C) = P₁ (Z ⁻¹' C) by
        rw [ProbabilityTheory.cond_apply hmΘ,
          hind_ΘZ₁.measure_inter_preimage_eq_mul {θ} C (measurableSet_singleton θ) hC,
          ← mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top P₁ _), one_mul]] at hVZ
      have hmul := congrArg (P₁ (Θ ⁻¹' {θ}) * ·) hVZ
      rw [ProbabilityTheory.cond_apply hmΘ, ProbabilityTheory.cond_apply hmΘ, ← mul_assoc,
        ENNReal.mul_inv_cancel h0 (measure_ne_top P₁ _), one_mul, ← mul_assoc, ← mul_assoc,
        ENNReal.mul_inv_cancel h0 (measure_ne_top P₁ _), one_mul] at hmul
      rw [show (Θ ⁻¹' {θ} ∩ V ⁻¹' D) ∩ Z ⁻¹' C = Θ ⁻¹' {θ} ∩ (V ⁻¹' D ∩ Z ⁻¹' C) by
        ext; simp [and_assoc], hmul, mul_comm]
  have heval := congrArg (fun μ : Measure (𝓣₀ × 𝓥) ↦ μ E) hν
  rw [Measure.map_apply (hΘ.prodMk hV) hE, Measure.restrict_apply ((hΘ.prodMk hV) hE),
    smul_apply, smul_eq_mul, Measure.map_apply (hΘ.prodMk hV) hE] at heval
  rw [Measure.prod_prod, Measure.map_apply ((hΘ.prodMk hV).prodMk hZ) (hE.prod hC),
    Measure.map_apply (hΘ.prodMk hV) hE, Measure.map_apply hZ hC,
    show (fun ω ↦ ((Θ ω, V ω), Z ω)) ⁻¹' (E ×ˢ C) =
      (fun ω ↦ (Θ ω, V ω)) ⁻¹' E ∩ Z ⁻¹' C by ext; simp, heval, mul_comm]

private lemma toENNReal_neg_log_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    (hf : ∀ i ∈ s, f i ≤ 1) :
    (-ENNReal.log (∏ i ∈ s, f i)).toENNReal = ∑ i ∈ s, (-ENNReal.log (f i)).toENNReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.log_one]
  | @insert a s ha ih =>
    have hf_s : ∀ i ∈ s, f i ≤ 1 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_le : f a ≤ 1 := hf a (Finset.mem_insert_self a s)
    have hprod_le : (∏ i ∈ s, f i) ≤ 1 := Finset.prod_le_one hf_s
    have hlog_nonpos : ∀ x : ℝ≥0∞, x ≤ 1 → ENNReal.log x ≤ 0 := fun _ hx ↦
      ENNReal.log_le_zero_iff.2 hx
    have hlog_a : ENNReal.log (f a) ≤ 0 := hlog_nonpos (f a) ha_le
    have hlog_p : ENNReal.log (∏ i ∈ s, f i) ≤ 0 := hlog_nonpos (∏ i ∈ s, f i) hprod_le
    have ha_nt : ENNReal.log (f a) ≠ ⊤ := fun h ↦ by
      rw [h] at hlog_a; exact absurd hlog_a (by decide)
    have hp_nb : ENNReal.log (∏ i ∈ s, f i) ≠ ⊤ := fun h ↦ by
      rw [h] at hlog_p; exact absurd hlog_p (by decide)
    have hneg_a : (0 : EReal) ≤ -ENNReal.log (f a) := by
      simpa using EReal.neg_le_neg_iff.2 hlog_a
    have hneg_p : (0 : EReal) ≤ -ENNReal.log (∏ i ∈ s, f i) := by
      simpa using EReal.neg_le_neg_iff.2 hlog_p
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ENNReal.log_mul_add,
      EReal.neg_add (Or.inr hp_nb) (Or.inl ha_nt), sub_eq_add_neg,
      EReal.toENNReal_add hneg_a hneg_p, ih hf_s]

private lemma expectedLogLossENNReal_restrict_eq_cond' {Ω 𝓣₀ 𝓦 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A : Set Ω} (hPA : P A ≠ 0) (hPA_top : P A ≠ ⊤) (Θ : Ω → 𝓣₀) (W : Ω → 𝓦)
    (r : 𝓦 → PMF 𝓣₀) :
    expectedLogLossENNReal (P.restrict A) Θ W r =
      P A * expectedLogLossENNReal (ProbabilityTheory.cond P A) Θ W r := by
  rw [expectedLogLossENNReal_def, expectedLogLossENNReal_def, ProbabilityTheory.cond,
    lintegral_smul_measure, smul_eq_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    mul_left_comm (P A), ← mul_assoc (P A), ENNReal.mul_inv_cancel hPA hPA_top, one_mul]

private lemma expectedLogLossENNReal_priorPMF_of_map_eq' {Ω₁ Ω₂ 𝓣₀ 𝓦 : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype 𝓣₀] [MeasurableSpace 𝓣₀]
    [MeasurableSingletonClass 𝓣₀] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (P₂ : Measure Ω₂)
    {Θ₁ : Ω₁ → 𝓣₀} (hΘ₁ : Measurable Θ₁) {Θ₂ : Ω₂ → 𝓣₀} (hΘ₂ : Measurable Θ₂)
    (hmap : P₂.map Θ₂ = P₁.map Θ₁) (W : Ω₂ → 𝓦) :
    expectedLogLossENNReal P₂ Θ₂ W (fun _ ↦ priorPMF P₁ Θ₁ hΘ₁) =
      ENNReal.ofReal (entropyBits Θ₁ P₁) := by
  rw [expectedLogLossENNReal_def, ← lintegral_map (f := fun θ : 𝓣₀ ↦
      (-ENNReal.log (priorPMF P₁ Θ₁ hΘ₁ θ)).toENNReal) Measurable.of_discrete hΘ₂,
    hmap, ← priorPMF_toMeasure P₁ Θ₁ hΘ₁, lintegral_fintype,
    show (∑ θ : 𝓣₀, (-ENNReal.log (priorPMF P₁ Θ₁ hΘ₁ θ)).toENNReal *
        (priorPMF P₁ Θ₁ hΘ₁).toMeasure {θ}) = pmfShannonEntropy (priorPMF P₁ Θ₁ hΘ₁) by
      rw [← pmfCrossEntropy_self, pmfCrossEntropy_def, tsum_fintype]
      exact Finset.sum_congr rfl fun θ _ ↦ by
        rw [(priorPMF P₁ Θ₁ hΘ₁).toMeasure_apply_singleton θ (measurableSet_singleton θ), mul_comm],
    pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
    ← ENNReal.ofReal_div_of_pos (Real.log_pos (by norm_num)), ← pmfEntropyBits_def,
    pmfEntropyBits_priorPMF]

private lemma measurable_negLog_eval' {Ω 𝓣₀ 𝓦 : Type*} [MeasurableSpace Ω] [Finite 𝓣₀]
    [MeasurableSpace 𝓣₀] [MeasurableSingletonClass 𝓣₀] [MeasurableSpace 𝓦]
    {Θ : Ω → 𝓣₀} {W : Ω → 𝓦} {q : 𝓦 → PMF 𝓣₀} (hΘ : Measurable Θ) (hW : Measurable W)
    (hq : IsMeasurablePredictor q) :
    Measurable fun ω ↦ (-ENNReal.log (q (W ω) (Θ ω))).toENNReal := by
  classical let _ := Fintype.ofFinite 𝓣₀
  have hm : Measurable (fun x : ℝ≥0∞ ↦ (-ENNReal.log x).toENNReal) := by fun_prop
  rw [show (fun ω ↦ (-ENNReal.log (q (W ω) (Θ ω))).toENNReal) = fun ω ↦ ∑ θ : 𝓣₀,
      (Θ ⁻¹' {θ}).indicator (fun ω' ↦ (-ENNReal.log (q (W ω') θ)).toENNReal) ω by
    ext ω; symm; rw [Finset.sum_eq_single (Θ ω)] <;>
      [simp; exact fun _ _ h ↦ Set.indicator_of_notMem (by simpa using h.symm) _;
       exact fun h ↦ absurd (Finset.mem_univ _) h]]
  exact Finset.measurable_sum Finset.univ fun θ _ ↦
    ((hm.comp (isMeasurablePredictor_iff.1 hq θ)).comp hW).indicator
      (hΘ (measurableSet_singleton θ))

private lemma bayesLogLoss_map_measurePreserving' {Ω Ω' 𝓣 𝓦 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [Finite 𝓣] [MeasurableSpace 𝓣] [MeasurableSingletonClass 𝓣]
    [MeasurableSpace 𝓦] {μ : Measure Ω} {ν : Measure Ω'} {φ : Ω → Ω'}
    (hφ : MeasurePreserving φ μ ν) {Θ : Ω' → 𝓣} {W : Ω' → 𝓦}
    (hΘ : Measurable Θ) (hW : Measurable W) :
    bayesLogLoss μ (Θ ∘ φ) (W ∘ φ) = bayesLogLoss ν Θ W := by
  classical
  let _ := Fintype.ofFinite 𝓣
  rw [bayesLogLoss_def, bayesLogLoss_def]; congr 1
  refine iInf_congr fun q ↦ iInf_congr fun hq ↦ ?_
  rw [expectedLogLossENNReal_def, expectedLogLossENNReal_def]; congr 1
  exact hφ.lintegral_comp (measurable_negLog_eval' hΘ hW hq)

/-- Exact information-gain identity (`eq:gain-Iver-app` in `thm:score-achievability`): for any
decoupled claim channel and any deterministic measurable screening-based rule $S = g(Z^K)$,
$\mathrm{H}(\Theta) - D(K, B) = I_{\mathrm{ver}} \sum_{i=1}^K \mathbb{P}(S_i = 1, T_i = 1)$. -/
theorem entropyBits_sub_policyBayesRisk_eq_verifInfo_mul_hits {Ω 𝓣₀ 𝓩 𝓥 : Type*}
    [MeasurableSpace Ω] [Fintype 𝓣₀] [MeasurableSpace 𝓣₀] [MeasurableSingletonClass 𝓣₀]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] {K B : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin K → Ω → 𝓣₀} {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥}
    {S : Ω → Fin K → Bool} {p J Iver : ℝ} (hch : IsDecoupledClaimChannel P Θ T Z V p J Iver)
    (hpol : IsBudgetPolicy B P (fun ω i ↦ Θ i ω) T Z V (fun _ : Ω ↦ ()) S)
    (hS_det : ∃ g : (Fin K → 𝓩) → Fin K → Bool, Measurable g ∧ ∀ ω, S ω = g (fun i ↦ Z i ω)) :
    entropyBits (fun ω i ↦ Θ i ω) P - policyBayesRisk P (fun ω i ↦ Θ i ω) T Z V S =
      Iver * ∑ i : Fin K, P.real {ω | S ω i = true ∧ T i ω = true} := by
  classical
  have hle := entropyBits_sub_policyBayesRisk_le_verifInfo_mul_hits hch.toIsHaystackChannel hpol
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have h_ent0 : entropyBits (fun ω (i : Fin 0) ↦ Θ i ω) P = 0 := by
      have hconst : (fun ω (i : Fin 0) ↦ Θ i ω) = fun _ ↦ Fin.elim0 :=
        funext fun _ ↦ funext fun i ↦ Fin.elim0 i
      rw [hconst, entropyBits_const]
    have h_risk_nn : 0 ≤ policyBayesRisk P (fun ω (i : Fin 0) ↦ Θ i ω) T Z V S := by
      rw [policyBayesRisk_def]; exact bayesLogLoss_nonneg _ _ _
    have h_risk_le : policyBayesRisk P (fun ω (i : Fin 0) ↦ Θ i ω) T Z V S ≤ 0 := by
      rw [policyBayesRisk_def]
      exact (bayesLogLoss_le_entropyBits P (measurable_pi_iff.2 hch.measurable_claim) _).trans_eq
        h_ent0
    have h_risk0 : policyBayesRisk P (fun ω (i : Fin 0) ↦ Θ i ω) T Z V S = 0 :=
      le_antisymm h_risk_le h_risk_nn
    simp [h_ent0, h_risk0]
  have _ : Nonempty 𝓣₀ := ⟨Θ ⟨0, hK⟩ (nonempty_of_isProbabilityMeasure P).some⟩
  rcases hS_det with ⟨g, hg, hSg⟩
  let W : Ω → (Fin K → 𝓩) × (Fin K → Option (Bool × 𝓥)) := fun ω ↦
    (fun i ↦ Z i ω, policyTranscript (S ω) (T · ω) (V · ω))
  let q_i (i : Fin K) (w : (Fin K → 𝓩) × (Fin K → Option (Bool × 𝓥))) : PMF 𝓣₀ :=
    Option.elim (w.2 i) (priorPMF P (Θ i) (hch.measurable_claim i)) fun tv ↦
      if tv.1 then bayesPosterior (ProbabilityTheory.cond P {ω | T i ω = true}) (Θ i) (V i) tv.2
      else priorPMF P (Θ i) (hch.measurable_claim i)
  have hq_i : ∀ i : Fin K, IsMeasurablePredictor (q_i i) := fun i ↦
    isMeasurablePredictor_iff.2 fun θ ↦ by
      have hf : Measurable fun opt : Option (Bool × 𝓥) ↦ (Option.elim opt
          (priorPMF P (Θ i) (hch.measurable_claim i)) fun tv ↦ if tv.1 then bayesPosterior
            (ProbabilityTheory.cond P {ω | T i ω = true}) (Θ i) (V i) tv.2
          else priorPMF P (Θ i) (hch.measurable_claim i)) θ := by
        rw [Option.measurable_iff,
          show (fun x : Bool × 𝓥 ↦ ((some x).elim (priorPMF P (Θ i) (hch.measurable_claim i))
              fun tv ↦ if tv.1 = true then bayesPosterior (ProbabilityTheory.cond P
                {ω | T i ω = true}) (Θ i) (V i) tv.2
              else priorPMF P (Θ i) (hch.measurable_claim i)) θ) = fun tv ↦ if tv.1 = true then
                bayesPosterior (ProbabilityTheory.cond P {ω | T i ω = true}) (Θ i) (V i) tv.2 θ
              else priorPMF P (Θ i) (hch.measurable_claim i) θ by ext ⟨b, _⟩; cases b <;> rfl]
        exact ((isMeasurablePredictor_iff.1
          (isMeasurablePredictor_bayesPosterior _ (Θ i) (V i)) θ).comp measurable_snd).ite
          (measurable_fst (measurableSet_singleton true)) measurable_const
      exact hf.comp ((measurable_pi_apply i).comp measurable_snd)
  let q (w : (Fin K → 𝓩) × (Fin K → Option (Bool × 𝓥))) : PMF (Fin K → 𝓣₀) :=
    PMF.pi fun i ↦ q_i i w
  have hq : IsMeasurablePredictor q := isMeasurablePredictor_iff.2 fun θ_vec ↦ by
    simp_rw [q, PMF.pi_apply]
    exact Finset.measurable_prod Finset.univ fun i _ ↦
      isMeasurablePredictor_iff.1 (hq_i i) (θ_vec i)
  have hmS : Measurable S := by
    rw [show S = fun ω ↦ g (fun i ↦ Z i ω) from funext hSg]
    exact hg.comp (measurable_pi_iff.2 hch.measurable_screen)
  have hmW : Measurable W :=
    (measurable_pi_iff.2 hch.measurable_screen).prodMk (measurable_pi_iff.2 fun i ↦ by
      rw [show (fun ω ↦ policyTranscript (S ω) (T · ω) (V · ω) i) =
          Set.piecewise {ω | S ω i = true} (fun ω ↦ some (T i ω, V i ω)) (fun _ ↦ none) by
        ext ω; by_cases hs : S ω i = true <;> simp [verifTranscript_def, hs]]
      exact Measurable.piecewise (((measurable_pi_apply i).comp hmS) (measurableSet_singleton true))
        (Option.measurable_some.comp ((hch.measurable_type i).prodMk (hch.measurable_verif i)))
        measurable_const)
  have hcoord : ∀ i : Fin K, 0 ≤ Iver ∧ Iver ≤ entropyBits (Θ i) P ∧
      expectedLogLossENNReal P (Θ i) W (q_i i) =
        ENNReal.ofReal (entropyBits (Θ i) P - P.real {ω | S ω i = true ∧ T i ω = true} * Iver) :=
    fun i ↦ by
      have hPTi : P {ω | T i ω = true} ≠ 0 := fun h0 ↦ by
        have hr : P.real {ω | T i ω = true} = 0 := by simp [measureReal_def, h0]
        linarith [hch.prob_type_true i, hch.hp.1]
      let P₁ := ProbabilityTheory.cond P {ω | T i ω = true}
      have _ := ProbabilityTheory.cond_isProbabilityMeasure hPTi
      obtain ⟨hmapΘ_P₁, hind_ΘV_Z_P₁⟩ := indepFun_theta_verif_screen_cond_true'
        (hch.measurable_claim i) (hch.measurable_type i) (hch.measurable_screen i)
        (hch.measurable_verif i)
        (hch.claims_indep_screen.comp (measurable_pi_apply i) (measurable_pi_apply i))
        (fun θ ↦ (isVerificationChannel_iff.1 (hch.record_verif_channel i).1).2.1 θ true) hPTi
      have hmi_eq : mutualInfoBits (Θ i) (V i) P₁ = Iver := by
        rw [← (hch.record_verif_channel i).2, verifInfo_def]
      have hid_P₁ := entropyBits_sub_bayesLogLoss_eq_mutualInfoBits P₁
        (hch.measurable_claim i) (hch.measurable_verif i)
      have hent_P₁ : entropyBits (Θ i) P₁ = entropyBits (Θ i) P :=
        entropyBits_eq_of_map_eq' P₁ P hmapΘ_P₁
      have hIver_nn : 0 ≤ Iver := hmi_eq ▸ mutualInfoBits_nonneg _ _ _
      have hIver_le : Iver ≤ entropyBits (Θ i) P := by
        linarith [bayesLogLoss_nonneg P₁ (Θ i) (V i)]
      have hloss_P₁ : bayesLogLoss P₁ (Θ i) (V i) = entropyBits (Θ i) P - Iver := by linarith
      let A_T : Set Ω := {ω | S ω i = true ∧ T i ω = true}
      have hmSi := ((measurable_pi_apply i).comp hmS) (measurableSet_singleton true)
      have hmTi := hch.measurable_type i (measurableSet_singleton true)
      have hmAT : MeasurableSet A_T := hmSi.inter hmTi
      have hsplit : expectedLogLossENNReal P (Θ i) W (q_i i) =
          expectedLogLossENNReal (P.restrict A_T) (Θ i) W (q_i i) +
            expectedLogLossENNReal (P.restrict A_Tᶜ) (Θ i) W (q_i i) := by
        have hPsplit : P = P.restrict A_T + P.restrict A_Tᶜ := by
          rw [← Measure.restrict_union disjoint_compl_right hmAT.compl, Set.union_compl_self,
            Measure.restrict_univ]
        conv_lhs => rw [hPsplit]
        rw [expectedLogLossENNReal_def, expectedLogLossENNReal_def, expectedLogLossENNReal_def,
          ← ENNReal.add_div, lintegral_add_measure]
      have hpiece_T : expectedLogLossENNReal (P.restrict A_T) (Θ i) W (q_i i) =
          P A_T * ENNReal.ofReal (entropyBits (Θ i) P - Iver) := by
        by_cases hPAT : P A_T = 0
        · rw [Measure.restrict_eq_zero.2 hPAT, hPAT, zero_mul]; simp [expectedLogLossENNReal_def]
        · have _ := ProbabilityTheory.cond_isProbabilityMeasure hPAT
          let Rest := {j : Fin K // j ≠ i} → 𝓣₀ × Bool × 𝓩 × 𝓥
          let E_i : Ω → Rest := fun ω j ↦ (Θ j.1 ω, T j.1 ω, Z j.1 ω, V j.1 ω)
          have hR_meas : ∀ j, Measurable (fun ω ↦ (Θ j ω, T j ω, Z j ω, V j ω)) := fun j ↦
            (hch.measurable_claim j).prodMk ((hch.measurable_type j).prodMk
              ((hch.measurable_screen j).prodMk (hch.measurable_verif j)))
          have hEi_meas : Measurable E_i := measurable_pi_iff.2 fun j ↦ hR_meas j.1
          have hind_Ei := indepFun_coord_compl hR_meas hch.indep_full_records i
          obtain ⟨_, hind_Ei_P₁⟩ := cond_map_fst_and_indepFun_of_indepFun' hEi_meas (hR_meas i)
            hind_Ei.symm ((measurable_fst.comp measurable_snd) (measurableSet_singleton true))
            (by ext; simp : (fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω)) ⁻¹'
              (Prod.fst ∘ Prod.snd ⁻¹' {true}) = {ω | T i ω = true}) hPTi
          have hind_zeta_P₁ := indepFun_prodMk_right_of_indepFun_pair
            ((hch.measurable_claim i).prodMk (hch.measurable_verif i))
            (hch.measurable_screen i) hEi_meas hind_ΘV_Z_P₁ (hind_Ei_P₁.symm.comp
              ((measurable_fst.prodMk measurable_snd.snd.snd).prodMk measurable_snd.snd.fst)
              measurable_id)
          let zVec : 𝓩 × Rest → Fin K → 𝓩 :=
            fun p j ↦ if hj : j = i then p.1 else (p.2 ⟨j, hj⟩).2.2.1
          have hzVec : Measurable zVec := measurable_pi_iff.2 fun j ↦ by
            by_cases hj : j = i <;> simp only [zVec, hj, ↓reduceDIte]
            · exact measurable_fst
            · exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
                ((measurable_pi_apply (⟨j, hj⟩ : {k : Fin K // k ≠ i})).comp measurable_snd)))
          have hzVec_eq : ∀ ω, zVec (Z i ω, E_i ω) = fun j ↦ Z j ω := fun ω ↦ by
            ext j; dsimp [zVec, E_i]; by_cases hj : j = i <;> simp [hj]
          have hcond_AT : P₁[|{ω | S ω i = true}] = ProbabilityTheory.cond P A_T := by
            change (P[|{ω | T i ω = true}])[|{ω | S ω i = true}] = _
            rw [show {ω | T i ω = true} = T i ⁻¹' {true} from rfl,
              show {ω | S ω i = true} = (fun f : Fin K → Bool ↦ f i) ∘ S ⁻¹' {true} from rfl,
              cond_eq_inter_cond' P hmTi hmSi]
            congr 1; ext; simp [A_T, and_comm]
          have hP₁_AT : P₁ A_T ≠ 0 := by
            change (P[|{ω | T i ω = true}]) A_T ≠ 0
            rw [show {ω | T i ω = true} = T i ⁻¹' {true} from rfl,
              ProbabilityTheory.cond_apply hmTi,
              show T i ⁻¹' {true} ∩ A_T = A_T by ext ω; simp [A_T]]
            exact mul_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top P _)) hPAT
          obtain ⟨hmap_ΘV_AT0, _⟩ := cond_map_fst_and_indepFun_of_indepFun'
            ((hch.measurable_claim i).prodMk (hch.measurable_verif i))
            ((hch.measurable_screen i).prodMk hEi_meas) hind_zeta_P₁
            (((measurable_pi_apply i).comp (hg.comp hzVec)) (measurableSet_singleton true))
            (A := {ω | S ω i = true})
            (by ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply,
              Set.mem_ofPred_eq, hzVec_eq ω, ← hSg ω])
            (fun h0 ↦ hP₁_AT (measure_mono_null (fun _ h ↦ h.1) h0))
          have hmap_ΘV_AT : (ProbabilityTheory.cond P A_T).map (fun ω ↦ (Θ i ω, V i ω)) =
              P₁.map (fun ω ↦ (Θ i ω, V i ω)) := hcond_AT ▸ hmap_ΘV_AT0
          have hg_post := measurable_negLog_eval' (Θ := Prod.fst) (W := Prod.snd) measurable_fst
            measurable_snd (isMeasurablePredictor_bayesPosterior P₁ (Θ i) (V i))
          have hae_ST : ∀ᵐ ω ∂(ProbabilityTheory.cond P A_T), S ω i = true ∧ T i ω = true :=
            ProbabilityTheory.ae_cond_of_forall_mem hmAT (μ := P) fun _ hω ↦ hω
          have heq_P₁ : expectedLogLossENNReal (ProbabilityTheory.cond P A_T) (Θ i) W (q_i i) =
              expectedLogLossENNReal P₁ (Θ i) (V i) (bayesPosterior P₁ (Θ i) (V i)) := by
            rw [expectedLogLossENNReal_def, expectedLogLossENNReal_def]; congr 1
            have hae_post : (fun ω ↦ (-ENNReal.log (q_i i (W ω) (Θ i ω))).toENNReal)
                =ᵐ[ProbabilityTheory.cond P A_T]
                fun ω ↦ (-ENNReal.log (bayesPosterior P₁ (Θ i) (V i) (V i ω) (Θ i ω))).toENNReal :=
              hae_ST.mono fun ω ⟨hSω, hTω⟩ ↦ by simp [q_i, W, P₁, hSω, hTω]
            have hmΘV := (hch.measurable_claim i).prodMk (hch.measurable_verif i)
            rw [lintegral_congr_ae hae_post,
              show (∫⁻ ω, (-ENNReal.log (bayesPosterior P₁ (Θ i) (V i) (V i ω) (Θ i ω))).toENNReal
                  ∂(ProbabilityTheory.cond P A_T)) = ∫⁻ ω, (fun p : 𝓣₀ × 𝓥 ↦
                  (-ENNReal.log (bayesPosterior P₁ (Θ i) (V i) p.2 p.1)).toENNReal) (Θ i ω, V i ω)
                  ∂(ProbabilityTheory.cond P A_T) from rfl,
              ← lintegral_map hg_post hmΘV, hmap_ΘV_AT, lintegral_map hg_post hmΘV]
          rw [expectedLogLossENNReal_restrict_eq_cond' hPAT (measure_ne_top P _), heq_P₁,
            expectedLogLossENNReal_bayesPosterior_eq_ofReal P₁
              (hch.measurable_claim i) (hch.measurable_verif i), hloss_P₁]
      have hpiece_F : expectedLogLossENNReal (P.restrict A_Tᶜ) (Θ i) W (q_i i) =
          P A_Tᶜ * ENNReal.ofReal (entropyBits (Θ i) P) := by
        by_cases hPAFc : P A_Tᶜ = 0
        · rw [Measure.restrict_eq_zero.2 hPAFc, hPAFc, zero_mul]; simp [expectedLogLossENNReal_def]
        · have _ := ProbabilityTheory.cond_isProbabilityMeasure hPAFc
          let TZ : Ω → Fin K → Bool × 𝓩 := fun ω j ↦ (T j ω, Z j ω)
          have hmTZ : Measurable TZ :=
            measurable_pi_iff.2 fun j ↦ (hch.measurable_type j).prodMk (hch.measurable_screen j)
          let B_set : Set (Fin K → Bool × 𝓩) :=
            {q | ¬ (g (fun j ↦ (q j).2) i = true ∧ (q i).1 = true)}
          have hmB : MeasurableSet B_set := by
            have hm1 : MeasurableSet {q : Fin K → Bool × 𝓩 | g (fun j ↦ (q j).2) i = true} :=
              ((measurable_pi_apply i).comp (hg.comp (measurable_pi_iff.2 fun j ↦
                measurable_snd.comp (measurable_pi_apply j)))) (measurableSet_singleton true)
            have hm2 : MeasurableSet {q : Fin K → Bool × 𝓩 | (q i).1 = true} :=
              (measurable_fst.comp (measurable_pi_apply i)) (measurableSet_singleton true)
            exact (hm1.inter hm2).compl
          have hpre_eq : TZ ⁻¹' B_set = A_Tᶜ := by
            ext ω; simp [TZ, B_set, A_T, hSg ω]
          obtain ⟨hmap_Θ_AF, _⟩ := cond_map_fst_and_indepFun_of_indepFun'
            (hch.measurable_claim i) hmTZ
            (hch.claims_indep_screen.comp (measurable_pi_apply i) measurable_id)
            hmB hpre_eq hPAFc
          have hae_not : ∀ᵐ ω ∂(ProbabilityTheory.cond P A_Tᶜ), ¬ (S ω i = true ∧ T i ω = true) :=
            ProbabilityTheory.ae_cond_of_forall_mem hmAT.compl (μ := P) fun _ hω ↦ hω
          have heq_prior : expectedLogLossENNReal (ProbabilityTheory.cond P A_Tᶜ) (Θ i) W (q_i i) =
              expectedLogLossENNReal (ProbabilityTheory.cond P A_Tᶜ) (Θ i) W
                (fun _ ↦ priorPMF P (Θ i) (hch.measurable_claim i)) := by
            rw [expectedLogLossENNReal_def, expectedLogLossENNReal_def]; congr 1
            refine lintegral_congr_ae (hae_not.mono fun ω hnot ↦ ?_)
            have hqi_eq : q_i i (W ω) = priorPMF P (Θ i) (hch.measurable_claim i) := by
              dsimp only [q_i, W, policyTranscript_apply, verifTranscript_def]
              cases hs : S ω i <;> cases ht : T i ω <;> simp_all
            dsimp only; rw [hqi_eq]
          rw [expectedLogLossENNReal_restrict_eq_cond' hPAFc (measure_ne_top P _), heq_prior,
            expectedLogLossENNReal_priorPMF_of_map_eq' P _ (hch.measurable_claim i)
              (hch.measurable_claim i) hmap_Θ_AF W]
      have h_add_eq : P A_T * ENNReal.ofReal (entropyBits (Θ i) P - Iver) +
          P A_Tᶜ * ENNReal.ofReal (entropyBits (Θ i) P) =
          ENNReal.ofReal (entropyBits (Θ i) P - P.real A_T * Iver) := by
        have hP_sum : P.real A_T + P.real A_Tᶜ = 1 := by
          have := congrArg ENNReal.toReal (measure_add_measure_compl (μ := P) hmAT)
          rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _), measure_univ,
            ENNReal.toReal_one] at this
          exact this
        have h1 : P A_T = ENNReal.ofReal (P.real A_T) :=
          (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
        have h2 : P A_Tᶜ = ENNReal.ofReal (P.real A_Tᶜ) :=
          (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
        have h_sub_nn : 0 ≤ entropyBits (Θ i) P - Iver := sub_nonneg.2 hIver_le
        have hH_nn : 0 ≤ entropyBits (Θ i) P := entropyBits_nonneg P (Θ i)
        rw [h1, h2, ← ENNReal.ofReal_mul measureReal_nonneg,
          ← ENNReal.ofReal_mul measureReal_nonneg,
          ← ENNReal.ofReal_add (mul_nonneg measureReal_nonneg h_sub_nn)
            (mul_nonneg measureReal_nonneg hH_nn)]
        congr 1; nlinarith
      exact ⟨hIver_nn, hIver_le, by rw [hsplit, hpiece_T, hpiece_F, h_add_eq]⟩
  have hloss_q : expectedLogLossENNReal P (fun ω i ↦ Θ i ω) W q =
      ENNReal.ofReal (entropyBits (fun ω i ↦ Θ i ω) P -
        Iver * ∑ i : Fin K, P.real {ω | S ω i = true ∧ T i ω = true}) := by
    have hpt : ∀ ω : Ω, (-ENNReal.log (q (W ω) (fun i ↦ Θ i ω))).toENNReal =
        ∑ i : Fin K, (-ENNReal.log (q_i i (W ω) (Θ i ω))).toENNReal := fun ω ↦ by
      simp_rw [q, PMF.pi_apply]
      exact toENNReal_neg_log_prod Finset.univ (fun i ↦ q_i i (W ω) (Θ i ω))
        fun i _ ↦ PMF.coe_le_one _ _
    have hm_term : ∀ i : Fin K, Measurable fun ω ↦ (-ENNReal.log (q_i i (W ω) (Θ i ω))).toENNReal :=
      fun i ↦ measurable_negLog_eval' (hch.measurable_claim i) hmW (hq_i i)
    have hsum_eq : expectedLogLossENNReal P (fun ω i ↦ Θ i ω) W q =
        ∑ i : Fin K, expectedLogLossENNReal P (Θ i) W (q_i i) := by
      simp_rw [expectedLogLossENNReal_def, hpt]
      rw [lintegral_finsetSum Finset.univ fun i _ ↦ hm_term i, ENNReal.sum_div]
    have hterm_nn : ∀ i : Fin K,
        0 ≤ entropyBits (Θ i) P - P.real {ω | S ω i = true ∧ T i ω = true} * Iver := fun i ↦ by
      rcases hcoord i with ⟨hI0, hIH, _⟩
      have hP1 : P.real {ω | S ω i = true ∧ T i ω = true} ≤ 1 :=
        measureReal_le_one
      nlinarith
    rw [hsum_eq]
    simp_rw [fun i ↦ (hcoord i).2.2]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hterm_nn i, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← entropyBits_pi_eq_sum P hch.measurable_claim hch.indep_claims]
    congr 1; ring
  have hge : Iver * ∑ i : Fin K, P.real {ω | S ω i = true ∧ T i ω = true} ≤
      entropyBits (fun ω i ↦ Θ i ω) P - policyBayesRisk P (fun ω i ↦ Θ i ω) T Z V S := by
    have hbayes_le := bayesLogLoss_le_toReal_expectedLogLossENNReal P (fun ω i ↦ Θ i ω) W hq
      (hloss_q ▸ ENNReal.ofReal_ne_top)
    rw [hloss_q] at hbayes_le
    have hdiff_nn : 0 ≤ entropyBits (fun ω i ↦ Θ i ω) P -
        Iver * ∑ i : Fin K, P.real {ω | S ω i = true ∧ T i ω = true} := by
      have hterm_nn : ∀ i : Fin K,
          0 ≤ entropyBits (Θ i) P - P.real {ω | S ω i = true ∧ T i ω = true} * Iver := fun i ↦ by
        rcases hcoord i with ⟨hI0, hIH, _⟩
        nlinarith [measureReal_le_one (μ := P) (s := {ω | S ω i = true ∧ T i ω = true})]
      have hsum_nn := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hterm_nn i
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← entropyBits_pi_eq_sum P hch.measurable_claim hch.indep_claims] at hsum_nn
      linarith
    rw [ENNReal.toReal_ofReal hdiff_nn] at hbayes_le
    rw [policyBayesRisk_def]
    linarith
  exact le_antisymm hle hge

/-- Exact information gain of the canonical top-$B$ score policy `topBScorePolicy` under
`IsDecoupledClaimChannel` (`eq:gain-Iver-app`):
$\mathrm{H}(\Theta) - D(K, B) =
I_{\mathrm{ver}} \sum_{i=1}^K \mathbb{P}(S_i^{\mathrm{top}} = 1, T_i = 1)$. -/
theorem entropyBits_sub_policyBayesRisk_topBScorePolicy {Ω 𝓣₀ 𝓩 𝓥 : Type*}
    [MeasurableSpace Ω] [Fintype 𝓣₀] [MeasurableSpace 𝓣₀] [MeasurableSingletonClass 𝓣₀]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] {K B : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin K → Ω → 𝓣₀} {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥}
    {p J Iver : ℝ} (hch : IsDecoupledClaimChannel P Θ T Z V p J Iver) :
    entropyBits (fun ω i ↦ Θ i ω) P -
        policyBayesRisk P (fun ω i ↦ Θ i ω) T Z V (topBScorePolicy B P T Z) =
      Iver * ∑ i : Fin K, P.real {ω | topBScorePolicy B P T Z ω i = true ∧ T i ω = true} :=
  entropyBits_sub_policyBayesRisk_eq_verifInfo_mul_hits hch
    (isBudgetPolicy_topBScorePolicy B P (fun ω i ↦ Θ i ω) T Z V)
    ⟨fun z ↦ topBMask B (fun i ↦ bayesScore P (T i) (Z i) (z i)),
      (measurable_topBMask B K).comp (measurable_pi_iff.2 fun i ↦
        (measurable_bayesScore P (T i) (Z i)).comp (measurable_pi_apply i)),
      fun _ ↦ topBScorePolicy_def B P T Z ▸ rfl⟩

/-- Canonical randomized kernel representation of `topBScorePolicy B P T Z` attains the exact
same Bayes log-loss under `kernelBayesRisk`. -/
theorem kernelBayesRisk_topBScorePolicy_eq {Ω 𝓣 𝓩 𝓥 : Type*} [MeasurableSpace Ω] [Finite 𝓣]
    [MeasurableSpace 𝓣] [MeasurableSingletonClass 𝓣] [MeasurableSpace 𝓩] [MeasurableSpace 𝓥]
    {K B : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] {Θ : Ω → 𝓣} {T : Fin K → Ω → Bool}
    {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥} (hΘ : Measurable Θ)
    (hT : ∀ i, Measurable (T i)) (hZ : ∀ i, Measurable (Z i)) (hV : ∀ i, Measurable (V i)) :
    let π_top : (Fin K → 𝓩) → PMF (Fin K → Bool) :=
      fun z ↦ PMF.pure (topBMask B (fun i ↦ bayesScore P (T i) (Z i) (z i)))
    IsRandomizedBudgetKernel B π_top ∧
      ∀ hπ : ∀ s, Measurable (fun z ↦ π_top z s),
        kernelBayesRisk P Θ T Z hZ V π_top hπ =
          policyBayesRisk P Θ T Z V (topBScorePolicy B P T Z) := by
  classical
  let g : (Fin K → 𝓩) → Fin K → Bool :=
    fun z ↦ topBMask B (fun i ↦ bayesScore P (T i) (Z i) (z i))
  have hg : Measurable g := (measurable_topBMask B K).comp
    (measurable_pi_iff.2 fun i ↦
      (measurable_bayesScore P (T i) (Z i)).comp (measurable_pi_apply i))
  let π_top : (Fin K → 𝓩) → PMF (Fin K → Bool) := fun z ↦ PMF.pure (g z)
  have hπ_top : IsRandomizedBudgetKernel B π_top :=
    ⟨fun s ↦ by
        rw [show (fun z ↦ π_top z s) = fun z ↦ if g z = s then (1 : ℝ≥0∞) else 0 by
          ext z; simp [π_top, PMF.pure_apply, eq_comm]]
        exact measurable_const.ite (hg (measurableSet_singleton s)) measurable_const,
      fun z s hs ↦ by
        have hgs : s = g z := by
          by_contra hne; exact hs (by simp [π_top, PMF.pure_apply, hne])
        subst hgs; exact sum_topBMask_le B _⟩
  refine ⟨hπ_top, fun hπ ↦ ?_⟩
  let φ : Ω → Ω × (Fin K → Bool) := fun ω ↦ (ω, topBScorePolicy B P T Z ω)
  have hmS : Measurable (topBScorePolicy B P T Z) := by
    rw [topBScorePolicy_def]
    exact hg.comp (measurable_pi_iff.2 hZ)
  have hmφ : Measurable φ := measurable_id.prodMk hmS
  have hφ_mp : MeasurePreserving φ P (P ⊗ₘ selectionMarkovKernel Z hZ π_top hπ) := by
    refine ⟨hmφ, Measure.ext_prod fun {A C} hA hC ↦ ?_⟩
    rw [Measure.map_apply hmφ (hA.prod hC),
      Measure.compProd_apply_prod hA hC,
      show φ ⁻¹' (A ×ˢ C) = A ∩ (topBScorePolicy B P T Z) ⁻¹' C by ext ω; simp [φ]]
    have hcongr : ∀ ω : Ω, selectionMarkovKernel Z hZ π_top hπ ω C =
        ((topBScorePolicy B P T Z) ⁻¹' C).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := fun ω ↦ by
      rw [selectionMarkovKernel_apply, show π_top (fun i ↦ Z i ω) =
        PMF.pure (topBScorePolicy B P T Z ω) by rw [topBScorePolicy_def],
        PMF.toMeasure_pure]
      by_cases hω : topBScorePolicy B P T Z ω ∈ C <;> simp [hω]
    simp_rw [hcongr]
    rw [setLIntegral_indicator (hmS hC), setLIntegral_one, Set.inter_comm]
  have hmW : Measurable (fun q : Ω × (Fin K → Bool) ↦
      (fun i ↦ Z i q.1, policyTranscript q.2 (T · q.1) (V · q.1))) :=
    (measurable_pi_iff.2 fun i ↦ (hZ i).comp measurable_fst).prodMk
      (measurable_pi_iff.2 fun i ↦ by
        have heq : (fun q : Ω × (Fin K → Bool) ↦ policyTranscript q.2 (T · q.1) (V · q.1) i) =
            fun q ↦ if q.2 i = true then some (T i q.1, V i q.1) else none := funext fun q ↦ by
          simp [policyTranscript_apply, verifTranscript_def]
        rw [heq]
        exact Measurable.ite
          (show MeasurableSet ((fun q : Ω × (Fin K → Bool) ↦ q.2 i) ⁻¹' {true}) from
            ((measurable_pi_apply i).comp measurable_snd) (measurableSet_singleton true))
          (Option.measurable_some.comp (((hT i).comp measurable_fst).prodMk
            ((hV i).comp measurable_fst)))
          measurable_const)
  rw [kernelBayesRisk_def, policyBayesRisk_def, policyBayesRisk_def]
  exact (bayesLogLoss_map_measurePreserving' hφ_mp (hΘ.comp measurable_fst) hmW).symm

/-- Minimum Bayes log-loss $D^\star(K, B)$ over all randomized $(K, B)$-budget kernels is at most
the Bayes log-loss achieved by the deterministic top-$B$ score policy `topBScorePolicy B P T Z`
(`cor:tight-sqrt`). -/
theorem minBayesRisk_le_topBScorePolicy {Ω 𝓣 𝓩 𝓥 : Type*} [MeasurableSpace Ω] [Finite 𝓣]
    [MeasurableSpace 𝓣] [MeasurableSingletonClass 𝓣] [MeasurableSpace 𝓩] [MeasurableSpace 𝓥]
    {K : ℕ} (B : ℕ) (P : Measure Ω) [IsProbabilityMeasure P] {Θ : Ω → 𝓣}
    {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥}
    (hΘ : Measurable Θ) (hT : ∀ i, Measurable (T i)) (hZ : ∀ i, Measurable (Z i))
    (hV : ∀ i, Measurable (V i)) :
    minBayesRisk B P Θ T Z hZ V ≤ policyBayesRisk P Θ T Z V (topBScorePolicy B P T Z) := by
  let π_top : (Fin K → 𝓩) → PMF (Fin K → Bool) :=
    fun z ↦ PMF.pure (topBMask B (fun i ↦ bayesScore P (T i) (Z i) (z i)))
  obtain ⟨hπ_top, hker_eq⟩ := kernelBayesRisk_topBScorePolicy_eq (B := B) P hΘ hT hZ hV
  have hbdd : BddBelow {r : ℝ | ∃ (π : (Fin K → 𝓩) → PMF (Fin K → Bool))
      (h : IsRandomizedBudgetKernel B π), r = kernelBayesRisk P Θ T Z hZ V π h.measurable_pmf} :=
    ⟨0, by rintro r ⟨π, h, rfl⟩; rw [kernelBayesRisk_def, policyBayesRisk_def]
           exact bayesLogLoss_nonneg _ _ _⟩
  rw [minBayesRisk_def, ← hker_eq hπ_top.measurable_pmf]
  exact csInf_le hbdd ⟨π_top, hπ_top, rfl⟩

end DecoupledGainAndKernelComparison

end Papers.arxiv_2602_09127

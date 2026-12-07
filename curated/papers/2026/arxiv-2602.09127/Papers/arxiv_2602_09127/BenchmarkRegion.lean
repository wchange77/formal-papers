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

public import Papers.arxiv_2602_09127.BenchmarkModel

/-!
# Tight Tradeoff Between Benchmark Risk and Verification Resource

Exact finite-$(K, B)$ converse and achievability characterizations of the benchmark risk-resource
region (`thm:tight-region`, `eq:Dstar-finite`) in Lei You, *Epistemic Throughput: Fundamental Limits
of Attention-Constrained Inference* (`arXiv:2602.09127v1`).

## Main declarations

- `Papers.arxiv_2602_09127.tight_region_converse_ennreal`, `tight_region_converse`,
  `tight_region_achievable_ennreal`, `tight_region_achievable`, `benchmarkOptRisk_nonneg`,
  `isAchievableBenchmarkTriple_iff`: exact converse and achievability for $\bar{D}^\star(K, B)$
  and equivalence characterizing achievable triples $(K, B, D)$.

## Source correspondence

- `sections/tight_region.tex`: tight region `\label{thm:tight-region}` and
  `\label{eq:Dstar-finite}`.
- `sections/appendices.tex` (lines 620–651): proof of `\label{thm:tight-region}`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide source notes.
-/

public section

namespace Papers.arxiv_2602_09127

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Tight tradeoff between benchmark risk and verification resource -/

section TightBenchmarkRegion

private abbrev BmObs (K : ℕ) (𝓩 𝓥 : Type*) : Type _ :=
  (Fin K → 𝓩) × (Fin K → Bool) × (Fin K → Option (Bool × 𝓥))

private lemma cond_eq_inter_cond {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (ProbabilityTheory.cond P A)[|B] = ProbabilityTheory.cond P (A ∩ B) :=
  ProbabilityTheory.cond_cond_eq_cond_inter hA hB P

private lemma entropyBits_eq_of_map_eq {Ω₁ Ω₂ 𝓣₀ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [Fintype 𝓣₀] [MeasurableSpace 𝓣₀] (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)
    {X₁ : Ω₁ → 𝓣₀} {X₂ : Ω₂ → 𝓣₀} (h : P₁.map X₁ = P₂.map X₂) :
    entropyBits X₁ P₁ = entropyBits X₂ P₂ := by
  rw [entropyBits_def, entropyBits_def, shannonEntropyRVReal_def, shannonEntropyRVReal_def, h]

private lemma expectedLogLossENNReal_priorPMF_of_map_eq {Ω₁ Ω₂ 𝓣₀ 𝓦 : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [Fintype 𝓣₀] [MeasurableSpace 𝓣₀] [MeasurableSingletonClass 𝓣₀]
    (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (P₂ : Measure Ω₂)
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

private lemma measurable_negLog_pred {Ω 𝓣₀ 𝓦 : Type*} [MeasurableSpace Ω] [Finite 𝓣₀]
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

private lemma cond_map_fst_and_indepFun_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω]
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

private lemma indepFun_theta_verif_screen_cond_true {Ω 𝓣₀ 𝓩 𝓥 : Type*} [MeasurableSpace Ω]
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
  obtain ⟨hmapΘ, hind_TZ₁⟩ := cond_map_fst_and_indepFun_of_indepFun hΘ (hT.prodMk hZ) hind_TZ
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
        rw [show P₁ = P[|T ⁻¹' {true}] from rfl, cond_eq_inter_cond P hmT hmΘ]; congr 1; ext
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

private lemma expectedLogLossENNReal_bayesPosterior_le_of_indepFun {Ω 𝓣₀ 𝓥 𝓧 : Type*}
    [MeasurableSpace Ω] [Fintype 𝓣₀] [Nonempty 𝓣₀] [MeasurableSpace 𝓣₀]
    [MeasurableSingletonClass 𝓣₀] [MeasurableSpace 𝓥] [MeasurableSpace 𝓧]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Θ : Ω → 𝓣₀} {V : Ω → 𝓥} {ζ : Ω → 𝓧}
    {q : 𝓥 × 𝓧 → PMF 𝓣₀} (hΘ : Measurable Θ) (hV : Measurable V) (hζ : Measurable ζ)
    (hind : IndepFun (fun ω ↦ (Θ ω, V ω)) ζ μ) (hq : IsMeasurablePredictor q) :
    expectedLogLossENNReal μ Θ V (bayesPosterior μ Θ V) ≤
      expectedLogLossENNReal μ Θ (fun ω ↦ (V ω, ζ ω)) q := by
  let F : (𝓣₀ × 𝓥) × 𝓧 → ℝ≥0∞ := fun p ↦ (-ENNReal.log (q (p.1.2, p.2) p.1.1)).toENNReal
  have hF := measurable_negLog_pred (Θ := fun p : (𝓣₀ × 𝓥) × 𝓧 ↦ p.1.1)
    (W := fun p : (𝓣₀ × 𝓥) × 𝓧 ↦ (p.1.2, p.2))
    measurable_fst.fst (measurable_fst.snd.prodMk measurable_snd) hq
  have hlint : (∫⁻ ω, (-ENNReal.log (q (V ω, ζ ω) (Θ ω))).toENNReal ∂μ) =
      ∫⁻ x, (∫⁻ ω, (-ENNReal.log (q (V ω, x) (Θ ω))).toENNReal ∂μ) ∂(μ.map ζ) := by
    change (∫⁻ ω, F ((Θ ω, V ω), ζ ω) ∂μ) = _
    rw [← lintegral_map hF ((hΘ.prodMk hV).prodMk hζ),
      (indepFun_iff_map_prod_eq_prod_map_map (hΘ.prodMk hV).aemeasurable hζ.aemeasurable).1 hind,
      lintegral_prod_symm F hF.aemeasurable]
    exact lintegral_congr fun x ↦
      lintegral_map (hF.comp (measurable_id.prodMk measurable_const)) (hΘ.prodMk hV)
  have hlog0 : ENNReal.ofReal (Real.log 2) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by norm_num))).ne'
  rw [expectedLogLossENNReal_def μ Θ V (bayesPosterior μ Θ V),
    expectedLogLossENNReal_def μ Θ (fun ω ↦ (V ω, ζ ω)) q, hlint]
  refine ENNReal.div_le_div_right ?_ _
  rw [show (∫⁻ ω, (-ENNReal.log (bayesPosterior μ Θ V (V ω) (Θ ω))).toENNReal ∂μ) =
      ∫⁻ _ : 𝓧, (∫⁻ ω, (-ENNReal.log (bayesPosterior μ Θ V (V ω) (Θ ω))).toENNReal ∂μ)
        ∂(μ.map ζ) by rw [lintegral_const, measure_univ, mul_one]]
  refine lintegral_mono fun x ↦ ?_
  have hqx : IsMeasurablePredictor (fun v : 𝓥 ↦ q (v, x)) := isMeasurablePredictor_iff.2 fun θ ↦
    (isMeasurablePredictor_iff.1 hq θ).comp (measurable_id.prodMk measurable_const)
  have hle := expectedLogLossENNReal_bayesPosterior_le μ hΘ hV hqx
  rw [expectedLogLossENNReal_def, expectedLogLossENNReal_def] at hle
  have hmul := mul_le_mul_right hle (ENNReal.ofReal (Real.log 2))
  rwa [ENNReal.mul_div_cancel hlog0 ENNReal.ofReal_ne_top,
    ENNReal.mul_div_cancel hlog0 ENNReal.ofReal_ne_top] at hmul

private lemma expectedLogLossENNReal_restrict_bayesPosterior_le {Ω 𝓣₀ 𝓩 𝓥 : Type*}
    [MeasurableSpace Ω] [Fintype 𝓣₀] [Nonempty 𝓣₀] [MeasurableSpace 𝓣₀]
    [MeasurableSingletonClass 𝓣₀] [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] {K : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Θ : Fin K → Ω → 𝓣₀} {T : Fin K → Ω → Bool}
    {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥} {S : Ω → Fin K → Bool}
    (hΘ : ∀ j, Measurable (Θ j)) (hT : ∀ j, Measurable (T j))
    (hZ : ∀ j, Measurable (Z j)) (hV : ∀ j, Measurable (V j)) (hS : Measurable S)
    (i : Fin K) {q : BmObs K 𝓩 𝓥 → PMF 𝓣₀} (hq : IsMeasurablePredictor q) :
    expectedLogLossENNReal (P.restrict {ω | S ω i = true}) (Θ i) (benchmarkObs T Z V S)
        (bayesPosterior P (Θ i) (benchmarkObs T Z V S)) ≤
      expectedLogLossENNReal (P.restrict {ω | S ω i = true}) (Θ i) (benchmarkObs T Z V S) q := by
  let W := benchmarkObs T Z V S; have hW := measurable_benchmarkObs hT hZ hV hS
  let bp := bayesPosterior P (Θ i) W
  let q' : BmObs K 𝓩 𝓥 → PMF 𝓣₀ := fun w ↦ if w.2.1 i then q w else bp w
  have hq' : IsMeasurablePredictor q' := isMeasurablePredictor_iff.2 fun θ ↦ by
    have hmSi : Measurable (fun w : BmObs K 𝓩 𝓥 ↦ w.2.1 i) :=
      (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
    rw [show (fun w : BmObs K 𝓩 𝓥 ↦ q' w θ) = fun w ↦ if w.2.1 i = true then q w θ else bp w θ
      by ext w; dsimp [q']; cases w.2.1 i <;> rfl]
    exact (isMeasurablePredictor_iff.1 hq θ).ite (hmSi (measurableSet_singleton true))
      (isMeasurablePredictor_iff.1 (isMeasurablePredictor_bayesPosterior P (Θ i) W) θ)
  have hmT := ((measurable_pi_apply i).comp hS) (measurableSet_singleton true)
  have hmF := ((measurable_pi_apply i).comp hS) (measurableSet_singleton false)
  have hPsplit : P = P.restrict {ω | S ω i = true} + P.restrict {ω | S ω i = false} := by
    have hdisj : Disjoint {ω | S ω i = true} {ω | S ω i = false} := Set.disjoint_left.2
      fun _ (h1 : S _ i = true) (h2 : S _ i = false) ↦ Bool.false_ne_true (h2.symm.trans h1)
    rw [← Measure.restrict_union hdisj hmF, show {ω | S ω i = true} ∪ {ω | S ω i = false} =
      Set.univ by ext ω; cases S ω i <;> simp, Measure.restrict_univ]
  have hsplit : ∀ r, expectedLogLossENNReal P (Θ i) W r =
      expectedLogLossENNReal (P.restrict {ω | S ω i = true}) (Θ i) W r +
        expectedLogLossENNReal (P.restrict {ω | S ω i = false}) (Θ i) W r := fun r ↦ by
    conv_lhs => rw [hPsplit]
    rw [expectedLogLossENNReal_def, expectedLogLossENNReal_def, expectedLogLossENNReal_def,
      ← ENNReal.add_div, lintegral_add_measure]
  have hle := expectedLogLossENNReal_bayesPosterior_le P (hΘ i) hW hq'
  rw [hsplit bp, hsplit q', show expectedLogLossENNReal (P.restrict {ω | S ω i = true}) (Θ i) W q'
      = expectedLogLossENNReal (P.restrict {ω | S ω i = true}) (Θ i) W q by
      rw [expectedLogLossENNReal_def, expectedLogLossENNReal_def]; congr 1
      exact setLIntegral_congr_fun hmT fun _ (h : S _ i = true) ↦ by simp [q', W, h],
    show expectedLogLossENNReal (P.restrict {ω | S ω i = false}) (Θ i) W q' =
      expectedLogLossENNReal (P.restrict {ω | S ω i = false}) (Θ i) W bp by
      rw [expectedLogLossENNReal_def, expectedLogLossENNReal_def]; congr 1
      exact setLIntegral_congr_fun hmF fun _ (h : S _ i = false) ↦ by simp [q', W, h]] at hle
  exact (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top
    (expectedLogLossENNReal_bayesPosterior_ne_top P (hΘ i) hW)
    ((hsplit bp).symm ▸ le_add_self))).1 hle

private lemma expectedLogLossENNReal_restrict_eq_cond {Ω 𝓣₀ 𝓦 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A : Set Ω} (hPA : P A ≠ 0) (hPA_top : P A ≠ ⊤) (Θ : Ω → 𝓣₀) (W : Ω → 𝓦)
    (r : 𝓦 → PMF 𝓣₀) :
    expectedLogLossENNReal (P.restrict A) Θ W r =
      P A * expectedLogLossENNReal (ProbabilityTheory.cond P A) Θ W r := by
  rw [expectedLogLossENNReal_def, expectedLogLossENNReal_def, ProbabilityTheory.cond,
    lintegral_smul_measure, smul_eq_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    mul_left_comm (P A), ← mul_assoc (P A), ENNReal.mul_inv_cancel hPA hPA_top, one_mul]

private lemma entropy_cond_true_and_Iver_le {Ω 𝓣₀ 𝓩 𝓥 : Type*} [MeasurableSpace Ω]
    [Fintype 𝓣₀] [MeasurableSpace 𝓣₀] [MeasurableSingletonClass 𝓣₀]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] {K B : ℕ}
    (hB1 : 1 ≤ B) (hBK : B ≤ K) {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin K → Ω → 𝓣₀} {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥}
    {v₀ : 𝓥} {p J Iver : ℝ} (hch : IsBenchmarkChannel P Θ T Z V v₀ p J Iver) :
    let i₀ : Fin K := ⟨0, lt_of_lt_of_le Nat.zero_lt_one (hB1.trans hBK)⟩
    0 ≤ Iver ∧ Iver ≤ entropyBits (Θ i₀) P := by
  intro i₀
  have hPT0 : P {ω | T i₀ ω = true} ≠ 0 := fun h0 ↦ by
    have hr : P.real {ω | T i₀ ω = true} = 0 := by simp [measureReal_def, h0]
    linarith [hch.prob_type_true i₀, hch.hp.1]
  let P₁ := ProbabilityTheory.cond P {ω | T i₀ ω = true}
  have _ := ProbabilityTheory.cond_isProbabilityMeasure hPT0
  obtain ⟨hmapΘ, _⟩ := cond_map_fst_and_indepFun_of_indepFun (hch.measurable_claim i₀)
    ((hch.measurable_type i₀).prodMk (hch.measurable_screen i₀))
    (hch.claims_indep_screen.comp (measurable_pi_apply i₀) (measurable_pi_apply i₀))
    ((measurableSet_singleton true).prod MeasurableSet.univ)
    (by ext ω; simp : (fun ω ↦ (T i₀ ω, Z i₀ ω)) ⁻¹' (({true} : Set Bool) ×ˢ Set.univ) =
      {ω | T i₀ ω = true}) hPT0
  have hent₁ := entropyBits_eq_of_map_eq P₁ P hmapΘ
  have hid := entropyBits_sub_bayesLogLoss_eq_mutualInfoBits P₁
    (hch.measurable_claim i₀) (hch.measurable_verif i₀)
  have hmi : mutualInfoBits (Θ i₀) (V i₀) P₁ = Iver :=
    (bmVerifInfo_def P (Θ i₀) (T i₀) (V i₀)) ▸ hch.bmVerifInfo_eq i₀
  exact ⟨hmi ▸ mutualInfoBits_nonneg _ _ _, by linarith [bayesLogLoss_nonneg P₁ (Θ i₀) (V i₀)]⟩

private lemma record_verified_loss_lower_and_eq {Ω 𝓣₀ 𝓩 𝓥 𝓦 : Type*} [MeasurableSpace Ω]
    [Fintype 𝓣₀] [Nonempty 𝓣₀] [MeasurableSpace 𝓣₀] [MeasurableSingletonClass 𝓣₀]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] [MeasurableSpace 𝓦] {K B : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Θ : Fin K → Ω → 𝓣₀} {T : Fin K → Ω → Bool}
    {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥} {v₀ : 𝓥} {p J Iver : ℝ}
    {Wpriv : Ω → 𝓦} {S : Ω → Fin K → Bool}
    (hch : IsBenchmarkChannel P Θ T Z V v₀ p J Iver)
    (hpol : IsBudgetPolicy B P (fun ω j ↦ Θ j ω) T Z V Wpriv S) (i : Fin K) :
    let W := benchmarkObs T Z V S
    let A_F := {ω | S ω i = true ∧ T i ω = false}
    let A_T := {ω | S ω i = true ∧ T i ω = true}
    let target := P A_F * ENNReal.ofReal (entropyBits (Θ i) P) +
      P A_T * ENNReal.ofReal (entropyBits (Θ i) P - Iver)
    (∀ q : BmObs K 𝓩 𝓥 → PMF 𝓣₀, IsMeasurablePredictor q →
        target ≤ expectedLogLossENNReal (P.restrict {ω | S ω i = true}) (Θ i) W q) ∧
    expectedLogLossENNReal (P.restrict {ω | S ω i = true}) (Θ i) W
      (benchmarkBayesPredictor P Θ hch.measurable_claim T V i) = target := by
  intro W A_F A_T target
  obtain ⟨g, hg, hS⟩ := hpol.exists_rule
  have hS_meas := hpol.measurable_select hch.measurable_screen
  have hW_meas := measurable_benchmarkObs hch.measurable_type hch.measurable_screen
    hch.measurable_verif hS_meas
  let Rest : Type _ := ({j : Fin K // j ≠ i} → 𝓣₀ × Bool × 𝓩 × 𝓥) × 𝓦
  let E_i : Ω → Rest := fun ω ↦ (fun j ↦ (Θ j.1 ω, T j.1 ω, Z j.1 ω, V j.1 ω), Wpriv ω)
  have hR_meas : ∀ j, Measurable (fun ω ↦ (Θ j ω, T j ω, Z j ω, V j ω)) := fun j ↦
    (hch.measurable_claim j).prodMk ((hch.measurable_type j).prodMk
      ((hch.measurable_screen j).prodMk (hch.measurable_verif j)))
  have hRest_meas : Measurable (fun ω (j : {j : Fin K // j ≠ i}) ↦
      (Θ j.1 ω, T j.1 ω, Z j.1 ω, V j.1 ω)) := measurable_pi_iff.2 fun j ↦ hR_meas j.1
  have hEi_meas := hRest_meas.prodMk hpol.measurable_priv
  have hind_Ei := indepFun_prodMk_right_of_indepFun_pair (hR_meas i) hRest_meas hpol.measurable_priv
    (indepFun_coord_compl hR_meas hch.indep_full_records i)
    (hpol.priv_indep.symm.comp ((((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)).prodMk (measurable_pi_iff.2
        fun (j : {j : Fin K // j ≠ i}) ↦ ((measurable_pi_apply j.1).comp measurable_fst).prodMk
          ((measurable_pi_apply j.1).comp measurable_snd))) measurable_id)
  let zVec : 𝓩 × Rest → Fin K → 𝓩 := fun p j ↦ if hj : j = i then p.1 else (p.2.1 ⟨j, hj⟩).2.2.1
  have hzVec : Measurable zVec := measurable_pi_iff.2 fun j ↦ by
    by_cases hj : j = i <;> simp only [zVec, hj, ↓reduceDIte]
    · exact measurable_fst
    · exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
        ((measurable_pi_apply (⟨j, hj⟩ : {k : Fin K // k ≠ i})).comp measurable_snd.fst)))
  let sMap : 𝓩 × Rest → Fin K → Bool := fun p ↦ g (zVec p, p.2.2)
  have hsMap := hg.comp (hzVec.prodMk measurable_snd.snd)
  let wMap : Bool × 𝓥 × 𝓩 × Rest → BmObs K 𝓩 𝓥 := fun r ↦
    let s := sMap (r.2.2.1, r.2.2.2)
    (zVec (r.2.2.1, r.2.2.2), s, fun j ↦
      if hj : j = i then verifTranscript (s i) r.1 r.2.1
      else verifTranscript (s j) (r.2.2.2.1 ⟨j, hj⟩).2.1 (r.2.2.2.1 ⟨j, hj⟩).2.2.2)
  have hwMap : Measurable wMap := by
    have hsub : Measurable fun r : Bool × 𝓥 × 𝓩 × Rest ↦ (r.2.2.1, r.2.2.2) :=
      measurable_snd.snd.fst.prodMk measurable_snd.snd.snd
    refine (hzVec.comp hsub).prodMk ((hsMap.comp hsub).prodMk (measurable_pi_iff.2 fun j ↦ ?_))
    have hsj := ((measurable_pi_apply j).comp (hsMap.comp hsub)) (measurableSet_singleton true)
    by_cases hj : j = i <;> simp only [hj, ↓reduceDIte]
    · have hfn : (fun r : Bool × 𝓥 × 𝓩 × Rest ↦ verifTranscript (sMap (r.2.2.1, r.2.2.2) i)
          r.1 r.2.1) = fun r ↦ if sMap (r.2.2.1, r.2.2.2) i = true then some (r.1, r.2.1) else
          none := by ext r; cases sMap (r.2.2.1, r.2.2.2) i <;> simp [verifTranscript_def]
      exact hfn ▸ (Option.measurable_some.comp (measurable_fst.prodMk measurable_snd.fst)).ite
        (hj ▸ hsj) measurable_const
    · have hpj : Measurable (fun r : Bool × 𝓥 × 𝓩 × Rest ↦ r.2.2.2.1 ⟨j, hj⟩) :=
        (measurable_pi_apply (⟨j, hj⟩ : {k : Fin K // k ≠ i})).comp
          (measurable_fst.comp measurable_snd.snd.snd)
      have hfn : (fun r : Bool × 𝓥 × 𝓩 × Rest ↦ verifTranscript (sMap (r.2.2.1, r.2.2.2) j)
          (r.2.2.2.1 ⟨j, hj⟩).2.1 (r.2.2.2.1 ⟨j, hj⟩).2.2.2) = fun r ↦ if sMap
          (r.2.2.1, r.2.2.2) j = true then some ((r.2.2.2.1 ⟨j, hj⟩).2.1,
          (r.2.2.2.1 ⟨j, hj⟩).2.2.2) else none := by
        ext r; cases sMap (r.2.2.1, r.2.2.2) j <;> simp [verifTranscript_def]
      exact hfn ▸ (Option.measurable_some.comp (hpj.snd.fst.prodMk hpj.snd.snd.snd)).ite hsj
        measurable_const
  have hzVec_eq : ∀ ω, zVec (Z i ω, E_i ω) = fun j ↦ Z j ω := fun ω ↦ by
    ext j; dsimp [zVec, E_i]; by_cases hj : j = i <;> simp [hj]
  have hsMap_eq : ∀ ω, sMap (Z i ω, E_i ω) = S ω := fun ω ↦ by
    dsimp [sMap]; rw [hzVec_eq ω, ← hS ω]
  have hwMap_eq : ∀ ω, W ω = wMap (T i ω, V i ω, Z i ω, E_i ω) := fun ω ↦ by
    dsimp [W, wMap]; rw [benchmarkObs_apply, hzVec_eq ω, hsMap_eq ω]
    refine Prod.ext rfl (Prod.ext rfl (funext fun j ↦ ?_))
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, E_i]
  have hmSi := ((measurable_pi_apply i).comp hS_meas) (measurableSet_singleton true)
  have hmAF := hmSi.inter (hch.measurable_type i (measurableSet_singleton false))
  have hmAT := hmSi.inter (hch.measurable_type i (measurableSet_singleton true))
  have hsplit_S : ∀ r, expectedLogLossENNReal (P.restrict {ω | S ω i = true}) (Θ i) W r =
      expectedLogLossENNReal (P.restrict A_F) (Θ i) W r +
        expectedLogLossENNReal (P.restrict A_T) (Θ i) W r := fun r ↦ by
    have hdisj : Disjoint A_F A_T := Set.disjoint_left.2
      fun _ (h1 : S _ i = true ∧ T i _ = false) (h2 : S _ i = true ∧ T i _ = true) ↦
        Bool.false_ne_true (h1.2.symm.trans h2.2)
    have hun : A_F ∪ A_T = {ω | S ω i = true} := by
      ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq, A_F, A_T]
      cases S ω i <;> cases T i ω <;> simp
    rw [← hun, Measure.restrict_union hdisj hmAT, expectedLogLossENNReal_def,
      expectedLogLossENNReal_def, expectedLogLossENNReal_def, ← ENNReal.add_div,
      lintegral_add_measure]
  have hpiece_F : (∀ q, IsMeasurablePredictor q → P A_F * ENNReal.ofReal (entropyBits (Θ i) P) ≤
        expectedLogLossENNReal (P.restrict A_F) (Θ i) W q) ∧ expectedLogLossENNReal (P.restrict A_F)
      (Θ i) W (benchmarkBayesPredictor P Θ hch.measurable_claim T V i) =
      P A_F * ENNReal.ofReal (entropyBits (Θ i) P) := by
    by_cases hPAF : P A_F = 0
    · rw [Measure.restrict_eq_zero.2 hPAF, hPAF, zero_mul]
      exact ⟨fun _ _ ↦ zero_le, by simp [expectedLogLossENNReal_def]⟩
    · have _ := ProbabilityTheory.cond_isProbabilityMeasure hPAF
      have hind_Θ_xi := indepFun_prodMk_right_of_indepFun_pair (hch.measurable_claim i)
        ((hch.measurable_type i).prodMk (hch.measurable_screen i)) hEi_meas
        (hch.claims_indep_screen.comp (measurable_pi_apply i) (measurable_pi_apply i))
        (hind_Ei.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))
          measurable_id)
      obtain ⟨hmapΘ_AF, hind_AF⟩ := cond_map_fst_and_indepFun_of_indepFun (hch.measurable_claim i)
        (((hch.measurable_type i).prodMk (hch.measurable_screen i)).prodMk hEi_meas) hind_Θ_xi
        (((((measurable_pi_apply i).comp hsMap).comp (measurable_fst.snd.prodMk measurable_snd))
          (measurableSet_singleton true)).inter
          (measurable_fst.fst (measurableSet_singleton false)))
        (by ext ω; exact (congrArg (fun f : Fin K → Bool ↦ f i = true ∧ T i ω = false)
          (hsMap_eq ω)).to_iff) hPAF
      have hae_TF := ProbabilityTheory.ae_cond_of_forall_mem hmAF (μ := P) fun _ hω ↦ hω.2
      have hae_V0 : ∀ᵐ ω ∂(ProbabilityTheory.cond P A_F), V i ω = v₀ := by
        have hcond_eq : (ProbabilityTheory.cond P (T i ⁻¹' {false}))[|(fun f : Fin K → Bool ↦ f i)
            ∘ S ⁻¹' {true}] = ProbabilityTheory.cond P A_F := by
          rw [cond_eq_inter_cond P (hch.measurable_type i (measurableSet_singleton false)) hmSi]
          congr 1; ext; simp [A_F, and_comm]
        exact hcond_eq ▸ (hch.side_channel i).filter_mono
          ProbabilityTheory.cond_absolutelyContinuous.ae_le
      have hind_ΘW_AF : IndepFun (Θ i) W (ProbabilityTheory.cond P A_F) :=
        (hind_AF.comp measurable_id (hwMap.comp (measurable_const.prodMk
          (measurable_const.prodMk (measurable_fst.snd.prodMk measurable_snd))))).congr
          EventuallyEq.rfl ((hae_TF.and hae_V0).mono fun ω ⟨hTω, hVω⟩ ↦ by
            dsimp; rw [hwMap_eq ω, hTω, hVω])
      refine ⟨fun q hq ↦ ?_, ?_⟩
      · rw [expectedLogLossENNReal_restrict_eq_cond hPAF (measure_ne_top P _)]
        have hle := expectedLogLossENNReal_bayesPosterior_le (ProbabilityTheory.cond P A_F)
          (hch.measurable_claim i) hW_meas hq
        rw [expectedLogLossENNReal_bayesPosterior_eq_ofReal _ (hch.measurable_claim i) hW_meas,
          bayesLogLoss_eq_entropyBits_of_indepFun _ (hch.measurable_claim i) hW_meas hind_ΘW_AF,
          entropyBits_eq_of_map_eq _ P hmapΘ_AF] at hle
        exact mul_le_mul_right hle (P A_F)
      · rw [expectedLogLossENNReal_restrict_eq_cond hPAF (measure_ne_top P _),
          ← expectedLogLossENNReal_priorPMF_of_map_eq P _ (hch.measurable_claim i)
            (hch.measurable_claim i) hmapΘ_AF W,
          expectedLogLossENNReal_def, expectedLogLossENNReal_def]; congr 2
        refine lintegral_congr_ae ?_
        filter_upwards [ProbabilityTheory.ae_cond_of_forall_mem hmAF fun _ hω ↦ hω.1, hae_TF]
          with ω (hSω : S ω i = true) (hTω : T i ω = false)
        simp [W, benchmarkBayesPredictor_def, hSω, hTω]
  have hpiece_T : (∀ q, IsMeasurablePredictor q →
        P A_T * ENNReal.ofReal (entropyBits (Θ i) P - Iver) ≤
          expectedLogLossENNReal (P.restrict A_T) (Θ i) W q) ∧
      expectedLogLossENNReal (P.restrict A_T) (Θ i) W
        (benchmarkBayesPredictor P Θ hch.measurable_claim T V i) =
        P A_T * ENNReal.ofReal (entropyBits (Θ i) P - Iver) := by
    by_cases hPAT : P A_T = 0
    · rw [Measure.restrict_eq_zero.2 hPAT, hPAT, zero_mul]
      exact ⟨fun _ _ ↦ zero_le, by simp [expectedLogLossENNReal_def]⟩
    · have hPTi : P {ω | T i ω = true} ≠ 0 :=
        fun h0 ↦ hPAT (measure_mono_null (fun _ h ↦ h.2) h0)
      let P₁ := ProbabilityTheory.cond P {ω | T i ω = true}
      have _ := ProbabilityTheory.cond_isProbabilityMeasure hPTi
      have _ := ProbabilityTheory.cond_isProbabilityMeasure hPAT
      obtain ⟨_, hind_Ei_P₁⟩ := cond_map_fst_and_indepFun_of_indepFun hEi_meas (hR_meas i)
        hind_Ei.symm ((measurable_fst.comp measurable_snd) (measurableSet_singleton true))
        (by ext; simp : (fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω)) ⁻¹'
          (Prod.fst ∘ Prod.snd ⁻¹' {true}) = {ω | T i ω = true}) hPTi
      obtain ⟨hmapΘ_P₁, hind_ΘV_Z_P₁⟩ := indepFun_theta_verif_screen_cond_true
        (hch.measurable_claim i) (hch.measurable_type i) (hch.measurable_screen i)
        (hch.measurable_verif i)
        (hch.claims_indep_screen.comp (measurable_pi_apply i) (measurable_pi_apply i))
        (fun θ ↦ (isVerificationChannel_iff.1 (hch.record_verif_channel i).1).2.1 θ true) hPTi
      have hind_zeta_P₁ := indepFun_prodMk_right_of_indepFun_pair
        ((hch.measurable_claim i).prodMk (hch.measurable_verif i))
        (hch.measurable_screen i) hEi_meas hind_ΘV_Z_P₁ (hind_Ei_P₁.symm.comp
          ((measurable_fst.prodMk measurable_snd.snd.snd).prodMk measurable_snd.snd.fst)
          measurable_id)
      have hmTT := hch.measurable_type i (measurableSet_singleton true)
      have hcond_AT : P₁[|{ω | S ω i = true}] = ProbabilityTheory.cond P A_T := by
        change (P[|{ω | T i ω = true}])[|{ω | S ω i = true}] = _
        rw [show {ω | T i ω = true} = T i ⁻¹' {true} from rfl,
          show {ω | S ω i = true} = (fun f : Fin K → Bool ↦ f i) ∘ S ⁻¹' {true} from rfl,
          cond_eq_inter_cond P hmTT hmSi]
        congr 1; ext; simp [A_T, and_comm]
      have hP₁_AT : P₁ A_T ≠ 0 := by
        change (P[|{ω | T i ω = true}]) A_T ≠ 0
        rw [show {ω | T i ω = true} = T i ⁻¹' {true} from rfl, ProbabilityTheory.cond_apply hmTT,
          show T i ⁻¹' {true} ∩ A_T = A_T by ext ω; simp [A_T]]
        exact mul_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top P _)) hPAT
      obtain ⟨hmap_ΘV_AT0, hind_AT0⟩ := cond_map_fst_and_indepFun_of_indepFun
        ((hch.measurable_claim i).prodMk (hch.measurable_verif i))
        ((hch.measurable_screen i).prodMk hEi_meas) hind_zeta_P₁
        (((measurable_pi_apply i).comp hsMap) (measurableSet_singleton true))
        (A := {ω | S ω i = true})
        (by ext ω; exact (congrArg (fun f : Fin K → Bool ↦ f i = true) (hsMap_eq ω)).to_iff)
        (fun h0 ↦ hP₁_AT (measure_mono_null (fun _ h ↦ h.1) h0))
      have hmap_ΘV_AT : (ProbabilityTheory.cond P A_T).map (fun ω ↦ (Θ i ω, V i ω)) =
          P₁.map (fun ω ↦ (Θ i ω, V i ω)) := hcond_AT ▸ hmap_ΘV_AT0
      have hind_AT : IndepFun (fun ω ↦ (Θ i ω, V i ω)) (fun ω ↦ (Z i ω, E_i ω))
          (ProbabilityTheory.cond P A_T) := hcond_AT ▸ hind_AT0
      have hmapΘ_AT : (ProbabilityTheory.cond P A_T).map (Θ i) = P.map (Θ i) := by
        have h1 := congrArg (fun μ ↦ μ.map Prod.fst) hmap_ΘV_AT
        have hmΘV := (hch.measurable_claim i).prodMk (hch.measurable_verif i)
        rw [Measure.map_map measurable_fst hmΘV, Measure.map_map measurable_fst hmΘV] at h1
        exact h1.trans hmapΘ_P₁
      have hloss_eq : ∀ (μ : Measure Ω) [IsProbabilityMeasure μ], μ.map (Θ i) = P.map (Θ i) →
          mutualInfoBits (Θ i) (V i) μ = Iver →
          bayesLogLoss μ (Θ i) (V i) = entropyBits (Θ i) P - Iver := fun μ _ hμ hmi ↦ by
        have hid := entropyBits_sub_bayesLogLoss_eq_mutualInfoBits μ
          (hch.measurable_claim i) (hch.measurable_verif i)
        have hent := entropyBits_eq_of_map_eq μ P hμ; linarith
      have hloss_P₁ :=
        hloss_eq P₁ hmapΘ_P₁ ((bmVerifInfo_def P (Θ i) (T i) (V i)) ▸ hch.bmVerifInfo_eq i)
      have hloss_AT := hloss_eq (ProbabilityTheory.cond P A_T) hmapΘ_AT (by
        rw [← hch.bmVerifInfo_eq i, bmVerifInfo_def, mutualInfoBits_def, mutualInfoBits_def,
          mutualInfoRV_def, mutualInfoRV_def, hmap_ΘV_AT])
      have hae_TT := ProbabilityTheory.ae_cond_of_forall_mem hmAT (μ := P) fun _ hω ↦ hω.2
      let w₁ : 𝓥 × (𝓩 × Rest) → BmObs K 𝓩 𝓥 := fun p ↦ wMap (true, p.1, p.2.1, p.2.2)
      have hw₁_meas : Measurable w₁ := hwMap.comp (measurable_const.prodMk
        (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd)))
      refine ⟨fun q hq ↦ ?_, ?_⟩
      · rw [expectedLogLossENNReal_restrict_eq_cond hPAT (measure_ne_top P _)]
        refine mul_le_mul_right ?_ (P A_T)
        have heq_W : expectedLogLossENNReal (ProbabilityTheory.cond P A_T) (Θ i) W q =
            expectedLogLossENNReal (ProbabilityTheory.cond P A_T) (Θ i)
              (fun ω ↦ (V i ω, (Z i ω, E_i ω))) (q ∘ w₁) := by
          rw [expectedLogLossENNReal_def, expectedLogLossENNReal_def]; congr 1
          exact lintegral_congr_ae (hae_TT.mono fun ω hTω ↦ by
            dsimp [Function.comp_def, w₁]; rw [hwMap_eq ω, hTω])
        rw [heq_W]
        have hle := expectedLogLossENNReal_bayesPosterior_le_of_indepFun
          (hch.measurable_claim i) (hch.measurable_verif i)
          ((hch.measurable_screen i).prodMk hEi_meas) hind_AT
          (isMeasurablePredictor_iff.2 fun θ ↦ (isMeasurablePredictor_iff.1 hq θ).comp hw₁_meas)
        rwa [expectedLogLossENNReal_bayesPosterior_eq_ofReal (ProbabilityTheory.cond P A_T)
            (hch.measurable_claim i) (hch.measurable_verif i), hloss_AT] at hle
      · rw [expectedLogLossENNReal_restrict_eq_cond hPAT (measure_ne_top P _)]; congr 1
        have hg_post := measurable_negLog_pred (Θ := Prod.fst) (W := Prod.snd) measurable_fst
          measurable_snd (isMeasurablePredictor_bayesPosterior P₁ (Θ i) (V i))
        have heq_P₁ : expectedLogLossENNReal (ProbabilityTheory.cond P A_T) (Θ i) W
            (benchmarkBayesPredictor P Θ hch.measurable_claim T V i) =
            expectedLogLossENNReal P₁ (Θ i) (V i) (bayesPosterior P₁ (Θ i) (V i)) := by
          rw [expectedLogLossENNReal_def, expectedLogLossENNReal_def]; congr 1
          have hmΘV := (hch.measurable_claim i).prodMk (hch.measurable_verif i)
          have hAT_eq : ((fun f : Fin K → Bool ↦ f i) ∘ S) ⁻¹' {true} ∩ T i ⁻¹' {true} = A_T := by
            ext ω; simp [A_T]
          have hae_ST : ∀ᵐ ω ∂(ProbabilityTheory.cond P A_T),
              S ω i = true ∧ T i ω = true :=
            ProbabilityTheory.ae_cond_of_forall_mem (hAT_eq ▸ hmAT) (μ := P) fun _ hω ↦ hω
          have hae_post : (fun ω ↦ (-ENNReal.log (benchmarkBayesPredictor P Θ hch.measurable_claim
              T V i (W ω) (Θ i ω))).toENNReal) =ᵐ[ProbabilityTheory.cond P A_T]
              fun ω ↦ (-ENNReal.log (bayesPosterior P₁ (Θ i) (V i) (V i ω) (Θ i ω))).toENNReal :=
            hae_ST.mono fun ω ⟨hSω, hTω⟩ ↦ by
              dsimp only [W]
              rw [benchmarkBayesPredictor_def, benchmarkObs_apply]
              simp [P₁, hSω, hTω]
          rw [lintegral_congr_ae hae_post,
            show (∫⁻ ω, (-ENNReal.log (bayesPosterior P₁ (Θ i) (V i) (V i ω) (Θ i ω))).toENNReal
              ∂(ProbabilityTheory.cond P A_T)) = ∫⁻ ω, (fun p : 𝓣₀ × 𝓥 ↦
              (-ENNReal.log (bayesPosterior P₁ (Θ i) (V i) p.2 p.1)).toENNReal) (Θ i ω, V i ω)
              ∂(ProbabilityTheory.cond P A_T) from rfl,
            ← lintegral_map hg_post hmΘV, hmap_ΘV_AT, lintegral_map hg_post hmΘV]
        rw [heq_P₁, expectedLogLossENNReal_bayesPosterior_eq_ofReal P₁
          (hch.measurable_claim i) (hch.measurable_verif i), hloss_P₁]
  exact ⟨fun q hq ↦ (hsplit_S q).symm ▸ add_le_add (hpiece_F.1 q hq) (hpiece_T.1 q hq),
    by rw [hsplit_S, hpiece_F.2, hpiece_T.2]⟩

private lemma measureReal_set_eq_integral_ite {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω}) :
    P.real {ω | p ω} = ∫ ω, (if p ω then (1 : ℝ) else 0) ∂P := by
  rw [← setIntegral_one_eq_measureReal, ← integral_indicator hp]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by by_cases h : p ω <;> simp [h])

private lemma exact_policy_verified_risk_lower_and_eq {Ω 𝓣₀ 𝓩 𝓥 𝓦 : Type*}
    [MeasurableSpace Ω] [Fintype 𝓣₀] [MeasurableSpace 𝓣₀] [MeasurableSingletonClass 𝓣₀]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] [MeasurableSpace 𝓦] {K B : ℕ}
    (hB1 : 1 ≤ B) (hBK : B ≤ K) {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin K → Ω → 𝓣₀} {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥}
    {v₀ : 𝓥} {p J Iver : ℝ} {Wpriv : Ω → 𝓦} {S : Ω → Fin K → Bool}
    (hch : IsBenchmarkChannel P Θ T Z V v₀ p J Iver)
    (hpol : IsExactBudgetPolicy B P Θ T Z V Wpriv S) :
    let i₀ : Fin K := ⟨0, lt_of_lt_of_le Nat.zero_lt_one (hB1.trans hBK)⟩
    let polRisk : ℝ := entropyBits (Θ i₀) P -
      (Iver / (B : ℝ)) * ∫ ω, (∑ i : Fin K, if S ω i ∧ T i ω then (1 : ℝ) else 0) ∂P
    have _ : Nonempty 𝓣₀ := ⟨Θ i₀ (nonempty_of_isProbabilityMeasure P).some⟩
    (∀ q : Fin K → BmObs K 𝓩 𝓥 → PMF 𝓣₀, (∀ i, IsMeasurablePredictor (q i)) →
        ENNReal.ofReal polRisk ≤ benchmarkVerifiedRiskENNReal B P Θ T Z V S q) ∧
    benchmarkVerifiedRiskENNReal B P Θ T Z V S
      (fun i ↦ benchmarkBayesPredictor P Θ hch.measurable_claim T V i) =
      ENNReal.ofReal polRisk ∧
    benchmarkVerifiedRiskENNReal B P Θ T Z V S
      (fun i ↦ bayesPosterior P (Θ i) (benchmarkObs T Z V S)) =
      ENNReal.ofReal polRisk := by
  intro i₀ polRisk _
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
  have hS_meas := hpol.measurable_select hch.measurable_screen
  have hH_nn : 0 ≤ entropyBits (Θ i₀) P := entropyBits_nonneg P (Θ i₀)
  have hH_sub_nn : 0 ≤ entropyBits (Θ i₀) P - Iver :=
    sub_nonneg.2 (entropy_cond_true_and_Iver_le hB1 hBK hch).2
  let termR (i : Fin K) : ℝ :=
    P.real {ω | S ω i = true ∧ T i ω = false} * entropyBits (Θ i₀) P +
      P.real {ω | S ω i = true ∧ T i ω = true} * (entropyBits (Θ i₀) P - Iver)
  have hterm_ofReal : ∀ i : Fin K,
      P {ω | S ω i = true ∧ T i ω = false} * ENNReal.ofReal (entropyBits (Θ i) P) +
        P {ω | S ω i = true ∧ T i ω = true} * ENNReal.ofReal (entropyBits (Θ i) P - Iver) =
      ENNReal.ofReal (termR i) := fun i ↦ by
    rw [entropyBits_eq_of_map_eq P P (hch.ident_claims i i₀).map_eq,
      ENNReal.ofReal_add (mul_nonneg measureReal_nonneg hH_nn)
        (mul_nonneg measureReal_nonneg hH_sub_nn),
      ENNReal.ofReal_mul measureReal_nonneg, ENNReal.ofReal_mul measureReal_nonneg,
      measureReal_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _),
      ENNReal.ofReal_toReal (measure_ne_top P _)]
  have hmSi : ∀ i, MeasurableSet {ω | S ω i = true} := fun i ↦
    ((measurable_pi_apply i).comp hS_meas) (measurableSet_singleton true)
  have hmST : ∀ i, MeasurableSet {ω | S ω i = true ∧ T i ω = true} := fun i ↦
    (hmSi i).inter (hch.measurable_type i (measurableSet_singleton true))
  have hsum_S_eq_B : ∑ i : Fin K, P.real {ω | S ω i = true} = (B : ℝ) := by
    simp_rw [fun i ↦ measureReal_set_eq_integral_ite P (hmSi i)]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ integrable_ite_unit (hmSi i) measurable_const
      fun _ ↦ ⟨zero_le_one, le_rfl⟩, integral_congr_ae (hpol.budget_exact_ae.mono fun ω hω ↦ by
        rw [show (∑ i : Fin K, if S ω i then (1 : ℝ) else 0) =
            ((∑ i : Fin K, if S ω i then (1 : ℕ) else 0 : ℕ) : ℝ) by
          rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp, hω])]
    simp
  have hsum_ST_eq : ∑ i : Fin K, P.real {ω | S ω i = true ∧ T i ω = true} =
      ∫ ω, (∑ i : Fin K, if S ω i ∧ T i ω then (1 : ℝ) else 0) ∂P := by
    simp_rw [fun i ↦ measureReal_set_eq_integral_ite P (hmST i)]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ integrable_ite_unit (hmST i) measurable_const
      fun _ ↦ ⟨zero_le_one, le_rfl⟩]
  have hFT_sum : ∀ i : Fin K, P.real {ω | S ω i = true ∧ T i ω = false} +
      P.real {ω | S ω i = true ∧ T i ω = true} = P.real {ω | S ω i = true} := fun i ↦ by
    have hun : {ω | S ω i = true ∧ T i ω = false} ∪ {ω | S ω i = true ∧ T i ω = true} =
        {ω | S ω i = true} := by
      ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq]; cases S ω i <;> cases T i ω <;> simp
    rw [← measureReal_union (Set.disjoint_left.2 fun _ (h1 : S _ i = true ∧ T i _ = false)
        (h2 : S _ i = true ∧ T i _ = true) ↦ Bool.false_ne_true (h1.2.symm.trans h2.2)) (hmST i),
      hun]
  have hsum_ofReal_div : (∑ i : Fin K, ENNReal.ofReal (termR i)) / (B : ℝ≥0∞) =
      ENNReal.ofReal polRisk := by
    have hsum_termR : (∑ i : Fin K, termR i) / (B : ℝ) = polRisk := by
      have hlin : (∑ i : Fin K, termR i) =
          (∑ i : Fin K, P.real {ω | S ω i = true}) * entropyBits (Θ i₀) P -
            Iver * ∑ i : Fin K, P.real {ω | S ω i = true ∧ T i ω = true} := by
        simp_rw [show ∀ i : Fin K, termR i = (P.real {ω | S ω i = true ∧ T i ω = false} +
            P.real {ω | S ω i = true ∧ T i ω = true}) * entropyBits (Θ i₀) P -
          Iver * P.real {ω | S ω i = true ∧ T i ω = true} by intro i; dsimp [termR]; ring,
          hFT_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hlin, hsum_S_eq_B, hsum_ST_eq]; dsimp [polRisk]; field_simp [hBpos.ne']
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        add_nonneg (mul_nonneg measureReal_nonneg hH_nn) (mul_nonneg measureReal_nonneg hH_sub_nn),
      ← hsum_termR, ENNReal.ofReal_div_of_pos hBpos, ENNReal.ofReal_natCast]
  have hrec := fun i ↦ record_verified_loss_lower_and_eq hch hpol.toIsBudgetPolicy i
  have hconv : ∀ (q : Fin K → BmObs K 𝓩 𝓥 → PMF 𝓣₀), (∀ i, IsMeasurablePredictor (q i)) →
      ENNReal.ofReal polRisk ≤ benchmarkVerifiedRiskENNReal B P Θ T Z V S q := fun q hq ↦ by
    rw [← hsum_ofReal_div, benchmarkVerifiedRiskENNReal_def]
    exact ENNReal.div_le_div_right (Finset.sum_le_sum fun i _ ↦
      (hterm_ofReal i) ▸ (hrec i).1 (q i) (hq i)) _
  have hbm_eq : benchmarkVerifiedRiskENNReal B P Θ T Z V S
      (fun i ↦ benchmarkBayesPredictor P Θ hch.measurable_claim T V i) =
      ENNReal.ofReal polRisk := by
    rw [← hsum_ofReal_div, benchmarkVerifiedRiskENNReal_def]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ (hterm_ofReal i) ▸ (hrec i).2
  refine ⟨hconv, hbm_eq,
    le_antisymm ?_ (hconv _ fun i ↦ isMeasurablePredictor_bayesPosterior _ _ _)⟩
  rw [← hbm_eq, benchmarkVerifiedRiskENNReal_def, benchmarkVerifiedRiskENNReal_def]
  exact ENNReal.div_le_div_right (Finset.sum_le_sum fun i _ ↦
    expectedLogLossENNReal_restrict_bayesPosterior_le hch.measurable_claim
      hch.measurable_type hch.measurable_screen hch.measurable_verif hS_meas i
      (isMeasurablePredictor_benchmarkBayesPredictor P Θ hch.measurable_claim T V i)) _

/-- Extended-real benchmark converse (`thm:tight-region`, `eq:Dstar-finite`): for $1 \le B \le K$,
every exact-$B$ policy and measurable predictor profile has extended verified risk at least
`ENNReal.ofReal (benchmarkOptRisk K B P Θ T Z V)`. -/
theorem tight_region_converse_ennreal {Ω 𝓣₀ 𝓩 𝓥 𝓦 : Type*} [MeasurableSpace Ω]
    [Fintype 𝓣₀] [MeasurableSpace 𝓣₀] [MeasurableSingletonClass 𝓣₀]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] [MeasurableSpace 𝓦] {K B : ℕ}
    (hB1 : 1 ≤ B) (hBK : B ≤ K) {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin K → Ω → 𝓣₀} {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥}
    {v₀ : 𝓥} {p J Iver : ℝ} {Wpriv : Ω → 𝓦} {S : Ω → Fin K → Bool}
    (hch : IsBenchmarkChannel P Θ T Z V v₀ p J Iver)
    (hpol : IsExactBudgetPolicy B P Θ T Z V Wpriv S)
    {q : Fin K → ((Fin K → 𝓩) × (Fin K → Bool) × (Fin K → Option (Bool × 𝓥))) → PMF 𝓣₀}
    (hq : ∀ i : Fin K, IsMeasurablePredictor (q i)) :
    ENNReal.ofReal (benchmarkOptRisk K B P Θ T Z V) ≤
      benchmarkVerifiedRiskENNReal B P Θ T Z V S q := by
  let i₀ : Fin K := ⟨0, lt_of_lt_of_le Nat.zero_lt_one (hB1.trans hBK)⟩
  have hopt_le : benchmarkOptRisk K B P Θ T Z V ≤
      entropyBits (Θ i₀) P -
        (Iver / (B : ℝ)) * ∫ ω, (∑ i : Fin K, if S ω i ∧ T i ω then (1 : ℝ) else 0) ∂P := by
    rw [benchmarkOptRisk_eq hch.toIsDecoupledClaimChannel i₀]
    have hmul := mul_le_mul_of_nonneg_left
      (optimal_hitrate_le hch.measurable_type hch.measurable_screen hch.indep_screen
        hpol.toIsBudgetPolicy)
      (div_nonneg (entropy_cond_true_and_Iver_le hB1 hBK hch).1 (Nat.cast_nonneg B))
    linarith
  exact (ENNReal.ofReal_le_ofReal hopt_le).trans
    ((exact_policy_verified_risk_lower_and_eq hB1 hBK hch hpol).1 q hq)

/-- Real-valued benchmark converse (`thm:tight-region`, `eq:Dstar-finite`): for $1 \le B \le K$,
every exact-$B$ policy and finite-risk measurable predictor profile satisfies
$\bar{D}^\star(K, B) \le \bar{D}(K, B)$. -/
theorem tight_region_converse {Ω 𝓣₀ 𝓩 𝓥 𝓦 : Type*} [MeasurableSpace Ω]
    [Fintype 𝓣₀] [MeasurableSpace 𝓣₀] [MeasurableSingletonClass 𝓣₀]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] [MeasurableSpace 𝓦] {K B : ℕ}
    (hB1 : 1 ≤ B) (hBK : B ≤ K) {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin K → Ω → 𝓣₀} {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥}
    {v₀ : 𝓥} {p J Iver : ℝ} {Wpriv : Ω → 𝓦} {S : Ω → Fin K → Bool}
    (hch : IsBenchmarkChannel P Θ T Z V v₀ p J Iver)
    (hpol : IsExactBudgetPolicy B P Θ T Z V Wpriv S)
    {q : Fin K → ((Fin K → 𝓩) × (Fin K → Bool) × (Fin K → Option (Bool × 𝓥))) → PMF 𝓣₀}
    (hq : ∀ i : Fin K, IsMeasurablePredictor (q i))
    (hfin : benchmarkVerifiedRiskENNReal B P Θ T Z V S q ≠ ⊤) :
    benchmarkOptRisk K B P Θ T Z V ≤ benchmarkVerifiedRisk B P Θ T Z V S q := by
  by_cases hnn : 0 ≤ benchmarkOptRisk K B P Θ T Z V
  · have hle := ENNReal.toReal_mono hfin (tight_region_converse_ennreal hB1 hBK hch hpol hq)
    rwa [ENNReal.toReal_ofReal hnn, ← benchmarkVerifiedRisk_def] at hle
  · exact le_trans (le_of_not_ge hnn) (benchmarkVerifiedRisk_nonneg B P Θ T Z V S q)

/-- Exact extended-real achievability of `benchmarkOptRisk` (`thm:tight-region`, `eq:Dstar-finite`)
by `topBScorePolicy` paired with Bayesian posterior predictors `bayesPosterior`. -/
theorem tight_region_achievable_ennreal {Ω 𝓣₀ 𝓩 𝓥 : Type*} [MeasurableSpace Ω]
    [Fintype 𝓣₀] [Nonempty 𝓣₀] [MeasurableSpace 𝓣₀] [MeasurableSingletonClass 𝓣₀]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] {K B : ℕ}
    (hB1 : 1 ≤ B) (hBK : B ≤ K) {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin K → Ω → 𝓣₀} {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥}
    {v₀ : 𝓥} {p J Iver : ℝ} (hch : IsBenchmarkChannel P Θ T Z V v₀ p J Iver) :
    benchmarkVerifiedRiskENNReal B P Θ T Z V (topBScorePolicy B P T Z)
      (fun i ↦ bayesPosterior P (Θ i) (benchmarkObs T Z V (topBScorePolicy B P T Z))) =
      ENNReal.ofReal (benchmarkOptRisk K B P Θ T Z V) := by
  let i₀ : Fin K := ⟨0, lt_of_lt_of_le Nat.zero_lt_one (hB1.trans hBK)⟩
  rw [(exact_policy_verified_risk_lower_and_eq hB1 hBK hch
      (isExactBudgetPolicy_topBScorePolicy hBK P Θ T Z V)).2.2,
    optimal_hitrate_achieved B hch.measurable_type hch.measurable_screen hch.indep_screen,
    ← benchmarkOptRisk_eq hch.toIsDecoupledClaimChannel i₀]

/-- `benchmarkOptRisk` is nonnegative whenever $1 \le B \le K$ on a benchmark channel. -/
theorem benchmarkOptRisk_nonneg {Ω 𝓣₀ 𝓩 𝓥 : Type*} [MeasurableSpace Ω]
    [Fintype 𝓣₀] [MeasurableSpace 𝓣₀] [MeasurableSingletonClass 𝓣₀]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] {K B : ℕ}
    (hB1 : 1 ≤ B) (hBK : B ≤ K) {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin K → Ω → 𝓣₀} {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥}
    {v₀ : 𝓥} {p J Iver : ℝ} (hch : IsBenchmarkChannel P Θ T Z V v₀ p J Iver) :
    0 ≤ benchmarkOptRisk K B P Θ T Z V := by
  let i₀ : Fin K := ⟨0, lt_of_lt_of_le Nat.zero_lt_one (hB1.trans hBK)⟩
  obtain ⟨hIver_nn, hIver_le_H⟩ := entropy_cond_true_and_Iver_le hB1 hBK hch
  have htop_le_B : (∫ ω, topBSum B (fun j : Fin K ↦ bayesScore P (T j) (Z j) (Z j ω)) ∂P) ≤ B :=
    (integral_mono (integrable_topBSum_bayesScore hch.measurable_screen) (integrable_const (B : ℝ))
      fun ω ↦ by
        rw [← sum_topBSet_eq_topBSum]
        exact (Finset.sum_le_sum fun j _ ↦ bayesScore_le_one P (T j) (Z j) _).trans_eq
          (by simp [card_topBSet hBK])).trans_eq (by simp)
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
  rw [benchmarkOptRisk_eq hch.toIsDecoupledClaimChannel i₀]
  have hmul := mul_le_mul_of_nonneg_left htop_le_B (div_nonneg hIver_nn hBpos.le)
  rw [div_mul_cancel₀ Iver hBpos.ne'] at hmul; linarith

/-- Real-valued achievability (`thm:tight-region`, `eq:Dstar-finite`): for $1 \le B \le K$,
`topBScorePolicy B P T Z` with Bayesian posterior predictors `bayesPosterior` achieves finite
verified risk equal to $\bar{D}^\star(K, B)$. -/
theorem tight_region_achievable {Ω 𝓣₀ 𝓩 𝓥 : Type*} [MeasurableSpace Ω]
    [Fintype 𝓣₀] [Nonempty 𝓣₀] [MeasurableSpace 𝓣₀] [MeasurableSingletonClass 𝓣₀]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] {K B : ℕ}
    (hB1 : 1 ≤ B) (hBK : B ≤ K) {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin K → Ω → 𝓣₀} {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥}
    {v₀ : 𝓥} {p J Iver : ℝ} (hch : IsBenchmarkChannel P Θ T Z V v₀ p J Iver) :
    benchmarkVerifiedRiskENNReal B P Θ T Z V (topBScorePolicy B P T Z)
      (fun i ↦ bayesPosterior P (Θ i) (benchmarkObs T Z V (topBScorePolicy B P T Z))) ≠ ⊤ ∧
    benchmarkVerifiedRisk B P Θ T Z V (topBScorePolicy B P T Z)
      (fun i ↦ bayesPosterior P (Θ i) (benchmarkObs T Z V (topBScorePolicy B P T Z))) =
      benchmarkOptRisk K B P Θ T Z V := by
  have heq := tight_region_achievable_ennreal hB1 hBK hch
  refine ⟨heq ▸ ENNReal.ofReal_ne_top, ?_⟩
  rw [benchmarkVerifiedRisk_def, heq, ENNReal.toReal_ofReal (benchmarkOptRisk_nonneg hB1 hBK hch)]

/-- Exact characterization of the benchmark risk-resource region (`thm:tight-region`): for
$1 \le B \le K$, a triple $(K, B, D)$ is achievable if and only if
$\bar{D}^\star(K, B) \le D$. -/
theorem isAchievableBenchmarkTriple_iff.{u} {Ω : Type u} {𝓣₀ 𝓩 𝓥 : Type*} [MeasurableSpace Ω]
    [Fintype 𝓣₀] [MeasurableSpace 𝓣₀] [MeasurableSingletonClass 𝓣₀]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] {K B : ℕ} {D : ℝ}
    (hB1 : 1 ≤ B) (hBK : B ≤ K) {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin K → Ω → 𝓣₀} {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥}
    {v₀ : 𝓥} {p J Iver : ℝ} (hch : IsBenchmarkChannel P Θ T Z V v₀ p J Iver) :
    IsAchievableBenchmarkTriple K B D P Θ T Z V ↔ benchmarkOptRisk K B P Θ T Z V ≤ D := by
  rw [isAchievableBenchmarkTriple_def]
  refine ⟨fun ⟨𝓦, _, Wpriv, S, q, hpol, hq, hfin, hle⟩ ↦
    (tight_region_converse hB1 hBK hch hpol hq hfin).trans hle, fun hD ↦ ?_⟩
  let i₀ : Fin K := ⟨0, lt_of_lt_of_le Nat.zero_lt_one (hB1.trans hBK)⟩
  have _ : Nonempty 𝓣₀ := ⟨Θ i₀ (nonempty_of_isProbabilityMeasure P).some⟩
  have hach := tight_region_achievable hB1 hBK hch
  have hpol : IsExactBudgetPolicy B P Θ T Z V (fun _ : Ω ↦ PUnit.unit)
      (topBScorePolicy B P T Z) :=
    ⟨isBudgetPolicy_topBScorePolicy_const B P (fun ω i ↦ Θ i ω) T Z V PUnit.unit,
     (isExactBudgetPolicy_topBScorePolicy hBK P Θ T Z V).budget_exact_ae⟩
  exact ⟨PUnit.{u + 1}, inferInstance, fun _ ↦ PUnit.unit, topBScorePolicy B P T Z,
    fun i ↦ bayesPosterior P (Θ i) (benchmarkObs T Z V (topBScorePolicy B P T Z)), hpol,
    fun i ↦ isMeasurablePredictor_bayesPosterior P (Θ i) _, hach.1, hach.2.trans_le hD⟩

end TightBenchmarkRegion

end Papers.arxiv_2602_09127

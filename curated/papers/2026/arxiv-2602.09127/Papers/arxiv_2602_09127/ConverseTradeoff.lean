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

public import Papers.arxiv_2602_09127.ChannelEnrichment
public import Papers.arxiv_2602_09127.Defs
public import Papers.arxiv_2602_09127.HaystackMarkov
public import Papers.arxiv_2602_09127.InformationTools

/-!
# Inspection–Verification Converse Tradeoff for Budget Policies

Proof of Theorem 6 (`thm:ver-tradeoff`, `eq:ver-tradeoff`) for arbitrary $(K, B)$-budget policies
`IsBudgetPolicy`, together with its global-target and decoupled-claim specializations for
`arXiv:2602.09127v1`.

## Main declarations

- `Papers.arxiv_2602_09127.entropyBits_sub_policyBayesRisk_le_verifInfo_mul_hits`,
  `Papers.arxiv_2602_09127.ver_tradeoff`: universal inspection–verification converse bound
  $\mathrm{H}(\Theta) - D(K, B) \le B \cdot I_{\mathrm{ver}}
  \left(p + \sqrt{\frac{\ln 2}{2}} \sqrt{\frac{J K}{B}}\right)$ for any `IsHaystackChannel`
  and `IsBudgetPolicy`.
- `Papers.arxiv_2602_09127.ver_tradeoff_globalTarget`,
  `Papers.arxiv_2602_09127.ver_tradeoff_decoupledClaim`: specializations of `ver_tradeoff` to
  `IsGlobalTargetChannel` and `IsDecoupledClaimChannel`.

## Source correspondence

- `sections/theory.tex`: Theorem `\label{thm:ver-tradeoff}`.
- `sections/appendices.tex`: proof of `thm:ver-tradeoff` (`lines 50–174`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide source notes.
-/

public section

namespace Papers.arxiv_2602_09127

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

private lemma indepFun_zero_measure {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (f : Ω → α) (g : Ω → β) : IndepFun f g (0 : Measure Ω) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _; simp

private lemma sum_fiber_eq_of_measurable {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (ν : Measure Ω) {X : Ω → α}
    (hX : Measurable X) {Q : Set Ω} (hQ : MeasurableSet Q) :
    ν Q = ∑ a : α, ν ({ω | X ω = a} ∩ Q) := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset α)) (fun a : α ↦ {ω | X ω = a} ∩ Q) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.2 fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  have hun : (⋃ a ∈ (Finset.univ : Finset α), {ω | X ω = a} ∩ Q) = Q := by ext ω; simp
  conv_lhs => rw [← hun]
  exact measure_biUnion_finset hdisj fun a _ ↦ (hX (measurableSet_singleton a)).inter hQ

private lemma indepFun_verif_i_rest_priv {Ω 𝓣 𝓩 𝓥 𝓦 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓣] [MeasurableSingletonClass 𝓣] [MeasurableSpace 𝓩]
    [MeasurableSpace 𝓥] [MeasurableSpace 𝓦] {K B : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Ω → 𝓣} {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥}
    {Wpriv : Ω → 𝓦} {S : Ω → Fin K → Bool} {p J Iver : ℝ}
    (hchan : IsHaystackChannel P Θ T Z V p J Iver)
    (hpol : IsBudgetPolicy B P Θ T Z V Wpriv S) (i : Fin K) (θ : 𝓣) (b : Bool) :
    IndepFun (V i)
      (fun ω ↦ ((fun k ↦ Z k ω,
        fun j : {j : Fin K // j ≠ i} ↦ (T j.1 ω, V j.1 ω)), Wpriv ω))
      (ProbabilityTheory.cond P {ω | Θ ω = θ ∧ T i ω = b}) := by
  by_cases h0 : P {ω | Θ ω = θ ∧ T i ω = b} = 0
  · rw [ProbabilityTheory.cond_eq_zero.2 (Or.inr h0)]; exact indepFun_zero_measure _ _
  · have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) h0
    let U_base : Ω → (𝓣 × Bool) ×
        (𝓥 × (Fin K → 𝓩) × ({j : Fin K // j ≠ i} → Bool × 𝓥)) := fun ω ↦
      ((Θ ω, T i ω), (V i ω, (fun k ↦ Z k ω, fun j ↦ (T j.1 ω, V j.1 ω))))
    have hmZ_other : Measurable (fun ω ↦
        (fun k ↦ Z k ω, fun j : {j : Fin K // j ≠ i} ↦ (T j.1 ω, V j.1 ω))) :=
      (measurable_pi_iff.2 hchan.measurable_screen).prodMk (measurable_pi_iff.2 fun j ↦
        (hchan.measurable_type j.1).prodMk (hchan.measurable_verif j.1))
    have hmU_base : Measurable U_base :=
      (hchan.measurable_theta.prodMk (hchan.measurable_type i)).prodMk
        ((hchan.measurable_verif i).prodMk hmZ_other)
    let pack : 𝓣 × (Fin K → Bool × 𝓩 × 𝓥) → (𝓣 × Bool) ×
        (𝓥 × (Fin K → 𝓩) × ({j : Fin K // j ≠ i} → Bool × 𝓥)) := fun q ↦
      ((q.1, (q.2 i).1),
       ((q.2 i).2.2, (fun k ↦ (q.2 k).2.1, fun j ↦ ((q.2 j.1).1, (q.2 j.1).2.2))))
    have hind_cond := indepFun_cond_inter_preimage hmU_base hpol.measurable_priv
      (hpol.priv_indep.symm.comp (by fun_prop : Measurable pack) measurable_id)
      (A := {(θ, b)} ×ˢ Set.univ) (B := Set.univ)
      ((measurableSet_singleton (θ, b)).prod MeasurableSet.univ) MeasurableSet.univ
    rw [show U_base ⁻¹' ({(θ, b)} ×ˢ Set.univ) ∩ Wpriv ⁻¹' Set.univ =
        {ω | Θ ω = θ ∧ T i ω = b} by ext ω; simp [U_base]] at hind_cond
    exact indepFun_prod_right_of_indepFun (hchan.measurable_verif i) hmZ_other
      hpol.measurable_priv (hind_cond.comp measurable_snd measurable_id)
      (hchan.verif_condIndep i θ b)

private lemma map_prod_eq_cond_of_haystack {Ω 𝓣 𝓩 𝓥 𝓦 : Type*} [MeasurableSpace Ω]
    [Finite 𝓣] [MeasurableSpace 𝓣] [MeasurableSingletonClass 𝓣]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] [MeasurableSpace 𝓦]
    {K B : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Ω → 𝓣} {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥}
    {Wpriv : Ω → 𝓦} {S : Ω → Fin K → Bool} {p J Iver : ℝ}
    (hchan : IsHaystackChannel P Θ T Z V p J Iver)
    (hpol : IsBudgetPolicy B P Θ T Z V Wpriv S) (i : Fin K)
    {g : (Fin K → 𝓩) × 𝓦 → (Fin K → Bool)} (hg : Measurable g)
    (hSg : ∀ ω, S ω = g (fun k ↦ Z k ω, Wpriv ω)) (b : Bool)
    (hPb0 : P ({ω | S ω i = true} ∩ {ω | T i ω = b}) ≠ 0) :
    (ProbabilityTheory.cond P ({ω | S ω i = true} ∩ {ω | T i ω = b})).map
        (fun ω ↦ (Θ ω, V i ω)) =
      (ProbabilityTheory.cond P {ω | T i ω = b}).map (fun ω ↦ (Θ ω, V i ω)) := by
  classical
  let _ := Fintype.ofFinite 𝓣
  let ZW : Ω → (Fin K → 𝓩) × 𝓦 := fun ω ↦ (fun k ↦ Z k ω, Wpriv ω)
  have hmZW : Measurable ZW :=
    (measurable_pi_iff.2 hchan.measurable_screen).prodMk hpol.measurable_priv
  let AS_zw : Set ((Fin K → 𝓩) × 𝓦) := {zw | g zw i = true}
  have hmAS_zw : MeasurableSet AS_zw :=
    ((measurable_pi_apply i).comp hg) (measurableSet_singleton true)
  have hmSi : MeasurableSet {ω | S ω i = true} := by
    rw [show {ω | S ω i = true} = ZW ⁻¹' AS_zw by ext ω; simp [AS_zw, ZW, hSg]]; exact hmZW hmAS_zw
  have hmTib : MeasurableSet {ω | T i ω = b} :=
    (hchan.measurable_type i) (measurableSet_singleton b)
  have hP_Tib0 : P {ω | T i ω = b} ≠ 0 :=
    fun hz ↦ hPb0 (measure_mono_null Set.inter_subset_right hz)
  let μ_S := ProbabilityTheory.cond P ({ω | S ω i = true} ∩ {ω | T i ω = b})
  let μ_b := ProbabilityTheory.cond P {ω | T i ω = b}
  have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) hPb0
  have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) hP_Tib0
  have hTZW_Θ : IndepFun (fun ω ↦ (T i ω, ZW ω)) Θ P := by
    let q : 𝓣 × (Fin K → Bool × 𝓩 × 𝓥) → 𝓣 × (Fin K → Bool × 𝓩) :=
      fun x ↦ (x.1, fun k ↦ ((x.2 k).1, (x.2 k).2.1))
    have h_comp := indepFun_prod_right_of_indepFun hchan.measurable_theta
      (measurable_pi_iff.2 fun k ↦ (hchan.measurable_type k).prodMk (hchan.measurable_screen k))
      hpol.measurable_priv (hpol.priv_indep.symm.comp (by fun_prop : Measurable q) measurable_id)
      hchan.screen_indep_theta.symm
    let q2 : (Fin K → Bool × 𝓩) × 𝓦 → Bool × ((Fin K → 𝓩) × 𝓦) :=
      fun x ↦ ((x.1 i).1, (fun k ↦ (x.1 k).2, x.2))
    exact (h_comp.comp measurable_id (by fun_prop : Measurable q2)).symm
  have hZW_cond_V : ∀ θ : 𝓣, IndepFun (V i) ZW
      (ProbabilityTheory.cond P {ω | Θ ω = θ ∧ T i ω = b}) := fun θ ↦
    (indepFun_verif_i_rest_priv hchan hpol i θ b).comp measurable_id
      (measurable_fst.fst.prodMk measurable_snd)
  refine Measure.ext_prod fun {A_Θ A_V} hA_Θ hA_V ↦ ?_
  have hmAV_ev : MeasurableSet (Θ ⁻¹' A_Θ ∩ V i ⁻¹' A_V) :=
    (hchan.measurable_theta hA_Θ).inter (hchan.measurable_verif i hA_V)
  rw [Measure.map_apply (hchan.measurable_theta.prodMk (hchan.measurable_verif i)) (hA_Θ.prod hA_V),
    Measure.map_apply (hchan.measurable_theta.prodMk (hchan.measurable_verif i)) (hA_Θ.prod hA_V),
    show (fun ω ↦ (Θ ω, V i ω)) ⁻¹' (A_Θ ×ˢ A_V) = Θ ⁻¹' A_Θ ∩ V i ⁻¹' A_V from rfl,
    sum_fiber_eq_of_measurable μ_S hchan.measurable_theta hmAV_ev,
    sum_fiber_eq_of_measurable μ_b hchan.measurable_theta hmAV_ev]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  have hmθ : MeasurableSet {ω | Θ ω = θ} := hchan.measurable_theta (measurableSet_singleton θ)
  by_cases hθA : θ ∈ A_Θ
  · have he1 : {ω | Θ ω = θ} ∩ (Θ ⁻¹' A_Θ ∩ V i ⁻¹' A_V) = {ω | Θ ω = θ} ∩ V i ⁻¹' A_V := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, h1.symm ▸ hθA, h3⟩⟩
    rw [he1]
    have hprod_S : P ({ω | Θ ω = θ} ∩ ({ω | S ω i = true} ∩ {ω | T i ω = b})) =
        P {ω | Θ ω = θ} * P ({ω | S ω i = true} ∩ {ω | T i ω = b}) := by
      rw [show {ω | S ω i = true} ∩ {ω | T i ω = b} = (fun ω ↦ (T i ω, ZW ω)) ⁻¹' ({b} ×ˢ AS_zw)
          by ext ω; simp [AS_zw, ZW, hSg]; tauto, Set.inter_comm]
      exact (hTZW_Θ.measure_inter_preimage_eq_mul ({b} ×ˢ AS_zw) {θ}
        ((measurableSet_singleton b).prod hmAS_zw) (measurableSet_singleton θ)).trans (mul_comm _ _)
    have hprod_b : P ({ω | Θ ω = θ} ∩ {ω | T i ω = b}) = P {ω | Θ ω = θ} * P {ω | T i ω = b} :=
      Set.inter_comm _ _ ▸
        ((hTZW_Θ.comp measurable_fst measurable_id).measure_inter_preimage_eq_mul
          {b} {θ} (measurableSet_singleton b) (measurableSet_singleton θ)).trans (mul_comm _ _)
    by_cases hθ0 : P {ω | Θ ω = θ} = 0
    · have h1 : μ_S {ω | Θ ω = θ} = 0 := by
        dsimp only [μ_S]; rw [ProbabilityTheory.cond_apply (hmSi.inter hmTib),
          show ({ω | S ω i = true} ∩ {ω | T i ω = b}) ∩ {ω | Θ ω = θ} =
            {ω | Θ ω = θ} ∩ ({ω | S ω i = true} ∩ {ω | T i ω = b}) by ext; simp [and_comm],
          hprod_S, hθ0, zero_mul, mul_zero]
      have h2 : μ_b {ω | Θ ω = θ} = 0 := by
        dsimp only [μ_b]; rw [ProbabilityTheory.cond_apply hmTib, Set.inter_comm, hprod_b, hθ0,
          zero_mul, mul_zero]
      rw [measure_mono_null Set.inter_subset_left h1, measure_mono_null Set.inter_subset_left h2]
    · have h0b : P ({ω | Θ ω = θ} ∩ {ω | T i ω = b}) ≠ 0 := hprod_b ▸ mul_ne_zero hθ0 hP_Tib0
      have h0_bθ : P {ω | Θ ω = θ ∧ T i ω = b} ≠ 0 := by
        rwa [show {ω | Θ ω = θ ∧ T i ω = b} = {ω | Θ ω = θ} ∩ {ω | T i ω = b} by ext; simp]
      have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) h0_bθ
      have hind_V := (hZW_cond_V θ).measure_inter_preimage_eq_mul A_V AS_zw hA_V hmAS_zw
      have hm_bθ : MeasurableSet {ω | Θ ω = θ ∧ T i ω = b} := hmθ.inter hmTib
      rw [ProbabilityTheory.cond_apply hm_bθ, ProbabilityTheory.cond_apply hm_bθ,
        ProbabilityTheory.cond_apply hm_bθ,
        show {ω | Θ ω = θ ∧ T i ω = b} ∩ (V i ⁻¹' A_V ∩ ZW ⁻¹' AS_zw) =
            ({ω | S ω i = true} ∩ {ω | T i ω = b}) ∩ ({ω | Θ ω = θ} ∩ V i ⁻¹' A_V) by
            ext ω; simp [AS_zw, ZW, hSg]; tauto,
        show {ω | Θ ω = θ ∧ T i ω = b} ∩ ZW ⁻¹' AS_zw =
            {ω | Θ ω = θ} ∩ ({ω | S ω i = true} ∩ {ω | T i ω = b}) by
            ext ω; simp [AS_zw, ZW, hSg]; tauto,
        show {ω | Θ ω = θ ∧ T i ω = b} ∩ V i ⁻¹' A_V =
            {ω | T i ω = b} ∩ ({ω | Θ ω = θ} ∩ V i ⁻¹' A_V) by ext ω; simp; tauto,
        show {ω | Θ ω = θ ∧ T i ω = b} = {ω | Θ ω = θ} ∩ {ω | T i ω = b} by ext ω; simp]
        at hind_V
      have hc := congrArg (P ({ω | Θ ω = θ} ∩ {ω | T i ω = b}) * ·) hind_V
      rw [← mul_assoc, ENNReal.mul_inv_cancel h0b (measure_ne_top P _), one_mul, hprod_S, hprod_b,
        ENNReal.mul_inv (Or.inl hθ0) (Or.inl (measure_ne_top P _))] at hc
      have hc2 : P (({ω | S ω i = true} ∩ {ω | T i ω = b}) ∩ ({ω | Θ ω = θ} ∩ V i ⁻¹' A_V)) =
          (P {ω | T i ω = b})⁻¹ * P ({ω | T i ω = b} ∩ ({ω | Θ ω = θ} ∩ V i ⁻¹' A_V)) *
            P ({ω | S ω i = true} ∩ {ω | T i ω = b}) := by
        calc _ = (P {ω | Θ ω = θ} * P {ω | T i ω = b}) *
              (((P {ω | Θ ω = θ})⁻¹ * (P {ω | T i ω = b})⁻¹ *
                P ({ω | T i ω = b} ∩ ({ω | Θ ω = θ} ∩ V i ⁻¹' A_V))) *
              ((P {ω | Θ ω = θ})⁻¹ * (P {ω | T i ω = b})⁻¹ *
                (P {ω | Θ ω = θ} * P ({ω | S ω i = true} ∩ {ω | T i ω = b})))) := hc
          _ = (P {ω | Θ ω = θ} * (P {ω | Θ ω = θ})⁻¹) *
                (P {ω | T i ω = b} * (P {ω | T i ω = b})⁻¹) *
                ((P {ω | Θ ω = θ})⁻¹ * P {ω | Θ ω = θ}) *
                ((P {ω | T i ω = b})⁻¹ * P ({ω | T i ω = b} ∩ ({ω | Θ ω = θ} ∩ V i ⁻¹' A_V)) *
                  P ({ω | S ω i = true} ∩ {ω | T i ω = b})) := by ring
          _ = _ := by
              rw [ENNReal.mul_inv_cancel hθ0 (measure_ne_top P _),
                ENNReal.mul_inv_cancel hP_Tib0 (measure_ne_top P _),
                ENNReal.inv_mul_cancel hθ0 (measure_ne_top P _), one_mul, one_mul, one_mul]
      dsimp only [μ_S, μ_b]
      rw [ProbabilityTheory.cond_apply (hmSi.inter hmTib), ProbabilityTheory.cond_apply hmTib, hc2,
        mul_comm ((P {ω | T i ω = b})⁻¹ * _), ← mul_assoc,
        ENNReal.inv_mul_cancel hPb0 (measure_ne_top P _), one_mul]
  · have hemp : {ω | Θ ω = θ} ∩ (Θ ⁻¹' A_Θ ∩ V i ⁻¹' A_V) = ∅ := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        Set.mem_empty_iff_false, iff_false, not_and]; rintro rfl h _; exact hθA h
    rw [hemp, measure_empty, measure_empty]

private lemma bayesLogLoss_swap_prod {Ω 𝓣 α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] (P : Measure Ω) (Θ : Ω → 𝓣)
    (A : Ω → α) (B : Ω → β) :
    bayesLogLoss P Θ (fun ω ↦ (A ω, B ω)) = bayesLogLoss P Θ (fun ω ↦ (B ω, A ω)) :=
  (bayesLogLoss_comp_measurableEquiv P Θ (fun ω ↦ (A ω, B ω)) MeasurableEquiv.prodComm).symm

private lemma ver_tradeoff_step_le_of_haystack {Ω 𝓣 𝓩 𝓥 𝓦 : Type*} [MeasurableSpace Ω]
    [Finite 𝓣] [MeasurableSpace 𝓣] [MeasurableSingletonClass 𝓣]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] [MeasurableSpace 𝓦]
    {K B : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Ω → 𝓣} {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥}
    {Wpriv : Ω → 𝓦} {S : Ω → Fin K → Bool} {p J Iver : ℝ}
    (hchan : IsHaystackChannel P Θ T Z V p J Iver)
    (hpol : IsBudgetPolicy B P Θ T Z V Wpriv S) (i : Fin K) :
    condMutualInfoBits Θ (fun ω ↦ policyTranscript (S ω) (T · ω) (V · ω) i)
      (fun ω ↦ ((fun k ↦ Z k ω, Wpriv ω),
        fun j : {j : Fin K // j < i} ↦ policyTranscript (S ω) (T · ω) (V · ω) j.1)) P ≤
      P.real {ω | S ω i = true ∧ T i ω = true} * Iver := by
  classical
  let _ := Fintype.ofFinite 𝓣
  rcases hpol.exists_rule with ⟨g, hg, hSg⟩
  let Y : Fin K → Ω → Option (Bool × 𝓥) := fun k ω ↦ policyTranscript (S ω) (T · ω) (V · ω) k
  let W_i : Ω → ((Fin K → 𝓩) × 𝓦) × ({j : Fin K // j < i} → Option (Bool × 𝓥)) :=
    fun ω ↦ ((fun k ↦ Z k ω, Wpriv ω), fun j ↦ Y j.1 ω)
  have hmS_fn : Measurable S := by
    rw [show S = fun ω ↦ g (fun k ↦ Z k ω, Wpriv ω) from funext hSg]
    exact hg.comp ((measurable_pi_iff.2 hchan.measurable_screen).prodMk hpol.measurable_priv)
  have hmY : ∀ k, Measurable (Y k) := fun k ↦ by
    have hmSk : Measurable (fun ω ↦ S ω k) := (measurable_pi_apply k).comp hmS_fn
    rw [show Y k = fun ω ↦ if S ω k then some (T k ω, V k ω) else none from funext fun ω ↦ by
      simp [Y, policyTranscript_apply, verifTranscript_def]]
    exact Measurable.ite (hmSk (measurableSet_singleton true))
      (Option.measurable_some.comp ((hchan.measurable_type k).prodMk (hchan.measurable_verif k)))
      measurable_const
  have hmW : Measurable W_i :=
    ((measurable_pi_iff.2 hchan.measurable_screen).prodMk hpol.measurable_priv).prodMk
      (measurable_pi_iff.2 fun j ↦ hmY j.1)
  let A_i : Set (((Fin K → 𝓩) × 𝓦) × ({j : Fin K // j < i} → Option (Bool × 𝓥))) :=
    {w | g w.1 i = true}
  have hmA : MeasurableSet A_i :=
    ((measurable_pi_apply i).comp (hg.comp measurable_fst)) (measurableSet_singleton true)
  have hWi_pre : W_i ⁻¹' A_i = {ω | S ω i = true} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, A_i, W_i, hSg]
  have hcond_eq := condMutualInfoBits_eq_mul_cond_of_eq_comp_on_compl P hmA measurable_const
    hchan.measurable_theta (hmY i) hmW (g := fun _ ↦ none) fun ω hna ↦ by
      have hsf : S ω i = false := Bool.eq_false_iff.2 fun hst ↦ hna (by
        change g (fun k ↦ Z k ω, Wpriv ω) i = true; rwa [← hSg])
      simp [Y, policyTranscript_apply, hsf]
  rw [hWi_pre] at hcond_eq
  by_cases hSi0 : P {ω | S ω i = true} = 0
  · rw [hcond_eq, show P.real {ω | S ω i = true} = 0 by simp [measureReal_def, hSi0], zero_mul]
    have hI_nn : 0 ≤ Iver := by
      rw [← hchan.verif_informative i, verifInfo_def]; exact mutualInfoBits_nonneg _ _ _
    exact mul_nonneg measureReal_nonneg hI_nn
  · let P_i := ProbabilityTheory.cond P {ω | S ω i = true}
    have _ : IsProbabilityMeasure P_i := ProbabilityTheory.cond_isProbabilityMeasure hSi0
    have hmSi : MeasurableSet {ω | S ω i = true} :=
      ((measurable_pi_apply i).comp hmS_fn) (measurableSet_singleton true)
    have hae_Si : ∀ᵐ ω ∂P_i, S ω i = true := by
      rw [ae_iff, ProbabilityTheory.cond_apply hmSi,
        show {ω | S ω i = true} ∩ {ω | ¬S ω i = true} = ∅ by ext; simp, measure_empty, mul_zero]
    have hlog_eq1 : bayesLogLoss P_i Θ (fun ω ↦ (W_i ω, Y i ω)) =
        bayesLogLoss P_i Θ (fun ω ↦ ((W_i ω, T i ω), V i ω)) := by
      let ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
      let γ_Wi := ((Fin K → 𝓩) × 𝓦) × ({j : Fin K // j < i} → Option (Bool × 𝓥))
      have hlog_ae : bayesLogLoss P_i Θ (fun ω ↦ (W_i ω, Y i ω)) =
          bayesLogLoss P_i Θ (fun ω ↦ (W_i ω, some (T i ω, V i ω))) :=
        bayesLogLoss_congr_ae P_i Filter.EventuallyEq.rfl
          (hae_Si.mono fun ω hω ↦ Prod.ext rfl (by simp [Y, policyTranscript_apply, hω]))
      have hlog_opt : bayesLogLoss P_i Θ (fun ω ↦ (W_i ω, some (T i ω, V i ω))) =
          bayesLogLoss P_i Θ (fun ω ↦ (W_i ω, (T i ω, V i ω))) := le_antisymm
        (bayesLogLoss_le_comp P_i Θ _ (f := fun p : γ_Wi × Option (Bool × 𝓥) ↦
          (p.1, p.2.elim (false, V i ω₀) id))
          (measurable_fst.prodMk ((Option.measurable_elim (false, V i ω₀)
            measurable_id).comp measurable_snd)))
        (bayesLogLoss_le_comp P_i Θ _ (f := fun p : γ_Wi × (Bool × 𝓥) ↦ (p.1, some p.2))
          (measurable_fst.prodMk (Option.measurable_some.comp measurable_snd)))
      exact hlog_ae.trans (hlog_opt.trans (bayesLogLoss_comp_measurableEquiv P_i Θ
        (fun ω ↦ ((W_i ω, T i ω), V i ω)) MeasurableEquiv.prodAssoc))
    let U_other : Ω → {j : Fin K // j ≠ i} → Bool × 𝓩 × 𝓥 :=
      fun ω j ↦ (T j.1 ω, Z j.1 ω, V j.1 ω)
    have hmU_other : Measurable U_other := measurable_pi_iff.2 fun j ↦
      (hchan.measurable_type j.1).prodMk
        ((hchan.measurable_screen j.1).prodMk (hchan.measurable_verif j.1))
    have hsplit_indep :
        IndepFun (fun ω ↦ (T i ω, Z i ω)) (fun ω ↦ (Θ ω, (U_other ω, Wpriv ω))) P := by
      let pack : 𝓣 × (Fin K → Bool × 𝓩 × 𝓥) →
          (Bool × 𝓩) × (𝓣 × ({j : Fin K // j ≠ i} → Bool × 𝓩 × 𝓥)) :=
        fun q ↦ (((q.2 i).1, (q.2 i).2.1), (q.1, fun j ↦ q.2 j.1))
      have h_pair := indepFun_prod_right_of_indepFun
        ((hchan.measurable_type i).prodMk (hchan.measurable_screen i))
        (hchan.measurable_theta.prodMk hmU_other) hpol.measurable_priv
        (hpol.priv_indep.symm.comp (by fun_prop : Measurable pack) measurable_id)
        (indepFun_screen_i_other_of_haystack hchan i)
      exact h_pair.comp measurable_id
        (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    let γ_Wi := ((Fin K → 𝓩) × 𝓦) × ({j : Fin K // j < i} → Option (Bool × 𝓥))
    let δ_i := ({j : Fin K // j ≠ i} → Bool × 𝓩 × 𝓥) × 𝓦
    let φ_i : 𝓩 × δ_i → γ_Wi := fun p ↦
      ((fun k ↦ if hk : k = i then p.1 else (p.2.1 ⟨k, hk⟩).2.1, p.2.2),
       fun j ↦ if g (fun k ↦ if hk : k = i then p.1 else (p.2.1 ⟨k, hk⟩).2.1, p.2.2) j.1
         then some ((p.2.1 ⟨j.1, j.2.ne⟩).1, (p.2.1 ⟨j.1, j.2.ne⟩).2.2) else none)
    have hm_φ : Measurable φ_i := by
      have hmZ : Measurable (fun p : 𝓩 × δ_i ↦
          fun k : Fin K ↦ if hk : k = i then p.1 else (p.2.1 ⟨k, hk⟩).2.1) :=
        measurable_pi_iff.2 fun k ↦
          if hk : k = i then by simp only [hk, ↓reduceDIte]; exact measurable_fst
          else by
            simp only [hk, ↓reduceDIte]
            exact measurable_snd.fst.comp
              ((measurable_pi_apply (⟨k, hk⟩ : {r : Fin K // r ≠ i})).comp measurable_snd.fst)
      have hmZW := hmZ.prodMk measurable_snd.snd
      refine hmZW.prodMk (measurable_pi_iff.2 fun j ↦ Measurable.ite
        (((measurable_pi_apply j.1).comp (hg.comp hmZW)) (measurableSet_singleton true))
        (Option.measurable_some.comp
          ((measurable_fst.comp ((measurable_pi_apply
            (⟨j.1, j.2.ne⟩ : {r : Fin K // r ≠ i})).comp measurable_snd.fst)).prodMk
            (measurable_snd.snd.comp ((measurable_pi_apply
              (⟨j.1, j.2.ne⟩ : {r : Fin K // r ≠ i})).comp measurable_snd.fst))))
        measurable_const)
    have hWi_eq : ∀ ω, φ_i (Z i ω, (U_other ω, Wpriv ω)) = W_i ω := fun ω ↦ by
      refine Prod.ext (Prod.ext (funext fun k ↦ ?_) rfl) (funext fun j ↦ ?_)
      · by_cases hk : k = i <;> [subst hk; skip] <;> simp [φ_i, W_i, U_other, *]
      · have hZ_eq' : (fun k : Fin K ↦ if hk : k = i then Z i ω else Z k ω) =
            (fun k ↦ Z k ω) := funext fun k ↦ by
          by_cases hk : k = i <;> [subst hk; skip] <;> simp [*]
        dsimp only [φ_i, W_i, Y, U_other]
        rw [hZ_eq', ← hSg, policyTranscript_apply, verifTranscript_def]
    have hT_cond := bayesLogLoss_cond_eq_of_indepFun hchan.measurable_theta
      (hchan.measurable_type i) (hchan.measurable_screen i) (hmU_other.prodMk hpol.measurable_priv)
      hm_φ ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
      (fun b d ↦ by simp [φ_i]) hsplit_indep hmA
    rw [show (fun ω ↦ φ_i (Z i ω, (U_other ω, Wpriv ω))) ⁻¹' A_i = {ω | S ω i = true} by
      rw [show (fun ω ↦ φ_i (Z i ω, (U_other ω, Wpriv ω))) = W_i from funext hWi_eq]
      exact hWi_pre] at hT_cond
    simp_rw [hWi_eq] at hT_cond
    have h_step_pi : condMutualInfoBits Θ (V i) (fun ω ↦ (W_i ω, T i ω)) P_i ≤
        P_i.real {ω | T i ω = true} * Iver := by
      rw [condMutualInfoBits_def, bayesLogLoss_swap_prod P_i Θ W_i (T i),
        bayesLogLoss_prod_fintype_eq_sum (B := T i) P_i hchan.measurable_theta
          (hchan.measurable_type i) hmW,
        show (fun ω ↦ ((W_i ω, T i ω), V i ω)) =
            (MeasurableEquiv.prodAssoc.symm.trans
              (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl 𝓥))) ∘
              fun ω ↦ (T i ω, (W_i ω, V i ω)) from rfl,
        bayesLogLoss_comp_measurableEquiv,
        bayesLogLoss_prod_fintype_eq_sum (B := T i) P_i hchan.measurable_theta
          (hchan.measurable_type i) (hmW.prodMk (hchan.measurable_verif i)),
        ← Finset.sum_sub_distrib, Fintype.sum_bool]
      simp_rw [← mul_sub, ← condMutualInfoBits_def]
      let X_other : Ω → (Fin K → 𝓩) × ({j : Fin K // j ≠ i} → Bool × 𝓥) × 𝓦 :=
        fun ω ↦ (fun k ↦ Z k ω, fun j ↦ (T j.1 ω, V j.1 ω), Wpriv ω)
      have hmX_other : Measurable X_other :=
        (measurable_pi_iff.2 hchan.measurable_screen).prodMk
          ((measurable_pi_iff.2 fun j : {j : Fin K // j ≠ i} ↦
            (hchan.measurable_type j.1).prodMk (hchan.measurable_verif j.1)).prodMk
            hpol.measurable_priv)
      let ψW : (Fin K → 𝓩) × ({j : Fin K // j ≠ i} → Bool × 𝓥) × 𝓦 → γ_Wi :=
        fun x ↦ ((x.1, x.2.2), fun j ↦
          if g (x.1, x.2.2) j.1 then some (x.2.1 ⟨j.1, j.2.ne⟩) else none)
      have hm_ψW : Measurable ψW :=
        (measurable_fst.prodMk measurable_snd.snd).prodMk (measurable_pi_iff.2 fun j ↦
          Measurable.ite (((measurable_pi_apply j.1).comp
              (hg.comp (measurable_fst.prodMk measurable_snd.snd))) (measurableSet_singleton true))
            (Option.measurable_some.comp ((measurable_pi_apply
              (⟨j.1, j.2.ne⟩ : {r : Fin K // r ≠ i})).comp measurable_snd.fst))
            measurable_const)
      have hψW_eq : ψW ∘ X_other = W_i := funext fun ω ↦ Prod.ext rfl (funext fun j ↦ by
        dsimp only [Function.comp_apply, ψW, X_other, W_i, Y]
        rw [← hSg, policyTranscript_apply, verifTranscript_def])
      let AS : Set ((Fin K → 𝓩) × ({j : Fin K // j ≠ i} → Bool × 𝓥) × 𝓦) :=
        {x | g (x.1, x.2.2) i = true}
      have hmAS : MeasurableSet AS :=
        ((measurable_pi_apply i).comp (hg.comp (measurable_fst.prodMk measurable_snd.snd)))
          (measurableSet_singleton true)
      have hAS_pre : X_other ⁻¹' AS = {ω | S ω i = true} := by
        ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, AS, X_other, hSg]
      have hcond_V_W : ∀ (b : Bool) (θ : 𝓣),
          IndepFun (V i) W_i (ProbabilityTheory.cond P_i {ω | T i ω = b ∧ Θ ω = θ}) := fun b θ ↦ by
        have hP_cond : ProbabilityTheory.cond P_i {ω | T i ω = b ∧ Θ ω = θ} =
            ProbabilityTheory.cond (ProbabilityTheory.cond P {ω | Θ ω = θ ∧ T i ω = b})
              (X_other ⁻¹' AS) := by
          have hm_bθ : MeasurableSet {ω | T i ω = b ∧ Θ ω = θ} :=
            ((hchan.measurable_type i) (measurableSet_singleton b)).inter
              (hchan.measurable_theta (measurableSet_singleton θ))
          change ProbabilityTheory.cond (ProbabilityTheory.cond P {ω | S ω i = true})
              {ω | T i ω = b ∧ Θ ω = θ} = _
          rw [hAS_pre, cond_cond_eq_cond_inter_of_right P {ω | S ω i = true} hm_bθ,
            cond_cond_eq_cond_inter_of_right P {ω | Θ ω = θ ∧ T i ω = b} hmSi]
          congr 1; ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
        rw [hP_cond]
        by_cases h0 : P {ω | Θ ω = θ ∧ T i ω = b} = 0
        · rw [ProbabilityTheory.cond_eq_zero.2 (Or.inr h0),
            ProbabilityTheory.cond_eq_zero.2 (Or.inr (by simp))]; exact indepFun_zero_measure _ _
        · have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) h0
          have hev : (V i) ⁻¹' Set.univ ∩ X_other ⁻¹' AS = X_other ⁻¹' AS := by ext; simp
          have hm_swap : Measurable (fun x :
              ((Fin K → 𝓩) × ({j : Fin K // j ≠ i} → Bool × 𝓥)) × 𝓦 ↦
              (x.1.1, x.1.2, x.2)) :=
            measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
          have hcond2 := hev ▸ indepFun_cond_inter_preimage (hchan.measurable_verif i)
            hmX_other ((indepFun_verif_i_rest_priv hchan hpol i θ b).comp measurable_id hm_swap)
            MeasurableSet.univ hmAS
          rw [← hψW_eq]; exact hcond2.comp measurable_id hm_ψW
      have hterm_le : ∀ b : Bool, P_i {ω | T i ω = b} ≠ 0 →
          condMutualInfoBits Θ (V i) W_i (ProbabilityTheory.cond P_i {ω | T i ω = b}) ≤
            mutualInfoBits Θ (V i) (ProbabilityTheory.cond P {ω | T i ω = b}) := fun b hb0 ↦ by
        let μ_ib := ProbabilityTheory.cond P_i {ω | T i ω = b}
        have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P_i) hb0
        have hPb0 : P ({ω | S ω i = true} ∩ {ω | T i ω = b}) ≠ 0 :=
          fun hz ↦ hb0 (by rw [ProbabilityTheory.cond_apply hmSi, hz, mul_zero])
        have hcmi := condMutualInfoBits_le_mutualInfoBits_of_cond_indep
          (μ := μ_ib) hchan.measurable_theta hmW (hchan.measurable_verif i) fun θ ↦ by
            have hc := cond_cond_eq_cond_inter_of_right P_i {ω | T i ω = b}
              (hchan.measurable_theta (measurableSet_singleton θ))
            change IndepFun (V i) W_i
              (ProbabilityTheory.cond (ProbabilityTheory.cond P_i {ω | T i ω = b}) {ω | Θ ω = θ})
            rw [show {ω | Θ ω = θ} = Θ ⁻¹' {θ} from rfl, hc,
              show {ω | T i ω = b} ∩ Θ ⁻¹' {θ} = {ω | T i ω = b ∧ Θ ω = θ} from rfl]
            exact hcond_V_W b θ
        have hmap_eq : μ_ib.map (fun ω ↦ (Θ ω, V i ω)) =
            (ProbabilityTheory.cond P {ω | T i ω = b}).map (fun ω ↦ (Θ ω, V i ω)) := by
          have heq_m : μ_ib = ProbabilityTheory.cond P ({ω | S ω i = true} ∩ {ω | T i ω = b}) :=
            cond_cond_eq_cond_inter_of_right P {ω | S ω i = true}
              ((hchan.measurable_type i) (measurableSet_singleton b))
          exact heq_m ▸ map_prod_eq_cond_of_haystack hchan hpol i hg hSg b hPb0
        exact hcmi.trans_eq (by
          rw [mutualInfoBits_def, mutualInfoBits_def, mutualInfoRV_def, mutualInfoRV_def, hmap_eq])
      have hfalse0 : P_i.real {ω | T i ω = false} *
          condMutualInfoBits Θ (V i) W_i (ProbabilityTheory.cond P_i {ω | T i ω = false}) = 0 := by
        by_cases hTi0 : P_i {ω | T i ω = false} = 0
        · simp [measureReal_def, hTi0]
        · have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P_i) hTi0
          have hP_Ti_f0 : P {ω | T i ω = false} ≠ 0 := fun hz ↦ hTi0 (by
            rw [ProbabilityTheory.cond_apply hmSi,
              measure_mono_null Set.inter_subset_right hz, mul_zero])
          have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) hP_Ti_f0
          have hmi0 : mutualInfoBits Θ (V i) (ProbabilityTheory.cond P {ω | T i ω = false}) = 0 :=
            mutualInfoBits_eq_zero_of_indepFun hchan.measurable_theta.aemeasurable
              (hchan.measurable_verif i).aemeasurable (hchan.verif_uninformative i).symm
          rw [le_antisymm ((hterm_le false hTi0).trans_eq hmi0)
            (condMutualInfoBits_nonneg _ Θ (V i) W_i), mul_zero]
      have htrue_le : P_i.real {ω | T i ω = true} *
          condMutualInfoBits Θ (V i) W_i (ProbabilityTheory.cond P_i {ω | T i ω = true}) ≤
          P_i.real {ω | T i ω = true} * Iver := by
        by_cases hTi1 : P_i {ω | T i ω = true} = 0
        · simp [measureReal_def, hTi1]
        · exact mul_le_mul_of_nonneg_left
            ((hterm_le true hTi1).trans_eq (by rw [← verifInfo_def, hchan.verif_informative i]))
            measureReal_nonneg
      linarith
    rw [hcond_eq, condMutualInfoBits_def, hlog_eq1, hT_cond]
    rw [condMutualInfoBits_def] at h_step_pi
    have h_mul : P.real {ω | S ω i = true} * (P_i.real {ω | T i ω = true} * Iver) =
        P.real {ω | S ω i = true ∧ T i ω = true} * Iver := by
      rw [← mul_assoc, measureReal_def, measureReal_def, measureReal_def,
        ProbabilityTheory.cond_apply hmSi, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ← mul_assoc, mul_inv_cancel₀ (ENNReal.toReal_pos hSi0 (measure_ne_top P _)).ne', one_mul]
      congr 2
    exact (mul_le_mul_of_nonneg_left h_step_pi measureReal_nonneg).trans_eq h_mul

private lemma sum_prob_inter_le_of_budget {Ω : Type*} [MeasurableSpace Ω] {K B : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {S : Ω → Fin K → Bool}
    (hS : ∀ i, Measurable fun ω ↦ S ω i)
    (hB : ∀ᵐ ω ∂P, (∑ i : Fin K, if S ω i then (1 : ℕ) else 0) ≤ B) :
    ∑ i : Fin K, P.real {ω | S ω i = true} ≤ (B : ℝ) := by
  have hint : ∀ i : Fin K, Integrable (fun ω ↦ if S ω i then (1 : ℝ) else 0) P := fun i ↦
    Integrable.of_bound (Measurable.ite ((hS i) (measurableSet_singleton true))
      measurable_const measurable_const).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by by_cases h : S ω i = true <;> simp [h])
  have hint_sum : Integrable (fun ω ↦ ∑ i : Fin K, if S ω i then (1 : ℝ) else 0) P :=
    Integrable.of_bound (Finset.measurable_sum Finset.univ fun i _ ↦
      Measurable.ite ((hS i) (measurableSet_singleton true)) measurable_const
        measurable_const).aestronglyMeasurable (K : ℝ) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ by
        split_ifs <;> norm_num)]
      calc ∑ i : Fin K, (if S ω i then (1 : ℝ) else 0) ≤ ∑ _ : Fin K, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
        _ = (K : ℝ) := by simp)
  have hsum_eq : ∑ i : Fin K, P.real {ω | S ω i = true} =
      ∫ ω, ∑ i : Fin K, (if S ω i then (1 : ℝ) else 0) ∂P := by
    rw [integral_finsetSum _ fun i _ ↦ hint i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : (fun ω ↦ if S ω i then (1 : ℝ) else 0) =
        ((fun ω ↦ S ω i) ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases h : S ω i = true <;> simp [h]
    rw [heq, integral_indicator ((hS i) (measurableSet_singleton true)),
      setIntegral_one_eq_measureReal (μ := P)]
    rfl
  rw [hsum_eq]
  calc ∫ ω, ∑ i : Fin K, (if S ω i then (1 : ℝ) else 0) ∂P
      ≤ ∫ _ : Ω, (B : ℝ) ∂P := integral_mono_ae hint_sum
        (integrable_const _) (hB.mono fun ω hω ↦ by
          have hcast : ((∑ i : Fin K, if S ω i then (1 : ℕ) else 0 : ℕ) : ℝ) ≤ B :=
            Nat.cast_le.2 hω
          simpa using hcast)
    _ = (B : ℝ) := by simp [measureReal_def]

/-- Chain-rule verification bound on a haystack channel: for any $(K, B)$-budget policy,
$\mathrm{H}(\Theta) - D(K, B) \le I_{\mathrm{ver}} \sum_{i=1}^K \mathbb{P}(S_i = 1, T_i = 1)$. -/
theorem entropyBits_sub_policyBayesRisk_le_verifInfo_mul_hits {Ω 𝓣 𝓩 𝓥 𝓦 : Type*}
    [MeasurableSpace Ω] [Fintype 𝓣] [MeasurableSpace 𝓣] [MeasurableSingletonClass 𝓣]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] [MeasurableSpace 𝓦] {K B : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Θ : Ω → 𝓣} {T : Fin K → Ω → Bool}
    {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥} {Wpriv : Ω → 𝓦} {S : Ω → Fin K → Bool}
    {p J Iver : ℝ} (hchan : IsHaystackChannel P Θ T Z V p J Iver)
    (hpol : IsBudgetPolicy B P Θ T Z V Wpriv S) :
    entropyBits Θ P - policyBayesRisk P Θ T Z V S ≤
      Iver * ∑ i : Fin K, P.real {ω | S ω i = true ∧ T i ω = true} := by
  have hmZ : Measurable (fun ω k ↦ Z k ω) := measurable_pi_iff.2 hchan.measurable_screen
  have hZW_indep : IndepFun Θ (fun ω ↦ (fun k ↦ Z k ω, Wpriv ω)) P := by
    have hZ_Θ : IndepFun (fun ω k ↦ Z k ω) Θ P :=
      hchan.screen_indep_theta.comp
        (measurable_pi_iff.2 fun k ↦ measurable_snd.comp (measurable_pi_apply k)) measurable_id
    let pack : 𝓣 × (Fin K → Bool × 𝓩 × 𝓥) → 𝓣 × (Fin K → 𝓩) :=
      fun q ↦ (q.1, fun k ↦ (q.2 k).2.1)
    exact indepFun_prod_right_of_indepFun hchan.measurable_theta hmZ hpol.measurable_priv
      (hpol.priv_indep.symm.comp (by fun_prop : Measurable pack) measurable_id) hZ_Θ.symm
  have hloss_ZW : bayesLogLoss P Θ (fun ω ↦ (fun k ↦ Z k ω, Wpriv ω)) = entropyBits Θ P :=
    bayesLogLoss_eq_entropyBits_of_indepFun P hchan.measurable_theta
      (hmZ.prodMk hpol.measurable_priv) hZW_indep
  have hmono : policyBayesRisk P Θ T Z V S ≥
      bayesLogLoss P Θ (fun ω ↦ ((fun k ↦ Z k ω, Wpriv ω),
        policyTranscript (S ω) (T · ω) (V · ω))) := by
    rw [policyBayesRisk_def]
    let proj : ((Fin K → 𝓩) × 𝓦) × (Fin K → Option (Bool × 𝓥)) →
        (Fin K → 𝓩) × (Fin K → Option (Bool × 𝓥)) := fun q ↦ (q.1.1, q.2)
    exact bayesLogLoss_le_comp P Θ _ (measurable_fst.fst.prodMk measurable_snd : Measurable proj)
  have hcr := condMutualInfoBits_chainRule_fin P Θ (fun ω ↦ (fun k ↦ Z k ω, Wpriv ω))
    (fun i ω ↦ policyTranscript (S ω) (T · ω) (V · ω) i)
  have hsum_step : ∑ i : Fin K, condMutualInfoBits Θ
        (fun ω ↦ policyTranscript (S ω) (T · ω) (V · ω) i)
        (fun ω ↦ ((fun k ↦ Z k ω, Wpriv ω),
          fun j : {j : Fin K // j < i} ↦ policyTranscript (S ω) (T · ω) (V · ω) j.1)) P ≤
      (∑ i : Fin K, P.real {ω | S ω i = true ∧ T i ω = true}) * Iver := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ ver_tradeoff_step_le_of_haystack hchan hpol i
  linarith

/-- **Theorem 6 (`thm:ver-tradeoff`, `eq:ver-tradeoff`)**: Fundamental inspection–verification
converse tradeoff under Bayes log-loss for any $(K, B)$-budget policy with $K > 0$:
$\mathrm{H}(\Theta) - D(K, B) \le B \cdot I_{\mathrm{ver}}
\left( p + \sqrt{\frac{\ln 2}{2}} \sqrt{\frac{J K}{B}} \right)$. -/
theorem ver_tradeoff {Ω 𝓣 𝓩 𝓥 𝓦 : Type*} [MeasurableSpace Ω] [Fintype 𝓣] [MeasurableSpace 𝓣]
    [MeasurableSingletonClass 𝓣] [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] [MeasurableSpace 𝓦]
    {K B : ℕ} (hK : 0 < K) {P : Measure Ω} [IsProbabilityMeasure P] {Θ : Ω → 𝓣}
    {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥} {Wpriv : Ω → 𝓦}
    {S : Ω → Fin K → Bool} {p J Iver : ℝ}
    (hchan : IsHaystackChannel P Θ T Z V p J Iver)
    (hpol : IsBudgetPolicy B P Θ T Z V Wpriv S) :
    entropyBits Θ P - policyBayesRisk P Θ T Z V S ≤
      (B : ℝ) * Iver * (p + √(Real.log 2 / 2) * √(J * (K : ℝ) / (B : ℝ))) := by
  classical
  have _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  rcases hpol.exists_rule with ⟨g, hg, hSg⟩
  have hmZ : Measurable (fun ω k ↦ Z k ω) := measurable_pi_iff.2 hchan.measurable_screen
  have hmS_fn : Measurable S := by
    rw [show S = fun ω ↦ g (fun k ↦ Z k ω, Wpriv ω) from funext hSg]
    exact hg.comp (hmZ.prodMk hpol.measurable_priv)
  have hmSi : ∀ i : Fin K, Measurable fun ω ↦ S ω i := fun i ↦ (measurable_pi_apply i).comp hmS_fn
  have hIver_nn : 0 ≤ Iver := by
    rw [← hchan.verif_informative ⟨0, hK⟩, verifInfo_def]; exact mutualInfoBits_nonneg _ _ _
  have hJ_nn : 0 ≤ J := by
    rw [← hchan.screen_quality ⟨0, hK⟩, screeningQuality_def]; exact mutualInfoBits_nonneg _ _ _
  have hgap_le := entropyBits_sub_policyBayesRisk_le_verifInfo_mul_hits hchan hpol
  have hq_bound : ∑ i : Fin K, P.real {ω | S ω i = true ∧ T i ω = true} ≤
      (B : ℝ) * p + √((Real.log 2 / 2) * J * (K : ℝ) * (B : ℝ)) := by
    have hα_sum : ∑ i : Fin K, P.real {ω | S ω i = true} ≤ (B : ℝ) :=
      sum_prob_inter_le_of_budget P hmSi hpol.budget_ae
    have hterm : ∀ i : Fin K, P.real {ω | S ω i = true ∧ T i ω = true} ≤
        P.real {ω | S ω i = true} * p +
          √((Real.log 2 / 2) * J) * √(P.real {ω | S ω i = true}) := fun i ↦ by
      set αi := P.real {ω | S ω i = true}
      by_cases hSi0 : P {ω | S ω i = true} = 0
      · have h0 : P.real {ω | S ω i = true ∧ T i ω = true} = 0 := by
          rw [measureReal_def,
            measure_mono_null (s := {ω | S ω i = true ∧ T i ω = true})
              (t := {ω | S ω i = true}) (fun _ h ↦ h.1) hSi0, ENNReal.toReal_zero]
        have hα0 : αi = 0 := by simp [αi, measureReal_def, hSi0]
        rw [h0, hα0, zero_mul, Real.sqrt_zero, mul_zero, add_zero]
      · have hα_pos : 0 < αi := ENNReal.toReal_pos hSi0 (measure_ne_top P _)
        have hZW_other : IndepFun (fun ω ↦ (fun j : {j : Fin K // j ≠ i} ↦ Z j.1 ω, Wpriv ω))
            (fun ω ↦ (T i ω, Z i ω)) P := by
          have h1 : IndepFun (fun ω ↦ (T i ω, Z i ω))
              (fun ω (j : {j : Fin K // j ≠ i}) ↦ Z j.1 ω) P :=
            (indepFun_screen_i_other_of_haystack hchan i).comp measurable_id
              (measurable_pi_iff.2 fun j ↦
                measurable_snd.fst.comp ((measurable_pi_apply j).comp measurable_snd))
          have hmZ_other : Measurable (fun ω (j : {j : Fin K // j ≠ i}) ↦ Z j.1 ω) :=
            measurable_pi_iff.2 fun j ↦ hchan.measurable_screen j.1
          let pack : 𝓣 × (Fin K → Bool × 𝓩 × 𝓥) →
              (Bool × 𝓩) × ({j : Fin K // j ≠ i} → 𝓩) :=
            fun q ↦ (((q.2 i).1, (q.2 i).2.1), fun j ↦ (q.2 j.1).2.1)
          have h2 := indepFun_prod_right_of_indepFun
            ((hchan.measurable_type i).prodMk (hchan.measurable_screen i)) hmZ_other
            hpol.measurable_priv
            (hpol.priv_indep.symm.comp (by fun_prop : Measurable pack) measurable_id) h1
          exact h2.symm
        let g_i : 𝓩 × (({j : Fin K // j ≠ i} → 𝓩) × 𝓦) → Bool := fun p ↦
          g (fun k ↦ if hk : k = i then p.1 else p.2.1 ⟨k, hk⟩, p.2.2) i
        have hm_gi : Measurable g_i := by
          have hmZ_rec : Measurable (fun p : 𝓩 × (({j : Fin K // j ≠ i} → 𝓩) × 𝓦) ↦
              fun k : Fin K ↦ if hk : k = i then p.1 else p.2.1 ⟨k, hk⟩) :=
            measurable_pi_iff.2 fun k ↦
              if hk : k = i then by simp only [hk, ↓reduceDIte]; exact measurable_fst
              else by
                simp only [hk, ↓reduceDIte]
                exact (measurable_pi_apply (⟨k, hk⟩ : {j : Fin K // j ≠ i})).comp
                  measurable_snd.fst
          exact (measurable_pi_apply i).comp (hg.comp (hmZ_rec.prodMk measurable_snd.snd))
        have hSg_i : ∀ ω, S ω i = g_i (Z i ω, (fun j ↦ Z j.1 ω, Wpriv ω)) := fun ω ↦ by
          have hZeq : (fun k : Fin K ↦ if hk : k = i then Z i ω else Z k ω) =
              fun k ↦ Z k ω := funext fun k ↦ by
            by_cases hk : k = i <;> [subst hk; skip] <;> simp [*]
          dsimp only [g_i]; rw [hZeq, ← hSg]
        have hen := enrichment_bound (isScreeningRecord_of_haystack hchan i)
          ((measurable_pi_iff.2 fun j : {j : Fin K // j ≠ i} ↦
            hchan.measurable_screen j.1).prodMk hpol.measurable_priv)
          hZW_other ⟨g_i, hm_gi, hSg_i⟩
        rw [hchan.screen_quality i] at hen
        have hcond_eq : αi * (ProbabilityTheory.cond P {ω | S ω i = true}).real {ω | T i ω = true} =
            P.real {ω | S ω i = true ∧ T i ω = true} := by
          have hmSi_set : MeasurableSet {ω | S ω i = true} :=
            (hmSi i) (measurableSet_singleton true)
          have hα_ne : (P {ω | S ω i = true}).toReal ≠ 0 := hα_pos.ne'
          rw [show αi = (P {ω | S ω i = true}).toReal from rfl, measureReal_def, measureReal_def,
            ProbabilityTheory.cond_apply hmSi_set, ENNReal.toReal_mul, ENNReal.toReal_inv,
            ← mul_assoc, mul_inv_cancel₀ hα_ne, one_mul]
          congr 2
        have hmul := mul_le_mul_of_nonneg_left hen hα_pos.le
        rw [hcond_eq, mul_add] at hmul
        refine hmul.trans_eq ?_
        have hsq : αi * √((Real.log 2 / (2 * αi)) * J) = √((Real.log 2 / 2) * J) * √αi := by
          calc αi * √((Real.log 2 / (2 * αi)) * J)
              = √(αi ^ 2) * √((Real.log 2 / (2 * αi)) * J) := by rw [Real.sqrt_sq hα_pos.le]
            _ = √(αi ^ 2 * ((Real.log 2 / (2 * αi)) * J)) :=
                (Real.sqrt_mul (sq_nonneg αi) _).symm
            _ = √(((Real.log 2 / 2) * J) * αi) := by
                congr 1; field_simp
            _ = √((Real.log 2 / 2) * J) * √αi :=
                Real.sqrt_mul (mul_nonneg (by positivity) hJ_nn) αi
        rw [hsq]
    have hsum1 : ∑ i : Fin K, P.real {ω | S ω i = true ∧ T i ω = true} ≤
        (∑ i : Fin K, P.real {ω | S ω i = true}) * p +
          √((Real.log 2 / 2) * J) * ∑ i : Fin K, √(P.real {ω | S ω i = true}) := by
      calc ∑ i : Fin K, P.real {ω | S ω i = true ∧ T i ω = true}
          ≤ ∑ i : Fin K, (P.real {ω | S ω i = true} * p +
              √((Real.log 2 / 2) * J) * √(P.real {ω | S ω i = true})) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (∑ i : Fin K, P.real {ω | S ω i = true}) * p +
              √((Real.log 2 / 2) * J) * ∑ i : Fin K, √(P.real {ω | S ω i = true}) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hjensen : ∑ i : Fin K, √(P.real {ω | S ω i = true}) ≤
        √((K : ℝ) * ∑ i : Fin K, P.real {ω | S ω i = true}) := by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin K))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ √(P.real {ω | S ω i = true}))
      have hcs' : ∑ i : Fin K, √(P.real {ω | S ω i = true}) ≤
          √(K : ℝ) * √(∑ i : Fin K, P.real {ω | S ω i = true}) := by
        simpa [Real.sq_sqrt measureReal_nonneg] using hcs
      exact hcs'.trans_eq (Real.sqrt_mul (Nat.cast_nonneg K) _).symm
    have hK_mul : (∑ i : Fin K, P.real {ω | S ω i = true}) * p ≤ (B : ℝ) * p :=
      mul_le_mul_of_nonneg_right hα_sum hchan.hp.1.le
    have hsqrt_le : √((Real.log 2 / 2) * J) * ∑ i : Fin K, √(P.real {ω | S ω i = true}) ≤
        √((Real.log 2 / 2) * J * (K : ℝ) * (B : ℝ)) := by
      calc √((Real.log 2 / 2) * J) * ∑ i : Fin K, √(P.real {ω | S ω i = true})
          ≤ √((Real.log 2 / 2) * J) * √((K : ℝ) * ∑ i : Fin K, P.real {ω | S ω i = true}) :=
            mul_le_mul_of_nonneg_left hjensen (Real.sqrt_nonneg _)
        _ ≤ √((Real.log 2 / 2) * J) * √((K : ℝ) * (B : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
              (mul_le_mul_of_nonneg_left hα_sum (Nat.cast_nonneg K))) (Real.sqrt_nonneg _)
        _ = √((Real.log 2 / 2) * J * (K : ℝ) * (B : ℝ)) := by
            rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    linarith
  by_cases hB0 : B = 0
  · have hα_sum := sum_prob_inter_le_of_budget P hmSi hpol.budget_ae
    have h0 : ∑ i : Fin K, P.real {ω | S ω i = true ∧ T i ω = true} = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm ((measureReal_mono
          (s₁ := {ω | S ω i = true ∧ T i ω = true}) (s₂ := {ω | S ω i = true})
          (fun _ h ↦ h.1) (measure_ne_top P _)).trans
        ((Finset.single_le_sum (f := fun j ↦ P.real {ω | S ω j = true})
          (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ i)).trans
          (by simpa [hB0] using hα_sum))) measureReal_nonneg
    simp only [hB0, Nat.cast_zero, div_zero, Real.sqrt_zero, mul_zero, zero_mul, add_zero]
    rw [h0, mul_zero] at hgap_le; exact hgap_le
  · have hBpos : (0 : ℝ) < B := Nat.cast_pos.2 (Nat.pos_of_ne_zero hB0)
    have hrw : (B : ℝ) * (p + √(Real.log 2 / 2) * √(J * (K : ℝ) / (B : ℝ))) =
        (B : ℝ) * p + √((Real.log 2 / 2) * J * (K : ℝ) * (B : ℝ)) := by
      calc (B : ℝ) * (p + √(Real.log 2 / 2) * √(J * (K : ℝ) / (B : ℝ)))
          = (B : ℝ) * p + (√((B : ℝ) ^ 2) * √(Real.log 2 / 2)) * √(J * (K : ℝ) / (B : ℝ)) := by
            rw [mul_add, ← mul_assoc, Real.sqrt_sq hBpos.le]
        _ = (B : ℝ) * p + √((B : ℝ) ^ 2 * (Real.log 2 / 2) * (J * (K : ℝ) / (B : ℝ))) := by
            rw [← Real.sqrt_mul (sq_nonneg (B : ℝ)), ← Real.sqrt_mul (by positivity)]
        _ = (B : ℝ) * p + √((Real.log 2 / 2) * J * (K : ℝ) * (B : ℝ)) := by
            congr 2; field_simp
    calc entropyBits Θ P - policyBayesRisk P Θ T Z V S
        ≤ Iver * ∑ i : Fin K, P.real {ω | S ω i = true ∧ T i ω = true} := hgap_le
      _ ≤ Iver * ((B : ℝ) * p + √((Real.log 2 / 2) * J * (K : ℝ) * (B : ℝ))) :=
          mul_le_mul_of_nonneg_left hq_bound hIver_nn
      _ = (B : ℝ) * Iver * (p + √(Real.log 2 / 2) * √(J * (K : ℝ) / (B : ℝ))) := by
          rw [← hrw]; ring

/-- **Theorem 6 (global-$\Theta$ specialization)**: inspection–verification tradeoff for
`IsGlobalTargetChannel`. -/
theorem ver_tradeoff_globalTarget {Ω 𝓣 𝓩 𝓥 𝓦 : Type*} [MeasurableSpace Ω] [Fintype 𝓣]
    [MeasurableSpace 𝓣] [MeasurableSingletonClass 𝓣] [MeasurableSpace 𝓩] [MeasurableSpace 𝓥]
    [MeasurableSpace 𝓦] {K B : ℕ} (hK : 0 < K) {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Ω → 𝓣} {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥}
    {Wpriv : Ω → 𝓦} {S : Ω → Fin K → Bool} {p J Iver : ℝ}
    (hchan : IsGlobalTargetChannel P Θ T Z V p J Iver)
    (hpol : IsBudgetPolicy B P Θ T Z V Wpriv S) :
    entropyBits Θ P - policyBayesRisk P Θ T Z V S ≤
      (B : ℝ) * Iver * (p + √(Real.log 2 / 2) * √(J * (K : ℝ) / (B : ℝ))) :=
  ver_tradeoff hK hchan.toIsHaystackChannel hpol

/-- **Theorem 6 (decoupled-claim specialization)**: inspection–verification tradeoff for
`IsDecoupledClaimChannel`. -/
theorem ver_tradeoff_decoupledClaim {Ω 𝓣₀ 𝓩 𝓥 𝓦 : Type*} [MeasurableSpace Ω] [Fintype 𝓣₀]
    [MeasurableSpace 𝓣₀] [MeasurableSingletonClass 𝓣₀] [MeasurableSpace 𝓩] [MeasurableSpace 𝓥]
    [MeasurableSpace 𝓦] {K B : ℕ} (hK : 0 < K) {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin K → Ω → 𝓣₀} {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥}
    {Wpriv : Ω → 𝓦} {S : Ω → Fin K → Bool} {p J Iver : ℝ}
    (hchan : IsDecoupledClaimChannel P Θ T Z V p J Iver)
    (hpol : IsBudgetPolicy B P (fun ω i ↦ Θ i ω) T Z V Wpriv S) :
    entropyBits (fun ω i ↦ Θ i ω) P - policyBayesRisk P (fun ω i ↦ Θ i ω) T Z V S ≤
      (B : ℝ) * Iver * (p + √(Real.log 2 / 2) * √(J * (K : ℝ) / (B : ℝ))) :=
  ver_tradeoff hK hchan.toIsHaystackChannel hpol

end Papers.arxiv_2602_09127

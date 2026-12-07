module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Brucks, Taposh Banerjee, Rahul Mishra,
   "Modeling and Quickest Detection of a Rapidly Approaching Object", arXiv:2303.02324 (v1),
   https://arxiv.org/abs/2303.02324v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02324.ChangePointModel

/-!
# Universal Asymptotic Detection Delay Lower Bound (Theorem 4.1(1))

Formalization of Section 4.2, Theorem 4.1 Part (1) of Brucks,
Banerjee, and Mishra (`arXiv:2303.02324v1`): under the change-point-dependent likelihood model
`IsChangePointLikelihoodModel` and the Lai-type lower-bound concentration condition
`condLowerBoundCond` with `0 < I`, every `ℱ`-stopping time satisfying `E_∞[τ] ≥ γ` obeys both
Pollak's and Lorden's asymptotic lower bound `((1 - ε) * log γ) / I` for sufficiently large `γ`.

## Main declarations

- `Papers.arxiv_2303_02324.thm_modifiedconds_part1`

## Source correspondence

- `SQA_exploding_qcd.tex` Section 4.2 (lines 290–308): Theorem 4.1 Part (1).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_02324

section Theorem41Part1

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private lemma withTop_natCast_eq_coe (r : ℕ) : (WithTop.some r : WithTop ℕ) = (r : WithTop ℕ) :=
  rfl

private lemma enat_toENNReal_some (r : ℕ) : ENat.toENNReal (WithTop.some r : WithTop ℕ) = r :=
  ENat.toENNReal_coe r

private lemma enat_toENNReal_le_tsum_tail (τ : Ω → WithTop ℕ) (ω : Ω) :
    ENat.toENNReal (τ ω) ≤
      ∑' k : ℕ, ({ω' | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω'}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) ω) := by
  cases hτw : τ ω with
  | top =>
    have h1 (k : ℕ) : ({ω' | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω'}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) ω) = 1 := by simp [hτw]
    simp only [h1, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero, le_top]
  | coe r =>
    rw [enat_toENNReal_some r]; rw [withTop_natCast_eq_coe] at hτw
    calc (r : ℝ≥0∞) = ∑ k ∈ Finset.range r,
            ({ω' | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) := by
          have h1 : ∀ k ∈ Finset.range r, ({ω' | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω'}.indicator
              (fun _ ↦ (1 : ℝ≥0∞)) ω) = 1 := fun k hk ↦ by
            have hmem : ω ∈ {ω' | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω'} := by
              rw [mem_ofPred_eq, hτw, Nat.cast_le]; exact Finset.mem_range.mp hk
            exact Set.indicator_of_mem hmem _
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      _ ≤ ∑' k : ℕ, ({ω' | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω'}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) ω) := sum_le_tsum _

private lemma preChange_tail_sum_le_arlFalseAlarm (P_inf : Measure Ω)
    {ℱ : Filtration ℕ m0} {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (M : ℕ) :
    ∑ k ∈ Finset.range M, P_inf {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω} ≤
      arlFalseAlarm P_inf τ := by
  have hsum_eq (K : ℕ) : ∑ k ∈ Finset.range K, P_inf {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω} =
      ∫⁻ ω, ∑ k ∈ Finset.range K,
        {ω' | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω'}.indicator 1 ω ∂P_inf := by
    induction K with
    | zero => simp
    | succ N ih =>
      have hs := ℱ.le N _ (measurableSet_le_stoppingTime hτ N)
      rw [Finset.sum_range_succ, ih, ← setLIntegral_one, ← lintegral_indicator hs,
        ← lintegral_add_right' _ (measurable_const.indicator hs).aemeasurable]
      simp_rw [Finset.sum_range_succ]; rfl
  rw [hsum_eq M, arlFalseAlarm_def]; refine lintegral_mono fun ω ↦ ?_
  cases hτw : τ ω with
  | top => exact le_top
  | coe r =>
    rw [enat_toENNReal_some r]; rw [withTop_natCast_eq_coe] at hτw
    have hle (k : ℕ) : ({ω' | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω'}.indicator
        (1 : Ω → ℝ≥0∞) ω) ≤ ({j ∈ Finset.range r | j = k}.card : ℝ≥0∞) := by
      by_cases hkr : k < r
      · have hmem : ω ∈ {ω' | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω'} := by
          rw [mem_ofPred_eq, hτw, Nat.cast_le]; exact hkr
        have hsing : {j ∈ Finset.range r | j = k} = {k} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hkr, h⟩⟩
        rw [Set.indicator_of_mem hmem 1, hsing, Finset.card_singleton, Nat.cast_one]
        simp only [Pi.one_apply, le_rfl]
      · have hnot : ω ∉ {ω' | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω'} := by
          rw [mem_ofPred_eq, hτw, Nat.cast_le]; omega
        rw [Set.indicator_of_notMem hnot]; exact zero_le
    calc ∑ k ∈ Finset.range M, ({ω' | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω'}.indicator
            (1 : Ω → ℝ≥0∞) ω)
        ≤ ((∑ k ∈ Finset.range M, {j ∈ Finset.range r | j = k}.card : ℕ) : ℝ≥0∞) := by
          simpa using Finset.sum_le_sum fun k _ ↦ hle k
      _ ≤ (r : ℝ≥0∞) := by
          rw [Nat.cast_le, ← Finset.card_biUnion (fun a _ b _ hab ↦
            Finset.disjoint_left.mpr fun x hx1 hx2 ↦ hab ((Finset.mem_filter.mp hx1).2.symm.trans
              (Finset.mem_filter.mp hx2).2))]
          exact (Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦
            Finset.filter_subset _ _)).trans_eq (Finset.card_range r)

private lemma antitone_toReal_sub_sum_le {f : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k) (hf1 : ∀ k, f k ≤ 1)
    (m M : ℕ) :
    ∑ k ∈ Finset.range M, (f (k + 1) - f (k + 1 + m + 1)) ≤ ((m + 1 : ℕ) : ℝ) := by
  have hzero (g : ℕ → ℝ) (hg0 : ∀ k, 0 ≤ g k) (hg1 : ∀ k, g k ≤ 1) :
      ∑ k ∈ Finset.range M, (g (k + 1) - g (k + 1 + 0 + 1)) ≤ 1 := by
    have htele : ∑ k ∈ Finset.range M, (g (k + 1) - g (k + 1 + 0 + 1)) = g 1 - g (M + 1) := by
      simp_rw [show ∀ k, g (k + 1) - g (k + 1 + 0 + 1) = g (k + 1) - g (k + 2) from fun _ ↦ rfl]
      exact Finset.sum_range_sub' (fun k ↦ g (k + 1)) M
    rw [htele]; linarith [hg1 1, hg0 (M + 1)]
  induction m with
  | zero => simpa using hzero f hf0 hf1
  | succ m ih =>
    have hsplit (k : ℕ) : f (k + 1) - f (k + 1 + (m + 1) + 1) =
        (f (k + 1) - f (k + 1 + m + 1)) +
          (f ((k + m + 1) + 1) - f ((k + m + 1) + 1 + 0 + 1)) := by
      rw [show k + 1 + (m + 1) + 1 = (k + m + 1) + 1 + 0 + 1 from by omega,
        show k + 1 + m + 1 = (k + m + 1) + 1 from by omega]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hb : ∑ k ∈ Finset.range M, (f ((k + m + 1) + 1) - f ((k + m + 1) + 1 + 0 + 1)) ≤ 1 := by
      convert hzero (fun j ↦ f (j + m + 1)) (fun j ↦ hf0 _) (fun j ↦ hf1 _) using 2 with k; ring_nf
    push_cast at ih ⊢; linarith

private lemma postChange_window_bound {P_inf : Measure Ω} {P_nu : ℕ → Measure Ω}
    {ℱ : Filtration ℕ m0} {L : ℕ → ℕ → Ω → ℝ}
    (hmodel : IsChangePointLikelihoodModel P_inf P_nu ℱ L)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {ν : ℕ} (hν : 1 ≤ ν) (m : ℕ) (c : ℝ) :
    P_nu ν {ω | ((ν : ℕ) : WithTop ℕ) ≤ τ ω ∧ τ ω ≤ ((ν + m : ℕ) : WithTop ℕ)} ≤
      ENNReal.ofReal (Real.exp c) *
        P_inf {ω | ((ν : ℕ) : WithTop ℕ) ≤ τ ω ∧ τ ω ≤ ((ν + m : ℕ) : WithTop ℕ)} +
      condEssSup (P_nu ν) (ℱ (ν - 1))
        (({ω' | c ≤ ((Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
          fun t ↦ ∑ i ∈ Finset.Icc ν (ν + t), Real.log (L i ν ω'))}).indicator 1) *
        P_inf {ω | ((ν : ℕ) : WithTop ℕ) ≤ τ ω} := by
  rcases (isChangePointLikelihoodModel_iff.mp hmodel) with
    ⟨hP_inf, hP_nu_prob, hL_meas, hL_pos, hpre, hcom, _, _, _⟩
  have : IsProbabilityMeasure (P_nu ν) := hP_nu_prob ν hν
  let Z (i k : ℕ) (ω : Ω) : ℝ := Real.log (L i k ω)
  let E (t : ℕ) : Set Ω := {ω | τ ω = ((ν + t : ℕ) : WithTop ℕ)}
  let G (t : ℕ) : Set Ω := E t ∩ {ω | ∑ i ∈ Finset.Icc ν (ν + t), Z i ν ω < c}
  let B (t : ℕ) : Set Ω := E t \ G t
  let S : Set Ω := {ω' | c ≤ ((Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
    fun t ↦ ∑ i ∈ Finset.Icc ν (ν + t), Z i ν ω')}
  have hE_meas (t : ℕ) : MeasurableSet[ℱ (ν + t)] (E t) := by
    have heq : E t = {ω | τ ω ≤ ((ν + t : ℕ) : WithTop ℕ)} \
        {ω | τ ω ≤ ((ν + t - 1 : ℕ) : WithTop ℕ)} := by
      ext ω; simp only [E, mem_ofPred_eq, Set.mem_sdiff]
      cases τ ω with
      | top => simp [-Nat.cast_add]
      | coe r => simp only [withTop_natCast_eq_coe, Nat.cast_inj, Nat.cast_le]; omega
    rw [heq]; exact (hτ (ν + t)).diff (ℱ.mono (Nat.sub_le _ _) _ (hτ (ν + t - 1)))
  have hG_meas (t : ℕ) : MeasurableSet[ℱ (ν + t)] (G t) := by
    refine (hE_meas t).inter ?_
    let _ : MeasurableSpace Ω := ℱ (ν + t)
    exact measurableSet_lt (Finset.measurable_fun_sum (M := ℝ) (Finset.Icc ν (ν + t)) fun i hi ↦
      Real.measurable_log.comp (((hL_meas ν hν i (Finset.mem_Icc.mp hi).1).mono
        (ℱ.mono (Finset.mem_Icc.mp hi).2)).measurable)) measurable_const
  have hE_disj : (Finset.range (m + 1) : Set ℕ).PairwiseDisjoint E := fun a _ b _ hab ↦
    Set.disjoint_left.mpr fun ω ha hb ↦ hab (Nat.add_left_cancel (Nat.cast_inj.mp
      (ha.symm.trans hb)))
  have hWin_eq : {ω | ((ν : ℕ) : WithTop ℕ) ≤ τ ω ∧ τ ω ≤ ((ν + m : ℕ) : WithTop ℕ)} =
      ⋃ t ∈ Finset.range (m + 1), E t := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, E]
    cases τ ω with
    | top => simp [-Nat.cast_add]
    | coe r =>
      simp only [withTop_natCast_eq_coe, Nat.cast_le, Nat.cast_inj]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨r - ν, by omega, by omega⟩, fun ⟨t, ht, hrt⟩ ↦ ⟨by omega, by omega⟩⟩
  have hG_bound (t : ℕ) : P_nu ν (G t) ≤ ENNReal.ofReal (Real.exp c) * P_inf (G t) := by
    rw [hcom ν hν (ν + t) (Nat.le_add_right ν t) (G t) (hG_meas t), ← setLIntegral_const]
    refine setLIntegral_mono' (ℱ.le (ν + t) _ (hG_meas t)) fun ω hω ↦ ENNReal.ofReal_le_ofReal ?_
    have hpos : ∀ i ∈ Finset.Icc ν (ν + t), 0 < L i ν ω :=
      fun i hi ↦ hL_pos ν hν i (Finset.mem_Icc.mp hi).1 ω
    rw [← Real.exp_log (Finset.prod_pos hpos), Real.log_prod (fun i hi ↦ (hpos i hi).ne')]
    exact Real.exp_le_exp.mpr hω.2.le
  have hB_sub : (⋃ t ∈ Finset.range (m + 1), B t) ⊆
      {ω | ((ν : ℕ) : WithTop ℕ) ≤ τ ω} ∩ S := by
    rintro ω ⟨_, ⟨t, rfl⟩, _, ⟨ht, rfl⟩, ⟨hEt, hnotG⟩⟩
    have hge : c ≤ ∑ i ∈ Finset.Icc ν (ν + t), Z i ν ω := by
      by_contra hlt; exact hnotG ⟨hEt, not_le.mp hlt⟩
    refine ⟨?_, hge.trans (Finset.le_sup' (fun s ↦ ∑ i ∈ Finset.Icc ν (ν + s), Z i ν ω) ht)⟩
    rw [mem_ofPred_eq, hEt]; exact Nat.cast_le.mpr (Nat.le_add_right ν t)
  have hS_meas : MeasurableSet S := by
    have hm : Measurable ((Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
        fun t ω' ↦ ∑ i ∈ Finset.Icc ν (ν + t), Z i ν ω') :=
      Finset.measurable_sup' (α := ℝ) (δ := Ω) Finset.nonempty_range_add_one fun t _ ↦
        Finset.measurable_fun_sum (M := ℝ) (Finset.Icc ν (ν + t)) fun i hi ↦
          Real.measurable_log.comp (((hL_meas ν hν i (Finset.mem_Icc.mp hi).1).mono
            (ℱ.le i)).measurable)
    have hm' : Measurable (fun ω' ↦ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
        fun t ↦ ∑ i ∈ Finset.Icc ν (ν + t), Z i ν ω') := by
      convert hm using 1; ext ω'; simp [Finset.sup'_apply]
    exact measurableSet_le measurable_const hm'
  have hge_meas : MeasurableSet[ℱ (ν - 1)] {ω | ((ν : ℕ) : WithTop ℕ) ≤ τ ω} := by
    simpa only [Nat.sub_add_cancel hν] using measurableSet_le_stoppingTime hτ (ν - 1)
  have hpre_eq := hpre ν hν (ν - 1) (Nat.sub_lt hν Nat.zero_lt_one) _ hge_meas
  calc P_nu ν {ω | ((ν : ℕ) : WithTop ℕ) ≤ τ ω ∧ τ ω ≤ ((ν + m : ℕ) : WithTop ℕ)}
      = ∑ t ∈ Finset.range (m + 1), P_nu ν (E t) := by
        rw [hWin_eq, measure_biUnion_finset hE_disj (fun t _ ↦ ℱ.le (ν + t) _ (hE_meas t))]
    _ = (∑ t ∈ Finset.range (m + 1), P_nu ν (G t)) +
          (∑ t ∈ Finset.range (m + 1), P_nu ν (B t)) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hGE : G t ⊆ E t := inter_subset_left; dsimp only [B]
        conv_lhs => rw [← union_eq_right.mpr hGE]
        exact (measure_add_sdiff (t := E t) (ℱ.le (ν + t) _ (hG_meas t)).nullMeasurableSet).symm
    _ ≤ ENNReal.ofReal (Real.exp c) *
          P_inf {ω | ((ν : ℕ) : WithTop ℕ) ≤ τ ω ∧ τ ω ≤ ((ν + m : ℕ) : WithTop ℕ)} +
          condEssSup (P_nu ν) (ℱ (ν - 1)) (S.indicator 1) *
            P_inf {ω | ((ν : ℕ) : WithTop ℕ) ≤ τ ω} := by
        refine add_le_add ?_ ?_
        · rw [hWin_eq, measure_biUnion_finset hE_disj (fun t _ ↦ ℱ.le (ν + t) _ (hE_meas t)),
            Finset.mul_sum]
          exact Finset.sum_le_sum fun t _ ↦ (hG_bound t).trans
            (mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) zero_le)
        · rw [← measure_biUnion_finset (hE_disj.mono fun _ ↦ Set.sdiff_subset)
            (fun t _ ↦ (ℱ.le (ν + t) _ (hE_meas t)).diff (ℱ.le (ν + t) _ (hG_meas t)))]
          exact ((measure_mono hB_sub).trans
            (measure_inter_le_condEssSup_mul hge_meas hS_meas)).trans_eq
            (congrArg _ hpre_eq)

private lemma exp_floor_mul_eventually_lt {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ γ₀ > 1, ∀ γ ≥ γ₀,
      ((Nat.floor (b * Real.log γ) + 1 : ℕ) : ℝ) * Real.exp (- a * Real.log γ) < c := by
  let L₀ : ℝ := max 1 (2 * (b + 1) / (a ^ 2 * c) + 1)
  refine ⟨Real.exp L₀, Real.one_lt_exp_iff.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),
    fun γ hγ ↦ ?_⟩
  have hlog : L₀ ≤ Real.log γ := (Real.le_log_iff_exp_le ((Real.exp_pos L₀).trans_le hγ)).mpr hγ
  have hlog_pos : 0 < Real.log γ := zero_lt_one.trans_le ((le_max_left _ _).trans hlog)
  have hfl : ((Nat.floor (b * Real.log γ) + 1 : ℕ) : ℝ) ≤ (b + 1) * Real.log γ := by
    push_cast; nlinarith [Nat.floor_le (mul_nonneg hb.le hlog_pos.le), (le_max_left _ _).trans hlog]
  have hexp_ge : (a * Real.log γ) ^ 2 / 2 ≤ Real.exp (a * Real.log γ) := by
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg ha.le hlog_pos.le) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith [mul_nonneg ha.le hlog_pos.le]
  rw [neg_mul, Real.exp_neg]
  have hbound : ((Nat.floor (b * Real.log γ) + 1 : ℕ) : ℝ) * (Real.exp (a * Real.log γ))⁻¹ ≤
      2 * (b + 1) / (a ^ 2 * Real.log γ) := by
    calc ((Nat.floor (b * Real.log γ) + 1 : ℕ) : ℝ) * (Real.exp (a * Real.log γ))⁻¹
        ≤ ((b + 1) * Real.log γ) * ((a * Real.log γ) ^ 2 / 2)⁻¹ :=
          mul_le_mul hfl (inv_anti₀ (by positivity) hexp_ge)
            (inv_nonneg.mpr (Real.exp_pos _).le) (by positivity)
      _ = 2 * (b + 1) / (a ^ 2 * Real.log γ) := by field_simp [ha.ne', hlog_pos.ne']
  refine hbound.trans_lt ?_; rw [div_lt_iff₀ (by positivity)]
  have hmul := (div_le_iff₀ (by positivity : 0 < a ^ 2 * c)).mp
    (by linarith [(le_max_right _ _).trans hlog] : 2 * (b + 1) / (a ^ 2 * c) ≤ Real.log γ - 1)
  linarith [show 0 < a ^ 2 * c by positivity]

/-- **Theorem 4.1 Part (1)** (, Eq. 301–308): under `condLowerBoundCond`
with `0 < I`, for every `ε > 0` there exists `γ₀ > 1` such that for all `γ ≥ γ₀` and every
`ℱ`-stopping time `τ` with `arlFalseAlarm P_inf τ ≥ γ`, both Pollak's and Lorden's worst-case
detection delays are at least `ENNReal.ofReal ((1 - ε) * Real.log γ / I)`. -/
theorem thm_modifiedconds_part1 {P_inf : Measure Ω} {P_nu : ℕ → Measure Ω}
    {ℱ : Filtration ℕ m0} {L : ℕ → ℕ → Ω → ℝ} {I : ℝ}
    (hmodel : IsChangePointLikelihoodModel P_inf P_nu ℱ L) (hI : 0 < I)
    (hlb : condLowerBoundCond P_nu ℱ (fun i k ω ↦ Real.log (L i k ω)) I) :
    ∀ ε > 0, ∃ γ₀ > 1, ∀ γ ≥ γ₀, ∀ τ : Ω → WithTop ℕ,
      IsStoppingTime ℱ τ → ENNReal.ofReal γ ≤ arlFalseAlarm P_inf τ →
        ENNReal.ofReal ((1 - ε) * Real.log γ / I) ≤ pollakWorstCaseDelay P_nu τ ∧
        ENNReal.ofReal ((1 - ε) * Real.log γ / I) ≤ lordenWorstCaseDelay P_nu ℱ τ := by
  intro ε hε
  rw [condLowerBoundCond_def] at hlb
  have hmodel' := isChangePointLikelihoodModel_iff.mp hmodel
  by_cases hε1 : 1 ≤ ε
  · refine ⟨2, by norm_num, fun γ hγ _ _ _ ↦ ?_⟩
    rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.log_nonneg (by linarith))) hI.le)]
    exact ⟨zero_le, zero_le⟩
  push Not at hε1; have h1e : 0 < 1 - ε / 2 := by linarith
  let cε : ℝ := (ε / 2) / (1 - ε / 2); have hcε : 0 < cε := div_pos (by linarith) h1e
  let δ : ℝ := (ε / 4) / (1 - ε / 2); have hδ : 0 < δ := div_pos (by linarith) h1e
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (ENNReal.tendsto_nhds_zero.mp (hlb δ hδ)
    (ENNReal.ofReal (cε / 2)) (ENNReal.ofReal_pos.mpr (by linarith)))
  obtain ⟨γ₁, hγ₁, hasymp⟩ := exp_floor_mul_eventually_lt (a := ε / 4)
    (b := (1 - ε / 2) / I) (c := cε / 2) (by linarith) (div_pos h1e hI) (by linarith)
  let γ₀ : ℝ := max γ₁ (Real.exp ((N₀ : ℝ) * I / (1 - ε / 2) + 1))
  have hγ₀ : 1 < γ₀ := lt_of_lt_of_le hγ₁ (le_max_left _ _)
  refine ⟨γ₀, hγ₀, fun γ hγ τ hτ harl ↦ ?_⟩
  have hγ_pos : 0 < γ := zero_lt_one.trans (lt_of_lt_of_le hγ₀ hγ)
  let m : ℕ := Nat.floor ((1 - ε / 2) * Real.log γ / I)
  have hm_ge : N₀ ≤ m := by
    have hlog : (N₀ : ℝ) * I / (1 - ε / 2) + 1 ≤ Real.log γ :=
      (Real.le_log_iff_exp_le hγ_pos).mpr ((le_max_right _ _).trans hγ)
    have hdiv : (N₀ : ℝ) * I ≤ Real.log γ * (1 - ε / 2) := (div_le_iff₀ h1e).mp (by linarith)
    exact Nat.le_floor ((le_div_iff₀ hI).mpr (by linarith))
  have hm1_gt : (1 - ε / 2) * Real.log γ / I < ((m + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) :=
    lt_trans (div_pos (mul_pos h1e (Real.log_pos (lt_of_lt_of_le hγ₀ hγ))) hI) hm1_gt
  have hA_bound : Real.exp (I * (1 + δ) * (m : ℝ)) * ((m + 1 : ℕ) : ℝ) < (cε / 2) * γ := by
    have h1δ : (1 + δ) * (1 - ε / 2) = 1 - ε / 4 := by
      dsimp only [δ]; rw [add_mul, one_mul, div_mul_cancel₀ _ h1e.ne']; ring
    have hm_le : I * (1 + δ) * (m : ℝ) ≤ (1 - ε / 4) * Real.log γ := by
      have hfl := Nat.floor_le (div_nonneg (mul_nonneg h1e.le
        (Real.log_nonneg (lt_of_lt_of_le hγ₀ hγ).le)) hI.le)
      calc I * (1 + δ) * (m : ℝ)
          ≤ I * (1 + δ) * ((1 - ε / 2) * Real.log γ / I) :=
            mul_le_mul_of_nonneg_left hfl (by positivity)
        _ = (1 - ε / 4) * Real.log γ := by rw [← h1δ]; field_simp [hI.ne']
    have hexp_split : Real.exp ((1 - ε / 4) * Real.log γ) =
        γ * Real.exp (- (ε / 4) * Real.log γ) := by
      rw [show (1 - ε / 4) * Real.log γ = Real.log γ + (- (ε / 4) * Real.log γ) from by ring,
        Real.exp_add, Real.exp_log hγ_pos]
    have ha := hasymp γ ((le_max_left _ _).trans hγ)
    rw [show Nat.floor ((1 - ε / 2) / I * Real.log γ) = m from by
      dsimp only [m]; congr 1; ring] at ha
    calc Real.exp (I * (1 + δ) * (m : ℝ)) * ((m + 1 : ℕ) : ℝ)
        ≤ Real.exp ((1 - ε / 4) * Real.log γ) * ((m + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hm_le) hm1_pos.le
      _ = γ * (((m + 1 : ℕ) : ℝ) * Real.exp (- (ε / 4) * Real.log γ)) := by rw [hexp_split]; ring
      _ < (cε / 2) * γ := by linarith [mul_lt_mul_of_pos_left ha hγ_pos]
  have hcore : ∀ D : ℝ≥0∞,
      (∀ ν ≥ 1, ∫⁻ ω in {ω | ((ν : ℕ) : WithTop ℕ) ≤ τ ω}, pollakDelay ν τ ω ∂P_nu ν ≤
        D * P_nu ν {ω | ((ν : ℕ) : WithTop ℕ) ≤ τ ω}) →
      ENNReal.ofReal ((1 - ε) * Real.log γ / I) ≤ D := by
    intro D hD_all; by_contra hlt; push Not at hlt
    have hD_fin : D ≠ ⊤ := (hlt.trans ENNReal.ofReal_lt_top).ne
    have hD_le : D.toReal ≤ (1 - ε) * Real.log γ / I := by
      have hnonneg : 0 ≤ (1 - ε) * Real.log γ / I :=
        div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (lt_of_lt_of_le hγ₀ hγ).le)) hI.le
      simpa only [ENNReal.toReal_ofReal hnonneg] using
        (ENNReal.toReal_le_toReal hD_fin ENNReal.ofReal_ne_top).mpr hlt.le
    have : IsProbabilityMeasure P_inf := hmodel'.1
    let p (k : ℕ) : ℝ≥0∞ := P_inf {ω | ((k : ℕ) : WithTop ℕ) ≤ τ ω}
    have hp_le1 (k : ℕ) : p k ≤ 1 := (measure_mono (subset_univ _)).trans_eq measure_univ
    have hp_fin (k : ℕ) : p k ≠ ⊤ := ((hp_le1 k).trans_lt ENNReal.one_lt_top).ne
    have hp_ant : Antitone p := fun a b hab ↦
      measure_mono fun ω (hω : ((b : ℕ) : WithTop ℕ) ≤ τ ω) ↦ le_trans (Nat.cast_le.mpr hab) hω
    have hnu_step (ν : ℕ) (hν : 1 ≤ ν) :
        (cε / 2) * (p ν).toReal ≤
          Real.exp (I * (1 + δ) * (m : ℝ)) * ((p ν).toReal - (p (ν + m + 1)).toReal) := by
      have hge_meas : MeasurableSet[ℱ (ν - 1)] {ω | ((ν : ℕ) : WithTop ℕ) ≤ τ ω} := by
        simpa only [Nat.sub_add_cancel hν] using measurableSet_le_stoppingTime hτ (ν - 1)
      have hpre_eq : P_nu ν {ω | ((ν : ℕ) : WithTop ℕ) ≤ τ ω} = p ν :=
        hmodel'.2.2.2.2.1 ν hν (ν - 1) (Nat.sub_lt hν Nat.zero_lt_one) _ hge_meas
      have hmeas_tail : MeasurableSet {ω | ((ν + m + 1 : ℕ) : WithTop ℕ) ≤ τ ω} :=
        ℱ.le (ν + m) _ (measurableSet_le_stoppingTime hτ (ν + m))
      have hsub : {ω | ((ν + m + 1 : ℕ) : WithTop ℕ) ≤ τ ω} ⊆
          {ω | ((ν : ℕ) : WithTop ℕ) ≤ τ ω} :=
        fun ω (hω : ((ν + m + 1 : ℕ) : WithTop ℕ) ≤ τ ω) ↦ le_trans (Nat.cast_le.mpr (by omega)) hω
      have hdiff : {ω | ((ν : ℕ) : WithTop ℕ) ≤ τ ω} \
          {ω | ((ν + m + 1 : ℕ) : WithTop ℕ) ≤ τ ω} =
          {ω | ((ν : ℕ) : WithTop ℕ) ≤ τ ω ∧ τ ω ≤ ((ν + m : ℕ) : WithTop ℕ)} := by
        ext ω; simp only [Set.mem_sdiff, mem_ofPred_eq, not_le]
        cases τ ω with
        | top => simp
        | coe r => simp only [withTop_natCast_eq_coe, Nat.cast_le, Nat.cast_lt]; omega
      have htail_markov : ((m + 1 : ℕ) : ℝ≥0∞) *
          P_nu ν {ω | ((ν + m + 1 : ℕ) : WithTop ℕ) ≤ τ ω} ≤ D * p ν := by
        calc ((m + 1 : ℕ) : ℝ≥0∞) * P_nu ν {ω | ((ν + m + 1 : ℕ) : WithTop ℕ) ≤ τ ω}
            = ∫⁻ _ in {ω | ((ν + m + 1 : ℕ) : WithTop ℕ) ≤ τ ω},
                ((m + 1 : ℕ) : ℝ≥0∞) ∂P_nu ν := (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ ω in {ω | ((ν + m + 1 : ℕ) : WithTop ℕ) ≤ τ ω},
                pollakDelay ν τ ω ∂P_nu ν := by
              refine setLIntegral_mono' hmeas_tail fun ω hω ↦ ?_
              cases hτw : τ ω with
              | top => simp [hτw]
              | coe r =>
                rw [pollakDelay_coe ν τ hτw, Nat.cast_le]
                rw [mem_ofPred_eq, hτw, withTop_natCast_eq_coe, Nat.cast_le] at hω; omega
          _ ≤ ∫⁻ ω in {ω | ((ν : ℕ) : WithTop ℕ) ≤ τ ω}, pollakDelay ν τ ω ∂P_nu ν :=
              lintegral_mono_set hsub
          _ ≤ D * p ν := by rw [← hpre_eq]; exact hD_all ν hν
      have hdecomp : p ν =
          P_nu ν {ω | ((ν : ℕ) : WithTop ℕ) ≤ τ ω ∧ τ ω ≤ ((ν + m : ℕ) : WithTop ℕ)} +
          P_nu ν {ω | ((ν + m + 1 : ℕ) : WithTop ℕ) ≤ τ ω} := by
        rw [← hpre_eq, ← hdiff]
        exact (measure_sdiff_add_inter _ hmeas_tail).symm.trans (by rw [inter_eq_right.mpr hsub])
      have hwin_inf : P_inf {ω | ((ν : ℕ) : WithTop ℕ) ≤ τ ω ∧ τ ω ≤ ((ν + m : ℕ) : WithTop ℕ)} =
          p ν - p (ν + m + 1) := by
        rw [← hdiff, measure_sdiff hsub hmeas_tail.nullMeasurableSet (hp_fin _)]
      have hces_le : condEssSup (P_nu ν) (ℱ (ν - 1))
          (({ω' | I * (1 + δ) * (m : ℝ) ≤
            ((Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
              fun t ↦ ∑ i ∈ Finset.Icc ν (ν + t), Real.log (L i ν ω'))}).indicator 1) ≤
          ENNReal.ofReal (cε / 2) := (le_iSup₂_of_le ν hν le_rfl).trans (hN₀ m hm_ge)
      have hp_ineq : ((m + 1 : ℕ) : ℝ≥0∞) * p ν ≤
          ((m + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (I * (1 + δ) * (m : ℝ))) *
            (p ν - p (ν + m + 1)) + ENNReal.ofReal (cε / 2) * p ν) + D * p ν := by
        conv_lhs => rw [hdecomp]
        rw [mul_add]
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le) htail_markov; rw [← hwin_inf]
        exact (postChange_window_bound hmodel hτ hν m (I * (1 + δ) * (m : ℝ))).trans
          (add_le_add_right (mul_le_mul_of_nonneg_right hces_le zero_le) _)
      have htr := ENNReal.toReal_mono (by finiteness) hp_ineq
      rw [ENNReal.toReal_add (by finiteness) (by finiteness),
        ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_add (by finiteness) (by finiteness),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
        ENNReal.toReal_sub_of_le (hp_ant (by omega)) (hp_fin _),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_mul] at htr
      have hD_ratio : D.toReal ≤ (1 - cε) * ((m + 1 : ℕ) : ℝ) := by
        have h1cε : 1 - cε = (1 - ε) / (1 - ε / 2) := by
          rw [eq_div_iff h1e.ne']; dsimp only [cε]; rw [sub_mul, div_mul_cancel₀ _ h1e.ne']; ring
        have hle_prod : (1 - ε) * Real.log γ / I ≤ ((1 - ε) / (1 - ε / 2)) * ((m + 1 : ℕ) : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hI h1e]; nlinarith [(div_lt_iff₀ hI).mp hm1_gt]
        nlinarith [hD_le, h1cε, hle_prod]
      nlinarith [ENNReal.toReal_nonneg (a := p ν)]
    have hsum_bound (M : ℕ) :
        ENNReal.ofReal (cε / 2) * ∑ k ∈ Finset.range M, p (k + 1) ≤
          ENNReal.ofReal (Real.exp (I * (1 + δ) * (m : ℝ)) * ((m + 1 : ℕ) : ℝ)) := by
      have hreal : (cε / 2) * ∑ k ∈ Finset.range M, (p (k + 1)).toReal ≤
          Real.exp (I * (1 + δ) * (m : ℝ)) * ((m + 1 : ℕ) : ℝ) := by
        calc (cε / 2) * ∑ k ∈ Finset.range M, (p (k + 1)).toReal
            = ∑ k ∈ Finset.range M, (cε / 2) * (p (k + 1)).toReal := Finset.mul_sum _ _ _
          _ ≤ ∑ k ∈ Finset.range M, Real.exp (I * (1 + δ) * (m : ℝ)) *
                ((p (k + 1)).toReal - (p (k + 1 + m + 1)).toReal) :=
              Finset.sum_le_sum fun k _ ↦ hnu_step (k + 1) (Nat.succ_pos k)
          _ = Real.exp (I * (1 + δ) * (m : ℝ)) *
                ∑ k ∈ Finset.range M, ((p (k + 1)).toReal - (p (k + 1 + m + 1)).toReal) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ Real.exp (I * (1 + δ) * (m : ℝ)) * ((m + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left (antitone_toReal_sub_sum_le (fun _ ↦ ENNReal.toReal_nonneg)
                (fun k ↦ (ENNReal.toReal_le_toReal (hp_fin k) ENNReal.one_ne_top).mpr (hp_le1 k))
                m M) (Real.exp_nonneg _)
      have hof := ENNReal.ofReal_le_ofReal hreal
      rw [ENNReal.ofReal_mul (by linarith),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)] at hof
      simpa only [ENNReal.ofReal_toReal (hp_fin _)] using hof
    have harl_le : ENNReal.ofReal (cε / 2) * ENNReal.ofReal γ ≤
        ENNReal.ofReal (Real.exp (I * (1 + δ) * (m : ℝ)) * ((m + 1 : ℕ) : ℝ)) := by
      calc ENNReal.ofReal (cε / 2) * ENNReal.ofReal γ
          ≤ ENNReal.ofReal (cε / 2) * arlFalseAlarm P_inf τ :=
            mul_le_mul_of_nonneg_left harl zero_le
        _ = ENNReal.ofReal (cε / 2) * ∑' k : ℕ, p (k + 1) := by
            congr 1; refine le_antisymm ?_ ?_
            · calc arlFalseAlarm P_inf τ
                  ≤ ∫⁻ ω, ∑' k : ℕ, ({ω' | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω'}.indicator
                      (fun _ ↦ (1 : ℝ≥0∞)) ω) ∂P_inf := by
                    rw [arlFalseAlarm_def]; exact lintegral_mono (enat_toENNReal_le_tsum_tail τ)
                _ = ∑' k : ℕ, p (k + 1) := by
                    rw [lintegral_tsum fun k ↦ (measurable_const.indicator
                      (ℱ.le k _ (measurableSet_le_stoppingTime hτ k))).aemeasurable]
                    refine tsum_congr fun k ↦ ?_
                    have hs := ℱ.le k _ (measurableSet_le_stoppingTime hτ k)
                    rw [lintegral_indicator hs, setLIntegral_one]
            · rw [ENNReal.tsum_eq_iSup_nat]
              exact iSup_le (preChange_tail_sum_le_arlFalseAlarm P_inf hτ)
        _ = ⨆ M : ℕ, (ENNReal.ofReal (cε / 2) * ∑ k ∈ Finset.range M, p (k + 1)) := by
            rw [ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup]
        _ ≤ ENNReal.ofReal (Real.exp (I * (1 + δ) * (m : ℝ)) * ((m + 1 : ℕ) : ℝ)) :=
            iSup_le hsum_bound
    rw [← ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_le_ofReal_iff (by positivity)] at harl_le
    linarith
  refine ⟨hcore (pollakWorstCaseDelay P_nu τ) fun ν hν ↦ ?_,
    hcore (lordenWorstCaseDelay P_nu ℱ τ) fun ν hν ↦ ?_⟩
  · have hle : (∫⁻ ω in {ω | ((ν : ℕ) : WithTop ℕ) ≤ τ ω}, pollakDelay ν τ ω ∂P_nu ν) /
        P_nu ν {ω | ((ν : ℕ) : WithTop ℕ) ≤ τ ω} ≤ pollakWorstCaseDelay P_nu τ := by
      rw [pollakWorstCaseDelay_def]; exact le_iSup₂_of_le ν hν le_rfl
    rcases eq_or_ne (P_nu ν {ω | ((ν : ℕ) : WithTop ℕ) ≤ τ ω}) 0 with h0 | hne
    · simp [h0, Measure.restrict_eq_zero.mpr h0]
    · have : IsProbabilityMeasure (P_nu ν) := hmodel'.2.1 ν hν
      exact (ENNReal.div_le_iff hne (measure_ne_top _ _)).mp hle
  · have : IsProbabilityMeasure (P_nu ν) := hmodel'.2.1 ν hν
    have hge_meas : MeasurableSet[ℱ (ν - 1)] {ω | ((ν : ℕ) : WithTop ℕ) ≤ τ ω} := by
      simpa only [Nat.sub_add_cancel hν] using measurableSet_le_stoppingTime hτ (ν - 1)
    calc ∫⁻ ω in {ω | ((ν : ℕ) : WithTop ℕ) ≤ τ ω}, pollakDelay ν τ ω ∂P_nu ν
        ≤ ∫⁻ ω in {ω | ((ν : ℕ) : WithTop ℕ) ≤ τ ω}, lordenDelay ν τ ω ∂P_nu ν :=
          setLIntegral_mono' (ℱ.le (ν - 1) _ hge_meas) fun ω _ ↦ pollakDelay_le_lordenDelay ν τ ω
      _ ≤ condEssSup (P_nu ν) (ℱ (ν - 1)) (lordenDelay ν τ) *
            P_nu ν {ω | ((ν : ℕ) : WithTop ℕ) ≤ τ ω} := setLIntegral_le_condEssSup_mul hge_meas
      _ ≤ lordenWorstCaseDelay P_nu ℱ τ * P_nu ν {ω | ((ν : ℕ) : WithTop ℕ) ≤ τ ω} := by
          rw [lordenWorstCaseDelay_def]
          exact mul_le_mul_of_nonneg_right (le_iSup₂_of_le ν hν le_rfl) zero_le

end Theorem41Part1

end Papers.arxiv_2303_02324

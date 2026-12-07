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
# Asymptotic Detection Delay Upper Bound (Theorem 4.1(3))

Formalization of Section 4.2, Theorem 4.1 Part (3) of Brucks,
Banerjee, and Mishra (`arXiv:2303.02324v1`): under `IsChangePointLikelihoodModel` and the
Lai-type lower-deviation concentration condition `condUpperBoundCond` with `0 < I`, the modified
generalized CUSUM stopping time (both non-strict `modGenCusumStoppingTime` and its strict-threshold
variant) satisfies Lorden's asymptotic upper bound `((1 + ε) * log γ) / I` for sufficiently large
`γ`.

## Main declarations

- `Papers.arxiv_2303_02324.thm_modifiedconds_part3`
- `Papers.arxiv_2303_02324.thm_modifiedconds_part3_strict`

## Source correspondence

- `SQA_exploding_qcd.tex` Section 4.2 (lines 320–337): Theorem 4.1 Part (3).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_02324

section Theorem41Part3

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private lemma withTop_natCast_eq_coe (r : ℕ) : (WithTop.some r : WithTop ℕ) = (r : WithTop ℕ) :=
  rfl

private lemma stronglyMeasurable_log_fam {ℱ : Filtration ℕ m0} {L : ℕ → ℕ → Ω → ℝ}
    (hL : ∀ k ≥ 1, ∀ i ≥ k, StronglyMeasurable[ℱ i] (L i k)) :
    ∀ k ≥ 1, ∀ i ≥ k, StronglyMeasurable[ℱ i] (fun ω ↦ Real.log (L i k ω)) := fun k hk i hi ↦ by
  let _ : MeasurableSpace Ω := ℱ i
  exact (Real.measurable_log.comp (hL k hk i hi).measurable).stronglyMeasurable

private lemma sInf_image_natCast_le_iff (P : ℕ → Prop) (n : ℕ) :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' {k : ℕ | 1 ≤ k ∧ P k}) ≤ (n : WithTop ℕ) ↔
      ∃ k ∈ Finset.Icc 1 n, P k := by
  classical
  constructor
  · intro hle
    by_cases hemp : {k : ℕ | 1 ≤ k ∧ P k}.Nonempty
    · have hmem := Nat.sInf_mem hemp
      have hcast : (((sInf {k : ℕ | 1 ≤ k ∧ P k}) : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ) :=
        (le_sInf fun _ h ↦ by
          rcases h with ⟨k, hk, rfl⟩; exact Nat.cast_le.mpr (Nat.sInf_le hk)).trans hle
      exact ⟨_, Finset.mem_Icc.mpr ⟨hmem.1, Nat.cast_le.mp hcast⟩, hmem.2⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hle
  · rintro ⟨k, hk, hPk⟩; obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    exact (sInf_le (Set.mem_image_of_mem Nat.cast (show k ∈ {j | 1 ≤ j ∧ P j} from
      ⟨hk1, hPk⟩))).trans (Nat.cast_le.mpr hkn)

private lemma lordenDelay_le_block_tsum (ν n : ℕ) (τ : Ω → WithTop ℕ) (ω : Ω) :
    lordenDelay ν τ ω ≤
      ((n + 1 : ℕ) : ℝ≥0∞) *
        ∑' j : ℕ, ({ω' | ((ν + j * (n + 1) : ℕ) : WithTop ℕ) ≤ τ ω'}).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) ω := by
  cases hτ : τ ω with
  | top =>
    rw [lordenDelay_top ν τ hτ]
    have h1 (j : ℕ) : ({ω' | ((ν + j * (n + 1) : ℕ) : WithTop ℕ) ≤ τ ω'}).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) ω = 1 := by simp [hτ]
    simp only [h1, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
    rw [ENNReal.mul_top (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]
  | coe m =>
    rw [lordenDelay_coe ν τ hτ]
    by_cases hmv : m < ν
    · simp [show m + 1 - ν = 0 from by omega]
    push Not at hmv; let r : ℕ := (m - ν) / (n + 1)
    have hr_lt : m - ν < (r + 1) * (n + 1) := by
      rw [mul_comm]; exact Nat.lt_mul_div_succ (m - ν) (Nat.succ_pos n)
    have hle_prod : ((m + 1 - ν : ℕ) : ℝ≥0∞) ≤ ((n + 1 : ℕ) : ℝ≥0∞) * ((r + 1 : ℕ) : ℝ≥0∞) := by
      rw [← Nat.cast_mul, Nat.cast_le, mul_comm]; omega
    refine hle_prod.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
    have hsum_eq : ((r + 1 : ℕ) : ℝ≥0∞) = ∑ j ∈ Finset.range (r + 1),
        ({ω' | ((ν + j * (n + 1) : ℕ) : WithTop ℕ) ≤ τ ω'}).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) ω := by
      have h1 : ∀ j ∈ Finset.range (r + 1),
          ({ω' | ((ν + j * (n + 1) : ℕ) : WithTop ℕ) ≤ τ ω'}).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) ω = 1 := fun j hj ↦ by
        have hmul : j * (n + 1) ≤ m - ν :=
          (Nat.mul_le_mul_right (n + 1) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans
            (Nat.div_mul_le_self (m - ν) (n + 1))
        have hmem : ω ∈ {ω' | ((ν + j * (n + 1) : ℕ) : WithTop ℕ) ≤ τ ω'} := by
          rw [mem_ofPred_eq, hτ, withTop_natCast_eq_coe, Nat.cast_le]; omega
        exact Set.indicator_of_mem hmem _
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsum_eq]; exact sum_le_tsum _

private lemma lordenWorstCaseDelay_le_of_block_bound {P_nu : ℕ → Measure Ω}
    (hP_nu_prob : ∀ ν ≥ 1, IsProbabilityMeasure (P_nu ν))
    {ℱ : Filtration ℕ m0} {Z : ℕ → ℕ → Ω → ℝ}
    (hZ_meas : ∀ k ≥ 1, ∀ i ≥ k, StronglyMeasurable[ℱ i] (Z i k))
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    {I δ η γ : ℝ} {n : ℕ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hlog_lt : Real.log γ < (I - δ) * (n : ℝ))
    (hstep : ∀ k ≥ 1, ∀ ω, Real.log γ < ∑ i ∈ Finset.Icc k (k + n), Z i k ω →
      τ ω ≤ ((k + n : ℕ) : WithTop ℕ))
    (hces : ∀ k ≥ 1, ∀ ν ≥ 1, ν ≤ k →
      condEssSup (P_nu ν) (ℱ (k - 1))
        (({ω' | ∑ i ∈ Finset.Icc k (k + n), Z i k ω' ≤ (I - δ) * (n : ℝ)}).indicator 1) ≤
        ENNReal.ofReal η) :
    lordenWorstCaseDelay P_nu ℱ τ ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) / (1 - η)) := by
  rw [lordenWorstCaseDelay_def]
  refine iSup_le fun ν ↦ iSup_le fun hν ↦ condEssSup_le_of_setLIntegral_le fun B hB ↦ ?_
  have : IsProbabilityMeasure (P_nu ν) := hP_nu_prob ν hν
  let kj (j : ℕ) : ℕ := ν + j * (n + 1)
  let A (j : ℕ) : Set Ω := B ∩ {ω | ((kj j : ℕ) : WithTop ℕ) ≤ τ ω}
  have hge_meas (j : ℕ) : MeasurableSet[ℱ (kj j - 1)] {ω | ((kj j : ℕ) : WithTop ℕ) ≤ τ ω} := by
    have hk1 : 1 ≤ kj j := by dsimp only [kj]; omega
    simpa only [Nat.sub_add_cancel hk1] using measurableSet_le_stoppingTime hτ (kj j - 1)
  have hA_meas (j : ℕ) : MeasurableSet[ℱ (kj j - 1)] (A j) :=
    (ℱ.mono (by dsimp only [kj]; omega : ν - 1 ≤ kj j - 1) _ hB).inter (hge_meas j)
  have hA_step (j : ℕ) : P_nu ν (A (j + 1)) ≤ ENNReal.ofReal η * P_nu ν (A j) := by
    let Bad : Set Ω := {ω' | ∑ i ∈ Finset.Icc (kj j) (kj j + n), Z i (kj j) ω' ≤ (I - δ) * (n : ℝ)}
    have hsub : A (j + 1) ⊆ A j ∩ Bad := by
      rintro ω ⟨hωB, hω1⟩
      have hge_j : ((kj j : ℕ) : WithTop ℕ) ≤ τ ω :=
        le_trans (Nat.cast_le.mpr (by dsimp only [kj]; linarith)) hω1
      refine ⟨⟨hωB, hge_j⟩, ?_⟩; by_contra hgt
      have hle_trans := hω1.trans (hstep (kj j) (by dsimp only [kj]; omega) ω
        (hlog_lt.trans (not_le.mp hgt)))
      have hlt_kj : kj j + n < kj (j + 1) := by dsimp only [kj]; linarith
      exact absurd (Nat.cast_le.mp hle_trans) (not_le.mpr hlt_kj)
    have hBad_meas : @MeasurableSet Ω m0 Bad := measurableSet_le
      (Finset.measurable_fun_sum (M := ℝ) (Finset.Icc (kj j) (kj j + n)) fun i hi ↦
        ((hZ_meas (kj j) (by dsimp only [kj]; omega) i (Finset.mem_Icc.mp hi).1).mono
          (ℱ.le i)).measurable) measurable_const
    calc P_nu ν (A (j + 1))
        ≤ P_nu ν (A j ∩ Bad) := measure_mono hsub
      _ ≤ condEssSup (P_nu ν) (ℱ (kj j - 1)) (Bad.indicator 1) * P_nu ν (A j) :=
          measure_inter_le_condEssSup_mul (hA_meas j) hBad_meas
      _ ≤ ENNReal.ofReal η * P_nu ν (A j) :=
          mul_le_mul_of_nonneg_right (hces (kj j) (by dsimp only [kj]; omega) ν hν
            (by dsimp only [kj]; omega)) zero_le
  have hA_geom (j : ℕ) : P_nu ν (A j) ≤ (ENNReal.ofReal η) ^ j * P_nu ν B := by
    induction j with
    | zero => simpa [A] using measure_mono inter_subset_left
    | succ m ih =>
      calc P_nu ν (A (m + 1)) ≤ ENNReal.ofReal η * P_nu ν (A m) := hA_step m
        _ ≤ ENNReal.ofReal η * ((ENNReal.ofReal η) ^ m * P_nu ν B) :=
            mul_le_mul_of_nonneg_left ih zero_le
        _ = (ENNReal.ofReal η) ^ (m + 1) * P_nu ν B := by rw [pow_succ', mul_assoc]
  have hind_eq (j : ℕ) :
      ∫⁻ ω in B, ({ω' | ((kj j : ℕ) : WithTop ℕ) ≤ τ ω'}).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P_nu ν = P_nu ν (A j) := by
    have hs := ℱ.le (kj j - 1) _ (hge_meas j)
    rw [lintegral_indicator hs, Measure.restrict_restrict hs, setLIntegral_one, inter_comm]
  calc ∫⁻ ω in B, lordenDelay ν τ ω ∂P_nu ν
      ≤ ∫⁻ ω in B, ((n + 1 : ℕ) : ℝ≥0∞) *
          ∑' j : ℕ, ({ω' | ((kj j : ℕ) : WithTop ℕ) ≤ τ ω'}).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P_nu ν :=
        setLIntegral_mono' (ℱ.le (ν - 1) _ hB) fun ω _ ↦ lordenDelay_le_block_tsum ν n τ ω
    _ = ((n + 1 : ℕ) : ℝ≥0∞) * ∑' j : ℕ, P_nu ν (A j) := by
        rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top (n + 1)),
          lintegral_tsum fun j ↦ (measurable_const.indicator
            (ℱ.le (kj j - 1) _ (hge_meas j))).aemeasurable]
        exact congrArg _ (tsum_congr hind_eq)
    _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) * ∑' j : ℕ, ((ENNReal.ofReal η) ^ j * P_nu ν B) :=
        mul_le_mul_of_nonneg_left (tsum_le_tsum hA_geom) zero_le
    _ = ((n + 1 : ℕ) : ℝ≥0∞) * ((∑' j : ℕ, (ENNReal.ofReal η) ^ j) * P_nu ν B) := by
        rw [ENNReal.tsum_mul_right]
    _ = ENNReal.ofReal (((n + 1 : ℕ) : ℝ) / (1 - η)) * P_nu ν B := by
        rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hη0,
          ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hη1), ← mul_assoc, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), div_eq_mul_inv]

private lemma thm_modifiedconds_part3_aux {P_inf : Measure Ω} {P_nu : ℕ → Measure Ω}
    {ℱ : Filtration ℕ m0} {L : ℕ → ℕ → Ω → ℝ} {I : ℝ}
    (hmodel : IsChangePointLikelihoodModel P_inf P_nu ℱ L) (hI : 0 < I)
    (hub : condUpperBoundCond P_nu ℱ (fun i k ω ↦ Real.log (L i k ω)) I)
    (τ : ℝ → Ω → WithTop ℕ) (hτ_stop : ∀ γ, IsStoppingTime ℱ (τ γ))
    (hτ_step : ∀ γ k n ω, 1 ≤ k →
      Real.log γ < ∑ i ∈ Finset.Icc k (k + n), Real.log (L i k ω) →
      τ γ ω ≤ ((k + n : ℕ) : WithTop ℕ)) :
    ∀ ε > 0, ∃ γ₀ > 1, ∀ γ ≥ γ₀,
      lordenWorstCaseDelay P_nu ℱ (τ γ) ≤ ENNReal.ofReal ((1 + ε) * Real.log γ / I) := by
  intro ε hε
  rw [condUpperBoundCond_def] at hub
  rcases (isChangePointLikelihoodModel_iff.mp hmodel) with
    ⟨_, hP_nu_prob, hL_meas, _, _, _, _, _, _⟩
  let δ : ℝ := I * ε / (2 + ε); have hδ : 0 < δ := div_pos (mul_pos hI hε) (by linarith)
  have hId_pos : 0 < I - δ := by
    rw [show I - δ = 2 * I / (2 + ε) from by dsimp only [δ]; field_simp; ring]; positivity
  let η : ℝ := ε / (4 + 3 * ε)
  have hη0 : 0 ≤ η := div_nonneg hε.le (by linarith)
  have hη1 : η < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (ENNReal.tendsto_nhds_zero.mp (hub δ hδ)
    (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr (div_pos hε (by linarith))))
  let L₀ : ℝ := max ((N₀ : ℝ) * (I - δ) + 1) (8 * I / (ε * (1 - η)) + 1)
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨Real.exp L₀, Real.one_lt_exp_iff.mpr hL₀_pos, fun γ hγ ↦ ?_⟩
  have hlog : L₀ ≤ Real.log γ :=
    (Real.le_log_iff_exp_le ((Real.exp_pos L₀).trans_le hγ)).mpr hγ
  let n : ℕ := Nat.floor (Real.log γ / (I - δ)) + 1
  have hn_ge : N₀ ≤ n :=
    (Nat.le_floor ((le_div_iff₀ hId_pos).mpr (by linarith [(le_max_left _ _).trans hlog]))).trans
      (Nat.le_add_right _ 1)
  have hlog_lt : Real.log γ < (I - δ) * (n : ℝ) := by
    have hfl : Real.log γ / (I - δ) < (n : ℝ) := by
      dsimp only [n]; push_cast; exact Nat.lt_floor_add_one _
    linarith [(div_lt_iff₀ hId_pos).mp hfl]
  have hces (k : ℕ) (_ : 1 ≤ k) (ν : ℕ) (hν : 1 ≤ ν) (hνk : ν ≤ k) :
      condEssSup (P_nu ν) (ℱ (k - 1))
        (({ω' | ∑ i ∈ Finset.Icc k (k + n), Real.log (L i k ω') ≤
          (I - δ) * (n : ℝ)}).indicator 1) ≤ ENNReal.ofReal η :=
    (le_iSup₂_of_le k ν (le_iSup₂_of_le hν hνk (le_rfl : condEssSup (P_nu ν) (ℱ (k - 1))
      (({ω' | ∑ i ∈ Finset.Icc k (k + n), Real.log (L i k ω') ≤
        (I - δ) * (n : ℝ)}).indicator 1) ≤ _))).trans (hN₀ n hn_ge)
  refine (lordenWorstCaseDelay_le_of_block_bound hP_nu_prob (stronglyMeasurable_log_fam hL_meas)
    (hτ_stop γ) hη0 hη1 hlog_lt (fun k hk ω ↦ hτ_step γ k n ω hk) hces).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ Real.log γ / (I - δ) + 2 := by
    dsimp only [n]; push_cast
    linarith [Nat.floor_le (div_nonneg (hL₀_pos.trans_le hlog).le hId_pos.le)]
  have hratio1 : (Real.log γ / (I - δ)) / (1 - η) = (1 + 3 * ε / 4) * Real.log γ / I := by
    have heq1 : I - δ = 2 * I / (2 + ε) := by dsimp only [δ]; field_simp; ring
    have heq2 : 1 - η = (4 + 2 * ε) / (4 + 3 * ε) := by dsimp only [η]; field_simp; ring
    rw [heq1, heq2]; field_simp [hI.ne']; ring
  have hratio2 : 2 / (1 - η) ≤ (ε / 4) * Real.log γ / I := by
    have h1η : 0 < 1 - η := sub_pos.mpr hη1
    have hmul := (div_le_iff₀ (mul_pos hε h1η)).mp (by linarith [(le_max_right _ _).trans hlog] :
      8 * I / (ε * (1 - η)) ≤ Real.log γ)
    rw [div_le_div_iff₀ h1η hI]; nlinarith
  calc ((n + 1 : ℕ) : ℝ) / (1 - η)
      ≤ (Real.log γ / (I - δ) + 2) / (1 - η) :=
        div_le_div_of_nonneg_right hn1_le (sub_pos.mpr hη1).le
    _ = (Real.log γ / (I - δ)) / (1 - η) + 2 / (1 - η) := add_div _ _ _
    _ ≤ (1 + 3 * ε / 4) * Real.log γ / I + (ε / 4) * Real.log γ / I :=
        add_le_add hratio1.le hratio2
    _ = (1 + ε) * Real.log γ / I := by ring

private lemma Icc_sum_le_modGenCusumStat {Z : ℕ → ℕ → Ω → ℝ} {k n : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    ∑ i ∈ Finset.Icc k (k + n), Z i k ω ≤ modGenCusumStat Z (k + n) ω := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp (by omega : 1 ≤ k + n))
  rw [hm, modGenCusumStat_succ]
  exact Finset.le_sup' (s := Finset.Icc 1 (m + 1)) (fun j ↦ ∑ i ∈ Finset.Icc j (m + 1), Z i j ω)
    (Finset.mem_Icc.mpr ⟨hk, by omega⟩)

/-- **Theorem 4.1 Part (3)** (, Eq. 321–332): under `condUpperBoundCond`
with `0 < I`, for every `ε > 0` there exists `γ₀ > 1` such that for all `γ ≥ γ₀`, Lorden's
worst-case delay of `modGenCusumStoppingTime` is at most
`ENNReal.ofReal ((1 + ε) * Real.log γ / I)`. -/
theorem thm_modifiedconds_part3 {P_inf : Measure Ω} {P_nu : ℕ → Measure Ω}
    {ℱ : Filtration ℕ m0} {L : ℕ → ℕ → Ω → ℝ} {I : ℝ}
    (hmodel : IsChangePointLikelihoodModel P_inf P_nu ℱ L) (hI : 0 < I)
    (hub : condUpperBoundCond P_nu ℱ (fun i k ω ↦ Real.log (L i k ω)) I) :
    ∀ ε > 0, ∃ γ₀ > 1, ∀ γ ≥ γ₀,
      lordenWorstCaseDelay P_nu ℱ
        (modGenCusumStoppingTime (fun i k ω ↦ Real.log (L i k ω)) γ) ≤
        ENNReal.ofReal ((1 + ε) * Real.log γ / I) := by
  let Z (i k : ℕ) (ω : Ω) : ℝ := Real.log (L i k ω)
  have hL_meas := (isChangePointLikelihoodModel_iff.mp hmodel).2.2.1
  refine thm_modifiedconds_part3_aux hmodel hI hub (modGenCusumStoppingTime Z)
    (isStoppingTime_modGenCusumStoppingTime (stronglyMeasurable_log_fam hL_meas))
    fun γ k n ω hk hlt ↦ ?_
  rw [modGenCusumStoppingTime_def, sInf_image_natCast_le_iff]
  exact ⟨k + n, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
    hlt.le.trans (Icc_sum_le_modGenCusumStat (Z := Z) (n := n) hk ω)⟩

/-- Strict-threshold variant of **Theorem 4.1 Part (3)** (, Eq. 328–332)
for the hitting time `inf {n ≥ 1 : max_{1 ≤ k ≤ n} ∑_{i=k}^n Z_{i,k} > log γ}`. -/
theorem thm_modifiedconds_part3_strict {P_inf : Measure Ω} {P_nu : ℕ → Measure Ω}
    {ℱ : Filtration ℕ m0} {L : ℕ → ℕ → Ω → ℝ} {I : ℝ}
    (hmodel : IsChangePointLikelihoodModel P_inf P_nu ℱ L) (hI : 0 < I)
    (hub : condUpperBoundCond P_nu ℱ (fun i k ω ↦ Real.log (L i k ω)) I) :
    ∀ ε > 0, ∃ γ₀ > 1, ∀ γ ≥ γ₀,
      lordenWorstCaseDelay P_nu ℱ
        (fun ω ↦ sInf ((Nat.cast : ℕ → WithTop ℕ) ''
          {n : ℕ | 1 ≤ n ∧
            Real.log γ < modGenCusumStat (fun i k ω' ↦ Real.log (L i k ω')) n ω})) ≤
        ENNReal.ofReal ((1 + ε) * Real.log γ / I) := by
  let Z (i k : ℕ) (ω : Ω) : ℝ := Real.log (L i k ω)
  have hL_meas := (isChangePointLikelihoodModel_iff.mp hmodel).2.2.1
  refine thm_modifiedconds_part3_aux hmodel hI hub
    (fun γ ω ↦ sInf ((Nat.cast : ℕ → WithTop ℕ) ''
      {n : ℕ | 1 ≤ n ∧ Real.log γ < modGenCusumStat Z n ω}))
    (isStoppingTime_modGenCusumStrictStoppingTime (stronglyMeasurable_log_fam hL_meas))
    fun γ k n ω hk hlt ↦ ?_
  rw [sInf_image_natCast_le_iff]
  exact ⟨k + n, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
    hlt.trans_le (Icc_sum_le_modGenCusumStat (Z := Z) (n := n) hk ω)⟩

end Theorem41Part3

end Papers.arxiv_2303_02324

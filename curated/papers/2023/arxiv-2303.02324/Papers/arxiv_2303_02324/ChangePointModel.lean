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

public import Papers.arxiv_2303_02324.Algorithms

import PaperLib.Statistics.Sequential.ChangePoint

/-!
# Change-Point-Dependent Likelihood Model and False-Alarm Bound (Theorem 4.1(2))

Formalization of the change-point-dependent likelihood-ratio model from Section 4.2 of Brucks,
Banerjee, and Mishra (`arXiv:2303.02324v1`), the Lai-type deviation conditions `\eqref{eq:Znnu_LB}`
and `\eqref{eq:Znnu_UB}`, stopping-time properties of the modified generalized CUSUM procedure, and
Theorem 4.1 Part (2):

- `IsChangePointLikelihoodModel`: pre-change, post-change Radon–Nikodym, positivity, and
  conditional expectation axioms for `{L i k}` (`1 ≤ k ≤ i`).
- `condLowerBoundCond` and `condUpperBoundCond`: Lai-type conditional upper- and lower-deviation
  conditions (`\eqref{eq:Znnu_LB}` and `\eqref{eq:Znnu_UB}`).
- `stronglyMeasurable_modGenCusumStat`, `isStoppingTime_modGenCusumStoppingTime`, and
  `isStoppingTime_modGenCusumStrictStoppingTime`.
- `thm_modifiedconds_part2`: `E_∞[τ_{mc}(γ)] ≥ γ` proved via the discrete-time Shiryaev–Roberts
  supermartingale reduction (`shiryaevRobertsStoppingTime`).

## Main declarations

- `Papers.arxiv_2303_02324.IsChangePointLikelihoodModel`
- `Papers.arxiv_2303_02324.condLowerBoundCond`
- `Papers.arxiv_2303_02324.condUpperBoundCond`
- `Papers.arxiv_2303_02324.stronglyMeasurable_modGenCusumStat`
- `Papers.arxiv_2303_02324.isStoppingTime_modGenCusumStoppingTime`
- `Papers.arxiv_2303_02324.thm_modifiedconds_part2`

## Source correspondence

- `SQA_exploding_qcd.tex` Section 4.2 (lines 283–319): `Z_{n,ν}`, conditions `\eqref{eq:Znnu_LB}`
  and `\eqref{eq:Znnu_UB}`, and Theorem 4.1 Part (2).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_02324

/-! ### 1. Change-point-dependent likelihood model and Lai-type conditions (Section 4.2) -/

section Definitions

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- **General change-point-dependent likelihood-ratio model** (Section 4.2) under pre-change
measure `P_inf`, post-change measures `{P_nu ν}_{ν ≥ 1}`, filtration `ℱ`, and one-step likelihood
ratios `L i k` (`1 ≤ k ≤ i`). -/
def IsChangePointLikelihoodModel (P_inf : Measure Ω) (P_nu : ℕ → Measure Ω)
    (ℱ : Filtration ℕ m0) (L : ℕ → ℕ → Ω → ℝ) : Prop :=
  IsProbabilityMeasure P_inf ∧ (∀ ν ≥ 1, IsProbabilityMeasure (P_nu ν)) ∧
  (∀ k ≥ 1, ∀ i ≥ k, StronglyMeasurable[ℱ i] (L i k)) ∧
  (∀ k ≥ 1, ∀ i ≥ k, ∀ ω, 0 < L i k ω) ∧
  (∀ ν ≥ 1, ∀ n < ν, ∀ A, MeasurableSet[ℱ n] A → P_nu ν A = P_inf A) ∧
  (∀ ν ≥ 1, ∀ n ≥ ν, ∀ A, MeasurableSet[ℱ n] A →
    P_nu ν A = ∫⁻ ω in A, ENNReal.ofReal (∏ i ∈ Finset.Icc ν n, L i ν ω) ∂P_inf) ∧
  (∀ k ≥ 1, ∀ i ≥ k, Integrable (L i k) P_inf) ∧
  (∀ k ≥ 1, ∀ i ≥ k, P_inf[L i k | ℱ (i - 1)] =ᵐ[P_inf] 1) ∧
  (∀ k ≥ 1, ∀ i > k, Integrable (fun ω ↦ ∏ j ∈ Finset.Icc k (i - 1), L j k ω) P_inf)

/-- Definitional unfolding of `IsChangePointLikelihoodModel`. -/
theorem isChangePointLikelihoodModel_def (P_inf : Measure Ω) (P_nu : ℕ → Measure Ω)
    (ℱ : Filtration ℕ m0) (L : ℕ → ℕ → Ω → ℝ) :
    IsChangePointLikelihoodModel P_inf P_nu ℱ L =
      (IsProbabilityMeasure P_inf ∧ (∀ ν ≥ 1, IsProbabilityMeasure (P_nu ν)) ∧
        (∀ k ≥ 1, ∀ i ≥ k, StronglyMeasurable[ℱ i] (L i k)) ∧
        (∀ k ≥ 1, ∀ i ≥ k, ∀ ω, 0 < L i k ω) ∧
        (∀ ν ≥ 1, ∀ n < ν, ∀ A, MeasurableSet[ℱ n] A → P_nu ν A = P_inf A) ∧
        (∀ ν ≥ 1, ∀ n ≥ ν, ∀ A, MeasurableSet[ℱ n] A →
          P_nu ν A = ∫⁻ ω in A, ENNReal.ofReal (∏ i ∈ Finset.Icc ν n, L i ν ω) ∂P_inf) ∧
        (∀ k ≥ 1, ∀ i ≥ k, Integrable (L i k) P_inf) ∧
        (∀ k ≥ 1, ∀ i ≥ k, P_inf[L i k | ℱ (i - 1)] =ᵐ[P_inf] 1) ∧
        (∀ k ≥ 1, ∀ i > k,
          Integrable (fun ω ↦ ∏ j ∈ Finset.Icc k (i - 1), L j k ω) P_inf)) := by rfl

/-- Characterization of `IsChangePointLikelihoodModel`. -/
@[simp, grind =]
theorem isChangePointLikelihoodModel_iff {P_inf : Measure Ω} {P_nu : ℕ → Measure Ω}
    {ℱ : Filtration ℕ m0} {L : ℕ → ℕ → Ω → ℝ} :
    IsChangePointLikelihoodModel P_inf P_nu ℱ L ↔
      IsProbabilityMeasure P_inf ∧ (∀ ν ≥ 1, IsProbabilityMeasure (P_nu ν)) ∧
      (∀ k ≥ 1, ∀ i ≥ k, StronglyMeasurable[ℱ i] (L i k)) ∧
      (∀ k ≥ 1, ∀ i ≥ k, ∀ ω, 0 < L i k ω) ∧
      (∀ ν ≥ 1, ∀ n < ν, ∀ A, MeasurableSet[ℱ n] A → P_nu ν A = P_inf A) ∧
      (∀ ν ≥ 1, ∀ n ≥ ν, ∀ A, MeasurableSet[ℱ n] A →
        P_nu ν A = ∫⁻ ω in A, ENNReal.ofReal (∏ i ∈ Finset.Icc ν n, L i ν ω) ∂P_inf) ∧
      (∀ k ≥ 1, ∀ i ≥ k, Integrable (L i k) P_inf) ∧
      (∀ k ≥ 1, ∀ i ≥ k, P_inf[L i k | ℱ (i - 1)] =ᵐ[P_inf] 1) ∧
      (∀ k ≥ 1, ∀ i > k,
        Integrable (fun ω ↦ ∏ j ∈ Finset.Icc k (i - 1), L j k ω) P_inf) := by rfl

/-- **Lower-bound concentration condition** (`\eqref{eq:Znnu_LB}`, Theorem 4.1(1)). -/
noncomputable def condLowerBoundCond (P_nu : ℕ → Measure Ω) (ℱ : Filtration ℕ m0)
    (Z : ℕ → ℕ → Ω → ℝ) (I : ℝ) : Prop :=
  ∀ δ > 0, Tendsto (fun n : ℕ ↦ ⨆ (ν : ℕ) (_ : 1 ≤ ν), condEssSup (P_nu ν) (ℱ (ν - 1))
    (fun ω ↦ ({ω' | I * (1 + δ) * (n : ℝ) ≤
      ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        fun t ↦ ∑ i ∈ Finset.Icc ν (ν + t), Z i ν ω')}).indicator 1 ω)) atTop (nhds 0)

/-- Definitional unfolding of `condLowerBoundCond`. -/
theorem condLowerBoundCond_def (P_nu : ℕ → Measure Ω) (ℱ : Filtration ℕ m0)
    (Z : ℕ → ℕ → Ω → ℝ) (I : ℝ) :
    condLowerBoundCond P_nu ℱ Z I =
      (∀ δ > 0, Tendsto (fun n : ℕ ↦ ⨆ (ν : ℕ) (_ : 1 ≤ ν),
        condEssSup (P_nu ν) (ℱ (ν - 1))
          (fun ω ↦ ({ω' | I * (1 + δ) * (n : ℝ) ≤
            ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
              fun t ↦ ∑ i ∈ Finset.Icc ν (ν + t), Z i ν ω')}).indicator 1 ω))
        atTop (nhds 0)) := by rfl

/-- **Upper-bound concentration condition** (`\eqref{eq:Znnu_UB}`, Theorem 4.1(3)). -/
noncomputable def condUpperBoundCond (P_nu : ℕ → Measure Ω) (ℱ : Filtration ℕ m0)
    (Z : ℕ → ℕ → Ω → ℝ) (I : ℝ) : Prop :=
  ∀ δ > 0, Tendsto (fun n : ℕ ↦ ⨆ (k : ℕ) (ν : ℕ) (_ : 1 ≤ ν) (_ : ν ≤ k),
    condEssSup (P_nu ν) (ℱ (k - 1)) (fun ω ↦ ({ω' |
      ∑ i ∈ Finset.Icc k (k + n), Z i k ω' ≤ (I - δ) * (n : ℝ)}).indicator 1 ω)) atTop (nhds 0)

/-- Definitional unfolding of `condUpperBoundCond`. -/
theorem condUpperBoundCond_def (P_nu : ℕ → Measure Ω) (ℱ : Filtration ℕ m0)
    (Z : ℕ → ℕ → Ω → ℝ) (I : ℝ) :
    condUpperBoundCond P_nu ℱ Z I =
      (∀ δ > 0, Tendsto (fun n : ℕ ↦ ⨆ (k : ℕ) (ν : ℕ) (_ : 1 ≤ ν) (_ : ν ≤ k),
        condEssSup (P_nu ν) (ℱ (k - 1)) (fun ω ↦ ({ω' |
          ∑ i ∈ Finset.Icc k (k + n), Z i k ω' ≤ (I - δ) * (n : ℝ)}).indicator 1 ω))
        atTop (nhds 0)) := by rfl

end Definitions

/-! ### 2. Measurability, stopping-time, and conditional essential supremum helpers -/

section StoppingTimeProps

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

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

/-- `modGenCusumStat Z n` is `ℱ n`-strongly measurable whenever each `Z i k` (`1 ≤ k ≤ i`) is
`ℱ i`-strongly measurable. -/
theorem stronglyMeasurable_modGenCusumStat {ℱ : Filtration ℕ m0} {Z : ℕ → ℕ → Ω → ℝ}
    (hZ : ∀ k ≥ 1, ∀ i ≥ k, StronglyMeasurable[ℱ i] (Z i k)) (n : ℕ) :
    StronglyMeasurable[ℱ n] (modGenCusumStat Z n) := by
  cases n with
  | zero =>
    rw [show modGenCusumStat Z 0 = fun _ ↦ (0 : ℝ) from funext (modGenCusumStat_zero Z)]
    exact @stronglyMeasurable_const _ _ (ℱ 0) _ 0
  | succ m =>
    rw [show modGenCusumStat Z (m + 1) = fun ω ↦ (Finset.Icc 1 (m + 1)).sup'
      (Finset.nonempty_Icc.mpr (Nat.succ_pos m))
      (fun k ↦ ∑ i ∈ Finset.Icc k (m + 1), Z i k ω) from funext (modGenCusumStat_succ Z m)]
    let _ : MeasurableSpace Ω := ℱ (m + 1)
    have hsup : (fun ω ↦ (Finset.Icc 1 (m + 1)).sup'
        (Finset.nonempty_Icc.mpr (Nat.succ_le_succ (Nat.zero_le m)))
        (fun k ↦ ∑ i ∈ Finset.Icc k (m + 1), Z i k ω)) =
        (Finset.Icc 1 (m + 1)).sup' (Finset.nonempty_Icc.mpr (Nat.succ_le_succ (Nat.zero_le m)))
          (fun k ω ↦ ∑ i ∈ Finset.Icc k (m + 1), Z i k ω) := by ext ω; simp [Finset.sup'_apply]
    rw [hsup]
    exact (Finset.measurable_sup' (α := ℝ) (δ := Ω)
      (Finset.nonempty_Icc.mpr (Nat.succ_le_succ (Nat.zero_le m)))
      fun k hk ↦ Finset.measurable_fun_sum (M := ℝ) (Finset.Icc k (m + 1)) fun i hi ↦
        ((hZ k (Finset.mem_Icc.mp hk).1 i (Finset.mem_Icc.mp hi).1).mono
          (ℱ.mono (Finset.mem_Icc.mp hi).2)).measurable).stronglyMeasurable

/-- `modGenCusumStoppingTime Z γ` is an `ℱ`-stopping time when `Z i k` is `ℱ i`-measurable. -/
theorem isStoppingTime_modGenCusumStoppingTime {ℱ : Filtration ℕ m0} {Z : ℕ → ℕ → Ω → ℝ}
    (hZ : ∀ k ≥ 1, ∀ i ≥ k, StronglyMeasurable[ℱ i] (Z i k)) (γ : ℝ) :
    IsStoppingTime ℱ (modGenCusumStoppingTime Z γ) := by
  intro n
  have heq : {ω | modGenCusumStoppingTime Z γ ω ≤ (n : WithTop ℕ)} =
      ⋃ k ∈ Finset.Icc 1 n, {ω | Real.log γ ≤ modGenCusumStat Z k ω} := by
    ext ω; rw [mem_ofPred_eq, modGenCusumStoppingTime_def, sInf_image_natCast_le_iff]; simp
  change MeasurableSet[ℱ n] {ω | modGenCusumStoppingTime Z γ ω ≤ (n : WithTop ℕ)}; rw [heq]
  refine Finset.measurableSet_biUnion _ fun k hk ↦ ℱ.mono (Finset.mem_Icc.mp hk).2 _ ?_
  have hk_stat := stronglyMeasurable_modGenCusumStat hZ k
  let _ : MeasurableSpace Ω := ℱ k
  exact measurableSet_le measurable_const hk_stat.measurable

/-- Strict-threshold variant of `modGenCusumStoppingTime` is an `ℱ`-stopping time. -/
theorem isStoppingTime_modGenCusumStrictStoppingTime {ℱ : Filtration ℕ m0}
    {Z : ℕ → ℕ → Ω → ℝ} (hZ : ∀ k ≥ 1, ∀ i ≥ k, StronglyMeasurable[ℱ i] (Z i k)) (γ : ℝ) :
    IsStoppingTime ℱ (fun ω ↦ sInf ((Nat.cast : ℕ → WithTop ℕ) ''
      {n : ℕ | 1 ≤ n ∧ Real.log γ < modGenCusumStat Z n ω})) := by
  intro n
  have heq : {ω | sInf ((Nat.cast : ℕ → WithTop ℕ) ''
      {k : ℕ | 1 ≤ k ∧ Real.log γ < modGenCusumStat Z k ω}) ≤ (n : WithTop ℕ)} =
      ⋃ k ∈ Finset.Icc 1 n, {ω | Real.log γ < modGenCusumStat Z k ω} := by
    ext ω; simp [sInf_image_natCast_le_iff]
  change MeasurableSet[ℱ n] {ω | sInf ((Nat.cast : ℕ → WithTop ℕ) ''
      {k : ℕ | 1 ≤ k ∧ Real.log γ < modGenCusumStat Z k ω}) ≤ (n : WithTop ℕ)}; rw [heq]
  refine Finset.measurableSet_biUnion _ fun k hk ↦ ℱ.mono (Finset.mem_Icc.mp hk).2 _ ?_
  have hk_stat := stronglyMeasurable_modGenCusumStat hZ k
  let _ : MeasurableSpace Ω := ℱ k
  exact measurableSet_lt measurable_const hk_stat.measurable

/-- Event `{ω | k + 1 ≤ τ ω}` is measurable with respect to `ℱ k` for any `ℱ`-stopping time `τ`. -/
theorem measurableSet_le_stoppingTime {ℱ : Filtration ℕ m0} {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) (k : ℕ) :
    MeasurableSet[ℱ k] {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω} := by
  have heq : {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω} = {ω | τ ω ≤ (k : WithTop ℕ)}ᶜ := by
    ext ω; simp only [mem_ofPred_eq, mem_compl_iff, not_le]
    cases τ ω with
    | top => simp
    | coe r =>
      have hcoe : (WithTop.some r : WithTop ℕ) = (r : WithTop ℕ) := rfl
      simp only [hcoe, Nat.cast_le, Nat.cast_lt]; omega
  rw [heq]; exact (hτ k).compl

/-- Set integral bounded by `condEssSup P m Y * P B` on `m`-measurable `B`. -/
theorem setLIntegral_le_condEssSup_mul {P : Measure Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} {Y : Ω → ℝ≥0∞} {B : Set Ω} (hB : MeasurableSet[m] B) :
    ∫⁻ ω in B, Y ω ∂P ≤ condEssSup P m Y * P B := by
  rcases eq_or_ne (P B) 0 with h0 | hne
  · simp [h0, Measure.restrict_eq_zero.mpr h0]
  · exact (ENNReal.div_le_iff hne (measure_ne_top P B)).mp
      (div_setLIntegral_le_condEssSup hB (pos_iff_ne_zero.mpr hne))

/-- Probability of `B ∩ S` bounded by `condEssSup P m (S.indicator 1) * P B`. -/
theorem measure_inter_le_condEssSup_mul {P : Measure Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} {B S : Set Ω}
    (hB : MeasurableSet[m] B) (hS : @MeasurableSet Ω m0 S) :
    P (B ∩ S) ≤ condEssSup P m (S.indicator 1) * P B := by
  have h1 : ∫⁻ ω in B, S.indicator 1 ω ∂P = P (B ∩ S) := by
    rw [lintegral_indicator hS, Measure.restrict_restrict hS]; simp [inter_comm]
  exact h1 ▸ setLIntegral_le_condEssSup_mul hB

end StoppingTimeProps

/-! ### 3. Theorem 4.1 Part (2): Pre-change ARL lower bound via Shiryaev–Roberts -/

section Theorem41Part2

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private noncomputable def modSRProcess (L : ℕ → ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | n + 1, ω => ∑ k ∈ Finset.Icc 1 (n + 1), ∏ i ∈ Finset.Icc k (n + 1), L i k ω

private lemma modSRProcess_nonneg {L : ℕ → ℕ → Ω → ℝ}
    (hL_pos : ∀ k ≥ 1, ∀ i ≥ k, ∀ ω, 0 < L i k ω) (n : ℕ) (ω : Ω) : 0 ≤ modSRProcess L n ω := by
  cases n with
  | zero => exact le_rfl
  | succ m => exact Finset.sum_nonneg fun k hk ↦ Finset.prod_nonneg fun i hi ↦
      (hL_pos k (Finset.mem_Icc.mp hk).1 i (Finset.mem_Icc.mp hi).1 ω).le

private lemma stronglyAdapted_modSRProcess {ℱ : Filtration ℕ m0} {L : ℕ → ℕ → Ω → ℝ}
    (hL_meas : ∀ k ≥ 1, ∀ i ≥ k, StronglyMeasurable[ℱ i] (L i k)) :
    StronglyAdapted ℱ (modSRProcess L)
  | 0 => @stronglyMeasurable_const _ _ (ℱ 0) _ 0
  | m + 1 => by
    let _ : MeasurableSpace Ω := ℱ (m + 1)
    exact (Finset.measurable_fun_sum (M := ℝ) (Finset.Icc 1 (m + 1)) fun k hk ↦
      Finset.measurable_fun_prod (M := ℝ) (Finset.Icc k (m + 1)) fun i hi ↦
        ((hL_meas k (Finset.mem_Icc.mp hk).1 i (Finset.mem_Icc.mp hi).1).mono
          (ℱ.mono (Finset.mem_Icc.mp hi).2)).measurable).stronglyMeasurable

private lemma integrable_prod_Icc {P_inf : Measure Ω} {L : ℕ → ℕ → Ω → ℝ}
    (hL_int : ∀ k ≥ 1, ∀ i ≥ k, Integrable (L i k) P_inf)
    (hL_prod_int : ∀ k ≥ 1, ∀ i > k,
      Integrable (fun ω ↦ ∏ j ∈ Finset.Icc k (i - 1), L j k ω) P_inf)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Integrable (fun ω ↦ ∏ i ∈ Finset.Icc k n, L i k ω) P_inf := by
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · simpa only [Finset.Icc_self, Finset.prod_singleton] using hL_int k hk k le_rfl
  · simpa only [Nat.add_sub_cancel] using hL_prod_int k hk (n + 1) (by omega)

private noncomputable def shiftedLRMartingale (L : ℕ → ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) : ℝ :=
  if n < k then 0 else (∏ i ∈ Finset.Icc k n, L i k ω) - 1

private lemma shiftedLRMartingale_of_lt {L : ℕ → ℕ → Ω → ℝ} {k n : ℕ} (h : n < k) (ω : Ω) :
    shiftedLRMartingale L k n ω = 0 := by dsimp only [shiftedLRMartingale]; split_ifs; rfl

private lemma shiftedLRMartingale_of_le {L : ℕ → ℕ → Ω → ℝ} {k n : ℕ} (h : k ≤ n) (ω : Ω) :
    shiftedLRMartingale L k n ω = (∏ i ∈ Finset.Icc k n, L i k ω) - 1 := by
  dsimp only [shiftedLRMartingale]; split_ifs
  · omega
  · rfl

private lemma martingale_shiftedLRMartingale {P_inf : Measure Ω} [IsProbabilityMeasure P_inf]
    {ℱ : Filtration ℕ m0} {L : ℕ → ℕ → Ω → ℝ}
    (hL_meas : ∀ k ≥ 1, ∀ i ≥ k, StronglyMeasurable[ℱ i] (L i k))
    (hL_int : ∀ k ≥ 1, ∀ i ≥ k, Integrable (L i k) P_inf)
    (hL_cond : ∀ k ≥ 1, ∀ i ≥ k, P_inf[L i k | ℱ (i - 1)] =ᵐ[P_inf] 1)
    (hL_prod_int : ∀ k ≥ 1, ∀ i > k,
      Integrable (fun ω ↦ ∏ j ∈ Finset.Icc k (i - 1), L j k ω) P_inf)
    {k : ℕ} (hk : 1 ≤ k) : Martingale (shiftedLRMartingale L k) ℱ P_inf := by
  refine martingale_of_setIntegral_eq_succ (fun n ↦ ?_) (fun n ↦ ?_) (fun n s hs ↦ ?_)
  · by_cases hnk : n < k
    · rw [funext (shiftedLRMartingale_of_lt hnk)]; exact @stronglyMeasurable_const _ _ (ℱ n) _ 0
    · rw [funext (shiftedLRMartingale_of_le (not_lt.mp hnk))]
      let _ : MeasurableSpace Ω := ℱ n
      exact ((Finset.measurable_fun_prod (M := ℝ) (Finset.Icc k n) fun i hi ↦
        ((hL_meas k hk i (Finset.mem_Icc.mp hi).1).mono
          (ℱ.mono (Finset.mem_Icc.mp hi).2)).measurable).sub measurable_const).stronglyMeasurable
  · by_cases hnk : n < k
    · rw [funext (shiftedLRMartingale_of_lt hnk)]; exact integrable_zero _ _ _
    · rw [funext (shiftedLRMartingale_of_le (not_lt.mp hnk))]
      exact (integrable_prod_Icc hL_int hL_prod_int hk (not_lt.mp hnk)).sub (integrable_const 1)
  · by_cases hnk1 : n + 1 < k
    · rw [funext (shiftedLRMartingale_of_lt hnk1), funext (shiftedLRMartingale_of_lt (by omega))]
    · rcases eq_or_lt_of_le (not_lt.mp hnk1) with hkeq | hklt
      · rw [funext (shiftedLRMartingale_of_le (by omega : k ≤ n + 1)),
          funext (shiftedLRMartingale_of_lt (by omega : n < k)), ← hkeq]
        simp only [Finset.Icc_self, Finset.prod_singleton, integral_zero,
          integral_sub (hL_int k hk k le_rfl).integrableOn (integrable_const 1).integrableOn]
        have hs' : MeasurableSet[ℱ (k - 1)] s := by rwa [← (by omega : n = k - 1)]
        have hce : ∫ ω in s, L k k ω ∂P_inf = ∫ _ in s, (1 : ℝ) ∂P_inf := by
          rw [← setIntegral_condExp (ℱ.le (k - 1)) (hL_int k hk k le_rfl) hs']
          exact setIntegral_congr_ae (ℱ.le (k - 1) s hs')
            ((hL_cond k hk k le_rfl).mono fun _ h _ ↦ h)
        linarith
      · have hkn : k ≤ n := by omega
        let M : Ω → ℝ := fun ω ↦ ∏ i ∈ Finset.Icc k n, L i k ω
        have hM_meas : StronglyMeasurable[ℱ n] M := by
          let _ : MeasurableSpace Ω := ℱ n
          exact (Finset.measurable_fun_prod (M := ℝ) (Finset.Icc k n) fun i hi ↦
            ((hL_meas k hk i (Finset.mem_Icc.mp hi).1).mono
              (ℱ.mono (Finset.mem_Icc.mp hi).2)).measurable).stronglyMeasurable
        have hM_int : Integrable M P_inf := integrable_prod_Icc hL_int hL_prod_int hk hkn
        have hML_eq : (fun ω ↦ ∏ i ∈ Finset.Icc k (n + 1), L i k ω) = M * L (n + 1) k :=
          funext fun ω ↦ Finset.prod_Icc_succ_top (by omega) (fun i ↦ L i k ω)
        have hML_int : Integrable (M * L (n + 1) k) P_inf :=
          hML_eq ▸ integrable_prod_Icc hL_int hL_prod_int hk (by omega)
        have hpull := condExp_mul_of_stronglyMeasurable_left hM_meas hML_int
          (hL_int k hk (n + 1) (by omega))
        have hce_eq : P_inf[M * L (n + 1) k | ℱ n] =ᵐ[P_inf] M := by
          have hc := hL_cond k hk (n + 1) (by omega); rw [Nat.add_sub_cancel] at hc
          filter_upwards [hpull, hc] with ω hω hLω
          rw [hω, Pi.mul_apply, hLω, Pi.one_apply, mul_one]
        have hint_ML : ∫ ω in s, (M * L (n + 1) k) ω ∂P_inf = ∫ ω in s, M ω ∂P_inf := by
          rw [← setIntegral_condExp (ℱ.le n) hML_int hs]
          exact setIntegral_congr_ae (ℱ.le n s hs) (hce_eq.mono fun _ h _ ↦ h)
        rw [show shiftedLRMartingale L k (n + 1) = fun ω ↦ (M * L (n + 1) k) ω - 1 from by
            ext ω; rw [shiftedLRMartingale_of_le (by omega), congrFun hML_eq ω],
          show shiftedLRMartingale L k n = fun ω ↦ M ω - 1 from
            funext (shiftedLRMartingale_of_le hkn),
          integral_sub hML_int.integrableOn (integrable_const 1).integrableOn,
          integral_sub hM_int.integrableOn (integrable_const 1).integrableOn, hint_ML]

private lemma sum_shiftedLRMartingale_eq {L : ℕ → ℕ → Ω → ℝ} {m N : ℕ} (hmN : m ≤ N) (ω : Ω) :
    ∑ k ∈ Finset.Icc 1 N, shiftedLRMartingale L k m ω = modSRProcess L m ω - (m : ℝ) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [modSRProcess, Finset.sum_eq_zero fun k hk ↦
      shiftedLRMartingale_of_lt (Nat.lt_of_succ_le (Finset.mem_Icc.mp hk).1) ω]
  · have h1m : Finset.Icc 1 N = Finset.Icc 1 m ∪ Finset.Icc (m + 1) N := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) N) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        have := (Finset.mem_Icc.mp hk1).2; have := (Finset.mem_Icc.mp hk2).1; omega
    rw [h1m, Finset.sum_union hdisj, Finset.sum_eq_zero fun k hk ↦
        shiftedLRMartingale_of_lt (Nat.lt_of_succ_le (Finset.mem_Icc.mp hk).1) ω, add_zero,
      Finset.sum_congr rfl fun k hk ↦ shiftedLRMartingale_of_le (Finset.mem_Icc.mp hk).2 ω,
      Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one]
    cases m with | zero => exact absurd rfl hm0 | succ r => rfl

private lemma martingale_modSRProcess_sub_nat {P_inf : Measure Ω} [IsProbabilityMeasure P_inf]
    {ℱ : Filtration ℕ m0} {L : ℕ → ℕ → Ω → ℝ}
    (hL_meas : ∀ k ≥ 1, ∀ i ≥ k, StronglyMeasurable[ℱ i] (L i k))
    (hL_int : ∀ k ≥ 1, ∀ i ≥ k, Integrable (L i k) P_inf)
    (hL_cond : ∀ k ≥ 1, ∀ i ≥ k, P_inf[L i k | ℱ (i - 1)] =ᵐ[P_inf] 1)
    (hL_prod_int : ∀ k ≥ 1, ∀ i > k,
      Integrable (fun ω ↦ ∏ j ∈ Finset.Icc k (i - 1), L j k ω) P_inf) :
    Martingale (fun n ω ↦ modSRProcess L n ω - (n : ℝ)) ℱ P_inf := by
  have hsum_mart {N : ℕ} (hN : 1 ≤ N) :
      Martingale (fun n ω ↦ ∑ k ∈ Finset.Icc 1 N, shiftedLRMartingale L k n ω) ℱ P_inf := by
    induction N, hN using Nat.le_induction with
    | base => simpa only [Finset.Icc_self, Finset.sum_singleton] using
        martingale_shiftedLRMartingale hL_meas hL_int hL_cond hL_prod_int le_rfl
    | succ M hM ih =>
      have hsplit : (fun n ω ↦ ∑ k ∈ Finset.Icc 1 (M + 1), shiftedLRMartingale L k n ω) =
          (fun n ω ↦ ∑ k ∈ Finset.Icc 1 M, shiftedLRMartingale L k n ω) +
            shiftedLRMartingale L (M + 1) := by
        ext n ω
        have h1 : Finset.Icc 1 (M + 1) = Finset.Icc 1 M ∪ {M + 1} := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
        rw [Pi.add_apply, h1, Finset.sum_union (Finset.disjoint_singleton_right.mpr (by simp)),
          Finset.sum_singleton]; rfl
      rw [hsplit]
      exact ih.add (martingale_shiftedLRMartingale hL_meas hL_int hL_cond hL_prod_int
        (Nat.le_add_left 1 M))
  refine martingale_of_setIntegral_eq_succ
    (fun n ↦ (stronglyAdapted_modSRProcess hL_meas n).sub
      (@stronglyMeasurable_const _ _ (ℱ n) _ (n : ℝ)))
    (fun n ↦ by
      rw [show (fun ω ↦ modSRProcess L n ω - (n : ℝ)) =
        fun ω ↦ ∑ k ∈ Finset.Icc 1 (n + 1), shiftedLRMartingale L k n ω from
        funext fun ω ↦ (sum_shiftedLRMartingale_eq (Nat.le_succ n) ω).symm]
      exact (hsum_mart (Nat.succ_pos n)).integrable n)
    (fun n s hs ↦ by
      rw [show (fun ω ↦ modSRProcess L (n + 1) ω - ((n + 1 : ℕ) : ℝ)) =
          fun ω ↦ ∑ k ∈ Finset.Icc 1 (n + 1), shiftedLRMartingale L k (n + 1) ω from
          funext fun ω ↦ (sum_shiftedLRMartingale_eq le_rfl ω).symm,
        show (fun ω ↦ modSRProcess L n ω - (n : ℝ)) =
          fun ω ↦ ∑ k ∈ Finset.Icc 1 (n + 1), shiftedLRMartingale L k n ω from
          funext fun ω ↦ (sum_shiftedLRMartingale_eq (Nat.le_succ n) ω).symm]
      exact (hsum_mart (Nat.succ_pos n)).setIntegral_eq (Nat.le_succ n) hs)

private noncomputable def equivalentOneStepLR (L : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  modSRProcess L (n + 1) ω / (1 + modSRProcess L n ω)

private lemma shiryaevRobertsProcess_equivalentOneStepLR (L : ℕ → ℕ → Ω → ℝ)
    (hL_pos : ∀ k ≥ 1, ∀ i ≥ k, ∀ ω, 0 < L i k ω) (n : ℕ) (ω : Ω) :
    shiryaevRobertsProcess (equivalentOneStepLR L) 0 n ω = modSRProcess L n ω := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [shiryaevRobertsProcess_succ, ih, equivalentOneStepLR]
    exact mul_div_cancel₀ _ (by linarith [modSRProcess_nonneg hL_pos m ω])

private lemma shiryaevRobertsStoppingTime_le_modGenCusumStoppingTime {L : ℕ → ℕ → Ω → ℝ}
    (hL_pos : ∀ k ≥ 1, ∀ i ≥ k, ∀ ω, 0 < L i k ω) {γ : ℝ} (hγ : 1 < γ) (ω : Ω) :
    shiryaevRobertsStoppingTime (equivalentOneStepLR L) 0 γ ω ≤
      modGenCusumStoppingTime (fun i k ω' ↦ Real.log (L i k ω')) γ ω := by
  rw [modGenCusumStoppingTime_def]
  refine le_sInf ?_; rintro _ ⟨n, ⟨_, hge⟩, rfl⟩
  cases n with
  | zero => omega
  | succ m =>
    rw [modGenCusumStat_succ] at hge
    obtain ⟨k, hk, hsum⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr (Nat.succ_pos m))
      (fun k ↦ ∑ i ∈ Finset.Icc k (m + 1), Real.log (L i k ω))
    rw [hsum] at hge
    have hpos : ∀ i ∈ Finset.Icc k (m + 1), 0 < L i k ω :=
      fun i hi ↦ hL_pos k (Finset.mem_Icc.mp hk).1 i (Finset.mem_Icc.mp hi).1 ω
    have hprod_ge : γ ≤ ∏ i ∈ Finset.Icc k (m + 1), L i k ω := by
      rw [← Real.exp_log (Finset.prod_pos hpos), Real.log_prod (fun i hi ↦ (hpos i hi).ne'),
        ← Real.exp_log (zero_lt_one.trans hγ)]
      exact Real.exp_le_exp.mpr hge
    have hsr_ge : γ ≤ shiryaevRobertsProcess (equivalentOneStepLR L) 0 (m + 1) ω := by
      rw [shiryaevRobertsProcess_equivalentOneStepLR L hL_pos]
      exact hprod_ge.trans (Finset.single_le_sum
        (f := fun j ↦ ∏ i ∈ Finset.Icc j (m + 1), L i j ω)
        (fun j hj ↦ Finset.prod_nonneg fun i hi ↦
          (hL_pos j (Finset.mem_Icc.mp hj).1 i (Finset.mem_Icc.mp hi).1 ω).le) hk)
    exact sInf_le (Set.mem_image_of_mem Nat.cast hsr_ge)

/-- **Theorem 4.1 Part (2)** (, Eq. 311–315): for every `γ : ℝ`,
`arlFalseAlarm P_inf (modGenCusumStoppingTime (fun i k ω ↦ Real.log (L i k ω)) γ) ≥ γ`. -/
theorem thm_modifiedconds_part2 {P_inf : Measure Ω} {P_nu : ℕ → Measure Ω}
    {ℱ : Filtration ℕ m0} {L : ℕ → ℕ → Ω → ℝ} {γ : ℝ}
    (hmodel : IsChangePointLikelihoodModel P_inf P_nu ℱ L) :
    ENNReal.ofReal γ ≤
      arlFalseAlarm P_inf (modGenCusumStoppingTime (fun i k ω ↦ Real.log (L i k ω)) γ) := by
  rcases hmodel with ⟨hP_inf, _, hL_meas, hL_pos, _, _, hL_int, hL_cond, hL_prod_int⟩
  by_cases hγ : γ ≤ 1
  · calc ENNReal.ofReal γ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hγ
      _ = 1 := ENNReal.ofReal_one
      _ = ∫⁻ _, (1 : ℝ≥0∞) ∂P_inf := by simp
      _ ≤ arlFalseAlarm P_inf (modGenCusumStoppingTime (fun i k ω ↦ Real.log (L i k ω)) γ) := by
        rw [arlFalseAlarm_def]
        refine lintegral_mono fun ω ↦ ?_
        have h1 : (1 : WithTop ℕ) ≤
            modGenCusumStoppingTime (fun i k ω ↦ Real.log (L i k ω)) γ ω := by
          rw [modGenCusumStoppingTime_def]
          refine le_sInf ?_
          rintro _ ⟨n, hn, rfl⟩
          exact WithTop.coe_le_coe.mpr hn.1
        exact ENat.toENNReal_one.symm.trans_le (ENat.toENNReal_mono h1)
  push Not at hγ
  have hmart := martingale_modSRProcess_sub_nat hL_meas hL_int hL_cond hL_prod_int
  have hL'_meas (n : ℕ) : StronglyMeasurable[ℱ (n + 1)] (equivalentOneStepLR L n) :=
    (stronglyAdapted_modSRProcess hL_meas (n + 1)).div
      ((@stronglyMeasurable_const _ _ (ℱ n) _ 1).add
        (stronglyAdapted_modSRProcess hL_meas n) |>.mono (ℱ.mono (Nat.le_succ n)))
  have hL'_nn (n : ℕ) : 0 ≤ᵐ[P_inf] equivalentOneStepLR L n :=
    Eventually.of_forall fun ω ↦ div_nonneg (modSRProcess_nonneg hL_pos (n + 1) ω)
      (by linarith [modSRProcess_nonneg hL_pos n ω])
  have hR_int (n : ℕ) : Integrable (modSRProcess L n) P_inf := by
    convert (hmart.integrable n).add (integrable_const (n : ℝ)) using 1; ext ω; simp
  have hL'_int (n : ℕ) : Integrable (equivalentOneStepLR L n) P_inf := by
    refine (hR_int (n + 1)).mono'
      ((hL'_meas n).mono (ℱ.le (n + 1))).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ equivalentOneStepLR L n ω := div_nonneg (modSRProcess_nonneg hL_pos (n + 1) ω)
      (by linarith [modSRProcess_nonneg hL_pos n ω])
    rw [Real.norm_of_nonneg hnn]
    exact div_le_self (modSRProcess_nonneg hL_pos (n + 1) ω)
      (by linarith [modSRProcess_nonneg hL_pos n ω])
  have hL'_cond (n : ℕ) : P_inf[equivalentOneStepLR L n | ℱ n] ≤ᵐ[P_inf] 1 := by
    have hce_sub := hmart.condExp_ae_eq (Nat.le_succ n)
    have hce_R : P_inf[modSRProcess L (n + 1) | ℱ n] =ᵐ[P_inf] fun ω ↦ 1 + modSRProcess L n ω := by
      have hsub1 : P_inf[fun ω ↦ modSRProcess L (n + 1) ω - ((n + 1 : ℕ) : ℝ) | ℱ n] =ᵐ[P_inf]
          P_inf[modSRProcess L (n + 1) | ℱ n] - P_inf[fun _ : Ω ↦ ((n + 1 : ℕ) : ℝ) | ℱ n] :=
        condExp_sub (hR_int (n + 1)) (integrable_const ((n + 1 : ℕ) : ℝ)) (ℱ n)
      filter_upwards [hce_sub, hsub1] with ω h1 h2
      rw [h2, Pi.sub_apply, condExp_const (ℱ.le n)] at h1; dsimp only at h1; push_cast at h1
      linarith
    have hinv_meas : StronglyMeasurable[ℱ n] (fun ω ↦ (1 + modSRProcess L n ω)⁻¹) := by
      let _ : MeasurableSpace Ω := ℱ n
      exact ((measurable_const.add
        (stronglyAdapted_modSRProcess hL_meas n).measurable).inv).stronglyMeasurable
    have hL'_eq : equivalentOneStepLR L n =
        (fun ω ↦ (1 + modSRProcess L n ω)⁻¹) * modSRProcess L (n + 1) := by
      ext ω; simp [equivalentOneStepLR, div_eq_inv_mul]
    have hpull := condExp_mul_of_stronglyMeasurable_left hinv_meas (hL'_eq ▸ hL'_int n)
      (hR_int (n + 1))
    filter_upwards [hpull, hce_R] with ω h1 h2
    rw [hL'_eq, h1, Pi.mul_apply, h2, Pi.one_apply]
    exact (inv_mul_cancel₀ (by linarith [modSRProcess_nonneg hL_pos n ω] :
      0 < 1 + modSRProcess L n ω).ne').le
  have hsr := ofReal_sub_le_lintegral_shiryaevRobertsStoppingTime (B := γ) le_rfl hL'_meas hL'_int
    hL'_nn (zero_lt_one.trans hγ).le hL'_cond
  rw [sub_zero] at hsr
  rw [arlFalseAlarm_def]
  exact hsr.trans (lintegral_mono fun ω ↦ ENat.toENNReal_mono
    (shiryaevRobertsStoppingTime_le_modGenCusumStoppingTime hL_pos hγ ω))

end Theorem41Part2

end Papers.arxiv_2303_02324

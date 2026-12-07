module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Becker, Konstantinos Panagiotou,
   "Limit Laws for Consensus Protocols on the Complete Graph", arXiv:2605.19131 (v2),
   https://arxiv.org/abs/2605.19131v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19131.FluctuationProfile
public import Papers.arxiv_2605_19131.MiddlePhases
public import Papers.arxiv_2605_19131.Protocols

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Ending-Phase Critical Thresholds and Super-Exponential Concentration

This module formalizes the ending-phase critical-threshold and trajectory-concentration lemmas
(`\label{lem: threshold sqrt(n)}`, and
`\label{lem: ending phase concentration}`) from Julian Becker and Konstantinos Panagiotou,
*Limit Laws for Consensus Protocols on the Complete Graph* (`arXiv:2605.19131v2`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_19131.endingCritThreshold`, `threshold_critical_zero_prob_le`, and
  `threshold_critical_pos_prob_le`: sharp `n^{(m-1)/m}` critical-threshold one-step termination
  bounds.
* `Papers.arxiv_2605_19131.endingHorizon`, `endingStepConc_prob_ge`, and
  `tendsto_endingStepConc_uniform`: simultaneous binomial step concentration over
  `0 ≤ t ≤ ⌊2 log_m ln n⌋₊`.
* `Papers.arxiv_2605_19131.deterministic_endingPhase_bound` and
  `endingPhase_concentration_uniform`: inductive ending-phase trajectory concentration.

## Source correspondence

* Section 2 (`\label{subsec: runtime 2 proof}`, `main.tex:1017–1038, 1101–1276`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_19131

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Asymptotics ENNReal NNReal ProbabilityTheory Topology unitInterval

/-! ### Elementary Binomial Tail Inequalities and One-Step Markov Conditioning -/

private lemma one_sub_mul_le_pow_one_sub {u : ℝ} (hu1 : u ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * u ≤ (1 - u) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [pow_succ]
    have hmul := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu1)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg u)]

private lemma ae_nat_map_cast_binomial (n : ℕ) (p : unitInterval) :
    ∀ᵐ y ∂Bin(ℝ, n, p), ∃ k : ℕ, y = (k : ℝ) := by
  have hm : MeasurableSet {y : ℝ | ∃ k : ℕ, y = (k : ℝ)} :=
    (show {y : ℝ | ∃ k : ℕ, y = (k : ℝ)} = ⋃ k : ℕ, {(k : ℝ)} by
      ext y; simp only [mem_ofPred_eq, mem_iUnion, mem_singleton_iff]) ▸
      MeasurableSet.iUnion fun _ ↦ measurableSet_singleton _
  rw [ae_map_iff (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable hm]
  exact ae_of_all _ fun k ↦ ⟨k, rfl⟩

private lemma binomial_real_zero_le_exp (n : ℕ) (p : unitInterval) :
    Bin(ℝ, n, p).real {(0 : ℝ)} ≤ Real.exp (-(n : ℝ) * (p : ℝ)) := by
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hle_exp : 1 - (p : ℝ) ≤ Real.exp (-(p : ℝ)) := by
    linarith [Real.add_one_le_exp (-(p : ℝ))]
  rw [map_cast_binomial_real_zero]
  calc (1 - (p : ℝ)) ^ n
      ≤ Real.exp (-(p : ℝ)) ^ n := pow_le_pow_left₀ (sub_nonneg.mpr hp1) hle_exp n
    _ = Real.exp (-(n : ℝ) * (p : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf

private lemma binomial_real_pos_le_mul (n : ℕ) (p : unitInterval) :
    Bin(ℝ, n, p).real {y : ℝ | 0 < y} ≤ (n : ℝ) * (p : ℝ) := by
  let _ : IsProbabilityMeasure Bin(ℝ, n, p) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance
  have hae : ({y : ℝ | 0 < y} : Set ℝ) =ᵐ[Bin(ℝ, n, p)] {(0 : ℝ)}ᶜ := by
    filter_upwards [ae_nat_map_cast_binomial n p] with y ⟨k, hk⟩
    subst hk
    simp only [mem_compl_iff, mem_singleton_iff, Nat.cast_pos, Nat.cast_eq_zero,
      Nat.pos_iff_ne_zero]
  rw [measureReal_congr hae, probReal_compl_eq_one_sub (measurableSet_singleton 0),
    map_cast_binomial_real_zero]
  linarith [one_sub_mul_le_pow_one_sub p.2.2 n]

private lemma measureReal_ge_map_cast_binomial_le (n : ℕ) (p : unitInterval) {a : ℝ}
    (ha : 0 < a) :
    Bin(ℝ, n, p).real {y : ℝ | a ≤ y} ≤ (n : ℝ) * (p : ℝ) / a := by
  let S : Set ℝ := {y : ℝ | a ≤ y}
  have hS : MeasurableSet S := measurableSet_Ici
  have hae_nn : ∀ᵐ y ∂Bin(ℝ, n, p), 0 ≤ y :=
    (ae_nat_map_cast_binomial n p).mono fun _ ⟨k, hk⟩ ↦ hk ▸ Nat.cast_nonneg k
  have hint : Integrable id Bin(ℝ, n, p) := integrable_map_cast_binomial _
  rw [le_div_iff₀ ha, mul_comm _ a]
  calc a * Bin(ℝ, n, p).real S
      = ∫ _ in S, a ∂Bin(ℝ, n, p) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ y in S, y ∂Bin(ℝ, n, p) :=
        setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
          hint.integrableOn hS fun _ hy ↦ hy
    _ ≤ ∫ y, y ∂Bin(ℝ, n, p) := setIntegral_le_integral hint hae_nn
    _ = (n : ℝ) * (p : ℝ) := by
        simpa [mul_comm] using integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, n, p)))

private lemma measureReal_abs_sub_ge_chebyshev_binomial (n : ℕ) (p : unitInterval) {a : ℝ}
    (ha : 0 < a) :
    Bin(ℝ, n, p).real {y : ℝ | a ≤ |y - (n : ℝ) * (p : ℝ)|} ≤
      (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) / a ^ 2 := by
  let μ₀ : ℝ := (n : ℝ) * (p : ℝ)
  let S : Set ℝ := {y : ℝ | a ≤ |y - μ₀|}
  have hS : MeasurableSet S :=
    measurableSet_Ici.preimage ((measurable_id.sub measurable_const).norm)
  let g : ℝ → ℝ := fun y ↦ (y - μ₀) ^ 2
  have hg_int : Integrable g Bin(ℝ, n, p) := integrable_map_cast_binomial _
  have hmean : ∫ y : ℝ, y ∂Bin(ℝ, n, p) = μ₀ := by
    simpa [μ₀, mul_comm] using integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, n, p)))
  have hg_mean : ∫ y : ℝ, g y ∂Bin(ℝ, n, p) = (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
    have hmem : MemLp id 2 Bin(ℝ, n, p) :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 (integrable_map_cast_binomial _)
    have hv := variance_eq_integral hmem.aemeasurable
    have hv_val := variance_id_map_cast_binomial n p
    simp only [id_eq, hmean] at hv
    calc ∫ y : ℝ, g y ∂Bin(ℝ, n, p) = Var[id; Bin(ℝ, n, p)] := hv.symm
      _ = (p : ℝ) * (1 - (p : ℝ)) * (n : ℝ) := hv_val
      _ = (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by ring
  rw [le_div_iff₀ (sq_pos_of_pos ha), mul_comm _ (a ^ 2)]
  calc a ^ 2 * Bin(ℝ, n, p).real S
      = ∫ _ in S, a ^ 2 ∂Bin(ℝ, n, p) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ y in S, g y ∂Bin(ℝ, n, p) :=
        setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
          hg_int.integrableOn hS fun y hy ↦ by
            dsimp only [g]; rw [← sq_abs (y - μ₀)]
            exact pow_le_pow_left₀ ha.le hy 2
    _ ≤ ∫ y, g y ∂Bin(ℝ, n, p) := setIntegral_le_integral hg_int (ae_of_all _ fun _ ↦ sq_nonneg _)
    _ = (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := hg_mean

/-- General one-step conditional transition bound for any consensus process `Y`: if every state
`z ∈ S ∩ [0, n]` transitions into `T` with probability at most `B ≥ 0`, then
`P(Y t ∈ S ∧ Y (t + 1) ∈ T) ≤ B` for every `t : ℕ` and `y₀ ∈ [0, n]`. -/
theorem IsConsensusProcess.measureReal_eval_mem_inter_succ_le {f : ℝ → ℝ} {n : ℕ} {y₀ : ℝ}
    (hy₀ : y₀ ∈ Icc (0 : ℝ) (n : ℝ)) {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ}
    {P : Measure Ω} (hY : IsConsensusProcess f n y₀ Y P) {S T : Set ℝ} (hT : MeasurableSet T)
    {B : ℝ} (hB : 0 ≤ B)
    (hstep : ∀ z ∈ S ∩ Icc (0 : ℝ) (n : ℝ), Bin(ℝ, n, clampedUpdateProb f n z).real T ≤ B)
    (t : ℕ) :
    P.real (Y t ⁻¹' S ∩ Y (t + 1) ⁻¹' T) ≤ B := by
  let _ := hY.isProbabilityMeasure
  cases t with
  | zero =>
    by_cases hyS : y₀ ∈ S
    · have hae : (Y 0 ⁻¹' S ∩ Y 1 ⁻¹' T : Set Ω) =ᵐ[P] Y 1 ⁻¹' T := by
        filter_upwards [hY.eval_zero_ae] with ω h0
        simp [h0, hyS]
      rw [measureReal_congr hae, measureReal_def,
        ← Measure.map_apply_of_aemeasurable hY.hasLaw_eval_one.aemeasurable hT,
        hY.hasLaw_eval_one.map_eq, ← measureReal_def]
      exact hstep y₀ ⟨hyS, hy₀⟩
    · have hae : (Y 0 ⁻¹' S ∩ Y 1 ⁻¹' T : Set Ω) =ᵐ[P] ∅ := by
        filter_upwards [hY.eval_zero_ae] with ω h0
        simp [h0, hyS]
      rw [measureReal_congr hae, measureReal_empty]
      exact hB
  | succ r =>
    set t₀ : ℕ := r + 1
    have ht₀ : 1 ≤ t₀ := by omega
    classical
    let K : Finset ℕ := (Finset.Iic n).filter fun k ↦ (k : ℝ) ∈ S
    have hae_part : (Y t₀ ⁻¹' S ∩ Y (t₀ + 1) ⁻¹' T : Set Ω) =ᵐ[P]
        ⋃ k ∈ K, (Y t₀ ⁻¹' {(k : ℝ)} ∩ Y (t₀ + 1) ⁻¹' T) := by
      filter_upwards [hY.exists_nat_eq_ae ht₀] with ω ⟨k, hk, hEq⟩
      simp only [K, Finset.mem_filter, Finset.mem_Iic, mem_inter_iff, mem_preimage, mem_iUnion,
        mem_singleton_iff]
      refine ⟨fun ⟨hS_ω, hT_ω⟩ ↦ ⟨k, ⟨hk, hEq ▸ hS_ω⟩, hEq, hT_ω⟩, ?_⟩
      rintro ⟨j, ⟨_, hjS⟩, hjEq, hT_ω⟩
      exact ⟨hjEq.symm ▸ hjS, hT_ω⟩
    have hdisj : Pairwise fun i j : ℕ ↦
        Disjoint (Y t₀ ⁻¹' {(i : ℝ)} : Set Ω) (Y t₀ ⁻¹' {(j : ℝ)}) :=
      fun i j hij ↦ Set.disjoint_left.2 fun _ h1 h2 ↦
        hij (Nat.cast_injective (h1.symm.trans h2))
    have hnull_k : ∀ k : ℕ, NullMeasurableSet (Y t₀ ⁻¹' {(k : ℝ)}) P := fun k ↦
      (hY.aemeasurable_eval t₀).nullMeasurable (measurableSet_singleton _)
    have hnull_inter : ∀ k : ℕ,
        NullMeasurableSet (Y t₀ ⁻¹' {(k : ℝ)} ∩ Y (t₀ + 1) ⁻¹' T) P := fun k ↦
      (hnull_k k).inter ((hY.aemeasurable_eval (t₀ + 1)).nullMeasurable hT)
    rw [measureReal_congr hae_part,
      measureReal_biUnion_finset₀
        (fun i _ j _ hij ↦ ((hdisj hij).mono inter_subset_left inter_subset_left).aedisjoint)
        (fun k _ ↦ hnull_inter k)]
    calc ∑ k ∈ K, P.real (Y t₀ ⁻¹' {(k : ℝ)} ∩ Y (t₀ + 1) ⁻¹' T)
        ≤ ∑ k ∈ K, P.real (Y t₀ ⁻¹' {(k : ℝ)}) * B := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          obtain ⟨hk_iic, hkS⟩ := Finset.mem_filter.mp hk
          rw [hY.measureReal_eval_eq_inter_succ ht₀ k hT]
          exact mul_le_mul_of_nonneg_left
            (hstep (k : ℝ) ⟨hkS, Nat.cast_nonneg k, Nat.cast_le.mpr (Finset.mem_Iic.mp hk_iic)⟩)
            measureReal_nonneg
      _ = (∑ k ∈ K, P.real (Y t₀ ⁻¹' {(k : ℝ)})) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * B := by
          refine mul_le_mul_of_nonneg_right ?_ hB
          rw [← measureReal_biUnion_finset₀ (fun i _ j _ hij ↦ (hdisj hij).aedisjoint)
            (fun k _ ↦ hnull_k k)]
          exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      _ = B := one_mul B

/-! ### Lemma 2.3: Critical Threshold `n^{(m - 1) / m}` -/

/-- Critical minority-count threshold `n^{(m - 1) / m}` at which `E[Y_{t+1} | Y_t] = Θ(1)` for an
order-`m` majority-type update function (`endingCritThreshold 2 n = √n`). -/
noncomputable def endingCritThreshold (m n : ℕ) : ℝ :=
  (n : ℝ) ^ (((m : ℝ) - 1) / (m : ℝ))

/-- Definitional unfolding of `endingCritThreshold`. -/
theorem endingCritThreshold_def (m n : ℕ) :
    endingCritThreshold m n = (n : ℝ) ^ (((m : ℝ) - 1) / (m : ℝ)) := by rfl

/-- At `m = 2`, `endingCritThreshold 2 n = √n`. -/
@[simp]
theorem endingCritThreshold_two (n : ℕ) : endingCritThreshold 2 n = √(n : ℝ) := by
  rw [endingCritThreshold_def, Nat.cast_ofNat,
    show ((2 : ℝ) - 1) / (2 : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]

/-- Critical-threshold upper survival bound (`\label{lem: threshold sqrt(n)}`, `main.tex:1029–1038`,
`1264–1270`): for `Y_t ≥ n^{(m - 1) / m} ln n`,
`P(Y_t ≥ n^{(m - 1) / m} ln n ∧ Y_{t + 1} = 0) ≤ exp(-c_l (ln n)^m) = o(1)`. -/
theorem threshold_critical_zero_prob_le {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) :
    ∃ c_l > 0, ∀ {n : ℕ}, 2 ≤ n → ∀ {y₀ : ℝ}, y₀ ∈ Icc (0 : ℝ) (n : ℝ) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ} {P : Measure Ω},
        IsConsensusProcess f n y₀ Y P → ∀ t : ℕ,
          P.real ({ω | endingCritThreshold m n * Real.log (n : ℝ) ≤ Y t ω} ∩
              {ω | Y (t + 1) ω = 0}) ≤
            Real.exp (-c_l * (Real.log (n : ℝ)) ^ m) := by
  obtain ⟨c_l, hc_l, _, _, hmon⟩ := hf.exists_monomial_sandwich
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hf.m_pos
  refine ⟨c_l, hc_l, fun {n} hn {y₀} hy₀ {Ω} _ {Y P} hY t ↦ ?_⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  refine hY.measureReal_eval_mem_inter_succ_le hy₀
    (S := Ici (endingCritThreshold m n * Real.log (n : ℝ))) (T := {(0 : ℝ)})
    (measurableSet_singleton 0) (Real.exp_pos _).le (fun z ⟨hz_lo, hz_Icc⟩ ↦ ?_) t
  have hdiv_Icc : z / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hz_Icc.1 hnpos.le, (div_le_one hnpos).mpr hz_Icc.2⟩
  refine (binomial_real_zero_le_exp n (clampedUpdateProb f n z)).trans ?_
  rw [coe_clampedUpdateProb_of_mem_Icc hf.mapsTo (by omega) hz_Icc]
  refine Real.exp_le_exp.mpr ?_
  have hcrit_pow : (endingCritThreshold m n / (n : ℝ)) ^ m * (n : ℝ) = 1 := by
    rw [endingCritThreshold_def, div_eq_mul_inv,
      show ((n : ℝ) ^ (((m : ℝ) - 1) / (m : ℝ)) * (n : ℝ)⁻¹) =
        (n : ℝ) ^ (-(1 / (m : ℝ))) by
        rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hnpos]
        congr 1; field_simp [hm_pos.ne']; ring,
      ← Real.rpow_natCast _ m, ← Real.rpow_mul hnpos.le,
      show -(1 / (m : ℝ)) * (m : ℝ) = -1 by field_simp [hm_pos.ne'],
      Real.rpow_neg_one, inv_mul_cancel₀ hnpos.ne']
  have hz_pow : (Real.log (n : ℝ)) ^ m ≤ (z / (n : ℝ)) ^ m * (n : ℝ) := by
    have hdiv_ge : endingCritThreshold m n * Real.log (n : ℝ) / (n : ℝ) ≤ z / (n : ℝ) :=
      div_le_div_of_nonneg_right hz_lo hnpos.le
    calc (Real.log (n : ℝ)) ^ m
        = ((endingCritThreshold m n / (n : ℝ)) ^ m * (n : ℝ)) * (Real.log (n : ℝ)) ^ m := by
          rw [hcrit_pow, one_mul]
      _ = (endingCritThreshold m n * Real.log (n : ℝ) / (n : ℝ)) ^ m * (n : ℝ) := by
          rw [mul_div_right_comm, mul_pow]; ring
      _ ≤ (z / (n : ℝ)) ^ m * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by rw [endingCritThreshold_def]; positivity)
            hdiv_ge m) hnpos.le
  have hfl := (hmon (z / (n : ℝ)) hdiv_Icc).1
  nlinarith [mul_le_mul_of_nonneg_right hfl hnpos.le]

/-- Critical-threshold one-step absorption bound (`\label{lem: threshold sqrt(n)}`,
`main.tex:1029–1038, 1271–1275`): for `Y_{t'} ≤ n^{(m - 1) / m} / ln n`,
`P(Y_{t'} ≤ n^{(m - 1) / m} / ln n ∧ Y_{t' + 1} > 0) ≤ c_u (ln n)^{-m} = o(1)`. -/
theorem threshold_critical_pos_prob_le {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) :
    ∃ c_u > 0, ∀ {n : ℕ}, 2 ≤ n → ∀ {y₀ : ℝ}, y₀ ∈ Icc (0 : ℝ) (n : ℝ) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ} {P : Measure Ω},
        IsConsensusProcess f n y₀ Y P → ∀ t' : ℕ,
          P.real ({ω | Y t' ω ≤ endingCritThreshold m n / Real.log (n : ℝ)} ∩
              {ω | 0 < Y (t' + 1) ω}) ≤
            c_u * ((Real.log (n : ℝ)) ^ m)⁻¹ := by
  obtain ⟨_, _, c_u, hc_u, hmon⟩ := hf.exists_monomial_sandwich
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hf.m_pos
  refine ⟨c_u, hc_u, fun {n} hn {y₀} hy₀ {Ω} _ {Y P} hY t' ↦ ?_⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  refine hY.measureReal_eval_mem_inter_succ_le hy₀
    (S := Iic (endingCritThreshold m n / Real.log (n : ℝ))) (T := Ioi (0 : ℝ))
    measurableSet_Ioi (by positivity) (fun z ⟨hz_hi, hz_Icc⟩ ↦ ?_) t'
  have hdiv_Icc : z / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hz_Icc.1 hnpos.le, (div_le_one hnpos).mpr hz_Icc.2⟩
  refine (binomial_real_pos_le_mul n (clampedUpdateProb f n z)).trans ?_
  rw [coe_clampedUpdateProb_of_mem_Icc hf.mapsTo (by omega) hz_Icc]
  have hcrit_pow : (endingCritThreshold m n / (n : ℝ)) ^ m * (n : ℝ) = 1 := by
    rw [endingCritThreshold_def, div_eq_mul_inv,
      show ((n : ℝ) ^ (((m : ℝ) - 1) / (m : ℝ)) * (n : ℝ)⁻¹) =
        (n : ℝ) ^ (-(1 / (m : ℝ))) by
        rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hnpos]
        congr 1; field_simp [hm_pos.ne']; ring,
      ← Real.rpow_natCast _ m, ← Real.rpow_mul hnpos.le,
      show -(1 / (m : ℝ)) * (m : ℝ) = -1 by field_simp [hm_pos.ne'],
      Real.rpow_neg_one, inv_mul_cancel₀ hnpos.ne']
  have hz_pow : (z / (n : ℝ)) ^ m * (n : ℝ) ≤ ((Real.log (n : ℝ)) ^ m)⁻¹ := by
    have hdiv_le : z / (n : ℝ) ≤ endingCritThreshold m n / Real.log (n : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right hz_hi hnpos.le
    calc (z / (n : ℝ)) ^ m * (n : ℝ)
        ≤ (endingCritThreshold m n / Real.log (n : ℝ) / (n : ℝ)) ^ m * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hdiv_Icc.1 hdiv_le m) hnpos.le
      _ = ((endingCritThreshold m n / (n : ℝ)) ^ m * (n : ℝ)) * ((Real.log (n : ℝ)) ^ m)⁻¹ := by
          rw [div_right_comm, div_eq_mul_inv _ (Real.log (n : ℝ)), mul_pow, inv_pow]; ring
      _ = ((Real.log (n : ℝ)) ^ m)⁻¹ := by rw [hcrit_pow, one_mul]
  have hfu := (hmon (z / (n : ℝ)) hdiv_Icc).2
  calc (n : ℝ) * f (z / (n : ℝ))
      ≤ (n : ℝ) * (c_u * (z / (n : ℝ)) ^ m) := mul_le_mul_of_nonneg_left hfu hnpos.le
    _ = c_u * ((z / (n : ℝ)) ^ m * (n : ℝ)) := by ring
    _ ≤ c_u * ((Real.log (n : ℝ)) ^ m)⁻¹ := mul_le_mul_of_nonneg_left hz_pow hc_u.le

/-- Sub-polynomial `n^{1/4}` absorption bound (`\label{consequ of Lem 2.8}`, line 1176): when
`Y_{t'} ≤ n^{1/4}`, `P(Y_{t'+1} > 0) ≤ c_u * n^{-1/2}`. -/
theorem threshold_rpow_quarter_pos_prob_le {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) :
    ∃ c_u > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {y₀ : ℝ}, y₀ ∈ Icc (0 : ℝ) (n : ℝ) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ} {P : Measure Ω},
        IsConsensusProcess f n y₀ Y P → ∀ t' : ℕ,
          P.real ({ω | Y t' ω ≤ (n : ℝ) ^ (1 / 4 : ℝ)} ∩ {ω | 0 < Y (t' + 1) ω}) ≤
            c_u * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨_, _, c_u, hc_u, hmon⟩ := hf.exists_monomial_sandwich
  refine ⟨c_u, hc_u, fun {n} hn {y₀} hy₀ {Ω} _ {Y P} hY t' ↦ ?_⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine hY.measureReal_eval_mem_inter_succ_le hy₀
    (S := Iic ((n : ℝ) ^ (1 / 4 : ℝ))) (T := Ioi (0 : ℝ))
    measurableSet_Ioi (by positivity) (fun z ⟨hz_hi, hz_Icc⟩ ↦ ?_) t'
  have hdiv_Icc : z / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hz_Icc.1 hnpos.le, (div_le_one hnpos).mpr hz_Icc.2⟩
  refine (binomial_real_pos_le_mul n (clampedUpdateProb f n z)).trans ?_
  rw [coe_clampedUpdateProb_of_mem_Icc hf.mapsTo hn hz_Icc]
  have hdiv_le : z / (n : ℝ) ≤ (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
    rw [div_le_iff₀ hnpos]
    refine hz_hi.trans_eq ?_
    calc (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (-(3 / 4 : ℝ)) * (n : ℝ) ^ (1 : ℝ) := by
          rw [← Real.rpow_add hnpos]; norm_num
      _ = (n : ℝ) ^ (-(3 / 4 : ℝ)) * (n : ℝ) := by rw [Real.rpow_one]
  have hpow2 : (z / (n : ℝ)) ^ m ≤ ((n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 :=
    (pow_le_pow_of_le_one hdiv_Icc.1 hdiv_Icc.2 hf.two_le_m).trans
      (pow_le_pow_left₀ hdiv_Icc.1 hdiv_le 2)
  have hrpow : (n : ℝ) * ((n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc (n : ℝ) * ((n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2
        = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(3 / 4 : ℝ) * (2 : ℝ)) := by
          rw [Real.rpow_one, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnpos.le]; norm_num
      _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hnpos]; norm_num
  have hfu := (hmon (z / (n : ℝ)) hdiv_Icc).2
  calc (n : ℝ) * f (z / (n : ℝ))
      ≤ (n : ℝ) * (c_u * (z / (n : ℝ)) ^ m) := mul_le_mul_of_nonneg_left hfu hnpos.le
    _ ≤ (n : ℝ) * (c_u * ((n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow2 hc_u.le) hnpos.le
    _ = c_u * ((n : ℝ) * ((n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2) := by ring
    _ = c_u * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hrpow]

private lemma rpow_log_le_const_mul_rpow {κ α : ℝ} (_ : 0 ≤ κ) (hα : 0 < α) :
    ∃ C > 0, ∀ x : ℝ, 3 ≤ x → (Real.log x) ^ κ ≤ C * x ^ α := by
  let k : ℕ := ⌈κ⌉₊ + 1
  have hk_pos : 0 < (k : ℝ) := by positivity
  have hκ_le : κ ≤ (k : ℝ) := (Nat.le_ceil κ).trans (by exact_mod_cast Nat.le_succ _)
  let β_exp : ℝ := α / (k : ℝ)
  have hβ_pos : 0 < β_exp := div_pos hα hk_pos
  refine ⟨(β_exp⁻¹) ^ k, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlog_ge1 : 1 ≤ Real.log x := by
    have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he3.trans hx)
  have hlog_le : Real.log x ≤ β_exp⁻¹ * x ^ β_exp := by
    have h1 : Real.log (x ^ β_exp) ≤ x ^ β_exp :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos β_exp)).trans (by linarith)
    rw [Real.log_rpow hx_pos] at h1
    exact (le_inv_mul_iff₀ hβ_pos).mpr h1
  calc (Real.log x) ^ κ
      ≤ (Real.log x) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hlog_ge1 hκ_le
    _ = (Real.log x) ^ k := Real.rpow_natCast _ k
    _ ≤ (β_exp⁻¹ * x ^ β_exp) ^ k := pow_le_pow_left₀ (by linarith) hlog_le k
    _ = (β_exp⁻¹) ^ k * (x ^ β_exp) ^ (k : ℝ) := by rw [mul_pow, Real.rpow_natCast]
    _ = (β_exp⁻¹) ^ k * x ^ α := by
        rw [← Real.rpow_mul hx_pos.le, show β_exp * (k : ℝ) = α by
          dsimp only [β_exp]; exact div_mul_cancel₀ α hk_pos.ne']

/-! ### Simultaneous Binomial Step Concentration -/

/-- Ending-phase round horizon `⌊2 log_m ln n⌋₊`. -/
noncomputable def endingHorizon (m n : ℕ) : ℕ :=
  ⌊2 * Real.logb (m : ℝ) (Real.log (n : ℝ))⌋₊

/-- Definitional unfolding of `endingHorizon`. -/
theorem endingHorizon_def (m n : ℕ) :
    endingHorizon m n = ⌊2 * Real.logb (m : ℝ) (Real.log (n : ℝ))⌋₊ := by rfl

@[simp]
theorem endingHorizon_apply (m n : ℕ) :
    endingHorizon m n = ⌊2 * Real.logb (m : ℝ) (Real.log (n : ℝ))⌋₊ := by rfl

private lemma endingHorizon_add_one_le_const_mul_rpow {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ n : ℕ, 3 ≤ n → ((endingHorizon m n : ℝ) + 1) ≤ C * (n : ℝ) ^ α := by
  obtain ⟨C₀, hC₀, hlog⟩ := rpow_log_le_const_mul_rpow (κ := 1) zero_le_one hα
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) hm
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm1
  let K : ℝ := 2 / Real.log (m : ℝ) + 1
  refine ⟨K * C₀, by positivity, fun n hn ↦ ?_⟩
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he3.trans hn3)
  have hlog_log : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hhor_le : (endingHorizon m n : ℝ) + 1 ≤ K * Real.log (n : ℝ) := by
    have hfl : (endingHorizon m n : ℝ) ≤ 2 * Real.logb (m : ℝ) (Real.log (n : ℝ)) :=
      Nat.floor_le (mul_nonneg zero_le_two (Real.logb_nonneg hm1 hlog_ge1))
    rw [Real.logb] at hfl
    have hdiv : 2 * (Real.log (Real.log (n : ℝ)) / Real.log (m : ℝ)) ≤
        (2 / Real.log (m : ℝ)) * Real.log (n : ℝ) := by
      rw [mul_div_assoc', div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_log zero_le_two) hlogm_pos.le
    dsimp only [K]
    linarith
  calc (endingHorizon m n : ℝ) + 1
      ≤ K * (Real.log (n : ℝ)) ^ (1 : ℝ) := by rwa [Real.rpow_one]
    _ ≤ K * (C₀ * (n : ℝ) ^ α) := mul_le_mul_of_nonneg_left (hlog (n : ℝ) hn3) (by positivity)
    _ = K * C₀ * (n : ℝ) ^ α := by ring

private lemma binomial_step_conc_compl_le {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) {δ : ℝ}
    (hδ : 0 < δ) :
    Bin(ℝ, n, p).real
      {y : ℝ | ((n : ℝ) * (p : ℝ)) ^ (1 / 2 + δ) + (n : ℝ) ^ δ < |y - (n : ℝ) * (p : ℝ)|} ≤
        max ((n : ℝ) ^ (-(δ / 2))) ((n : ℝ) ^ (-(δ ^ 2))) := by
  let _ : IsProbabilityMeasure Bin(ℝ, n, p) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance
  set μ₀ : ℝ := (n : ℝ) * (p : ℝ)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hμ₀_nn : 0 ≤ μ₀ := mul_nonneg hnpos.le p.2.1
  rcases le_or_gt μ₀ ((n : ℝ) ^ (δ / 2)) with hsmall | hlarge
  · have hae_nn : ∀ᵐ y ∂Bin(ℝ, n, p), 0 ≤ y :=
      (ae_nat_map_cast_binomial n p).mono fun _ ⟨k, hk⟩ ↦ hk ▸ Nat.cast_nonneg k
    have hnd_ge : (n : ℝ) ^ (δ / 2) ≤ (n : ℝ) ^ δ :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hae_sub : ∀ᵐ y ∂Bin(ℝ, n, p),
        y ∈ {y : ℝ | μ₀ ^ (1 / 2 + δ) + (n : ℝ) ^ δ < |y - μ₀|} → (n : ℝ) ^ δ ≤ y := by
      filter_upwards [hae_nn] with y hy0 hy_gt
      have hpow_nn : 0 ≤ μ₀ ^ (1 / 2 + δ) := Real.rpow_nonneg hμ₀_nn _
      rcases le_or_gt μ₀ y with hle | hlt
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hy_gt
        linarith
      · rw [abs_of_neg (sub_neg.mpr hlt)] at hy_gt
        exfalso; linarith [hsmall.trans hnd_ge]
    have hle_markov :
        Bin(ℝ, n, p).real {y : ℝ | μ₀ ^ (1 / 2 + δ) + (n : ℝ) ^ δ < |y - μ₀|} ≤
          Bin(ℝ, n, p).real {y : ℝ | (n : ℝ) ^ δ ≤ y} := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
    refine (hle_markov.trans (measureReal_ge_map_cast_binomial_le n p (by positivity))).trans ?_
    refine (le_max_left _ _).trans' ?_
    calc μ₀ / (n : ℝ) ^ δ
        ≤ (n : ℝ) ^ (δ / 2) / (n : ℝ) ^ δ := div_le_div_of_nonneg_right hsmall (by positivity)
      _ = (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (-δ) := by rw [div_eq_mul_inv, Real.rpow_neg hnpos.le]
      _ = (n : ℝ) ^ (-(δ / 2)) := by rw [← Real.rpow_add hnpos]; ring_nf
  · have hμ₀_pos : 0 < μ₀ := lt_of_le_of_lt (by positivity) hlarge
    have hsub : {y : ℝ | μ₀ ^ (1 / 2 + δ) + (n : ℝ) ^ δ < |y - μ₀|} ⊆
        {y : ℝ | μ₀ ^ (1 / 2 + δ) ≤ |y - μ₀|} := fun y hy ↦ by
      rw [mem_ofPred_eq] at hy ⊢; linarith [Real.rpow_pos_of_pos hnpos δ]
    refine ((measureReal_mono hsub).trans
      (measureReal_abs_sub_ge_chebyshev_binomial n p (Real.rpow_pos_of_pos hμ₀_pos _))).trans ?_
    refine (le_max_right _ _).trans' ?_
    have hnum_le : μ₀ * (1 - (p : ℝ)) ≤ μ₀ :=
      mul_le_of_le_one_right hμ₀_pos.le (sub_le_self 1 p.2.1)
    calc μ₀ * (1 - (p : ℝ)) / (μ₀ ^ (1 / 2 + δ)) ^ 2
        ≤ μ₀ / (μ₀ ^ (1 / 2 + δ)) ^ 2 := div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = μ₀ ^ (1 : ℝ) * (μ₀ ^ ((1 / 2 + δ) * 2))⁻¹ := by
          rw [div_eq_mul_inv, Real.rpow_one, ← Real.rpow_natCast (μ₀ ^ _),
            ← Real.rpow_mul hμ₀_pos.le]; norm_num
      _ = μ₀ ^ (-(2 * δ)) := by
          rw [← Real.rpow_neg hμ₀_pos.le, ← Real.rpow_add hμ₀_pos]
          congr 1; ring
      _ ≤ ((n : ℝ) ^ (δ / 2)) ^ (-(2 * δ)) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hnpos _) hlarge.le (by linarith)
      _ = (n : ℝ) ^ (-(δ ^ 2)) := by
          rw [← Real.rpow_mul hnpos.le]; congr 1; ring

/-- General one-step conditional transition bound for parameterized fibers `T z`: if every
`z ∈ [0, n]` transitions into `T z` with probability at most `B ≥ 0`, then
`P(Y (t + 1) ∈ T (Y t)) ≤ B`. -/
private lemma IsConsensusProcess.measureReal_pair_succ_le {f : ℝ → ℝ} {n : ℕ} {y₀ : ℝ}
    (hy₀ : y₀ ∈ Icc (0 : ℝ) (n : ℝ)) {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ}
    {P : Measure Ω} (hY : IsConsensusProcess f n y₀ Y P) {T : ℝ → Set ℝ}
    (hT : ∀ z, MeasurableSet (T z)) {B : ℝ} (hB : 0 ≤ B)
    (hstep : ∀ z ∈ Icc (0 : ℝ) (n : ℝ), Bin(ℝ, n, clampedUpdateProb f n z).real (T z) ≤ B)
    (t : ℕ) :
    P.real {ω | Y (t + 1) ω ∈ T (Y t ω)} ≤ B := by
  let _ := hY.isProbabilityMeasure
  cases t with
  | zero =>
    have hae : ({ω : Ω | Y 1 ω ∈ T (Y 0 ω)} : Set Ω) =ᵐ[P] Y 1 ⁻¹' T y₀ := by
      filter_upwards [hY.eval_zero_ae] with ω h0
      simp [h0]
    rw [measureReal_congr hae, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hY.hasLaw_eval_one.aemeasurable (hT y₀),
      hY.hasLaw_eval_one.map_eq, ← measureReal_def]
    exact hstep y₀ hy₀
  | succ r =>
    set t₀ : ℕ := r + 1
    have ht₀ : 1 ≤ t₀ := by omega
    have hae_part : ({ω : Ω | Y (t₀ + 1) ω ∈ T (Y t₀ ω)} : Set Ω) =ᵐ[P]
        ⋃ k ∈ Finset.Iic n, (Y t₀ ⁻¹' {(k : ℝ)} ∩ Y (t₀ + 1) ⁻¹' T (k : ℝ)) := by
      filter_upwards [hY.exists_nat_eq_ae ht₀] with ω ⟨k, hk, hEq⟩
      simp only [Finset.mem_Iic, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
      refine ⟨fun hω ↦ ⟨k, hk, hEq, hEq ▸ hω⟩, ?_⟩
      rintro ⟨j, _, hjEq, hjT⟩
      exact hjEq.symm ▸ hjT
    have hdisj : Pairwise fun i j : ℕ ↦
        Disjoint (Y t₀ ⁻¹' {(i : ℝ)} : Set Ω) (Y t₀ ⁻¹' {(j : ℝ)}) :=
      fun i j hij ↦ Set.disjoint_left.2 fun _ h1 h2 ↦
        hij (Nat.cast_injective (h1.symm.trans h2))
    have hnull_k : ∀ k : ℕ, NullMeasurableSet (Y t₀ ⁻¹' {(k : ℝ)}) P := fun k ↦
      (hY.aemeasurable_eval t₀).nullMeasurable (measurableSet_singleton _)
    have hnull_inter : ∀ k : ℕ,
        NullMeasurableSet (Y t₀ ⁻¹' {(k : ℝ)} ∩ Y (t₀ + 1) ⁻¹' T (k : ℝ)) P := fun k ↦
      (hnull_k k).inter ((hY.aemeasurable_eval (t₀ + 1)).nullMeasurable (hT (k : ℝ)))
    rw [measureReal_congr hae_part,
      measureReal_biUnion_finset₀
        (fun i _ j _ hij ↦ ((hdisj hij).mono inter_subset_left inter_subset_left).aedisjoint)
        (fun k _ ↦ hnull_inter k)]
    calc ∑ k ∈ Finset.Iic n, P.real (Y t₀ ⁻¹' {(k : ℝ)} ∩ Y (t₀ + 1) ⁻¹' T (k : ℝ))
        ≤ ∑ k ∈ Finset.Iic n, P.real (Y t₀ ⁻¹' {(k : ℝ)}) * B := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [hY.measureReal_eval_eq_inter_succ ht₀ k (hT (k : ℝ))]
          exact mul_le_mul_of_nonneg_left
            (hstep (k : ℝ) ⟨Nat.cast_nonneg k, Nat.cast_le.mpr (Finset.mem_Iic.mp hk)⟩)
            measureReal_nonneg
      _ = (∑ k ∈ Finset.Iic n, P.real (Y t₀ ⁻¹' {(k : ℝ)})) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * B := by
          refine mul_le_mul_of_nonneg_right ?_ hB
          rw [← measureReal_biUnion_finset₀ (fun i _ j _ hij ↦ (hdisj hij).aedisjoint)
            (fun k _ ↦ hnull_k k)]
          exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      _ = B := one_mul B

private lemma probReal_forall_Iic_ge_one_sub_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (K : ℕ) (E : ℕ → Set Ω)
    (hnull : ∀ t ≤ K, NullMeasurableSet (E t) P) :
    1 - ∑ t ∈ Finset.Iic K, P.real (E t)ᶜ ≤ P.real {ω | ∀ t ≤ K, ω ∈ E t} := by
  have hcompl_eq : ({ω : Ω | ∀ t ≤ K, ω ∈ E t} : Set Ω)ᶜ = ⋃ t ∈ Finset.Iic K, (E t)ᶜ := by
    ext ω; simp
  have hnull_all : NullMeasurableSet {ω : Ω | ∀ t ≤ K, ω ∈ E t} P := by
    rw [← compl_compl {ω : Ω | ∀ t ≤ K, ω ∈ E t}, hcompl_eq]
    exact (Finset.Iic K).nullMeasurableSet_biUnion
      (fun t ht ↦ (hnull t (Finset.mem_Iic.mp ht)).compl) |>.compl
  have hub : P.real (⋃ t ∈ Finset.Iic K, (E t)ᶜ) ≤ ∑ t ∈ Finset.Iic K, P.real (E t)ᶜ := by
    rw [measureReal_def]
    calc (P (⋃ t ∈ Finset.Iic K, (E t)ᶜ)).toReal
        ≤ (∑ t ∈ Finset.Iic K, P (E t)ᶜ).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _).ne
            (measure_biUnion_finset_le _ _)
      _ = ∑ t ∈ Finset.Iic K, P.real (E t)ᶜ :=
          ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _
  have hprob := probReal_compl_eq_one_sub₀ hnull_all
  rw [hcompl_eq] at hprob
  linarith

/-- Quantitative simultaneous binomial step concentration over `0 ≤ t ≤ endingHorizon m n` starting
at any round `t_star : ℕ` (`\label{lem: aux lem 2.5}`, lines 1107–1112). -/
theorem endingStepConc_prob_ge {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) {n : ℕ} (hn : 1 ≤ n) {y₀ : ℝ}
    (hy₀ : y₀ ∈ Icc (0 : ℝ) (n : ℝ)) {δ : ℝ} (hδ : 0 < δ) {Ω : Type*} [MeasurableSpace Ω]
    {Y : ℕ → Ω → ℝ} {P : Measure Ω} (hY : IsConsensusProcess f n y₀ Y P) (t_star : ℕ) :
    1 - ((endingHorizon m n : ℝ) + 1) * max ((n : ℝ) ^ (-(δ / 2))) ((n : ℝ) ^ (-(δ ^ 2))) ≤
      P.real {ω | ∀ t ≤ endingHorizon m n,
        |Y (t_star + t + 1) ω - f (Y (t_star + t) ω / (n : ℝ)) * (n : ℝ)| ≤
          (f (Y (t_star + t) ω / (n : ℝ)) * (n : ℝ)) ^ (1 / 2 + δ) + (n : ℝ) ^ δ} := by
  let _ := hY.isProbabilityMeasure
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let g_mean : ℝ → ℝ := fun z ↦ (n : ℝ) * (clampedUpdateProb f n z : ℝ)
  have hg_meas : Measurable g_mean := by
    have hn0 : n ≠ 0 := by omega
    have hcont : Continuous fun z : ℝ ↦ (clampedUpdateProb f n z : ℝ) := by
      simp only [clampedUpdateProb_def, hn0, ↓reduceIte]
      exact continuous_subtype_val.comp <| continuous_projIcc.comp <|
        hf.continuousOn.comp_continuous (continuous_subtype_val.comp
          (continuous_projIcc.comp (continuous_id.div_const _)))
          fun z ↦ (projIcc (0 : ℝ) 1 zero_le_one (z / (n : ℝ))).2
    exact (continuous_const.mul hcont).measurable
  let E_clamped : ℕ → Set Ω := fun t ↦
    {ω | |Y (t_star + t + 1) ω - g_mean (Y (t_star + t) ω)| ≤
      (g_mean (Y (t_star + t) ω)) ^ (1 / 2 + δ) + (n : ℝ) ^ δ}
  have hE_null : ∀ t ≤ endingHorizon m n, NullMeasurableSet (E_clamped t) P := fun t _ ↦ by
    have hm1 := hY.aemeasurable_eval (t_star + t + 1)
    have hm0 := hY.aemeasurable_eval (t_star + t)
    have hgm := hg_meas.comp_aemeasurable hm0
    have hlhs : AEMeasurable (fun ω ↦ |Y (t_star + t + 1) ω - g_mean (Y (t_star + t) ω)|) P :=
      (hm1.sub hgm).norm
    have hrhs : AEMeasurable
        (fun ω ↦ (g_mean (Y (t_star + t) ω)) ^ (1 / 2 + δ) + (n : ℝ) ^ δ) P :=
      ((continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).measurable.comp_aemeasurable
        hgm).add_const _
    have hset : E_clamped t = (fun ω ↦ |Y (t_star + t + 1) ω - g_mean (Y (t_star + t) ω)| -
        ((g_mean (Y (t_star + t) ω)) ^ (1 / 2 + δ) + (n : ℝ) ^ δ)) ⁻¹' Iic 0 := by
      ext ω; simp [E_clamped]
    rw [hset]
    exact (hlhs.sub hrhs).nullMeasurable measurableSet_Iic
  let B : ℝ := max ((n : ℝ) ^ (-(δ / 2))) ((n : ℝ) ^ (-(δ ^ 2)))
  have hB_nn : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
  let T : ℝ → Set ℝ := fun z ↦
    {y : ℝ | (g_mean z) ^ (1 / 2 + δ) + (n : ℝ) ^ δ < |y - g_mean z|}
  have hT_meas : ∀ z, MeasurableSet (T z) := fun z ↦
    measurableSet_Ioi.preimage ((measurable_id.sub measurable_const).norm)
  have hcompl_le : ∀ t ≤ endingHorizon m n, P.real (E_clamped t)ᶜ ≤ B := fun t _ ↦ by
    have hset : (E_clamped t)ᶜ = {ω | Y (t_star + t + 1) ω ∈ T (Y (t_star + t) ω)} := by
      ext ω; simp [E_clamped, T]
    rw [hset]
    exact hY.measureReal_pair_succ_le hy₀ hT_meas hB_nn
      (fun z _ ↦ binomial_step_conc_compl_le hn (clampedUpdateProb f n z) hδ) (t_star + t)
  have hae_eq : ({ω : Ω | ∀ t ≤ endingHorizon m n, ω ∈ E_clamped t} : Set Ω) =ᵐ[P]
      {ω | ∀ t ≤ endingHorizon m n,
        |Y (t_star + t + 1) ω - f (Y (t_star + t) ω / (n : ℝ)) * (n : ℝ)| ≤
          (f (Y (t_star + t) ω / (n : ℝ)) * (n : ℝ)) ^ (1 / 2 + δ) + (n : ℝ) ^ δ} := by
    have hae_all : ∀ᵐ ω ∂P, ∀ t ∈ (Finset.Iic (endingHorizon m n) : Set ℕ),
        Y (t_star + t) ω ∈ Icc (0 : ℝ) (n : ℝ) :=
      (ae_ball_iff (Finset.Iic (endingHorizon m n)).countable_toSet).mpr
        fun t _ ↦ hY.eval_mem_Icc_ae hy₀ (t_star + t)
    filter_upwards [hae_all] with ω hmem
    simp only [Finset.mem_coe, Finset.mem_Iic] at hmem
    simp only [E_clamped, mem_ofPred_eq]
    refine forall₂_congr fun t ht ↦ ?_
    have hgm_eq : g_mean (Y (t_star + t) ω) = f (Y (t_star + t) ω / (n : ℝ)) * (n : ℝ) := by
      dsimp only [g_mean]
      rw [coe_clampedUpdateProb_of_mem_Icc hf.mapsTo hn (hmem t ht), mul_comm]
    rw [hgm_eq]
  rw [← measureReal_congr hae_eq]
  have hsum_le : ∑ t ∈ Finset.Iic (endingHorizon m n), P.real (E_clamped t)ᶜ ≤
      ((endingHorizon m n : ℝ) + 1) * B := by
    calc ∑ t ∈ Finset.Iic (endingHorizon m n), P.real (E_clamped t)ᶜ
        ≤ ∑ _ ∈ Finset.Iic (endingHorizon m n), B :=
          Finset.sum_le_sum fun t ht ↦ hcompl_le t (Finset.mem_Iic.mp ht)
      _ = ((endingHorizon m n : ℝ) + 1) * B := by simp [Nat.card_Iic]
  exact (sub_le_sub_left hsum_le 1).trans (probReal_forall_Iic_ge_one_sub_sum _ _ hE_null)

/-- Simultaneous binomial step concentration with high probability (`\label{lem: aux lem 2.5}`,
lines 1107–1112), uniform across all `y₀ ∈ [0, n]` and starting rounds `t_star : ℕ`. -/
theorem tendsto_endingStepConc_uniform {f : ℝ → ℝ} {m : ℕ} {β γ δ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) (hδ : 0 < δ) :
    ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ {y₀ : ℝ}, y₀ ∈ Icc (0 : ℝ) (n : ℝ) →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ} {P : Measure Ω},
          IsConsensusProcess f n y₀ Y P → ∀ t_star : ℕ,
            1 - q n ≤ P.real {ω | ∀ t ≤ endingHorizon m n,
              |Y (t_star + t + 1) ω - f (Y (t_star + t) ω / (n : ℝ)) * (n : ℝ)| ≤
                (f (Y (t_star + t) ω / (n : ℝ)) * (n : ℝ)) ^ (1 / 2 + δ) + (n : ℝ) ^ δ} := by
  let q : ℕ → ℝ := fun n ↦
    ((endingHorizon m n : ℝ) + 1) * max ((n : ℝ) ^ (-(δ / 2))) ((n : ℝ) ^ (-(δ ^ 2)))
  refine ⟨q, ?_, fun {n} hn {y₀} hy₀ {Ω} _ {Y P} hY t_star ↦
    endingStepConc_prob_ge hf hn hy₀ hδ hY t_star⟩
  let η : ℝ := min (δ / 2) (δ ^ 2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨C, hC, hhor⟩ := endingHorizon_add_one_le_const_mul_rpow hf.two_le_m (half_pos hη)
  have htend : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-(η / 2))) atTop (𝓝 0) := by
    simpa [mul_zero] using
      ((tendsto_rpow_neg_atTop (half_pos hη)).comp tendsto_natCast_atTop_atTop).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Eventually.of_forall fun n ↦ mul_nonneg (by positivity)
      (le_trans (Real.rpow_nonneg (Nat.cast_nonneg n) _) (le_max_left _ _))) ?_
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn3
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hmax_le : max ((n : ℝ) ^ (-(δ / 2))) ((n : ℝ) ^ (-(δ ^ 2))) ≤ (n : ℝ) ^ (-η) :=
    max_le (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_left _ _)))
      (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_right _ _)))
  calc q n
      ≤ (C * (n : ℝ) ^ (η / 2)) * (n : ℝ) ^ (-η) :=
        mul_le_mul (hhor n hn3) hmax_le
          (le_trans (Real.rpow_nonneg (Nat.cast_nonneg n) _) (le_max_left _ _)) (by positivity)
    _ = C * ((n : ℝ) ^ (η / 2) * (n : ℝ) ^ (-η)) := by ring
    _ = C * (n : ℝ) ^ (-(η / 2)) := by
        rw [← Real.rpow_add hnpos]; congr 2; ring

/-! ### Ending-Phase Trajectory Concentration -/

private lemma le_max_of_sub_rpow_four_sevenths_le {M B : ℝ} (hM : 0 ≤ M) (_ : 0 ≤ B)
    (h : M ≤ B + M ^ (4 / 7 : ℝ)) :
    M ≤ max 16 (2 * B) := by
  rcases le_or_gt M 16 with hle | hgt
  · exact le_max_of_le_left hle
  · refine le_max_of_le_right ?_
    have h16 : (2 : ℝ) ≤ (16 : ℝ) ^ (3 / 7 : ℝ) := by
      have hpow : (2 : ℝ) ^ (7 : ℕ) ≤ ((16 : ℝ) ^ (3 / 7 : ℝ)) ^ (7 : ℕ) := by
        rw [← Real.rpow_natCast ((16 : ℝ) ^ (3 / 7 : ℝ)) 7, ← Real.rpow_mul (by norm_num),
          show (3 / 7 : ℝ) * (7 : ℕ) = (3 : ℝ) by norm_num]
        norm_num
      exact le_of_pow_le_pow_left₀ (by decide : 7 ≠ 0) (by positivity) hpow
    have hM37 : (2 : ℝ) ≤ M ^ (3 / 7 : ℝ) :=
      h16.trans (Real.rpow_le_rpow (by norm_num) hgt.le (by norm_num))
    have hM47_nn : 0 ≤ M ^ (4 / 7 : ℝ) := Real.rpow_nonneg hM _
    have hmul : 2 * M ^ (4 / 7 : ℝ) ≤ M := by
      calc 2 * M ^ (4 / 7 : ℝ)
          ≤ M ^ (3 / 7 : ℝ) * M ^ (4 / 7 : ℝ) := mul_le_mul_of_nonneg_right hM37 hM47_nn
        _ = M ^ ((3 / 7 : ℝ) + (4 / 7 : ℝ)) := (Real.rpow_add (by linarith) _ _).symm
        _ = M := by norm_num
    linarith

private lemma abs_apply_sub_le_of_mem_Icc {f : ℝ → ℝ} {m : ℕ} {β γ c_bar : ℝ}
    (hf : IsMajorityTypeWith f m β γ)
    (hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, deriv f x ≤ c_bar * x ^ (m - 1)) (hc_bar : 0 < c_bar)
    {u v W : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (hW : max u v ≤ W) :
    |f u - f v| ≤ c_bar * W ^ (m - 1) * |u - v| := by
  have hord : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b → b ≤ W →
      |f a - f b| ≤ c_bar * W ^ (m - 1) * |a - b| := fun {a b} ha hb hab hbW ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt
        (hf.continuousOn.mono (Icc_subset_Icc ha.1 hb.2))
        (fun z hz ↦ (hf.differentiableAt ⟨ha.1.trans_lt hz.1, hz.2.trans_le hb.2⟩).hasDerivAt)
      have hba_pos : 0 < b - a := sub_pos.mpr hlt
      have heq : f b - f a = deriv f ξ * (b - a) := ((eq_div_iff hba_pos.ne').mp hmvt).symm
      have hfab_nn : 0 ≤ f b - f a := sub_nonneg.mpr (hf.monotoneOn ha hb hab)
      have hξ_Ioo : ξ ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans_lt hξ.1, hξ.2.trans_le hb.2⟩
      have hd_le : deriv f ξ ≤ c_bar * W ^ (m - 1) :=
        (hderiv ξ hξ_Ioo).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hξ_Ioo.1.le (hξ.2.le.trans hbW) (m - 1)) hc_bar.le)
      rw [abs_sub_comm, abs_of_nonneg hfab_nn, abs_sub_comm, abs_of_pos hba_pos, heq]
      exact mul_le_mul_of_nonneg_right hd_le hba_pos.le
  rcases le_total u v with huv | hvu
  · exact hord hu hv huv ((le_max_right u v).trans hW)
  · rw [abs_sub_comm, abs_sub_comm u v]
    exact hord hv hu hvu ((le_max_left u v).trans hW)

/-- Deterministic trajectory core of `\label{lem: ending phase concentration}` (lines 1164–1263):
on the step-concentration and `n^{1/4}`-drop events,
`|y_t - f^[t](y_0 / n) n| ≤ max (y_t n^{-1/20}) (n^{1/4})` holds for all
`0 ≤ t ≤ endingHorizon m n`. -/
theorem deterministic_endingPhase_bound {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ {n : ℕ}, N₀ ≤ n → ∀ y : ℕ → ℝ,
      (∀ t ≤ endingHorizon m n + 1, y t ∈ Icc (0 : ℝ) (n : ℝ)) →
      (∀ t ≤ endingHorizon m n,
        |y (t + 1) - f (y t / (n : ℝ)) * (n : ℝ)| ≤
          (f (y t / (n : ℝ)) * (n : ℝ)) ^ (4 / 7 : ℝ) + (n : ℝ) ^ (1 / 14 : ℝ)) →
      (∀ t ≤ endingHorizon m n, y t ≤ (n : ℝ) ^ (1 / 4 : ℝ) → y (t + 1) = 0) →
      ∀ t ≤ endingHorizon m n,
        |y t - f^[t] (y 0 / (n : ℝ)) * (n : ℝ)| ≤
          max (y t * (n : ℝ) ^ (-(1 / 20 : ℝ))) ((n : ℝ) ^ (1 / 4 : ℝ)) := by
  obtain ⟨c_l, hc_l, c_u, hc_u, hmon⟩ := hf.exists_monomial_sandwich
  obtain ⟨c_bar, hc_bar, hderiv⟩ := hf.exists_deriv_le_pow
  let lam : ℝ := max 1 (6 * 2 ^ (m - 1) * c_bar / c_l)
  have hlam_ge1 : 1 ≤ lam := le_max_left _ _
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam_ge1
  have hlam_bound : c_bar * 2 ^ (m - 1) / c_l ≤ lam / 6 := by
    have h6 : 6 * 2 ^ (m - 1) * c_bar / c_l ≤ lam := le_max_right _ _
    have hrew : c_bar * 2 ^ (m - 1) / c_l = (6 * 2 ^ (m - 1) * c_bar / c_l) / 6 := by ring
    rw [hrew]; linarith
  -- Bound `lam ^ (endingHorizon m n + 1) ≤ n^{3/140}` for large `n`:
  have hlam_ev : ∀ᶠ n : ℕ in atTop, lam ^ (endingHorizon m n + 1) ≤ (n : ℝ) ^ (3 / 140 : ℝ) := by
    have hm1 : (1 : ℝ) < (m : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) hf.two_le_m
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm1
    let κ : ℝ := 2 * Real.log lam / Real.log (m : ℝ)
    have hκ_nn : 0 ≤ κ :=
      div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg hlam_ge1)) hlogm_pos.le
    obtain ⟨C_lam, hC_lam, hlog_lam⟩ := rpow_log_le_const_mul_rpow hκ_nn
      (α := 1 / 140) (by norm_num)
    filter_upwards [eventually_ge_atTop (3 : ℕ),
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 140)).comp
        tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (lam * C_lam))]
      with n hn3 hn_lam
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn3' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
      have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he3.trans hn3')
    have hfl : (endingHorizon m n : ℝ) ≤ 2 * Real.logb (m : ℝ) (Real.log (n : ℝ)) :=
      Nat.floor_le (mul_nonneg zero_le_two (Real.logb_nonneg hm1 hlog_ge1))
    have hpow_hor : lam ^ (endingHorizon m n) ≤ (Real.log (n : ℝ)) ^ κ := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hlam_pos,
        Real.rpow_def_of_pos (zero_lt_one.trans_le hlog_ge1)]
      refine Real.exp_le_exp.mpr ?_
      calc Real.log lam * (endingHorizon m n : ℝ)
          ≤ Real.log lam * (2 * Real.logb (m : ℝ) (Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hfl (Real.log_nonneg hlam_ge1)
        _ = Real.log (Real.log (n : ℝ)) * κ := by dsimp only [κ, Real.logb]; ring
    calc lam ^ (endingHorizon m n + 1)
        = lam * lam ^ (endingHorizon m n) := pow_succ' lam _
      _ ≤ lam * (C_lam * (n : ℝ) ^ (1 / 140 : ℝ)) :=
          mul_le_mul_of_nonneg_left ((hpow_hor).trans (hlog_lam (n : ℝ) hn3')) hlam_pos.le
      _ = (lam * C_lam) * (n : ℝ) ^ (1 / 140 : ℝ) := by ring
      _ ≤ (n : ℝ) ^ (2 / 140 : ℝ) * (n : ℝ) ^ (1 / 140 : ℝ) :=
          mul_le_mul_of_nonneg_right hn_lam (by positivity)
      _ = (n : ℝ) ^ (3 / 140 : ℝ) := by rw [← Real.rpow_add hnpos]; norm_num
  have hsmall_ev : ∀ᶠ n : ℕ in atTop,
      (3 : ℝ) ^ (4 / 7 : ℝ) * (n : ℝ) ^ (-(1 / 28 : ℝ)) + (n : ℝ) ^ (-(3 / 28 : ℝ)) ≤ 1 / 2 := by
    have ht1 : Tendsto (fun n : ℕ ↦
        (3 : ℝ) ^ (4 / 7 : ℝ) * (n : ℝ) ^ (-(1 / 28 : ℝ)) + (n : ℝ) ^ (-(3 / 28 : ℝ)))
        atTop (𝓝 0) := by
      simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 28)).comp
        tendsto_natCast_atTop_atTop).const_mul ((3 : ℝ) ^ (4 / 7 : ℝ))).add
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 28)).comp
          tendsto_natCast_atTop_atTop)
    exact ( ht1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)) ).mono fun _ h ↦ h.le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <|
    (eventually_ge_atTop (3 : ℕ)).and <|
      hlam_ev.and <|
        hsmall_ev.and <|
          (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
            tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (16 : ℝ))).and <|
            (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 28)).comp
              tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))).and <|
              (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
                tendsto_natCast_atTop_atTop).eventually
                  (eventually_ge_atTop (c_u * 2 ^ m)))
  refine ⟨max N₀ 3, le_max_right _ _, fun {n} hn y hy_mem hstep hdrop ↦ ?_⟩
  obtain ⟨hn3, hlam_n, hsmall_n, hn16, hn528, hncu⟩ := hN₀ n ((le_max_left N₀ 3).trans hn)
  dsimp only [Function.comp_apply] at hn16 hn528 hncu
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
  have h2n14_le : 2 * (n : ℝ) ^ (1 / 14 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    calc 2 * (n : ℝ) ^ (1 / 14 : ℝ)
        ≤ (n : ℝ) ^ (5 / 28 : ℝ) * (n : ℝ) ^ (1 / 14 : ℝ) :=
          mul_le_mul_of_nonneg_right hn528 (by positivity)
      _ = (n : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hnpos]; norm_num
  have htail_bound : ∀ {W : ℝ}, (n : ℝ) ^ (1 / 4 : ℝ) ≤ W →
      (3 * W) ^ (4 / 7 : ℝ) + (n : ℝ) ^ (1 / 14 : ℝ) ≤
        (1 / 2) * W * (n : ℝ) ^ (-(1 / 14 : ℝ)) := fun {W} hW ↦ by
    have hW_pos : 0 < W := lt_of_lt_of_le (by positivity) hW
    have hW37 : W ^ (-(3 / 7 : ℝ)) ≤ (n : ℝ) ^ (-(3 / 28 : ℝ)) := by
      calc W ^ (-(3 / 7 : ℝ))
          ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (-(3 / 7 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hW (by norm_num)
        _ = (n : ℝ) ^ (-(3 / 28 : ℝ)) := by rw [← Real.rpow_mul hnpos.le]; norm_num
    have hW_inv : W ^ (-(1 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      calc W ^ (-(1 : ℝ))
          ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hW (by norm_num)
        _ = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_mul hnpos.le]; norm_num
    have h1 : (3 * W) ^ (4 / 7 : ℝ) ≤
        (3 : ℝ) ^ (4 / 7 : ℝ) * (n : ℝ) ^ (-(1 / 28 : ℝ)) * (W * (n : ℝ) ^ (-(1 / 14 : ℝ))) := by
      calc (3 * W) ^ (4 / 7 : ℝ)
          = (3 : ℝ) ^ (4 / 7 : ℝ) * (W ^ (-(3 / 7 : ℝ)) * W ^ (1 : ℝ)) := by
            rw [Real.mul_rpow zero_le_three hW_pos.le, ← Real.rpow_add hW_pos]; norm_num
        _ ≤ (3 : ℝ) ^ (4 / 7 : ℝ) * ((n : ℝ) ^ (-(3 / 28 : ℝ)) * W) := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hW37 hW_pos.le) (by positivity)
        _ = (3 : ℝ) ^ (4 / 7 : ℝ) *
              ((n : ℝ) ^ (-(1 / 28 : ℝ)) * (n : ℝ) ^ (-(1 / 14 : ℝ))) * W := by
            rw [show (-(3 / 28 : ℝ)) = -(1 / 28 : ℝ) + -(1 / 14 : ℝ) by norm_num,
              Real.rpow_add hnpos]
            ring
        _ = (3 : ℝ) ^ (4 / 7 : ℝ) * (n : ℝ) ^ (-(1 / 28 : ℝ)) *
              (W * (n : ℝ) ^ (-(1 / 14 : ℝ))) := by ring
    have h2 : (n : ℝ) ^ (1 / 14 : ℝ) ≤
        (n : ℝ) ^ (-(3 / 28 : ℝ)) * (W * (n : ℝ) ^ (-(1 / 14 : ℝ))) := by
      calc (n : ℝ) ^ (1 / 14 : ℝ)
          = (W ^ (-(1 : ℝ)) * W ^ (1 : ℝ)) * (n : ℝ) ^ (1 / 14 : ℝ) := by
            rw [← Real.rpow_add hW_pos]; norm_num
        _ ≤ ((n : ℝ) ^ (-(1 / 4 : ℝ)) * W) * (n : ℝ) ^ (1 / 14 : ℝ) := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hW_inv hW_pos.le) (by positivity)
        _ = ((n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 14 : ℝ) * (n : ℝ) ^ (1 / 14 : ℝ)) *
              (W * (n : ℝ) ^ (-(1 / 14 : ℝ))) := by
            have hcancel : (n : ℝ) ^ (1 / 14 : ℝ) * (n : ℝ) ^ (-(1 / 14 : ℝ)) = 1 := by
              rw [← Real.rpow_add hnpos]; norm_num
            calc ((n : ℝ) ^ (-(1 / 4 : ℝ)) * W) * (n : ℝ) ^ (1 / 14 : ℝ)
                = (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 14 : ℝ) * W * 1 := by ring
              _ = (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 14 : ℝ) * W *
                    ((n : ℝ) ^ (1 / 14 : ℝ) * (n : ℝ) ^ (-(1 / 14 : ℝ))) := by rw [hcancel]
              _ = _ := by ring
        _ = (n : ℝ) ^ (-(3 / 28 : ℝ)) * (W * (n : ℝ) ^ (-(1 / 14 : ℝ))) := by
            rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos]; norm_num
    have hsum := add_le_add h1 h2
    have hfac := mul_le_mul_of_nonneg_right hsmall_n
      (by positivity : 0 ≤ W * (n : ℝ) ^ (-(1 / 14 : ℝ)))
    linarith
  -- Inductive two-regime invariant across `0 ≤ t ≤ endingHorizon m n`:
  have hind : ∀ t ≤ endingHorizon m n,
      ((n : ℝ) ^ (1 / 4 : ℝ) < y t →
        |y t - f^[t] (y 0 / (n : ℝ)) * (n : ℝ)| ≤ lam ^ t * y t * (n : ℝ) ^ (-(1 / 14 : ℝ))) ∧
      (y t ≤ (n : ℝ) ^ (1 / 4 : ℝ) →
        |y t - f^[t] (y 0 / (n : ℝ)) * (n : ℝ)| ≤ (n : ℝ) ^ (1 / 4 : ℝ)) := by
    intro t ht
    induction t with
    | zero =>
      have h0 : |y 0 - f^[0] (y 0 / (n : ℝ)) * (n : ℝ)| = 0 := by
        simp [div_mul_cancel₀ _ hnpos.ne']
      rw [h0]
      exact ⟨fun _ ↦ mul_nonneg (mul_nonneg (by positivity) (hy_mem 0 (by omega)).1)
        (by positivity), fun _ ↦ by positivity⟩
    | succ t ih =>
      have ht_le : t ≤ endingHorizon m n := Nat.le_of_succ_le ht
      obtain ⟨ih_gt, ih_le⟩ := ih ht_le
      have hy0_Icc : y 0 / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (hy_mem 0 (by omega)).1 hnpos.le,
          (div_le_one hnpos).mpr (hy_mem 0 (by omega)).2⟩
      have hft_Icc : f^[t] (y 0 / (n : ℝ)) ∈ Icc (0 : ℝ) 1 := hf.mapsTo_iterate t hy0_Icc
      have hyt_Icc : y t / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (hy_mem t (by omega)).1 hnpos.le,
          (div_le_one hnpos).mpr (hy_mem t (by omega)).2⟩
      rcases le_or_gt (y t) ((n : ℝ) ^ (1 / 4 : ℝ)) with hyt_le | hyt_gt
      · -- Low regime `y t ≤ n^{1/4}`: `y (t + 1) = 0` by `hdrop`!
        have hyt1_zero : y (t + 1) = 0 := hdrop t ht_le hyt_le
        have hΔt : |y t - f^[t] (y 0 / (n : ℝ)) * (n : ℝ)| ≤ (n : ℝ) ^ (1 / 4 : ℝ) := ih_le hyt_le
        have hft_le : f^[t] (y 0 / (n : ℝ)) ≤ 2 * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
          have hmul_le : f^[t] (y 0 / (n : ℝ)) * (n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
            linarith [(abs_le.mp hΔt).1]
          calc f^[t] (y 0 / (n : ℝ))
              = (f^[t] (y 0 / (n : ℝ)) * (n : ℝ)) * (n : ℝ) ^ (-(1 : ℝ)) := by
                rw [Real.rpow_neg_one, mul_inv_cancel_right₀ hnpos.ne']
            _ ≤ (2 * (n : ℝ) ^ (1 / 4 : ℝ)) * (n : ℝ) ^ (-(1 : ℝ)) :=
                mul_le_mul_of_nonneg_right hmul_le (by positivity)
            _ = 2 * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 : ℝ))) := by ring
            _ = 2 * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [← Real.rpow_add hnpos]; norm_num
        have hft1_nn : 0 ≤ f^[t + 1] (y 0 / (n : ℝ)) * (n : ℝ) :=
          mul_nonneg (hf.mapsTo_iterate (t + 1) hy0_Icc).1 hnpos.le
        have hΔt1_le : |y (t + 1) - f^[t + 1] (y 0 / (n : ℝ)) * (n : ℝ)| ≤
            (n : ℝ) ^ (1 / 4 : ℝ) := by
          rw [hyt1_zero, zero_sub, abs_neg, abs_of_nonneg hft1_nn, Function.iterate_succ_apply']
          have hpow2 : (f^[t] (y 0 / (n : ℝ))) ^ m ≤ 2 ^ m * ((n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 := by
            calc (f^[t] (y 0 / (n : ℝ))) ^ m
                ≤ (f^[t] (y 0 / (n : ℝ))) ^ 2 :=
                  pow_le_pow_of_le_one hft_Icc.1 hft_Icc.2 hf.two_le_m
              _ ≤ (2 * (n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 := pow_le_pow_left₀ hft_Icc.1 hft_le 2
              _ = 2 ^ 2 * ((n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 := mul_pow _ _ 2
              _ ≤ 2 ^ m * ((n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 :=
                  mul_le_mul_of_nonneg_right
                    (pow_le_pow_right₀ one_le_two hf.two_le_m) (by positivity)
          calc f (f^[t] (y 0 / (n : ℝ))) * (n : ℝ)
              ≤ (c_u * (f^[t] (y 0 / (n : ℝ))) ^ m) * (n : ℝ) :=
                mul_le_mul_of_nonneg_right (hmon _ hft_Icc).2 hnpos.le
            _ ≤ (c_u * (2 ^ m * ((n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2)) * (n : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 hc_u.le) hnpos.le
            _ = (c_u * 2 ^ m) * (((n : ℝ) ^ (-(3 / 4 : ℝ))) ^ (2 : ℝ) * (n : ℝ) ^ (1 : ℝ)) := by
                rw [← Real.rpow_natCast ((n : ℝ) ^ (-(3 / 4 : ℝ))) 2, Nat.cast_ofNat,
                  Real.rpow_one, ← mul_assoc c_u (2 ^ m), mul_assoc (c_u * 2 ^ m)]
            _ = (c_u * 2 ^ m) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
                rw [← Real.rpow_mul hnpos.le, ← Real.rpow_add hnpos]; norm_num
            _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_right hncu (by positivity)
            _ = (n : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hnpos]; norm_num
        exact ⟨fun hgt ↦ absurd (hyt1_zero ▸ hgt)
          (not_lt_of_ge (Real.rpow_nonneg hnpos.le _)), fun _ ↦ hΔt1_le⟩
      · -- High regime `n^{1/4} < y t`:
        set Δt : ℝ := |y t - f^[t] (y 0 / (n : ℝ)) * (n : ℝ)|
        have hΔt : Δt ≤ lam ^ t * y t * (n : ℝ) ^ (-(1 / 14 : ℝ)) := ih_gt hyt_gt
        have hlam_t1 : lam ^ (t + 1) ≤ (n : ℝ) ^ (3 / 140 : ℝ) :=
          (pow_le_pow_right₀ hlam_ge1 (by omega : t + 1 ≤ endingHorizon m n + 1)).trans hlam_n
        have hlam_t : lam ^ t ≤ (n : ℝ) ^ (1 / 14 : ℝ) :=
          ((pow_le_pow_right₀ hlam_ge1 (Nat.le_succ t)).trans hlam_t1).trans
            (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
        have hΔt_le_yt : Δt ≤ y t := by
          have h1 : lam ^ t * (n : ℝ) ^ (-(1 / 14 : ℝ)) ≤ 1 := by
            calc lam ^ t * (n : ℝ) ^ (-(1 / 14 : ℝ))
                ≤ (n : ℝ) ^ (1 / 14 : ℝ) * (n : ℝ) ^ (-(1 / 14 : ℝ)) :=
                  mul_le_mul_of_nonneg_right hlam_t (by positivity)
              _ = 1 := by rw [← Real.rpow_add hnpos]; norm_num
          calc Δt ≤ (lam ^ t * (n : ℝ) ^ (-(1 / 14 : ℝ))) * y t := by linarith
            _ ≤ 1 * y t := mul_le_mul_of_nonneg_right h1 (hy_mem t (by omega)).1
            _ = y t := one_mul _
        have hmax_uv : max (y t / (n : ℝ)) (f^[t] (y 0 / (n : ℝ))) ≤ 2 * (y t / (n : ℝ)) := by
          refine max_le (by linarith [hyt_Icc.1]) ?_
          have hft_le_sum : f^[t] (y 0 / (n : ℝ)) * (n : ℝ) ≤ 2 * y t := by
            linarith [(abs_le.mp (le_rfl : |y t - f^[t] (y 0 / (n : ℝ)) * (n : ℝ)| ≤ Δt)).1,
              hΔt_le_yt]
          rw [mul_div_assoc', le_div_iff₀ hnpos]
          exact hft_le_sum
        have hmvt : |f (y t / (n : ℝ)) - f^[t + 1] (y 0 / (n : ℝ))| * (n : ℝ) ≤
            (lam ^ (t + 1) / 6) * (f (y t / (n : ℝ)) * (n : ℝ)) * (n : ℝ) ^ (-(1 / 14 : ℝ)) := by
          rw [Function.iterate_succ_apply']
          have h1 := abs_apply_sub_le_of_mem_Icc hf hderiv hc_bar hyt_Icc hft_Icc hmax_uv
          have habs_div : |y t / (n : ℝ) - f^[t] (y 0 / (n : ℝ))| * (n : ℝ) = Δt := by
            calc |y t / (n : ℝ) - f^[t] (y 0 / (n : ℝ))| * (n : ℝ)
                = |(y t / (n : ℝ) - f^[t] (y 0 / (n : ℝ))) * (n : ℝ)| := by
                  rw [abs_mul, abs_of_pos hnpos]
              _ = Δt := by rw [sub_mul, div_mul_cancel₀ _ hnpos.ne']
          have hm1 : m - 1 + 1 = m := by have := hf.two_le_m; omega
          have hyt_pow : (y t / (n : ℝ)) ^ (m - 1) * y t =
              ((y t / (n : ℝ)) ^ m * (n : ℝ)) := by
            calc (y t / (n : ℝ)) ^ (m - 1) * y t
                = (y t / (n : ℝ)) ^ (m - 1) * ((y t / (n : ℝ)) * (n : ℝ)) := by
                  rw [div_mul_cancel₀ _ hnpos.ne']
              _ = (y t / (n : ℝ)) ^ (m - 1 + 1) * (n : ℝ) := by rw [pow_succ]; ring
              _ = (y t / (n : ℝ)) ^ m * (n : ℝ) := by rw [hm1]
          have hmon_lo : (y t / (n : ℝ)) ^ m * (n : ℝ) ≤
              (f (y t / (n : ℝ)) * (n : ℝ)) / c_l := by
            rw [le_div_iff₀ hc_l]
            have hfl := mul_le_mul_of_nonneg_right (hmon _ hyt_Icc).1 hnpos.le
            linarith
          have hyt_nn : 0 ≤ y t := (hy_mem t (by omega)).1
          calc |f (y t / (n : ℝ)) - f (f^[t] (y 0 / (n : ℝ)))| * (n : ℝ)
              ≤ (c_bar * (2 * (y t / (n : ℝ))) ^ (m - 1) *
                  |y t / (n : ℝ) - f^[t] (y 0 / (n : ℝ))|) * (n : ℝ) :=
                mul_le_mul_of_nonneg_right h1 hnpos.le
            _ = c_bar * 2 ^ (m - 1) * (y t / (n : ℝ)) ^ (m - 1) *
                  (|y t / (n : ℝ) - f^[t] (y 0 / (n : ℝ))| * (n : ℝ)) := by
                rw [mul_pow]; ring
            _ = c_bar * 2 ^ (m - 1) * (y t / (n : ℝ)) ^ (m - 1) * Δt := by rw [habs_div]
            _ ≤ c_bar * 2 ^ (m - 1) * (y t / (n : ℝ)) ^ (m - 1) *
                  (lam ^ t * y t * (n : ℝ) ^ (-(1 / 14 : ℝ))) :=
                mul_le_mul_of_nonneg_left hΔt (by positivity)
            _ = c_bar * 2 ^ (m - 1) * ((y t / (n : ℝ)) ^ (m - 1) * y t) *
                  (lam ^ t * (n : ℝ) ^ (-(1 / 14 : ℝ))) := by ring
            _ = c_bar * 2 ^ (m - 1) * ((y t / (n : ℝ)) ^ m * (n : ℝ)) *
                  (lam ^ t * (n : ℝ) ^ (-(1 / 14 : ℝ))) := by rw [hyt_pow]
            _ ≤ c_bar * 2 ^ (m - 1) * ((f (y t / (n : ℝ)) * (n : ℝ)) / c_l) *
                  (lam ^ t * (n : ℝ) ^ (-(1 / 14 : ℝ))) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hmon_lo (by positivity)) (by positivity)
            _ = (c_bar * 2 ^ (m - 1) / c_l) *
                  (lam ^ t * (f (y t / (n : ℝ)) * (n : ℝ)) * (n : ℝ) ^ (-(1 / 14 : ℝ))) := by ring
            _ ≤ (lam / 6) *
                  (lam ^ t * (f (y t / (n : ℝ)) * (n : ℝ)) * (n : ℝ) ^ (-(1 / 14 : ℝ))) :=
                mul_le_mul_of_nonneg_right hlam_bound
                  (mul_nonneg (mul_nonneg (by positivity)
                    (mul_nonneg (hf.mapsTo hyt_Icc).1 hnpos.le)) (by positivity))
            _ = (lam ^ (t + 1) / 6) * (f (y t / (n : ℝ)) * (n : ℝ)) *
                  (n : ℝ) ^ (-(1 / 14 : ℝ)) := by rw [pow_succ']; ring
        set M : ℝ := f (y t / (n : ℝ)) * (n : ℝ)
        have hM_nn : 0 ≤ M := mul_nonneg (hf.mapsTo hyt_Icc).1 hnpos.le
        have hstep_t := hstep t ht_le
        have hΔt1_tri : |y (t + 1) - f^[t + 1] (y 0 / (n : ℝ)) * (n : ℝ)| ≤
            M ^ (4 / 7 : ℝ) + (n : ℝ) ^ (1 / 14 : ℝ) +
              (lam ^ (t + 1) / 6) * M * (n : ℝ) ^ (-(1 / 14 : ℝ)) := by
          have htri : |y (t + 1) - f^[t + 1] (y 0 / (n : ℝ)) * (n : ℝ)| ≤
              |y (t + 1) - M| + |f (y t / (n : ℝ)) - f^[t + 1] (y 0 / (n : ℝ))| * (n : ℝ) := by
            have h2 : |M - f^[t + 1] (y 0 / (n : ℝ)) * (n : ℝ)| =
                |f (y t / (n : ℝ)) - f^[t + 1] (y 0 / (n : ℝ))| * (n : ℝ) := by
              dsimp only [M]; rw [← sub_mul, abs_mul, abs_of_pos hnpos]
            linarith [abs_sub_le (y (t + 1)) M (f^[t + 1] (y 0 / (n : ℝ)) * (n : ℝ)), h2]
          linarith
        have hM_bound : M ≤ max 16 (2 * (y (t + 1) + (n : ℝ) ^ (1 / 14 : ℝ))) :=
          le_max_of_sub_rpow_four_sevenths_le hM_nn
            (add_nonneg (hy_mem (t + 1) (by omega)).1 (by positivity))
            (by linarith [(abs_le.mp hstep_t).1])
        constructor
        · intro hyt1_gt
          have hM_le_3 : M ≤ 3 * y (t + 1) :=
            hM_bound.trans (max_le (by linarith [hn16, hyt1_gt]) (by linarith [h2n14_le, hyt1_gt]))
          have h12 := (add_le_add
            (Real.rpow_le_rpow hM_nn hM_le_3 (by norm_num : (0 : ℝ) ≤ 4 / 7))
            le_rfl).trans (htail_bound hyt1_gt.le)
          have hlam1_ge : 1 ≤ lam ^ (t + 1) := one_le_pow₀ hlam_ge1
          have hhalf_le : (1 / 2) * y (t + 1) * (n : ℝ) ^ (-(1 / 14 : ℝ)) ≤
              (lam ^ (t + 1) / 2) * y (t + 1) * (n : ℝ) ^ (-(1 / 14 : ℝ)) := by
            have hyt1_nn : 0 ≤ (1 / 2) * y (t + 1) * (n : ℝ) ^ (-(1 / 14 : ℝ)) :=
              mul_nonneg (mul_nonneg (by norm_num) (hy_mem (t + 1) (by omega)).1) (by positivity)
            calc (1 / 2) * y (t + 1) * (n : ℝ) ^ (-(1 / 14 : ℝ))
                = 1 * ((1 / 2) * y (t + 1) * (n : ℝ) ^ (-(1 / 14 : ℝ))) := (one_mul _).symm
              _ ≤ lam ^ (t + 1) * ((1 / 2) * y (t + 1) * (n : ℝ) ^ (-(1 / 14 : ℝ))) :=
                  mul_le_mul_of_nonneg_right hlam1_ge hyt1_nn
              _ = (lam ^ (t + 1) / 2) * y (t + 1) * (n : ℝ) ^ (-(1 / 14 : ℝ)) := by ring
          have h3_part : (lam ^ (t + 1) / 6) * M * (n : ℝ) ^ (-(1 / 14 : ℝ)) ≤
              (lam ^ (t + 1) / 2) * y (t + 1) * (n : ℝ) ^ (-(1 / 14 : ℝ)) := by
            calc (lam ^ (t + 1) / 6) * M * (n : ℝ) ^ (-(1 / 14 : ℝ))
                ≤ (lam ^ (t + 1) / 6) * (3 * y (t + 1)) * (n : ℝ) ^ (-(1 / 14 : ℝ)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hM_le_3 (by positivity)) (by positivity)
              _ = (lam ^ (t + 1) / 2) * y (t + 1) * (n : ℝ) ^ (-(1 / 14 : ℝ)) := by ring
          linarith
        · intro hyt1_le
          have hM_le_3 : M ≤ 3 * (n : ℝ) ^ (1 / 4 : ℝ) :=
            hM_bound.trans (max_le (by linarith [hn16]) (by linarith [h2n14_le, hyt1_le]))
          have h12 : M ^ (4 / 7 : ℝ) + (n : ℝ) ^ (1 / 14 : ℝ) ≤
              (1 / 2) * (n : ℝ) ^ (1 / 4 : ℝ) := by
            refine ((add_le_add
              (Real.rpow_le_rpow hM_nn hM_le_3 (by norm_num : (0 : ℝ) ≤ 4 / 7))
              le_rfl).trans (htail_bound le_rfl)).trans ?_
            have hn_neg_le : (n : ℝ) ^ (-(1 / 14 : ℝ)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
            calc (1 / 2) * (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 14 : ℝ))
                ≤ (1 / 2) * (n : ℝ) ^ (1 / 4 : ℝ) * 1 :=
                  mul_le_mul_of_nonneg_left hn_neg_le (by positivity)
              _ = (1 / 2) * (n : ℝ) ^ (1 / 4 : ℝ) := mul_one _
          have hlam_prod : lam ^ (t + 1) * (n : ℝ) ^ (-(1 / 14 : ℝ)) ≤ 1 := by
            calc lam ^ (t + 1) * (n : ℝ) ^ (-(1 / 14 : ℝ))
                ≤ (n : ℝ) ^ (3 / 140 : ℝ) * (n : ℝ) ^ (-(1 / 14 : ℝ)) :=
                  mul_le_mul_of_nonneg_right hlam_t1 (by positivity)
              _ = (n : ℝ) ^ (-(1 / 20 : ℝ)) := by rw [← Real.rpow_add hnpos]; norm_num
              _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
          have h3_part : (lam ^ (t + 1) / 6) * M * (n : ℝ) ^ (-(1 / 14 : ℝ)) ≤
              (1 / 2) * (n : ℝ) ^ (1 / 4 : ℝ) := by
            calc (lam ^ (t + 1) / 6) * M * (n : ℝ) ^ (-(1 / 14 : ℝ))
                ≤ (lam ^ (t + 1) / 6) * (3 * (n : ℝ) ^ (1 / 4 : ℝ)) * (n : ℝ) ^ (-(1 / 14 : ℝ)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hM_le_3 (by positivity)) (by positivity)
              _ = (lam ^ (t + 1) * (n : ℝ) ^ (-(1 / 14 : ℝ))) * ((1 / 2) * (n : ℝ) ^ (1 / 4 : ℝ)) :=
                  by ring
              _ ≤ 1 * ((1 / 2) * (n : ℝ) ^ (1 / 4 : ℝ)) :=
                  mul_le_mul_of_nonneg_right hlam_prod (by positivity)
              _ = (1 / 2) * (n : ℝ) ^ (1 / 4 : ℝ) := one_mul _
          linarith
  -- Deduce the final `max (y t * n^{-1/20}) (n^{1/4})` bound for every `t ≤ endingHorizon m n`:
  intro t ht
  obtain ⟨hgt, hle⟩ := hind t ht
  rcases le_or_gt (y t) ((n : ℝ) ^ (1 / 4 : ℝ)) with hyt_le | hyt_gt
  · exact (hle hyt_le).trans (le_max_right _ _)
  · refine (hgt hyt_gt).trans ((le_max_left _ _).trans' ?_)
    have hlam_t : lam ^ t ≤ (n : ℝ) ^ (3 / 140 : ℝ) :=
      (pow_le_pow_right₀ hlam_ge1 (by omega : t ≤ endingHorizon m n + 1)).trans hlam_n
    calc lam ^ t * y t * (n : ℝ) ^ (-(1 / 14 : ℝ))
        = y t * (lam ^ t * (n : ℝ) ^ (-(1 / 14 : ℝ))) := by ring
      _ ≤ y t * ((n : ℝ) ^ (3 / 140 : ℝ) * (n : ℝ) ^ (-(1 / 14 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hlam_t (by positivity)) (hy_mem t (by omega)).1
      _ = y t * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by rw [← Real.rpow_add hnpos]; norm_num

/-- Ending-phase trajectory concentration (`\label{lem: ending phase concentration}`, lines
1015–1021), uniform across all `y₀ ∈ [0, n]` and starting rounds `t_star : ℕ`: with probability
`1 - o(1)`, `|Y_{t^* + t} - f^[t](Y_{t^*} / n) n| ≤ max (Y_{t^* + t} n^{-1/20}) (n^{1/4})` holds
simultaneously for all `0 ≤ t ≤ ⌊2 log_m ln n⌋₊`. -/
theorem endingPhase_concentration_uniform {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) :
    ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ {y₀ : ℝ}, y₀ ∈ Icc (0 : ℝ) (n : ℝ) →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ} {P : Measure Ω},
          IsConsensusProcess f n y₀ Y P → ∀ t_star : ℕ,
            1 - q n ≤ P.real {ω | ∀ t ≤ endingHorizon m n,
              |Y (t_star + t) ω - f^[t] (Y t_star ω / (n : ℝ)) * (n : ℝ)| ≤
                max (Y (t_star + t) ω * (n : ℝ) ^ (-(1 / 20 : ℝ))) ((n : ℝ) ^ (1 / 4 : ℝ))} := by
  obtain ⟨N₀, hN₀_ge3, hdet⟩ := deterministic_endingPhase_bound hf
  obtain ⟨q_step, hq_step, hstep_prob⟩ :=
    tendsto_endingStepConc_uniform hf (δ := 1 / 14) (by norm_num)
  obtain ⟨c_u, hc_u, hdrop_one⟩ := threshold_rpow_quarter_pos_prob_le hf
  let q_drop : ℕ → ℝ := fun n ↦ ((endingHorizon m n : ℝ) + 1) * (c_u * (n : ℝ) ^ (-(1 / 2 : ℝ)))
  have hq_drop_tend : Tendsto q_drop atTop (𝓝 0) := by
    obtain ⟨C, hC, hhor⟩ := endingHorizon_add_one_le_const_mul_rpow hf.two_le_m
      (α := 1 / 4) (by norm_num)
    have htend : Tendsto (fun n : ℕ ↦ C * c_u * (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
      simpa [mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
          tendsto_natCast_atTop_atTop).const_mul (C * c_u)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
      (Eventually.of_forall fun n ↦ by dsimp only [q_drop]; positivity) ?_
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn3
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    calc q_drop n
        ≤ (C * (n : ℝ) ^ (1 / 4 : ℝ)) * (c_u * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right (hhor n hn3) (by positivity)
      _ = C * c_u * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
      _ = C * c_u * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add hnpos]; norm_num
  classical
  let q : ℕ → ℝ := fun n ↦ if n < N₀ then 1 else q_step n + q_drop n
  have hq_tend : Tendsto q atTop (𝓝 0) := by
    have hsum0 : Tendsto (fun n ↦ q_step n + q_drop n) atTop (𝓝 0) := by
      simpa using hq_step.add hq_drop_tend
    refine hsum0.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    simp [q, not_lt.mpr hn]
  refine ⟨q, hq_tend, fun {n} hn {y₀} hy₀ {Ω} _ {Y P} hY t_star ↦ ?_⟩
  let _ := hY.isProbabilityMeasure
  by_cases hn_lt : n < N₀
  · simp [q, hn_lt, measureReal_nonneg]
  · simp only [q, hn_lt, ↓reduceIte]
    have hn_ge : N₀ ≤ n := not_lt.mp hn_lt
    let A_step : Set Ω := {ω | ∀ t ≤ endingHorizon m n,
      |Y (t_star + t + 1) ω - f (Y (t_star + t) ω / (n : ℝ)) * (n : ℝ)| ≤
        (f (Y (t_star + t) ω / (n : ℝ)) * (n : ℝ)) ^ (1 / 2 + (1 / 14 : ℝ)) +
          (n : ℝ) ^ (1 / 14 : ℝ)}
    have hA_step_prob : 1 - q_step n ≤ P.real A_step := hstep_prob hn hy₀ hY t_star
    -- Bound probability of `A_drop`:
    let D_t : ℕ → Set Ω := fun t ↦ {ω | Y (t_star + t) ω ≤ (n : ℝ) ^ (1 / 4 : ℝ) →
      Y (t_star + t + 1) ω ≤ 0}
    have hD_null : ∀ t ≤ endingHorizon m n, NullMeasurableSet (D_t t) P := fun t _ ↦ by
      have hset : D_t t = ({ω | Y (t_star + t) ω ≤ (n : ℝ) ^ (1 / 4 : ℝ)} ∩
          {ω | 0 < Y (t_star + t + 1) ω})ᶜ := by
        ext ω
        simp only [D_t, mem_ofPred_eq, mem_compl_iff, mem_inter_iff, not_and, not_lt]
      rw [hset]
      exact (((hY.aemeasurable_eval (t_star + t)).nullMeasurable measurableSet_Iic).inter
        ((hY.aemeasurable_eval (t_star + t + 1)).nullMeasurable measurableSet_Ioi)).compl
    have hD_compl : ∀ t ≤ endingHorizon m n,
        P.real (D_t t)ᶜ ≤ c_u * (n : ℝ) ^ (-(1 / 2 : ℝ)) := fun t _ ↦ by
      have hset : (D_t t)ᶜ = {ω | Y (t_star + t) ω ≤ (n : ℝ) ^ (1 / 4 : ℝ)} ∩
          {ω | 0 < Y (t_star + t + 1) ω} := by
        ext ω; simp [D_t]
      rw [hset]
      exact hdrop_one hn hy₀ hY (t_star + t)
    let A_drop : Set Ω := {ω | ∀ t ≤ endingHorizon m n, ω ∈ D_t t}
    have hA_drop_null : NullMeasurableSet A_drop P := by
      have hcompl_eq : A_dropᶜ = ⋃ t ∈ Finset.Iic (endingHorizon m n), (D_t t)ᶜ := by
        ext ω; simp [A_drop]
      rw [← compl_compl A_drop, hcompl_eq]
      exact (Finset.Iic (endingHorizon m n)).nullMeasurableSet_biUnion
        (fun t ht ↦ (hD_null t (Finset.mem_Iic.mp ht)).compl) |>.compl
    have hA_drop_prob : 1 - q_drop n ≤ P.real A_drop := by
      have hsum : ∑ t ∈ Finset.Iic (endingHorizon m n), P.real (D_t t)ᶜ ≤ q_drop n := by
        calc ∑ t ∈ Finset.Iic (endingHorizon m n), P.real (D_t t)ᶜ
            ≤ ∑ _ ∈ Finset.Iic (endingHorizon m n), c_u * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
              Finset.sum_le_sum fun t ht ↦ hD_compl t (Finset.mem_Iic.mp ht)
          _ = q_drop n := by simp [q_drop, Nat.card_Iic]
      exact (sub_le_sub_left hsum 1).trans
        (probReal_forall_Iic_ge_one_sub_sum (endingHorizon m n) D_t hD_null)
    -- Almost-sure state-space range `[0, n]` across `0 ≤ t ≤ endingHorizon m n + 1`:
    let A_mem : Set Ω := {ω | ∀ t ≤ endingHorizon m n + 1,
      Y (t_star + t) ω ∈ Icc (0 : ℝ) (n : ℝ)}
    have hae_mem : A_mem =ᵐ[P] Set.univ := by
      have hae_all : ∀ᵐ ω ∂P, ∀ t ∈ (Finset.Iic (endingHorizon m n + 1) : Set ℕ),
          Y (t_star + t) ω ∈ Icc (0 : ℝ) (n : ℝ) :=
        (ae_ball_iff (Finset.Iic (endingHorizon m n + 1)).countable_toSet).mpr
          fun t _ ↦ hY.eval_mem_Icc_ae hy₀ (t_star + t)
      filter_upwards [hae_all] with ω hω
      simp only [Finset.mem_coe, Finset.mem_Iic] at hω
      exact iff_true_intro hω
    -- Intersect `A_step ∩ A_drop ∩ A_mem`:
    have hinter_prob : 1 - (q_step n + q_drop n) ≤ P.real (A_step ∩ (A_drop ∩ A_mem)) := by
      have hAD_eq : (A_drop ∩ A_mem : Set Ω) =ᵐ[P] A_drop := by
        filter_upwards [hae_mem] with ω hω
        simp [show ω ∈ A_mem from hω.mpr (mem_univ ω)]
      have hAD_null : NullMeasurableSet (A_drop ∩ A_mem) P :=
        NullMeasurableSet.congr hA_drop_null hAD_eq.symm
      have hle_sum : P.real A_step ≤
          P.real (A_step ∩ (A_drop ∩ A_mem)) + P.real (A_drop ∩ A_mem)ᶜ := by
        calc P.real A_step
            ≤ P.real ((A_step ∩ (A_drop ∩ A_mem)) ∪ (A_drop ∩ A_mem)ᶜ) :=
              measureReal_mono fun ω hω ↦ by
                by_cases h2 : ω ∈ A_drop ∩ A_mem
                exacts [Or.inl ⟨hω, h2⟩, Or.inr h2]
          _ ≤ P.real (A_step ∩ (A_drop ∩ A_mem)) + P.real (A_drop ∩ A_mem)ᶜ :=
              measureReal_union_le _ _
      have hc_prob := probReal_compl_eq_one_sub₀ hAD_null
      have heq_prob := measureReal_congr hAD_eq
      linarith
    refine hinter_prob.trans (measureReal_mono fun ω ⟨h1, h2, h3⟩ ↦ ?_)
    exact hdet hn_ge (fun t ↦ Y (t_star + t) ω) h3
      (fun t ht ↦ by
        rw [← Nat.add_assoc]
        have h := h1 t ht
        rwa [show (1 / 2 : ℝ) + 1 / 14 = 4 / 7 by norm_num] at h)
      (fun t ht hle ↦ by
        rw [← Nat.add_assoc]
        exact le_antisymm (h2 t ht hle) (h3 (t + 1) (Nat.succ_le_succ ht)).1)

end Papers.arxiv_2605_19131

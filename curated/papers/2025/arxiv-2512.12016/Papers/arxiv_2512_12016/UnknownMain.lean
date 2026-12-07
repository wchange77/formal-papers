module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Kamiar Asgari, Michael
   J. Neely, "Bandit-Based Rate Adaptation for a Single-Server Queue", arXiv:2512.12016 (v2),
   https://arxiv.org/abs/2512.12016. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2512_12016.Defs
public import Papers.arxiv_2512_12016.PhasedDefs
public import Papers.arxiv_2512_12016.UnknownDrift
public import Papers.arxiv_2512_12016.AnalyticLemmas
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Section II Main Queue-Backlog Bounds for Unknown Capacity Slack

Formalizes the unifying finite-horizon queue-sum bound and the parametric finite-horizon and
`limsup` time-average backlog bounds for Algorithm 1–2 from Section II of Mevan Wijewardena,
Kamiar Asgari, and Michael J. Neely, *Bandit-Based Rate Adaptation for a Single-Server Queue*
(`arXiv:2512.12016v2`).

## Source correspondence

* `\label{lemma:unifying_lemma}` (`main.tex:372-378, 540-577`) -> `sum_phasedQueue_unifying_le`
* `\label{thm:main_thm_bef_opt}` Part 1 (`main.tex:310-314, 379-410`) ->
  `phasedQueue_time_avg_le`
* `\label{thm:main_thm_bef_opt}` Part 2 (`main.tex:315-321, 411-421`) ->
  `phasedQueue_limsup_time_avg_le`
-/

public section

namespace Papers.arxiv_2512_12016

open MeasureTheory ProbabilityTheory Finset

/-! ### Integrability, moment, and exponent helpers -/

private lemma int_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    obtain ⟨ht, he⟩ := ih fun i hi ↦ hf i (mem_insert_of_mem hi)
    have ha_i := hf a (by simp)
    exact (funext fun _ ↦ sum_insert ha : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = _) ▸
      ⟨ha_i.add ht, by rw [integral_add ha_i ht, he, sum_insert ha]⟩

lemma integrable_phasedQueue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} (hch : IsIIDQueueChannel P A C)
    (C_param δ : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (phasedQueue C_param δ A C t) P := by
  refine Integrable.of_mem_Icc 0 (t : ℝ)
    (measurable_phasedQueue hch C_param δ t).aemeasurable
    (Filter.Eventually.of_forall fun ω ↦ ⟨phasedQueue_nonneg _ _ _ _ _ _, ?_⟩)
  have hle := queueBacklog_le_sub_one (A := A) (V := phasedRate C_param δ C) (C := C)
    (fun s hs ω' ↦ (hch.arrival_mem_Icc s hs ω').2)
    (fun s _ ω' ↦ phasedRate_nonneg _ _ C s ω') ht ω
  rw [phasedQueue_def]
  linarith

private lemma integrable_sum_phasedQueue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} (hch : IsIIDQueueChannel P A C)
    (C_param δ : ℝ) (I : ℕ) :
    Integrable (fun ω ↦ ∑ t ∈ Icc 1 I, phasedQueue C_param δ A C t ω) P :=
  (int_finset_sum P _ fun _t ht ↦ integrable_phasedQueue hch C_param δ (mem_Icc.mp ht).1).1

private lemma sq_integral_phasedQueue_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} (hch : IsIIDQueueChannel P A C)
    (C_param δ : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    (∫ ω, phasedQueue C_param δ A C t ω ∂P) ^ 2 ≤
      ∫ ω, (phasedQueue C_param δ A C t ω) ^ 2 ∂P := by
  let Q := phasedQueue C_param δ A C t
  have hQm := measurable_phasedQueue hch C_param δ t
  have hQ_mem : MemLp Q (ENNReal.ofReal 2) P := by
    refine MemLp.of_bound hQm.aestronglyMeasurable (t : ℝ) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (phasedQueue_nonneg _ _ _ _ _ _)]
    have hle := queueBacklog_le_sub_one (A := A) (V := phasedRate C_param δ C) (C := C)
      (fun s hs ω' ↦ (hch.arrival_mem_Icc s hs ω').2)
      (fun s _ ω' ↦ phasedRate_nonneg _ _ C s ω') ht ω
    rw [phasedQueue_def]
    linarith
  have h1_mem : MemLp (fun _ : Ω ↦ (1 : ℝ)) (ENNReal.ofReal 2) P := memLp_const 1
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩
  have hhol := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall fun ω ↦ phasedQueue_nonneg _ _ _ _ _ _)
    (Filter.Eventually.of_forall fun _ ↦ zero_le_one) hQ_mem h1_mem
  simp only [mul_one, integral_const, probReal_univ, one_smul, Real.one_rpow,
    show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num] at hhol
  have hhol' : ∫ ω, Q ω ∂P ≤ (∫ ω, Q ω ^ 2 ∂P) ^ ((1 : ℝ) / 2) := by
    have hmul := hhol
    simp only [Real.rpow_two, show ((2 : ℝ)⁻¹ : ℝ) = (1 : ℝ) / 2 by norm_num] at hmul
    exact hmul
  have hnn : 0 ≤ ∫ ω, Q ω ∂P := integral_nonneg fun ω ↦ phasedQueue_nonneg _ _ _ _ _ _
  have hsq := pow_le_pow_left₀ hnn hhol' 2
  rwa [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq

private lemma integral_rpow_le_rpow_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hm : Measurable f) (hnn : ∀ ω, 0 ≤ f ω)
    {B : ℝ} (hb : ∀ ω, f ω ≤ B) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ ω, (f ω) ^ r ∂P ≤ (∫ ω, f ω ∂P) ^ r := by
  let p' : ℝ := 1 / r
  let q' : ℝ := 1 / (1 - r)
  have hpq : p'.HolderConjugate q' :=
    Real.holderConjugate_one_div hr0 (by linarith) (by ring)
  have hf_mem : MemLp (fun ω ↦ (f ω) ^ r) (ENNReal.ofReal p') P := by
    refine MemLp.of_bound (hm.pow_const r).aestronglyMeasurable (B ^ r)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hnn ω) _)]
    exact Real.rpow_le_rpow (hnn ω) (hb ω) hr0.le
  have hg_mem : MemLp (fun _ : Ω ↦ (1 : ℝ)) (ENNReal.ofReal q') P := memLp_const 1
  have hhol := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hnn ω) _)
    (Filter.Eventually.of_forall fun _ ↦ zero_le_one) hf_mem hg_mem
  have hrp : ∀ ω, ((f ω) ^ r) ^ r⁻¹ = f ω := fun ω ↦ by
    rw [← Real.rpow_mul (hnn ω), mul_inv_cancel₀ hr0.ne', Real.rpow_one]
  simp only [mul_one, Real.one_rpow, integral_const, probReal_univ, one_smul, p',
    one_div, inv_inv] at hhol
  simpa [hrp] using hhol

private lemma holder_conj_identities {p q : ℝ} (hq1 : 1 < q) (hpq : 1 / p + 1 / q = 1) :
    1 < p ∧ p / (p - 1) = q ∧ 2 * p / (p - 1) = 2 * q ∧
      (p + 1) / (p - 1) = 2 / (p - 1) + 1 ∧ 2 / (p - 1) = 2 * (q - 1) ∧
      (p + 1) / (2 * p) < 1 := by
  have hq0 : 0 < q := by linarith
  have h1p : 1 / p = 1 - 1 / q := by linarith
  have h1p_pos : 0 < 1 / p := by
    rw [h1p, sub_pos, div_lt_one hq0]; exact hq1
  have hp_pos : 0 < p := one_div_pos.mp h1p_pos
  have hp_gt1 : 1 < p := by
    by_contra hle; push Not at hle
    have hp_inv_ge : 1 ≤ 1 / p := (one_le_div hp_pos).mpr hle
    have hq_inv_pos : 0 < 1 / q := div_pos zero_lt_one hq0
    linarith
  have hp_sub : p - 1 = p / q := by
    have hmul : 1 / p + 1 / q = 1 := hpq
    field_simp at hmul ⊢
    linarith
  have hqp : p * (q - 1) = q := by
    have hmul : 1 / p + 1 / q = 1 := hpq
    field_simp at hmul
    linarith
  refine ⟨hp_gt1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp_sub]; field_simp
  · rw [hp_sub]; field_simp
  · have hp1 : p - 1 ≠ 0 := by linarith
    field_simp
    ring
  · rw [hp_sub]; field_simp; exact hqp.symm
  · rw [div_lt_one (by linarith)]
    linarith

private lemma two_le_of_conj_lt_two {p q : ℝ} (hq1 : 1 < q) (hq2 : q < 2)
    (hpq : 1 / p + 1 / q = 1) : 2 ≤ p := by
  have hq0 : 0 < q := by linarith
  have hp1 := (holder_conj_identities hq1 hpq).1
  have hp_pos : 0 < p := by linarith
  have hp_eq : p = q / (q - 1) := by
    field_simp at hpq
    have hmul : p * (q - 1) = q := by linarith
    exact (eq_div_iff (by linarith : q - 1 ≠ 0)).mpr hmul
  rw [hp_eq, le_div_iff₀ (by linarith)]
  linarith

private lemma phase_double_sum_eq {b I : ℕ} (hb : 1 ≤ b) (hI : phaseTimeSum b + 1 ≤ I)
    (F : ℕ → ℝ) :
    (∑ l ∈ Icc b (slotPhase I), ∑ u ∈ Icc 1 (truncPhaseLen I l), F (phaseTimeSum l + u)) =
      ∑ t ∈ Icc (phaseTimeSum b + 1) I, F t :=
  sum_phases_truncPhaseLen F hb hI

private lemma phase_sigma_sum_eq {b I : ℕ} (F : ℕ → ℕ → ℝ) :
    (∑ l ∈ Icc b (slotPhase I), ∑ u ∈ Icc 1 (truncPhaseLen I l), F l u) =
      ∑ x ∈ (Icc b (slotPhase I)).sigma (fun l ↦ Icc 1 (truncPhaseLen I l)), F x.1 x.2 :=
  (Finset.sum_sigma (Icc b (slotPhase I)) (fun l ↦ Icc 1 (truncPhaseLen I l))
    (fun x ↦ F x.1 x.2)).symm

private lemma truncLen_le_phaseLength (I l : ℕ) : truncPhaseLen I l ≤ phaseLength l := by
  rw [truncPhaseLen_def]
  split_ifs with h
  · subst h
    rcases Nat.eq_zero_or_pos I with rfl | hp
    · simp
    · have := le_phaseTimeSum_slotPhase_succ hp
      rw [phaseTimeSum_succ (slotPhase_pos hp)] at this
      omega
  · exact le_rfl

/-! ### Abstract unifying bound from an intra-phase bonus upper bound -/

lemma sum_phasedQueue_of_bonus_sum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} {ε : ℝ}
    (hch : IsIIDQueueChannel P A C) (hsl : HasCapacitySlack P A C ε)
    {C_param δ γ p q U : ℝ} (hC0 : 0 < C_param) (hC1 : C_param ≤ 1) (hδ : δ < 1 / 2) (hγ : 1 < γ)
    (hq1 : 1 < q) (hq2 : q < 2) (hpq : 1 / p + 1 / q = 1) {I : ℕ}
    (hI_gt : phaseTimeSum (stablePhase C_param δ γ ε) + 1 ≤ I) (hI9 : 9 ≤ I)
    (hU0 : 0 ≤ U)
    (hU : (∑ l ∈ Icc (stablePhase C_param δ γ ε) (slotPhase I),
        (Real.log (phaseLength l : ℝ)) ^ (q / 2) *
          ((phaseMeshSize C_param δ l : ℝ) ^ (q / 2) *
            (phaseLength l : ℝ) ^ (1 - q / 2) / (1 - q / 2))) ≤ U) :
    let b := stablePhase C_param δ γ ε
    (∑ t ∈ Icc 1 I, ∫ ω, phasedQueue C_param δ A C t ω ∂P) ≤
      65 * (2 : ℝ) ^ (2 / (p - 1)) * γ * (I : ℝ) / ((γ - 1) * ε) +
        (2 : ℝ) ^ (2 / (p - 1)) * (phaseTimeSum b : ℝ) ^ 2 +
        (2 : ℝ) ^ (2 / (p - 1)) * γ / ((γ - 1) * ε) *
          posPart ((∫ ω, (phasedQueue C_param δ A C (phaseTimeSum b + 1) ω) ^ 2 ∂P) -
            ∫ ω, (phasedQueue C_param δ A C (I + 1) ω) ^ 2 ∂P) +
        (2 : ℝ) ^ (2 * q) * γ ^ (2 * q) * (7 - 2 * δ) ^ q * U ^ 2 /
          ((γ - 1) ^ (2 * q) * ε ^ (2 * q)) := by
  intro b
  obtain ⟨hp1, hpp1, h2pp1, hp1_div, h2pq, hr_lt1⟩ := holder_conj_identities hq1 hpq
  have hp2 : 2 ≤ p := two_le_of_conj_lt_two hq1 hq2 hpq
  have hb1 := stablePhase_pos C_param δ γ ε
  have hε := ((hasCapacitySlack_iff P A C ε).mp hsl).1
  have hγ1 : 0 < γ - 1 := by linarith
  let Q := phasedQueue C_param δ A C
  let B : Ω → ℝ := fun ω ↦ ∑ l ∈ Icc b (slotPhase I), ∑ u ∈ Icc 1 (truncPhaseLen I l),
    Q (phaseTimeSum l + u) ω * Real.sqrt (Real.log (phaseLength l : ℝ) /
      (max 1 (phasedPullCount C_param δ C l
        (phasedSelectedArm C_param δ C l u ω) (u - 1) ω) : ℝ))
  let S : Ω → ℝ := fun ω ↦ ∑ t ∈ Icc 1 I, Q t ω
  have hS_meas : Measurable S :=
    Finset.measurable_sum _ fun t _ ↦ measurable_phasedQueue hch C_param δ t
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦
    Finset.sum_nonneg fun _ _ ↦ phasedQueue_nonneg _ _ _ _ _ _
  have hS_le : ∀ ω, S ω ≤ (I : ℝ) ^ 2 := fun ω ↦ by
    calc S ω ≤ ∑ t ∈ Icc 1 I, (I : ℝ) := Finset.sum_le_sum fun t ht ↦ by
            have ht1 := (mem_Icc.mp ht).1
            have ht2 := (mem_Icc.mp ht).2
            have hq := queueBacklog_le_sub_one (A := A) (V := phasedRate C_param δ C) (C := C)
              (fun s hs ω' ↦ (hch.arrival_mem_Icc s hs ω').2)
              (fun s _ ω' ↦ phasedRate_nonneg _ _ C s ω') ht1 ω
            rw [← phasedQueue_def] at hq
            have : (t : ℝ) ≤ (I : ℝ) := by exact_mod_cast ht2
            linarith
      _ = (I : ℝ) ^ 2 := by simp [sq]
  have hB_pw : ∀ ω, B ω ≤
      (2 : ℝ) ^ ((p - 1) / (2 * p)) * U ^ (1 / q) * (S ω) ^ ((p + 1) / (2 * p)) := fun ω ↦ by
    let idx := (Icc b (slotPhase I)).sigma (fun l ↦ Icc 1 (truncPhaseLen I l))
    let fidx : (Σ _l : ℕ, ℕ) → ℝ := fun x ↦
      Real.sqrt (Real.log (phaseLength x.1 : ℝ) / (max 1 (phasedPullCount C_param δ C x.1
        (phasedSelectedArm C_param δ C x.1 x.2 ω) (x.2 - 1) ω) : ℝ))
    let gidx : (Σ _l : ℕ, ℕ) → ℝ := fun x ↦ Q (phaseTimeSum x.1 + x.2) ω
    have hpq_qp : q.HolderConjugate p :=
      Real.holderConjugate_iff.mpr ⟨hq1, by simpa [one_div, add_comm] using hpq⟩
    have hhold := Real.inner_le_Lp_mul_Lq idx fidx gidx hpq_qp
    have hB_eq : B ω = ∑ x ∈ idx, fidx x * gidx x := by
      dsimp [B]
      rw [phase_sigma_sum_eq]
      exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    have hf_pow : (∑ x ∈ idx, |fidx x| ^ q) ≤ U := by
      have heq : (∑ x ∈ idx, |fidx x| ^ q) =
          ∑ l ∈ Icc b (slotPhase I), ∑ u ∈ Icc 1 (truncPhaseLen I l),
            (Real.log (phaseLength l : ℝ) / (max 1 (phasedPullCount C_param δ C l
              (phasedSelectedArm C_param δ C l u ω) (u - 1) ω) : ℝ)) ^ (q / 2) := by
        dsimp only [idx]
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        dsimp [fidx]
        rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul (by
          have hl1 : 1 ≤ l := hb1.trans (mem_Icc.mp hl).1
          have hlog : 0 ≤ Real.log (phaseLength l : ℝ) := Real.log_nonneg (by
            exact_mod_cast (by linarith [phaseLength_ge_eight hl1] : 1 ≤ phaseLength l))
          exact div_nonneg hlog (by positivity))]
        congr 1; ring
      rw [heq]
      refine (Finset.sum_le_sum fun l hl ↦ sum_phased_bonus_rpow_le hC0 δ C I
        (hb1.trans (mem_Icc.mp hl).1) hq1 hq2 ω).trans hU
    have hf_rpow : (∑ x ∈ idx, |fidx x| ^ q) ^ (1 / q) ≤ U ^ (1 / q) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hf_pow (by positivity)
    have hg_pow : (∑ x ∈ idx, |gidx x| ^ p) ≤ ∑ t ∈ Icc 1 I, Q t ω ^ p := by
      have heq : (∑ x ∈ idx, |gidx x| ^ p) =
          ∑ l ∈ Icc b (slotPhase I), ∑ u ∈ Icc 1 (truncPhaseLen I l),
            Q (phaseTimeSum l + u) ω ^ p := by
        dsimp only [idx]
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        dsimp [gidx]
        rw [abs_of_nonneg (phasedQueue_nonneg _ _ _ _ _ _)]
      rw [heq, phase_double_sum_eq hb1 hI_gt (fun t ↦ Q t ω ^ p)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (by omega))
        fun _ _ _ ↦ Real.rpow_nonneg (phasedQueue_nonneg _ _ _ _ _ _) _
    have hg_rpow : (∑ x ∈ idx, |gidx x| ^ p) ^ (1 / p) ≤
        (2 : ℝ) ^ ((p - 1) / (2 * p)) * (S ω) ^ ((p + 1) / (2 * p)) := by
      refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hg_pow
        (by positivity)).trans ?_
      exact rpow_sum_rpow_le_of_step_le_one (by omega : 1 ≤ I) hp2
        (fun t _ ↦ phasedQueue_nonneg _ _ _ _ _ _) (phasedQueue_one C_param δ A C ω)
        fun i hi1 hi2 ↦ by
          simpa only [Q, phasedQueue_def, queueBacklog_def, abs_sub_comm] using
            discreteQueueBacklog_step_diff_le_one (A := A)
              (S := fun s ω' ↦ channelService (phasedRate C_param δ C s ω') (C s ω'))
              (fun s hs ω' ↦ hch.arrival_mem_Icc s hs ω')
              (fun s hs ω' ↦ channelService_mem_Icc (by
                have hls := slotPhase_pos hs
                have hlt_s := phaseTimeSum_slotPhase_lt hs
                have hle_s := le_phaseTimeSum_slotPhase_succ hs
                rw [phaseTimeSum_succ hls] at hle_s
                have hu1 : 1 ≤ s - phaseTimeSum (slotPhase s) := Nat.sub_pos_of_lt hlt_s
                have hu2 : s - phaseTimeSum (slotPhase s) ≤ phaseLength (slotPhase s) := by omega
                have hmem := phasedSelectedArm_mem_rateLevels hC0 δ C (slotPhase s) hu1 ω'
                rw [rateLevels_def, mem_Icc] at hmem
                have hr_eq : phasedRate C_param δ C s ω' =
                    (phasedSelectedArm C_param δ C (slotPhase s)
                        (s - phaseTimeSum (slotPhase s)) ω' : ℝ) /
                      (phaseMeshSize C_param δ (slotPhase s) : ℝ) := by
                  conv_lhs =>
                    rw [← Nat.add_sub_cancel' hlt_s.le,
                      phasedRate_phaseTimeSum_add C_param δ C hls hu1 hu2 ω']
                rw [hr_eq]
                exact ⟨by positivity,
                  (div_le_one (Nat.cast_pos.mpr
                    (phaseMeshSize_pos hC0 δ (slotPhase s)))).mpr
                    (by exact_mod_cast hmem.2)⟩) (C s ω'))
              hi1 ω
    have hprod := mul_le_mul hf_rpow hg_rpow (by positivity) (by positivity)
    rw [hB_eq]
    calc ∑ x ∈ idx, fidx x * gidx x ≤ (∑ x ∈ idx, |fidx x| ^ q) ^ (1 / q) *
          (∑ x ∈ idx, |gidx x| ^ p) ^ (1 / p) := hhold
      _ ≤ U ^ (1 / q) * ((2 : ℝ) ^ ((p - 1) / (2 * p)) * (S ω) ^ ((p + 1) / (2 * p))) := hprod
      _ = (2 : ℝ) ^ ((p - 1) / (2 * p)) * U ^ (1 / q) * (S ω) ^ ((p + 1) / (2 * p)) := by ring
  have hB_int : Integrable B P := by
    refine (int_finset_sum P _ fun l hl ↦ (int_finset_sum P _ fun u hu ↦ ?_).1).1
    have hl1 : 1 ≤ l := hb1.trans (mem_Icc.mp hl).1
    have hu1 : 1 ≤ u := (mem_Icc.mp hu).1
    have hlog : 0 ≤ Real.log (phaseLength l : ℝ) := Real.log_nonneg (by
      exact_mod_cast (by linarith [phaseLength_ge_eight hl1] : 1 ≤ phaseLength l))
    refine Integrable.of_mem_Icc 0 ((I : ℝ) * Real.sqrt (Real.log (phaseLength l : ℝ))) ?_ ?_
    · have hArm : Measurable (phasedSelectedArm C_param δ C l u) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hu1
        have heq : phasedSelectedArm C_param δ C l (m + 1) = fun ω ↦
            selectMaxArm (phaseMeshSize C_param δ l)
              (fun j ↦ phasedUCB C_param δ C l j m ω) :=
          funext fun ω ↦ phasedSelectedArm_succ ..
        rw [heq]
        refine measurable_selectMaxArm _ fun j _ ↦ ?_
        obtain ⟨hN, hM⟩ := measurable_phasedPullCount_and_empMean C_param δ l m fun τ hτ ↦
          hch.measurable_capacity _ (by have := (mem_Icc.mp hτ).1; omega)
        have heq_ucb : phasedUCB C_param δ C l j m = fun ω ↦
            phasedEmpMean C_param δ C l j m ω +
              phasedBonus δ l (phasedPullCount C_param δ C l j m ω) :=
          funext fun _ ↦ phasedUCB_def ..
        rw [heq_ucb]
        exact (hM j).add ((measurable_from_nat (f := phasedBonus δ l)).comp (hN j))
      obtain ⟨hN, _⟩ := measurable_phasedPullCount_and_empMean C_param δ l (u - 1) fun τ hτ ↦
        hch.measurable_capacity _ (by have := (mem_Icc.mp hτ).1; omega)
      have hN_sel : Measurable (fun ω ↦ phasedPullCount C_param δ C l
          (phasedSelectedArm C_param δ C l u ω) (u - 1) ω) := by
        have heq : (fun ω ↦ phasedPullCount C_param δ C l
            (phasedSelectedArm C_param δ C l u ω) (u - 1) ω) =
            fun ω ↦ ∑ j ∈ rateLevels C_param δ l,
              if phasedSelectedArm C_param δ C l u ω = j then
                phasedPullCount C_param δ C l j (u - 1) ω else 0 := funext fun ω ↦
          (Finset.sum_ite_eq_of_mem (rateLevels C_param δ l)
            (phasedSelectedArm C_param δ C l u ω)
            (fun j ↦ phasedPullCount C_param δ C l j (u - 1) ω)
            (phasedSelectedArm_mem_rateLevels hC0 δ C l hu1 ω)).symm
        rw [heq]
        exact Finset.measurable_sum _ fun j _ ↦
          Measurable.ite (hArm (measurableSet_singleton j)) (hN j) measurable_const
      exact ((measurable_phasedQueue hch C_param δ (phaseTimeSum l + u)).mul
        ((measurable_from_nat (f := fun n : ℕ ↦
          Real.sqrt (Real.log (phaseLength l : ℝ) / (max 1 n : ℝ)))).comp
          hN_sel)).aemeasurable
    · refine Filter.Eventually.of_forall fun ω ↦ ⟨mul_nonneg (phasedQueue_nonneg _ _ _ _ _ _)
          (Real.sqrt_nonneg _), ?_⟩
      have hlt : phaseTimeSum l + u ≤ I := by
        have := (mem_Icc.mp hu).2
        rw [truncPhaseLen_def] at this
        split_ifs at this with heq
        · subst heq; have := phaseTimeSum_slotPhase_lt (by omega : 1 ≤ I); omega
        · have hle_a := (mem_Icc.mp hl).2
          have ha_lt : l < slotPhase I := Nat.lt_of_le_of_ne hle_a heq
          have : phaseTimeSum (l + 1) ≤ phaseTimeSum (slotPhase I) :=
            phaseTimeSum_mono (by omega) ha_lt
          rw [phaseTimeSum_succ hl1] at this
          have := phaseTimeSum_slotPhase_lt (by omega : 1 ≤ I); omega
      have hq := queueBacklog_le_sub_one (A := A) (V := phasedRate C_param δ C) (C := C)
        (fun s hs ω' ↦ (hch.arrival_mem_Icc s hs ω').2)
        (fun s _ ω' ↦ phasedRate_nonneg _ _ C s ω') (by omega : 1 ≤ phaseTimeSum l + u) ω
      rw [← phasedQueue_def] at hq
      have hqI : Q (phaseTimeSum l + u) ω ≤ (I : ℝ) := by
        have : (phaseTimeSum l + u : ℝ) ≤ (I : ℝ) := by exact_mod_cast hlt
        push_cast at hq
        linarith
      have hrad : Real.sqrt (Real.log (phaseLength l : ℝ) / (max 1 (phasedPullCount C_param δ C l
          (phasedSelectedArm C_param δ C l u ω) (u - 1) ω) : ℝ)) ≤
          Real.sqrt (Real.log (phaseLength l : ℝ)) :=
        Real.sqrt_le_sqrt (div_le_self hlog (by exact_mod_cast Nat.le_max_left 1 _))
      exact mul_le_mul hqI hrad (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  have hSr_int : Integrable (fun ω ↦ (S ω) ^ ((p + 1) / (2 * p))) P :=
    Integrable.of_mem_Icc 0 (((I : ℝ) ^ 2) ^ ((p + 1) / (2 * p)))
      (hS_meas.pow_const _).aemeasurable
      (Filter.Eventually.of_forall fun ω ↦ ⟨Real.rpow_nonneg (hS_nn ω) _,
        Real.rpow_le_rpow (hS_nn ω) (hS_le ω) (by positivity)⟩)
  have hB_exp : (∫ ω, B ω ∂P) ≤ (2 : ℝ) ^ ((p - 1) / (2 * p)) * U ^ (1 / q) *
      (∫ ω, S ω ∂P) ^ ((p + 1) / (2 * p)) := by
    calc ∫ ω, B ω ∂P ≤ ∫ ω, (2 : ℝ) ^ ((p - 1) / (2 * p)) * U ^ (1 / q) *
          (S ω) ^ ((p + 1) / (2 * p)) ∂P :=
          integral_mono hB_int (hSr_int.const_mul _) hB_pw
      _ = (2 : ℝ) ^ ((p - 1) / (2 * p)) * U ^ (1 / q) *
          ∫ ω, (S ω) ^ ((p + 1) / (2 * p)) ∂P := integral_const_mul _ _
      _ ≤ (2 : ℝ) ^ ((p - 1) / (2 * p)) * U ^ (1 / q) *
          (∫ ω, S ω ∂P) ^ ((p + 1) / (2 * p)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact integral_rpow_le_rpow_integral hS_meas hS_nn hS_le (by positivity) hr_lt1
  have hS_int_eq : (∑ t ∈ Icc 1 I, ∫ ω, Q t ω ∂P) = ∫ ω, S ω ∂P :=
    (int_finset_sum P _ fun t ht ↦ integrable_phasedQueue hch C_param δ (mem_Icc.mp ht).1).2.symm
  have hdrift := sum_phasedQueue_le_of_drift hch hsl hC0 hC1 hδ hγ I
  dsimp only at hdrift
  have htsum : (∑ l ∈ Icc b (slotPhase I), (phaseTimeSum (l + 1) : ℝ)) ≤ 4 * (I : ℝ) := by
    have hs1 := sum_phaseTimeSum_succ_le hI9
    have hs2 : ∑ l ∈ Icc b (slotPhase I), phaseTimeSum (l + 1) ≤
        ∑ l ∈ Icc 1 (slotPhase I), phaseTimeSum (l + 1) :=
      Finset.sum_le_sum_of_subset (Icc_subset_Icc_left hb1)
    exact_mod_cast hs2.trans hs1
  have htsum_mul : 8 * γ / ((γ - 1) * ε) *
      (∑ l ∈ Icc b (slotPhase I), (phaseTimeSum (l + 1) : ℝ)) ≤
      32 * γ * (I : ℝ) / ((γ - 1) * ε) := by
    calc 8 * γ / ((γ - 1) * ε) * (∑ l ∈ Icc b (slotPhase I), (phaseTimeSum (l + 1) : ℝ))
        ≤ 8 * γ / ((γ - 1) * ε) * (4 * (I : ℝ)) :=
          mul_le_mul_of_nonneg_left htsum (by positivity)
      _ = 32 * γ * (I : ℝ) / ((γ - 1) * ε) := by ring
  let ES : ℝ := ∫ ω, S ω ∂P
  have hES_nn : 0 ≤ ES := integral_nonneg hS_nn
  let aTerm : ℝ := 65 / 2 * γ * (I : ℝ) / ((γ - 1) * ε) + (phaseTimeSum b : ℝ) ^ 2 / 2 +
    γ / (2 * (γ - 1) * ε) * posPart ((∫ ω, Q (phaseTimeSum b + 1) ω ^ 2 ∂P) -
      ∫ ω, Q (I + 1) ω ^ 2 ∂P)
  let bTerm : ℝ := (2 : ℝ) ^ ((p - 1) / (2 * p)) * γ * Real.sqrt (7 - 2 * δ) * U ^ (1 / q) /
    ((γ - 1) * ε)
  have ha_nn : 0 ≤ aTerm := by
    have := posPart_nonneg ((∫ ω, Q (phaseTimeSum b + 1) ω ^ 2 ∂P) - ∫ ω, Q (I + 1) ω ^ 2 ∂P)
    positivity
  have hb_nn : 0 ≤ bTerm := by positivity
  have hES_ineq : ES ≤ aTerm + bTerm * ES ^ ((p + 1) / (2 * p)) := by
    have hdrift' : ES ≤ γ * (I : ℝ) / (2 * (γ - 1) * ε) + (phaseTimeSum b : ℝ) ^ 2 / 2 +
        γ * Real.sqrt (7 - 2 * δ) / ((γ - 1) * ε) * (∫ ω, B ω ∂P) +
        8 * γ / ((γ - 1) * ε) * (∑ l ∈ Icc b (slotPhase I), (phaseTimeSum (l + 1) : ℝ)) +
        γ / (2 * (γ - 1) * ε) * posPart ((∫ ω, Q (phaseTimeSum b + 1) ω ^ 2 ∂P) -
          ∫ ω, Q (I + 1) ω ^ 2 ∂P) := by
      simpa [ES, hS_int_eq, B, Q] using hdrift
    have hBmul : γ * Real.sqrt (7 - 2 * δ) / ((γ - 1) * ε) * (∫ ω, B ω ∂P) ≤
        bTerm * ES ^ ((p + 1) / (2 * p)) := by
      calc γ * Real.sqrt (7 - 2 * δ) / ((γ - 1) * ε) * (∫ ω, B ω ∂P)
          ≤ γ * Real.sqrt (7 - 2 * δ) / ((γ - 1) * ε) *
              ((2 : ℝ) ^ ((p - 1) / (2 * p)) * U ^ (1 / q) * ES ^ ((p + 1) / (2 * p))) :=
            mul_le_mul_of_nonneg_left hB_exp (by positivity)
        _ = bTerm * ES ^ ((p + 1) / (2 * p)) := by dsimp [bTerm]; ring
    have ha_sum : γ * (I : ℝ) / (2 * (γ - 1) * ε) + 32 * γ * (I : ℝ) / ((γ - 1) * ε) =
        65 / 2 * γ * (I : ℝ) / ((γ - 1) * ε) := by
      have hne1 : (γ - 1) * ε ≠ 0 := (mul_pos hγ1 hε).ne'
      field_simp
      ring
    dsimp only [aTerm]
    linarith
  let dExp : ℝ := 2 * p / (p - 1)
  let X : ℝ := ES ^ ((p - 1) / (2 * p))
  have hd1 : 1 ≤ dExp := by
    dsimp [dExp]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hX_nn : 0 ≤ X := Real.rpow_nonneg hES_nn _
  have hXd : X ^ dExp = ES := by
    dsimp [X, dExp]
    rw [← Real.rpow_mul hES_nn, show (p - 1) / (2 * p) * (2 * p / (p - 1)) = 1 by
      have hp_ne : p ≠ 0 := by linarith
      have hp1_ne : p - 1 ≠ 0 := by linarith
      field_simp, Real.rpow_one]
  have hXd1 : X ^ (dExp - 1) = ES ^ ((p + 1) / (2 * p)) := by
    dsimp [X, dExp]
    rw [← Real.rpow_mul hES_nn]
    congr 1
    have hp_ne : p ≠ 0 := by linarith
    have hp1_ne : p - 1 ≠ 0 := by linarith
    field_simp
    ring
  have habX_pair := rpow_le_of_rpow_le_add_mul ha_nn hb_nn hX_nn hd1 (by rwa [hXd, hXd1])
  have habX : ES ≤ (2 : ℝ) ^ (dExp - 1) * aTerm + (2 : ℝ) ^ (dExp - 1) * bTerm ^ dExp := by
    simpa [hXd] using habX_pair.1.trans habX_pair.2
  have hd_sub : dExp - 1 = (p + 1) / (p - 1) := by
    dsimp [dExp]
    have hp1_ne : p - 1 ≠ 0 := by linarith
    field_simp
    ring
  have h2_eq1 : (2 : ℝ) ^ (dExp - 1) * (65 / 2) = 65 * (2 : ℝ) ^ (2 / (p - 1)) := by
    rw [hd_sub, hp1_div, Real.rpow_add two_pos, Real.rpow_one]
    ring
  have h2_eq2 : (2 : ℝ) ^ (dExp - 1) * (1 / 2) = (2 : ℝ) ^ (2 / (p - 1)) := by
    rw [hd_sub, hp1_div, Real.rpow_add two_pos, Real.rpow_one]
    ring
  have hpow_b : (2 : ℝ) ^ (dExp - 1) * bTerm ^ dExp =
      (2 : ℝ) ^ (2 * q) * γ ^ (2 * q) * (7 - 2 * δ) ^ q * U ^ 2 /
        ((γ - 1) ^ (2 * q) * ε ^ (2 * q)) := by
    have hd_q : dExp = 2 * q := by dsimp [dExp]; exact h2pp1
    rw [hd_q]
    have hb_eq : bTerm = ((2 : ℝ) ^ ((p - 1) / (2 * p)) * U ^ (1 / q)) *
        (γ * Real.sqrt (7 - 2 * δ) / ((γ - 1) * ε)) := by dsimp [bTerm]; ring
    rw [hb_eq, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    have h2p : ((2 : ℝ) ^ ((p - 1) / (2 * p))) ^ (2 * q) = 2 := by
      rw [← Real.rpow_mul zero_le_two, ← h2pp1]
      have : (p - 1) / (2 * p) * (2 * p / (p - 1)) = 1 := by
        have hp_ne : p ≠ 0 := by linarith
        have hp1_ne : p - 1 ≠ 0 := by linarith
        field_simp
      rw [this, Real.rpow_one]
    have hUp : (U ^ (1 / q)) ^ (2 * q) = U ^ 2 := by
      rw [← Real.rpow_mul hU0, show (1 / q) * (2 * q) = 2 by field_simp, Real.rpow_two]
    have hsq7 : (Real.sqrt (7 - 2 * δ)) ^ (2 * q) = (7 - 2 * δ) ^ q := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith),
        show (1 : ℝ) / 2 * (2 * q) = q by ring]
    have h2front : (2 : ℝ) ^ (2 * q - 1) * 2 = (2 : ℝ) ^ (2 * q) := by
      rw [← Real.rpow_add_one two_pos.ne']
      congr 1; ring
    rw [h2p, hUp, hsq7]
    calc (2 : ℝ) ^ (2 * q - 1) * (2 * U ^ 2 * (γ ^ (2 * q) * (7 - 2 * δ) ^ q /
          ((γ - 1) ^ (2 * q) * ε ^ (2 * q))))
        = ((2 : ℝ) ^ (2 * q - 1) * 2) * γ ^ (2 * q) * (7 - 2 * δ) ^ q * U ^ 2 /
            ((γ - 1) ^ (2 * q) * ε ^ (2 * q)) := by ring
      _ = (2 : ℝ) ^ (2 * q) * γ ^ (2 * q) * (7 - 2 * δ) ^ q * U ^ 2 /
            ((γ - 1) ^ (2 * q) * ε ^ (2 * q)) := by rw [h2front]
  have ha_exp : (2 : ℝ) ^ (dExp - 1) * aTerm =
      65 * (2 : ℝ) ^ (2 / (p - 1)) * γ * (I : ℝ) / ((γ - 1) * ε) +
        (2 : ℝ) ^ (2 / (p - 1)) * (phaseTimeSum b : ℝ) ^ 2 +
        (2 : ℝ) ^ (2 / (p - 1)) * γ / ((γ - 1) * ε) *
          posPart ((∫ ω, Q (phaseTimeSum b + 1) ω ^ 2 ∂P) -
            ∫ ω, Q (I + 1) ω ^ 2 ∂P) := by
    dsimp [aTerm]
    rw [mul_add, mul_add]
    have ht1 : (2 : ℝ) ^ (dExp - 1) * (65 / 2 * γ * (I : ℝ) / ((γ - 1) * ε)) =
        ((2 : ℝ) ^ (dExp - 1) * (65 / 2)) * γ * (I : ℝ) / ((γ - 1) * ε) := by ring
    have ht2 : (2 : ℝ) ^ (dExp - 1) * ((phaseTimeSum b : ℝ) ^ 2 / 2) =
        ((2 : ℝ) ^ (dExp - 1) * (1 / 2)) * (phaseTimeSum b : ℝ) ^ 2 := by ring
    have ht3 : (2 : ℝ) ^ (dExp - 1) * (γ / (2 * (γ - 1) * ε) *
          posPart ((∫ ω, Q (phaseTimeSum b + 1) ω ^ 2 ∂P) -
            ∫ ω, Q (I + 1) ω ^ 2 ∂P)) =
        ((2 : ℝ) ^ (dExp - 1) * (1 / 2)) * γ / ((γ - 1) * ε) *
          posPart ((∫ ω, Q (phaseTimeSum b + 1) ω ^ 2 ∂P) -
            ∫ ω, Q (I + 1) ω ^ 2 ∂P) := by
      have hne : (γ - 1) * ε ≠ 0 := (mul_pos hγ1 hε).ne'
      field_simp
    rw [ht1, ht2, ht3, h2_eq1, h2_eq2]
  rw [hS_int_eq]
  change ES ≤ _
  linarith [habX, ha_exp, hpow_b]

/-! ### Unifying bound and Section II parametric bounds -/

/-- Unifying finite-horizon expected queue sum bound over `1, ..., I` for arbitrary `(p, q, γ)`
satisfying `1 < q < 2`, `1/p + 1/q = 1`, and `1 < γ`. -/
theorem sum_phasedQueue_unifying_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} {ε : ℝ}
    (hch : IsIIDQueueChannel P A C) (hsl : HasCapacitySlack P A C ε)
    {C_param δ γ p q : ℝ} (hC0 : 0 < C_param) (hC1 : C_param < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hγ : 1 < γ)
    (hq1 : 1 < q) (hq2 : q < 2) (hpq : 1 / p + 1 / q = 1) (I : ℕ) :
    let b := stablePhase C_param δ γ ε
    (∑ t ∈ Icc 1 I, ∫ ω, phasedQueue C_param δ A C t ω ∂P) ≤
      65 * (2 : ℝ) ^ (2 / (p - 1)) * γ * (I : ℝ) / ((γ - 1) * ε) +
        (2 : ℝ) ^ (2 / (p - 1)) * (phaseTimeSum b : ℝ) ^ 2 +
        (2 : ℝ) ^ (2 / (p - 1)) * γ / ((γ - 1) * ε) *
          posPart ((∫ ω, (phasedQueue C_param δ A C (phaseTimeSum b + 1) ω) ^ 2 ∂P) -
            ∫ ω, (phasedQueue C_param δ A C (I + 1) ω) ^ 2 ∂P) +
        (2 : ℝ) ^ (5 * q / 2 - δ * q + 3) * C_param ^ q * γ ^ (2 * q) * (7 - 2 * δ) ^ q *
            (Real.log (2 * (I : ℝ))) ^ (q + 2) * (I : ℝ) ^ (2 - q / 2 - δ * q) /
          ((γ - 1) ^ (2 * q) * ε ^ (2 * q) * (1 - q / 2) ^ 2) +
        (2 : ℝ) ^ (2 * q + 3) * γ ^ (2 * q) * (7 - 2 * δ) ^ q *
            (Real.log (2 * (I : ℝ))) ^ (q + 2) * (I : ℝ) ^ (2 - q) /
          ((γ - 1) ^ (2 * q) * ε ^ (2 * q) * (1 - q / 2) ^ 2) := by
  intro b
  obtain ⟨hp1, _, _, _, _, _⟩ := holder_conj_identities hq1 hpq
  have hε_pos := ((hasCapacitySlack_iff P A C ε).mp hsl).1
  have hε_le := slack_le_one hch hsl
  have hγ1 : 0 < γ - 1 := by linarith
  have h7 : 0 ≤ 7 - 2 * δ := by linarith
  have h1q : 0 < 1 - q / 2 := by linarith
  have hlog_nn : 0 ≤ Real.log (2 * (I : ℝ)) := by
    rcases Nat.eq_zero_or_pos I with rfl | hp
    · simp
    · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * I))
  have htail_nn : 0 ≤ (2 : ℝ) ^ (5 * q / 2 - δ * q + 3) * C_param ^ q * γ ^ (2 * q) *
        (7 - 2 * δ) ^ q * (Real.log (2 * (I : ℝ))) ^ (q + 2) *
        (I : ℝ) ^ (2 - q / 2 - δ * q) /
        ((γ - 1) ^ (2 * q) * ε ^ (2 * q) * (1 - q / 2) ^ 2) +
      (2 : ℝ) ^ (2 * q + 3) * γ ^ (2 * q) * (7 - 2 * δ) ^ q *
        (Real.log (2 * (I : ℝ))) ^ (q + 2) * (I : ℝ) ^ (2 - q) /
        ((γ - 1) ^ (2 * q) * ε ^ (2 * q) * (1 - q / 2) ^ 2) := by positivity
  have hpos_nn : 0 ≤ (2 : ℝ) ^ (2 / (p - 1)) * γ / ((γ - 1) * ε) *
      posPart ((∫ ω, (phasedQueue C_param δ A C (phaseTimeSum b + 1) ω) ^ 2 ∂P) -
        ∫ ω, (phasedQueue C_param δ A C (I + 1) ω) ^ 2 ∂P) := by
    have := posPart_nonneg ((∫ ω, (phasedQueue C_param δ A C (phaseTimeSum b + 1) ω) ^ 2 ∂P) -
      ∫ ω, (phasedQueue C_param δ A C (I + 1) ω) ^ 2 ∂P)
    positivity
  have h1_nn : 0 ≤ 65 * (2 : ℝ) ^ (2 / (p - 1)) * γ * (I : ℝ) / ((γ - 1) * ε) := by positivity
  have h2_nn : 0 ≤ (2 : ℝ) ^ (2 / (p - 1)) * (phaseTimeSum b : ℝ) ^ 2 := by positivity
  by_cases hIb : I ≤ phaseTimeSum b
  · have hsum_le : (∑ t ∈ Icc 1 I, ∫ ω, phasedQueue C_param δ A C t ω ∂P) ≤
        (phaseTimeSum b : ℝ) ^ 2 := by
      calc (∑ t ∈ Icc 1 I, ∫ ω, phasedQueue C_param δ A C t ω ∂P)
          ≤ ∑ t ∈ Icc 1 I, (I : ℝ) := Finset.sum_le_sum fun t ht ↦ by
              refine (integral_mono (integrable_phasedQueue hch C_param δ (mem_Icc.mp ht).1)
                (integrable_const (I : ℝ)) fun ω ↦ ?_).trans_eq (by simp)
              have hq := queueBacklog_le_sub_one (A := A) (V := phasedRate C_param δ C) (C := C)
                (fun s hs ω' ↦ (hch.arrival_mem_Icc s hs ω').2)
                (fun s _ ω' ↦ phasedRate_nonneg _ _ C s ω') (mem_Icc.mp ht).1 ω
              rw [← phasedQueue_def] at hq
              have : (t : ℝ) ≤ (I : ℝ) := by exact_mod_cast (mem_Icc.mp ht).2
              linarith
        _ = (I : ℝ) ^ 2 := by simp [sq]
        _ ≤ (phaseTimeSum b : ℝ) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hIb) 2
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 / (p - 1)) :=
      Real.one_le_rpow one_le_two (by positivity)
    have h2b : (phaseTimeSum b : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 / (p - 1)) * (phaseTimeSum b : ℝ) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) h2ge1
    linarith
  · push Not at hIb
    by_cases hI8 : I ≤ 8
    · have hI1 : 1 ≤ I := by omega
      have hsum_le : (∑ t ∈ Icc 1 I, ∫ ω, phasedQueue C_param δ A C t ω ∂P) ≤ 7 * (I : ℝ) := by
        calc (∑ t ∈ Icc 1 I, ∫ ω, phasedQueue C_param δ A C t ω ∂P)
            ≤ ∑ _t ∈ Icc 1 I, (7 : ℝ) := Finset.sum_le_sum fun t ht ↦ by
                refine (integral_mono (integrable_phasedQueue hch C_param δ (mem_Icc.mp ht).1)
                  (integrable_const (7 : ℝ)) fun ω ↦ ?_).trans_eq (by simp)
                have hq := queueBacklog_le_sub_one (A := A) (V := phasedRate C_param δ C) (C := C)
                  (fun s hs ω' ↦ (hch.arrival_mem_Icc s hs ω').2)
                  (fun s _ ω' ↦ phasedRate_nonneg _ _ C s ω') (mem_Icc.mp ht).1 ω
                rw [← phasedQueue_def] at hq
                have : (t : ℝ) ≤ 8 := by exact_mod_cast ((mem_Icc.mp ht).2.trans hI8)
                linarith
          _ = 7 * (I : ℝ) := by simp [mul_comm]
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 / (p - 1)) :=
        Real.one_le_rpow one_le_two (by positivity)
      have hgam : 1 ≤ γ / ((γ - 1) * ε) := by
        rw [one_le_div (mul_pos (by linarith) hε_pos)]
        have : γ - 1 < γ := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hε_le (show 0 ≤ γ - 1 by linarith)]
      have h65 : 7 * (I : ℝ) ≤ 65 * (2 : ℝ) ^ (2 / (p - 1)) * γ * (I : ℝ) / ((γ - 1) * ε) := by
        have h1_le : (7 : ℝ) ≤ 65 * (2 : ℝ) ^ (2 / (p - 1)) * (γ / ((γ - 1) * ε)) := by
          nlinarith [mul_le_mul h2ge1 hgam zero_le_one (by positivity)]
        calc 7 * (I : ℝ) ≤ (65 * (2 : ℝ) ^ (2 / (p - 1)) * (γ / ((γ - 1) * ε))) * (I : ℝ) :=
              mul_le_mul_of_nonneg_right h1_le (Nat.cast_nonneg _)
          _ = 65 * (2 : ℝ) ^ (2 / (p - 1)) * γ * (I : ℝ) / ((γ - 1) * ε) := by ring
      linarith
    · push Not at hI8
      have hI9 : 9 ≤ I := by omega
      have hI_gt : phaseTimeSum b + 1 ≤ I := by omega
      let aI := slotPhase I
      let d_a : ℝ := (phaseMeshSize C_param δ aI : ℝ)
      let U : ℝ := 2 * Real.log (2 * (I : ℝ)) * (Real.log (2 * (I : ℝ))) ^ (q / 2) *
        d_a ^ (q / 2) * (2 * (I : ℝ)) ^ (1 - q / 2) / (1 - q / 2)
      have hU0 : 0 ≤ U := by positivity
      have ha_le : (aI : ℝ) ≤ 2 * Real.log (2 * (I : ℝ)) := by
        have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
          rw [one_div, Real.log_inv] at this; linarith
        have h2I : (I : ℝ) ≤ 2 * (I : ℝ) := by linarith
        have hlogI := Real.log_le_log (by exact_mod_cast (by omega : 0 < I)) h2I
        calc (aI : ℝ) ≤ Real.log (I : ℝ) / Real.log 2 := slotPhase_le_log2 hI9
          _ ≤ Real.log (I : ℝ) / (1 / 2) :=
              div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ I)))
                (by norm_num) hlog2
          _ = 2 * Real.log (I : ℝ) := by ring
          _ ≤ 2 * Real.log (2 * (I : ℝ)) := by linarith
      have hT_le : (phaseLength aI : ℝ) ≤ 2 * (I : ℝ) := by
        exact_mod_cast phaseLength_slotPhase_le hI9
      have hU : (∑ l ∈ Icc b aI, (Real.log (phaseLength l : ℝ)) ^ (q / 2) *
          ((phaseMeshSize C_param δ l : ℝ) ^ (q / 2) *
            (phaseLength l : ℝ) ^ (1 - q / 2) / (1 - q / 2))) ≤ U := by
        have hterm : ∀ l ∈ Icc b aI, (Real.log (phaseLength l : ℝ)) ^ (q / 2) *
            ((phaseMeshSize C_param δ l : ℝ) ^ (q / 2) *
              (phaseLength l : ℝ) ^ (1 - q / 2) / (1 - q / 2)) ≤
            (Real.log (2 * (I : ℝ))) ^ (q / 2) * d_a ^ (q / 2) *
              (2 * (I : ℝ)) ^ (1 - q / 2) / (1 - q / 2) := fun l hl ↦ by
          have hla := (mem_Icc.mp hl).2
          have hTl : (phaseLength l : ℝ) ≤ 2 * (I : ℝ) :=
            (by exact_mod_cast phaseLength_mono hla :
              (phaseLength l : ℝ) ≤ phaseLength aI).trans hT_le
          have hl1 : 1 ≤ l := (stablePhase_pos C_param δ γ ε).trans (mem_Icc.mp hl).1
          have hTl_pos : (0 : ℝ) < phaseLength l := Nat.cast_pos.mpr (phaseLength_pos l)
          have hTl_ge1 : (1 : ℝ) ≤ phaseLength l := by exact_mod_cast phaseLength_pos l
          have hdl : (phaseMeshSize C_param δ l : ℝ) ≤ d_a := by
            dsimp [d_a]
            exact_mod_cast phaseMeshSize_mono hC0.le hδ1.le hla
          have hlog_le : Real.log (phaseLength l : ℝ) ≤ Real.log (2 * (I : ℝ)) :=
            Real.log_le_log hTl_pos hTl
          have hp1 : (Real.log (phaseLength l : ℝ)) ^ (q / 2) ≤
              (Real.log (2 * (I : ℝ))) ^ (q / 2) :=
            Real.rpow_le_rpow (Real.log_nonneg hTl_ge1) hlog_le (by positivity)
          have hp2 : (phaseMeshSize C_param δ l : ℝ) ^ (q / 2) ≤ d_a ^ (q / 2) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hdl (by positivity)
          have hp3 : (phaseLength l : ℝ) ^ (1 - q / 2) ≤ (2 * (I : ℝ)) ^ (1 - q / 2) :=
            Real.rpow_le_rpow hTl_pos.le hTl h1q.le
          have hmul := mul_le_mul (mul_le_mul hp1 hp2 (by positivity) (by positivity))
            hp3 (by positivity) (by positivity)
          calc (Real.log (phaseLength l : ℝ)) ^ (q / 2) *
                ((phaseMeshSize C_param δ l : ℝ) ^ (q / 2) *
                  (phaseLength l : ℝ) ^ (1 - q / 2) / (1 - q / 2))
              = (Real.log (phaseLength l : ℝ)) ^ (q / 2) *
                  (phaseMeshSize C_param δ l : ℝ) ^ (q / 2) *
                  (phaseLength l : ℝ) ^ (1 - q / 2) / (1 - q / 2) := by ring
            _ ≤ (Real.log (2 * (I : ℝ))) ^ (q / 2) * d_a ^ (q / 2) *
                  (2 * (I : ℝ)) ^ (1 - q / 2) / (1 - q / 2) :=
                div_le_div_of_nonneg_right hmul h1q.le
        refine (Finset.sum_le_sum hterm).trans ?_
        simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have hcard : ((aI + 1 - b : ℕ) : ℝ) ≤ (aI : ℝ) := by
          have := stablePhase_pos C_param δ γ ε
          rcases le_or_gt b aI with hba | hba
          · exact_mod_cast (by omega : aI + 1 - b ≤ aI)
          · rw [show aI + 1 - b = 0 by omega]; simp
        calc ((aI + 1 - b : ℕ) : ℝ) * ((Real.log (2 * (I : ℝ))) ^ (q / 2) * d_a ^ (q / 2) *
              (2 * (I : ℝ)) ^ (1 - q / 2) / (1 - q / 2))
            ≤ (2 * Real.log (2 * (I : ℝ))) * ((Real.log (2 * (I : ℝ))) ^ (q / 2) * d_a ^ (q / 2) *
                (2 * (I : ℝ)) ^ (1 - q / 2) / (1 - q / 2)) :=
              mul_le_mul_of_nonneg_right (hcard.trans ha_le) (by positivity)
          _ = U := by dsimp [U]; ring
      have hbase := sum_phasedQueue_of_bonus_sum_le hch hsl hC0 hC1.le hδ1 hγ hq1 hq2 hpq
        hI_gt hI9 hU0 hU
      have hd_bound :
          d_a ≤ (2 : ℝ) ^ ((1 : ℝ) / 2 - δ) * C_param * (I : ℝ) ^ ((1 : ℝ) / 2 - δ) + 1 := by
        dsimp [d_a]
        rw [phaseMeshSize_def]
        have hT_pos : (0 : ℝ) < phaseLength aI := Nat.cast_pos.mpr (phaseLength_pos aI)
        have hceil : (Nat.ceil (C_param * (phaseLength aI : ℝ) ^ ((1 : ℝ) / 2 - δ)) : ℝ) <
            C_param * (phaseLength aI : ℝ) ^ ((1 : ℝ) / 2 - δ) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hTp : (phaseLength aI : ℝ) ^ ((1 : ℝ) / 2 - δ) ≤
            (2 * (I : ℝ)) ^ ((1 : ℝ) / 2 - δ) :=
          Real.rpow_le_rpow hT_pos.le hT_le (by linarith)
        rw [Real.mul_rpow zero_le_two (Nat.cast_nonneg I)] at hTp
        nlinarith [hceil, hTp]
      have hd_q : d_a ^ q ≤ (2 : ℝ) ^ (3 * q / 2 - δ * q - 1) * C_param ^ q *
            (I : ℝ) ^ (q / 2 - δ * q) + (2 : ℝ) ^ (q - 1) := by
        have hq_nn := add_rpow_le_two_rpow_mul (u := (2 : ℝ) ^ ((1 : ℝ) / 2 - δ) * C_param *
          (I : ℝ) ^ ((1 : ℝ) / 2 - δ)) (v := 1) (d := q) (by positivity) zero_le_one hq1.le
        have hda_nn : 0 ≤ d_a := by dsimp [d_a]; positivity
        have hd_p := Real.rpow_le_rpow hda_nn hd_bound (zero_le_one.trans hq1.le)
        refine hd_p.trans (hq_nn.trans_eq ?_)
        rw [Real.one_rpow, mul_add, mul_one,
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) hC0.le,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_mul (Nat.cast_nonneg I)]
        have h2e : (2 : ℝ) ^ (q - 1) * (2 : ℝ) ^ (((1 : ℝ) / 2 - δ) * q) =
            (2 : ℝ) ^ (3 * q / 2 - δ * q - 1) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
        have hIe : ((I : ℝ) ^ (((1 : ℝ) / 2 - δ) * q)) = (I : ℝ) ^ (q / 2 - δ * q) := by
          congr 1; ring
        rw [hIe]
        calc (2 : ℝ) ^ (q - 1) * ((2 : ℝ) ^ (((1 : ℝ) / 2 - δ) * q) * C_param ^ q *
              (I : ℝ) ^ (q / 2 - δ * q)) + (2 : ℝ) ^ (q - 1)
            = ((2 : ℝ) ^ (q - 1) * (2 : ℝ) ^ (((1 : ℝ) / 2 - δ) * q)) * C_param ^ q *
                (I : ℝ) ^ (q / 2 - δ * q) + (2 : ℝ) ^ (q - 1) := by ring
          _ = (2 : ℝ) ^ (3 * q / 2 - δ * q - 1) * C_param ^ q *
                (I : ℝ) ^ (q / 2 - δ * q) + (2 : ℝ) ^ (q - 1) := by rw [h2e]
      have hU2 : (2 : ℝ) ^ (2 * q) * γ ^ (2 * q) * (7 - 2 * δ) ^ q * U ^ 2 /
            ((γ - 1) ^ (2 * q) * ε ^ (2 * q)) ≤
          (2 : ℝ) ^ (5 * q / 2 - δ * q + 3) * C_param ^ q * γ ^ (2 * q) * (7 - 2 * δ) ^ q *
              (Real.log (2 * (I : ℝ))) ^ (q + 2) * (I : ℝ) ^ (2 - q / 2 - δ * q) /
            ((γ - 1) ^ (2 * q) * ε ^ (2 * q) * (1 - q / 2) ^ 2) +
          (2 : ℝ) ^ (2 * q + 3) * γ ^ (2 * q) * (7 - 2 * δ) ^ q *
              (Real.log (2 * (I : ℝ))) ^ (q + 2) * (I : ℝ) ^ (2 - q) /
            ((γ - 1) ^ (2 * q) * ε ^ (2 * q) * (1 - q / 2) ^ 2) := by
        have hI_pos : (0 : ℝ) < I := by exact_mod_cast (by omega : 0 < I)
        have h2I_pos : (0 : ℝ) < 2 * (I : ℝ) := by positivity
        have hlog2I_pos : 0 < Real.log (2 * (I : ℝ)) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * I))
        have hU_sq : U ^ 2 = (4 * (Real.log (2 * (I : ℝ))) ^ (q + 2) * d_a ^ q *
            (2 * (I : ℝ)) ^ (2 - q)) / (1 - q / 2) ^ 2 := by
          dsimp [U]
          rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow]
          have hL1 : (Real.log (2 * (I : ℝ))) ^ (2 : ℕ) *
              ((Real.log (2 * (I : ℝ))) ^ (q / 2)) ^ (2 : ℕ) =
              (Real.log (2 * (I : ℝ))) ^ (q + 2) := by
            rw [← Real.rpow_natCast (Real.log (2 * (I : ℝ))) 2,
              ← Real.rpow_natCast ((Real.log (2 * (I : ℝ))) ^ (q / 2)) 2,
              ← Real.rpow_mul hlog_nn, ← Real.rpow_add hlog2I_pos]
            congr 1; ring
          have hd2 : (d_a ^ (q / 2)) ^ (2 : ℕ) = d_a ^ q := by
            rw [← Real.rpow_natCast (d_a ^ (q / 2)) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
            congr 1; ring
          have hI2 : ((2 * (I : ℝ)) ^ (1 - q / 2)) ^ (2 : ℕ) = (2 * (I : ℝ)) ^ (2 - q) := by
            rw [← Real.rpow_natCast ((2 * (I : ℝ)) ^ (1 - q / 2)) 2,
              ← Real.rpow_mul h2I_pos.le]
            congr 1; ring
          rw [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num, hd2, hI2]
          calc 4 * (Real.log (2 * (I : ℝ))) ^ (2 : ℕ) *
                ((Real.log (2 * (I : ℝ))) ^ (q / 2)) ^ (2 : ℕ) * d_a ^ q *
                (2 * (I : ℝ)) ^ (2 - q) / (1 - q / 2) ^ 2
              = 4 * ((Real.log (2 * (I : ℝ))) ^ (2 : ℕ) *
                  ((Real.log (2 * (I : ℝ))) ^ (q / 2)) ^ (2 : ℕ)) * d_a ^ q *
                  (2 * (I : ℝ)) ^ (2 - q) / (1 - q / 2) ^ 2 := by ring
            _ = 4 * (Real.log (2 * (I : ℝ))) ^ (q + 2) * d_a ^ q *
                  (2 * (I : ℝ)) ^ (2 - q) / (1 - q / 2) ^ 2 := by rw [hL1]
        have h2I_split : (2 * (I : ℝ)) ^ (2 - q) = (2 : ℝ) ^ (2 - q) * (I : ℝ) ^ (2 - q) :=
          Real.mul_rpow zero_le_two hI_pos.le
        have hU_sq' : U ^ 2 ≤ (4 * (2 : ℝ) ^ (2 - q) * (Real.log (2 * (I : ℝ))) ^ (q + 2) *
            ((2 : ℝ) ^ (3 * q / 2 - δ * q - 1) * C_param ^ q * (I : ℝ) ^ (q / 2 - δ * q) +
              (2 : ℝ) ^ (q - 1)) * (I : ℝ) ^ (2 - q)) / (1 - q / 2) ^ 2 := by
          rw [hU_sq, h2I_split]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have := mul_le_mul_of_nonneg_left hd_q
            (show 0 ≤ 4 * (Real.log (2 * (I : ℝ))) ^ (q + 2) * (2 : ℝ) ^ (2 - q) *
              (I : ℝ) ^ (2 - q) by positivity)
          linarith
        have hmul_eq : (2 : ℝ) ^ (2 * q) * γ ^ (2 * q) * (7 - 2 * δ) ^ q *
            ((4 * (2 : ℝ) ^ (2 - q) * (Real.log (2 * (I : ℝ))) ^ (q + 2) *
              ((2 : ℝ) ^ (3 * q / 2 - δ * q - 1) * C_param ^ q * (I : ℝ) ^ (q / 2 - δ * q) +
                (2 : ℝ) ^ (q - 1)) * (I : ℝ) ^ (2 - q)) / (1 - q / 2) ^ 2) /
            ((γ - 1) ^ (2 * q) * ε ^ (2 * q)) =
            (2 : ℝ) ^ (5 * q / 2 - δ * q + 3) * C_param ^ q * γ ^ (2 * q) * (7 - 2 * δ) ^ q *
              (Real.log (2 * (I : ℝ))) ^ (q + 2) * (I : ℝ) ^ (2 - q / 2 - δ * q) /
              ((γ - 1) ^ (2 * q) * ε ^ (2 * q) * (1 - q / 2) ^ 2) +
            (2 : ℝ) ^ (2 * q + 3) * γ ^ (2 * q) * (7 - 2 * δ) ^ q *
              (Real.log (2 * (I : ℝ))) ^ (q + 2) * (I : ℝ) ^ (2 - q) /
              ((γ - 1) ^ (2 * q) * ε ^ (2 * q) * (1 - q / 2) ^ 2) := by
          have h2a : (2 : ℝ) ^ (2 * q) * 4 * (2 : ℝ) ^ (2 - q) *
              (2 : ℝ) ^ (3 * q / 2 - δ * q - 1) = (2 : ℝ) ^ (5 * q / 2 - δ * q + 3) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos,
              ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
            congr 1; ring
          have h2b : (2 : ℝ) ^ (2 * q) * 4 * (2 : ℝ) ^ (2 - q) * (2 : ℝ) ^ (q - 1) =
              (2 : ℝ) ^ (2 * q + 3) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos,
              ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
            congr 1; ring
          have hIa : (I : ℝ) ^ (q / 2 - δ * q) * (I : ℝ) ^ (2 - q) =
              (I : ℝ) ^ (2 - q / 2 - δ * q) := by
            rw [← Real.rpow_add hI_pos]; congr 1; ring
          have hsplit_num : ∀ a1 a2 c1 c2 d : ℝ,
              a1 * (a2 * (c1 + c2) * d / (1 - q / 2) ^ 2) / ((γ - 1) ^ (2 * q) * ε ^ (2 * q)) =
                (a1 * a2 * d * c1) / ((γ - 1) ^ (2 * q) * ε ^ (2 * q) * (1 - q / 2) ^ 2) +
                (a1 * a2 * d * c2) / ((γ - 1) ^ (2 * q) * ε ^ (2 * q) * (1 - q / 2) ^ 2) := by
            intro a1 a2 c1 c2 d
            have hne1 : (1 - q / 2) ^ 2 ≠ 0 := by positivity
            have hne2 : (γ - 1) ^ (2 * q) * ε ^ (2 * q) ≠ 0 := by positivity
            field_simp
          rw [hsplit_num]
          congr 1
          · calc _ = ((2 : ℝ) ^ (2 * q) * 4 * (2 : ℝ) ^ (2 - q) *
                  (2 : ℝ) ^ (3 * q / 2 - δ * q - 1)) * C_param ^ q * γ ^ (2 * q) *
                  (7 - 2 * δ) ^ q * (Real.log (2 * (I : ℝ))) ^ (q + 2) *
                  ((I : ℝ) ^ (q / 2 - δ * q) * (I : ℝ) ^ (2 - q)) /
                  ((γ - 1) ^ (2 * q) * ε ^ (2 * q) * (1 - q / 2) ^ 2) := by ring
              _ = _ := by rw [h2a, hIa]
          · calc _ = ((2 : ℝ) ^ (2 * q) * 4 * (2 : ℝ) ^ (2 - q) * (2 : ℝ) ^ (q - 1)) *
                  γ ^ (2 * q) * (7 - 2 * δ) ^ q * (Real.log (2 * (I : ℝ))) ^ (q + 2) *
                  (I : ℝ) ^ (2 - q) /
                  ((γ - 1) ^ (2 * q) * ε ^ (2 * q) * (1 - q / 2) ^ 2) := by ring
              _ = _ := by rw [h2b]
        calc (2 : ℝ) ^ (2 * q) * γ ^ (2 * q) * (7 - 2 * δ) ^ q * U ^ 2 /
              ((γ - 1) ^ (2 * q) * ε ^ (2 * q))
            ≤ (2 : ℝ) ^ (2 * q) * γ ^ (2 * q) * (7 - 2 * δ) ^ q *
                ((4 * (2 : ℝ) ^ (2 - q) * (Real.log (2 * (I : ℝ))) ^ (q + 2) *
                  ((2 : ℝ) ^ (3 * q / 2 - δ * q - 1) * C_param ^ q * (I : ℝ) ^ (q / 2 - δ * q) +
                    (2 : ℝ) ^ (q - 1)) * (I : ℝ) ^ (2 - q)) / (1 - q / 2) ^ 2) /
                ((γ - 1) ^ (2 * q) * ε ^ (2 * q)) := by
              refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hU_sq' (by positivity))
                (by positivity)
          _ = _ := hmul_eq
      dsimp only at hbase
      linarith [hbase, hU2]

lemma phasedQueue_time_avg_of_unifying {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} {ε : ℝ}
    (hch : IsIIDQueueChannel P A C) (hsl : HasCapacitySlack P A C ε)
    {C_param δ γ p q : ℝ} (hC0 : 0 < C_param) (hδ1 : δ < 1 / 2) (hγ : 1 < γ)
    (hq1 : 1 < q) (hpq : 1 / p + 1 / q = 1) {H : ℕ} (hH : 1 ≤ H)
    (A_c : ℝ) (hAc_nn : 0 ≤ A_c) (R : ℕ → ℝ) (hR_nn : ∀ I, 0 ≤ R I)
    (hR_mono : ∀ ⦃I₁ I₂ : ℕ⦄, 1 ≤ I₁ → I₁ ≤ I₂ → R I₁ ≤ R I₂)
    (hUnif : ∀ I : ℕ, 1 ≤ I →
      let b := stablePhase C_param δ γ ε
      (∑ t ∈ Icc 1 I, ∫ ω, phasedQueue C_param δ A C t ω ∂P) ≤
        A_c * (I : ℝ) + (2 : ℝ) ^ (2 / (p - 1)) * (phaseTimeSum b : ℝ) ^ 2 +
          (2 : ℝ) ^ (2 / (p - 1)) * γ / ((γ - 1) * ε) *
            posPart ((∫ ω, (phasedQueue C_param δ A C (phaseTimeSum b + 1) ω) ^ 2 ∂P) -
              ∫ ω, (phasedQueue C_param δ A C (I + 1) ω) ^ 2 ∂P) +
          R I) :
    (∑ t ∈ Icc 1 H, ∫ ω, phasedQueue C_param δ A C t ω ∂P) / (H : ℝ) ≤
      A_c +
        ((2 : ℝ) ^ ((p + 1) / (p - 1)) + 2) * γ ^ (2 / (1 - 2 * δ)) /
          (ε ^ (2 / (1 - 2 * δ)) * C_param ^ (2 / (1 - 2 * δ))) +
        1 + R H / (H : ℝ) := by
  obtain ⟨hp1, _, _, hp1_div, _, _⟩ := holder_conj_identities hq1 hpq
  have hε_pos := ((hasCapacitySlack_iff P A C ε).mp hsl).1
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  let b := stablePhase C_param δ γ ε
  let Q := phasedQueue C_param δ A C
  have hTb : (phaseTimeSum b : ℝ) < 2 * (γ / (ε * C_param)) ^ (2 / (1 - 2 * δ)) :=
    phaseTimeSum_stablePhase_lt hC0 hδ1 (by linarith) hε_pos
  have hTb_pow : (γ / (ε * C_param)) ^ (2 / (1 - 2 * δ)) =
      γ ^ (2 / (1 - 2 * δ)) / (ε ^ (2 / (1 - 2 * δ)) * C_param ^ (2 / (1 - 2 * δ))) := by
    rw [Real.div_rpow (by linarith) (by positivity), Real.mul_rpow hε_pos.le hC0.le]
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 / (p - 1)) := Real.one_le_rpow one_le_two (by positivity)
  have h2pow_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ ((p + 1) / (p - 1)) + 2 := by
    rw [hp1_div, Real.rpow_add two_pos, Real.rpow_one]; linarith
  by_cases hH_le : H ≤ phaseTimeSum b
  · have hsum_le : (∑ t ∈ Icc 1 H, ∫ ω, Q t ω ∂P) ≤ (H : ℝ) * (phaseTimeSum b : ℝ) := by
      calc (∑ t ∈ Icc 1 H, ∫ ω, Q t ω ∂P)
          ≤ ∑ _t ∈ Icc 1 H, (phaseTimeSum b : ℝ) := Finset.sum_le_sum fun t ht ↦ by
              refine (integral_mono (integrable_phasedQueue hch C_param δ (mem_Icc.mp ht).1)
                (integrable_const (phaseTimeSum b : ℝ)) fun ω ↦ ?_).trans_eq (by simp)
              have hq := queueBacklog_le_sub_one (A := A) (V := phasedRate C_param δ C) (C := C)
                (fun s hs ω' ↦ (hch.arrival_mem_Icc s hs ω').2)
                (fun s _ ω' ↦ phasedRate_nonneg _ _ C s ω') (mem_Icc.mp ht).1 ω
              rw [← phasedQueue_def] at hq
              have : (t : ℝ) ≤ (phaseTimeSum b : ℝ) := by
                exact_mod_cast ((mem_Icc.mp ht).2.trans hH_le)
              linarith
        _ = (H : ℝ) * (phaseTimeSum b : ℝ) := by simp
    have havg : (∑ t ∈ Icc 1 H, ∫ ω, Q t ω ∂P) / (H : ℝ) ≤ (phaseTimeSum b : ℝ) :=
      (div_le_iff₀ hH_pos).mpr (hsum_le.trans_eq (mul_comm _ _))
    have h2_le : 2 * (γ / (ε * C_param)) ^ (2 / (1 - 2 * δ)) ≤
        ((2 : ℝ) ^ ((p + 1) / (p - 1)) + 2) * γ ^ (2 / (1 - 2 * δ)) /
          (ε ^ (2 / (1 - 2 * δ)) * C_param ^ (2 / (1 - 2 * δ))) := by
      rw [mul_div_assoc _ _ (ε ^ (2 / (1 - 2 * δ)) * C_param ^ (2 / (1 - 2 * δ))), ← hTb_pow]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have : 0 ≤ R H / (H : ℝ) := div_nonneg (hR_nn H) hH_pos.le
    linarith [havg, hTb.le, h2_le]
  · push Not at hH_le
    have hHb1 : phaseTimeSum b + 1 ≤ H := by omega
    let S := (Icc (phaseTimeSum b + 1) H).filter fun h ↦
      (∫ ω, (Q (phaseTimeSum b + 1) ω) ^ 2 ∂P) ≤ ∫ ω, (Q h ω) ^ 2 ∂P
    have hS_ne : S.Nonempty :=
      ⟨phaseTimeSum b + 1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hHb1⟩, le_rfl⟩⟩
    let hMax := S.max' hS_ne
    have hMax_mem := S.max'_mem hS_ne
    have hMax_icc := (mem_filter.mp hMax_mem).1
    have hMax_sq := (mem_filter.mp hMax_mem).2
    let Ht := hMax - 1
    have hHt_le : Ht ≤ H - 1 := by
      have := (mem_Icc.mp hMax_icc).2; omega
    have hHt_ge : phaseTimeSum b ≤ Ht := by
      have := (mem_Icc.mp hMax_icc).1; omega
    have hQ_tail : ∀ h ∈ Icc (Ht + 2) H, (∫ ω, Q h ω ∂P) ≤ (phaseTimeSum b : ℝ) := fun h hh ↦ by
      have hgt : hMax < h := by
        have := (mem_Icc.mp hh).1; have := (mem_Icc.mp hMax_icc).1; omega
      have hnot : h ∉ S := fun hm ↦ (S.le_max' h hm).not_gt hgt
      have hhi : h ∈ Icc (phaseTimeSum b + 1) H := mem_Icc.mpr ⟨by omega, (mem_Icc.mp hh).2⟩
      simp only [S, mem_filter, hhi, true_and, not_le] at hnot
      have hsq_le : (∫ ω, Q h ω ∂P) ^ 2 ≤ ∫ ω, (Q (phaseTimeSum b + 1) ω) ^ 2 ∂P :=
        (sq_integral_phasedQueue_le hch C_param δ (by omega : 1 ≤ h)).trans hnot.le
      have hTb_sq : ∫ ω, (Q (phaseTimeSum b + 1) ω) ^ 2 ∂P ≤ (phaseTimeSum b : ℝ) ^ 2 := by
        have hint : Integrable (fun ω ↦ (Q (phaseTimeSum b + 1) ω) ^ 2) P :=
          Integrable.of_mem_Icc 0 ((phaseTimeSum b : ℝ) ^ 2)
            ((measurable_phasedQueue hch C_param δ _).pow_const 2).aemeasurable
            (Filter.Eventually.of_forall fun ω ↦ ⟨sq_nonneg _, by
              have hq := queueBacklog_le_sub_one (A := A) (V := phasedRate C_param δ C) (C := C)
                (fun s hs ω' ↦ (hch.arrival_mem_Icc s hs ω').2)
                (fun s _ ω' ↦ phasedRate_nonneg _ _ C s ω') (by omega : 1 ≤ phaseTimeSum b + 1) ω
              rw [← phasedQueue_def] at hq
              have hq1 : Q (phaseTimeSum b + 1) ω ≤ (phaseTimeSum b : ℝ) := by
                push_cast at hq; linarith
              exact pow_le_pow_left₀ (phasedQueue_nonneg _ _ _ _ _ _) hq1 2⟩)
        exact (integral_mono hint (integrable_const ((phaseTimeSum b : ℝ) ^ 2)) fun ω ↦ by
          have hq := queueBacklog_le_sub_one (A := A) (V := phasedRate C_param δ C) (C := C)
            (fun s hs ω' ↦ (hch.arrival_mem_Icc s hs ω').2)
            (fun s _ ω' ↦ phasedRate_nonneg _ _ C s ω') (by omega : 1 ≤ phaseTimeSum b + 1) ω
          rw [← phasedQueue_def] at hq
          have hq1 : Q (phaseTimeSum b + 1) ω ≤ (phaseTimeSum b : ℝ) := by
            push_cast at hq; linarith
          exact pow_le_pow_left₀ (phasedQueue_nonneg _ _ _ _ _ _) hq1 2).trans_eq (by simp)
      exact le_of_sq_le_sq (hsq_le.trans hTb_sq) (Nat.cast_nonneg _)
    have htail_sum : (∑ t ∈ Icc (Ht + 1) H, ∫ ω, Q t ω ∂P) ≤
        (H : ℝ) * ((phaseTimeSum b : ℝ) + 1) := by
      have hIcc : Icc (Ht + 1) H = insert (Ht + 1) (Icc (Ht + 2) H) := by
        ext x; simp only [mem_insert, mem_Icc]; omega
      have hnotmem : Ht + 1 ∉ Icc (Ht + 2) H := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have h1 : (∫ ω, Q (Ht + 1) ω ∂P) ≤ (Ht : ℝ) := by
        refine (integral_mono (integrable_phasedQueue hch C_param δ (by omega : 1 ≤ Ht + 1))
          (integrable_const (Ht : ℝ)) fun ω ↦ ?_).trans_eq (by simp)
        have hq := queueBacklog_le_sub_one (A := A) (V := phasedRate C_param δ C) (C := C)
          (fun s hs ω' ↦ (hch.arrival_mem_Icc s hs ω').2)
          (fun s _ ω' ↦ phasedRate_nonneg _ _ C s ω') (by omega : 1 ≤ Ht + 1) ω
        rw [← phasedQueue_def] at hq
        push_cast at hq; linarith
      have h2 : (∑ t ∈ Icc (Ht + 2) H, ∫ ω, Q t ω ∂P) ≤
          ((H - (Ht + 1) : ℕ) : ℝ) * (phaseTimeSum b : ℝ) := by
        calc (∑ t ∈ Icc (Ht + 2) H, ∫ ω, Q t ω ∂P)
            ≤ ∑ _t ∈ Icc (Ht + 2) H, (phaseTimeSum b : ℝ) := Finset.sum_le_sum hQ_tail
          _ = ((H + 1 - (Ht + 2) : ℕ) : ℝ) * (phaseTimeSum b : ℝ) := by
              simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          _ = ((H - (Ht + 1) : ℕ) : ℝ) * (phaseTimeSum b : ℝ) := by
              congr 2; omega
      have hle_cast : ((H - (Ht + 1) : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H _
      have hHt_cast : (Ht : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : Ht ≤ H)
      have hTb_nn : (0 : ℝ) ≤ (phaseTimeSum b : ℝ) := Nat.cast_nonneg _
      nlinarith
    have htotal : (∑ t ∈ Icc 1 H, ∫ ω, Q t ω ∂P) ≤
        A_c * (H : ℝ) +
          (((2 : ℝ) ^ ((p + 1) / (p - 1)) + 2) * γ ^ (2 / (1 - 2 * δ)) /
            (ε ^ (2 / (1 - 2 * δ)) * C_param ^ (2 / (1 - 2 * δ)))) * (H : ℝ) +
          (H : ℝ) + R H := by
      have hsplit : (∑ t ∈ Icc 1 H, ∫ ω, Q t ω ∂P) =
          (∑ t ∈ Icc 1 Ht, ∫ ω, Q t ω ∂P) + ∑ t ∈ Icc (Ht + 1) H, ∫ ω, Q t ω ∂P := by
        have h1 : Disjoint (Icc 1 Ht) (Icc (Ht + 1) H) :=
          Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
            have := (mem_Icc.mp hx1).2; have := (mem_Icc.mp hx2).1; omega
        have h2 : Icc 1 H = Icc 1 Ht ∪ Icc (Ht + 1) H := by
          ext x; simp only [mem_union, mem_Icc]; omega
        rw [h2, Finset.sum_union h1]
      have hpref : (∑ t ∈ Icc 1 Ht, ∫ ω, Q t ω ∂P) ≤
          A_c * (H : ℝ) + (2 : ℝ) ^ (2 / (p - 1)) * (H : ℝ) * (phaseTimeSum b : ℝ) + R H := by
        rcases Nat.eq_zero_or_pos Ht with hHt0 | hHt_pos
        · rw [hHt0]
          simp only [Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty]
          have := hR_nn H; positivity
        · have hu := hUnif Ht hHt_pos
          dsimp only at hu
          have hpos0 : posPart ((∫ ω, (Q (phaseTimeSum b + 1) ω) ^ 2 ∂P) -
              ∫ ω, (Q (Ht + 1) ω) ^ 2 ∂P) = 0 := by
            refine posPart_eq_zero (sub_nonpos.mpr ?_)
            have heq_m : Ht + 1 = hMax := by have := (mem_Icc.mp hMax_icc).1; omega
            simpa [heq_m] using hMax_sq
          rw [hpos0, mul_zero, add_zero] at hu
          have hHt_r : (Ht : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : Ht ≤ H)
          have hAc : A_c * (Ht : ℝ) ≤ A_c * (H : ℝ) := mul_le_mul_of_nonneg_left hHt_r hAc_nn
          have hTb2 : (2 : ℝ) ^ (2 / (p - 1)) * (phaseTimeSum b : ℝ) ^ 2 ≤
              (2 : ℝ) ^ (2 / (p - 1)) * (H : ℝ) * (phaseTimeSum b : ℝ) := by
            have hT_r : (phaseTimeSum b : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_le.le
            calc (2 : ℝ) ^ (2 / (p - 1)) * (phaseTimeSum b : ℝ) ^ 2
                = (2 : ℝ) ^ (2 / (p - 1)) * (phaseTimeSum b : ℝ) * (phaseTimeSum b : ℝ) := by ring
              _ ≤ (2 : ℝ) ^ (2 / (p - 1)) * (H : ℝ) * (phaseTimeSum b : ℝ) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT_r (by positivity))
                    (Nat.cast_nonneg _)
          have hR_le := hR_mono hHt_pos (by omega : Ht ≤ H)
          linarith
      have hcomb : (2 : ℝ) ^ (2 / (p - 1)) * (H : ℝ) * (phaseTimeSum b : ℝ) +
            (H : ℝ) * ((phaseTimeSum b : ℝ) + 1) ≤
          (((2 : ℝ) ^ ((p + 1) / (p - 1)) + 2) * γ ^ (2 / (1 - 2 * δ)) /
            (ε ^ (2 / (1 - 2 * δ)) * C_param ^ (2 / (1 - 2 * δ)))) * (H : ℝ) + (H : ℝ) := by
        have h1 : (2 : ℝ) ^ (2 / (p - 1)) * (phaseTimeSum b : ℝ) + (phaseTimeSum b : ℝ) ≤
            (2 : ℝ) ^ ((p + 1) / (p - 1)) * (γ / (ε * C_param)) ^ (2 / (1 - 2 * δ)) +
              2 * (γ / (ε * C_param)) ^ (2 / (1 - 2 * δ)) := by
          have h2a : (2 : ℝ) ^ (2 / (p - 1)) * (phaseTimeSum b : ℝ) ≤
              (2 : ℝ) ^ (2 / (p - 1)) * (2 * (γ / (ε * C_param)) ^ (2 / (1 - 2 * δ))) :=
            mul_le_mul_of_nonneg_left hTb.le (by positivity)
          have h2b : (2 : ℝ) ^ (2 / (p - 1)) * 2 = (2 : ℝ) ^ ((p + 1) / (p - 1)) := by
            rw [hp1_div, Real.rpow_add two_pos, Real.rpow_one]
          rw [← mul_assoc, h2b] at h2a
          linarith
        have h2 : (2 : ℝ) ^ ((p + 1) / (p - 1)) * (γ / (ε * C_param)) ^ (2 / (1 - 2 * δ)) +
              2 * (γ / (ε * C_param)) ^ (2 / (1 - 2 * δ)) =
            ((2 : ℝ) ^ ((p + 1) / (p - 1)) + 2) * γ ^ (2 / (1 - 2 * δ)) /
              (ε ^ (2 / (1 - 2 * δ)) * C_param ^ (2 / (1 - 2 * δ))) := by
          rw [hTb_pow]; ring
        have h3 := mul_le_mul_of_nonneg_right (h1.trans_eq h2) hH_pos.le
        linarith
      linarith
    rw [div_le_iff₀ hH_pos]
    calc (∑ t ∈ Icc 1 H, ∫ ω, Q t ω ∂P)
        ≤ A_c * (H : ℝ) +
            (((2 : ℝ) ^ ((p + 1) / (p - 1)) + 2) * γ ^ (2 / (1 - 2 * δ)) /
              (ε ^ (2 / (1 - 2 * δ)) * C_param ^ (2 / (1 - 2 * δ)))) * (H : ℝ) +
            (H : ℝ) + R H := htotal
      _ = (A_c +
            ((2 : ℝ) ^ ((p + 1) / (p - 1)) + 2) * γ ^ (2 / (1 - 2 * δ)) /
              (ε ^ (2 / (1 - 2 * δ)) * C_param ^ (2 / (1 - 2 * δ))) +
            1 + R H / (H : ℝ)) * (H : ℝ) := by
          field_simp [hH_pos.ne']

/-- Finite-horizon time-average expected queue bound for arbitrary `(p, q, γ)` with
`1 < q < 2`, `1/p + 1/q = 1`, and `1 < γ`. -/
theorem phasedQueue_time_avg_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} {ε : ℝ}
    (hch : IsIIDQueueChannel P A C) (hsl : HasCapacitySlack P A C ε)
    {C_param δ γ p q : ℝ} (hC0 : 0 < C_param) (hC1 : C_param < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hγ : 1 < γ)
    (hq1 : 1 < q) (hq2 : q < 2) (hpq : 1 / p + 1 / q = 1) {H : ℕ} (hH : 1 ≤ H) :
    (∑ t ∈ Icc 1 H, ∫ ω, phasedQueue C_param δ A C t ω ∂P) / (H : ℝ) ≤
      65 * (2 : ℝ) ^ (2 / (p - 1)) * γ / ((γ - 1) * ε) +
        ((2 : ℝ) ^ ((p + 1) / (p - 1)) + 2) * γ ^ (2 / (1 - 2 * δ)) /
          (ε ^ (2 / (1 - 2 * δ)) * C_param ^ (2 / (1 - 2 * δ))) +
        1 +
        (2 : ℝ) ^ (5 * q / 2 - δ * q + 3) * C_param ^ q * γ ^ (2 * q) * (7 - 2 * δ) ^ q *
            (Real.log (2 * (H : ℝ))) ^ (q + 2) * (H : ℝ) ^ (1 - q / 2 - δ * q) /
          ((γ - 1) ^ (2 * q) * ε ^ (2 * q) * (1 - q / 2) ^ 2) +
        (2 : ℝ) ^ (2 * q + 3) * γ ^ (2 * q) * (7 - 2 * δ) ^ q *
            (Real.log (2 * (H : ℝ))) ^ (q + 2) * (H : ℝ) ^ (1 - q) /
          ((γ - 1) ^ (2 * q) * ε ^ (2 * q) * (1 - q / 2) ^ 2) := by
  obtain ⟨hp1, _, _, _, _, _⟩ := holder_conj_identities hq1 hpq
  have hε_pos := ((hasCapacitySlack_iff P A C ε).mp hsl).1
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hγ1 : 0 < γ - 1 := by linarith
  have h7 : 0 ≤ 7 - 2 * δ := by linarith
  have h1q : 0 < 1 - q / 2 := by linarith
  let A_c : ℝ := 65 * (2 : ℝ) ^ (2 / (p - 1)) * γ / ((γ - 1) * ε)
  let R : ℕ → ℝ := fun I ↦
    (2 : ℝ) ^ (5 * q / 2 - δ * q + 3) * C_param ^ q * γ ^ (2 * q) * (7 - 2 * δ) ^ q *
        (Real.log (2 * (I : ℝ))) ^ (q + 2) * (I : ℝ) ^ (2 - q / 2 - δ * q) /
      ((γ - 1) ^ (2 * q) * ε ^ (2 * q) * (1 - q / 2) ^ 2) +
    (2 : ℝ) ^ (2 * q + 3) * γ ^ (2 * q) * (7 - 2 * δ) ^ q *
        (Real.log (2 * (I : ℝ))) ^ (q + 2) * (I : ℝ) ^ (2 - q) /
      ((γ - 1) ^ (2 * q) * ε ^ (2 * q) * (1 - q / 2) ^ 2)
  have hR_nn : ∀ I, 0 ≤ R I := fun I ↦ by
    have hlog_nn : 0 ≤ Real.log (2 * (I : ℝ)) := by
      rcases Nat.eq_zero_or_pos I with rfl | hp
      · simp
      · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * I))
    dsimp [R]; positivity
  have hR_mono : ∀ ⦃I₁ I₂ : ℕ⦄, 1 ≤ I₁ → I₁ ≤ I₂ → R I₁ ≤ R I₂ := fun I₁ I₂ h1 h12 ↦ by
    have hlog1 : 0 ≤ Real.log (2 * (I₁ : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * I₁))
    have hle_r : (I₁ : ℝ) ≤ (I₂ : ℝ) := by exact_mod_cast h12
    have hI1_pos : (0 : ℝ) < I₁ := Nat.cast_pos.mpr h1
    have hlog_le : Real.log (2 * (I₁ : ℝ)) ≤ Real.log (2 * (I₂ : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog2_nn : 0 ≤ Real.log (2 * (I₂ : ℝ)) := hlog1.trans hlog_le
    have hLp : (Real.log (2 * (I₁ : ℝ))) ^ (q + 2) ≤ (Real.log (2 * (I₂ : ℝ))) ^ (q + 2) :=
      Real.rpow_le_rpow hlog1 hlog_le (by linarith)
    have he1 : 0 ≤ 2 - q / 2 - δ * q := by nlinarith
    have he2 : 0 ≤ 2 - q := by linarith
    have hIp1 : (I₁ : ℝ) ^ (2 - q / 2 - δ * q) ≤ (I₂ : ℝ) ^ (2 - q / 2 - δ * q) :=
      Real.rpow_le_rpow hI1_pos.le hle_r he1
    have hIp2 : (I₁ : ℝ) ^ (2 - q) ≤ (I₂ : ℝ) ^ (2 - q) :=
      Real.rpow_le_rpow hI1_pos.le hle_r he2
    dsimp [R]
    refine add_le_add (div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hLp (by positivity)) hIp1
          (Real.rpow_nonneg hI1_pos.le _) (by positivity)) (by positivity))
      (div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hLp (by positivity)) hIp2
          (Real.rpow_nonneg hI1_pos.le _) (by positivity)) (by positivity))
  have hUnif : ∀ I : ℕ, 1 ≤ I →
      let b := stablePhase C_param δ γ ε
      (∑ t ∈ Icc 1 I, ∫ ω, phasedQueue C_param δ A C t ω ∂P) ≤
        A_c * (I : ℝ) + (2 : ℝ) ^ (2 / (p - 1)) * (phaseTimeSum b : ℝ) ^ 2 +
          (2 : ℝ) ^ (2 / (p - 1)) * γ / ((γ - 1) * ε) *
            posPart ((∫ ω, (phasedQueue C_param δ A C (phaseTimeSum b + 1) ω) ^ 2 ∂P) -
              ∫ ω, (phasedQueue C_param δ A C (I + 1) ω) ^ 2 ∂P) +
          R I := fun I _ ↦ by
    have h := sum_phasedQueue_unifying_le hch hsl hC0 hC1 hδ0 hδ1 hγ hq1 hq2 hpq I
    dsimp only at h ⊢
    dsimp only [A_c, R]
    rw [mul_div_right_comm (65 * (2 : ℝ) ^ (2 / (p - 1)) * γ) (I : ℝ) ((γ - 1) * ε)] at h
    linarith [h]
  have havg := phasedQueue_time_avg_of_unifying hch hsl hC0 hδ1 hγ hq1 hpq hH A_c
    (by positivity) R hR_nn hR_mono hUnif
  have hRH : R H / (H : ℝ) =
      (2 : ℝ) ^ (5 * q / 2 - δ * q + 3) * C_param ^ q * γ ^ (2 * q) * (7 - 2 * δ) ^ q *
          (Real.log (2 * (H : ℝ))) ^ (q + 2) * (H : ℝ) ^ (1 - q / 2 - δ * q) /
        ((γ - 1) ^ (2 * q) * ε ^ (2 * q) * (1 - q / 2) ^ 2) +
      (2 : ℝ) ^ (2 * q + 3) * γ ^ (2 * q) * (7 - 2 * δ) ^ q *
          (Real.log (2 * (H : ℝ))) ^ (q + 2) * (H : ℝ) ^ (1 - q) /
        ((γ - 1) ^ (2 * q) * ε ^ (2 * q) * (1 - q / 2) ^ 2) := by
    have hH1 : (H : ℝ) ^ (2 - q / 2 - δ * q) / (H : ℝ) = (H : ℝ) ^ (1 - q / 2 - δ * q) := by
      rw [show (2 : ℝ) - q / 2 - δ * q = (1 - q / 2 - δ * q) + 1 by ring,
        Real.rpow_add_one hH_pos.ne', mul_div_cancel_right₀ _ hH_pos.ne']
    have hH2 : (H : ℝ) ^ (2 - q) / (H : ℝ) = (H : ℝ) ^ (1 - q) := by
      rw [show (2 : ℝ) - q = (1 - q) + 1 by ring, Real.rpow_add_one hH_pos.ne',
        mul_div_cancel_right₀ _ hH_pos.ne']
    dsimp [R]
    rw [add_div, div_div, div_div]
    congr 1
    · calc _ = (2 : ℝ) ^ (5 * q / 2 - δ * q + 3) * C_param ^ q * γ ^ (2 * q) * (7 - 2 * δ) ^ q *
            (Real.log (2 * (H : ℝ))) ^ (q + 2) * ((H : ℝ) ^ (2 - q / 2 - δ * q) / (H : ℝ)) /
            ((γ - 1) ^ (2 * q) * ε ^ (2 * q) * (1 - q / 2) ^ 2) := by
            field_simp [hH_pos.ne']
        _ = _ := by rw [hH1]
    · calc _ = (2 : ℝ) ^ (2 * q + 3) * γ ^ (2 * q) * (7 - 2 * δ) ^ q *
            (Real.log (2 * (H : ℝ))) ^ (q + 2) * ((H : ℝ) ^ (2 - q) / (H : ℝ)) /
            ((γ - 1) ^ (2 * q) * ε ^ (2 * q) * (1 - q / 2) ^ 2) := by
            field_simp [hH_pos.ne']
        _ = _ := by rw [hH2]
  rw [hRH] at havg
  linarith [havg]

/-- Lower coboundedness of the time-average expected queue sequence. -/
lemma isCoboundedUnder_phasedQueue_time_avg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A C : ℕ → Ω → ℝ} (C_param δ : ℝ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun H : ℕ ↦ (∑ t ∈ Icc 1 H, ∫ ω, phasedQueue C_param δ A C t ω ∂P) / (H : ℝ)) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ phasedQueue_nonneg _ _ _ _ _ _) (Nat.cast_nonneg _)

/-- Exposed universal logarithmic-to-power envelope `(log (b x))^a / x^c ≤ b^c (a / (c e))^a` for
`a, b, c, x > 0` and `1 ≤ b x`. -/
lemma log_mul_rpow_div_rpow_le {a b c x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) (hbx : 1 ≤ b * x) :
    (Real.log (b * x)) ^ a / x ^ c ≤ b ^ c * (a / (c * Real.exp 1)) ^ a := by
  have hbx_pos : 0 < b * x := lt_of_lt_of_le zero_lt_one hbx
  have hlog_nn : 0 ≤ Real.log (b * x) := Real.log_nonneg hbx
  let y : ℝ := (b * x) ^ (c / a)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hbx_pos _
  have hlog_y : Real.log y ≤ y / Real.exp 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hy_pos (Real.exp_pos 1))
    rw [Real.log_div hy_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
    linarith
  have hlog_bx : Real.log (b * x) ≤ (a / (c * Real.exp 1)) * (b * x) ^ (c / a) := by
    have hlog_eq : Real.log y = (c / a) * Real.log (b * x) :=
      Real.log_rpow hbx_pos (c / a)
    rw [hlog_eq] at hlog_y
    have hmul := mul_le_mul_of_nonneg_left hlog_y (div_nonneg ha.le hc.le)
    have hleft : (a / c) * ((c / a) * Real.log (b * x)) = Real.log (b * x) := by
      field_simp
    rw [hleft] at hmul
    calc Real.log (b * x) ≤ (a / c) * (y / Real.exp 1) := hmul
      _ = (a / (c * Real.exp 1)) * (b * x) ^ (c / a) := by
          dsimp [y]
          field_simp
  have hpow := Real.rpow_le_rpow hlog_nn hlog_bx ha.le
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hbx_pos.le _),
    ← Real.rpow_mul hbx_pos.le, div_mul_cancel₀ _ ha.ne',
    Real.mul_rpow hb.le hx.le] at hpow
  have hxc_pos : 0 < x ^ c := Real.rpow_pos_of_pos hx c
  rw [div_le_iff₀ hxc_pos]
  linarith

private lemma tendsto_log_rpow_mul_rpow_neg_zero {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Filter.Tendsto (fun H : ℕ ↦ (Real.log (2 * (H : ℝ))) ^ a * (H : ℝ) ^ (-r))
      Filter.atTop (nhds 0) := by
  let M : ℝ := (2 : ℝ) ^ (r / 2) * (a / ((r / 2) * Real.exp 1)) ^ a
  have hle : ∀ᶠ H : ℕ in Filter.atTop,
      |(Real.log (2 * (H : ℝ))) ^ a * (H : ℝ) ^ (-r)| ≤ M * (H : ℝ) ^ (-(r / 2)) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun H hH ↦ ?_⟩
    have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
    have hlog_nn : 0 ≤ Real.log (2 * (H : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * H))
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hlog_nn _) (Real.rpow_nonneg hH_pos.le _))]
    have hdiv := log_mul_rpow_div_rpow_le ha two_pos (by positivity : 0 < r / 2)
      hH_pos (by exact_mod_cast (by omega : 1 ≤ 2 * H))
    have hpow : (H : ℝ) ^ (-r) = ((H : ℝ) ^ (r / 2))⁻¹ * (H : ℝ) ^ (-(r / 2)) := by
      rw [← Real.rpow_neg hH_pos.le, ← Real.rpow_add hH_pos]
      congr 1; ring
    rw [hpow, ← mul_assoc, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg hH_pos.le _)
  have ht : Filter.Tendsto (fun H : ℕ ↦ M * (H : ℝ) ^ (-(r / 2))) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by positivity : 0 < r / 2)).comp tendsto_natCast_atTop_atTop)
  rw [Metric.tendsto_atTop] at ht ⊢
  intro δ hδ
  obtain ⟨N, hN⟩ := ht δ hδ
  rw [Filter.eventually_atTop] at hle
  obtain ⟨N₁, hN₁⟩ := hle
  refine ⟨max N N₁, fun n hn ↦ ?_⟩
  have h1 := hN₁ n (le_trans (le_max_right _ _) hn)
  have h2 := hN n (le_trans (le_max_left _ _) hn)
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  rw [Real.dist_eq, sub_zero] at h2 ⊢
  rw [abs_of_nonneg (mul_nonneg hM_nn (Real.rpow_nonneg (Nat.cast_nonneg n) _))] at h2
  exact h1.trans_lt h2

private lemma eventually_phasedQueue_time_avg_le_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} {ε : ℝ}
    (hch : IsIIDQueueChannel P A C) (hsl : HasCapacitySlack P A C ε)
    {C_param δ γ q η : ℝ} (hC0 : 0 < C_param) (hC1 : C_param < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hγ : 1 < γ)
    (hq_lb : 1 / (1 / 2 + δ) < q) (hq2 : q < 2) (hη : 0 < η) :
    ∀ᶠ H : ℕ in Filter.atTop,
      (∑ t ∈ Icc 1 H, ∫ ω, phasedQueue C_param δ A C t ω ∂P) / (H : ℝ) ≤
        65 * (2 : ℝ) ^ (2 * (q - 1)) * γ / ((γ - 1) * ε) + η := by
  have h12d : 1 / (1 / 2 + δ) ≥ 1 := by
    rw [ge_iff_le, one_le_div (by linarith)]
    linarith
  have hq1 : 1 < q := lt_of_le_of_lt h12d hq_lb
  let p := q / (q - 1)
  have hpq : 1 / p + 1 / q = 1 := by
    have hq0 : q ≠ 0 := by linarith
    dsimp [p]; field_simp; ring
  obtain ⟨_, _, _, _, h2pq, _⟩ := holder_conj_identities hq1 hpq
  have hε_pos := ((hasCapacitySlack_iff P A C ε).mp hsl).1
  have hγ1 : 0 < γ - 1 := by linarith
  let b := stablePhase C_param δ γ ε
  let avg : ℕ → ℝ := fun H ↦
    (∑ t ∈ Icc 1 H, ∫ ω, phasedQueue C_param δ A C t ω ∂P) / (H : ℝ)
  let cB : ℝ := ((2 : ℝ) ^ (2 / (p - 1)) + (2 : ℝ) ^ (2 / (p - 1)) * γ / ((γ - 1) * ε)) *
    (phaseTimeSum b : ℝ) ^ 2
  let c1 : ℝ := (2 : ℝ) ^ (5 * q / 2 - δ * q + 3) * C_param ^ q * γ ^ (2 * q) * (7 - 2 * δ) ^ q /
    ((γ - 1) ^ (2 * q) * ε ^ (2 * q) * (1 - q / 2) ^ 2)
  let c2 : ℝ := (2 : ℝ) ^ (2 * q + 3) * γ ^ (2 * q) * (7 - 2 * δ) ^ q /
    ((γ - 1) ^ (2 * q) * ε ^ (2 * q) * (1 - q / 2) ^ 2)
  let r1 : ℝ := q * (1 / 2 + δ) - 1
  let r2 : ℝ := q - 1
  have hr1 : 0 < r1 := by
    dsimp [r1]
    have h := (div_lt_iff₀ (by linarith : 0 < 1 / 2 + δ)).mp hq_lb
    linarith
  have hr2 : 0 < r2 := by dsimp [r2]; linarith
  have hrem_tend : Filter.Tendsto (fun H : ℕ ↦
      cB / (H : ℝ) + c1 * ((Real.log (2 * (H : ℝ))) ^ (q + 2) * (H : ℝ) ^ (-r1)) +
        c2 * ((Real.log (2 * (H : ℝ))) ^ (q + 2) * (H : ℝ) ^ (-r2)))
      Filter.atTop (nhds 0) := by
    have ht0 : Filter.Tendsto (fun H : ℕ ↦ cB / (H : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ht1 := (tendsto_const_nhds (x := c1)).mul
      (tendsto_log_rpow_mul_rpow_neg_zero (a := q + 2) (by linarith) hr1)
    have ht2 := (tendsto_const_nhds (x := c2)).mul
      (tendsto_log_rpow_mul_rpow_neg_zero (a := q + 2) (by linarith) hr2)
    simpa using (ht0.add ht1).add ht2
  have hev_rem := hrem_tend.eventually (Iio_mem_nhds hη)
  filter_upwards [Filter.eventually_ge_atTop 1, hev_rem] with H hH hrem
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hu := sum_phasedQueue_unifying_le hch hsl hC0 hC1 hδ0 hδ1 hγ hq1 hq2 hpq H
  dsimp only at hu
  have hpos_le : posPart ((∫ ω, (phasedQueue C_param δ A C (phaseTimeSum b + 1) ω) ^ 2 ∂P) -
      ∫ ω, (phasedQueue C_param δ A C (H + 1) ω) ^ 2 ∂P) ≤ (phaseTimeSum b : ℝ) ^ 2 := by
    rw [posPart_apply]
    refine max_le ?_ (sq_nonneg _)
    have hsub : (∫ ω, (phasedQueue C_param δ A C (phaseTimeSum b + 1) ω) ^ 2 ∂P) -
        ∫ ω, (phasedQueue C_param δ A C (H + 1) ω) ^ 2 ∂P ≤
        ∫ ω, (phasedQueue C_param δ A C (phaseTimeSum b + 1) ω) ^ 2 ∂P :=
      sub_le_self _ (integral_nonneg fun _ ↦ sq_nonneg _)
    refine hsub.trans ?_
    have hint : Integrable (fun ω ↦ (phasedQueue C_param δ A C (phaseTimeSum b + 1) ω) ^ 2) P :=
      Integrable.of_mem_Icc 0 ((phaseTimeSum b : ℝ) ^ 2)
        ((measurable_phasedQueue hch C_param δ _).pow_const 2).aemeasurable
        (Filter.Eventually.of_forall fun ω ↦ ⟨sq_nonneg _, by
          have hq := queueBacklog_le_sub_one (A := A) (V := phasedRate C_param δ C) (C := C)
            (fun s hs ω' ↦ (hch.arrival_mem_Icc s hs ω').2)
            (fun s _ ω' ↦ phasedRate_nonneg _ _ C s ω') (by omega : 1 ≤ phaseTimeSum b + 1) ω
          rw [← phasedQueue_def] at hq
          have hq1 : phasedQueue C_param δ A C (phaseTimeSum b + 1) ω ≤
              (phaseTimeSum b : ℝ) := by push_cast at hq; linarith
          exact pow_le_pow_left₀ (phasedQueue_nonneg _ _ _ _ _ _) hq1 2⟩)
    exact (integral_mono hint (integrable_const ((phaseTimeSum b : ℝ) ^ 2)) fun ω ↦ by
      have hq := queueBacklog_le_sub_one (A := A) (V := phasedRate C_param δ C) (C := C)
        (fun s hs ω' ↦ (hch.arrival_mem_Icc s hs ω').2)
        (fun s _ ω' ↦ phasedRate_nonneg _ _ C s ω') (by omega : 1 ≤ phaseTimeSum b + 1) ω
      rw [← phasedQueue_def] at hq
      have hq1 : phasedQueue C_param δ A C (phaseTimeSum b + 1) ω ≤
          (phaseTimeSum b : ℝ) := by push_cast at hq; linarith
      exact pow_le_pow_left₀ (phasedQueue_nonneg _ _ _ _ _ _) hq1 2).trans_eq (by simp)
  have hdiv := div_le_div_of_nonneg_right hu hH_pos.le
  have hH1 : (H : ℝ) ^ (2 - q / 2 - δ * q) / (H : ℝ) = (H : ℝ) ^ (-r1) := by
    rw [← Real.rpow_sub_one hH_pos.ne']; congr 1; dsimp [r1]; ring
  have hH2 : (H : ℝ) ^ (2 - q) / (H : ℝ) = (H : ℝ) ^ (-r2) := by
    rw [← Real.rpow_sub_one hH_pos.ne']; congr 1; dsimp [r2]; ring
  have havg_le : avg H ≤ 65 * (2 : ℝ) ^ (2 * (q - 1)) * γ / ((γ - 1) * ε) +
      (cB / (H : ℝ) + c1 * ((Real.log (2 * (H : ℝ))) ^ (q + 2) * (H : ℝ) ^ (-r1)) +
        c2 * ((Real.log (2 * (H : ℝ))) ^ (q + 2) * (H : ℝ) ^ (-r2))) := by
    have hpos_mul := mul_le_mul_of_nonneg_left hpos_le (by positivity :
      0 ≤ (2 : ℝ) ^ (2 / (p - 1)) * γ / ((γ - 1) * ε))
    have hdiv' : avg H ≤ (65 * (2 : ℝ) ^ (2 / (p - 1)) * γ * (H : ℝ) / ((γ - 1) * ε) +
        (2 : ℝ) ^ (2 / (p - 1)) * (phaseTimeSum b : ℝ) ^ 2 +
        (2 : ℝ) ^ (2 / (p - 1)) * γ / ((γ - 1) * ε) * (phaseTimeSum b : ℝ) ^ 2 +
        (2 : ℝ) ^ (5 * q / 2 - δ * q + 3) * C_param ^ q * γ ^ (2 * q) * (7 - 2 * δ) ^ q *
          (Real.log (2 * (H : ℝ))) ^ (q + 2) * (H : ℝ) ^ (2 - q / 2 - δ * q) /
          ((γ - 1) ^ (2 * q) * ε ^ (2 * q) * (1 - q / 2) ^ 2) +
        (2 : ℝ) ^ (2 * q + 3) * γ ^ (2 * q) * (7 - 2 * δ) ^ q *
          (Real.log (2 * (H : ℝ))) ^ (q + 2) * (H : ℝ) ^ (2 - q) /
          ((γ - 1) ^ (2 * q) * ε ^ (2 * q) * (1 - q / 2) ^ 2)) / (H : ℝ) :=
      hdiv.trans (div_le_div_of_nonneg_right (by linarith) hH_pos.le)
    refine hdiv'.trans_eq ?_
    rw [h2pq, add_div, add_div, add_div, add_div]
    have ha1 : 65 * (2 : ℝ) ^ (2 * (q - 1)) * γ * (H : ℝ) / ((γ - 1) * ε) / (H : ℝ) =
        65 * (2 : ℝ) ^ (2 * (q - 1)) * γ / ((γ - 1) * ε) := by
      field_simp [hH_pos.ne']
    have ha2 : ((2 : ℝ) ^ (2 * (q - 1)) * (phaseTimeSum b : ℝ) ^ 2 / (H : ℝ)) +
        ((2 : ℝ) ^ (2 * (q - 1)) * γ / ((γ - 1) * ε) * (phaseTimeSum b : ℝ) ^ 2 / (H : ℝ)) =
        cB / (H : ℝ) := by
      dsimp [cB]; rw [h2pq]; ring
    have ha3 : (2 : ℝ) ^ (5 * q / 2 - δ * q + 3) * C_param ^ q * γ ^ (2 * q) *
        (7 - 2 * δ) ^ q * (Real.log (2 * (H : ℝ))) ^ (q + 2) *
        (H : ℝ) ^ (2 - q / 2 - δ * q) /
        ((γ - 1) ^ (2 * q) * ε ^ (2 * q) * (1 - q / 2) ^ 2) / (H : ℝ) =
        c1 * ((Real.log (2 * (H : ℝ))) ^ (q + 2) * (H : ℝ) ^ (-r1)) := by
      calc _ = c1 * ((Real.log (2 * (H : ℝ))) ^ (q + 2) *
            ((H : ℝ) ^ (2 - q / 2 - δ * q) / (H : ℝ))) := by dsimp [c1]; ring
        _ = _ := by rw [hH1]
    have ha4 : (2 : ℝ) ^ (2 * q + 3) * γ ^ (2 * q) * (7 - 2 * δ) ^ q *
        (Real.log (2 * (H : ℝ))) ^ (q + 2) * (H : ℝ) ^ (2 - q) /
        ((γ - 1) ^ (2 * q) * ε ^ (2 * q) * (1 - q / 2) ^ 2) / (H : ℝ) =
        c2 * ((Real.log (2 * (H : ℝ))) ^ (q + 2) * (H : ℝ) ^ (-r2)) := by
      calc _ = c2 * ((Real.log (2 * (H : ℝ))) ^ (q + 2) * ((H : ℝ) ^ (2 - q) / (H : ℝ))) := by
            dsimp [c2]; ring
        _ = _ := by rw [hH2]
    linarith
  linarith [havg_le, hrem]

private lemma limsup_phasedQueue_time_avg_le_param {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} {ε : ℝ}
    (hch : IsIIDQueueChannel P A C) (hsl : HasCapacitySlack P A C ε)
    {C_param δ γ q : ℝ} (hC0 : 0 < C_param) (hC1 : C_param < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hγ : 1 < γ)
    (hq_lb : 1 / (1 / 2 + δ) < q) (hq2 : q < 2) :
    Filter.limsup (fun H : ℕ ↦
      (∑ t ∈ Icc 1 H, ∫ ω, phasedQueue C_param δ A C t ω ∂P) / (H : ℝ)) Filter.atTop ≤
        65 * (2 : ℝ) ^ (2 * (q - 1)) * γ / ((γ - 1) * ε) := by
  have hco := isCoboundedUnder_phasedQueue_time_avg (A := A) (C := C) (P := P) C_param δ
  refine le_of_forall_pos_le_add fun η hη ↦ Filter.limsup_le_of_le hco ?_
  exact eventually_phasedQueue_time_avg_le_add hch hsl hC0 hC1 hδ0 hδ1 hγ hq_lb hq2 hη

/-- Upper boundedness of the time-average expected queue sequence. -/
lemma isBoundedUnder_phasedQueue_time_avg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} {ε : ℝ}
    (hch : IsIIDQueueChannel P A C) (hsl : HasCapacitySlack P A C ε)
    {C_param δ : ℝ} (hC0 : 0 < C_param) (hC1 : C_param < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun H : ℕ ↦ (∑ t ∈ Icc 1 H, ∫ ω, phasedQueue C_param δ A C t ω ∂P) / (H : ℝ)) := by
  let q := (1 / (1 / 2 + δ) + 2) / 2
  have h12d : 1 / (1 / 2 + δ) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
  exact ⟨65 * (2 : ℝ) ^ (2 * (q - 1)) * 2 / ((2 - 1) * ε) + 1,
    eventually_phasedQueue_time_avg_le_add hch hsl hC0 hC1 hδ0 hδ1 one_lt_two
      (by dsimp [q]; linarith) (by dsimp [q]; linarith) zero_lt_one⟩

/-- Limiting `limsup` time-average expected queue bound for general `(C, δ)`. -/
theorem phasedQueue_limsup_time_avg_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} {ε : ℝ}
    (hch : IsIIDQueueChannel P A C) (hsl : HasCapacitySlack P A C ε)
    {C_param δ : ℝ} (hC0 : 0 < C_param) (hC1 : C_param < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    Filter.limsup (fun H : ℕ ↦
      (∑ t ∈ Icc 1 H, ∫ ω, phasedQueue C_param δ A C t ω ∂P) / (H : ℝ)) Filter.atTop ≤
        65 * (2 : ℝ) ^ ((2 - 4 * δ) / (1 + 2 * δ)) / ε := by
  have hε_pos := ((hasCapacitySlack_iff P A C ε).mp hsl).1
  let qMin : ℝ := 1 / (1 / 2 + δ)
  have hqMin_lt : qMin < 2 := by dsimp [qMin]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hq_exp : 2 * (qMin - 1) = (2 - 4 * δ) / (1 + 2 * δ) := by
    dsimp [qMin]
    have hne1 : (1 : ℝ) / 2 + δ ≠ 0 := by linarith
    have hne2 : (1 : ℝ) + 2 * δ ≠ 0 := by linarith
    field_simp
    ring
  have h_gamma : ∀ γ : ℝ, 1 < γ →
      Filter.limsup (fun H : ℕ ↦
        (∑ t ∈ Icc 1 H, ∫ ω, phasedQueue C_param δ A C t ω ∂P) / (H : ℝ)) Filter.atTop ≤
          65 * (2 : ℝ) ^ ((2 - 4 * δ) / (1 + 2 * δ)) * γ / ((γ - 1) * ε) := by
    intro γ hγ
    let qSeq : ℕ → ℝ := fun n ↦ qMin + (2 - qMin) / ((n : ℝ) + 2)
    have hq_tend : Filter.Tendsto qSeq Filter.atTop (nhds qMin) := by
      simpa using (tendsto_const_nhds (x := qMin)).add
        ((tendsto_const_nhds (x := 2 - qMin)).div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
            (tendsto_const_nhds (x := (2 : ℝ)))))
    have hf_tend : Filter.Tendsto
        (fun n ↦ 65 * (2 : ℝ) ^ (2 * (qSeq n - 1)) * γ / ((γ - 1) * ε))
        Filter.atTop
        (nhds (65 * (2 : ℝ) ^ ((2 - 4 * δ) / (1 + 2 * δ)) * γ / ((γ - 1) * ε))) := by
      rw [← hq_exp]
      have hpow : Filter.Tendsto (fun n ↦ (2 : ℝ) ^ (2 * (qSeq n - 1)))
          Filter.atTop (nhds ((2 : ℝ) ^ (2 * (qMin - 1)))) :=
        ((continuous_const.rpow (continuous_const.mul (continuous_id.sub continuous_const))
          (fun _ ↦ Or.inl two_pos.ne')).tendsto qMin).comp hq_tend
      exact (((tendsto_const_nhds.mul hpow).mul tendsto_const_nhds).div_const ((γ - 1) * ε))
    refine ge_of_tendsto hf_tend (Filter.Eventually.of_forall fun n ↦ ?_)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hqb : qMin < qSeq n := by
      dsimp [qSeq]
      linarith [div_pos (sub_pos.mpr hqMin_lt) hden]
    have hqt : qSeq n < 2 := by
      dsimp [qSeq]
      have hdiv : (2 - qMin) / ((n : ℝ) + 2) ≤ (2 - qMin) / 2 :=
        div_le_div_of_nonneg_left (by linarith) two_pos hn2
      linarith
    exact limsup_phasedQueue_time_avg_le_param hch hsl hC0 hC1 hδ0 hδ1 hγ hqb hqt
  let γSeq : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
  have hγ_tend : Filter.Tendsto (fun n : ℕ ↦
      65 * (2 : ℝ) ^ ((2 - 4 * δ) / (1 + 2 * δ)) * γSeq n / ((γSeq n - 1) * ε))
      Filter.atTop (nhds (65 * (2 : ℝ) ^ ((2 - 4 * δ) / (1 + 2 * δ)) / ε)) := by
    have hratio : Filter.Tendsto (fun n : ℕ ↦ γSeq n / (γSeq n - 1)) Filter.atTop (nhds 1) := by
      have heq : (fun n : ℕ ↦ γSeq n / (γSeq n - 1)) = fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1) := by
        ext n; dsimp [γSeq]
        rw [show (n : ℝ) + 2 - 1 = (n : ℝ) + 1 by ring]
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]; ring
      rw [heq]
      simpa [one_div] using
        (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    have hmul := (tendsto_const_nhds (x := 65 * (2 : ℝ) ^ ((2 - 4 * δ) / (1 + 2 * δ)) / ε)).mul
      hratio
    simp only [mul_one] at hmul
    refine hmul.congr fun n ↦ ?_
    have hγn : γSeq n - 1 ≠ 0 := by
      dsimp [γSeq]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hε_ne : ε ≠ 0 := hε_pos.ne'
    field_simp [hγn, hε_ne]
  exact ge_of_tendsto hγ_tend (Filter.Eventually.of_forall fun n ↦
    h_gamma (γSeq n) (by dsimp [γSeq]; linarith [Nat.cast_nonneg (α := ℝ) n]))

end Papers.arxiv_2512_12016

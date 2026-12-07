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

public import Papers.arxiv_2512_12016.PhasedDefs
public import Papers.arxiv_2512_12016.Concentration
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Intra-Phase Concentration and Lyapunov Drift Bounds for Unknown Capacity Slack

Formalizes phase-schedule bounds, predictable-arm concentration (with a counterexample and sharp
repair for the unpulled-arm threshold), good-event probability and pre-phase independence, one-step
quadratic Lyapunov drift, telescoped queue-backlog bounds, and intra-phase bonus power sums from
Section II and Appendix C of Mevan Wijewardena, Kamiar Asgari, and Michael J. Neely, *Bandit-Based
Rate Adaptation for a Single-Server Queue* (`arXiv:2512.12016v2`).

## Source correspondence

* `\label{lemma:to_b}` (`main.tex:348-370`) -> `phaseTimeSum_stablePhase_lt`
* `\label{lemma:init_lemma}` (`main.tex:433-444, 1176-1193`) -> `two_pow_slotPhase_succ_le`,
  `phaseLength_slotPhase_le`, `slotPhase_le_log2`, `sum_phaseTimeSum_le`, `sum_phaseTimeSum_succ_le`
* `\label{lemma:good_event_lemma}` (`main.tex:1204-1237`) -> `measureReal_phased_arm_upper_bad_le`,
  `measureReal_phased_arm_lower_bad_le`, `counterexample_good_event_lemma`
* `\label{lemma:good_event_lemma_app}` (`main.tex:453-458, 1194-1246`) ->
  `indepSet_phasedGoodEvent_prePhase`, `measureReal_compl_phasedGoodEvent_le`
* `\label{lemma:term_2}`, `\label{lemma:temp_1}`, `\label{eqn:basic_eqn}`
  (`main.tex:472-499, 1247-1263`) -> `phased_drift_bad_event_le`, `phased_drift_good_event_le`,
  `phased_one_step_drift_le`
* `\label{lemma:proof_1_to_til_H}` (`main.tex:510-518, 1264-1285`) ->
  `sum_phases_truncPhaseLen`, `sum_phasedQueue_le_of_drift`
* `\label{lemma:bounding_ucb_slack_holder}` (`main.tex:531-539, 1323-1330`) ->
  `sum_phased_bonus_rpow_le`

## Formalization notes

* In `\label{lemma:good_event_lemma}`, `main.tex:1225` drops `/ 2` under the square root when
  `N_{l,k}(u) = 0`; at `d = 2, M = 11/10, u = 1`, an unpulled arm violates the bound
  (`counterexample_good_event_lemma`). Adding `2 ≤ d log(M(u+1))` restores it
  (`measureReal_phased_arm_upper_bad_le`) and holds automatically in `lemma:good_event_lemma_app`.
-/

public section
namespace Papers.arxiv_2512_12016
open MeasureTheory ProbabilityTheory Finset
private lemma phaseTimeSum_add_eight {l : ℕ} (hl : 1 ≤ l) : phaseTimeSum l + 8 = phaseLength l := by
  induction l, hl using Nat.le_induction with | base => simp | succ m _ ih =>
    simp only [phaseTimeSum_succ (by omega), phaseLength_apply, show m + 1 + 2 = m + 2 + 1 by omega,
      pow_succ'] at ih ⊢; omega
/-- Cumulative slots before the first stable phase `b` satisfy
`T^sum_b < 2 (γ / (ε C))^(2 / (1 - 2δ))`. -/
theorem phaseTimeSum_stablePhase_lt {C_param δ γ ε : ℝ} (hC : 0 < C_param) (hδ : δ < 1 / 2)
    (hγ : 0 < γ) (hε : 0 < ε) : (phaseTimeSum (stablePhase C_param δ γ ε) : ℝ) <
      2 * (γ / (ε * C_param)) ^ (2 / (1 - 2 * δ)) := by
  have hb1 := stablePhase_pos C_param δ γ ε; rcases eq_or_lt_of_le hb1 with hb | _
  · rw [← hb, phaseTimeSum_one, Nat.cast_zero]; positivity
  set b := stablePhase C_param δ γ ε
  have hTp : (0 : ℝ) < phaseLength (b - 1) := Nat.cast_pos.mpr (phaseLength_pos _)
  have hc := phaseMeshSize_def C_param δ (b - 1) ▸
    Nat.le_ceil (C_param * (phaseLength (b - 1) : ℝ) ^ ((1 : ℝ) / 2 - δ))
  have hm := phaseMeshSize_lt_of_lt_stablePhase (γ := γ) (ε := ε) (l := b - 1) hC hδ (by omega)
    (by omega)
  have hlt : (phaseLength (b - 1) : ℝ) ^ ((1 : ℝ) / 2 - δ) < γ / (ε * C_param) := by
    rw [lt_div_iff₀ (mul_pos hε hC)]; have := (lt_div_iff₀ hε).mp (hc.trans_lt hm); nlinarith
  have hp := Real.rpow_lt_rpow (Real.rpow_nonneg hTp.le _) hlt
    (div_pos two_pos (show (0 : ℝ) < 1 - 2 * δ by linarith))
  have h12 : (1 : ℝ) - 2 * δ ≠ 0 := by linarith
  rw [← Real.rpow_mul hTp.le, show ((1 : ℝ) / 2 - δ) * (2 / (1 - 2 * δ)) = 1 by field_simp,
    Real.rpow_one] at hp
  have := phaseTimeSum_add_eight hb1; rw [phaseLength_apply, show b + 2 = (b - 1 + 2) + 1 by omega,
    pow_succ'] at this
  linarith [show (phaseTimeSum b : ℝ) < 2 * phaseLength (b - 1) by
    rw [phaseLength_apply]; exact_mod_cast (by omega : phaseTimeSum b < 2 * 2 ^ (b - 1 + 2))]
private lemma two_le_slotPhase {I : ℕ} (hI : 9 ≤ I) : 2 ≤ slotPhase I := by
  have := slotPhase_pos (by omega : 1 ≤ I)
  have hle := le_phaseTimeSum_slotPhase_succ (by omega : 1 ≤ I)
  have h8 := phaseTimeSum_add_eight (by omega : 1 ≤ 2); simp only [phaseLength_apply] at h8
  by_contra hlt; rw [show slotPhase I = 1 by omega] at hle; simp only [Nat.reduceAdd] at hle; omega
/-- For any horizon `I ≥ 9`, the active phase index satisfies `2^(a(I) + 1) ≤ I`. -/
theorem two_pow_slotPhase_succ_le {I : ℕ} (hI : 9 ≤ I) : 2 ^ (slotPhase I + 1) ≤ I := by
  have := two_le_slotPhase hI; have := phaseTimeSum_add_eight (by omega : 1 ≤ slotPhase I)
  simp only [phaseLength_apply] at this; have hlt := phaseTimeSum_slotPhase_lt (by omega : 1 ≤ I)
  rw [show slotPhase I + 2 = (slotPhase I + 1) + 1 by omega, pow_succ'] at this; omega
/-- For any horizon `I ≥ 9`, the active phase duration satisfies `T_{a(I)} ≤ 2 I`. -/
theorem phaseLength_slotPhase_le {I : ℕ} (hI : 9 ≤ I) : phaseLength (slotPhase I) ≤ 2 * I := by
  have := two_pow_slotPhase_succ_le hI
  rw [phaseLength_apply, show slotPhase I + 2 = (slotPhase I + 1) + 1 by omega, pow_succ']; omega
/-- For any horizon `I ≥ 9`, the active phase index satisfies `a(I) ≤ log_2(I)`. -/
theorem slotPhase_le_log2 {I : ℕ} (hI : 9 ≤ I) :
    (slotPhase I : ℝ) ≤ Real.log (I : ℝ) / Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h
  have hl := Real.log_le_log (by positivity) (by exact_mod_cast ((Nat.pow_le_pow_right (by norm_num)
    (Nat.le_succ _)).trans (two_pow_slotPhase_succ_le hI)) : (2 : ℝ) ^ slotPhase I ≤ I)
  rw [Real.log_pow] at hl; rwa [le_div_iff₀ (by linarith)]
/-- For any horizon `I ≥ 9`, `∑_{l=1}^{a(I)} T^sum_{l+1} ≤ 4 I`. -/
theorem sum_phaseTimeSum_succ_le {I : ℕ} (hI : 9 ≤ I) :
    ∑ l ∈ Icc 1 (slotPhase I), phaseTimeSum (l + 1) ≤ 4 * I := by
  have hid : ∀ m, (∑ l ∈ Icc 1 m, phaseTimeSum (l + 1)) + 8 * m + 16 = 2 ^ (m + 4) := fun m ↦ by
    induction m with | zero => simp | succ n ih =>
      rw [sum_Icc_succ_top (by omega)]; have h8 := phaseTimeSum_add_eight (by omega : 1 ≤ n + 2)
      simp only [phaseLength_apply, show n + 2 + 2 = n + 4 by omega] at h8
      rw [show n + 1 + 4 = (n + 4) + 1 by omega, pow_succ']; linarith
  have := two_le_slotPhase hI; have h1 := hid (slotPhase I)
  have h2 := phaseTimeSum_add_eight (by omega : 1 ≤ slotPhase I)
  simp only [phaseLength_apply] at h2
  have h3 := phaseTimeSum_slotPhase_lt (by omega : 1 ≤ I)
  rw [show slotPhase I + 4 = (slotPhase I + 2) + 2 by omega, pow_add] at h1; norm_num at h1; omega
/-- For any horizon `I ≥ 9`, `∑_{n=1}^{a(I)} T^sum_n ≤ 4 I`. -/
theorem sum_phaseTimeSum_le {I : ℕ} (hI : 9 ≤ I) :
    ∑ n ∈ Icc 1 (slotPhase I), phaseTimeSum n ≤ 4 * I :=
  (sum_le_sum fun _ hn ↦ phaseTimeSum_mono (mem_Icc.mp hn).1 (by omega)).trans
    (sum_phaseTimeSum_succ_le hI)
private lemma div_mesh_mem {c δ : ℝ} (hc : 0 < c) {l k : ℕ} (hk : k ∈ rateLevels c δ l) :
    (k : ℝ) / phaseMeshSize c δ l ∈ Set.Icc 0 1 :=
  ⟨by positivity, (div_le_one (Nat.cast_pos.mpr (phaseMeshSize_pos hc δ l))).mpr
    (by rw [rateLevels_def] at hk; exact_mod_cast (mem_Icc.mp hk).2)⟩
private lemma pull_mean_congr {Ω₁ Ω₂ : Type*} (c δ : ℝ) {C₁ : ℕ → Ω₁ → ℝ} {C₂ : ℕ → Ω₂ → ℝ}
    (l u : ℕ) {ω₁ : Ω₁} {ω₂ : Ω₂}
    (hC : ∀ τ ∈ Icc 1 u, C₁ (phaseTimeSum l + τ) ω₁ = C₂ (phaseTimeSum l + τ) ω₂) :
    (∀ k, phasedPullCount c δ C₁ l k u ω₁ = phasedPullCount c δ C₂ l k u ω₂) ∧
      (∀ k, phasedEmpMean c δ C₁ l k u ω₁ = phasedEmpMean c δ C₂ l k u ω₂) := by
  suffices h : ∀ m ≤ u, (∀ k, phasedPullCount c δ C₁ l k m ω₁ = phasedPullCount c δ C₂ l k m ω₂)
      ∧ (∀ k, phasedEmpMean c δ C₁ l k m ω₁ = phasedEmpMean c δ C₂ l k m ω₂) from h u le_rfl
  intro m hm; induction m with | zero => simp | succ n ih =>
    obtain ⟨hN, hM⟩ := ih (by omega)
    have hT : phasedSelectedArm c δ C₁ l (n + 1) ω₁ = phasedSelectedArm c δ C₂ l (n + 1) ω₂ := by
      simp only [phasedSelectedArm_succ]; congr 1; ext k; simp [phasedUCB_def, hM k, hN k]
    have hNs k : phasedPullCount c δ C₁ l k (n + 1) ω₁ = phasedPullCount c δ C₂ l k (n + 1) ω₂ :=
      by simp [phasedPullCount_succ, hN k, hT]
    refine ⟨hNs, fun k ↦ ?_⟩; by_cases h0 : phasedPullCount c δ C₁ l k (n + 1) ω₁ = 0
    · simp [phasedEmpMean_of_pullCount_eq_zero _ _ _ h0,
        phasedEmpMean_of_pullCount_eq_zero _ _ _ (hNs k ▸ h0)]
    have h1 := phasedEmpMean_mul_pullCount c δ C₁ l k (n + 1) ω₁
    have h2 : (∑ u ∈ Icc 1 (n + 1), if phasedSelectedArm c δ C₁ l u ω₁ = k then
        phaseArmService c δ C₁ l k u ω₁ else 0) = ∑ u ∈ Icc 1 (n + 1), if
        phasedSelectedArm c δ C₂ l u ω₂ = k then phaseArmService c δ C₂ l k u ω₂ else 0 := by
      rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), ← phasedEmpMean_mul_pullCount,
        ← phasedEmpMean_mul_pullCount, hM k, hN k, hT, phaseArmService_def,
        hC (n + 1) (mem_Icc.mpr ⟨by omega, hm⟩), ← phaseArmService_def]
    rw [h2, ← phasedEmpMean_mul_pullCount, ← hNs k] at h1
    exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr h0) h1
private noncomputable def phaseCapHist (l m : ℕ) : ℕ → (Icc 1 m → ℝ) → ℝ :=
  fun t z ↦ if h : t - phaseTimeSum l ∈ Icc 1 m then z ⟨t - phaseTimeSum l, h⟩ else 0
private lemma meas_phaseCapHist (l m : ℕ) : ∀ τ ∈ Icc 1 m, Measurable (phaseCapHist l m
    (phaseTimeSum l + τ)) := fun τ hτ ↦ (show phaseCapHist l m (phaseTimeSum l + τ) =
  fun z : Icc 1 m → ℝ ↦ z ⟨τ, hτ⟩ by ext z; simp [phaseCapHist, hτ]) ▸ measurable_pi_apply _
private lemma meas_ucb_cap {Ω : Type*} [MeasurableSpace Ω] (c δ : ℝ) {C : ℕ → Ω → ℝ}
    (l m k : ℕ) (hC : ∀ τ ∈ Icc 1 m, Measurable (C (phaseTimeSum l + τ))) :
    Measurable (phasedUCB c δ C l k m) :=
  let ⟨hN, hM⟩ := measurable_phasedPullCount_and_empMean c δ l m hC
  (funext fun _ ↦ phasedUCB_def .. : phasedUCB c δ C l k m = _).symm ▸
    (hM k).add ((measurable_from_nat (f := phasedBonus δ l)).comp (hN k))
private lemma meas_arm_cap {Ω : Type*} [MeasurableSpace Ω] (c δ : ℝ) {C : ℕ → Ω → ℝ}
    (l : ℕ) {u : ℕ} (hu : 1 ≤ u) (hC : ∀ τ ∈ Icc 1 (u - 1), Measurable (C (phaseTimeSum l + τ))) :
    Measurable (phasedSelectedArm c δ C l u) :=
  let ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hu
  hm ▸ (funext fun _ ↦ phasedSelectedArm_succ .. : phasedSelectedArm c δ C l (m + 1) = _).symm ▸
    measurable_selectMaxArm _ fun j _ ↦ meas_ucb_cap c δ l m j
      fun τ hτ ↦ hC τ (mem_Icc.mpr ⟨(mem_Icc.mp hτ).1, by have := (mem_Icc.mp hτ).2; omega⟩)
private lemma indepFun_pre_post_slots {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A C : ℕ → Ω → ℝ} (hch : IsIIDQueueChannel P A C) (m w : ℕ) :
    IndepFun (fun ω (s : Icc 1 m) ↦ (A s.1 ω, C s.1 ω))
      (fun ω (i : Icc 1 w) ↦ (A (m + i.1) ω, C (m + i.1) ω)) P := by
  let f₁ : Icc 1 m ↪ {n : ℕ // 1 ≤ n} := ⟨fun s ↦ ⟨s.1, (mem_Icc.mp s.2).1⟩, fun _ _ h ↦
    Subtype.ext (Subtype.mk.inj h)⟩
  let f₂ : Icc 1 w ↪ {n : ℕ // 1 ≤ n} := ⟨fun i ↦ ⟨m + i.1, by have := (mem_Icc.mp i.2).1; omega⟩,
    fun _ _ h ↦ Subtype.ext (by have := congrArg Subtype.val h; dsimp at this; omega)⟩
  have hdisj : Disjoint ((Icc 1 m).attach.map f₁) ((Icc 1 w).attach.map f₂) := disjoint_left.mpr
    fun _ h1 h2 ↦ by
      simp only [mem_map, mem_attach, true_and] at h1 h2
      rcases h1 with ⟨⟨s, hs⟩, rfl⟩; rcases h2 with ⟨⟨i, hi⟩, hxi⟩
      have hvs : (f₁ ⟨s, hs⟩).1 = s := rfl; have hvi : (f₂ ⟨i, hi⟩).1 = m + i := rfl
      have hv := congrArg Subtype.val hxi; have := (mem_Icc.mp hs).2
      have := (mem_Icc.mp hi).1; omega
  exact (hch.iIndepFun_slots.indepFun_finset _ _ hdisj fun t ↦
    (hch.measurable_arrival t.1 t.2).prodMk (hch.measurable_capacity t.1 t.2)).comp
    (measurable_pi_iff.mpr fun s ↦ measurable_pi_apply ⟨f₁ s, mem_map.mpr ⟨s, mem_attach _ s, rfl⟩⟩)
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply ⟨f₂ i, mem_map.mpr ⟨i, mem_attach _ i, rfl⟩⟩)
private lemma phased_arm_pos_pull_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} (hch : IsIIDQueueChannel P A C)
    {c δ d M : ℝ} (hc : 0 < c) (l : ℕ) {u k : ℕ} (hu : u ∈ Icc 1 (phaseLength l))
    (hk : k ∈ rateLevels c δ l) (hd : 2 ≤ d) (hM : 1 ≤ M) (upper : Bool) :
    P.real {ω | 1 ≤ phasedPullCount c δ C l k u ω ∧ Real.sqrt (d * Real.log (M * ((u : ℝ) + 1)) /
      (2 * (max 1 (phasedPullCount c δ C l k u ω) : ℝ))) < (if upper then
        phaseArmMean P c δ C l k - phasedEmpMean c δ C l k u ω else
        phasedEmpMean c δ C l k u ω - phaseArmMean P c δ C l k)} ≤
      1 / (M ^ d * ((u : ℝ) + 1) ^ (d - 2)) := by
  obtain ⟨hu1, _⟩ := mem_Icc.mp hu; let Z := fun τ ω ↦ C (phaseTimeSum l + τ) ω
  let f := channelService ((k : ℝ) / phaseMeshSize c δ l); let μ := phaseArmMean P c δ C l k
  let N := phasedPullCount c δ C l k u; let K := phasedSelectedArm c δ C l
  let pred : ∀ m : ℕ, (Icc 1 m → ℝ) → Bool :=
    fun m z ↦ decide (phasedSelectedArm c δ (phaseCapHist l m) l (m + 1) z = k)
  have hZi : iIndepFun (fun τ : Icc 1 u ↦ Z τ.1) P := (hch.iIndepFun_slots.precomp
    (g := fun τ : Icc 1 u ↦ (⟨phaseTimeSum l + τ.1, by have := (mem_Icc.mp τ.2).1; omega⟩ :
      {n : ℕ // 1 ≤ n})) fun _ _ h ↦ Subtype.ext (by
        have := congrArg Subtype.val h; dsimp at this; omega)).comp (fun _ p ↦ p.2) fun _ ↦
    measurable_snd
  have hMu2 : 2 ≤ M * ((u : ℝ) + 1) := by
    have hu_r : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
    nlinarith
  let cfn : ℕ → ℝ := fun n ↦ Real.sqrt (d * Real.log (M * ((u : ℝ) + 1)) / (2 * n))
  let As : ℕ → Set Ω := fun n ↦ {ω | (∑ τ ∈ Icc 1 u, if pred (τ - 1) (fun i ↦ Z i.1 ω) = true
    then 1 else 0) = n ∧ (n : ℝ) * cfn n ≤ ∑ τ ∈ Icc 1 u, if pred (τ - 1) (fun i ↦ Z i.1 ω) = true
      then (if upper then μ - f (Z τ ω) else f (Z τ ω) - μ) else 0}
  have hsub : {ω | 1 ≤ N ω ∧ Real.sqrt (d * Real.log (M * ((u : ℝ) + 1)) /
      (2 * (max 1 (N ω) : ℝ))) < (if upper then μ - phasedEmpMean c δ C l k u ω else
        phasedEmpMean c δ C l k u ω - μ)} ⊆ ⋃ n ∈ Icc 1 u, As n := fun ω ⟨hpos, hω⟩ ↦ by
    have hle : N ω ≤ u := (phasedPullCount_eq_sum c δ C l k u ω ▸ sum_le_sum fun _ _ ↦
      show (if K _ ω = k then 1 else 0) ≤ 1 by split_ifs <;> omega).trans_eq (by simp)
    refine Set.mem_iUnion₂.mpr ⟨N ω, mem_Icc.mpr ⟨hpos, hle⟩, ?_⟩
    have hpr : ∀ τ ∈ Icc 1 u, (pred (τ - 1) (fun i ↦ Z i.1 ω) = true) ↔ K τ ω = k := fun τ hτ ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (mem_Icc.mp hτ).1
      have hc := pull_mean_congr c δ l m (C₁ := phaseCapHist l m) (C₂ := C)
        (ω₁ := fun i : Icc 1 m ↦ Z i.1 ω) (ω₂ := ω) (fun _ h ↦ by simp [phaseCapHist, h, Z])
      dsimp [pred, K]; simp only [decide_eq_true_eq, phasedSelectedArm_succ]
      rw [show (fun j ↦ phasedUCB c δ (phaseCapHist l m) l j m _) = fun j ↦
        phasedUCB c δ C l j m ω from funext fun j ↦ by simp [phasedUCB_def, hc.2, hc.1]]
    change Real.sqrt (d * Real.log (M * ((u : ℝ) + 1)) / (2 * max (1 : ℝ) (N ω))) < _ at hω
    rw [max_eq_right (by exact_mod_cast hpos)] at hω
    have hcr : (∑ τ ∈ Icc 1 u, if K τ ω = k then (1 : ℝ) else 0) = N ω := by
      exact_mod_cast (phasedPullCount_eq_sum c δ C l k u ω).symm
    refine ⟨(sum_congr rfl fun τ hτ ↦ by simp [hpr τ hτ, K]).trans (phasedPullCount_eq_sum c δ C
      l k u ω).symm, (mul_lt_mul_of_pos_left hω (Nat.cast_pos.mpr hpos)).le.trans_eq ?_⟩
    cases upper <;> (
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [mul_sub, mul_comm (N ω : ℝ) (phasedEmpMean ..),
        phasedEmpMean_mul_pullCount, ← hcr, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun τ hτ ↦ ?_; by_cases hkq : K τ ω = k
      · simp [(hpr τ hτ).mpr hkq, hkq, show phasedSelectedArm c δ C l τ ω = k from hkq, f, Z,
          phaseArmService_def]
      · simp [hkq, show phasedSelectedArm c δ C l τ ω ≠ k from hkq,
          Bool.eq_false_iff.mpr (mt (hpr τ hτ).mp hkq)])
  have hbn : ∀ n ∈ Icc 1 u, P.real (As n) ≤ 1 / (M ^ d * ((u : ℝ) + 1) ^ d) := fun n hn ↦ by
    have hnp : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (mem_Icc.mp hn).1; omega)
    have hpm : ∀ m < u, Measurable (pred m) := fun m _ ↦ (measurable_of_countable (f := fun a : ℕ ↦
      decide (a = k))).comp (meas_arm_cap c δ l (Nat.succ_pos m) fun τ h ↦
        meas_phaseCapHist l m τ (by simpa using h))
    have hZm : ∀ τ ∈ Icc 1 u, Measurable (Z τ) :=
      fun _ hτ ↦ hch.measurable_capacity _ (by have := (mem_Icc.mp hτ).1; omega)
    have hμ : ∀ τ ∈ Icc 1 u, ∫ ω, f (Z τ ω) ∂P = μ := fun _ hτ ↦
      (integral_channelService_eq_meanService hch (by have := (mem_Icc.mp hτ).1; omega)).trans
        (phaseArmMean_def ..).symm
    have hfm := measurable_channelService (measurable_const (a := (k : ℝ) / phaseMeshSize c δ l))
      measurable_id
    have hfi := channelService_mem_Icc (div_mesh_mem hc hk)
    have hhf : P.real (As n) ≤ Real.exp (-2 * (n : ℝ) * (cfn n) ^ 2) := by
      cases upper
      · simpa [As, f] using measureReal_predictable_pull_ge_le hZm hZi hfm hfi hμ hpm n
          (Real.sqrt_nonneg _)
      · simpa [As, f] using measureReal_predictable_pull_le_le hZm hZi hfm hfi hμ hpm n
          (Real.sqrt_nonneg _)
    refine hhf.trans_eq ?_; dsimp [cfn]
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))
        (by positivity)), show -2 * (n : ℝ) * (d * Real.log (M * ((u : ℝ) + 1)) / (2 * n)) =
        -(Real.log (M * ((u : ℝ) + 1)) * d) by field_simp, Real.exp_neg,
      ← Real.rpow_def_of_pos (by linarith), Real.mul_rpow (by linarith) (by positivity), one_div]
  have hup : (0 : ℝ) < (u : ℝ) + 1 := by positivity
  calc P.real {ω | 1 ≤ N ω ∧ _ < _} ≤ ∑ n ∈ Icc 1 u, P.real (As n) :=
      (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ (u : ℝ) / (M ^ d * ((u : ℝ) + 1) ^ d) :=
      (sum_le_sum hbn).trans_eq (by simp [sum_const, nsmul_eq_mul, div_eq_mul_inv])
    _ ≤ ((u : ℝ) + 1) ^ (2 : ℝ) / (M ^ d * ((u : ℝ) + 1) ^ d) := div_le_div_of_nonneg_right
        (by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith)
        (by positivity)
    _ = 1 / (M ^ d * ((u : ℝ) + 1) ^ (d - 2)) := by
        rw [show ((u : ℝ) + 1) ^ d = ((u : ℝ) + 1) ^ (d - 2) * ((u : ℝ) + 1) ^ (2 : ℝ) by
          rw [← Real.rpow_add hup]; congr 1; ring]
        have := (Real.rpow_pos_of_pos hup 2).ne'
        have : M ^ d * ((u : ℝ) + 1) ^ (d - 2) ≠ 0 := by positivity
        field_simp
/-- Repaired upper-tail concentration bound for an intra-phase rate level when
`2 ≤ d log(M (u + 1))`. -/
theorem measureReal_phased_arm_upper_bad_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} (hch : IsIIDQueueChannel P A C)
    {C_param δ d_param M : ℝ} (hC : 0 < C_param) (l : ℕ) {u k : ℕ}
    (hu : u ∈ Icc 1 (phaseLength l)) (hk : k ∈ rateLevels C_param δ l)
    (hd : 2 ≤ d_param) (hM : 1 ≤ M) (hlog : 2 ≤ d_param * Real.log (M * ((u : ℝ) + 1))) :
    P.real {ω | phasedEmpMean C_param δ C l k u ω + Real.sqrt (d_param * Real.log
      (M * ((u : ℝ) + 1)) / (2 * (max 1 (phasedPullCount C_param δ C l k u ω) : ℝ))) <
      phaseArmMean P C_param δ C l k} ≤ 1 / (M ^ d_param * ((u : ℝ) + 1) ^ (d_param - 2)) := by
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans
    (phased_arm_pos_pull_le hch hC l hu hk hd hM true)
  by_cases hn0 : phasedPullCount C_param δ C l k u ω = 0
  · exfalso; have := phasedEmpMean_of_pullCount_eq_zero C_param δ C hn0
    have := (phaseArmMean_def P C_param δ C l k) ▸ (meanService_mem_Icc P C (div_mesh_mem hC hk)).2
    have hsq : 1 ≤ Real.sqrt (d_param * Real.log (M * ((u : ℝ) + 1)) / (2 * (max 1
        (phasedPullCount C_param δ C l k u ω) : ℝ))) := by
      simp only [hn0, Nat.cast_zero, max_eq_left zero_le_one, mul_one]
      rw [Real.le_sqrt zero_le_one (by linarith), one_pow]; linarith
    change phasedEmpMean C_param δ C l k u ω + _ < _ at hω; linarith
  exact ⟨Nat.one_le_iff_ne_zero.mpr hn0, by
    change _ + _ < _ at hω; simp only [↓reduceIte]; linarith⟩
/-- Lower-tail concentration bound for an intra-phase rate level. -/
theorem measureReal_phased_arm_lower_bad_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} (hch : IsIIDQueueChannel P A C)
    {C_param δ d_param M : ℝ} (hC : 0 < C_param) (l : ℕ) {u k : ℕ}
    (hu : u ∈ Icc 1 (phaseLength l)) (hk : k ∈ rateLevels C_param δ l)
    (hd : 2 ≤ d_param) (hM : 1 ≤ M) :
    P.real {ω | phaseArmMean P C_param δ C l k < phasedEmpMean C_param δ C l k u ω -
      Real.sqrt (d_param * Real.log (M * ((u : ℝ) + 1)) /
        (2 * (max 1 (phasedPullCount C_param δ C l k u ω) : ℝ)))} ≤
      1 / (M ^ d_param * ((u : ℝ) + 1) ^ (d_param - 2)) := by
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans
    (phased_arm_pos_pull_le hch hC l hu hk hd hM false)
  by_cases hn0 : phasedPullCount C_param δ C l k u ω = 0
  · exfalso; have := phasedEmpMean_of_pullCount_eq_zero C_param δ C hn0
    have := (phaseArmMean_def P C_param δ C l k) ▸ meanService_nonneg P C (by positivity)
    change _ < phasedEmpMean C_param δ C l k u ω - _ at hω; linarith [Real.sqrt_nonneg (d_param *
      Real.log (M * ((u : ℝ) + 1)) / (2 * (max 1 (phasedPullCount C_param δ C l k u ω) : ℝ)))]
  exact ⟨Nat.one_le_iff_ne_zero.mpr hn0,
    by change _ < _ - _ at hω; simp only [Bool.false_eq_true, ↓reduceIte]; linarith⟩
/-- Concrete i.i.d. queue-channel instance with positive capacity slack where `d = 2`,
`M = 11 / 10 ≥ 1`, `l ≥ b`, and `u = 1 ∈ {1, ..., T_l}`, yet an unpulled arm `k ∈ 𝒦_l` violates
the unamended upper-tail bound because `d log(M (u + 1)) < 2`. -/
theorem counterexample_good_event_lemma :
    let P : Measure Unit := Measure.dirac ()
    let A : ℕ → Unit → ℝ := fun _ _ ↦ 0; let C : ℕ → Unit → ℝ := fun _ _ ↦ 1
    let ε : ℝ := 1 / 2; let C_param : ℝ := 9 / 10; let δ : ℝ := 1 / 10; let γ : ℝ := 2
    let l : ℕ := 8; let u : ℕ := 1; let d_param : ℝ := 2; let M : ℝ := 11 / 10
    IsProbabilityMeasure P ∧ IsIIDQueueChannel P A C ∧ HasCapacitySlack P A C ε ∧
      0 < C_param ∧ C_param < 1 ∧ 0 < δ ∧ δ < 1 / 2 ∧ 1 < γ ∧
      stablePhase C_param δ γ ε ≤ l ∧ u ∈ Icc 1 (phaseLength l) ∧ 2 ≤ d_param ∧ 1 ≤ M ∧
      ∃ k ∈ rateLevels C_param δ l,
        1 / (M ^ d_param * ((u : ℝ) + 1) ^ (d_param - 2)) <
          P.real {ω | phasedEmpMean C_param δ C l k u ω +
            Real.sqrt (d_param * Real.log (M * ((u : ℝ) + 1)) /
              (2 * (max 1 (phasedPullCount C_param δ C l k u ω) : ℝ))) <
            phaseArmMean P C_param δ C l k} := by
  dsimp only; let P : Measure Unit := Measure.dirac (); let A : ℕ → Unit → ℝ := fun _ _ ↦ 0
  let C : ℕ → Unit → ℝ := fun _ _ ↦ 1
  have hch : IsIIDQueueChannel P A C := ⟨fun _ _ ↦ measurable_const, fun _ _ ↦ measurable_const,
    fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ _ ↦ ⟨zero_le_one, le_rfl⟩,
    fun _ _ ↦ indepFun_const_left 0 _, iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S s _ ↦
      by by_cases h : ∀ i ∈ S, ((0 : ℝ), (1 : ℝ)) ∈ s i
         · have hu : ∀ i ∈ S, (fun ω : Unit ↦ (A i.1 ω, C i.1 ω)) ⁻¹' s i = Set.univ :=
             fun i hi ↦ Set.eq_univ_iff_forall.mpr fun _ ↦ h i hi
           rw [show (⋂ i ∈ S, (fun ω : Unit ↦ (A i.1 ω, C i.1 ω)) ⁻¹' s i) = Set.univ from
             Set.eq_univ_iff_forall.mpr fun ω ↦ Set.mem_iInter₂.mpr fun i hi ↦
               (hu i hi ▸ Set.mem_univ ω), show P Set.univ = 1 by simp [P]]
           rw [prod_eq_one fun i hi ↦ by simp [hu i hi, P]]
         · push Not at h; obtain ⟨i₀, hi₀, hn⟩ := h
           rw [show (⋂ i ∈ S, (fun ω : Unit ↦ (A i.1 ω, C i.1 ω)) ⁻¹' s i) = ∅ from
             Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ hn (Set.mem_iInter₂.mp hx i₀ hi₀),
             measure_empty, eq_comm]
           exact prod_eq_zero hi₀ (by
             rw [show (fun ω : Unit ↦ (A i₀.1 ω, C i₀.1 ω)) ⁻¹' s i₀ = ∅ from
               Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ hn hx, measure_empty]),
    fun _ _ ↦ IdentDistrib.refl measurable_const.aemeasurable,
    fun _ _ ↦ IdentDistrib.refl measurable_const.aemeasurable⟩
  have hC1 : P.real {ω : Unit | 1 ≤ C 1 ω} = 1 := by simp [P, C]
  have hsl : HasCapacitySlack P A C (1 / 2) := (hasCapacitySlack_iff ..).mpr ⟨by norm_num, 1,
    ⟨zero_le_one, le_rfl⟩, fun r hr ↦ by rw [meanService_def, meanService_def, hC1, mul_one]; exact
      (mul_le_of_le_one_right hr.1 measureReal_le_one).trans hr.2,
    by rw [arrivalRate_def, meanService_def, hC1]; simp [A]; norm_num⟩
  have hm8 : phaseMeshSize (9 / 10) (1 / 10) 8 = 15 := by
    rw [phaseMeshSize_def, phaseLength_apply, show ((2 ^ (8 + 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - 1 / 10)
      = 16 by rw [show ((2 ^ (8 + 2) : ℕ) : ℝ) = (2 : ℝ) ^ (10 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]; norm_num, Nat.ceil_eq_iff (by omega)]; norm_num
  have hst : stablePhase (9 / 10) (1 / 10) 2 (1 / 2) ≤ 8 := by
    by_contra h; push Not at h
    have := phaseMeshSize_lt_of_lt_stablePhase (by norm_num) (by norm_num) (by omega) h
    rw [hm8] at this; norm_num at this
  let k : ℕ := if phasedSelectedArm (9 / 10) (1 / 10) C 8 1 () = 15 then 14 else 15
  have hp0 : phasedPullCount (9 / 10) (1 / 10) C 8 k 1 () = 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, phasedPullCount_succ, phasedPullCount_zero,
      ite_eq_right_iff.mpr fun h ↦ by dsimp [k] at h; split_ifs at h <;> omega]
  have hmge : (14 : ℝ) / 15 ≤ phaseArmMean P (9 / 10) (1 / 10) C 8 k := by
    rw [phaseArmMean_def, meanService_def, hm8, show {ω : Unit | (k : ℝ) / ((15 : ℕ) : ℝ) ≤ C 1 ω}
      = Set.univ from Set.eq_univ_iff_forall.mpr fun _ ↦ by dsimp [k]; split_ifs <;> norm_num,
      show P.real Set.univ = 1 by simp [P], mul_one]; dsimp [k]; split_ifs <;> norm_num
  have hlog : Real.log ((11 : ℝ) / 10 * ((1 : ℝ) + 1)) < 4 / 5 := by
    have he := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 5
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.factorial_zero, Nat.cast_one,
      div_one, one_pow, Nat.factorial_succ, mul_one] at he
    have hl := Real.log_lt_log (by positivity) ((show ((11 : ℝ) / 5) ^ 5 < (27 / 10) ^ 4 by
      norm_num).trans ((pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)).trans_eq
        (by rw [← Real.exp_nat_mul]; norm_num : (Real.exp 1) ^ 4 = Real.exp 4)))
    rw [Real.log_pow, Real.log_exp] at hl; nlinarith
  have hev : {ω : Unit | phasedEmpMean (9 / 10) (1 / 10) C 8 k 1 ω + Real.sqrt (2 * Real.log
      ((11 : ℝ) / 10 * (((1 : ℕ) : ℝ) + 1)) / (2 * (max 1 (phasedPullCount (9 / 10) (1 / 10) C 8
      k 1 ω) : ℝ))) < phaseArmMean P (9 / 10) (1 / 10) C 8 k} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun ω ↦ by
      cases ω; change phasedEmpMean _ _ C 8 k 1 () + _ < _
      rw [hp0, phasedEmpMean_of_pullCount_eq_zero _ _ C hp0, zero_add]
      simp only [Nat.cast_zero, max_eq_left zero_le_one, Nat.cast_one]
      exact ((Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)).trans_le hmge
  refine ⟨inferInstance, hch, hsl, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hst, mem_Icc.mpr ⟨le_rfl, by simp [phaseLength_apply]⟩, le_rfl, by norm_num, k, (by
      rw [rateLevels_def, hm8]; dsimp [k]; split_ifs <;> exact mem_Icc.mpr (by omega)),
    (by change _ < P.real _; rw [hev, show P.real Set.univ = 1 by simp [P]]; norm_num)⟩
private lemma meas_goodEvent_ch {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A C : ℕ → Ω → ℝ} (hch : IsIIDQueueChannel P A C) (c δ : ℝ) (l u : ℕ) :
    MeasurableSet (phasedGoodEvent P c δ C l u) := measurableSet_phasedGoodEvent P c δ l u
  fun _ hτ ↦ hch.measurable_capacity _ (by have := (mem_Icc.mp hτ).1; omega)
/-- The intra-phase concentration event `𝒢_l(u)` is independent of every measurable event in the
pre-phase arrival and capacity history up to slot `T^sum_l`. -/
theorem indepSet_phasedGoodEvent_prePhase {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} (hch : IsIIDQueueChannel P A C)
    (C_param δ : ℝ) (l u : ℕ) {E : Set (Icc 1 (phaseTimeSum l) → ℝ × ℝ)} (hE : MeasurableSet E) :
    IndepSet (phasedGoodEvent P C_param δ C l u)
      ((fun ω (t : Icc 1 (phaseTimeSum l)) ↦ (A t.1 ω, C t.1 ω)) ⁻¹' E) P := by
  let c := C_param; let G_h : Set (Icc 1 u → ℝ) := ⋂ k ∈ rateLevels c δ l, {z : Icc 1 u → ℝ |
    phasedUCB c δ (phaseCapHist l u) l k u z - 2 * phasedBonus δ l
      (phasedPullCount c δ (phaseCapHist l u) l k u z) ≤ phaseArmMean P c δ C l k ∧
    phaseArmMean P c δ C l k ≤ phasedUCB c δ (phaseCapHist l u) l k u z}
  have hCm := meas_phaseCapHist l u
  obtain ⟨hNm, _⟩ := measurable_phasedPullCount_and_empMean c δ l u hCm
  have hGm : MeasurableSet G_h := measurableSet_biInter (rateLevels c δ l) fun k _ ↦ by
    have hU := meas_ucb_cap c δ l u k hCm
    exact (measurableSet_le (hU.sub (((measurable_from_nat (f := phasedBonus δ l)).comp
      (hNm k)).const_mul 2)) measurable_const).inter (measurableSet_le measurable_const hU)
  have hGpre : (fun ω (i : Icc 1 u) ↦ C (phaseTimeSum l + i.1) ω) ⁻¹' G_h =
      phasedGoodEvent P c δ C l u := by
    ext ω; simp only [G_h, Set.mem_preimage, Set.mem_iInter, mem_phasedGoodEvent_iff]
    have hc := pull_mean_congr c δ l u (C₁ := phaseCapHist l u) (C₂ := C)
      (ω₁ := fun i : Icc 1 u ↦ C (phaseTimeSum l + i.1) ω) (ω₂ := ω)
      fun _ h ↦ by simp [phaseCapHist, h]
    exact forall₂_congr fun k _ ↦ by rw [Set.mem_ofPred_eq]; simp [phasedUCB_def, hc.2 k, hc.1 k]
  rw [indepSet_iff_measure_inter_eq_mul (meas_goodEvent_ch hch c δ l u) ((measurable_pi_iff.mpr
    fun t ↦ (hch.measurable_arrival t.1 (mem_Icc.mp t.2).1).prodMk
      (hch.measurable_capacity t.1 (mem_Icc.mp t.2).1)) hE) P]
  simpa [Function.comp_def, hGpre] using ((indepFun_pre_post_slots hch (phaseTimeSum l)
    u).symm.comp (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
    measurable_id).measure_inter_preimage_eq_mul G_h E hGm hE
/-- For `C ∈ (0, 1]`, `δ < 1 / 2`, `l ≥ 1`, and `u ≤ T_l - 1`, `ℙ(𝒢_l(u)ᶜ) ≤ 4 / T_l`. -/
theorem measureReal_compl_phasedGoodEvent_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} (hch : IsIIDQueueChannel P A C)
    {C_param δ : ℝ} (hC0 : 0 < C_param) (hC1 : C_param ≤ 1) (hδ : δ < 1 / 2)
    {l u : ℕ} (hl : 1 ≤ l) (hu : u ≤ phaseLength l - 1) :
    P.real (phasedGoodEvent P C_param δ C l u)ᶜ ≤ 4 / (phaseLength l : ℝ) := by
  have hT8 := phaseLength_ge_eight hl; have hTp : (0 : ℝ) < phaseLength l := by positivity
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at this; linarith
  rcases Nat.eq_zero_or_pos u with rfl | hu_pos
  · have hemp : (phasedGoodEvent P C_param δ C l 0)ᶜ = ∅ := by
      ext ω; simp only [Set.mem_compl_iff, mem_phasedGoodEvent_iff, Set.mem_empty_iff_false,
        iff_false, not_not]; intro k hk; rw [phasedUCB_zero, phasedPullCount_zero]
      have hlog8 : 3 * Real.log 2 ≤ Real.log (phaseLength l : ℝ) := by
        simpa [Real.log_pow] using Real.log_le_log (by norm_num)
          (by exact_mod_cast hT8 : (2 : ℝ) ^ 3 ≤ phaseLength l)
      have hbon : 1 ≤ phasedBonus δ l 0 := by
        rw [phasedBonus_def]; simp only [Nat.cast_zero, max_eq_left zero_le_one, mul_one]
        rw [Real.le_sqrt zero_le_one (by nlinarith), one_pow, one_le_div (by positivity)]; nlinarith
      have hμ := meanService_mem_Icc P C (div_mesh_mem hC0 hk)
      rw [phaseArmMean_def]; exact ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
    rw [hemp, measureReal_empty]; positivity
  let M : ℝ := (phaseLength l : ℝ) ^ ((3 : ℝ) / 4 - δ / 2)
  have hM1 : 1 ≤ M :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ phaseLength l)) (by linarith)
  have hlog_cond : 2 ≤ 2 * Real.log (M * ((u : ℝ) + 1)) := by
    have hu2 : (2 : ℝ) ≤ (u : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hu_pos
    have h8le : (8 : ℝ) ^ ((1 : ℝ) / 2) ≤ M :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) (by linarith)).trans
        (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 8) (by exact_mod_cast hT8) (by linarith))
    have h := Real.log_le_log (Real.rpow_pos_of_pos zero_lt_two _)
      (show (2 : ℝ) ^ ((5 : ℝ) / 2) ≤ M * ((u : ℝ) + 1) by
        rw [show (2 : ℝ) ^ ((5 : ℝ) / 2) = 2 * (8 : ℝ) ^ ((1 : ℝ) / 2) by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_one_add' (by norm_num) (by norm_num)]; norm_num]
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 8) ((1 : ℝ) / 2)])
    rw [Real.log_rpow zero_lt_two] at h; nlinarith
  have hMu_le : M * ((u : ℝ) + 1) ≤ (phaseLength l : ℝ) ^ ((7 - 2 * δ) / 4) :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : u + 1 ≤ phaseLength l) :
      (u : ℝ) + 1 ≤ phaseLength l) (by linarith)).trans_eq
      (by dsimp [M]; rw [← Real.rpow_add_one hTp.ne']; congr 1; ring)
  let bUp k : Set Ω := {ω | phasedEmpMean C_param δ C l k u ω + Real.sqrt (2 * Real.log (M *
    ((u : ℝ) + 1)) / (2 * (max 1 (phasedPullCount C_param δ C l k u ω) : ℝ))) <
    phaseArmMean P C_param δ C l k}
  let bLo k : Set Ω := {ω | phaseArmMean P C_param δ C l k < phasedEmpMean C_param δ C l k u ω -
    Real.sqrt (2 * Real.log (M * ((u : ℝ) + 1)) /
      (2 * (max 1 (phasedPullCount C_param δ C l k u ω) : ℝ)))}
  have hsub : (phasedGoodEvent P C_param δ C l u)ᶜ ⊆
      ⋃ k ∈ rateLevels C_param δ l, (bUp k ∪ bLo k) := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, mem_phasedGoodEvent_iff, not_forall] at hω
    obtain ⟨k, hk, hnot⟩ := hω; refine Set.mem_iUnion₂.mpr ⟨k, hk, ?_⟩
    let n := phasedPullCount C_param δ C l k u ω
    have hl1 := Real.log_le_log (by positivity) hMu_le; rw [Real.log_rpow hTp] at hl1
    have hrad : Real.sqrt (2 * Real.log (M * ((u : ℝ) + 1)) / (2 * (max 1 n : ℝ))) ≤
        phasedBonus δ l n := by
      rw [phasedBonus_def]; refine Real.sqrt_le_sqrt ?_
      rw [show 2 * Real.log (M * ((u : ℝ) + 1)) / (2 * (max 1 n : ℝ)) =
          Real.log (M * ((u : ℝ) + 1)) / (max 1 n : ℝ) by field_simp,
        show (7 - 2 * δ) * Real.log (phaseLength l : ℝ) / (4 * (max 1 n : ℝ)) =
          ((7 - 2 * δ) / 4 * Real.log (phaseLength l : ℝ)) / (max 1 n : ℝ) by ring]
      exact div_le_div_of_nonneg_right hl1 (by positivity)
    rw [phasedUCB_def] at hnot
    by_cases hl : phasedEmpMean C_param δ C l k u ω + phasedBonus δ l n - 2 * phasedBonus δ l n ≤
        phaseArmMean P C_param δ C l k
    · exact Or.inl (by dsimp [bUp]; by_contra hc; exact hnot ⟨hl, by linarith⟩)
    · exact Or.inr (by dsimp [bLo]; linarith)
  have hM_sq : M ^ (2 : ℝ) * ((u : ℝ) + 1) ^ ((2 : ℝ) - 2) =
      (phaseLength l : ℝ) ^ ((3 : ℝ) / 2 - δ) := by
    dsimp [M]; rw [sub_self, Real.rpow_zero, mul_one, ← Real.rpow_mul hTp.le]; congr 1; ring
  have hterm : ∀ k ∈ rateLevels C_param δ l,
      P.real (bUp k ∪ bLo k) ≤ 2 / (phaseLength l : ℝ) ^ ((3 : ℝ) / 2 - δ) := fun k hk ↦
    (measureReal_union_le _ _).trans (by
      have h1 := measureReal_phased_arm_upper_bad_le hch hC0 l (mem_Icc.mpr ⟨hu_pos, by omega⟩)
        hk le_rfl hM1 hlog_cond
      have h2 := measureReal_phased_arm_lower_bad_le hch hC0 l (mem_Icc.mpr ⟨hu_pos, by omega⟩)
        hk le_rfl hM1
      rw [hM_sq] at h1 h2; exact (add_le_add h1 h2).trans_eq (by ring))
  have hd_le : (phaseMeshSize C_param δ l : ℝ) ≤ 2 * (phaseLength l : ℝ) ^ ((1 : ℝ) / 2 - δ) := by
    rw [phaseMeshSize_def]
    have := Nat.ceil_lt_add_one (mul_nonneg hC0.le (Real.rpow_nonneg hTp.le ((1 : ℝ) / 2 - δ)))
    have := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ phaseLength l) :
      (1 : ℝ) ≤ phaseLength l) (by linarith : 0 ≤ (1 : ℝ) / 2 - δ)
    have hCl := mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hTp.le ((1 : ℝ) / 2 - δ))
    rw [one_mul] at hCl; linarith
  have hcard : (rateLevels C_param δ l).card = phaseMeshSize C_param δ l := by
    rw [rateLevels_def, Nat.card_Icc]; have := phaseMeshSize_pos hC0 δ l; omega
  calc P.real (phasedGoodEvent P C_param δ C l u)ᶜ ≤
        ∑ k ∈ rateLevels C_param δ l, P.real (bUp k ∪ bLo k) :=
      (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ 2 * (phaseLength l : ℝ) ^ ((1 : ℝ) / 2 - δ) *
        (2 / (phaseLength l : ℝ) ^ ((3 : ℝ) / 2 - δ)) :=
      (sum_le_sum hterm).trans (by
        simp only [sum_const, hcard, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hd_le (by positivity))
    _ = 4 / (phaseLength l : ℝ) := by
      rw [show (3 : ℝ) / 2 - δ = ((1 : ℝ) / 2 - δ) + 1 by ring, Real.rpow_add hTp, Real.rpow_one]
      have := (Real.rpow_pos_of_pos hTp ((1 : ℝ) / 2 - δ)).ne'; have := hTp.ne'; field_simp; ring
private lemma meas_queue {Ω : Type*} [MeasurableSpace Ω] (c δ : ℝ) {A C : ℕ → Ω → ℝ} (t : ℕ)
    (hA : ∀ s, 1 ≤ s → s < t → Measurable (A s)) (hC : ∀ s, 1 ≤ s → s < t → Measurable (C s)) :
    Measurable (phasedQueue c δ A C t) := by
  rw [phasedQueue_def, queueBacklog_def]; refine measurable_discreteQueueBacklog t hA fun s hs hlt ↦
    measurable_channelService ?_ (hC s hs hlt)
  let l := slotPhase s; let u := s - phaseTimeSum l; have hl1 := slotPhase_pos hs
  have hlt_s := phaseTimeSum_slotPhase_lt hs; have hu1 : 1 ≤ u := Nat.sub_pos_of_lt hlt_s
  have hle_s := le_phaseTimeSum_slotPhase_succ hs; rw [phaseTimeSum_succ hl1] at hle_s
  rw [show phasedRate c δ C s = fun ω ↦ (phasedSelectedArm c δ C l u ω : ℝ) / (phaseMeshSize c δ l
      : ℝ) from funext fun _ ↦ by rw [← Nat.add_sub_cancel' hlt_s.le, phasedRate_phaseTimeSum_add c
      δ C hl1 hu1 (Nat.sub_le_of_le_add (by rwa [add_comm]))]]
  exact ((measurable_of_countable _).comp (meas_arm_cap c δ l hu1
    fun _ hτ ↦ by have := mem_Icc.mp hτ; exact hC _ (by omega) (by omega))).div measurable_const
/-- Measurability of the phased UCB queue backlog at any slot `t`. -/
theorem measurable_phasedQueue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A C : ℕ → Ω → ℝ} (hch : IsIIDQueueChannel P A C) (C_param δ : ℝ) (t : ℕ) :
    Measurable (phasedQueue C_param δ A C t) := meas_queue C_param δ t
  (fun s hs _ ↦ hch.measurable_arrival s hs) (fun s hs _ ↦ hch.measurable_capacity s hs)
private lemma queue_le_sub_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A C : ℕ → Ω → ℝ} (hch : IsIIDQueueChannel P A C) (c δ : ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    phasedQueue c δ A C t ω ≤ (t : ℝ) - 1 := (phasedQueue_def c δ A C) ▸ queueBacklog_le_sub_one
  (fun s hs ω' ↦ (hch.arrival_mem_Icc s hs ω').2) (fun s _ ω' ↦ phasedRate_nonneg _ _ C s ω') ht ω
private lemma int_queue_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A C : ℕ → Ω → ℝ} (hch : IsIIDQueueChannel P A C) (c δ : ℝ) {t : ℕ} (ht : 1 ≤ t) {g : Ω → ℝ}
    (hgm : Measurable g) {B : ℝ} (hb : ∀ ω, |g ω| ≤ B) :
    Integrable (fun ω ↦ phasedQueue c δ A C t ω * g ω) P :=
  Integrable.of_mem_Icc (-((t : ℝ) * B)) ((t : ℝ) * B)
    ((measurable_phasedQueue hch c δ t).mul hgm).aemeasurable
    (Filter.Eventually.of_forall fun ω ↦ abs_le.mp <| by
      rw [abs_mul, abs_of_nonneg (phasedQueue_nonneg c δ A C t ω)]
      exact mul_le_mul (by linarith [queue_le_sub_one hch c δ ht ω]) (hb ω) (abs_nonneg _)
        (Nat.cast_nonneg t))
private lemma meas_arm_ch {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A C : ℕ → Ω → ℝ}
    (hch : IsIIDQueueChannel P A C) (c δ : ℝ) (l : ℕ) {u : ℕ} (hu : 1 ≤ u) :
    Measurable (phasedSelectedArm c δ C l u) := meas_arm_cap c δ l hu fun _ hτ ↦
  hch.measurable_capacity _ (by have := (mem_Icc.mp hτ).1; omega)
private lemma abs_arr_sub_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} (hch : IsIIDQueueChannel P A C) {c : ℝ}
    (hc : 0 < c) (δ : ℝ) (l : ℕ) {u : ℕ} (hu : 1 ≤ u) (ω : Ω) :
    |arrivalRate P A - phaseArmMean P c δ C l (phasedSelectedArm c δ C l u ω)| ≤ 1 := by
  have hlam := arrivalRate_mem_Icc hch; have hμ := meanService_mem_Icc P C
    (div_mesh_mem hc (phasedSelectedArm_mem_rateLevels hc δ C l hu ω))
  rw [phaseArmMean_def]; exact abs_le.mpr ⟨by linarith [hlam.1, hμ.2], by linarith [hlam.2, hμ.1]⟩
private lemma int_queue_rad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A C : ℕ → Ω → ℝ} (hch : IsIIDQueueChannel P A C) {c : ℝ} (hc : 0 < c) (δ : ℝ) {l u : ℕ}
    (hl : 1 ≤ l) (hu : 1 ≤ u) :
    Integrable (fun ω ↦ phasedQueue c δ A C (phaseTimeSum l + u) ω * Real.sqrt
      (Real.log (phaseLength l : ℝ) / (max 1 (phasedPullCount c δ C l
        (phasedSelectedArm c δ C l u ω) (u - 1) ω) : ℝ))) P := by
  have hlog : 0 ≤ Real.log (phaseLength l : ℝ) := Real.log_nonneg (by exact_mod_cast (by
    linarith [phaseLength_ge_eight hl] : 1 ≤ phaseLength l))
  have hArm := meas_arm_ch hch c δ l hu
  obtain ⟨hN, _⟩ := measurable_phasedPullCount_and_empMean c δ l (u - 1) fun _ hτ ↦
    hch.measurable_capacity _ (by have := (mem_Icc.mp hτ).1; omega)
  refine int_queue_mul hch c δ (by omega) ((measurable_from_nat (f := fun n : ℕ ↦
    Real.sqrt (Real.log (phaseLength l : ℝ) / (max 1 n : ℝ)))).comp (by
      rw [show (fun ω ↦ phasedPullCount c δ C l (phasedSelectedArm c δ C l u ω) (u - 1) ω) = fun ω
          ↦ ∑ j ∈ rateLevels c δ l, if phasedSelectedArm c δ C l u ω = j then phasedPullCount c δ
          C l j (u - 1) ω else 0 from funext fun ω ↦ (Finset.sum_ite_eq_of_mem (rateLevels c δ l)
          (phasedSelectedArm c δ C l u ω) (fun j ↦ phasedPullCount c δ C l j (u - 1) ω)
          (phasedSelectedArm_mem_rateLevels hc δ C l hu ω)).symm]
      exact measurable_sum _ fun j _ ↦ Measurable.ite (hArm (measurableSet_singleton j)) (hN j)
        measurable_const)) (B := Real.sqrt (Real.log (phaseLength l : ℝ))) fun _ ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (div_le_self hlog (by exact_mod_cast Nat.le_max_left 1 _))
private lemma setInt_compl_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} (hch : IsIIDQueueChannel P A C) {c δ : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ : δ < 1 / 2) {l u : ℕ} (hl : 1 ≤ l)
    (hu : u ∈ Icc 1 (phaseLength l)) {g : Ω → ℝ} (hgm : Measurable g) (hg : ∀ ω, |g ω| ≤ 1) :
    (∫ ω in (phasedGoodEvent P c δ C l (u - 1))ᶜ,
        phasedQueue c δ A C (phaseTimeSum l + u) ω * g ω ∂P) ≤
      4 * (phaseTimeSum (l + 1) : ℝ) / (phaseLength l : ℝ) := by
  obtain ⟨_, hu2⟩ := mem_Icc.mp hu; let t := phaseTimeSum l + u
  have hGm := meas_goodEvent_ch hch c δ l (u - 1)
  calc (∫ ω in (phasedGoodEvent P c δ C l (u - 1))ᶜ, _ ∂P)
      ≤ ∫ _ω in (phasedGoodEvent P c δ C l (u - 1))ᶜ, (phaseTimeSum (l + 1) : ℝ) ∂P :=
        setIntegral_mono_on (int_queue_mul hch c δ (by omega) hgm hg).integrableOn
          (integrable_const _).integrableOn hGm.compl fun ω _ ↦ by
            have h1 := queue_le_sub_one hch c δ (by omega : 1 ≤ t) ω
            have h2 : (t : ℝ) ≤ phaseTimeSum (l + 1) := by
              rw [phaseTimeSum_succ hl]; exact_mod_cast Nat.add_le_add_left hu2 _
            nlinarith [phasedQueue_nonneg c δ A C t ω, (le_abs_self (g ω)).trans (hg ω)]
    _ ≤ 4 * (phaseTimeSum (l + 1) : ℝ) / (phaseLength l : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, mul_div_assoc]
        exact (mul_le_mul_of_nonneg_left (measureReal_compl_phasedGoodEvent_le hch hc0 hc1 hδ hl
          (u := u - 1) (by omega)) (Nat.cast_nonneg _)).trans_eq (by ring)
/-- Bad-event drift bound: on `𝒢_l(u - 1)ᶜ`, the integral of
`Q(T^sum_l + u) (λ - μ_{l, K_l(u)})` is at most `4 T^sum_{l + 1} / T_l`. -/
theorem phased_drift_bad_event_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} (hch : IsIIDQueueChannel P A C)
    {C_param δ : ℝ} (hC0 : 0 < C_param) (hC1 : C_param ≤ 1) (hδ : δ < 1 / 2)
    {l u : ℕ} (hl : 1 ≤ l) (hu : u ∈ Icc 1 (phaseLength l)) :
    (∫ ω in (phasedGoodEvent P C_param δ C l (u - 1))ᶜ,
        phasedQueue C_param δ A C (phaseTimeSum l + u) ω * (arrivalRate P A -
          phaseArmMean P C_param δ C l (phasedSelectedArm C_param δ C l u ω)) ∂P) ≤
      4 * (phaseTimeSum (l + 1) : ℝ) / (phaseLength l : ℝ) :=
  setInt_compl_ge hch hC0 hC1 hδ hl hu (measurable_const.sub ((measurable_from_nat (f :=
    phaseArmMean P C_param δ C l)).comp (meas_arm_ch hch C_param δ l (mem_Icc.mp hu).1)))
    (abs_arr_sub_mean hch hC0 δ l (mem_Icc.mp hu).1)
/-- Good-event drift bound: for `l ≥ b` and `u ∈ [1:T_l]`, the integral over `𝒢_l(u - 1)` of
`Q(T^sum_l + u) (λ - μ_{l, K_l(u)})` is bounded by negative capacity-slack drift plus
`4 T^sum_{l+1} / T_l` and the exploration bonus term. -/
theorem phased_drift_good_event_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} {ε : ℝ}
    (hch : IsIIDQueueChannel P A C) (hsl : HasCapacitySlack P A C ε)
    {C_param δ γ : ℝ} (hC0 : 0 < C_param) (hC1 : C_param ≤ 1) (hδ : δ < 1 / 2) (hγ : 1 < γ)
    {l u : ℕ} (hl : stablePhase C_param δ γ ε ≤ l) (hu : u ∈ Icc 1 (phaseLength l)) :
    (∫ ω in phasedGoodEvent P C_param δ C l (u - 1),
        phasedQueue C_param δ A C (phaseTimeSum l + u) ω *
          (arrivalRate P A -
            phaseArmMean P C_param δ C l (phasedSelectedArm C_param δ C l u ω)) ∂P) ≤
      -((γ - 1) * ε / γ) * (∫ ω, phasedQueue C_param δ A C (phaseTimeSum l + u) ω ∂P) +
        4 * (phaseTimeSum (l + 1) : ℝ) / (phaseLength l : ℝ) +
        Real.sqrt (7 - 2 * δ) *
          (∫ ω, phasedQueue C_param δ A C (phaseTimeSum l + u) ω *
            Real.sqrt (Real.log (phaseLength l : ℝ) /
              (max 1 (phasedPullCount C_param δ C l
                (phasedSelectedArm C_param δ C l u ω) (u - 1) ω) : ℝ)) ∂P) := by
  obtain ⟨hu1, _⟩ := mem_Icc.mp hu; have hl1 := (stablePhase_pos C_param δ γ ε).trans hl
  let c := C_param; let t := phaseTimeSum l + u; let G := phasedGoodEvent P c δ C l (u - 1)
  have hGm := meas_goodEvent_ch hch c δ l (u - 1)
  obtain ⟨kS, _, hkSl, _⟩ := exists_grid_rate_pos_slack hch hsl hγ
    (le_phaseMeshSize_of_stablePhase hC0 hδ hl)
  have hkm : kS ∈ rateLevels c δ l := by rwa [rateLevels_def]
  let rad : Ω → ℝ := fun ω ↦ Real.sqrt (Real.log (phaseLength l : ℝ) /
    (max 1 (phasedPullCount c δ C l (phasedSelectedArm c δ C l u ω) (u - 1) ω) : ℝ))
  have hQ : Integrable (phasedQueue c δ A C t) P := by
    simpa only [mul_one] using
      int_queue_mul hch c δ (by omega : 1 ≤ t) (measurable_const (a := (1 : ℝ))) (B := 1) fun _ ↦
        by simp
  have hR := int_queue_rad hch hC0 δ hl1 hu1
  have hcQ := hQ.const_mul (-((γ - 1) * ε / γ)); have hcR := hR.const_mul (Real.sqrt (7 - 2 * δ))
  have hdiff := int_queue_mul hch c δ (by omega : 1 ≤ t) (measurable_const.sub
    ((measurable_from_nat (f := phaseArmMean P c δ C l)).comp (meas_arm_ch hch c δ l hu1)))
    (abs_arr_sub_mean hch hC0 δ l hu1)
  have hsl_le := setIntegral_mono_on hdiff.integrableOn (hcQ.add hcR).integrableOn hGm
    (g := fun ω ↦ -((γ - 1) * ε / γ) * phasedQueue c δ A C t ω +
      Real.sqrt (7 - 2 * δ) * (phasedQueue c δ A C t ω * rad ω)) fun ω hω ↦ by
      rw [mem_phasedGoodEvent_iff] at hω; let K := phasedSelectedArm c δ C l u ω
      have h1 := (hω K (phasedSelectedArm_mem_rateLevels hC0 δ C l hu1 ω)).1
      have h2 := (hω kS hkm).2; have h3 := le_phasedUCB_selectedArm hC0 δ C l hu1 hkm ω
      have hbon : 2 * phasedBonus δ l (phasedPullCount c δ C l K (u - 1) ω) =
          Real.sqrt (7 - 2 * δ) * rad ω := by
        rw [phasedBonus_def]; dsimp [rad, K]
        rw [← Real.sqrt_mul (by linarith : 0 ≤ 7 - 2 * δ), show (2 : ℝ) = Real.sqrt 4 by norm_num,
          ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        congr 1; ring
      have hsl' : arrivalRate P A - phaseArmMean P c δ C l kS ≤ -((γ - 1) * ε / γ) := by
        rw [phaseArmMean_def, show (γ - 1) * ε / γ = (γ - 1) / γ * ε by ring]; linarith
      have hQ0 := phasedQueue_nonneg c δ A C t ω
      have hdiff_le : arrivalRate P A - phaseArmMean P c δ C l K ≤
          -((γ - 1) * ε / γ) + Real.sqrt (7 - 2 * δ) * rad ω := by linarith
      exact (mul_le_mul_of_nonneg_left hdiff_le hQ0).trans_eq (by ring)
  rw [integral_add hcQ.integrableOn hcR.integrableOn, integral_const_mul,
    integral_const_mul] at hsl_le
  have hmc : ((γ - 1) * ε / γ) *
      (∫ ω in Gᶜ, phasedQueue c δ A C t ω ∂P) ≤ 4 * (phaseTimeSum (l + 1) : ℝ) /
        (phaseLength l : ℝ) :=
    (mul_le_of_le_one_left (setIntegral_nonneg hGm.compl fun _ _ ↦
      phasedQueue_nonneg _ _ _ _ _ _) ((div_le_one (by linarith)).mpr (by
        nlinarith [slack_le_one hch hsl]))).trans (by
      simpa only [mul_one] using setInt_compl_ge hch hC0 hC1 hδ hl1 hu
        (measurable_const (a := (1 : ℝ))) fun _ ↦ by simp)
  have hmr := mul_le_mul_of_nonneg_left (setIntegral_le_integral (s := G) hR
    (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (phasedQueue_nonneg _ _ _ _ _ _)
      (Real.sqrt_nonneg _))) (Real.sqrt_nonneg (7 - 2 * δ))
  have hsp := congrArg (fun x ↦ ((γ - 1) * ε / γ) * x) (integral_add_compl hGm hQ)
  dsimp only [G] at hsl_le hsp hmc hmr ⊢; rw [mul_add] at hsp
  change (∫ ω in phasedGoodEvent P c δ C l (u - 1),
      phasedQueue c δ A C t ω * (arrivalRate P A - phaseArmMean P c δ C l
        (phasedSelectedArm c δ C l u ω)) ∂P) ≤ _ at hsl_le
  linarith
private noncomputable def preSlot (isA : Bool) (m : ℕ) : ℕ → (Icc 1 m → ℝ × ℝ) → ℝ :=
  fun s z ↦ if h : s ∈ Icc 1 m then (if isA then (z ⟨s, h⟩).1 else (z ⟨s, h⟩).2) else 0
private lemma arm_preSlot_eq {Ω : Type*} (c δ : ℝ) (A C : ℕ → Ω → ℝ) (m l : ℕ) {u : ℕ}
    (hu : 1 ≤ u) (hm : phaseTimeSum l + (u - 1) ≤ m) (ω : Ω) :
    phasedSelectedArm c δ C l u ω =
      phasedSelectedArm c δ (preSlot false m) l u (fun s ↦ (A s.1 ω, C s.1 ω)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hu
  have hc := pull_mean_congr c δ l n (C₁ := C) (C₂ := preSlot false m) (ω₁ := ω)
    (ω₂ := fun s : Icc 1 m ↦ (A s.1 ω, C s.1 ω)) fun τ hτ ↦ by
      have := mem_Icc.mp hτ
      simp [preSlot, show phaseTimeSum l + τ ∈ Icc 1 m from mem_Icc.mpr ⟨by omega, by omega⟩]
  simp only [phasedSelectedArm_succ]; congr 1; ext j; simp only [phasedUCB_def, hc.2 j, hc.1 j]
private lemma int_sum {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧ (∫ ω, (∑ i ∈ s, f i ω) ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P
  := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    obtain ⟨ht, he⟩ := ih fun i hi ↦ hf i (mem_insert_of_mem hi); have ha_i := hf a (by simp)
    exact (funext fun _ ↦ sum_insert ha : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = _) ▸
      ⟨ha_i.add ht, by rw [integral_add ha_i ht, he, sum_insert ha]⟩
private lemma int_hist_mul_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A C : ℕ → Ω → ℝ} (hch : IsIIDQueueChannel P A C) {t : ℕ}
    (ht : 1 ≤ t) {φ : (Icc 1 (t - 1) → ℝ × ℝ) → ℝ} {ψ : ℝ × ℝ → ℝ} (hφ : Measurable φ)
    (hψ : Measurable ψ) (hz : (∫ ω, ψ (A t ω, C t ω) ∂P) = 0) :
    (∫ ω, φ (fun s : Icc 1 (t - 1) ↦ (A s.1 ω, C s.1 ω)) * ψ (A t ω, C t ω) ∂P) = 0 := by
  have hhm : Measurable (fun ω (s : Icc 1 (t - 1)) ↦ (A s.1 ω, C s.1 ω)) := measurable_pi_iff.mpr
    fun s ↦ (hch.measurable_arrival s.1 (mem_Icc.mp s.2).1).prodMk (hch.measurable_capacity s.1
      (mem_Icc.mp s.2).1)
  have hind : IndepFun (fun ω (s : Icc 1 (t - 1)) ↦ (A s.1 ω, C s.1 ω)) (fun ω ↦ (A t ω, C t ω))
      P := by simpa [Function.comp_def, show t - 1 + 1 = t by omega] using (indepFun_pre_post_slots
    hch (t - 1) 1).comp measurable_id (measurable_pi_apply ⟨1, mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩)
  have hm := (hind.comp hφ hψ).integral_mul_eq_mul_integral (hφ.comp hhm).aestronglyMeasurable
    (hψ.comp ((hch.measurable_arrival t ht).prodMk (hch.measurable_capacity t
      ht))).aestronglyMeasurable
  rw [show (fun ω ↦ φ (fun s : Icc 1 (t - 1) ↦ (A s.1 ω, C s.1 ω)) * ψ (A t ω, C t ω)) = (φ ∘ fun ω
    s ↦ (A s.1 ω, C s.1 ω)) * (ψ ∘ fun ω ↦ (A t ω, C t ω)) from rfl, hm]; simp [hz]
private lemma int_sub_const_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {c : ℝ} (hf : Measurable f)
    (hb : ∀ ω, f ω ∈ Set.Icc 0 1) (hi : (∫ ω, f ω ∂P) = c) : (∫ ω, (f ω - c) ∂P) = 0 := by
  rw [integral_sub (Integrable.of_mem_Icc 0 1 hf.aemeasurable (Filter.Eventually.of_forall hb))
    (integrable_const _), hi, integral_const, probReal_univ, one_smul, sub_self]
/-- Combined one-step quadratic Lyapunov drift bound in phase `l ≥ b` at slot `u ∈ [1:T_l]`. -/
theorem phased_one_step_drift_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} {ε : ℝ}
    (hch : IsIIDQueueChannel P A C) (hsl : HasCapacitySlack P A C ε)
    {C_param δ γ : ℝ} (hC0 : 0 < C_param) (hC1 : C_param ≤ 1) (hδ : δ < 1 / 2) (hγ : 1 < γ)
    {l u : ℕ} (hl : stablePhase C_param δ γ ε ≤ l) (hu : u ∈ Icc 1 (phaseLength l)) :
    (1 : ℝ) / 2 * (∫ ω, (phasedQueue C_param δ A C (phaseTimeSum l + u + 1) ω) ^ 2 ∂P) -
        1 / 2 * (∫ ω, (phasedQueue C_param δ A C (phaseTimeSum l + u) ω) ^ 2 ∂P) ≤
      1 / 2 - ((γ - 1) * ε / γ) * (∫ ω, phasedQueue C_param δ A C (phaseTimeSum l + u) ω ∂P) +
        Real.sqrt (7 - 2 * δ) *
          (∫ ω, phasedQueue C_param δ A C (phaseTimeSum l + u) ω *
            Real.sqrt (Real.log (phaseLength l : ℝ) /
              (max 1 (phasedPullCount C_param δ C l
                (phasedSelectedArm C_param δ C l u ω) (u - 1) ω) : ℝ)) ∂P) +
        8 * (phaseTimeSum (l + 1) : ℝ) / (phaseLength l : ℝ) := by
  obtain ⟨hu1, hu2⟩ := mem_Icc.mp hu; have hl1 := (stablePhase_pos C_param δ γ ε).trans hl
  let c := C_param; let t := phaseTimeSum l + u; have ht1 : 1 ≤ t := by omega
  let Q := phasedQueue c δ A C; let K := phasedSelectedArm c δ C l u
  let Qp := phasedQueue c δ (preSlot true (t - 1)) (preSlot false (t - 1)) t
  let Kp := phasedSelectedArm c δ (preSlot false (t - 1)) l u
  let hist : Ω → (Icc 1 (t - 1) → ℝ × ℝ) := fun ω s ↦ (A s.1 ω, C s.1 ω)
  have hps : ∀ b s, s ∈ Icc 1 (t - 1) → Measurable (preSlot b (t - 1) s) := fun b s hs ↦
    (show preSlot b (t - 1) s = fun z ↦ if b then (z ⟨s, hs⟩).1 else (z ⟨s, hs⟩).2 from
      funext fun z ↦ by simp [preSlot, hs]) ▸ by cases b <;> fun_prop
  have hQ_h : ∀ ω, Q t ω = Qp (hist ω) := fun ω ↦ by
    suffices h : ∀ m ≤ t, discreteQueueBacklog A (fun s ω' ↦ channelService (phasedRate c δ C s ω')
        (C s ω')) m ω = discreteQueueBacklog (preSlot true (t - 1)) (fun s z ↦ channelService
        (phasedRate c δ (preSlot false (t - 1)) s z) (preSlot false (t - 1) s z)) m (hist ω) by
      simpa [Q, Qp, phasedQueue_def, queueBacklog_def] using h t le_rfl
    intro m hm; induction m with | zero => simp | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk; · simp
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk; have hl' := slotPhase_pos hk1
      have hlt' := phaseTimeSum_slotPhase_lt hk1; have hu' := Nat.sub_pos_of_lt hlt'
      have hle' := le_phaseTimeSum_slotPhase_succ hk1; rw [phaseTimeSum_succ hl'] at hle'
      rw [discreteQueueBacklog_succ _ _ hk1, discreteQueueBacklog_succ _ _ hk1, ih (by omega)]
      have hReq : phasedRate c δ C k ω = phasedRate c δ (preSlot false (t - 1)) k (hist ω) := by
        rw [← Nat.add_sub_cancel' hlt'.le, phasedRate_phaseTimeSum_add c δ C hl' hu' (by omega),
          phasedRate_phaseTimeSum_add c δ _ hl' hu' (by omega)]
        congr 1; exact_mod_cast arm_preSlot_eq c δ A C (t - 1) _ hu' (by omega) ω
      have hkmem : k ∈ Icc 1 (t - 1) := mem_Icc.mpr ⟨hk1, by omega⟩
      simp only [preSlot, hkmem, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, hReq, hist]
  have hK_h : ∀ ω, K ω = Kp (hist ω) := fun ω ↦ arm_preSlot_eq c δ A C _ l hu1 (by omega) ω
  have hQm := meas_queue (A := preSlot true (t - 1)) (C := preSlot false (t - 1)) c δ t
    (fun s hs _ ↦ hps true s (mem_Icc.mpr ⟨hs, by omega⟩))
    (fun s hs _ ↦ hps false s (mem_Icc.mpr ⟨hs, by omega⟩))
  have hKm := meas_arm_cap c δ (C := preSlot false (t - 1)) l hu1 fun τ hτ ↦
    hps false _ (mem_Icc.mpr ⟨by have := (mem_Icc.mp hτ).1; omega,
      by have := (mem_Icc.mp hτ).2; omega⟩)
  have hAm := meas_arm_ch hch c δ l hu1
  let f1 : Ω → ℝ := fun ω ↦ Q t ω * (arrivalRate P A - phaseArmMean P c δ C l (K ω))
  let f2 : Ω → ℝ := fun ω ↦ Q t ω * (A t ω - arrivalRate P A)
  have hint1 : Integrable f1 P := int_queue_mul hch c δ ht1 (measurable_const.sub
    ((measurable_from_nat (f := phaseArmMean P c δ C l)).comp hAm))
    (abs_arr_sub_mean hch hC0 δ l hu1)
  have hint2 : Integrable f2 P := int_queue_mul hch c δ ht1
    ((hch.measurable_arrival t ht1).sub measurable_const) (B := 1) fun ω ↦ abs_le.mpr ⟨by
      linarith [(hch.arrival_mem_Icc t ht1 ω).1, (arrivalRate_mem_Icc hch).2],
      by linarith [(hch.arrival_mem_Icc t ht1 ω).2, (arrivalRate_mem_Icc hch).1]⟩
  have hA0 : (∫ ω, f2 ω ∂P) = 0 := (funext fun ω ↦ by dsimp [f2]; rw [hQ_h ω] : f2 = fun ω ↦ Qp
    (hist ω) * (A t ω - arrivalRate P A)) ▸ int_hist_mul_zero hch ht1 hQm (measurable_fst.sub
    measurable_const) (int_sub_const_zero (hch.measurable_arrival t ht1)
    (hch.arrival_mem_Icc t ht1) (integral_arrival_eq hch ht1))
  let dev k ω := Q t ω * (if K ω = k then phaseArmService c δ C l k u ω -
    phaseArmMean P c δ C l k else 0)
  have harm0 : ∀ k ∈ rateLevels c δ l, Integrable (dev k) P ∧ (∫ ω, dev k ω ∂P) = 0 := fun k hk ↦ by
    have hrm := div_mesh_mem hC0 hk
    refine ⟨int_queue_mul hch c δ ht1 (Measurable.ite (hAm (measurableSet_singleton k))
      (((funext fun _ ↦ phaseArmService_def .. : phaseArmService c δ C l k u = _).symm ▸
      measurable_channelService measurable_const (hch.measurable_capacity t ht1)).sub
      measurable_const) measurable_const) (B := 1) fun ω ↦ by
        split_ifs
        · have hsm := phaseArmService_def c δ C l k u ω ▸ channelService_mem_Icc hrm (C t ω)
          have hμm := meanService_mem_Icc P C hrm; rw [← phaseArmMean_def] at hμm
          exact abs_le.mpr ⟨by linarith [hsm.1, hμm.2], by linarith [hsm.2, hμm.1]⟩
        · simp, ?_⟩
    rw [show dev k = fun ω ↦ (if Kp (hist ω) = k then Qp (hist ω) else 0) * (channelService
      ((k : ℝ) / phaseMeshSize c δ l) (C t ω) - phaseArmMean P c δ C l k) from funext fun ω ↦ by
        dsimp [dev]; simp only [hQ_h ω, hK_h ω, phaseArmService_def]; split_ifs <;> ring]
    exact int_hist_mul_zero hch ht1 (Measurable.ite (hKm (measurableSet_singleton k)) hQm
      measurable_const) ((measurable_channelService measurable_const measurable_snd).sub
      measurable_const) (int_sub_const_zero (measurable_channelService measurable_const
      (hch.measurable_capacity t ht1)) (fun _ ↦ channelService_mem_Icc hrm _)
      ((integral_channelService_eq_meanService hch ht1).trans (phaseArmMean_def ..).symm))
  obtain ⟨hsI, hsE⟩ := int_sum P _ fun k hk ↦ (harm0 k hk).1
  have hdec : (fun ω ↦ Q t ω * (A t ω - phaseArmService c δ C l (K ω) u ω)) =
      fun ω ↦ (f1 ω + f2 ω) - ∑ k ∈ rateLevels c δ l, dev k ω := by
    ext ω; dsimp only [f1, f2, dev, K]; simp_rw [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq_of_mem _ _ _ (phasedSelectedArm_mem_rateLevels hC0 δ C l hu1 ω)]; ring
  have hintd : Integrable (fun ω ↦ Q t ω * (A t ω - phaseArmService c δ C l (K ω) u ω)) P :=
    hdec ▸ (hint1.add hint2).sub hsI
  have hexpd : (∫ ω, Q t ω * (A t ω - phaseArmService c δ C l (K ω) u ω) ∂P) = ∫ ω, f1 ω ∂P := by
    rw [hdec, integral_sub (f := fun ω ↦ f1 ω + f2 ω) (g := fun ω ↦ ∑ k ∈ rateLevels c δ l,
      dev k ω) (hint1.add hint2) hsI, integral_add (f := f1) (g := f2) hint1 hint2, hA0, hsE,
      sum_eq_zero fun k hk ↦ (harm0 k hk).2, add_zero, sub_zero]
  have hsq : ∀ {s : ℕ}, 1 ≤ s → Integrable (fun ω ↦ Q s ω ^ 2) P := fun {s} hs ↦ by
    simpa only [sq] using int_queue_mul hch c δ hs (measurable_phasedQueue hch c δ s)
      (B := (s : ℝ)) fun ω ↦ by
        rw [abs_of_nonneg (phasedQueue_nonneg _ _ _ _ _ _)]
        exact (queue_le_sub_one hch c δ hs ω).trans (sub_le_self _ zero_le_one)
  have hmono := (integral_mono (hsq (by omega : 1 ≤ t + 1)) (((hsq ht1).add (integrable_const 1)
    ).add (hintd.const_mul 2)) (g := fun ω ↦ (Q t ω ^ 2 + 1) + 2 * (Q t ω * (A t ω - phaseArmService
    c δ C l (K ω) u ω))) fun ω ↦ by
      dsimp only [Q]; rw [show t + 1 = phaseTimeSum l + u + 1 from rfl, phasedQueue_phase_succ c
        δ A C hl1 hu1 hu2 ω]; refine sq_posPart_le_sq.trans ?_
      have hA := hch.arrival_mem_Icc t ht1 ω
      have hS := phaseArmService_def c δ C l (K ω) u ω ▸ channelService_mem_Icc
        (div_mesh_mem hC0 (phasedSelectedArm_mem_rateLevels hC0 δ C l hu1 ω)) (C t ω)
      have : (A t ω - phaseArmService c δ C l (K ω) u ω) ^ 2 ≤ 1 := by
        nlinarith [hA.1, hA.2, hS.1, hS.2]
      nlinarith).trans_eq (integral_add ((hsq ht1).add (integrable_const 1)) (hintd.const_mul 2))
  rw [integral_add (hsq ht1) (integrable_const 1), integral_const, probReal_univ, one_smul,
    integral_const_mul, hexpd] at hmono
  have hfg := (integral_add_compl (meas_goodEvent_ch hch c δ l (u - 1)) hint1).symm
  dsimp only [f1, Q] at hmono; linarith [phased_drift_good_event_le hch hsl hC0 hC1 hδ hγ hl hu,
    phased_drift_bad_event_le hch hC0 hC1 hδ hl1 hu, show 4 * (phaseTimeSum (l + 1) : ℝ) /
      (phaseLength l : ℝ) + 4 * (phaseTimeSum (l + 1) : ℝ) / (phaseLength l : ℝ) =
      8 * (phaseTimeSum (l + 1) : ℝ) / (phaseLength l : ℝ) by ring]
private lemma sum_Icc_shift (F : ℕ → ℝ) (M n : ℕ) :
    (∑ u ∈ Icc 1 n, F (M + u)) = ∑ t ∈ Icc (M + 1) (M + n), F t := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega), ih, show M + (k + 1) = M + k + 1 by omega,
      sum_Icc_succ_top (by omega)]
private lemma sum_Icc_split_at (F : ℕ → ℝ) {a m b : ℕ} (ham : a ≤ m + 1) (hmb : m ≤ b) :
    (∑ t ∈ Icc a m, F t) + (∑ t ∈ Icc (m + 1) b, F t) = ∑ t ∈ Icc a b, F t := by
  induction b, hmb using Nat.le_induction with | base => simp | succ k _ ih =>
    rw [sum_Icc_succ_top (by omega), ← add_assoc, ih, sum_Icc_succ_top (by omega)]
/-- Partition of a time-slot sum over `[T^sum_b + 1, I]` into active phases `l ∈ [b, a(I)]` and
intra-phase slots `u ∈ [1, T̃_l]`. -/
theorem sum_phases_truncPhaseLen (F : ℕ → ℝ) {b I : ℕ} (hb : 1 ≤ b)
    (hI : phaseTimeSum b + 1 ≤ I) :
    (∑ l ∈ Icc b (slotPhase I), ∑ u ∈ Icc 1 (truncPhaseLen I l), F (phaseTimeSum l + u)) =
      ∑ t ∈ Icc (phaseTimeSum b + 1) I, F t := by
  have hI1 : 1 ≤ I := by omega
  have ha1 := slotPhase_pos hI1; have hlt := phaseTimeSum_slotPhase_lt hI1
  have hba : b ≤ slotPhase I := by
    by_contra h; have := le_phaseTimeSum_slotPhase_succ hI1
    have := phaseTimeSum_mono (by omega : 1 ≤ slotPhase I + 1) (by omega : slotPhase I + 1 ≤ b)
    omega
  have hfull : ∀ d, (∑ l ∈ Icc b (b + d - 1), ∑ u ∈ Icc 1 (phaseLength l),
      F (phaseTimeSum l + u)) = ∑ t ∈ Icc (phaseTimeSum b + 1) (phaseTimeSum (b + d)), F t := by
    intro d; induction d with
    | zero => rw [Icc_eq_empty (by omega), add_zero, Icc_eq_empty (by omega)]; simp
    | succ k ih =>
      have := phaseTimeSum_mono hb (by omega : b ≤ b + k)
      rw [show b + (k + 1) - 1 = (b + k - 1) + 1 by omega, sum_Icc_succ_top (by omega),
        show b + k - 1 + 1 = b + k by omega, ih, sum_Icc_shift,
        show b + (k + 1) = (b + k) + 1 by omega, phaseTimeSum_succ (by omega)]
      exact sum_Icc_split_at F (by omega) (by omega)
  rcases eq_or_lt_of_le hba with hba_eq | _
  · simp only [← hba_eq, Icc_self, sum_singleton, truncPhaseLen_def, ↓reduceIte, sum_Icc_shift]
    rw [show phaseTimeSum b + (I - phaseTimeSum b) = I by have := hba_eq ▸ hlt; omega]
  have hsub : b + (slotPhase I - b) = slotPhase I := by omega
  rw [show slotPhase I = (slotPhase I - 1) + 1 by omega, sum_Icc_succ_top (by omega),
    show slotPhase I - 1 + 1 = slotPhase I by omega,
    show (∑ l ∈ Icc b (slotPhase I - 1), ∑ u ∈ Icc 1 (truncPhaseLen I l),
        F (phaseTimeSum l + u)) = ∑ l ∈ Icc b (b + (slotPhase I - b) - 1),
        ∑ u ∈ Icc 1 (phaseLength l), F (phaseTimeSum l + u) by
      rw [hsub]; refine sum_congr rfl fun l hl ↦ ?_
      rw [truncPhaseLen_def, ite_eq_right_iff.mpr fun h ↦ by have := (mem_Icc.mp hl).2; omega],
    hfull (slotPhase I - b), hsub, truncPhaseLen_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    sum_Icc_shift]
  have := phaseTimeSum_mono hb hba
  rw [show phaseTimeSum (slotPhase I) + (I - phaseTimeSum (slotPhase I)) = I by omega,
    sum_Icc_split_at F (by omega) (by omega)]
private lemma truncLen_le (I l : ℕ) : truncPhaseLen I l ≤ phaseLength l := by
  rw [truncPhaseLen_def]; split_ifs with h
  · subst h; rcases Nat.eq_zero_or_pos I with rfl | hp; · omega
    have := le_phaseTimeSum_slotPhase_succ hp
    rw [phaseTimeSum_succ (slotPhase_pos hp)] at this; omega
  exact le_rfl
/-- Telescoped finite-horizon expected queue sum bound across phases `b, ..., a(I)`. -/
theorem sum_phasedQueue_le_of_drift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} {ε : ℝ}
    (hch : IsIIDQueueChannel P A C) (hsl : HasCapacitySlack P A C ε)
    {C_param δ γ : ℝ} (hC0 : 0 < C_param) (hC1 : C_param ≤ 1) (hδ : δ < 1 / 2) (hγ : 1 < γ)
    (I : ℕ) :
    let b := stablePhase C_param δ γ ε
    (∑ t ∈ Icc 1 I, ∫ ω, phasedQueue C_param δ A C t ω ∂P) ≤
      γ * (I : ℝ) / (2 * (γ - 1) * ε) + (phaseTimeSum b : ℝ) ^ 2 / 2 +
        γ * Real.sqrt (7 - 2 * δ) / ((γ - 1) * ε) *
          (∫ ω, ∑ l ∈ Icc b (slotPhase I), ∑ u ∈ Icc 1 (truncPhaseLen I l),
            phasedQueue C_param δ A C (phaseTimeSum l + u) ω *
              Real.sqrt (Real.log (phaseLength l : ℝ) /
                (max 1 (phasedPullCount C_param δ C l
                  (phasedSelectedArm C_param δ C l u ω) (u - 1) ω) : ℝ)) ∂P) +
        8 * γ / ((γ - 1) * ε) * (∑ l ∈ Icc b (slotPhase I), (phaseTimeSum (l + 1) : ℝ)) +
        γ / (2 * (γ - 1) * ε) *
          posPart ((∫ ω, (phasedQueue C_param δ A C (phaseTimeSum b + 1) ω) ^ 2 ∂P) -
            ∫ ω, (phasedQueue C_param δ A C (I + 1) ω) ^ 2 ∂P) := by
  intro b; have hb1 := stablePhase_pos C_param δ γ ε; let Q := phasedQueue C_param δ A C
  have hε := ((hasCapacitySlack_iff P A C ε).mp hsl).1; have hγ1 : 0 < γ - 1 := by linarith
  let B : ℕ → ℕ → Ω → ℝ := fun l u ω ↦ Q (phaseTimeSum l + u) ω * Real.sqrt (Real.log
    (phaseLength l : ℝ) / (max 1 (phasedPullCount C_param δ C l
      (phasedSelectedArm C_param δ C l u ω) (u - 1) ω) : ℝ))
  have hinit : ∀ m, (∑ t ∈ Icc 1 m, ∫ ω, Q t ω ∂P) ≤ (m : ℝ) ^ 2 / 2 := fun m ↦ by
    induction m with | zero => simp | succ k ih =>
      rw [sum_Icc_succ_top (by omega)]
      have hQi : Integrable (Q (k + 1)) P := by
        simpa only [mul_one] using int_queue_mul hch C_param δ (by omega : 1 ≤ k + 1)
          (measurable_const (a := (1 : ℝ))) (B := 1) fun _ ↦ by simp
      have hle : (∫ ω, Q (k + 1) ω ∂P) ≤ (k : ℝ) :=
        (integral_mono hQi (integrable_const (k : ℝ)) fun ω ↦ by
          have := queue_le_sub_one hch C_param δ (by omega : 1 ≤ k + 1) ω
          push_cast at this; linarith).trans_eq (by simp)
      push_cast; nlinarith
  by_cases hI : I ≤ phaseTimeSum b
  · have h1 := (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hI) fun _ _ _ ↦
      integral_nonneg fun _ ↦ phasedQueue_nonneg _ _ _ _ _ _).trans (hinit (phaseTimeSum b))
    have hr : 0 ≤ ∫ ω, ∑ l ∈ Icc b (slotPhase I), ∑ u ∈ Icc 1 (truncPhaseLen I l), B l u ω ∂P :=
      integral_nonneg fun _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg
        (phasedQueue_nonneg _ _ _ _ _ _) (Real.sqrt_nonneg _)
    have h5 := posPart_nonneg ((∫ ω, Q (phaseTimeSum b + 1) ω ^ 2 ∂P) - ∫ ω, Q (I + 1) ω ^ 2 ∂P)
    dsimp [B] at hr; linarith [show 0 ≤ γ * (I : ℝ) / (2 * (γ - 1) * ε) by positivity,
      mul_nonneg (by positivity : 0 ≤ γ * Real.sqrt (7 - 2 * δ) / ((γ - 1) * ε)) hr,
      show 0 ≤ 8 * γ / ((γ - 1) * ε) * ∑ l ∈ Icc b (slotPhase I), (phaseTimeSum (l + 1) : ℝ) by
        positivity, mul_nonneg (by positivity : 0 ≤ γ / (2 * (γ - 1) * ε)) h5]
  push Not at hI; have hIg : phaseTimeSum b + 1 ≤ I := by omega
  let Φ : ℕ → ℝ := fun s ↦ 1 / 2 * ∫ ω, Q s ω ^ 2 ∂P
  have htele : (∑ l ∈ Icc b (slotPhase I), ∑ u ∈ Icc 1 (truncPhaseLen I l),
      (Φ (phaseTimeSum l + u + 1) - Φ (phaseTimeSum l + u))) =
      Φ (I + 1) - Φ (phaseTimeSum b + 1) := by
    rw [sum_phases_truncPhaseLen (fun s ↦ Φ (s + 1) - Φ s) hb1 hIg]
    suffices ∀ m, phaseTimeSum b + 1 ≤ m →
        (∑ t ∈ Icc (phaseTimeSum b + 1) m, (Φ (t + 1) - Φ t)) = Φ (m + 1) - Φ (phaseTimeSum b + 1)
      from this I hIg
    intro m hm; induction m, hm using Nat.le_induction with | base => simp | succ k _ ih =>
      rw [sum_Icc_succ_top (by omega), ih]; ring
  have hsd := htele ▸ sum_le_sum fun l hl ↦ sum_le_sum fun u hu ↦
    phased_one_step_drift_le hch hsl hC0 hC1 hδ hγ (mem_Icc.mp hl).1
      (mem_Icc.mpr ⟨(mem_Icc.mp hu).1, (mem_Icc.mp hu).2.trans (truncLen_le I l)⟩)
  simp_rw [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hsd
  have hhalf : (∑ l ∈ Icc b (slotPhase I), ∑ _u ∈ Icc 1 (truncPhaseLen I l), ((1 : ℝ) / 2)) ≤
      (I : ℝ) / 2 := by
    rw [sum_phases_truncPhaseLen (fun _ ↦ ((1 : ℝ) / 2)) hb1 hIg]
    simp only [sum_const, Nat.card_Icc, nsmul_eq_mul]
    linarith [show ((I + 1 - (phaseTimeSum b + 1) : ℕ) : ℝ) ≤ I by exact_mod_cast (by omega)]
  have hBi : ∀ l ∈ Icc b (slotPhase I), ∀ u ∈ Icc 1 (truncPhaseLen I l), Integrable (B l u) P :=
    fun l hl u hu ↦ int_queue_rad hch hC0 δ (hb1.trans (mem_Icc.mp hl).1) (mem_Icc.mp hu).1
  have hsB : (∑ l ∈ Icc b (slotPhase I), ∑ u ∈ Icc 1 (truncPhaseLen I l), ∫ ω, B l u ω ∂P) =
      ∫ ω, ∑ l ∈ Icc b (slotPhase I), ∑ u ∈ Icc 1 (truncPhaseLen I l), B l u ω ∂P := by
    rw [(int_sum P _ fun l hl ↦ (int_sum P _ (hBi l hl)).1).2]
    exact sum_congr rfl fun l hl ↦ (int_sum P _ (hBi l hl)).2.symm
  have hs8 : (∑ l ∈ Icc b (slotPhase I), ∑ _u ∈ Icc 1 (truncPhaseLen I l),
      (8 * (phaseTimeSum (l + 1) : ℝ) / (phaseLength l : ℝ))) ≤
        8 * ∑ l ∈ Icc b (slotPhase I), (phaseTimeSum (l + 1) : ℝ) := by
    rw [mul_sum]; refine sum_le_sum fun l _ ↦ ?_
    simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast truncLen_le I l) (by positivity)).trans_eq
      (mul_div_cancel₀ _ (Nat.cast_pos.mpr (phaseLength_pos l)).ne')
  rw [sum_phases_truncPhaseLen (fun s ↦ ∫ ω, Q s ω ∂P) hb1 hIg, hsB] at hsd; dsimp [Φ] at hsd
  have hp := le_posPart ((∫ ω, Q (phaseTimeSum b + 1) ω ^ 2 ∂P) - ∫ ω, Q (I + 1) ω ^ 2 ∂P)
  have hmul : ((γ - 1) * ε / γ) * (∑ t ∈ Icc (phaseTimeSum b + 1) I, ∫ ω, Q t ω ∂P) ≤ (I : ℝ) / 2
      + Real.sqrt (7 - 2 * δ) * (∫ ω, ∑ l ∈ Icc b (slotPhase I),
        ∑ u ∈ Icc 1 (truncPhaseLen I l), B l u ω ∂P) +
      8 * (∑ l ∈ Icc b (slotPhase I), (phaseTimeSum (l + 1) : ℝ)) + 1 / 2 * posPart
        ((∫ ω, Q (phaseTimeSum b + 1) ω ^ 2 ∂P) - ∫ ω, Q (I + 1) ω ^ 2 ∂P) := by linarith
  have hdiv := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ γ / ((γ - 1) * ε))
  have hne : (γ - 1) * ε ≠ 0 := (mul_pos hγ1 hε).ne'
  rw [← mul_assoc, show (γ / ((γ - 1) * ε)) * ((γ - 1) * ε / γ) = 1 by
    have : γ ≠ 0 := (by linarith); field_simp, one_mul] at hdiv; dsimp only [B] at hdiv
  calc (∑ t ∈ Icc 1 I, ∫ ω, Q t ω ∂P) = (∑ t ∈ Icc 1 (phaseTimeSum b), ∫ ω, Q t ω ∂P) +
        ∑ t ∈ Icc (phaseTimeSum b + 1) I, ∫ ω, Q t ω ∂P :=
      (sum_Icc_split_at _ (by omega) (by omega)).symm
    _ ≤ (phaseTimeSum b : ℝ) ^ 2 / 2 + (γ / ((γ - 1) * ε)) * _ :=
      add_le_add (hinit (phaseTimeSum b)) hdiv
    _ = _ := by field_simp; ring
private lemma harm_rpow_le {x : ℝ} (hx1 : 1 / 2 < x) (hx2 : x < 1) (M : ℕ) :
    (if M = 0 then (0 : ℝ) else 1 + ∑ τ ∈ Icc 1 (M - 1), 1 / (τ : ℝ) ^ x) ≤
      (M : ℝ) ^ (1 - x) / (1 - x) := by
  have h1x : 0 < 1 - x := by linarith
  rcases Nat.eq_zero_or_pos M with rfl | hMp; · simp [Real.zero_rpow h1x.ne']
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hMp.ne']
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hMp) with hM1 | hM2
  · rw [← hM1]; norm_num; rw [one_le_inv₀ h1x]; linarith
  have hstep : ∀ τ : ℕ, 2 ≤ τ →
      1 / (τ : ℝ) ^ x ≤ ((τ : ℝ) ^ (1 - x) - ((τ - 1 : ℕ) : ℝ) ^ (1 - x)) / (1 - x) :=
    fun τ hτ ↦ by
      let a : ℝ := ((τ - 1 : ℕ) : ℝ); let g : ℝ → ℝ := fun t ↦ t ^ (1 - x) / (1 - x)
      have hap : 0 < a := by dsimp [a]; exact_mod_cast (by omega : 0 < τ - 1)
      have hd : ∀ t ∈ Set.Icc a τ, HasDerivAt g (t ^ (-x)) t := fun t ht ↦ by
        convert (Real.hasDerivAt_rpow_const (p := 1 - x)
          (Or.inl (hap.trans_le ht.1).ne')).div_const (1 - x) using 1
        rw [mul_div_cancel_left₀ _ h1x.ne']; congr 1; ring
      obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ t ^ (-x))
        (by dsimp [a]; exact_mod_cast (by omega : τ - 1 < τ))
        (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) fun t ht ↦ hd t ⟨ht.1.le, ht.2.le⟩
      rw [show (τ : ℝ) - a = 1 by dsimp [a]; rw [Nat.cast_sub (by omega : 1 ≤ τ)]; ring,
        div_one] at hsl
      have hcp : 0 < c := lt_trans hap hc.1
      calc 1 / (τ : ℝ) ^ x ≤ 1 / c ^ x := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hcp x)
            (Real.rpow_le_rpow hcp.le hc.2.le (by linarith))
        _ = ((τ : ℝ) ^ (1 - x) - a ^ (1 - x)) / (1 - x) := by
            rw [one_div, ← Real.rpow_neg hcp.le]; dsimp [g] at hsl; rw [hsl, sub_div]
  have ht : ∀ m : ℕ, 1 ≤ m →
      (∑ τ ∈ Icc 1 m, 1 / (τ : ℝ) ^ x) ≤ 1 + ((m : ℝ) ^ (1 - x) - 1) / (1 - x) := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => simp [Real.one_rpow]
    | succ j _ ih =>
      rw [sum_Icc_succ_top (by omega)]
      have hs := hstep (j + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hs; push_cast at ih hs ⊢
      linarith [show (1 + ((j : ℝ) ^ (1 - x) - 1) / (1 - x)) + (((j : ℝ) + 1) ^ (1 - x) -
        (j : ℝ) ^ (1 - x)) / (1 - x) = 1 + (((j : ℝ) + 1) ^ (1 - x) - 1) / (1 - x) by ring]
  have htn := ht (M - 1) (by omega)
  have hneg : 2 - 1 / (1 - x) ≤ 0 := by rw [sub_nonpos, le_div_iff₀ h1x]; linarith
  have hdm := div_le_div_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (by exact_mod_cast Nat.sub_le M 1 : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ)) h1x.le) h1x.le
  linarith [show 1 + (1 + (((M - 1 : ℕ) : ℝ) ^ (1 - x) - 1) / (1 - x)) =
    (2 - 1 / (1 - x)) + ((M - 1 : ℕ) : ℝ) ^ (1 - x) / (1 - x) by ring]
/-- Intra-phase `q / 2`-power sum bound on UCB exploration bonuses for `q ∈ (1, 2)`. -/
theorem sum_phased_bonus_rpow_le {Ω : Type*} {C_param : ℝ} (hC : 0 < C_param) (δ : ℝ)
    (C : ℕ → Ω → ℝ) (I : ℕ) {l : ℕ} (hl : 1 ≤ l) {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (ω : Ω) :
    (∑ u ∈ Icc 1 (truncPhaseLen I l), (Real.log (phaseLength l : ℝ) / (max 1 (phasedPullCount
      C_param δ C l (phasedSelectedArm C_param δ C l u ω) (u - 1) ω) : ℝ)) ^ (q / 2)) ≤
      (Real.log (phaseLength l : ℝ)) ^ (q / 2) * ((phaseMeshSize C_param δ l : ℝ) ^ (q / 2) *
        (phaseLength l : ℝ) ^ (1 - q / 2) / (1 - q / 2)) := by
  classical
  let M := truncPhaseLen I l; let x := q / 2; have h1x : 0 < 1 - x := by dsimp [x]; linarith
  let K := fun u ↦ phasedSelectedArm C_param δ C l u ω
  let N := fun k m ↦ phasedPullCount C_param δ C l k m ω
  have hlog : 0 ≤ Real.log (phaseLength l : ℝ) := Real.log_nonneg (by exact_mod_cast (by
    linarith [phaseLength_ge_eight hl] : 1 ≤ phaseLength l))
  have hharm : ∀ k m,
      (∑ u ∈ (Icc 1 m).filter (fun u ↦ K u = k), 1 / (max 1 (N k (u - 1)) : ℝ) ^ x) =
      if N k m = 0 then 0 else 1 + ∑ τ ∈ Icc 1 (N k m - 1), 1 / (τ : ℝ) ^ x := by
    intro k m; induction m with | zero => simp [N, phasedPullCount_zero] | succ n ih =>
      rw [show Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) by ext; simp; omega, filter_insert]
      by_cases hk : K (n + 1) = k
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, sum_insert (by simp), ih, show N k (n + 1) =
          N k n + 1 by simp [N, K, phasedPullCount_succ, hk], Nat.add_sub_cancel]
        rcases Nat.eq_zero_or_pos (N k n) with hp0 | hp; · simp [hp0]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp.ne', ite_eq_right_iff.mpr fun h ↦ absurd h
          (Nat.succ_ne_zero _), max_eq_right (by exact_mod_cast hp), Nat.add_sub_cancel]
        conv_rhs => rw [show N k n = (N k n - 1) + 1 by omega, sum_Icc_succ_top (by omega)]
        rw [Nat.sub_add_cancel hp]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, ih, show N k (n + 1) = N k n by
          simp [N, K, phasedPullCount_succ, hk]]
  rw [show (∑ u ∈ Icc 1 M, (Real.log (phaseLength l : ℝ) / (max 1 (N (K u) (u - 1)) : ℝ)) ^ x) =
      (Real.log (phaseLength l : ℝ)) ^ x * ∑ u ∈ Icc 1 M, 1 / (max 1 (N (K u) (u - 1)) : ℝ) ^ x
      from by
        rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ ?_
        rw [Real.div_rpow hlog (by positivity), div_eq_mul_one_div]]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hlog x)
  rw [← sum_fiberwise_of_maps_to
    (fun u hu ↦ phasedSelectedArm_mem_rateLevels hC δ C l (mem_Icc.mp hu).1 ω)]
  refine (show (∑ k ∈ rateLevels C_param δ l, ∑ u ∈ (Icc 1 M).filter (fun u ↦ K u = k),
      1 / (max 1 (N (K u) (u - 1)) : ℝ) ^ x) ≤
      (∑ k ∈ rateLevels C_param δ l, (N k M : ℝ) ^ (1 - x)) / (1 - x) by
    rw [sum_div]; exact sum_le_sum fun k _ ↦ (sum_congr rfl fun u hu ↦ by
      rw [show K u = k from (mem_filter.mp hu).2]).trans_le
        (hharm k M ▸ harm_rpow_le (by dsimp [x]; linarith) (by dsimp [x]; linarith) _)).trans
    (div_le_div_of_nonneg_right ?_ h1x.le)
  have hpq : (1 / (1 - x)).HolderConjugate (1 / x) := by
    rw [Real.holderConjugate_iff]
    exact ⟨(one_lt_div h1x).mpr (by dsimp [x]; linarith), by field_simp; ring⟩
  have hh := Real.inner_le_Lp_mul_Lq (rateLevels C_param δ l)
    (fun k ↦ (N k M : ℝ) ^ (1 - x)) (fun _ ↦ 1) hpq
  simp only [mul_one, one_div_one_div, abs_one, Real.one_rpow, sum_const, nsmul_eq_mul] at hh
  have hcard : (rateLevels C_param δ l).card = phaseMeshSize C_param δ l := by
    rw [rateLevels_def, Nat.card_Icc]; have := phaseMeshSize_pos hC δ l; omega
  have hsN : (∑ k ∈ rateLevels C_param δ l, |(N k M : ℝ) ^ (1 - x)| ^ (1 / (1 - x))) = M := by
    have heq : ∀ k, |(N k M : ℝ) ^ (1 - x)| ^ (1 / (1 - x)) = (N k M : ℝ) := fun k ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel h1x.ne', Real.rpow_one]
    simp_rw [heq]; norm_cast; simp_rw [N, phasedPullCount_eq_sum]; rw [sum_comm]
    exact (sum_congr rfl fun τ hτ ↦ Finset.sum_ite_eq_of_mem _ _ _
      (phasedSelectedArm_mem_rateLevels hC δ C l (mem_Icc.mp hτ).1 ω)).trans (by simp)
  rw [hsN, hcard, mul_comm] at hh; exact hh.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast truncLen_le I l) h1x.le)
    (by positivity))

end Papers.arxiv_2512_12016

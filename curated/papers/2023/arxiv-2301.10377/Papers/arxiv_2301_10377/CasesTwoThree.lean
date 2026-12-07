module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederick Tang, Fareed Sheriff, Andrew
   Wang, "Online variable-weight scheduling with preempting on jobs with linear and exponential
   penalties", arXiv:2301.10377, https://arxiv.org/abs/2301.10377. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10377.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case 2 (Linear-Linear) and Case 3 (Exponential-Linear) Analyses

This module formalizes Section 3.2, Case 2 (lines 637–644) and Case 3 (lines 645–670) of
`arXiv:2301.10377`:

## Main results

* `hwf_max_weight_le`: at every timestep `t`, the maximum weight of any active linear job under
  a valid Highest-Weight-First (HWF) schedule is at most that of any valid schedule (line 638).
* `hwf_lin_competitive`: HWF is `|ιL|`-competitive against every valid schedule on linear jobs
  (lines 638–644).
* `lin_cost_during_lin_steps_le`: in any valid mixed schedule playing HWF on its linear slots,
  the linear flow-time cost accumulated during linear slots is at most `|ιL| * L_OPT`.
* `exp_lin_pairwise_ratio_le`, `exp_lin_ratio_le_log_add_one`, `exp_lin_ratio_le_log_of_lt`:
  the pairwise Case 3 bounds of lines 650–669, together with
  `exp_lin_literal_no_plus_one_counterexample` documenting why the `+ 1` term dropped at line 663
  is necessary when `M * k / s'_i = 1`.
* `lin_cost_during_exp_steps_le`: global bound on the linear flow-time cost accumulated during
  exponential slots of any valid mixed schedule.
-/

public section

namespace Papers.arxiv_2301_10377

section CaseTwoLinearHWF

/-- **Section 3.2, Case 2 (line 638)**: At every timestep `t`, if linear job `i` is active under
a valid HWF schedule `A`, then any valid schedule `S` also has an active linear job `j` at time
`t` with `(jobs i).weight ≤ (jobs j).weight`. -/
theorem hwf_max_weight_le {ιL : Type*} [Finite ιL]
    (jobs : ιL → LinearJob) {A S : Schedule ιL}
    (hA_val : IsValidSchedule (fun k ↦ (jobs k).release) (fun k ↦ (jobs k).procTime) A)
    (hA_hwf : IsHWF jobs A)
    (hS_val : IsValidSchedule (fun k ↦ (jobs k).release) (fun k ↦ (jobs k).procTime) S)
    (t : ℕ) {i : ιL}
    (hi : IsActive (fun k ↦ (jobs k).release) (fun k ↦ (jobs k).procTime) A i t) :
    ∃ j : ιL,
      IsActive (fun k ↦ (jobs k).release) (fun k ↦ (jobs k).procTime) S j t ∧
      (jobs i).weight ≤ (jobs j).weight := by
  classical
  let _ : Fintype ιL := Fintype.ofFinite ιL
  let r := fun k : ιL ↦ (jobs k).release
  let p := fun k : ιL ↦ (jobs k).procTime
  let W : ℝ := (jobs i).weight
  let Heavy : ℕ → Prop := fun τ ↦ ∃ k : ιL, IsActive r p A k τ ∧ W ≤ (jobs k).weight
  have hex_u : ∃ u : ℕ, u ≤ t ∧ ∀ τ, u ≤ τ → τ < t → Heavy τ :=
    ⟨t, le_rfl, fun τ h1 h2 ↦ by omega⟩
  let uStar : ℕ := Nat.find hex_u
  have huStar_spec := Nat.find_spec hex_u
  have huStar_le : uStar ≤ t := huStar_spec.1
  have huStar_heavy : ∀ τ, uStar ≤ τ → τ < t → Heavy τ := huStar_spec.2
  have hbefore : ∀ k : ιL, r k < uStar → W ≤ (jobs k).weight → p k ≤ workDone A k uStar := by
    intro k hrk hwk
    have hu_pos : 0 < uStar := by omega
    have hnot_prev : ¬ (uStar - 1 ≤ t ∧ ∀ τ, uStar - 1 ≤ τ → τ < t → Heavy τ) :=
      Nat.find_min hex_u (by omega)
    have hnot_h : ¬ Heavy (uStar - 1) := by
      intro hh
      apply hnot_prev
      refine ⟨by omega, fun τ h1 h2 ↦ ?_⟩
      by_cases heq : τ = uStar - 1
      · rwa [heq]
      · exact huStar_heavy τ (by omega) h2
    have hle_prev : p k ≤ workDone A k (uStar - 1) := by
      by_contra hlt
      push Not at hlt
      exact hnot_h ⟨k, (isActive_iff r p A k _).mpr ⟨by omega, hlt⟩, hwk⟩
    exact le_trans hle_prev (workDone_mono A k (by omega))
  let U : Finset ιL := Finset.univ.filter (fun k ↦ uStar ≤ r k ∧ r k ≤ t ∧ W ≤ (jobs k).weight)
  rcases (isValidSchedule_iff r p A).mp hA_val with ⟨_, _, hA_rel, _⟩
  rcases (isValidSchedule_iff r p S).mp hS_val with ⟨_, _, hS_rel, _⟩
  have hslot_U : ∀ τ, uStar ≤ τ → τ < t → ∃ a ∈ U, A τ = some a := by
    intro τ h1 h2
    rcases huStar_heavy τ h1 h2 with ⟨k₀, hk₀_act, hk₀_w⟩
    rcases (isHWF_iff jobs A).mp hA_hwf τ ⟨k₀, hk₀_act⟩ with ⟨a, hAa, ha_act, ha_max⟩
    have ha_act' := (isActive_iff r p A a τ).mp ha_act
    have hwa : W ≤ (jobs a).weight := le_trans hk₀_w (ha_max k₀ hk₀_act)
    have hra_ge : uStar ≤ r a := by
      by_contra hlt
      push Not at hlt
      have hge := le_trans (hbefore a hlt hwa) (workDone_mono A a h1)
      omega
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hra_ge, by omega, hwa⟩, hAa⟩
  have hA_sum_eq : ∑ k ∈ U, workDone A k t = t - uStar := by
    have hstep : ∀ τ, uStar ≤ τ → τ ≤ t → ∑ k ∈ U, workDone A k τ = τ - uStar := by
      intro τ h1 h2
      induction τ, h1 using Nat.le_induction with
      | base =>
        rw [Nat.sub_self]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        exact workDone_eq_zero_of_le_release hA_rel k (Finset.mem_filter.mp hk).2.1
      | succ m hm ih =>
        have hprev := ih (by omega)
        rcases hslot_U m hm (by omega) with ⟨a, haU, hAm⟩
        have hsum_succ : ∑ k ∈ U, workDone A k (m + 1) = (∑ k ∈ U, workDone A k m) + 1 := by
          rw [← Finset.add_sum_erase _ _ haU, ← Finset.add_sum_erase _ _ haU]
          rw [workDone_succ_eq_self A hAm]
          have hrest : ∑ k ∈ U.erase a, workDone A k (m + 1) =
              ∑ k ∈ U.erase a, workDone A k m := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hne : k ≠ a := (Finset.mem_erase.mp hk).1
            have hAne : A m ≠ some k := by
              rw [hAm]; exact fun h ↦ hne (Option.some.inj h).symm
            exact workDone_succ_of_ne A hAne
          rw [hrest]
          omega
        rw [hsum_succ, hprev]
        omega
    exact hstep t huStar_le le_rfl
  have hi' := (isActive_iff r p A i t).mp hi
  have hi_ge : uStar ≤ r i := by
    by_contra hlt
    push Not at hlt
    have hge := le_trans (hbefore i hlt le_rfl) (workDone_mono A i huStar_le)
    omega
  have hi_U : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_ge, hi'.1, le_rfl⟩
  have hlt_p : t - uStar < ∑ k ∈ U, p k := by
    rw [← hA_sum_eq]
    exact Finset.sum_lt_sum (fun k _ ↦ workDone_le_procTime hA_val k t) ⟨i, hi_U, hi'.2⟩
  have hS_sum_le : ∑ k ∈ U, workDone S k t ≤ t - uStar := by
    calc ∑ k ∈ U, workDone S k t
        = ∑ k ∈ U, (workDone S k t - workDone S k uStar) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [workDone_eq_zero_of_le_release hS_rel k (Finset.mem_filter.mp hk).2.1, Nat.sub_zero]
      _ ≤ t - uStar := sum_workDone_sub_le S U huStar_le
  have hS_lt : ∑ k ∈ U, workDone S k t < ∑ k ∈ U, p k := lt_of_le_of_lt hS_sum_le hlt_p
  have hex_S : ∃ k ∈ U, workDone S k t < p k := by
    by_contra hno
    push Not at hno
    have hge : ∑ k ∈ U, p k ≤ ∑ k ∈ U, workDone S k t := Finset.sum_le_sum hno
    omega
  rcases hex_S with ⟨j, hjU, hjw⟩
  rcases (Finset.mem_filter.mp hjU).2 with ⟨_, hjr, hjW⟩
  exact ⟨j, (isActive_iff r p S j t).mpr ⟨hjr, hjw⟩, hjW⟩

/-- In any valid linear schedule `A` (possibly leaving idle slots when exponential jobs run in a
mixed schedule), if every busy linear slot `A t = some l` chooses a maximum-weight active linear
job, then the active linear weight accumulated over busy linear slots is at most
`|ιL| * ∑ l, w_l * p_l ≤ |ιL| * linTotalCost jobs S`. -/
theorem lin_cost_during_busy_hwf_slots_le {ιL : Type*} [Fintype ιL]
    (jobs : ιL → LinearJob) {A S : Schedule ιL}
    (hA_val : IsValidSchedule (fun k ↦ (jobs k).release) (fun k ↦ (jobs k).procTime) A)
    (hA_slot_hwf : ∀ t l, A t = some l →
      ∀ l', IsActive (fun k ↦ (jobs k).release) (fun k ↦ (jobs k).procTime) A l' t →
        (jobs l').weight ≤ (jobs l).weight)
    (hS_val : IsValidSchedule (fun k ↦ (jobs k).release) (fun k ↦ (jobs k).procTime) S)
    {H : ℕ} (hH : ∀ t, H ≤ t → A t = none) :
    (by classical exact
      ∑ t ∈ (Finset.range H).filter (fun t ↦ (A t).isSome), activeLinWeight jobs A t) ≤
    (Fintype.card ιL : ℝ) * linTotalCost jobs S := by
  classical
  have hpt : ∀ t ∈ (Finset.range H).filter (fun t ↦ (A t).isSome),
      activeLinWeight jobs A t ≤
        (Fintype.card ιL : ℝ) *
          match A t with
          | some l => (jobs l).weight
          | none => 0 := by
    intro t ht
    have hsome : (A t).isSome := (Finset.mem_filter.mp ht).2
    cases hAt : A t with
    | none => rw [hAt] at hsome; simp at hsome
    | some l =>
      rw [activeLinWeight_eq_sum]
      calc ∑ l' : ιL,
              (if IsActive (fun k ↦ (jobs k).release) (fun k ↦ (jobs k).procTime) A l' t
               then (jobs l').weight else 0)
          ≤ ∑ _l' : ιL, (jobs l).weight := by
            refine Finset.sum_le_sum fun l' _ ↦ ?_
            by_cases hact : IsActive (fun k ↦ (jobs k).release) (fun k ↦ (jobs k).procTime) A l' t
            · simp only [hact, ↓reduceIte]
              exact hA_slot_hwf t l hAt l' hact
            · simp only [hact, ↓reduceIte]
              exact le_of_lt (jobs l).weight_pos
        _ = (Fintype.card ιL : ℝ) * (jobs l).weight := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum_w :
      ∑ t ∈ (Finset.range H).filter (fun t ↦ (A t).isSome),
        (match A t with | some l => (jobs l).weight | none => 0) =
      ∑ l : ιL, (jobs l).weight * ((jobs l).procTime : ℝ) := by
    have hpart :
        ∑ t ∈ (Finset.range H).filter (fun t ↦ (A t).isSome),
          (match A t with | some l => (jobs l).weight | none => 0) =
        ∑ l : ιL, ∑ _t ∈ (Finset.range H).filter (fun t ↦ A t = some l), (jobs l).weight := by
      have hunion : (Finset.range H).filter (fun t ↦ (A t).isSome) =
          Finset.univ.biUnion (fun l : ιL ↦ (Finset.range H).filter (fun t ↦ A t = some l)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_univ,
          true_and]
        cases A t <;> simp
      have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset ιL) : Set ιL)
          (fun l : ιL ↦ (Finset.range H).filter (fun t ↦ A t = some l)) := by
        intro l₁ _ l₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro t h1 h2
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        rw [e1] at e2
        exact hne (Option.some.inj e2)
      rw [hunion, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun t ht ↦ ?_
      rw [(Finset.mem_filter.mp ht).2]
    rw [hpart]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hwd : workDone A l H = ((Finset.range H).filter (fun t ↦ A t = some l)).card :=
      workDone_eq_card_of_mem_iff A l H _ fun τ ↦ by simp
    rcases (isValidSchedule_iff _ _ A).mp hA_val with ⟨H', hH'_idle, _, hH'_done⟩
    have hdone_H : workDone A l H = (jobs l).procTime := by
      rcases le_total H H' with hle | hle
      · rw [← hH'_done l]
        exact (workDone_eq_of_idle_ge hH l hle).symm
      · rw [workDone_eq_of_idle_ge hH'_idle l hle, hH'_done l]
    exact_mod_cast hwd.symm.trans hdone_H
  have h1 := Finset.sum_le_sum hpt
  rw [← Finset.mul_sum, hsum_w] at h1
  have h2 := sum_weight_mul_procTime_le_linTotalCost jobs hS_val
  have hcard_nn : (0 : ℝ) ≤ (Fintype.card ιL : ℝ) := Nat.cast_nonneg _
  exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hcard_nn)

/-- **Section 3.2, Case 2 (lines 638–644)**: Highest-Weight-First (HWF) is `|ιL|`-competitive
against every valid schedule on linear jobs. -/
theorem hwf_lin_competitive {ιL : Type*} [Fintype ιL]
    (jobs : ιL → LinearJob) {A S : Schedule ιL}
    (hA_val : IsValidSchedule (fun k ↦ (jobs k).release) (fun k ↦ (jobs k).procTime) A)
    (hA_hwf : IsHWF jobs A)
    (hS_val : IsValidSchedule (fun k ↦ (jobs k).release) (fun k ↦ (jobs k).procTime) S) :
    linTotalCost jobs A ≤ (Fintype.card ιL : ℝ) * linTotalCost jobs S := by
  classical
  rcases (isValidSchedule_iff _ _ A).mp hA_val with ⟨H, hH, _, _⟩
  rw [linTotalCost_eq_sum_active_weight jobs hA_val hH]
  have hslot_hwf : ∀ t l, A t = some l →
      ∀ l', IsActive (fun k ↦ (jobs k).release) (fun k ↦ (jobs k).procTime) A l' t →
        (jobs l').weight ≤ (jobs l).weight := by
    intro t l hAt l' hl'
    rcases (isHWF_iff jobs A).mp hA_hwf t ⟨l', hl'⟩ with ⟨c, hAc, _, hc_max⟩
    rw [hAt] at hAc
    have hlc : l = c := Option.some.inj hAc
    subst hlc
    exact hc_max l' hl'
  have hbusy := lin_cost_during_busy_hwf_slots_le jobs hA_val hslot_hwf hS_val hH
  have hEq : ∑ t ∈ Finset.range H, activeLinWeight jobs A t =
      ∑ t ∈ (Finset.range H).filter (fun t ↦ (A t).isSome), activeLinWeight jobs A t := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hs : (A t).isSome
    · simp [hs]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rw [activeLinWeight_eq_sum]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hnot : ¬ IsActive (fun k ↦ (jobs k).release) (fun k ↦ (jobs k).procTime) A l t := by
        intro hact
        rcases (isHWF_iff jobs A).mp hA_hwf t ⟨l, hact⟩ with ⟨c, hAc, _, _⟩
        rw [hAc] at hs
        simp at hs
      simp [hnot]
  rw [hEq]
  exact hbusy

end CaseTwoLinearHWF

section CaseThreeExpLin

/-- Elementary exponential growth bound: for `x ≥ 2` and any real `α`,
`α / x ^ α ≤ 1 / (Real.exp 1 * Real.log x)` and `α / x ^ α ≤ 1` (and `α ≤ x ^ α`). -/
theorem alpha_div_rpow_le_one {x α : ℝ} (hx : 2 ≤ x) :
    α / x ^ α ≤ 1 / (Real.exp 1 * Real.log x) ∧ α / x ^ α ≤ 1 ∧ α ≤ x ^ α := by
  have hx0 : 0 < x := by linarith
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlogx_pos : 0 < Real.log x := by linarith
  have hexp1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hexp1_pos : 0 < Real.exp 1 := by linarith
  have hprod_gt : 1 < Real.exp 1 * Real.log x := by nlinarith
  have hxr_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx0 α
  have hu : α * Real.log x ≤ Real.exp (α * Real.log x - 1) := by
    have := Real.add_one_le_exp (α * Real.log x - 1)
    linarith
  have hexp_eq : Real.exp (α * Real.log x - 1) = x ^ α / Real.exp 1 := by
    rw [Real.exp_sub, Real.rpow_def_of_pos hx0, mul_comm (Real.log x) α]
  rw [hexp_eq] at hu
  have h1 : α / x ^ α ≤ 1 / (Real.exp 1 * Real.log x) := by
    rw [div_le_div_iff₀ hxr_pos (by positivity)]
    have h2 : α * Real.log x * Real.exp 1 ≤ x ^ α := (le_div_iff₀ hexp1_pos).mp hu
    linarith
  have h2 : 1 / (Real.exp 1 * Real.log x) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h3 : α / x ^ α ≤ 1 := le_trans h1 h2
  have h4 : α ≤ x ^ α := (div_le_one hxr_pos).mp h3
  exact ⟨h1, h3, h4⟩

/-- **Section 3.2, Case 3 (line 650)**: Pairwise ratio upper bound when exponential job `i`
(with current penalty `s' ≥ s > 0` and remaining processing time `t_i`) delays `k` linear jobs
with weights `0 < w_j ≤ M` and processing times `tl_j ≥ 1`. -/
theorem exp_lin_pairwise_ratio_le {x M s s' : ℝ} {t_i k : ℕ}
    (hx : 2 ≤ x) (hM : 0 < M) (hs : 0 < s) (hss' : s ≤ s')
    (w : Fin k → ℝ) (hw_pos : ∀ j, 0 < w j) (hw_le : ∀ j, w j ≤ M)
    (tl : Fin k → ℕ) (htl : ∀ j, 1 ≤ tl j) :
    ((t_i : ℝ) * ∑ j : Fin k, w j) /
      (s' * x ^ (t_i + ∑ j : Fin k, tl j) + ∑ j : Fin k, w j) ≤
    ((t_i : ℝ) / x ^ t_i) * (M / s) * ((k : ℝ) / x ^ k) := by
  have hx0 : 0 < x := by linarith
  have hs' : 0 < s' := lt_of_lt_of_le hs hss'
  have hsum_w_nn : 0 ≤ ∑ j : Fin k, w j := Finset.sum_nonneg fun j _ ↦ le_of_lt (hw_pos j)
  have hsum_w_le : ∑ j : Fin k, w j ≤ (k : ℝ) * M := by
    calc ∑ j : Fin k, w j ≤ ∑ _j : Fin k, M := Finset.sum_le_sum fun j _ ↦ hw_le j
      _ = (k : ℝ) * M := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_tl_ge : k ≤ ∑ j : Fin k, tl j := by
    calc k = ∑ _j : Fin k, 1 := by simp
      _ ≤ ∑ j : Fin k, tl j := Finset.sum_le_sum fun j _ ↦ htl j
  have hpow_ge : x ^ (t_i + k) ≤ x ^ (t_i + ∑ j : Fin k, tl j) :=
    pow_le_pow_right₀ (by linarith) (Nat.add_le_add_left hsum_tl_ge t_i)
  have hden_ge : s * x ^ (t_i + k) ≤ s' * x ^ (t_i + ∑ j : Fin k, tl j) + ∑ j : Fin k, w j := by
    have h1 : s * x ^ (t_i + k) ≤ s' * x ^ (t_i + ∑ j : Fin k, tl j) :=
      mul_le_mul hss' hpow_ge (pow_nonneg (le_of_lt hx0) _) (le_of_lt hs')
    linarith
  have hden_pos : 0 < s * x ^ (t_i + k) := mul_pos hs (pow_pos hx0 _)
  have hnum_le : (t_i : ℝ) * ∑ j : Fin k, w j ≤ (t_i : ℝ) * ((k : ℝ) * M) :=
    mul_le_mul_of_nonneg_left hsum_w_le (Nat.cast_nonneg t_i)
  calc ((t_i : ℝ) * ∑ j : Fin k, w j) /
          (s' * x ^ (t_i + ∑ j : Fin k, tl j) + ∑ j : Fin k, w j)
      ≤ ((t_i : ℝ) * ((k : ℝ) * M)) / (s * x ^ (t_i + k)) :=
        div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
    _ = ((t_i : ℝ) / x ^ t_i) * (M / s) * ((k : ℝ) / x ^ k) := by
        rw [pow_add]
        field_simp [ne_of_gt hs, ne_of_gt (pow_pos hx0 t_i), ne_of_gt (pow_pos hx0 k)]

/-- **Section 3.2, Case 3 (lines 654–663)**: When `t_i = log_x(M * k / s') + α` with `α > 0`
and `log_x(M * k / s') ≥ 0`, the ratio `(t_i * k * M) / (s' * x^(t_i + k) + k * M)` is at most
`log_x(M * k / s') / x^(k + α) + α / x^(k + α) ≤ log_x(M * k / s') + 1`. -/
theorem exp_lin_ratio_le_log_add_one {x M s' α : ℝ} {k : ℕ}
    (hx : 2 ≤ x) (hM : 0 < M) (hs' : 0 < s') (hk : 1 ≤ k) (hα : 0 < α)
    (hlog_nn : 0 ≤ Real.logb x (M * (k : ℝ) / s')) :
    let t_i := Real.logb x (M * (k : ℝ) / s') + α
    (t_i * (k : ℝ) * M) / (s' * x ^ (t_i + (k : ℝ)) + (k : ℝ) * M) ≤
      Real.logb x (M * (k : ℝ) / s') / x ^ ((k : ℝ) + α) + α / x ^ ((k : ℝ) + α) ∧
    (t_i * (k : ℝ) * M) / (s' * x ^ (t_i + (k : ℝ)) + (k : ℝ) * M) ≤
      Real.logb x (M * (k : ℝ) / s') + 1 := by
  intro t_i
  have hx0 : 0 < x := by linarith
  have hxne1 : x ≠ 1 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMk_pos : 0 < M * (k : ℝ) := mul_pos hM hk_pos
  have hdiv_pos : 0 < M * (k : ℝ) / s' := div_pos hMk_pos hs'
  have hpow_eq : s' * x ^ (t_i + (k : ℝ)) = x ^ ((k : ℝ) + α) * ((k : ℝ) * M) := by
    have hexp : t_i + (k : ℝ) = Real.logb x (M * (k : ℝ) / s') + ((k : ℝ) + α) := by
      dsimp only [t_i]; ring
    rw [hexp, Real.rpow_add hx0, Real.rpow_logb hx0 hxne1 hdiv_pos]
    field_simp [ne_of_gt hs']
  have hka_pos : 0 < x ^ ((k : ℝ) + α) := Real.rpow_pos_of_pos hx0 _
  have hden_ge : x ^ ((k : ℝ) + α) * ((k : ℝ) * M) ≤
      s' * x ^ (t_i + (k : ℝ)) + (k : ℝ) * M := by
    rw [hpow_eq]; linarith
  have h1 : (t_i * (k : ℝ) * M) / (s' * x ^ (t_i + (k : ℝ)) + (k : ℝ) * M) ≤
      Real.logb x (M * (k : ℝ) / s') / x ^ ((k : ℝ) + α) + α / x ^ ((k : ℝ) + α) := by
    have hle := div_le_div_of_nonneg_left (a := t_i * (k : ℝ) * M)
      (by dsimp only [t_i]; positivity) (by positivity) hden_ge
    have hEq : (t_i * (k : ℝ) * M) / (x ^ ((k : ℝ) + α) * ((k : ℝ) * M)) =
        Real.logb x (M * (k : ℝ) / s') / x ^ ((k : ℝ) + α) + α / x ^ ((k : ℝ) + α) := by
      dsimp only [t_i]
      field_simp [ne_of_gt hka_pos, ne_of_gt hk_pos, ne_of_gt hM]
    rwa [hEq] at hle
  refine ⟨h1, le_trans h1 ?_⟩
  have hka_ge1 : (1 : ℝ) ≤ x ^ ((k : ℝ) + α) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hterm1 : Real.logb x (M * (k : ℝ) / s') / x ^ ((k : ℝ) + α) ≤
      Real.logb x (M * (k : ℝ) / s') :=
    div_le_self hlog_nn hka_ge1
  have hα_le : α / x ^ α ≤ 1 := (alpha_div_rpow_le_one (α := α) hx).2.1
  have hxk_ge1 : (1 : ℝ) ≤ x ^ (k : ℝ) := Real.one_le_rpow (by linarith) (Nat.cast_nonneg k)
  have hterm2 : α / x ^ ((k : ℝ) + α) ≤ 1 := by
    rw [Real.rpow_add hx0]
    have hxa_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx0 α
    calc α / (x ^ (k : ℝ) * x ^ α) ≤ α / (1 * x ^ α) :=
          div_le_div_of_nonneg_left (le_of_lt hα) (by positivity)
            (mul_le_mul_of_nonneg_right hxk_ge1 (le_of_lt hxa_pos))
      _ = α / x ^ α := by rw [one_mul]
      _ ≤ 1 := hα_le
  linarith

/-- **Section 3.2, Case 3 (lines 664–669)**: When `0 ≤ t_i ≤ log_x(M * k / s')`, the ratio
`(t_i * k * M) / (s' * x^(t_i + k) + k * M)` is bounded directly by `t_i ≤ log_x(M * k / s')`. -/
theorem exp_lin_ratio_le_log_of_lt {x M s' t_i : ℝ} {k : ℕ}
    (hx : 2 ≤ x) (hM : 0 < M) (hs' : 0 < s') (hk : 1 ≤ k)
    (ht_nn : 0 ≤ t_i) (ht_le : t_i ≤ Real.logb x (M * (k : ℝ) / s')) :
    (t_i * (k : ℝ) * M) / (s' * x ^ (t_i + (k : ℝ)) + (k : ℝ) * M) ≤
      Real.logb x (M * (k : ℝ) / s') := by
  have hx0 : 0 < x := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMk_pos : 0 < (k : ℝ) * M := mul_pos hk_pos hM
  have hpow_pos : 0 < s' * x ^ (t_i + (k : ℝ)) := mul_pos hs' (Real.rpow_pos_of_pos hx0 _)
  calc (t_i * (k : ℝ) * M) / (s' * x ^ (t_i + (k : ℝ)) + (k : ℝ) * M)
      ≤ (t_i * (k : ℝ) * M) / ((k : ℝ) * M) :=
        div_le_div_of_nonneg_left (by positivity) hMk_pos (by linarith)
    _ = t_i := by field_simp [ne_of_gt hk_pos, ne_of_gt hM]
    _ ≤ Real.logb x (M * (k : ℝ) / s') := ht_le

/-- **Formalization note witness (Section 3.2, Case 3, lines 663 and 670)**: Without the `+ 1`
additive term dropped at line 663, the literal bound `≤ log_x(M * k / s')` fails at
`x = 2, M = s' = 1, k = 1, t_i = 1`, where the ratio is `1 / 5 > 0 = log_2(1)`. -/
theorem exp_lin_literal_no_plus_one_counterexample :
    Real.logb 2 ((1 : ℝ) * (1 : ℕ) / 1) <
      ((1 : ℝ) * (1 : ℕ) * 1) / (1 * (2 : ℝ) ^ ((1 : ℝ) + (1 : ℕ)) + (1 : ℕ) * 1) := by
  have hlog : Real.logb 2 ((1 : ℝ) * (1 : ℕ) / 1) = 0 := by simp [Real.logb]
  rw [hlog]
  norm_num

/-- Global bound on linear flow-time cost accumulated during exponential slots of ANY valid
mixed schedule `A`: letting `M = maxLinWeight lin`, `sMin = minStartPenalty exp`,
`n = |ιL| + |ιE|`, and `Λ = max 0 (log_x(M * n / sMin))`, we have
`∑_{t ∈ T_E} activeLinWeight lin (restrictLin A) t ≤ |ιE| * Λ * L_OPT + (Λ + 1) * E_OPT`. -/
theorem lin_cost_during_exp_steps_le {ιL ιE : Type*}
    [Fintype ιL] [Nonempty ιL] [Fintype ιE] [Nonempty ιE]
    {x : ℝ} (hx : 2 ≤ x) (lin : ιL → LinearJob) (exp : ιE → ExpJob)
    {A : Schedule (ιL ⊕ ιE)}
    (hA_val : IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) A)
    {S_L : Schedule ιL}
    (hSL_val : IsValidSchedule (fun l ↦ (lin l).release) (fun l ↦ (lin l).procTime) S_L)
    {S_E : Schedule ιE}
    (hSE_val : IsValidSchedule (fun e ↦ (exp e).release) (fun e ↦ (exp e).procTime) S_E)
    {H : ℕ} (hH : ∀ t, H ≤ t → A t = none) :
    let M := maxLinWeight lin
    let sMin := minStartPenalty exp
    let n : ℕ := Fintype.card ιL + Fintype.card ιE
    let Λ : ℝ := max 0 (Real.logb x (M * (n : ℝ) / sMin))
    (by classical exact
      ∑ t ∈ (Finset.range H).filter (fun t ↦ (restrictExp A t).isSome),
        activeLinWeight lin (restrictLin A) t) ≤
    (Fintype.card ιE : ℝ) * Λ * linTotalCost lin S_L + (Λ + 1) * expTotalCost x exp S_E := by
  classical
  intro M sMin n Λ
  have hx0 : 0 < x := by linarith
  have hxne1 : x ≠ 1 := by linarith
  have hM_pos : 0 < M := maxLinWeight_pos lin
  have hs_pos : 0 < sMin := minStartPenalty_pos exp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < Fintype.card ιL := Fintype.card_pos
    have : 0 < n := by omega
    exact Nat.cast_pos.mpr this
  let W_L : ℝ := ∑ l : ιL, (lin l).weight
  have hWL_nn : 0 ≤ W_L := Finset.sum_nonneg fun l _ ↦ le_of_lt (lin l).weight_pos
  have hWL_le_LOPT : W_L ≤ linTotalCost lin S_L := by
    calc W_L = ∑ l : ιL, (lin l).weight * 1 := by simp [W_L]
      _ ≤ ∑ l : ιL, (lin l).weight * ((lin l).procTime : ℝ) := by
            refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_
              (le_of_lt (lin l).weight_pos)
            exact_mod_cast (lin l).procTime_pos
      _ ≤ linTotalCost lin S_L := sum_weight_mul_procTime_le_linTotalCost lin hSL_val
  have hWL_le_Mn : W_L ≤ M * (n : ℝ) := by
    have h1 : W_L ≤ (Fintype.card ιL : ℝ) * M := by
      calc W_L ≤ ∑ _l : ιL, M := Finset.sum_le_sum fun l _ ↦ weight_le_maxLinWeight lin l
        _ = (Fintype.card ιL : ℝ) * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 : (Fintype.card ιL : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    nlinarith
  have hact_le_WL : ∀ t, activeLinWeight lin (restrictLin A) t ≤ W_L := by
    intro t
    rw [activeLinWeight_eq_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    by_cases hact :
        IsActive (fun j ↦ (lin j).release) (fun j ↦ (lin j).procTime) (restrictLin A) l t
    · simp [hact]
    · simp [hact, le_of_lt (lin l).weight_pos]
  have hTE_card :
      ((Finset.range H).filter (fun t ↦ (restrictExp A t).isSome)).card =
      ∑ e : ιE, (exp e).procTime := by
    have hA_E := isValidSchedule_restrictExp hA_val
    rcases (isValidSchedule_iff _ _ (restrictExp A)).mp hA_E with ⟨H', hH'_idle, _, hH'_done⟩
    have hH_E : ∀ t, H ≤ t → restrictExp A t = none := fun t ht ↦
      restrictExp_eq_none_of_none (hH t ht)
    rw [← sum_workDone_eq_busy_card (restrictExp A) H]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rcases le_total H H' with hle | hle
    · rw [← hH'_done e]
      exact (workDone_eq_of_idle_ge hH_E e hle).symm
    · rw [workDone_eq_of_idle_ge hH'_idle e hle, hH'_done e]
  have hLHS_le :
      ∑ t ∈ (Finset.range H).filter (fun t ↦ (restrictExp A t).isSome),
        activeLinWeight lin (restrictLin A) t ≤
      ∑ e : ιE, ((exp e).procTime : ℝ) * W_L := by
    calc ∑ t ∈ (Finset.range H).filter (fun t ↦ (restrictExp A t).isSome),
            activeLinWeight lin (restrictLin A) t
        ≤ ∑ _t ∈ (Finset.range H).filter (fun t ↦ (restrictExp A t).isSome), W_L :=
          Finset.sum_le_sum fun t _ ↦ hact_le_WL t
      _ = (((Finset.range H).filter (fun t ↦ (restrictExp A t).isSome)).card : ℝ) * W_L := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (∑ e : ιE, ((exp e).procTime : ℝ)) * W_L := by
          rw [hTE_card]; push_cast; rfl
      _ = ∑ e : ιE, ((exp e).procTime : ℝ) * W_L := Finset.sum_mul _ _ _
  have hΛ_nn : 0 ≤ Λ := le_max_left _ _
  have hper_e : ∀ e : ιE,
      ((exp e).procTime : ℝ) * W_L ≤
      Λ * linTotalCost lin S_L + (Λ + 1) * ((exp e).startPenalty * x ^ (exp e).procTime) := by
    intro e
    have hse_ge : sMin ≤ (exp e).startPenalty := minStartPenalty_le_startPenalty exp e
    have hse_pos : 0 < (exp e).startPenalty := (exp e).startPenalty_pos
    have hEterm_nn : 0 ≤ (Λ + 1) * ((exp e).startPenalty * x ^ (exp e).procTime) := by positivity
    have hLterm_nn : 0 ≤ Λ * linTotalCost lin S_L := by
      have : 0 ≤ linTotalCost lin S_L := le_trans hWL_nn hWL_le_LOPT
      positivity
    by_cases hp : ((exp e).procTime : ℝ) ≤ Λ
    · have h1 : ((exp e).procTime : ℝ) * W_L ≤ Λ * linTotalCost lin S_L :=
        mul_le_mul hp hWL_le_LOPT hWL_nn hΛ_nn
      linarith
    · push Not at hp
      let α : ℝ := ((exp e).procTime : ℝ) - Λ
      have hα_pos : 0 < α := by dsimp only [α]; linarith
      have hxΛ_ge : M * (n : ℝ) / sMin ≤ x ^ Λ := by
        have hlog_le : Real.logb x (M * (n : ℝ) / sMin) ≤ Λ := le_max_right _ _
        calc M * (n : ℝ) / sMin = x ^ Real.logb x (M * (n : ℝ) / sMin) :=
              (Real.rpow_logb hx0 hxne1 (by positivity)).symm
          _ ≤ x ^ Λ := Real.rpow_le_rpow_of_exponent_le (by linarith) hlog_le
      have hpow_ge : (M * (n : ℝ) / sMin) * x ^ α ≤ x ^ (exp e).procTime := by
        have hEq : (exp e).procTime = (exp e).procTime := rfl
        have hrpow : x ^ (exp e).procTime = x ^ Λ * x ^ α := by
          rw [← Real.rpow_add hx0, ← Real.rpow_natCast]
          congr 1; dsimp only [α]; ring
        rw [hrpow]
        exact mul_le_mul_of_nonneg_right hxΛ_ge (le_of_lt (Real.rpow_pos_of_pos hx0 α))
      have hse_pow_ge : W_L * x ^ α ≤ (exp e).startPenalty * x ^ (exp e).procTime := by
        have h1 : sMin * ((M * (n : ℝ) / sMin) * x ^ α) = M * (n : ℝ) * x ^ α := by
          field_simp [ne_of_gt hs_pos]
        have h2 : M * (n : ℝ) * x ^ α ≤ (exp e).startPenalty * x ^ (exp e).procTime := by
          rw [← h1]
          exact mul_le_mul hse_ge hpow_ge (by positivity) (le_of_lt hse_pos)
        have h3 : W_L * x ^ α ≤ M * (n : ℝ) * x ^ α :=
          mul_le_mul_of_nonneg_right hWL_le_Mn (le_of_lt (Real.rpow_pos_of_pos hx0 α))
        exact le_trans h3 h2
      have hα_le_xα : α ≤ x ^ α := (alpha_div_rpow_le_one (α := α) hx).2.2
      have hxα_ge1 : (1 : ℝ) ≤ x ^ α := Real.one_le_rpow (by linarith) (le_of_lt hα_pos)
      have hp_le : ((exp e).procTime : ℝ) ≤ (Λ + 1) * x ^ α := by
        have hp_eq : ((exp e).procTime : ℝ) = Λ + α := by dsimp only [α]; ring
        rw [hp_eq]
        nlinarith
      have hbound : ((exp e).procTime : ℝ) * W_L ≤
          (Λ + 1) * ((exp e).startPenalty * x ^ (exp e).procTime) := by
        calc ((exp e).procTime : ℝ) * W_L
            ≤ ((Λ + 1) * x ^ α) * W_L := mul_le_mul_of_nonneg_right hp_le hWL_nn
          _ = (Λ + 1) * (W_L * x ^ α) := by ring
          _ ≤ (Λ + 1) * ((exp e).startPenalty * x ^ (exp e).procTime) :=
              mul_le_mul_of_nonneg_left hse_pow_ge (by linarith)
      linarith
  have hsum_e := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) ↦ hper_e e
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum_e
  have hEOPT := sum_startPenalty_mul_pow_le_expTotalCost (by linarith : 1 ≤ x) exp hSE_val
  have hsum_e' : (Fintype.card ιE : ℝ) * (Λ * linTotalCost lin S_L) +
      (Λ + 1) * ∑ e : ιE, (exp e).startPenalty * x ^ (exp e).procTime ≤
      (Fintype.card ιE : ℝ) * Λ * linTotalCost lin S_L + (Λ + 1) * expTotalCost x exp S_E := by
    have h1 := mul_le_mul_of_nonneg_left hEOPT (by linarith : 0 ≤ Λ + 1)
    linarith
  exact le_trans (le_trans hLHS_le hsum_e) hsum_e'

end CaseThreeExpLin

end Papers.arxiv_2301_10377

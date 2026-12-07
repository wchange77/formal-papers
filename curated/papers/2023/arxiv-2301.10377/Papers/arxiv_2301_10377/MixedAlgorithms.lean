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
import Papers.arxiv_2301_10377.CasesTwoThree
import Papers.arxiv_2301_10377.ExpCompetitiveness
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case 4 (Linear-Exponential), Algorithm 1, Algorithm 2 (Section 4), and Non-Vacuity Witnesses

This module completes the formalization of Sections 3.2 and 4 of `arXiv:2301.10377`:

## Main results

* `alg1_scaled_exp_competitive`: Case 4 exponential bound for the scale-invariant threshold
  algorithm (`θ = √(M * s_min)`): `E_Alg ≤ ((2x - 1) / (x - 1)) * √(M / s_min) * E_OPT`
  for every `x > 1` and `M ≥ s_min > 0` (lines 671–686).
* `alg1_scaled_competitive_general` and `alg1_scaled_competitive_paper_bound`: overall
  competitive ratio of the scale-invariant threshold algorithm, matching the paper's exact
  `((2x - 1) / (x - 1)) * √(M / s_min) + n * log_x(M * n / s_min)` (and `4 * √(M / s_min) +
  n * log_x(M * n / s_min)`) bound whenever `x ≥ 2`, `M ≥ s_min`, and `M * n / s_min ≥ x`
  (lines 686–698).
* `alg1_literal_threshold_unbounded` and `alg1_literal_threshold_refuted_concrete`: formalization-
  note counterexamples proving that the literal non-scale-invariant threshold `θ = √(M / s_min)`
  stated at line 467 admits unbounded competitive ratio even at `M / s_min = 1` (exceeding the
  claimed bound `6` by over `158×` at `K = 10`).
* `isHPF_restrictExp_of_isExpFirstAlg`, `alg2_competitive_general`, and
  `alg2_competitive_paper_bound`: unconditional competitive ratio of Section 4's
  `IsExpFirstAlg` and its exact `n * log_x(M * n / s_min)` bound in the large-ratio regime
  `M * n / s_min ≥ x ^ 4` (lines 699–701), paired with `alg2_literal_unguarded_counterexample`.
* `mixed_algorithms_nonvacuity_witness`: unconditional non-degenerate joint-hypothesis witness
  (`|ιL| = 2`, `|ιE| = 2`, `n = 4`, `x = 2`, `M = 16`, `s_min = 1`) for the headline bounds.
-/

public section

namespace Papers.arxiv_2301_10377

section SharedMixedLinearBound

/-- Total linear flow-time cost of a valid mixed schedule `A` that plays HWF on its linear
slots and is never idle while a linear job is active:
`linTotalCost lin (restrictLin A) ≤ (|ιL| + |ιE| * Λ) * L_OPT + (Λ + 1) * E_OPT`. -/
private lemma mixed_lin_cost_le {ιL ιE : Type*}
    [Fintype ιL] [Nonempty ιL] [Fintype ιE] [Nonempty ιE]
    {x : ℝ} (hx : 2 ≤ x) (lin : ιL → LinearJob) (exp : ιE → ExpJob)
    {A S : Schedule (ιL ⊕ ιE)}
    (hA_val : IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) A)
    (hS_val : IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) S)
    (hA_lin_hwf : ∀ t l, A t = some (Sum.inl l) →
      ∀ l', IsActive (fun k ↦ (lin k).release) (fun k ↦ (lin k).procTime) (restrictLin A) l' t →
        (lin l').weight ≤ (lin l).weight)
    (hA_no_lin_idle : ∀ t, A t = none →
      ¬ ∃ l, IsActive (fun k ↦ (lin k).release) (fun k ↦ (lin k).procTime) (restrictLin A) l t) :
    let M := maxLinWeight lin
    let sMin := minStartPenalty exp
    let n : ℕ := Fintype.card ιL + Fintype.card ιE
    let Λ : ℝ := max 0 (Real.logb x (M * (n : ℝ) / sMin))
    linTotalCost lin (restrictLin A) ≤
      ((Fintype.card ιL : ℝ) + (Fintype.card ιE : ℝ) * Λ) * linTotalCost lin (restrictLin S) +
        (Λ + 1) * expTotalCost x exp (restrictExp S) := by
  classical
  intro M sMin n Λ
  rcases (isValidSchedule_iff _ _ A).mp hA_val with ⟨H, hH, _, _⟩
  have hA_L := isValidSchedule_restrictLin hA_val
  have hS_L := isValidSchedule_restrictLin hS_val
  have hS_E := isValidSchedule_restrictExp hS_val
  have hH_L : ∀ t, H ≤ t → restrictLin A t = none := fun t ht ↦
    restrictLin_eq_none_of_none (hH t ht)
  rw [linTotalCost_eq_sum_active_weight lin hA_L hH_L]
  let TL := (Finset.range H).filter (fun t ↦ (restrictLin A t).isSome)
  let TE := (Finset.range H).filter (fun t ↦ (restrictExp A t).isSome)
  have hdisj : Disjoint TL TE := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    have hL := (Finset.mem_filter.mp h1).2
    have hE := (Finset.mem_filter.mp h2).2
    cases hAt : A t with
    | none => rw [restrictLin_eq_none_of_none hAt] at hL; simp at hL
    | some j =>
      cases j with
      | inl l => rw [restrictExp_eq_none_of_inl hAt] at hE; simp at hE
      | inr e => rw [restrictLin_eq_none_of_inr hAt] at hL; simp at hL
  have hsplit : ∑ t ∈ Finset.range H, activeLinWeight lin (restrictLin A) t =
      (∑ t ∈ TL, activeLinWeight lin (restrictLin A) t) +
      (∑ t ∈ TE, activeLinWeight lin (restrictLin A) t) := by
    rw [← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)) fun t ht hnot ↦ ?_
    have hAt : A t = none := by
      cases h : A t with
      | none => rfl
      | some j =>
        exfalso
        apply hnot
        cases j with
        | inl l =>
          exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨ht, by rw [restrictLin_eq_some_of_inl h]; rfl⟩)
        | inr e =>
          exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨ht, by rw [restrictExp_eq_some_of_inr h]; rfl⟩)
    rw [activeLinWeight_eq_sum]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hno : ¬ IsActive (fun k ↦ (lin k).release) (fun k ↦ (lin k).procTime)
        (restrictLin A) l t := fun hact ↦ hA_no_lin_idle t hAt ⟨l, hact⟩
    simp [hno]
  have hL_bound : ∑ t ∈ TL, activeLinWeight lin (restrictLin A) t ≤
      (Fintype.card ιL : ℝ) * linTotalCost lin (restrictLin S) := by
    have hslot : ∀ t l, restrictLin A t = some l →
        ∀ l', IsActive (fun k ↦ (lin k).release) (fun k ↦ (lin k).procTime) (restrictLin A) l' t →
          (lin l').weight ≤ (lin l).weight := fun t l hAl ↦
      hA_lin_hwf t l ((restrictLin_eq_some_iff A t l).mp hAl)
    have hb := lin_cost_during_busy_hwf_slots_le lin hA_L hslot hS_L hH_L
    convert hb
  have hE_bound : ∑ t ∈ TE, activeLinWeight lin (restrictLin A) t ≤
      (Fintype.card ιE : ℝ) * Λ * linTotalCost lin (restrictLin S) +
        (Λ + 1) * expTotalCost x exp (restrictExp S) := by
    have hb := lin_cost_during_exp_steps_le hx lin exp hA_val hS_L hS_E hH
    convert hb
  rw [hsplit]
  linarith

end SharedMixedLinearBound

section CaseFourAndScaledAlg1

/-- Helper: in any valid schedule `S`, `expPotential x (exp e) (workDone S e t) t` is
monotone nondecreasing in `t` for `x ≥ 1`. -/
private lemma expPotential_mono_along_schedule {ιE : Type*} {x : ℝ} (hx : 1 ≤ x)
    (job : ExpJob) (S : Schedule ιE) (e : ιE) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    expPotential x job (workDone S e t₁) t₁ ≤ expPotential x job (workDone S e t₂) t₂ := by
  have hx0 : 0 < x := by linarith
  induction t₂, ht using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine le_trans ih ?_
    by_cases hSk : S k = some e
    · rw [workDone_succ_eq_self S hSk, expPotential_succ_of_work]
    · rw [workDone_succ_of_ne S hSk, expPotential_succ_of_wait (ne_of_gt hx0)]
      have hpos := expPotential_pos hx0 job (workDone S e k) k
      nlinarith

/-- **Section 3.2, Case 4 (lines 671–686)**: For any `x > 1`, nonempty linear and exponential
job sets with `s_min ≤ M`, any valid schedule `A` following the scale-invariant threshold
algorithm `IsThresholdAlg x (Real.sqrt (M * s_min))`, and any valid exponential schedule `S_E`,
`expTotalCost x exp (restrictExp A)` is at most
`((2 * x - 1) / (x - 1)) * √(M / s_min) * expTotalCost x exp S_E`. -/
theorem alg1_scaled_exp_competitive {ιL ιE : Type*}
    [Fintype ιL] [Nonempty ιL] [Fintype ιE] [Nonempty ιE]
    {x : ℝ} (hx : 1 < x) (lin : ιL → LinearJob) (exp : ιE → ExpJob)
    (hMs : minStartPenalty exp ≤ maxLinWeight lin)
    {A : Schedule (ιL ⊕ ιE)}
    (hA_val : IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) A)
    (hA_alg : IsThresholdAlg x (Real.sqrt (maxLinWeight lin * minStartPenalty exp)) lin exp A)
    {S_E : Schedule ιE}
    (hSE_val : IsValidSchedule (fun e ↦ (exp e).release) (fun e ↦ (exp e).procTime) S_E) :
    expTotalCost x exp (restrictExp A) ≤
      ((2 * x - 1) / (x - 1)) * Real.sqrt (maxLinWeight lin / minStartPenalty exp) *
        expTotalCost x exp S_E := by
  classical
  let M := maxLinWeight lin
  let sMin := minStartPenalty exp
  let θ := Real.sqrt (M * sMin)
  have hx0 : 0 < x := by linarith
  have hxne : x ≠ 0 := ne_of_gt hx0
  have hxne1 : x ≠ 1 := ne_of_gt hx
  have hM_pos : 0 < M := maxLinWeight_pos lin
  have hs_pos : 0 < sMin := minStartPenalty_pos exp
  have hratio_ge1 : 1 ≤ M / sMin := (one_le_div hs_pos).mpr hMs
  have hsqrt_ge1 : 1 ≤ Real.sqrt (M / sMin) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hratio_ge1
  have hsqrt_pos : 0 < Real.sqrt (M / sMin) := by linarith
  have hθ_eq : θ = Real.sqrt (M / sMin) * sMin := by
    dsimp only [θ]
    have h1 : M * sMin = (M / sMin) * (sMin * sMin) := by field_simp [ne_of_gt hs_pos]
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (le_of_lt hs_pos)]
  have hcoeff_ge1 : (1 : ℝ) ≤ (2 * x - 1) / (x - 1) := by
    rw [one_le_div (by linarith)]
    linarith
  let S_A := restrictExp A
  have hSA_val : IsValidSchedule (fun e ↦ (exp e).release) (fun e ↦ (exp e).procTime) S_A :=
    isValidSchedule_restrictExp hA_val
  let rE := fun e : ιE ↦ (exp e).release
  let pE := fun e : ιE ↦ (exp e).procTime
  let E_high : Finset ιE :=
    Finset.univ.filter (fun e ↦ θ < expJobPenalty x (exp e) (completionTime S_A e))
  let E_low : Finset ιE :=
    Finset.univ.filter (fun e ↦ expJobPenalty x (exp e) (completionTime S_A e) ≤ θ)
  -- Split total cost into E_low and E_high
  have hsplit_A : expTotalCost x exp S_A =
      (∑ e ∈ E_low, expJobPenalty x (exp e) (completionTime S_A e)) +
      (∑ e ∈ E_high, expJobPenalty x (exp e) (completionTime S_A e)) := by
    rw [expTotalCost_eq_sum]
    have hdisj : Disjoint E_low E_high := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      linarith
    have hunion : E_low ∪ E_high = Finset.univ := by
      ext e
      simp only [E_low, E_high, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact le_or_gt _ _
    rw [← Finset.sum_union hdisj, hunion]
  have hsplit_S : expTotalCost x exp S_E =
      (∑ e ∈ E_low, expJobPenalty x (exp e) (completionTime S_E e)) +
      (∑ e ∈ E_high, expJobPenalty x (exp e) (completionTime S_E e)) := by
    rw [expTotalCost_eq_sum]
    have hdisj : Disjoint E_low E_high := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      linarith
    have hunion : E_low ∪ E_high = Finset.univ := by
      ext e
      simp only [E_low, E_high, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact le_or_gt _ _
    rw [← Finset.sum_union hdisj, hunion]
  -- Part 1: Bound on E_low
  have hlow_bound : ∑ e ∈ E_low, expJobPenalty x (exp e) (completionTime S_A e) ≤
      ((2 * x - 1) / (x - 1)) * Real.sqrt (M / sMin) *
        ∑ e ∈ E_low, expJobPenalty x (exp e) (completionTime S_E e) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e he ↦ ?_
    have hle_θ : expJobPenalty x (exp e) (completionTime S_A e) ≤ θ := (Finset.mem_filter.mp he).2
    have hse_ge : sMin ≤ (exp e).startPenalty := minStartPenalty_le_startPenalty exp e
    have hSE_ge_se : (exp e).startPenalty ≤ expJobPenalty x (exp e) (completionTime S_E e) := by
      have hrel := release_le_completionTime hSE_val (exp e).procTime_pos
      rw [expJobPenalty_eq_pow x (exp e) hrel]
      have hpow : (1 : ℝ) ≤ x ^ (completionTime S_E e - (exp e).release) :=
        one_le_pow₀ (le_of_lt hx)
      have hpos := (exp e).startPenalty_pos
      nlinarith
    have h1 : θ ≤ Real.sqrt (M / sMin) * expJobPenalty x (exp e) (completionTime S_E e) := by
      rw [hθ_eq]
      exact mul_le_mul_of_nonneg_left (le_trans hse_ge hSE_ge_se) (le_of_lt hsqrt_pos)
    have h2 : Real.sqrt (M / sMin) * expJobPenalty x (exp e) (completionTime S_E e) ≤
        ((2 * x - 1) / (x - 1)) * Real.sqrt (M / sMin) *
          expJobPenalty x (exp e) (completionTime S_E e) := by
      have hpos := mul_pos hsqrt_pos (expJobPenalty_pos hx0 (exp e) (completionTime S_E e))
      nlinarith
    exact le_trans hle_θ (le_trans h1 h2)
  -- Part 2: Bound on E_high via single residual instance on {e // e ∈ E_high}
  have hex_t0 : ∀ e : {e : ιE // e ∈ E_high},
      ∃ t : ℕ, IsActive rE pE S_A e.1 t ∧
        θ < expPotential x (exp e.1) (workDone S_A e.1 t) t := by
    intro ⟨e, he⟩
    have hgt : θ < expJobPenalty x (exp e) (completionTime S_A e) := (Finset.mem_filter.mp he).2
    have hcpos : 0 < completionTime S_A e := (completionTime_spec hSA_val (exp e).procTime_pos).1
    let t := completionTime S_A e - 1
    have ht_succ : t + 1 = completionTime S_A e := Nat.sub_add_cancel hcpos
    have hcomp := (completionTime_eq_succ_iff hSA_val (exp e).procTime_pos t).mp ht_succ.symm
    rcases (isValidSchedule_iff _ _ S_A).mp hSA_val with ⟨_, _, hSA_rel, _⟩
    refine ⟨t, (isActive_iff rE pE S_A e t).mpr
      ⟨hSA_rel t e hcomp.1, by dsimp only [pE]; omega⟩, ?_⟩
    rw [expPotential_eq_penalty_at_finish x (exp e) hcomp.2, ht_succ]
    exact hgt
  let t0 : {e : ιE // e ∈ E_high} → ℕ := fun e ↦ Nat.find (hex_t0 e)
  have ht0_spec : ∀ e : {e : ιE // e ∈ E_high},
      IsActive rE pE S_A e.1 (t0 e) ∧
      θ < expPotential x (exp e.1) (workDone S_A e.1 (t0 e)) (t0 e) :=
    fun e ↦ Nat.find_spec (hex_t0 e)
  have ht0_rel : ∀ e : {e : ιE // e ∈ E_high}, (exp e.1).release ≤ t0 e :=
    fun e ↦ ((isActive_iff rE pE S_A e.1 (t0 e)).mp (ht0_spec e).1).1
  have hw0_lt : ∀ e : {e : ιE // e ∈ E_high}, workDone S_A e.1 (t0 e) < (exp e.1).procTime :=
    fun e ↦ ((isActive_iff rE pE S_A e.1 (t0 e)).mp (ht0_spec e).1).2
  -- Key delay bound: x ^ (t0 e - r_e) ≤ √(M / sMin)
  let D : ℕ := Nat.floor (Real.logb x (Real.sqrt (M / sMin)))
  have hxD_le : x ^ D ≤ Real.sqrt (M / sMin) := by
    have hlog_nn : 0 ≤ Real.logb x (Real.sqrt (M / sMin)) :=
      Real.logb_nonneg hx hsqrt_ge1
    have hD_le : (D : ℝ) ≤ Real.logb x (Real.sqrt (M / sMin)) := Nat.floor_le hlog_nn
    calc x ^ D = x ^ (D : ℝ) := (Real.rpow_natCast x D).symm
      _ ≤ x ^ Real.logb x (Real.sqrt (M / sMin)) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt hx) hD_le
      _ = Real.sqrt (M / sMin) := Real.rpow_logb hx0 hxne1 hsqrt_pos
  have ht0_delay : ∀ e : {e : ιE // e ∈ E_high}, t0 e ≤ (exp e.1).release + D := by
    intro e
    have hpow_le : x ^ (t0 e - (exp e.1).release) ≤ Real.sqrt (M / sMin) := by
      by_cases heq : t0 e = (exp e.1).release
      · rw [heq, Nat.sub_self, pow_zero]
        exact hsqrt_ge1
      · have hlt_r : (exp e.1).release < t0 e := lt_of_le_of_ne (ht0_rel e) (Ne.symm heq)
        let u := t0 e - 1
        have hu_lt : u < t0 e := by omega
        have hu_not : ¬ (IsActive rE pE S_A e.1 u ∧
            θ < expPotential x (exp e.1) (workDone S_A e.1 u) u) :=
          Nat.find_min (hex_t0 e) hu_lt
        have hu_act : IsActive rE pE S_A e.1 u :=
          (isActive_iff rE pE S_A e.1 u).mpr
            ⟨by dsimp only [rE]; omega,
              lt_of_le_of_lt (workDone_mono S_A e.1 (by omega)) (hw0_lt e)⟩
        have hpot_le : expPotential x (exp e.1) (workDone S_A e.1 u) u ≤ θ := by
          by_contra hgt
          push Not at hgt
          exact hu_not ⟨hu_act, hgt⟩
        have hw_lt_p : workDone S_A e.1 u < (exp e.1).procTime :=
          ((isActive_iff rE pE S_A e.1 u).mp hu_act).2
        have hexp_ge : ((t0 e - (exp e.1).release : ℕ) : ℤ) ≤
            (u : ℤ) - ((exp e.1).release : ℤ) +
              (((exp e.1).procTime : ℤ) - (workDone S_A e.1 u : ℤ)) := by
          omega
        have h1 : (exp e.1).startPenalty * x ^ (t0 e - (exp e.1).release) ≤
            expPotential x (exp e.1) (workDone S_A e.1 u) u := by
          rw [expPotential_eq, ← zpow_natCast]
          exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (le_of_lt hx) hexp_ge)
            (le_of_lt (exp e.1).startPenalty_pos)
        have h2 : sMin * x ^ (t0 e - (exp e.1).release) ≤ θ := by
          have hse_ge := minStartPenalty_le_startPenalty exp e.1
          have hpow_nn : 0 ≤ x ^ (t0 e - (exp e.1).release) := pow_nonneg (le_of_lt hx0) _
          exact le_trans (mul_le_mul_of_nonneg_right hse_ge hpow_nn) (le_trans h1 hpot_le)
        rw [hθ_eq] at h2
        nlinarith
    have hlog_le : ((t0 e - (exp e.1).release : ℕ) : ℝ) ≤ Real.logb x (Real.sqrt (M / sMin)) := by
      have h1 : x ^ ((t0 e - (exp e.1).release : ℕ) : ℝ) ≤
          x ^ Real.logb x (Real.sqrt (M / sMin)) := by
        rw [Real.rpow_natCast, Real.rpow_logb hx0 hxne1 hsqrt_pos]
        exact hpow_le
      exact (Real.rpow_le_rpow_left_iff hx).mp h1
    have hnat_le : t0 e - (exp e.1).release ≤ D := Nat.le_floor hlog_le
    have := ht0_rel e
    omega
  -- Construct residual exponential instance `exp'` on `{e : ιE // e ∈ E_high}`
  let exp' : {e : ιE // e ∈ E_high} → ExpJob := fun e ↦
    ⟨t0 e, (exp e.1).procTime - workDone S_A e.1 (t0 e),
      (exp e.1).startPenalty * x ^ (t0 e - (exp e.1).release),
      by have := hw0_lt e; omega,
      mul_pos (exp e.1).startPenalty_pos (pow_pos hx0 _)⟩
  -- Penalty & potential identities linking `exp'` and `exp`
  have hpen_eq : ∀ (e : {e : ιE // e ∈ E_high}) (c : ℕ),
      expJobPenalty x (exp' e) c = expJobPenalty x (exp e.1) c := by
    intro e c
    rw [expJobPenalty_eq, expJobPenalty_eq]
    dsimp only [exp']
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hxne]
    congr 2
    have := ht0_rel e
    omega
  have hpot_eq : ∀ (e : {e : ιE // e ∈ E_high}) (w t : ℕ),
      workDone S_A e.1 (t0 e) ≤ w → w ≤ (exp e.1).procTime →
      expPotential x (exp' e) (w - workDone S_A e.1 (t0 e)) t =
        expPotential x (exp e.1) w t := by
    intro e w t hw1 hw2
    rw [expPotential_eq, expPotential_eq]
    dsimp only [exp']
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hxne]
    congr 2
    have := ht0_rel e
    have := hw0_lt e
    omega
  -- Construct residual HPF schedule `A'` from `S_A`
  let A' : Schedule {e : ιE // e ∈ E_high} := fun t ↦
    match S_A t with
    | some e => if h : e ∈ E_high then if t0 ⟨e, h⟩ ≤ t then some ⟨e, h⟩ else none else none
    | none => none
  have hA'_some_iff : ∀ (t : ℕ) (e : {e : ιE // e ∈ E_high}),
      A' t = some e ↔ S_A t = some e.1 ∧ t0 e ≤ t := by
    intro t ⟨e, he⟩
    dsimp only [A']
    cases hSt : S_A t with
    | none => simp
    | some e' =>
      dsimp only
      by_cases he' : e' ∈ E_high
      · rw [dite_eq_left_of_eq_true (eq_true he')]
        by_cases ht' : t0 ⟨e', he'⟩ ≤ t
        · simp only [ht', ↓reduceIte]
          constructor
          · intro hEq
            have hee' : e' = e := congrArg Subtype.val (Option.some.inj hEq)
            subst hee'
            exact ⟨rfl, ht'⟩
          · rintro ⟨hEq, _⟩
            have hee' : e' = e := Option.some.inj hEq
            subst hee'
            rfl
        · simp only [ht', ↓reduceIte, reduceCtorEq, false_iff, not_and]
          intro hEq
          have hee' : e' = e := Option.some.inj hEq
          subst hee'
          exact ht'
      · rw [dite_eq_right_of_eq_false (eq_false he')]
        simp only [reduceCtorEq, false_iff, not_and]
        intro hEq
        have hee' : e' = e := Option.some.inj hEq
        subst hee'
        exact absurd he he'
  have hwork_A' : ∀ (e : {e : ιE // e ∈ E_high}) (t : ℕ),
      workDone A' e t = workDone S_A e.1 t - workDone S_A e.1 (t0 e) := by
    intro e t
    induction t with
    | zero => simp
    | succ k ih =>
      by_cases hkt : t0 e ≤ k
      · have hmono : workDone S_A e.1 (t0 e) ≤ workDone S_A e.1 k := workDone_mono S_A e.1 hkt
        by_cases hSk : S_A k = some e.1
        · have hA'k : A' k = some e := (hA'_some_iff k e).mpr ⟨hSk, hkt⟩
          rw [workDone_succ_eq_self A' hA'k, workDone_succ_eq_self S_A hSk, ih]
          omega
        · have hA'k : A' k ≠ some e := fun h ↦ hSk ((hA'_some_iff k e).mp h).1
          rw [workDone_succ_of_ne A' hA'k, workDone_succ_of_ne S_A hSk, ih]
      · have hA'k : A' k ≠ some e := fun h ↦ hkt ((hA'_some_iff k e).mp h).2
        have hmono1 : workDone S_A e.1 k ≤ workDone S_A e.1 (t0 e) :=
          workDone_mono S_A e.1 (by omega)
        have hmono2 : workDone S_A e.1 (k + 1) ≤ workDone S_A e.1 (t0 e) :=
          workDone_mono S_A e.1 (by omega)
        rw [workDone_succ_of_ne A' hA'k, ih]
        omega
  rcases (isValidSchedule_iff _ _ S_A).mp hSA_val with ⟨H_A, hHA_idle, _, hHA_done⟩
  have hA'_val : IsValidSchedule (fun e ↦ (exp' e).release) (fun e ↦ (exp' e).procTime) A' := by
    rw [isValidSchedule_iff]
    refine ⟨H_A, ?_, ?_, ?_⟩
    · intro t ht
      dsimp only [A']
      rw [hHA_idle t ht]
    · intro t e hAt
      exact ((hA'_some_iff t e).mp hAt).2
    · intro e
      rw [hwork_A' e H_A, hHA_done e.1]
  have hcA'_eq : ∀ e : {e : ιE // e ∈ E_high}, completionTime A' e = completionTime S_A e.1 := by
    intro e
    have hcpos : 0 < completionTime S_A e.1 :=
      (completionTime_spec hSA_val (exp e.1).procTime_pos).1
    let t := completionTime S_A e.1 - 1
    have ht_succ : t + 1 = completionTime S_A e.1 := Nat.sub_add_cancel hcpos
    have hcomp := (completionTime_eq_succ_iff hSA_val (exp e.1).procTime_pos t).mp ht_succ.symm
    have ht0_lt_c : t0 e < completionTime S_A e.1 :=
      (workDone_lt_procTime_iff hSA_val (exp e.1).procTime_pos (t0 e)).mp (hw0_lt e)
    have ht0_le_t : t0 e ≤ t := by omega
    rw [← ht_succ, completionTime_eq_succ_iff hA'_val (exp' e).procTime_pos t]
    refine ⟨(hA'_some_iff t e).mpr ⟨hcomp.1, ht0_le_t⟩, ?_⟩
    rw [hwork_A' e t]
    have hmono := workDone_mono S_A e.1 ht0_le_t
    have hw0 := hw0_lt e
    change workDone S_A e.1 t - workDone S_A e.1 (t0 e) + 1 =
      (exp e.1).procTime - workDone S_A e.1 (t0 e)
    omega
  have hA'_hpf : IsHPF x exp' A' := by
    rw [isHPF_iff]
    intro t ⟨e₀, he₀_act⟩
    have he₀' := (isActive_iff _ _ A' e₀ t).mp he₀_act
    have ht0_le : t0 e₀ ≤ t := he₀'.1
    have hw_lt : workDone S_A e₀.1 t < (exp e₀.1).procTime := by
      have hlt' := he₀'.2
      rw [hwork_A' e₀ t] at hlt'
      dsimp only [exp'] at hlt'
      have hmono := workDone_mono S_A e₀.1 ht0_le
      have hw0 := hw0_lt e₀
      omega
    have he₀_actA : IsActive (mixedRelease lin exp) (mixedProcTime lin exp) A (Sum.inr e₀.1) t := by
      rw [isActive_iff, mixedRelease_inr, mixedProcTime_inr, ← workDone_restrictExp]
      exact ⟨le_trans (ht0_rel e₀) ht0_le, hw_lt⟩
    have he₀_pot_gt : θ < expPotential x (exp e₀.1) (workDone A (Sum.inr e₀.1) t) t := by
      rw [← workDone_restrictExp]
      exact lt_of_lt_of_le (ht0_spec e₀).2
        (expPotential_mono_along_schedule (le_of_lt hx) (exp e₀.1) S_A e₀.1 ht0_le)
    have hth :=
      ((isThresholdAlg_iff x θ lin exp A).mp hA_alg t).1 (Or.inl ⟨e₀.1, he₀_actA, he₀_pot_gt⟩)
    rcases hth with ⟨eStar, hAt_eStar, heStar_actA, heStar_max⟩
    have hSAt_eStar : S_A t = some eStar := restrictExp_eq_some_of_inr hAt_eStar
    have heStar_pot_gt : θ < expPotential x (exp eStar) (workDone S_A eStar t) t := by
      have hge := heStar_max e₀.1 he₀_actA
      dsimp only at hge
      rw [← workDone_restrictExp, ← workDone_restrictExp] at hge
      rw [← workDone_restrictExp] at he₀_pot_gt
      exact lt_of_lt_of_le he₀_pot_gt hge
    have heStar_actSA : IsActive rE pE S_A eStar t := by
      have h := (isActive_iff _ _ A _ t).mp heStar_actA
      rw [mixedRelease_inr, mixedProcTime_inr, ← workDone_restrictExp] at h
      exact (isActive_iff rE pE S_A eStar t).mpr h
    have heStar_high : eStar ∈ E_high := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ eStar, ?_⟩
      have hcpos : 0 < completionTime S_A eStar :=
        (completionTime_spec hSA_val (exp eStar).procTime_pos).1
      let tc := completionTime S_A eStar - 1
      have htc_succ : tc + 1 = completionTime S_A eStar := Nat.sub_add_cancel hcpos
      have hcomp :=
        (completionTime_eq_succ_iff hSA_val (exp eStar).procTime_pos tc).mp htc_succ.symm
      have ht_le_tc : t ≤ tc := by
        have hlt := lt_completionTime_of_slot hSA_val (exp eStar).procTime_pos hSAt_eStar
        omega
      have hmono := expPotential_mono_along_schedule (le_of_lt hx) (exp eStar) S_A eStar ht_le_tc
      rw [expPotential_eq_penalty_at_finish x (exp eStar) hcomp.2, htc_succ] at hmono
      exact lt_of_lt_of_le heStar_pot_gt hmono
    let eS : {e : ιE // e ∈ E_high} := ⟨eStar, heStar_high⟩
    have ht0_eS_le : t0 eS ≤ t := Nat.find_min' (hex_t0 eS) ⟨heStar_actSA, heStar_pot_gt⟩
    refine ⟨eS, (hA'_some_iff t eS).mpr ⟨hSAt_eStar, ht0_eS_le⟩, ?_, ?_⟩
    · rw [isActive_iff, hwork_A' eS t]
      refine ⟨ht0_eS_le, ?_⟩
      have hlt : workDone S_A eStar t < (exp eStar).procTime :=
        ((isActive_iff rE pE S_A eStar t).mp heStar_actSA).2
      have hmono := workDone_mono S_A eStar ht0_eS_le
      change workDone S_A eStar t - workDone S_A eStar (t0 eS) <
        (exp eStar).procTime - workDone S_A eStar (t0 eS)
      omega
    · intro j hj_act
      have hj' := (isActive_iff _ _ A' j t).mp hj_act
      have htj : t0 j ≤ t := hj'.1
      have hwj_lt : workDone S_A j.1 t < (exp j.1).procTime := by
        have hlt' := hj'.2
        rw [hwork_A' j t] at hlt'
        dsimp only [exp'] at hlt'
        have hmono := workDone_mono S_A j.1 htj
        have hw0 := hw0_lt j
        omega
      have hj_actA : IsActive (mixedRelease lin exp) (mixedProcTime lin exp) A (Sum.inr j.1) t := by
        rw [isActive_iff, mixedRelease_inr, mixedProcTime_inr, ← workDone_restrictExp]
        exact ⟨le_trans (ht0_rel j) htj, hwj_lt⟩
      rw [hwork_A' j t, hwork_A' eS t,
        hpot_eq j _ t (workDone_mono S_A j.1 htj) (le_of_lt hwj_lt),
        hpot_eq eS _ t (workDone_mono S_A eStar ht0_eS_le)
          (le_of_lt ((isActive_iff rE pE S_A eStar t).mp heStar_actSA).2)]
      have hmax := heStar_max j.1 hj_actA
      dsimp only at hmax
      rwa [← workDone_restrictExp, ← workDone_restrictExp] at hmax
  -- Construct shifted comparison schedule `S'` from `S_E`
  let S' : Schedule {e : ιE // e ∈ E_high} := fun t ↦
    if t < D then none
    else match S_E (t - D) with
      | some e =>
        if h : e ∈ E_high then
          if workDone S_A e (t0 ⟨e, h⟩) ≤ workDone S_E e (t - D)
          then some ⟨e, h⟩ else none
        else none
      | none => none
  have hS'_some_iff : ∀ (t : ℕ) (e : {e : ιE // e ∈ E_high}),
      S' t = some e ↔
        D ≤ t ∧ S_E (t - D) = some e.1 ∧ workDone S_A e.1 (t0 e) ≤ workDone S_E e.1 (t - D) := by
    intro t ⟨e, he⟩
    dsimp only [S']
    by_cases hD : t < D
    · simp only [hD, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      omega
    · simp only [hD, ↓reduceIte]
      have hD_le : D ≤ t := by omega
      cases hSE : S_E (t - D) with
      | none => simp
      | some e' =>
        dsimp only
        by_cases he' : e' ∈ E_high
        · rw [dite_eq_left_of_eq_true (eq_true he')]
          by_cases hw : workDone S_A e' (t0 ⟨e', he'⟩) ≤ workDone S_E e' (t - D)
          · simp only [hw, ↓reduceIte]
            constructor
            · intro hEq
              have hee' : e' = e := congrArg Subtype.val (Option.some.inj hEq)
              subst hee'
              exact ⟨hD_le, rfl, hw⟩
            · rintro ⟨_, hEq, _⟩
              have hee' : e' = e := Option.some.inj hEq
              subst hee'
              rfl
          · simp only [hw, ↓reduceIte, reduceCtorEq, false_iff, not_and]
            intro _ hEq
            have hee' : e' = e := Option.some.inj hEq
            subst hee'
            exact hw
        · rw [dite_eq_right_of_eq_false (eq_false he')]
          simp only [reduceCtorEq, false_iff, not_and]
          intro _ hEq
          have hee' : e' = e := Option.some.inj hEq
          subst hee'
          exact absurd he he'
  rcases (isValidSchedule_iff _ _ S_E).mp hSE_val with ⟨H_E, hHE_idle, hHE_rel, hHE_done⟩
  have hS'_val : IsValidSchedule (fun e ↦ (exp' e).release) (fun e ↦ (exp' e).procTime) S' := by
    rw [isValidSchedule_iff]
    refine ⟨H_E + D, ?_, ?_, ?_⟩
    · intro t ht
      have hnotD : ¬ (t < D) := by omega
      have hsub : H_E ≤ t - D := by omega
      dsimp only [S']
      simp only [hnotD, ↓reduceIte, hHE_idle (t - D) hsub]
    · intro t e hSt
      rcases (hS'_some_iff t e).mp hSt with ⟨hD_le, hSEt, _⟩
      have hr : (exp e.1).release ≤ t - D := hHE_rel (t - D) e.1 hSEt
      have hdel := ht0_delay e
      change t0 e ≤ t
      omega
    · intro e
      let slots := (Finset.range H_E).filter (fun τ ↦ S_E τ = some e.1)
      have hslots_card : slots.card = (exp e.1).procTime := by
        have h := workDone_eq_card_of_mem_iff S_E e.1 H_E slots fun τ ↦ by simp [slots]
        rw [← h, hHE_done e.1]
      -- `workDone S_E e.1` is a strictly increasing bijection from `slots` to `Finset.range (p_e)`
      have hinj : Set.InjOn (fun τ ↦ workDone S_E e.1 τ) (slots : Set ℕ) := by
        intro τ₁ h1 τ₂ h2 hEq
        dsimp only at hEq
        have hS1 := (Finset.mem_filter.mp h1).2
        have hS2 := (Finset.mem_filter.mp h2).2
        rcases lt_trichotomy τ₁ τ₂ with hlt | rfl | hgt
        · have h1' := workDone_succ_eq_self S_E hS1
          have h2' := workDone_mono S_E e.1 (show τ₁ + 1 ≤ τ₂ by omega)
          omega
        · rfl
        · have h1' := workDone_succ_eq_self S_E hS2
          have h2' := workDone_mono S_E e.1 (show τ₂ + 1 ≤ τ₁ by omega)
          omega
      have hmaps : Set.MapsTo (fun τ ↦ workDone S_E e.1 τ) (slots : Set ℕ)
          ((Finset.range (exp e.1).procTime : Finset ℕ) : Set ℕ) := by
        intro τ hτ
        have hSτ := (Finset.mem_filter.mp hτ).2
        have hle := workDone_le_procTime hSE_val e.1 (τ + 1)
        rw [workDone_succ_eq_self S_E hSτ] at hle
        exact Finset.mem_range.mpr (by dsimp only; omega)
      have hbij : Set.BijOn (fun τ ↦ workDone S_E e.1 τ) (slots : Set ℕ)
          ((Finset.range (exp e.1).procTime : Finset ℕ) : Set ℕ) :=
        Set.BijOn.mk hmaps hinj
          (Finset.surjOn_of_injOn_of_card_le _ hmaps hinj (by simp [hslots_card]))
      let kept := (Finset.range (H_E + D)).filter (fun t ↦ S' t = some e)
      have hkept_eq : workDone S' e (H_E + D) = kept.card :=
        workDone_eq_card_of_mem_iff S' e (H_E + D) kept fun t ↦ by simp [kept]
      have hkept_card : kept.card =
          (Finset.Ico (workDone S_A e.1 (t0 e)) (exp e.1).procTime).card := by
        refine Finset.card_bij (fun t _ ↦ workDone S_E e.1 (t - D)) ?_ ?_ ?_
        · intro t ht
          have ht1 := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
          rcases (hS'_some_iff t e).mp (Finset.mem_filter.mp ht).2 with ⟨hD_le, hSEt, hw_ge⟩
          have hmem_s : t - D ∈ slots := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), hSEt⟩
          have hlt_p := Finset.mem_range.mp (hmaps hmem_s)
          exact Finset.mem_Ico.mpr ⟨hw_ge, hlt_p⟩
        · intro t₁ h1 t₂ h2 hEq
          have ht1 := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
          have ht2 := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
          rcases (hS'_some_iff t₁ e).mp (Finset.mem_filter.mp h1).2 with ⟨hD1, hSE1, _⟩
          rcases (hS'_some_iff t₂ e).mp (Finset.mem_filter.mp h2).2 with ⟨hD2, hSE2, _⟩
          have hm1 : t₁ - D ∈ slots := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hSE1⟩
          have hm2 : t₂ - D ∈ slots := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hSE2⟩
          have hsub_eq := hinj hm1 hm2 hEq
          omega
        · intro k hk
          rcases Finset.mem_Ico.mp hk with ⟨hk_ge, hk_lt⟩
          rcases hbij.2.2 (Finset.mem_range.mpr hk_lt) with ⟨τ, hτ_s, hτ_eq⟩
          dsimp only at hτ_eq
          have hτ_lt := Finset.mem_range.mp (Finset.mem_filter.mp hτ_s).1
          have hSEτ := (Finset.mem_filter.mp hτ_s).2
          refine ⟨τ + D, ?_, by simpa [Nat.add_sub_cancel] using hτ_eq⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
          rw [hS'_some_iff, Nat.add_sub_cancel]
          exact ⟨Nat.le_add_left D τ, hSEτ, hτ_eq ▸ hk_ge⟩
      rw [hkept_eq, hkept_card, Nat.card_Ico]
  -- Completion time of S' is at most completionTime S_E + D
  have hcS'_le : ∀ e : {e : ιE // e ∈ E_high},
      completionTime S' e ≤ completionTime S_E e.1 + D := by
    intro e
    have hspec := completionTime_spec hS'_val (exp' e).procTime_pos
    rcases (hS'_some_iff (completionTime S' e - 1) e).mp hspec.2.1 with ⟨hD_le, hSE_last, _⟩
    have hlt := lt_completionTime_of_slot hSE_val (exp e.1).procTime_pos hSE_last
    have hpos := hspec.1
    omega
  -- Apply Case 1 (`hpf_exp_competitive`) to `(exp', A', S')`
  have hhigh_hpf := hpf_exp_competitive hx exp' hA'_val hA'_hpf hS'_val
  have hhigh_A_eq : ∑ e ∈ E_high, expJobPenalty x (exp e) (completionTime S_A e) =
      expTotalCost x exp' A' := by
    rw [expTotalCost_eq_sum]
    symm
    rw [← Finset.sum_coe_sort E_high (fun e ↦ expJobPenalty x (exp e) (completionTime S_A e))]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hcA'_eq e, hpen_eq e]
  have hhigh_S_le : expTotalCost x exp' S' ≤
      Real.sqrt (M / sMin) * ∑ e ∈ E_high, expJobPenalty x (exp e) (completionTime S_E e) := by
    rw [expTotalCost_eq_sum, Finset.mul_sum]
    rw [← Finset.sum_coe_sort E_high
      (fun e ↦ Real.sqrt (M / sMin) * expJobPenalty x (exp e) (completionTime S_E e))]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [hpen_eq e]
    have h1 : expJobPenalty x (exp e.1) (completionTime S' e) ≤
        expJobPenalty x (exp e.1) (completionTime S_E e.1 + D) := by
      rw [expJobPenalty_eq, expJobPenalty_eq]
      refine mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (le_of_lt hx) ?_)
        (le_of_lt (exp e.1).startPenalty_pos)
      have := hcS'_le e
      omega
    have h2 : expJobPenalty x (exp e.1) (completionTime S_E e.1 + D) =
        x ^ D * expJobPenalty x (exp e.1) (completionTime S_E e.1) := by
      rw [expJobPenalty_eq, expJobPenalty_eq]
      have hexp : ((completionTime S_E e.1 + D : ℕ) : ℤ) - ((exp e.1).release : ℤ) =
          (D : ℤ) + ((completionTime S_E e.1 : ℤ) - ((exp e.1).release : ℤ)) := by
        push_cast; ring
      rw [hexp, zpow_add₀ hxne, zpow_natCast]
      ring
    have h3 : x ^ D * expJobPenalty x (exp e.1) (completionTime S_E e.1) ≤
        Real.sqrt (M / sMin) * expJobPenalty x (exp e.1) (completionTime S_E e.1) :=
      mul_le_mul_of_nonneg_right hxD_le (le_of_lt (expJobPenalty_pos hx0 (exp e.1) _))
    exact le_trans h1 (h2 ▸ h3)
  have hhigh_bound : ∑ e ∈ E_high, expJobPenalty x (exp e) (completionTime S_A e) ≤
      ((2 * x - 1) / (x - 1)) * Real.sqrt (M / sMin) *
        ∑ e ∈ E_high, expJobPenalty x (exp e) (completionTime S_E e) := by
    rw [hhigh_A_eq]
    have hcoeff_nn : 0 ≤ (2 * x - 1) / (x - 1) := by linarith
    calc expTotalCost x exp' A'
        ≤ ((2 * x - 1) / (x - 1)) * expTotalCost x exp' S' := hhigh_hpf
      _ ≤ ((2 * x - 1) / (x - 1)) *
            (Real.sqrt (M / sMin) * ∑ e ∈ E_high, expJobPenalty x (exp e) (completionTime S_E e)) :=
          mul_le_mul_of_nonneg_left hhigh_S_le hcoeff_nn
      _ = ((2 * x - 1) / (x - 1)) * Real.sqrt (M / sMin) *
            ∑ e ∈ E_high, expJobPenalty x (exp e) (completionTime S_E e) := by ring
  rw [hsplit_A, hsplit_S]
  linarith

/-- **Section 3.2, Algorithm 1 (scale-invariant repair, general bound)**:
For every `x ≥ 2`, nonempty linear and exponential job sets with `s_min ≤ M`, any valid
scale-invariant threshold schedule `A` (`θ = √(M * s_min)`), and any valid mixed schedule `S`,
`mixedTotalCost x lin exp A ≤ max (((2x-1)/(x-1)) * √(M/s_min) + Λ + 1) (|ιL| + |ιE| * Λ) *
mixedTotalCost x lin exp S`, where `Λ = max 0 (log_x(M * n / s_min))`. -/
theorem alg1_scaled_competitive_general {ιL ιE : Type*}
    [Fintype ιL] [Nonempty ιL] [Fintype ιE] [Nonempty ιE]
    {x : ℝ} (hx : 2 ≤ x) (lin : ιL → LinearJob) (exp : ιE → ExpJob)
    (hMs : minStartPenalty exp ≤ maxLinWeight lin)
    {A S : Schedule (ιL ⊕ ιE)}
    (hA_val : IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) A)
    (hA_alg : IsThresholdAlg x (Real.sqrt (maxLinWeight lin * minStartPenalty exp)) lin exp A)
    (hS_val : IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) S) :
    let M := maxLinWeight lin
    let sMin := minStartPenalty exp
    let n : ℕ := Fintype.card ιL + Fintype.card ιE
    let Λ : ℝ := max 0 (Real.logb x (M * (n : ℝ) / sMin))
    mixedTotalCost x lin exp A ≤
      max (((2 * x - 1) / (x - 1)) * Real.sqrt (M / sMin) + Λ + 1)
        ((Fintype.card ιL : ℝ) + (Fintype.card ιE : ℝ) * Λ) *
      mixedTotalCost x lin exp S := by
  intro M sMin n Λ
  let θ := Real.sqrt (M * sMin)
  have hlin_hwf : ∀ t l, A t = some (Sum.inl l) →
      ∀ l', IsActive (fun k ↦ (lin k).release) (fun k ↦ (lin k).procTime) (restrictLin A) l' t →
        (lin l').weight ≤ (lin l).weight := by
    intro t l hAt l' hl'
    have hl'_A : IsActive (mixedRelease lin exp) (mixedProcTime lin exp) A (Sum.inl l') t := by
      have h := (isActive_iff _ _ (restrictLin A) l' t).mp hl'
      rw [workDone_restrictLin] at h
      exact (isActive_iff _ _ A _ t).mpr (by simpa using h)
    have hno_above : ∀ e, IsActive (mixedRelease lin exp) (mixedProcTime lin exp) A (Sum.inr e) t →
        expPotential x (exp e) (workDone A (Sum.inr e) t) t ≤ θ := by
      intro e he
      by_contra hgt
      push Not at hgt
      rcases ((isThresholdAlg_iff x θ lin exp A).mp hA_alg t).1 (Or.inl ⟨e, he, hgt⟩) with
        ⟨e', hAe', _, _⟩
      rw [hAt] at hAe'
      simp at hAe'
    rcases ((isThresholdAlg_iff x θ lin exp A).mp hA_alg t).2 ⟨⟨l', hl'_A⟩, hno_above⟩ with
      ⟨lStar, hAlStar, _, hlStar_max⟩
    rw [hAt] at hAlStar
    have hEq : l = lStar := Sum.inl.inj (Option.some.inj hAlStar)
    subst hEq
    exact hlStar_max l' hl'_A
  have hno_idle : ∀ t, A t = none →
      ¬ ∃ l, IsActive (fun k ↦ (lin k).release) (fun k ↦ (lin k).procTime) (restrictLin A) l t := by
    intro t hAt ⟨l, hl⟩
    have hl_A : IsActive (mixedRelease lin exp) (mixedProcTime lin exp) A (Sum.inl l) t := by
      have h := (isActive_iff _ _ (restrictLin A) l t).mp hl
      rw [workDone_restrictLin] at h
      exact (isActive_iff _ _ A _ t).mpr (by simpa using h)
    by_cases hex : ∃ e, IsActive (mixedRelease lin exp) (mixedProcTime lin exp) A (Sum.inr e) t ∧
        θ < expPotential x (exp e) (workDone A (Sum.inr e) t) t
    · rcases ((isThresholdAlg_iff x θ lin exp A).mp hA_alg t).1 (Or.inl hex) with ⟨e, hAe, _, _⟩
      rw [hAt] at hAe; simp at hAe
    · push Not at hex
      rcases ((isThresholdAlg_iff x θ lin exp A).mp hA_alg t).2 ⟨⟨l, hl_A⟩, hex⟩ with
        ⟨l', hAl', _, _⟩
      rw [hAt] at hAl'; simp at hAl'
  have hL := mixed_lin_cost_le hx lin exp hA_val hS_val hlin_hwf hno_idle
  have hE := alg1_scaled_exp_competitive (by linarith : 1 < x) lin exp hMs hA_val hA_alg
    (isValidSchedule_restrictExp hS_val)
  have hSL_nn : 0 ≤ linTotalCost lin (restrictLin S) := by
    rw [linTotalCost_eq_sum]
    exact Finset.sum_nonneg fun l _ ↦ by
      rw [linJobPenalty_eq]; exact mul_nonneg (le_of_lt (lin l).weight_pos) (Nat.cast_nonneg _)
  have hSE_nn : 0 ≤ expTotalCost x exp (restrictExp S) := by
    rw [expTotalCost_eq_sum]
    exact Finset.sum_nonneg fun e _ ↦ le_of_lt (expJobPenalty_pos (by linarith) (exp e) _)
  let C := max (((2 * x - 1) / (x - 1)) * Real.sqrt (M / sMin) + Λ + 1)
    ((Fintype.card ιL : ℝ) + (Fintype.card ιE : ℝ) * Λ)
  have hC1 : ((2 * x - 1) / (x - 1)) * Real.sqrt (M / sMin) + Λ + 1 ≤ C := le_max_left _ _
  have hC2 : (Fintype.card ιL : ℝ) + (Fintype.card ιE : ℝ) * Λ ≤ C := le_max_right _ _
  rw [mixedTotalCost_eq, mixedTotalCost_eq]
  have hsum1 : linTotalCost lin (restrictLin A) + expTotalCost x exp (restrictExp A) ≤
      ((Fintype.card ιL : ℝ) + (Fintype.card ιE : ℝ) * Λ) * linTotalCost lin (restrictLin S) +
      (((2 * x - 1) / (x - 1)) * Real.sqrt (M / sMin) + Λ + 1) *
        expTotalCost x exp (restrictExp S) := by
    linarith
  have hsum2 :
      ((Fintype.card ιL : ℝ) + (Fintype.card ιE : ℝ) * Λ) * linTotalCost lin (restrictLin S) +
      (((2 * x - 1) / (x - 1)) * Real.sqrt (M / sMin) + Λ + 1) *
        expTotalCost x exp (restrictExp S) ≤
      C * (linTotalCost lin (restrictLin S) + expTotalCost x exp (restrictExp S)) := by
    have ha := mul_le_mul_of_nonneg_right hC2 hSL_nn
    have hb := mul_le_mul_of_nonneg_right hC1 hSE_nn
    linarith
  exact le_trans hsum1 hsum2

/-- **Section 3.2, Algorithm 1 (lines 688–698, exact paper bound under scale-invariant threshold)**:
Whenever `x ≥ 2`, `s_min ≤ M`, and `x ≤ M * n / s_min` (which holds automatically at `x = 2`
since `n = |ιL| + |ιE| ≥ 2`), the scale-invariant threshold algorithm literally achieves the
paper's exact competitive ratios
`((2x - 1) / (x - 1)) * √(M / s_min) + n * log_x(M * n / s_min)` and
`4 * √(M / s_min) + n * log_x(M * n / s_min)`. -/
theorem alg1_scaled_competitive_paper_bound {ιL ιE : Type*}
    [Fintype ιL] [Nonempty ιL] [Fintype ιE] [Nonempty ιE]
    {x : ℝ} (hx : 2 ≤ x) (lin : ιL → LinearJob) (exp : ιE → ExpJob)
    (hMs : minStartPenalty exp ≤ maxLinWeight lin)
    (hregime : x ≤ maxLinWeight lin * ((Fintype.card ιL + Fintype.card ιE : ℕ) : ℝ) /
      minStartPenalty exp)
    {A S : Schedule (ιL ⊕ ιE)}
    (hA_val : IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) A)
    (hA_alg : IsThresholdAlg x (Real.sqrt (maxLinWeight lin * minStartPenalty exp)) lin exp A)
    (hS_val : IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) S) :
    let M := maxLinWeight lin
    let sMin := minStartPenalty exp
    let n : ℕ := Fintype.card ιL + Fintype.card ιE
    mixedTotalCost x lin exp A ≤
      (((2 * x - 1) / (x - 1)) * Real.sqrt (M / sMin) +
        (n : ℝ) * Real.logb x (M * (n : ℝ) / sMin)) *
      mixedTotalCost x lin exp S ∧
    mixedTotalCost x lin exp A ≤
      (4 * Real.sqrt (M / sMin) + (n : ℝ) * Real.logb x (M * (n : ℝ) / sMin)) *
      mixedTotalCost x lin exp S := by
  intro M sMin n
  have hgen := alg1_scaled_competitive_general hx lin exp hMs hA_val hA_alg hS_val
  have hx1 : 1 < x := by linarith
  have hlog_ge1 : 1 ≤ Real.logb x (M * (n : ℝ) / sMin) := by
    rw [← Real.logb_self_eq_one hx1]
    exact Real.logb_le_logb_of_le hx1 (by linarith) hregime
  have hΛ_eq : max 0 (Real.logb x (M * (n : ℝ) / sMin)) = Real.logb x (M * (n : ℝ) / sMin) :=
    max_eq_right (by linarith)
  have hcardL_ge1 : 1 ≤ Fintype.card ιL := Fintype.card_pos
  have hcardE_ge1 : 1 ≤ Fintype.card ιE := Fintype.card_pos
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have hsqrt_nn : 0 ≤ Real.sqrt (M / sMin) := Real.sqrt_nonneg _
  have hcoeff_pos : 0 < (2 * x - 1) / (x - 1) := by
    exact div_pos (by linarith) (by linarith)
  have hmax_le :
      max (((2 * x - 1) / (x - 1)) * Real.sqrt (M / sMin) +
          max 0 (Real.logb x (M * (n : ℝ) / sMin)) + 1)
        ((Fintype.card ιL : ℝ) +
          (Fintype.card ιE : ℝ) * max 0 (Real.logb x (M * (n : ℝ) / sMin))) ≤
      ((2 * x - 1) / (x - 1)) * Real.sqrt (M / sMin) +
        (n : ℝ) * Real.logb x (M * (n : ℝ) / sMin) := by
    rw [hΛ_eq]
    apply max_le
    · nlinarith
    · set L := Real.logb x (M * (n : ℝ) / sMin)
      have hcast : (n : ℝ) = (Fintype.card ιL : ℝ) + (Fintype.card ιE : ℝ) := by
        dsimp only [n]; push_cast; rfl
      have hL_nn : (0 : ℝ) ≤ (Fintype.card ιL : ℝ) := Nat.cast_nonneg _
      have hterm_nn : 0 ≤ ((2 * x - 1) / (x - 1)) * Real.sqrt (M / sMin) :=
        mul_nonneg (le_of_lt hcoeff_pos) hsqrt_nn
      have hmul : (Fintype.card ιL : ℝ) + (Fintype.card ιE : ℝ) * L ≤ (n : ℝ) * L := by
        rw [hcast]
        nlinarith
      linarith
  have hcost_nn : 0 ≤ mixedTotalCost x lin exp S := by
    rw [mixedTotalCost_eq, linTotalCost_eq_sum, expTotalCost_eq_sum]
    have h1 : 0 ≤ ∑ l : ιL, linJobPenalty (lin l) (completionTime (restrictLin S) l) :=
      Finset.sum_nonneg fun l _ ↦ by
        rw [linJobPenalty_eq]; exact mul_nonneg (le_of_lt (lin l).weight_pos) (Nat.cast_nonneg _)
    have h2 : 0 ≤ ∑ e : ιE, expJobPenalty x (exp e) (completionTime (restrictExp S) e) :=
      Finset.sum_nonneg fun e _ ↦ le_of_lt (expJobPenalty_pos (by linarith) (exp e) _)
    linarith
  have hbound1 : mixedTotalCost x lin exp A ≤
      (((2 * x - 1) / (x - 1)) * Real.sqrt (M / sMin) +
        (n : ℝ) * Real.logb x (M * (n : ℝ) / sMin)) *
      mixedTotalCost x lin exp S :=
    le_trans hgen (mul_le_mul_of_nonneg_right hmax_le hcost_nn)
  refine ⟨hbound1, le_trans hbound1 ?_⟩
  have h4 : (2 * x - 1) / (x - 1) ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  exact mul_le_mul_of_nonneg_right (by nlinarith) hcost_nn

/-- Two-job scaling counterexample instance for the literal threshold `θ = √(M / s_min)` of
line 467: one linear job `(r = 0, p = K, w = 2^(-K))` and one exponential job
`(r = 0, p = 1, s = 2^(-K))` with base `x = 2`. -/
noncomputable def scaledCounterexampleLin (K : ℕ) (hK : 1 ≤ K) : Unit → LinearJob :=
  fun _ ↦ ⟨0, K, (2 : ℝ) ^ (-(K : ℤ)), by omega, zpow_pos (by norm_num) _⟩

/-- Exponential job of the scaling counterexample for literal Algorithm 1 (line 467). -/
noncomputable def scaledCounterexampleExp (K : ℕ) : Unit → ExpJob :=
  fun _ ↦ ⟨0, 1, (2 : ℝ) ^ (-(K : ℤ)), Nat.one_pos, zpow_pos (by norm_num) _⟩

/-- **Formalization note disproof (Section 3.2, line 467)**: Under the literal non-scale-invariant
threshold `θ = √(M / s_min)` (which equals `1` here since `M = s_min = 2^(-K)`), every valid
`IsThresholdAlg 2 (Real.sqrt (M / s_min))` schedule on the 2-job instance runs the linear job for
all `K` steps `[0, K)` and the exponential job at slot `K`, incurring cost
`2^(-K) * (K + 2^(K + 1))`, whereas the valid alternative schedule `S_alt` (exponential first,
then linear) incurs `2^(-K) * (K + 3)`. Thus the competitive ratio `(2^(K+1) + K) / (K + 3)`
is unbounded even when `M / s_min = 1` and `n = 2`. -/
theorem alg1_literal_threshold_unbounded (K : ℕ) (hK : 1 ≤ K) :
    let lin := scaledCounterexampleLin K hK
    let exp := scaledCounterexampleExp K
    maxLinWeight lin = (2 : ℝ) ^ (-(K : ℤ)) ∧
    minStartPenalty exp = (2 : ℝ) ^ (-(K : ℤ)) ∧
    Real.sqrt (maxLinWeight lin / minStartPenalty exp) = 1 ∧
    ∃ S_alt : Schedule (Unit ⊕ Unit),
      IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) S_alt ∧
      mixedTotalCost 2 lin exp S_alt = (2 : ℝ) ^ (-(K : ℤ)) * ((K : ℝ) + 3) ∧
      ∀ A : Schedule (Unit ⊕ Unit),
        IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) A →
        IsThresholdAlg 2 (Real.sqrt (maxLinWeight lin / minStartPenalty exp)) lin exp A →
        mixedTotalCost 2 lin exp A =
          (2 : ℝ) ^ (-(K : ℤ)) * ((K : ℝ) + (2 : ℝ) ^ (K + 1)) := by
  intro lin exp
  have hM : maxLinWeight lin = (2 : ℝ) ^ (-(K : ℤ)) :=
    le_antisymm ((maxLinWeight_le_iff lin).mpr fun _ ↦ le_rfl)
      (weight_le_maxLinWeight lin ())
  have hs : minStartPenalty exp = (2 : ℝ) ^ (-(K : ℤ)) :=
    le_antisymm (minStartPenalty_le_startPenalty exp ())
      ((le_minStartPenalty_iff exp).mpr fun _ ↦ le_rfl)
  have hθ : Real.sqrt (maxLinWeight lin / minStartPenalty exp) = 1 := by
    rw [hM, hs, div_self (ne_of_gt (zpow_pos (by norm_num : (0 : ℝ) < 2) _)), Real.sqrt_one]
  let S_alt : Schedule (Unit ⊕ Unit) :=
    fun t ↦ if t = 0 then some (Sum.inr ()) else if t ≤ K then some (Sum.inl ()) else none
  have hSalt_val : IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) S_alt := by
    rw [isValidSchedule_iff]
    refine ⟨K + 1, ?_, ?_, ?_⟩
    · intro t ht
      have h1 : t ≠ 0 := by omega
      have h2 : ¬ (t ≤ K) := by omega
      simp [S_alt, h1, h2]
    · rintro t (u | u) _ <;> simp [lin, exp, scaledCounterexampleLin, scaledCounterexampleExp]
    · rintro (u | u)
      · cases u
        have hcard : workDone S_alt (Sum.inl ()) (K + 1) = (Finset.Ico 1 (K + 1)).card := by
          refine workDone_eq_card_of_mem_iff _ _ _ _ fun τ ↦ ?_
          simp only [Finset.mem_Ico, S_alt]
          split_ifs with h1 h2 <;> simp <;> omega
        rw [hcard, Nat.card_Ico, mixedProcTime_inl]
        change K + 1 - 1 = K
        omega
      · cases u
        have hcard : workDone S_alt (Sum.inr ()) (K + 1) = ({0} : Finset ℕ).card := by
          refine workDone_eq_card_of_mem_iff _ _ _ _ fun τ ↦ ?_
          simp only [Finset.mem_singleton, S_alt]
          split_ifs with h1 h2 <;> simp <;> omega
        rw [hcard, Finset.card_singleton, mixedProcTime_inr]
        rfl
  refine ⟨hM, hs, hθ, S_alt, hSalt_val, ?_, ?_⟩
  · have hcL_alt : completionTime (restrictLin S_alt) () = K + 1 := by
      have hvalL := isValidSchedule_restrictLin hSalt_val
      rw [completionTime_eq_succ_iff hvalL (lin ()).procTime_pos]
      constructor
      · have hS : S_alt K = some (Sum.inl ()) := by
          simp [S_alt, show K ≠ 0 by omega]
        exact restrictLin_eq_some_of_inl hS
      · rw [workDone_restrictLin]
        have hcard : workDone S_alt (Sum.inl ()) K = (Finset.Ico 1 K).card := by
          refine workDone_eq_card_of_mem_iff _ _ _ _ fun τ ↦ ?_
          simp only [Finset.mem_Ico, S_alt]
          split_ifs with h1 h2 <;> simp <;> omega
        rw [hcard, Nat.card_Ico]
        change K - 1 + 1 = K
        omega
    have hcE_alt : completionTime (restrictExp S_alt) () = 1 := by
      have hvalE := isValidSchedule_restrictExp hSalt_val
      rw [completionTime_eq_succ_iff hvalE Nat.one_pos]
      exact ⟨restrictExp_eq_some_of_inr (by simp [S_alt]), by simp [exp, scaledCounterexampleExp]⟩
    rw [mixedTotalCost_eq, linTotalCost_eq_sum, expTotalCost_eq_sum]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hcL_alt, hcE_alt]
    rw [linJobPenalty_eq, expJobPenalty_eq_pow 2 (exp ()) (Nat.zero_le _)]
    simp only [lin, exp, scaledCounterexampleLin, scaledCounterexampleExp, Nat.sub_zero]
    push_cast
    ring
  · intro A hA_val hA_alg
    rw [hθ] at hA_alg
    have hprefix : ∀ t ≤ K,
        workDone A (Sum.inl ()) t = t ∧ workDone A (Sum.inr ()) t = 0 := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rcases ih (by omega) with ⟨hwL, hwE⟩
        have hactL : IsActive (mixedRelease lin exp) (mixedProcTime lin exp) A (Sum.inl ()) m :=
          (isActive_iff _ _ A _ m).mpr
            ⟨by simp [lin, scaledCounterexampleLin], by simp [lin, scaledCounterexampleLin]; omega⟩
        have hpot_le : ∀ e : Unit,
            IsActive (mixedRelease lin exp) (mixedProcTime lin exp) A (Sum.inr e) m →
            expPotential 2 (exp e) (workDone A (Sum.inr e) m) m ≤ 1 := by
          intro e _
          cases e
          rw [expPotential_eq, hwE]
          dsimp only [exp, scaledCounterexampleExp]
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          have hexp : -(K : ℤ) + ((m : ℤ) - 0 + ((1 : ℤ) - 0)) ≤ 0 := by omega
          calc (2 : ℝ) ^ (-(K : ℤ) + ((m : ℤ) - 0 + ((1 : ℤ) - 0)))
              ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hexp
            _ = 1 := zpow_zero 2
        rcases ((isThresholdAlg_iff 2 1 lin exp A).mp hA_alg m).2 ⟨⟨(), hactL⟩, hpot_le⟩ with
          ⟨l, hAm, _, _⟩
        cases l
        have hne : A m ≠ some (Sum.inr ()) := by rw [hAm]; simp
        rw [workDone_succ_eq_self A hAm, workDone_succ_of_ne A hne, hwL, hwE]
        exact ⟨rfl, rfl⟩
    have hcL : completionTime (restrictLin A) () = K := by
      have hvalL := isValidSchedule_restrictLin hA_val
      have hsucc : K - 1 + 1 = K := by omega
      rw [← hsucc, completionTime_eq_succ_iff hvalL (lin ()).procTime_pos]
      rcases hprefix (K - 1) (by omega) with ⟨hw1, _⟩
      rcases hprefix K le_rfl with ⟨hw2, _⟩
      have hlast : A (K - 1) = some (Sum.inl ()) := by
        by_contra hne
        have := workDone_succ_of_ne A hne
        rw [hsucc, hw2, hw1] at this
        omega
      refine ⟨restrictLin_eq_some_of_inl hlast, ?_⟩
      rw [workDone_restrictLin, hw1]
      change K - 1 + 1 = K
      omega
    have hcE : completionTime (restrictExp A) () = K + 1 := by
      have hvalE := isValidSchedule_restrictExp hA_val
      rw [completionTime_eq_succ_iff hvalE Nat.one_pos]
      rcases hprefix K le_rfl with ⟨hwL_K, hwE_K⟩
      have hactE : IsActive (mixedRelease lin exp) (mixedProcTime lin exp) A (Sum.inr ()) K :=
        (isActive_iff _ _ A _ K).mpr
          ⟨by simp [exp, scaledCounterexampleExp], by simp [exp, scaledCounterexampleExp]; omega⟩
      have hnoL :
          ¬ ∃ l, IsActive (mixedRelease lin exp) (mixedProcTime lin exp) A (Sum.inl l) K := by
        rintro ⟨l, hl⟩
        cases l
        have hlt := ((isActive_iff _ _ A _ K).mp hl).2
        rw [mixedProcTime_inl] at hlt
        change workDone A (Sum.inl ()) K < K at hlt
        omega
      rcases ((isThresholdAlg_iff 2 1 lin exp A).mp hA_alg K).1 (Or.inr ⟨hnoL, ⟨(), hactE⟩⟩) with
        ⟨e, hAK, _, _⟩
      cases e
      refine ⟨restrictExp_eq_some_of_inr hAK, ?_⟩
      rw [workDone_restrictExp, hwE_K]
      rfl
    rw [mixedTotalCost_eq, linTotalCost_eq_sum, expTotalCost_eq_sum]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hcL, hcE]
    rw [linJobPenalty_eq, expJobPenalty_eq_pow 2 (exp ()) (Nat.zero_le _)]
    simp only [lin, exp, scaledCounterexampleLin, scaledCounterexampleExp, Nat.sub_zero]
    ring

/-- **Concrete refutation of literal Algorithm 1 threshold at `K = 10` (Section 3.2, line 467)**:
With `x = 2`, `M = s_min = 1 / 1024`, and `n = 2`, the claimed bound
`4 * √(M / s_min) + n * log_2(M * n / s_min)` equals `6` (and the sharper
`((2x-1)/(x-1)) * √(M / s_min) + n * log_2(M * n / s_min)` equals `5`), yet there exists a
valid literal threshold schedule `A` and valid alternative `S_alt` such that
`Cost(A) > 6 * Cost(S_alt)` (in fact `Cost(A) / Cost(S_alt) = 2058 / 13 > 158`). -/
theorem alg1_literal_threshold_refuted_concrete :
    let lin := scaledCounterexampleLin 10 (by omega)
    let exp := scaledCounterexampleExp 10
    ∃ A S_alt : Schedule (Unit ⊕ Unit),
      IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) A ∧
      IsThresholdAlg 2 (Real.sqrt (maxLinWeight lin / minStartPenalty exp)) lin exp A ∧
      IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) S_alt ∧
      (4 * Real.sqrt (maxLinWeight lin / minStartPenalty exp) +
        ((Fintype.card Unit + Fintype.card Unit : ℕ) : ℝ) *
          Real.logb 2 (maxLinWeight lin * ((Fintype.card Unit + Fintype.card Unit : ℕ) : ℝ) /
            minStartPenalty exp)) * mixedTotalCost 2 lin exp S_alt <
        mixedTotalCost 2 lin exp A := by
  intro lin exp
  rcases alg1_literal_threshold_unbounded 10 (by omega) with
    ⟨hM, hs, hθ, S_alt, hSalt_val, hSalt_cost, hA_all⟩
  obtain ⟨A, hA_val, hA_alg⟩ :=
    exists_valid_thresholdAlg 2 (Real.sqrt (maxLinWeight lin / minStartPenalty exp)) lin exp
  refine ⟨A, S_alt, hA_val, hA_alg, hSalt_val, ?_⟩
  have hA_cost := hA_all A hA_val hA_alg
  have hlog : Real.logb 2 (maxLinWeight lin * ((Fintype.card Unit + Fintype.card Unit : ℕ) : ℝ) /
      minStartPenalty exp) = 1 := by
    rw [hM, hs]
    have hne : (2 : ℝ) ^ (-((10 : ℕ) : ℤ)) ≠ 0 := ne_of_gt (zpow_pos (by norm_num) _)
    have hsimp : (2 : ℝ) ^ (-((10 : ℕ) : ℤ)) *
        ((Fintype.card Unit + Fintype.card Unit : ℕ) : ℝ) /
        (2 : ℝ) ^ (-((10 : ℕ) : ℤ)) = 2 := by
      simp only [Fintype.card_unit, Nat.cast_add, Nat.cast_one]
      field_simp [hne]
      ring
    rw [hsimp, Real.logb_self_eq_one (by norm_num)]
  rw [hA_cost, hSalt_cost, hlog, hθ]
  simp only [Fintype.card_unit, Nat.cast_add, Nat.cast_one]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((10 : ℕ) : ℤ)) := zpow_pos (by norm_num) _
  have hnum : (4 * 1 + (1 + 1) * 1) * (((10 : ℕ) : ℝ) + 3) <
      ((10 : ℕ) : ℝ) + (2 : ℝ) ^ (10 + 1) := by norm_num
  have hmul := mul_lt_mul_of_pos_left hnum hpos
  linarith

end CaseFourAndScaledAlg1

section SectionFourAlg2

/-- Under Section 4's `IsExpFirstAlg`, the restricted exponential schedule `restrictExp A` is
itself a valid HPF schedule on `exp`. -/
theorem isHPF_restrictExp_of_isExpFirstAlg {ιL ιE : Type*} {x : ℝ}
    (lin : ιL → LinearJob) (exp : ιE → ExpJob) {A : Schedule (ιL ⊕ ιE)}
    (hA_alg : IsExpFirstAlg x lin exp A) :
    IsHPF x exp (restrictExp A) := by
  rw [isHPF_iff]
  intro t ⟨e₀, he₀⟩
  have he₀' := (isActive_iff _ _ (restrictExp A) e₀ t).mp he₀
  rw [workDone_restrictExp] at he₀'
  have he₀_A : IsActive (mixedRelease lin exp) (mixedProcTime lin exp) A (Sum.inr e₀) t :=
    (isActive_iff _ _ A _ t).mpr (by simpa using he₀')
  rcases ((isExpFirstAlg_iff x lin exp A).mp hA_alg t).1 ⟨e₀, he₀_A⟩ with
    ⟨e, hAe, he_act, he_max⟩
  refine ⟨e, restrictExp_eq_some_of_inr hAe, ?_, ?_⟩
  · have h := (isActive_iff _ _ A _ t).mp he_act
    rw [mixedRelease_inr, mixedProcTime_inr, ← workDone_restrictExp] at h
    exact (isActive_iff _ _ (restrictExp A) e t).mpr h
  · intro e' he'
    have he'_A : IsActive (mixedRelease lin exp) (mixedProcTime lin exp) A (Sum.inr e') t := by
      have h := (isActive_iff _ _ (restrictExp A) e' t).mp he'
      rw [workDone_restrictExp] at h
      exact (isActive_iff _ _ A _ t).mpr (by simpa using h)
    have hmax := he_max e' he'_A
    dsimp only at hmax
    rwa [← workDone_restrictExp, ← workDone_restrictExp] at hmax

/-- **Section 4, Algorithm 2 (unconditional general bound, lines 699–701)**:
For every `x ≥ 2`, nonempty linear and exponential job sets, any valid `IsExpFirstAlg` schedule
`A`, and any valid mixed schedule `S`,
`mixedTotalCost x lin exp A ≤ max ((2x-1)/(x-1) + Λ + 1) (|ιL| + |ιE| * Λ) *
mixedTotalCost x lin exp S`, where `Λ = max 0 (log_x(M * n / s_min))`. -/
theorem alg2_competitive_general {ιL ιE : Type*}
    [Fintype ιL] [Nonempty ιL] [Fintype ιE] [Nonempty ιE]
    {x : ℝ} (hx : 2 ≤ x) (lin : ιL → LinearJob) (exp : ιE → ExpJob)
    {A S : Schedule (ιL ⊕ ιE)}
    (hA_val : IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) A)
    (hA_alg : IsExpFirstAlg x lin exp A)
    (hS_val : IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) S) :
    let M := maxLinWeight lin
    let sMin := minStartPenalty exp
    let n : ℕ := Fintype.card ιL + Fintype.card ιE
    let Λ : ℝ := max 0 (Real.logb x (M * (n : ℝ) / sMin))
    mixedTotalCost x lin exp A ≤
      max ((2 * x - 1) / (x - 1) + Λ + 1)
        ((Fintype.card ιL : ℝ) + (Fintype.card ιE : ℝ) * Λ) *
      mixedTotalCost x lin exp S := by
  intro M sMin n Λ
  have hlin_hwf : ∀ t l, A t = some (Sum.inl l) →
      ∀ l', IsActive (fun k ↦ (lin k).release) (fun k ↦ (lin k).procTime) (restrictLin A) l' t →
        (lin l').weight ≤ (lin l).weight := by
    intro t l hAt l' hl'
    have hl'_A : IsActive (mixedRelease lin exp) (mixedProcTime lin exp) A (Sum.inl l') t := by
      have h := (isActive_iff _ _ (restrictLin A) l' t).mp hl'
      rw [workDone_restrictLin] at h
      exact (isActive_iff _ _ A _ t).mpr (by simpa using h)
    have hnoE : ¬ ∃ e, IsActive (mixedRelease lin exp) (mixedProcTime lin exp) A (Sum.inr e) t := by
      intro hex
      rcases ((isExpFirstAlg_iff x lin exp A).mp hA_alg t).1 hex with ⟨e, hAe, _, _⟩
      rw [hAt] at hAe; simp at hAe
    rcases ((isExpFirstAlg_iff x lin exp A).mp hA_alg t).2 ⟨hnoE, ⟨l', hl'_A⟩⟩ with
      ⟨lStar, hAlStar, _, hlStar_max⟩
    rw [hAt] at hAlStar
    have hEq : l = lStar := Sum.inl.inj (Option.some.inj hAlStar)
    subst hEq
    exact hlStar_max l' hl'_A
  have hno_idle : ∀ t, A t = none →
      ¬ ∃ l, IsActive (fun k ↦ (lin k).release) (fun k ↦ (lin k).procTime) (restrictLin A) l t := by
    intro t hAt ⟨l, hl⟩
    have hl_A : IsActive (mixedRelease lin exp) (mixedProcTime lin exp) A (Sum.inl l) t := by
      have h := (isActive_iff _ _ (restrictLin A) l t).mp hl
      rw [workDone_restrictLin] at h
      exact (isActive_iff _ _ A _ t).mpr (by simpa using h)
    by_cases hE : ∃ e, IsActive (mixedRelease lin exp) (mixedProcTime lin exp) A (Sum.inr e) t
    · rcases ((isExpFirstAlg_iff x lin exp A).mp hA_alg t).1 hE with ⟨e, hAe, _, _⟩
      rw [hAt] at hAe; simp at hAe
    · rcases ((isExpFirstAlg_iff x lin exp A).mp hA_alg t).2 ⟨hE, ⟨l, hl_A⟩⟩ with
        ⟨l', hAl', _, _⟩
      rw [hAt] at hAl'; simp at hAl'
  have hL := mixed_lin_cost_le hx lin exp hA_val hS_val hlin_hwf hno_idle
  have hE := hpf_exp_competitive (by linarith : 1 < x) exp
    (isValidSchedule_restrictExp hA_val)
    (isHPF_restrictExp_of_isExpFirstAlg lin exp hA_alg)
    (isValidSchedule_restrictExp hS_val)
  have hSL_nn : 0 ≤ linTotalCost lin (restrictLin S) := by
    rw [linTotalCost_eq_sum]
    exact Finset.sum_nonneg fun l _ ↦ by
      rw [linJobPenalty_eq]; exact mul_nonneg (le_of_lt (lin l).weight_pos) (Nat.cast_nonneg _)
  have hSE_nn : 0 ≤ expTotalCost x exp (restrictExp S) := by
    rw [expTotalCost_eq_sum]
    exact Finset.sum_nonneg fun e _ ↦ le_of_lt (expJobPenalty_pos (by linarith) (exp e) _)
  let C := max ((2 * x - 1) / (x - 1) + Λ + 1)
    ((Fintype.card ιL : ℝ) + (Fintype.card ιE : ℝ) * Λ)
  have hC1 : (2 * x - 1) / (x - 1) + Λ + 1 ≤ C := le_max_left _ _
  have hC2 : (Fintype.card ιL : ℝ) + (Fintype.card ιE : ℝ) * Λ ≤ C := le_max_right _ _
  rw [mixedTotalCost_eq, mixedTotalCost_eq]
  have hsum1 : linTotalCost lin (restrictLin A) + expTotalCost x exp (restrictExp A) ≤
      ((Fintype.card ιL : ℝ) + (Fintype.card ιE : ℝ) * Λ) * linTotalCost lin (restrictLin S) +
      ((2 * x - 1) / (x - 1) + Λ + 1) * expTotalCost x exp (restrictExp S) := by
    linarith
  have hsum2 :
      ((Fintype.card ιL : ℝ) + (Fintype.card ιE : ℝ) * Λ) * linTotalCost lin (restrictLin S) +
      ((2 * x - 1) / (x - 1) + Λ + 1) * expTotalCost x exp (restrictExp S) ≤
      C * (linTotalCost lin (restrictLin S) + expTotalCost x exp (restrictExp S)) := by
    have ha := mul_le_mul_of_nonneg_right hC2 hSL_nn
    have hb := mul_le_mul_of_nonneg_right hC1 hSE_nn
    linarith
  exact le_trans hsum1 hsum2

/-- **Section 4, Algorithm 2 (exact `n * log_x(M * n / s_min)` bound, lines 699–701)**:
Whenever `x ≥ 2` and `x ^ 4 ≤ M * n / s_min`, every valid `IsExpFirstAlg` schedule literally
achieves `mixedTotalCost x lin exp A ≤ n * log_x(M * n / s_min) * mixedTotalCost x lin exp S`. -/
theorem alg2_competitive_paper_bound {ιL ιE : Type*}
    [Fintype ιL] [Nonempty ιL] [Fintype ιE] [Nonempty ιE]
    {x : ℝ} (hx : 2 ≤ x) (lin : ιL → LinearJob) (exp : ιE → ExpJob)
    (hregime : x ^ 4 ≤ maxLinWeight lin * ((Fintype.card ιL + Fintype.card ιE : ℕ) : ℝ) /
      minStartPenalty exp)
    {A S : Schedule (ιL ⊕ ιE)}
    (hA_val : IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) A)
    (hA_alg : IsExpFirstAlg x lin exp A)
    (hS_val : IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) S) :
    let M := maxLinWeight lin
    let sMin := minStartPenalty exp
    let n : ℕ := Fintype.card ιL + Fintype.card ιE
    mixedTotalCost x lin exp A ≤
      (n : ℝ) * Real.logb x (M * (n : ℝ) / sMin) * mixedTotalCost x lin exp S := by
  intro M sMin n
  have hgen := alg2_competitive_general hx lin exp hA_val hA_alg hS_val
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hlog_ge4 : 4 ≤ Real.logb x (M * (n : ℝ) / sMin) := by
    have hpow : Real.logb x (x ^ (4 : ℕ)) = 4 := by
      rw [Real.logb_pow, Real.logb_self_eq_one hx1]
      norm_num
    rw [← hpow]
    exact Real.logb_le_logb_of_le hx1 (pow_pos hx0 4) hregime
  have hΛ_eq : max 0 (Real.logb x (M * (n : ℝ) / sMin)) = Real.logb x (M * (n : ℝ) / sMin) :=
    max_eq_right (by linarith)
  have hcardL_ge1 : 1 ≤ Fintype.card ιL := Fintype.card_pos
  have hcardE_ge1 : 1 ≤ Fintype.card ιE := Fintype.card_pos
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have hcoeff_le3 : (2 * x - 1) / (x - 1) ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hmax_le :
      max ((2 * x - 1) / (x - 1) + max 0 (Real.logb x (M * (n : ℝ) / sMin)) + 1)
        ((Fintype.card ιL : ℝ) +
          (Fintype.card ιE : ℝ) * max 0 (Real.logb x (M * (n : ℝ) / sMin))) ≤
      (n : ℝ) * Real.logb x (M * (n : ℝ) / sMin) := by
    rw [hΛ_eq]
    apply max_le
    · nlinarith
    · set L := Real.logb x (M * (n : ℝ) / sMin)
      have hcast : (n : ℝ) = (Fintype.card ιL : ℝ) + (Fintype.card ιE : ℝ) := by
        dsimp only [n]; push_cast; rfl
      have hL_nn : (0 : ℝ) ≤ (Fintype.card ιL : ℝ) := Nat.cast_nonneg _
      have hmul : (Fintype.card ιL : ℝ) + (Fintype.card ιE : ℝ) * L ≤ (n : ℝ) * L := by
        rw [hcast]
        nlinarith
      exact hmul
  have hcost_nn : 0 ≤ mixedTotalCost x lin exp S := by
    rw [mixedTotalCost_eq, linTotalCost_eq_sum, expTotalCost_eq_sum]
    have h1 : 0 ≤ ∑ l : ιL, linJobPenalty (lin l) (completionTime (restrictLin S) l) :=
      Finset.sum_nonneg fun l _ ↦ by
        rw [linJobPenalty_eq]; exact mul_nonneg (le_of_lt (lin l).weight_pos) (Nat.cast_nonneg _)
    have h2 : 0 ≤ ∑ e : ιE, expJobPenalty x (exp e) (completionTime (restrictExp S) e) :=
      Finset.sum_nonneg fun e _ ↦ le_of_lt (expJobPenalty_pos (by linarith) (exp e) _)
    linarith
  exact le_trans hgen (mul_le_mul_of_nonneg_right hmax_le hcost_nn)

/-- **Formalization note witness (Section 4, line 701)**: Without a regime condition bounding
`M * n / s_min` away from `1`, the literal factor `n * log_x(M * n / s_min)` can be strictly less
than `1` even when `M = s_min = 1` (`x = 10, n = 2 ⇒ 2 * log_10(2) < 1`), so no valid schedule
(in particular no `IsExpFirstAlg` schedule) satisfies
`Cost(A) ≤ n * log_x(M * n / s_min) * Cost(A)`. -/
theorem alg2_literal_unguarded_counterexample :
    let lin : Unit → LinearJob := fun _ ↦ ⟨0, 1, 1, Nat.one_pos, zero_lt_one⟩
    let exp : Unit → ExpJob := fun _ ↦ ⟨0, 1, 1, Nat.one_pos, zero_lt_one⟩
    ∃ A : Schedule (Unit ⊕ Unit),
      IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) A ∧
      IsExpFirstAlg 10 lin exp A ∧
      ((Fintype.card Unit + Fintype.card Unit : ℕ) : ℝ) *
          Real.logb 10 (maxLinWeight lin * ((Fintype.card Unit + Fintype.card Unit : ℕ) : ℝ) /
            minStartPenalty exp) * mixedTotalCost 10 lin exp A <
        mixedTotalCost 10 lin exp A := by
  intro lin exp
  obtain ⟨A, hA_val, hA_alg⟩ := exists_valid_expFirstAlg (by norm_num : (0 : ℝ) < 10) lin exp
  refine ⟨A, hA_val, hA_alg, ?_⟩
  have hM : maxLinWeight lin = 1 :=
    le_antisymm ((maxLinWeight_le_iff lin).mpr fun _ ↦ le_rfl)
      (weight_le_maxLinWeight lin ())
  have hs : minStartPenalty exp = 1 :=
    le_antisymm (minStartPenalty_le_startPenalty exp ())
      ((le_minStartPenalty_iff exp).mpr fun _ ↦ le_rfl)
  have hcost_pos : 0 < mixedTotalCost 10 lin exp A := by
    rw [mixedTotalCost_eq, linTotalCost_eq_sum, expTotalCost_eq_sum]
    have h1 : 0 ≤ ∑ l : Unit, linJobPenalty (lin l) (completionTime (restrictLin A) l) :=
      Finset.sum_nonneg fun l _ ↦ by
        rw [linJobPenalty_eq]; exact mul_nonneg (le_of_lt (lin l).weight_pos) (Nat.cast_nonneg _)
    have h2 : 0 < ∑ e : Unit, expJobPenalty 10 (exp e) (completionTime (restrictExp A) e) := by
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
      exact expJobPenalty_pos (by norm_num) (exp ()) _
    linarith
  have hlog_lt : (2 : ℝ) * Real.logb 10 2 < 1 := by
    have h4lt10 : (2 : ℝ) ^ (2 : ℕ) < 10 := by norm_num
    have h1 : Real.logb 10 ((2 : ℝ) ^ (2 : ℕ)) < Real.logb 10 10 :=
      Real.logb_lt_logb (by norm_num) (by norm_num) h4lt10
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h1
    simpa using h1
  rw [hM, hs]
  simp only [Fintype.card_unit, Nat.cast_add, Nat.cast_one, one_mul, div_one]
  have h2 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h2]
  nlinarith

end SectionFourAlg2

section NonVacuityWitnesses

/-- Concrete non-degenerate mixed instance (`|ιL| = 2`, `|ιE| = 2`, `n = 4`, `x = 2`, `M = 16`,
`s_min = 1`, `M * n / s_min = 64 ≥ 2 ^ 4`) with distinct release times, processing times,
weights, and starting penalties. -/
def nonvacuityLin : Fin 2 → LinearJob
  | ⟨0, _⟩ => ⟨0, 2, 16, by omega, by norm_num⟩
  | ⟨1, _⟩ => ⟨1, 3, 4, by omega, by norm_num⟩

/-- Exponential jobs for the non-degenerate joint-hypothesis witness. -/
def nonvacuityExp : Fin 2 → ExpJob
  | ⟨0, _⟩ => ⟨0, 2, 1, by omega, by norm_num⟩
  | ⟨1, _⟩ => ⟨2, 1, 3, by omega, by norm_num⟩

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness instantiating the
hypotheses of `alg1_scaled_competitive_paper_bound`, `alg2_competitive_paper_bound`,
`hpf_exp_competitive`, and `hwf_lin_competitive` on `|ιL| = 2`, `|ιE| = 2`, `x = 2`, `M = 16`,
`s_min = 1` (`M * n / s_min = 64 ≥ 2 ^ 4`). -/
theorem mixed_algorithms_nonvacuity_witness :
    let lin := nonvacuityLin
    let exp := nonvacuityExp
    maxLinWeight lin = 16 ∧
    minStartPenalty exp = 1 ∧
    minStartPenalty exp ≤ maxLinWeight lin ∧
    (2 : ℝ) ^ 4 ≤ maxLinWeight lin * ((Fintype.card (Fin 2) + Fintype.card (Fin 2) : ℕ) : ℝ) /
      minStartPenalty exp ∧
    ∃ (A₁ A₂ S : Schedule (Fin 2 ⊕ Fin 2)),
      IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) A₁ ∧
      IsThresholdAlg 2 (Real.sqrt (maxLinWeight lin * minStartPenalty exp)) lin exp A₁ ∧
      IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) A₂ ∧
      IsExpFirstAlg 2 lin exp A₂ ∧
      IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) S ∧
      mixedTotalCost 2 lin exp A₁ ≤
        (3 * 4 + 4 * 6) * mixedTotalCost 2 lin exp S ∧
      mixedTotalCost 2 lin exp A₂ ≤
        (4 * 6) * mixedTotalCost 2 lin exp S := by
  intro lin exp
  have hM : maxLinWeight lin = 16 := by
    apply le_antisymm
    · rw [maxLinWeight_le_iff]
      intro l
      fin_cases l <;> norm_num [lin, nonvacuityLin]
    · exact weight_le_maxLinWeight lin (0 : Fin 2)
  have hs : minStartPenalty exp = 1 := by
    apply le_antisymm
    · exact minStartPenalty_le_startPenalty exp (0 : Fin 2)
    · rw [le_minStartPenalty_iff]
      intro e
      fin_cases e <;> norm_num [exp, nonvacuityExp]
  have hMs : minStartPenalty exp ≤ maxLinWeight lin := by rw [hM, hs]; norm_num
  have hreg4 : (2 : ℝ) ^ 4 ≤
      maxLinWeight lin * ((Fintype.card (Fin 2) + Fintype.card (Fin 2) : ℕ) : ℝ) /
        minStartPenalty exp := by
    rw [hM, hs]
    norm_num
  have hreg1 : (2 : ℝ) ≤
      maxLinWeight lin * ((Fintype.card (Fin 2) + Fintype.card (Fin 2) : ℕ) : ℝ) /
        minStartPenalty exp := by
    linarith
  obtain ⟨A₁, hA₁_val, hA₁_alg⟩ :=
    exists_valid_thresholdAlg 2 (Real.sqrt (maxLinWeight lin * minStartPenalty exp)) lin exp
  obtain ⟨A₂, hA₂_val, hA₂_alg⟩ :=
    exists_valid_expFirstAlg (by norm_num : (0 : ℝ) < 2) lin exp
  refine ⟨hM, hs, hMs, hreg4, A₁, A₂, A₂, hA₁_val, hA₁_alg, hA₂_val, hA₂_alg, hA₂_val, ?_, ?_⟩
  · have h1 := (alg1_scaled_competitive_paper_bound (by norm_num : (2 : ℝ) ≤ 2)
      lin exp hMs hreg1 hA₁_val hA₁_alg hA₂_val).1
    have hlog64 : Real.logb 2 64 = 6 := by
      have h64 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
      rw [h64, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    have hsqrt16 : Real.sqrt 16 = 4 := by
      have : (16 : ℝ) = 4 * 4 := by norm_num
      rw [this, Real.sqrt_mul_self (by norm_num)]
    rw [hM, hs] at h1
    simp only [Fintype.card_fin] at h1
    norm_num [hlog64, hsqrt16] at h1 ⊢
    exact h1
  · have h2 := alg2_competitive_paper_bound (by norm_num : (2 : ℝ) ≤ 2)
      lin exp hreg4 hA₂_val hA₂_alg hA₂_val
    have hlog64 : Real.logb 2 64 = 6 := by
      have h64 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
      rw [h64, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [hM, hs] at h2
    simp only [Fintype.card_fin] at h2
    norm_num [hlog64] at h2 ⊢
    exact h2

end NonVacuityWitnesses

end Papers.arxiv_2301_10377

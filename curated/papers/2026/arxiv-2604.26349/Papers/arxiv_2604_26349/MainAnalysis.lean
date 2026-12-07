module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen-Han Hsieh, Ya-Chun Liang,
   "Asymptotically Robust Learning-Augmented Algorithms for Preemptive FIFO Buffer Management",
   arXiv:2604.26349, https://arxiv.org/abs/2604.26349. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26349.Defs
public import Papers.arxiv_2604_26349.Algorithms
public import Papers.arxiv_2604_26349.BufferClearing
public import Papers.arxiv_2604_26349.OnlineBaselines

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive and Repaired Analysis of Algorithm 2 and the Generalized Framework `R(A)`

Formalizes the sound structural properties and repaired guarantees of Algorithm 2 (`mainAlg`) and
the generalized switching framework `R(A)` (`generalizedFrameworkAlg`) from Section 4 of Wen-Han
Hsieh and Ya-Chun Liang,
*Asymptotically Robust Learning-Augmented Algorithms for Preemptive FIFO Buffer Management*
(`arXiv:2604.26349`):

- **Execution dichotomy (`frameworkRunAux_dichotomy`)**: every run of `R(A)` either never switches
  (satisfying both cumulative prediction and baseline checks at the end) or switches at a first
  step `t < σ.length`, after which `R(A)` coincides identically with a fresh run `A.run (σ.drop t)`.
- **No-switch smoothness & competitiveness (`generalizedFramework_noSwitch_smoothness`,
  `generalizedFramework_noSwitch_competitive`)**: whenever no switch occurs, `R(A)` achieves the
  exact `ρ`-consistency-plus-error bound `v(OPT(σ)) ≤ ρ · v(R(A)) + η(σ, σ̂)` as well as the
  baseline competitive guarantee.
- **Repaired bounded-value robustness (`generalizedFramework_bounded_competitive`,
  `generalizedFramework_asymptotically_robust_of_bounded`)**: under uniformly bounded packet values
  `BoundedValues V σ`, any `(β, k₀)`-competitive fallback `A` (`β > 0`) yields
  `v(OPT(σ)) ≤ β · v(R(A)) + (β + 1) · cap · V + 2 · k₀`, establishing both `limsup` and `liminf`
  bounded asymptotic `β`-robustness. Unconditionally instantiated for `Greedy` (`β = 2`) and
  `PG(2 + √3)` (`β = 1 + √3`).
- **Sharpness at `cap = 1` (`generalizedFramework_one_consistent_cap_one`,
  `mainAlg_one_consistent_cap_one`)**: for unit buffer capacity `cap = 1` and `ρ ≥ 1`, `R(A)` is
  `1`-consistent for every deterministic online fallback `A`.
-/

public section

namespace Papers.arxiv_2604_26349

open scoped NNReal

/-! ### Execution Invariants and Switch Dichotomy of `R(A)` -/

/-- Once `st.switched = true`, `frameworkRunAux` stays switched and runs `A.runFrom` from
`(st.algMem, st.algBuf)`. -/
theorem frameworkRunAux_of_switched {cap : ℕ} (A : OnlineAlg cap) (ρ : ℝ)
    (st : FrameworkState A) (σ : ArrivalSeq) (optPosts : List (List Packet))
    (hsw : st.switched = true) :
    (frameworkRunAux A ρ st σ optPosts).1.switched = true ∧
      (frameworkRunAux A ρ st σ optPosts).2 = A.runFrom st.algMem st.algBuf σ := by
  induction σ generalizing st optPosts with
  | nil =>
      rw [frameworkRunAux_nil, OnlineAlg.runFrom_nil]
      exact ⟨hsw, rfl⟩
  | cons arr σs ih =>
      rw [frameworkRunAux_cons, OnlineAlg.runFrom_cons]
      have hstep := frameworkStep_of_switched A ρ st arr (optPosts.headD []) hsw
      dsimp only at hstep
      rw [hstep]
      dsimp only
      set st' : FrameworkState A :=
        { switched := true
          algBuf := (transmit (A.step st.algMem st.algBuf arr).2).2
          algMem := (A.step st.algMem st.algBuf arr).1
          algVal := st.algVal + optionVal (transmit (A.step st.algMem st.algBuf arr).2).1
          baseBuf := (transmit (A.step st.baseMem st.baseBuf arr).2).2
          baseMem := (A.step st.baseMem st.baseBuf arr).1
          baseVal := st.baseVal + optionVal (transmit (A.step st.baseMem st.baseBuf arr).2).1
          predOptVal := st.predOptVal + optionVal (transmit (optPosts.headD [])).1 }
      have htail := ih st' optPosts.tail rfl
      exact ⟨htail.1, congrArg (List.cons _) htail.2⟩

private theorem scheduleVal_take_succ (optPosts : List (List Packet)) (n : ℕ) :
    optionVal (transmit (optPosts.headD [])).1 + scheduleVal (optPosts.tail.take n) =
      scheduleVal (optPosts.take (n + 1)) := by
  cases optPosts with
  | nil => simp
  | cons o os =>
      simp only [List.headD_cons, List.tail_cons, List.take_succ_cons, scheduleVal_cons]

/-- Dichotomy for `frameworkRunAux` starting from an unswitched state satisfying the standing
cumulative checks `st.baseVal ≤ st.algVal` and `st.predOptVal ≤ ρ * st.algVal`: either the run
never switches (and satisfies both cumulative checks at the end), or it switches at some first
step `t < σ.length` with `st.baseVal + prefixVal basePosts t ≤ st.algVal + prefixVal posts t` and
`posts.drop t = A.run (σ.drop t)`. -/
theorem frameworkRunAux_dichotomy {cap : ℕ} (A : OnlineAlg cap) (ρ : ℝ)
    (st : FrameworkState A) (σ : ArrivalSeq) (optPosts : List (List Packet))
    (hsw : st.switched = false) (hbase : st.baseVal ≤ st.algVal)
    (hpred : st.predOptVal ≤ ρ * st.algVal) :
    let res := frameworkRunAux A ρ st σ optPosts
    (res.1.switched = false ∧
      st.baseVal + scheduleVal (A.runFrom st.baseMem st.baseBuf σ) ≤
        st.algVal + scheduleVal res.2 ∧
      st.predOptVal + scheduleVal (optPosts.take σ.length) ≤
        ρ * (st.algVal + scheduleVal res.2)) ∨
    (res.1.switched = true ∧
      ∃ t < σ.length,
        st.baseVal + prefixVal (A.runFrom st.baseMem st.baseBuf σ) t ≤
          st.algVal + prefixVal res.2 t ∧
        res.2.drop t = A.run (σ.drop t)) := by
  induction σ generalizing st optPosts with
  | nil =>
      left
      rw [frameworkRunAux_nil, OnlineAlg.runFrom_nil]
      simp only [List.length_nil, List.take_zero, scheduleVal_nil, add_zero]
      exact ⟨hsw, hbase, hpred⟩
  | cons arr σs ih =>
      dsimp only
      rw [frameworkRunAux_cons, OnlineAlg.runFrom_cons]
      set optHead := optPosts.headD []
      set tentPost := followOptPost (st.algBuf ++ arr) optHead
      set baseStep := A.step st.baseMem st.baseBuf arr
      by_cases htrig :
          st.predOptVal + optionVal (transmit optHead).1 >
            ρ * (st.algVal + optionVal (transmit tentPost).1) ∨
          st.baseVal + optionVal (transmit baseStep.2).1 >
            st.algVal + optionVal (transmit tentPost).1
      · right
        have hstep := frameworkStep_of_trigger A ρ st arr optHead hsw htrig
        dsimp only at hstep
        rw [hstep]
        set stSw : FrameworkState A :=
          { switched := true
            algBuf := (transmit (A.step A.initMem [] arr).2).2
            algMem := (A.step A.initMem [] arr).1
            algVal := st.algVal + optionVal (transmit (A.step A.initMem [] arr).2).1
            baseBuf := (transmit baseStep.2).2
            baseMem := baseStep.1
            baseVal := st.baseVal + optionVal (transmit baseStep.2).1
            predOptVal := st.predOptVal + optionVal (transmit optHead).1 }
        have htail := frameworkRunAux_of_switched A ρ stSw σs optPosts.tail rfl
        refine ⟨htail.1, 0, Nat.succ_pos _, ?_, ?_⟩
        · simp only [prefixVal_eq, List.take_zero, scheduleVal_nil, add_zero]
          exact hbase
        · simp only [List.drop_zero]
          rw [htail.2, OnlineAlg.run_eq_runFrom, OnlineAlg.runFrom_cons]
      · push Not at htrig
        rcases htrig with ⟨hpred', hbase'⟩
        have hstep := frameworkStep_of_no_trigger A ρ st arr optHead hsw hpred' hbase'
        dsimp only at hstep
        rw [hstep]
        set st' : FrameworkState A :=
          { switched := false
            algBuf := (transmit tentPost).2
            algMem := st.algMem
            algVal := st.algVal + optionVal (transmit tentPost).1
            baseBuf := (transmit baseStep.2).2
            baseMem := baseStep.1
            baseVal := st.baseVal + optionVal (transmit baseStep.2).1
            predOptVal := st.predOptVal + optionVal (transmit optHead).1 }
        rcases ih st' optPosts.tail rfl hbase' hpred' with hnosw | hsw_rec
        · left
          rcases hnosw with ⟨hfin_sw, hfin_base, hfin_pred⟩
          refine ⟨hfin_sw, ?_, ?_⟩
          · rw [scheduleVal_cons, scheduleVal_cons]
            dsimp only [st'] at hfin_base
            linarith
          · rw [scheduleVal_cons, List.length_cons, ← scheduleVal_take_succ]
            dsimp only [st'] at hfin_pred
            linarith
        · right
          rcases hsw_rec with ⟨hfin_sw, t, ht_lt, hpre, hdrop⟩
          refine ⟨hfin_sw, t + 1, Nat.succ_lt_succ ht_lt, ?_, ?_⟩
          · simp only [prefixVal_eq, List.take_succ_cons, scheduleVal_cons]
            rw [prefixVal_eq, prefixVal_eq] at hpre
            change st.baseVal + (optionVal (transmit baseStep.2).1 +
              scheduleVal ((A.runFrom baseStep.1 (transmit baseStep.2).2 σs).take t)) ≤
              st.algVal + (optionVal (transmit tentPost).1 +
              scheduleVal ((frameworkRunAux A ρ st' σs optPosts.tail).2.take t))
            linarith
          · simpa only [List.drop_succ_cons] using hdrop

/-! ### No-Switch Smoothness and Competitiveness Bounds -/

/-- Whenever `R(A)` does not switch on `(σ, σ̂)` and both sequences have distinct packets with
`σhat.length ≤ σ.length` (or more generally whenever `opt.schedule σhat` finishes within `σ.length`
steps), `R(A)` satisfies the exact smoothness inequality
`v(OPT(σ)) ≤ ρ · v(R(A)(σ, σ̂)) + η(σ, σ̂)` (with `v(OPT_{≤ |σ|}(σ̂))` bounded by `v(OPT(σ̂))` when
`σhat` is longer; we state the unconditional version using `optVal cap [] σhat` under
`σhat.length ≤ σ.length`). -/
theorem generalizedFramework_noSwitch_smoothness {cap : ℕ} (opt : OptOracle cap)
    (A : OnlineAlg cap) (ρ : ℝ) {σ σhat : ArrivalSeq}
    (hσ : HasDistinctPackets σ) (hσhat : HasDistinctPackets σhat)
    (hlen : σhat.length ≤ σ.length)
    (hnosw : (frameworkRunAux A ρ (FrameworkState.init A) σ (opt.schedule σhat)).1.switched =
      false) :
    optVal cap [] σ ≤
      ρ * scheduleVal ((generalizedFrameworkAlg cap opt A ρ).run σ σhat) +
        predictionError opt σ σhat := by
  have hdich := frameworkRunAux_dichotomy A ρ (FrameworkState.init A) σ (opt.schedule σhat)
    (by simp) (by simp) (by simp)
  rcases hdich with ⟨_, _, hpred⟩ | ⟨htrue, _⟩
  · simp only [FrameworkState.init_predOptVal, FrameworkState.init_algVal, zero_add] at hpred
    have hopt_len : (opt.schedule σhat).length ≤ σ.length := by
      rw [(opt.valid σhat).length_eq]
      exact hlen
    rw [List.take_of_length_le hopt_len, opt.optimal σhat] at hpred
    have herr := abs_optVal_sub_le_predictionError opt hσ hσhat
    have hdiff : optVal cap [] σ - optVal cap [] σhat ≤ predictionError opt σ σhat :=
      (abs_le.mp herr).2
    rw [generalizedFrameworkAlg_run]
    linarith
  · rw [hnosw] at htrue
    cases htrue

/-- Whenever `R(A)` does not switch on a flushed sequence `σ` and `A` is `(β, k₀)`-competitive
with `0 ≤ β`, `R(A)` directly inherits `A`'s competitive guarantee. -/
theorem generalizedFramework_noSwitch_competitive {cap : ℕ} (opt : OptOracle cap)
    (A : OnlineAlg cap) (ρ β k₀ : ℝ) (hβ : 0 ≤ β) (hcomp : IsCompetitive cap A β k₀)
    {σ σhat : ArrivalSeq} (hfl : IsFlushed cap σ)
    (hnosw : (frameworkRunAux A ρ (FrameworkState.init A) σ (opt.schedule σhat)).1.switched =
      false) :
    optVal cap [] σ ≤ β * scheduleVal ((generalizedFrameworkAlg cap opt A ρ).run σ σhat) + k₀ := by
  have hdich := frameworkRunAux_dichotomy A ρ (FrameworkState.init A) σ (opt.schedule σhat)
    (by simp) (by simp) (by simp)
  rcases hdich with ⟨_, hbase, _⟩ | ⟨htrue, _⟩
  · simp only [FrameworkState.init_baseVal, FrameworkState.init_algVal,
      FrameworkState.init_baseMem, FrameworkState.init_baseBuf, zero_add] at hbase
    rw [← OnlineAlg.run_eq_runFrom] at hbase
    have hA := (isCompetitive_iff.mp hcomp).2 σ hfl
    rw [generalizedFrameworkAlg_run]
    nlinarith
  · rw [hnosw] at htrue
    cases htrue

/-! ### Repaired Robustness Under Uniformly Bounded Packet Values -/

private theorem boundedValues_take {V : ℝ} {σ : ArrivalSeq} (hb : BoundedValues V σ) (t : ℕ) :
    BoundedValues V (σ.take t) := by
  rw [boundedValues_iff] at hb ⊢
  intro arr harr p hp
  exact hb arr (List.mem_of_mem_take harr) p hp

private theorem optVal_drop_le_of_flushed {cap : ℕ} {A : OnlineAlg cap} {β k₀ : ℝ}
    (hβ : 0 ≤ β) (hcomp : IsCompetitive cap A β k₀) {σ : ArrivalSeq}
    (hfl : IsFlushed cap σ) (t : ℕ) :
    optVal cap [] (σ.drop t) ≤ β * scheduleVal (A.run (σ.drop t)) + k₀ := by
  rcases isFlushed_iff.mp hfl with ⟨core, rfl⟩
  by_cases ht : t ≤ core.length
  · have hdrop : (core ++ List.replicate cap []).drop t =
        core.drop t ++ List.replicate cap [] := by
      rw [List.drop_append]
      have hsub : t - core.length = 0 := Nat.sub_eq_zero_of_le ht
      simp [hsub]
    rw [hdrop]
    exact (isCompetitive_iff.mp hcomp).2 _ (isFlushed_iff.mpr ⟨core.drop t, rfl⟩)
  · have hdrop : (core ++ List.replicate cap []).drop t =
        List.replicate (cap - (t - core.length)) [] := by
      rw [List.drop_append]
      have hnil : core.drop t = [] := List.drop_eq_nil_of_le (by omega)
      rw [hnil, List.nil_append, List.drop_replicate]
    rw [hdrop, optVal_empty_arrivals_eq_zero]
    have hk : 0 ≤ k₀ := (isCompetitive_iff.mp hcomp).1
    have hval : 0 ≤ scheduleVal (A.run (List.replicate (cap - (t - core.length)) [])) :=
      scheduleVal_nonneg _
    nlinarith

/-- Repaired competitiveness bound for the generalized framework `R(A)` under uniformly bounded
packet values `BoundedValues V σ`: for any `(β, k₀)`-competitive online algorithm `A` (`0 ≤ β`),
any `0 ≤ V`, any `ρ : ℝ`, any flushed `σ` with `BoundedValues V σ`, and any prediction `σ̂`:
`v(OPT(σ)) ≤ β · v(R(A)(σ, σ̂)) + (β + 1) · cap · V + 2 · k₀`. -/
theorem generalizedFramework_bounded_competitive {cap : ℕ} (opt : OptOracle cap)
    {A : OnlineAlg cap} {β k₀ : ℝ} (hβ : 0 ≤ β) (hcomp : IsCompetitive cap A β k₀)
    (ρ : ℝ) {V : ℝ} (hV : 0 ≤ V) {σ : ArrivalSeq} (hfl : IsFlushed cap σ)
    (hb : BoundedValues V σ) (σhat : ArrivalSeq) :
    optVal cap [] σ ≤
      β * scheduleVal ((generalizedFrameworkAlg cap opt A ρ).run σ σhat) +
        (β + 1) * (cap : ℝ) * V + 2 * k₀ := by
  have hk : 0 ≤ k₀ := (isCompetitive_iff.mp hcomp).1
  have hcapV : 0 ≤ (cap : ℝ) * V := mul_nonneg (Nat.cast_nonneg cap) hV
  have hdich := frameworkRunAux_dichotomy A ρ (FrameworkState.init A) σ (opt.schedule σhat)
    (by simp) (by simp) (by simp)
  rcases hdich with ⟨_, hbase, _⟩ | ⟨_, t, _, hpre, hdrop⟩
  · simp only [FrameworkState.init_baseVal, FrameworkState.init_algVal,
      FrameworkState.init_baseMem, FrameworkState.init_baseBuf, zero_add] at hbase
    rw [← OnlineAlg.run_eq_runFrom] at hbase
    have hA := (isCompetitive_iff.mp hcomp).2 σ hfl
    rw [generalizedFrameworkAlg_run]
    nlinarith
  · simp only [FrameworkState.init_baseVal, FrameworkState.init_algVal,
      FrameworkState.init_baseMem, FrameworkState.init_baseBuf, zero_add] at hpre
    rw [← OnlineAlg.run_eq_runFrom] at hpre
    set posts := (frameworkRunAux A ρ (FrameworkState.init A) σ (opt.schedule σhat)).2
    set optS := optSchedule cap [] σ
    have hopt_v : ValidSchedule cap [] σ optS := optSchedule_valid cap [] σ
    have hopt_split : optVal cap [] σ = prefixVal optS t + suffixVal optS t := by
      rw [optVal_eq_scheduleVal, scheduleVal_eq_prefix_add_suffix optS t]
    have hposts_split : scheduleVal posts = prefixVal posts t + suffixVal posts t :=
      scheduleVal_eq_prefix_add_suffix posts t
    -- Prefix bound via flushed prefix optimality + `A` competitiveness + `BoundedValues`.
    have hpre_opt : prefixVal optS t ≤ optVal cap [] (σ.take t ++ List.replicate cap []) :=
      prefixVal_le_optVal_flushed hopt_v t
    have hpre_fl : IsFlushed cap (σ.take t ++ List.replicate cap []) :=
      isFlushed_iff.mpr ⟨σ.take t, rfl⟩
    have hpre_A : optVal cap [] (σ.take t ++ List.replicate cap []) ≤
        β * scheduleVal (A.run (σ.take t ++ List.replicate cap [])) + k₀ :=
      (isCompetitive_iff.mp hcomp).2 _ hpre_fl
    have hpre_flush := onlineAlg_prefix_flush_val_le A σ t
    have hpre_buf : bufVal (scheduleBufAfter [] ((A.run σ).take t)) ≤ (cap : ℝ) * V :=
      bufVal_scheduleBufAfter_le_cap_mul hV (boundedValues_take hb t) ((A.run_valid σ).take t)
    have hpre_final : prefixVal optS t ≤ β * prefixVal posts t + β * ((cap : ℝ) * V) + k₀ := by
      nlinarith
    -- Suffix bound via Bellman suffix optimality + Lemma 1 (`opt_comparison_lemma`).
    have hsuf_opt : suffixVal optS t ≤
        optVal cap (scheduleBufAfter [] (optS.take t)) (σ.drop t) :=
      suffixVal_le_optVal hopt_v t
    have hlem1 := (opt_comparison_lemma cap (scheduleBufAfter [] (optS.take t)) (σ.drop t)).2
    have hsuf_buf : bufVal (scheduleBufAfter [] (optS.take t)) ≤ (cap : ℝ) * V :=
      bufVal_scheduleBufAfter_le_cap_mul hV (boundedValues_take hb t) (hopt_v.take t)
    have hsuf_A := optVal_drop_le_of_flushed hβ hcomp hfl t
    have hsuf_posts : suffixVal posts t = scheduleVal (A.run (σ.drop t)) := by
      rw [suffixVal_eq, hdrop]
    have hsuf_final : suffixVal optS t ≤ β * suffixVal posts t + (cap : ℝ) * V + k₀ := by
      rw [← hsuf_posts] at hsuf_A
      linarith
    rw [generalizedFrameworkAlg_run]
    change optVal cap [] σ ≤ β * scheduleVal posts + (β + 1) * (cap : ℝ) * V + 2 * k₀
    rw [hopt_split, hposts_split]
    nlinarith

/-- Repaired asymptotic `β`-robustness of `R(A)` under uniformly bounded packet values `V ≥ 0`:
for any `(β, k₀)`-competitive online algorithm `A` with `β > 0`, `R(A)` satisfies BOTH the
`limsup` and `liminf` bounded asymptotic `β`-robustness guarantees for every threshold `ρ : ℝ`. -/
theorem generalizedFramework_asymptotically_robust_of_bounded {cap : ℕ} (opt : OptOracle cap)
    {A : OnlineAlg cap} {β k₀ : ℝ} (hβ : 0 < β) (hcomp : IsCompetitive cap A β k₀)
    (ρ : ℝ) {V : ℝ} (hV : 0 ≤ V) :
    IsBoundedAsymptoticallyRobustLimsup cap (generalizedFrameworkAlg cap opt A ρ) V β ∧
      IsBoundedAsymptoticallyRobustLiminf cap (generalizedFrameworkAlg cap opt A ρ) V β := by
  set C : ℝ := (β + 1) * (cap : ℝ) * V + 2 * k₀
  have hC_nn : 0 ≤ C := by
    have hk : 0 ≤ k₀ := (isCompetitive_iff.mp hcomp).1
    have hcapV : 0 ≤ (cap : ℝ) * V := mul_nonneg (Nat.cast_nonneg cap) hV
    dsimp only [C]
    nlinarith
  have hmain : ∀ σ σhat, IsFlushed cap σ → BoundedValues V σ →
      optVal cap [] σ ≤ β * scheduleVal ((generalizedFrameworkAlg cap opt A ρ).run σ σhat) + C := by
    intro σ σhat hfl hb
    have h := generalizedFramework_bounded_competitive opt (le_of_lt hβ) hcomp ρ hV hfl hb σhat
    dsimp only [C]
    linarith
  constructor
  · rw [isBoundedAsymptoticallyRobustLimsup_iff]
    intro ε hε
    refine ⟨max (C / ε) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ 1), ?_⟩
    intro σ σhat hfl hb halg
    have halg_pos : 0 < scheduleVal ((generalizedFrameworkAlg cap opt A ρ).run σ σhat) :=
      lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ 1)) halg
    have hC_le : C ≤ ε * scheduleVal ((generalizedFrameworkAlg cap opt A ρ).run σ σhat) := by
      have h1 : C / ε ≤ scheduleVal ((generalizedFrameworkAlg cap opt A ρ).run σ σhat) :=
        le_trans (le_max_left _ 1) halg
      have h2 := (div_le_iff₀ hε).mp h1
      linarith
    have hbound := hmain σ σhat hfl hb
    rw [div_le_iff₀ halg_pos]
    linarith
  · rw [isBoundedAsymptoticallyRobustLiminf_iff]
    refine ⟨hβ, ?_⟩
    intro ε hε
    refine ⟨max (C / (β * ε)) 1, ?_⟩
    intro σ σhat hfl hb hopt_ge hopt_pos
    have hbound := hmain σ σhat hfl hb
    have hβε : 0 < β * ε := mul_pos hβ hε
    have hC_le : C ≤ β * ε * optVal cap [] σ := by
      have h1 : C / (β * ε) ≤ optVal cap [] σ := le_trans (le_max_left _ 1) hopt_ge
      have h2 := (div_le_iff₀ hβε).mp h1
      linarith
    rw [le_div_iff₀ hopt_pos]
    have hdiv : (1 / β - ε) * optVal cap [] σ * β =
        optVal cap [] σ - β * ε * optVal cap [] σ := by
      field_simp
    nlinarith

/-- Unconditional instantiation of repaired bounded asymptotic robustness for `R(Greedy)`:
`β = 2` under standard Lean axioms (`greedy_strictly_two_competitive`). -/
theorem generalizedFramework_greedy_asymptotically_two_robust_of_bounded (cap : ℕ)
    (opt : OptOracle cap) (ρ : ℝ) {V : ℝ} (hV : 0 ≤ V) :
    IsBoundedAsymptoticallyRobustLimsup cap
        (generalizedFrameworkAlg cap opt (greedyAlg cap) ρ) V 2 ∧
      IsBoundedAsymptoticallyRobustLiminf cap
        (generalizedFrameworkAlg cap opt (greedyAlg cap) ρ) V 2 :=
  generalizedFramework_asymptotically_robust_of_bounded opt (by norm_num)
    (greedy_strictly_two_competitive cap).toIsCompetitive ρ hV

/-- Unconditional instantiation of repaired bounded asymptotic robustness for Algorithm 2
(`mainAlg = R(PG(2 + √3))`): `β = 1 + √3` under standard Lean axioms
(`pg_sqrt3_param_strictly_competitive`). -/
theorem mainAlg_asymptotically_one_add_sqrt3_robust_of_bounded (cap : ℕ)
    (opt : OptOracle cap) (ρ : ℝ) {V : ℝ} (hV : 0 ≤ V) :
    IsBoundedAsymptoticallyRobustLimsup cap (mainAlg cap opt ρ) V (1 + Real.sqrt 3) ∧
      IsBoundedAsymptoticallyRobustLiminf cap (mainAlg cap opt ρ) V (1 + Real.sqrt 3) := by
  rw [mainAlg_eq_generalized]
  exact generalizedFramework_asymptotically_robust_of_bounded opt
    (by linarith [Real.sqrt_nonneg 3])
    (pg_sqrt3_param_strictly_competitive cap).toIsCompetitive ρ hV

/-! ### Sharpness Boundary Case: `cap = 1` Consistency -/

private theorem transmit_snd_eq_nil_of_length_le_one {buf : List Packet} (hlen : buf.length ≤ 1) :
    (transmit buf).2 = [] := by
  cases buf with
  | nil => simp
  | cons p rest =>
      cases rest with
      | nil => simp
      | cons _ _ =>
          simp only [List.length_cons] at hlen
          omega

/-- When `cap = 1`, every step starts from an empty buffer, so an optimal schedule maximizes the
transmitted value at every step independently. -/
private theorem cap_one_step_optimal {optPosts : List (List Packet)} {arr : List Packet}
    {σs : ArrivalSeq} {post aPost : List Packet}
    (hopt_v : ValidSchedule 1 [] (arr :: σs) (post :: optPosts))
    (hopt_eq : scheduleVal (post :: optPosts) = optVal 1 [] (arr :: σs))
    (hsub : List.Sublist aPost arr) (hlen : aPost.length ≤ 1) :
    optionVal (transmit aPost).1 ≤ optionVal (transmit post).1 := by
  rw [validSchedule_cons_iff] at hopt_v
  have hnil_opt : (transmit post).2 = [] := transmit_snd_eq_nil_of_length_le_one hopt_v.2.1
  have hnil_a : (transmit aPost).2 = [] := transmit_snd_eq_nil_of_length_le_one hlen
  have hv_alt : ValidSchedule 1 [] (arr :: σs) (aPost :: optPosts) := by
    rw [validSchedule_cons_iff]
    refine ⟨by simpa using hsub, hlen, ?_⟩
    rw [hnil_a]
    rw [hnil_opt] at hopt_v
    exact hopt_v.2.2
  have hle : scheduleVal (aPost :: optPosts) ≤ optVal 1 [] (arr :: σs) :=
    scheduleVal_le_optVal hv_alt
  rw [← hopt_eq, scheduleVal_cons, scheduleVal_cons] at hle
  linarith

private theorem frameworkRunAux_cap_one_perfect (A : OnlineAlg 1) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (st : FrameworkState A) (σ : ArrivalSeq) (optPosts : List (List Packet))
    (hsw : st.switched = false) (halg_buf : st.algBuf = []) (hbase_buf : st.baseBuf = [])
    (hval_eq : st.predOptVal = st.algVal) (hval_nn : 0 ≤ st.algVal)
    (hbase_le : st.baseVal ≤ st.algVal)
    (hopt_v : ValidSchedule 1 [] σ optPosts)
    (hopt_eq : scheduleVal optPosts = optVal 1 [] σ) :
    (frameworkRunAux A ρ st σ optPosts).2 = optPosts := by
  induction σ generalizing st optPosts with
  | nil =>
      cases optPosts with
      | nil => rw [frameworkRunAux_nil]
      | cons _ _ => exact absurd hopt_v (not_validSchedule_nil_cons 1 [] _ _)
  | cons arr σs ih =>
      cases optPosts with
      | nil => exact absurd hopt_v (not_validSchedule_cons_nil 1 [] arr σs)
      | cons post rest =>
          rw [frameworkRunAux_cons]
          simp only [List.headD_cons, List.tail_cons]
          have hopt_v' := hopt_v
          rw [validSchedule_cons_iff] at hopt_v'
          have hsub_post : List.Sublist post (st.algBuf ++ arr) := by
            rw [halg_buf]
            exact hopt_v'.1
          have hfollow : followOptPost (st.algBuf ++ arr) post = post :=
            followOptPost_eq_of_sublist hsub_post
          have hbase_sub : List.Sublist (A.step st.baseMem st.baseBuf arr).2 arr := by
            simpa [hbase_buf] using A.sublist_step st.baseMem st.baseBuf arr
          have hbase_len : (A.step st.baseMem st.baseBuf arr).2.length ≤ 1 :=
            A.length_step st.baseMem st.baseBuf arr (by simp [hbase_buf])
          have hstep_le :
              optionVal (transmit (A.step st.baseMem st.baseBuf arr).2).1 ≤
                optionVal (transmit post).1 :=
            cap_one_step_optimal hopt_v hopt_eq hbase_sub hbase_len
          have hpost_nn : 0 ≤ optionVal (transmit post).1 := optionVal_nonneg _
          have hpred_ok :
              st.predOptVal + optionVal (transmit post).1 ≤
                ρ * (st.algVal + optionVal (transmit (followOptPost (st.algBuf ++ arr) post)).1) :=
            by
              rw [hfollow, hval_eq]
              nlinarith
          have hbase_ok :
              st.baseVal + optionVal (transmit (A.step st.baseMem st.baseBuf arr).2).1 ≤
                st.algVal + optionVal (transmit (followOptPost (st.algBuf ++ arr) post)).1 := by
            rw [hfollow]
            linarith
          have hstep := frameworkStep_of_no_trigger A ρ st arr post hsw hpred_ok hbase_ok
          dsimp only at hstep
          rw [hstep, hfollow]
          have hrest_v : ValidSchedule 1 [] σs rest := by
            rw [← transmit_snd_eq_nil_of_length_le_one hopt_v'.2.1]
            exact hopt_v'.2.2
          have hrest_opt : scheduleVal rest = optVal 1 [] σs := by
            apply le_antisymm (scheduleVal_le_optVal hrest_v)
            have hcand_v : ValidSchedule 1 [] (arr :: σs) (post :: optSchedule 1 [] σs) := by
              rw [validSchedule_cons_iff]
              refine ⟨hopt_v'.1, hopt_v'.2.1, ?_⟩
              rw [transmit_snd_eq_nil_of_length_le_one hopt_v'.2.1]
              exact optSchedule_valid 1 [] σs
            have hle := scheduleVal_le_optVal hcand_v
            rw [← hopt_eq, scheduleVal_cons, scheduleVal_cons, ← optVal_eq_scheduleVal] at hle
            linarith
          congr 1
          exact ih _ rest rfl (transmit_snd_eq_nil_of_length_le_one hopt_v'.2.1)
            (transmit_snd_eq_nil_of_length_le_one hbase_len)
            (by dsimp only; rw [hval_eq]) (by dsimp only; linarith)
            (by dsimp only; linarith) hrest_v hrest_opt

/-- Sharpness boundary result: when `cap = 1` and `ρ ≥ 1`, `R(A)` never triggers a false switch
under perfect predictions and is `1`-consistent for every deterministic online fallback `A`. -/
theorem generalizedFramework_one_consistent_cap_one (opt : OptOracle 1) (A : OnlineAlg 1)
    {ρ : ℝ} (hρ : 1 ≤ ρ) :
    IsConsistent 1 (generalizedFrameworkAlg 1 opt A ρ) 1 := by
  rw [isConsistent_iff]
  intro σ _ _
  rw [generalizedFrameworkAlg_run,
    frameworkRunAux_cap_one_perfect A hρ (FrameworkState.init A) σ (opt.schedule σ)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (opt.valid σ) (opt.optimal σ),
    one_mul, opt.optimal σ]

/-- Sharpness boundary corollary: Algorithm 2 (`mainAlg`) is `1`-consistent when `cap = 1` and
`ρ ≥ 1` (confirming that the `cap ≥ 2` threshold in the consistency refutation is sharp). -/
theorem mainAlg_one_consistent_cap_one (opt : OptOracle 1) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    IsConsistent 1 (mainAlg 1 opt ρ) 1 := by
  rw [mainAlg_eq_generalized]
  exact generalizedFramework_one_consistent_cap_one opt (pgAlg 1 pgBeta) hρ

end Papers.arxiv_2604_26349

end

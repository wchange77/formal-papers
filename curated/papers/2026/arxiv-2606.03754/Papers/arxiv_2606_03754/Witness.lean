module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández-Pinto, Manuel Bravo,
   Gregory Chockler, Alexey Gotsman, "Fast TetraBFT: Optimizing Latency Where It Matters",
   arXiv:2606.03754, https://arxiv.org/abs/2606.03754. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03754.WitnessBase
import Papers.arxiv_2606_03754.WitnessBuilder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Concrete Non-Degenerate Witnesses for Fast TetraBFT and Original TetraBFT

This module constructs concrete, non-degenerate `n = 4`, `f = 1`, `F = {3}`, `V = Bool` timed
executions with non-constant initial inputs and round-robin leader rotation via
`Cslib.Distributed.rotatingCoordinator` (`CslibFrontier.Computability.Distributed.RoundRobin`),
establishing joint non-vacuity of every headline theorem in this formalization:

## Main results

* `exists_nontrivial_fast_good_case_exec`: a partially synchronous Fast TetraBFT execution with a
  correct initial leader (`0 ∉ {3}`) and non-constant inputs
  (`initVal 0 = true ≠ false = initVal 1`) in which all three correct processes lock `true`, decide
  `true` in view `0` within `3δ`, and also decide `true` in view `1` (jointly inhabiting
  `fast_good_case_latency`, `fast_validity`, `locks_agree`, `view0_agree`,
  `no_unlock_of_locked_by_f_add_one`, `agree_view0_and_higher_view`, `equiv_tetra_async`,
  `agree_higher_views`, `fast_agreement`, and `fast_liveness`).
* `exists_nontrivial_fast_unlocked_exec`: a partially synchronous Fast TetraBFT execution with a
  Byzantine initial leader (`3 ∈ {3}`) and non-constant inputs in which all correct processes stay
  unlocked (`lock = none`) and decide `true` in view `1` (jointly inhabiting
  `equiv_tetra_partial_sync` and `liveness_of_eventually_unlocked`).
* `exists_nontrivial_tetra_exec`: a partially synchronous original TetraBFT execution on `Fin 4`
  with `f = 1`, `F = {3}`, and non-constant inputs (jointly inhabiting `tetra_validity`,
  `tetra_agreement`, and `tetra_liveness`).
-/

public section

namespace Papers.arxiv_2606_03754

open Cslib.Distributed.AsyncByzantine (Envelope)
/-! ### Witness 1: Permanently unlocked execution (Byzantine initial leader `3 ∈ {3}`) -/

private def unlockedPrefixList : List (FastEvent (Fin 4) Bool × ℕ) :=
  [ (.timeout 0, 6), (.timeout 1, 6), (.timeout 2, 6) ]

private theorem unlocked_mkEvent_0 : mkEvent unlockedPrefixList 0 = .timeout 0 :=
  mkEvent_of_lt unlockedPrefixList (by decide)

private theorem unlocked_mkEvent_1 : mkEvent unlockedPrefixList 1 = .timeout 1 :=
  mkEvent_of_lt unlockedPrefixList (by decide)

private theorem unlocked_mkEvent_2 : mkEvent unlockedPrefixList 2 = .timeout 2 :=
  mkEvent_of_lt unlockedPrefixList (by decide)

private theorem decided_view1_of_mkEvent {initL : Fin 4} {initV : Fin 4 → Bool}
    {pref : List (FastEvent (Fin 4) Bool × ℕ)}
    {E : FastExecution (fun _ ↦ True) initL witnessLeader 1 witnessF initV}
    (hEv : E.events = mkEvent pref)
    (hnt : ∀ j (hj : j < pref.length), match (pref[j]'hj).1 with | .tetra _ => False | _ => True)
    {p : Fin 4} (hp : p ∉ witnessF) :
    E.DecidedHigherView p 1 true := by
  have hp3 := (witness_notMem_F_iff p).mp hp
  have hpv : p.val < 3 := by rcases witness_fin4_cases p hp3 with rfl | rfl | rfl <;> decide
  have hdec_ev : E.events (pref.length + (61 + 4 * p.val)) = .tetra (.decide p true) := by
    rw [hEv, mkEvent_of_ge pref (by omega), Nat.add_sub_cancel_left]
    rw [Nat.div_eq_of_lt (by rw [viewLen_eq]; omega),
      Nat.mod_eq_of_lt (by rw [viewLen_eq]; omega), Nat.zero_add]
    exact viewEvent_decide_at (by decide) hp3
  have hnv_ev : E.events (pref.length + p.val) = .tetra (.newView p 1) := by
    rw [hEv, mkEvent_of_ge pref (by omega), Nat.add_sub_cancel_left]
    rw [Nat.div_eq_of_lt (by rw [viewLen_eq]; omega),
      Nat.mod_eq_of_lt (by rw [viewLen_eq]; omega), Nat.zero_add,
      viewEvent_newView_at hpv, fin3_of_val hp3]
  refine ⟨pref.length + (61 + 4 * p.val), hdec_ev, ?_⟩
  have hge := fast_tetra_view_ge_after_newView E hnv_ev
    (k := pref.length + (61 + 4 * p.val)) (by omega)
  have hle : (E.states (pref.length + (61 + 4 * p.val)) p).tetra.view ≤ 1 := by
    by_contra hgt; push Not at hgt
    obtain ⟨j, hj, v', hv', hj_ev⟩ := fast_tetra_exists_newView_of_view_gt E hp hgt
    rw [hEv] at hj_ev
    by_cases hjp : j < pref.length
    · rw [mkEvent_of_lt pref hjp] at hj_ev
      have := hnt j hjp; rw [hj_ev] at this; exact False.elim this
    · rw [mkEvent_of_ge pref hjp, Nat.div_eq_of_lt (by rw [viewLen_eq]; omega)] at hj_ev
      obtain ⟨_, _, hv'1⟩ := viewEvent_newView_eq hj_ev; omega
  omega

/-- Non-degenerate Fast TetraBFT execution on `Fin 4` with `f = 1`, `F = {3}`, Byzantine initial
leader `3 ∈ F`, non-constant initial values `initVal 0 = false ≠ true = initVal 1`, and round-robin
leader `witnessLeader`, where all correct processes remain permanently unlocked (`lock = none`) and
decide `true` in view `1`. Jointly inhabits `equiv_tetra_partial_sync`,
`liveness_of_eventually_unlocked`, and Case 1 of `fast_liveness`. -/
theorem exists_nontrivial_fast_unlocked_exec :
    ∃ (E : FastExecution (fun _ ↦ True) (3 : Fin 4) witnessLeader 1 witnessF (fun p ↦ p != 0))
      (ps : FastPartialSync E),
      3 * 1 + 1 ≤ Fintype.card (Fin 4) ∧
      witnessF.card ≤ 1 ∧
      (∀ p ∉ witnessF, True) ∧
      (∀ p v₀, ∃ v ≥ v₀, witnessLeader v = p) ∧
      ((fun p : Fin 4 ↦ p != 0) 0 ≠ (fun p : Fin 4 ↦ p != 0) 1) ∧
      0 < ps.δ ∧
      (∀ k, ∀ p ∉ witnessF, (E.states k p).lock = none) ∧
      (∀ p ∉ witnessF, E.DecidedHigherView p 1 true) := by
  let initV : Fin 4 → Bool := fun p ↦ p != 0
  let S := mkStates 3 initV unlockedPrefixList
  have hS3 : ∀ p : Fin 4, p ≠ 3 → S 3 p = (FastProcState.init (initV p)).startTetra := by
    intro p hp; rcases witness_fin4_cases p hp with rfl | rfl | rfl <;>
      simp [S, unlocked_mkEvent_0, unlocked_mkEvent_1, unlocked_mkEvent_2]
  have hlen : unlockedPrefixList.length = 3 := rfl
  obtain ⟨E, ps, hSt, hEv, _, _, _, _, _⟩ :=
    mkFastExecution_of_prefix (initL := 3) (initV := initV) (locked := false)
      (pref := unlockedPrefixList)
      (fun i j hij hj ↦ by
        rw [hlen] at hj; interval_cases j <;> interval_cases i <;> simp [unlockedPrefixList])
      (fun i hi ↦ by rw [hlen] at hi; interval_cases i <;> simp [unlockedPrefixList])
      (fun i hi ↦ by rw [hlen] at hi; interval_cases i <;> trivial)
      (fun i hi ↦ by
        rw [hlen] at hi
        interval_cases i
        · simp only [mkStates_succ, mkStates_zero, unlocked_mkEvent_0]
          simp only [unlockedPrefixList, List.getElem_cons_zero, FastStep_timeout,
            witness_notMem_F_iff]
          exact ⟨by decide, rfl, rfl⟩
        · simp only [mkStates_succ, mkStates_zero, unlocked_mkEvent_0, unlocked_mkEvent_1]
          simp only [unlockedPrefixList, List.getElem_cons_zero, List.getElem_cons_succ,
            FastStep_timeout, witness_notMem_F_iff]
          exact ⟨by decide, by simp, rfl⟩
        · simp only [mkStates_succ, mkStates_zero, unlocked_mkEvent_0, unlocked_mkEvent_1,
            unlocked_mkEvent_2]
          simp only [unlockedPrefixList, List.getElem_cons_zero, List.getElem_cons_succ,
            FastStep_timeout, witness_notMem_F_iff]
          exact ⟨by decide, by simp, rfl⟩)
      (fun i hi env hev _ ↦ by
        rw [hlen] at hi; interval_cases i <;> simp [unlockedPrefixList] at hev)
      (fun i hi env _ _ hs ↦ by
        rw [hlen] at hi; interval_cases i <;> simp [unlockedPrefixList] at hs)
      (fun p hp ↦ by
        rcases witness_fin4_cases p hp with rfl | rfl | rfl
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨2, by decide, rfl⟩)
      (fun i hi p hp ↦ by
        rw [hlen] at hi
        have hst : mkStates 3 initV unlockedPrefixList (i + 1) p = FastProcState.init (initV p) ∨
            mkStates 3 initV unlockedPrefixList (i + 1) p =
              (FastProcState.init (initV p)).startTetra := by
          interval_cases i
          · simp only [mkStates_succ, mkStates_zero, unlocked_mkEvent_0, applyFastEvent_timeout]
            rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> simp
          · simp only [mkStates_succ, mkStates_zero, unlocked_mkEvent_0, unlocked_mkEvent_1,
              applyFastEvent_timeout]
            rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> simp
          · simp only [mkStates_succ, mkStates_zero, unlocked_mkEvent_0, unlocked_mkEvent_1,
              unlocked_mkEvent_2, applyFastEvent_timeout]
            rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> simp
        rcases hst with h | h <;> rw [h]
        all_goals
          refine ⟨?_, ?_, ?_, ?_, by simp⟩
          · intro _ hpre; have := hpre.2.2.2; simp at this
          · intro _ hpre
            rcases hpre.2.2 with ⟨Q, hQ, hQv⟩
            rw [quorumSize_eq, Fintype.card_fin] at hQ
            obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
            have := hQv q hq; simp at this
          · intro _ hpre
            rcases hpre.2 with ⟨Q, hQ, hQc⟩
            rw [quorumSize_eq, Fintype.card_fin] at hQ
            obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
            have := hQc q hq; simp at this
          · intro hpre
            rcases hpre with ⟨_, _, hl, _⟩
            simp at hl)
      (show ViewStartInv false 1 (S 3) from
       ⟨fun p hp ↦ by rw [hS3 p hp]; rfl,
        fun p hp ↦ by rw [hS3 p hp]; rfl,
        fun p hp ↦ by rw [hS3 p hp]; rfl,
        fun p hp ↦ Or.inr ⟨rfl, fun q ↦ by rw [hS3 p hp]; rfl⟩,
        fun p hp ↦ by rw [hS3 p hp]; rfl,
        fun h _ ↦ by omega,
        fun p hp ↦ by rw [hS3 p hp]; rfl,
        fun p hp ↦ by rw [hS3 p hp]; rfl,
        fun p hp ↦ by rw [hS3 p hp]; rfl,
        fun p hp ↦ by rw [hS3 p hp]; rfl,
        fun p hp ↦ by rw [hS3 p hp]; rfl,
        fun p hp ↦ by rw [hS3 p hp]; rfl,
        fun p hp ↦ by rw [hS3 p hp]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun p hp q ↦ by
          rw [hS3 p hp]
          exact ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h),
            (fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h),
            (fun _ h ↦ by cases h)⟩,
        fun h _ ↦ by omega,
        fun p hp q e he ↦ by rw [hS3 p hp] at he; rcases he with h | h <;> cases h⟩)
  refine ⟨E, ps, witness_resilience, witness_F_card, fun _ _ ↦ trivial, witnessLeader_rr, by decide,
    ps.delta_pos, ?_, ?_⟩
  · intro k p hp
    have hno_lock : ∀ j, ∀ x, E.events j ≠ .lockCommit p x := by
      intro j x hj; rw [hEv] at hj
      by_cases hjlt : j < unlockedPrefixList.length
      · rw [mkEvent_of_lt unlockedPrefixList hjlt] at hj
        rw [hlen] at hjlt; interval_cases j <;> simp [unlockedPrefixList] at hj
      · rw [mkEvent_of_ge unlockedPrefixList hjlt] at hj
        obtain ⟨te, hte⟩ := viewEvent_is_tetra _ _; rw [hte] at hj; cases hj
    cases hl : (E.states k p).lock with
    | none => rfl
    | some x =>
      obtain ⟨j, _, hj⟩ := fast_lock_some_implies_lockCommit E hp hl
      exact absurd hj (hno_lock j x)
  · intro p hp
    exact decided_view1_of_mkEvent hEv (fun j hj ↦ by rw [hlen] at hj; interval_cases j <;> trivial)
      hp

/-! ### Witness 2: Good-case view-0 execution (`initLeader = 0 ∉ {3}`, decides at `t = 3 = 3δ`) -/

private def goodPrefixList : List (FastEvent (Fin 4) Bool × ℕ) :=
  [ (.sendFastPropose 0, 0),
    (.deliverView0 ⟨0, 0, .fastPropose true⟩, 1), (.vote0 0 true, 1),
    (.deliverView0 ⟨0, 1, .fastPropose true⟩, 1), (.vote0 1 true, 1),
    (.deliverView0 ⟨0, 2, .fastPropose true⟩, 1), (.vote0 2 true, 1),
    (.deliverView0 ⟨0, 0, .vote0 true⟩, 2), (.deliverView0 ⟨1, 0, .vote0 true⟩, 2),
    (.deliverView0 ⟨2, 0, .vote0 true⟩, 2), (.lockCommit 0 true, 2),
    (.deliverView0 ⟨0, 1, .vote0 true⟩, 2), (.deliverView0 ⟨1, 1, .vote0 true⟩, 2),
    (.deliverView0 ⟨2, 1, .vote0 true⟩, 2), (.lockCommit 1 true, 2),
    (.deliverView0 ⟨0, 2, .vote0 true⟩, 2), (.deliverView0 ⟨1, 2, .vote0 true⟩, 2),
    (.deliverView0 ⟨2, 2, .vote0 true⟩, 2), (.lockCommit 2 true, 2),
    (.deliverView0 ⟨0, 0, .commit true⟩, 3), (.deliverView0 ⟨1, 0, .commit true⟩, 3),
    (.deliverView0 ⟨2, 0, .commit true⟩, 3), (.decideView0 0 true, 3),
    (.deliverView0 ⟨0, 1, .commit true⟩, 3), (.deliverView0 ⟨1, 1, .commit true⟩, 3),
    (.deliverView0 ⟨2, 1, .commit true⟩, 3), (.decideView0 1 true, 3),
    (.deliverView0 ⟨0, 2, .commit true⟩, 3), (.deliverView0 ⟨1, 2, .commit true⟩, 3),
    (.deliverView0 ⟨2, 2, .commit true⟩, 3), (.decideView0 2 true, 3),
    (.timeout 0, 6), (.timeout 1, 6), (.timeout 2, 6) ]

private theorem goodPrefixList_snd (i : ℕ) (hi : i < goodPrefixList.length) :
    (goodPrefixList[i]'hi).2 =
      if i = 0 then 0 else if i < 7 then 1 else if i < 19 then 2
      else if i < 31 then 3 else 6 := by
  have hi' : i < 34 := hi
  interval_cases i <;> rfl

private theorem receiveView0_non_rcvd (st : FastProcState (Fin 4) Bool) (l src : Fin 4)
    (m : View0Msg Bool) :
    let st' := st.receiveView0 l src m
    st'.startedTetra = st.startedTetra ∧ st'.voted0 = st.voted0 ∧
    st'.committed0 = st.committed0 ∧ st'.lock = st.lock ∧ st'.decided0 = st.decided0 ∧
    st'.tetra = st.tetra ∧ st'.unlockVote2 = st.unlockVote2 :=
  ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

private theorem applyFastEvent_rcvdFastPropose_of_ne (l : Fin 4)
    (st : Fin 4 → FastProcState (Fin 4) Bool) (ev : FastEvent (Fin 4) Bool) (p : Fin 4)
    (h : match ev with
      | .deliverView0 ⟨_, d, .fastPropose _⟩ => p ≠ d
      | .tetra _ => False
      | _ => True) :
    (applyFastEvent l st ev p).rcvdFastPropose = (st p).rcvdFastPropose := by
  cases ev with
  | sendFastPropose q => by_cases hp : p = q <;> simp [hp]
  | deliverView0 env =>
    rcases env with ⟨src, dst, body⟩
    by_cases hp : p = dst
    · subst hp; cases body with
      | fastPropose _ => exact False.elim (h rfl)
      | vote0 _ =>
        simp only [applyFastEvent_deliverView0, Function.update_self,
          FastProcState.receiveView0_vote0]
        cases (st p).rcvdVote0 src <;> rfl
      | commit _ =>
        simp only [applyFastEvent_deliverView0, Function.update_self,
          FastProcState.receiveView0_commit]
        cases (st p).rcvdCommit src <;> rfl
    · simp [hp]
  | vote0 q _ => by_cases hp : p = q <;> simp [hp]
  | lockCommit q _ => by_cases hp : p = q <;> simp [hp]
  | decideView0 q _ => by_cases hp : p = q <;> simp [hp]
  | timeout q => by_cases hp : p = q <;> simp [hp]
  | unlock q => by_cases hp : p = q <;> simp [hp]
  | tetra _ => exact False.elim h

private theorem applyFastEvent_rcvdVote0_of_ne (l : Fin 4)
    (st : Fin 4 → FastProcState (Fin 4) Bool) (ev : FastEvent (Fin 4) Bool) (p s : Fin 4)
    (h : match ev with
      | .deliverView0 ⟨src, dst, .vote0 _⟩ => p ≠ dst ∨ s ≠ src
      | .tetra _ => False
      | _ => True) :
    (applyFastEvent l st ev p).rcvdVote0 s = (st p).rcvdVote0 s := by
  cases ev with
  | sendFastPropose q => by_cases hp : p = q <;> simp [hp]
  | deliverView0 env =>
    rcases env with ⟨src, dst, body⟩
    by_cases hp : p = dst
    · subst hp; cases body with
      | fastPropose _ =>
        simp only [applyFastEvent_deliverView0, Function.update_self,
          FastProcState.receiveView0_fastPropose]
        split_ifs
        · cases (st p).rcvdFastPropose <;> rfl
        · rfl
      | vote0 _ =>
        have hs : s ≠ src := h.resolve_left (not_not.mpr rfl)
        simp only [applyFastEvent_deliverView0, Function.update_self,
          FastProcState.receiveView0_vote0]
        cases (st p).rcvdVote0 src <;> simp [hs]
      | commit _ =>
        simp only [applyFastEvent_deliverView0, Function.update_self,
          FastProcState.receiveView0_commit]
        cases (st p).rcvdCommit src <;> rfl
    · simp [hp]
  | vote0 q _ => by_cases hp : p = q <;> simp [hp]
  | lockCommit q _ => by_cases hp : p = q <;> simp [hp]
  | decideView0 q _ => by_cases hp : p = q <;> simp [hp]
  | timeout q => by_cases hp : p = q <;> simp [hp]
  | unlock q => by_cases hp : p = q <;> simp [hp]
  | tetra _ => exact False.elim h

private theorem applyFastEvent_rcvdCommit_of_ne (l : Fin 4)
    (st : Fin 4 → FastProcState (Fin 4) Bool) (ev : FastEvent (Fin 4) Bool) (p s : Fin 4)
    (h : match ev with
      | .deliverView0 ⟨src, dst, .commit _⟩ => p ≠ dst ∨ s ≠ src
      | .tetra _ => False
      | _ => True) :
    (applyFastEvent l st ev p).rcvdCommit s = (st p).rcvdCommit s := by
  cases ev with
  | sendFastPropose q => by_cases hp : p = q <;> simp [hp]
  | deliverView0 env =>
    rcases env with ⟨src, dst, body⟩
    by_cases hp : p = dst
    · subst hp; cases body with
      | fastPropose _ =>
        simp only [applyFastEvent_deliverView0, Function.update_self,
          FastProcState.receiveView0_fastPropose]
        split_ifs
        · cases (st p).rcvdFastPropose <;> rfl
        · rfl
      | vote0 _ =>
        simp only [applyFastEvent_deliverView0, Function.update_self,
          FastProcState.receiveView0_vote0]
        cases (st p).rcvdVote0 src <;> rfl
      | commit _ =>
        have hs : s ≠ src := h.resolve_left (not_not.mpr rfl)
        simp only [applyFastEvent_deliverView0, Function.update_self,
          FastProcState.receiveView0_commit]
        cases (st p).rcvdCommit src <;> simp [hs]
    · simp [hp]
  | vote0 q _ => by_cases hp : p = q <;> simp [hp]
  | lockCommit q _ => by_cases hp : p = q <;> simp [hp]
  | decideView0 q _ => by_cases hp : p = q <;> simp [hp]
  | timeout q => by_cases hp : p = q <;> simp [hp]
  | unlock q => by_cases hp : p = q <;> simp [hp]
  | tetra _ => exact False.elim h

private theorem applyFastEvent_non_rcvd_of_ne (l : Fin 4)
    (st : Fin 4 → FastProcState (Fin 4) Bool) (ev : FastEvent (Fin 4) Bool) (p : Fin 4)
    (hnt : match ev with | .tetra _ => False | _ => True) :
    (ev ≠ .timeout p → (applyFastEvent l st ev p).startedTetra = (st p).startedTetra) ∧
    ((∀ x, ev ≠ .vote0 p x) → (applyFastEvent l st ev p).voted0 = (st p).voted0) ∧
    ((∀ x, ev ≠ .lockCommit p x) → ev ≠ .unlock p →
      (applyFastEvent l st ev p).committed0 = (st p).committed0 ∧
      (applyFastEvent l st ev p).lock = (st p).lock ∧
      (applyFastEvent l st ev p).tetra.val = (st p).tetra.val) ∧
    ((∀ x, ev ≠ .decideView0 p x) → (applyFastEvent l st ev p).decided0 = (st p).decided0) := by
  cases ev with
  | sendFastPropose q => by_cases hp : p = q <;> simp [hp]
  | deliverView0 env =>
    rcases env with ⟨src, dst, body⟩
    by_cases hp : p = dst
    · subst hp; have hnr := receiveView0_non_rcvd (st p) l src body
      simp only [applyFastEvent_deliverView0, Function.update_self]
      exact ⟨fun _ ↦ hnr.1, fun _ ↦ hnr.2.1,
        fun _ _ ↦ ⟨hnr.2.2.1, hnr.2.2.2.1, by rw [hnr.2.2.2.2.2.1]⟩, fun _ ↦ hnr.2.2.2.2.1⟩
    · simp [hp]
  | vote0 q x =>
    by_cases hp : p = q
    · subst hp; exact ⟨fun _ ↦ by simp, fun h ↦ False.elim (h x rfl),
        fun _ _ ↦ by simp, fun _ ↦ by simp⟩
    · simp [hp]
  | lockCommit q x =>
    by_cases hp : p = q
    · subst hp; exact ⟨fun _ ↦ by simp, fun _ ↦ by simp,
        fun h _ ↦ False.elim (h x rfl), fun _ ↦ by simp⟩
    · simp [hp]
  | decideView0 q x =>
    by_cases hp : p = q
    · subst hp; exact ⟨fun _ ↦ by simp, fun _ ↦ by simp,
        fun _ _ ↦ by simp, fun h ↦ False.elim (h x rfl)⟩
    · simp [hp]
  | timeout q =>
    by_cases hp : p = q
    · subst hp; exact ⟨fun h ↦ False.elim (h rfl), fun _ ↦ by simp,
        fun _ _ ↦ by simp, fun _ ↦ by simp⟩
    · simp [hp]
  | unlock q =>
    by_cases hp : p = q
    · subst hp; exact ⟨fun _ ↦ by simp, fun _ ↦ by simp,
        fun _ h ↦ False.elim (h rfl), fun _ ↦ by simp⟩
    · simp [hp]
  | tetra _ => exact False.elim hnt

private abbrev goodInitV : Fin 4 → Bool := fun p ↦ p == 0

private def goodS : ℕ → Fin 4 → FastProcState (Fin 4) Bool :=
  mkStates 0 goodInitV goodPrefixList

private theorem goodS_succ (i : ℕ) (hi : i < 34) :
    goodS (i + 1) = applyFastEvent 0 (goodS i) (goodPrefixList[i]'hi).1 := by
  rw [goodS, mkStates_succ, mkEvent_of_lt goodPrefixList hi]

private theorem goodPrefix_nt (k : ℕ) (hk : k < 34) :
    match (goodPrefixList[k]'hk).1 with | .tetra _ => False | _ => True := by
  interval_cases k <;> trivial

private theorem goodPrefix_tetra_init : ∀ i ≤ 34, ∀ p : Fin 4,
    (goodS i p).tetra.view = 0 ∧ (goodS i p).tetra.v1 = none ∧ (goodS i p).tetra.prevV1 = none ∧
    (goodS i p).tetra.v2 = none ∧ (goodS i p).tetra.prevV2 = none ∧ (goodS i p).tetra.v3 = none ∧
    (goodS i p).tetra.v4 = none ∧
    (∀ q, (goodS i p).tetra.rcvdSuggest q = none ∧ (goodS i p).tetra.rcvdProof q = none ∧
      (goodS i p).tetra.rcvdPropose q = none ∧ (goodS i p).tetra.rcvdVote1 q = none ∧
      (goodS i p).tetra.rcvdVote2 q = none ∧ (goodS i p).tetra.rcvdVote3 q = none ∧
      (goodS i p).tetra.rcvdVote4 q = none) ∧
    (goodS i p).unlockVote2 = fun _ ↦ TwoLatestVote2.empty Bool := by
  intro i hi
  induction i with
  | zero =>
    intro p
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ ↦ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  | succ i ih =>
    intro p; have hih := ih (Nat.le_of_succ_le hi) p
    have hi34 : i < 34 := by omega
    rw [goodS_succ i hi34]
    have hnt : ∀ ev : FastEvent (Fin 4) Bool,
        (match ev with | .tetra _ => False | _ => True) →
        let st' := applyFastEvent 0 (goodS i) ev p
        st'.tetra.view = 0 ∧ st'.tetra.v1 = none ∧ st'.tetra.prevV1 = none ∧
        st'.tetra.v2 = none ∧ st'.tetra.prevV2 = none ∧ st'.tetra.v3 = none ∧
        st'.tetra.v4 = none ∧
        (∀ q, st'.tetra.rcvdSuggest q = none ∧ st'.tetra.rcvdProof q = none ∧
          st'.tetra.rcvdPropose q = none ∧ st'.tetra.rcvdVote1 q = none ∧
          st'.tetra.rcvdVote2 q = none ∧ st'.tetra.rcvdVote3 q = none ∧
          st'.tetra.rcvdVote4 q = none) ∧
        st'.unlockVote2 = fun _ ↦ TwoLatestVote2.empty Bool := by
      intro ev hev
      cases ev with
      | sendFastPropose q =>
        by_cases hpq : p = q
        · subst hpq; simp only [applyFastEvent_sendFastPropose, Function.update_self]; exact hih
        · simp only [applyFastEvent_sendFastPropose, Function.update_of_ne hpq]; exact hih
      | deliverView0 env =>
        by_cases hpq : p = env.dest
        · have hnr := receiveView0_non_rcvd (goodS i p) 0 env.src env.body
          subst hpq
          simp only [applyFastEvent_deliverView0, Function.update_self, hnr.2.2.2.2.2.1,
            hnr.2.2.2.2.2.2]
          exact hih
        · simp only [applyFastEvent_deliverView0, Function.update_of_ne hpq]; exact hih
      | vote0 q _ =>
        by_cases hpq : p = q
        · subst hpq; simp only [applyFastEvent_vote0, Function.update_self]; exact hih
        · simp only [applyFastEvent_vote0, Function.update_of_ne hpq]; exact hih
      | lockCommit q _ =>
        by_cases hpq : p = q
        · subst hpq; simp only [applyFastEvent_lockCommit, Function.update_self]
          exact ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1,
            hih.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.1,
            (funext (FastProcState.lockVal_unlockVote2 _ _)).trans hih.2.2.2.2.2.2.2.2⟩
        · simp only [applyFastEvent_lockCommit, Function.update_of_ne hpq]; exact hih
      | decideView0 q _ =>
        by_cases hpq : p = q
        · subst hpq; simp only [applyFastEvent_decideView0, Function.update_self]; exact hih
        · simp only [applyFastEvent_decideView0, Function.update_of_ne hpq]; exact hih
      | timeout q =>
        by_cases hpq : p = q
        · subst hpq; simp only [applyFastEvent_timeout, Function.update_self,
            FastProcState.startTetra_tetra]
          exact ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1,
            hih.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.1,
            (funext (FastProcState.startTetra_unlockVote2 _)).trans hih.2.2.2.2.2.2.2.2⟩
        · simp only [applyFastEvent_timeout, Function.update_of_ne hpq]; exact hih
      | unlock q =>
        by_cases hpq : p = q
        · subst hpq; simp only [applyFastEvent_unlock, Function.update_self]; exact hih
        · simp only [applyFastEvent_unlock, Function.update_of_ne hpq]; exact hih
      | tetra _ => exact False.elim hev
    exact hnt _ (goodPrefix_nt i hi34)

private theorem goodPrefix_st_touch (p : Fin 4) (hp : p ≠ 3) :
    (∀ i ≤ 31 + p.val, (goodS i p).startedTetra = false) ∧
    (∀ i, 31 + p.val < i → i ≤ 34 → (goodS i p).startedTetra = true) := by
  have hneq : ∀ k < 34, k ≠ 31 + p.val →
      (goodS (k + 1) p).startedTetra = (goodS k p).startedTetra := by
    intro k hk hne; rw [goodS_succ k hk]
    apply (applyFastEvent_non_rcvd_of_ne 0 (goodS k) _ p (goodPrefix_nt k hk)).1
    interval_cases k <;>
      simp only [goodPrefixList, List.getElem_cons_zero, List.getElem_cons_succ] <;>
      (intro h; cases h) <;> exact hne rfl
  have hpre : ∀ i ≤ 31 + p.val, (goodS i p).startedTetra = false := fun i hi ↦ by
    rw [run_const_range goodS (·.startedTetra) p (Nat.zero_le i)
      (fun k _ hk ↦ hneq k
        (by rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> omega) (by omega))]
    rfl
  have hat : (goodS (31 + p.val + 1) p).startedTetra = true := by
    rcases witness_fin4_cases p hp with rfl | rfl | rfl <;>
      (rw [goodS_succ _ (by decide)]; simp [goodPrefixList])
  exact ⟨hpre, fun i h1 h2 ↦ by
    rw [run_const_range goodS (·.startedTetra) p (a := 31 + p.val + 1) (by omega)
      (fun k hk1 hk2 ↦ hneq k (by omega) (by omega)), hat]⟩

private theorem goodPrefix_rfp_touch (p : Fin 4) (hp : p ≠ 3) :
    (∀ i ≤ 1 + 2 * p.val, (goodS i p).rcvdFastPropose = none) ∧
    (∀ i, 1 + 2 * p.val < i → i ≤ 34 → (goodS i p).rcvdFastPropose = some true) := by
  have hneq : ∀ k < 34, k ≠ 1 + 2 * p.val →
      (goodS (k + 1) p).rcvdFastPropose = (goodS k p).rcvdFastPropose := by
    intro k hk hne; rw [goodS_succ k hk]
    apply applyFastEvent_rcvdFastPropose_of_ne
    interval_cases k <;>
      simp only [goodPrefixList, List.getElem_cons_zero, List.getElem_cons_succ] <;>
      (rintro rfl; exact hne rfl)
  have hpre : ∀ i ≤ 1 + 2 * p.val, (goodS i p).rcvdFastPropose = none := fun i hi ↦ by
    rw [run_const_range goodS (·.rcvdFastPropose) p (Nat.zero_le i)
      (fun k _ hk ↦ hneq k
        (by rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> omega) (by omega))]
    rfl
  have hat : (goodS (1 + 2 * p.val + 1) p).rcvdFastPropose = some true := by
    rcases witness_fin4_cases p hp with rfl | rfl | rfl <;>
      (have h0 := hpre _ le_rfl; simp at h0; rw [goodS_succ _ (by decide)]
       simp [goodPrefixList, h0])
  exact ⟨hpre, fun i h1 h2 ↦ by
    rw [run_const_range goodS (·.rcvdFastPropose) p (a := 1 + 2 * p.val + 1) (by omega)
      (fun k hk1 hk2 ↦ hneq k (by omega) (by omega)), hat]⟩

private theorem goodPrefix_v0_touch (p : Fin 4) (hp : p ≠ 3) :
    (∀ i ≤ 2 + 2 * p.val, (goodS i p).voted0 = false) ∧
    (∀ i, 2 + 2 * p.val < i → i ≤ 34 → (goodS i p).voted0 = true) := by
  have hneq : ∀ k < 34, k ≠ 2 + 2 * p.val → (goodS (k + 1) p).voted0 = (goodS k p).voted0 := by
    intro k hk hne; rw [goodS_succ k hk]
    apply (applyFastEvent_non_rcvd_of_ne 0 (goodS k) _ p (goodPrefix_nt k hk)).2.1
    interval_cases k <;>
      simp only [goodPrefixList, List.getElem_cons_zero, List.getElem_cons_succ] <;>
      (intro _ h; cases h) <;> exact hne rfl
  have hpre : ∀ i ≤ 2 + 2 * p.val, (goodS i p).voted0 = false := fun i hi ↦ by
    rw [run_const_range goodS (·.voted0) p (Nat.zero_le i)
      (fun k _ hk ↦ hneq k
        (by rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> omega) (by omega))]
    rfl
  have hat : (goodS (2 + 2 * p.val + 1) p).voted0 = true := by
    rcases witness_fin4_cases p hp with rfl | rfl | rfl <;>
      (rw [goodS_succ _ (by decide)]; simp [goodPrefixList])
  exact ⟨hpre, fun i h1 h2 ↦ by
    rw [run_const_range goodS (·.voted0) p (a := 2 + 2 * p.val + 1) (by omega)
      (fun k hk1 hk2 ↦ hneq k (by omega) (by omega)), hat]⟩

private theorem goodPrefix_rv0_touch (p : Fin 4) (hp : p ≠ 3) (s : Fin 4) :
    (s = 3 → ∀ i ≤ 34, (goodS i p).rcvdVote0 s = none) ∧
    (s ≠ 3 → (∀ i ≤ 7 + 4 * p.val + s.val, (goodS i p).rcvdVote0 s = none) ∧
      (∀ i, 7 + 4 * p.val + s.val < i → i ≤ 34 → (goodS i p).rcvdVote0 s = some true)) := by
  have hneq : ∀ k < 34, (s = 3 ∨ k ≠ 7 + 4 * p.val + s.val) →
      (goodS (k + 1) p).rcvdVote0 s = (goodS k p).rcvdVote0 s := by
    intro k hk hne; rw [goodS_succ k hk]
    apply applyFastEvent_rcvdVote0_of_ne
    interval_cases k <;>
      simp only [goodPrefixList, List.getElem_cons_zero, List.getElem_cons_succ]
    all_goals
      by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩
      rcases hne with h | h
      · cases h
      · exact h rfl
  refine ⟨fun hs3 i hi ↦ by
      rw [run_const_range goodS (fun st ↦ st.rcvdVote0 s) p (Nat.zero_le i)
        (fun k _ hk ↦ hneq k (by omega) (Or.inl hs3))]; rfl,
    fun hs3 ↦ ?_⟩
  have hpre : ∀ i ≤ 7 + 4 * p.val + s.val, (goodS i p).rcvdVote0 s = none := fun i hi ↦ by
    rw [run_const_range goodS (fun st ↦ st.rcvdVote0 s) p (Nat.zero_le i)
      (fun k _ hk ↦ hneq k (by rcases witness_fin4_cases p hp with rfl | rfl | rfl <;>
        rcases witness_fin4_cases s hs3 with rfl | rfl | rfl <;> omega) (Or.inr (by omega)))]; rfl
  have hat : (goodS (7 + 4 * p.val + s.val + 1) p).rcvdVote0 s = some true := by
    rcases witness_fin4_cases p hp with rfl | rfl | rfl <;>
      rcases witness_fin4_cases s hs3 with rfl | rfl | rfl <;>
      (have h0 := hpre _ le_rfl; simp at h0; rw [goodS_succ _ (by decide)]
       simp [goodPrefixList, h0])
  exact ⟨hpre, fun i h1 h2 ↦ by
    rw [run_const_range goodS (fun st ↦ st.rcvdVote0 s) p (a := 7 + 4 * p.val + s.val + 1)
      (by omega) (fun k hk1 hk2 ↦ hneq k (by omega) (Or.inr (by omega))), hat]⟩

private theorem goodPrefix_lk_touch (p : Fin 4) (hp : p ≠ 3) :
    (∀ i ≤ 10 + 4 * p.val, (goodS i p).committed0 = false ∧ (goodS i p).lock = none) ∧
    (∀ i, 10 + 4 * p.val < i → i ≤ 34 →
      (goodS i p).committed0 = true ∧ (goodS i p).lock = some true ∧
      (goodS i p).tetra.val = true) := by
  have hneq : ∀ k < 34, k ≠ 10 + 4 * p.val →
      (goodS (k + 1) p).committed0 = (goodS k p).committed0 ∧
      (goodS (k + 1) p).lock = (goodS k p).lock ∧
      (goodS (k + 1) p).tetra.val = (goodS k p).tetra.val := by
    intro k hk hne; rw [goodS_succ k hk]
    apply (applyFastEvent_non_rcvd_of_ne 0 (goodS k) _ p (goodPrefix_nt k hk)).2.2.1
    · interval_cases k <;>
        simp only [goodPrefixList, List.getElem_cons_zero, List.getElem_cons_succ] <;>
        (intro _ h; cases h) <;> exact hne rfl
    · interval_cases k <;>
        simp only [goodPrefixList, List.getElem_cons_zero, List.getElem_cons_succ] <;>
        intro h <;> cases h
  have hpre : ∀ i ≤ 10 + 4 * p.val, (goodS i p).committed0 = false ∧ (goodS i p).lock = none :=
    fun i hi ↦
      ⟨by rw [run_const_range goodS (·.committed0) p (Nat.zero_le i)
          (fun k _ hk ↦ (hneq k
            (by rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> omega)
            (by omega)).1)]; rfl,
       by rw [run_const_range goodS (·.lock) p (Nat.zero_le i)
          (fun k _ hk ↦ (hneq k
            (by rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> omega)
            (by omega)).2.1)]; rfl⟩
  have hat : (goodS (10 + 4 * p.val + 1) p).committed0 = true ∧
      (goodS (10 + 4 * p.val + 1) p).lock = some true ∧
      (goodS (10 + 4 * p.val + 1) p).tetra.val = true := by
    rcases witness_fin4_cases p hp with rfl | rfl | rfl <;>
      (rw [goodS_succ _ (by decide)]; simp [goodPrefixList])
  exact ⟨hpre, fun i h1 h2 ↦
    ⟨by rw [run_const_range goodS (·.committed0) p (a := 10 + 4 * p.val + 1) (by omega)
        (fun k hk1 hk2 ↦ (hneq k (by omega) (by omega)).1), hat.1],
     by rw [run_const_range goodS (·.lock) p (a := 10 + 4 * p.val + 1) (by omega)
        (fun k hk1 hk2 ↦ (hneq k (by omega) (by omega)).2.1), hat.2.1],
     by rw [run_const_range goodS (fun st ↦ st.tetra.val) p (a := 10 + 4 * p.val + 1) (by omega)
        (fun k hk1 hk2 ↦ (hneq k (by omega) (by omega)).2.2), hat.2.2]⟩⟩

private theorem goodPrefix_rcm_touch (p : Fin 4) (hp : p ≠ 3) (s : Fin 4) :
    (s = 3 → ∀ i ≤ 34, (goodS i p).rcvdCommit s = none) ∧
    (s ≠ 3 → (∀ i ≤ 19 + 4 * p.val + s.val, (goodS i p).rcvdCommit s = none) ∧
      (∀ i, 19 + 4 * p.val + s.val < i → i ≤ 34 → (goodS i p).rcvdCommit s = some true)) := by
  have hneq : ∀ k < 34, (s = 3 ∨ k ≠ 19 + 4 * p.val + s.val) →
      (goodS (k + 1) p).rcvdCommit s = (goodS k p).rcvdCommit s := by
    intro k hk hne; rw [goodS_succ k hk]
    apply applyFastEvent_rcvdCommit_of_ne
    interval_cases k <;>
      simp only [goodPrefixList, List.getElem_cons_zero, List.getElem_cons_succ]
    all_goals
      by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩
      rcases hne with h | h
      · cases h
      · exact h rfl
  refine ⟨fun hs3 i hi ↦ by
      rw [run_const_range goodS (fun st ↦ st.rcvdCommit s) p (Nat.zero_le i)
        (fun k _ hk ↦ hneq k (by omega) (Or.inl hs3))]; rfl,
    fun hs3 ↦ ?_⟩
  have hpre : ∀ i ≤ 19 + 4 * p.val + s.val, (goodS i p).rcvdCommit s = none := fun i hi ↦ by
    rw [run_const_range goodS (fun st ↦ st.rcvdCommit s) p (Nat.zero_le i)
      (fun k _ hk ↦ hneq k (by rcases witness_fin4_cases p hp with rfl | rfl | rfl <;>
        rcases witness_fin4_cases s hs3 with rfl | rfl | rfl <;> omega) (Or.inr (by omega)))]; rfl
  have hat : (goodS (19 + 4 * p.val + s.val + 1) p).rcvdCommit s = some true := by
    rcases witness_fin4_cases p hp with rfl | rfl | rfl <;>
      rcases witness_fin4_cases s hs3 with rfl | rfl | rfl <;>
      (have h0 := hpre _ le_rfl; simp at h0; rw [goodS_succ _ (by decide)]
       simp [goodPrefixList, h0])
  exact ⟨hpre, fun i h1 h2 ↦ by
    rw [run_const_range goodS (fun st ↦ st.rcvdCommit s) p (a := 19 + 4 * p.val + s.val + 1)
      (by omega) (fun k hk1 hk2 ↦ hneq k (by omega) (Or.inr (by omega))), hat]⟩

private theorem goodPrefix_dec0_touch (p : Fin 4) (hp : p ≠ 3) :
    (∀ i ≤ 22 + 4 * p.val, (goodS i p).decided0 = false) ∧
    (∀ i, 22 + 4 * p.val < i → i ≤ 34 → (goodS i p).decided0 = true) := by
  have hneq : ∀ k < 34, k ≠ 22 + 4 * p.val →
      (goodS (k + 1) p).decided0 = (goodS k p).decided0 := by
    intro k hk hne; rw [goodS_succ k hk]
    apply (applyFastEvent_non_rcvd_of_ne 0 (goodS k) _ p (goodPrefix_nt k hk)).2.2.2
    interval_cases k <;>
      simp only [goodPrefixList, List.getElem_cons_zero, List.getElem_cons_succ] <;>
      (intro _ h; cases h) <;> exact hne rfl
  have hpre : ∀ i ≤ 22 + 4 * p.val, (goodS i p).decided0 = false := fun i hi ↦ by
    rw [run_const_range goodS (·.decided0) p (Nat.zero_le i)
      (fun k _ hk ↦ hneq k
        (by rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> omega) (by omega))]
    rfl
  have hat : (goodS (22 + 4 * p.val + 1) p).decided0 = true := by
    rcases witness_fin4_cases p hp with rfl | rfl | rfl <;>
      (rw [goodS_succ _ (by decide)]; simp [goodPrefixList])
  exact ⟨hpre, fun i h1 h2 ↦ by
    rw [run_const_range goodS (·.decided0) p (a := 22 + 4 * p.val + 1) (by omega)
      (fun k hk1 hk2 ↦ hneq k (by omega) (by omega)), hat]⟩

/-- Non-degenerate Fast TetraBFT good-case execution on `Fin 4` with `f = 1`, `F = {3}`, correct
initial leader `0 ∉ F`, non-constant initial values `initVal 0 = true ≠ false = initVal 1`, and
round-robin leader `witnessLeader`, where all three correct processes lock `true`, decide `true` in
view `0` at `t = 3 = 3δ`, and also decide `true` in view `1`. Jointly inhabits `fast_validity`,
`fast_good_case_latency`, Lemmas 1–4, Lemma 5 (async), Lemma 6, `fast_agreement`, and Case 2 of
`fast_liveness`. -/
theorem exists_nontrivial_fast_good_case_exec :
    ∃ (E : FastExecution (fun _ ↦ True) (0 : Fin 4) witnessLeader 1 witnessF (fun p ↦ p == 0))
      (ps : FastPartialSync E),
      3 * 1 + 1 ≤ Fintype.card (Fin 4) ∧
      witnessF.card ≤ 1 ∧
      (∀ p ∉ witnessF, True) ∧
      (∀ p v₀, ∃ v ≥ v₀, witnessLeader v = p) ∧
      ((fun p : Fin 4 ↦ p == 0) 0 ≠ (fun p : Fin 4 ↦ p == 0) 1) ∧
      ((0 : Fin 4) ∉ witnessF) ∧
      ps.gst ≤ E.times 0 ∧
      E.events 0 = .sendFastPropose 0 ∧
      (∀ p ∉ witnessF, ∀ k, E.events k = .timeout p → E.times 0 + 3 * ps.Δ ≤ E.times k) ∧
      (∀ p ∉ witnessF, E.Locked p true) ∧
      (∀ p ∉ witnessF, E.DecidedView0 p true) ∧
      (∀ p ∉ witnessF, E.DecidedHigherView p 1 true) := by
  let initV : Fin 4 → Bool := goodInitV
  have hS_succ := goodS_succ
  have hgood_nt := goodPrefix_nt
  have htetra_init := goodPrefix_tetra_init
  have hst_touch := goodPrefix_st_touch
  have hrfp_touch := goodPrefix_rfp_touch
  have hv0_touch := goodPrefix_v0_touch
  have hrv0_touch := goodPrefix_rv0_touch
  have hlk_touch := goodPrefix_lk_touch
  have hrcm_touch := goodPrefix_rcm_touch
  have hdec0_touch := goodPrefix_dec0_touch
  -- Assemble the good-case `FastExecution` & `FastPartialSync`!
  have hglen : goodPrefixList.length = 34 := rfl
  obtain ⟨E, ps, hSt, hEv, hTm, hgst, hδ, hΔ, _⟩ :=
    mkFastExecution_of_prefix (initL := 0) (initV := initV) (locked := true)
      (pref := goodPrefixList)
      (fun i j hij hj ↦ by
        rw [goodPrefixList_snd i (lt_of_le_of_lt hij hj), goodPrefixList_snd j hj]
        split_ifs <;> omega)
      (fun i hi ↦ by rw [goodPrefixList_snd i hi]; split_ifs <;> omega)
      (fun i hi ↦ hgood_nt i hi)
      (fun i hi ↦ by
        rw [hglen] at hi
        change FastStep (fun _ ↦ True) 0 witnessLeader 1 witnessF (goodS i) (goodPrefixList[i]'hi).1
          (goodS (i + 1))
        rw [hS_succ i hi]
        interval_cases i
        all_goals
          simp only [goodPrefixList, List.getElem_cons_zero, List.getElem_cons_succ,
            FastStep_sendFastPropose, FastStep_deliverView0, FastStep_vote0,
            FastStep_lockCommit, FastStep_decideView0, FastStep_timeout, witness_notMem_F_iff]
        all_goals
          first
          | exact ⟨by decide, rfl⟩
          | exact ⟨by decide, ⟨rfl, rfl, rfl⟩, rfl⟩
          | exact ⟨by decide, (hst_touch _ (by decide)).1 _ (by decide), rfl⟩
          | exact ⟨by decide, ⟨(hst_touch _ (by decide)).1 _ (by decide),
              (hv0_touch _ (by decide)).1 _ (by decide), trivial,
              (hrfp_touch _ (by decide)).2 _ (by decide) (by decide)⟩, rfl⟩
          | exact ⟨by decide, ⟨(hst_touch _ (by decide)).1 _ (by decide),
              ((hlk_touch _ (by decide)).1 _ (by decide)).1, witnessC, witness_C_card,
              fun s hs ↦ by
                have hs3 := (witness_mem_C_iff s).mp hs
                rcases witness_fin4_cases s hs3 with rfl | rfl | rfl <;>
                  exact ((hrv0_touch _ (by decide) _).2 hs3).2 _ (by decide) (by decide)⟩, rfl⟩
          | exact ⟨by decide, ⟨(hdec0_touch _ (by decide)).1 _ (by decide), witnessC,
              witness_C_card, fun s hs ↦ by
                have hs3 := (witness_mem_C_iff s).mp hs
                rcases witness_fin4_cases s hs3 with rfl | rfl | rfl <;>
                  exact ((hrcm_touch _ (by decide) _).2 hs3).2 _ (by decide) (by decide)⟩, rfl⟩)
      (fun i hi env hev _ ↦ by
        rw [hglen] at hi
        interval_cases i <;>
          simp only [goodPrefixList, List.getElem_cons_zero, List.getElem_cons_succ,
            FastEvent.deliverView0.injEq] at hev <;>
          try (cases hev; done)
        all_goals
          subst hev
          first
          | exact ⟨0, by decide, ⟨rfl, rfl⟩⟩
          | exact ⟨2, by decide, ⟨rfl, rfl⟩⟩
          | exact ⟨4, by decide, ⟨rfl, rfl⟩⟩
          | exact ⟨6, by decide, ⟨rfl, rfl⟩⟩
          | exact ⟨10, by decide, ⟨rfl, rfl⟩⟩
          | exact ⟨14, by decide, ⟨rfl, rfl⟩⟩
          | exact ⟨18, by decide, ⟨rfl, rfl⟩⟩)
      (fun i hi env hs3 hd3 hsent ↦ by
        rw [hglen] at hi
        interval_cases i <;>
          (simp only [goodPrefixList, List.getElem_cons_zero, List.getElem_cons_succ,
            FastSentView0At_sendFastPropose, FastSentView0At_vote0, FastSentView0At_lockCommit,
            FastSentView0At_deliverView0, FastSentView0At_decideView0,
            FastSentView0At_timeout] at hsent; try (cases hsent; done))
        · rcases hsent with ⟨hsrc, hbod⟩
          cases env with
          | mk src dst body =>
            dsimp only at hsrc hbod hs3 hd3; subst hsrc; subst hbod
            rcases witness_fin4_cases dst hd3 with rfl | rfl | rfl
            · exact ⟨1, by decide, by decide, rfl, by simp [goodPrefixList]⟩
            · exact ⟨3, by decide, by decide, rfl, by simp [goodPrefixList]⟩
            · exact ⟨5, by decide, by decide, rfl, by simp [goodPrefixList]⟩
        · rcases hsent with ⟨hsrc, hbod⟩
          cases env with
          | mk src dst body =>
            dsimp only at hsrc hbod hs3 hd3; subst hsrc; subst hbod
            rcases witness_fin4_cases dst hd3 with rfl | rfl | rfl
            · exact ⟨7, by decide, by decide, rfl, by simp [goodPrefixList]⟩
            · exact ⟨11, by decide, by decide, rfl, by simp [goodPrefixList]⟩
            · exact ⟨15, by decide, by decide, rfl, by simp [goodPrefixList]⟩
        · rcases hsent with ⟨hsrc, hbod⟩
          cases env with
          | mk src dst body =>
            dsimp only at hsrc hbod hs3 hd3; subst hsrc; subst hbod
            rcases witness_fin4_cases dst hd3 with rfl | rfl | rfl
            · exact ⟨8, by decide, by decide, rfl, by simp [goodPrefixList]⟩
            · exact ⟨12, by decide, by decide, rfl, by simp [goodPrefixList]⟩
            · exact ⟨16, by decide, by decide, rfl, by simp [goodPrefixList]⟩
        · rcases hsent with ⟨hsrc, hbod⟩
          cases env with
          | mk src dst body =>
            dsimp only at hsrc hbod hs3 hd3; subst hsrc; subst hbod
            rcases witness_fin4_cases dst hd3 with rfl | rfl | rfl
            · exact ⟨9, by decide, by decide, rfl, by simp [goodPrefixList]⟩
            · exact ⟨13, by decide, by decide, rfl, by simp [goodPrefixList]⟩
            · exact ⟨17, by decide, by decide, rfl, by simp [goodPrefixList]⟩
        · rcases hsent with ⟨hsrc, hbod⟩
          cases env with
          | mk src dst body =>
            dsimp only at hsrc hbod hs3 hd3; subst hsrc; subst hbod
            rcases witness_fin4_cases dst hd3 with rfl | rfl | rfl
            · exact ⟨19, by decide, by decide, rfl, by simp [goodPrefixList]⟩
            · exact ⟨23, by decide, by decide, rfl, by simp [goodPrefixList]⟩
            · exact ⟨27, by decide, by decide, rfl, by simp [goodPrefixList]⟩
        · rcases hsent with ⟨hsrc, hbod⟩
          cases env with
          | mk src dst body =>
            dsimp only at hsrc hbod hs3 hd3; subst hsrc; subst hbod
            rcases witness_fin4_cases dst hd3 with rfl | rfl | rfl
            · exact ⟨20, by decide, by decide, rfl, by simp [goodPrefixList]⟩
            · exact ⟨24, by decide, by decide, rfl, by simp [goodPrefixList]⟩
            · exact ⟨28, by decide, by decide, rfl, by simp [goodPrefixList]⟩
        · rcases hsent with ⟨hsrc, hbod⟩
          cases env with
          | mk src dst body =>
            dsimp only at hsrc hbod hs3 hd3; subst hsrc; subst hbod
            rcases witness_fin4_cases dst hd3 with rfl | rfl | rfl
            · exact ⟨21, by decide, by decide, rfl, by simp [goodPrefixList]⟩
            · exact ⟨25, by decide, by decide, rfl, by simp [goodPrefixList]⟩
            · exact ⟨29, by decide, by decide, rfl, by simp [goodPrefixList]⟩)
      (fun p hp ↦ by
        rcases witness_fin4_cases p hp with rfl | rfl | rfl
        · exact ⟨31, by decide, rfl⟩
        · exact ⟨32, by decide, rfl⟩
        · exact ⟨33, by decide, rfl⟩)
      (fun i hi p hp ↦ by
        rw [hglen] at hi
        have hpv : p.val < 3 := by rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> decide
        change (∀ x, FastVote0Pre (fun _ ↦ True) (goodS (i + 1) p) x → _) ∧
          (∀ x, FastLockCommitPre 1 (goodS (i + 1) p) x → _) ∧
          (∀ x, FastDecideView0Pre 1 (goodS (i + 1) p) x → _) ∧
          ¬ FastUnlockPre 1 (goodS (i + 1) p) ∧ (goodS (i + 1) p).tetra.view = 0
        refine ⟨?_, ?_, ?_, ?_, (htetra_init (i + 1) (by omega) p).1⟩
        · intro x hpre
          by_cases h1 : i + 1 ≤ 1 + 2 * p.val
          · have hfp := hpre.2.2.2; rw [(hrfp_touch p hp).1 (i + 1) h1] at hfp; cases hfp
          · by_cases h2 : i = 1 + 2 * p.val
            · have hx : x = true := by
                have hfp := hpre.2.2.2
                rw [(hrfp_touch p hp).2 (i + 1) (by omega) (by omega), Option.some.injEq] at hfp
                exact hfp.symm
              subst hx
              refine ⟨i + 1, Nat.lt_succ_self i, by omega, ?_, Or.inl ?_⟩
              · subst h2; rcases witness_fin4_cases p hp with rfl | rfl | rfl <;>
                  simp [goodPrefixList]
              · subst h2; rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> rfl
            · have hv := (hv0_touch p hp).2 (i + 1) (by omega) (by omega)
              have hf := hpre.2.1; rw [hv] at hf; exact Bool.noConfusion hf
        · intro x hpre
          by_cases h1 : i + 1 ≤ 9 + 4 * p.val
          · rcases hpre.2.2 with ⟨Q, hQ, hQv⟩
            have h3 : (3 : Fin 4) ∉ Q := fun h3 ↦ by
              have := hQv 3 h3
              rw [(hrv0_touch p hp 3).1 rfl (i + 1) (by omega)] at this; cases this
            have h2 := hQv 2 (witness_quorum_has_two hQ h3)
            rw [((hrv0_touch p hp 2).2 (by decide)).1 (i + 1) (by omega)] at h2; cases h2
          · by_cases h2 : i = 9 + 4 * p.val
            · rcases hpre.2.2 with ⟨Q, hQ, hQv⟩
              have h3 : (3 : Fin 4) ∉ Q := fun h3 ↦ by
                have := hQv 3 h3
                rw [(hrv0_touch p hp 3).1 rfl (i + 1) (by omega)] at this; cases this
              have h2q := hQv 2 (witness_quorum_has_two hQ h3)
              rw [((hrv0_touch p hp 2).2 (by decide)).2 (i + 1) (by omega) (by omega),
                Option.some.injEq] at h2q
              subst h2q
              refine ⟨i + 1, Nat.lt_succ_self i, by omega, ?_, Or.inl ?_⟩
              · subst h2; rcases witness_fin4_cases p hp with rfl | rfl | rfl <;>
                  simp [goodPrefixList]
              · subst h2; rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> rfl
            · have hc := ((hlk_touch p hp).2 (i + 1) (by omega) (by omega)).1
              have hf := hpre.2.1; rw [hc] at hf; exact Bool.noConfusion hf
        · intro x hpre
          by_cases h1 : i + 1 ≤ 21 + 4 * p.val
          · rcases hpre.2 with ⟨Q, hQ, hQc⟩
            have h3 : (3 : Fin 4) ∉ Q := fun h3 ↦ by
              have := hQc 3 h3
              rw [(hrcm_touch p hp 3).1 rfl (i + 1) (by omega)] at this; cases this
            have h2 := hQc 2 (witness_quorum_has_two hQ h3)
            rw [((hrcm_touch p hp 2).2 (by decide)).1 (i + 1) (by omega)] at h2; cases h2
          · by_cases h2 : i = 21 + 4 * p.val
            · rcases hpre.2 with ⟨Q, hQ, hQc⟩
              have h3 : (3 : Fin 4) ∉ Q := fun h3 ↦ by
                have := hQc 3 h3
                rw [(hrcm_touch p hp 3).1 rfl (i + 1) (by omega)] at this; cases this
              have h2q := hQc 2 (witness_quorum_has_two hQ h3)
              rw [((hrcm_touch p hp 2).2 (by decide)).2 (i + 1) (by omega) (by omega),
                Option.some.injEq] at h2q
              subst h2q
              refine ⟨i + 1, Nat.lt_succ_self i, by omega, ?_, ?_⟩
              · subst h2; rcases witness_fin4_cases p hp with rfl | rfl | rfl <;>
                  simp [goodPrefixList]
              · subst h2; rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> rfl
            · have hd := (hdec0_touch p hp).2 (i + 1) (by omega) (by omega)
              have hf := hpre.1; rw [hd] at hf; exact Bool.noConfusion hf
        · rintro ⟨_, l, _, S', hS', hmem⟩
          obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < S'.card)
          rcases hmem q hq with ⟨e, he, _⟩
          rw [(htetra_init (i + 1) (by omega) p).2.2.2.2.2.2.2.2] at he
          rcases he with h | h <;> cases h)
      (show ViewStartInv true 1 (goodS 34) from
       ⟨fun p hp ↦ (hst_touch p hp).2 34
         (by rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> omega) le_rfl,
        fun p hp ↦ ((hlk_touch p hp).2 34
         (by rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> omega) le_rfl).2.1,
        fun p hp ↦ ((hlk_touch p hp).2 34
         (by rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> omega) le_rfl).2.2,
        fun p hp ↦ Or.inl ⟨rfl, (hdec0_touch p hp).2 34
         (by rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> omega) le_rfl⟩,
        fun p hp ↦ (htetra_init 34 le_rfl p).1,
        fun h _ ↦ by omega,
        fun p _ ↦ (htetra_init 34 le_rfl p).2.1,
        fun p _ ↦ (htetra_init 34 le_rfl p).2.2.1,
        fun p _ ↦ (htetra_init 34 le_rfl p).2.2.2.1,
        fun p _ ↦ (htetra_init 34 le_rfl p).2.2.2.2.1,
        fun p _ ↦ (htetra_init 34 le_rfl p).2.2.2.2.2.1,
        fun p _ ↦ (htetra_init 34 le_rfl p).2.2.2.2.2.2.1,
        fun p _ ↦ (htetra_init 34 le_rfl p).2.2.2.2.2.2.2.1 3,
        (fun p _ q ↦ by
          have hq := (htetra_init 34 le_rfl p).2.2.2.2.2.2.2.1 q
          exact ⟨(fun _ h ↦ by rw [hq.1] at h; cases h),
            (fun _ h ↦ by rw [hq.2.1] at h; cases h),
            (fun _ h ↦ by rw [hq.2.2.1] at h; cases h),
            (fun _ h ↦ by rw [hq.2.2.2.1] at h; cases h),
            (fun _ h ↦ by rw [hq.2.2.2.2.1] at h; cases h),
            (fun _ h ↦ by rw [hq.2.2.2.2.2.1] at h; cases h),
            (fun _ h ↦ by rw [hq.2.2.2.2.2.2] at h; cases h)⟩),
        fun h _ ↦ by omega,
        (fun p _ q e he ↦ by
          rw [(htetra_init 34 le_rfl p).2.2.2.2.2.2.2.2] at he
          rcases he with h | h <;> cases h)⟩)
  refine ⟨E, ps, witness_resilience, witness_F_card, fun _ _ ↦ trivial, witnessLeader_rr, by decide,
    by decide, by rw [hgst, hTm]; dsimp only; rw [mkTimeNat_of_lt _ (by decide)]
                  norm_num [goodPrefixList],
    by rw [hEv]; rfl, ?_, ?_, ?_, ?_⟩
  · intro p _ k hk
    rw [hEv] at hk
    by_cases hk34 : k < goodPrefixList.length
    · rw [mkEvent_of_lt goodPrefixList hk34] at hk
      rw [hglen] at hk34; interval_cases k <;> simp [goodPrefixList] at hk
      all_goals
        rw [hTm, hΔ]; dsimp only
        rw [mkTimeNat_of_lt _ (by decide), mkTimeNat_of_lt _ (by decide)]
        norm_num [goodPrefixList]
    · rw [mkEvent_of_ge goodPrefixList hk34] at hk
      obtain ⟨te, hte⟩ := viewEvent_is_tetra _ _; rw [hte] at hk; cases hk
  · intro p hp
    rcases witness_fin4_cases p ((witness_notMem_F_iff p).mp hp) with rfl | rfl | rfl
    · exact ⟨10, by rw [hEv]; rfl⟩
    · exact ⟨14, by rw [hEv]; rfl⟩
    · exact ⟨18, by rw [hEv]; rfl⟩
  · intro p hp
    rcases witness_fin4_cases p ((witness_notMem_F_iff p).mp hp) with rfl | rfl | rfl
    · exact ⟨22, by rw [hEv]; rfl⟩
    · exact ⟨26, by rw [hEv]; rfl⟩
    · exact ⟨30, by rw [hEv]; rfl⟩
  · intro p hp
    exact decided_view1_of_mkEvent hEv hgood_nt hp

/-! ### Witness 3: Original TetraBFT partially synchronous execution (via Lemma 5) -/

/-- Non-degenerate original TetraBFT partially synchronous execution on `Fin 4` with `f = 1`,
`F = {3}`, non-constant initial values, and round-robin leader `witnessLeader`, obtained directly
from `exists_nontrivial_fast_unlocked_exec` via Lemma 5 (`equiv_tetra_partial_sync`). Jointly
inhabits `tetra_validity`, `tetra_agreement`, and `tetra_liveness`. -/
theorem exists_nontrivial_tetra_exec :
    ∃ (initVal' : Fin 4 → Bool)
      (E : TetraExecution (fun _ ↦ True) witnessLeader 1 witnessF initVal')
      (ps : TetraPartialSync E),
      3 * 1 + 1 ≤ Fintype.card (Fin 4) ∧
      witnessF.card ≤ 1 ∧
      (∀ p ∉ witnessF, True) ∧
      (∀ p v₀, ∃ v ≥ v₀, witnessLeader v = p) ∧
      0 < ps.δ ∧
      (∀ p ∉ witnessF, E.DecidedInView p 1 true) := by
  obtain ⟨E_F, ps_F, hres, hF, hval, hrr, _, _, hunl, hdec⟩ :=
    exists_nontrivial_fast_unlocked_exec
  obtain ⟨initVal', _, E_T, hdec_iff, ⟨ps_T⟩⟩ :=
    equiv_tetra_partial_sync E_F ps_F hres hF hval (fun p hp ↦ ⟨0, fun k _ ↦ hunl k p hp⟩)
  exact ⟨initVal', E_T, ps_T, hres, hF, hval, hrr, ps_T.delta_pos,
    fun p hp ↦ (hdec_iff p 1 true).mp (hdec p hp)⟩

end Papers.arxiv_2606_03754

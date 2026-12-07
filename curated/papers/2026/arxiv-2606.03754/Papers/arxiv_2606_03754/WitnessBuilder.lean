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

public import Papers.arxiv_2606_03754.WitnessCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Generic Prefix + Periodic-View Execution Builder (`mkFastExecution_of_prefix`)

This module combines any verified view-0 event prefix ending in `ViewStartInv locked 1` with the
periodic 70-step TetraBFT view schedule (`viewEvent`, `viewTimeNat`) proved in `WitnessCore` to
assemble a full `FastExecution` and `FastPartialSync` witness (`gst = 0`, `δ = 1`, `Δ = 2`,
`syncView = 1`).
-/

public section

namespace Papers.arxiv_2606_03754

open Cslib.Distributed.AsyncByzantine (Envelope)


/-! ### Generic prefix + periodic-view execution builder -/

/-- Event schedule concatenating a finite view-0 prefix with periodic `viewEvent` blocks. -/
@[expose] def mkEvent (pref : List (FastEvent (Fin 4) Bool × ℕ)) (k : ℕ) :
    FastEvent (Fin 4) Bool :=
  if h : k < pref.length then (pref[k]).1
  else viewEvent ((k - pref.length) / viewLen + 1) ((k - pref.length) % viewLen)

/-- Discrete timestamp schedule concatenating a view-0 prefix with `viewTimeNat` blocks. -/
@[expose] def mkTimeNat (pref : List (FastEvent (Fin 4) Bool × ℕ)) (k : ℕ) : ℕ :=
  if h : k < pref.length then (pref[k]).2
  else viewTimeNat ((k - pref.length) / viewLen + 1) ((k - pref.length) % viewLen)

/-- State trace obtained by iterating `applyFastEvent` along `mkEvent pref`. -/
@[expose] def mkStates (initL : Fin 4) (initV : Fin 4 → Bool)
    (pref : List (FastEvent (Fin 4) Bool × ℕ)) : ℕ → Fin 4 → FastProcState (Fin 4) Bool
  | 0 => fun p ↦ FastProcState.init (initV p)
  | k + 1 => applyFastEvent initL (mkStates initL initV pref k) (mkEvent pref k)

theorem mkEvent_of_lt (pref : List (FastEvent (Fin 4) Bool × ℕ)) {k : ℕ} (hk : k < pref.length) :
    mkEvent pref k = (pref[k]'hk).1 := by
  simp only [mkEvent, hk, ↓reduceDIte]

theorem mkEvent_of_ge (pref : List (FastEvent (Fin 4) Bool × ℕ)) {k : ℕ}
    (hk : ¬ k < pref.length) :
    mkEvent pref k = viewEvent ((k - pref.length) / viewLen + 1) ((k - pref.length) % viewLen) := by
  simp only [mkEvent, hk, ↓reduceDIte]

theorem mkTimeNat_of_lt (pref : List (FastEvent (Fin 4) Bool × ℕ)) {k : ℕ} (hk : k < pref.length) :
    mkTimeNat pref k = (pref[k]'hk).2 := by
  simp only [mkTimeNat, hk, ↓reduceDIte]

theorem mkTimeNat_of_ge (pref : List (FastEvent (Fin 4) Bool × ℕ)) {k : ℕ}
    (hk : ¬ k < pref.length) :
    mkTimeNat pref k =
      viewTimeNat ((k - pref.length) / viewLen + 1) ((k - pref.length) % viewLen) := by
  simp only [mkTimeNat, hk, ↓reduceDIte]

@[simp] theorem mkStates_zero (initL : Fin 4) (initV : Fin 4 → Bool)
    (pref : List (FastEvent (Fin 4) Bool × ℕ)) :
    mkStates initL initV pref 0 = fun p ↦ FastProcState.init (initV p) := rfl

@[simp] theorem mkStates_succ (initL : Fin 4) (initV : Fin 4 → Bool)
    (pref : List (FastEvent (Fin 4) Bool × ℕ)) (k : ℕ) :
    mkStates initL initV pref (k + 1) =
      applyFastEvent initL (mkStates initL initV pref k) (mkEvent pref k) := rfl

/-- Every event emitted by `viewEvent` is a TetraBFT event. -/
theorem viewEvent_is_tetra (v r : ℕ) : ∃ te, viewEvent v r = .tetra te := by
  rcases viewEvent_cases v r with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
    ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
    ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;>
    exact ⟨_, h⟩

/-- A `viewEvent` equals `newView p v'` iff `r < 3`, `p = fin3 r`, and `v' = v`. -/
theorem viewEvent_newView_eq {v r : ℕ} {p : Fin 4} {v' : ℕ}
    (hev : viewEvent v r = .tetra (.newView p v')) : r < 3 ∧ p = fin3 r ∧ v' = v := by
  rcases viewEvent_cases v r with ⟨h3, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
    ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
    ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
  · rw [h] at hev; cases hev; exact ⟨h3, rfl, rfl⟩
  all_goals rw [h] at hev; cases hev

private theorem mkEvent_at {pref : List (FastEvent (Fin 4) Bool × ℕ)} (m r : ℕ) (hr : r < viewLen) :
    mkEvent pref (pref.length + viewLen * m + r) = viewEvent (m + 1) r := by
  have hk : ¬ pref.length + viewLen * m + r < pref.length := by omega
  simp only [mkEvent, hk, ↓reduceDIte]
  have hsub : pref.length + viewLen * m + r - pref.length = viewLen * m + r := by omega
  rw [hsub, Nat.mul_add_div (by decide : 0 < viewLen), Nat.div_eq_of_lt hr, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private theorem mkTimeNat_at {pref : List (FastEvent (Fin 4) Bool × ℕ)} (m r : ℕ)
    (hr : r < viewLen) :
    mkTimeNat pref (pref.length + viewLen * m + r) = viewTimeNat (m + 1) r := by
  have hk : ¬ pref.length + viewLen * m + r < pref.length := by omega
  simp only [mkTimeNat, hk, ↓reduceDIte]
  have hsub : pref.length + viewLen * m + r - pref.length = viewLen * m + r := by omega
  rw [hsub, Nat.mul_add_div (by decide : 0 < viewLen), Nat.div_eq_of_lt hr, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private theorem mkStates_run_eq {initL : Fin 4} {initV : Fin 4 → Bool}
    {pref : List (FastEvent (Fin 4) Bool × ℕ)} (m r : ℕ) (hr : r ≤ viewLen) :
    mkStates initL initV pref (pref.length + viewLen * m + r) =
      Nat.rec (mkStates initL initV pref (pref.length + viewLen * m))
        (fun j st ↦ applyFastEvent initL st (viewEvent (m + 1) j)) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show pref.length + viewLen * m + (r + 1) = (pref.length + viewLen * m + r) + 1 by omega]
    change applyFastEvent initL (mkStates initL initV pref (pref.length + viewLen * m + r))
      (mkEvent pref (pref.length + viewLen * m + r)) = _
    have hk : ¬ pref.length + viewLen * m + r < pref.length := by omega
    have hev : mkEvent pref (pref.length + viewLen * m + r) = viewEvent (m + 1) r := by
      simp only [mkEvent, hk, ↓reduceDIte]
      have hsub : pref.length + viewLen * m + r - pref.length = viewLen * m + r := by omega
      rw [hsub, Nat.mul_add_div (by decide : 0 < viewLen), Nat.div_eq_of_lt (by omega),
        Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hev, ih (Nat.le_of_succ_le hr)]

private theorem mkStates_view_inv {initL : Fin 4} {initV : Fin 4 → Bool} {locked : Bool}
    {pref : List (FastEvent (Fin 4) Bool × ℕ)}
    (hpref_end : ViewStartInv locked 1 (mkStates initL initV pref pref.length)) (m : ℕ) :
    ViewStartInv locked (m + 1) (mkStates initL initV pref (pref.length + viewLen * m)) := by
  induction m with
  | zero => simpa using hpref_end
  | succ m ih =>
    have hspec := viewBlock_spec (initL := initL) (Nat.succ_pos m) ih
    rw [show pref.length + viewLen * (m + 1) = pref.length + viewLen * m + viewLen by
      rw [Nat.mul_succ, Nat.add_assoc], mkStates_run_eq m viewLen le_rfl]
    exact hspec.1

private theorem mkStates_view_at {initL : Fin 4} {initV : Fin 4 → Bool} {locked : Bool}
    {pref : List (FastEvent (Fin 4) Bool × ℕ)}
    (hpref_end : ViewStartInv locked 1 (mkStates initL initV pref pref.length))
    (m r : ℕ) (hr1 : 3 ≤ r) (hr2 : r ≤ viewLen) (p : Fin 4) (hp : p ≠ 3) :
    (mkStates initL initV pref (pref.length + viewLen * m + r) p).tetra.view = m + 1 := by
  rw [mkStates_run_eq m r hr2]
  exact (viewBlock_spec (initL := initL) (Nat.succ_pos m)
    (mkStates_view_inv hpref_end m)).2.1 r hr1 hr2 p hp

private theorem mkStates_base_add_lt_three {initL : Fin 4} {initV : Fin 4 → Bool}
    {pref : List (FastEvent (Fin 4) Bool × ℕ)} (m r : ℕ) (hr : r < 3) :
    mkStates initL initV pref (pref.length + viewLen * m + r) (fin3 r) =
      mkStates initL initV pref (pref.length + viewLen * m) (fin3 r) := by
  interval_cases r
  · rfl
  · rw [mkStates_run_eq m 1 (by decide)]
    change applyFastEvent initL _ (viewEvent (m + 1) 0) (fin3 1) = _
    rw [viewEvent_newView_at (by decide)]; simp
  · rw [mkStates_run_eq m 2 (by decide)]
    change applyFastEvent initL (applyFastEvent initL _ (viewEvent (m + 1) 0))
      (viewEvent (m + 1) 1) (fin3 2) = _
    rw [viewEvent_newView_at (by decide), viewEvent_newView_at (by decide)]; simp

/-- Generic builder assembling a `FastExecution` from any verified view-0 prefix whose end state
satisfies `ViewStartInv locked 1`. -/
private def mkFastExec_of_prefix {initL : Fin 4} {initV : Fin 4 → Bool}
    {locked : Bool} {pref : List (FastEvent (Fin 4) Bool × ℕ)}
    (hpref_time_mono : ∀ i j (hij : i ≤ j) (hj : j < pref.length),
      (pref[i]'(lt_of_le_of_lt hij hj)).2 ≤ (pref[j]'hj).2)
    (hpref_time_le : ∀ i (hi : i < pref.length), (pref[i]'hi).2 ≤ 6)
    (hpref_no_tetra : ∀ i (hi : i < pref.length),
      match (pref[i]'hi).1 with | .tetra _ => False | _ => True)
    (hpref_step : ∀ i (hi : i < pref.length),
      FastStep (fun _ ↦ True) initL witnessLeader 1 witnessF
        (mkStates initL initV pref i) (pref[i]'hi).1 (mkStates initL initV pref (i + 1)))
    (hpref_auth0 : ∀ i (hi : i < pref.length) env, (pref[i]'hi).1 = .deliverView0 env →
      env.src ≠ 3 →
      ∃ j, ∃ hj : j < i,
        FastSentView0At (mkStates initL initV pref j) (pref[j]'(lt_trans hj hi)).1 env)
    (hpref_prompt : ∀ i (hi : i < pref.length) (p : Fin 4), p ≠ 3 →
      (∀ x, FastVote0Pre (fun _ ↦ True) (mkStates initL initV pref (i + 1) p) x →
        ∃ j > i, ∃ hj : j < pref.length, (pref[j]'hj).2 = (pref[i]'hi).2 ∧
          ((pref[j]'hj).1 = .vote0 p x ∨ (mkStates initL initV pref j p).startedTetra = true)) ∧
      (∀ x, FastLockCommitPre 1 (mkStates initL initV pref (i + 1) p) x →
        ∃ j > i, ∃ hj : j < pref.length, (pref[j]'hj).2 = (pref[i]'hi).2 ∧
          ((pref[j]'hj).1 = .lockCommit p x ∨
            (mkStates initL initV pref j p).startedTetra = true)) ∧
      (∀ x, FastDecideView0Pre 1 (mkStates initL initV pref (i + 1) p) x →
        ∃ j > i, ∃ hj : j < pref.length, (pref[j]'hj).2 = (pref[i]'hi).2 ∧
          (pref[j]'hj).1 = .decideView0 p x) ∧
      ¬ FastUnlockPre 1 (mkStates initL initV pref (i + 1) p) ∧
      (mkStates initL initV pref (i + 1) p).tetra.view = 0)
    (hpref_end : ViewStartInv locked 1 (mkStates initL initV pref pref.length)) :
    FastExecution (fun _ ↦ True) initL witnessLeader 1 witnessF initV :=
  let hvl : viewLen = 70 := rfl
  let S := mkStates initL initV pref
  let ev := mkEvent pref
  let tm := mkTimeNat pref
  have hev_at : ∀ m r, r < viewLen → ev (pref.length + viewLen * m + r) = viewEvent (m + 1) r :=
    mkEvent_at
  have htm_at : ∀ m r, r < viewLen → tm (pref.length + viewLen * m + r) = viewTimeNat (m + 1) r :=
    mkTimeNat_at
  have hrun_eq : ∀ m r, r ≤ viewLen → S (pref.length + viewLen * m + r) =
      Nat.rec (S (pref.length + viewLen * m))
        (fun j st ↦ applyFastEvent initL st (viewEvent (m + 1) j)) r := mkStates_run_eq
  have hview_inv : ∀ m, ViewStartInv locked (m + 1) (S (pref.length + viewLen * m)) :=
    mkStates_view_inv hpref_end
  have hview_at : ∀ m r, 3 ≤ r → r ≤ viewLen → ∀ p : Fin 4, p ≠ 3 →
      (S (pref.length + viewLen * m + r) p).tetra.view = m + 1 := mkStates_view_at hpref_end
  have htm_mono : Monotone tm := by
    intro a b hab
    by_cases ha : a < pref.length
    · by_cases hb : b < pref.length
      · simp only [tm, mkTimeNat, ha, hb, ↓reduceDIte]; exact hpref_time_mono a b hab hb
      · simp only [tm, mkTimeNat, ha, hb, ↓reduceDIte]
        have h1 := hpref_time_le a ha
        have h2 := viewTimeNat_ge_ten (v := (b - pref.length) / viewLen + 1)
          (r := (b - pref.length) % viewLen) (Nat.succ_pos _)
        omega
    · have hb : ¬ b < pref.length := by omega
      simp only [tm, mkTimeNat, ha, hb, ↓reduceDIte]
      have hdiv : (a - pref.length) / viewLen ≤ (b - pref.length) / viewLen :=
        Nat.div_le_div_right (by omega)
      rcases eq_or_lt_of_le hdiv with heq | hlt
      · rw [heq]
        have hmod : (a - pref.length) % viewLen ≤ (b - pref.length) % viewLen := by
          have ha' := Nat.div_add_mod (a - pref.length) viewLen
          have hb' := Nat.div_add_mod (b - pref.length) viewLen
          rw [heq] at ha'; omega
        exact viewTimeNat_mono_r hmod
      · exact viewTimeNat_le_of_lt (by omega)
  have hdecomp : ∀ k, ¬ k < pref.length →
      let m := (k - pref.length) / viewLen
      let r := (k - pref.length) % viewLen
      r < viewLen ∧ k = pref.length + viewLen * m + r ∧ ev k = viewEvent (m + 1) r ∧
        tm k = viewTimeNat (m + 1) r := by
    intro k hk
    have hr : (k - pref.length) % viewLen < viewLen := Nat.mod_lt _ (by decide)
    have hdiv := Nat.div_add_mod (k - pref.length) viewLen
    exact ⟨hr, by omega, by simp only [ev, mkEvent, hk, ↓reduceDIte],
      by simp only [tm, mkTimeNat, hk, ↓reduceDIte]⟩
  { states := S
    events := ev
    times := fun k ↦ (tm k : ℝ)
    init_eq := fun _ _ ↦ rfl
    times_mono := fun _ _ hab ↦ Nat.cast_le.mpr (htm_mono hab)
    step_valid := fun k ↦ by
      by_cases hk : k < pref.length
      · simp only [ev, mkEvent, hk, ↓reduceDIte]; exact hpref_step k hk
      · obtain ⟨hr, hk_eq, hev_eq, _⟩ := hdecomp k hk
        set m := (k - pref.length) / viewLen; set r := (k - pref.length) % viewLen
        have hsp := (viewBlock_spec (initL := initL) (Nat.succ_pos m) (hview_inv m)).2.2.1 r hr
        rw [hev_eq, hk_eq, hrun_eq m r (le_of_lt hr),
          show pref.length + viewLen * m + r + 1 = pref.length + viewLen * m + (r + 1) by omega,
          hrun_eq m (r + 1) (by omega)]
        exact hsp
    auth_view0 := fun k env hev hsrc ↦ by
      by_cases hk : k < pref.length
      · simp only [ev, mkEvent, hk, ↓reduceDIte] at hev
        obtain ⟨j, hj, hs⟩ := hpref_auth0 k hk env hev ((witness_notMem_F_iff _).mp hsrc)
        refine ⟨j, hj, ?_⟩
        simp only [ev, mkEvent, show j < pref.length by omega, ↓reduceDIte]; exact hs
      · obtain ⟨_, _, hev_eq, _⟩ := hdecomp k hk
        obtain ⟨te, hte⟩ := viewEvent_is_tetra ((k - pref.length) / viewLen + 1)
          ((k - pref.length) % viewLen)
        rw [hev_eq, hte] at hev; cases hev
    auth_tetra := fun k env hev _ ↦ by
      by_cases hk : k < pref.length
      · simp only [ev, mkEvent, hk, ↓reduceDIte] at hev
        have hnt := hpref_no_tetra k hk; rw [hev] at hnt; exact False.elim hnt
      · obtain ⟨hr, hk_eq, hev_eq, _⟩ := hdecomp k hk
        set m := (k - pref.length) / viewLen; set r := (k - pref.length) % viewLen
        let base := pref.length + viewLen * m
        have hinv := hview_inv m
        rw [hev_eq] at hev
        rcases viewEvent_cases (m + 1) r with ⟨_, h⟩ | ⟨h3, h12, h⟩ | ⟨_, _, h⟩ |
          ⟨h12, h15, hbad, h⟩ | ⟨_, _, h⟩ | ⟨h16, h22, hbad, hev2, h⟩ | ⟨_, _, _, _, h⟩ |
          ⟨h22, h34, hbad, hrem, h⟩ | ⟨_, _, _, _, h⟩ | ⟨h34, h46, hbad, hrem, h⟩ |
          ⟨_, _, _, _, h⟩ | ⟨h46, h58, hbad, hrem, h⟩ | ⟨_, _, _, _, h⟩ |
          ⟨h58, hbad, hrem, h⟩ | ⟨_, _, _, h⟩
        all_goals rw [h] at hev; try (cases hev; done)
        · cases hev
          let i := (r - 3) % 3
          have hi : i < 3 := by omega
          have hs3 := fin3_ne_three i
          refine ⟨base + i, by omega, ?_⟩
          rw [hev_at m i (by omega), viewEvent_newView_at hi]; right; refine ⟨rfl, ?_⟩
          have hsame : S (base + i) (fin3 i) = S base (fin3 i) :=
            mkStates_base_add_lt_three m i hi
          dsimp only
          rw [hsame, hinv.v1_eq (fin3 i) hs3, hinv.prevV1_eq (fin3 i) hs3,
            hinv.v4_eq (fin3 i) hs3]
        · cases hev
          let i := r - 12
          have hi : i < 3 := by omega
          have hs3 := fin3_ne_three i
          refine ⟨base + i, by omega, ?_⟩
          rw [hev_at m i (by omega), viewEvent_newView_at hi]; left
          have hsame : S (base + i) (fin3 i) = S base (fin3 i) :=
            mkStates_base_add_lt_three m i hi
          dsimp only
          rw [hsame, hinv.v2_eq (fin3 i) hs3, hinv.prevV2_eq (fin3 i) hs3,
            hinv.v3_eq (fin3 i) hs3]
        · cases hev
          refine ⟨base + 15, by omega, ?_⟩
          rw [hev_at m 15 (by decide), viewEvent_propose_at hbad]
          have hL3 : witnessLeader (m + 1) ≠ 3 := by
            rw [witnessLeader_eq]; simp [Fin.ext_iff]; omega
          exact ⟨rfl, by rw [hview_at m 15 (by decide) (by decide) _ hL3]⟩
        · cases hev
          set s := fin3 ((r - 22) % 4); have hs3 := fin3_ne_three ((r - 22) % 4)
          have hsv : s.val = (r - 22) % 4 := fin3_val_of_lt (by omega)
          refine ⟨base + (17 + 2 * s.val), by omega, ?_⟩
          rw [hev_at m (17 + 2 * s.val) (by omega), viewEvent_vote1_at hbad hs3]
          exact ⟨rfl, by rw [hview_at m (17 + 2 * s.val) (by omega) (by omega) s hs3]⟩
        · cases hev
          set s := fin3 ((r - 34) % 4); have hs3 := fin3_ne_three ((r - 34) % 4)
          have hsv : s.val = (r - 34) % 4 := fin3_val_of_lt (by omega)
          refine ⟨base + (25 + 4 * s.val), by omega, ?_⟩
          rw [hev_at m (25 + 4 * s.val) (by omega), viewEvent_vote2_at hbad hs3]
          exact ⟨rfl, by rw [hview_at m (25 + 4 * s.val) (by omega) (by omega) s hs3]⟩
        · cases hev
          set s := fin3 ((r - 46) % 4); have hs3 := fin3_ne_three ((r - 46) % 4)
          have hsv : s.val = (r - 46) % 4 := fin3_val_of_lt (by omega)
          refine ⟨base + (37 + 4 * s.val), by omega, ?_⟩
          rw [hev_at m (37 + 4 * s.val) (by omega), viewEvent_vote3_at hbad hs3]
          exact ⟨rfl, by rw [hview_at m (37 + 4 * s.val) (by omega) (by omega) s hs3]⟩
        · cases hev
          set s := fin3 ((r - 58) % 4); have hs3 := fin3_ne_three ((r - 58) % 4)
          have hsv : s.val = (r - 58) % 4 := fin3_val_of_lt (by omega)
          refine ⟨base + (49 + 4 * s.val), by omega, ?_⟩
          rw [hev_at m (49 + 4 * s.val) (by omega), viewEvent_vote4_at hbad hs3]
          exact ⟨rfl, by rw [hview_at m (49 + 4 * s.val) (by omega) (by omega) s hs3]⟩
    prompt_vote0 := fun k p x hp hpre ↦ by
      have hp3 := (witness_notMem_F_iff p).mp hp
      by_cases hk : k < pref.length
      · obtain ⟨j, hj1, hj2, htm, hact⟩ := (hpref_prompt k hk p hp3).1 x hpre
        exact ⟨j, hj1, by simp only [tm, mkTimeNat, hk, hj2, ↓reduceDIte, htm],
          by simp only [ev, mkEvent, hj2, ↓reduceDIte]; exact hact⟩
      · obtain ⟨hr, hk_eq, _, _⟩ := hdecomp k hk
        set m := (k - pref.length) / viewLen; set r := (k - pref.length) % viewLen
        rw [hk_eq, show pref.length + viewLen * m + r + 1 = pref.length + viewLen * m + (r + 1)
          by omega, hrun_eq m (r + 1) (by omega)] at hpre
        exact absurd hpre (((viewBlock_spec (initL := initL) (Nat.succ_pos m)
          (hview_inv m)).2.2.2 r hr p hp3).1 x)
    prompt_lockCommit := fun k p x hp hpre ↦ by
      have hp3 := (witness_notMem_F_iff p).mp hp
      by_cases hk : k < pref.length
      · obtain ⟨j, hj1, hj2, htm, hact⟩ := (hpref_prompt k hk p hp3).2.1 x hpre
        exact ⟨j, hj1, by simp only [tm, mkTimeNat, hk, hj2, ↓reduceDIte, htm],
          by simp only [ev, mkEvent, hj2, ↓reduceDIte]; exact hact⟩
      · obtain ⟨hr, hk_eq, _, _⟩ := hdecomp k hk
        set m := (k - pref.length) / viewLen; set r := (k - pref.length) % viewLen
        rw [hk_eq, show pref.length + viewLen * m + r + 1 = pref.length + viewLen * m + (r + 1)
          by omega, hrun_eq m (r + 1) (by omega)] at hpre
        exact absurd hpre (((viewBlock_spec (initL := initL) (Nat.succ_pos m)
          (hview_inv m)).2.2.2 r hr p hp3).2.1 x)
    prompt_decideView0 := fun k p x hp hpre ↦ by
      have hp3 := (witness_notMem_F_iff p).mp hp
      by_cases hk : k < pref.length
      · obtain ⟨j, hj1, hj2, htm, hact⟩ := (hpref_prompt k hk p hp3).2.2.1 x hpre
        exact ⟨j, hj1, by simp only [tm, mkTimeNat, hk, hj2, ↓reduceDIte, htm],
          by simp only [ev, mkEvent, hj2, ↓reduceDIte]; exact hact⟩
      · obtain ⟨hr, hk_eq, _, _⟩ := hdecomp k hk
        set m := (k - pref.length) / viewLen; set r := (k - pref.length) % viewLen
        rw [hk_eq, show pref.length + viewLen * m + r + 1 = pref.length + viewLen * m + (r + 1)
          by omega, hrun_eq m (r + 1) (by omega)] at hpre
        exact absurd hpre (((viewBlock_spec (initL := initL) (Nat.succ_pos m)
          (hview_inv m)).2.2.2 r hr p hp3).2.2.1 x)
    prompt_unlock := fun k p hp hpre ↦ by
      have hp3 := (witness_notMem_F_iff p).mp hp
      by_cases hk : k < pref.length
      · exact absurd hpre (hpref_prompt k hk p hp3).2.2.2.1
      · obtain ⟨hr, hk_eq, _, _⟩ := hdecomp k hk
        set m := (k - pref.length) / viewLen; set r := (k - pref.length) % viewLen
        rw [hk_eq, show pref.length + viewLen * m + r + 1 = pref.length + viewLen * m + (r + 1)
          by omega, hrun_eq m (r + 1) (by omega)] at hpre
        exact absurd hpre ((viewBlock_spec (initL := initL) (Nat.succ_pos m)
          (hview_inv m)).2.2.2 r hr p hp3).2.2.2.1
    prompt_propose := fun k p x hp hpre ↦ by
      have hp3 := (witness_notMem_F_iff p).mp hp
      by_cases hk : k < pref.length
      · have hv0 : (S (k + 1) p).tetra.view = 0 := (hpref_prompt k hk p hp3).2.2.2.2
        have h1 := hpre.2.2.1; omega
      · obtain ⟨hr, hk_eq, _, htm_eq⟩ := hdecomp k hk
        set m := (k - pref.length) / viewLen; set r := (k - pref.length) % viewLen
        rw [hk_eq, show pref.length + viewLen * m + r + 1 = pref.length + viewLen * m + (r + 1)
          by omega, hrun_eq m (r + 1) (by omega)] at hpre
        obtain ⟨hr14, hpL, hbad⟩ := ((viewBlock_spec (initL := initL) (Nat.succ_pos m)
          (hview_inv m)).2.2.2 r hr p hp3).2.2.2.2.1 x hpre
        refine ⟨k + 1, Nat.lt_succ_self k, ?_, Or.inl ⟨true, ?_⟩⟩
        · rw [hk_eq, show pref.length + viewLen * m + r + 1 = pref.length + viewLen * m + 15
            by omega, htm_at m 15 (by decide), ← hk_eq, htm_eq, hr14]; rfl
        · rw [hk_eq, show pref.length + viewLen * m + r + 1 = pref.length + viewLen * m + 15
            by omega, hev_at m 15 (by decide), viewEvent_propose_at hbad, hpL]
    prompt_vote1 := fun k p x hp hpre ↦ by
      have hp3 := (witness_notMem_F_iff p).mp hp
      by_cases hk : k < pref.length
      · have hv0 : (S (k + 1) p).tetra.view = 0 := (hpref_prompt k hk p hp3).2.2.2.2
        have h1 := hpre.2.2.1; omega
      · obtain ⟨hr, hk_eq, _, htm_eq⟩ := hdecomp k hk
        set m := (k - pref.length) / viewLen; set r := (k - pref.length) % viewLen
        rw [hk_eq, show pref.length + viewLen * m + r + 1 = pref.length + viewLen * m + (r + 1)
          by omega, hrun_eq m (r + 1) (by omega)] at hpre
        obtain ⟨hbad, hr_eq⟩ := ((viewBlock_spec (initL := initL) (Nat.succ_pos m)
          (hview_inv m)).2.2.2 r hr p hp3).2.2.2.2.2.1 x hpre
        have hpv : p.val < 3 := by
          rcases witness_fin4_cases p hp3 with rfl | rfl | rfl <;> decide
        refine ⟨k + 1, Nat.lt_succ_self k, ?_, Or.inl ⟨true, ?_⟩⟩
        · rw [hk_eq, show pref.length + viewLen * m + r + 1 =
            pref.length + viewLen * m + (17 + 2 * p.val) by omega,
            htm_at m (17 + 2 * p.val) (by omega), ← hk_eq, htm_eq, hr_eq]
          rcases witness_fin4_cases p hp3 with rfl | rfl | rfl <;> rfl
        · rw [hk_eq, show pref.length + viewLen * m + r + 1 =
            pref.length + viewLen * m + (17 + 2 * p.val) by omega,
            hev_at m (17 + 2 * p.val) (by omega)]
          exact viewEvent_vote1_at hbad hp3
    prompt_vote2 := fun k p x hp _ hpre ↦ by
      have hp3 := (witness_notMem_F_iff p).mp hp
      by_cases hk : k < pref.length
      · have hv0 : (S (k + 1) p).tetra.view = 0 := (hpref_prompt k hk p hp3).2.2.2.2
        have h1 := hpre.1; omega
      · obtain ⟨hr, hk_eq, _, htm_eq⟩ := hdecomp k hk
        set m := (k - pref.length) / viewLen; set r := (k - pref.length) % viewLen
        rw [hk_eq, show pref.length + viewLen * m + r + 1 = pref.length + viewLen * m + (r + 1)
          by omega, hrun_eq m (r + 1) (by omega)] at hpre
        obtain ⟨hbad, hr_eq, rfl⟩ := ((viewBlock_spec (initL := initL) (Nat.succ_pos m)
          (hview_inv m)).2.2.2 r hr p hp3).2.2.2.2.2.2.1 x hpre
        have hpv : p.val < 3 := by
          rcases witness_fin4_cases p hp3 with rfl | rfl | rfl <;> decide
        refine ⟨k + 1, Nat.lt_succ_self k, ?_, Or.inl ?_⟩
        · rw [hk_eq, show pref.length + viewLen * m + r + 1 =
            pref.length + viewLen * m + (25 + 4 * p.val) by omega,
            htm_at m (25 + 4 * p.val) (by omega), ← hk_eq, htm_eq, hr_eq]
          rcases witness_fin4_cases p hp3 with rfl | rfl | rfl <;> rfl
        · rw [hk_eq, show pref.length + viewLen * m + r + 1 =
            pref.length + viewLen * m + (25 + 4 * p.val) by omega,
            hev_at m (25 + 4 * p.val) (by omega)]
          exact viewEvent_vote2_at hbad hp3
    prompt_vote3 := fun k p x hp _ hpre ↦ by
      have hp3 := (witness_notMem_F_iff p).mp hp
      by_cases hk : k < pref.length
      · have hv0 : (S (k + 1) p).tetra.view = 0 := (hpref_prompt k hk p hp3).2.2.2.2
        have h1 := hpre.1; omega
      · obtain ⟨hr, hk_eq, _, htm_eq⟩ := hdecomp k hk
        set m := (k - pref.length) / viewLen; set r := (k - pref.length) % viewLen
        rw [hk_eq, show pref.length + viewLen * m + r + 1 = pref.length + viewLen * m + (r + 1)
          by omega, hrun_eq m (r + 1) (by omega)] at hpre
        obtain ⟨hbad, hr_eq, rfl⟩ := ((viewBlock_spec (initL := initL) (Nat.succ_pos m)
          (hview_inv m)).2.2.2 r hr p hp3).2.2.2.2.2.2.2.1 x hpre
        have hpv : p.val < 3 := by
          rcases witness_fin4_cases p hp3 with rfl | rfl | rfl <;> decide
        refine ⟨k + 1, Nat.lt_succ_self k, ?_, Or.inl ?_⟩
        · rw [hk_eq, show pref.length + viewLen * m + r + 1 =
            pref.length + viewLen * m + (37 + 4 * p.val) by omega,
            htm_at m (37 + 4 * p.val) (by omega), ← hk_eq, htm_eq, hr_eq]
          rcases witness_fin4_cases p hp3 with rfl | rfl | rfl <;> rfl
        · rw [hk_eq, show pref.length + viewLen * m + r + 1 =
            pref.length + viewLen * m + (37 + 4 * p.val) by omega,
            hev_at m (37 + 4 * p.val) (by omega)]
          exact viewEvent_vote3_at hbad hp3
    prompt_vote4 := fun k p x hp _ hpre ↦ by
      have hp3 := (witness_notMem_F_iff p).mp hp
      by_cases hk : k < pref.length
      · have hv0 : (S (k + 1) p).tetra.view = 0 := (hpref_prompt k hk p hp3).2.2.2.2
        have h1 := hpre.1; omega
      · obtain ⟨hr, hk_eq, _, htm_eq⟩ := hdecomp k hk
        set m := (k - pref.length) / viewLen; set r := (k - pref.length) % viewLen
        rw [hk_eq, show pref.length + viewLen * m + r + 1 = pref.length + viewLen * m + (r + 1)
          by omega, hrun_eq m (r + 1) (by omega)] at hpre
        obtain ⟨hbad, hr_eq, rfl⟩ := ((viewBlock_spec (initL := initL) (Nat.succ_pos m)
          (hview_inv m)).2.2.2 r hr p hp3).2.2.2.2.2.2.2.2.1 x hpre
        have hpv : p.val < 3 := by
          rcases witness_fin4_cases p hp3 with rfl | rfl | rfl <;> decide
        refine ⟨k + 1, Nat.lt_succ_self k, ?_, Or.inl ?_⟩
        · rw [hk_eq, show pref.length + viewLen * m + r + 1 =
            pref.length + viewLen * m + (49 + 4 * p.val) by omega,
            htm_at m (49 + 4 * p.val) (by omega), ← hk_eq, htm_eq, hr_eq]
          rcases witness_fin4_cases p hp3 with rfl | rfl | rfl <;> rfl
        · rw [hk_eq, show pref.length + viewLen * m + r + 1 =
            pref.length + viewLen * m + (49 + 4 * p.val) by omega,
            hev_at m (49 + 4 * p.val) (by omega)]
          exact viewEvent_vote4_at hbad hp3
    prompt_decide := fun k p x hp _ hpre ↦ by
      have hp3 := (witness_notMem_F_iff p).mp hp
      by_cases hk : k < pref.length
      · have hv0 : (S (k + 1) p).tetra.view = 0 := (hpref_prompt k hk p hp3).2.2.2.2
        have h1 := hpre.1; omega
      · obtain ⟨hr, hk_eq, _, htm_eq⟩ := hdecomp k hk
        set m := (k - pref.length) / viewLen; set r := (k - pref.length) % viewLen
        rw [hk_eq, show pref.length + viewLen * m + r + 1 = pref.length + viewLen * m + (r + 1)
          by omega, hrun_eq m (r + 1) (by omega)] at hpre
        obtain ⟨hbad, hr_eq, rfl⟩ := ((viewBlock_spec (initL := initL) (Nat.succ_pos m)
          (hview_inv m)).2.2.2 r hr p hp3).2.2.2.2.2.2.2.2.2 x hpre
        have hpv : p.val < 3 := by
          rcases witness_fin4_cases p hp3 with rfl | rfl | rfl <;> decide
        refine ⟨k + 1, Nat.lt_succ_self k, ?_, Or.inl ?_⟩
        · rw [hk_eq, show pref.length + viewLen * m + r + 1 =
            pref.length + viewLen * m + (61 + 4 * p.val) by omega,
            htm_at m (61 + 4 * p.val) (by omega), ← hk_eq, htm_eq, hr_eq]
          rcases witness_fin4_cases p hp3 with rfl | rfl | rfl <;> rfl
        · rw [hk_eq, show pref.length + viewLen * m + r + 1 =
            pref.length + viewLen * m + (61 + 4 * p.val) by omega,
            hev_at m (61 + 4 * p.val) (by omega)]
          exact viewEvent_decide_at hbad hp3 }

private theorem mkFast_timely_tetra {initL : Fin 4} {initV : Fin 4 → Bool}
    {locked : Bool} {pref : List (FastEvent (Fin 4) Bool × ℕ)}
    (hpref_no_tetra : ∀ i (hi : i < pref.length),
      match (pref[i]'hi).1 with | .tetra _ => False | _ => True)
    (hpref_end : ViewStartInv locked 1 (mkStates initL initV pref pref.length))
    (k : ℕ) (env : Envelope (Fin 4) (TetraMsg Bool))
    (hsrc : env.src ∉ witnessF) (hdst : env.dest ∉ witnessF)
    (hsent : FastSentTetraAt witnessLeader (mkStates initL initV pref k) (mkEvent pref k) env) :
    ∃ j > k, mkEvent pref j = .tetra (.deliver env) ∧
      (mkTimeNat pref j : ℝ) ≤ (mkTimeNat pref k : ℝ) + 1 := by
  have hvl : viewLen = 70 := rfl
  let S := mkStates initL initV pref
  have hs3 := (witness_notMem_F_iff _).mp hsrc
  have hd3 := (witness_notMem_F_iff _).mp hdst
  have hdv : env.dest.val < 3 := by
    rcases witness_fin4_cases env.dest hd3 with h | h | h <;> rw [h] <;> decide
  have hsv : env.src.val < 3 := by
    rcases witness_fin4_cases env.src hs3 with h | h | h <;> rw [h] <;> decide
  by_cases hk : k < pref.length
  · simp only [mkEvent, hk, ↓reduceDIte] at hsent
    have hnt := hpref_no_tetra k hk
    cases hpk : (pref[k]'hk).1 with
    | tetra _ => rw [hpk] at hnt; exact False.elim hnt
    | _ => rw [hpk] at hsent; exact False.elim hsent
  · let m := (k - pref.length) / viewLen
    let r := (k - pref.length) % viewLen
    have hr : r < viewLen := Nat.mod_lt _ (by decide)
    have hdiv : viewLen * m + r = k - pref.length := Nat.div_add_mod (k - pref.length) viewLen
    let base := pref.length + viewLen * m
    have hk_eq : k = base + r := by omega
    have hev_eq : mkEvent pref k = viewEvent (m + 1) r := by
      simp only [mkEvent, hk, ↓reduceDIte]; rfl
    have htm_eq : mkTimeNat pref k = viewTimeNat (m + 1) r := by
      simp only [mkTimeNat, hk, ↓reduceDIte]; rfl
    have hinv : ViewStartInv locked (m + 1) (S base) := mkStates_view_inv hpref_end m
    have hview_at := mkStates_view_at hpref_end
    rw [hev_eq] at hsent
    rcases viewEvent_cases (m + 1) r with ⟨h3, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
      ⟨_, _, _, h⟩ | ⟨h15, hbad, h⟩ | ⟨_, _, _, _, h⟩ | ⟨h16, h22, hbad, hodd, h⟩ |
      ⟨_, _, _, _, h⟩ | ⟨h22, h34, hbad, hrem, h⟩ | ⟨_, _, _, _, h⟩ |
      ⟨h34, h46, hbad, hrem, h⟩ | ⟨_, _, _, _, h⟩ | ⟨h46, h58, hbad, hrem, h⟩ |
      ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
    all_goals rw [h] at hsent; try exact False.elim hsent
    · rcases hsent with henv | ⟨hsrc_eq, hbod⟩
      · have hne3 : (m + 1) % 4 ≠ 3 := by
          intro h3'; apply hd3; rw [henv]; dsimp only; rw [witnessLeader_eq]; simp [h3']
        have hsame : S (base + r) (fin3 r) = S base (fin3 r) :=
          mkStates_base_add_lt_three m r h3
        refine ⟨base + (12 + r), by omega, ?_, ?_⟩
        · rw [mkEvent_at m (12 + r) (by omega), viewEvent_suggest_at hne3 h3]
          rw [henv]; change _ = FastEvent.tetra (TetraEvent.deliver
            ⟨fin3 r, witnessLeader (m + 1), .suggest ⟨m + 1, (S k (fin3 r)).tetra.v2,
              (S k (fin3 r)).tetra.prevV2, (S k (fin3 r)).tetra.v3⟩⟩)
          rw [hk_eq, hsame, hinv.v2_eq _ (fin3_ne_three r), hinv.prevV2_eq _ (fin3_ne_three r),
            hinv.v3_eq _ (fin3_ne_three r)]
        · rw [mkTimeNat_at m (12 + r) (by omega), htm_eq, viewTimeNat_eq_1 (by omega) (by omega),
            viewTimeNat_eq_0 h3]
          exact_mod_cast (by omega : 10 * (m + 1) + 1 ≤ 10 * (m + 1) + 1)
      · have hsame : S (base + r) (fin3 r) = S base (fin3 r) :=
          mkStates_base_add_lt_three m r h3
        refine ⟨base + (3 + 3 * env.dest.val + r), by omega, ?_, ?_⟩
        · have hrv : (fin3 r).val = r := fin3_val_of_lt h3
          rw [mkEvent_at m (3 + 3 * env.dest.val + r) (by omega), ← hrv,
            viewEvent_proof_at hd3 (fin3_ne_three r)]
          cases env with
          | mk src dst body =>
            dsimp only at hsrc_eq hbod ⊢; subst hsrc_eq; subst hbod
            change _ = FastEvent.tetra (TetraEvent.deliver
              ⟨fin3 r, dst, .proof ⟨m + 1, (S k (fin3 r)).tetra.v1,
                (S k (fin3 r)).tetra.prevV1, (S k (fin3 r)).tetra.v4⟩⟩)
            rw [hk_eq, hsame, hinv.v1_eq _ (fin3_ne_three r), hinv.prevV1_eq _ (fin3_ne_three r),
              hinv.v4_eq _ (fin3_ne_three r)]
        · rw [mkTimeNat_at m (3 + 3 * env.dest.val + r) (by omega), htm_eq,
            viewTimeNat_eq_1 (by omega) (by omega), viewTimeNat_eq_0 h3]
          exact_mod_cast (by omega : 10 * (m + 1) + 1 ≤ 10 * (m + 1) + 1)
    · rcases hsent with ⟨hsrc_eq, hbod⟩
      have hL3 : witnessLeader (m + 1) ≠ 3 := by
        rw [witnessLeader_eq]; simp [Fin.ext_iff]; omega
      have hvw := hview_at m r (by omega) (le_of_lt hr) _ hL3
      refine ⟨base + (16 + 2 * env.dest.val), by omega, ?_, ?_⟩
      · rw [mkEvent_at m (16 + 2 * env.dest.val) (by omega)]
        cases env with
        | mk src dst body =>
          dsimp only at hsrc_eq hbod hdv hd3 ⊢; subst hsrc_eq; subst hbod
          rw [hk_eq, hvw]; exact viewEvent_deliver_propose hbad hd3
      · rw [mkTimeNat_at m (16 + 2 * env.dest.val) (by omega), htm_eq,
          viewTimeNat_eq_2 (by omega) (by omega), viewTimeNat_eq_1 (by omega) (by omega)]
        exact_mod_cast (by omega : 10 * (m + 1) + 2 ≤ 10 * (m + 1) + 1 + 1)
    · rcases hsent with ⟨_, hbod⟩
      have hvw := hview_at m r (by omega) (le_of_lt hr) _ (fin3_ne_three ((r - 16) / 2))
      refine ⟨base + (22 + 4 * env.dest.val + env.src.val), by omega, ?_, ?_⟩
      · rw [mkEvent_at m (22 + 4 * env.dest.val + env.src.val) (by omega)]
        cases env with
        | mk src dst body =>
          dsimp only at hbod hdv hsv hd3 hs3 ⊢; subst hbod; rw [hk_eq, hvw]
          exact viewEvent_deliver_vote1 hbad hd3 hs3
      · rw [mkTimeNat_at m (22 + 4 * env.dest.val + env.src.val) (by omega), htm_eq,
          viewTimeNat_eq_3 (by omega) (by omega), viewTimeNat_eq_2 h16 h22]
        exact_mod_cast (by omega : 10 * (m + 1) + 3 ≤ 10 * (m + 1) + 2 + 1)
    · rcases hsent with ⟨_, hbod⟩
      have hvw := hview_at m r (by omega) (le_of_lt hr) _ (fin3_ne_three ((r - 22) / 4))
      refine ⟨base + (34 + 4 * env.dest.val + env.src.val), by omega, ?_, ?_⟩
      · rw [mkEvent_at m (34 + 4 * env.dest.val + env.src.val) (by omega)]
        cases env with
        | mk src dst body =>
          dsimp only at hbod hdv hsv hd3 hs3 ⊢; subst hbod; rw [hk_eq, hvw]
          exact viewEvent_deliver_vote2 hbad hd3 hs3
      · rw [mkTimeNat_at m (34 + 4 * env.dest.val + env.src.val) (by omega), htm_eq,
          viewTimeNat_eq_4 (by omega) (by omega), viewTimeNat_eq_3 h22 h34]
        exact_mod_cast (by omega : 10 * (m + 1) + 4 ≤ 10 * (m + 1) + 3 + 1)
    · rcases hsent with ⟨_, hbod⟩
      have hvw := hview_at m r (by omega) (le_of_lt hr) _ (fin3_ne_three ((r - 34) / 4))
      refine ⟨base + (46 + 4 * env.dest.val + env.src.val), by omega, ?_, ?_⟩
      · rw [mkEvent_at m (46 + 4 * env.dest.val + env.src.val) (by omega)]
        cases env with
        | mk src dst body =>
          dsimp only at hbod hdv hsv hd3 hs3 ⊢; subst hbod; rw [hk_eq, hvw]
          exact viewEvent_deliver_vote3 hbad hd3 hs3
      · rw [mkTimeNat_at m (46 + 4 * env.dest.val + env.src.val) (by omega), htm_eq,
          viewTimeNat_eq_5 (by omega) (by omega), viewTimeNat_eq_4 h34 h46]
        exact_mod_cast (by omega : 10 * (m + 1) + 5 ≤ 10 * (m + 1) + 4 + 1)
    · rcases hsent with ⟨_, hbod⟩
      have hvw := hview_at m r (by omega) (le_of_lt hr) _ (fin3_ne_three ((r - 46) / 4))
      refine ⟨base + (58 + 4 * env.dest.val + env.src.val), by omega, ?_, ?_⟩
      · rw [mkEvent_at m (58 + 4 * env.dest.val + env.src.val) (by omega)]
        cases env with
        | mk src dst body =>
          dsimp only at hbod hdv hsv hd3 hs3 ⊢; subst hbod; rw [hk_eq, hvw]
          exact viewEvent_deliver_vote4 hbad hd3 hs3
      · rw [mkTimeNat_at m (58 + 4 * env.dest.val + env.src.val) (by omega), htm_eq,
          viewTimeNat_eq_6 (by omega), viewTimeNat_eq_5 h46 h58]
        exact_mod_cast (by omega : 10 * (m + 1) + 6 ≤ 10 * (m + 1) + 5 + 1)

/-- Generic builder assembling a `FastExecution` and `FastPartialSync` (`gst = 0`, `δ = 1`,
`Δ = 2`, `syncView = 1`) from any verified view-0 prefix whose end state satisfies
`ViewStartInv locked 1`. -/
theorem mkFastExecution_of_prefix {initL : Fin 4} {initV : Fin 4 → Bool}
    {locked : Bool} {pref : List (FastEvent (Fin 4) Bool × ℕ)}
    (hpref_time_mono : ∀ i j (hij : i ≤ j) (hj : j < pref.length),
      (pref[i]'(lt_of_le_of_lt hij hj)).2 ≤ (pref[j]'hj).2)
    (hpref_time_le : ∀ i (hi : i < pref.length), (pref[i]'hi).2 ≤ 6)
    (hpref_no_tetra : ∀ i (hi : i < pref.length),
      match (pref[i]'hi).1 with | .tetra _ => False | _ => True)
    (hpref_step : ∀ i (hi : i < pref.length),
      FastStep (fun _ ↦ True) initL witnessLeader 1 witnessF
        (mkStates initL initV pref i) (pref[i]'hi).1 (mkStates initL initV pref (i + 1)))
    (hpref_auth0 : ∀ i (hi : i < pref.length) env, (pref[i]'hi).1 = .deliverView0 env →
      env.src ≠ 3 →
      ∃ j, ∃ hj : j < i,
        FastSentView0At (mkStates initL initV pref j) (pref[j]'(lt_trans hj hi)).1 env)
    (hpref_timely0 : ∀ i (hi : i < pref.length) env, env.src ≠ 3 → env.dest ≠ 3 →
      FastSentView0At (mkStates initL initV pref i) (pref[i]'hi).1 env →
      ∃ j > i, ∃ hj : j < pref.length, (pref[j]'hj).1 = .deliverView0 env ∧
        (pref[j]'hj).2 ≤ (pref[i]'hi).2 + 1)
    (hpref_to : ∀ p : Fin 4, p ≠ 3 → ∃ i, ∃ hi : i < pref.length, (pref[i]'hi).1 = .timeout p)
    (hpref_prompt : ∀ i (hi : i < pref.length) (p : Fin 4), p ≠ 3 →
      (∀ x, FastVote0Pre (fun _ ↦ True) (mkStates initL initV pref (i + 1) p) x →
        ∃ j > i, ∃ hj : j < pref.length, (pref[j]'hj).2 = (pref[i]'hi).2 ∧
          ((pref[j]'hj).1 = .vote0 p x ∨ (mkStates initL initV pref j p).startedTetra = true)) ∧
      (∀ x, FastLockCommitPre 1 (mkStates initL initV pref (i + 1) p) x →
        ∃ j > i, ∃ hj : j < pref.length, (pref[j]'hj).2 = (pref[i]'hi).2 ∧
          ((pref[j]'hj).1 = .lockCommit p x ∨
            (mkStates initL initV pref j p).startedTetra = true)) ∧
      (∀ x, FastDecideView0Pre 1 (mkStates initL initV pref (i + 1) p) x →
        ∃ j > i, ∃ hj : j < pref.length, (pref[j]'hj).2 = (pref[i]'hi).2 ∧
          (pref[j]'hj).1 = .decideView0 p x) ∧
      ¬ FastUnlockPre 1 (mkStates initL initV pref (i + 1) p) ∧
      (mkStates initL initV pref (i + 1) p).tetra.view = 0)
    (hpref_end : ViewStartInv locked 1 (mkStates initL initV pref pref.length)) :
    ∃ (E : FastExecution (fun _ ↦ True) initL witnessLeader 1 witnessF initV)
      (ps : FastPartialSync E),
      E.states = mkStates initL initV pref ∧
      E.events = mkEvent pref ∧
      E.times = (fun k ↦ (mkTimeNat pref k : ℝ)) ∧
      ps.gst = 0 ∧ ps.δ = 1 ∧ ps.Δ = 2 ∧ ps.syncView = 1 := by
  have hvl : viewLen = 70 := rfl
  let E := mkFastExec_of_prefix hpref_time_mono hpref_time_le hpref_no_tetra hpref_step
    hpref_auth0 hpref_prompt hpref_end
  have hE_st : E.states = mkStates initL initV pref := rfl
  have hE_ev : E.events = mkEvent pref := rfl
  have hE_tm : E.times = (fun k ↦ (mkTimeNat pref k : ℝ)) := rfl
  let ps : FastPartialSync E :=
    { gst := 0
      δ := 1
      Δ := 2
      delta_pos := by norm_num
      delta_lt_Delta := by norm_num
      syncView := 1
      sync_view_pos := le_rfl
      eventually_timeout := fun p hp ↦ by
        obtain ⟨i, hi, hto⟩ := hpref_to p ((witness_notMem_F_iff p).mp hp)
        refine ⟨i, ?_⟩; rw [hE_ev]; simp only [mkEvent, hi, ↓reduceDIte]; exact hto
      timely_view0 := fun k env _ hsrc hdst hsent ↦ by
        rw [hE_st, hE_ev] at hsent
        by_cases hk : k < pref.length
        · simp only [mkEvent, hk, ↓reduceDIte] at hsent
          obtain ⟨j, hj1, hj2, hdel, htm⟩ :=
            hpref_timely0 k hk env ((witness_notMem_F_iff _).mp hsrc)
              ((witness_notMem_F_iff _).mp hdst) hsent
          refine ⟨j, hj1, ?_, ?_⟩
          · rw [hE_ev]; simp only [mkEvent, hj2, ↓reduceDIte]; exact hdel
          · rw [hE_tm]; dsimp only
            simp only [mkTimeNat, hk, hj2, ↓reduceDIte]; exact_mod_cast htm
        · have hev_eq : mkEvent pref k =
              viewEvent ((k - pref.length) / viewLen + 1) ((k - pref.length) % viewLen) := by
            simp only [mkEvent, hk, ↓reduceDIte]
          obtain ⟨te, hte⟩ := viewEvent_is_tetra ((k - pref.length) / viewLen + 1)
            ((k - pref.length) % viewLen)
          rw [hev_eq, hte] at hsent; exact False.elim hsent
      timely_tetra := fun k env _ hsrc hdst _ hsent ↦ by
        rw [hE_st, hE_ev] at hsent
        obtain ⟨j, hj1, hj2, hj3⟩ :=
          mkFast_timely_tetra hpref_no_tetra hpref_end k env hsrc hdst hsent
        exact ⟨j, hj1, by rw [hE_ev]; exact hj2, by rw [hE_tm]; exact hj3⟩
      view_sync := fun v hv ↦ by
        refine ⟨(10 * v : ℝ), by positivity, fun p hp ↦ ?_, fun p _ k v' hev hlt ↦ ?_⟩
        · have hp3 := (witness_notMem_F_iff p).mp hp
          have hpv : p.val < 3 := by
            rcases witness_fin4_cases p hp3 with rfl | rfl | rfl <;> decide
          refine ⟨pref.length + viewLen * (v - 1) + p.val, ?_, ?_, ?_⟩
          · rw [hE_ev, mkEvent_at (v - 1) p.val (by omega), show v - 1 + 1 = v by omega,
              viewEvent_newView_at hpv, fin3_of_val hp3]
          · rw [hE_tm]; exact Nat.cast_nonneg _
          · rw [hE_tm]; dsimp only
            rw [mkTimeNat_at (v - 1) p.val (by omega), show v - 1 + 1 = v by omega,
              viewTimeNat_eq_0 hpv]
            norm_cast
        · rw [hE_ev] at hev
          by_cases hk : k < pref.length
          · simp only [mkEvent, hk, ↓reduceDIte] at hev
            have hnt := hpref_no_tetra k hk; rw [hev] at hnt; exact False.elim hnt
          · have hev_eq : mkEvent pref k =
                viewEvent ((k - pref.length) / viewLen + 1) ((k - pref.length) % viewLen) := by
              simp only [mkEvent, hk, ↓reduceDIte]
            have htm_eq : mkTimeNat pref k =
                viewTimeNat ((k - pref.length) / viewLen + 1) ((k - pref.length) % viewLen) := by
              simp only [mkTimeNat, hk, ↓reduceDIte]
            rw [hev_eq] at hev
            obtain ⟨h3, _, hv'⟩ := viewEvent_newView_eq hev
            rw [hE_tm]; dsimp only; rw [htm_eq, viewTimeNat_eq_0 h3]
            have hnat : 10 * v + 6 < 10 * ((k - pref.length) / viewLen + 1) := by omega
            exact_mod_cast hnat }
  exact ⟨E, ps, hE_st, hE_ev, hE_tm, rfl, rfl, rfl, rfl⟩


end Papers.arxiv_2606_03754

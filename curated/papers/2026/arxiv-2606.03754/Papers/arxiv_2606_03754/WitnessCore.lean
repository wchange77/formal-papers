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
import Mathlib.Tactic.IntervalCases

/-!
# Periodic 70-Step TetraBFT View-Block Specification (`viewBlock_spec`)

This module proves `viewBlock_spec`: starting from any state satisfying `ViewStartInv locked v s₀`
(`v ≥ 1`), executing the 70 steps of `viewEvent v` preserves every step invariant of `FastStep`,
characterizes every local promptness precondition, maintains `tetra.view = v` for `3 ≤ r ≤ 70`,
and ends in `ViewStartInv locked (v + 1)`.
-/

public section

namespace Papers.arxiv_2606_03754

open Cslib.Distributed.AsyncByzantine (Envelope)

private def viewRun (initL : Fin 4) (v : ℕ) (s₀ : Fin 4 → FastProcState (Fin 4) Bool) :
    ℕ → Fin 4 → FastProcState (Fin 4) Bool :=
  Nat.rec s₀ (fun r st ↦ applyFastEvent initL st (viewEvent v r))

private abbrev ViewBlockResult (initL : Fin 4) (locked : Bool) (v : ℕ)
    (s₀ : Fin 4 → FastProcState (Fin 4) Bool) : Prop :=
  let run := viewRun initL v s₀
  ViewStartInv locked (v + 1) (run 70) ∧
  (∀ r, 3 ≤ r → r ≤ 70 → ∀ p : Fin 4, p ≠ 3 → (run r p).tetra.view = v) ∧
  (∀ r < 70,
    FastStep (fun _ ↦ True) initL witnessLeader 1 witnessF (run r) (viewEvent v r)
      (run (r + 1))) ∧
  (∀ r < 70, ∀ p : Fin 4, p ≠ 3 →
    (∀ x, ¬ FastVote0Pre (fun _ ↦ True) (run (r + 1) p) x) ∧
    (∀ x, ¬ FastLockCommitPre 1 (run (r + 1) p) x) ∧
    (∀ x, ¬ FastDecideView0Pre 1 (run (r + 1) p) x) ∧
    ¬ FastUnlockPre 1 (run (r + 1) p) ∧
    (∀ x, FastProposePre (fun _ ↦ True) witnessLeader 1 p (run (r + 1) p) x →
      r = 14 ∧ p = witnessLeader v ∧ v % 4 ≠ 3) ∧
    (∀ x, FastVote1Pre (fun _ ↦ True) witnessLeader 1 (run (r + 1) p) x →
      v % 4 ≠ 3 ∧ r = 16 + 2 * p.val) ∧
    (∀ x, TetraVote2Pre 1 (run (r + 1) p).tetra x →
      v % 4 ≠ 3 ∧ r = 24 + 4 * p.val ∧ x = true) ∧
    (∀ x, TetraVote3Pre 1 (run (r + 1) p).tetra x →
      v % 4 ≠ 3 ∧ r = 36 + 4 * p.val ∧ x = true) ∧
    (∀ x, TetraVote4Pre 1 (run (r + 1) p).tetra x →
      v % 4 ≠ 3 ∧ r = 48 + 4 * p.val ∧ x = true) ∧
    (∀ x, TetraDecidePre 1 (run (r + 1) p).tetra x →
      v % 4 ≠ 3 ∧ r = 60 + 4 * p.val ∧ x = true))

private theorem viewEvent_proof_of_lt12 (v r : ℕ) (h1 : 3 ≤ r) (h2 : r < 12) :
    viewEvent v r = .tetra (.deliver ⟨fin3 ((r - 3) % 3), fin3 ((r - 3) / 3),
      .proof ⟨v, prevVE v, none, prevVE v⟩⟩) := by
  have h := viewEvent_proof_at (v := v) (fin3_ne_three ((r - 3) / 3)) (fin3_ne_three ((r - 3) % 3))
  rw [fin3_val_of_lt (by omega), fin3_val_of_lt (by omega),
    show 3 + 3 * ((r - 3) / 3) + (r - 3) % 3 = r by omega] at h
  exact h

private theorem not_unlockPre_of_inv {locked : Bool} {st : FastProcState (Fin 4) Bool}
    (hlock : st.lock = if locked then some true else none)
    (hunl : ∀ q e, (st.unlockVote2 q).Mem e → e.val = true) : ¬ FastUnlockPre 1 st := by
  rintro ⟨_, l, hl, S, hS, hmem⟩
  cases locked
  · simp [hlock] at hl
  · simp only [↓reduceIte] at hlock; rw [hlock, Option.some.injEq] at hl; subst hl
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    rcases hmem q hq with ⟨e, he, hne⟩; exact hne (hunl q e he)

private theorem quorum_round_prompt {v baseR : ℕ} {p : Fin 4}
    {run : ℕ → Fin 4 → FastProcState (Fin 4) Bool}
    {field : TetraProcState (Fin 4) Bool → Fin 4 → Option (VoteEntry Bool)}
    {flag : TetraProcState (Fin 4) Bool → Bool}
    {r : ℕ} (hvw : (run (r + 1) p).tetra.view = v)
    (hr3 : field (run (r + 1) p).tetra 3 = none)
    (hbefore : r + 1 ≤ baseR + 4 * p.val + 2 → ∀ e, field (run (r + 1) p).tetra 2 = some e →
      e.view < v)
    (hat : r = baseR + 2 + 4 * p.val → field (run (r + 1) p).tetra 2 = some ⟨v, true⟩)
    (hafter : baseR + 4 * p.val + 4 ≤ r + 1 → flag (run (r + 1) p).tetra = true)
    {x : Bool}
    (hpre : 1 ≤ (run (r + 1) p).tetra.view ∧ flag (run (r + 1) p).tetra = false ∧
      ∃ Q : Finset (Fin 4), quorumSize (Fin 4) 1 ≤ Q.card ∧
        ∀ s ∈ Q, field (run (r + 1) p).tetra s = some ⟨(run (r + 1) p).tetra.view, x⟩) :
    r = baseR + 2 + 4 * p.val ∧ x = true := by
  by_cases h1 : r + 1 ≤ baseR + 4 * p.val + 2
  · rcases hpre.2.2 with ⟨Q, hQ, hQv⟩
    have h3 : (3 : Fin 4) ∉ Q := fun h3 ↦ by have := hQv 3 h3; rw [hr3] at this; cases this
    have h2 := hQv 2 (witness_quorum_has_two hQ h3); rw [hvw] at h2
    exact absurd (hbefore h1 _ h2) (Nat.lt_irrefl v)
  · by_cases h2 : r = baseR + 2 + 4 * p.val
    · rcases hpre.2.2 with ⟨Q, hQ, hQv⟩
      have h3 : (3 : Fin 4) ∉ Q := fun h3 ↦ by have := hQv 3 h3; rw [hr3] at this; cases this
      have hm := hQv 2 (witness_quorum_has_two hQ h3)
      rw [hat h2, Option.some.injEq, VoteEntry.mk.injEq] at hm
      exact ⟨h2, hm.2.symm⟩
    · have hf := hafter (by omega)
      rw [hf] at hpre; exact Bool.noConfusion hpre.2.1

/-- Shared invariants for both good (`v % 4 ≠ 3`) and bad (`v % 4 = 3`) views. -/
private structure ViewBlockCommon (initL : Fin 4) (locked : Bool) (v : ℕ)
    (s₀ : Fin 4 → FastProcState (Fin 4) Bool) : Prop where
  pers : ∀ r ≤ 70, ∀ p : Fin 4, p ≠ 3 →
    (viewRun initL v s₀ r p).startedTetra = true ∧
    (viewRun initL v s₀ r p).lock = (if locked then some true else none) ∧
    (viewRun initL v s₀ r p).tetra.val = (if locked then true else p != 0) ∧
    ((locked = true ∧ (viewRun initL v s₀ r p).decided0 = true) ∨
      (locked = false ∧ ∀ q, (viewRun initL v s₀ r p).rcvdCommit q = none)) ∧
    (∀ q e, TwoLatestVote2.Mem e ((viewRun initL v s₀ r p).unlockVote2 q) → e.val = true) ∧
    ((viewRun initL v s₀ r p).tetra.rcvdSuggest 3 = none ∧
     (viewRun initL v s₀ r p).tetra.rcvdProof 3 = none ∧
     (viewRun initL v s₀ r p).tetra.rcvdPropose 3 = none ∧
     (viewRun initL v s₀ r p).tetra.rcvdVote1 3 = none ∧
     (viewRun initL v s₀ r p).tetra.rcvdVote2 3 = none ∧
     (viewRun initL v s₀ r p).tetra.rcvdVote3 3 = none ∧
     (viewRun initL v s₀ r p).tetra.rcvdVote4 3 = none)
  run3 : ∀ p : Fin 4, p ≠ 3 →
    viewRun initL v s₀ 3 p = { s₀ p with tetra := (s₀ p).tetra.enterView v }
  no_nv : ∀ k, 3 ≤ k → ∀ p w, viewEvent v k ≠ .tetra (.newView p w)
  view_v : ∀ r, 3 ≤ r → r ≤ 70 → ∀ p : Fin 4, p ≠ 3 → (viewRun initL v s₀ r p).tetra.view = v
  prf_touch : ∀ p : Fin 4, p ≠ 3 → ∀ s : Fin 4, s ≠ 3 →
    (∀ r ≤ 3 + 3 * p.val + s.val,
      (viewRun initL v s₀ r p).tetra.rcvdProof s = (s₀ p).tetra.rcvdProof s) ∧
    (∀ r, 3 + 3 * p.val + s.val < r → r ≤ 70 →
      (viewRun initL v s₀ r p).tetra.rcvdProof s = some ⟨v, prevVE v, none, prevVE v⟩)
  no_v0_unlock : ∀ r < 70, ∀ p : Fin 4, p ≠ 3 →
    (∀ x, ¬ FastVote0Pre (fun _ ↦ True) (viewRun initL v s₀ (r + 1) p) x) ∧
    (∀ x, ¬ FastLockCommitPre 1 (viewRun initL v s₀ (r + 1) p) x) ∧
    (∀ x, ¬ FastDecideView0Pre 1 (viewRun initL v s₀ (r + 1) p) x) ∧
    ¬ FastUnlockPre 1 (viewRun initL v s₀ (r + 1) p)
  prompt_lt2 : ∀ r < 2, ∀ p : Fin 4, p ≠ 3 →
    (∀ x, ¬ FastProposePre (fun _ ↦ True) witnessLeader 1 p (viewRun initL v s₀ (r + 1) p) x) ∧
    (∀ x, ¬ FastVote1Pre (fun _ ↦ True) witnessLeader 1 (viewRun initL v s₀ (r + 1) p) x) ∧
    (∀ x, ¬ TetraVote2Pre 1 (viewRun initL v s₀ (r + 1) p).tetra x) ∧
    (∀ x, ¬ TetraVote3Pre 1 (viewRun initL v s₀ (r + 1) p).tetra x) ∧
    (∀ x, ¬ TetraVote4Pre 1 (viewRun initL v s₀ (r + 1) p).tetra x) ∧
    (∀ x, ¬ TetraDecidePre 1 (viewRun initL v s₀ (r + 1) p).tetra x)
  step_lt12 : ∀ r < 12,
    FastStep (fun _ ↦ True) initL witnessLeader 1 witnessF
      (viewRun initL v s₀ r) (viewEvent v r) (viewRun initL v s₀ (r + 1))

private theorem mk_viewBlockCommon {initL : Fin 4} {locked : Bool} {v : ℕ} (hv : 1 ≤ v)
    {s₀ : Fin 4 → FastProcState (Fin 4) Bool} (hinv : ViewStartInv locked v s₀) :
    ViewBlockCommon initL locked v s₀ := by
  let run := viewRun initL v s₀
  have hpers : ∀ r ≤ 70, ∀ p : Fin 4, p ≠ 3 →
      (run r p).startedTetra = true ∧
      (run r p).lock = (if locked then some true else none) ∧
      (run r p).tetra.val = (if locked then true else p != 0) ∧
      ((locked = true ∧ (run r p).decided0 = true) ∨
        (locked = false ∧ ∀ q, (run r p).rcvdCommit q = none)) ∧
      (∀ q e, TwoLatestVote2.Mem e ((run r p).unlockVote2 q) → e.val = true) ∧
      ((run r p).tetra.rcvdSuggest 3 = none ∧ (run r p).tetra.rcvdProof 3 = none ∧
       (run r p).tetra.rcvdPropose 3 = none ∧ (run r p).tetra.rcvdVote1 3 = none ∧
       (run r p).tetra.rcvdVote2 3 = none ∧ (run r p).tetra.rcvdVote3 3 = none ∧
       (run r p).tetra.rcvdVote4 3 = none) := viewBlock_pers (initL := initL) hinv
  have hrun0 : run 0 = s₀ := rfl
  have hrun_succ : ∀ r, run (r + 1) = applyFastEvent initL (run r) (viewEvent v r) := fun _ ↦ rfl
  have hrun1 : run 1 = applyFastEvent initL s₀ (viewEvent v 0) := rfl
  have hrun2 : run 2 = applyFastEvent initL (run 1) (viewEvent v 1) := rfl
  have hrun3_step : run 3 = applyFastEvent initL (run 2) (viewEvent v 2) := rfl
  let prfPl : ProofPayload Bool := ⟨v, prevVE v, none, prevVE v⟩
  have hr0 : viewEvent v 0 = .tetra (.newView 0 v) := viewEvent_newView_at (by decide)
  have hr1 : viewEvent v 1 = .tetra (.newView 1 v) := viewEvent_newView_at (by decide)
  have hr2 : viewEvent v 2 = .tetra (.newView 2 v) := viewEvent_newView_at (by decide)
  have hrun3 : ∀ p : Fin 4, p ≠ 3 → run 3 p = { s₀ p with tetra := (s₀ p).tetra.enterView v } := by
    intro p hp
    rw [hrun3_step, hrun2, hrun1, hr0, hr1, hr2]
    rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> simp
  have hno_nv : ∀ k, 3 ≤ k → ∀ p w, viewEvent v k ≠ .tetra (.newView p w) := by
    intro k hk p w hev
    rcases viewEvent_cases v k with ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
      ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
      ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
    · omega
    all_goals rw [h] at hev; cases hev
  have hview_v : ∀ r, 3 ≤ r → r ≤ 70 → ∀ p : Fin 4, p ≠ 3 → (run r p).tetra.view = v := by
    intro r hr1' _ p hp
    rw [run_const_range run (fun st ↦ st.tetra.view) p hr1'
      (fun k hk1 _ ↦ applyFastEvent_view_eq (hno_nv k hk1 p)), hrun3 p hp]; rfl
  have hprf_touch : ∀ p : Fin 4, p ≠ 3 → ∀ s : Fin 4, s ≠ 3 →
      (∀ r ≤ 3 + 3 * p.val + s.val, (run r p).tetra.rcvdProof s = (s₀ p).tetra.rcvdProof s) ∧
      (∀ r, 3 + 3 * p.val + s.val < r → r ≤ 70 → (run r p).tetra.rcvdProof s = some prfPl) := by
    intro p hp s hs
    have hneq : ∀ k < 70, k ≠ 3 + 3 * p.val + s.val →
        (run (k + 1) p).tetra.rcvdProof s = (run k p).tetra.rcvdProof s := by
      intro k hk hne; rw [hrun_succ]
      apply applyFastEvent_rcvd_eq (·.rcvdProof)
        ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
          fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
      intro env hev hdst
      rcases viewEvent_cases v k with ⟨_, h⟩ | ⟨h1, h2, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
      all_goals rw [h] at hev
      all_goals cases hev
      all_goals try (simp; done)
      dsimp only at hdst
      have hns : s ≠ fin3 ((k - 3) % 3) := by
        intro hEq; apply hne
        have hpv : p.val = (k - 3) / 3 := by rw [← hdst]; exact fin3_val_of_lt (by omega)
        have hsv : s.val = (k - 3) % 3 := by rw [hEq]; exact fin3_val_of_lt (by omega)
        omega
      simp [hns]
    have hpre : ∀ r ≤ 3 + 3 * p.val + s.val,
        (run r p).tetra.rcvdProof s = (s₀ p).tetra.rcvdProof s := fun r hr ↦
      run_const_range run (fun st ↦ st.tetra.rcvdProof s) p (Nat.zero_le r)
        (fun k _ hk ↦ hneq k (by rcases witness_fin4_cases p hp with rfl | rfl | rfl <;>
          rcases witness_fin4_cases s hs with rfl | rfl | rfl <;> omega) (by omega))
    have hat : (run (3 + 3 * p.val + s.val + 1) p).tetra.rcvdProof s = some prfPl := by
      have hev : viewEvent v (3 + 3 * p.val + s.val) = .tetra (.deliver ⟨s, p, .proof prfPl⟩) :=
        viewEvent_proof_at hp hs
      rw [hrun_succ, hev]; simp only [applyFastEvent_tetra_deliver, Function.update_self,
        FastProcState.receiveTetra_tetra, TetraProcState.receiveMsg_proof]
      rw [hpre _ le_rfl]
      exact updateByView_eq_some_of_lt _ (fun old hold ↦ (hinv.rcvd_lt p hp s).2.1 old hold)
    exact ⟨hpre, fun r hr1' hr2' ↦ by
      rw [run_const_range run (fun st ↦ st.tetra.rcvdProof s) p (a := 3 + 3 * p.val + s.val + 1)
        (by omega) (fun k hk1 hk2 ↦ hneq k (by omega) (by omega)), hat]⟩
  have hno_v0_unlock : ∀ r < 70, ∀ p : Fin 4, p ≠ 3 →
      (∀ x, ¬ FastVote0Pre (fun _ ↦ True) (run (r + 1) p) x) ∧
      (∀ x, ¬ FastLockCommitPre 1 (run (r + 1) p) x) ∧
      (∀ x, ¬ FastDecideView0Pre 1 (run (r + 1) p) x) ∧
      ¬ FastUnlockPre 1 (run (r + 1) p) := by
    intro r hr p hp
    obtain ⟨hst, hlk, _, hdec0, hunl, _⟩ := hpers (r + 1) (by omega) p hp
    refine ⟨?_, ?_, ?_, not_unlockPre_of_inv hlk hunl⟩
    · intro _ h; have h1 := h.1; rw [hst] at h1; exact Bool.noConfusion h1
    · intro _ h; have h1 := h.1; rw [hst] at h1; exact Bool.noConfusion h1
    · intro _ h
      rcases hdec0 with ⟨_, hd⟩ | ⟨_, hc⟩
      · have h1 := h.1; rw [hd] at h1; exact Bool.noConfusion h1
      · rcases h.2 with ⟨Q, hQ, hQc⟩
        rw [quorumSize_eq, Fintype.card_fin] at hQ
        obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
        have := hQc q hq; rw [hc q] at this; cases this
  have hpre_false_s₀ : ∀ p : Fin 4, p ≠ 3 →
      (∀ x, ¬ FastProposePre (fun _ ↦ True) witnessLeader 1 p (s₀ p) x) ∧
      (∀ x, ¬ FastVote1Pre (fun _ ↦ True) witnessLeader 1 (s₀ p) x) ∧
      (∀ x, ¬ TetraVote2Pre 1 (s₀ p).tetra x) ∧ (∀ x, ¬ TetraVote3Pre 1 (s₀ p).tetra x) ∧
      (∀ x, ¬ TetraVote4Pre 1 (s₀ p).tetra x) ∧ (∀ x, ¬ TetraDecidePre 1 (s₀ p).tetra x) := by
    intro p hp; have hv0 := hinv.view_eq p hp
    by_cases hv1 : v = 1
    · rw [hv1] at hv0
      exact ⟨fun _ h ↦ by have := h.2.2.1; omega, fun _ h ↦ by have := h.2.2.1; omega,
        fun _ h ↦ by have := h.1; omega, fun _ h ↦ by have := h.1; omega,
        fun _ h ↦ by have := h.1; omega, fun _ h ↦ by have := h.1; omega⟩
    · have hv_prev : 1 ≤ v - 1 := by omega
      by_cases hbad0 : (v - 1) % 4 = 3
      · have hL3 : witnessLeader (v - 1) = 3 := by rw [witnessLeader_eq]; simp [hbad0]
        have hlt_b := hinv.rcvd_lt_prev_if_bad hv_prev hbad0 p hp
        have hr3 := hinv.rcvd3_none p hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro _ h; exact hp (by rw [h.2.2.2.1, hv0, hL3])
        · intro _ h; have := h.2.2.2.2.2.1; rw [hv0, hL3, hr3.2.2.1] at this; cases this
        · intro _ h; rcases h with ⟨_, _, Q, hQ, hQv⟩
          have h3 : (3 : Fin 4) ∉ Q := fun h3 ↦ by
            have := hQv 3 h3; rw [hr3.2.2.2.1] at this; cases this
          have := (hlt_b 2).1 _ (hQv 2 (witness_quorum_has_two hQ h3)); dsimp only at this; omega
        · intro _ h; rcases h with ⟨_, _, Q, hQ, hQv⟩
          have h3 : (3 : Fin 4) ∉ Q := fun h3 ↦ by
            have := hQv 3 h3; rw [hr3.2.2.2.2.1] at this; cases this
          have := (hlt_b 2).2.1 _ (hQv 2 (witness_quorum_has_two hQ h3)); dsimp only at this; omega
        · intro _ h; rcases h with ⟨_, _, Q, hQ, hQv⟩
          have h3 : (3 : Fin 4) ∉ Q := fun h3 ↦ by
            have := hQv 3 h3; rw [hr3.2.2.2.2.2.1] at this; cases this
          have := (hlt_b 2).2.2.1 _ (hQv 2 (witness_quorum_has_two hQ h3))
          dsimp only at this; omega
        · intro _ h; rcases h with ⟨_, _, Q, hQ, hQv⟩
          have h3 : (3 : Fin 4) ∉ Q := fun h3 ↦ by
            have := hQv 3 h3; rw [hr3.2.2.2.2.2.2] at this; cases this
          have := (hlt_b 2).2.2.2 _ (hQv 2 (witness_quorum_has_two hQ h3))
          dsimp only at this; omega
      · obtain ⟨hpr, hvt, hv2, hv3, hv4, hd⟩ := hinv.done_if_good hv_prev hbad0 p hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro _ h
          have hpL : p = witnessLeader (v - 1) := by rw [← hv0]; exact h.2.2.2.1
          have hf := h.2.2.2.2.1; subst hpL; rw [beq_self_eq_true] at hpr
          rw [hpr] at hf; exact Bool.noConfusion hf
        · intro _ h; have hf := h.2.2.2.1; rw [hvt] at hf; exact Bool.noConfusion hf
        · intro _ h; have hf := h.2.1; rw [hv2] at hf; exact Bool.noConfusion hf
        · intro _ h; have hf := h.2.1; rw [hv3] at hf; exact Bool.noConfusion hf
        · intro _ h; have hf := h.2.1; rw [hv4] at hf; exact Bool.noConfusion hf
        · intro _ h; have hf := h.2.1; rw [hd] at hf; exact Bool.noConfusion hf
  have hprompt_lt2 : ∀ r < 2, ∀ p : Fin 4, p ≠ 3 →
      (∀ x, ¬ FastProposePre (fun _ ↦ True) witnessLeader 1 p (run (r + 1) p) x) ∧
      (∀ x, ¬ FastVote1Pre (fun _ ↦ True) witnessLeader 1 (run (r + 1) p) x) ∧
      (∀ x, ¬ TetraVote2Pre 1 (run (r + 1) p).tetra x) ∧
      (∀ x, ¬ TetraVote3Pre 1 (run (r + 1) p).tetra x) ∧
      (∀ x, ¬ TetraVote4Pre 1 (run (r + 1) p).tetra x) ∧
      (∀ x, ¬ TetraDecidePre 1 (run (r + 1) p).tetra x) := by
    intro r hr p hp
    have hent : ∀ st : FastProcState (Fin 4) Bool,
        st = { s₀ p with tetra := (s₀ p).tetra.enterView v } →
        (∀ x, ¬ FastProposePre (fun _ ↦ True) witnessLeader 1 p st x) ∧
        (∀ x, ¬ FastVote1Pre (fun _ ↦ True) witnessLeader 1 st x) ∧
        (∀ x, ¬ TetraVote2Pre 1 st.tetra x) ∧ (∀ x, ¬ TetraVote3Pre 1 st.tetra x) ∧
        (∀ x, ¬ TetraVote4Pre 1 st.tetra x) ∧ (∀ x, ¬ TetraDecidePre 1 st.tetra x) := by
      intro st hst; subst hst
      have hr3 := hinv.rcvd3_none p hp; have hlt := hinv.rcvd_lt p hp
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ h; rcases h.2.2.2.2.2.2.1 with ⟨Q, hQ, hQm⟩
        have h3 : (3 : Fin 4) ∉ Q := fun h3 ↦ by
          obtain ⟨m, hm, _⟩ := hQm 3 h3
          simp only [TetraProcState.enterView_rcvdSuggest] at hm; rw [hr3.1] at hm; cases hm
        obtain ⟨m, hm, hmv⟩ := hQm 2 (witness_quorum_has_two hQ h3)
        simp only [TetraProcState.enterView_rcvdSuggest, TetraProcState.enterView_view] at hm hmv
        have := (hlt 2).1 m hm; omega
      · intro _ h; have hm := h.2.2.2.2.2.1
        simp only [TetraProcState.enterView_rcvdPropose, TetraProcState.enterView_view] at hm
        exact absurd ((hlt (witnessLeader v)).2.2.1 _ hm) (Nat.lt_irrefl v)
      · intro _ h; rcases h with ⟨_, _, Q, hQ, hQv⟩
        have h3 : (3 : Fin 4) ∉ Q := fun h3 ↦ by
          have := hQv 3 h3; simp only [TetraProcState.enterView_rcvdVote1] at this
          rw [hr3.2.2.2.1] at this; cases this
        have h2 := hQv 2 (witness_quorum_has_two hQ h3)
        simp only [TetraProcState.enterView_rcvdVote1, TetraProcState.enterView_view] at h2
        exact absurd ((hlt 2).2.2.2.1 _ h2) (Nat.lt_irrefl v)
      · intro _ h; rcases h with ⟨_, _, Q, hQ, hQv⟩
        have h3 : (3 : Fin 4) ∉ Q := fun h3 ↦ by
          have := hQv 3 h3; simp only [TetraProcState.enterView_rcvdVote2] at this
          rw [hr3.2.2.2.2.1] at this; cases this
        have h2 := hQv 2 (witness_quorum_has_two hQ h3)
        simp only [TetraProcState.enterView_rcvdVote2, TetraProcState.enterView_view] at h2
        exact absurd ((hlt 2).2.2.2.2.1 _ h2) (Nat.lt_irrefl v)
      · intro _ h; rcases h with ⟨_, _, Q, hQ, hQv⟩
        have h3 : (3 : Fin 4) ∉ Q := fun h3 ↦ by
          have := hQv 3 h3; simp only [TetraProcState.enterView_rcvdVote3] at this
          rw [hr3.2.2.2.2.2.1] at this; cases this
        have h2 := hQv 2 (witness_quorum_has_two hQ h3)
        simp only [TetraProcState.enterView_rcvdVote3, TetraProcState.enterView_view] at h2
        exact absurd ((hlt 2).2.2.2.2.2.1 _ h2) (Nat.lt_irrefl v)
      · intro _ h; rcases h with ⟨_, _, Q, hQ, hQv⟩
        have h3 : (3 : Fin 4) ∉ Q := fun h3 ↦ by
          have := hQv 3 h3; simp only [TetraProcState.enterView_rcvdVote4] at this
          rw [hr3.2.2.2.2.2.2] at this; cases this
        have h2 := hQv 2 (witness_quorum_has_two hQ h3)
        simp only [TetraProcState.enterView_rcvdVote4, TetraProcState.enterView_view] at h2
        exact absurd ((hlt 2).2.2.2.2.2.2 _ h2) (Nat.lt_irrefl v)
    interval_cases r <;> rcases witness_fin4_cases p hp with rfl | rfl | rfl
    · exact hent _ (by rw [hrun_succ 0, hrun0, hr0]; simp)
    · rw [show run (0 + 1) 1 = s₀ 1 by rw [hrun_succ 0, hrun0, hr0]; simp]
      exact hpre_false_s₀ 1 hp
    · rw [show run (0 + 1) 2 = s₀ 2 by rw [hrun_succ 0, hrun0, hr0]; simp]
      exact hpre_false_s₀ 2 hp
    · exact hent _ (by rw [hrun_succ 1, hrun1, hr0, hr1]; simp)
    · exact hent _ (by rw [hrun_succ 1, hrun1, hr0, hr1]; simp)
    · rw [show run (1 + 1) 2 = s₀ 2 by rw [hrun_succ 1, hrun1, hr0, hr1]; simp]
      exact hpre_false_s₀ 2 hp
  have hstep_lt12 : ∀ r < 12,
      FastStep (fun _ ↦ True) initL witnessLeader 1 witnessF (run r) (viewEvent v r)
        (run (r + 1)) := by
    intro r hr
    by_cases hr3 : r < 3
    · have hev : viewEvent v r = .tetra (.newView (fin3 r) v) := viewEvent_newView_at hr3
      rw [hrun_succ, hev, FastStep_tetra_newView]
      have hf3 := fin3_ne_three r
      have hsame : run r (fin3 r) = s₀ (fin3 r) := by
        interval_cases r
        · rfl
        · rw [hrun1, hr0]; simp
        · rw [hrun2, hrun1, hr0, hr1]; simp
      rw [hsame]
      exact ⟨(witness_notMem_F_iff _).mpr hf3, hinv.started _ hf3, hv,
        by rw [hinv.view_eq _ hf3]; omega, by rw [applyFastEvent_tetra_newView, hsame]⟩
    · have hev : viewEvent v r =
          .tetra (.deliver ⟨fin3 ((r - 3) % 3), fin3 ((r - 3) / 3), .proof prfPl⟩) :=
        viewEvent_proof_of_lt12 v r (by omega) hr
      rw [hrun_succ, hev, FastStep_tetra_deliver]
      have hd := fin3_ne_three ((r - 3) / 3)
      exact ⟨(witness_notMem_F_iff _).mpr hd, (hpers r (by omega) _ hd).1, rfl⟩
  exact ⟨hpers, hrun3, hno_nv, hview_v, hprf_touch, hno_v0_unlock, hprompt_lt2, hstep_lt12⟩

private theorem viewBlock_bad {initL : Fin 4} {locked : Bool} {v : ℕ} (hv : 1 ≤ v)
    {s₀ : Fin 4 → FastProcState (Fin 4) Bool} (hinv : ViewStartInv locked v s₀)
    (hbad : v % 4 = 3) (hc : ViewBlockCommon initL locked v s₀) :
    ViewBlockResult initL locked v s₀ := by
  dsimp only [ViewBlockResult]
  rcases hc with ⟨hpers, hrun3, hno_nv, hview_v, hprf_touch, hno_v0_unlock, hprompt_lt2, hstep_lt12⟩
  set run := viewRun initL v s₀
  have hrun_succ : ∀ r, run (r + 1) = applyFastEvent initL (run r) (viewEvent v r) := fun _ ↦ rfl
  let prfPl : ProofPayload Bool := ⟨v, prevVE v, none, prevVE v⟩
  have huntouched : ∀ r, 3 ≤ r → r ≤ 70 → ∀ p : Fin 4, p ≠ 3 →
      (run r p).tetra.rcvdSuggest = (s₀ p).tetra.rcvdSuggest ∧
      (run r p).tetra.rcvdPropose = (s₀ p).tetra.rcvdPropose ∧
      (run r p).tetra.rcvdVote1 = (s₀ p).tetra.rcvdVote1 ∧
      (run r p).tetra.rcvdVote2 = (s₀ p).tetra.rcvdVote2 ∧
      (run r p).tetra.rcvdVote3 = (s₀ p).tetra.rcvdVote3 ∧
      (run r p).tetra.rcvdVote4 = (s₀ p).tetra.rcvdVote4 ∧
      (run r p).tetra.v1 = prevVE v ∧ (run r p).tetra.prevV1 = none ∧
      (run r p).tetra.v2 = prevVE v ∧ (run r p).tetra.prevV2 = none ∧
      (run r p).tetra.v3 = prevVE v ∧ (run r p).tetra.v4 = prevVE v := by
    intro r hr1' hr2' p hp
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr1'
    induction m with
    | zero =>
      rw [hrun3 p hp]
      refine ⟨funext (TetraProcState.enterView_rcvdSuggest _ _),
        funext (TetraProcState.enterView_rcvdPropose _ _),
        funext (TetraProcState.enterView_rcvdVote1 _ _),
        funext (TetraProcState.enterView_rcvdVote2 _ _),
        funext (TetraProcState.enterView_rcvdVote3 _ _),
        funext (TetraProcState.enterView_rcvdVote4 _ _),
        by simp [hinv.v1_eq p hp], by simp [hinv.prevV1_eq p hp],
        by simp [hinv.v2_eq p hp], by simp [hinv.prevV2_eq p hp],
        by simp [hinv.v3_eq p hp], by simp [hinv.v4_eq p hp]⟩
    | succ m ih =>
      have hih := ih (by omega) (by omega)
      rw [show 3 + (m + 1) = (3 + m) + 1 by omega, hrun_succ]
      by_cases h12 : 3 + m < 12
      · have hev : viewEvent v (3 + m) =
            .tetra (.deliver ⟨fin3 (m % 3), fin3 (m / 3), .proof prfPl⟩) := by
          simpa only [Nat.add_sub_cancel_left] using
            viewEvent_proof_of_lt12 v (3 + m) (by omega) h12
        rw [hev]
        by_cases hpd : p = fin3 (m / 3)
        · subst hpd; simpa using hih
        · simpa [hpd] using hih
      · have hev : viewEvent v (3 + m) = .tetra .stutter := viewEvent_stutter_at (by omega) hbad
        rw [hev]; simpa using hih
  refine ⟨?_, hview_v, ?_, ?_⟩
  · have hpve : prevVE (v + 1) = prevVE v := prevVE_succ_of_bad hv hbad
    have hu := huntouched 70 (by decide) le_rfl
    refine ⟨fun p hp ↦ (hpers 70 le_rfl p hp).1, fun p hp ↦ (hpers 70 le_rfl p hp).2.1,
      fun p hp ↦ (hpers 70 le_rfl p hp).2.2.1, fun p hp ↦ (hpers 70 le_rfl p hp).2.2.2.1,
      fun p hp ↦ by rw [Nat.add_sub_cancel]; exact hview_v 70 (by decide) le_rfl p hp,
      fun _ hne ↦ by rw [Nat.add_sub_cancel] at hne; exact absurd hbad hne,
      fun p hp ↦ by rw [hpve]; exact (hu p hp).2.2.2.2.2.2.1,
      fun p hp ↦ (hu p hp).2.2.2.2.2.2.2.1,
      fun p hp ↦ by rw [hpve]; exact (hu p hp).2.2.2.2.2.2.2.2.1,
      fun p hp ↦ (hu p hp).2.2.2.2.2.2.2.2.2.1,
      fun p hp ↦ by rw [hpve]; exact (hu p hp).2.2.2.2.2.2.2.2.2.2.1,
      fun p hp ↦ by rw [hpve]; exact (hu p hp).2.2.2.2.2.2.2.2.2.2.2,
      fun p hp ↦ (hpers 70 le_rfl p hp).2.2.2.2.2,
      fun p hp q ↦ ?_, fun _ _ p hp q ↦ ?_,
      fun p hp ↦ (hpers 70 le_rfl p hp).2.2.2.2.1⟩
    · have hup := hu p hp; have hlt := hinv.rcvd_lt p hp q
      refine ⟨fun m hm ↦ Nat.lt_succ_of_lt (hlt.1 m (by rwa [← hup.1])),
        fun m hm ↦ ?_,
        fun m hm ↦ Nat.lt_succ_of_lt (hlt.2.2.1 m (by rwa [← hup.2.1])),
        fun m hm ↦ Nat.lt_succ_of_lt (hlt.2.2.2.1 m (by rwa [← hup.2.2.1])),
        fun m hm ↦ Nat.lt_succ_of_lt (hlt.2.2.2.2.1 m (by rwa [← hup.2.2.2.1])),
        fun m hm ↦ Nat.lt_succ_of_lt (hlt.2.2.2.2.2.1 m (by rwa [← hup.2.2.2.2.1])),
        fun m hm ↦ Nat.lt_succ_of_lt (hlt.2.2.2.2.2.2 m (by rwa [← hup.2.2.2.2.2.1]))⟩
      by_cases hq3 : q = 3
      · subst hq3; rw [(hpers 70 le_rfl p hp).2.2.2.2.2.2.1] at hm; cases hm
      · rw [(hprf_touch p hp q hq3).2 70 (by
          rcases witness_fin4_cases p hp with rfl | rfl | rfl <;>
          rcases witness_fin4_cases q hq3 with rfl | rfl | rfl <;> omega) le_rfl] at hm
        cases hm; exact Nat.lt_succ_self v
    · have hup := hu p hp; have hlt := hinv.rcvd_lt p hp q; rw [Nat.add_sub_cancel]
      exact ⟨fun m hm ↦ hlt.2.2.2.1 m (by rwa [← hup.2.2.1]),
        fun m hm ↦ hlt.2.2.2.2.1 m (by rwa [← hup.2.2.2.1]),
        fun m hm ↦ hlt.2.2.2.2.2.1 m (by rwa [← hup.2.2.2.2.1]),
        fun m hm ↦ hlt.2.2.2.2.2.2 m (by rwa [← hup.2.2.2.2.2.1])⟩
  · intro r hr
    by_cases h12 : r < 12
    · exact hstep_lt12 r h12
    · have hev : viewEvent v r = .tetra .stutter := viewEvent_stutter_at (by omega) hbad
      rw [hrun_succ, hev]; rfl
  · intro r hr p hp
    obtain ⟨h1, h2, h3, h4⟩ := hno_v0_unlock r hr p hp
    refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      by_cases h2' : r < 2
      · have hp2 := hprompt_lt2 r h2' p hp
        first | (intro x hx; exact absurd hx (hp2.1 x)) |
          (intro x hx; exact absurd hx (hp2.2.1 x)) |
          (intro x hx; exact absurd hx (hp2.2.2.1 x)) |
          (intro x hx; exact absurd hx (hp2.2.2.2.1 x)) |
          (intro x hx; exact absurd hx (hp2.2.2.2.2.1 x)) |
          (intro x hx; exact absurd hx (hp2.2.2.2.2.2 x))
      · have hu := huntouched (r + 1) (by omega) (by omega) p hp
        have hvw := hview_v (r + 1) (by omega) (by omega) p hp
        have hr3 := (hpers (r + 1) (by omega) p hp).2.2.2.2.2
        have hlt := hinv.rcvd_lt p hp
        intro x hx
        first
        | (have hL3 : witnessLeader v = 3 := by rw [witnessLeader_eq]; simp [hbad]
           exact False.elim (hp (by rw [hx.2.2.2.1, hvw, hL3])))
        | (have hm := hx.2.2.2.2.2.1; rw [hvw, hu.2.1] at hm
           exact absurd ((hlt (witnessLeader v)).2.2.1 _ hm) (Nat.lt_irrefl v))
        | (rcases hx with ⟨_, _, Q, hQ, hQv⟩
           have h3' : (3 : Fin 4) ∉ Q := fun h3' ↦ by
             have := hQv 3 h3'; rw [hr3.2.2.2.1] at this; cases this
           have h2q := hQv 2 (witness_quorum_has_two hQ h3'); rw [hvw, hu.2.2.1] at h2q
           exact absurd ((hlt 2).2.2.2.1 _ h2q) (Nat.lt_irrefl v))
        | (rcases hx with ⟨_, _, Q, hQ, hQv⟩
           have h3' : (3 : Fin 4) ∉ Q := fun h3' ↦ by
             have := hQv 3 h3'; rw [hr3.2.2.2.2.1] at this; cases this
           have h2q := hQv 2 (witness_quorum_has_two hQ h3'); rw [hvw, hu.2.2.2.1] at h2q
           exact absurd ((hlt 2).2.2.2.2.1 _ h2q) (Nat.lt_irrefl v))
        | (rcases hx with ⟨_, _, Q, hQ, hQv⟩
           have h3' : (3 : Fin 4) ∉ Q := fun h3' ↦ by
             have := hQv 3 h3'; rw [hr3.2.2.2.2.2.1] at this; cases this
           have h2q := hQv 2 (witness_quorum_has_two hQ h3'); rw [hvw, hu.2.2.2.2.1] at h2q
           exact absurd ((hlt 2).2.2.2.2.2.1 _ h2q) (Nat.lt_irrefl v))
        | (rcases hx with ⟨_, _, Q, hQ, hQv⟩
           have h3' : (3 : Fin 4) ∉ Q := fun h3' ↦ by
             have := hQv 3 h3'; rw [hr3.2.2.2.2.2.2] at this; cases this
           have h2q := hQv 2 (witness_quorum_has_two hQ h3'); rw [hvw, hu.2.2.2.2.2.1] at h2q
           exact absurd ((hlt 2).2.2.2.2.2.2 _ h2q) (Nat.lt_irrefl v))

/-- Single-touch characterizations of all 12 TetraBFT fields during a good view (`v % 4 ≠ 3`). -/
private structure ViewBlockGoodTouches (initL : Fin 4) (v : ℕ)
    (s₀ : Fin 4 → FastProcState (Fin 4) Bool) : Prop where
  sug_touch : ∀ p : Fin 4, p ≠ 3 → ∀ s : Fin 4, s ≠ 3 →
    (p ≠ witnessLeader v → ∀ r ≤ 70,
      (viewRun initL v s₀ r p).tetra.rcvdSuggest s = (s₀ p).tetra.rcvdSuggest s) ∧
    (p = witnessLeader v →
      (∀ r ≤ 12 + s.val,
        (viewRun initL v s₀ r p).tetra.rcvdSuggest s = (s₀ p).tetra.rcvdSuggest s) ∧
      (∀ r, 12 + s.val < r → r ≤ 70 →
        (viewRun initL v s₀ r p).tetra.rcvdSuggest s = some ⟨v, prevVE v, none, prevVE v⟩))
  prop_flag : ∀ p : Fin 4, p ≠ 3 →
    (∀ r, 3 ≤ r → r ≤ 15 → (viewRun initL v s₀ r p).tetra.proposed = false) ∧
    (∀ r, 16 ≤ r → r ≤ 70 → (viewRun initL v s₀ r p).tetra.proposed = (p == witnessLeader v))
  prp_touch : ∀ p : Fin 4, p ≠ 3 →
    (∀ r ≤ 16 + 2 * p.val,
      (viewRun initL v s₀ r p).tetra.rcvdPropose (witnessLeader v) =
        (s₀ p).tetra.rcvdPropose (witnessLeader v)) ∧
    (∀ r, 16 + 2 * p.val < r → r ≤ 70 →
      (viewRun initL v s₀ r p).tetra.rcvdPropose (witnessLeader v) = some ⟨v, true⟩) ∧
    (∀ s : Fin 4, s ≠ witnessLeader v → ∀ r ≤ 70,
      (viewRun initL v s₀ r p).tetra.rcvdPropose s = (s₀ p).tetra.rcvdPropose s)
  v1_touch : ∀ p : Fin 4, p ≠ 3 →
    (∀ r, 3 ≤ r → r ≤ 17 + 2 * p.val → (viewRun initL v s₀ r p).tetra.voted = false) ∧
    (∀ r, 17 + 2 * p.val < r → r ≤ 70 → (viewRun initL v s₀ r p).tetra.voted = true ∧
      (viewRun initL v s₀ r p).tetra.v1 = some ⟨v, true⟩ ∧
      (viewRun initL v s₀ r p).tetra.prevV1 = none)
  rv1_touch : ∀ p : Fin 4, p ≠ 3 → ∀ s : Fin 4, s ≠ 3 →
    (∀ r ≤ 22 + 4 * p.val + s.val,
      (viewRun initL v s₀ r p).tetra.rcvdVote1 s = (s₀ p).tetra.rcvdVote1 s) ∧
    (∀ r, 22 + 4 * p.val + s.val < r → r ≤ 70 →
      (viewRun initL v s₀ r p).tetra.rcvdVote1 s = some ⟨v, true⟩)
  rv2_touch : ∀ p : Fin 4, p ≠ 3 → ∀ s : Fin 4, s ≠ 3 →
    (∀ r ≤ 34 + 4 * p.val + s.val,
      (viewRun initL v s₀ r p).tetra.rcvdVote2 s = (s₀ p).tetra.rcvdVote2 s) ∧
    (∀ r, 34 + 4 * p.val + s.val < r → r ≤ 70 →
      (viewRun initL v s₀ r p).tetra.rcvdVote2 s = some ⟨v, true⟩)
  rv3_touch : ∀ p : Fin 4, p ≠ 3 → ∀ s : Fin 4, s ≠ 3 →
    (∀ r ≤ 46 + 4 * p.val + s.val,
      (viewRun initL v s₀ r p).tetra.rcvdVote3 s = (s₀ p).tetra.rcvdVote3 s) ∧
    (∀ r, 46 + 4 * p.val + s.val < r → r ≤ 70 →
      (viewRun initL v s₀ r p).tetra.rcvdVote3 s = some ⟨v, true⟩)
  rv4_touch : ∀ p : Fin 4, p ≠ 3 → ∀ s : Fin 4, s ≠ 3 →
    (∀ r ≤ 58 + 4 * p.val + s.val,
      (viewRun initL v s₀ r p).tetra.rcvdVote4 s = (s₀ p).tetra.rcvdVote4 s) ∧
    (∀ r, 58 + 4 * p.val + s.val < r → r ≤ 70 →
      (viewRun initL v s₀ r p).tetra.rcvdVote4 s = some ⟨v, true⟩)
  v2_touch : ∀ p : Fin 4, p ≠ 3 →
    (∀ r, 3 ≤ r → r ≤ 25 + 4 * p.val → (viewRun initL v s₀ r p).tetra.sentVote2 = false) ∧
    (∀ r, 25 + 4 * p.val < r → r ≤ 70 → (viewRun initL v s₀ r p).tetra.sentVote2 = true ∧
      (viewRun initL v s₀ r p).tetra.v2 = some ⟨v, true⟩ ∧
      (viewRun initL v s₀ r p).tetra.prevV2 = none)
  v3_touch : ∀ p : Fin 4, p ≠ 3 →
    (∀ r, 3 ≤ r → r ≤ 37 + 4 * p.val → (viewRun initL v s₀ r p).tetra.sentVote3 = false) ∧
    (∀ r, 37 + 4 * p.val < r → r ≤ 70 → (viewRun initL v s₀ r p).tetra.sentVote3 = true ∧
      (viewRun initL v s₀ r p).tetra.v3 = some ⟨v, true⟩)
  v4_touch : ∀ p : Fin 4, p ≠ 3 →
    (∀ r, 3 ≤ r → r ≤ 49 + 4 * p.val → (viewRun initL v s₀ r p).tetra.sentVote4 = false) ∧
    (∀ r, 49 + 4 * p.val < r → r ≤ 70 → (viewRun initL v s₀ r p).tetra.sentVote4 = true ∧
      (viewRun initL v s₀ r p).tetra.v4 = some ⟨v, true⟩)
  dec_touch : ∀ p : Fin 4, p ≠ 3 →
    (∀ r, 3 ≤ r → r ≤ 61 + 4 * p.val → (viewRun initL v s₀ r p).tetra.decidedInView = false) ∧
    (∀ r, 61 + 4 * p.val < r → r ≤ 70 → (viewRun initL v s₀ r p).tetra.decidedInView = true)

private theorem mk_viewBlockGoodTouches {initL : Fin 4} {locked : Bool} {v : ℕ}
    {s₀ : Fin 4 → FastProcState (Fin 4) Bool} (hinv : ViewStartInv locked v s₀)
    (hbad : v % 4 ≠ 3) (hc : ViewBlockCommon initL locked v s₀) :
    ViewBlockGoodTouches initL v s₀ := by
  rcases hc with ⟨_, hrun3, hno_nv, hview_v, _, _, _, _⟩
  set run := viewRun initL v s₀
  have hrun_succ : ∀ r, run (r + 1) = applyFastEvent initL (run r) (viewEvent v r) := fun _ ↦ rfl
  let sugPl : SuggestPayload Bool := ⟨v, prevVE v, none, prevVE v⟩
  set L := witnessLeader v
  have hL3 : L ≠ 3 := by
    rw [show L = witnessLeader v from rfl, witnessLeader_eq]; simp [Fin.ext_iff]; omega
  -- 1. `rcvdSuggest`
  have hsug_touch : ∀ p : Fin 4, p ≠ 3 → ∀ s : Fin 4, s ≠ 3 →
      (p ≠ L → ∀ r ≤ 70, (run r p).tetra.rcvdSuggest s = (s₀ p).tetra.rcvdSuggest s) ∧
      (p = L → (∀ r ≤ 12 + s.val, (run r p).tetra.rcvdSuggest s = (s₀ p).tetra.rcvdSuggest s) ∧
        (∀ r, 12 + s.val < r → r ≤ 70 → (run r p).tetra.rcvdSuggest s = some sugPl)) := by
    intro p hp s hs
    have hneq : ∀ k < 70, ¬ (p = L ∧ k = 12 + s.val) →
        (run (k + 1) p).tetra.rcvdSuggest s = (run k p).tetra.rcvdSuggest s := by
      intro k hk hne; rw [hrun_succ]
      apply applyFastEvent_rcvd_eq (·.rcvdSuggest)
        ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
          fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
      intro env hev hdst
      rcases viewEvent_cases v k with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h1, h2, _, h⟩ |
        ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
        ⟨_, _, _, h⟩
      all_goals rw [h] at hev
      all_goals cases hev
      all_goals try (simp; done)
      dsimp only at hdst
      have hns : s ≠ fin3 (k - 12) := by
        intro hEq; apply hne; refine ⟨hdst.symm, ?_⟩
        have hsv : s.val = k - 12 := by rw [hEq]; exact fin3_val_of_lt (by omega)
        omega
      simp [hns]
    refine ⟨fun hpL r hr ↦ run_const_range run (fun st ↦ st.tetra.rcvdSuggest s) p (Nat.zero_le r)
        (fun k _ hk ↦ hneq k (by omega) (fun h ↦ hpL h.1)), fun hpL ↦ ?_⟩
    subst hpL
    have hpre : ∀ r ≤ 12 + s.val, (run r L).tetra.rcvdSuggest s = (s₀ L).tetra.rcvdSuggest s :=
      fun r hr ↦ run_const_range run (fun st ↦ st.tetra.rcvdSuggest s) L (Nat.zero_le r)
        (fun k _ hk ↦ hneq k (by rcases witness_fin4_cases s hs with rfl | rfl | rfl <;> omega)
          (by omega))
    have hat : (run (12 + s.val + 1) L).tetra.rcvdSuggest s = some sugPl := by
      have hsv : s.val < 3 := by rcases witness_fin4_cases s hs with rfl | rfl | rfl <;> decide
      have hev : viewEvent v (12 + s.val) = .tetra (.deliver ⟨s, L, .suggest sugPl⟩) := by
        have := viewEvent_suggest_at hbad hsv; rwa [fin3_of_val hs] at this
      rw [hrun_succ, hev]; simp only [applyFastEvent_tetra_deliver, Function.update_self,
        FastProcState.receiveTetra_tetra, TetraProcState.receiveMsg_suggest]
      rw [hpre _ le_rfl]
      exact updateByView_eq_some_of_lt _ (fun old hold ↦ (hinv.rcvd_lt L hL3 s).1 old hold)
    exact ⟨hpre, fun r hr1' hr2' ↦ by
      rw [run_const_range run (fun st ↦ st.tetra.rcvdSuggest s) L (a := 12 + s.val + 1)
        (by omega) (fun k hk1 hk2 ↦ hneq k (by omega) (by omega)), hat]⟩
  -- 2. `proposed`
  have hprop_flag : ∀ p : Fin 4, p ≠ 3 →
      (∀ r, 3 ≤ r → r ≤ 15 → (run r p).tetra.proposed = false) ∧
      (∀ r, 16 ≤ r → r ≤ 70 → (run r p).tetra.proposed = (p == L)) := by
    intro p hp
    have hneq : ∀ k, 3 ≤ k → k < 70 → k ≠ 15 →
        (run (k + 1) p).tetra.proposed = (run k p).tetra.proposed := fun k hk1 _ hne ↦ by
      rw [hrun_succ]; apply applyFastEvent_proposed_eq (hno_nv k hk1 p)
      intro x hev
      rcases viewEvent_cases v k with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨h1, _, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
      all_goals rw [h] at hev
      all_goals cases hev
      omega
    have hpre : ∀ r, 3 ≤ r → r ≤ 15 → (run r p).tetra.proposed = false := fun r h1 h2 ↦ by
      rw [run_const_range run (fun st ↦ st.tetra.proposed) p h1
        (fun k hk1 hk2 ↦ hneq k hk1 (by omega) (by omega)), hrun3 p hp]; rfl
    have h16 : (run 16 p).tetra.proposed = (p == L) := by
      have hev : viewEvent v 15 = .tetra (.propose L true) := viewEvent_propose_at hbad
      rw [show (16 : ℕ) = 15 + 1 from rfl, hrun_succ 15, hev]
      by_cases hpL : p = L
      · subst hpL; simp
      · simp [hpL, hpre 15 (by omega) le_rfl]
    exact ⟨hpre, fun r h1 h2 ↦ by
      rw [run_const_range run (fun st ↦ st.tetra.proposed) p h1
        (fun k hk1 hk2 ↦ hneq k (by omega) (by omega) (by omega)), h16]⟩
  -- 3. `rcvdPropose`
  have hprp_touch : ∀ p : Fin 4, p ≠ 3 →
      (∀ r ≤ 16 + 2 * p.val, (run r p).tetra.rcvdPropose L = (s₀ p).tetra.rcvdPropose L) ∧
      (∀ r, 16 + 2 * p.val < r → r ≤ 70 → (run r p).tetra.rcvdPropose L = some ⟨v, true⟩) ∧
      (∀ s : Fin 4, s ≠ L → ∀ r ≤ 70,
        (run r p).tetra.rcvdPropose s = (s₀ p).tetra.rcvdPropose s) := by
    intro p hp
    have hneq : ∀ (s : Fin 4) k, k < 70 → ¬ (s = L ∧ k = 16 + 2 * p.val) →
        (run (k + 1) p).tetra.rcvdPropose s = (run k p).tetra.rcvdPropose s := by
      intro s k hk hne; rw [hrun_succ]
      apply applyFastEvent_rcvd_eq (·.rcvdPropose)
        ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
          fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
      intro env hev hdst
      rcases viewEvent_cases v k with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
        ⟨h1, h2, _, hev2, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
        ⟨_, _, _, h⟩
      all_goals rw [h] at hev
      all_goals cases hev
      all_goals try (simp; done)
      dsimp only at hdst
      have hns : s ≠ L := by
        intro hEq; apply hne; refine ⟨hEq, ?_⟩
        have hpv : p.val = (k - 16) / 2 := by rw [← hdst]; exact fin3_val_of_lt (by omega)
        omega
      simp [show s ≠ witnessLeader v from hns]
    have hpre : ∀ r ≤ 16 + 2 * p.val,
        (run r p).tetra.rcvdPropose L = (s₀ p).tetra.rcvdPropose L := fun r hr ↦
      run_const_range run (fun st ↦ st.tetra.rcvdPropose L) p (Nat.zero_le r)
        (fun k _ hk ↦ hneq L k (by rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> omega)
          (by omega))
    have hat : (run (16 + 2 * p.val + 1) p).tetra.rcvdPropose L = some ⟨v, true⟩ := by
      have hev : viewEvent v (16 + 2 * p.val) = .tetra (.deliver ⟨L, p, .propose ⟨v, true⟩⟩) :=
        viewEvent_deliver_propose hbad hp
      rw [hrun_succ, hev]; simp only [applyFastEvent_tetra_deliver, Function.update_self,
        FastProcState.receiveTetra_tetra, TetraProcState.receiveMsg_propose]
      rw [hpre _ le_rfl]
      exact updateByView_eq_some_of_lt _ (fun old hold ↦ (hinv.rcvd_lt p hp L).2.2.1 old hold)
    exact ⟨hpre,
      fun r hr1' hr2' ↦ by
        rw [run_const_range run (fun st ↦ st.tetra.rcvdPropose L) p (a := 16 + 2 * p.val + 1)
          (by omega) (fun k hk1 hk2 ↦ hneq L k (by omega) (by omega)), hat],
      fun s hs r hr ↦ run_const_range run (fun st ↦ st.tetra.rcvdPropose s) p (Nat.zero_le r)
        (fun k _ hk ↦ hneq s k (by omega) (fun h ↦ hs h.1))⟩
  -- 4. `voted` / `v1` / `prevV1`
  have hv1_touch : ∀ p : Fin 4, p ≠ 3 →
      (∀ r, 3 ≤ r → r ≤ 17 + 2 * p.val → (run r p).tetra.voted = false) ∧
      (∀ r, 17 + 2 * p.val < r → r ≤ 70 → (run r p).tetra.voted = true ∧
        (run r p).tetra.v1 = some ⟨v, true⟩ ∧ (run r p).tetra.prevV1 = none) := by
    intro p hp
    have hneq : ∀ k, 3 ≤ k → k < 70 → k ≠ 17 + 2 * p.val →
        (run (k + 1) p).tetra.voted = (run k p).tetra.voted ∧
        (run (k + 1) p).tetra.v1 = (run k p).tetra.v1 ∧
        (run (k + 1) p).tetra.prevV1 = (run k p).tetra.prevV1 := fun k hk1 _ hne ↦ by
      rw [hrun_succ]; apply applyFastEvent_v1_eq (hno_nv k hk1 p)
      intro x hev
      rcases viewEvent_cases v k with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨h1, h2, _, hodd, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
        ⟨_, _, _, h⟩
      all_goals rw [h] at hev
      all_goals cases hev
      have hpv : (fin3 ((k - 16) / 2)).val = (k - 16) / 2 := fin3_val_of_lt (by omega)
      rw [hpv] at hne; omega
    have hpre_v : ∀ r, 3 ≤ r → r ≤ 17 + 2 * p.val → (run r p).tetra.voted = false := by
      intro r h1 h2
      rw [run_const_range run (fun st ↦ st.tetra.voted) p h1
        (fun k hk1 hk2 ↦ (hneq k hk1 (by
          rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> omega)
          (by omega)).1), hrun3 p hp]; rfl
    have hpre_v1 : (run (17 + 2 * p.val) p).tetra.v1 = prevVE v ∧
        (run (17 + 2 * p.val) p).tetra.prevV1 = none :=
      ⟨by rw [run_const_range run (fun st ↦ st.tetra.v1) p (a := 3) (by omega)
          (fun k hk1 hk2 ↦ (hneq k hk1 (by
            rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> omega)
            (by omega)).2.1), hrun3 p hp]; exact hinv.v1_eq p hp,
       by rw [run_const_range run (fun st ↦ st.tetra.prevV1) p (a := 3) (by omega)
          (fun k hk1 hk2 ↦ (hneq k hk1 (by
            rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> omega)
            (by omega)).2.2), hrun3 p hp]; exact hinv.prevV1_eq p hp⟩
    have hat : (run (17 + 2 * p.val + 1) p).tetra.voted = true ∧
        (run (17 + 2 * p.val + 1) p).tetra.v1 = some ⟨v, true⟩ ∧
        (run (17 + 2 * p.val + 1) p).tetra.prevV1 = none := by
      have hev : viewEvent v (17 + 2 * p.val) = .tetra (.vote1 p true) :=
        viewEvent_vote1_at hbad hp
      have hvw := hview_v (17 + 2 * p.val) (by omega)
        (by rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> omega) p hp
      rw [hrun_succ, hev]
      simp [hvw, hpre_v1.1, hpre_v1.2, updatePrevVote_true_eq_none]
    exact ⟨hpre_v, fun r hr1' hr2' ↦
      ⟨by rw [run_const_range run (fun st ↦ st.tetra.voted) p (a := 17 + 2 * p.val + 1) (by omega)
          (fun k hk1 hk2 ↦ (hneq k (by omega) (by omega) (by omega)).1), hat.1],
       by rw [run_const_range run (fun st ↦ st.tetra.v1) p (a := 17 + 2 * p.val + 1) (by omega)
          (fun k hk1 hk2 ↦ (hneq k (by omega) (by omega) (by omega)).2.1), hat.2.1],
       by rw [run_const_range run (fun st ↦ st.tetra.prevV1) p (a := 17 + 2 * p.val + 1)
          (by omega) (fun k hk1 hk2 ↦ (hneq k (by omega) (by omega) (by omega)).2.2), hat.2.2]⟩⟩
  -- 5. `rcvdVote1..4`
  have h4buf : ∀ (baseR : ℕ)
      (field : TetraProcState (Fin 4) Bool → Fin 4 → Option (VoteEntry Bool)),
      (baseR = 22 ∨ baseR = 34 ∨ baseR = 46 ∨ baseR = 58) →
      ∀ p : Fin 4, p ≠ 3 → ∀ s : Fin 4, s ≠ 3 →
      (∀ k < 70, k ≠ baseR + 4 * p.val + s.val →
        field (run (k + 1) p).tetra s = field (run k p).tetra s) →
      (∀ old, field (s₀ p).tetra s = some old → old.view < v) →
      (field (run (baseR + 4 * p.val + s.val + 1) p).tetra s =
        updateByView VoteEntry.view
          (field (run (baseR + 4 * p.val + s.val) p).tetra s) ⟨v, true⟩) →
      (∀ r ≤ baseR + 4 * p.val + s.val, field (run r p).tetra s = field (s₀ p).tetra s) ∧
      (∀ r, baseR + 4 * p.val + s.val < r → r ≤ 70 →
        field (run r p).tetra s = some ⟨v, true⟩) := by
    intro baseR field hbase p hp s hs hneq hlt hupd
    have hpre : ∀ r ≤ baseR + 4 * p.val + s.val, field (run r p).tetra s = field (s₀ p).tetra s :=
      fun r hr ↦ run_const_range run (fun st ↦ field st.tetra s) p (Nat.zero_le r)
        (fun k _ hk ↦ hneq k (by rcases hbase with rfl | rfl | rfl | rfl <;>
          rcases witness_fin4_cases p hp with rfl | rfl | rfl <;>
          rcases witness_fin4_cases s hs with rfl | rfl | rfl <;> omega) (by omega))
    have hat : field (run (baseR + 4 * p.val + s.val + 1) p).tetra s = some ⟨v, true⟩ := by
      rw [hupd, hpre _ le_rfl]; exact updateByView_eq_some_of_lt _ hlt
    exact ⟨hpre, fun r hr1' hr2' ↦ by
      rw [run_const_range run (fun st ↦ field st.tetra s) p
        (a := baseR + 4 * p.val + s.val + 1) (by omega)
        (fun k hk1 hk2 ↦ hneq k (by omega) (by omega)), hat]⟩
  have hrv1_touch : ∀ p : Fin 4, p ≠ 3 → ∀ s : Fin 4, s ≠ 3 →
      (∀ r ≤ 22 + 4 * p.val + s.val, (run r p).tetra.rcvdVote1 s = (s₀ p).tetra.rcvdVote1 s) ∧
      (∀ r, 22 + 4 * p.val + s.val < r → r ≤ 70 →
        (run r p).tetra.rcvdVote1 s = some ⟨v, true⟩) := by
    intro p hp s hs
    refine h4buf 22 (·.rcvdVote1) (Or.inl rfl) p hp s hs ?_ (hinv.rcvd_lt p hp s).2.2.2.1 ?_
    · intro k hk hne; rw [hrun_succ]
      apply applyFastEvent_rcvd_eq (·.rcvdVote1)
        ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
          fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
      intro env hev hdst
      rcases viewEvent_cases v k with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨h1, h2, _, hrem, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
        ⟨_, _, _, h⟩
      all_goals rw [h] at hev
      all_goals cases hev
      all_goals try (simp; done)
      dsimp only at hdst
      have hns : s ≠ fin3 ((k - 22) % 4) := by
        intro hEq; apply hne
        have hpv : p.val = (k - 22) / 4 := by rw [← hdst]; exact fin3_val_of_lt (by omega)
        have hsv : s.val = (k - 22) % 4 := by rw [hEq]; exact fin3_val_of_lt (by omega)
        omega
      simp [hns]
    · have hev : viewEvent v (22 + 4 * p.val + s.val) =
          .tetra (.deliver ⟨s, p, .vote1 ⟨v, true⟩⟩) := viewEvent_deliver_vote1 hbad hp hs
      rw [hrun_succ, hev]; simp
  have hrv2_touch : ∀ p : Fin 4, p ≠ 3 → ∀ s : Fin 4, s ≠ 3 →
      (∀ r ≤ 34 + 4 * p.val + s.val, (run r p).tetra.rcvdVote2 s = (s₀ p).tetra.rcvdVote2 s) ∧
      (∀ r, 34 + 4 * p.val + s.val < r → r ≤ 70 →
        (run r p).tetra.rcvdVote2 s = some ⟨v, true⟩) := by
    intro p hp s hs
    refine h4buf 34 (·.rcvdVote2) (Or.inr (Or.inl rfl)) p hp s hs ?_
      (hinv.rcvd_lt p hp s).2.2.2.2.1 ?_
    · intro k hk hne; rw [hrun_succ]
      apply applyFastEvent_rcvd_eq (·.rcvdVote2)
        ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
          fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
      intro env hev hdst
      rcases viewEvent_cases v k with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨h1, h2, _, hrem, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
      all_goals rw [h] at hev
      all_goals cases hev
      all_goals try (simp; done)
      dsimp only at hdst
      have hns : s ≠ fin3 ((k - 34) % 4) := by
        intro hEq; apply hne
        have hpv : p.val = (k - 34) / 4 := by rw [← hdst]; exact fin3_val_of_lt (by omega)
        have hsv : s.val = (k - 34) % 4 := by rw [hEq]; exact fin3_val_of_lt (by omega)
        omega
      simp [hns]
    · have hev : viewEvent v (34 + 4 * p.val + s.val) =
          .tetra (.deliver ⟨s, p, .vote2 ⟨v, true⟩⟩) := viewEvent_deliver_vote2 hbad hp hs
      rw [hrun_succ, hev]; simp
  have hrv3_touch : ∀ p : Fin 4, p ≠ 3 → ∀ s : Fin 4, s ≠ 3 →
      (∀ r ≤ 46 + 4 * p.val + s.val, (run r p).tetra.rcvdVote3 s = (s₀ p).tetra.rcvdVote3 s) ∧
      (∀ r, 46 + 4 * p.val + s.val < r → r ≤ 70 →
        (run r p).tetra.rcvdVote3 s = some ⟨v, true⟩) := by
    intro p hp s hs
    refine h4buf 46 (·.rcvdVote3) (Or.inr (Or.inr (Or.inl rfl))) p hp s hs ?_
      (hinv.rcvd_lt p hp s).2.2.2.2.2.1 ?_
    · intro k hk hne; rw [hrun_succ]
      apply applyFastEvent_rcvd_eq (·.rcvdVote3)
        ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
          fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
      intro env hev hdst
      rcases viewEvent_cases v k with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨h1, h2, _, hrem, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
      all_goals rw [h] at hev
      all_goals cases hev
      all_goals try (simp; done)
      dsimp only at hdst
      have hns : s ≠ fin3 ((k - 46) % 4) := by
        intro hEq; apply hne
        have hpv : p.val = (k - 46) / 4 := by rw [← hdst]; exact fin3_val_of_lt (by omega)
        have hsv : s.val = (k - 46) % 4 := by rw [hEq]; exact fin3_val_of_lt (by omega)
        omega
      simp [hns]
    · have hev : viewEvent v (46 + 4 * p.val + s.val) =
          .tetra (.deliver ⟨s, p, .vote3 ⟨v, true⟩⟩) := viewEvent_deliver_vote3 hbad hp hs
      rw [hrun_succ, hev]; simp
  have hrv4_touch : ∀ p : Fin 4, p ≠ 3 → ∀ s : Fin 4, s ≠ 3 →
      (∀ r ≤ 58 + 4 * p.val + s.val, (run r p).tetra.rcvdVote4 s = (s₀ p).tetra.rcvdVote4 s) ∧
      (∀ r, 58 + 4 * p.val + s.val < r → r ≤ 70 →
        (run r p).tetra.rcvdVote4 s = some ⟨v, true⟩) := by
    intro p hp s hs
    refine h4buf 58 (·.rcvdVote4) (Or.inr (Or.inr (Or.inr rfl))) p hp s hs ?_
      (hinv.rcvd_lt p hp s).2.2.2.2.2.2 ?_
    · intro k hk hne; rw [hrun_succ]
      apply applyFastEvent_rcvd_eq (·.rcvdVote4)
        ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
          fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
      intro env hev hdst
      rcases viewEvent_cases v k with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨h1, _, hrem, h⟩ | ⟨_, _, _, h⟩
      all_goals rw [h] at hev
      all_goals cases hev
      all_goals try (simp; done)
      dsimp only at hdst
      have hns : s ≠ fin3 ((k - 58) % 4) := by
        intro hEq; apply hne
        have hpv : p.val = (k - 58) / 4 := by rw [← hdst]; exact fin3_val_of_lt (by omega)
        have hsv : s.val = (k - 58) % 4 := by rw [hEq]; exact fin3_val_of_lt (by omega)
        omega
      simp [hns]
    · have hev : viewEvent v (58 + 4 * p.val + s.val) =
          .tetra (.deliver ⟨s, p, .vote4 ⟨v, true⟩⟩) := viewEvent_deliver_vote4 hbad hp hs
      rw [hrun_succ, hev]; simp
  -- 6. `sentVote2..4`, `v2..4`, `decidedInView`
  have hv2_touch : ∀ p : Fin 4, p ≠ 3 →
      (∀ r, 3 ≤ r → r ≤ 25 + 4 * p.val → (run r p).tetra.sentVote2 = false) ∧
      (∀ r, 25 + 4 * p.val < r → r ≤ 70 → (run r p).tetra.sentVote2 = true ∧
        (run r p).tetra.v2 = some ⟨v, true⟩ ∧ (run r p).tetra.prevV2 = none) := by
    intro p hp
    have hneq : ∀ k, 3 ≤ k → k < 70 → k ≠ 25 + 4 * p.val →
        (run (k + 1) p).tetra.sentVote2 = (run k p).tetra.sentVote2 ∧
        (run (k + 1) p).tetra.v2 = (run k p).tetra.v2 ∧
        (run (k + 1) p).tetra.prevV2 = (run k p).tetra.prevV2 := fun k hk1 _ hne ↦ by
      rw [hrun_succ]; apply applyFastEvent_v2_eq (hno_nv k hk1 p)
      intro x hev
      rcases viewEvent_cases v k with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨h1, h2, _, hrem, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
        ⟨_, _, _, h⟩
      all_goals rw [h] at hev
      all_goals cases hev
      have hpv : (fin3 ((k - 22) / 4)).val = (k - 22) / 4 := fin3_val_of_lt (by omega)
      rw [hpv] at hne; omega
    have hpre : ∀ r, 3 ≤ r → r ≤ 25 + 4 * p.val → (run r p).tetra.sentVote2 = false := by
      intro r h1 h2
      rw [run_const_range run (fun st ↦ st.tetra.sentVote2) p h1
        (fun k hk1 hk2 ↦ (hneq k hk1 (by
          rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> omega)
          (by omega)).1), hrun3 p hp]; rfl
    have hpre_v2 : (run (25 + 4 * p.val) p).tetra.v2 = prevVE v ∧
        (run (25 + 4 * p.val) p).tetra.prevV2 = none :=
      ⟨by rw [run_const_range run (fun st ↦ st.tetra.v2) p (a := 3) (by omega)
          (fun k hk1 hk2 ↦ (hneq k hk1 (by
            rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> omega)
            (by omega)).2.1), hrun3 p hp]; exact hinv.v2_eq p hp,
       by rw [run_const_range run (fun st ↦ st.tetra.prevV2) p (a := 3) (by omega)
          (fun k hk1 hk2 ↦ (hneq k hk1 (by
            rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> omega)
            (by omega)).2.2), hrun3 p hp]; exact hinv.prevV2_eq p hp⟩
    have hat : (run (25 + 4 * p.val + 1) p).tetra.sentVote2 = true ∧
        (run (25 + 4 * p.val + 1) p).tetra.v2 = some ⟨v, true⟩ ∧
        (run (25 + 4 * p.val + 1) p).tetra.prevV2 = none := by
      have hev : viewEvent v (25 + 4 * p.val) = .tetra (.vote2 p true) :=
        viewEvent_vote2_at hbad hp
      have hvw := hview_v (25 + 4 * p.val) (by omega)
        (by rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> omega) p hp
      rw [hrun_succ, hev]
      simp [hvw, hpre_v2.1, hpre_v2.2, updatePrevVote_true_eq_none]
    exact ⟨hpre, fun r hr1' hr2' ↦
      ⟨by rw [run_const_range run (fun st ↦ st.tetra.sentVote2) p (a := 25 + 4 * p.val + 1)
          (by omega) (fun k hk1 hk2 ↦ (hneq k (by omega) (by omega) (by omega)).1), hat.1],
       by rw [run_const_range run (fun st ↦ st.tetra.v2) p (a := 25 + 4 * p.val + 1) (by omega)
          (fun k hk1 hk2 ↦ (hneq k (by omega) (by omega) (by omega)).2.1), hat.2.1],
       by rw [run_const_range run (fun st ↦ st.tetra.prevV2) p (a := 25 + 4 * p.val + 1)
          (by omega) (fun k hk1 hk2 ↦ (hneq k (by omega) (by omega) (by omega)).2.2), hat.2.2]⟩⟩
  have hv3_touch : ∀ p : Fin 4, p ≠ 3 →
      (∀ r, 3 ≤ r → r ≤ 37 + 4 * p.val → (run r p).tetra.sentVote3 = false) ∧
      (∀ r, 37 + 4 * p.val < r → r ≤ 70 → (run r p).tetra.sentVote3 = true ∧
        (run r p).tetra.v3 = some ⟨v, true⟩) := by
    intro p hp
    have hneq : ∀ k, 3 ≤ k → k < 70 → k ≠ 37 + 4 * p.val →
        (run (k + 1) p).tetra.sentVote3 = (run k p).tetra.sentVote3 ∧
        (run (k + 1) p).tetra.v3 = (run k p).tetra.v3 := fun k hk1 _ hne ↦ by
      rw [hrun_succ]; apply applyFastEvent_v3_eq (hno_nv k hk1 p)
      intro x hev
      rcases viewEvent_cases v k with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨h1, h2, _, hrem, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
      all_goals rw [h] at hev
      all_goals cases hev
      have hpv : (fin3 ((k - 34) / 4)).val = (k - 34) / 4 := fin3_val_of_lt (by omega)
      rw [hpv] at hne; omega
    have hpre : ∀ r, 3 ≤ r → r ≤ 37 + 4 * p.val → (run r p).tetra.sentVote3 = false := by
      intro r h1 h2
      rw [run_const_range run (fun st ↦ st.tetra.sentVote3) p h1
        (fun k hk1 hk2 ↦ (hneq k hk1 (by
          rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> omega)
          (by omega)).1), hrun3 p hp]; rfl
    have hat : (run (37 + 4 * p.val + 1) p).tetra.sentVote3 = true ∧
        (run (37 + 4 * p.val + 1) p).tetra.v3 = some ⟨v, true⟩ := by
      have hev : viewEvent v (37 + 4 * p.val) = .tetra (.vote3 p true) :=
        viewEvent_vote3_at hbad hp
      have hvw := hview_v (37 + 4 * p.val) (by omega)
        (by rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> omega) p hp
      rw [hrun_succ, hev]; simp [hvw]
    exact ⟨hpre, fun r hr1' hr2' ↦
      ⟨by rw [run_const_range run (fun st ↦ st.tetra.sentVote3) p (a := 37 + 4 * p.val + 1)
          (by omega) (fun k hk1 hk2 ↦ (hneq k (by omega) (by omega) (by omega)).1), hat.1],
       by rw [run_const_range run (fun st ↦ st.tetra.v3) p (a := 37 + 4 * p.val + 1) (by omega)
          (fun k hk1 hk2 ↦ (hneq k (by omega) (by omega) (by omega)).2), hat.2]⟩⟩
  have hv4_touch : ∀ p : Fin 4, p ≠ 3 →
      (∀ r, 3 ≤ r → r ≤ 49 + 4 * p.val → (run r p).tetra.sentVote4 = false) ∧
      (∀ r, 49 + 4 * p.val < r → r ≤ 70 → (run r p).tetra.sentVote4 = true ∧
        (run r p).tetra.v4 = some ⟨v, true⟩) := by
    intro p hp
    have hneq : ∀ k, 3 ≤ k → k < 70 → k ≠ 49 + 4 * p.val →
        (run (k + 1) p).tetra.sentVote4 = (run k p).tetra.sentVote4 ∧
        (run (k + 1) p).tetra.v4 = (run k p).tetra.v4 := fun k hk1 _ hne ↦ by
      rw [hrun_succ]; apply applyFastEvent_v4_eq (hno_nv k hk1 p)
      intro x hev
      rcases viewEvent_cases v k with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨h1, h2, _, hrem, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
      all_goals rw [h] at hev
      all_goals cases hev
      have hpv : (fin3 ((k - 46) / 4)).val = (k - 46) / 4 := fin3_val_of_lt (by omega)
      rw [hpv] at hne; omega
    have hpre : ∀ r, 3 ≤ r → r ≤ 49 + 4 * p.val → (run r p).tetra.sentVote4 = false := by
      intro r h1 h2
      rw [run_const_range run (fun st ↦ st.tetra.sentVote4) p h1
        (fun k hk1 hk2 ↦ (hneq k hk1 (by
          rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> omega)
          (by omega)).1), hrun3 p hp]; rfl
    have hat : (run (49 + 4 * p.val + 1) p).tetra.sentVote4 = true ∧
        (run (49 + 4 * p.val + 1) p).tetra.v4 = some ⟨v, true⟩ := by
      have hev : viewEvent v (49 + 4 * p.val) = .tetra (.vote4 p true) :=
        viewEvent_vote4_at hbad hp
      have hvw := hview_v (49 + 4 * p.val) (by omega)
        (by rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> omega) p hp
      rw [hrun_succ, hev]; simp [hvw]
    exact ⟨hpre, fun r hr1' hr2' ↦
      ⟨by rw [run_const_range run (fun st ↦ st.tetra.sentVote4) p (a := 49 + 4 * p.val + 1)
          (by omega) (fun k hk1 hk2 ↦ (hneq k (by omega) (by omega) (by omega)).1), hat.1],
       by rw [run_const_range run (fun st ↦ st.tetra.v4) p (a := 49 + 4 * p.val + 1) (by omega)
          (fun k hk1 hk2 ↦ (hneq k (by omega) (by omega) (by omega)).2), hat.2]⟩⟩
  have hdec_touch : ∀ p : Fin 4, p ≠ 3 →
      (∀ r, 3 ≤ r → r ≤ 61 + 4 * p.val → (run r p).tetra.decidedInView = false) ∧
      (∀ r, 61 + 4 * p.val < r → r ≤ 70 → (run r p).tetra.decidedInView = true) := by
    intro p hp
    have hneq : ∀ k, 3 ≤ k → k < 70 → k ≠ 61 + 4 * p.val →
        (run (k + 1) p).tetra.decidedInView = (run k p).tetra.decidedInView := by
      intro k hk1 _ hne
      rw [hrun_succ]; apply applyFastEvent_dec_eq (hno_nv k hk1 p)
      intro x hev
      rcases viewEvent_cases v k with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨h1, _, hrem, h⟩
      all_goals rw [h] at hev
      all_goals cases hev
      have hpv : (fin3 ((k - 58) / 4)).val = (k - 58) / 4 := fin3_val_of_lt (by omega)
      rw [hpv] at hne; omega
    have hpre : ∀ r, 3 ≤ r → r ≤ 61 + 4 * p.val → (run r p).tetra.decidedInView = false :=
      fun r h1 h2 ↦ by
        rw [run_const_range run (fun st ↦ st.tetra.decidedInView) p h1
          (fun k hk1 hk2 ↦ hneq k hk1 (by
            rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> omega)
            (by omega)), hrun3 p hp]; rfl
    have hat : (run (61 + 4 * p.val + 1) p).tetra.decidedInView = true := by
      have hev : viewEvent v (61 + 4 * p.val) = .tetra (.decide p true) :=
        viewEvent_decide_at hbad hp
      rw [hrun_succ, hev]; simp
    exact ⟨hpre, fun r hr1' hr2' ↦ by
      rw [run_const_range run (fun st ↦ st.tetra.decidedInView) p (a := 61 + 4 * p.val + 1)
        (by omega) (fun k hk1 hk2 ↦ hneq k (by omega) (by omega) (by omega)), hat]⟩
  exact ⟨hsug_touch, hprop_flag, hprp_touch, hv1_touch, hrv1_touch, hrv2_touch, hrv3_touch,
    hrv4_touch, hv2_touch, hv3_touch, hv4_touch, hdec_touch⟩

private theorem viewBlock_good {initL : Fin 4} {locked : Bool} {v : ℕ} (hv : 1 ≤ v)
    {s₀ : Fin 4 → FastProcState (Fin 4) Bool} (hinv : ViewStartInv locked v s₀)
    (hbad : v % 4 ≠ 3) (hc : ViewBlockCommon initL locked v s₀)
    (ht : ViewBlockGoodTouches initL v s₀) :
    ViewBlockResult initL locked v s₀ := by
  dsimp only [ViewBlockResult]
  rcases hc with ⟨hpers, hrun3, hno_nv, hview_v, hprf_touch, hno_v0_unlock, hprompt_lt2, hstep_lt12⟩
  rcases ht with ⟨hsug_touch, hprop_flag, hprp_touch, hv1_touch, hrv1_touch, hrv2_touch, hrv3_touch,
    hrv4_touch, hv2_touch, hv3_touch, hv4_touch, hdec_touch⟩
  set run := viewRun initL v s₀
  have hrun_succ : ∀ r, run (r + 1) = applyFastEvent initL (run r) (viewEvent v r) := fun _ ↦ rfl
  let prfPl : ProofPayload Bool := ⟨v, prevVE v, none, prevVE v⟩
  let sugPl : SuggestPayload Bool := ⟨v, prevVE v, none, prevVE v⟩
  set L := witnessLeader v
  have hL3 : L ≠ 3 := by
    rw [show L = witnessLeader v from rfl, witnessLeader_eq]; simp [Fin.ext_iff]; omega
  refine ⟨?_, hview_v, ?_, ?_⟩
  · have hpve : prevVE (v + 1) = some ⟨v, true⟩ := prevVE_succ_of_good hv hbad
    refine ⟨fun p hp ↦ (hpers 70 le_rfl p hp).1, fun p hp ↦ (hpers 70 le_rfl p hp).2.1,
      fun p hp ↦ (hpers 70 le_rfl p hp).2.2.1, fun p hp ↦ (hpers 70 le_rfl p hp).2.2.2.1,
      fun p hp ↦ by rw [Nat.add_sub_cancel]; exact hview_v 70 (by decide) le_rfl p hp,
      fun _ _ p hp ↦ by
        rw [Nat.add_sub_cancel]
        have hpv : p.val < 3 := by rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> decide
        exact ⟨(hprop_flag p hp).2 70 (by decide) le_rfl,
          ((hv1_touch p hp).2 70 (by omega) le_rfl).1,
          ((hv2_touch p hp).2 70 (by omega) le_rfl).1,
          ((hv3_touch p hp).2 70 (by omega) le_rfl).1,
          ((hv4_touch p hp).2 70 (by omega) le_rfl).1,
          (hdec_touch p hp).2 70 (by omega) le_rfl⟩,
      fun p hp ↦ by
        have hpv : p.val < 3 := by rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> decide
        rw [hpve]; exact ((hv1_touch p hp).2 70 (by omega) le_rfl).2.1,
      fun p hp ↦ by
        have hpv : p.val < 3 := by rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> decide
        exact ((hv1_touch p hp).2 70 (by omega) le_rfl).2.2,
      fun p hp ↦ by
        have hpv : p.val < 3 := by rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> decide
        rw [hpve]; exact ((hv2_touch p hp).2 70 (by omega) le_rfl).2.1,
      fun p hp ↦ by
        have hpv : p.val < 3 := by rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> decide
        exact ((hv2_touch p hp).2 70 (by omega) le_rfl).2.2,
      fun p hp ↦ by
        have hpv : p.val < 3 := by rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> decide
        rw [hpve]; exact ((hv3_touch p hp).2 70 (by omega) le_rfl).2,
      fun p hp ↦ by
        have hpv : p.val < 3 := by rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> decide
        rw [hpve]; exact ((hv4_touch p hp).2 70 (by omega) le_rfl).2,
      fun p hp ↦ (hpers 70 le_rfl p hp).2.2.2.2.2,
      fun p hp q ↦ ?_,
      fun _ hmod ↦ by rw [Nat.add_sub_cancel] at hmod; exact absurd hmod hbad,
      fun p hp ↦ (hpers 70 le_rfl p hp).2.2.2.2.1⟩
    have hpv : p.val < 3 := by rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> decide
    by_cases hq3 : q = 3
    · subst hq3; have hr3 := (hpers 70 le_rfl p hp).2.2.2.2.2
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ h; rw [hr3.1] at h; cases h
      · intro _ h; rw [hr3.2.1] at h; cases h
      · intro _ h; rw [hr3.2.2.1] at h; cases h
      · intro _ h; rw [hr3.2.2.2.1] at h; cases h
      · intro _ h; rw [hr3.2.2.2.2.1] at h; cases h
      · intro _ h; rw [hr3.2.2.2.2.2.1] at h; cases h
      · intro _ h; rw [hr3.2.2.2.2.2.2] at h; cases h
    · have hqv : q.val < 3 := by rcases witness_fin4_cases q hq3 with rfl | rfl | rfl <;> decide
      refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_,
        fun m hm ↦ ?_, fun m hm ↦ ?_⟩
      · by_cases hpL : p = L
        · rw [((hsug_touch p hp q hq3).2 hpL).2 70 (by omega) le_rfl] at hm
          cases hm; exact Nat.lt_succ_self v
        · rw [(hsug_touch p hp q hq3).1 hpL 70 le_rfl] at hm
          exact Nat.lt_succ_of_lt ((hinv.rcvd_lt p hp q).1 m hm)
      · rw [(hprf_touch p hp q hq3).2 70 (by omega) le_rfl] at hm
        cases hm; exact Nat.lt_succ_self v
      · by_cases hqL : q = L
        · subst hqL; rw [(hprp_touch p hp).2.1 70 (by omega) le_rfl] at hm
          cases hm; exact Nat.lt_succ_self v
        · rw [(hprp_touch p hp).2.2 q hqL 70 le_rfl] at hm
          exact Nat.lt_succ_of_lt ((hinv.rcvd_lt p hp q).2.2.1 m hm)
      · rw [(hrv1_touch p hp q hq3).2 70 (by omega) le_rfl] at hm
        cases hm; exact Nat.lt_succ_self v
      · rw [(hrv2_touch p hp q hq3).2 70 (by omega) le_rfl] at hm
        cases hm; exact Nat.lt_succ_self v
      · rw [(hrv3_touch p hp q hq3).2 70 (by omega) le_rfl] at hm
        cases hm; exact Nat.lt_succ_self v
      · rw [(hrv4_touch p hp q hq3).2 70 (by omega) le_rfl] at hm
        cases hm; exact Nat.lt_succ_self v
  · intro r hr
    rcases viewEvent_cases v r with ⟨h3, hev⟩ | ⟨_, h12, hev⟩ | ⟨_, hbad', _⟩ |
      ⟨h1, h2, _, hev⟩ | ⟨h15, _, hev⟩ | ⟨h1, h2, _, _, hev⟩ | ⟨h1, h2, _, hodd, hev⟩ |
      ⟨h1, h2, _, _, hev⟩ | ⟨h1, h2, _, hrem, hev⟩ | ⟨h1, h2, _, _, hev⟩ |
      ⟨h1, h2, _, hrem, hev⟩ | ⟨h1, h2, _, _, hev⟩ | ⟨h1, h2, _, hrem, hev⟩ |
      ⟨h1, _, _, hev⟩ | ⟨h1, _, hrem, hev⟩
    · exact hstep_lt12 r (by omega)
    · exact hstep_lt12 r h12
    · exact absurd hbad' hbad
    · rw [hrun_succ, hev, FastStep_tetra_deliver]
      exact ⟨(witness_notMem_F_iff _).mpr hL3, (hpers r (by omega) L hL3).1, rfl⟩
    · subst h15; rw [hrun_succ 15, hev, FastStep_tetra_propose]
      have hvw := hview_v 15 (by decide) (by decide) L hL3
      have hsug15 : ∀ s : Fin 4, s ≠ 3 → (run 15 L).tetra.rcvdSuggest s = some sugPl := by
        intro s hs
        have hsv : s.val < 3 := by rcases witness_fin4_cases s hs with rfl | rfl | rfl <;> decide
        exact ((hsug_touch L hL3 s hs).2 rfl).2 15 (by omega) (by decide)
      refine ⟨(witness_notMem_F_iff _).mpr hL3,
        ⟨(hpers 15 (by decide) L hL3).1,
         fun l hl ↦ by
           have hlk := (hpers 15 (by decide) L hL3).2.1
           change (run 15 L).lock = some l at hl; rw [hlk] at hl
           cases locked
           · cases hl
           · simp only [↓reduceIte, Option.some.injEq] at hl; exact hl.symm,
         by rw [hvw]; omega, by rw [hvw], (hprop_flag L hL3).1 15 (by decide) le_rfl, trivial,
         ⟨witnessC, witness_C_card, fun s hs ↦
           ⟨sugPl, hsug15 s ((witness_mem_C_iff s).mp hs), by rw [hvw]⟩⟩,
         ?_, ?_⟩, rfl⟩
      · rw [hvw]
        cases hlg : lastGoodView v with
        | none => left; exact lastGoodView_eq_none_imp hv hlg
        | some u =>
          obtain ⟨hu1, huv⟩ := lastGoodView_bounds hlg
          have hpve_u : prevVE v = some ⟨u, true⟩ := prevVE_eq_of_lastGoodView hlg
          right; right
          refine ⟨witnessC, u, witness_C_card, hu1, huv,
            ⟨witnessC, by rw [blockingSize_eq]; decide, fun s hs ↦
              ⟨sugPl, hsug15 s ((witness_mem_C_iff s).mp hs), rfl,
                Or.inr (Or.inl ⟨⟨u, true⟩, hpve_u, le_rfl, rfl⟩)⟩⟩,
            fun s hs ↦ ⟨sugPl, hsug15 s ((witness_mem_C_iff s).mp hs), rfl, fun e he ↦ by
              dsimp only [sugPl] at he; rw [hpve_u, Option.some.injEq] at he; subst he
              exact Or.inr ⟨rfl, rfl⟩⟩⟩
      · cases hlg : lastGoodView v with
        | none =>
          have hv1 := lastGoodView_eq_none_imp hv hlg
          have hL1 : L = 1 := by simp [L, witnessLeader_eq, hv1]
          left; rw [(hpers 15 (by decide) L hL3).2.2.1]; cases locked <;> simp [hL1]
        | some u =>
          right; refine ⟨0, sugPl, hsug15 0 (by decide), by rw [hvw],
            Or.inl ⟨⟨u, true⟩, by simp [sugPl, prevVE_eq_of_lastGoodView hlg], rfl⟩⟩
    · rw [hrun_succ, hev, FastStep_tetra_deliver]
      have hd := fin3_ne_three ((r - 16) / 2)
      exact ⟨(witness_notMem_F_iff _).mpr hd, (hpers r (by omega) _ hd).1, rfl⟩
    · rw [hrun_succ, hev, FastStep_tetra_vote1]
      set d := fin3 ((r - 16) / 2); have hd := fin3_ne_three ((r - 16) / 2)
      have hdv : d.val = (r - 16) / 2 := fin3_val_of_lt (by omega)
      have hvw := hview_v r (by omega) (by omega) d hd
      have hprf : ∀ s : Fin 4, s ≠ 3 → (run r d).tetra.rcvdProof s = some prfPl := by
        intro s hs
        have hsv : s.val < 3 := by rcases witness_fin4_cases s hs with rfl | rfl | rfl <;> decide
        exact (hprf_touch d hd s hs).2 r (by omega) (by omega)
      refine ⟨(witness_notMem_F_iff _).mpr hd,
        ⟨(hpers r (by omega) d hd).1,
         fun l hl ↦ by have hlk := (hpers r (by omega) d hd).2.1; cases locked <;> simp_all,
         by rw [hvw]; omega, (hv1_touch d hd).1 r (by omega) (by omega), trivial,
         by rw [hvw]; exact (hprp_touch d hd).2.1 r (by omega) (by omega),
         ⟨witnessC, witness_C_card, fun s hs ↦
           ⟨prfPl, hprf s ((witness_mem_C_iff s).mp hs), by rw [hvw]⟩⟩, ?_⟩, rfl⟩
      rw [hvw]
      cases hlg : lastGoodView v with
      | none => left; exact lastGoodView_eq_none_imp hv hlg
      | some u =>
        obtain ⟨hu1, huv⟩ := lastGoodView_bounds hlg
        have hpve_u : prevVE v = some ⟨u, true⟩ := prevVE_eq_of_lastGoodView hlg
        right; right
        refine ⟨witnessC, u, witness_C_card, hu1, huv,
          fun s hs ↦ ⟨prfPl, hprf s ((witness_mem_C_iff s).mp hs), rfl, fun e he ↦ by
            dsimp only [prfPl] at he; rw [hpve_u, Option.some.injEq] at he; subst he
            exact Or.inr ⟨rfl, rfl⟩⟩,
          Or.inl ⟨witnessC, by rw [blockingSize_eq]; decide, fun s hs ↦
            ⟨prfPl, hprf s ((witness_mem_C_iff s).mp hs), rfl,
              Or.inr (Or.inl ⟨⟨u, true⟩, hpve_u, le_rfl, rfl⟩)⟩⟩⟩
    · rw [hrun_succ, hev, FastStep_tetra_deliver]
      have hd := fin3_ne_three ((r - 22) / 4)
      exact ⟨(witness_notMem_F_iff _).mpr hd, (hpers r (by omega) _ hd).1, rfl⟩
    · rw [hrun_succ, hev, FastStep_tetra_vote2]
      set d := fin3 ((r - 22) / 4); have hd := fin3_ne_three ((r - 22) / 4)
      have hdv : d.val = (r - 22) / 4 := fin3_val_of_lt (by omega)
      have hvw := hview_v r (by omega) (by omega) d hd
      exact ⟨(witness_notMem_F_iff _).mpr hd, (hpers r (by omega) d hd).1,
        ⟨by rw [hvw]; omega, (hv2_touch d hd).1 r (by omega) (by omega), witnessC, witness_C_card,
          fun s hs ↦ by
            have hs3 := (witness_mem_C_iff s).mp hs
            have hsv : s.val < 3 := by
              rcases witness_fin4_cases s hs3 with rfl | rfl | rfl <;> decide
            rw [hvw]; exact (hrv1_touch d hd s hs3).2 r (by omega) (by omega)⟩, rfl⟩
    · rw [hrun_succ, hev, FastStep_tetra_deliver]
      have hd := fin3_ne_three ((r - 34) / 4)
      exact ⟨(witness_notMem_F_iff _).mpr hd, (hpers r (by omega) _ hd).1, rfl⟩
    · rw [hrun_succ, hev, FastStep_tetra_vote3]
      set d := fin3 ((r - 34) / 4); have hd := fin3_ne_three ((r - 34) / 4)
      have hdv : d.val = (r - 34) / 4 := fin3_val_of_lt (by omega)
      have hvw := hview_v r (by omega) (by omega) d hd
      exact ⟨(witness_notMem_F_iff _).mpr hd, (hpers r (by omega) d hd).1,
        ⟨by rw [hvw]; omega, (hv3_touch d hd).1 r (by omega) (by omega), witnessC, witness_C_card,
          fun s hs ↦ by
            have hs3 := (witness_mem_C_iff s).mp hs
            have hsv : s.val < 3 := by
              rcases witness_fin4_cases s hs3 with rfl | rfl | rfl <;> decide
            rw [hvw]; exact (hrv2_touch d hd s hs3).2 r (by omega) (by omega)⟩, rfl⟩
    · rw [hrun_succ, hev, FastStep_tetra_deliver]
      have hd := fin3_ne_three ((r - 46) / 4)
      exact ⟨(witness_notMem_F_iff _).mpr hd, (hpers r (by omega) _ hd).1, rfl⟩
    · rw [hrun_succ, hev, FastStep_tetra_vote4]
      set d := fin3 ((r - 46) / 4); have hd := fin3_ne_three ((r - 46) / 4)
      have hdv : d.val = (r - 46) / 4 := fin3_val_of_lt (by omega)
      have hvw := hview_v r (by omega) (by omega) d hd
      exact ⟨(witness_notMem_F_iff _).mpr hd, (hpers r (by omega) d hd).1,
        ⟨by rw [hvw]; omega, (hv4_touch d hd).1 r (by omega) (by omega), witnessC, witness_C_card,
          fun s hs ↦ by
            have hs3 := (witness_mem_C_iff s).mp hs
            have hsv : s.val < 3 := by
              rcases witness_fin4_cases s hs3 with rfl | rfl | rfl <;> decide
            rw [hvw]; exact (hrv3_touch d hd s hs3).2 r (by omega) (by omega)⟩, rfl⟩
    · rw [hrun_succ, hev, FastStep_tetra_deliver]
      have hd := fin3_ne_three ((r - 58) / 4)
      exact ⟨(witness_notMem_F_iff _).mpr hd, (hpers r (by omega) _ hd).1, rfl⟩
    · rw [hrun_succ, hev, FastStep_tetra_decide]
      set d := fin3 ((r - 58) / 4); have hd := fin3_ne_three ((r - 58) / 4)
      have hdv : d.val = (r - 58) / 4 := fin3_val_of_lt (by omega)
      have hvw := hview_v r (by omega) (by omega) d hd
      exact ⟨(witness_notMem_F_iff _).mpr hd, (hpers r (by omega) d hd).1,
        ⟨by rw [hvw]; omega, (hdec_touch d hd).1 r (by omega) (by omega), witnessC,
          witness_C_card, fun s hs ↦ by
            have hs3 := (witness_mem_C_iff s).mp hs
            have hsv : s.val < 3 := by
              rcases witness_fin4_cases s hs3 with rfl | rfl | rfl <;> decide
            rw [hvw]; exact (hrv4_touch d hd s hs3).2 r (by omega) (by omega)⟩, rfl⟩
  · intro r hr p hp
    obtain ⟨h1, h2, h3, h4⟩ := hno_v0_unlock r hr p hp
    by_cases hr2' : r < 2
    · have hp2 := hprompt_lt2 r hr2' p hp
      exact ⟨h1, h2, h3, h4, fun _ hx ↦ absurd hx (hp2.1 _), fun _ hx ↦ absurd hx (hp2.2.1 _),
        fun _ hx ↦ absurd hx (hp2.2.2.1 _), fun _ hx ↦ absurd hx (hp2.2.2.2.1 _),
        fun _ hx ↦ absurd hx (hp2.2.2.2.2.1 _), fun _ hx ↦ absurd hx (hp2.2.2.2.2.2 _)⟩
    · have hvw := hview_v (r + 1) (by omega) (by omega) p hp
      have hr3 := (hpers (r + 1) (by omega) p hp).2.2.2.2.2
      have hlt := hinv.rcvd_lt p hp
      refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        have hpL : p = L := by change p = witnessLeader v; rw [← hvw]; exact hx.2.2.2.1
        subst hpL
        by_cases h14 : r = 14
        · exact ⟨h14, rfl, hbad⟩
        · by_cases h15 : r ≥ 15
          · have hpr := (hprop_flag L hL3).2 (r + 1) (by omega) (by omega)
            rw [beq_self_eq_true] at hpr; have hf := hx.2.2.2.2.1
            rw [hpr] at hf; exact Bool.noConfusion hf
          · rcases hx.2.2.2.2.2.2.1 with ⟨Q, hQ, hQm⟩
            have h3' : (3 : Fin 4) ∉ Q := fun h3' ↦ by
              obtain ⟨m, hm, _⟩ := hQm 3 h3'; rw [hr3.1] at hm; cases hm
            obtain ⟨m, hm, hmv⟩ := hQm 2 (witness_quorum_has_two hQ h3')
            rw [((hsug_touch L hL3 2 (by decide)).2 rfl).1 (r + 1) (by omega)] at hm
            rw [hvw] at hmv; have := (hlt 2).1 m hm; omega
      · intro x hx
        by_cases h16 : r + 1 ≤ 16 + 2 * p.val
        · have hm := hx.2.2.2.2.2.1; rw [hvw, (hprp_touch p hp).1 (r + 1) h16] at hm
          exact absurd ((hlt L).2.2.1 _ hm) (Nat.lt_irrefl v)
        · by_cases heq : r = 16 + 2 * p.val
          · exact ⟨hbad, heq⟩
          · have hvot := ((hv1_touch p hp).2 (r + 1) (by omega) (by omega)).1
            have hf := hx.2.2.2.1; rw [hvot] at hf; exact Bool.noConfusion hf
      · intro x hx
        exact ⟨hbad, quorum_round_prompt (baseR := 22) hvw hr3.2.2.2.1
          (fun h e he ↦ by
            rw [(hrv1_touch p hp 2 (by decide)).1 (r + 1) h] at he; exact (hlt 2).2.2.2.1 e he)
          (fun h ↦ (hrv1_touch p hp 2 (by decide)).2 (r + 1) (by omega) (by omega))
          (fun h ↦ ((hv2_touch p hp).2 (r + 1) (by omega) (by omega)).1) hx⟩
      · intro x hx
        exact ⟨hbad, quorum_round_prompt (baseR := 34) hvw hr3.2.2.2.2.1
          (fun h e he ↦ by
            rw [(hrv2_touch p hp 2 (by decide)).1 (r + 1) h] at he; exact (hlt 2).2.2.2.2.1 e he)
          (fun h ↦ (hrv2_touch p hp 2 (by decide)).2 (r + 1) (by omega) (by omega))
          (fun h ↦ ((hv3_touch p hp).2 (r + 1) (by omega) (by omega)).1) hx⟩
      · intro x hx
        exact ⟨hbad, quorum_round_prompt (baseR := 46) hvw hr3.2.2.2.2.2.1
          (fun h e he ↦ by
            rw [(hrv3_touch p hp 2 (by decide)).1 (r + 1) h] at he
            exact (hlt 2).2.2.2.2.2.1 e he)
          (fun h ↦ (hrv3_touch p hp 2 (by decide)).2 (r + 1) (by omega) (by omega))
          (fun h ↦ ((hv4_touch p hp).2 (r + 1) (by omega) (by omega)).1) hx⟩
      · intro x hx
        exact ⟨hbad, quorum_round_prompt (baseR := 58) hvw hr3.2.2.2.2.2.2
          (fun h e he ↦ by
            rw [(hrv4_touch p hp 2 (by decide)).1 (r + 1) h] at he
            exact (hlt 2).2.2.2.2.2.2 e he)
          (fun h ↦ (hrv4_touch p hp 2 (by decide)).2 (r + 1) (by omega) (by omega))
          (fun h ↦ (hdec_touch p hp).2 (r + 1) (by omega) (by omega)) hx⟩

/-- Complete single-view specification for `viewEvent v` (`v ≥ 1`, `viewLen = 70`). -/
theorem viewBlock_spec {initL : Fin 4} {locked : Bool} {v : ℕ} (hv : 1 ≤ v)
    {s₀ : Fin 4 → FastProcState (Fin 4) Bool} (hinv : ViewStartInv locked v s₀) :
    let run : ℕ → Fin 4 → FastProcState (Fin 4) Bool :=
      Nat.rec s₀ (fun r st ↦ applyFastEvent initL st (viewEvent v r))
    ViewStartInv locked (v + 1) (run viewLen) ∧
    (∀ r, 3 ≤ r → r ≤ viewLen → ∀ p : Fin 4, p ≠ 3 → (run r p).tetra.view = v) ∧
    (∀ r < viewLen,
      FastStep (fun _ ↦ True) initL witnessLeader 1 witnessF (run r) (viewEvent v r)
        (run (r + 1))) ∧
    (∀ r < viewLen, ∀ p : Fin 4, p ≠ 3 →
      (∀ x, ¬ FastVote0Pre (fun _ ↦ True) (run (r + 1) p) x) ∧
      (∀ x, ¬ FastLockCommitPre 1 (run (r + 1) p) x) ∧
      (∀ x, ¬ FastDecideView0Pre 1 (run (r + 1) p) x) ∧
      ¬ FastUnlockPre 1 (run (r + 1) p) ∧
      (∀ x, FastProposePre (fun _ ↦ True) witnessLeader 1 p (run (r + 1) p) x →
        r = 14 ∧ p = witnessLeader v ∧ v % 4 ≠ 3) ∧
      (∀ x, FastVote1Pre (fun _ ↦ True) witnessLeader 1 (run (r + 1) p) x →
        v % 4 ≠ 3 ∧ r = 16 + 2 * p.val) ∧
      (∀ x, TetraVote2Pre 1 (run (r + 1) p).tetra x →
        v % 4 ≠ 3 ∧ r = 24 + 4 * p.val ∧ x = true) ∧
      (∀ x, TetraVote3Pre 1 (run (r + 1) p).tetra x →
        v % 4 ≠ 3 ∧ r = 36 + 4 * p.val ∧ x = true) ∧
      (∀ x, TetraVote4Pre 1 (run (r + 1) p).tetra x →
        v % 4 ≠ 3 ∧ r = 48 + 4 * p.val ∧ x = true) ∧
      (∀ x, TetraDecidePre 1 (run (r + 1) p).tetra x →
        v % 4 ≠ 3 ∧ r = 60 + 4 * p.val ∧ x = true)) := by
  have hc := mk_viewBlockCommon (initL := initL) hv hinv
  by_cases hbad : v % 4 = 3
  · exact viewBlock_bad hv hinv hbad hc
  · exact viewBlock_good hv hinv hbad hc (mk_viewBlockGoodTouches hinv hbad hc)

end Papers.arxiv_2606_03754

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

public import Papers.arxiv_2606_03754.Liveness
public import CslibFrontier.Computability.Distributed.RoundRobin
import Mathlib.Tactic.FinCases

/-!
# Shared `Fin 4` Configuration, `applyFastEvent` Frame Lemmas, and Periodic Schedule

This module defines the `Fin 4`, `f = 1`, `F = {3}`, `V = Bool` round-robin witness configuration
(`witnessLeader` via `Cslib.Distributed.rotatingCoordinator`, `witness_resilience`), the 70-step
periodic TetraBFT view schedule (`viewEvent`, `viewTimeNat`), its linear-time 15-branch classifier
`viewEvent_cases`, and the `applyFastEvent` frame lemmas used by `WitnessCore`, `WitnessBuilder`,
and `Witness`.
-/

public section

namespace Papers.arxiv_2606_03754

open Cslib.Distributed (rotatingCoordinator exists_rotatingCoordinator_eq)
open Cslib.Distributed.AsyncByzantine (Envelope)

/-! ### Shared `Fin 4`, `f = 1`, `F = {3}` configuration and round-robin leader -/

/-- Round-robin leader rotation on `Fin 4` built directly from `Cslib.Distributed`. -/
@[expose] def witnessLeader (v : ℕ) : Fin 4 :=
  rotatingCoordinator [(0 : Fin 4), 1, 2, 3] 0 v

/-- `witnessLeader v` equals `v % 4` in `Fin 4`. -/
theorem witnessLeader_eq (v : ℕ) : witnessLeader v = ⟨v % 4, Nat.mod_lt v (by decide)⟩ := by
  have hmod : v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;>
    simp [witnessLeader, rotatingCoordinator, List.dedup, List.pwFilter, h]

/-- `witnessLeader` satisfies the infinite round-robin rotation hypothesis of `tetra_liveness` and
`fast_liveness`, proved directly via `Cslib.Distributed.exists_rotatingCoordinator_eq`. -/
theorem witnessLeader_rr : ∀ (p : Fin 4) (v₀ : ℕ), ∃ v ≥ v₀, witnessLeader v = p := by
  intro p v₀
  have hprocs : ∀ q : Fin 4, q ∈ ([(0 : Fin 4), 1, 2, 3] : List (Fin 4)) := by decide
  obtain ⟨v, hv, _, hEq⟩ := exists_rotatingCoordinator_eq hprocs 0 p v₀
  exact ⟨v, hv, hEq⟩

/-- The single Byzantine process `F = {3}` in our `Fin 4` witness configuration. -/
abbrev witnessF : Finset (Fin 4) := {3}

/-- The three correct processes `{0, 1, 2}` forming a quorum of size `n - f = 3`. -/
abbrev witnessC : Finset (Fin 4) := {0, 1, 2}

theorem witness_resilience : 3 * 1 + 1 ≤ Fintype.card (Fin 4) := by decide
theorem witness_F_card : witnessF.card ≤ 1 := by decide
theorem witness_C_card : quorumSize (Fin 4) 1 ≤ witnessC.card := by rw [quorumSize_eq]; decide
theorem witness_notMem_F_iff (p : Fin 4) : p ∉ witnessF ↔ p ≠ 3 := by simp [witnessF]
theorem witness_mem_C_iff (p : Fin 4) : p ∈ witnessC ↔ p ≠ 3 := by fin_cases p <;> decide
theorem witness_fin4_cases (p : Fin 4) (hp : p ≠ 3) : p = 0 ∨ p = 1 ∨ p = 2 := by
  fin_cases p <;> simp at hp ⊢

theorem witness_quorum_has_two {Q : Finset (Fin 4)}
    (hQ : quorumSize (Fin 4) 1 ≤ Q.card) (h3 : (3 : Fin 4) ∉ Q) :
    (2 : Fin 4) ∈ Q := by
  by_contra h2
  have hsub : Q ⊆ ({0, 1} : Finset (Fin 4)) := by
    intro x hx; fin_cases x
    · decide
    · decide
    · exact absurd hx h2
    · exact absurd hx h3
  have hle : Q.card ≤ 2 := le_trans (Finset.card_le_card hsub) (by decide)
  have hq : quorumSize (Fin 4) 1 = 3 := by rw [quorumSize_eq]; decide
  omega

/-- Deterministic single-step state update matching `FastStep`. -/
@[expose] def applyFastEvent (initLeader : Fin 4)
    (s : Fin 4 → FastProcState (Fin 4) Bool) (ev : FastEvent (Fin 4) Bool) :
    Fin 4 → FastProcState (Fin 4) Bool :=
  match ev with
  | .sendFastPropose p => Function.update s p { s p with sentFastPropose := true }
  | .deliverView0 env =>
    Function.update s env.dest ((s env.dest).receiveView0 initLeader env.src env.body)
  | .vote0 p _ => Function.update s p { s p with voted0 := true }
  | .lockCommit p x => Function.update s p ((s p).lockVal x)
  | .decideView0 p _ => Function.update s p { s p with decided0 := true }
  | .timeout p => Function.update s p ((s p).startTetra)
  | .unlock p => Function.update s p { s p with lock := none }
  | .tetra tev =>
    match tev with
    | .newView p v => Function.update s p { s p with tetra := (s p).tetra.enterView v }
    | .deliver env => Function.update s env.dest ((s env.dest).receiveTetra env.src env.body)
    | .propose p _ =>
      Function.update s p { s p with tetra := { (s p).tetra with proposed := true } }
    | .vote1 p x => Function.update s p { s p with tetra := (s p).tetra.castVote1 x }
    | .vote2 p x => Function.update s p { s p with tetra := (s p).tetra.castVote2 x }
    | .vote3 p x => Function.update s p { s p with tetra := (s p).tetra.castVote3 x }
    | .vote4 p x => Function.update s p { s p with tetra := (s p).tetra.castVote4 x }
    | .decide p _ =>
      Function.update s p { s p with tetra := { (s p).tetra with decidedInView := true } }
    | .stutter => s

@[simp] theorem applyFastEvent_sendFastPropose (l : Fin 4)
    (s : Fin 4 → FastProcState (Fin 4) Bool) (p : Fin 4) :
    applyFastEvent l s (.sendFastPropose p) =
      Function.update s p { s p with sentFastPropose := true } := rfl

@[simp] theorem applyFastEvent_deliverView0 (l : Fin 4)
    (s : Fin 4 → FastProcState (Fin 4) Bool) (env : Envelope (Fin 4) (View0Msg Bool)) :
    applyFastEvent l s (.deliverView0 env) =
      Function.update s env.dest ((s env.dest).receiveView0 l env.src env.body) := rfl

@[simp] theorem applyFastEvent_vote0 (l : Fin 4)
    (s : Fin 4 → FastProcState (Fin 4) Bool) (p : Fin 4) (x : Bool) :
    applyFastEvent l s (.vote0 p x) = Function.update s p { s p with voted0 := true } := rfl

@[simp] theorem applyFastEvent_lockCommit (l : Fin 4)
    (s : Fin 4 → FastProcState (Fin 4) Bool) (p : Fin 4) (x : Bool) :
    applyFastEvent l s (.lockCommit p x) = Function.update s p ((s p).lockVal x) := rfl

@[simp] theorem applyFastEvent_decideView0 (l : Fin 4)
    (s : Fin 4 → FastProcState (Fin 4) Bool) (p : Fin 4) (x : Bool) :
    applyFastEvent l s (.decideView0 p x) =
      Function.update s p { s p with decided0 := true } := rfl

@[simp] theorem applyFastEvent_timeout (l : Fin 4)
    (s : Fin 4 → FastProcState (Fin 4) Bool) (p : Fin 4) :
    applyFastEvent l s (.timeout p) = Function.update s p (s p).startTetra := rfl

@[simp] theorem applyFastEvent_unlock (l : Fin 4)
    (s : Fin 4 → FastProcState (Fin 4) Bool) (p : Fin 4) :
    applyFastEvent l s (.unlock p) = Function.update s p { s p with lock := none } := rfl

@[simp] theorem applyFastEvent_tetra_newView (l : Fin 4)
    (s : Fin 4 → FastProcState (Fin 4) Bool) (p : Fin 4) (v : ℕ) :
    applyFastEvent l s (.tetra (.newView p v)) =
      Function.update s p { s p with tetra := (s p).tetra.enterView v } := rfl

@[simp] theorem applyFastEvent_tetra_deliver (l : Fin 4)
    (s : Fin 4 → FastProcState (Fin 4) Bool) (env : Envelope (Fin 4) (TetraMsg Bool)) :
    applyFastEvent l s (.tetra (.deliver env)) =
      Function.update s env.dest ((s env.dest).receiveTetra env.src env.body) := rfl

@[simp] theorem applyFastEvent_tetra_propose (l : Fin 4)
    (s : Fin 4 → FastProcState (Fin 4) Bool) (p : Fin 4) (x : Bool) :
    applyFastEvent l s (.tetra (.propose p x)) =
      Function.update s p { s p with tetra := { (s p).tetra with proposed := true } } := rfl

@[simp] theorem applyFastEvent_tetra_vote1 (l : Fin 4)
    (s : Fin 4 → FastProcState (Fin 4) Bool) (p : Fin 4) (x : Bool) :
    applyFastEvent l s (.tetra (.vote1 p x)) =
      Function.update s p { s p with tetra := (s p).tetra.castVote1 x } := rfl

@[simp] theorem applyFastEvent_tetra_vote2 (l : Fin 4)
    (s : Fin 4 → FastProcState (Fin 4) Bool) (p : Fin 4) (x : Bool) :
    applyFastEvent l s (.tetra (.vote2 p x)) =
      Function.update s p { s p with tetra := (s p).tetra.castVote2 x } := rfl

@[simp] theorem applyFastEvent_tetra_vote3 (l : Fin 4)
    (s : Fin 4 → FastProcState (Fin 4) Bool) (p : Fin 4) (x : Bool) :
    applyFastEvent l s (.tetra (.vote3 p x)) =
      Function.update s p { s p with tetra := (s p).tetra.castVote3 x } := rfl

@[simp] theorem applyFastEvent_tetra_vote4 (l : Fin 4)
    (s : Fin 4 → FastProcState (Fin 4) Bool) (p : Fin 4) (x : Bool) :
    applyFastEvent l s (.tetra (.vote4 p x)) =
      Function.update s p { s p with tetra := (s p).tetra.castVote4 x } := rfl

@[simp] theorem applyFastEvent_tetra_decide (l : Fin 4)
    (s : Fin 4 → FastProcState (Fin 4) Bool) (p : Fin 4) (x : Bool) :
    applyFastEvent l s (.tetra (.decide p x)) =
      Function.update s p { s p with tetra := { (s p).tetra with decidedInView := true } } := rfl

@[simp] theorem applyFastEvent_tetra_stutter (l : Fin 4)
    (s : Fin 4 → FastProcState (Fin 4) Bool) :
    applyFastEvent l s (.tetra .stutter) = s := rfl

/-- Map `i % 3` into `{0, 1, 2} ⊂ Fin 4`. -/
@[expose] def fin3 (i : ℕ) : Fin 4 := ⟨i % 3, by omega⟩

@[simp] theorem fin3_zero : fin3 0 = 0 := rfl
@[simp] theorem fin3_one : fin3 1 = 1 := rfl
@[simp] theorem fin3_two : fin3 2 = 2 := rfl

theorem fin3_ne_three (i : ℕ) : fin3 i ≠ 3 := by simp [fin3, Fin.ext_iff]; omega

theorem fin3_val_of_lt {i : ℕ} (hi : i < 3) : (fin3 i).val = i := by
  simp only [fin3]; exact Nat.mod_eq_of_lt hi

theorem fin3_of_val {p : Fin 4} (hp : p ≠ 3) : fin3 p.val = p := by
  rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> rfl

/-- Most recent completed view `< v` with a correct leader (`% 4 ≠ 3`), or `none` when `v ≤ 1`. -/
@[expose] def lastGoodView : ℕ → Option ℕ
  | 0 => none
  | 1 => none
  | v + 2 => if (v + 1) % 4 = 3 then lastGoodView (v + 1) else some (v + 1)

theorem lastGoodView_succ {v : ℕ} (hv : 1 ≤ v) :
    lastGoodView (v + 1) = if v % 4 = 3 then lastGoodView v else some v := by
  cases v with
  | zero => omega
  | succ _ => rfl

theorem lastGoodView_bounds {v u : ℕ} (h : lastGoodView v = some u) : 1 ≤ u ∧ u < v := by
  induction v with
  | zero => simp [lastGoodView] at h
  | succ n ih =>
    cases n with
    | zero => simp [lastGoodView] at h
    | succ m =>
      simp only [lastGoodView] at h
      split_ifs at h with hmod
      · obtain ⟨h1, h2⟩ := ih h; exact ⟨h1, Nat.lt_succ_of_lt h2⟩
      · cases h; exact ⟨by omega, by omega⟩

theorem lastGoodView_eq_none_imp {v : ℕ} (hv : 1 ≤ v) (h : lastGoodView v = none) : v = 1 := by
  cases v with
  | zero => omega
  | succ n =>
    cases n with
    | zero => rfl
    | succ m =>
      simp only [lastGoodView] at h
      split_ifs at h with hmod
      · cases m with
        | zero => omega
        | succ m' =>
          have hne3 : (m' + 1) % 4 ≠ 3 := by omega
          simp [lastGoodView, hne3] at h

/-- Common `v1`/`v2`/`v3`/`v4` value held by all correct processes at the start of view `v ≥ 1`. -/
@[expose] def prevVE (v : ℕ) : Option (VoteEntry Bool) := (lastGoodView v).map fun u ↦ ⟨u, true⟩

theorem prevVE_val_true {v : ℕ} {e : VoteEntry Bool} (h : prevVE v = some e) : e.val = true := by
  simp only [prevVE, Option.map_eq_some_iff] at h; rcases h with ⟨_, _, rfl⟩; rfl

theorem prevVE_one : prevVE 1 = none := rfl

theorem prevVE_eq_of_lastGoodView {v u : ℕ} (h : lastGoodView v = some u) :
    prevVE v = some ⟨u, true⟩ := by
  simp only [prevVE, h, Option.map_some]

theorem prevVE_succ_of_bad {v : ℕ} (hv : 1 ≤ v) (hbad : v % 4 = 3) :
    prevVE (v + 1) = prevVE v := by
  simp only [prevVE, lastGoodView_succ hv, hbad, ↓reduceIte]

theorem prevVE_succ_of_good {v : ℕ} (hv : 1 ≤ v) (hgood : v % 4 ≠ 3) :
    prevVE (v + 1) = some ⟨v, true⟩ := by
  simp only [prevVE, lastGoodView_succ hv, hgood, ↓reduceIte, Option.map_some]

theorem updatePrevVote_true_eq_none (v : ℕ) :
    updatePrevVote (prevVE v) none ⟨v, true⟩ = none := by
  simp only [prevVE]; cases lastGoodView v <;> simp

/-- Fixed number of steps per TetraBFT view block (`70`). -/
@[expose] def viewLen : ℕ := 70

theorem viewLen_eq : viewLen = 70 := rfl

/-- Fixed 70-step TetraBFT schedule for view `v ≥ 1`, grouped by recipient so every local reaction
executes at the immediately following step `k + 1` with the same timestamp. -/
@[expose] def viewEvent (v r : ℕ) : FastEvent (Fin 4) Bool :=
  if r < 3 then .tetra (.newView (fin3 r) v)
  else if r < 12 then
    let j := r - 3
    .tetra (.deliver ⟨fin3 (j % 3), fin3 (j / 3), .proof ⟨v, prevVE v, none, prevVE v⟩⟩)
  else if v % 4 = 3 then .tetra .stutter
  else if r < 15 then
    .tetra (.deliver ⟨fin3 (r - 12), witnessLeader v, .suggest ⟨v, prevVE v, none, prevVE v⟩⟩)
  else if r = 15 then .tetra (.propose (witnessLeader v) true)
  else if r < 22 then
    let j := r - 16
    if j % 2 = 0 then .tetra (.deliver ⟨witnessLeader v, fin3 (j / 2), .propose ⟨v, true⟩⟩)
    else .tetra (.vote1 (fin3 (j / 2)) true)
  else if r < 34 then
    let j := r - 22
    if j % 4 < 3 then .tetra (.deliver ⟨fin3 (j % 4), fin3 (j / 4), .vote1 ⟨v, true⟩⟩)
    else .tetra (.vote2 (fin3 (j / 4)) true)
  else if r < 46 then
    let j := r - 34
    if j % 4 < 3 then .tetra (.deliver ⟨fin3 (j % 4), fin3 (j / 4), .vote2 ⟨v, true⟩⟩)
    else .tetra (.vote3 (fin3 (j / 4)) true)
  else if r < 58 then
    let j := r - 46
    if j % 4 < 3 then .tetra (.deliver ⟨fin3 (j % 4), fin3 (j / 4), .vote3 ⟨v, true⟩⟩)
    else .tetra (.vote4 (fin3 (j / 4)) true)
  else
    let j := r - 58
    if j % 4 < 3 then .tetra (.deliver ⟨fin3 (j % 4), fin3 (j / 4), .vote4 ⟨v, true⟩⟩)
    else .tetra (.decide (fin3 (j / 4)) true)

/-- Linear-time 15-branch classifier for `viewEvent v r` (avoids nested `split_ifs` blowup). -/
theorem viewEvent_cases (v r : ℕ) :
    (r < 3 ∧ viewEvent v r = .tetra (.newView (fin3 r) v)) ∨
    (3 ≤ r ∧ r < 12 ∧
      viewEvent v r = .tetra (.deliver ⟨fin3 ((r - 3) % 3), fin3 ((r - 3) / 3),
        .proof ⟨v, prevVE v, none, prevVE v⟩⟩)) ∨
    (12 ≤ r ∧ v % 4 = 3 ∧ viewEvent v r = .tetra .stutter) ∨
    (12 ≤ r ∧ r < 15 ∧ v % 4 ≠ 3 ∧
      viewEvent v r = .tetra (.deliver ⟨fin3 (r - 12), witnessLeader v,
        .suggest ⟨v, prevVE v, none, prevVE v⟩⟩)) ∨
    (r = 15 ∧ v % 4 ≠ 3 ∧ viewEvent v r = .tetra (.propose (witnessLeader v) true)) ∨
    (16 ≤ r ∧ r < 22 ∧ v % 4 ≠ 3 ∧ (r - 16) % 2 = 0 ∧
      viewEvent v r = .tetra (.deliver ⟨witnessLeader v, fin3 ((r - 16) / 2),
        .propose ⟨v, true⟩⟩)) ∨
    (16 ≤ r ∧ r < 22 ∧ v % 4 ≠ 3 ∧ (r - 16) % 2 ≠ 0 ∧
      viewEvent v r = .tetra (.vote1 (fin3 ((r - 16) / 2)) true)) ∨
    (22 ≤ r ∧ r < 34 ∧ v % 4 ≠ 3 ∧ (r - 22) % 4 < 3 ∧
      viewEvent v r = .tetra (.deliver ⟨fin3 ((r - 22) % 4), fin3 ((r - 22) / 4),
        .vote1 ⟨v, true⟩⟩)) ∨
    (22 ≤ r ∧ r < 34 ∧ v % 4 ≠ 3 ∧ ¬ (r - 22) % 4 < 3 ∧
      viewEvent v r = .tetra (.vote2 (fin3 ((r - 22) / 4)) true)) ∨
    (34 ≤ r ∧ r < 46 ∧ v % 4 ≠ 3 ∧ (r - 34) % 4 < 3 ∧
      viewEvent v r = .tetra (.deliver ⟨fin3 ((r - 34) % 4), fin3 ((r - 34) / 4),
        .vote2 ⟨v, true⟩⟩)) ∨
    (34 ≤ r ∧ r < 46 ∧ v % 4 ≠ 3 ∧ ¬ (r - 34) % 4 < 3 ∧
      viewEvent v r = .tetra (.vote3 (fin3 ((r - 34) / 4)) true)) ∨
    (46 ≤ r ∧ r < 58 ∧ v % 4 ≠ 3 ∧ (r - 46) % 4 < 3 ∧
      viewEvent v r = .tetra (.deliver ⟨fin3 ((r - 46) % 4), fin3 ((r - 46) / 4),
        .vote3 ⟨v, true⟩⟩)) ∨
    (46 ≤ r ∧ r < 58 ∧ v % 4 ≠ 3 ∧ ¬ (r - 46) % 4 < 3 ∧
      viewEvent v r = .tetra (.vote4 (fin3 ((r - 46) / 4)) true)) ∨
    (58 ≤ r ∧ v % 4 ≠ 3 ∧ (r - 58) % 4 < 3 ∧
      viewEvent v r = .tetra (.deliver ⟨fin3 ((r - 58) % 4), fin3 ((r - 58) / 4),
        .vote4 ⟨v, true⟩⟩)) ∨
    (58 ≤ r ∧ v % 4 ≠ 3 ∧ ¬ (r - 58) % 4 < 3 ∧
      viewEvent v r = .tetra (.decide (fin3 ((r - 58) / 4)) true)) := by
  by_cases h3 : r < 3
  · left; exact ⟨h3, by simp only [viewEvent, h3, ↓reduceIte]⟩
  right; by_cases h12 : r < 12
  · left; exact ⟨by omega, h12, by simp only [viewEvent, h3, h12, ↓reduceIte]⟩
  right; by_cases hbad : v % 4 = 3
  · left; exact ⟨by omega, hbad, by simp only [viewEvent, h3, h12, hbad, ↓reduceIte]⟩
  right; by_cases h15 : r < 15
  · left; exact ⟨by omega, h15, hbad, by simp only [viewEvent, h3, h12, hbad, h15, ↓reduceIte]⟩
  right; by_cases h15e : r = 15
  · left; exact ⟨h15e, hbad, by subst h15e; simp [viewEvent, hbad]⟩
  right; by_cases h22 : r < 22
  · by_cases hev : (r - 16) % 2 = 0
    · left; exact ⟨by omega, h22, hbad, hev, by
        simp only [viewEvent, h3, h12, hbad, h15, h15e, h22, hev, ↓reduceIte]⟩
    · right; left; exact ⟨by omega, h22, hbad, hev, by
        simp only [viewEvent, h3, h12, hbad, h15, h15e, h22, hev, ↓reduceIte]⟩
  right; right; by_cases h34 : r < 34
  · by_cases hrem : (r - 22) % 4 < 3
    · left; exact ⟨by omega, h34, hbad, hrem, by
        simp only [viewEvent, h3, h12, hbad, h15, h15e, h22, h34, hrem, ↓reduceIte]⟩
    · right; left; exact ⟨by omega, h34, hbad, hrem, by
        simp only [viewEvent, h3, h12, hbad, h15, h15e, h22, h34, hrem, ↓reduceIte]⟩
  right; right; by_cases h46 : r < 46
  · by_cases hrem : (r - 34) % 4 < 3
    · left; exact ⟨by omega, h46, hbad, hrem, by
        simp only [viewEvent, h3, h12, hbad, h15, h15e, h22, h34, h46, hrem, ↓reduceIte]⟩
    · right; left; exact ⟨by omega, h46, hbad, hrem, by
        simp only [viewEvent, h3, h12, hbad, h15, h15e, h22, h34, h46, hrem, ↓reduceIte]⟩
  right; right; by_cases h58 : r < 58
  · by_cases hrem : (r - 46) % 4 < 3
    · left; exact ⟨by omega, h58, hbad, hrem, by
        simp only [viewEvent, h3, h12, hbad, h15, h15e, h22, h34, h46, h58, hrem, ↓reduceIte]⟩
    · right; left; exact ⟨by omega, h58, hbad, hrem, by
        simp only [viewEvent, h3, h12, hbad, h15, h15e, h22, h34, h46, h58, hrem, ↓reduceIte]⟩
  right; right; by_cases hrem : (r - 58) % 4 < 3
  · left; exact ⟨by omega, hbad, hrem, by
      simp only [viewEvent, h3, h12, hbad, h15, h15e, h22, h34, h46, h58, hrem, ↓reduceIte]⟩
  · right; exact ⟨by omega, hbad, hrem, by
      simp only [viewEvent, h3, h12, hbad, h15, h15e, h22, h34, h46, h58, hrem, ↓reduceIte]⟩

/-- Natural-number timestamp of sub-step `r < 70` in view `v ≥ 1`. -/
@[expose] def viewTimeNat (v r : ℕ) : ℕ :=
  if r < 3 then 10 * v
  else if r < 16 then 10 * v + 1
  else if r < 22 then 10 * v + 2
  else if r < 34 then 10 * v + 3
  else if r < 46 then 10 * v + 4
  else if r < 58 then 10 * v + 5
  else 10 * v + 6

theorem viewTimeNat_mono_r {v r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : viewTimeNat v r₁ ≤ viewTimeNat v r₂ := by
  unfold viewTimeNat; split_ifs <;> omega

theorem viewTimeNat_le_next_view (v r : ℕ) : viewTimeNat v r ≤ viewTimeNat (v + 1) 0 := by
  unfold viewTimeNat; split_ifs <;> omega

theorem viewTimeNat_ge_ten {v r : ℕ} (hv : 1 ≤ v) : 10 ≤ viewTimeNat v r := by
  unfold viewTimeNat; split_ifs <;> omega

theorem viewTimeNat_le_of_lt {v₁ v₂ r₁ r₂ : ℕ} (h : v₁ < v₂) :
    viewTimeNat v₁ r₁ ≤ viewTimeNat v₂ r₂ := by
  unfold viewTimeNat; split_ifs <;> omega

theorem viewTimeNat_eq_0 {v r : ℕ} (h : r < 3) : viewTimeNat v r = 10 * v := by
  simp only [viewTimeNat, h, ↓reduceIte]

theorem viewTimeNat_eq_1 {v r : ℕ} (h1 : 3 ≤ r) (h2 : r < 16) : viewTimeNat v r = 10 * v + 1 := by
  simp only [viewTimeNat, show ¬ r < 3 by omega, h2, ↓reduceIte]

theorem viewTimeNat_eq_2 {v r : ℕ} (h1 : 16 ≤ r) (h2 : r < 22) : viewTimeNat v r = 10 * v + 2 := by
  simp only [viewTimeNat, show ¬ r < 3 by omega, show ¬ r < 16 by omega, h2, ↓reduceIte]

theorem viewTimeNat_eq_3 {v r : ℕ} (h1 : 22 ≤ r) (h2 : r < 34) : viewTimeNat v r = 10 * v + 3 := by
  simp only [viewTimeNat, show ¬ r < 3 by omega, show ¬ r < 16 by omega,
    show ¬ r < 22 by omega, h2, ↓reduceIte]

theorem viewTimeNat_eq_4 {v r : ℕ} (h1 : 34 ≤ r) (h2 : r < 46) : viewTimeNat v r = 10 * v + 4 := by
  simp only [viewTimeNat, show ¬ r < 3 by omega, show ¬ r < 16 by omega,
    show ¬ r < 22 by omega, show ¬ r < 34 by omega, h2, ↓reduceIte]

theorem viewTimeNat_eq_5 {v r : ℕ} (h1 : 46 ≤ r) (h2 : r < 58) : viewTimeNat v r = 10 * v + 5 := by
  simp only [viewTimeNat, show ¬ r < 3 by omega, show ¬ r < 16 by omega,
    show ¬ r < 22 by omega, show ¬ r < 34 by omega, show ¬ r < 46 by omega, h2, ↓reduceIte]

theorem viewTimeNat_eq_6 {v r : ℕ} (h1 : 58 ≤ r) : viewTimeNat v r = 10 * v + 6 := by
  simp only [viewTimeNat, show ¬ r < 3 by omega, show ¬ r < 16 by omega,
    show ¬ r < 22 by omega, show ¬ r < 34 by omega, show ¬ r < 46 by omega,
    show ¬ r < 58 by omega, ↓reduceIte]

theorem viewEvent_newView_at {v r : ℕ} (hr : r < 3) :
    viewEvent v r = .tetra (.newView (fin3 r) v) := by
  simp only [viewEvent, hr, ↓reduceIte]

theorem viewEvent_proof_at {v : ℕ} {d s : Fin 4} (hd : d ≠ 3) (hs : s ≠ 3) :
    viewEvent v (3 + 3 * d.val + s.val) =
      .tetra (.deliver ⟨s, d, .proof ⟨v, prevVE v, none, prevVE v⟩⟩) := by
  have hdv : d.val < 3 := by rcases witness_fin4_cases d hd with rfl | rfl | rfl <;> decide
  have hsv : s.val < 3 := by rcases witness_fin4_cases s hs with rfl | rfl | rfl <;> decide
  have hdiv : (3 + 3 * d.val + s.val - 3) / 3 = d.val := by omega
  have hmod : (3 + 3 * d.val + s.val - 3) % 3 = s.val := by omega
  unfold viewEvent
  simp only [show ¬ 3 + 3 * d.val + s.val < 3 by omega, show 3 + 3 * d.val + s.val < 12 by omega,
    ↓reduceIte, hdiv, hmod, fin3_of_val hd, fin3_of_val hs]

theorem viewEvent_stutter_at {v r : ℕ} (hr : 12 ≤ r) (hbad : v % 4 = 3) :
    viewEvent v r = .tetra .stutter := by
  unfold viewEvent; simp only [show ¬ r < 3 by omega, show ¬ r < 12 by omega, hbad, ↓reduceIte]

theorem viewEvent_suggest_at {v r : ℕ} (hbad : v % 4 ≠ 3) (hr : r < 3) :
    viewEvent v (12 + r) =
      .tetra (.deliver ⟨fin3 r, witnessLeader v, .suggest ⟨v, prevVE v, none, prevVE v⟩⟩) := by
  unfold viewEvent
  simp only [show ¬ 12 + r < 3 by omega, show ¬ 12 + r < 12 by omega, hbad,
    show 12 + r < 15 by omega, ↓reduceIte, Nat.add_sub_cancel_left]

theorem viewEvent_propose_at {v : ℕ} (hbad : v % 4 ≠ 3) :
    viewEvent v 15 = .tetra (.propose (witnessLeader v) true) := by
  unfold viewEvent; simp [hbad]

theorem viewEvent_deliver_propose {v : ℕ} (hbad : v % 4 ≠ 3) {d : Fin 4} (hd : d ≠ 3) :
    viewEvent v (16 + 2 * d.val) = .tetra (.deliver ⟨witnessLeader v, d, .propose ⟨v, true⟩⟩) := by
  have hdv : d.val < 3 := by rcases witness_fin4_cases d hd with rfl | rfl | rfl <;> decide
  have hdiv : (16 + 2 * d.val - 16) / 2 = d.val := by omega
  have hmod : (16 + 2 * d.val - 16) % 2 = 0 := by omega
  unfold viewEvent
  simp only [show ¬ 16 + 2 * d.val < 3 by omega, show ¬ 16 + 2 * d.val < 12 by omega, hbad,
    show ¬ 16 + 2 * d.val < 15 by omega, show 16 + 2 * d.val ≠ 15 by omega,
    show 16 + 2 * d.val < 22 by omega, hmod, hdiv, fin3_of_val hd, ↓reduceIte]

theorem viewEvent_vote1_at {v : ℕ} (hbad : v % 4 ≠ 3) {p : Fin 4} (hp : p ≠ 3) :
    viewEvent v (17 + 2 * p.val) = .tetra (.vote1 p true) := by
  rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> unfold viewEvent <;> simp [hbad, fin3]

theorem viewEvent_deliver_vote1 {v : ℕ} (hbad : v % 4 ≠ 3) {d s : Fin 4}
    (hd : d ≠ 3) (hs : s ≠ 3) :
    viewEvent v (22 + 4 * d.val + s.val) = .tetra (.deliver ⟨s, d, .vote1 ⟨v, true⟩⟩) := by
  have hdv : d.val < 3 := by rcases witness_fin4_cases d hd with rfl | rfl | rfl <;> decide
  have hsv : s.val < 3 := by rcases witness_fin4_cases s hs with rfl | rfl | rfl <;> decide
  have hdiv : (22 + 4 * d.val + s.val - 22) / 4 = d.val := by omega
  have hmod : (22 + 4 * d.val + s.val - 22) % 4 = s.val := by omega
  unfold viewEvent
  simp only [show ¬ 22 + 4 * d.val + s.val < 3 by omega,
    show ¬ 22 + 4 * d.val + s.val < 12 by omega, hbad,
    show ¬ 22 + 4 * d.val + s.val < 15 by omega, show 22 + 4 * d.val + s.val ≠ 15 by omega,
    show ¬ 22 + 4 * d.val + s.val < 22 by omega, show 22 + 4 * d.val + s.val < 34 by omega,
    hmod, hdiv, hsv, fin3_of_val hd, fin3_of_val hs, ↓reduceIte]

theorem viewEvent_vote2_at {v : ℕ} (hbad : v % 4 ≠ 3) {p : Fin 4} (hp : p ≠ 3) :
    viewEvent v (25 + 4 * p.val) = .tetra (.vote2 p true) := by
  rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> unfold viewEvent <;> simp [hbad, fin3]

theorem viewEvent_deliver_vote2 {v : ℕ} (hbad : v % 4 ≠ 3) {d s : Fin 4}
    (hd : d ≠ 3) (hs : s ≠ 3) :
    viewEvent v (34 + 4 * d.val + s.val) = .tetra (.deliver ⟨s, d, .vote2 ⟨v, true⟩⟩) := by
  have hdv : d.val < 3 := by rcases witness_fin4_cases d hd with rfl | rfl | rfl <;> decide
  have hsv : s.val < 3 := by rcases witness_fin4_cases s hs with rfl | rfl | rfl <;> decide
  have hdiv : (34 + 4 * d.val + s.val - 34) / 4 = d.val := by omega
  have hmod : (34 + 4 * d.val + s.val - 34) % 4 = s.val := by omega
  unfold viewEvent
  simp only [show ¬ 34 + 4 * d.val + s.val < 3 by omega,
    show ¬ 34 + 4 * d.val + s.val < 12 by omega, hbad,
    show ¬ 34 + 4 * d.val + s.val < 15 by omega, show 34 + 4 * d.val + s.val ≠ 15 by omega,
    show ¬ 34 + 4 * d.val + s.val < 22 by omega, show ¬ 34 + 4 * d.val + s.val < 34 by omega,
    show 34 + 4 * d.val + s.val < 46 by omega,
    hmod, hdiv, hsv, fin3_of_val hd, fin3_of_val hs, ↓reduceIte]

theorem viewEvent_vote3_at {v : ℕ} (hbad : v % 4 ≠ 3) {p : Fin 4} (hp : p ≠ 3) :
    viewEvent v (37 + 4 * p.val) = .tetra (.vote3 p true) := by
  rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> unfold viewEvent <;> simp [hbad, fin3]

theorem viewEvent_deliver_vote3 {v : ℕ} (hbad : v % 4 ≠ 3) {d s : Fin 4}
    (hd : d ≠ 3) (hs : s ≠ 3) :
    viewEvent v (46 + 4 * d.val + s.val) = .tetra (.deliver ⟨s, d, .vote3 ⟨v, true⟩⟩) := by
  have hdv : d.val < 3 := by rcases witness_fin4_cases d hd with rfl | rfl | rfl <;> decide
  have hsv : s.val < 3 := by rcases witness_fin4_cases s hs with rfl | rfl | rfl <;> decide
  have hdiv : (46 + 4 * d.val + s.val - 46) / 4 = d.val := by omega
  have hmod : (46 + 4 * d.val + s.val - 46) % 4 = s.val := by omega
  unfold viewEvent
  simp only [show ¬ 46 + 4 * d.val + s.val < 3 by omega,
    show ¬ 46 + 4 * d.val + s.val < 12 by omega, hbad,
    show ¬ 46 + 4 * d.val + s.val < 15 by omega, show 46 + 4 * d.val + s.val ≠ 15 by omega,
    show ¬ 46 + 4 * d.val + s.val < 22 by omega, show ¬ 46 + 4 * d.val + s.val < 34 by omega,
    show ¬ 46 + 4 * d.val + s.val < 46 by omega, show 46 + 4 * d.val + s.val < 58 by omega,
    hmod, hdiv, hsv, fin3_of_val hd, fin3_of_val hs, ↓reduceIte]

theorem viewEvent_vote4_at {v : ℕ} (hbad : v % 4 ≠ 3) {p : Fin 4} (hp : p ≠ 3) :
    viewEvent v (49 + 4 * p.val) = .tetra (.vote4 p true) := by
  rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> unfold viewEvent <;> simp [hbad, fin3]

theorem viewEvent_deliver_vote4 {v : ℕ} (hbad : v % 4 ≠ 3) {d s : Fin 4}
    (hd : d ≠ 3) (hs : s ≠ 3) :
    viewEvent v (58 + 4 * d.val + s.val) = .tetra (.deliver ⟨s, d, .vote4 ⟨v, true⟩⟩) := by
  have hdv : d.val < 3 := by rcases witness_fin4_cases d hd with rfl | rfl | rfl <;> decide
  have hsv : s.val < 3 := by rcases witness_fin4_cases s hs with rfl | rfl | rfl <;> decide
  have hdiv : (58 + 4 * d.val + s.val - 58) / 4 = d.val := by omega
  have hmod : (58 + 4 * d.val + s.val - 58) % 4 = s.val := by omega
  unfold viewEvent
  simp only [show ¬ 58 + 4 * d.val + s.val < 3 by omega,
    show ¬ 58 + 4 * d.val + s.val < 12 by omega, hbad,
    show ¬ 58 + 4 * d.val + s.val < 15 by omega, show 58 + 4 * d.val + s.val ≠ 15 by omega,
    show ¬ 58 + 4 * d.val + s.val < 22 by omega, show ¬ 58 + 4 * d.val + s.val < 34 by omega,
    show ¬ 58 + 4 * d.val + s.val < 46 by omega, show ¬ 58 + 4 * d.val + s.val < 58 by omega,
    hmod, hdiv, hsv, fin3_of_val hd, fin3_of_val hs, ↓reduceIte]

theorem viewEvent_decide_at {v : ℕ} (hbad : v % 4 ≠ 3) {p : Fin 4} (hp : p ≠ 3) :
    viewEvent v (61 + 4 * p.val) = .tetra (.decide p true) := by
  rcases witness_fin4_cases p hp with rfl | rfl | rfl <;> unfold viewEvent <;> simp [hbad, fin3]

/-- Invariant holding at the start of every TetraBFT view `v ≥ 1` (immediately before
`newView 0 v`) for all correct processes `p ≠ 3`. -/
structure ViewStartInv (locked : Bool) (v : ℕ) (s : Fin 4 → FastProcState (Fin 4) Bool) : Prop where
  started : ∀ p : Fin 4, p ≠ 3 → (s p).startedTetra = true
  lock_eq : ∀ p : Fin 4, p ≠ 3 → (s p).lock = if locked then some true else none
  val_eq : ∀ p : Fin 4, p ≠ 3 → (s p).tetra.val = if locked then true else (p != 0)
  dec0_or_empty : ∀ p : Fin 4, p ≠ 3 →
    (locked = true ∧ (s p).decided0 = true) ∨ (locked = false ∧ ∀ q, (s p).rcvdCommit q = none)
  view_eq : ∀ p : Fin 4, p ≠ 3 → (s p).tetra.view = v - 1
  done_if_good : 1 ≤ v - 1 → (v - 1) % 4 ≠ 3 → ∀ p : Fin 4, p ≠ 3 →
    (s p).tetra.proposed = (p == witnessLeader (v - 1)) ∧ (s p).tetra.voted = true ∧
    (s p).tetra.sentVote2 = true ∧ (s p).tetra.sentVote3 = true ∧
    (s p).tetra.sentVote4 = true ∧ (s p).tetra.decidedInView = true
  v1_eq : ∀ p : Fin 4, p ≠ 3 → (s p).tetra.v1 = prevVE v
  prevV1_eq : ∀ p : Fin 4, p ≠ 3 → (s p).tetra.prevV1 = none
  v2_eq : ∀ p : Fin 4, p ≠ 3 → (s p).tetra.v2 = prevVE v
  prevV2_eq : ∀ p : Fin 4, p ≠ 3 → (s p).tetra.prevV2 = none
  v3_eq : ∀ p : Fin 4, p ≠ 3 → (s p).tetra.v3 = prevVE v
  v4_eq : ∀ p : Fin 4, p ≠ 3 → (s p).tetra.v4 = prevVE v
  rcvd3_none : ∀ p : Fin 4, p ≠ 3 →
    (s p).tetra.rcvdSuggest 3 = none ∧ (s p).tetra.rcvdProof 3 = none ∧
    (s p).tetra.rcvdPropose 3 = none ∧ (s p).tetra.rcvdVote1 3 = none ∧
    (s p).tetra.rcvdVote2 3 = none ∧ (s p).tetra.rcvdVote3 3 = none ∧
    (s p).tetra.rcvdVote4 3 = none
  rcvd_lt : ∀ p : Fin 4, p ≠ 3 → ∀ q : Fin 4,
    (∀ m, (s p).tetra.rcvdSuggest q = some m → m.view < v) ∧
    (∀ m, (s p).tetra.rcvdProof q = some m → m.view < v) ∧
    (∀ m, (s p).tetra.rcvdPropose q = some m → m.view < v) ∧
    (∀ m, (s p).tetra.rcvdVote1 q = some m → m.view < v) ∧
    (∀ m, (s p).tetra.rcvdVote2 q = some m → m.view < v) ∧
    (∀ m, (s p).tetra.rcvdVote3 q = some m → m.view < v) ∧
    (∀ m, (s p).tetra.rcvdVote4 q = some m → m.view < v)
  rcvd_lt_prev_if_bad : 1 ≤ v - 1 → (v - 1) % 4 = 3 → ∀ p : Fin 4, p ≠ 3 → ∀ q : Fin 4,
    (∀ m, (s p).tetra.rcvdVote1 q = some m → m.view < v - 1) ∧
    (∀ m, (s p).tetra.rcvdVote2 q = some m → m.view < v - 1) ∧
    (∀ m, (s p).tetra.rcvdVote3 q = some m → m.view < v - 1) ∧
    (∀ m, (s p).tetra.rcvdVote4 q = some m → m.view < v - 1)
  unlock_true : ∀ p : Fin 4, p ≠ 3 → ∀ q : Fin 4, ∀ e : VoteEntry Bool,
    ((s p).unlockVote2 q).Mem e → e.val = true

/-! ### Generic `applyFastEvent` frame lemmas -/

theorem run_const_range {α : Type*} (run : ℕ → Fin 4 → FastProcState (Fin 4) Bool)
    (f : FastProcState (Fin 4) Bool → α) (p : Fin 4) {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ r, a ≤ r → r < b → f (run (r + 1) p) = f (run r p)) :
    f (run b p) = f (run a p) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show a + (m + 1) = (a + m) + 1 by omega, hstep (a + m) (by omega) (by omega),
      ih (fun r h1 h2 ↦ hstep r h1 (by omega))]

private theorem applyFastEvent_tetra_field_eq {α : Type*} {initL : Fin 4}
    {s : Fin 4 → FastProcState (Fin 4) Bool} {ev : FastEvent (Fin 4) Bool} {p : Fin 4}
    (f : TetraProcState (Fin 4) Bool → α)
    (hval : ∀ st x, f { st with val := x } = f st)
    (hdel : ∀ st src m, f (st.receiveMsg src m) = f st)
    (hnv : ∀ w, ev = .tetra (.newView p w) → f ((s p).tetra.enterView w) = f (s p).tetra)
    (hpr : ∀ x, ev = .tetra (.propose p x) →
      f { (s p).tetra with proposed := true } = f (s p).tetra)
    (hv1 : ∀ x, ev = .tetra (.vote1 p x) → f ((s p).tetra.castVote1 x) = f (s p).tetra)
    (hv2 : ∀ x, ev = .tetra (.vote2 p x) → f ((s p).tetra.castVote2 x) = f (s p).tetra)
    (hv3 : ∀ x, ev = .tetra (.vote3 p x) → f ((s p).tetra.castVote3 x) = f (s p).tetra)
    (hv4 : ∀ x, ev = .tetra (.vote4 p x) → f ((s p).tetra.castVote4 x) = f (s p).tetra)
    (hdc : ∀ x, ev = .tetra (.decide p x) →
      f { (s p).tetra with decidedInView := true } = f (s p).tetra) :
    f (applyFastEvent initL s ev p).tetra = f (s p).tetra := by
  cases ev with
  | tetra tev =>
    cases tev with
    | newView q w =>
      by_cases hpq : p = q
      · subst hpq; simpa using hnv w rfl
      · simp [hpq]
    | deliver env =>
      by_cases hpd : p = env.dest
      · subst hpd; simpa using hdel (s env.dest).tetra env.src env.body
      · simp [hpd]
    | propose q x =>
      by_cases hpq : p = q
      · subst hpq; simpa using hpr x rfl
      · simp [hpq]
    | vote1 q x =>
      by_cases hpq : p = q
      · subst hpq; simpa using hv1 x rfl
      · simp [hpq]
    | vote2 q x =>
      by_cases hpq : p = q
      · subst hpq; simpa using hv2 x rfl
      · simp [hpq]
    | vote3 q x =>
      by_cases hpq : p = q
      · subst hpq; simpa using hv3 x rfl
      · simp [hpq]
    | vote4 q x =>
      by_cases hpq : p = q
      · subst hpq; simpa using hv4 x rfl
      · simp [hpq]
    | decide q x =>
      by_cases hpq : p = q
      · subst hpq; simpa using hdc x rfl
      · simp [hpq]
    | stutter => rfl
  | deliverView0 env =>
    by_cases hpd : p = env.dest
    · subst hpd; simp
    · simp [hpd]
  | lockCommit q x =>
    by_cases hpq : p = q
    · subst hpq; simp only [applyFastEvent_lockCommit, Function.update_self]
      exact hval (s p).tetra x
    · simp [hpq]
  | sendFastPropose q | vote0 q _ | decideView0 q _ | timeout q | unlock q =>
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq]

theorem applyFastEvent_view_eq {initL : Fin 4} {s : Fin 4 → FastProcState (Fin 4) Bool}
    {ev : FastEvent (Fin 4) Bool} {p : Fin 4} (h : ∀ w, ev ≠ .tetra (.newView p w)) :
    (applyFastEvent initL s ev p).tetra.view = (s p).tetra.view :=
  applyFastEvent_tetra_field_eq (·.view) (fun _ _ ↦ rfl) (fun _ _ _ ↦ by simp)
    (fun w hw ↦ absurd hw (h w)) (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)

theorem applyFastEvent_rcvd_eq {α : Type*} {initL : Fin 4}
    {s : Fin 4 → FastProcState (Fin 4) Bool} {ev : FastEvent (Fin 4) Bool} {p q : Fin 4}
    (field : TetraProcState (Fin 4) Bool → Fin 4 → Option α)
    (hother : (∀ st v, field (st.enterView v) = field st) ∧
      (∀ st x, field { st with val := x } = field st) ∧
      (∀ st, field { st with proposed := true } = field st) ∧
      (∀ st x, field (st.castVote1 x) = field st) ∧
      (∀ st x, field (st.castVote2 x) = field st) ∧
      (∀ st x, field (st.castVote3 x) = field st) ∧
      (∀ st x, field (st.castVote4 x) = field st) ∧
      (∀ st, field { st with decidedInView := true } = field st))
    (hdel : ∀ env, ev = .tetra (.deliver env) → env.dest = p →
      field ((s p).tetra.receiveMsg env.src env.body) q = field (s p).tetra q) :
    field (applyFastEvent initL s ev p).tetra q = field (s p).tetra q := by
  cases ev with
  | tetra tev =>
    cases tev with
    | deliver env =>
      by_cases hpd : p = env.dest
      · subst hpd; simp only [applyFastEvent_tetra_deliver, Function.update_self,
          FastProcState.receiveTetra_tetra]; exact hdel env rfl rfl
      · simp [hpd]
    | newView r w => by_cases hpr : p = r <;> [subst hpr; skip] <;> simp [*, hother.1]
    | propose r _ => by_cases hpr : p = r <;> [subst hpr; skip] <;> simp [*, hother.2.2.1]
    | vote1 r _ => by_cases hpr : p = r <;> [subst hpr; skip] <;> simp [*, hother.2.2.2.1]
    | vote2 r _ => by_cases hpr : p = r <;> [subst hpr; skip] <;> simp [*, hother.2.2.2.2.1]
    | vote3 r _ => by_cases hpr : p = r <;> [subst hpr; skip] <;> simp [*, hother.2.2.2.2.2.1]
    | vote4 r _ => by_cases hpr : p = r <;> [subst hpr; skip] <;> simp [*, hother.2.2.2.2.2.2.1]
    | decide r _ => by_cases hpr : p = r <;> [subst hpr; skip] <;> simp [*, hother.2.2.2.2.2.2.2]
    | stutter => rfl
  | deliverView0 env => by_cases hpd : p = env.dest <;> [subst hpd; skip] <;> simp [*]
  | lockCommit r x =>
    by_cases hpr : p = r
    · subst hpr; simp only [applyFastEvent_lockCommit, Function.update_self]
      exact congrFun (hother.2.1 (s p).tetra x) q
    · simp [hpr]
  | sendFastPropose r | vote0 r _ | decideView0 r _ | timeout r | unlock r =>
    by_cases hpr : p = r <;> [subst hpr; skip] <;> simp [*]

theorem applyFastEvent_proposed_eq {initL : Fin 4} {s : Fin 4 → FastProcState (Fin 4) Bool}
    {ev : FastEvent (Fin 4) Bool} {p : Fin 4}
    (h1 : ∀ w, ev ≠ .tetra (.newView p w)) (h2 : ∀ x, ev ≠ .tetra (.propose p x)) :
    (applyFastEvent initL s ev p).tetra.proposed = (s p).tetra.proposed :=
  applyFastEvent_tetra_field_eq (·.proposed) (fun _ _ ↦ rfl) (fun _ _ _ ↦ by simp)
    (fun w hw ↦ absurd hw (h1 w)) (fun x hx ↦ absurd hx (h2 x)) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)

theorem applyFastEvent_v1_eq {initL : Fin 4} {s : Fin 4 → FastProcState (Fin 4) Bool}
    {ev : FastEvent (Fin 4) Bool} {p : Fin 4}
    (h1 : ∀ w, ev ≠ .tetra (.newView p w)) (h2 : ∀ x, ev ≠ .tetra (.vote1 p x)) :
    (applyFastEvent initL s ev p).tetra.voted = (s p).tetra.voted ∧
    (applyFastEvent initL s ev p).tetra.v1 = (s p).tetra.v1 ∧
    (applyFastEvent initL s ev p).tetra.prevV1 = (s p).tetra.prevV1 :=
  ⟨applyFastEvent_tetra_field_eq (·.voted) (fun _ _ ↦ rfl) (fun _ _ _ ↦ by simp)
      (fun w hw ↦ absurd hw (h1 w)) (fun _ _ ↦ rfl) (fun x hx ↦ absurd hx (h2 x))
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ rfl),
   applyFastEvent_tetra_field_eq (·.v1) (fun _ _ ↦ rfl) (fun _ _ _ ↦ by simp)
      (fun w hw ↦ absurd hw (h1 w)) (fun _ _ ↦ rfl) (fun x hx ↦ absurd hx (h2 x))
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ rfl),
   applyFastEvent_tetra_field_eq (·.prevV1) (fun _ _ ↦ rfl) (fun _ _ _ ↦ by simp)
      (fun w hw ↦ absurd hw (h1 w)) (fun _ _ ↦ rfl) (fun x hx ↦ absurd hx (h2 x))
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)⟩

theorem applyFastEvent_v2_eq {initL : Fin 4} {s : Fin 4 → FastProcState (Fin 4) Bool}
    {ev : FastEvent (Fin 4) Bool} {p : Fin 4}
    (h1 : ∀ w, ev ≠ .tetra (.newView p w)) (h2 : ∀ x, ev ≠ .tetra (.vote2 p x)) :
    (applyFastEvent initL s ev p).tetra.sentVote2 = (s p).tetra.sentVote2 ∧
    (applyFastEvent initL s ev p).tetra.v2 = (s p).tetra.v2 ∧
    (applyFastEvent initL s ev p).tetra.prevV2 = (s p).tetra.prevV2 :=
  ⟨applyFastEvent_tetra_field_eq (·.sentVote2) (fun _ _ ↦ rfl) (fun _ _ _ ↦ by simp)
      (fun w hw ↦ absurd hw (h1 w)) (fun _ _ ↦ rfl) (fun _ _ ↦ by simp)
      (fun x hx ↦ absurd hx (h2 x)) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ rfl),
   applyFastEvent_tetra_field_eq (·.v2) (fun _ _ ↦ rfl) (fun _ _ _ ↦ by simp)
      (fun w hw ↦ absurd hw (h1 w)) (fun _ _ ↦ rfl) (fun _ _ ↦ by simp)
      (fun x hx ↦ absurd hx (h2 x)) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ rfl),
   applyFastEvent_tetra_field_eq (·.prevV2) (fun _ _ ↦ rfl) (fun _ _ _ ↦ by simp)
      (fun w hw ↦ absurd hw (h1 w)) (fun _ _ ↦ rfl) (fun _ _ ↦ by simp)
      (fun x hx ↦ absurd hx (h2 x)) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)⟩

theorem applyFastEvent_v3_eq {initL : Fin 4} {s : Fin 4 → FastProcState (Fin 4) Bool}
    {ev : FastEvent (Fin 4) Bool} {p : Fin 4}
    (h1 : ∀ w, ev ≠ .tetra (.newView p w)) (h2 : ∀ x, ev ≠ .tetra (.vote3 p x)) :
    (applyFastEvent initL s ev p).tetra.sentVote3 = (s p).tetra.sentVote3 ∧
    (applyFastEvent initL s ev p).tetra.v3 = (s p).tetra.v3 :=
  ⟨applyFastEvent_tetra_field_eq (·.sentVote3) (fun _ _ ↦ rfl) (fun _ _ _ ↦ by simp)
      (fun w hw ↦ absurd hw (h1 w)) (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      (fun x hx ↦ absurd hx (h2 x)) (fun _ _ ↦ by simp) (fun _ _ ↦ rfl),
   applyFastEvent_tetra_field_eq (·.v3) (fun _ _ ↦ rfl) (fun _ _ _ ↦ by simp)
      (fun w hw ↦ absurd hw (h1 w)) (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      (fun x hx ↦ absurd hx (h2 x)) (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)⟩

theorem applyFastEvent_v4_eq {initL : Fin 4} {s : Fin 4 → FastProcState (Fin 4) Bool}
    {ev : FastEvent (Fin 4) Bool} {p : Fin 4}
    (h1 : ∀ w, ev ≠ .tetra (.newView p w)) (h2 : ∀ x, ev ≠ .tetra (.vote4 p x)) :
    (applyFastEvent initL s ev p).tetra.sentVote4 = (s p).tetra.sentVote4 ∧
    (applyFastEvent initL s ev p).tetra.v4 = (s p).tetra.v4 :=
  ⟨applyFastEvent_tetra_field_eq (·.sentVote4) (fun _ _ ↦ rfl) (fun _ _ _ ↦ by simp)
      (fun w hw ↦ absurd hw (h1 w)) (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      (fun _ _ ↦ by simp) (fun x hx ↦ absurd hx (h2 x)) (fun _ _ ↦ rfl),
   applyFastEvent_tetra_field_eq (·.v4) (fun _ _ ↦ rfl) (fun _ _ _ ↦ by simp)
      (fun w hw ↦ absurd hw (h1 w)) (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      (fun _ _ ↦ by simp) (fun x hx ↦ absurd hx (h2 x)) (fun _ _ ↦ rfl)⟩

theorem applyFastEvent_dec_eq {initL : Fin 4} {s : Fin 4 → FastProcState (Fin 4) Bool}
    {ev : FastEvent (Fin 4) Bool} {p : Fin 4}
    (h1 : ∀ w, ev ≠ .tetra (.newView p w)) (h2 : ∀ x, ev ≠ .tetra (.decide p x)) :
    (applyFastEvent initL s ev p).tetra.decidedInView = (s p).tetra.decidedInView :=
  applyFastEvent_tetra_field_eq (·.decidedInView) (fun _ _ ↦ rfl) (fun _ _ _ ↦ by simp)
    (fun w hw ↦ absurd hw (h1 w)) (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun x hx ↦ absurd hx (h2 x))

/-- Persistent fields across all `r ≤ 70` of a single view block. -/
theorem viewBlock_pers {initL : Fin 4} {locked : Bool} {v : ℕ}
    {s₀ : Fin 4 → FastProcState (Fin 4) Bool} (hinv : ViewStartInv locked v s₀) :
    let run : ℕ → Fin 4 → FastProcState (Fin 4) Bool :=
      Nat.rec s₀ (fun r st ↦ applyFastEvent initL st (viewEvent v r))
    ∀ r ≤ viewLen, ∀ p : Fin 4, p ≠ 3 →
      (run r p).startedTetra = true ∧
      (run r p).lock = (if locked then some true else none) ∧
      (run r p).tetra.val = (if locked then true else (p != 0)) ∧
      ((locked = true ∧ (run r p).decided0 = true) ∨
        (locked = false ∧ ∀ q, (run r p).rcvdCommit q = none)) ∧
      (∀ q e, ((run r p).unlockVote2 q).Mem e → e.val = true) ∧
      ((run r p).tetra.rcvdSuggest 3 = none ∧ (run r p).tetra.rcvdProof 3 = none ∧
        (run r p).tetra.rcvdPropose 3 = none ∧ (run r p).tetra.rcvdVote1 3 = none ∧
        (run r p).tetra.rcvdVote2 3 = none ∧ (run r p).tetra.rcvdVote3 3 = none ∧
        (run r p).tetra.rcvdVote4 3 = none) := by
  intro run r hr
  induction r with
  | zero =>
    intro p hp
    exact ⟨hinv.started p hp, hinv.lock_eq p hp, hinv.val_eq p hp, hinv.dec0_or_empty p hp,
      hinv.unlock_true p hp, hinv.rcvd3_none p hp⟩
  | succ r ih =>
    intro p hp
    obtain ⟨hst, hlk, hval, hdec0, hunl, hr3⟩ := ih (Nat.le_of_succ_le hr) p hp
    have hstep : ∀ ev : FastEvent (Fin 4) Bool,
        (match ev with
        | .tetra (.deliver env) =>
          env.src ≠ 3 ∧
          (match env.body with
          | .suggest pl =>
            (∀ e, pl.v2 = some e → e.val = true) ∧ (∀ e, pl.prevV2 = some e → e.val = true)
          | .vote2 e => e.val = true
          | _ => True)
        | .tetra _ => True
        | _ => False) →
        let st' := applyFastEvent initL (run r) ev p
        st'.startedTetra = true ∧ st'.lock = (if locked then some true else none) ∧
        st'.tetra.val = (if locked then true else (p != 0)) ∧
        ((locked = true ∧ st'.decided0 = true) ∨ (locked = false ∧ ∀ q, st'.rcvdCommit q = none)) ∧
        (∀ q e, (st'.unlockVote2 q).Mem e → e.val = true) ∧
        (st'.tetra.rcvdSuggest 3 = none ∧ st'.tetra.rcvdProof 3 = none ∧
          st'.tetra.rcvdPropose 3 = none ∧ st'.tetra.rcvdVote1 3 = none ∧
          st'.tetra.rcvdVote2 3 = none ∧ st'.tetra.rcvdVote3 3 = none ∧
          st'.tetra.rcvdVote4 3 = none) := by
      intro ev hc
      cases ev with
      | tetra tev =>
        cases tev with
        | deliver env =>
          rcases hc with ⟨hsrc3, hbody⟩
          by_cases hpd : p = env.dest
          · subst hpd
            refine ⟨by simp [applyFastEvent, hst], by simp [applyFastEvent, hlk],
              by simp [applyFastEvent, hval], ?_, ?_, ?_⟩
            · rcases hdec0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left; exact ⟨h1, by simp [h2]⟩
              · right; exact ⟨h1, fun q ↦ by simp [h2]⟩
            · intro q e hm
              simp only [applyFastEvent_tetra_deliver, Function.update_self] at hm
              cases hb : env.body with
              | vote2 entry =>
                rw [hb, FastProcState.receiveTetra_unlockVote2_vote2] at hm
                rw [hb] at hbody; dsimp only at hbody
                by_cases hqs : q = env.src
                · subst hqs; rw [Function.update_self] at hm
                  rcases TwoLatestVote2.mem_insert_subset hm with rfl | hm'
                  · exact hbody
                  · exact hunl env.src e hm'
                · rw [Function.update_of_ne hqs] at hm; exact hunl q e hm
              | suggest pl =>
                rw [hb, FastProcState.receiveTetra_unlockVote2_suggest] at hm
                rw [hb] at hbody; dsimp only at hbody
                by_cases hqs : q = env.src
                · subst hqs; rw [Function.update_self] at hm
                  rcases TwoLatestVote2.mem_insertOpt_subset hm with hs2 | hm2
                  · exact hbody.2 e hs2
                  · rcases TwoLatestVote2.mem_insertOpt_subset hm2 with hs1 | hm1
                    · exact hbody.1 e hs1
                    · exact hunl env.src e hm1
                · rw [Function.update_of_ne hqs] at hm; exact hunl q e hm
              | _ => rw [hb] at hm; simp only [FastProcState.receiveTetra_unlockVote2_proof,
                  FastProcState.receiveTetra_unlockVote2_propose,
                  FastProcState.receiveTetra_unlockVote2_vote1,
                  FastProcState.receiveTetra_unlockVote2_vote3,
                  FastProcState.receiveTetra_unlockVote2_vote4] at hm; exact hunl q e hm
            · have hne3 : (3 : Fin 4) ≠ env.src := hsrc3.symm
              cases hbm : env.body <;> simp [hbm, hne3, hr3]
          · simp only [applyFastEvent_tetra_deliver, Function.update_of_ne hpd]
            exact ⟨hst, hlk, hval, hdec0, hunl, hr3⟩
        | stutter => exact ⟨hst, hlk, hval, hdec0, hunl, hr3⟩
        | newView q _ | propose q _ | vote1 q _ | vote2 q _ | vote3 q _ | vote4 q _ | decide q _ =>
          by_cases hpq : p = q
          · subst hpq; simpa [hst, hlk, hval, hdec0, hr3] using hunl
          · simp only [applyFastEvent, Function.update_of_ne hpq]
            exact ⟨hst, hlk, hval, hdec0, hunl, hr3⟩
      | _ => exact False.elim hc
    apply hstep (viewEvent v r)
    rcases viewEvent_cases v r with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
      ⟨_, _, hne, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
      ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> rw [h]
    all_goals
      first | exact trivial | exact ⟨fin3_ne_three _, trivial⟩ | exact ⟨fin3_ne_three _, rfl⟩ |
        exact ⟨fin3_ne_three _, fun _ he ↦ prevVE_val_true he, fun _ he ↦ by cases he⟩ |
        exact ⟨by rw [witnessLeader_eq]; simp [Fin.ext_iff]; omega, trivial⟩

end Papers.arxiv_2606_03754

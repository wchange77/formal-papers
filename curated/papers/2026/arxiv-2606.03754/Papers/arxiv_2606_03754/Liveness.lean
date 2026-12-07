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

public import Papers.arxiv_2606_03754.Equiv
import Mathlib.Tactic.Linarith

/-!
# Fast TetraBFT Good-Case Latency (`3δ`) and Full Liveness (Theorem 1)

This module formalizes the two remaining main guarantees of Fast TetraBFT (`arXiv:2606.03754`,
§1, §4, and §5) unconditionally under standard Lean axioms:

## Main results

* `fast_good_case_latency` (§1, §4): when the initial leader is correct, the network is synchronous
  from the start (`GST ≤ E.times 0`), the initial leader broadcasts `FAST_PROPOSE` at `E.times 0`,
  and every correct process sets its conservative `3Δ` timer (`δ < Δ`) at `E.times 0`, every
  correct process decides `initVal initLeader` in view `0` within `3δ`.
* `fast_liveness` (Theorem 1, `thm:liveness`, §5): under partial synchrony, resilience
  `3 * f + 1 ≤ |P|`, `|F| ≤ f`, valid initial values, and round-robin leader rotation, every
  correct process eventually decides.
-/

public section

namespace Papers.arxiv_2606_03754

open Cslib.Distributed.AsyncByzantine (Envelope)

section FastLivenessHelpers

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
variable {valid : V → Prop} {initLeader : P} {leader : ℕ → P}
variable {f : ℕ} {F : Finset P} {initVal : P → V}

/-! ### View monotonicity, receive persistence, and flag-flip helpers for `FastExecution` -/

/-- `tetra.view` never decreases in a single step of `FastExecution`. -/
theorem fast_tetra_view_step_le (E : FastExecution valid initLeader leader f F initVal)
    (p : P) (k : ℕ) : (E.states k p).tetra.view ≤ (E.states (k + 1) p).tetra.view := by
  rcases fast_local_step_cases E k p with hs | ⟨_, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ |
    ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, _, _, hlt, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ <;>
    try (simp [hs]; done)
  rw [hs]; exact le_of_lt hlt

/-- `tetra.view` is monotone in step index for every process in `FastExecution`. -/
theorem fast_tetra_view_mono (E : FastExecution valid initLeader leader f F initVal) (p : P) :
    Monotone (fun k ↦ (E.states k p).tetra.view) :=
  monotone_nat_of_le_succ (fast_tetra_view_step_le E p)

/-- After `.newView p v` at step `j`, `(E.states k p).tetra.view ≥ v` for all `k > j`. -/
theorem fast_tetra_view_ge_after_newView (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {j v : ℕ} (hev : E.events j = .tetra (.newView p v)) {k : ℕ} (hk : j < k) :
    v ≤ (E.states k p).tetra.view := by
  have hs := E.step_valid j; rw [hev] at hs
  have hv1 : (E.states (j + 1) p).tetra.view = v := by
    rw [hs.2.2.2.2]; simp
  exact hv1 ▸ fast_tetra_view_mono E p (by omega)

/-- A process can enter a given view `v` at most once in `FastExecution`. -/
theorem fast_newView_unique (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k₁ k₂ v : ℕ}
    (h₁ : E.events k₁ = .tetra (.newView p v)) (h₂ : E.events k₂ = .tetra (.newView p v)) :
    k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hge := fast_tetra_view_ge_after_newView E h₁ hlt
    have hs := E.step_valid k₂; rw [h₂] at hs; have := hs.2.2.2.1; omega
  · have hge := fast_tetra_view_ge_after_newView E h₂ hgt
    have hs := E.step_valid k₁; rw [h₁] at hs; have := hs.2.2.2.1; omega

/-- If `(E.states k p).tetra.view > v` for `p ∉ F`, then `p` entered some view `v' > v` before
step `k`. -/
theorem fast_tetra_exists_newView_of_view_gt (E : FastExecution valid initLeader leader f F initVal)
    {p : P} (hp : p ∉ F) {k v : ℕ} (hgt : v < (E.states k p).tetra.view) :
    ∃ j < k, ∃ v' > v, E.events j = .tetra (.newView p v') := by
  induction k with
  | zero => rw [E.init_eq p hp] at hgt; simp at hgt
  | succ k ih =>
    by_cases hk : v < (E.states k p).tetra.view
    · obtain ⟨j, hj, v', hv', hev⟩ := ih hk; exact ⟨j, Nat.lt_succ_of_lt hj, v', hv', hev⟩
    · rcases fast_local_step_cases E k p with hs | ⟨_, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ |
        ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨v', hev, _, _, _, hs⟩ |
        ⟨_, _, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ |
        ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ <;>
        try (simp [hs] at hgt; omega)
      rw [hs, TetraProcState.enterView_view] at hgt
      exact ⟨k, Nat.lt_succ_self k, v', hgt, hev⟩

/-- If `p ∉ F` does not enter any view `> v` until strictly after time `T`, then at every step `k`
with `E.times k ≤ T` we have `(E.states k p).tetra.view ≤ v`. -/
theorem fast_tetra_view_stays_le (E : FastExecution valid initLeader leader f F initVal)
    {p : P} (hp : p ∉ F) {v : ℕ} {T : ℝ}
    (hstay : ∀ k v', E.events k = .tetra (.newView p v') → v < v' → T < E.times k)
    {k : ℕ} (ht : E.times k ≤ T) : (E.states k p).tetra.view ≤ v := by
  by_contra hgt; push Not at hgt
  obtain ⟨j, hj, v', hv', hev⟩ := fast_tetra_exists_newView_of_view_gt E hp hgt
  have h1 := hstay j v' hev hv'
  have h2 := E.times_mono (le_of_lt hj)
  linarith

/-- Generic receive-buffer monotonicity after delivering a TetraBFT message in `FastExecution`. -/
theorem fast_tetra_rcvd_ge_after_deliver {α : Type*}
    (E : FastExecution valid initLeader leader f F initVal)
    (field : TetraProcState P V → P → Option α) (getView : α → ℕ)
    (ext : TetraMsg V → Option α)
    (hrec_eq : ∀ st src msg,
      field (st.receiveMsg src msg) src =
        match ext msg with
        | some x => updateByView getView (field st src) x
        | none => field st src)
    (hrec_ne : ∀ st src msg t, t ≠ src → field (st.receiveMsg src msg) t = field st t)
    (hother : (∀ st v, field (st.enterView v) = field st) ∧
      (∀ st x, field { st with val := x } = field st) ∧
      (∀ st, field { st with proposed := true } = field st) ∧
      (∀ st x, field (st.castVote1 x) = field st) ∧
      (∀ st x, field (st.castVote2 x) = field st) ∧
      (∀ st x, field (st.castVote3 x) = field st) ∧
      (∀ st x, field (st.castVote4 x) = field st) ∧
      (∀ st, field { st with decidedInView := true } = field st))
    {kd k : ℕ} {env : Envelope P (TetraMsg V)} {a : α}
    (hdel : E.events kd = .tetra (.deliver env)) (hext : ext env.body = some a)
    (hkle : kd < k) :
    ∃ b, field (E.states k env.dest).tetra env.src = some b ∧ getView a ≤ getView b := by
  have hstep_mono : ∀ j x, field (E.states j env.dest).tetra env.src = some x →
      ∃ y, field (E.states (j + 1) env.dest).tetra env.src = some y ∧ getView x ≤ getView y := by
    intro j x hx
    rcases fast_local_step_cases E j env.dest with hs | ⟨_, _, hs⟩ | ⟨_, _, _, hs⟩ |
      ⟨_, _, _, hs⟩ | ⟨x', _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ |
      ⟨_, _, _, _, _, hs⟩ | ⟨env', _, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ |
      ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩
    · exact ⟨x, by rw [hs]; exact hx, le_rfl⟩
    · exact ⟨x, by rw [hs]; exact hx, le_rfl⟩
    · exact ⟨x, by rw [hs, FastProcState.receiveView0_tetra]; exact hx, le_rfl⟩
    · exact ⟨x, by rw [hs]; exact hx, le_rfl⟩
    · exact ⟨x, by
        rw [hs, show ((E.states j env.dest).lockVal x').tetra =
          { (E.states j env.dest).tetra with val := x' } from rfl, hother.2.1]; exact hx, le_rfl⟩
    · exact ⟨x, by rw [hs]; exact hx, le_rfl⟩
    · exact ⟨x, by rw [hs, FastProcState.startTetra_tetra]; exact hx, le_rfl⟩
    · exact ⟨x, by rw [hs]; exact hx, le_rfl⟩
    · exact ⟨x, by rw [hs]; dsimp only; rw [hother.1]; exact hx, le_rfl⟩
    · rw [hs, FastProcState.receiveTetra_tetra]
      by_cases hsrc : env.src = env'.src
      · rw [hsrc, hrec_eq]
        cases hxt : ext env'.body with
        | none => rw [← hsrc]; exact ⟨x, hx, le_rfl⟩
        | some inc =>
          rw [← hsrc, hx]; simp only [updateByView_some]
          split_ifs with hlt
          · exact ⟨inc, rfl, le_of_lt hlt⟩
          · exact ⟨x, rfl, le_rfl⟩
      · rw [hrec_ne _ _ _ _ hsrc]; exact ⟨x, hx, le_rfl⟩
    · exact ⟨x, by rw [hs]; dsimp only; rw [hother.2.2.1]; exact hx, le_rfl⟩
    · exact ⟨x, by rw [hs]; dsimp only; rw [hother.2.2.2.1]; exact hx, le_rfl⟩
    · exact ⟨x, by rw [hs]; dsimp only; rw [hother.2.2.2.2.1]; exact hx, le_rfl⟩
    · exact ⟨x, by rw [hs]; dsimp only; rw [hother.2.2.2.2.2.1]; exact hx, le_rfl⟩
    · exact ⟨x, by rw [hs]; dsimp only; rw [hother.2.2.2.2.2.2.1]; exact hx, le_rfl⟩
    · exact ⟨x, by rw [hs]; dsimp only; rw [hother.2.2.2.2.2.2.2]; exact hx, le_rfl⟩
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hkd : k = kd
    · subst hkd
      have hs := E.step_valid k; rw [hdel] at hs
      rw [hs.2.2, Function.update_self, FastProcState.receiveTetra_tetra, hrec_eq, hext]
      cases hcur : field (E.states k env.dest).tetra env.src with
      | none => exact ⟨a, rfl, le_rfl⟩
      | some old =>
        simp only [updateByView_some]
        split_ifs with hlt
        · exact ⟨a, rfl, le_rfl⟩
        · exact ⟨old, rfl, by omega⟩
    · obtain ⟨b, hb, hle⟩ := ih (by omega)
      obtain ⟨c, hc, hbc⟩ := hstep_mono k b hb
      exact ⟨c, hc, le_trans hle hbc⟩

/-- Flag flip for `tetra.proposed` in `FastExecution`. -/
theorem fast_proposed_flip (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k : ℕ} (hf : (E.states k p).tetra.proposed = false)
    (ht : (E.states (k + 1) p).tetra.proposed = true) :
    ∃ x, E.events k = .tetra (.propose p x) := by
  rcases fast_local_step_cases E k p with hs | ⟨_, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ |
    ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨x, hev, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩
  all_goals try (rw [hs] at ht; simp [hf] at ht; done)
  exact ⟨x, hev⟩

/-- Flag flip for `tetra.voted` in `FastExecution`. -/
theorem fast_voted_flip (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k : ℕ} (hf : (E.states k p).tetra.voted = false)
    (ht : (E.states (k + 1) p).tetra.voted = true) :
    ∃ x, E.events k = .tetra (.vote1 p x) := by
  rcases fast_local_step_cases E k p with hs | ⟨_, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ |
    ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨x, hev, _, hs⟩ | ⟨_, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩
  all_goals try (rw [hs] at ht; simp [hf] at ht; done)
  exact ⟨x, hev⟩

/-- Flag flip for `tetra.sentVote2` in `FastExecution`. -/
theorem fast_sentVote2_flip (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k : ℕ} (hf : (E.states k p).tetra.sentVote2 = false)
    (ht : (E.states (k + 1) p).tetra.sentVote2 = true) :
    ∃ x, E.events k = .tetra (.vote2 p x) := by
  rcases fast_local_step_cases E k p with hs | ⟨_, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ |
    ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨x, hev, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩
  all_goals try (rw [hs] at ht; simp [hf] at ht; done)
  exact ⟨x, hev⟩

/-- Flag flip for `tetra.sentVote3` in `FastExecution`. -/
theorem fast_sentVote3_flip (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k : ℕ} (hf : (E.states k p).tetra.sentVote3 = false)
    (ht : (E.states (k + 1) p).tetra.sentVote3 = true) :
    ∃ x, E.events k = .tetra (.vote3 p x) := by
  rcases fast_local_step_cases E k p with hs | ⟨_, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ |
    ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ |
    ⟨x, hev, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩
  all_goals try (rw [hs] at ht; simp [hf] at ht; done)
  exact ⟨x, hev⟩

/-- Flag flip for `tetra.sentVote4` in `FastExecution`. -/
theorem fast_sentVote4_flip (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k : ℕ} (hf : (E.states k p).tetra.sentVote4 = false)
    (ht : (E.states (k + 1) p).tetra.sentVote4 = true) :
    ∃ x, E.events k = .tetra (.vote4 p x) := by
  rcases fast_local_step_cases E k p with hs | ⟨_, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ |
    ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨x, hev, _, _, hs⟩ | ⟨_, _, _, _, hs⟩
  all_goals try (rw [hs] at ht; simp [hf] at ht; done)
  exact ⟨x, hev⟩

/-- Flag flip for `tetra.decidedInView` in `FastExecution`. -/
theorem fast_decidedInView_flip (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k : ℕ} (hf : (E.states k p).tetra.decidedInView = false)
    (ht : (E.states (k + 1) p).tetra.decidedInView = true) :
    ∃ x, E.events k = .tetra (.decide p x) := by
  rcases fast_local_step_cases E k p with hs | ⟨_, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ |
    ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ | ⟨x, hev, _, _, hs⟩
  all_goals try (rw [hs] at ht; simp [hf] at ht; done)
  exact ⟨x, hev⟩

/-! ### Good-Case Latency `3δ` (`arXiv:2606.03754`, §1 & §4) -/

/-- **Good-Case Latency (`3δ`)** (`arXiv:2606.03754`, §1 & §4):
When the initial leader is correct, the network is synchronous from the start (`GST ≤ E.times 0`),
the initial leader broadcasts `FAST_PROPOSE` at time `E.times 0`, and every correct process sets
its conservative `3Δ` timeout timer (`δ < Δ`) at time `E.times 0`, every correct process decides
`initVal initLeader` in view `0` within `3δ`. -/
theorem fast_good_case_latency (E : FastExecution valid initLeader leader f F initVal)
    (ps : FastPartialSync E)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    (hinitValid : ∀ p ∉ F, valid (initVal p))
    (hleader_corr : initLeader ∉ F)
    (hsync0 : ps.gst ≤ E.times 0)
    (hstart : ∃ k₀, E.events k₀ = .sendFastPropose initLeader ∧ E.times k₀ = E.times 0)
    (htimer : ∀ p ∉ F, ∀ k, E.events k = .timeout p → E.times 0 + 3 * ps.Δ ≤ E.times k) :
    ∀ p ∉ F, ∃ k, E.events k = .decideView0 p (initVal initLeader) ∧
      E.times k ≤ E.times 0 + 3 * ps.δ := by
  classical
  let C := Finset.univ \ F
  have hC_card : quorumSize P f ≤ C.card := correct_card_ge_quorum hF
  have hδ : 0 < ps.δ := ps.delta_pos
  have hδΔ : ps.δ < ps.Δ := ps.delta_lt_Delta
  let x := initVal initLeader
  obtain ⟨k₀, hk₀_ev, hk₀_t⟩ := hstart
  -- No correct process times out at or before `E.times 0 + 3 * ps.δ`.
  have hnot_st : ∀ p ∉ F, ∀ k, E.times k ≤ E.times 0 + 3 * ps.δ →
      (E.states (k + 1) p).startedTetra = false := by
    intro p hpF k hk
    by_contra hne
    have htr : (E.states (k + 1) p).startedTetra = true := by
      cases h : (E.states (k + 1) p).startedTetra <;> simp_all
    obtain ⟨jt, hjt_lt, hjt_ev⟩ := fast_exists_timeout_of_startedTetra E hpF htr
    have h1 := htimer p hpF jt hjt_ev
    have h2 := E.times_mono (show jt ≤ k by omega)
    linarith
  -- At step `k₀`, `initLeader` has not locked yet, so `(E.states k₀ initLeader).tetra.val = x`.
  have hval_k₀ : (E.states k₀ initLeader).tetra.val = x := by
    apply fast_tetra_val_eq_init_of_no_lock E hleader_corr
    intro j hj y hlock
    have hs := E.step_valid j; rw [hlock] at hs
    rcases hs with ⟨_, ⟨_, _, Q, hQ, hQv⟩, _⟩
    obtain ⟨s, hsQ, hsF⟩ := blocking_has_correct hres hF
      (le_trans (by rw [blockingSize_eq, quorumSize_eq]; omega) hQ)
    obtain ⟨jv, hjv_lt, hjv_ev⟩ := fast_rcvdVote0_auth E hleader_corr hsF (hQv s hsQ)
    have hsv := E.step_valid jv; rw [hjv_ev] at hsv
    obtain ⟨kf, hkf_lt, hkf_ev, _⟩ :=
      fast_rcvdFastPropose_auth E hsF hleader_corr hsv.2.1.2.2.2
    have := fast_sendFastPropose_unique E hkf_ev hk₀_ev
    omega
  -- Every correct process's `VOTE0` in `E` must carry `x`.
  have hvote0_eq_x : ∀ {q : P} {k : ℕ} {y : V}, E.events k = .vote0 q y → y = x := by
    intro q k y hv0
    have hs := E.step_valid k; rw [hv0] at hs
    obtain ⟨kf, _, hkf_ev, hkf_val⟩ :=
      fast_rcvdFastPropose_auth E hs.1 hleader_corr hs.2.1.2.2.2
    have hkf_eq := fast_sendFastPropose_unique E hkf_ev hk₀_ev
    subst hkf_eq; rw [← hkf_val, hval_k₀]
  -- Round 1 (`≤ E.times 0 + δ`): every `q ∈ C` broadcasts `VOTE0(x)` by `E.times 0 + δ`.
  have hvote0_all : ∀ q ∈ C, ∃ k₁, E.events k₁ = .vote0 q x ∧
      E.times k₁ ≤ E.times 0 + ps.δ := by
    intro q hqC
    have hqF := (Finset.mem_sdiff.mp hqC).2
    have hsent : FastSentView0At (E.states k₀) (E.events k₀) ⟨initLeader, q, .fastPropose x⟩ := by
      rw [hk₀_ev]; exact ⟨rfl, by rw [hval_k₀]⟩
    obtain ⟨kd, _, hkd_ev, hkd_t⟩ :=
      ps.timely_view0 k₀ _ (by rw [hk₀_t]; exact hsync0) hleader_corr hqF hsent
    have hkd_le : E.times kd ≤ E.times 0 + ps.δ := by linarith
    have hst_f : (E.states (kd + 1) q).startedTetra = false := hnot_st q hqF kd (by linarith)
    by_cases hv : (E.states (kd + 1) q).voted0 = true
    · have hv0 : (E.states 0 q).voted0 = false := by rw [E.init_eq q hqF]; rfl
      obtain ⟨k₁, _, hk₁_lt, hf, ht⟩ :=
        exists_bool_flip_step (g := fun k ↦ (E.states k q).voted0) (Nat.zero_le _) hv0 hv
      obtain ⟨y, hy⟩ := fast_voted0_flip E hf ht
      have hyx := hvote0_eq_x hy; subst hyx
      exact ⟨k₁, hy, le_trans (E.times_mono (show k₁ ≤ kd by omega)) hkd_le⟩
    · have hnotv : (E.states (kd + 1) q).voted0 = false := by
        cases h : (E.states (kd + 1) q).voted0 <;> simp_all
      have hrcvd : (E.states (kd + 1) q).rcvdFastPropose = some x := by
        have hs := E.step_valid kd; rw [hkd_ev] at hs
        rw [hs.2, Function.update_self, FastProcState.receiveView0_fastPropose]
        simp only [↓reduceIte]
        cases hcur : (E.states kd q).rcvdFastPropose with
        | none => rfl
        | some y =>
          dsimp only; rw [hcur]
          obtain ⟨kf, _, hkf_ev, hkf_val⟩ := fast_rcvdFastPropose_auth E hqF hleader_corr hcur
          have hkf_eq := fast_sendFastPropose_unique E hkf_ev hk₀_ev
          subst hkf_eq; rw [← hkf_val, hval_k₀]
      have hpre : FastVote0Pre valid (E.states (kd + 1) q) x :=
        ⟨hst_f, hnotv, hinitValid initLeader hleader_corr, hrcvd⟩
      obtain ⟨k', _, hk'_t, hact⟩ := E.prompt_vote0 kd q x hqF hpre
      rcases hact with hv0 | hst'
      · exact ⟨k', hv0, by linarith⟩
      · have htr := fast_startedTetra_mono E (Nat.le_succ k') hst'
        have hfalse := hnot_st q hqF k' (by linarith)
        rw [hfalse] at htr; cases htr
  -- Round 2 (`≤ E.times 0 + 2δ`): every `q ∈ C` locks `x` and broadcasts `COMMIT(x)` by `2δ`.
  choose kv0 hkv0_ev hkv0_le using hvote0_all
  have hlock_eq_x : ∀ {q : P} {k : ℕ} {y : V}, E.events k = .lockCommit q y → y = x := by
    intro q k y hlk
    have hs := E.step_valid k; rw [hlk] at hs
    rcases hs with ⟨hqF, ⟨_, _, Q, hQ, hQv⟩, _⟩
    obtain ⟨s, hsQ, hsF⟩ := blocking_has_correct hres hF
      (le_trans (by rw [blockingSize_eq, quorumSize_eq]; omega) hQ)
    obtain ⟨j, _, hj⟩ := fast_rcvdVote0_auth E hqF hsF (hQv s hsQ)
    exact hvote0_eq_x hj
  have hcommit_all : ∀ q ∈ C, ∃ k₂, E.events k₂ = .lockCommit q x ∧
      E.times k₂ ≤ E.times 0 + 2 * ps.δ := by
    intro q hqC
    have hqF := (Finset.mem_sdiff.mp hqC).2
    have hdel : ∀ (c : P) (hc : c ∈ C), ∃ k, kv0 c hc < k ∧
        E.events k = .deliverView0 ⟨c, q, .vote0 x⟩ ∧ E.times k ≤ E.times 0 + 2 * ps.δ := by
      intro c hc
      have hcF := (Finset.mem_sdiff.mp hc).2
      have hsent : FastSentView0At (E.states (kv0 c hc)) (E.events (kv0 c hc)) ⟨c, q, .vote0 x⟩ :=
        by rw [hkv0_ev c hc]; exact ⟨rfl, rfl⟩
      have hgst : ps.gst ≤ E.times (kv0 c hc) := le_trans hsync0 (E.times_mono (Nat.zero_le _))
      obtain ⟨k, hgt, hev, ht⟩ := ps.timely_view0 (kv0 c hc) _ hgst hcF hqF hsent
      exact ⟨k, hgt, hev, by linarith [hkv0_le c hc]⟩
    choose kd hkd_gt hkd_ev hkd_le using hdel
    obtain ⟨kmax, _, hkmax_all, hkmax_t⟩ :=
      exists_sup_step_le E.times_mono (S := C) (g := fun c ↦ if h : c ∈ C then kd c h else 0)
        (k₀ := 0) (T := E.times 0 + 2 * ps.δ) (by linarith) (fun c hc ↦ by simp [hc, hkd_le c hc])
    have hst_f : (E.states (kmax + 1) q).startedTetra = false := hnot_st q hqF kmax (by linarith)
    by_cases hcm : (E.states (kmax + 1) q).committed0 = true
    · have hcm0 : (E.states 0 q).committed0 = false := by rw [E.init_eq q hqF]; rfl
      obtain ⟨k₂, _, hk₂_lt, hf, ht⟩ :=
        exists_bool_flip_step (g := fun k ↦ (E.states k q).committed0) (Nat.zero_le _) hcm0 hcm
      obtain ⟨y, hy⟩ := fast_committed0_flip E hf ht
      have hyx := hlock_eq_x hy; subst hyx
      exact ⟨k₂, hy, le_trans (E.times_mono (show k₂ ≤ kmax by omega)) hkmax_t⟩
    · have hnotc : (E.states (kmax + 1) q).committed0 = false := by
        cases h : (E.states (kmax + 1) q).committed0 <;> simp_all
      have hrcvd : ∀ c ∈ C, (E.states (kmax + 1) q).rcvdVote0 c = some x := by
        intro c hc
        have hcF := (Finset.mem_sdiff.mp hc).2
        have hle : kd c hc + 1 ≤ kmax + 1 := by
          have := hkmax_all c hc; simp [hc] at this; omega
        have h1 : (E.states (kd c hc + 1) q).rcvdVote0 c = some x := by
          have hs := E.step_valid (kd c hc); rw [hkd_ev c hc] at hs
          rw [hs.2, Function.update_self, FastProcState.receiveView0_vote0]
          cases hcur : (E.states (kd c hc) q).rcvdVote0 c with
          | none => simp
          | some y =>
            dsimp only; rw [hcur]
            obtain ⟨j, _, hj⟩ := fast_rcvdVote0_auth E hqF hcF hcur
            rw [hvote0_eq_x hj]
        exact fast_rcvdVote0_persist E hle h1
      have hpre : FastLockCommitPre f (E.states (kmax + 1) q) x :=
        ⟨hst_f, hnotc, C, hC_card, hrcvd⟩
      obtain ⟨k', _, hk'_t, hact⟩ := E.prompt_lockCommit kmax q x hqF hpre
      rcases hact with hlc | hst'
      · exact ⟨k', hlc, by linarith⟩
      · have htr := fast_startedTetra_mono E (Nat.le_succ k') hst'
        have hfalse := hnot_st q hqF k' (by linarith)
        rw [hfalse] at htr; cases htr
  -- Round 3 (`≤ E.times 0 + 3δ`): every `q ∈ C` receives `COMMIT(x)` from `C` and decides by `3δ`.
  choose kcm hkcm_ev hkcm_le using hcommit_all
  have hdec_eq_x : ∀ {q : P} {k : ℕ} {y : V}, E.events k = .decideView0 q y → y = x := by
    intro q k y hd
    have hs := E.step_valid k; rw [hd] at hs
    rcases hs with ⟨hqF, ⟨_, Q, hQ, hQc⟩, _⟩
    obtain ⟨s, hsQ, hsF⟩ := blocking_has_correct hres hF
      (le_trans (by rw [blockingSize_eq, quorumSize_eq]; omega) hQ)
    obtain ⟨j, _, hj⟩ := fast_rcvdCommit_auth E hqF hsF (hQc s hsQ)
    exact hlock_eq_x hj
  intro q hqF
  have hdel : ∀ (c : P) (hc : c ∈ C), ∃ k, kcm c hc < k ∧
      E.events k = .deliverView0 ⟨c, q, .commit x⟩ ∧ E.times k ≤ E.times 0 + 3 * ps.δ := by
    intro c hc
    have hcF := (Finset.mem_sdiff.mp hc).2
    have hsent : FastSentView0At (E.states (kcm c hc)) (E.events (kcm c hc)) ⟨c, q, .commit x⟩ :=
      by rw [hkcm_ev c hc]; exact ⟨rfl, rfl⟩
    have hgst : ps.gst ≤ E.times (kcm c hc) := le_trans hsync0 (E.times_mono (Nat.zero_le _))
    obtain ⟨k, hgt, hev, ht⟩ := ps.timely_view0 (kcm c hc) _ hgst hcF hqF hsent
    exact ⟨k, hgt, hev, by linarith [hkcm_le c hc]⟩
  choose kd hkd_gt hkd_ev hkd_le using hdel
  obtain ⟨kmax, _, hkmax_all, hkmax_t⟩ :=
    exists_sup_step_le E.times_mono (S := C) (g := fun c ↦ if h : c ∈ C then kd c h else 0)
      (k₀ := 0) (T := E.times 0 + 3 * ps.δ) (by linarith) (fun c hc ↦ by simp [hc, hkd_le c hc])
  by_cases hd : (E.states (kmax + 1) q).decided0 = true
  · have hd0 : (E.states 0 q).decided0 = false := by rw [E.init_eq q hqF]; rfl
    obtain ⟨k₃, _, hk₃_lt, hf, ht⟩ :=
      exists_bool_flip_step (g := fun k ↦ (E.states k q).decided0) (Nat.zero_le _) hd0 hd
    obtain ⟨y, hy⟩ := fast_decided0_flip E hf ht
    have hyx := hdec_eq_x hy; subst hyx
    exact ⟨k₃, hy, le_trans (E.times_mono (show k₃ ≤ kmax by omega)) hkmax_t⟩
  · have hnotd : (E.states (kmax + 1) q).decided0 = false := by
      cases h : (E.states (kmax + 1) q).decided0 <;> simp_all
    have hrcvd : ∀ c ∈ C, (E.states (kmax + 1) q).rcvdCommit c = some x := by
      intro c hc
      have hcF := (Finset.mem_sdiff.mp hc).2
      have hle : kd c hc + 1 ≤ kmax + 1 := by
        have := hkmax_all c hc; simp [hc] at this; omega
      have h1 : (E.states (kd c hc + 1) q).rcvdCommit c = some x := by
        have hs := E.step_valid (kd c hc); rw [hkd_ev c hc] at hs
        rw [hs.2, Function.update_self, FastProcState.receiveView0_commit]
        cases hcur : (E.states (kd c hc) q).rcvdCommit c with
        | none => simp
        | some y =>
          dsimp only; rw [hcur]
          obtain ⟨j, _, hj⟩ := fast_rcvdCommit_auth E hqF hcF hcur
          rw [hlock_eq_x hj]
      exact fast_rcvdCommit_persist E hle h1
    have hpre : FastDecideView0Pre f (E.states (kmax + 1) q) x := ⟨hnotd, C, hC_card, hrcvd⟩
    obtain ⟨k', _, hk'_t, hdec⟩ := E.prompt_decideView0 kmax q x hqF hpre
    exact ⟨k', hdec, by linarith⟩

/-! ### Rounds 2–4 and decision after unanimous `VOTE1(v, l)` -/

/-- Private helper for Theorem 1: once every correct process casts `VOTE1(v, l)` in synchronized
view `v` by `t₀ + 2 * δ` (after all correct processes have started TetraBFT), every correct
process decides by `t₀ + 6 * δ`. -/
private theorem fast_liveness_rounds_from_vote1
    (E : FastExecution valid initLeader leader f F initVal)
    (ps : FastPartialSync E)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {v : ℕ} (hv1 : 1 ≤ v) {t₀ T : ℝ} {l : V}
    (kin : (c : P) → c ∈ Finset.univ \ F → ℕ)
    (hkin_ev : ∀ c (hc : c ∈ Finset.univ \ F), E.events (kin c hc) = .tetra (.newView c v))
    (hkin_gtT : ∀ c (hc : c ∈ Finset.univ \ F), T < E.times (kin c hc))
    (hkin_gst : ∀ c (hc : c ∈ Finset.univ \ F), ps.gst ≤ E.times (kin c hc))
    (hkin_le : ∀ c (hc : c ∈ Finset.univ \ F), E.times (kin c hc) ≤ t₀)
    (hstays : ∀ p ∉ F, ∀ k v', E.events k = .tetra (.newView p v') → v < v' →
      t₀ + 6 * ps.δ < E.times k)
    (hstarted_of_gtT : ∀ {k : ℕ}, T < E.times k → ∀ c ∈ Finset.univ \ F,
      (E.states k c).startedTetra = true)
    (hvote1_all : ∀ q ∈ Finset.univ \ F, ∃ k₁, E.events k₁ = .tetra (.vote1 q l) ∧
      (E.states k₁ q).tetra.view = v ∧ ps.gst ≤ E.times k₁ ∧ E.times k₁ ≤ t₀ + 2 * ps.δ) :
    ∀ q ∉ F, ∃ x, E.Decided q x := by
  classical
  let C := Finset.univ \ F
  have hC_card : quorumSize P f ≤ C.card := correct_card_ge_quorum hF
  have hδ : 0 < ps.δ := ps.delta_pos
  have hview_eq_v : ∀ {c : P} (hc : c ∈ C) {k : ℕ}, kin c hc < k →
      E.times k ≤ t₀ + 6 * ps.δ → (E.states k c).tetra.view = v := by
    intro c hc k hgt ht
    have hge := fast_tetra_view_ge_after_newView E (hkin_ev c hc) hgt
    have hle := fast_tetra_view_stays_le E (Finset.mem_sdiff.mp hc).2
      (hstays c (Finset.mem_sdiff.mp hc).2) ht
    omega
  have hview_eq_v_succ : ∀ {c : P} (hc : c ∈ C) {k : ℕ}, kin c hc ≤ k →
      E.times k ≤ t₀ + 6 * ps.δ → (E.states (k + 1) c).tetra.view = v := by
    intro c hc k hle ht
    have hge := fast_tetra_view_ge_after_newView E (hkin_ev c hc) (show kin c hc < k + 1 by omega)
    have hle' : (E.states (k + 1) c).tetra.view ≤ v := by
      by_contra hgt; push Not at hgt
      obtain ⟨j, hj, v', hv', hev⟩ :=
        fast_tetra_exists_newView_of_view_gt E (Finset.mem_sdiff.mp hc).2 hgt
      have h1 := hstays c (Finset.mem_sdiff.mp hc).2 j v' hev hv'
      have h2 := E.times_mono (show j ≤ k by omega)
      linarith
    omega
  have hgt_kin : ∀ {c : P} (hc : c ∈ C) {k : ℕ}, (E.states k c).tetra.view = v → kin c hc < k := by
    intro c hc k hvk
    by_contra hle; push Not at hle
    have hmono := fast_tetra_view_mono E c hle; dsimp only at hmono
    have hs := E.step_valid (kin c hc); rw [hkin_ev c hc] at hs
    have hlt := hs.2.2.2.1; omega
  let extV1 : TetraMsg V → Option (VoteEntry V) := fun | .vote1 x => some x | _ => none
  let extV2 : TetraMsg V → Option (VoteEntry V) := fun | .vote2 x => some x | _ => none
  let extV3 : TetraMsg V → Option (VoteEntry V) := fun | .vote3 x => some x | _ => none
  let extV4 : TetraMsg V → Option (VoteEntry V) := fun | .vote4 x => some x | _ => none
  choose kv1 hkv1_ev hkv1_v hkv1_gst hkv1_le using hvote1_all
  have hvote2_all : ∀ q ∈ C, ∃ k₂, E.events k₂ = .tetra (.vote2 q l) ∧
      (E.states k₂ q).tetra.view = v ∧ ps.gst ≤ E.times k₂ ∧ E.times k₂ ≤ t₀ + 3 * ps.δ := by
    intro q hqC
    have hqF := (Finset.mem_sdiff.mp hqC).2
    have hdel : ∀ (c : P) (hc : c ∈ C), ∃ k, kv1 c hc < k ∧
        E.events k = .tetra (.deliver ⟨c, q, .vote1 ⟨v, l⟩⟩) ∧ E.times k ≤ t₀ + 3 * ps.δ := by
      intro c hc
      have hcF := (Finset.mem_sdiff.mp hc).2
      have hsent : FastSentTetraAt leader (E.states (kv1 c hc)) (E.events (kv1 c hc))
          ⟨c, q, .vote1 ⟨v, l⟩⟩ := by rw [hkv1_ev c hc]; exact ⟨rfl, by rw [hkv1_v c hc]⟩
      have hgtT := lt_of_lt_of_le (hkin_gtT c hc)
        (E.times_mono (le_of_lt (hgt_kin hc (hkv1_v c hc))))
      obtain ⟨k, hgt, hev, ht⟩ :=
        ps.timely_tetra (kv1 c hc) _ (hkv1_gst c hc) hcF hqF (hstarted_of_gtT hgtT q hqC) hsent
      exact ⟨k, hgt, hev, by linarith [hkv1_le c hc]⟩
    choose kd hkd_gt hkd_ev hkd_le using hdel
    obtain ⟨kmax, hkmax_kin, hkmax_all, hkmax_t⟩ :=
      exists_sup_step_le E.times_mono (S := C) (g := fun c ↦ if h : c ∈ C then kd c h else 0)
        (k₀ := kin q hqC) (T := t₀ + 3 * ps.δ) (by linarith [hkin_le q hqC])
        (fun c hc ↦ by simp [hc, hkd_le c hc])
    have hv_k1 : (E.states (kmax + 1) q).tetra.view = v :=
      hview_eq_v_succ hqC hkmax_kin (by linarith)
    by_cases hsent2 : (E.states (kmax + 1) q).tetra.sentVote2 = true
    · have hinit_f : (E.states (kin q hqC + 1) q).tetra.sentVote2 = false := by
        have hs := E.step_valid (kin q hqC); rw [hkin_ev q hqC] at hs
        rw [hs.2.2.2.2]; simp
      obtain ⟨k₂, hk₂_ge, hk₂_lt, hf, ht⟩ :=
        exists_bool_flip_step (g := fun k ↦ (E.states k q).tetra.sentVote2)
          (by omega) hinit_f hsent2
      obtain ⟨y, hy⟩ := fast_sentVote2_flip E hf ht
      have hk₂_t : E.times k₂ ≤ t₀ + 3 * ps.δ :=
        le_trans (E.times_mono (show k₂ ≤ kmax by omega)) hkmax_t
      have hv₂ : (E.states k₂ q).tetra.view = v := hview_eq_v hqC (by omega) (by linarith)
      obtain ⟨Q₁, hQ₁, hQ₁v⟩ := fast_vote2_implies_quorum_vote1 E hy
      obtain ⟨s, hsQ₁, hsF⟩ := blocking_has_correct hres hF
        (le_trans (by rw [blockingSize_eq, quorumSize_eq]; omega) hQ₁)
      obtain ⟨j₁, _, hj₁, hj₁v⟩ := hQ₁v s hsQ₁ hsF
      have hsC : s ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsF⟩
      have hyl : y = l :=
        (fast_vote1_unique_in_view E hres hj₁ (hkv1_ev s hsC)
          (by rw [hj₁v, hv₂, hkv1_v s hsC])).2
      subst hyl
      exact ⟨k₂, hy, hv₂,
        le_trans (hkin_gst q hqC) (E.times_mono (show kin q hqC ≤ k₂ by omega)), hk₂_t⟩
    · have hnot2 : (E.states (kmax + 1) q).tetra.sentVote2 = false := by
        cases h : (E.states (kmax + 1) q).tetra.sentVote2 <;> simp_all
      have hrcvd1 : ∀ c ∈ C, (E.states (kmax + 1) q).tetra.rcvdVote1 c = some ⟨v, l⟩ := by
        intro c hc
        have hcF := (Finset.mem_sdiff.mp hc).2
        have hle : kd c hc < kmax + 1 := by have := hkmax_all c hc; simp [hc] at this; omega
        obtain ⟨e₂, he₂, hve₂⟩ := fast_tetra_rcvd_ge_after_deliver E (·.rcvdVote1) VoteEntry.view
          extV1
          (fun _ _ msg ↦ by cases msg <;> simp [extV1])
          (fun _ _ msg _ hne ↦ by cases msg <;> simp [hne])
          ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl,
            fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ (hkd_ev c hc) rfl hle
        dsimp only at hve₂
        obtain ⟨j₁, hj₁_lt, hj₁_ev, hj₁_v⟩ := fast_rcvdVote1_auth E hqF hcF he₂
        have hve₂_le : e₂.view ≤ v := by
          have := fast_tetra_view_stays_le E hcF (hstays c hcF) (k := j₁)
            (le_trans (E.times_mono (show j₁ ≤ kmax by omega)) (by linarith))
          omega
        have hve₂_eq : e₂.view = v := by omega
        have he₂_val : e₂.val = l :=
          (fast_vote1_unique_in_view E hres hj₁_ev (hkv1_ev c hc)
            (by rw [hj₁_v, hve₂_eq, hkv1_v c hc])).2
        have : e₂ = ⟨v, l⟩ := VoteEntry.ext hve₂_eq he₂_val
        rwa [this] at he₂
      have hst_kmax : (E.states (kmax + 1) q).startedTetra = true :=
        hstarted_of_gtT (lt_of_lt_of_le (hkin_gtT q hqC) (E.times_mono (by omega))) q hqC
      have hpre2 : TetraVote2Pre f (E.states (kmax + 1) q).tetra l :=
        ⟨by omega, hnot2, C, hC_card, fun c hc ↦ by rw [hv_k1]; exact hrcvd1 c hc⟩
      obtain ⟨k', hk'_gt, hk'_t, hact⟩ := E.prompt_vote2 kmax q l hqF hst_kmax hpre2
      rcases hact with hev2 | hdiff
      · exact ⟨k', hev2, hview_eq_v hqC (by omega) (by linarith),
          le_trans (hkin_gst q hqC) (E.times_mono (show kin q hqC ≤ k' by omega)), by linarith⟩
      · exact absurd ((hview_eq_v hqC (by omega) (by linarith)).trans hv_k1.symm) hdiff
  choose kv2 hkv2_ev hkv2_v hkv2_gst hkv2_le using hvote2_all
  have hvote3_all : ∀ q ∈ C, ∃ k₃, E.events k₃ = .tetra (.vote3 q l) ∧
      (E.states k₃ q).tetra.view = v ∧ ps.gst ≤ E.times k₃ ∧ E.times k₃ ≤ t₀ + 4 * ps.δ := by
    intro q hqC
    have hqF := (Finset.mem_sdiff.mp hqC).2
    have hdel : ∀ (c : P) (hc : c ∈ C), ∃ k, kv2 c hc < k ∧
        E.events k = .tetra (.deliver ⟨c, q, .vote2 ⟨v, l⟩⟩) ∧ E.times k ≤ t₀ + 4 * ps.δ := by
      intro c hc
      have hcF := (Finset.mem_sdiff.mp hc).2
      have hsent : FastSentTetraAt leader (E.states (kv2 c hc)) (E.events (kv2 c hc))
          ⟨c, q, .vote2 ⟨v, l⟩⟩ := by rw [hkv2_ev c hc]; exact ⟨rfl, by rw [hkv2_v c hc]⟩
      have hgtT := lt_of_lt_of_le (hkin_gtT c hc)
        (E.times_mono (le_of_lt (hgt_kin hc (hkv2_v c hc))))
      obtain ⟨k, hgt, hev, ht⟩ :=
        ps.timely_tetra (kv2 c hc) _ (hkv2_gst c hc) hcF hqF (hstarted_of_gtT hgtT q hqC) hsent
      exact ⟨k, hgt, hev, by linarith [hkv2_le c hc]⟩
    choose kd hkd_gt hkd_ev hkd_le using hdel
    obtain ⟨kmax, hkmax_kin, hkmax_all, hkmax_t⟩ :=
      exists_sup_step_le E.times_mono (S := C) (g := fun c ↦ if h : c ∈ C then kd c h else 0)
        (k₀ := kin q hqC) (T := t₀ + 4 * ps.δ) (by linarith [hkin_le q hqC])
        (fun c hc ↦ by simp [hc, hkd_le c hc])
    have hv_k1 : (E.states (kmax + 1) q).tetra.view = v :=
      hview_eq_v_succ hqC hkmax_kin (by linarith)
    by_cases hsent3 : (E.states (kmax + 1) q).tetra.sentVote3 = true
    · have hinit_f : (E.states (kin q hqC + 1) q).tetra.sentVote3 = false := by
        have hs := E.step_valid (kin q hqC); rw [hkin_ev q hqC] at hs
        rw [hs.2.2.2.2]; simp
      obtain ⟨k₃, hk₃_ge, hk₃_lt, hf, ht⟩ :=
        exists_bool_flip_step (g := fun k ↦ (E.states k q).tetra.sentVote3)
          (by omega) hinit_f hsent3
      obtain ⟨y, hy⟩ := fast_sentVote3_flip E hf ht
      have hk₃_t : E.times k₃ ≤ t₀ + 4 * ps.δ :=
        le_trans (E.times_mono (show k₃ ≤ kmax by omega)) hkmax_t
      have hv₃ : (E.states k₃ q).tetra.view = v := hview_eq_v hqC (by omega) (by linarith)
      obtain ⟨Q₂, hQ₂, hQ₂v⟩ := fast_vote3_implies_quorum_vote2 E hy
      obtain ⟨s, hsQ₂, hsF⟩ := blocking_has_correct hres hF
        (le_trans (by rw [blockingSize_eq, quorumSize_eq]; omega) hQ₂)
      obtain ⟨j₂, _, hj₂, hj₂v⟩ := hQ₂v s hsQ₂ hsF
      have hsC : s ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsF⟩
      have hyl : y = l :=
        fast_vote2_same_view_eq E hres hF hj₂ (hkv2_ev s hsC) (by rw [hj₂v, hv₃, hkv2_v s hsC])
      subst hyl
      exact ⟨k₃, hy, hv₃,
        le_trans (hkin_gst q hqC) (E.times_mono (show kin q hqC ≤ k₃ by omega)), hk₃_t⟩
    · have hnot3 : (E.states (kmax + 1) q).tetra.sentVote3 = false := by
        cases h : (E.states (kmax + 1) q).tetra.sentVote3 <;> simp_all
      have hrcvd2 : ∀ c ∈ C, (E.states (kmax + 1) q).tetra.rcvdVote2 c = some ⟨v, l⟩ := by
        intro c hc
        have hcF := (Finset.mem_sdiff.mp hc).2
        have hle : kd c hc < kmax + 1 := by have := hkmax_all c hc; simp [hc] at this; omega
        obtain ⟨e₂, he₂, hve₂⟩ := fast_tetra_rcvd_ge_after_deliver E (·.rcvdVote2) VoteEntry.view
          extV2
          (fun _ _ msg ↦ by cases msg <;> simp [extV2])
          (fun _ _ msg _ hne ↦ by cases msg <;> simp [hne])
          ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl,
            fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ (hkd_ev c hc) rfl hle
        dsimp only at hve₂
        obtain ⟨j₂, hj₂_lt, hj₂_ev, hj₂_v⟩ := fast_rcvdVote2_auth E hqF hcF he₂
        have hve₂_le : e₂.view ≤ v := by
          have := fast_tetra_view_stays_le E hcF (hstays c hcF) (k := j₂)
            (le_trans (E.times_mono (show j₂ ≤ kmax by omega)) (by linarith))
          omega
        have hve₂_eq : e₂.view = v := by omega
        have he₂_val : e₂.val = l :=
          fast_vote2_same_view_eq E hres hF hj₂_ev (hkv2_ev c hc)
            (by rw [hj₂_v, hve₂_eq, hkv2_v c hc])
        have : e₂ = ⟨v, l⟩ := VoteEntry.ext hve₂_eq he₂_val
        rwa [this] at he₂
      have hst_kmax : (E.states (kmax + 1) q).startedTetra = true :=
        hstarted_of_gtT (lt_of_lt_of_le (hkin_gtT q hqC) (E.times_mono (by omega))) q hqC
      have hpre3 : TetraVote3Pre f (E.states (kmax + 1) q).tetra l :=
        ⟨by omega, hnot3, C, hC_card, fun c hc ↦ by rw [hv_k1]; exact hrcvd2 c hc⟩
      obtain ⟨k', hk'_gt, hk'_t, hact⟩ := E.prompt_vote3 kmax q l hqF hst_kmax hpre3
      rcases hact with hev3 | hdiff
      · exact ⟨k', hev3, hview_eq_v hqC (by omega) (by linarith),
          le_trans (hkin_gst q hqC) (E.times_mono (show kin q hqC ≤ k' by omega)), by linarith⟩
      · exact absurd ((hview_eq_v hqC (by omega) (by linarith)).trans hv_k1.symm) hdiff
  choose kv3 hkv3_ev hkv3_v hkv3_gst hkv3_le using hvote3_all
  have hvote4_all : ∀ q ∈ C, ∃ k₄, E.events k₄ = .tetra (.vote4 q l) ∧
      (E.states k₄ q).tetra.view = v ∧ ps.gst ≤ E.times k₄ ∧ E.times k₄ ≤ t₀ + 5 * ps.δ := by
    intro q hqC
    have hqF := (Finset.mem_sdiff.mp hqC).2
    have hdel : ∀ (c : P) (hc : c ∈ C), ∃ k, kv3 c hc < k ∧
        E.events k = .tetra (.deliver ⟨c, q, .vote3 ⟨v, l⟩⟩) ∧ E.times k ≤ t₀ + 5 * ps.δ := by
      intro c hc
      have hcF := (Finset.mem_sdiff.mp hc).2
      have hsent : FastSentTetraAt leader (E.states (kv3 c hc)) (E.events (kv3 c hc))
          ⟨c, q, .vote3 ⟨v, l⟩⟩ := by rw [hkv3_ev c hc]; exact ⟨rfl, by rw [hkv3_v c hc]⟩
      have hgtT := lt_of_lt_of_le (hkin_gtT c hc)
        (E.times_mono (le_of_lt (hgt_kin hc (hkv3_v c hc))))
      obtain ⟨k, hgt, hev, ht⟩ :=
        ps.timely_tetra (kv3 c hc) _ (hkv3_gst c hc) hcF hqF (hstarted_of_gtT hgtT q hqC) hsent
      exact ⟨k, hgt, hev, by linarith [hkv3_le c hc]⟩
    choose kd hkd_gt hkd_ev hkd_le using hdel
    obtain ⟨kmax, hkmax_kin, hkmax_all, hkmax_t⟩ :=
      exists_sup_step_le E.times_mono (S := C) (g := fun c ↦ if h : c ∈ C then kd c h else 0)
        (k₀ := kin q hqC) (T := t₀ + 5 * ps.δ) (by linarith [hkin_le q hqC])
        (fun c hc ↦ by simp [hc, hkd_le c hc])
    have hv_k1 : (E.states (kmax + 1) q).tetra.view = v :=
      hview_eq_v_succ hqC hkmax_kin (by linarith)
    by_cases hsent4 : (E.states (kmax + 1) q).tetra.sentVote4 = true
    · have hinit_f : (E.states (kin q hqC + 1) q).tetra.sentVote4 = false := by
        have hs := E.step_valid (kin q hqC); rw [hkin_ev q hqC] at hs
        rw [hs.2.2.2.2]; simp
      obtain ⟨k₄, hk₄_ge, hk₄_lt, hf, ht⟩ :=
        exists_bool_flip_step (g := fun k ↦ (E.states k q).tetra.sentVote4)
          (by omega) hinit_f hsent4
      obtain ⟨y, hy⟩ := fast_sentVote4_flip E hf ht
      have hk₄_t : E.times k₄ ≤ t₀ + 5 * ps.δ :=
        le_trans (E.times_mono (show k₄ ≤ kmax by omega)) hkmax_t
      have hv₄ : (E.states k₄ q).tetra.view = v := hview_eq_v hqC (by omega) (by linarith)
      obtain ⟨Q₃, hQ₃, hQ₃v⟩ := fast_vote4_implies_quorum_vote3 E hy
      obtain ⟨s, hsQ₃, hsF⟩ := blocking_has_correct hres hF
        (le_trans (by rw [blockingSize_eq, quorumSize_eq]; omega) hQ₃)
      obtain ⟨j₃, _, hj₃, hj₃v⟩ := hQ₃v s hsQ₃ hsF
      have hsC : s ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsF⟩
      have hyl : y = l :=
        fast_vote3_same_view_eq E hres hF hj₃ (hkv3_ev s hsC) (by rw [hj₃v, hv₄, hkv3_v s hsC])
      subst hyl
      exact ⟨k₄, hy, hv₄,
        le_trans (hkin_gst q hqC) (E.times_mono (show kin q hqC ≤ k₄ by omega)), hk₄_t⟩
    · have hnot4 : (E.states (kmax + 1) q).tetra.sentVote4 = false := by
        cases h : (E.states (kmax + 1) q).tetra.sentVote4 <;> simp_all
      have hrcvd3 : ∀ c ∈ C, (E.states (kmax + 1) q).tetra.rcvdVote3 c = some ⟨v, l⟩ := by
        intro c hc
        have hcF := (Finset.mem_sdiff.mp hc).2
        have hle : kd c hc < kmax + 1 := by have := hkmax_all c hc; simp [hc] at this; omega
        obtain ⟨e₂, he₂, hve₂⟩ := fast_tetra_rcvd_ge_after_deliver E (·.rcvdVote3) VoteEntry.view
          extV3
          (fun _ _ msg ↦ by cases msg <;> simp [extV3])
          (fun _ _ msg _ hne ↦ by cases msg <;> simp [hne])
          ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl,
            fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ (hkd_ev c hc) rfl hle
        dsimp only at hve₂
        obtain ⟨j₃, hj₃_lt, hj₃_ev, hj₃_v⟩ := fast_rcvdVote3_auth E hqF hcF he₂
        have hve₂_le : e₂.view ≤ v := by
          have := fast_tetra_view_stays_le E hcF (hstays c hcF) (k := j₃)
            (le_trans (E.times_mono (show j₃ ≤ kmax by omega)) (by linarith))
          omega
        have hve₂_eq : e₂.view = v := by omega
        have he₂_val : e₂.val = l :=
          fast_vote3_same_view_eq E hres hF hj₃_ev (hkv3_ev c hc)
            (by rw [hj₃_v, hve₂_eq, hkv3_v c hc])
        have : e₂ = ⟨v, l⟩ := VoteEntry.ext hve₂_eq he₂_val
        rwa [this] at he₂
      have hst_kmax : (E.states (kmax + 1) q).startedTetra = true :=
        hstarted_of_gtT (lt_of_lt_of_le (hkin_gtT q hqC) (E.times_mono (by omega))) q hqC
      have hpre4 : TetraVote4Pre f (E.states (kmax + 1) q).tetra l :=
        ⟨by omega, hnot4, C, hC_card, fun c hc ↦ by rw [hv_k1]; exact hrcvd3 c hc⟩
      obtain ⟨k', hk'_gt, hk'_t, hact⟩ := E.prompt_vote4 kmax q l hqF hst_kmax hpre4
      rcases hact with hev4 | hdiff
      · exact ⟨k', hev4, hview_eq_v hqC (by omega) (by linarith),
          le_trans (hkin_gst q hqC) (E.times_mono (show kin q hqC ≤ k' by omega)), by linarith⟩
      · exact absurd ((hview_eq_v hqC (by omega) (by linarith)).trans hv_k1.symm) hdiff
  choose kv4 hkv4_ev hkv4_v hkv4_gst hkv4_le using hvote4_all
  intro q hqF
  have hqC : q ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hqF⟩
  have hdel : ∀ (c : P) (hc : c ∈ C), ∃ k, kv4 c hc < k ∧
      E.events k = .tetra (.deliver ⟨c, q, .vote4 ⟨v, l⟩⟩) ∧ E.times k ≤ t₀ + 6 * ps.δ := by
    intro c hc
    have hcF := (Finset.mem_sdiff.mp hc).2
    have hsent : FastSentTetraAt leader (E.states (kv4 c hc)) (E.events (kv4 c hc))
        ⟨c, q, .vote4 ⟨v, l⟩⟩ := by rw [hkv4_ev c hc]; exact ⟨rfl, by rw [hkv4_v c hc]⟩
    have hgtT := lt_of_lt_of_le (hkin_gtT c hc)
      (E.times_mono (le_of_lt (hgt_kin hc (hkv4_v c hc))))
    obtain ⟨k, hgt, hev, ht⟩ :=
      ps.timely_tetra (kv4 c hc) _ (hkv4_gst c hc) hcF hqF (hstarted_of_gtT hgtT q hqC) hsent
    exact ⟨k, hgt, hev, by linarith [hkv4_le c hc]⟩
  choose kd hkd_gt hkd_ev hkd_le using hdel
  obtain ⟨kmax, hkmax_kin, hkmax_all, hkmax_t⟩ :=
    exists_sup_step_le E.times_mono (S := C) (g := fun c ↦ if h : c ∈ C then kd c h else 0)
      (k₀ := kin q hqC) (T := t₀ + 6 * ps.δ) (by linarith [hkin_le q hqC])
      (fun c hc ↦ by simp [hc, hkd_le c hc])
  have hv_k1 : (E.states (kmax + 1) q).tetra.view = v :=
    hview_eq_v_succ hqC hkmax_kin (by linarith)
  by_cases hdec : (E.states (kmax + 1) q).tetra.decidedInView = true
  · have hinit_f : (E.states (kin q hqC + 1) q).tetra.decidedInView = false := by
      have hs := E.step_valid (kin q hqC); rw [hkin_ev q hqC] at hs
      rw [hs.2.2.2.2]; simp
    obtain ⟨kd', _, _, hf, ht⟩ :=
      exists_bool_flip_step (g := fun k ↦ (E.states k q).tetra.decidedInView)
        (by omega) hinit_f hdec
    obtain ⟨y, hy⟩ := fast_decidedInView_flip E hf ht
    exact ⟨y, Or.inr ⟨(E.states kd' q).tetra.view, kd', hy, rfl⟩⟩
  · have hnotd : (E.states (kmax + 1) q).tetra.decidedInView = false := by
      cases h : (E.states (kmax + 1) q).tetra.decidedInView <;> simp_all
    have hrcvd4 : ∀ c ∈ C, (E.states (kmax + 1) q).tetra.rcvdVote4 c = some ⟨v, l⟩ := by
      intro c hc
      have hcF := (Finset.mem_sdiff.mp hc).2
      have hle : kd c hc < kmax + 1 := by have := hkmax_all c hc; simp [hc] at this; omega
      obtain ⟨e₂, he₂, hve₂⟩ := fast_tetra_rcvd_ge_after_deliver E (·.rcvdVote4) VoteEntry.view
        extV4
        (fun _ _ msg ↦ by cases msg <;> simp [extV4])
        (fun _ _ msg _ hne ↦ by cases msg <;> simp [hne])
        ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl,
          fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ (hkd_ev c hc) rfl hle
      dsimp only at hve₂
      obtain ⟨j₄, hj₄_lt, hj₄_ev, hj₄_v⟩ := fast_rcvdVote4_auth E hqF hcF he₂
      have hve₂_le : e₂.view ≤ v := by
        have := fast_tetra_view_stays_le E hcF (hstays c hcF) (k := j₄)
          (le_trans (E.times_mono (show j₄ ≤ kmax by omega)) (by linarith))
        omega
      have hve₂_eq : e₂.view = v := by omega
      have he₂_val : e₂.val = l :=
        fast_vote4_same_view_eq E hres hF hj₄_ev (hkv4_ev c hc)
          (by rw [hj₄_v, hve₂_eq, hkv4_v c hc])
      have : e₂ = ⟨v, l⟩ := VoteEntry.ext hve₂_eq he₂_val
      rwa [this] at he₂
    have hst_kmax : (E.states (kmax + 1) q).startedTetra = true :=
      hstarted_of_gtT (lt_of_lt_of_le (hkin_gtT q hqC) (E.times_mono (by omega))) q hqC
    have hpred : TetraDecidePre f (E.states (kmax + 1) q).tetra l :=
      ⟨by omega, hnotd, C, hC_card, fun c hc ↦ by rw [hv_k1]; exact hrcvd4 c hc⟩
    obtain ⟨k', hk'_gt, hk'_t, hact⟩ := E.prompt_decide kmax q l hqF hst_kmax hpred
    rcases hact with hevd | hdiff
    · exact ⟨l, Or.inr ⟨(E.states k' q).tetra.view, k', hevd, rfl⟩⟩
    · exact absurd ((hview_eq_v hqC (by omega) (by linarith)).trans hv_k1.symm) hdiff

/-! ### Theorem 1: Full Liveness of Fast TetraBFT (`arXiv:2606.03754`, §5 `thm:liveness`) -/

/-- **Theorem 1** (`thm:liveness`, `arXiv:2606.03754` §5):
Under partial synchrony, resilience `3 * f + 1 ≤ |P|`, `|F| ≤ f`, valid initial values, and
round-robin leader rotation, every correct process in Fast TetraBFT eventually decides. -/
theorem fast_liveness (E : FastExecution valid initLeader leader f F initVal)
    (ps : FastPartialSync E)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    (hinitValid : ∀ p ∉ F, valid (initVal p))
    (hrr : ∀ p : P, ∀ v₀ : ℕ, ∃ v ≥ v₀, leader v = p) :
    ∀ q ∉ F, ∃ x, E.Decided q x := by
  classical
  -- Case 1: every correct process eventually has `lock = none` from some point onwards.
  by_cases hall_un : ∀ p ∉ F, ∃ ku, ∀ k ≥ ku, (E.states k p).lock = none
  · exact liveness_of_eventually_unlocked E ps hres hF hinitValid hrr hall_un
  -- Case 2: some correct process `p` gets locked on some value `l` and never unlocks.
  push Not at hall_un
  obtain ⟨p, hpF, hp_inf⟩ := hall_un
  -- Show `p` executed `.lockCommit p l` at some `kl` and never executes `UnlockedAt p l`.
  obtain ⟨kto_p, hkto_p⟩ := ps.eventually_timeout p hpF
  obtain ⟨k_ex, hk_ex_ge, hk_ex_ne⟩ := hp_inf (kto_p + 1)
  cases hlk_ex : (E.states k_ex p).lock with
  | none => exact absurd hlk_ex hk_ex_ne
  | some l =>
    obtain ⟨kl, _, hkl_ev⟩ := fast_lock_some_implies_lockCommit E hpF hlk_ex
    have hp_never_unlock : ∀ ku, ¬ E.UnlockedAt p l ku := by
      intro ku ⟨hu_ev, hu_lk⟩
      have hsu := E.step_valid ku; rw [hu_ev] at hsu
      have hst1 : (E.states (ku + 1) p).startedTetra = true := by
        rw [hsu.2.2]; simp [hsu.2.1.1]
      have hnone1 : (E.states (ku + 1) p).lock = none := by rw [hsu.2.2]; simp
      obtain ⟨k2, hk2_ge, hk2_ne⟩ := hp_inf (ku + 1)
      exact hk2_ne (fast_lock_none_persist E hk2_ge hst1 hnone1)
    have hkl_lt_kto : kl < kto_p := by
      have hsl := E.step_valid kl; rw [hkl_ev] at hsl
      have hnot : (E.states kl p).startedTetra = false := hsl.2.1.1
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq, hkl_ev] at hkto_p; cases hkto_p
      · have hst := fast_startedTetra_after_timeout E hkto_p hlt
        rw [hnot] at hst; cases hst
    have hl_valid : valid l := fast_locked_valid E hres hF ⟨kl, hkl_ev⟩
    let C := Finset.univ \ F
    have hC_card : quorumSize P f ≤ C.card := correct_card_ge_quorum hF
    have hC_ne : C.Nonempty := Finset.card_pos.mp (by rw [quorumSize_eq] at hC_card; omega)
    have hδ : 0 < ps.δ := ps.delta_pos
    -- Pick a real threshold `T` strictly after `GST`, `E.times kl`, and every correct timeout.
    choose kto hkto using fun (c : P) (hc : c ∈ C) ↦
      ps.eventually_timeout c (Finset.mem_sdiff.mp hc).2
    let T_to : ℝ := C.sup' hC_ne (fun c ↦ if h : c ∈ C then E.times (kto c h + 1) else 0)
    let T : ℝ := max ps.gst (max (E.times kl) T_to) + 1
    obtain ⟨V₀, hV_ge, hV_sync⟩ := fast_exists_syncView_after E ps hres hF T
    -- Pick a synchronized view `v ≥ V₀` whose leader is `p`.
    obtain ⟨v, hv_ge, hv_leader⟩ := hrr p V₀
    have hv1 : 1 ≤ v := le_trans ps.sync_view_pos (le_trans hV_ge hv_ge)
    obtain ⟨t₀, ht₀_T, ht₀_gst, henters, hstays⟩ := hV_sync v hv_ge
    choose kin hkin_ev hkin_gtT hkin_gst hkin_le using fun (c : P) (hc : c ∈ C) ↦
      henters c (Finset.mem_sdiff.mp hc).2
    -- Every `c ∈ C` has `startedTetra = true` at every step `k` with `T < E.times k`.
    have hstarted_of_gtT : ∀ {k : ℕ}, T < E.times k → ∀ c ∈ C,
        (E.states k c).startedTetra = true := by
      intro k hk c hc
      have hle_T : E.times (kto c hc + 1) ≤ T_to := by
        have := Finset.le_sup' (f := fun c' ↦ if h : c' ∈ C then E.times (kto c' h + 1) else 0) hc
        simpa [hc] using this
      have hlt : E.times (kto c hc + 1) < E.times k := by
        have h1 : T_to ≤ max (E.times kl) T_to := le_max_right _ _
        have h2 : max (E.times kl) T_to ≤ max ps.gst (max (E.times kl) T_to) := le_max_right _ _
        linarith
      have hkle : kto c hc + 1 ≤ k := by
        by_contra hlt'; push Not at hlt'
        have := E.times_mono (le_of_lt hlt'); linarith
      exact fast_startedTetra_after_timeout E (hkto c hc) (by omega)
    have hpC : p ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hpF⟩
    -- At every step `k` with `T < E.times k`, `p` has `lock = some l` and `tetra.val = l`.
    have hp_lock_of_gtT : ∀ {k : ℕ}, T < E.times k → (E.states k p).lock = some l := by
      intro k hk
      have hlt : E.times kl < E.times k := by
        have h1 : E.times kl ≤ max (E.times kl) T_to := le_max_left _ _
        have h2 : max (E.times kl) T_to ≤ max ps.gst (max (E.times kl) T_to) := le_max_right _ _
        linarith
      have hkl_lt : kl < k := by
        by_contra hle; push Not at hle
        have := E.times_mono hle; linarith
      exact fast_lock_eq_of_never_unlocked E hpF hkl_ev hkl_lt hp_never_unlock
    have hp_val_of_gtT : ∀ {k : ℕ}, T < E.times k → (E.states k p).tetra.val = l := by
      intro k hk
      have hlt : E.times kl < E.times k := by
        have h1 : E.times kl ≤ max (E.times kl) T_to := le_max_left _ _
        have h2 : max (E.times kl) T_to ≤ max ps.gst (max (E.times kl) T_to) := le_max_right _ _
        linarith
      have hkl_lt : kl < k := by
        by_contra hle; push Not at hle
        have := E.times_mono hle; linarith
      exact fast_tetra_val_after_lockCommit E hkl_ev hkl_lt
    -- Every `c ∈ C` is in view `v` for all `k` with `kin c < k` and `E.times k ≤ t₀ + 6 * ps.δ`.
    have hview_eq_v : ∀ {c : P} (hc : c ∈ C) {k : ℕ}, kin c hc < k →
        E.times k ≤ t₀ + 6 * ps.δ → (E.states k c).tetra.view = v := by
      intro c hc k hgt ht
      have hge := fast_tetra_view_ge_after_newView E (hkin_ev c hc) hgt
      have hle := fast_tetra_view_stays_le E (Finset.mem_sdiff.mp hc).2
        (hstays c (Finset.mem_sdiff.mp hc).2) ht
      omega
    have hview_eq_v_succ : ∀ {c : P} (hc : c ∈ C) {k : ℕ}, kin c hc ≤ k →
        E.times k ≤ t₀ + 6 * ps.δ → (E.states (k + 1) c).tetra.view = v := by
      intro c hc k hle ht
      have hge := fast_tetra_view_ge_after_newView E (hkin_ev c hc) (show kin c hc < k + 1 by omega)
      have hle' : (E.states (k + 1) c).tetra.view ≤ v := by
        by_contra hgt; push Not at hgt
        obtain ⟨j, hj, v', hv', hev⟩ :=
          fast_tetra_exists_newView_of_view_gt E (Finset.mem_sdiff.mp hc).2 hgt
        have h1 := hstays c (Finset.mem_sdiff.mp hc).2 j v' hev hv'
        have h2 := E.times_mono (show j ≤ k by omega)
        linarith
      omega
    -- Every `SUGGEST(v, ...)` sent by `c ∈ C` at `kin c` reaches `p = leader v` by `t₀ + δ`.
    have hsug_del_all : ∀ (c : P) (hc : c ∈ C), ∃ k, kin c hc < k ∧
        E.events k = .tetra (.deliver ⟨c, p, .suggest
          ⟨v, (E.states (kin c hc) c).tetra.v2, (E.states (kin c hc) c).tetra.prevV2,
            (E.states (kin c hc) c).tetra.v3⟩⟩) ∧
        E.times k ≤ t₀ + ps.δ := by
      intro c hc
      have hcF := (Finset.mem_sdiff.mp hc).2
      have hsent : FastSentTetraAt leader (E.states (kin c hc)) (E.events (kin c hc))
          ⟨c, p, .suggest ⟨v, (E.states (kin c hc) c).tetra.v2,
            (E.states (kin c hc) c).tetra.prevV2, (E.states (kin c hc) c).tetra.v3⟩⟩ := by
        rw [hkin_ev c hc]; left; simp [hv_leader]
      have hp_st : (E.states (kin c hc) p).startedTetra = true :=
        hstarted_of_gtT (hkin_gtT c hc) p hpC
      obtain ⟨k, hgt, hev, ht⟩ :=
        ps.timely_tetra (kin c hc) _ (hkin_gst c hc) hcF hpF hp_st hsent
      exact ⟨k, hgt, hev, by linarith [hkin_le c hc]⟩
    choose ksug hksug_gt hksug_ev hksug_le using hsug_del_all
    obtain ⟨ksug_max, hksug_kin, hksug_all, hksug_t⟩ :=
      exists_sup_step_le E.times_mono (S := C)
        (g := fun c ↦ if h : c ∈ C then ksug c h else 0)
        (k₀ := kin p hpC) (T := t₀ + ps.δ) (by linarith [hkin_le p hpC])
        (fun c hc ↦ by simp [hc, hksug_le c hc])
    have hksug_gtT : T < E.times ksug_max :=
      lt_of_lt_of_le (hkin_gtT p hpC) (E.times_mono hksug_kin)
    have hksug_gtT_succ : T < E.times (ksug_max + 1) :=
      lt_of_lt_of_le hksug_gtT (E.times_mono (Nat.le_succ _))
    -- Reusable unlocking contradiction: no quorum of `VOTE2(v', x)` with `v' < v` and `x ≠ l`
    -- can exist, because those `n - 2f ≥ f + 1` correct processes' `SUGGEST`s unlock `p`!
    have hno_quorum_vote2_ne : ∀ {v' : ℕ} {x : V}, v' < v → x ≠ l →
        ¬ (∃ Q₂ : Finset P, quorumSize P f ≤ Q₂.card ∧
          ∀ s ∈ Q₂, s ∉ F → ∃ j₂, E.events j₂ = .tetra (.vote2 s x) ∧
            (E.states j₂ s).tetra.view = v') := by
      rintro v' x hv'lt hxl ⟨Q₂, hQ₂, hQ₂v⟩
      let S := Q₂ \ F
      have hS_card : f + 1 ≤ S.card :=
        le_trans (f_add_one_le_blockingSize hres) (quorum_correct_card_ge_blocking hF hQ₂)
      have hS_hasNe : ∀ s ∈ S, ((E.states (ksug_max + 1) p).unlockVote2 s).HasValNe l := by
        intro s hsS
        obtain ⟨hsQ₂, hsF⟩ := Finset.mem_sdiff.mp hsS
        have hsC : s ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsF⟩
        obtain ⟨j₂, hj₂_ev, hj₂_v⟩ := hQ₂v s hsQ₂ hsF
        have hj₂_lt : j₂ < kin s hsC := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with heq | hlt
          · rw [← heq, hkin_ev s hsC] at hj₂_ev; cases hj₂_ev
          · have := fast_tetra_view_ge_after_newView E (hkin_ev s hsC) hlt; omega
        have hpers := fast_v2_persist E hres hsF hj₂_ev (kin s hsC) hj₂_lt
        have hsug_step := E.step_valid (ksug s hsC); rw [hksug_ev s hsC] at hsug_step
        have hwf := fast_unlockVote2_wellFormed E hpF s (ksug s hsC)
        have hne_step : ((E.states (ksug s hsC + 1) p).unlockVote2 s).HasValNe l := by
          rw [hsug_step.2.2, Function.update_self, FastProcState.receiveTetra_unlockVote2_suggest,
            Function.update_self]
          rcases hpers with ⟨e, he, _, heval⟩ | ⟨e, e', he, he', _, hne⟩
          · rw [he]; simp only [TwoLatestVote2.insertOpt_some]
            have h1 := TwoLatestVote2.hasValNe_insert_of_ne hwf (by rw [heval]; exact hxl)
            exact TwoLatestVote2.hasValNe_insertOpt_of_hasValNe
              (TwoLatestVote2.wellFormed_insert hwf e) h1 _
          · rw [he, he']; simp only [TwoLatestVote2.insertOpt_some]
            by_cases hel : e.val = l
            · exact TwoLatestVote2.hasValNe_insert_of_ne (TwoLatestVote2.wellFormed_insert hwf e)
                (by rw [← hel]; exact hne)
            · exact TwoLatestVote2.hasValNe_insert_of_hasValNe
                (TwoLatestVote2.wellFormed_insert hwf e)
                (TwoLatestVote2.hasValNe_insert_of_ne hwf hel) e'
        have hle_k : ksug s hsC + 1 ≤ ksug_max + 1 := by
          have := hksug_all s hsC; simp [hsC] at this; omega
        exact fast_unlockVote2_hasValNe_mono E hpF hle_k hne_step
      have hpre_u : FastUnlockPre f (E.states (ksug_max + 1) p) :=
        ⟨hstarted_of_gtT hksug_gtT_succ p hpC, l, hp_lock_of_gtT hksug_gtT_succ, S, hS_card,
          hS_hasNe⟩
      obtain ⟨ku, hku_gt, _, hku_ev⟩ := E.prompt_unlock ksug_max p hpF hpre_u
      have hku_gtT : T < E.times ku :=
        lt_of_lt_of_le hksug_gtT (E.times_mono (le_of_lt hku_gt))
      rcases hku_ev with hku_ev | hnone
      · exact hp_never_unlock ku ⟨hku_ev, hp_lock_of_gtT hku_gtT⟩
      · rw [hp_lock_of_gtT hku_gtT] at hnone; cases hnone
    -- Common `ext` helpers for `fast_tetra_rcvd_ge_after_deliver`.
    let extSug : TetraMsg V → Option (SuggestPayload V) := fun | .suggest x => some x | _ => none
    let extPrf : TetraMsg V → Option (ProofPayload V) := fun | .proof x => some x | _ => none
    let extPrp : TetraMsg V → Option (VoteEntry V) := fun | .propose x => some x | _ => none
    -- Part (i): leader `p` proposes `l` in view `v` by `t₀ + δ`.
    have hprop_l : ∃ kp, E.events kp = .tetra (.propose p l) ∧ (E.states kp p).tetra.view = v ∧
        ps.gst ≤ E.times kp ∧ E.times kp ≤ t₀ + ps.δ := by
      have hv_k1 : (E.states (ksug_max + 1) p).tetra.view = v :=
        hview_eq_v_succ hpC hksug_kin (by linarith)
      by_cases hpr : (E.states (ksug_max + 1) p).tetra.proposed = true
      · have hinit_f : (E.states (kin p hpC + 1) p).tetra.proposed = false := by
          have hs := E.step_valid (kin p hpC); rw [hkin_ev p hpC] at hs
          rw [hs.2.2.2.2]; simp
        obtain ⟨kp, hkp_ge, hkp_lt, hf, ht⟩ :=
          exists_bool_flip_step (g := fun k ↦ (E.states k p).tetra.proposed)
            (by omega) hinit_f hpr
        obtain ⟨y, hy⟩ := fast_proposed_flip E hf ht
        have hkp_gtT : T < E.times kp :=
          lt_of_lt_of_le (hkin_gtT p hpC) (E.times_mono (by omega))
        have hsp := E.step_valid kp; rw [hy] at hsp
        have hyl : l = y := hsp.2.1.2.1 l (hp_lock_of_gtT hkp_gtT)
        subst hyl
        have hkp_t : E.times kp ≤ t₀ + ps.δ :=
          le_trans (E.times_mono (show kp ≤ ksug_max by omega)) hksug_t
        exact ⟨kp, hy, hview_eq_v hpC (by omega) (by linarith),
          le_trans (hkin_gst p hpC) (E.times_mono (show kin p hpC ≤ kp by omega)), hkp_t⟩
      · have hnotp : (E.states (ksug_max + 1) p).tetra.proposed = false := by
          cases h : (E.states (ksug_max + 1) p).tetra.proposed <;> simp_all
        -- Characterize `rcvdSuggest c` at `p` at step `ksug_max + 1` for every `c ∈ C`.
        have hsug_exact : ∀ c (hc : c ∈ C),
            (E.states (ksug_max + 1) p).tetra.rcvdSuggest c =
              some ⟨v, (E.states (kin c hc) c).tetra.v2, (E.states (kin c hc) c).tetra.prevV2,
                (E.states (kin c hc) c).tetra.v3⟩ := by
          intro c hc
          have hcF := (Finset.mem_sdiff.mp hc).2
          have hle : ksug c hc < ksug_max + 1 := by
            have := hksug_all c hc; simp [hc] at this; omega
          obtain ⟨m, hm, hvm⟩ := fast_tetra_rcvd_ge_after_deliver E (·.rcvdSuggest)
            SuggestPayload.view extSug
            (fun _ _ msg ↦ by cases msg <;> simp [extSug])
            (fun _ _ msg _ hne ↦ by cases msg <;> simp [hne])
            ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
              fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ (hksug_ev c hc) rfl hle
          dsimp only at hvm
          obtain ⟨jn, hjn_lt, hjn_ev, _, hmeq⟩ := fast_rcvdSuggest_auth E hpF hcF hm
          have hvm_le : m.view ≤ v := by
            by_contra hgt; push Not at hgt
            have h1 := hstays c hcF jn m.view hjn_ev hgt
            have h2 := E.times_mono (show jn ≤ ksug_max by omega); linarith
          have hvm_eq : m.view = v := by omega
          rw [hvm_eq] at hjn_ev
          have hjn_eq : jn = kin c hc := fast_newView_unique E hjn_ev (hkin_ev c hc)
          subst hjn_eq
          have hm_eq : m = ⟨v, (E.states (kin c hc) c).tetra.v2,
              (E.states (kin c hc) c).tetra.prevV2, (E.states (kin c hc) c).tetra.v3⟩ := by
            rw [hmeq, hvm_eq]
          rwa [hm_eq] at hm
        -- Prove `safeValLeader` holds for `l` at `(E.states (ksug_max + 1) p).tetra`!
        have hsafeL : safeValLeader f v (E.states (ksug_max + 1) p).tetra.rcvdSuggest l := by
          let S3 := C.filter fun c ↦
            ∃ hc : c ∈ C, ((E.states (kin c hc) c).tetra.v3).isSome
          by_cases hS3 : S3.Nonempty
          · let v3Of : P → ℕ := fun c ↦
              if hc : c ∈ C then
                match (E.states (kin c hc) c).tetra.v3 with
                | some e => e.view
                | none => 0
              else 0
            obtain ⟨cstar, hcstar_S3, hcstar_max⟩ := Finset.exists_max_image S3 v3Of hS3
            obtain ⟨hcstar_C, _, hsome⟩ := Finset.mem_filter.mp hcstar_S3
            have hcstarF := (Finset.mem_sdiff.mp hcstar_C).2
            cases he₃ : (E.states (kin cstar hcstar_C) cstar).tetra.v3 with
            | none => rw [he₃] at hsome; cases hsome
            | some e₃ =>
              obtain ⟨he₃_1, he₃_le, j₃, _, hj₃_ev, hj₃_v⟩ :=
                fast_v3_history E hcstarF (kin cstar hcstar_C) e₃ he₃
              have hv'lt : e₃.view < v := by
                have hs := E.step_valid (kin cstar hcstar_C)
                rw [hkin_ev cstar hcstar_C] at hs; have := hs.2.2.2.1; omega
              obtain ⟨Q₂, hQ₂, hQ₂v⟩ := fast_vote3_implies_quorum_vote2 E hj₃_ev
              have he₃_val : e₃.val = l := by
                by_contra hne
                exact hno_quorum_vote2_ne hv'lt hne ⟨Q₂, hQ₂, fun s hsQ hsF ↦ by
                  obtain ⟨j₂, _, hj₂, hj₂v⟩ := hQ₂v s hsQ hsF
                  exact ⟨j₂, hj₂, by omega⟩⟩
              -- `e₃.val = l`: prove `blockingSafeSuggests` on `Q₂ \ F` and `vote3Bound` on `C`.
              right; right
              refine ⟨C, e₃.view, hC_card, he₃_1, hv'lt, ?_, ?_⟩
              · let B := Q₂ \ F
                have hB_card : blockingSize P f ≤ B.card := quorum_correct_card_ge_blocking hF hQ₂
                refine ⟨B, hB_card, fun s hsB ↦ ?_⟩
                obtain ⟨hsQ₂, hsF⟩ := Finset.mem_sdiff.mp hsB
                have hsC : s ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsF⟩
                obtain ⟨j₂, _, hj₂_ev, hj₂_v⟩ := hQ₂v s hsQ₂ hsF
                have hj₂_v' : (E.states j₂ s).tetra.view = e₃.view := by omega
                have hj₂_lt : j₂ < kin s hsC := by
                  by_contra hge; push Not at hge
                  rcases eq_or_lt_of_le hge with heq | hlt
                  · rw [← heq, hkin_ev s hsC] at hj₂_ev; cases hj₂_ev
                  · have := fast_tetra_view_ge_after_newView E (hkin_ev s hsC) hlt; omega
                refine ⟨_, hsug_exact s hsC, rfl, ?_⟩
                rcases fast_v2_persist E hres hsF hj₂_ev (kin s hsC) hj₂_lt with
                  ⟨e, he, hle, hval⟩ | ⟨e, e', he, he', hle, hne⟩
                · right; left; exact ⟨e, he, by omega, hval.trans he₃_val⟩
                · right; right; exact ⟨e, e', he, he', by omega, hne⟩
              · intro c hcC
                have hcF := (Finset.mem_sdiff.mp hcC).2
                refine ⟨_, hsug_exact c hcC, rfl, fun e' he' ↦ ?_⟩
                dsimp only at he'
                have hc_S3 : c ∈ S3 := Finset.mem_filter.mpr ⟨hcC, hcC, by simp [he']⟩
                have hmax := hcstar_max c hc_S3
                simp only [v3Of, hcC, hcstar_C, ↓reduceDIte, he', he₃] at hmax
                rcases lt_or_eq_of_le hmax with hlt | heq
                · exact Or.inl hlt
                · obtain ⟨_, _, j', _, hj'_ev, hj'_v⟩ :=
                    fast_v3_history E hcF (kin c hcC) e' he'
                  have hval_eq := fast_vote3_same_view_eq E hres hF hj'_ev hj₃_ev (by omega)
                  exact Or.inr ⟨heq, hval_eq.trans he₃_val⟩
          · -- No process in `C` has `v3.isSome`: `noVote3Before` holds on `C`!
            right; left
            refine ⟨C, hC_card, fun c hcC ↦ ⟨_, hsug_exact c hcC, rfl, fun e' he' ↦ ?_⟩⟩
            dsimp only at he'
            exact absurd ⟨c, Finset.mem_filter.mpr ⟨hcC, hcC, by simp [he']⟩⟩ hS3
        have hpreP : FastProposePre valid leader f p (E.states (ksug_max + 1) p) l :=
          ⟨hstarted_of_gtT hksug_gtT_succ p hpC,
            fun l' hl' ↦ by
              rw [hp_lock_of_gtT hksug_gtT_succ, Option.some.injEq] at hl'; exact hl'.symm,
            ⟨by omega, by rw [hv_k1]; exact hv_leader.symm, hnotp, hl_valid,
              ⟨C, hC_card, fun c hcC ↦ ⟨_, hsug_exact c hcC, by rw [hv_k1]⟩⟩,
              by rw [hv_k1]; exact hsafeL, Or.inl (hp_val_of_gtT hksug_gtT_succ).symm⟩⟩
        obtain ⟨k', hk'_gt, hk'_t, hact⟩ := E.prompt_propose ksug_max p l hpF hpreP
        rcases hact with ⟨y, hy⟩ | hdiff
        · have hk'_gtT : T < E.times k' :=
            lt_of_lt_of_le hksug_gtT (E.times_mono (le_of_lt hk'_gt))
          have hsp := E.step_valid k'; rw [hy] at hsp
          have hyl : l = y := hsp.2.1.2.1 l (hp_lock_of_gtT hk'_gtT)
          subst hyl
          exact ⟨k', hy, hview_eq_v hpC (by omega) (by linarith),
            le_trans (hkin_gst p hpC) (E.times_mono (show kin p hpC ≤ k' by omega)), by linarith⟩
        · exact absurd ((hview_eq_v hpC (by omega) (by linarith)).trans hv_k1.symm) hdiff
    -- Helper: any proposal sent by `p` in view `v` must propose `l` (since `p` is locked on `l`).
    have hp_prop_eq_l : ∀ {k : ℕ} {y : V}, E.events k = .tetra (.propose p y) →
        (E.states k p).tetra.view = v → y = l := by
      intro k y hpr hv_k
      have hgt : kin p hpC < k := by
        by_contra hle; push Not at hle
        have hle_v := fast_tetra_view_mono E p hle; dsimp only at hle_v
        have hs := E.step_valid (kin p hpC); rw [hkin_ev p hpC] at hs
        have := hs.2.2.2.1; omega
      have hgtT : T < E.times k := lt_of_lt_of_le (hkin_gtT p hpC) (E.times_mono (le_of_lt hgt))
      have hsp := E.step_valid k; rw [hpr] at hsp
      exact (hsp.2.1.2.1 l (hp_lock_of_gtT hgtT)).symm
    -- Part (ii): every `q ∈ C` casts `VOTE1(v, l)` by `t₀ + 2 * δ`.
    obtain ⟨kp, hkp_ev, hkp_v, hkp_gst, hkp_le⟩ := hprop_l
    have hvote1_all : ∀ q ∈ C, ∃ k₁, E.events k₁ = .tetra (.vote1 q l) ∧
        (E.states k₁ q).tetra.view = v ∧ ps.gst ≤ E.times k₁ ∧ E.times k₁ ≤ t₀ + 2 * ps.δ := by
      intro q hqC
      have hqF := (Finset.mem_sdiff.mp hqC).2
      have hkp_gtT : T < E.times kp := by
        have hgt : kin p hpC < kp := by
          by_contra hle; push Not at hle
          have hle_v := fast_tetra_view_mono E p hle; dsimp only at hle_v
          have hs := E.step_valid (kin p hpC); rw [hkin_ev p hpC] at hs
          have := hs.2.2.2.1; omega
        exact lt_of_lt_of_le (hkin_gtT p hpC) (E.times_mono (le_of_lt hgt))
      have hsent_prop : FastSentTetraAt leader (E.states kp) (E.events kp)
          ⟨p, q, .propose ⟨v, l⟩⟩ := by rw [hkp_ev]; exact ⟨rfl, by rw [hkp_v]⟩
      obtain ⟨kdp, _, hkdp_ev, hkdp_t⟩ :=
        ps.timely_tetra kp _ hkp_gst hpF hqF (hstarted_of_gtT hkp_gtT q hqC) hsent_prop
      have hkdp_le : E.times kdp ≤ t₀ + 2 * ps.δ := by linarith
      have hprf_del : ∀ (c : P) (hc : c ∈ C), ∃ k, kin c hc < k ∧
          E.events k = .tetra (.deliver ⟨c, q, .proof
            ⟨v, (E.states (kin c hc) c).tetra.v1, (E.states (kin c hc) c).tetra.prevV1,
              (E.states (kin c hc) c).tetra.v4⟩⟩) ∧
          E.times k ≤ t₀ + ps.δ := by
        intro c hc
        have hcF := (Finset.mem_sdiff.mp hc).2
        have hsent : FastSentTetraAt leader (E.states (kin c hc)) (E.events (kin c hc))
            ⟨c, q, .proof ⟨v, (E.states (kin c hc) c).tetra.v1,
              (E.states (kin c hc) c).tetra.prevV1, (E.states (kin c hc) c).tetra.v4⟩⟩ := by
          rw [hkin_ev c hc]; right; exact ⟨rfl, rfl⟩
        obtain ⟨k, hgt, hev, ht⟩ :=
          ps.timely_tetra (kin c hc) _ (hkin_gst c hc) hcF hqF
            (hstarted_of_gtT (hkin_gtT c hc) q hqC) hsent
        exact ⟨k, hgt, hev, by linarith [hkin_le c hc]⟩
      choose kprf hkprf_gt hkprf_ev hkprf_le using hprf_del
      obtain ⟨kmax, hkmax_base, hkmax_all, hkmax_t⟩ :=
        exists_sup_step_le E.times_mono (S := C)
          (g := fun c ↦ if h : c ∈ C then kprf c h else 0)
          (k₀ := max (kin q hqC) kdp) (T := t₀ + 2 * ps.δ)
          (by rcases max_cases (kin q hqC) kdp with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
            linarith [hkin_le q hqC])
          (fun c hc ↦ by simp [hc]; linarith [hkprf_le c hc])
      have hkmax_kin : kin q hqC ≤ kmax := le_trans (le_max_left _ _) hkmax_base
      have hkmax_kdp : kdp ≤ kmax := le_trans (le_max_right _ _) hkmax_base
      have hv_k1 : (E.states (kmax + 1) q).tetra.view = v :=
        hview_eq_v_succ hqC hkmax_kin (by linarith)
      have hv1_eq_l : ∀ {k : ℕ} {y : V}, E.events k = .tetra (.vote1 q y) →
          (E.states k q).tetra.view = v → y = l := by
        intro k y hv1_ev hvk
        have hs := E.step_valid k; rw [hv1_ev] at hs
        have hrcvd := hs.2.1.2.2.2.2.2.1
        rw [hvk, hv_leader] at hrcvd
        obtain ⟨j, _, hj_ev, hj_v⟩ := fast_rcvdPropose_auth E hqF hpF hrcvd
        exact hp_prop_eq_l hj_ev hj_v
      by_cases hvot : (E.states (kmax + 1) q).tetra.voted = true
      · have hinit_f : (E.states (kin q hqC + 1) q).tetra.voted = false := by
          have hs := E.step_valid (kin q hqC); rw [hkin_ev q hqC] at hs
          rw [hs.2.2.2.2]; simp
        obtain ⟨k₁, hk₁_ge, hk₁_lt, hf, ht⟩ :=
          exists_bool_flip_step (g := fun k ↦ (E.states k q).tetra.voted) (by omega) hinit_f hvot
        obtain ⟨y, hy⟩ := fast_voted_flip E hf ht
        have hk₁_t : E.times k₁ ≤ t₀ + 2 * ps.δ :=
          le_trans (E.times_mono (show k₁ ≤ kmax by omega)) hkmax_t
        have hv₁ : (E.states k₁ q).tetra.view = v := hview_eq_v hqC (by omega) (by linarith)
        have hyl := hv1_eq_l hy hv₁; subst hyl
        exact ⟨k₁, hy, hv₁,
          le_trans (hkin_gst q hqC) (E.times_mono (show kin q hqC ≤ k₁ by omega)), hk₁_t⟩
      · have hnotv : (E.states (kmax + 1) q).tetra.voted = false := by
          cases h : (E.states (kmax + 1) q).tetra.voted <;> simp_all
        have hq_prop : (E.states (kmax + 1) q).tetra.rcvdPropose p = some ⟨v, l⟩ := by
          obtain ⟨e, he, hve⟩ := fast_tetra_rcvd_ge_after_deliver E (·.rcvdPropose) VoteEntry.view
            extPrp
            (fun _ _ msg ↦ by cases msg <;> simp [extPrp])
            (fun _ _ msg _ hne ↦ by cases msg <;> simp [hne])
            ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl,
              fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ hkdp_ev rfl
            (show kdp < kmax + 1 by omega)
          dsimp only at hve
          obtain ⟨j, hj_lt, hj_ev, hj_v⟩ := fast_rcvdPropose_auth E hqF hpF he
          have hve_le : e.view ≤ v := by
            have := fast_tetra_view_stays_le E hpF (hstays p hpF) (k := j)
              (le_trans (E.times_mono (show j ≤ kmax by omega)) (by linarith))
            omega
          have hve_eq : e.view = v := by omega
          have he_val : e.val = l := hp_prop_eq_l hj_ev (by omega)
          have : e = ⟨v, l⟩ := VoteEntry.ext hve_eq he_val
          rwa [this] at he
        have hprf_exact : ∀ c (hc : c ∈ C),
            (E.states (kmax + 1) q).tetra.rcvdProof c =
              some ⟨v, (E.states (kin c hc) c).tetra.v1, (E.states (kin c hc) c).tetra.prevV1,
                (E.states (kin c hc) c).tetra.v4⟩ := by
          intro c hc
          have hcF := (Finset.mem_sdiff.mp hc).2
          have hle : kprf c hc < kmax + 1 := by
            have := hkmax_all c hc; simp [hc] at this; omega
          obtain ⟨m, hm, hvm⟩ := fast_tetra_rcvd_ge_after_deliver E (·.rcvdProof)
            ProofPayload.view extPrf
            (fun _ _ msg ↦ by cases msg <;> simp [extPrf])
            (fun _ _ msg _ hne ↦ by cases msg <;> simp [hne])
            ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
              fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ (hkprf_ev c hc) rfl hle
          dsimp only at hvm
          obtain ⟨jn, hjn_lt, hjn_ev, hmeq⟩ := fast_rcvdProof_auth E hqF hcF hm
          have hvm_le : m.view ≤ v := by
            by_contra hgt; push Not at hgt
            have h1 := hstays c hcF jn m.view hjn_ev hgt
            have h2 := E.times_mono (show jn ≤ kmax by omega); linarith
          have hvm_eq : m.view = v := by omega
          rw [hvm_eq] at hjn_ev
          have hjn_eq : jn = kin c hc := fast_newView_unique E hjn_ev (hkin_ev c hc)
          subst hjn_eq
          have hm_eq : m = ⟨v, (E.states (kin c hc) c).tetra.v1,
              (E.states (kin c hc) c).tetra.prevV1, (E.states (kin c hc) c).tetra.v4⟩ := by
            rw [hmeq, hvm_eq]
          rwa [hm_eq] at hm
        -- Prove `safeValFollower` holds for `l` at `(E.states (kmax + 1) q).tetra`!
        have hsafeF : safeValFollower f v (E.states (kmax + 1) q).tetra.rcvdProof l := by
          let S4 := C.filter fun c ↦
            ∃ hc : c ∈ C, ((E.states (kin c hc) c).tetra.v4).isSome
          by_cases hS4 : S4.Nonempty
          · let v4Of : P → ℕ := fun c ↦
              if hc : c ∈ C then
                match (E.states (kin c hc) c).tetra.v4 with
                | some e => e.view
                | none => 0
              else 0
            obtain ⟨cstar, hcstar_S4, hcstar_max⟩ := Finset.exists_max_image S4 v4Of hS4
            obtain ⟨hcstar_C, _, hsome⟩ := Finset.mem_filter.mp hcstar_S4
            have hcstarF := (Finset.mem_sdiff.mp hcstar_C).2
            cases he₄ : (E.states (kin cstar hcstar_C) cstar).tetra.v4 with
            | none => rw [he₄] at hsome; cases hsome
            | some e₄ =>
              obtain ⟨he₄_1, he₄_le, j₄, _, hj₄_ev, hj₄_v⟩ :=
                fast_v4_history E hcstarF (kin cstar hcstar_C) e₄ he₄
              have hv'lt : e₄.view < v := by
                have hs := E.step_valid (kin cstar hcstar_C)
                rw [hkin_ev cstar hcstar_C] at hs; have := hs.2.2.2.1; omega
              obtain ⟨Q₃, hQ₃, hQ₃v⟩ := fast_vote4_implies_quorum_vote3 E hj₄_ev
              obtain ⟨s₃, hs₃Q, hs₃F⟩ := blocking_has_correct hres hF
                (le_trans (by rw [blockingSize_eq, quorumSize_eq]; omega) hQ₃)
              obtain ⟨j₃, _, hj₃_ev, hj₃_v⟩ := hQ₃v s₃ hs₃Q hs₃F
              obtain ⟨Q₂, hQ₂, hQ₂v⟩ := fast_vote3_implies_quorum_vote2 E hj₃_ev
              have he₄_val : e₄.val = l := by
                by_contra hne
                exact hno_quorum_vote2_ne hv'lt hne ⟨Q₂, hQ₂, fun s hsQ hsF ↦ by
                  obtain ⟨j₂, _, hj₂, hj₂v⟩ := hQ₂v s hsQ hsF
                  exact ⟨j₂, hj₂, by omega⟩⟩
              obtain ⟨s₂, hs₂Q, hs₂F⟩ := blocking_has_correct hres hF
                (le_trans (by rw [blockingSize_eq, quorumSize_eq]; omega) hQ₂)
              obtain ⟨j₂, _, hj₂_ev, hj₂_v⟩ := hQ₂v s₂ hs₂Q hs₂F
              obtain ⟨Q₁, hQ₁, hQ₁v⟩ := fast_vote2_implies_quorum_vote1 E hj₂_ev
              right; right
              refine ⟨C, e₄.view, hC_card, he₄_1, hv'lt, ?_, ?_⟩
              · intro c hcC
                have hcF := (Finset.mem_sdiff.mp hcC).2
                refine ⟨_, hprf_exact c hcC, rfl, fun e' he' ↦ ?_⟩
                dsimp only at he'
                have hc_S4 : c ∈ S4 := Finset.mem_filter.mpr ⟨hcC, hcC, by simp [he']⟩
                have hmax := hcstar_max c hc_S4
                simp only [v4Of, hcC, hcstar_C, ↓reduceDIte, he', he₄] at hmax
                rcases lt_or_eq_of_le hmax with hlt | heq
                · exact Or.inl hlt
                · obtain ⟨_, _, j', _, hj'_ev, hj'_v⟩ :=
                    fast_v4_history E hcF (kin c hcC) e' he'
                  have hval_eq := fast_vote4_same_view_eq E hres hF hj'_ev hj₄_ev (by omega)
                  exact Or.inr ⟨heq, hval_eq.trans he₄_val⟩
              · left
                let B := Q₁ \ F
                have hB_card : blockingSize P f ≤ B.card := quorum_correct_card_ge_blocking hF hQ₁
                refine ⟨B, hB_card, fun s hsB ↦ ?_⟩
                obtain ⟨hsQ₁, hsF⟩ := Finset.mem_sdiff.mp hsB
                have hsC : s ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsF⟩
                obtain ⟨j₁, _, hj₁_ev, hj₁_v⟩ := hQ₁v s hsQ₁ hsF
                have hj₁_v' : (E.states j₁ s).tetra.view = e₄.view := by omega
                have hj₁_lt : j₁ < kin s hsC := by
                  by_contra hge; push Not at hge
                  rcases eq_or_lt_of_le hge with heq | hlt
                  · rw [← heq, hkin_ev s hsC] at hj₁_ev; cases hj₁_ev
                  · have := fast_tetra_view_ge_after_newView E (hkin_ev s hsC) hlt; omega
                refine ⟨_, hprf_exact s hsC, rfl, ?_⟩
                rcases fast_v1_persist E hres hsF hj₁_ev (kin s hsC) hj₁_lt with
                  ⟨e, he, hle, hval⟩ | ⟨e, e', he, he', hle, hne⟩
                · right; left; exact ⟨e, he, by omega, hval.trans he₄_val⟩
                · right; right; exact ⟨e, e', he, he', by omega, hne⟩
          · right; left
            refine ⟨C, hC_card, fun c hcC ↦ ⟨_, hprf_exact c hcC, rfl, fun e' he' ↦ ?_⟩⟩
            dsimp only at he'
            exact absurd ⟨c, Finset.mem_filter.mpr ⟨hcC, hcC, by simp [he']⟩⟩ hS4
        have hkmax_gtT : T < E.times (kmax + 1) :=
          lt_of_lt_of_le (hkin_gtT q hqC) (E.times_mono (by omega))
        have hq_lock_chk : ∀ l', (E.states (kmax + 1) q).lock = some l' → l' = l := by
          intro l' hl'
          obtain ⟨jl', _, hjl'⟩ := fast_lock_some_implies_lockCommit E hqF hl'
          exact locks_agree E hres hF ⟨jl', hjl'⟩ ⟨kl, hkl_ev⟩
        have hpre1 : FastVote1Pre valid leader f (E.states (kmax + 1) q) l :=
          ⟨hstarted_of_gtT hkmax_gtT q hqC, hq_lock_chk,
            ⟨by omega, hnotv, hl_valid, by rw [hv_k1, hv_leader]; exact hq_prop,
              ⟨C, hC_card, fun c hcC ↦ ⟨_, hprf_exact c hcC, by rw [hv_k1]⟩⟩,
              by rw [hv_k1]; exact hsafeF⟩⟩
        obtain ⟨k', hk'_gt, hk'_t, hact⟩ := E.prompt_vote1 kmax q l hqF hpre1
        rcases hact with ⟨y, hy⟩ | hdiff
        · have hv_k' : (E.states k' q).tetra.view = v := hview_eq_v hqC (by omega) (by linarith)
          have hyl := hv1_eq_l hy hv_k'; subst hyl
          exact ⟨k', hy, hv_k',
            le_trans (hkin_gst q hqC) (E.times_mono (show kin q hqC ≤ k' by omega)), by linarith⟩
        · exact absurd ((hview_eq_v hqC (by omega) (by linarith)).trans hv_k1.symm) hdiff
    exact fast_liveness_rounds_from_vote1 E ps hres hF hv1 kin hkin_ev hkin_gtT hkin_gst hkin_le
      hstays hstarted_of_gtT hvote1_all

end FastLivenessHelpers

end Papers.arxiv_2606_03754

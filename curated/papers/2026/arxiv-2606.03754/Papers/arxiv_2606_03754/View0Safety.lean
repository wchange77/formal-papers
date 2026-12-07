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

public import Papers.arxiv_2606_03754.Defs

/-!
# Fast TetraBFT View-0 Safety and Cross-View Agreement

This module establishes the view-0 invariants, Validity, and Lemmas 1–4 of Fast TetraBFT
(`arXiv:2606.03754`, §4, §5, Figures 1–3) unconditionally under standard Lean axioms.

## Main results

* `fast_validity`: every value decided by a correct process (in view `0` or a higher view) is valid
  (§2, §5).
* `locks_agree` (Lemma 1, `lem:locks-agree`): if two correct processes lock `x` and `x'`, then
  `x = x'`.
* `view0_agree` (Lemma 2, `lem:view0-agree`): any two correct processes deciding in view `0` decide
  the same value.
* `no_unlock_of_locked_by_f_add_one` (Lemma 3, `lem:no-unlock`): if `f + 1` correct processes lock
  `x`, then no correct process can unlock `x`.
* `agree_view0_and_higher_view` (Lemma 4, `lem:agree-tetra-wrapper`): if two correct processes
  decide `x` in view `0` and `x'` in a view `> 0`, then `x = x'`.
-/

public section

namespace Papers.arxiv_2606_03754

open Cslib.Distributed.AsyncByzantine (Envelope)

section FastHelpers

/-- If a Boolean trace is `false` at `k₁` and `true` at `k₂` (`k₁ ≤ k₂`), there is a step
`k ∈ [k₁, k₂)` where it flips from `false` to `true`. -/
theorem exists_bool_flip_step {g : ℕ → Bool} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (hf : g k₁ = false) (ht : g k₂ = true) :
    ∃ k, k₁ ≤ k ∧ k < k₂ ∧ g k = false ∧ g (k + 1) = true := by
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := by omega
    subst h0; rw [hf] at ht; cases ht
  | succ k₂ ih =>
    by_cases hcur : g k₂ = true
    · by_cases hlt : k₁ ≤ k₂
      · obtain ⟨k, h1, h2, h3, h4⟩ := ih hlt hcur
        exact ⟨k, h1, Nat.lt_succ_of_lt h2, h3, h4⟩
      · have heq : k₁ = k₂ + 1 := by omega
        subst heq; rw [hf] at ht; cases ht
    · have hcurf : g k₂ = false := by cases h : g k₂ <;> simp_all
      by_cases hlt : k₁ ≤ k₂
      · exact ⟨k₂, hlt, Nat.lt_succ_self k₂, hcurf, ht⟩
      · have heq : k₁ = k₂ + 1 := by omega
        subst heq; rw [hf] at ht; cases ht

/-- Given a finite set `S` of indices mapped to steps `g s` all with timestamp `≤ T` and a base
step `k₀` with timestamp `≤ T`, there is a step `kmax ≥ k₀` dominating all `g s` (`s ∈ S`) with
timestamp `≤ T`. -/
theorem exists_sup_step_le_time {P : Type*} {times : ℕ → ℝ}
    {S : Finset P} {g : P → ℕ} {k₀ : ℕ} {T : ℝ}
    (hk₀ : times k₀ ≤ T) (hS : ∀ s ∈ S, times (g s) ≤ T) :
    ∃ kmax, k₀ ≤ kmax ∧ (∀ s ∈ S, g s ≤ kmax) ∧ times kmax ≤ T := by
  classical
  refine ⟨max k₀ (S.sup g), le_max_left _ _,
    fun s hs ↦ le_trans (Finset.le_sup hs) (le_max_right _ _), ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.sup_empty, max_eq_left bot_le]; exact hk₀
  · obtain ⟨smax, hsmax, hmax_eq⟩ := Finset.exists_mem_eq_sup S hne g
    rw [hmax_eq]
    rcases le_total k₀ (g smax) with h | h
    · rw [max_eq_right h]; exact hS smax hsmax
    · rw [max_eq_left h]; exact hk₀

end FastHelpers

section View0Safety

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
variable {valid : V → Prop} {initLeader : P} {leader : ℕ → P}
variable {f : ℕ} {F : Finset P} {initVal : P → V}

/-- Local per-process step dispatcher for `FastExecution`: at step `k`, process `p`'s local state
either stays unchanged or evolves via one of the 15 local Fast TetraBFT transitions on `p`. -/
theorem fast_local_step_cases (E : FastExecution valid initLeader leader f F initVal)
    (k : ℕ) (p : P) :
    E.states (k + 1) p = E.states k p ∨
    (E.events k = .sendFastPropose p ∧ FastSendProposePre initLeader p (E.states k p) ∧
      E.states (k + 1) p = { E.states k p with sentFastPropose := true }) ∨
    (∃ env, E.events k = .deliverView0 env ∧ env.dest = p ∧
      E.states (k + 1) p = (E.states k p).receiveView0 initLeader env.src env.body) ∨
    (∃ x, E.events k = .vote0 p x ∧ FastVote0Pre valid (E.states k p) x ∧
      E.states (k + 1) p = { E.states k p with voted0 := true }) ∨
    (∃ x, E.events k = .lockCommit p x ∧ FastLockCommitPre f (E.states k p) x ∧
      E.states (k + 1) p = (E.states k p).lockVal x) ∨
    (∃ x, E.events k = .decideView0 p x ∧ FastDecideView0Pre f (E.states k p) x ∧
      E.states (k + 1) p = { E.states k p with decided0 := true }) ∨
    (E.events k = .timeout p ∧ (E.states k p).startedTetra = false ∧
      E.states (k + 1) p = (E.states k p).startTetra) ∨
    (E.events k = .unlock p ∧ FastUnlockPre f (E.states k p) ∧
      E.states (k + 1) p = { E.states k p with lock := none }) ∨
    (∃ v, E.events k = .tetra (.newView p v) ∧ (E.states k p).startedTetra = true ∧
      1 ≤ v ∧ (E.states k p).tetra.view < v ∧
      E.states (k + 1) p = { E.states k p with tetra := (E.states k p).tetra.enterView v }) ∨
    (∃ env, E.events k = .tetra (.deliver env) ∧ env.dest = p ∧
      (E.states k p).startedTetra = true ∧
      E.states (k + 1) p = (E.states k p).receiveTetra env.src env.body) ∨
    (∃ x, E.events k = .tetra (.propose p x) ∧ FastProposePre valid leader f p (E.states k p) x ∧
      E.states (k + 1) p =
        { E.states k p with tetra := { (E.states k p).tetra with proposed := true } }) ∨
    (∃ x, E.events k = .tetra (.vote1 p x) ∧ FastVote1Pre valid leader f (E.states k p) x ∧
      E.states (k + 1) p = { E.states k p with tetra := (E.states k p).tetra.castVote1 x }) ∨
    (∃ x, E.events k = .tetra (.vote2 p x) ∧ (E.states k p).startedTetra = true ∧
      TetraVote2Pre f (E.states k p).tetra x ∧
      E.states (k + 1) p = { E.states k p with tetra := (E.states k p).tetra.castVote2 x }) ∨
    (∃ x, E.events k = .tetra (.vote3 p x) ∧ (E.states k p).startedTetra = true ∧
      TetraVote3Pre f (E.states k p).tetra x ∧
      E.states (k + 1) p = { E.states k p with tetra := (E.states k p).tetra.castVote3 x }) ∨
    (∃ x, E.events k = .tetra (.vote4 p x) ∧ (E.states k p).startedTetra = true ∧
      TetraVote4Pre f (E.states k p).tetra x ∧
      E.states (k + 1) p = { E.states k p with tetra := (E.states k p).tetra.castVote4 x }) ∨
    (∃ x, E.events k = .tetra (.decide p x) ∧ (E.states k p).startedTetra = true ∧
      TetraDecidePre f (E.states k p).tetra x ∧
      E.states (k + 1) p =
        { E.states k p with tetra := { (E.states k p).tetra with decidedInView := true } }) := by
  have hs := E.step_valid k
  cases hev : E.events k with
  | sendFastPropose q =>
    rw [hev] at hs; rcases hs with ⟨_, hpre, hsu⟩
    by_cases h : p = q
    · subst h; exact Or.inr (Or.inl ⟨rfl, hpre, by rw [hsu]; simp⟩)
    · exact Or.inl (by rw [hsu]; simp [h])
  | deliverView0 env =>
    rw [hev] at hs; rcases hs with ⟨_, hsu⟩
    by_cases h : p = env.dest
    · subst h; exact Or.inr (Or.inr (Or.inl ⟨env, rfl, rfl, by rw [hsu]; simp⟩))
    · exact Or.inl (by rw [hsu]; simp [h])
  | vote0 q x =>
    rw [hev] at hs; rcases hs with ⟨_, hpre, hsu⟩
    by_cases h : p = q
    · subst h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, rfl, hpre, by rw [hsu]; simp⟩)))
    · exact Or.inl (by rw [hsu]; simp [h])
  | lockCommit q x =>
    rw [hev] at hs; rcases hs with ⟨_, hpre, hsu⟩
    by_cases h : p = q
    · subst h; right; right; right; right; left; exact ⟨x, rfl, hpre, by rw [hsu]; simp⟩
    · exact Or.inl (by rw [hsu]; simp [h])
  | decideView0 q x =>
    rw [hev] at hs; rcases hs with ⟨_, hpre, hsu⟩
    by_cases h : p = q
    · subst h; right; right; right; right; right; left; exact ⟨x, rfl, hpre, by rw [hsu]; simp⟩
    · exact Or.inl (by rw [hsu]; simp [h])
  | timeout q =>
    rw [hev] at hs; rcases hs with ⟨_, hpre, hsu⟩
    by_cases h : p = q
    · subst h; right; right; right; right; right; right; left; exact ⟨rfl, hpre, by rw [hsu]; simp⟩
    · exact Or.inl (by rw [hsu]; simp [h])
  | unlock q =>
    rw [hev] at hs; rcases hs with ⟨_, hpre, hsu⟩
    by_cases h : p = q
    · subst h; right; right; right; right; right; right; right; left
      exact ⟨rfl, hpre, by rw [hsu]; simp⟩
    · exact Or.inl (by rw [hsu]; simp [h])
  | tetra tev =>
    rw [hev] at hs
    cases tev with
    | newView q v =>
      rcases hs with ⟨_, hst, hv1, hlt, hsu⟩
      by_cases h : p = q
      · subst h; right; right; right; right; right; right; right; right; left
        exact ⟨v, rfl, hst, hv1, hlt, by rw [hsu]; simp⟩
      · exact Or.inl (by rw [hsu]; simp [h])
    | deliver env =>
      rcases hs with ⟨_, hst, hsu⟩
      by_cases h : p = env.dest
      · subst h; right; right; right; right; right; right; right; right; right; left
        exact ⟨env, rfl, rfl, hst, by rw [hsu]; simp⟩
      · exact Or.inl (by rw [hsu]; simp [h])
    | propose q x =>
      rcases hs with ⟨_, hpre, hsu⟩
      by_cases h : p = q
      · subst h; right; right; right; right; right; right; right; right; right; right; left
        exact ⟨x, rfl, hpre, by rw [hsu]; simp⟩
      · exact Or.inl (by rw [hsu]; simp [h])
    | vote1 q x =>
      rcases hs with ⟨_, hpre, hsu⟩
      by_cases h : p = q
      · subst h; right; right; right; right; right; right; right; right; right; right; right; left
        exact ⟨x, rfl, hpre, by rw [hsu]; simp⟩
      · exact Or.inl (by rw [hsu]; simp [h])
    | vote2 q x =>
      rcases hs with ⟨_, hst, hpre, hsu⟩
      by_cases h : p = q
      · subst h; right; right; right; right; right; right; right; right; right; right; right; right
        left; exact ⟨x, rfl, hst, hpre, by rw [hsu]; simp⟩
      · exact Or.inl (by rw [hsu]; simp [h])
    | vote3 q x =>
      rcases hs with ⟨_, hst, hpre, hsu⟩
      by_cases h : p = q
      · subst h; right; right; right; right; right; right; right; right; right; right; right; right
        right; left; exact ⟨x, rfl, hst, hpre, by rw [hsu]; simp⟩
      · exact Or.inl (by rw [hsu]; simp [h])
    | vote4 q x =>
      rcases hs with ⟨_, hst, hpre, hsu⟩
      by_cases h : p = q
      · subst h; right; right; right; right; right; right; right; right; right; right; right; right
        right; right; left; exact ⟨x, rfl, hst, hpre, by rw [hsu]; simp⟩
      · exact Or.inl (by rw [hsu]; simp [h])
    | decide q x =>
      rcases hs with ⟨_, hst, hpre, hsu⟩
      by_cases h : p = q
      · subst h; right; right; right; right; right; right; right; right; right; right; right; right
        right; right; right; exact ⟨x, rfl, hst, hpre, by rw [hsu]; simp⟩
      · exact Or.inl (by rw [hsu]; simp [h])
    | stutter => exact Or.inl (by rw [hs])

/-- Helper for step-to-step preservation across `k₁ ≤ k₂`. -/
private theorem mono_of_step (P' : ℕ → Prop) (hstep : ∀ k, P' k → P' (k + 1))
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (h : P' k₁) : P' k₂ := by
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := by omega
    subst h0; exact h
  | succ k₂ ih =>
    by_cases hlt : k₁ ≤ k₂
    · exact hstep k₂ (ih hlt)
    · have heq : k₁ = k₂ + 1 := by omega
      subst heq; exact h

/-- View-0 receive buffers change only on `.deliverView0 env` with `env.dest = p`. -/
private theorem fast_view0_buf_step_cases (E : FastExecution valid initLeader leader f F initVal)
    (k : ℕ) (p : P) :
    ((E.states (k + 1) p).rcvdFastPropose = (E.states k p).rcvdFastPropose ∧
      (E.states (k + 1) p).rcvdVote0 = (E.states k p).rcvdVote0 ∧
      (E.states (k + 1) p).rcvdCommit = (E.states k p).rcvdCommit) ∨
    (∃ env, E.events k = .deliverView0 env ∧ env.dest = p ∧
      E.states (k + 1) p = (E.states k p).receiveView0 initLeader env.src env.body) := by
  rcases fast_local_step_cases E k p with hs | ⟨_, _, hs⟩ | ⟨env, hev, hd, hs⟩ | ⟨_, _, _, hs⟩ |
    ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ <;>
    try (left; rw [hs]; exact ⟨rfl, rfl, rfl⟩)
  right; exact ⟨env, hev, hd, hs⟩

/-- `unlockVote2` changes only on `.tetra (.deliver env)` with `env.dest = p`. -/
private theorem fast_unlockVote2_step_cases (E : FastExecution valid initLeader leader f F initVal)
    (k : ℕ) (p : P) :
    (E.states (k + 1) p).unlockVote2 = (E.states k p).unlockVote2 ∨
    (∃ env, E.events k = .tetra (.deliver env) ∧ env.dest = p ∧
      E.states (k + 1) p = (E.states k p).receiveTetra env.src env.body) := by
  rcases fast_local_step_cases E k p with hs | ⟨_, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ |
    ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, _, _, _, hs⟩ |
    ⟨env, hev, hd, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ <;>
    try (left; exact congrArg (·.unlockVote2) hs)
  · left; simp [hs]
  · right; exact ⟨env, hev, hd, hs⟩

/-! ### Monotonicity and flag invariants in `FastExecution` -/

/-- `startedTetra` is monotonically non-decreasing (once `true`, it stays `true` forever). -/
theorem fast_startedTetra_step (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k : ℕ} (h : (E.states k p).startedTetra = true) :
    (E.states (k + 1) p).startedTetra = true := by
  rcases fast_local_step_cases E k p with hs | ⟨_, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ |
    ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ <;>
    rw [hs] <;> simp [h]

/-- Once `startedTetra = true` at step `k₁`, it remains `true` at all `k₂ ≥ k₁`. -/
theorem fast_startedTetra_mono (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (h : (E.states k₁ p).startedTetra = true) :
    (E.states k₂ p).startedTetra = true :=
  mono_of_step (fun k ↦ (E.states k p).startedTetra = true) (fun _ ↦ fast_startedTetra_step E) hle h

/-- After `timeout p` at step `k₁`, `(E.states k₂ p).startedTetra = true` for all `k₂ > k₁`. -/
theorem fast_startedTetra_after_timeout (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k₁ k₂ : ℕ} (hto : E.events k₁ = .timeout p) (hlt : k₁ < k₂) :
    (E.states k₂ p).startedTetra = true := by
  have hs := E.step_valid k₁; rw [hto] at hs
  rcases hs with ⟨_, _, hsu⟩
  have h1 : (E.states (k₁ + 1) p).startedTetra = true := by rw [hsu]; simp
  exact fast_startedTetra_mono E (by omega) h1

/-- If `startedTetra` flips from `false` to `true` at step `k`, then `E.events k = .timeout p`. -/
theorem fast_startedTetra_flip (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k : ℕ} (hf : (E.states k p).startedTetra = false)
    (ht : (E.states (k + 1) p).startedTetra = true) :
    E.events k = .timeout p := by
  rcases fast_local_step_cases E k p with hs | ⟨_, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ |
    ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨hev, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ <;>
    rw [hs] at ht <;> simp [hf] at ht
  exact hev

/-- If `(E.states k p).startedTetra = true` for `p ∉ F`, then `p` timed out at some `j < k`. -/
theorem fast_exists_timeout_of_startedTetra (E : FastExecution valid initLeader leader f F initVal)
    {p : P} (hp : p ∉ F) {k : ℕ} (h : (E.states k p).startedTetra = true) :
    ∃ j < k, E.events j = .timeout p := by
  have h0 : (E.states 0 p).startedTetra = false := by rw [E.init_eq p hp]; rfl
  obtain ⟨j, _, hjk, hf, ht⟩ :=
    exists_bool_flip_step (g := fun i ↦ (E.states i p).startedTetra) (Nat.zero_le k) h0 h
  exact ⟨j, hjk, fast_startedTetra_flip E hf ht⟩

/-- `sentFastPropose` is monotonically non-decreasing. -/
theorem fast_sentFastPropose_mono (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (h : (E.states k₁ p).sentFastPropose = true) :
    (E.states k₂ p).sentFastPropose = true := by
  refine mono_of_step (fun k ↦ (E.states k p).sentFastPropose = true) (fun k hk ↦ ?_) hle h
  rcases fast_local_step_cases E k p with hs | ⟨_, _, hs⟩ | ⟨env, _, _, hs⟩ | ⟨_, _, _, hs⟩ |
    ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ <;>
    try (rw [hs]; exact hk)
  · rw [hs]
  · rw [hs, FastProcState.receiveView0_sentFastPropose]; exact hk

/-- A process executes `sendFastPropose` at most once. -/
theorem fast_sendFastPropose_unique (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k₁ k₂ : ℕ} (h₁ : E.events k₁ = .sendFastPropose p)
    (h₂ : E.events k₂ = .sendFastPropose p) : k₁ = k₂ := by
  by_contra hne
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this h₂ h₁ (Ne.symm hne) (by omega)
  have hs₁ := E.step_valid k₁; rw [h₁] at hs₁
  have hs₂ := E.step_valid k₂; rw [h₂] at hs₂
  have ht : (E.states (k₁ + 1) p).sentFastPropose = true := by rw [hs₁.2.2]; simp
  have ht2 := fast_sentFastPropose_mono E (by omega : k₁ + 1 ≤ k₂) ht
  rw [hs₂.2.1.2.2] at ht2; cases ht2

/-- `voted0` is monotonically non-decreasing. -/
theorem fast_voted0_mono (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (h : (E.states k₁ p).voted0 = true) :
    (E.states k₂ p).voted0 = true := by
  refine mono_of_step (fun k ↦ (E.states k p).voted0 = true) (fun k hk ↦ ?_) hle h
  rcases fast_local_step_cases E k p with hs | ⟨_, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ |
    ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ <;>
    rw [hs] <;> simp [hk]

/-- If `voted0` flips from `false` to `true` at step `k`, then `E.events k = .vote0 p x`. -/
theorem fast_voted0_flip (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k : ℕ} (hf : (E.states k p).voted0 = false)
    (ht : (E.states (k + 1) p).voted0 = true) :
    ∃ x, E.events k = .vote0 p x := by
  rcases fast_local_step_cases E k p with hs | ⟨_, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨x, hev, _, hs⟩ |
    ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ <;>
    rw [hs] at ht <;> simp [hf] at ht
  exact ⟨x, hev⟩

/-- Each process sends `VOTE0` at most once (Figure 3, `voted` flag at `line:pre-vote`). -/
theorem fast_vote0_unique (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k₁ k₂ : ℕ} {x₁ x₂ : V}
    (h₁ : E.events k₁ = .vote0 p x₁) (h₂ : E.events k₂ = .vote0 p x₂) :
    k₁ = k₂ ∧ x₁ = x₂ := by
  have heq : k₁ = k₂ := by
    by_contra hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂ x₁ x₂
    · exact this h₂ h₁ (Ne.symm hne) (by omega)
    have hs₁ := E.step_valid k₁; rw [h₁] at hs₁
    have hs₂ := E.step_valid k₂; rw [h₂] at hs₂
    have ht : (E.states (k₁ + 1) p).voted0 = true := by rw [hs₁.2.2]; simp
    have ht2 := fast_voted0_mono E (by omega : k₁ + 1 ≤ k₂) ht
    rw [hs₂.2.1.2.1] at ht2; cases ht2
  subst heq
  rw [h₁] at h₂
  exact ⟨rfl, (FastEvent.vote0.inj h₂).2⟩

/-- `committed0` is monotonically non-decreasing. -/
theorem fast_committed0_mono (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (h : (E.states k₁ p).committed0 = true) :
    (E.states k₂ p).committed0 = true := by
  refine mono_of_step (fun k ↦ (E.states k p).committed0 = true) (fun k hk ↦ ?_) hle h
  rcases fast_local_step_cases E k p with hs | ⟨_, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ |
    ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ <;>
    rw [hs] <;> simp [hk]

/-- If `committed0` flips from `false` to `true` at step `k`, then
`E.events k = .lockCommit p x`. -/
theorem fast_committed0_flip (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k : ℕ} (hf : (E.states k p).committed0 = false)
    (ht : (E.states (k + 1) p).committed0 = true) :
    ∃ x, E.events k = .lockCommit p x := by
  rcases fast_local_step_cases E k p with hs | ⟨_, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ |
    ⟨x, hev, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ <;>
    rw [hs] at ht <;> simp [hf] at ht
  exact ⟨x, hev⟩

/-- Each process executes `lockCommit` at most once. -/
theorem fast_lockCommit_unique (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k₁ k₂ : ℕ} {x₁ x₂ : V}
    (h₁ : E.events k₁ = .lockCommit p x₁) (h₂ : E.events k₂ = .lockCommit p x₂) :
    k₁ = k₂ ∧ x₁ = x₂ := by
  have heq : k₁ = k₂ := by
    by_contra hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂ x₁ x₂
    · exact this h₂ h₁ (Ne.symm hne) (by omega)
    have hs₁ := E.step_valid k₁; rw [h₁] at hs₁
    have hs₂ := E.step_valid k₂; rw [h₂] at hs₂
    have ht : (E.states (k₁ + 1) p).committed0 = true := by rw [hs₁.2.2]; simp
    have ht2 := fast_committed0_mono E (by omega : k₁ + 1 ≤ k₂) ht
    rw [hs₂.2.1.2.1] at ht2; cases ht2
  subst heq
  rw [h₁] at h₂
  exact ⟨rfl, (FastEvent.lockCommit.inj h₂).2⟩

/-- If `decided0` flips from `false` to `true` at step `k`, then `E.events k = .decideView0 p x`. -/
theorem fast_decided0_flip (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k : ℕ} (hf : (E.states k p).decided0 = false)
    (ht : (E.states (k + 1) p).decided0 = true) :
    ∃ x, E.events k = .decideView0 p x := by
  rcases fast_local_step_cases E k p with hs | ⟨_, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ |
    ⟨_, _, _, hs⟩ | ⟨x, hev, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ <;>
    rw [hs] at ht <;> simp [hf] at ht
  exact ⟨x, hev⟩

/-! ### Lock and `tetra.val` invariants -/

/-- Whenever `lock` changes at step `k`, it either becomes `some x` via `lockCommit p x` or becomes
`none` via `unlock p`. -/
theorem fast_lock_step_cases (E : FastExecution valid initLeader leader f F initVal)
    (k : ℕ) (p : P) :
    (E.states (k + 1) p).lock = (E.states k p).lock ∨
    (∃ x, E.events k = .lockCommit p x ∧ (E.states (k + 1) p).lock = some x) ∨
    (E.events k = .unlock p ∧ (E.states (k + 1) p).lock = none) := by
  rcases fast_local_step_cases E k p with hs | ⟨_, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ |
    ⟨x, hev, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩ | ⟨hev, _, hs⟩ | ⟨_, _, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ <;>
    try (left; simp [hs]; done)
  · right; left; exact ⟨x, hev, by rw [hs]; rfl⟩
  · right; right; exact ⟨hev, by rw [hs]⟩

/-- For a correct process `p ∉ F`, if `(E.states k p).lock = some x`, then `p` executed
`lockCommit p x` at some step `j < k`. -/
theorem fast_lock_some_implies_lockCommit (E : FastExecution valid initLeader leader f F initVal)
    {p : P} (hp : p ∉ F) {k : ℕ} {x : V} (h : (E.states k p).lock = some x) :
    ∃ j < k, E.events j = .lockCommit p x := by
  induction k with
  | zero => rw [E.init_eq p hp] at h; cases h
  | succ k ih =>
    rcases fast_lock_step_cases E k p with heq | ⟨y, hev, hsome⟩ | ⟨_, hnone⟩
    · rw [heq] at h
      obtain ⟨j, hjk, hj⟩ := ih h
      exact ⟨j, Nat.lt_succ_of_lt hjk, hj⟩
    · rw [hsome, Option.some.injEq] at h; subst h
      exact ⟨k, Nat.lt_succ_self k, hev⟩
    · rw [hnone] at h; cases h

/-- If a correct process `p ∉ F` locks `x` at `k₁` and has `lock = none` at `k₂ > k₁`, then `p`
executed `unlock p` on `x` at some step `ku` with `k₁ < ku < k₂`. -/
theorem fast_lock_none_after_lockCommit_implies_unlock
    (E : FastExecution valid initLeader leader f F initVal)
    {p : P} (hp : p ∉ F) {k₁ k₂ : ℕ} {x : V}
    (hlock : E.events k₁ = .lockCommit p x) (hlt : k₁ < k₂)
    (hnone : (E.states k₂ p).lock = none) :
    ∃ ku, k₁ < ku ∧ ku < k₂ ∧ E.UnlockedAt p x ku := by
  induction k₂ with
  | zero => omega
  | succ k₂ ih =>
    by_cases hcur : (E.states k₂ p).lock = none
    · by_cases hlt' : k₁ < k₂
      · obtain ⟨ku, h1, h2, hu⟩ := ih hlt' hcur
        exact ⟨ku, h1, Nat.lt_succ_of_lt h2, hu⟩
      · have heq : k₂ = k₁ := by omega
        subst k₂
        have hs := E.step_valid k₁; rw [hlock] at hs
        have : (E.states (k₁ + 1) p).lock = some x := by rw [hs.2.2]; simp
        rw [this] at hnone; cases hnone
    · cases hprev : (E.states k₂ p).lock with
      | none => exact absurd hprev hcur
      | some y =>
        obtain ⟨j, _, hj⟩ := fast_lock_some_implies_lockCommit E hp hprev
        have hyx : y = x := (fast_lockCommit_unique E hj hlock).2
        subst hyx
        rcases fast_lock_step_cases E k₂ p with heq | ⟨_, _, hsome⟩ | ⟨hev, _⟩
        · rw [heq, hprev] at hnone; cases hnone
        · rw [hsome] at hnone; cases hnone
        · have hgt : k₁ < k₂ := by
            have hs := E.step_valid k₂; rw [hev] at hs
            have hst := hs.2.1.1
            have hsl := E.step_valid k₁; rw [hlock] at hsl
            have hnot : (E.states k₁ p).startedTetra = false := hsl.2.1.1
            by_contra hle; push Not at hle
            have := fast_startedTetra_mono E hle hst
            rw [hnot] at this; cases this
          exact ⟨k₂, hgt, Nat.lt_succ_self k₂, hev, hprev⟩

/-- If `p ∉ F` locks `x` at `k₁` and never unlocks `x`, then `(E.states k₂ p).lock = some x` for
all `k₂ > k₁`. -/
theorem fast_lock_eq_of_never_unlocked (E : FastExecution valid initLeader leader f F initVal)
    {p : P} (hp : p ∉ F) {k₁ k₂ : ℕ} {x : V}
    (hlock : E.events k₁ = .lockCommit p x) (hlt : k₁ < k₂)
    (hnever : ∀ ku, ¬ E.UnlockedAt p x ku) :
    (E.states k₂ p).lock = some x := by
  cases h : (E.states k₂ p).lock with
  | none =>
    obtain ⟨ku, _, _, hu⟩ := fast_lock_none_after_lockCommit_implies_unlock E hp hlock hlt h
    exact absurd hu (hnever ku)
  | some y =>
    obtain ⟨j, _, hj⟩ := fast_lock_some_implies_lockCommit E hp h
    rw [(fast_lockCommit_unique E hj hlock).2]

/-- Once `startedTetra = true` and `lock = none`, `lock` remains `none` forever. -/
theorem fast_lock_none_persist (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (hst : (E.states k₁ p).startedTetra = true) (hnone : (E.states k₁ p).lock = none) :
    (E.states k₂ p).lock = none := by
  have hcomb : (E.states k₂ p).startedTetra = true ∧ (E.states k₂ p).lock = none := by
    refine mono_of_step
      (fun k ↦ (E.states k p).startedTetra = true ∧ (E.states k p).lock = none)
      (fun k ⟨hstk, hnk⟩ ↦ ⟨fast_startedTetra_step E hstk, ?_⟩) hle ⟨hst, hnone⟩
    rcases fast_lock_step_cases E k p with heq | ⟨x, hev, _⟩ | ⟨_, hn⟩
    · rw [heq, hnk]
    · have hs := E.step_valid k; rw [hev] at hs
      rw [hs.2.1.1] at hstk; cases hstk
    · exact hn
  exact hcomb.2

/-- `tetra.val` changes only at `lockCommit p x` (setting `tetra.val := x`). -/
theorem fast_tetra_val_step_cases (E : FastExecution valid initLeader leader f F initVal)
    (k : ℕ) (p : P) :
    (E.states (k + 1) p).tetra.val = (E.states k p).tetra.val ∨
    (∃ x, E.events k = .lockCommit p x ∧ (E.states (k + 1) p).tetra.val = x) := by
  rcases fast_local_step_cases E k p with hs | ⟨_, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ |
    ⟨x, hev, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ |
    ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ <;>
    try (left; simp [hs]; done)
  right; exact ⟨x, hev, by rw [hs]; rfl⟩

/-- Once `p` executes `lockCommit p x` at `k₁`, `(E.states k₂ p).tetra.val = x` for `k₂ > k₁`. -/
theorem fast_tetra_val_after_lockCommit (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k₁ k₂ : ℕ} {x : V} (hlock : E.events k₁ = .lockCommit p x) (hlt : k₁ < k₂) :
    (E.states k₂ p).tetra.val = x := by
  induction k₂ with
  | zero => omega
  | succ k₂ ih =>
    by_cases hlt' : k₁ < k₂
    · have hk := ih hlt'
      rcases fast_tetra_val_step_cases E k₂ p with heq | ⟨y, hev, hval⟩
      · rw [heq, hk]
      · have := (fast_lockCommit_unique E hev hlock).2; rw [hval, this]
    · have heq : k₂ = k₁ := by omega
      subst k₂
      have hs := E.step_valid k₁; rw [hlock] at hs
      rw [hs.2.2]; simp

/-- If `p ∉ F` has not executed `lockCommit` before step `k`, then
`(E.states k p).tetra.val = initVal p`. -/
theorem fast_tetra_val_eq_init_of_no_lock (E : FastExecution valid initLeader leader f F initVal)
    {p : P} (hp : p ∉ F) {k : ℕ} (hno : ∀ j < k, ∀ x, E.events j ≠ .lockCommit p x) :
    (E.states k p).tetra.val = initVal p := by
  induction k with
  | zero => rw [E.init_eq p hp]; rfl
  | succ k ih =>
    rcases fast_tetra_val_step_cases E k p with heq | ⟨x, hev, _⟩
    · rw [heq]; exact ih (fun j hj ↦ hno j (Nat.lt_succ_of_lt hj))
    · exact absurd hev (hno k (Nat.lt_succ_self k) x)

/-- Once `startedTetra = true`, `tetra.val` never changes again. -/
theorem fast_tetra_val_const_after_started (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (hst : (E.states k₁ p).startedTetra = true) :
    (E.states k₂ p).tetra.val = (E.states k₁ p).tetra.val := by
  have hcomb : (E.states k₂ p).startedTetra = true ∧
      (E.states k₂ p).tetra.val = (E.states k₁ p).tetra.val := by
    refine mono_of_step
      (fun k ↦ (E.states k p).startedTetra = true ∧
        (E.states k p).tetra.val = (E.states k₁ p).tetra.val)
      (fun k ⟨hstk, hvk⟩ ↦ ⟨fast_startedTetra_step E hstk, ?_⟩) hle ⟨hst, rfl⟩
    rcases fast_tetra_val_step_cases E k p with heq | ⟨x, hev, _⟩
    · rw [heq, hvk]
    · have hs := E.step_valid k; rw [hev] at hs
      rw [hs.2.1.1] at hstk; cases hstk
  exact hcomb.2

/-! ### View-0 receive-buffer persistence and authentication -/

/-- `rcvdFastPropose` is write-once: once `some x`, it remains `some x` forever. -/
theorem fast_rcvdFastPropose_persist (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k₁ k₂ : ℕ} {x : V} (hle : k₁ ≤ k₂)
    (h : (E.states k₁ p).rcvdFastPropose = some x) :
    (E.states k₂ p).rcvdFastPropose = some x := by
  refine mono_of_step (fun k ↦ (E.states k p).rcvdFastPropose = some x) (fun k hk ↦ ?_) hle h
  rcases fast_view0_buf_step_cases E k p with ⟨hfp, _, _⟩ | ⟨env, _, _, hs⟩
  · rw [hfp, hk]
  · rw [hs]; cases env.body with
    | fastPropose _ =>
      rw [FastProcState.receiveView0_fastPropose]
      split_ifs
      · rw [hk]; exact hk
      · exact hk
    | vote0 _ =>
      rw [FastProcState.receiveView0_vote0]
      cases (E.states k p).rcvdVote0 env.src <;> exact hk
    | commit _ =>
      rw [FastProcState.receiveView0_commit]
      cases (E.states k p).rcvdCommit env.src <;> exact hk

/-- `rcvdVote0` is write-once per sender: once `some x`, it remains `some x` forever. -/
theorem fast_rcvdVote0_persist (E : FastExecution valid initLeader leader f F initVal)
    {p s : P} {k₁ k₂ : ℕ} {x : V} (hle : k₁ ≤ k₂)
    (h : (E.states k₁ p).rcvdVote0 s = some x) :
    (E.states k₂ p).rcvdVote0 s = some x := by
  refine mono_of_step (fun k ↦ (E.states k p).rcvdVote0 s = some x) (fun k hk ↦ ?_) hle h
  rcases fast_view0_buf_step_cases E k p with ⟨_, hv0, _⟩ | ⟨env, _, _, hs⟩
  · rw [hv0, hk]
  · rw [hs]; cases env.body with
    | fastPropose _ =>
      rw [FastProcState.receiveView0_fastPropose]
      split_ifs <;> cases (E.states k p).rcvdFastPropose <;> exact hk
    | vote0 _ =>
      rw [FastProcState.receiveView0_vote0]
      by_cases hsrc : s = env.src
      · subst hsrc; rw [hk]; exact hk
      · cases (E.states k p).rcvdVote0 env.src
        · simp [hsrc, hk]
        · exact hk
    | commit _ =>
      rw [FastProcState.receiveView0_commit]
      cases (E.states k p).rcvdCommit env.src <;> exact hk

/-- `rcvdCommit` is write-once per sender: once `some x`, it remains `some x` forever. -/
theorem fast_rcvdCommit_persist (E : FastExecution valid initLeader leader f F initVal)
    {p s : P} {k₁ k₂ : ℕ} {x : V} (hle : k₁ ≤ k₂)
    (h : (E.states k₁ p).rcvdCommit s = some x) :
    (E.states k₂ p).rcvdCommit s = some x := by
  refine mono_of_step (fun k ↦ (E.states k p).rcvdCommit s = some x) (fun k hk ↦ ?_) hle h
  rcases fast_view0_buf_step_cases E k p with ⟨_, _, hc0⟩ | ⟨env, _, _, hs⟩
  · rw [hc0, hk]
  · rw [hs]; cases env.body with
    | fastPropose _ =>
      rw [FastProcState.receiveView0_fastPropose]
      split_ifs <;> cases (E.states k p).rcvdFastPropose <;> exact hk
    | vote0 _ =>
      rw [FastProcState.receiveView0_vote0]
      cases (E.states k p).rcvdVote0 env.src <;> exact hk
    | commit _ =>
      rw [FastProcState.receiveView0_commit]
      by_cases hsrc : s = env.src
      · subst hsrc; rw [hk]; exact hk
      · cases (E.states k p).rcvdCommit env.src
        · simp [hsrc, hk]
        · exact hk

omit [Fintype P] [DecidableEq P] [DecidableEq V] in
private theorem fast_sentView0_cases {procs : P → FastProcState P V} {ev : FastEvent P V}
    {env : Envelope P (View0Msg V)} (h : FastSentView0At procs ev env) :
    (∃ p, ev = .sendFastPropose p ∧ env.src = p ∧ env.body = .fastPropose (procs p).tetra.val) ∨
    (∃ p x, ev = .vote0 p x ∧ env.src = p ∧ env.body = .vote0 x) ∨
    (∃ p x, ev = .lockCommit p x ∧ env.src = p ∧ env.body = .commit x) := by
  cases ev with
  | sendFastPropose p =>
    have h' := (FastSentView0At_sendFastPropose ..).mp h
    exact Or.inl ⟨p, rfl, h'.1, h'.2⟩
  | vote0 p x =>
    have h' := (FastSentView0At_vote0 ..).mp h
    exact Or.inr (Or.inl ⟨p, x, rfl, h'.1, h'.2⟩)
  | lockCommit p x =>
    have h' := (FastSentView0At_lockCommit ..).mp h
    exact Or.inr (Or.inr ⟨p, x, rfl, h'.1, h'.2⟩)
  | deliverView0 _ => simp at h
  | decideView0 _ _ => simp at h
  | timeout _ => simp at h
  | unlock _ => simp at h
  | tetra _ => simp at h

/-- Authenticated channel soundness for `rcvdFastPropose`. -/
theorem fast_rcvdFastPropose_auth (E : FastExecution valid initLeader leader f F initVal)
    {p : P} (hp : p ∉ F) (hl : initLeader ∉ F) {k : ℕ} {x : V}
    (h : (E.states k p).rcvdFastPropose = some x) :
    ∃ j < k, E.events j = .sendFastPropose initLeader ∧ (E.states j initLeader).tetra.val = x := by
  induction k with
  | zero => rw [E.init_eq p hp] at h; cases h
  | succ k ih =>
    rcases fast_view0_buf_step_cases E k p with ⟨hfp, _, _⟩ | ⟨env, hev, _, hs⟩
    · rw [hfp] at h; obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩
    · rw [hs] at h
      cases hbody : env.body with
      | fastPropose y =>
        rw [hbody, FastProcState.receiveView0_fastPropose] at h
        split_ifs at h with hsrc
        · cases hcur : (E.states k p).rcvdFastPropose with
          | none =>
            rw [hcur] at h; cases h
            obtain ⟨j, hjk, hsent⟩ := E.auth_view0 k env hev (hsrc ▸ hl)
            rcases fast_sentView0_cases hsent with
              ⟨q, hj, hq, hval⟩ | ⟨_, _, _, _, hval⟩ | ⟨_, _, _, _, hval⟩
            · rw [hsrc] at hq; subst hq; rw [hbody] at hval
              exact ⟨j, Nat.lt_succ_of_lt hjk, hj, (View0Msg.fastPropose.inj hval).symm⟩
            · rw [hbody] at hval; cases hval
            · rw [hbody] at hval; cases hval
          | some _ =>
            rw [hcur] at h; obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩
        · obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩
      | vote0 _ =>
        rw [hbody, FastProcState.receiveView0_vote0] at h
        cases hcur : (E.states k p).rcvdVote0 env.src <;> rw [hcur] at h <;>
          (obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩)
      | commit _ =>
        rw [hbody, FastProcState.receiveView0_commit] at h
        cases hcur : (E.states k p).rcvdCommit env.src <;> rw [hcur] at h <;>
          (obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩)

/-- Authenticated channel soundness for `rcvdVote0`. -/
theorem fast_rcvdVote0_auth (E : FastExecution valid initLeader leader f F initVal)
    {p s : P} (hp : p ∉ F) (hsF : s ∉ F) {k : ℕ} {x : V}
    (h : (E.states k p).rcvdVote0 s = some x) :
    ∃ j < k, E.events j = .vote0 s x := by
  induction k with
  | zero => rw [E.init_eq p hp] at h; cases h
  | succ k ih =>
    rcases fast_view0_buf_step_cases E k p with ⟨_, hv0, _⟩ | ⟨env, hev, _, hs⟩
    · rw [hv0] at h; obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩
    · rw [hs] at h
      cases hbody : env.body with
      | fastPropose _ =>
        rw [hbody, FastProcState.receiveView0_fastPropose] at h
        split_ifs at h <;>
          (try cases hcur : (E.states k p).rcvdFastPropose <;> rw [hcur] at h) <;>
          (obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩)
      | vote0 y =>
        rw [hbody, FastProcState.receiveView0_vote0] at h
        cases hcur : (E.states k p).rcvdVote0 env.src with
        | none =>
          rw [hcur] at h
          by_cases hsrc : s = env.src
          · subst hsrc; simp only [Function.update_self, Option.some.injEq] at h; subst h
            obtain ⟨j, hjk, hsent⟩ := E.auth_view0 k env hev hsF
            rcases fast_sentView0_cases hsent with
              ⟨_, _, _, hval⟩ | ⟨q, z, hj, hq, hval⟩ | ⟨_, _, _, _, hval⟩
            · rw [hbody] at hval; cases hval
            · subst hq; rw [hbody] at hval
              have := View0Msg.vote0.inj hval; subst this
              exact ⟨j, Nat.lt_succ_of_lt hjk, hj⟩
            · rw [hbody] at hval; cases hval
          · simp only [Function.update_of_ne hsrc] at h
            obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩
        | some _ =>
          rw [hcur] at h; obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩
      | commit _ =>
        rw [hbody, FastProcState.receiveView0_commit] at h
        cases hcur : (E.states k p).rcvdCommit env.src <;> rw [hcur] at h <;>
          (obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩)

/-- Authenticated channel soundness for `rcvdCommit`. -/
theorem fast_rcvdCommit_auth (E : FastExecution valid initLeader leader f F initVal)
    {p s : P} (hp : p ∉ F) (hsF : s ∉ F) {k : ℕ} {x : V}
    (h : (E.states k p).rcvdCommit s = some x) :
    ∃ j < k, E.events j = .lockCommit s x := by
  induction k with
  | zero => rw [E.init_eq p hp] at h; cases h
  | succ k ih =>
    rcases fast_view0_buf_step_cases E k p with ⟨_, _, hc0⟩ | ⟨env, hev, _, hs⟩
    · rw [hc0] at h; obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩
    · rw [hs] at h
      cases hbody : env.body with
      | fastPropose _ =>
        rw [hbody, FastProcState.receiveView0_fastPropose] at h
        split_ifs at h <;>
          (try cases hcur : (E.states k p).rcvdFastPropose <;> rw [hcur] at h) <;>
          (obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩)
      | vote0 _ =>
        rw [hbody, FastProcState.receiveView0_vote0] at h
        cases hcur : (E.states k p).rcvdVote0 env.src <;> rw [hcur] at h <;>
          (obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩)
      | commit y =>
        rw [hbody, FastProcState.receiveView0_commit] at h
        cases hcur : (E.states k p).rcvdCommit env.src with
        | none =>
          rw [hcur] at h
          by_cases hsrc : s = env.src
          · subst hsrc; simp only [Function.update_self, Option.some.injEq] at h; subst h
            obtain ⟨j, hjk, hsent⟩ := E.auth_view0 k env hev hsF
            rcases fast_sentView0_cases hsent with
              ⟨_, _, _, hval⟩ | ⟨_, _, _, _, hval⟩ | ⟨q, z, hj, hq, hval⟩
            · rw [hbody] at hval; cases hval
            · rw [hbody] at hval; cases hval
            · subst hq; rw [hbody] at hval
              have := View0Msg.commit.inj hval; subst this
              exact ⟨j, Nat.lt_succ_of_lt hjk, hj⟩
          · simp only [Function.update_of_ne hsrc] at h
            obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩
        | some _ =>
          rw [hcur] at h; obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩

/-! ### TetraBFT buffer soundness and `unlockVote2` invariants inside `FastExecution` -/

/-- Generic authenticated delivery lemma for any of the 7 TetraBFT receive buffers inside a
`FastExecution`. -/
private theorem fast_rcvd_tetra_auth {α : Type*}
    (E : FastExecution valid initLeader leader f F initVal)
    (getBuf : TetraProcState P V → P → Option α) (getView : α → ℕ)
    (extract : TetraMsg V → Option α)
    (hinit : ∀ x s, getBuf (TetraProcState.init x) s = none)
    (hrec : ∀ (st : TetraProcState P V) src msg t,
      getBuf (st.receiveMsg src msg) t =
        if t = src then (extract msg).elim (getBuf st t) (updateByView getView (getBuf st t))
        else getBuf st t)
    (hother : (∀ st v, getBuf (st.enterView v) = getBuf st) ∧
      (∀ st x, getBuf { st with val := x } = getBuf st) ∧
      (∀ st, getBuf { st with proposed := true } = getBuf st) ∧
      (∀ st x, getBuf (st.castVote1 x) = getBuf st) ∧
      (∀ st x, getBuf (st.castVote2 x) = getBuf st) ∧
      (∀ st x, getBuf (st.castVote3 x) = getBuf st) ∧
      (∀ st x, getBuf (st.castVote4 x) = getBuf st) ∧
      (∀ st, getBuf { st with decidedInView := true } = getBuf st))
    {p s : P} (hp : p ∉ F) (hsF : s ∉ F) {k : ℕ} {a : α}
    (h : getBuf (E.states k p).tetra s = some a) :
    ∃ j < k, ∃ msg, extract msg = some a ∧
      FastSentTetraAt leader (E.states j) (E.events j) ⟨s, p, msg⟩ := by
  induction k with
  | zero => rw [E.init_eq p hp] at h; simp [hinit] at h
  | succ k ih =>
    have hstep_eq : getBuf (E.states (k + 1) p).tetra = getBuf (E.states k p).tetra →
        ∃ j < k + 1, ∃ msg, extract msg = some a ∧
          FastSentTetraAt leader (E.states j) (E.events j) ⟨s, p, msg⟩ := fun heq ↦ by
      rw [heq] at h; obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩
    rcases fast_local_step_cases E k p with hs | ⟨_, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ |
      ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, _, _, _, hs⟩ |
      ⟨env, hev, hdest, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ |
      ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ <;>
      try (apply hstep_eq; simp [hs,
        hother.1, hother.2.1, hother.2.2.1, hother.2.2.2.1, hother.2.2.2.2.1,
        hother.2.2.2.2.2.1, hother.2.2.2.2.2.2.1, hother.2.2.2.2.2.2.2]; done)
    · apply hstep_eq; rw [hs]; exact hother.2.1 _ _
    · rw [hs, FastProcState.receiveTetra_tetra, hrec] at h
      split_ifs at h with hsrc
      · subst hsrc; subst hdest
        cases hext : extract env.body with
        | none =>
          rw [hext] at h; simp only [Option.elim_none] at h
          obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩
        | some b =>
          rw [hext] at h; simp only [Option.elim_some] at h
          cases hcur : getBuf (E.states k env.dest).tetra env.src with
          | none =>
            rw [hcur, updateByView_none] at h; cases h
            obtain ⟨j, hjk, hsent⟩ := E.auth_tetra k env hev hsF
            exact ⟨j, Nat.lt_succ_of_lt hjk, env.body, hext, hsent⟩
          | some old =>
            rw [hcur, updateByView_some] at h
            split_ifs at h
            · cases h
              obtain ⟨j, hjk, hsent⟩ := E.auth_tetra k env hev hsF
              exact ⟨j, Nat.lt_succ_of_lt hjk, env.body, hext, hsent⟩
            · cases h
              obtain ⟨j, hj, r⟩ := ih hcur; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩
      · obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩

omit [Fintype P] [DecidableEq P] [DecidableEq V] in
private theorem fast_sentTetra_cases {procs : P → FastProcState P V} {ev : FastEvent P V}
    {env : Envelope P (TetraMsg V)} (h : FastSentTetraAt leader procs ev env) :
    (∃ q v, ev = .tetra (.newView q v) ∧
      (env = ⟨q, leader v, .suggest
          ⟨v, (procs q).tetra.v2, (procs q).tetra.prevV2, (procs q).tetra.v3⟩⟩ ∨
       (env.src = q ∧ env.body = .proof
          ⟨v, (procs q).tetra.v1, (procs q).tetra.prevV1, (procs q).tetra.v4⟩))) ∨
    (∃ q x, ev = .tetra (.propose q x) ∧
      env.src = q ∧ env.body = .propose ⟨(procs q).tetra.view, x⟩) ∨
    (∃ q x, ev = .tetra (.vote1 q x) ∧
      env.src = q ∧ env.body = .vote1 ⟨(procs q).tetra.view, x⟩) ∨
    (∃ q x, ev = .tetra (.vote2 q x) ∧
      env.src = q ∧ env.body = .vote2 ⟨(procs q).tetra.view, x⟩) ∨
    (∃ q x, ev = .tetra (.vote3 q x) ∧
      env.src = q ∧ env.body = .vote3 ⟨(procs q).tetra.view, x⟩) ∨
    (∃ q x, ev = .tetra (.vote4 q x) ∧
      env.src = q ∧ env.body = .vote4 ⟨(procs q).tetra.view, x⟩) := by
  cases ev with
  | tetra tev =>
    rw [FastSentTetraAt_tetra] at h
    cases tev with
    | newView q v => exact Or.inl ⟨q, v, rfl, (TetraSentAt_newView ..).mp h⟩
    | propose q x =>
      have h' := (TetraSentAt_propose ..).mp h
      exact Or.inr (Or.inl ⟨q, x, rfl, h'.1, h'.2⟩)
    | vote1 q x =>
      have h' := (TetraSentAt_vote1 ..).mp h
      exact Or.inr (Or.inr (Or.inl ⟨q, x, rfl, h'.1, h'.2⟩))
    | vote2 q x =>
      have h' := (TetraSentAt_vote2 ..).mp h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q, x, rfl, h'.1, h'.2⟩)))
    | vote3 q x =>
      have h' := (TetraSentAt_vote3 ..).mp h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, x, rfl, h'.1, h'.2⟩))))
    | vote4 q x =>
      have h' := (TetraSentAt_vote4 ..).mp h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, x, rfl, h'.1, h'.2⟩))))
    | deliver _ => simp at h
    | decide _ _ => simp at h
    | stutter => simp at h
  | sendFastPropose _ => simp at h
  | deliverView0 _ => simp at h
  | vote0 _ _ => simp at h
  | lockCommit _ _ => simp at h
  | decideView0 _ _ => simp at h
  | timeout _ => simp at h
  | unlock _ => simp at h

private inductive FastVoteTag | propose | vote1 | vote2 | vote3 | vote4

private def FastVoteTag.get : FastVoteTag → TetraProcState P V → P → Option (VoteEntry V)
  | .propose => (·.rcvdPropose)
  | .vote1 => (·.rcvdVote1)
  | .vote2 => (·.rcvdVote2)
  | .vote3 => (·.rcvdVote3)
  | .vote4 => (·.rcvdVote4)

private def FastVoteTag.ext : FastVoteTag → TetraMsg V → Option (VoteEntry V)
  | .propose => fun | .propose x => some x | _ => none
  | .vote1 => fun | .vote1 x => some x | _ => none
  | .vote2 => fun | .vote2 x => some x | _ => none
  | .vote3 => fun | .vote3 x => some x | _ => none
  | .vote4 => fun | .vote4 x => some x | _ => none

private def FastVoteTag.mkEv : FastVoteTag → P → V → TetraEvent P V
  | .propose => TetraEvent.propose
  | .vote1 => TetraEvent.vote1
  | .vote2 => TetraEvent.vote2
  | .vote3 => TetraEvent.vote3
  | .vote4 => TetraEvent.vote4

private theorem fast_rcvdVoteTag_auth (E : FastExecution valid initLeader leader f F initVal)
    (tag : FastVoteTag) {p s : P} (hp : p ∉ F) (hsF : s ∉ F) {k : ℕ} {e : VoteEntry V}
    (h : tag.get (E.states k p).tetra s = some e) :
    ∃ j < k, E.events j = .tetra (tag.mkEv s e.val) ∧ (E.states j s).tetra.view = e.view := by
  obtain ⟨j, hjk, msg, hext, hsent⟩ := fast_rcvd_tetra_auth E tag.get VoteEntry.view tag.ext
    (fun _ _ ↦ by cases tag <;> rfl)
    (fun st src msg t ↦ by
      cases tag <;> cases msg <;> by_cases ht : t = src <;>
        simp [FastVoteTag.get, FastVoteTag.ext, ht])
    ⟨fun _ _ ↦ by cases tag <;> rfl, fun _ _ ↦ by cases tag <;> rfl,
      fun _ ↦ by cases tag <;> rfl, fun _ _ ↦ by cases tag <;> rfl,
      fun _ _ ↦ by cases tag <;> rfl, fun _ _ ↦ by cases tag <;> rfl,
      fun _ _ ↦ by cases tag <;> rfl, fun _ ↦ by cases tag <;> rfl⟩ hp hsF h
  rcases fast_sentTetra_cases hsent with
    ⟨_, _, _, heq | ⟨_, hb⟩⟩ | ⟨q, x, hj, hsrc, hb⟩ | ⟨q, x, hj, hsrc, hb⟩ |
    ⟨q, x, hj, hsrc, hb⟩ | ⟨q, x, hj, hsrc, hb⟩ | ⟨q, x, hj, hsrc, hb⟩
  · cases heq; cases tag <;> cases hext
  · dsimp only at hb; rw [hb] at hext; cases tag <;> cases hext
  all_goals
    dsimp only at hb; rw [hb] at hext
    cases tag <;>
      simp only [FastVoteTag.ext, reduceCtorEq, Option.some.injEq] at hext;
    subst hext; dsimp only at hsrc; subst hsrc; exact ⟨j, hjk, hj, rfl⟩

/-- Authenticated soundness for `rcvdVote1` in `FastExecution`. -/
theorem fast_rcvdVote1_auth (E : FastExecution valid initLeader leader f F initVal)
    {p s : P} (hp : p ∉ F) (hsF : s ∉ F) {k : ℕ} {e : VoteEntry V}
    (h : (E.states k p).tetra.rcvdVote1 s = some e) :
    ∃ j < k, E.events j = .tetra (.vote1 s e.val) ∧ (E.states j s).tetra.view = e.view :=
  fast_rcvdVoteTag_auth E .vote1 hp hsF h

/-- Authenticated soundness for `rcvdVote2` in `FastExecution`. -/
theorem fast_rcvdVote2_auth (E : FastExecution valid initLeader leader f F initVal)
    {p s : P} (hp : p ∉ F) (hsF : s ∉ F) {k : ℕ} {e : VoteEntry V}
    (h : (E.states k p).tetra.rcvdVote2 s = some e) :
    ∃ j < k, E.events j = .tetra (.vote2 s e.val) ∧ (E.states j s).tetra.view = e.view :=
  fast_rcvdVoteTag_auth E .vote2 hp hsF h

/-- Authenticated soundness for `rcvdVote3` in `FastExecution`. -/
theorem fast_rcvdVote3_auth (E : FastExecution valid initLeader leader f F initVal)
    {p s : P} (hp : p ∉ F) (hsF : s ∉ F) {k : ℕ} {e : VoteEntry V}
    (h : (E.states k p).tetra.rcvdVote3 s = some e) :
    ∃ j < k, E.events j = .tetra (.vote3 s e.val) ∧ (E.states j s).tetra.view = e.view :=
  fast_rcvdVoteTag_auth E .vote3 hp hsF h

/-- Authenticated soundness for `rcvdVote4` in `FastExecution`. -/
theorem fast_rcvdVote4_auth (E : FastExecution valid initLeader leader f F initVal)
    {p s : P} (hp : p ∉ F) (hsF : s ∉ F) {k : ℕ} {e : VoteEntry V}
    (h : (E.states k p).tetra.rcvdVote4 s = some e) :
    ∃ j < k, E.events j = .tetra (.vote4 s e.val) ∧ (E.states j s).tetra.view = e.view :=
  fast_rcvdVoteTag_auth E .vote4 hp hsF h

/-- Authenticated soundness for `rcvdPropose` in `FastExecution`. -/
theorem fast_rcvdPropose_auth (E : FastExecution valid initLeader leader f F initVal)
    {p s : P} (hp : p ∉ F) (hsF : s ∉ F) {k : ℕ} {e : VoteEntry V}
    (h : (E.states k p).tetra.rcvdPropose s = some e) :
    ∃ j < k, E.events j = .tetra (.propose s e.val) ∧ (E.states j s).tetra.view = e.view :=
  fast_rcvdVoteTag_auth E .propose hp hsF h

/-- Authenticated soundness for `rcvdSuggest` in `FastExecution`. -/
theorem fast_rcvdSuggest_auth (E : FastExecution valid initLeader leader f F initVal)
    {p s : P} (hp : p ∉ F) (hsF : s ∉ F) {k : ℕ} {m : SuggestPayload V}
    (h : (E.states k p).tetra.rcvdSuggest s = some m) :
    ∃ j < k, E.events j = .tetra (.newView s m.view) ∧ p = leader m.view ∧
      m = ⟨m.view, (E.states j s).tetra.v2, (E.states j s).tetra.prevV2,
        (E.states j s).tetra.v3⟩ := by
  let ext : TetraMsg V → Option (SuggestPayload V) := fun | .suggest x => some x | _ => none
  obtain ⟨j, hjk, msg, hext, hsent⟩ :=
    fast_rcvd_tetra_auth E (·.rcvdSuggest) SuggestPayload.view ext (fun _ _ ↦ rfl)
      (fun st src msg t ↦ by cases msg <;> by_cases ht : t = src <;> simp [ext, ht])
      ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
        fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ hp hsF h
  rcases fast_sentTetra_cases hsent with
    ⟨q, v, hj, heq | ⟨_, hb⟩⟩ | ⟨_, _, _, _, hb⟩ | ⟨_, _, _, _, hb⟩ |
    ⟨_, _, _, _, hb⟩ | ⟨_, _, _, _, hb⟩ | ⟨_, _, _, _, hb⟩
  · cases heq; simp only [ext] at hext; cases hext; exact ⟨j, hjk, hj, rfl, rfl⟩
  all_goals (dsimp only at hb; rw [hb] at hext; cases hext)

/-- Authenticated soundness for `rcvdProof` in `FastExecution`. -/
theorem fast_rcvdProof_auth (E : FastExecution valid initLeader leader f F initVal)
    {p s : P} (hp : p ∉ F) (hsF : s ∉ F) {k : ℕ} {m : ProofPayload V}
    (h : (E.states k p).tetra.rcvdProof s = some m) :
    ∃ j < k, E.events j = .tetra (.newView s m.view) ∧
      m = ⟨m.view, (E.states j s).tetra.v1, (E.states j s).tetra.prevV1,
        (E.states j s).tetra.v4⟩ := by
  let ext : TetraMsg V → Option (ProofPayload V) := fun | .proof x => some x | _ => none
  obtain ⟨j, hjk, msg, hext, hsent⟩ :=
    fast_rcvd_tetra_auth E (·.rcvdProof) ProofPayload.view ext (fun _ _ ↦ rfl)
      (fun st src msg t ↦ by cases msg <;> by_cases ht : t = src <;> simp [ext, ht])
      ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
        fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ hp hsF h
  rcases fast_sentTetra_cases hsent with
    ⟨q, v, hj, heq | ⟨hsrc, hb⟩⟩ | ⟨_, _, _, _, hb⟩ | ⟨_, _, _, _, hb⟩ |
    ⟨_, _, _, _, hb⟩ | ⟨_, _, _, _, hb⟩ | ⟨_, _, _, _, hb⟩
  · cases heq; cases hext
  · dsimp only at hsrc hb; subst hsrc; rw [hb] at hext; cases hext; exact ⟨j, hjk, hj, rfl⟩
  all_goals (dsimp only at hb; rw [hb] at hext; cases hext)

/-- History soundness of `tetra.v2` and `tetra.prevV2` at any correct process in `FastExecution`. -/
theorem fast_v2_history (E : FastExecution valid initLeader leader f F initVal)
    {p : P} (hp : p ∉ F) :
    ∀ k,
      (∀ e, (E.states k p).tetra.v2 = some e →
        ∃ j < k, E.events j = .tetra (.vote2 p e.val) ∧ (E.states j p).tetra.view = e.view) ∧
      (∀ e', (E.states k p).tetra.prevV2 = some e' →
        ∃ j < k, E.events j = .tetra (.vote2 p e'.val) ∧ (E.states j p).tetra.view = e'.view) := by
  intro k
  induction k with
  | zero =>
    rw [E.init_eq p hp]
    exact ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hpres : (E.states (k + 1) p).tetra.v2 = (E.states k p).tetra.v2 →
        (E.states (k + 1) p).tetra.prevV2 = (E.states k p).tetra.prevV2 →
        (∀ e, (E.states (k + 1) p).tetra.v2 = some e →
          ∃ j < k + 1, E.events j = .tetra (.vote2 p e.val) ∧ (E.states j p).tetra.view = e.view) ∧
        (∀ e', (E.states (k + 1) p).tetra.prevV2 = some e' →
          ∃ j < k + 1, E.events j = .tetra (.vote2 p e'.val) ∧
            (E.states j p).tetra.view = e'.view) :=
      fun hv hpv ↦
        ⟨fun e he ↦ by
          obtain ⟨j, hj, r⟩ := ih1 e (hv ▸ he); exact ⟨j, Nat.lt_succ_of_lt hj, r⟩,
        fun e' he' ↦ by
          obtain ⟨j, hj, r⟩ := ih2 e' (hpv ▸ he'); exact ⟨j, Nat.lt_succ_of_lt hj, r⟩⟩
    rcases fast_local_step_cases E k p with hs | ⟨_, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ |
      ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, _, _, _, hs⟩ |
      ⟨_, _, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨x, hev, _, _, hs⟩ |
      ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ | ⟨_, _, _, _, hs⟩ <;>
      try (apply hpres <;> (simp [hs]; done))
    rw [hs]; dsimp only
    simp only [TetraProcState.castVote2_v2, TetraProcState.castVote2_prevV2]
    refine ⟨fun e he ↦ ?_, fun e' he' ↦ ?_⟩
    · cases he; exact ⟨k, Nat.lt_succ_self k, hev, rfl⟩
    · cases hcur : (E.states k p).tetra.v2 with
      | none =>
        rw [hcur, updatePrevVote_none] at he'
        obtain ⟨j, hj, r⟩ := ih2 e' he'; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩
      | some old =>
        rw [hcur, updatePrevVote_some] at he'
        split_ifs at he'
        · obtain ⟨j, hj, r⟩ := ih1 old hcur
          cases he'; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩
        · obtain ⟨j, hj, r⟩ := ih2 e' he'; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩

/-- Every `TwoLatestVote2` slot in `unlockVote2` at a correct process `p ∉ F` stays `WellFormed`
at all steps (§4.1). -/
theorem fast_unlockVote2_wellFormed (E : FastExecution valid initLeader leader f F initVal)
    {p : P} (hp : p ∉ F) (s : P) (k : ℕ) :
    ((E.states k p).unlockVote2 s).WellFormed := by
  induction k with
  | zero => rw [E.init_eq p hp]; exact TwoLatestVote2.wellFormed_empty V
  | succ k ih =>
    rcases fast_unlockVote2_step_cases E k p with heq | ⟨env, _, _, hs⟩
    · rw [heq]; exact ih
    · rw [hs]; cases env.body with
      | vote2 entry =>
        rw [FastProcState.receiveTetra_unlockVote2_vote2]
        by_cases hsrc : s = env.src
        · subst hsrc; simp only [Function.update_self]; exact TwoLatestVote2.wellFormed_insert ih _
        · simp only [Function.update_of_ne hsrc]; exact ih
      | suggest pl =>
        rw [FastProcState.receiveTetra_unlockVote2_suggest]
        by_cases hsrc : s = env.src
        · subst hsrc; simp only [Function.update_self]
          exact TwoLatestVote2.wellFormed_insertOpt (TwoLatestVote2.wellFormed_insertOpt ih _) _
        · simp only [Function.update_of_ne hsrc]; exact ih
      | _ => simp [ih]

/-- Bounded-memory monotonicity (§4.1): once a correct process `p ∉ F` records a `VOTE2` from `s`
for some value `≠ l` in `unlockVote2`, it never forgets it at any later step. -/
theorem fast_unlockVote2_hasValNe_mono (E : FastExecution valid initLeader leader f F initVal)
    {p : P} (hp : p ∉ F) {s : P} {l : V} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : ((E.states k₁ p).unlockVote2 s).HasValNe l) :
    ((E.states k₂ p).unlockVote2 s).HasValNe l := by
  refine mono_of_step (fun k ↦ ((E.states k p).unlockVote2 s).HasValNe l) (fun k hk ↦ ?_) hle h
  have hwf := fast_unlockVote2_wellFormed E hp s k
  rcases fast_unlockVote2_step_cases E k p with heq | ⟨env, _, _, hs⟩
  · rw [heq]; exact hk
  · rw [hs]; cases env.body with
    | vote2 entry =>
      rw [FastProcState.receiveTetra_unlockVote2_vote2]
      by_cases hsrc : s = env.src
      · subst hsrc; simp only [Function.update_self]
        exact TwoLatestVote2.hasValNe_insert_of_hasValNe hwf hk entry
      · simp only [Function.update_of_ne hsrc]; exact hk
    | suggest pl =>
      rw [FastProcState.receiveTetra_unlockVote2_suggest]
      by_cases hsrc : s = env.src
      · subst hsrc; simp only [Function.update_self]
        exact TwoLatestVote2.hasValNe_insertOpt_of_hasValNe
          (TwoLatestVote2.wellFormed_insertOpt hwf pl.v2)
          (TwoLatestVote2.hasValNe_insertOpt_of_hasValNe hwf hk pl.v2) pl.prevV2
      · simp only [Function.update_of_ne hsrc]; exact hk
    | _ => simp [hk]

/-- Authenticated soundness of `unlockVote2`: any `VoteEntry` stored in
`(E.states k p).unlockVote2 s` for correct `p, s ∉ F` corresponds to a `VOTE2` actually broadcast
by `s` at some earlier step `j < k`. -/
theorem fast_unlockVote2_mem_auth (E : FastExecution valid initLeader leader f F initVal)
    {p s : P} (hp : p ∉ F) (hsF : s ∉ F) {k : ℕ} {e : VoteEntry V}
    (h : ((E.states k p).unlockVote2 s).Mem e) :
    ∃ j < k, E.events j = .tetra (.vote2 s e.val) ∧ (E.states j s).tetra.view = e.view := by
  induction k with
  | zero =>
    rw [E.init_eq p hp] at h
    rcases h with h | h <;> cases h
  | succ k ih =>
    rcases fast_unlockVote2_step_cases E k p with heq | ⟨env, hev, _, hs⟩
    · rw [heq] at h; obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩
    · rw [hs] at h
      cases hbody : env.body with
      | vote2 entry =>
        rw [hbody, FastProcState.receiveTetra_unlockVote2_vote2] at h
        by_cases hsrc : s = env.src
        · subst hsrc; simp only [Function.update_self] at h
          rcases TwoLatestVote2.mem_insert_subset h with rfl | hmem
          · obtain ⟨j, hjk, hsent⟩ := E.auth_tetra k env hev hsF
            rcases fast_sentTetra_cases hsent with
              ⟨_, _, _, heq | ⟨_, hb⟩⟩ | ⟨_, _, _, _, hb⟩ | ⟨_, _, _, _, hb⟩ |
              ⟨q, x, hj, hsrc', hb⟩ | ⟨_, _, _, _, hb⟩ | ⟨_, _, _, _, hb⟩
            · subst heq; cases hbody
            · rw [hbody] at hb; cases hb
            · rw [hbody] at hb; cases hb
            · rw [hbody] at hb; cases hb
            · rw [hbody] at hb; have := TetraMsg.vote2.inj hb; cases this
              exact ⟨j, Nat.lt_succ_of_lt hjk, hsrc' ▸ hj, hsrc' ▸ rfl⟩
            · rw [hbody] at hb; cases hb
            · rw [hbody] at hb; cases hb
          · obtain ⟨j, hj, r⟩ := ih hmem; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩
        · simp only [Function.update_of_ne hsrc] at h
          obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩
      | suggest pl =>
        rw [hbody, FastProcState.receiveTetra_unlockVote2_suggest] at h
        by_cases hsrc : s = env.src
        · subst hsrc; simp only [Function.update_self] at h
          have hmem1 : pl.prevV2 = some e ∨
              (((E.states k p).unlockVote2 env.src).insertOpt pl.v2).Mem e := by
            cases hprev : pl.prevV2 with
            | none => rw [hprev] at h; exact Or.inr h
            | some ep =>
              rw [hprev] at h
              rcases TwoLatestVote2.mem_insert_subset h with rfl | hmem
              · exact Or.inl rfl
              · exact Or.inr hmem
          rcases hmem1 with hprev | hmem2
          · obtain ⟨jn, hjnk, hsent⟩ := E.auth_tetra k env hev hsF
            rcases fast_sentTetra_cases hsent with
              ⟨q, v, hjn, heq | ⟨_, hb⟩⟩ | ⟨_, _, _, _, hb⟩ | ⟨_, _, _, _, hb⟩ |
              ⟨_, _, _, _, hb⟩ | ⟨_, _, _, _, hb⟩ | ⟨_, _, _, _, hb⟩
            · subst heq; have hpl := TetraMsg.suggest.inj hbody; subst hpl
              obtain ⟨j, hjjn, r⟩ := (fast_v2_history E hsF jn).2 e hprev
              exact ⟨j, lt_trans hjjn (Nat.lt_succ_of_lt hjnk), r⟩
            all_goals (rw [hbody] at hb; cases hb)
          · have hmem3 : pl.v2 = some e ∨ ((E.states k p).unlockVote2 env.src).Mem e := by
              cases hv2 : pl.v2 with
              | none => rw [hv2] at hmem2; exact Or.inr hmem2
              | some ev2 =>
                rw [hv2] at hmem2
                rcases TwoLatestVote2.mem_insert_subset hmem2 with rfl | hmem
                · exact Or.inl rfl
                · exact Or.inr hmem
            rcases hmem3 with hv2 | hmem0
            · obtain ⟨jn, hjnk, hsent⟩ := E.auth_tetra k env hev hsF
              rcases fast_sentTetra_cases hsent with
                ⟨q, v, hjn, heq | ⟨_, hb⟩⟩ | ⟨_, _, _, _, hb⟩ | ⟨_, _, _, _, hb⟩ |
                ⟨_, _, _, _, hb⟩ | ⟨_, _, _, _, hb⟩ | ⟨_, _, _, _, hb⟩
              · subst heq; have hpl := TetraMsg.suggest.inj hbody; subst hpl
                obtain ⟨j, hjjn, r⟩ := (fast_v2_history E hsF jn).1 e hv2
                exact ⟨j, lt_trans hjjn (Nat.lt_succ_of_lt hjnk), r⟩
              all_goals (rw [hbody] at hb; cases hb)
            · obtain ⟨j, hj, r⟩ := ih hmem0; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩
        · simp only [Function.update_of_ne hsrc] at h
          obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩
      | _ =>
        rw [hbody] at h
        simp only [FastProcState.receiveTetra_unlockVote2_proof,
          FastProcState.receiveTetra_unlockVote2_propose,
          FastProcState.receiveTetra_unlockVote2_vote1,
          FastProcState.receiveTetra_unlockVote2_vote3,
          FastProcState.receiveTetra_unlockVote2_vote4] at h
        obtain ⟨j, hj, r⟩ := ih h; exact ⟨j, Nat.lt_succ_of_lt hj, r⟩

/-- Vote-chain quorum extraction in `FastExecution`: a `VOTE2` requires a quorum of `VOTE1`s. -/
theorem fast_vote2_implies_quorum_vote1 (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k : ℕ} {x : V} (hev : E.events k = .tetra (.vote2 p x)) :
    ∃ Q : Finset P, quorumSize P f ≤ Q.card ∧
      ∀ s ∈ Q, s ∉ F → ∃ j < k, E.events j = .tetra (.vote1 s x) ∧
        (E.states j s).tetra.view = (E.states k p).tetra.view := by
  have hs := E.step_valid k; rw [hev] at hs
  rcases hs with ⟨hpF, _, ⟨_, _, Q, hQ, hQv⟩, _⟩
  refine ⟨Q, hQ, fun s hsQ hsF ↦ ?_⟩
  obtain ⟨j, hjk, hj, hjv⟩ := fast_rcvdVote1_auth E hpF hsF (hQv s hsQ)
  exact ⟨j, hjk, hj, hjv⟩

/-- Vote-chain quorum extraction in `FastExecution`: a `VOTE3` requires a quorum of `VOTE2`s. -/
theorem fast_vote3_implies_quorum_vote2 (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k : ℕ} {x : V} (hev : E.events k = .tetra (.vote3 p x)) :
    ∃ Q : Finset P, quorumSize P f ≤ Q.card ∧
      ∀ s ∈ Q, s ∉ F → ∃ j < k, E.events j = .tetra (.vote2 s x) ∧
        (E.states j s).tetra.view = (E.states k p).tetra.view := by
  have hs := E.step_valid k; rw [hev] at hs
  rcases hs with ⟨hpF, _, ⟨_, _, Q, hQ, hQv⟩, _⟩
  refine ⟨Q, hQ, fun s hsQ hsF ↦ ?_⟩
  obtain ⟨j, hjk, hj, hjv⟩ := fast_rcvdVote2_auth E hpF hsF (hQv s hsQ)
  exact ⟨j, hjk, hj, hjv⟩

/-- Vote-chain quorum extraction in `FastExecution`: a `VOTE4` requires a quorum of `VOTE3`s. -/
theorem fast_vote4_implies_quorum_vote3 (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k : ℕ} {x : V} (hev : E.events k = .tetra (.vote4 p x)) :
    ∃ Q : Finset P, quorumSize P f ≤ Q.card ∧
      ∀ s ∈ Q, s ∉ F → ∃ j < k, E.events j = .tetra (.vote3 s x) ∧
        (E.states j s).tetra.view = (E.states k p).tetra.view := by
  have hs := E.step_valid k; rw [hev] at hs
  rcases hs with ⟨hpF, _, ⟨_, _, Q, hQ, hQv⟩, _⟩
  refine ⟨Q, hQ, fun s hsQ hsF ↦ ?_⟩
  obtain ⟨j, hjk, hj, hjv⟩ := fast_rcvdVote3_auth E hpF hsF (hQv s hsQ)
  exact ⟨j, hjk, hj, hjv⟩

/-- Vote-chain quorum extraction in `FastExecution`: a higher-view `decide` requires a quorum of
`VOTE4`s. -/
theorem fast_decide_implies_quorum_vote4 (E : FastExecution valid initLeader leader f F initVal)
    {p : P} {k : ℕ} {x : V} (hev : E.events k = .tetra (.decide p x)) :
    ∃ Q : Finset P, quorumSize P f ≤ Q.card ∧
      ∀ s ∈ Q, s ∉ F → ∃ j < k, E.events j = .tetra (.vote4 s x) ∧
        (E.states j s).tetra.view = (E.states k p).tetra.view := by
  have hs := E.step_valid k; rw [hev] at hs
  rcases hs with ⟨hpF, _, ⟨_, _, Q, hQ, hQv⟩, _⟩
  refine ⟨Q, hQ, fun s hsQ hsF ↦ ?_⟩
  obtain ⟨j, hjk, hj, hjv⟩ := fast_rcvdVote4_auth E hpF hsF (hQv s hsQ)
  exact ⟨j, hjk, hj, hjv⟩

/-- Any higher-view `decide` in `FastExecution` requires a quorum `Q₁` of `VOTE1`s for the decided
value (chain `decide → VOTE4 → VOTE3 → VOTE2 → VOTE1`). -/
theorem fast_decide_higher_implies_quorum_vote1
    (E : FastExecution valid initLeader leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {p : P} {v : ℕ} {x : V} (hdec : E.DecidedHigherView p v x) :
    ∃ Q₁ : Finset P, quorumSize P f ≤ Q₁.card ∧
      ∀ s ∈ Q₁, s ∉ F → ∃ j, E.events j = .tetra (.vote1 s x) ∧
        (E.states j s).tetra.view = v := by
  obtain ⟨kd, hkd, hkv⟩ := hdec
  have hqb : blockingSize P f ≤ quorumSize P f := by rw [blockingSize_eq, quorumSize_eq]; omega
  obtain ⟨Q₄, hQ₄, hQ₄v⟩ := fast_decide_implies_quorum_vote4 E hkd
  obtain ⟨s₄, hs₄Q, hs₄F⟩ := blocking_has_correct hres hF (le_trans hqb hQ₄)
  obtain ⟨k₄, _, hk₄, hk₄v⟩ := hQ₄v s₄ hs₄Q hs₄F
  obtain ⟨Q₃, hQ₃, hQ₃v⟩ := fast_vote4_implies_quorum_vote3 E hk₄
  obtain ⟨s₃, hs₃Q, hs₃F⟩ := blocking_has_correct hres hF (le_trans hqb hQ₃)
  obtain ⟨k₃, _, hk₃, hk₃v⟩ := hQ₃v s₃ hs₃Q hs₃F
  obtain ⟨Q₂, hQ₂, hQ₂v⟩ := fast_vote3_implies_quorum_vote2 E hk₃
  obtain ⟨s₂, hs₂Q, hs₂F⟩ := blocking_has_correct hres hF (le_trans hqb hQ₂)
  obtain ⟨k₂, _, hk₂, hk₂v⟩ := hQ₂v s₂ hs₂Q hs₂F
  obtain ⟨Q₁, hQ₁, hQ₁v⟩ := fast_vote2_implies_quorum_vote1 E hk₂
  refine ⟨Q₁, hQ₁, fun s hsQ hsF ↦ ?_⟩
  obtain ⟨k₁, _, hk₁, hk₁v⟩ := hQ₁v s hsQ hsF
  exact ⟨k₁, hk₁, by omega⟩

/-! ### Validity and Lemmas 1–4 (`arXiv:2606.03754`, §5) -/

/-- Any value locked by a correct process is valid. -/
theorem fast_locked_valid (E : FastExecution valid initLeader leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {p : P} {x : V} (hlock : E.Locked p x) : valid x := by
  obtain ⟨k, hk⟩ := hlock
  have hs := E.step_valid k; rw [hk] at hs
  rcases hs with ⟨hpF, ⟨_, _, Q, hQ, hQv⟩, _⟩
  have hqb : blockingSize P f ≤ quorumSize P f := by rw [blockingSize_eq, quorumSize_eq]; omega
  obtain ⟨s, hsQ, hsF⟩ := blocking_has_correct hres hF (le_trans hqb hQ)
  obtain ⟨j, _, hj⟩ := fast_rcvdVote0_auth E hpF hsF (hQv s hsQ)
  have hsj := E.step_valid j; rw [hj] at hsj
  exact hsj.2.1.2.2.1

/-- `tetra.val` at any correct process is always valid whenever initial inputs are valid. -/
theorem fast_tetra_val_valid (E : FastExecution valid initLeader leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    (hinitValid : ∀ p ∉ F, valid (initVal p))
    {p : P} (hp : p ∉ F) (k : ℕ) : valid (E.states k p).tetra.val := by
  induction k with
  | zero => rw [E.init_eq p hp]; exact hinitValid p hp
  | succ k ih =>
    rcases fast_tetra_val_step_cases E k p with heq | ⟨x, hev, hval⟩
    · rw [heq]; exact ih
    · rw [hval]; exact fast_locked_valid E hres hF ⟨k, hev⟩

/-- **Validity** of Fast TetraBFT (§2, §5): every value decided by a correct process (either in
view `0` or in any higher view) satisfies `valid`. -/
theorem fast_validity (E : FastExecution valid initLeader leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {p : P} {x : V} (hdec : E.Decided p x) : valid x := by
  have hqb : blockingSize P f ≤ quorumSize P f := by rw [blockingSize_eq, quorumSize_eq]; omega
  rcases hdec with ⟨k, hk⟩ | ⟨v, hdecH⟩
  · have hs := E.step_valid k; rw [hk] at hs
    rcases hs with ⟨hpF, ⟨_, Q, hQ, hQc⟩, _⟩
    obtain ⟨s, hsQ, hsF⟩ := blocking_has_correct hres hF (le_trans hqb hQ)
    obtain ⟨j, _, hj⟩ := fast_rcvdCommit_auth E hpF hsF (hQc s hsQ)
    exact fast_locked_valid E hres hF ⟨j, hj⟩
  · obtain ⟨Q₁, hQ₁, hQ₁v⟩ := fast_decide_higher_implies_quorum_vote1 E hres hF hdecH
    obtain ⟨s, hsQ, hsF⟩ := blocking_has_correct hres hF (le_trans hqb hQ₁)
    obtain ⟨j, hj, _⟩ := hQ₁v s hsQ hsF
    have hsj := E.step_valid j; rw [hj] at hsj
    exact hsj.2.1.2.2.2.2.1

/-- **Lemma 1** (`lem:locks-agree`, `arXiv:2606.03754` §5):
If two correct processes lock values `x` and `x'`, respectively, then `x = x'`. -/
theorem locks_agree (E : FastExecution valid initLeader leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {p₁ p₂ : P} {x x' : V} (h₁ : E.Locked p₁ x) (h₂ : E.Locked p₂ x') :
    x = x' := by
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  have hs₁ := E.step_valid k₁; rw [hk₁] at hs₁
  have hs₂ := E.step_valid k₂; rw [hk₂] at hs₂
  rcases hs₁ with ⟨hp₁F, ⟨_, _, Q₁, hQ₁, hQ₁v⟩, _⟩
  rcases hs₂ with ⟨hp₂F, ⟨_, _, Q₂, hQ₂, hQ₂v⟩, _⟩
  obtain ⟨q, hq, hqF⟩ := quorum_inter_correct hres hF hQ₁ hQ₂
  obtain ⟨hq₁, hq₂⟩ := Finset.mem_inter.mp hq
  obtain ⟨j₁, _, hj₁⟩ := fast_rcvdVote0_auth E hp₁F hqF (hQ₁v q hq₁)
  obtain ⟨j₂, _, hj₂⟩ := fast_rcvdVote0_auth E hp₂F hqF (hQ₂v q hq₂)
  exact (fast_vote0_unique E hj₁ hj₂).2

/-- **Lemma 2** (`lem:view0-agree`, `arXiv:2606.03754` §5):
Any two correct processes that decide in view `0` decide the same value. -/
theorem view0_agree (E : FastExecution valid initLeader leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {p₁ p₂ : P} {x x' : V} (h₁ : E.DecidedView0 p₁ x) (h₂ : E.DecidedView0 p₂ x') :
    x = x' := by
  have hqb : blockingSize P f ≤ quorumSize P f := by rw [blockingSize_eq, quorumSize_eq]; omega
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  have hs₁ := E.step_valid k₁; rw [hk₁] at hs₁
  have hs₂ := E.step_valid k₂; rw [hk₂] at hs₂
  rcases hs₁ with ⟨hp₁F, ⟨_, Q₁, hQ₁, hQ₁c⟩, _⟩
  rcases hs₂ with ⟨hp₂F, ⟨_, Q₂, hQ₂, hQ₂c⟩, _⟩
  obtain ⟨s₁, hs₁Q, hs₁F⟩ := blocking_has_correct hres hF (le_trans hqb hQ₁)
  obtain ⟨s₂, hs₂Q, hs₂F⟩ := blocking_has_correct hres hF (le_trans hqb hQ₂)
  obtain ⟨j₁, _, hj₁⟩ := fast_rcvdCommit_auth E hp₁F hs₁F (hQ₁c s₁ hs₁Q)
  obtain ⟨j₂, _, hj₂⟩ := fast_rcvdCommit_auth E hp₂F hs₂F (hQ₂c s₂ hs₂Q)
  exact locks_agree E hres hF ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩

/-- **Lemma 3** (`lem:no-unlock`, `arXiv:2606.03754` §5):
If `x` is locked by at least `f + 1` correct processes, then no correct process can unlock `x`. -/
theorem no_unlock_of_locked_by_f_add_one (E : FastExecution valid initLeader leader f F initVal)
    (hF : F.card ≤ f) {x : V} {L : Finset P}
    (hL_card : f + 1 ≤ L.card) (hL_corr : ∀ p ∈ L, p ∉ F) (hL_lock : ∀ p ∈ L, E.Locked p x) :
    ∀ p ∉ F, ∀ k, ¬ E.UnlockedAt p x k := by
  classical
  by_contra h
  push Not at h
  have hex : ∃ k, ∃ p, p ∉ F ∧ E.UnlockedAt p x k := by
    obtain ⟨p, hp, k, hu⟩ := h; exact ⟨k, p, hp, hu⟩
  let kmin := Nat.find hex
  obtain ⟨pi, hpiF, hev_u, hlock_pi⟩ := Nat.find_spec hex
  have hmin : ∀ k' < kmin, ∀ p ∉ F, ¬ E.UnlockedAt p x k' := by
    intro k' hk' p hp hu
    exact Nat.find_min hex hk' ⟨p, hp, hu⟩
  have hsu := E.step_valid kmin; rw [hev_u] at hsu
  rcases hsu with ⟨_, ⟨_, l, hlock_l, S, hS_card, hS_v2⟩, _⟩
  rw [hlock_pi, Option.some.injEq] at hlock_l; subst hlock_l
  obtain ⟨s, hsS, hsF⟩ := exists_correct_of_card_ge_f_add_one hF hS_card
  obtain ⟨e, he_mem, he_ne⟩ := hS_v2 s hsS
  obtain ⟨j₂, hj₂_lt, hj₂_ev, _⟩ := fast_unlockVote2_mem_auth E hpiF hsF he_mem
  obtain ⟨Q₁, hQ₁, hQ₁v⟩ := fast_vote2_implies_quorum_vote1 E hj₂_ev
  obtain ⟨q, hq⟩ := quorum_inter_f_add_one hQ₁ hL_card
  obtain ⟨hqQ₁, hqL⟩ := Finset.mem_inter.mp hq
  have hqF := hL_corr q hqL
  obtain ⟨kl, hkl⟩ := hL_lock q hqL
  obtain ⟨j₁, hj₁_lt, hj₁_ev, _⟩ := hQ₁v q hqQ₁ hqF
  have hs₁ := E.step_valid j₁; rw [hj₁_ev] at hs₁
  rcases hs₁ with ⟨_, ⟨hst₁, hlock_chk, _⟩, _⟩
  have hlock_none : (E.states j₁ q).lock = none := by
    cases hl : (E.states j₁ q).lock with
    | none => rfl
    | some y =>
      obtain ⟨jl, _, hjl⟩ := fast_lock_some_implies_lockCommit E hqF hl
      have hyx : y = x := (fast_lockCommit_unique E hjl hkl).2
      have hye : y = e.val := hlock_chk y hl
      exact absurd (hyx.symm.trans hye).symm he_ne
  have hkl_lt : kl < j₁ := by
    have hsl := E.step_valid kl; rw [hkl] at hsl
    have hnot : (E.states kl q).startedTetra = false := hsl.2.1.1
    by_contra hle; push Not at hle
    have := fast_startedTetra_mono E hle hst₁
    rw [hnot] at this; cases this
  obtain ⟨ku, _, hku_lt, hu⟩ :=
    fast_lock_none_after_lockCommit_implies_unlock E hqF hkl hkl_lt hlock_none
  exact hmin ku (lt_trans hku_lt (lt_trans hj₁_lt hj₂_lt)) q hqF hu

/-- **Lemma 4** (`lem:agree-tetra-wrapper`, `arXiv:2606.03754` §5):
If two correct processes decide `x` in view `0` and `x'` in a view `> 0`, then `x = x'`. -/
theorem agree_view0_and_higher_view (E : FastExecution valid initLeader leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {p₁ p₂ : P} {v : ℕ} {x x' : V}
    (h₀ : E.DecidedView0 p₁ x) (h₁ : E.DecidedHigherView p₂ v x') :
    x = x' := by
  obtain ⟨k₀, hk₀⟩ := h₀
  have hs₀ := E.step_valid k₀; rw [hk₀] at hs₀
  rcases hs₀ with ⟨hp₁F, ⟨_, Qc, hQc, hQcv⟩, _⟩
  let L := Qc \ F
  have hL_card : f + 1 ≤ L.card :=
    le_trans (f_add_one_le_blockingSize hres) (quorum_correct_card_ge_blocking hF hQc)
  have hL_corr : ∀ c ∈ L, c ∉ F := fun c hc ↦ (Finset.mem_sdiff.mp hc).2
  have hL_lock : ∀ c ∈ L, E.Locked c x := by
    intro c hc
    obtain ⟨hcQ, hcF⟩ := Finset.mem_sdiff.mp hc
    obtain ⟨j, _, hj⟩ := fast_rcvdCommit_auth E hp₁F hcF (hQcv c hcQ)
    exact ⟨j, hj⟩
  have hno_u := no_unlock_of_locked_by_f_add_one E hF hL_card hL_corr hL_lock
  obtain ⟨Q₁, hQ₁, hQ₁v⟩ := fast_decide_higher_implies_quorum_vote1 E hres hF h₁
  obtain ⟨c, hc⟩ := quorum_inter_f_add_one hQ₁ hL_card
  obtain ⟨hcQ₁, hcL⟩ := Finset.mem_inter.mp hc
  have hcF := hL_corr c hcL
  obtain ⟨kl, hkl⟩ := hL_lock c hcL
  obtain ⟨j₁, hj₁, _⟩ := hQ₁v c hcQ₁ hcF
  have hs₁ := E.step_valid j₁; rw [hj₁] at hs₁
  rcases hs₁ with ⟨_, ⟨hst₁, hlock_chk, _⟩, _⟩
  have hkl_lt : kl < j₁ := by
    have hsl := E.step_valid kl; rw [hkl] at hsl
    have hnot : (E.states kl c).startedTetra = false := hsl.2.1.1
    by_contra hle; push Not at hle
    have := fast_startedTetra_mono E hle hst₁
    rw [hnot] at this; cases this
  have hlocked : (E.states j₁ c).lock = some x :=
    fast_lock_eq_of_never_unlocked E hcF hkl hkl_lt (hno_u c hcF)
  exact hlock_chk x hlocked

end View0Safety

end Papers.arxiv_2606_03754

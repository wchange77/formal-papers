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
# Original TetraBFT Invariants, Validity, and Asynchronous Safety

This module proves the structural state-evolution invariants, receive-buffer authentication and
view monotonicity, local vote-history persistence (`V1/prev_V1`, `V2/prev_V2`, `V3`, `V4`),
Validity, and asynchronous Agreement (Safety) for original TetraBFT (Figures 1–2, `alg:tetra`
and `alg:tetra_aux`, black code) unconditionally under standard Lean axioms.

## Main results

* `tetra_validity`: every value decided by a correct process in TetraBFT is valid.
* `tetra_no_other_vote1_after_decide`: once a correct process decides `x` in view `v`, no correct
  process sends `VOTE1(w, y)` with `y ≠ x` in any strictly higher view `w > v`.
* `tetra_agreement`: under `3 * f + 1 ≤ |P|` and `|F| ≤ f`, no two correct processes decide
  different values in any asynchronous execution of TetraBFT.
-/

public section

namespace Papers.arxiv_2606_03754

open Cslib.Distributed.AsyncByzantine (Envelope)

section TetraSafety

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
variable {valid : V → Prop} {leader : ℕ → P} {f : ℕ} {F : Finset P} {initVal : P → V}

/-- Given a finite set `S` and step indices `g s` (`s ∈ S`) with `times (g s) ≤ T`, plus a base
step `k₀` with `times k₀ ≤ T`, there is a single step `kmax` exceeding `k₀` and all `g s` with
`times kmax ≤ T`. -/
theorem exists_sup_step_le {α : Type*} {times : ℕ → ℝ} (_ht : Monotone times)
    {S : Finset α} {g : α → ℕ} {k₀ : ℕ} {T : ℝ}
    (hk₀ : times k₀ ≤ T) (hg : ∀ s ∈ S, times (g s) ≤ T) :
    ∃ kmax, k₀ ≤ kmax ∧ (∀ s ∈ S, g s ≤ kmax) ∧ times kmax ≤ T := by
  classical
  refine ⟨max k₀ (S.sup g), le_max_left _ _,
    fun s hs ↦ le_trans (Finset.le_sup hs) (le_max_right _ _), ?_⟩
  by_cases hne : S.Nonempty
  · have hsup_le : times (S.sup g) ≤ T := by
      obtain ⟨s, hs, heq⟩ := Finset.exists_mem_eq_sup S hne g
      rw [heq]; exact hg s hs
    rcases le_total k₀ (S.sup g) with h | h
    · rw [max_eq_right h]; exact hsup_le
    · rw [max_eq_left h]; exact hk₀
  · have hem : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hem
    simp only [Finset.sup_empty, max_eq_left bot_le]
    exact hk₀

/-- If a boolean trace `g` is `false` at `a` and `true` at `b` (`a ≤ b`), there is a step
`k ∈ [a, b)` flipping `g` from `false` to `true`. -/
theorem exists_bool_flip {g : ℕ → Bool} {a b : ℕ} (hle : a ≤ b)
    (ha : g a = false) (hb : g b = true) :
    ∃ k, a ≤ k ∧ k < b ∧ g k = false ∧ g (k + 1) = true := by
  induction b with
  | zero =>
    have h0 : a = 0 := Nat.eq_zero_of_le_zero hle
    subst h0; rw [ha] at hb; cases hb
  | succ b ih =>
    by_cases hab : a = b + 1
    · subst hab; rw [ha] at hb; cases hb
    · by_cases hgb : g b = true
      · obtain ⟨k, h1, h2, h3, h4⟩ := ih (by omega) hgb
        exact ⟨k, h1, Nat.lt_succ_of_lt h2, h3, h4⟩
      · have hgf : g b = false := by cases h : g b <;> simp_all
        exact ⟨b, by omega, Nat.lt_succ_self b, hgf, hb⟩

/-- Single-step local-state disjunction for `TetraExecution`: on any step `k` and process `p`,
either `p`'s state is unchanged or `E.events k` is a specific event acting on `p`. -/
private theorem tetra_local_step_cases (E : TetraExecution valid leader f F initVal)
    (k : ℕ) (p : P) :
    E.states (k + 1) p = E.states k p ∨
    (∃ v, E.events k = .newView p v ∧ (E.states k p).view < v ∧
      E.states (k + 1) p = (E.states k p).enterView v) ∨
    (∃ env, E.events k = .deliver env ∧ env.dest = p ∧
      E.states (k + 1) p = (E.states k p).receiveMsg env.src env.body) ∨
    (∃ x, E.events k = .propose p x ∧
      E.states (k + 1) p = { E.states k p with proposed := true }) ∨
    (∃ x, E.events k = .vote1 p x ∧ TetraVote1Pre valid leader f (E.states k p) x ∧
      E.states (k + 1) p = (E.states k p).castVote1 x) ∨
    (∃ x, E.events k = .vote2 p x ∧ TetraVote2Pre f (E.states k p) x ∧
      E.states (k + 1) p = (E.states k p).castVote2 x) ∨
    (∃ x, E.events k = .vote3 p x ∧ TetraVote3Pre f (E.states k p) x ∧
      E.states (k + 1) p = (E.states k p).castVote3 x) ∨
    (∃ x, E.events k = .vote4 p x ∧ TetraVote4Pre f (E.states k p) x ∧
      E.states (k + 1) p = (E.states k p).castVote4 x) ∨
    (∃ x, E.events k = .decide p x ∧
      E.states (k + 1) p = { E.states k p with decidedInView := true }) := by
  have hs := E.step_valid k
  cases hev : E.events k with
  | newView q v =>
    rw [hev] at hs; rcases hs with ⟨_, _, hlt, hsu⟩
    by_cases h : p = q
    · subst h; right; left; exact ⟨v, rfl, hlt, by rw [hsu]; simp⟩
    · left; rw [hsu]; simp [h]
  | deliver env =>
    rw [hev] at hs; rcases hs with ⟨_, hsu⟩
    by_cases h : p = env.dest
    · subst h; right; right; left; exact ⟨env, rfl, rfl, by rw [hsu]; simp⟩
    · left; rw [hsu]; simp [h]
  | propose q x =>
    rw [hev] at hs; rcases hs with ⟨_, _, hsu⟩
    by_cases h : p = q
    · subst h; right; right; right; left; exact ⟨x, rfl, by rw [hsu]; simp⟩
    · left; rw [hsu]; simp [h]
  | vote1 q x =>
    rw [hev] at hs; rcases hs with ⟨_, hpre, hsu⟩
    by_cases h : p = q
    · subst h; right; right; right; right; left; exact ⟨x, rfl, hpre, by rw [hsu]; simp⟩
    · left; rw [hsu]; simp [h]
  | vote2 q x =>
    rw [hev] at hs; rcases hs with ⟨_, hpre, hsu⟩
    by_cases h : p = q
    · subst h; right; right; right; right; right; left; exact ⟨x, rfl, hpre, by rw [hsu]; simp⟩
    · left; rw [hsu]; simp [h]
  | vote3 q x =>
    rw [hev] at hs; rcases hs with ⟨_, hpre, hsu⟩
    by_cases h : p = q
    · subst h; right; right; right; right; right; right; left
      exact ⟨x, rfl, hpre, by rw [hsu]; simp⟩
    · left; rw [hsu]; simp [h]
  | vote4 q x =>
    rw [hev] at hs; rcases hs with ⟨_, hpre, hsu⟩
    by_cases h : p = q
    · subst h; right; right; right; right; right; right; right; left
      exact ⟨x, rfl, hpre, by rw [hsu]; simp⟩
    · left; rw [hsu]; simp [h]
  | decide q x =>
    rw [hev] at hs; rcases hs with ⟨_, _, hsu⟩
    by_cases h : p = q
    · subst h; right; right; right; right; right; right; right; right
      exact ⟨x, rfl, by rw [hsu]; simp⟩
    · left; rw [hsu]; simp [h]
  | stutter => rw [hev] at hs; left; rw [hs]

/-- In a `TetraExecution`, a correct process's `val` field remains equal to `initVal p`. -/
theorem tetra_val_eq (E : TetraExecution valid leader f F initVal) {p : P} (hp : p ∉ F) :
    ∀ k, (E.states k p).val = initVal p := by
  intro k
  induction k with
  | zero => rw [E.init_eq p hp]; rfl
  | succ k ih =>
    rcases tetra_local_step_cases E k p with h | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
      ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;>
      rw [h] <;> simp [ih]

/-- A single `TetraStep` never decreases any process's `view`. -/
theorem tetra_view_step_le (E : TetraExecution valid leader f F initVal) (p : P) (k : ℕ) :
    (E.states k p).view ≤ (E.states (k + 1) p).view := by
  rcases tetra_local_step_cases E k p with h | ⟨_, _, hlt, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
    ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;>
    rw [h] <;> simp
  omega

/-- Process view numbers are monotonically non-decreasing in `TetraExecution`. -/
theorem tetra_view_mono (E : TetraExecution valid leader f F initVal) (p : P) :
    Monotone (fun k ↦ (E.states k p).view) :=
  monotone_nat_of_le_succ (tetra_view_step_le E p)

private theorem tetra_view_lt_step_imp_newView (E : TetraExecution valid leader f F initVal)
    {p : P} {k : ℕ} (hlt : (E.states k p).view < (E.states (k + 1) p).view) :
    E.events k = .newView p (E.states (k + 1) p).view := by
  rcases tetra_local_step_cases E k p with h | ⟨v, hev, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
    ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩
  · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
  · rw [h]; exact hev
  · rw [h, TetraProcState.receiveMsg_view] at hlt; exact absurd hlt (lt_irrefl _)
  · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
  · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
  · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
  · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
  · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
  · rw [h] at hlt; exact absurd hlt (lt_irrefl _)

/-- Whenever `v < (E.states k p).view` for `p ∉ F`, `p` executed `newView p v'` with `v < v'`
at some step `j < k`. -/
theorem tetra_exists_newView_of_view_gt (E : TetraExecution valid leader f F initVal)
    {p : P} (hp : p ∉ F) {k v : ℕ} (hgt : v < (E.states k p).view) :
    ∃ j < k, ∃ v', v < v' ∧ E.events j = .newView p v' := by
  induction k with
  | zero => rw [E.init_eq p hp] at hgt; simp at hgt
  | succ k ih =>
    by_cases hk : v < (E.states k p).view
    · obtain ⟨j, hjk, v', hv', hev⟩ := ih hk
      exact ⟨j, Nat.lt_succ_of_lt hjk, v', hv', hev⟩
    · have hlt : (E.states k p).view < (E.states (k + 1) p).view := by omega
      exact ⟨k, Nat.lt_succ_self k, (E.states (k + 1) p).view, hgt,
        tetra_view_lt_step_imp_newView E hlt⟩

/-- After `E.events k₁ = .newView p v`, `(E.states k p).view ≥ v` for all `k > k₁`. -/
theorem tetra_view_ge_after_newView (E : TetraExecution valid leader f F initVal)
    {p : P} {k₁ k v : ℕ} (hev : E.events k₁ = .newView p v) (hk : k₁ < k) :
    v ≤ (E.states k p).view := by
  have hstep := E.step_valid k₁; rw [hev] at hstep
  rcases hstep with ⟨_, _, _, hs⟩
  have h1 : (E.states (k₁ + 1) p).view = v := by rw [hs]; simp
  calc v = (E.states (k₁ + 1) p).view := h1.symm
    _ ≤ (E.states k p).view := tetra_view_mono E p hk

private theorem tetra_flag_stays_true (E : TetraExecution valid leader f F initVal)
    (flag : TetraProcState P V → Bool)
    (hstep_flag : ∀ k p, (E.states k p).view = (E.states (k + 1) p).view →
      flag (E.states k p) = true → flag (E.states (k + 1) p) = true)
    {p : P} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (hview : (E.states k₁ p).view = (E.states k₂ p).view)
    (hflag : flag (E.states k₁ p) = true) :
    flag (E.states k₂ p) = true := by
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := Nat.eq_zero_of_le_zero hle; subst h0; exact hflag
  | succ k₂ ih =>
    by_cases heq : k₁ = k₂ + 1
    · subst heq; exact hflag
    · have hle' : k₁ ≤ k₂ := by omega
      have hv1 : (E.states k₁ p).view ≤ (E.states k₂ p).view := tetra_view_mono E p hle'
      have hv2 : (E.states k₂ p).view ≤ (E.states (k₂ + 1) p).view := tetra_view_step_le E p k₂
      exact hstep_flag k₂ p (by omega) (ih hle' (by omega))

private theorem tetra_bool_flag_step_same_view (E : TetraExecution valid leader f F initVal)
    (flag : TetraProcState P V → Bool)
    (hrec : ∀ st src m, flag (st.receiveMsg src m) = flag st)
    (hprop : ∀ st, flag st = true → flag { st with proposed := true } = true)
    (hv1 : ∀ st x, flag st = true → flag (st.castVote1 x) = true)
    (hv2 : ∀ st x, flag st = true → flag (st.castVote2 x) = true)
    (hv3 : ∀ st x, flag st = true → flag (st.castVote3 x) = true)
    (hv4 : ∀ st x, flag st = true → flag (st.castVote4 x) = true)
    (hdec : ∀ st, flag st = true → flag { st with decidedInView := true } = true)
    (k : ℕ) (p : P) (hv : (E.states k p).view = (E.states (k + 1) p).view)
    (hf : flag (E.states k p) = true) : flag (E.states (k + 1) p) = true := by
  rcases tetra_local_step_cases E k p with h | ⟨v, _, hlt, h⟩ | ⟨env, _, _, h⟩ | ⟨_, _, h⟩ |
    ⟨x, _, _, h⟩ | ⟨x, _, _, h⟩ | ⟨x, _, _, h⟩ | ⟨x, _, _, h⟩ | ⟨_, _, h⟩
  · rw [h]; exact hf
  · rw [h] at hv; simp at hv; omega
  · rw [h, hrec]; exact hf
  · rw [h]; exact hprop _ hf
  · rw [h]; exact hv1 _ x hf
  · rw [h]; exact hv2 _ x hf
  · rw [h]; exact hv3 _ x hf
  · rw [h]; exact hv4 _ x hf
  · rw [h]; exact hdec _ hf

/-- A correct process broadcasts `PROPOSE` at most once in any view `v`. -/
theorem tetra_propose_unique_in_view (E : TetraExecution valid leader f F initVal)
    {p : P} {k₁ k₂ : ℕ} {x₁ x₂ : V}
    (h₁ : E.events k₁ = .propose p x₁) (h₂ : E.events k₂ = .propose p x₂)
    (hv : (E.states k₁ p).view = (E.states k₂ p).view) :
    k₁ = k₂ ∧ x₁ = x₂ := by
  have hstay := tetra_bool_flag_step_same_view E (·.proposed)
    (fun st src m ↦ st.receiveMsg_proposed src m) (fun _ _ ↦ rfl)
    (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ h ↦ h)
  have hne : ∀ {a b : ℕ} {xa xb : V},
      E.events a = .propose p xa → E.events b = .propose p xb →
      (E.states a p).view = (E.states b p).view → a < b → False := by
    intro a b xa xb ha hb hab hlt
    have hsa := E.step_valid a; rw [ha] at hsa; rcases hsa with ⟨_, _, hsu⟩
    have hp1 : (E.states (a + 1) p).proposed = true := by rw [hsu]; simp
    have hv1 : (E.states (a + 1) p).view = (E.states a p).view := by rw [hsu]; simp
    have hp2 := tetra_flag_stays_true E (·.proposed) hstay hlt (hv1.trans hab) hp1
    have hsb := E.step_valid b; rw [hb] at hsb
    exact absurd hsb.2.1.2.2.1 (by simp [hp2])
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd (hne h₁ h₂ hv hlt) id
  · rw [h₁] at h₂; cases h₂; exact ⟨rfl, rfl⟩
  · exact absurd (hne h₂ h₁ hv.symm hgt) id

/-- A correct process broadcasts `VOTE1` at most once in any view `v` (`voted` flag). -/
theorem tetra_vote1_unique_in_view (E : TetraExecution valid leader f F initVal)
    {p : P} {k₁ k₂ : ℕ} {x₁ x₂ : V}
    (h₁ : E.events k₁ = .vote1 p x₁) (h₂ : E.events k₂ = .vote1 p x₂)
    (hv : (E.states k₁ p).view = (E.states k₂ p).view) :
    k₁ = k₂ ∧ x₁ = x₂ := by
  have hstay := tetra_bool_flag_step_same_view E (·.voted)
    (fun st src m ↦ st.receiveMsg_voted src m) (fun _ h ↦ h)
    (fun _ _ _ ↦ rfl) (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ h ↦ h)
  have hne : ∀ {a b : ℕ} {xa xb : V},
      E.events a = .vote1 p xa → E.events b = .vote1 p xb →
      (E.states a p).view = (E.states b p).view → a < b → False := by
    intro a b xa xb ha hb hab hlt
    have hsa := E.step_valid a; rw [ha] at hsa; rcases hsa with ⟨_, _, hsu⟩
    have hp1 : (E.states (a + 1) p).voted = true := by rw [hsu]; simp
    have hv1 : (E.states (a + 1) p).view = (E.states a p).view := by rw [hsu]; simp
    have hp2 := tetra_flag_stays_true E (·.voted) hstay hlt (hv1.trans hab) hp1
    have hsb := E.step_valid b; rw [hb] at hsb
    exact absurd hsb.2.1.2.1 (by simp [hp2])
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd (hne h₁ h₂ hv hlt) id
  · rw [h₁] at h₂; cases h₂; exact ⟨rfl, rfl⟩
  · exact absurd (hne h₂ h₁ hv.symm hgt) id

/-! ### Generic receive-buffer monotonicity and authentication -/

/-- Generic step characterization for any receive buffer `get` updated via `updateByView`. -/
theorem tetra_rcvd_step_gen {α : Type*} (E : TetraExecution valid leader f F initVal)
    (get : TetraProcState P V → P → Option α) (getView : α → ℕ)
    (extract : TetraMsg V → Option α)
    (hrec : ∀ st src m s, get (st.receiveMsg src m) s =
      if s = src then (extract m).elim (get st s) (updateByView getView (get st s))
      else get st s)
    (hother : (∀ st v, get (st.enterView v) = get st) ∧
      (∀ st, get { st with proposed := true } = get st) ∧
      (∀ st x, get (st.castVote1 x) = get st) ∧
      (∀ st x, get (st.castVote2 x) = get st) ∧
      (∀ st x, get (st.castVote3 x) = get st) ∧
      (∀ st x, get (st.castVote4 x) = get st) ∧
      (∀ st, get { st with decidedInView := true } = get st))
    (k : ℕ) (p s : P) :
    get (E.states (k + 1) p) s = get (E.states k p) s ∨
      ∃ env inc, E.events k = .deliver env ∧ env.dest = p ∧ env.src = s ∧
        extract env.body = some inc ∧
        get (E.states (k + 1) p) s = updateByView getView (get (E.states k p) s) inc := by
  rcases tetra_local_step_cases E k p with h | ⟨_, _, _, h⟩ | ⟨env, hev, hd, h⟩ | ⟨_, _, h⟩ |
    ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩
  · exact Or.inl (by rw [h])
  · exact Or.inl (by rw [h, hother.1])
  · rw [h, hrec]
    by_cases hsrc : s = env.src
    · subst hsrc; simp only [↓reduceIte]
      cases hex : extract env.body with
      | none => exact Or.inl rfl
      | some inc => exact Or.inr ⟨env, inc, hev, hd, rfl, hex, rfl⟩
    · exact Or.inl (by simp [hsrc])
  · exact Or.inl (by rw [h, hother.2.1])
  · exact Or.inl (by rw [h, hother.2.2.1])
  · exact Or.inl (by rw [h, hother.2.2.2.1])
  · exact Or.inl (by rw [h, hother.2.2.2.2.1])
  · exact Or.inl (by rw [h, hother.2.2.2.2.2.1])
  · exact Or.inl (by rw [h, hother.2.2.2.2.2.2])

/-- Generic stored-view monotonicity for any `updateByView`-maintained receive buffer. -/
theorem tetra_rcvd_view_mono_gen {α : Type*}
    (E : TetraExecution valid leader f F initVal)
    (get : TetraProcState P V → P → Option α) (getView : α → ℕ)
    (extract : TetraMsg V → Option α)
    (hrec : ∀ st src m s, get (st.receiveMsg src m) s =
      if s = src then (extract m).elim (get st s) (updateByView getView (get st s))
      else get st s)
    (hother : (∀ st v, get (st.enterView v) = get st) ∧
      (∀ st, get { st with proposed := true } = get st) ∧
      (∀ st x, get (st.castVote1 x) = get st) ∧
      (∀ st x, get (st.castVote2 x) = get st) ∧
      (∀ st x, get (st.castVote3 x) = get st) ∧
      (∀ st x, get (st.castVote4 x) = get st) ∧
      (∀ st, get { st with decidedInView := true } = get st))
    (p s : P) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {a₁ : α} (ha₁ : get (E.states k₁ p) s = some a₁) :
    ∃ a₂, get (E.states k₂ p) s = some a₂ ∧ getView a₁ ≤ getView a₂ := by
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := Nat.eq_zero_of_le_zero hle; subst h0; exact ⟨a₁, ha₁, le_rfl⟩
  | succ k₂ ih =>
    by_cases heq : k₁ = k₂ + 1
    · subst heq; exact ⟨a₁, ha₁, le_rfl⟩
    · obtain ⟨a, ha, hva⟩ := ih (by omega)
      rcases tetra_rcvd_step_gen E get getView extract hrec hother k₂ p s with hsame |
        ⟨_, inc, _, _, _, _, hupd⟩
      · exact ⟨a, hsame.trans ha, hva⟩
      · rw [hupd, ha, updateByView_some]
        split_ifs with hlt
        · exact ⟨inc, rfl, le_trans hva (le_of_lt hlt)⟩
        · exact ⟨a, rfl, hva⟩

/-- Generic post-delivery lower bound on the stored view of a receive buffer. -/
theorem tetra_rcvd_ge_after_deliver {α : Type*}
    (E : TetraExecution valid leader f F initVal)
    (get : TetraProcState P V → P → Option α) (getView : α → ℕ)
    (extract : TetraMsg V → Option α)
    (hrec : ∀ st src m s, get (st.receiveMsg src m) s =
      if s = src then (extract m).elim (get st s) (updateByView getView (get st s))
      else get st s)
    (hother : (∀ st v, get (st.enterView v) = get st) ∧
      (∀ st, get { st with proposed := true } = get st) ∧
      (∀ st x, get (st.castVote1 x) = get st) ∧
      (∀ st x, get (st.castVote2 x) = get st) ∧
      (∀ st x, get (st.castVote3 x) = get st) ∧
      (∀ st x, get (st.castVote4 x) = get st) ∧
      (∀ st, get { st with decidedInView := true } = get st))
    {p s : P} {kd k : ℕ} {env : Envelope P (TetraMsg V)} {inc : α}
    (hdel : E.events kd = .deliver env) (hdest : env.dest = p) (hsrc : env.src = s)
    (hex : extract env.body = some inc) (hk : kd < k) :
    ∃ a, get (E.states k p) s = some a ∧ getView inc ≤ getView a := by
  have hs := E.step_valid kd; rw [hdel] at hs; rcases hs with ⟨_, hsu⟩
  have hst : ∃ a₁, get (E.states (kd + 1) p) s = some a₁ ∧ getView inc ≤ getView a₁ := by
    subst hdest; subst hsrc
    rw [hsu, Function.update_self, hrec]
    simp only [↓reduceIte, hex, Option.elim_some]
    cases hcur : get (E.states kd env.dest) env.src with
    | none => exact ⟨inc, rfl, le_rfl⟩
    | some old =>
      rw [updateByView_some]
      split_ifs with hlt
      · exact ⟨inc, rfl, le_rfl⟩
      · exact ⟨old, rfl, by omega⟩
  obtain ⟨a₁, ha₁, hle₁⟩ := hst
  obtain ⟨a₂, ha₂, hle₂⟩ := tetra_rcvd_view_mono_gen E get getView extract hrec hother p s hk ha₁
  exact ⟨a₂, ha₂, le_trans hle₁ hle₂⟩

private theorem tetra_rcvd_auth_gen {α : Type*}
    (E : TetraExecution valid leader f F initVal)
    (get : TetraProcState P V → P → Option α) (getView : α → ℕ)
    (extract : TetraMsg V → Option α)
    (hinit : ∀ x s, get (TetraProcState.init x) s = none)
    (hrec : ∀ st src m s, get (st.receiveMsg src m) s =
      if s = src then (extract m).elim (get st s) (updateByView getView (get st s))
      else get st s)
    (hother : (∀ st v, get (st.enterView v) = get st) ∧
      (∀ st, get { st with proposed := true } = get st) ∧
      (∀ st x, get (st.castVote1 x) = get st) ∧
      (∀ st x, get (st.castVote2 x) = get st) ∧
      (∀ st x, get (st.castVote3 x) = get st) ∧
      (∀ st x, get (st.castVote4 x) = get st) ∧
      (∀ st, get { st with decidedInView := true } = get st))
    {p s : P} (hp : p ∉ F) (hs : s ∉ F) :
    ∀ k a, get (E.states k p) s = some a →
      ∃ j < k, ∃ env, env.src = s ∧ extract env.body = some a ∧
        TetraSentAt leader (E.states j) (E.events j) env := by
  intro k
  induction k with
  | zero => intro a ha; rw [E.init_eq p hp, hinit] at ha; cases ha
  | succ k ih =>
    intro a ha
    rcases tetra_rcvd_step_gen E get getView extract hrec hother k p s with hsame |
      ⟨env, inc, hev, _, hsrc, hex, hupd⟩
    · rw [hsame] at ha
      obtain ⟨j, hj, env, h1, h2, h3⟩ := ih a ha
      exact ⟨j, Nat.lt_succ_of_lt hj, env, h1, h2, h3⟩
    · rw [hupd] at ha
      cases hcur : get (E.states k p) s with
      | none =>
        rw [hcur, updateByView_none] at ha; cases ha
        obtain ⟨j, hj, hsent⟩ := E.auth_channel k env hev (hsrc.symm ▸ hs)
        exact ⟨j, Nat.lt_succ_of_lt hj, env, hsrc, hex, hsent⟩
      | some old =>
        rw [hcur, updateByView_some] at ha
        split_ifs at ha with hlt
        · cases ha
          obtain ⟨j, hj, hsent⟩ := E.auth_channel k env hev (hsrc.symm ▸ hs)
          exact ⟨j, Nat.lt_succ_of_lt hj, env, hsrc, hex, hsent⟩
        · cases ha
          obtain ⟨j, hj, env', h1, h2, h3⟩ := ih a hcur
          exact ⟨j, Nat.lt_succ_of_lt hj, env', h1, h2, h3⟩

omit [Fintype P] [DecidableEq P] [DecidableEq V] in
private theorem tetra_sentAt_body_cases {procs : P → TetraProcState P V} {ev : TetraEvent P V}
    {env : Envelope P (TetraMsg V)} (h : TetraSentAt leader procs ev env) :
    (∃ q v, ev = .newView q v ∧
      (env = ⟨q, leader v, .suggest ⟨v, (procs q).v2, (procs q).prevV2, (procs q).v3⟩⟩ ∨
       (env.src = q ∧ env.body = .proof ⟨v, (procs q).v1, (procs q).prevV1, (procs q).v4⟩))) ∨
    (∃ q x, ev = .propose q x ∧ env.src = q ∧ env.body = .propose ⟨(procs q).view, x⟩) ∨
    (∃ q x, ev = .vote1 q x ∧ env.src = q ∧ env.body = .vote1 ⟨(procs q).view, x⟩) ∨
    (∃ q x, ev = .vote2 q x ∧ env.src = q ∧ env.body = .vote2 ⟨(procs q).view, x⟩) ∨
    (∃ q x, ev = .vote3 q x ∧ env.src = q ∧ env.body = .vote3 ⟨(procs q).view, x⟩) ∨
    (∃ q x, ev = .vote4 q x ∧ env.src = q ∧ env.body = .vote4 ⟨(procs q).view, x⟩) := by
  cases ev with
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

private theorem tetra_rcvdVoteEntry_auth (E : TetraExecution valid leader f F initVal)
    (get : TetraProcState P V → P → Option (VoteEntry V))
    (ext : TetraMsg V → Option (VoteEntry V)) (mkEv : P → V → TetraEvent P V)
    (hinit : ∀ x s, get (TetraProcState.init x) s = none)
    (hrec : ∀ st src m s, get (st.receiveMsg src m) s =
      if s = src then (ext m).elim (get st s) (updateByView VoteEntry.view (get st s))
      else get st s)
    (hother : (∀ st v, get (st.enterView v) = get st) ∧
      (∀ st, get { st with proposed := true } = get st) ∧
      (∀ st x, get (st.castVote1 x) = get st) ∧
      (∀ st x, get (st.castVote2 x) = get st) ∧
      (∀ st x, get (st.castVote3 x) = get st) ∧
      (∀ st x, get (st.castVote4 x) = get st) ∧
      (∀ st, get { st with decidedInView := true } = get st))
    (hsent_ev : ∀ procs ev env e, ext env.body = some e →
      TetraSentAt leader procs ev env →
      ev = mkEv env.src e.val ∧ (procs env.src).view = e.view)
    {p s : P} (hp : p ∉ F) (hs : s ∉ F) {k : ℕ} {e : VoteEntry V}
    (he : get (E.states k p) s = some e) :
    ∃ j < k, E.events j = mkEv s e.val ∧ (E.states j s).view = e.view := by
  obtain ⟨j, hj, env, hsrc, hex, hsent⟩ :=
    tetra_rcvd_auth_gen E get VoteEntry.view ext hinit hrec hother hp hs k e he
  obtain ⟨hev, hview⟩ := hsent_ev (E.states j) (E.events j) env e hex hsent
  exact ⟨j, hj, hsrc ▸ hev, hsrc ▸ hview⟩

private inductive TetraVoteTag | propose | vote1 | vote2 | vote3 | vote4

private def TetraVoteTag.get : TetraVoteTag → TetraProcState P V → P → Option (VoteEntry V)
  | .propose => (·.rcvdPropose)
  | .vote1 => (·.rcvdVote1)
  | .vote2 => (·.rcvdVote2)
  | .vote3 => (·.rcvdVote3)
  | .vote4 => (·.rcvdVote4)

private def TetraVoteTag.ext : TetraVoteTag → TetraMsg V → Option (VoteEntry V)
  | .propose => fun | .propose pl => some pl | _ => none
  | .vote1 => fun | .vote1 pl => some pl | _ => none
  | .vote2 => fun | .vote2 pl => some pl | _ => none
  | .vote3 => fun | .vote3 pl => some pl | _ => none
  | .vote4 => fun | .vote4 pl => some pl | _ => none

private def TetraVoteTag.mkEv : TetraVoteTag → P → V → TetraEvent P V
  | .propose => TetraEvent.propose
  | .vote1 => TetraEvent.vote1
  | .vote2 => TetraEvent.vote2
  | .vote3 => TetraEvent.vote3
  | .vote4 => TetraEvent.vote4

private theorem tetra_rcvdVoteTag_auth (E : TetraExecution valid leader f F initVal)
    (tag : TetraVoteTag) {p s : P} (hp : p ∉ F) (hs : s ∉ F) {k : ℕ} {e : VoteEntry V}
    (he : tag.get (E.states k p) s = some e) :
    ∃ j < k, E.events j = tag.mkEv s e.val ∧ (E.states j s).view = e.view := by
  refine tetra_rcvdVoteEntry_auth E tag.get tag.ext tag.mkEv (fun _ _ ↦ by cases tag <;> rfl)
    (fun st src msg t ↦ by
      cases tag <;> cases msg <;> by_cases h : t = src <;>
        simp [TetraVoteTag.get, TetraVoteTag.ext, h])
    ⟨fun _ _ ↦ by cases tag <;> rfl, fun _ ↦ by cases tag <;> rfl,
      fun _ _ ↦ by cases tag <;> rfl, fun _ _ ↦ by cases tag <;> rfl,
      fun _ _ ↦ by cases tag <;> rfl, fun _ _ ↦ by cases tag <;> rfl,
      fun _ ↦ by cases tag <;> rfl⟩ ?_ hp hs he
  intro procs ev env e hex hsent
  rcases tetra_sentAt_body_cases hsent with
    ⟨_, _, _, h1 | ⟨_, hb⟩⟩ | ⟨q, x, hjv, hsrc, hb⟩ | ⟨q, x, hjv, hsrc, hb⟩ |
    ⟨q, x, hjv, hsrc, hb⟩ | ⟨q, x, hjv, hsrc, hb⟩ | ⟨q, x, hjv, hsrc, hb⟩
  · subst h1; cases tag <;> cases hex
  · rw [hb] at hex; cases tag <;> cases hex
  all_goals
    rw [hb] at hex
    cases tag <;>
      simp only [TetraVoteTag.ext, reduceCtorEq, Option.some.injEq] at hex;
    subst hex; rw [hsrc]; exact ⟨hjv, rfl⟩

/-- Authenticated origin for `rcvdSuggest`. -/
theorem tetra_rcvdSuggest_auth (E : TetraExecution valid leader f F initVal)
    {p s : P} (hp : p ∉ F) (hs : s ∉ F) {k : ℕ} {m : SuggestPayload V}
    (hm : (E.states k p).rcvdSuggest s = some m) :
    ∃ j < k, E.events j = .newView s m.view ∧
      m = ⟨m.view, (E.states j s).v2, (E.states j s).prevV2, (E.states j s).v3⟩ := by
  let ext : TetraMsg V → Option (SuggestPayload V) := fun | .suggest pl => some pl | _ => none
  have hrec : ∀ (st : TetraProcState P V) src msg t,
      (st.receiveMsg src msg).rcvdSuggest t =
        if t = src then (ext msg).elim (st.rcvdSuggest t)
          (updateByView SuggestPayload.view (st.rcvdSuggest t))
        else st.rcvdSuggest t := by
    intro st src msg t
    cases msg <;> by_cases h : t = src <;> simp [ext, h]
  obtain ⟨j, hj, env, hsrc, hex, hsent⟩ := tetra_rcvd_auth_gen E (·.rcvdSuggest) SuggestPayload.view
    ext (fun _ _ ↦ rfl) hrec ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ hp hs k m hm
  rcases tetra_sentAt_body_cases hsent with
    ⟨q, v, hjv, h1 | ⟨_, hb⟩⟩ | ⟨_, _, _, _, hb⟩ | ⟨_, _, _, _, hb⟩ |
    ⟨_, _, _, _, hb⟩ | ⟨_, _, _, _, hb⟩ | ⟨_, _, _, _, hb⟩
  · subst h1; simp only [ext] at hex; cases hex; subst hsrc; exact ⟨j, hj, hjv, rfl⟩
  all_goals (rw [hb] at hex; cases hex)

/-- Authenticated origin for `rcvdProof`. -/
theorem tetra_rcvdProof_auth (E : TetraExecution valid leader f F initVal)
    {p s : P} (hp : p ∉ F) (hs : s ∉ F) {k : ℕ} {m : ProofPayload V}
    (hm : (E.states k p).rcvdProof s = some m) :
    ∃ j < k, E.events j = .newView s m.view ∧
      m = ⟨m.view, (E.states j s).v1, (E.states j s).prevV1, (E.states j s).v4⟩ := by
  let ext : TetraMsg V → Option (ProofPayload V) := fun | .proof pl => some pl | _ => none
  have hrec : ∀ (st : TetraProcState P V) src msg t,
      (st.receiveMsg src msg).rcvdProof t =
        if t = src then (ext msg).elim (st.rcvdProof t)
          (updateByView ProofPayload.view (st.rcvdProof t))
        else st.rcvdProof t := by
    intro st src msg t
    cases msg <;> by_cases h : t = src <;> simp [ext, h]
  obtain ⟨j, hj, env, hsrc, hex, hsent⟩ := tetra_rcvd_auth_gen E (·.rcvdProof) ProofPayload.view
    ext (fun _ _ ↦ rfl) hrec ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ hp hs k m hm
  rcases tetra_sentAt_body_cases hsent with
    ⟨q, v, hjv, h1 | ⟨hsrc', hb⟩⟩ | ⟨_, _, _, _, hb⟩ | ⟨_, _, _, _, hb⟩ |
    ⟨_, _, _, _, hb⟩ | ⟨_, _, _, _, hb⟩ | ⟨_, _, _, _, hb⟩
  · subst h1; cases hex
  · rw [hb] at hex; cases hex; rw [hsrc] at hsrc'; subst hsrc'; exact ⟨j, hj, hjv, rfl⟩
  all_goals (rw [hb] at hex; cases hex)

/-- Authenticated origin for `rcvdPropose`. -/
theorem tetra_rcvdPropose_auth (E : TetraExecution valid leader f F initVal)
    {p s : P} (hp : p ∉ F) (hs : s ∉ F) {k : ℕ} {e : VoteEntry V}
    (he : (E.states k p).rcvdPropose s = some e) :
    ∃ j < k, E.events j = .propose s e.val ∧ (E.states j s).view = e.view :=
  tetra_rcvdVoteTag_auth E .propose hp hs he

/-- Authenticated origin for `rcvdVote1`. -/
theorem tetra_rcvdVote1_auth (E : TetraExecution valid leader f F initVal)
    {p s : P} (hp : p ∉ F) (hs : s ∉ F) {k : ℕ} {e : VoteEntry V}
    (he : (E.states k p).rcvdVote1 s = some e) :
    ∃ j < k, E.events j = .vote1 s e.val ∧ (E.states j s).view = e.view :=
  tetra_rcvdVoteTag_auth E .vote1 hp hs he

/-- Authenticated origin for `rcvdVote2`. -/
theorem tetra_rcvdVote2_auth (E : TetraExecution valid leader f F initVal)
    {p s : P} (hp : p ∉ F) (hs : s ∉ F) {k : ℕ} {e : VoteEntry V}
    (he : (E.states k p).rcvdVote2 s = some e) :
    ∃ j < k, E.events j = .vote2 s e.val ∧ (E.states j s).view = e.view :=
  tetra_rcvdVoteTag_auth E .vote2 hp hs he

/-- Authenticated origin for `rcvdVote3`. -/
theorem tetra_rcvdVote3_auth (E : TetraExecution valid leader f F initVal)
    {p s : P} (hp : p ∉ F) (hs : s ∉ F) {k : ℕ} {e : VoteEntry V}
    (he : (E.states k p).rcvdVote3 s = some e) :
    ∃ j < k, E.events j = .vote3 s e.val ∧ (E.states j s).view = e.view :=
  tetra_rcvdVoteTag_auth E .vote3 hp hs he

/-- Authenticated origin for `rcvdVote4`. -/
theorem tetra_rcvdVote4_auth (E : TetraExecution valid leader f F initVal)
    {p s : P} (hp : p ∉ F) (hs : s ∉ F) {k : ℕ} {e : VoteEntry V}
    (he : (E.states k p).rcvdVote4 s = some e) :
    ∃ j < k, E.events j = .vote4 s e.val ∧ (E.states j s).view = e.view :=
  tetra_rcvdVoteTag_auth E .vote4 hp hs he

/-! ### Local vote-history invariants (`v1/prevV1`, `v2/prevV2`, `v3`, `v4`) -/

/-- History invariant for `v1` and `prevV1` at any correct process `p ∉ F`. -/
theorem tetra_v1_history (E : TetraExecution valid leader f F initVal) {p : P} (hp : p ∉ F) :
    ∀ k,
      (∀ e, (E.states k p).v1 = some e →
        1 ≤ e.view ∧ e.view ≤ (E.states k p).view ∧
        (∃ j < k, E.events j = .vote1 p e.val ∧ (E.states j p).view = e.view)) ∧
      (∀ e', (E.states k p).prevV1 = some e' →
        ∃ e, (E.states k p).v1 = some e ∧ e'.view ≤ e.view ∧ e'.val ≠ e.val ∧
        (∃ j' < k, E.events j' = .vote1 p e'.val ∧ (E.states j' p).view = e'.view)) := by
  intro k
  induction k with
  | zero =>
    rw [E.init_eq p hp]
    exact ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hstep_le := tetra_view_step_le E p k
    have hpres : (E.states (k + 1) p).v1 = (E.states k p).v1 →
        (E.states (k + 1) p).prevV1 = (E.states k p).prevV1 →
        (∀ e, (E.states (k + 1) p).v1 = some e →
          1 ≤ e.view ∧ e.view ≤ (E.states (k + 1) p).view ∧
          (∃ j < k + 1, E.events j = .vote1 p e.val ∧ (E.states j p).view = e.view)) ∧
        (∀ e', (E.states (k + 1) p).prevV1 = some e' →
          ∃ e, (E.states (k + 1) p).v1 = some e ∧ e'.view ≤ e.view ∧ e'.val ≠ e.val ∧
          (∃ j' < k + 1, E.events j' = .vote1 p e'.val ∧ (E.states j' p).view = e'.view)) :=
      fun hv1 hpv1 ↦
        ⟨fun e he ↦ by
          obtain ⟨h1, h2, j, hj, hje⟩ := ih1 e (hv1 ▸ he)
          exact ⟨h1, le_trans h2 hstep_le, j, Nat.lt_succ_of_lt hj, hje⟩,
        fun e' he' ↦ by
          obtain ⟨e, he, hle, hne, j', hj', hje⟩ := ih2 e' (hpv1 ▸ he')
          exact ⟨e, hv1.trans he, hle, hne, j', Nat.lt_succ_of_lt hj', hje⟩⟩
    rcases tetra_local_step_cases E k p with h | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
      ⟨x, hev, hpre, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩
    · exact hpres (by rw [h]) (by rw [h])
    · exact hpres (by rw [h]; rfl) (by rw [h]; rfl)
    · exact hpres (by rw [h]; simp) (by rw [h]; simp)
    · exact hpres (by rw [h]) (by rw [h])
    · rw [h]; simp only [TetraProcState.castVote1_v1, TetraProcState.castVote1_prevV1,
        TetraProcState.castVote1_view]
      refine ⟨fun e he ↦ ?_, fun e' he' ↦ ?_⟩
      · cases he; exact ⟨hpre.1, le_rfl, k, Nat.lt_succ_self k, hev, rfl⟩
      · cases hcur : (E.states k p).v1 with
        | none =>
          rw [hcur, updatePrevVote_none] at he'
          obtain ⟨e, he, _⟩ := ih2 e' he'; rw [hcur] at he; cases he
        | some old =>
          rw [hcur, updatePrevVote_some] at he'
          obtain ⟨_, hold_le, jold, hjold, hjold_ev⟩ := ih1 old hcur
          split_ifs at he' with hne
          · cases he'
            exact ⟨⟨(E.states k p).view, x⟩, rfl, hold_le, hne,
              jold, Nat.lt_succ_of_lt hjold, hjold_ev⟩
          · push Not at hne
            obtain ⟨e, he, hle, hne', j', hj', hje⟩ := ih2 e' he'
            rw [hcur] at he; cases he
            exact ⟨⟨(E.states k p).view, x⟩, rfl, le_trans hle hold_le, hne ▸ hne',
              j', Nat.lt_succ_of_lt hj', hje⟩
    · exact hpres (by rw [h]; rfl) (by rw [h]; rfl)
    · exact hpres (by rw [h]; rfl) (by rw [h]; rfl)
    · exact hpres (by rw [h]; rfl) (by rw [h]; rfl)
    · exact hpres (by rw [h]) (by rw [h])

/-- History invariant for `v2` and `prevV2` at any correct process `p ∉ F`. -/
theorem tetra_v2_history (E : TetraExecution valid leader f F initVal) {p : P} (hp : p ∉ F) :
    ∀ k,
      (∀ e, (E.states k p).v2 = some e →
        1 ≤ e.view ∧ e.view ≤ (E.states k p).view ∧
        (∃ j < k, E.events j = .vote2 p e.val ∧ (E.states j p).view = e.view)) ∧
      (∀ e', (E.states k p).prevV2 = some e' →
        ∃ e, (E.states k p).v2 = some e ∧ e'.view ≤ e.view ∧ e'.val ≠ e.val ∧
        (∃ j' < k, E.events j' = .vote2 p e'.val ∧ (E.states j' p).view = e'.view)) := by
  intro k
  induction k with
  | zero =>
    rw [E.init_eq p hp]
    exact ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hstep_le := tetra_view_step_le E p k
    have hpres : (E.states (k + 1) p).v2 = (E.states k p).v2 →
        (E.states (k + 1) p).prevV2 = (E.states k p).prevV2 →
        (∀ e, (E.states (k + 1) p).v2 = some e →
          1 ≤ e.view ∧ e.view ≤ (E.states (k + 1) p).view ∧
          (∃ j < k + 1, E.events j = .vote2 p e.val ∧ (E.states j p).view = e.view)) ∧
        (∀ e', (E.states (k + 1) p).prevV2 = some e' →
          ∃ e, (E.states (k + 1) p).v2 = some e ∧ e'.view ≤ e.view ∧ e'.val ≠ e.val ∧
          (∃ j' < k + 1, E.events j' = .vote2 p e'.val ∧ (E.states j' p).view = e'.view)) :=
      fun hv2 hpv2 ↦
        ⟨fun e he ↦ by
          obtain ⟨h1, h2, j, hj, hje⟩ := ih1 e (hv2 ▸ he)
          exact ⟨h1, le_trans h2 hstep_le, j, Nat.lt_succ_of_lt hj, hje⟩,
        fun e' he' ↦ by
          obtain ⟨e, he, hle, hne, j', hj', hje⟩ := ih2 e' (hpv2 ▸ he')
          exact ⟨e, hv2.trans he, hle, hne, j', Nat.lt_succ_of_lt hj', hje⟩⟩
    rcases tetra_local_step_cases E k p with h | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
      ⟨_, _, _, h⟩ | ⟨x, hev, hpre, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩
    · exact hpres (by rw [h]) (by rw [h])
    · exact hpres (by rw [h]; rfl) (by rw [h]; rfl)
    · exact hpres (by rw [h]; simp) (by rw [h]; simp)
    · exact hpres (by rw [h]) (by rw [h])
    · exact hpres (by rw [h]; rfl) (by rw [h]; rfl)
    · rw [h]; simp only [TetraProcState.castVote2_v2, TetraProcState.castVote2_prevV2,
        TetraProcState.castVote2_view]
      refine ⟨fun e he ↦ ?_, fun e' he' ↦ ?_⟩
      · cases he; exact ⟨hpre.1, le_rfl, k, Nat.lt_succ_self k, hev, rfl⟩
      · cases hcur : (E.states k p).v2 with
        | none =>
          rw [hcur, updatePrevVote_none] at he'
          obtain ⟨e, he, _⟩ := ih2 e' he'; rw [hcur] at he; cases he
        | some old =>
          rw [hcur, updatePrevVote_some] at he'
          obtain ⟨_, hold_le, jold, hjold, hjold_ev⟩ := ih1 old hcur
          split_ifs at he' with hne
          · cases he'
            exact ⟨⟨(E.states k p).view, x⟩, rfl, hold_le, hne,
              jold, Nat.lt_succ_of_lt hjold, hjold_ev⟩
          · push Not at hne
            obtain ⟨e, he, hle, hne', j', hj', hje⟩ := ih2 e' he'
            rw [hcur] at he; cases he
            exact ⟨⟨(E.states k p).view, x⟩, rfl, le_trans hle hold_le, hne ▸ hne',
              j', Nat.lt_succ_of_lt hj', hje⟩
    · exact hpres (by rw [h]; rfl) (by rw [h]; rfl)
    · exact hpres (by rw [h]; rfl) (by rw [h]; rfl)
    · exact hpres (by rw [h]) (by rw [h])

/-- History invariant for `v3` at any correct process `p ∉ F`. -/
theorem tetra_v3_history (E : TetraExecution valid leader f F initVal) {p : P} (hp : p ∉ F) :
    ∀ k e, (E.states k p).v3 = some e →
      1 ≤ e.view ∧ e.view ≤ (E.states k p).view ∧
      (∃ j < k, E.events j = .vote3 p e.val ∧ (E.states j p).view = e.view) := by
  intro k
  induction k with
  | zero => intro e he; rw [E.init_eq p hp] at he; simp at he
  | succ k ih =>
    intro e he
    have hstep_le := tetra_view_step_le E p k
    have hpres : (E.states (k + 1) p).v3 = (E.states k p).v3 →
        1 ≤ e.view ∧ e.view ≤ (E.states (k + 1) p).view ∧
        (∃ j < k + 1, E.events j = .vote3 p e.val ∧ (E.states j p).view = e.view) := fun hv3 ↦ by
      obtain ⟨h1, h2, j, hj, hje⟩ := ih e (hv3 ▸ he)
      exact ⟨h1, le_trans h2 hstep_le, j, Nat.lt_succ_of_lt hj, hje⟩
    rcases tetra_local_step_cases E k p with h | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
      ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨x, hev, hpre, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩
    · exact hpres (by rw [h])
    · exact hpres (by rw [h]; rfl)
    · exact hpres (by rw [h]; simp)
    · exact hpres (by rw [h])
    · exact hpres (by rw [h]; rfl)
    · exact hpres (by rw [h]; rfl)
    · rw [h] at he ⊢; simp only [TetraProcState.castVote3_v3, TetraProcState.castVote3_view,
        Option.some.injEq] at he ⊢
      subst he; exact ⟨hpre.1, le_rfl, k, Nat.lt_succ_self k, hev, rfl⟩
    · exact hpres (by rw [h]; rfl)
    · exact hpres (by rw [h])

/-- History invariant for `v4` at any correct process `p ∉ F`. -/
theorem tetra_v4_history (E : TetraExecution valid leader f F initVal) {p : P} (hp : p ∉ F) :
    ∀ k e, (E.states k p).v4 = some e →
      1 ≤ e.view ∧ e.view ≤ (E.states k p).view ∧
      (∃ j < k, E.events j = .vote4 p e.val ∧ (E.states j p).view = e.view) := by
  intro k
  induction k with
  | zero => intro e he; rw [E.init_eq p hp] at he; simp at he
  | succ k ih =>
    intro e he
    have hstep_le := tetra_view_step_le E p k
    have hpres : (E.states (k + 1) p).v4 = (E.states k p).v4 →
        1 ≤ e.view ∧ e.view ≤ (E.states (k + 1) p).view ∧
        (∃ j < k + 1, E.events j = .vote4 p e.val ∧ (E.states j p).view = e.view) := fun hv4 ↦ by
      obtain ⟨h1, h2, j, hj, hje⟩ := ih e (hv4 ▸ he)
      exact ⟨h1, le_trans h2 hstep_le, j, Nat.lt_succ_of_lt hj, hje⟩
    rcases tetra_local_step_cases E k p with h | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
      ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨x, hev, hpre, h⟩ | ⟨_, _, h⟩
    · exact hpres (by rw [h])
    · exact hpres (by rw [h]; rfl)
    · exact hpres (by rw [h]; simp)
    · exact hpres (by rw [h])
    · exact hpres (by rw [h]; rfl)
    · exact hpres (by rw [h]; rfl)
    · exact hpres (by rw [h]; rfl)
    · rw [h] at he ⊢; simp only [TetraProcState.castVote4_v4, TetraProcState.castVote4_view,
        Option.some.injEq] at he ⊢
      subst he; exact ⟨hpre.1, le_rfl, k, Nat.lt_succ_self k, hev, rfl⟩
    · exact hpres (by rw [h])

/-- Forward persistence of `v1`/`prevV1` after casting `VOTE1(v, x)`. -/
theorem tetra_v1_persist (E : TetraExecution valid leader f F initVal) {p : P} (hp : p ∉ F)
    {j : ℕ} {x : V} (hev : E.events j = .vote1 p x) :
    ∀ k > j,
      (∃ e, (E.states k p).v1 = some e ∧ (E.states j p).view ≤ e.view ∧ e.val = x) ∨
      (∃ e e', (E.states k p).v1 = some e ∧ (E.states k p).prevV1 = some e' ∧
        (E.states j p).view ≤ e'.view ∧ e'.val ≠ e.val) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hkj : k = j
    · subst hkj; have hs := E.step_valid k; rw [hev] at hs; rcases hs with ⟨_, _, hsu⟩
      left; exact ⟨⟨(E.states k p).view, x⟩, by rw [hsu]; simp, le_rfl, rfl⟩
    · have ih' := ih (by omega)
      rcases tetra_local_step_cases E k p with h | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
        ⟨y, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩
      · rw [h]; exact ih'
      · rw [h]; exact ih'
      · rw [h]; simpa using ih'
      · rw [h]; exact ih'
      · rw [h]; simp only [TetraProcState.castVote1_v1, TetraProcState.castVote1_prevV1]
        have hvle : (E.states j p).view ≤ (E.states k p).view := tetra_view_mono E p (by omega)
        rcases ih' with ⟨e, he, hle, hval⟩ | ⟨e, e', he, he', hle, hne⟩
        · by_cases hy : e.val = y
          · left; exact ⟨⟨(E.states k p).view, y⟩, rfl, hvle, hy ▸ hval⟩
          · right; exact ⟨⟨(E.states k p).view, y⟩, e, rfl, by simp [he, hy], hle, hy⟩
        · by_cases hy : e.val = y
          · right; exact ⟨⟨(E.states k p).view, y⟩, e', rfl, by simp [he, hy, he'], hle, hy ▸ hne⟩
          · right
            have hele : e'.view ≤ e.view := by
              obtain ⟨e2, he2, h1, _⟩ := (tetra_v1_history E hp k).2 e' he'
              rw [he] at he2; cases he2; exact h1
            exact ⟨⟨(E.states k p).view, y⟩, e, rfl, by simp [he, hy], le_trans hle hele, hy⟩
      · rw [h]; exact ih'
      · rw [h]; exact ih'
      · rw [h]; exact ih'
      · rw [h]; exact ih'

/-- Forward persistence of `v2`/`prevV2` after casting `VOTE2(v, x)`. -/
theorem tetra_v2_persist (E : TetraExecution valid leader f F initVal) {p : P} (hp : p ∉ F)
    {j : ℕ} {x : V} (hev : E.events j = .vote2 p x) :
    ∀ k > j,
      (∃ e, (E.states k p).v2 = some e ∧ (E.states j p).view ≤ e.view ∧ e.val = x) ∨
      (∃ e e', (E.states k p).v2 = some e ∧ (E.states k p).prevV2 = some e' ∧
        (E.states j p).view ≤ e'.view ∧ e'.val ≠ e.val) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hkj : k = j
    · subst hkj; have hs := E.step_valid k; rw [hev] at hs; rcases hs with ⟨_, _, hsu⟩
      left; exact ⟨⟨(E.states k p).view, x⟩, by rw [hsu]; simp, le_rfl, rfl⟩
    · have ih' := ih (by omega)
      rcases tetra_local_step_cases E k p with h | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
        ⟨_, _, _, h⟩ | ⟨y, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩
      · rw [h]; exact ih'
      · rw [h]; exact ih'
      · rw [h]; simpa using ih'
      · rw [h]; exact ih'
      · rw [h]; exact ih'
      · rw [h]; simp only [TetraProcState.castVote2_v2, TetraProcState.castVote2_prevV2]
        have hvle : (E.states j p).view ≤ (E.states k p).view := tetra_view_mono E p (by omega)
        rcases ih' with ⟨e, he, hle, hval⟩ | ⟨e, e', he, he', hle, hne⟩
        · by_cases hy : e.val = y
          · left; exact ⟨⟨(E.states k p).view, y⟩, rfl, hvle, hy ▸ hval⟩
          · right; exact ⟨⟨(E.states k p).view, y⟩, e, rfl, by simp [he, hy], hle, hy⟩
        · by_cases hy : e.val = y
          · right; exact ⟨⟨(E.states k p).view, y⟩, e', rfl, by simp [he, hy, he'], hle, hy ▸ hne⟩
          · right
            have hele : e'.view ≤ e.view := by
              obtain ⟨e2, he2, h1, _⟩ := (tetra_v2_history E hp k).2 e' he'
              rw [he] at he2; cases he2; exact h1
            exact ⟨⟨(E.states k p).view, y⟩, e, rfl, by simp [he, hy], le_trans hle hele, hy⟩
      · rw [h]; exact ih'
      · rw [h]; exact ih'
      · rw [h]; exact ih'

/-- Forward persistence of `v3` after casting `VOTE3(v, x)`. -/
theorem tetra_v3_persist (E : TetraExecution valid leader f F initVal) {p : P}
    {j : ℕ} {x : V} (hev : E.events j = .vote3 p x) :
    ∀ k > j, ∃ e, (E.states k p).v3 = some e ∧ (E.states j p).view ≤ e.view ∧
      (e.view = (E.states j p).view → e.val = x) := by
  have hstay3 := tetra_bool_flag_step_same_view E (·.sentVote3)
    (fun st src m ↦ st.receiveMsg_sentVote3 src m) (fun _ h ↦ h)
    (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ _ _ ↦ rfl) (fun _ _ h ↦ h) (fun _ h ↦ h)
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hkj : k = j
    · subst hkj; have hs := E.step_valid k; rw [hev] at hs; rcases hs with ⟨_, _, hsu⟩
      exact ⟨⟨(E.states k p).view, x⟩, by rw [hsu]; simp, le_rfl, fun _ ↦ rfl⟩
    · obtain ⟨e, he, hle, heq⟩ := ih (by omega)
      rcases tetra_local_step_cases E k p with h | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
        ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨y, _, hpre, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩
      · exact ⟨e, by rw [h]; exact he, hle, heq⟩
      · exact ⟨e, by rw [h]; exact he, hle, heq⟩
      · exact ⟨e, by rw [h]; simpa using he, hle, heq⟩
      · exact ⟨e, by rw [h]; exact he, hle, heq⟩
      · exact ⟨e, by rw [h]; exact he, hle, heq⟩
      · exact ⟨e, by rw [h]; exact he, hle, heq⟩
      · have hvle : (E.states j p).view ≤ (E.states k p).view := tetra_view_mono E p (by omega)
        refine ⟨⟨(E.states k p).view, y⟩, by rw [h]; rfl, hvle, fun hveq ↦ ?_⟩
        exfalso
        have hsj := E.step_valid j; rw [hev] at hsj; rcases hsj with ⟨_, _, hsuj⟩
        have hs1 : (E.states (j + 1) p).sentVote3 = true := by rw [hsuj]; simp
        have hv1 : (E.states (j + 1) p).view = (E.states j p).view := by rw [hsuj]; simp
        have hs2 := tetra_flag_stays_true E (·.sentVote3) hstay3 (by omega)
          (hv1.trans hveq.symm) hs1
        exact absurd hpre.2.1 (by simp [hs2])
      · exact ⟨e, by rw [h]; exact he, hle, heq⟩
      · exact ⟨e, by rw [h]; exact he, hle, heq⟩

/-- Forward persistence of `v4` after casting `VOTE4(v, x)`. -/
theorem tetra_v4_persist (E : TetraExecution valid leader f F initVal) {p : P}
    {j : ℕ} {x : V} (hev : E.events j = .vote4 p x) :
    ∀ k > j, ∃ e, (E.states k p).v4 = some e ∧ (E.states j p).view ≤ e.view ∧
      (e.view = (E.states j p).view → e.val = x) := by
  have hstay4 := tetra_bool_flag_step_same_view E (·.sentVote4)
    (fun st src m ↦ st.receiveMsg_sentVote4 src m) (fun _ h ↦ h)
    (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ _ _ ↦ rfl) (fun _ h ↦ h)
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hkj : k = j
    · subst hkj; have hs := E.step_valid k; rw [hev] at hs; rcases hs with ⟨_, _, hsu⟩
      exact ⟨⟨(E.states k p).view, x⟩, by rw [hsu]; simp, le_rfl, fun _ ↦ rfl⟩
    · obtain ⟨e, he, hle, heq⟩ := ih (by omega)
      rcases tetra_local_step_cases E k p with h | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
        ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨y, _, hpre, h⟩ | ⟨_, _, h⟩
      · exact ⟨e, by rw [h]; exact he, hle, heq⟩
      · exact ⟨e, by rw [h]; exact he, hle, heq⟩
      · exact ⟨e, by rw [h]; simpa using he, hle, heq⟩
      · exact ⟨e, by rw [h]; exact he, hle, heq⟩
      · exact ⟨e, by rw [h]; exact he, hle, heq⟩
      · exact ⟨e, by rw [h]; exact he, hle, heq⟩
      · exact ⟨e, by rw [h]; exact he, hle, heq⟩
      · have hvle : (E.states j p).view ≤ (E.states k p).view := tetra_view_mono E p (by omega)
        refine ⟨⟨(E.states k p).view, y⟩, by rw [h]; rfl, hvle, fun hveq ↦ ?_⟩
        exfalso
        have hsj := E.step_valid j; rw [hev] at hsj; rcases hsj with ⟨_, _, hsuj⟩
        have hs1 : (E.states (j + 1) p).sentVote4 = true := by rw [hsuj]; simp
        have hv1 : (E.states (j + 1) p).view = (E.states j p).view := by rw [hsuj]; simp
        have hs2 := tetra_flag_stays_true E (·.sentVote4) hstay4 (by omega)
          (hv1.trans hveq.symm) hs1
        exact absurd hpre.2.1 (by simp [hs2])
      · exact ⟨e, by rw [h]; exact he, hle, heq⟩

/-! ### Vote-chain causality, same-view uniqueness, and Validity -/

/-- Casting `VOTE2(v, x)` implies a quorum `Q` whose correct members cast `VOTE1(v, x)`. -/
theorem tetra_vote2_implies_quorum_vote1 (E : TetraExecution valid leader f F initVal)
    {p : P} {k : ℕ} {x : V} (hev : E.events k = .vote2 p x) :
    ∃ Q : Finset P, quorumSize P f ≤ Q.card ∧
      ∀ s ∈ Q, s ∉ F → ∃ j < k, E.events j = .vote1 s x ∧
        (E.states j s).view = (E.states k p).view := by
  have hs := E.step_valid k; rw [hev] at hs
  rcases hs with ⟨hp, ⟨_, _, Q, hQ, hQ1⟩, _⟩
  exact ⟨Q, hQ, fun s hsQ hsF ↦ tetra_rcvdVote1_auth E hp hsF (hQ1 s hsQ)⟩

/-- Casting `VOTE3(v, x)` implies a quorum `Q` whose correct members cast `VOTE2(v, x)`. -/
theorem tetra_vote3_implies_quorum_vote2 (E : TetraExecution valid leader f F initVal)
    {p : P} {k : ℕ} {x : V} (hev : E.events k = .vote3 p x) :
    ∃ Q : Finset P, quorumSize P f ≤ Q.card ∧
      ∀ s ∈ Q, s ∉ F → ∃ j < k, E.events j = .vote2 s x ∧
        (E.states j s).view = (E.states k p).view := by
  have hs := E.step_valid k; rw [hev] at hs
  rcases hs with ⟨hp, ⟨_, _, Q, hQ, hQ2⟩, _⟩
  exact ⟨Q, hQ, fun s hsQ hsF ↦ tetra_rcvdVote2_auth E hp hsF (hQ2 s hsQ)⟩

/-- Casting `VOTE4(v, x)` implies a quorum `Q` whose correct members cast `VOTE3(v, x)`. -/
theorem tetra_vote4_implies_quorum_vote3 (E : TetraExecution valid leader f F initVal)
    {p : P} {k : ℕ} {x : V} (hev : E.events k = .vote4 p x) :
    ∃ Q : Finset P, quorumSize P f ≤ Q.card ∧
      ∀ s ∈ Q, s ∉ F → ∃ j < k, E.events j = .vote3 s x ∧
        (E.states j s).view = (E.states k p).view := by
  have hs := E.step_valid k; rw [hev] at hs
  rcases hs with ⟨hp, ⟨_, _, Q, hQ, hQ3⟩, _⟩
  exact ⟨Q, hQ, fun s hsQ hsF ↦ tetra_rcvdVote3_auth E hp hsF (hQ3 s hsQ)⟩

/-- Deciding `x` in view `v` implies a quorum `Q` whose correct members cast `VOTE4(v, x)`. -/
theorem tetra_decide_implies_quorum_vote4 (E : TetraExecution valid leader f F initVal)
    {p : P} {k : ℕ} {x : V} (hev : E.events k = .decide p x) :
    ∃ Q : Finset P, quorumSize P f ≤ Q.card ∧
      ∀ s ∈ Q, s ∉ F → ∃ j < k, E.events j = .vote4 s x ∧
        (E.states j s).view = (E.states k p).view := by
  have hs := E.step_valid k; rw [hev] at hs
  rcases hs with ⟨hp, ⟨_, _, Q, hQ, hQ4⟩, _⟩
  exact ⟨Q, hQ, fun s hsQ hsF ↦ tetra_rcvdVote4_auth E hp hsF (hQ4 s hsQ)⟩

/-- Every `VOTE2(v, x)` sent by a correct process carries a valid value. -/
theorem tetra_vote2_valid (E : TetraExecution valid leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {p : P} {k : ℕ} {x : V} (hev : E.events k = .vote2 p x) : valid x := by
  obtain ⟨Q, hQ, hQ1⟩ := tetra_vote2_implies_quorum_vote1 E hev
  obtain ⟨s, hsQ, hsF⟩ := blocking_has_correct hres hF
    (le_trans (by rw [blockingSize_eq, quorumSize_eq]; omega) hQ)
  obtain ⟨j, _, hj, _⟩ := hQ1 s hsQ hsF
  have hsj := E.step_valid j; rw [hj] at hsj
  exact hsj.2.1.2.2.1

/-- Every `VOTE3(v, x)` sent by a correct process carries a valid value. -/
theorem tetra_vote3_valid (E : TetraExecution valid leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {p : P} {k : ℕ} {x : V} (hev : E.events k = .vote3 p x) : valid x := by
  obtain ⟨Q, hQ, hQ2⟩ := tetra_vote3_implies_quorum_vote2 E hev
  obtain ⟨s, hsQ, hsF⟩ := blocking_has_correct hres hF
    (le_trans (by rw [blockingSize_eq, quorumSize_eq]; omega) hQ)
  obtain ⟨j, _, hj, _⟩ := hQ2 s hsQ hsF
  exact tetra_vote2_valid E hres hF hj

/-- Every `VOTE4(v, x)` sent by a correct process carries a valid value. -/
theorem tetra_vote4_valid (E : TetraExecution valid leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {p : P} {k : ℕ} {x : V} (hev : E.events k = .vote4 p x) : valid x := by
  obtain ⟨Q, hQ, hQ3⟩ := tetra_vote4_implies_quorum_vote3 E hev
  obtain ⟨s, hsQ, hsF⟩ := blocking_has_correct hres hF
    (le_trans (by rw [blockingSize_eq, quorumSize_eq]; omega) hQ)
  obtain ⟨j, _, hj, _⟩ := hQ3 s hsQ hsF
  exact tetra_vote3_valid E hres hF hj

/-- Validity of original TetraBFT (§2–§3): any value decided by a correct process is valid. -/
theorem tetra_validity (E : TetraExecution valid leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {p : P} {x : V} (hdec : E.Decided p x) : valid x := by
  obtain ⟨_, k, hev, _⟩ := hdec
  obtain ⟨Q, hQ, hQ4⟩ := tetra_decide_implies_quorum_vote4 E hev
  obtain ⟨s, hsQ, hsF⟩ := blocking_has_correct hres hF
    (le_trans (by rw [blockingSize_eq, quorumSize_eq]; omega) hQ)
  obtain ⟨j, _, hj, _⟩ := hQ4 s hsQ hsF
  exact tetra_vote4_valid E hres hF hj

/-- All correct processes casting `VOTE2` in the same view `v` vote for the same value. -/
theorem tetra_vote2_same_view_eq (E : TetraExecution valid leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {p₁ p₂ : P} {k₁ k₂ : ℕ} {x₁ x₂ : V}
    (h₁ : E.events k₁ = .vote2 p₁ x₁) (h₂ : E.events k₂ = .vote2 p₂ x₂)
    (hv : (E.states k₁ p₁).view = (E.states k₂ p₂).view) : x₁ = x₂ := by
  obtain ⟨Q₁, hQ₁, hQ₁v⟩ := tetra_vote2_implies_quorum_vote1 E h₁
  obtain ⟨Q₂, hQ₂, hQ₂v⟩ := tetra_vote2_implies_quorum_vote1 E h₂
  obtain ⟨s, hs, hsF⟩ := quorum_inter_correct hres hF hQ₁ hQ₂
  obtain ⟨hs₁, hs₂⟩ := Finset.mem_inter.mp hs
  obtain ⟨j₁, _, hj₁, hv₁⟩ := hQ₁v s hs₁ hsF
  obtain ⟨j₂, _, hj₂, hv₂⟩ := hQ₂v s hs₂ hsF
  exact (tetra_vote1_unique_in_view E hj₁ hj₂ (by omega)).2

/-- All correct processes casting `VOTE3` in the same view `v` vote for the same value. -/
theorem tetra_vote3_same_view_eq (E : TetraExecution valid leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {p₁ p₂ : P} {k₁ k₂ : ℕ} {x₁ x₂ : V}
    (h₁ : E.events k₁ = .vote3 p₁ x₁) (h₂ : E.events k₂ = .vote3 p₂ x₂)
    (hv : (E.states k₁ p₁).view = (E.states k₂ p₂).view) : x₁ = x₂ := by
  obtain ⟨Q₁, hQ₁, hQ₁v⟩ := tetra_vote3_implies_quorum_vote2 E h₁
  obtain ⟨Q₂, hQ₂, hQ₂v⟩ := tetra_vote3_implies_quorum_vote2 E h₂
  obtain ⟨s, hs, hsF⟩ := quorum_inter_correct hres hF hQ₁ hQ₂
  obtain ⟨hs₁, hs₂⟩ := Finset.mem_inter.mp hs
  obtain ⟨j₁, _, hj₁, hv₁⟩ := hQ₁v s hs₁ hsF
  obtain ⟨j₂, _, hj₂, hv₂⟩ := hQ₂v s hs₂ hsF
  exact tetra_vote2_same_view_eq E hres hF hj₁ hj₂ (by omega)

/-- All correct processes casting `VOTE4` in the same view `v` vote for the same value. -/
theorem tetra_vote4_same_view_eq (E : TetraExecution valid leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {p₁ p₂ : P} {k₁ k₂ : ℕ} {x₁ x₂ : V}
    (h₁ : E.events k₁ = .vote4 p₁ x₁) (h₂ : E.events k₂ = .vote4 p₂ x₂)
    (hv : (E.states k₁ p₁).view = (E.states k₂ p₂).view) : x₁ = x₂ := by
  obtain ⟨Q₁, hQ₁, hQ₁v⟩ := tetra_vote4_implies_quorum_vote3 E h₁
  obtain ⟨Q₂, hQ₂, hQ₂v⟩ := tetra_vote4_implies_quorum_vote3 E h₂
  obtain ⟨s, hs, hsF⟩ := quorum_inter_correct hres hF hQ₁ hQ₂
  obtain ⟨hs₁, hs₂⟩ := Finset.mem_inter.mp hs
  obtain ⟨j₁, _, hj₁, hv₁⟩ := hQ₁v s hs₁ hsF
  obtain ⟨j₂, _, hj₂, hv₂⟩ := hQ₂v s hs₂ hsF
  exact tetra_vote3_same_view_eq E hres hF hj₁ hj₂ (by omega)

/-- Same-view agreement in original TetraBFT. -/
theorem tetra_decide_same_view_eq (E : TetraExecution valid leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {p₁ p₂ : P} {k₁ k₂ : ℕ} {x₁ x₂ : V}
    (h₁ : E.events k₁ = .decide p₁ x₁) (h₂ : E.events k₂ = .decide p₂ x₂)
    (hv : (E.states k₁ p₁).view = (E.states k₂ p₂).view) : x₁ = x₂ := by
  obtain ⟨Q₁, hQ₁, hQ₁v⟩ := tetra_decide_implies_quorum_vote4 E h₁
  obtain ⟨Q₂, hQ₂, hQ₂v⟩ := tetra_decide_implies_quorum_vote4 E h₂
  obtain ⟨s, hs, hsF⟩ := quorum_inter_correct hres hF hQ₁ hQ₂
  obtain ⟨hs₁, hs₂⟩ := Finset.mem_inter.mp hs
  obtain ⟨j₁, _, hj₁, hv₁⟩ := hQ₁v s hs₁ hsF
  obtain ⟨j₂, _, hj₂, hv₂⟩ := hQ₂v s hs₂ hsF
  exact tetra_vote4_same_view_eq E hres hF hj₁ hj₂ (by omega)

/-! ### Original TetraBFT Asynchronous Safety (Agreement) -/

private theorem tetra_blockingSafeProofs_imp_vote1_ne
    (E : TetraExecution valid leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {q : P} (hq : q ∉ F) {k v u w : ℕ} {x z : V}
    (hv : 1 ≤ v) (hvu : v < u) (hzx : z ≠ x)
    (hblk : blockingSafeProofs f w (E.states k q).rcvdProof z u) :
    ∃ r, r ∉ F ∧ ∃ j y, E.events j = .vote1 r y ∧ y ≠ x ∧
      v < (E.states j r).view ∧ (E.states j r).view < w := by
  obtain ⟨B, hB, hBm⟩ := hblk
  obtain ⟨b, hbB, hbF⟩ := blocking_has_correct hres hF hB
  obtain ⟨m, hrcvd, hmview, hsafe⟩ := hBm b hbB
  obtain ⟨jn, _, hnew, hmeq⟩ := tetra_rcvdProof_auth E hq hbF hrcvd
  have hs_new := E.step_valid jn; rw [hnew] at hs_new
  have hlt_w : (E.states jn b).view < w := by rw [← hmview]; exact hs_new.2.2.1
  rcases hsafe with hu1 | ⟨e₁, hv1, hle, hval⟩ | ⟨e₁, e₁', hv1, hpv1, hle, hne⟩
  · omega
  · rw [hmeq] at hv1
    obtain ⟨_, he_le, j₁, _, hj₁, hj₁v⟩ := (tetra_v1_history E hbF jn).1 e₁ hv1
    exact ⟨b, hbF, j₁, e₁.val, hj₁, hval ▸ hzx, by omega, by omega⟩
  · rw [hmeq] at hv1 hpv1
    obtain ⟨_, he_le, j₁, _, hj₁, hj₁v⟩ := (tetra_v1_history E hbF jn).1 e₁ hv1
    obtain ⟨e₂, he₂, hle', _, j₁', _, hj₁', hj₁'v⟩ := (tetra_v1_history E hbF jn).2 e₁' hpv1
    have h12 : e₁ = e₂ := Option.some.inj (hv1.symm.trans he₂)
    subst h12
    by_cases h1x : e₁.val ≠ x
    · exact ⟨b, hbF, j₁, e₁.val, hj₁, h1x, by omega, by omega⟩
    · push Not at h1x
      exact ⟨b, hbF, j₁', e₁'.val, hj₁', h1x ▸ hne, by omega, by omega⟩

/-- Core cross-view safety invariant of TetraBFT: if a correct process decides `x` in view `v`,
then in every strictly higher view `w > v`, no correct process sends `VOTE1(w, y)` for `y ≠ x`. -/
theorem tetra_no_other_vote1_after_decide (E : TetraExecution valid leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {p : P} {kd v : ℕ} {x : V}
    (hdec : E.events kd = .decide p x) (hv : (E.states kd p).view = v) :
    ∀ w > v, ∀ q ∉ F, ∀ k y, E.events k = .vote1 q y → (E.states k q).view = w → y = x := by
  have hv_pos : 1 ≤ v := by
    have hs := E.step_valid kd; rw [hdec] at hs
    have := hs.2.1.1; omega
  obtain ⟨Q₄, hQ₄, hQ₄v⟩ := tetra_decide_implies_quorum_vote4 E hdec
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hwv q hq k y hv1 hkw
    by_contra hyx
    have hs := E.step_valid k; rw [hv1] at hs
    rcases hs with ⟨_, ⟨_, _, _, _, _, hsafe⟩, _⟩
    rw [hkw] at hsafe
    have hQ₄_report : ∀ r ∈ Q₄, r ∉ F → ∀ m, (E.states k q).rcvdProof r = some m →
        m.view = w → ∃ e₄, m.v4 = some e₄ ∧ v ≤ e₄.view ∧ e₄.view < w ∧ e₄.val = x := by
      intro r hrQ₄ hrF m hrcvd hmw
      obtain ⟨j₄, _, hj₄, hj₄v⟩ := hQ₄v r hrQ₄ hrF; rw [hv] at hj₄v
      obtain ⟨jn, _, hnew, hmeq⟩ := tetra_rcvdProof_auth E hq hrF hrcvd
      rw [hmw] at hnew
      have hsn := E.step_valid jn; rw [hnew] at hsn
      have hlt_w : (E.states jn r).view < w := hsn.2.2.1
      have hj₄_lt_jn : j₄ < jn := by
        by_contra hge; push Not at hge
        have h1 : w ≤ (E.states j₄ r).view := by
          by_cases heq : jn = j₄
          · subst heq; rw [hnew] at hj₄; cases hj₄
          · exact tetra_view_ge_after_newView E hnew (by omega)
        omega
      obtain ⟨e₄, he₄, hle₄, _⟩ := tetra_v4_persist E hj₄ jn hj₄_lt_jn
      obtain ⟨_, he₄_le, j₄', _, hj₄', hj₄'v⟩ := tetra_v4_history E hrF jn e₄ he₄
      rw [hj₄v] at hle₄
      have he₄_val : e₄.val = x := by
        by_cases heqv : e₄.view = v
        · exact tetra_vote4_same_view_eq E hres hF hj₄' hj₄ (by omega)
        · have hv_lt : v < e₄.view := by omega
          obtain ⟨Q₃, hQ₃, hQ₃v⟩ := tetra_vote4_implies_quorum_vote3 E hj₄'
          obtain ⟨s₃, hs₃, hs₃F⟩ := blocking_has_correct hres hF
            (le_trans (by rw [blockingSize_eq, quorumSize_eq]; omega) hQ₃)
          obtain ⟨j₃, _, hj₃, hj₃v⟩ := hQ₃v s₃ hs₃ hs₃F
          obtain ⟨Q₂, hQ₂, hQ₂v⟩ := tetra_vote3_implies_quorum_vote2 E hj₃
          obtain ⟨s₂, hs₂, hs₂F⟩ := blocking_has_correct hres hF
            (le_trans (by rw [blockingSize_eq, quorumSize_eq]; omega) hQ₂)
          obtain ⟨j₂, _, hj₂, hj₂v⟩ := hQ₂v s₂ hs₂ hs₂F
          obtain ⟨Q₁, hQ₁, hQ₁v⟩ := tetra_vote2_implies_quorum_vote1 E hj₂
          obtain ⟨s₁, hs₁, hs₁F⟩ := blocking_has_correct hres hF
            (le_trans (by rw [blockingSize_eq, quorumSize_eq]; omega) hQ₁)
          obtain ⟨j₁, _, hj₁, hj₁v⟩ := hQ₁v s₁ hs₁ hs₁F
          exact ih e₄.view (by omega) hv_lt s₁ hs₁F j₁ e₄.val hj₁ (by omega)
      exact ⟨e₄, by rw [hmeq]; exact he₄, hle₄, by omega, he₄_val⟩
    rcases hsafe with hw1 | ⟨Q, hQ, hno4⟩ | ⟨Q, v', hQ, _, hv'w, hbound, hproofs⟩
    · omega
    · obtain ⟨r, hr, hrF⟩ := quorum_inter_correct hres hF hQ hQ₄
      obtain ⟨hrQ, hrQ₄⟩ := Finset.mem_inter.mp hr
      obtain ⟨m, hrcvd, hmw, hno⟩ := hno4 r hrQ
      obtain ⟨e₄, he₄, _, he₄w, _⟩ := hQ₄_report r hrQ₄ hrF m hrcvd hmw
      have := hno e₄ he₄; omega
    · obtain ⟨r, hr, hrF⟩ := quorum_inter_correct hres hF hQ hQ₄
      obtain ⟨hrQ, hrQ₄⟩ := Finset.mem_inter.mp hr
      obtain ⟨m, hrcvd, hmw, hbd⟩ := hbound r hrQ
      obtain ⟨e₄, he₄, hve₄, _, he₄x⟩ := hQ₄_report r hrQ₄ hrF m hrcvd hmw
      have hv_lt_v' : v < v' := by
        rcases hbd e₄ he₄ with hlt | ⟨_, hval⟩
        · omega
        · exact absurd (he₄x.symm.trans hval) (Ne.symm hyx)
      rcases hproofs with hblk | ⟨x₁, x₂, v₁, v₂, hx₁₂, hv'v₁, hv₁v₂, _, hblk₁, hblk₂⟩
      · obtain ⟨r', hr'F, j', z', hj', hzx, hlt1, hlt2⟩ :=
          tetra_blockingSafeProofs_imp_vote1_ne E hres hF hq hv_pos hv_lt_v' hyx hblk
        exact hzx (ih (E.states j' r').view hlt2 hlt1 r' hr'F j' z' hj' rfl)
      · by_cases hx₁ : x₁ ≠ x
        · obtain ⟨r', hr'F, j', z', hj', hzx, hlt1, hlt2⟩ :=
            tetra_blockingSafeProofs_imp_vote1_ne E hres hF hq hv_pos (by omega) hx₁ hblk₁
          exact hzx (ih (E.states j' r').view hlt2 hlt1 r' hr'F j' z' hj' rfl)
        · push Not at hx₁
          have hx₂ : x₂ ≠ x := by rw [← hx₁]; exact hx₁₂.symm
          obtain ⟨r', hr'F, j', z', hj', hzx, hlt1, hlt2⟩ :=
            tetra_blockingSafeProofs_imp_vote1_ne E hres hF hq hv_pos (by omega) hx₂ hblk₂
          exact hzx (ih (E.states j' r').view hlt2 hlt1 r' hr'F j' z' hj' rfl)

/-- Asynchronous Agreement (Safety) of original TetraBFT (§3, Appendix A): under `3 * f + 1 ≤ |P|`
and `|F| ≤ f`, any two correct processes that decide in TetraBFT decide the same value. -/
theorem tetra_agreement (E : TetraExecution valid leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {p₁ p₂ : P} {v₁ v₂ : ℕ} {x₁ x₂ : V}
    (h₁ : E.DecidedInView p₁ v₁ x₁) (h₂ : E.DecidedInView p₂ v₂ x₂) :
    x₁ = x₂ := by
  obtain ⟨k₁, hev₁, hv₁⟩ := h₁
  obtain ⟨k₂, hev₂, hv₂⟩ := h₂
  have hvote1_of_dec : ∀ {p k v x}, E.events k = .decide p x → (E.states k p).view = v →
      ∃ r, r ∉ F ∧ ∃ j, E.events j = .vote1 r x ∧ (E.states j r).view = v := by
    intro p k v x hd hv
    obtain ⟨Q₄, hQ₄, hQ₄v⟩ := tetra_decide_implies_quorum_vote4 E hd
    obtain ⟨s₄, hs₄, hs₄F⟩ := blocking_has_correct hres hF
      (le_trans (by rw [blockingSize_eq, quorumSize_eq]; omega) hQ₄)
    obtain ⟨j₄, _, hj₄, hj₄v⟩ := hQ₄v s₄ hs₄ hs₄F
    obtain ⟨Q₃, hQ₃, hQ₃v⟩ := tetra_vote4_implies_quorum_vote3 E hj₄
    obtain ⟨s₃, hs₃, hs₃F⟩ := blocking_has_correct hres hF
      (le_trans (by rw [blockingSize_eq, quorumSize_eq]; omega) hQ₃)
    obtain ⟨j₃, _, hj₃, hj₃v⟩ := hQ₃v s₃ hs₃ hs₃F
    obtain ⟨Q₂, hQ₂, hQ₂v⟩ := tetra_vote3_implies_quorum_vote2 E hj₃
    obtain ⟨s₂, hs₂, hs₂F⟩ := blocking_has_correct hres hF
      (le_trans (by rw [blockingSize_eq, quorumSize_eq]; omega) hQ₂)
    obtain ⟨j₂, _, hj₂, hj₂v⟩ := hQ₂v s₂ hs₂ hs₂F
    obtain ⟨Q₁, hQ₁, hQ₁v⟩ := tetra_vote2_implies_quorum_vote1 E hj₂
    obtain ⟨s₁, hs₁, hs₁F⟩ := blocking_has_correct hres hF
      (le_trans (by rw [blockingSize_eq, quorumSize_eq]; omega) hQ₁)
    obtain ⟨j₁, _, hj₁, hj₁v⟩ := hQ₁v s₁ hs₁ hs₁F
    exact ⟨s₁, hs₁F, j₁, hj₁, by omega⟩
  rcases lt_trichotomy v₁ v₂ with hlt | rfl | hgt
  · obtain ⟨r, hrF, j, hj, hjv⟩ := hvote1_of_dec hev₂ hv₂
    exact (tetra_no_other_vote1_after_decide E hres hF hev₁ hv₁ v₂ hlt r hrF j x₂ hj hjv).symm
  · exact tetra_decide_same_view_eq E hres hF hev₁ hev₂ (by omega)
  · obtain ⟨r, hrF, j, hj, hjv⟩ := hvote1_of_dec hev₁ hv₁
    exact tetra_no_other_vote1_after_decide E hres hF hev₂ hv₂ v₁ hgt r hrF j x₁ hj hjv

end TetraSafety

end Papers.arxiv_2606_03754

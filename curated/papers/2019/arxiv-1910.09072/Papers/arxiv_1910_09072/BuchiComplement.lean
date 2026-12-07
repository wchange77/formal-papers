module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrunda Dave, Taylor Dohmen, Shankara
   Narayana Krishna, Ashutosh Trivedi, "Regular Model Checking with Regular Relations",
   arXiv:1910.09072, https://arxiv.org/abs/1910.09072. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_09072.FinAutomata

/-!
# Kupferman–Vardi Odd-Ranking Büchi Complementation

This module formalizes the Kupferman–Vardi odd-ranking + Miyano–Hayashi breakpoint complementation
construction (`kvCompl`) for concrete nondeterministic Büchi automata (`FinNBA a`).

Each state `(S, O, f) : KVState n` consists of a reachable subset `S : Fin n → Bool`, a breakpoint
subset `O : Fin n → Bool`, and a ranking function `f : Fin n → Fin (2 * n + 1)`. Its bit
representation uses `O(n²)` bits (polynomial in `n = B.numStates`), enabling polynomial-space
on-the-fly emptiness testing of `M₁ ∩ (domainNBA T)ᶜ` in `TypeChecking.lean` (`Theorem 2`).

## Main definitions
- `Papers.arxiv_1910_09072.KVState`: state type `(S, O, f)` of the ranking complement automaton.
- `Papers.arxiv_1910_09072.kvSuccSet`, `kvValidRank`, `kvStepRank`, `kvNextO`, `kvInit`, `kvStep`,
  `kvAccept`: executable Boolean predicates defining the complement transition system.
- `Papers.arxiv_1910_09072.kvCompl`: `FinNBA a` recognizing `(B.lang)ᶜ`.

## Main results
- `Papers.arxiv_1910_09072.kvCompl_lang`: `(kvCompl B).lang = (B.lang)ᶜ`.
-/

namespace Papers.arxiv_1910_09072

open Cslib Filter

public section

/-- State of the Kupferman–Vardi odd-ranking + Miyano–Hayashi breakpoint complement automaton on
`n` states: `(S, O, f)` where `S` tracks reachable states, `O` tracks even-ranked states awaiting
rank drop, and `f` assigns ranks in `Fin (2 * n + 1)`. -/
abbrev KVState (n : ℕ) : Type :=
  (Fin n → Bool) × (Fin n → Bool) × (Fin n → Fin (2 * n + 1))

/-- One-step image of subset `S` under letter `c` in `B`. -/
@[expose] def kvSuccSet {a : ℕ} (B : FinNBA a) (S : Fin B.numStates → Bool) (c : Fin a) :
    Fin B.numStates → Bool :=
  fun q' => (List.finRange B.numStates).any fun q => S q && B.trans q c q'

/-- Every active accepting state in `S` has an even rank under `f`. -/
@[expose] def kvValidRank {a : ℕ} (B : FinNBA a) (S : Fin B.numStates → Bool)
    (f : Fin B.numStates → Fin (2 * B.numStates + 1)) : Bool :=
  (List.finRange B.numStates).all fun q => !S q || !B.accept q || decide ((f q).val % 2 = 0)

/-- Ranks are non-increasing along every active `c`-transition from `S`. -/
@[expose] def kvStepRank {a : ℕ} (B : FinNBA a) (S : Fin B.numStates → Bool) (c : Fin a)
    (f f' : Fin B.numStates → Fin (2 * B.numStates + 1)) : Bool :=
  (List.finRange B.numStates).all fun q =>
    !S q || (List.finRange B.numStates).all fun q' =>
      !B.trans q c q' || decide ((f' q').val ≤ (f q).val)

/-- Miyano–Hayashi breakpoint update for `O`: refill with all even-ranked states of `S'` when `O`
is empty, otherwise propagate `O` while retaining only even-ranked states. -/
@[expose] def kvNextO {a : ℕ} (B : FinNBA a) (S O : Fin B.numStates → Bool) (c : Fin a)
    (f' : Fin B.numStates → Fin (2 * B.numStates + 1)) : Fin B.numStates → Bool :=
  if (List.finRange B.numStates).all (fun q => !O q) then
    fun q' => kvSuccSet B S c q' && decide ((f' q').val % 2 = 0)
  else
    fun q' => kvSuccSet B O c q' && decide ((f' q').val % 2 = 0)

/-- Initial-state predicate for `kvCompl B`. -/
@[expose] def kvInit {a : ℕ} (B : FinNBA a) (st : KVState B.numStates) : Bool :=
  (List.finRange B.numStates).all (fun q => st.1 q == B.init q) &&
  (List.finRange B.numStates).all (fun q => !st.2.1 q) &&
  kvValidRank B st.1 st.2.2

/-- Transition predicate for `kvCompl B`. -/
@[expose] def kvStep {a : ℕ} (B : FinNBA a) (st : KVState B.numStates) (c : Fin a)
    (st' : KVState B.numStates) : Bool :=
  (List.finRange B.numStates).all (fun q' => st'.1 q' == kvSuccSet B st.1 c q') &&
  kvValidRank B st'.1 st'.2.2 &&
  kvStepRank B st.1 c st.2.2 st'.2.2 &&
  (List.finRange B.numStates).all (fun q' => st'.2.1 q' == kvNextO B st.1 st.2.1 c st'.2.2 q')

/-- Acceptance predicate for `kvCompl B`: the breakpoint set `O` is empty. -/
@[expose] def kvAccept {a : ℕ} (B : FinNBA a) (st : KVState B.numStates) : Bool :=
  (List.finRange B.numStates).all fun q => !st.2.1 q

theorem kvSuccSet_apply {a : ℕ} (B : FinNBA a) (S : Fin B.numStates → Bool)
    (c : Fin a) (q' : Fin B.numStates) :
    kvSuccSet B S c q' = (List.finRange B.numStates).any fun q => S q && B.trans q c q' := rfl

theorem kvValidRank_eq_all {a : ℕ} (B : FinNBA a) (S : Fin B.numStates → Bool)
    (f : Fin B.numStates → Fin (2 * B.numStates + 1)) :
    kvValidRank B S f =
      (List.finRange B.numStates).all fun q =>
        !S q || !B.accept q || decide ((f q).val % 2 = 0) := rfl

theorem kvStepRank_eq_all {a : ℕ} (B : FinNBA a) (S : Fin B.numStates → Bool) (c : Fin a)
    (f f' : Fin B.numStates → Fin (2 * B.numStates + 1)) :
    kvStepRank B S c f f' =
      (List.finRange B.numStates).all fun q =>
        !S q || (List.finRange B.numStates).all fun q' =>
          !B.trans q c q' || decide ((f' q').val ≤ (f q).val) := rfl

theorem kvNextO_apply {a : ℕ} (B : FinNBA a) (S O : Fin B.numStates → Bool) (c : Fin a)
    (f' : Fin B.numStates → Fin (2 * B.numStates + 1)) (q' : Fin B.numStates) :
    kvNextO B S O c f' q' =
      ((if (List.finRange B.numStates).all (fun q => !O q) then kvSuccSet B S c q'
        else kvSuccSet B O c q') && decide ((f' q').val % 2 = 0)) := by
  unfold kvNextO; split_ifs <;> rfl

theorem kvInit_eq_and {a : ℕ} (B : FinNBA a) (st : KVState B.numStates) :
    kvInit B st =
      ((List.finRange B.numStates).all (fun q => st.1 q == B.init q) &&
       (List.finRange B.numStates).all (fun q => !st.2.1 q) &&
       kvValidRank B st.1 st.2.2) := rfl

theorem kvStep_eq_and {a : ℕ} (B : FinNBA a) (st : KVState B.numStates) (c : Fin a)
    (st' : KVState B.numStates) :
    kvStep B st c st' =
      ((List.finRange B.numStates).all (fun q' => st'.1 q' == kvSuccSet B st.1 c q') &&
       kvValidRank B st'.1 st'.2.2 &&
       kvStepRank B st.1 c st.2.2 st'.2.2 &&
       (List.finRange B.numStates).all (fun q' =>
         st'.2.1 q' == kvNextO B st.1 st.2.1 c st'.2.2 q')) := rfl

theorem kvAccept_eq_all {a : ℕ} (B : FinNBA a) (st : KVState B.numStates) :
    kvAccept B st = (List.finRange B.numStates).all fun q => !st.2.1 q := rfl

/-- Kupferman–Vardi odd-ranking Büchi complement automaton. -/
noncomputable def kvCompl {a : ℕ} (B : FinNBA a) : FinNBA a := by
  classical
  exact FinNBA.ofEquiv (Fintype.equivFin (KVState B.numStates))
    (kvInit B) (kvStep B) (kvAccept B)

/-- Acceptance of `kvCompl B` characterized directly over `KVState B.numStates` runs. -/
theorem kvCompl_accepts_iff {a : ℕ} (B : FinNBA a) (w : ωSequence (Fin a)) :
    (kvCompl B).Accepts w ↔
      ∃ ρ : ωSequence (KVState B.numStates),
        kvInit B (ρ 0) = true ∧
        (∀ k, kvStep B (ρ k) (w k) (ρ (k + 1)) = true) ∧
        ∃ᶠ k in atTop, kvAccept B (ρ k) = true := by
  unfold kvCompl
  exact FinNBA.accepts_ofEquiv _ _ _ _ _

private theorem kvSuccSet_eq_true_iff {a : ℕ} (B : FinNBA a) (S : Fin B.numStates → Bool)
    (c : Fin a) (q' : Fin B.numStates) :
    kvSuccSet B S c q' = true ↔ ∃ q, S q = true ∧ B.trans q c q' = true := by
  simp [kvSuccSet]

private theorem kvValidRank_eq_true_iff {a : ℕ} (B : FinNBA a) (S : Fin B.numStates → Bool)
    (f : Fin B.numStates → Fin (2 * B.numStates + 1)) :
    kvValidRank B S f = true ↔
      ∀ q, S q = true → B.accept q = true → (f q).val % 2 = 0 := by
  simp only [kvValidRank, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · intro h q hS hacc
    rcases h q with (h1 | h2) | h3
    · rw [hS] at h1; cases h1
    · rw [hacc] at h2; cases h2
    · exact h3
  · intro h q
    cases hS : S q with
    | false => exact Or.inl (Or.inl rfl)
    | true =>
      cases hacc : B.accept q with
      | false => exact Or.inl (Or.inr rfl)
      | true => exact Or.inr (h q hS hacc)

private theorem kvStepRank_eq_true_iff {a : ℕ} (B : FinNBA a) (S : Fin B.numStates → Bool)
    (c : Fin a) (f f' : Fin B.numStates → Fin (2 * B.numStates + 1)) :
    kvStepRank B S c f f' = true ↔
      ∀ q q', S q = true → B.trans q c q' = true → (f' q').val ≤ (f q).val := by
  simp only [kvStepRank, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · intro h q q' hS htr
    rcases h q with h1 | h2
    · rw [hS] at h1; cases h1
    · rcases h2 q' with h3 | h4
      · rw [htr] at h3; cases h3
      · exact h4
  · intro h q
    cases hS : S q with
    | false => exact Or.inl rfl
    | true =>
      right; intro q'
      cases htr : B.trans q c q' with
      | false => exact Or.inl rfl
      | true => exact Or.inr (h q q' hS htr)

private theorem kvAccept_eq_true_iff {a : ℕ} (B : FinNBA a) (st : KVState B.numStates) :
    kvAccept B st = true ↔ ∀ q, st.2.1 q = false := by
  simp [kvAccept]

private theorem exists_stabilize_of_antitone {f : ℕ → ℕ} (hanti : ∀ k, f (k + 1) ≤ f k) :
    ∃ N, ∀ k ≥ N, f k = f N := by
  classical
  have hle : ∀ a b, a ≤ b → f b ≤ f a := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact le_trans (hanti (a + d)) ih
  have hex : ∃ v, ∃ k, f k = v := ⟨f 0, 0, rfl⟩
  let m := Nat.find hex
  obtain ⟨N, hN⟩ := Nat.find_spec hex
  refine ⟨N, fun k hk => ?_⟩
  have h1 : f k ≤ m := by change f k ≤ Nat.find hex; rw [← hN]; exact hle N k hk
  have h2 : ¬ f k < m := fun hlt => Nat.find_min hex hlt ⟨k, rfl⟩
  omega

/-- A node `(t, q)` is dead in subgraph `H` if no infinite `w`-run inside `H` starts from it. -/
private def IsDead {a : ℕ} (B : FinNBA a) (w : ωSequence (Fin a))
    (H : ℕ → Fin B.numStates → Prop) (t : ℕ) (q : Fin B.numStates) : Prop :=
  ¬ ∃ π : ℕ → Fin B.numStates, π 0 = q ∧ (∀ k, H (t + k) (π k)) ∧
    (∀ k, B.trans (π k) (w (t + k)) (π (k + 1)) = true)

/-- A node `(t, q)` is accept-free in subgraph `H` if no finite `w`-path inside `H` from `(t, q)`
reaches an accepting state of `B`. -/
private def IsFree {a : ℕ} (B : FinNBA a) (w : ωSequence (Fin a))
    (H : ℕ → Fin B.numStates → Prop) (t : ℕ) (q : Fin B.numStates) : Prop :=
  ∀ (d : ℕ) (π : Fin (d + 1) → Fin B.numStates), π 0 = q →
    (∀ i : Fin (d + 1), H (t + i.val) (π i)) →
    (∀ i : Fin d, B.trans (π i.castSucc) (w (t + i.val)) (π i.succ) = true) →
    B.accept (π (Fin.last d)) = false

/-- Subset-construction reachable sets along `w`. -/
private def reachSub {a : ℕ} (B : FinNBA a) (w : ωSequence (Fin a)) :
    ℕ → Fin B.numStates → Bool
  | 0 => B.init
  | t + 1 => kvSuccSet B (reachSub B w t) (w t)

/-- Kupferman–Vardi pruning hierarchy on the run DAG of `B` on `w`. -/
private def kvDAG {a : ℕ} (B : FinNBA a) (w : ωSequence (Fin a)) :
    ℕ → ℕ → Fin B.numStates → Prop
  | 0, t, q => reachSub B w t q = true
  | m + 1, t, q =>
      if m % 2 = 0 then kvDAG B w m t q ∧ ¬ IsDead B w (kvDAG B w m) t q
      else kvDAG B w m t q ∧ ¬ IsFree B w (kvDAG B w m) t q

private theorem kvDAG_mono {a : ℕ} (B : FinNBA a) (w : ωSequence (Fin a)) :
    ∀ {m₁ m₂ t q}, m₁ ≤ m₂ → kvDAG B w m₂ t q → kvDAG B w m₁ t q := by
  intro m₁ m₂ t q hle
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact id
  | succ d ih =>
    intro h
    apply ih
    simp only [kvDAG] at h
    split_ifs at h <;> exact h.1

private theorem kvDAG_back {a : ℕ} (B : FinNBA a) (w : ωSequence (Fin a)) :
    ∀ m t q q', reachSub B w t q = true → B.trans q (w t) q' = true →
      kvDAG B w m (t + 1) q' → kvDAG B w m t q := by
  intro m
  induction m with
  | zero => intro t q _ hS _ _; exact hS
  | succ m ih =>
    intro t q q' hS htr h'
    simp only [kvDAG] at h' ⊢
    split_ifs at h' ⊢ with hev
    · refine ⟨ih t q q' hS htr h'.1, fun hdead => h'.2 ?_⟩
      intro ⟨π, hπ0, hπH, hπtr⟩
      refine hdead ⟨fun k => match k with | 0 => q | j + 1 => π j, rfl, fun k => ?_, fun k => ?_⟩
      · cases k with
        | zero => exact ih t q q' hS htr h'.1
        | succ j =>
          have hadd : t + (j + 1) = t + 1 + j := by omega
          rw [hadd]; exact hπH j
      · cases k with
        | zero => simpa [hπ0] using htr
        | succ j =>
          have hadd : t + (j + 1) = t + 1 + j := by omega
          rw [hadd]; exact hπtr j
    · refine ⟨ih t q q' hS htr h'.1, fun hfree => h'.2 ?_⟩
      intro d π hπ0 hπH hπtr
      let π' : Fin (d + 1 + 1) → Fin B.numStates := fun i =>
        if h : i.val = 0 then q else π ⟨i.val - 1, by omega⟩
      have hres := hfree (d + 1) π' rfl (fun i => ?_) (fun i => ?_)
      · have hlast : π' (Fin.last (d + 1)) = π (Fin.last d) := by
          simp only [π', Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte]
          congr 1
        rwa [hlast] at hres
      · by_cases hi : i.val = 0
        · simp only [π', hi, ↓reduceDIte, Nat.add_zero]
          exact ih t q q' hS htr h'.1
        · simp only [π', hi, ↓reduceDIte]
          have hadd : t + i.val = t + 1 + (i.val - 1) := by omega
          rw [hadd]
          exact hπH ⟨i.val - 1, by omega⟩
      · rcases i with ⟨v, hv⟩
        cases v with
        | zero =>
          have h0 : π' (⟨0, hv⟩ : Fin (d + 1)).castSucc = q := rfl
          have h1 : π' (⟨0, hv⟩ : Fin (d + 1)).succ = q' := by
            change (if h : 1 = 0 then q else π ⟨0, _⟩) = q'; exact hπ0
          rw [h0, h1]; exact htr
        | succ j =>
          have hj : j < d := by omega
          have h0 : π' (⟨j + 1, hv⟩ : Fin (d + 1)).castSucc = π ⟨j, by omega⟩ := by simp [π']
          have h1 : π' (⟨j + 1, hv⟩ : Fin (d + 1)).succ = π ⟨j + 1, by omega⟩ := by simp [π']
          rw [h0, h1]
          have hadd : t + (j + 1) = t + 1 + j := by omega
          rw [hadd]
          exact hπtr ⟨j, hj⟩

private theorem exists_prefix_of_reachSub {a : ℕ} (B : FinNBA a) (w : ωSequence (Fin a)) :
    ∀ t q, reachSub B w t q = true →
      ∃ ρ : Fin (t + 1) → Fin B.numStates,
        B.init (ρ 0) = true ∧ ρ (Fin.last t) = q ∧
        ∀ i : Fin t, B.trans (ρ i.castSucc) (w i.val) (ρ i.succ) = true := by
  intro t
  induction t with
  | zero =>
    intro q hq
    exact ⟨fun _ => q, hq, rfl, fun i => Fin.elim0 i⟩
  | succ t ih =>
    intro q hq
    rw [reachSub, kvSuccSet_eq_true_iff] at hq
    obtain ⟨p, hp, htr⟩ := hq
    obtain ⟨ρ₀, h0, hlast, hstep⟩ := ih p hp
    let ρ : Fin (t + 1 + 1) → Fin B.numStates := fun i =>
      if h : i.val ≤ t then ρ₀ ⟨i.val, Nat.lt_succ_of_le h⟩ else q
    refine ⟨ρ, by simpa [ρ] using h0, by simp [ρ], fun i => ?_⟩
    by_cases hi : i.val < t
    · have h1 : i.val ≤ t := by omega
      have h2 : i.val + 1 ≤ t := by omega
      simp only [ρ, Fin.val_castSucc, h1, ↓reduceDIte, Fin.val_succ, h2]
      exact hstep ⟨i.val, hi⟩
    · have hieq : i.val = t := by have := i.isLt; omega
      have h1 : i.val ≤ t := by omega
      simp only [ρ, Fin.val_castSucc, Fin.val_succ, hieq, le_refl, ↓reduceDIte,
        Nat.not_succ_le_self]
      have hcast : (⟨t, Nat.lt_succ_of_le le_rfl⟩ : Fin (t + 1)) = Fin.last t := rfl
      rw [hcast, hlast]; exact htr

private theorem no_inf_accept_suffix {a : ℕ} (B : FinNBA a) (w : ωSequence (Fin a))
    (hnot : ¬ B.Accepts w) (t₀ : ℕ) (π : ℕ → Fin B.numStates)
    (hS : reachSub B w t₀ (π 0) = true)
    (htr : ∀ k, B.trans (π k) (w (t₀ + k)) (π (k + 1)) = true)
    (hacc : ∃ᶠ k in atTop, B.accept (π k) = true) : False := by
  obtain ⟨ρ₀, h0, hlast, hstep⟩ := exists_prefix_of_reachSub B w t₀ (π 0) hS
  let ρ : ωSequence (Fin B.numStates) := ⟨fun n =>
    if h : n < t₀ then ρ₀ ⟨n, by omega⟩ else π (n - t₀)⟩
  refine hnot ⟨ρ, ⟨?_, fun k => ?_⟩, ?_⟩
  · change B.init (if h : 0 < t₀ then ρ₀ ⟨0, by omega⟩ else π (0 - t₀)) = true
    split_ifs with h
    · exact h0
    · have ht0 : t₀ = 0 := by omega
      subst ht0
      have : (Fin.last 0 : Fin 1) = 0 := rfl
      rw [this] at hlast
      rw [hlast] at h0; simpa using h0
  · by_cases h1 : k + 1 < t₀
    · have h0' : k < t₀ := by omega
      have hrk : ρ k = ρ₀ ⟨k, by omega⟩ := by simp [ρ, h0']
      have hrk1 : ρ (k + 1) = ρ₀ ⟨k + 1, by omega⟩ := by simp [ρ, h1]
      rw [hrk, hrk1]; exact hstep ⟨k, h0'⟩
    · by_cases h0' : k < t₀
      · have hk : k + 1 = t₀ := by omega
        have hrk : ρ k = ρ₀ ⟨k, by omega⟩ := by simp [ρ, h0']
        have hrk1 : ρ (k + 1) = π 0 := by
          change (if h : k + 1 < t₀ then _ else _) = π 0
          rw [hk]; simp
        rw [hrk, hrk1, ← hlast]
        have hsucc : (⟨k, h0'⟩ : Fin t₀).succ = Fin.last t₀ := Fin.ext hk
        rw [← hsucc]; exact hstep ⟨k, h0'⟩
      · have hrk : ρ k = π (k - t₀) := by simp [ρ, h0']
        have hsub : k + 1 - t₀ = (k - t₀) + 1 := by omega
        have hrk1 : ρ (k + 1) = π ((k - t₀) + 1) := by
          change (if h : k + 1 < t₀ then _ else _) = _
          simp only [h1, ↓reduceDIte, hsub]
        have hadd : t₀ + (k - t₀) = k := by omega
        rw [hrk, hrk1]
        simpa [hadd] using htr (k - t₀)
  · rw [Filter.frequently_atTop] at hacc ⊢
    intro N
    obtain ⟨k, hk, hka⟩ := hacc N
    refine ⟨t₀ + k, by omega, ?_⟩
    have hnot_lt : ¬ t₀ + k < t₀ := by omega
    have hr : ρ (t₀ + k) = π k := by
      change (if h : t₀ + k < t₀ then _ else _) = π k
      simp [hnot_lt]
    rw [hr]; exact hka

private theorem kvDAG_inf_path_in_odd {a : ℕ} (B : FinNBA a) (w : ωSequence (Fin a))
    (k t : ℕ) (q : Fin B.numStates) (h : kvDAG B w (2 * k + 1) t q) :
    ∃ π : ℕ → Fin B.numStates, π 0 = q ∧
      (∀ j, kvDAG B w (2 * k + 1) (t + j) (π j)) ∧
      (∀ j, B.trans (π j) (w (t + j)) (π (j + 1)) = true) := by
  have hev : (2 * k) % 2 = 0 := by omega
  simp only [kvDAG, hev, ↓reduceIte, IsDead, Classical.not_not] at h
  obtain ⟨_, π, hπ0, hπH, hπtr⟩ := h
  refine ⟨π, hπ0, fun j => ?_, hπtr⟩
  simp only [kvDAG, hev, ↓reduceIte]
  refine ⟨hπH j, fun hdead => hdead ⟨fun i => π (j + i), rfl, fun i => ?_, fun i => ?_⟩⟩
  · have hadd : t + j + i = t + (j + i) := by omega
    rw [hadd]; exact hπH (j + i)
  · dsimp only
    have hadd1 : t + j + i = t + (j + i) := by omega
    have hadd2 : j + (i + 1) = j + i + 1 := by omega
    rw [hadd1, hadd2]; exact hπtr (j + i)

private theorem exists_free_in_odd_layer {a : ℕ} (B : FinNBA a) (w : ωSequence (Fin a))
    (hnot : ¬ B.Accepts w) (k t₀ : ℕ) (q₀ : Fin B.numStates)
    (h0 : kvDAG B w (2 * k + 1) t₀ q₀) :
    ∃ t q, kvDAG B w (2 * k + 1) t q ∧ IsFree B w (kvDAG B w (2 * k + 1)) t q := by
  classical
  by_contra hall
  push Not at hall
  have hseg : ∀ t q, kvDAG B w (2 * k + 1) t q →
      ∃ (L : ℕ) (σ : Fin (L + 1) → Fin B.numStates),
        0 < L ∧ σ 0 = q ∧
        (∀ i : Fin (L + 1), kvDAG B w (2 * k + 1) (t + i.val) (σ i)) ∧
        (∀ i : Fin L, B.trans (σ i.castSucc) (w (t + i.val)) (σ i.succ) = true) ∧
        B.accept (σ (Fin.last L)) = true := by
    intro t q hq
    obtain ⟨π₁, hπ10, hπ1H, hπ1tr⟩ := kvDAG_inf_path_in_odd B w k t q hq
    have hq1 : kvDAG B w (2 * k + 1) (t + 1) (π₁ 1) := hπ1H 1
    have hnotfree := hall (t + 1) (π₁ 1) hq1
    simp only [IsFree, not_forall] at hnotfree
    obtain ⟨d, σ, hσ0, hσH, hσtr, hacc⟩ := hnotfree
    have hacc_t : B.accept (σ (Fin.last d)) = true := Bool.eq_true_of_not_eq_false hacc
    let σ' : Fin (d + 1 + 1) → Fin B.numStates := fun i =>
      if h : i.val = 0 then q else σ ⟨i.val - 1, by omega⟩
    refine ⟨d + 1, σ', Nat.succ_pos d, rfl, fun i => ?_, fun i => ?_, ?_⟩
    · by_cases hi : i.val = 0
      · simp only [σ', hi, ↓reduceDIte, Nat.add_zero]; exact hq
      · simp only [σ', hi, ↓reduceDIte]
        have hadd : t + i.val = t + 1 + (i.val - 1) := by omega
        rw [hadd]; exact hσH ⟨i.val - 1, by omega⟩
    · rcases i with ⟨v, hv⟩
      cases v with
      | zero =>
        have ha : σ' (⟨0, hv⟩ : Fin (d + 1)).castSucc = q := rfl
        have hb : σ' (⟨0, hv⟩ : Fin (d + 1)).succ = π₁ 1 := by
          change (if h : 1 = 0 then q else σ ⟨0, _⟩) = π₁ 1; exact hσ0
        rw [ha, hb, ← hπ10]; simpa using hπ1tr 0
      | succ j =>
        have hj : j < d := by omega
        have ha : σ' (⟨j + 1, hv⟩ : Fin (d + 1)).castSucc = σ ⟨j, by omega⟩ := by simp [σ']
        have hb : σ' (⟨j + 1, hv⟩ : Fin (d + 1)).succ = σ ⟨j + 1, by omega⟩ := by simp [σ']
        rw [ha, hb]
        have hadd : t + (j + 1) = t + 1 + j := by omega
        rw [hadd]; exact hσtr ⟨j, hj⟩
    · have hlast : σ' (Fin.last (d + 1)) = σ (Fin.last d) := by
        simp only [σ', Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte]
        congr 1
      rwa [hlast]
  let nextSeg : ∀ (st : Σ t : ℕ, { q : Fin B.numStates // kvDAG B w (2 * k + 1) t q }),
      Σ L : ℕ, { σ : Fin (L + 1) → Fin B.numStates //
        0 < L ∧ σ 0 = st.2.1 ∧
        (∀ i : Fin (L + 1), kvDAG B w (2 * k + 1) (st.1 + i.val) (σ i)) ∧
        (∀ i : Fin L, B.trans (σ i.castSucc) (w (st.1 + i.val)) (σ i.succ) = true) ∧
        B.accept (σ (Fin.last L)) = true } := fun st =>
    let h := hseg st.1 st.2.1 st.2.2
    let L := Classical.choose h
    let σ := Classical.choose (Classical.choose_spec h)
    ⟨L, ⟨σ, Classical.choose_spec (Classical.choose_spec h)⟩⟩
  let chain : ℕ → Σ t : ℕ, { q : Fin B.numStates // kvDAG B w (2 * k + 1) t q } :=
    Nat.rec ⟨t₀, ⟨q₀, h0⟩⟩ fun _ prev =>
      let seg := nextSeg prev
      ⟨prev.1 + seg.1, ⟨seg.2.1 (Fin.last seg.1), seg.2.2.2.2.1 (Fin.last seg.1)⟩⟩
  have hchain_lt : ∀ r, (chain r).1 < (chain (r + 1)).1 := fun r => by
    change (chain r).1 < (chain r).1 + (nextSeg (chain r)).1
    have hpos := (nextSeg (chain r)).2.2.1
    omega
  have hchain_ge : ∀ r, t₀ + r ≤ (chain r).1 := by
    intro r
    induction r with
    | zero => exact le_rfl
    | succ r ih => have := hchain_lt r; omega
  have hchain_mono : ∀ r₁ r₂, r₁ ≤ r₂ → (chain r₁).1 ≤ (chain r₂).1 := by
    intro r₁ r₂ hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact le_trans ih (le_of_lt (hchain_lt (r₁ + d)))
  have hfind_r : ∀ j : ℕ, ∃ r, (chain r).1 ≤ t₀ + j ∧ t₀ + j < (chain (r + 1)).1 := by
    intro j
    have hex : ∃ r, t₀ + j < (chain (r + 1)).1 := ⟨j, by have := hchain_ge (j + 1); omega⟩
    let r := Nat.find hex
    refine ⟨r, ?_, Nat.find_spec hex⟩
    cases hr : r with
    | zero => change t₀ ≤ t₀ + j; omega
    | succ r' =>
      have hmin := Nat.find_min hex (by omega : r' < r)
      omega
  let segOf (j : ℕ) : ℕ := Classical.choose (hfind_r j)
  have hseg_b (j : ℕ) : (chain (segOf j)).1 ≤ t₀ + j ∧ t₀ + j < (chain (segOf j + 1)).1 :=
    Classical.choose_spec (hfind_r j)
  have hseg_eq : ∀ r j, (chain r).1 ≤ t₀ + j → t₀ + j < (chain (r + 1)).1 → segOf j = r := by
    intro r j h1 h2
    obtain ⟨ha, hb⟩ := hseg_b j
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hchain_mono (segOf j + 1) r (by omega); omega
    · have := hchain_mono (r + 1) (segOf j) (by omega); omega
  let π : ℕ → Fin B.numStates := fun j =>
    let r := segOf j
    let seg := nextSeg (chain r)
    seg.2.1 ⟨t₀ + j - (chain r).1, by
      have hlt := (hseg_b j).2
      change t₀ + j < (chain r).1 + seg.1 at hlt
      omega⟩
  have hπ_at_chain : ∀ r, π ((chain r).1 - t₀) = (chain r).2.1 := by
    intro r
    have hge : t₀ ≤ (chain r).1 := by have := hchain_ge r; omega
    have hsub : t₀ + ((chain r).1 - t₀) = (chain r).1 := by omega
    have hr : segOf ((chain r).1 - t₀) = r :=
      hseg_eq r _ (by omega) (by have := hchain_lt r; omega)
    dsimp only [π]
    have heq_r : ∀ r' (hr' : r' = r)
        (p : t₀ + ((chain r).1 - t₀) - (chain r').1 < (nextSeg (chain r')).1 + 1),
        (nextSeg (chain r')).2.1 ⟨t₀ + ((chain r).1 - t₀) - (chain r').1, p⟩ = (chain r).2.1 := by
      intro r' hr' p
      subst r'
      have h0' : (⟨t₀ + ((chain r).1 - t₀) - (chain r).1, p⟩ :
          Fin ((nextSeg (chain r)).1 + 1)) = 0 := Fin.ext (by simp; omega)
      rw [h0', (nextSeg (chain r)).2.2.2.1]
    exact heq_r (segOf ((chain r).1 - t₀)) hr _
  refine no_inf_accept_suffix B w hnot t₀ π ?_ (fun j => ?_) ?_
  · have h0π : π 0 = q₀ := by
      have h0c := hπ_at_chain 0
      change π (t₀ - t₀) = q₀ at h0c
      rwa [Nat.sub_self] at h0c
    rw [h0π]; exact kvDAG_mono B w (Nat.zero_le _) h0
  · let r := segOf j
    let seg := nextSeg (chain r)
    obtain ⟨h1, h2⟩ := hseg_b j
    change (chain r).1 ≤ t₀ + j at h1
    change t₀ + j < (chain (r + 1)).1 at h2
    have h2' : t₀ + j < (chain r).1 + seg.1 := h2
    let idx : Fin seg.1 := ⟨t₀ + j - (chain r).1, by omega⟩
    have hst := seg.2.2.2.2.2.1 idx
    have hadd : (chain r).1 + idx.val = t₀ + j := by simp [idx]; omega
    rw [hadd] at hst
    have hπj : π j = seg.2.1 idx.castSucc := rfl
    by_cases hlt : t₀ + (j + 1) < (chain (r + 1)).1
    · have hr1 : segOf (j + 1) = r := hseg_eq r (j + 1) (by omega) hlt
      have hπj1 : π (j + 1) = seg.2.1 idx.succ := by
        dsimp only [π]
        have heq_f : ∀ r' (hr' : r' = r)
            (p : t₀ + (j + 1) - (chain r').1 < (nextSeg (chain r')).1 + 1),
            (nextSeg (chain r')).2.1 ⟨t₀ + (j + 1) - (chain r').1, p⟩ = seg.2.1 idx.succ := by
          intro r' hr' p
          subst r'
          exact congrArg seg.2.1 (Fin.ext (by
            change t₀ + (j + 1) - (chain r).1 = t₀ + j - (chain r).1 + 1; omega))
        exact heq_f (segOf (j + 1)) hr1 _
      rw [hπj, hπj1]; exact hst
    · have heq : t₀ + (j + 1) = (chain (r + 1)).1 := by omega
      have hge1 : t₀ ≤ (chain (r + 1)).1 := by have := hchain_ge (r + 1); omega
      have hj1 : j + 1 = (chain (r + 1)).1 - t₀ := by omega
      have hπj1 : π (j + 1) = (chain (r + 1)).2.1 := by rw [hj1]; exact hπ_at_chain (r + 1)
      have hlast : seg.2.1 idx.succ = (chain (r + 1)).2.1 := by
        change seg.2.1 idx.succ = seg.2.1 (Fin.last seg.1)
        exact congrArg seg.2.1 (Fin.ext (by
          change t₀ + j - (chain r).1 + 1 = seg.1
          change t₀ + (j + 1) = (chain r).1 + seg.1 at heq
          omega))
      rw [hπj, hπj1, ← hlast]; exact hst
  · rw [Filter.frequently_atTop]
    intro N
    let r := N + 1
    have hge : t₀ + r ≤ (chain r).1 := hchain_ge r
    refine ⟨(chain r).1 - t₀, by omega, ?_⟩
    rw [hπ_at_chain r]
    exact (nextSeg (chain N)).2.2.2.2.2.2

private theorem kvDAG_width_drop {a : ℕ} (B : FinNBA a) (w : ωSequence (Fin a))
    (hnot : ¬ B.Accepts w) :
    ∀ k, ∃ T, ∀ t ≥ T,
      ∃ S : Finset (Fin B.numStates), S.card ≤ B.numStates - k ∧
        ∀ q, kvDAG B w (2 * k) t q → q ∈ S := by
  classical
  intro k
  induction k with
  | zero =>
    refine ⟨0, fun t _ => ⟨Finset.univ, by simp, fun _ _ => Finset.mem_univ _⟩⟩
  | succ k ih =>
    obtain ⟨T, hT⟩ := ih
    by_cases hempty : ∀ t q, ¬ kvDAG B w (2 * k + 1) t q
    · refine ⟨T, fun t _ => ⟨∅, Nat.zero_le _, fun q hq =>
        absurd (kvDAG_mono B w (by omega : 2 * k + 1 ≤ 2 * (k + 1)) hq) (hempty t q)⟩⟩
    · push Not at hempty
      obtain ⟨t₀, q₀, hq₀⟩ := hempty
      obtain ⟨t₁, q₁, hq₁, hfree₁⟩ := exists_free_in_odd_layer B w hnot k t₀ q₀ hq₀
      obtain ⟨π, hπ0, hπH, hπtr⟩ := kvDAG_inf_path_in_odd B w k t₁ q₁ hq₁
      have hπ_free : ∀ j, IsFree B w (kvDAG B w (2 * k + 1)) (t₁ + j) (π j) := by
        intro j d σ hσ0 hσH hσtr
        let σ' : Fin (j + d + 1) → Fin B.numStates := fun i =>
          if h : i.val < j then π i.val else σ ⟨i.val - j, by omega⟩
        have hres := hfree₁ (j + d) σ' (by
          dsimp only [σ']
          split_ifs with h
          · exact hπ0
          · have hj0 : j = 0 := by change ¬ (0 : ℕ) < j at h; omega
            subst hj0; simpa [← hπ0] using hσ0) (fun i => ?_) (fun i => ?_)
        · have hlast : σ' (Fin.last (j + d)) = σ (Fin.last d) := by
            have hnot_lt : ¬ j + d < j := by omega
            simp only [σ', Fin.val_last, hnot_lt, ↓reduceDIte]
            congr 1; exact Fin.ext (by simp)
          rwa [hlast] at hres
        · dsimp only [σ']
          split_ifs with h
          · exact hπH i.val
          · have hadd : t₁ + i.val = t₁ + j + (i.val - j) := by omega
            rw [hadd]; exact hσH ⟨i.val - j, by omega⟩
        · by_cases hi : i.val < j
          · have ha : σ' i.castSucc = π i.val := by simp [σ', hi]
            by_cases hi1 : i.val + 1 < j
            · have hb : σ' i.succ = π (i.val + 1) := by simp [σ', hi1]
              rw [ha, hb]; exact hπtr i.val
            · have hj_eq : i.val + 1 = j := by omega
              have hb : σ' i.succ = π j := by
                simp only [σ', Fin.val_succ, hj_eq, lt_irrefl, ↓reduceDIte, Nat.sub_self]
                exact hσ0
              rw [ha, hb]
              have htr' := hπtr i.val; rwa [hj_eq] at htr'
          · have ha : σ' i.castSucc = σ ⟨i.val - j, by omega⟩ := by simp [σ', hi]
            have hnot1 : ¬ i.val + 1 < j := by omega
            have hsub : i.val + 1 - j = (i.val - j) + 1 := by omega
            have hb : σ' i.succ = σ ⟨(i.val - j) + 1, by omega⟩ := by
              simp only [σ', Fin.val_succ, hnot1, ↓reduceDIte, hsub]
            rw [ha, hb]
            have hadd : t₁ + i.val = t₁ + j + (i.val - j) := by omega
            rw [hadd]; exact hσtr ⟨i.val - j, by omega⟩
      refine ⟨max T t₁, fun t ht => ?_⟩
      obtain ⟨S₀, hcard0, hmem0⟩ := hT t (le_trans (le_max_left _ _) ht)
      let S₂ := Finset.univ.filter fun q : Fin B.numStates => kvDAG B w (2 * (k + 1)) t q
      have hsub : S₂ ⊆ S₀ := by
        intro q hq
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact hmem0 q (kvDAG_mono B w (by omega) hq)
      let qx := π (t - t₁)
      have hadd : t₁ + (t - t₁) = t := by omega
      have hπH_t : kvDAG B w (2 * k + 1) t qx := by
        have h := hπH (t - t₁); rwa [hadd] at h
      have hfree_t : IsFree B w (kvDAG B w (2 * k + 1)) t qx := by
        have h := hπ_free (t - t₁); rwa [hadd] at h
      have hqx_in : qx ∈ S₀ := hmem0 qx (kvDAG_mono B w (by omega : 2 * k ≤ 2 * k + 1) hπH_t)
      have hqx_not : qx ∉ S₂ := by
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
        intro h2
        have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
        have hstep : if (2 * k + 1) % 2 = 0 then
            kvDAG B w (2 * k + 1) t qx ∧ ¬ IsDead B w (kvDAG B w (2 * k + 1)) t qx
          else kvDAG B w (2 * k + 1) t qx ∧ ¬ IsFree B w (kvDAG B w (2 * k + 1)) t qx := h2
        simp only [hodd, ↓reduceIte] at hstep
        exact hstep.2 hfree_t
      have hssub : S₂ ⊂ S₀ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hqx_not (heq ▸ hqx_in)⟩
      have hlt : S₂.card < S₀.card := Finset.card_lt_card hssub
      exact ⟨S₂, by omega, fun q hq => by
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]; exact hq⟩

private theorem kvDAG_top_empty {a : ℕ} (B : FinNBA a) (w : ωSequence (Fin a))
    (hnot : ¬ B.Accepts w) (t : ℕ) (q : Fin B.numStates) :
    ¬ kvDAG B w (2 * B.numStates + 1) t q := by
  classical
  obtain ⟨T, hT⟩ := kvDAG_width_drop B w hnot B.numStates
  have hev : (2 * B.numStates) % 2 = 0 := by omega
  simp only [kvDAG, hev, ↓reduceIte, IsDead, Classical.not_not]
  rintro ⟨_, π, _, hπH, _⟩
  obtain ⟨S, hcard, hmem⟩ := hT (t + T) (by omega)
  have h0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
  have hin := hmem (π T) (hπH T)
  rw [h0] at hin; exact Finset.notMem_empty _ hin

/-- König's lemma for an infinite sequence of nonempty subsets of `Fin n` closed under backwards
`B`-transitions. -/
private theorem konig_fin {a : ℕ} (B : FinNBA a) (w : ωSequence (Fin a))
    (P : ℕ → Fin B.numStates → Bool) (T₀ : ℕ)
    (hne : ∀ t ≥ T₀, ∃ q, P t q = true)
    (hback : ∀ t ≥ T₀, ∀ q', P (t + 1) q' = true → ∃ q, P t q = true ∧ B.trans q (w t) q' = true) :
    ∃ π : ℕ → Fin B.numStates,
      (∀ j, P (T₀ + j) (π j) = true) ∧
      (∀ j, B.trans (π j) (w (T₀ + j)) (π (j + 1)) = true) := by
  classical
  let HasPath (t : ℕ) (q : Fin B.numStates) (d : ℕ) : Prop :=
    ∃ σ : Fin (d + 1) → Fin B.numStates, σ 0 = q ∧
      (∀ i : Fin (d + 1), P (t + i.val) (σ i) = true) ∧
      (∀ i : Fin d, B.trans (σ i.castSucc) (w (t + i.val)) (σ i.succ) = true)
  let Ext (t : ℕ) (q : Fin B.numStates) : Prop := ∀ d, HasPath t q d
  have hback_path : ∀ t ≥ T₀, ∀ d q, P (t + d) q = true →
      ∃ q₀, ∃ σ : Fin (d + 1) → Fin B.numStates, σ 0 = q₀ ∧ σ (Fin.last d) = q ∧
        (∀ i : Fin (d + 1), P (t + i.val) (σ i) = true) ∧
        (∀ i : Fin d, B.trans (σ i.castSucc) (w (t + i.val)) (σ i.succ) = true) := by
    intro t ht d
    induction d with
    | zero =>
      intro q hq
      refine ⟨q, fun _ => q, rfl, rfl, fun i => ?_, fun i => Fin.elim0 i⟩
      have hi0 : i.val = 0 := by omega
      simpa [hi0] using hq
    | succ d ih =>
      intro q hq
      have hadd : t + (d + 1) = t + d + 1 := by omega
      obtain ⟨p, hp, htr⟩ := hback (t + d) (by omega) q (hadd ▸ hq)
      obtain ⟨q₀, σ, hσ0, hσlast, hσP, hσtr⟩ := ih p hp
      let σ' : Fin (d + 1 + 1) → Fin B.numStates := fun i =>
        if h : i.val ≤ d then σ ⟨i.val, Nat.lt_succ_of_le h⟩ else q
      refine ⟨q₀, σ', by simpa [σ'] using hσ0, by simp [σ'], fun i => ?_, fun i => ?_⟩
      · by_cases hi : i.val ≤ d
        · simp only [σ', hi, ↓reduceDIte]; exact hσP ⟨i.val, Nat.lt_succ_of_le hi⟩
        · have hieq : i.val = d + 1 := by have := i.isLt; omega
          simp only [σ', hieq, Nat.not_succ_le_self, ↓reduceDIte]; exact hq
      · by_cases hi : i.val < d
        · have h1 : i.val ≤ d := by omega
          have h2 : i.val + 1 ≤ d := by omega
          simp only [σ', Fin.val_castSucc, h1, ↓reduceDIte, Fin.val_succ, h2]
          exact hσtr ⟨i.val, hi⟩
        · have hieq : i.val = d := by have := i.isLt; omega
          simp only [σ', Fin.val_castSucc, Fin.val_succ, hieq, le_refl, ↓reduceDIte,
            Nat.not_succ_le_self]
          have hlast : (⟨d, Nat.lt_succ_of_le le_rfl⟩ : Fin (d + 1)) = Fin.last d := rfl
          rw [hlast, hσlast]; exact htr
  have hdown : ∀ {t q d₁ d₂}, d₁ ≤ d₂ → HasPath t q d₂ → HasPath t q d₁ := by
    intro t q d₁ d₂ hle ⟨σ, hσ0, hσP, hσtr⟩
    refine ⟨fun i => σ ⟨i.val, by omega⟩, hσ0, fun i => hσP ⟨i.val, by omega⟩, fun i => ?_⟩
    exact hσtr ⟨i.val, by omega⟩
  have hex_init : ∃ q₀, Ext T₀ q₀ := by
    by_contra hall
    push Not at hall
    simp only [Ext, not_forall] at hall
    choose dOf hdOf using hall
    let D := Finset.univ.sup dOf
    obtain ⟨q, hq⟩ := hne (T₀ + D) (by omega)
    obtain ⟨q₀, σ, hσ0, _, hσP, hσtr⟩ := hback_path T₀ le_rfl D q hq
    exact hdOf q₀ (hdown (Finset.le_sup (f := dOf) (Finset.mem_univ q₀)) ⟨σ, hσ0, hσP, hσtr⟩)
  have hex_step : ∀ t q, Ext t q → ∃ q', B.trans q (w t) q' = true ∧ Ext (t + 1) q' := by
    intro t q hq
    by_contra hall
    push Not at hall
    have hfail : ∀ q' : Fin B.numStates,
        ∃ d, B.trans q (w t) q' = true → ¬ HasPath (t + 1) q' d := by
      intro q'
      by_cases htr : B.trans q (w t) q' = true
      · have h := hall q' htr
        simp only [Ext, not_forall] at h
        obtain ⟨d, hd⟩ := h
        exact ⟨d, fun _ => hd⟩
      · exact ⟨0, fun h => absurd h htr⟩
    choose dOf hdOf using hfail
    let D := Finset.univ.sup dOf
    obtain ⟨σ, hσ0, hσP, hσtr⟩ := hq (D + 1)
    let q' := σ ⟨1, by omega⟩
    have htr0 : B.trans q (w t) q' = true := by
      have h0 := hσtr ⟨0, by omega⟩
      have ha : σ (⟨0, by omega⟩ : Fin (D + 1)).castSucc = q := hσ0
      have hb : σ (⟨0, by omega⟩ : Fin (D + 1)).succ = q' := rfl
      rw [ha, hb] at h0; simpa using h0
    have hpathD : HasPath (t + 1) q' D := by
      refine ⟨fun i => σ i.succ, rfl, fun i => ?_, fun i => ?_⟩
      · have hadd : t + 1 + i.val = t + (i.val + 1) := by omega
        rw [hadd]; exact hσP i.succ
      · have hadd : t + 1 + i.val = t + (i.val + 1) := by omega
        rw [hadd]
        exact hσtr ⟨i.val + 1, by omega⟩
    exact hdOf q' htr0 (hdown (Finset.le_sup (f := dOf) (Finset.mem_univ q')) hpathD)
  let seq : ∀ j : ℕ, { q : Fin B.numStates // Ext (T₀ + j) q } :=
    Nat.rec ⟨Classical.choose hex_init, Classical.choose_spec hex_init⟩ fun j prev =>
      let h := hex_step (T₀ + j) prev.1 prev.2
      ⟨Classical.choose h, (Classical.choose_spec h).2⟩
  refine ⟨fun j => (seq j).1, fun j => ?_, fun j => ?_⟩
  · obtain ⟨σ, hσ0, hσP, _⟩ := (seq j).2 0
    have := hσP 0
    rwa [Fin.val_zero, Nat.add_zero, hσ0] at this
  · exact (Classical.choose_spec (hex_step (T₀ + j) (seq j).1 (seq j).2)).1

/-- Kupferman–Vardi odd-ranking complementation recognizes `(B.lang)ᶜ`. -/
theorem kvCompl_lang {a : ℕ} (B : FinNBA a) :
    (kvCompl B).lang = (B.lang)ᶜ := by
  classical
  ext w
  change (kvCompl B).Accepts w ↔ ¬ B.Accepts w
  rw [kvCompl, FinNBA.accepts_ofEquiv]
  constructor
  · -- Soundness
    rintro ⟨ρ, h0, htr, hacc⟩ ⟨τ, ⟨hτ0, hτtr⟩, hτacc⟩
    have h0' : (∀ q, (ρ 0).1 q = B.init q) ∧ (∀ q, (ρ 0).2.1 q = false) ∧
        kvValidRank B (ρ 0).1 (ρ 0).2.2 = true := by
      simp only [kvInit, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
        beq_iff_eq, Bool.not_eq_true'] at h0
      exact ⟨h0.1.1, h0.1.2, h0.2⟩
    have htr' : ∀ k,
        (∀ q', (ρ (k + 1)).1 q' = kvSuccSet B (ρ k).1 (w k) q') ∧
        kvValidRank B (ρ (k + 1)).1 (ρ (k + 1)).2.2 = true ∧
        kvStepRank B (ρ k).1 (w k) (ρ k).2.2 (ρ (k + 1)).2.2 = true ∧
        (∀ q', (ρ (k + 1)).2.1 q' = kvNextO B (ρ k).1 (ρ k).2.1 (w k) (ρ (k + 1)).2.2 q') := by
      intro k
      have hk := htr k
      simp only [kvStep, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
        beq_iff_eq] at hk
      exact ⟨hk.1.1.1, hk.1.1.2, hk.1.2, hk.2⟩
    have hS : ∀ k, (ρ k).1 (τ k) = true := by
      intro k
      induction k with
      | zero => rw [h0'.1 (τ 0)]; exact hτ0
      | succ k ih =>
        rw [(htr' k).1 (τ (k + 1)), kvSuccSet_eq_true_iff]
        exact ⟨τ k, ih, hτtr k⟩
    have hanti : ∀ k, ((ρ (k + 1)).2.2 (τ (k + 1))).val ≤ ((ρ k).2.2 (τ k)).val := fun k =>
      (kvStepRank_eq_true_iff B _ _ _ _).mp (htr' k).2.2.1 (τ k) (τ (k + 1)) (hS k) (hτtr k)
    obtain ⟨N, hstab⟩ :=
      exists_stabilize_of_antitone (f := fun k => ((ρ k).2.2 (τ k)).val) hanti
    rw [Filter.frequently_atTop] at hacc hτacc
    obtain ⟨k₀, hk₀, hk₀acc⟩ := hτacc (N + 1)
    have hvalid_k0 : kvValidRank B (ρ k₀).1 (ρ k₀).2.2 = true := by
      obtain ⟨k₀', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₀ ≠ 0)
      exact (htr' k₀').2.1
    have heven : ((ρ N).2.2 (τ N)).val % 2 = 0 := by
      rw [← hstab k₀ (by omega)]
      exact (kvValidRank_eq_true_iff B _ _).mp hvalid_k0 (τ k₀) (hS k₀) hk₀acc
    obtain ⟨k₁, hk₁, hk₁acc⟩ := hacc N
    have hO_empty : ∀ q, (ρ k₁).2.1 q = false := (kvAccept_eq_true_iff B _).mp hk₁acc
    have hO_in : ∀ d, (ρ (k₁ + 1 + d)).2.1 (τ (k₁ + 1 + d)) = true := by
      intro d
      induction d with
      | zero =>
        change (ρ (k₁ + 1)).2.1 (τ (k₁ + 1)) = true
        rw [(htr' k₁).2.2.2 (τ (k₁ + 1))]
        have hall : ((List.finRange B.numStates).all fun q => !(ρ k₁).2.1 q) = true := by
          simp [hO_empty]
        simp only [kvNextO, hall, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨(kvSuccSet_eq_true_iff B _ _ _).mpr ⟨τ k₁, hS k₁, hτtr k₁⟩, ?_⟩
        rw [hstab (k₁ + 1) (by omega)]; exact heven
      | succ d ih =>
        have hadd : k₁ + 1 + (d + 1) = k₁ + 1 + d + 1 := by omega
        rw [hadd, (htr' (k₁ + 1 + d)).2.2.2 (τ (k₁ + 1 + d + 1))]
        have hnot_all :
            ((List.finRange B.numStates).all fun q => !(ρ (k₁ + 1 + d)).2.1 q) = false := by
          rw [Bool.eq_false_iff]
          intro hall
          simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.not_eq_true'] at hall
          have := hall (τ (k₁ + 1 + d))
          rw [ih] at this; cases this
        simp only [kvNextO, hnot_all, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq]
        refine ⟨(kvSuccSet_eq_true_iff B _ _ _).mpr ⟨τ (k₁ + 1 + d), ih, hτtr (k₁ + 1 + d)⟩, ?_⟩
        rw [hstab (k₁ + 1 + d + 1) (by omega)]; exact heven
    obtain ⟨k₂, hk₂, hk₂acc⟩ := hacc (k₁ + 1)
    have hfalse := (kvAccept_eq_true_iff B _).mp hk₂acc (τ k₂)
    have htrue := hO_in (k₂ - (k₁ + 1))
    have hsub : k₁ + 1 + (k₂ - (k₁ + 1)) = k₂ := by omega
    rw [hsub, hfalse] at htrue; cases htrue
  · -- Completeness
    intro hnot
    let S := reachSub B w
    have hrank_ex : ∀ t q, ∃ m, ¬ kvDAG B w (m + 1) t q := fun t q =>
      ⟨2 * B.numStates, kvDAG_top_empty B w hnot t q⟩
    let rankVal (t : ℕ) (q : Fin B.numStates) : ℕ :=
      if S t q = true then Nat.find (hrank_ex t q) else 0
    have hrank_lt : ∀ t q, rankVal t q < 2 * B.numStates + 1 := by
      intro t q
      dsimp only [rankVal]
      split_ifs with h
      · have hle : Nat.find (hrank_ex t q) ≤ 2 * B.numStates :=
          Nat.find_min' (hrank_ex t q) (kvDAG_top_empty B w hnot t q)
        omega
      · omega
    let f (t : ℕ) (q : Fin B.numStates) : Fin (2 * B.numStates + 1) :=
      ⟨rankVal t q, hrank_lt t q⟩
    have hf_in : ∀ t q, S t q = true → kvDAG B w (f t q).val t q := by
      intro t q hS
      change kvDAG B w (rankVal t q) t q
      simp only [rankVal, hS, ↓reduceIte]
      cases hm : Nat.find (hrank_ex t q) with
      | zero => exact hS
      | succ m =>
        have hlt : m < Nat.find (hrank_ex t q) := by omega
        exact Classical.not_not.mp (Nat.find_min (hrank_ex t q) hlt)
    have hf_out : ∀ t q, S t q = true → ¬ kvDAG B w ((f t q).val + 1) t q := by
      intro t q hS
      change ¬ kvDAG B w (rankVal t q + 1) t q
      simp only [rankVal, hS, ↓reduceIte]
      exact Nat.find_spec (hrank_ex t q)
    have hvalid : ∀ t, kvValidRank B (S t) (f t) = true := by
      intro t
      rw [kvValidRank_eq_true_iff]
      intro q hS hacc
      by_contra hodd
      have hmod1 : (f t q).val % 2 ≠ 0 := hodd
      have hin := hf_in t q hS
      have hout := hf_out t q hS
      simp only [kvDAG, hmod1, ↓reduceIte] at hout
      have hfree : IsFree B w (kvDAG B w (f t q).val) t q := by
        by_contra hnf; exact hout ⟨hin, hnf⟩
      have hfalse := hfree 0 (fun _ => q) rfl (fun _ => by simpa using hin) (fun i => Fin.elim0 i)
      rw [hacc] at hfalse; cases hfalse
    have hstep_rank : ∀ t, kvStepRank B (S t) (w t) (f t) (f (t + 1)) = true := by
      intro t
      rw [kvStepRank_eq_true_iff]
      intro q q' hS htr
      have hS' : S (t + 1) q' = true := by
        change kvSuccSet B (S t) (w t) q' = true
        exact (kvSuccSet_eq_true_iff B (S t) (w t) q').mpr ⟨q, hS, htr⟩
      change rankVal (t + 1) q' ≤ rankVal t q
      simp only [rankVal, hS, hS', ↓reduceIte]
      refine Nat.find_min' (hrank_ex (t + 1) q') ?_
      intro hmem
      exact Nat.find_spec (hrank_ex t q) (kvDAG_back B w _ t q q' hS htr hmem)
    let O : ℕ → Fin B.numStates → Bool :=
      Nat.rec (fun _ => false) fun t Ot => kvNextO B (S t) Ot (w t) (f (t + 1))
    let ρ : ωSequence (KVState B.numStates) := ⟨fun t => (S t, O t, f t)⟩
    refine ⟨ρ, ?_, fun t => ?_, ?_⟩
    · simp only [kvInit, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
        beq_iff_eq, Bool.not_eq_true']
      exact ⟨⟨fun q => rfl, fun q => rfl⟩, hvalid 0⟩
    · simp only [kvStep, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
        beq_iff_eq]
      exact ⟨⟨⟨fun _ => rfl, hvalid (t + 1)⟩, hstep_rank t⟩, fun _ => rfl⟩
    · rw [Filter.frequently_atTop]
      intro N
      by_contra hno
      push Not at hno
      have hne : ∀ t ≥ N, ∃ q, O t q = true := by
        intro t ht
        have h : kvAccept B (S t, O t, f t) ≠ true := hno t ht
        rw [ne_eq, kvAccept_eq_true_iff] at h
        push Not at h
        obtain ⟨q, hq⟩ := h
        exact ⟨q, Bool.eq_true_of_not_eq_false hq⟩
      have hO_sub_S : ∀ t q, O t q = true → S t q = true := by
        intro t
        induction t with
        | zero => intro q hq; change false = true at hq; cases hq
        | succ t ih =>
          intro q hq
          change kvNextO B (S t) (O t) (w t) (f (t + 1)) q = true at hq
          dsimp only [kvNextO] at hq
          split_ifs at hq with hall
          · simp only [Bool.and_eq_true] at hq; exact hq.1
          · simp only [Bool.and_eq_true, kvSuccSet_eq_true_iff] at hq
            obtain ⟨⟨p, hp, htr⟩, _⟩ := hq
            change kvSuccSet B (S t) (w t) q = true
            exact (kvSuccSet_eq_true_iff B (S t) (w t) q).mpr ⟨p, ih p hp, htr⟩
      have hO_back : ∀ t ≥ N, ∀ q', O (t + 1) q' = true →
          ∃ q, O t q = true ∧ B.trans q (w t) q' = true := by
        intro t ht q' hq'
        have hnot_all : ((List.finRange B.numStates).all fun q => !O t q) = false := by
          rw [Bool.eq_false_iff]
          intro hall
          obtain ⟨q₀, hq₀⟩ := hne t ht
          simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.not_eq_true'] at hall
          have := hall q₀; rw [hq₀] at this; cases this
        change kvNextO B (S t) (O t) (w t) (f (t + 1)) q' = true at hq'
        simp only [kvNextO, hnot_all, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          kvSuccSet_eq_true_iff] at hq'
        exact hq'.1
      have hO_even : ∀ t q', O (t + 1) q' = true → (f (t + 1) q').val % 2 = 0 := by
        intro t q' hq'
        change kvNextO B (S t) (O t) (w t) (f (t + 1)) q' = true at hq'
        dsimp only [kvNextO] at hq'
        split_ifs at hq' <;>
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hq'
          exact hq'.2
      obtain ⟨π, hπO, hπtr⟩ := konig_fin B w O N hne hO_back
      have hanti : ∀ j, (f (N + (j + 1)) (π (j + 1))).val ≤ (f (N + j) (π j)).val := by
        intro j
        have hadd : N + (j + 1) = N + j + 1 := by omega
        rw [hadd]
        exact (kvStepRank_eq_true_iff B _ _ _ _).mp (hstep_rank (N + j))
          (π j) (π (j + 1)) (hO_sub_S _ _ (hπO j)) (hπtr j)
      obtain ⟨j₀, hstab⟩ :=
        exists_stabilize_of_antitone (f := fun j => (f (N + j) (π j)).val) hanti
      let j₁ := j₀ + 1
      let r := (f (N + j₁) (π j₁)).val
      have hr_even : r % 2 = 0 := by
        have hadd : N + j₁ = (N + j₀) + 1 := by omega
        have hO1 : O ((N + j₀) + 1) (π j₁) = true := hadd ▸ hπO j₁
        have hev := hO_even (N + j₀) (π j₁) hO1
        simpa [r, hadd] using hev
      have hout := hf_out (N + j₁) (π j₁) (hO_sub_S _ _ (hπO j₁))
      change ¬ kvDAG B w (r + 1) (N + j₁) (π j₁) at hout
      simp only [kvDAG, hr_even, ↓reduceIte] at hout
      have hdead : IsDead B w (kvDAG B w r) (N + j₁) (π j₁) := by
        by_contra hnd
        exact hout ⟨hf_in (N + j₁) (π j₁) (hO_sub_S _ _ (hπO j₁)), hnd⟩
      refine hdead ⟨fun m => π (j₁ + m), rfl, fun m => ?_, fun m => ?_⟩
      · have hadd : N + j₁ + m = N + (j₁ + m) := by omega
        rw [hadd]
        have hr_eq : (f (N + (j₁ + m)) (π (j₁ + m))).val = r := by
          have h1 := hstab (j₁ + m) (by omega)
          have h2 := hstab j₁ (by omega)
          omega
        rw [← hr_eq]
        exact hf_in (N + (j₁ + m)) (π (j₁ + m)) (hO_sub_S _ _ (hπO (j₁ + m)))
      · dsimp only
        have hadd1 : N + j₁ + m = N + (j₁ + m) := by omega
        have hadd2 : j₁ + (m + 1) = j₁ + m + 1 := by omega
        rw [hadd1, hadd2]
        exact hπtr (j₁ + m)

end

end Papers.arxiv_1910_09072

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodica Condurache, Catalin Dima, Madalina
   Jitaru, Youssouf Oualhadj, Nicolas Troquard, "Careful Autonomous Agents in Environments With
   Multiple Common Resources", arXiv:2207.09707, https://arxiv.org/abs/2207.09707, DOI:
   https://doi.org/10.4204/EPTCS.362.3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09707.Automata.Piterman
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Push

/-!
# Finite Parity Games and Zielonka Positional Determinacy

Formalizes finite serial 2-player min-parity games (`FinParityGame n`) and proves Zielonka's
positional determinacy theorem (`zielonka_positional_determinacy`).

## Main definitions

* `Papers.arxiv_2207_09707.FinParityGame`: finite serial 2-player min-parity game on `Fin n`.
* `Papers.arxiv_2207_09707.FinParityGame.EvenWins`: existence of a winning strategy for Even.
* `Papers.arxiv_2207_09707.FinParityGame.EvenWinsPositional` / `OddWinsPositional`: positional
  winning strategies for Even and Odd.

## Main results

* `Papers.arxiv_2207_09707.zielonka_positional_determinacy`: every finite parity game admits
  positional winning strategies partitioning its vertices.

## References

* W. Zielonka, *Infinite Games on Finitely Coloured Graphs with Applications to Automata on
  Infinite Trees*, Theoretical Computer Science 200(1–2):135–183, 1998.
* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
-/

public section

namespace Papers.arxiv_2207_09707

/-! ### Finite Two-Player Min-Parity Games -/

/-- A finite serial two-player min-parity game on vertex set `Fin n`. Player Even owns vertices
with `ownerEven v = true`; player Odd owns vertices with `ownerEven v = false`. -/
structure FinParityGame (n : ℕ) where
  /-- Ownership predicate: `true` for Even (Player 0), `false` for Odd (Player 1). -/
  ownerEven : Fin n → Bool
  /-- Directed edge adjacency relation. -/
  edge : Fin n → Fin n → Bool
  /-- Vertex priority assignment. -/
  prio : Fin n → ℕ
  /-- Strict upper bound on all vertex priorities. -/
  bound : ℕ
  /-- Every vertex priority is strictly below `bound`. -/
  prio_lt : ∀ v, prio v < bound
  /-- Every vertex has at least one outgoing edge. -/
  serial : ∀ v, ∃ u, edge v u = true

/-- An infinite sequence `π : ℕ → Fin n` is a play in `G` if every consecutive step is an edge. -/
def FinParityGame.IsPlay {n : ℕ} (G : FinParityGame n) (π : ℕ → Fin n) : Prop :=
  ∀ t, G.edge (π t) (π (t + 1)) = true

/-- Even wins play `π` iff the minimum priority occurring infinitely often is even. -/
def FinParityGame.EvenWinsPlay {n : ℕ} (G : FinParityGame n) (π : ℕ → Fin n) : Prop :=
  ParityAccepts (fun t => G.prio (π t))

/-- Player `p` (`true` = Even, `false` = Odd) wins play `π`. -/
def FinParityGame.PlayerWinsPlay {n : ℕ} (G : FinParityGame n) (p : Bool) (π : ℕ → Fin n) : Prop :=
  if p then G.EvenWinsPlay π else ¬ G.EvenWinsPlay π

/-- Play `π` conforms to history-dependent strategy `σ` for player Even. -/
def FinParityGame.ConformsEven {n : ℕ} (G : FinParityGame n) (σ : List (Fin n) → Fin n)
    (π : ℕ → Fin n) : Prop :=
  ∀ t, G.ownerEven (π t) = true → π (t + 1) = σ ((List.range (t + 1)).map π)

/-- Even wins from vertex `v` if Even has a valid history-dependent strategy forcing every
conforming play from `v` to satisfy the min-even parity condition. -/
def FinParityGame.EvenWins {n : ℕ} (G : FinParityGame n) (v : Fin n) : Prop :=
  ∃ σ : List (Fin n) → Fin n,
    (∀ h (hne : h ≠ []), G.ownerEven (h.getLast hne) = true → G.edge (h.getLast hne) (σ h) = true) ∧
    ∀ π, π 0 = v → G.IsPlay π → G.ConformsEven σ π → G.EvenWinsPlay π

/-- Even has a positional winning strategy from `v`. -/
def FinParityGame.EvenWinsPositional {n : ℕ} (G : FinParityGame n) (v : Fin n) : Prop :=
  ∃ σ : Fin n → Fin n,
    (∀ u, G.ownerEven u = true → G.edge u (σ u) = true) ∧
    ∀ π, π 0 = v → G.IsPlay π →
      (∀ t, G.ownerEven (π t) = true → π (t + 1) = σ (π t)) → G.EvenWinsPlay π

/-- Odd has a positional winning strategy from `v`. -/
def FinParityGame.OddWinsPositional {n : ℕ} (G : FinParityGame n) (v : Fin n) : Prop :=
  ∃ τ : Fin n → Fin n,
    (∀ u, G.ownerEven u = false → G.edge u (τ u) = true) ∧
    ∀ π, π 0 = v → G.IsPlay π →
      (∀ t, G.ownerEven (π t) = false → π (t + 1) = τ (π t)) → ¬ G.EvenWinsPlay π

theorem FinParityGame.isPlay_iff {n : ℕ} (G : FinParityGame n) (π : ℕ → Fin n) :
    G.IsPlay π ↔ ∀ t, G.edge (π t) (π (t + 1)) = true := by
  rfl

theorem FinParityGame.evenWinsPlay_iff {n : ℕ} (G : FinParityGame n) (π : ℕ → Fin n) :
    G.EvenWinsPlay π ↔ ParityAccepts (fun t => G.prio (π t)) := by
  rfl

theorem FinParityGame.conformsEven_iff {n : ℕ} (G : FinParityGame n) (σ : List (Fin n) → Fin n)
    (π : ℕ → Fin n) :
    G.ConformsEven σ π ↔
      ∀ t, G.ownerEven (π t) = true → π (t + 1) = σ ((List.range (t + 1)).map π) := by
  rfl

theorem FinParityGame.evenWins_iff {n : ℕ} (G : FinParityGame n) (v : Fin n) :
    G.EvenWins v ↔
      ∃ σ : List (Fin n) → Fin n,
        (∀ h (hne : h ≠ []), G.ownerEven (h.getLast hne) = true →
          G.edge (h.getLast hne) (σ h) = true) ∧
        ∀ π, π 0 = v → G.IsPlay π → G.ConformsEven σ π → G.EvenWinsPlay π := by
  rfl

theorem FinParityGame.evenWinsPositional_iff {n : ℕ} (G : FinParityGame n) (v : Fin n) :
    G.EvenWinsPositional v ↔
      ∃ σ : Fin n → Fin n,
        (∀ u, G.ownerEven u = true → G.edge u (σ u) = true) ∧
        ∀ π, π 0 = v → G.IsPlay π →
          (∀ t, G.ownerEven (π t) = true → π (t + 1) = σ (π t)) → G.EvenWinsPlay π := by
  rfl

theorem FinParityGame.oddWinsPositional_iff {n : ℕ} (G : FinParityGame n) (v : Fin n) :
    G.OddWinsPositional v ↔
      ∃ τ : Fin n → Fin n,
        (∀ u, G.ownerEven u = false → G.edge u (τ u) = true) ∧
        ∀ π, π 0 = v → G.IsPlay π →
          (∀ t, G.ownerEven (π t) = false → π (t + 1) = τ (π t)) → ¬ G.EvenWinsPlay π := by
  rfl

theorem FinParityGame.evenWins_of_positional {n : ℕ} {G : FinParityGame n} {v : Fin n}
    (h : G.EvenWinsPositional v) : G.EvenWins v := by
  obtain ⟨σ, hval, hwin⟩ := h
  refine ⟨fun h => if hne : h ≠ [] then σ (h.getLast hne) else v, fun h hne hown => ?_, ?_⟩
  · dsimp only; split_ifs; exact hval _ hown
  · intro π h0 hplay hconf
    apply hwin π h0 hplay
    intro t hown
    have hc := hconf t hown
    have hne : ((List.range (t + 1)).map π) ≠ [] := by simp
    have hlast : ((List.range (t + 1)).map π).getLast hne = π t := by
      simp [List.range_succ]
    dsimp only at hc
    split_ifs at hc
    rwa [hlast] at hc

theorem FinParityGame.not_evenWins_of_oddWinsPositional {n : ℕ} {G : FinParityGame n} {v : Fin n}
    (h : G.OddWinsPositional v) : ¬ G.EvenWins v := by
  obtain ⟨τ, hvalτ, hwinτ⟩ := h
  rintro ⟨σ, hvalσ, hwinσ⟩
  let hist : ℕ → { l : List (Fin n) // l ≠ [] } := fun t =>
    Nat.rec ⟨[v], by simp⟩
      (fun _ cur =>
        let u := cur.1.getLast cur.2
        let nxt := if G.ownerEven u then σ cur.1 else τ u
        ⟨cur.1 ++ [nxt], by simp⟩) t
  let π : ℕ → Fin n := fun t => (hist t).1.getLast (hist t).2
  have hhist_eq : ∀ t, (hist t).1 = (List.range (t + 1)).map π := by
    intro t
    induction t with
    | zero => simp [hist, π]
    | succ t ih =>
      have hsucc : (hist (t + 1)).1 =
          (hist t).1 ++ [if G.ownerEven (π t) then σ (hist t).1 else τ (π t)] := rfl
      have hπsucc : π (t + 1) = if G.ownerEven (π t) then σ (hist t).1 else τ (π t) := by
        simp [π, hsucc]
      rw [List.range_succ, List.map_append, List.map_singleton, ← ih, hsucc, hπsucc]
  have h0 : π 0 = v := rfl
  have hstep : ∀ t, π (t + 1) =
      if G.ownerEven (π t) then σ ((List.range (t + 1)).map π) else τ (π t) := by
    intro t
    have hsucc : (hist (t + 1)).1 =
        (hist t).1 ++ [if G.ownerEven (π t) then σ (hist t).1 else τ (π t)] := rfl
    have hπsucc : π (t + 1) = if G.ownerEven (π t) then σ (hist t).1 else τ (π t) := by
      simp [π, hsucc]
    rw [hπsucc, hhist_eq t]
  have hplay : G.IsPlay π := by
    intro t
    rw [hstep t]
    cases hown : G.ownerEven (π t)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hvalτ (π t) hown
    · simp only [↓reduceIte]
      have hne : ((List.range (t + 1)).map π) ≠ [] := by simp
      have hlast : ((List.range (t + 1)).map π).getLast hne = π t := by simp [List.range_succ]
      have hv := hvalσ _ hne (by rwa [hlast])
      rwa [hlast] at hv
  have hconfσ : G.ConformsEven σ π := by
    intro t hown; rw [hstep t, hown]; simp
  have hconfτ : ∀ t, G.ownerEven (π t) = false → π (t + 1) = τ (π t) := by
    intro t hown; rw [hstep t, hown]; simp
  exact hwinτ π h0 hplay hconfτ (hwinσ π h0 hplay hconfσ)

/-! ### Attractor and Zielonka Positional Determinacy -/

private def attrStep {n : ℕ} (G : FinParityGame n) (U : Finset (Fin n)) (p : Bool)
    (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ U.filter fun v =>
    (G.ownerEven v = p ∧ ∃ u ∈ S, G.edge v u = true) ∨
    (G.ownerEven v ≠ p ∧ ∀ u ∈ U, G.edge v u = true → u ∈ S)

private def attrIter {n : ℕ} (G : FinParityGame n) (U : Finset (Fin n)) (p : Bool)
    (X : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => X
  | k + 1 => attrStep G U p (attrIter G U p X k)

private def attr {n : ℕ} (G : FinParityGame n) (U : Finset (Fin n)) (p : Bool)
    (X : Finset (Fin n)) : Finset (Fin n) :=
  attrIter G U p X U.card

private theorem attrIter_subset_succ {n : ℕ} (G : FinParityGame n) (U : Finset (Fin n)) (p : Bool)
    (X : Finset (Fin n)) (k : ℕ) :
    attrIter G U p X k ⊆ attrIter G U p X (k + 1) := by
  exact Finset.subset_union_left

private theorem attrIter_mono {n : ℕ} (G : FinParityGame n) (U : Finset (Fin n)) (p : Bool)
    (X : Finset (Fin n)) {a b : ℕ} (h : a ≤ b) :
    attrIter G U p X a ⊆ attrIter G U p X b := by
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; exact Finset.Subset.refl _
    · exact (ih (by omega)).trans (attrIter_subset_succ G U p X b)

private theorem attrIter_subset_U {n : ℕ} (G : FinParityGame n) (U : Finset (Fin n)) (p : Bool)
    {X : Finset (Fin n)} (hXU : X ⊆ U) (k : ℕ) :
    attrIter G U p X k ⊆ U := by
  induction k with
  | zero => exact hXU
  | succ k ih =>
    intro v hv
    simp only [attrIter, attrStep, Finset.mem_union, Finset.mem_filter] at hv
    rcases hv with h1 | ⟨h2, _⟩
    · exact ih h1
    · exact h2

private theorem attr_fixpoint {n : ℕ} (G : FinParityGame n) (U : Finset (Fin n)) (p : Bool)
    {X : Finset (Fin n)} (hXU : X ⊆ U) :
    attrStep G U p (attr G U p X) = attr G U p X := by
  by_contra hne
  have hstrict : ∀ k ≤ U.card, (attrIter G U p X k).card < (attrIter G U p X (k + 1)).card := by
    intro k hk
    have hneq : attrIter G U p X k ≠ attrIter G U p X (k + 1) := by
      intro heq
      have hconst : ∀ m ≥ k, attrIter G U p X m = attrIter G U p X k := by
        intro m hm
        induction m with
        | zero => rw [show k = 0 by omega]
        | succ m ih =>
          by_cases hmk : m + 1 = k
          · rw [hmk]
          · change attrStep G U p (attrIter G U p X m) = attrIter G U p X k
            rw [ih (by omega)]
            exact heq.symm
      apply hne
      change attrIter G U p X (U.card + 1) = attrIter G U p X U.card
      rw [hconst (U.card + 1) (by omega), hconst U.card hk]
    exact Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨attrIter_subset_succ G U p X k, hneq⟩)
  have hge : ∀ k ≤ U.card + 1, k ≤ (attrIter G U p X k).card := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstrict k (by omega)
      omega
  have hbig := hge (U.card + 1) le_rfl
  have hle : (attrIter G U p X (U.card + 1)).card ≤ U.card :=
    Finset.card_le_card (attrIter_subset_U G U p hXU (U.card + 1))
  omega

/-- Subgame winning-region partition with positional winning strategies. -/
private theorem zielonka_subgame {n : ℕ} (G : FinParityGame n) :
    ∀ m (U : Finset (Fin n)), U.card ≤ m →
      (∀ v ∈ U, ∃ u ∈ U, G.edge v u = true) →
      ∃ (W₀ W₁ : Finset (Fin n)) (σ τ : Fin n → Fin n),
        W₀ ∪ W₁ = U ∧ Disjoint W₀ W₁ ∧
        (∀ v ∈ W₀, G.ownerEven v = true → σ v ∈ W₀ ∧ G.edge v (σ v) = true) ∧
        (∀ v ∈ W₀, G.ownerEven v = false → ∀ u ∈ U, G.edge v u = true → u ∈ W₀) ∧
        (∀ v ∈ W₁, G.ownerEven v = false → τ v ∈ W₁ ∧ G.edge v (τ v) = true) ∧
        (∀ v ∈ W₁, G.ownerEven v = true → ∀ u ∈ U, G.edge v u = true → u ∈ W₁) ∧
        (∀ v ∈ W₀, ∀ π, π 0 = v → (∀ t, π t ∈ U) → G.IsPlay π →
          (∀ t, G.ownerEven (π t) = true → π (t + 1) = σ (π t)) → G.EvenWinsPlay π) ∧
        (∀ v ∈ W₁, ∀ π, π 0 = v → (∀ t, π t ∈ U) → G.IsPlay π →
          (∀ t, G.ownerEven (π t) = false → π (t + 1) = τ (π t)) → ¬ G.EvenWinsPlay π) := by
  classical
  intro m
  induction m with
  | zero =>
    intro U hcard _
    have hU : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hU
    exact ⟨∅, ∅, id, id, by simp, Finset.disjoint_empty_left _,
      fun _ h => by simp at h, fun _ h => by simp at h,
      fun _ h => by simp at h, fun _ h => by simp at h,
      fun _ h => by simp at h, fun _ h => by simp at h⟩
  | succ m ih =>
    intro U hcard hser
    by_cases hUemp : U = ∅
    · subst hUemp
      exact ⟨∅, ∅, id, id, by simp, Finset.disjoint_empty_left _,
        fun _ h => by simp at h, fun _ h => by simp at h,
        fun _ h => by simp at h, fun _ h => by simp at h,
        fun _ h => by simp at h, fun _ h => by simp at h⟩
    have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hUemp
    -- Helper: build positional attractor strategy forcing plays from `attr G U p X` into `X`
    have hattr_strat : ∀ (p : Bool) (X : Finset (Fin n)), X ⊆ U →
        ∃ (f : Fin n → Fin n) (rank : Fin n → ℕ),
          (∀ v ∈ attr G U p X \ X, G.ownerEven v = p →
            f v ∈ attr G U p X ∧ G.edge v (f v) = true ∧ rank (f v) < rank v) ∧
          (∀ v ∈ attr G U p X \ X, G.ownerEven v ≠ p →
            ∀ u ∈ U, G.edge v u = true → u ∈ attr G U p X ∧ rank u < rank v) ∧
          (∀ v ∈ U \ attr G U p X, G.ownerEven v = p →
            ∀ u ∈ U, G.edge v u = true → u ∈ U \ attr G U p X) ∧
          (∀ v ∈ U \ attr G U p X, ∃ u ∈ U \ attr G U p X, G.edge v u = true) := by
      intro p X hXU
      have hex_k : ∀ v ∈ attr G U p X, ∃ k ≤ U.card, v ∈ attrIter G U p X k :=
        fun v hv => ⟨U.card, le_rfl, hv⟩
      let rank : Fin n → ℕ := fun v =>
        if h : v ∈ attr G U p X then Nat.find (hex_k v h) else 0
      have hrank_mem : ∀ v (hv : v ∈ attr G U p X), v ∈ attrIter G U p X (rank v) := by
        intro v hv
        simp only [rank, hv, ↓reduceDIte]
        exact (Nat.find_spec (hex_k v hv)).2
      have hrank_le : ∀ v (hv : v ∈ attr G U p X) k, k ≤ U.card → v ∈ attrIter G U p X k →
          rank v ≤ k := by
        intro v hv k hk hmem
        simp only [rank, hv, ↓reduceDIte]
        exact Nat.find_min' (hex_k v hv) ⟨hk, hmem⟩
      have hrank_pos : ∀ v (hv : v ∈ attr G U p X \ X), 0 < rank v := by
        intro v hv
        rw [Finset.mem_sdiff] at hv
        by_contra h0
        have hr0 : rank v = 0 := by omega
        have hm := hrank_mem v hv.1
        rw [hr0] at hm
        exact hv.2 hm
      have hrank_step : ∀ v (hv : v ∈ attr G U p X \ X),
          (G.ownerEven v = p ∧ ∃ u ∈ attrIter G U p X (rank v - 1), G.edge v u = true) ∨
          (G.ownerEven v ≠ p ∧ ∀ u ∈ U, G.edge v u = true → u ∈ attrIter G U p X (rank v - 1)) := by
        intro v hv
        have hpos := hrank_pos v hv
        rw [Finset.mem_sdiff] at hv
        have hmem := hrank_mem v hv.1
        have hprev_not : v ∉ attrIter G U p X (rank v - 1) := by
          intro hprev
          have hle_c : rank v ≤ U.card := by
            simp only [rank, hv.1, ↓reduceDIte]
            exact (Nat.find_spec (hex_k v hv.1)).1
          have hle := hrank_le v hv.1 (rank v - 1) (by omega) hprev
          omega
        have hreq : rank v = (rank v - 1) + 1 := by omega
        rw [hreq] at hmem
        simp only [attrIter, attrStep, Finset.mem_union, Finset.mem_filter] at hmem
        rcases hmem with h1 | ⟨_, h2⟩
        · exact (hprev_not h1).elim
        · exact h2
      let f : Fin n → Fin n := fun v =>
        if h : v ∈ attr G U p X \ X ∧ G.ownerEven v = p then
          Classical.choose ((hrank_step v h.1).resolve_right (fun hc => hc.1 h.2)).2
        else v
      refine ⟨f, rank, ?_, ?_, ?_, ?_⟩
      · intro v hv hown
        have hstep := (hrank_step v hv).resolve_right (fun hc => hc.1 hown)
        have hspec := Classical.choose_spec hstep.2
        have hfeq : f v = Classical.choose hstep.2 := by
          dsimp only [f]
          split_ifs with hc
          · rfl
          · exact (hc ⟨hv, hown⟩).elim
        rw [hfeq]
        have hpos := hrank_pos v hv
        have hle_c : rank v ≤ U.card := by
          rw [Finset.mem_sdiff] at hv
          simp only [rank, hv.1, ↓reduceDIte]
          exact (Nat.find_spec (hex_k v hv.1)).1
        have hu_attr : Classical.choose hstep.2 ∈ attr G U p X :=
          attrIter_mono G U p X (by omega) hspec.1
        have hu_rk : rank (Classical.choose hstep.2) ≤ rank v - 1 :=
          hrank_le _ hu_attr (rank v - 1) (by omega) hspec.1
        exact ⟨hu_attr, hspec.2, by omega⟩
      · intro v hv hown u huU hedge
        have hstep := (hrank_step v hv).resolve_left (fun hc => hown hc.1)
        have hu_prev := hstep.2 u huU hedge
        have hpos := hrank_pos v hv
        have hle_c : rank v ≤ U.card := by
          rw [Finset.mem_sdiff] at hv
          simp only [rank, hv.1, ↓reduceDIte]
          exact (Nat.find_spec (hex_k v hv.1)).1
        have hu_attr : u ∈ attr G U p X := attrIter_mono G U p X (by omega) hu_prev
        have hu_rk : rank u ≤ rank v - 1 := hrank_le u hu_attr (rank v - 1) (by omega) hu_prev
        exact ⟨hu_attr, by omega⟩
      · intro v hv hown u huU hedge
        rw [Finset.mem_sdiff] at hv ⊢
        refine ⟨huU, fun huA => hv.2 ?_⟩
        rw [← attr_fixpoint G U p hXU]
        simp only [attrStep, Finset.mem_union, Finset.mem_filter]
        exact Or.inr ⟨hv.1, Or.inl ⟨hown, u, huA, hedge⟩⟩
      · intro v hv
        rw [Finset.mem_sdiff] at hv
        by_cases hown : G.ownerEven v = p
        · obtain ⟨u, huU, hedge⟩ := hser v hv.1
          refine ⟨u, Finset.mem_sdiff.mpr ⟨huU, fun huA => hv.2 ?_⟩, hedge⟩
          rw [← attr_fixpoint G U p hXU]
          simp only [attrStep, Finset.mem_union, Finset.mem_filter]
          exact Or.inr ⟨hv.1, Or.inl ⟨hown, u, huA, hedge⟩⟩
        · by_contra hnone
          push Not at hnone
          apply hv.2
          rw [← attr_fixpoint G U p hXU]
          simp only [attrStep, Finset.mem_union, Finset.mem_filter]
          refine Or.inr ⟨hv.1, Or.inr ⟨hown, fun u huU hedge => ?_⟩⟩
          by_contra huA
          exact hnone u (Finset.mem_sdiff.mpr ⟨huU, huA⟩) hedge
    -- Minimum priority `d` in `U`, and its parity owner `p`
    let d := U.inf' hUne G.prio
    have hd_le : ∀ v ∈ U, d ≤ G.prio v := fun v hv => Finset.inf'_le G.prio hv
    obtain ⟨v_min, hv_minU, hv_min_eq⟩ := Finset.exists_mem_eq_inf' hUne G.prio
    let p : Bool := (d % 2 == 0)
    let M : Finset (Fin n) := U.filter (fun v => G.prio v = d)
    have hMU : M ⊆ U := Finset.filter_subset _ U
    have hMne : M.Nonempty := ⟨v_min, Finset.mem_filter.mpr ⟨hv_minU, hv_min_eq.symm⟩⟩
    let A := attr G U p M
    have hMA : M ⊆ A := attrIter_mono G U p M (Nat.zero_le _)
    have hAU : A ⊆ U := attrIter_subset_U G U p hMU U.card
    have hAne : A.Nonempty := hMne.mono hMA
    obtain ⟨fA, rkA, hfA_p, hfA_opp, hUA_trap, hUA_ser⟩ := hattr_strat p M hMU
    let U' := U \ A
    have hU'card : U'.card ≤ m := by
      have h1 := Finset.card_sdiff_add_card_eq_card hAU
      have h2 : 0 < A.card := Finset.card_pos.mpr hAne
      dsimp only [U']
      omega
    obtain ⟨W₀', W₁', σ', τ', hW'u, hW'd, hσ'0, hτ'0, hσ'1, hτ'1, hwin0', hwin1'⟩ :=
      ih U' hU'card hUA_ser
    -- Helper: if a play stays in `U` and visits `M` infinitely often, player `p` wins it
    have hwin_M_inf : ∀ π, (∀ t, π t ∈ U) → (∀ N, ∃ t ≥ N, π t ∈ M) → G.PlayerWinsPlay p π := by
      intro π hπU hMinf
      have hd_inf : ∀ N, ∃ t ≥ N, G.prio (π t) = d := by
        intro N
        obtain ⟨t, ht, hM⟩ := hMinf N
        exact ⟨t, ht, (Finset.mem_filter.mp hM).2⟩
      have hd_ev : ∃ N, ∀ t ≥ N, d ≤ G.prio (π t) := ⟨0, fun t _ => hd_le (π t) (hπU t)⟩
      dsimp only [FinParityGame.PlayerWinsPlay]
      cases hp : p
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hd_odd : d % 2 = 1 := by
          dsimp only [p] at hp; rw [beq_eq_false_iff_ne] at hp; omega
        exact (not_parityAccepts_iff (fun t => G.prio_lt (π t))).mpr
          ⟨d, by dsimp only [d]; rw [hv_min_eq]; exact G.prio_lt v_min, hd_odd, hd_inf, hd_ev⟩
      · simp only [↓reduceIte]
        have hd_even : d % 2 = 0 := by
          dsimp only [p] at hp; exact beq_iff_eq.mp hp
        exact (parityAccepts_iff _).mpr ⟨d, hd_even, hd_inf, hd_ev⟩
    -- Split by whether `p` is Even (`true`) or Odd (`false`)
    cases hp : p with
    | true =>
      -- `d` is even, `p = true` (Even)
      by_cases hW1' : W₁' = ∅
      · -- Case 1 (Even): Even wins ALL of `U`!
        have hW0'U' : W₀' = U' := by rw [← hW'u, hW1', Finset.union_empty]
        let σ : Fin n → Fin n := fun v =>
          if v ∈ U' then σ' v
          else if v ∈ A \ M then fA v
          else if hv : v ∈ U then Classical.choose (hser v hv) else v
        refine ⟨U, ∅, σ, id, by simp, Finset.disjoint_empty_right _, ?_, ?_,
          fun _ h => by simp at h, fun _ h => by simp at h, ?_, fun _ h => by simp at h⟩
        · intro v hvU hown
          by_cases hvU' : v ∈ U'
          · simp only [σ, hvU', ↓reduceIte]
            have hv0 : v ∈ W₀' := by rwa [hW0'U']
            obtain ⟨h1, h2⟩ := hσ'0 v hv0 hown
            exact ⟨Finset.mem_sdiff.mp (hW0'U' ▸ h1) |>.1, h2⟩
          · by_cases hvAM : v ∈ A \ M
            · simp only [σ, hvU', hvAM, ↓reduceIte]
              obtain ⟨h1, h2, _⟩ := hfA_p v hvAM (by rw [hp]; exact hown)
              exact ⟨hAU h1, h2⟩
            · simp only [σ, hvU', hvAM, hvU, ↓reduceIte, ↓reduceDIte]
              exact Classical.choose_spec (hser v hvU)
        · intro _ _ _ u huU _; exact huU
        · intro v _ π _ hπU hplay hconf
          by_cases hMinf : ∀ N, ∃ t ≥ N, π t ∈ M
          · have hw := hwin_M_inf π hπU hMinf
            simpa [FinParityGame.PlayerWinsPlay, hp] using hw
          · push Not at hMinf
            obtain ⟨N, hN⟩ := hMinf
            -- After time `N`, `π` never visits `M`, so once in `A \ M` its rank strictly drops!
            have hstayU' : ∀ t ≥ N, π t ∈ U' := by
              intro t ht
              by_contra hnot
              have hA : π t ∈ A := by
                have := hπU t
                by_contra hnotA; exact hnot (Finset.mem_sdiff.mpr ⟨this, hnotA⟩)
              have hdrop : ∀ k, π (t + k) ∈ A \ M ∧
                  ∀ j ≤ k, rkA (π (t + k)) + j ≤ rkA (π (t + (k - j))) := by
                intro k
                induction k with
                | zero => exact ⟨Finset.mem_sdiff.mpr ⟨hA, hN t ht⟩, fun j hj => by
                    rw [show j = 0 by omega]; simp⟩
                | succ k ihk =>
                  have hAM : π (t + k) ∈ A \ M := ihk.1
                  have hnotU'k : π (t + k) ∉ U' := fun h =>
                    (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp hAM).1
                  have hstepA : π (t + k + 1) ∈ A ∧ rkA (π (t + k + 1)) < rkA (π (t + k)) := by
                    by_cases hown : G.ownerEven (π (t + k)) = true
                    · have hst := hconf (t + k) hown
                      simp only [σ, hnotU'k, hAM, ↓reduceIte] at hst
                      rw [hst]
                      obtain ⟨h1, _, h3⟩ := hfA_p _ hAM (by rw [hp]; exact hown)
                      exact ⟨h1, h3⟩
                    · have hown' : G.ownerEven (π (t + k)) ≠ p := by rw [hp]; exact hown
                      exact hfA_opp _ hAM hown' (π (t + k + 1)) (hπU _) (hplay _)
                  refine ⟨Finset.mem_sdiff.mpr
                    ⟨by simpa [Nat.add_assoc] using hstepA.1, hN (t + (k + 1)) (by omega)⟩, ?_⟩
                  intro j hj
                  by_cases hj0 : j = 0
                  · subst hj0; simp
                  · have hprev := ihk.2 (j - 1) (by omega)
                    have hsub : k + 1 - j = k - (j - 1) := by omega
                    rw [hsub, show t + (k + 1) = t + k + 1 by omega]
                    omega
              have hcontra := (hdrop (rkA (π t) + 1)).2 (rkA (π t) + 1) le_rfl
              simp only [Nat.sub_self, Nat.add_zero] at hcontra
              omega
            -- Shift play by `N`: `π' k = π (k + N)` stays in `U'` and obeys `σ'`!
            let π' : ℕ → Fin n := fun k => π (k + N)
            have hπ'0 : π' 0 ∈ W₀' := by rw [hW0'U']; simpa [π'] using hstayU' N le_rfl
            have hπ'U' : ∀ k, π' k ∈ U' := fun k => hstayU' (k + N) (by omega)
            have hπ'play : G.IsPlay π' := fun k => by
              simpa [π', show k + 1 + N = k + N + 1 by omega] using hplay (k + N)
            have hπ'conf : ∀ k, G.ownerEven (π' k) = true → π' (k + 1) = σ' (π' k) := by
              intro k hown
              have hc := hconf (k + N) hown
              simp only [σ, hstayU' (k + N) (by omega), ↓reduceIte] at hc
              dsimp only [π']
              rw [show k + 1 + N = k + N + 1 by omega]
              exact hc
            have hwin' := hwin0' (π' 0) hπ'0 π' rfl hπ'U' hπ'play hπ'conf
            exact (parityAccepts_shift_iff (fun t => G.prio (π t)) N).mp hwin'
      · -- Case 2 (Even): `W₁' ≠ ∅`; Odd attracts `W₁'` into `B` and we recurse on `U \ B`
        have hW1'ne : W₁'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW1'
        have hW1'U : W₁' ⊆ U := by
          intro v hv; exact (Finset.mem_sdiff.mp (hW'u ▸ Finset.mem_union_right W₀' hv)).1
        let B := attr G U false W₁'
        have hW1'B : W₁' ⊆ B := attrIter_mono G U false W₁' (Nat.zero_le _)
        have hBU : B ⊆ U := attrIter_subset_U G U false hW1'U U.card
        have hBne : B.Nonempty := hW1'ne.mono hW1'B
        obtain ⟨fB, rkB, hfB_odd, hfB_even, hUB_trap, hUB_ser⟩ := hattr_strat false W₁' hW1'U
        let U'' := U \ B
        have hU''card : U''.card ≤ m := by
          have h1 := Finset.card_sdiff_add_card_eq_card hBU
          have h2 : 0 < B.card := Finset.card_pos.mpr hBne
          dsimp only [U'']
          omega
        obtain ⟨W₀'', W₁'', σ'', τ'', hW''u, hW''d, hσ''0, hτ''0, hσ''1, hτ''1, hwin0'', hwin1''⟩ :=
          ih U'' hU''card hUB_ser
        let W₀ := W₀''
        let W₁ := B ∪ W₁''
        let τ : Fin n → Fin n := fun v =>
          if v ∈ W₁' then τ' v
          else if v ∈ B \ W₁' then fB v
          else τ'' v
        have hW₀U'' : W₀'' ⊆ U'' := by
          intro v hv; rw [← hW''u]; exact Finset.mem_union_left _ hv
        have hW₁''U'' : W₁'' ⊆ U'' := by
          intro v hv; rw [← hW''u]; exact Finset.mem_union_right _ hv
        have hW1'_closed_even : ∀ v ∈ W₁', G.ownerEven v = true →
            ∀ u ∈ U, G.edge v u = true → u ∈ W₁' := by
          intro v hv hown u huU hedge
          have hvU' : v ∈ U' := hW'u ▸ Finset.mem_union_right _ hv
          have huU' : u ∈ U' := hUA_trap v hvU' (by rw [hp]; exact hown) u huU hedge
          exact hτ'1 v hv hown u huU' hedge
        refine ⟨W₀, W₁, σ'', τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · ext v
          simp only [W₀, W₁, Finset.mem_union]
          constructor
          · rintro (h0 | hB | h1)
            · exact (Finset.mem_sdiff.mp (hW₀U'' h0)).1
            · exact hBU hB
            · exact (Finset.mem_sdiff.mp (hW₁''U'' h1)).1
          · intro hvU
            by_cases hvB : v ∈ B
            · exact Or.inr (Or.inl hvB)
            · have hvU'' : v ∈ U'' := Finset.mem_sdiff.mpr ⟨hvU, hvB⟩
              rw [← hW''u, Finset.mem_union] at hvU''
              rcases hvU'' with h0 | h1
              · exact Or.inl h0
              · exact Or.inr (Or.inr h1)
        · rw [Finset.disjoint_left]
          intro v hv0 hv1
          have hvU'' := hW₀U'' hv0
          simp only [W₁, Finset.mem_union] at hv1
          rcases hv1 with hvB | hv1''
          · exact (Finset.mem_sdiff.mp hvU'').2 hvB
          · exact Finset.disjoint_left.mp hW''d hv0 hv1''
        · exact hσ''0
        · intro v hv0 hown u huU hedge
          have hvU'' := hW₀U'' hv0
          have huU'' := hUB_trap v hvU'' hown u huU hedge
          exact hτ''0 v hv0 hown u huU'' hedge
        · intro v hv1 hown
          simp only [W₁, Finset.mem_union] at hv1
          by_cases hvW1' : v ∈ W₁'
          · simp only [τ, hvW1', ↓reduceIte]
            obtain ⟨h1, h2⟩ := hσ'1 v hvW1' hown
            exact ⟨Finset.mem_union_left _ (hW1'B h1), h2⟩
          · by_cases hvB : v ∈ B
            · have hvBM : v ∈ B \ W₁' := Finset.mem_sdiff.mpr ⟨hvB, hvW1'⟩
              simp only [τ, hvW1', hvBM, ↓reduceIte]
              obtain ⟨h1, h2, _⟩ := hfB_odd v hvBM hown
              exact ⟨Finset.mem_union_left _ h1, h2⟩
            · have hv1'' : v ∈ W₁'' := hv1.resolve_left hvB
              have hvBM : v ∉ B \ W₁' := fun h => hvB (Finset.mem_sdiff.mp h).1
              simp only [τ, hvW1', hvBM, ↓reduceIte]
              obtain ⟨h1, h2⟩ := hσ''1 v hv1'' hown
              exact ⟨Finset.mem_union_right _ h1, h2⟩
        · intro v hv1 hown u huU hedge
          simp only [W₁, Finset.mem_union] at hv1 ⊢
          by_cases hvW1' : v ∈ W₁'
          · exact Or.inl (hW1'B (hW1'_closed_even v hvW1' hown u huU hedge))
          · by_cases hvB : v ∈ B
            · have hvBM : v ∈ B \ W₁' := Finset.mem_sdiff.mpr ⟨hvB, hvW1'⟩
              exact Or.inl (hfB_even v hvBM (by simp [hown]) u huU hedge).1
            · have hv1'' : v ∈ W₁'' := hv1.resolve_left hvB
              by_cases huB : u ∈ B
              · exact Or.inl huB
              · exact Or.inr (hτ''1 v hv1'' hown u (Finset.mem_sdiff.mpr ⟨huU, huB⟩) hedge)
        · intro v hv0 π h0 hπU hplay hconf
          have hstayW0 : ∀ t, π t ∈ W₀'' := by
            intro t
            induction t with
            | zero => rw [h0]; exact hv0
            | succ t iht =>
              by_cases hown : G.ownerEven (π t) = true
              · rw [hconf t hown]; exact (hσ''0 (π t) iht hown).1
              · have hown' : G.ownerEven (π t) = false := Bool.eq_false_iff.mpr hown
                have huU'' := hUB_trap (π t) (hW₀U'' iht) hown' (π (t + 1)) (hπU _) (hplay t)
                exact hτ''0 (π t) iht hown' (π (t + 1)) huU'' (hplay t)
          exact hwin0'' v hv0 π h0 (fun t => hW₀U'' (hstayW0 t)) hplay hconf
        · intro v hv1 π h0 hπU hplay hconf
          by_cases hevB : ∃ t, π t ∈ B
          · obtain ⟨t₀, ht₀B⟩ := hevB
            have hreachW1' : ∃ t₁ ≥ t₀, π t₁ ∈ W₁' := by
              suffices haux : ∀ r t, t ≥ t₀ → π t ∈ B → rkB (π t) = r → ∃ t₁ ≥ t, π t₁ ∈ W₁' by
                exact haux (rkB (π t₀)) t₀ le_rfl ht₀B rfl
              intro r
              induction r using Nat.strong_induction_on with
              | ind r ihr =>
                intro t ht hB hrk
                by_cases hW : π t ∈ W₁'
                · exact ⟨t, le_rfl, hW⟩
                · have hBM : π t ∈ B \ W₁' := Finset.mem_sdiff.mpr ⟨hB, hW⟩
                  have hnext : π (t + 1) ∈ B ∧ rkB (π (t + 1)) < r := by
                    by_cases hown : G.ownerEven (π t) = false
                    · have hst := hconf t hown
                      simp only [τ, hW, hBM, ↓reduceIte] at hst
                      rw [hst]
                      obtain ⟨h1, _, h3⟩ := hfB_odd _ hBM hown
                      exact ⟨h1, by omega⟩
                    · obtain ⟨h1, h2⟩ := hfB_even _ hBM hown (π (t + 1)) (hπU _) (hplay t)
                      exact ⟨h1, by omega⟩
                  obtain ⟨t₁, ht₁, hW₁⟩ := ihr (rkB (π (t + 1))) hnext.2 (t + 1) (by omega)
                    hnext.1 rfl
                  exact ⟨t₁, by omega, hW₁⟩
            obtain ⟨t₁, _, ht₁W1'⟩ := hreachW1'
            have hstayW1' : ∀ k, π (k + t₁) ∈ W₁' := by
              intro k
              induction k with
              | zero => simpa using ht₁W1'
              | succ k ihk =>
                by_cases hown : G.ownerEven (π (k + t₁)) = false
                · have hst := hconf (k + t₁) hown
                  simp only [τ, ihk, ↓reduceIte] at hst
                  have hidx : k + 1 + t₁ = k + t₁ + 1 := by omega
                  rw [hidx, hst]
                  exact (hσ'1 _ ihk hown).1
                · have hown' : G.ownerEven (π (k + t₁)) = true :=
                    Bool.eq_true_of_not_eq_false hown
                  have hidx : k + 1 + t₁ = k + t₁ + 1 := by omega
                  rw [hidx]
                  exact hW1'_closed_even _ ihk hown' _ (hπU _) (hplay _)
            let π' : ℕ → Fin n := fun k => π (k + t₁)
            have hπ'0 : π' 0 = π t₁ := by simp [π']
            have hπ'U' : ∀ k, π' k ∈ U' := fun k => hW'u ▸ Finset.mem_union_right _ (hstayW1' k)
            have hπ'play : G.IsPlay π' := fun k => by
              simpa [π', show k + 1 + t₁ = k + t₁ + 1 by omega] using hplay (k + t₁)
            have hπ'conf : ∀ k, G.ownerEven (π' k) = false → π' (k + 1) = τ' (π' k) := by
              intro k hown
              have hc := hconf (k + t₁) hown
              simp only [τ, hstayW1' k, ↓reduceIte] at hc
              have hidx : k + 1 + t₁ = k + t₁ + 1 := by omega
              dsimp only [π']; rw [hidx]; exact hc
            have hlos := hwin1' (π t₁) ht₁W1' π' hπ'0 hπ'U' hπ'play hπ'conf
            intro hev
            exact hlos ((parityAccepts_shift_iff (fun t => G.prio (π t)) t₁).mpr hev)
          · push Not at hevB
            have hv1'' : v ∈ W₁'' := by
              simp only [W₁, Finset.mem_union] at hv1
              exact hv1.resolve_left (by rw [← h0]; exact hevB 0)
            have hπU'' : ∀ t, π t ∈ U'' := fun t => Finset.mem_sdiff.mpr ⟨hπU t, hevB t⟩
            have hconf'' : ∀ t, G.ownerEven (π t) = false → π (t + 1) = τ'' (π t) := by
              intro t hown
              have hc := hconf t hown
              have hnB : π t ∉ B := hevB t
              have hnW1' : π t ∉ W₁' := fun h => hnB (hW1'B h)
              have hnBM : π t ∉ B \ W₁' := fun h => hnB (Finset.mem_sdiff.mp h).1
              simp only [τ, hnW1', hnBM, ↓reduceIte] at hc
              exact hc
            exact hwin1'' v hv1'' π h0 hπU'' hplay hconf''
    | false =>
      -- Symmetric case: `d` is odd, `p = false` (Odd)
      by_cases hW0' : W₀' = ∅
      · -- Case 1 (Odd): Odd wins ALL of `U`!
        have hW1'U' : W₁' = U' := by rw [← hW'u, hW0', Finset.empty_union]
        let τ : Fin n → Fin n := fun v =>
          if v ∈ U' then τ' v
          else if v ∈ A \ M then fA v
          else if hv : v ∈ U then Classical.choose (hser v hv) else v
        refine ⟨∅, U, id, τ, by simp, Finset.disjoint_empty_left _,
          fun _ h => by simp at h, fun _ h => by simp at h, ?_, ?_,
          fun _ h => by simp at h, ?_⟩
        · intro v hvU hown
          by_cases hvU' : v ∈ U'
          · simp only [τ, hvU', ↓reduceIte]
            have hv1 : v ∈ W₁' := by rwa [hW1'U']
            obtain ⟨h1, h2⟩ := hσ'1 v hv1 hown
            exact ⟨Finset.mem_sdiff.mp (hW1'U' ▸ h1) |>.1, h2⟩
          · by_cases hvAM : v ∈ A \ M
            · simp only [τ, hvU', hvAM, ↓reduceIte]
              obtain ⟨h1, h2, _⟩ := hfA_p v hvAM (by rw [hp]; exact hown)
              exact ⟨hAU h1, h2⟩
            · simp only [τ, hvU', hvAM, hvU, ↓reduceIte, ↓reduceDIte]
              exact Classical.choose_spec (hser v hvU)
        · intro _ _ _ u huU _; exact huU
        · intro v _ π _ hπU hplay hconf
          by_cases hMinf : ∀ N, ∃ t ≥ N, π t ∈ M
          · have hw := hwin_M_inf π hπU hMinf
            simpa [FinParityGame.PlayerWinsPlay, hp] using hw
          · push Not at hMinf
            obtain ⟨N, hN⟩ := hMinf
            have hstayU' : ∀ t ≥ N, π t ∈ U' := by
              intro t ht
              by_contra hnot
              have hA : π t ∈ A := by
                have := hπU t
                by_contra hnotA; exact hnot (Finset.mem_sdiff.mpr ⟨this, hnotA⟩)
              have hdrop : ∀ k, π (t + k) ∈ A \ M ∧
                  ∀ j ≤ k, rkA (π (t + k)) + j ≤ rkA (π (t + (k - j))) := by
                intro k
                induction k with
                | zero => exact ⟨Finset.mem_sdiff.mpr ⟨hA, hN t ht⟩, fun j hj => by
                    rw [show j = 0 by omega]; simp⟩
                | succ k ihk =>
                  have hAM : π (t + k) ∈ A \ M := ihk.1
                  have hnotU'k : π (t + k) ∉ U' := fun h =>
                    (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp hAM).1
                  have hstepA : π (t + k + 1) ∈ A ∧ rkA (π (t + k + 1)) < rkA (π (t + k)) := by
                    by_cases hown : G.ownerEven (π (t + k)) = false
                    · have hst := hconf (t + k) hown
                      simp only [τ, hnotU'k, hAM, ↓reduceIte] at hst
                      rw [hst]
                      obtain ⟨h1, _, h3⟩ := hfA_p _ hAM (by rw [hp]; exact hown)
                      exact ⟨h1, h3⟩
                    · have hown' : G.ownerEven (π (t + k)) ≠ p := by rw [hp]; exact hown
                      exact hfA_opp _ hAM hown' (π (t + k + 1)) (hπU _) (hplay _)
                  refine ⟨Finset.mem_sdiff.mpr
                    ⟨by simpa [Nat.add_assoc] using hstepA.1, hN (t + (k + 1)) (by omega)⟩, ?_⟩
                  intro j hj
                  by_cases hj0 : j = 0
                  · subst hj0; simp
                  · have hprev := ihk.2 (j - 1) (by omega)
                    have hsub : k + 1 - j = k - (j - 1) := by omega
                    rw [hsub, show t + (k + 1) = t + k + 1 by omega]
                    omega
              have hcontra := (hdrop (rkA (π t) + 1)).2 (rkA (π t) + 1) le_rfl
              simp only [Nat.sub_self, Nat.add_zero] at hcontra
              omega
            let π' : ℕ → Fin n := fun k => π (k + N)
            have hπ'0 : π' 0 ∈ W₁' := by rw [hW1'U']; simpa [π'] using hstayU' N le_rfl
            have hπ'U' : ∀ k, π' k ∈ U' := fun k => hstayU' (k + N) (by omega)
            have hπ'play : G.IsPlay π' := fun k => by
              simpa [π', show k + 1 + N = k + N + 1 by omega] using hplay (k + N)
            have hπ'conf : ∀ k, G.ownerEven (π' k) = false → π' (k + 1) = τ' (π' k) := by
              intro k hown
              have hc := hconf (k + N) hown
              simp only [τ, hstayU' (k + N) (by omega), ↓reduceIte] at hc
              dsimp only [π']
              rw [show k + 1 + N = k + N + 1 by omega]
              exact hc
            have hlos := hwin1' (π' 0) hπ'0 π' rfl hπ'U' hπ'play hπ'conf
            intro hev
            exact hlos ((parityAccepts_shift_iff (fun t => G.prio (π t)) N).mpr hev)
      · -- Case 2 (Odd): `W₀' ≠ ∅`; Even attracts `W₀'` into `B` and we recurse on `U \ B`
        have hW0'ne : W₀'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW0'
        have hW0'U : W₀' ⊆ U := by
          intro v hv; exact (Finset.mem_sdiff.mp (hW'u ▸ Finset.mem_union_left W₁' hv)).1
        let B := attr G U true W₀'
        have hW0'B : W₀' ⊆ B := attrIter_mono G U true W₀' (Nat.zero_le _)
        have hBU : B ⊆ U := attrIter_subset_U G U true hW0'U U.card
        have hBne : B.Nonempty := hW0'ne.mono hW0'B
        obtain ⟨fB, rkB, hfB_even, hfB_odd, hUB_trap, hUB_ser⟩ := hattr_strat true W₀' hW0'U
        let U'' := U \ B
        have hU''card : U''.card ≤ m := by
          have h1 := Finset.card_sdiff_add_card_eq_card hBU
          have h2 : 0 < B.card := Finset.card_pos.mpr hBne
          dsimp only [U'']
          omega
        obtain ⟨W₀'', W₁'', σ'', τ'', hW''u, hW''d, hσ''0, hτ''0, hσ''1, hτ''1, hwin0'', hwin1''⟩ :=
          ih U'' hU''card hUB_ser
        let W₀ := B ∪ W₀''
        let W₁ := W₁''
        let σ : Fin n → Fin n := fun v =>
          if v ∈ W₀' then σ' v
          else if v ∈ B \ W₀' then fB v
          else σ'' v
        have hW₀''U'' : W₀'' ⊆ U'' := by
          intro v hv; rw [← hW''u]; exact Finset.mem_union_left _ hv
        have hW₁''U'' : W₁'' ⊆ U'' := by
          intro v hv; rw [← hW''u]; exact Finset.mem_union_right _ hv
        have hW0'_closed_odd : ∀ v ∈ W₀', G.ownerEven v = false →
            ∀ u ∈ U, G.edge v u = true → u ∈ W₀' := by
          intro v hv hown u huU hedge
          have hvU' : v ∈ U' := hW'u ▸ Finset.mem_union_left _ hv
          have huU' : u ∈ U' := hUA_trap v hvU' (by rw [hp]; exact hown) u huU hedge
          exact hτ'0 v hv hown u huU' hedge
        refine ⟨W₀, W₁, σ, τ'', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · ext v
          simp only [W₀, W₁, Finset.mem_union]
          constructor
          · rintro ((hB | h0) | h1)
            · exact hBU hB
            · exact (Finset.mem_sdiff.mp (hW₀''U'' h0)).1
            · exact (Finset.mem_sdiff.mp (hW₁''U'' h1)).1
          · intro hvU
            by_cases hvB : v ∈ B
            · exact Or.inl (Or.inl hvB)
            · have hvU'' : v ∈ U'' := Finset.mem_sdiff.mpr ⟨hvU, hvB⟩
              rw [← hW''u, Finset.mem_union] at hvU''
              rcases hvU'' with h0 | h1
              · exact Or.inl (Or.inr h0)
              · exact Or.inr h1
        · rw [Finset.disjoint_left]
          intro v hv0 hv1
          have hvU'' := hW₁''U'' hv1
          simp only [W₀, Finset.mem_union] at hv0
          rcases hv0 with hvB | hv0''
          · exact (Finset.mem_sdiff.mp hvU'').2 hvB
          · exact Finset.disjoint_left.mp hW''d hv0'' hv1
        · intro v hv0 hown
          simp only [W₀, Finset.mem_union] at hv0
          by_cases hvW0' : v ∈ W₀'
          · simp only [σ, hvW0', ↓reduceIte]
            obtain ⟨h1, h2⟩ := hσ'0 v hvW0' hown
            exact ⟨Finset.mem_union_left _ (hW0'B h1), h2⟩
          · by_cases hvB : v ∈ B
            · have hvBM : v ∈ B \ W₀' := Finset.mem_sdiff.mpr ⟨hvB, hvW0'⟩
              simp only [σ, hvW0', hvBM, ↓reduceIte]
              obtain ⟨h1, h2, _⟩ := hfB_even v hvBM hown
              exact ⟨Finset.mem_union_left _ h1, h2⟩
            · have hv0'' : v ∈ W₀'' := hv0.resolve_left hvB
              have hvBM : v ∉ B \ W₀' := fun h => hvB (Finset.mem_sdiff.mp h).1
              simp only [σ, hvW0', hvBM, ↓reduceIte]
              obtain ⟨h1, h2⟩ := hσ''0 v hv0'' hown
              exact ⟨Finset.mem_union_right _ h1, h2⟩
        · intro v hv0 hown u huU hedge
          simp only [W₀, Finset.mem_union] at hv0 ⊢
          by_cases hvW0' : v ∈ W₀'
          · exact Or.inl (hW0'B (hW0'_closed_odd v hvW0' hown u huU hedge))
          · by_cases hvB : v ∈ B
            · have hvBM : v ∈ B \ W₀' := Finset.mem_sdiff.mpr ⟨hvB, hvW0'⟩
              exact Or.inl (hfB_odd v hvBM (by simp [hown]) u huU hedge).1
            · have hv0'' : v ∈ W₀'' := hv0.resolve_left hvB
              by_cases huB : u ∈ B
              · exact Or.inl huB
              · exact Or.inr (hτ''0 v hv0'' hown u (Finset.mem_sdiff.mpr ⟨huU, huB⟩) hedge)
        · exact hσ''1
        · intro v hv1 hown u huU hedge
          have hvU'' := hW₁''U'' hv1
          have huU'' := hUB_trap v hvU'' hown u huU hedge
          exact hτ''1 v hv1 hown u huU'' hedge
        · intro v hv0 π h0 hπU hplay hconf
          by_cases hevB : ∃ t, π t ∈ B
          · obtain ⟨t₀, ht₀B⟩ := hevB
            have hreachW0' : ∃ t₁ ≥ t₀, π t₁ ∈ W₀' := by
              suffices haux : ∀ r t, t ≥ t₀ → π t ∈ B → rkB (π t) = r → ∃ t₁ ≥ t, π t₁ ∈ W₀' by
                exact haux (rkB (π t₀)) t₀ le_rfl ht₀B rfl
              intro r
              induction r using Nat.strong_induction_on with
              | ind r ihr =>
                intro t ht hB hrk
                by_cases hW : π t ∈ W₀'
                · exact ⟨t, le_rfl, hW⟩
                · have hBM : π t ∈ B \ W₀' := Finset.mem_sdiff.mpr ⟨hB, hW⟩
                  have hnext : π (t + 1) ∈ B ∧ rkB (π (t + 1)) < r := by
                    by_cases hown : G.ownerEven (π t) = true
                    · have hst := hconf t hown
                      simp only [σ, hW, hBM, ↓reduceIte] at hst
                      rw [hst]
                      obtain ⟨h1, _, h3⟩ := hfB_even _ hBM hown
                      exact ⟨h1, by omega⟩
                    · obtain ⟨h1, h2⟩ := hfB_odd _ hBM hown (π (t + 1)) (hπU _) (hplay t)
                      exact ⟨h1, by omega⟩
                  obtain ⟨t₁, ht₁, hW₁⟩ := ihr (rkB (π (t + 1))) hnext.2 (t + 1) (by omega)
                    hnext.1 rfl
                  exact ⟨t₁, by omega, hW₁⟩
            obtain ⟨t₁, _, ht₁W0'⟩ := hreachW0'
            have hstayW0' : ∀ k, π (k + t₁) ∈ W₀' := by
              intro k
              induction k with
              | zero => simpa using ht₁W0'
              | succ k ihk =>
                by_cases hown : G.ownerEven (π (k + t₁)) = true
                · have hst := hconf (k + t₁) hown
                  simp only [σ, ihk, ↓reduceIte] at hst
                  have hidx : k + 1 + t₁ = k + t₁ + 1 := by omega
                  rw [hidx, hst]
                  exact (hσ'0 _ ihk hown).1
                · have hown' : G.ownerEven (π (k + t₁)) = false :=
                    Bool.eq_false_iff.mpr hown
                  have hidx : k + 1 + t₁ = k + t₁ + 1 := by omega
                  rw [hidx]
                  exact hW0'_closed_odd _ ihk hown' _ (hπU _) (hplay _)
            let π' : ℕ → Fin n := fun k => π (k + t₁)
            have hπ'0 : π' 0 = π t₁ := by simp [π']
            have hπ'U' : ∀ k, π' k ∈ U' := fun k => hW'u ▸ Finset.mem_union_left _ (hstayW0' k)
            have hπ'play : G.IsPlay π' := fun k => by
              simpa [π', show k + 1 + t₁ = k + t₁ + 1 by omega] using hplay (k + t₁)
            have hπ'conf : ∀ k, G.ownerEven (π' k) = true → π' (k + 1) = σ' (π' k) := by
              intro k hown
              have hc := hconf (k + t₁) hown
              simp only [σ, hstayW0' k, ↓reduceIte] at hc
              have hidx : k + 1 + t₁ = k + t₁ + 1 := by omega
              dsimp only [π']; rw [hidx]; exact hc
            have hwin' := hwin0' (π t₁) ht₁W0' π' hπ'0 hπ'U' hπ'play hπ'conf
            exact (parityAccepts_shift_iff (fun t => G.prio (π t)) t₁).mp hwin'
          · push Not at hevB
            have hv0'' : v ∈ W₀'' := by
              simp only [W₀, Finset.mem_union] at hv0
              exact hv0.resolve_left (by rw [← h0]; exact hevB 0)
            have hπU'' : ∀ t, π t ∈ U'' := fun t => Finset.mem_sdiff.mpr ⟨hπU t, hevB t⟩
            have hconf'' : ∀ t, G.ownerEven (π t) = true → π (t + 1) = σ'' (π t) := by
              intro t hown
              have hc := hconf t hown
              have hnB : π t ∉ B := hevB t
              have hnW0' : π t ∉ W₀' := fun h => hnB (hW0'B h)
              have hnBM : π t ∉ B \ W₀' := fun h => hnB (Finset.mem_sdiff.mp h).1
              simp only [σ, hnW0', hnBM, ↓reduceIte] at hc
              exact hc
            exact hwin0'' v hv0'' π h0 hπU'' hplay hconf''
        · intro v hv1 π h0 hπU hplay hconf
          have hstayW1 : ∀ t, π t ∈ W₁'' := by
            intro t
            induction t with
            | zero => rw [h0]; exact hv1
            | succ t iht =>
              by_cases hown : G.ownerEven (π t) = false
              · rw [hconf t hown]; exact (hσ''1 (π t) iht hown).1
              · have hown' : G.ownerEven (π t) = true := Bool.eq_true_of_not_eq_false hown
                have huU'' := hUB_trap (π t) (hW₁''U'' iht) hown' (π (t + 1)) (hπU _) (hplay t)
                exact hτ''1 (π t) iht hown' (π (t + 1)) huU'' (hplay t)
          exact hwin1'' v hv1 π h0 (fun t => hW₁''U'' (hstayW1 t)) hplay hconf

/-- **Zielonka's Positional Determinacy Theorem** for finite min-parity games: `Fin n` partitions
into winning regions `W₀, W₁` with positional winning strategies `σ, τ`, so every vertex is
positionally won by either Even or Odd. -/
theorem zielonka_positional_determinacy {n : ℕ} (G : FinParityGame n) :
    ∃ (W₀ W₁ : Finset (Fin n)) (σ τ : Fin n → Fin n),
      W₀ ∪ W₁ = Finset.univ ∧ Disjoint W₀ W₁ ∧
      (∀ v ∈ W₀, G.ownerEven v = true → σ v ∈ W₀ ∧ G.edge v (σ v) = true) ∧
      (∀ v ∈ W₀, G.ownerEven v = false → ∀ u, G.edge v u = true → u ∈ W₀) ∧
      (∀ v ∈ W₁, G.ownerEven v = false → τ v ∈ W₁ ∧ G.edge v (τ v) = true) ∧
      (∀ v ∈ W₁, G.ownerEven v = true → ∀ u, G.edge v u = true → u ∈ W₁) ∧
      (∀ v ∈ W₀, ∀ π, π 0 = v → G.IsPlay π →
        (∀ t, G.ownerEven (π t) = true → π (t + 1) = σ (π t)) → G.EvenWinsPlay π) ∧
      (∀ v ∈ W₁, ∀ π, π 0 = v → G.IsPlay π →
        (∀ t, G.ownerEven (π t) = false → π (t + 1) = τ (π t)) → ¬ G.EvenWinsPlay π) := by
  obtain ⟨W₀, W₁, σ, τ, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    zielonka_subgame G n Finset.univ (by simp) fun v _ => by
      obtain ⟨u, hu⟩ := G.serial v; exact ⟨u, Finset.mem_univ u, hu⟩
  exact ⟨W₀, W₁, σ, τ, h1, h2, h3, fun v hv ho u he => h4 v hv ho u (Finset.mem_univ u) he,
    h5, fun v hv ho u he => h6 v hv ho u (Finset.mem_univ u) he,
    fun v hv π h0 hp hc => h7 v hv π h0 (fun _ => Finset.mem_univ _) hp hc,
    fun v hv π h0 hp hc => h8 v hv π h0 (fun _ => Finset.mem_univ _) hp hc⟩

end Papers.arxiv_2207_09707

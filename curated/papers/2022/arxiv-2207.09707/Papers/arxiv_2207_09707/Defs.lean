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

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Player Graph Arenas, LTL, Energy Objectives, and Careful Rational Synthesis

Core definitions from Section 2 of *Careful Autonomous Agents in Environments With Multiple Common
Resources* (`arXiv:2207.09707`): multi-player turn-based arenas, plays, histories, strategies and
strategy profiles, LTL formulas and semantics, single- and multi-dimensional energy objectives,
Nash equilibria, and careful cooperative rational synthesis.

## Main definitions

* `Papers.arxiv_2207_09707.Arena`: finite turn-based multi-player graph arena.
* `Papers.arxiv_2207_09707.Arena.Plays`, `Hist`, `HistOf`: infinite plays and histories.
* `Papers.arxiv_2207_09707.Arena.Strategy`, `Profile`, `IsOutcome`, `outcome`:
  strategies, strategy profiles, and outcomes.
* `Papers.arxiv_2207_09707.LTLFormula`, `LTLFormula.eval`: LTL syntax and play semantics.
* `Papers.arxiv_2207_09707.Arena.playEnergy`, `energyObjective`, `playMultiCost`,
  `multiEnergyObjective`: energy and multi-energy objectives.
* `Papers.arxiv_2207_09707.Arena.IsNashEquilibrium`, `IsCarefulSolution`,
  `HasCarefulSolution`: Nash equilibria and careful cooperative rational synthesis.

## References

* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
-/

public section

namespace Papers.arxiv_2207_09707

/-- A multi-player turn-based arena
`G = ⟨S, (S₁ ⊎ … ⊎ Sₙ), s₀, P, E, AP, ℓ⟩` (Section 2.1).
The state partition `S₁ ⊎ … ⊎ Sₙ` is represented equivalently by `owner : S → P`. -/
@[ext]
structure Arena (S P AP : Type*) where
  /-- Player controlling each state (induces the partition `S₁ ⊎ … ⊎ Sₙ`). -/
  owner : S → P
  /-- Initial state `s₀`. -/
  init : S
  /-- Directed edge relation `E ⊆ S × S`. -/
  edges : S → S → Prop
  /-- Labeling function `ℓ : S → 2^AP`. -/
  label : S → Set AP

namespace Arena

variable {S P AP : Type*} (G : Arena S P AP)

/-- An arena is serial (deadlock-free) if every state has at least one outgoing edge. -/
def IsSerial : Prop :=
  ∀ s : S, ∃ t : S, G.edges s t

theorem isSerial_iff : G.IsSerial ↔ ∀ s : S, ∃ t : S, G.edges s t := by
  rfl

theorem IsSerial.exists_edge {G : Arena S P AP} (hser : G.IsSerial) (s : S) :
    ∃ t : S, G.edges s t :=
  hser s

/-- The subset `S_i` of states controlled by player `i`. -/
def playerStates (i : P) : Set S :=
  {s | G.owner s = i}

/-- An infinite sequence `π : ℕ → S` is a play of `G` if `π 0 = s₀` and every consecutive pair
`(π k, π (k + 1))` belongs to `E`. -/
def IsPlay (π : ℕ → S) : Prop :=
  π 0 = G.init ∧ ∀ k : ℕ, G.edges (π k) (π (k + 1))

/-- The set `Plys(G)` of infinite plays of `G`. -/
def Plays : Set (ℕ → S) :=
  {π | G.IsPlay π}

theorem mem_Plays_iff {π : ℕ → S} :
    π ∈ G.Plays ↔ π 0 = G.init ∧ ∀ k : ℕ, G.edges (π k) (π (k + 1)) := by
  rfl

theorem mem_Plays_init {π : ℕ → S} (hπ : π ∈ G.Plays) : π 0 = G.init :=
  hπ.1

theorem mem_Plays_edge {π : ℕ → S} (hπ : π ∈ G.Plays) (k : ℕ) : G.edges (π k) (π (k + 1)) :=
  hπ.2 k

/-- The finite prefix `π[..k]` of length `k + 1` of an infinite sequence `π : ℕ → S`. -/
def prefixOf (π : ℕ → S) : ℕ → List S
  | 0 => [π 0]
  | k + 1 => prefixOf π k ++ [π (k + 1)]

@[simp]
theorem prefixOf_zero (π : ℕ → S) : prefixOf π 0 = [π 0] := by
  rfl

theorem prefixOf_succ (π : ℕ → S) (k : ℕ) :
    prefixOf π (k + 1) = prefixOf π k ++ [π (k + 1)] := by
  rfl

@[simp]
theorem length_prefixOf (π : ℕ → S) (k : ℕ) : (prefixOf π k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prefixOf_succ, ih]

theorem prefixOf_ne_nil (π : ℕ → S) (k : ℕ) : prefixOf π k ≠ [] := by
  intro h
  have := congrArg List.length h
  simp at this

theorem getLast_prefixOf (π : ℕ → S) (k : ℕ) :
    (prefixOf π k).getLast (prefixOf_ne_nil π k) = π k := by
  cases k with
  | zero => rfl
  | succ k => simp [prefixOf_succ]

theorem getElem_prefixOf (π : ℕ → S) (k j : ℕ) (hj : j < (prefixOf π k).length) :
    (prefixOf π k)[j] = π j := by
  induction k with
  | zero =>
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0; rfl
  | succ k ih =>
    simp only [length_prefixOf] at hj
    by_cases hlt : j < k + 1
    · have hlen : j < (prefixOf π k).length := by simp; omega
      simp only [prefixOf_succ, List.getElem_append_left hlen]
      exact ih hlen
    · have hjeq : j = k + 1 := by omega
      subst hjeq
      have hlen : (prefixOf π k).length = k + 1 := length_prefixOf π k
      simp [prefixOf_succ, hlen]

theorem prefixOf_eq_iff {π₁ π₂ : ℕ → S} {k : ℕ} :
    prefixOf π₁ k = prefixOf π₂ k ↔ ∀ j ≤ k, π₁ j = π₂ j := by
  constructor
  · intro h j hj
    have hlt₁ : j < (prefixOf π₁ k).length := by simp; omega
    have hlt₂ : j < (prefixOf π₂ k).length := by simp; omega
    have hget : (prefixOf π₁ k)[j] = (prefixOf π₂ k)[j] := by grind
    rwa [getElem_prefixOf π₁ k j hlt₁, getElem_prefixOf π₂ k j hlt₂] at hget
  · intro h
    apply List.ext_getElem
    · simp
    · intro j hj₁ hj₂
      rw [getElem_prefixOf π₁ k j hj₁, getElem_prefixOf π₂ k j hj₂]
      exact h j (by simp at hj₁; omega)

/-- The set `Hst(G)` of finite histories, i.e., nonempty prefixes of plays in `Plys(G)`. -/
def Hist : Set (List S) :=
  {h | ∃ π ∈ G.Plays, ∃ k : ℕ, h = prefixOf π k}

theorem mem_Hist_iff {h : List S} :
    h ∈ G.Hist ↔ ∃ π ∈ G.Plays, ∃ k : ℕ, h = prefixOf π k := by
  rfl

theorem prefixOf_mem_Hist {π : ℕ → S} (hπ : π ∈ G.Plays) (k : ℕ) :
    prefixOf π k ∈ G.Hist :=
  ⟨π, hπ, k, rfl⟩

theorem hist_ne_nil {h : List S} (hh : h ∈ G.Hist) : h ≠ [] := by
  rcases hh with ⟨π, _, k, rfl⟩
  exact prefixOf_ne_nil π k

/-- Last state `lst(h)` of a history `h ∈ Hst(G)`. -/
def histLast {h : List S} (hh : h ∈ G.Hist) : S :=
  h.getLast (G.hist_ne_nil hh)

theorem histLast_eq_getLast {h : List S} (hh : h ∈ G.Hist) :
    G.histLast hh = h.getLast (G.hist_ne_nil hh) := by
  rfl

@[simp]
theorem histLast_prefixOf {π : ℕ → S} (hπ : π ∈ G.Plays) (k : ℕ) :
    G.histLast (G.prefixOf_mem_Hist hπ k) = π k :=
  getLast_prefixOf π k

theorem hist_exists_edge {h : List S} (hh : h ∈ G.Hist) :
    ∃ s' : S, G.edges (G.histLast hh) s' := by
  rcases hh with ⟨π, hπ, k, rfl⟩
  refine ⟨π (k + 1), ?_⟩
  simpa [histLast, getLast_prefixOf] using hπ.2 k

/-- The set `Hst_i(G)` of histories whose last state belongs to player `i`. -/
def HistOf (i : P) : Set (List S) :=
  {h | ∃ hh : h ∈ G.Hist, G.owner (G.histLast hh) = i}

theorem mem_HistOf_iff {i : P} {h : List S} :
    h ∈ G.HistOf i ↔ ∃ hh : h ∈ G.Hist, G.owner (G.histLast hh) = i := by
  rfl

theorem mk_mem_HistOf {i : P} {h : List S} (hh : h ∈ G.Hist) (ho : G.owner (G.histLast hh) = i) :
    h ∈ G.HistOf i :=
  ⟨hh, ho⟩

theorem mem_Hist_of_mem_HistOf {i : P} {h : List S} (hh : h ∈ G.HistOf i) : h ∈ G.Hist :=
  hh.1

theorem owner_histLast_of_mem_HistOf {i : P} {h : List S} (hh : h ∈ G.HistOf i) :
    G.owner (G.histLast (G.mem_Hist_of_mem_HistOf hh)) = i :=
  hh.2

theorem prefixOf_mem_HistOf {i : P} {π : ℕ → S} (hπ : π ∈ G.Plays) {k : ℕ}
    (hi : G.owner (π k) = i) : prefixOf π k ∈ G.HistOf i :=
  ⟨G.prefixOf_mem_Hist hπ k, by rw [G.histLast_prefixOf hπ k]; exact hi⟩

/-- A strategy `σ_i : Hst_i(G) → S` for player `i` assigns to each history ending in `S_i` a
successor state along an edge of `G`. -/
@[ext]
structure Strategy (i : P) where
  /-- The move selected at each history controlled by player `i`. -/
  move : (h : List S) → h ∈ G.HistOf i → S
  /-- Selected moves respect the arena's edge relation. -/
  valid : ∀ (h : List S) (hh : h ∈ G.HistOf i),
    G.edges (G.histLast (G.mem_Hist_of_mem_HistOf hh)) (move h hh)

/-- A play `π` is compatible with strategy `σ_i` (`π ∈ ⟨σ_i⟩`) if `π ∈ Plys(G)` and at every step
`j` where `π[..j] ∈ Hst_i(G)`, `σ_i(π[..j]) = π[j + 1]`. -/
def Compatible {i : P} (σ : G.Strategy i) (π : ℕ → S) : Prop :=
  π ∈ G.Plays ∧
    ∀ (j : ℕ) (hj : prefixOf π j ∈ G.HistOf i), σ.move (prefixOf π j) hj = π (j + 1)

theorem compatible_iff {i : P} (σ : G.Strategy i) (π : ℕ → S) :
    G.Compatible σ π ↔
      π ∈ G.Plays ∧
        ∀ (j : ℕ) (hj : prefixOf π j ∈ G.HistOf i), σ.move (prefixOf π j) hj = π (j + 1) := by
  rfl

theorem Compatible.mem_Plays {G : Arena S P AP} {i : P} {σ : G.Strategy i} {π : ℕ → S}
    (h : G.Compatible σ π) : π ∈ G.Plays :=
  h.1

theorem Compatible.step {G : Arena S P AP} {i : P} {σ : G.Strategy i} {π : ℕ → S}
    (h : G.Compatible σ π) (j : ℕ) (hj : prefixOf π j ∈ G.HistOf i) :
    σ.move (prefixOf π j) hj = π (j + 1) :=
  h.2 j hj

/-- A strategy profile assigns a strategy `σ_i` to each player `i ∈ P`. -/
abbrev Profile := (i : P) → G.Strategy i

/-- Unilateral deviation `⟨σ_{-i}, σ'_i⟩` replacing player `i`'s strategy with `σ'_i`. -/
def updateProfile [DecidableEq P] (σ : G.Profile) (i : P) (σ' : G.Strategy i) : G.Profile :=
  Function.update σ i σ'

@[simp]
theorem updateProfile_same [DecidableEq P] (σ : G.Profile) (i : P) (σ' : G.Strategy i) :
    G.updateProfile σ i σ' i = σ' :=
  Function.update_self i σ' σ

@[simp]
theorem updateProfile_ne [DecidableEq P] (σ : G.Profile) {i j : P} (hji : j ≠ i)
    (σ' : G.Strategy i) : G.updateProfile σ i σ' j = σ j :=
  Function.update_of_ne hji σ' σ

/-- A play `π` is the outcome of a strategy profile `σ` if it is a play compatible with every
player's strategy in `σ`. -/
def IsOutcome (σ : G.Profile) (π : ℕ → S) : Prop :=
  π ∈ G.Plays ∧ ∀ i : P, G.Compatible (σ i) π

theorem isOutcome_iff_compatible (σ : G.Profile) (π : ℕ → S) :
    G.IsOutcome σ π ↔ π ∈ G.Plays ∧ ∀ i : P, G.Compatible (σ i) π := by
  rfl

theorem IsOutcome.mem_Plays {G : Arena S P AP} {σ : G.Profile} {π : ℕ → S}
    (h : G.IsOutcome σ π) : π ∈ G.Plays :=
  h.1

theorem IsOutcome.compatible {G : Arena S P AP} {σ : G.Profile} {π : ℕ → S}
    (h : G.IsOutcome σ π) (i : P) : G.Compatible (σ i) π :=
  h.2 i

theorem isOutcome_iff (σ : G.Profile) (π : ℕ → S) :
    G.IsOutcome σ π ↔
      π ∈ G.Plays ∧
        ∀ (j : ℕ) (hπ : π ∈ G.Plays),
          (σ (G.owner (π j))).move (prefixOf π j) (G.prefixOf_mem_HistOf hπ rfl) = π (j + 1) := by
  constructor
  · rintro ⟨hπ, hcompat⟩
    refine ⟨hπ, fun j _ => (hcompat (G.owner (π j))).2 j _⟩
  · rintro ⟨hπ, hstep⟩
    refine ⟨hπ, fun i => ⟨hπ, fun j hj => ?_⟩⟩
    have hi : G.owner (π j) = i := by
      have := hj.2
      rwa [G.histLast_prefixOf hπ j] at this
    subst hi
    exact hstep j hπ

/-- Any strategy profile has at most one outcome play. -/
theorem IsOutcome.unique {G : Arena S P AP} {σ : G.Profile} {π₁ π₂ : ℕ → S}
    (h₁ : G.IsOutcome σ π₁) (h₂ : G.IsOutcome σ π₂) : π₁ = π₂ := by
  have hmove : ∀ {i₁ i₂ : P} (_ : i₁ = i₂) {l₁ l₂ : List S} (_ : l₁ = l₂)
      (p₁ : l₁ ∈ G.HistOf i₁) (p₂ : l₂ ∈ G.HistOf i₂),
      (σ i₁).move l₁ p₁ = (σ i₂).move l₂ p₂ := by
    rintro _ _ rfl _ _ rfl _ _; rfl
  funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact h₁.1.1.trans h₂.1.1.symm
    | succ k =>
      have hpref : prefixOf π₁ k = prefixOf π₂ k :=
        prefixOf_eq_iff.mpr fun j hj => ih j (Nat.lt_succ_of_le hj)
      have hk : π₁ k = π₂ k := ih k (Nat.lt_succ_self k)
      have hs₁ := ((G.isOutcome_iff σ π₁).mp h₁).2 k h₁.1
      have hs₂ := ((G.isOutcome_iff σ π₂).mp h₂).2 k h₂.1
      rw [← hs₁, ← hs₂]
      exact hmove (congrArg G.owner hk) hpref _ _

/-- Extending any history by a valid edge in a serial arena yields a history in `Hst(G)`. -/
theorem append_mem_Hist_of_isSerial (hser : G.IsSerial) {h : List S} (hh : h ∈ G.Hist) {s' : S}
    (he : G.edges (G.histLast hh) s') : h ++ [s'] ∈ G.Hist := by
  classical
  rcases hh with ⟨π, hπ, k, rfl⟩
  let tail : ℕ → S := Nat.rec s' fun _ cur => Classical.choose (hser cur)
  have htail_edge : ∀ m, G.edges (tail m) (tail (m + 1)) := fun m =>
    Classical.choose_spec (hser (tail m))
  let π' : ℕ → S := fun m => if m ≤ k then π m else tail (m - (k + 1))
  have hπ'_play : π' ∈ G.Plays := by
    refine ⟨?_, fun m => ?_⟩
    · simp [π', hπ.1]
    · by_cases hm : m < k
      · have h1 : m ≤ k := Nat.le_of_lt hm
        have h2 : m + 1 ≤ k := hm
        simpa [π', h1, h2] using hπ.2 m
      · by_cases hmk : m = k
        · subst hmk
          have hlast : G.histLast (G.prefixOf_mem_Hist hπ m) = π m := G.histLast_prefixOf hπ m
          have hnot : ¬ m + 1 ≤ m := by omega
          simp only [π', le_refl, ↓reduceIte, hnot, Nat.sub_self, tail]
          simpa [hlast] using he
        · have h1 : ¬ m ≤ k := by omega
          have h2 : ¬ m + 1 ≤ k := by omega
          have hsub : m + 1 - (k + 1) = (m - (k + 1)) + 1 := by omega
          simp only [π', h1, h2, ↓reduceIte, hsub]
          exact htail_edge (m - (k + 1))
  refine ⟨π', hπ'_play, k + 1, ?_⟩
  rw [prefixOf_succ]
  congr 1
  · exact prefixOf_eq_iff.mpr fun j hj => by simp [π', hj]
  · have hnot : ¬ k + 1 ≤ k := by omega
    simp [π', hnot, tail]

/-- Auxiliary construction of the finite prefix sequence generated by a strategy profile in a serial
arena. -/
private noncomputable def outcomePrefix (hser : G.IsSerial) (σ : G.Profile) :
    (k : ℕ) → {h : List S // h ∈ G.Hist ∧ h.length = k + 1}
  | 0 =>
    let tail : ℕ → S := Nat.rec G.init fun _ cur => Classical.choose (hser cur)
    have hplay : tail ∈ G.Plays := ⟨rfl, fun m => Classical.choose_spec (hser (tail m))⟩
    ⟨[G.init], ⟨tail, hplay, 0, rfl⟩, rfl⟩
  | k + 1 =>
    let prev := outcomePrefix hser σ k
    let i := G.owner (G.histLast prev.2.1)
    let hh : prev.1 ∈ G.HistOf i := ⟨prev.2.1, rfl⟩
    let next := (σ i).move prev.1 hh
    let hedge : G.edges (G.histLast prev.2.1) next := (σ i).valid prev.1 hh
    ⟨prev.1 ++ [next], G.append_mem_Hist_of_isSerial hser prev.2.1 hedge, by simp [prev.2.2]⟩

/-- The unique outcome play `⟨σ⟩` of a strategy profile `σ` in a serial arena. -/
noncomputable def outcome (hser : G.IsSerial) (σ : G.Profile) : ℕ → S :=
  fun k => G.histLast (outcomePrefix G hser σ k).2.1

private theorem outcomePrefix_eq_prefixOf (hser : G.IsSerial) (σ : G.Profile) (k : ℕ) :
    (outcomePrefix G hser σ k).1 = prefixOf (G.outcome hser σ) k := by
  induction k with
  | zero =>
    simp [outcomePrefix, outcome, histLast]
  | succ k ih =>
    rw [prefixOf_succ, ← ih]
    simp [outcomePrefix, outcome, histLast]

/-- In a serial arena, `G.outcome hser σ` is the outcome of `σ`. -/
theorem isOutcome_outcome (hser : G.IsSerial) (σ : G.Profile) :
    G.IsOutcome σ (G.outcome hser σ) := by
  have hplay : G.outcome hser σ ∈ G.Plays := by
    refine ⟨by simp [outcome, outcomePrefix, histLast], fun k => ?_⟩
    have hv := (σ (G.owner (G.histLast (outcomePrefix G hser σ k).2.1))).valid
      (outcomePrefix G hser σ k).1 ⟨(outcomePrefix G hser σ k).2.1, rfl⟩
    simpa [outcome, outcomePrefix, histLast] using hv
  rw [G.isOutcome_iff]
  refine ⟨hplay, fun j _ => ?_⟩
  have hmove : ∀ {i₁ i₂ : P} (_ : i₁ = i₂) {l₁ l₂ : List S} (_ : l₁ = l₂)
      (p₁ : l₁ ∈ G.HistOf i₁) (p₂ : l₂ ∈ G.HistOf i₂),
      (σ i₁).move l₁ p₁ = (σ i₂).move l₂ p₂ := by
    rintro _ _ rfl _ _ rfl _ _; rfl
  have hpref : prefixOf (G.outcome hser σ) j = (outcomePrefix G hser σ j).1 :=
    (G.outcomePrefix_eq_prefixOf hser σ j).symm
  have hnext : G.outcome hser σ (j + 1) =
      (σ (G.owner (G.histLast (outcomePrefix G hser σ j).2.1))).move
        (outcomePrefix G hser σ j).1 ⟨(outcomePrefix G hser σ j).2.1, rfl⟩ := by
    simp [outcome, outcomePrefix, histLast]
  rw [hnext]
  exact hmove rfl hpref _ _

/-- In a serial arena, every strategy profile has a unique outcome play (Section 2.1). -/
theorem existsUnique_isOutcome (hser : G.IsSerial) (σ : G.Profile) :
    ∃! π : ℕ → S, G.IsOutcome σ π :=
  ⟨G.outcome hser σ, G.isOutcome_outcome hser σ, fun _ h => h.unique (G.isOutcome_outcome hser σ)⟩

theorem isOutcome_iff_eq_outcome (hser : G.IsSerial) (σ : G.Profile) (π : ℕ → S) :
    G.IsOutcome σ π ↔ π = G.outcome hser σ :=
  ⟨fun h => h.unique (G.isOutcome_outcome hser σ), fun h => h ▸ G.isOutcome_outcome hser σ⟩

/-- An objective is a set of plays (subset of `ℕ → S`, usually intersected with `Plys(G)`). -/
abbrev Objective (S : Type*) := Set (ℕ → S)

/-- Payoff `Payoff_i(σ)` of player `i` under profile `σ`: `1` if the outcome satisfies `Obj_i`,
and `0` otherwise (Section 2.2). -/
noncomputable def payoff (hser : G.IsSerial) (obj : P → Objective S) (i : P)
    (σ : G.Profile) : ℕ := by
  classical
  exact if G.outcome hser σ ∈ obj i then 1 else 0

theorem payoff_eq_one_iff (hser : G.IsSerial) (obj : P → Objective S) (i : P) (σ : G.Profile) :
    G.payoff hser obj i σ = 1 ↔ G.outcome hser σ ∈ obj i := by
  classical
  simp [payoff]

theorem payoff_eq_zero_iff (hser : G.IsSerial) (obj : P → Objective S) (i : P) (σ : G.Profile) :
    G.payoff hser obj i σ = 0 ↔ G.outcome hser σ ∉ obj i := by
  classical
  simp [payoff]

end Arena

/-! ### Linear-Time Temporal Logic (Section 2.2) -/

/-- Linear-Time Temporal Logic (LTL) formulas over atomic propositions `AP` (Section 2.2):
`φ ::= α | ¬φ | φ ∨ φ | X φ | φ U φ`. -/
inductive LTLFormula (AP : Type*) : Type _ where
  | atom : AP → LTLFormula AP
  | not : LTLFormula AP → LTLFormula AP
  | or : LTLFormula AP → LTLFormula AP → LTLFormula AP
  | next : LTLFormula AP → LTLFormula AP
  | untl : LTLFormula AP → LTLFormula AP → LTLFormula AP
  deriving DecidableEq, Repr

namespace LTLFormula

variable {AP : Type*}

/-- Structural size of an LTL formula. -/
def size : LTLFormula AP → ℕ
  | atom _ => 1
  | not φ => 1 + φ.size
  | or φ ψ => 1 + φ.size + ψ.size
  | next φ => 1 + φ.size
  | untl φ ψ => 1 + φ.size + ψ.size

theorem size_pos (φ : LTLFormula AP) : 0 < φ.size := by
  cases φ <;> simp [size]

/-- An atomic proposition occurring in `φ` (always exists since the base grammar has no 0-ary
constants). -/
def firstAtom : LTLFormula AP → AP
  | atom a => a
  | not φ => φ.firstAtom
  | or φ _ => φ.firstAtom
  | next φ => φ.firstAtom
  | untl φ _ => φ.firstAtom

/-- Logical conjunction `φ ∧ ψ := ¬(¬φ ∨ ¬ψ)`. -/
def and (φ ψ : LTLFormula AP) : LTLFormula AP :=
  not (or (not φ) (not ψ))

/-- Logical implication `φ → ψ := ¬φ ∨ ψ`. -/
def imp (φ ψ : LTLFormula AP) : LTLFormula AP :=
  or (not φ) ψ

/-- Logical biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def iff (φ ψ : LTLFormula AP) : LTLFormula AP :=
  and (imp φ ψ) (imp ψ φ)

/-- Tautology `True := a ∨ ¬a` built from a witness proposition `a`. -/
def tt (a : AP) : LTLFormula AP :=
  or (atom a) (not (atom a))

/-- Falsum `False := ¬(a ∨ ¬a)` built from a witness proposition `a`. -/
def ff (a : AP) : LTLFormula AP :=
  not (tt a)

/-- The "finally" modality `◇φ := True U φ` (Section 2.2). -/
def eventually (φ : LTLFormula AP) : LTLFormula AP :=
  untl (tt φ.firstAtom) φ

/-- The "globally" modality `□φ := ¬◇¬φ`. -/
def always (φ : LTLFormula AP) : LTLFormula AP :=
  not (eventually (not φ))

/-- Iterated next operator `X^k φ`. -/
def nextIter : ℕ → LTLFormula AP → LTLFormula AP
  | 0, φ => φ
  | k + 1, φ => next (nextIter k φ)

/-- Shift (suffix) `ρ[i..]` of an infinite sequence `ρ : ℕ → α`. -/
def shift {α : Type*} (ρ : ℕ → α) (i : ℕ) : ℕ → α :=
  fun k => ρ (i + k)

@[simp]
theorem shift_apply {α : Type*} (ρ : ℕ → α) (i k : ℕ) : shift ρ i k = ρ (i + k) := by
  rfl

@[simp]
theorem shift_zero {α : Type*} (ρ : ℕ → α) : shift ρ 0 = ρ := by
  funext k; simp [shift]

@[simp]
theorem shift_shift {α : Type*} (ρ : ℕ → α) (i j : ℕ) :
    shift (shift ρ i) j = shift ρ (i + j) := by
  funext k; simp [shift, Nat.add_assoc]

/-- Evaluation `ρ ⊨ φ` of an LTL formula over an infinite state trace `ρ : ℕ → S` with labeling
`lab : S → Set AP` (Section 2.2). -/
def eval {S : Type*} (lab : S → Set AP) : (ℕ → S) → LTLFormula AP → Prop
  | ρ, atom a => a ∈ lab (ρ 0)
  | ρ, not φ => ¬ eval lab ρ φ
  | ρ, or φ ψ => eval lab ρ φ ∨ eval lab ρ ψ
  | ρ, next φ => eval lab (shift ρ 1) φ
  | ρ, untl φ ψ =>
      ∃ i : ℕ, eval lab (shift ρ i) ψ ∧ ∀ j : ℕ, j < i → eval lab (shift ρ j) φ

@[simp]
theorem eval_atom {S : Type*} (lab : S → Set AP) (ρ : ℕ → S) (a : AP) :
    eval lab ρ (atom a) ↔ a ∈ lab (ρ 0) := by
  rfl

@[simp]
theorem eval_not {S : Type*} (lab : S → Set AP) (ρ : ℕ → S) (φ : LTLFormula AP) :
    eval lab ρ (not φ) ↔ ¬ eval lab ρ φ := by
  rfl

@[simp]
theorem eval_or {S : Type*} (lab : S → Set AP) (ρ : ℕ → S) (φ ψ : LTLFormula AP) :
    eval lab ρ (or φ ψ) ↔ eval lab ρ φ ∨ eval lab ρ ψ := by
  rfl

@[simp]
theorem eval_next {S : Type*} (lab : S → Set AP) (ρ : ℕ → S) (φ : LTLFormula AP) :
    eval lab ρ (next φ) ↔ eval lab (shift ρ 1) φ := by
  rfl

theorem eval_untl {S : Type*} (lab : S → Set AP) (ρ : ℕ → S) (φ ψ : LTLFormula AP) :
    eval lab ρ (untl φ ψ) ↔
      ∃ i : ℕ, eval lab (shift ρ i) ψ ∧ ∀ j < i, eval lab (shift ρ j) φ := by
  rfl

@[simp]
theorem eval_tt {S : Type*} (lab : S → Set AP) (ρ : ℕ → S) (a : AP) :
    eval lab ρ (tt a) ↔ True := by
  simp [tt, em]

@[simp]
theorem eval_ff {S : Type*} (lab : S → Set AP) (ρ : ℕ → S) (a : AP) :
    eval lab ρ (ff a) ↔ False := by
  simp [ff]

@[simp]
theorem eval_and {S : Type*} (lab : S → Set AP) (ρ : ℕ → S) (φ ψ : LTLFormula AP) :
    eval lab ρ (and φ ψ) ↔ eval lab ρ φ ∧ eval lab ρ ψ := by
  simp [and, not_or]

@[simp]
theorem eval_imp {S : Type*} (lab : S → Set AP) (ρ : ℕ → S) (φ ψ : LTLFormula AP) :
    eval lab ρ (imp φ ψ) ↔ (eval lab ρ φ → eval lab ρ ψ) := by
  simp [imp, imp_iff_not_or]

@[simp]
theorem eval_iff {S : Type*} (lab : S → Set AP) (ρ : ℕ → S) (φ ψ : LTLFormula AP) :
    eval lab ρ (iff φ ψ) ↔ (eval lab ρ φ ↔ eval lab ρ ψ) := by
  simp [iff, iff_iff_implies_and_implies]

theorem eval_eventually {S : Type*} (lab : S → Set AP) (ρ : ℕ → S) (φ : LTLFormula AP) :
    eval lab ρ (eventually φ) ↔ ∃ i : ℕ, eval lab (shift ρ i) φ := by
  simp [eventually, eval_untl]

theorem eval_always {S : Type*} (lab : S → Set AP) (ρ : ℕ → S) (φ : LTLFormula AP) :
    eval lab ρ (always φ) ↔ ∀ i : ℕ, eval lab (shift ρ i) φ := by
  simp [always, eval_eventually]

@[simp]
theorem eval_nextIter {S : Type*} (lab : S → Set AP) (ρ : ℕ → S) (k : ℕ) (φ : LTLFormula AP) :
    eval lab ρ (nextIter k φ) ↔ eval lab (shift ρ k) φ := by
  induction k generalizing ρ with
  | zero => simp [nextIter]
  | succ k ih =>
    simp [nextIter, ih, Nat.add_comm]

/-- The set `⟨φ⟩ = {ρ ∈ S^ω | ρ ⊨ φ}` of plays satisfying an LTL formula `φ` (Section 2.2). -/
def objective {S P : Type*} (G : Arena S P AP) (φ : LTLFormula AP) : Arena.Objective S :=
  {ρ | eval G.label ρ φ}

theorem mem_objective_iff {S P : Type*} (G : Arena S P AP) (φ : LTLFormula AP) (ρ : ℕ → S) :
    ρ ∈ φ.objective G ↔ eval G.label ρ φ := by
  rfl

/-- Map atomic propositions through `f : AP → AP'`. -/
def mapAtoms {AP' : Type*} (f : AP → AP') : LTLFormula AP → LTLFormula AP'
  | atom a => atom (f a)
  | not φ => not (φ.mapAtoms f)
  | or φ ψ => or (φ.mapAtoms f) (ψ.mapAtoms f)
  | next φ => next (φ.mapAtoms f)
  | untl φ ψ => untl (φ.mapAtoms f) (ψ.mapAtoms f)

theorem eval_mapAtoms {S AP' : Type*} (f : AP → AP') (lab : S → Set AP') (ρ : ℕ → S)
    (φ : LTLFormula AP) :
    eval lab ρ (φ.mapAtoms f) ↔ eval (fun s => f ⁻¹' lab s) ρ φ := by
  induction φ generalizing ρ with
  | atom a => rfl
  | not φ ih =>
    simp only [mapAtoms, eval_not]
    exact not_congr (ih ρ)
  | or φ ψ ih₁ ih₂ =>
    simp only [mapAtoms, eval_or]
    exact or_congr (ih₁ ρ) (ih₂ ρ)
  | next φ ih =>
    simp only [mapAtoms, eval_next]
    exact ih (shift ρ 1)
  | untl φ ψ ih₁ ih₂ =>
    simp only [mapAtoms, eval_untl]
    exact exists_congr fun i => and_congr (ih₂ (shift ρ i))
      (forall₂_congr fun j _ => ih₁ (shift ρ j))

end LTLFormula

/-! ### Energy and Multi-Energy Objectives (Section 2.2) -/

namespace Arena

variable {S P AP : Type*} (G : Arena S P AP)

/-- Cumulative single-resource cost along the prefix `π[..k]` of a play `π`:
`cost(s₀ s₁ … sₖ) = ∑_{i=0}^{k-1} cost(sᵢ, sᵢ₊₁)` (Section 2.2). -/
def playEnergy (cost : S → S → ℤ) (π : ℕ → S) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, cost (π i) (π (i + 1))

@[simp]
theorem playEnergy_zero (cost : S → S → ℤ) (π : ℕ → S) :
    playEnergy cost π 0 = 0 := by
  simp [playEnergy]

theorem playEnergy_succ (cost : S → S → ℤ) (π : ℕ → S) (k : ℕ) :
    playEnergy cost π (k + 1) = playEnergy cost π k + cost (π k) (π (k + 1)) := by
  simp [playEnergy, Finset.sum_range_succ]

/-- Cumulative single-resource cost along a finite history `h = [s₀, …, sₖ]`. -/
def historyEnergy (cost : S → S → ℤ) : List S → ℤ
  | [] => 0
  | [_] => 0
  | s :: t :: rest => cost s t + historyEnergy cost (t :: rest)

theorem historyEnergy_append (cost : S → S → ℤ) (h : List S) (s t : S) :
    historyEnergy cost (h ++ [s, t]) = historyEnergy cost (h ++ [s]) + cost s t := by
  induction h with
  | nil => simp [historyEnergy]
  | cons a l ih =>
    cases l with
    | nil => simp [historyEnergy]
    | cons b l' =>
      simp only [List.cons_append, historyEnergy] at ih ⊢
      linarith

theorem historyEnergy_prefixOf (cost : S → S → ℤ) (π : ℕ → S) (k : ℕ) :
    historyEnergy cost (prefixOf π k) = playEnergy cost π k := by
  induction k with
  | zero => simp [historyEnergy]
  | succ k ih =>
    rw [prefixOf_succ, playEnergy_succ, ← ih]
    cases k with
    | zero => simp [historyEnergy]
    | succ k =>
      have h1 : prefixOf π (k + 1) = prefixOf π k ++ [π (k + 1)] := prefixOf_succ π k
      rw [h1, List.append_assoc, List.singleton_append]
      exact historyEnergy_append cost (prefixOf π k) (π (k + 1)) (π (k + 2))

/-- Single-resource energy objective `Energy(G) = {π ∈ Plys(G) | ∀ k, cost(π[..k]) ≥ 0}`
(Section 2.2). -/
def energyObjective (cost : S → S → ℤ) : Objective S :=
  {π | π ∈ G.Plays ∧ ∀ k : ℕ, 0 ≤ playEnergy cost π k}

/-- Multi-dimensional cost along the prefix `π[..k]`: coordinatewise sum in `Fin d → ℤ`
(Section 2.2). -/
def playMultiCost {d : ℕ} (cost : S → S → Fin d → ℤ) (π : ℕ → S) (k : ℕ) (r : Fin d) : ℤ :=
  playEnergy (fun s t => cost s t r) π k

@[simp]
theorem playMultiCost_zero {d : ℕ} (cost : S → S → Fin d → ℤ) (π : ℕ → S) (r : Fin d) :
    playMultiCost cost π 0 r = 0 :=
  playEnergy_zero _ π

theorem playMultiCost_succ {d : ℕ} (cost : S → S → Fin d → ℤ) (π : ℕ → S) (k : ℕ) (r : Fin d) :
    playMultiCost cost π (k + 1) r = playMultiCost cost π k r + cost (π k) (π (k + 1)) r :=
  playEnergy_succ _ π k

/-- Multi-resource energy objective
`MultiEnergy(G) = {π ∈ Plys(G) | ∀ k r, cost_r(π[..k]) ≥ 0}` (Section 2.2). -/
def multiEnergyObjective {d : ℕ} (cost : S → S → Fin d → ℤ) : Objective S :=
  {π | π ∈ G.Plays ∧ ∀ (k : ℕ) (r : Fin d), 0 ≤ playMultiCost cost π k r}

theorem mem_multiEnergyObjective_iff {d : ℕ} (cost : S → S → Fin d → ℤ) (π : ℕ → S) :
    π ∈ G.multiEnergyObjective cost ↔
      π ∈ G.Plays ∧ ∀ (k : ℕ) (r : Fin d), 0 ≤ playMultiCost cost π k r := by
  rfl

/-! ### Solution Concepts: Nash Equilibrium and Careful Cooperative Rational Synthesis
(Sections 2.3–2.4) -/

/-- A strategy profile `σ` is a Nash equilibrium (`NE`) with respect to player objectives `obj`
if its outcome `π` exists and no player `i` can unilaterally deviate to improve payoff from `0`
to `1` (Section 2.3). -/
def IsNashEquilibrium [DecidableEq P] (obj : P → Objective S) (σ : G.Profile) : Prop :=
  ∃ π : ℕ → S, G.IsOutcome σ π ∧
    ∀ (i : P) (σ' : G.Strategy i) (π' : ℕ → S),
      G.IsOutcome (G.updateProfile σ i σ') π' → π' ∈ obj i → π ∈ obj i

theorem isNashEquilibrium_iff [DecidableEq P] (obj : P → Objective S) (σ : G.Profile) :
    G.IsNashEquilibrium obj σ ↔
      ∃ π : ℕ → S, G.IsOutcome σ π ∧
        ∀ (i : P) (σ' : G.Strategy i) (π' : ℕ → S),
          G.IsOutcome (G.updateProfile σ i σ') π' → π' ∈ obj i → π ∈ obj i := by
  rfl

/-- In a serial arena, `IsNashEquilibrium` is equivalent to the payoff inequality
`Payoff_i(σ) ≥ Payoff_i(⟨σ_{-i}, σ'_i⟩)` for every player `i` and deviation `σ'_i`
(Section 2.3). -/
theorem isNashEquilibrium_iff_payoff [DecidableEq P] (hser : G.IsSerial)
    (obj : P → Objective S) (σ : G.Profile) :
    G.IsNashEquilibrium obj σ ↔
      ∀ (i : P) (σ' : G.Strategy i),
        G.payoff hser obj i (G.updateProfile σ i σ') ≤ G.payoff hser obj i σ := by
  classical
  constructor
  · rintro ⟨π, hπ, hne⟩ i σ'
    have hπeq : π = G.outcome hser σ := hπ.unique (G.isOutcome_outcome hser σ)
    subst hπeq
    by_cases hdev : G.outcome hser (G.updateProfile σ i σ') ∈ obj i
    · have hwin : G.outcome hser σ ∈ obj i :=
        hne i σ' (G.outcome hser (G.updateProfile σ i σ')) (G.isOutcome_outcome hser _) hdev
      simp [payoff, hdev, hwin]
    · simp [payoff, hdev]
  · intro hpay
    refine ⟨G.outcome hser σ, G.isOutcome_outcome hser σ, fun i σ' π' hπ' hwin' => ?_⟩
    have hπ'eq : π' = G.outcome hser (G.updateProfile σ i σ') :=
      hπ'.unique (G.isOutcome_outcome hser _)
    subst hπ'eq
    have hle := hpay i σ'
    simp only [payoff, hwin', ↓reduceIte] at hle
    by_contra hnot
    simp [hnot] at hle

/-- In a serial arena, `IsNashEquilibrium` is equivalently: for every `i` and `σ'_i`,
`⟨σ_{-i}, σ'_i⟩ ∈ Obj_i → ⟨σ⟩ ∈ Obj_i` (Section 2.3). -/
theorem isNashEquilibrium_iff_outcome [DecidableEq P] (hser : G.IsSerial)
    (obj : P → Objective S) (σ : G.Profile) :
    G.IsNashEquilibrium obj σ ↔
      ∀ (i : P) (σ' : G.Strategy i),
        G.outcome hser (G.updateProfile σ i σ') ∈ obj i → G.outcome hser σ ∈ obj i := by
  constructor
  · rintro ⟨π, hπ, hne⟩ i σ' hdev
    have hπeq : π = G.outcome hser σ := hπ.unique (G.isOutcome_outcome hser σ)
    subst hπeq
    exact hne i σ' _ (G.isOutcome_outcome hser _) hdev
  · intro h
    refine ⟨G.outcome hser σ, G.isOutcome_outcome hser σ, fun i σ' π' hπ' hdev => ?_⟩
    rw [hπ'.unique (G.isOutcome_outcome hser _)] at hdev
    exact h i σ' hdev

/-- A strategy profile `σ` is a solution to the careful cooperative rational synthesis problem
with cost `cost`, player objectives `obj`, and global specification `globalObj` if:
1. its outcome `π` lies in `MultiEnergy(G) ∩ globalObj`, and
2. for every player `i` and deviation `σ'_i`, if the deviated outcome lies in
   `obj_i ∩ MultiEnergy(G)` then `π ∈ obj_i` (Section 2.4). -/
def IsCarefulSolution [DecidableEq P] {d : ℕ} (cost : S → S → Fin d → ℤ)
    (obj : P → Objective S) (globalObj : Objective S) (σ : G.Profile) : Prop :=
  ∃ π : ℕ → S, G.IsOutcome σ π ∧
    π ∈ G.multiEnergyObjective cost ∧ π ∈ globalObj ∧
    ∀ (i : P) (σ' : G.Strategy i) (π' : ℕ → S),
      G.IsOutcome (G.updateProfile σ i σ') π' →
      π' ∈ obj i → π' ∈ G.multiEnergyObjective cost → π ∈ obj i

theorem isCarefulSolution_iff [DecidableEq P] {d : ℕ} (cost : S → S → Fin d → ℤ)
    (obj : P → Objective S) (globalObj : Objective S) (σ : G.Profile) :
    G.IsCarefulSolution cost obj globalObj σ ↔
      ∃ π : ℕ → S, G.IsOutcome σ π ∧
        π ∈ G.multiEnergyObjective cost ∧ π ∈ globalObj ∧
        ∀ (i : P) (σ' : G.Strategy i) (π' : ℕ → S),
          G.IsOutcome (G.updateProfile σ i σ') π' →
          π' ∈ obj i → π' ∈ G.multiEnergyObjective cost → π ∈ obj i := by
  rfl

/-- Existence of a solution to the careful cooperative rational synthesis problem. -/
def HasCarefulSolution [DecidableEq P] {d : ℕ} (cost : S → S → Fin d → ℤ)
    (obj : P → Objective S) (globalObj : Objective S) : Prop :=
  ∃ σ : G.Profile, G.IsCarefulSolution cost obj globalObj σ

theorem hasCarefulSolution_iff [DecidableEq P] {d : ℕ} (cost : S → S → Fin d → ℤ)
    (obj : P → Objective S) (globalObj : Objective S) :
    G.HasCarefulSolution cost obj globalObj ↔
      ∃ σ : G.Profile, G.IsCarefulSolution cost obj globalObj σ := by
  rfl

/-- In a serial arena, `IsCarefulSolution` simplifies directly to the outcome form of
Section 2.4. -/
theorem isCarefulSolution_iff_outcome [DecidableEq P] {d : ℕ} (hser : G.IsSerial)
    (cost : S → S → Fin d → ℤ) (obj : P → Objective S) (globalObj : Objective S)
    (σ : G.Profile) :
    G.IsCarefulSolution cost obj globalObj σ ↔
      G.outcome hser σ ∈ G.multiEnergyObjective cost ∧
      G.outcome hser σ ∈ globalObj ∧
      ∀ (i : P) (σ' : G.Strategy i),
        G.outcome hser (G.updateProfile σ i σ') ∈ obj i →
        G.outcome hser (G.updateProfile σ i σ') ∈ G.multiEnergyObjective cost →
        G.outcome hser σ ∈ obj i := by
  constructor
  · rintro ⟨π, hπ, he, hg, hne⟩
    have hπeq : π = G.outcome hser σ := hπ.unique (G.isOutcome_outcome hser σ)
    subst hπeq
    exact ⟨he, hg, fun i σ' h1 h2 => hne i σ' _ (G.isOutcome_outcome hser _) h1 h2⟩
  · rintro ⟨he, hg, hne⟩
    refine ⟨G.outcome hser σ, G.isOutcome_outcome hser σ, he, hg, fun i σ' π' hπ' h1 h2 => ?_⟩
    rw [hπ'.unique (G.isOutcome_outcome hser _)] at h1 h2
    exact hne i σ' h1 h2

end Arena

end Papers.arxiv_2207_09707

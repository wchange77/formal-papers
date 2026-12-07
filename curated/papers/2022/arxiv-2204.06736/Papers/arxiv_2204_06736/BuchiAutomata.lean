module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Bolotov, "On the Expressive Power
   of the Normal Form for Branching-Time Temporal Logics", arXiv:2204.06736,
   https://arxiv.org/abs/2204.06736, DOI: https://doi.org/10.4204/EPTCS.358.19. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.InfOcc
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2204_06736.Trees

import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Büchi Tree Automata

Formalizes Section 4 (`subsection-buchi-automaton`) of Alexander Bolotov,
"On the Expressive Power of the Normal Form for Branching-Time Temporal Logics"
(`arXiv:2204.06736`, `main.tex:545-587`).

## Main definitions

- `BuchiTreeAutomaton`: a nondeterministic Büchi tree automaton
  `B = ⟨Sigma, D, S, δ, F₀, F_B⟩` on infinite ordered trees (`buchi-automaton-def`,
  `main.tex:548-570`).
- `BuchiTreeAutomaton.IsRun`: a run `τ_B : T → S` conforming to `F₀` and `δ`
  (`main.tex:574-580`).
- `BuchiTreeAutomaton.IsAcceptingRun`: a successful (accepting) run whose infinite branches each
  visit some state in `F_B` infinitely often (`main.tex:582-586`).
- `BuchiTreeAutomaton.HasAcceptingRun`: non-emptiness of the tree language recognized by `B`.

## Main results

- `BuchiTreeAutomaton.isAcceptingRun_iff_frequently`: for finite state spaces, visiting some
  accepting state infinitely often per branch is equivalent to visiting `F_B` frequently on every
  branch.
-/

public section

namespace Papers.arxiv_2204_06736

open Cslib Filter

universe u v

/-- A Büchi tree automaton `B = ⟨Alpha, D, State, δ, F₀, F_B⟩` on infinite ordered trees
(`buchi-automaton-def`, `main.tex:548-570`). -/
@[ext]
structure BuchiTreeAutomaton (Alpha : Type u) (State : Type v) where
  /-- Finite set `D` of permitted positive branching degrees. -/
  degrees : Finset ℕ
  /-- Every permitted branching degree is strictly positive (infinite `ω`-trees are serial). -/
  degrees_pos : ∀ d ∈ degrees, 0 < d
  /-- Set `F₀ ⊆ State` of initial states. -/
  init : Set State
  /-- Nondeterministic transition function `δ(s, σ, d) ⊆ State^d` for `d ∈ D`. -/
  trans : State → Alpha → (d : ℕ) → d ∈ degrees → Set (Fin d → State)
  /-- Set `F_B ⊆ State` of accepting states. -/
  accept : Set State

namespace BuchiTreeAutomaton

variable {Alpha : Type u} {State : Type v} (B : BuchiTreeAutomaton Alpha State)

/-- A run `τ_B : T.Node → State` of `B` over an `Alpha`-labelled infinite tree `(T, L)`
(`main.tex:574-580`). -/
def IsRun (T : BranchingTree B.degrees) (L : T.Node → Alpha) (run : T.Node → State) : Prop :=
  run T.root ∈ B.init ∧
    ∀ x : T.Node,
      (fun k : Fin (T.deg x) ↦ run (T.child x k)) ∈ B.trans (run x) (L x) (T.deg x) (T.deg_mem x)

/-- A run `τ_B` is successful (accepting) if on every infinite branch of `T`, some accepting
state `s ∈ F_B` occurs infinitely often (`main.tex:582-584`). -/
def IsAcceptingRun (T : BranchingTree B.degrees) (L : T.Node → Alpha)
    (run : T.Node → State) : Prop :=
  B.IsRun T L run ∧
    ∀ π : ωSequence T.Node, T.IsFullpath π →
      ∃ s ∈ B.accept, s ∈ (π.map run).infOcc

/-- `B` accepts the `Alpha`-labelled infinite tree `(T, L)` if it admits an accepting run over
`(T, L)` (`main.tex:584-586`). -/
def Accepts (T : BranchingTree B.degrees) (L : T.Node → Alpha) : Prop :=
  ∃ run : T.Node → State, B.IsAcceptingRun T L run

/-- `B` has an accepting run (its recognized language of infinite trees is nonempty)
(`main.tex:584-586`). -/
def HasAcceptingRun : Prop :=
  ∃ (T : BranchingTree B.degrees) (L : T.Node → Alpha), B.Accepts T L

/-- Characterization of `B.IsRun`. -/
theorem isRun_iff (T : BranchingTree B.degrees) (L : T.Node → Alpha) (run : T.Node → State) :
    B.IsRun T L run ↔
      run T.root ∈ B.init ∧
        ∀ x : T.Node,
          (fun k : Fin (T.deg x) ↦ run (T.child x k)) ∈
            B.trans (run x) (L x) (T.deg x) (T.deg_mem x) := by rfl

/-- Characterization of `B.IsAcceptingRun`. -/
theorem isAcceptingRun_iff (T : BranchingTree B.degrees) (L : T.Node → Alpha)
    (run : T.Node → State) :
    B.IsAcceptingRun T L run ↔
      B.IsRun T L run ∧
        ∀ π : ωSequence T.Node, T.IsFullpath π →
          ∃ s ∈ B.accept, s ∈ (π.map run).infOcc := by rfl

/-- Characterization of `B.Accepts`. -/
theorem accepts_iff (T : BranchingTree B.degrees) (L : T.Node → Alpha) :
    B.Accepts T L ↔ ∃ run : T.Node → State, B.IsAcceptingRun T L run := by rfl

/-- Characterization of `B.HasAcceptingRun`. -/
theorem hasAcceptingRun_iff :
    B.HasAcceptingRun ↔
      ∃ (T : BranchingTree B.degrees) (L : T.Node → Alpha) (run : T.Node → State),
        B.IsAcceptingRun T L run := by rfl

/-- For a finite state space, an accepting run is equivalently a run whose every fullpath visits
`B.accept` infinitely often (`∀ n, ∃ m ≥ n, run (π m) ∈ B.accept`). -/
theorem isAcceptingRun_iff_frequently [Finite State]
    (T : BranchingTree B.degrees) (L : T.Node → Alpha) (run : T.Node → State) :
    B.IsAcceptingRun T L run ↔
      B.IsRun T L run ∧
        ∀ π : ωSequence T.Node, T.IsFullpath π →
          ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ run (π m) ∈ B.accept := by
  constructor
  · rintro ⟨hrun, hacc⟩
    refine ⟨hrun, fun π hπ ↦ ?_⟩
    rcases hacc π hπ with ⟨s, hs, hinf⟩
    have hfreq : ∃ᶠ k in atTop, run (π k) ∈ B.accept := by
      refine hinf.mono fun k hk ↦ ?_
      have hk' : run (π k) = s := by simpa [ωSequence.get_map] using hk
      exact hk' ▸ hs
    exact Filter.frequently_atTop.1 hfreq
  · rintro ⟨hrun, hfreq⟩
    refine ⟨hrun, fun π hπ ↦ ?_⟩
    have hf : ∃ᶠ k in atTop, (π.map run) k ∈ B.accept :=
      Filter.frequently_atTop.2 (hfreq π hπ)
    exact ωSequence.frequently_in_finite_type.1 hf

/-- If `B` has no permitted branching degrees, no tree exists and `B` has no accepting run. -/
theorem not_hasAcceptingRun_of_degrees_empty (h : B.degrees = ∅) : ¬ B.HasAcceptingRun := by
  rintro ⟨T, _, _, _, _⟩
  have hne : B.degrees.Nonempty := ⟨T.deg T.root, T.deg_mem T.root⟩
  simp [h] at hne

/-- If `B` has an accepting run, then `B.degrees` is nonempty. -/
theorem degrees_nonempty_of_hasAcceptingRun (h : B.HasAcceptingRun) : B.degrees.Nonempty := by
  rcases h with ⟨T, _, _, _, _⟩
  exact ⟨T.deg T.root, T.deg_mem T.root⟩

end BuchiTreeAutomaton

attribute [nolint defsWithUnderscore]
  BuchiTreeAutomaton.degrees BuchiTreeAutomaton.init BuchiTreeAutomaton.trans
  BuchiTreeAutomaton.accept BuchiTreeAutomaton.IsRun BuchiTreeAutomaton.IsAcceptingRun
  BuchiTreeAutomaton.Accepts BuchiTreeAutomaton.HasAcceptingRun

end Papers.arxiv_2204_06736

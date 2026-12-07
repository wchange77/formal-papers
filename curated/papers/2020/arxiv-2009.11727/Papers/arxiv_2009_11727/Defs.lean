module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ogbo Ndidi Bianca, Aiman Elgarig, The Anh
   Han, "Evolution of Coordination in Pairwise and Multi-player Interactions via Prior
   Commitments", arXiv:2009.11727 (v2), https://arxiv.org/abs/2009.11727. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.SymmetricGame
public import PaperLib.Optimization.GameTheory.EvolutionaryStability
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Technology Adoption Coordination Games

This module formalizes the foundational game models from Ogbo Ndidi Bianca, Aiman Elgarig, and
The Anh Han, *"Evolution of Coordination in Pairwise and Multi-player Interactions via Prior
Commitments"* (arXiv:2009.11727v2), proved entirely under standard Lean axioms:

1. **Two-player Technology Adoption (TD) game without commitments**: strategy space `TechChoice`,
   payoff entries `tdEntryA`–`tdEntryD`, symmetric payoff `tdPayoff`, bridge to
   `GameTheory.twoPlayerSymmGame`, and pure Nash equilibrium characterization.
2. **Two-player TD game with prior commitments**: eight-strategy space `PairwiseStrategy`,
   payoff matrix `pairwiseCommitPayoff`, fair-agreement condition `IsFairAgreement`, and its
   derivation and payoff-equalization properties.
3. **Multi-player TD game**: benefit fractions `multiFractionH` and `multiFractionL`, group
   payoffs `multiPayoffH` and `multiPayoffL`, optimal average group payoff `optimalGroupPayoff`,
   two-player recovery under scaled competitiveness, optimality of the target split, and the
   six-strategy space `MultiStrategy` for multi-player commitment interactions.
-/

namespace Papers.arxiv_2009_11727

open GameTheory

public section

/-! ### Two-player Technology Adoption Game without Commitments -/

/-- Pure technology choices in the baseline technology adoption (TD) game: high-benefit (`high`)
or low-benefit (`low`) technology. -/
inductive TechChoice : Type
  | high | low
  deriving DecidableEq, Repr

instance : Nonempty TechChoice := ⟨.high⟩
instance : Nontrivial TechChoice := ⟨.high, .low, by decide⟩

instance : Fintype TechChoice where
  elems := {.high, .low}
  complete := fun x => by cases x <;> simp

@[simp]
theorem univ_techChoice : (Finset.univ : Finset TechChoice) = {.high, .low} := by rfl

@[simp]
theorem card_techChoice : Fintype.card TechChoice = 2 := by decide

/-- Payoff `a = α * bH - cH` when both players adopt the high-benefit technology. -/
def tdEntryA (bH cH α : ℝ) : ℝ := α * bH - cH

/-- Payoff `b = bH - cH` when the row player adopts high-benefit and the co-player adopts
low-benefit technology. -/
def tdEntryB (bH cH : ℝ) : ℝ := bH - cH

/-- Payoff `c = bL - cL` when the row player adopts low-benefit and the co-player adopts
high-benefit technology. -/
def tdEntryC (bL cL : ℝ) : ℝ := bL - cL

/-- Payoff `d = α * bL - cL` when both players adopt the low-benefit technology. -/
def tdEntryD (bL cL α : ℝ) : ℝ := α * bL - cL

theorem tdEntryA_def : tdEntryA = fun bH cH α ↦ α * bH - cH := by rfl

@[simp, grind =]
theorem tdEntryA_apply (bH cH α : ℝ) : tdEntryA bH cH α = α * bH - cH := by rfl

theorem tdEntryB_def : tdEntryB = fun bH cH ↦ bH - cH := by rfl

@[simp, grind =]
theorem tdEntryB_apply (bH cH : ℝ) : tdEntryB bH cH = bH - cH := by rfl

theorem tdEntryC_def : tdEntryC = fun bL cL ↦ bL - cL := by rfl

@[simp, grind =]
theorem tdEntryC_apply (bL cL : ℝ) : tdEntryC bL cL = bL - cL := by rfl

theorem tdEntryD_def : tdEntryD = fun bL cL α ↦ α * bL - cL := by rfl

@[simp, grind =]
theorem tdEntryD_apply (bL cL α : ℝ) : tdEntryD bL cL α = α * bL - cL := by rfl

/-- When the market is competitive (`α < 1`) and the high-benefit technology yields positive
gross benefit (`0 < bH`), mutual high adoption gives strictly lower payoff than coordinating. -/
theorem tdEntryA_lt_tdEntryB {bH cH α : ℝ} (hbH : 0 < bH) (hα : α < 1) :
    tdEntryA bH cH α < tdEntryB bH cH := by
  simp only [tdEntryA_apply, tdEntryB_apply]
  nlinarith

/-- When the market is competitive (`α < 1`) and the low-benefit technology yields positive
gross benefit (`0 < bL`), mutual low adoption gives strictly lower payoff than coordinating. -/
theorem tdEntryD_lt_tdEntryC {bL cL α : ℝ} (hbL : 0 < bL) (hα : α < 1) :
    tdEntryD bL cL α < tdEntryC bL cL := by
  simp only [tdEntryD_apply, tdEntryC_apply]
  nlinarith

/-- Symmetric two-player payoff matrix of the baseline technology adoption (TD) game. -/
def tdPayoff (bH bL cH cL α : ℝ) : TechChoice → TechChoice → ℝ
  | .high, .high => tdEntryA bH cH α
  | .high, .low  => tdEntryB bH cH
  | .low,  .high => tdEntryC bL cL
  | .low,  .low  => tdEntryD bL cL α

theorem tdPayoff_def (bH bL cH cL α : ℝ) :
    tdPayoff bH bL cH cL α = fun s t ↦
      match s, t with
      | .high, .high => α * bH - cH
      | .high, .low  => bH - cH
      | .low,  .high => bL - cL
      | .low,  .low  => α * bL - cL := by
  funext s t; cases s <;> cases t <;> rfl

@[simp, grind =]
theorem tdPayoff_high_high (bH bL cH cL α : ℝ) :
    tdPayoff bH bL cH cL α .high .high = α * bH - cH := by rfl

@[simp, grind =]
theorem tdPayoff_high_low (bH bL cH cL α : ℝ) :
    tdPayoff bH bL cH cL α .high .low = bH - cH := by rfl

@[simp, grind =]
theorem tdPayoff_low_high (bH bL cH cL α : ℝ) :
    tdPayoff bH bL cH cL α .low .high = bL - cL := by rfl

@[simp, grind =]
theorem tdPayoff_low_low (bH bL cH cL α : ℝ) :
    tdPayoff bH bL cH cL α .low .low = α * bL - cL := by rfl

theorem tdPayoff_high_high_eq_entryA (bH bL cH cL α : ℝ) :
    tdPayoff bH bL cH cL α .high .high = tdEntryA bH cH α := by rfl

theorem tdPayoff_high_low_eq_entryB (bH bL cH cL α : ℝ) :
    tdPayoff bH bL cH cL α .high .low = tdEntryB bH cH := by rfl

theorem tdPayoff_low_high_eq_entryC (bH bL cH cL α : ℝ) :
    tdPayoff bH bL cH cL α .low .high = tdEntryC bL cL := by rfl

theorem tdPayoff_low_low_eq_entryD (bH bL cH cL α : ℝ) :
    tdPayoff bH bL cH cL α .low .low = tdEntryD bL cL α := by rfl

/-- The two-player TD game constructed via `GameTheory.twoPlayerSymmGame` is permutation
invariant. -/
theorem isPermInvariant_tdGame (bH bL cH cL α : ℝ) :
    IsPermInvariant (twoPlayerSymmGame (tdPayoff bH bL cH cL α)) :=
  isPermInvariant_twoPlayerSymmGame (tdPayoff bH bL cH cL α)

/-- Exact characterization of `(high, high)` being a pure Nash equilibrium of the baseline
two-player TD game. -/
theorem isNashEquilibrium_tdGame_high_high_iff (bH bL cH cL α : ℝ) :
    IsNashEquilibrium (twoPlayerSymmGame (tdPayoff bH bL cH cL α)) ![.high, .high] ↔
      tdEntryC bL cL ≤ tdEntryA bH cH α := by
  have hconst : (![.high, .high] : Fin 2 → TechChoice) = fun _ ↦ .high := by
    ext i; fin_cases i <;> rfl
  rw [hconst, isNashEquilibrium_const_twoPlayerSymmGame_iff]
  constructor
  · intro h; simpa [tdEntryC_apply, tdEntryA_apply] using h .low
  · intro h y; cases y
    · exact le_rfl
    · simpa [tdEntryC_apply, tdEntryA_apply] using h

/-- Exact characterization of `(low, low)` being a pure Nash equilibrium of the baseline
two-player TD game. -/
theorem isNashEquilibrium_tdGame_low_low_iff (bH bL cH cL α : ℝ) :
    IsNashEquilibrium (twoPlayerSymmGame (tdPayoff bH bL cH cL α)) ![.low, .low] ↔
      tdEntryB bH cH ≤ tdEntryD bL cL α := by
  have hconst : (![.low, .low] : Fin 2 → TechChoice) = fun _ ↦ .low := by
    ext i; fin_cases i <;> rfl
  rw [hconst, isNashEquilibrium_const_twoPlayerSymmGame_iff]
  constructor
  · intro h; simpa [tdEntryB_apply, tdEntryD_apply] using h .high
  · intro h y; cases y
    · simpa [tdEntryB_apply, tdEntryD_apply] using h
    · exact le_rfl

/-- Exact characterization of `(high, low)` being a pure Nash equilibrium of the baseline
two-player TD game. -/
theorem isNashEquilibrium_tdGame_high_low_iff (bH bL cH cL α : ℝ) :
    IsNashEquilibrium (twoPlayerSymmGame (tdPayoff bH bL cH cL α)) ![.high, .low] ↔
      tdEntryD bL cL α ≤ tdEntryB bH cH ∧ tdEntryA bH cH α ≤ tdEntryC bL cL := by
  rw [isNashEquilibrium_iff]
  constructor
  · intro h
    exact ⟨by simpa [twoPlayerSymmGame_zero] using h 0 .low,
      by simpa [twoPlayerSymmGame_one] using h 1 .high⟩
  · rintro ⟨hd, ha⟩ i y
    fin_cases i <;> cases y
    · simp [twoPlayerSymmGame_zero]
    · simpa [twoPlayerSymmGame_zero] using hd
    · simpa [twoPlayerSymmGame_one] using ha
    · simp [twoPlayerSymmGame_one]

/-- Exact characterization of `(low, high)` being a pure Nash equilibrium of the baseline
two-player TD game. -/
theorem isNashEquilibrium_tdGame_low_high_iff (bH bL cH cL α : ℝ) :
    IsNashEquilibrium (twoPlayerSymmGame (tdPayoff bH bL cH cL α)) ![.low, .high] ↔
      tdEntryD bL cL α ≤ tdEntryB bH cH ∧ tdEntryA bH cH α ≤ tdEntryC bL cL := by
  rw [isNashEquilibrium_iff]
  constructor
  · intro h
    exact ⟨by simpa [twoPlayerSymmGame_one] using h 1 .low,
      by simpa [twoPlayerSymmGame_zero] using h 0 .high⟩
  · rintro ⟨hd, ha⟩ i y
    fin_cases i <;> cases y
    · simpa [twoPlayerSymmGame_zero] using ha
    · simp [twoPlayerSymmGame_zero]
    · simp [twoPlayerSymmGame_one]
    · simpa [twoPlayerSymmGame_one] using hd

/-- In the anti-coordination regime where `a ≤ c ≤ b` and `d < c`, the coordinated profile
`(high, low)` is a pure Nash equilibrium of the two-player TD game. -/
theorem isNashEquilibrium_tdGame_high_low {bH bL cH cL α : ℝ}
    (hbL : 0 < bL) (hα : α < 1) (hcb : tdEntryC bL cL ≤ tdEntryB bH cH)
    (hac : tdEntryA bH cH α ≤ tdEntryC bL cL) :
    IsNashEquilibrium (twoPlayerSymmGame (tdPayoff bH bL cH cL α)) ![.high, .low] := by
  rw [isNashEquilibrium_tdGame_high_low_iff]
  exact ⟨(tdEntryD_lt_tdEntryC hbL hα).le.trans hcb, hac⟩

/-- In the anti-coordination regime where `a ≤ c ≤ b` and `d < c`, the coordinated profile
`(low, high)` is a pure Nash equilibrium of the two-player TD game. -/
theorem isNashEquilibrium_tdGame_low_high {bH bL cH cL α : ℝ}
    (hbL : 0 < bL) (hα : α < 1) (hcb : tdEntryC bL cL ≤ tdEntryB bH cH)
    (hac : tdEntryA bH cH α ≤ tdEntryC bL cL) :
    IsNashEquilibrium (twoPlayerSymmGame (tdPayoff bH bL cH cL α)) ![.low, .high] := by
  rw [isNashEquilibrium_tdGame_low_high_iff]
  exact ⟨(tdEntryD_lt_tdEntryC hbL hα).le.trans hcb, hac⟩

/-- When mutual high adoption yields strictly less than low adoption against high (`a < c`),
`(high, high)` is not a pure Nash equilibrium of the two-player TD game. -/
theorem not_isNashEquilibrium_tdGame_high_high {bH bL cH cL α : ℝ}
    (hac : tdEntryA bH cH α < tdEntryC bL cL) :
    ¬ IsNashEquilibrium (twoPlayerSymmGame (tdPayoff bH bL cH cL α)) ![.high, .high] := by
  rw [isNashEquilibrium_tdGame_high_high_iff]
  linarith

/-- Whenever `0 < bL`, `α < 1`, and `c ≤ b`, the mutual low-adoption profile `(low, low)` is
never a pure Nash equilibrium of the two-player TD game. -/
theorem not_isNashEquilibrium_tdGame_low_low {bH bL cH cL α : ℝ}
    (hbL : 0 < bL) (hα : α < 1) (hcb : tdEntryC bL cL ≤ tdEntryB bH cH) :
    ¬ IsNashEquilibrium (twoPlayerSymmGame (tdPayoff bH bL cH cL α)) ![.low, .low] := by
  rw [isNashEquilibrium_tdGame_low_low_iff]
  have hdc : tdEntryD bL cL α < tdEntryC bL cL := tdEntryD_lt_tdEntryC hbL hα
  linarith

/-! ### Two-player TD Game with Prior Commitments -/

/-- The eight pure strategies in the pairwise technology adoption game with prior commitments:
commitment proposers (`hp`, `lp`), non-acceptors (`hn`, `ln`), non-proposing acceptors (`hc`,
`lc`), and fake committers (`hf`, `lf`). -/
inductive PairwiseStrategy : Type
  | hp | lp | hn | ln | hc | lc | hf | lf
  deriving DecidableEq, Repr

instance : Nonempty PairwiseStrategy := ⟨.hp⟩
instance : Nontrivial PairwiseStrategy := ⟨.hp, .lp, by decide⟩

instance : Fintype PairwiseStrategy where
  elems := {.hp, .lp, .hn, .ln, .hc, .lc, .hf, .lf}
  complete := fun s => by cases s <;> simp

@[simp]
theorem univ_pairwiseStrategy :
    (Finset.univ : Finset PairwiseStrategy) =
      {.hp, .lp, .hn, .ln, .hc, .lc, .hf, .lf} := by rfl

@[simp]
theorem card_pairwiseStrategy : Fintype.card PairwiseStrategy = 8 := by decide

/-- Average payoff matrix of the eight-strategy pairwise technology adoption game with prior
commitments, arrangement cost `ε`, breach compensation `δ`, and agreement transfers `θ₁`, `θ₂`. -/
noncomputable def pairwiseCommitPayoff (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    PairwiseStrategy → PairwiseStrategy → ℝ
  | .hp, .hp => (tdEntryB bH cH + tdEntryC bL cL - ε) / 2
  | .hp, .lp => (2 * tdEntryB bH cH - ε - (θ₁ + θ₂)) / 2
  | .hp, .hn => tdEntryA bH cH α
  | .hp, .ln => tdEntryB bH cH
  | .hp, .hc | .hp, .lc => tdEntryB bH cH - ε - θ₁
  | .hp, .hf | .hp, .lf => tdEntryA bH cH α - ε + δ
  | .lp, .hp => (2 * tdEntryC bL cL - ε + (θ₁ + θ₂)) / 2
  | .lp, .lp => (tdEntryB bH cH + tdEntryC bL cL - ε) / 2
  | .lp, .hn => tdEntryA bH cH α
  | .lp, .ln => tdEntryB bH cH
  | .lp, .hc | .lp, .lc => tdEntryC bL cL - ε + θ₂
  | .lp, .hf | .lp, .lf => tdEntryD bL cL α - ε + δ
  | .hn, .hp | .hn, .lp | .hn, .hn | .hn, .hc | .hn, .hf => tdEntryA bH cH α
  | .hn, .ln | .hn, .lc | .hn, .lf => tdEntryB bH cH
  | .ln, .hp | .ln, .lp | .ln, .hn | .ln, .hc | .ln, .hf => tdEntryC bL cL
  | .ln, .ln | .ln, .lc | .ln, .lf => tdEntryD bL cL α
  | .hc, .hp => tdEntryC bL cL + θ₁
  | .hc, .lp => tdEntryB bH cH - θ₂
  | .hc, .hn | .hc, .hc | .hc, .hf => tdEntryA bH cH α
  | .hc, .ln | .hc, .lc | .hc, .lf => tdEntryB bH cH
  | .lc, .hp => tdEntryC bL cL + θ₁
  | .lc, .lp => tdEntryB bH cH - θ₂
  | .lc, .hn | .lc, .hc | .lc, .hf => tdEntryC bL cL
  | .lc, .ln | .lc, .lc | .lc, .lf => tdEntryD bL cL α
  | .hf, .hp => tdEntryA bH cH α - δ
  | .hf, .lp => tdEntryD bL cL α - δ
  | .hf, .hn | .hf, .hc | .hf, .hf => tdEntryA bH cH α
  | .hf, .ln | .hf, .lc | .hf, .lf => tdEntryB bH cH
  | .lf, .hp => tdEntryA bH cH α - δ
  | .lf, .lp => tdEntryD bL cL α - δ
  | .lf, .hn | .lf, .hc | .lf, .hf => tdEntryC bL cL
  | .lf, .ln | .lf, .lc | .lf, .lf => tdEntryD bL cL α

/-- Row-wise payoff formula for `hp` in the pairwise commitment game. -/
@[simp, grind =]
theorem pairwiseCommitPayoff_hp (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) (t : PairwiseStrategy) :
    pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ .hp t =
      match t with
      | .hp => ((bH - cH) + (bL - cL) - ε) / 2
      | .lp => (2 * (bH - cH) - ε - (θ₁ + θ₂)) / 2
      | .hn => α * bH - cH
      | .ln => bH - cH
      | .hc | .lc => (bH - cH) - ε - θ₁
      | .hf | .lf => (α * bH - cH) - ε + δ := by
  cases t <;> rfl

/-- Row-wise payoff formula for `lp` in the pairwise commitment game. -/
@[simp, grind =]
theorem pairwiseCommitPayoff_lp (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) (t : PairwiseStrategy) :
    pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ .lp t =
      match t with
      | .hp => (2 * (bL - cL) - ε + (θ₁ + θ₂)) / 2
      | .lp => ((bH - cH) + (bL - cL) - ε) / 2
      | .hn => α * bH - cH
      | .ln => bH - cH
      | .hc | .lc => (bL - cL) - ε + θ₂
      | .hf | .lf => (α * bL - cL) - ε + δ := by
  cases t <;> rfl

/-- Row-wise payoff formula for `hn` in the pairwise commitment game. -/
@[simp, grind =]
theorem pairwiseCommitPayoff_hn (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) (t : PairwiseStrategy) :
    pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ .hn t =
      match t with
      | .hp | .lp | .hn | .hc | .hf => α * bH - cH
      | .ln | .lc | .lf => bH - cH := by
  cases t <;> rfl

/-- Row-wise payoff formula for `ln` in the pairwise commitment game. -/
@[simp, grind =]
theorem pairwiseCommitPayoff_ln (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) (t : PairwiseStrategy) :
    pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ .ln t =
      match t with
      | .hp | .lp | .hn | .hc | .hf => bL - cL
      | .ln | .lc | .lf => α * bL - cL := by
  cases t <;> rfl

/-- Row-wise payoff formula for `hc` in the pairwise commitment game. -/
@[simp, grind =]
theorem pairwiseCommitPayoff_hc (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) (t : PairwiseStrategy) :
    pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ .hc t =
      match t with
      | .hp => (bL - cL) + θ₁
      | .lp => (bH - cH) - θ₂
      | .hn | .hc | .hf => α * bH - cH
      | .ln | .lc | .lf => bH - cH := by
  cases t <;> rfl

/-- Row-wise payoff formula for `lc` in the pairwise commitment game. -/
@[simp, grind =]
theorem pairwiseCommitPayoff_lc (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) (t : PairwiseStrategy) :
    pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ .lc t =
      match t with
      | .hp => (bL - cL) + θ₁
      | .lp => (bH - cH) - θ₂
      | .hn | .hc | .hf => bL - cL
      | .ln | .lc | .lf => α * bL - cL := by
  cases t <;> rfl

/-- Row-wise payoff formula for `hf` in the pairwise commitment game. -/
@[simp, grind =]
theorem pairwiseCommitPayoff_hf (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) (t : PairwiseStrategy) :
    pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ .hf t =
      match t with
      | .hp => (α * bH - cH) - δ
      | .lp => (α * bL - cL) - δ
      | .hn | .hc | .hf => α * bH - cH
      | .ln | .lc | .lf => bH - cH := by
  cases t <;> rfl

/-- Row-wise payoff formula for `lf` in the pairwise commitment game. -/
@[simp, grind =]
theorem pairwiseCommitPayoff_lf (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) (t : PairwiseStrategy) :
    pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ .lf t =
      match t with
      | .hp => (α * bH - cH) - δ
      | .lp => (α * bL - cL) - δ
      | .hn | .hc | .hf => bL - cL
      | .ln | .lc | .lf => α * bL - cL := by
  cases t <;> rfl

/-- The two-player commitment game constructed via `GameTheory.twoPlayerSymmGame` is permutation
invariant. -/
theorem isPermInvariant_pairwiseCommitGame (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    IsPermInvariant (twoPlayerSymmGame (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂)) :=
  isPermInvariant_twoPlayerSymmGame _

/-- When two `hp` players meet, each proposes half the time and accepts half the time. -/
theorem pairwiseCommitPayoff_hp_hp_eq_avg (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ .hp .hp =
      (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ .hp .hc +
        pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ .hc .hp) / 2 := by
  simp only [pairwiseCommitPayoff_hp, pairwiseCommitPayoff_hc]; ring

/-- When `hp` meets `lp`, `hp` receives the average of proposing to an acceptor and accepting
a proposal from `lp`. -/
theorem pairwiseCommitPayoff_hp_lp_eq_avg (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ .hp .lp =
      (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ .hp .hc +
        pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ .hc .lp) / 2 := by
  simp only [pairwiseCommitPayoff_hp, pairwiseCommitPayoff_hc]; ring

/-- When `lp` meets `hp`, `lp` receives the average of proposing to an acceptor and accepting
a proposal from `hp`. -/
theorem pairwiseCommitPayoff_lp_hp_eq_avg (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ .lp .hp =
      (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ .lp .hc +
        pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ .hc .hp) / 2 := by
  simp only [pairwiseCommitPayoff_lp, pairwiseCommitPayoff_hc]; ring

/-- Fair-agreement condition on the side-payment compensations `θ₁` and `θ₂`, equalizing the
honoured commitment payoff of proposers and acceptors after accounting for arrangement cost `ε`. -/
def IsFairAgreement (bH bL cH cL ε θ₁ θ₂ : ℝ) : Prop :=
  θ₁ = (tdEntryB bH cH - tdEntryC bL cL - ε) / 2 ∧
  θ₂ = (tdEntryB bH cH - tdEntryC bL cL + ε) / 2

theorem isFairAgreement_def (bH bL cH cL ε θ₁ θ₂ : ℝ) :
    IsFairAgreement bH bL cH cL ε θ₁ θ₂ =
      (θ₁ = (tdEntryB bH cH - tdEntryC bL cL - ε) / 2 ∧
        θ₂ = (tdEntryB bH cH - tdEntryC bL cL + ε) / 2) := by rfl

@[simp, grind =]
theorem isFairAgreement_iff (bH bL cH cL ε θ₁ θ₂ : ℝ) :
    IsFairAgreement bH bL cH cL ε θ₁ θ₂ ↔
      θ₁ = ((bH - cH) - (bL - cL) - ε) / 2 ∧
      θ₂ = ((bH - cH) - (bL - cL) + ε) / 2 := by rfl

theorem isFairAgreement_iff_entries (bH bL cH cL ε θ₁ θ₂ : ℝ) :
    IsFairAgreement bH bL cH cL ε θ₁ θ₂ ↔
      θ₁ = (tdEntryB bH cH - tdEntryC bL cL - ε) / 2 ∧
      θ₂ = (tdEntryB bH cH - tdEntryC bL cL + ε) / 2 := by rfl

/-- Under a fair agreement, the sum `θ₁ + θ₂` equals `b - c`. -/
theorem IsFairAgreement.sum_eq {bH bL cH cL ε θ₁ θ₂ : ℝ}
    (h : IsFairAgreement bH bL cH cL ε θ₁ θ₂) :
    θ₁ + θ₂ = (bH - cH) - (bL - cL) := by
  rw [isFairAgreement_iff] at h
  linarith

/-- Equalizing the payoffs of `hp` and `hc` in their mutual interaction holds if and only if
`θ₁ = (b - c - ε) / 2`. -/
theorem pairwiseCommitPayoff_hp_hc_eq_hc_hp_iff (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ .hp .hc =
        pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ .hc .hp ↔
      θ₁ = (tdEntryB bH cH - tdEntryC bL cL - ε) / 2 := by
  simp only [pairwiseCommitPayoff_hp, pairwiseCommitPayoff_hc, tdEntryB_apply, tdEntryC_apply]
  constructor <;> intro h <;> linarith

/-- Equalizing the payoffs of `lp` and `lc` in their mutual interaction holds if and only if
`θ₂ = (b - c + ε) / 2`. -/
theorem pairwiseCommitPayoff_lp_lc_eq_lc_lp_iff (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ .lp .lc =
        pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ .lc .lp ↔
      θ₂ = (tdEntryB bH cH - tdEntryC bL cL + ε) / 2 := by
  simp only [pairwiseCommitPayoff_lp, pairwiseCommitPayoff_lc, tdEntryB_apply, tdEntryC_apply]
  constructor <;> intro h <;> linarith

/-- An agreement is fair if and only if both `hp` vs `hc` and `lp` vs `lc` yield equal payoffs
to proposer and acceptor. -/
theorem isFairAgreement_iff_equal_honoured_payoffs (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    IsFairAgreement bH bL cH cL ε θ₁ θ₂ ↔
      pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ .hp .hc =
          pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ .hc .hp ∧
      pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ .lp .lc =
          pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ .lc .lp := by
  rw [isFairAgreement_iff_entries, pairwiseCommitPayoff_hp_hc_eq_hc_hp_iff,
    pairwiseCommitPayoff_lp_lc_eq_lc_lp_iff]

/-- Under a fair agreement, every interaction among proposers (`hp`, `lp`) and acceptors (`hc`,
`lc`) in which at least one player proposes yields the common fair payoff `(b + c - ε) / 2`. -/
theorem IsFairAgreement.payoff_eq_fair {bH bL cH cL α ε δ θ₁ θ₂ : ℝ}
    (h : IsFairAgreement bH bL cH cL ε θ₁ θ₂) {s t : PairwiseStrategy}
    (hs : s = .hp ∨ s = .lp ∨ s = .hc ∨ s = .lc)
    (ht : t = .hp ∨ t = .lp ∨ t = .hc ∨ t = .lc)
    (hprop : s = .hp ∨ s = .lp ∨ t = .hp ∨ t = .lp) :
    pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ s t =
      ((bH - cH) + (bL - cL) - ε) / 2 := by
  rw [isFairAgreement_iff] at h
  rcases h with ⟨h₁, h₂⟩
  rcases hs with rfl | rfl | rfl | rfl <;>
    rcases ht with rfl | rfl | rfl | rfl <;>
    simp only [pairwiseCommitPayoff_hp, pairwiseCommitPayoff_lp, pairwiseCommitPayoff_hc,
      pairwiseCommitPayoff_lc] <;>
    first
    | linarith
    | (exfalso; rcases hprop with h' | h' | h' | h' <;> cases h')

/-- Under a fair agreement, `hp` and `lp` obtain identical payoffs when interacting with each
other, equal to `(b + c - ε) / 2`. -/
theorem IsFairAgreement.payoff_hp_lp_eq_lp_hp {bH bL cH cL α ε δ θ₁ θ₂ : ℝ}
    (h : IsFairAgreement bH bL cH cL ε θ₁ θ₂) :
    pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ .hp .lp =
      pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂ .lp .hp := by
  rw [h.payoff_eq_fair (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl),
    h.payoff_eq_fair (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl))]

/-! ### Multi-player Technology Adoption Game without Commitments -/

/-- Benefit fraction `α_H(k)` received by each adopter of the high-benefit technology in a group
of size `N` with demand threshold `μ` and `k` high-technology adopters. -/
noncomputable def multiFractionH (_N μ k : ℕ) (α : ℝ) : ℝ :=
  if k ≤ μ then 1 else α * (μ : ℝ) / (k : ℝ)

/-- Benefit fraction `α_L(k)` received by each adopter of the low-benefit technology in a group
of size `N` with demand threshold `μ` and `k` high-technology adopters. -/
noncomputable def multiFractionL (N μ k : ℕ) (α : ℝ) : ℝ :=
  if μ ≤ k then 1 else α * ((N : ℝ) - μ) / ((N : ℝ) - k)

theorem multiFractionH_def :
    multiFractionH = fun (_N μ k : ℕ) (α : ℝ) ↦
      if k ≤ μ then 1 else α * (μ : ℝ) / (k : ℝ) := by rfl

theorem multiFractionH_apply (N μ k : ℕ) (α : ℝ) :
    multiFractionH N μ k α = if k ≤ μ then 1 else α * (μ : ℝ) / (k : ℝ) := by rfl

@[simp, grind =]
theorem multiFractionH_of_le {N μ k : ℕ} (α : ℝ) (hk : k ≤ μ) :
    multiFractionH N μ k α = 1 := by
  rw [multiFractionH_apply]
  exact ite_eq_left_iff.mpr (fun h ↦ (h hk).elim)

@[simp, grind =]
theorem multiFractionH_of_gt {N μ k : ℕ} (α : ℝ) (hk : μ < k) :
    multiFractionH N μ k α = α * (μ : ℝ) / (k : ℝ) := by
  rw [multiFractionH_apply]
  exact ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hk h).elim)

theorem multiFractionL_def :
    multiFractionL = fun (N μ k : ℕ) (α : ℝ) ↦
      if μ ≤ k then 1 else α * ((N : ℝ) - μ) / ((N : ℝ) - k) := by rfl

theorem multiFractionL_apply (N μ k : ℕ) (α : ℝ) :
    multiFractionL N μ k α = if μ ≤ k then 1 else α * ((N : ℝ) - μ) / ((N : ℝ) - k) := by rfl

@[simp, grind =]
theorem multiFractionL_of_le {N μ k : ℕ} (α : ℝ) (hk : μ ≤ k) :
    multiFractionL N μ k α = 1 := by
  rw [multiFractionL_apply]
  exact ite_eq_left_iff.mpr (fun h ↦ (h hk).elim)

@[simp, grind =]
theorem multiFractionL_of_lt {N μ k : ℕ} (α : ℝ) (hk : k < μ) :
    multiFractionL N μ k α = α * ((N : ℝ) - μ) / ((N : ℝ) - k) := by
  rw [multiFractionL_apply]
  exact ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hk h).elim)

/-- Expected payoff `Π_H(k) = α_H(k) * bH - cH` of an adopter of the high-benefit technology in
a group of size `N` with demand threshold `μ` and `k` high-technology adopters. -/
noncomputable def multiPayoffH (N μ : ℕ) (bH cH α : ℝ) (k : ℕ) : ℝ :=
  multiFractionH N μ k α * bH - cH

/-- Expected payoff `Π_L(k) = α_L(k) * bL - cL` of an adopter of the low-benefit technology in
a group of size `N` with demand threshold `μ` and `k` high-technology adopters. -/
noncomputable def multiPayoffL (N μ : ℕ) (bL cL α : ℝ) (k : ℕ) : ℝ :=
  multiFractionL N μ k α * bL - cL

theorem multiPayoffH_def :
    multiPayoffH = fun (N μ : ℕ) (bH cH α : ℝ) (k : ℕ) ↦
      multiFractionH N μ k α * bH - cH := by rfl

theorem multiPayoffH_apply (N μ : ℕ) (bH cH α : ℝ) (k : ℕ) :
    multiPayoffH N μ bH cH α k = multiFractionH N μ k α * bH - cH := by rfl

@[simp, grind =]
theorem multiPayoffH_of_le {N μ k : ℕ} (bH cH α : ℝ) (hk : k ≤ μ) :
    multiPayoffH N μ bH cH α k = bH - cH := by
  simp [multiPayoffH_apply, multiFractionH_of_le _ hk]

@[simp, grind =]
theorem multiPayoffH_of_gt {N μ k : ℕ} (bH cH α : ℝ) (hk : μ < k) :
    multiPayoffH N μ bH cH α k = α * (μ : ℝ) / (k : ℝ) * bH - cH := by
  simp [multiPayoffH_apply, multiFractionH_of_gt _ hk]

theorem multiPayoffL_def :
    multiPayoffL = fun (N μ : ℕ) (bL cL α : ℝ) (k : ℕ) ↦
      multiFractionL N μ k α * bL - cL := by rfl

theorem multiPayoffL_apply (N μ : ℕ) (bL cL α : ℝ) (k : ℕ) :
    multiPayoffL N μ bL cL α k = multiFractionL N μ k α * bL - cL := by rfl

@[simp, grind =]
theorem multiPayoffL_of_le {N μ k : ℕ} (bL cL α : ℝ) (hk : μ ≤ k) :
    multiPayoffL N μ bL cL α k = bL - cL := by
  simp [multiPayoffL_apply, multiFractionL_of_le _ hk]

@[simp, grind =]
theorem multiPayoffL_of_lt {N μ k : ℕ} (bL cL α : ℝ) (hk : k < μ) :
    multiPayoffL N μ bL cL α k = α * ((N : ℝ) - μ) / ((N : ℝ) - k) * bL - cL := by
  simp [multiPayoffL_apply, multiFractionL_of_lt _ hk]

/-- Optimal average group payoff `A` achieved when exactly `μ` players adopt `H` and `N - μ`
players adopt `L`. -/
noncomputable def optimalGroupPayoff (N μ : ℕ) (bH bL cH cL : ℝ) : ℝ :=
  ((μ : ℝ) * (bH - cH) + ((N : ℝ) - μ) * (bL - cL)) / (N : ℝ)

theorem optimalGroupPayoff_def :
    optimalGroupPayoff = fun (N μ : ℕ) (bH bL cH cL : ℝ) ↦
      ((μ : ℝ) * (bH - cH) + ((N : ℝ) - μ) * (bL - cL)) / (N : ℝ) := by rfl

@[simp, grind =]
theorem optimalGroupPayoff_apply (N μ : ℕ) (bH bL cH cL : ℝ) :
    optimalGroupPayoff N μ bH bL cH cL =
      ((μ : ℝ) * (bH - cH) + ((N : ℝ) - μ) * (bL - cL)) / (N : ℝ) := by rfl

/-- Recovery of the pairwise `(H, H)` entry `a` from the multi-player payoff with `N = 2`,
`μ = 1`, `k = 2`, and scaled competitiveness `2 * α`. -/
theorem multiPayoffH_two_one_two (bH cH α : ℝ) :
    multiPayoffH 2 1 bH cH (2 * α) 2 = tdEntryA bH cH α := by
  rw [multiPayoffH_of_gt _ _ _ (by omega : (1 : ℕ) < 2), tdEntryA_apply]
  push_cast
  ring

/-- Recovery of the pairwise `(H, L)` entry `b` from the multi-player payoff with `N = 2`,
`μ = 1`, `k = 1`, and scaled competitiveness `2 * α`. -/
theorem multiPayoffH_two_one_one (bH cH α : ℝ) :
    multiPayoffH 2 1 bH cH (2 * α) 1 = tdEntryB bH cH := by
  rw [multiPayoffH_of_le _ _ _ (le_refl 1), tdEntryB_apply]

/-- Recovery of the pairwise `(L, H)` entry `c` from the multi-player payoff with `N = 2`,
`μ = 1`, `k = 1`, and scaled competitiveness `2 * α`. -/
theorem multiPayoffL_two_one_one (bL cL α : ℝ) :
    multiPayoffL 2 1 bL cL (2 * α) 1 = tdEntryC bL cL := by
  rw [multiPayoffL_of_le _ _ _ (le_refl 1), tdEntryC_apply]

/-- Recovery of the pairwise `(L, L)` entry `d` from the multi-player payoff with `N = 2`,
`μ = 1`, `k = 0`, and scaled competitiveness `2 * α`. -/
theorem multiPayoffL_two_one_zero (bL cL α : ℝ) :
    multiPayoffL 2 1 bL cL (2 * α) 0 = tdEntryD bL cL α := by
  rw [multiPayoffL_of_lt _ _ _ (by omega : (0 : ℕ) < 1), tdEntryD_apply]
  push_cast
  ring

/-- For `N = 2` and `μ = 1`, the optimal group payoff is `(b + c) / 2`. -/
theorem optimalGroupPayoff_two_one (bH bL cH cL : ℝ) :
    optimalGroupPayoff 2 1 bH bL cH cL = (tdEntryB bH cH + tdEntryC bL cL) / 2 := by
  simp only [optimalGroupPayoff_apply, tdEntryB_apply, tdEntryC_apply]
  push_cast
  ring

/-- When exactly `μ` players adopt `H`, the average group payoff equals `optimalGroupPayoff`. -/
theorem groupAvgPayoff_eq_optimalGroupPayoff_at_mu {N μ : ℕ} (bH bL cH cL α : ℝ)
    (hμN : μ ≤ N) :
    ((μ : ℝ) * multiPayoffH N μ bH cH α μ +
        ((N - μ : ℕ) : ℝ) * multiPayoffL N μ bL cL α μ) / (N : ℝ) =
      optimalGroupPayoff N μ bH bL cH cL := by
  rw [multiPayoffH_of_le _ _ _ le_rfl, multiPayoffL_of_le _ _ _ le_rfl,
    optimalGroupPayoff_apply, Nat.cast_sub hμN]

/-- The average payoff of a group of `N` players with `k` high-technology adopters never exceeds
the optimal group payoff `A` achieved at `k = μ`. -/
theorem groupAvgPayoff_le_optimalGroupPayoff {N μ k : ℕ} {bH bL cH cL α : ℝ}
    (hμ1 : 1 ≤ μ) (hμN : μ ≤ N) (hkN : k ≤ N)
    (hbL : 0 ≤ bL) (hbLH : bL ≤ bH) (hα : α < 1)
    (hHL : 0 ≤ bH - cH + cL) (hLH : 0 ≤ bL - cL + cH) :
    ((k : ℝ) * multiPayoffH N μ bH cH α k +
        ((N - k : ℕ) : ℝ) * multiPayoffL N μ bL cL α k) / (N : ℝ) ≤
      optimalGroupPayoff N μ bH bL cH cL := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hμ1.trans hμN))
  rw [optimalGroupPayoff_apply, div_le_div_iff_of_pos_right hNpos, Nat.cast_sub hkN]
  rcases lt_trichotomy k μ with hlt | rfl | hgt
  · have hNk_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) := by
      have : (k : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le hlt hμN)
      linarith
    have hNk_ne : (N : ℝ) - (k : ℝ) ≠ 0 := ne_of_gt hNk_pos
    rw [multiPayoffH_of_le _ _ _ hlt.le, multiPayoffL_of_lt _ _ _ hlt]
    have hcancel :
        ((N : ℝ) - (k : ℝ)) * (α * ((N : ℝ) - (μ : ℝ)) / ((N : ℝ) - (k : ℝ)) * bL - cL) =
          α * ((N : ℝ) - (μ : ℝ)) * bL - ((N : ℝ) - (k : ℝ)) * cL := by
      field_simp [hNk_ne]
    rw [hcancel]
    have hμk : (0 : ℝ) ≤ (μ : ℝ) - (k : ℝ) := by
      have : (k : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hlt.le
      linarith
    have hNμ : (0 : ℝ) ≤ (N : ℝ) - (μ : ℝ) := by
      have : (μ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hμN
      linarith
    have h1 : 0 ≤ (1 - α) * ((N : ℝ) - (μ : ℝ)) * bL :=
      mul_nonneg (mul_nonneg (by linarith) hNμ) hbL
    have h2 : 0 ≤ ((μ : ℝ) - (k : ℝ)) * (bH - cH + cL) := mul_nonneg hμk hHL
    linarith
  · rw [multiPayoffH_of_le _ _ _ le_rfl, multiPayoffL_of_le _ _ _ le_rfl]
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hμ1.trans hgt.le))
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    rw [multiPayoffH_of_gt _ _ _ hgt, multiPayoffL_of_le _ _ _ hgt.le]
    have hcancel :
        (k : ℝ) * (α * (μ : ℝ) / (k : ℝ) * bH - cH) = α * (μ : ℝ) * bH - (k : ℝ) * cH := by
      field_simp [hk_ne]
    rw [hcancel]
    have hkμ : (0 : ℝ) ≤ (k : ℝ) - (μ : ℝ) := by
      have : (μ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt.le
      linarith
    have hμ0 : (0 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast Nat.zero_le μ
    have hbH : 0 ≤ bH := hbL.trans hbLH
    have h1 : 0 ≤ (1 - α) * (μ : ℝ) * bH := mul_nonneg (mul_nonneg (by linarith) hμ0) hbH
    have h2 : 0 ≤ ((k : ℝ) - (μ : ℝ)) * (bL - cL + cH) := mul_nonneg hkμ hLH
    linarith

/-! ### Strategy Space for the Multi-player Commitment Game -/

/-- The six pure strategies in the multi-player technology adoption game with prior commitments
(fake committers are omitted): commitment proposers (`hp`, `lp`), non-acceptors (`hn`, `ln`),
and non-proposing acceptors (`hc`, `lc`). -/
inductive MultiStrategy : Type
  | hp | lp | hn | ln | hc | lc
  deriving DecidableEq, Repr

instance : Nonempty MultiStrategy := ⟨.hp⟩
instance : Nontrivial MultiStrategy := ⟨.hp, .lp, by decide⟩

instance : Fintype MultiStrategy where
  elems := {.hp, .lp, .hn, .ln, .hc, .lc}
  complete := fun s => by cases s <;> simp

@[simp]
theorem univ_multiStrategy :
    (Finset.univ : Finset MultiStrategy) = {.hp, .lp, .hn, .ln, .hc, .lc} := by rfl

@[simp]
theorem card_multiStrategy : Fintype.card MultiStrategy = 6 := by decide

end

end Papers.arxiv_2009_11727

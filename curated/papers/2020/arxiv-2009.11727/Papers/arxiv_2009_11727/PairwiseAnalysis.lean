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
public import Papers.arxiv_2009_11727.Defs
public import PaperLib.Optimization.GameTheory.RiskDominance
public import PaperLib.Optimization.GameTheory.FixationProbability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Analytical Viability Conditions for Pairwise Prior Commitments

This module formalizes the pairwise evolutionary analysis from Ogbo Ndidi Bianca, Aiman Elgarig,
and The Anh Han, *"Evolution of Coordination in Pairwise and Multi-player Interactions via Prior
Commitments"* (arXiv:2009.11727v2), proved entirely under standard Lean axioms:

1. **Proposer competition (`hp` vs `lp`)**: exact risk-dominance and strict risk-dominance
   equivalences between `hp` and `lp`, together with neutrality under `IsFairAgreement`.
2. **Six-strategy risk-dominance conditions**: exact strict risk-dominance equivalences for `hp`
   and `lp` against each non-proposing strategy (`hn`, `ln`, `hc`, `lc`, `hf`, `lf`), their
   combined minimum-bound characterizations, and explicit bounds on `θ₁`, `θ₂`, and `δ`.
3. **Fair-agreement reduction and `α`-threshold**: redundancy of the `ln` bound via
   `add_sub_two_max_lt_three_mul_sub`, necessary coordination-payoff condition
   `two_mul_max_lt_add_of_fair_viability`, the threshold `pairwiseAlphaThreshold`, and its
   comparative statics in `ε`, `δ`, and `bH`.
4. **Finite-population Fermi dynamics and rare-mutation chain**: pairwise Fermi fixation
   probabilities `pairwiseFixationProb`, the `8 × 8` rare-mutation transition matrix
   `pairwiseTransitionMatrix` (stochastic, irreducible, unichain, unique stationary distribution),
   large-population fixation dominance of `hp` and `lp`, and the index-swap counterexample witness
   `erratum_rareMutationMatrix_index_swap`.
5. **Numerical thresholds and non-vacuity**: exact rational evaluations, decimal bounds, and a
   joint viability witness for the reference benchmark parameters.
-/

namespace Papers.arxiv_2009_11727

open GameTheory ProbabilityTheory

public section

/-! ### Proposer Competition: `hp` vs `lp` -/

/-- `hp` strictly risk-dominates `lp` if and only if `θ₁ + θ₂ < b - c`. -/
theorem isStrictRiskDominant_hp_lp_iff (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .hp .lp ↔
      θ₁ + θ₂ < tdEntryB bH cH - tdEntryC bL cL := by
  simp only [isStrictRiskDominant_iff, pairwiseCommitPayoff_hp, pairwiseCommitPayoff_lp,
    tdEntryB_apply, tdEntryC_apply]; constructor <;> intro h <;> linarith

/-- `lp` risk-dominates `hp` if and only if `b - c ≤ θ₁ + θ₂`. -/
theorem isRiskDominant_lp_hp_iff (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    IsRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .lp .hp ↔
      tdEntryB bH cH - tdEntryC bL cL ≤ θ₁ + θ₂ := by
  simp only [isRiskDominant_iff, pairwiseCommitPayoff_hp, pairwiseCommitPayoff_lp,
    tdEntryB_apply, tdEntryC_apply]; constructor <;> intro h <;> linarith

/-- `lp` strictly risk-dominates `hp` if and only if `b - c < θ₁ + θ₂`. -/
theorem isStrictRiskDominant_lp_hp_iff (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .lp .hp ↔
      tdEntryB bH cH - tdEntryC bL cL < θ₁ + θ₂ := by
  simp only [isStrictRiskDominant_iff, pairwiseCommitPayoff_hp, pairwiseCommitPayoff_lp,
    tdEntryB_apply, tdEntryC_apply]; constructor <;> intro h <;> linarith

/-- Under a fair agreement, `hp` weakly risk-dominates `lp`. -/
theorem IsFairAgreement.isRiskDominant_hp_lp {bH bL cH cL α ε δ θ₁ θ₂ : ℝ}
    (h : IsFairAgreement bH bL cH cL ε θ₁ θ₂) :
    IsRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .hp .lp := by
  have hsum := h.sum_eq
  simp only [isRiskDominant_iff, pairwiseCommitPayoff_hp, pairwiseCommitPayoff_lp]; linarith

/-- Under a fair agreement, `lp` weakly risk-dominates `hp`. -/
theorem IsFairAgreement.isRiskDominant_lp_hp {bH bL cH cL α ε δ θ₁ θ₂ : ℝ}
    (h : IsFairAgreement bH bL cH cL ε θ₁ θ₂) :
    IsRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .lp .hp := by
  rw [isRiskDominant_lp_hp_iff, tdEntryB_apply, tdEntryC_apply, h.sum_eq]

/-- Under a fair agreement, `hp` does not strictly risk-dominate `lp`. -/
theorem IsFairAgreement.not_isStrictRiskDominant_hp_lp {bH bL cH cL α ε δ θ₁ θ₂ : ℝ}
    (h : IsFairAgreement bH bL cH cL ε θ₁ θ₂) :
    ¬ IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .hp .lp := by
  rw [isStrictRiskDominant_hp_lp_iff, tdEntryB_apply, tdEntryC_apply, h.sum_eq]; exact lt_irrefl _

/-- Under a fair agreement, `lp` does not strictly risk-dominate `hp`. -/
theorem IsFairAgreement.not_isStrictRiskDominant_lp_hp {bH bL cH cL α ε δ θ₁ θ₂ : ℝ}
    (h : IsFairAgreement bH bL cH cL ε θ₁ θ₂) :
    ¬ IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .lp .hp := by
  rw [isStrictRiskDominant_lp_hp_iff, tdEntryB_apply, tdEntryC_apply, h.sum_eq]; exact lt_irrefl _

/-! ### Individual and Combined Six-Strategy Strict Risk-Dominance -/

/-- `hp` strictly risk-dominates `hn` if and only if `ε < b + c - 2 * a`. -/
theorem isStrictRiskDominant_hp_hn_iff (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .hp .hn ↔
      ε < tdEntryB bH cH + tdEntryC bL cL - 2 * tdEntryA bH cH α := by
  simp only [isStrictRiskDominant_iff, pairwiseCommitPayoff_hp, pairwiseCommitPayoff_hn,
    tdEntryA_apply, tdEntryB_apply, tdEntryC_apply]; constructor <;> intro h <;> linarith

/-- `hp` strictly risk-dominates `ln` if and only if `ε < 3 * b - c - 2 * d`. -/
theorem isStrictRiskDominant_hp_ln_iff (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .hp .ln ↔
      ε < 3 * tdEntryB bH cH - tdEntryC bL cL - 2 * tdEntryD bL cL α := by
  simp only [isStrictRiskDominant_iff, pairwiseCommitPayoff_hp, pairwiseCommitPayoff_ln,
    tdEntryB_apply, tdEntryC_apply, tdEntryD_apply]; constructor <;> intro h <;> linarith

/-- `hp` strictly risk-dominates `hc` if and only if `ε < (3 * b - c - 2 * a - 4 * θ₁) / 3`. -/
theorem isStrictRiskDominant_hp_hc_iff (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .hp .hc ↔
      ε < (3 * tdEntryB bH cH - tdEntryC bL cL - 2 * tdEntryA bH cH α - 4 * θ₁) / 3 := by
  simp only [isStrictRiskDominant_iff, pairwiseCommitPayoff_hp, pairwiseCommitPayoff_hc,
    tdEntryA_apply, tdEntryB_apply, tdEntryC_apply]; constructor <;> intro h <;> linarith

/-- `hp` strictly risk-dominates `lc` if and only if `ε < (3 * b - c - 2 * d - 4 * θ₁) / 3`. -/
theorem isStrictRiskDominant_hp_lc_iff (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .hp .lc ↔
      ε < (3 * tdEntryB bH cH - tdEntryC bL cL - 2 * tdEntryD bL cL α - 4 * θ₁) / 3 := by
  simp only [isStrictRiskDominant_iff, pairwiseCommitPayoff_hp, pairwiseCommitPayoff_lc,
    tdEntryB_apply, tdEntryC_apply, tdEntryD_apply]; constructor <;> intro h <;> linarith

/-- `hp` strictly risk-dominates `hf` if and only if `ε < (b + c - 2 * a + 4 * δ) / 3`. -/
theorem isStrictRiskDominant_hp_hf_iff (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .hp .hf ↔
      ε < (tdEntryB bH cH + tdEntryC bL cL - 2 * tdEntryA bH cH α + 4 * δ) / 3 := by
  simp only [isStrictRiskDominant_iff, pairwiseCommitPayoff_hp, pairwiseCommitPayoff_hf,
    tdEntryA_apply, tdEntryB_apply, tdEntryC_apply]; constructor <;> intro h <;> linarith

/-- `hp` strictly risk-dominates `lf` if and only if `ε < (b + c - 2 * d + 4 * δ) / 3`. -/
theorem isStrictRiskDominant_hp_lf_iff (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .hp .lf ↔
      ε < (tdEntryB bH cH + tdEntryC bL cL - 2 * tdEntryD bL cL α + 4 * δ) / 3 := by
  simp only [isStrictRiskDominant_iff, pairwiseCommitPayoff_hp, pairwiseCommitPayoff_lf,
    tdEntryB_apply, tdEntryC_apply, tdEntryD_apply]; constructor <;> intro h <;> linarith

/-- `lp` strictly risk-dominates `hn` if and only if `ε < b + c - 2 * a`. -/
theorem isStrictRiskDominant_lp_hn_iff (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .lp .hn ↔
      ε < tdEntryB bH cH + tdEntryC bL cL - 2 * tdEntryA bH cH α := by
  simp only [isStrictRiskDominant_iff, pairwiseCommitPayoff_lp, pairwiseCommitPayoff_hn,
    tdEntryA_apply, tdEntryB_apply, tdEntryC_apply]; constructor <;> intro h <;> linarith

/-- `lp` strictly risk-dominates `ln` if and only if `ε < 3 * b - c - 2 * d`. -/
theorem isStrictRiskDominant_lp_ln_iff (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .lp .ln ↔
      ε < 3 * tdEntryB bH cH - tdEntryC bL cL - 2 * tdEntryD bL cL α := by
  simp only [isStrictRiskDominant_iff, pairwiseCommitPayoff_lp, pairwiseCommitPayoff_ln,
    tdEntryB_apply, tdEntryC_apply, tdEntryD_apply]; constructor <;> intro h <;> linarith

/-- `lp` strictly risk-dominates `hc` if and only if `ε < (3 * c - b - 2 * a + 4 * θ₂) / 3`. -/
theorem isStrictRiskDominant_lp_hc_iff (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .lp .hc ↔
      ε < (3 * tdEntryC bL cL - tdEntryB bH cH - 2 * tdEntryA bH cH α + 4 * θ₂) / 3 := by
  simp only [isStrictRiskDominant_iff, pairwiseCommitPayoff_lp, pairwiseCommitPayoff_hc,
    tdEntryA_apply, tdEntryB_apply, tdEntryC_apply]; constructor <;> intro h <;> linarith

/-- `lp` strictly risk-dominates `lc` if and only if `ε < (3 * c - b - 2 * d + 4 * θ₂) / 3`. -/
theorem isStrictRiskDominant_lp_lc_iff (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .lp .lc ↔
      ε < (3 * tdEntryC bL cL - tdEntryB bH cH - 2 * tdEntryD bL cL α + 4 * θ₂) / 3 := by
  simp only [isStrictRiskDominant_iff, pairwiseCommitPayoff_lp, pairwiseCommitPayoff_lc,
    tdEntryB_apply, tdEntryC_apply, tdEntryD_apply]; constructor <;> intro h <;> linarith

/-- `lp` strictly risk-dominates `hf` if and only if `ε < (b + c - 2 * a + 4 * δ) / 3`. -/
theorem isStrictRiskDominant_lp_hf_iff (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .lp .hf ↔
      ε < (tdEntryB bH cH + tdEntryC bL cL - 2 * tdEntryA bH cH α + 4 * δ) / 3 := by
  simp only [isStrictRiskDominant_iff, pairwiseCommitPayoff_lp, pairwiseCommitPayoff_hf,
    tdEntryA_apply, tdEntryB_apply, tdEntryC_apply]; constructor <;> intro h <;> linarith

/-- `lp` strictly risk-dominates `lf` if and only if `ε < (b + c - 2 * d + 4 * δ) / 3`. -/
theorem isStrictRiskDominant_lp_lf_iff (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .lp .lf ↔
      ε < (tdEntryB bH cH + tdEntryC bL cL - 2 * tdEntryD bL cL α + 4 * δ) / 3 := by
  simp only [isStrictRiskDominant_iff, pairwiseCommitPayoff_lp, pairwiseCommitPayoff_lf,
    tdEntryB_apply, tdEntryC_apply, tdEntryD_apply]; constructor <;> intro h <;> linarith

private theorem forall_nonProposer_iff {P : PairwiseStrategy → Prop} :
    (∀ s : PairwiseStrategy, s ≠ .hp → s ≠ .lp → P s) ↔
      P .hn ∧ P .ln ∧ P .hc ∧ P .lc ∧ P .hf ∧ P .lf := by
  constructor
  · intro h
    exact ⟨h .hn (by decide) (by decide), h .ln (by decide) (by decide),
      h .hc (by decide) (by decide), h .lc (by decide) (by decide),
      h .hf (by decide) (by decide), h .lf (by decide) (by decide)⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩ s hs1 hs2
    cases s with
    | hp => exact (hs1 rfl).elim | lp => exact (hs2 rfl).elim
    | hn => exact h1 | ln => exact h2 | hc => exact h3
    | lc => exact h4 | hf => exact h5 | lf => exact h6

/-- `hp` strictly risk-dominates all six non-proposing strategies if and only if `ε` lies below
the minimum of the six corresponding thresholds. -/
theorem isStrictRiskDominant_hp_all_nonProposers_iff (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    (∀ s : PairwiseStrategy, s ≠ .hp → s ≠ .lp →
        IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .hp s) ↔
      ε < min (tdEntryB bH cH + tdEntryC bL cL - 2 * tdEntryA bH cH α)
        (min (3 * tdEntryB bH cH - tdEntryC bL cL - 2 * tdEntryD bL cL α)
          (min ((3 * tdEntryB bH cH - tdEntryC bL cL - 2 * tdEntryA bH cH α - 4 * θ₁) / 3)
            (min ((3 * tdEntryB bH cH - tdEntryC bL cL - 2 * tdEntryD bL cL α - 4 * θ₁) / 3)
              (min ((tdEntryB bH cH + tdEntryC bL cL - 2 * tdEntryA bH cH α + 4 * δ) / 3)
                ((tdEntryB bH cH + tdEntryC bL cL - 2 * tdEntryD bL cL α + 4 * δ) / 3))))) := by
  rw [forall_nonProposer_iff, isStrictRiskDominant_hp_hn_iff, isStrictRiskDominant_hp_ln_iff,
    isStrictRiskDominant_hp_hc_iff, isStrictRiskDominant_hp_lc_iff,
    isStrictRiskDominant_hp_hf_iff, isStrictRiskDominant_hp_lf_iff]
  simp only [lt_min_iff]

/-- `lp` strictly risk-dominates all six non-proposing strategies if and only if `ε` lies below
the minimum of the six corresponding thresholds. -/
theorem isStrictRiskDominant_lp_all_nonProposers_iff (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    (∀ s : PairwiseStrategy, s ≠ .hp → s ≠ .lp →
        IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .lp s) ↔
      ε < min (tdEntryB bH cH + tdEntryC bL cL - 2 * tdEntryA bH cH α)
        (min (3 * tdEntryB bH cH - tdEntryC bL cL - 2 * tdEntryD bL cL α)
          (min ((3 * tdEntryC bL cL - tdEntryB bH cH - 2 * tdEntryA bH cH α + 4 * θ₂) / 3)
            (min ((3 * tdEntryC bL cL - tdEntryB bH cH - 2 * tdEntryD bL cL α + 4 * θ₂) / 3)
              (min ((tdEntryB bH cH + tdEntryC bL cL - 2 * tdEntryA bH cH α + 4 * δ) / 3)
                ((tdEntryB bH cH + tdEntryC bL cL - 2 * tdEntryD bL cL α + 4 * δ) / 3))))) := by
  rw [forall_nonProposer_iff, isStrictRiskDominant_lp_hn_iff, isStrictRiskDominant_lp_ln_iff,
    isStrictRiskDominant_lp_hc_iff, isStrictRiskDominant_lp_lc_iff,
    isStrictRiskDominant_lp_hf_iff, isStrictRiskDominant_lp_lf_iff]
  simp only [lt_min_iff]

/-! ### Explicit Parameter Bounds on `θ₁`, `θ₂`, and `δ` -/

/-- `hp` strictly risk-dominates both `hc` and `lc` if and only if
`θ₁ < (1 / 4) * (3 * b - c - 3 * ε - 2 * max a d)`. -/
theorem isStrictRiskDominant_hp_hc_lc_iff_theta1 (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    (IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .hp .hc ∧
        IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .hp .lc) ↔
      θ₁ < (1 / 4) * (3 * tdEntryB bH cH - tdEntryC bL cL - 3 * ε -
        2 * max (tdEntryA bH cH α) (tdEntryD bL cL α)) := by
  rw [isStrictRiskDominant_hp_hc_iff, isStrictRiskDominant_hp_lc_iff]
  rcases le_total (tdEntryA bH cH α) (tdEntryD bL cL α) with h | h <;>
    simp only [max_eq_right, max_eq_left, h] <;>
    exact ⟨fun hk ↦ by linarith, fun hk ↦ ⟨by linarith, by linarith⟩⟩

/-- `lp` strictly risk-dominates both `hc` and `lc` if and only if
`(1 / 4) * (b - 3 * c + 3 * ε + 2 * max a d) < θ₂`. -/
theorem isStrictRiskDominant_lp_hc_lc_iff_theta2 (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    (IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .lp .hc ∧
        IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .lp .lc) ↔
      (1 / 4) * (tdEntryB bH cH - 3 * tdEntryC bL cL + 3 * ε +
        2 * max (tdEntryA bH cH α) (tdEntryD bL cL α)) < θ₂ := by
  rw [isStrictRiskDominant_lp_hc_iff, isStrictRiskDominant_lp_lc_iff]
  rcases le_total (tdEntryA bH cH α) (tdEntryD bL cL α) with h | h <;>
    simp only [max_eq_right, max_eq_left, h] <;>
    exact ⟨fun hk ↦ by linarith, fun hk ↦ ⟨by linarith, by linarith⟩⟩

/-- `hp` strictly risk-dominates both `hf` and `lf` if and only if
`(1 / 4) * (3 * ε - b - c + 2 * max a d) < δ`. -/
theorem isStrictRiskDominant_hp_hf_lf_iff_delta (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    (IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .hp .hf ∧
        IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .hp .lf) ↔
      (1 / 4) * (3 * ε - tdEntryB bH cH - tdEntryC bL cL +
        2 * max (tdEntryA bH cH α) (tdEntryD bL cL α)) < δ := by
  rw [isStrictRiskDominant_hp_hf_iff, isStrictRiskDominant_hp_lf_iff]
  rcases le_total (tdEntryA bH cH α) (tdEntryD bL cL α) with h | h <;>
    simp only [max_eq_right, max_eq_left, h] <;>
    exact ⟨fun hk ↦ by linarith, fun hk ↦ ⟨by linarith, by linarith⟩⟩

/-- `lp` strictly risk-dominates both `hf` and `lf` if and only if
`(1 / 4) * (3 * ε - b - c + 2 * max a d) < δ`. -/
theorem isStrictRiskDominant_lp_hf_lf_iff_delta (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) :
    (IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .lp .hf ∧
        IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .lp .lf) ↔
      (1 / 4) * (3 * ε - tdEntryB bH cH - tdEntryC bL cL +
        2 * max (tdEntryA bH cH α) (tdEntryD bL cL α)) < δ := by
  rw [isStrictRiskDominant_lp_hf_iff, isStrictRiskDominant_lp_lf_iff]
  rcases le_total (tdEntryA bH cH α) (tdEntryD bL cL α) with h | h <;>
    simp only [max_eq_right, max_eq_left, h] <;>
    exact ⟨fun hk ↦ by linarith, fun hk ↦ ⟨by linarith, by linarith⟩⟩

/-! ### Fair-Agreement Reduction -/

/-- Whenever `c < b`, the bound `b + c - 2 * max a d` is strictly tighter than `3 * b - c - 2 * d`,
rendering the `ln` condition redundant under fair agreements. -/
theorem add_sub_two_max_lt_three_mul_sub {a b c d : ℝ} (hcb : c < b) :
    b + c - 2 * max a d < 3 * b - c - 2 * d := by
  linarith [le_max_right a d]

/-- Under a fair agreement with `c < b`, `hp` strictly risk-dominates all six non-proposing
strategies if and only if `ε < b + c - 2 * max a d` and
`(1 / 4) * (3 * ε - b - c + 2 * max a d) < δ`. -/
theorem IsFairAgreement.isStrictRiskDominant_hp_all_nonProposers_iff
    {bH bL cH cL α ε δ θ₁ θ₂ : ℝ} (h : IsFairAgreement bH bL cH cL ε θ₁ θ₂)
    (hcb : tdEntryC bL cL < tdEntryB bH cH) :
    (∀ s : PairwiseStrategy, s ≠ .hp → s ≠ .lp →
        IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .hp s) ↔
      ε < tdEntryB bH cH + tdEntryC bL cL - 2 * max (tdEntryA bH cH α) (tdEntryD bL cL α) ∧
      (1 / 4) * (3 * ε - tdEntryB bH cH - tdEntryC bL cL +
        2 * max (tdEntryA bH cH α) (tdEntryD bL cL α)) < δ := by
  rcases (isFairAgreement_iff_entries ..).mp h with ⟨hθ₁, _⟩
  rw [Papers.arxiv_2009_11727.isStrictRiskDominant_hp_all_nonProposers_iff]
  simp only [lt_min_iff]
  have hred := add_sub_two_max_lt_three_mul_sub
    (a := tdEntryA bH cH α) (d := tdEntryD bL cL α) hcb
  rcases le_total (tdEntryA bH cH α) (tdEntryD bL cL α) with had | had
  · rw [max_eq_right had] at hred ⊢
    exact ⟨fun ⟨_, _, _, hlc, _, hlf⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hε, hδ⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩
  · rw [max_eq_left had] at hred ⊢
    exact ⟨fun ⟨hhn, _, _, _, hhf, _⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hε, hδ⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Under a fair agreement with `c < b`, `lp` strictly risk-dominates all six non-proposing
strategies if and only if `ε < b + c - 2 * max a d` and
`(1 / 4) * (3 * ε - b - c + 2 * max a d) < δ`. -/
theorem IsFairAgreement.isStrictRiskDominant_lp_all_nonProposers_iff
    {bH bL cH cL α ε δ θ₁ θ₂ : ℝ} (h : IsFairAgreement bH bL cH cL ε θ₁ θ₂)
    (hcb : tdEntryC bL cL < tdEntryB bH cH) :
    (∀ s : PairwiseStrategy, s ≠ .hp → s ≠ .lp →
        IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .lp s) ↔
      ε < tdEntryB bH cH + tdEntryC bL cL - 2 * max (tdEntryA bH cH α) (tdEntryD bL cL α) ∧
      (1 / 4) * (3 * ε - tdEntryB bH cH - tdEntryC bL cL +
        2 * max (tdEntryA bH cH α) (tdEntryD bL cL α)) < δ := by
  rcases (isFairAgreement_iff_entries ..).mp h with ⟨_, hθ₂⟩
  rw [Papers.arxiv_2009_11727.isStrictRiskDominant_lp_all_nonProposers_iff]
  simp only [lt_min_iff]
  have hred := add_sub_two_max_lt_three_mul_sub
    (a := tdEntryA bH cH α) (d := tdEntryD bL cL α) hcb
  rcases le_total (tdEntryA bH cH α) (tdEntryD bL cL α) with had | had
  · rw [max_eq_right had] at hred ⊢
    exact ⟨fun ⟨_, _, _, hlc, _, hlf⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hε, hδ⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩
  · rw [max_eq_left had] at hred ⊢
    exact ⟨fun ⟨hhn, _, _, _, hhf, _⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hε, hδ⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩

/-- A nonnegative arrangement cost `ε` satisfying the fair-agreement viability bound requires the
total coordinated payoff `b + c` to strictly exceed both uncoordinated sums `2 * a` and `2 * d`. -/
theorem two_mul_max_lt_add_of_fair_viability {a b c d ε : ℝ} (hε : 0 ≤ ε)
    (h : ε < b + c - 2 * max a d) : 2 * max a d < b + c := by
  linarith

/-! ### Competitiveness Threshold `α` and Comparative Statics -/

/-- Upper threshold on the market competitiveness parameter `α` below which fair prior
commitments strictly risk-dominate all six non-proposing strategies in the pairwise TD game. -/
noncomputable def pairwiseAlphaThreshold (bH bL cH cL ε δ : ℝ) : ℝ :=
  1 / 2 + min ((cH + bL - cL - max ε (3 * ε - 4 * δ)) / (2 * bH))
    ((cL + bH - cH - max ε (3 * ε - 4 * δ)) / (2 * bL))

/-- Unapplied definitional equation for `pairwiseAlphaThreshold`. -/
theorem pairwiseAlphaThreshold_def :
    pairwiseAlphaThreshold = fun bH bL cH cL ε δ ↦
      1 / 2 + min ((cH + bL - cL - max ε (3 * ε - 4 * δ)) / (2 * bH))
        ((cL + bH - cH - max ε (3 * ε - 4 * δ)) / (2 * bL)) := by rfl

/-- Applied definitional equation for `pairwiseAlphaThreshold`. -/
@[simp, grind =]
theorem pairwiseAlphaThreshold_apply (bH bL cH cL ε δ : ℝ) :
    pairwiseAlphaThreshold bH bL cH cL ε δ =
      1 / 2 + min ((cH + bL - cL - max ε (3 * ε - 4 * δ)) / (2 * bH))
        ((cL + bH - cH - max ε (3 * ε - 4 * δ)) / (2 * bL)) := by rfl

private theorem gamma_lt_fair_bound_iff_alpha_lt {bH bL cH cL α γ : ℝ}
    (hbH : 0 < bH) (hbL : 0 < bL) :
    γ < tdEntryB bH cH + tdEntryC bL cL - 2 * max (tdEntryA bH cH α) (tdEntryD bL cL α) ↔
      α < 1 / 2 + min ((cH + bL - cL - γ) / (2 * bH)) ((cL + bH - cH - γ) / (2 * bL)) := by
  have h2H : 0 < 2 * bH := by linarith
  have h2L : 0 < 2 * bL := by linarith
  have h1 : γ < tdEntryB bH cH + tdEntryC bL cL - 2 * tdEntryA bH cH α ↔
      α < 1 / 2 + (cH + bL - cL - γ) / (2 * bH) := by
    simp only [tdEntryA_apply, tdEntryB_apply, tdEntryC_apply]
    have heq : 1 / 2 + (cH + bL - cL - γ) / (2 * bH) =
        (bH + cH + bL - cL - γ) / (2 * bH) := by field_simp [h2H.ne']; ring
    rw [heq, lt_div_iff₀ h2H]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have h2 : γ < tdEntryB bH cH + tdEntryC bL cL - 2 * tdEntryD bL cL α ↔
      α < 1 / 2 + (cL + bH - cH - γ) / (2 * bL) := by
    simp only [tdEntryB_apply, tdEntryC_apply, tdEntryD_apply]
    have heq : 1 / 2 + (cL + bH - cH - γ) / (2 * bL) =
        (bL + cL + bH - cH - γ) / (2 * bL) := by field_simp [h2L.ne']; ring
    rw [heq, lt_div_iff₀ h2L]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [add_min, lt_min_iff, ← h1, ← h2]
  rcases le_total (tdEntryA bH cH α) (tdEntryD bL cL α) with h | h <;>
    simp only [max_eq_right, max_eq_left, h]
  · exact ⟨fun hk ↦ ⟨by linarith, hk⟩, fun hk ↦ hk.2⟩
  · exact ⟨fun hk ↦ ⟨hk, by linarith⟩, fun hk ↦ hk.1⟩

/-- The first fair-agreement inequality expressed as an upper bound on `α`. -/
theorem eps_lt_fair_bound_iff_alpha_lt {bH bL cH cL α ε : ℝ} (hbH : 0 < bH) (hbL : 0 < bL) :
    ε < tdEntryB bH cH + tdEntryC bL cL - 2 * max (tdEntryA bH cH α) (tdEntryD bL cL α) ↔
      α < 1 / 2 + min ((cH + bL - cL - ε) / (2 * bH)) ((cL + bH - cH - ε) / (2 * bL)) :=
  gamma_lt_fair_bound_iff_alpha_lt hbH hbL

/-- The second fair-agreement inequality expressed as an upper bound on `α`. -/
theorem delta_gt_fair_bound_iff_alpha_lt {bH bL cH cL α ε δ : ℝ} (hbH : 0 < bH) (hbL : 0 < bL) :
    (1 / 4) * (3 * ε - tdEntryB bH cH - tdEntryC bL cL +
        2 * max (tdEntryA bH cH α) (tdEntryD bL cL α)) < δ ↔
      α < 1 / 2 + min ((cH + bL - cL - (3 * ε - 4 * δ)) / (2 * bH))
        ((cL + bH - cH - (3 * ε - 4 * δ)) / (2 * bL)) := by
  have hrw : (1 / 4) * (3 * ε - tdEntryB bH cH - tdEntryC bL cL +
      2 * max (tdEntryA bH cH α) (tdEntryD bL cL α)) < δ ↔
      3 * ε - 4 * δ < tdEntryB bH cH + tdEntryC bL cL -
        2 * max (tdEntryA bH cH α) (tdEntryD bL cL α) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hrw]; exact gamma_lt_fair_bound_iff_alpha_lt hbH hbL

/-- Equivalence between the pair of fair-agreement viability bounds and the single upper bound
`α < pairwiseAlphaThreshold bH bL cH cL ε δ`. -/
theorem pairwiseFairBounds_iff_alpha_lt_threshold {bH bL cH cL α ε δ : ℝ}
    (hbH : 0 < bH) (hbL : 0 < bL) :
    (ε < tdEntryB bH cH + tdEntryC bL cL - 2 * max (tdEntryA bH cH α) (tdEntryD bL cL α) ∧
        (1 / 4) * (3 * ε - tdEntryB bH cH - tdEntryC bL cL +
          2 * max (tdEntryA bH cH α) (tdEntryD bL cL α)) < δ) ↔
      α < pairwiseAlphaThreshold bH bL cH cL ε δ := by
  have hcomb :
      (ε < tdEntryB bH cH + tdEntryC bL cL - 2 * max (tdEntryA bH cH α) (tdEntryD bL cL α) ∧
          (1 / 4) * (3 * ε - tdEntryB bH cH - tdEntryC bL cL +
            2 * max (tdEntryA bH cH α) (tdEntryD bL cL α)) < δ) ↔
        max ε (3 * ε - 4 * δ) < tdEntryB bH cH + tdEntryC bL cL -
          2 * max (tdEntryA bH cH α) (tdEntryD bL cL α) := by
    rw [max_lt_iff]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
  rw [hcomb, pairwiseAlphaThreshold_apply]; exact gamma_lt_fair_bound_iff_alpha_lt hbH hbL

/-- Under a fair agreement with `0 < bH`, `0 < bL`, and `bL - cL < bH - cH`, `hp` strictly
risk-dominates all non-proposers if and only if `α < pairwiseAlphaThreshold bH bL cH cL ε δ`. -/
theorem IsFairAgreement.isStrictRiskDominant_hp_all_nonProposers_iff_alpha_lt
    {bH bL cH cL α ε δ θ₁ θ₂ : ℝ} (h : IsFairAgreement bH bL cH cL ε θ₁ θ₂)
    (hbH : 0 < bH) (hbL : 0 < bL) (hcb : bL - cL < bH - cH) :
    (∀ s : PairwiseStrategy, s ≠ .hp → s ≠ .lp →
        IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .hp s) ↔
      α < pairwiseAlphaThreshold bH bL cH cL ε δ := by
  rw [h.isStrictRiskDominant_hp_all_nonProposers_iff (by simpa [tdEntryB_apply, tdEntryC_apply]
    using hcb), pairwiseFairBounds_iff_alpha_lt_threshold hbH hbL]

/-- Under a fair agreement with `0 < bH`, `0 < bL`, and `bL - cL < bH - cH`, `lp` strictly
risk-dominates all non-proposers if and only if `α < pairwiseAlphaThreshold bH bL cH cL ε δ`. -/
theorem IsFairAgreement.isStrictRiskDominant_lp_all_nonProposers_iff_alpha_lt
    {bH bL cH cL α ε δ θ₁ θ₂ : ℝ} (h : IsFairAgreement bH bL cH cL ε θ₁ θ₂)
    (hbH : 0 < bH) (hbL : 0 < bL) (hcb : bL - cL < bH - cH) :
    (∀ s : PairwiseStrategy, s ≠ .hp → s ≠ .lp →
        IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) .lp s) ↔
      α < pairwiseAlphaThreshold bH bL cH cL ε δ := by
  rw [h.isStrictRiskDominant_lp_all_nonProposers_iff (by simpa [tdEntryB_apply, tdEntryC_apply]
    using hcb), pairwiseFairBounds_iff_alpha_lt_threshold hbH hbL]

private theorem alphaThreshold_anti_gamma {bH bL cH cL γ₁ γ₂ : ℝ}
    (hbH : 0 < bH) (hbL : 0 < bL) (hγ : γ₁ ≤ γ₂) :
    1 / 2 + min ((cH + bL - cL - γ₂) / (2 * bH)) ((cL + bH - cH - γ₂) / (2 * bL)) ≤
      1 / 2 + min ((cH + bL - cL - γ₁) / (2 * bH)) ((cL + bH - cH - γ₁) / (2 * bL)) := by
  have h1 : (cH + bL - cL - γ₂) / (2 * bH) ≤ (cH + bL - cL - γ₁) / (2 * bH) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  have h2 : (cL + bH - cH - γ₂) / (2 * bL) ≤ (cL + bH - cH - γ₁) / (2 * bL) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  linarith [min_le_min h1 h2]

/-- Increasing the arrangement cost `ε` weakly decreases `pairwiseAlphaThreshold`. -/
theorem pairwiseAlphaThreshold_anti_eps {bH bL cH cL ε₁ ε₂ δ : ℝ}
    (hbH : 0 < bH) (hbL : 0 < bL) (hε : ε₁ ≤ ε₂) :
    pairwiseAlphaThreshold bH bL cH cL ε₂ δ ≤ pairwiseAlphaThreshold bH bL cH cL ε₁ δ :=
  alphaThreshold_anti_gamma hbH hbL (max_le_max hε (by linarith))

/-- Strictly increasing the arrangement cost `ε` strictly decreases `pairwiseAlphaThreshold`. -/
theorem pairwiseAlphaThreshold_strictAnti_eps {bH bL cH cL ε₁ ε₂ δ : ℝ}
    (hbH : 0 < bH) (hbL : 0 < bL) (hε : ε₁ < ε₂) :
    pairwiseAlphaThreshold bH bL cH cL ε₂ δ < pairwiseAlphaThreshold bH bL cH cL ε₁ δ := by
  simp only [pairwiseAlphaThreshold_apply]
  have hmax : max ε₁ (3 * ε₁ - 4 * δ) < max ε₂ (3 * ε₂ - 4 * δ) :=
    max_lt_iff.mpr ⟨lt_of_lt_of_le hε (le_max_left _ _),
      lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
  have h1 := div_lt_div_of_pos_right (c := 2 * bH) (by linarith :
    cH + bL - cL - max ε₂ (3 * ε₂ - 4 * δ) < cH + bL - cL - max ε₁ (3 * ε₁ - 4 * δ)) (by linarith)
  have h2 := div_lt_div_of_pos_right (c := 2 * bL) (by linarith :
    cL + bH - cH - max ε₂ (3 * ε₂ - 4 * δ) < cL + bH - cH - max ε₁ (3 * ε₁ - 4 * δ)) (by linarith)
  linarith [lt_min_iff.mpr ⟨lt_of_le_of_lt (min_le_left _ _) h1,
    lt_of_le_of_lt (min_le_right _ _) h2⟩]

/-- Increasing the breach compensation `δ` weakly increases `pairwiseAlphaThreshold`. -/
theorem pairwiseAlphaThreshold_mono_delta {bH bL cH cL ε δ₁ δ₂ : ℝ}
    (hbH : 0 < bH) (hbL : 0 < bL) (hδ : δ₁ ≤ δ₂) :
    pairwiseAlphaThreshold bH bL cH cL ε δ₁ ≤ pairwiseAlphaThreshold bH bL cH cL ε δ₂ :=
  alphaThreshold_anti_gamma hbH hbL (max_le_max le_rfl (by linarith))

/-- Under equal technology costs `cH = cL`, when `0 < bL ≤ bH` and
`max ε (3 * ε - 4 * δ) ≤ bH + bL`, the minimum in `pairwiseAlphaThreshold` equals
`1 / 2 + (bL - max ε (3 * ε - 4 * δ)) / (2 * bH)`. -/
theorem pairwiseAlphaThreshold_eq_of_equal_cost {bH bL cH cL ε δ : ℝ}
    (hc : cH = cL) (hbL : 0 < bL) (hbLH : bL ≤ bH)
    (hγ : max ε (3 * ε - 4 * δ) ≤ bH + bL) :
    pairwiseAlphaThreshold bH bL cH cL ε δ =
      1 / 2 + (bL - max ε (3 * ε - 4 * δ)) / (2 * bH) := by
  subst hc
  simp only [pairwiseAlphaThreshold_apply]
  have hbH : 0 < bH := lt_of_lt_of_le hbL hbLH
  have hcmp : (cH + bL - cH - max ε (3 * ε - 4 * δ)) / (2 * bH) ≤
      (cH + bH - cH - max ε (3 * ε - 4 * δ)) / (2 * bL) := by
    rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < 2 * bH) (by linarith : (0 : ℝ) < 2 * bL)]
    nlinarith
  rw [min_eq_left hcmp]; ring

/-- Under equal technology costs `cH = cL`, increasing `bH` (and hence the benefit ratio `bH / bL`)
strictly lowers `pairwiseAlphaThreshold` whenever `max ε (3 * ε - 4 * δ) < bL`. -/
theorem pairwiseAlphaThreshold_strictAnti_bH_of_equal_cost {bH₁ bH₂ bL cH cL ε δ : ℝ}
    (hc : cH = cL) (hbL : 0 < bL) (hb₁ : bL ≤ bH₁) (hb₁₂ : bH₁ < bH₂)
    (hγ : max ε (3 * ε - 4 * δ) < bL) :
    pairwiseAlphaThreshold bH₂ bL cH cL ε δ < pairwiseAlphaThreshold bH₁ bL cH cL ε δ := by
  have hbH₁ : 0 < bH₁ := lt_of_lt_of_le hbL hb₁
  have hbH₂ : 0 < bH₂ := lt_trans hbH₁ hb₁₂
  rw [pairwiseAlphaThreshold_eq_of_equal_cost hc hbL hb₁ (by linarith),
    pairwiseAlphaThreshold_eq_of_equal_cost hc hbL (le_trans hb₁ hb₁₂.le) (by linarith)]
  linarith [div_lt_div_of_pos_left (by linarith : 0 < bL - max ε (3 * ε - 4 * δ))
    (by linarith : 0 < 2 * bH₁) (by linarith : 2 * bH₁ < 2 * bH₂)]

/-! ### Finite-Population Fermi Fixation and Rare-Mutation Markov Chain -/

/-- Fermi fixation probability of a single `j`-mutant invading a population of `Z - 1` `i`-residents
in the eight-strategy pairwise commitment game at selection intensity `β`. -/
noncomputable def pairwiseFixationProb (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) (Z : ℕ) (β : ℝ)
    (i j : PairwiseStrategy) : ℝ :=
  fermiFixationProb Z β
    (pairwiseAvgPayoff (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) j i Z)
    (fun y ↦ pairwiseAvgPayoff (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) i j Z (Z - y))

/-- Unapplied definitional equation for `pairwiseFixationProb`. -/
theorem pairwiseFixationProb_def :
    pairwiseFixationProb = fun bH bL cH cL α ε δ θ₁ θ₂ Z β i j ↦
      fermiFixationProb Z β
        (pairwiseAvgPayoff (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) j i Z)
        (fun y ↦
          pairwiseAvgPayoff (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) i j Z (Z - y)) := by
  rfl

/-- Applied definitional equation for `pairwiseFixationProb`. -/
@[simp, grind =]
theorem pairwiseFixationProb_apply (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) (Z : ℕ) (β : ℝ)
    (i j : PairwiseStrategy) :
    pairwiseFixationProb bH bL cH cL α ε δ θ₁ θ₂ Z β i j =
      fermiFixationProb Z β
        (pairwiseAvgPayoff (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) j i Z)
        (fun y ↦
          pairwiseAvgPayoff (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) i j Z (Z - y)) := by
  rfl

/-- Embedded rare-mutation transition matrix on the eight pairwise commitment strategies. -/
noncomputable def pairwiseTransitionMatrix (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) (Z : ℕ) (β : ℝ) :
    Matrix PairwiseStrategy PairwiseStrategy ℝ :=
  rareMutationMatrix (pairwiseFixationProb bH bL cH cL α ε δ θ₁ θ₂ Z β)

/-- Unapplied definitional equation for `pairwiseTransitionMatrix`. -/
theorem pairwiseTransitionMatrix_def :
    pairwiseTransitionMatrix = fun bH bL cH cL α ε δ θ₁ θ₂ Z β ↦
      rareMutationMatrix (pairwiseFixationProb bH bL cH cL α ε δ θ₁ θ₂ Z β) := by rfl

/-- Applied definitional equation for `pairwiseTransitionMatrix`. -/
@[simp, grind =]
theorem pairwiseTransitionMatrix_apply (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) (Z : ℕ) (β : ℝ) :
    pairwiseTransitionMatrix bH bL cH cL α ε δ θ₁ θ₂ Z β =
      rareMutationMatrix (pairwiseFixationProb bH bL cH cL α ε δ θ₁ θ₂ Z β) := by rfl

private theorem pairwiseFixationProb_pos_le_one (bH bL cH cL α ε δ θ₁ θ₂ : ℝ) (Z : ℕ) (β : ℝ)
    (i j : PairwiseStrategy) :
    0 < pairwiseFixationProb bH bL cH cL α ε δ θ₁ θ₂ Z β i j ∧
      pairwiseFixationProb bH bL cH cL α ε δ θ₁ θ₂ Z β i j ≤ 1 :=
  ⟨fermiFixationProb_pos Z β _ _, fermiFixationProb_le_one Z β _ _⟩

/-- The rare-mutation transition matrix of the pairwise commitment game is row-stochastic. -/
theorem isStochasticMatrix_pairwiseTransitionMatrix (bH bL cH cL α ε δ θ₁ θ₂ : ℝ)
    (Z : ℕ) (β : ℝ) :
    IsStochasticMatrix (pairwiseTransitionMatrix bH bL cH cL α ε δ θ₁ θ₂ Z β) := by
  rw [pairwiseTransitionMatrix_apply]
  exact isStochasticMatrix_rareMutationMatrix (by simp) fun i j _ ↦
    ⟨(pairwiseFixationProb_pos_le_one ..).1.le, (pairwiseFixationProb_pos_le_one ..).2⟩

/-- The rare-mutation transition matrix of the pairwise commitment game is irreducible. -/
theorem isIrreducible_pairwiseTransitionMatrix (bH bL cH cL α ε δ θ₁ θ₂ : ℝ)
    (Z : ℕ) (β : ℝ) :
    (pairwiseTransitionMatrix bH bL cH cL α ε δ θ₁ θ₂ Z β).IsIrreducible := by
  rw [pairwiseTransitionMatrix_apply]
  exact isIrreducible_rareMutationMatrix (by simp) fun i j _ ↦ pairwiseFixationProb_pos_le_one ..

/-- The rare-mutation transition matrix of the pairwise commitment game is unichain. -/
theorem isUnichain_pairwiseTransitionMatrix (bH bL cH cL α ε δ θ₁ θ₂ : ℝ)
    (Z : ℕ) (β : ℝ) :
    (pairwiseTransitionMatrix bH bL cH cL α ε δ θ₁ θ₂ Z β).IsUnichain := by
  rw [pairwiseTransitionMatrix_apply]
  exact isUnichain_rareMutationMatrix (by simp) fun i j _ ↦ pairwiseFixationProb_pos_le_one ..

/-- The rare-mutation transition matrix of the pairwise commitment game admits a unique stationary
probability distribution. -/
theorem existsUnique_stationary_pairwiseTransitionMatrix (bH bL cH cL α ε δ θ₁ θ₂ : ℝ)
    (Z : ℕ) (β : ℝ) :
    ∃! π : PairwiseStrategy → ℝ,
      IsProbDist π ∧
      IsStationaryMeasure (pairwiseTransitionMatrix bH bL cH cL α ε δ θ₁ θ₂ Z β) π := by
  rw [pairwiseTransitionMatrix_apply]
  exact existsUnique_stationary_rareMutationMatrix (by simp) fun i j _ ↦
    pairwiseFixationProb_pos_le_one ..

private theorem exists_largeZ_fixation_dominance_of_all_nonProposers
    {bH bL cH cL α ε δ θ₁ θ₂ β : ℝ} (p : PairwiseStrategy) (hβ : 0 < β)
    (hRD : ∀ s : PairwiseStrategy, s ≠ .hp → s ≠ .lp →
      IsStrictRiskDominant (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) p s) :
    ∃ Z₀ : ℕ, 2 ≤ Z₀ ∧ ∀ Z : ℕ, Z₀ ≤ Z →
      ∀ s : PairwiseStrategy, s ≠ .hp → s ≠ .lp →
        pairwiseFixationProb bH bL cH cL α ε δ θ₁ θ₂ Z β p s <
          pairwiseFixationProb bH bL cH cL α ε δ θ₁ θ₂ Z β s p := by
  have h := fun s hs1 hs2 ↦ exists_fermiFixationProb_lt_of_isStrictRiskDominant
    (pairwiseCommitPayoff bH bL cH cL α ε δ θ₁ θ₂) p s (hRD s hs1 hs2) hβ
  obtain ⟨Z₁, hZ₁, h1⟩ := h .hn (by decide) (by decide)
  obtain ⟨Z₂, _, h2⟩ := h .ln (by decide) (by decide)
  obtain ⟨Z₃, _, h3⟩ := h .hc (by decide) (by decide)
  obtain ⟨Z₄, _, h4⟩ := h .lc (by decide) (by decide)
  obtain ⟨Z₅, _, h5⟩ := h .hf (by decide) (by decide)
  obtain ⟨Z₆, _, h6⟩ := h .lf (by decide) (by decide)
  refine ⟨max Z₁ (max Z₂ (max Z₃ (max Z₄ (max Z₅ Z₆)))), by omega, fun Z hZ s hs1 hs2 ↦ ?_⟩
  cases s with
  | hp => exact (hs1 rfl).elim | lp => exact (hs2 rfl).elim
  | hn => exact h1 Z (by omega) | ln => exact h2 Z (by omega)
  | hc => exact h3 Z (by omega) | lc => exact h4 Z (by omega)
  | hf => exact h5 Z (by omega) | lf => exact h6 Z (by omega)

/-- Under a fair agreement below `pairwiseAlphaThreshold` and any `β > 0`, for all sufficiently
large populations `Z`, a single `hp`-mutant invades every non-proposing strategy with strictly
greater Fermi fixation probability than the reverse invasion. -/
theorem exists_largeZ_fixation_dominance_hp {bH bL cH cL α ε δ θ₁ θ₂ β : ℝ}
    (hfair : IsFairAgreement bH bL cH cL ε θ₁ θ₂) (hbH : 0 < bH) (hbL : 0 < bL)
    (hcb : bL - cL < bH - cH) (hβ : 0 < β)
    (hα : α < pairwiseAlphaThreshold bH bL cH cL ε δ) :
    ∃ Z₀ : ℕ, 2 ≤ Z₀ ∧ ∀ Z : ℕ, Z₀ ≤ Z →
      ∀ s : PairwiseStrategy, s ≠ .hp → s ≠ .lp →
        pairwiseFixationProb bH bL cH cL α ε δ θ₁ θ₂ Z β .hp s <
          pairwiseFixationProb bH bL cH cL α ε δ θ₁ θ₂ Z β s .hp :=
  exists_largeZ_fixation_dominance_of_all_nonProposers .hp hβ
    ((hfair.isStrictRiskDominant_hp_all_nonProposers_iff_alpha_lt hbH hbL hcb).mpr hα)

/-- Under a fair agreement below `pairwiseAlphaThreshold` and any `β > 0`, for all sufficiently
large populations `Z`, a single `lp`-mutant invades every non-proposing strategy with strictly
greater Fermi fixation probability than the reverse invasion. -/
theorem exists_largeZ_fixation_dominance_lp {bH bL cH cL α ε δ θ₁ θ₂ β : ℝ}
    (hfair : IsFairAgreement bH bL cH cL ε θ₁ θ₂) (hbH : 0 < bH) (hbL : 0 < bL)
    (hcb : bL - cL < bH - cH) (hβ : 0 < β)
    (hα : α < pairwiseAlphaThreshold bH bL cH cL ε δ) :
    ∃ Z₀ : ℕ, 2 ≤ Z₀ ∧ ∀ Z : ℕ, Z₀ ≤ Z →
      ∀ s : PairwiseStrategy, s ≠ .hp → s ≠ .lp →
        pairwiseFixationProb bH bL cH cL α ε δ θ₁ θ₂ Z β .lp s <
          pairwiseFixationProb bH bL cH cL α ε δ θ₁ θ₂ Z β s .lp :=
  exists_largeZ_fixation_dominance_of_all_nonProposers .lp hβ
    ((hfair.isStrictRiskDominant_lp_all_nonProposers_iff_alpha_lt hbH hbL hcb).mpr hα)

private theorem rareMutation_fin2_balance {ρ : Fin 2 → Fin 2 → ℝ} {π : Fin 2 → ℝ}
    (hstat : IsStationaryMeasure (rareMutationMatrix ρ) π) :
    π 1 * ρ 1 0 = π 0 * ρ 0 1 := by
  rw [isStationaryMeasure_iff] at hstat
  have h0 := congr_fun hstat 0
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, rareMutationMatrix_apply_diag,
    rareMutationMatrix_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), Fintype.card_fin] at h0
  have herase : (Finset.univ.erase (0 : Fin 2)) = {(1 : Fin 2)} := by decide
  rw [herase, Finset.sum_singleton] at h0
  norm_num at h0; linarith

/-- Index-swap discrepancy witness for the rare-mutation transition matrix: when strategy `0`
invades strategy `1` with strictly higher fixation probability than the reverse (`ρ 0 1 < ρ 1 0`),
the stationary distribution `π` of `rareMutationMatrix ρ` gives strictly higher weight to strategy
`0` (`π 1 < π 0`), whereas swapping the indices to `fun i j ↦ ρ j i` reverses the stationary
ranking to `π' 0 < π' 1`. -/
theorem erratum_rareMutationMatrix_index_swap {ρ : Fin 2 → Fin 2 → ℝ}
    (h01 : 0 < ρ 0 1) (hlt : ρ 0 1 < ρ 1 0) (h10 : ρ 1 0 ≤ 1) :
    (∃! π : Fin 2 → ℝ, IsProbDist π ∧ IsStationaryMeasure (rareMutationMatrix ρ) π) ∧
    (∃! π' : Fin 2 → ℝ,
      IsProbDist π' ∧ IsStationaryMeasure (rareMutationMatrix (fun i j ↦ ρ j i)) π') ∧
    (∀ π : Fin 2 → ℝ, IsProbDist π → IsStationaryMeasure (rareMutationMatrix ρ) π →
      π 1 < π 0) ∧
    (∀ π' : Fin 2 → ℝ, IsProbDist π' →
      IsStationaryMeasure (rareMutationMatrix (fun i j ↦ ρ j i)) π' →
      π' 0 < π' 1) := by
  have hρ : ∀ i j : Fin 2, i ≠ j → 0 < ρ i j ∧ ρ i j ≤ 1 := by
    intro i j hij; fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact ⟨h01, le_trans hlt.le h10⟩
    · exact ⟨lt_trans h01 hlt, h10⟩
    · exact (hij rfl).elim
  refine ⟨existsUnique_stationary_rareMutationMatrix (by simp) hρ,
    existsUnique_stationary_rareMutationMatrix (by simp) (fun i j hij ↦ hρ j i hij.symm), ?_, ?_⟩
  · intro π hprob hstat
    have hbal := rareMutation_fin2_balance hstat
    rw [isProbDist_iff] at hprob
    have hsum : π 0 + π 1 = 1 := by simpa [Fin.sum_univ_two] using hprob.2
    have hpos : 0 < π 0 := by
      by_contra hle; push Not at hle
      have hπ0 : π 0 = 0 := le_antisymm hle (hprob.1 0)
      have hπ1 : π 1 = 1 := by linarith
      rw [hπ0, hπ1] at hbal; linarith
    nlinarith
  · intro π' hprob hstat
    have hbal : π' 1 * ρ 0 1 = π' 0 * ρ 1 0 := rareMutation_fin2_balance hstat
    rw [isProbDist_iff] at hprob
    have hsum : π' 0 + π' 1 = 1 := by simpa [Fin.sum_univ_two] using hprob.2
    have hpos : 0 < π' 1 := by
      by_contra hle; push Not at hle
      have hπ1 : π' 1 = 0 := le_antisymm hle (hprob.1 1)
      have hπ0 : π' 0 = 1 := by linarith
      rw [hπ0, hπ1] at hbal; linarith
    nlinarith

/-- Concrete Fermi instantiation of the rare-mutation index-swap witness on a two-strategy
population with `Z = 2`, `β = 1`, and constant payoffs `1` for strategy `0` versus `0` for
strategy `1`. -/
theorem erratum_rareMutationMatrix_index_swap_fermi :
    let ρ : Fin 2 → Fin 2 → ℝ := fun i j ↦
      if i = 0 ∧ j = 1 then fermiFixationProb 2 1 (fun _ ↦ 0) (fun _ ↦ 1)
      else fermiFixationProb 2 1 (fun _ ↦ 1) (fun _ ↦ 0)
    (∃! π : Fin 2 → ℝ, IsProbDist π ∧ IsStationaryMeasure (rareMutationMatrix ρ) π) ∧
    (∃! π' : Fin 2 → ℝ,
      IsProbDist π' ∧ IsStationaryMeasure (rareMutationMatrix (fun i j ↦ ρ j i)) π') ∧
    (∀ π : Fin 2 → ℝ, IsProbDist π → IsStationaryMeasure (rareMutationMatrix ρ) π →
      π 1 < π 0) ∧
    (∀ π' : Fin 2 → ℝ, IsProbDist π' →
      IsStationaryMeasure (rareMutationMatrix (fun i j ↦ ρ j i)) π' →
      π' 0 < π' 1) := by
  intro ρ
  have hne : ¬ ((1 : Fin 2) = 0 ∧ (0 : Fin 2) = 1) := by decide
  exact erratum_rareMutationMatrix_index_swap
    (by simp only [ρ, and_self, ↓reduceIte]; exact fermiFixationProb_pos 2 1 _ _)
    (by simp only [ρ, and_self, ↓reduceIte, hne]; exact fermiFixationProb_strict_dominance)
    (by simp only [ρ, hne, ↓reduceIte]; exact fermiFixationProb_le_one 2 1 _ _)

/-! ### Numerical Thresholds and Non-Vacuity Witnesses -/

/-- Exact rational evaluation of `pairwiseAlphaThreshold` for the benchmark parameters
`bH = 6`, `bL = 2`, `cH = cL = 1`, `δ = 6`, and `ε = 1 / 10`. -/
theorem pairwiseAlphaThreshold_fig1_eps01 :
    pairwiseAlphaThreshold 6 2 1 1 (1 / 10) 6 = 79 / 120 := by
  rw [pairwiseAlphaThreshold_apply]; norm_num

/-- Decimal enclosure `0.658 < 79 / 120 < 0.659` for the benchmark threshold at `ε = 1 / 10`. -/
theorem pairwiseAlphaThreshold_fig1_eps01_bounds :
    (658 / 1000 : ℝ) < pairwiseAlphaThreshold 6 2 1 1 (1 / 10) 6 ∧
      pairwiseAlphaThreshold 6 2 1 1 (1 / 10) 6 < 659 / 1000 := by
  rw [pairwiseAlphaThreshold_fig1_eps01]; norm_num

/-- Exact rational evaluation of `pairwiseAlphaThreshold` for the benchmark parameters
`bH = 6`, `bL = 2`, `cH = cL = 1`, `δ = 6`, and `ε = 1`. -/
theorem pairwiseAlphaThreshold_fig1_eps1 :
    pairwiseAlphaThreshold 6 2 1 1 1 6 = 7 / 12 := by
  rw [pairwiseAlphaThreshold_apply]; norm_num

/-- Decimal enclosure `0.583 < 7 / 12 < 0.584` for the benchmark threshold at `ε = 1`. -/
theorem pairwiseAlphaThreshold_fig1_eps1_bounds :
    (583 / 1000 : ℝ) < pairwiseAlphaThreshold 6 2 1 1 1 6 ∧
      pairwiseAlphaThreshold 6 2 1 1 1 6 < 584 / 1000 := by
  rw [pairwiseAlphaThreshold_fig1_eps1]; norm_num

/-- Exact rational evaluation of `pairwiseAlphaThreshold` for the benchmark parameters
`bH = 6`, `bL = 2`, `cH = cL = 1`, `δ = 6`, and `ε = 2`. -/
theorem pairwiseAlphaThreshold_fig1_eps2 :
    pairwiseAlphaThreshold 6 2 1 1 2 6 = 1 / 2 := by
  rw [pairwiseAlphaThreshold_apply]; norm_num

/-- Concrete non-vacuity witness showing that all standing assumptions, `IsFairAgreement`,
`α < pairwiseAlphaThreshold`, and strict risk-dominance of both `hp` and `lp` over all six
non-proposing strategies hold jointly at `bH = 6`, `bL = 2`, `cH = cL = 1`, `α = 1 / 2`,
`ε = 1`, `δ = 6`, `θ₁ = 3 / 2`, `θ₂ = 5 / 2`. -/
theorem pairwise_viability_nonvacuous :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (2 : ℝ) ≤ 6 ∧
    tdEntryC 2 1 < tdEntryB 6 1 ∧
    IsFairAgreement 6 2 1 1 1 (3 / 2) (5 / 2) ∧
    (1 / 2 : ℝ) < pairwiseAlphaThreshold 6 2 1 1 1 6 ∧
    (∀ s : PairwiseStrategy, s ≠ .hp → s ≠ .lp →
      IsStrictRiskDominant (pairwiseCommitPayoff 6 2 1 1 (1 / 2) 1 6 (3 / 2) (5 / 2)) .hp s) ∧
    (∀ s : PairwiseStrategy, s ≠ .hp → s ≠ .lp →
      IsStrictRiskDominant (pairwiseCommitPayoff 6 2 1 1 (1 / 2) 1 6 (3 / 2) (5 / 2)) .lp s) := by
  have hfair : IsFairAgreement 6 2 1 1 1 (3 / 2) (5 / 2) := by
    rw [isFairAgreement_iff]; norm_num
  have hα : (1 / 2 : ℝ) < pairwiseAlphaThreshold 6 2 1 1 1 6 := by
    rw [pairwiseAlphaThreshold_fig1_eps1]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by simp only [tdEntryB_apply, tdEntryC_apply]; norm_num, hfair, hα, ?_, ?_⟩
  · exact (hfair.isStrictRiskDominant_hp_all_nonProposers_iff_alpha_lt
      (by norm_num) (by norm_num) (by norm_num)).mpr hα
  · exact (hfair.isStrictRiskDominant_lp_all_nonProposers_iff_alpha_lt
      (by norm_num) (by norm_num) (by norm_num)).mpr hα

end

end Papers.arxiv_2009_11727

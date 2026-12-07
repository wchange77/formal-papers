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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multi-player Commitment Analysis for the Technology Adoption Game

This module formalizes the multi-player (`N`-player) technology adoption game with prior
commitments from Ogbo Ndidi Bianca, Aiman Elgarig, and The Anh Han, *"Evolution of Coordination
in Pairwise and Multi-player Interactions via Prior Commitments"* (arXiv:2009.11727v2), proved
entirely under standard Lean axioms: harmonic numbers, the repaired Table 2 (referred to as Table 1
in prose) group payoffs and discrepancy witnesses, exact fair-agreement risk-dominance thresholds
and structural properties, finite-population hypergeometric fixation and rare-mutation Markov chain
analysis, and exact five-player benchmark values with a concrete non-vacuity witness.
-/

namespace Papers.arxiv_2009_11727

open GameTheory ProbabilityTheory

public section

/-! ### Harmonic Numbers -/

/-- The `N`-th harmonic number `H_N = ∑_{k=1}^N 1 / k` as a real number. -/
noncomputable def harmonicReal (N : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 N, ((k : ℝ)⁻¹)
theorem harmonicReal_def :
    harmonicReal = fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, ((k : ℝ)⁻¹) := by rfl
@[simp, grind =] theorem harmonicReal_apply (N : ℕ) :
    harmonicReal N = ∑ k ∈ Finset.Icc 1 N, ((k : ℝ)⁻¹) := by rfl

private theorem sum_Icc_const (n : ℕ) (c : ℝ) : ∑ _k ∈ Finset.Icc 1 n, c = (n : ℝ) * c := by
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show n + 1 - 1 = n by omega]

/-- The harmonic number `H_N` is strictly positive for every `N ≥ 1`. -/
theorem harmonicReal_pos {N : ℕ} (hN : 1 ≤ N) : 0 < harmonicReal N := by
  rw [harmonicReal_apply]
  have hle : ((1 : ℕ) : ℝ)⁻¹ ≤ ∑ k ∈ Finset.Icc 1 N, ((k : ℝ)⁻¹) :=
    Finset.single_le_sum (f := fun k : ℕ ↦ ((k : ℝ)⁻¹))
      (fun k _ ↦ inv_nonneg.mpr (Nat.cast_nonneg k)) (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)
  norm_num at hle; linarith

/-- The first harmonic number equals `1`. -/
theorem harmonicReal_one : harmonicReal 1 = 1 := by rw [harmonicReal_apply]; simp

/-- The fifth harmonic number equals `137 / 60`. -/
theorem harmonicReal_five : harmonicReal 5 = 137 / 60 := by
  rw [harmonicReal_apply, show Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) by decide]; norm_num

/-- For every `N ≥ 2`, the harmonic number strictly exceeds `1`. -/
theorem one_lt_harmonicReal {N : ℕ} (hN : 2 ≤ N) : 1 < harmonicReal N := by
  rw [harmonicReal_apply]
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 N := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_Icc.mpr (by omega)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun k : ℕ ↦ ((k : ℝ)⁻¹)) (fun k _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg k))
  norm_num at hle; linarith

/-- For every `N ≥ 2`, the harmonic number `H_N` is strictly smaller than `N`. -/
theorem harmonicReal_lt_self {N : ℕ} (hN : 2 ≤ N) : harmonicReal N < (N : ℝ) := by
  rw [harmonicReal_apply, ← mul_one (N : ℝ), ← sum_Icc_const N 1]
  refine Finset.sum_lt_sum (fun k hk ↦ ?_) ⟨2, Finset.mem_Icc.mpr ⟨by omega, hN⟩, by norm_num⟩
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (Finset.mem_Icc.mp hk).1)

/-! ### Repaired Multi-player Commitment Group Payoff Function -/

/-- Repaired multi-player group payoff `Π_{i,j}(k)` for a focal `i`-player in a group of `k`
players of strategy `i` and `N - k` opponents of strategy `j` (`1 ≤ k ≤ N`), evaluating
`multiPayoffL` at the number of `H`-adopters (`N - k` or `0`) in `ln`/`lc` rows. -/
noncomputable def multiCommitPayoff (N μ : ℕ) (bH bL cH cL α ε : ℝ)
    (i j : MultiStrategy) (k : ℕ) : ℝ :=
  match i, j with
  | .hp, .hp | .hp, .lp | .lp, .hp | .lp, .lp => optimalGroupPayoff N μ bH bL cH cL - ε / (N : ℝ)
  | .hp, .hc | .hp, .lc | .lp, .hc | .lp, .lc => optimalGroupPayoff N μ bH bL cH cL - ε / (k : ℝ)
  | .hp, .hn | .lp, .hn => if k = N then optimalGroupPayoff N μ bH bL cH cL - ε / (N : ℝ)
                           else multiPayoffH N μ bH cH α N
  | .hp, .ln | .lp, .ln => if k = N then optimalGroupPayoff N μ bH bL cH cL - ε / (N : ℝ)
                           else multiPayoffH N μ bH cH α k
  | .hn, .hp | .hn, .lp | .hn, .hn | .hn, .hc => multiPayoffH N μ bH cH α N
  | .hn, .ln | .hn, .lc => multiPayoffH N μ bH cH α k
  | .ln, .hp | .ln, .lp | .ln, .hn | .ln, .hc => multiPayoffL N μ bL cL α (N - k)
  | .ln, .ln | .ln, .lc => multiPayoffL N μ bL cL α 0
  | .hc, .hp | .hc, .lp =>
      if k = N then multiPayoffH N μ bH cH α N else optimalGroupPayoff N μ bH bL cH cL
  | .hc, .hn | .hc, .hc => multiPayoffH N μ bH cH α N
  | .hc, .ln | .hc, .lc => multiPayoffH N μ bH cH α k
  | .lc, .hp | .lc, .lp =>
      if k = N then multiPayoffL N μ bL cL α 0 else optimalGroupPayoff N μ bH bL cH cL
  | .lc, .hn | .lc, .hc => multiPayoffL N μ bL cL α (N - k)
  | .lc, .ln | .lc, .lc => multiPayoffL N μ bL cL α 0

theorem multiCommitPayoff_def (N μ : ℕ) (bH bL cH cL α ε : ℝ) :
    multiCommitPayoff N μ bH bL cH cL α ε = fun i j k ↦
      match i, j with
      | .hp, .hp | .hp, .lp | .lp, .hp | .lp, .lp =>
          optimalGroupPayoff N μ bH bL cH cL - ε / (N : ℝ)
      | .hp, .hc | .hp, .lc | .lp, .hc | .lp, .lc =>
          optimalGroupPayoff N μ bH bL cH cL - ε / (k : ℝ)
      | .hp, .hn | .lp, .hn => if k = N then optimalGroupPayoff N μ bH bL cH cL - ε / (N : ℝ)
                               else multiPayoffH N μ bH cH α N
      | .hp, .ln | .lp, .ln => if k = N then optimalGroupPayoff N μ bH bL cH cL - ε / (N : ℝ)
                               else multiPayoffH N μ bH cH α k
      | .hn, .hp | .hn, .lp | .hn, .hn | .hn, .hc => multiPayoffH N μ bH cH α N
      | .hn, .ln | .hn, .lc => multiPayoffH N μ bH cH α k
      | .ln, .hp | .ln, .lp | .ln, .hn | .ln, .hc => multiPayoffL N μ bL cL α (N - k)
      | .ln, .ln | .ln, .lc => multiPayoffL N μ bL cL α 0
      | .hc, .hp | .hc, .lp =>
          if k = N then multiPayoffH N μ bH cH α N else optimalGroupPayoff N μ bH bL cH cL
      | .hc, .hn | .hc, .hc => multiPayoffH N μ bH cH α N
      | .hc, .ln | .hc, .lc => multiPayoffH N μ bH cH α k
      | .lc, .hp | .lc, .lp =>
          if k = N then multiPayoffL N μ bL cL α 0 else optimalGroupPayoff N μ bH bL cH cL
      | .lc, .hn | .lc, .hc => multiPayoffL N μ bL cL α (N - k)
      | .lc, .ln | .lc, .lc => multiPayoffL N μ bL cL α 0 := by rfl

@[simp, grind =] theorem multiCommitPayoff_hp (N μ : ℕ) (bH bL cH cL α ε : ℝ) (j : MultiStrategy)
    (k : ℕ) : multiCommitPayoff N μ bH bL cH cL α ε .hp j k = match j with
      | .hp | .lp => optimalGroupPayoff N μ bH bL cH cL - ε / (N : ℝ)
      | .hc | .lc => optimalGroupPayoff N μ bH bL cH cL - ε / (k : ℝ)
      | .hn => if k = N then optimalGroupPayoff N μ bH bL cH cL - ε / (N : ℝ)
               else multiPayoffH N μ bH cH α N
      | .ln => if k = N then optimalGroupPayoff N μ bH bL cH cL - ε / (N : ℝ)
               else multiPayoffH N μ bH cH α k := by cases j <;> rfl
@[simp, grind =] theorem multiCommitPayoff_lp (N μ : ℕ) (bH bL cH cL α ε : ℝ) (j : MultiStrategy)
    (k : ℕ) : multiCommitPayoff N μ bH bL cH cL α ε .lp j k = match j with
      | .hp | .lp => optimalGroupPayoff N μ bH bL cH cL - ε / (N : ℝ)
      | .hc | .lc => optimalGroupPayoff N μ bH bL cH cL - ε / (k : ℝ)
      | .hn => if k = N then optimalGroupPayoff N μ bH bL cH cL - ε / (N : ℝ)
               else multiPayoffH N μ bH cH α N
      | .ln => if k = N then optimalGroupPayoff N μ bH bL cH cL - ε / (N : ℝ)
               else multiPayoffH N μ bH cH α k := by cases j <;> rfl
@[simp, grind =] theorem multiCommitPayoff_hn (N μ : ℕ) (bH bL cH cL α ε : ℝ) (j : MultiStrategy)
    (k : ℕ) : multiCommitPayoff N μ bH bL cH cL α ε .hn j k = match j with
      | .hp | .lp | .hn | .hc => multiPayoffH N μ bH cH α N
      | .ln | .lc => multiPayoffH N μ bH cH α k := by cases j <;> rfl
@[simp, grind =] theorem multiCommitPayoff_ln (N μ : ℕ) (bH bL cH cL α ε : ℝ) (j : MultiStrategy)
    (k : ℕ) : multiCommitPayoff N μ bH bL cH cL α ε .ln j k = match j with
      | .hp | .lp | .hn | .hc => multiPayoffL N μ bL cL α (N - k)
      | .ln | .lc => multiPayoffL N μ bL cL α 0 := by cases j <;> rfl
@[simp, grind =] theorem multiCommitPayoff_hc (N μ : ℕ) (bH bL cH cL α ε : ℝ) (j : MultiStrategy)
    (k : ℕ) : multiCommitPayoff N μ bH bL cH cL α ε .hc j k = match j with
      | .hp | .lp =>
          if k = N then multiPayoffH N μ bH cH α N else optimalGroupPayoff N μ bH bL cH cL
      | .hn | .hc => multiPayoffH N μ bH cH α N
      | .ln | .lc => multiPayoffH N μ bH cH α k := by cases j <;> rfl
@[simp, grind =] theorem multiCommitPayoff_lc (N μ : ℕ) (bH bL cH cL α ε : ℝ) (j : MultiStrategy)
    (k : ℕ) : multiCommitPayoff N μ bH bL cH cL α ε .lc j k = match j with
      | .hp | .lp =>
          if k = N then multiPayoffL N μ bL cL α 0 else optimalGroupPayoff N μ bH bL cH cL
      | .hn | .hc => multiPayoffL N μ bL cL α (N - k)
      | .ln | .lc => multiPayoffL N μ bL cL α 0 := by cases j <;> rfl

/-- Focal `hp` and `lp` receive identical payoffs against every opponent and group size. -/
theorem multiCommitPayoff_hp_eq_lp (N μ : ℕ) (bH bL cH cL α ε : ℝ) (j : MultiStrategy) (k : ℕ) :
    multiCommitPayoff N μ bH bL cH cL α ε .hp j k =
      multiCommitPayoff N μ bH bL cH cL α ε .lp j k := by cases j <;> rfl

/-- Every focal strategy receives identical payoffs against opponent `lp` and opponent `hp`. -/
theorem multiCommitPayoff_eq_of_opp_lp (N μ : ℕ) (bH bL cH cL α ε : ℝ) (i : MultiStrategy)
    (k : ℕ) :
    multiCommitPayoff N μ bH bL cH cL α ε i .lp k =
      multiCommitPayoff N μ bH bL cH cL α ε i .hp k := by cases i <;> rfl

/-- At `k = N`, a focal player's payoff depends only on its own strategy, not on `j`. -/
theorem multiCommitPayoff_at_N (N μ : ℕ) (bH bL cH cL α ε : ℝ) (i j : MultiStrategy) :
    multiCommitPayoff N μ bH bL cH cL α ε i j N = match i with
      | .hp | .lp => optimalGroupPayoff N μ bH bL cH cL - ε / (N : ℝ)
      | .hn | .hc => multiPayoffH N μ bH cH α N
      | .ln | .lc => multiPayoffL N μ bL cL α 0 := by cases i <;> cases j <;> simp

/-! ### Discrepancy Witnesses for Printed Group Payoffs -/

/-- Counterexample `Π_L(5 - 4) = -1 / 4 < 1 = Π_L(4)`, separating `Π_L(N - k)` from `Π_L(k)`
for `L`-adopting focal players facing `H`-adopting opponents. -/
theorem erratum_table1_rows_7_9_13_counterexample :
    multiPayoffL 5 2 2 1 (1 / 2) (5 - 4) < multiPayoffL 5 2 2 1 (1 / 2) 4 := by
  rw [show (5 - 4 : ℕ) = 1 by decide, multiPayoffL_of_lt _ _ _ (by omega : (1 : ℕ) < 2),
    multiPayoffL_of_le _ _ _ (by omega : (2 : ℕ) ≤ 4)]; norm_num

/-- Counterexample `Π_L(0) = -2 / 5 < 1 = Π_L(5)`, separating `Π_L(0)` from `Π_L(N)` in all-`L`
groups. -/
theorem erratum_table1_rows_8_14_counterexample :
    multiPayoffL 5 2 2 1 (1 / 2) 0 < multiPayoffL 5 2 2 1 (1 / 2) 5 := by
  rw [multiPayoffL_of_lt _ _ _ (by omega : (0 : ℕ) < 2),
    multiPayoffL_of_le _ _ _ (by omega : (2 : ℕ) ≤ 5)]; norm_num

/-- Whenever `1 ≤ μ < N`, `0 < bL`, and `α < 1`, we have `Π_L(0) < Π_L(N)`. -/
theorem multiPayoffL_zero_lt_multiPayoffL_N {N μ : ℕ} {bL cL α : ℝ}
    (hμ1 : 1 ≤ μ) (hμN : μ < N) (hbL : 0 < bL) (hα : α < 1) :
    multiPayoffL N μ bL cL α 0 < multiPayoffL N μ bL cL α N := by
  rw [multiPayoffL_of_lt _ _ _ (by omega : (0 : ℕ) < μ),
    multiPayoffL_of_le _ _ _ (by omega : μ ≤ N)]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNμ : (0 : ℝ) < (N : ℝ) - (μ : ℝ) := sub_pos.mpr (by exact_mod_cast hμN)
  have hμpos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (by omega : 0 < μ)
  have hfrac : α * ((N : ℝ) - (μ : ℝ)) / ((N : ℝ) - (0 : ℕ)) < 1 := by
    rw [Nat.cast_zero, sub_zero, div_lt_one hNpos]; nlinarith
  nlinarith

/-! ### Fair-Agreement Risk-Dominance Thresholds -/

/-- Upper cost threshold `(A - Π_H(N)) / H_N` for `hp` (or `lp`) to risk-dominate `hc`. -/
noncomputable def multiEpsThresholdHC (N μ : ℕ) (bH bL cH cL α : ℝ) : ℝ :=
  (optimalGroupPayoff N μ bH bL cH cL - multiPayoffH N μ bH cH α N) / harmonicReal N
theorem multiEpsThresholdHC_def : multiEpsThresholdHC = fun (N μ : ℕ) bH bL cH cL α ↦
    (optimalGroupPayoff N μ bH bL cH cL - multiPayoffH N μ bH cH α N) / harmonicReal N := by rfl
@[simp, grind =] theorem multiEpsThresholdHC_apply (N μ : ℕ) (bH bL cH cL α : ℝ) :
    multiEpsThresholdHC N μ bH bL cH cL α =
      (optimalGroupPayoff N μ bH bL cH cL - multiPayoffH N μ bH cH α N) / harmonicReal N := by rfl

/-- Upper cost threshold `(A - Π_L(0)) / H_N` for `hp` (or `lp`) to risk-dominate `lc`. -/
noncomputable def multiEpsThresholdLC (N μ : ℕ) (bH bL cH cL α : ℝ) : ℝ :=
  (optimalGroupPayoff N μ bH bL cH cL - multiPayoffL N μ bL cL α 0) / harmonicReal N
theorem multiEpsThresholdLC_def : multiEpsThresholdLC = fun (N μ : ℕ) bH bL cH cL α ↦
    (optimalGroupPayoff N μ bH bL cH cL - multiPayoffL N μ bL cL α 0) / harmonicReal N := by rfl
@[simp, grind =] theorem multiEpsThresholdLC_apply (N μ : ℕ) (bH bL cH cL α : ℝ) :
    multiEpsThresholdLC N μ bH bL cH cL α =
      (optimalGroupPayoff N μ bH bL cH cL - multiPayoffL N μ bL cL α 0) / harmonicReal N := by rfl

/-- Upper cost threshold `N * (A - Π_H(N))` for `hp` (or `lp`) to risk-dominate `hn`. -/
noncomputable def multiEpsThresholdHN (N μ : ℕ) (bH bL cH cL α : ℝ) : ℝ :=
  (N : ℝ) * (optimalGroupPayoff N μ bH bL cH cL - multiPayoffH N μ bH cH α N)
theorem multiEpsThresholdHN_def : multiEpsThresholdHN = fun (N μ : ℕ) bH bL cH cL α ↦
    (N : ℝ) * (optimalGroupPayoff N μ bH bL cH cL - multiPayoffH N μ bH cH α N) := by rfl
@[simp, grind =] theorem multiEpsThresholdHN_apply (N μ : ℕ) (bH bL cH cL α : ℝ) :
    multiEpsThresholdHN N μ bH bL cH cL α =
      (N : ℝ) * (optimalGroupPayoff N μ bH bL cH cL - multiPayoffH N μ bH cH α N) := by rfl

/-- Upper cost threshold `N * (A + ∑_{k=1}^{N-1} Π_H(k) - ∑_{k=0}^{N-1} Π_L(k))` for `hp`
(or `lp`) to risk-dominate `ln`. -/
noncomputable def multiEpsThresholdLN (N μ : ℕ) (bH bL cH cL α : ℝ) : ℝ :=
  (N : ℝ) * (optimalGroupPayoff N μ bH bL cH cL +
    ∑ k ∈ Finset.Icc 1 (N - 1), multiPayoffH N μ bH cH α k -
    ∑ k ∈ Finset.range N, multiPayoffL N μ bL cL α k)
theorem multiEpsThresholdLN_def : multiEpsThresholdLN = fun (N μ : ℕ) bH bL cH cL α ↦
    (N : ℝ) * (optimalGroupPayoff N μ bH bL cH cL +
      ∑ k ∈ Finset.Icc 1 (N - 1), multiPayoffH N μ bH cH α k -
      ∑ k ∈ Finset.range N, multiPayoffL N μ bL cL α k) := by rfl
@[simp, grind =] theorem multiEpsThresholdLN_apply (N μ : ℕ) (bH bL cH cL α : ℝ) :
    multiEpsThresholdLN N μ bH bL cH cL α = (N : ℝ) * (optimalGroupPayoff N μ bH bL cH cL +
      ∑ k ∈ Finset.Icc 1 (N - 1), multiPayoffH N μ bH cH α k -
      ∑ k ∈ Finset.range N, multiPayoffL N μ bL cL α k) := by rfl

/-- Combined upper threshold on `ε` for commitment proposers (`hp`, `lp`) to risk-dominate all
four non-proposing strategies (`hc`, `lc`, `hn`, `ln`). -/
noncomputable def multiEpsThresholdMin (N μ : ℕ) (bH bL cH cL α : ℝ) : ℝ :=
  min (min (multiEpsThresholdHC N μ bH bL cH cL α) (multiEpsThresholdLC N μ bH bL cH cL α))
      (min (multiEpsThresholdHN N μ bH bL cH cL α) (multiEpsThresholdLN N μ bH bL cH cL α))
theorem multiEpsThresholdMin_def : multiEpsThresholdMin = fun (N μ : ℕ) bH bL cH cL α ↦
    min (min (multiEpsThresholdHC N μ bH bL cH cL α) (multiEpsThresholdLC N μ bH bL cH cL α))
      (min (multiEpsThresholdHN N μ bH bL cH cL α)
        (multiEpsThresholdLN N μ bH bL cH cL α)) := by rfl
@[simp, grind =] theorem multiEpsThresholdMin_apply (N μ : ℕ) (bH bL cH cL α : ℝ) :
    multiEpsThresholdMin N μ bH bL cH cL α =
      min (min (multiEpsThresholdHC N μ bH bL cH cL α) (multiEpsThresholdLC N μ bH bL cH cL α))
        (min (multiEpsThresholdHN N μ bH bL cH cL α)
          (multiEpsThresholdLN N μ bH bL cH cL α)) := by rfl

private theorem sum_Icc_ite_top {N : ℕ} (hN : 1 ≤ N) (a : ℝ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 N, (if k = N then a else f k) = (∑ k ∈ Finset.Icc 1 (N - 1), f k) + a := by
  have hsplit : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
    ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), add_comm]
  exact congrArg (· + a) (Finset.sum_congr rfl fun k hk ↦
    ite_eq_right_iff.mpr fun h ↦ by have := Finset.mem_Icc.mp hk; omega)

private theorem sum_range_ite_zero {N : ℕ} (hN : 1 ≤ N) (a b : ℝ) :
    ∑ k ∈ Finset.range N, (if N - k = N then a else b) = a + ((N : ℝ) - 1) * b := by
  have hsplit : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), Nat.sub_zero,
    ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  have hrest : ∑ k ∈ Finset.Icc 1 (N - 1), (if N - k = N then a else b) =
      ∑ _k ∈ Finset.Icc 1 (N - 1), b :=
    Finset.sum_congr rfl fun k hk ↦
      ite_eq_right_iff.mpr fun h ↦ by have := Finset.mem_Icc.mp hk; omega
  rw [hrest, sum_Icc_const, Nat.cast_sub hN, Nat.cast_one]

private theorem sum_diff_hp_hc {N : ℕ} (hN : 1 ≤ N) (μ : ℕ) (bH bL cH cL α ε : ℝ) :
    ∑ k ∈ Finset.Icc 1 N, multiCommitPayoff N μ bH bL cH cL α ε .hp .hc k -
        ∑ k ∈ Finset.range N, multiCommitPayoff N μ bH bL cH cL α ε .hc .hp (N - k) =
      optimalGroupPayoff N μ bH bL cH cL - multiPayoffH N μ bH cH α N - ε * harmonicReal N := by
  simp only [multiCommitPayoff_hp, multiCommitPayoff_hc, Finset.sum_sub_distrib, sum_Icc_const,
    harmonicReal_apply, div_eq_mul_inv, ← Finset.mul_sum, sum_range_ite_zero hN]; ring

private theorem sum_diff_hp_lc {N : ℕ} (hN : 1 ≤ N) (μ : ℕ) (bH bL cH cL α ε : ℝ) :
    ∑ k ∈ Finset.Icc 1 N, multiCommitPayoff N μ bH bL cH cL α ε .hp .lc k -
        ∑ k ∈ Finset.range N, multiCommitPayoff N μ bH bL cH cL α ε .lc .hp (N - k) =
      optimalGroupPayoff N μ bH bL cH cL - multiPayoffL N μ bL cL α 0 - ε * harmonicReal N := by
  simp only [multiCommitPayoff_hp, multiCommitPayoff_lc, Finset.sum_sub_distrib, sum_Icc_const,
    harmonicReal_apply, div_eq_mul_inv, ← Finset.mul_sum, sum_range_ite_zero hN]; ring

private theorem sum_diff_hp_hn {N : ℕ} (hN : 1 ≤ N) (μ : ℕ) (bH bL cH cL α ε : ℝ) :
    ∑ k ∈ Finset.Icc 1 N, multiCommitPayoff N μ bH bL cH cL α ε .hp .hn k -
        ∑ k ∈ Finset.range N, multiCommitPayoff N μ bH bL cH cL α ε .hn .hp (N - k) =
      (optimalGroupPayoff N μ bH bL cH cL - multiPayoffH N μ bH cH α N) - ε / (N : ℝ) := by
  simp only [multiCommitPayoff_hp, multiCommitPayoff_hn, sum_Icc_ite_top hN]
  rw [sum_Icc_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hN,
    Nat.cast_one]; ring

private theorem sum_diff_hp_ln {N : ℕ} (hN : 1 ≤ N) (μ : ℕ) (bH bL cH cL α ε : ℝ) :
    ∑ k ∈ Finset.Icc 1 N, multiCommitPayoff N μ bH bL cH cL α ε .hp .ln k -
        ∑ k ∈ Finset.range N, multiCommitPayoff N μ bH bL cH cL α ε .ln .hp (N - k) =
      (optimalGroupPayoff N μ bH bL cH cL +
        ∑ k ∈ Finset.Icc 1 (N - 1), multiPayoffH N μ bH cH α k -
        ∑ k ∈ Finset.range N, multiPayoffL N μ bL cL α k) - ε / (N : ℝ) := by
  simp only [multiCommitPayoff_hp, sum_Icc_ite_top hN]
  have h2 : ∑ k ∈ Finset.range N, multiCommitPayoff N μ bH bL cH cL α ε .ln .hp (N - k) =
      ∑ k ∈ Finset.range N, multiPayoffL N μ bL cL α k :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [multiCommitPayoff_ln, show N - (N - k) = k by have := Finset.mem_range.mp hk; omega]
  rw [h2]; ring

/-- Exact weak risk-dominance condition of `hp` against `hc`. -/
theorem isMultiplayerRiskDominant_hp_hc_iff {N : ℕ} (hN : 1 ≤ N) (μ : ℕ) (bH bL cH cL α ε : ℝ) :
    IsMultiplayerRiskDominant N (multiCommitPayoff N μ bH bL cH cL α ε .hp .hc)
      (fun k ↦ multiCommitPayoff N μ bH bL cH cL α ε .hc .hp (N - k)) ↔
      ε ≤ multiEpsThresholdHC N μ bH bL cH cL α := by
  rw [isMultiplayerRiskDominant_iff, ← sub_nonneg, sum_diff_hp_hc hN, multiEpsThresholdHC_apply,
    le_div_iff₀ (harmonicReal_pos hN), sub_nonneg]
/-- Exact strict risk-dominance condition of `hp` against `hc`. -/
theorem isStrictMultiplayerRiskDominant_hp_hc_iff {N : ℕ} (hN : 1 ≤ N) (μ : ℕ)
    (bH bL cH cL α ε : ℝ) :
    IsStrictMultiplayerRiskDominant N (multiCommitPayoff N μ bH bL cH cL α ε .hp .hc)
      (fun k ↦ multiCommitPayoff N μ bH bL cH cL α ε .hc .hp (N - k)) ↔
      ε < multiEpsThresholdHC N μ bH bL cH cL α := by
  rw [isStrictMultiplayerRiskDominant_iff, ← sub_pos, sum_diff_hp_hc hN, multiEpsThresholdHC_apply,
    lt_div_iff₀ (harmonicReal_pos hN), sub_pos]

/-- Exact weak risk-dominance condition of `hp` against `lc`. -/
theorem isMultiplayerRiskDominant_hp_lc_iff {N : ℕ} (hN : 1 ≤ N) (μ : ℕ) (bH bL cH cL α ε : ℝ) :
    IsMultiplayerRiskDominant N (multiCommitPayoff N μ bH bL cH cL α ε .hp .lc)
      (fun k ↦ multiCommitPayoff N μ bH bL cH cL α ε .lc .hp (N - k)) ↔
      ε ≤ multiEpsThresholdLC N μ bH bL cH cL α := by
  rw [isMultiplayerRiskDominant_iff, ← sub_nonneg, sum_diff_hp_lc hN, multiEpsThresholdLC_apply,
    le_div_iff₀ (harmonicReal_pos hN), sub_nonneg]
/-- Exact strict risk-dominance condition of `hp` against `lc`. -/
theorem isStrictMultiplayerRiskDominant_hp_lc_iff {N : ℕ} (hN : 1 ≤ N) (μ : ℕ)
    (bH bL cH cL α ε : ℝ) :
    IsStrictMultiplayerRiskDominant N (multiCommitPayoff N μ bH bL cH cL α ε .hp .lc)
      (fun k ↦ multiCommitPayoff N μ bH bL cH cL α ε .lc .hp (N - k)) ↔
      ε < multiEpsThresholdLC N μ bH bL cH cL α := by
  rw [isStrictMultiplayerRiskDominant_iff, ← sub_pos, sum_diff_hp_lc hN, multiEpsThresholdLC_apply,
    lt_div_iff₀ (harmonicReal_pos hN), sub_pos]

/-- Exact weak risk-dominance condition of `hp` against `hn`. -/
theorem isMultiplayerRiskDominant_hp_hn_iff {N : ℕ} (hN : 1 ≤ N) (μ : ℕ) (bH bL cH cL α ε : ℝ) :
    IsMultiplayerRiskDominant N (multiCommitPayoff N μ bH bL cH cL α ε .hp .hn)
      (fun k ↦ multiCommitPayoff N μ bH bL cH cL α ε .hn .hp (N - k)) ↔
      ε ≤ multiEpsThresholdHN N μ bH bL cH cL α := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [isMultiplayerRiskDominant_iff, ← sub_nonneg, sum_diff_hp_hn hN, multiEpsThresholdHN_apply,
    sub_nonneg, div_le_iff₀ hNpos, mul_comm]
/-- Exact strict risk-dominance condition of `hp` against `hn`. -/
theorem isStrictMultiplayerRiskDominant_hp_hn_iff {N : ℕ} (hN : 1 ≤ N) (μ : ℕ)
    (bH bL cH cL α ε : ℝ) :
    IsStrictMultiplayerRiskDominant N (multiCommitPayoff N μ bH bL cH cL α ε .hp .hn)
      (fun k ↦ multiCommitPayoff N μ bH bL cH cL α ε .hn .hp (N - k)) ↔
      ε < multiEpsThresholdHN N μ bH bL cH cL α := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [isStrictMultiplayerRiskDominant_iff, ← sub_pos, sum_diff_hp_hn hN, multiEpsThresholdHN_apply,
    sub_pos, div_lt_iff₀ hNpos, mul_comm]

/-- Exact weak risk-dominance condition of `hp` against `ln`. -/
theorem isMultiplayerRiskDominant_hp_ln_iff {N : ℕ} (hN : 1 ≤ N) (μ : ℕ) (bH bL cH cL α ε : ℝ) :
    IsMultiplayerRiskDominant N (multiCommitPayoff N μ bH bL cH cL α ε .hp .ln)
      (fun k ↦ multiCommitPayoff N μ bH bL cH cL α ε .ln .hp (N - k)) ↔
      ε ≤ multiEpsThresholdLN N μ bH bL cH cL α := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [isMultiplayerRiskDominant_iff, ← sub_nonneg, sum_diff_hp_ln hN, multiEpsThresholdLN_apply,
    sub_nonneg, div_le_iff₀ hNpos, mul_comm]
/-- Exact strict risk-dominance condition of `hp` against `ln`. -/
theorem isStrictMultiplayerRiskDominant_hp_ln_iff {N : ℕ} (hN : 1 ≤ N) (μ : ℕ)
    (bH bL cH cL α ε : ℝ) :
    IsStrictMultiplayerRiskDominant N (multiCommitPayoff N μ bH bL cH cL α ε .hp .ln)
      (fun k ↦ multiCommitPayoff N μ bH bL cH cL α ε .ln .hp (N - k)) ↔
      ε < multiEpsThresholdLN N μ bH bL cH cL α := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [isStrictMultiplayerRiskDominant_iff, ← sub_pos, sum_diff_hp_ln hN, multiEpsThresholdLN_apply,
    sub_pos, div_lt_iff₀ hNpos, mul_comm]

/-- Under fair agreements, `hp` weakly risk-dominates `lp`. -/
theorem isMultiplayerRiskDominant_hp_lp (N μ : ℕ) (bH bL cH cL α ε : ℝ) :
    IsMultiplayerRiskDominant N (multiCommitPayoff N μ bH bL cH cL α ε .hp .lp)
      (fun k ↦ multiCommitPayoff N μ bH bL cH cL α ε .lp .hp (N - k)) := by
  rw [isMultiplayerRiskDominant_iff]; simp only [multiCommitPayoff_hp, multiCommitPayoff_lp]
  rw [sum_Icc_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
/-- Under fair agreements, `lp` weakly risk-dominates `hp`. -/
theorem isMultiplayerRiskDominant_lp_hp (N μ : ℕ) (bH bL cH cL α ε : ℝ) :
    IsMultiplayerRiskDominant N (multiCommitPayoff N μ bH bL cH cL α ε .lp .hp)
      (fun k ↦ multiCommitPayoff N μ bH bL cH cL α ε .hp .lp (N - k)) := by
  rw [isMultiplayerRiskDominant_iff]; simp only [multiCommitPayoff_hp, multiCommitPayoff_lp]
  rw [sum_Icc_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Weak risk dominance of `lp` against any strategy `s` is equivalent to that of `hp`. -/
theorem isMultiplayerRiskDominant_lp_iff_hp (N μ : ℕ) (bH bL cH cL α ε : ℝ) (s : MultiStrategy) :
    IsMultiplayerRiskDominant N (multiCommitPayoff N μ bH bL cH cL α ε .lp s)
      (fun k ↦ multiCommitPayoff N μ bH bL cH cL α ε s .lp (N - k)) ↔
      IsMultiplayerRiskDominant N (multiCommitPayoff N μ bH bL cH cL α ε .hp s)
        (fun k ↦ multiCommitPayoff N μ bH bL cH cL α ε s .hp (N - k)) := by
  simp_rw [isMultiplayerRiskDominant_iff, ← multiCommitPayoff_hp_eq_lp,
    multiCommitPayoff_eq_of_opp_lp]
/-- Strict risk dominance of `lp` against any strategy `s` is equivalent to that of `hp`. -/
theorem isStrictMultiplayerRiskDominant_lp_iff_hp (N μ : ℕ) (bH bL cH cL α ε : ℝ)
    (s : MultiStrategy) :
    IsStrictMultiplayerRiskDominant N (multiCommitPayoff N μ bH bL cH cL α ε .lp s)
      (fun k ↦ multiCommitPayoff N μ bH bL cH cL α ε s .lp (N - k)) ↔
      IsStrictMultiplayerRiskDominant N (multiCommitPayoff N μ bH bL cH cL α ε .hp s)
        (fun k ↦ multiCommitPayoff N μ bH bL cH cL α ε s .hp (N - k)) := by
  simp_rw [isStrictMultiplayerRiskDominant_iff, ← multiCommitPayoff_hp_eq_lp,
    multiCommitPayoff_eq_of_opp_lp]

/-- Combined weak risk-dominance theorem for `hp` against all four non-proposers. -/
theorem isMultiplayerRiskDominant_hp_all_nonProposers_iff {N : ℕ} (hN : 1 ≤ N) (μ : ℕ)
    (bH bL cH cL α ε : ℝ) :
    (∀ s : MultiStrategy, s ≠ .hp → s ≠ .lp →
        IsMultiplayerRiskDominant N (multiCommitPayoff N μ bH bL cH cL α ε .hp s)
          (fun k ↦ multiCommitPayoff N μ bH bL cH cL α ε s .hp (N - k))) ↔
      ε ≤ multiEpsThresholdMin N μ bH bL cH cL α := by
  rw [multiEpsThresholdMin_apply, le_min_iff, le_min_iff, le_min_iff]
  exact ⟨fun h ↦
    ⟨⟨(isMultiplayerRiskDominant_hp_hc_iff hN ..).mp (h .hc (by decide) (by decide)),
      (isMultiplayerRiskDominant_hp_lc_iff hN ..).mp (h .lc (by decide) (by decide))⟩,
     ⟨(isMultiplayerRiskDominant_hp_hn_iff hN ..).mp (h .hn (by decide) (by decide)),
      (isMultiplayerRiskDominant_hp_ln_iff hN ..).mp (h .ln (by decide) (by decide))⟩⟩,
    fun ⟨⟨hhc, hlc⟩, ⟨hhn, hln⟩⟩ s hs1 hs2 ↦ match s with
    | .hp => absurd rfl hs1 | .lp => absurd rfl hs2
    | .hn => (isMultiplayerRiskDominant_hp_hn_iff hN ..).mpr hhn
    | .ln => (isMultiplayerRiskDominant_hp_ln_iff hN ..).mpr hln
    | .hc => (isMultiplayerRiskDominant_hp_hc_iff hN ..).mpr hhc
    | .lc => (isMultiplayerRiskDominant_hp_lc_iff hN ..).mpr hlc⟩
/-- Combined strict risk-dominance theorem for `hp` against all four non-proposers. -/
theorem isStrictMultiplayerRiskDominant_hp_all_nonProposers_iff {N : ℕ} (hN : 1 ≤ N) (μ : ℕ)
    (bH bL cH cL α ε : ℝ) :
    (∀ s : MultiStrategy, s ≠ .hp → s ≠ .lp →
        IsStrictMultiplayerRiskDominant N (multiCommitPayoff N μ bH bL cH cL α ε .hp s)
          (fun k ↦ multiCommitPayoff N μ bH bL cH cL α ε s .hp (N - k))) ↔
      ε < multiEpsThresholdMin N μ bH bL cH cL α := by
  rw [multiEpsThresholdMin_apply, lt_min_iff, lt_min_iff, lt_min_iff]
  exact ⟨fun h ↦
    ⟨⟨(isStrictMultiplayerRiskDominant_hp_hc_iff hN ..).mp (h .hc (by decide) (by decide)),
      (isStrictMultiplayerRiskDominant_hp_lc_iff hN ..).mp (h .lc (by decide) (by decide))⟩,
     ⟨(isStrictMultiplayerRiskDominant_hp_hn_iff hN ..).mp (h .hn (by decide) (by decide)),
      (isStrictMultiplayerRiskDominant_hp_ln_iff hN ..).mp (h .ln (by decide) (by decide))⟩⟩,
    fun ⟨⟨hhc, hlc⟩, ⟨hhn, hln⟩⟩ s hs1 hs2 ↦ match s with
    | .hp => absurd rfl hs1 | .lp => absurd rfl hs2
    | .hn => (isStrictMultiplayerRiskDominant_hp_hn_iff hN ..).mpr hhn
    | .ln => (isStrictMultiplayerRiskDominant_hp_ln_iff hN ..).mpr hln
    | .hc => (isStrictMultiplayerRiskDominant_hp_hc_iff hN ..).mpr hhc
    | .lc => (isStrictMultiplayerRiskDominant_hp_lc_iff hN ..).mpr hlc⟩
/-- Combined weak risk-dominance theorem for `lp` against all four non-proposers. -/
theorem isMultiplayerRiskDominant_lp_all_nonProposers_iff {N : ℕ} (hN : 1 ≤ N) (μ : ℕ)
    (bH bL cH cL α ε : ℝ) :
    (∀ s : MultiStrategy, s ≠ .hp → s ≠ .lp →
        IsMultiplayerRiskDominant N (multiCommitPayoff N μ bH bL cH cL α ε .lp s)
          (fun k ↦ multiCommitPayoff N μ bH bL cH cL α ε s .lp (N - k))) ↔
      ε ≤ multiEpsThresholdMin N μ bH bL cH cL α := by
  simp_rw [isMultiplayerRiskDominant_lp_iff_hp]
  exact isMultiplayerRiskDominant_hp_all_nonProposers_iff hN μ bH bL cH cL α ε
/-- Combined strict risk-dominance theorem for `lp` against all four non-proposers. -/
theorem isStrictMultiplayerRiskDominant_lp_all_nonProposers_iff {N : ℕ} (hN : 1 ≤ N) (μ : ℕ)
    (bH bL cH cL α ε : ℝ) :
    (∀ s : MultiStrategy, s ≠ .hp → s ≠ .lp →
        IsStrictMultiplayerRiskDominant N (multiCommitPayoff N μ bH bL cH cL α ε .lp s)
          (fun k ↦ multiCommitPayoff N μ bH bL cH cL α ε s .lp (N - k))) ↔
      ε < multiEpsThresholdMin N μ bH bL cH cL α := by
  simp_rw [isStrictMultiplayerRiskDominant_lp_iff_hp]
  exact isStrictMultiplayerRiskDominant_hp_all_nonProposers_iff hN μ bH bL cH cL α ε

/-! ### Qualitative Structural Properties of the Thresholds -/

/-- When `μ = N`, all players can adopt `H` without crowding and the `hc` threshold vanishes. -/
theorem multiEpsThresholdHC_eq_zero_of_mu_eq_N {N : ℕ} (hN : 1 ≤ N) (bH bL cH cL α : ℝ) :
    multiEpsThresholdHC N N bH bL cH cL α = 0 := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [multiEpsThresholdHC_apply, optimalGroupPayoff_apply, multiPayoffH_of_le _ _ _ le_rfl]
  field_simp [hNne]; ring
/-- When `μ = N`, all players can adopt `H` without crowding and the `hn` threshold vanishes. -/
theorem multiEpsThresholdHN_eq_zero_of_mu_eq_N {N : ℕ} (hN : 1 ≤ N) (bH bL cH cL α : ℝ) :
    multiEpsThresholdHN N N bH bL cH cL α = 0 := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [multiEpsThresholdHN_apply, optimalGroupPayoff_apply, multiPayoffH_of_le _ _ _ le_rfl]
  field_simp [hNne]; ring
/-- When `μ = N` and `0 < ε`, `hp` is never risk-dominant against `hc`. -/
theorem not_isMultiplayerRiskDominant_hp_hc_of_mu_eq_N {N : ℕ} (hN : 1 ≤ N)
    {bH bL cH cL α ε : ℝ} (hε : 0 < ε) :
    ¬ IsMultiplayerRiskDominant N (multiCommitPayoff N N bH bL cH cL α ε .hp .hc)
        (fun k ↦ multiCommitPayoff N N bH bL cH cL α ε .hc .hp (N - k)) := by
  rw [isMultiplayerRiskDominant_hp_hc_iff hN, multiEpsThresholdHC_eq_zero_of_mu_eq_N hN]; linarith
/-- When `μ = N` and `0 < ε`, `hp` is never risk-dominant against `hn`. -/
theorem not_isMultiplayerRiskDominant_hp_hn_of_mu_eq_N {N : ℕ} (hN : 1 ≤ N)
    {bH bL cH cL α ε : ℝ} (hε : 0 < ε) :
    ¬ IsMultiplayerRiskDominant N (multiCommitPayoff N N bH bL cH cL α ε .hp .hn)
        (fun k ↦ multiCommitPayoff N N bH bL cH cL α ε .hn .hp (N - k)) := by
  rw [isMultiplayerRiskDominant_hp_hn_iff hN, multiEpsThresholdHN_eq_zero_of_mu_eq_N hN]; linarith

/-- For `N ≥ 2` and positive surplus `Π_H(N) < A`, the `hc` threshold is tighter than `hn`. -/
theorem multiEpsThresholdHC_lt_multiEpsThresholdHN {N μ : ℕ} {bH bL cH cL α : ℝ}
    (hN : 2 ≤ N) (hgap : multiPayoffH N μ bH cH α N < optimalGroupPayoff N μ bH bL cH cL) :
    multiEpsThresholdHC N μ bH bL cH cL α < multiEpsThresholdHN N μ bH bL cH cL α := by
  have hH1 : 1 < harmonicReal N := one_lt_harmonicReal hN
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hprod : 1 < (N : ℝ) * harmonicReal N := by nlinarith
  rw [multiEpsThresholdHC_apply, multiEpsThresholdHN_apply, div_lt_iff₀ (lt_trans zero_lt_one hH1)]
  nlinarith

private theorem multiPayoffH_mono_alpha {N μ : ℕ} {bH cH α₁ α₂ : ℝ}
    (hbH : 0 ≤ bH) (hα : α₁ ≤ α₂) (k : ℕ) :
    multiPayoffH N μ bH cH α₁ k ≤ multiPayoffH N μ bH cH α₂ k := by
  by_cases hk : k ≤ μ
  · rw [multiPayoffH_of_le _ _ _ hk, multiPayoffH_of_le _ _ _ hk]
  · rw [multiPayoffH_of_gt _ _ _ (not_le.mp hk), multiPayoffH_of_gt _ _ _ (not_le.mp hk)]
    have h1 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg μ))
        (Nat.cast_nonneg k)) hbH
    linarith

/-- Increasing market generosity `α` weakly decreases the `hc` cost threshold. -/
theorem multiEpsThresholdHC_anti_alpha {N μ : ℕ} {bH bL cH cL α₁ α₂ : ℝ}
    (hN : 1 ≤ N) (hbH : 0 ≤ bH) (hα : α₁ ≤ α₂) :
    multiEpsThresholdHC N μ bH bL cH cL α₂ ≤ multiEpsThresholdHC N μ bH bL cH cL α₁ := by
  rw [multiEpsThresholdHC_apply, multiEpsThresholdHC_apply]
  have hmono := multiPayoffH_mono_alpha (N := N) (μ := μ) (cH := cH) hbH hα N
  exact div_le_div_of_nonneg_right (by linarith) (harmonicReal_pos hN).le

/-- Increasing market generosity `α` weakly decreases the `lc` cost threshold. -/
theorem multiEpsThresholdLC_anti_alpha {N μ : ℕ} {bH bL cH cL α₁ α₂ : ℝ}
    (hN : 1 ≤ N) (hμN : μ ≤ N) (hbL : 0 ≤ bL) (hα : α₁ ≤ α₂) :
    multiEpsThresholdLC N μ bH bL cH cL α₂ ≤ multiEpsThresholdLC N μ bH bL cH cL α₁ := by
  rw [multiEpsThresholdLC_apply, multiEpsThresholdLC_apply]
  have hmono : multiPayoffL N μ bL cL α₁ 0 ≤ multiPayoffL N μ bL cL α₂ 0 := by
    by_cases hμ : μ ≤ 0
    · rw [multiPayoffL_of_le _ _ _ hμ, multiPayoffL_of_le _ _ _ hμ]
    · rw [multiPayoffL_of_lt _ _ _ (not_le.mp hμ), multiPayoffL_of_lt _ _ _ (not_le.mp hμ),
        Nat.cast_zero, sub_zero]
      have hNμ : 0 ≤ (N : ℝ) - (μ : ℝ) := sub_nonneg.mpr (by exact_mod_cast hμN)
      have h1 := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hα hNμ) (Nat.cast_nonneg N)) hbL
      linarith
  exact div_le_div_of_nonneg_right (by linarith) (harmonicReal_pos hN).le

/-- Increasing market generosity `α` weakly decreases the `hn` cost threshold. -/
theorem multiEpsThresholdHN_anti_alpha {N μ : ℕ} {bH bL cH cL α₁ α₂ : ℝ}
    (hbH : 0 ≤ bH) (hα : α₁ ≤ α₂) :
    multiEpsThresholdHN N μ bH bL cH cL α₂ ≤ multiEpsThresholdHN N μ bH bL cH cL α₁ := by
  rw [multiEpsThresholdHN_apply, multiEpsThresholdHN_apply]
  have hmono := multiPayoffH_mono_alpha (N := N) (μ := μ) (cH := cH) hbH hα N
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N)

/-! ### Finite-`Z` Hypergeometric Fixation and Rare-Mutation Markov Chain -/

/-- Fixation probability of a single `j`-mutant invading `Z - 1` `i`-residents in the `N`-player
commitment game under Fermi imitation with selection intensity `β`. -/
noncomputable def multiFixationProb (N μ : ℕ) (bH bL cH cL α ε : ℝ) (Z : ℕ) (β : ℝ)
    (i j : MultiStrategy) : ℝ :=
  fermiFixationProb Z β
    (fun x ↦ multiplayerAvgFocalPayoff N Z x (multiCommitPayoff N μ bH bL cH cL α ε j i))
    (fun x ↦ multiplayerAvgOppPayoff N Z x
      (fun k ↦ multiCommitPayoff N μ bH bL cH cL α ε i j (N - k)))
theorem multiFixationProb_def : multiFixationProb = fun N μ bH bL cH cL α ε Z β i j ↦
    fermiFixationProb Z β
      (fun x ↦ multiplayerAvgFocalPayoff N Z x (multiCommitPayoff N μ bH bL cH cL α ε j i))
      (fun x ↦ multiplayerAvgOppPayoff N Z x
        (fun k ↦ multiCommitPayoff N μ bH bL cH cL α ε i j (N - k))) := by rfl
@[simp, grind =] theorem multiFixationProb_apply (N μ : ℕ) (bH bL cH cL α ε : ℝ) (Z : ℕ) (β : ℝ)
    (i j : MultiStrategy) :
    multiFixationProb N μ bH bL cH cL α ε Z β i j = fermiFixationProb Z β
      (fun x ↦ multiplayerAvgFocalPayoff N Z x (multiCommitPayoff N μ bH bL cH cL α ε j i))
      (fun x ↦ multiplayerAvgOppPayoff N Z x
        (fun k ↦ multiCommitPayoff N μ bH bL cH cL α ε i j (N - k))) := by rfl

/-- Every multiplayer Fermi fixation probability is strictly positive. -/
theorem multiFixationProb_pos (N μ : ℕ) (bH bL cH cL α ε : ℝ) (Z : ℕ) (β : ℝ)
    (i j : MultiStrategy) : 0 < multiFixationProb N μ bH bL cH cL α ε Z β i j :=
  fermiFixationProb_pos Z β _ _
/-- Every multiplayer Fermi fixation probability is at most `1`. -/
theorem multiFixationProb_le_one (N μ : ℕ) (bH bL cH cL α ε : ℝ) (Z : ℕ) (β : ℝ)
    (i j : MultiStrategy) : multiFixationProb N μ bH bL cH cL α ε Z β i j ≤ 1 :=
  fermiFixationProb_le_one Z β _ _
/-- For `Z ≥ 2`, every multiplayer Fermi fixation probability is strictly less than `1`. -/
theorem multiFixationProb_lt_one (N μ : ℕ) (bH bL cH cL α ε : ℝ) {Z : ℕ} (hZ : 2 ≤ Z) (β : ℝ)
    (i j : MultiStrategy) : multiFixationProb N μ bH bL cH cL α ε Z β i j < 1 :=
  fermiFixationProb_lt_one hZ β _ _

/-- Embedded rare-mutation transition matrix on the six strategies of the `N`-player game. -/
noncomputable def multiTransitionMatrix (N μ : ℕ) (bH bL cH cL α ε : ℝ) (Z : ℕ) (β : ℝ) :
    Matrix MultiStrategy MultiStrategy ℝ :=
  rareMutationMatrix (multiFixationProb N μ bH bL cH cL α ε Z β)
theorem multiTransitionMatrix_def (N μ : ℕ) (bH bL cH cL α ε : ℝ) (Z : ℕ) (β : ℝ) :
    multiTransitionMatrix N μ bH bL cH cL α ε Z β =
      rareMutationMatrix (multiFixationProb N μ bH bL cH cL α ε Z β) := by rfl

/-- The rare-mutation transition matrix of the multi-player commitment game is row-stochastic. -/
theorem isStochasticMatrix_multiTransitionMatrix (N μ : ℕ) (bH bL cH cL α ε : ℝ) (Z : ℕ) (β : ℝ) :
    IsStochasticMatrix (multiTransitionMatrix N μ bH bL cH cL α ε Z β) :=
  isStochasticMatrix_rareMutationMatrix (by simp) fun _ _ _ ↦
    ⟨(multiFixationProb_pos ..).le, multiFixationProb_le_one ..⟩
/-- The rare-mutation transition matrix of the multi-player commitment game is irreducible. -/
theorem isIrreducible_multiTransitionMatrix (N μ : ℕ) (bH bL cH cL α ε : ℝ) (Z : ℕ) (β : ℝ) :
    (multiTransitionMatrix N μ bH bL cH cL α ε Z β).IsIrreducible :=
  isIrreducible_rareMutationMatrix (by simp) fun _ _ _ ↦
    ⟨multiFixationProb_pos .., multiFixationProb_le_one ..⟩
/-- The rare-mutation transition matrix of the multi-player commitment game is unichain. -/
theorem isUnichain_multiTransitionMatrix (N μ : ℕ) (bH bL cH cL α ε : ℝ) (Z : ℕ) (β : ℝ) :
    (multiTransitionMatrix N μ bH bL cH cL α ε Z β).IsUnichain :=
  isUnichain_rareMutationMatrix (by simp) fun _ _ _ ↦
    ⟨multiFixationProb_pos .., multiFixationProb_le_one ..⟩
/-- The rare-mutation Markov chain admits a unique stationary probability distribution. -/
theorem existsUnique_stationary_multiTransitionMatrix (N μ : ℕ) (bH bL cH cL α ε : ℝ)
    (Z : ℕ) (β : ℝ) :
    ∃! π : MultiStrategy → ℝ,
      IsProbDist π ∧ IsStationaryMeasure (multiTransitionMatrix N μ bH bL cH cL α ε Z β) π :=
  existsUnique_stationary_rareMutationMatrix (by simp) fun _ _ _ ↦
    ⟨multiFixationProb_pos .., multiFixationProb_le_one ..⟩

private theorem multiFixationProb_eq_swapped (N μ : ℕ) (bH bL cH cL α ε : ℝ) (Z : ℕ) (β : ℝ)
    (i j : MultiStrategy) :
    multiFixationProb N μ bH bL cH cL α ε Z β i j = fermiFixationProb Z β
      (fun y ↦ multiplayerAvgOppPayoff N Z (Z - y)
        (fun k ↦ multiCommitPayoff N μ bH bL cH cL α ε j i (N - k)))
      (fun y ↦ multiplayerAvgFocalPayoff N Z (Z - y)
        (multiCommitPayoff N μ bH bL cH cL α ε i j)) := by
  rw [fermiFixationProb_multiplayer_reverse_eq, multiFixationProb_apply]
  refine fermiFixationProb_congr (fun y _ ↦ ?_) (fun _ _ ↦ rfl)
  simp only [multiplayerAvgFocalPayoff_apply]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [show N - (N - (k + 1)) = k + 1 by have := Finset.mem_range.mp hk; omega]

/-- Under fair agreements, invasion probabilities out of `lp` equal those out of `hp`. -/
theorem multiFixationProb_lp_left (N μ : ℕ) (bH bL cH cL α ε : ℝ) (Z : ℕ) (β : ℝ)
    (s : MultiStrategy) :
    multiFixationProb N μ bH bL cH cL α ε Z β .lp s =
      multiFixationProb N μ bH bL cH cL α ε Z β .hp s := by
  rw [multiFixationProb_apply, multiFixationProb_apply]; congr 1 <;> (ext x; congr 1; ext k)
  · exact multiCommitPayoff_eq_of_opp_lp ..
  · exact (multiCommitPayoff_hp_eq_lp ..).symm
/-- Under fair agreements, invasion probabilities of `lp` into `s` equal those of `hp` into `s`. -/
theorem multiFixationProb_lp_right (N μ : ℕ) (bH bL cH cL α ε : ℝ) (Z : ℕ) (β : ℝ)
    (s : MultiStrategy) :
    multiFixationProb N μ bH bL cH cL α ε Z β s .lp =
      multiFixationProb N μ bH bL cH cL α ε Z β s .hp := by
  rw [multiFixationProb_apply, multiFixationProb_apply]; congr 1 <;> (ext x; congr 1; ext k)
  · exact (multiCommitPayoff_hp_eq_lp ..).symm
  · exact multiCommitPayoff_eq_of_opp_lp ..

/-- Asymptotic large-`Z` fixation dominance of `hp` against all four non-proposers whenever
`0 < β` and `ε < multiEpsThresholdMin`. -/
theorem exists_largeZ_fixation_dominance_multi_hp {N : ℕ} (hN : 1 ≤ N) (μ : ℕ)
    {bH bL cH cL α ε β : ℝ} (hβ : 0 < β) (hε : ε < multiEpsThresholdMin N μ bH bL cH cL α) :
    ∃ Z₀ : ℕ, N ≤ Z₀ ∧ ∀ Z : ℕ, Z₀ ≤ Z → ∀ s : MultiStrategy, s ≠ .hp → s ≠ .lp →
      multiFixationProb N μ bH bL cH cL α ε Z β .hp s <
        multiFixationProb N μ bH bL cH cL α ε Z β s .hp := by
  have hRD := (isStrictMultiplayerRiskDominant_hp_all_nonProposers_iff hN μ bH bL cH cL α ε).mpr hε
  have mk := fun s (hs1 : s ≠ .hp) (hs2 : s ≠ .lp) ↦
    exists_fermiFixationProb_lt_of_isStrictMultiplayerRiskDominant _ _ hN (hRD s hs1 hs2) hβ
  obtain ⟨Z_hc, hN_hc, h_hc⟩ := mk .hc (by decide) (by decide)
  obtain ⟨Z_lc, _, h_lc⟩ := mk .lc (by decide) (by decide)
  obtain ⟨Z_hn, _, h_hn⟩ := mk .hn (by decide) (by decide)
  obtain ⟨Z_ln, _, h_ln⟩ := mk .ln (by decide) (by decide)
  refine ⟨max (max Z_hc Z_lc) (max Z_hn Z_ln), by omega, fun Z hZ s hs1 hs2 ↦ ?_⟩
  rw [multiFixationProb_eq_swapped, multiFixationProb_apply]
  exact match s with
  | .hp => absurd rfl hs1 | .lp => absurd rfl hs2
  | .hn => h_hn Z (by omega) | .ln => h_ln Z (by omega)
  | .hc => h_hc Z (by omega) | .lc => h_lc Z (by omega)
/-- Asymptotic large-`Z` fixation dominance of `lp` against all four non-proposers. -/
theorem exists_largeZ_fixation_dominance_multi_lp {N : ℕ} (hN : 1 ≤ N) (μ : ℕ)
    {bH bL cH cL α ε β : ℝ} (hβ : 0 < β) (hε : ε < multiEpsThresholdMin N μ bH bL cH cL α) :
    ∃ Z₀ : ℕ, N ≤ Z₀ ∧ ∀ Z : ℕ, Z₀ ≤ Z → ∀ s : MultiStrategy, s ≠ .hp → s ≠ .lp →
      multiFixationProb N μ bH bL cH cL α ε Z β .lp s <
        multiFixationProb N μ bH bL cH cL α ε Z β s .lp := by
  obtain ⟨Z₀, hZ₀, h⟩ := exists_largeZ_fixation_dominance_multi_hp hN μ hβ hε
  exact ⟨Z₀, hZ₀, fun Z hZ s hs1 hs2 ↦ by
    rw [multiFixationProb_lp_left, multiFixationProb_lp_right]; exact h Z hZ s hs1 hs2⟩

/-- Exact finite-population fixation-dominance threshold for `hp` against `hc`:
`ρ_{hp → hc} < ρ_{hc → hp}` holds iff `ε * (Z * H_N - 1) < (Z - N) * (A - Π_H(N))`. -/
theorem multiFixationProb_hp_hc_lt_iff {N Z : ℕ} (hN : 1 ≤ N) (hNZ : N ≤ Z) (μ : ℕ)
    {bH bL cH cL α ε β : ℝ} (hβ : 0 < β) :
    multiFixationProb N μ bH bL cH cL α ε Z β .hp .hc <
        multiFixationProb N μ bH bL cH cL α ε Z β .hc .hp ↔
      ε * ((Z : ℝ) * harmonicReal N - 1) < ((Z : ℝ) - (N : ℝ)) *
        (optimalGroupPayoff N μ bH bL cH cL - multiPayoffH N μ bH cH α N) := by
  rw [multiFixationProb_eq_swapped, multiFixationProb_apply,
    fermiFixationProb_lt_iff hβ
      (fun x ↦ multiplayerAvgFocalPayoff N Z x (multiCommitPayoff N μ bH bL cH cL α ε .hp .hc))
      (fun x ↦ multiplayerAvgOppPayoff N Z x
        (fun k ↦ multiCommitPayoff N μ bH bL cH cL α ε .hc .hp (N - k))),
    sum_multiplayerAvgPayoff_sub hN hNZ, sum_diff_hp_hc hN]
  simp only [multiCommitPayoff_hp, multiCommitPayoff_hc, Nat.sub_zero, ↓reduceIte]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hident :
      (Z : ℝ) / (N : ℝ) *
          (optimalGroupPayoff N μ bH bL cH cL - multiPayoffH N μ bH cH α N - ε * harmonicReal N) -
        (optimalGroupPayoff N μ bH bL cH cL - ε / (N : ℝ) - multiPayoffH N μ bH cH α N) =
      (((Z : ℝ) - (N : ℝ)) * (optimalGroupPayoff N μ bH bL cH cL - multiPayoffH N μ bH cH α N) -
        ε * ((Z : ℝ) * harmonicReal N - 1)) / (N : ℝ) := by field_simp [ne_of_gt hNpos]; ring
  rw [hident, div_pos_iff_of_pos_right hNpos, sub_pos]

/-- For every finite `Z ≥ N ≥ 2` and positive surplus `Π_H(N) < A`, the finite-`Z` fixation
threshold for `hp` vs `hc` lies strictly below the large-`Z` limit `multiEpsThresholdHC`. -/
theorem finiteZ_thresholdHC_lt_limit {N Z : ℕ} (hN : 2 ≤ N) (hNZ : N ≤ Z) (μ : ℕ)
    {bH bL cH cL α : ℝ}
    (hgap : multiPayoffH N μ bH cH α N < optimalGroupPayoff N μ bH bL cH cL) :
    ((Z : ℝ) - (N : ℝ)) / ((Z : ℝ) * harmonicReal N - 1) *
        (optimalGroupPayoff N μ bH bL cH cL - multiPayoffH N μ bH cH α N) <
      multiEpsThresholdHC N μ bH bL cH cL α := by
  have hH1 : 1 < harmonicReal N := one_lt_harmonicReal hN
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNZr : (N : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hNZ
  have hden : 0 < (Z : ℝ) * harmonicReal N - 1 := by nlinarith
  have hfrac : ((Z : ℝ) - (N : ℝ)) / ((Z : ℝ) * harmonicReal N - 1) < 1 / harmonicReal N := by
    rw [div_lt_div_iff₀ hden (lt_trans zero_lt_one hH1)]; nlinarith
  rw [multiEpsThresholdHC_apply]
  simpa [one_div, div_eq_mul_inv, mul_comm] using mul_lt_mul_of_pos_right hfrac (sub_pos.mpr hgap)

/-! ### Appendix Benchmark Values and Non-Vacuity Witness -/

/-- Exact optimal group payoff `A = 13 / 5` for the five-player benchmark. -/
theorem optimalGroupPayoff_fig9 : optimalGroupPayoff 5 2 6 2 1 1 = 13 / 5 := by
  rw [optimalGroupPayoff_apply]; norm_num
/-- Exact `hc` cost threshold `144 / 137` for the five-player benchmark. -/
theorem multiEpsThresholdHC_fig9 : multiEpsThresholdHC 5 2 6 2 1 1 (1 / 2) = 144 / 137 := by
  rw [multiEpsThresholdHC_apply, optimalGroupPayoff_fig9, harmonicReal_five,
    multiPayoffH_of_gt _ _ _ (by omega : (2 : ℕ) < 5)]; norm_num
/-- Decimal bracket `1.05 < 144 / 137 < 1.052` for the five-player `hc` threshold. -/
theorem multiEpsThresholdHC_fig9_bounds :
    (105 : ℝ) / 100 < multiEpsThresholdHC 5 2 6 2 1 1 (1 / 2) ∧
      multiEpsThresholdHC 5 2 6 2 1 1 (1 / 2) < 1052 / 1000 := by
  rw [multiEpsThresholdHC_fig9]; constructor <;> norm_num
/-- Exact `lc` cost threshold `180 / 137` for the five-player benchmark. -/
theorem multiEpsThresholdLC_fig9 : multiEpsThresholdLC 5 2 6 2 1 1 (1 / 2) = 180 / 137 := by
  rw [multiEpsThresholdLC_apply, optimalGroupPayoff_fig9, harmonicReal_five,
    multiPayoffL_of_lt _ _ _ (by omega : (0 : ℕ) < 2)]; norm_num
/-- Decimal bracket `1.31 < 180 / 137 < 1.315` for the five-player `lc` threshold. -/
theorem multiEpsThresholdLC_fig9_bounds :
    (131 : ℝ) / 100 < multiEpsThresholdLC 5 2 6 2 1 1 (1 / 2) ∧
      multiEpsThresholdLC 5 2 6 2 1 1 (1 / 2) < 1315 / 1000 := by
  rw [multiEpsThresholdLC_fig9]; constructor <;> norm_num
/-- Exact `hn` cost threshold `12` for the five-player benchmark. -/
theorem multiEpsThresholdHN_fig9 : multiEpsThresholdHN 5 2 6 2 1 1 (1 / 2) = 12 := by
  rw [multiEpsThresholdHN_apply, optimalGroupPayoff_fig9,
    multiPayoffH_of_gt _ _ _ (by omega : (2 : ℕ) < 5)]; norm_num
/-- Exact `ln` cost threshold `235 / 4` (`58.75`) for the five-player benchmark. -/
theorem multiEpsThresholdLN_fig9 : multiEpsThresholdLN 5 2 6 2 1 1 (1 / 2) = 235 / 4 := by
  rw [multiEpsThresholdLN_apply, optimalGroupPayoff_fig9,
    show Finset.Icc 1 (5 - 1) = ({1, 2, 3, 4} : Finset ℕ) by decide,
    show Finset.range 5 = ({0, 1, 2, 3, 4} : Finset ℕ) by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, multiPayoffH_apply, multiPayoffL_apply,
    multiFractionH_apply, multiFractionL_apply]
  norm_num
/-- Combined minimum threshold `144 / 137` for the five-player benchmark. -/
theorem multiEpsThresholdMin_fig9 : multiEpsThresholdMin 5 2 6 2 1 1 (1 / 2) = 144 / 137 := by
  rw [multiEpsThresholdMin_apply, multiEpsThresholdHC_fig9, multiEpsThresholdLC_fig9,
    multiEpsThresholdHN_fig9, multiEpsThresholdLN_fig9]; norm_num

/-- Concrete non-vacuity witness: at `N = 5, μ = 2, bH = 6, bL = 2, cH = 1, cL = 1, α = 1 / 2,
ε = 1`, both `hp` and `lp` strictly multiplayer risk-dominate all four non-proposing strategies. -/
theorem multiplayer_viability_nonvacuous :
    (∀ s : MultiStrategy, s ≠ .hp → s ≠ .lp →
      IsStrictMultiplayerRiskDominant 5 (multiCommitPayoff 5 2 6 2 1 1 (1 / 2) 1 .hp s)
        (fun k ↦ multiCommitPayoff 5 2 6 2 1 1 (1 / 2) 1 s .hp (5 - k))) ∧
    (∀ s : MultiStrategy, s ≠ .hp → s ≠ .lp →
      IsStrictMultiplayerRiskDominant 5 (multiCommitPayoff 5 2 6 2 1 1 (1 / 2) 1 .lp s)
        (fun k ↦ multiCommitPayoff 5 2 6 2 1 1 (1 / 2) 1 s .lp (5 - k))) := by
  have hlt : (1 : ℝ) < multiEpsThresholdMin 5 2 6 2 1 1 (1 / 2) := by
    rw [multiEpsThresholdMin_fig9]; norm_num
  exact ⟨(isStrictMultiplayerRiskDominant_hp_all_nonProposers_iff (by omega) 2 6 2 1 1
            (1 / 2) 1).mpr hlt,
         (isStrictMultiplayerRiskDominant_lp_all_nonProposers_iff (by omega) 2 6 2 1 1
            (1 / 2) 1).mpr hlt⟩

end

end Papers.arxiv_2009_11727

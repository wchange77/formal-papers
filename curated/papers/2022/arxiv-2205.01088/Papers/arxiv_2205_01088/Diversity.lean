module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcelo Antônio Mendes Bastos, Humberto Brandão César de Oliveira, and Cristiano Arbex Valle,
"Ensemble pruning via an integer programming approach with diversity constraints",
arXiv:2205.01088 (v1), https://arxiv.org/abs/2205.01088. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Optimization.BigM.ProductLinearization
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2205_01088.Formulation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pairwise Failure Crediting and Linearized Diversity Constraints

This module formalizes Section 4 and Section 5.2 of Marcelo Antônio Mendes Bastos, Humberto
Brandão César de
Oliveira, and Cristiano Arbex Valle, *"Ensemble pruning via an integer programming approach with
diversity constraints"* (`arXiv:2205.01088v1`), under standard Lean axioms.

## Main declarations

- **Failure patterns and Pairwise Failure Crediting
  ($\mathrm{FP}$, $\mathrm{FC}$, $\mathrm{PFC}$)**:
  - `failureCount`, `failurePatternOfMatrices`, `failureCredit`, `fcMatrix`: failure patterns in
    `{0, 1}^N`, total failure counts, Pairwise Failure Credit
    `FC_{kl} = hammingDist(FP_k, FP_l) / (failures_k + failures_l)` with symmetry, self-vanishing,
    `[0, 1]` bounds, and characterizations of `FC_{kl} = 0` and `FC_{kl} = 1`.
  - `individualPFC`, `individualPFC_fcMatrix_eq_zero_iff`, `averagePFC`, `averageFC`, and
    `averagePFC_eq_averageFC`: individual classifier PFC, ensemble average PFC (`\mu_{PFC}`),
    ensemble average pairwise FC (`\mu_{FC}`), and the identity `\mu_{PFC} = \mu_{FC}`.
- **Pairwise product linearization and diversity constraints**:
  - `pairVar`, `IsPairwiseLinearized`, `isPairwiseLinearized_iff_ineqs`, and
    `isPairwiseLinearized_iff_eq_mul`: Fortet–McCormick linearization `\eqref{mi12}`–`\eqref{mi15}`
    via `Optimization.IsFortetLinearized`, enforcing `y_{kl} = x_k x_l` for binary `x` without
    requiring binarity on `y`.
  - `SatisfiesMinIndividualPFC`, `SatisfiesNonlinearAvgPFC`, `SatisfiesLinearAvgPFC`: minimum
    individual PFC constraint `\eqref{eqpfc1}`, nonlinear average PFC constraint
    `\eqref{eqnonlinear}`, and linearized average PFC constraint `\eqref{eqpfc2}`, together with
    exact equivalence theorems for ensembles of size `S ≥ 2` and degenerate vanishing for `S ≤ 1`.
- **Formulation configurations (`F1`, `F2`, `F3`)**:
  - `pfcMinFull`, `pfcAvgFull`, `IsF1Feasible`, `IsF2Feasible`, `IsF3Feasible`,
    `IsF2RepairedFeasible`, `IsF3RepairedFeasible`, nested feasibility inclusions
    `F3 ⊆ F2 ⊆ F1`, and equivalence of literal and repaired configurations when `threshold < K`.
-/

public section

namespace Papers.arxiv_2205_01088

open Optimization

/-! ### Failure patterns, Failure Credit, and Pairwise Failure Crediting -/

section FailureCreditAndPFC

/-- Total number of classification errors (`false` entries) in a binary failure pattern `fp`. -/
def failureCount {N : ℕ} (fp : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun n ↦ fp n = false).card

lemma failureCount_def {N : ℕ} (fp : Fin N → Bool) :
    failureCount fp = (Finset.univ.filter fun n ↦ fp n = false).card := by
  rw [failureCount]

/-- Failure pattern `FP_k : Fin (N₁ + N₀) → Bool` of classifier `k` induced by positive-class
prediction matrix `B` (`1` = correct) and negative-class prediction matrix `A` (`0` = correct). -/
noncomputable def failurePatternOfMatrices {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (k : Fin K) : Fin (N₁ + N₀) → Bool :=
  Fin.addCases (fun i ↦ decide (B i k = 1)) (fun j ↦ decide (A j k = 0))

lemma failurePatternOfMatrices_def {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ) (k : Fin K) :
    failurePatternOfMatrices B A k =
      Fin.addCases (fun i ↦ decide (B i k = 1)) (fun j ↦ decide (A j k = 0)) := by
  funext p
  rw [failurePatternOfMatrices]

@[simp]
lemma failurePatternOfMatrices_castAdd {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (k : Fin K) (i : Fin N₁) :
    failurePatternOfMatrices B A k (Fin.castAdd N₀ i) = decide (B i k = 1) := by
  simp [failurePatternOfMatrices]

@[simp]
lemma failurePatternOfMatrices_natAdd {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (k : Fin K) (j : Fin N₀) :
    failurePatternOfMatrices B A k (Fin.natAdd N₁ j) = decide (A j k = 0) := by
  simp [failurePatternOfMatrices]

/-- Under `IsBinaryMatrix A`, `failurePatternOfMatrices B A k p` equals `true` iff classifier `k`
matches ground-truth label `datasetTruth N₁ N₀ p` on sample `p`. -/
theorem failurePatternOfMatrices_eq_decide_eq {N₁ N₀ K : ℕ}
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hA : IsBinaryMatrix A) (k : Fin K) (p : Fin (N₁ + N₀)) :
    failurePatternOfMatrices B A k p =
      decide (classifierPredict B A k p = datasetTruth N₁ N₀ p) := by
  cases p using Fin.addCases with
  | left i => simp
  | right j =>
    simp only [failurePatternOfMatrices_natAdd, classifierPredict_natAdd, datasetTruth_natAdd]
    rw [isBinaryMatrix_iff] at hA
    rcases hA j k with hjk | hjk <;> simp [hjk]

/-- Pairwise Failure Credit `FC_{kl}` between failure patterns `fp₁` and `fp₂`:
`hammingDist fp₁ fp₂ / (failureCount fp₁ + failureCount fp₂)`. -/
noncomputable def failureCredit {N : ℕ} (fp₁ fp₂ : Fin N → Bool) : ℝ :=
  (hammingDist fp₁ fp₂ : ℝ) / ((failureCount fp₁ + failureCount fp₂ : ℕ) : ℝ)

lemma failureCredit_def {N : ℕ} (fp₁ fp₂ : Fin N → Bool) :
    failureCredit fp₁ fp₂ =
      (hammingDist fp₁ fp₂ : ℝ) / ((failureCount fp₁ + failureCount fp₂ : ℕ) : ℝ) := by
  rw [failureCredit]

/-- Symmetry of Pairwise Failure Credit: `FC_{kl} = FC_{lk}`. -/
theorem failureCredit_symm {N : ℕ} (fp₁ fp₂ : Fin N → Bool) :
    failureCredit fp₁ fp₂ = failureCredit fp₂ fp₁ := by
  rw [failureCredit_def, failureCredit_def, hammingDist_comm, Nat.add_comm]

/-- Self-credit vanishes: `FC_{kk} = 0`. -/
@[simp]
theorem failureCredit_self {N : ℕ} (fp : Fin N → Bool) :
    failureCredit fp fp = 0 := by
  simp [failureCredit_def]

/-- Nonnegativity of Pairwise Failure Credit: `0 ≤ FC_{kl}`. -/
theorem failureCredit_nonneg {N : ℕ} (fp₁ fp₂ : Fin N → Bool) :
    0 ≤ failureCredit fp₁ fp₂ := by
  rw [failureCredit_def]
  positivity

private lemma hammingDist_add_two_mul_both_false {N : ℕ} (fp₁ fp₂ : Fin N → Bool) :
    hammingDist fp₁ fp₂ +
        2 * (Finset.univ.filter fun n ↦ fp₁ n = false ∧ fp₂ n = false).card =
      failureCount fp₁ + failureCount fp₂ := by
  rw [failureCount_def, failureCount_def]
  set S₁ : Finset (Fin N) := Finset.univ.filter fun n ↦ fp₁ n = false
  set S₂ : Finset (Fin N) := Finset.univ.filter fun n ↦ fp₂ n = false
  set Sd : Finset (Fin N) := Finset.univ.filter fun n ↦ fp₁ n ≠ fp₂ n
  set Sb : Finset (Fin N) := Finset.univ.filter fun n ↦ fp₁ n = false ∧ fp₂ n = false
  have hHam : hammingDist fp₁ fp₂ = Sd.card := rfl
  have hInter : S₁ ∩ S₂ = Sb := by
    ext n
    simp [S₁, S₂, Sb]
  have hUnion : Sd ∪ Sb = S₁ ∪ S₂ := by
    ext n
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Sd, Sb, S₁, S₂]
    cases fp₁ n <;> cases fp₂ n <;> simp
  have hDisj : Disjoint Sd Sb := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sd, Sb] at h1 h2
    cases hA : fp₁ n <;> cases hB : fp₂ n <;> simp_all
  have hCard := Finset.card_union_add_card_inter S₁ S₂
  rw [hInter, ← hUnion, Finset.card_union_of_disjoint hDisj, ← hHam] at hCard
  omega

/-- Hamming distance between two binary failure patterns is bounded above by the sum of their
failure counts. -/
theorem hammingDist_le_failureCount_add {N : ℕ} (fp₁ fp₂ : Fin N → Bool) :
    hammingDist fp₁ fp₂ ≤ failureCount fp₁ + failureCount fp₂ := by
  have hId := hammingDist_add_two_mul_both_false fp₁ fp₂
  omega

/-- Upper bound `FC_{kl} ≤ 1` for any pair of failure patterns. -/
theorem failureCredit_le_one {N : ℕ} (fp₁ fp₂ : Fin N → Bool) :
    failureCredit fp₁ fp₂ ≤ 1 := by
  rw [failureCredit_def]
  by_cases h : failureCount fp₁ + failureCount fp₂ = 0
  · simp [h]
  · have hpos : (0 : ℝ) < ((failureCount fp₁ + failureCount fp₂ : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    rw [div_le_one hpos]
    exact_mod_cast hammingDist_le_failureCount_add fp₁ fp₂

/-- When at least one classifier makes an error (`0 < failureCount fp₁ + failureCount fp₂`),
`FC_{kl} = 0` if and only if the two failure patterns are identical. -/
theorem failureCredit_eq_zero_iff {N : ℕ} {fp₁ fp₂ : Fin N → Bool}
    (hPos : 0 < failureCount fp₁ + failureCount fp₂) :
    failureCredit fp₁ fp₂ = 0 ↔ fp₁ = fp₂ := by
  rw [failureCredit_def]
  have hNe : ((failureCount fp₁ + failureCount fp₂ : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt hPos)
  rw [div_eq_zero_iff, or_iff_left hNe, Nat.cast_eq_zero, hammingDist_eq_zero]

/-- When at least one classifier makes an error (`0 < failureCount fp₁ + failureCount fp₂`),
`FC_{kl} = 1` if and only if the two failure patterns never fail on the same data point. -/
theorem failureCredit_eq_one_iff {N : ℕ} {fp₁ fp₂ : Fin N → Bool}
    (hPos : 0 < failureCount fp₁ + failureCount fp₂) :
    failureCredit fp₁ fp₂ = 1 ↔ ∀ n, ¬ (fp₁ n = false ∧ fp₂ n = false) := by
  rw [failureCredit_def]
  have hNe : ((failureCount fp₁ + failureCount fp₂ : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt hPos)
  rw [div_eq_one_iff_eq hNe, Nat.cast_inj]
  have hId := hammingDist_add_two_mul_both_false fp₁ fp₂
  have hCardZero :
      hammingDist fp₁ fp₂ = failureCount fp₁ + failureCount fp₂ ↔
        (Finset.univ.filter fun n ↦ fp₁ n = false ∧ fp₂ n = false).card = 0 := by
    omega
  rw [hCardZero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- Individual Pairwise Failure Crediting `PFC_k` of classifier `k` with respect to subset `S`:
`(∑ l ∈ S.erase k, fc k l) / (S.card - 1)`. -/
noncomputable def individualPFC {K : ℕ} (fc : Fin K → Fin K → ℝ) (S : Finset (Fin K))
    (k : Fin K) : ℝ :=
  (∑ l ∈ S.erase k, fc k l) / ((S.card - 1 : ℕ) : ℝ)

lemma individualPFC_def {K : ℕ} (fc : Fin K → Fin K → ℝ) (S : Finset (Fin K)) (k : Fin K) :
    individualPFC fc S k = (∑ l ∈ S.erase k, fc k l) / ((S.card - 1 : ℕ) : ℝ) := by
  rw [individualPFC]

/-- Nonnegativity of `individualPFC` when all pairwise credits are nonnegative. -/
theorem individualPFC_nonneg {K : ℕ} {fc : Fin K → Fin K → ℝ}
    (hNonneg : ∀ k l, 0 ≤ fc k l) (S : Finset (Fin K)) (k : Fin K) :
    0 ≤ individualPFC fc S k := by
  rw [individualPFC_def]
  exact div_nonneg (Finset.sum_nonneg fun l _ ↦ hNonneg k l) (Nat.cast_nonneg _)

/-- Upper bound `individualPFC fc S k ≤ 1` when `fc ≤ 1`, `k ∈ S`, and `2 ≤ S.card`. -/
theorem individualPFC_le_one {K : ℕ} {fc : Fin K → Fin K → ℝ}
    (hLe : ∀ k l, fc k l ≤ 1) {S : Finset (Fin K)} {k : Fin K}
    (hk : k ∈ S) (hCard : 2 ≤ S.card) :
    individualPFC fc S k ≤ 1 := by
  rw [individualPFC_def]
  have hPos : (0 : ℝ) < ((S.card - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_one hPos]
  calc
    ∑ l ∈ S.erase k, fc k l ≤ ∑ _l ∈ S.erase k, (1 : ℝ) :=
      Finset.sum_le_sum fun l _ ↦ hLe k l
    _ = ((S.erase k).card : ℝ) := by simp
    _ = ((S.card - 1 : ℕ) : ℝ) := by rw [Finset.card_erase_of_mem hk]

/-- Characterization of vanishing `individualPFC`: for `0 ≤ fc`, `k ∈ S`, and `2 ≤ S.card`,
`individualPFC fc S k = 0` if and only if `fc k l = 0` for all `l ∈ S.erase k`. -/
theorem individualPFC_eq_zero_iff {K : ℕ} {fc : Fin K → Fin K → ℝ}
    (hNonneg : ∀ k l, 0 ≤ fc k l) {S : Finset (Fin K)} {k : Fin K}
    (hk : k ∈ S) (hCard : 2 ≤ S.card) :
    individualPFC fc S k = 0 ↔ ∀ l ∈ S.erase k, fc k l = 0 := by
  rw [individualPFC_def]
  have hEraseCard : (S.erase k).card = S.card - 1 := Finset.card_erase_of_mem hk
  have hPos : (0 : ℝ) < ((S.card - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_eq_zero_iff, or_iff_left (ne_of_gt hPos),
    Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ hNonneg k l]

/-- Characterization of unit `individualPFC`: for `fc ≤ 1`, `k ∈ S`, and `2 ≤ S.card`,
`individualPFC fc S k = 1` if and only if `fc k l = 1` for all `l ∈ S.erase k`. -/
theorem individualPFC_eq_one_iff {K : ℕ} {fc : Fin K → Fin K → ℝ}
    (hLe : ∀ k l, fc k l ≤ 1) {S : Finset (Fin K)} {k : Fin K}
    (hk : k ∈ S) (hCard : 2 ≤ S.card) :
    individualPFC fc S k = 1 ↔ ∀ l ∈ S.erase k, fc k l = 1 := by
  rw [individualPFC_def]
  have hEraseCard : (S.erase k).card = S.card - 1 := Finset.card_erase_of_mem hk
  have hPos : (0 : ℝ) < ((S.card - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_eq_one_iff_eq (ne_of_gt hPos)]
  have hSumOne : (∑ _l ∈ S.erase k, (1 : ℝ)) = ((S.card - 1 : ℕ) : ℝ) := by
    simp [hEraseCard]
  have hDiff : (∑ l ∈ S.erase k, (1 - fc k l)) =
      ((S.card - 1 : ℕ) : ℝ) - ∑ l ∈ S.erase k, fc k l := by
    rw [Finset.sum_sub_distrib, hSumOne]
  have hZeroIff :
      (∑ l ∈ S.erase k, fc k l) = ((S.card - 1 : ℕ) : ℝ) ↔
        (∑ l ∈ S.erase k, (1 - fc k l)) = 0 := by
    rw [hDiff, sub_eq_zero, eq_comm]
  rw [hZeroIff, Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sub_nonneg.mpr (hLe k l)]
  refine forall₂_congr fun l _ ↦ ?_
  rw [sub_eq_zero, eq_comm]

/-- Ensemble average PFC `\mu_{PFC}` over selected classifier subset `S`. -/
noncomputable def averagePFC {K : ℕ} (fc : Fin K → Fin K → ℝ) (S : Finset (Fin K)) : ℝ :=
  (∑ k ∈ S, individualPFC fc S k) / (S.card : ℝ)

lemma averagePFC_def {K : ℕ} (fc : Fin K → Fin K → ℝ) (S : Finset (Fin K)) :
    averagePFC fc S = (∑ k ∈ S, individualPFC fc S k) / (S.card : ℝ) := by
  rw [averagePFC]

/-- Ensemble average pairwise FC `\mu_{FC}` over unordered pairs `{k, l} ⊆ S` (`k < l`). -/
noncomputable def averageFC {K : ℕ} (fc : Fin K → Fin K → ℝ) (S : Finset (Fin K)) : ℝ :=
  (∑ k ∈ S, ∑ l ∈ S.filter (fun l ↦ k < l), fc k l) / ((Nat.choose S.card 2 : ℕ) : ℝ)

lemma averageFC_def {K : ℕ} (fc : Fin K → Fin K → ℝ) (S : Finset (Fin K)) :
    averageFC fc S =
      (∑ k ∈ S, ∑ l ∈ S.filter (fun l ↦ k < l), fc k l) /
        ((Nat.choose S.card 2 : ℕ) : ℝ) := by
  rw [averageFC]

/-- Ordered off-diagonal double-sum identity for symmetric pairwise quantities:
`∑ k ∈ S, ∑ l ∈ S.erase k, fc k l = 2 * ∑ k ∈ S, ∑ l ∈ S.filter (· > k), fc k l`. -/
theorem sum_erase_eq_two_mul_sum_lt {K : ℕ} {fc : Fin K → Fin K → ℝ}
    (hSymm : ∀ k l, fc k l = fc l k) (S : Finset (Fin K)) :
    (∑ k ∈ S, ∑ l ∈ S.erase k, fc k l) =
      2 * ∑ k ∈ S, ∑ l ∈ S.filter (fun l ↦ k < l), fc k l := by
  have hSplit : ∀ k : Fin K,
      (∑ l ∈ S.erase k, fc k l) =
        (∑ l ∈ S.filter (fun l ↦ k < l), fc k l) +
          (∑ l ∈ S.filter (fun l ↦ l < k), fc k l) := by
    intro k
    have hDisj : Disjoint (S.filter fun l ↦ k < l) (S.filter fun l ↦ l < k) :=
      Finset.disjoint_filter.mpr fun l _ h1 h2 ↦ lt_asymm h1 h2
    have hEq : S.erase k = (S.filter fun l ↦ k < l) ∪ (S.filter fun l ↦ l < k) := by
      ext l
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
      rcases lt_trichotomy l k with h | rfl | h
      · exact ⟨fun ⟨_, hl⟩ ↦ Or.inr ⟨hl, h⟩, fun hOr ↦ ⟨ne_of_lt h, hOr.elim And.left And.left⟩⟩
      · simp
      · exact ⟨fun ⟨_, hl⟩ ↦ Or.inl ⟨hl, h⟩, fun hOr ↦ ⟨ne_of_gt h, hOr.elim And.left And.left⟩⟩
    rw [hEq, Finset.sum_union hDisj]
  simp_rw [hSplit, Finset.sum_add_distrib]
  have hSwap : (∑ k ∈ S, ∑ l ∈ S.filter (fun l ↦ l < k), fc k l) =
      ∑ k ∈ S, ∑ l ∈ S.filter (fun l ↦ k < l), fc k l := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hSymm k l]
  rw [hSwap, two_mul]

private lemma two_mul_choose_two_real (n : ℕ) :
    (2 : ℝ) * ((Nat.choose n 2 : ℕ) : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
  have h : 2 * Nat.choose n 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  exact_mod_cast h

private lemma choose_two_pos_real {n : ℕ} (hn : 2 ≤ n) :
    (0 : ℝ) < ((Nat.choose n 2 : ℕ) : ℝ) := by
  have h := two_mul_choose_two_real n
  have h1 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  linarith [mul_pos h1 h2]

/-- Average PFC identity (`\mu_{PFC} = \mu_{FC}`): for any symmetric pairwise credit function `fc`
and any subset `S` of size `2 ≤ S.card`, `averagePFC fc S = averageFC fc S`. -/
theorem averagePFC_eq_averageFC {K : ℕ} {fc : Fin K → Fin K → ℝ}
    (hSymm : ∀ k l, fc k l = fc l k) {S : Finset (Fin K)} (hCard : 2 ≤ S.card) :
    averagePFC fc S = averageFC fc S := by
  rw [averagePFC_def, averageFC_def]
  simp_rw [individualPFC_def, div_eq_mul_inv]
  rw [← Finset.sum_mul, sum_erase_eq_two_mul_sum_lt hSymm S]
  have hChooseR := two_mul_choose_two_real S.card
  have hS0 : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS1 : ((S.card - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC0 : ((Nat.choose S.card 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt (choose_two_pos_real hCard)
  set num : ℝ := ∑ k ∈ S, ∑ l ∈ S.filter (fun l ↦ k < l), fc k l
  field_simp [hS0, hS1, hC0]
  calc
    2 * num * ((Nat.choose S.card 2 : ℕ) : ℝ)
      = num * (2 * ((Nat.choose S.card 2 : ℕ) : ℝ)) := by ring
    _ = num * ((S.card : ℝ) * ((S.card - 1 : ℕ) : ℝ)) := by rw [hChooseR]
    _ = num * ((S.card - 1 : ℕ) : ℝ) * (S.card : ℝ) := by ring

/-- Pairwise failure credit matrix `FC_{kl}` induced by prediction matrices `B` and `A`. -/
noncomputable def fcMatrix {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (k l : Fin K) : ℝ :=
  failureCredit (failurePatternOfMatrices B A k) (failurePatternOfMatrices B A l)

lemma fcMatrix_def {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ) (k l : Fin K) :
    fcMatrix B A k l =
      failureCredit (failurePatternOfMatrices B A k) (failurePatternOfMatrices B A l) := by
  rw [fcMatrix]

/-- Symmetry of the failure-credit matrix: `fcMatrix B A k l = fcMatrix B A l k`. -/
theorem fcMatrix_symm {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ) (k l : Fin K) :
    fcMatrix B A k l = fcMatrix B A l k := by
  rw [fcMatrix_def, fcMatrix_def, failureCredit_symm]

/-- Nonnegativity of the failure-credit matrix: `0 ≤ fcMatrix B A k l`. -/
theorem fcMatrix_nonneg {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ) (k l : Fin K) :
    0 ≤ fcMatrix B A k l := by
  rw [fcMatrix_def]
  exact failureCredit_nonneg _ _

private lemma eq_const_true_of_failureCount_eq_zero {N : ℕ} {fp : Fin N → Bool}
    (h : failureCount fp = 0) : fp = fun _ ↦ true := by
  rw [failureCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  ext n
  have hn := h (Finset.mem_univ n)
  cases hfn : fp n with
  | false => exact absurd hfn hn
  | true => rfl

private lemma failureCredit_eq_zero_iff_eq {N : ℕ} {fp₁ fp₂ : Fin N → Bool} :
    failureCredit fp₁ fp₂ = 0 ↔ fp₁ = fp₂ := by
  by_cases hPos : 0 < failureCount fp₁ + failureCount fp₂
  · exact failureCredit_eq_zero_iff hPos
  · have hZero : failureCount fp₁ + failureCount fp₂ = 0 := by omega
    have h1 : failureCount fp₁ = 0 := by omega
    have h2 : failureCount fp₂ = 0 := by omega
    have hEq1 := eq_const_true_of_failureCount_eq_zero h1
    have hEq2 := eq_const_true_of_failureCount_eq_zero h2
    rw [failureCredit_def, hZero, hEq1, hEq2]
    simp

/-- Vanishing of `individualPFC (fcMatrix B A) S k` characterizes total redundancy of classifier
`k` in `S`: every `l ∈ S` has the identical failure pattern as `k`. -/
theorem individualPFC_fcMatrix_eq_zero_iff {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    {S : Finset (Fin K)} {k : Fin K} (hk : k ∈ S) (hCard : 2 ≤ S.card) :
    individualPFC (fcMatrix B A) S k = 0 ↔
      ∀ l ∈ S, failurePatternOfMatrices B A l = failurePatternOfMatrices B A k := by
  rw [individualPFC_eq_zero_iff (fcMatrix_nonneg B A) hk hCard]
  constructor
  · intro h l hl
    by_cases hlk : l = k
    · rw [hlk]
    · have hfc : fcMatrix B A k l = 0 := h l (Finset.mem_erase.mpr ⟨hlk, hl⟩)
      rw [fcMatrix_def, failureCredit_eq_zero_iff_eq] at hfc
      exact hfc.symm
  · intro h l hl
    rw [fcMatrix_def, h l (Finset.mem_erase.mp hl).2, failureCredit_self]

private lemma failureCredit_eq_one_iff_pos_and_not_both_false {N : ℕ} {fp₁ fp₂ : Fin N → Bool} :
    failureCredit fp₁ fp₂ = 1 ↔
      0 < failureCount fp₁ + failureCount fp₂ ∧
        ∀ n, ¬ (fp₁ n = false ∧ fp₂ n = false) := by
  constructor
  · intro h
    have hPos : 0 < failureCount fp₁ + failureCount fp₂ := by
      by_contra hZero
      have hZ : failureCount fp₁ + failureCount fp₂ = 0 := by omega
      rw [failureCredit_def, hZ] at h
      simp at h
    exact ⟨hPos, (failureCredit_eq_one_iff hPos).mp h⟩
  · rintro ⟨hPos, hNot⟩
    exact (failureCredit_eq_one_iff hPos).mpr hNot

/-- Attainment of `individualPFC (fcMatrix B A) S k = 1` characterizes complete
error-complementarity of classifier `k` with every other classifier `l ∈ S.erase k`. -/
theorem individualPFC_fcMatrix_eq_one_iff {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    {S : Finset (Fin K)} {k : Fin K} (hk : k ∈ S) (hCard : 2 ≤ S.card) :
    individualPFC (fcMatrix B A) S k = 1 ↔
      ∀ l ∈ S.erase k,
        0 < failureCount (failurePatternOfMatrices B A k) +
          failureCount (failurePatternOfMatrices B A l) ∧
        ∀ n, ¬ (failurePatternOfMatrices B A k n = false ∧
          failurePatternOfMatrices B A l n = false) := by
  have hLe : ∀ a b, fcMatrix B A a b ≤ 1 := fun a b ↦ by
    rw [fcMatrix_def]
    exact failureCredit_le_one _ _
  rw [individualPFC_eq_one_iff hLe hk hCard]
  refine forall₂_congr fun l _ ↦ ?_
  rw [fcMatrix_def, failureCredit_eq_one_iff_pos_and_not_both_false]

end FailureCreditAndPFC

/-! ### Pairwise product linearization (`\eqref{mi12}`–`\eqref{mi15}`) -/

section PairwiseLinearization

/-- Symmetric pairwise variable lookup identifying `y_{kl}` and `y_{lk}` for `k ≠ l`. -/
def pairVar {K : ℕ} (y : Fin K → Fin K → ℝ) (k l : Fin K) : ℝ :=
  if k < l then y k l else y l k

lemma pairVar_def {K : ℕ} (y : Fin K → Fin K → ℝ) (k l : Fin K) :
    pairVar y k l = if k < l then y k l else y l k := by
  rw [pairVar]

/-- Symmetry of `pairVar`: `pairVar y k l = pairVar y l k`. -/
theorem pairVar_symm {K : ℕ} (y : Fin K → Fin K → ℝ) (k l : Fin K) :
    pairVar y k l = pairVar y l k := by
  rw [pairVar_def, pairVar_def]
  rcases lt_trichotomy k l with h | rfl | h
  · simp [h, lt_asymm h]
  · simp
  · simp [h, lt_asymm h]

@[simp]
lemma pairVar_of_lt {K : ℕ} (y : Fin K → Fin K → ℝ) {k l : Fin K} (h : k < l) :
    pairVar y k l = y k l := by
  rw [pairVar_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

/-- When `y` is symmetric (`∀ k l, y k l = y l k`), `pairVar y` coincides with `y` everywhere. -/
theorem pairVar_eq_of_symm {K : ℕ} {y : Fin K → Fin K → ℝ}
    (hSymm : ∀ k l, y k l = y l k) (k l : Fin K) :
    pairVar y k l = y k l := by
  rw [pairVar_def]
  split_ifs
  · rfl
  · exact hSymm l k

/-- Pairwise product linearization constraints `\eqref{mi12}`–`\eqref{mi15}` on `y_{kl}` for
`k < l`, expressed via `Optimization.IsFortetLinearized`. -/
def IsPairwiseLinearized {K : ℕ} (x : Fin K → ℝ) (y : Fin K → Fin K → ℝ) : Prop :=
  ∀ k l : Fin K, k < l → IsFortetLinearized (x k) (x l) (y k l)

lemma isPairwiseLinearized_def {K : ℕ} (x : Fin K → ℝ) (y : Fin K → Fin K → ℝ) :
    IsPairwiseLinearized x y =
      (∀ k l : Fin K, k < l → IsFortetLinearized (x k) (x l) (y k l)) := by
  rw [IsPairwiseLinearized]

/-- Equivalence of `IsPairwiseLinearized x y` with the four Fortet–McCormick inequalities
`\eqref{mi12}`–`\eqref{mi15}`. -/
theorem isPairwiseLinearized_iff_ineqs {K : ℕ} (x : Fin K → ℝ) (y : Fin K → Fin K → ℝ) :
    IsPairwiseLinearized x y ↔
      (∀ k l : Fin K, k < l → x k + x l - 1 ≤ y k l) ∧
        (∀ k l : Fin K, k < l → y k l ≤ x k) ∧
        (∀ k l : Fin K, k < l → y k l ≤ x l) ∧
        (∀ k l : Fin K, k < l → 0 ≤ y k l) := by
  rw [isPairwiseLinearized_def]
  simp only [isFortetLinearized_iff]
  exact ⟨fun h ↦ ⟨fun k l hlt ↦ (h k l hlt).2.1, fun k l hlt ↦ (h k l hlt).2.2.1,
      fun k l hlt ↦ (h k l hlt).2.2.2, fun k l hlt ↦ (h k l hlt).1⟩,
    fun ⟨h1, h2, h3, h4⟩ k l hlt ↦ ⟨h4 k l hlt, h1 k l hlt, h2 k l hlt, h3 k l hlt⟩⟩

/-- Exact equivalence for `\eqref{mi12}`–`\eqref{mi15}`: for any binary vector `x` and real
matrix `y` (not assumed binary), `IsPairwiseLinearized x y` holds if and only if
`y k l = x k * x l` for all `k < l`. -/
theorem isPairwiseLinearized_iff_eq_mul {K : ℕ} {x : Fin K → ℝ}
    (hx : ∀ k, IsBinary (x k)) (y : Fin K → Fin K → ℝ) :
    IsPairwiseLinearized x y ↔ ∀ k l : Fin K, k < l → y k l = x k * x l := by
  rw [isPairwiseLinearized_def]
  exact forall₂_congr fun k l ↦ imp_congr_right fun _ ↦
    isFortetLinearized_iff_eq_mul (hx k) (hx l)

/-- For binary `x` and `IsPairwiseLinearized x y`, `pairVar y k l = x k * x l` for all `k ≠ l`. -/
theorem pairVar_eq_mul {K : ℕ} {x : Fin K → ℝ} {y : Fin K → Fin K → ℝ}
    (hx : ∀ k, IsBinary (x k)) (hy : IsPairwiseLinearized x y)
    {k l : Fin K} (hne : k ≠ l) :
    pairVar y k l = x k * x l := by
  have hmul := (isPairwiseLinearized_iff_eq_mul hx y).mp hy
  rcases lt_trichotomy k l with h | rfl | h
  · rw [pairVar_of_lt y h, hmul k l h]
  · exact absurd rfl hne
  · rw [pairVar_symm, pairVar_of_lt y h, hmul l k h, mul_comm]

/-- Automatic integrality: `\eqref{mi12}`–`\eqref{mi15}` forces `y k l ∈ {0, 1}` whenever `x`
is binary. -/
theorem isBinary_of_isPairwiseLinearized {K : ℕ} {x : Fin K → ℝ} {y : Fin K → Fin K → ℝ}
    (hx : ∀ k, IsBinary (x k)) (hy : IsPairwiseLinearized x y)
    {k l : Fin K} (hlt : k < l) :
    IsBinary (y k l) :=
  ((isPairwiseLinearized_def x y).mp hy k l hlt).isBinary_of_isBinary (hx k) (hx l)

private lemma sum_lt_mul_binary {K : ℕ} (g : Fin K → Fin K → ℝ) {x : Fin K → ℝ}
    (hx : ∀ m, IsBinary (x m)) :
    (∑ k : Fin K, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l), g k l * (x k * x l)) =
      ∑ k ∈ selectedSet x, ∑ l ∈ (selectedSet x).filter (fun l ↦ k < l), g k l := by
  have hSel : ∀ f : Fin K → ℝ,
      (∑ k ∈ selectedSet x, f k) = ∑ k : Fin K, if x k = 1 then f k else 0 := by
    intro f
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp
  simp_rw [Finset.sum_filter, hSel]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hkx : x k = 1
  · simp only [hkx, ↓reduceIte, one_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rcases hx l with hlx | hlx <;> simp [hlx]
  · have hkx0 : x k = 0 := (hx k).eq_zero_of_ne_one hkx
    simp [hkx0]

/-- Pairwise variable sum identity: for binary `x` and `IsPairwiseLinearized x y`, the sum of
`y_{kl}` over all `k < l` equals `Nat.choose (selectedSet x).card 2`. -/
theorem sum_pairVar_lt_eq_choose {K : ℕ} {x : Fin K → ℝ} {y : Fin K → Fin K → ℝ}
    (hx : ∀ k, IsBinary (x k)) (hy : IsPairwiseLinearized x y) :
    (∑ k : Fin K, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l), y k l) =
      ((Nat.choose (selectedSet x).card 2 : ℕ) : ℝ) := by
  have hmul := (isPairwiseLinearized_iff_eq_mul hx y).mp hy
  have hCongr :
      (∑ k : Fin K, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l), y k l) =
        ∑ k : Fin K, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l), (1 : ℝ) * (x k * x l) := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l hl ↦ ?_
    rw [hmul k l (Finset.mem_filter.mp hl).2, one_mul]
  rw [hCongr, sum_lt_mul_binary (fun _ _ ↦ 1) hx]
  have hDouble := sum_erase_eq_two_mul_sum_lt (K := K) (fc := fun _ _ ↦ (1 : ℝ))
    (fun _ _ ↦ rfl) (selectedSet x)
  have hLeft : (∑ k ∈ selectedSet x, ∑ _l ∈ (selectedSet x).erase k, (1 : ℝ)) =
      ((selectedSet x).card : ℝ) * (((selectedSet x).card - 1 : ℕ) : ℝ) := by
    have hIn : ∀ k ∈ selectedSet x,
        (∑ _l ∈ (selectedSet x).erase k, (1 : ℝ)) = (((selectedSet x).card - 1 : ℕ) : ℝ) := by
      intro k hk
      simp [Finset.card_erase_of_mem hk]
    rw [Finset.sum_congr rfl hIn]
    simp
  have hChooseR := two_mul_choose_two_real (selectedSet x).card
  linarith

/-- For binary `x` and `IsPairwiseLinearized x y`, the number of pairs `k < l` with `y k l = 1`
equals `Nat.choose (selectedSet x).card 2`. -/
theorem card_filter_lt_pairVar_eq_one {K : ℕ} {x : Fin K → ℝ} {y : Fin K → Fin K → ℝ}
    (hx : ∀ k, IsBinary (x k)) (hy : IsPairwiseLinearized x y) :
    (∑ k : Fin K, (Finset.univ.filter fun l ↦ k < l ∧ y k l = 1).card) =
      Nat.choose (selectedSet x).card 2 := by
  classical
  have hReal :
      ((∑ k : Fin K, (Finset.univ.filter fun l ↦ k < l ∧ y k l = 1).card : ℕ) : ℝ) =
        ((Nat.choose (selectedSet x).card 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sum, ← sum_pairVar_lt_eq_choose hx hy]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hEq : (Finset.univ.filter fun l ↦ k < l ∧ y k l = 1) =
        (Finset.univ.filter fun l ↦ k < l).filter (fun l ↦ y k l = 1) := by
      ext l
      simp [Finset.mem_filter]
    rw [hEq, ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun l ↦ k < l)
      (fun l ↦ y k l = 1)]
    have h1 :
        (∑ l ∈ (Finset.univ.filter fun l ↦ k < l).filter (fun l ↦ y k l = 1), y k l) =
          (((Finset.univ.filter fun l ↦ k < l).filter (fun l ↦ y k l = 1)).card : ℝ) := by
      rw [Finset.sum_congr rfl fun l hl ↦ (Finset.mem_filter.mp hl).2]
      simp
    have h0 :
        (∑ l ∈ (Finset.univ.filter fun l ↦ k < l).filter (fun l ↦ ¬ y k l = 1), y k l) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hl' := Finset.mem_filter.mp hl
      have hlt : k < l := (Finset.mem_filter.mp hl'.1).2
      exact (isBinary_of_isPairwiseLinearized hx hy hlt).eq_zero_of_ne_one hl'.2
    rw [h1, h0, add_zero]
  exact Nat.cast_injective hReal

end PairwiseLinearization

/-! ### Linear and nonlinear PFC diversity constraints (`\eqref{eqpfc1}`–`\eqref{eqpfc2}`) -/

section DiversityConstraints

/-- Linear minimum individual PFC constraint `\eqref{eqpfc1}`:
`∑ l ≠ k, fc k l * y_{kl} ≥ τ * (selectedCount x - 1) - K * τ * (1 - x k)` for all `k`. -/
def SatisfiesMinIndividualPFC {K : ℕ} (fc : Fin K → Fin K → ℝ) (τ : ℝ)
    (x : Fin K → ℝ) (y : Fin K → Fin K → ℝ) : Prop :=
  ∀ k : Fin K,
    ∑ l ∈ Finset.univ.erase k, fc k l * pairVar y k l ≥
      τ * (selectedCount x - 1) - (K : ℝ) * τ * (1 - x k)

lemma satisfiesMinIndividualPFC_def {K : ℕ} (fc : Fin K → Fin K → ℝ) (τ : ℝ)
    (x : Fin K → ℝ) (y : Fin K → Fin K → ℝ) :
    SatisfiesMinIndividualPFC fc τ x y =
      (∀ k : Fin K,
        ∑ l ∈ Finset.univ.erase k, fc k l * pairVar y k l ≥
          τ * (selectedCount x - 1) - (K : ℝ) * τ * (1 - x k)) := by
  rw [SatisfiesMinIndividualPFC]

/-- Nonlinear ensemble average PFC constraint `\eqref{eqnonlinear}`:
`(1 / S) * ((∑ k, ∑ l ≠ k, fc k l * y_{kl}) / (S - 1)) ≥ γ` where `S = selectedCount x`. -/
def SatisfiesNonlinearAvgPFC {K : ℕ} (fc : Fin K → Fin K → ℝ) (γ : ℝ)
    (x : Fin K → ℝ) (y : Fin K → Fin K → ℝ) : Prop :=
  (1 / selectedCount x) *
    ((∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, fc k l * pairVar y k l) /
      (selectedCount x - 1)) ≥ γ

lemma satisfiesNonlinearAvgPFC_def {K : ℕ} (fc : Fin K → Fin K → ℝ) (γ : ℝ)
    (x : Fin K → ℝ) (y : Fin K → Fin K → ℝ) :
    SatisfiesNonlinearAvgPFC fc γ x y =
      ((1 / selectedCount x) *
        ((∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, fc k l * pairVar y k l) /
          (selectedCount x - 1)) ≥ γ) := by
  rw [SatisfiesNonlinearAvgPFC]

/-- Linearized ensemble average PFC constraint `\eqref{eqpfc2}`:
`∑ k, ∑ l > k, fc k l * y_{kl} ≥ γ * ∑ k, ∑ l > k, y_{kl}`. -/
def SatisfiesLinearAvgPFC {K : ℕ} (fc : Fin K → Fin K → ℝ) (γ : ℝ)
    (y : Fin K → Fin K → ℝ) : Prop :=
  ∑ k : Fin K, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l), fc k l * y k l ≥
    γ * ∑ k : Fin K, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l), y k l

lemma satisfiesLinearAvgPFC_def {K : ℕ} (fc : Fin K → Fin K → ℝ) (γ : ℝ)
    (y : Fin K → Fin K → ℝ) :
    SatisfiesLinearAvgPFC fc γ y =
      (∑ k : Fin K, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l), fc k l * y k l ≥
        γ * ∑ k : Fin K, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l), y k l) := by
  rw [SatisfiesLinearAvgPFC]

private lemma sum_erase_mul_binary {K : ℕ} (g : Fin K → Fin K → ℝ) {x : Fin K → ℝ}
    (hx : ∀ m, IsBinary (x m)) (k : Fin K) :
    (∑ l ∈ Finset.univ.erase k, g k l * (x k * x l)) =
      if k ∈ selectedSet x then ∑ l ∈ (selectedSet x).erase k, g k l else 0 := by
  by_cases hk : k ∈ selectedSet x
  · have hkx : x k = 1 := (mem_selectedSet_iff x k).mp hk
    simp only [hk, ↓reduceIte, hkx, one_mul]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase k) (fun l ↦ l ∈ selectedSet x)]
    have hZero :
        (∑ l ∈ (Finset.univ.erase k).filter (fun l ↦ l ∉ selectedSet x), g k l * x l) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hl0 : x l = 0 :=
        (hx l).eq_zero_of_ne_one ((mem_selectedSet_iff x l).not.mp (Finset.mem_filter.mp hl).2)
      rw [hl0, mul_zero]
    have hEq : (Finset.univ.erase k).filter (fun l ↦ l ∈ selectedSet x) =
      (selectedSet x).erase k := by
      ext l
      simp [Finset.mem_erase, and_comm]
    rw [hZero, add_zero, hEq]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [(mem_selectedSet_iff x l).mp (Finset.mem_erase.mp hl).2, mul_one]
  · have hkx0 : x k = 0 := (hx k).eq_zero_of_ne_one ((mem_selectedSet_iff x k).not.mp hk)
    simp [hk, hkx0]

private lemma sum_erase_pairVar_eq {K : ℕ} (fc : Fin K → Fin K → ℝ)
    {x : Fin K → ℝ} {y : Fin K → Fin K → ℝ}
    (hx : ∀ m, IsBinary (x m)) (hy : IsPairwiseLinearized x y) (k : Fin K) :
    (∑ l ∈ Finset.univ.erase k, fc k l * pairVar y k l) =
      if k ∈ selectedSet x then ∑ l ∈ (selectedSet x).erase k, fc k l else 0 := by
  have hCongr :
      (∑ l ∈ Finset.univ.erase k, fc k l * pairVar y k l) =
        ∑ l ∈ Finset.univ.erase k, fc k l * (x k * x l) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [pairVar_eq_mul hx hy (Finset.mem_erase.mp hl).1.symm]
  exact hCongr.trans (sum_erase_mul_binary fc hx k)

private lemma sum_lt_fc_mul_y_eq {K : ℕ} (fc : Fin K → Fin K → ℝ)
    {x : Fin K → ℝ} {y : Fin K → Fin K → ℝ}
    (hx : ∀ m, IsBinary (x m)) (hy : IsPairwiseLinearized x y) :
    (∑ k : Fin K, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l), fc k l * y k l) =
      ∑ k ∈ selectedSet x, ∑ l ∈ (selectedSet x).filter (fun l ↦ k < l), fc k l := by
  have hmul := (isPairwiseLinearized_iff_eq_mul hx y).mp hy
  have hCongr :
      (∑ k : Fin K, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l), fc k l * y k l) =
        ∑ k : Fin K, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l), fc k l * (x k * x l) := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l hl ↦ ?_
    rw [hmul k l (Finset.mem_filter.mp hl).2]
  exact hCongr.trans (sum_lt_mul_binary fc hx)

private lemma double_sum_erase_pairVar_eq {K : ℕ} (fc : Fin K → Fin K → ℝ)
    (hSymm : ∀ k l, fc k l = fc l k) {x : Fin K → ℝ} {y : Fin K → Fin K → ℝ}
    (hx : ∀ m, IsBinary (x m)) (hy : IsPairwiseLinearized x y) :
    (∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, fc k l * pairVar y k l) =
      2 * ∑ k : Fin K, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l), fc k l * y k l := by
  simp_rw [sum_erase_pairVar_eq fc hx hy, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  rw [sum_erase_eq_two_mul_sum_lt hSymm (selectedSet x), sum_lt_fc_mul_y_eq fc hx hy]

/-- For binary `x` and `IsPairwiseLinearized x y`, dividing the linearized individual PFC sum by
`selectedCount x - 1` yields `individualPFC fc (selectedSet x) k` for selected `k` and `0`
otherwise. -/
theorem linearizedPFC_eq_ite_individualPFC {K : ℕ} (fc : Fin K → Fin K → ℝ)
    {x : Fin K → ℝ} {y : Fin K → Fin K → ℝ}
    (hx : ∀ m, IsBinary (x m)) (hy : IsPairwiseLinearized x y) (k : Fin K) :
    (∑ l ∈ Finset.univ.erase k, fc k l * pairVar y k l) / (selectedCount x - 1) =
      if k ∈ selectedSet x then individualPFC fc (selectedSet x) k else 0 := by
  rw [sum_erase_pairVar_eq fc hx hy k]
  by_cases hk : k ∈ selectedSet x
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hk hn, ite_eq_left_iff.mpr fun hn ↦ absurd hk hn,
      selectedCount_eq_card hx, individualPFC_def,
      Nat.cast_sub (Finset.one_le_card.mpr ⟨k, hk⟩), Nat.cast_one]
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hk, ite_eq_right_iff.mpr fun hp ↦ absurd hp hk,
      zero_div]

/-- Exact equivalence for `\eqref{eqpfc1}`: when `x` is binary, `y` satisfies
`\eqref{mi12}`–`\eqref{mi15}`, `0 ≤ τ`, and `2 ≤ (selectedSet x).card`, constraint
`\eqref{eqpfc1}` holds for all `k` if and only if `individualPFC fc (selectedSet x) k ≥ τ` for
every selected classifier `k ∈ selectedSet x`. -/
theorem satisfiesMinIndividualPFC_iff {K : ℕ} (fc : Fin K → Fin K → ℝ) {τ : ℝ}
    {x : Fin K → ℝ} {y : Fin K → Fin K → ℝ}
    (hx : ∀ m, IsBinary (x m)) (hy : IsPairwiseLinearized x y)
    (hτ : 0 ≤ τ) (hCard : 2 ≤ (selectedSet x).card) :
    SatisfiesMinIndividualPFC fc τ x y ↔
      ∀ k ∈ selectedSet x, individualPFC fc (selectedSet x) k ≥ τ := by
  rw [satisfiesMinIndividualPFC_def]
  have hS : selectedCount x = ((selectedSet x).card : ℝ) := selectedCount_eq_card hx
  have hS1Pos : (0 : ℝ) < (((selectedSet x).card - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS1Cast : (((selectedSet x).card : ℝ) - 1) = (((selectedSet x).card - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  constructor
  · intro h k hk
    have hk' := h k
    have hkx : x k = 1 := (mem_selectedSet_iff x k).mp hk
    rw [sum_erase_pairVar_eq fc hx hy k, ite_eq_left_iff.mpr fun hn ↦ absurd hk hn, hkx,
      sub_self, mul_zero, sub_zero, hS, hS1Cast, ge_iff_le, ← le_div_iff₀ hS1Pos,
      ← individualPFC_def] at hk'
    exact hk'
  · intro h k
    rw [sum_erase_pairVar_eq fc hx hy k]
    by_cases hk : k ∈ selectedSet x
    · have hkx : x k = 1 := (mem_selectedSet_iff x k).mp hk
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hk hn, hkx, sub_self, mul_zero, sub_zero, hS,
        hS1Cast, ge_iff_le, ← le_div_iff₀ hS1Pos, ← individualPFC_def]
      exact h k hk
    · have hkx : x k = 0 := (hx k).eq_zero_of_ne_one ((mem_selectedSet_iff x k).not.mp hk)
      rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hk, hkx, sub_zero, mul_one, hS]
      have hSK : ((selectedSet x).card : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast (Finset.card_le_univ (selectedSet x)).trans_eq (Finset.card_fin K)
      have hNonpos : ((selectedSet x).card : ℝ) - 1 - (K : ℝ) ≤ 0 := by linarith
      have hProd : τ * (((selectedSet x).card : ℝ) - 1 - (K : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hτ hNonpos
      linarith

/-- When pairwise credits are nonnegative and `y` satisfies `\eqref{mi12}`–`\eqref{mi15}`,
`\eqref{eqpfc1}` with `τ = 0` holds automatically, so **F2** only constrains average PFC. -/
theorem satisfiesMinIndividualPFC_zero {K : ℕ} {fc : Fin K → Fin K → ℝ}
    (hNonneg : ∀ k l, 0 ≤ fc k l) {x : Fin K → ℝ} {y : Fin K → Fin K → ℝ}
    (hy : IsPairwiseLinearized x y) :
    SatisfiesMinIndividualPFC fc 0 x y := by
  rw [satisfiesMinIndividualPFC_def]
  intro k
  have hRHS : (0 : ℝ) * (selectedCount x - 1) - (K : ℝ) * 0 * (1 - x k) = 0 := by ring
  rw [hRHS, ge_iff_le]
  refine Finset.sum_nonneg fun l hl ↦ mul_nonneg (hNonneg k l) ?_
  have hne : k ≠ l := (Finset.mem_erase.mp hl).1.symm
  rcases lt_trichotomy k l with hlt | rfl | hlt
  · rw [pairVar_of_lt y hlt]
    exact ((isPairwiseLinearized_def x y).mp hy k l hlt).nonneg
  · exact absurd rfl hne
  · rw [pairVar_symm, pairVar_of_lt y hlt]
    exact ((isPairwiseLinearized_def x y).mp hy l k hlt).nonneg

/-- When at most one classifier is selected (`(selectedSet x).card ≤ 1`) and `0 ≤ τ`, the minimum
individual PFC constraint `\eqref{eqpfc1}` holds automatically. -/
theorem satisfiesMinIndividualPFC_of_card_le_one {K : ℕ} (fc : Fin K → Fin K → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) {x : Fin K → ℝ} {y : Fin K → Fin K → ℝ}
    (hx : ∀ m, IsBinary (x m)) (hy : IsPairwiseLinearized x y)
    (hCard : (selectedSet x).card ≤ 1) :
    SatisfiesMinIndividualPFC fc τ x y := by
  rw [satisfiesMinIndividualPFC_def]
  intro k
  rw [sum_erase_pairVar_eq fc hx hy k, ge_iff_le]
  by_cases hk : k ∈ selectedSet x
  · have hkx : x k = 1 := (mem_selectedSet_iff x k).mp hk
    have hCard1 : (selectedSet x).card = 1 :=
      le_antisymm hCard (Finset.one_le_card.mpr ⟨k, hk⟩)
    have hEraseEmpty : (selectedSet x).erase k = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hk, hCard1]
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd hk hn, hEraseEmpty, Finset.sum_empty,
      selectedCount_eq_card hx, hCard1, Nat.cast_one, hkx]
    norm_num
  · have hkx : x k = 0 := (hx k).eq_zero_of_ne_one ((mem_selectedSet_iff x k).not.mp hk)
    rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hk, selectedCount_eq_card hx, hkx, sub_zero,
      mul_one]
    have hSLe : ((selectedSet x).card : ℝ) ≤ 1 := by exact_mod_cast hCard
    have hTerm1 : τ * (((selectedSet x).card : ℝ) - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hτ (by linarith)
    have hTerm2 : 0 ≤ (K : ℝ) * τ := mul_nonneg (Nat.cast_nonneg K) hτ
    linarith

/-- Any `τ ≥ 0` enforced by `\eqref{eqpfc1}` on an ensemble of size `≥ 2` satisfies `τ ≤ μ_{PFC}`,
justifying `γ ≥ τ` in Section 4. -/
theorem tau_le_averagePFC_of_minIndividualPFC {K : ℕ}
    {fc : Fin K → Fin K → ℝ} {τ : ℝ} {x : Fin K → ℝ} {y : Fin K → Fin K → ℝ}
    (hMin : SatisfiesMinIndividualPFC fc τ x y)
    (hx : ∀ k, IsBinary (x k)) (hy : IsPairwiseLinearized x y)
    (hτ : 0 ≤ τ) (hCard : 2 ≤ (selectedSet x).card) :
    τ ≤ averagePFC fc (selectedSet x) := by
  have hInd := (satisfiesMinIndividualPFC_iff fc hx hy hτ hCard).mp hMin
  have hCardPos : (0 : ℝ) < ((selectedSet x).card : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [averagePFC_def, le_div_iff₀ hCardPos]
  calc
    τ * ((selectedSet x).card : ℝ) = ∑ _k ∈ selectedSet x, τ := by simp [mul_comm]
    _ ≤ ∑ k ∈ selectedSet x, individualPFC fc (selectedSet x) k :=
      Finset.sum_le_sum fun k hk ↦ hInd k hk

/-- When `0 ≤ γ ≤ τ`, `2 ≤ (selectedSet x).card`, and `fc` is symmetric, the minimum individual
PFC constraint `\eqref{eqpfc1}` implies the linearized average PFC constraint `\eqref{eqpfc2}` at
threshold `γ`. -/
theorem satisfiesLinearAvgPFC_of_satisfiesMinIndividualPFC_of_le {K : ℕ}
    (fc : Fin K → Fin K → ℝ) (hSymm : ∀ k l, fc k l = fc l k)
    {τ γ : ℝ} {x : Fin K → ℝ} {y : Fin K → Fin K → ℝ}
    (hMin : SatisfiesMinIndividualPFC fc τ x y)
    (hx : ∀ k, IsBinary (x k)) (hy : IsPairwiseLinearized x y)
    (hτ : 0 ≤ τ) (hγτ : γ ≤ τ) (hCard : 2 ≤ (selectedSet x).card) :
    SatisfiesLinearAvgPFC fc γ y := by
  have hAvg : γ ≤ averageFC fc (selectedSet x) := by
    rw [← averagePFC_eq_averageFC hSymm hCard]
    exact hγτ.trans (tau_le_averagePFC_of_minIndividualPFC hMin hx hy hτ hCard)
  rw [satisfiesLinearAvgPFC_def, sum_lt_fc_mul_y_eq fc hx hy, sum_pairVar_lt_eq_choose hx hy,
    ge_iff_le, ← le_div_iff₀ (choose_two_pos_real hCard), ← averageFC_def]
  exact hAvg

/-- Exact equivalence between the nonlinear ensemble average PFC constraint `\eqref{eqnonlinear}`
and the linearized constraint `\eqref{eqpfc2}` for ensembles of size `2 ≤ (selectedSet x).card`. -/
theorem satisfiesNonlinearAvgPFC_iff_satisfiesLinearAvgPFC {K : ℕ}
    (fc : Fin K → Fin K → ℝ) (hSymm : ∀ k l, fc k l = fc l k) (γ : ℝ)
    {x : Fin K → ℝ} {y : Fin K → Fin K → ℝ}
    (hx : ∀ m, IsBinary (x m)) (hy : IsPairwiseLinearized x y)
    (hCard : 2 ≤ (selectedSet x).card) :
    SatisfiesNonlinearAvgPFC fc γ x y ↔ SatisfiesLinearAvgPFC fc γ y := by
  rw [satisfiesNonlinearAvgPFC_def, satisfiesLinearAvgPFC_def,
    double_sum_erase_pairVar_eq fc hSymm hx hy, sum_pairVar_lt_eq_choose hx hy,
    selectedCount_eq_card hx]
  set S : ℕ := (selectedSet x).card
  set LSum : ℝ := ∑ k : Fin K, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l), fc k l * y k l
  have hChooseR : (2 : ℝ) * ((Nat.choose S 2 : ℕ) : ℝ) = (S : ℝ) * ((S : ℝ) - 1) := by
    have h1 := two_mul_choose_two_real S
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at h1
  have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS1 : (S : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : S ≠ 1))
  have hCPos : (0 : ℝ) < ((Nat.choose S 2 : ℕ) : ℝ) := choose_two_pos_real hCard
  have hC0 : ((Nat.choose S 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hCPos
  have hEq : (1 / (S : ℝ)) * ((2 * LSum) / ((S : ℝ) - 1)) =
      LSum / ((Nat.choose S 2 : ℕ) : ℝ) := by
    field_simp [hS0, hS1, hC0]
    calc
      2 * LSum * ((Nat.choose S 2 : ℕ) : ℝ)
        = LSum * (2 * ((Nat.choose S 2 : ℕ) : ℝ)) := by ring
      _ = LSum * ((S : ℝ) * ((S : ℝ) - 1)) := by rw [hChooseR]
      _ = (S : ℝ) * LSum * ((S : ℝ) - 1) := by ring
  rw [hEq, ge_iff_le, ge_iff_le, le_div_iff₀ hCPos]

/-- Linearized average PFC constraint `\eqref{eqpfc2}` is equivalent to
`averageFC fc (selectedSet x) ≥ γ` when `2 ≤ (selectedSet x).card`. -/
theorem satisfiesLinearAvgPFC_iff_averageFC_ge {K : ℕ}
    (fc : Fin K → Fin K → ℝ) (γ : ℝ)
    {x : Fin K → ℝ} {y : Fin K → Fin K → ℝ}
    (hx : ∀ m, IsBinary (x m)) (hy : IsPairwiseLinearized x y)
    (hCard : 2 ≤ (selectedSet x).card) :
    SatisfiesLinearAvgPFC fc γ y ↔ averageFC fc (selectedSet x) ≥ γ := by
  rw [satisfiesLinearAvgPFC_def, sum_lt_fc_mul_y_eq fc hx hy, sum_pairVar_lt_eq_choose hx hy,
    averageFC_def, ge_iff_le, ge_iff_le, le_div_iff₀ (choose_two_pos_real hCard)]

/-- Linearized average PFC constraint `\eqref{eqpfc2}` is equivalent to
`averagePFC fc (selectedSet x) ≥ γ` when `fc` is symmetric and `2 ≤ (selectedSet x).card`. -/
theorem satisfiesLinearAvgPFC_iff_averagePFC_ge {K : ℕ}
    (fc : Fin K → Fin K → ℝ) (hSymm : ∀ k l, fc k l = fc l k) (γ : ℝ)
    {x : Fin K → ℝ} {y : Fin K → Fin K → ℝ}
    (hx : ∀ m, IsBinary (x m)) (hy : IsPairwiseLinearized x y)
    (hCard : 2 ≤ (selectedSet x).card) :
    SatisfiesLinearAvgPFC fc γ y ↔ averagePFC fc (selectedSet x) ≥ γ := by
  rw [averagePFC_eq_averageFC hSymm hCard]
  exact satisfiesLinearAvgPFC_iff_averageFC_ge fc γ hx hy hCard

/-- When at most one classifier is selected (`(selectedSet x).card ≤ 1`), both sides of the
linearized average PFC constraint `\eqref{eqpfc2}` vanish, so `SatisfiesLinearAvgPFC fc γ y`
holds trivially for any `fc` and `γ`. -/
theorem satisfiesLinearAvgPFC_of_card_le_one {K : ℕ}
    (fc : Fin K → Fin K → ℝ) (γ : ℝ)
    {x : Fin K → ℝ} {y : Fin K → Fin K → ℝ}
    (hx : ∀ m, IsBinary (x m)) (hy : IsPairwiseLinearized x y)
    (hCard : (selectedSet x).card ≤ 1) :
    SatisfiesLinearAvgPFC fc γ y := by
  rw [satisfiesLinearAvgPFC_def, sum_lt_fc_mul_y_eq fc hx hy, sum_pairVar_lt_eq_choose hx hy,
    Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, ge_iff_le]
  refine le_of_eq (Eq.symm (Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun l hl ↦ ?_))
  have hlt : k < l := (Finset.mem_filter.mp hl).2
  have h1lt : 1 < (selectedSet x).card :=
    Finset.one_lt_card.mpr ⟨k, hk, l, (Finset.mem_filter.mp hl).1, ne_of_lt hlt⟩
  omega

end DiversityConstraints

/-! ### Experimental configurations (`F1`, `F2`, `F3`) -/

section Configurations

/-- Minimum individual PFC across all classifiers in the full ensemble `Fin K` (`0 < K`). -/
noncomputable def pfcMinFull {K : ℕ} (fc : Fin K → Fin K → ℝ) (hK : 0 < K) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun k ↦ individualPFC fc Finset.univ k)

lemma pfcMinFull_def {K : ℕ} (fc : Fin K → Fin K → ℝ) (hK : 0 < K) :
    pfcMinFull fc hK =
      Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun k ↦ individualPFC fc Finset.univ k) := by
  rw [pfcMinFull]

/-- Average PFC across all classifiers in the full ensemble `Fin K`. -/
noncomputable def pfcAvgFull {K : ℕ} (fc : Fin K → Fin K → ℝ) : ℝ :=
  averagePFC fc Finset.univ

lemma pfcAvgFull_def {K : ℕ} (fc : Fin K → Fin K → ℝ) :
    pfcAvgFull fc = averagePFC fc Finset.univ := by
  rw [pfcAvgFull]

/-- For `2 ≤ K` and symmetric `fc`, `pfcAvgFull fc` equals `averageFC fc Finset.univ`. -/
theorem pfcAvgFull_eq_averageFC {K : ℕ} {fc : Fin K → Fin K → ℝ}
    (hSymm : ∀ k l, fc k l = fc l k) (hK : 2 ≤ K) :
    pfcAvgFull fc = averageFC fc Finset.univ := by
  rw [pfcAvgFull_def]
  exact averagePFC_eq_averageFC hSymm (by simpa using hK)

/-- Nonnegativity of `pfcMinFull` when all pairwise credits are nonnegative. -/
theorem pfcMinFull_nonneg {K : ℕ} {fc : Fin K → Fin K → ℝ}
    (hNonneg : ∀ k l, 0 ≤ fc k l) (hK : 0 < K) :
    0 ≤ pfcMinFull fc hK := by
  rw [pfcMinFull_def]
  exact Finset.le_inf' _ _ fun k _ ↦ individualPFC_nonneg hNonneg Finset.univ k

/-- Inequality `PFC_{min} ≤ PFC_{avg}` on the full ensemble for `0 < K`. -/
theorem pfcMinFull_le_pfcAvgFull {K : ℕ} (fc : Fin K → Fin K → ℝ) (hK : 0 < K) :
    pfcMinFull fc hK ≤ pfcAvgFull fc := by
  rw [pfcMinFull_def, pfcAvgFull_def, averagePFC_def]
  have hKPos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [Finset.card_univ, Fintype.card_fin, le_div_iff₀ hKPos]
  set m : ℝ :=
    Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun k ↦ individualPFC fc Finset.univ k)
  calc
    m * (K : ℝ) = ∑ _k : Fin K, m := by simp [mul_comm]
    _ ≤ ∑ k : Fin K, individualPFC fc Finset.univ k :=
      Finset.sum_le_sum fun k _ ↦ Finset.inf'_le _ (Finset.mem_univ k)

/-- For `0 < K`, the **F3** threshold pair `τ = PFC_{min}` and
`γ = (PFC_{min} + PFC_{avg}) / 2` satisfies `τ ≤ γ`. -/
theorem pfcMinFull_le_midpoint {K : ℕ} (fc : Fin K → Fin K → ℝ) (hK : 0 < K) :
    pfcMinFull fc hK ≤ (pfcMinFull fc hK + pfcAvgFull fc) / 2 := by
  linarith [pfcMinFull_le_pfcAvgFull fc hK]

/-- Configuration **F1** feasibility (no diversity constraints; literal IP constraints
`\eqref{mi1}`–`\eqref{mi11}`). -/
def IsF1Feasible {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (s : ConfusionAssignment N₁ N₀ K) : Prop :=
  IsLiteralIPFeasible B A s

lemma isF1Feasible_def {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (s : ConfusionAssignment N₁ N₀ K) :
    IsF1Feasible B A s = IsLiteralIPFeasible B A s := by
  rw [IsF1Feasible]

@[simp, grind =]
lemma isF1Feasible_iff {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (s : ConfusionAssignment N₁ N₀ K) :
    IsF1Feasible B A s ↔ IsLiteralIPFeasible B A s := by
  rw [isF1Feasible_def]

/-- Configuration **F2** feasibility: literal IP constraints `\eqref{mi1}`–`\eqref{mi11}` together
with `\eqref{mi12}`–`\eqref{mi15}`, `\eqref{eqpfc1}` with `τ = 0`, and `\eqref{eqpfc2}` with
`γ = (PFC_{min} + PFC_{avg}) / 2`. -/
def IsF2Feasible {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (hK : 0 < K) (s : ConfusionAssignment N₁ N₀ K) (y : Fin K → Fin K → ℝ) : Prop :=
  IsLiteralIPFeasible B A s ∧
    IsPairwiseLinearized s.x y ∧
    SatisfiesMinIndividualPFC (fcMatrix B A) 0 s.x y ∧
    SatisfiesLinearAvgPFC (fcMatrix B A)
      ((pfcMinFull (fcMatrix B A) hK + pfcAvgFull (fcMatrix B A)) / 2) y

lemma isF2Feasible_def {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (hK : 0 < K) (s : ConfusionAssignment N₁ N₀ K) (y : Fin K → Fin K → ℝ) :
    IsF2Feasible B A hK s y =
      (IsLiteralIPFeasible B A s ∧
        IsPairwiseLinearized s.x y ∧
        SatisfiesMinIndividualPFC (fcMatrix B A) 0 s.x y ∧
        SatisfiesLinearAvgPFC (fcMatrix B A)
          ((pfcMinFull (fcMatrix B A) hK + pfcAvgFull (fcMatrix B A)) / 2) y) := by
  rw [IsF2Feasible]

@[simp, grind =]
lemma isF2Feasible_iff {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (hK : 0 < K) (s : ConfusionAssignment N₁ N₀ K) (y : Fin K → Fin K → ℝ) :
    IsF2Feasible B A hK s y ↔
      IsLiteralIPFeasible B A s ∧
        IsPairwiseLinearized s.x y ∧
        SatisfiesMinIndividualPFC (fcMatrix B A) 0 s.x y ∧
        SatisfiesLinearAvgPFC (fcMatrix B A)
          ((pfcMinFull (fcMatrix B A) hK + pfcAvgFull (fcMatrix B A)) / 2) y := by
  rw [isF2Feasible_def]

/-- Because `fcMatrix B A` is entrywise nonnegative, `\eqref{eqpfc1}` with `τ = 0` holds
automatically under `\eqref{mi12}`–`\eqref{mi15}`, so **F2** feasibility reduces to literal IP
feasibility, pairwise linearization, and the linearized average PFC constraint. -/
theorem isF2Feasible_iff_without_minIndividualPFC {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (hK : 0 < K) (s : ConfusionAssignment N₁ N₀ K) (y : Fin K → Fin K → ℝ) :
    IsF2Feasible B A hK s y ↔
      IsLiteralIPFeasible B A s ∧
        IsPairwiseLinearized s.x y ∧
        SatisfiesLinearAvgPFC (fcMatrix B A)
          ((pfcMinFull (fcMatrix B A) hK + pfcAvgFull (fcMatrix B A)) / 2) y := by
  rw [isF2Feasible_iff]
  exact ⟨fun ⟨hIP, hPair, _, hAvg⟩ ↦ ⟨hIP, hPair, hAvg⟩,
    fun ⟨hIP, hPair, hAvg⟩ ↦
      ⟨hIP, hPair, satisfiesMinIndividualPFC_zero (fcMatrix_nonneg B A) hPair, hAvg⟩⟩

/-- Configuration **F3** feasibility: literal IP constraints `\eqref{mi1}`–`\eqref{mi11}` together
with `\eqref{mi12}`–`\eqref{mi15}`, `\eqref{eqpfc1}` with `τ = PFC_{min}`, and `\eqref{eqpfc2}`
with `γ = (PFC_{min} + PFC_{avg}) / 2`. -/
def IsF3Feasible {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (hK : 0 < K) (s : ConfusionAssignment N₁ N₀ K) (y : Fin K → Fin K → ℝ) : Prop :=
  IsLiteralIPFeasible B A s ∧
    IsPairwiseLinearized s.x y ∧
    SatisfiesMinIndividualPFC (fcMatrix B A) (pfcMinFull (fcMatrix B A) hK) s.x y ∧
    SatisfiesLinearAvgPFC (fcMatrix B A)
      ((pfcMinFull (fcMatrix B A) hK + pfcAvgFull (fcMatrix B A)) / 2) y

lemma isF3Feasible_def {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (hK : 0 < K) (s : ConfusionAssignment N₁ N₀ K) (y : Fin K → Fin K → ℝ) :
    IsF3Feasible B A hK s y =
      (IsLiteralIPFeasible B A s ∧
        IsPairwiseLinearized s.x y ∧
        SatisfiesMinIndividualPFC (fcMatrix B A) (pfcMinFull (fcMatrix B A) hK) s.x y ∧
        SatisfiesLinearAvgPFC (fcMatrix B A)
          ((pfcMinFull (fcMatrix B A) hK + pfcAvgFull (fcMatrix B A)) / 2) y) := by
  rw [IsF3Feasible]

@[simp, grind =]
lemma isF3Feasible_iff {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (hK : 0 < K) (s : ConfusionAssignment N₁ N₀ K) (y : Fin K → Fin K → ℝ) :
    IsF3Feasible B A hK s y ↔
      IsLiteralIPFeasible B A s ∧
        IsPairwiseLinearized s.x y ∧
        SatisfiesMinIndividualPFC (fcMatrix B A) (pfcMinFull (fcMatrix B A) hK) s.x y ∧
        SatisfiesLinearAvgPFC (fcMatrix B A)
          ((pfcMinFull (fcMatrix B A) hK + pfcAvgFull (fcMatrix B A)) / 2) y := by
  rw [isF3Feasible_def]

/-- Repaired configuration **F2** feasibility using `IsIPFeasible` (with Big-$M = K + 1$ in
`\eqref{mi5}`). -/
def IsF2RepairedFeasible {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (hK : 0 < K) (s : ConfusionAssignment N₁ N₀ K) (y : Fin K → Fin K → ℝ) : Prop :=
  IsIPFeasible B A s ∧
    IsPairwiseLinearized s.x y ∧
    SatisfiesMinIndividualPFC (fcMatrix B A) 0 s.x y ∧
    SatisfiesLinearAvgPFC (fcMatrix B A)
      ((pfcMinFull (fcMatrix B A) hK + pfcAvgFull (fcMatrix B A)) / 2) y

lemma isF2RepairedFeasible_def {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (hK : 0 < K) (s : ConfusionAssignment N₁ N₀ K) (y : Fin K → Fin K → ℝ) :
    IsF2RepairedFeasible B A hK s y =
      (IsIPFeasible B A s ∧
        IsPairwiseLinearized s.x y ∧
        SatisfiesMinIndividualPFC (fcMatrix B A) 0 s.x y ∧
        SatisfiesLinearAvgPFC (fcMatrix B A)
          ((pfcMinFull (fcMatrix B A) hK + pfcAvgFull (fcMatrix B A)) / 2) y) := by
  rw [IsF2RepairedFeasible]

@[simp, grind =]
lemma isF2RepairedFeasible_iff {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (hK : 0 < K) (s : ConfusionAssignment N₁ N₀ K) (y : Fin K → Fin K → ℝ) :
    IsF2RepairedFeasible B A hK s y ↔
      IsIPFeasible B A s ∧
        IsPairwiseLinearized s.x y ∧
        SatisfiesMinIndividualPFC (fcMatrix B A) 0 s.x y ∧
        SatisfiesLinearAvgPFC (fcMatrix B A)
          ((pfcMinFull (fcMatrix B A) hK + pfcAvgFull (fcMatrix B A)) / 2) y := by
  rw [isF2RepairedFeasible_def]

/-- Repaired configuration **F3** feasibility using `IsIPFeasible` (with Big-$M = K + 1$ in
`\eqref{mi5}`). -/
def IsF3RepairedFeasible {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (hK : 0 < K) (s : ConfusionAssignment N₁ N₀ K) (y : Fin K → Fin K → ℝ) : Prop :=
  IsIPFeasible B A s ∧
    IsPairwiseLinearized s.x y ∧
    SatisfiesMinIndividualPFC (fcMatrix B A) (pfcMinFull (fcMatrix B A) hK) s.x y ∧
    SatisfiesLinearAvgPFC (fcMatrix B A)
      ((pfcMinFull (fcMatrix B A) hK + pfcAvgFull (fcMatrix B A)) / 2) y

lemma isF3RepairedFeasible_def {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (hK : 0 < K) (s : ConfusionAssignment N₁ N₀ K) (y : Fin K → Fin K → ℝ) :
    IsF3RepairedFeasible B A hK s y =
      (IsIPFeasible B A s ∧
        IsPairwiseLinearized s.x y ∧
        SatisfiesMinIndividualPFC (fcMatrix B A) (pfcMinFull (fcMatrix B A) hK) s.x y ∧
        SatisfiesLinearAvgPFC (fcMatrix B A)
          ((pfcMinFull (fcMatrix B A) hK + pfcAvgFull (fcMatrix B A)) / 2) y) := by
  rw [IsF3RepairedFeasible]

@[simp, grind =]
lemma isF3RepairedFeasible_iff {N₁ N₀ K : ℕ}
    (B : Matrix (Fin N₁) (Fin K) ℝ) (A : Matrix (Fin N₀) (Fin K) ℝ)
    (hK : 0 < K) (s : ConfusionAssignment N₁ N₀ K) (y : Fin K → Fin K → ℝ) :
    IsF3RepairedFeasible B A hK s y ↔
      IsIPFeasible B A s ∧
        IsPairwiseLinearized s.x y ∧
        SatisfiesMinIndividualPFC (fcMatrix B A) (pfcMinFull (fcMatrix B A) hK) s.x y ∧
        SatisfiesLinearAvgPFC (fcMatrix B A)
          ((pfcMinFull (fcMatrix B A) hK + pfcAvgFull (fcMatrix B A)) / 2) y := by
  rw [isF3RepairedFeasible_def]

private lemma satisfiesMinIndividualPFC_zero_of_nonneg {K : ℕ} (fc : Fin K → Fin K → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) {x : Fin K → ℝ} {y : Fin K → Fin K → ℝ}
    (hx : ∀ k, IsBinary (x k)) (hy : IsPairwiseLinearized x y)
    (hMin : SatisfiesMinIndividualPFC fc τ x y) :
    SatisfiesMinIndividualPFC fc 0 x y := by
  intro k
  rcases hx k with hkx | hkx
  · have hkNotMem : k ∉ selectedSet x := by simp [hkx]
    rw [sum_erase_pairVar_eq fc hx hy k, ite_eq_right_iff.mpr fun hp ↦ absurd hp hkNotMem]
    norm_num
  · have hk := hMin k
    have h1le : (1 : ℝ) ≤ selectedCount x := by
      rw [selectedCount_def]
      exact hkx ▸ Finset.single_le_sum (fun m _ ↦ (hx m).nonneg) (Finset.mem_univ k)
    have hRhs : 0 * (selectedCount x - 1) - (K : ℝ) * 0 * (1 - x k) ≤
        τ * (selectedCount x - 1) - (K : ℝ) * τ * (1 - x k) := by
      rw [hkx]
      calc
        0 * (selectedCount x - 1) - (K : ℝ) * 0 * (1 - 1) = 0 := by ring
        _ ≤ τ * (selectedCount x - 1) := mul_nonneg hτ (by linarith)
        _ = τ * (selectedCount x - 1) - (K : ℝ) * τ * (1 - 1) := by ring
    exact le_trans hRhs hk

/-- Every **F3**-feasible solution is **F2**-feasible. -/
theorem isF2Feasible_of_isF3Feasible {N₁ N₀ K : ℕ}
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    {hK : 0 < K} {s : ConfusionAssignment N₁ N₀ K} {y : Fin K → Fin K → ℝ}
    (h : IsF3Feasible B A hK s y) :
    IsF2Feasible B A hK s y := by
  rcases h with ⟨hIP, hPair, hMin, hAvg⟩
  have hx : ∀ k, IsBinary (s.x k) := by
    rw [isLiteralIPFeasible_def, isBinaryVariables_iff] at hIP
    exact hIP.2.2.2.2.2.2.1.1
  exact ⟨hIP, hPair,
    satisfiesMinIndividualPFC_zero_of_nonneg (fcMatrix B A)
      (pfcMinFull_nonneg (fcMatrix_nonneg B A) hK) hx hPair hMin,
    hAvg⟩

/-- Every **F2**-feasible solution projects to an **F1**-feasible solution. -/
theorem isF1Feasible_of_isF2Feasible {N₁ N₀ K : ℕ}
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    {hK : 0 < K} {s : ConfusionAssignment N₁ N₀ K} {y : Fin K → Fin K → ℝ}
    (h : IsF2Feasible B A hK s y) :
    IsF1Feasible B A s :=
  h.1

/-- Every repaired **F3**-feasible solution is repaired **F2**-feasible. -/
theorem isF2RepairedFeasible_of_isF3RepairedFeasible {N₁ N₀ K : ℕ}
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    {hK : 0 < K} {s : ConfusionAssignment N₁ N₀ K} {y : Fin K → Fin K → ℝ}
    (h : IsF3RepairedFeasible B A hK s y) :
    IsF2RepairedFeasible B A hK s y := by
  rcases h with ⟨hIP, hPair, hMin, hAvg⟩
  have hx : ∀ k, IsBinary (s.x k) := by
    rw [isIPFeasible_def, isBinaryVariables_iff] at hIP
    exact hIP.2.2.2.2.2.2.1.1
  exact ⟨hIP, hPair,
    satisfiesMinIndividualPFC_zero_of_nonneg (fcMatrix B A)
      (pfcMinFull_nonneg (fcMatrix_nonneg B A) hK) hx hPair hMin,
    hAvg⟩

/-- Every repaired **F2**-feasible solution projects to `IsIPFeasible`. -/
theorem isIPFeasible_of_isF2RepairedFeasible {N₁ N₀ K : ℕ}
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    {hK : 0 < K} {s : ConfusionAssignment N₁ N₀ K} {y : Fin K → Fin K → ℝ}
    (h : IsF2RepairedFeasible B A hK s y) :
    IsIPFeasible B A s :=
  h.1

/-- Whenever `s.threshold < K`, `IsF2Feasible` and `IsF2RepairedFeasible` coincide. -/
theorem isF2Feasible_iff_isF2RepairedFeasible_of_lt {N₁ N₀ K : ℕ}
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hA : IsBinaryMatrix A) (hK : 0 < K)
    {s : ConfusionAssignment N₁ N₀ K} {y : Fin K → Fin K → ℝ}
    (hLt : s.threshold < (K : ℤ)) :
    IsF2Feasible B A hK s y ↔ IsF2RepairedFeasible B A hK s y := by
  rw [isF2Feasible_iff, isF2RepairedFeasible_iff, isLiteralIPFeasible_iff_isIPFeasible_of_lt hA hLt]

/-- Whenever `s.threshold < K`, `IsF3Feasible` and `IsF3RepairedFeasible` coincide. -/
theorem isF3Feasible_iff_isF3RepairedFeasible_of_lt {N₁ N₀ K : ℕ}
    {B : Matrix (Fin N₁) (Fin K) ℝ} {A : Matrix (Fin N₀) (Fin K) ℝ}
    (hA : IsBinaryMatrix A) (hK : 0 < K)
    {s : ConfusionAssignment N₁ N₀ K} {y : Fin K → Fin K → ℝ}
    (hLt : s.threshold < (K : ℤ)) :
    IsF3Feasible B A hK s y ↔ IsF3RepairedFeasible B A hK s y := by
  rw [isF3Feasible_iff, isF3RepairedFeasible_iff, isLiteralIPFeasible_iff_isIPFeasible_of_lt hA hLt]

end Configurations

end Papers.arxiv_2205_01088

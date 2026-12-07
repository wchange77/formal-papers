module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Ben-Basat, Yaniv Ben-Itzhak, Michael
   Mitzenmacher, Shay Vargaftik, "Optimal and Near-Optimal Adaptive Vector Quantization",
   arXiv:2402.03158 (v1), https://arxiv.org/abs/2402.03158v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03158.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preprocessed Prefix Sums, Interval Costs, and Baseline Dynamic Programming

This module formalizes the linear-space preprocessing arrays (`β_j`, `γ_j`), the constant-time
formula for interval variance `C[k, j]`, the optimal dynamic program `DP[i, j]`, its equivalence
to `optMSE X s`, and the baseline DP traceback reconstruction from
`neurips_2024.tex` (`arXiv:2402.03158v1`), under standard Lean
axioms.

## Main declarations

* `xAt`, `prefSum`, `prefSqSum`, `prefSum_zero`, `prefSqSum_zero`, `prefSum_succ`,
  `prefSqSum_succ`:
  coordinate indexing and preprocessed cumulative sums `β_j` and `γ_j`.
* `intervalCost`, `intervalCost_eq_Ioc`, `intervalCost_eq_prefix_formula`,
  `intervalCost_eq_val_interval`:
  exact interval variance `C[k, j]` and its constant-time prefix-sum identity.
* `IsPrefixCoveringQ`, `prefixAsqMSE`, `dpMSE`, `dpMSE_eq_Icc_pred`, `dpMSE_eq_prefix_sInf`,
  `dpMSE_eq_optMSE`, `basicDPTrace`, `basicDPTrace_correct`:
  exact DP recurrence `DP[i, j]`, repaired lower-index reduction `k ∈ {i - 1, ..., j}` (in
  1-based indexing), prefix optimization equivalence for all `2 ≤ i` and `j < d`, global
  optimality equivalence `dpMSE X s (d - 1) = optMSE X s`, and traceback reconstruction of an
  optimal quantization set `Q ⊆ coordSet X`.

## Source correspondence

Corresponds to `neurips_2024.tex` (`arXiv:2402.03158v1`):
Existing ASQ methods (§2.3, lines 381–406), Optimization Using Pre-processing, and Basic Dynamic
Programming Algorithm.

## Formalization Notes

In `neurips_2024.tex` (lines 405, 886, 1288, 1294), the DP recurrence and traceback write
`k ∈ {i, ..., j}` instead of `k ∈ {i - 1, ..., j}` (in 1-based indexing). Here `dpMSE` minimizes
over `k ∈ [0, j]` (0-based), and `dpMSE_eq_Icc_pred` proves equality with the repaired range
`k ∈ [i - 1, j]` (for `dpMSE X (i + 1) j` with `2 ≤ i` and `i - 1 ≤ j < d`, corresponding to
1-based `k ∈ {i - 1, ..., j}` at level `i`). Formal counterexamples appear in `Errata.lean`.
-/

public section

namespace Papers.arxiv_2402_03158

section PrefixAndCost

/-- Coordinate lookup `xAt X k` returning `X ⟨k, hk⟩` when `k < d` and `0` otherwise. -/
noncomputable def xAt {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  if hk : k < d then X ⟨k, hk⟩ else 0

theorem xAt_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    xAt X k = if hk : k < d then X ⟨k, hk⟩ else 0 := by
  rfl

@[simp]
theorem xAt_of_lt {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d) :
    xAt X k = X ⟨k, hk⟩ := by
  rw [xAt_def]
  simp [hk]

/-- Monotonicity of `xAt X` on `{0, ..., d - 1}` when `X` is sorted non-decreasingly. -/
theorem xAt_monotone {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ < d) : xAt X k₁ ≤ xAt X k₂ := by
  have hk₁ : k₁ < d := lt_of_le_of_lt h12 hk₂
  rw [xAt_of_lt X hk₁, xAt_of_lt X hk₂]
  exact hX (Fin.mk_le_mk.mpr h12)

/-- Preprocessed cumulative sum `β_j = ∑_{ℓ ≤ j} x_ℓ`. -/
noncomputable def prefSum {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (j : ℕ) : ℝ :=
  ∑ ℓ : Fin d, if ℓ.1 ≤ j then X ℓ else 0

theorem prefSum_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    prefSum X j = ∑ ℓ : Fin d, if ℓ.1 ≤ j then X ℓ else 0 := by
  rfl

/-- Preprocessed cumulative squared sum `γ_j = ∑_{ℓ ≤ j} x_ℓ^2`. -/
noncomputable def prefSqSum {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (j : ℕ) : ℝ :=
  ∑ ℓ : Fin d, if ℓ.1 ≤ j then X ℓ ^ 2 else 0

theorem prefSqSum_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    prefSqSum X j = ∑ ℓ : Fin d, if ℓ.1 ≤ j then X ℓ ^ 2 else 0 := by
  rfl

private lemma pref_filter_eq_Iic {d : ℕ} (f : Fin d → ℝ) {j : ℕ} (hj : j < d) :
    (∑ ℓ : Fin d, if ℓ.1 ≤ j then f ℓ else 0) =
      ∑ ℓ ∈ Finset.Iic j, if hℓ : ℓ < d then f ⟨ℓ, hℓ⟩ else 0 := by
  have h1 : (∑ ℓ : Fin d, if ℓ.1 ≤ j then f ℓ else 0) =
      ∑ ℓ ∈ Finset.range d, if ℓ ≤ j then if hℓ : ℓ < d then f ⟨ℓ, hℓ⟩ else 0 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun ℓ ↦
      if ℓ ≤ j then if hℓ : ℓ < d then f ⟨ℓ, hℓ⟩ else 0 else 0)]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp [ℓ.isLt]
  rw [h1]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range d).filter (· ≤ j) = Finset.Iic j := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Iic]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_le_of_lt h hj, h⟩⟩
  rw [hfilt]

/-- Base initialization `β_0 = x_0` for cumulative prefix sums (`0 < d`). -/
theorem prefSum_zero {d : ℕ} (hd : 0 < d) (X : EuclideanSpace ℝ (Fin d)) :
    prefSum X 0 = xAt X 0 := by
  rw [prefSum_def, pref_filter_eq_Iic (fun ℓ ↦ X ℓ) hd]
  have h0 : Finset.Iic 0 = ({0} : Finset ℕ) := by ext x; simp
  rw [h0]
  simp [hd]

/-- Base initialization `γ_0 = x_0^2` for cumulative squared prefix sums (`0 < d`). -/
theorem prefSqSum_zero {d : ℕ} (hd : 0 < d) (X : EuclideanSpace ℝ (Fin d)) :
    prefSqSum X 0 = xAt X 0 ^ 2 := by
  rw [prefSqSum_def, pref_filter_eq_Iic (fun ℓ ↦ X ℓ ^ 2) hd]
  have h0 : Finset.Iic 0 = ({0} : Finset ℕ) := by ext x; simp
  rw [h0]
  simp [hd]

/-- Recurrence `β_{j + 1} = β_j + x_{j + 1}` for cumulative prefix sums. -/
theorem prefSum_succ {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {j : ℕ} (hj : j + 1 < d) :
    prefSum X (j + 1) = prefSum X j + xAt X (j + 1) := by
  rw [prefSum_def, prefSum_def, pref_filter_eq_Iic (fun ℓ ↦ X ℓ) hj,
    pref_filter_eq_Iic (fun ℓ ↦ X ℓ) (Nat.lt_of_succ_lt hj)]
  have hIic : Finset.Iic (j + 1) = insert (j + 1) (Finset.Iic j) := by
    ext ℓ; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
  rw [hIic, Finset.sum_insert (by simp)]
  simp only [hj, ↓reduceDIte, xAt_of_lt X hj, add_comm]

/-- Recurrence `γ_{j + 1} = γ_j + x_{j + 1}^2` for cumulative squared prefix sums. -/
theorem prefSqSum_succ {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {j : ℕ} (hj : j + 1 < d) :
    prefSqSum X (j + 1) = prefSqSum X j + xAt X (j + 1) ^ 2 := by
  rw [prefSqSum_def, prefSqSum_def, pref_filter_eq_Iic (fun ℓ ↦ X ℓ ^ 2) hj,
    pref_filter_eq_Iic (fun ℓ ↦ X ℓ ^ 2) (Nat.lt_of_succ_lt hj)]
  have hIic : Finset.Iic (j + 1) = insert (j + 1) (Finset.Iic j) := by
    ext ℓ; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
  rw [hIic, Finset.sum_insert (by simp)]
  simp only [hj, ↓reduceDIte, xAt_of_lt X hj, add_comm]

/-- Difference `β_j - β_k = ∑_{ℓ ∈ (k, j]} x_ℓ` for `k ≤ j < d`. -/
theorem prefSum_sub_eq_Ioc {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {k j : ℕ} (hkj : k ≤ j)
    (hjd : j < d) :
    prefSum X j - prefSum X k = ∑ ℓ ∈ Finset.Ioc k j, xAt X ℓ := by
  rw [prefSum_def, prefSum_def, pref_filter_eq_Iic (fun ℓ ↦ X ℓ) hjd,
    pref_filter_eq_Iic (fun ℓ ↦ X ℓ) (lt_of_le_of_lt hkj hjd)]
  have hsplit : Finset.Iic j = Finset.Iic k ∪ Finset.Ioc k j := by
    ext ℓ; simp only [Finset.mem_Iic, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Iic k) (Finset.Ioc k j) := by
    rw [Finset.disjoint_left]
    intro ℓ h1 h2
    rw [Finset.mem_Iic] at h1
    rw [Finset.mem_Ioc] at h2
    omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hℓd : ℓ < d := lt_of_le_of_lt (Finset.mem_Ioc.mp hℓ).2 hjd
  simp [hℓd]

/-- Difference `γ_j - γ_k = ∑_{ℓ ∈ (k, j]} x_ℓ^2` for `k ≤ j < d`. -/
theorem prefSqSum_sub_eq_Ioc {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {k j : ℕ} (hkj : k ≤ j)
    (hjd : j < d) :
    prefSqSum X j - prefSqSum X k = ∑ ℓ ∈ Finset.Ioc k j, xAt X ℓ ^ 2 := by
  rw [prefSqSum_def, prefSqSum_def, pref_filter_eq_Iic (fun ℓ ↦ X ℓ ^ 2) hjd,
    pref_filter_eq_Iic (fun ℓ ↦ X ℓ ^ 2) (lt_of_le_of_lt hkj hjd)]
  have hsplit : Finset.Iic j = Finset.Iic k ∪ Finset.Ioc k j := by
    ext ℓ; simp only [Finset.mem_Iic, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Iic k) (Finset.Ioc k j) := by
    rw [Finset.disjoint_left]
    intro ℓ h1 h2
    rw [Finset.mem_Iic] at h1
    rw [Finset.mem_Ioc] at h2
    omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hℓd : ℓ < d := lt_of_le_of_lt (Finset.mem_Ioc.mp hℓ).2 hjd
  simp [hℓd]

/-- Interval quantization variance cost `C[k, j] = ∑_{ℓ=k}^j (x_j - x_ℓ)(x_ℓ - x_k)`. -/
noncomputable def intervalCost {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (k j : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc k j, (xAt X j - xAt X ℓ) * (xAt X ℓ - xAt X k)

theorem intervalCost_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (k j : ℕ) :
    intervalCost X k j =
      ∑ ℓ ∈ Finset.Icc k j, (xAt X j - xAt X ℓ) * (xAt X ℓ - xAt X k) := by
  rfl

@[simp]
theorem intervalCost_self {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    intervalCost X j j = 0 := by
  simp [intervalCost_def]

@[simp]
theorem intervalCost_step_zero {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    intervalCost X k (k + 1) = 0 := by
  rw [intervalCost_def]
  have hIcc : Finset.Icc k (k + 1) = {k, k + 1} := by
    ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hIcc, Finset.sum_pair (by omega)]
  simp

/-- Half-open interval form `C[k, j] = ∑_{ℓ ∈ (k, j]} (x_j - x_ℓ)(x_ℓ - x_k)` for `k ≤ j`. -/
theorem intervalCost_eq_Ioc {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {k j : ℕ} (hkj : k ≤ j) :
    intervalCost X k j = ∑ ℓ ∈ Finset.Ioc k j, (xAt X j - xAt X ℓ) * (xAt X ℓ - xAt X k) := by
  rw [intervalCost_def]
  have hsplit : Finset.Icc k j = insert k (Finset.Ioc k j) := by
    ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp

/-- Constant-time prefix-sum evaluation formula for `C[k, j]`:
`C[k, j] = -x_j x_k (j - k) + (x_j + x_k)(β_j - β_k) - (γ_j - γ_k)`. -/
theorem intervalCost_eq_prefix_formula {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {k j : ℕ}
    (hkj : k ≤ j) (hjd : j < d) :
    intervalCost X k j =
      -(xAt X j * xAt X k * ((j - k : ℕ) : ℝ)) +
        (xAt X j + xAt X k) * (prefSum X j - prefSum X k) -
        (prefSqSum X j - prefSqSum X k) := by
  rw [intervalCost_eq_Ioc X hkj, prefSum_sub_eq_Ioc X hkj hjd, prefSqSum_sub_eq_Ioc X hkj hjd]
  have hexp : ∀ ℓ : ℕ,
      (xAt X j - xAt X ℓ) * (xAt X ℓ - xAt X k) =
        -(xAt X j * xAt X k) + (xAt X j + xAt X k) * xAt X ℓ - xAt X ℓ ^ 2 := fun ℓ ↦ by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc,
    nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- Equivalence between index-interval sum `C[k, j]` and value-interval sum
`∑_{x_ℓ ∈ [x_k, x_j]} (x_j - x_ℓ)(x_ℓ - x_k)` for sorted `X`. -/
theorem intervalCost_eq_val_interval {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {k j : ℕ} (hkj : k ≤ j) (hjd : j < d) :
    intervalCost X k j =
      ∑ ℓ : Fin d, if xAt X k ≤ X ℓ ∧ X ℓ ≤ xAt X j then
        (xAt X j - X ℓ) * (X ℓ - xAt X k) else 0 := by
  rw [intervalCost_def]
  have h1 : (∑ ℓ : Fin d, if xAt X k ≤ X ℓ ∧ X ℓ ≤ xAt X j then
      (xAt X j - X ℓ) * (X ℓ - xAt X k) else 0) =
      ∑ ℓ ∈ Finset.range d, if k ≤ ℓ ∧ ℓ ≤ j then
        (xAt X j - xAt X ℓ) * (xAt X ℓ - xAt X k) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [xAt_of_lt X ℓ.isLt]
    by_cases h1 : k ≤ ℓ.1 ∧ ℓ.1 ≤ j
    · have hkℓ : xAt X k ≤ X ℓ := by
        rw [← xAt_of_lt X ℓ.isLt]
        exact xAt_monotone hX h1.1 ℓ.isLt
      have hℓj : X ℓ ≤ xAt X j := by
        rw [← xAt_of_lt X ℓ.isLt]
        exact xAt_monotone hX h1.2 hjd
      simp [h1, hkℓ, hℓj]
    · simp only [h1, ↓reduceIte]
      split_ifs with h2
      · have h_or : ℓ.1 < k ∨ j < ℓ.1 := by omega
        rcases h_or with hlt | hgt
        · have hle : X ℓ ≤ xAt X k := by
            rw [← xAt_of_lt X ℓ.isLt]
            exact xAt_monotone hX hlt.le (lt_of_le_of_lt hkj hjd)
          have heq : X ℓ = xAt X k := le_antisymm hle h2.1
          rw [heq]; ring
        · have hge : xAt X j ≤ X ℓ := by
            rw [← xAt_of_lt X ℓ.isLt]
            exact xAt_monotone hX hgt.le ℓ.isLt
          have heq : X ℓ = xAt X j := le_antisymm h2.2 hge
          rw [heq]; ring
      · rfl
  rw [h1, ← Finset.sum_filter]
  have hfilt : (Finset.range d).filter (fun ℓ ↦ k ≤ ℓ ∧ ℓ ≤ j) = Finset.Icc k j := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_le_of_lt h.2 hjd, h⟩⟩
  rw [hfilt]

/-- Nonnegativity of `intervalCost X k j` when `X` is sorted and `j < d`. -/
theorem intervalCost_nonneg {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {k j : ℕ} (hjd : j < d) : 0 ≤ intervalCost X k j := by
  rw [intervalCost_def]
  refine Finset.sum_nonneg fun ℓ hℓ ↦ ?_
  rw [Finset.mem_Icc] at hℓ
  refine mul_nonneg ?_ ?_
  · exact sub_nonneg.mpr (xAt_monotone hX hℓ.2 hjd)
  · exact sub_nonneg.mpr (xAt_monotone hX hℓ.1 (lt_of_le_of_lt hℓ.2 hjd))

/-- Antitonicity of `intervalCost X k j` in the left endpoint `k` for sorted `X`. -/
theorem intervalCost_antitone_left {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {k₁ k₂ j : ℕ} (h12 : k₁ ≤ k₂) (h2j : k₂ ≤ j) (hjd : j < d) :
    intervalCost X k₂ j ≤ intervalCost X k₁ j := by
  rw [intervalCost_def, intervalCost_def]
  have hsub : Finset.Icc k₂ j ⊆ Finset.Icc k₁ j := by
    intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ ⊢; exact ⟨h12.trans hℓ.1, hℓ.2⟩
  refine le_trans (Finset.sum_le_sum fun ℓ hℓ ↦ ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ ↦ ?_)
  · rw [Finset.mem_Icc] at hℓ
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (xAt_monotone hX hℓ.2 hjd))
    exact sub_le_sub_left (xAt_monotone hX h12 (lt_of_le_of_lt h2j hjd)) _
  · rw [Finset.mem_Icc] at hℓ
    exact mul_nonneg (sub_nonneg.mpr (xAt_monotone hX hℓ.2 hjd))
      (sub_nonneg.mpr (xAt_monotone hX hℓ.1 (lt_of_le_of_lt hℓ.2 hjd)))

/-- Monotonicity of `intervalCost X k j` in the right endpoint `j` for sorted `X`. -/
theorem intervalCost_monotone_right {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {k j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) (hj₂ : j₂ < d) :
    intervalCost X k j₁ ≤ intervalCost X k j₂ := by
  rw [intervalCost_def, intervalCost_def]
  have hsub : Finset.Icc k j₁ ⊆ Finset.Icc k j₂ := by
    intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ ⊢; exact ⟨hℓ.1, hℓ.2.trans h12⟩
  refine le_trans (Finset.sum_le_sum fun ℓ hℓ ↦ ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ ↦ ?_)
  · rw [Finset.mem_Icc] at hℓ
    refine mul_le_mul_of_nonneg_right ?_
      (sub_nonneg.mpr (xAt_monotone hX hℓ.1 (lt_of_le_of_lt hℓ.2 (lt_of_le_of_lt h12 hj₂))))
    exact sub_le_sub_right (xAt_monotone hX h12 hj₂) _
  · rw [Finset.mem_Icc] at hℓ
    exact mul_nonneg (sub_nonneg.mpr (xAt_monotone hX hℓ.2 hj₂))
      (sub_nonneg.mpr (xAt_monotone hX hℓ.1 (lt_of_le_of_lt hℓ.2 hj₂)))

end PrefixAndCost

section BasicDP

/-- Exact dynamic programming table `dpMSE X i j` using `i ≥ 2` quantization values on the
prefix `{0, ..., j}` (minimizing over `k ∈ [0, j]`). -/
noncomputable def dpMSE {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | 2, j => intervalCost X 0 j
  | i + 1, j =>
    (Finset.Icc 0 j).inf' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le j⟩⟩
      (fun k ↦ dpMSE X i k + intervalCost X k j)

@[simp]
theorem dpMSE_two {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    dpMSE X 2 j = intervalCost X 0 j := by
  rfl

theorem dpMSE_succ_eq_inf' {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {i : ℕ} (hi : 2 ≤ i)
    (j : ℕ) :
    dpMSE X (i + 1) j =
      (Finset.Icc 0 j).inf' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le j⟩⟩
        (fun k ↦ dpMSE X i k + intervalCost X k j) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
  rfl

/-- Any transition `k ≤ j` upper-bounds `dpMSE X (i + 1) j`. -/
theorem dpMSE_le_of_step {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {i : ℕ} (hi : 2 ≤ i)
    {k j : ℕ} (hkj : k ≤ j) :
    dpMSE X (i + 1) j ≤ dpMSE X i k + intervalCost X k j := by
  rw [dpMSE_succ_eq_inf' X hi j]
  exact Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨Nat.zero_le k, hkj⟩)

/-- `dpMSE` is monotonically non-increasing in the budget `i ≥ 2`. -/
theorem dpMSE_antitone_level {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {i₁ i₂ : ℕ}
    (hi₁ : 2 ≤ i₁) (h12 : i₁ ≤ i₂) (j : ℕ) :
    dpMSE X i₂ j ≤ dpMSE X i₁ j := by
  induction h12 with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hm2 : 2 ≤ m := hi₁.trans hm
    exact ((dpMSE_le_of_step X hm2 le_rfl).trans (by simp)).trans ih

/-- On any prefix of length `k + 1 ≤ i`, `i` quantization values achieve zero error. -/
theorem dpMSE_zero_of_lt {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X) :
    ∀ {i : ℕ}, 2 ≤ i → ∀ {k : ℕ}, k < i → k < d → dpMSE X i k = 0 := by
  intro i hi
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
  clear hi
  induction m with
  | zero =>
    intro k hk hkd
    rw [dpMSE_two]
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl <;> simp
  | succ m ih =>
    intro k hk hkd
    apply le_antisymm
    · rcases eq_or_ne k 0 with rfl | hk_pos
      · exact (dpMSE_le_of_step X (by omega : 2 ≤ m + 2) le_rfl).trans
          (by rw [ih (by omega) hkd, intervalCost_self, add_zero])
      · have hk1 : k - 1 < m + 2 := by omega
        have hk1_d : k - 1 < d := lt_of_le_of_lt (Nat.sub_le k 1) hkd
        have hstep := dpMSE_le_of_step X (by omega : 2 ≤ m + 2) (Nat.sub_le k 1)
        have hcost : intervalCost X (k - 1) k = 0 := by
          have hsucc : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hsucc]
          exact intervalCost_step_zero X (k - 1)
        rw [ih hk1 hk1_d, hcost, zero_add] at hstep
        exact hstep
    · have h0 : ∀ i' : ℕ, 2 ≤ i' → ∀ j' < d, 0 ≤ dpMSE X i' j' := by
        intro i' hi'
        obtain ⟨n, rfl⟩ : ∃ n, i' = n + 2 := ⟨i' - 2, by omega⟩
        clear hi'
        induction n with
        | zero =>
          intro j' hj'
          rw [dpMSE_two]
          exact intervalCost_nonneg hX hj'
        | succ n ihn =>
          intro j' hj'
          rw [dpMSE_succ_eq_inf' X (by omega : 2 ≤ n + 2) j']
          refine (Finset.le_inf'_iff _ _).mpr fun r hr ↦ ?_
          rw [Finset.mem_Icc] at hr
          exact add_nonneg (ihn r (lt_of_le_of_lt hr.2 hj'))
            (intervalCost_nonneg hX hj')
      exact h0 (m + 3) (by omega) k hkd

/-- Nonnegativity of `dpMSE X i j` for sorted `X`, `2 ≤ i`, and `j < d`. -/
theorem dpMSE_nonneg {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {i j : ℕ} (hi : 2 ≤ i) (hj : j < d) : 0 ≤ dpMSE X i j := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
  clear hi
  induction n generalizing j with
  | zero =>
    rw [dpMSE_two]
    exact intervalCost_nonneg hX hj
  | succ n ih =>
    rw [dpMSE_succ_eq_inf' X (by omega : 2 ≤ n + 2) j]
    refine (Finset.le_inf'_iff _ _).mpr fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    exact add_nonneg (ih (lt_of_le_of_lt hk.2 hj)) (intervalCost_nonneg hX hj)

/-- **Repaired DP Recurrence**: for `2 ≤ i` and `i - 1 ≤ j < d`, minimizing over `k ∈ [0, j]`
equals minimizing over the sharp range `k ∈ [i - 1, j]` (corresponding to 1-based
`k ∈ {i - 1, ..., j}` at level `i`). -/
theorem dpMSE_eq_Icc_pred {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {i j : ℕ} (hi : 2 ≤ i) (hij : i - 1 ≤ j) (hjd : j < d) :
    dpMSE X (i + 1) j =
      (Finset.Icc (i - 1) j).inf' ⟨i - 1, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩
        (fun k ↦ dpMSE X i k + intervalCost X k j) := by
  rw [dpMSE_succ_eq_inf' X hi j]
  apply le_antisymm
  · refine (Finset.le_inf'_iff _ _).mpr fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    exact Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨Nat.zero_le k, hk.2⟩)
  · refine (Finset.le_inf'_iff _ _).mpr fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    by_cases hkm : i - 1 ≤ k
    · exact Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hkm, hk.2⟩)
    · have hk_lt : k < i := by omega
      have hkd : k < d := lt_of_le_of_lt hk.2 hjd
      have hmid_d : i - 1 < d := lt_of_le_of_lt hij hjd
      have hmid0 : dpMSE X i (i - 1) = 0 := dpMSE_zero_of_lt hX hi (by omega) hmid_d
      have hk0 : dpMSE X i k = 0 := dpMSE_zero_of_lt hX hi hk_lt hkd
      have hcost : intervalCost X (i - 1) j ≤ intervalCost X k j :=
        intervalCost_antitone_left hX (by omega) hij hjd
      have hinf : (Finset.Icc (i - 1) j).inf' ⟨i - 1, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩
          (fun r ↦ dpMSE X i r + intervalCost X r j) ≤
          dpMSE X i (i - 1) + intervalCost X (i - 1) j :=
        Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨le_rfl, hij⟩)
      linarith

private lemma lowerQuant_eq_self_of_not {Q : Finset ℝ} {x : ℝ}
    (hne : ¬ ∃ q ∈ Q, q ≤ x) : lowerQuant Q x = x := by
  classical
  rw [lowerQuant_def]
  split_ifs with h
  · obtain ⟨q, hq⟩ := h
    exact False.elim (hne ⟨q, Finset.mem_filter.mp hq⟩)
  · rfl

private lemma asqMSE_prefix_insert_right {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {k j : ℕ} (hkj : k ≤ j) (hjd : j < d) {Q : Finset ℝ}
    (hQk : xAt X k ∈ Q) (hQ_le : ∀ q ∈ Q, q ≤ xAt X k) :
    (∑ ℓ : Fin d, if ℓ.1 ≤ j then
        (upperQuant (insert (xAt X j) Q) (X ℓ) - X ℓ) *
          (X ℓ - lowerQuant (insert (xAt X j) Q) (X ℓ)) else 0) =
      (∑ ℓ : Fin d, if ℓ.1 ≤ k then
        (upperQuant Q (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q (X ℓ)) else 0) +
        intervalCost X k j := by
  let Q' := insert (xAt X j) Q
  have hxk_le_xj : xAt X k ≤ xAt X j := xAt_monotone hX hkj hjd
  have h1 : ∀ ℓ : Fin d, ℓ.1 ≤ k →
      (upperQuant Q' (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q' (X ℓ)) =
        (upperQuant Q (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q (X ℓ)) := by
    intro ℓ hℓk
    have hXℓ_le_xk : X ℓ ≤ xAt X k := by
      rw [← xAt_of_lt X ℓ.isLt]
      exact xAt_monotone hX hℓk (lt_of_le_of_lt hkj hjd)
    have hupp : upperQuant Q' (X ℓ) = upperQuant Q (X ℓ) := by
      apply le_antisymm
      · exact upperQuant_le_upperQuant_of_subset (Finset.subset_insert _ _)
          ⟨xAt X k, hQk, hXℓ_le_xk⟩
      · have hne : ∃ r ∈ Q', X ℓ ≤ r := ⟨xAt X k, Finset.mem_insert_of_mem hQk, hXℓ_le_xk⟩
        have hm := upperQuant_mem hne
        have hge := le_upperQuant hne
        rcases Finset.mem_insert.mp hm with h_eq | hmQ
        · rw [h_eq]
          exact (upperQuant_le hQk hXℓ_le_xk).trans hxk_le_xj
        · exact upperQuant_le hmQ hge
    rcases eq_or_lt_of_le hXℓ_le_xk with hXk | hXk
    · have hmem : X ℓ ∈ Q := hXk ▸ hQk
      have hmem' : X ℓ ∈ Q' := Finset.mem_insert_of_mem hmem
      simp [lowerQuant_eq_self hmem, upperQuant_eq_self hmem,
        lowerQuant_eq_self hmem', upperQuant_eq_self hmem']
    · have hlow : lowerQuant Q' (X ℓ) = lowerQuant Q (X ℓ) := by
        by_cases hne_Q : ∃ r ∈ Q, r ≤ X ℓ
        · apply le_antisymm
          · have hne : ∃ r ∈ Q', r ≤ X ℓ :=
              let ⟨r, hrQ, hrX⟩ := hne_Q; ⟨r, Finset.mem_insert_of_mem hrQ, hrX⟩
            have hm := lowerQuant_mem hne
            have hmle := lowerQuant_le hne
            rcases Finset.mem_insert.mp hm with h_eq | hmQ
            · rw [h_eq] at hmle
              exact False.elim ((hXk.trans_le hxk_le_xj).not_ge hmle)
            · exact le_lowerQuant hmQ hmle
          · exact lowerQuant_le_lowerQuant_of_subset (Finset.subset_insert _ _) hne_Q
        · have hne_Q' : ¬ ∃ r ∈ Q', r ≤ X ℓ := by
            rintro ⟨r, hrQ', hrX⟩
            rcases Finset.mem_insert.mp hrQ' with rfl | hrQ
            · exact (hXk.trans_le hxk_le_xj).not_ge hrX
            · exact hne_Q ⟨r, hrQ, hrX⟩
          rw [lowerQuant_eq_self_of_not hne_Q', lowerQuant_eq_self_of_not hne_Q]
      rw [hlow, hupp]
  have h2 : ∀ ℓ : Fin d, k < ℓ.1 → ℓ.1 ≤ j →
      (upperQuant Q' (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q' (X ℓ)) =
        (xAt X j - X ℓ) * (X ℓ - xAt X k) := by
    intro ℓ hkℓ hℓj
    have hxk_le : xAt X k ≤ X ℓ := by
      rw [← xAt_of_lt X ℓ.isLt]
      exact xAt_monotone hX hkℓ.le ℓ.isLt
    have hle_xj : X ℓ ≤ xAt X j := by
      rw [← xAt_of_lt X ℓ.isLt]
      exact xAt_monotone hX hℓj hjd
    rcases eq_or_lt_of_le hxk_le with h_eqk | h_ltk
    · have hmem : X ℓ ∈ Q' := h_eqk ▸ Finset.mem_insert_of_mem hQk
      rw [lowerQuant_eq_self hmem, upperQuant_eq_self hmem, h_eqk, sub_self, mul_zero, mul_zero]
    · rcases eq_or_lt_of_le hle_xj with h_eqj | h_ltj
      · have hmem : X ℓ ∈ Q' := h_eqj ▸ Finset.mem_insert_self _ _
        rw [lowerQuant_eq_self hmem, upperQuant_eq_self hmem, h_eqj, sub_self, zero_mul, zero_mul]
      · have hlow : lowerQuant Q' (X ℓ) = xAt X k := by
          apply le_antisymm
          · have hne : ∃ r ∈ Q', r ≤ X ℓ := ⟨xAt X k, Finset.mem_insert_of_mem hQk, h_ltk.le⟩
            have hm := lowerQuant_mem hne
            have hmle := lowerQuant_le hne
            rcases Finset.mem_insert.mp hm with h_eq | hmQ
            · rw [h_eq] at hmle
              exact False.elim (h_ltj.not_ge hmle)
            · exact hQ_le _ hmQ
          · exact le_lowerQuant (Finset.mem_insert_of_mem hQk) h_ltk.le
        have hupp : upperQuant Q' (X ℓ) = xAt X j := by
          apply le_antisymm
          · exact upperQuant_le (Finset.mem_insert_self _ _) h_ltj.le
          · have hne : ∃ r ∈ Q', X ℓ ≤ r := ⟨xAt X j, Finset.mem_insert_self _ _, h_ltj.le⟩
            have hm := upperQuant_mem hne
            have hge := le_upperQuant hne
            rcases Finset.mem_insert.mp hm with h_eq | hmQ
            · rw [h_eq]
            · exact False.elim (h_ltk.not_ge (hge.trans (hQ_le _ hmQ)))
        rw [hlow, hupp]
  have hsum_split :
      (∑ ℓ : Fin d, if ℓ.1 ≤ j then
        (upperQuant Q' (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q' (X ℓ)) else 0) =
      (∑ ℓ : Fin d, if ℓ.1 ≤ k then
        (upperQuant Q' (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q' (X ℓ)) else 0) +
      (∑ ℓ : Fin d, if k < ℓ.1 ∧ ℓ.1 ≤ j then
        (upperQuant Q' (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q' (X ℓ)) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    by_cases h1 : ℓ.1 ≤ k <;> by_cases h2' : ℓ.1 ≤ j
    · simp [h1, h2']
    · exact False.elim (h2' (h1.trans hkj))
    · have hkℓ : k < ℓ.1 := Nat.lt_of_not_ge h1
      simp [h1, h2', hkℓ]
    · simp [h1, h2']
  rw [hsum_split]
  congr 1
  · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    split_ifs with hℓk
    · exact h1 ℓ hℓk
    · rfl
  · rw [intervalCost_eq_Ioc X hkj]
    have h_ioc :
        (∑ ℓ : Fin d, if k < ℓ.1 ∧ ℓ.1 ≤ j then
          (upperQuant Q' (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q' (X ℓ)) else 0) =
        ∑ ℓ ∈ Finset.range d, if k < ℓ ∧ ℓ ≤ j then
          (xAt X j - xAt X ℓ) * (xAt X ℓ - xAt X k) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      split_ifs with hℓ
      · rw [xAt_of_lt X ℓ.isLt]
        exact h2 ℓ hℓ.1 hℓ.2
      · rfl
    rw [h_ioc, ← Finset.sum_filter]
    have hfilt : (Finset.range d).filter (fun ℓ ↦ k < ℓ ∧ ℓ ≤ j) = Finset.Ioc k j := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_le_of_lt h.2 hjd, h⟩⟩
    rw [hfilt]

private lemma dpMSE_attained_prefix {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X) :
    ∀ (i : ℕ), 2 ≤ i → ∀ (j : ℕ), j < d →
      ∃ Q : Finset ℝ, Q.card ≤ i ∧ xAt X 0 ∈ Q ∧ xAt X j ∈ Q ∧
        (∀ q ∈ Q, q ≤ xAt X j) ∧ (∀ q ∈ Q, xAt X 0 ≤ q) ∧
        (∑ ℓ : Fin d, if ℓ.1 ≤ j then
          (upperQuant Q (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q (X ℓ)) else 0) = dpMSE X i j := by
  intro i hi
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
  clear hi
  induction m with
  | zero =>
    intro j hj
    have h0d : 0 < d := lt_of_le_of_lt (Nat.zero_le j) hj
    refine ⟨{xAt X 0, xAt X j}, (Finset.card_insert_le _ _).trans (by simp),
      Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact xAt_monotone hX (Nat.zero_le j) hj
      · rw [Finset.mem_singleton.mp hq]
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact le_rfl
      · rw [Finset.mem_singleton.mp hq]; exact xAt_monotone hX (Nat.zero_le j) hj
    · rw [dpMSE_two]
      have h0 := asqMSE_prefix_insert_right hX (Nat.zero_le j) hj
        (Finset.mem_singleton_self (xAt X 0)) (fun q hq ↦ by rw [Finset.mem_singleton.mp hq])
      have hpair : insert (xAt X j) ({xAt X 0} : Finset ℝ) = {xAt X 0, xAt X j} := by
        ext x; simp [or_comm]
      rw [hpair] at h0
      rw [h0]
      have hzero : (∑ ℓ : Fin d, if ℓ.1 ≤ 0 then
          (upperQuant {xAt X 0} (X ℓ) - X ℓ) * (X ℓ - lowerQuant {xAt X 0} (X ℓ)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
        split_ifs with hℓ
        · have hℓ_fin : ℓ = ⟨0, h0d⟩ := Fin.ext (show ℓ.1 = 0 by omega)
          have hX0 : X ℓ = xAt X 0 := by rw [hℓ_fin, xAt_of_lt X h0d]
          simp [hX0]
        · rfl
      rw [hzero, zero_add]
  | succ m ih =>
    intro j hj
    rw [dpMSE_succ_eq_inf' X (by omega : 2 ≤ m + 2) j]
    obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_inf'
      ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le j⟩⟩
      (fun k ↦ dpMSE X (m + 2) k + intervalCost X k j)
    rw [Finset.mem_Icc] at hk_mem
    obtain ⟨Q_k, hcard_k, hx0_k, hxk_k, hle_k, hge_k, hsum_k⟩ := ih k (lt_of_le_of_lt hk_mem.2 hj)
    refine ⟨insert (xAt X j) Q_k, (Finset.card_insert_le _ _).trans (by omega),
      Finset.mem_insert_of_mem hx0_k, Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact le_rfl
      · exact (hle_k q hq).trans (xAt_monotone hX hk_mem.2 hj)
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact xAt_monotone hX (Nat.zero_le j) hj
      · exact hge_k q hq
    · rw [asqMSE_prefix_insert_right hX hk_mem.2 hj hxk_k hle_k, hsum_k, hk_eq]

private lemma dpMSE_le_prefix_mse {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X) :
    ∀ (n : ℕ) (i j : ℕ) (Q : Finset ℝ),
      Q.card = n → 2 ≤ i → j < d →
      Q ⊆ (Finset.univ.filter (fun ℓ : Fin d ↦ ℓ.1 ≤ j)).image X →
      Q.card ≤ i → xAt X 0 ∈ Q → xAt X j ∈ Q →
      dpMSE X i j ≤ ∑ ℓ : Fin d, if ℓ.1 ≤ j then
        (upperQuant Q (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q (X ℓ)) else 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro i j Q hcard _ _ _ _ hx0 _
    rw [Finset.card_eq_zero] at hcard
    rw [hcard] at hx0
    simp at hx0
  | succ n ih =>
    intro i j Q hcard hi hjd hsub hci hx0 hxj
    have h0d : 0 < d := lt_of_le_of_lt (Nat.zero_le j) hjd
    by_cases hn0 : n = 0
    · subst hn0
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [Finset.mem_singleton] at hx0 hxj
      have hxj_eq : xAt X j = xAt X 0 := hxj.trans hx0.symm
      have hcost0 : intervalCost X 0 j = 0 := by
        rw [intervalCost_def]
        refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
        rw [Finset.mem_Icc] at hℓ
        have h1 : xAt X 0 ≤ xAt X ℓ := xAt_monotone hX hℓ.1 (lt_of_le_of_lt hℓ.2 hjd)
        have h2 : xAt X ℓ ≤ xAt X j := xAt_monotone hX hℓ.2 hjd
        have h_eq : xAt X ℓ = xAt X 0 := le_antisymm (h2.trans hxj_eq.le) h1
        rw [h_eq, hxj_eq]; ring
      have hle2 : dpMSE X i j ≤ dpMSE X 2 j := dpMSE_antitone_level X le_rfl hi j
      rw [dpMSE_two, hcost0] at hle2
      refine hle2.trans (Finset.sum_nonneg fun ℓ _ ↦ ?_)
      split_ifs with hℓj
      · have hx0_mem : xAt X 0 ∈ ({a} : Finset ℝ) := by
          rw [hx0]; exact Finset.mem_singleton_self _
        refine mul_nonneg (sub_nonneg.mpr (le_upperQuant ⟨xAt X 0, hx0_mem, ?_⟩))
          (sub_nonneg.mpr (lowerQuant_le ⟨xAt X 0, hx0_mem, ?_⟩))
        · rw [← xAt_of_lt X ℓ.isLt]
          exact (xAt_monotone hX hℓj hjd).trans hxj_eq.le
        · rw [← xAt_of_lt X ℓ.isLt]
          exact xAt_monotone hX (Nat.zero_le ℓ.1) ℓ.isLt
      · exact le_rfl
    · by_cases hn1 : n = 1
      · subst hn1
        have hne_0j : xAt X 0 ≠ xAt X j := by
          intro heq
          have hall : ∀ q ∈ Q, q = xAt X 0 := fun q hq ↦ by
            obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp (hsub hq)
            rw [Finset.mem_filter] at hℓ
            rw [← xAt_of_lt X ℓ.isLt]
            exact le_antisymm ((xAt_monotone hX hℓ.2 hjd).trans heq.symm.le)
              (xAt_monotone hX (Nat.zero_le ℓ.1) ℓ.isLt)
          have hsub1 : Q ⊆ {xAt X 0} := fun q hq ↦ Finset.mem_singleton.mpr (hall q hq)
          have hcard1 := Finset.card_le_card hsub1
          simp only [Finset.card_singleton, hcard] at hcard1
          omega
        have hsub_pair : ({xAt X 0, xAt X j} : Finset ℝ) ⊆ Q := by
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq
          · exact hx0
          · rw [Finset.mem_singleton.mp hq]; exact hxj
        have hQ_eq : ({xAt X 0, xAt X j} : Finset ℝ) = Q :=
          Finset.eq_of_subset_of_card_le hsub_pair (by rw [Finset.card_pair hne_0j, hcard])
        have hcost := asqMSE_prefix_insert_right hX (Nat.zero_le j) hjd
          (Finset.mem_singleton_self (xAt X 0)) (fun q hq ↦ by rw [Finset.mem_singleton.mp hq])
        have hpair : insert (xAt X j) ({xAt X 0} : Finset ℝ) = Q := by
          rw [← hQ_eq]; ext x; simp [or_comm]
        rw [hpair] at hcost
        have hzero : (∑ ℓ : Fin d, if ℓ.1 ≤ 0 then
            (upperQuant {xAt X 0} (X ℓ) - X ℓ) * (X ℓ - lowerQuant {xAt X 0} (X ℓ)) else 0) =
            0 := by
          refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
          split_ifs with hℓ
          · have hℓ_fin : ℓ = ⟨0, h0d⟩ := Fin.ext (show ℓ.1 = 0 by omega)
            have hX0 : X ℓ = xAt X 0 := by rw [hℓ_fin, xAt_of_lt X h0d]
            simp [hX0]
          · rfl
        rw [hzero, zero_add] at hcost
        exact (dpMSE_antitone_level X le_rfl hi j).trans (by rw [dpMSE_two, hcost])
      · have hi3 : 3 ≤ i := by omega
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        have hi'2 : 2 ≤ i' := by omega
        have hne_0j : xAt X 0 < xAt X j := by
          rcases lt_or_eq_of_le (xAt_monotone hX (Nat.zero_le j) hjd) with hlt | heq
          · exact hlt
          · have hsub1 : Q ⊆ {xAt X 0} := fun q hq ↦ by
              obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp (hsub hq)
              rw [Finset.mem_filter] at hℓ
              rw [Finset.mem_singleton, ← xAt_of_lt X ℓ.isLt]
              exact le_antisymm ((xAt_monotone hX hℓ.2 hjd).trans heq.symm.le)
                (xAt_monotone hX (Nat.zero_le ℓ.1) ℓ.isLt)
            have hcard1 := Finset.card_le_card hsub1
            simp only [Finset.card_singleton, hcard] at hcard1
            omega
        let Q_prev := Q.erase (xAt X j)
        have hQp_card : Q_prev.card = n := by rw [Finset.card_erase_of_mem hxj, hcard]; omega
        have hx0_p : xAt X 0 ∈ Q_prev := Finset.mem_erase.mpr ⟨hne_0j.ne, hx0⟩
        have hQp_ne : Q_prev.Nonempty := ⟨xAt X 0, hx0_p⟩
        let q_max := Q_prev.max' hQp_ne
        have hqmax_mem : q_max ∈ Q_prev := Finset.max'_mem Q_prev hQp_ne
        have hqmax_Q : q_max ∈ Q := Finset.erase_subset _ _ hqmax_mem
        have hqmax_lt : q_max < xAt X j := by
          have hmem := hsub hqmax_Q
          obtain ⟨ℓ, hℓ, hℓeq⟩ := Finset.mem_image.mp hmem
          rw [Finset.mem_filter] at hℓ
          have hle : q_max ≤ xAt X j := by
            rw [← hℓeq, ← xAt_of_lt X ℓ.isLt]
            exact xAt_monotone hX hℓ.2 hjd
          exact lt_of_le_of_ne hle (Finset.ne_of_mem_erase hqmax_mem)
        let Kset := Finset.univ.filter (fun ℓ : Fin d ↦ ℓ.1 ≤ j ∧ X ℓ = q_max)
        have hK_ne : Kset.Nonempty := by
          obtain ⟨ℓ, hℓ, hℓeq⟩ := Finset.mem_image.mp (hsub hqmax_Q)
          rw [Finset.mem_filter] at hℓ
          exact ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ.2, hℓeq⟩⟩
        let k_fin := Kset.max' hK_ne
        have hk_mem : k_fin ∈ Kset := Finset.max'_mem Kset hK_ne
        have hkj : k_fin.1 ≤ j := (Finset.mem_filter.mp hk_mem).2.1
        have hXk : X k_fin = q_max := (Finset.mem_filter.mp hk_mem).2.2
        have hxat_k : xAt X k_fin.1 = q_max := by rw [xAt_of_lt X k_fin.isLt, hXk]
        have hsub_p : Q_prev ⊆ (Finset.univ.filter (fun ℓ : Fin d ↦ ℓ.1 ≤ k_fin.1)).image X := by
          intro q hq
          have hqQ : q ∈ Q := Finset.erase_subset _ _ hq
          obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp (hsub hqQ)
          rw [Finset.mem_filter] at hℓ
          by_cases hle : ℓ.1 ≤ k_fin.1
          · exact Finset.mem_image.mpr ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, rfl⟩
          · have hlt : k_fin.1 < ℓ.1 := Nat.lt_of_not_ge hle
            have hq_le : X ℓ ≤ q_max := Finset.le_max' Q_prev _ hq
            have hk_le : q_max ≤ X ℓ := by rw [← hXk]; exact hX (Fin.mk_le_mk.mpr hlt.le)
            have heq : X ℓ = q_max := le_antisymm hq_le hk_le
            exact Finset.mem_image.mpr ⟨k_fin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩,
              hXk.trans heq.symm⟩
        have ih_p := ih i' k_fin.1 Q_prev hQp_card hi'2 k_fin.isLt hsub_p (by omega) hx0_p
          (hxat_k ▸ hqmax_mem)
        have hstep := dpMSE_le_of_step X hi'2 hkj
        have h_ins_eq : insert (xAt X j) Q_prev = Q := Finset.insert_erase hxj
        have hsplit := asqMSE_prefix_insert_right hX hkj hjd (hxat_k ▸ hqmax_mem)
          (fun q hq ↦ by rw [hxat_k]; exact Finset.le_max' Q_prev q hq)
        rw [h_ins_eq] at hsplit
        linarith

/-- Prefix covering predicate: every coordinate `X ℓ` in the prefix `ℓ ≤ j` is bracketed by
elements of `Q`. -/
def IsPrefixCoveringQ {d : ℕ} (Q : Finset ℝ) (X : EuclideanSpace ℝ (Fin d)) (j : ℕ) : Prop :=
  ∀ ℓ : Fin d, ℓ.1 ≤ j → (∃ q ∈ Q, q ≤ X ℓ) ∧ (∃ q ∈ Q, X ℓ ≤ q)

@[simp]
theorem isPrefixCoveringQ_iff {d : ℕ} {Q : Finset ℝ} {X : EuclideanSpace ℝ (Fin d)} {j : ℕ} :
    IsPrefixCoveringQ Q X j ↔
      ∀ ℓ : Fin d, ℓ.1 ≤ j → (∃ q ∈ Q, q ≤ X ℓ) ∧ (∃ q ∈ Q, X ℓ ≤ q) :=
  Iff.rfl

/-- Prefix ASQ MSE `∑_{ℓ ≤ j} (b_{X_ℓ} - X_ℓ)(X_ℓ - a_{X_ℓ})` on `X_j = ⟨x_0, ..., x_j⟩`. -/
noncomputable def prefixAsqMSE {d : ℕ} (Q : Finset ℝ) (X : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    ℝ :=
  ∑ ℓ : Fin d, if ℓ.1 ≤ j then
    (upperQuant Q (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q (X ℓ)) else 0

theorem prefixAsqMSE_def {d : ℕ} (Q : Finset ℝ) (X : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    prefixAsqMSE Q X j =
      ∑ ℓ : Fin d, if ℓ.1 ≤ j then
        (upperQuant Q (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q (X ℓ)) else 0 := by
  rfl

/-- **Prefix Subproblem Equivalence (`neurips_2024.tex` line 386)**: for sorted `X`, `2 ≤ i`, and
`j < d`, `dpMSE X i j` equals the infimum of `prefixAsqMSE Q X j` over all covering prefix
quantization sets `Q` with `Q.card ≤ i` and `xAt X j ∈ Q`. -/
theorem dpMSE_eq_prefix_sInf {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {i j : ℕ} (hi : 2 ≤ i) (hj : j < d) :
    dpMSE X i j = by
      classical
      exact sInf ((fun Q ↦ prefixAsqMSE Q X j) ''
        {Q : Finset ℝ | Q.card ≤ i ∧ xAt X j ∈ Q ∧ IsPrefixCoveringQ Q X j}) := by
  classical
  have hd : 0 < d := Nat.zero_lt_of_lt hj
  obtain ⟨Q_dp, hcard_dp, hx0_dp, hxj_dp, _, _, hsum_dp⟩ := dpMSE_attained_prefix hX i hi j hj
  have hcov_dp : IsPrefixCoveringQ Q_dp X j := fun ℓ hℓ ↦
    ⟨⟨xAt X 0, hx0_dp, by
        rw [← xAt_of_lt X ℓ.isLt]; exact xAt_monotone hX (Nat.zero_le ℓ.1) ℓ.isLt⟩,
      ⟨xAt X j, hxj_dp, by rw [← xAt_of_lt X ℓ.isLt]; exact xAt_monotone hX hℓ hj⟩⟩
  apply le_antisymm
  · refine le_csInf ⟨prefixAsqMSE Q_dp X j, Q_dp, ⟨hcard_dp, hxj_dp, hcov_dp⟩, rfl⟩ ?_
    rintro _ ⟨Q, ⟨hQc, _, hQcov⟩, rfl⟩
    let Y : EuclideanSpace ℝ (Fin (j + 1)) :=
      WithLp.toLp 2 (fun m : Fin (j + 1) ↦ X ⟨m.1, lt_of_le_of_lt (Nat.le_of_lt_succ m.isLt) hj⟩)
    have hcovY : IsCoveringQ Q Y := isCoveringQ_iff.mpr fun m ↦
      hQcov ⟨m.1, lt_of_le_of_lt (Nat.le_of_lt_succ m.isLt) hj⟩ (Nat.le_of_lt_succ m.isLt)
    have hmseY : ∀ R : Finset ℝ, asqMSE R Y = prefixAsqMSE R X j := fun R ↦ by
      have hY_if : asqMSE R Y = ∑ m : Fin (j + 1), if m.1 ≤ j then
          (upperQuant R (Y m) - Y m) * (Y m - lowerQuant R (Y m)) else 0 := by
        rw [asqMSE_def]
        exact Finset.sum_congr rfl fun m _ ↦ by simp [Nat.le_of_lt_succ m.isLt]
      rw [hY_if, prefixAsqMSE_def,
        pref_filter_eq_Iic _ (Nat.lt_succ_self j), pref_filter_eq_Iic _ hj]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmj : m ≤ j := Finset.mem_Iic.mp hm
      have hmj1 : m < j + 1 := Nat.lt_succ_of_le hmj
      have hmd : m < d := lt_of_le_of_lt hmj hj
      simp [hmj1, hmd, Y]
    obtain ⟨Q_sub, hsubY, hcard_sub, hcov_sub, hle_sub⟩ := exists_subset_covering_le_mse Y hcovY
    have hsub_img : Q_sub ⊆ (Finset.univ.filter (fun ℓ : Fin d ↦ ℓ.1 ≤ j)).image X := by
      intro q hq
      obtain ⟨m, rfl⟩ := mem_coordSet_iff.mp (hsubY hq)
      exact Finset.mem_image.mpr ⟨⟨m.1, lt_of_le_of_lt (Nat.le_of_lt_succ m.isLt) hj⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ m.isLt⟩, rfl⟩
    have hx0_sub : xAt X 0 ∈ Q_sub := by
      obtain ⟨q, hq, hq0⟩ := (isCoveringQ_iff.mp hcov_sub ⟨0, Nat.succ_pos j⟩).1
      obtain ⟨m, rfl⟩ := mem_coordSet_iff.mp (hsubY hq)
      have h0m : Y ⟨0, Nat.succ_pos j⟩ ≤ Y m := hX (Fin.mk_le_mk.mpr (Nat.zero_le m.1))
      have heq : Y m = xAt X 0 := by rw [xAt_of_lt X hd]; exact le_antisymm hq0 h0m
      rwa [← heq]
    have hxj_sub : xAt X j ∈ Q_sub := by
      obtain ⟨q, hq, hqj⟩ := (isCoveringQ_iff.mp hcov_sub ⟨j, Nat.lt_succ_self j⟩).2
      obtain ⟨m, rfl⟩ := mem_coordSet_iff.mp (hsubY hq)
      have hmj : Y m ≤ Y ⟨j, Nat.lt_succ_self j⟩ :=
        hX (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ m.isLt))
      have heq : Y m = xAt X j := by rw [xAt_of_lt X hj]; exact le_antisymm hmj hqj
      rwa [← heq]
    have hdp := dpMSE_le_prefix_mse hX Q_sub.card i j Q_sub rfl hi hj hsub_img
      (hcard_sub.trans hQc) hx0_sub hxj_sub
    rw [← prefixAsqMSE_def, ← hmseY Q_sub] at hdp
    exact hdp.trans (hle_sub.trans_eq (hmseY Q))
  · have hbdd : BddBelow ((fun Q ↦ prefixAsqMSE Q X j) ''
        {Q : Finset ℝ | Q.card ≤ i ∧ xAt X j ∈ Q ∧ IsPrefixCoveringQ Q X j}) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨Q, ⟨_, _, hQcov⟩, rfl⟩
      dsimp only
      rw [prefixAsqMSE_def]
      refine Finset.sum_nonneg fun ℓ _ ↦ ?_
      split_ifs with hℓ
      · exact mul_nonneg (sub_nonneg.mpr (le_upperQuant (hQcov ℓ hℓ).2))
          (sub_nonneg.mpr (lowerQuant_le (hQcov ℓ hℓ).1))
      · exact le_rfl
    exact (csInf_le hbdd ⟨Q_dp, ⟨hcard_dp, hxj_dp, hcov_dp⟩, rfl⟩).trans_eq
      (by dsimp only; rw [prefixAsqMSE_def, hsum_dp])

/-- **Optimality Equivalence of the Exact Dynamic Program**: for any nonempty sorted vector `X`
and `2 ≤ s`, `dpMSE X s (d - 1) = optMSE X s`. -/
theorem dpMSE_eq_optMSE {d : ℕ} (hd : 0 < d) {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {s : ℕ} (hs : 2 ≤ s) :
    dpMSE X s (d - 1) = optMSE X s := by
  have hd1 : d - 1 < d := Nat.sub_lt hd Nat.one_pos
  obtain ⟨Q_dp, hcard_dp, hx0_dp, hxd_dp, _, _, hsum_dp⟩ :=
    dpMSE_attained_prefix hX s hs (d - 1) hd1
  have hcov_dp : IsCoveringQ Q_dp X := isCoveringQ_iff.mpr fun ℓ ↦ by
    have hℓ_le : ℓ.1 ≤ d - 1 := Nat.le_pred_of_lt ℓ.isLt
    refine ⟨⟨xAt X 0, hx0_dp, ?_⟩, ⟨xAt X (d - 1), hxd_dp, ?_⟩⟩
    · rw [← xAt_of_lt X ℓ.isLt]; exact xAt_monotone hX (Nat.zero_le ℓ.1) ℓ.isLt
    · rw [← xAt_of_lt X ℓ.isLt]; exact xAt_monotone hX hℓ_le hd1
  have h_sum_eq_mse :
      (∑ ℓ : Fin d, if ℓ.1 ≤ d - 1 then
        (upperQuant Q_dp (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q_dp (X ℓ)) else 0) =
        asqMSE Q_dp X := by
    rw [asqMSE_def]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hℓ_le : ℓ.1 ≤ d - 1 := Nat.le_pred_of_lt ℓ.isLt
    simp [hℓ_le]
  have hopt_le : optMSE X s ≤ dpMSE X s (d - 1) := by
    rw [← hsum_dp, h_sum_eq_mse]
    exact optMSE_le hcard_dp hcov_dp
  obtain ⟨Q_opt, hsub_opt, hcard_opt, hcov_opt, hmse_opt⟩ := exists_optimal_subset hd X hs
  have hQopt_sub : Q_opt ⊆ (Finset.univ.filter (fun ℓ : Fin d ↦ ℓ.1 ≤ d - 1)).image X := by
    intro q hq
    obtain ⟨ℓ, hℓ⟩ := mem_coordSet_iff.mp (hsub_opt hq)
    exact Finset.mem_image.mpr
      ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_pred_of_lt ℓ.isLt⟩, hℓ⟩
  have hx0_opt : xAt X 0 ∈ Q_opt := by
    obtain ⟨q, hq, hqx⟩ := (isCoveringQ_iff.mp hcov_opt ⟨0, hd⟩).1
    obtain ⟨ℓ, rfl⟩ := mem_coordSet_iff.mp (hsub_opt hq)
    have h0ℓ : X ⟨0, hd⟩ ≤ X ℓ := hX (Fin.mk_le_mk.mpr (Nat.zero_le ℓ.1))
    have heq : X ℓ = xAt X 0 := by rw [xAt_of_lt X hd]; exact le_antisymm hqx h0ℓ
    rwa [← heq]
  have hxd_opt : xAt X (d - 1) ∈ Q_opt := by
    obtain ⟨q, hq, hxq⟩ := (isCoveringQ_iff.mp hcov_opt ⟨d - 1, hd1⟩).2
    obtain ⟨ℓ, rfl⟩ := mem_coordSet_iff.mp (hsub_opt hq)
    have hℓd : X ℓ ≤ X ⟨d - 1, hd1⟩ := hX (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt ℓ.isLt))
    have heq : X ℓ = xAt X (d - 1) := by rw [xAt_of_lt X hd1]; exact le_antisymm hℓd hxq
    rwa [← heq]
  have hdp_le : dpMSE X s (d - 1) ≤ optMSE X s := by
    rw [← hmse_opt]
    have hdp := dpMSE_le_prefix_mse hX Q_opt.card s (d - 1) Q_opt rfl hs hd1 hQopt_sub
      hcard_opt hx0_opt hxd_opt
    have h_eq : (∑ ℓ : Fin d, if ℓ.1 ≤ d - 1 then
        (upperQuant Q_opt (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q_opt (X ℓ)) else 0) =
        asqMSE Q_opt X := by
      rw [asqMSE_def]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hℓ_le : ℓ.1 ≤ d - 1 := Nat.le_pred_of_lt ℓ.isLt
      simp [hℓ_le]
    rwa [h_eq] at hdp
  exact le_antisymm hdp_le hopt_le

/-- Optimal predecessor index `k ∈ [0, j]` chosen in a baseline DP step `dpMSE X (i + 1) j`. -/
noncomputable def dpStepMin {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (i j : ℕ) : ℕ :=
  (Finset.exists_mem_eq_inf' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le j⟩⟩
    (fun k ↦ dpMSE X i k + intervalCost X k j)).choose

theorem dpStepMin_spec {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {i : ℕ} (hi : 2 ≤ i) (j : ℕ) :
    dpStepMin X i j ≤ j ∧
      dpMSE X (i + 1) j = dpMSE X i (dpStepMin X i j) + intervalCost X (dpStepMin X i j) j := by
  have hspec := (Finset.exists_mem_eq_inf' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le j⟩⟩
    (fun k ↦ dpMSE X i k + intervalCost X k j)).choose_spec
  have hmem : dpStepMin X i j ∈ Finset.Icc 0 j := hspec.1
  have heq : (Finset.Icc 0 j).inf' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le j⟩⟩
      (fun k ↦ dpMSE X i k + intervalCost X k j) =
      dpMSE X i (dpStepMin X i j) + intervalCost X (dpStepMin X i j) j := hspec.2
  exact ⟨(Finset.mem_Icc.mp hmem).2, by rw [dpMSE_succ_eq_inf' X hi j, heq]⟩

/-- Baseline DP traceback constructing the optimal quantization set `Q` for `s` levels ending
at index `j`. -/
noncomputable def basicDPTrace {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) : ℕ → ℕ → Finset ℝ
  | 0, _ => ∅
  | 1, j => {xAt X j}
  | 2, j => {xAt X 0, xAt X j}
  | i + 1, j =>
    let k := dpStepMin X i j
    insert (xAt X j) (basicDPTrace X i k)

theorem basicDPTrace_succ {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {i : ℕ} (hi : 2 ≤ i)
    (j : ℕ) :
    basicDPTrace X (i + 1) j = insert (xAt X j) (basicDPTrace X i (dpStepMin X i j)) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
  rfl

theorem basicDPTrace_card_le {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) :
    ∀ (s j : ℕ), 2 ≤ s → (basicDPTrace X s j).card ≤ s := by
  intro s j hs
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩
  clear hs
  induction m generalizing j with
  | zero =>
    change ({xAt X 0, xAt X j} : Finset ℝ).card ≤ 2
    exact (Finset.card_insert_le _ _).trans (by simp)
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, basicDPTrace_succ X (by omega : 2 ≤ m + 2)]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih _))

/-- Correctness of baseline DP traceback: for sorted `X`, `0 < d`, `2 ≤ s`, `basicDPTrace`
produces a covering subset of `coordSet X` of size `≤ s` attaining `optMSE X s`. -/
theorem basicDPTrace_correct {d : ℕ} (hd : 0 < d) {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {s : ℕ} (hs : 2 ≤ s) :
    basicDPTrace X s (d - 1) ⊆ coordSet X ∧
      (basicDPTrace X s (d - 1)).card ≤ s ∧
      IsCoveringQ (basicDPTrace X s (d - 1)) X ∧
      asqMSE (basicDPTrace X s (d - 1)) X = optMSE X s := by
  have hd1 : d - 1 < d := Nat.sub_lt hd Nat.one_pos
  have h_inv : ∀ (i : ℕ), 2 ≤ i → ∀ (j : ℕ), j < d →
      basicDPTrace X i j ⊆ coordSet X ∧
        xAt X 0 ∈ basicDPTrace X i j ∧ xAt X j ∈ basicDPTrace X i j ∧
        (∀ q ∈ basicDPTrace X i j, q ≤ xAt X j) ∧
        (∑ ℓ : Fin d, if ℓ.1 ≤ j then
          (upperQuant (basicDPTrace X i j) (X ℓ) - X ℓ) *
            (X ℓ - lowerQuant (basicDPTrace X i j) (X ℓ)) else 0) = dpMSE X i j := by
    intro i hi
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
    clear hi
    induction m with
    | zero =>
      intro j hj
      have hsub : ({xAt X 0, xAt X j} : Finset ℝ) ⊆ coordSet X := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · rw [xAt_of_lt X hd]; exact mem_coordSet_iff.mpr ⟨_, rfl⟩
        · rw [Finset.mem_singleton.mp hq, xAt_of_lt X hj]; exact mem_coordSet_iff.mpr ⟨_, rfl⟩
      have h0 := asqMSE_prefix_insert_right hX (Nat.zero_le j) hj
        (Finset.mem_singleton_self (xAt X 0)) (fun q hq ↦ by rw [Finset.mem_singleton.mp hq])
      have hpair : insert (xAt X j) ({xAt X 0} : Finset ℝ) = {xAt X 0, xAt X j} := by
        ext x; simp [or_comm]
      rw [hpair] at h0
      have hzero : (∑ ℓ : Fin d, if ℓ.1 ≤ 0 then
          (upperQuant {xAt X 0} (X ℓ) - X ℓ) * (X ℓ - lowerQuant {xAt X 0} (X ℓ)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
        split_ifs with hℓ
        · have hℓ_fin : ℓ = ⟨0, hd⟩ := Fin.ext (show ℓ.1 = 0 by omega)
          have hX0 : X ℓ = xAt X 0 := by rw [hℓ_fin, xAt_of_lt X hd]
          simp [hX0]
        · rfl
      rw [hzero, zero_add] at h0
      refine ⟨hsub, Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact xAt_monotone hX (Nat.zero_le j) hj
        · rw [Finset.mem_singleton.mp hq]
      · exact h0
    | succ m ih =>
      intro j hj
      obtain ⟨hkj, hdp⟩ := dpStepMin_spec X (by omega : 2 ≤ m + 2) j
      have hkd : dpStepMin X (m + 2) j < d := lt_of_le_of_lt hkj hj
      obtain ⟨hsub_k, hx0_k, hxk_k, hle_k, hsum_k⟩ := ih (dpStepMin X (m + 2) j) hkd
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, basicDPTrace_succ X (by omega : 2 ≤ m + 2)]
      refine ⟨?_, Finset.mem_insert_of_mem hx0_k, Finset.mem_insert_self _ _, ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · rw [xAt_of_lt X hj]; exact mem_coordSet_iff.mpr ⟨_, rfl⟩
        · exact hsub_k hq
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact le_rfl
        · exact (hle_k q hq).trans (xAt_monotone hX hkj hj)
      · rw [asqMSE_prefix_insert_right hX hkj hj hxk_k hle_k, hsum_k, ← hdp]
  obtain ⟨hsub, hx0, hxd, _, hsum⟩ := h_inv s hs (d - 1) hd1
  have hcov : IsCoveringQ (basicDPTrace X s (d - 1)) X := isCoveringQ_iff.mpr fun ℓ ↦ by
    refine ⟨⟨xAt X 0, hx0, ?_⟩, ⟨xAt X (d - 1), hxd, ?_⟩⟩
    · rw [← xAt_of_lt X ℓ.isLt]; exact xAt_monotone hX (Nat.zero_le ℓ.1) ℓ.isLt
    · rw [← xAt_of_lt X ℓ.isLt]; exact xAt_monotone hX (Nat.le_pred_of_lt ℓ.isLt) hd1
  have h_eq :
      (∑ ℓ : Fin d, if ℓ.1 ≤ d - 1 then
        (upperQuant (basicDPTrace X s (d - 1)) (X ℓ) - X ℓ) *
          (X ℓ - lowerQuant (basicDPTrace X s (d - 1)) (X ℓ)) else 0) =
        asqMSE (basicDPTrace X s (d - 1)) X := by
    rw [asqMSE_def]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hℓ_le : ℓ.1 ≤ d - 1 := Nat.le_pred_of_lt ℓ.isLt
    simp [hℓ_le]
  rw [h_eq, dpMSE_eq_optMSE hd hX hs] at hsum
  exact ⟨hsub, basicDPTrace_card_le X s (d - 1) hs, hcov, hsum⟩

end BasicDP

end Papers.arxiv_2402_03158

end

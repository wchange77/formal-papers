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

public import Papers.arxiv_2402_03158.ApproximateQuiver
public import Papers.arxiv_2402_03158.WeightedQuiver

import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Approximate QUIVER Algorithm on Uniform Discretization Grids

Formalizes the weighted generalization of Approximate QUIVER (`ApxQUIVER`) on arbitrary (possibly
unsorted) input vectors `X : EuclideanSpace ℝ (Fin d)` with nonnegative coordinate weights
`W : EuclideanSpace ℝ (Fin d)` (`0 ≤ W i`) over the uniform grid `gridSet X m`, including `O(d)`
ceiling-bucket preprocessing, the constant-time prefix-sum formula and quadrangle inequality for
`wGridCost`, `O(s * m)` SMAWK dynamic programming, unsorted additive approximation guarantees, and
unit-weight specialization, from `neurips_2024.tex`
(`arXiv:2402.03158v1`), under standard Lean axioms.

## Main declarations

* `wApxWeight`, `wApxSum`, `wApxSqSum`, `wApxBucketWeight`, `wApxBucketSum`, `wApxBucketSqSum`,
  `sum_wApxBucketWeight_eq_wApxWeight`, `sum_wApxBucketSum_eq_wApxSum`,
  `sum_wApxBucketSqSum_eq_wApxSqSum`, `wApxWeight_sub_eq_Ioc`, `wApxSum_sub_eq_Ioc`,
  `wApxSqSum_sub_eq_Ioc`: weighted grid cumulative moments and `O(d)` ceiling-bucket preprocessing.
* `wGridCost`, `wGridCost_self`, `wGridCost_nonneg`, `wGridCost_eq_Ioc`,
  `wGridCost_eq_prefix_formula`, `wGridCost_isQuadrangle`: weighted grid interval cost, repaired
  prefix-sum evaluation formula, and quadrangle inequality under `0 ≤ W i`.
* `wApxDP`, `wOptGridMSE`, `wApxDP_eq_wOptGridMSE`, `wApxRowMinima`, `wApxQuiverDP`, `wApxQuiverK`,
  `wApxQuiverTrace`, `wApxQuiverQueries`, `wApxQuiverDP_eq_wApxDP`, `wApxQuiverTrace_correct`,
  `wApxQuiverQueries_le`: weighted grid dynamic programming and SMAWK `24 * (m + 1) * (s - 2)`
  query bound.
* `wApxQuiver_mse_le`, `wApxQuiverTrace_mse_le`, `wApxQuiver_mse_le_of_monotone`: weighted additive
  approximation guarantees comparing `2s - 2` grid quantization values to `weightedOptMSE X W s`.
* `wGridCost_unit`, `wApxDP_unit`, `wApxQuiverDP_unit`, `wApxQuiverTrace_two_unit`,
  `wApxQuiverTrace_unit`: specialization to unweighted `ApxQUIVER` on unit weights.

## Source correspondence

Corresponds to `neurips_2024.tex` (`arXiv:2402.03158v1`), §8
(lines 1155–1156, 1169–1172) and Appendix K (`\label{app:weighted}`, lines 1865–1898), combining
Appendix K's weighted moment preprocessing with the uniform grid discretization and `ApxQUIVER`
dynamic program of §6 and Appendix E; the uncompiled `\ifalse ... \fi`
draft at lines 1899–1943 is excluded.

## Formalization Notes

Combines the repaired ceiling-bucket preprocessing (`apxBucketIdx`) and `0`-based grid DP base row
and index range of Appendix E (`neurips_2024.tex` lines 1402–1430) with the repaired signs in the
weighted prefix-sum cost formula of Appendix K (`neurips_2024.tex` lines 1889–1890):
`wGridCost_eq_prefix_formula` proves
`-(s_j s_k (α_j - α_k)) + (s_j + s_k)(β_j - β_k) - (γ_j - γ_k)`.
-/

public section

namespace Papers.arxiv_2402_03158

section WeightedBucketPreprocessing

/-- Cumulative weighted grid mass `α_ℓ = ∑_{X_i ≤ s_ℓ} W_i`. -/
noncomputable def wApxWeight {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m ℓ : ℕ) : ℝ :=
  ∑ i : Fin d, if X i ≤ gridPoint X m ℓ then W i else 0
theorem wApxWeight_def {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m ℓ : ℕ) :
    wApxWeight X W m ℓ = ∑ i : Fin d, if X i ≤ gridPoint X m ℓ then W i else 0 := by rfl

/-- Cumulative weighted grid first moment `β_ℓ = ∑_{X_i ≤ s_ℓ} W_i X_i`. -/
noncomputable def wApxSum {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m ℓ : ℕ) : ℝ :=
  ∑ i : Fin d, if X i ≤ gridPoint X m ℓ then W i * X i else 0
theorem wApxSum_def {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m ℓ : ℕ) :
    wApxSum X W m ℓ = ∑ i : Fin d, if X i ≤ gridPoint X m ℓ then W i * X i else 0 := by rfl

/-- Cumulative weighted grid second moment `γ_ℓ = ∑_{X_i ≤ s_ℓ} W_i X_i^2`. -/
noncomputable def wApxSqSum {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m ℓ : ℕ) : ℝ :=
  ∑ i : Fin d, if X i ≤ gridPoint X m ℓ then W i * X i ^ 2 else 0
theorem wApxSqSum_def {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m ℓ : ℕ) :
    wApxSqSum X W m ℓ = ∑ i : Fin d, if X i ≤ gridPoint X m ℓ then W i * X i ^ 2 else 0 := by rfl

/-- Per-bucket weight `A_r = ∑_{ℓ_{X_i} = r} W_i` under ceiling bucketing `apxBucketIdx`. -/
noncomputable def wApxBucketWeight {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m r : ℕ) : ℝ :=
  ∑ i : Fin d, if apxBucketIdx X m (X i) = r then W i else 0
theorem wApxBucketWeight_def {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m r : ℕ) :
    wApxBucketWeight X W m r = ∑ i : Fin d, if apxBucketIdx X m (X i) = r then W i else 0 := by rfl

/-- Per-bucket weighted first moment `B_r = ∑_{ℓ_{X_i} = r} W_i X_i`. -/
noncomputable def wApxBucketSum {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m r : ℕ) : ℝ :=
  ∑ i : Fin d, if apxBucketIdx X m (X i) = r then W i * X i else 0
theorem wApxBucketSum_def {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m r : ℕ) :
    wApxBucketSum X W m r = ∑ i : Fin d, if apxBucketIdx X m (X i) = r then W i * X i else 0 := by
  rfl

/-- Per-bucket weighted second moment `Γ_r = ∑_{ℓ_{X_i} = r} W_i X_i^2`. -/
noncomputable def wApxBucketSqSum {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m r : ℕ) : ℝ :=
  ∑ i : Fin d, if apxBucketIdx X m (X i) = r then W i * X i ^ 2 else 0
theorem wApxBucketSqSum_def {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m r : ℕ) :
    wApxBucketSqSum X W m r =
      ∑ i : Fin d, if apxBucketIdx X m (X i) = r then W i * X i ^ 2 else 0 := by rfl

private lemma sum_wApxBucket_eq_prefix {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {m : ℕ}
    (hm : 0 < m) (f : Fin d → ℝ) (ℓ : ℕ) :
    (∑ r ∈ Finset.Icc 0 ℓ, ∑ i : Fin d, if apxBucketIdx X m (X i) = r then f i else 0) =
      ∑ i : Fin d, if X i ≤ gridPoint X m ℓ then f i else 0 := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (∑ r ∈ Finset.Icc 0 ℓ, if apxBucketIdx X m (X i) = r then f i else 0) =
      ∑ r ∈ Finset.Icc 0 ℓ, if r = apxBucketIdx X m (X i) then f i else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by simp [eq_comm]
  rw [h1, Finset.sum_ite_eq']
  simp [apxBucketIdx_le_iff X hm (xMin_le_coord X i) (coord_le_xMax X i) ℓ]

/-- Cumulative sum of repaired bucket weights `0..ℓ` equals `wApxWeight X W m ℓ` (`0 < m`). -/
theorem sum_wApxBucketWeight_eq_wApxWeight {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) {m : ℕ}
    (hm : 0 < m) (ℓ : ℕ) :
    ∑ r ∈ Finset.Icc 0 ℓ, wApxBucketWeight X W m r = wApxWeight X W m ℓ := by
  simp only [wApxBucketWeight_def, wApxWeight_def]
  exact sum_wApxBucket_eq_prefix X hm (fun i ↦ W i) ℓ

/-- Cumulative sum of repaired bucket weighted sums `0..ℓ` equals `wApxSum X W m ℓ` (`0 < m`). -/
theorem sum_wApxBucketSum_eq_wApxSum {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) {m : ℕ}
    (hm : 0 < m) (ℓ : ℕ) :
    ∑ r ∈ Finset.Icc 0 ℓ, wApxBucketSum X W m r = wApxSum X W m ℓ := by
  simp only [wApxBucketSum_def, wApxSum_def]
  exact sum_wApxBucket_eq_prefix X hm (fun i ↦ W i * X i) ℓ

/-- Cumulative sum of repaired bucket weighted squared sums `0..ℓ` equals `wApxSqSum X W m ℓ`. -/
theorem sum_wApxBucketSqSum_eq_wApxSqSum {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) {m : ℕ}
    (hm : 0 < m) (ℓ : ℕ) :
    ∑ r ∈ Finset.Icc 0 ℓ, wApxBucketSqSum X W m r = wApxSqSum X W m ℓ := by
  simp only [wApxBucketSqSum_def, wApxSqSum_def]
  exact sum_wApxBucket_eq_prefix X hm (fun i ↦ W i * X i ^ 2) ℓ

private lemma wApx_sub_eq_Ioc {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ)
    (f : Fin d → ℝ) {k j : ℕ} (hkj : k ≤ j) :
    (∑ i : Fin d, if X i ≤ gridPoint X m j then f i else 0) -
        (∑ i : Fin d, if X i ≤ gridPoint X m k then f i else 0) =
      ∑ i : Fin d, if gridPoint X m k < X i ∧ X i ≤ gridPoint X m j then f i else 0 := by
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmono := gridPoint_mono X m hkj
  by_cases hk : X i ≤ gridPoint X m k <;> by_cases hj : X i ≤ gridPoint X m j
  · simp [hk, hj, not_lt.mpr hk]
  · exact False.elim (hj (hk.trans hmono))
  · simp [hk, hj, lt_of_not_ge hk]
  · simp [hk, hj, lt_of_not_ge hk]

/-- Difference `α_j - α_k = ∑_{s_k < X_i ≤ s_j} W_i` for `k ≤ j`. -/
theorem wApxWeight_sub_eq_Ioc {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m : ℕ) {k j : ℕ}
    (hkj : k ≤ j) : wApxWeight X W m j - wApxWeight X W m k =
      ∑ i : Fin d, if gridPoint X m k < X i ∧ X i ≤ gridPoint X m j then W i else 0 := by
  rw [wApxWeight_def, wApxWeight_def]; exact wApx_sub_eq_Ioc X m (fun i ↦ W i) hkj

/-- Difference `β_j - β_k = ∑_{s_k < X_i ≤ s_j} W_i X_i` for `k ≤ j`. -/
theorem wApxSum_sub_eq_Ioc {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m : ℕ) {k j : ℕ}
    (hkj : k ≤ j) : wApxSum X W m j - wApxSum X W m k =
      ∑ i : Fin d, if gridPoint X m k < X i ∧ X i ≤ gridPoint X m j then W i * X i else 0 := by
  rw [wApxSum_def, wApxSum_def]; exact wApx_sub_eq_Ioc X m (fun i ↦ W i * X i) hkj

/-- Difference `γ_j - γ_k = ∑_{s_k < X_i ≤ s_j} W_i X_i^2` for `k ≤ j`. -/
theorem wApxSqSum_sub_eq_Ioc {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m : ℕ) {k j : ℕ}
    (hkj : k ≤ j) : wApxSqSum X W m j - wApxSqSum X W m k =
      ∑ i : Fin d, if gridPoint X m k < X i ∧ X i ≤ gridPoint X m j then
        W i * X i ^ 2 else 0 := by
  rw [wApxSqSum_def, wApxSqSum_def]; exact wApx_sub_eq_Ioc X m (fun i ↦ W i * X i ^ 2) hkj

end WeightedBucketPreprocessing

section WeightedGridCostAndQuadrangle

/-- Weighted grid interval variance `∑_{s_k ≤ X_i ≤ s_j} W_i (s_j - X_i)(X_i - s_k)`. -/
noncomputable def wGridCost {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m k j : ℕ) : ℝ :=
  ∑ i : Fin d, if gridPoint X m k ≤ X i ∧ X i ≤ gridPoint X m j then
    W i * (gridPoint X m j - X i) * (X i - gridPoint X m k) else 0
theorem wGridCost_def {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m k j : ℕ) :
    wGridCost X W m k j = ∑ i : Fin d, if gridPoint X m k ≤ X i ∧ X i ≤ gridPoint X m j then
      W i * (gridPoint X m j - X i) * (X i - gridPoint X m k) else 0 := by rfl

@[simp]
theorem wGridCost_self {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m j : ℕ) :
    wGridCost X W m j j = 0 := by
  rw [wGridCost_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  split_ifs with h; · rw [le_antisymm h.2 h.1]; ring
  · rfl

/-- Nonnegativity of `wGridCost X W m k j` for nonnegative coordinate weights `0 ≤ W i`. -/
theorem wGridCost_nonneg {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {W : EuclideanSpace ℝ (Fin d)}
    (hW : ∀ i : Fin d, 0 ≤ W i) (m k j : ℕ) : 0 ≤ wGridCost X W m k j := by
  rw [wGridCost_def]; refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs with h
  · exact mul_nonneg (mul_nonneg (hW i) (sub_nonneg.mpr h.2)) (sub_nonneg.mpr h.1)
  · exact le_rfl

/-- Half-open interval representation
`wGridCost X W m k j = ∑_{s_k < X_i ≤ s_j} W_i (s_j - X_i)(X_i - s_k)`. -/
theorem wGridCost_eq_Ioc {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m k j : ℕ) :
    wGridCost X W m k j = ∑ i : Fin d, if gridPoint X m k < X i ∧ X i ≤ gridPoint X m j then
      W i * (gridPoint X m j - X i) * (X i - gridPoint X m k) else 0 := by
  rw [wGridCost_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hlt : gridPoint X m k < X i ∧ X i ≤ gridPoint X m j
  · simp [hlt, hlt.1.le]
  · simp only [hlt, ↓reduceIte]; split_ifs with hle
    · rw [(eq_or_lt_of_le hle.1).resolve_right (fun h ↦ hlt ⟨h, hle.2⟩) |>.symm]; ring
    · rfl

/-- Repaired constant-time prefix-sum formula for `wGridCost X W m k j` (`k ≤ j`). -/
theorem wGridCost_eq_prefix_formula {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m : ℕ) {k j : ℕ}
    (hkj : k ≤ j) : wGridCost X W m k j =
      -(gridPoint X m j * gridPoint X m k * (wApxWeight X W m j - wApxWeight X W m k)) +
        (gridPoint X m j + gridPoint X m k) * (wApxSum X W m j - wApxSum X W m k) -
        (wApxSqSum X W m j - wApxSqSum X W m k) := by
  rw [wGridCost_eq_Ioc, wApxWeight_sub_eq_Ioc X W m hkj, wApxSum_sub_eq_Ioc X W m hkj,
    wApxSqSum_sub_eq_Ioc X W m hkj, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring

private lemma grid_pointwise_quad {x sa sb sc sk : ℝ}
    (hab : sa ≤ sb) (hbc : sb ≤ sc) (hck : sc ≤ sk) :
    (if sa ≤ x ∧ x ≤ sc then (sc - x) * (x - sa) else 0) +
        (if sb ≤ x ∧ x ≤ sk then (sk - x) * (x - sb) else 0) ≤
      (if sa ≤ x ∧ x ≤ sk then (sk - x) * (x - sa) else 0) +
        (if sb ≤ x ∧ x ≤ sc then (sc - x) * (x - sb) else 0) := by
  rcases lt_or_ge x sa with hxa | hax
  · simp [hxa.not_ge, show ¬ sb ≤ x by linarith]
  · rcases lt_or_ge sk x with hkx | hxk
    · simp [hkx.not_ge, show ¬ x ≤ sc by linarith]
    · rcases le_or_gt x sb with hxb | hbx
      · have h0 : ∀ v : ℝ, (if sb ≤ x ∧ x ≤ v then (v - x) * (x - sb) else 0) = 0 := fun v ↦ by
          split_ifs with h; · rw [le_antisymm hxb h.1]; ring
          · rfl
        rw [h0 sk, h0 sc]; simp only [hax, hxb.trans hbc, hxk, and_self, ↓reduceIte]; nlinarith
      · rcases le_or_gt sc x with hcx | hxc
        · have h0 : ∀ u : ℝ, (if u ≤ x ∧ x ≤ sc then (sc - x) * (x - u) else 0) = 0 := fun u ↦ by
            split_ifs with h; · rw [le_antisymm h.2 hcx]; ring
            · rfl
          rw [h0 sa, h0 sb]; simp only [hax, hbx.le, hxk, and_self, ↓reduceIte]; nlinarith
        · simp only [hax, hxc.le, hbx.le, hxk, and_self, ↓reduceIte]; nlinarith

/-- **Quadrangle Inequality for `wGridCost`**: holds on all `ℕ × ℕ` for any vector `X` whenever
all coordinate weights satisfy `0 ≤ W i`. -/
theorem wGridCost_isQuadrangle {d : ℕ} (X : EuclideanSpace ℝ (Fin d))
    {W : EuclideanSpace ℝ (Fin d)} (hW : ∀ i : Fin d, 0 ≤ W i) (m : ℕ) :
    Optimization.IsQuadrangle (wGridCost X W m) := by
  rw [Optimization.isQuadrangle_iff]; intro a b c k hab hbc hck
  simp only [wGridCost_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hfac : ∀ u v : ℝ,
      (if u ≤ X i ∧ X i ≤ v then W i * (v - X i) * (X i - u) else 0) =
        W i * (if u ≤ X i ∧ X i ≤ v then (v - X i) * (X i - u) else 0) := fun _ _ ↦ by
    split_ifs <;> ring
  rw [hfac, hfac, hfac, hfac, ← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (grid_pointwise_quad (gridPoint_mono X m hab)
    (gridPoint_mono X m hbc) (gridPoint_mono X m hck)) (hW i)

end WeightedGridCostAndQuadrangle

section WeightedApproximateDPAndSmawk

/-- Exact weighted dynamic programming table `wApxDP X W m i j` over `gridSet X m`. -/
noncomputable def wApxDP {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m : ℕ) : ℕ → ℕ → ℝ
  | 0, _ | 1, _ => 0
  | 2, j => wGridCost X W m 0 j
  | i + 1, j => (Finset.Icc 0 j).inf' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le j⟩⟩
      (fun k ↦ wApxDP X W m i k + wGridCost X W m k j)

@[simp]
theorem wApxDP_two {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m j : ℕ) :
    wApxDP X W m 2 j = wGridCost X W m 0 j := by rfl

theorem wApxDP_succ_eq_inf' {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m : ℕ) {i : ℕ}
    (hi : 2 ≤ i) (j : ℕ) : wApxDP X W m (i + 1) j =
      (Finset.Icc 0 j).inf' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le j⟩⟩
        (fun k ↦ wApxDP X W m i k + wGridCost X W m k j) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩; rfl

/-- Any transition `k ≤ j` upper-bounds `wApxDP X W m (i + 1) j` for `2 ≤ i`. -/
theorem wApxDP_le_of_step {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m : ℕ) {i : ℕ} (hi : 2 ≤ i)
    {k j : ℕ} (hkj : k ≤ j) : wApxDP X W m (i + 1) j ≤ wApxDP X W m i k + wGridCost X W m k j := by
  rw [wApxDP_succ_eq_inf' X W m hi j]
  exact Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨Nat.zero_le k, hkj⟩)

/-- `wApxDP` is monotonically non-increasing in the budget `i ≥ 2`. -/
theorem wApxDP_antitone_level {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m : ℕ) {i₁ i₂ : ℕ}
    (hi₁ : 2 ≤ i₁) (h12 : i₁ ≤ i₂) (j : ℕ) : wApxDP X W m i₂ j ≤ wApxDP X W m i₁ j := by
  induction h12 with
  | refl => exact le_rfl
  | @step r hr ih =>
    exact ((wApxDP_le_of_step X W m (hi₁.trans hr) le_rfl).trans (by simp)).trans ih

/-- Nonnegativity of `wApxDP X W m i j` for `0 ≤ W` and `2 ≤ i`. -/
theorem wApxDP_nonneg {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {W : EuclideanSpace ℝ (Fin d)}
    (hW : ∀ i : Fin d, 0 ≤ W i) (m : ℕ) {i : ℕ} (hi : 2 ≤ i) (j : ℕ) : 0 ≤ wApxDP X W m i j := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩; clear hi
  induction n generalizing j with
  | zero => rw [wApxDP_two]; exact wGridCost_nonneg X hW m 0 j
  | succ n ih =>
    rw [wApxDP_succ_eq_inf' X W m (by omega : 2 ≤ n + 2) j]
    exact (Finset.le_inf'_iff _ _).mpr fun k _ ↦ add_nonneg (ih k) (wGridCost_nonneg X hW m k j)

/-- Optimal weighted ASQ MSE over covering subsets `Q ⊆ gridSet X m` of cardinality at most `s`. -/
noncomputable def wOptGridMSE {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m s : ℕ) : ℝ := by
  classical
  exact sInf ((fun Q ↦ weightedAsqMSE Q X W) ''
    {Q : Finset ℝ | Q ⊆ gridSet X m ∧ Q.card ≤ s ∧ IsCoveringQ Q X})
theorem wOptGridMSE_def {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m s : ℕ) :
    wOptGridMSE X W m s = by
      classical
      exact sInf ((fun Q ↦ weightedAsqMSE Q X W) ''
        {Q : Finset ℝ | Q ⊆ gridSet X m ∧ Q.card ≤ s ∧ IsCoveringQ Q X}) := by rfl

/-- Any covering subset `Q ⊆ gridSet X m` with `Q.card ≤ s` upper-bounds `wOptGridMSE X W m s`
when `0 ≤ W i`. -/
theorem wOptGridMSE_le {d : ℕ} {X W : EuclideanSpace ℝ (Fin d)} (hW : ∀ i : Fin d, 0 ≤ W i)
    {m s : ℕ} {Q : Finset ℝ} (hsub : Q ⊆ gridSet X m) (hcard : Q.card ≤ s) (hQ : IsCoveringQ Q X) :
    wOptGridMSE X W m s ≤ weightedAsqMSE Q X W := by
  classical
  rw [wOptGridMSE_def]
  exact csInf_le ⟨0, fun _ ⟨_, ⟨_, _, hQ'⟩, h⟩ ↦ h ▸ weightedAsqMSE_nonneg hQ' hW⟩
    ⟨Q, ⟨hsub, hcard, hQ⟩, rfl⟩

/-- Row-minima indices computed by SMAWK for a weighted grid DP step over `0..m`. -/
noncomputable def wApxRowMinima {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m : ℕ)
    (dp : ℕ → ℝ) : List ℕ :=
  Optimization.smawkRowMinima (Optimization.dpMatrix dp (wGridCost X W m) 0)
    (Optimization.natRangeList 0 m) (Optimization.natRangeList 0 m)
theorem wApxRowMinima_def {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m : ℕ) (dp : ℕ → ℝ) :
    wApxRowMinima X W m dp =
      Optimization.smawkRowMinima (Optimization.dpMatrix dp (wGridCost X W m) 0)
        (Optimization.natRangeList 0 m) (Optimization.natRangeList 0 m) := by rfl

/-- SMAWK-accelerated weighted Approximate QUIVER DP table `wApxQuiverDP X W m i j`. -/
noncomputable def wApxQuiverDP {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m : ℕ) : ℕ → ℕ → ℝ
  | 0, _ | 1, _ => 0
  | 2, j => wGridCost X W m 0 j
  | i + 1, j =>
    let prev := wApxQuiverDP X W m i; let k := (wApxRowMinima X W m prev).getD j 0
    prev k + wGridCost X W m k j

@[simp]
theorem wApxQuiverDP_two {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m j : ℕ) :
    wApxQuiverDP X W m 2 j = wGridCost X W m 0 j := by rfl

/-- SMAWK-computed optimal predecessor index `K_{w,m}[i, j]` in weighted Approximate QUIVER. -/
noncomputable def wApxQuiverK {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m i j : ℕ) : ℕ :=
  (wApxRowMinima X W m (wApxQuiverDP X W m (i - 1))).getD j 0
theorem wApxQuiverK_def {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m i j : ℕ) :
    wApxQuiverK X W m i j = (wApxRowMinima X W m (wApxQuiverDP X W m (i - 1))).getD j 0 := by rfl

theorem wApxQuiverDP_succ {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m : ℕ) {i : ℕ}
    (hi : 2 ≤ i) (j : ℕ) : wApxQuiverDP X W m (i + 1) j =
      wApxQuiverDP X W m i (wApxQuiverK X W m (i + 1) j) +
        wGridCost X W m (wApxQuiverK X W m (i + 1) j) j := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩; rw [wApxQuiverK_def]; rfl

/-- SMAWK traceback reconstructing the weighted grid quantization set `Q ⊆ gridSet X m`. -/
noncomputable def wApxQuiverTrace {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    ℕ → ℕ → Finset ℝ
  | 0, _ => ∅
  | 1, j => {gridPoint X m j}
  | 2, j => {gridPoint X m 0, gridPoint X m j}
  | i + 1, j => insert (gridPoint X m j) (wApxQuiverTrace X W m i (wApxQuiverK X W m (i + 1) j))

theorem wApxQuiverTrace_two {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m j : ℕ) :
    wApxQuiverTrace X W m 2 j = {gridPoint X m 0, gridPoint X m j} := by rfl

theorem wApxQuiverTrace_succ {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m : ℕ) {i : ℕ}
    (hi : 2 ≤ i) (j : ℕ) : wApxQuiverTrace X W m (i + 1) j =
      insert (gridPoint X m j) (wApxQuiverTrace X W m i (wApxQuiverK X W m (i + 1) j)) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩; rfl

/-- Cardinality bound `(wApxQuiverTrace X W m s j).card ≤ s` for `2 ≤ s`. -/
theorem wApxQuiverTrace_card_le {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    ∀ (s j : ℕ), 2 ≤ s → (wApxQuiverTrace X W m s j).card ≤ s := by
  intro s j hs; obtain ⟨n, rfl⟩ : ∃ n, s = n + 2 := ⟨s - 2, by omega⟩; clear hs
  induction n generalizing j with
  | zero => rw [wApxQuiverTrace_two]; exact (Finset.card_insert_le _ _).trans (by simp)
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, wApxQuiverTrace_succ X W m (by omega : 2 ≤ n + 2)]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih _))

/-- Cumulative matrix-entry query count performed by SMAWK in `wApxQuiverDP X W m s m`. -/
noncomputable def wApxQuiverQueries {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m : ℕ) : ℕ → ℕ
  | 0 | 1 | 2 => 0
  | i + 1 => wApxQuiverQueries X W m i +
      Optimization.smawkQueries
        (Optimization.dpMatrix (wApxQuiverDP X W m i) (wGridCost X W m) 0)
        (Optimization.natRangeList 0 m) (Optimization.natRangeList 0 m)

theorem wApxQuiverQueries_succ {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m : ℕ) {i : ℕ}
    (hi : 2 ≤ i) : wApxQuiverQueries X W m (i + 1) = wApxQuiverQueries X W m i +
      Optimization.smawkQueries
        (Optimization.dpMatrix (wApxQuiverDP X W m i) (wGridCost X W m) 0)
        (Optimization.natRangeList 0 m) (Optimization.natRangeList 0 m) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩; rfl

private lemma wApxRowMinima_step_spec {d : ℕ} (X : EuclideanSpace ℝ (Fin d))
    {W : EuclideanSpace ℝ (Fin d)} (hW : ∀ i : Fin d, 0 ≤ W i) (m : ℕ) (dp : ℕ → ℝ)
    {j : ℕ} (hj : j ≤ m) :
    let k := (wApxRowMinima X W m dp).getD j 0
    k ≤ j ∧ dp k + wGridCost X W m k j =
      (Finset.Icc 0 j).inf' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le j⟩⟩
        (fun r ↦ dp r + wGridCost X W m r j) := by
  have hquad := wGridCost_isQuadrangle X hW m
  have hsm := Optimization.quadrangle_dp_step_eq_smawk hquad dp (Nat.zero_le m) j (Nat.zero_le j) hj
  dsimp only at hsm; rcases hsm with ⟨hk_range, _, hinf⟩
  have hlen : (wApxRowMinima X W m dp).length = m + 1 := by
    rw [wApxRowMinima_def, Optimization.smawkRowMinima_length
      (hquad.isTotallyMonotoneMin_dpMatrix dp 0) (Optimization.natRangeList_pairwise 0 m)
      (Optimization.natRangeList_pairwise 0 m) (Optimization.natRangeList_ne_nil (Nat.zero_le m)),
      Optimization.natRangeList_length]; omega
  have hidx : j < (wApxRowMinima X W m dp).length := by omega
  have hgetD : (wApxRowMinima X W m dp).getD j 0 = (wApxRowMinima X W m dp)[j]'hidx := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
  simp only [Nat.sub_zero, ← wApxRowMinima_def] at hinf hk_range
  change (wApxRowMinima X W m dp).getD j 0 ≤ j ∧ _; rw [hgetD]; exact ⟨hk_range.2, hinf⟩

/-- Exact step specification for `wApxQuiverK` (`0 ≤ W`, `2 ≤ i`, `j ≤ m`). -/
theorem wApxQuiverK_spec {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {W : EuclideanSpace ℝ (Fin d)}
    (hW : ∀ i : Fin d, 0 ≤ W i) (m : ℕ) {i j : ℕ} (hi : 2 ≤ i) (hj : j ≤ m) :
    wApxQuiverK X W m (i + 1) j ≤ j ∧ wApxQuiverDP X W m (i + 1) j =
      wApxQuiverDP X W m i (wApxQuiverK X W m (i + 1) j) +
        wGridCost X W m (wApxQuiverK X W m (i + 1) j) j := by
  rw [wApxQuiverDP_succ X W m hi j]
  have hk := wApxRowMinima_step_spec X hW m (wApxQuiverDP X W m i) hj
  rw [wApxQuiverK_def, show i + 1 - 1 = i by omega]; exact ⟨hk.1, rfl⟩

/-- **SMAWK Equivalence for Weighted Approximate QUIVER**: for `0 ≤ W`, all `s : ℕ`, and `j ≤ m`,
`wApxQuiverDP X W m s j` equals `wApxDP X W m s j`. -/
theorem wApxQuiverDP_eq_wApxDP {d : ℕ} (X : EuclideanSpace ℝ (Fin d))
    {W : EuclideanSpace ℝ (Fin d)} (hW : ∀ i : Fin d, 0 ≤ W i) (m : ℕ) :
    ∀ (s j : ℕ), j ≤ m → wApxQuiverDP X W m s j = wApxDP X W m s j
  | 0, _, _ | 1, _, _ | 2, _, _ => by rfl
  | i + 1, j, hj => by
    rcases lt_or_ge i 2 with hi_lt | hi_ge
    · interval_cases i <;> rfl
    · have hk := wApxRowMinima_step_spec X hW m (wApxQuiverDP X W m i) hj
      rw [wApxQuiverDP_succ X W m hi_ge j, wApxQuiverK_def, show i + 1 - 1 = i by omega, hk.2,
        wApxDP_succ_eq_inf' X W m hi_ge j]
      exact Finset.inf'_congr _ rfl fun r hr ↦ by
        rw [wApxQuiverDP_eq_wApxDP X hW m i r ((Finset.mem_Icc.mp hr).2.trans hj)]

private lemma isCoveringQ_of_wGrid_ends {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} {m : ℕ}
    (hm : 0 < m) {Q : Finset ℝ} (hx0 : gridPoint X m 0 ∈ Q) (hxm : gridPoint X m m ∈ Q) :
    IsCoveringQ Q X :=
  isCoveringQ_iff.mpr fun ℓ ↦
    ⟨⟨gridPoint X m 0, hx0, by rw [gridPoint_zero]; exact xMin_le_coord X ℓ⟩,
      ⟨gridPoint X m m, hxm, by rw [gridPoint_last X hm]; exact coord_le_xMax X ℓ⟩⟩

private lemma ends_mem_of_covering {d : ℕ} (hd : 0 < d) {X : EuclideanSpace ℝ (Fin d)}
    {Q : Finset ℝ} (hcov : IsCoveringQ Q X) (hbds : ∀ q ∈ Q, xMin X ≤ q ∧ q ≤ xMax X) :
    xMin X ∈ Q ∧ xMax X ∈ Q := by
  obtain ⟨i_lo, hi_lo⟩ := mem_coordSet_iff.mp (xMin_mem_coordSet hd X)
  obtain ⟨q_lo, hq_lo, hle⟩ := (isCoveringQ_iff.mp hcov i_lo).1
  obtain ⟨i_hi, hi_hi⟩ := mem_coordSet_iff.mp (xMax_mem_coordSet hd X)
  obtain ⟨q_hi, hq_hi, hge⟩ := (isCoveringQ_iff.mp hcov i_hi).2
  exact ⟨(le_antisymm (hi_lo ▸ hle) (hbds q_lo hq_lo).1) ▸ hq_lo,
    (le_antisymm (hbds q_hi hq_hi).2 (hi_hi ▸ hge)) ▸ hq_hi⟩

private lemma weightedAsqMSE_grid_prefix_insert_right {d : ℕ} (X W : EuclideanSpace ℝ (Fin d))
    (m : ℕ) {k j : ℕ} (hkj : k ≤ j) {Q : Finset ℝ} (hQ0 : gridPoint X m 0 ∈ Q)
    (hQk : gridPoint X m k ∈ Q) (hQ_le : ∀ q ∈ Q, q ≤ gridPoint X m k) :
    (∑ ℓ : Fin d, if X ℓ ≤ gridPoint X m j then
        W ℓ * (upperQuant (insert (gridPoint X m j) Q) (X ℓ) - X ℓ) *
          (X ℓ - lowerQuant (insert (gridPoint X m j) Q) (X ℓ)) else 0) =
      (∑ ℓ : Fin d, if X ℓ ≤ gridPoint X m k then
        W ℓ * (upperQuant Q (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q (X ℓ)) else 0) +
        wGridCost X W m k j := by
  have hsk_sj := gridPoint_mono X m hkj
  rw [wGridCost_eq_Ioc, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have h0x : gridPoint X m 0 ≤ X ℓ := by rw [gridPoint_zero]; exact xMin_le_coord X ℓ
  let Q' := insert (gridPoint X m j) Q
  by_cases hk : X ℓ ≤ gridPoint X m k <;> by_cases hj : X ℓ ≤ gridPoint X m j
  · simp only [hk, hj, not_lt.mpr hk, false_and, ↓reduceIte, add_zero]
    have hupp : upperQuant Q' (X ℓ) = upperQuant Q (X ℓ) := le_antisymm
      (upperQuant_le_upperQuant_of_subset (Finset.subset_insert _ _) ⟨_, hQk, hk⟩)
      (by
        have hne : ∃ r ∈ Q', X ℓ ≤ r := ⟨_, Finset.mem_insert_of_mem hQk, hk⟩
        rcases Finset.mem_insert.mp (upperQuant_mem hne) with h_eq | hmQ
        · rw [h_eq]; exact (upperQuant_le hQk hk).trans hsk_sj
        · exact upperQuant_le hmQ (le_upperQuant hne))
    rcases eq_or_lt_of_le hk with heq | hlt
    · rw [heq, lowerQuant_eq_self hQk, upperQuant_eq_self hQk,
        lowerQuant_eq_self (Finset.mem_insert_of_mem hQk),
        upperQuant_eq_self (Finset.mem_insert_of_mem hQk)]
    · have hlow : lowerQuant Q' (X ℓ) = lowerQuant Q (X ℓ) := le_antisymm
        (by
          have hne : ∃ r ∈ Q', r ≤ X ℓ := ⟨_, Finset.mem_insert_of_mem hQ0, h0x⟩
          rcases Finset.mem_insert.mp (lowerQuant_mem hne) with h_eq | hmQ
          · exact False.elim ((hlt.trans_le hsk_sj).not_ge (h_eq ▸ lowerQuant_le hne))
          · exact le_lowerQuant hmQ (lowerQuant_le hne))
        (lowerQuant_le_lowerQuant_of_subset (Finset.subset_insert _ _) ⟨_, hQ0, h0x⟩)
      rw [hlow, hupp]
  · exact False.elim (hj (hk.trans hsk_sj))
  · have hlt := lt_of_not_ge hk
    simp only [hk, hj, hlt, and_self, ↓reduceIte, zero_add]
    rcases eq_or_lt_of_le hj with heq | hltj
    · have hm : X ℓ ∈ Q' := heq ▸ Finset.mem_insert_self _ _
      rw [lowerQuant_eq_self hm, upperQuant_eq_self hm, heq]; ring
    · have hlow : lowerQuant Q' (X ℓ) = gridPoint X m k := le_antisymm
        (by
          have hne : ∃ r ∈ Q', r ≤ X ℓ := ⟨_, Finset.mem_insert_of_mem hQk, hlt.le⟩
          rcases Finset.mem_insert.mp (lowerQuant_mem hne) with h_eq | hmQ
          · exact False.elim (hltj.not_ge (h_eq ▸ lowerQuant_le hne))
          · exact hQ_le _ hmQ)
        (le_lowerQuant (Finset.mem_insert_of_mem hQk) hlt.le)
      have hupp : upperQuant Q' (X ℓ) = gridPoint X m j := le_antisymm
        (upperQuant_le (Finset.mem_insert_self _ _) hltj.le)
        (by
          have hne : ∃ r ∈ Q', X ℓ ≤ r := ⟨_, Finset.mem_insert_self _ _, hltj.le⟩
          rcases Finset.mem_insert.mp (upperQuant_mem hne) with h_eq | hmQ
          · exact h_eq.symm.le
          · exact False.elim (hlt.not_ge ((le_upperQuant hne).trans (hQ_le _ hmQ))))
      rw [hlow, hupp]
  · simp [hk, hj]

private lemma wGrid_pair_prefix_mse {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (m j : ℕ) :
    (∑ ℓ : Fin d, if X ℓ ≤ gridPoint X m j then
      W ℓ * (upperQuant {gridPoint X m 0, gridPoint X m j} (X ℓ) - X ℓ) *
        (X ℓ - lowerQuant {gridPoint X m 0, gridPoint X m j} (X ℓ)) else 0) =
      wGridCost X W m 0 j := by
  have h0 := weightedAsqMSE_grid_prefix_insert_right X W m (Nat.zero_le j)
    (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
    (fun q hq ↦ (Finset.mem_singleton.mp hq).le)
  have hp : insert (gridPoint X m j) ({gridPoint X m 0} : Finset ℝ) =
      {gridPoint X m 0, gridPoint X m j} := by ext x; simp [or_comm]
  have hb : (∑ ℓ : Fin d, if X ℓ ≤ gridPoint X m 0 then
      W ℓ * (upperQuant {gridPoint X m 0} (X ℓ) - X ℓ) *
        (X ℓ - lowerQuant {gridPoint X m 0} (X ℓ)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_; split_ifs with hℓ
    · simp [le_antisymm hℓ (by rw [gridPoint_zero]; exact xMin_le_coord X ℓ)]
    · rfl
  rwa [hp, hb, zero_add] at h0

private lemma weightedAsqMSE_eq_grid_prefix_m {d : ℕ} {X : EuclideanSpace ℝ (Fin d)}
    (W : EuclideanSpace ℝ (Fin d)) {m : ℕ} (hm : 0 < m) (Q : Finset ℝ) :
    (∑ ℓ : Fin d, if X ℓ ≤ gridPoint X m m then
        W ℓ * (upperQuant Q (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q (X ℓ)) else 0) =
      weightedAsqMSE Q X W := by
  rw [weightedAsqMSE_def]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp [show X ℓ ≤ gridPoint X m m by rw [gridPoint_last X hm]; exact coord_le_xMax X ℓ]

/-- **Correctness of Weighted Approximate QUIVER Traceback**: for `0 ≤ W`, `0 < m`, and `2 ≤ s`,
`wApxQuiverTrace X W m s m` is a covering subset of `gridSet X m` of cardinality `≤ s` attaining
`wApxQuiverDP X W m s m`. -/
theorem wApxQuiverTrace_correct {d : ℕ} (X : EuclideanSpace ℝ (Fin d))
    {W : EuclideanSpace ℝ (Fin d)} (hW : ∀ i : Fin d, 0 ≤ W i) {m s : ℕ}
    (hm : 0 < m) (hs : 2 ≤ s) :
    wApxQuiverTrace X W m s m ⊆ gridSet X m ∧
      (wApxQuiverTrace X W m s m).card ≤ s ∧
      IsCoveringQ (wApxQuiverTrace X W m s m) X ∧
      weightedAsqMSE (wApxQuiverTrace X W m s m) X W = wApxQuiverDP X W m s m := by
  have hinv : ∀ i, 2 ≤ i → ∀ j, j ≤ m → wApxQuiverTrace X W m i j ⊆ gridSet X m ∧
      gridPoint X m 0 ∈ wApxQuiverTrace X W m i j ∧
      gridPoint X m j ∈ wApxQuiverTrace X W m i j ∧
      (∀ q ∈ wApxQuiverTrace X W m i j, q ≤ gridPoint X m j) ∧
      (∑ ℓ : Fin d, if X ℓ ≤ gridPoint X m j then
        W ℓ * (upperQuant (wApxQuiverTrace X W m i j) (X ℓ) - X ℓ) *
          (X ℓ - lowerQuant (wApxQuiverTrace X W m i j) (X ℓ)) else 0) =
        wApxQuiverDP X W m i j := by
    intro i hi; obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩; clear hi
    induction n with
    | zero =>
      intro j hj; rw [wApxQuiverTrace_two, wApxQuiverDP_two]
      refine ⟨fun q hq ↦ ?_, Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), fun q hq ↦ ?_,
        wGrid_pair_prefix_mse X W m j⟩
      · rcases Finset.mem_insert.mp hq with rfl | hq
        · exact gridPoint_mem_gridSet X (Nat.zero_le m)
        · exact Finset.mem_singleton.mp hq ▸ gridPoint_mem_gridSet X hj
      · rcases Finset.mem_insert.mp hq with rfl | hq
        · exact gridPoint_mono X m (Nat.zero_le j)
        · exact (Finset.mem_singleton.mp hq).le
    | succ n ih =>
      intro j hj; obtain ⟨hkj, hdp⟩ := wApxQuiverK_spec X hW m (by omega : 2 ≤ n + 2) hj
      obtain ⟨hsub_k, hx0_k, hxk_k, hle_k, hsum_k⟩ :=
        ih (wApxQuiverK X W m (n + 3) j) (hkj.trans hj)
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, wApxQuiverTrace_succ X W m (by omega) j]
      refine ⟨fun q hq ↦ (Finset.mem_insert.mp hq).elim (fun h ↦ h ▸ gridPoint_mem_gridSet X hj)
        (hsub_k ·), Finset.mem_insert_of_mem hx0_k, Finset.mem_insert_self _ _, fun q hq ↦
          (Finset.mem_insert.mp hq).elim le_of_eq (fun h ↦ (hle_k q h).trans
            (gridPoint_mono X m hkj)), ?_⟩
      rw [weightedAsqMSE_grid_prefix_insert_right X W m hkj hx0_k hxk_k hle_k, hsum_k, ← hdp]
  obtain ⟨hsub, hx0, hxm, _, hsum⟩ := hinv s hs m le_rfl
  rw [weightedAsqMSE_eq_grid_prefix_m W hm] at hsum
  exact ⟨hsub, wApxQuiverTrace_card_le X W m s m hs, isCoveringQ_of_wGrid_ends hm hx0 hxm, hsum⟩

/-- **Weighted Grid DP Optimality Equivalence**: for `0 ≤ W`, `0 < m`, and `2 ≤ s`,
`wApxDP X W m s m` equals `wOptGridMSE X W m s`. -/
theorem wApxDP_eq_wOptGridMSE {d : ℕ} (X : EuclideanSpace ℝ (Fin d))
    {W : EuclideanSpace ℝ (Fin d)} (hW : ∀ i : Fin d, 0 ≤ W i) {m s : ℕ}
    (hm : 0 < m) (hs : 2 ≤ s) : wApxDP X W m s m = wOptGridMSE X W m s := by
  classical
  obtain ⟨hsub_tr, hcard_tr, hcov_tr, hmse_tr⟩ := wApxQuiverTrace_correct X hW hm hs
  rw [wApxQuiverDP_eq_wApxDP X hW m s m le_rfl] at hmse_tr
  refine le_antisymm ?_ (hmse_tr ▸ wOptGridMSE_le hW hsub_tr hcard_tr hcov_tr)
  have hrec : ∀ (n i j : ℕ) (Q : Finset ℝ), Q.card = n → 2 ≤ i → j ≤ m →
      Q ⊆ (Finset.Icc 0 j).image (gridPoint X m) → Q.card ≤ i → gridPoint X m 0 ∈ Q →
      gridPoint X m j ∈ Q → wApxDP X W m i j ≤ ∑ ℓ : Fin d, if X ℓ ≤ gridPoint X m j then
        W ℓ * (upperQuant Q (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q (X ℓ)) else 0 := by
    intro n; induction n with
    | zero => intro _ _ Q hc _ _ _ _ hx0 _; rw [Finset.card_eq_zero.mp hc] at hx0; simp at hx0
    | succ n ih =>
      intro i j Q hcard hi hjm hsub hci hx0 hxj
      rcases eq_or_lt_of_le (gridPoint_mono X m (Nat.zero_le j)) with h0j_eq | h0j_lt
      · have hcost0 : wGridCost X W m 0 j = 0 := by
          rw [wGridCost_def]; refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
          split_ifs with hℓ; · rw [le_antisymm (hℓ.2.trans h0j_eq.symm.le) hℓ.1, h0j_eq]; ring
          · rfl
        refine ((wApxDP_antitone_level X W m le_rfl hi j).trans_eq
          (by rw [wApxDP_two, hcost0])).trans (Finset.sum_nonneg fun ℓ _ ↦ ?_)
        split_ifs with hℓj
        · exact mul_nonneg (mul_nonneg (hW ℓ) (sub_nonneg.mpr (le_upperQuant ⟨_, hxj, hℓj⟩)))
            (sub_nonneg.mpr
              (lowerQuant_le ⟨_, hx0, by rw [gridPoint_zero]; exact xMin_le_coord X ℓ⟩))
        · exact le_rfl
      · let Qp := Q.erase (gridPoint X m j)
        have hQp_card : Qp.card = n := by rw [Finset.card_erase_of_mem hxj, hcard]; omega
        have hx0_p : gridPoint X m 0 ∈ Qp := Finset.mem_erase.mpr ⟨h0j_lt.ne, hx0⟩
        have hn_pos : 1 ≤ n := hQp_card ▸ Finset.card_pos.mpr ⟨_, hx0_p⟩
        by_cases hn1 : n = 1
        · have hQp_eq : ({gridPoint X m 0} : Finset ℝ) = Qp :=
            Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx0_p)
              (by rw [hQp_card, hn1, Finset.card_singleton])
          have hpair : ({gridPoint X m 0, gridPoint X m j} : Finset ℝ) = Q := by
            rw [← Finset.insert_erase hxj, show Q.erase (gridPoint X m j) = Qp from rfl, ← hQp_eq]
            ext x; simp [or_comm]
          exact (wApxDP_antitone_level X W m le_rfl hi j).trans
            (by rw [wApxDP_two, ← hpair, wGrid_pair_prefix_mse])
        · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
          have hi'2 : 2 ≤ i' := by omega
          have hstep_pos : 0 < gridStep X m := by
            by_contra hnot
            have h0 := le_antisymm (not_lt.mp hnot) (gridStep_nonneg X m)
            rw [gridPoint_zero, gridPoint_def, h0, mul_zero, add_zero] at h0j_lt
            exact lt_irrefl _ h0j_lt
          have hqm_mem : Qp.max' ⟨_, hx0_p⟩ ∈ Qp := Finset.max'_mem Qp _
          obtain ⟨k, hk_icc, hk_eq⟩ :=
            Finset.mem_image.mp (hsub (Finset.erase_subset _ _ hqm_mem))
          have hkj : k ≤ j := (Finset.mem_Icc.mp hk_icc).2
          have hsub_p : Qp ⊆ (Finset.Icc 0 k).image (gridPoint X m) := fun q hq ↦ by
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hsub (Finset.erase_subset _ _ hq))
            have hq_le : gridPoint X m r ≤ gridPoint X m k := hk_eq ▸ Finset.le_max' Qp _ hq
            have hrk : r ≤ k := by
              by_contra hrk_not; rw [gridPoint_def, gridPoint_def] at hq_le
              exact hq_le.not_gt (add_lt_add_right (mul_lt_mul_of_pos_right
                (Nat.cast_lt.mpr (Nat.lt_of_not_ge hrk_not)) hstep_pos) _)
            exact Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨Nat.zero_le r, hrk⟩, rfl⟩
          have ih_p := ih i' k Qp hQp_card hi'2 (hkj.trans hjm) hsub_p (by omega) hx0_p
            (hk_eq ▸ hqm_mem)
          have hsplit := weightedAsqMSE_grid_prefix_insert_right X W m hkj hx0_p (hk_eq ▸ hqm_mem)
            (fun q hq ↦ hk_eq ▸ Finset.le_max' Qp q hq)
          rw [Finset.insert_erase hxj] at hsplit
          linarith [wApxDP_le_of_step X W m hi'2 hkj]
  rw [wOptGridMSE_def]
  refine le_csInf ⟨_, wApxQuiverTrace X W m s m, ⟨hsub_tr, hcard_tr, hcov_tr⟩, rfl⟩ ?_
  rintro _ ⟨Q, ⟨hQ_sub, hQ_card, hQ_cov⟩, rfl⟩; dsimp only
  by_cases hd : 0 < d
  · have hbds : ∀ q ∈ Q, xMin X ≤ q ∧ q ≤ xMax X := fun q hq ↦ by
      obtain ⟨r, hr, rfl⟩ := mem_gridSet_iff.mp (hQ_sub hq)
      exact ⟨gridPoint_zero X m ▸ gridPoint_mono X m (Nat.zero_le r),
        gridPoint_last X hm ▸ gridPoint_mono X m hr⟩
    obtain ⟨hx0_Q, hxm_Q⟩ := ends_mem_of_covering hd hQ_cov hbds
    have hdp := hrec Q.card s m Q rfl hs le_rfl (by rwa [gridSet_def] at hQ_sub) hQ_card
      ((gridPoint_zero X m).symm ▸ hx0_Q) ((gridPoint_last X hm).symm ▸ hxm_Q)
    rwa [weightedAsqMSE_eq_grid_prefix_m W hm] at hdp
  · obtain rfl : d = 0 := by omega
    have hzero := le_antisymm
      ((wApxDP_antitone_level X W m le_rfl hs m).trans (by simp [wGridCost_def]))
      (wApxDP_nonneg X hW m hs m)
    simp [hzero, weightedAsqMSE_def]

/-- **Query Complexity of Weighted Approximate QUIVER**: for `0 ≤ W` and `2 ≤ s`, computing
`wApxQuiverDP X W m s m` performs at most `24 * (m + 1) * (s - 2)` matrix-entry queries via SMAWK
after `O(d)` bucket preprocessing. -/
theorem wApxQuiverQueries_le {d : ℕ} (X : EuclideanSpace ℝ (Fin d))
    {W : EuclideanSpace ℝ (Fin d)} (hW : ∀ i : Fin d, 0 ≤ W i) (m : ℕ) :
    ∀ {s : ℕ}, 2 ≤ s → wApxQuiverQueries X W m s ≤ 24 * (m + 1) * (s - 2) := by
  intro s hs; obtain ⟨n, rfl⟩ : ∃ n, s = n + 2 := ⟨s - 2, by omega⟩; clear hs
  induction n with
  | zero => simp [wApxQuiverQueries]
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, wApxQuiverQueries_succ X W m (by omega : 2 ≤ n + 2)]
    have hsq := Optimization.smawkQueries_le
      ((wGridCost_isQuadrangle X hW m).isTotallyMonotoneMin_dpMatrix (wApxQuiverDP X W m (n + 2)) 0)
      (Optimization.natRangeList_pairwise 0 m) (Optimization.natRangeList_pairwise 0 m)
      (Optimization.natRangeList_ne_nil (Nat.zero_le m))
    rw [Optimization.natRangeList_length, show m + 1 - 0 = m + 1 by omega] at hsq
    rw [show n + 2 - 2 = n by omega] at ih
    rw [show n + 2 + 1 - 2 = n + 1 by omega, mul_add, mul_one]; omega

end WeightedApproximateDPAndSmawk

section WeightedApproximationGuarantee

/-- **Weighted Approximation Guarantee**: for any (possibly unsorted) `X`, nonnegative weights
`0 ≤ W i`, `0 < m`, and `2 ≤ s`, weighted Approximate QUIVER with `2s - 2` grid quantization
values achieves weighted MSE within
`(∑ i, W i) * (xMax X - xMin X)^2 / (4m^2) ≤ (∑ i, W i) * ‖X‖^2 / (2m^2)` of
`weightedOptMSE X W s`. -/
theorem wApxQuiver_mse_le {d : ℕ} (X : EuclideanSpace ℝ (Fin d))
    {W : EuclideanSpace ℝ (Fin d)} (hW : ∀ i : Fin d, 0 ≤ W i) {m s : ℕ}
    (hm : 0 < m) (hs : 2 ≤ s) :
    wApxQuiverDP X W m (2 * s - 2) m ≤
        weightedOptMSE X W s +
          (∑ i : Fin d, W i) * (xMax X - xMin X) ^ 2 / (4 * (m : ℝ) ^ 2) ∧
      weightedOptMSE X W s +
          (∑ i : Fin d, W i) * (xMax X - xMin X) ^ 2 / (4 * (m : ℝ) ^ 2) ≤
        weightedOptMSE X W s + (∑ i : Fin d, W i) * ‖X‖ ^ 2 / (2 * (m : ℝ) ^ 2) := by
  classical
  have hcard_pos : 2 ≤ 2 * s - 2 := by omega
  have hsumW_nn : 0 ≤ ∑ i : Fin d, W i := Finset.sum_nonneg fun i _ ↦ hW i
  by_cases hd : 0 < d
  · obtain ⟨Q_opt, hsub_opt, hcard_opt, hcov_opt, hmse_opt⟩ :=
      exists_weighted_optimal_subset hd X W hW hs
    let Qt := Q_opt.image (lowerQuant (gridSet X m)) ∪ Q_opt.image (upperQuant (gridSet X m))
    have hmin_gs : xMin X ∈ gridSet X m :=
      gridPoint_zero X m ▸ gridPoint_mem_gridSet X (Nat.zero_le m)
    have hmax_gs : xMax X ∈ gridSet X m := gridPoint_last X hm ▸ gridPoint_mem_gridSet X le_rfl
    have hq_bds : ∀ q ∈ Q_opt, xMin X ≤ q ∧ q ≤ xMax X := fun q hq ↦ by
      obtain ⟨i, rfl⟩ := mem_coordSet_iff.mp (hsub_opt hq)
      exact ⟨xMin_le_coord X i, coord_le_xMax X i⟩
    refine ⟨?_, ?_⟩
    · by_cases hxmm : xMin X = xMax X
      · have h0 : wApxQuiverDP X W m (2 * s - 2) m = 0 := by
          rw [wApxQuiverDP_eq_wApxDP X hW m _ m le_rfl]
          refine le_antisymm ((wApxDP_antitone_level X W m le_rfl hcard_pos m).trans_eq ?_)
            (wApxDP_nonneg X hW m hcard_pos m)
          rw [wApxDP_two, wGridCost_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
          split_ifs with h
          · have heq := le_antisymm ((coord_le_xMax X i).trans hxmm.symm.le) (xMin_le_coord X i)
            rw [gridPoint_last X hm, gridPoint_zero, ← hxmm, heq]; ring
          · rfl
        have hpos : 0 ≤ weightedOptMSE X W s +
            (∑ i : Fin d, W i) * (xMax X - xMin X) ^ 2 / (4 * (m : ℝ) ^ 2) := by
          rw [← hmse_opt]
          exact add_nonneg (weightedAsqMSE_nonneg hcov_opt hW)
            (div_nonneg (mul_nonneg hsumW_nn (sq_nonneg _)) (by positivity))
        linarith
      · obtain ⟨hmin_Q, hmax_Q⟩ := ends_mem_of_covering hd hcov_opt hq_bds
        have hsub_t : Qt ⊆ gridSet X m := fun r hr ↦ by
          rcases Finset.mem_union.mp hr with hr | hr <;>
            · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
              first
              | exact lowerQuant_mem ⟨_, hmin_gs, (hq_bds q hq).1⟩
              | exact upperQuant_mem ⟨_, hmax_gs, (hq_bds q hq).2⟩
        have hcov_t : IsCoveringQ Qt X := isCoveringQ_of_wGrid_ends hm
          (by rw [gridPoint_zero, ← lowerQuant_eq_self hmin_gs]
              exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hmin_Q))
          (by rw [gridPoint_last X hm, ← upperQuant_eq_self hmax_gs]
              exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmax_Q))
        have hcard_t : Qt.card ≤ 2 * s - 2 := by
          let Qm := (Q_opt.erase (xMin X)).erase (xMax X)
          have h1 : Qm.card + 1 = (Q_opt.erase (xMin X)).card :=
            Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨Ne.symm hxmm, hmax_Q⟩)
          have h2 : (Q_opt.erase (xMin X)).card + 1 = Q_opt.card :=
            Finset.card_erase_add_one hmin_Q
          have hct : Qt ⊆ {xMin X, xMax X} ∪
              Qm.image (lowerQuant (gridSet X m)) ∪ Qm.image (upperQuant (gridSet X m)) := by
            intro r hr; rcases Finset.mem_union.mp hr with hr | hr <;>
              · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
                by_cases hq1 : q = xMin X
                · subst hq1; simp [lowerQuant_eq_self hmin_gs, upperQuant_eq_self hmin_gs]
                · by_cases hq2 : q = xMax X
                  · subst hq2; simp [lowerQuant_eq_self hmax_gs, upperQuant_eq_self hmax_gs]
                  · have hqm : q ∈ Qm :=
                      Finset.mem_erase.mpr ⟨hq2, Finset.mem_erase.mpr ⟨hq1, hq⟩⟩
                    first
                    | exact Finset.mem_union_left _
                        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hqm))
                    | exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hqm)
          have hp : ({xMin X, xMax X} : Finset ℝ).card ≤ 2 :=
            (Finset.card_insert_le _ _).trans (by simp)
          have hc1 : (Qm.image (lowerQuant (gridSet X m))).card ≤ Qm.card := Finset.card_image_le
          have hc2 : (Qm.image (upperQuant (gridSet X m))).card ≤ Qm.card := Finset.card_image_le
          have hbd := (Finset.card_le_card hct).trans
            ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le _ _) le_rfl))
          omega
        rw [wApxQuiverDP_eq_wApxDP X hW m (2 * s - 2) m le_rfl,
          wApxDP_eq_wOptGridMSE X hW hm hcard_pos]
        refine (wOptGridMSE_le hW hsub_t hcard_t hcov_t).trans ?_
        have hstep_sq : ∑ i : Fin d, W i * (gridStep X m ^ 2 / 4) =
            (∑ i : Fin d, W i) * (xMax X - xMin X) ^ 2 / (4 * (m : ℝ) ^ 2) := by
          rw [← Finset.sum_mul, gridStep_def]; ring
        rw [← hmse_opt, weightedAsqMSE_def, weightedAsqMSE_def, ← hstep_sq,
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcov_i := isCoveringQ_iff.mp hcov_opt i
        have ha_Q := lowerQuant_mem hcov_i.1; have hb_Q := upperQuant_mem hcov_i.2
        have ha_bds := hq_bds _ ha_Q; have hb_bds := hq_bds _ hb_Q
        let a := lowerQuant Q_opt (X i); let b := upperQuant Q_opt (X i)
        let a_lo := lowerQuant (gridSet X m) a; let a_hi := upperQuant (gridSet X m) a
        let b_lo := lowerQuant (gridSet X m) b; let b_hi := upperQuant (gridSet X m) b
        have hax : a ≤ X i := lowerQuant_le hcov_i.1; have hxb : X i ≤ b := le_upperQuant hcov_i.2
        have halo : a_lo ≤ a := lowerQuant_le ⟨_, hmin_gs, ha_bds.1⟩
        have hahi : a ≤ a_hi := le_upperQuant ⟨_, hmax_gs, ha_bds.2⟩
        have hblo : b_lo ≤ b := lowerQuant_le ⟨_, hmin_gs, hb_bds.1⟩
        have hbhi : b ≤ b_hi := le_upperQuant ⟨_, hmax_gs, hb_bds.2⟩
        have ha_lo_m : a_lo ∈ Qt := Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha_Q)
        have ha_hi_m : a_hi ∈ Qt := Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha_Q)
        have hb_lo_m : b_lo ∈ Qt := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb_Q)
        have hb_hi_m : b_hi ∈ Qt := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb_Q)
        have h_le_x : lowerQuant Qt (X i) ≤ X i := lowerQuant_le ⟨a_lo, ha_lo_m, halo.trans hax⟩
        have hx_le : X i ≤ upperQuant Qt (X i) := le_upperQuant ⟨b_hi, hb_hi_m, hxb.trans hbhi⟩
        have horig : 0 ≤ (b - X i) * (X i - a) :=
          mul_nonneg (sub_nonneg.mpr hxb) (sub_nonneg.mpr hax)
        have hunw : (upperQuant Qt (X i) - X i) * (X i - lowerQuant Qt (X i)) ≤
            (b - X i) * (X i - a) + gridStep X m ^ 2 / 4 := by
          have hcell : ∀ {u v : ℝ}, u ∈ Qt → v ∈ Qt → u ≤ X i → X i ≤ v → v - u ≤ gridStep X m →
              (upperQuant Qt (X i) - X i) * (X i - lowerQuant Qt (X i)) ≤
                (b - X i) * (X i - a) + gridStep X m ^ 2 / 4 := fun hu hv hux hxv hvw ↦ by
            have hlow := le_lowerQuant hu hux; have hupp := upperQuant_le hv hxv
            have ham : (upperQuant Qt (X i) - X i) * (X i - lowerQuant Qt (X i)) ≤
                (upperQuant Qt (X i) - lowerQuant Qt (X i)) ^ 2 / 4 := by
              linarith [sq_nonneg (X i - (upperQuant Qt (X i) + lowerQuant Qt (X i)) / 2)]
            have hw : upperQuant Qt (X i) - lowerQuant Qt (X i) ≤ gridStep X m := by linarith
            have h0 : 0 ≤ upperQuant Qt (X i) - lowerQuant Qt (X i) :=
              sub_nonneg.mpr (h_le_x.trans hx_le)
            nlinarith [gridStep_nonneg X m]
          by_cases h1 : X i < a_hi
          · exact hcell ha_lo_m ha_hi_m (halo.trans hax) h1.le
              (gridPoint_sub_bound X hm ha_bds.1 ha_bds.2)
          · by_cases h2 : b_lo < X i
            · exact hcell hb_lo_m hb_hi_m h2.le (hxb.trans hbhi)
                (gridPoint_sub_bound X hm hb_bds.1 hb_bds.2)
            · have hmul := mul_le_mul
                (sub_le_sub_right ((upperQuant_le hb_lo_m (not_lt.mp h2)).trans hblo) (X i))
                (sub_le_sub_left (hahi.trans (le_lowerQuant ha_hi_m (not_lt.mp h1))) (X i))
                (sub_nonneg.mpr h_le_x) (sub_nonneg.mpr hxb)
              have hδ2 : 0 ≤ gridStep X m ^ 2 / 4 := by positivity
              linarith
        linarith [mul_le_mul_of_nonneg_left hunw (hW i)]
    · have hunw := (apxQuiver_mse_le X Nat.one_pos (le_rfl : 2 ≤ 2)).2
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hspan : (xMax X - xMin X) ^ 2 ≤ 2 * ‖X‖ ^ 2 := by
        have h1 : (d : ℝ) * ((xMax X - xMin X) ^ 2 / 4) ≤ (d : ℝ) * (‖X‖ ^ 2 / 2) := by linarith
        linarith [le_of_mul_le_mul_left h1 hd_pos]
      have hmul := mul_le_mul_of_nonneg_left hspan hsumW_nn
      have hdiv : (∑ i : Fin d, W i) * (xMax X - xMin X) ^ 2 / (4 * (m : ℝ) ^ 2) ≤
          (∑ i : Fin d, W i) * ‖X‖ ^ 2 / (2 * (m : ℝ) ^ 2) :=
        (div_le_div_of_nonneg_right hmul (by positivity)).trans_eq (by ring)
      linarith
  · obtain rfl : d = 0 := by omega
    have hzero : wApxDP X W m (2 * s - 2) m = 0 := le_antisymm
      ((wApxDP_antitone_level X W m le_rfl hcard_pos m).trans (by simp [wGridCost_def]))
      (wApxDP_nonneg X hW m hcard_pos m)
    have hopt0 : 0 ≤ weightedOptMSE X W s := by
      rw [weightedOptMSE_def]
      exact le_csInf ⟨weightedAsqMSE ∅ X W, ∅,
        ⟨Nat.zero_le s, isCoveringQ_iff.mpr fun i ↦ i.elim0⟩, rfl⟩
        fun _ ⟨_, ⟨_, hQ⟩, hrfl⟩ ↦ hrfl ▸ weightedAsqMSE_nonneg hQ hW
    simp [wApxQuiverDP_eq_wApxDP X hW m _ m le_rfl, hzero, hopt0]

/-- Weighted approximation guarantee stated directly on the reconstructed quantization set
`wApxQuiverTrace X W m (2 * s - 2) m`. -/
theorem wApxQuiverTrace_mse_le {d : ℕ} (X : EuclideanSpace ℝ (Fin d))
    {W : EuclideanSpace ℝ (Fin d)} (hW : ∀ i : Fin d, 0 ≤ W i) {m s : ℕ}
    (hm : 0 < m) (hs : 2 ≤ s) :
    weightedAsqMSE (wApxQuiverTrace X W m (2 * s - 2) m) X W ≤
        weightedOptMSE X W s +
          (∑ i : Fin d, W i) * (xMax X - xMin X) ^ 2 / (4 * (m : ℝ) ^ 2) ∧
      weightedOptMSE X W s +
          (∑ i : Fin d, W i) * (xMax X - xMin X) ^ 2 / (4 * (m : ℝ) ^ 2) ≤
        weightedOptMSE X W s + (∑ i : Fin d, W i) * ‖X‖ ^ 2 / (2 * (m : ℝ) ^ 2) := by
  rw [(wApxQuiverTrace_correct X hW hm (by omega : 2 ≤ 2 * s - 2)).2.2.2]
  exact wApxQuiver_mse_le X hW hm hs

/-- Sorted-vector corollary of `wApxQuiver_mse_le`, writing `xAt X (d - 1) - xAt X 0`. -/
theorem wApxQuiver_mse_le_of_monotone {d : ℕ} (hd : 0 < d) {X : EuclideanSpace ℝ (Fin d)}
    (hX : Monotone X) {W : EuclideanSpace ℝ (Fin d)} (hW : ∀ i : Fin d, 0 ≤ W i) {m s : ℕ}
    (hm : 0 < m) (hs : 2 ≤ s) :
    wApxQuiverDP X W m (2 * s - 2) m ≤
        weightedOptMSE X W s +
          (∑ i : Fin d, W i) * (xAt X (d - 1) - xAt X 0) ^ 2 / (4 * (m : ℝ) ^ 2) ∧
      weightedOptMSE X W s +
          (∑ i : Fin d, W i) * (xAt X (d - 1) - xAt X 0) ^ 2 / (4 * (m : ℝ) ^ 2) ≤
        weightedOptMSE X W s + (∑ i : Fin d, W i) * ‖X‖ ^ 2 / (2 * (m : ℝ) ^ 2) := by
  rw [← xMin_eq_xAt_zero hd hX, ← xMax_eq_xAt_last hd hX]; exact wApxQuiver_mse_le X hW hm hs

end WeightedApproximationGuarantee

section UnitWeightSpecialization

/-- Unit-weight specialization of `wGridCost` to unweighted `gridCost`. -/
theorem wGridCost_unit {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m k j : ℕ) :
    wGridCost X (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) m k j = gridCost X m k j := by
  simp [wGridCost_def, gridCost_def]

/-- Unit-weight specialization of `wOptGridMSE` to unweighted `optGridMSE`. -/
theorem wOptGridMSE_unit {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m s : ℕ) :
    wOptGridMSE X (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) m s = optGridMSE X m s := by
  classical simp_rw [wOptGridMSE_def, optGridMSE_def, weightedAsqMSE_unit]

/-- Unit-weight specialization of `wApxRowMinima` to unweighted `apxRowMinima`. -/
theorem wApxRowMinima_unit {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) (dp : ℕ → ℝ) :
    wApxRowMinima X (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) m dp = apxRowMinima X m dp := by
  rw [wApxRowMinima_def, apxRowMinima_def,
    show wGridCost X (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) m = gridCost X m from
      funext fun k ↦ funext (wGridCost_unit X m k)]

/-- Unit-weight specialization of `wApxDP` to unweighted `apxDP` for budgets `2 ≤ s`. -/
theorem wApxDP_unit {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) {s : ℕ} (hs : 2 ≤ s) (j : ℕ) :
    wApxDP X (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) m s j = apxDP X m s j := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 2 := ⟨s - 2, by omega⟩; clear hs
  induction n generalizing j with
  | zero => rw [wApxDP_two, apxDP_two, wGridCost_unit]
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, wApxDP_succ_eq_inf' _ _ m (by omega),
      apxDP_succ_eq_inf' _ m (by omega)]
    exact Finset.inf'_congr _ rfl fun k _ ↦ by rw [ih, wGridCost_unit]

/-- Unit-weight specialization of `wApxQuiverDP` to unweighted `apxQuiverDP` for `2 ≤ s`. -/
theorem wApxQuiverDP_unit {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) {s : ℕ} (hs : 2 ≤ s)
    (j : ℕ) :
    wApxQuiverDP X (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) m s j = apxQuiverDP X m s j := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 2 := ⟨s - 2, by omega⟩; clear hs
  induction n generalizing j with
  | zero => rw [wApxQuiverDP_two, apxQuiverDP_two, wGridCost_unit]
  | succ n ih =>
    have hi2 : 2 ≤ n + 2 := by omega
    have hk : wApxQuiverK X (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) m (n + 3) j =
        apxQuiverK X m (n + 3) j := by
      rw [wApxQuiverK_def, apxQuiverK_def, show n + 3 - 1 = n + 2 by omega,
        funext ih, wApxRowMinima_unit]
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, wApxQuiverDP_succ _ _ m hi2,
      apxQuiverDP_succ _ m hi2, hk, ih, wGridCost_unit]

/-- Unit-weight specialization of `wApxQuiverK` to unweighted `apxQuiverK` for `2 ≤ i`. -/
theorem wApxQuiverK_unit {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) {i : ℕ} (hi : 2 ≤ i)
    (j : ℕ) :
    wApxQuiverK X (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) m (i + 1) j =
      apxQuiverK X m (i + 1) j := by
  rw [wApxQuiverK_def, apxQuiverK_def, show i + 1 - 1 = i by omega,
    funext (wApxQuiverDP_unit X m hi), wApxRowMinima_unit]

/-- Base-case unit-weight set equality `wApxQuiverTrace = apxQuiverTrace` at `s = 2` (`0 < d`,
`0 < m`). -/
theorem wApxQuiverTrace_two_unit {d : ℕ} (hd : 0 < d) (X : EuclideanSpace ℝ (Fin d)) {m : ℕ}
    (hm : 0 < m) :
    wApxQuiverTrace X (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) m 2 m =
      apxQuiverTrace X m 2 m := by
  rw [wApxQuiverTrace_two]
  obtain ⟨hsub, hcard, hcov, _⟩ := apxQuiverTrace_correct X hm (le_rfl : 2 ≤ 2)
  have hbds : ∀ q ∈ apxQuiverTrace X m 2 m, xMin X ≤ q ∧ q ≤ xMax X := fun q hq ↦ by
    obtain ⟨r, hr, rfl⟩ := mem_gridSet_iff.mp (hsub hq)
    exact ⟨gridPoint_zero X m ▸ gridPoint_mono X m (Nat.zero_le r),
      gridPoint_last X hm ▸ gridPoint_mono X m hr⟩
  obtain ⟨hx0, hxm⟩ := ends_mem_of_covering hd hcov hbds
  have h0m_sub : {gridPoint X m 0, gridPoint X m m} ⊆ apxQuiverTrace X m 2 m := fun q hq ↦
    (Finset.mem_insert.mp hq).elim (fun h ↦ h ▸ (gridPoint_zero X m).symm ▸ hx0)
      (fun h ↦ Finset.mem_singleton.mp h ▸ (gridPoint_last X hm).symm ▸ hxm)
  by_cases h0m : gridPoint X m 0 = gridPoint X m m
  · refine Finset.Subset.antisymm h0m_sub fun q hq ↦ ?_
    obtain ⟨r, hr, rfl⟩ := mem_gridSet_iff.mp (hsub hq)
    exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (le_antisymm
      (gridPoint_mono X m hr) (h0m ▸ gridPoint_mono X m (Nat.zero_le r))))
  · exact Finset.eq_of_subset_of_card_le h0m_sub (by rw [Finset.card_pair h0m]; exact hcard)

/-- Unit-weight specialization of `wApxQuiverTrace`: for `0 < m` and `2 ≤ s`, the reconstructed
grid subset on unit weights is feasible and achieves the same unweighted MSE as
`apxQuiverTrace X m s m`. -/
theorem wApxQuiverTrace_unit {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {m s : ℕ}
    (hm : 0 < m) (hs : 2 ≤ s) :
    wApxQuiverTrace X (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) m s m ⊆ gridSet X m ∧
      (wApxQuiverTrace X (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) m s m).card ≤ s ∧
      IsCoveringQ (wApxQuiverTrace X (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) m s m) X ∧
      asqMSE (wApxQuiverTrace X (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) m s m) X =
        asqMSE (apxQuiverTrace X m s m) X := by
  have h1 : ∀ i : Fin d, 0 ≤ (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) i := fun _ ↦ zero_le_one
  obtain ⟨hsub, hcard, hcov, hmse⟩ := wApxQuiverTrace_correct X h1 hm hs
  rw [weightedAsqMSE_unit, wApxQuiverDP_unit X m hs m,
    ← (apxQuiverTrace_correct X hm hs).2.2.2] at hmse
  exact ⟨hsub, hcard, hcov, hmse⟩

end UnitWeightSpecialization

end Papers.arxiv_2402_03158

end

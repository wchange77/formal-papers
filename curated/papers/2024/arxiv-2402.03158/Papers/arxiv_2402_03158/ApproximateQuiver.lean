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

public import Papers.arxiv_2402_03158.PrefixDP
public import PaperLib.Optimization.Combinatorial.Smawk

import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Approximate QUIVER Algorithm and Uniform Grid Discretization

This module formalizes the Approximate QUIVER (`ApxQUIVER`) algorithm, its linear-time bucketed
preprocessing, quadrangle property, SMAWK-accelerated dynamic programming, and approximation
guarantees from `neurips_2024.tex` (`arXiv:2402.03158v1`), under
standard Lean axioms.

## Main declarations

* `xMin`, `xMax`, `gridStep`, `gridPoint`, `gridSet`, `isCoveringQ_gridSet`,
  `gridPoint_sub_bound`: uniform discretization grid on `[xMin X, xMax X]` for arbitrary `X`.
* `apxCount`, `apxSum`, `apxSqSum`, `apxBucketIdx`, `apxBucketCount`, `apxBucketSum`,
  `apxBucketSqSum`, `apxBucketIdx_le_iff`, `sum_apxBucketCount_eq_apxCount`: repaired
  ceiling-bucket preprocessing computing cumulative grid counts and moments in `O(d)` time.
* `gridCost`, `gridCost_eq_Ioc`, `gridCost_eq_prefix_formula`, `gridCost_isQuadrangle`: grid
  interval variance `C_m[k, j]`, prefix-sum formula, and quadrangle inequality on all `ℕ × ℕ`.
* `apxDP`, `optGridMSE`, `apxDP_eq_optGridMSE`, `apxRowMinima`, `apxQuiverK`, `apxQuiverDP`,
  `apxQuiverTrace`, `apxQuiverQueries`, `apxQuiverDP_eq_apxDP`, `apxQuiverTrace_correct`,
  `apxQuiverQueries_le`: SMAWK-based `O(s * m)` dynamic program and traceback reconstruction.
* `apxQuiver_mse_le`, `apxQuiverTrace_mse_le`, `apxQuiver_mse_le_of_monotone`,
  `apxQuiver_vnmse_le`: additive MSE and vNMSE approximation bounds comparing `ApxQUIVER`
  (`2s - 2` grid values) to `optMSE X s`.

## Source correspondence

Corresponds to `neurips_2024.tex` (`arXiv:2402.03158v1`): §6
(`\label{sec:approximate}`, Lemma 6.1 `\label{approxQUIV}`), Appendix E
(`\label{app:apxquivPreprocessing}`, Algorithm 4 `\label{alg:approxdp}`), Appendix F, and §8
(unsorted input remark).

## Formalization Notes

In `neurips_2024.tex` (`\label{app:apxquivPreprocessing}`, lines 1402–1413), floor bucketing
`⌊(x - x_1) / δ⌋` summed from bucket `1` omits `x_1` and shifts `(s_ℓ, s_{ℓ+1})` into bucket `ℓ`;
here `apxBucketIdx` uses ceiling `⌈(x - xMin X) / δ⌉` summed from `0`, matching `[s_0, s_ℓ]` for
all `0 ≤ ℓ ≤ m`. Also, in Algorithm 4 (`\label{alg:approxdp}`, lines 1425–1430) on the
`0..m`-indexed grid `S = {s_0, ..., s_m}`, line 5 initializes `DP[2, j] = C_m[1, j]` (omitting
`s_0`) and restricts indices to `j ≥ i` and shifted `k`; here `apxDP` and `apxQuiverDP` use base
row `C_m[0, j]` and minimize `k` over the repaired `0`-based range `[0, j]`.
-/

public section

namespace Papers.arxiv_2402_03158

section UniformGrid

/-- Minimum coordinate value of `X` (or `0` when `d = 0`). -/
noncomputable def xMin {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if hd : 0 < d then (coordSet X).min' ⟨X ⟨0, hd⟩, mem_coordSet_iff.mpr ⟨_, rfl⟩⟩ else 0
theorem xMin_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) : xMin X = by
    classical
    exact if hd : 0 < d then
      (coordSet X).min' ⟨X ⟨0, hd⟩, mem_coordSet_iff.mpr ⟨_, rfl⟩⟩ else 0 := by rfl

/-- Maximum coordinate value of `X` (or `0` when `d = 0`). -/
noncomputable def xMax {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if hd : 0 < d then (coordSet X).max' ⟨X ⟨0, hd⟩, mem_coordSet_iff.mpr ⟨_, rfl⟩⟩ else 0
theorem xMax_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) : xMax X = by
    classical
    exact if hd : 0 < d then
      (coordSet X).max' ⟨X ⟨0, hd⟩, mem_coordSet_iff.mpr ⟨_, rfl⟩⟩ else 0 := by rfl

/-- Every coordinate of `X` is at least `xMin X`. -/
theorem xMin_le_coord {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (i : Fin d) : xMin X ≤ X i := by
  classical
  simp only [xMin_def, Fin.pos i, ↓reduceDIte]
  exact Finset.min'_le _ _ (mem_coordSet_iff.mpr ⟨i, rfl⟩)

/-- Every coordinate of `X` is at most `xMax X`. -/
theorem coord_le_xMax {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (i : Fin d) : X i ≤ xMax X := by
  classical
  simp only [xMax_def, Fin.pos i, ↓reduceDIte]
  exact Finset.le_max' _ _ (mem_coordSet_iff.mpr ⟨i, rfl⟩)

/-- Ordering `xMin X ≤ xMax X` for any vector `X`. -/
theorem xMin_le_xMax {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) : xMin X ≤ xMax X := by
  by_cases hd : 0 < d
  · exact (xMin_le_coord X ⟨0, hd⟩).trans (coord_le_xMax X ⟨0, hd⟩)
  · simp [xMin_def, xMax_def, hd]

/-- When `0 < d`, `xMin X` is attained at some coordinate of `X`. -/
theorem xMin_mem_coordSet {d : ℕ} (hd : 0 < d) (X : EuclideanSpace ℝ (Fin d)) :
    xMin X ∈ coordSet X := by
  classical
  simp only [xMin_def, hd, ↓reduceDIte]; exact Finset.min'_mem _ _

/-- When `0 < d`, `xMax X` is attained at some coordinate of `X`. -/
theorem xMax_mem_coordSet {d : ℕ} (hd : 0 < d) (X : EuclideanSpace ℝ (Fin d)) :
    xMax X ∈ coordSet X := by
  classical
  simp only [xMax_def, hd, ↓reduceDIte]; exact Finset.max'_mem _ _

/-- For sorted `X` with `0 < d`, `xMin X` equals `xAt X 0`. -/
theorem xMin_eq_xAt_zero {d : ℕ} (hd : 0 < d) {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X) :
    xMin X = xAt X 0 := by
  refine le_antisymm (by rw [xAt_of_lt X hd]; exact xMin_le_coord X ⟨0, hd⟩) ?_
  obtain ⟨i, hi⟩ := mem_coordSet_iff.mp (xMin_mem_coordSet hd X)
  rw [xAt_of_lt X hd, ← hi]; exact hX (Fin.mk_le_mk.mpr (Nat.zero_le i.1))

/-- For sorted `X` with `0 < d`, `xMax X` equals `xAt X (d - 1)`. -/
theorem xMax_eq_xAt_last {d : ℕ} (hd : 0 < d) {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X) :
    xMax X = xAt X (d - 1) := by
  have hd1 : d - 1 < d := Nat.sub_lt hd Nat.one_pos
  refine le_antisymm ?_ (by rw [xAt_of_lt X hd1]; exact coord_le_xMax X ⟨d - 1, hd1⟩)
  obtain ⟨i, hi⟩ := mem_coordSet_iff.mp (xMax_mem_coordSet hd X)
  rw [xAt_of_lt X hd1, ← hi]; exact hX (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.isLt))

/-- Uniform grid spacing `δ = (xMax X - xMin X) / m`. -/
noncomputable def gridStep {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) : ℝ :=
  (xMax X - xMin X) / (m : ℝ)
theorem gridStep_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    gridStep X m = (xMax X - xMin X) / (m : ℝ) := by rfl

/-- Nonnegativity of `gridStep X m`. -/
theorem gridStep_nonneg {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) : 0 ≤ gridStep X m := by
  rw [gridStep_def]; exact div_nonneg (sub_nonneg.mpr (xMin_le_xMax X)) (Nat.cast_nonneg m)

/-- Uniform grid point `s_ℓ = xMin X + ℓ * gridStep X m`. -/
noncomputable def gridPoint {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m ℓ : ℕ) : ℝ :=
  xMin X + (ℓ : ℝ) * gridStep X m
theorem gridPoint_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m ℓ : ℕ) :
    gridPoint X m ℓ = xMin X + (ℓ : ℝ) * gridStep X m := by rfl

@[simp] theorem gridPoint_zero {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    gridPoint X m 0 = xMin X := by simp [gridPoint_def]

/-- For `0 < m`, the final grid point `s_m` equals `xMax X`. -/
theorem gridPoint_last {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {m : ℕ} (hm : 0 < m) :
    gridPoint X m m = xMax X := by
  rw [gridPoint_def, gridStep_def]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp [hm0]; ring

/-- Successor spacing `s_{ℓ+1} = s_ℓ + gridStep X m`. -/
theorem gridPoint_succ {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m ℓ : ℕ) :
    gridPoint X m (ℓ + 1) = gridPoint X m ℓ + gridStep X m := by
  simp only [gridPoint_def, Nat.cast_add, Nat.cast_one]; ring

/-- Monotonicity of `gridPoint X m` on all `ℕ`. -/
theorem gridPoint_mono {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    Monotone (gridPoint X m) := fun _ _ hkj ↦ by
  rw [gridPoint_def, gridPoint_def]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkj) (gridStep_nonneg X m)) _

/-- Finite set `S = {s_0, ..., s_m}` of uniform discretization points. -/
noncomputable def gridSet {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) : Finset ℝ := by
  classical
  exact (Finset.Icc 0 m).image (gridPoint X m)
theorem gridSet_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) : gridSet X m = by
    classical
    exact (Finset.Icc 0 m).image (gridPoint X m) := by rfl

@[simp] theorem mem_gridSet_iff {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} {m : ℕ} {q : ℝ} :
    q ∈ gridSet X m ↔ ∃ ℓ ≤ m, gridPoint X m ℓ = q := by
  classical
  simp [gridSet_def]

/-- Every grid point `gridPoint X m ℓ` with `ℓ ≤ m` belongs to `gridSet X m`. -/
theorem gridPoint_mem_gridSet {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {m ℓ : ℕ} (hℓ : ℓ ≤ m) :
    gridPoint X m ℓ ∈ gridSet X m := mem_gridSet_iff.mpr ⟨ℓ, hℓ, rfl⟩

private lemma isCoveringQ_of_grid_ends {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} {m : ℕ}
    (hm : 0 < m) {Q : Finset ℝ} (hx0 : gridPoint X m 0 ∈ Q) (hxm : gridPoint X m m ∈ Q) :
    IsCoveringQ Q X :=
  isCoveringQ_iff.mpr fun ℓ ↦
    ⟨⟨gridPoint X m 0, hx0, by rw [gridPoint_zero]; exact xMin_le_coord X ℓ⟩,
      ⟨gridPoint X m m, hxm, by rw [gridPoint_last X hm]; exact coord_le_xMax X ℓ⟩⟩

/-- Whenever `0 < m`, `gridSet X m` covers every coordinate of `X`. -/
theorem isCoveringQ_gridSet {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {m : ℕ} (hm : 0 < m) :
    IsCoveringQ (gridSet X m) X :=
  isCoveringQ_of_grid_ends hm (gridPoint_mem_gridSet X (Nat.zero_le m))
    (gridPoint_mem_gridSet X le_rfl)

/-- Every `x ∈ [xMin X, xMax X]` lies in a grid interval of width at most `gridStep X m`. -/
theorem gridPoint_sub_bound {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {m : ℕ} (hm : 0 < m)
    {x : ℝ} (hlo : xMin X ≤ x) (hhi : x ≤ xMax X) :
    upperQuant (gridSet X m) x - lowerQuant (gridSet X m) x ≤ gridStep X m := by
  by_cases hstep : 0 < gridStep X m
  · let ℓ := Nat.floor ((x - xMin X) / gridStep X m)
    have hnn : 0 ≤ (x - xMin X) / gridStep X m := div_nonneg (sub_nonneg.mpr hlo) hstep.le
    have hlast := gridPoint_last X hm; rw [gridPoint_def] at hlast
    have hℓ_le_m : ℓ ≤ m := Nat.floor_le_of_le ((div_le_iff₀ hstep).mpr (by linarith))
    rcases eq_or_lt_of_le hℓ_le_m with h_eq | h_lt
    · have hfl : (ℓ : ℝ) ≤ (x - xMin X) / gridStep X m := Nat.floor_le hnn
      rw [h_eq] at hfl
      have hge : xMax X ≤ x := by have h1 := (le_div_iff₀ hstep).mp hfl; linarith
      have hx_mem : x ∈ gridSet X m :=
        ((le_antisymm hhi hge).trans (gridPoint_last X hm).symm) ▸ gridPoint_mem_gridSet X le_rfl
      rw [upperQuant_eq_self hx_mem, lowerQuant_eq_self hx_mem, sub_self]; exact hstep.le
    · have h1 := (le_div_iff₀ hstep).mp (Nat.floor_le hnn)
      have h2 := (div_lt_iff₀ hstep).mp (Nat.lt_floor_add_one ((x - xMin X) / gridStep X m))
      have hlow := le_lowerQuant (x := x) (gridPoint_mem_gridSet X hℓ_le_m)
        (by rw [gridPoint_def]; linarith)
      have hℓ1 : ℓ + 1 ≤ m := by omega
      have hupp := upperQuant_le (x := x) (gridPoint_mem_gridSet X hℓ1)
        (by rw [gridPoint_def, Nat.cast_add, Nat.cast_one]; linarith)
      have hdiff := gridPoint_succ X m ℓ; linarith
  · have hstep0 : gridStep X m = 0 := le_antisymm (not_lt.mp hstep) (gridStep_nonneg X m)
    have hlast := gridPoint_last X hm; rw [gridPoint_def, hstep0, mul_zero, add_zero] at hlast
    have hx_mem : x ∈ gridSet X m :=
      (show x = gridPoint X m 0 by rw [gridPoint_zero]; linarith) ▸
        gridPoint_mem_gridSet X (Nat.zero_le m)
    rw [upperQuant_eq_self hx_mem, lowerQuant_eq_self hx_mem, sub_self]; exact gridStep_nonneg X m

end UniformGrid

section BucketPreprocessing

/-- Cumulative grid count array `α_ℓ = ∑_{X_i ≤ s_ℓ} 1`. -/
noncomputable def apxCount {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m ℓ : ℕ) : ℝ :=
  ∑ i : Fin d, if X i ≤ gridPoint X m ℓ then 1 else 0
theorem apxCount_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m ℓ : ℕ) :
    apxCount X m ℓ = ∑ i : Fin d, if X i ≤ gridPoint X m ℓ then 1 else 0 := by rfl

/-- Cumulative grid sum array `β_ℓ = ∑_{X_i ≤ s_ℓ} X_i`. -/
noncomputable def apxSum {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m ℓ : ℕ) : ℝ :=
  ∑ i : Fin d, if X i ≤ gridPoint X m ℓ then X i else 0
theorem apxSum_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m ℓ : ℕ) :
    apxSum X m ℓ = ∑ i : Fin d, if X i ≤ gridPoint X m ℓ then X i else 0 := by rfl

/-- Cumulative grid squared-sum array `γ_ℓ = ∑_{X_i ≤ s_ℓ} X_i^2`. -/
noncomputable def apxSqSum {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m ℓ : ℕ) : ℝ :=
  ∑ i : Fin d, if X i ≤ gridPoint X m ℓ then X i ^ 2 else 0
theorem apxSqSum_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m ℓ : ℕ) :
    apxSqSum X m ℓ = ∑ i : Fin d, if X i ≤ gridPoint X m ℓ then X i ^ 2 else 0 := by rfl

/-- Repaired ceiling bucket index `ℓ_x = ⌈(x - xMin X) / δ⌉` (or `0` when `δ = 0`). -/
noncomputable def apxBucketIdx {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) (x : ℝ) : ℕ :=
  if 0 < gridStep X m then Nat.ceil ((x - xMin X) / gridStep X m) else 0
theorem apxBucketIdx_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) (x : ℝ) :
    apxBucketIdx X m x =
      if 0 < gridStep X m then Nat.ceil ((x - xMin X) / gridStep X m) else 0 := by rfl

/-- Per-bucket count `A_r = ∑_{ℓ_{X_i} = r} 1`. -/
noncomputable def apxBucketCount {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m r : ℕ) : ℝ :=
  ∑ i : Fin d, if apxBucketIdx X m (X i) = r then 1 else 0
theorem apxBucketCount_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m r : ℕ) :
    apxBucketCount X m r = ∑ i : Fin d, if apxBucketIdx X m (X i) = r then 1 else 0 := by rfl

/-- Per-bucket sum `B_r = ∑_{ℓ_{X_i} = r} X_i`. -/
noncomputable def apxBucketSum {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m r : ℕ) : ℝ :=
  ∑ i : Fin d, if apxBucketIdx X m (X i) = r then X i else 0
theorem apxBucketSum_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m r : ℕ) :
    apxBucketSum X m r = ∑ i : Fin d, if apxBucketIdx X m (X i) = r then X i else 0 := by rfl

/-- Per-bucket squared sum `Γ_r = ∑_{ℓ_{X_i} = r} X_i^2`. -/
noncomputable def apxBucketSqSum {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m r : ℕ) : ℝ :=
  ∑ i : Fin d, if apxBucketIdx X m (X i) = r then X i ^ 2 else 0
theorem apxBucketSqSum_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m r : ℕ) :
    apxBucketSqSum X m r = ∑ i : Fin d, if apxBucketIdx X m (X i) = r then X i ^ 2 else 0 := by
  rfl

/-- Repaired ceiling bucketing equivalence (`0 < m`, `x ∈ [xMin X, xMax X]`):
`apxBucketIdx X m x ≤ ℓ ↔ x ≤ gridPoint X m ℓ` for all `ℓ : ℕ`. -/
theorem apxBucketIdx_le_iff {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {m : ℕ} (hm : 0 < m)
    {x : ℝ} (hlo : xMin X ≤ x) (hhi : x ≤ xMax X) (ℓ : ℕ) :
    apxBucketIdx X m x ≤ ℓ ↔ x ≤ gridPoint X m ℓ := by
  rw [apxBucketIdx_def]; split_ifs with hstep
  · have hnn : 0 ≤ (x - xMin X) / gridStep X m := div_nonneg (sub_nonneg.mpr hlo) hstep.le
    rw [Nat.ceil_le, div_le_iff₀ hstep, gridPoint_def]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith [hnn]⟩
  · have hstep0 : gridStep X m = 0 := le_antisymm (not_lt.mp hstep) (gridStep_nonneg X m)
    have hlast := gridPoint_last X hm; rw [gridPoint_def, hstep0, mul_zero, add_zero] at hlast
    rw [gridPoint_def, hstep0, mul_zero, add_zero]
    exact ⟨fun _ ↦ hhi.trans hlast.symm.le, fun _ ↦ Nat.zero_le ℓ⟩

/-- Every `x ∈ [xMin X, xMax X]` is placed into a bucket `0 ≤ r ≤ m`. -/
theorem apxBucketIdx_le_m {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {m : ℕ} (hm : 0 < m)
    {x : ℝ} (hlo : xMin X ≤ x) (hhi : x ≤ xMax X) : apxBucketIdx X m x ≤ m := by
  rw [apxBucketIdx_le_iff X hm hlo hhi m, gridPoint_last X hm]; exact hhi

private lemma sum_apxBucket_eq_prefix {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {m : ℕ}
    (hm : 0 < m) (f : ℝ → ℝ) (ℓ : ℕ) :
    (∑ r ∈ Finset.Icc 0 ℓ, ∑ i : Fin d, if apxBucketIdx X m (X i) = r then f (X i) else 0) =
      ∑ i : Fin d, if X i ≤ gridPoint X m ℓ then f (X i) else 0 := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (∑ r ∈ Finset.Icc 0 ℓ, if apxBucketIdx X m (X i) = r then f (X i) else 0) =
      ∑ r ∈ Finset.Icc 0 ℓ, if r = apxBucketIdx X m (X i) then f (X i) else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by simp [eq_comm]
  rw [h1, Finset.sum_ite_eq']
  simp [apxBucketIdx_le_iff X hm (xMin_le_coord X i) (coord_le_xMax X i) ℓ]

/-- Cumulative sum of repaired buckets `0..ℓ` equals `apxCount X m ℓ`. -/
theorem sum_apxBucketCount_eq_apxCount {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {m : ℕ}
    (hm : 0 < m) (ℓ : ℕ) : ∑ r ∈ Finset.Icc 0 ℓ, apxBucketCount X m r = apxCount X m ℓ := by
  simp only [apxBucketCount_def, apxCount_def]; exact sum_apxBucket_eq_prefix X hm (fun _ ↦ 1) ℓ

/-- Cumulative sum of repaired buckets `0..ℓ` equals `apxSum X m ℓ`. -/
theorem sum_apxBucketSum_eq_apxSum {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {m : ℕ}
    (hm : 0 < m) (ℓ : ℕ) : ∑ r ∈ Finset.Icc 0 ℓ, apxBucketSum X m r = apxSum X m ℓ := by
  simp only [apxBucketSum_def, apxSum_def]; exact sum_apxBucket_eq_prefix X hm (fun x ↦ x) ℓ

/-- Cumulative sum of repaired buckets `0..ℓ` equals `apxSqSum X m ℓ`. -/
theorem sum_apxBucketSqSum_eq_apxSqSum {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {m : ℕ}
    (hm : 0 < m) (ℓ : ℕ) : ∑ r ∈ Finset.Icc 0 ℓ, apxBucketSqSum X m r = apxSqSum X m ℓ := by
  simp only [apxBucketSqSum_def, apxSqSum_def]
  exact sum_apxBucket_eq_prefix X hm (fun x ↦ x ^ 2) ℓ

private lemma apx_sub_eq_Ioc {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ)
    (f : ℝ → ℝ) {k j : ℕ} (hkj : k ≤ j) :
    (∑ i : Fin d, if X i ≤ gridPoint X m j then f (X i) else 0) -
        (∑ i : Fin d, if X i ≤ gridPoint X m k then f (X i) else 0) =
      ∑ i : Fin d, if gridPoint X m k < X i ∧ X i ≤ gridPoint X m j then f (X i) else 0 := by
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmono := gridPoint_mono X m hkj
  by_cases hk : X i ≤ gridPoint X m k <;> by_cases hj : X i ≤ gridPoint X m j
  · simp [hk, hj, not_lt.mpr hk]
  · exact False.elim (hj (hk.trans hmono))
  · simp [hk, hj, lt_of_not_ge hk]
  · simp [hk, hj, lt_of_not_ge hk]

/-- Difference `α_j - α_k = ∑_{s_k < X_i ≤ s_j} 1` for `k ≤ j`. -/
theorem apxCount_sub_eq_Ioc {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) {k j : ℕ}
    (hkj : k ≤ j) : apxCount X m j - apxCount X m k =
      ∑ i : Fin d, if gridPoint X m k < X i ∧ X i ≤ gridPoint X m j then 1 else 0 := by
  rw [apxCount_def, apxCount_def]; exact apx_sub_eq_Ioc X m (fun _ ↦ 1) hkj

/-- Difference `β_j - β_k = ∑_{s_k < X_i ≤ s_j} X_i` for `k ≤ j`. -/
theorem apxSum_sub_eq_Ioc {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) {k j : ℕ}
    (hkj : k ≤ j) : apxSum X m j - apxSum X m k =
      ∑ i : Fin d, if gridPoint X m k < X i ∧ X i ≤ gridPoint X m j then X i else 0 := by
  rw [apxSum_def, apxSum_def]; exact apx_sub_eq_Ioc X m (fun x ↦ x) hkj

/-- Difference `γ_j - γ_k = ∑_{s_k < X_i ≤ s_j} X_i^2` for `k ≤ j`. -/
theorem apxSqSum_sub_eq_Ioc {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) {k j : ℕ}
    (hkj : k ≤ j) : apxSqSum X m j - apxSqSum X m k =
      ∑ i : Fin d, if gridPoint X m k < X i ∧ X i ≤ gridPoint X m j then X i ^ 2 else 0 := by
  rw [apxSqSum_def, apxSqSum_def]; exact apx_sub_eq_Ioc X m (fun x ↦ x ^ 2) hkj

end BucketPreprocessing

section GridCostAndQuadrangle

/-- Grid interval variance `C_m[k, j] = ∑_{s_k ≤ X_i ≤ s_j} (s_j - X_i)(X_i - s_k)`. -/
noncomputable def gridCost {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m k j : ℕ) : ℝ :=
  ∑ i : Fin d, if gridPoint X m k ≤ X i ∧ X i ≤ gridPoint X m j then
    (gridPoint X m j - X i) * (X i - gridPoint X m k) else 0
theorem gridCost_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m k j : ℕ) :
    gridCost X m k j = ∑ i : Fin d, if gridPoint X m k ≤ X i ∧ X i ≤ gridPoint X m j then
      (gridPoint X m j - X i) * (X i - gridPoint X m k) else 0 := by rfl

@[simp] theorem gridCost_self {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m j : ℕ) :
    gridCost X m j j = 0 := by
  rw [gridCost_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  split_ifs with h; · rw [le_antisymm h.2 h.1]; ring
  · rfl

/-- Nonnegativity of `gridCost X m k j` for all `k j : ℕ`. -/
theorem gridCost_nonneg {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m k j : ℕ) :
    0 ≤ gridCost X m k j := by
  rw [gridCost_def]; refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs with h; · exact mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h.1)
  · exact le_rfl

/-- Half-open interval representation `C_m[k, j] = ∑_{s_k < X_i ≤ s_j} (s_j - X_i)(X_i - s_k)`. -/
theorem gridCost_eq_Ioc {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m k j : ℕ) :
    gridCost X m k j = ∑ i : Fin d, if gridPoint X m k < X i ∧ X i ≤ gridPoint X m j then
      (gridPoint X m j - X i) * (X i - gridPoint X m k) else 0 := by
  rw [gridCost_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hlt : gridPoint X m k < X i ∧ X i ≤ gridPoint X m j
  · simp [hlt, hlt.1.le]
  · simp only [hlt, ↓reduceIte]; split_ifs with hle
    · rw [(eq_or_lt_of_le hle.1).resolve_right (fun h ↦ hlt ⟨h, hle.2⟩) |>.symm]; ring
    · rfl

/-- Constant-time prefix-sum evaluation formula for `C_m[k, j]` (`k ≤ j`). -/
theorem gridCost_eq_prefix_formula {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) {k j : ℕ}
    (hkj : k ≤ j) : gridCost X m k j =
      -(gridPoint X m j * gridPoint X m k * (apxCount X m j - apxCount X m k)) +
        (gridPoint X m j + gridPoint X m k) * (apxSum X m j - apxSum X m k) -
        (apxSqSum X m j - apxSqSum X m k) := by
  rw [gridCost_eq_Ioc, apxCount_sub_eq_Ioc X m hkj, apxSum_sub_eq_Ioc X m hkj,
    apxSqSum_sub_eq_Ioc X m hkj, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring

/-- **Quadrangle inequality for `gridCost X m`**: holds on all `ℕ × ℕ` because `gridPoint X m`
is monotone on all `ℕ`. -/
theorem gridCost_isQuadrangle {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    Optimization.IsQuadrangle (gridCost X m) := by
  rw [Optimization.isQuadrangle_iff]; intro a b c k hab hbc hck
  simp only [gridCost_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have ha := gridPoint_mono X m hab; have hb := gridPoint_mono X m hbc
  have hc := gridPoint_mono X m hck
  rcases lt_or_ge (X i) (gridPoint X m a) with hxa | hax
  · simp [hxa.not_ge, show ¬ gridPoint X m b ≤ X i by linarith]
  · rcases lt_or_ge (gridPoint X m k) (X i) with hdx | hxd
    · simp [hdx.not_ge, show ¬ X i ≤ gridPoint X m c by linarith]
    · rcases le_or_gt (X i) (gridPoint X m b) with hxb | hbx
      · have h0 : ∀ v : ℝ, (if gridPoint X m b ≤ X i ∧ X i ≤ v then
            (v - X i) * (X i - gridPoint X m b) else 0) = 0 := fun v ↦ by
          split_ifs with h; · rw [le_antisymm hxb h.1]; ring
          · rfl
        rw [h0 (gridPoint X m k), h0 (gridPoint X m c)]; simp [hax, hxb.trans hb, hxd]; nlinarith
      · rcases le_or_gt (gridPoint X m c) (X i) with hcx | hxc
        · have h0 : ∀ u : ℝ, (if u ≤ X i ∧ X i ≤ gridPoint X m c then
              (gridPoint X m c - X i) * (X i - u) else 0) = 0 := fun u ↦ by
            split_ifs with h; · rw [le_antisymm h.2 hcx]; ring
            · rfl
          rw [h0 (gridPoint X m a), h0 (gridPoint X m b)]; simp [hax, hbx.le, hxd]; nlinarith
        · simp [hax, hxc.le, hbx.le, hxd]; nlinarith

end GridCostAndQuadrangle

section ApproximateDPAndSmawk

/-- Exact dynamic programming table `apxDP X m i j` over the uniform grid (`k ∈ [0, j]`). -/
noncomputable def apxDP {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | 2, j => gridCost X m 0 j
  | i + 1, j => (Finset.Icc 0 j).inf' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le j⟩⟩
      (fun k ↦ apxDP X m i k + gridCost X m k j)
@[simp] theorem apxDP_two {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m j : ℕ) :
    apxDP X m 2 j = gridCost X m 0 j := by rfl

theorem apxDP_succ_eq_inf' {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) {i : ℕ}
    (hi : 2 ≤ i) (j : ℕ) : apxDP X m (i + 1) j =
      (Finset.Icc 0 j).inf' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le j⟩⟩
        (fun k ↦ apxDP X m i k + gridCost X m k j) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩; rfl

/-- Any transition `k ≤ j` upper-bounds `apxDP X m (i + 1) j`. -/
theorem apxDP_le_of_step {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) {i : ℕ} (hi : 2 ≤ i)
    {k j : ℕ} (hkj : k ≤ j) : apxDP X m (i + 1) j ≤ apxDP X m i k + gridCost X m k j := by
  rw [apxDP_succ_eq_inf' X m hi j]
  exact Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨Nat.zero_le k, hkj⟩)

/-- `apxDP` is monotonically non-increasing in the budget `i ≥ 2`. -/
theorem apxDP_antitone_level {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) {i₁ i₂ : ℕ}
    (hi₁ : 2 ≤ i₁) (h12 : i₁ ≤ i₂) (j : ℕ) : apxDP X m i₂ j ≤ apxDP X m i₁ j := by
  induction h12 with
  | refl => exact le_rfl
  | @step r hr ih => exact ((apxDP_le_of_step X m (hi₁.trans hr) le_rfl).trans (by simp)).trans ih

/-- Nonnegativity of `apxDP X m i j` for `2 ≤ i`. -/
theorem apxDP_nonneg {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) {i : ℕ} (hi : 2 ≤ i)
    (j : ℕ) : 0 ≤ apxDP X m i j := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩; clear hi
  induction n generalizing j with
  | zero => rw [apxDP_two]; exact gridCost_nonneg X m 0 j
  | succ n ih =>
    rw [apxDP_succ_eq_inf' X m (by omega : 2 ≤ n + 2) j]
    exact (Finset.le_inf'_iff _ _).mpr fun k _ ↦ add_nonneg (ih k) (gridCost_nonneg X m k j)

/-- Optimal predecessor index `k ∈ [0, j]` attaining `apxDP X m (i + 1) j`. -/
noncomputable def apxStepMin {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m i j : ℕ) : ℕ :=
  (Finset.exists_mem_eq_inf' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le j⟩⟩
    (fun k ↦ apxDP X m i k + gridCost X m k j)).choose
theorem apxStepMin_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m i j : ℕ) : apxStepMin X m i j =
    (Finset.exists_mem_eq_inf' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le j⟩⟩
      (fun k ↦ apxDP X m i k + gridCost X m k j)).choose := by rfl

theorem apxStepMin_spec {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) {i : ℕ} (hi : 2 ≤ i)
    (j : ℕ) : apxStepMin X m i j ≤ j ∧ apxDP X m (i + 1) j =
      apxDP X m i (apxStepMin X m i j) + gridCost X m (apxStepMin X m i j) j := by
  have hspec := (Finset.exists_mem_eq_inf' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le j⟩⟩
    (fun k ↦ apxDP X m i k + gridCost X m k j)).choose_spec
  rw [← apxStepMin_def] at hspec
  exact ⟨(Finset.mem_Icc.mp hspec.1).2, by rw [apxDP_succ_eq_inf' X m hi j, hspec.2]⟩

/-- Traceback reconstruction over `apxStepMin` producing a grid quantization subset `Q`. -/
noncomputable def apxTrace {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) : ℕ → ℕ → Finset ℝ
  | 0, _ => ∅
  | 1, j => {gridPoint X m j}
  | 2, j => {gridPoint X m 0, gridPoint X m j}
  | i + 1, j => insert (gridPoint X m j) (apxTrace X m i (apxStepMin X m i j))
theorem apxTrace_succ {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) {i : ℕ} (hi : 2 ≤ i)
    (j : ℕ) :
    apxTrace X m (i + 1) j = insert (gridPoint X m j) (apxTrace X m i (apxStepMin X m i j)) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩; rfl

private lemma trace_card_le_aux {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ)
    (stepFn : ℕ → ℕ → ℕ) (trace : ℕ → ℕ → Finset ℝ)
    (htr2 : ∀ j, trace 2 j = {gridPoint X m 0, gridPoint X m j})
    (htr_succ : ∀ i, 2 ≤ i → ∀ j,
      trace (i + 1) j = insert (gridPoint X m j) (trace i (stepFn (i + 1) j))) :
    ∀ s j, 2 ≤ s → (trace s j).card ≤ s := by
  intro s j hs; obtain ⟨n, rfl⟩ : ∃ n, s = n + 2 := ⟨s - 2, by omega⟩; clear hs
  induction n generalizing j with
  | zero => rw [htr2 j]; exact (Finset.card_insert_le _ _).trans (by simp)
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, htr_succ (n + 2) (by omega) j]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih _))

/-- Cardinality bound `(apxTrace X m s j).card ≤ s` for `2 ≤ s`. -/
theorem apxTrace_card_le {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    ∀ (s j : ℕ), 2 ≤ s → (apxTrace X m s j).card ≤ s :=
  trace_card_le_aux X m (fun i j ↦ apxStepMin X m (i - 1) j) (apxTrace X m)
    (fun _ ↦ rfl) (fun i hi j ↦ by rw [apxTrace_succ X m hi j, show i + 1 - 1 = i by omega])

/-- Optimal ASQ MSE over covering subsets `Q ⊆ gridSet X m` of cardinality at most `s`. -/
noncomputable def optGridMSE {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m s : ℕ) : ℝ := by
  classical
  exact sInf
    ((fun Q ↦ asqMSE Q X) '' {Q : Finset ℝ | Q ⊆ gridSet X m ∧ Q.card ≤ s ∧ IsCoveringQ Q X})
theorem optGridMSE_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m s : ℕ) : optGridMSE X m s = by
    classical
    exact sInf ((fun Q ↦ asqMSE Q X) ''
      {Q : Finset ℝ | Q ⊆ gridSet X m ∧ Q.card ≤ s ∧ IsCoveringQ Q X}) := by rfl

/-- Any feasible covering grid subset `Q ⊆ gridSet X m` with `Q.card ≤ s` upper-bounds
`optGridMSE X m s`. -/
theorem optGridMSE_le {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} {m s : ℕ} {Q : Finset ℝ}
    (hsub : Q ⊆ gridSet X m) (hcard : Q.card ≤ s) (hQ : IsCoveringQ Q X) :
    optGridMSE X m s ≤ asqMSE Q X := by
  classical
  rw [optGridMSE_def]
  exact csInf_le ⟨0, fun _ ⟨_, ⟨_, _, hQ'⟩, h⟩ ↦ h ▸ asqMSE_nonneg hQ'⟩
    ⟨Q, ⟨hsub, hcard, hQ⟩, rfl⟩

private lemma asqMSE_grid_prefix_insert_right {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ)
    {k j : ℕ} (hkj : k ≤ j) {Q : Finset ℝ} (hQ0 : gridPoint X m 0 ∈ Q)
    (hQk : gridPoint X m k ∈ Q) (hQ_le : ∀ q ∈ Q, q ≤ gridPoint X m k) :
    (∑ ℓ : Fin d, if X ℓ ≤ gridPoint X m j then
        (upperQuant (insert (gridPoint X m j) Q) (X ℓ) - X ℓ) *
          (X ℓ - lowerQuant (insert (gridPoint X m j) Q) (X ℓ)) else 0) =
      (∑ ℓ : Fin d, if X ℓ ≤ gridPoint X m k then
        (upperQuant Q (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q (X ℓ)) else 0) + gridCost X m k j := by
  have hsk_sj := gridPoint_mono X m hkj
  rw [gridCost_eq_Ioc, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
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
          have hmle := lowerQuant_le hne
          rcases Finset.mem_insert.mp (lowerQuant_mem hne) with h_eq | hmQ
          · rw [h_eq] at hmle; exact False.elim ((hlt.trans_le hsk_sj).not_ge hmle)
          · exact le_lowerQuant hmQ hmle)
        (lowerQuant_le_lowerQuant_of_subset (Finset.subset_insert _ _) ⟨_, hQ0, h0x⟩)
      rw [hlow, hupp]
  · exact False.elim (hj (hk.trans hsk_sj))
  · have hlt := lt_of_not_ge hk
    simp only [hk, hj, hlt, and_self, ↓reduceIte, zero_add]
    rcases eq_or_lt_of_le hj with heq | hltj
    · have hm : X ℓ ∈ Q' := heq ▸ Finset.mem_insert_self _ _
      rw [lowerQuant_eq_self hm, upperQuant_eq_self hm, heq, sub_self, zero_mul, zero_mul]
    · have hlow : lowerQuant Q' (X ℓ) = gridPoint X m k := le_antisymm
        (by
          have hne : ∃ r ∈ Q', r ≤ X ℓ := ⟨_, Finset.mem_insert_of_mem hQk, hlt.le⟩
          have hmle := lowerQuant_le hne
          rcases Finset.mem_insert.mp (lowerQuant_mem hne) with h_eq | hmQ
          · rw [h_eq] at hmle; exact False.elim (hltj.not_ge hmle)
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

private lemma grid_pair_prefix_mse {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m j : ℕ) :
    (∑ ℓ : Fin d, if X ℓ ≤ gridPoint X m j then
      (upperQuant {gridPoint X m 0, gridPoint X m j} (X ℓ) - X ℓ) *
        (X ℓ - lowerQuant {gridPoint X m 0, gridPoint X m j} (X ℓ)) else 0) =
      gridCost X m 0 j := by
  have h0 := asqMSE_grid_prefix_insert_right X m (Nat.zero_le j)
    (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
    (fun q hq ↦ by rw [Finset.mem_singleton.mp hq])
  have hp : insert (gridPoint X m j) ({gridPoint X m 0} : Finset ℝ) =
      {gridPoint X m 0, gridPoint X m j} := by ext x; simp [or_comm]
  have hb : (∑ ℓ : Fin d, if X ℓ ≤ gridPoint X m 0 then
      (upperQuant {gridPoint X m 0} (X ℓ) - X ℓ) *
        (X ℓ - lowerQuant {gridPoint X m 0} (X ℓ)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_; split_ifs with hℓ
    · simp [le_antisymm hℓ (by rw [gridPoint_zero]; exact xMin_le_coord X ℓ)]
    · rfl
  rwa [hp, hb, zero_add] at h0

private lemma grid_trace_inv {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ)
    (dp : ℕ → ℕ → ℝ) (stepFn : ℕ → ℕ → ℕ) (trace : ℕ → ℕ → Finset ℝ)
    (hdp2 : ∀ j, dp 2 j = gridCost X m 0 j)
    (htr2 : ∀ j, trace 2 j = {gridPoint X m 0, gridPoint X m j})
    (htr_succ : ∀ i, 2 ≤ i → ∀ j,
      trace (i + 1) j = insert (gridPoint X m j) (trace i (stepFn (i + 1) j)))
    (hstep : ∀ i, 2 ≤ i → ∀ j, j ≤ m → stepFn (i + 1) j ≤ j ∧
      dp (i + 1) j = dp i (stepFn (i + 1) j) + gridCost X m (stepFn (i + 1) j) j) :
    ∀ i, 2 ≤ i → ∀ j, j ≤ m → trace i j ⊆ gridSet X m ∧
      gridPoint X m 0 ∈ trace i j ∧ gridPoint X m j ∈ trace i j ∧
      (∀ q ∈ trace i j, q ≤ gridPoint X m j) ∧
      (∑ ℓ : Fin d, if X ℓ ≤ gridPoint X m j then
        (upperQuant (trace i j) (X ℓ) - X ℓ) * (X ℓ - lowerQuant (trace i j) (X ℓ)) else 0) =
        dp i j := by
  intro i hi; obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩; clear hi
  induction n with
  | zero =>
    intro j hj; rw [htr2 j, hdp2 j]
    refine ⟨fun q hq ↦ ?_, Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _), fun q hq ↦ ?_,
      grid_pair_prefix_mse X m j⟩
    · rcases Finset.mem_insert.mp hq with rfl | hq
      · exact gridPoint_mem_gridSet X (Nat.zero_le m)
      · rw [Finset.mem_singleton.mp hq]; exact gridPoint_mem_gridSet X hj
    · rcases Finset.mem_insert.mp hq with rfl | hq
      · exact gridPoint_mono X m (Nat.zero_le j)
      · rw [Finset.mem_singleton.mp hq]
  | succ n ih =>
    intro j hj; obtain ⟨hkj, hdp⟩ := hstep (n + 2) (by omega) j hj
    obtain ⟨hsub_k, hx0_k, hxk_k, hle_k, hsum_k⟩ := ih (stepFn ((n + 2) + 1) j) (hkj.trans hj)
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, htr_succ (n + 2) (by omega) j]
    refine ⟨fun q hq ↦ ?_, Finset.mem_insert_of_mem hx0_k, Finset.mem_insert_self _ _,
      fun q hq ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hq with rfl | hq
      · exact gridPoint_mem_gridSet X hj
      · exact hsub_k hq
    · rcases Finset.mem_insert.mp hq with rfl | hq
      · exact le_rfl
      · exact (hle_k q hq).trans (gridPoint_mono X m hkj)
    · rw [asqMSE_grid_prefix_insert_right X m hkj hx0_k hxk_k hle_k, hsum_k, ← hdp]

private lemma asqMSE_eq_grid_prefix_m {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} {m : ℕ}
    (hm : 0 < m) (Q : Finset ℝ) :
    (∑ ℓ : Fin d, if X ℓ ≤ gridPoint X m m then
        (upperQuant Q (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q (X ℓ)) else 0) = asqMSE Q X := by
  rw [asqMSE_def]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp [show X ℓ ≤ gridPoint X m m by rw [gridPoint_last X hm]; exact coord_le_xMax X ℓ]

/-- **Grid DP Optimality Equivalence**: for `0 < m` and `2 ≤ s`, `apxDP X m s m` equals the
optimal MSE over all covering subsets `Q ⊆ gridSet X m` of cardinality at most `s`. -/
theorem apxDP_eq_optGridMSE {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {m s : ℕ} (hm : 0 < m)
    (hs : 2 ≤ s) : apxDP X m s m = optGridMSE X m s := by
  classical
  obtain ⟨hsub_tr, hx0_tr, hxm_tr, _, hsum_tr⟩ := grid_trace_inv X m (apxDP X m)
    (fun i j ↦ apxStepMin X m (i - 1) j) (apxTrace X m) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun i hi j ↦ by rw [apxTrace_succ X m hi j, show i + 1 - 1 = i by omega])
    (fun i hi j _ ↦ by rw [show i + 1 - 1 = i by omega]; exact apxStepMin_spec X m hi j)
    s hs m le_rfl
  have hcov_tr : IsCoveringQ (apxTrace X m s m) X := isCoveringQ_of_grid_ends hm hx0_tr hxm_tr
  refine le_antisymm ?_ (by
    rw [← hsum_tr, asqMSE_eq_grid_prefix_m hm]
    exact optGridMSE_le hsub_tr (apxTrace_card_le X m s m hs) hcov_tr)
  have hrec : ∀ (n i j : ℕ) (Q : Finset ℝ), Q.card = n → 2 ≤ i → j ≤ m →
      Q ⊆ (Finset.Icc 0 j).image (gridPoint X m) → Q.card ≤ i → gridPoint X m 0 ∈ Q →
      gridPoint X m j ∈ Q → apxDP X m i j ≤ ∑ ℓ : Fin d, if X ℓ ≤ gridPoint X m j then
        (upperQuant Q (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q (X ℓ)) else 0 := by
    intro n; induction n with
    | zero =>
      intro i j Q hcard _ _ _ _ hx0 _; rw [Finset.card_eq_zero.mp hcard] at hx0; simp at hx0
    | succ n ih =>
      intro i j Q hcard hi hjm hsub hci hx0 hxj
      have hss : gridPoint X m 0 = gridPoint X m j → Q ⊆ {gridPoint X m 0} := fun heq q hq ↦ by
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (hsub hq); rw [Finset.mem_Icc] at hr
        exact Finset.mem_singleton.mpr
          (le_antisymm ((gridPoint_mono X m hr.2).trans heq.symm.le) (gridPoint_mono X m hr.1))
      by_cases hn0 : n = 0
      · subst hn0; obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
        rw [Finset.mem_singleton] at hx0 hxj
        have hxj_eq : gridPoint X m j = gridPoint X m 0 := hxj.trans hx0.symm
        have hcost0 : gridCost X m 0 j = 0 := by
          rw [gridCost_def]; refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
          split_ifs with hℓ; · rw [le_antisymm (hℓ.2.trans hxj_eq.le) hℓ.1, hxj_eq]; ring
          · rfl
        refine (apxDP_antitone_level X m le_rfl hi j).trans ?_
        rw [apxDP_two, hcost0]; refine Finset.sum_nonneg fun ℓ _ ↦ ?_; split_ifs with hℓj
        · have hmin : gridPoint X m 0 ≤ X ℓ := by rw [gridPoint_zero]; exact xMin_le_coord X ℓ
          have hm0 : gridPoint X m 0 ∈ ({a} : Finset ℝ) := hx0 ▸ Finset.mem_singleton_self _
          exact mul_nonneg (sub_nonneg.mpr (le_upperQuant ⟨_, hm0, hℓj.trans hxj_eq.le⟩))
            (sub_nonneg.mpr (lowerQuant_le ⟨_, hm0, hmin⟩))
        · exact le_rfl
      · by_cases hn1 : n = 1
        · subst hn1
          have hne_0j : gridPoint X m 0 ≠ gridPoint X m j := fun heq ↦ by
            have h1 := Finset.card_le_card (hss heq); simp [hcard] at h1
          have hQ_eq : ({gridPoint X m 0, gridPoint X m j} : Finset ℝ) = Q :=
            Finset.eq_of_subset_of_card_le
              (fun q hq ↦ by
                rcases Finset.mem_insert.mp hq with rfl | hq
                · exact hx0
                · rw [Finset.mem_singleton.mp hq]; exact hxj)
              (by rw [Finset.card_pair hne_0j, hcard])
          exact (apxDP_antitone_level X m le_rfl hi j).trans
            (by rw [apxDP_two, ← hQ_eq, grid_pair_prefix_mse])
        · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
          have hi'2 : 2 ≤ i' := by omega
          have hlt_0j : gridPoint X m 0 < gridPoint X m j :=
            (lt_or_eq_of_le (gridPoint_mono X m (Nat.zero_le j))).resolve_right fun heq ↦ by
              have h1 := Finset.card_le_card (hss heq); simp [hcard] at h1; omega
          have hstep_pos : 0 < gridStep X m := by
            by_contra hnot
            have h0 : gridStep X m = 0 := le_antisymm (not_lt.mp hnot) (gridStep_nonneg X m)
            rw [gridPoint_zero, gridPoint_def, h0, mul_zero, add_zero] at hlt_0j
            exact lt_irrefl _ hlt_0j
          let Qp := Q.erase (gridPoint X m j)
          have hQp_card : Qp.card = n := by rw [Finset.card_erase_of_mem hxj, hcard]; omega
          have hx0_p : gridPoint X m 0 ∈ Qp := Finset.mem_erase.mpr ⟨hlt_0j.ne, hx0⟩
          have hqm_mem : Qp.max' ⟨_, hx0_p⟩ ∈ Qp := Finset.max'_mem Qp _
          obtain ⟨k, hk_icc, hk_eq⟩ :=
            Finset.mem_image.mp (hsub (Finset.erase_subset _ _ hqm_mem))
          have hkj : k ≤ j := (Finset.mem_Icc.mp hk_icc).2
          have hsub_p : Qp ⊆ (Finset.Icc 0 k).image (gridPoint X m) := fun q hq ↦ by
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hsub (Finset.erase_subset _ _ hq))
            have hq_le : gridPoint X m r ≤ gridPoint X m k := hk_eq ▸ Finset.le_max' Qp _ hq
            have hrk : r ≤ k := by
              by_contra hrk_not
              rw [gridPoint_def, gridPoint_def] at hq_le
              exact hq_le.not_gt (add_lt_add_right (mul_lt_mul_of_pos_right
                (Nat.cast_lt.mpr (Nat.lt_of_not_ge hrk_not)) hstep_pos) _)
            exact Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨Nat.zero_le r, hrk⟩, rfl⟩
          have ih_p := ih i' k Qp hQp_card hi'2 (hkj.trans hjm) hsub_p (by omega) hx0_p
            (hk_eq ▸ hqm_mem)
          have hstep := apxDP_le_of_step X m hi'2 hkj
          have hsplit := asqMSE_grid_prefix_insert_right X m hkj hx0_p (hk_eq ▸ hqm_mem)
            (fun q hq ↦ by rw [hk_eq]; exact Finset.le_max' Qp q hq)
          rw [Finset.insert_erase hxj] at hsplit; linarith
  rw [optGridMSE_def]
  refine le_csInf ⟨asqMSE (apxTrace X m s m) X, apxTrace X m s m,
    ⟨hsub_tr, apxTrace_card_le X m s m hs, hcov_tr⟩, rfl⟩ ?_
  rintro y ⟨Q, ⟨hQ_sub, hQ_card, hQ_cov⟩, rfl⟩; dsimp only
  by_cases hd : 0 < d
  · have hQ_img : Q ⊆ (Finset.Icc 0 m).image (gridPoint X m) := by rwa [gridSet_def] at hQ_sub
    have hx0_Q : gridPoint X m 0 ∈ Q := by
      obtain ⟨i, hi⟩ := mem_coordSet_iff.mp (xMin_mem_coordSet hd X)
      obtain ⟨q, hq, hqi⟩ := (isCoveringQ_iff.mp hQ_cov i).1
      obtain ⟨r, _, rfl⟩ := mem_gridSet_iff.mp (hQ_sub hq)
      exact (le_antisymm (by rw [gridPoint_zero, ← hi]; exact hqi)
        (gridPoint_mono X m (Nat.zero_le r))) ▸ hq
    have hxm_Q : gridPoint X m m ∈ Q := by
      obtain ⟨i, hi⟩ := mem_coordSet_iff.mp (xMax_mem_coordSet hd X)
      obtain ⟨q, hq, hiq⟩ := (isCoveringQ_iff.mp hQ_cov i).2
      obtain ⟨r, hr, rfl⟩ := mem_gridSet_iff.mp (hQ_sub hq)
      exact (le_antisymm (gridPoint_mono X m hr)
        (by rw [gridPoint_last X hm, ← hi]; exact hiq)) ▸ hq
    have hdp := hrec Q.card s m Q rfl hs le_rfl hQ_img hQ_card hx0_Q hxm_Q
    rwa [asqMSE_eq_grid_prefix_m hm] at hdp
  · obtain rfl : d = 0 := by omega
    have hzero : apxDP X m s m = 0 := le_antisymm
      ((apxDP_antitone_level X m le_rfl hs m).trans (by simp [gridCost_def]))
      (apxDP_nonneg X m hs m)
    rw [hzero, asqMSE_def]; simp

/-- Row-minima indices computed by SMAWK for a DP transition step over `0..m`. -/
noncomputable def apxRowMinima {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ)
    (dp : ℕ → ℝ) : List ℕ :=
  Optimization.smawkRowMinima (Optimization.dpMatrix dp (gridCost X m) 0)
    (Optimization.natRangeList 0 m) (Optimization.natRangeList 0 m)
theorem apxRowMinima_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) (dp : ℕ → ℝ) :
    apxRowMinima X m dp = Optimization.smawkRowMinima (Optimization.dpMatrix dp (gridCost X m) 0)
      (Optimization.natRangeList 0 m) (Optimization.natRangeList 0 m) := by rfl

/-- SMAWK-accelerated approximate QUIVER DP table `apxQuiverDP X m i j`. -/
noncomputable def apxQuiverDP {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | 2, j => gridCost X m 0 j
  | i + 1, j =>
    let prev := apxQuiverDP X m i; let k := (apxRowMinima X m prev).getD j 0
    prev k + gridCost X m k j
@[simp] theorem apxQuiverDP_two {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m j : ℕ) :
    apxQuiverDP X m 2 j = gridCost X m 0 j := by rfl

/-- SMAWK-computed optimal predecessor index `K[i, j]` in Approximate QUIVER. -/
noncomputable def apxQuiverK {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m i j : ℕ) : ℕ :=
  (apxRowMinima X m (apxQuiverDP X m (i - 1))).getD j 0
theorem apxQuiverK_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m i j : ℕ) :
    apxQuiverK X m i j = (apxRowMinima X m (apxQuiverDP X m (i - 1))).getD j 0 := by rfl

theorem apxQuiverDP_succ {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) {i : ℕ}
    (hi : 2 ≤ i) (j : ℕ) : apxQuiverDP X m (i + 1) j =
      apxQuiverDP X m i (apxQuiverK X m (i + 1) j) +
        gridCost X m (apxQuiverK X m (i + 1) j) j := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩; rw [apxQuiverK_def]; rfl

/-- SMAWK traceback reconstructing the grid quantization set `Q ⊆ gridSet X m`. -/
noncomputable def apxQuiverTrace {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    ℕ → ℕ → Finset ℝ
  | 0, _ => ∅
  | 1, j => {gridPoint X m j}
  | 2, j => {gridPoint X m 0, gridPoint X m j}
  | i + 1, j => insert (gridPoint X m j) (apxQuiverTrace X m i (apxQuiverK X m (i + 1) j))
theorem apxQuiverTrace_succ {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) {i : ℕ}
    (hi : 2 ≤ i) (j : ℕ) : apxQuiverTrace X m (i + 1) j =
      insert (gridPoint X m j) (apxQuiverTrace X m i (apxQuiverK X m (i + 1) j)) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩; rfl

/-- Cardinality bound `(apxQuiverTrace X m s j).card ≤ s` for `2 ≤ s`. -/
theorem apxQuiverTrace_card_le {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    ∀ (s j : ℕ), 2 ≤ s → (apxQuiverTrace X m s j).card ≤ s :=
  trace_card_le_aux X m (apxQuiverK X m) (apxQuiverTrace X m)
    (fun _ ↦ rfl) (fun _ hi j ↦ apxQuiverTrace_succ X m hi j)

/-- Cumulative matrix-entry query count performed by SMAWK in `apxQuiverDP X m s m`. -/
noncomputable def apxQuiverQueries {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | i + 1 => apxQuiverQueries X m i +
      Optimization.smawkQueries (Optimization.dpMatrix (apxQuiverDP X m i) (gridCost X m) 0)
        (Optimization.natRangeList 0 m) (Optimization.natRangeList 0 m)
theorem apxQuiverQueries_succ {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) {i : ℕ}
    (hi : 2 ≤ i) : apxQuiverQueries X m (i + 1) = apxQuiverQueries X m i +
      Optimization.smawkQueries (Optimization.dpMatrix (apxQuiverDP X m i) (gridCost X m) 0)
        (Optimization.natRangeList 0 m) (Optimization.natRangeList 0 m) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩; rfl

private lemma apxRowMinima_step_spec {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ)
    (dp : ℕ → ℝ) {j : ℕ} (hj : j ≤ m) :
    let k := (apxRowMinima X m dp).getD j 0
    k ≤ j ∧ dp k + gridCost X m k j =
      (Finset.Icc 0 j).inf' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le j⟩⟩
        (fun r ↦ dp r + gridCost X m r j) := by
  have hsm := Optimization.quadrangle_dp_step_eq_smawk (gridCost_isQuadrangle X m) dp
    (Nat.zero_le m) j (Nat.zero_le j) hj
  dsimp only at hsm; rcases hsm with ⟨hk_range, _, hinf⟩
  have hlen : (apxRowMinima X m dp).length = m + 1 := by
    rw [apxRowMinima_def, Optimization.smawkRowMinima_length
      ((gridCost_isQuadrangle X m).isTotallyMonotoneMin_dpMatrix dp 0)
      (Optimization.natRangeList_pairwise 0 m) (Optimization.natRangeList_pairwise 0 m)
      (Optimization.natRangeList_ne_nil (Nat.zero_le m)),
      Optimization.natRangeList_length]; omega
  have hidx : j < (apxRowMinima X m dp).length := by omega
  have hgetD : (apxRowMinima X m dp).getD j 0 = (apxRowMinima X m dp)[j]'hidx := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
  simp only [Nat.sub_zero, ← apxRowMinima_def] at hinf hk_range
  change (apxRowMinima X m dp).getD j 0 ≤ j ∧ _; rw [hgetD]; exact ⟨hk_range.2, hinf⟩

/-- Exact step specification for `apxQuiverK`: for `2 ≤ i` and `j ≤ m`, `apxQuiverK X m (i + 1) j`
lies in `[0, j]` and attains the DP recurrence minimum. -/
theorem apxQuiverK_spec {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) {i j : ℕ}
    (hi : 2 ≤ i) (hj : j ≤ m) : apxQuiverK X m (i + 1) j ≤ j ∧ apxQuiverDP X m (i + 1) j =
      apxQuiverDP X m i (apxQuiverK X m (i + 1) j) +
        gridCost X m (apxQuiverK X m (i + 1) j) j := by
  rw [apxQuiverDP_succ X m hi j]
  have hk := apxRowMinima_step_spec X m (apxQuiverDP X m i) hj
  rw [apxQuiverK_def, show i + 1 - 1 = i by omega]; exact ⟨hk.1, rfl⟩

/-- **SMAWK Equivalence for Approximate QUIVER**: for all `s : ℕ` and `j ≤ m`,
`apxQuiverDP X m s j` equals `apxDP X m s j`. -/
theorem apxQuiverDP_eq_apxDP {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    ∀ (s j : ℕ), j ≤ m → apxQuiverDP X m s j = apxDP X m s j
  | 0, _, _ => by rfl
  | 1, _, _ => by rfl
  | 2, _, _ => by rfl
  | i + 1, j, hj => by
    rcases lt_or_ge i 2 with hi_lt | hi_ge
    · interval_cases i <;> rfl
    · have hk := apxRowMinima_step_spec X m (apxQuiverDP X m i) hj
      rw [apxQuiverDP_succ X m hi_ge j, apxQuiverK_def, show i + 1 - 1 = i by omega, hk.2,
        apxDP_succ_eq_inf' X m hi_ge j]
      apply le_antisymm <;> refine (Finset.le_inf'_iff _ _).mpr fun r hr ↦ ?_
      · rw [← apxQuiverDP_eq_apxDP X m i r ((Finset.mem_Icc.mp hr).2.trans hj)]
        exact Finset.inf'_le _ hr
      · rw [apxQuiverDP_eq_apxDP X m i r ((Finset.mem_Icc.mp hr).2.trans hj)]
        exact Finset.inf'_le _ hr

/-- **Correctness of SMAWK Traceback**: for `0 < m` and `2 ≤ s`, `apxQuiverTrace X m s m` is a
covering subset of `gridSet X m` of cardinality `≤ s` attaining `apxQuiverDP X m s m`. -/
theorem apxQuiverTrace_correct {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {m s : ℕ} (hm : 0 < m)
    (hs : 2 ≤ s) : apxQuiverTrace X m s m ⊆ gridSet X m ∧ (apxQuiverTrace X m s m).card ≤ s ∧
      IsCoveringQ (apxQuiverTrace X m s m) X ∧
      asqMSE (apxQuiverTrace X m s m) X = apxQuiverDP X m s m := by
  obtain ⟨hsub, hx0, hxm, _, hsum⟩ := grid_trace_inv X m (apxQuiverDP X m)
    (apxQuiverK X m) (apxQuiverTrace X m) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ hi j ↦ apxQuiverTrace_succ X m hi j) (fun _ hi _ hj ↦ apxQuiverK_spec X m hi hj)
    s hs m le_rfl
  rw [asqMSE_eq_grid_prefix_m hm] at hsum
  exact ⟨hsub, apxQuiverTrace_card_le X m s m hs, isCoveringQ_of_grid_ends hm hx0 hxm, hsum⟩

/-- **Query complexity of Approximate QUIVER**: computing `apxQuiverDP X m s m` performs at most
`24 * (m + 1) * (s - 2)` matrix-entry reads via SMAWK after `O(d)` preprocessing. -/
theorem apxQuiverQueries_le {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    ∀ {s : ℕ}, 2 ≤ s → apxQuiverQueries X m s ≤ 24 * (m + 1) * (s - 2) := by
  intro s hs; obtain ⟨n, rfl⟩ : ∃ n, s = n + 2 := ⟨s - 2, by omega⟩; clear hs
  induction n with
  | zero => simp [apxQuiverQueries]
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, apxQuiverQueries_succ X m (by omega : 2 ≤ n + 2)]
    have hsq := Optimization.smawkQueries_le
      ((gridCost_isQuadrangle X m).isTotallyMonotoneMin_dpMatrix (apxQuiverDP X m (n + 2)) 0)
      (Optimization.natRangeList_pairwise 0 m) (Optimization.natRangeList_pairwise 0 m)
      (Optimization.natRangeList_ne_nil (Nat.zero_le m))
    rw [Optimization.natRangeList_length, show m + 1 - 0 = m + 1 by omega] at hsq
    rw [show n + 2 - 2 = n by omega] at ih
    rw [show n + 2 + 1 - 2 = n + 1 by omega, mul_add, mul_one]; omega

end ApproximateDPAndSmawk

section ApproximationGuarantee

/-- **Approximation Guarantee**: for any `X`, `0 < m`, and `2 ≤ s`,
Approximate QUIVER with `2s - 2` grid quantization values achieves MSE within
`d * (xMax X - xMin X)^2 / (4m^2) ≤ d * ‖X‖^2 / (2m^2)` of `optMSE X s`. -/
theorem apxQuiver_mse_le {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {m s : ℕ}
    (hm : 0 < m) (hs : 2 ≤ s) :
    apxQuiverDP X m (2 * s - 2) m ≤
        optMSE X s + (d : ℝ) * (xMax X - xMin X) ^ 2 / (4 * (m : ℝ) ^ 2) ∧
      optMSE X s + (d : ℝ) * (xMax X - xMin X) ^ 2 / (4 * (m : ℝ) ^ 2) ≤
        optMSE X s + (d : ℝ) * ‖X‖ ^ 2 / (2 * (m : ℝ) ^ 2) := by
  classical
  have hcard_pos : 2 ≤ 2 * s - 2 := by omega
  by_cases hd : 0 < d
  · obtain ⟨Q_opt, hsub_opt, hcard_opt, hcov_opt, hmse_opt⟩ := exists_optimal_subset hd X hs
    let Qt := Q_opt.image (lowerQuant (gridSet X m)) ∪ Q_opt.image (upperQuant (gridSet X m))
    have hmin_gs : xMin X ∈ gridSet X m :=
      (gridPoint_zero X m) ▸ gridPoint_mem_gridSet X (Nat.zero_le m)
    have hmax_gs : xMax X ∈ gridSet X m := (gridPoint_last X hm) ▸ gridPoint_mem_gridSet X le_rfl
    have hq_bds : ∀ q ∈ Q_opt, xMin X ≤ q ∧ q ≤ xMax X := fun q hq ↦ by
      obtain ⟨i, rfl⟩ := mem_coordSet_iff.mp (hsub_opt hq)
      exact ⟨xMin_le_coord X i, coord_le_xMax X i⟩
    refine ⟨?_, ?_⟩
    · by_cases hxmm : xMin X = xMax X
      · have h0 : apxQuiverDP X m (2 * s - 2) m = 0 := by
          rw [apxQuiverDP_eq_apxDP X m _ m le_rfl]
          refine le_antisymm ((apxDP_antitone_level X m le_rfl hcard_pos m).trans_eq ?_)
            (apxDP_nonneg X m hcard_pos m)
          rw [apxDP_two, gridCost_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
          split_ifs with h
          · have heq := le_antisymm ((coord_le_xMax X i).trans hxmm.symm.le) (xMin_le_coord X i)
            rw [gridPoint_last X hm, gridPoint_zero, ← hxmm, heq]; ring
          · rfl
        have hpos : 0 ≤ optMSE X s + (d : ℝ) * (xMax X - xMin X) ^ 2 / (4 * (m : ℝ) ^ 2) := by
          rw [← hmse_opt]; exact add_nonneg (asqMSE_nonneg hcov_opt) (by positivity)
        linarith
      · have hmin_Q : xMin X ∈ Q_opt := by
          obtain ⟨i, hi⟩ := mem_coordSet_iff.mp (xMin_mem_coordSet hd X)
          obtain ⟨q, hq, hqi⟩ := (isCoveringQ_iff.mp hcov_opt i).1
          obtain ⟨j, hj⟩ := mem_coordSet_iff.mp (hsub_opt hq)
          exact (le_antisymm (hi ▸ hqi) (hj ▸ xMin_le_coord X j)) ▸ hq
        have hmax_Q : xMax X ∈ Q_opt := by
          obtain ⟨i, hi⟩ := mem_coordSet_iff.mp (xMax_mem_coordSet hd X)
          obtain ⟨q, hq, hiq⟩ := (isCoveringQ_iff.mp hcov_opt i).2
          obtain ⟨j, hj⟩ := mem_coordSet_iff.mp (hsub_opt hq)
          exact (le_antisymm (hj ▸ coord_le_xMax X j) (hi ▸ hiq)) ▸ hq
        have hsub_t : Qt ⊆ gridSet X m := fun r hr ↦ by
          rcases Finset.mem_union.mp hr with hr | hr <;>
            · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
              first
              | exact lowerQuant_mem ⟨_, hmin_gs, (hq_bds q hq).1⟩
              | exact upperQuant_mem ⟨_, hmax_gs, (hq_bds q hq).2⟩
        have hcov_t : IsCoveringQ Qt X := isCoveringQ_of_grid_ends hm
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
                · subst hq1; simp only [lowerQuant_eq_self hmin_gs, upperQuant_eq_self hmin_gs]
                  exact Finset.mem_union_left _
                    (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
                · by_cases hq2 : q = xMax X
                  · subst hq2; simp only [lowerQuant_eq_self hmax_gs, upperQuant_eq_self hmax_gs]
                    exact Finset.mem_union_left _ (Finset.mem_union_left _
                      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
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
        rw [apxQuiverDP_eq_apxDP X m (2 * s - 2) m le_rfl, apxDP_eq_optGridMSE X hm hcard_pos]
        refine (optGridMSE_le hsub_t hcard_t hcov_t).trans ?_
        have hstep_sq : ∑ _ : Fin d, (gridStep X m ^ 2 / 4) =
            (d : ℝ) * (xMax X - xMin X) ^ 2 / (4 * (m : ℝ) ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul, gridStep_def]; ring
        rw [← hmse_opt, asqMSE_def, asqMSE_def, ← hstep_sq, ← Finset.sum_add_distrib]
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
        have hcell : ∀ {u v : ℝ}, u ∈ Qt → v ∈ Qt → u ≤ X i → X i ≤ v → v - u ≤ gridStep X m →
            (upperQuant Qt (X i) - X i) * (X i - lowerQuant Qt (X i)) ≤
              (b - X i) * (X i - a) + gridStep X m ^ 2 / 4 := by
          intro u v hu hv hux hxv hvw
          have hlow := le_lowerQuant hu hux; have hupp := upperQuant_le hv hxv
          have ham : (upperQuant Qt (X i) - X i) * (X i - lowerQuant Qt (X i)) ≤
              (upperQuant Qt (X i) - lowerQuant Qt (X i)) ^ 2 / 4 := by
            linarith [sq_nonneg (X i - (upperQuant Qt (X i) + lowerQuant Qt (X i)) / 2)]
          have h0 : 0 ≤ upperQuant Qt (X i) - lowerQuant Qt (X i) :=
            sub_nonneg.mpr (h_le_x.trans hx_le)
          have hsq : (upperQuant Qt (X i) - lowerQuant Qt (X i)) ^ 2 ≤ gridStep X m ^ 2 := by
            have hw : upperQuant Qt (X i) - lowerQuant Qt (X i) ≤ gridStep X m := by linarith
            nlinarith [gridStep_nonneg X m]
          linarith
        by_cases h1 : X i < a_hi
        · exact hcell ha_lo_m ha_hi_m (halo.trans hax) h1.le
            (gridPoint_sub_bound X hm ha_bds.1 ha_bds.2)
        · by_cases h2 : b_lo < X i
          · exact hcell hb_lo_m hb_hi_m h2.le (hxb.trans hbhi)
              (gridPoint_sub_bound X hm hb_bds.1 hb_bds.2)
          · have h_low : a ≤ lowerQuant Qt (X i) :=
              hahi.trans (le_lowerQuant ha_hi_m (not_lt.mp h1))
            have h_upp : upperQuant Qt (X i) ≤ b :=
              (upperQuant_le hb_lo_m (not_lt.mp h2)).trans hblo
            have hmul : (upperQuant Qt (X i) - X i) * (X i - lowerQuant Qt (X i)) ≤
                (b - X i) * (X i - a) :=
              mul_le_mul (sub_le_sub_right h_upp (X i)) (sub_le_sub_left h_low (X i))
                (sub_nonneg.mpr h_le_x) (sub_nonneg.mpr hxb)
            have hδ2 : 0 ≤ gridStep X m ^ 2 / 4 := by positivity
            linarith
    · have hspan : (xMax X - xMin X) ^ 2 ≤ 2 * ‖X‖ ^ 2 := by
        obtain ⟨i_min, hi_min⟩ := mem_coordSet_iff.mp (xMin_mem_coordSet hd X)
        obtain ⟨i_max, hi_max⟩ := mem_coordSet_iff.mp (xMax_mem_coordSet hd X)
        have hnorm_sq : ‖X‖ ^ 2 = ∑ i : Fin d, X i ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
        by_cases heq : i_min = i_max
        · rw [← hi_min, ← hi_max, heq, sub_self, zero_pow (by norm_num)]; positivity
        · have hpair : X i_min ^ 2 + X i_max ^ 2 ≤ ‖X‖ ^ 2 := by
            rw [hnorm_sq]
            have hsum := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ ({i_min, i_max} : Finset (Fin d))) (fun i _ _ ↦ sq_nonneg (X i))
            rwa [Finset.sum_pair heq] at hsum
          rw [← hi_min, ← hi_max]; linarith [sq_nonneg (X i_max + X i_min)]
      have hmul := mul_le_mul_of_nonneg_left hspan (Nat.cast_nonneg d)
      have hdiv : (d : ℝ) * (xMax X - xMin X) ^ 2 / (4 * (m : ℝ) ^ 2) ≤
          (d : ℝ) * ‖X‖ ^ 2 / (2 * (m : ℝ) ^ 2) :=
        (div_le_div_of_nonneg_right hmul (by positivity)).trans_eq (by ring)
      linarith
  · obtain rfl : d = 0 := by omega
    have hzero : apxDP X m (2 * s - 2) m = 0 := le_antisymm
      ((apxDP_antitone_level X m le_rfl hcard_pos m).trans (by simp [gridCost_def]))
      (apxDP_nonneg X m hcard_pos m)
    have hopt0 : 0 ≤ optMSE X s := by
      rw [optMSE_def]
      exact le_csInf ⟨asqMSE ∅ X, ∅, ⟨Nat.zero_le s, isCoveringQ_iff.mpr fun i ↦ i.elim0⟩, rfl⟩
        fun _ ⟨_, ⟨_, hQ⟩, hrfl⟩ ↦ hrfl ▸ asqMSE_nonneg hQ
    simp [apxQuiverDP_eq_apxDP X m _ m le_rfl, hzero, hopt0]

/-- Approximation guarantee stated directly on the quantization set
`apxQuiverTrace X m (2 * s - 2) m` output by Approximate QUIVER. -/
theorem apxQuiverTrace_mse_le {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {m s : ℕ}
    (hm : 0 < m) (hs : 2 ≤ s) :
    asqMSE (apxQuiverTrace X m (2 * s - 2) m) X ≤
        optMSE X s + (d : ℝ) * (xMax X - xMin X) ^ 2 / (4 * (m : ℝ) ^ 2) ∧
      optMSE X s + (d : ℝ) * (xMax X - xMin X) ^ 2 / (4 * (m : ℝ) ^ 2) ≤
        optMSE X s + (d : ℝ) * ‖X‖ ^ 2 / (2 * (m : ℝ) ^ 2) := by
  rw [(apxQuiverTrace_correct X hm (by omega : 2 ≤ 2 * s - 2)).2.2.2]
  exact apxQuiver_mse_le X hm hs

/-- Sorted-vector corollary of `apxQuiver_mse_le`, writing `xAt X (d - 1) - xAt X 0`. -/
theorem apxQuiver_mse_le_of_monotone {d : ℕ} (hd : 0 < d) {X : EuclideanSpace ℝ (Fin d)}
    (hX : Monotone X) {m s : ℕ} (hm : 0 < m) (hs : 2 ≤ s) :
    apxQuiverDP X m (2 * s - 2) m ≤
        optMSE X s + (d : ℝ) * (xAt X (d - 1) - xAt X 0) ^ 2 / (4 * (m : ℝ) ^ 2) ∧
      optMSE X s + (d : ℝ) * (xAt X (d - 1) - xAt X 0) ^ 2 / (4 * (m : ℝ) ^ 2) ≤
        optMSE X s + (d : ℝ) * ‖X‖ ^ 2 / (2 * (m : ℝ) ^ 2) := by
  rw [← xMin_eq_xAt_zero hd hX, ← xMax_eq_xAt_last hd hX]; exact apxQuiver_mse_le X hm hs

/-- **vNMSE Approximation Guarantee**: for `X ≠ 0`, `0 < m`, and `2 ≤ s`, Approximate QUIVER with
`2s - 2` grid values adds at most `d / (2m^2)` to the optimal `s`-value vNMSE. -/
theorem apxQuiver_vnmse_le {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX0 : X ≠ 0)
    {m s : ℕ} (hm : 0 < m) (hs : 2 ≤ s) :
    apxQuiverDP X m (2 * s - 2) m / ‖X‖ ^ 2 ≤
      optMSE X s / ‖X‖ ^ 2 + (d : ℝ) / (2 * (m : ℝ) ^ 2) := by
  have hnorm_pos : 0 < ‖X‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hX0)
  have hmse := apxQuiver_mse_le X hm hs
  calc apxQuiverDP X m (2 * s - 2) m / ‖X‖ ^ 2
      ≤ (optMSE X s + (d : ℝ) * ‖X‖ ^ 2 / (2 * (m : ℝ) ^ 2)) / ‖X‖ ^ 2 :=
        div_le_div_of_nonneg_right (hmse.1.trans hmse.2) hnorm_pos.le
    _ = optMSE X s / ‖X‖ ^ 2 + (d : ℝ) / (2 * (m : ℝ) ^ 2) := by field_simp [hnorm_pos.ne']

end ApproximationGuarantee

end Papers.arxiv_2402_03158

end

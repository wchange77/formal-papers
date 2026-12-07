module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeinab Sedaghatjoo, Hossein Hosseinzadeh,
   Bahram Sadeghi Bigham, "Local Binary Pattern(LBP) Optimization for Feature Extraction",
   arXiv:2407.18665 (v1), https://arxiv.org/abs/2407.18665. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Papers.arxiv_2407_18665.LBPCode

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Representation of LBP Feature Extraction and Dataset Averaging

This module formalizes the three-matrix decomposition $F = T E H$ of Local Binary Pattern (LBP)
feature extraction (LBP matrix $E$, tiling matrix $T$, and histogram matrix $H$), the exact
region-bin histogram counting theorem, row/column orthogonality and normalization of $T$ and $H$,
empirical dataset mean linearity $\bar{F} = T \bar{E} H$, and the two-class difference matrix
$\bar{F}_{1,2} = T (\bar{E}_2 - \bar{E}_1) H$ from Sections 3 and 4 of Zeinab Sedaghatjoo,
Hossein Hosseinzadeh, and Bahram Sadeghi Bigham, *Local Binary Pattern(LBP) Optimization for
Feature Extraction* (`arXiv:2407.18665v1`).

## Main declarations

* `Papers.arxiv_2407_18665.lbpMatrix`: one-hot $P \times 256$ LBP matrix $E$ encoding pixel LBP
  codes `codes : Fin P → Fin 256`.
* `Papers.arxiv_2407_18665.tilingMatrix`,
  `Papers.arxiv_2407_18665.normalizedTilingMatrix`: $l \times P$ region indicator matrix $T$ and
  its row-normalized counterpart (`T_norm * T_normᵀ = 1` for pairwise disjoint nonempty regions).
* `Papers.arxiv_2407_18665.histogramMatrix`, `Papers.arxiv_2407_18665.equalHistogramBins`,
  `Papers.arxiv_2407_18665.normalizedHistogramMatrix`: $256 \times m$ histogram indicator matrix
  $H$, equal-width bin partition of `Fin 256`, and column-normalized counterpart
  (`H_norm.IsOrthonormalCols`).
* `Papers.arxiv_2407_18665.lbpFeatures`,
  `Papers.arxiv_2407_18665.lbpFeatures_apply_eq_card`: matrix product $F = T E H$ and proof
  that $(T E H)_{r, k}$ equals the number of pixels in region $\Omega_r$ whose LBP code lies in
  bin $V_k$.
* `Papers.arxiv_2407_18665.meanLBPMatrix`, `Papers.arxiv_2407_18665.mean_lbpFeatures_eq`,
  `Papers.arxiv_2407_18665.classDiffMatrix`,
  `Papers.arxiv_2407_18665.classDiff_lbpFeatures_eq`: empirical dataset mean matrix $\bar{E}$,
  bilinearity $T \bar{E} H = \frac{1}{N} \sum_{i=1}^N T E_i H$, and class-difference feature
  matrix $\bar{F}_{1,2} = T (\bar{E}_2 - \bar{E}_1) H$.

## Source correspondence

Corresponds to `latex3.tex` (`arXiv:2407.18665v1`):
- Section 3 (`\section{Matrix representation of LBP feature extraction}\label{Sec3}`,
  equation `\eqref{F}`, Subsections 3.1–3.3, Figure `\ref{figVec}`, lines 196–284):
  `lbpMatrix`, `tilingMatrix`, `normalizedTilingMatrix`, `histogramMatrix`, `equalHistogramBins`,
  `normalizedHistogramMatrix`, `lbpFeatures`, `lbpFeatures_apply_eq_card`.
- Section 4 (`\section{Motivation and novelty of the paper}\label{Sec4}`, equation `\eqref{AA}`,
  lines 287–321): `meanLBPMatrix`, `mean_lbpFeatures_eq`, `classDiffMatrix`,
  `classDiff_lbpFeatures_eq`, `classDiffMatrix_zero_left`.
-/

@[expose] public section

namespace Papers.arxiv_2407_18665

open scoped Matrix

/-! ### 1. LBP Matrix $E$ -/

section LBPMatrix

/-- One-hot LBP matrix $E \in \mathbb{R}^{P \times 256}$ associated with pixel LBP codes
`codes : Fin P → Fin 256`: entry `(p, b)` equals `1` if `codes p = b` and `0` otherwise. -/
def lbpMatrix {P : ℕ} (codes : Fin P → Fin 256) : Matrix (Fin P) (Fin 256) ℝ :=
  Matrix.of fun p b ↦ if codes p = b then 1 else 0

/-- Definitional expansion of `lbpMatrix`. -/
theorem lbpMatrix_def {P : ℕ} (codes : Fin P → Fin 256) :
    lbpMatrix codes = Matrix.of fun p b ↦ if codes p = b then 1 else 0 := rfl

@[simp, grind =]
theorem lbpMatrix_apply {P : ℕ} (codes : Fin P → Fin 256) (p : Fin P) (b : Fin 256) :
    lbpMatrix codes p b = if codes p = b then 1 else 0 := rfl

/-- Every entry of `lbpMatrix codes` is nonnegative. -/
theorem lbpMatrix_nonneg {P : ℕ} (codes : Fin P → Fin 256) (p : Fin P) (b : Fin 256) :
    0 ≤ lbpMatrix codes p b := by
  simp only [lbpMatrix_apply]
  split_ifs <;> norm_num

/-- Each row of `lbpMatrix codes` sums to `1`. -/
theorem sum_lbpMatrix_row {P : ℕ} (codes : Fin P → Fin 256) (p : Fin P) :
    ∑ b : Fin 256, lbpMatrix codes p b = 1 := by
  simp [lbpMatrix_apply]

/-- The sum of all entries of `lbpMatrix codes` equals the number of pixels `P`. -/
theorem sum_lbpMatrix_total {P : ℕ} (codes : Fin P → Fin 256) :
    ∑ p : Fin P, ∑ b : Fin 256, lbpMatrix codes p b = P := by
  simp

end LBPMatrix

/-! ### 2. Tiling Matrix $T$ and Row Normalization -/

section TilingMatrix

/-- Tiling indicator matrix $T \in \mathbb{R}^{l \times P}$ for sub-regions
`regions : Fin l → Finset (Fin P)`: entry `(r, p)` equals `1` when `p ∈ regions r` and `0`
otherwise. -/
def tilingMatrix {l P : ℕ} (regions : Fin l → Finset (Fin P)) : Matrix (Fin l) (Fin P) ℝ :=
  Matrix.of fun r p ↦ if p ∈ regions r then 1 else 0

/-- Definitional expansion of `tilingMatrix`. -/
theorem tilingMatrix_def {l P : ℕ} (regions : Fin l → Finset (Fin P)) :
    tilingMatrix regions = Matrix.of fun r p ↦ if p ∈ regions r then 1 else 0 := rfl

@[simp, grind =]
theorem tilingMatrix_apply {l P : ℕ} (regions : Fin l → Finset (Fin P)) (r : Fin l) (p : Fin P) :
    tilingMatrix regions r p = if p ∈ regions r then 1 else 0 := rfl

/-- Gram matrix entry `(T * Tᵀ)_{r₁, r₂}` equals the cardinality of `regions r₁ ∩ regions r₂`. -/
theorem tilingMatrix_mul_transpose_apply {l P : ℕ} (regions : Fin l → Finset (Fin P))
    (r₁ r₂ : Fin l) :
    (tilingMatrix regions * (tilingMatrix regions)ᵀ) r₁ r₂ =
      ((regions r₁ ∩ regions r₂).card : ℝ) := by
  rw [Matrix.mul_apply]
  simp only [tilingMatrix_apply, Matrix.transpose_apply, boole_mul, ← ite_and,
    ← Finset.mem_inter, Finset.sum_boole]
  congr 2
  ext x
  simp

/-- When sub-regions are pairwise disjoint, `T * Tᵀ` is diagonal with diagonal entries
`(regions r).card`. -/
theorem tilingMatrix_mul_transpose_eq_diagonal {l P : ℕ} {regions : Fin l → Finset (Fin P)}
    (hdisj : Pairwise (Function.onFun Disjoint regions)) :
    tilingMatrix regions * (tilingMatrix regions)ᵀ =
      Matrix.diagonal fun r : Fin l ↦ ((regions r).card : ℝ) := by
  ext r₁ r₂
  rw [tilingMatrix_mul_transpose_apply, Matrix.diagonal_apply]
  by_cases h : r₁ = r₂
  · subst h
    simp
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h,
      Finset.disjoint_iff_inter_eq_empty.mp (hdisj h)]
    simp

/-- Row-normalized tiling matrix obtained by scaling row `r` of `tilingMatrix regions` by
`1 / √(regions r).card`. -/
noncomputable def normalizedTilingMatrix {l P : ℕ} (regions : Fin l → Finset (Fin P)) :
    Matrix (Fin l) (Fin P) ℝ :=
  Matrix.of fun r p ↦ if p ∈ regions r then (Real.sqrt (regions r).card)⁻¹ else 0

/-- For pairwise disjoint nonempty sub-regions, `normalizedTilingMatrix regions` has orthonormal
rows (`T_norm * T_normᵀ = 1`, equivalently `(T_normᵀ).IsOrthonormalCols`). -/
theorem isOrthonormalCols_transpose_normalizedTilingMatrix {l P : ℕ}
    {regions : Fin l → Finset (Fin P)} (hdisj : Pairwise (Function.onFun Disjoint regions))
    (hne : ∀ r : Fin l, (regions r).Nonempty) :
    (normalizedTilingMatrix regions)ᵀ.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]
  ext r₁ r₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases h : r₁ = r₂
  · subst h
    have hcard_pos : (0 : ℝ) < (regions r₁).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (hne r₁))
    simp only [normalizedTilingMatrix, Matrix.of_apply, Matrix.transpose_apply, ↓reduceIte]
    have hterm : ∀ p : Fin P,
        (if p ∈ regions r₁ then (Real.sqrt (regions r₁).card)⁻¹ else 0) *
          (if p ∈ regions r₁ then (Real.sqrt (regions r₁).card)⁻¹ else 0) =
        if p ∈ regions r₁ then ((regions r₁).card : ℝ)⁻¹ else 0 := by
      intro p
      split_ifs
      · rw [← mul_inv, Real.mul_self_sqrt hcard_pos.le]
      · ring
    simp_rw [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hcard_pos.ne']
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    simp only [normalizedTilingMatrix, Matrix.of_apply, Matrix.transpose_apply]
    by_cases hp₁ : p ∈ regions r₁
    · have hp₂ : p ∉ regions r₂ := Finset.disjoint_left.mp (hdisj h) hp₁
      simp [hp₁, hp₂]
    · simp [hp₁]

end TilingMatrix

/-! ### 3. Histogram Matrix $H$ and Equal-Subinterval Partition -/

section HistogramMatrix

/-- Histogram indicator matrix $H \in \mathbb{R}^{256 \times m}$ associated with bins
`bins : Fin m → Finset (Fin 256)`: entry `(b, k)` equals `1` if `b ∈ bins k` and `0`
otherwise. -/
def histogramMatrix {m : ℕ} (bins : Fin m → Finset (Fin 256)) : Matrix (Fin 256) (Fin m) ℝ :=
  Matrix.of fun b k ↦ if b ∈ bins k then 1 else 0

/-- Definitional expansion of `histogramMatrix`. -/
theorem histogramMatrix_def {m : ℕ} (bins : Fin m → Finset (Fin 256)) :
    histogramMatrix bins = Matrix.of fun b k ↦ if b ∈ bins k then 1 else 0 := rfl

@[simp, grind =]
theorem histogramMatrix_apply {m : ℕ} (bins : Fin m → Finset (Fin 256)) (b : Fin 256) (k : Fin m) :
    histogramMatrix bins b k = if b ∈ bins k then 1 else 0 := rfl

/-- Partition of `Fin 256` into `m` equal-width contiguous intervals
`V_k = {b : Fin 256 | b.1 / (256 / m) = k.1}` when `0 < m` and `m ∣ 256`. -/
def equalHistogramBins (m : ℕ) : Fin m → Finset (Fin 256) :=
  fun k ↦ Finset.univ.filter fun b : Fin 256 ↦ b.1 / (256 / m) = k.1

/-- Distinct bins in `equalHistogramBins m` are disjoint. -/
theorem pairwise_disjoint_equalHistogramBins (m : ℕ) :
    Pairwise (Function.onFun Disjoint (equalHistogramBins m)) := by
  intro k₁ k₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro b hb₁ hb₂
  simp only [equalHistogramBins, Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
  exact hne (Fin.ext (hb₁.symm.trans hb₂))

/-- When `0 < m` and `m ∣ 256`, every bin in `equalHistogramBins m` is nonempty. -/
theorem equalHistogramBins_nonempty {m : ℕ} (hm : 0 < m) (hdvd : m ∣ 256) (k : Fin m) :
    (equalHistogramBins m k).Nonempty := by
  obtain ⟨w, hw⟩ := hdvd
  have hw_eq : 256 / m = w := by
    rw [hw]
    exact Nat.mul_div_cancel_left w hm
  have hw_pos : 0 < w := by
    by_contra h0
    simp only [not_lt, Nat.le_zero] at h0
    subst h0
    omega
  refine ⟨⟨k.1 * w, ?_⟩, ?_⟩
  · calc
      k.1 * w < m * w := Nat.mul_lt_mul_of_pos_right k.2 hw_pos
      _ = 256 := hw.symm
  · simp [equalHistogramBins, hw_eq, Nat.mul_div_cancel _ hw_pos]

/-- Gram matrix entry `(Hᵀ * H)_{k₁, k₂}` equals `(bins k₁ ∩ bins k₂).card`. -/
theorem transpose_histogramMatrix_mul_apply {m : ℕ} (bins : Fin m → Finset (Fin 256))
    (k₁ k₂ : Fin m) :
    ((histogramMatrix bins)ᵀ * histogramMatrix bins) k₁ k₂ =
      ((bins k₁ ∩ bins k₂).card : ℝ) := by
  rw [Matrix.mul_apply]
  simp only [histogramMatrix_apply, Matrix.transpose_apply, boole_mul, ← ite_and,
    ← Finset.mem_inter, Finset.sum_boole]
  congr 2
  ext x
  simp

/-- When histogram bins are pairwise disjoint, `Hᵀ * H` is diagonal with diagonal entries
`(bins k).card`. -/
theorem transpose_histogramMatrix_mul_eq_diagonal {m : ℕ} {bins : Fin m → Finset (Fin 256)}
    (hdisj : Pairwise (Function.onFun Disjoint bins)) :
    (histogramMatrix bins)ᵀ * histogramMatrix bins =
      Matrix.diagonal fun k : Fin m ↦ ((bins k).card : ℝ) := by
  ext k₁ k₂
  rw [transpose_histogramMatrix_mul_apply, Matrix.diagonal_apply]
  by_cases h : k₁ = k₂
  · subst h
    simp
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h,
      Finset.disjoint_iff_inter_eq_empty.mp (hdisj h)]
    simp

/-- Column-normalized histogram matrix obtained by scaling column `k` of `histogramMatrix bins`
by `1 / √(bins k).card`. -/
noncomputable def normalizedHistogramMatrix {m : ℕ} (bins : Fin m → Finset (Fin 256)) :
    Matrix (Fin 256) (Fin m) ℝ :=
  Matrix.of fun b k ↦ if b ∈ bins k then (Real.sqrt (bins k).card)⁻¹ else 0

/-- For pairwise disjoint nonempty histogram bins, `normalizedHistogramMatrix bins` has
orthonormal columns (`H_norm.IsOrthonormalCols`). -/
theorem isOrthonormalCols_normalizedHistogramMatrix {m : ℕ}
    {bins : Fin m → Finset (Fin 256)} (hdisj : Pairwise (Function.onFun Disjoint bins))
    (hne : ∀ k : Fin m, (bins k).Nonempty) :
    (normalizedHistogramMatrix bins).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext k₁ k₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases h : k₁ = k₂
  · subst h
    have hcard_pos : (0 : ℝ) < (bins k₁).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (hne k₁))
    simp only [normalizedHistogramMatrix, Matrix.of_apply, Matrix.transpose_apply, ↓reduceIte]
    have hterm : ∀ b : Fin 256,
        (if b ∈ bins k₁ then (Real.sqrt (bins k₁).card)⁻¹ else 0) *
          (if b ∈ bins k₁ then (Real.sqrt (bins k₁).card)⁻¹ else 0) =
        if b ∈ bins k₁ then ((bins k₁).card : ℝ)⁻¹ else 0 := by
      intro b
      split_ifs
      · rw [← mul_inv, Real.mul_self_sqrt hcard_pos.le]
      · ring
    simp_rw [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hcard_pos.ne']
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp only [normalizedHistogramMatrix, Matrix.of_apply, Matrix.transpose_apply]
    by_cases hb₁ : b ∈ bins k₁
    · have hb₂ : b ∉ bins k₂ := Finset.disjoint_left.mp (hdisj h) hb₁
      simp [hb₁, hb₂]
    · simp [hb₁]

end HistogramMatrix

/-! ### 4. Three-Matrix LBP Feature Factorization $F = T E H$ and Dataset Mean Linearity -/

section FeatureFactorization

/-- Three-matrix LBP feature matrix $F = T E H \in \mathbb{R}^{l \times m}$ extracted from an
$l \times P$ tiling matrix `T`, a $P \times 256$ LBP matrix `E`, and a $256 \times m$ histogram
matrix `H`. -/
def lbpFeatures {l P m : ℕ} (T : Matrix (Fin l) (Fin P) ℝ) (E : Matrix (Fin P) (Fin 256) ℝ)
    (H : Matrix (Fin 256) (Fin m) ℝ) : Matrix (Fin l) (Fin m) ℝ :=
  T * E * H

/-- Definitional expansion of `lbpFeatures`. -/
theorem lbpFeatures_def {l P m : ℕ} (T : Matrix (Fin l) (Fin P) ℝ)
    (E : Matrix (Fin P) (Fin 256) ℝ) (H : Matrix (Fin 256) (Fin m) ℝ) :
    lbpFeatures T E H = T * E * H := rfl

/-- **Three-matrix LBP feature extraction identity**: for tiling indicator
`T = tilingMatrix regions`, one-hot LBP matrix `E = lbpMatrix codes`, and histogram indicator
`H = histogramMatrix bins`, the `(r, k)` entry of $F = T E H$ equals the count of pixels in region
`regions r` whose LBP code lies in histogram bin `bins k`. -/
theorem lbpFeatures_apply_eq_card {l P m : ℕ} (regions : Fin l → Finset (Fin P))
    (codes : Fin P → Fin 256) (bins : Fin m → Finset (Fin 256)) (r : Fin l) (k : Fin m) :
    lbpFeatures (tilingMatrix regions) (lbpMatrix codes) (histogramMatrix bins) r k =
      (((regions r).filter fun p ↦ codes p ∈ bins k).card : ℝ) := by
  rw [lbpFeatures_def, Matrix.mul_apply]
  have hTE : ∀ b : Fin 256,
      (tilingMatrix regions * lbpMatrix codes) r b =
        ∑ p : Fin P, if p ∈ regions r ∧ codes p = b then (1 : ℝ) else 0 := by
    intro b
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [tilingMatrix_apply, lbpMatrix_apply, boole_mul, ite_and]
  simp_rw [hTE, histogramMatrix_apply]
  calc
    ∑ b : Fin 256,
        (∑ p : Fin P, if p ∈ regions r ∧ codes p = b then (1 : ℝ) else 0) *
          (if b ∈ bins k then 1 else 0)
        = ∑ b : Fin 256, ∑ p : Fin P,
            if p ∈ regions r ∧ codes p = b ∧ b ∈ bins k then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          split_ifs <;> simp_all
    _ = ∑ p : Fin P, ∑ b : Fin 256,
          if p ∈ regions r ∧ codes p = b ∧ b ∈ bins k then (1 : ℝ) else 0 :=
        Finset.sum_comm
    _ = ∑ p : Fin P, if p ∈ regions r ∧ codes p ∈ bins k then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hp : p ∈ regions r ∧ codes p ∈ bins k
        · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hp hn, Finset.sum_eq_single (codes p)]
          · simp [hp.1, hp.2]
          · intro b _ hb
            simp [Ne.symm hb]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          split_ifs with hcond
          · exact absurd ⟨hcond.1, hcond.2.1 ▸ hcond.2.2⟩ hp
          · rfl
    _ = (((regions r).filter fun p ↦ codes p ∈ bins k).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum,
          ← Finset.sum_subset (Finset.subset_univ (regions r))
            (fun p _ hp ↦ by simp [hp])]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        simp [hp]

/-- Empirical mean LBP matrix $\bar{E} = \frac{1}{N} \sum_{i=1}^N E_i$ of a dataset of `N`
images. -/
noncomputable def meanLBPMatrix {N P : ℕ} (E : Fin N → Matrix (Fin P) (Fin 256) ℝ) :
    Matrix (Fin P) (Fin 256) ℝ :=
  ((N : ℝ)⁻¹) • ∑ i : Fin N, E i

/-- Definitional expansion of `meanLBPMatrix`. -/
theorem meanLBPMatrix_def {N P : ℕ} (E : Fin N → Matrix (Fin P) (Fin 256) ℝ) :
    meanLBPMatrix E = ((N : ℝ)⁻¹) • ∑ i : Fin N, E i := rfl

/-- **Dataset mean feature linearity**: extracting LBP features with fixed matrices `T` and `H`
from the dataset mean matrix $\bar{E}$ equals the empirical mean $\frac{1}{N} \sum_{i=1}^N F_i$
of the per-image feature matrices $F_i = T E_i H$. -/
theorem mean_lbpFeatures_eq {N l P m : ℕ} (T : Matrix (Fin l) (Fin P) ℝ)
    (E : Fin N → Matrix (Fin P) (Fin 256) ℝ) (H : Matrix (Fin 256) (Fin m) ℝ) :
    lbpFeatures T (meanLBPMatrix E) H = ((N : ℝ)⁻¹) • ∑ i : Fin N, lbpFeatures T (E i) H := by
  simp only [lbpFeatures_def, meanLBPMatrix_def, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]

/-- Two-class difference LBP matrix $\bar{E}_{1,2} = \bar{E}_2 - \bar{E}_1$. -/
def classDiffMatrix {P : ℕ} (E₁ E₂ : Matrix (Fin P) (Fin 256) ℝ) :
    Matrix (Fin P) (Fin 256) ℝ :=
  E₂ - E₁

/-- Definitional expansion of `classDiffMatrix`. -/
theorem classDiffMatrix_def {P : ℕ} (E₁ E₂ : Matrix (Fin P) (Fin 256) ℝ) :
    classDiffMatrix E₁ E₂ = E₂ - E₁ := rfl

/-- Bilinearity of LBP feature extraction on the two-class difference matrix:
$\bar{F}_{1,2} = T (\bar{E}_2 - \bar{E}_1) H = T \bar{E}_2 H - T \bar{E}_1 H$. -/
theorem classDiff_lbpFeatures_eq {l P m : ℕ} (T : Matrix (Fin l) (Fin P) ℝ)
    (E₁ E₂ : Matrix (Fin P) (Fin 256) ℝ) (H : Matrix (Fin 256) (Fin m) ℝ) :
    lbpFeatures T (classDiffMatrix E₁ E₂) H = lbpFeatures T E₂ H - lbpFeatures T E₁ H := by
  simp only [lbpFeatures_def, classDiffMatrix_def, Matrix.mul_sub, Matrix.sub_mul]

/-- Setting the first class matrix $\bar{E}_1 = 0$ and $\bar{E}_2 = \bar{E}$ reduces
`classDiffMatrix 0 E` to `E` (dimension-reduction specialization). -/
@[simp]
theorem classDiffMatrix_zero_left {P : ℕ} (E : Matrix (Fin P) (Fin 256) ℝ) :
    classDiffMatrix 0 E = E :=
  sub_zero E

end FeatureFactorization

end Papers.arxiv_2407_18665

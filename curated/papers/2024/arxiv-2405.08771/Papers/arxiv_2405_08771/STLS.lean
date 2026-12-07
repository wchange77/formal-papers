module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Javier A. Lemus, Benjamin Herrmann,
"Multi-objective SINDy for parameterized model discovery from single transient trajectory data",
arXiv:2405.08771 (v1), https://arxiv.org/abs/2405.08771v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2405_08771.MultiObjective

import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

/-!
# Column-Normalized Variable-Dependent STLS and Multi-Scale Invariances

Formalization under standard Lean axioms of the column-normalized, variable-dependent sequentially
thresholded least-squares (STLS) procedure and its scale-invariance properties from Section 3.3
(Algorithm 1, lines 237–268) of Lemus and Herrmann,
*Multi-objective SINDy for parameterized model discovery from single transient trajectory data*
(`arXiv:2405.08771v1`, `manuscript_arxiv.tex`):

1. **Column max-abs normalization and row rescaling** (Algorithm 1, lines 249–250, 260):
   `colMaxAbs`, `colNormalize`, and `colRescale`; column max-abs formula on row-weighted stacked
   libraries `stackedLibrary Θtr Θatt α`; exact factorization
   `colNormalize Θ * Matrix.diagonal (colMaxAbs Θ) = Θ`; invariance under positive diagonal column
   scaling and positive scalar rescaling; prediction identity
   `Θ * colRescale Θ Ξnorm = colNormalize Θ * Ξnorm`; and full-column-rank preservation.
2. **Variable-dependent per-state thresholding, masked least squares, and multi-objective STLS**
   (Algorithm 1, lines 251–259, and scale-invariance remarks, line 265): statewise peak magnitude
   `stateMaxCoeff`, active mask `varDepMask`, thresholding operator `varDepThreshold`,
   $\alpha$-independence of the column-normalized mask `varDepMask_normalized_indep_of_large_alpha`,
   active-set Moore–Penrose refit `maskedColLS` with Euclidean least-squares optimality and
   noiseless sparse recovery, single-sweep operator `stlsVarDepStep`, complete 5-sweep procedure
   `stlsVarDepAlg`, equationwise nonzero state-scale equivariance (`stlsVarDepStep_smul_col`,
   `stlsVarDepAlg_smul_col`), and global positive data-scale invariance (`stlsVarDepAlg_smul_pos`).
3. **Soft-constraint rank completion and multiscale separation witnesses**: concrete `Fin 2`
   witnesses establishing rank completion and exact recovery by both `musindyObjective` and
   `stlsVarDepAlg` when `Θtr` alone is rank-deficient (`exists_musindy_soft_constraint_witness`),
   and separating variable-dependent thresholding from global thresholding across multiscale
   equations (`varDepMask_preserves_small_scale_equation`).

## Main declarations

- `colMaxAbs`, `colMaxAbs_nonneg`, `abs_apply_le_colMaxAbs`, `colMaxAbs_smul`,
  `colMaxAbs_eq_zero_iff`, `colMaxAbs_stackedLibrary`, `colNormalize`, `abs_colNormalize_le_one`,
  `colNormalize_mul_diagonal`, `colNormalize_mul_diagonal_of_pos`, `colNormalize_smul_pos`,
  `colRescale`, `colRescale_smul_pos`, `colRescale_diagonal_mul`,
  `mul_colRescale_eq_colNormalize_mul`, `injective_mulVec_colNormalize`.
- `stateMaxCoeff`, `stateMaxCoeff_nonneg`, `abs_apply_le_stateMaxCoeff`, `stateMaxCoeff_smul_col`,
  `varDepMask`, `mem_varDepMask_iff`, `varDepMask_smul_col`,
  `varDepMask_normalized_indep_of_large_alpha`, `varDepThreshold`, `varDepThreshold_smul_col`,
  `maskedColLS`, `maskedColLS_eq_zero_of_not_mem`, `isLeastSquares_maskedColLS`,
  `maskedColLS_eq_of_mulVec_eq`, `maskedColLS_smul_right`, `stlsVarDepStep`,
  `stlsVarDepStep_eq_self`, `stlsVarDepStep_smul_col`, `stlsVarDepAlg`, `stlsVarDepAlg_eq_exact`,
  `stlsVarDepAlg_smul_col`, `stlsVarDepAlg_smul_pos`.
- `exists_musindy_soft_constraint_witness`, `varDepMask_preserves_small_scale_equation`.

## Source correspondence

Formalizes `manuscript_arxiv.tex` (`arXiv:2405.08771v1`):
- Section 3.3, Algorithm 1 (`\label{alg}`, lines 237–263): `colMaxAbs`, `colNormalize`,
  `colRescale`, `stateMaxCoeff`, `varDepMask`, `varDepThreshold`, `maskedColLS`, `stlsVarDepStep`,
  `stlsVarDepAlg`, `stlsVarDepAlg_eq_exact`.
- Section 3.3, normalization and variable-dependent thresholding remarks (lines 265–268):
  `colMaxAbs_stackedLibrary`, `colNormalize_mul_diagonal_of_pos`, `colNormalize_smul_pos`,
  `stateMaxCoeff_smul_col`, `varDepMask_smul_col`, `varDepMask_normalized_indep_of_large_alpha`,
  `varDepThreshold_smul_col`, `stlsVarDepStep_smul_col`, `stlsVarDepAlg_smul_col`,
  `stlsVarDepAlg_smul_pos`, `exists_musindy_soft_constraint_witness`,
  `varDepMask_preserves_small_scale_equation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_08771

open Matrix
open scoped Matrix

/-! ### 1. Column Max-Abs Normalization and Row Rescaling -/

section ColumnNormalization

/-- Column max-abs norm vector $v_j = \max_r |\Theta_{r, j}|$ of
$\Theta \in \mathbb{R}^{m \times d}$, guarded by `0` when the row index type `m` is empty. -/
noncomputable def colMaxAbs {m d : Type*} [Fintype m] (Θ : Matrix m d ℝ) (j : d) : ℝ :=
  if h : (Finset.univ : Finset m).Nonempty then Finset.univ.sup' h fun r : m ↦ |Θ r j| else 0

lemma colMaxAbs_def {m d : Type*} [Fintype m] (Θ : Matrix m d ℝ) (j : d) :
    colMaxAbs Θ j =
      if h : (Finset.univ : Finset m).Nonempty then Finset.univ.sup' h fun r : m ↦ |Θ r j|
      else 0 := rfl

/-- Nonnegativity of `colMaxAbs Θ j`. -/
theorem colMaxAbs_nonneg {m d : Type*} [Fintype m] (Θ : Matrix m d ℝ) (j : d) :
    0 ≤ colMaxAbs Θ j := by
  rw [colMaxAbs_def]; split_ifs with hm
  · obtain ⟨r, hr⟩ := hm; exact (abs_nonneg (Θ r j)).trans (Finset.le_sup' (fun r' ↦ |Θ r' j|) hr)
  · exact le_rfl

/-- Every entry magnitude `|Θ r j|` in column `j` is bounded above by `colMaxAbs Θ j`. -/
theorem abs_apply_le_colMaxAbs {m d : Type*} [Fintype m] (Θ : Matrix m d ℝ) (r : m) (j : d) :
    |Θ r j| ≤ colMaxAbs Θ j := by
  have hm : (Finset.univ : Finset m).Nonempty := ⟨r, Finset.mem_univ r⟩
  simp only [colMaxAbs_def, hm, ↓reduceDIte]
  exact Finset.le_sup' (fun r' ↦ |Θ r' j|) (Finset.mem_univ r)

/-- Absolute scalar homogeneity of `colMaxAbs`: `colMaxAbs (c • Θ) j = |c| * colMaxAbs Θ j`. -/
theorem colMaxAbs_smul {m d : Type*} [Fintype m] (c : ℝ) (Θ : Matrix m d ℝ) (j : d) :
    colMaxAbs (c • Θ) j = |c| * colMaxAbs Θ j := by
  rw [colMaxAbs_def, colMaxAbs_def]; split_ifs with hm
  · refine le_antisymm (Finset.sup'_le _ _ fun r _ ↦ ?_) ?_
    · simpa only [Matrix.smul_apply, smul_eq_mul, abs_mul] using
        mul_le_mul_of_nonneg_left (Finset.le_sup' (fun r' ↦ |Θ r' j|) (Finset.mem_univ r))
          (abs_nonneg c)
    · by_cases hc : c = 0
      · subst hc; simp
      · have hpos : 0 < |c| := abs_pos.mpr hc
        rw [← le_div_iff₀' hpos, Finset.sup'_le_iff]; intro r _; rw [le_div_iff₀' hpos]
        simpa only [Matrix.smul_apply, smul_eq_mul, abs_mul] using
          Finset.le_sup' (fun r' ↦ |(c • Θ) r' j|) (Finset.mem_univ r)
  · rw [mul_zero]

/-- `colMaxAbs Θ j = 0` if and only if column `j` of `Θ` vanishes identically. -/
theorem colMaxAbs_eq_zero_iff {m d : Type*} [Fintype m] (Θ : Matrix m d ℝ) (j : d) :
    colMaxAbs Θ j = 0 ↔ ∀ r : m, Θ r j = 0 := by
  refine ⟨fun h r ↦ abs_eq_zero.mp (le_antisymm ((abs_apply_le_colMaxAbs Θ r j).trans_eq h)
    (abs_nonneg _)), fun h ↦ ?_⟩
  rw [colMaxAbs_def]; split_ifs with hm
  · obtain ⟨r, hr⟩ := hm
    refine le_antisymm (Finset.sup'_le _ _ fun r' _ ↦ by simp [h r']) ?_
    simpa [h r] using Finset.le_sup' (fun r' ↦ |Θ r' j|) hr
  · rfl

private lemma colMaxAbs_fromRows {m₁ m₂ d : Type*} [Fintype m₁] [Fintype m₂]
    (A : Matrix m₁ d ℝ) (B : Matrix m₂ d ℝ) (j : d) :
    colMaxAbs (Matrix.fromRows A B) j = max (colMaxAbs A j) (colMaxAbs B j) := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [colMaxAbs_def]; split_ifs with h
    · refine Finset.sup'_le _ _ fun r _ ↦ ?_
      cases r with
      | inl r₁ => exact (abs_apply_le_colMaxAbs A r₁ j).trans (le_max_left _ _)
      | inr r₂ => exact (abs_apply_le_colMaxAbs B r₂ j).trans (le_max_right _ _)
    · exact le_max_of_le_left (colMaxAbs_nonneg A j)
  · rw [colMaxAbs_def]; split_ifs with h₁
    · exact Finset.sup'_le _ _ fun r₁ _ ↦
        by simpa using abs_apply_le_colMaxAbs (Matrix.fromRows A B) (Sum.inl r₁) j
    · exact colMaxAbs_nonneg _ j
  · rw [colMaxAbs_def]; split_ifs with h₂
    · exact Finset.sup'_le _ _ fun r₂ _ ↦
        by simpa using abs_apply_le_colMaxAbs (Matrix.fromRows A B) (Sum.inr r₂) j
    · exact colMaxAbs_nonneg _ j

/-- Column max-abs identity for the row-weighted stacked library `stackedLibrary Θtr Θatt α`. -/
theorem colMaxAbs_stackedLibrary {mtr ratt d : Type*} [Fintype mtr] [Fintype ratt]
    (Θtr : Matrix mtr d ℝ) (Θatt : Matrix ratt d ℝ) (α : ℝ) (j : d) :
    colMaxAbs (stackedLibrary Θtr Θatt α) j =
      max (colMaxAbs Θtr j) (Real.sqrt α * colMaxAbs Θatt j) := by
  rw [stackedLibrary_def, colMaxAbs_fromRows, colMaxAbs_smul, abs_of_nonneg (Real.sqrt_nonneg α)]

/-- Column-normalized library matrix $\Theta\,\mathrm{diag}(v)^{-1}$ defined entrywise by
`colNormalize Θ r j = Θ r j / colMaxAbs Θ j`. -/
noncomputable def colNormalize {m d : Type*} [Fintype m] (Θ : Matrix m d ℝ) : Matrix m d ℝ :=
  Matrix.of fun r j ↦ Θ r j / colMaxAbs Θ j

lemma colNormalize_def {m d : Type*} [Fintype m] (Θ : Matrix m d ℝ) :
    colNormalize Θ = Matrix.of fun r j ↦ Θ r j / colMaxAbs Θ j := rfl
@[simp, grind =] lemma colNormalize_apply {m d : Type*} [Fintype m] (Θ : Matrix m d ℝ)
    (r : m) (j : d) : colNormalize Θ r j = Θ r j / colMaxAbs Θ j := rfl

/-- Every entry of `colNormalize Θ` has absolute value at most `1`. -/
theorem abs_colNormalize_le_one {m d : Type*} [Fintype m] (Θ : Matrix m d ℝ) (r : m) (j : d) :
    |colNormalize Θ r j| ≤ 1 := by
  rw [colNormalize_apply, abs_div, abs_of_nonneg (colMaxAbs_nonneg Θ j)]
  by_cases hv : colMaxAbs Θ j = 0
  · simp [hv]
  · exact (div_le_one (lt_of_le_of_ne (colMaxAbs_nonneg Θ j) (Ne.symm hv))).mpr
      (abs_apply_le_colMaxAbs Θ r j)

/-- Exact matrix factorization `colNormalize Θ * Matrix.diagonal (colMaxAbs Θ) = Θ`, valid for all
`Θ` including zero columns. -/
theorem colNormalize_mul_diagonal {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (Θ : Matrix m d ℝ) : colNormalize Θ * Matrix.diagonal (colMaxAbs Θ) = Θ := by
  ext r j; simp only [Matrix.mul_diagonal, colNormalize_apply]
  by_cases hv : colMaxAbs Θ j = 0
  · simp [hv, (colMaxAbs_eq_zero_iff Θ j).mp hv r]
  · exact div_mul_cancel₀ _ hv

/-- Positive column-scaling invariance of `colNormalize`: right-multiplying `Θ` by a strictly
positive diagonal matrix `Matrix.diagonal s` (`∀ j, 0 < s j`) leaves `colNormalize` unchanged. -/
theorem colNormalize_mul_diagonal_of_pos {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (Θ : Matrix m d ℝ) {s : d → ℝ} (hs : ∀ j, 0 < s j) :
    colNormalize (Θ * Matrix.diagonal s) = colNormalize Θ := by
  ext r j
  have hmax : colMaxAbs (Θ * Matrix.diagonal s) j = s j * colMaxAbs Θ j := by
    rw [colMaxAbs_def, colMaxAbs_def]; split_ifs with hm
    · refine le_antisymm (Finset.sup'_le _ _ fun r' _ ↦ ?_) ?_
      · simp only [Matrix.mul_diagonal, abs_mul, abs_of_pos (hs j)]
        rw [mul_comm |Θ r' j| (s j)]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun r'' ↦ |Θ r'' j|) (Finset.mem_univ r')) (hs j).le
      · rw [← le_div_iff₀' (hs j), Finset.sup'_le_iff]; intro r' _; rw [le_div_iff₀' (hs j)]
        calc s j * |Θ r' j| = |(Θ * Matrix.diagonal s) r' j| := by
              simp [Matrix.mul_diagonal, abs_mul, abs_of_pos (hs j), mul_comm]
          _ ≤ Finset.univ.sup' hm fun r'' ↦ |(Θ * Matrix.diagonal s) r'' j| :=
              Finset.le_sup' (fun r'' ↦ |(Θ * Matrix.diagonal s) r'' j|) (Finset.mem_univ r')
    · rw [mul_zero]
  simp only [colNormalize_apply, Matrix.mul_diagonal, hmax]
  by_cases hv : colMaxAbs Θ j = 0
  · simp [(colMaxAbs_eq_zero_iff Θ j).mp hv r]
  · have hs0 : s j ≠ 0 := (hs j).ne'; field_simp

/-- Positive global scalar invariance of `colNormalize`: scaling `Θ` by `c > 0` leaves
`colNormalize` unchanged. -/
theorem colNormalize_smul_pos {m d : Type*} [Fintype m] {c : ℝ} (hc : 0 < c)
    (Θ : Matrix m d ℝ) : colNormalize (c • Θ) = colNormalize Θ := by
  ext r j
  rw [colNormalize_apply, colNormalize_apply, Matrix.smul_apply, smul_eq_mul, colMaxAbs_smul,
    abs_of_pos hc, mul_div_mul_left _ _ hc.ne']

/-- Row rescaling of normalized coefficients by $\mathrm{diag}(v)^{-1}$, defined entrywise by
`colRescale Θ Ξnorm j i = Ξnorm j i / colMaxAbs Θ j`. -/
noncomputable def colRescale {m d n : Type*} [Fintype m] (Θ : Matrix m d ℝ)
    (Ξnorm : Matrix d n ℝ) : Matrix d n ℝ :=
  Matrix.of fun j i ↦ Ξnorm j i / colMaxAbs Θ j

lemma colRescale_def {m d n : Type*} [Fintype m] (Θ : Matrix m d ℝ) (Ξnorm : Matrix d n ℝ) :
    colRescale Θ Ξnorm = Matrix.of fun j i ↦ Ξnorm j i / colMaxAbs Θ j := rfl
@[simp, grind =] lemma colRescale_apply {m d n : Type*} [Fintype m] (Θ : Matrix m d ℝ)
    (Ξnorm : Matrix d n ℝ) (j : d) (i : n) :
    colRescale Θ Ξnorm j i = Ξnorm j i / colMaxAbs Θ j := rfl

/-- Simultaneous positive scaling of `Θ` and `Ξnorm` by `c > 0` leaves `colRescale` invariant. -/
theorem colRescale_smul_pos {m d n : Type*} [Fintype m] {c : ℝ} (hc : 0 < c)
    (Θ : Matrix m d ℝ) (Ξnorm : Matrix d n ℝ) :
    colRescale (c • Θ) (c • Ξnorm) = colRescale Θ Ξnorm := by
  ext j i
  rw [colRescale_apply, colRescale_apply, Matrix.smul_apply, smul_eq_mul, colMaxAbs_smul,
    abs_of_pos hc, mul_div_mul_left _ _ hc.ne']

/-- Exact cancellation of `Matrix.diagonal (colMaxAbs Θ)` under `colRescale Θ` when all columns of
`Θ` are nonzero (`∀ j, colMaxAbs Θ j ≠ 0`). -/
theorem colRescale_diagonal_mul {m d n : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (Θ : Matrix m d ℝ) (Ξ : Matrix d n ℝ) (hv : ∀ j : d, colMaxAbs Θ j ≠ 0) :
    colRescale Θ (Matrix.diagonal (colMaxAbs Θ) * Ξ) = Ξ := by
  ext j i; rw [colRescale_apply, Matrix.diagonal_mul]; exact mul_div_cancel_left₀ _ (hv j)

/-- Exact prediction identity for column normalization paired with `colRescale`: whenever every
library column is nonzero (`∀ j, colMaxAbs Θ j ≠ 0`),
`Θ * colRescale Θ Ξnorm = colNormalize Θ * Ξnorm`. -/
theorem mul_colRescale_eq_colNormalize_mul {m d n : Type*} [Fintype m] [Fintype d]
    (Θ : Matrix m d ℝ) (Ξnorm : Matrix d n ℝ) (hv : ∀ j, colMaxAbs Θ j ≠ 0) :
    Θ * colRescale Θ Ξnorm = colNormalize Θ * Ξnorm := by
  ext r i; simp only [Matrix.mul_apply, colRescale_apply, colNormalize_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := hv j; field_simp

/-- When every column of `Θ` is nonzero and `Θ.mulVec` is injective, `(colNormalize Θ).mulVec`
is also injective. -/
theorem injective_mulVec_colNormalize {m d : Type*} [Fintype m] [Fintype d]
    {Θ : Matrix m d ℝ} (hΘ : Function.Injective Θ.mulVec) (hv : ∀ j : d, colMaxAbs Θ j ≠ 0) :
    Function.Injective (colNormalize Θ).mulVec := by
  classical
  intro x y hxy
  let D : Matrix d d ℝ := Matrix.diagonal (colMaxAbs Θ)
  have hdet : IsUnit D.det := by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hv j)
  have hΘ_eq : colNormalize Θ = Θ * D⁻¹ := calc
    colNormalize Θ = colNormalize Θ * (D * D⁻¹) := by
      rw [Matrix.mul_nonsing_inv D hdet, Matrix.mul_one]
    _ = (colNormalize Θ * D) * D⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = Θ * D⁻¹ := by rw [colNormalize_mul_diagonal]
  rw [hΘ_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hxy
  simpa only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv D hdet, Matrix.one_mulVec] using
    congrArg (D *ᵥ ·) (hΘ hxy)

end ColumnNormalization

/-! ### 2. Variable-Dependent Per-State Thresholding, Masked Least Squares, and STLS -/

section VariableDependentSTLS

/-- Statewise peak coefficient magnitude $\max_j |\Xi_{j, i}|$ of column `i` of `Ξ`, guarded by
`0` when the candidate index type `d` is empty. -/
noncomputable def stateMaxCoeff {d n : Type*} [Fintype d] (Ξ : Matrix d n ℝ) (i : n) : ℝ :=
  if h : (Finset.univ : Finset d).Nonempty then Finset.univ.sup' h fun j : d ↦ |Ξ j i| else 0

lemma stateMaxCoeff_def {d n : Type*} [Fintype d] (Ξ : Matrix d n ℝ) (i : n) :
    stateMaxCoeff Ξ i =
      if h : (Finset.univ : Finset d).Nonempty then Finset.univ.sup' h fun j : d ↦ |Ξ j i|
      else 0 := rfl

/-- Nonnegativity of `stateMaxCoeff Ξ i`. -/
theorem stateMaxCoeff_nonneg {d n : Type*} [Fintype d] (Ξ : Matrix d n ℝ) (i : n) :
    0 ≤ stateMaxCoeff Ξ i := by
  rw [stateMaxCoeff_def]; split_ifs with hd
  · obtain ⟨j, hj⟩ := hd; exact (abs_nonneg _).trans (Finset.le_sup' (fun j' ↦ |Ξ j' i|) hj)
  · exact le_rfl

/-- Every entry magnitude `|Ξ j i|` in column `i` is bounded above by `stateMaxCoeff Ξ i`. -/
theorem abs_apply_le_stateMaxCoeff {d n : Type*} [Fintype d] (Ξ : Matrix d n ℝ) (j : d) (i : n) :
    |Ξ j i| ≤ stateMaxCoeff Ξ i := by
  have hd : (Finset.univ : Finset d).Nonempty := ⟨j, Finset.mem_univ j⟩
  simp only [stateMaxCoeff_def, hd, ↓reduceDIte]
  exact Finset.le_sup' (fun j' ↦ |Ξ j' i|) (Finset.mem_univ j)

/-- Columnwise absolute scalar homogeneity of `stateMaxCoeff`: scaling each column `col` of `Ξ` by
`c col` multiplies `stateMaxCoeff` at column `i` by `|c i|`. -/
theorem stateMaxCoeff_smul_col {d n : Type*} [Fintype d] (Ξ : Matrix d n ℝ) (c : n → ℝ) (i : n) :
    stateMaxCoeff (Matrix.of fun j col ↦ c col * Ξ j col) i = |c i| * stateMaxCoeff Ξ i := by
  rw [stateMaxCoeff_def, stateMaxCoeff_def]; split_ifs with hd
  · refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
    · simpa only [Matrix.of_apply, abs_mul] using
        mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j' ↦ |Ξ j' i|) (Finset.mem_univ j))
          (abs_nonneg (c i))
    · by_cases hci : c i = 0
      · simp [hci]
      · have hcpos : 0 < |c i| := abs_pos.mpr hci
        rw [← le_div_iff₀' hcpos, Finset.sup'_le_iff]; intro j _; rw [le_div_iff₀' hcpos]
        simpa only [Matrix.of_apply, abs_mul] using
          Finset.le_sup' (fun j' ↦ |(Matrix.of fun r col ↦ c col * Ξ r col) j' i|)
            (Finset.mem_univ j)
  · rw [mul_zero]

/-- Variable-dependent active support mask for state variable `i : n`, retaining candidate `j : d`
iff `lam * stateMaxCoeff Ξ i ≤ |Ξ j i|`. -/
noncomputable def varDepMask {d n : Type*} [Fintype d] (lam : ℝ) (Ξ : Matrix d n ℝ)
    (i : n) : Finset d :=
  @Finset.filter d (fun j ↦ lam * stateMaxCoeff Ξ i ≤ |Ξ j i|) (Classical.decPred _) Finset.univ

lemma varDepMask_def {d n : Type*} [Fintype d] (lam : ℝ) (Ξ : Matrix d n ℝ) (i : n) :
    varDepMask lam Ξ i =
      @Finset.filter d (fun j ↦ lam * stateMaxCoeff Ξ i ≤ |Ξ j i|)
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] lemma mem_varDepMask_iff {d n : Type*} [Fintype d] {lam : ℝ} {Ξ : Matrix d n ℝ}
    {i : n} {j : d} :
    j ∈ varDepMask lam Ξ i ↔ lam * stateMaxCoeff Ξ i ≤ |Ξ j i| := by
  simp [varDepMask_def]

/-- Variable-dependent thresholding operator zeroing entries `(j, i)` that satisfy
`|Ξ j i| < lam * stateMaxCoeff Ξ i`. -/
noncomputable def varDepThreshold {d n : Type*} [Fintype d] (lam : ℝ) (Ξ : Matrix d n ℝ) :
    Matrix d n ℝ :=
  Matrix.of fun j i ↦ if |Ξ j i| < lam * stateMaxCoeff Ξ i then 0 else Ξ j i

lemma varDepThreshold_def {d n : Type*} [Fintype d] (lam : ℝ) (Ξ : Matrix d n ℝ) :
    varDepThreshold lam Ξ =
      Matrix.of fun j i ↦ if |Ξ j i| < lam * stateMaxCoeff Ξ i then 0 else Ξ j i := rfl
@[simp, grind =] lemma varDepThreshold_apply {d n : Type*} [Fintype d] (lam : ℝ) (Ξ : Matrix d n ℝ)
    (j : d) (i : n) :
    varDepThreshold lam Ξ j i =
      if |Ξ j i| < lam * stateMaxCoeff Ξ i then 0 else Ξ j i := rfl

/-- Scale invariance of `varDepMask`: multiplying each state column `col` independently by any
nonzero scalar `c col ≠ 0` leaves `varDepMask` unchanged. -/
theorem varDepMask_smul_col {d n : Type*} [Fintype d] (lam : ℝ) (Ξ : Matrix d n ℝ)
    (c : n → ℝ) (hc : ∀ i, c i ≠ 0) (i : n) :
    varDepMask lam (Matrix.of fun j col ↦ c col * Ξ j col) i = varDepMask lam Ξ i := by
  ext j
  simp only [mem_varDepMask_iff, Matrix.of_apply, stateMaxCoeff_smul_col, abs_mul]
  rw [mul_left_comm lam |c i| (stateMaxCoeff Ξ i)]
  exact mul_le_mul_iff_right₀ (abs_pos.mpr (hc i))

/-- Column normalization eliminates $\alpha$-dependence of `varDepMask` in the attractor-dominated
regime: whenever `0 < α` and `∀ j, colMaxAbs Θtr j ≤ Real.sqrt α * colMaxAbs Θatt j`, the active
mask of `Matrix.diagonal (colMaxAbs (stackedLibrary Θtr Θatt α)) * Ξ` equals that of
`Matrix.diagonal (colMaxAbs Θatt) * Ξ` at fixed `lam`. -/
theorem varDepMask_normalized_indep_of_large_alpha {mtr ratt d n : Type*}
    [Fintype mtr] [Fintype ratt] [Fintype d] [DecidableEq d]
    (Θtr : Matrix mtr d ℝ) (Θatt : Matrix ratt d ℝ) (Ξ : Matrix d n ℝ)
    {α : ℝ} (hα : 0 < α)
    (hdom : ∀ j : d, colMaxAbs Θtr j ≤ Real.sqrt α * colMaxAbs Θatt j)
    (lam : ℝ) (i : n) :
    varDepMask lam (Matrix.diagonal (colMaxAbs (stackedLibrary Θtr Θatt α)) * Ξ) i =
      varDepMask lam (Matrix.diagonal (colMaxAbs Θatt) * Ξ) i := by
  have hmat : Matrix.diagonal (colMaxAbs (stackedLibrary Θtr Θatt α)) * Ξ =
      Matrix.of fun j col ↦ Real.sqrt α * (Matrix.diagonal (colMaxAbs Θatt) * Ξ) j col := by
    ext j col
    rw [Matrix.diagonal_mul, Matrix.of_apply, Matrix.diagonal_mul, colMaxAbs_stackedLibrary,
      max_eq_right (hdom j), mul_assoc]
  rw [hmat]
  exact varDepMask_smul_col lam (Matrix.diagonal (colMaxAbs Θatt) * Ξ)
    (fun _ ↦ Real.sqrt α) (fun _ ↦ (Real.sqrt_pos.mpr hα).ne') i

/-- Equationwise nonzero scale equivariance of `varDepThreshold`: scaling each state column `col`
by `c col ≠ 0` commutes with `varDepThreshold lam`. -/
theorem varDepThreshold_smul_col {d n : Type*} [Fintype d] (lam : ℝ) (Ξ : Matrix d n ℝ)
    (c : n → ℝ) (hc : ∀ i, c i ≠ 0) :
    varDepThreshold lam (Matrix.of fun j col ↦ c col * Ξ j col) =
      Matrix.of fun j col ↦ c col * varDepThreshold lam Ξ j col := by
  ext j i
  simp only [varDepThreshold_apply, Matrix.of_apply, stateMaxCoeff_smul_col, abs_mul]
  have hlt : |c i| * |Ξ j i| < lam * (|c i| * stateMaxCoeff Ξ i) ↔
      |Ξ j i| < lam * stateMaxCoeff Ξ i := by
    rw [mul_left_comm lam |c i| (stateMaxCoeff Ξ i)]
    exact mul_lt_mul_iff_right₀ (abs_pos.mpr (hc i))
  simp only [hlt]
  split_ifs
  · exact (mul_zero (c i)).symm
  · rfl

/-- Active-set masked least-squares refit of a single state column onto `S : Finset d`, returning
the Moore–Penrose minimum-norm least-squares vector supported on `S`. -/
noncomputable def maskedColLS {m d : Type*} [Fintype m] [DecidableEq d]
    (Θ : Matrix m d ℝ) (y : m → ℝ) (S : Finset d) : d → ℝ :=
  let ΘS : Matrix m S ℝ := Matrix.of fun r j ↦ Θ r j.1
  let cS : S → ℝ := ΘS.pinv *ᵥ y
  fun j ↦ if hj : j ∈ S then cS ⟨j, hj⟩ else 0

lemma maskedColLS_def {m d : Type*} [Fintype m] [DecidableEq d]
    (Θ : Matrix m d ℝ) (y : m → ℝ) (S : Finset d) :
    maskedColLS Θ y S = fun j ↦
      if hj : j ∈ S then ((Matrix.of fun r (k : S) ↦ Θ r k.1).pinv *ᵥ y) ⟨j, hj⟩ else 0 := rfl

/-- `maskedColLS Θ y S` vanishes outside the active support set `S`. -/
theorem maskedColLS_eq_zero_of_not_mem {m d : Type*} [Fintype m] [DecidableEq d]
    (Θ : Matrix m d ℝ) (y : m → ℝ) {S : Finset d} {j : d} (hj : j ∉ S) :
    maskedColLS Θ y S j = 0 := by simp [maskedColLS_def, hj]

/-- Right scalar homogeneity of `maskedColLS`: scaling the target vector `y` by `c : ℝ` scales
`maskedColLS Θ y S` by `c`. -/
theorem maskedColLS_smul_right {m d : Type*} [Fintype m] [DecidableEq d]
    (Θ : Matrix m d ℝ) (c : ℝ) (y : m → ℝ) (S : Finset d) :
    maskedColLS Θ (c • y) S = c • maskedColLS Θ y S := by
  ext j
  dsimp only [maskedColLS_def, Pi.smul_apply, smul_eq_mul]
  split_ifs with hj <;> simp [Matrix.mulVec_smul]

/-- Exact masked least-squares optimality of `maskedColLS Θ y S`: `maskedColLS Θ y S` vanishes
outside `S` and minimizes `‖Θ *ᵥ ξ - y‖_2` over all `ξ` supported on `S`. -/
theorem isLeastSquares_maskedColLS {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (Θ : Matrix m d ℝ) (y : m → ℝ) (S : Finset d) :
    (∀ j ∉ S, maskedColLS Θ y S j = 0) ∧
      ∀ ξ : d → ℝ, (∀ j ∉ S, ξ j = 0) →
        ‖WithLp.toLp 2 (Θ *ᵥ maskedColLS Θ y S - y)‖ ≤ ‖WithLp.toLp 2 (Θ *ᵥ ξ - y)‖ := by
  classical
  refine ⟨fun j hj ↦ maskedColLS_eq_zero_of_not_mem Θ y hj, fun ξ hξ ↦ ?_⟩
  let ΘS : Matrix m S ℝ := Matrix.of fun r j ↦ Θ r j.1
  let vS : S → ℝ := ΘS.pinv *ᵥ y
  let cStar : EuclideanSpace ℝ S := ΘS.pinv.toEuclideanLin (WithLp.toLp 2 y)
  let cξ : EuclideanSpace ℝ S := WithLp.toLp 2 fun j : S ↦ ξ j.1
  have hmin := Matrix.isLeastSquaresSol_pinv ΘS (WithLp.toLp 2 y) cξ
  have hcStar : cStar.ofLp = vS := by simp [cStar, vS, Matrix.toLpLin_apply]
  have huniv : (Finset.univ : Finset S) = S.attach := by ext k; simp
  have h1 : Θ *ᵥ maskedColLS Θ y S = ΘS *ᵥ cStar.ofLp := by
    rw [hcStar]; ext r; rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, maskedColLS_def]
    have hsub : (∑ j : d, Θ r j * if hj : j ∈ S then vS ⟨j, hj⟩ else 0) =
        ∑ j ∈ S, (if hj : j ∈ S then Θ r j * vS ⟨j, hj⟩ else 0) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
      · intro j _ hj; simp [hj]
    rw [hsub, ← Finset.sum_attach S, ← huniv]
    exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [ΘS, hj]
  have h2 : Θ *ᵥ ξ = ΘS *ᵥ cξ.ofLp := by
    ext r; simp only [Matrix.mulVec, dotProduct, cξ, ΘS, Matrix.of_apply]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ by simp [hξ j hj])]
    exact (Finset.sum_coe_sort S fun j ↦ Θ r j * ξ j).symm
  have h_eq1 : WithLp.toLp 2 (Θ *ᵥ maskedColLS Θ y S - y) =
      ΘS.toEuclideanLin cStar - WithLp.toLp 2 y := by
    apply WithLp.ofLp_injective 2; simpa [Matrix.toLpLin_apply] using congrArg (· - y) h1
  have h_eq2 : WithLp.toLp 2 (Θ *ᵥ ξ - y) = ΘS.toEuclideanLin cξ - WithLp.toLp 2 y := by
    apply WithLp.ofLp_injective 2; simpa [Matrix.toLpLin_apply] using congrArg (· - y) h2
  rwa [h_eq1, h_eq2]

/-- If `Θ *ᵥ ξ = y`, `Θ.mulVec` is injective, and every nonzero coordinate of `ξ` belongs to `S`,
then `maskedColLS Θ y S = ξ`. -/
theorem maskedColLS_eq_of_mulVec_eq {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    {Θ : Matrix m d ℝ} (hΘ : Function.Injective Θ.mulVec)
    {y : m → ℝ} {ξ : d → ℝ} {S : Finset d} (hxy : Θ *ᵥ ξ = y) (hsupp : ∀ j, ξ j ≠ 0 → j ∈ S) :
    maskedColLS Θ y S = ξ := by
  have hzero : ∀ j ∉ S, ξ j = 0 := fun j hj ↦ by_contra fun hne ↦ hj (hsupp j hne)
  have hle := (isLeastSquares_maskedColLS Θ y S).2 ξ hzero
  rw [hxy, sub_self, WithLp.toLp_zero, norm_zero] at hle
  have hres0 : ‖WithLp.toLp 2 (Θ *ᵥ maskedColLS Θ y S - y)‖ = 0 :=
    le_antisymm hle (norm_nonneg _)
  have hmul : Θ *ᵥ maskedColLS Θ y S = y :=
    sub_eq_zero.mp (congrArg WithLp.ofLp (norm_eq_zero.mp hres0))
  exact hΘ (hmul.trans hxy.symm)

/-- One variable-dependent STLS sweep: for each state variable `i : n`, compute the active mask
`varDepMask lam Ξ i` and refit column `i` onto `Θ` by `maskedColLS`. -/
noncomputable def stlsVarDepStep {m d n : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (Xdot : Matrix m n ℝ) (Θ : Matrix m d ℝ) (lam : ℝ) (Ξ : Matrix d n ℝ) : Matrix d n ℝ :=
  Matrix.of fun j i ↦ maskedColLS Θ (Xdot.col i) (varDepMask lam Ξ i) j

lemma stlsVarDepStep_def {m d n : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (Xdot : Matrix m n ℝ) (Θ : Matrix m d ℝ) (lam : ℝ) (Ξ : Matrix d n ℝ) :
    stlsVarDepStep Xdot Θ lam Ξ =
      Matrix.of fun j i ↦ maskedColLS Θ (Xdot.col i) (varDepMask lam Ξ i) j := rfl
@[simp, grind =] lemma stlsVarDepStep_apply {m d n : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (Xdot : Matrix m n ℝ) (Θ : Matrix m d ℝ) (lam : ℝ) (Ξ : Matrix d n ℝ) (j : d) (i : n) :
    stlsVarDepStep Xdot Θ lam Ξ j i = maskedColLS Θ (Xdot.col i) (varDepMask lam Ξ i) j := rfl

/-- Exact fixed-point property for `stlsVarDepStep`: if `Θ * Ξ = Xdot`, `Θ.mulVec` is injective,
and every nonzero coefficient satisfies `lam * stateMaxCoeff Ξ i ≤ |Ξ j i|`, then `stlsVarDepStep`
fixes `Ξ`. -/
theorem stlsVarDepStep_eq_self {m d n : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    {Xdot : Matrix m n ℝ} {Θ : Matrix m d ℝ}
    (hΘ : Function.Injective Θ.mulVec) {lam : ℝ} {Ξ : Matrix d n ℝ}
    (hexact : Θ * Ξ = Xdot) (hthresh : ∀ j i, Ξ j i ≠ 0 → lam * stateMaxCoeff Ξ i ≤ |Ξ j i|) :
    stlsVarDepStep Xdot Θ lam Ξ = Ξ := by
  ext j i; rw [stlsVarDepStep_apply]
  have hcol : Θ *ᵥ Ξ.col i = Xdot.col i := by rw [← Matrix.col_mul_eq_mulVec_col, hexact]
  have hS : ∀ r, Ξ.col i r ≠ 0 → r ∈ varDepMask lam Ξ i := fun r hr ↦
    mem_varDepMask_iff.mpr (hthresh r i hr)
  exact congrFun (maskedColLS_eq_of_mulVec_eq hΘ hcol hS) j

/-- Equationwise nonzero scale equivariance of `stlsVarDepStep`: scaling each state equation column
`col` of `Xdot` and `Ξ` independently by `c col ≠ 0` scales column `col` of
`stlsVarDepStep Xdot Θ lam Ξ` by `c col` at fixed threshold knob `lam`. -/
theorem stlsVarDepStep_smul_col {m d n : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (Xdot : Matrix m n ℝ) (Θ : Matrix m d ℝ) (lam : ℝ) (Ξ : Matrix d n ℝ)
    (c : n → ℝ) (hc : ∀ i, c i ≠ 0) :
    stlsVarDepStep (Matrix.of fun r col ↦ c col * Xdot r col) Θ lam
        (Matrix.of fun j col ↦ c col * Ξ j col) =
      Matrix.of fun j col ↦ c col * stlsVarDepStep Xdot Θ lam Ξ j col := by
  ext j i
  have hcol : (Matrix.of fun r col ↦ c col * Xdot r col).col i = c i • Xdot.col i := by
    ext r; simp [Matrix.col_apply]
  rw [stlsVarDepStep_apply, Matrix.of_apply, stlsVarDepStep_apply, hcol,
    varDepMask_smul_col lam Ξ c hc i, maskedColLS_smul_right, Pi.smul_apply, smul_eq_mul]

private lemma iterate_stlsVarDepStep_smul_col {m d n : Type*} [Fintype m] [Fintype d]
    [DecidableEq d] (Xdot : Matrix m n ℝ) (Θ : Matrix m d ℝ) (lam : ℝ)
    (c : n → ℝ) (hc : ∀ i, c i ≠ 0) (k : ℕ) (Ξ : Matrix d n ℝ) :
    (stlsVarDepStep (Matrix.of fun r col ↦ c col * Xdot r col) Θ lam)^[k]
        (Matrix.of fun j col ↦ c col * Ξ j col) =
      Matrix.of fun j col ↦ c col * ((stlsVarDepStep Xdot Θ lam)^[k] Ξ) j col := by
  have hsc : Function.Semiconj
      (fun M : Matrix d n ℝ ↦ Matrix.of fun j col ↦ c col * M j col)
      (stlsVarDepStep Xdot Θ lam)
      (stlsVarDepStep (Matrix.of fun r col ↦ c col * Xdot r col) Θ lam) :=
    fun M ↦ (stlsVarDepStep_smul_col Xdot Θ lam M c hc).symm
  exact (hsc.iterate_right k Ξ).symm

/-- Complete multi-objective STLS procedure: form `stackedDeriv Xtrdot Xattdot α` and
`stackedLibrary Θtr Θatt α`, normalize columns by `colNormalize`, initialize with the
Moore–Penrose least-squares matrix `Θnorm.pinv * Xdot`, iterate `stlsVarDepStep` 5 times, and
rescale rows by `colRescale`. -/
noncomputable def stlsVarDepAlg {mtr ratt d n : Type*}
    [Fintype mtr] [Fintype ratt] [Fintype d] [DecidableEq d]
    (Xtrdot : Matrix mtr n ℝ) (Θtr : Matrix mtr d ℝ)
    (Xattdot : Matrix ratt n ℝ) (Θatt : Matrix ratt d ℝ) (α lam : ℝ) : Matrix d n ℝ :=
  let Xdot := stackedDeriv Xtrdot Xattdot α
  let Θ := stackedLibrary Θtr Θatt α
  let Θnorm := colNormalize Θ
  colRescale Θ ((stlsVarDepStep Xdot Θnorm lam)^[5] (Θnorm.pinv * Xdot))

lemma stlsVarDepAlg_def {mtr ratt d n : Type*}
    [Fintype mtr] [Fintype ratt] [Fintype d] [DecidableEq d]
    (Xtrdot : Matrix mtr n ℝ) (Θtr : Matrix mtr d ℝ)
    (Xattdot : Matrix ratt n ℝ) (Θatt : Matrix ratt d ℝ) (α lam : ℝ) :
    stlsVarDepAlg Xtrdot Θtr Xattdot Θatt α lam =
      colRescale (stackedLibrary Θtr Θatt α)
        ((stlsVarDepStep (stackedDeriv Xtrdot Xattdot α)
          (colNormalize (stackedLibrary Θtr Θatt α)) lam)^[5]
          ((colNormalize (stackedLibrary Θtr Θatt α)).pinv *
            stackedDeriv Xtrdot Xattdot α)) := rfl

/-- Exact recovery guarantee for `stlsVarDepAlg`: when `stackedLibrary Θtr Θatt α` has nonzero
columns and full column rank, and an exact sparse model
`stackedLibrary Θtr Θatt α * Ξtrue = stackedDeriv Xtrdot Xattdot α` exists whose column-scaled
entries survive variable-dependent thresholding at `lam`, `stlsVarDepAlg` recovers `Ξtrue`
identically. -/
theorem stlsVarDepAlg_eq_exact {mtr ratt d n : Type*}
    [Fintype mtr] [Fintype ratt] [Fintype d] [DecidableEq d]
    {Xtrdot : Matrix mtr n ℝ} {Θtr : Matrix mtr d ℝ}
    {Xattdot : Matrix ratt n ℝ} {Θatt : Matrix ratt d ℝ}
    {α lam : ℝ} {Ξtrue : Matrix d n ℝ}
    (hv : ∀ j : d, colMaxAbs (stackedLibrary Θtr Θatt α) j ≠ 0)
    (hΘinj : Function.Injective (stackedLibrary Θtr Θatt α).mulVec)
    (hexact : stackedLibrary Θtr Θatt α * Ξtrue = stackedDeriv Xtrdot Xattdot α)
    (hthresh : ∀ j i, Ξtrue j i ≠ 0 →
      lam * stateMaxCoeff (Matrix.diagonal (colMaxAbs (stackedLibrary Θtr Θatt α)) * Ξtrue) i ≤
        |colMaxAbs (stackedLibrary Θtr Θatt α) j * Ξtrue j i|) :
    stlsVarDepAlg Xtrdot Θtr Xattdot Θatt α lam = Ξtrue := by
  let Xdot := stackedDeriv Xtrdot Xattdot α
  let Θ := stackedLibrary Θtr Θatt α
  let Θnorm := colNormalize Θ
  let Ξnorm := Matrix.diagonal (colMaxAbs Θ) * Ξtrue
  have hΘnorm_inj : Function.Injective Θnorm.mulVec := injective_mulVec_colNormalize hΘinj hv
  have hnorm_exact : Θnorm * Ξnorm = Xdot := by
    dsimp only [Θnorm, Ξnorm]; rw [← Matrix.mul_assoc, colNormalize_mul_diagonal]; exact hexact
  have hpinv : (colNormalize Θ).pinv * Xdot = Ξnorm := by
    have hmul : Θnorm * (Θnorm.pinv * Xdot) = Θnorm * Ξnorm := calc
      Θnorm * (Θnorm.pinv * Xdot) = (Θnorm * Θnorm.pinv * Θnorm) * Ξnorm := by
        rw [← hnorm_exact]; simp only [Matrix.mul_assoc]
      _ = Θnorm * Ξnorm := by rw [Matrix.mul_pinv_mul_self]
    ext j i
    have hcol : Θnorm *ᵥ (Θnorm.pinv * Xdot).col i = Θnorm *ᵥ Ξnorm.col i := by
      rw [← Matrix.col_mul_eq_mulVec_col, ← Matrix.col_mul_eq_mulVec_col, hmul]
    exact congrFun (hΘnorm_inj hcol) j
  have hfix : stlsVarDepStep Xdot (colNormalize Θ) lam Ξnorm = Ξnorm := by
    refine stlsVarDepStep_eq_self hΘnorm_inj hnorm_exact fun j i hne ↦ ?_
    have hΞ_ne : Ξtrue j i ≠ 0 := fun h0 ↦ hne (by simp [Ξnorm, h0])
    simpa only [Ξnorm, Matrix.diagonal_mul] using hthresh j i hΞ_ne
  rw [stlsVarDepAlg_def, hpinv, Function.iterate_fixed hfix 5]
  exact colRescale_diagonal_mul Θ Ξtrue hv

/-- End-to-end equationwise nonzero scale equivariance of `stlsVarDepAlg`: scaling each state
derivative column `col` of `Xtrdot` and `Xattdot` independently by `c col ≠ 0` scales column `col`
of `stlsVarDepAlg` by `c col` at fixed `(α, lam)`. -/
theorem stlsVarDepAlg_smul_col {mtr ratt d n : Type*}
    [Fintype mtr] [Fintype ratt] [Fintype d] [DecidableEq d]
    (Xtrdot : Matrix mtr n ℝ) (Θtr : Matrix mtr d ℝ)
    (Xattdot : Matrix ratt n ℝ) (Θatt : Matrix ratt d ℝ)
    (α lam : ℝ) (c : n → ℝ) (hc : ∀ i, c i ≠ 0) :
    stlsVarDepAlg (Matrix.of fun r col ↦ c col * Xtrdot r col) Θtr
        (Matrix.of fun r col ↦ c col * Xattdot r col) Θatt α lam =
      Matrix.of fun j col ↦ c col * (stlsVarDepAlg Xtrdot Θtr Xattdot Θatt α lam) j col := by
  let Xdot := stackedDeriv Xtrdot Xattdot α
  let Θ := stackedLibrary Θtr Θatt α
  have hXdot : stackedDeriv (Matrix.of fun r col ↦ c col * Xtrdot r col)
      (Matrix.of fun r col ↦ c col * Xattdot r col) α =
      Matrix.of fun r col ↦ c col * Xdot r col := by
    dsimp only [Xdot]; rw [stackedDeriv_def, stackedDeriv_def]
    ext (r | r) col <;> simp [mul_left_comm]
  have hpinv : (colNormalize Θ).pinv * (Matrix.of fun r col ↦ c col * Xdot r col) =
      Matrix.of fun j col ↦ c col * ((colNormalize Θ).pinv * Xdot) j col := by
    ext j col; simp only [Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [stlsVarDepAlg_def, stlsVarDepAlg_def, hXdot, hpinv,
    iterate_stlsVarDepStep_smul_col Xdot (colNormalize Θ) lam c hc 5]
  ext j col; simp only [colRescale_apply, Matrix.of_apply]; exact mul_div_assoc _ _ _

/-- Global positive weight and amplitude invariance of `stlsVarDepAlg`: scaling all four data
matrices `(Xtrdot, Θtr, Xattdot, Θatt)` by any `c > 0` leaves `stlsVarDepAlg` unchanged at fixed
`(α, lam)`. -/
theorem stlsVarDepAlg_smul_pos {mtr ratt d n : Type*}
    [Fintype mtr] [Fintype ratt] [Fintype d] [DecidableEq d]
    (Xtrdot : Matrix mtr n ℝ) (Θtr : Matrix mtr d ℝ)
    (Xattdot : Matrix ratt n ℝ) (Θatt : Matrix ratt d ℝ)
    (α lam : ℝ) {c : ℝ} (hc : 0 < c) :
    stlsVarDepAlg (c • Xtrdot) (c • Θtr) (c • Xattdot) (c • Θatt) α lam =
      stlsVarDepAlg Xtrdot Θtr Xattdot Θatt α lam := by
  let Xdot := stackedDeriv Xtrdot Xattdot α
  let Θ := stackedLibrary Θtr Θatt α
  have hXdot : stackedDeriv (c • Xtrdot) (c • Xattdot) α = c • Xdot := by
    dsimp only [Xdot]; rw [stackedDeriv_def, stackedDeriv_def]
    ext (r | r) col <;> simp [mul_left_comm]
  have hΘ : stackedLibrary (c • Θtr) (c • Θatt) α = c • Θ := by
    dsimp only [Θ]; rw [stackedLibrary_def, stackedLibrary_def]
    ext (r | r) j <;> simp [mul_left_comm]
  have hX_eq : c • Xdot = Matrix.of fun r col ↦ (fun _ : n ↦ c) col * Xdot r col := by
    ext r col; simp
  have hP_eq : c • ((colNormalize Θ).pinv * Xdot) =
      Matrix.of fun j col ↦ (fun _ : n ↦ c) col * ((colNormalize Θ).pinv * Xdot) j col := by
    ext j col; simp
  have hiter : (stlsVarDepStep (c • Xdot) (colNormalize Θ) lam)^[5]
        (c • ((colNormalize Θ).pinv * Xdot)) =
      c • ((stlsVarDepStep Xdot (colNormalize Θ) lam)^[5] ((colNormalize Θ).pinv * Xdot)) := by
    rw [hX_eq, hP_eq,
      iterate_stlsVarDepStep_smul_col Xdot (colNormalize Θ) lam (fun _ ↦ c) (fun _ ↦ hc.ne') 5]
    ext j col; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [stlsVarDepAlg_def, stlsVarDepAlg_def, hXdot, hΘ, colNormalize_smul_pos hc Θ,
    Matrix.mul_smul, hiter, colRescale_smul_pos hc]

end VariableDependentSTLS

/-! ### 3. Concrete Non-Vacuity and Multiscale Separation Witnesses -/

section Witnesses

open scoped Matrix.Norms.Frobenius

/-- Concrete `Fin 2 × Fin 2` witness where the single-transient library `Θtr` alone is
rank-deficient, while combining `Θtr` with fixed-point attractor rows `Θatt` makes
`Matrix.fromRows Θtr Θatt` injective, uniquely identifies `Ξtrue` as the global minimizer of
`musindyObjective` at `α = 1, lam = 0`, and yields exact recovery by `stlsVarDepAlg` at `α = 1`
for every threshold `lam ≤ 1`. -/
theorem exists_musindy_soft_constraint_witness :
    let Xtrdot : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![2]]
    let Θtr : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![2, 2]]
    let Xattdot : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![0]]
    let Θatt : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 2]]
    let Ξtrue : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    (¬ Function.Injective Θtr.mulVec) ∧
    (Function.Injective (Matrix.fromRows Θtr Θatt).mulVec) ∧
    musindyObjective Xtrdot Θtr Xattdot Θatt 1 0 Ξtrue = 0 ∧
    (∀ Ξ, IsMinOn (fun Ξ' ↦ musindyObjective Xtrdot Θtr Xattdot Θatt 1 0 Ξ') Set.univ Ξ →
      Ξ = Ξtrue) ∧
    (∀ lam ≤ 1, stlsVarDepAlg Xtrdot Θtr Xattdot Θatt 1 lam = Ξtrue) := by
  intro Xtrdot Θtr Xattdot Θatt Ξtrue
  have hnt : ¬ Function.Injective Θtr.mulVec := fun hinj ↦ by
    have h01 : Θtr *ᵥ ![1, 0] = Θtr *ᵥ ![0, 1] := by
      ext r; fin_cases r <;> simp [Θtr, mulVec, dotProduct, Fin.sum_univ_two]
    have heq := congrFun (hinj h01) 0; norm_num at heq
  have hinj : Function.Injective (Matrix.fromRows Θtr Θatt).mulVec := by
    intro u v huv
    have htr : Θtr *ᵥ u = Θtr *ᵥ v := by
      ext r; simpa [Matrix.fromRows_mulVec] using congrFun huv (Sum.inl r)
    have hatt : Θatt *ᵥ u = Θatt *ᵥ v := by
      ext r; simpa [Matrix.fromRows_mulVec] using congrFun huv (Sum.inr r)
    have hu1 : u 1 = v 1 := by
      simpa [Θatt, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hatt 0
    have hu0 : u 0 = v 0 := by
      have h0 := congrFun htr 0
      simp only [Θtr, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul] at h0; linarith
    ext i; fin_cases i <;> assumption
  have hex : Matrix.fromRows Xtrdot Xattdot = Matrix.fromRows Θtr Θatt * Ξtrue := by
    ext (r | r) c <;> fin_cases r <;> fin_cases c <;>
      simp [Xtrdot, Xattdot, Θtr, Θatt, Ξtrue, Matrix.mul_apply, Fin.sum_univ_two]
  have hval0 : musindyObjective Xtrdot Θtr Xattdot Θatt 1 0 Ξtrue = 0 := by
    rw [musindyObjective_one_eq_sindy, sindyL0Objective_zero_lam, hex, sub_self, norm_zero,
      zero_pow two_ne_zero]
  have huniq : ∀ Ξ,
      IsMinOn (fun Ξ' ↦ musindyObjective Xtrdot Θtr Xattdot Θatt 1 0 Ξ') Set.univ Ξ →
        Ξ = Ξtrue := fun Ξ hmin ↦ by
    rw [show (fun Ξ' ↦ musindyObjective Xtrdot Θtr Xattdot Θatt 1 0 Ξ') =
        sindyL0Objective (Matrix.fromRows Xtrdot Xattdot) (Matrix.fromRows Θtr Θatt) 0 from
      funext fun Ξ' ↦ musindyObjective_one_eq_sindy Xtrdot Θtr Xattdot Θatt 0 Ξ'] at hmin
    exact eq_of_isMinOn_sindyL0Objective_zero hinj hex hmin
  refine ⟨hnt, hinj, hval0, huniq, fun lam hlam ↦ ?_⟩
  have hstackL : stackedLibrary Θtr Θatt 1 = Matrix.fromRows Θtr Θatt := by
    simp [stackedLibrary_def]
  have hstackD : stackedDeriv Xtrdot Xattdot 1 = Matrix.fromRows Xtrdot Xattdot := by
    simp [stackedDeriv_def]
  have hv2 : ∀ j : Fin 2, colMaxAbs (stackedLibrary Θtr Θatt 1) j = 2 := fun j ↦ by
    rw [colMaxAbs_stackedLibrary, Real.sqrt_one, one_mul]
    have hm : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    have htr_max : colMaxAbs Θtr j = 2 := by
      simp only [colMaxAbs_def, hm, ↓reduceDIte]
      refine le_antisymm (Finset.sup'_le _ _ fun r _ ↦ ?_) ?_
      · fin_cases r <;> fin_cases j <;> norm_num [Θtr]
      · fin_cases j <;> simp [Θtr]
    have hatt_le : colMaxAbs Θatt j ≤ 2 := by
      simp only [colMaxAbs_def, hm, ↓reduceDIte]
      refine Finset.sup'_le _ _ fun r _ ↦ ?_
      fin_cases r <;> fin_cases j <;> norm_num [Θatt]
    rw [htr_max]; exact max_eq_left hatt_le
  have hmax : stateMaxCoeff
      (Matrix.diagonal (colMaxAbs (stackedLibrary Θtr Θatt 1)) * Ξtrue) 0 = 2 := by
    have hd : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    simp only [stateMaxCoeff_def, hd, ↓reduceDIte, Matrix.diagonal_mul]
    refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_) ?_
    · fin_cases k <;> simp [hv2, Ξtrue]
    · simp [hv2 0, Ξtrue]
  refine stlsVarDepAlg_eq_exact (fun j ↦ by rw [hv2 j]; norm_num) (hstackL ▸ hinj)
    (by rw [hstackL, hstackD, hex]) fun j i hne ↦ ?_
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hj with rfl | rfl
  · rw [hmax, hv2 0]
    have h10 : Ξtrue 0 0 = 1 := rfl
    rw [h10]; norm_num; linarith
  · exact False.elim (hne rfl)

/-- Concrete witness separating variable-dependent thresholding (`varDepMask`) from fixed global
thresholding across multiscale equations: on `Ξ = diag(1, 0.01)` with `lam = 0.5`,
`varDepMask 0.5 Ξ 1` retains `(1 : Fin 2)` and `varDepThreshold 0.5 Ξ = Ξ`, whereas fixed global
thresholding drops `(1, 1)` since `|Ξ 1 1| = 0.01 < 0.5`. -/
theorem varDepMask_preserves_small_scale_equation :
    let Ξ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0.01]
    ((1 : Fin 2) ∈ varDepMask 0.5 Ξ 1) ∧ varDepThreshold 0.5 Ξ = Ξ ∧ |(Ξ 1 1 : ℝ)| < 0.5 := by
  intro Ξ
  have hd : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hmax0 : stateMaxCoeff Ξ 0 = 1 := by
    simp only [stateMaxCoeff_def, hd, ↓reduceDIte]
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
    · fin_cases j <;> norm_num [Ξ]
    · calc (1 : ℝ) = |Ξ 0 0| := by norm_num [Ξ]
        _ ≤ Finset.univ.sup' hd fun j' ↦ |Ξ j' 0| :=
            Finset.le_sup' (fun j' ↦ |Ξ j' 0|) (Finset.mem_univ (0 : Fin 2))
  have hmax1 : stateMaxCoeff Ξ 1 = 0.01 := by
    simp only [stateMaxCoeff_def, hd, ↓reduceDIte]
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
    · fin_cases j <;> norm_num [Ξ]
    · calc (0.01 : ℝ) = |Ξ 1 1| := by norm_num [Ξ]
        _ ≤ Finset.univ.sup' hd fun j' ↦ |Ξ j' 1| :=
            Finset.le_sup' (fun j' ↦ |Ξ j' 1|) (Finset.mem_univ (1 : Fin 2))
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_varDepMask_iff, hmax1]; norm_num [Ξ]
  · ext j i; rw [varDepThreshold_apply]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      [rw [hmax0]; rw [hmax0]; rw [hmax1]; rw [hmax1]] <;> norm_num [Ξ]
  · norm_num [Ξ]

end Witnesses

end Papers.arxiv_2405_08771

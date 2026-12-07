module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine J. Pearce, Ilse C. F. Ipsen,
   Mansoor A. Haider, Arvind K. Saibaba, Ralph C. Smith, "Robust Parameter Identifiability
   Analysis via Column Subset Selection", arXiv:2205.04203, https://arxiv.org/abs/2205.04203.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04203.MatrixBounds

import PaperLib.Analysis.Matrix.OperatorNormSchur
import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius

/-!
# Higham's Triangular Inverse Bound, Column-Norm Bounds, and Unit-Vector Pivot Lemmas

Upper- and lower-triangular inverse spectral-norm bounds (`‖W⁻¹‖₂ ≤ 2 ^ (m - 1)`), Frobenius
column/row spectral-norm bounds, and unit-vector infinity-norm pivot selection inside
`namespace Papers.«arxiv-2205.04203»`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2205_04203

/-! ### 1. Higham's Triangular Inverse Spectral-Norm Bound (`≤ 2^(m-1)`) -/

section HighamTriangularBound

private theorem one_add_sum_two_pow (n : ℕ) :
    1 + ∑ r ∈ Finset.range n, (2 : ℝ) ^ r = (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ]
    ring

private theorem inv_isUpperTriangular_of_isUpperTriangular {m : ℕ}
    {U : Matrix (Fin m) (Fin m) ℝ} (hU : U.IsUpperTriangular)
    (hdiag : ∀ i, U i i = 1) (hunit : IsUnit U) :
    U⁻¹.IsUpperTriangular ∧ ∀ i, U⁻¹ i i = 1 := by
  have hmul : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det U).mp hunit)
  have htri : ∀ d : ℕ, ∀ i j : Fin m, m - 1 - i.1 = d → j < i → U⁻¹ i j = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i j hd hji
      have hentry := congrFun (congrFun hmul i) j
      rw [Matrix.mul_apply, Matrix.one_apply_ne (ne_of_gt hji)] at hentry
      have hsum : (∑ t : Fin m, U i t * U⁻¹ t j) = U i i * U⁻¹ i j := by
        rw [Finset.sum_eq_single i]
        · intro t _ hti
          rcases lt_or_gt_of_ne hti with hlt | hgt
          · rw [hU hlt, zero_mul]
          · have htd : m - 1 - t.1 < d := by
              have : i.1 < t.1 := hgt; omega
            rw [ih (m - 1 - t.1) htd t j rfl (lt_trans hji hgt), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, hdiag i, one_mul] at hentry
      exact hentry
  have hUinv_tri : U⁻¹.IsUpperTriangular := fun i j hji ↦ htri (m - 1 - i.1) i j rfl hji
  refine ⟨hUinv_tri, fun i ↦ ?_⟩
  have hentry := congrFun (congrFun hmul i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hentry
  have hsum : (∑ t : Fin m, U i t * U⁻¹ t i) = U i i * U⁻¹ i i := by
    rw [Finset.sum_eq_single i]
    · intro t _ hti
      rcases lt_or_gt_of_ne hti with hlt | hgt
      · rw [hU hlt, zero_mul]
      · rw [hUinv_tri hgt, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, hdiag i, one_mul] at hentry
  exact hentry

private theorem abs_inv_entry_le_two_pow {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U.IsUpperTriangular) (hdiag : ∀ i, U i i = 1) (hoff : ∀ i j, |U i j| ≤ 1)
    (hunit : IsUnit U) :
    ∀ i j : Fin m, i < j → |U⁻¹ i j| ≤ (2 : ℝ) ^ (j.1 - i.1 - 1) := by
  have ⟨hUinv_tri, hUinv_diag⟩ := inv_isUpperTriangular_of_isUpperTriangular hU hdiag hunit
  have hmul : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det U).mp hunit)
  suffices h : ∀ d : ℕ, ∀ i j : Fin m, i < j → j.1 - i.1 = d →
      |U⁻¹ i j| ≤ (2 : ℝ) ^ (d - 1) by
    intro i j hij; exact h (j.1 - i.1) i j hij rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i j hij hd
    have hentry := congrFun (congrFun hmul i) j
    rw [Matrix.mul_apply, Matrix.one_apply_ne (ne_of_lt hij)] at hentry
    have hsplit : U⁻¹ i j = -(∑ t ∈ Finset.univ.erase i, U i t * U⁻¹ t j) := by
      have h1 := Finset.add_sum_erase Finset.univ (fun t ↦ U i t * U⁻¹ t j) (Finset.mem_univ i)
      rw [hdiag i, one_mul] at h1
      linarith
    rw [hsplit, abs_neg]
    have htri : |∑ t ∈ Finset.univ.erase i, U i t * U⁻¹ t j| ≤
        ∑ t ∈ Finset.univ.erase i, |U i t * U⁻¹ t j| := Finset.abs_sum_le_sum_abs _ _
    let S_mid : Finset (Fin m) := Finset.univ.filter (fun t ↦ i < t ∧ t < j)
    have hterm : ∑ t ∈ Finset.univ.erase i, |U i t * U⁻¹ t j| ≤
        1 + ∑ t ∈ S_mid, (2 : ℝ) ^ (j.1 - t.1 - 1) := by
      have hle1 : ∑ t ∈ Finset.univ.erase i, |U i t * U⁻¹ t j| ≤
          ∑ t ∈ insert j S_mid, |U⁻¹ t j| := by
        have hzero : ∀ t ∈ Finset.univ.erase i, t ∉ insert j S_mid → |U i t * U⁻¹ t j| = 0 := by
          intro t ht hnot
          have hti : t ≠ i := (Finset.mem_erase.mp ht).1
          have htj : t ≠ j := fun h ↦ hnot (Finset.mem_insert.mpr (Or.inl h))
          rcases lt_or_gt_of_ne hti with hlt | hgt
          · rw [hU hlt, zero_mul, abs_zero]
          · rcases lt_or_gt_of_ne htj with hltj | hgtj
            · exact absurd
                (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hltj⟩))
                hnot
            · rw [hUinv_tri hgtj, mul_zero, abs_zero]
        have hsub : insert j S_mid ⊆ Finset.univ.erase i := by
          intro t ht
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          rcases Finset.mem_insert.mp ht with rfl | hm
          · exact ne_of_gt hij
          · exact ne_of_gt (Finset.mem_filter.mp hm).2.1
        rw [← Finset.sum_subset hsub hzero]
        refine Finset.sum_le_sum fun t _ ↦ ?_
        rw [abs_mul]
        calc
          |U i t| * |U⁻¹ t j| ≤ 1 * |U⁻¹ t j| :=
            mul_le_mul_of_nonneg_right (hoff i t) (abs_nonneg _)
          _ = |U⁻¹ t j| := one_mul _
      have hj_not : j ∉ S_mid := fun h ↦ lt_irrefl j (Finset.mem_filter.mp h).2.2
      rw [Finset.sum_insert hj_not, hUinv_diag j, abs_one] at hle1
      refine hle1.trans (add_le_add le_rfl (Finset.sum_le_sum fun t ht ↦ ?_))
      have hmt := (Finset.mem_filter.mp ht).2
      have hlt_d : j.1 - t.1 < d := by
        have h1 : i.1 < t.1 := hmt.1
        have h2 : t.1 < j.1 := hmt.2
        omega
      exact ih (j.1 - t.1) hlt_d t j hmt.2 rfl
    have hsum_mid : ∑ t ∈ S_mid, (2 : ℝ) ^ (j.1 - t.1 - 1) =
        ∑ r ∈ Finset.range (d - 1), (2 : ℝ) ^ r := by
      refine Finset.sum_bij (fun t _ ↦ j.1 - t.1 - 1) ?_ ?_ ?_ ?_
      · intro t ht
        have hmt := (Finset.mem_filter.mp ht).2
        have h1 : i.1 < t.1 := hmt.1
        have h2 : t.1 < j.1 := hmt.2
        exact Finset.mem_range.mpr (by omega)
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 := (Finset.mem_filter.mp ht₁).2.2
        have h2 := (Finset.mem_filter.mp ht₂).2.2
        exact Fin.ext (by omega)
      · intro r hr
        have hr' : r < d - 1 := Finset.mem_range.mp hr
        have hjlt : j.1 < m := j.2
        have hij' : i.1 < j.1 := hij
        refine ⟨⟨j.1 - 1 - r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · change i.1 < j.1 - 1 - r; omega
        · change j.1 - 1 - r < j.1; omega
        · simp only; omega
      · intro _ _; rfl
    calc
      |∑ t ∈ Finset.univ.erase i, U i t * U⁻¹ t j|
          ≤ 1 + ∑ t ∈ S_mid, (2 : ℝ) ^ (j.1 - t.1 - 1) := htri.trans hterm
      _ = 1 + ∑ r ∈ Finset.range (d - 1), (2 : ℝ) ^ r := by rw [hsum_mid]
      _ = (2 : ℝ) ^ (d - 1) := one_add_sum_two_pow (d - 1)

/-- **Higham's triangular inverse bound (upper triangular)**: if `W : Matrix (Fin m) (Fin m) ℝ`
(`1 ≤ m`) is upper triangular with `|W i i| = 1` and `|W i j| ≤ 1` for all `i, j`, then `W` is
invertible and `‖W⁻¹‖₂ ≤ 2 ^ (m - 1)`. -/
theorem spectralNorm_inv_le_two_pow_of_isUpperTriangular {m : ℕ} (hm : 1 ≤ m)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.IsUpperTriangular)
    (hdiag : ∀ i, |W i i| = 1) (hoff : ∀ i j, |W i j| ≤ 1) :
    IsUnit W ∧ Matrix.spectralNorm W⁻¹ ≤ (2 : ℝ) ^ (m - 1) := by
  have hW_unit : IsUnit W := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_of_isUpperTriangular hW]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      intro h0; have := hdiag i; rw [h0, abs_zero] at this; norm_num at this
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun i ↦ W i i)
  have hD_sq : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · have hd := hdiag i
      rcases (abs_eq (zero_le_one' ℝ)).mp hd with h1 | h1 <;> rw [h1] <;> norm_num
    · rfl
  have hD_orth : D ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, hD_sq]
  let U : Matrix (Fin m) (Fin m) ℝ := D * W
  have hU_apply : ∀ i j, U i j = W i i * W i j := fun i j ↦ by
    simp [U, D, Matrix.diagonal_mul]
  have hU_tri : U.IsUpperTriangular := fun i j hji ↦ by
    rw [hU_apply, hW hji, mul_zero]
  have hU_diag : ∀ i, U i i = 1 := fun i ↦ by
    rw [hU_apply]
    rcases (abs_eq (zero_le_one' ℝ)).mp (hdiag i) with h1 | h1 <;> rw [h1] <;> norm_num
  have hU_off : ∀ i j, |U i j| ≤ 1 := fun i j ↦ by
    rw [hU_apply, abs_mul, hdiag i, one_mul]; exact hoff i j
  have hU_unit : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_of_isUpperTriangular hU_tri]
    simp [hU_diag]
  have hWinv_eq : W⁻¹ = U⁻¹ * D := by
    have hUinv : U * U⁻¹ = 1 :=
      Matrix.mul_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det U).mp hU_unit)
    have hWmul : W * (U⁻¹ * D) = 1 := by
      calc
        W * (U⁻¹ * D) = (D * D) * W * (U⁻¹ * D) := by rw [hD_sq, Matrix.one_mul]
        _ = D * (U * U⁻¹) * D := by simp only [U, Matrix.mul_assoc]
        _ = D * D := by rw [hUinv, Matrix.mul_one]
        _ = 1 := hD_sq
    exact Matrix.inv_eq_right_inv hWmul
  have ⟨hUinv_tri, hUinv_diag⟩ := inv_isUpperTriangular_of_isUpperTriangular hU_tri hU_diag hU_unit
  have hentry := abs_inv_entry_le_two_pow hU_tri hU_diag hU_off hU_unit
  have hrow : ∀ i : Fin m, Matrix.rowL1Norm U⁻¹ i ≤ (2 : ℝ) ^ (m - 1) := by
    intro i
    rw [Matrix.rowL1Norm_def]
    let S_gt : Finset (Fin m) := Finset.univ.filter (fun j ↦ i < j)
    have hsub : insert i S_gt ⊆ Finset.univ := Finset.subset_univ _
    have hzero : ∀ j ∈ Finset.univ, j ∉ insert i S_gt → ‖U⁻¹ i j‖ = 0 := by
      intro j _ hnot
      have hji : j ≠ i := fun h ↦ hnot (Finset.mem_insert.mpr (Or.inl h))
      have hlt : j < i := lt_of_le_of_ne (not_lt.mp fun h ↦
        hnot (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))) hji
      rw [hUinv_tri hlt, norm_zero]
    have hi_not : i ∉ S_gt := fun h ↦ lt_irrefl i (Finset.mem_filter.mp h).2
    rw [← Finset.sum_subset hsub hzero, Finset.sum_insert hi_not, hUinv_diag i, norm_one]
    have hle : ∑ j ∈ S_gt, ‖U⁻¹ i j‖ ≤ ∑ r ∈ Finset.range (m - 1 - i.1), (2 : ℝ) ^ r := by
      have h1 : ∑ j ∈ S_gt, ‖U⁻¹ i j‖ ≤ ∑ j ∈ S_gt, (2 : ℝ) ^ (j.1 - i.1 - 1) :=
        Finset.sum_le_sum fun j hj ↦ by
          rw [Real.norm_eq_abs]; exact hentry i j (Finset.mem_filter.mp hj).2
      refine h1.trans_eq ?_
      refine Finset.sum_bij (fun j _ ↦ j.1 - i.1 - 1) ?_ ?_ ?_ ?_
      · intro j hj
        have hij : i.1 < j.1 := (Finset.mem_filter.mp hj).2
        have hjm : j.1 < m := j.2
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 : i.1 < j₁.1 := (Finset.mem_filter.mp hj₁).2
        have h2 : i.1 < j₂.1 := (Finset.mem_filter.mp hj₂).2
        exact Fin.ext (by omega)
      · intro r hr
        have hr' : r < m - 1 - i.1 := Finset.mem_range.mp hr
        refine ⟨⟨i.1 + 1 + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · change i.1 < i.1 + 1 + r; omega
        · simp only; omega
      · intro _ _; rfl
    calc
      1 + ∑ j ∈ S_gt, ‖U⁻¹ i j‖ ≤ 1 + ∑ r ∈ Finset.range (m - 1 - i.1), (2 : ℝ) ^ r :=
        add_le_add le_rfl hle
      _ = (2 : ℝ) ^ (m - 1 - i.1) := one_add_sum_two_pow _
      _ ≤ (2 : ℝ) ^ (m - 1) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le _ _)
  have hcol : ∀ j : Fin m, Matrix.colL1Norm U⁻¹ j ≤ (2 : ℝ) ^ (m - 1) := by
    intro j
    rw [Matrix.colL1Norm_def]
    let S_lt : Finset (Fin m) := Finset.univ.filter (fun i ↦ i < j)
    have hsub : insert j S_lt ⊆ Finset.univ := Finset.subset_univ _
    have hzero : ∀ i ∈ Finset.univ, i ∉ insert j S_lt → ‖U⁻¹ i j‖ = 0 := by
      intro i _ hnot
      have hij : i ≠ j := fun h ↦ hnot (Finset.mem_insert.mpr (Or.inl h))
      have hgt : j < i := lt_of_le_of_ne (not_lt.mp fun h ↦
        hnot (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))) hij.symm
      rw [hUinv_tri hgt, norm_zero]
    have hj_not : j ∉ S_lt := fun h ↦ lt_irrefl j (Finset.mem_filter.mp h).2
    rw [← Finset.sum_subset hsub hzero, Finset.sum_insert hj_not, hUinv_diag j, norm_one]
    have hle : ∑ i ∈ S_lt, ‖U⁻¹ i j‖ ≤ ∑ r ∈ Finset.range j.1, (2 : ℝ) ^ r := by
      have h1 : ∑ i ∈ S_lt, ‖U⁻¹ i j‖ ≤ ∑ i ∈ S_lt, (2 : ℝ) ^ (j.1 - i.1 - 1) :=
        Finset.sum_le_sum fun i hi ↦ by
          rw [Real.norm_eq_abs]; exact hentry i j (Finset.mem_filter.mp hi).2
      refine h1.trans_eq ?_
      refine Finset.sum_bij (fun i _ ↦ j.1 - i.1 - 1) ?_ ?_ ?_ ?_
      · intro i hi
        have hij : i.1 < j.1 := (Finset.mem_filter.mp hi).2
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : i₁.1 < j.1 := (Finset.mem_filter.mp hi₁).2
        have h2 : i₂.1 < j.1 := (Finset.mem_filter.mp hi₂).2
        exact Fin.ext (by omega)
      · intro r hr
        have hr' : r < j.1 := Finset.mem_range.mp hr
        have hjm : j.1 < m := j.2
        refine ⟨⟨j.1 - 1 - r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · change j.1 - 1 - r < j.1; omega
        · simp only; omega
      · intro _ _; rfl
    calc
      1 + ∑ i ∈ S_lt, ‖U⁻¹ i j‖ ≤ 1 + ∑ r ∈ Finset.range j.1, (2 : ℝ) ^ r :=
        add_le_add le_rfl hle
      _ = (2 : ℝ) ^ j.1 := one_add_sum_two_pow _
      _ ≤ (2 : ℝ) ^ (m - 1) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  refine ⟨hW_unit, ?_⟩
  rw [hWinv_eq, spectralNorm_mul_orthogonal_right U⁻¹ hD_orth, Matrix.spectralNorm_eq_l2OpNorm]
  exact Matrix.l2_opNorm_le_of_rowL1_of_colL1 U⁻¹ (by positivity) hrow hcol

/-- **Higham's triangular inverse bound (lower triangular)**: if `W : Matrix (Fin m) (Fin m) ℝ`
(`1 ≤ m`) is lower triangular (`Wᵀ.IsUpperTriangular`) with `|W i i| = 1` and `|W i j| ≤ 1`,
then `W` is invertible and `‖W⁻¹‖₂ ≤ 2 ^ (m - 1)`. -/
theorem spectralNorm_inv_le_two_pow_of_isLowerTriangular {m : ℕ} (hm : 1 ≤ m)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : Wᵀ.IsUpperTriangular)
    (hdiag : ∀ i, |W i i| = 1) (hoff : ∀ i j, |W i j| ≤ 1) :
    IsUnit W ∧ Matrix.spectralNorm W⁻¹ ≤ (2 : ℝ) ^ (m - 1) := by
  have ⟨hWt, hnorm⟩ := spectralNorm_inv_le_two_pow_of_isUpperTriangular hm hW hdiag
    (fun i j ↦ hoff j i)
  have hW_unit : IsUnit W := by
    rw [Matrix.isUnit_iff_isUnit_det] at hWt ⊢
    simpa only [Matrix.det_transpose] using hWt
  refine ⟨hW_unit, ?_⟩
  rw [← Matrix.spectralNorm_transpose, Matrix.transpose_nonsing_inv]
  exact hnorm

end HighamTriangularBound

/-! ### 2. Column-Norm Spectral Bounds and Unit-Vector Pivot Lemmas -/

section PivotAndColumnBounds

/-- Column-norm bound on the spectral norm: if every column of `A : Matrix (Fin m) (Fin r) ℝ` has
Euclidean norm at most `C` (`0 ≤ C`), then `‖A‖₂ ≤ √r * C`. -/
theorem spectralNorm_le_sqrt_card_mul_max_colNorm {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hcol : ∀ j : Fin r, ‖WithLp.toLp 2 (fun i ↦ A i j)‖ ≤ C) :
    Matrix.spectralNorm A ≤ Real.sqrt r * C := by
  open scoped Matrix.Norms.Frobenius in
  have hle : Matrix.spectralNorm A ≤ ‖A‖ := Matrix.spectralNorm_le_frobenius_norm A
  refine hle.trans ?_
  refine (sq_le_sq₀ (norm_nonneg A) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r), Matrix.frobenius_norm_sq_eq_sum_col_norm_sq]
  calc
    ∑ j : Fin r, ‖WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2
        ≤ ∑ _j : Fin r, C ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcol j) 2
    _ = (r : ℝ) * C ^ 2 := by simp

/-- Row-norm bound on the spectral norm: if every row of `A : Matrix (Fin m) (Fin r) ℝ` has
Euclidean norm at most `C` (`0 ≤ C`), then `‖A‖₂ ≤ √m * C`. -/
theorem spectralNorm_le_sqrt_card_mul_max_rowNorm {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hrow : ∀ i : Fin m, ‖WithLp.toLp 2 (fun j ↦ A i j)‖ ≤ C) :
    Matrix.spectralNorm A ≤ Real.sqrt m * C := by
  rw [← Matrix.spectralNorm_transpose]
  exact spectralNorm_le_sqrt_card_mul_max_colNorm Aᵀ hC hrow

/-- A largest-magnitude entry of a unit vector in `ℝᵐ` (`1 ≤ m`) has magnitude at least `1 / √m`. -/
theorem inv_sqrt_le_max_abs_of_unit {m : ℕ} (hm : 1 ≤ m) {v : Fin m → ℝ}
    (hv : ‖WithLp.toLp 2 v‖ = 1) {j₀ : Fin m} (hmax : ∀ l : Fin m, |v l| ≤ |v j₀|) :
    (Real.sqrt m)⁻¹ ≤ |v j₀| := by
  have hsq : 1 ≤ (m : ℝ) * |v j₀| ^ 2 := by
    calc
      (1 : ℝ) = ‖WithLp.toLp 2 v‖ ^ 2 := by rw [hv, one_pow]
      _ = ∑ l : Fin m, |v l| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun l _ ↦ by simp [Real.norm_eq_abs]
      _ ≤ ∑ _l : Fin m, |v j₀| ^ 2 :=
        Finset.sum_le_sum fun l _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hmax l) 2
      _ = (m : ℝ) * |v j₀| ^ 2 := by simp
  have hpos : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  rw [inv_le_iff_one_le_mul₀' hpos]
  refine (sq_le_sq₀ zero_le_one (mul_nonneg hpos.le (abs_nonneg _))).mp ?_
  rw [one_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  exact hsq

/-- For any vector `v : Fin m → ℝ` (`1 ≤ m`) and target index `t : Fin m`, there exists a
permutation `π : Equiv.Perm (Fin m)` placing a largest-magnitude coordinate of `v` at `t`. -/
theorem exists_perm_max_at {m : ℕ} (hm : 1 ≤ m) (v : Fin m → ℝ) (t : Fin m) :
    ∃ π : Equiv.Perm (Fin m), ∀ j : Fin m, |v j| ≤ |v (π t)| := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j ↦ |v j|) hne
  refine ⟨Equiv.swap t j₀, fun j ↦ ?_⟩
  rw [Equiv.swap_apply_left]
  exact hj₀ j (Finset.mem_univ j)

end PivotAndColumnBounds

end Papers.arxiv_2205_04203

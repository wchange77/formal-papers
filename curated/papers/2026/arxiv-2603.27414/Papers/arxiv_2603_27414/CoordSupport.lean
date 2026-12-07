module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlie Cowen-Breen, Alekh Agarwal,
   Stephen Bates, William W. Cohen, Jacob Eisenstein, Amir Globerson, and Adam Fisch,
   "Multiple-Prediction-Powered Inference", arXiv:2603.27414 (v1),
   https://arxiv.org/abs/2603.27414v1. Original paper copyright (c) 2026 Charlie Cowen-Breen,
   Alekh Agarwal, Stephen Bates, William W. Cohen, Jacob Eisenstein, Amir Globerson, and
   Adam Fisch, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef

import TauCeti.Analysis.Matrix.PosDef

/-!
# Coordinate-Supported Positive-Definite Matrices and Block Pseudoinverse Reduction

Coordinate-supported positive-definite matrices, column-space range characterization and
perturbation stability of weighted pseudoinverse sums, and block-coordinate reduction of
Moore–Penrose pseudoinverse quadratic forms for Multiple-Prediction-Powered Inference
(`arXiv:2603.27414v1`).

## Main declarations

* `Papers.arxiv_2603_27414.IsCoordSupportedPosDef`,
  `Papers.arxiv_2603_27414.isCoordSupportedPosDef_def`,
  `Papers.arxiv_2603_27414.isCoordSupportedPosDef_empty_iff`,
  `Papers.arxiv_2603_27414.IsCoordSupportedPosDef.smul`,
  `Papers.arxiv_2603_27414.isCoordSupportedPosDef_sum`,
  `Papers.arxiv_2603_27414.mulVec_range_sum_coordSupportedPosDef`,
  `Papers.arxiv_2603_27414.range_mulVec_sum_coordSupportedPosDef`.
* `Papers.arxiv_2603_27414.posDef_inv_of_posDef`,
  `Papers.arxiv_2603_27414.hermitianPseudoInverse_coordRestrict_eq`,
  `Papers.arxiv_2603_27414.isCoordSupportedPosDef_submatrix_inv_pad`,
  `Papers.arxiv_2603_27414.isCoordSupportedPosDef_hermitianPseudoInverse_coordRestrict`,
  `Papers.arxiv_2603_27414.eventually_range_sum_subset_of_tendsto`.
* `Papers.arxiv_2603_27414.zero_off_support_and_posDef_of_range_mulVec`,
  `Papers.arxiv_2603_27414.quadForm_hermitianPseudoInverse_eq_submatrix_inv`.

## Source correspondence

* `sections/appendix/proofs.tex`: `\label{lemma:l1}`, `\label{lemma:l3}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_27414

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Coordinate-supported positive-definite matrices and range stability -/

section CoordSupport

/-- A real `k × k` matrix `M` is positive semidefinite, supported on the coordinate block `I × I`,
and strictly positive definite on its `I × I` principal submatrix. -/
def IsCoordSupportedPosDef {k : ℕ} (I : Finset (Fin k)) (M : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  M.PosSemidef ∧ (∀ i j : Fin k, (i ∉ I ∨ j ∉ I) → M i j = 0) ∧
    (M.submatrix (Subtype.val : I → Fin k) Subtype.val).PosDef

/-- Definitional expansion of `IsCoordSupportedPosDef`. -/
theorem isCoordSupportedPosDef_def {k : ℕ} (I : Finset (Fin k))
    (M : Matrix (Fin k) (Fin k) ℝ) :
    IsCoordSupportedPosDef I M ↔
      M.PosSemidef ∧ (∀ i j : Fin k, (i ∉ I ∨ j ∉ I) → M i j = 0) ∧
        (M.submatrix (Subtype.val : I → Fin k) Subtype.val).PosDef :=
  Iff.rfl

/-- On the empty coordinate subset `∅`, `IsCoordSupportedPosDef ∅ M` holds if and only if
`M = 0`. -/
@[simp, grind =]
theorem isCoordSupportedPosDef_empty_iff {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} :
    IsCoordSupportedPosDef ∅ M ↔ M = 0 := by
  refine ⟨fun ⟨_, hzero, _⟩ ↦ ?_, fun hM ↦ ?_⟩
  · ext i j
    exact hzero i j (Or.inl (Finset.notMem_empty i))
  · subst hM
    refine ⟨PosSemidef.zero, fun _ _ _ ↦ rfl, ?_⟩
    rw [posDef_iff_dotProduct_mulVec]
    exact ⟨isHermitian_zero, fun x hx ↦ False.elim (hx (Subsingleton.elim x 0))⟩

private lemma mulVec_eq_ite_submatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset ι)
    {M : Matrix ι ι ℝ} (hzero : ∀ i j : ι, (i ∉ I ∨ j ∉ I) → M i j = 0) (y : ι → ℝ) (i : ι) :
    (M *ᵥ y) i =
      if hi : i ∈ I then
        ((M.submatrix (Subtype.val : I → ι) Subtype.val) *ᵥ (fun j : I ↦ y j.1)) ⟨i, hi⟩
      else 0 := by
  split_ifs with hi
  · simp only [mulVec, dotProduct, submatrix_apply]
    rw [← Finset.sum_subset (Finset.subset_univ I)]
    · exact (Finset.sum_coe_sort I (fun j ↦ M i j * y j)).symm
    · intro j _ hj
      rw [hzero i j (Or.inr hj), zero_mul]
  · simp only [mulVec, dotProduct]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hzero i j (Or.inl hi), zero_mul]

private lemma dotProduct_mulVec_eq_submatrix {ι : Type*} [Fintype ι] (I : Finset ι)
    {M : Matrix ι ι ℝ} (hzero : ∀ i j : ι, (i ∉ I ∨ j ∉ I) → M i j = 0) (x y : ι → ℝ) :
    x ⬝ᵥ M *ᵥ y =
      (fun i : I ↦ x i.1) ⬝ᵥ
        (M.submatrix (Subtype.val : I → ι) Subtype.val) *ᵥ (fun j : I ↦ y j.1) := by
  classical
  simp only [dotProduct]
  have hterm : ∀ i : ι, x i * (M *ᵥ y) i =
      if hi : i ∈ I then
        x i * ((M.submatrix (Subtype.val : I → ι) Subtype.val) *ᵥ (fun j : I ↦ y j.1)) ⟨i, hi⟩
      else 0 := fun i ↦ by
    rw [mulVec_eq_ite_submatrix I hzero y i]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [← Finset.sum_subset (Finset.subset_univ I)]
  · rw [← Finset.sum_coe_sort I]
    refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
    simp [hi]
  · intro i _ hi
    simp [hi]

private lemma posSemidef_of_submatrix_posSemidef {ι : Type*} [Finite ι]
    (I : Finset ι) {M : Matrix ι ι ℝ}
    (hzero : ∀ i j : ι, (i ∉ I ∨ j ∉ I) → M i j = 0)
    (hsub : (M.submatrix (Subtype.val : I → ι) Subtype.val).PosSemidef) :
    M.PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  have hH : M.IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, star_trivial]
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
    · exact congrFun (congrFun hsub.isHermitian ⟨i, hi⟩) ⟨j, hj⟩
    · rw [hzero j i (Or.inl hj), hzero i j (Or.inr hj)]
    · rw [hzero j i (Or.inr hi), hzero i j (Or.inl hi)]
    · rw [hzero j i (Or.inl hj), hzero i j (Or.inl hi)]
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x ↦ ?_⟩
  simp only [star_trivial]
  rw [dotProduct_mulVec_eq_submatrix I hzero x x]
  exact hsub.dotProduct_mulVec_nonneg (fun i : I ↦ x i.1)

/-- Positive scalar multiples preserve `IsCoordSupportedPosDef`. -/
theorem IsCoordSupportedPosDef.smul {k : ℕ} {I : Finset (Fin k)} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : IsCoordSupportedPosDef I M) {c : ℝ} (hc : 0 < c) :
    IsCoordSupportedPosDef I (c • M) := by
  refine ⟨hM.1.smul hc.le, fun i j hij ↦ by simp [hM.2.1 i j hij], ?_⟩
  rw [submatrix_smul]
  exact hM.2.2.smul hc

/-- A finite sum of coordinate-supported positive-definite matrices is coordinate-supported
positive definite on the union `𝒥.biUnion id` of their coordinate supports. -/
theorem isCoordSupportedPosDef_sum {k : ℕ} {𝒥 : Finset (Finset (Fin k))}
    {M : Finset (Fin k) → Matrix (Fin k) (Fin k) ℝ}
    (hM : ∀ I ∈ 𝒥, IsCoordSupportedPosDef I (M I)) :
    IsCoordSupportedPosDef (𝒥.biUnion id) (∑ I ∈ 𝒥, M I) := by
  set U := 𝒥.biUnion id
  have hzero : ∀ i j : Fin k, (i ∉ U ∨ j ∉ U) → (∑ I ∈ 𝒥, M I) i j = 0 := by
    intro i j hij
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun I hI ↦ (hM I hI).2.1 i j ?_
    rcases hij with hi | hj
    · exact Or.inl fun hiI ↦ hi (Finset.mem_biUnion.mpr ⟨I, hI, hiI⟩)
    · exact Or.inr fun hjI ↦ hj (Finset.mem_biUnion.mpr ⟨I, hI, hjI⟩)
  have hH_sum : ((∑ I ∈ 𝒥, M I).submatrix (Subtype.val : U → Fin k) Subtype.val).IsHermitian := by
    have hH : (∑ I ∈ 𝒥, M I).IsHermitian := by
      ext i j
      simp only [conjTranspose_apply, star_trivial, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun I hI ↦ ?_
      simpa only [conjTranspose_apply, star_trivial] using (hM I hI).1.isHermitian.apply i j
    exact hH.submatrix Subtype.val
  have hsub_pd : ((∑ I ∈ 𝒥, M I).submatrix (Subtype.val : U → Fin k) Subtype.val).PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨hH_sum, fun z hz ↦ ?_⟩
    simp only [star_trivial]
    let zExt : Fin k → ℝ := fun i ↦ if hi : i ∈ U then z ⟨i, hi⟩ else 0
    have heq : z ⬝ᵥ ((∑ I ∈ 𝒥, M I).submatrix Subtype.val Subtype.val) *ᵥ z =
        ∑ I ∈ 𝒥, zExt ⬝ᵥ (M I) *ᵥ zExt := by
      have h1 := (dotProduct_mulVec_eq_submatrix U hzero zExt zExt).symm
      have hz_restrict : (fun i : U ↦ zExt i.1) = z := by
        ext ⟨i, hi⟩; simp [zExt, hi]
      rw [hz_restrict] at h1
      rw [h1, Matrix.sum_mulVec, dotProduct_sum]
    rw [heq]
    obtain ⟨⟨i₀, hi₀U⟩, hi₀_ne⟩ := Function.ne_iff.mp hz
    obtain ⟨I₀, hI₀, hi₀I₀⟩ := Finset.mem_biUnion.mp hi₀U
    refine Finset.sum_pos' (fun I hI ↦ (hM I hI).1.dotProduct_mulVec_nonneg zExt) ⟨I₀, hI₀, ?_⟩
    rw [dotProduct_mulVec_eq_submatrix I₀ (hM I₀ hI₀).2.1 zExt zExt]
    refine (hM I₀ hI₀).2.2.dotProduct_mulVec_pos ?_
    intro hzero_vec
    have hval : zExt i₀ = 0 := congrFun hzero_vec ⟨i₀, hi₀I₀⟩
    have hz0 : z ⟨i₀, hi₀U⟩ = 0 := by simpa [zExt, hi₀U] using hval
    exact hi₀_ne hz0
  exact ⟨posSemidef_of_submatrix_posSemidef U hzero hsub_pd.posSemidef, hzero, hsub_pd⟩

private lemma range_mulVec_of_isCoordSupportedPosDef {k : ℕ} {U : Finset (Fin k)}
    {N : Matrix (Fin k) (Fin k) ℝ} (hN : IsCoordSupportedPosDef U N) (x : Fin k → ℝ) :
    (∃ y : Fin k → ℝ, N *ᵥ y = x) ↔ ∀ i : Fin k, i ∉ U → x i = 0 := by
  refine ⟨fun ⟨y, hy⟩ i hi ↦ ?_, fun hx ↦ ?_⟩
  · rw [← hy, mulVec_eq_ite_submatrix U hN.2.1 y i, dite_eq_right_iff]
    exact fun h ↦ False.elim (hi h)
  · set N_U := N.submatrix (Subtype.val : U → Fin k) Subtype.val
    let x_U : U → ℝ := fun i ↦ x i.1
    let y_U : U → ℝ := N_U⁻¹ *ᵥ x_U
    let y : Fin k → ℝ := fun j ↦ if hj : j ∈ U then y_U ⟨j, hj⟩ else 0
    refine ⟨y, ?_⟩
    ext i
    rw [mulVec_eq_ite_submatrix U hN.2.1 y i]
    split_ifs with hi
    · have hy_restrict : (fun j : U ↦ y j.1) = y_U := by
        ext ⟨j, hj⟩; simp [y, hj]
      have hdet : IsUnit N_U.det := N_U.isUnit_iff_isUnit_det.mp hN.2.2.isUnit
      rw [hy_restrict]
      have hmul : N_U *ᵥ y_U = x_U := by
        rw [mulVec_mulVec, mul_nonsing_inv N_U hdet, one_mulVec]
      exact congrFun hmul ⟨i, hi⟩
    · exact (hx i hi).symm

/-- For a finite family `M` of coordinate-supported positive-definite matrices indexed by
`𝒥 : Finset (Finset (Fin k))`, the column space of `∑ I ∈ 𝒥, M I` consists precisely of vectors
supported on `𝒥.biUnion id`, and the principal submatrix on `𝒥.biUnion id` is positive definite. -/
theorem mulVec_range_sum_coordSupportedPosDef {k : ℕ} {𝒥 : Finset (Finset (Fin k))}
    {M : Finset (Fin k) → Matrix (Fin k) (Fin k) ℝ}
    (hM : ∀ I ∈ 𝒥, IsCoordSupportedPosDef I (M I)) :
    (∀ x : Fin k → ℝ,
        (∃ y : Fin k → ℝ, (∑ I ∈ 𝒥, M I) *ᵥ y = x) ↔
          ∀ i : Fin k, i ∉ 𝒥.biUnion id → x i = 0) ∧
      ((∑ I ∈ 𝒥, M I).submatrix (Subtype.val : 𝒥.biUnion id → Fin k) Subtype.val).PosDef := by
  have hsum := isCoordSupportedPosDef_sum hM
  exact ⟨range_mulVec_of_isCoordSupportedPosDef hsum, hsum.2.2⟩

/-- Set-level range formulation of `mulVec_range_sum_coordSupportedPosDef`. -/
theorem range_mulVec_sum_coordSupportedPosDef {k : ℕ} {𝒥 : Finset (Finset (Fin k))}
    {M : Finset (Fin k) → Matrix (Fin k) (Fin k) ℝ}
    (hM : ∀ I ∈ 𝒥, IsCoordSupportedPosDef I (M I)) :
    Set.range (∑ I ∈ 𝒥, M I).mulVec =
      {x : Fin k → ℝ | ∀ i ∉ 𝒥.biUnion id, x i = 0} := by
  ext x
  exact (mulVec_range_sum_coordSupportedPosDef hM).1 x

/-- The inverse of a real positive-definite matrix is positive definite. -/
theorem posDef_inv_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P.PosDef) : P⁻¹.PosDef := by
  have hpinv : P.hermitianPseudoInverse = P⁻¹ := hermitianPseudoInverse_of_posDef hP
  have hpsd : P⁻¹.PosSemidef := hpinv ▸ posSemidef_hermitianPseudoInverse hP.posSemidef
  have hdet : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP.isUnit
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hpsd.isHermitian, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  refine lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg x) ?_
  intro hzero
  have hmul0 : P⁻¹ *ᵥ x = 0 := hpsd.dotProduct_mulVec_zero_iff.mp (by simpa using hzero.symm)
  apply hx
  calc x = (P * P⁻¹) *ᵥ x := by rw [mul_nonsing_inv P hdet, one_mulVec]
    _ = P *ᵥ (P⁻¹ *ᵥ x) := (mulVec_mulVec x P P⁻¹).symm
    _ = 0 := by rw [hmul0, mulVec_zero]

private lemma hermitianPseudoInverse_eq_submatrix_inv_pad {k : ℕ} (I : Finset (Fin k))
    {M : Matrix (Fin k) (Fin k) ℝ} (hH : M.IsHermitian)
    (hzero : ∀ i j : Fin k, (i ∉ I ∨ j ∉ I) → M i j = 0)
    (hsub : (M.submatrix (Subtype.val : I → Fin k) Subtype.val).PosDef) :
    M.hermitianPseudoInverse =
      Matrix.of (fun i j : Fin k ↦
        if hi : i ∈ I then
          if hj : j ∈ I then
            (M.submatrix (Subtype.val : I → Fin k) Subtype.val)⁻¹ ⟨i, hi⟩ ⟨j, hj⟩
          else 0
        else 0) ∧
    IsCoordSupportedPosDef I
      (Matrix.of fun i j : Fin k ↦
        if hi : i ∈ I then
          if hj : j ∈ I then
            (M.submatrix (Subtype.val : I → Fin k) Subtype.val)⁻¹ ⟨i, hi⟩ ⟨j, hj⟩
          else 0
        else 0) := by
  set M_I := M.submatrix (Subtype.val : I → Fin k) Subtype.val
  set D : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦
    if hi : i ∈ I then if hj : j ∈ I then M_I⁻¹ ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
  have hD_zero : ∀ i j : Fin k, (i ∉ I ∨ j ∉ I) → D i j = 0 := by
    intro i j hij
    rcases hij with hi | hj
    · simp [D, hi]
    · simp [D, hj]
  have hD_sub : D.submatrix (Subtype.val : I → Fin k) Subtype.val = M_I⁻¹ := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp [D, hi, hj]
  have hinv_pd : M_I⁻¹.PosDef := posDef_inv_of_posDef hsub
  have hD_sub_pd : (D.submatrix (Subtype.val : I → Fin k) Subtype.val).PosDef :=
    hD_sub ▸ hinv_pd
  have hD_coord : IsCoordSupportedPosDef I D :=
    ⟨posSemidef_of_submatrix_posSemidef I hD_zero hD_sub_pd.posSemidef, hD_zero, hD_sub_pd⟩
  have hdet : IsUnit M_I.det := M_I.isUnit_iff_isUnit_det.mp hsub.isUnit
  have hMD : M * D = diagonal (fun i : Fin k ↦ if i ∈ I then (1 : ℝ) else 0) := by
    ext i j
    simp only [Matrix.mul_apply, diagonal_apply]
    by_cases hi : i ∈ I
    · by_cases hj : j ∈ I
      · have hsum_eq : (∑ l : Fin k, M i l * D l j) =
            ∑ l : I, M_I ⟨i, hi⟩ l * M_I⁻¹ l ⟨j, hj⟩ := by
          rw [← Finset.sum_subset (Finset.subset_univ I)]
          · rw [← Finset.sum_coe_sort I]
            refine Finset.sum_congr rfl fun ⟨l, hl⟩ _ ↦ ?_
            simp [D, M_I, hl, hj]
          · intro l _ hl
            simp [D, hl]
        rw [hsum_eq]
        have hmul_ij := congrFun (congrFun (mul_nonsing_inv M_I hdet) ⟨i, hi⟩) ⟨j, hj⟩
        rw [Matrix.mul_apply, Matrix.one_apply] at hmul_ij
        rw [hmul_ij]
        simp [Subtype.ext_iff, hi]
      · refine (Finset.sum_eq_zero fun l _ ↦ ?_).trans ?_
        · simp [D, hj]
        · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
          simp [hij]
    · refine (Finset.sum_eq_zero fun l _ ↦ ?_).trans ?_
      · rw [hzero i l (Or.inl hi), zero_mul]
      · simp [hi]
  have hDM : D * M = diagonal (fun i : Fin k ↦ if i ∈ I then (1 : ℝ) else 0) := by
    have htr : (M * D)ᴴ = D * M := by
      rw [conjTranspose_mul, hD_coord.1.isHermitian.eq, hH.eq]
    rw [← htr, hMD, isHermitian_diagonal]
  have h1 : M * D * M = M := by
    rw [hMD]
    ext i j
    simp only [diagonal_mul, ite_mul, one_mul, zero_mul]
    split_ifs with hi
    · rfl
    · exact (hzero i j (Or.inl hi)).symm
  have h2 : D * M * D = D := by
    rw [hDM]
    ext i j
    simp only [diagonal_mul, ite_mul, one_mul, zero_mul]
    split_ifs with hi
    · rfl
    · exact (hD_zero i j (Or.inl hi)).symm
  have h3 : (M * D).IsHermitian := hMD ▸ isHermitian_diagonal _
  have h4 : (D * M).IsHermitian := hDM ▸ isHermitian_diagonal _
  exact ⟨(eq_hermitianPseudoInverse_of_penrose hH h1 h2 h3 h4).symm, hD_coord⟩

private lemma coordRestrict_aux {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (I : Finset (Fin k)) :
    let A_I : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ if i ∈ I ∧ j ∈ I then A i j else 0
    A_I.IsHermitian ∧
      (∀ i j : Fin k, (i ∉ I ∨ j ∉ I) → A_I i j = 0) ∧
      A_I.submatrix (Subtype.val : I → Fin k) (Subtype.val : I → Fin k) =
        A.submatrix (Subtype.val : I → Fin k) (Subtype.val : I → Fin k) := by
  dsimp only
  set A_I : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ if i ∈ I ∧ j ∈ I then A i j else 0
  have hsym : ∀ i j : Fin k, A j i = A i j := fun i j ↦ by
    simpa only [conjTranspose_apply, star_trivial] using hA.isHermitian.apply i j
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [A_I, conjTranspose_apply, star_trivial, of_apply]
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
    · simp [hi, hj, hsym i j]
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi]
  · intro i j hij
    rcases hij with hi | hj
    · simp [A_I, hi]
    · simp [A_I, hj]
  · ext ⟨i, hi⟩ ⟨j, hj⟩
    simp [A_I, hi, hj]

/-- For a positive-definite matrix `A : Matrix (Fin k) (Fin k) ℝ` and any coordinate subset `I`,
the Moore–Penrose pseudoinverse of the zero-padded `I × I` block of `A` equals the zero-padded
inverse of the principal submatrix `A.submatrix Subtype.val Subtype.val`. -/
theorem hermitianPseudoInverse_coordRestrict_eq {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (I : Finset (Fin k)) :
    (Matrix.of fun i j : Fin k ↦ if i ∈ I ∧ j ∈ I then A i j else 0).hermitianPseudoInverse =
      Matrix.of (fun i j : Fin k ↦
        if hi : i ∈ I then
          if hj : j ∈ I then
            (A.submatrix (Subtype.val : I → Fin k) Subtype.val)⁻¹ ⟨i, hi⟩ ⟨j, hj⟩
          else 0
        else 0) := by
  obtain ⟨hH, hzero, hsub_eq⟩ := coordRestrict_aux hA I
  have hsub_pd :
      ((Matrix.of fun i j : Fin k ↦ if i ∈ I ∧ j ∈ I then A i j else 0).submatrix
        (Subtype.val : I → Fin k) Subtype.val).PosDef :=
    hsub_eq ▸ hA.submatrix Subtype.val_injective
  have h := (hermitianPseudoInverse_eq_submatrix_inv_pad I hH hzero hsub_pd).1
  simpa only [hsub_eq] using h

/-- For a positive-definite matrix `A : Matrix (Fin k) (Fin k) ℝ` and any `I : Finset (Fin k)`,
the zero-padded inverse of `A.submatrix Subtype.val Subtype.val` satisfies
`IsCoordSupportedPosDef I`. -/
theorem isCoordSupportedPosDef_submatrix_inv_pad {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (I : Finset (Fin k)) :
    IsCoordSupportedPosDef I
      (Matrix.of fun i j : Fin k ↦
        if hi : i ∈ I then
          if hj : j ∈ I then
            (A.submatrix (Subtype.val : I → Fin k) Subtype.val)⁻¹ ⟨i, hi⟩ ⟨j, hj⟩
          else 0
        else 0) := by
  obtain ⟨hH, hzero, hsub_eq⟩ := coordRestrict_aux hA I
  have hsub_pd :
      ((Matrix.of fun i j : Fin k ↦ if i ∈ I ∧ j ∈ I then A i j else 0).submatrix
        (Subtype.val : I → Fin k) Subtype.val).PosDef :=
    hsub_eq ▸ hA.submatrix Subtype.val_injective
  simpa only [hsub_eq] using (hermitianPseudoInverse_eq_submatrix_inv_pad I hH hzero hsub_pd).2

/-- For a positive-definite matrix `A : Matrix (Fin k) (Fin k) ℝ` and any `I : Finset (Fin k)`,
the pseudoinverse `(Matrix.of fun i j ↦ if i ∈ I ∧ j ∈ I then A i j else 0).hermitianPseudoInverse`
satisfies `IsCoordSupportedPosDef I`. -/
theorem isCoordSupportedPosDef_hermitianPseudoInverse_coordRestrict {k : ℕ}
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) (I : Finset (Fin k)) :
    IsCoordSupportedPosDef I
      (Matrix.of fun i j : Fin k ↦ if i ∈ I ∧ j ∈ I then A i j else 0).hermitianPseudoInverse := by
  rw [hermitianPseudoInverse_coordRestrict_eq hA I]
  exact isCoordSupportedPosDef_submatrix_inv_pad hA I

/-- Stability of the column-space range of weighted coordinate-restricted pseudoinverse sums under
small symmetric perturbations of a positive-definite matrix `A_star` and nonnegative weights
`ν_star`. -/
theorem eventually_range_sum_subset_of_tendsto {k : ℕ} {ℐ : Finset (Finset (Fin k))}
    {ν_star : Finset (Fin k) → ℝ} (hν_star : ∀ I ∈ ℐ, 0 ≤ ν_star I)
    {A_star : Matrix (Fin k) (Fin k) ℝ} (hA_star : A_star.PosDef) :
    ∃ ε > 0, ∀ (ν : Finset (Fin k) → ℝ) (A : Matrix (Fin k) (Fin k) ℝ),
      (∀ I ∈ ℐ, 0 ≤ ν I ∧ |ν I - ν_star I| < ε) →
      A.IsSymm ∧ ‖A - A_star‖ < ε →
      A.PosDef ∧ ∀ x : Fin k → ℝ,
        (∃ y : Fin k → ℝ,
          (∑ I ∈ ℐ, ν_star I •
            (Matrix.of fun i j : Fin k ↦
              if i ∈ I ∧ j ∈ I then A_star i j else 0).hermitianPseudoInverse) *ᵥ y = x) →
        (∃ y : Fin k → ℝ,
          (∑ I ∈ ℐ, ν I •
            (Matrix.of fun i j : Fin k ↦
              if i ∈ I ∧ j ∈ I then A i j else 0).hermitianPseudoInverse) *ᵥ y = x) := by
  classical
  have hopen := Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := Fin k) (𝕜 := ℝ)
  let A_sa : selfAdjoint (Matrix (Fin k) (Fin k) ℝ) :=
    ⟨A_star, isHermitian_iff_isSelfAdjoint.mp hA_star.isHermitian⟩
  obtain ⟨ε₁, hε₁_pos, hball⟩ := Metric.isOpen_iff.mp hopen A_sa hA_star
  set ℐ_pos := ℐ.filter (fun I ↦ 0 < ν_star I)
  have hε₂_exists : ∃ ε₂ > 0, ∀ I ∈ ℐ_pos, ε₂ ≤ ν_star I := by
    by_cases hne : ℐ_pos.Nonempty
    · refine ⟨ℐ_pos.inf' hne ν_star, (Finset.lt_inf'_iff hne).mpr fun I hI ↦
        (Finset.mem_filter.mp hI).2, fun I hI ↦ Finset.inf'_le ν_star hI⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun I hI ↦ by simp [hne] at hI⟩
  obtain ⟨ε₂, hε₂_pos, hε₂_le⟩ := hε₂_exists
  refine ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, fun ν A hν ⟨hA_symm, hA_dist⟩ ↦ ?_⟩
  have hA_pd : A.PosDef := by
    let B_sa : selfAdjoint (Matrix (Fin k) (Fin k) ℝ) :=
      ⟨A, isHermitian_iff_isSelfAdjoint.mp (isHermitian_iff_isSymm.mpr hA_symm)⟩
    have hmem : B_sa ∈ Metric.ball A_sa ε₁ := by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
      exact hA_dist.trans_le (min_le_left ε₁ ε₂)
    exact hball hmem
  refine ⟨hA_pd, fun x hx ↦ ?_⟩
  set ℐ_ν := ℐ.filter (fun I ↦ 0 < ν I)
  have hsub_pos : ℐ_pos ⊆ ℐ_ν := by
    intro I hI
    have hI_mem : I ∈ ℐ := (Finset.mem_filter.mp hI).1
    have hlt : |ν I - ν_star I| < ε₂ := (hν I hI_mem).2.trans_le (min_le_right ε₁ ε₂)
    have hle : ε₂ ≤ ν_star I := hε₂_le I hI
    have hν_pos : 0 < ν I := by linarith [(abs_lt.mp hlt).1]
    exact Finset.mem_filter.mpr ⟨hI_mem, hν_pos⟩
  have hsum_star :
      (∑ I ∈ ℐ, ν_star I •
          (Matrix.of fun i j : Fin k ↦
            if i ∈ I ∧ j ∈ I then A_star i j else 0).hermitianPseudoInverse) =
        ∑ I ∈ ℐ_pos, ν_star I •
          (Matrix.of fun i j : Fin k ↦
            if i ∈ I ∧ j ∈ I then A_star i j else 0).hermitianPseudoInverse := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun I hI hnot ↦ ?_
    have hle : ν_star I ≤ 0 := not_lt.mp fun hpos ↦ hnot (Finset.mem_filter.mpr ⟨hI, hpos⟩)
    have h0 : ν_star I = 0 := le_antisymm hle (hν_star I hI)
    simp [h0]
  have hsum_A :
      (∑ I ∈ ℐ, ν I •
          (Matrix.of fun i j : Fin k ↦
            if i ∈ I ∧ j ∈ I then A i j else 0).hermitianPseudoInverse) =
        ∑ I ∈ ℐ_ν, ν I •
          (Matrix.of fun i j : Fin k ↦
            if i ∈ I ∧ j ∈ I then A i j else 0).hermitianPseudoInverse := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun I hI hnot ↦ ?_
    have hle : ν I ≤ 0 := not_lt.mp fun hpos ↦ hnot (Finset.mem_filter.mpr ⟨hI, hpos⟩)
    have h0 : ν I = 0 := le_antisymm hle (hν I hI).1
    simp [h0]
  rw [hsum_star] at hx
  rw [hsum_A]
  have hcoord_star : ∀ I ∈ ℐ_pos, IsCoordSupportedPosDef I
      (ν_star I • (Matrix.of fun i j : Fin k ↦
        if i ∈ I ∧ j ∈ I then A_star i j else 0).hermitianPseudoInverse) :=
    fun I hI ↦ (isCoordSupportedPosDef_hermitianPseudoInverse_coordRestrict hA_star I).smul
      (Finset.mem_filter.mp hI).2
  have hcoord_A : ∀ I ∈ ℐ_ν, IsCoordSupportedPosDef I
      (ν I • (Matrix.of fun i j : Fin k ↦
        if i ∈ I ∧ j ∈ I then A i j else 0).hermitianPseudoInverse) :=
    fun I hI ↦ (isCoordSupportedPosDef_hermitianPseudoInverse_coordRestrict hA_pd I).smul
      (Finset.mem_filter.mp hI).2
  have hx_supp := ((mulVec_range_sum_coordSupportedPosDef hcoord_star).1 x).mp hx
  refine ((mulVec_range_sum_coordSupportedPosDef hcoord_A).1 x).mpr fun i hi ↦ hx_supp i ?_
  intro hi_pos
  obtain ⟨I, hI, hiI⟩ := Finset.mem_biUnion.mp hi_pos
  exact hi (Finset.mem_biUnion.mpr ⟨I, hsub_pos hI, hiI⟩)

end CoordSupport

/-! ### 2. Block coordinate pseudoinverse quadratic form -/

section CoordPseudoInverseQuadForm

/-- If a positive-semidefinite matrix `M` has column space `{x | ∀ i ∉ J, x i = 0}`, then `M`
vanishes off `J × J` and its `J × J` principal submatrix is positive definite. -/
theorem zero_off_support_and_posDef_of_range_mulVec {k : ℕ} {J : Finset (Fin k)}
    {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosSemidef)
    (hrange : Set.range M.mulVec = {x : Fin k → ℝ | ∀ i ∉ J, x i = 0}) :
    (∀ i j : Fin k, (i ∉ J ∨ j ∉ J) → M i j = 0) ∧
      (M.submatrix (Subtype.val : J → Fin k) Subtype.val).PosDef := by
  have hrow : ∀ i j : Fin k, i ∉ J → M i j = 0 := by
    intro i j hi
    have hmem : M *ᵥ Pi.single j (1 : ℝ) ∈ Set.range M.mulVec := ⟨Pi.single j 1, rfl⟩
    rw [hrange] at hmem
    have hcol : (M *ᵥ Pi.single j (1 : ℝ)) i = 0 := hmem i hi
    have hval : (M *ᵥ Pi.single j (1 : ℝ)) i = M i j := by
      simp [mulVec, dotProduct, Pi.single_apply]
    rwa [hval] at hcol
  have hzero : ∀ i j : Fin k, (i ∉ J ∨ j ∉ J) → M i j = 0 := by
    intro i j hij
    rcases hij with hi | hj
    · exact hrow i j hi
    · have hsym : M i j = M j i := by
        simpa only [conjTranspose_apply, star_trivial] using hM.isHermitian.apply j i
      rw [hsym, hrow j i hj]
  set M_J := M.submatrix (Subtype.val : J → Fin k) Subtype.val
  have hMJ_psd : M_J.PosSemidef := hM.submatrix Subtype.val
  have hsurj : Function.Surjective (Matrix.toLin' M_J) := by
    intro w
    let wExt : Fin k → ℝ := fun i ↦ if hi : i ∈ J then w ⟨i, hi⟩ else 0
    have hw_mem : wExt ∈ Set.range M.mulVec := by
      rw [hrange]
      intro i hi
      simp [wExt, hi]
    obtain ⟨y, hy⟩ := hw_mem
    refine ⟨fun j : J ↦ y j.1, ?_⟩
    ext ⟨i, hi⟩
    have hi_eq := congrFun hy i
    rw [mulVec_eq_ite_submatrix J hzero y i] at hi_eq
    simpa [toLin'_apply, wExt, hi] using hi_eq
  have hinj : Function.Injective (Matrix.toLin' M_J) :=
    LinearMap.injective_iff_surjective.mpr hsurj
  refine ⟨hzero, ?_⟩
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hMJ_psd.isHermitian, fun z hz ↦ ?_⟩
  simp only [star_trivial]
  refine lt_of_le_of_ne (hMJ_psd.dotProduct_mulVec_nonneg z) fun h0 ↦ ?_
  have hmul0 : M_J *ᵥ z = 0 := hMJ_psd.dotProduct_mulVec_zero_iff.mp (by simpa using h0.symm)
  exact hz (hinj (by simpa [toLin'_apply] using hmul0))

/-- If a positive-semidefinite matrix `M : Matrix (Fin k) (Fin k) ℝ` has column space equal to the
coordinate subspace `{x | ∀ i ∉ J, x i = 0}`, then its `J × J` principal submatrix is positive
definite and `x ⬝ᵥ M.hermitianPseudoInverse *ᵥ x` equals the inverse quadratic form of that
submatrix on `(fun i : J ↦ x i.1)` for every `x : Fin k → ℝ`. -/
theorem quadForm_hermitianPseudoInverse_eq_submatrix_inv {k : ℕ} {J : Finset (Fin k)}
    {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosSemidef)
    (hrange : Set.range M.mulVec = {x : Fin k → ℝ | ∀ i ∉ J, x i = 0}) :
    (M.submatrix (Subtype.val : J → Fin k) Subtype.val).PosDef ∧
      ∀ x : Fin k → ℝ,
        x ⬝ᵥ M.hermitianPseudoInverse *ᵥ x =
          (fun i : J ↦ x i.1) ⬝ᵥ
            (M.submatrix (Subtype.val : J → Fin k) (Subtype.val : J → Fin k))⁻¹ *ᵥ
              (fun i : J ↦ x i.1) := by
  obtain ⟨hzero, hsub_pd⟩ := zero_off_support_and_posDef_of_range_mulVec hM hrange
  obtain ⟨hpinv, hcoord⟩ :=
    hermitianPseudoInverse_eq_submatrix_inv_pad J hM.isHermitian hzero hsub_pd
  refine ⟨hsub_pd, fun x ↦ ?_⟩
  rw [hpinv, dotProduct_mulVec_eq_submatrix J hcoord.2.1 x x]
  have hsub_eq :
      (Matrix.of fun i j : Fin k ↦
          if hi : i ∈ J then
            if hj : j ∈ J then
              (M.submatrix (Subtype.val : J → Fin k) (Subtype.val : J → Fin k))⁻¹ ⟨i, hi⟩ ⟨j, hj⟩
            else 0
          else 0).submatrix (Subtype.val : J → Fin k) (Subtype.val : J → Fin k) =
        (M.submatrix (Subtype.val : J → Fin k) (Subtype.val : J → Fin k))⁻¹ := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp [hi, hj]
  rw [hsub_eq]

end CoordPseudoInverseQuadForm

end Papers.arxiv_2603_27414

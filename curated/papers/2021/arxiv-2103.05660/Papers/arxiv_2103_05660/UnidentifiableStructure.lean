module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xing Qiu, Tao Xu, Babak Soltanalizadeh,
   Hulin Wu, "Identifiability Analysis of Linear Ordinary Differential Equation Systems with a
   Single Trajectory", arXiv:2103.05660v1, https://arxiv.org/abs/2103.05660v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05660.Basic
public import Papers.arxiv_2103_05660.RealJordan

/-!
# Structure of Unidentifiable Classes and Worked Low-Dimensional Examples

Formalizes Section 2.2 (Equations (13)–(16), Theorem 2.5, Remark 2), Section 2.3 (Example 1,
Equations (17)–(19)), and Section 3.1 (Example 2, Equation (20)) of Qiu, Xu, Soltanalizadeh, and
Wu, *Identifiability Analysis of Linear Ordinary Differential Equation Systems with a Single
Trajectory* (`arXiv:2103.05660v1`).

## Main declarations

- `zeroBlockSet`, `posBlockSet`, `zeroDimCount`, `zeroProjMatrix`, `posProjMatrix`,
  `zeroBasisMatrix`, `posBasisMatrix`, `zeroJordanMatrix`, `posJordanMatrix`, `activeSubspace`,
  `span_pow_eq_activeSubspace`, `span_odeTrajectory_Icc_eq_activeSubspace`,
  `finrank_activeSubspace`.
- `fullUnidentMap`, `fullUnidentTangent`, `finrank_fullUnidentTangent`,
  `mem_unidentifiableClass_iff_eqOn_activeSubspace`,
  `mem_unidentifiableClass_iff_exists_mul_zeroProjMatrix`,
  `mem_unidentifiableClass_of_mem_iff_sub_eq`.
- `diagSliceUnidentMap`, `diagSliceUnidentTangent`, `finrank_diagSliceUnidentTangent`,
  `zeroProjMatrix_mul_mul_zeroProjMatrix_apply`, `add_diagSlice_eq_conj`,
  `add_diagSlice_mem_unidentifiableClass`, `diagSliceUnidentTangent_lt_fullUnidentTangent`,
  `exists_mem_unidentifiableClass_not_diagSlice`.
- `example1A`, `example1Q`, `example1Decomp`, `example1X0a`, `example1X0b`, `example1Slice`,
  `example1Atilde`, `example1_counterexample_thm_structure`.
- `example2Q`, `example2Lambda`, `example2A`, `example2Decomp`, `example2X0A`, `example2X0B`,
  `example2Decomp_icis_X0A`, `example2Decomp_icis_X0B`.

## Source correspondence

Formalizes `arXiv:2103.05660v1`:
- Section 2.2 (Eqs. (12)–(15), Theorem 2.5, Remark 2): `zeroBlockSet` through
  `exists_mem_unidentifiableClass_not_diagSlice`.
- Section 2.3 (Example 1, Eqs. (16)–(18)): `example1A` through
  `example1_counterexample_thm_structure`.
- Section 3.1 (Example 2, Eq. (19)): `example2Q` through
  `isIdentifiableAt_example2X0B`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_05660

open Matrix
open scoped Matrix

/-! ### 1. Zero/Positive Block Partition, Projectors, and Active Subspace -/

section BlockPartition

variable {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}

/-- The index set $S_0$ of real Jordan blocks whose modal weight norm in `x₀` vanishes. -/
def zeroBlockSet (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) : Finset (Fin D.numBlocks) :=
  @Finset.filter _ (fun k ↦ D.blockWeightNorm x₀ k = 0) (Classical.decPred _) Finset.univ
theorem zeroBlockSet_def (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    zeroBlockSet D x₀ =
      @Finset.filter _ (fun k ↦ D.blockWeightNorm x₀ k = 0) (Classical.decPred _) Finset.univ := by
  rfl
@[simp, grind =]
theorem mem_zeroBlockSet_iff {D : RealJordanDecomp A} {x₀ : Fin d → ℝ} {k : Fin D.numBlocks} :
    k ∈ zeroBlockSet D x₀ ↔ D.blockWeightNorm x₀ k = 0 := by simp [zeroBlockSet]

/-- The index set $S_+$ of real Jordan blocks with nonzero modal weight norm in `x₀`. -/
def posBlockSet (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) : Finset (Fin D.numBlocks) :=
  Finset.univ \ zeroBlockSet D x₀
theorem posBlockSet_def (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    posBlockSet D x₀ = Finset.univ \ zeroBlockSet D x₀ := by rfl
@[simp, grind =]
theorem mem_posBlockSet_iff {D : RealJordanDecomp A} {x₀ : Fin d → ℝ} {k : Fin D.numBlocks} :
    k ∈ posBlockSet D x₀ ↔ D.blockWeightNorm x₀ k ≠ 0 := by simp [posBlockSet]

theorem disjoint_zeroBlockSet_posBlockSet (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    Disjoint (zeroBlockSet D x₀) (posBlockSet D x₀) := Finset.disjoint_sdiff
theorem zeroBlockSet_union_posBlockSet (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    zeroBlockSet D x₀ ∪ posBlockSet D x₀ = Finset.univ := by ext k; simp [posBlockSet]

/-- Total dimension $d_0$ of all Jordan blocks belonging to `zeroBlockSet D x₀`. -/
def zeroDimCount (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) : ℕ :=
  (Finset.univ.filter fun r : Fin d ↦ D.blockOfDim r ∈ zeroBlockSet D x₀).card
theorem zeroDimCount_def (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    zeroDimCount D x₀ =
      (Finset.univ.filter fun r : Fin d ↦ D.blockOfDim r ∈ zeroBlockSet D x₀).card := by rfl
theorem zeroDimCount_le (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) : zeroDimCount D x₀ ≤ d := by
  simpa [zeroDimCount] using
    Finset.card_le_univ (Finset.univ.filter fun r : Fin d ↦ D.blockOfDim r ∈ zeroBlockSet D x₀)

/-- Diagonal projector matrix $I_0$ onto coordinates in `zeroBlockSet D x₀`. -/
def zeroProjMatrix (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun r ↦ if D.blockOfDim r ∈ zeroBlockSet D x₀ then 1 else 0
theorem zeroProjMatrix_def (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    zeroProjMatrix D x₀ =
      Matrix.diagonal fun r ↦ if D.blockOfDim r ∈ zeroBlockSet D x₀ then 1 else 0 := by rfl
@[simp, grind =]
theorem zeroProjMatrix_apply (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) (r c : Fin d) :
    zeroProjMatrix D x₀ r c =
      if r = c then (if D.blockOfDim r ∈ zeroBlockSet D x₀ then 1 else 0) else 0 := by
  simp [zeroProjMatrix, diagonal_apply]

/-- Complementary diagonal projector matrix $I_+ = I - I_0$ onto active coordinates. -/
def posProjMatrix (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - zeroProjMatrix D x₀
theorem posProjMatrix_def (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    posProjMatrix D x₀ = 1 - zeroProjMatrix D x₀ := by rfl

/-- Diagonal representation of `posProjMatrix` via `posBlockSet`. -/
theorem posProjMatrix_eq_diagonal (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    posProjMatrix D x₀ =
      Matrix.diagonal fun r ↦ if D.blockOfDim r ∈ posBlockSet D x₀ then 1 else 0 := by
  ext r c
  by_cases hrc : r = c
  · subst hrc
    by_cases h0 : D.blockWeightNorm x₀ (D.blockOfDim r) = 0 <;>
      simp [posProjMatrix, zeroProjMatrix, h0]
  · simp [posProjMatrix, zeroProjMatrix, hrc]

@[simp, grind =]
theorem posProjMatrix_apply (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) (r c : Fin d) :
    posProjMatrix D x₀ r c =
      if r = c then (if D.blockOfDim r ∈ posBlockSet D x₀ then 1 else 0) else 0 := by
  rw [posProjMatrix_eq_diagonal, diagonal_apply]

@[simp] theorem zeroProjMatrix_mul_self (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    zeroProjMatrix D x₀ * zeroProjMatrix D x₀ = zeroProjMatrix D x₀ := by
  rw [zeroProjMatrix_def, diagonal_mul_diagonal]; congr 1; ext r; split_ifs <;> simp
@[simp] theorem posProjMatrix_mul_self (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    posProjMatrix D x₀ * posProjMatrix D x₀ = posProjMatrix D x₀ := by
  rw [posProjMatrix_eq_diagonal, diagonal_mul_diagonal]; congr 1; ext r; split_ifs <;> simp
@[simp] theorem zeroProjMatrix_mul_posProjMatrix (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    zeroProjMatrix D x₀ * posProjMatrix D x₀ = 0 := by
  rw [posProjMatrix_def, mul_sub, Matrix.mul_one, zeroProjMatrix_mul_self, sub_self]
@[simp] theorem posProjMatrix_mul_zeroProjMatrix (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    posProjMatrix D x₀ * zeroProjMatrix D x₀ = 0 := by
  rw [posProjMatrix_def, sub_mul, Matrix.one_mul, zeroProjMatrix_mul_self, sub_self]
@[simp] theorem zeroProjMatrix_add_posProjMatrix (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    zeroProjMatrix D x₀ + posProjMatrix D x₀ = 1 := by rw [posProjMatrix_def, add_sub_cancel]
@[simp] theorem zeroProjMatrix_transpose (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    (zeroProjMatrix D x₀)ᵀ = zeroProjMatrix D x₀ := by rw [zeroProjMatrix_def, diagonal_transpose]
@[simp] theorem posProjMatrix_transpose (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    (posProjMatrix D x₀)ᵀ = posProjMatrix D x₀ := by
  rw [posProjMatrix_eq_diagonal, diagonal_transpose]

/-- `zeroProjMatrix` commutes with the real Jordan matrix: $I_0 J = J I_0$. -/
theorem zeroProjMatrix_mul_jordanMatrix (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    zeroProjMatrix D x₀ * D.jordanMatrix = D.jordanMatrix * zeroProjMatrix D x₀ :=
  D.diagonal_comp_blockOfDim_mul_jordanMatrix fun k ↦ if k ∈ zeroBlockSet D x₀ then 1 else 0

/-- `posProjMatrix` commutes with the real Jordan matrix: $I_+ J = J I_+$. -/
theorem posProjMatrix_mul_jordanMatrix (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    posProjMatrix D x₀ * D.jordanMatrix = D.jordanMatrix * posProjMatrix D x₀ := by
  rw [posProjMatrix_def, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
    zeroProjMatrix_mul_jordanMatrix]

/-- Basis matrix $Q_0 = Q I_0$ keeping columns in `zeroBlockSet D x₀`. -/
def zeroBasisMatrix (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  D.Q * zeroProjMatrix D x₀
theorem zeroBasisMatrix_def (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    zeroBasisMatrix D x₀ = D.Q * zeroProjMatrix D x₀ := by rfl

/-- Basis matrix $Q_+ = Q I_+$ keeping columns in `posBlockSet D x₀`. -/
def posBasisMatrix (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  D.Q * posProjMatrix D x₀
theorem posBasisMatrix_def (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    posBasisMatrix D x₀ = D.Q * posProjMatrix D x₀ := by rfl

/-- Additive decomposition $Q_0 + Q_+ = Q$. -/
theorem zeroBasisMatrix_add_posBasisMatrix (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    zeroBasisMatrix D x₀ + posBasisMatrix D x₀ = D.Q := by
  rw [zeroBasisMatrix_def, posBasisMatrix_def, ← mul_add, zeroProjMatrix_add_posProjMatrix,
    Matrix.mul_one]

/-- Jordan block projection $J_0 = I_0 J I_0$ onto `zeroBlockSet D x₀`. -/
def zeroJordanMatrix (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  zeroProjMatrix D x₀ * D.jordanMatrix * zeroProjMatrix D x₀
theorem zeroJordanMatrix_def (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    zeroJordanMatrix D x₀ = zeroProjMatrix D x₀ * D.jordanMatrix * zeroProjMatrix D x₀ := by rfl

/-- Jordan block projection $J_+ = I_+ J I_+$ onto `posBlockSet D x₀`. -/
def posJordanMatrix (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  posProjMatrix D x₀ * D.jordanMatrix * posProjMatrix D x₀
theorem posJordanMatrix_def (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    posJordanMatrix D x₀ = posProjMatrix D x₀ * D.jordanMatrix * posProjMatrix D x₀ := by rfl

theorem zeroJordanMatrix_eq_mul (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    zeroJordanMatrix D x₀ = D.jordanMatrix * zeroProjMatrix D x₀ := by
  rw [zeroJordanMatrix_def, zeroProjMatrix_mul_jordanMatrix, Matrix.mul_assoc,
    zeroProjMatrix_mul_self]
theorem posJordanMatrix_eq_mul (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    posJordanMatrix D x₀ = D.jordanMatrix * posProjMatrix D x₀ := by
  rw [posJordanMatrix_def, posProjMatrix_mul_jordanMatrix, Matrix.mul_assoc,
    posProjMatrix_mul_self]
theorem zeroJordanMatrix_add_posJordanMatrix (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    zeroJordanMatrix D x₀ + posJordanMatrix D x₀ = D.jordanMatrix := by
  rw [zeroJordanMatrix_eq_mul, posJordanMatrix_eq_mul, ← mul_add,
    zeroProjMatrix_add_posProjMatrix, Matrix.mul_one]

/-- The active $A$-invariant subspace $L_+ = \bigsqcup_{k \in S_+} L_k$. -/
def activeSubspace (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) : Submodule ℝ (Fin d → ℝ) :=
  ⨆ k ∈ posBlockSet D x₀, D.blockSubspace k
theorem activeSubspace_def (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    activeSubspace D x₀ = ⨆ k ∈ posBlockSet D x₀, D.blockSubspace k := by rfl

private lemma mem_biSup_coordBlockSubspace_iff (D : RealJordanDecomp A)
    (S : Finset (Fin D.numBlocks)) (y : Fin d → ℝ) :
    y ∈ (⨆ k ∈ S, D.coordBlockSubspace k) ↔ ∀ r : Fin d, D.blockOfDim r ∉ S → y r = 0 := by
  constructor
  · intro hy
    refine Submodule.iSup_induction
      (motive := fun w ↦ ∀ r : Fin d, D.blockOfDim r ∉ S → w r = 0)
      (fun k ↦ ⨆ (_ : k ∈ S), D.coordBlockSubspace k) hy
      (fun k w hw ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ h₁ h₂ r hr ↦ by simp [h₁ r hr, h₂ r hr])
    refine Submodule.iSup_induction
      (motive := fun z ↦ ∀ r : Fin d, D.blockOfDim r ∉ S → z r = 0)
      (fun (_ : k ∈ S) ↦ D.coordBlockSubspace k) hw
      (fun hk z hz r hr ↦ D.mem_coordBlockSubspace_iff.mp hz r fun h ↦ hr (h ▸ hk))
      (fun _ _ ↦ rfl) (fun _ _ h₁ h₂ r hr ↦ by simp [h₁ r hr, h₂ r hr])
  · intro hy
    have hsum : y = ∑ k ∈ S, D.coordProj k y := by
      ext r; rw [Finset.sum_apply]
      by_cases hr : D.blockOfDim r ∈ S
      · rw [Finset.sum_eq_single (D.blockOfDim r)]
        · simp [RealJordanDecomp.coordProj_apply]
        · intro k _ hk; simp [RealJordanDecomp.coordProj_apply, hk.symm]
        · intro hm; exact absurd hr hm
      · rw [hy r hr, Finset.sum_eq_zero]
        intro k hk
        simp [RealJordanDecomp.coordProj_apply, show D.blockOfDim r ≠ k from fun h ↦ hr (h ▸ hk)]
    rw [hsum]
    exact Submodule.sum_mem _ fun k hk ↦
      (le_trans (le_iSup (fun (_ : k ∈ S) ↦ D.coordBlockSubspace k) hk)
        (le_iSup (fun k' ↦ ⨆ (_ : k' ∈ S), D.coordBlockSubspace k') k))
        (D.coordProj_mem_coordBlockSubspace k y)

private lemma mem_biSup_blockSubspace_iff (D : RealJordanDecomp A)
    (S : Finset (Fin D.numBlocks)) (v : Fin d → ℝ) :
    v ∈ (⨆ k ∈ S, D.blockSubspace k) ↔ ∀ r : Fin d, D.blockOfDim r ∉ S → (D.Q⁻¹ *ᵥ v) r = 0 := by
  have hmap : (⨆ k ∈ S, D.blockSubspace k) =
      (⨆ k ∈ S, D.coordBlockSubspace k).map D.qLinearEquiv.toLinearMap := by
    rw [Submodule.map_iSup]; refine iSup_congr fun k ↦ ?_
    rw [Submodule.map_iSup]; exact iSup_congr fun _ ↦ D.blockSubspace_eq_map_qLinearEquiv k
  rw [hmap, ← mem_biSup_coordBlockSubspace_iff D S (D.Q⁻¹ *ᵥ v)]
  constructor
  · rintro ⟨y, hy, hyv⟩
    have hy' : D.Q⁻¹ *ᵥ v = y := by
      rw [← hyv, LinearEquiv.coe_coe, RealJordanDecomp.qLinearEquiv_apply, mulVec_mulVec,
        D.Q_inv_mul, one_mulVec]
    rwa [hy']
  · intro hv; exact ⟨D.Q⁻¹ *ᵥ v, hv, by simp [mulVec_mulVec]⟩

/-- Membership in `activeSubspace D x₀` is equivalent to $I_0 Q^{-1} v = 0$. -/
theorem mem_activeSubspace_iff_zeroProjMatrix_mulVec_eq_zero (D : RealJordanDecomp A)
    (x₀ v : Fin d → ℝ) :
    v ∈ activeSubspace D x₀ ↔ zeroProjMatrix D x₀ *ᵥ (D.Q⁻¹ *ᵥ v) = 0 := by
  rw [activeSubspace_def, mem_biSup_blockSubspace_iff]
  constructor
  · intro hv; ext r; rw [zeroProjMatrix_def, mulVec_diagonal, Pi.zero_apply]
    by_cases h0 : D.blockOfDim r ∈ zeroBlockSet D x₀
    · simp only [h0, ↓reduceIte, one_mul]; exact hv r (by simpa [posBlockSet] using h0)
    · simp only [h0, ↓reduceIte, zero_mul]
  · intro h0 r hr
    have hr0 : D.blockOfDim r ∈ zeroBlockSet D x₀ := by simpa [posBlockSet] using hr
    have hval := congrFun h0 r
    simpa only [zeroProjMatrix_def, mulVec_diagonal, hr0, ↓reduceIte, one_mul, Pi.zero_apply]
      using hval

/-- `activeSubspace D x₀` equals the column space of $Q_+ = Q I_+$. -/
theorem activeSubspace_eq_range_posBasisMatrix (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    activeSubspace D x₀ = LinearMap.range (posBasisMatrix D x₀).mulVecLin := by
  ext v; rw [mem_activeSubspace_iff_zeroProjMatrix_mulVec_eq_zero, LinearMap.mem_range]
  constructor
  · intro hv; refine ⟨D.Q⁻¹ *ᵥ v, ?_⟩
    have hdecomp : D.Q⁻¹ *ᵥ v =
        zeroProjMatrix D x₀ *ᵥ (D.Q⁻¹ *ᵥ v) + posProjMatrix D x₀ *ᵥ (D.Q⁻¹ *ᵥ v) := by
      rw [← add_mulVec, zeroProjMatrix_add_posProjMatrix, one_mulVec]
    have hpos : posProjMatrix D x₀ *ᵥ (D.Q⁻¹ *ᵥ v) = D.Q⁻¹ *ᵥ v := by
      rw [hv, zero_add] at hdecomp; exact hdecomp.symm
    rw [mulVecLin_apply, posBasisMatrix_def, ← mulVec_mulVec, hpos, mulVec_mulVec, D.mul_Q_inv,
      one_mulVec]
  · rintro ⟨u, rfl⟩
    have hkill : zeroProjMatrix D x₀ * D.Q⁻¹ * (D.Q * posProjMatrix D x₀) = 0 := by
      calc
        _ = zeroProjMatrix D x₀ * (D.Q⁻¹ * D.Q) * posProjMatrix D x₀ := by
          simp only [Matrix.mul_assoc]
        _ = 0 := by rw [D.Q_inv_mul, Matrix.mul_one, zeroProjMatrix_mul_posProjMatrix]
    rw [mulVecLin_apply, posBasisMatrix_def, mulVec_mulVec, mulVec_mulVec, hkill, zero_mulVec]

/-- `activeSubspace D x₀` is an $A$-invariant subspace. -/
theorem isInvariantSubspace_activeSubspace (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    IsInvariantSubspace A (activeSubspace D x₀) := by
  rw [← mem_invtSubmodule_mulVecLin_iff, Module.End.mem_invtSubmodule_iff_map_le,
    activeSubspace_def]
  refine Submodule.map_le_iff_le_comap.mpr (iSup₂_le fun k hk ↦ ?_)
  exact (D.blockSubspace_mem_invtSubmodule k).trans (Submodule.comap_mono
    (le_trans (le_iSup (fun (_ : k ∈ posBlockSet D x₀) ↦ D.blockSubspace k) hk)
      (le_iSup (fun k' ↦ ⨆ (_ : k' ∈ posBlockSet D x₀), D.blockSubspace k') k)))

/-- The initial state `x₀` belongs to `activeSubspace D x₀`. -/
theorem mem_activeSubspace_self (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    x₀ ∈ activeSubspace D x₀ := by
  suffices ∑ k : Fin D.numBlocks, D.blockComponent x₀ k ∈ activeSubspace D x₀ by
    rwa [D.sum_blockComponent] at this
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  by_cases hk : k ∈ posBlockSet D x₀
  · rw [activeSubspace_def]
    exact (le_trans (le_iSup (fun (_ : k ∈ posBlockSet D x₀) ↦ D.blockSubspace k) hk)
      (le_iSup (fun k' ↦ ⨆ (_ : k' ∈ posBlockSet D x₀), D.blockSubspace k') k))
      (D.blockComponent_mem_blockSubspace x₀ k)
  · have h0 : D.blockWeightNorm x₀ k = 0 := by simpa [posBlockSet] using hk
    rw [(D.blockComponent_eq_zero_iff x₀ k).mpr h0]; exact Submodule.zero_mem _

/-- Exact dimension `d - zeroDimCount D x₀` of `activeSubspace D x₀`. -/
theorem finrank_activeSubspace (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    Module.finrank ℝ (activeSubspace D x₀) = d - zeroDimCount D x₀ := by
  let P : Fin d → Prop := fun r ↦ D.blockOfDim r ∈ posBlockSet D x₀
  let e : activeSubspace D x₀ ≃ₗ[ℝ] ({r : Fin d // P r} → ℝ) :=
    { toFun := fun v r ↦ (D.Q⁻¹ *ᵥ v.1) r.1
      map_add' := fun u v ↦ by ext r; simp [mulVec_add]
      map_smul' := fun c v ↦ by ext r; simp [mulVec_smul]
      invFun := fun f ↦
        ⟨D.Q *ᵥ fun r ↦ if hr : P r then f ⟨r, hr⟩ else 0, by
          rw [activeSubspace_def, mem_biSup_blockSubspace_iff]
          intro r hr; rw [mulVec_mulVec, D.Q_inv_mul, one_mulVec]; simp only [P, hr, ↓reduceDIte]⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        ext r
        have hv' := (mem_biSup_blockSubspace_iff D (posBlockSet D x₀) v).mp hv
        have hy : (fun s ↦ if hs : P s then (D.Q⁻¹ *ᵥ v) s else 0) = D.Q⁻¹ *ᵥ v := by
          ext s; by_cases hs : P s
          · simp only [hs, ↓reduceDIte]
          · simp only [hs, ↓reduceDIte, hv' s hs]
        change (D.Q *ᵥ (fun s ↦ if hs : P s then (D.Q⁻¹ *ᵥ v) s else 0)) r = v r
        rw [hy, mulVec_mulVec, D.mul_Q_inv, one_mulVec]
      right_inv := fun f ↦ by
        ext ⟨r, hr⟩
        change (D.Q⁻¹ *ᵥ (D.Q *ᵥ fun s ↦ if hs : P s then f ⟨s, hs⟩ else 0)) r = f ⟨r, hr⟩
        rw [mulVec_mulVec, D.Q_inv_mul, one_mulVec]; simp only [hr, ↓reduceDIte] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]
  have hdisj : Disjoint
      (Finset.univ.filter fun r : Fin d ↦ D.blockOfDim r ∈ zeroBlockSet D x₀)
      (Finset.univ.filter fun r : Fin d ↦ D.blockOfDim r ∈ posBlockSet D x₀) := by
    rw [Finset.disjoint_filter]; intro r _ h0 hp; exact (Finset.mem_sdiff.mp hp).2 h0
  have hunion :
      (Finset.univ.filter fun r : Fin d ↦ D.blockOfDim r ∈ zeroBlockSet D x₀) ∪
        (Finset.univ.filter fun r : Fin d ↦ D.blockOfDim r ∈ posBlockSet D x₀) = Finset.univ := by
    ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h0 : D.blockOfDim r ∈ zeroBlockSet D x₀
    · exact Or.inl h0
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0⟩)
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
  rw [zeroDimCount_def]
  change (Finset.univ.filter fun r : Fin d ↦ D.blockOfDim r ∈ posBlockSet D x₀).card = _
  omega

/-- When `A` has distinct complex eigenvalues, the Krylov subspace generated by `x₀` equals
`activeSubspace D x₀`. -/
theorem span_pow_eq_activeSubspace (D : RealJordanDecomp A) (hdist : D.HasDistinctEigenvalues)
    (x₀ : Fin d → ℝ) :
    Submodule.span ℝ (Set.range fun k : ℕ ↦ A ^ k *ᵥ x₀) = activeSubspace D x₀ := by
  let K : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (Set.range fun k : ℕ ↦ A ^ k *ᵥ x₀)
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨k, rfl⟩
    exact pow_mulVec_mem_of_isInvariantSubspace (isInvariantSubspace_activeSubspace D x₀)
      (mem_activeSubspace_self D x₀) k
  · obtain ⟨S, hKS⟩ := (D.mem_invtSubmodule_iff hdist K).mp
      (mem_invtSubmodule_mulVecLin_iff.mpr (isInvariantSubspace_span_pow A x₀))
    have hx₀K : x₀ ∈ ⨆ k ∈ S, D.blockSubspace k := by
      rw [← hKS]; simpa using (Submodule.subset_span ⟨0, rfl⟩ : A ^ 0 *ᵥ x₀ ∈ K)
    have hsub : posBlockSet D x₀ ⊆ S := by
      intro k hk; by_contra hkS
      have hcoord0 : D.coordProj k (D.tildeInit x₀) = 0 := by
        ext r; simp only [RealJordanDecomp.coordProj_apply, Pi.zero_apply]
        split_ifs with hr
        · rw [D.tildeInit_def]; exact (mem_biSup_blockSubspace_iff D S x₀).mp hx₀K r (hr ▸ hkS)
        · rfl
      have hcomp0 : D.blockComponent x₀ k = 0 := by rw [D.blockComponent_def, hcoord0, mulVec_zero]
      exact (mem_posBlockSet_iff.mp hk) ((D.blockComponent_eq_zero_iff x₀ k).mp hcomp0)
    change activeSubspace D x₀ ≤ K
    rw [activeSubspace_def, hKS]
    exact iSup₂_le fun k hk ↦ le_trans (le_iSup (fun (_ : k ∈ S) ↦ D.blockSubspace k) (hsub hk))
      (le_iSup (fun k' ↦ ⨆ (_ : k' ∈ S), D.blockSubspace k') k)

/-- Over `0 < T`, when `A` has distinct complex eigenvalues, the trajectory span on `[0, T]` equals
`activeSubspace D x₀`. -/
theorem span_odeTrajectory_Icc_eq_activeSubspace (D : RealJordanDecomp A)
    (hdist : D.HasDistinctEigenvalues) (x₀ : Fin d → ℝ) {T : ℝ} (hT : 0 < T) :
    Submodule.span ℝ (odeTrajectory A x₀ '' Set.Icc 0 T) = activeSubspace D x₀ := by
  rw [span_odeTrajectory_Icc_eq_span_pow A x₀ hT, span_pow_eq_activeSubspace D hdist x₀]

/-- When `A` has distinct eigenvalues and `0 < T`, `(A, x₀)`-identifiability is equivalent to
having no zero-weight blocks. -/
theorem isIdentifiableAt_iff_zeroBlockSet_eq_empty (D : RealJordanDecomp A)
    (hdist : D.HasDistinctEigenvalues) (x₀ : Fin d → ℝ) {T : ℝ} (hT : 0 < T) :
    IsIdentifiableAt A x₀ T ↔ zeroBlockSet D x₀ = ∅ := by
  rw [isIdentifiableAt_iff_forall_isProperInvariantSubspace hT]
  have h1 : (∀ L, IsProperInvariantSubspace A L → x₀ ∉ L) ↔
      ¬ ∃ L : Submodule ℝ (Fin d → ℝ),
        L ∈ Module.End.invtSubmodule A.mulVecLin ∧ L ≠ ⊤ ∧ x₀ ∈ L := by
    simp only [isProperInvariantSubspace_iff, mem_invtSubmodule_mulVecLin_iff]
    push Not; exact ⟨fun h L hinv hne ↦ h L ⟨hinv, hne⟩, fun h L ⟨hinv, hne⟩ ↦ h L hinv hne⟩
  rw [h1, D.exists_proper_invtSubmodule_mem_iff_exists_blockWeightNorm_eq_zero hdist x₀,
    Finset.eq_empty_iff_forall_notMem]
  simp

end BlockPartition

/-! ### 2. Exact Structure of Unidentifiable Classes and Diagonal-Slice Comparison -/

section StructureTheorem

variable {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}

private def conjMatrixEquiv (D : RealJordanDecomp A) :
    Matrix (Fin d) (Fin d) ℝ ≃ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun M := D.Q * M * D.Q⁻¹
  map_add' M₁ M₂ := by simp [mul_add, add_mul]
  map_smul' c M := by simp
  invFun N := D.Q⁻¹ * N * D.Q
  left_inv M := by
    calc
      D.Q⁻¹ * (D.Q * M * D.Q⁻¹) * D.Q = (D.Q⁻¹ * D.Q) * M * (D.Q⁻¹ * D.Q) := by
        simp only [Matrix.mul_assoc]
      _ = M := by rw [D.Q_inv_mul, Matrix.one_mul, Matrix.mul_one]
  right_inv N := by
    calc
      D.Q * (D.Q⁻¹ * N * D.Q) * D.Q⁻¹ = (D.Q * D.Q⁻¹) * N * (D.Q * D.Q⁻¹) := by
        simp only [Matrix.mul_assoc]
      _ = N := by rw [D.mul_Q_inv, Matrix.one_mul, Matrix.mul_one]

private lemma mem_unidentifiableClass_iff_eqOn_span_pow_aux {x₀ : Fin d → ℝ} {T : ℝ} (hT : 0 < T)
    (B : Matrix (Fin d) (Fin d) ℝ) :
    B ∈ unidentifiableClass A x₀ T ↔
      ∀ v ∈ Submodule.span ℝ (Set.range fun k : ℕ ↦ A ^ k *ᵥ x₀), B *ᵥ v = A *ᵥ v := by
  rw [mem_unidentifiableClass_iff_forall_pow hT]
  constructor
  · intro hpow v hv
    refine Submodule.span_induction (p := fun y _ ↦ B *ᵥ y = A *ᵥ y)
      (fun _ hy ↦ by
        rcases hy with ⟨k, rfl⟩
        calc
          B *ᵥ (A ^ k *ᵥ x₀) = B *ᵥ (B ^ k *ᵥ x₀) := by rw [hpow k]
          _ = B ^ (k + 1) *ᵥ x₀ := by rw [mulVec_mulVec, ← pow_succ']
          _ = A ^ (k + 1) *ᵥ x₀ := hpow (k + 1)
          _ = A *ᵥ (A ^ k *ᵥ x₀) := by rw [pow_succ', mulVec_mulVec])
      (by simp) (fun u w _ _ hu hw ↦ by rw [mulVec_add, mulVec_add, hu, hw])
      (fun c u _ hu ↦ by rw [mulVec_smul, mulVec_smul, hu]) hv
  · intro hEq k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, hEq _ (Submodule.subset_span ⟨k, rfl⟩),
        mulVec_mulVec, ← pow_succ']

/-- When `A` has distinct complex eigenvalues and `0 < T`, `B ∈ unidentifiableClass A x₀ T` iff
`B` and `A` agree on `activeSubspace D x₀`. -/
theorem mem_unidentifiableClass_iff_eqOn_activeSubspace (D : RealJordanDecomp A)
    (hdist : D.HasDistinctEigenvalues) (x₀ : Fin d → ℝ) {T : ℝ} (hT : 0 < T)
    (B : Matrix (Fin d) (Fin d) ℝ) :
    B ∈ unidentifiableClass A x₀ T ↔ ∀ v ∈ activeSubspace D x₀, B *ᵥ v = A *ᵥ v := by
  rw [mem_unidentifiableClass_iff_eqOn_span_pow_aux hT, span_pow_eq_activeSubspace D hdist x₀]

/-- Linear parametrization $E \mapsto Q (E I_0) Q^{-1}$ of the full unidentifiable tangent space. -/
def fullUnidentMap (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun E := D.Q * (E * zeroProjMatrix D x₀) * D.Q⁻¹
  map_add' E₁ E₂ := by simp [add_mul, mul_add]
  map_smul' c E := by simp
@[simp, grind =] theorem fullUnidentMap_apply (D : RealJordanDecomp A) (x₀ : Fin d → ℝ)
    (E : Matrix (Fin d) (Fin d) ℝ) :
    fullUnidentMap D x₀ E = D.Q * (E * zeroProjMatrix D x₀) * D.Q⁻¹ := by rfl

/-- Full tangent subspace $\{Q (E I_0) Q^{-1} : E \in M_{d \times d}(\mathbb{R})\}$ of
`[A]_{x₀}`. -/
def fullUnidentTangent (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
  LinearMap.range (fullUnidentMap D x₀)
theorem fullUnidentTangent_def (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    fullUnidentTangent D x₀ = LinearMap.range (fullUnidentMap D x₀) := by rfl
theorem mem_fullUnidentTangent_iff {D : RealJordanDecomp A} {x₀ : Fin d → ℝ}
    {Δ : Matrix (Fin d) (Fin d) ℝ} :
    Δ ∈ fullUnidentTangent D x₀ ↔
      ∃ E : Matrix (Fin d) (Fin d) ℝ, D.Q * (E * zeroProjMatrix D x₀) * D.Q⁻¹ = Δ := by rfl

/-- Every matrix of the form $A + Q (E I_0) Q^{-1}$ lies in `unidentifiableClass A x₀ T`. -/
theorem add_fullUnident_mem_unidentifiableClass (D : RealJordanDecomp A) (x₀ : Fin d → ℝ)
    {T : ℝ} (hT : 0 < T) (E : Matrix (Fin d) (Fin d) ℝ) :
    A + D.Q * (E * zeroProjMatrix D x₀) * D.Q⁻¹ ∈ unidentifiableClass A x₀ T := by
  rw [mem_unidentifiableClass_iff_eqOn_span_pow_aux hT]
  intro v hv
  have hv_act : v ∈ activeSubspace D x₀ := by
    refine Submodule.span_le.mpr ?_ hv
    rintro _ ⟨k, rfl⟩
    exact pow_mulVec_mem_of_isInvariantSubspace (isInvariantSubspace_activeSubspace D x₀)
      (mem_activeSubspace_self D x₀) k
  have hv0 : zeroProjMatrix D x₀ *ᵥ (D.Q⁻¹ *ᵥ v) = 0 :=
    (mem_activeSubspace_iff_zeroProjMatrix_mulVec_eq_zero D x₀ v).mp hv_act
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hv0, mulVec_zero,
    mulVec_zero, add_zero]

/-- Sharp exact characterization of `[A]_{x₀}` when `A` has distinct complex eigenvalues and
`0 < T`: $B \in [A]_{\mathbf{x}_0}$ iff $B = A + Q (E I_0) Q^{-1}$ for some $E$. -/
theorem mem_unidentifiableClass_iff_exists_mul_zeroProjMatrix (D : RealJordanDecomp A)
    (hdist : D.HasDistinctEigenvalues) (x₀ : Fin d → ℝ) {T : ℝ} (hT : 0 < T)
    (B : Matrix (Fin d) (Fin d) ℝ) :
    B ∈ unidentifiableClass A x₀ T ↔
      ∃ E : Matrix (Fin d) (Fin d) ℝ, B = A + D.Q * (E * zeroProjMatrix D x₀) * D.Q⁻¹ := by
  constructor
  · intro hB
    have hEq := (mem_unidentifiableClass_iff_eqOn_activeSubspace D hdist x₀ hT B).mp hB
    refine ⟨D.Q⁻¹ * (B - A) * D.Q, ?_⟩
    have hkill : (B - A) * posBasisMatrix D x₀ = 0 := by
      ext r c
      have hv : posBasisMatrix D x₀ *ᵥ Pi.single c 1 ∈ activeSubspace D x₀ := by
        rw [activeSubspace_eq_range_posBasisMatrix]; exact ⟨Pi.single c 1, rfl⟩
      have hcol : ((B - A) * posBasisMatrix D x₀) *ᵥ Pi.single c 1 = 0 := by
        rw [← mulVec_mulVec, sub_mulVec, hEq _ hv, sub_self]
      simpa [mulVec_single_one] using congrFun hcol r
    have hI0 : zeroProjMatrix D x₀ = 1 - posProjMatrix D x₀ := by
      rw [posProjMatrix_def, sub_sub_cancel]
    have hBA : D.Q * ((D.Q⁻¹ * (B - A) * D.Q) * zeroProjMatrix D x₀) * D.Q⁻¹ = B - A := by
      calc
        D.Q * ((D.Q⁻¹ * (B - A) * D.Q) * zeroProjMatrix D x₀) * D.Q⁻¹
            = (D.Q * D.Q⁻¹) * (B - A) * (D.Q * (1 - posProjMatrix D x₀)) * D.Q⁻¹ := by
              rw [hI0]; simp only [Matrix.mul_assoc]
        _ = ((B - A) * D.Q - (B - A) * posBasisMatrix D x₀) * D.Q⁻¹ := by
              rw [D.mul_Q_inv, Matrix.one_mul, mul_sub, Matrix.mul_one, mul_sub, posBasisMatrix_def]
        _ = (B - A) * (D.Q * D.Q⁻¹) := by rw [hkill, sub_zero, Matrix.mul_assoc]
        _ = B - A := by rw [D.mul_Q_inv, Matrix.mul_one]
    rw [hBA, add_sub_cancel]
  · rintro ⟨E, rfl⟩; exact add_fullUnident_mem_unidentifiableClass D x₀ hT E

/-- Difference-space characterization of `[A]_{x₀}` via `fullUnidentTangent`. -/
theorem mem_unidentifiableClass_iff_sub_mem_fullUnidentTangent (D : RealJordanDecomp A)
    (hdist : D.HasDistinctEigenvalues) (x₀ : Fin d → ℝ) {T : ℝ} (hT : 0 < T)
    (B : Matrix (Fin d) (Fin d) ℝ) :
    B ∈ unidentifiableClass A x₀ T ↔ B - A ∈ fullUnidentTangent D x₀ := by
  rw [mem_unidentifiableClass_iff_exists_mul_zeroProjMatrix D hdist x₀ hT,
    mem_fullUnidentTangent_iff]
  exact ⟨fun ⟨E, hE⟩ ↦ ⟨E, by rw [hE, add_sub_cancel_left]⟩,
    fun ⟨E, hE⟩ ↦ ⟨E, by rw [hE, add_sub_cancel]⟩⟩

/-- Two-sided difference characterization: if `A₁ ∈ unidentifiableClass A x₀ T`, then
`A₂ ∈ unidentifiableClass A₁ x₀ T` iff `A₂ - A₁ = Q (E I₀) Q⁻¹` for some `E`. -/
theorem mem_unidentifiableClass_of_mem_iff_sub_eq (D : RealJordanDecomp A)
    (hdist : D.HasDistinctEigenvalues) (x₀ : Fin d → ℝ) {T : ℝ} (hT : 0 < T)
    {A₁ : Matrix (Fin d) (Fin d) ℝ} (hA₁ : A₁ ∈ unidentifiableClass A x₀ T)
    (A₂ : Matrix (Fin d) (Fin d) ℝ) :
    A₂ ∈ unidentifiableClass A₁ x₀ T ↔
      ∃ E : Matrix (Fin d) (Fin d) ℝ, A₂ - A₁ = D.Q * (E * zeroProjMatrix D x₀) * D.Q⁻¹ := by
  rw [unidentifiableClass_eq_of_mem hA₁,
    mem_unidentifiableClass_iff_sub_mem_fullUnidentTangent D hdist x₀ hT]
  have h1 : A₁ - A ∈ fullUnidentTangent D x₀ :=
    (mem_unidentifiableClass_iff_sub_mem_fullUnidentTangent D hdist x₀ hT A₁).mp hA₁
  constructor
  · intro h2
    have hdiff : A₂ - A₁ ∈ fullUnidentTangent D x₀ := by
      simpa using (fullUnidentTangent D x₀).sub_mem h2 h1
    obtain ⟨E, hE⟩ := mem_fullUnidentTangent_iff.mp hdiff
    exact ⟨E, hE.symm⟩
  · rintro ⟨E, hE⟩
    have hdiff : A₂ - A₁ ∈ fullUnidentTangent D x₀ :=
      mem_fullUnidentTangent_iff.mpr ⟨E, hE.symm⟩
    simpa using (fullUnidentTangent D x₀).add_mem hdiff h1

/-- Exact dimension `d * zeroDimCount D x₀` of `fullUnidentTangent D x₀`. -/
theorem finrank_fullUnidentTangent (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    Module.finrank ℝ (fullUnidentTangent D x₀) = d * zeroDimCount D x₀ := by
  let P : Fin d → Prop := fun c ↦ D.blockOfDim c ∈ zeroBlockSet D x₀
  let W : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
    { carrier := {N | ∀ r c, ¬ P c → N r c = 0}
      zero_mem' := fun _ _ _ ↦ rfl
      add_mem' := fun h₁ h₂ r c hc ↦ by simp [h₁ r c hc, h₂ r c hc]
      smul_mem' := fun a _ h r c hc ↦ by simp [h r c hc] }
  have hmap : fullUnidentTangent D x₀ = W.map (conjMatrixEquiv D).toLinearMap := by
    ext Δ; rw [mem_fullUnidentTangent_iff, Submodule.mem_map]
    constructor
    · rintro ⟨E, rfl⟩
      refine ⟨E * zeroProjMatrix D x₀, fun r c hc ↦ ?_, rfl⟩
      rw [zeroProjMatrix_def, mul_diagonal]
      simp only [P] at hc; simp only [hc, ↓reduceIte, mul_zero]
    · rintro ⟨N, hN, rfl⟩; refine ⟨N, ?_⟩
      change D.Q * (N * zeroProjMatrix D x₀) * D.Q⁻¹ = D.Q * N * D.Q⁻¹
      congr 1; congr 1; ext r c; rw [zeroProjMatrix_def, mul_diagonal]
      by_cases hc : P c
      · simp only [P] at hc; simp only [hc, ↓reduceIte, mul_one]
      · have h0 := hN r c hc; simp only [P] at hc; simp only [hc, ↓reduceIte, mul_zero, h0]
  let e : W ≃ₗ[ℝ] (Fin d × {c : Fin d // P c} → ℝ) :=
    { toFun := fun N p ↦ N.1 p.1 p.2.1
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦
        ⟨Matrix.of fun r c ↦ if hc : P c then f (r, ⟨c, hc⟩) else 0,
          fun r c hc ↦ by simp only [of_apply, hc, ↓reduceDIte]⟩
      left_inv := fun ⟨N, hN⟩ ↦ by
        ext r c; change (if hc : P c then N r c else 0) = N r c
        by_cases hc : P c
        · simp only [hc, ↓reduceDIte]
        · simp only [hc, ↓reduceDIte, hN r c hc]
      right_inv := fun f ↦ by
        ext ⟨r, ⟨c, hc⟩⟩; change (if hc' : P c then f (r, ⟨c, hc'⟩) else 0) = f (r, ⟨c, hc⟩)
        simp only [hc, ↓reduceDIte] }
  rw [hmap, ((conjMatrixEquiv D).submoduleMap W).finrank_eq.symm, e.finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_subtype, zeroDimCount_def]

/-- Linear parametrization $M \mapsto Q (I_0 M I_0) Q^{-1}$ of the diagonal-block slice. -/
def diagSliceUnidentMap (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun M := D.Q * (zeroProjMatrix D x₀ * M * zeroProjMatrix D x₀) * D.Q⁻¹
  map_add' M₁ M₂ := by simp [add_mul, mul_add]
  map_smul' c M := by simp
@[simp, grind =] theorem diagSliceUnidentMap_apply (D : RealJordanDecomp A) (x₀ : Fin d → ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    diagSliceUnidentMap D x₀ M =
      D.Q * (zeroProjMatrix D x₀ * M * zeroProjMatrix D x₀) * D.Q⁻¹ := by rfl

/-- Diagonal-block slice $\{Q (I_0 M I_0) Q^{-1} : M \in M_{d \times d}(\mathbb{R})\}$ inside
`fullUnidentTangent D x₀`. -/
def diagSliceUnidentTangent (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
  LinearMap.range (diagSliceUnidentMap D x₀)
theorem diagSliceUnidentTangent_def (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    diagSliceUnidentTangent D x₀ = LinearMap.range (diagSliceUnidentMap D x₀) := by rfl
theorem mem_diagSliceUnidentTangent_iff {D : RealJordanDecomp A} {x₀ : Fin d → ℝ}
    {Δ : Matrix (Fin d) (Fin d) ℝ} :
    Δ ∈ diagSliceUnidentTangent D x₀ ↔
      ∃ M : Matrix (Fin d) (Fin d) ℝ,
        D.Q * (zeroProjMatrix D x₀ * M * zeroProjMatrix D x₀) * D.Q⁻¹ = Δ := by rfl

/-- Exact entrywise formula for $I_0 M I_0$: entry `(r, c)` is retained iff both blocks lie in
`zeroBlockSet D x₀`. -/
theorem zeroProjMatrix_mul_mul_zeroProjMatrix_apply (D : RealJordanDecomp A) (x₀ : Fin d → ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (r c : Fin d) :
    (zeroProjMatrix D x₀ * M * zeroProjMatrix D x₀) r c =
      if D.blockOfDim r ∈ zeroBlockSet D x₀ ∧ D.blockOfDim c ∈ zeroBlockSet D x₀ then M r c
      else 0 := by
  rw [zeroProjMatrix_def, mul_diagonal, diagonal_mul]
  by_cases hr : D.blockOfDim r ∈ zeroBlockSet D x₀ <;>
    by_cases hc : D.blockOfDim c ∈ zeroBlockSet D x₀ <;>
    simp only [hr, hc, and_self, and_false, false_and, ↓reduceIte, one_mul, mul_one, zero_mul,
      mul_zero]

/-- Sparsity condition for $I_0 M I_0$: entry `(r, c)` vanishes whenever `k(r) ∉ S₀` or
`k(c) ∉ S₀`. -/
theorem zeroProjMatrix_mul_mul_zeroProjMatrix_apply_eq_zero (D : RealJordanDecomp A)
    (x₀ : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ) {r c : Fin d}
    (h : D.blockOfDim r ∉ zeroBlockSet D x₀ ∨ D.blockOfDim c ∉ zeroBlockSet D x₀) :
    (zeroProjMatrix D x₀ * M * zeroProjMatrix D x₀) r c = 0 := by
  have hnot : ¬ (D.blockOfDim r ∈ zeroBlockSet D x₀ ∧ D.blockOfDim c ∈ zeroBlockSet D x₀) :=
    fun ⟨hr, hc⟩ ↦ h.elim (· hr) (· hc)
  rw [zeroProjMatrix_mul_mul_zeroProjMatrix_apply]; simp only [hnot, ↓reduceIte]

/-- Exact dimension `(zeroDimCount D x₀) ^ 2` of `diagSliceUnidentTangent D x₀`. -/
theorem finrank_diagSliceUnidentTangent (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    Module.finrank ℝ (diagSliceUnidentTangent D x₀) = (zeroDimCount D x₀) ^ 2 := by
  let P : Fin d → Prop := fun r ↦ D.blockOfDim r ∈ zeroBlockSet D x₀
  let W : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
    { carrier := {N | ∀ r c, ¬ (P r ∧ P c) → N r c = 0}
      zero_mem' := fun _ _ _ ↦ rfl
      add_mem' := fun h₁ h₂ r c hrc ↦ by simp [h₁ r c hrc, h₂ r c hrc]
      smul_mem' := fun a _ h r c hrc ↦ by simp [h r c hrc] }
  have hmap : diagSliceUnidentTangent D x₀ = W.map (conjMatrixEquiv D).toLinearMap := by
    ext Δ; rw [mem_diagSliceUnidentTangent_iff, Submodule.mem_map]
    constructor
    · rintro ⟨M, rfl⟩
      refine ⟨zeroProjMatrix D x₀ * M * zeroProjMatrix D x₀, fun r c hrc ↦ ?_, rfl⟩
      rw [zeroProjMatrix_mul_mul_zeroProjMatrix_apply]
      simp only [P] at hrc; simp only [hrc, ↓reduceIte]
    · rintro ⟨N, hN, rfl⟩; refine ⟨N, ?_⟩
      change D.Q * (zeroProjMatrix D x₀ * N * zeroProjMatrix D x₀) * D.Q⁻¹ = D.Q * N * D.Q⁻¹
      congr 1; congr 1; ext r c; rw [zeroProjMatrix_mul_mul_zeroProjMatrix_apply]
      by_cases hrc : P r ∧ P c
      · simp only [P] at hrc; simp only [hrc, and_self, ↓reduceIte]
      · have h0 := hN r c hrc; simp only [P] at hrc; simp only [hrc, ↓reduceIte, h0]
  let e : W ≃ₗ[ℝ] ({r : Fin d // P r} × {c : Fin d // P c} → ℝ) :=
    { toFun := fun N p ↦ N.1 p.1.1 p.2.1
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦
        ⟨Matrix.of fun r c ↦ if h : P r ∧ P c then f (⟨r, h.1⟩, ⟨c, h.2⟩) else 0,
          fun r c hrc ↦ by simp only [of_apply, hrc, ↓reduceDIte]⟩
      left_inv := fun ⟨N, hN⟩ ↦ by
        ext r c; change (if h : P r ∧ P c then N r c else 0) = N r c
        by_cases h : P r ∧ P c
        · simp only [h, and_self, ↓reduceDIte]
        · simp only [h, ↓reduceDIte, hN r c h]
      right_inv := fun f ↦ by
        ext ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
        change (if h : P r ∧ P c then f (⟨r, h.1⟩, ⟨c, h.2⟩) else 0) = f (⟨r, hr⟩, ⟨c, hc⟩)
        have h : P r ∧ P c := ⟨hr, hc⟩; simp only [h, and_self, ↓reduceDIte] }
  rw [hmap, ((conjMatrixEquiv D).submoduleMap W).finrank_eq.symm, e.finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_subtype,
    zeroDimCount_def, sq]

/-- Conjugated form $A + Q (I_0 M I_0) Q^{-1} = Q (J_+ + I_0 (J_0 + M) I_0) Q^{-1}$. -/
theorem add_diagSlice_eq_conj (D : RealJordanDecomp A) (x₀ : Fin d → ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    A + D.Q * (zeroProjMatrix D x₀ * M * zeroProjMatrix D x₀) * D.Q⁻¹ =
      D.Q * (posJordanMatrix D x₀ +
        zeroProjMatrix D x₀ * (zeroJordanMatrix D x₀ + M) * zeroProjMatrix D x₀) * D.Q⁻¹ := by
  have hI0J0I0 : zeroProjMatrix D x₀ * zeroJordanMatrix D x₀ * zeroProjMatrix D x₀ =
      zeroJordanMatrix D x₀ := by
    rw [zeroJordanMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      zeroProjMatrix_mul_self, Matrix.mul_assoc, zeroProjMatrix_mul_self]
  have hA : A = D.Q * (posJordanMatrix D x₀ + zeroJordanMatrix D x₀) * D.Q⁻¹ := by
    rw [add_comm (posJordanMatrix D x₀), zeroJordanMatrix_add_posJordanMatrix,
      ← D.eq_Q_mul_jordanMatrix_mul_Q_inv]
  calc
    A + D.Q * (zeroProjMatrix D x₀ * M * zeroProjMatrix D x₀) * D.Q⁻¹
        = D.Q * (posJordanMatrix D x₀ + zeroJordanMatrix D x₀) * D.Q⁻¹ +
            D.Q * (zeroProjMatrix D x₀ * M * zeroProjMatrix D x₀) * D.Q⁻¹ := congrArg (· + _) hA
    _ = D.Q * (posJordanMatrix D x₀ + zeroJordanMatrix D x₀ +
          zeroProjMatrix D x₀ * M * zeroProjMatrix D x₀) * D.Q⁻¹ := by rw [← add_mul, ← mul_add]
    _ = D.Q * (posJordanMatrix D x₀ +
          zeroProjMatrix D x₀ * (zeroJordanMatrix D x₀ + M) * zeroProjMatrix D x₀) * D.Q⁻¹ := by
        congr 1; congr 1; rw [mul_add, add_mul, hI0J0I0, add_assoc]

/-- Every matrix in the diagonal-block slice lies in `unidentifiableClass A x₀ T`. -/
theorem add_diagSlice_mem_unidentifiableClass (D : RealJordanDecomp A) (x₀ : Fin d → ℝ)
    {T : ℝ} (hT : 0 < T) (M : Matrix (Fin d) (Fin d) ℝ) :
    A + D.Q * (zeroProjMatrix D x₀ * M * zeroProjMatrix D x₀) * D.Q⁻¹ ∈
      unidentifiableClass A x₀ T :=
  add_fullUnident_mem_unidentifiableClass D x₀ hT (zeroProjMatrix D x₀ * M)

/-- The diagonal-block tangent slice is contained in `fullUnidentTangent D x₀`. -/
theorem diagSliceUnidentTangent_le_fullUnidentTangent (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) :
    diagSliceUnidentTangent D x₀ ≤ fullUnidentTangent D x₀ := by
  rintro Δ ⟨M, rfl⟩; exact ⟨zeroProjMatrix D x₀ * M, rfl⟩

/-- Whenever $0 < d_0 < d$, the diagonal-block slice is strictly smaller than the full
unidentifiable tangent space. -/
theorem diagSliceUnidentTangent_lt_fullUnidentTangent (D : RealJordanDecomp A) (x₀ : Fin d → ℝ)
    (h0 : 0 < zeroDimCount D x₀) (hd : zeroDimCount D x₀ < d) :
    diagSliceUnidentTangent D x₀ < fullUnidentTangent D x₀ := by
  refine lt_of_le_of_ne (diagSliceUnidentTangent_le_fullUnidentTangent D x₀) fun heq ↦ ?_
  have hfin : Module.finrank ℝ (diagSliceUnidentTangent D x₀) =
      Module.finrank ℝ (fullUnidentTangent D x₀) :=
    congrArg (fun S : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦ Module.finrank ℝ S) heq
  rw [finrank_diagSliceUnidentTangent, finrank_fullUnidentTangent] at hfin; nlinarith

/-- Whenever `0 < T` and $0 < d_0 < d$, there exists $B \in [A]_{\mathbf{x}_0}$ not of the form
$A + Q (I_0 M I_0) Q^{-1}$. -/
theorem exists_mem_unidentifiableClass_not_diagSlice (D : RealJordanDecomp A) (x₀ : Fin d → ℝ)
    {T : ℝ} (hT : 0 < T) (h0 : 0 < zeroDimCount D x₀) (hd : zeroDimCount D x₀ < d) :
    ∃ B ∈ unidentifiableClass A x₀ T,
      ∀ M : Matrix (Fin d) (Fin d) ℝ,
        B ≠ A + D.Q * (zeroProjMatrix D x₀ * M * zeroProjMatrix D x₀) * D.Q⁻¹ := by
  obtain ⟨Δ, hΔ_full, hΔ_not⟩ :=
    IsConcreteLE.exists_of_lt (diagSliceUnidentTangent_lt_fullUnidentTangent D x₀ h0 hd)
  obtain ⟨E, rfl⟩ := mem_fullUnidentTangent_iff.mp hΔ_full
  refine ⟨A + D.Q * (E * zeroProjMatrix D x₀) * D.Q⁻¹,
    add_fullUnident_mem_unidentifiableClass D x₀ hT E,
    fun M hEq ↦ hΔ_not ⟨M, (add_left_cancel hEq).symm⟩⟩

end StructureTheorem

/-! ### 3. Three-Dimensional Mixed Real/Complex Example -/

section Example1

/-- The `3 × 3` system matrix $A$ with real eigenvalue $-1$ and complex pair
$\frac{1}{2} \pm \frac{\sqrt{7}}{2} i$. -/
def example1A : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => -1
    | 1, 0 => 2 | 1, 1 => 0 | 1, 2 => 0
    | 2, 0 => 3 | 2, 1 => 1 | 2, 2 => 0
theorem example1A_def :
    example1A = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => -1
      | 1, 0 => 2 | 1, 1 => 0 | 1, 2 => 0
      | 2, 0 => 3 | 2, 1 => 1 | 2, 2 => 0 := by rfl

/-- Exact complex-unit-normalized basis matrix $Q$ for `example1A`. -/
def example1Q : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / Real.sqrt 6
    | 0, 1 => 0
    | 0, 2 => 1 / Real.sqrt 10
    | 1, 0 => -2 / Real.sqrt 6
    | 1, 1 => Real.sqrt 7 / (2 * Real.sqrt 10)
    | 1, 2 => 1 / (2 * Real.sqrt 10)
    | 2, 0 => -1 / Real.sqrt 6
    | 2, 1 => Real.sqrt 7 / Real.sqrt 10
    | 2, 2 => 0

/-- Exact inverse $Q^{-1}$ of `example1Q`. -/
def example1QInv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.sqrt 6 / 4
    | 0, 1 => -Real.sqrt 6 / 2
    | 0, 2 => Real.sqrt 6 / 4
    | 1, 0 => Real.sqrt 10 / (4 * Real.sqrt 7)
    | 1, 1 => -Real.sqrt 10 / (2 * Real.sqrt 7)
    | 1, 2 => 5 * Real.sqrt 10 / (4 * Real.sqrt 7)
    | 2, 0 => 3 * Real.sqrt 10 / 4
    | 2, 1 => Real.sqrt 10 / 2
    | 2, 2 => -Real.sqrt 10 / 4

private lemma example1Q_mul_QInv : example1Q * example1QInv = 1 := by
  have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs7 : Real.sqrt 7 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs10 : Real.sqrt 10 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [example1Q, example1QInv, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hs6, hs7, hs10] <;> ring

private lemma example1QInv_mul_Q : example1QInv * example1Q = 1 := by
  have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs7 : Real.sqrt 7 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs10 : Real.sqrt 10 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [example1Q, example1QInv, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hs6, hs7, hs10] <;> ring

private lemma isUnit_example1Q : IsUnit example1Q :=
  (isUnit_iff_isUnit_det example1Q).mpr <|
    IsUnit.of_mul_eq_one example1QInv.det (by rw [← det_mul, example1Q_mul_QInv, det_one])

/-- Explicit formula for `example1Q⁻¹`. -/
theorem example1Q_inv_eq : example1Q⁻¹ = example1QInv :=
  Matrix.inv_eq_right_inv example1Q_mul_QInv

private lemma example1_jordan_eq :
    RealJordanDecomp.mkJordanMatrix 1 1 rfl (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 / 2 : ℝ))
      (fun _ ↦ -(Real.sqrt 7 / 2)) =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => -1 | 0, 1 => 0 | 0, 2 => 0
        | 1, 0 => 0 | 1, 1 => 1 / 2 | 1, 2 => Real.sqrt 7 / 2
        | 2, 0 => 0 | 2, 1 => -(Real.sqrt 7 / 2) | 2, 2 => 1 / 2 := by
  let D0 : RealJordanDecomp (RealJordanDecomp.mkJordanMatrix 1 1 rfl
      (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ -(Real.sqrt 7 / 2))) :=
    { kReal := 1, kComplex := 1, dim_eq := rfl, realEig := fun _ ↦ -1,
      complexRe := fun _ ↦ 1 / 2, complexIm := fun _ ↦ -(Real.sqrt 7 / 2),
      Q := 1, isUnit_Q := isUnit_one, eq_conj := by simp }
  rw [← D0.jordanMatrix_def]
  have h0 : D0.realCol 0 = (0 : Fin 3) := Fin.ext (by simp [D0])
  have h1 : D0.complexColFst 0 = (1 : Fin 3) := Fin.ext (by simp [D0])
  have h2 : D0.complexColSnd 0 = (2 : Fin 3) := Fin.ext (by simp [D0])
  ext i j; fin_cases i <;> fin_cases j <;> dsimp only
  · simpa [h0, D0] using D0.jordanMatrix_realCol_realCol 0 0
  · exact D0.jordanMatrix_apply_of_blockOfDim_ne (by
      rw [show (⟨0, by omega⟩ : Fin 3) = D0.realCol 0 from h0.symm,
        show (⟨1, by omega⟩ : Fin 3) = D0.complexColFst 0 from h1.symm,
        D0.blockOfDim_realCol, D0.blockOfDim_complexColFst]; simp)
  · exact D0.jordanMatrix_apply_of_blockOfDim_ne (by
      rw [show (⟨0, by omega⟩ : Fin 3) = D0.realCol 0 from h0.symm,
        show (⟨2, by omega⟩ : Fin 3) = D0.complexColSnd 0 from h2.symm,
        D0.blockOfDim_realCol, D0.blockOfDim_complexColSnd]; simp)
  · exact D0.jordanMatrix_apply_of_blockOfDim_ne (by
      rw [show (⟨1, by omega⟩ : Fin 3) = D0.complexColFst 0 from h1.symm,
        show (⟨0, by omega⟩ : Fin 3) = D0.realCol 0 from h0.symm,
        D0.blockOfDim_realCol, D0.blockOfDim_complexColFst]
      exact (D0.realBlock_ne_complexBlock 0 0).symm)
  · simpa [h1, D0] using D0.jordanMatrix_complexColFst_complexColFst 0 0
  · simpa [h1, h2, D0] using D0.jordanMatrix_complexColFst_complexColSnd 0 0
  · exact D0.jordanMatrix_apply_of_blockOfDim_ne (by
      rw [show (⟨2, by omega⟩ : Fin 3) = D0.complexColSnd 0 from h2.symm,
        show (⟨0, by omega⟩ : Fin 3) = D0.realCol 0 from h0.symm,
        D0.blockOfDim_realCol, D0.blockOfDim_complexColSnd]
      exact (D0.realBlock_ne_complexBlock 0 0).symm)
  · simpa [h1, h2, D0] using D0.jordanMatrix_complexColSnd_complexColFst 0 0
  · simpa [h2, D0] using D0.jordanMatrix_complexColSnd_complexColSnd 0 0

private lemma example1A_mul_Q :
    example1A * example1Q =
      example1Q * RealJordanDecomp.mkJordanMatrix 1 1 rfl (fun _ ↦ (-1 : ℝ))
        (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ -(Real.sqrt 7 / 2)) := by
  rw [example1_jordan_eq]
  have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs7sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hs10 : Real.sqrt 10 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [example1A, example1Q, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hs6, hs10] <;> nlinarith [hs7sq]

/-- Exact real Jordan canonical decomposition of `example1A`. -/
def example1Decomp : RealJordanDecomp example1A where
  kReal := 1
  kComplex := 1
  dim_eq := rfl
  realEig := fun _ ↦ -1
  complexRe := fun _ ↦ 1 / 2
  complexIm := fun _ ↦ -(Real.sqrt 7 / 2)
  Q := example1Q
  isUnit_Q := isUnit_example1Q
  eq_conj := by
    rw [← example1A_mul_Q, Matrix.mul_assoc, example1Q_inv_eq, example1Q_mul_QInv, Matrix.mul_one]
@[simp] theorem example1Decomp_Q : example1Decomp.Q = example1Q := by rfl

private lemma example1_realCol_eq (i : Fin example1Decomp.kReal) :
    example1Decomp.realCol i = (0 : Fin 3) :=
  Fin.ext (by
    have hi := i.2; rw [RealJordanDecomp.val_realCol]; dsimp [example1Decomp] at hi; omega)
private lemma example1_complexColFst_eq (j : Fin example1Decomp.kComplex) :
    example1Decomp.complexColFst j = (1 : Fin 3) :=
  Fin.ext (by
    have hj := j.2; rw [RealJordanDecomp.val_complexColFst]; dsimp [example1Decomp] at hj ⊢; omega)
private lemma example1_complexColSnd_eq (j : Fin example1Decomp.kComplex) :
    example1Decomp.complexColSnd j = (2 : Fin 3) :=
  Fin.ext (by
    have hj := j.2; rw [RealJordanDecomp.val_complexColSnd]; dsimp [example1Decomp] at hj ⊢; omega)

/-- `example1Decomp` has three distinct complex eigenvalues. -/
theorem example1Decomp_hasDistinctEigenvalues : example1Decomp.HasDistinctEigenvalues := by
  rw [RealJordanDecomp.hasDistinctEigenvalues_iff]
  refine ⟨fun i₁ i₂ _ ↦ Fin.ext (by
      have h1 := i₁.2; have h2 := i₂.2; dsimp [example1Decomp] at h1 h2; omega),
    fun _ ↦ by change -(Real.sqrt 7 / 2) ≠ 0; exact neg_ne_zero.mpr (by positivity),
    fun j₁ j₂ hj ↦ absurd (Fin.ext (by
      have h1 := j₁.2; have h2 := j₂.2; dsimp [example1Decomp] at h1 h2; omega)) hj⟩

/-- `example1Decomp` is complex-unit normalized. -/
theorem example1Decomp_isComplexUnitNormalized : example1Decomp.IsComplexUnitNormalized := by
  rw [RealJordanDecomp.isComplexUnitNormalized_iff]
  have hs6sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs7sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hs10sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [example1Decomp_Q, example1_realCol_eq i, Fin.sum_univ_three]
    simp only [example1Q, of_apply, div_pow]; rw [hs6sq]; norm_num
  · rw [example1Decomp_Q, example1_complexColFst_eq j, example1_complexColSnd_eq j,
      Fin.sum_univ_three]
    simp only [example1Q, of_apply, div_pow, mul_pow]; rw [hs7sq, hs10sq]; norm_num

/-- First initial condition $\mathbf{x}_0^{(a)} = Q (2, -1, 0)^{\top}$ in the 3D example. -/
def example1X0a : Fin 3 → ℝ := example1Q *ᵥ ![2, -1, 0]
/-- Second initial condition $\mathbf{x}_0^{(b)} = Q (0, -2, 3)^{\top}$ in the 3D example. -/
def example1X0b : Fin 3 → ℝ := example1Q *ᵥ ![0, -2, 3]

private lemma example1_tildeInit_a : example1Decomp.tildeInit example1X0a = ![2, -1, 0] := by
  rw [RealJordanDecomp.tildeInit_def, example1Decomp_Q, example1X0a, mulVec_mulVec,
    example1Q_inv_eq, example1QInv_mul_Q, one_mulVec]
private lemma example1_tildeInit_b : example1Decomp.tildeInit example1X0b = ![0, -2, 3] := by
  rw [RealJordanDecomp.tildeInit_def, example1Decomp_Q, example1X0b, mulVec_mulVec,
    example1Q_inv_eq, example1QInv_mul_Q, one_mulVec]

/-- `example1A` is identifiable at `example1X0a` over any positive horizon `T > 0`. -/
theorem isIdentifiableAt_example1X0a {T : ℝ} (hT : 0 < T) :
    IsIdentifiableAt example1A example1X0a T := by
  rw [isIdentifiableAt_iff_zeroBlockSet_eq_empty example1Decomp
    example1Decomp_hasDistinctEigenvalues example1X0a hT, Finset.eq_empty_iff_forall_notMem]
  intro k hk; rw [mem_zeroBlockSet_iff] at hk
  obtain ⟨u, rfl⟩ := example1Decomp.blockEquiv.surjective k
  rcases u with i | j
  · rw [example1Decomp.blockEquiv_inl, RealJordanDecomp.blockWeightNorm_realBlock,
      example1_tildeInit_a, example1_realCol_eq i] at hk
    norm_num at hk
  · rw [example1Decomp.blockEquiv_inr, RealJordanDecomp.blockWeightNorm_complexBlock,
      example1_tildeInit_a, example1_complexColFst_eq j, example1_complexColSnd_eq j] at hk
    norm_num at hk

/-- Exact zero-block set for `example1X0b`: only the real block `blockOfDim 0` vanishes. -/
theorem zeroBlockSet_example1X0b :
    zeroBlockSet example1Decomp example1X0b = {example1Decomp.blockOfDim 0} := by
  let i0 : Fin example1Decomp.kReal := ⟨0, by dsimp [example1Decomp]; omega⟩
  have hcol0 : example1Decomp.realCol i0 = (0 : Fin 3) := example1_realCol_eq i0
  have hb0 : example1Decomp.blockOfDim 0 = example1Decomp.realBlock i0 := by
    rw [← hcol0, example1Decomp.blockOfDim_realCol]
  ext k; rw [mem_zeroBlockSet_iff, Finset.mem_singleton, hb0]
  obtain ⟨u, rfl⟩ := example1Decomp.blockEquiv.surjective k
  rcases u with i | j
  · have hi0 : i = i0 := Fin.ext (by
      have hi := i.2; change i.1 = 0; dsimp [example1Decomp] at hi; omega)
    subst hi0
    rw [example1Decomp.blockEquiv_inl, RealJordanDecomp.blockWeightNorm_realBlock,
      example1_tildeInit_b, hcol0]
    simp
  · rw [example1Decomp.blockEquiv_inr, RealJordanDecomp.blockWeightNorm_complexBlock,
      example1_tildeInit_b, example1_complexColFst_eq j, example1_complexColSnd_eq j]
    have hne := (example1Decomp.realBlock_ne_complexBlock i0 j).symm
    simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero, hne, iff_false]
    exact (Real.sqrt_pos.mpr (by norm_num)).ne'

/-- `example1A` is not identifiable at `example1X0b` over any positive horizon `T > 0`. -/
theorem not_isIdentifiableAt_example1X0b {T : ℝ} (hT : 0 < T) :
    ¬ IsIdentifiableAt example1A example1X0b T := by
  rw [isIdentifiableAt_iff_zeroBlockSet_eq_empty example1Decomp
    example1Decomp_hasDistinctEigenvalues example1X0b hT, zeroBlockSet_example1X0b]
  exact Finset.singleton_ne_empty _

/-- Explicit diagonal projector $I_0 = \mathrm{diag}(1, 0, 0)$ for `example1X0b`. -/
theorem zeroProjMatrix_example1X0b :
    zeroProjMatrix example1Decomp example1X0b = Matrix.diagonal ![1, 0, 0] := by
  let i0 : Fin example1Decomp.kReal := ⟨0, by dsimp [example1Decomp]; omega⟩
  let j0 : Fin example1Decomp.kComplex := ⟨0, by dsimp [example1Decomp]; omega⟩
  have hb0 : example1Decomp.blockOfDim 0 = example1Decomp.realBlock i0 := by
    rw [← example1_realCol_eq i0, example1Decomp.blockOfDim_realCol]
  have hb1 : example1Decomp.blockOfDim 1 = example1Decomp.complexBlock j0 := by
    rw [← example1_complexColFst_eq j0, example1Decomp.blockOfDim_complexColFst]
  have hb2 : example1Decomp.blockOfDim 2 = example1Decomp.complexBlock j0 := by
    rw [← example1_complexColSnd_eq j0, example1Decomp.blockOfDim_complexColSnd]
  have hne := (example1Decomp.realBlock_ne_complexBlock i0 j0).symm
  ext r c
  simp only [zeroProjMatrix_apply, diagonal_apply, zeroBlockSet_example1X0b, Finset.mem_singleton]
  fin_cases r <;> fin_cases c <;> simp [hb0, hb1, hb2, hne]

/-- Exact zero-block dimension $d_0 = 1$ for `example1X0b`. -/
theorem zeroDimCount_example1X0b : zeroDimCount example1Decomp example1X0b = 1 := by
  rw [zeroDimCount_def, zeroBlockSet_example1X0b]
  let i0 : Fin example1Decomp.kReal := ⟨0, by dsimp [example1Decomp]; omega⟩
  have hcol0 : example1Decomp.realCol i0 = (0 : Fin 3) := example1_realCol_eq i0
  have hfilt : (Finset.univ.filter fun r : Fin 3 ↦
      example1Decomp.blockOfDim r ∈ ({example1Decomp.blockOfDim 0} : Finset _)) = {0} := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [← hcol0, example1Decomp.blockOfDim_realCol, example1Decomp.blockOfDim_eq_realBlock_iff,
      hcol0]
  rw [hfilt, Finset.card_singleton]

/-- One-parameter family $\frac{1}{4} M_1 + \frac{b}{4} M_2$ parametrizing the diagonal-block
slice of `[example1A]_{example1X0b}`. -/
def example1Slice (b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 4 : ℝ) • Matrix.of (fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => (1 : ℝ) | 0, 1 => 2 | 0, 2 => -3
    | 1, 0 => 6       | 1, 1 => 4 | 1, 2 => -2
    | 2, 0 => 11      | 2, 1 => 6 | 2, 2 => -1) +
  (b / 4 : ℝ) • Matrix.of (fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => (1 : ℝ) | 0, 1 => -2 | 0, 2 => 1
    | 1, 0 => -2      | 1, 1 => 4  | 1, 2 => -2
    | 2, 0 => -1      | 2, 1 => 2  | 2, 2 => -1)
theorem example1Slice_def (b : ℝ) :
    example1Slice b =
      (1 / 4 : ℝ) • Matrix.of (fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => (1 : ℝ) | 0, 1 => 2 | 0, 2 => -3
        | 1, 0 => 6       | 1, 1 => 4 | 1, 2 => -2
        | 2, 0 => 11      | 2, 1 => 6 | 2, 2 => -1) +
      (b / 4 : ℝ) • Matrix.of (fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => (1 : ℝ) | 0, 1 => -2 | 0, 2 => 1
        | 1, 0 => -2      | 1, 1 => 4  | 1, 2 => -2
        | 2, 0 => -1      | 2, 1 => 2  | 2, 2 => -1) := by rfl

private lemma example1_Q0_mul_QInv :
    example1Q * zeroProjMatrix example1Decomp example1X0b * example1Q⁻¹ =
      (1 / 4 : ℝ) • Matrix.of (fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => (1 : ℝ) | 0, 1 => -2 | 0, 2 => 1
        | 1, 0 => -2      | 1, 1 => 4  | 1, 2 => -2
        | 2, 0 => -1      | 2, 1 => 2  | 2, 2 => -1) := by
  rw [zeroProjMatrix_example1X0b, example1Q_inv_eq]
  have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [example1Q, example1QInv, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hs6] <;> ring

private lemma example1_zeroJordanMatrix :
    zeroJordanMatrix example1Decomp example1X0b =
      (-1 : ℝ) • zeroProjMatrix example1Decomp example1X0b := by
  rw [zeroJordanMatrix_eq_mul, zeroProjMatrix_example1X0b, RealJordanDecomp.jordanMatrix_def]
  dsimp only [example1Decomp]; rw [example1_jordan_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Exact identity relating `example1Slice b` to $Q (J_+ + b I_0) Q^{-1}$. -/
theorem example1Slice_eq_conj (b : ℝ) :
    example1Slice b =
      example1Q * (posJordanMatrix example1Decomp example1X0b +
        b • zeroProjMatrix example1Decomp example1X0b) * example1Q⁻¹ := by
  have hJp : posJordanMatrix example1Decomp example1X0b =
      example1Decomp.jordanMatrix + zeroProjMatrix example1Decomp example1X0b := by
    rw [← zeroJordanMatrix_add_posJordanMatrix example1Decomp example1X0b,
      example1_zeroJordanMatrix, neg_one_smul]; abel
  have hstep :
      example1Q * (posJordanMatrix example1Decomp example1X0b +
          b • zeroProjMatrix example1Decomp example1X0b) * example1Q⁻¹ =
        example1A + (b + 1) •
          (example1Q * zeroProjMatrix example1Decomp example1X0b * example1Q⁻¹) := by
    have h1b : zeroProjMatrix example1Decomp example1X0b +
        b • zeroProjMatrix example1Decomp example1X0b =
        (b + 1) • zeroProjMatrix example1Decomp example1X0b := by
      rw [add_smul, one_smul, add_comm]
    rw [hJp, add_assoc, h1b]
    have hA : example1Q * example1Decomp.jordanMatrix * example1Q⁻¹ = example1A :=
      example1Decomp.eq_Q_mul_jordanMatrix_mul_Q_inv.symm
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, hA]
  rw [hstep, example1_Q0_mul_QInv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [example1Slice, example1A] <;> ring

/-- Exact identity expressing `example1Slice b` as an element of the `I₀ M I₀` slice. -/
theorem example1Slice_eq_add_diagSlice (b : ℝ) :
    example1Slice b =
      example1A + example1Decomp.Q * (zeroProjMatrix example1Decomp example1X0b *
        ((b + 1) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
        zeroProjMatrix example1Decomp example1X0b) * example1Decomp.Q⁻¹ := by
  rw [add_diagSlice_eq_conj, example1Slice_eq_conj]
  congr 1; congr 1
  rw [example1_zeroJordanMatrix, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, zeroProjMatrix_mul_self,
    zeroProjMatrix_mul_self, ← add_smul]
  simp

/-- The range of `example1Slice` equals the full diagonal-block slice of `example1A` at
`example1X0b`. -/
theorem range_example1Slice_eq_diagSlice :
    Set.range example1Slice =
      {B | ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
        B = example1A + example1Decomp.Q * (zeroProjMatrix example1Decomp example1X0b * M *
          zeroProjMatrix example1Decomp example1X0b) * example1Decomp.Q⁻¹} := by
  ext B; simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, rfl⟩; exact ⟨(b + 1) • 1, example1Slice_eq_add_diagSlice b⟩
  · rintro ⟨M, rfl⟩; refine ⟨M 0 0 - 1, ?_⟩
    rw [example1Slice_eq_add_diagSlice, sub_add_cancel]
    congr 1; congr 1; congr 1; ext r c
    rw [zeroProjMatrix_example1X0b]
    fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Every matrix `example1Slice b` belongs to `unidentifiableClass example1A example1X0b T`. -/
theorem example1Slice_mem_unidentifiableClass (b : ℝ) {T : ℝ} (hT : 0 < T) :
    example1Slice b ∈ unidentifiableClass example1A example1X0b T := by
  rw [example1Slice_eq_add_diagSlice]
  exact add_diagSlice_mem_unidentifiableClass example1Decomp example1X0b hT _

/-- Setting $b = -1$ in `example1Slice` recovers `example1A`. -/
theorem example1Slice_neg_one : example1Slice (-1) = example1A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [example1Slice, example1A] <;> norm_num

/-- Equivalent system matrix $\tilde{A} = \mathrm{example1Slice}(3)$ with different sparsity pattern
from `example1A`. -/
def example1Atilde : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 4  | 1, 2 => -2
    | 2, 0 => 2 | 2, 1 => 3  | 2, 2 => -1
theorem example1Atilde_def :
    example1Atilde = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => 0
      | 1, 0 => 0 | 1, 1 => 4  | 1, 2 => -2
      | 2, 0 => 2 | 2, 1 => 3  | 2, 2 => -1 := by rfl

/-- Setting $b = 3$ in `example1Slice` produces `example1Atilde`. -/
theorem example1Slice_three : example1Slice 3 = example1Atilde := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [example1Slice, example1Atilde] <;> norm_num

/-- `example1Atilde` differs from `example1A`. -/
theorem example1Atilde_ne_example1A : example1Atilde ≠ example1A := by
  intro h; have := congrFun (congrFun h 0) 0; simp [example1Atilde, example1A] at this

/-- From `example1X0b`, `example1Atilde` and `example1A` generate identical trajectories on
$\mathbb{R}$. -/
theorem odeTrajectory_example1Atilde_example1X0b (t : ℝ) :
    odeTrajectory example1Atilde example1X0b t = odeTrajectory example1A example1X0b t := by
  have hmem : example1Atilde ∈ unidentifiableClass example1A example1X0b 1 := by
    rw [← example1Slice_three]; exact example1Slice_mem_unidentifiableClass 3 zero_lt_one
  exact ((mem_unidentifiableClass_iff_forall_real zero_lt_one).mp hmem t).symm

/-- From `example1X0a`, `example1Atilde` and `example1A` disagree at some $t \in (0, T)$ for every
$T > 0$. -/
theorem exists_odeTrajectory_example1Atilde_example1X0a_ne {T : ℝ} (hT : 0 < T) :
    ∃ t ∈ Set.Ioo 0 T,
      odeTrajectory example1Atilde example1X0a t ≠ odeTrajectory example1A example1X0a t := by
  obtain ⟨t, ht, hne⟩ := isIdentifiableAt_example1X0a hT example1Atilde example1Atilde_ne_example1A
  exact ⟨t, ht, hne.symm⟩

/-- Concrete counterexample on the 3D example showing that `[example1A]_{example1X0b}` strictly
contains the diagonal-block family $A + Q (I_0 M I_0) Q^{-1}$. -/
theorem example1_counterexample_thm_structure {T : ℝ} (hT : 0 < T) :
    ∃ B ∈ unidentifiableClass example1A example1X0b T,
      ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
        B ≠ example1A + example1Decomp.Q * (zeroProjMatrix example1Decomp example1X0b * M *
          zeroProjMatrix example1Decomp example1X0b) * example1Decomp.Q⁻¹ := by
  let E : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨example1A + example1Decomp.Q * (E * zeroProjMatrix example1Decomp example1X0b) *
      example1Decomp.Q⁻¹,
    add_fullUnident_mem_unidentifiableClass example1Decomp example1X0b hT E, fun M hEq ↦ ?_⟩
  have hinner : E * zeroProjMatrix example1Decomp example1X0b =
      zeroProjMatrix example1Decomp example1X0b * M *
        zeroProjMatrix example1Decomp example1X0b := by
    have h1 := congrArg (fun X ↦ example1Decomp.Q⁻¹ * X * example1Decomp.Q) (add_left_cancel hEq)
    simp only [Matrix.mul_assoc, RealJordanDecomp.Q_inv_mul, Matrix.mul_one] at h1
    simpa only [← Matrix.mul_assoc, RealJordanDecomp.Q_inv_mul, Matrix.one_mul] using h1
  have h10 := congrFun (congrFun hinner 1) 0
  rw [zeroProjMatrix_example1X0b] at h10
  simp [E, Matrix.mul_apply, Fin.sum_univ_three] at h10

end Example1

/-! ### 4. Two-Dimensional Practically Hard Symmetric Example -/

section Example2

/-- Rotation matrix $\mathrm{Rot}_{\pi/6}$ for the 2D symmetric example. -/
def example2Q : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.sqrt 3 / 2 | 0, 1 => -(1 / 2)
    | 1, 0 => 1 / 2           | 1, 1 => Real.sqrt 3 / 2

/-- Eigenvalue matrix $\Lambda = \mathrm{diag}(-1/2, -6)$ for the 2D symmetric example. -/
def example2Lambda : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-(1 / 2 : ℝ), -6]

/-- The `2 × 2` symmetric system matrix $A = Q \Lambda Q^{\top}$ with eigenvalues $-1/2$ and
$-6$. -/
def example2A : Matrix (Fin 2) (Fin 2) ℝ := example2Q * example2Lambda * example2Qᵀ

/-- `example2Q` is an orthogonal `2 × 2` matrix. -/
theorem example2Q_mem_orthogonalGroup : example2Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [mem_orthogonalGroup_iff]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [example2Q, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;> nlinarith [hs3]

/-- `example2A` is symmetric. -/
theorem example2A_isSymm : example2A.IsSymm := by
  rw [Matrix.IsSymm, example2A, transpose_mul, transpose_mul, transpose_transpose,
    example2Lambda, diagonal_transpose, Matrix.mul_assoc]

private lemma example2Q_isUnit : IsUnit example2Q := by
  have hQt : example2Q * example2Qᵀ = 1 :=
    (mem_orthogonalGroup_iff _ _).mp example2Q_mem_orthogonalGroup
  rw [isUnit_iff_isUnit_det]
  exact IsUnit.of_mul_eq_one example2Qᵀ.det (by rw [← det_mul, hQt, det_one])

private lemma example2Q_inv_eq_transpose : example2Q⁻¹ = example2Qᵀ :=
  Matrix.inv_eq_right_inv ((mem_orthogonalGroup_iff _ _).mp example2Q_mem_orthogonalGroup)

private lemma example2_jordan_eq :
    RealJordanDecomp.mkJordanMatrix 2 0 rfl ![-(1 / 2 : ℝ), -6] Fin.elim0 Fin.elim0 =
      example2Lambda := by
  let D0 : RealJordanDecomp (RealJordanDecomp.mkJordanMatrix 2 0 rfl
      ![-(1 / 2 : ℝ), -6] Fin.elim0 Fin.elim0) :=
    { kReal := 2, kComplex := 0, dim_eq := rfl, realEig := ![-(1 / 2 : ℝ), -6],
      complexRe := Fin.elim0, complexIm := Fin.elim0, Q := 1, isUnit_Q := isUnit_one,
      eq_conj := by simp }
  rw [← D0.jordanMatrix_def]
  ext i j
  have hi : D0.realCol i = i := Fin.ext (by simp [D0])
  have hj : D0.realCol j = j := Fin.ext (by simp [D0])
  rw [← hi, ← hj, D0.jordanMatrix_realCol_realCol i j, example2Lambda, diagonal_apply]
  simp [D0, hi, hj]

/-- Exact orthogonal real Jordan decomposition of `example2A`. -/
def example2Decomp : RealJordanDecomp example2A where
  kReal := 2
  kComplex := 0
  dim_eq := rfl
  realEig := ![-(1 / 2 : ℝ), -6]
  complexRe := Fin.elim0
  complexIm := Fin.elim0
  Q := example2Q
  isUnit_Q := example2Q_isUnit
  eq_conj := by rw [example2A, example2Q_inv_eq_transpose, example2_jordan_eq]

/-- `example2Decomp` has two distinct real eigenvalues. -/
theorem example2Decomp_hasDistinctEigenvalues : example2Decomp.HasDistinctEigenvalues := by
  rw [RealJordanDecomp.hasDistinctEigenvalues_iff]
  refine ⟨fun i₁ i₂ h ↦ ?_, fun j ↦ Fin.elim0 j, fun j₁ _ _ ↦ Fin.elim0 j₁⟩
  fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | (simp [example2Decomp] at h; norm_num at h)

/-- `example2Decomp` is complex-unit normalized. -/
theorem example2Decomp_isComplexUnitNormalized : example2Decomp.IsComplexUnitNormalized :=
  RealJordanDecomp.isComplexUnitNormalized_of_mem_orthogonalGroup rfl example2Q_mem_orthogonalGroup

/-- Well-conditioned initial state $\mathbf{x}_0^{(A)} = (1, 1)^{\top}$. -/
def example2X0A : Fin 2 → ℝ := ![1, 1]
/-- Nearly invariant-subspace-aligned initial state $\mathbf{x}_0^{(B)} = (43/25, 1)^{\top}$. -/
def example2X0B : Fin 2 → ℝ := ![43 / 25, 1]

private lemma sqrt_three_bounds : (1.732 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.7321 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

private lemma inf'_fin2 (f : Fin 2 → ℝ) :
    Finset.univ.inf' ⟨(0 : Fin 2), Finset.mem_univ _⟩ f = min (f 0) (f 1) := by
  refine le_antisymm
    (le_min (Finset.inf'_le f (Finset.mem_univ 0)) (Finset.inf'_le f (Finset.mem_univ 1)))
    (Finset.le_inf' _ _ fun i _ ↦ ?_)
  fin_cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- Exact ICIS value for `example2X0A`: $(\sqrt{3} - 1) / 2$. -/
theorem example2Decomp_icis_X0A :
    example2Decomp.icis example2X0A = (Real.sqrt 3 - 1) / 2 := by
  rw [example2Decomp.icis_eq_of_orthogonal_real rfl example2Q_mem_orthogonalGroup example2X0A,
    inf'_fin2]
  have h0 : (example2Decomp.Qᵀ *ᵥ example2X0A) 0 = (Real.sqrt 3 + 1) / 2 := by
    simp [example2Decomp, example2Q, example2X0A, mulVec, dotProduct, Fin.sum_univ_two]; ring
  have h1 : (example2Decomp.Qᵀ *ᵥ example2X0A) 1 = (Real.sqrt 3 - 1) / 2 := by
    simp [example2Decomp, example2Q, example2X0A, mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hb := sqrt_three_bounds
  rw [h0, h1, abs_of_pos (by linarith), abs_of_pos (by linarith)]
  exact min_eq_right (by linarith)

/-- Exact ICIS value for `example2X0B`: $(25\sqrt{3} - 43) / 50$. -/
theorem example2Decomp_icis_X0B :
    example2Decomp.icis example2X0B = (25 * Real.sqrt 3 - 43) / 50 := by
  rw [example2Decomp.icis_eq_of_orthogonal_real rfl example2Q_mem_orthogonalGroup example2X0B,
    inf'_fin2]
  have h0 : (example2Decomp.Qᵀ *ᵥ example2X0B) 0 = (43 * Real.sqrt 3 + 25) / 50 := by
    simp [example2Decomp, example2Q, example2X0B, mulVec, dotProduct, Fin.sum_univ_two]; ring
  have h1 : (example2Decomp.Qᵀ *ᵥ example2X0B) 1 = (25 * Real.sqrt 3 - 43) / 50 := by
    simp [example2Decomp, example2Q, example2X0B, mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hb := sqrt_three_bounds
  rw [h0, h1, abs_of_pos (by linarith), abs_of_pos (by linarith)]
  exact min_eq_right (by linarith)

/-- Tight numerical bounds $0.365 < \mathrm{ICIS}(\mathbf{x}_0^{(A)}) < 0.367$. -/
theorem example2Decomp_icis_X0A_bounds :
    (0.365 : ℝ) < example2Decomp.icis example2X0A ∧ example2Decomp.icis example2X0A < 0.367 := by
  rw [example2Decomp_icis_X0A]; have hb := sqrt_three_bounds; constructor <;> linarith

/-- Tight numerical bounds $0.0059 < \mathrm{ICIS}(\mathbf{x}_0^{(B)}) < 0.0061$. -/
theorem example2Decomp_icis_X0B_bounds :
    (0.0059 : ℝ) < example2Decomp.icis example2X0B ∧ example2Decomp.icis example2X0B < 0.0061 := by
  rw [example2Decomp_icis_X0B]; have hb := sqrt_three_bounds; constructor <;> linarith

/-- The ICIS at `example2X0B` is more than fifty times smaller than at `example2X0A`. -/
theorem example2Decomp_icis_ratio :
    example2Decomp.icis example2X0B < example2Decomp.icis example2X0A / 50 := by
  have hA := example2Decomp_icis_X0A_bounds; have hB := example2Decomp_icis_X0B_bounds; linarith

/-- `example2A` is mathematically identifiable at `example2X0A` over any horizon `T > 0`. -/
theorem isIdentifiableAt_example2X0A {T : ℝ} (hT : 0 < T) :
    IsIdentifiableAt example2A example2X0A T := by
  rw [isIdentifiableAt_iff_zeroBlockSet_eq_empty example2Decomp
    example2Decomp_hasDistinctEigenvalues example2X0A hT, Finset.eq_empty_iff_forall_notMem]
  intro k hk
  have hicis : example2Decomp.icis example2X0A = 0 :=
    (example2Decomp.exists_blockWeightNorm_eq_zero_iff_icis_eq_zero example2X0A).mp
      ⟨k, mem_zeroBlockSet_iff.mp hk⟩
  linarith [example2Decomp_icis_X0A_bounds.1]

/-- `example2A` is mathematically identifiable at `example2X0B` over any horizon `T > 0`. -/
theorem isIdentifiableAt_example2X0B {T : ℝ} (hT : 0 < T) :
    IsIdentifiableAt example2A example2X0B T := by
  rw [isIdentifiableAt_iff_zeroBlockSet_eq_empty example2Decomp
    example2Decomp_hasDistinctEigenvalues example2X0B hT, Finset.eq_empty_iff_forall_notMem]
  intro k hk
  have hicis : example2Decomp.icis example2X0B = 0 :=
    (example2Decomp.exists_blockWeightNorm_eq_zero_iff_icis_eq_zero example2X0B).mp
      ⟨k, mem_zeroBlockSet_iff.mp hk⟩
  linarith [example2Decomp_icis_X0B_bounds.1]

end Example2

end Papers.arxiv_2103_05660

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niladri Das, Raktim Bhattacharya,
   "Optimal Sensor Precision for Multi-Rate Sensing for Bounded Estimation Error",
   arXiv:2106.06906 (v1), https://arxiv.org/abs/2106.06906. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Block-Matrix Schur Complements, Young–Lyapunov Dominance, and Log-Det Bounds

This module develops the convex linear matrix inequality (LMI) and matrix analysis toolkit for
the multi-rate optimal sensor precision formulations of Das and Bhattacharya (arXiv:2106.06906v1),
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_06906.posDef_fromBlocks_diag`: positive definiteness and block-diagonal
  inversion for 2×2 block-diagonal real matrices with positive-definite diagonal blocks.
* `Papers.arxiv_2106_06906.posSemidef_fromBlocks_iff_of_posDef`: 2×2 symmetric block-matrix
  Schur complement equivalence when the lower-right block is positive definite.
* `Papers.arxiv_2106_06906.posSemidef_fromBlocks_three_iff_of_posDef`: 3×3 symmetric block-matrix
  Schur complement equivalence with two positive-definite diagonal blocks.
* `Papers.arxiv_2106_06906.diagPseudoInv` and
  `Papers.arxiv_2106_06906.posSemidef_sub_of_fromBlocks_three_diag_posSemidef`: generalized
  Schur complement and zero-precision gain-column pruning for nonnegative diagonal sensor
  precisions.
* `Papers.arxiv_2106_06906.symmPseudoInv`,
  `Papers.arxiv_2106_06906.isSymm_symmPseudoInv`,
  `Papers.arxiv_2106_06906.posSemidef_symmPseudoInv`,
  `Papers.arxiv_2106_06906.symmPseudoInv_mul_self_mul`,
  `Papers.arxiv_2106_06906.self_mul_symmPseudoInv_mul`,
  `Papers.arxiv_2106_06906.symmPseudoInv_eq_inv_of_posDef`, and
  `Papers.arxiv_2106_06906.posSemidef_sub_of_fromBlocks_three_posSemidef_diag`: spectral
  Moore–Penrose pseudoinverse for real symmetric matrices, null-space containment, and generalized
  3×3 Schur complement for singular positive-semidefinite blocks.
* `Papers.arxiv_2106_06906.youngLMI`, `Papers.arxiv_2106_06906.youngLMI_iff`,
  `Papers.arxiv_2106_06906.mul_add_mul_le_of_youngLMI`,
  `Papers.arxiv_2106_06906.posSemidef_inv_sub_of_mul_add_mul_le`,
  `Papers.arxiv_2106_06906.posSemidef_inv_sub_of_youngLMI`, and
  `Papers.arxiv_2106_06906.posSemidef_conj_symmPseudoInv_sub_conj_of_youngLMI`: Young-relation
  LMI equivalence and Lyapunov inverse/pseudoinverse dominance `Z⁻¹ - P ≥ 0` and
  `B * Z⁺ * Bᵀ - B * P * Bᵀ ≥ 0`.
* `Papers.arxiv_2106_06906.trace_le_of_posSemidef_sub`,
  `Papers.arxiv_2106_06906.trace_conj_le_of_posSemidef_sub`,
  `Papers.arxiv_2106_06906.reweightedPrecisionDiag`,
  `Papers.arxiv_2106_06906.posDef_reweightedPrecisionDiag`, and
  `Papers.arxiv_2106_06906.sum_log_add_le_add_trace_reweighted`: Loewner-order trace
  monotonicity and concave log-det majorization bounds for iterative reweighted precision
  minimization.

## Source correspondence

* Block-matrix Schur complement reductions (`posDef_fromBlocks_diag`,
  `posSemidef_fromBlocks_iff_of_posDef`, `posSemidef_fromBlocks_three_iff_of_posDef`,
  `diagPseudoInv`, `posSemidef_sub_of_fromBlocks_three_diag_posSemidef`, `symmPseudoInv`,
  `posSemidef_sub_of_fromBlocks_three_posSemidef_diag`) correspond to the LMI reformulations in
  `\label{thm:1}` and `\label{thm:2}`, generalized
  Schur complements for singular `Z ∈ \mathbb{S}_+^{N_x}`, and zero-precision sensor pruning in
  `double.tex`.
* Young-relation LMI and Lyapunov inverse/pseudoinverse dominance (`youngLMI`, `youngLMI_iff`,
  `mul_add_mul_le_of_youngLMI`, `posSemidef_inv_sub_of_mul_add_mul_le`,
  `posSemidef_inv_sub_of_youngLMI`, `posSemidef_conj_symmPseudoInv_sub_conj_of_youngLMI`)
  correspond to `\label{eqn:young}` and `\label{eqn:delta}` in the proof of `\label{thm:2}`.
* Trace monotonicity and reweighted precision weights (`trace_le_of_posSemidef_sub`,
  `trace_conj_le_of_posSemidef_sub`, `reweightedPrecisionDiag`, `posDef_reweightedPrecisionDiag`,
  `sum_log_add_le_add_trace_reweighted`) correspond to the iteratively reweighted scheme
  `W_{j+1} = (S^*_{k,j} + ε I)⁻¹` in `\label{rem:improveSparseness}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_06906

open Matrix
open scoped Matrix

/-! ### Block-Matrix Schur Complements and Zero-Precision Pruning -/

section SchurComplements

/-- A 2×2 block-diagonal real matrix with positive-definite diagonal blocks is positive definite,
and its inverse is the block-diagonal matrix of the block inverses. -/
theorem posDef_fromBlocks_diag {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] {D₁ : Matrix n₁ n₁ ℝ} {D₂ : Matrix n₂ n₂ ℝ}
    (hD₁ : D₁.PosDef) (hD₂ : D₂.PosDef) :
    (Matrix.fromBlocks D₁ 0 0 D₂).PosDef ∧
      (Matrix.fromBlocks D₁ 0 0 D₂)⁻¹ = Matrix.fromBlocks D₁⁻¹ 0 0 D₂⁻¹ := by
  refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_, ?_⟩
  · exact Matrix.isHermitian_fromBlocks_iff.2
      ⟨hD₁.1, Matrix.conjTranspose_zero, Matrix.conjTranspose_zero, hD₂.1⟩
  · set x₁ : n₁ → ℝ := x ∘ Sum.inl
    set x₂ : n₂ → ℝ := x ∘ Sum.inr
    have hquad : star x ⬝ᵥ Matrix.fromBlocks D₁ 0 0 D₂ *ᵥ x =
        star x₁ ⬝ᵥ D₁ *ᵥ x₁ + star x₂ ⬝ᵥ D₂ *ᵥ x₂ := by
      rw [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
      simp [x₁, x₂, Function.comp_def]
    rw [hquad]
    by_cases hx₁ : x₁ = 0
    · have hx₂ : x₂ ≠ 0 := by
        intro h2
        apply hx
        ext (i | i)
        · exact congrFun hx₁ i
        · exact congrFun h2 i
      simpa [hx₁] using hD₂.dotProduct_mulVec_pos hx₂
    · exact add_pos_of_pos_of_nonneg (hD₁.dotProduct_mulVec_pos hx₁)
        (hD₂.posSemidef.dotProduct_mulVec_nonneg x₂)
  · rw [Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff D₁ 0 D₂
      (by simp [hD₁.isUnit, hD₂.isUnit])]
    simp

/-- A symmetric 2×2 real block matrix with a positive-definite lower-right block `D` is positive
semidefinite if and only if its Schur complement `A - B * D⁻¹ * Bᵀ` is positive semidefinite. -/
theorem posSemidef_fromBlocks_iff_of_posDef {m n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix m m ℝ} (hA : A.IsSymm) (B : Matrix m n ℝ) {D : Matrix n n ℝ} (hD : D.PosDef) :
    (Matrix.fromBlocks A B Bᵀ D).PosSemidef ↔ (A - B * D⁻¹ * Bᵀ).PosSemidef := by
  classical
  constructor
  · intro h
    have hDD : D⁻¹ * D * D⁻¹ = D⁻¹ := by
      rw [Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit), Matrix.one_mul]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      h.schur_complement₂₂ hD.inv.isHermitian hDD
  · intro hS
    have hHerm : (Matrix.fromBlocks A B Bᵀ D).IsHermitian := by
      refine Matrix.isHermitian_fromBlocks_iff.2 ⟨hA, ?_, ?_, hD.1⟩ <;> simp
    refine ⟨hHerm, fun x ↦ ?_⟩
    let s : Finset m := x.support.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h)
    let e : ↥s → m := Subtype.val
    have hS₀ : (A.submatrix e e - B.submatrix e id * D⁻¹ * (B.submatrix e id)ᵀ).PosSemidef := by
      have heq : (A - B * D⁻¹ * Bᵀ).submatrix e e =
          A.submatrix e e - B.submatrix e id * D⁻¹ * (B.submatrix e id)ᵀ := by
        ext i j
        simp [Matrix.mul_apply]
      rw [← heq]
      exact hS.submatrix e
    let _ := hD.isUnit.invertible
    have hblk₀ : (Matrix.fromBlocks (A.submatrix e e) (B.submatrix e id)
        (B.submatrix e id)ᵀ D).PosSemidef :=
      (Matrix.PosDef.fromBlocks₂₂ (A.submatrix e e) (B.submatrix e id) hD).mpr (by simpa using hS₀)
    let φ : ↥s ⊕ n → m ⊕ n := Sum.map e id
    have hφ : Function.Injective φ :=
      Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩
    have hsub : ((Matrix.fromBlocks A B Bᵀ D).submatrix φ φ).PosSemidef := by
      convert hblk₀ using 1
      ext (i | i) (j | j) <;> rfl
    let y : (↥s ⊕ n) →₀ ℝ :=
      Finsupp.equivFunOnFinite.symm (Sum.elim (fun i ↦ x (Sum.inl i.1)) (fun j ↦ x (Sum.inr j)))
    let ψ : (↥s ⊕ n) ↪ (m ⊕ n) := ⟨φ, hφ⟩
    have hy : y.embDomain ψ = x := by
      ext (a | b)
      · by_cases ha : a ∈ s
        · rw [Finsupp.embDomain_apply]
          split_ifs with hex
          · have hch : hex.choose = Sum.inl ⟨a, ha⟩ := ψ.injective hex.choose_spec
            rw [hch]
            simp [y]
          · exact absurd ⟨Sum.inl ⟨a, ha⟩, rfl⟩ hex
        · have hnot : Sum.inl a ∉ Set.range ψ := by
            rintro ⟨⟨a', ha'⟩ | b', hEq⟩
            · exact ha (Sum.inl.inj hEq ▸ ha')
            · dsimp [ψ, φ] at hEq
              cases hEq
          rw [Finsupp.embDomain_of_notMem_range ψ y (Sum.inl a) hnot]
          exact (Finsupp.notMem_support_iff.mp (fun hmem ↦ ha (Finset.mem_preimage.mpr hmem))).symm
      · rw [Finsupp.embDomain_apply]
        split_ifs with hex
        · have hch : hex.choose = Sum.inr b := ψ.injective hex.choose_spec
          rw [hch]
          simp [y]
        · exact absurd ⟨Sum.inr b, rfl⟩ hex
    rw [← hy]
    simpa [Finsupp.sum_embDomain, ψ, add_mul, mul_add] using hsub.2 y

/-- A symmetric 3×3 real block matrix whose lower-right block is block-diagonal with
positive-definite blocks `D₁` and `D₂` is positive semidefinite if and only if the double Schur
complement `F - B₁ * D₁⁻¹ * B₁ᵀ - B₂ * D₂⁻¹ * B₂ᵀ` is positive semidefinite. -/
theorem posSemidef_fromBlocks_three_iff_of_posDef {m n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    {F : Matrix m m ℝ} (hF : F.IsSymm) (B₁ : Matrix m n₁ ℝ) (B₂ : Matrix m n₂ ℝ)
    {D₁ : Matrix n₁ n₁ ℝ} (hD₁ : D₁.PosDef) {D₂ : Matrix n₂ n₂ ℝ} (hD₂ : D₂.PosDef) :
    (Matrix.fromBlocks F (Matrix.fromCols B₁ B₂) (Matrix.fromRows B₁ᵀ B₂ᵀ)
      (Matrix.fromBlocks D₁ 0 0 D₂)).PosSemidef ↔
      (F - B₁ * D₁⁻¹ * B₁ᵀ - B₂ * D₂⁻¹ * B₂ᵀ).PosSemidef := by
  obtain ⟨hD, hDinv⟩ := posDef_fromBlocks_diag hD₁ hD₂
  have htr : (Matrix.fromCols B₁ B₂)ᵀ = Matrix.fromRows B₁ᵀ B₂ᵀ :=
    Matrix.transpose_fromCols B₁ B₂
  rw [← htr, posSemidef_fromBlocks_iff_of_posDef hF (Matrix.fromCols B₁ B₂) hD, hDinv, htr]
  have hschur : Matrix.fromCols B₁ B₂ * Matrix.fromBlocks D₁⁻¹ 0 0 D₂⁻¹ *
      Matrix.fromRows B₁ᵀ B₂ᵀ = B₁ * D₁⁻¹ * B₁ᵀ + B₂ * D₂⁻¹ * B₂ᵀ := by
    rw [Matrix.fromCols_mul_fromBlocks]
    simp [Matrix.fromCols_mul_fromRows]
  rw [hschur, sub_add_eq_sub_sub]

/-- Diagonal Moore–Penrose pseudoinverse of a real vector `s : ι → ℝ`, inverting nonzero entries
and mapping zero entries to `0`. -/
noncomputable def diagPseudoInv {ι : Type*} [DecidableEq ι] (s : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i ↦ if s i = 0 then 0 else (s i)⁻¹)

/-- Definitional unfolding of `diagPseudoInv`. -/
theorem diagPseudoInv_def {ι : Type*} [DecidableEq ι] (s : ι → ℝ) :
    diagPseudoInv s = Matrix.diagonal (fun i ↦ if s i = 0 then 0 else (s i)⁻¹) :=
  rfl

/-- Entry `(i, j)` of `diagPseudoInv s`. -/
@[simp, grind =]
theorem diagPseudoInv_apply {ι : Type*} [DecidableEq ι] (s : ι → ℝ) (i j : ι) :
    diagPseudoInv s i j = if i = j then (if s i = 0 then 0 else (s i)⁻¹) else 0 := by
  simp [diagPseudoInv, Matrix.diagonal_apply]

/-- If a 3×3 symmetric block matrix with positive-definite block `D₁` and nonnegative diagonal
block `Matrix.diagonal s` is positive semidefinite, then every zero diagonal entry `s i = 0`
forces the corresponding column of `B₂` to vanish, and the generalized Schur complement formed
with `diagPseudoInv s` is positive semidefinite. -/
theorem posSemidef_sub_of_fromBlocks_three_diag_posSemidef {m n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    {F : Matrix m m ℝ} {B₁ : Matrix m n₁ ℝ} {B₂ : Matrix m n₂ ℝ}
    {D₁ : Matrix n₁ n₁ ℝ} (hD₁ : D₁.PosDef) {s : n₂ → ℝ} (hs : ∀ i, 0 ≤ s i)
    (h : (Matrix.fromBlocks F (Matrix.fromCols B₁ B₂) (Matrix.fromRows B₁ᵀ B₂ᵀ)
      (Matrix.fromBlocks D₁ 0 0 (Matrix.diagonal s))).PosSemidef) :
    (∀ (a : m) (i : n₂), s i = 0 → B₂ a i = 0) ∧
      (F - B₁ * D₁⁻¹ * B₁ᵀ - B₂ * diagPseudoInv s * B₂ᵀ).PosSemidef := by
  classical
  constructor
  · intro a i hsi
    let M := Matrix.fromBlocks F (Matrix.fromCols B₁ B₂) (Matrix.fromRows B₁ᵀ B₂ᵀ)
      (Matrix.fromBlocks D₁ 0 0 (Matrix.diagonal s))
    let v : n₁ ⊕ n₂ → ℝ := Sum.elim 0 (Pi.single i 1)
    have hv : M.toBlocks₂₂ *ᵥ v = 0 := by
      ext (j | j)
      · simp [M, v]
      · suffices (if j = i then s j else 0) = 0 by
          simpa [M, v, Matrix.col_apply, Matrix.diagonal_apply] using this
        split_ifs with hji
        · rw [hji, hsi]
        · rfl
    have h12 := (h : M.PosSemidef).toBlocks₁₂_mulVec_eq_zero hv
    simpa [M, v, Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_single_one] using congrFun h12 a
  · let n₂' := {i : n₂ // 0 < s i}
    let B₂' : Matrix m n₂' ℝ := B₂.submatrix id Subtype.val
    let D₂' : Matrix n₂' n₂' ℝ := Matrix.diagonal (fun i : n₂' ↦ s i.1)
    have hD₂' : D₂'.PosDef := Matrix.PosDef.diagonal fun i ↦ i.2
    let e : m ⊕ (n₁ ⊕ n₂') → m ⊕ (n₁ ⊕ n₂) := Sum.map id (Sum.map id Subtype.val)
    have hsub : (Matrix.fromBlocks F (Matrix.fromCols B₁ B₂') (Matrix.fromRows B₁ᵀ B₂'ᵀ)
        (Matrix.fromBlocks D₁ 0 0 D₂')).PosSemidef := by
      convert h.submatrix e using 1
      dsimp only [n₂', B₂', D₂']
      ext (a | (i | i)) (b | (j | j))
      · simp [e]
      · simp [e]
      · simp [e]
      · simp [e]
      · simp [e]
      · simp [e]
      · simp [e]
      · simp [e]
      · by_cases hij : (i : n₂) = (j : n₂)
        · have hij' : i = j := Subtype.ext hij
          simp [e, hij']
        · have hij' : i ≠ j := fun h' ↦ hij (congrArg Subtype.val h')
          simp [e, hij, hij']
    have hF : F.IsSymm := (Matrix.isHermitian_fromBlocks_iff.1 h.1).1
    have hschur := (posSemidef_fromBlocks_three_iff_of_posDef hF B₁ B₂' hD₁ hD₂').1 hsub
    have hD₂'inv : D₂'⁻¹ = Matrix.diagonal (fun i : n₂' ↦ (s i.1)⁻¹) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      simp only [D₂', Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hij
      · rw [hij, mul_inv_cancel₀ j.2.ne']
      · rfl
    have hB₂eq : B₂' * D₂'⁻¹ * B₂'ᵀ = B₂ * diagPseudoInv s * B₂ᵀ := by
      rw [hD₂'inv]
      ext a b
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply,
        Matrix.submatrix_apply, id_eq, B₂', diagPseudoInv]
      symm
      rw [← Fintype.sum_subtype_add_sum_subtype (fun i : n₂ ↦ 0 < s i)]
      have hzero : (∑ i : {i : n₂ // ¬ 0 < s i},
          (if s i.1 = 0 then 0 else B₂ a i.1 * (s i.1)⁻¹) * B₂ b i.1) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hsi0 : s i.1 = 0 := le_antisymm (not_lt.mp i.2) (hs i.1)
        simp [hsi0]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [i.2.ne']
    rwa [hB₂eq] at hschur

private lemma eigenvectorUnitary_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℝ} (hZ : Z.IsHermitian) :
    (hZ.eigenvectorUnitary : Matrix n n ℝ) * (hZ.eigenvectorUnitary : Matrix n n ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hZ.eigenvectorUnitary

private lemma eigenvectorUnitary_transpose_mul {n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℝ} (hZ : Z.IsHermitian) :
    (hZ.eigenvectorUnitary : Matrix n n ℝ)ᵀ * (hZ.eigenvectorUnitary : Matrix n n ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hZ.eigenvectorUnitary

private lemma spectral_theorem_real {n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℝ} (hZ : Z.IsHermitian) :
    Z = (hZ.eigenvectorUnitary : Matrix n n ℝ) * Matrix.diagonal hZ.eigenvalues *
      (hZ.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, RCLike.ofReal_real_eq_id]
    using hZ.spectral_theorem

private lemma diagPseudoInv_mul_diagonal_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℝ) :
    diagPseudoInv s * Matrix.diagonal s * diagPseudoInv s = diagPseudoInv s := by
  rw [diagPseudoInv_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  by_cases h0 : s i = 0 <;> simp [h0, inv_mul_cancel₀]

private lemma diagonal_mul_diagPseudoInv_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℝ) :
    Matrix.diagonal s * diagPseudoInv s * Matrix.diagonal s = Matrix.diagonal s := by
  rw [diagPseudoInv_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  by_cases h0 : s i = 0 <;> simp [h0, mul_inv_cancel₀]

/-- Spectral Moore–Penrose pseudoinverse `U * diagPseudoInv d * Uᵀ` of a real symmetric matrix
`Z = U * Matrix.diagonal d * Uᵀ`. -/
noncomputable def symmPseudoInv {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℝ) (hZ : Z.IsHermitian) : Matrix n n ℝ :=
  (hZ.eigenvectorUnitary : Matrix n n ℝ) * diagPseudoInv hZ.eigenvalues *
    (hZ.eigenvectorUnitary : Matrix n n ℝ)ᵀ

/-- Definitional unfolding of `symmPseudoInv`. -/
theorem symmPseudoInv_def {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℝ) (hZ : Z.IsHermitian) :
    symmPseudoInv Z hZ = (hZ.eigenvectorUnitary : Matrix n n ℝ) *
      diagPseudoInv hZ.eigenvalues * (hZ.eigenvectorUnitary : Matrix n n ℝ)ᵀ :=
  rfl

/-- The spectral pseudoinverse of a real symmetric matrix is symmetric. -/
theorem isSymm_symmPseudoInv {n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℝ} (hZ : Z.IsHermitian) :
    (symmPseudoInv Z hZ).IsSymm := by
  rw [symmPseudoInv_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, diagPseudoInv_def, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- The spectral pseudoinverse of a positive-semidefinite real matrix is positive semidefinite. -/
theorem posSemidef_symmPseudoInv {n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℝ} (hZ : Z.IsHermitian) (hZpos : Z.PosSemidef) :
    (symmPseudoInv Z hZ).PosSemidef := by
  have hdiag : (diagPseudoInv hZ.eigenvalues).PosSemidef := by
    rw [diagPseudoInv_def]
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    split_ifs
    · exact le_rfl
    · exact inv_nonneg.mpr (hZpos.eigenvalues_nonneg i)
  rw [symmPseudoInv_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.mul_mul_conjTranspose_same (hZ.eigenvectorUnitary : Matrix n n ℝ)

private lemma spectral_conj_mul_spectral_conj {n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℝ} (hZ : Z.IsHermitian) (D₁ D₂ : Matrix n n ℝ) :
    ((hZ.eigenvectorUnitary : Matrix n n ℝ) * D₁ * (hZ.eigenvectorUnitary : Matrix n n ℝ)ᵀ) *
      ((hZ.eigenvectorUnitary : Matrix n n ℝ) * D₂ * (hZ.eigenvectorUnitary : Matrix n n ℝ)ᵀ) =
    (hZ.eigenvectorUnitary : Matrix n n ℝ) * (D₁ * D₂) *
      (hZ.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  set U : Matrix n n ℝ := (hZ.eigenvectorUnitary : Matrix n n ℝ)
  have hUTU : Uᵀ * U = 1 := eigenvectorUnitary_transpose_mul hZ
  calc (U * D₁ * Uᵀ) * (U * D₂ * Uᵀ)
      = U * D₁ * (Uᵀ * U) * D₂ * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (D₁ * D₂) * Uᵀ := by simp only [hUTU, Matrix.mul_one, Matrix.mul_assoc]

/-- Moore–Penrose generalized-inverse identity `Z⁺ * Z * Z⁺ = Z⁺` for `symmPseudoInv`. -/
theorem symmPseudoInv_mul_self_mul {n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℝ} (hZ : Z.IsHermitian) :
    symmPseudoInv Z hZ * Z * symmPseudoInv Z hZ = symmPseudoInv Z hZ := by
  have hZeq := spectral_theorem_real hZ
  calc symmPseudoInv Z hZ * Z * symmPseudoInv Z hZ
      = ((hZ.eigenvectorUnitary : Matrix n n ℝ) * diagPseudoInv hZ.eigenvalues *
          (hZ.eigenvectorUnitary : Matrix n n ℝ)ᵀ) *
        ((hZ.eigenvectorUnitary : Matrix n n ℝ) * Matrix.diagonal hZ.eigenvalues *
          (hZ.eigenvectorUnitary : Matrix n n ℝ)ᵀ) *
        ((hZ.eigenvectorUnitary : Matrix n n ℝ) * diagPseudoInv hZ.eigenvalues *
          (hZ.eigenvectorUnitary : Matrix n n ℝ)ᵀ) := by rw [symmPseudoInv_def, ← hZeq]
    _ = (hZ.eigenvectorUnitary : Matrix n n ℝ) *
        (diagPseudoInv hZ.eigenvalues * Matrix.diagonal hZ.eigenvalues *
          diagPseudoInv hZ.eigenvalues) *
        (hZ.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
        rw [spectral_conj_mul_spectral_conj, spectral_conj_mul_spectral_conj]
    _ = symmPseudoInv Z hZ := by
        rw [diagPseudoInv_mul_diagonal_mul, ← symmPseudoInv_def]

/-- Moore–Penrose reflexive identity `Z * Z⁺ * Z = Z` for `symmPseudoInv`. -/
theorem self_mul_symmPseudoInv_mul {n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℝ} (hZ : Z.IsHermitian) :
    Z * symmPseudoInv Z hZ * Z = Z := by
  have hZeq := spectral_theorem_real hZ
  calc Z * symmPseudoInv Z hZ * Z
      = ((hZ.eigenvectorUnitary : Matrix n n ℝ) * Matrix.diagonal hZ.eigenvalues *
          (hZ.eigenvectorUnitary : Matrix n n ℝ)ᵀ) *
        ((hZ.eigenvectorUnitary : Matrix n n ℝ) * diagPseudoInv hZ.eigenvalues *
          (hZ.eigenvectorUnitary : Matrix n n ℝ)ᵀ) *
        ((hZ.eigenvectorUnitary : Matrix n n ℝ) * Matrix.diagonal hZ.eigenvalues *
          (hZ.eigenvectorUnitary : Matrix n n ℝ)ᵀ) := by rw [symmPseudoInv_def, ← hZeq]
    _ = (hZ.eigenvectorUnitary : Matrix n n ℝ) *
        (Matrix.diagonal hZ.eigenvalues * diagPseudoInv hZ.eigenvalues *
          Matrix.diagonal hZ.eigenvalues) *
        (hZ.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
        rw [spectral_conj_mul_spectral_conj, spectral_conj_mul_spectral_conj]
    _ = Z := by
        rw [diagonal_mul_diagPseudoInv_mul, ← hZeq]

private lemma symmPseudoInv_mul_self_comm {n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℝ} (hZ : Z.IsHermitian) :
    symmPseudoInv Z hZ * Z = Z * symmPseudoInv Z hZ := by
  have hZeq := spectral_theorem_real hZ
  have hcomm : diagPseudoInv hZ.eigenvalues * Matrix.diagonal hZ.eigenvalues =
      Matrix.diagonal hZ.eigenvalues * diagPseudoInv hZ.eigenvalues := by
    rw [diagPseudoInv_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    exact mul_comm _ _
  calc symmPseudoInv Z hZ * Z
      = ((hZ.eigenvectorUnitary : Matrix n n ℝ) * diagPseudoInv hZ.eigenvalues *
          (hZ.eigenvectorUnitary : Matrix n n ℝ)ᵀ) *
        ((hZ.eigenvectorUnitary : Matrix n n ℝ) * Matrix.diagonal hZ.eigenvalues *
          (hZ.eigenvectorUnitary : Matrix n n ℝ)ᵀ) := by rw [symmPseudoInv_def, ← hZeq]
    _ = (hZ.eigenvectorUnitary : Matrix n n ℝ) *
        (diagPseudoInv hZ.eigenvalues * Matrix.diagonal hZ.eigenvalues) *
        (hZ.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by rw [spectral_conj_mul_spectral_conj]
    _ = (hZ.eigenvectorUnitary : Matrix n n ℝ) *
        (Matrix.diagonal hZ.eigenvalues * diagPseudoInv hZ.eigenvalues) *
        (hZ.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by rw [hcomm]
    _ = Z * symmPseudoInv Z hZ := by
        rw [← spectral_conj_mul_spectral_conj, ← symmPseudoInv_def, ← hZeq]

/-- For a positive-definite real matrix `Z`, `symmPseudoInv Z hZpos.isHermitian` coincides with
the matrix inverse `Z⁻¹`. -/
theorem symmPseudoInv_eq_inv_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℝ} (hZpos : Z.PosDef) :
    symmPseudoInv Z hZpos.isHermitian = Z⁻¹ := by
  have hZ := hZpos.isHermitian
  have hUUT := eigenvectorUnitary_mul_transpose hZ
  have hZeq := spectral_theorem_real hZ
  have hdiag : Matrix.diagonal hZ.eigenvalues * diagPseudoInv hZ.eigenvalues = 1 := by
    rw [diagPseudoInv_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    have hi : hZ.eigenvalues i ≠ 0 := (hZpos.eigenvalues_pos i).ne'
    simp [hi, mul_inv_cancel₀]
  symm
  refine Matrix.inv_eq_right_inv ?_
  calc Z * symmPseudoInv Z hZ
      = ((hZ.eigenvectorUnitary : Matrix n n ℝ) * Matrix.diagonal hZ.eigenvalues *
          (hZ.eigenvectorUnitary : Matrix n n ℝ)ᵀ) *
        ((hZ.eigenvectorUnitary : Matrix n n ℝ) * diagPseudoInv hZ.eigenvalues *
          (hZ.eigenvectorUnitary : Matrix n n ℝ)ᵀ) := by rw [symmPseudoInv_def, ← hZeq]
    _ = (hZ.eigenvectorUnitary : Matrix n n ℝ) *
        (Matrix.diagonal hZ.eigenvalues * diagPseudoInv hZ.eigenvalues) *
        (hZ.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by rw [spectral_conj_mul_spectral_conj]
    _ = 1 := by rw [hdiag, Matrix.mul_one, hUUT]

private lemma posSemidef_mul_mul_transpose_same {m n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (B : Matrix m n ℝ) :
    (B * A * Bᵀ).PosSemidef := by
  refine TauCeti.posSemidef_of_support_posSemidef (fun a b ↦ (B * A * Bᵀ) a b) ?_ fun x ↦ ?_
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial,
      Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hAij : A j i = A i j := by simpa using hA.1.apply i j
    rw [hAij]
    ring
  · let e : x.support → m := Subtype.val
    have heq : (Matrix.of fun i j : x.support ↦ (B * A * Bᵀ) i.1 j.1) =
        B.submatrix e id * A * (B.submatrix e id)ᴴ := by
      ext i j
      simp [e, Matrix.mul_apply]
    rw [heq]
    exact hA.mul_mul_conjTranspose_same (B.submatrix e id)

private lemma posSemidef_fromBlocks_congr_right {m n k : Type*} [Fintype n]
    {F : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ}
    (h : (Matrix.fromBlocks F B Bᵀ D).PosSemidef) (R : Matrix k n ℝ) :
    (Matrix.fromBlocks F (B * Rᵀ) (R * Bᵀ) (R * D * Rᵀ)).PosSemidef := by
  classical
  refine TauCeti.posSemidef_of_support_posSemidef
    (fun a b ↦ (Matrix.fromBlocks F (B * Rᵀ) (R * Bᵀ) (R * D * Rᵀ)) a b) ?_ fun x ↦ ?_
  · ext (a | a) (b | b)
    · simpa using h.1.apply (Sum.inl a) (Sum.inl b)
    · simp [Matrix.mul_apply, mul_comm]
    · simp [Matrix.mul_apply, mul_comm]
    · simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.fromBlocks_apply₂₂,
        star_trivial, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hDij : D j i = D i j := by simpa using h.1.apply (Sum.inr i) (Sum.inr j)
      rw [hDij]
      ring
  · let s : Finset m := x.support.preimage Sum.inl (fun _ _ _ _ h' ↦ Sum.inl.inj h')
    let e : ↥s → m := Subtype.val
    have hmat : (Matrix.fromBlocks F B Bᵀ D).submatrix (Sum.map e id) (Sum.map e id) =
        Matrix.fromBlocks (F.submatrix e e) (B.submatrix e id) (B.submatrix e id)ᵀ D := by
      ext (i | i) (j | j) <;> rfl
    have hsub : (Matrix.fromBlocks (F.submatrix e e) (B.submatrix e id)
        (B.submatrix e id)ᵀ D).PosSemidef := by
      rw [← hmat]
      exact h.submatrix (Sum.map e id)
    let Q : Matrix (↥s ⊕ k) (↥s ⊕ n) ℝ := Matrix.fromBlocks 1 0 0 R
    have hcongr : (Q * Matrix.fromBlocks (F.submatrix e e) (B.submatrix e id)
        (B.submatrix e id)ᵀ D * Qᵀ).PosSemidef :=
      posSemidef_mul_mul_transpose_same hsub Q
    have hprod : Q * Matrix.fromBlocks (F.submatrix e e) (B.submatrix e id)
        (B.submatrix e id)ᵀ D * Qᵀ =
        Matrix.fromBlocks (F.submatrix e e) (B.submatrix e id * Rᵀ)
          (R * (B.submatrix e id)ᵀ) (R * D * Rᵀ) := by
      have hQT : Qᵀ = Matrix.fromBlocks 1 0 0 Rᵀ := by simp [Q, Matrix.fromBlocks_transpose]
      rw [hQT]
      dsimp only [Q]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp
    rw [hprod] at hcongr
    let ψ : x.support → ↥s ⊕ k := fun i ↦ match i with
      | ⟨Sum.inl a, ha⟩ => Sum.inl ⟨a, Finset.mem_preimage.mpr ha⟩
      | ⟨Sum.inr b, _⟩ => Sum.inr b
    have hψ : Function.Injective ψ := by
      rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ h'
      · cases h'
        rfl
      · cases h'
      · cases h'
      · cases h'
        rfl
    have heq : (Matrix.of fun i j : x.support ↦
        (Matrix.fromBlocks F (B * Rᵀ) (R * Bᵀ) (R * D * Rᵀ)) i.1 j.1) =
        (Matrix.fromBlocks (F.submatrix e e) (B.submatrix e id * Rᵀ)
          (R * (B.submatrix e id)ᵀ) (R * D * Rᵀ)).submatrix ψ ψ := by
      ext ⟨a | a, ha⟩ ⟨b | b, hb⟩
      · rfl
      · simp [ψ, e, Matrix.mul_apply]
      · simp [ψ, e, Matrix.mul_apply]
      · rfl
    rw [heq]
    exact hcongr.submatrix ψ

private lemma mul_eigenvectorUnitary_eq_zero_of_eigenvalue_eq_zero {m n : Type*}
    [Fintype n] [DecidableEq n] {Z : Matrix n n ℝ} (hZ : Z.IsHermitian)
    {B : Matrix m n ℝ} (hB : B * Z * symmPseudoInv Z hZ = B)
    {a : m} {j : n} (hdj : hZ.eigenvalues j = 0) :
    (B * (hZ.eigenvectorUnitary : Matrix n n ℝ)) a j = 0 := by
  set U : Matrix n n ℝ := (hZ.eigenvectorUnitary : Matrix n n ℝ)
  set d : n → ℝ := hZ.eigenvalues
  have hUTU : Uᵀ * U = 1 := eigenvectorUnitary_transpose_mul hZ
  have hZeq : Z = U * Matrix.diagonal d * Uᵀ := spectral_theorem_real hZ
  have hBU : (B * U) * (Matrix.diagonal d * diagPseudoInv d) = B * U := by
    calc (B * U) * (Matrix.diagonal d * diagPseudoInv d)
        = B * (U * (Matrix.diagonal d * diagPseudoInv d) * Uᵀ) * U := by
          simp only [Matrix.mul_assoc, hUTU, Matrix.mul_one]
      _ = B * (Z * symmPseudoInv Z hZ) * U := by
          rw [← spectral_conj_mul_spectral_conj, ← hZeq, ← symmPseudoInv_def]
      _ = (B * Z * symmPseudoInv Z hZ) * U := by rw [← Matrix.mul_assoc]
      _ = B * U := by rw [hB]
  have hij := congrFun₂ hBU a j
  have hdiag : (Matrix.diagonal d * diagPseudoInv d) j j = 0 := by
    simp [hdj]
  have hmul : ((B * U) * (Matrix.diagonal d * diagPseudoInv d)) a j = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkj : k = j
    · subst hkj
      simp [hdiag]
    · simp [hkj]
  exact hij.symm.trans hmul

private lemma mul_symmPseudoInv_transpose_eq_submatrix {m n : Type*}
    [Fintype n] [DecidableEq n] {Z : Matrix n n ℝ} (hZ : Z.PosSemidef)
    (B : Matrix m n ℝ) :
    let U : Matrix n n ℝ := (hZ.1.eigenvectorUnitary : Matrix n n ℝ)
    let ι : {i : n // 0 < hZ.1.eigenvalues i} → n := Subtype.val
    let B₁ : Matrix m {i : n // 0 < hZ.1.eigenvalues i} ℝ := (B * U).submatrix id ι
    let D₁ : Matrix {i : n // 0 < hZ.1.eigenvalues i}
      {i : n // 0 < hZ.1.eigenvalues i} ℝ := Matrix.diagonal (fun i ↦ hZ.1.eigenvalues i.1)
    B * symmPseudoInv Z hZ.1 * Bᵀ = B₁ * D₁⁻¹ * B₁ᵀ := by
  classical
  intro U ι B₁ D₁
  let d : n → ℝ := hZ.1.eigenvalues
  have hd_nonneg : ∀ i, 0 ≤ d i := hZ.eigenvalues_nonneg
  have hD₁inv : D₁⁻¹ = Matrix.diagonal (fun i : {i : n // 0 < d i} ↦ (d i.1)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    simp only [D₁, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · rw [hij, mul_inv_cancel₀ j.2.ne']
    · rfl
  have hM1 : B * symmPseudoInv Z hZ.1 * Bᵀ = (B * U) * diagPseudoInv d * (B * U)ᵀ := by
    rw [symmPseudoInv_def]
    simp only [U, d, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hM1, hD₁inv]
  ext a b
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq, B₁, ι, diagPseudoInv_def]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j : n ↦ 0 < d j)]
  have hzero : (∑ j : {j : n // ¬ 0 < d j},
      (if d j.1 = 0 then 0 else (∑ k, B a k * U k j.1) * (d j.1)⁻¹) *
        ∑ k, B b k * U k j.1) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hdj0 : d j.1 = 0 := le_antisymm (not_lt.mp j.2) (hd_nonneg j.1)
    simp [hdj0]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [j.2.ne']

/-- If a 3×3 symmetric block matrix with positive-semidefinite block `Z` and nonnegative
diagonal block `Matrix.diagonal s` is positive semidefinite, then every null vector of `Z` lies
in the kernel of `B₁`, `B₁ * Z * symmPseudoInv Z hZ.1 = B₁`, every zero diagonal entry
`s i = 0` forces the corresponding column of `B₂` to vanish, and the generalized Schur complement
formed with `symmPseudoInv Z hZ.1` and `diagPseudoInv s` is positive semidefinite. -/
theorem posSemidef_sub_of_fromBlocks_three_posSemidef_diag {m n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    {F : Matrix m m ℝ} {B₁ : Matrix m n₁ ℝ} {B₂ : Matrix m n₂ ℝ}
    {Z : Matrix n₁ n₁ ℝ} (hZ : Z.PosSemidef) {s : n₂ → ℝ} (hs : ∀ i, 0 ≤ s i)
    (h : (Matrix.fromBlocks F (Matrix.fromCols B₁ B₂) (Matrix.fromRows B₁ᵀ B₂ᵀ)
      (Matrix.fromBlocks Z 0 0 (Matrix.diagonal s))).PosSemidef) :
    (∀ v : n₁ → ℝ, Z *ᵥ v = 0 → B₁ *ᵥ v = 0) ∧
      (B₁ * Z * symmPseudoInv Z hZ.1 = B₁) ∧
      (∀ (a : m) (i : n₂), s i = 0 → B₂ a i = 0) ∧
      (F - B₁ * symmPseudoInv Z hZ.1 * B₁ᵀ - B₂ * diagPseudoInv s * B₂ᵀ).PosSemidef := by
  classical
  let M := Matrix.fromBlocks F (Matrix.fromCols B₁ B₂) (Matrix.fromRows B₁ᵀ B₂ᵀ)
    (Matrix.fromBlocks Z 0 0 (Matrix.diagonal s))
  have hnull : ∀ v : n₁ → ℝ, Z *ᵥ v = 0 → B₁ *ᵥ v = 0 := by
    intro v hvZ
    let w : n₁ ⊕ n₂ → ℝ := Sum.elim v 0
    have hw : M.toBlocks₂₂ *ᵥ w = 0 := by
      dsimp only [M, w]
      rw [Matrix.toBlocks_fromBlocks₂₂, Matrix.fromBlocks_mulVec]
      simp [hvZ]
    have h12 := (h : M.PosSemidef).toBlocks₁₂_mulVec_eq_zero hw
    simpa [M, w, Matrix.fromCols_mulVec_sumElim] using h12
  have hB₁Z : B₁ * Z * symmPseudoInv Z hZ.1 = B₁ := by
    ext a j
    let eⱼ : n₁ → ℝ := Pi.single j 1
    let v : n₁ → ℝ := (Z * symmPseudoInv Z hZ.1) *ᵥ eⱼ - eⱼ
    have hvZ : Z *ᵥ v = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← symmPseudoInv_mul_self_comm hZ.1,
        ← Matrix.mul_assoc, self_mul_symmPseudoInv_mul hZ.1, sub_self]
    have hvB := hnull v hvZ
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, sub_eq_zero] at hvB
    simpa [eⱼ, Matrix.mulVec_single_one] using congrFun hvB a
  refine ⟨hnull, hB₁Z, ?_⟩
  let U : Matrix n₁ n₁ ℝ := (hZ.1.eigenvectorUnitary : Matrix n₁ n₁ ℝ)
  let d : n₁ → ℝ := hZ.1.eigenvalues
  let n₁' := {i : n₁ // 0 < d i}
  let ι : n₁' → n₁ := Subtype.val
  let B₁' : Matrix m n₁' ℝ := (B₁ * U).submatrix id ι
  let D₁' : Matrix n₁' n₁' ℝ := Matrix.diagonal (fun i : n₁' ↦ d i.1)
  have hD₁' : D₁'.PosDef := Matrix.PosDef.diagonal fun i ↦ i.2
  let Q₁ : Matrix n₁ n₁' ℝ := U.submatrix id ι
  let R : Matrix (n₁' ⊕ n₂) (n₁ ⊕ n₂) ℝ := Matrix.fromBlocks Q₁ᵀ 0 0 1
  have hQ₁Z : Q₁ᵀ * Z * Q₁ = D₁' := by
    have hZeq : Z = U * Matrix.diagonal d * Uᵀ := spectral_theorem_real hZ.1
    have hUTU : Uᵀ * U = 1 := eigenvectorUnitary_transpose_mul hZ.1
    have hUTZU : Uᵀ * Z * U = Matrix.diagonal d := by
      rw [hZeq]
      calc Uᵀ * (U * Matrix.diagonal d * Uᵀ) * U
          = (Uᵀ * U) * Matrix.diagonal d * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal d := by rw [hUTU, Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [Q₁, D₁', ι, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq]
    have hij := congrFun₂ hUTZU i.1 j.1
    simpa [Matrix.mul_apply, Matrix.diagonal_apply, Subtype.val_injective.eq_iff] using hij
  have hQ₁B : B₁ * Q₁ = B₁' := by
    ext a j
    simp [B₁', Q₁, Matrix.mul_apply]
  have htr : (Matrix.fromCols B₁ B₂)ᵀ = Matrix.fromRows B₁ᵀ B₂ᵀ :=
    Matrix.transpose_fromCols B₁ B₂
  have hM' : (Matrix.fromBlocks F (Matrix.fromCols B₁ B₂) (Matrix.fromCols B₁ B₂)ᵀ
      (Matrix.fromBlocks Z 0 0 (Matrix.diagonal s))).PosSemidef := by
    simpa only [htr] using h
  have hcongr := posSemidef_fromBlocks_congr_right hM' R
  have hBR : Matrix.fromCols B₁ B₂ * Rᵀ = Matrix.fromCols B₁' B₂ := by
    have hRT : Rᵀ = Matrix.fromBlocks Q₁ 0 0 1 := by simp [R, Matrix.fromBlocks_transpose]
    rw [hRT, Matrix.fromCols_mul_fromBlocks]
    simp [hQ₁B]
  have hRB : R * (Matrix.fromCols B₁ B₂)ᵀ = Matrix.fromRows B₁'ᵀ B₂ᵀ := by
    rw [← Matrix.transpose_transpose R, ← Matrix.transpose_mul, hBR, Matrix.transpose_fromCols]
  have hDR : R * Matrix.fromBlocks Z 0 0 (Matrix.diagonal s) * Rᵀ =
      Matrix.fromBlocks D₁' 0 0 (Matrix.diagonal s) := by
    have hRT : Rᵀ = Matrix.fromBlocks Q₁ 0 0 1 := by simp [R, Matrix.fromBlocks_transpose]
    rw [hRT]
    dsimp only [R]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [hQ₁Z]
  rw [hBR, hRB, hDR] at hcongr
  obtain ⟨hB₂zero, hschur⟩ := posSemidef_sub_of_fromBlocks_three_diag_posSemidef hD₁' hs hcongr
  have hB₁eq : B₁ * symmPseudoInv Z hZ.1 * B₁ᵀ = B₁' * D₁'⁻¹ * B₁'ᵀ :=
    mul_symmPseudoInv_transpose_eq_submatrix hZ B₁
  rw [hB₁eq]
  exact ⟨hB₂zero, hschur⟩

end SchurComplements

/-! ### Young-Relation LMI and Lyapunov Inverse Dominance -/

section YoungLyapunov

/-- The 3×3 block LMI encoding Young's matrix inequality `δ P² + δ⁻¹ Z² ≤ 2 I`. -/
noncomputable def youngLMI {n : Type*} [DecidableEq n]
    (δ : ℝ) (P Z : Matrix n n ℝ) : Matrix (n ⊕ (n ⊕ n)) (n ⊕ (n ⊕ n)) ℝ :=
  Matrix.fromBlocks (2 • (1 : Matrix n n ℝ)) (Matrix.fromCols P Z) (Matrix.fromRows P Z)
    (Matrix.fromBlocks (δ⁻¹ • (1 : Matrix n n ℝ)) 0 0 (δ • (1 : Matrix n n ℝ)))

/-- Definitional unfolding of `youngLMI`. -/
theorem youngLMI_def {n : Type*} [DecidableEq n] (δ : ℝ) (P Z : Matrix n n ℝ) :
    youngLMI δ P Z = Matrix.fromBlocks (2 • (1 : Matrix n n ℝ))
      (Matrix.fromCols P Z) (Matrix.fromRows P Z)
      (Matrix.fromBlocks (δ⁻¹ • (1 : Matrix n n ℝ)) 0 0 (δ • (1 : Matrix n n ℝ))) :=
  rfl

/-- Entry `(i, j)` of `youngLMI δ P Z`. -/
@[simp, grind =]
theorem youngLMI_apply {n : Type*} [DecidableEq n]
    (δ : ℝ) (P Z : Matrix n n ℝ) (i j : n ⊕ (n ⊕ n)) :
    youngLMI δ P Z i j = Matrix.fromBlocks (2 • (1 : Matrix n n ℝ))
      (Matrix.fromCols P Z) (Matrix.fromRows P Z)
      (Matrix.fromBlocks (δ⁻¹ • (1 : Matrix n n ℝ)) 0 0 (δ • (1 : Matrix n n ℝ))) i j :=
  rfl

/-- For `δ > 0` and symmetric `P, Z`, `youngLMI δ P Z` is positive semidefinite if and only if
`2 I - (δ P² + δ⁻¹ Z²)` is positive semidefinite. -/
theorem youngLMI_iff {n : Type*} [Fintype n] [DecidableEq n] {δ : ℝ} (hδ : 0 < δ)
    {P Z : Matrix n n ℝ} (hP : P.IsSymm) (hZ : Z.IsSymm) :
    (youngLMI δ P Z).PosSemidef ↔
      (2 • (1 : Matrix n n ℝ) - (δ • (P * P) + δ⁻¹ • (Z * Z))).PosSemidef := by
  have h2 : (2 • (1 : Matrix n n ℝ)).IsSymm := Matrix.isSymm_one.smul 2
  have hD₁ : (δ⁻¹ • (1 : Matrix n n ℝ)).PosDef := Matrix.PosDef.one.smul (inv_pos.mpr hδ)
  have hD₂ : (δ • (1 : Matrix n n ℝ)).PosDef := Matrix.PosDef.one.smul hδ
  have hrows : Matrix.fromRows P Z = Matrix.fromRows Pᵀ Zᵀ := by rw [hP.eq, hZ.eq]
  rw [youngLMI_def, hrows, posSemidef_fromBlocks_three_iff_of_posDef h2 P Z hD₁ hD₂]
  have hinv₁ : (δ⁻¹ • (1 : Matrix n n ℝ))⁻¹ = δ • (1 : Matrix n n ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    simp [hδ.ne']
  have hinv₂ : (δ • (1 : Matrix n n ℝ))⁻¹ = δ⁻¹ • (1 : Matrix n n ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    simp [hδ.ne']
  rw [hinv₁, hinv₂, hP.eq, hZ.eq]
  simp [sub_add_eq_sub_sub]

/-- For `δ > 0` and symmetric `P, Z`, positive semidefiniteness of `youngLMI δ P Z` implies
`P * Z + Z * P ≤ 2 I` in the Loewner order. -/
theorem mul_add_mul_le_of_youngLMI {n : Type*} [Fintype n] [DecidableEq n]
    {δ : ℝ} (hδ : 0 < δ) {P Z : Matrix n n ℝ} (hP : P.IsSymm) (hZ : Z.IsSymm)
    (h : (youngLMI δ P Z).PosSemidef) :
    (2 • (1 : Matrix n n ℝ) - (P * Z + Z * P)).PosSemidef := by
  have hY := (youngLMI_iff hδ hP hZ).mp h
  let s : ℝ := √δ
  have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  have hsq : s * s = δ := Real.mul_self_sqrt hδ.le
  have hinvsq : s⁻¹ * s⁻¹ = δ⁻¹ := by rw [← mul_inv, hsq]
  let M : Matrix n n ℝ := s • P - s⁻¹ • Z
  have hM : M * Mᴴ = (δ • (P * P) + δ⁻¹ • (Z * Z)) - (P * Z + Z * P) := by
    have hMT : Mᴴ = M := by
      simp [M, hP.eq, hZ.eq]
    rw [hMT]
    dsimp only [M]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, hinvsq,
      mul_inv_cancel₀ hs0, inv_mul_cancel₀ hs0, one_smul]
    abel
  have hMM : ((δ • (P * P) + δ⁻¹ • (Z * Z)) - (P * Z + Z * P)).PosSemidef := by
    rw [← hM]
    exact Matrix.posSemidef_self_mul_conjTranspose M
  simpa only [sub_add_sub_cancel] using hY.add hMM

/-- **Lyapunov inverse dominance**: if `Z` is positive definite, `P` is symmetric, and
`P * Z + Z * P ≤ 2 I`, then `P ≤ Z⁻¹` in the Loewner order (`(Z⁻¹ - P).PosSemidef`). -/
theorem posSemidef_inv_sub_of_mul_add_mul_le {n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℝ} (hZ : Z.PosDef) {P : Matrix n n ℝ} (hP : P.IsSymm)
    (h : (2 • (1 : Matrix n n ℝ) - (P * Z + Z * P)).PosSemidef) :
    (Z⁻¹ - P).PosSemidef := by
  let W : Matrix n n ℝ := Z⁻¹ - P
  have hW : W.IsHermitian := hZ.inv.isHermitian.sub hP
  have hWT : Wᵀ = W := by simpa using hW.eq
  rw [hW.posSemidef_iff_eigenvalues_nonneg]
  intro i
  change (0 : ℝ) ≤ hW.eigenvalues i
  let v : n → ℝ := ⇑(hW.eigenvectorBasis i)
  have hv0 : v ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hW.eigenvectorBasis.orthonormal.ne_zero i)
  have hZW : Z * W + W * Z = 2 • (1 : Matrix n n ℝ) - (P * Z + Z * P) := by
    have hdet : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp hZ.isUnit
    have hZZ1 : Z * Z⁻¹ = 1 := Matrix.mul_nonsing_inv Z hdet
    have hZZ2 : Z⁻¹ * Z = 1 := Matrix.nonsing_inv_mul Z hdet
    simp only [W, Matrix.mul_sub, Matrix.sub_mul, hZZ1, hZZ2, two_smul]
    abel
  have hnonneg : 0 ≤ v ⬝ᵥ ((Z * W + W * Z) *ᵥ v) := by
    rw [hZW]
    simpa using h.dotProduct_mulVec_nonneg v
  have hvW : W *ᵥ v = (hW.eigenvalues i) • v := hW.mulVec_eigenvectorBasis i
  have hquad : v ⬝ᵥ ((Z * W + W * Z) *ᵥ v) =
      2 * (hW.eigenvalues i) * (v ⬝ᵥ (Z *ᵥ v)) := by
    rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hvW, Matrix.mulVec_smul, dotProduct_smul,
      Matrix.dotProduct_mulVec v W (Z *ᵥ v), ← Matrix.mulVec_transpose, hWT, hvW,
      smul_dotProduct, smul_eq_mul]
    ring
  have hzv : 0 < v ⬝ᵥ (Z *ᵥ v) := by simpa using hZ.dotProduct_mulVec_pos hv0
  rw [hquad] at hnonneg
  nlinarith

/-- Combining the Young-relation LMI and Lyapunov inverse dominance: if `δ > 0`, `P` is
symmetric, `Z` is positive definite, and `youngLMI δ P Z` is positive semidefinite, then
`(Z⁻¹ - P).PosSemidef`. -/
theorem posSemidef_inv_sub_of_youngLMI {n : Type*} [Fintype n] [DecidableEq n]
    {δ : ℝ} (hδ : 0 < δ) {P Z : Matrix n n ℝ} (hP : P.IsSymm) (hZ : Z.PosDef)
    (h : (youngLMI δ P Z).PosSemidef) :
    (Z⁻¹ - P).PosSemidef :=
  posSemidef_inv_sub_of_mul_add_mul_le hZ hP
    (mul_add_mul_le_of_youngLMI hδ hP hZ.isHermitian h)

/-- **Congruence Lyapunov pseudoinverse dominance**: if `δ > 0`, `P` is symmetric, `Z` is positive
semidefinite (possibly singular), `youngLMI δ P Z` is positive semidefinite, and
`B * Z * symmPseudoInv Z hZ.1 = B`, then `B * symmPseudoInv Z hZ.1 * Bᵀ - B * P * Bᵀ` is
positive semidefinite. -/
theorem posSemidef_conj_symmPseudoInv_sub_conj_of_youngLMI {m n : Type*}
    [Fintype n] [DecidableEq n]
    {δ : ℝ} (hδ : 0 < δ) {P Z : Matrix n n ℝ} (hP : P.IsSymm) (hZ : Z.PosSemidef)
    {B : Matrix m n ℝ} (hy : (youngLMI δ P Z).PosSemidef)
    (hB : B * Z * symmPseudoInv Z hZ.1 = B) :
    (B * symmPseudoInv Z hZ.1 * Bᵀ - B * P * Bᵀ).PosSemidef := by
  classical
  have hZsymm : Z.IsSymm := by simpa using hZ.isHermitian
  have hLMI := mul_add_mul_le_of_youngLMI hδ hP hZsymm hy
  let U : Matrix n n ℝ := (hZ.1.eigenvectorUnitary : Matrix n n ℝ)
  let d : n → ℝ := hZ.1.eigenvalues
  have hUUT : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose hZ.1
  have hUTU : Uᵀ * U = 1 := eigenvectorUnitary_transpose_mul hZ.1
  have hZeq : Z = U * Matrix.diagonal d * Uᵀ := spectral_theorem_real hZ.1
  have hd_nonneg : ∀ i, 0 ≤ d i := hZ.eigenvalues_nonneg
  let P' : Matrix n n ℝ := Uᵀ * P * U
  have hP' : P'.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hP.eq, ← Matrix.mul_assoc]
  have hconjLMI : Uᵀ * (2 • (1 : Matrix n n ℝ) - (P * Z + Z * P)) * U =
      2 • (1 : Matrix n n ℝ) - (P' * Matrix.diagonal d + Matrix.diagonal d * P') := by
    have h1 : Uᵀ * (2 • (1 : Matrix n n ℝ)) * U = 2 • (1 : Matrix n n ℝ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUTU]
    have h2 : Uᵀ * (P * Z) * U = P' * Matrix.diagonal d := by
      rw [hZeq]
      calc Uᵀ * (P * (U * Matrix.diagonal d * Uᵀ)) * U
          = (Uᵀ * P * U) * Matrix.diagonal d * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
        _ = P' * Matrix.diagonal d := by rw [hUTU, Matrix.mul_one]
    have h3 : Uᵀ * (Z * P) * U = Matrix.diagonal d * P' := by
      rw [hZeq]
      calc Uᵀ * ((U * Matrix.diagonal d * Uᵀ) * P) * U
          = (Uᵀ * U) * Matrix.diagonal d * (Uᵀ * P * U) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal d * P' := by rw [hUTU, Matrix.one_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, h1, h2, h3]
  have hLMI' :
      (2 • (1 : Matrix n n ℝ) - (P' * Matrix.diagonal d + Matrix.diagonal d * P')).PosSemidef := by
    rw [← hconjLMI]
    have hUconj : (Uᵀ)ᴴ = U := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    simpa only [hUconj] using hLMI.mul_mul_conjTranspose_same Uᵀ
  let n₁ := {i : n // 0 < d i}
  let ι : n₁ → n := Subtype.val
  let P₁₁ : Matrix n₁ n₁ ℝ := P'.submatrix ι ι
  let D₁ : Matrix n₁ n₁ ℝ := Matrix.diagonal (fun i : n₁ ↦ d i.1)
  have hD₁ : D₁.PosDef := Matrix.PosDef.diagonal fun i ↦ i.2
  have hP₁₁ : P₁₁.IsSymm := by
    ext i j
    simpa [P₁₁] using congrFun₂ hP'.eq (ι i) (ι j)
  have hsubLMI :
      (2 • (1 : Matrix n n ℝ) - (P' * Matrix.diagonal d + Matrix.diagonal d * P')).submatrix
        ι ι = 2 • (1 : Matrix n₁ n₁ ℝ) - (P₁₁ * D₁ + D₁ * P₁₁) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Subtype.val_injective.eq_iff, Matrix.mul_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq, P₁₁, D₁, ι]
  have hLMI₁₁ : (2 • (1 : Matrix n₁ n₁ ℝ) - (P₁₁ * D₁ + D₁ * P₁₁)).PosSemidef := by
    rw [← hsubLMI]
    exact hLMI'.submatrix ι
  have hDom₁₁ : (D₁⁻¹ - P₁₁).PosSemidef :=
    posSemidef_inv_sub_of_mul_add_mul_le hD₁ hP₁₁ hLMI₁₁
  let M : Matrix m n ℝ := B * U
  have hMzero : ∀ (a : m) (j : n), d j = 0 → M a j = 0 :=
    fun a j hdj ↦ mul_eigenvectorUnitary_eq_zero_of_eigenvalue_eq_zero hZ.1 hB hdj
  let B₁ : Matrix m n₁ ℝ := M.submatrix id ι
  have hTerm1 : B * symmPseudoInv Z hZ.1 * Bᵀ = B₁ * D₁⁻¹ * B₁ᵀ :=
    mul_symmPseudoInv_transpose_eq_submatrix hZ B
  have hTerm2 : B * P * Bᵀ = B₁ * P₁₁ * B₁ᵀ := by
    have hM2 : B * P * Bᵀ = M * P' * Mᵀ := by
      have hBPU : B * P * Bᵀ = (B * (U * Uᵀ)) * P * ((U * Uᵀ) * Bᵀ) := by
        rw [hUUT, Matrix.mul_one, Matrix.one_mul]
      rw [hBPU]
      simp only [M, P', Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hM2]
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
      id_eq, B₁, P₁₁, ι]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun k : n ↦ 0 < d k)]
    have hzero1 :
        (∑ k : {k : n // ¬ 0 < d k}, (∑ j : n, M a j * P' j k.1) * M b k.1) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hdk0 : d k.1 = 0 := le_antisymm (not_lt.mp k.2) (hd_nonneg k.1)
      simp [hMzero b k.1 hdk0]
    rw [hzero1, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j : n ↦ 0 < d j)]
    have hzero2 : (∑ j : {j : n // ¬ 0 < d j}, M a j.1 * P' j.1 k.1) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hdj0 : d j.1 = 0 := le_antisymm (not_lt.mp j.2) (hd_nonneg j.1)
      simp [hMzero a j.1 hdj0]
    rw [hzero2, add_zero]
  have hconj : B * symmPseudoInv Z hZ.1 * Bᵀ - B * P * Bᵀ = B₁ * (D₁⁻¹ - P₁₁) * B₁ᵀ := by
    rw [hTerm1, hTerm2]
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hconj]
  exact posSemidef_mul_mul_transpose_same hDom₁₁ B₁

end YoungLyapunov

/-! ### Trace Monotonicity and Log-Det Majorization -/

section TraceAndLogDet

/-- Trace is monotone in the Loewner order: if `(B - A).PosSemidef`, then `A.trace ≤ B.trace`. -/
theorem trace_le_of_posSemidef_sub {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (h : (B - A).PosSemidef) : A.trace ≤ B.trace := by
  have htr : 0 ≤ (B - A).trace := h.trace_nonneg
  rwa [Matrix.trace_sub, sub_nonneg] at htr

/-- Congruence preserves Loewner trace monotonicity: if `(B - A).PosSemidef`, then
`(M * A * Mᵀ).trace ≤ (M * B * Mᵀ).trace` for any matrix `M`. -/
theorem trace_conj_le_of_posSemidef_sub {m n : Type*} [Fintype m] [Fintype n]
    {A B : Matrix n n ℝ} (h : (B - A).PosSemidef) (M : Matrix m n ℝ) :
    (M * A * Mᵀ).trace ≤ (M * B * Mᵀ).trace := by
  refine trace_le_of_posSemidef_sub ?_
  have hconj : M * B * Mᵀ - M * A * Mᵀ = M * (B - A) * Mᴴ := by
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hconj]
  exact h.mul_mul_conjTranspose_same M

/-- The diagonal reweighting matrix `Matrix.diagonal (fun i ↦ (s i + ε)⁻¹)` used in iterative
reweighted precision minimization. -/
noncomputable def reweightedPrecisionDiag {ι : Type*} [DecidableEq ι]
    (s : ι → ℝ) (ε : ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i ↦ (s i + ε)⁻¹)

/-- Definitional unfolding of `reweightedPrecisionDiag`. -/
theorem reweightedPrecisionDiag_def {ι : Type*} [DecidableEq ι] (s : ι → ℝ) (ε : ℝ) :
    reweightedPrecisionDiag s ε = Matrix.diagonal (fun i ↦ (s i + ε)⁻¹) :=
  rfl

/-- Entry `(i, j)` of `reweightedPrecisionDiag s ε`. -/
@[simp, grind =]
theorem reweightedPrecisionDiag_apply {ι : Type*} [DecidableEq ι]
    (s : ι → ℝ) (ε : ℝ) (i j : ι) :
    reweightedPrecisionDiag s ε i j = if i = j then (s i + ε)⁻¹ else 0 := by
  simp [reweightedPrecisionDiag, Matrix.diagonal_apply]

/-- For nonnegative precisions `s` and `ε > 0`, `reweightedPrecisionDiag s ε` is positive
definite. -/
theorem posDef_reweightedPrecisionDiag {ι : Type*} [DecidableEq ι]
    {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) {ε : ℝ} (hε : 0 < ε) :
    (reweightedPrecisionDiag s ε).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ inv_pos.mpr (add_pos_of_nonneg_of_pos (hs i) hε)

/-- Concave tangent majorization bound for the log-det surrogate `∑ i, Real.log (s i + ε)`:
for nonnegative `s, s'` and `ε > 0`,
`∑ i, Real.log (s' i + ε) ≤ ∑ i, Real.log (s i + ε) +`
`(reweightedPrecisionDiag s ε * (Matrix.diagonal s' - Matrix.diagonal s)).trace`. -/
theorem sum_log_add_le_add_trace_reweighted {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s s' : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, 0 ≤ s' i) {ε : ℝ} (hε : 0 < ε) :
    ∑ i, Real.log (s' i + ε) ≤ ∑ i, Real.log (s i + ε) +
      (reweightedPrecisionDiag s ε * (Matrix.diagonal s' - Matrix.diagonal s)).trace := by
  have htr : (reweightedPrecisionDiag s ε * (Matrix.diagonal s' - Matrix.diagonal s)).trace =
      ∑ i, (s i + ε)⁻¹ * (s' i - s i) := by
    simp [Matrix.trace, reweightedPrecisionDiag]
  rw [htr, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have ha : 0 < s i + ε := add_pos_of_nonneg_of_pos (hs i) hε
  have hb : 0 < s' i + ε := add_pos_of_nonneg_of_pos (hs' i) hε
  have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hlog
  have hlin : (s' i + ε) / (s i + ε) - 1 = (s i + ε)⁻¹ * (s' i - s i) := by
    have ha0 : s i + ε ≠ 0 := ha.ne'
    field_simp
    ring
  linarith

end TraceAndLogDet

end Papers.arxiv_2106_06906

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Sebek, "Computing Left Eigenvalues
   of Quaternion Matrices", arXiv:2603.00018, https://arxiv.org/abs/2603.00018. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Quaternion.ComplexAdjoint
public import PaperLib.LinearAlgebra.Quaternion.RealEmbedding
import PaperLib.LinearAlgebra.Quaternion.MatrixNorms
import TauCeti.Analysis.Quaternion.UnitaryMatrix

/-!
# Quaternionic Vectors, Matrices, Real Embedding, and Complex Adjoint

This module formalizes the foundational quaternionic linear algebra, real $4 \times 4$-block
embedding, and complex $2 \times 2$-block adjoint embedding for Sebek's paper on computing left
eigenvalues of quaternion matrices (`arXiv:2603.00018`), under standard Lean axioms.

Column spaces $\mathbb{H}^n$ carry the right $\mathbb{H}$-module structure (`ℍ[ℝ]ᵐᵒᵖ`) under
which matrix-vector multiplication $x \mapsto A x$ is right-linear, while componentwise left
scalar multiplication $\lambda x$ governs the left-eigenvalue problem. We develop the standard
right inner product, Euclidean vector norm, right kernel, right range, equality of column right
rank and row left rank, rank-nullity over $\mathbb{H}$, the real coordinate map $\mathrm{vec}$
and left-multiplication representation $L(q)$, the real matrix embedding $\rho(A)$ with its
factor-of-$4$ kernel and rank identities, and the complex adjoint embedding $\chi(A)$ together
with the complex-slice transport of the Newton correction equation.

## Main declarations

* `Papers.arxiv_2603_00018.rightMulVecLin`, `Papers.arxiv_2603_00018.quatInner`,
  `Papers.arxiv_2603_00018.quatVecNorm`, `Papers.arxiv_2603_00018.rightKer`,
  `Papers.arxiv_2603_00018.rightRange`, `Papers.arxiv_2603_00018.colRightRank`,
  `Papers.arxiv_2603_00018.rowLeftRank`: right-linear matrix action, right inner product,
  Euclidean $\ell^2$ norm, right null space, right range, column right rank, and row left rank,
  with `Papers.arxiv_2603_00018.colRightRank_eq_rowLeftRank` and
  `Papers.arxiv_2603_00018.finrank_rightKer_eq_card_sub_colRightRank`.
* `Papers.arxiv_2603_00018.quatCoordEquiv`, `Papers.arxiv_2603_00018.quatToVec4`,
  `Papers.arxiv_2603_00018.rvecEquiv`, `Papers.arxiv_2603_00018.leftMulReal`,
  `Papers.arxiv_2603_00018.leftMulRealAlgHom`: real coordinate maps and $4 \times 4$ real
  left-multiplication matrix $L(q)$ with `Papers.arxiv_2603_00018.leftMulReal_eq_matrix` and
  `Papers.arxiv_2603_00018.quatToVec4_mul`.
* `Papers.arxiv_2603_00018.realEmbed`, `Papers.arxiv_2603_00018.realEmbedAlgHom`: real block
  embedding $\rho(A)$ with `Papers.arxiv_2603_00018.rvec_mulVec`,
  `Papers.arxiv_2603_00018.isUnit_iff_isUnit_realEmbed`,
  `Papers.arxiv_2603_00018.image_rvec_rightKer`,
  `Papers.arxiv_2603_00018.finrank_ker_realEmbed`, and
  `Papers.arxiv_2603_00018.rank_realEmbed_and_finrank_ker`.
* `Papers.arxiv_2603_00018.complexAdjoint`, `Papers.arxiv_2603_00018.complexVecEquiv`:
  complex adjoint embedding $\chi(A)$ and slice coordinate map $\phi$ with
  `Papers.arxiv_2603_00018.complexVecEquiv_mulVec`,
  `Papers.arxiv_2603_00018.mulVec_eq_iff_complexAdjoint`,
  `Papers.arxiv_2603_00018.isUnit_iff_isUnit_complexAdjoint`,
  `Papers.arxiv_2603_00018.newtonCore_iff_complexAdjoint`,
  `Papers.arxiv_2603_00018.complexVecEquiv_leftSmul_inl`, and
  `Papers.arxiv_2603_00018.complexVecEquiv_leftSmul_inr`.

## Source correspondence

* `main.tex` (`arXiv:2603.00018`):
  - Section 2.2:
    `rightMulVecLin`, `quatInner`, `quatVecNorm`, `quatInner_self_eq_norm_sq`, `rightKer`,
    `rightRange`, `colRightRank`, `rowLeftRank`, `rightRange_eq_span_col`,
    `colRightRank_eq_rowLeftRank`, `finrank_rightKer_add_colRightRank`,
    `finrank_rightKer_eq_card_sub_colRightRank`, `finrank_rightKer_eq_card_sub_rowLeftRank`.
  - Section 2.3:
    `quatCoordEquiv`, `quatToVec4`, `rvecEquiv`, `norm_toLp_rvec`, `leftMulReal`,
    `leftMulReal_eq_matrix`, `quatToVec4_mul`, `leftMulReal_add`, `leftMulReal_mul`,
    `leftMulReal_one`, `leftMulReal_smul`, `leftMulRealAlgHom`, `realEmbed`, `realEmbed_block`,
    `rvec_mulVec`, `realEmbed_add`, `realEmbed_mul`, `realEmbed_smul_one`,
    `isUnit_iff_isUnit_realEmbed`, `image_rvec_rightKer`, `finrank_ker_realEmbed`,
    `rank_realEmbed_and_finrank_ker`.
  - Appendix A:
    `complexAdjoint`, `complexVecEquiv`, `complexAdjoint_add`, `complexAdjoint_mul`,
    `complexAdjoint_conjTranspose`, `complexVecEquiv_mulVec`, `mulVec_eq_iff_complexAdjoint`,
    `isUnit_iff_isUnit_complexAdjoint`, `newtonCore_iff_complexAdjoint`,
    `complexVecEquiv_leftSmul_inl`, `complexVecEquiv_leftSmul_inr`,
    `leftSmulComplexVecLin`, `exists_not_complexLinear_leftSmulComplexVec`.

## Formalization Notes

None.
-/

public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2603_00018

/-! ### Quaternionic column spaces, right inner product, and rank-nullity -/

section QuaternionMatrices

variable {m n p : Type*}

/-- Matrix-vector multiplication over $\mathbb{H}$ commutes with right scalar multiplication:
$A(x q) = (A x) q$. -/
theorem mulVec_op_smul [Fintype n] (A : Matrix m n ℍ[ℝ]) (q : ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    A *ᵥ (MulOpposite.op q • x) = MulOpposite.op q • (A *ᵥ x) := by
  funext i
  simp [Matrix.mulVec, dotProduct, MulOpposite.smul_eq_mul_unop, Finset.sum_mul, mul_assoc]

/-- Right $\mathbb{H}$-linear map $(n \to \mathbb{H}) \to_{\mathbb{H}^{\mathrm{op}}}
(m \to \mathbb{H})$ induced by left matrix-vector multiplication $x \mapsto A x$. -/
def rightMulVecLin [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    (n → ℍ[ℝ]) →ₗ[ℍ[ℝ]ᵐᵒᵖ] (m → ℍ[ℝ]) where
  toFun := A.mulVec
  map_add' := A.mulVec_add
  map_smul' r x := mulVec_op_smul A r.unop x

theorem rightMulVecLin_def [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    ⇑(rightMulVecLin A) = A.mulVec := (rfl)

@[simp, grind =] theorem rightMulVecLin_apply [Fintype n] (A : Matrix m n ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    rightMulVecLin A x = A *ᵥ x := (rfl)

/-- Standard right inner product $\langle x, y \rangle = x^* y \in \mathbb{H}$ on
$\mathbb{H}^n$. -/
def quatInner [Fintype n] (x y : n → ℍ[ℝ]) : ℍ[ℝ] := star x ⬝ᵥ y

theorem quatInner_def [Fintype n] (x y : n → ℍ[ℝ]) : quatInner x y = star x ⬝ᵥ y := (rfl)

@[simp, grind =] theorem quatInner_zero_left [Fintype n] (y : n → ℍ[ℝ]) : quatInner 0 y = 0 := by
  simp [quatInner]
@[simp, grind =] theorem quatInner_zero_right [Fintype n] (x : n → ℍ[ℝ]) : quatInner x 0 = 0 := by
  simp [quatInner]
@[simp, grind =] theorem quatInner_add_left [Fintype n] (x₁ x₂ y : n → ℍ[ℝ]) :
    quatInner (x₁ + x₂) y = quatInner x₁ y + quatInner x₂ y := by simp [quatInner, add_dotProduct]
@[simp, grind =] theorem quatInner_add_right [Fintype n] (x y₁ y₂ : n → ℍ[ℝ]) :
    quatInner x (y₁ + y₂) = quatInner x y₁ + quatInner x y₂ := by simp [quatInner, dotProduct_add]
@[simp, grind =] theorem quatInner_op_smul_right [Fintype n] (x y : n → ℍ[ℝ]) (q : ℍ[ℝ]) :
    quatInner x (MulOpposite.op q • y) = quatInner x y * q := by
  simp [quatInner, dotProduct, MulOpposite.smul_eq_mul_unop, Finset.sum_mul, mul_assoc]
@[simp, grind =] theorem quatInner_op_smul_left [Fintype n] (x y : n → ℍ[ℝ]) (q : ℍ[ℝ]) :
    quatInner (MulOpposite.op q • x) y = star q * quatInner x y := by
  simp [quatInner, dotProduct, MulOpposite.smul_eq_mul_unop, Finset.mul_sum, mul_assoc]
@[simp, grind =] theorem star_quatInner [Fintype n] (x y : n → ℍ[ℝ]) :
    star (quatInner x y) = quatInner y x := by simp [quatInner, dotProduct]

/-- Euclidean $\ell^2$ norm $\|x\|_2$ on $\mathbb{H}^n$. -/
noncomputable def quatVecNorm [Fintype n] (x : n → ℍ[ℝ]) : ℝ := ‖WithLp.toLp 2 x‖

theorem quatVecNorm_def [Fintype n] (x : n → ℍ[ℝ]) : quatVecNorm x = ‖WithLp.toLp 2 x‖ := (rfl)

theorem quatVecNorm_nonneg [Fintype n] (x : n → ℍ[ℝ]) : 0 ≤ quatVecNorm x := norm_nonneg _

theorem quatVecNorm_sq [Fintype n] (x : n → ℍ[ℝ]) :
    quatVecNorm x ^ 2 = ∑ k : n, ‖x k‖ ^ 2 := by
  rw [quatVecNorm, PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

@[simp, grind =] theorem quatVecNorm_zero [Fintype n] : quatVecNorm (0 : n → ℍ[ℝ]) = 0 := by
  simp [quatVecNorm]
@[simp, grind =] theorem quatVecNorm_neg [Fintype n] (x : n → ℍ[ℝ]) :
    quatVecNorm (-x) = quatVecNorm x := by
  rw [quatVecNorm, WithLp.toLp_neg, norm_neg, ← quatVecNorm]
@[simp, grind =] theorem quatVecNorm_eq_zero_iff [Fintype n] {x : n → ℍ[ℝ]} :
    quatVecNorm x = 0 ↔ x = 0 := by rw [quatVecNorm, norm_eq_zero, WithLp.toLp_eq_zero]

@[simp, grind =]
theorem quatVecNorm_op_smul [Fintype n] (q : ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    quatVecNorm (MulOpposite.op q • x) = quatVecNorm x * ‖q‖ := by
  refine (sq_eq_sq₀ (quatVecNorm_nonneg _)
    (mul_nonneg (quatVecNorm_nonneg x) (norm_nonneg q))).mp ?_
  rw [quatVecNorm_sq, mul_pow, quatVecNorm_sq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [MulOpposite.smul_eq_mul_unop, mul_pow]

@[simp, grind =]
theorem quatVecNorm_left_smul [Fintype n] (q : ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    quatVecNorm (q • x) = ‖q‖ * quatVecNorm x := by
  refine (sq_eq_sq₀ (quatVecNorm_nonneg _)
    (mul_nonneg (norm_nonneg q) (quatVecNorm_nonneg x))).mp ?_
  rw [quatVecNorm_sq, mul_pow, quatVecNorm_sq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_pow]

/-- The self-inner product $\langle x, x \rangle = x^* x$ equals the real scalar
$\|x\|_2^2 \in \mathbb{R}_{\ge 0}$ embedded in $\mathbb{H}$. -/
@[simp, grind =]
theorem quatInner_self_eq_norm_sq [Fintype n] (x : n → ℍ[ℝ]) :
    quatInner x x = ((quatVecNorm x ^ 2 : ℝ) : ℍ[ℝ]) := by
  simpa [quatInner, quatVecNorm] using TauCeti.star_dotProduct_self_ofLp (WithLp.toLp 2 x)

/-- Real part of the self-inner product: $\mathrm{Re}\langle x, x \rangle = \|x\|_2^2$. -/
@[grind =]
theorem re_quatInner_self [Fintype n] (x : n → ℍ[ℝ]) :
    (quatInner x x).re = quatVecNorm x ^ 2 := by
  rw [quatInner_self_eq_norm_sq, Quaternion.re_coe]

/-- Right null space $\ker(A) = \{x \in \mathbb{H}^n : A x = 0\}$ as a right
$\mathbb{H}$-submodule of $\mathbb{H}^n$. -/
def rightKer [Fintype n] (A : Matrix m n ℍ[ℝ]) : Submodule ℍ[ℝ]ᵐᵒᵖ (n → ℍ[ℝ]) :=
  LinearMap.ker (rightMulVecLin A)

theorem rightKer_def [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    rightKer A = LinearMap.ker (rightMulVecLin A) := (rfl)

@[simp, grind =] theorem mem_rightKer_iff [Fintype n] {A : Matrix m n ℍ[ℝ]} {x : n → ℍ[ℝ]} :
    x ∈ rightKer A ↔ A *ᵥ x = 0 := Iff.rfl

theorem rightKer_eq_bot_iff [Fintype n] {A : Matrix m n ℍ[ℝ]} :
    rightKer A = ⊥ ↔ ∀ x : n → ℍ[ℝ], A *ᵥ x = 0 → x = 0 := Submodule.eq_bot_iff _

theorem rightKer_ne_bot_iff [Fintype n] {A : Matrix m n ℍ[ℝ]} :
    rightKer A ≠ ⊥ ↔ ∃ x : n → ℍ[ℝ], x ≠ 0 ∧ A *ᵥ x = 0 := by
  rw [Submodule.ne_bot_iff]
  exact ⟨fun ⟨x, hx0, hx⟩ ↦ ⟨x, hx, hx0⟩, fun ⟨x, hx, hx0⟩ ↦ ⟨x, hx0, hx⟩⟩

/-- Right range $\mathrm{range}(A) = \{A x : x \in \mathbb{H}^n\}$ as a right
$\mathbb{H}$-submodule of $\mathbb{H}^m$. -/
def rightRange [Fintype n] (A : Matrix m n ℍ[ℝ]) : Submodule ℍ[ℝ]ᵐᵒᵖ (m → ℍ[ℝ]) :=
  LinearMap.range (rightMulVecLin A)

theorem rightRange_def [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    rightRange A = LinearMap.range (rightMulVecLin A) := (rfl)

@[simp, grind =] theorem mem_rightRange_iff [Fintype n] {A : Matrix m n ℍ[ℝ]} {y : m → ℍ[ℝ]} :
    y ∈ rightRange A ↔ ∃ x : n → ℍ[ℝ], A *ᵥ x = y := Iff.rfl

/-- Column right rank $\mathrm{rank}_{\mathrm{col,right}}(A)$, the right-quaternionic dimension
of the right span of the columns of $A$. -/
noncomputable def colRightRank (A : Matrix m n ℍ[ℝ]) : ℕ :=
  Module.finrank ℍ[ℝ]ᵐᵒᵖ (Submodule.span ℍ[ℝ]ᵐᵒᵖ (Set.range A.col))

theorem colRightRank_def (A : Matrix m n ℍ[ℝ]) :
    colRightRank A = Module.finrank ℍ[ℝ]ᵐᵒᵖ (Submodule.span ℍ[ℝ]ᵐᵒᵖ (Set.range A.col)) := (rfl)

/-- Row left rank $\mathrm{rank}_{\mathrm{row,left}}(A)$, the left-quaternionic dimension of the
left span of the rows of $A$. -/
noncomputable def rowLeftRank (A : Matrix m n ℍ[ℝ]) : ℕ :=
  Module.finrank ℍ[ℝ] (Submodule.span ℍ[ℝ] (Set.range A.row))

theorem rowLeftRank_def (A : Matrix m n ℍ[ℝ]) :
    rowLeftRank A = Module.finrank ℍ[ℝ] (Submodule.span ℍ[ℝ] (Set.range A.row)) := (rfl)

/-- The right range of $A$ coincides with the right $\mathbb{H}$-span of the columns of $A$. -/
theorem rightRange_eq_span_col [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    rightRange A = Submodule.span ℍ[ℝ]ᵐᵒᵖ (Set.range A.col) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have hdecomp : A *ᵥ x = ∑ j : n, MulOpposite.op (x j) • A.col j := by
      funext i
      simp [Matrix.mulVec, dotProduct, Matrix.col_apply, MulOpposite.smul_eq_mul_unop]
    change A *ᵥ x ∈ _
    rw [hdecomp]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    classical
    refine ⟨Pi.single j 1, ?_⟩
    funext i
    simp [Matrix.mulVec_single, Matrix.col_apply]

theorem finrank_rightRange [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    Module.finrank ℍ[ℝ]ᵐᵒᵖ (rightRange A) = colRightRank A := by
  rw [rightRange_eq_span_col, colRightRank]

private theorem finrank_real_quaternion : Module.finrank ℝ ℍ[ℝ] = 4 :=
  QuaternionAlgebra.finrank_eq_four (-1 : ℝ) 0 (-1)

private theorem finrank_real_quaternion_op : Module.finrank ℝ ℍ[ℝ]ᵐᵒᵖ = 4 := by
  rw [← (MulOpposite.opLinearEquiv ℝ : ℍ[ℝ] ≃ₗ[ℝ] ℍ[ℝ]ᵐᵒᵖ).finrank_eq]
  exact finrank_real_quaternion

private def opPiLinearEquiv (n : Type*) : (n → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (n → ℍ[ℝ]ᵐᵒᵖ) where
  toFun x k := MulOpposite.op (x k)
  map_add' x y := by funext k; simp
  map_smul' r x := by
    funext k
    rw [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.op_mul, MulOpposite.op_unop,
      RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
  invFun y k := MulOpposite.unop (y k)
  left_inv x := by funext k; simp
  right_inv y := by funext k; simp

private def starPiLinearEquiv (n : Type*) : (n → ℍ[ℝ]) ≃ₗ[ℝ] (n → ℍ[ℝ]) where
  toFun := star
  map_add' := star_add
  map_smul' r x := by funext j; simp
  invFun := star
  left_inv := star_star
  right_inv := star_star

private theorem map_starPi_rowSpan (A : Matrix m n ℍ[ℝ]) :
    Submodule.map (starPiLinearEquiv n).toLinearMap
      ((Submodule.span ℍ[ℝ] (Set.range A.row)).restrictScalars ℝ) =
      (Submodule.span ℍ[ℝ]ᵐᵒᵖ (Set.range Aᴴ.col)).restrictScalars ℝ := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    change star v ∈ Submodule.span ℍ[ℝ]ᵐᵒᵖ (Set.range Aᴴ.col)
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      refine Submodule.subset_span ⟨i, ?_⟩
      funext j; simp [Matrix.col_apply, Matrix.row_apply, Matrix.conjTranspose_apply]
    | zero => simp
    | add x y _ _ ihx ihy => rw [star_add]; exact Submodule.add_mem _ ihx ihy
    | smul q x _ ihx =>
      have hsmul : star (q • x) = MulOpposite.op (star q) • star x := by
        funext j; simp [MulOpposite.smul_eq_mul_unop]
      rw [hsmul]; exact Submodule.smul_mem _ _ ihx
  · intro w hw
    refine ⟨star w, ?_, star_star w⟩
    suffices ∀ u ∈ Submodule.span ℍ[ℝ]ᵐᵒᵖ (Set.range Aᴴ.col),
        star u ∈ Submodule.span ℍ[ℝ] (Set.range A.row) from this w hw
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      refine Submodule.subset_span ⟨i, ?_⟩
      funext j; simp [Matrix.col_apply, Matrix.row_apply, Matrix.conjTranspose_apply]
    | zero => simp
    | add x y _ _ ihx ihy => rw [star_add]; exact Submodule.add_mem _ ihx ihy
    | smul q x _ ihx =>
      have hsmul : star (q • x) = star q.unop • star x := by
        funext j; simp [MulOpposite.smul_eq_mul_unop]
      rw [hsmul]; exact Submodule.smul_mem _ _ ihx

/-- The column right rank and row left rank of any finite quaternionic matrix coincide. -/
theorem colRightRank_eq_rowLeftRank [Finite m] [Finite n] (A : Matrix m n ℍ[ℝ]) :
    colRightRank A = rowLeftRank A := by
  cases nonempty_fintype m
  cases nonempty_fintype n
  have hcol : A.quatToReal.rank = 4 * colRightRank A := Matrix.rank_quatToReal A
  have hconj : Aᴴ.quatToReal.rank = 4 * colRightRank Aᴴ := Matrix.rank_quatToReal Aᴴ
  have htr : Aᴴ.quatToReal.rank = A.quatToReal.rank := by
    rw [Matrix.quatToReal_conjTranspose, Matrix.rank_transpose]
  have hrow_real :
      4 * rowLeftRank A =
        Module.finrank ℝ ((Submodule.span ℍ[ℝ] (Set.range A.row)).restrictScalars ℝ) := by
    rw [← finrank_real_quaternion, rowLeftRank]
    exact Module.finrank_mul_finrank ℝ ℍ[ℝ] (Submodule.span ℍ[ℝ] (Set.range A.row))
  have hconj_real :
      4 * colRightRank Aᴴ =
        Module.finrank ℝ ((Submodule.span ℍ[ℝ]ᵐᵒᵖ (Set.range Aᴴ.col)).restrictScalars ℝ) := by
    rw [← finrank_real_quaternion_op, colRightRank]
    exact Module.finrank_mul_finrank ℝ ℍ[ℝ]ᵐᵒᵖ (Submodule.span ℍ[ℝ]ᵐᵒᵖ (Set.range Aᴴ.col))
  have hmap_finrank :
      Module.finrank ℝ ((Submodule.span ℍ[ℝ] (Set.range A.row)).restrictScalars ℝ) =
        Module.finrank ℝ ((Submodule.span ℍ[ℝ]ᵐᵒᵖ (Set.range Aᴴ.col)).restrictScalars ℝ) := by
    rw [← map_starPi_rowSpan A, (starPiLinearEquiv n).finrank_map_eq]
  omega

/-- Rank-nullity over $\mathbb{H}$: the right nullity plus the column right rank equals the
number of columns. -/
theorem finrank_rightKer_add_colRightRank [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    Module.finrank ℍ[ℝ]ᵐᵒᵖ (rightKer A) + colRightRank A = Fintype.card n := by
  have hfin : Module.Finite ℍ[ℝ]ᵐᵒᵖ (n → ℍ[ℝ]) :=
    Module.Finite.equiv (opPiLinearEquiv n).symm
  have h := LinearMap.finrank_range_add_finrank_ker (rightMulVecLin A)
  have hpi : Module.finrank ℍ[ℝ]ᵐᵒᵖ (n → ℍ[ℝ]) = Fintype.card n := by
    rw [(opPiLinearEquiv n).finrank_eq, Module.finrank_pi]
  rw [← rightRange_def, finrank_rightRange, ← rightKer_def, hpi, add_comm] at h
  exact h

theorem colRightRank_le_card [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    colRightRank A ≤ Fintype.card n := by
  have h := finrank_rightKer_add_colRightRank A; omega

/-- Subtraction form of rank-nullity over $\mathbb{H}$:
$\dim_{\mathbb{H}^{\mathrm{op}}} \ker(A) = |n| - \mathrm{rank}_{\mathrm{col,right}}(A)$. -/
theorem finrank_rightKer_eq_card_sub_colRightRank [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    Module.finrank ℍ[ℝ]ᵐᵒᵖ (rightKer A) = Fintype.card n - colRightRank A := by
  have h := finrank_rightKer_add_colRightRank A; omega

theorem finrank_rightKer_add_rowLeftRank [Finite m] [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    Module.finrank ℍ[ℝ]ᵐᵒᵖ (rightKer A) + rowLeftRank A = Fintype.card n := by
  rw [← colRightRank_eq_rowLeftRank A, finrank_rightKer_add_colRightRank]

theorem finrank_rightKer_eq_card_sub_rowLeftRank [Finite m] [Fintype n]
    (A : Matrix m n ℍ[ℝ]) :
    Module.finrank ℍ[ℝ]ᵐᵒᵖ (rightKer A) = Fintype.card n - rowLeftRank A := by
  rw [← colRightRank_eq_rowLeftRank A, finrank_rightKer_eq_card_sub_colRightRank]

end QuaternionMatrices

/-! ### Real coordinate maps, left-multiplication matrix $L(q)$, and block embedding $\rho(A)$ -/

section RealEmbedding

variable {m n p : Type*}

/-- Isometric real coordinate identification $\mathbb{H} \simeq \mathbb{R}^4$ onto
`EuclideanSpace ℝ (Fin 4)` along $(1, \mathbf{i}, \mathbf{j}, \mathbf{k})$. -/
def quatCoordEquiv : ℍ[ℝ] ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  Quaternion.linearIsometryEquivTuple

theorem quatCoordEquiv_def : quatCoordEquiv = Quaternion.linearIsometryEquivTuple := (rfl)

/-- Norm preservation for the four-coordinate isometric equivalence on $\mathbb{H}$. -/
@[grind =]
theorem norm_quatCoordEquiv (q : ℍ[ℝ]) : ‖quatCoordEquiv q‖ = ‖q‖ :=
  quatCoordEquiv.norm_map q

/-- Real-linear coordinate isomorphism $\mathrm{vec} : \mathbb{H} \simeq_{\mathbb{R}}
(\mathrm{Fin}\,4 \to \mathbb{R})$ sending $a + b\mathbf{i} + c\mathbf{j} + d\mathbf{k}$ to
$(a, b, c, d)$. -/
def quatToVec4 : ℍ[ℝ] ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)

theorem quatToVec4_def : quatToVec4 = QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1) := (rfl)
theorem quatToVec4_eq_equivTuple (q : ℍ[ℝ]) : quatToVec4 q = Quaternion.equivTuple ℝ q := (rfl)

@[simp, grind =] theorem quatToVec4_apply_zero (q : ℍ[ℝ]) : quatToVec4 q 0 = q.re := (rfl)
@[simp, grind =] theorem quatToVec4_apply_one (q : ℍ[ℝ]) : quatToVec4 q 1 = q.imI := (rfl)
@[simp, grind =] theorem quatToVec4_apply_two (q : ℍ[ℝ]) : quatToVec4 q 2 = q.imJ := (rfl)
@[simp, grind =] theorem quatToVec4_apply_three (q : ℍ[ℝ]) : quatToVec4 q 3 = q.imK := (rfl)
@[simp, grind =] theorem quatToVec4_symm_apply (v : Fin 4 → ℝ) :
    quatToVec4.symm v = ⟨v 0, v 1, v 2, v 3⟩ := (rfl)

/-- Real coordinate isomorphism $\mathrm{vec} : \mathbb{H}^n \simeq_{\mathbb{R}}
(\mathrm{Fin}\,4 \times n \to \mathbb{R})$ expanding each quaternion entry into four real
coordinates. -/
def rvecEquiv (n : Type*) : (n → ℍ[ℝ]) ≃ₗ[ℝ] (Fin 4 × n → ℝ) :=
  Quaternion.vecToRealLinearEquiv ℝ n

theorem rvecEquiv_def (n : Type*) : rvecEquiv n = Quaternion.vecToRealLinearEquiv ℝ n := (rfl)

theorem rvecEquiv_eq_vecToReal (x : n → ℍ[ℝ]) : rvecEquiv n x = Quaternion.vecToReal x := by
  rw [rvecEquiv, Quaternion.vecToRealLinearEquiv_apply]

@[simp, grind =] theorem rvecEquiv_apply_zero (x : n → ℍ[ℝ]) (k : n) :
    rvecEquiv n x (0, k) = (x k).re := by
  rw [rvecEquiv_eq_vecToReal, Quaternion.vecToReal_apply_zero]
@[simp, grind =] theorem rvecEquiv_apply_one (x : n → ℍ[ℝ]) (k : n) :
    rvecEquiv n x (1, k) = (x k).imI := by
  rw [rvecEquiv_eq_vecToReal, Quaternion.vecToReal_apply_one]
@[simp, grind =] theorem rvecEquiv_apply_two (x : n → ℍ[ℝ]) (k : n) :
    rvecEquiv n x (2, k) = (x k).imJ := by
  rw [rvecEquiv_eq_vecToReal, Quaternion.vecToReal_apply_two]
@[simp, grind =] theorem rvecEquiv_apply_three (x : n → ℍ[ℝ]) (k : n) :
    rvecEquiv n x (3, k) = (x k).imK := by
  rw [rvecEquiv_eq_vecToReal, Quaternion.vecToReal_apply_three]
@[simp, grind =] theorem rvecEquiv_symm_apply (v : Fin 4 × n → ℝ) (k : n) :
    (rvecEquiv n).symm v k = ⟨v (0, k), v (1, k), v (2, k), v (3, k)⟩ := by
  rw [rvecEquiv, Quaternion.vecToRealLinearEquiv_symm_apply]

/-- The real coordinate map $\mathrm{vec}$ preserves Euclidean $\ell^2$ norms. -/
@[simp, grind =]
theorem norm_toLp_rvec [Fintype n] (x : n → ℍ[ℝ]) :
    ‖WithLp.toLp 2 (rvecEquiv n x)‖ = quatVecNorm x := by
  rw [rvecEquiv_eq_vecToReal, quatVecNorm, Quaternion.norm_toLp_vecToReal]

/-- Real $4 \times 4$ left-multiplication matrix $L(q)$ representing $p \mapsto q p$ in the
standard basis $(1, \mathbf{i}, \mathbf{j}, \mathbf{k})$. -/
noncomputable def leftMulReal (q : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ :=
  Algebra.leftMulMatrix (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)) q

theorem leftMulReal_def (q : ℍ[ℝ]) :
    leftMulReal q = Algebra.leftMulMatrix (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)) q :=
  (rfl)

/-- Explicit $4 \times 4$ real matrix formula for $L(q)$. -/
theorem leftMulReal_eq_matrix (q : ℍ[ℝ]) :
    leftMulReal q =
      !![q.re, -q.imI, -q.imJ, -q.imK;
         q.imI, q.re, -q.imK, q.imJ;
         q.imJ, q.imK, q.re, -q.imI;
         q.imK, -q.imJ, q.imI, q.re] :=
  Algebra.leftMulMatrix_quaternion q

/-- Real coordinate representation of quaternion multiplication:
$\mathrm{vec}(q p) = L(q)\,\mathrm{vec}(p)$. -/
@[simp, grind =]
theorem quatToVec4_mul (q p : ℍ[ℝ]) :
    quatToVec4 (q * p) = leftMulReal q *ᵥ quatToVec4 p := by
  ext i
  rw [leftMulReal_eq_matrix]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

@[simp, grind =] theorem leftMulReal_zero : leftMulReal 0 = 0 := map_zero _
@[simp, grind =] theorem leftMulReal_one : leftMulReal 1 = 1 := map_one _
@[simp, grind =] theorem leftMulReal_add (p q : ℍ[ℝ]) :
    leftMulReal (p + q) = leftMulReal p + leftMulReal q := map_add _ p q
@[simp, grind =] theorem leftMulReal_sub (p q : ℍ[ℝ]) :
    leftMulReal (p - q) = leftMulReal p - leftMulReal q := map_sub _ p q
@[simp, grind =] theorem leftMulReal_neg (q : ℍ[ℝ]) : leftMulReal (-q) = -leftMulReal q :=
  map_neg _ q
@[simp, grind =] theorem leftMulReal_smul (α : ℝ) (q : ℍ[ℝ]) :
    leftMulReal (α • q) = α • leftMulReal q := map_smul _ α q
@[simp, grind =] theorem leftMulReal_mul (p q : ℍ[ℝ]) :
    leftMulReal (p * q) = leftMulReal p * leftMulReal q := map_mul _ p q

@[simp, grind =]
theorem leftMulReal_star (q : ℍ[ℝ]) : leftMulReal (star q) = (leftMulReal q)ᵀ := by
  ext i j; rw [leftMulReal_eq_matrix, leftMulReal_eq_matrix]; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem det_leftMulReal (q : ℍ[ℝ]) : (leftMulReal q).det = Quaternion.normSq q ^ 2 := by
  rw [leftMulReal, ← Algebra.toMatrix_lmul_eq, LinearMap.det_toMatrix, Quaternion.det_mulLeft]

/-- Bundled $\mathbb{R}$-algebra homomorphism $q \mapsto L(q)$ from $\mathbb{H}$ into
$M_4(\mathbb{R})$. -/
noncomputable def leftMulRealAlgHom : ℍ[ℝ] →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ where
  toFun := leftMulReal
  map_one' := leftMulReal_one
  map_mul' := leftMulReal_mul
  map_zero' := leftMulReal_zero
  map_add' := leftMulReal_add
  commutes' α := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, leftMulReal_smul,
      leftMulReal_one]

theorem leftMulRealAlgHom_def : ⇑leftMulRealAlgHom = leftMulReal := (rfl)
@[simp, grind =] theorem leftMulRealAlgHom_apply (q : ℍ[ℝ]) :
    leftMulRealAlgHom q = leftMulReal q := (rfl)

/-- Real $4 \times 4$-block embedding $\rho(A) \in M_{(\mathrm{Fin}\,4 \times m) \times
(\mathrm{Fin}\,4 \times n)}(\mathbb{R})$ of a quaternionic matrix $A \in M_{m \times n}
(\mathbb{H})$. -/
def realEmbed (A : Matrix m n ℍ[ℝ]) : Matrix (Fin 4 × m) (Fin 4 × n) ℝ := A.quatToReal

theorem realEmbed_def (A : Matrix m n ℍ[ℝ]) : realEmbed A = A.quatToReal := (rfl)

/-- Each $(r, s)$ block of $\rho(A)$ is the $4 \times 4$ real left-multiplication matrix
$L(A_{r,s})$. -/
@[simp, grind =]
theorem realEmbed_block (A : Matrix m n ℍ[ℝ]) (a : Fin 4) (r : m) (b : Fin 4) (s : n) :
    realEmbed A (a, r) (b, s) = leftMulReal (A r s) a b :=
  Matrix.quatToReal_apply_eq_leftMulMatrix A a r b s

/-- Matrix-vector intertwining for the real embedding:
$\mathrm{vec}(A x) = \rho(A)\,\mathrm{vec}(x)$. -/
@[simp, grind =]
theorem rvec_mulVec [Fintype n] (A : Matrix m n ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    rvecEquiv m (A *ᵥ x) = realEmbed A *ᵥ rvecEquiv n x := by
  rw [rvecEquiv_eq_vecToReal, rvecEquiv_eq_vecToReal, realEmbed, Matrix.vecToReal_mulVec]

@[simp, grind =] theorem realEmbed_zero : realEmbed (0 : Matrix m n ℍ[ℝ]) = 0 :=
  Matrix.quatToReal_zero
@[simp, grind =] theorem realEmbed_one [DecidableEq n] : realEmbed (1 : Matrix n n ℍ[ℝ]) = 1 :=
  Matrix.quatToReal_one
@[simp, grind =] theorem realEmbed_add (A B : Matrix m n ℍ[ℝ]) :
    realEmbed (A + B) = realEmbed A + realEmbed B := Matrix.quatToReal_add A B
@[simp, grind =] theorem realEmbed_sub (A B : Matrix m n ℍ[ℝ]) :
    realEmbed (A - B) = realEmbed A - realEmbed B := Matrix.quatToReal_sub A B
@[simp, grind =] theorem realEmbed_neg (A : Matrix m n ℍ[ℝ]) : realEmbed (-A) = -realEmbed A :=
  Matrix.quatToReal_neg A
@[simp, grind =] theorem realEmbed_smul (α : ℝ) (A : Matrix m n ℍ[ℝ]) :
    realEmbed (α • A) = α • realEmbed A := Matrix.quatToReal_smul α A
theorem realEmbed_smul_one [DecidableEq n] (α : ℝ) :
    realEmbed (α • (1 : Matrix n n ℍ[ℝ])) = α • 1 := by rw [realEmbed_smul, realEmbed_one]
@[simp, grind =] theorem realEmbed_mul [Fintype n] (A : Matrix m n ℍ[ℝ]) (B : Matrix n p ℍ[ℝ]) :
    realEmbed (A * B) = realEmbed A * realEmbed B := Matrix.quatToReal_mul A B
@[simp, grind =] theorem realEmbed_conjTranspose (A : Matrix m n ℍ[ℝ]) :
    realEmbed Aᴴ = (realEmbed A)ᵀ := Matrix.quatToReal_conjTranspose A
theorem realEmbed_injective : Function.Injective (realEmbed (m := m) (n := n)) :=
  Matrix.quatToReal_injective
@[simp, grind =] theorem realEmbed_inj {A B : Matrix m n ℍ[ℝ]} :
    realEmbed A = realEmbed B ↔ A = B := Matrix.quatToReal_inj
@[simp, grind =] theorem realEmbed_eq_zero_iff {A : Matrix m n ℍ[ℝ]} : realEmbed A = 0 ↔ A = 0 :=
  Matrix.quatToReal_eq_zero_iff

/-- Bundled $\mathbb{R}$-algebra homomorphism $A \mapsto \rho(A)$ on square quaternion
matrices. -/
def realEmbedAlgHom (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix n n ℍ[ℝ] →ₐ[ℝ] Matrix (Fin 4 × n) (Fin 4 × n) ℝ where
  toFun := realEmbed
  map_one' := realEmbed_one
  map_mul' := realEmbed_mul
  map_zero' := realEmbed_zero
  map_add' := realEmbed_add
  commutes' α := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, realEmbed_smul_one]

theorem realEmbedAlgHom_def (n : Type*) [Fintype n] [DecidableEq n] :
    ⇑(realEmbedAlgHom n) = realEmbed := (rfl)
@[simp, grind =] theorem realEmbedAlgHom_apply [Fintype n] [DecidableEq n] (A : Matrix n n ℍ[ℝ]) :
    realEmbedAlgHom n A = realEmbed A := (rfl)

@[simp, grind =] theorem isUnit_realEmbed_iff [Fintype n] [DecidableEq n] {A : Matrix n n ℍ[ℝ]} :
    IsUnit (realEmbed A) ↔ IsUnit A := Matrix.isUnit_quatToReal_iff

/-- A square quaternion matrix $A$ is invertible over $\mathbb{H}$ if and only if $\rho(A)$ is
invertible over $\mathbb{R}$. -/
theorem isUnit_iff_isUnit_realEmbed [Fintype n] [DecidableEq n] {A : Matrix n n ℍ[ℝ]} :
    IsUnit A ↔ IsUnit (realEmbed A) := Matrix.isUnit_quatToReal_iff.symm

/-- Submodule form of the kernel correspondence: the real coordinate map carries the right
kernel of $A$ (restricted to real scalars) isomorphically onto $\ker(\rho(A))$. -/
theorem map_rvec_rightKer [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    Submodule.map (rvecEquiv n).toLinearMap ((rightKer A).restrictScalars ℝ) =
      LinearMap.ker (Matrix.mulVecLin (realEmbed A)) := by
  ext y
  simp only [Submodule.mem_map, Submodule.restrictScalars_mem, mem_rightKer_iff,
    LinearEquiv.coe_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rw [← rvec_mulVec, hx, map_zero]
  · intro hy
    refine ⟨(rvecEquiv n).symm y, ?_, (rvecEquiv n).apply_symm_apply y⟩
    apply (rvecEquiv m).injective
    rw [rvec_mulVec, (rvecEquiv n).apply_symm_apply, hy, map_zero]

/-- Set-level kernel identity $\mathrm{vec}(\ker(A)) = \ker(\rho(A))$. -/
theorem image_rvec_rightKer [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    (rvecEquiv n) '' (rightKer A : Set (n → ℍ[ℝ])) =
      (LinearMap.ker (Matrix.mulVecLin (realEmbed A)) : Set (Fin 4 × n → ℝ)) := by
  ext y
  have h := SetLike.ext_iff.mp (map_rvec_rightKer A) y
  simpa only [Submodule.mem_map, Submodule.restrictScalars_mem, LinearEquiv.coe_coe,
    Set.mem_image, SetLike.mem_coe] using h

/-- Real nullity scaling by four:
$\dim_{\mathbb{R}} \ker(\rho(A)) = 4\,\dim_{\mathbb{H}^{\mathrm{op}}} \ker(A)$. -/
theorem finrank_ker_realEmbed [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (realEmbed A))) =
      4 * Module.finrank ℍ[ℝ]ᵐᵒᵖ (rightKer A) := by
  rw [← map_rvec_rightKer A, (rvecEquiv n).finrank_map_eq]
  change Module.finrank ℝ (rightKer A) = 4 * Module.finrank ℍ[ℝ]ᵐᵒᵖ (rightKer A)
  rw [← Module.finrank_mul_finrank ℝ ℍ[ℝ]ᵐᵒᵖ (rightKer A), finrank_real_quaternion_op]

@[simp, grind =] theorem rank_realEmbed [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    (realEmbed A).rank = 4 * colRightRank A := Matrix.rank_quatToReal A

theorem finrank_ker_realEmbed_eq_four_mul_sub [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (realEmbed A))) =
      4 * (Fintype.card n - colRightRank A) := by
  rw [finrank_ker_realEmbed, finrank_rightKer_eq_card_sub_colRightRank]

/-- Combined rank and nullity factor-of-$4$ identities for $\rho(A)$. -/
theorem rank_realEmbed_and_finrank_ker [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    (realEmbed A).rank = 4 * colRightRank A ∧
      Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (realEmbed A))) =
        4 * (Fintype.card n - colRightRank A) :=
  ⟨rank_realEmbed A, finrank_ker_realEmbed_eq_four_mul_sub A⟩

end RealEmbedding

/-! ### Complex adjoint embedding $\chi(A)$ and complex-slice Newton transport -/

section ComplexEmbedding

variable {m n p : Type*}

/-- Complex $2 \times 2$-block adjoint (symplectic) embedding $\chi(A) \in
M_{(m \oplus m) \times (n \oplus n)}(\mathbb{C})$ associated with the decomposition
$A = X + Y \mathbf{j}$ along $\mathbb{C}_{\mathbf{i}}$. -/
def complexAdjoint (A : Matrix m n ℍ[ℝ]) : Matrix (m ⊕ m) (n ⊕ n) ℂ := A.quatToComplex

theorem complexAdjoint_def (A : Matrix m n ℍ[ℝ]) : complexAdjoint A = A.quatToComplex := (rfl)

theorem complexAdjoint_eq_fromBlocks (A : Matrix m n ℍ[ℝ]) :
    complexAdjoint A =
      Matrix.fromBlocks (A.map Quaternion.cFst) (A.map Quaternion.cSnd)
        (-(A.map (star ∘ Quaternion.cSnd))) (A.map (star ∘ Quaternion.cFst)) :=
  Matrix.quatToComplex_def A

@[simp, grind =] theorem complexAdjoint_inl_inl (A : Matrix m n ℍ[ℝ]) (r : m) (s : n) :
    complexAdjoint A (Sum.inl r) (Sum.inl s) = Quaternion.cFst (A r s) :=
  Matrix.quatToComplex_inl_inl A r s
@[simp, grind =] theorem complexAdjoint_inl_inr (A : Matrix m n ℍ[ℝ]) (r : m) (s : n) :
    complexAdjoint A (Sum.inl r) (Sum.inr s) = Quaternion.cSnd (A r s) :=
  Matrix.quatToComplex_inl_inr A r s
@[simp, grind =] theorem complexAdjoint_inr_inl (A : Matrix m n ℍ[ℝ]) (r : m) (s : n) :
    complexAdjoint A (Sum.inr r) (Sum.inl s) = -star (Quaternion.cSnd (A r s)) :=
  Matrix.quatToComplex_inr_inl A r s
@[simp, grind =] theorem complexAdjoint_inr_inr (A : Matrix m n ℍ[ℝ]) (r : m) (s : n) :
    complexAdjoint A (Sum.inr r) (Sum.inr s) = star (Quaternion.cFst (A r s)) :=
  Matrix.quatToComplex_inr_inr A r s

/-- Real-linear complex-slice coordinate isomorphism $\phi : \mathbb{H}^n \simeq_{\mathbb{R}}
(n \oplus n \to \mathbb{C})$ sending $u + v\mathbf{j}$ to $(u, -\overline{v})$. -/
def complexVecEquiv (n : Type*) : (n → ℍ[ℝ]) ≃ₗ[ℝ] (n ⊕ n → ℂ) := Quaternion.vecToComplex n

theorem complexVecEquiv_def (n : Type*) : complexVecEquiv n = Quaternion.vecToComplex n := (rfl)

@[simp, grind =] theorem complexVecEquiv_apply_inl (x : n → ℍ[ℝ]) (r : n) :
    complexVecEquiv n x (Sum.inl r) = Quaternion.cFst (x r) :=
  Quaternion.vecToComplex_apply_inl x r
@[simp, grind =] theorem complexVecEquiv_apply_inr (x : n → ℍ[ℝ]) (r : n) :
    complexVecEquiv n x (Sum.inr r) = -star (Quaternion.cSnd (x r)) :=
  Quaternion.vecToComplex_apply_inr x r
@[simp, grind =] theorem complexVecEquiv_symm_apply (w : n ⊕ n → ℂ) (r : n) :
    (complexVecEquiv n).symm w r =
      Quaternion.ofComplex (w (Sum.inl r)) -
        Quaternion.ofComplex (star (w (Sum.inr r))) * ⟨0, 0, 1, 0⟩ :=
  Quaternion.vecToComplex_symm_apply w r

@[simp, grind =] theorem complexAdjoint_zero : complexAdjoint (0 : Matrix m n ℍ[ℝ]) = 0 :=
  Matrix.quatToComplex_zero
@[simp, grind =] theorem complexAdjoint_one [DecidableEq n] :
    complexAdjoint (1 : Matrix n n ℍ[ℝ]) = 1 := Matrix.quatToComplex_one
@[simp, grind =] theorem complexAdjoint_add (A B : Matrix m n ℍ[ℝ]) :
    complexAdjoint (A + B) = complexAdjoint A + complexAdjoint B := Matrix.quatToComplex_add A B
@[simp, grind =] theorem complexAdjoint_sub (A B : Matrix m n ℍ[ℝ]) :
    complexAdjoint (A - B) = complexAdjoint A - complexAdjoint B := Matrix.quatToComplex_sub A B
@[simp, grind =] theorem complexAdjoint_neg (A : Matrix m n ℍ[ℝ]) :
    complexAdjoint (-A) = -complexAdjoint A := Matrix.quatToComplex_neg A
@[simp, grind =] theorem complexAdjoint_smul (α : ℝ) (A : Matrix m n ℍ[ℝ]) :
    complexAdjoint (α • A) = α • complexAdjoint A := Matrix.quatToComplex_smul α A
@[simp, grind =] theorem complexAdjoint_mul [Fintype n] (A : Matrix m n ℍ[ℝ])
    (B : Matrix n p ℍ[ℝ]) :
    complexAdjoint (A * B) = complexAdjoint A * complexAdjoint B := Matrix.quatToComplex_mul A B
@[simp, grind =] theorem complexAdjoint_conjTranspose (A : Matrix m n ℍ[ℝ]) :
    complexAdjoint Aᴴ = (complexAdjoint A)ᴴ := Matrix.quatToComplex_conjTranspose A
theorem complexAdjoint_injective : Function.Injective (complexAdjoint (m := m) (n := n)) :=
  Matrix.quatToComplex_injective
@[simp, grind =] theorem complexAdjoint_inj {A B : Matrix m n ℍ[ℝ]} :
    complexAdjoint A = complexAdjoint B ↔ A = B := Matrix.quatToComplex_inj

/-- Intertwining of matrix-vector multiplication under $\phi$ and $\chi$:
$\phi(A x) = \chi(A)\,\phi(x)$. -/
@[simp, grind =]
theorem complexVecEquiv_mulVec [Fintype n] (A : Matrix m n ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    complexVecEquiv m (A *ᵥ x) = complexAdjoint A *ᵥ complexVecEquiv n x :=
  Matrix.vecToComplex_mulVec A x

/-- Equivalence of the quaternionic linear system $A x = b$ with the complex linear system
$\chi(A)\,\phi(x) = \phi(b)$. -/
theorem mulVec_eq_iff_complexAdjoint [Fintype n] (A : Matrix m n ℍ[ℝ]) (x : n → ℍ[ℝ])
    (b : m → ℍ[ℝ]) :
    A *ᵥ x = b ↔ complexAdjoint A *ᵥ complexVecEquiv n x = complexVecEquiv m b := by
  rw [← complexVecEquiv_mulVec, (complexVecEquiv m).injective.eq_iff]

@[simp, grind =] theorem isUnit_complexAdjoint_iff [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ[ℝ]} :
    IsUnit (complexAdjoint A) ↔ IsUnit A := Matrix.isUnit_quatToComplex_iff

/-- A square quaternion matrix $A$ is invertible over $\mathbb{H}$ if and only if $\chi(A)$ is
invertible over $\mathbb{C}$. -/
theorem isUnit_iff_isUnit_complexAdjoint [Fintype n] [DecidableEq n] {A : Matrix n n ℍ[ℝ]} :
    IsUnit A ↔ IsUnit (complexAdjoint A) := Matrix.isUnit_quatToComplex_iff.symm

/-- Transport of the vector part of the quaternionic Newton correction equation
$(A - \lambda I)\,\Delta x - (\Delta \lambda) x = -(A x - \lambda x)$ into the $2n$-dimensional
complex block system $\chi(A - \lambda I)\,\phi(\Delta x) - \phi((\Delta \lambda) x) =
-\phi(A x - \lambda x)$. -/
theorem newtonCore_iff_complexAdjoint [Fintype n] [DecidableEq n] (A : Matrix n n ℍ[ℝ])
    (lam dlam : ℍ[ℝ]) (x dx : n → ℍ[ℝ]) :
    (A - Matrix.diagonal (fun _ ↦ lam)) *ᵥ dx - dlam • x = -(A *ᵥ x - lam • x) ↔
      complexAdjoint (A - Matrix.diagonal (fun _ ↦ lam)) *ᵥ complexVecEquiv n dx -
        complexVecEquiv n (dlam • x) = -complexVecEquiv n (A *ᵥ x - lam • x) := by
  rw [← (complexVecEquiv n).injective.eq_iff, map_sub, map_neg, complexVecEquiv_mulVec]

theorem cFst_leftSmul_apply (dlam : ℍ[ℝ]) (x : n → ℍ[ℝ]) (r : n) :
    Quaternion.cFst ((dlam • x) r) =
      Quaternion.cFst dlam * Quaternion.cFst (x r) -
        Quaternion.cSnd dlam * star (Quaternion.cSnd (x r)) :=
  Quaternion.cFst_mul dlam (x r)

theorem cSnd_leftSmul_apply (dlam : ℍ[ℝ]) (x : n → ℍ[ℝ]) (r : n) :
    Quaternion.cSnd ((dlam • x) r) =
      Quaternion.cFst dlam * Quaternion.cSnd (x r) +
        Quaternion.cSnd dlam * star (Quaternion.cFst (x r)) :=
  Quaternion.cSnd_mul dlam (x r)

/-- First complex block of $\phi((\Delta \lambda) x)$: for $\Delta \lambda = \delta_1 +
\delta_2 \mathbf{j}$ and $x = u + v \mathbf{j}$, the upper block equals
$\delta_1 u - \delta_2 \overline{v}$. -/
@[grind =]
theorem complexVecEquiv_leftSmul_inl (dlam : ℍ[ℝ]) (x : n → ℍ[ℝ]) (r : n) :
    complexVecEquiv n (dlam • x) (Sum.inl r) =
      Quaternion.cFst dlam * Quaternion.cFst (x r) -
        Quaternion.cSnd dlam * star (Quaternion.cSnd (x r)) := by
  rw [complexVecEquiv_apply_inl, Pi.smul_apply, smul_eq_mul, Quaternion.cFst_mul]

/-- Second complex block of $\phi((\Delta \lambda) x)$: for $\Delta \lambda = \delta_1 +
\delta_2 \mathbf{j}$ and $x = u + v \mathbf{j}$, the lower block equals
$-\overline{\delta_1}\,\overline{v} - \overline{\delta_2}\,u$, exhibiting complex conjugates of
$(\delta_1, \delta_2)$. -/
@[grind =]
theorem complexVecEquiv_leftSmul_inr (dlam : ℍ[ℝ]) (x : n → ℍ[ℝ]) (r : n) :
    complexVecEquiv n (dlam • x) (Sum.inr r) =
      -star (Quaternion.cFst dlam) * star (Quaternion.cSnd (x r)) -
        star (Quaternion.cSnd dlam) * Quaternion.cFst (x r) := by
  rw [complexVecEquiv_apply_inr, Pi.smul_apply, smul_eq_mul, Quaternion.cSnd_mul, star_add,
    star_mul, star_mul, star_star]
  ring

/-- For fixed $x \in \mathbb{H}^n$, the map $\Delta \lambda \mapsto \phi((\Delta \lambda) x)$ is
$\mathbb{R}$-linear. -/
def leftSmulComplexVecLin (x : n → ℍ[ℝ]) : ℍ[ℝ] →ₗ[ℝ] (n ⊕ n → ℂ) where
  toFun dlam := complexVecEquiv n (dlam • x)
  map_add' p q := by rw [add_smul, map_add]
  map_smul' α q := by rw [smul_assoc, map_smul, RingHom.id_apply]

theorem leftSmulComplexVecLin_def (x : n → ℍ[ℝ]) :
    ⇑(leftSmulComplexVecLin x) = fun dlam ↦ complexVecEquiv n (dlam • x) := (rfl)

@[simp, grind =] theorem leftSmulComplexVecLin_apply (x : n → ℍ[ℝ]) (dlam : ℍ[ℝ]) :
    leftSmulComplexVecLin x dlam = complexVecEquiv n (dlam • x) := (rfl)

/-- For every nonzero $x \in \mathbb{H}^n$, the complex-slice map
$(\delta_1, \delta_2) \mapsto \phi((\delta_1 + \delta_2 \mathbf{j}) x)$ fails to be
$\mathbb{C}$-homogeneous at $\mathbf{i} \in \mathbb{C}$ because complex conjugates of
$(\delta_1, \delta_2)$ appear in the lower block. -/
theorem exists_not_complexLinear_leftSmulComplexVec {x : n → ℍ[ℝ]} (hx : x ≠ 0) :
    ∃ p : ℂ × ℂ,
      complexVecEquiv n
          ((Quaternion.ofComplex (Complex.I * p.1) +
              Quaternion.ofComplex (Complex.I * p.2) * ⟨0, 0, 1, 0⟩) • x) ≠
        Complex.I •
          complexVecEquiv n
            ((Quaternion.ofComplex p.1 +
                Quaternion.ofComplex p.2 * ⟨0, 0, 1, 0⟩) • x) := by
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hx
  have hslice : Quaternion.cFst (x r) ≠ 0 ∨ Quaternion.cSnd (x r) ≠ 0 := by
    by_contra h
    push Not at h
    exact hr (Quaternion.ext_cFst_cSnd (by simp [h.1]) (by simp [h.2]))
  rcases hslice with hu | hv
  · refine ⟨(0, 1), fun heq ↦ ?_⟩
    have hval := congr_fun heq (Sum.inr r)
    simp only [mul_zero, mul_one, map_zero, zero_add, Pi.smul_apply, smul_eq_mul,
      complexVecEquiv_leftSmul_inr] at hval
    have hc1 : Quaternion.cFst (Quaternion.ofComplex Complex.I * ⟨0, 0, 1, 0⟩) = 0 := by
      change ((Complex.I : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩).cFst = 0
      rw [Quaternion.cFst_mul, Quaternion.cFst_coeComplex, Quaternion.cSnd_coeComplex,
        Quaternion.cFst_j, Quaternion.cSnd_j]
      simp
    have hc2 : Quaternion.cSnd (Quaternion.ofComplex Complex.I * ⟨0, 0, 1, 0⟩) = Complex.I := by
      change ((Complex.I : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩).cSnd = Complex.I
      rw [Quaternion.cSnd_mul, Quaternion.cFst_coeComplex, Quaternion.cSnd_coeComplex,
        Quaternion.cFst_j, Quaternion.cSnd_j]
      simp
    rw [hc1, hc2, map_one, one_mul, Quaternion.cFst_j, Quaternion.cSnd_j] at hval
    simp only [map_zero, zero_mul, neg_zero, zero_sub, map_one, Complex.star_def,
      Complex.conj_I] at hval
    have h2 : (2 : ℂ) * Complex.I * Quaternion.cFst (x r) = 0 := by linear_combination hval
    rcases mul_eq_zero.mp h2 with h2I | hfst
    · norm_num [Complex.ext_iff] at h2I
    · exact hu hfst
  · refine ⟨(1, 0), fun heq ↦ ?_⟩
    have hval := congr_fun heq (Sum.inr r)
    simp only [mul_one, mul_zero, map_zero, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul,
      complexVecEquiv_leftSmul_inr] at hval
    have hc1 : Quaternion.cFst (Quaternion.ofComplex Complex.I) = Complex.I :=
      Quaternion.cFst_coeComplex Complex.I
    have hc2 : Quaternion.cSnd (Quaternion.ofComplex Complex.I) = 0 :=
      Quaternion.cSnd_coeComplex Complex.I
    have hc3 : Quaternion.cFst (Quaternion.ofComplex 1) = 1 :=
      Quaternion.cFst_coeComplex 1
    have hc4 : Quaternion.cSnd (Quaternion.ofComplex 1) = 0 :=
      Quaternion.cSnd_coeComplex 1
    rw [hc1, hc2, hc3, hc4] at hval
    simp only [map_zero, zero_mul, sub_zero, map_one, Complex.star_def, Complex.conj_I] at hval
    have h2 : (2 : ℂ) * Complex.I * (starRingEnd ℂ) (Quaternion.cSnd (x r)) = 0 := by
      linear_combination hval
    rcases mul_eq_zero.mp h2 with h2I | hsnd
    · norm_num [Complex.ext_iff] at h2I
    · exact hv (RingHom.injective (starRingEnd ℂ) (by simpa using hsnd))

end ComplexEmbedding

end Papers.arxiv_2603_00018

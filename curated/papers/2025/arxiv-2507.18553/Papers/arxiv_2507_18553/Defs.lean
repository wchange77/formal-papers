module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Chen, Yalda Shabanzadeh, Elvir
   Crnčević, Torsten Hoefler, Dan Alistarh, "The Geometry of LLM Quantization: GPTQ as Babai's
   Nearest Plane Algorithm", arXiv:2507.18553 (v4), https://arxiv.org/abs/2507.18553. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.Matrix.LDL
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Algebra.Order.Round
public import PaperLib.Analysis.Matrix.UnitarySVD
public import TauCeti.LinearAlgebra.Matrix.Triangular

import Mathlib.Algebra.Order.Star.Real
import PaperLib.LinearAlgebra.Matrix.SemidefLDLT
import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.Matrix.LDL

/-!
# Shared Definitions for Linear-Layer Quantization, OBQ, GPTQ, and Babai's Nearest Plane

This module defines the shared mathematical objects, quantization objectives, nearest-plane
lattice algorithms, and GPTQ/OBQ/Babai/SSQR/Min-Pivot procedures used throughout the formalization
of `arXiv:2507.18553v4` (*"The Geometry of LLM Quantization: GPTQ as Babai's Nearest Plane
Algorithm"*).

## Main declarations

- `l2QuantErrorSq`, `cvpErrorSq`, `l2QuantOptimalSq`, `cvpOptimalSq`: layer-wise L2 quantization
  and CVP objectives on `EuclideanSpace ℝ (Fin n)` and `Matrix (Fin n) (Fin c) ℝ`.
- `gramSchmidtUnnormCol`, `gramSchmidtNormedCol`, `babaiStep`, `babaiNearestPlaneDown`,
  `babaiNearestPlane`: Babai's nearest plane algorithm (`alg:babai`) and Gram-Schmidt columns.
- `dampedHessian`, `revPermMat`, `uduUpper`, `uduDiagEntries`, `babaiQuantizeDefault`,
  `babaiQuantize`: Cholesky-based batched Babai quantization (`alg:babai_quantize`,
  `alg:babai_quantize_1`) and back-to-front UDU decomposition.
- `LoopState`, `gptq1Step`, `gptq2Step`, `babaiQuantizeStep`, `gptqOriginal`, `gptqType2Front`,
  `gptqType2Back`, `gptqAlg`: GPTQ front-to-back, Type-2, and back-to-front matrix iterations
  (`alg:gptq`, `alg:gptq_1_l2r`, `alg:gptq_2_l2r`, `alg:gptq_2_r2l`).
- `obqCoordUpdate`, `obqSelectionScore`, `rankOneSchurUpdate`, `SSQRState`, `ssqrInnerStep`:
  OBQ error propagation (`eq:obq_update`) and selection score (`eq:obq_argmin`), Min-Pivot Schur
  step (`alg:ldl_pivot`), and SSQR inner step (`alg:ssqr_inner`).

## Source correspondence

- `main.tex` (`arXiv:2507.18553v4`): Sections 3.1, 3.2, 4.1-4.5,
  and Appendices A, B, C, E (`alg:gptq`, `alg:babai`, `alg:ldl_pivot`, `alg:babai_quantize`,
  `alg:gptq_1_l2r`, `alg:gptq_2_l2r`, `alg:gptq_2_r2l`, `alg:babai_quantize_1`, `alg:ssqr_inner`).
-/

public section

namespace Papers.arxiv_2507_18553

open Matrix InnerProductSpace

section VectorAndMatrixHelpers

/-- Column `j` of a real matrix viewed in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def matCol {n c : ℕ} (B : Matrix (Fin n) (Fin c) ℝ) (j : Fin c) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ B i j)

/-- Definitional expansion of `matCol`. -/
theorem matCol_def {n c : ℕ} (B : Matrix (Fin n) (Fin c) ℝ) (j : Fin c) :
    matCol B j = WithLp.toLp 2 (fun i ↦ B i j) := by rfl

@[simp, grind =]
theorem matCol_apply {n c : ℕ} (B : Matrix (Fin n) (Fin c) ℝ) (j : Fin c) (i : Fin n) :
    matCol B j i = B i j := by rfl

/-- Matrix whose `j`-th column is `b j : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def matrixOfCols {n c : ℕ} (b : Fin c → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin c) ℝ :=
  Matrix.of fun i j ↦ b j i

/-- Definitional expansion of `matrixOfCols`. -/
theorem matrixOfCols_def {n c : ℕ} (b : Fin c → EuclideanSpace ℝ (Fin n)) :
    matrixOfCols b = Matrix.of fun i j ↦ b j i := by rfl

@[simp, grind =]
theorem matrixOfCols_apply {n c : ℕ} (b : Fin c → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (j : Fin c) :
    matrixOfCols b i j = b j i := by rfl

@[simp]
theorem matrixOfCols_matCol {n c : ℕ} (B : Matrix (Fin n) (Fin c) ℝ) :
    matrixOfCols (matCol B) = B := by
  ext i j; simp

@[simp]
theorem matCol_matrixOfCols {n c : ℕ} (b : Fin c → EuclideanSpace ℝ (Fin n)) :
    matCol (matrixOfCols b) = b := by
  ext j i; simp

/-- Update row `j` of matrix `M` with vector `v : Fin r → ℝ`. -/
noncomputable def setRow {c r : ℕ} (M : Matrix (Fin c) (Fin r) ℝ) (j : Fin c)
    (v : Fin r → ℝ) : Matrix (Fin c) (Fin r) ℝ :=
  Matrix.of fun a b ↦ if a = j then v b else M a b

/-- Definitional expansion of `setRow`. -/
theorem setRow_def {c r : ℕ} (M : Matrix (Fin c) (Fin r) ℝ) (j : Fin c) (v : Fin r → ℝ) :
    setRow M j v = Matrix.of fun a b ↦ if a = j then v b else M a b := by rfl

@[simp, grind =]
theorem setRow_apply {c r : ℕ} (M : Matrix (Fin c) (Fin r) ℝ) (j : Fin c)
    (v : Fin r → ℝ) (a : Fin c) (b : Fin r) :
    setRow M j v a b = if a = j then v b else M a b := by rfl

/-- Outer product `u ⬝ vᵀ` for column `u : Fin c → ℝ` and row `v : Fin r → ℝ`. -/
noncomputable def colMulRow {c r : ℕ} (u : Fin c → ℝ) (v : Fin r → ℝ) :
    Matrix (Fin c) (Fin r) ℝ :=
  Matrix.of fun a b ↦ u a * v b

/-- Definitional expansion of `colMulRow`. -/
theorem colMulRow_def {c r : ℕ} (u : Fin c → ℝ) (v : Fin r → ℝ) :
    colMulRow u v = Matrix.of fun a b ↦ u a * v b := by rfl

@[simp, grind =]
theorem colMulRow_apply {c r : ℕ} (u : Fin c → ℝ) (v : Fin r → ℝ) (a : Fin c) (b : Fin r) :
    colMulRow u v a b = u a * v b := by rfl

/-- Matrix-vector product expressed via `matCol` linear combination. -/
theorem mulVec_eq_sum_matCol {n c : ℕ} (B : Matrix (Fin n) (Fin c) ℝ) (z : Fin c → ℝ) :
    WithLp.toLp 2 (B *ᵥ z) = ∑ j : Fin c, z j • matCol B j := by
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- Gram matrix of columns equals `Bᵀ * B`. -/
theorem gram_matCol {n c : ℕ} (B : Matrix (Fin n) (Fin c) ℝ) :
    Matrix.gram ℝ (matCol B) = Bᵀ * B := by
  ext j k
  simp [Matrix.gram_apply, Matrix.mul_apply, matCol_def, EuclideanSpace.inner_toLp_toLp,
    dotProduct, mul_comm]

/-- Order-reversing permutation matrix `J : Matrix (Fin c) (Fin c) ℝ` mapping `j` to `j.rev`. -/
noncomputable def revPermMat (c : ℕ) : Matrix (Fin c) (Fin c) ℝ :=
  Equiv.Perm.permMatrix ℝ (Fin.revPerm : Equiv.Perm (Fin c))

/-- Definitional expansion of `revPermMat`. -/
theorem revPermMat_def (c : ℕ) :
    revPermMat c = Equiv.Perm.permMatrix ℝ (Fin.revPerm : Equiv.Perm (Fin c)) := by rfl

@[simp, grind =]
theorem revPermMat_apply {c : ℕ} (i j : Fin c) :
    revPermMat c i j = if i.rev = j then 1 else 0 := by
  simp [revPermMat, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

@[simp]
theorem revPermMat_transpose (c : ℕ) : (revPermMat c)ᵀ = revPermMat c := by
  ext i j
  simp only [Matrix.transpose_apply, revPermMat_apply]
  exact if_congr (Fin.rev_eq_iff.trans eq_comm) rfl rfl

@[simp]
theorem revPermMat_mul_self (c : ℕ) : revPermMat c * revPermMat c = 1 := by
  rw [revPermMat_def, ← Matrix.permMatrix_mul]
  have hsq : (Fin.revPerm : Equiv.Perm (Fin c)) * Fin.revPerm = 1 := by ext i; simp
  rw [hsq, Matrix.permMatrix_one]

theorem revPermMat_conj_apply {c : ℕ} (M : Matrix (Fin c) (Fin c) ℝ) (i j : Fin c) :
    (revPermMat c * M * revPermMat c) i j = M i.rev j.rev := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single j.rev fun k hk ↦ by
      rw [revPermMat_apply, ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.rev_eq_iff.mp h) hk),
        mul_zero],
    revPermMat_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (Fin.rev_rev j) h), mul_one,
    Matrix.mul_apply, Fintype.sum_eq_single i.rev fun k hk ↦ by
      rw [revPermMat_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hk), zero_mul],
    revPermMat_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]

end VectorAndMatrixHelpers

section ObjectivesAndRounding

/-- L2 quantization squared residual `‖X * diag(s) * (z : ℝ) - X * w‖^2` for a single column `w`,
integer coordinates `z : Fin c → ℤ`, and per-coordinate scales `s : Fin c → ℝ`. -/
noncomputable def l2QuantErrorSq {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (s : Fin c → ℝ) (w : Fin c → ℝ) (z : Fin c → ℤ) : ℝ :=
  ‖X.toEuclideanLin (WithLp.toLp 2 (fun j ↦ s j * (z j : ℝ) - w j))‖ ^ 2

/-- Definitional expansion of `l2QuantErrorSq`. -/
theorem l2QuantErrorSq_def {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (s : Fin c → ℝ) (w : Fin c → ℝ) (z : Fin c → ℤ) :
    l2QuantErrorSq X s w z =
      ‖X.toEuclideanLin (WithLp.toLp 2 (fun j ↦ s j * (z j : ℝ) - w j))‖ ^ 2 := by rfl

/-- L2 CVP objective `‖B * (z : ℝ) - y‖^2` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def cvpErrorSq {n c : ℕ} (B : Matrix (Fin n) (Fin c) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (z : Fin c → ℤ) : ℝ :=
  ‖B.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (z j : ℝ))) - y‖ ^ 2

/-- Definitional expansion of `cvpErrorSq`. -/
theorem cvpErrorSq_def {n c : ℕ} (B : Matrix (Fin n) (Fin c) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (z : Fin c → ℤ) :
    cvpErrorSq B y z =
      ‖B.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (z j : ℝ))) - y‖ ^ 2 := by rfl

/-- Optimal L2 quantization value over a grid `grid : Set ℤ`. -/
noncomputable def l2QuantOptimalSq {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (s : Fin c → ℝ) (w : Fin c → ℝ) (grid : Set ℤ) : ℝ :=
  sInf {val : ℝ | ∃ z : Fin c → ℤ, (∀ j, z j ∈ grid) ∧ val = l2QuantErrorSq X s w z}

/-- Definitional expansion of `l2QuantOptimalSq`. -/
theorem l2QuantOptimalSq_def {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (s : Fin c → ℝ) (w : Fin c → ℝ) (grid : Set ℤ) :
    l2QuantOptimalSq X s w grid =
      sInf {val : ℝ | ∃ z : Fin c → ℤ, (∀ j, z j ∈ grid) ∧ val = l2QuantErrorSq X s w z} := by
  rfl

/-- Optimal CVP squared distance over integer vectors in `grid : Set ℤ`. -/
noncomputable def cvpOptimalSq {n c : ℕ} (B : Matrix (Fin n) (Fin c) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (grid : Set ℤ) : ℝ :=
  sInf {val : ℝ | ∃ z : Fin c → ℤ, (∀ j, z j ∈ grid) ∧ val = cvpErrorSq B y z}

/-- Definitional expansion of `cvpOptimalSq`. -/
theorem cvpOptimalSq_def {n c : ℕ} (B : Matrix (Fin n) (Fin c) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (grid : Set ℤ) :
    cvpOptimalSq B y grid =
      sInf {val : ℝ | ∃ z : Fin c → ℤ, (∀ j, z j ∈ grid) ∧ val = cvpErrorSq B y z} := by rfl

/-- Nearest-integer rounding function onto an integer grid `Z_† ⊆ ℤ` (abstracted as any map
`ℝ → ℤ`, specialized to Mathlib `round` when `Z_† = ℤ`). -/
abbrev RoundingFn := ℝ → ℤ

/-- Element-wise application of a rounding function `rnd : RoundingFn` to a row vector. -/
def roundVec {r : ℕ} (rnd : RoundingFn) (v : Fin r → ℝ) : Fin r → ℤ :=
  fun i ↦ rnd (v i)

/-- Definitional expansion of `roundVec`. -/
theorem roundVec_def {r : ℕ} (rnd : RoundingFn) (v : Fin r → ℝ) :
    roundVec rnd v = fun i ↦ rnd (v i) := by rfl

@[simp, grind =]
theorem roundVec_apply {r : ℕ} (rnd : RoundingFn) (v : Fin r → ℝ) (i : Fin r) :
    roundVec rnd v i = rnd (v i) := by rfl

end ObjectivesAndRounding

section GramSchmidtAndBabai

/-- Unnormalized Gram-Schmidt vector `ã_j` of the columns of `A : Matrix (Fin n) (Fin c) ℝ`. -/
noncomputable def gramSchmidtUnnormCol {n c : ℕ} (A : Matrix (Fin n) (Fin c) ℝ) (j : Fin c) :
    EuclideanSpace ℝ (Fin n) :=
  InnerProductSpace.gramSchmidt ℝ (matCol A) j

/-- Definitional expansion of `gramSchmidtUnnormCol`. -/
theorem gramSchmidtUnnormCol_def {n c : ℕ} (A : Matrix (Fin n) (Fin c) ℝ) (j : Fin c) :
    gramSchmidtUnnormCol A j = InnerProductSpace.gramSchmidt ℝ (matCol A) j := by rfl

/-- Normalized Gram-Schmidt vector `φ_j` (QR column) of `A : Matrix (Fin n) (Fin c) ℝ`. -/
noncomputable def gramSchmidtNormedCol {n c : ℕ} (A : Matrix (Fin n) (Fin c) ℝ) (j : Fin c) :
    EuclideanSpace ℝ (Fin n) :=
  InnerProductSpace.gramSchmidtNormed ℝ (matCol A) j

/-- Definitional expansion of `gramSchmidtNormedCol`. -/
theorem gramSchmidtNormedCol_def {n c : ℕ} (A : Matrix (Fin n) (Fin c) ℝ) (j : Fin c) :
    gramSchmidtNormedCol A j = InnerProductSpace.gramSchmidtNormed ℝ (matCol A) j := by rfl

/-- Single step of Babai's nearest plane loop for index `j : Fin c`, updating residual target `y`
and integer coefficient vector `z` using basis matrix `A` and Gram-Schmidt vectors `φ`. -/
noncomputable def babaiStep {n c : ℕ} (A φ : Matrix (Fin n) (Fin c) ℝ) (rnd : RoundingFn)
    (j : Fin c) (state : EuclideanSpace ℝ (Fin n) × (Fin c → ℤ)) :
    EuclideanSpace ℝ (Fin n) × (Fin c → ℤ) :=
  let zeta := ⟪matCol φ j, state.1⟫_ℝ / ⟪matCol φ j, matCol A j⟫_ℝ
  let zj := rnd zeta
  (state.1 - (zj : ℝ) • matCol A j, Function.update state.2 j zj)

/-- Definitional expansion of `babaiStep`. -/
theorem babaiStep_def {n c : ℕ} (A φ : Matrix (Fin n) (Fin c) ℝ) (rnd : RoundingFn)
    (j : Fin c) (state : EuclideanSpace ℝ (Fin n) × (Fin c → ℤ)) :
    babaiStep A φ rnd j state =
      let zeta := ⟪matCol φ j, state.1⟫_ℝ / ⟪matCol φ j, matCol A j⟫_ℝ
      let zj := rnd zeta
      (state.1 - (zj : ℝ) • matCol A j, Function.update state.2 j zj) := by rfl

/-- Recursive back-to-front loop (`j = k-1` down to `0`) for Babai's nearest plane algorithm. -/
noncomputable def babaiNearestPlaneDown {n c : ℕ} (A φ : Matrix (Fin n) (Fin c) ℝ)
    (rnd : RoundingFn) : (k : ℕ) → k ≤ c → EuclideanSpace ℝ (Fin n) × (Fin c → ℤ) →
    EuclideanSpace ℝ (Fin n) × (Fin c → ℤ)
  | 0, _, state => state
  | k + 1, hk, state =>
      let state' := babaiStep A φ rnd ⟨k, hk⟩ state
      babaiNearestPlaneDown A φ rnd k (Nat.le_of_lt hk) state'

@[simp]
theorem babaiNearestPlaneDown_zero {n c : ℕ} (A φ : Matrix (Fin n) (Fin c) ℝ)
    (rnd : RoundingFn) (h0 : 0 ≤ c) (state : EuclideanSpace ℝ (Fin n) × (Fin c → ℤ)) :
    babaiNearestPlaneDown A φ rnd 0 h0 state = state := by rfl

@[simp]
theorem babaiNearestPlaneDown_succ {n c : ℕ} (A φ : Matrix (Fin n) (Fin c) ℝ)
    (rnd : RoundingFn) (k : ℕ) (hk : k + 1 ≤ c)
    (state : EuclideanSpace ℝ (Fin n) × (Fin c → ℤ)) :
    babaiNearestPlaneDown A φ rnd (k + 1) hk state =
      babaiNearestPlaneDown A φ rnd k (Nat.le_of_lt hk)
        (babaiStep A φ rnd ⟨k, hk⟩ state) := by rfl

/-- Babai's nearest plane algorithm with integer transformation matrix `T` and target `y`,
returning integer coefficients `T *ᵥ z` in basis `B`. -/
noncomputable def babaiNearestPlane {n c : ℕ} (B : Matrix (Fin n) (Fin c) ℝ)
    (T : Matrix (Fin c) (Fin c) ℤ) (rnd : RoundingFn) (y : EuclideanSpace ℝ (Fin n)) :
    Fin c → ℤ :=
  let A : Matrix (Fin n) (Fin c) ℝ := B * T.map Int.cast
  let φ : Matrix (Fin n) (Fin c) ℝ := matrixOfCols (gramSchmidtNormedCol A)
  let res := babaiNearestPlaneDown A φ rnd c le_rfl (y, 0)
  T *ᵥ res.2

/-- Definitional expansion of `babaiNearestPlane`. -/
theorem babaiNearestPlane_def {n c : ℕ} (B : Matrix (Fin n) (Fin c) ℝ)
    (T : Matrix (Fin c) (Fin c) ℤ) (rnd : RoundingFn) (y : EuclideanSpace ℝ (Fin n)) :
    babaiNearestPlane B T rnd y =
      let A : Matrix (Fin n) (Fin c) ℝ := B * T.map Int.cast
      let φ : Matrix (Fin n) (Fin c) ℝ := matrixOfCols (gramSchmidtNormedCol A)
      T *ᵥ (babaiNearestPlaneDown A φ rnd c le_rfl (y, 0)).2 := by rfl

end GramSchmidtAndBabai

section HessianAndDecompositions

/-- Damped Hessian matrix `Xᵀ * X + λ • 1`. -/
noncomputable def dampedHessian {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ) (damp : ℝ) :
    Matrix (Fin c) (Fin c) ℝ :=
  Xᵀ * X + damp • (1 : Matrix (Fin c) (Fin c) ℝ)

/-- Definitional expansion of `dampedHessian`. -/
theorem dampedHessian_def {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ) (damp : ℝ) :
    dampedHessian X damp = Xᵀ * X + damp • (1 : Matrix (Fin c) (Fin c) ℝ) := by rfl

/-- Positive definiteness of `dampedHessian X damp` whenever `0 < damp`. -/
theorem posDef_dampedHessian {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    {damp : ℝ} (hdamp : 0 < damp) : (dampedHessian X damp).PosDef := by
  have hpsd : (Xᵀ * X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
  have hid : (damp • (1 : Matrix (Fin c) (Fin c) ℝ)).PosDef :=
    (Matrix.PosDef.one (n := Fin c) (R := ℝ)).smul hdamp
  simpa only [dampedHessian] using Matrix.PosDef.posSemidef_add hpsd hid

/-- Back-to-front unit-upper-triangular UDU factor `U` of a positive definite matrix `M`, defined
via the order-reversing permutation `revPermMat c` and Mathlib's `LDL` of
`revPermMat c * M * revPermMat c`. -/
noncomputable def uduUpper {c : ℕ} {M : Matrix (Fin c) (Fin c) ℝ} (hM : M.PosDef) :
    Matrix (Fin c) (Fin c) ℝ :=
  revPermMat c *
    LDL.lower (show (revPermMat c * M * revPermMat c).PosDef from by
      have hu : IsUnit (revPermMat c) := by
        rw [Matrix.isUnit_iff_isUnit_det]
        refine isUnit_iff_ne_zero.mpr ?_
        have hdet : (revPermMat c).det = Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin c)) :=
          Matrix.det_permutation _
        rw [hdet]
        exact Int.cast_ne_zero.mpr (Units.ne_zero _)
      simpa [Matrix.star_eq_conjTranspose] using
        (Matrix.IsUnit.posDef_star_right_conjugate_iff hu).mpr hM) *
    revPermMat c

/-- Definitional expansion of `uduUpper`. -/
theorem uduUpper_def {c : ℕ} {M : Matrix (Fin c) (Fin c) ℝ} (hM : M.PosDef) :
    uduUpper hM =
      revPermMat c *
        LDL.lower (show (revPermMat c * M * revPermMat c).PosDef from by
          have hu : IsUnit (revPermMat c) := by
            rw [Matrix.isUnit_iff_isUnit_det]
            refine isUnit_iff_ne_zero.mpr ?_
            rw [revPermMat_def, Matrix.det_permutation]
            exact Int.cast_ne_zero.mpr (Units.ne_zero _)
          simpa [Matrix.star_eq_conjTranspose] using
            (Matrix.IsUnit.posDef_star_right_conjugate_iff hu).mpr hM) *
        revPermMat c := by rfl

/-- Diagonal entries of `D_U` (the un-square-rooted diagonal in `M = U * D_U * Uᵀ`). -/
noncomputable def uduDiagEntries {c : ℕ} {M : Matrix (Fin c) (Fin c) ℝ} (hM : M.PosDef) :
    Fin c → ℝ :=
  fun j ↦ LDL.diagEntries (show (revPermMat c * M * revPermMat c).PosDef from by
    have hu : IsUnit (revPermMat c) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      refine isUnit_iff_ne_zero.mpr ?_
      rw [revPermMat_def, Matrix.det_permutation]
      exact Int.cast_ne_zero.mpr (Units.ne_zero _)
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff hu).mpr hM) j.rev

/-- Definitional expansion of `uduDiagEntries`. -/
theorem uduDiagEntries_def {c : ℕ} {M : Matrix (Fin c) (Fin c) ℝ} (hM : M.PosDef) :
    uduDiagEntries hM =
      fun j ↦ LDL.diagEntries (show (revPermMat c * M * revPermMat c).PosDef from by
        have hu : IsUnit (revPermMat c) := by
          rw [Matrix.isUnit_iff_isUnit_det]
          refine isUnit_iff_ne_zero.mpr ?_
          rw [revPermMat_def, Matrix.det_permutation]
          exact Int.cast_ne_zero.mpr (Units.ne_zero _)
        simpa [Matrix.star_eq_conjTranspose] using
          (Matrix.IsUnit.posDef_star_right_conjugate_iff hu).mpr hM) j.rev := by rfl

end HessianAndDecompositions

section GPTQAndBabaiQuantize

/-- State for matrix GPTQ / Babai quantization loops: current `(W, Q, Z)` triple (or `(Y, Q, Z)`
for Babai-Quantize). -/
structure LoopState (c r : ℕ) where
  /-- Current residual weights `W^(j)` (or residual activation `Y^(j)`). -/
  res : Matrix (Fin c) (Fin r) ℝ
  /-- Current dequantized weights `Q^(j)`. -/
  dequant : Matrix (Fin c) (Fin r) ℝ
  /-- Current integer weights `Z^(j)`. -/
  intW : Matrix (Fin c) (Fin r) ℤ

/-- One front-to-back relative-error GPTQ step at coordinate `j : Fin c`. -/
noncomputable def gptq1Step {c r : ℕ} (L : Matrix (Fin c) (Fin c) ℝ)
    (S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn) (j : Fin c)
    (st : LoopState c r) : LoopState c r :=
  let omega : Fin r → ℝ := fun col ↦ st.res j col
  let zeta : Fin r → ℝ := fun col ↦ omega col / S j col
  let zRow : Fin r → ℤ := roundVec rnd zeta
  let Z' := Matrix.of fun a b ↦ if a = j then zRow b else st.intW a b
  let Q' := setRow st.dequant j (fun col ↦ (zRow col : ℝ) * S j col)
  let eps : Fin r → ℝ := fun col ↦ Q' j col - omega col
  let W' := st.res + colMulRow (fun a ↦ L a j) eps
  ⟨W', Q', Z'⟩

/-- Definitional expansion of `gptq1Step`. -/
theorem gptq1Step_def {c r : ℕ} (L : Matrix (Fin c) (Fin c) ℝ)
    (S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn) (j : Fin c)
    (st : LoopState c r) :
    gptq1Step L S rnd j st =
      let omega : Fin r → ℝ := fun col ↦ st.res j col
      let zeta : Fin r → ℝ := fun col ↦ omega col / S j col
      let zRow : Fin r → ℤ := roundVec rnd zeta
      let Z' := Matrix.of fun a b ↦ if a = j then zRow b else st.intW a b
      let Q' := setRow st.dequant j (fun col ↦ (zRow col : ℝ) * S j col)
      let eps : Fin r → ℝ := fun col ↦ Q' j col - omega col
      let W' := st.res + colMulRow (fun a ↦ L a j) eps
      ⟨W', Q', Z'⟩ := by rfl

/-- Forward iteration `j = 0 .. k - 1` for a step function
`Fin c → LoopState c r → LoopState c r`. -/
noncomputable def runForward {c r : ℕ}
    (step : Fin c → LoopState c r → LoopState c r) :
    (k : ℕ) → k ≤ c → LoopState c r → LoopState c r
  | 0, _, st => st
  | k + 1, hk, st => step ⟨k, hk⟩ (runForward step k (Nat.le_of_lt hk) st)

@[simp]
theorem runForward_zero {c r : ℕ} (step : Fin c → LoopState c r → LoopState c r)
    (h0 : 0 ≤ c) (st : LoopState c r) :
    runForward step 0 h0 st = st := by rfl

@[simp]
theorem runForward_succ {c r : ℕ} (step : Fin c → LoopState c r → LoopState c r)
    (k : ℕ) (hk : k + 1 ≤ c) (st : LoopState c r) :
    runForward step (k + 1) hk st = step ⟨k, hk⟩ (runForward step k (Nat.le_of_lt hk) st) := by
  rfl

/-- Backward iteration `j = k - 1` down to `0` for a step function. -/
noncomputable def runBackward {c r : ℕ}
    (step : Fin c → LoopState c r → LoopState c r) :
    (k : ℕ) → k ≤ c → LoopState c r → LoopState c r
  | 0, _, st => st
  | k + 1, hk, st => runBackward step k (Nat.le_of_lt hk) (step ⟨k, hk⟩ st)

@[simp]
theorem runBackward_zero {c r : ℕ} (step : Fin c → LoopState c r → LoopState c r)
    (h0 : 0 ≤ c) (st : LoopState c r) :
    runBackward step 0 h0 st = st := by rfl

@[simp]
theorem runBackward_succ {c r : ℕ} (step : Fin c → LoopState c r → LoopState c r)
    (k : ℕ) (hk : k + 1 ≤ c) (st : LoopState c r) :
    runBackward step (k + 1) hk st =
      runBackward step k (Nat.le_of_lt hk) (step ⟨k, hk⟩ st) := by rfl

/-- Cumulative-error GPTQ Type-2 step using triangular factor inverse `MInv` (`M = L` for
front-to-back, `M = U` for back-to-front) and initial weights `W0`. -/
noncomputable def gptq2Step {c r : ℕ} (MInv : Matrix (Fin c) (Fin c) ℝ)
    (W0 S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn) (j : Fin c)
    (st : LoopState c r) : LoopState c r :=
  let omega : Fin r → ℝ := fun col ↦ st.res j col
  let zeta : Fin r → ℝ := fun col ↦ omega col / S j col
  let zRow : Fin r → ℤ := roundVec rnd zeta
  let Z' := Matrix.of fun a b ↦ if a = j then zRow b else st.intW a b
  let Q' := setRow st.dequant j (fun col ↦ (zRow col : ℝ) * S j col)
  let delta := Q' - W0
  let W' := W0 - MInv * delta
  ⟨W', Q', Z'⟩

/-- Definitional expansion of `gptq2Step`. -/
theorem gptq2Step_def {c r : ℕ} (MInv : Matrix (Fin c) (Fin c) ℝ)
    (W0 S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn) (j : Fin c)
    (st : LoopState c r) :
    gptq2Step MInv W0 S rnd j st =
      let omega : Fin r → ℝ := fun col ↦ st.res j col
      let zeta : Fin r → ℝ := fun col ↦ omega col / S j col
      let zRow : Fin r → ℤ := roundVec rnd zeta
      let Z' := Matrix.of fun a b ↦ if a = j then zRow b else st.intW a b
      let Q' := setRow st.dequant j (fun col ↦ (zRow col : ℝ) * S j col)
      let delta := Q' - W0
      let W' := W0 - MInv * delta
      ⟨W', Q', Z'⟩ := by rfl

/-- Batched Babai-Quantize inner step using upper-triangular Cholesky factor `A`. -/
noncomputable def babaiQuantizeStep {c r : ℕ} (A : Matrix (Fin c) (Fin c) ℝ)
    (S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn) (j : Fin c)
    (st : LoopState c r) : LoopState c r :=
  let omega : Fin r → ℝ := fun col ↦ st.res j col / A j j
  let zeta : Fin r → ℝ := fun col ↦ omega col / S j col
  let zRow : Fin r → ℤ := roundVec rnd zeta
  let Z' := Matrix.of fun a b ↦ if a = j then zRow b else st.intW a b
  let Q' := setRow st.dequant j (fun col ↦ (zRow col : ℝ) * S j col)
  let Y' := st.res - colMulRow (fun a ↦ A a j) (fun col ↦ Q' j col)
  ⟨Y', Q', Z'⟩

/-- Definitional expansion of `babaiQuantizeStep`. -/
theorem babaiQuantizeStep_def {c r : ℕ} (A : Matrix (Fin c) (Fin c) ℝ)
    (S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn) (j : Fin c)
    (st : LoopState c r) :
    babaiQuantizeStep A S rnd j st =
      let omega : Fin r → ℝ := fun col ↦ st.res j col / A j j
      let zeta : Fin r → ℝ := fun col ↦ omega col / S j col
      let zRow : Fin r → ℤ := roundVec rnd zeta
      let Z' := Matrix.of fun a b ↦ if a = j then zRow b else st.intW a b
      let Q' := setRow st.dequant j (fun col ↦ (zRow col : ℝ) * S j col)
      let Y' := st.res - colMulRow (fun a ↦ A a j) (fun col ↦ Q' j col)
      ⟨Y', Q', Z'⟩ := by rfl

/-- Original front-to-back GPTQ (`P = I`): runs forward using `L = LDL.lower (H⁻¹)`. -/
noncomputable def gptqOriginal {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) {damp : ℝ} (hdamp : 0 < damp) (rnd : RoundingFn) :
    Matrix (Fin c) (Fin r) ℤ × Matrix (Fin c) (Fin r) ℝ :=
  let H := dampedHessian X damp
  let hHinv : H⁻¹.PosDef := (posDef_dampedHessian X hdamp).inv
  let L := LDL.lower hHinv
  let out := runForward (gptq1Step L S rnd) c le_rfl ⟨W, W, 0⟩
  (out.intW, out.dequant)

/-- Definitional expansion of `gptqOriginal`. -/
theorem gptqOriginal_def {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) {damp : ℝ} (hdamp : 0 < damp) (rnd : RoundingFn) :
    gptqOriginal X W S hdamp rnd =
      let H := dampedHessian X damp
      let hHinv : H⁻¹.PosDef := (posDef_dampedHessian X hdamp).inv
      let L := LDL.lower hHinv
      let out := runForward (gptq1Step L S rnd) c le_rfl ⟨W, W, 0⟩
      (out.intW, out.dequant) := by rfl

/-- Cumulative-error GPTQ Type-2 in front-to-back order. -/
noncomputable def gptqType2Front {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) {damp : ℝ} (hdamp : 0 < damp) (rnd : RoundingFn) :
    Matrix (Fin c) (Fin r) ℤ × Matrix (Fin c) (Fin r) ℝ :=
  let H := dampedHessian X damp
  let hHinv : H⁻¹.PosDef := (posDef_dampedHessian X hdamp).inv
  let LInv := LDL.lowerInv hHinv
  let out := runForward (gptq2Step LInv W S rnd) c le_rfl ⟨W, W, 0⟩
  (out.intW, out.dequant)

/-- Definitional expansion of `gptqType2Front`. -/
theorem gptqType2Front_def {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) {damp : ℝ} (hdamp : 0 < damp) (rnd : RoundingFn) :
    gptqType2Front X W S hdamp rnd =
      let H := dampedHessian X damp
      let hHinv : H⁻¹.PosDef := (posDef_dampedHessian X hdamp).inv
      let LInv := LDL.lowerInv hHinv
      let out := runForward (gptq2Step LInv W S rnd) c le_rfl ⟨W, W, 0⟩
      (out.intW, out.dequant) := by rfl

/-- Cumulative-error GPTQ Type-2 in back-to-front order using the UDU factor inverse. -/
noncomputable def gptqType2Back {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) {damp : ℝ} (hdamp : 0 < damp) (rnd : RoundingFn) :
    Matrix (Fin c) (Fin r) ℤ × Matrix (Fin c) (Fin r) ℝ :=
  let H := dampedHessian X damp
  let hHinv : H⁻¹.PosDef := (posDef_dampedHessian X hdamp).inv
  let UInv := (uduUpper hHinv)⁻¹
  let out := runBackward (gptq2Step UInv W S rnd) c le_rfl ⟨W, W, 0⟩
  (out.intW, out.dequant)

/-- Definitional expansion of `gptqType2Back`. -/
theorem gptqType2Back_def {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) {damp : ℝ} (hdamp : 0 < damp) (rnd : RoundingFn) :
    gptqType2Back X W S hdamp rnd =
      let H := dampedHessian X damp
      let hHinv : H⁻¹.PosDef := (posDef_dampedHessian X hdamp).inv
      let UInv := (uduUpper hHinv)⁻¹
      let out := runBackward (gptq2Step UInv W S rnd) c le_rfl ⟨W, W, 0⟩
      (out.intW, out.dequant) := by rfl

/-- Batched Babai-Quantize in default back-to-front order using the unique upper-triangular
positive-diagonal Cholesky factor `A = choleskyUpper (Xᵀ * X + λ I)`. -/
noncomputable def babaiQuantizeDefault {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) {damp : ℝ} (hdamp : 0 < damp) (rnd : RoundingFn) :
    Matrix (Fin c) (Fin r) ℤ × Matrix (Fin c) (Fin r) ℝ :=
  let A := (posDef_dampedHessian X hdamp).choleskyUpper
  let out := runBackward (babaiQuantizeStep A S rnd) c le_rfl ⟨A * W, W, 0⟩
  (out.intW, out.dequant)

/-- Definitional expansion of `babaiQuantizeDefault`. -/
theorem babaiQuantizeDefault_def {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) {damp : ℝ} (hdamp : 0 < damp) (rnd : RoundingFn) :
    babaiQuantizeDefault X W S hdamp rnd =
      let A := (posDef_dampedHessian X hdamp).choleskyUpper
      let out := runBackward (babaiQuantizeStep A S rnd) c le_rfl ⟨A * W, W, 0⟩
      (out.intW, out.dequant) := by rfl

/-- Full GPTQ with coordinate permutation `σ : Equiv.Perm (Fin c)` (`P = σ.permMatrix ℝ`).
Note `Pᵀ * H * P` permutes rows/cols via `H (σ⁻¹ i) (σ⁻¹ j)` and `P⁻¹ * W = Pᵀ * W`. -/
noncomputable def gptqAlg {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rnd : RoundingFn) : Matrix (Fin c) (Fin r) ℤ × Matrix (Fin c) (Fin r) ℝ :=
  let P := σ.permMatrix ℝ
  let Pℤ := σ.permMatrix ℤ
  let res := gptqOriginal (X * P) (Pᵀ * W) (Pᵀ * S) hdamp rnd
  (Pℤ * res.1, P * res.2)

/-- Definitional expansion of `gptqAlg`. -/
theorem gptqAlg_def {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rnd : RoundingFn) :
    gptqAlg X W S σ hdamp rnd =
      let P := σ.permMatrix ℝ
      let Pℤ := σ.permMatrix ℤ
      let res := gptqOriginal (X * P) (Pᵀ * W) (Pᵀ * S) hdamp rnd
      (Pℤ * res.1, P * res.2) := by rfl

/-- Batched Babai's Quantize with coordinate permutation `τ : Equiv.Perm (Fin c)`. -/
noncomputable def babaiQuantize {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (τ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rnd : RoundingFn) : Matrix (Fin c) (Fin r) ℤ × Matrix (Fin c) (Fin r) ℝ :=
  let T := τ.permMatrix ℝ
  let Tℤ := τ.permMatrix ℤ
  let res := babaiQuantizeDefault (X * T) (Tᵀ * W) (Tᵀ * S) hdamp rnd
  (Tℤ * res.1, T * res.2)

/-- Definitional expansion of `babaiQuantize`. -/
theorem babaiQuantize_def {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (τ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rnd : RoundingFn) :
    babaiQuantize X W S τ hdamp rnd =
      let T := τ.permMatrix ℝ
      let Tℤ := τ.permMatrix ℤ
      let res := babaiQuantizeDefault (X * T) (Tᵀ * W) (Tᵀ * S) hdamp rnd
      (Tℤ * res.1, T * res.2) := by rfl

end GPTQAndBabaiQuantize

section OBQMinPivotAndSSQR

/-- OBQ error-propagation update: given active subset `J : Finset (Fin c)`, Gram inverse
`Ginv = (B_Jᵀ * B_J)⁻¹`, chosen index `j₂ : J`, and rounding change `dz₂`, returns the update on
coordinate `j₁ : J`. -/
noncomputable def obqCoordUpdate {c : ℕ} {J : Finset (Fin c)}
    (Ginv : Matrix J J ℝ) (j₁ j₂ : J) (dz₂ : ℝ) : ℝ :=
  (Ginv j₁ j₂ / Ginv j₂ j₂) * dz₂

/-- Definitional expansion of `obqCoordUpdate`. -/
theorem obqCoordUpdate_def {c : ℕ} {J : Finset (Fin c)}
    (Ginv : Matrix J J ℝ) (j₁ j₂ : J) (dz₂ : ℝ) :
    obqCoordUpdate Ginv j₁ j₂ dz₂ = (Ginv j₁ j₂ / Ginv j₂ j₂) * dz₂ := by rfl

/-- OBQ dimension-selection objective for index `j : J` on submatrix `X[:, J]`. -/
noncomputable def obqSelectionScore {n c : ℕ} {J : Finset (Fin c)}
    (X : Matrix (Fin n) (Fin c) ℝ) (q w : Fin c → ℝ) (j : J) : ℝ :=
  let HJ := (X.submatrix id (fun k : J ↦ (k : Fin c)))ᵀ *
    (X.submatrix id (fun k : J ↦ (k : Fin c)))
  (q j - w j) ^ 2 / HJ⁻¹ j j

/-- Definitional expansion of `obqSelectionScore`. -/
theorem obqSelectionScore_def {n c : ℕ} {J : Finset (Fin c)}
    (X : Matrix (Fin n) (Fin c) ℝ) (q w : Fin c → ℝ) (j : J) :
    obqSelectionScore X q w j =
      let HJ := (X.submatrix id (fun k : J ↦ (k : Fin c)))ᵀ *
        (X.submatrix id (fun k : J ↦ (k : Fin c)))
      (q j - w j) ^ 2 / HJ⁻¹ j j := by rfl

/-- Exact matrix rank-1 Schur update `H - (H[:, p] * H[p, :]) / H[p, p]`. -/
noncomputable def rankOneSchurUpdate {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) (p : Fin c) :
    Matrix (Fin c) (Fin c) ℝ :=
  Matrix.of fun i j ↦ H i j - H i p * H p j / H p p

/-- Definitional expansion of `rankOneSchurUpdate`. -/
theorem rankOneSchurUpdate_def {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) (p : Fin c) :
    rankOneSchurUpdate H p = Matrix.of fun i j ↦ H i j - H i p * H p j / H p p := by rfl

@[simp, grind =]
theorem rankOneSchurUpdate_apply {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) (p i j : Fin c) :
    rankOneSchurUpdate H p i j = H i j - H i p * H p j / H p p := by rfl

/-- State for the SSQR inner procedure: adds a sparse floating-point outlier matrix tracking
clipped/overflowed elements. -/
structure SSQRState (c r : ℕ) where
  /-- Current residual weight matrix `W`. -/
  res : Matrix (Fin c) (Fin r) ℝ
  /-- Current quantized integer matrix `Z`. -/
  intW : Matrix (Fin c) (Fin r) ℤ
  /-- Current sparse floating-point outlier matrix `Ξ`. -/
  outlier : Matrix (Fin c) (Fin r) ℝ
  /-- Current dequantized weight matrix `Q`. -/
  dequant : Matrix (Fin c) (Fin r) ℝ

/-- One step of the SSQR inner procedure at coordinate `j`. -/
noncomputable def ssqrInnerStep {c r : ℕ} (L : Matrix (Fin c) (Fin c) ℝ)
    (S : Matrix (Fin c) (Fin r) ℝ) (rndClip rndUnclipped : RoundingFn) (j : Fin c)
    (st : SSQRState c r) : SSQRState c r :=
  let zeta : Fin r → ℝ := fun col ↦ st.res j col / S j col
  let zRow : Fin r → ℤ := roundVec rndClip zeta
  let xiRow : Fin r → ℝ := fun col ↦
    if zRow col ≠ rndUnclipped (zeta col) then st.res j col - (zRow col : ℝ) * S j col else 0
  let Z' := Matrix.of fun a b ↦ if a = j then zRow b else st.intW a b
  let Xi' := setRow st.outlier j xiRow
  let Q' := setRow st.dequant j (fun col ↦ (zRow col : ℝ) * S j col + xiRow col)
  let eps : Fin r → ℝ := fun col ↦ Q' j col - st.res j col
  let W' := st.res + colMulRow (fun a ↦ L a j) eps
  ⟨W', Z', Xi', Q'⟩

/-- Definitional expansion of `ssqrInnerStep`. -/
theorem ssqrInnerStep_def {c r : ℕ} (L : Matrix (Fin c) (Fin c) ℝ)
    (S : Matrix (Fin c) (Fin r) ℝ) (rndClip rndUnclipped : RoundingFn) (j : Fin c)
    (st : SSQRState c r) :
    ssqrInnerStep L S rndClip rndUnclipped j st =
      let zeta : Fin r → ℝ := fun col ↦ st.res j col / S j col
      let zRow : Fin r → ℤ := roundVec rndClip zeta
      let xiRow : Fin r → ℝ := fun col ↦
        if zRow col ≠ rndUnclipped (zeta col) then
          st.res j col - (zRow col : ℝ) * S j col
        else 0
      let Z' := Matrix.of fun a b ↦ if a = j then zRow b else st.intW a b
      let Xi' := setRow st.outlier j xiRow
      let Q' := setRow st.dequant j (fun col ↦ (zRow col : ℝ) * S j col + xiRow col)
      let eps : Fin r → ℝ := fun col ↦ Q' j col - st.res j col
      let W' := st.res + colMulRow (fun a ↦ L a j) eps
      ⟨W', Z', Xi', Q'⟩ := by rfl

/-- Forward iteration `j = 0 .. k - 1` for the SSQR inner procedure. -/
noncomputable def runSSQRForward {c r : ℕ}
    (step : Fin c → SSQRState c r → SSQRState c r) :
    (k : ℕ) → k ≤ c → SSQRState c r → SSQRState c r
  | 0, _, st => st
  | k + 1, hk, st => step ⟨k, hk⟩ (runSSQRForward step k (Nat.le_of_lt hk) st)

@[simp]
theorem runSSQRForward_zero {c r : ℕ} (step : Fin c → SSQRState c r → SSQRState c r)
    (h0 : 0 ≤ c) (st : SSQRState c r) :
    runSSQRForward step 0 h0 st = st := by rfl

@[simp]
theorem runSSQRForward_succ {c r : ℕ} (step : Fin c → SSQRState c r → SSQRState c r)
    (k : ℕ) (hk : k + 1 ≤ c) (st : SSQRState c r) :
    runSSQRForward step (k + 1) hk st =
      step ⟨k, hk⟩ (runSSQRForward step k (Nat.le_of_lt hk) st) := by rfl

/-- Unpermuted SSQR inner procedure (`P = I`): runs forward using `L = LDL.lower (H⁻¹)`. -/
noncomputable def ssqrInnerOriginal {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) {damp : ℝ} (hdamp : 0 < damp)
    (rndClip rndUnclipped : RoundingFn) :
    Matrix (Fin c) (Fin r) ℤ × Matrix (Fin c) (Fin r) ℝ × Matrix (Fin c) (Fin r) ℝ :=
  let H := dampedHessian X damp
  let hHinv : H⁻¹.PosDef := (posDef_dampedHessian X hdamp).inv
  let L := LDL.lower hHinv
  let out := runSSQRForward (ssqrInnerStep L S rndClip rndUnclipped) c le_rfl ⟨W, 0, 0, W⟩
  (out.intW, out.outlier, out.dequant)

/-- Definitional expansion of `ssqrInnerOriginal`. -/
theorem ssqrInnerOriginal_def {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) {damp : ℝ} (hdamp : 0 < damp)
    (rndClip rndUnclipped : RoundingFn) :
    ssqrInnerOriginal X W S hdamp rndClip rndUnclipped =
      let H := dampedHessian X damp
      let hHinv : H⁻¹.PosDef := (posDef_dampedHessian X hdamp).inv
      let L := LDL.lower hHinv
      let out := runSSQRForward (ssqrInnerStep L S rndClip rndUnclipped) c le_rfl ⟨W, 0, 0, W⟩
      (out.intW, out.outlier, out.dequant) := by rfl

/-- Full SSQR inner procedure with coordinate permutation `σ : Equiv.Perm (Fin c)`. -/
noncomputable def ssqrInnerAlg {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rndClip rndUnclipped : RoundingFn) :
    Matrix (Fin c) (Fin r) ℤ × Matrix (Fin c) (Fin r) ℝ × Matrix (Fin c) (Fin r) ℝ :=
  let P := σ.permMatrix ℝ
  let Pℤ := σ.permMatrix ℤ
  let res := ssqrInnerOriginal (X * P) (Pᵀ * W) (Pᵀ * S) hdamp rndClip rndUnclipped
  (Pℤ * res.1, P * res.2.1, P * res.2.2)

/-- Definitional expansion of `ssqrInnerAlg`. -/
theorem ssqrInnerAlg_def {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rndClip rndUnclipped : RoundingFn) :
    ssqrInnerAlg X W S σ hdamp rndClip rndUnclipped =
      let P := σ.permMatrix ℝ
      let Pℤ := σ.permMatrix ℤ
      let res := ssqrInnerOriginal (X * P) (Pᵀ * W) (Pᵀ * S) hdamp rndClip rndUnclipped
      (Pℤ * res.1, P * res.2.1, P * res.2.2) := by rfl

/-- State for the Min-Pivot greedy Schur-complement ordering: remaining unpivoted index set `J`,
current Schur-updated matrix `H`, and accumulated permutation matrix `T`. -/
structure MinPivotState (c : ℕ) where
  /-- Remaining unpivoted indices `J ⊆ Fin c`. -/
  active : Finset (Fin c)
  /-- Current Schur-complemented matrix `H`. -/
  mat : Matrix (Fin c) (Fin c) ℝ
  /-- Output permutation matrix `T` accumulated column by column. -/
  permMat : Matrix (Fin c) (Fin c) ℝ

/-- Choose the smallest index `j' ∈ J` attaining the minimum diagonal `H j' j'` (breaking ties
deterministically by `Fin c` order). -/
noncomputable def chooseMinPivot {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) {J : Finset (Fin c)}
    (hJ : J.Nonempty) : Fin c :=
  let minVal : ℝ := (J.image (fun i ↦ H i i)).min' (hJ.image _)
  (J.filter (fun i ↦ H i i = minVal)).min' (by
    obtain ⟨a, ha, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem (J.image (fun i ↦ H i i)) _)
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hmin⟩⟩)

/-- Definitional expansion of `chooseMinPivot`. -/
theorem chooseMinPivot_def {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) {J : Finset (Fin c)}
    (hJ : J.Nonempty) :
    chooseMinPivot H hJ =
      let minVal : ℝ := (J.image (fun i ↦ H i i)).min' (hJ.image _)
      (J.filter (fun i ↦ H i i = minVal)).min' (by
        obtain ⟨a, ha, hmin⟩ :=
          Finset.mem_image.mp (Finset.min'_mem (J.image (fun i ↦ H i i)) _)
        exact ⟨a, Finset.mem_filter.mpr ⟨ha, hmin⟩⟩) := by rfl

/-- One step of the Min-Pivot greedy Schur-complement loop at column `j : Fin c` when `st.active`
is nonempty. -/
noncomputable def minPivotStep {c : ℕ} (j : Fin c) (st : MinPivotState c)
    (hJ : st.active.Nonempty) : MinPivotState c :=
  let p := chooseMinPivot st.mat hJ
  let H' := rankOneSchurUpdate st.mat p
  let T' := Matrix.of fun a b ↦ if a = p ∧ b = j then 1 else st.permMat a b
  ⟨st.active.erase p, H', T'⟩

/-- Definitional expansion of `minPivotStep`. -/
theorem minPivotStep_def {c : ℕ} (j : Fin c) (st : MinPivotState c)
    (hJ : st.active.Nonempty) :
    minPivotStep j st hJ =
      let p := chooseMinPivot st.mat hJ
      let H' := rankOneSchurUpdate st.mat p
      let T' := Matrix.of fun a b ↦ if a = p ∧ b = j then 1 else st.permMat a b
      ⟨st.active.erase p, H', T'⟩ := by rfl

/-- Forward loop `j = 0 .. k - 1` for the Min-Pivot greedy Schur-complement ordering. -/
noncomputable def minPivotLoop {c : ℕ} : (k : ℕ) → k ≤ c → MinPivotState c → MinPivotState c
  | 0, _, st => st
  | k + 1, hk, st =>
      let prev := minPivotLoop k (Nat.le_of_lt hk) st
      if hJ : prev.active.Nonempty then
        minPivotStep ⟨k, hk⟩ prev hJ
      else
        prev

@[simp]
theorem minPivotLoop_zero {c : ℕ} (h0 : 0 ≤ c) (st : MinPivotState c) :
    minPivotLoop 0 h0 st = st := by rfl

@[simp]
theorem minPivotLoop_succ {c : ℕ} (k : ℕ) (hk : k + 1 ≤ c) (st : MinPivotState c) :
    minPivotLoop (k + 1) hk st =
      let prev := minPivotLoop k (Nat.le_of_lt hk) st
      if hJ : prev.active.Nonempty then
        minPivotStep ⟨k, hk⟩ prev hJ
      else
        prev := by rfl

/-- Full Min-Pivot greedy Schur-complement ordering returning the `{0, 1}` permutation
matrix `T`. -/
noncomputable def minPivotOrder {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) :
    Matrix (Fin c) (Fin c) ℝ :=
  (minPivotLoop c le_rfl ⟨Finset.univ, H, 0⟩).permMat

/-- Definitional expansion of `minPivotOrder`. -/
theorem minPivotOrder_def {c : ℕ} (H : Matrix (Fin c) (Fin c) ℝ) :
    minPivotOrder H = (minPivotLoop c le_rfl ⟨Finset.univ, H, 0⟩).permMat := by rfl

end OBQMinPivotAndSSQR

end Papers.arxiv_2507_18553

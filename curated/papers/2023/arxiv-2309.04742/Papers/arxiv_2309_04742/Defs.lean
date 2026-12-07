module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Bhandari, Jakiw Pidstrigach,
   Sebastian Reich, "Affine Invariant ensemble transform methods to improve predictive uncertainty
   in neural networks", arXiv:2309.04742 (v1, 2023-09-09), https://arxiv.org/abs/2309.04742.
   Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Matrix Norms, Positive-Semidefinite Inequalities, and Binary Logistic Regression

Foundational matrix norm comparisons, positive-semidefinite trace inequalities, and binary
logistic regression calculus for Diksha Bhandari, Jakiw Pidstrigach, and Sebastian Reich,
*Affine Invariant ensemble transform methods to improve predictive uncertainty in neural networks*
(`arXiv:2309.04742v1`, Sections 1.1 and 2.1):

1. **Matrix norms and positive-semidefinite inequalities**: explicit operator and Frobenius norms
   (`matOpNorm`, `matFrobNorm`) on real matrices, trace-Frobenius bounds `‖P‖_Fr ≤ tr(P)` and
   `‖P‖_Fr^3 ≤ √D · tr(P^3)` for positive-semidefinite `P`, and trace nonnegativity of PSD
   products.
2. **Sigmoid activation and binary logistic regression (`Section 1.1`, `Section 2.1`)**:
   `Real.sigmoid`, `logisticProb` ($y(\theta)$), `logisticWeightMat` ($R(\theta)$), `logisticLoss`
   ($\Psi(\theta)$), `logisticGrad` ($\nabla_\theta \Psi(\theta)$), and `logisticHess`
   ($D^2_\theta \Psi(\theta)$), together with bounds, global Lipschitz constants, exact gradient
   and Hessian derivatives, positive semidefiniteness, and convexity.

## Main declarations

- `Papers.arxiv_2309_04742.matOpNorm`, `Papers.arxiv_2309_04742.matFrobNorm`,
  `Papers.arxiv_2309_04742.matOpNorm_le_matFrobNorm`,
  `Papers.arxiv_2309_04742.matFrobNorm_le_sqrt_card_mul_matOpNorm`,
  `Papers.arxiv_2309_04742.matFrobNorm_le_trace_of_posSemidef`,
  `Papers.arxiv_2309_04742.trace_mul_nonneg_of_posSemidef`,
  `Papers.arxiv_2309_04742.matFrobNorm_pow_three_le_sqrt_card_mul_trace`.
- `Papers.arxiv_2309_04742.sigmoid_mul_one_sub_le`,
  `Papers.arxiv_2309_04742.lipschitzWith_sigmoid`,
  `Papers.arxiv_2309_04742.lipschitzWith_sigmoid_mul_one_sub`,
  `Papers.arxiv_2309_04742.featureCol`, `Papers.arxiv_2309_04742.logisticProb`,
  `Papers.arxiv_2309_04742.logisticWeightMat`, `Papers.arxiv_2309_04742.logisticLoss`,
  `Papers.arxiv_2309_04742.logisticGrad`, `Papers.arxiv_2309_04742.logisticHess`,
  `Papers.arxiv_2309_04742.hasGradientAt_logisticLoss`,
  `Papers.arxiv_2309_04742.hasFDerivAt_logisticGrad`,
  `Papers.arxiv_2309_04742.convexOn_logisticLoss`,
  `Papers.arxiv_2309_04742.norm_logisticGrad_sub_le`,
  `Papers.arxiv_2309_04742.matOpNorm_logisticHess_le`,
  `Papers.arxiv_2309_04742.matOpNorm_logisticHess_sub_le`.

## Source correspondence

- `journal.tex` (`arXiv:2309.04742v1`):
  - Section 1.1 (`\label{sec:logistic_regression}`, lines 129–167): `Real.sigmoid`,
    `logisticProb`, `logisticLoss`.
  - Section 2.1 (`\label{sec:homotopy_som}`, lines 231–245): `logisticGrad`, `logisticHess`,
    `logisticWeightMat`.

## Formalization notes

None in the declarations of this module (see `Papers/arxiv_2309_04742/README.md` under
`## Formalization Notes` and `Papers/arxiv_2309_04742/Errata.lean` for Section 3.1 display
sign discrepancies in the compiled source).
-/

public section

noncomputable section

open Real
open scoped BigOperators Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2309_04742

/-! ### 1. Matrix Norms and Positive-Semidefinite Inequalities -/

section MatrixNorms

section MatOpNorm

open scoped Matrix.Norms.L2Operator

/-- Euclidean $\ell^2$ operator norm `‖A‖_op` of a real matrix `A : Matrix m n ℝ`. -/
def matOpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ℝ :=
  ‖A‖

/-- Definitional unfolding of `matOpNorm`. -/
theorem matOpNorm_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    matOpNorm A =
      @Norm.norm (Matrix m n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A :=
  (rfl)

@[simp]
theorem matOpNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : 0 ≤ matOpNorm A :=
  norm_nonneg A

@[simp]
theorem matOpNorm_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    matOpNorm (0 : Matrix m n ℝ) = 0 :=
  norm_zero

/-- The Euclidean operator norm of a square matrix `A` equals the operator norm of
`A.toEuclideanCLM`. -/
theorem matOpNorm_eq_opNorm_toEuclideanCLM {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    matOpNorm A = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ :=
  (Matrix.l2_opNorm_toEuclideanCLM A).symm

/-- The Euclidean operator norm of a rectangular matrix `A` equals the operator norm of
`A.toEuclideanLin.toContinuousLinearMap`. -/
theorem matOpNorm_eq_opNorm_toContinuousLinearMap {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    matOpNorm A = ‖A.toEuclideanLin.toContinuousLinearMap‖ :=
  Matrix.l2_opNorm_def A

/-- Action of `A.toEuclideanLin` is bounded in Euclidean norm by `matOpNorm A * ‖x‖`. -/
theorem norm_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin x‖ ≤ matOpNorm A * ‖x‖ :=
  A.l2_opNorm_mulVec x

/-- Submultiplicativity of the Euclidean operator norm on matrices. -/
theorem matOpNorm_mul_le {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    matOpNorm (A * B) ≤ matOpNorm A * matOpNorm B :=
  Matrix.l2_opNorm_mul A B

/-- Triangle inequality for `matOpNorm`. -/
theorem matOpNorm_add_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) : matOpNorm (A + B) ≤ matOpNorm A + matOpNorm B :=
  norm_add_le A B

/-- Triangle inequality for `matOpNorm` on differences. -/
theorem matOpNorm_sub_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) : matOpNorm (A - B) ≤ matOpNorm A + matOpNorm B :=
  norm_sub_le A B

/-- Homogeneity of `matOpNorm` under scalar multiplication. -/
@[simp]
theorem matOpNorm_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (c : ℝ) (A : Matrix m n ℝ) : matOpNorm (c • A) = |c| * matOpNorm A := by
  simpa [matOpNorm_def, Real.norm_eq_abs] using norm_smul c A

/-- Negation invariance of `matOpNorm`. -/
@[simp]
theorem matOpNorm_neg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : matOpNorm (-A) = matOpNorm A :=
  norm_neg A

/-- Transposition preserves `matOpNorm`. -/
@[simp]
theorem matOpNorm_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    matOpNorm Aᵀ = matOpNorm A := by
  simpa [matOpNorm_def] using Matrix.l2_opNorm_conjTranspose A

/-- Every matrix entry is bounded in absolute value by `matOpNorm A`. -/
theorem abs_apply_le_matOpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ matOpNorm A := by
  simpa [matOpNorm_def, Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm A i j

/-- Operator norm of a diagonal matrix with entries bounded in absolute value by `C ≥ 0`. -/
theorem matOpNorm_diagonal_le {n : Type*} [Fintype n] [DecidableEq n]
    {v : n → ℝ} {C : ℝ} (hC : 0 ≤ C) (hv : ∀ i, |v i| ≤ C) :
    matOpNorm (Matrix.diagonal v) ≤ C := by
  rw [matOpNorm_def, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hC).2 fun i ↦ by simpa [Real.norm_eq_abs] using hv i

end MatOpNorm

section MatFrobNorm

open scoped Matrix.Norms.Frobenius

/-- Frobenius norm `‖A‖_Fr` of a real matrix `A : Matrix m n ℝ`. -/
def matFrobNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ‖A‖

/-- Definitional unfolding of `matFrobNorm`. -/
theorem matFrobNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    matFrobNorm A =
      @Norm.norm (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm A :=
  (rfl)

@[simp]
theorem matFrobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : 0 ≤ matFrobNorm A :=
  norm_nonneg A

@[simp]
theorem matFrobNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    matFrobNorm (0 : Matrix m n ℝ) = 0 :=
  norm_zero

/-- The Frobenius norm is at most `√|n|` times the Euclidean operator norm. -/
theorem matFrobNorm_le_sqrt_card_mul_matOpNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    matFrobNorm A ≤ Real.sqrt (Fintype.card n : ℝ) * matOpNorm A :=
  Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm A

/-- Squared Frobenius norm as the sum of squared entries. -/
theorem matFrobNorm_sq_eq_sum {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    matFrobNorm A ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [matFrobNorm_def, norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul,
    RCLike.re_to_real]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Squared Frobenius norm as `trace (Aᵀ * A)`. -/
theorem matFrobNorm_sq_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    matFrobNorm A ^ 2 = (Aᵀ * A).trace := by
  rw [matFrobNorm_def, norm_sq_eq_re_inner (𝕜 := ℝ),
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
    RCLike.re_to_real]

/-- Squared Frobenius norm as `trace (A * Aᵀ)`. -/
theorem matFrobNorm_sq_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    matFrobNorm A ^ 2 = (A * Aᵀ).trace := by
  rw [matFrobNorm_sq_eq_trace, Matrix.trace_mul_comm]

/-- Submultiplicativity of the Frobenius norm. -/
theorem matFrobNorm_mul_le {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    matFrobNorm (A * B) ≤ matFrobNorm A * matFrobNorm B :=
  Matrix.frobenius_norm_mul A B

/-- Homogeneity of `matFrobNorm` under scalar multiplication. -/
@[simp]
theorem matFrobNorm_smul {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A : Matrix m n ℝ) : matFrobNorm (c • A) = |c| * matFrobNorm A := by
  simpa [matFrobNorm_def, Real.norm_eq_abs] using norm_smul c A

/-- Every matrix entry is bounded in absolute value by `matFrobNorm A`. -/
theorem abs_apply_le_matFrobNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ matFrobNorm A := by
  simpa [matFrobNorm_def, Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm A i j

/-- Frobenius norm of a diagonal matrix. -/
theorem matFrobNorm_diagonal {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℝ) :
    matFrobNorm (Matrix.diagonal v) = Real.sqrt (∑ i, v i ^ 2) := by
  rw [← Real.sqrt_sq (matFrobNorm_nonneg _), matFrobNorm_sq_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hij
    simp [Matrix.diagonal_apply_ne _ hij.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

end MatFrobNorm

/-- The Euclidean operator norm is at most the Frobenius norm. -/
theorem matOpNorm_le_matFrobNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : matOpNorm A ≤ matFrobNorm A := by
  rw [matOpNorm_eq_opNorm_toContinuousLinearMap]
  refine ContinuousLinearMap.opNorm_le_bound _ (matFrobNorm_nonneg A) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (matFrobNorm_nonneg A) (norm_nonneg x))).mp ?_
  rw [mul_pow, matFrobNorm_sq_eq_sum, Finset.sum_mul, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Real.norm_eq_abs, sq_abs]
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [Real.norm_eq_abs, sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) (fun j ↦ x j)

/-- Principal $2 \times 2$ determinant inequality `(A i j)^2 ≤ A i i * A j j` for PSD matrices. -/
theorem sq_apply_le_diag_mul_diag_of_posSemidef {n : Type*}
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (i j : n) :
    A i j ^ 2 ≤ A i i * A j j := by
  classical
  rcases eq_or_ne i j with rfl | hij
  · ring_nf; exact le_rfl
  have hsymm : A j i = A i j := by
    have := congrFun (congrFun hA.isHermitian.eq i) j
    simpa using this
  have hquad : ∀ x y : ℝ, 0 ≤ x ^ 2 * A i i + 2 * x * y * A i j + y ^ 2 * A j j := by
    intro x y
    let v : n →₀ ℝ := Finsupp.single i x + Finsupp.single j y
    have h := hA.2 v
    have hsupp : v.support ⊆ ({i, j} : Finset n) := by
      intro r hr
      rcases Finset.mem_union.mp (Finsupp.support_add hr) with hr1 | hr2
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hr1)]
        exact Finset.mem_insert_self i {j}
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hr2)]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    have hinner : ∀ (r : n) (xr : ℝ),
        (v.sum fun s xs ↦ star xr * A r s * xs) = xr * (A r i * x + A r j * y) := by
      intro r xr
      rw [Finsupp.sum_of_support_subset v hsupp _ (fun _ _ ↦ by simp), Finset.sum_pair hij]
      simp only [v, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, hij, hij.symm,
        ↓reduceIte, star_trivial, add_zero, zero_add]
      ring
    have hexp : (v.sum fun r xr ↦ v.sum fun s xs ↦ star xr * A r s * xs) =
        x ^ 2 * A i i + 2 * x * y * A i j + y ^ 2 * A j j := by
      rw [Finsupp.sum_of_support_subset v hsupp _ (fun _ _ ↦ by simp), Finset.sum_pair hij,
        hinner, hinner]
      simp only [v, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, hij, hij.symm,
        ↓reduceIte, hsymm, add_zero, zero_add]
      ring
    linarith
  have hii : 0 ≤ A i i := hA.diag_nonneg
  have hjj : 0 ≤ A j j := hA.diag_nonneg
  rcases hjj.eq_or_lt with hjj0 | hjj_pos
  · by_contra! hne
    have hpos_ij : 0 < A i j ^ 2 := by nlinarith
    have hquad' := hquad (A i j) (-(A i i + 1))
    rw [← hjj0] at hquad'
    nlinarith [mul_pos hpos_ij (show (0 : ℝ) < A i i + 2 by linarith)]
  · have h := hquad (A j j) (-A i j)
    have hid : (A j j) ^ 2 * A i i + 2 * (A j j) * (-A i j) * A i j + (-A i j) ^ 2 * A j j =
        A j j * (A i i * A j j - A i j ^ 2) := by ring
    rw [hid] at h
    have hdiff : 0 ≤ A i i * A j j - A i j ^ 2 := nonneg_of_mul_nonneg_right h hjj_pos
    linarith

/-- For any positive-semidefinite real matrix `P`, `matFrobNorm P ≤ P.trace`. -/
theorem matFrobNorm_le_trace_of_posSemidef {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) : matFrobNorm P ≤ P.trace := by
  refine (sq_le_sq₀ (matFrobNorm_nonneg P) hP.trace_nonneg).mp ?_
  rw [matFrobNorm_sq_eq_sum]
  calc
    ∑ i, ∑ j, P i j ^ 2 ≤ ∑ i, ∑ j, P i i * P j j :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        sq_apply_le_diag_mul_diag_of_posSemidef hP i j
    _ = P.trace ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq, Matrix.trace, Matrix.diag_apply]

/-- The trace of the product of two positive-semidefinite real matrices is nonnegative. -/
theorem trace_mul_nonneg_of_posSemidef {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  classical
  let S := CFC.sqrt A
  have hS : S * Sᵀ = A := hA.sqrt_mul_transpose_sqrt
  have htr : (A * B).trace = (Sᵀ * B * S).trace := by
    rw [← hS, Matrix.mul_assoc, Matrix.trace_mul_comm S (Sᵀ * B)]
  have hPSD : (Sᵀ * B * S).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hB.conjTranspose_mul_mul_same S
  rw [htr]
  exact hPSD.trace_nonneg

open scoped Matrix.Norms.Frobenius in
/-- For a positive-semidefinite matrix `P : Matrix n n ℝ`,
`matFrobNorm P ^ 3 ≤ √(card n) * (P * P * P).trace`. -/
theorem matFrobNorm_pow_three_le_sqrt_card_mul_trace {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    matFrobNorm P ^ 3 ≤ Real.sqrt (Fintype.card n : ℝ) * (P * P * P).trace := by
  classical
  let S := CFC.sqrt P
  have hS_symm : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg P)).isHermitian.eq
  have hSS : S * S = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  have hS_sq : matFrobNorm S ^ 2 = P.trace := by
    rw [matFrobNorm_sq_eq_trace, hS_symm, hSS]
  have hSP_sq : matFrobNorm (S * P) ^ 2 = (P * P * P).trace := by
    rw [matFrobNorm_sq_eq_trace, Matrix.transpose_mul, hS_symm,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, hP.isHermitian.eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc S S P, hSS, Matrix.mul_assoc,
      Matrix.trace_mul_comm, Matrix.mul_assoc]
  have hinner1 : matFrobNorm P ^ 2 = @inner ℝ (Matrix n n ℝ) _ S (S * P) := by
    rw [matFrobNorm_sq_eq_trace, ← Matrix.conjTranspose_eq_transpose_of_trivial, hP.isHermitian.eq,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, hS_symm, ← Matrix.mul_assoc, hSS]
  have hcs1 : matFrobNorm P ^ 2 ≤ matFrobNorm S * matFrobNorm (S * P) := by
    rw [hinner1]
    exact real_inner_le_norm S (S * P)
  have htr_le : P.trace ≤ Real.sqrt (Fintype.card n : ℝ) * matFrobNorm P := by
    have hinner2 : P.trace = @inner ℝ (Matrix n n ℝ) _ (1 : Matrix n n ℝ) P := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_one,
        Matrix.one_mul]
    rw [hinner2, ← Matrix.frobenius_norm_one (𝕜 := ℝ) (n := n)]
    exact real_inner_le_norm (1 : Matrix n n ℝ) P
  have hpow4 : matFrobNorm P ^ 4 ≤
      (Real.sqrt (Fintype.card n : ℝ) * matFrobNorm P) * (P * P * P).trace := by
    calc
      matFrobNorm P ^ 4 = (matFrobNorm P ^ 2) ^ 2 := by ring
      _ ≤ (matFrobNorm S * matFrobNorm (S * P)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hcs1 2
      _ = matFrobNorm S ^ 2 * matFrobNorm (S * P) ^ 2 := by ring
      _ = P.trace * (P * P * P).trace := by rw [hS_sq, hSP_sq]
      _ ≤ (Real.sqrt (Fintype.card n : ℝ) * matFrobNorm P) * (P * P * P).trace := by
        gcongr
        rw [← hSP_sq]
        exact sq_nonneg _
  rcases (matFrobNorm_nonneg P).eq_or_lt with h0 | hpos
  · rw [← h0, zero_pow (by norm_num)]
    have hP3 : 0 ≤ (P * P * P).trace := by
      rw [← hSP_sq]
      exact sq_nonneg _
    exact mul_nonneg (Real.sqrt_nonneg _) hP3
  · have hpow4' : matFrobNorm P * matFrobNorm P ^ 3 ≤
        matFrobNorm P * (Real.sqrt (Fintype.card n : ℝ) * (P * P * P).trace) := by
      linarith [show matFrobNorm P ^ 4 = matFrobNorm P * matFrobNorm P ^ 3 by ring,
        show (Real.sqrt (Fintype.card n : ℝ) * matFrobNorm P) * (P * P * P).trace =
          matFrobNorm P * (Real.sqrt (Fintype.card n : ℝ) * (P * P * P).trace) by ring]
    exact le_of_mul_le_mul_left hpow4' hpos

end MatrixNorms

/-! ### 2. Sigmoid Activation and Binary Logistic Regression (`Section 1.1`, `Section 2.1`) -/

section LogisticRegression

theorem sigmoid_mul_one_sub_pos (z : ℝ) : 0 < Real.sigmoid z * (1 - Real.sigmoid z) :=
  mul_pos (Real.sigmoid_pos z) (sub_pos.mpr (Real.sigmoid_lt_one z))

theorem sigmoid_mul_one_sub_nonneg (z : ℝ) : 0 ≤ Real.sigmoid z * (1 - Real.sigmoid z) :=
  (sigmoid_mul_one_sub_pos z).le

theorem sigmoid_mul_one_sub_le (z : ℝ) : Real.sigmoid z * (1 - Real.sigmoid z) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (Real.sigmoid z - 1 / 2)]

/-- `Real.sigmoid` is globally `(1 / 4)`-Lipschitz. -/
theorem lipschitzWith_sigmoid : LipschitzWith (1 / 4 : NNReal) Real.sigmoid := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun z ↦ (Real.hasDerivAt_sigmoid z).differentiableAt)
    fun z ↦ ?_
  rw [Real.deriv_sigmoid, Real.nnNorm_of_nonneg (sigmoid_mul_one_sub_nonneg z)]
  exact NNReal.coe_le_coe.mp (by simpa using sigmoid_mul_one_sub_le z)

/-- The derivative `z ↦ Real.sigmoid z * (1 - Real.sigmoid z)` is globally `(1 / 4)`-Lipschitz. -/
theorem lipschitzWith_sigmoid_mul_one_sub :
    LipschitzWith (1 / 4 : NNReal) (fun z ↦ Real.sigmoid z * (1 - Real.sigmoid z)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  have hid : Real.sigmoid x * (1 - Real.sigmoid x) - Real.sigmoid y * (1 - Real.sigmoid y) =
      (1 - (Real.sigmoid x + Real.sigmoid y)) * (Real.sigmoid x - Real.sigmoid y) := by ring
  rw [hid, abs_mul]
  have h1 : |1 - (Real.sigmoid x + Real.sigmoid y)| ≤ 1 := by
    rw [abs_le]
    constructor <;>
      linarith [Real.sigmoid_nonneg x, Real.sigmoid_nonneg y, Real.sigmoid_le_one x,
        Real.sigmoid_le_one y]
  have h2 : |Real.sigmoid x - Real.sigmoid y| ≤ (1 / 4 : ℝ) * |x - y| := by
    simpa [Real.dist_eq] using lipschitzWith_sigmoid.dist_le_mul x y
  calc
    |1 - (Real.sigmoid x + Real.sigmoid y)| * |Real.sigmoid x - Real.sigmoid y|
        ≤ 1 * ((1 / 4 : ℝ) * |x - y|) :=
          mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = ((1 / 4 : NNReal) : ℝ) * |x - y| := by norm_num

variable {D N : ℕ}

/-- The $n$-th feature column $\phi^n \in \mathbb{R}^D$ of the design matrix
`Φ : Matrix (Fin D) (Fin N) ℝ`. -/
def featureCol (Φ : Matrix (Fin D) (Fin N) ℝ) (n : Fin N) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 (fun i ↦ Φ i n)

theorem featureCol_def (Φ : Matrix (Fin D) (Fin N) ℝ) (n : Fin N) :
    featureCol Φ n = WithLp.toLp 2 (fun i ↦ Φ i n) := (rfl)

@[simp]
theorem featureCol_apply (Φ : Matrix (Fin D) (Fin N) ℝ) (n : Fin N) (i : Fin D) :
    featureCol Φ n i = Φ i n := (rfl)

/-- The inner product `⟪θ, featureCol Φ n⟫` equals `(Φᵀ *ᵥ θ.ofLp) n`. -/
theorem inner_featureCol (Φ : Matrix (Fin D) (Fin N) ℝ) (θ : EuclideanSpace ℝ (Fin D))
    (n : Fin N) :
    ⟪θ, featureCol Φ n⟫ = (Φᵀ.mulVec θ.ofLp) n := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, featureCol_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply]

/-- Euclidean norm squared of `featureCol Φ n`. -/
theorem norm_featureCol_sq (Φ : Matrix (Fin D) (Fin N) ℝ) (n : Fin N) :
    ‖featureCol Φ n‖ ^ 2 = ∑ i : Fin D, Φ i n ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Sum of squared norms of all feature columns equals `matFrobNorm Φ ^ 2`. -/
theorem sum_norm_featureCol_sq (Φ : Matrix (Fin D) (Fin N) ℝ) :
    ∑ n : Fin N, ‖featureCol Φ n‖ ^ 2 = matFrobNorm Φ ^ 2 := by
  simp_rw [norm_featureCol_sq, matFrobNorm_sq_eq_sum]
  exact Finset.sum_comm

/-- Predicted class-1 probability vector `y(θ) ∈ ℝ^N` with `y_n(θ) = σ(⟨θ, φ^n⟩)`
(`eqn:y`, `eqn:prob`). -/
def logisticProb (Φ : Matrix (Fin D) (Fin N) ℝ) (θ : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun n ↦ Real.sigmoid ⟪θ, featureCol Φ n⟫

theorem logisticProb_def (Φ : Matrix (Fin D) (Fin N) ℝ) (θ : EuclideanSpace ℝ (Fin D)) :
    logisticProb Φ θ = WithLp.toLp 2 fun n ↦ Real.sigmoid ⟪θ, featureCol Φ n⟫ := (rfl)

@[simp]
theorem logisticProb_apply (Φ : Matrix (Fin D) (Fin N) ℝ) (θ : EuclideanSpace ℝ (Fin D))
    (n : Fin N) :
    logisticProb Φ θ n = Real.sigmoid ⟪θ, featureCol Φ n⟫ := (rfl)

theorem logisticProb_pos (Φ : Matrix (Fin D) (Fin N) ℝ) (θ : EuclideanSpace ℝ (Fin D))
    (n : Fin N) : 0 < logisticProb Φ θ n :=
  Real.sigmoid_pos _

theorem logisticProb_lt_one (Φ : Matrix (Fin D) (Fin N) ℝ) (θ : EuclideanSpace ℝ (Fin D))
    (n : Fin N) : logisticProb Φ θ n < 1 :=
  Real.sigmoid_lt_one _

/-- Global Euclidean norm bound `‖y(θ)‖ ≤ √N`. -/
theorem norm_logisticProb_le (Φ : Matrix (Fin D) (Fin N) ℝ) (θ : EuclideanSpace ℝ (Fin D)) :
    ‖logisticProb Φ θ‖ ≤ Real.sqrt N := by
  refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg N)]
  calc
    ∑ n : Fin N, ‖logisticProb Φ θ n‖ ^ 2
        ≤ ∑ _n : Fin N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [Real.norm_of_nonneg (logisticProb_pos Φ θ n).le]
          nlinarith [logisticProb_pos Φ θ n, logisticProb_lt_one Φ θ n]
    _ = N := by simp

/-- Global Lipschitz bound `‖y(θ₁) - y(θ₂)‖ ≤ (1 / 4) * matFrobNorm Φ * ‖θ₁ - θ₂‖`. -/
theorem norm_logisticProb_sub_le (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin D)) :
    ‖logisticProb Φ θ₁ - logisticProb Φ θ₂‖ ≤ (1 / 4 : ℝ) * matFrobNorm Φ * ‖θ₁ - θ₂‖ := by
  have hrhs : 0 ≤ (1 / 4 : ℝ) * matFrobNorm Φ * ‖θ₁ - θ₂‖ :=
    mul_nonneg (mul_nonneg (by norm_num) (matFrobNorm_nonneg Φ)) (norm_nonneg _)
  refine (sq_le_sq₀ (norm_nonneg _) hrhs).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ n : Fin N,
      ‖(logisticProb Φ θ₁ - logisticProb Φ θ₂) n‖ ^ 2 ≤
        (1 / 16 : ℝ) * ‖featureCol Φ n‖ ^ 2 * ‖θ₁ - θ₂‖ ^ 2 := fun n ↦ by
    rw [PiLp.sub_apply, Real.norm_eq_abs]
    have hsig : |logisticProb Φ θ₁ n - logisticProb Φ θ₂ n| ≤
        (1 / 4 : ℝ) * |⟪θ₁ - θ₂, featureCol Φ n⟫| := by
      rw [logisticProb_apply, logisticProb_apply, inner_sub_left]
      simpa [Real.dist_eq] using
        lipschitzWith_sigmoid.dist_le_mul ⟪θ₁, featureCol Φ n⟫ ⟪θ₂, featureCol Φ n⟫
    have hcs : |⟪θ₁ - θ₂, featureCol Φ n⟫| ≤ ‖θ₁ - θ₂‖ * ‖featureCol Φ n‖ :=
      abs_real_inner_le_norm (θ₁ - θ₂) (featureCol Φ n)
    have hcomb : |logisticProb Φ θ₁ n - logisticProb Φ θ₂ n| ≤
        (1 / 4 : ℝ) * ‖featureCol Φ n‖ * ‖θ₁ - θ₂‖ := by
      nlinarith
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcomb 2
    nlinarith
  calc
    ∑ n : Fin N, ‖(logisticProb Φ θ₁ - logisticProb Φ θ₂) n‖ ^ 2
        ≤ ∑ n : Fin N, (1 / 16 : ℝ) * ‖featureCol Φ n‖ ^ 2 * ‖θ₁ - θ₂‖ ^ 2 :=
          Finset.sum_le_sum fun n _ ↦ hterm n
    _ = (1 / 16 : ℝ) * (∑ n : Fin N, ‖featureCol Φ n‖ ^ 2) * ‖θ₁ - θ₂‖ ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = ((1 / 4 : ℝ) * matFrobNorm Φ * ‖θ₁ - θ₂‖) ^ 2 := by
          rw [sum_norm_featureCol_sq]
          ring

/-- Diagonal logistic Fisher weight matrix `R(θ) = diag(y_n(θ)(1 - y_n(θ))) ∈ ℝ^{N × N}`
(`equ:def_R`). -/
def logisticWeightMat (Φ : Matrix (Fin D) (Fin N) ℝ) (θ : EuclideanSpace ℝ (Fin D)) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun n ↦ logisticProb Φ θ n * (1 - logisticProb Φ θ n)

theorem logisticWeightMat_def (Φ : Matrix (Fin D) (Fin N) ℝ) (θ : EuclideanSpace ℝ (Fin D)) :
    logisticWeightMat Φ θ =
      Matrix.diagonal fun n ↦ logisticProb Φ θ n * (1 - logisticProb Φ θ n) :=
  (rfl)

@[simp]
theorem logisticWeightMat_apply_self (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) (n : Fin N) :
    logisticWeightMat Φ θ n n = logisticProb Φ θ n * (1 - logisticProb Φ θ n) := by
  simp [logisticWeightMat]

theorem logisticWeightMat_apply_ne (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) {i j : Fin N} (hij : i ≠ j) :
    logisticWeightMat Φ θ i j = 0 := by
  simp [logisticWeightMat, hij]

theorem isSymm_logisticWeightMat (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) :
    (logisticWeightMat Φ θ).IsSymm :=
  Matrix.isSymm_diagonal _

/-- `R(θ)` is strictly positive definite for every `θ ∈ ℝ^D`. -/
theorem posDef_logisticWeightMat (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) :
    (logisticWeightMat Φ θ).PosDef :=
  Matrix.PosDef.diagonal fun _ ↦ sigmoid_mul_one_sub_pos _

/-- `R(θ)` is positive semidefinite for every `θ ∈ ℝ^D`. -/
theorem posSemidef_logisticWeightMat (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) :
    (logisticWeightMat Φ θ).PosSemidef :=
  (posDef_logisticWeightMat Φ θ).posSemidef

/-- Global operator norm bound `matOpNorm (R θ) ≤ 1 / 4`. -/
theorem matOpNorm_logisticWeightMat_le (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) :
    matOpNorm (logisticWeightMat Φ θ) ≤ 1 / 4 := by
  refine matOpNorm_diagonal_le (by norm_num) fun n ↦ ?_
  rw [logisticProb_apply, abs_of_nonneg (sigmoid_mul_one_sub_nonneg _)]
  exact sigmoid_mul_one_sub_le _

/-- Global Frobenius norm bound `matFrobNorm (R θ) ≤ (1 / 4) * √N`. -/
theorem matFrobNorm_logisticWeightMat_le (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) :
    matFrobNorm (logisticWeightMat Φ θ) ≤ (1 / 4 : ℝ) * Real.sqrt N := by
  rw [logisticWeightMat, matFrobNorm_diagonal]
  have hrhs : 0 ≤ (1 / 4 : ℝ) * Real.sqrt N := by positivity
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) hrhs).mp ?_
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg N)]
  calc
    ∑ n : Fin N, (logisticProb Φ θ n * (1 - logisticProb Φ θ n)) ^ 2
        ≤ ∑ _n : Fin N, (1 / 4 : ℝ) ^ 2 :=
          Finset.sum_le_sum fun n _ ↦ pow_le_pow_left₀ (sigmoid_mul_one_sub_nonneg _)
            (sigmoid_mul_one_sub_le _) 2
    _ = (1 / 4 : ℝ) ^ 2 * N := by simp [mul_comm]

/-- Global Frobenius Lipschitz bound
`matFrobNorm (R θ₁ - R θ₂) ≤ (1 / 4) * matFrobNorm Φ * ‖θ₁ - θ₂‖`. -/
theorem matFrobNorm_logisticWeightMat_sub_le (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin D)) :
    matFrobNorm (logisticWeightMat Φ θ₁ - logisticWeightMat Φ θ₂) ≤
      (1 / 4 : ℝ) * matFrobNorm Φ * ‖θ₁ - θ₂‖ := by
  have hdiag : logisticWeightMat Φ θ₁ - logisticWeightMat Φ θ₂ =
      Matrix.diagonal fun n ↦
        logisticProb Φ θ₁ n * (1 - logisticProb Φ θ₁ n) -
        logisticProb Φ θ₂ n * (1 - logisticProb Φ θ₂ n) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [logisticWeightMat]
    · simp [logisticWeightMat, hij]
  rw [hdiag, matFrobNorm_diagonal]
  have hrhs : 0 ≤ (1 / 4 : ℝ) * matFrobNorm Φ * ‖θ₁ - θ₂‖ :=
    mul_nonneg (mul_nonneg (by norm_num) (matFrobNorm_nonneg Φ)) (norm_nonneg _)
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) hrhs).mp ?_
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hterm : ∀ n : Fin N,
      (logisticProb Φ θ₁ n * (1 - logisticProb Φ θ₁ n) -
        logisticProb Φ θ₂ n * (1 - logisticProb Φ θ₂ n)) ^ 2 ≤
        (1 / 16 : ℝ) * ‖featureCol Φ n‖ ^ 2 * ‖θ₁ - θ₂‖ ^ 2 := fun n ↦ by
    have h1 : |logisticProb Φ θ₁ n * (1 - logisticProb Φ θ₁ n) -
        logisticProb Φ θ₂ n * (1 - logisticProb Φ θ₂ n)| ≤
        (1 / 4 : ℝ) * |⟪θ₁ - θ₂, featureCol Φ n⟫| := by
      rw [logisticProb_apply, logisticProb_apply, inner_sub_left]
      simpa [Real.dist_eq] using
        lipschitzWith_sigmoid_mul_one_sub.dist_le_mul
          ⟪θ₁, featureCol Φ n⟫ ⟪θ₂, featureCol Φ n⟫
    have h2 : |⟪θ₁ - θ₂, featureCol Φ n⟫| ≤ ‖θ₁ - θ₂‖ * ‖featureCol Φ n‖ :=
      abs_real_inner_le_norm (θ₁ - θ₂) (featureCol Φ n)
    have hcomb : |logisticProb Φ θ₁ n * (1 - logisticProb Φ θ₁ n) -
        logisticProb Φ θ₂ n * (1 - logisticProb Φ θ₂ n)| ≤
        (1 / 4 : ℝ) * ‖featureCol Φ n‖ * ‖θ₁ - θ₂‖ := by
      nlinarith
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcomb 2
    nlinarith [sq_abs (logisticProb Φ θ₁ n * (1 - logisticProb Φ θ₁ n) -
      logisticProb Φ θ₂ n * (1 - logisticProb Φ θ₂ n))]
  calc
    ∑ n : Fin N,
        (logisticProb Φ θ₁ n * (1 - logisticProb Φ θ₁ n) -
          logisticProb Φ θ₂ n * (1 - logisticProb Φ θ₂ n)) ^ 2
        ≤ ∑ n : Fin N, (1 / 16 : ℝ) * ‖featureCol Φ n‖ ^ 2 * ‖θ₁ - θ₂‖ ^ 2 :=
          Finset.sum_le_sum fun n _ ↦ hterm n
    _ = (1 / 16 : ℝ) * (∑ n : Fin N, ‖featureCol Φ n‖ ^ 2) * ‖θ₁ - θ₂‖ ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = ((1 / 4 : ℝ) * matFrobNorm Φ * ‖θ₁ - θ₂‖) ^ 2 := by
          rw [sum_norm_featureCol_sq]
          ring

/-- Global operator-norm Lipschitz bound
`matOpNorm (R θ₁ - R θ₂) ≤ (1 / 4) * matFrobNorm Φ * ‖θ₁ - θ₂‖`. -/
theorem matOpNorm_logisticWeightMat_sub_le (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin D)) :
    matOpNorm (logisticWeightMat Φ θ₁ - logisticWeightMat Φ θ₂) ≤
      (1 / 4 : ℝ) * matFrobNorm Φ * ‖θ₁ - θ₂‖ :=
  (matOpNorm_le_matFrobNorm _).trans (matFrobNorm_logisticWeightMat_sub_le Φ θ₁ θ₂)

/-- Binary cross-entropy negative log-likelihood `Ψ(θ)` (`eqn:cee`). -/
def logisticLoss (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (θ : EuclideanSpace ℝ (Fin D)) : ℝ :=
  -∑ n : Fin N,
    (d n * Real.log (logisticProb Φ θ n) + (1 - d n) * Real.log (1 - logisticProb Φ θ n))

theorem logisticLoss_def (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (θ : EuclideanSpace ℝ (Fin D)) :
    logisticLoss Φ d θ =
      -∑ n : Fin N,
        (d n * Real.log (logisticProb Φ θ n) +
          (1 - d n) * Real.log (1 - logisticProb Φ θ n)) :=
  (rfl)

/-- Gradient `∇_θ Ψ(θ) = Φ (y(θ) - d)` of the cross-entropy loss (`equ:grad_Psi`). -/
def logisticGrad (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (θ : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  Φ.toEuclideanLin (logisticProb Φ θ - d)

theorem logisticGrad_def (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (θ : EuclideanSpace ℝ (Fin D)) :
    logisticGrad Φ d θ = Φ.toEuclideanLin (logisticProb Φ θ - d) := (rfl)

/-- Sum representation `∇_θ Ψ(θ) = ∑ n, (y_n(θ) - d_n) • φ^n` (`equ:grad_Psi`). -/
theorem logisticGrad_eq_sum (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (θ : EuclideanSpace ℝ (Fin D)) :
    logisticGrad Φ d θ = ∑ n : Fin N, (logisticProb Φ θ n - d n) • featureCol Φ n := by
  ext i
  simp only [logisticGrad, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.sub_apply,
    WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, featureCol_apply, mul_comm]

/-- Hessian `D^2_θ Ψ(θ) = Φ R(θ) Φᵀ` of the cross-entropy loss (`equ:hessian_Psi`). -/
def logisticHess (Φ : Matrix (Fin D) (Fin N) ℝ) (θ : EuclideanSpace ℝ (Fin D)) :
    Matrix (Fin D) (Fin D) ℝ :=
  Φ * logisticWeightMat Φ θ * Φᵀ

theorem logisticHess_def (Φ : Matrix (Fin D) (Fin N) ℝ) (θ : EuclideanSpace ℝ (Fin D)) :
    logisticHess Φ θ = Φ * logisticWeightMat Φ θ * Φᵀ := (rfl)

/-- The Hessian `D^2_θ Ψ(θ)` is positive semidefinite for every `θ ∈ ℝ^D`. -/
theorem posSemidef_logisticHess (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) :
    (logisticHess Φ θ).PosSemidef := by
  simpa [logisticHess, Matrix.mul_assoc, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_logisticWeightMat Φ θ).mul_mul_conjTranspose_same Φ

private lemma hasDerivAt_neg_crossEntropyScalar (dn z : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ -(dn * Real.log (Real.sigmoid t) + (1 - dn) * Real.log (1 - Real.sigmoid t)))
      (Real.sigmoid z - dn) z := by
  have hs1 : Real.sigmoid z ≠ 0 := (Real.sigmoid_pos z).ne'
  have hs2 : 1 - Real.sigmoid z ≠ 0 := (sub_pos.mpr (Real.sigmoid_lt_one z)).ne'
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (Real.sigmoid t))
      (Real.sigmoid z * (1 - Real.sigmoid z) / Real.sigmoid z) z :=
    (Real.hasDerivAt_sigmoid z).log hs1
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - Real.sigmoid t))
      (-(Real.sigmoid z * (1 - Real.sigmoid z)) / (1 - Real.sigmoid z)) z :=
    ((Real.hasDerivAt_sigmoid z).const_sub 1).log hs2
  have hcomb := ((hd1.const_mul dn).add (hd2.const_mul (1 - dn))).neg
  refine hcomb.congr_deriv ?_
  have hsimp1 : Real.sigmoid z * (1 - Real.sigmoid z) / Real.sigmoid z = 1 - Real.sigmoid z := by
    field_simp
  have hsimp2 : -(Real.sigmoid z * (1 - Real.sigmoid z)) / (1 - Real.sigmoid z) =
      -Real.sigmoid z := by
    field_simp
  rw [hsimp1, hsimp2]
  ring

private lemma hasFDerivAt_piLp_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : Type*} [Finite m] {f : E → EuclideanSpace ℝ m}
    {f' : E →L[ℝ] EuclideanSpace ℝ m} {x : E} :
    HasFDerivAt f f' x ↔
      ∀ i : m, HasFDerivAt (fun y ↦ f y i) ((EuclideanSpace.proj (𝕜 := ℝ) i).comp f') x := by
  let _ : Fintype m := Fintype.ofFinite m
  let e : EuclideanSpace ℝ m ≃L[ℝ] (m → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : m ↦ ℝ)
  constructor
  · intro h i
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x h
  · intro h
    have hpi : HasFDerivAt (fun y ↦ (f y).ofLp) (e.toContinuousLinearMap.comp f') x :=
      hasFDerivAt_pi.mpr h
    have hcomp := e.symm.toContinuousLinearMap.hasFDerivAt.comp x hpi
    have hf' : f' = e.symm.toContinuousLinearMap.comp (e.toContinuousLinearMap.comp f') := by
      ext y i
      simp [e]
    rw [hf']
    exact hcomp

/-- Exact gradient identity `HasGradientAt (logisticLoss Φ d) (logisticGrad Φ d θ) θ`
(`equ:grad_Psi`). -/
theorem hasGradientAt_logisticLoss (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin D)) :
    HasGradientAt (logisticLoss Φ d) (logisticGrad Φ d θ) θ := by
  rw [hasGradientAt_iff_isLittleO]
  have hterm : ∀ n : Fin N,
      HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin D) ↦
          -(d n * Real.log (Real.sigmoid ⟪x, featureCol Φ n⟫) +
            (1 - d n) * Real.log (1 - Real.sigmoid ⟪x, featureCol Φ n⟫)))
        ((logisticProb Φ θ n - d n) • (innerSL ℝ (featureCol Φ n))) θ := fun n ↦ by
    have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin D) ↦ ⟪x, featureCol Φ n⟫)
        (innerSL ℝ (featureCol Φ n)) θ :=
      (innerSL ℝ (featureCol Φ n)).hasFDerivAt.congr_of_eventuallyEq
        (.of_forall fun x ↦ real_inner_comm (featureCol Φ n) x)
    have hcomp := (hasDerivAt_neg_crossEntropyScalar (d n) ⟪θ, featureCol Φ n⟫).comp_hasFDerivAt
      θ hlin
    simpa [Function.comp_def, logisticProb_apply] using hcomp
  have hsum : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin D) ↦
        ∑ n : Fin N, -(d n * Real.log (logisticProb Φ x n) +
          (1 - d n) * Real.log (1 - logisticProb Φ x n)))
      (∑ n : Fin N, (logisticProb Φ θ n - d n) • (innerSL ℝ (featureCol Φ n))) θ := by
    have hs := HasFDerivAt.sum fun n (_ : n ∈ (Finset.univ : Finset (Fin N))) ↦ hterm n
    refine hs.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)
    simp [logisticProb_apply]
  have hdual : (∑ n : Fin N, (logisticProb Φ θ n - d n) • (innerSL ℝ (featureCol Φ n))) =
      innerSL ℝ (logisticGrad Φ d θ) := by
    ext v
    rw [logisticGrad_eq_sum]
    simp [sum_apply, real_inner_comm]
  rw [hdual] at hsum
  refine (hsum.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)).isLittleO
  simp only [logisticLoss, logisticProb_apply, Finset.sum_neg_distrib]

/-- Exact Hessian Fréchet derivative
`HasFDerivAt (logisticGrad Φ d) (logisticHess Φ θ).toEuclideanCLM θ` (`equ:hessian_Psi`). -/
theorem hasFDerivAt_logisticGrad (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt (logisticGrad Φ d) (Matrix.toEuclideanCLM (𝕜 := ℝ) (logisticHess Φ θ)) θ := by
  have hy : HasFDerivAt (logisticProb Φ)
      ((logisticWeightMat Φ θ * Φᵀ).toEuclideanLin.toContinuousLinearMap) θ := by
    rw [hasFDerivAt_piLp_iff]
    intro n
    have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin D) ↦ ⟪x, featureCol Φ n⟫)
        (innerSL ℝ (featureCol Φ n)) θ :=
      (innerSL ℝ (featureCol Φ n)).hasFDerivAt.congr_of_eventuallyEq
        (.of_forall fun x ↦ real_inner_comm (featureCol Φ n) x)
    have hcomp := (Real.hasDerivAt_sigmoid ⟪θ, featureCol Φ n⟫).comp_hasFDerivAt θ hlin
    have hderiv_eq : (EuclideanSpace.proj (𝕜 := ℝ) n).comp
        ((logisticWeightMat Φ θ * Φᵀ).toEuclideanLin.toContinuousLinearMap) =
        (Real.sigmoid ⟪θ, featureCol Φ n⟫ * (1 - Real.sigmoid ⟪θ, featureCol Φ n⟫)) •
          (innerSL ℝ (featureCol Φ n)) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
      rw [real_inner_comm v (featureCol Φ n), inner_featureCol Φ v n]
      change ((logisticWeightMat Φ θ * Φᵀ).toEuclideanLin v) n =
        Real.sigmoid ⟪θ, featureCol Φ n⟫ * (1 - Real.sigmoid ⟪θ, featureCol Φ n⟫) *
          (Φᵀ.mulVec v.ofLp) n
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, ← Matrix.mulVec_mulVec, logisticWeightMat_def,
        Matrix.mulVec_diagonal]
      simp only [logisticProb_apply]
    rw [hderiv_eq]
    exact hcomp
  have hsub : HasFDerivAt (fun x ↦ logisticProb Φ x - d)
      ((logisticWeightMat Φ θ * Φᵀ).toEuclideanLin.toContinuousLinearMap) θ :=
    hy.sub_const d
  have hcomp := Φ.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp θ hsub
  refine hcomp.congr_fderiv ?_
  ext v i
  simp [logisticHess, Matrix.toLpLin_mul_same, Matrix.mul_assoc]

/-- The cross-entropy loss `logisticLoss Φ d` is convex on `ℝ^D`. -/
theorem convexOn_logisticLoss (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) :
    ConvexOn ℝ Set.univ (logisticLoss Φ d) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ logisticLoss Φ d (x + t • (y - x))
  let g' : ℝ → ℝ := fun t ↦ ⟪logisticGrad Φ d (x + t • (y - x)), y - x⟫
  let g'' : ℝ → ℝ := fun t ↦
    ⟪(logisticHess Φ (x + t • (y - x))).toEuclideanLin (y - x), y - x⟫
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := fun t ↦ by
    have h0 := ((hasDerivAt_id t).smul_const (y - x)).const_add x
    rwa [one_smul] at h0
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hcomp :=
      (hasGradientAt_logisticLoss Φ d (x + t • (y - x))).hasFDerivAt.comp_hasDerivAt t (hline t)
    simpa [g, g', Function.comp_def] using hcomp
  have hg1 : ∀ t ∈ interior (Set.univ : Set ℝ),
      HasDerivWithinAt g (g' t) (interior (Set.univ : Set ℝ)) t := fun t _ ↦
    (hg_deriv t).hasDerivWithinAt
  have hg2 : ∀ t ∈ interior (Set.univ : Set ℝ),
      HasDerivWithinAt g' (g'' t) (interior (Set.univ : Set ℝ)) t := fun t _ ↦ by
    have hgrad : HasDerivAt (fun s : ℝ ↦ logisticGrad Φ d (x + s • (y - x)))
        ((logisticHess Φ (x + t • (y - x))).toEuclideanLin (y - x)) t := by
      have hcomp := (hasFDerivAt_logisticGrad Φ d (x + t • (y - x))).comp_hasDerivAt t (hline t)
      simpa [Function.comp_def] using hcomp
    have hinn := hgrad.inner ℝ (hasDerivAt_const t (y - x))
    refine (hinn.congr_deriv ?_).hasDerivWithinAt
    simp [g'']
  have hg_cont : ContinuousOn g Set.univ := fun t _ ↦
    (hg_deriv t).continuousAt.continuousWithinAt
  have hconv : ConvexOn ℝ Set.univ g := by
    refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ hg_cont hg1 hg2 fun t _ ↦ ?_
    have hPSD := posSemidef_logisticHess Φ (x + t • (y - x))
    have h0 := hPSD.dotProduct_mulVec_nonneg (y - x).ofLp
    simpa [g'', PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      dotProduct, mul_comm] using h0
  have hcomb : a • x + b • y = x + b • (y - x) := by
    have ha' : a = 1 - b := by linarith
    rw [ha', sub_smul, one_smul, smul_sub]
    abel
  have hineq := hconv.2 (Set.mem_univ 0) (Set.mem_univ 1) ha hb hab
  simpa [g, hcomb] using hineq

/-- Global Lipschitz bound
`‖∇_θ Ψ(θ₁) - ∇_θ Ψ(θ₂)‖ ≤ (1 / 4) * matOpNorm Φ * matFrobNorm Φ * ‖θ₁ - θ₂‖`. -/
theorem norm_logisticGrad_sub_le (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (θ₁ θ₂ : EuclideanSpace ℝ (Fin D)) :
    ‖logisticGrad Φ d θ₁ - logisticGrad Φ d θ₂‖ ≤
      (1 / 4 : ℝ) * matOpNorm Φ * matFrobNorm Φ * ‖θ₁ - θ₂‖ := by
  have hdiff : logisticGrad Φ d θ₁ - logisticGrad Φ d θ₂ =
      Φ.toEuclideanLin (logisticProb Φ θ₁ - logisticProb Φ θ₂) := by
    rw [logisticGrad, logisticGrad, ← map_sub]
    congr 1
    abel
  rw [hdiff]
  calc
    ‖Φ.toEuclideanLin (logisticProb Φ θ₁ - logisticProb Φ θ₂)‖
        ≤ matOpNorm Φ * ‖logisticProb Φ θ₁ - logisticProb Φ θ₂‖ :=
          norm_toEuclideanLin_le Φ _
    _ ≤ matOpNorm Φ * ((1 / 4 : ℝ) * matFrobNorm Φ * ‖θ₁ - θ₂‖) :=
          mul_le_mul_of_nonneg_left (norm_logisticProb_sub_le Φ θ₁ θ₂) (matOpNorm_nonneg Φ)
    _ = (1 / 4 : ℝ) * matOpNorm Φ * matFrobNorm Φ * ‖θ₁ - θ₂‖ := by ring

/-- Global operator norm bound `matOpNorm (D^2_θ Ψ(θ)) ≤ (1 / 4) * matOpNorm Φ ^ 2`. -/
theorem matOpNorm_logisticHess_le (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) :
    matOpNorm (logisticHess Φ θ) ≤ (1 / 4 : ℝ) * matOpNorm Φ ^ 2 := by
  calc
    matOpNorm (logisticHess Φ θ)
        = matOpNorm ((Φ * logisticWeightMat Φ θ) * Φᵀ) := rfl
    _ ≤ matOpNorm (Φ * logisticWeightMat Φ θ) * matOpNorm Φᵀ :=
          matOpNorm_mul_le _ _
    _ ≤ (matOpNorm Φ * matOpNorm (logisticWeightMat Φ θ)) * matOpNorm Φᵀ :=
          mul_le_mul_of_nonneg_right (matOpNorm_mul_le _ _) (matOpNorm_nonneg _)
    _ ≤ (matOpNorm Φ * (1 / 4 : ℝ)) * matOpNorm Φ := by
          rw [matOpNorm_transpose]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (matOpNorm_logisticWeightMat_le Φ θ) (matOpNorm_nonneg Φ))
            (matOpNorm_nonneg Φ)
    _ = (1 / 4 : ℝ) * matOpNorm Φ ^ 2 := by ring

/-- Global operator-norm Lipschitz bound
`matOpNorm (D^2_θ Ψ(θ₁) - D^2_θ Ψ(θ₂)) ≤ (1 / 4) * matOpNorm Φ ^ 2 * matFrobNorm Φ * ‖θ₁ - θ₂‖`. -/
theorem matOpNorm_logisticHess_sub_le (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin D)) :
    matOpNorm (logisticHess Φ θ₁ - logisticHess Φ θ₂) ≤
      (1 / 4 : ℝ) * matOpNorm Φ ^ 2 * matFrobNorm Φ * ‖θ₁ - θ₂‖ := by
  have hdiff : logisticHess Φ θ₁ - logisticHess Φ θ₂ =
      Φ * (logisticWeightMat Φ θ₁ - logisticWeightMat Φ θ₂) * Φᵀ := by
    simp only [logisticHess, Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff]
  calc
    matOpNorm (Φ * (logisticWeightMat Φ θ₁ - logisticWeightMat Φ θ₂) * Φᵀ)
        ≤ matOpNorm (Φ * (logisticWeightMat Φ θ₁ - logisticWeightMat Φ θ₂)) * matOpNorm Φᵀ :=
          matOpNorm_mul_le _ _
    _ ≤ (matOpNorm Φ * matOpNorm (logisticWeightMat Φ θ₁ - logisticWeightMat Φ θ₂)) *
          matOpNorm Φᵀ :=
          mul_le_mul_of_nonneg_right (matOpNorm_mul_le _ _) (matOpNorm_nonneg _)
    _ ≤ (matOpNorm Φ * ((1 / 4 : ℝ) * matFrobNorm Φ * ‖θ₁ - θ₂‖)) * matOpNorm Φ := by
          rw [matOpNorm_transpose]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (matOpNorm_logisticWeightMat_sub_le Φ θ₁ θ₂)
              (matOpNorm_nonneg Φ))
            (matOpNorm_nonneg Φ)
    _ = (1 / 4 : ℝ) * matOpNorm Φ ^ 2 * matFrobNorm Φ * ‖θ₁ - θ₂‖ := by ring

end LogisticRegression

end Papers.arxiv_2309_04742


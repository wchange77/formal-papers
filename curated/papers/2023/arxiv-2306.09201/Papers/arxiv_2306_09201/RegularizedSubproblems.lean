module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Tian, Misha E. Kilmer, Eric Miller,
   Abani Patra, "Tensor BM-Decomposition for Compression and Analysis of Video Data",
   arXiv:2306.09201 (v1), https://arxiv.org/abs/2306.09201v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2306_09201.BMAlgebra

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Regularized BMD Subproblems, Strong Convexity, and Zero-Weight Counterexamples

This module formalizes Section 7 (diagonal scaling non-uniqueness of BM-decompositions and the
Tikhonov-regularized BMD objective and alternating least-squares updates) and the subproblem
strong-convexity structure of Supplement Section 1.1 of Fan Tian, Misha E. Kilmer, Eric Miller, and
Abani Patra, *Tensor BM-Decomposition for Compression and Analysis of Video Data*
(`arXiv:2306.09201v1`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_09201.diagonal_nonsing_inv`,
  `Papers.arxiv_2306_09201.bmp_diagonal_scaling`,
  `Papers.arxiv_2306_09201.bmp_diagonal_scaling_slice`,
  `Papers.arxiv_2306_09201.bmOuter_diagonal_scaling`,
  `Papers.arxiv_2306_09201.exists_distinct_factors_same_bmp`: slicewise diagonal scaling
  invariance of `bmp` and `bmOuter` and non-uniqueness of unregularized BMD factor triples.
- `Papers.arxiv_2306_09201.regDiagMat`, `Papers.arxiv_2306_09201.regOpA`,
  `Papers.arxiv_2306_09201.regOpB`, `Papers.arxiv_2306_09201.regOpC`,
  `Papers.arxiv_2306_09201.regBmdObj`, `Papers.arxiv_2306_09201.RegParamSpace`,
  `Papers.arxiv_2306_09201.regPack`, `Papers.arxiv_2306_09201.regUnpack`,
  `Papers.arxiv_2306_09201.regParamObj`: Tikhonov regularization operators, regularized BMD
  objective `Ψ`, isometric Euclidean parameter space packing, and decoupled fiberwise least-squares
  identities (`regBmdObj_eq_sum_fibersB`, `regBmdObj_eq_sum_tikhonovB`, `regBmdObj_eq_sum_fibersC`,
  `regBmdObj_eq_sum_tikhonovC`, `regBmdObj_eq_sum_fibersA`).
- `Papers.arxiv_2306_09201.regUpdateB`, `Papers.arxiv_2306_09201.regUpdateC`,
  `Papers.arxiv_2306_09201.regUpdateA`, `Papers.arxiv_2306_09201.regAlsStep`,
  `Papers.arxiv_2306_09201.regAlsStepParam`, `Papers.arxiv_2306_09201.regAlsIter`,
  `Papers.arxiv_2306_09201.regAlsIterParam`, `Papers.arxiv_2306_09201.IsRegAlsSeq`,
  `Papers.arxiv_2306_09201.isRegAlsSeq_iff_eq_regAlsStepParam`: closed-form regularized ALS
  updates, quadratic excess identities, unique block-minimizer characterizations, and sequential
  block-minimization equivalence.
- `Papers.arxiv_2306_09201.IsMuStronglyConvex`,
  `Papers.arxiv_2306_09201.isMuStronglyConvex_regSubproblemB`,
  `Papers.arxiv_2306_09201.isMuStronglyConvex_regSubproblemC`,
  `Papers.arxiv_2306_09201.isMuStronglyConvex_regSubproblemA`: differentiable `μ`-strong
  convexity of all three regularized block subproblems under strictly positive weights.
- `Papers.arxiv_2306_09201.not_exists_isMuStronglyConvex_regSubproblemA_zero_weight`,
  `Papers.arxiv_2306_09201.exists_diverging_isRegAlsSeq_zero_weight`: `2 × 2 × 2` (`ℓ = 2`)
  counterexamples when `λ₁ = 0` (`lam = ![0, 1]`).

## Source correspondence

- `bmp_paper.tex`, lines 473–498 (Section 7): diagonal scaling invariance of
  BMD (`bmp_diagonal_scaling`, `exists_distinct_factors_same_bmp`), regularized objective
  (`regBmdObj`), and decoupled regularized fiber subproblems (`regUpdateB`, `regUpdateC`,
  `regUpdateA`).
- `rals_convergence.tex`, lines 1–55 (Supplement Section 1.1 / Appendix A.1): stacked parameter
  space (`RegParamSpace`), cyclic regularized ALS updates (`IsRegAlsSeq`, `regAlsIterParam`), and
  subproblem `μ`-strong convexity (`IsMuStronglyConvex`, `isMuStronglyConvex_regSubproblemA`,
  `isMuStronglyConvex_regSubproblemB`, `isMuStronglyConvex_regSubproblemC`).

## Formalization Notes

In Supplement Section 1.1 / Appendix A.1 (`rals_convergence.tex`, lines 8 and 33–55;
`arXiv:2306.09201v1`),
`μ`-strong convexity (`μ > 0`) of the `A`-subproblem is deduced from non-negativity of the diagonal
entries of `L_a = ⨁_{k,i} diag(λ₁, …, λ_ℓ)`. When `λ₁ = 0` (`lam = ![0, 1]`), `L_aᵀ L_a` is only
positive-semidefinite, `regSubproblemA` can fail `μ`-strong convexity for every `μ > 0`
(`not_exists_isMuStronglyConvex_regSubproblemA_zero_weight`), and admissible block-minimizing
regularized ALS trajectories can diverge (`exists_diverging_isRegAlsSeq_zero_weight`). Requiring
strictly positive regularization weights `(∀ t, 0 < lam t)`, `0 < β`, `0 < γ` repairs `μ`-strong
convexity and all downstream convergence results. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2306_09201

open Filter Set Topology
open scoped Matrix ComplexOrder InnerProductSpace RealInnerProductSpace

/-! ### Section 7: Diagonal Scaling Non-Uniqueness of BMD -/

section DiagonalScaling

/-- Over a field, the nonsingular inverse of a diagonal matrix with nonzero diagonal entries is
given by entrywise inversion. -/
theorem diagonal_nonsing_inv {K : Type*} [Field K] {m : ℕ} (d : Fin m → K) (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv
    (A := Matrix.diagonal d) (B := Matrix.diagonal (fun i ↦ (d i)⁻¹)) ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext fun i ↦ mul_inv_cancel₀ (hd i))

/-- General rank-`ℓ` slicewise diagonal scaling invariance of `bmp`: scaling each `t`-th lateral
slice of `A` on the left by `diag(d₁ t)`, each `t`-th horizontal slice of `C` on the left by
`diag(d₂ t)`, and each `t`-th frontal slice of `B` into `diag(d₁ t)⁻¹ * B_t * diag(d₂ t)⁻¹` leaves
`bmp A B C` unchanged. -/
theorem bmp_diagonal_scaling {K : Type*} [Field K] {m p n ℓ : ℕ}
    (A : Tensor3 m ℓ n K) (B : Tensor3 m p ℓ K) (C : Tensor3 ℓ p n K)
    (d₁ : Fin ℓ → Fin m → K) (d₂ : Fin ℓ → Fin p → K)
    (hd₁ : ∀ t i, d₁ t i ≠ 0) (hd₂ : ∀ t j, d₂ t j ≠ 0) :
    bmp (fun i t k ↦ (Matrix.diagonal (d₁ t) * lateralMat A t) i k)
        (fun i j t ↦ ((Matrix.diagonal (d₁ t))⁻¹ * frontalMat B t * (Matrix.diagonal (d₂ t))⁻¹) i j)
        (fun t j k ↦ (Matrix.diagonal (d₂ t) * horizontalMat C t) j k) = bmp A B C := by
  ext i j k; simp only [bmp_apply]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [diagonal_nonsing_inv (d₁ t) (hd₁ t), diagonal_nonsing_inv (d₂ t) (hd₂ t)]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, lateralMat_apply, frontalMat_apply,
    horizontalMat_apply]
  rw [show (d₁ t i * A i t k) * ((d₁ t i)⁻¹ * B i j t * (d₂ t j)⁻¹) * (d₂ t j * C t j k) =
    (d₁ t i * (d₁ t i)⁻¹) * (A i t k * B i j t * C t j k) * ((d₂ t j)⁻¹ * d₂ t j) by ring,
    mul_inv_cancel₀ (hd₁ t i), inv_mul_cancel₀ (hd₂ t j)]; ring

/-- Scaling single lateral, frontal, and horizontal factor slices by invertible diagonal matrices
`diag(d₁)` and `diag(d₂)` leaves the rank-`1` `bmp` unchanged. -/
theorem bmp_diagonal_scaling_slice {K : Type*} [Field K] {m p n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin m) (Fin p) K) (C : Matrix (Fin p) (Fin n) K)
    (d₁ : Fin m → K) (d₂ : Fin p → K) (hd₁ : ∀ i, d₁ i ≠ 0) (hd₂ : ∀ j, d₂ j ≠ 0) :
    bmp (unsqueezeLateral (Matrix.diagonal d₁ * A))
        (unsqueezeFrontal ((Matrix.diagonal d₁)⁻¹ * B * (Matrix.diagonal d₂)⁻¹))
        (unsqueezeHorizontal (Matrix.diagonal d₂ * C)) =
      bmp (unsqueezeLateral A) (unsqueezeFrontal B) (unsqueezeHorizontal C) := by
  ext i j k; rw [diagonal_nonsing_inv d₁ hd₁, diagonal_nonsing_inv d₂ hd₂]
  simp only [bmp_apply, Fin.sum_univ_one, unsqueezeLateral_apply, unsqueezeFrontal_apply,
    unsqueezeHorizontal_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [show (d₁ i * A i k) * ((d₁ i)⁻¹ * B i j * (d₂ j)⁻¹) * (d₂ j * C j k) =
    (d₁ i * (d₁ i)⁻¹) * (A i k * B i j * C j k) * ((d₂ j)⁻¹ * d₂ j) by ring,
    mul_inv_cancel₀ (hd₁ i), inv_mul_cancel₀ (hd₂ j)]; ring

/-- Diagonal scaling invariance expressed directly for the BM-outer product `bmOuter`. -/
theorem bmOuter_diagonal_scaling {K : Type*} [Field K] {m p n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin m) (Fin p) K) (C : Matrix (Fin p) (Fin n) K)
    (d₁ : Fin m → K) (d₂ : Fin p → K) (hd₁ : ∀ i, d₁ i ≠ 0) (hd₂ : ∀ j, d₂ j ≠ 0) :
    bmOuter (Matrix.diagonal d₁ * A) ((Matrix.diagonal d₁)⁻¹ * B * (Matrix.diagonal d₂)⁻¹)
        (Matrix.diagonal d₂ * C) = bmOuter A B C := by
  rw [bmOuter_def, bmOuter_def]; exact bmp_diagonal_scaling_slice A B C d₁ d₂ hd₁ hd₂

/-- Non-uniqueness of unregularized BMD factor triples: whenever `A ≠ 0` over `ℝ`, diagonal scaling
produces a distinct factor triple `(A', B', C')` with identical BM-product. -/
theorem exists_distinct_factors_same_bmp {m p n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    (B : Matrix (Fin m) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    ∃ (A' : Tensor3 m 1 n ℝ) (B' : Tensor3 m p 1 ℝ) (C' : Tensor3 1 p n ℝ),
      (A', B', C') ≠ (unsqueezeLateral A, unsqueezeFrontal B, unsqueezeHorizontal C) ∧
      bmp A' B' C' = bmp (unsqueezeLateral A) (unsqueezeFrontal B) (unsqueezeHorizontal C) := by
  let d₁ : Fin m → ℝ := fun _ ↦ 2; let d₂ : Fin p → ℝ := fun _ ↦ 1
  refine ⟨unsqueezeLateral (Matrix.diagonal d₁ * A),
    unsqueezeFrontal ((Matrix.diagonal d₁)⁻¹ * B * (Matrix.diagonal d₂)⁻¹),
    unsqueezeHorizontal (Matrix.diagonal d₂ * C), ?_,
    bmp_diagonal_scaling_slice A B C d₁ d₂ (fun _ ↦ by norm_num [d₁]) (fun _ ↦ by norm_num [d₂])⟩
  intro heq
  obtain ⟨i, k, hik⟩ : ∃ i k, A i k ≠ 0 := by
    by_contra hall; push Not at hall; exact hA (Matrix.ext hall)
  have hval := congrFun (congrFun (congrFun (congrArg Prod.fst heq) i) 0) k
  simp only [unsqueezeLateral_apply, Matrix.diagonal_mul, d₁] at hval; exact hik (by linarith)

end DiagonalScaling

/-! ### Section 7.2: Regularized BMD Objective, Parameter Space, and Fiber Decouplings -/

section RegObjective

/-- Diagonal regularization matrix `L = diag(lam)` on a single `ℓ`-dimensional tube fiber. -/
def regDiagMat {ℓ : ℕ} (lam : Fin ℓ → ℝ) : Matrix (Fin ℓ) (Fin ℓ) ℝ := Matrix.diagonal lam
/-- Definitional formula for `regDiagMat`. -/
theorem regDiagMat_def {ℓ : ℕ} (lam : Fin ℓ → ℝ) : regDiagMat lam = Matrix.diagonal lam := rfl
@[simp, grind =] theorem regDiagMat_apply {ℓ : ℕ} (lam : Fin ℓ → ℝ) (s t : Fin ℓ) :
    regDiagMat lam s t = if s = t then lam s else 0 := rfl

/-- Block-diagonal regularization operator `L_a = ⨁_{k, i} diag(lam)` on `tvec (transpose3Sq A)`. -/
def regOpA (n m : ℕ) {ℓ : ℕ} (lam : Fin ℓ → ℝ) : Matrix (Fin (n * m * ℓ)) (Fin (n * m * ℓ)) ℝ :=
  Matrix.of fun r c ↦ let p₁ := (rowMajor3Equiv n m ℓ).symm r
    let p₂ := (rowMajor3Equiv n m ℓ).symm c; if p₁.1 = p₂.1 then regDiagMat lam p₁.2 p₂.2 else 0
/-- Definitional formula for `regOpA`. -/
theorem regOpA_def (n m : ℕ) {ℓ : ℕ} (lam : Fin ℓ → ℝ) : regOpA n m lam = Matrix.of fun r c ↦
    let p₁ := (rowMajor3Equiv n m ℓ).symm r; let p₂ := (rowMajor3Equiv n m ℓ).symm c
    if p₁.1 = p₂.1 then regDiagMat lam p₁.2 p₂.2 else 0 := rfl
/-- `regOpA n m lam` is equal to the global diagonal matrix whose entry at row-major index
`((k, i), t)` is `lam t`. -/
theorem regOpA_eq_diagonal (n m : ℕ) {ℓ : ℕ} (lam : Fin ℓ → ℝ) :
    regOpA n m lam = Matrix.diagonal (fun idx ↦ lam ((rowMajor3Equiv n m ℓ).symm idx).2) := by
  ext r c; rw [regOpA_def, Matrix.of_apply]; by_cases hrc : r = c
  · subst hrc; simp
  · have hsymm : (rowMajor3Equiv n m ℓ).symm r ≠ (rowMajor3Equiv n m ℓ).symm c := fun h ↦
      hrc ((rowMajor3Equiv n m ℓ).symm.injective h)
    rw [Matrix.diagonal_apply_ne _ hrc]; dsimp only; simp only [regDiagMat_apply]
    split_ifs with h1 h2; exacts [False.elim (hsymm (Prod.ext h1 h2)), rfl, rfl]
@[simp, grind =] theorem regOpA_mulVec_rowMajor3Equiv (n m : ℕ) {ℓ : ℕ} (lam : Fin ℓ → ℝ)
    (v : Fin (n * m * ℓ) → ℝ) (k : Fin n) (i : Fin m) (t : Fin ℓ) :
    (regOpA n m lam *ᵥ v) (rowMajor3Equiv n m ℓ ((k, i), t)) =
      lam t * v (rowMajor3Equiv n m ℓ ((k, i), t)) := by
  rw [regOpA_eq_diagonal, Matrix.mulVec_diagonal]; simp

/-- Scalar-identity regularization operator `L_b = β I_{mpℓ}` on `tvec B`. -/
def regOpB (m p ℓ : ℕ) (β : ℝ) : Matrix (Fin (m * p * ℓ)) (Fin (m * p * ℓ)) ℝ := β • 1
/-- Definitional formula for `regOpB`. -/
theorem regOpB_def (m p ℓ : ℕ) (β : ℝ) :
    regOpB m p ℓ β = β • (1 : Matrix (Fin (m * p * ℓ)) (Fin (m * p * ℓ)) ℝ) := rfl
@[simp, grind =] theorem regOpB_mulVec (m p ℓ : ℕ) (β : ℝ) (v : Fin (m * p * ℓ) → ℝ) :
    regOpB m p ℓ β *ᵥ v = β • v := by rw [regOpB_def, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Scalar-identity regularization operator `L_c = γ I_{pnℓ}` on `tvec (transpose3 C)`. -/
def regOpC (p n ℓ : ℕ) (γ : ℝ) : Matrix (Fin (p * n * ℓ)) (Fin (p * n * ℓ)) ℝ := γ • 1
/-- Definitional formula for `regOpC`. -/
theorem regOpC_def (p n ℓ : ℕ) (γ : ℝ) :
    regOpC p n ℓ γ = γ • (1 : Matrix (Fin (p * n * ℓ)) (Fin (p * n * ℓ)) ℝ) := rfl
@[simp, grind =] theorem regOpC_mulVec (p n ℓ : ℕ) (γ : ℝ) (v : Fin (p * n * ℓ) → ℝ) :
    regOpC p n ℓ γ *ᵥ v = γ • v := by rw [regOpC_def, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Tikhonov-regularized third-order BMD objective
`Ψ(A, B, C) = ‖T - bmp A B C‖_F² + (1 / 2) * (‖L_a a‖₂² + ‖L_b b‖₂² + ‖L_c c‖₂²)`. -/
noncomputable def regBmdObj {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ) (β γ : ℝ)
    (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) : ℝ :=
  frobNormSq3 (T - bmp A B C) + (1 / 2) *
    (‖WithLp.toLp 2 (regOpA n m lam *ᵥ tvec (transpose3Sq A))‖ ^ 2 +
      ‖WithLp.toLp 2 (regOpB m p ℓ β *ᵥ tvec B)‖ ^ 2 +
      ‖WithLp.toLp 2 (regOpC p n ℓ γ *ᵥ tvec (transpose3 C))‖ ^ 2)
/-- Definitional formula for `regBmdObj`. -/
theorem regBmdObj_def {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ) (β γ : ℝ)
    (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    regBmdObj T lam β γ A B C = frobNormSq3 (T - bmp A B C) + (1 / 2) *
      (‖WithLp.toLp 2 (regOpA n m lam *ᵥ tvec (transpose3Sq A))‖ ^ 2 +
        ‖WithLp.toLp 2 (regOpB m p ℓ β *ᵥ tvec B)‖ ^ 2 +
        ‖WithLp.toLp 2 (regOpC p n ℓ γ *ᵥ tvec (transpose3 C))‖ ^ 2) := rfl
/-- The Tikhonov-regularized BMD objective `regBmdObj` is always nonnegative. -/
theorem regBmdObj_nonneg {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ) (β γ : ℝ)
    (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    0 ≤ regBmdObj T lam β γ A B C := by
  rw [regBmdObj_def]; have h1 := frobNormSq3_nonneg (T - bmp A B C); positivity

/-- Fiberwise decomposition of the squared Euclidean penalty `‖L_a *ᵥ tvec (transpose3Sq A)‖₂²`
into a sum over `(k, i)` tube fibers weighted by `regDiagMat lam`. -/
theorem norm_regOpA_mulVec_tvec_sq {m n ℓ : ℕ} (lam : Fin ℓ → ℝ) (A : Tensor3 m ℓ n ℝ) :
    ‖WithLp.toLp 2 (regOpA n m lam *ᵥ tvec (transpose3Sq A))‖ ^ 2 = ∑ k : Fin n, ∑ i : Fin m,
      ‖WithLp.toLp 2 (regDiagMat lam *ᵥ tubeVec (transpose3Sq A) k i)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ idx : Fin (n * m * ℓ), ((regOpA n m lam *ᵥ tvec (transpose3Sq A)) idx) ^ 2) = _
  rw [← Equiv.sum_comp (rowMajor3Equiv n m ℓ), Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  change ((regOpA n m lam *ᵥ tvec (transpose3Sq A)) (rowMajor3Equiv n m ℓ ((k, i), t))) ^ 2 =
    ((regDiagMat lam *ᵥ tubeVec (transpose3Sq A) k i) t) ^ 2
  rw [regOpA_mulVec_rowMajor3Equiv, tvec_rowMajor3Equiv, regDiagMat_def, Matrix.mulVec_diagonal,
    tubeVec_apply]

/-- Fiberwise decomposition of the isotropic squared Euclidean penalty `‖(κ • 1) *ᵥ tvec X‖₂²`
into a sum over `(i, j)` tube fibers. -/
theorem norm_smul_one_mulVec_tvec_sq {d₁ d₂ ℓ : ℕ} (κ : ℝ) (X : Tensor3 d₁ d₂ ℓ ℝ) :
    ‖WithLp.toLp 2 ((κ • (1 : Matrix (Fin (d₁ * d₂ * ℓ)) (Fin (d₁ * d₂ * ℓ)) ℝ)) *ᵥ tvec X)‖ ^
        2 = ∑ i : Fin d₁, ∑ j : Fin d₂,
      ‖WithLp.toLp 2 ((κ • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)) *ᵥ tubeVec X i j)‖ ^ 2 := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, EuclideanSpace.real_norm_sq_eq]
  change (∑ idx : Fin (d₁ * d₂ * ℓ), (κ * tvec X idx) ^ 2) = _
  rw [← Equiv.sum_comp (rowMajor3Equiv d₁ d₂ ℓ), Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  change (κ * tvec X (rowMajor3Equiv d₁ d₂ ℓ ((i, j), t))) ^ 2 = (κ * tubeVec X i j t) ^ 2
  rw [tvec_rowMajor3Equiv, tubeVec_apply]

private lemma half_smul_norm_sq {ℓ : ℕ} (κ : ℝ) (v : Fin ℓ → ℝ) :
    (1 / 2 : ℝ) * ‖WithLp.toLp 2 ((κ • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)) *ᵥ v)‖ ^ 2 =
      (κ ^ 2 / 2) * ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]; ring

/-- Fiberwise decoupling of `regBmdObj` into `m * p` independent regularized tube-fiber objectives
for updating the middle factor `B`. -/
theorem regBmdObj_eq_sum_fibersB {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    (β γ : ℝ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    regBmdObj T lam β γ A B C = (∑ i : Fin m, ∑ j : Fin p,
      (‖WithLp.toLp 2 (tubeVec T i j - matBlock A C i j *ᵥ tubeVec B i j)‖ ^ 2 +
        (1 / 2) * ‖WithLp.toLp 2 ((β • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)) *ᵥ tubeVec B i j)‖ ^ 2)) +
      (1 / 2) * (‖WithLp.toLp 2 (regOpA n m lam *ᵥ tvec (transpose3Sq A))‖ ^ 2 +
        ‖WithLp.toLp 2 (regOpC p n ℓ γ *ᵥ tvec (transpose3 C))‖ ^ 2) := by
  rw [regBmdObj_def, frobNormSq3_sub_bmp_eq_sum_matBlock, regOpB_def, norm_smul_one_mulVec_tvec_sq]
  simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum]; ring

/-- Expresses `regBmdObj` as the sum over `(i, j)` of `(matBlock A C i j).tikhonovObjective` with
weight `β ^ 2 / 2` plus the `A`- and `C`-regularization terms. -/
theorem regBmdObj_eq_sum_tikhonovB {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    (β γ : ℝ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    regBmdObj T lam β γ A B C = (∑ i : Fin m, ∑ j : Fin p,
      (matBlock A C i j).tikhonovObjective (WithLp.toLp 2 (tubeVec T i j)) (β ^ 2 / 2)
        (WithLp.toLp 2 (tubeVec B i j))) +
      (1 / 2) * (‖WithLp.toLp 2 (regOpA n m lam *ᵥ tvec (transpose3Sq A))‖ ^ 2 +
        ‖WithLp.toLp 2 (regOpC p n ℓ γ *ᵥ tvec (transpose3 C))‖ ^ 2) := by
  rw [regBmdObj_eq_sum_fibersB]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Matrix.tikhonovObjective_def, half_smul_norm_sq, norm_sub_rev]; rfl

/-- Fiberwise decoupling of `regBmdObj` into `p * n` independent regularized tube-fiber objectives
for updating the third factor `C` via `transpose3`. -/
theorem regBmdObj_eq_sum_fibersC {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    (β γ : ℝ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    regBmdObj T lam β γ A B C = (∑ j : Fin p, ∑ k : Fin n,
      (‖WithLp.toLp 2 (tubeVec (transpose3 T) j k -
          matBlock (transpose3 B) (transpose3 A) j k *ᵥ tubeVec (transpose3 C) j k)‖ ^ 2 +
        (1 / 2) * ‖WithLp.toLp 2
          ((γ • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)) *ᵥ tubeVec (transpose3 C) j k)‖ ^ 2)) +
      (1 / 2) * (‖WithLp.toLp 2 (regOpA n m lam *ᵥ tvec (transpose3Sq A))‖ ^ 2 +
        ‖WithLp.toLp 2 (regOpB m p ℓ β *ᵥ tvec B)‖ ^ 2) := by
  rw [regBmdObj_def, ← frobNormSq3_transpose3 (T - bmp A B C), transpose3_sub, bmp_transpose3,
    frobNormSq3_sub_bmp_eq_sum_matBlock, regOpC_def, norm_smul_one_mulVec_tvec_sq]
  simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum]; ring

/-- Expresses `regBmdObj` as the sum over `(j, k)` of
`(matBlock (transpose3 B) (transpose3 A) j k).tikhonovObjective` with weight `γ ^ 2 / 2` plus the
`A`- and `B`-regularization terms. -/
theorem regBmdObj_eq_sum_tikhonovC {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    (β γ : ℝ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    regBmdObj T lam β γ A B C = (∑ j : Fin p, ∑ k : Fin n,
      (matBlock (transpose3 B) (transpose3 A) j k).tikhonovObjective
        (WithLp.toLp 2 (tubeVec (transpose3 T) j k)) (γ ^ 2 / 2)
        (WithLp.toLp 2 (tubeVec (transpose3 C) j k))) +
      (1 / 2) * (‖WithLp.toLp 2 (regOpA n m lam *ᵥ tvec (transpose3Sq A))‖ ^ 2 +
        ‖WithLp.toLp 2 (regOpB m p ℓ β *ᵥ tvec B)‖ ^ 2) := by
  rw [regBmdObj_eq_sum_fibersC]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    rw [Matrix.tikhonovObjective_def, half_smul_norm_sq, norm_sub_rev]; rfl

/-- Fiberwise decoupling of `regBmdObj` into `n * m` independent weighted-Tikhonov tube-fiber
objectives for updating the first factor `A` via `transpose3Sq`. -/
theorem regBmdObj_eq_sum_fibersA {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    (β γ : ℝ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    regBmdObj T lam β γ A B C = (∑ k : Fin n, ∑ i : Fin m,
      (‖WithLp.toLp 2 (tubeVec (transpose3Sq T) k i - matBlock (transpose3Sq C) (transpose3Sq B)
          k i *ᵥ tubeVec (transpose3Sq A) k i)‖ ^ 2 +
        (1 / 2) * ‖WithLp.toLp 2 (regDiagMat lam *ᵥ tubeVec (transpose3Sq A) k i)‖ ^ 2)) +
      (1 / 2) * (‖WithLp.toLp 2 (regOpB m p ℓ β *ᵥ tvec B)‖ ^ 2 +
        ‖WithLp.toLp 2 (regOpC p n ℓ γ *ᵥ tvec (transpose3 C))‖ ^ 2) := by
  rw [regBmdObj_def, ← frobNormSq3_transpose3Sq (T - bmp A B C), transpose3Sq_sub,
    bmp_transpose3Sq, frobNormSq3_sub_bmp_eq_sum_matBlock, norm_regOpA_mulVec_tvec_sq]
  simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum]; ring

/-- Isometric Euclidean parameter space `ℝ^{nmℓ + mpℓ + pnℓ}` storing `(tvec A^{⊤²}, tvec B,
tvec C^⊤)` for regularized BMD-ALS. -/
abbrev RegParamSpace (m p n ℓ : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (n * m * ℓ + m * p * ℓ + p * n * ℓ))

/-- Packs `(A, B, C)` into `RegParamSpace m p n ℓ` via `(tvec A^{⊤²}, tvec B, tvec C^⊤)`. -/
def regPack {m p n ℓ : ℕ} (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    RegParamSpace m p n ℓ :=
  WithLp.toLp 2 (Fin.addCases (Fin.addCases (tvec (transpose3Sq A)) (tvec B)) (tvec (transpose3 C)))
/-- Definitional formula for `regPack`. -/
theorem regPack_def {m p n ℓ : ℕ} (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) : regPack A B C = WithLp.toLp 2
      (Fin.addCases (Fin.addCases (tvec (transpose3Sq A)) (tvec B)) (tvec (transpose3 C))) := rfl
@[simp] theorem regPack_apply {m p n ℓ : ℕ} (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) (idx : Fin (n * m * ℓ + m * p * ℓ + p * n * ℓ)) : regPack A B C idx =
      Fin.addCases (Fin.addCases (tvec (transpose3Sq A)) (tvec B)) (tvec (transpose3 C)) idx := rfl

/-- Extracts the first factor tensor `A : Tensor3 m ℓ n ℝ` from `ω : RegParamSpace m p n ℓ`. -/
def regUnpackA {m p n ℓ : ℕ} (ω : RegParamSpace m p n ℓ) : Tensor3 m ℓ n ℝ :=
  transpose3 (tfold n m ℓ fun idx ↦ ω (Fin.castAdd (p * n * ℓ) (Fin.castAdd (m * p * ℓ) idx)))
/-- Definitional formula for `regUnpackA`. -/
theorem regUnpackA_def {m p n ℓ : ℕ} (ω : RegParamSpace m p n ℓ) :
    regUnpackA ω = transpose3
      (tfold n m ℓ fun idx ↦ ω (Fin.castAdd (p * n * ℓ) (Fin.castAdd (m * p * ℓ) idx))) := rfl
/-- Extracts the second factor tensor `B : Tensor3 m p ℓ ℝ` from `ω : RegParamSpace m p n ℓ`. -/
def regUnpackB {m p n ℓ : ℕ} (ω : RegParamSpace m p n ℓ) : Tensor3 m p ℓ ℝ :=
  tfold m p ℓ fun idx ↦ ω (Fin.castAdd (p * n * ℓ) (Fin.natAdd (n * m * ℓ) idx))
/-- Definitional formula for `regUnpackB`. -/
theorem regUnpackB_def {m p n ℓ : ℕ} (ω : RegParamSpace m p n ℓ) :
    regUnpackB ω =
      tfold m p ℓ fun idx ↦ ω (Fin.castAdd (p * n * ℓ) (Fin.natAdd (n * m * ℓ) idx)) := rfl
/-- Extracts the third factor tensor `C : Tensor3 ℓ p n ℝ` from `ω : RegParamSpace m p n ℓ`. -/
def regUnpackC {m p n ℓ : ℕ} (ω : RegParamSpace m p n ℓ) : Tensor3 ℓ p n ℝ :=
  transpose3Sq (tfold p n ℓ fun idx ↦ ω (Fin.natAdd (n * m * ℓ + m * p * ℓ) idx))
/-- Definitional formula for `regUnpackC`. -/
theorem regUnpackC_def {m p n ℓ : ℕ} (ω : RegParamSpace m p n ℓ) :
    regUnpackC ω =
      transpose3Sq (tfold p n ℓ fun idx ↦ ω (Fin.natAdd (n * m * ℓ + m * p * ℓ) idx)) := rfl
/-- Unpacks `ω : RegParamSpace m p n ℓ` into its factor triple `(A, B, C)`. -/
def regUnpack {m p n ℓ : ℕ} (ω : RegParamSpace m p n ℓ) :
    Tensor3 m ℓ n ℝ × Tensor3 m p ℓ ℝ × Tensor3 ℓ p n ℝ :=
  (regUnpackA ω, regUnpackB ω, regUnpackC ω)
/-- Definitional formula for `regUnpack`. -/
theorem regUnpack_def {m p n ℓ : ℕ} (ω : RegParamSpace m p n ℓ) :
    regUnpack ω = (regUnpackA ω, regUnpackB ω, regUnpackC ω) := rfl

@[simp] theorem regUnpackA_regPack {m p n ℓ : ℕ} (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) : regUnpackA (regPack A B C) = A := by
  rw [regUnpackA, show (fun idx ↦ regPack A B C (Fin.castAdd (p * n * ℓ)
    (Fin.castAdd (m * p * ℓ) idx))) = tvec (transpose3Sq A) by ext idx; simp,
    tfold_tvec, transpose3_transpose3Sq]
@[simp] theorem regUnpackB_regPack {m p n ℓ : ℕ} (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) : regUnpackB (regPack A B C) = B := by
  rw [regUnpackB, show (fun idx ↦ regPack A B C (Fin.castAdd (p * n * ℓ)
    (Fin.natAdd (n * m * ℓ) idx))) = tvec B by ext idx; simp, tfold_tvec]
@[simp] theorem regUnpackC_regPack {m p n ℓ : ℕ} (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) : regUnpackC (regPack A B C) = C := by
  rw [regUnpackC, show (fun idx ↦ regPack A B C (Fin.natAdd (n * m * ℓ + m * p * ℓ) idx)) =
    tvec (transpose3 C) by ext idx; simp, tfold_tvec, transpose3Sq_transpose3]
@[simp] theorem regUnpack_regPack {m p n ℓ : ℕ} (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) : regUnpack (regPack A B C) = (A, B, C) := by
  rw [regUnpack_def, regUnpackA_regPack, regUnpackB_regPack, regUnpackC_regPack]
@[simp] theorem regPack_regUnpack {m p n ℓ : ℕ} (ω : RegParamSpace m p n ℓ) :
    regPack (regUnpackA ω) (regUnpackB ω) (regUnpackC ω) = ω := by
  ext idx; rw [regPack_apply, regUnpackA, transpose3Sq_transpose3, tvec_tfold, regUnpackB,
    tvec_tfold, regUnpackC, transpose3_transpose3Sq, tvec_tfold]
  refine Fin.addCases (fun ab ↦ ?_) (fun c ↦ ?_) idx
  · simp only [Fin.addCases_left]; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) ab <;> simp
  · simp

/-- `regPack` commutes with componentwise factor addition. -/
theorem regPack_add {m p n ℓ : ℕ} (A₁ A₂ : Tensor3 m ℓ n ℝ) (B₁ B₂ : Tensor3 m p ℓ ℝ)
    (C₁ C₂ : Tensor3 ℓ p n ℝ) :
    regPack (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) = regPack A₁ B₁ C₁ + regPack A₂ B₂ C₂ := by
  ext idx; rw [PiLp.add_apply, regPack_apply, regPack_apply, regPack_apply]
  refine Fin.addCases (fun ab ↦ ?_) (fun c ↦ ?_) idx
  · simp only [Fin.addCases_left]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) ab <;> simp [transpose3Sq_add, tvec_add]
  · simp [transpose3_add, tvec_add]

/-- `regPack` commutes with scalar multiplication. -/
theorem regPack_smul {m p n ℓ : ℕ} (r : ℝ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) : regPack (r • A) (r • B) (r • C) = r • regPack A B C := by
  ext idx; rw [PiLp.smul_apply, smul_eq_mul, regPack_apply, regPack_apply]
  refine Fin.addCases (fun ab ↦ ?_) (fun c ↦ ?_) idx
  · simp only [Fin.addCases_left]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) ab <;> simp [transpose3Sq_smul, tvec_smul]
  · simp [transpose3_smul, tvec_smul]

/-- `regPack` commutes with componentwise factor subtraction. -/
theorem regPack_sub {m p n ℓ : ℕ} (A₁ A₂ : Tensor3 m ℓ n ℝ) (B₁ B₂ : Tensor3 m p ℓ ℝ)
    (C₁ C₂ : Tensor3 ℓ p n ℝ) :
    regPack (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) = regPack A₁ B₁ C₁ - regPack A₂ B₂ C₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ A₂,
    ← neg_one_smul ℝ B₂, ← neg_one_smul ℝ C₂, regPack_add, regPack_smul, neg_one_smul]

/-- Squared Euclidean norm on `RegParamSpace m p n ℓ` equals the sum of squared Frobenius norms of
the three tensor factors. -/
theorem norm_regPack_sq {m p n ℓ : ℕ} (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) :
    ‖regPack A B C‖ ^ 2 = frobNormSq3 A + frobNormSq3 B + frobNormSq3 C := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp_rw [regPack_apply]
  rw [Fin.sum_univ_add (a := n * m * ℓ + m * p * ℓ), Fin.sum_univ_add (a := n * m * ℓ)]
  simp only [Fin.addCases_left, Fin.addCases_right]
  rw [show ∑ a, (tvec (transpose3Sq A) a) ^ 2 = frobNormSq3 A by
      rw [← frobNormSq3_transpose3Sq A, ← norm_tvecEuclidean_sq, tvecEuclidean_def,
        EuclideanSpace.real_norm_sq_eq],
    show ∑ b, (tvec B b) ^ 2 = frobNormSq3 B by
      rw [← norm_tvecEuclidean_sq B, tvecEuclidean_def, EuclideanSpace.real_norm_sq_eq],
    show ∑ c, (tvec (transpose3 C) c) ^ 2 = frobNormSq3 C by
      rw [← frobNormSq3_transpose3 C, ← norm_tvecEuclidean_sq, tvecEuclidean_def,
        EuclideanSpace.real_norm_sq_eq]]

/-- Isometric squared-distance decomposition on `RegParamSpace m p n ℓ` in terms of unpacked tensor
factor differences. -/
theorem norm_sub_sq_regUnpack {m p n ℓ : ℕ} (ω₁ ω₂ : RegParamSpace m p n ℓ) :
    ‖ω₁ - ω₂‖ ^ 2 = frobNormSq3 (regUnpackA ω₁ - regUnpackA ω₂) +
      frobNormSq3 (regUnpackB ω₁ - regUnpackB ω₂) +
      frobNormSq3 (regUnpackC ω₁ - regUnpackC ω₂) := by
  conv_lhs => rw [← regPack_regUnpack ω₁, ← regPack_regUnpack ω₂]
  rw [← regPack_sub, norm_regPack_sq]

/-- Tikhonov-regularized BMD objective `Ψ` viewed directly on `RegParamSpace m p n ℓ`. -/
noncomputable def regParamObj {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    (β γ : ℝ) (ω : RegParamSpace m p n ℓ) : ℝ :=
  regBmdObj T lam β γ (regUnpackA ω) (regUnpackB ω) (regUnpackC ω)
/-- Definitional formula for `regParamObj`. -/
theorem regParamObj_def {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ) (β γ : ℝ)
    (ω : RegParamSpace m p n ℓ) :
    regParamObj T lam β γ ω = regBmdObj T lam β γ (regUnpackA ω) (regUnpackB ω) (regUnpackC ω) :=
  rfl
@[simp] theorem regParamObj_regPack {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    (β γ : ℝ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    regParamObj T lam β γ (regPack A B C) = regBmdObj T lam β γ A B C := by
  rw [regParamObj_def, regUnpackA_regPack, regUnpackB_regPack, regUnpackC_regPack]
/-- Nonnegativity of `regParamObj` on `RegParamSpace m p n ℓ`. -/
theorem regParamObj_nonneg {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ) (β γ : ℝ)
    (ω : RegParamSpace m p n ℓ) : 0 ≤ regParamObj T lam β γ ω := regBmdObj_nonneg T lam β γ _ _ _

end RegObjective

/-! ### Closed-Form Regularized Updates and Block-Minimization Equivalence -/

section RegUpdates

/-- Closed-form Tikhonov-regularized ALS update for the middle factor tensor `B`. -/
noncomputable def regUpdateB {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (β : ℝ)
    (A : Tensor3 m ℓ n ℝ) (C : Tensor3 ℓ p n ℝ) : Tensor3 m p ℓ ℝ := fun i j t ↦
  let H := matBlock A C i j; let L : Matrix (Fin ℓ) (Fin ℓ) ℝ := β • 1
  (((Hᵀ * H + (1 / 2 : ℝ) • (Lᵀ * L))⁻¹ * Hᵀ) *ᵥ tubeVec T i j) t
/-- Definitional formula for `regUpdateB`. -/
theorem regUpdateB_def {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (β : ℝ) (A : Tensor3 m ℓ n ℝ)
    (C : Tensor3 ℓ p n ℝ) : regUpdateB T β A C = fun i j t ↦ let H := matBlock A C i j
      let L : Matrix (Fin ℓ) (Fin ℓ) ℝ := β • 1
      (((Hᵀ * H + (1 / 2 : ℝ) • (Lᵀ * L))⁻¹ * Hᵀ) *ᵥ tubeVec T i j) t := rfl

/-- Closed-form Tikhonov-regularized ALS update for the third factor tensor `C`. -/
noncomputable def regUpdateC {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (γ : ℝ)
    (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) : Tensor3 ℓ p n ℝ := transpose3Sq fun j k t ↦
  let H := matBlock (transpose3 B) (transpose3 A) j k; let L : Matrix (Fin ℓ) (Fin ℓ) ℝ := γ • 1
  (((Hᵀ * H + (1 / 2 : ℝ) • (Lᵀ * L))⁻¹ * Hᵀ) *ᵥ tubeVec (transpose3 T) j k) t
/-- Definitional formula for `regUpdateC`. -/
theorem regUpdateC_def {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (γ : ℝ) (A : Tensor3 m ℓ n ℝ)
    (B : Tensor3 m p ℓ ℝ) : regUpdateC T γ A B = transpose3Sq fun j k t ↦
      let H := matBlock (transpose3 B) (transpose3 A) j k; let L : Matrix (Fin ℓ) (Fin ℓ) ℝ := γ • 1
      (((Hᵀ * H + (1 / 2 : ℝ) • (Lᵀ * L))⁻¹ * Hᵀ) *ᵥ tubeVec (transpose3 T) j k) t := rfl

/-- Closed-form Tikhonov-regularized ALS update for the first factor tensor `A`. -/
noncomputable def regUpdateA {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) : Tensor3 m ℓ n ℝ := transpose3 fun k i t ↦
  let H := matBlock (transpose3Sq C) (transpose3Sq B) k i; let L := regDiagMat lam
  (((Hᵀ * H + (1 / 2 : ℝ) • (Lᵀ * L))⁻¹ * Hᵀ) *ᵥ tubeVec (transpose3Sq T) k i) t
/-- Definitional formula for `regUpdateA`. -/
theorem regUpdateA_def {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) : regUpdateA T lam B C = transpose3 fun k i t ↦
      let H := matBlock (transpose3Sq C) (transpose3Sq B) k i; let L := regDiagMat lam
      (((Hᵀ * H + (1 / 2 : ℝ) • (Lᵀ * L))⁻¹ * Hᵀ) *ᵥ tubeVec (transpose3Sq T) k i) t := rfl

private lemma half_smul_eye_sq {ℓ : ℕ} (κ : ℝ) :
    (1 / 2 : ℝ) • ((κ • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ))ᵀ *
        (κ • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ))) = (κ ^ 2 / 2) • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) := by
  ext a b; by_cases hab : a = b <;> simp [hab, Matrix.transpose_smul]; ring

private lemma regUpdateB_fiber_eq_tikhonov {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (β : ℝ)
    (A : Tensor3 m ℓ n ℝ) (C : Tensor3 ℓ p n ℝ) (i : Fin m) (j : Fin p) :
    WithLp.toLp 2 (tubeVec (regUpdateB T β A C) i j) =
      ((matBlock A C i j).tikhonovMatrix (β ^ 2 / 2)).toEuclideanLin
        (WithLp.toLp 2 (tubeVec T i j)) := by
  ext t; rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.tikhonovMatrix_def,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [tubeVec_apply, regUpdateB_def]; rw [half_smul_eye_sq β]; rfl

private lemma regUpdateC_fiber_eq_tikhonov {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (γ : ℝ)
    (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) (j : Fin p) (k : Fin n) :
    WithLp.toLp 2 (tubeVec (transpose3 (regUpdateC T γ A B)) j k) =
      ((matBlock (transpose3 B) (transpose3 A) j k).tikhonovMatrix (γ ^ 2 / 2)).toEuclideanLin
        (WithLp.toLp 2 (tubeVec (transpose3 T) j k)) := by
  ext t; rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.tikhonovMatrix_def,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [tubeVec_apply, regUpdateC_def, transpose3_transpose3Sq]; rw [half_smul_eye_sq γ]; rfl

private lemma posDef_transpose_mul_add_half_diag {d ℓ : ℕ}
    (H : Matrix (Fin d) (Fin ℓ) ℝ) {lam : Fin ℓ → ℝ} (hlam : ∀ t, 0 < lam t) :
    (Hᵀ * H + (1 / 2 : ℝ) • ((regDiagMat lam)ᵀ * regDiagMat lam)).PosDef := by
  have h1 : (Hᵀ * H).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self H
  rw [show ((1 / 2 : ℝ) • ((regDiagMat lam)ᵀ * regDiagMat lam)) =
      Matrix.diagonal (fun t ↦ (1 / 2 : ℝ) * lam t ^ 2) by
    rw [regDiagMat_def, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext a b; by_cases hab : a = b <;> simp [hab, sq]]
  exact Matrix.PosDef.posSemidef_add h1
    (Matrix.PosDef.diagonal fun t ↦ mul_pos (by norm_num) (sq_pos_of_pos (hlam t)))

private lemma weightedTikhonov_sub_min {d ℓ : ℕ} (H : Matrix (Fin d) (Fin ℓ) ℝ)
    (y : Fin d → ℝ) {lam : Fin ℓ → ℝ} (hlam : ∀ t, 0 < lam t) (x : Fin ℓ → ℝ) :
    let L := regDiagMat lam; let x_hat := ((Hᵀ * H + (1 / 2 : ℝ) • (Lᵀ * L))⁻¹ * Hᵀ) *ᵥ y
    (‖WithLp.toLp 2 (y - H *ᵥ x)‖ ^ 2 + (1 / 2) * ‖WithLp.toLp 2 (L *ᵥ x)‖ ^ 2) -
      (‖WithLp.toLp 2 (y - H *ᵥ x_hat)‖ ^ 2 + (1 / 2) * ‖WithLp.toLp 2 (L *ᵥ x_hat)‖ ^ 2) =
      ‖WithLp.toLp 2 (H *ᵥ (x - x_hat))‖ ^ 2 +
        (1 / 2) * ‖WithLp.toLp 2 (L *ᵥ (x - x_hat))‖ ^ 2 := by
  intro L x_hat; set M := Hᵀ * H + (1 / 2 : ℝ) • (Lᵀ * L)
  have hdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp (posDef_transpose_mul_add_half_diag H hlam).isUnit
  have hstat : M *ᵥ x_hat = Hᵀ *ᵥ y := by
    dsimp only [M, x_hat]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  set δ := x - x_hat; have hx : x = x_hat + δ := (add_sub_cancel x_hat x).symm
  have hsplit1 : WithLp.toLp 2 (y - H *ᵥ x) =
      WithLp.toLp 2 (y - H *ᵥ x_hat) - WithLp.toLp 2 (H *ᵥ δ) := by
    ext i; rw [hx, Matrix.mulVec_add]; simp only [Pi.sub_apply, Pi.add_apply, PiLp.sub_apply]; ring
  have hsplit2 : WithLp.toLp 2 (L *ᵥ x) = WithLp.toLp 2 (L *ᵥ x_hat) + WithLp.toLp 2 (L *ᵥ δ) := by
    ext i; rw [hx, Matrix.mulVec_add]; rfl
  have hcoord : ∀ t : Fin ℓ, ((Lᵀ * L) *ᵥ x_hat) t = 2 * (Hᵀ *ᵥ (y - H *ᵥ x_hat)) t := fun t ↦ by
    have hst := congrFun hstat t
    have hM_mul : (M *ᵥ x_hat) t = (Hᵀ *ᵥ (H *ᵥ x_hat)) t +
        (1 / 2 : ℝ) * ((Lᵀ * L) *ᵥ x_hat) t := by
      dsimp [M]; rw [Matrix.add_mulVec, Matrix.smul_mulVec]; nth_rw 1 [← Matrix.mulVec_mulVec]; rfl
    rw [hM_mul] at hst; rw [Matrix.mulVec_sub, Pi.sub_apply]; linarith
  have hcross : ⟪WithLp.toLp 2 (L *ᵥ x_hat), WithLp.toLp 2 (L *ᵥ δ)⟫ -
      2 * ⟪WithLp.toLp 2 (y - H *ᵥ x_hat), WithLp.toLp 2 (H *ᵥ δ)⟫ = 0 := by
    have hi1 : ⟪WithLp.toLp 2 (L *ᵥ x_hat), WithLp.toLp 2 (L *ᵥ δ)⟫ = δ ⬝ᵥ ((Lᵀ * L) *ᵥ x_hat) :=
      by rw [PiLp.inner_apply]; change (L *ᵥ δ) ⬝ᵥ (L *ᵥ x_hat) = _; rw [dotProduct_comm,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
    have hi2 : ⟪WithLp.toLp 2 (y - H *ᵥ x_hat), WithLp.toLp 2 (H *ᵥ δ)⟫ =
        δ ⬝ᵥ (Hᵀ *ᵥ (y - H *ᵥ x_hat)) := by
      rw [PiLp.inner_apply]; change (H *ᵥ δ) ⬝ᵥ (y - H *ᵥ x_hat) = _
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    rw [hi1, hi2]
    change ∑ t, δ t * ((Lᵀ * L) *ᵥ x_hat) t - 2 * ∑ t, δ t * (Hᵀ *ᵥ (y - H *ᵥ x_hat)) t = 0
    simp_rw [hcoord]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun t _ ↦ by ring
  rw [hsplit1, hsplit2, norm_sub_sq_real, norm_add_sq_real]; linarith

/-- Single cyclic sweep `(A, B, C) ↦ (A⁺, B⁺, C⁺)` of regularized BMD-ALS on factor triples. -/
noncomputable def regAlsStep {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ) (β γ : ℝ)
    (state : Tensor3 m ℓ n ℝ × Tensor3 m p ℓ ℝ × Tensor3 ℓ p n ℝ) :
    Tensor3 m ℓ n ℝ × Tensor3 m p ℓ ℝ × Tensor3 ℓ p n ℝ :=
  let B' := regUpdateB T β state.1 state.2.2; let C' := regUpdateC T γ state.1 B'
  (regUpdateA T lam B' C', B', C')
/-- Definitional formula for `regAlsStep`. -/
theorem regAlsStep_def {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ) (β γ : ℝ)
    (state : Tensor3 m ℓ n ℝ × Tensor3 m p ℓ ℝ × Tensor3 ℓ p n ℝ) : regAlsStep T lam β γ state =
      let B' := regUpdateB T β state.1 state.2.2; let C' := regUpdateC T γ state.1 B'
      (regUpdateA T lam B' C', B', C') := rfl

/-- Single cyclic sweep of regularized BMD-ALS on `RegParamSpace m p n ℓ`. -/
noncomputable def regAlsStepParam {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    (β γ : ℝ) (ω : RegParamSpace m p n ℓ) : RegParamSpace m p n ℓ :=
  let B' := regUpdateB T β (regUnpackA ω) (regUnpackC ω)
  let C' := regUpdateC T γ (regUnpackA ω) B'; regPack (regUpdateA T lam B' C') B' C'
/-- Definitional formula for `regAlsStepParam`. -/
theorem regAlsStepParam_def {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ) (β γ : ℝ)
    (ω : RegParamSpace m p n ℓ) : regAlsStepParam T lam β γ ω =
      let B' := regUpdateB T β (regUnpackA ω) (regUnpackC ω)
      let C' := regUpdateC T γ (regUnpackA ω) B'; regPack (regUpdateA T lam B' C') B' C' := rfl

/-- Regularized BMD-ALS iterate sequence on tensor factor triples `(A^k, B^k, C^k)`. -/
noncomputable def regAlsIter {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ) (β γ : ℝ)
    (state₀ : Tensor3 m ℓ n ℝ × Tensor3 m p ℓ ℝ × Tensor3 ℓ p n ℝ) :
    ℕ → Tensor3 m ℓ n ℝ × Tensor3 m p ℓ ℝ × Tensor3 ℓ p n ℝ
  | 0 => state₀ | k + 1 => regAlsStep T lam β γ (regAlsIter T lam β γ state₀ k)
@[simp] theorem regAlsIter_zero {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ) (β γ : ℝ)
    (state₀ : Tensor3 m ℓ n ℝ × Tensor3 m p ℓ ℝ × Tensor3 ℓ p n ℝ) :
    regAlsIter T lam β γ state₀ 0 = state₀ := rfl
@[simp] theorem regAlsIter_succ {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ) (β γ : ℝ)
    (state₀ : Tensor3 m ℓ n ℝ × Tensor3 m p ℓ ℝ × Tensor3 ℓ p n ℝ) (k : ℕ) :
    regAlsIter T lam β γ state₀ (k + 1) =
      regAlsStep T lam β γ (regAlsIter T lam β γ state₀ k) := rfl

/-- Regularized BMD-ALS iterate sequence `ω^k` on `RegParamSpace m p n ℓ`. -/
noncomputable def regAlsIterParam {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    (β γ : ℝ) (ω₀ : RegParamSpace m p n ℓ) : ℕ → RegParamSpace m p n ℓ
  | 0 => ω₀ | k + 1 => regAlsStepParam T lam β γ (regAlsIterParam T lam β γ ω₀ k)
@[simp] theorem regAlsIterParam_zero {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    (β γ : ℝ) (ω₀ : RegParamSpace m p n ℓ) : regAlsIterParam T lam β γ ω₀ 0 = ω₀ := rfl
@[simp] theorem regAlsIterParam_succ {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    (β γ : ℝ) (ω₀ : RegParamSpace m p n ℓ) (k : ℕ) : regAlsIterParam T lam β γ ω₀ (k + 1) =
      regAlsStepParam T lam β γ (regAlsIterParam T lam β γ ω₀ k) := rfl

/-- Exact sequential block-minimization predicate for a trajectory `ω : ℕ → RegParamSpace m p n ℓ`
under the cyclic regularized BMD-ALS update order `B`, then `C`, then `A`. -/
def IsRegAlsSeq {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ) (β γ : ℝ)
    (ω : ℕ → RegParamSpace m p n ℓ) : Prop := ∀ k : ℕ,
  (∀ B, regBmdObj T lam β γ (regUnpackA (ω k)) (regUnpackB (ω (k + 1))) (regUnpackC (ω k)) ≤
      regBmdObj T lam β γ (regUnpackA (ω k)) B (regUnpackC (ω k))) ∧
  (∀ C, regBmdObj T lam β γ (regUnpackA (ω k)) (regUnpackB (ω (k + 1))) (regUnpackC (ω (k + 1))) ≤
      regBmdObj T lam β γ (regUnpackA (ω k)) (regUnpackB (ω (k + 1))) C) ∧
  (∀ A, regBmdObj T lam β γ (regUnpackA (ω (k + 1))) (regUnpackB (ω (k + 1)))
        (regUnpackC (ω (k + 1))) ≤
      regBmdObj T lam β γ A (regUnpackB (ω (k + 1))) (regUnpackC (ω (k + 1))))
/-- Definitional formula for `IsRegAlsSeq`. -/
theorem isRegAlsSeq_def {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ) (β γ : ℝ)
    (ω : ℕ → RegParamSpace m p n ℓ) : IsRegAlsSeq T lam β γ ω = (∀ k : ℕ,
      (∀ B, regBmdObj T lam β γ (regUnpackA (ω k)) (regUnpackB (ω (k + 1))) (regUnpackC (ω k)) ≤
          regBmdObj T lam β γ (regUnpackA (ω k)) B (regUnpackC (ω k))) ∧
      (∀ C, regBmdObj T lam β γ (regUnpackA (ω k)) (regUnpackB (ω (k + 1)))
            (regUnpackC (ω (k + 1))) ≤
          regBmdObj T lam β γ (regUnpackA (ω k)) (regUnpackB (ω (k + 1))) C) ∧
      (∀ A, regBmdObj T lam β γ (regUnpackA (ω (k + 1))) (regUnpackB (ω (k + 1)))
            (regUnpackC (ω (k + 1))) ≤
          regBmdObj T lam β γ A (regUnpackB (ω (k + 1))) (regUnpackC (ω (k + 1))))) := rfl
@[simp, grind =] theorem isRegAlsSeq_iff {m p n ℓ : ℕ} {T : Tensor3 m p n ℝ}
    {lam : Fin ℓ → ℝ} {β γ : ℝ} {ω : ℕ → RegParamSpace m p n ℓ} :
    IsRegAlsSeq T lam β γ ω ↔ ∀ k : ℕ,
      (∀ B, regBmdObj T lam β γ (regUnpackA (ω k)) (regUnpackB (ω (k + 1))) (regUnpackC (ω k)) ≤
          regBmdObj T lam β γ (regUnpackA (ω k)) B (regUnpackC (ω k))) ∧
      (∀ C, regBmdObj T lam β γ (regUnpackA (ω k)) (regUnpackB (ω (k + 1)))
            (regUnpackC (ω (k + 1))) ≤
          regBmdObj T lam β γ (regUnpackA (ω k)) (regUnpackB (ω (k + 1))) C) ∧
      (∀ A, regBmdObj T lam β γ (regUnpackA (ω (k + 1))) (regUnpackB (ω (k + 1)))
            (regUnpackC (ω (k + 1))) ≤
          regBmdObj T lam β γ A (regUnpackB (ω (k + 1))) (regUnpackC (ω (k + 1)))) := Iff.rfl

private lemma tikhonov_sum_sub_min {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {d ℓ : ℕ}
    (H : ι₁ → ι₂ → Matrix (Fin d) (Fin ℓ) ℝ) (y : ι₁ → ι₂ → Fin d → ℝ)
    (x x_hat : ι₁ → ι₂ → Fin ℓ → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hhat : ∀ i j, WithLp.toLp 2 (x_hat i j) =
      ((H i j).tikhonovMatrix μ).toEuclideanLin (WithLp.toLp 2 (y i j))) :
    (∑ i, ∑ j, (H i j).tikhonovObjective (WithLp.toLp 2 (y i j)) μ (WithLp.toLp 2 (x i j))) -
      (∑ i, ∑ j, (H i j).tikhonovObjective (WithLp.toLp 2 (y i j)) μ
        (WithLp.toLp 2 (x_hat i j))) =
      (∑ i, ∑ j, ‖WithLp.toLp 2 (H i j *ᵥ (x i j - x_hat i j))‖ ^ 2) +
        μ * ∑ i, ∑ j, ‖WithLp.toLp 2 (x i j - x_hat i j)‖ ^ 2 := by
  have hterm : ∀ i j,
      ((H i j).tikhonovObjective (WithLp.toLp 2 (y i j)) μ (WithLp.toLp 2 (x i j)) -
        (H i j).tikhonovObjective (WithLp.toLp 2 (y i j)) μ (WithLp.toLp 2 (x_hat i j))) =
      ‖WithLp.toLp 2 (H i j *ᵥ (x i j - x_hat i j))‖ ^ 2 +
        μ * ‖WithLp.toLp 2 (x i j - x_hat i j)‖ ^ 2 := fun i j ↦ by
    rw [hhat i j, Matrix.tikhonovObjective_sub_tikhonovMatrix _ _ hμ]
    rw [show WithLp.toLp 2 (x i j) -
        ((H i j).tikhonovMatrix μ).toEuclideanLin (WithLp.toLp 2 (y i j)) =
        WithLp.toLp 2 (x i j - x_hat i j) by rw [← hhat i j]; ext t; rfl]; rfl
  simp_rw [← Finset.sum_sub_distrib, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Exact quadratic excess identity around `regUpdateB T β A C` when `0 < β`. -/
theorem regBmdObj_sub_regUpdateB_eq {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    {β : ℝ} (hβ : 0 < β) (γ : ℝ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) :
    regBmdObj T lam β γ A B C - regBmdObj T lam β γ A (regUpdateB T β A C) C =
      frobNormSq3 (bmp A (B - regUpdateB T β A C) C) +
        (β ^ 2 / 2) * frobNormSq3 (B - regUpdateB T β A C) := by
  rw [regBmdObj_eq_sum_tikhonovB, regBmdObj_eq_sum_tikhonovB, add_sub_add_right_eq_sub,
    tikhonov_sum_sub_min (matBlock A C) (tubeVec T) (tubeVec B) (tubeVec (regUpdateB T β A C))
      (by positivity) (regUpdateB_fiber_eq_tikhonov T β A C)]
  simp only [← tubeVec_sub, ← frobNormSq3_eq_sum_tubeVec]
  congr 1; rw [frobNormSq3_eq_sum_tubeVec]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [matBlock_mulVec_tubeVec]

/-- Exact quadratic excess identity around `regUpdateC T γ A B` when `0 < γ`. -/
theorem regBmdObj_sub_regUpdateC_eq {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    (β : ℝ) {γ : ℝ} (hγ : 0 < γ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) :
    regBmdObj T lam β γ A B C - regBmdObj T lam β γ A B (regUpdateC T γ A B) =
      frobNormSq3 (bmp A B (C - regUpdateC T γ A B)) +
        (γ ^ 2 / 2) * frobNormSq3 (C - regUpdateC T γ A B) := by
  rw [regBmdObj_eq_sum_tikhonovC, regBmdObj_eq_sum_tikhonovC, add_sub_add_right_eq_sub,
    tikhonov_sum_sub_min (matBlock (transpose3 B) (transpose3 A)) (tubeVec (transpose3 T))
      (tubeVec (transpose3 C)) (tubeVec (transpose3 (regUpdateC T γ A B))) (by positivity)
      (regUpdateC_fiber_eq_tikhonov T γ A B)]
  simp only [← tubeVec_sub, ← transpose3_sub, ← frobNormSq3_eq_sum_tubeVec, frobNormSq3_transpose3]
  congr 1; rw [← frobNormSq3_transpose3 (bmp A B (C - regUpdateC T γ A B)), bmp_transpose3,
    frobNormSq3_eq_sum_tubeVec]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    rw [matBlock_mulVec_tubeVec, transpose3_sub]

/-- Exact quadratic excess identity around `regUpdateA T lam B C` when `∀ t, 0 < lam t`. -/
theorem regBmdObj_sub_regUpdateA_eq {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) {lam : Fin ℓ → ℝ}
    (hlam : ∀ t, 0 < lam t) (β γ : ℝ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) :
    regBmdObj T lam β γ A B C - regBmdObj T lam β γ (regUpdateA T lam B C) B C =
      frobNormSq3 (bmp (A - regUpdateA T lam B C) B C) + (1 / 2) * ‖WithLp.toLp 2
        (regOpA n m lam *ᵥ tvec (transpose3Sq (A - regUpdateA T lam B C)))‖ ^ 2 := by
  rw [regBmdObj_eq_sum_fibersA, regBmdObj_eq_sum_fibersA, add_sub_add_right_eq_sub,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ k : Fin n, ∀ i : Fin m,
      ((‖WithLp.toLp 2 (tubeVec (transpose3Sq T) k i - matBlock (transpose3Sq C) (transpose3Sq B)
            k i *ᵥ tubeVec (transpose3Sq A) k i)‖ ^ 2 +
          (1 / 2) * ‖WithLp.toLp 2 (regDiagMat lam *ᵥ tubeVec (transpose3Sq A) k i)‖ ^ 2) -
        (‖WithLp.toLp 2 (tubeVec (transpose3Sq T) k i - matBlock (transpose3Sq C) (transpose3Sq B)
            k i *ᵥ tubeVec (transpose3Sq (regUpdateA T lam B C)) k i)‖ ^ 2 +
          (1 / 2) * ‖WithLp.toLp 2
            (regDiagMat lam *ᵥ tubeVec (transpose3Sq (regUpdateA T lam B C)) k i)‖ ^ 2)) =
      ‖WithLp.toLp 2 (matBlock (transpose3Sq C) (transpose3Sq B) k i *ᵥ
          tubeVec (transpose3Sq (A - regUpdateA T lam B C)) k i)‖ ^ 2 + (1 / 2) * ‖WithLp.toLp 2
        (regDiagMat lam *ᵥ tubeVec (transpose3Sq (A - regUpdateA T lam B C)) k i)‖ ^ 2 := by
    intro k i
    have hid := weightedTikhonov_sub_min (matBlock (transpose3Sq C) (transpose3Sq B) k i)
      (tubeVec (transpose3Sq T) k i) hlam (tubeVec (transpose3Sq A) k i)
    dsimp only at hid
    rw [show (((matBlock (transpose3Sq C) (transpose3Sq B) k i)ᵀ *
          matBlock (transpose3Sq C) (transpose3Sq B) k i +
        (1 / 2 : ℝ) • ((regDiagMat lam)ᵀ * regDiagMat lam))⁻¹ *
        (matBlock (transpose3Sq C) (transpose3Sq B) k i)ᵀ) *ᵥ tubeVec (transpose3Sq T) k i =
      tubeVec (transpose3Sq (regUpdateA T lam B C)) k i by
        rw [regUpdateA_def, transpose3Sq_transpose3]; rfl] at hid
    convert hid using 3 <;> rw [transpose3Sq_sub, tubeVec_sub]
  simp_rw [← Finset.sum_sub_distrib, hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← norm_regOpA_mulVec_tvec_sq]
  congr 1; rw [← frobNormSq3_transpose3Sq (bmp (A - regUpdateA T lam B C) B C), bmp_transpose3Sq,
    frobNormSq3_eq_sum_tubeVec]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [matBlock_mulVec_tubeVec, transpose3Sq_sub]

/-- Minimum squared `A`-regularization weight `min_t (lam t ^ 2)`, defaulting to `1` if `ℓ = 0`. -/
noncomputable def regMinSq {ℓ : ℕ} (lam : Fin ℓ → ℝ) : ℝ :=
  if h : 0 < ℓ then Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (fun t ↦ lam t ^ 2)
  else 1
/-- Definitional formula for `regMinSq`. -/
theorem regMinSq_def {ℓ : ℕ} (lam : Fin ℓ → ℝ) : regMinSq lam =
    if h : 0 < ℓ then Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (fun t ↦ lam t ^ 2)
    else 1 := rfl
/-- Strict positivity of `regMinSq lam` whenever `∀ t, 0 < lam t`. -/
theorem regMinSq_pos {ℓ : ℕ} {lam : Fin ℓ → ℝ} (hlam : ∀ t, 0 < lam t) : 0 < regMinSq lam := by
  rw [regMinSq_def]; split_ifs
  · exact (Finset.lt_inf'_iff _).mpr fun t _ ↦ sq_pos_of_pos (hlam t)
  · exact one_pos
/-- `regMinSq lam` bounds `lam t ^ 2` from below for every mode index `t : Fin ℓ`. -/
theorem regMinSq_le {ℓ : ℕ} (lam : Fin ℓ → ℝ) (t : Fin ℓ) : regMinSq lam ≤ lam t ^ 2 := by
  have h : 0 < ℓ := Nat.pos_of_ne_zero (Fin.pos t).ne'
  rw [regMinSq_def]; split_ifs; exact Finset.inf'_le (fun s ↦ lam s ^ 2) (Finset.mem_univ t)

/-- Coercivity lower bound `regMinSq lam * frobNormSq3 A ≤ ‖L_a *ᵥ tvec (transpose3Sq A)‖₂²` for
the `A`-regularization operator `regOpA`. -/
theorem regMinSq_mul_frobNormSq3_le_regOpA {m n ℓ : ℕ} (lam : Fin ℓ → ℝ)
    (A : Tensor3 m ℓ n ℝ) : regMinSq lam * frobNormSq3 A ≤
      ‖WithLp.toLp 2 (regOpA n m lam *ᵥ tvec (transpose3Sq A))‖ ^ 2 := by
  rw [← frobNormSq3_transpose3Sq A, norm_regOpA_mulVec_tvec_sq, frobNormSq3_eq_sum_tubeVec,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  change regMinSq lam * (tubeVec (transpose3Sq A) k i t) ^ 2 ≤
    ((regDiagMat lam *ᵥ tubeVec (transpose3Sq A) k i) t) ^ 2
  rw [regDiagMat_def, Matrix.mulVec_diagonal, mul_pow]
  exact mul_le_mul_of_nonneg_right (regMinSq_le lam t) (sq_nonneg _)

private lemma globalMin_iff_eq_of_excess {d₁ d₂ d₃ : ℕ}
    (f : Tensor3 d₁ d₂ d₃ ℝ → ℝ) (x x₀ : Tensor3 d₁ d₂ d₃ ℝ) (c : ℝ) (hc : 0 < c)
    (hlb : ∀ y, c * frobNormSq3 (y - x₀) ≤ f y - f x₀) : (∀ y, f x ≤ f y) ↔ x = x₀ := by
  constructor
  · intro hmin
    exact sub_eq_zero.mp (frobNormSq3_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_right ((hlb x).trans (sub_nonpos.mpr (hmin x₀))) hc)
      (frobNormSq3_nonneg _)))
  · rintro rfl y; linarith [hlb y, mul_nonneg hc.le (frobNormSq3_nonneg (y - x))]

/-- When `0 < β`, `regUpdateB T β A C` is the unique global minimizer of
`B' ↦ regBmdObj T lam β γ A B' C`. -/
theorem regBmdObj_eq_regUpdateB_iff {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    {β : ℝ} (hβ : 0 < β) (γ : ℝ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) :
    (∀ B', regBmdObj T lam β γ A B C ≤ regBmdObj T lam β γ A B' C) ↔ B = regUpdateB T β A C :=
  globalMin_iff_eq_of_excess (fun B' ↦ regBmdObj T lam β γ A B' C) B (regUpdateB T β A C)
    (β ^ 2 / 2) (by positivity) fun B' ↦ by
      rw [regBmdObj_sub_regUpdateB_eq T lam hβ γ A B' C]
      exact le_add_of_nonneg_left (frobNormSq3_nonneg _)

/-- When `0 < γ`, `regUpdateC T γ A B` is the unique global minimizer of
`C' ↦ regBmdObj T lam β γ A B C'`. -/
theorem regBmdObj_eq_regUpdateC_iff {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    (β : ℝ) {γ : ℝ} (hγ : 0 < γ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) :
    (∀ C', regBmdObj T lam β γ A B C ≤ regBmdObj T lam β γ A B C') ↔ C = regUpdateC T γ A B :=
  globalMin_iff_eq_of_excess (fun C' ↦ regBmdObj T lam β γ A B C') C (regUpdateC T γ A B)
    (γ ^ 2 / 2) (by positivity) fun C' ↦ by
      rw [regBmdObj_sub_regUpdateC_eq T lam β hγ A B C']
      exact le_add_of_nonneg_left (frobNormSq3_nonneg _)

/-- When `∀ t, 0 < lam t`, `regUpdateA T lam B C` is the unique global minimizer of
`A' ↦ regBmdObj T lam β γ A' B C`. -/
theorem regBmdObj_eq_regUpdateA_iff {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) {lam : Fin ℓ → ℝ}
    (hlam : ∀ t, 0 < lam t) (β γ : ℝ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) :
    (∀ A', regBmdObj T lam β γ A B C ≤ regBmdObj T lam β γ A' B C) ↔ A = regUpdateA T lam B C :=
  globalMin_iff_eq_of_excess (fun A' ↦ regBmdObj T lam β γ A' B C) A (regUpdateA T lam B C)
    (regMinSq lam / 2) (half_pos (regMinSq_pos hlam)) fun A' ↦ by
      rw [regBmdObj_sub_regUpdateA_eq T hlam β γ A' B C]
      linarith [frobNormSq3_nonneg (bmp (A' - regUpdateA T lam B C) B C),
        regMinSq_mul_frobNormSq3_le_regOpA lam (A' - regUpdateA T lam B C)]

/-- Under strictly positive regularization weights `(∀ t, 0 < lam t)`, `0 < β`, `0 < γ`, sequential
block minimization `IsRegAlsSeq T lam β γ ω` is equivalent to the closed-form recurrence
`∀ k, ω (k + 1) = regAlsStepParam T lam β γ (ω k)`. -/
theorem isRegAlsSeq_iff_eq_regAlsStepParam {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ)
    {lam : Fin ℓ → ℝ} (hlam : ∀ t, 0 < lam t) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (ω : ℕ → RegParamSpace m p n ℓ) :
    IsRegAlsSeq T lam β γ ω ↔ ∀ k, ω (k + 1) = regAlsStepParam T lam β γ (ω k) := by
  constructor
  · intro h k; rcases (isRegAlsSeq_iff.mp h) k with ⟨hB, hC, hA⟩
    rw [← regPack_regUnpack (ω (k + 1)), (regBmdObj_eq_regUpdateA_iff T hlam β γ _ _ _).mp hA,
      (regBmdObj_eq_regUpdateC_iff T lam β hγ _ _ _).mp hC,
      (regBmdObj_eq_regUpdateB_iff T lam hβ γ _ _ _).mp hB, regAlsStepParam_def]
  · intro h; rw [isRegAlsSeq_iff]; intro k; rw [h k, regAlsStepParam_def]; dsimp only
    rw [regUnpackA_regPack, regUnpackB_regPack, regUnpackC_regPack]
    exact ⟨(regBmdObj_eq_regUpdateB_iff T lam hβ γ _ _ _).mpr rfl,
      (regBmdObj_eq_regUpdateC_iff T lam β hγ _ _ _).mpr rfl,
      (regBmdObj_eq_regUpdateA_iff T hlam β γ _ _ _).mpr rfl⟩

/-- Under strictly positive regularization weights, `regAlsIterParam T lam β γ ω₀` satisfies
`IsRegAlsSeq T lam β γ`. -/
theorem isRegAlsSeq_regAlsIterParam {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) {lam : Fin ℓ → ℝ}
    (hlam : ∀ t, 0 < lam t) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (ω₀ : RegParamSpace m p n ℓ) : IsRegAlsSeq T lam β γ (regAlsIterParam T lam β γ ω₀) :=
  (isRegAlsSeq_iff_eq_regAlsStepParam T hlam hβ hγ _).mpr fun _ ↦ rfl

end RegUpdates

/-! ### `μ`-Strong Convexity of Regularized Subproblems -/

section StrongConvexity

/-- Differentiable `μ`-strong convexity (`0 < μ`) on `EuclideanSpace ℝ (Fin d)`:
`∀ x y, h x + ⟪∇h(x), y - x⟫ + (μ / 2) * ‖y - x‖² ≤ h y`. -/
def IsMuStronglyConvex {d : ℕ} (μ : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < μ ∧ Differentiable ℝ h ∧
    ∀ x y, h x + inner ℝ (gradient h x) (y - x) + (μ / 2) * ‖y - x‖ ^ 2 ≤ h y
/-- Definitional formula for `IsMuStronglyConvex`. -/
theorem isMuStronglyConvex_def {d : ℕ} (μ : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMuStronglyConvex μ h = (0 < μ ∧ Differentiable ℝ h ∧
      ∀ x y, h x + inner ℝ (gradient h x) (y - x) + (μ / 2) * ‖y - x‖ ^ 2 ≤ h y) := rfl
@[simp, grind =] theorem isMuStronglyConvex_iff {d : ℕ} {μ : ℝ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} : IsMuStronglyConvex μ h ↔
      0 < μ ∧ Differentiable ℝ h ∧
        ∀ x y, h x + inner ℝ (gradient h x) (y - x) + (μ / 2) * ‖y - x‖ ^ 2 ≤ h y := Iff.rfl

/-- Regularized `B`-block subproblem objective `b ↦ Ψ(A, tfold b, C)` on Euclidean space. -/
noncomputable def regSubproblemB {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    (β γ : ℝ) (A : Tensor3 m ℓ n ℝ) (C : Tensor3 ℓ p n ℝ)
    (b : EuclideanSpace ℝ (Fin (m * p * ℓ))) : ℝ := regBmdObj T lam β γ A (tfold m p ℓ b.ofLp) C
/-- Definitional formula for `regSubproblemB`. -/
theorem regSubproblemB_def {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ) (β γ : ℝ)
    (A : Tensor3 m ℓ n ℝ) (C : Tensor3 ℓ p n ℝ) (b : EuclideanSpace ℝ (Fin (m * p * ℓ))) :
    regSubproblemB T lam β γ A C b = regBmdObj T lam β γ A (tfold m p ℓ b.ofLp) C := rfl

/-- Regularized `C`-block subproblem objective `c ↦ Ψ(A, B, (tfold c)^{⊤²})` on Euclidean space. -/
noncomputable def regSubproblemC {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    (β γ : ℝ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (c : EuclideanSpace ℝ (Fin (p * n * ℓ))) : ℝ :=
  regBmdObj T lam β γ A B (transpose3Sq (tfold p n ℓ c.ofLp))
/-- Definitional formula for `regSubproblemC`. -/
theorem regSubproblemC_def {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ) (β γ : ℝ)
    (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) (c : EuclideanSpace ℝ (Fin (p * n * ℓ))) :
    regSubproblemC T lam β γ A B c =
      regBmdObj T lam β γ A B (transpose3Sq (tfold p n ℓ c.ofLp)) := rfl

/-- Regularized `A`-block subproblem objective `a ↦ Ψ((tfold a)^⊤, B, C)` on Euclidean space. -/
noncomputable def regSubproblemA {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    (β γ : ℝ) (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ)
    (a : EuclideanSpace ℝ (Fin (n * m * ℓ))) : ℝ :=
  regBmdObj T lam β γ (transpose3 (tfold n m ℓ a.ofLp)) B C
/-- Definitional formula for `regSubproblemA`. -/
theorem regSubproblemA_def {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ) (β γ : ℝ)
    (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) (a : EuclideanSpace ℝ (Fin (n * m * ℓ))) :
    regSubproblemA T lam β γ B C a =
      regBmdObj T lam β γ (transpose3 (tfold n m ℓ a.ofLp)) B C := rfl

private lemma isMuStronglyConvex_quad_reg {d dF : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin dF)) (y₀ : EuclideanSpace ℝ (Fin dF))
    (W : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (w : Fin d → ℝ) (hW : ∀ x i, W x i = w i * x i) (hw : ∀ i, μ ≤ w i ^ 2) (c₀ : ℝ) :
    IsMuStronglyConvex μ (fun x ↦ ‖L x - y₀‖ ^ 2 + (1 / 2) * ‖W x‖ ^ 2 + c₀) := by
  have hderiv : ∀ x, HasFDerivAt (fun z ↦ ‖L z - y₀‖ ^ 2 + (1 / 2) * ‖W z‖ ^ 2 + c₀)
      (((2 : ℝ) • innerSL ℝ (L x - y₀)).comp L + (innerSL ℝ (W x)).comp W) x := fun x ↦ by
    have h1 := (hasStrictFDerivAt_norm_sq (L x - y₀)).hasFDerivAt.comp x
      (L.hasFDerivAt.sub_const y₀)
    rw [show (((2 : ℕ) • innerSL ℝ (L x - y₀)).comp L) =
      ((2 : ℝ) • innerSL ℝ (L x - y₀)).comp L by ext v; simp] at h1
    have h2 := ((hasStrictFDerivAt_norm_sq (W x)).hasFDerivAt.comp x W.hasFDerivAt).const_mul
      (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) • (((2 : ℕ) • innerSL ℝ (W x)).comp W) =
      (innerSL ℝ (W x)).comp W by ext v; simp] at h2
    exact (h1.add h2).add_const c₀
  refine ⟨hμ, fun x ↦ (hderiv x).differentiableAt, fun x y ↦ ?_⟩
  rw [inner_gradient_left, (hderiv x).fderiv]; set δ := y - x
  have hy : y = x + δ := (add_sub_cancel x y).symm
  have hL : ‖L y - y₀‖ ^ 2 = ‖L x - y₀‖ ^ 2 + 2 * ⟪L x - y₀, L δ⟫ + ‖L δ‖ ^ 2 := by
    rw [show L y - y₀ = (L x - y₀) + L δ by rw [hy, map_add]; abel, norm_add_sq_real]
  have hWsq : (1 / 2 : ℝ) * ‖W y‖ ^ 2 =
      (1 / 2 : ℝ) * ‖W x‖ ^ 2 + ⟪W x, W δ⟫ + (1 / 2 : ℝ) * ‖W δ‖ ^ 2 := by
    rw [show W y = W x + W δ by rw [hy, map_add], norm_add_sq_real]; ring
  have hf_val : (((2 : ℝ) • innerSL ℝ (L x - y₀)).comp L + (innerSL ℝ (W x)).comp W) δ =
      2 * ⟪L x - y₀, L δ⟫ + ⟪W x, W δ⟫ := by
    simp [add_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      ← inner_sub_left]
  have hW_lb : (μ / 2) * ‖δ‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖W δ‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_; rw [hW δ i, mul_pow]
    linarith [mul_le_mul_of_nonneg_right (hw i) (sq_nonneg (δ i))]
  dsimp only; rw [hf_val, hL, hWsq]; linarith [sq_nonneg ‖L δ‖]

private lemma tvecEuclidean_sub {m p n : ℕ} (X Y : Tensor3 m p n ℝ) :
    tvecEuclidean (X - Y) = tvecEuclidean X - tvecEuclidean Y := by
  ext idx; simp [tvecEuclidean_def, tvec_sub]

private noncomputable def matToEuclidCLM {d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℝ) :
    EuclideanSpace ℝ (Fin d₂) →L[ℝ] EuclideanSpace ℝ (Fin d₁) :=
  ((WithLp.linearEquiv 2 ℝ (Fin d₁ → ℝ)).symm.toLinearMap ∘ₗ M.mulVecLin ∘ₗ
    (WithLp.linearEquiv 2 ℝ (Fin d₂ → ℝ)).toLinearMap).toContinuousLinearMap

/-- When `0 < β`, `regSubproblemB T lam β γ A C` is `(β ^ 2)`-strongly convex. -/
theorem isMuStronglyConvex_regSubproblemB {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    {β : ℝ} (hβ : 0 < β) (γ : ℝ) (A : Tensor3 m ℓ n ℝ) (C : Tensor3 ℓ p n ℝ) :
    IsMuStronglyConvex (β ^ 2) (regSubproblemB T lam β γ A C) := by
  let L := matToEuclidCLM (matOp A C); let y₀ := tvecEuclidean T
  let W : EuclideanSpace ℝ (Fin (m * p * ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (m * p * ℓ)) :=
    β • ContinuousLinearMap.id ℝ _
  let c₀ := (1 / 2 : ℝ) * (‖WithLp.toLp 2 (regOpA n m lam *ᵥ tvec (transpose3Sq A))‖ ^ 2 +
    ‖WithLp.toLp 2 (regOpC p n ℓ γ *ᵥ tvec (transpose3 C))‖ ^ 2)
  have hrew : ∀ b, regSubproblemB T lam β γ A C b = ‖L b - y₀‖ ^ 2 + (1 / 2) * ‖W b‖ ^ 2 + c₀ :=
    fun b ↦ by
      have hLb : L b = tvecEuclidean (bmp A (tfold m p ℓ b.ofLp) C) := by
        change WithLp.toLp 2 (matOp A C *ᵥ b.ofLp) = _
        nth_rw 1 [← tvec_tfold b.ofLp]; rw [matOp_mulVec_tvec, tvecEuclidean_def]
      rw [regSubproblemB_def, regBmdObj_def, ← norm_tvecEuclidean_sq, tvecEuclidean_sub, ← hLb,
        norm_sub_rev, show ‖WithLp.toLp 2 (regOpB m p ℓ β *ᵥ tvec (tfold m p ℓ b.ofLp))‖ ^ 2 =
          ‖W b‖ ^ 2 by rw [regOpB_mulVec, tvec_tfold]; rfl]
      dsimp [y₀, c₀]; ring
  simpa only [funext hrew] using isMuStronglyConvex_quad_reg (sq_pos_of_pos hβ) L y₀ W
    (fun _ ↦ β) (fun x i ↦ by simp [W]) (fun _ ↦ le_rfl) c₀

/-- Existential `μ`-strong convexity of `regSubproblemB` when `0 < β`. -/
theorem exists_isMuStronglyConvex_regSubproblemB {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ)
    (lam : Fin ℓ → ℝ) {β : ℝ} (hβ : 0 < β) (γ : ℝ) (A : Tensor3 m ℓ n ℝ)
    (C : Tensor3 ℓ p n ℝ) : ∃ μ > 0, IsMuStronglyConvex μ (regSubproblemB T lam β γ A C) :=
  ⟨β ^ 2, sq_pos_of_pos hβ, isMuStronglyConvex_regSubproblemB T lam hβ γ A C⟩

/-- When `0 < γ`, `regSubproblemC T lam β γ A B` is `(γ ^ 2)`-strongly convex. -/
theorem isMuStronglyConvex_regSubproblemC {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    (β : ℝ) {γ : ℝ} (hγ : 0 < γ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) :
    IsMuStronglyConvex (γ ^ 2) (regSubproblemC T lam β γ A B) := by
  let L := matToEuclidCLM (matOp (transpose3 B) (transpose3 A))
  let y₀ := tvecEuclidean (transpose3 T)
  let W : EuclideanSpace ℝ (Fin (p * n * ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (p * n * ℓ)) :=
    γ • ContinuousLinearMap.id ℝ _
  let c₀ := (1 / 2 : ℝ) * (‖WithLp.toLp 2 (regOpA n m lam *ᵥ tvec (transpose3Sq A))‖ ^ 2 +
    ‖WithLp.toLp 2 (regOpB m p ℓ β *ᵥ tvec B)‖ ^ 2)
  have hrew : ∀ c, regSubproblemC T lam β γ A B c = ‖L c - y₀‖ ^ 2 + (1 / 2) * ‖W c‖ ^ 2 + c₀ :=
    fun c ↦ by
      have hLc : L c = tvecEuclidean (transpose3 (bmp A B (transpose3Sq (tfold p n ℓ c.ofLp)))) :=
        by change WithLp.toLp 2 (matOp (transpose3 B) (transpose3 A) *ᵥ c.ofLp) = _
           nth_rw 1 [← tvec_tfold c.ofLp, ← transpose3_transpose3Sq (tfold p n ℓ c.ofLp)]
           rw [matOp_mulVec_tvec, bmp_transpose3, tvecEuclidean_def]
      rw [regSubproblemC_def, regBmdObj_def, ← frobNormSq3_transpose3 (T - bmp A B _),
        transpose3_sub, ← norm_tvecEuclidean_sq, tvecEuclidean_sub, ← hLc, norm_sub_rev,
        show ‖WithLp.toLp 2
            (regOpC p n ℓ γ *ᵥ tvec (transpose3 (transpose3Sq (tfold p n ℓ c.ofLp))))‖ ^ 2 =
          ‖W c‖ ^ 2 by rw [transpose3_transpose3Sq, regOpC_mulVec, tvec_tfold]; rfl]
      dsimp [y₀, c₀]; ring
  simpa only [funext hrew] using isMuStronglyConvex_quad_reg (sq_pos_of_pos hγ) L y₀ W
    (fun _ ↦ γ) (fun x i ↦ by simp [W]) (fun _ ↦ le_rfl) c₀

/-- Existential `μ`-strong convexity of `regSubproblemC` when `0 < γ`. -/
theorem exists_isMuStronglyConvex_regSubproblemC {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ)
    (lam : Fin ℓ → ℝ) (β : ℝ) {γ : ℝ} (hγ : 0 < γ) (A : Tensor3 m ℓ n ℝ)
    (B : Tensor3 m p ℓ ℝ) : ∃ μ > 0, IsMuStronglyConvex μ (regSubproblemC T lam β γ A B) :=
  ⟨γ ^ 2, sq_pos_of_pos hγ, isMuStronglyConvex_regSubproblemC T lam β hγ A B⟩

/-- When `∀ t, 0 < lam t`, `regSubproblemA T lam β γ B C` is `(regMinSq lam)`-strongly convex. -/
theorem isMuStronglyConvex_regSubproblemA {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ)
    {lam : Fin ℓ → ℝ} (hlam : ∀ t, 0 < lam t) (β γ : ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) : IsMuStronglyConvex (regMinSq lam) (regSubproblemA T lam β γ B C) := by
  let L := matToEuclidCLM (matOp (transpose3Sq C) (transpose3Sq B))
  let y₀ := tvecEuclidean (transpose3Sq T); let W := matToEuclidCLM (regOpA n m lam)
  let c₀ := (1 / 2 : ℝ) * (‖WithLp.toLp 2 (regOpB m p ℓ β *ᵥ tvec B)‖ ^ 2 +
    ‖WithLp.toLp 2 (regOpC p n ℓ γ *ᵥ tvec (transpose3 C))‖ ^ 2)
  have hrew : ∀ a, regSubproblemA T lam β γ B C a = ‖L a - y₀‖ ^ 2 + (1 / 2) * ‖W a‖ ^ 2 + c₀ :=
    fun a ↦ by
      have hLa : L a = tvecEuclidean (transpose3Sq (bmp (transpose3 (tfold n m ℓ a.ofLp)) B C)) :=
        by change WithLp.toLp 2 (matOp (transpose3Sq C) (transpose3Sq B) *ᵥ a.ofLp) = _
           nth_rw 1 [← tvec_tfold a.ofLp, ← transpose3Sq_transpose3 (tfold n m ℓ a.ofLp)]
           rw [matOp_mulVec_tvec, bmp_transpose3Sq, tvecEuclidean_def]
      rw [regSubproblemA_def, regBmdObj_def, ← frobNormSq3_transpose3Sq (T - bmp _ B C),
        transpose3Sq_sub, ← norm_tvecEuclidean_sq, tvecEuclidean_sub, ← hLa, norm_sub_rev,
        show ‖WithLp.toLp 2
            (regOpA n m lam *ᵥ tvec (transpose3Sq (transpose3 (tfold n m ℓ a.ofLp))))‖ ^ 2 =
          ‖W a‖ ^ 2 by rw [transpose3Sq_transpose3, tvec_tfold]; rfl]
      dsimp [y₀, c₀]; ring
  simpa only [funext hrew] using isMuStronglyConvex_quad_reg (regMinSq_pos hlam) L y₀ W
    (fun idx ↦ lam ((rowMajor3Equiv n m ℓ).symm idx).2)
    (fun a idx ↦ by change (regOpA n m lam *ᵥ a.ofLp) idx = _; rw [regOpA_eq_diagonal,
      Matrix.mulVec_diagonal]) (fun idx ↦ regMinSq_le lam _) c₀

/-- Existential `μ`-strong convexity of `regSubproblemA` when `∀ t, 0 < lam t`. -/
theorem exists_isMuStronglyConvex_regSubproblemA {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ)
    {lam : Fin ℓ → ℝ} (hlam : ∀ t, 0 < lam t) (β γ : ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) : ∃ μ > 0, IsMuStronglyConvex μ (regSubproblemA T lam β γ B C) :=
  ⟨regMinSq lam, regMinSq_pos hlam, isMuStronglyConvex_regSubproblemA T hlam β γ B C⟩

end StrongConvexity

/-! ### Zero-Weight (`λ₁ = 0`) Counterexamples -/

section Counterexamples

/-- On `2 × 2 × 2` real tensors with `T = ones3 2 2 2 ℝ ≠ 0`, nonnegative ordered weights
`lam = ![0, 1]`, and `β = γ = 1 > 0`, `regSubproblemA` fails `IsMuStronglyConvex μ` for every
`μ : ℝ` when `B₀` vanishes on slice `0`. -/
theorem not_exists_isMuStronglyConvex_regSubproblemA_zero_weight :
    let T : Tensor3 2 2 2 ℝ := ones3 2 2 2 ℝ; let lam : Fin 2 → ℝ := ![0, 1]
    let β : ℝ := 1; let γ : ℝ := 1
    let B₀ : Tensor3 2 2 2 ℝ := fun _ _ t ↦ if t = 0 then 0 else 1
    let C₀ : Tensor3 2 2 2 ℝ := ones3 2 2 2 ℝ
    T ≠ 0 ∧ (∀ t, 0 ≤ lam t) ∧ lam 0 < lam 1 ∧ 0 < β ∧ 0 < γ ∧
      ¬ ∃ μ : ℝ, IsMuStronglyConvex μ (regSubproblemA T lam β γ B₀ C₀) := by
  intro T lam β γ B₀ C₀
  refine ⟨fun h0 ↦ by simpa [T] using congrFun (congrFun (congrFun h0 0) 0) 0,
    fun t ↦ by fin_cases t <;> simp [lam], by simp [lam], one_pos, one_pos, ?_⟩
  rintro ⟨μ, hμ, _, hconv⟩
  let idx0 : Fin (2 * 2 * 2) := rowMajor3Equiv 2 2 2 ((0, 0), 0)
  let y : EuclideanSpace ℝ (Fin (2 * 2 * 2)) := EuclideanSpace.single idx0 1
  have hy_norm : ‖y‖ = 1 := by rw [PiLp.norm_single, norm_one]
  have h_const : ∀ s : ℝ,
      regSubproblemA T lam β γ B₀ C₀ (s • y) = regSubproblemA T lam β γ B₀ C₀ 0 := fun s ↦ by
    rw [regSubproblemA_def, regSubproblemA_def, regBmdObj_def, regBmdObj_def]
    have hbmp : bmp (transpose3 (tfold 2 2 2 (s • y).ofLp)) B₀ C₀ =
        bmp (transpose3 (tfold 2 2 2 (0 : EuclideanSpace ℝ (Fin 8)).ofLp)) B₀ C₀ := by
      ext i j k
      have hne : rowMajor3Equiv 2 2 2 ((k, i), (1 : Fin 2)) ≠ idx0 := fun heq ↦ by
        have h2 := congrArg Prod.snd ((rowMajor3Equiv 2 2 2).injective heq); simp at h2
      simp [bmp_apply, Fin.sum_univ_two, B₀, y, Pi.single_eq_of_ne hne]
    have hreg : regOpA 2 2 lam *ᵥ tvec (transpose3Sq (transpose3 (tfold 2 2 2 (s • y).ofLp))) =
        regOpA 2 2 lam *ᵥ tvec (transpose3Sq (transpose3
          (tfold 2 2 2 (0 : EuclideanSpace ℝ (Fin 8)).ofLp))) := by
      rw [transpose3Sq_transpose3, transpose3Sq_transpose3, tvec_tfold, tvec_tfold]
      ext idx; rw [regOpA_eq_diagonal, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
      by_cases hidx : idx = idx0
      · subst hidx; simp [show ((rowMajor3Equiv 2 2 2).symm idx0).2 = 0 by simp [idx0], lam]
      · simp [show (s • y).ofLp idx = 0 by
          change s * y idx = 0; rw [PiLp.single_eq_of_ne 2 hidx, mul_zero]]
    rw [hbmp, hreg]
  have h1 := hconv 0 y; have h2 := hconv 0 (-y)
  rw [sub_zero, show regSubproblemA T lam β γ B₀ C₀ y = regSubproblemA T lam β γ B₀ C₀ 0 from
    by simpa [one_smul] using h_const 1] at h1
  rw [sub_zero, show regSubproblemA T lam β γ B₀ C₀ (-y) = regSubproblemA T lam β γ B₀ C₀ 0 from
    by simpa [neg_one_smul] using h_const (-1)] at h2
  have h2' : regSubproblemA T lam β γ B₀ C₀ 0 -
      inner ℝ (gradient (regSubproblemA T lam β γ B₀ C₀) 0) y + (μ / 2) * ‖y‖ ^ 2 ≤
      regSubproblemA T lam β γ B₀ C₀ 0 := by
    simpa [inner_neg_right, norm_neg, sub_eq_add_neg] using h2
  rw [hy_norm, one_pow, mul_one] at h1 h2'; linarith

/-- On `2 × 2 × 2` real tensors with `T = ones3 2 2 2 ℝ ≠ 0`, nonnegative ordered weights
`lam = ![0, 1]`, and `β = γ = 1 > 0`, there exists a sequential block-minimizing trajectory
`IsRegAlsSeq T lam β γ ω` with constant step norm `‖ω k - ω (k + 1)‖ = 2` that is unbounded, has
non-square-summable steps, and fails to converge. -/
theorem exists_diverging_isRegAlsSeq_zero_weight :
    let T : Tensor3 2 2 2 ℝ := ones3 2 2 2 ℝ; let lam : Fin 2 → ℝ := ![0, 1]
    let β : ℝ := 1; let γ : ℝ := 1
    T ≠ 0 ∧ (∀ t, 0 ≤ lam t) ∧ lam 0 < lam 1 ∧ 0 < β ∧ 0 < γ ∧
      ∃ ω : ℕ → RegParamSpace 2 2 2 2, IsRegAlsSeq T lam β γ ω ∧
        (∀ k, ‖ω k - ω (k + 1)‖ = 2) ∧ ¬ Summable (fun k ↦ ‖ω k - ω (k + 1)‖ ^ 2) ∧
        ¬ Bornology.IsBounded (Set.range ω) ∧
        ¬ ∃ ωStar : RegParamSpace 2 2 2 2, Tendsto ω atTop (𝓝 ωStar) := by
  intro T lam β γ
  refine ⟨fun h0 ↦ by simpa [T] using congrFun (congrFun (congrFun h0 0) 0) 0,
    fun t ↦ by fin_cases t <;> simp [lam], by simp [lam], one_pos, one_pos, ?_⟩
  let A_seq : ℕ → Tensor3 2 2 2 ℝ := fun k _ t _ ↦ if t = 0 then (k : ℝ) else 0
  let ω : ℕ → RegParamSpace 2 2 2 2 := fun k ↦ regPack (A_seq k) 0 0
  have hregA : ∀ k : ℕ, regOpA 2 2 lam *ᵥ tvec (transpose3Sq (A_seq k)) = 0 := fun k ↦ by
    ext idx; rw [regOpA_eq_diagonal, Matrix.mulVec_diagonal]
    nth_rw 2 [((rowMajor3Equiv 2 2 2).apply_symm_apply idx).symm]
    rw [tvec_rowMajor3Equiv, transpose3Sq_apply]
    by_cases ht : ((rowMajor3Equiv 2 2 2).symm idx).2 = 0 <;> simp [ht, lam, A_seq]
  have hisSeq : IsRegAlsSeq T lam β γ ω := by
    rw [isRegAlsSeq_iff]; intro k
    simp only [ω, regUnpackA_regPack, regUnpackB_regPack, regUnpackC_regPack]
    refine ⟨fun B ↦ ?_, fun C ↦ ?_, fun A ↦ ?_⟩ <;>
      simp only [regBmdObj_def, bmp_zero_right, bmp_zero_mid, hregA k, hregA (k + 1),
        regOpB_mulVec, regOpC_mulVec, transpose3_zero, tvec_zero, smul_zero, sub_zero,
        show ‖WithLp.toLp 2 (0 : Fin 8 → ℝ)‖ = 0 from norm_zero]
    · linarith [show 0 ≤ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (β • tvec B)‖ ^ 2 by positivity]
    · linarith [show 0 ≤ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (γ • tvec (transpose3 C))‖ ^ 2 by positivity]
    · linarith [show 0 ≤ (1 / 2 : ℝ) *
        ‖WithLp.toLp 2 (regOpA 2 2 lam *ᵥ tvec (transpose3Sq A))‖ ^ 2 by positivity]
  have hstep : ∀ k : ℕ, ‖ω k - ω (k + 1)‖ = 2 := fun k ↦ by
    have hsq : ‖ω k - ω (k + 1)‖ ^ 2 = 4 := by
      rw [norm_sub_sq_regUnpack]
      simp only [ω, regUnpackA_regPack, regUnpackB_regPack, regUnpackC_regPack, sub_zero,
        frobNormSq3_def, show A_seq k - A_seq (k + 1) = fun _ t _ ↦ if t = 0 then (-1 : ℝ) else 0
          by ext i t j; simp only [A_seq, Pi.sub_apply]; split_ifs <;> push_cast <;> ring]
      simp; norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hnot_sum : ¬ Summable (fun k ↦ ‖ω k - ω (k + 1)‖ ^ 2) := fun hs ↦ by
    have h4 : Tendsto (fun _ : ℕ ↦ (4 : ℝ)) atTop (𝓝 0) :=
      hs.tendsto_atTop_zero.congr fun k ↦ by rw [hstep k]; norm_num
    have heq := tendsto_nhds_unique h4 tendsto_const_nhds; norm_num at heq
  have hnot_bdd : ¬ Bornology.IsBounded (Set.range ω) := fun hbdd ↦ by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd; obtain ⟨k, hk⟩ := exists_nat_gt (C / 2)
    have hsq : ‖ω k‖ ^ 2 = (2 * (k : ℝ)) ^ 2 := by
      dsimp only [ω]; rw [norm_regPack_sq, frobNormSq3_zero, add_zero, add_zero, frobNormSq3_def]
      simp only [A_seq, Real.norm_eq_abs, sq_abs]; simp; ring
    have hle := hC (ω k) (mem_range_self k)
    rw [← Real.sqrt_sq (norm_nonneg (ω k)), hsq, Real.sqrt_sq (by positivity)] at hle; linarith
  exact ⟨ω, hisSeq, hstep, hnot_sum, hnot_bdd,
    fun ⟨_, hlim⟩ ↦ hnot_bdd hlim.cauchySeq.isBounded_range⟩

end Counterexamples

end Papers.arxiv_2306_09201

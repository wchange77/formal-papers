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

public import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2306_09201.BMAlgebra

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Unregularized Alternating Least Squares and Semialgebraic KL Convergence

This module formalizes Section 6 (unregularized low BM-rank tensor approximation and the BMD-ALS
algorithm) and Supplement Section 1 (block Gauss–Seidel monotonicity, stationarity of convergent
BMD-ALS limits, global finite-length convergence via semialgebraic Kurdyka–Łojasiewicz theory under
bounded iterates and positive-definite normal equations, and a border-BM-rank-`1` divergence
counterexample when boundedness is omitted) of Fan Tian, Misha E. Kilmer, Eric Miller, and Abani
Patra, *Tensor BM-Decomposition for Compression and Analysis of Video Data* (`arXiv:2306.09201v1`).
All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_09201.bmdObj`, `Papers.arxiv_2306_09201.bmdUpdateB`,
  `Papers.arxiv_2306_09201.bmdUpdateC`, `Papers.arxiv_2306_09201.bmdUpdateA`,
  `Papers.arxiv_2306_09201.bmdAlsStep`, `Papers.arxiv_2306_09201.bmdAlsIter`: unregularized
  Frobenius BMD objective, global/fiberwise least-squares equivalences, minimum-norm Moore–Penrose
  updates, SPD normal-equation uniqueness, quadratic excess, monotonic cost reduction, and
  unconditional convergence of objective values (`exists_tendsto_bmdObj_bmdAlsIter`).
- `Papers.arxiv_2306_09201.BmdParamSpace`, `Papers.arxiv_2306_09201.packFactors`,
  `Papers.arxiv_2306_09201.unpackFactors`, `Papers.arxiv_2306_09201.bmdParamLinearIsometry`,
  `Papers.arxiv_2306_09201.bmdParamObj`, `Papers.arxiv_2306_09201.bmdParamMvPoly`,
  `Papers.arxiv_2306_09201.isSubdiffKLFun_bmdParamObj`: isometric Euclidean factor packing,
  multivariate polynomial representation, smoothness, and subdifferential KL property.
- `Papers.arxiv_2306_09201.fderiv_bmdParamObj_eq_zero_of_tendsto_bmdAlsIter`,
  `Papers.arxiv_2306_09201.bmdAls_summable_and_tendsto_stationary_of_uniform_coercive`,
  `Papers.arxiv_2306_09201.bmdAls_summable_and_tendsto_stationary_of_cluster_posDef`,
  `Papers.arxiv_2306_09201.not_exists_tendsto_bmdAlsIter_of_forall_posDef`: unconditional block
  optimality and stationarity of any convergent BMD-ALS limit, global finite-length convergence
  under bounded iterates and uniform/cluster-point normal-matrix coercivity, and a `2 × 2 × 2`
  (`ℓ = 1`) border-BM-rank-`1` counterexample where all block normal matrices are SPD at every
  iteration `k` yet the unregularized BMD-ALS factor sequence diverges due to scaling-gauge drift.

## Source correspondence

- `bmp_paper.tex`, lines 335–471 (Section 6, Subsections 6.2–6.3, Algorithm 1): unregularized BMD
  objective, global and decoupled tube-fiber subproblems, minimum-norm ALS sweep, and sparsity.
- `Supplement.tex`, lines 18–67 (Supplement Section 1): block Gauss–Seidel monotonicity, objective
  value convergence, and semialgebraic KL convergence analysis of BMD-ALS.

## Formalization Notes

- `bmp_paper.tex`, line 468 (Section 6.3), and `Supplement.tex`, lines 60–65 (Supplement Section 1
  / Appendix A): citing Proposition 2.1 and Theorem 3.1 of Yang (2022) (`\cite{yang2022global}`),
  the text states that when `Hᵀ H` is positive definite at each iteration, the ALS iterate sequence
  `{v^k}` converges to a limit point, and if `{v^k}` is bounded, its limit is stationary. Positive
  definiteness of `Hᵀ H` at every finite iteration `k` does not by itself prevent `(A^k, B^k, C^k)`
  from diverging to infinity toward a border-BM-rank approximation
  (`not_exists_tendsto_bmdAlsIter_of_forall_posDef`), motivating Section 7's Tikhonov
  regularization. Whenever `{v^k}` converges to `vStar`, `vStar` is unconditionally a block-wise
  minimizer and stationary point (`fderiv_bmdParamObj_eq_zero_of_tendsto_bmdAlsIter`), and under
  bounded iterates plus uniform or cluster-point positive definiteness, global finite-length
  convergence holds (`bmdAls_summable_and_tendsto_stationary_of_uniform_coercive`,
  `bmdAls_summable_and_tendsto_stationary_of_cluster_posDef`); see
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace TauCeti
export PaperLib.Optimization (omegaLimitSet)
end TauCeti

namespace Papers.arxiv_2306_09201

open Filter Set
open scoped Matrix Topology RealInnerProductSpace

/-! ### Unregularized BMD objective and decoupled least-squares subproblems -/

section ObjectiveAndSubproblems

variable {m p n ℓ : ℕ}

/-- Unregularized squared Frobenius objective `‖T - bmp A B C‖_F²` for BM-decomposition. -/
noncomputable def bmdObj (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) : ℝ := frobNormSq3 (T - bmp A B C)
/-- Definitional formula for `bmdObj`. -/
theorem bmdObj_def (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) : bmdObj T A B C = frobNormSq3 (T - bmp A B C) := rfl
/-- The unregularized BMD objective is always nonnegative. -/
theorem bmdObj_nonneg (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) : 0 ≤ bmdObj T A B C := frobNormSq3_nonneg _
/-- `bmdObj T A B C = 0` if and only if `T = bmp A B C`. -/
theorem bmdObj_eq_zero_iff {T : Tensor3 m p n ℝ} {A : Tensor3 m ℓ n ℝ} {B : Tensor3 m p ℓ ℝ}
    {C : Tensor3 ℓ p n ℝ} : bmdObj T A B C = 0 ↔ T = bmp A B C := by
  rw [bmdObj_def, frobNormSq3_eq_zero_iff, sub_eq_zero]
/-- Invariance of `bmdObj` under the first cyclic tensor transpose `transpose3`. -/
@[simp] theorem bmdObj_transpose3 (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ)
    (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    bmdObj (transpose3 T) (transpose3 B) (transpose3 C) (transpose3 A) = bmdObj T A B C := by
  rw [bmdObj_def, bmdObj_def, ← bmp_transpose3, ← transpose3_sub, frobNormSq3_transpose3]
/-- Invariance of `bmdObj` under the second cyclic tensor transpose `transpose3Sq`. -/
@[simp] theorem bmdObj_transpose3Sq (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ)
    (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    bmdObj (transpose3Sq T) (transpose3Sq C) (transpose3Sq A) (transpose3Sq B) =
      bmdObj T A B C := by
  rw [bmdObj_def, bmdObj_def, ← bmp_transpose3Sq, ← transpose3Sq_sub, frobNormSq3_transpose3Sq]
/-- Global least-squares identity `bmdObj T A B C = ‖tvec T - matOp A C *ᵥ tvec B‖₂²` for `B`. -/
theorem bmdObj_eq_matOp_B (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) :
    bmdObj T A B C = ‖WithLp.toLp 2 (tvec T - matOp A C *ᵥ tvec B)‖ ^ 2 :=
  frobNormSq3_sub_bmp_eq_matOp T A B C
/-- Decoupled tube-fiber least-squares identity for updating `B`. -/
theorem bmdObj_eq_sum_matBlock_B (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) :
    bmdObj T A B C = ∑ i : Fin m, ∑ j : Fin p,
      ‖WithLp.toLp 2 (tubeVec T i j - matBlock A C i j *ᵥ tubeVec B i j)‖ ^ 2 :=
  frobNormSq3_sub_bmp_eq_sum_matBlock T A B C
/-- Global least-squares identity for updating `C` via `transpose3`. -/
theorem bmdObj_eq_matOp_C (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) :
    bmdObj T A B C = ‖WithLp.toLp 2 (tvec (transpose3 T) -
      matOp (transpose3 B) (transpose3 A) *ᵥ tvec (transpose3 C))‖ ^ 2 := by
  rw [← bmdObj_transpose3, bmdObj_eq_matOp_B]
/-- Decoupled tube-fiber least-squares identity for updating `C`. -/
theorem bmdObj_eq_sum_matBlock_C (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) :
    bmdObj T A B C = ∑ j : Fin p, ∑ k : Fin n,
      ‖WithLp.toLp 2 (tubeVec (transpose3 T) j k -
        matBlock (transpose3 B) (transpose3 A) j k *ᵥ tubeVec (transpose3 C) j k)‖ ^ 2 := by
  rw [← bmdObj_transpose3, bmdObj_eq_sum_matBlock_B]
/-- Global least-squares identity for updating `A` via `transpose3Sq`. -/
theorem bmdObj_eq_matOp_A (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) :
    bmdObj T A B C = ‖WithLp.toLp 2 (tvec (transpose3Sq T) -
      matOp (transpose3Sq C) (transpose3Sq B) *ᵥ tvec (transpose3Sq A))‖ ^ 2 := by
  rw [← bmdObj_transpose3Sq, bmdObj_eq_matOp_B]
/-- Decoupled tube-fiber least-squares identity for updating `A`. -/
theorem bmdObj_eq_sum_matBlock_A (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) :
    bmdObj T A B C = ∑ k : Fin n, ∑ i : Fin m,
      ‖WithLp.toLp 2 (tubeVec (transpose3Sq T) k i -
        matBlock (transpose3Sq C) (transpose3Sq B) k i *ᵥ tubeVec (transpose3Sq A) k i)‖ ^ 2 := by
  rw [← bmdObj_transpose3Sq, bmdObj_eq_sum_matBlock_B]

private theorem norm_toLp_sub_mulVec {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (y : Fin r → ℝ)
    (x : Fin c → ℝ) :
    ‖WithLp.toLp 2 (y - M *ᵥ x)‖ = ‖M.toEuclideanLin (WithLp.toLp 2 x) - WithLp.toLp 2 y‖ := by
  change ‖WithLp.toLp 2 y - M.toEuclideanLin (WithLp.toLp 2 x)‖ = _; exact norm_sub_rev _ _

/-- Global least-squares characterization for updating `B`: `B` minimizes `B' ↦ bmdObj T A B' C` if
and only if `tvec B` is a Euclidean least-squares solution for `(matOp A C, tvec T)`. -/
theorem forall_bmdObj_le_iff_isLeastSquaresSol_matOp_B (T : Tensor3 m p n ℝ)
    (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    (∀ B' : Tensor3 m p ℓ ℝ, bmdObj T A B C ≤ bmdObj T A B' C) ↔
      (matOp A C).IsLeastSquaresSol (WithLp.toLp 2 (tvec T)) (WithLp.toLp 2 (tvec B)) := by
  rw [Matrix.isLeastSquaresSol_iff]
  refine ⟨fun h y ↦ ?_, fun h B' ↦ ?_⟩
  · have hy := h (tfold m p ℓ y.ofLp)
    rw [bmdObj_eq_matOp_B, bmdObj_eq_matOp_B, tvec_tfold, norm_toLp_sub_mulVec,
      norm_toLp_sub_mulVec] at hy
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hy
  · rw [bmdObj_eq_matOp_B, bmdObj_eq_matOp_B, norm_toLp_sub_mulVec, norm_toLp_sub_mulVec]
    exact pow_le_pow_left₀ (norm_nonneg _) (h (WithLp.toLp 2 (tvec B'))) 2

/-- Decoupled fiberwise least-squares characterization for updating `B`: `B` minimizes
`B' ↦ bmdObj T A B' C` if and only if every tube fiber `tubeVec B i j` solves the `(i, j)`-th
least-squares subproblem for `(matBlock A C i j, tubeVec T i j)`. -/
theorem forall_bmdObj_le_iff_forall_isLeastSquaresSol_matBlock_B (T : Tensor3 m p n ℝ)
    (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    (∀ B' : Tensor3 m p ℓ ℝ, bmdObj T A B C ≤ bmdObj T A B' C) ↔
      ∀ (i : Fin m) (j : Fin p),
        (matBlock A C i j).IsLeastSquaresSol
          (WithLp.toLp 2 (tubeVec T i j)) (WithLp.toLp 2 (tubeVec B i j)) := by
  refine ⟨fun h i₀ j₀ ↦ Matrix.isLeastSquaresSol_iff.mpr fun y ↦ ?_, fun h B' ↦ ?_⟩
  · let B' : Tensor3 m p ℓ ℝ := fun i j t ↦ if i = i₀ ∧ j = j₀ then y.ofLp t else B i j t
    have hsum_sub : (∑ i : Fin m, ∑ j : Fin p,
        (‖WithLp.toLp 2 (tubeVec T i j - matBlock A C i j *ᵥ tubeVec B i j)‖ ^ 2 -
          ‖WithLp.toLp 2 (tubeVec T i j - matBlock A C i j *ᵥ tubeVec B' i j)‖ ^ 2)) ≤ 0 := by
      have hle := h B'; rw [bmdObj_eq_sum_matBlock_B, bmdObj_eq_sum_matBlock_B] at hle
      simpa only [Finset.sum_sub_distrib, sub_nonpos] using hle
    rw [← Fintype.sum_prod_type', Finset.sum_eq_single (i₀, j₀) (fun ⟨i, j⟩ _ hij ↦ by
        have ho : tubeVec B' i j = tubeVec B i j := by
          ext t; dsimp [B']; split_ifs with hc
          · exact False.elim (hij (Prod.ext hc.1 hc.2))
          · rfl
        simp [ho]) (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))] at hsum_sub
    have hs : tubeVec B' i₀ j₀ = y.ofLp := by ext t; simp [B']
    dsimp only at hsum_sub
    rw [hs, sub_nonpos, norm_toLp_sub_mulVec, norm_toLp_sub_mulVec] at hsum_sub
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsum_sub
  · rw [bmdObj_eq_sum_matBlock_B, bmdObj_eq_sum_matBlock_B]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_toLp_sub_mulVec, norm_toLp_sub_mulVec]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((Matrix.isLeastSquaresSol_iff.mp (h i j)) (WithLp.toLp 2 (tubeVec B' i j))) 2

private theorem forall_bmdObj_le_C_iff (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ)
    (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    (∀ C', bmdObj T A B C ≤ bmdObj T A B C') ↔
      ∀ C'', bmdObj (transpose3 T) (transpose3 B) (transpose3 C) (transpose3 A) ≤
        bmdObj (transpose3 T) (transpose3 B) C'' (transpose3 A) :=
  ⟨fun h C'' ↦ by
    rw [bmdObj_transpose3, ← transpose3_transpose3Sq C'', bmdObj_transpose3]
    exact h (transpose3Sq C''),
   fun h _ ↦ by rw [← bmdObj_transpose3 T A B C, ← bmdObj_transpose3 T A B]; exact h _⟩
private theorem forall_bmdObj_le_A_iff (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ)
    (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    (∀ A', bmdObj T A B C ≤ bmdObj T A' B C) ↔
      ∀ A'', bmdObj (transpose3Sq T) (transpose3Sq C) (transpose3Sq A) (transpose3Sq B) ≤
        bmdObj (transpose3Sq T) (transpose3Sq C) A'' (transpose3Sq B) :=
  ⟨fun h A'' ↦ by
    rw [bmdObj_transpose3Sq, ← transpose3Sq_transpose3 A'', bmdObj_transpose3Sq]
    exact h (transpose3 A''),
   fun h _ ↦ by rw [← bmdObj_transpose3Sq T A B C, ← bmdObj_transpose3Sq T _ B C]; exact h _⟩

/-- Global least-squares characterization for updating `C` via `transpose3`. -/
theorem forall_bmdObj_le_iff_isLeastSquaresSol_matOp_C (T : Tensor3 m p n ℝ)
    (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    (∀ C' : Tensor3 ℓ p n ℝ, bmdObj T A B C ≤ bmdObj T A B C') ↔
      (matOp (transpose3 B) (transpose3 A)).IsLeastSquaresSol
        (WithLp.toLp 2 (tvec (transpose3 T))) (WithLp.toLp 2 (tvec (transpose3 C))) :=
  (forall_bmdObj_le_C_iff T A B C).trans (forall_bmdObj_le_iff_isLeastSquaresSol_matOp_B _ _ _ _)
/-- Decoupled fiberwise least-squares characterization for updating `C`: `C` minimizes
`C' ↦ bmdObj T A B C'` if and only if every tube fiber of `transpose3 C` solves the `(j, k)`-th
least-squares subproblem for `matBlock (transpose3 B) (transpose3 A) j k`. -/
theorem forall_bmdObj_le_iff_forall_isLeastSquaresSol_matBlock_C (T : Tensor3 m p n ℝ)
    (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    (∀ C' : Tensor3 ℓ p n ℝ, bmdObj T A B C ≤ bmdObj T A B C') ↔
      ∀ (j : Fin p) (k : Fin n),
        (matBlock (transpose3 B) (transpose3 A) j k).IsLeastSquaresSol
          (WithLp.toLp 2 (tubeVec (transpose3 T) j k))
          (WithLp.toLp 2 (tubeVec (transpose3 C) j k)) :=
  (forall_bmdObj_le_C_iff T A B C).trans
    (forall_bmdObj_le_iff_forall_isLeastSquaresSol_matBlock_B _ _ _ _)
/-- Global least-squares characterization for updating `A` via `transpose3Sq`. -/
theorem forall_bmdObj_le_iff_isLeastSquaresSol_matOp_A (T : Tensor3 m p n ℝ)
    (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    (∀ A' : Tensor3 m ℓ n ℝ, bmdObj T A B C ≤ bmdObj T A' B C) ↔
      (matOp (transpose3Sq C) (transpose3Sq B)).IsLeastSquaresSol
        (WithLp.toLp 2 (tvec (transpose3Sq T))) (WithLp.toLp 2 (tvec (transpose3Sq A))) :=
  (forall_bmdObj_le_A_iff T A B C).trans (forall_bmdObj_le_iff_isLeastSquaresSol_matOp_B _ _ _ _)
/-- Decoupled fiberwise least-squares characterization for updating `A`: `A` minimizes
`A' ↦ bmdObj T A' B C` if and only if every tube fiber of `transpose3Sq A` solves the `(k, i)`-th
least-squares subproblem for `matBlock (transpose3Sq C) (transpose3Sq B) k i`. -/
theorem forall_bmdObj_le_iff_forall_isLeastSquaresSol_matBlock_A (T : Tensor3 m p n ℝ)
    (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    (∀ A' : Tensor3 m ℓ n ℝ, bmdObj T A B C ≤ bmdObj T A' B C) ↔
      ∀ (k : Fin n) (i : Fin m),
        (matBlock (transpose3Sq C) (transpose3Sq B) k i).IsLeastSquaresSol
          (WithLp.toLp 2 (tubeVec (transpose3Sq T) k i))
          (WithLp.toLp 2 (tubeVec (transpose3Sq A) k i)) :=
  (forall_bmdObj_le_A_iff T A B C).trans
    (forall_bmdObj_le_iff_forall_isLeastSquaresSol_matBlock_B _ _ _ _)

/-! ### Minimum-norm Moore–Penrose updates, Algorithm 1 sweep, and SPD normal equations -/

/-- Minimum-norm fiberwise least-squares update (`lsqminnorm`) for the middle factor `B`, applying
the Moore–Penrose pseudoinverse `(matBlock A C i j).pinv` independently to each `(i, j)` tube
fiber of `T`. -/
noncomputable def bmdUpdateB (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ)
    (C : Tensor3 ℓ p n ℝ) : Tensor3 m p ℓ ℝ :=
  fun i j t ↦ ((matBlock A C i j).pinv *ᵥ tubeVec T i j) t
/-- Definitional formula for `bmdUpdateB`. -/
theorem bmdUpdateB_def (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ) (C : Tensor3 ℓ p n ℝ) :
    bmdUpdateB T A C = fun i j t ↦ ((matBlock A C i j).pinv *ᵥ tubeVec T i j) t := rfl
@[simp, grind =] theorem bmdUpdateB_apply (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ)
    (C : Tensor3 ℓ p n ℝ) (i : Fin m) (j : Fin p) (t : Fin ℓ) :
    bmdUpdateB T A C i j t = ((matBlock A C i j).pinv *ᵥ tubeVec T i j) t := rfl
/-- The `(i, j)`-th tube vector of `bmdUpdateB T A C` equals
`(matBlock A C i j).pinv *ᵥ tubeVec T i j`. -/
@[simp] theorem tubeVec_bmdUpdateB (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ)
    (C : Tensor3 ℓ p n ℝ) (i : Fin m) (j : Fin p) :
    tubeVec (bmdUpdateB T A C) i j = (matBlock A C i j).pinv *ᵥ tubeVec T i j := rfl

/-- Minimum-norm least-squares update for `C`, defined via `transpose3` and `bmdUpdateB`. -/
noncomputable def bmdUpdateC (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ)
    (B : Tensor3 m p ℓ ℝ) : Tensor3 ℓ p n ℝ :=
  transpose3Sq (bmdUpdateB (transpose3 T) (transpose3 B) (transpose3 A))
/-- Definitional formula for `bmdUpdateC`. -/
theorem bmdUpdateC_def (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) :
    bmdUpdateC T A B = transpose3Sq (bmdUpdateB (transpose3 T) (transpose3 B) (transpose3 A)) := rfl
@[simp] theorem transpose3_bmdUpdateC (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ)
    (B : Tensor3 m p ℓ ℝ) :
    transpose3 (bmdUpdateC T A B) = bmdUpdateB (transpose3 T) (transpose3 B) (transpose3 A) := by
  rw [bmdUpdateC_def, transpose3_transpose3Sq]

/-- Minimum-norm least-squares update for `A`, defined via `transpose3Sq` and `bmdUpdateB`. -/
noncomputable def bmdUpdateA (T : Tensor3 m p n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) : Tensor3 m ℓ n ℝ :=
  transpose3 (bmdUpdateB (transpose3Sq T) (transpose3Sq C) (transpose3Sq B))
/-- Definitional formula for `bmdUpdateA`. -/
theorem bmdUpdateA_def (T : Tensor3 m p n ℝ) (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    bmdUpdateA T B C =
      transpose3 (bmdUpdateB (transpose3Sq T) (transpose3Sq C) (transpose3Sq B)) := rfl
@[simp] theorem transpose3Sq_bmdUpdateA (T : Tensor3 m p n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) :
    transpose3Sq (bmdUpdateA T B C) =
      bmdUpdateB (transpose3Sq T) (transpose3Sq C) (transpose3Sq B) := by
  rw [bmdUpdateA_def, transpose3Sq_transpose3]

/-- Every tube fiber of `bmdUpdateB T A C` is a least-squares minimizer of its `n × ℓ` block
subproblem. -/
theorem isLeastSquaresSol_matBlock_bmdUpdateB (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ)
    (C : Tensor3 ℓ p n ℝ) (i : Fin m) (j : Fin p) :
    (matBlock A C i j).IsLeastSquaresSol
      (WithLp.toLp 2 (tubeVec T i j)) (WithLp.toLp 2 (tubeVec (bmdUpdateB T A C) i j)) := by
  have heq : WithLp.toLp 2 (tubeVec (bmdUpdateB T A C) i j) =
      (matBlock A C i j).pinv.toEuclideanLin (WithLp.toLp 2 (tubeVec T i j)) := rfl
  rw [heq]; exact Matrix.isLeastSquaresSol_pinv (matBlock A C i j) (WithLp.toLp 2 (tubeVec T i j))
/-- `bmdUpdateB T A C` globally minimizes `B' ↦ bmdObj T A B' C`. -/
theorem bmdObj_bmdUpdateB_le (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ)
    (B' : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    bmdObj T A (bmdUpdateB T A C) C ≤ bmdObj T A B' C :=
  (forall_bmdObj_le_iff_forall_isLeastSquaresSol_matBlock_B T A (bmdUpdateB T A C) C).mpr
    (isLeastSquaresSol_matBlock_bmdUpdateB T A C) B'
/-- `bmdUpdateB T A C` has minimal Frobenius norm among all global minimizers of
`B' ↦ bmdObj T A B' C`. -/
theorem frobNormSq3_bmdUpdateB_le_of_forall_bmdObj_le (T : Tensor3 m p n ℝ)
    (A : Tensor3 m ℓ n ℝ) {B : Tensor3 m p ℓ ℝ} (C : Tensor3 ℓ p n ℝ)
    (hB : ∀ B' : Tensor3 m p ℓ ℝ, bmdObj T A B C ≤ bmdObj T A B' C) :
    frobNormSq3 (bmdUpdateB T A C) ≤ frobNormSq3 B := by
  have hfib := (forall_bmdObj_le_iff_forall_isLeastSquaresSol_matBlock_B T A B C).mp hB
  rw [frobNormSq3_eq_sum_tubeVec, frobNormSq3_eq_sum_tubeVec]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have heq : WithLp.toLp 2 (tubeVec (bmdUpdateB T A C) i j) =
      (matBlock A C i j).pinv.toEuclideanLin (WithLp.toLp 2 (tubeVec T i j)) := rfl
  rw [heq]; exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_pinv_toEuclideanLin_le (hfib i j)) 2

/-- Global Moore–Penrose identity: `(matOp A C).pinv *ᵥ tvec T = tvec (bmdUpdateB T A C)`. -/
theorem matOp_pinv_mulVec_tvec (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ) (C : Tensor3 ℓ p n ℝ) :
    (matOp A C).pinv *ᵥ tvec T = tvec (bmdUpdateB T A C) := by
  let x₀ : EuclideanSpace ℝ (Fin (m * p * ℓ)) := WithLp.toLp 2 (tvec (bmdUpdateB T A C))
  let b₀ : EuclideanSpace ℝ (Fin (m * p * n)) := WithLp.toLp 2 (tvec T)
  have hx₀_ls : (matOp A C).IsLeastSquaresSol b₀ x₀ :=
    (forall_bmdObj_le_iff_isLeastSquaresSol_matOp_B T A (bmdUpdateB T A C) C).mp
      (fun B' ↦ bmdObj_bmdUpdateB_le T A B' C)
  have hx₀_min : ∀ y : EuclideanSpace ℝ (Fin (m * p * ℓ)),
      (matOp A C).IsLeastSquaresSol b₀ y → ‖x₀‖ ≤ ‖y‖ := fun y hy ↦ by
    let By := tfold m p ℓ y.ofLp
    have hy_eq : WithLp.toLp 2 (tvec By) = y := WithLp.ofLp_injective 2 (tvec_tfold y.ofLp)
    have hsq := frobNormSq3_bmdUpdateB_le_of_forall_bmdObj_le T A C
      ((forall_bmdObj_le_iff_isLeastSquaresSol_matOp_B T A By C).mpr (hy_eq.symm ▸ hy))
    rw [← norm_tvecEuclidean_sq, ← norm_tvecEuclidean_sq, tvecEuclidean_def,
      tvecEuclidean_def, hy_eq] at hsq
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  exact congrArg (WithLp.ofLp (p := 2))
    ((Matrix.existsUnique_isLeastSquaresSol_norm_eq (matOp A C) b₀).unique
      ⟨hx₀_ls, hx₀_min⟩ ⟨Matrix.isLeastSquaresSol_pinv (matOp A C) b₀,
        fun _ hy ↦ Matrix.norm_pinv_toEuclideanLin_le hy⟩).symm
/-- `bmdUpdateC T A B` globally minimizes `C' ↦ bmdObj T A B C'`. -/
theorem bmdObj_bmdUpdateC_le (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C' : Tensor3 ℓ p n ℝ) : bmdObj T A B (bmdUpdateC T A B) ≤ bmdObj T A B C' := by
  rw [← bmdObj_transpose3 T A B (bmdUpdateC T A B), ← bmdObj_transpose3 T A B C',
    transpose3_bmdUpdateC]
  exact bmdObj_bmdUpdateB_le (transpose3 T) (transpose3 B) (transpose3 C') (transpose3 A)
/-- `bmdUpdateA T B C` globally minimizes `A' ↦ bmdObj T A' B C`. -/
theorem bmdObj_bmdUpdateA_le (T : Tensor3 m p n ℝ) (A' : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) : bmdObj T (bmdUpdateA T B C) B C ≤ bmdObj T A' B C := by
  rw [← bmdObj_transpose3Sq T (bmdUpdateA T B C) B C, ← bmdObj_transpose3Sq T A' B C,
    transpose3Sq_bmdUpdateA]
  exact bmdObj_bmdUpdateB_le (transpose3Sq T) (transpose3Sq C) (transpose3Sq A') (transpose3Sq B)

/-- One cyclic sweep `(A, B, C) ↦ (A⁺, B⁺, C⁺)` of the unregularized BMD-ALS algorithm: update `B`
from `(A, C)`, then `C` from `(A, B⁺)`, then `A` from `(B⁺, C⁺)`. -/
noncomputable def bmdAlsStep (T : Tensor3 m p n ℝ)
    (state : Tensor3 m ℓ n ℝ × Tensor3 m p ℓ ℝ × Tensor3 ℓ p n ℝ) :
    Tensor3 m ℓ n ℝ × Tensor3 m p ℓ ℝ × Tensor3 ℓ p n ℝ :=
  let B' := bmdUpdateB T state.1 state.2.2; let C' := bmdUpdateC T state.1 B'
  (bmdUpdateA T B' C', B', C')
/-- Definitional formula for `bmdAlsStep`. -/
theorem bmdAlsStep_def (T : Tensor3 m p n ℝ)
    (state : Tensor3 m ℓ n ℝ × Tensor3 m p ℓ ℝ × Tensor3 ℓ p n ℝ) :
    bmdAlsStep T state = (let B' := bmdUpdateB T state.1 state.2.2
      let C' := bmdUpdateC T state.1 B'; (bmdUpdateA T B' C', B', C')) := rfl
/-- Sequence of factor triples `(A^k, B^k, C^k)` generated by unregularized BMD-ALS starting from
`(A₀, B₀, C₀)`. -/
noncomputable def bmdAlsIter (T : Tensor3 m p n ℝ) (A₀ : Tensor3 m ℓ n ℝ) (B₀ : Tensor3 m p ℓ ℝ)
    (C₀ : Tensor3 ℓ p n ℝ) : ℕ → Tensor3 m ℓ n ℝ × Tensor3 m p ℓ ℝ × Tensor3 ℓ p n ℝ
  | 0 => (A₀, B₀, C₀)
  | k + 1 => bmdAlsStep T (bmdAlsIter T A₀ B₀ C₀ k)
@[simp] theorem bmdAlsIter_zero (T : Tensor3 m p n ℝ) (A₀ : Tensor3 m ℓ n ℝ)
    (B₀ : Tensor3 m p ℓ ℝ) (C₀ : Tensor3 ℓ p n ℝ) : bmdAlsIter T A₀ B₀ C₀ 0 = (A₀, B₀, C₀) := rfl
@[simp] theorem bmdAlsIter_succ (T : Tensor3 m p n ℝ) (A₀ : Tensor3 m ℓ n ℝ)
    (B₀ : Tensor3 m p ℓ ℝ) (C₀ : Tensor3 ℓ p n ℝ) (k : ℕ) :
    bmdAlsIter T A₀ B₀ C₀ (k + 1) = bmdAlsStep T (bmdAlsIter T A₀ B₀ C₀ k) := rfl

/-- Exact quadratic excess identity for the `B`-subproblem around `bmdUpdateB T A C`:
`bmdObj T A B' C - bmdObj T A (bmdUpdateB T A C) C =
  ‖matOp A C *ᵥ tvec (B' - bmdUpdateB T A C)‖₂²`. -/
theorem bmdObj_sub_bmdUpdateB_eq (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ)
    (B' : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    bmdObj T A B' C - bmdObj T A (bmdUpdateB T A C) C =
      ‖WithLp.toLp 2 (matOp A C *ᵥ tvec (B' - bmdUpdateB T A C))‖ ^ 2 := by
  let H := matOp A C; let b := WithLp.toLp 2 (tvec T)
  let x := WithLp.toLp 2 (tvec B'); let x₀ := H.pinv.toEuclideanLin b
  have hx₀ : WithLp.toLp 2 (tvec (bmdUpdateB T A C)) = x₀ :=
    WithLp.ofLp_injective 2 (matOp_pinv_mulVec_tvec T A C).symm
  rw [bmdObj_eq_matOp_B, bmdObj_eq_matOp_B, norm_toLp_sub_mulVec, norm_toLp_sub_mulVec, hx₀,
    Matrix.norm_toEuclideanLin_sub_sq_eq_pinv H b x,
    Matrix.norm_toEuclideanLin_sub_sq_eq_pinv H b x₀]
  have hzero : ‖H.toEuclideanLin (x₀ - H.pinv.toEuclideanLin b)‖ ^ 2 = 0 := by dsimp [x₀]; simp
  have hdiff : H.toEuclideanLin (x - H.pinv.toEuclideanLin b) =
      WithLp.toLp 2 (H *ᵥ tvec (B' - bmdUpdateB T A C)) := by
    apply WithLp.ofLp_injective 2
    change H *ᵥ (x - x₀).ofLp = H *ᵥ tvec (B' - bmdUpdateB T A C); rw [← hx₀]
    change H *ᵥ (tvec B' - tvec (bmdUpdateB T A C)) = _; rw [← tvec_sub]
  rw [hzero, zero_add, add_sub_cancel_right, hdiff]
/-- Quadratic strong-convexity excess lower bound for the `B`-subproblem: whenever
`∀ v, μ * ‖v‖₂² ≤ ‖matOp A C *ᵥ v‖₂²` (`Hᵀ H ≽ μ I`), every `B'` satisfies
`μ * frobNormSq3 (B' - bmdUpdateB T A C) ≤ bmdObj T A B' C - bmdObj T A (bmdUpdateB T A C) C`. -/
theorem mul_frobNormSq3_le_bmdObj_sub_bmdUpdateB {μ : ℝ} (T : Tensor3 m p n ℝ)
    (A : Tensor3 m ℓ n ℝ) (B' : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ)
    (hcoerc : ∀ v : Fin (m * p * ℓ) → ℝ,
      μ * ‖WithLp.toLp 2 v‖ ^ 2 ≤ ‖WithLp.toLp 2 (matOp A C *ᵥ v)‖ ^ 2) :
    μ * frobNormSq3 (B' - bmdUpdateB T A C) ≤
      bmdObj T A B' C - bmdObj T A (bmdUpdateB T A C) C := by
  rw [bmdObj_sub_bmdUpdateB_eq, ← norm_tvecEuclidean_sq, tvecEuclidean_def]
  exact hcoerc (tvec (B' - bmdUpdateB T A C))
/-- Quadratic strong-convexity excess lower bound for the `C`-subproblem. -/
theorem mul_frobNormSq3_le_bmdObj_sub_bmdUpdateC {μ : ℝ} (T : Tensor3 m p n ℝ)
    (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) (C' : Tensor3 ℓ p n ℝ)
    (hcoerc : ∀ v : Fin (p * n * ℓ) → ℝ,
      μ * ‖WithLp.toLp 2 v‖ ^ 2 ≤
        ‖WithLp.toLp 2 (matOp (transpose3 B) (transpose3 A) *ᵥ v)‖ ^ 2) :
    μ * frobNormSq3 (C' - bmdUpdateC T A B) ≤
      bmdObj T A B C' - bmdObj T A B (bmdUpdateC T A B) := by
  rw [← frobNormSq3_transpose3 (C' - bmdUpdateC T A B), transpose3_sub, transpose3_bmdUpdateC,
    ← bmdObj_transpose3 T A B C', ← bmdObj_transpose3 T A B (bmdUpdateC T A B),
    transpose3_bmdUpdateC]
  exact mul_frobNormSq3_le_bmdObj_sub_bmdUpdateB (transpose3 T) (transpose3 B) (transpose3 C')
    (transpose3 A) hcoerc
/-- Quadratic strong-convexity excess lower bound for the `A`-subproblem. -/
theorem mul_frobNormSq3_le_bmdObj_sub_bmdUpdateA {μ : ℝ} (T : Tensor3 m p n ℝ)
    (A' : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ)
    (hcoerc : ∀ v : Fin (n * m * ℓ) → ℝ,
      μ * ‖WithLp.toLp 2 v‖ ^ 2 ≤
        ‖WithLp.toLp 2 (matOp (transpose3Sq C) (transpose3Sq B) *ᵥ v)‖ ^ 2) :
    μ * frobNormSq3 (A' - bmdUpdateA T B C) ≤
      bmdObj T A' B C - bmdObj T (bmdUpdateA T B C) B C := by
  rw [← frobNormSq3_transpose3Sq (A' - bmdUpdateA T B C), transpose3Sq_sub,
    transpose3Sq_bmdUpdateA, ← bmdObj_transpose3Sq T A' B C,
    ← bmdObj_transpose3Sq T (bmdUpdateA T B C) B C, transpose3Sq_bmdUpdateA]
  exact mul_frobNormSq3_le_bmdObj_sub_bmdUpdateB (transpose3Sq T) (transpose3Sq C)
    (transpose3Sq A') (transpose3Sq B) hcoerc

/-- When `(matOp A C)ᵀ * matOp A C` is positive definite, `bmdUpdateB T A C` is the unique global
minimizer of `B' ↦ bmdObj T A B' C` and `tvec (bmdUpdateB T A C) = ((Hᵀ H)⁻¹ Hᵀ) *ᵥ tvec T`. -/
theorem forall_bmdObj_le_iff_eq_bmdUpdateB_of_posDef (T : Tensor3 m p n ℝ)
    (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ)
    (hpd : ((matOp A C)ᵀ * matOp A C).PosDef) :
    ((∀ B' : Tensor3 m p ℓ ℝ, bmdObj T A B C ≤ bmdObj T A B' C) ↔ B = bmdUpdateB T A C) ∧
      tvec (bmdUpdateB T A C) = (((matOp A C)ᵀ * matOp A C)⁻¹ * (matOp A C)ᵀ) *ᵥ tvec T := by
  let H := matOp A C
  have hinj : Function.Injective H.mulVec := fun u v huv ↦ by
    by_contra hne; have hpos := hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, sub_eq_zero.mpr huv, Matrix.mulVec_zero,
      dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
  have hpinv : H.pinv = (Hᵀ * H)⁻¹ * Hᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_mulVec_injective hinj
  have htvec : tvec (bmdUpdateB T A C) = ((Hᵀ * H)⁻¹ * Hᵀ) *ᵥ tvec T := by
    rw [← matOp_pinv_mulVec_tvec, hpinv]
  refine ⟨⟨fun hB ↦ ?_, fun hEq ↦ hEq ▸ fun B' ↦ bmdObj_bmdUpdateB_le T A B' C⟩, htvec⟩
  have hnorm_eq := (Matrix.isLeastSquaresSol_iff_normal_mulVec.mp
    ((forall_bmdObj_le_iff_isLeastSquaresSol_matOp_B T A B C).mp hB))
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at hnorm_eq
  have hdet : IsUnit (Hᵀ * H).det := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  have hvec : tvec B = tvec (bmdUpdateB T A C) := calc
    tvec B = 1 *ᵥ tvec B := (Matrix.one_mulVec _).symm
    _ = ((Hᵀ * H)⁻¹ * (Hᵀ * H)) *ᵥ tvec B := by rw [Matrix.nonsing_inv_mul _ hdet]
    _ = (Hᵀ * H)⁻¹ *ᵥ ((Hᵀ * H) *ᵥ tvec B) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = (Hᵀ * H)⁻¹ *ᵥ (Hᵀ *ᵥ tvec T) := by rw [hnorm_eq]
    _ = ((Hᵀ * H)⁻¹ * Hᵀ) *ᵥ tvec T := Matrix.mulVec_mulVec _ _ _
    _ = tvec (bmdUpdateB T A C) := htvec.symm
  exact (tfold_tvec B).symm.trans ((congrArg (tfold m p ℓ) hvec).trans (tfold_tvec _))

/-- Unconditional block Gauss–Seidel monotonic cost reduction chain across a single BMD-ALS sweep:
`f(A^{k+1}, B^{k+1}, C^{k+1}) ≤ f(A^k, B^{k+1}, C^{k+1}) ≤ f(A^k, B^{k+1}, C^k) ≤ f(A^k, B^k, C^k)`.
-/
theorem bmdAlsStep_monotonic_chain (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ)
    (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    let next := bmdAlsStep T (A, B, C)
    bmdObj T next.1 next.2.1 next.2.2 ≤ bmdObj T A next.2.1 next.2.2 ∧
      bmdObj T A next.2.1 next.2.2 ≤ bmdObj T A next.2.1 C ∧
      bmdObj T A next.2.1 C ≤ bmdObj T A B C :=
  ⟨bmdObj_bmdUpdateA_le T A _ _, bmdObj_bmdUpdateC_le T A _ C, bmdObj_bmdUpdateB_le T A B C⟩
/-- The objective sequence `k ↦ bmdObj T A^k B^k C^k` generated by BMD-ALS is antitone. -/
theorem antitone_bmdObj_bmdAlsIter (T : Tensor3 m p n ℝ) (A₀ : Tensor3 m ℓ n ℝ)
    (B₀ : Tensor3 m p ℓ ℝ) (C₀ : Tensor3 ℓ p n ℝ) :
    Antitone (fun k ↦ let s := bmdAlsIter T A₀ B₀ C₀ k; bmdObj T s.1 s.2.1 s.2.2) :=
  antitone_nat_of_succ_le fun k ↦
    let ⟨h1, h2, h3⟩ := bmdAlsStep_monotonic_chain T
      (bmdAlsIter T A₀ B₀ C₀ k).1 (bmdAlsIter T A₀ B₀ C₀ k).2.1 (bmdAlsIter T A₀ B₀ C₀ k).2.2
    h1.trans (h2.trans h3)
/-- Unconditional convergence of the BMD-ALS objective values `bmdObj T A^k B^k C^k` to a
nonnegative limit `fStar ≥ 0`. -/
theorem exists_tendsto_bmdObj_bmdAlsIter (T : Tensor3 m p n ℝ) (A₀ : Tensor3 m ℓ n ℝ)
    (B₀ : Tensor3 m p ℓ ℝ) (C₀ : Tensor3 ℓ p n ℝ) :
    ∃ fStar : ℝ, 0 ≤ fStar ∧
      Tendsto (fun k ↦ let s := bmdAlsIter T A₀ B₀ C₀ k; bmdObj T s.1 s.2.1 s.2.2)
        atTop (𝓝 fStar) :=
  ⟨_, le_ciInf fun _ ↦ bmdObj_nonneg _ _ _ _,
    tendsto_atTop_ciInf (antitone_bmdObj_bmdAlsIter T A₀ B₀ C₀)
      ⟨0, by rintro _ ⟨_, rfl⟩; exact bmdObj_nonneg _ _ _ _⟩⟩

end ObjectiveAndSubproblems

/-! ### Isometric factor packing, semialgebraic KL property, and ALS global convergence -/

section ParamSpaceAndKL

variable {m p n ℓ : ℕ}

/-- Euclidean parameter space `ℝ^{mℓn + mpℓ + ℓpn}` storing stacked vectorized factor triples
`[a; b; c]`. -/
abbrev BmdParamSpace (m p n ℓ : ℕ) :=
  EuclideanSpace ℝ (Fin (m * ℓ * n + m * p * ℓ + ℓ * p * n))

/-- Index equivalence splitting `Fin (m * ℓ * n + m * p * ℓ + ℓ * p * n)` into the three factor
blocks. -/
def bmdParamIdxEquiv (m p n ℓ : ℕ) :
    (Fin (m * ℓ * n) ⊕ Fin (m * p * ℓ)) ⊕ Fin (ℓ * p * n) ≃
      Fin (m * ℓ * n + m * p * ℓ + ℓ * p * n) :=
  (finSumFinEquiv.sumCongr (Equiv.refl (Fin (ℓ * p * n)))).trans finSumFinEquiv
/-- Linear parameter index corresponding to `A_{i, t, k}` inside `BmdParamSpace m p n ℓ`. -/
def bmdIdxA (m p n ℓ : ℕ) (i : Fin m) (t : Fin ℓ) (k : Fin n) :
    Fin (m * ℓ * n + m * p * ℓ + ℓ * p * n) :=
  bmdParamIdxEquiv m p n ℓ (Sum.inl (Sum.inl (rowMajor3Equiv m ℓ n ((i, t), k))))
/-- Definitional formula for `bmdIdxA`. -/
theorem bmdIdxA_def (m p n ℓ : ℕ) (i : Fin m) (t : Fin ℓ) (k : Fin n) :
    bmdIdxA m p n ℓ i t k =
      bmdParamIdxEquiv m p n ℓ (Sum.inl (Sum.inl (rowMajor3Equiv m ℓ n ((i, t), k)))) := rfl
/-- Linear parameter index corresponding to `B_{i, j, t}` inside `BmdParamSpace m p n ℓ`. -/
def bmdIdxB (m p n ℓ : ℕ) (i : Fin m) (j : Fin p) (t : Fin ℓ) :
    Fin (m * ℓ * n + m * p * ℓ + ℓ * p * n) :=
  bmdParamIdxEquiv m p n ℓ (Sum.inl (Sum.inr (rowMajor3Equiv m p ℓ ((i, j), t))))
/-- Definitional formula for `bmdIdxB`. -/
theorem bmdIdxB_def (m p n ℓ : ℕ) (i : Fin m) (j : Fin p) (t : Fin ℓ) :
    bmdIdxB m p n ℓ i j t =
      bmdParamIdxEquiv m p n ℓ (Sum.inl (Sum.inr (rowMajor3Equiv m p ℓ ((i, j), t)))) := rfl
/-- Linear parameter index corresponding to `C_{t, j, k}` inside `BmdParamSpace m p n ℓ`. -/
def bmdIdxC (m p n ℓ : ℕ) (t : Fin ℓ) (j : Fin p) (k : Fin n) :
    Fin (m * ℓ * n + m * p * ℓ + ℓ * p * n) :=
  bmdParamIdxEquiv m p n ℓ (Sum.inr (rowMajor3Equiv ℓ p n ((t, j), k)))
/-- Definitional formula for `bmdIdxC`. -/
theorem bmdIdxC_def (m p n ℓ : ℕ) (t : Fin ℓ) (j : Fin p) (k : Fin n) :
    bmdIdxC m p n ℓ t j k =
      bmdParamIdxEquiv m p n ℓ (Sum.inr (rowMajor3Equiv ℓ p n ((t, j), k))) := rfl

/-- Packs a factor triple `(A, B, C)` into `BmdParamSpace m p n ℓ` by concatenating `tvec A`,
`tvec B`, and `tvec C`. -/
def packFactors (s : Tensor3 m ℓ n ℝ × Tensor3 m p ℓ ℝ × Tensor3 ℓ p n ℝ) :
    BmdParamSpace m p n ℓ :=
  WithLp.toLp 2 fun idx ↦ match (bmdParamIdxEquiv m p n ℓ).symm idx with
    | Sum.inl (Sum.inl ia) => tvec s.1 ia
    | Sum.inl (Sum.inr ib) => tvec s.2.1 ib
    | Sum.inr ic => tvec s.2.2 ic
/-- Definitional formula for `packFactors`. -/
theorem packFactors_def (s : Tensor3 m ℓ n ℝ × Tensor3 m p ℓ ℝ × Tensor3 ℓ p n ℝ) :
    packFactors s = WithLp.toLp 2 fun idx ↦ match (bmdParamIdxEquiv m p n ℓ).symm idx with
      | Sum.inl (Sum.inl ia) => tvec s.1 ia
      | Sum.inl (Sum.inr ib) => tvec s.2.1 ib
      | Sum.inr ic => tvec s.2.2 ic := rfl
/-- Unpacks a parameter vector `v : BmdParamSpace m p n ℓ` into its factor triple `(A, B, C)`. -/
def unpackFactors (v : BmdParamSpace m p n ℓ) :
    Tensor3 m ℓ n ℝ × Tensor3 m p ℓ ℝ × Tensor3 ℓ p n ℝ :=
  (tfold m ℓ n (fun ia ↦ v.ofLp (bmdParamIdxEquiv m p n ℓ (Sum.inl (Sum.inl ia)))),
   tfold m p ℓ (fun ib ↦ v.ofLp (bmdParamIdxEquiv m p n ℓ (Sum.inl (Sum.inr ib)))),
   tfold ℓ p n (fun ic ↦ v.ofLp (bmdParamIdxEquiv m p n ℓ (Sum.inr ic))))
/-- Definitional formula for `unpackFactors`. -/
theorem unpackFactors_def (v : BmdParamSpace m p n ℓ) :
    unpackFactors v =
      (tfold m ℓ n (fun ia ↦ v.ofLp (bmdParamIdxEquiv m p n ℓ (Sum.inl (Sum.inl ia)))),
       tfold m p ℓ (fun ib ↦ v.ofLp (bmdParamIdxEquiv m p n ℓ (Sum.inl (Sum.inr ib)))),
       tfold ℓ p n (fun ic ↦ v.ofLp (bmdParamIdxEquiv m p n ℓ (Sum.inr ic)))) := rfl

@[simp, grind =] theorem unpackFactors_packFactors
    (s : Tensor3 m ℓ n ℝ × Tensor3 m p ℓ ℝ × Tensor3 ℓ p n ℝ) :
    unpackFactors (packFactors s) = s := by
  rcases s with ⟨A, B, C⟩; simp [unpackFactors, packFactors]
@[simp, grind =] theorem packFactors_unpackFactors (v : BmdParamSpace m p n ℓ) :
    packFactors (unpackFactors v) = v := by
  apply WithLp.ofLp_injective 2; ext idx; simp only [packFactors, unpackFactors]
  generalize hq : (bmdParamIdxEquiv m p n ℓ).symm idx = q
  have hidx : bmdParamIdxEquiv m p n ℓ q = idx := by
    rw [← hq]; exact (bmdParamIdxEquiv m p n ℓ).apply_symm_apply idx
  rcases q with (ia | ib) | ic <;> simp [hidx]
@[simp] theorem packFactors_bmdIdxA (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) (i : Fin m) (t : Fin ℓ) (k : Fin n) :
    (packFactors (A, B, C)).ofLp (bmdIdxA m p n ℓ i t k) = A i t k := by simp [packFactors, bmdIdxA]
@[simp] theorem packFactors_bmdIdxB (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) (i : Fin m) (j : Fin p) (t : Fin ℓ) :
    (packFactors (A, B, C)).ofLp (bmdIdxB m p n ℓ i j t) = B i j t := by simp [packFactors, bmdIdxB]
@[simp] theorem packFactors_bmdIdxC (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) (t : Fin ℓ) (j : Fin p) (k : Fin n) :
    (packFactors (A, B, C)).ofLp (bmdIdxC m p n ℓ t j k) = C t j k := by simp [packFactors, bmdIdxC]

/-- `packFactors` preserves factor-triple addition. -/
theorem packFactors_add (s₁ s₂ : Tensor3 m ℓ n ℝ × Tensor3 m p ℓ ℝ × Tensor3 ℓ p n ℝ) :
    packFactors (s₁ + s₂) = packFactors s₁ + packFactors s₂ := by
  apply WithLp.ofLp_injective 2; ext idx
  simp only [packFactors, WithLp.ofLp_add, WithLp.ofLp_toLp, Pi.add_apply]
  rcases (bmdParamIdxEquiv m p n ℓ).symm idx with (ia | ib) | ic <;> rfl
/-- `packFactors` preserves factor-triple subtraction. -/
theorem packFactors_sub (s₁ s₂ : Tensor3 m ℓ n ℝ × Tensor3 m p ℓ ℝ × Tensor3 ℓ p n ℝ) :
    packFactors (s₁ - s₂) = packFactors s₁ - packFactors s₂ := by
  apply WithLp.ofLp_injective 2; ext idx
  simp only [packFactors, WithLp.ofLp_sub, WithLp.ofLp_toLp, Pi.sub_apply]
  rcases (bmdParamIdxEquiv m p n ℓ).symm idx with (ia | ib) | ic <;> rfl
/-- `packFactors` commutes with scalar multiplication. -/
theorem packFactors_smul (c : ℝ) (s : Tensor3 m ℓ n ℝ × Tensor3 m p ℓ ℝ × Tensor3 ℓ p n ℝ) :
    packFactors (c • s) = c • packFactors s := by
  apply WithLp.ofLp_injective 2; ext idx
  simp only [packFactors, WithLp.ofLp_smul, WithLp.ofLp_toLp, Pi.smul_apply]
  rcases (bmdParamIdxEquiv m p n ℓ).symm idx with (ia | ib) | ic <;> rfl

/-- Squared Euclidean norm identity for `packFactors`:
`‖packFactors (A, B, C)‖² = frobNormSq3 A + frobNormSq3 B + frobNormSq3 C`. -/
theorem norm_packFactors_sq (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    ‖packFactors (A, B, C)‖ ^ 2 = frobNormSq3 A + frobNormSq3 B + frobNormSq3 C := by
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ idx, ‖(packFactors (A, B, C)).ofLp idx‖ ^ 2) = _
  rw [← Equiv.sum_comp (bmdParamIdxEquiv m p n ℓ), Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hvec : ∀ {d₁ d₂ d₃ : ℕ} (X : Tensor3 d₁ d₂ d₃ ℝ), (∑ i, ‖tvec X i‖ ^ 2) = frobNormSq3 X :=
    fun X ↦ by rw [← norm_tvecEuclidean_sq, tvecEuclidean_def, EuclideanSpace.norm_sq_eq]
  simp only [packFactors, WithLp.ofLp_toLp, Equiv.symm_apply_apply, hvec]

/-- Linear isometry equivalence between the `L²`-product of vectorized factor spaces and
`BmdParamSpace m p n ℓ`. -/
noncomputable def bmdParamLinearIsometry (m p n ℓ : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin (m * ℓ * n)) ×
      WithLp 2 (EuclideanSpace ℝ (Fin (m * p * ℓ)) × EuclideanSpace ℝ (Fin (ℓ * p * n)))) ≃ₗᵢ[ℝ]
      BmdParamSpace m p n ℓ where
  toFun u := packFactors (tfold m ℓ n u.fst.ofLp, tfold m p ℓ u.snd.fst.ofLp,
    tfold ℓ p n u.snd.snd.ofLp)
  invFun v := let s := unpackFactors v
    WithLp.toLp 2 (tvecEuclidean s.1, WithLp.toLp 2 (tvecEuclidean s.2.1, tvecEuclidean s.2.2))
  left_inv u := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)) <;> simp [tvecEuclidean_def]
  right_inv v := by simp [tvecEuclidean_def]
  map_add' u₁ u₂ := by rw [← packFactors_add]; rfl
  map_smul' c u := by rw [← packFactors_smul]; rfl
  norm_map' u := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    have htf : ∀ {d₁ d₂ d₃ : ℕ} (w : EuclideanSpace ℝ (Fin (d₁ * d₂ * d₃))),
        frobNormSq3 (tfold d₁ d₂ d₃ w.ofLp) = ‖w‖ ^ 2 := fun w ↦
      (norm_tvecEuclidean_sq _).symm.trans (by simp [tvecEuclidean_def])
    change ‖packFactors (tfold m ℓ n u.fst.ofLp, tfold m p ℓ u.snd.fst.ofLp,
      tfold ℓ p n u.snd.snd.ofLp)‖ ^ 2 = ‖u‖ ^ 2
    rw [norm_packFactors_sq, htf, htf, htf, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, add_assoc]

/-- Unregularized BMD objective viewed on the stacked Euclidean parameter space
`BmdParamSpace m p n ℓ`. -/
noncomputable def bmdParamObj (T : Tensor3 m p n ℝ) (v : BmdParamSpace m p n ℓ) : ℝ :=
  let s := unpackFactors v; bmdObj T s.1 s.2.1 s.2.2
/-- Definitional formula for `bmdParamObj`. -/
theorem bmdParamObj_def (T : Tensor3 m p n ℝ) (v : BmdParamSpace m p n ℓ) :
    bmdParamObj T v = (let s := unpackFactors v; bmdObj T s.1 s.2.1 s.2.2) := rfl
@[simp, grind =] theorem bmdParamObj_packFactors (T : Tensor3 m p n ℝ) (A : Tensor3 m ℓ n ℝ)
    (B : Tensor3 m p ℓ ℝ) (C : Tensor3 ℓ p n ℝ) :
    bmdParamObj T (packFactors (A, B, C)) = bmdObj T A B C := by simp [bmdParamObj]

/-- Multivariate polynomial in `ℝ[x_1, …, x_{mℓn + mpℓ + ℓpn}]` representing `bmdParamObj T`. -/
noncomputable def bmdParamMvPoly (T : Tensor3 m p n ℝ) :
    MvPolynomial (Fin (m * ℓ * n + m * p * ℓ + ℓ * p * n)) ℝ :=
  ∑ i : Fin m, ∑ j : Fin p, ∑ k : Fin n,
    (MvPolynomial.C (T i j k) - ∑ t : Fin ℓ, MvPolynomial.X (bmdIdxA m p n ℓ i t k) *
      MvPolynomial.X (bmdIdxB m p n ℓ i j t) * MvPolynomial.X (bmdIdxC m p n ℓ t j k)) ^ 2
/-- Evaluating `bmdParamMvPoly T` at any coordinate vector `x` equals
`bmdParamObj T (WithLp.toLp 2 x)`. -/
theorem eval_bmdParamMvPoly (T : Tensor3 m p n ℝ)
    (x : Fin (m * ℓ * n + m * p * ℓ + ℓ * p * n) → ℝ) :
    MvPolynomial.eval x (bmdParamMvPoly T) = bmdParamObj T (WithLp.toLp 2 x) := by
  rw [bmdParamObj_def, bmdObj_def, frobNormSq3_def]
  simp only [bmdParamMvPoly, map_sum, map_pow, map_sub, MvPolynomial.eval_C, map_mul,
    MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]; rfl
/-- The coordinate pullback `x ↦ (bmdParamObj T (WithLp.toLp 2 x) : EReal)` is semialgebraic. -/
theorem isSemialgebraicEReal_bmdParamObj (T : Tensor3 m p n ℝ) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun x : Fin (m * ℓ * n + m * p * ℓ + ℓ * p * n) → ℝ ↦
        (bmdParamObj T (WithLp.toLp 2 x) : EReal)) := by
  simp_rw [← eval_bmdParamMvPoly T]
  exact VariationalAnalysis.isSemialgebraicEReal_mvPolynomial (bmdParamMvPoly T)
/-- The unregularized BMD objective `v ↦ (bmdParamObj T v : EReal)` on `BmdParamSpace m p n ℓ`
satisfies the subdifferential Kurdyka–Łojasiewicz property (`IsSubdiffKLFun`). -/
theorem isSubdiffKLFun_bmdParamObj (T : Tensor3 m p n ℝ) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun v : BmdParamSpace m p n ℓ ↦ (bmdParamObj T v : EReal)) :=
  VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp
    (EuclideanSpace.equiv (Fin (m * ℓ * n + m * p * ℓ + ℓ * p * n)) ℝ).symm
    (isSemialgebraicEReal_bmdParamObj T)
/-- `bmdParamObj T` is smooth (`C^∞`) on `BmdParamSpace m p n ℓ`. -/
theorem contDiff_bmdParamObj (T : Tensor3 m p n ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (bmdParamObj (ℓ := ℓ) T) := by
  have heq : bmdParamObj (ℓ := ℓ) T = fun v : BmdParamSpace m p n ℓ ↦
      ∑ i : Fin m, ∑ j : Fin p, ∑ k : Fin n,
        (T i j k - ∑ t : Fin ℓ,
          (EuclideanSpace.proj (bmdIdxA m p n ℓ i t k) : BmdParamSpace m p n ℓ →L[ℝ] ℝ) v *
          (EuclideanSpace.proj (bmdIdxB m p n ℓ i j t) : BmdParamSpace m p n ℓ →L[ℝ] ℝ) v *
          (EuclideanSpace.proj (bmdIdxC m p n ℓ t j k) : BmdParamSpace m p n ℓ →L[ℝ] ℝ) v) ^ 2 := by
    ext v; rw [← eval_bmdParamMvPoly T v.ofLp]; simp [bmdParamMvPoly]
  rw [heq]
  refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ContDiff.sum fun k _ ↦
    (contDiff_const.sub (ContDiff.sum fun t _ ↦ ?_)).pow 2
  exact (((EuclideanSpace.proj (bmdIdxA m p n ℓ i t k) :
    BmdParamSpace m p n ℓ →L[ℝ] ℝ).contDiff.mul
    (EuclideanSpace.proj (bmdIdxB m p n ℓ i j t) :
      BmdParamSpace m p n ℓ →L[ℝ] ℝ).contDiff).mul
    (EuclideanSpace.proj (bmdIdxC m p n ℓ t j k) : BmdParamSpace m p n ℓ →L[ℝ] ℝ).contDiff)

private def embedA (m p n ℓ : ℕ) (A : Tensor3 m ℓ n ℝ) : BmdParamSpace m p n ℓ :=
  packFactors (A, 0, 0)
private def embedB (m p n ℓ : ℕ) (B : Tensor3 m p ℓ ℝ) : BmdParamSpace m p n ℓ :=
  packFactors (0, B, 0)
private def embedC (m p n ℓ : ℕ) (C : Tensor3 ℓ p n ℝ) : BmdParamSpace m p n ℓ :=
  packFactors (0, 0, C)
private theorem decomp_bmdParamSpace (h : BmdParamSpace m p n ℓ) :
    h = embedA m p n ℓ (unpackFactors h).1 + embedB m p n ℓ (unpackFactors h).2.1 +
      embedC m p n ℓ (unpackFactors h).2.2 := by
  rw [embedA, embedB, embedC, ← packFactors_add, ← packFactors_add]
  have hsum : ((unpackFactors h).1, (0 : Tensor3 m p ℓ ℝ), (0 : Tensor3 ℓ p n ℝ)) +
      (0, (unpackFactors h).2.1, 0) + (0, 0, (unpackFactors h).2.2) = unpackFactors h := by
    rcases unpackFactors h with ⟨A, B, C⟩; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  rw [hsum, packFactors_unpackFactors]
private theorem norm_embedB_le (h : BmdParamSpace m p n ℓ) :
    ‖embedB m p n ℓ (unpackFactors h).2.1‖ ≤ ‖h‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  conv_rhs => rw [← packFactors_unpackFactors h]
  rcases unpackFactors h with ⟨A, B, C⟩
  rw [embedB, norm_packFactors_sq, norm_packFactors_sq, frobNormSq3_zero, frobNormSq3_zero]
  linarith [frobNormSq3_nonneg A, frobNormSq3_nonneg C]
private theorem norm_embedC_le (h : BmdParamSpace m p n ℓ) :
    ‖embedC m p n ℓ (unpackFactors h).2.2‖ ≤ ‖h‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  conv_rhs => rw [← packFactors_unpackFactors h]
  rcases unpackFactors h with ⟨A, B, C⟩
  rw [embedC, norm_packFactors_sq, norm_packFactors_sq, frobNormSq3_zero, frobNormSq3_zero]
  linarith [frobNormSq3_nonneg A, frobNormSq3_nonneg B]
private theorem fderiv_bmdParamObj_directional_eq_zero_of_min (T : Tensor3 m p n ℝ)
    (v d : BmdParamSpace m p n ℓ) (hmin : ∀ t : ℝ, bmdParamObj T v ≤ bmdParamObj T (v + t • d)) :
    fderiv ℝ (bmdParamObj T) v d = 0 := by
  let g : ℝ → ℝ := fun t ↦ bmdParamObj T (v + t • d)
  have hloc : IsLocalMin g 0 := Eventually.of_forall fun t ↦ by simpa [g] using hmin t
  have hray : HasDerivAt (fun t : ℝ ↦ v + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add v
  have hf : HasFDerivAt (bmdParamObj (ℓ := ℓ) T)
      (fderiv ℝ (bmdParamObj (ℓ := ℓ) T) v) (v + (0 : ℝ) • d) := by
    simpa using ((contDiff_bmdParamObj (ℓ := ℓ) T).differentiable (by decide) v).hasFDerivAt
  have hg : HasDerivAt g (fderiv ℝ (bmdParamObj (ℓ := ℓ) T) v d) 0 := by
    simpa [g, Function.comp_def] using hf.comp_hasDerivAt 0 hray
  exact hg.deriv.symm.trans hloc.deriv_eq_zero
private theorem exists_lipschitz_fderiv_bmdParamObj (T : Tensor3 m p n ℝ) (R : ℝ) :
    ∃ L > (0 : ℝ), ∀ u ∈ Metric.closedBall (0 : BmdParamSpace m p n ℓ) R,
      ∀ w ∈ Metric.closedBall (0 : BmdParamSpace m p n ℓ) R,
        ‖fderiv ℝ (bmdParamObj T) u - fderiv ℝ (bmdParamObj T) w‖ ≤ L * ‖u - w‖ := by
  let g := fderiv ℝ (bmdParamObj (ℓ := ℓ) T)
  have hg_smooth : ContDiff ℝ 1 g := (contDiff_bmdParamObj (ℓ := ℓ) T).fderiv_right (by decide)
  have hcont_dg : Continuous (fun x ↦ ‖fderiv ℝ g x‖) :=
    continuous_norm.comp (hg_smooth.continuous_fderiv one_ne_zero)
  by_cases hne : (Metric.closedBall (0 : BmdParamSpace m p n ℓ) R).Nonempty
  · obtain ⟨x₀, _, hx₀⟩ :=
      (isCompact_closedBall (0 : BmdParamSpace m p n ℓ) R).exists_isMaxOn hne hcont_dg.continuousOn
    exact ⟨‖fderiv ℝ g x₀‖ + 1, by positivity, fun _ hu _ hw ↦
      Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hg_smooth.differentiable one_ne_zero x)
        (fun _ hx ↦ (hx₀ hx).trans (by linarith)) (convex_closedBall 0 R) hw hu⟩
  · exact ⟨1, one_pos, fun u hu _ _ ↦ False.elim (hne ⟨u, hu⟩)⟩

private theorem exists_limitingSubdiff_le_norm_sub_bmdAlsIter
    (T : Tensor3 m p n ℝ) (A₀ : Tensor3 m ℓ n ℝ) (B₀ : Tensor3 m p ℓ ℝ) (C₀ : Tensor3 ℓ p n ℝ)
    (hbdd : Bornology.IsBounded (range fun k ↦ packFactors (bmdAlsIter T A₀ B₀ C₀ k))) :
    let v : ℕ → BmdParamSpace m p n ℓ := fun k ↦ packFactors (bmdAlsIter T A₀ B₀ C₀ k)
    let φ : BmdParamSpace m p n ℓ → EReal := fun x ↦ (bmdParamObj T x : EReal)
    ∃ b > (0 : ℝ), ∀ k, ∃ w ∈ VariationalAnalysis.limitingSubdiff φ (v (k + 1)),
      ‖w‖ ≤ b * ‖v (k + 1) - v k‖ := by
  intro v φ
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall (0 : BmdParamSpace m p n ℓ)
  let R : ℝ := max R₀ 1
  have hv_norm : ∀ k, ‖v k‖ ≤ R := fun k ↦ by
    refine le_trans ?_ (le_max_left _ _)
    simpa [dist_zero_right] using Metric.mem_closedBall.mp (hR₀ (mem_range_self k))
  obtain ⟨L, hL_pos, hLip⟩ := exists_lipschitz_fderiv_bmdParamObj (ℓ := ℓ) T (2 * R)
  refine ⟨2 * L, by positivity, fun k ↦ ?_⟩
  set s := bmdAlsIter T A₀ B₀ C₀ k; set s' := bmdAlsIter T A₀ B₀ C₀ (k + 1)
  let z₁ := packFactors (s.1, s'.2.1, s.2.2); let z₂ := packFactors (s.1, s'.2.1, s'.2.2)
  have hv1_eq : v (k + 1) = packFactors (s'.1, s'.2.1, s'.2.2) := rfl
  have hv0_eq : v k = packFactors (s.1, s.2.1, s.2.2) := rfl
  refine ⟨fderiv ℝ (bmdParamObj (ℓ := ℓ) T) (v (k + 1)), by
    rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
      ((contDiff_bmdParamObj (ℓ := ℓ) T).contDiffAt.of_le (by decide))]
    exact Set.mem_singleton _, ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hv_ball : v (k + 1) ∈ Metric.closedBall 0 (2 * R) := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith [hv_norm (k + 1)]
  have hn0 : ‖v k‖ ^ 2 = frobNormSq3 s.1 + frobNormSq3 s.2.1 + frobNormSq3 s.2.2 :=
    hv0_eq ▸ norm_packFactors_sq _ _ _
  have hn1 : ‖v (k + 1)‖ ^ 2 = frobNormSq3 s'.1 + frobNormSq3 s'.2.1 + frobNormSq3 s'.2.2 :=
    hv1_eq ▸ norm_packFactors_sq _ _ _
  have hvk_sq := pow_le_pow_left₀ (norm_nonneg _) (hv_norm k) 2
  have hvk1_sq := pow_le_pow_left₀ (norm_nonneg _) (hv_norm (k + 1)) 2
  have hz₁_ball : z₁ ∈ Metric.closedBall 0 (2 * R) := by
    rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [z₁]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by
      nlinarith [norm_packFactors_sq s.1 s'.2.1 s.2.2,
        frobNormSq3_nonneg s.2.1, frobNormSq3_nonneg s'.1, frobNormSq3_nonneg s'.2.2])
  have hz₂_ball : z₂ ∈ Metric.closedBall 0 (2 * R) := by
    rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [z₂]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by
      nlinarith [norm_packFactors_sq s.1 s'.2.1 s'.2.2,
        frobNormSq3_nonneg s.2.1, frobNormSq3_nonneg s.2.2, frobNormSq3_nonneg s'.1])
  have hd0 : v (k + 1) - v k = packFactors (s'.1 - s.1, s'.2.1 - s.2.1, s'.2.2 - s.2.2) := by
    rw [hv1_eq, hv0_eq, ← packFactors_sub]; rfl
  have hdist₁ : ‖v (k + 1) - z₁‖ ≤ ‖v (k + 1) - v k‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [show v (k + 1) - z₁ = packFactors (s'.1 - s.1, 0, s'.2.2 - s'.2.2 + (s'.2.2 - s.2.2)) by
        rw [hv1_eq]; dsimp [z₁]; rw [← packFactors_sub]
        exact congrArg packFactors (Prod.ext rfl (Prod.ext (sub_self _) (by simp))),
        sub_self, zero_add, hd0, norm_packFactors_sq, norm_packFactors_sq, frobNormSq3_zero]
      linarith [frobNormSq3_nonneg (s'.2.1 - s.2.1)]
  have hdist₂ : ‖v (k + 1) - z₂‖ ≤ ‖v (k + 1) - v k‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [show v (k + 1) - z₂ = packFactors (s'.1 - s.1, 0, 0) by
        rw [hv1_eq]; dsimp [z₂]; rw [← packFactors_sub]
        exact congrArg packFactors (Prod.ext rfl (Prod.ext (sub_self _) (sub_self _))),
        hd0, norm_packFactors_sq, norm_packFactors_sq, frobNormSq3_zero, frobNormSq3_zero]
      linarith [frobNormSq3_nonneg (s'.2.1 - s.2.1), frobNormSq3_nonneg (s'.2.2 - s.2.2)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  have hA0 := fderiv_bmdParamObj_directional_eq_zero_of_min T (v (k + 1))
      (embedA m p n ℓ (unpackFactors h).1) fun t ↦ by
    rw [show v (k + 1) + t • embedA m p n ℓ (unpackFactors h).1 =
        packFactors (s'.1 + t • (unpackFactors h).1, s'.2.1, s'.2.2) by
      rw [hv1_eq, embedA, ← packFactors_smul, ← packFactors_add]
      exact congrArg packFactors (Prod.ext rfl (Prod.ext (by simp) (by simp))),
      hv1_eq, bmdParamObj_packFactors, bmdParamObj_packFactors]
    exact bmdObj_bmdUpdateA_le T _ s'.2.1 s'.2.2
  have hB0 := fderiv_bmdParamObj_directional_eq_zero_of_min T z₁
      (embedB m p n ℓ (unpackFactors h).2.1) fun t ↦ by
    change bmdParamObj T (packFactors (s.1, s'.2.1, s.2.2)) ≤ _
    rw [show z₁ + t • embedB m p n ℓ (unpackFactors h).2.1 =
        packFactors (s.1, s'.2.1 + t • (unpackFactors h).2.1, s.2.2) by
      dsimp [z₁]; rw [embedB, ← packFactors_smul, ← packFactors_add]
      exact congrArg packFactors (Prod.ext (by simp) (Prod.ext rfl (by simp))),
      bmdParamObj_packFactors, bmdParamObj_packFactors]
    exact bmdObj_bmdUpdateB_le T s.1 _ s.2.2
  have hC0 := fderiv_bmdParamObj_directional_eq_zero_of_min T z₂
      (embedC m p n ℓ (unpackFactors h).2.2) fun t ↦ by
    change bmdParamObj T (packFactors (s.1, s'.2.1, s'.2.2)) ≤ _
    rw [show z₂ + t • embedC m p n ℓ (unpackFactors h).2.2 =
        packFactors (s.1, s'.2.1, s'.2.2 + t • (unpackFactors h).2.2) by
      dsimp [z₂]; rw [embedC, ← packFactors_smul, ← packFactors_add]
      exact congrArg packFactors (Prod.ext (by simp) (Prod.ext (by simp) rfl)),
      bmdParamObj_packFactors, bmdParamObj_packFactors]
    exact bmdObj_bmdUpdateC_le T s.1 s'.2.1 _
  have hbd : ∀ {z d} (hz : z ∈ Metric.closedBall 0 (2 * R))
      (hd : ‖v (k + 1) - z‖ ≤ ‖v (k + 1) - v k‖) (hn : ‖d‖ ≤ ‖h‖),
      ‖(fderiv ℝ (bmdParamObj T) (v (k + 1)) - fderiv ℝ (bmdParamObj T) z) d‖ ≤
        L * ‖v (k + 1) - v k‖ * ‖h‖ := fun hz hd hn ↦
    (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul (hLip _ hv_ball _ hz) hn (norm_nonneg _) (by positivity)).trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hL_pos.le) (norm_nonneg _)
  rw [show fderiv ℝ (bmdParamObj T) (v (k + 1)) h =
      (fderiv ℝ (bmdParamObj T) (v (k + 1)) - fderiv ℝ (bmdParamObj T) z₁)
        (embedB m p n ℓ (unpackFactors h).2.1) +
      (fderiv ℝ (bmdParamObj T) (v (k + 1)) - fderiv ℝ (bmdParamObj T) z₂)
        (embedC m p n ℓ (unpackFactors h).2.2) by
    conv_lhs => rw [decomp_bmdParamSpace h]
    simp [map_add, sub_apply, hA0, hB0, hC0]]
  exact (norm_add_le _ _).trans
    ((add_le_add (hbd hz₁_ball hdist₁ (norm_embedB_le h))
      (hbd hz₂_ball hdist₂ (norm_embedC_le h))).trans_eq (by ring))

/-- **Global finite-length convergence of unregularized BMD-ALS under uniform normal-matrix
coercivity.** If `v k := packFactors (bmdAlsIter T A₀ B₀ C₀ k)` is bounded and there exists
`μ > 0` such that the three block operators `H_B`, `H_C`, `H_A` at every iteration `k` satisfy
`∀ x, μ * ‖x‖₂² ≤ ‖H *ᵥ x‖₂²`, then each subproblem at step `k` has a unique solution,
`Summable (fun k ↦ ‖v (k + 1) - v k‖)`, and `v` converges to a stationary point `vStar`. -/
theorem bmdAls_summable_and_tendsto_stationary_of_uniform_coercive
    (T : Tensor3 m p n ℝ) (A₀ : Tensor3 m ℓ n ℝ) (B₀ : Tensor3 m p ℓ ℝ) (C₀ : Tensor3 ℓ p n ℝ)
    (hbdd : Bornology.IsBounded (range fun k ↦ packFactors (bmdAlsIter T A₀ B₀ C₀ k)))
    {μ : ℝ} (hμ : 0 < μ)
    (hcoercB : ∀ k (x : Fin (m * p * ℓ) → ℝ), let s := bmdAlsIter T A₀ B₀ C₀ k
      μ * ‖WithLp.toLp 2 x‖ ^ 2 ≤ ‖WithLp.toLp 2 (matOp s.1 s.2.2 *ᵥ x)‖ ^ 2)
    (hcoercC : ∀ k (x : Fin (p * n * ℓ) → ℝ),
      let s := bmdAlsIter T A₀ B₀ C₀ k; let s' := bmdAlsIter T A₀ B₀ C₀ (k + 1)
      μ * ‖WithLp.toLp 2 x‖ ^ 2 ≤
        ‖WithLp.toLp 2 (matOp (transpose3 s'.2.1) (transpose3 s.1) *ᵥ x)‖ ^ 2)
    (hcoercA : ∀ k (x : Fin (n * m * ℓ) → ℝ), let s' := bmdAlsIter T A₀ B₀ C₀ (k + 1)
      μ * ‖WithLp.toLp 2 x‖ ^ 2 ≤
        ‖WithLp.toLp 2 (matOp (transpose3Sq s'.2.2) (transpose3Sq s'.2.1) *ᵥ x)‖ ^ 2) :
    (∀ k, let s := bmdAlsIter T A₀ B₀ C₀ k; let s' := bmdAlsIter T A₀ B₀ C₀ (k + 1)
      (∃! B : Tensor3 m p ℓ ℝ, ∀ B', bmdObj T s.1 B s.2.2 ≤ bmdObj T s.1 B' s.2.2) ∧
      (∃! C : Tensor3 ℓ p n ℝ, ∀ C', bmdObj T s.1 s'.2.1 C ≤ bmdObj T s.1 s'.2.1 C') ∧
      (∃! A : Tensor3 m ℓ n ℝ, ∀ A', bmdObj T A s'.2.1 s'.2.2 ≤ bmdObj T A' s'.2.1 s'.2.2)) ∧
    Summable (fun k ↦ ‖packFactors (bmdAlsIter T A₀ B₀ C₀ (k + 1)) -
      packFactors (bmdAlsIter T A₀ B₀ C₀ k)‖) ∧
    ∃ vStar : BmdParamSpace m p n ℓ,
      Tendsto (fun k ↦ packFactors (bmdAlsIter T A₀ B₀ C₀ k)) atTop (𝓝 vStar) ∧
        fderiv ℝ (bmdParamObj T) vStar = 0 := by
  let v : ℕ → BmdParamSpace m p n ℓ := fun k ↦ packFactors (bmdAlsIter T A₀ B₀ C₀ k)
  let φ : BmdParamSpace m p n ℓ → EReal := fun x ↦ (bmdParamObj T x : EReal)
  have hunique : ∀ k, let s := bmdAlsIter T A₀ B₀ C₀ k; let s' := bmdAlsIter T A₀ B₀ C₀ (k + 1)
      (∃! B : Tensor3 m p ℓ ℝ, ∀ B', bmdObj T s.1 B s.2.2 ≤ bmdObj T s.1 B' s.2.2) ∧
      (∃! C : Tensor3 ℓ p n ℝ, ∀ C', bmdObj T s.1 s'.2.1 C ≤ bmdObj T s.1 s'.2.1 C') ∧
      (∃! A : Tensor3 m ℓ n ℝ, ∀ A', bmdObj T A s'.2.1 s'.2.2 ≤ bmdObj T A' s'.2.1 s'.2.2) := by
    intro k; set s := bmdAlsIter T A₀ B₀ C₀ k; set s' := bmdAlsIter T A₀ B₀ C₀ (k + 1)
    have hB_eq : s'.2.1 = bmdUpdateB T s.1 s.2.2 := rfl
    have hC_eq : s'.2.2 = bmdUpdateC T s.1 s'.2.1 := rfl
    have hA_eq : s'.1 = bmdUpdateA T s'.2.1 s'.2.2 := rfl
    have hzero_sub : ∀ {d₁ d₂ d₃ : ℕ} {X Y : Tensor3 d₁ d₂ d₃ ℝ},
        μ * frobNormSq3 (X - Y) ≤ 0 → X = Y := fun hle ↦
      sub_eq_zero.mp (frobNormSq3_eq_zero_iff.mp
        (le_antisymm (nonpos_of_mul_nonpos_right hle hμ) (frobNormSq3_nonneg _)))
    refine ⟨⟨s'.2.1, fun B' ↦ hB_eq ▸ bmdObj_bmdUpdateB_le T s.1 B' s.2.2, fun B hB ↦ ?_⟩,
      ⟨s'.2.2, fun C' ↦ hC_eq ▸ bmdObj_bmdUpdateC_le T s.1 s'.2.1 C', fun C hC ↦ ?_⟩,
      ⟨s'.1, fun A' ↦ hA_eq ▸ bmdObj_bmdUpdateA_le T A' s'.2.1 s'.2.2, fun A hA ↦ ?_⟩⟩
    · have hex := mul_frobNormSq3_le_bmdObj_sub_bmdUpdateB T s.1 B s.2.2 (hcoercB k)
      rw [← hB_eq] at hex; exact hzero_sub (by linarith [hB s'.2.1])
    · have hex := mul_frobNormSq3_le_bmdObj_sub_bmdUpdateC T s.1 s'.2.1 C (hcoercC k)
      rw [← hC_eq] at hex; exact hzero_sub (by linarith [hC s'.2.2])
    · have hex := mul_frobNormSq3_le_bmdObj_sub_bmdUpdateA T A s'.2.1 s'.2.2 (hcoercA k)
      rw [← hA_eq] at hex; exact hzero_sub (by linarith [hA s'.1])
  have hH1 : ∃ a > (0 : ℝ), ∀ k,
      φ (v (k + 1)) + ((a * ‖v (k + 1) - v k‖ ^ 2 : ℝ) : EReal) ≤ φ (v k) := by
    refine ⟨μ, hμ, fun k ↦ ?_⟩
    set s := bmdAlsIter T A₀ B₀ C₀ k; set s' := bmdAlsIter T A₀ B₀ C₀ (k + 1)
    have hs'_eq : s' = (s'.1, s'.2.1, s'.2.2) := rfl; have hs_eq : s = (s.1, s.2.1, s.2.2) := rfl
    have h1 : μ * frobNormSq3 (s.2.1 - s'.2.1) ≤
        bmdObj T s.1 s.2.1 s.2.2 - bmdObj T s.1 s'.2.1 s.2.2 :=
      mul_frobNormSq3_le_bmdObj_sub_bmdUpdateB T s.1 s.2.1 s.2.2 (hcoercB k)
    have h2 : μ * frobNormSq3 (s.2.2 - s'.2.2) ≤
        bmdObj T s.1 s'.2.1 s.2.2 - bmdObj T s.1 s'.2.1 s'.2.2 :=
      mul_frobNormSq3_le_bmdObj_sub_bmdUpdateC T s.1 s'.2.1 s.2.2 (hcoercC k)
    have h3 : μ * frobNormSq3 (s.1 - s'.1) ≤
        bmdObj T s.1 s'.2.1 s'.2.2 - bmdObj T s'.1 s'.2.1 s'.2.2 :=
      mul_frobNormSq3_le_bmdObj_sub_bmdUpdateA T s.1 s'.2.1 s'.2.2 (hcoercA k)
    have hnorm : ‖v (k + 1) - v k‖ ^ 2 =
        frobNormSq3 (s.1 - s'.1) + frobNormSq3 (s.2.1 - s'.2.1) + frobNormSq3 (s.2.2 - s'.2.2) := by
      have hv_sub : v (k + 1) - v k = packFactors (s'.1 - s.1, s'.2.1 - s.2.1, s'.2.2 - s.2.2) := by
        change packFactors s' - packFactors s = _; rw [← packFactors_sub]; rfl
      rw [hv_sub, norm_packFactors_sq, ← neg_sub s.1 s'.1, ← neg_sub s.2.1 s'.2.1,
        ← neg_sub s.2.2 s'.2.2, frobNormSq3_neg, frobNormSq3_neg, frobNormSq3_neg]
    change ((bmdParamObj T (packFactors s') : ℝ) : EReal) +
      ((μ * ‖v (k + 1) - v k‖ ^ 2 : ℝ) : EReal) ≤ ((bmdParamObj T (packFactors s) : ℝ) : EReal)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, hs'_eq, hs_eq, bmdParamObj_packFactors,
      bmdParamObj_packFactors, hnorm]; linarith
  have hH2 := exists_limitingSubdiff_le_norm_sub_bmdAlsIter T A₀ B₀ C₀ hbdd
  have hH3 : ∀ (x : BmdParamSpace m p n ℓ) (σ : ℕ → ℕ),
      StrictMono σ → Tendsto (v ∘ σ) atTop (𝓝 x) →
        φ x ≠ ⊤ ∧ Tendsto (fun j ↦ (φ (v (σ j))).toReal) atTop (𝓝 (φ x).toReal) :=
    fun x _ _ hlim ↦ ⟨EReal.coe_ne_top _, by
      simpa [φ, Function.comp_def] using
        ((contDiff_bmdParamObj (ℓ := ℓ) T).continuous.tendsto x).comp hlim⟩
  obtain ⟨_, _, hsumm, vStar, hvStar_lim, hvStar_crit⟩ :=
    PaperLib.Optimization.summable_norm_sub_and_tendsto_of_kl_descent
      (E := BmdParamSpace m p n ℓ)
      (fun _ ↦ EReal.coe_ne_bot _) (isSubdiffKLFun_bmdParamObj T) hbdd
      (fun _ ↦ EReal.coe_ne_top _) hH1 hH2 hH3
  rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
    ((contDiff_bmdParamObj (ℓ := ℓ) T).contDiffAt.of_le (by decide)),
    Set.mem_singleton_iff] at hvStar_crit
  exact ⟨hunique, hsumm, vStar, hvStar_lim, hvStar_crit.symm⟩

private theorem closure_range_subset_range_union_omegaLimitSet {X : Type*} [MetricSpace X]
    (p : ℕ → X) : closure (range p) ⊆ range p ∪ TauCeti.omegaLimitSet p := fun q hq ↦ by
  by_cases hmem : q ∈ range p
  · exact Or.inl hmem
  · right; rw [PaperLib.Optimization.omegaLimitSet_eq_iInter_closure, mem_iInter]; intro N
    rw [Metric.mem_closure_iff]; intro ε hε
    have hpos : ∀ k, 0 < dist q (p k) := fun k ↦
      lt_of_le_of_ne dist_nonneg fun hk ↦ hmem ⟨k, (dist_eq_zero.mp hk.symm).symm⟩
    have hex_r : ∃ r > (0 : ℝ), r ≤ ε ∧ ∀ k < N, r ≤ dist q (p k) := by
      induction N with
      | zero => exact ⟨ε, hε, le_rfl, fun _ hk ↦ False.elim (Nat.not_lt_zero _ hk)⟩
      | succ M ih =>
        obtain ⟨r, hr, hrε, hall⟩ := ih
        refine ⟨min r (dist q (p M)), lt_min hr (hpos M), (min_le_left _ _).trans hrε,
          fun k hk ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact (min_le_left _ _).trans (hall k hlt)
        · exact min_le_right _ _
    obtain ⟨r, hr_pos, hr_ε, hr_dist⟩ := hex_r
    obtain ⟨_, ⟨k, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hq r hr_pos
    have hkN : k ∈ Ici N := by simp only [mem_Ici]; by_contra! hlt; linarith [hr_dist k hlt]
    exact ⟨p k, ⟨k, hkN, rfl⟩, hdist.trans_le hr_ε⟩
private theorem exists_uniform_coercive_of_compact_posDef {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {r c : ℕ} (H : X → Matrix (Fin r) (Fin c) ℝ)
    (hcont : Continuous H) (hpd : ∀ p ∈ K, ((H p)ᵀ * H p).PosDef) :
    ∃ μ > (0 : ℝ), ∀ p ∈ K, ∀ x : Fin c → ℝ,
      μ * ‖WithLp.toLp 2 x‖ ^ 2 ≤ ‖WithLp.toLp 2 (H p *ᵥ x)‖ ^ 2 := by
  by_cases hKne : K.Nonempty
  · by_cases hc : 0 < c
    · let S : Set (EuclideanSpace ℝ (Fin c)) := Metric.sphere 0 1
      let e₀ : EuclideanSpace ℝ (Fin c) := EuclideanSpace.single ⟨0, hc⟩ 1
      let q : X × EuclideanSpace ℝ (Fin c) → ℝ := fun px ↦ ‖WithLp.toLp 2 (H px.1 *ᵥ px.2.ofLp)‖ ^ 2
      have hq_cont : Continuous q :=
        (((EuclideanSpace.equiv (Fin r) ℝ).symm.continuous.comp
          ((hcont.comp continuous_fst).matrix_mulVec
            ((EuclideanSpace.equiv (Fin c) ℝ).continuous.comp continuous_snd))).norm).pow 2
      obtain ⟨⟨p₀, x₀⟩, ⟨hp₀, hx₀⟩, hmin⟩ :=
        (hK.prod (isCompact_sphere 0 1)).exists_isMinOn
          (hKne.prod ⟨e₀, by simp [e₀, PiLp.norm_single]⟩) hq_cont.continuousOn
      have hx₀_ne : x₀.ofLp ≠ 0 := fun h0 ↦ by
        have hx₀_norm : ‖x₀‖ = 1 := by simpa [S] using hx₀
        have hx0 : x₀ = 0 := WithLp.ofLp_injective 2 h0
        rw [hx0, norm_zero] at hx₀_norm; norm_num at hx₀_norm
      have hμ_pos : 0 < q (p₀, x₀) := by
        dsimp [q]; rw [EuclideanSpace.real_norm_sq_eq]
        have hdot : (∑ i : Fin r, (H p₀ *ᵥ x₀.ofLp) i ^ 2) =
            x₀.ofLp ⬝ᵥ (((H p₀)ᵀ * H p₀) *ᵥ x₀.ofLp) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          simp [dotProduct, sq]
        rw [hdot]; simpa only [star_trivial] using (hpd p₀ hp₀).dotProduct_mulVec_pos hx₀_ne
      refine ⟨q (p₀, x₀), hμ_pos, fun p hp x ↦ ?_⟩
      let ux : EuclideanSpace ℝ (Fin c) := WithLp.toLp 2 x
      by_cases hux : ‖ux‖ = 0
      · rw [show ‖WithLp.toLp 2 x‖ = 0 from hux, zero_pow two_ne_zero, mul_zero]; exact sq_nonneg _
      · let y : EuclideanSpace ℝ (Fin c) := ‖ux‖⁻¹ • ux
        have hy_scale : q (p, y) = ‖ux‖⁻¹ ^ 2 * ‖WithLp.toLp 2 (H p *ᵥ x)‖ ^ 2 := by
          dsimp [q, y]
          have hvec : WithLp.toLp 2 (H p *ᵥ (‖ux‖⁻¹ • x)) = ‖ux‖⁻¹ • WithLp.toLp 2 (H p *ᵥ x) :=
            WithLp.ofLp_injective 2 (Matrix.mulVec_smul (H p) ‖ux‖⁻¹ x)
          change ‖WithLp.toLp 2 (H p *ᵥ (‖ux‖⁻¹ • x))‖ ^ 2 = _
          rw [hvec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hle : q (p₀, x₀) ≤ q (p, y) := hmin ⟨hp, by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hux]⟩
        calc q (p₀, x₀) * ‖ux‖ ^ 2 ≤ q (p, y) * ‖ux‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hle (sq_nonneg _)
          _ = (‖ux‖⁻¹ ^ 2 * ‖ux‖ ^ 2) * ‖WithLp.toLp 2 (H p *ᵥ x)‖ ^ 2 := by rw [hy_scale]; ring
          _ = ‖WithLp.toLp 2 (H p *ᵥ x)‖ ^ 2 := by
            rw [← mul_pow, inv_mul_cancel₀ hux, one_pow, one_mul]
    · refine ⟨1, one_pos, fun _ _ x ↦ ?_⟩; have hc0 := Nat.eq_zero_of_not_pos hc; subst hc0
      have hx0 : ‖WithLp.toLp 2 x‖ = 0 := by simp [EuclideanSpace.norm_eq]
      rw [hx0, zero_pow two_ne_zero, mul_zero]; exact sq_nonneg _
  · rw [not_nonempty_iff_eq_empty] at hKne
    exact ⟨1, one_pos, fun _ hp ↦ by rw [hKne] at hp; exact False.elim hp⟩

private theorem continuous_unpackFactors :
    Continuous (unpackFactors : BmdParamSpace m p n ℓ →
      Tensor3 m ℓ n ℝ × Tensor3 m p ℓ ℝ × Tensor3 ℓ p n ℝ) :=
  (continuous_pi fun i ↦ continuous_pi fun t ↦ continuous_pi fun k ↦
    (EuclideanSpace.proj (bmdIdxA m p n ℓ i t k) : BmdParamSpace m p n ℓ →L[ℝ] ℝ).continuous).prodMk
    ((continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_pi fun t ↦
      (EuclideanSpace.proj (bmdIdxB m p n ℓ i j t) :
        BmdParamSpace m p n ℓ →L[ℝ] ℝ).continuous).prodMk
      (continuous_pi fun t ↦ continuous_pi fun j ↦ continuous_pi fun k ↦
        (EuclideanSpace.proj (bmdIdxC m p n ℓ t j k) : BmdParamSpace m p n ℓ →L[ℝ] ℝ).continuous))

/-- **Compactness bridge for positive-definite normal equations along bounded ALS trajectories.**
If `v k := packFactors (bmdAlsIter T A₀ B₀ C₀ k)` is bounded and the normal matrices `H_Bᵀ H_B`,
`H_Cᵀ H_C`, `H_Aᵀ H_A` are positive definite at every iterate `k` and at every cluster point
`(u, w) ∈ TauCeti.omegaLimitSet (fun k ↦ (v k, v (k + 1)))`, then a uniform coercivity constant
`μ > 0` exists automatically and `v` has finite length and converges to a stationary point. -/
theorem bmdAls_summable_and_tendsto_stationary_of_cluster_posDef
    (T : Tensor3 m p n ℝ) (A₀ : Tensor3 m ℓ n ℝ) (B₀ : Tensor3 m p ℓ ℝ) (C₀ : Tensor3 ℓ p n ℝ)
    (hbdd : Bornology.IsBounded (range fun k ↦ packFactors (bmdAlsIter T A₀ B₀ C₀ k)))
    (hpd_iter : ∀ k, let s := bmdAlsIter T A₀ B₀ C₀ k; let s' := bmdAlsIter T A₀ B₀ C₀ (k + 1)
      ((matOp s.1 s.2.2)ᵀ * matOp s.1 s.2.2).PosDef ∧
      ((matOp (transpose3 s'.2.1) (transpose3 s.1))ᵀ *
        matOp (transpose3 s'.2.1) (transpose3 s.1)).PosDef ∧
      ((matOp (transpose3Sq s'.2.2) (transpose3Sq s'.2.1))ᵀ *
        matOp (transpose3Sq s'.2.2) (transpose3Sq s'.2.1)).PosDef)
    (hpd_cluster : ∀ uw ∈ TauCeti.omegaLimitSet (fun k ↦
        (packFactors (bmdAlsIter T A₀ B₀ C₀ k), packFactors (bmdAlsIter T A₀ B₀ C₀ (k + 1)))),
      let s := unpackFactors uw.1; let s' := unpackFactors uw.2
      ((matOp s.1 s.2.2)ᵀ * matOp s.1 s.2.2).PosDef ∧
      ((matOp (transpose3 s'.2.1) (transpose3 s.1))ᵀ *
        matOp (transpose3 s'.2.1) (transpose3 s.1)).PosDef ∧
      ((matOp (transpose3Sq s'.2.2) (transpose3Sq s'.2.1))ᵀ *
        matOp (transpose3Sq s'.2.2) (transpose3Sq s'.2.1)).PosDef) :
    (∀ k, let s := bmdAlsIter T A₀ B₀ C₀ k; let s' := bmdAlsIter T A₀ B₀ C₀ (k + 1)
      (∃! B : Tensor3 m p ℓ ℝ, ∀ B', bmdObj T s.1 B s.2.2 ≤ bmdObj T s.1 B' s.2.2) ∧
      (∃! C : Tensor3 ℓ p n ℝ, ∀ C', bmdObj T s.1 s'.2.1 C ≤ bmdObj T s.1 s'.2.1 C') ∧
      (∃! A : Tensor3 m ℓ n ℝ, ∀ A', bmdObj T A s'.2.1 s'.2.2 ≤ bmdObj T A' s'.2.1 s'.2.2)) ∧
    Summable (fun k ↦ ‖packFactors (bmdAlsIter T A₀ B₀ C₀ (k + 1)) -
      packFactors (bmdAlsIter T A₀ B₀ C₀ k)‖) ∧
    ∃ vStar : BmdParamSpace m p n ℓ,
      Tendsto (fun k ↦ packFactors (bmdAlsIter T A₀ B₀ C₀ k)) atTop (𝓝 vStar) ∧
        fderiv ℝ (bmdParamObj T) vStar = 0 := by
  let v : ℕ → BmdParamSpace m p n ℓ := fun k ↦ packFactors (bmdAlsIter T A₀ B₀ C₀ k)
  let seq : ℕ → BmdParamSpace m p n ℓ × BmdParamSpace m p n ℓ := fun k ↦ (v k, v (k + 1))
  have hK : IsCompact (closure (range seq)) :=
    ((hbdd.prod hbdd).subset fun _ h ↦ by
      rcases h with ⟨k, rfl⟩; exact ⟨mem_range_self k, mem_range_self (k + 1)⟩).isCompact_closure
  have hpd_K : ∀ uw ∈ closure (range seq), let s := unpackFactors uw.1; let s' := unpackFactors uw.2
      ((matOp s.1 s.2.2)ᵀ * matOp s.1 s.2.2).PosDef ∧
      ((matOp (transpose3 s'.2.1) (transpose3 s.1))ᵀ *
        matOp (transpose3 s'.2.1) (transpose3 s.1)).PosDef ∧
      ((matOp (transpose3Sq s'.2.2) (transpose3Sq s'.2.1))ᵀ *
        matOp (transpose3Sq s'.2.2) (transpose3Sq s'.2.1)).PosDef := fun uw huw ↦ by
    rcases closure_range_subset_range_union_omegaLimitSet seq huw with ⟨k, rfl⟩ | hcl
    · simpa [seq, v] using hpd_iter k
    · exact hpd_cluster uw hcl
  have hcontA := continuous_fst.comp (continuous_unpackFactors (m := m) (p := p) (n := n) (ℓ := ℓ))
  have hcontB := continuous_fst.comp (continuous_snd.comp
    (continuous_unpackFactors (m := m) (p := p) (n := n) (ℓ := ℓ)))
  have hcontC := continuous_snd.comp (continuous_snd.comp
    (continuous_unpackFactors (m := m) (p := p) (n := n) (ℓ := ℓ)))
  have hcont_tr : ∀ {d₁ d₂ d₃ : ℕ} {X : Type} [TopologicalSpace X] (f : X → Tensor3 d₁ d₂ d₃ ℝ),
      Continuous f → Continuous (fun x ↦ transpose3 (f x)) := fun _ hf ↦
    continuous_pi fun j ↦ continuous_pi fun k ↦ continuous_pi fun i ↦
      (continuous_apply k).comp ((continuous_apply j).comp ((continuous_apply i).comp hf))
  have hcont_matOp : ∀ {d₁ d₂ d₃ d₄ : ℕ} {X : Type} [TopologicalSpace X]
      (f : X → Tensor3 d₁ d₂ d₃ ℝ) (g : X → Tensor3 d₂ d₄ d₃ ℝ),
      Continuous f → Continuous g → Continuous (fun x ↦ matOp (f x) (g x)) := fun _ _ hf hg ↦
    continuous_matrix fun r c ↦ by
      simp only [matOp_def, Matrix.of_apply]
      by_cases heq : ((rowMajor3Equiv _ _ _).symm r).1 = ((rowMajor3Equiv _ _ _).symm c).1
      · simp only [heq, ↓reduceIte, matBlock_apply]
        exact (((continuous_apply _).comp ((continuous_apply _).comp
          ((continuous_apply _).comp hf))).mul
          ((continuous_apply _).comp ((continuous_apply _).comp ((continuous_apply _).comp hg))))
      · simp only [heq, ↓reduceIte]; exact continuous_const
  let HB := fun uw : BmdParamSpace m p n ℓ × BmdParamSpace m p n ℓ ↦
    matOp (unpackFactors uw.1).1 (unpackFactors uw.1).2.2
  let HC := fun uw : BmdParamSpace m p n ℓ × BmdParamSpace m p n ℓ ↦
    matOp (transpose3 (unpackFactors uw.2).2.1) (transpose3 (unpackFactors uw.1).1)
  let HA := fun uw : BmdParamSpace m p n ℓ × BmdParamSpace m p n ℓ ↦
    matOp (transpose3Sq (unpackFactors uw.2).2.2) (transpose3Sq (unpackFactors uw.2).2.1)
  obtain ⟨μ₁, hμ₁, hc₁⟩ := exists_uniform_coercive_of_compact_posDef hK HB
    (hcont_matOp _ _ (hcontA.comp continuous_fst) (hcontC.comp continuous_fst))
    (fun uw huw ↦ (hpd_K uw huw).1)
  obtain ⟨μ₂, hμ₂, hc₂⟩ := exists_uniform_coercive_of_compact_posDef hK HC
    (hcont_matOp _ _ (hcont_tr _ (hcontB.comp continuous_snd))
      (hcont_tr _ (hcontA.comp continuous_fst))) (fun uw huw ↦ (hpd_K uw huw).2.1)
  obtain ⟨μ₃, hμ₃, hc₃⟩ := exists_uniform_coercive_of_compact_posDef hK HA
    (hcont_matOp _ _ (hcont_tr _ (hcont_tr _ (hcontC.comp continuous_snd)))
      (hcont_tr _ (hcont_tr _ (hcontB.comp continuous_snd)))) (fun uw huw ↦ (hpd_K uw huw).2.2)
  refine bmdAls_summable_and_tendsto_stationary_of_uniform_coercive T A₀ B₀ C₀ hbdd
    (lt_min hμ₁ (lt_min hμ₂ hμ₃)) (fun k x ↦ ?_) (fun k x ↦ ?_) (fun k x ↦ ?_)
  · simpa [HB, seq, v] using (mul_le_mul_of_nonneg_right (min_le_left μ₁ _) (sq_nonneg _)).trans
      (hc₁ (seq k) (subset_closure (mem_range_self k)) x)
  · simpa [HC, seq, v] using (mul_le_mul_of_nonneg_right
      ((min_le_right μ₁ _).trans (min_le_left μ₂ μ₃)) (sq_nonneg _)).trans
      (hc₂ (seq k) (subset_closure (mem_range_self k)) x)
  · simpa [HA, seq, v] using (mul_le_mul_of_nonneg_right
      ((min_le_right μ₁ _).trans (min_le_right μ₂ μ₃)) (sq_nonneg _)).trans
      (hc₃ (seq k) (subset_closure (mem_range_self k)) x)

private theorem continuous_packFactors :
    Continuous (packFactors : Tensor3 m ℓ n ℝ × Tensor3 m p ℓ ℝ × Tensor3 ℓ p n ℝ →
      BmdParamSpace m p n ℓ) :=
  (EuclideanSpace.equiv (Fin (m * ℓ * n + m * p * ℓ + ℓ * p * n)) ℝ).symm.continuous.comp
    (continuous_pi fun idx ↦ by
      change Continuous (fun s ↦ (packFactors s).ofLp idx)
      rcases h : (bmdParamIdxEquiv m p n ℓ).symm idx with (ia | ib) | ic
      · let q := (rowMajor3Equiv m ℓ n).symm ia
        rw [show (fun s : Tensor3 m ℓ n ℝ × Tensor3 m p ℓ ℝ × Tensor3 ℓ p n ℝ ↦
            (packFactors s).ofLp idx) = fun s ↦ s.1 q.1.1 q.1.2 q.2 by
          ext s; simp [packFactors_def, h, tvec_def, q]]
        exact (continuous_apply _).comp ((continuous_apply _).comp
          ((continuous_apply _).comp continuous_fst))
      · let q := (rowMajor3Equiv m p ℓ).symm ib
        rw [show (fun s : Tensor3 m ℓ n ℝ × Tensor3 m p ℓ ℝ × Tensor3 ℓ p n ℝ ↦
            (packFactors s).ofLp idx) = fun s ↦ s.2.1 q.1.1 q.1.2 q.2 by
          ext s; simp [packFactors_def, h, tvec_def, q]]
        exact (continuous_apply _).comp ((continuous_apply _).comp
          ((continuous_apply _).comp (continuous_fst.comp continuous_snd)))
      · let q := (rowMajor3Equiv ℓ p n).symm ic
        rw [show (fun s : Tensor3 m ℓ n ℝ × Tensor3 m p ℓ ℝ × Tensor3 ℓ p n ℝ ↦
            (packFactors s).ofLp idx) = fun s ↦ s.2.2 q.1.1 q.1.2 q.2 by
          ext s; simp [packFactors_def, h, tvec_def, q]]
        exact (continuous_apply _).comp ((continuous_apply _).comp
          ((continuous_apply _).comp (continuous_snd.comp continuous_snd))))

/-- **Unconditional block-optimality and stationarity of convergent BMD-ALS limits.**
Without any coercivity, rank, or boundedness side hypotheses, whenever the packed unregularized
BMD-ALS sequence `k ↦ packFactors (bmdAlsIter T A₀ B₀ C₀ k)` converges to `vStar`, its unpacked
triple `sStar := unpackFactors vStar` globally minimizes `bmdObj T` with respect to each of the
three factor blocks `A`, `B`, `C` individually and satisfies
`fderiv ℝ (bmdParamObj T) vStar = 0`. -/
theorem fderiv_bmdParamObj_eq_zero_of_tendsto_bmdAlsIter
    (T : Tensor3 m p n ℝ) (A₀ : Tensor3 m ℓ n ℝ) (B₀ : Tensor3 m p ℓ ℝ) (C₀ : Tensor3 ℓ p n ℝ)
    {vStar : BmdParamSpace m p n ℓ}
    (hlim : Tendsto (fun k ↦ packFactors (bmdAlsIter T A₀ B₀ C₀ k)) atTop (𝓝 vStar)) :
    let sStar := unpackFactors vStar
    (∀ A' : Tensor3 m ℓ n ℝ,
      bmdObj T sStar.1 sStar.2.1 sStar.2.2 ≤ bmdObj T A' sStar.2.1 sStar.2.2) ∧
    (∀ B' : Tensor3 m p ℓ ℝ,
      bmdObj T sStar.1 sStar.2.1 sStar.2.2 ≤ bmdObj T sStar.1 B' sStar.2.2) ∧
    (∀ C' : Tensor3 ℓ p n ℝ,
      bmdObj T sStar.1 sStar.2.1 sStar.2.2 ≤ bmdObj T sStar.1 sStar.2.1 C') ∧
    fderiv ℝ (bmdParamObj T) vStar = 0 := by
  let AStar := (unpackFactors vStar).1; let BStar := (unpackFactors vStar).2.1
  let CStar := (unpackFactors vStar).2.2
  have hvStar : packFactors (AStar, BStar, CStar) = vStar := packFactors_unpackFactors vStar
  have hlim1 := (tendsto_add_atTop_iff_nat 1).mpr hlim
  have hcontU := continuous_unpackFactors (m := m) (p := p) (n := n) (ℓ := ℓ)
  have hcontObj : Continuous (fun s : Tensor3 m ℓ n ℝ × Tensor3 m p ℓ ℝ × Tensor3 ℓ p n ℝ ↦
      bmdObj T s.1 s.2.1 s.2.2) := by
    rw [show (fun s : Tensor3 m ℓ n ℝ × Tensor3 m p ℓ ℝ × Tensor3 ℓ p n ℝ ↦
        bmdObj T s.1 s.2.1 s.2.2) = bmdParamObj T ∘ packFactors by ext ⟨A, B, C⟩; simp]
    exact (contDiff_bmdParamObj (ℓ := ℓ) T).continuous.comp continuous_packFactors
  have hA0 : Tendsto (fun k ↦ (bmdAlsIter T A₀ B₀ C₀ k).1) atTop (𝓝 AStar) := by
    simpa [Function.comp_def] using ((continuous_fst.comp hcontU).tendsto vStar).comp hlim
  have hC0 : Tendsto (fun k ↦ (bmdAlsIter T A₀ B₀ C₀ k).2.2) atTop (𝓝 CStar) := by
    simpa [Function.comp_def] using
      ((continuous_snd.comp (continuous_snd.comp hcontU)).tendsto vStar).comp hlim
  have hB1 : Tendsto (fun k ↦ (bmdAlsIter T A₀ B₀ C₀ (k + 1)).2.1) atTop (𝓝 BStar) := by
    simpa [Function.comp_def] using
      ((continuous_fst.comp (continuous_snd.comp hcontU)).tendsto vStar).comp hlim1
  have hC1 : Tendsto (fun k ↦ (bmdAlsIter T A₀ B₀ C₀ (k + 1)).2.2) atTop (𝓝 CStar) := by
    simpa [Function.comp_def] using
      ((continuous_snd.comp (continuous_snd.comp hcontU)).tendsto vStar).comp hlim1
  have hLHS : Tendsto (fun k ↦ let s' := bmdAlsIter T A₀ B₀ C₀ (k + 1)
      bmdObj T s'.1 s'.2.1 s'.2.2) atTop (𝓝 (bmdObj T AStar BStar CStar)) := by
    rw [show (fun k ↦ let s' := bmdAlsIter T A₀ B₀ C₀ (k + 1); bmdObj T s'.1 s'.2.1 s'.2.2) =
        fun k ↦ bmdParamObj T (packFactors (bmdAlsIter T A₀ B₀ C₀ (k + 1))) by
      ext k; exact (bmdParamObj_packFactors T _ _ _).symm,
      ← bmdParamObj_packFactors T AStar BStar CStar, hvStar]
    exact ((contDiff_bmdParamObj (ℓ := ℓ) T).continuous.tendsto vStar).comp hlim1
  have hAmin : ∀ A', bmdObj T AStar BStar CStar ≤ bmdObj T A' BStar CStar := fun A' ↦
    le_of_tendsto_of_tendsto hLHS
      ((hcontObj.tendsto (A', BStar, CStar)).comp
        (tendsto_const_nhds.prodMk_nhds (hB1.prodMk_nhds hC1)))
      (Eventually.of_forall fun k ↦ bmdObj_bmdUpdateA_le T A' _ _)
  have hCmin : ∀ C', bmdObj T AStar BStar CStar ≤ bmdObj T AStar BStar C' := fun C' ↦
    le_of_tendsto_of_tendsto hLHS
      ((hcontObj.tendsto (AStar, BStar, C')).comp
        (hA0.prodMk_nhds (hB1.prodMk_nhds tendsto_const_nhds)))
      (Eventually.of_forall fun k ↦
        (bmdAlsStep_monotonic_chain T (bmdAlsIter T A₀ B₀ C₀ k).1
          (bmdAlsIter T A₀ B₀ C₀ k).2.1 (bmdAlsIter T A₀ B₀ C₀ k).2.2).1.trans
          (bmdObj_bmdUpdateC_le T _ _ C'))
  have hBmin : ∀ B', bmdObj T AStar BStar CStar ≤ bmdObj T AStar B' CStar := fun B' ↦
    le_of_tendsto_of_tendsto hLHS
      ((hcontObj.tendsto (AStar, B', CStar)).comp
        (hA0.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hC0)))
      (Eventually.of_forall fun k ↦
        let hm := bmdAlsStep_monotonic_chain T (bmdAlsIter T A₀ B₀ C₀ k).1
          (bmdAlsIter T A₀ B₀ C₀ k).2.1 (bmdAlsIter T A₀ B₀ C₀ k).2.2
        hm.1.trans (hm.2.1.trans (bmdObj_bmdUpdateB_le T _ B' _)))
  refine ⟨hAmin, hBmin, hCmin, ContinuousLinearMap.ext fun h ↦ ?_⟩
  have h1 := fderiv_bmdParamObj_directional_eq_zero_of_min T vStar
      (embedA m p n ℓ (unpackFactors h).1) fun t ↦ by
    rw [show vStar + t • embedA m p n ℓ (unpackFactors h).1 =
        packFactors (AStar + t • (unpackFactors h).1, BStar, CStar) by
      rw [← hvStar, embedA, ← packFactors_smul, ← packFactors_add]
      exact congrArg packFactors (Prod.ext rfl (Prod.ext (by simp) (by simp))),
      ← hvStar, bmdParamObj_packFactors, bmdParamObj_packFactors]
    exact hAmin _
  have h2 := fderiv_bmdParamObj_directional_eq_zero_of_min T vStar
      (embedB m p n ℓ (unpackFactors h).2.1) fun t ↦ by
    rw [show vStar + t • embedB m p n ℓ (unpackFactors h).2.1 =
        packFactors (AStar, BStar + t • (unpackFactors h).2.1, CStar) by
      rw [← hvStar, embedB, ← packFactors_smul, ← packFactors_add]
      exact congrArg packFactors (Prod.ext (by simp) (Prod.ext rfl (by simp))),
      ← hvStar, bmdParamObj_packFactors, bmdParamObj_packFactors]
    exact hBmin _
  have h3 := fderiv_bmdParamObj_directional_eq_zero_of_min T vStar
      (embedC m p n ℓ (unpackFactors h).2.2) fun t ↦ by
    rw [show vStar + t • embedC m p n ℓ (unpackFactors h).2.2 =
        packFactors (AStar, BStar, CStar + t • (unpackFactors h).2.2) by
      rw [← hvStar, embedC, ← packFactors_smul, ← packFactors_add]
      exact congrArg packFactors (Prod.ext (by simp) (Prod.ext (by simp) rfl)),
      ← hvStar, bmdParamObj_packFactors, bmdParamObj_packFactors]
    exact hCmin _
  conv_lhs => rw [decomp_bmdParamSpace h]
  rw [map_add, map_add, h1, h2, h3, add_zero, add_zero]; rfl

end ParamSpaceAndKL

/-! ### Border-BM-rank-`1` counterexample to unbounded unregularized BMD-ALS convergence -/

section BorderRankCounterexample

private def borderTarget : Tensor3 2 2 2 ℝ :=
  fun i j k ↦ if (i = 0 ∧ j = 0 ∧ k = 0) ∨ (i = 1 ∧ j = 1 ∧ k = 1) then 0 else 1
private theorem transpose3_borderTarget : transpose3 borderTarget = borderTarget := by
  ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
private theorem transpose3Sq_borderTarget : transpose3Sq borderTarget = borderTarget := by
  ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

private theorem posDef_matOp_of_pos {A : Tensor3 2 1 2 ℝ} {C : Tensor3 1 2 2 ℝ}
    (hA : ∀ i t k, 0 < A i t k) (hC : ∀ t j k, 0 < C t j k) :
    ((matOp A C)ᵀ * matOp A C).PosDef := by
  have hinj : Function.Injective (matOp A C).mulVec := fun u v huv ↦ by
    let Bx := tfold 2 2 1 (u - v)
    have h0 : bmdObj 0 A Bx C = 0 := by
      have hvec := bmdObj_eq_matOp_B (0 : Tensor3 2 2 2 ℝ) A Bx C
      rw [tvec_tfold, tvec_zero, zero_sub, Matrix.mulVec_sub, huv, sub_self] at hvec
      simpa using hvec
    have hbmp : bmp A Bx C = 0 := (bmdObj_eq_zero_iff.mp h0).symm
    have hBx : Bx = 0 := by
      ext i j t; rw [Subsingleton.elim t 0]
      have hijk := congr_fun (congr_fun (congr_fun hbmp i) j) 0
      simp only [bmp_apply, Fin.sum_univ_one, Pi.zero_apply] at hijk
      rcases mul_eq_zero.mp hijk with hab | hc0
      · exact (mul_eq_zero.mp hab).elim (fun ha0 ↦ False.elim ((hA i 0 0).ne' ha0)) id
      · exact False.elim ((hC 0 j 0).ne' hc0)
    exact sub_eq_zero.mp (by rw [← tvec_tfold (u - v)]; change tvec Bx = 0; rw [hBx, tvec_zero])
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
    Matrix.PosDef.one.conjTranspose_mul_mul_same hinj

private theorem pos_bmdUpdateB_borderTarget {A : Tensor3 2 1 2 ℝ} {C : Tensor3 1 2 2 ℝ}
    (hA : ∀ i t k, 0 < A i t k) (hC : ∀ t j k, 0 < C t j k) :
    ∀ (i j : Fin 2) (t : Fin 1), 0 < bmdUpdateB borderTarget A C i j t := by
  intro i j t; rw [Subsingleton.elim t 0]
  have hnorm := Matrix.isLeastSquaresSol_iff_normal_mulVec.mp
    (isLeastSquaresSol_matBlock_bmdUpdateB borderTarget A C i j)
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at hnorm
  have h0 := congr_fun hnorm 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.transpose_apply, matBlock_apply, tubeVec_apply] at h0
  change (A i 0 0 * C 0 j 0 * (A i 0 0 * C 0 j 0) +
      A i 0 1 * C 0 j 1 * (A i 0 1 * C 0 j 1)) * bmdUpdateB borderTarget A C i j 0 =
    A i 0 0 * C 0 j 0 * borderTarget i j 0 + A i 0 1 * C 0 j 1 * borderTarget i j 1 at h0
  have hu0 := mul_pos (hA i 0 0) (hC 0 j 0); have hu1 := mul_pos (hA i 0 1) (hC 0 j 1)
  have hrhs : 0 < A i 0 0 * C 0 j 0 * borderTarget i j 0 +
      A i 0 1 * C 0 j 1 * borderTarget i j 1 := by
    fin_cases i <;> fin_cases j <;> dsimp [borderTarget] at hu0 hu1 ⊢ <;> norm_num <;> positivity
  rw [← h0] at hrhs; exact pos_of_mul_pos_right hrhs (by positivity)

private theorem hasDerivAt_diag_six (c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((1 + 2 * t) ^ 3 * c) ^ 2) (12 * c ^ 2) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t) 2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add 1
  exact (((h1.pow 3).mul_const c).pow 2).congr_deriv (by simp; ring)
private theorem hasDerivAt_off_cubic (m : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 - (1 + 2 * t) * (1 - t) * (1 - t) * m) ^ 2) 0 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t) 2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add 1
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
  exact ((((h1.mul h2).mul h2).mul_const m).const_sub 1 |>.pow 2).congr_deriv (by norm_num)

private theorem one_le_bmdParamObj_borderTarget_of_fderiv_eq_zero
    {vStar : BmdParamSpace 2 2 2 1} (hf : fderiv ℝ (bmdParamObj borderTarget) vStar = 0) :
    1 ≤ bmdParamObj borderTarget vStar := by
  let A := (unpackFactors vStar).1; let B := (unpackFactors vStar).2.1
  let C := (unpackFactors vStar).2.2
  have hv : packFactors (A, B, C) = vStar := packFactors_unpackFactors vStar
  let dA : Tensor3 2 1 2 ℝ := fun i t k ↦ (if i = k then 2 else -1) * A i t k
  let dB : Tensor3 2 2 1 ℝ := fun i j t ↦ (if i = j then 2 else -1) * B i j t
  let dC : Tensor3 1 2 2 ℝ := fun t j k ↦ (if j = k then 2 else -1) * C t j k
  let d : BmdParamSpace 2 2 2 1 := packFactors (dA, dB, dC)
  let φ : ℝ → ℝ := fun t ↦ bmdParamObj borderTarget (vStar + t • d)
  have hφ0 : HasDerivAt φ 0 0 := by
    have hray : HasDerivAt (fun t : ℝ ↦ vStar + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add vStar
    have hfd : HasFDerivAt (bmdParamObj (ℓ := 1) borderTarget)
        (fderiv ℝ (bmdParamObj (ℓ := 1) borderTarget) vStar) (vStar + (0 : ℝ) • d) := by
      simpa using
        ((contDiff_bmdParamObj (ℓ := 1) borderTarget).differentiable (by decide) vStar).hasFDerivAt
    simpa [φ, Function.comp_def, hf] using hfd.comp_hasDerivAt 0 hray
  have hφ_eq : φ = fun t : ℝ ↦
      (((1 + 2 * t) ^ 3 * (A 0 0 0 * B 0 0 0 * C 0 0 0)) ^ 2 +
       ((1 + 2 * t) ^ 3 * (A 1 0 1 * B 1 1 0 * C 0 1 1)) ^ 2) +
      (((1 - (1 + 2 * t) * (1 - t) * (1 - t) * (A 0 0 1 * B 0 0 0 * C 0 0 1)) ^ 2 +
        (1 - (1 + 2 * t) * (1 - t) * (1 - t) * (A 0 0 0 * B 0 1 0 * C 0 1 0)) ^ 2) +
       (((1 - (1 + 2 * t) * (1 - t) * (1 - t) * (A 0 0 1 * B 0 1 0 * C 0 1 1)) ^ 2 +
         (1 - (1 + 2 * t) * (1 - t) * (1 - t) * (A 1 0 0 * B 1 0 0 * C 0 0 0)) ^ 2) +
        ((1 - (1 + 2 * t) * (1 - t) * (1 - t) * (A 1 0 1 * B 1 0 0 * C 0 0 1)) ^ 2 +
         (1 - (1 + 2 * t) * (1 - t) * (1 - t) * (A 1 0 0 * B 1 1 0 * C 0 1 0)) ^ 2))) := by
    ext t; dsimp only [φ]
    rw [show vStar + t • d = packFactors (A + t • dA, B + t • dB, C + t • dC) by
      rw [← hv]; dsimp [d]; rw [← packFactors_smul, ← packFactors_add]; rfl,
      bmdParamObj_packFactors, bmdObj_def, frobNormSq3_def]
    simp only [Fin.sum_univ_two, Fin.isValue, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, bmp_apply, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, borderTarget, dA, dB, dC,
      one_ne_zero, zero_ne_one, and_self, and_false, false_and, or_false, false_or, ↓reduceIte]
    ring
  have hφ_deriv : HasDerivAt φ
      (12 * (A 0 0 0 * B 0 0 0 * C 0 0 0) ^ 2 + 12 * (A 1 0 1 * B 1 1 0 * C 0 1 1) ^ 2) 0 := by
    rw [hφ_eq]
    exact (((hasDerivAt_diag_six _).fun_add (hasDerivAt_diag_six _)).fun_add
      (((hasDerivAt_off_cubic _).fun_add (hasDerivAt_off_cubic _)).fun_add
        (((hasDerivAt_off_cubic _).fun_add (hasDerivAt_off_cubic _)).fun_add
          ((hasDerivAt_off_cubic _).fun_add (hasDerivAt_off_cubic _))))).congr_deriv (by ring)
  have hzero := hφ_deriv.unique hφ0
  have hprod0 : A 0 0 0 * B 0 0 0 * C 0 0 0 = 0 := sq_eq_zero_iff.mp <|
    le_antisymm (by linarith [sq_nonneg (A 1 0 1 * B 1 1 0 * C 0 1 1)]) (sq_nonneg _)
  rw [← hv, bmdParamObj_packFactors, bmdObj_def, frobNormSq3_def]
  have hsingle : ∀ i₀ j₀ k₀ : Fin 2, ‖(borderTarget - bmp A B C) i₀ j₀ k₀‖ ^ 2 ≤
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ‖(borderTarget - bmp A B C) i j k‖ ^ 2 := by
    intro i₀ j₀ k₀
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun i ↦ ∑ j : Fin 2, ∑ k : Fin 2, ‖(borderTarget - bmp A B C) i j k‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i₀))
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun j ↦ ∑ k : Fin 2, ‖(borderTarget - bmp A B C) i₀ j k‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀))
    exact Finset.single_le_sum (f := fun k ↦ ‖(borderTarget - bmp A B C) i₀ j₀ k‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k₀)
  rcases mul_eq_zero.mp hprod0 with hab | hc0
  · rcases mul_eq_zero.mp hab with ha0 | hb0
    · refine le_trans ?_ (hsingle 0 1 0); simp [borderTarget, bmp_apply, ha0]
    · refine le_trans ?_ (hsingle 0 0 1); simp [borderTarget, bmp_apply, hb0]
  · refine le_trans ?_ (hsingle 1 0 0); simp [borderTarget, bmp_apply, hc0]

/-- **Border-BM-rank-`1` counterexample to unbounded unregularized BMD-ALS convergence.**
There exist a nonzero `2 × 2 × 2` target tensor `T` and initial rank-`1` factors `(A₀, B₀, C₀)`
such that at every iteration `k : ℕ`, all three block normal matrices `H_Bᵀ H_B`, `H_Cᵀ H_C`,
`H_Aᵀ H_A` are symmetric positive definite (hence every block subproblem has a unique global
minimizer), yet the packed unregularized BMD-ALS factor sequence
`k ↦ packFactors (bmdAlsIter T A₀ B₀ C₀ k)` does not converge to any point in
`BmdParamSpace 2 2 2 1`. -/
theorem not_exists_tendsto_bmdAlsIter_of_forall_posDef :
    ∃ (T : Tensor3 2 2 2 ℝ) (A₀ : Tensor3 2 1 2 ℝ) (B₀ : Tensor3 2 2 1 ℝ) (C₀ : Tensor3 1 2 2 ℝ),
      T ≠ 0 ∧
      (∀ k : ℕ, let s := bmdAlsIter T A₀ B₀ C₀ k; let s' := bmdAlsIter T A₀ B₀ C₀ (k + 1)
        ((matOp s.1 s.2.2)ᵀ * matOp s.1 s.2.2).PosDef ∧
        ((matOp (transpose3 s'.2.1) (transpose3 s.1))ᵀ *
          matOp (transpose3 s'.2.1) (transpose3 s.1)).PosDef ∧
        ((matOp (transpose3Sq s'.2.2) (transpose3Sq s'.2.1))ᵀ *
          matOp (transpose3Sq s'.2.2) (transpose3Sq s'.2.1)).PosDef) ∧
      ¬ ∃ vStar : BmdParamSpace 2 2 2 1,
        Tendsto (fun k ↦ packFactors (bmdAlsIter T A₀ B₀ C₀ k)) atTop (𝓝 vStar) := by
  let A₀ : Tensor3 2 1 2 ℝ := fun i _ k ↦ if i = k then 1 / 4 else 2
  let B₀ : Tensor3 2 2 1 ℝ := fun i j _ ↦ if i = j then 1 / 4 else 2
  let C₀ : Tensor3 1 2 2 ℝ := fun _ j k ↦ if j = k then 1 / 4 else 2
  have hT_ne : borderTarget ≠ 0 := fun h0 ↦ by
    have h := congr_fun (congr_fun (congr_fun h0 0) 0) 1; simp [borderTarget] at h
  have hpos_tr : ∀ {d₁ d₂ d₃ : ℕ} {X : Tensor3 d₁ d₂ d₃ ℝ},
      (∀ i j k, 0 < X i j k) → ∀ j k i, 0 < transpose3 X j k i := fun h j k i ↦ h i j k
  have hpos_tr2 : ∀ {d₁ d₂ d₃ : ℕ} {X : Tensor3 d₁ d₂ d₃ ℝ},
      (∀ i j k, 0 < X i j k) → ∀ k i j, 0 < transpose3Sq X k i j := fun h k i j ↦ h i j k
  have hpos_iter : ∀ k : ℕ, let s := bmdAlsIter borderTarget A₀ B₀ C₀ k
      (∀ i t r, 0 < s.1 i t r) ∧ (∀ i j t, 0 < s.2.1 i j t) ∧ (∀ t j r, 0 < s.2.2 t j r) := by
    intro k; induction k with
    | zero =>
      dsimp only [bmdAlsIter_zero, A₀, B₀, C₀]
      exact ⟨fun _ _ _ ↦ by split_ifs <;> norm_num, fun _ _ _ ↦ by split_ifs <;> norm_num,
        fun _ _ _ ↦ by split_ifs <;> norm_num⟩
    | succ k ih =>
      set s := bmdAlsIter borderTarget A₀ B₀ C₀ k
      have hB' := pos_bmdUpdateB_borderTarget ih.1 ih.2.2
      have hC' : ∀ t j r, 0 < bmdUpdateC borderTarget s.1 (bmdUpdateB borderTarget s.1 s.2.2)
          t j r := fun t j r ↦ by
        rw [bmdUpdateC_def, transpose3_borderTarget, transpose3Sq_apply]
        exact pos_bmdUpdateB_borderTarget (hpos_tr hB') (hpos_tr ih.1) j r t
      have hA' : ∀ i t r, 0 < bmdUpdateA borderTarget (bmdUpdateB borderTarget s.1 s.2.2)
          (bmdUpdateC borderTarget s.1 (bmdUpdateB borderTarget s.1 s.2.2)) i t r := fun i t r ↦ by
        rw [bmdUpdateA_def, transpose3Sq_borderTarget, transpose3_apply]
        exact pos_bmdUpdateB_borderTarget (hpos_tr2 hC') (hpos_tr2 hB') r i t
      exact ⟨hA', hB', hC'⟩
  have hinit_cost : bmdObj borderTarget A₀ B₀ C₀ = 1 / 2048 := by
    rw [bmdObj_def, frobNormSq3_def]
    simp only [Fin.sum_univ_two, Fin.isValue, Pi.sub_apply, bmp_apply, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs, borderTarget, A₀, B₀, C₀, one_ne_zero, zero_ne_one, and_self,
      and_false, false_and, or_false, false_or, ↓reduceIte]; norm_num
  refine ⟨borderTarget, A₀, B₀, C₀, hT_ne, fun k ↦ ⟨posDef_matOp_of_pos (hpos_iter k).1
    (hpos_iter k).2.2, posDef_matOp_of_pos (hpos_tr (hpos_iter (k + 1)).2.1)
    (hpos_tr (hpos_iter k).1), posDef_matOp_of_pos (hpos_tr2 (hpos_iter (k + 1)).2.2)
    (hpos_tr2 (hpos_iter (k + 1)).2.1)⟩, ?_⟩
  rintro ⟨vStar, hlim⟩
  have hge1 := one_le_bmdParamObj_borderTarget_of_fderiv_eq_zero
    (fderiv_bmdParamObj_eq_zero_of_tendsto_bmdAlsIter borderTarget A₀ B₀ C₀ hlim).2.2.2
  have hle_init : bmdParamObj borderTarget vStar ≤ 1 / 2048 :=
    le_of_tendsto (((contDiff_bmdParamObj (ℓ := 1) borderTarget).continuous.tendsto vStar).comp
      hlim) (Eventually.of_forall fun k ↦ by
        have hant := antitone_bmdObj_bmdAlsIter borderTarget A₀ B₀ C₀ (Nat.zero_le k)
        dsimp only at hant; rw [bmdAlsIter_zero, hinit_cost] at hant
        exact (bmdParamObj_packFactors borderTarget _ _ _).trans_le hant)
  exact not_lt_of_ge (hge1.trans hle_init) (by norm_num)

end BorderRankCounterexample

end Papers.arxiv_2306_09201

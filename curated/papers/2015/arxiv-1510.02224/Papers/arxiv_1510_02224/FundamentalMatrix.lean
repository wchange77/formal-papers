module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kit Ian Kou, Yong-Hui Xia, "Linear
   Quaternion Differential Equations: Basic Theory and Fundamental Results", arXiv:1510.02224,
   https://arxiv.org/abs/1510.02224. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1510_02224.QuaternionPreliminaries
public import Papers.arxiv_1510_02224.QuaternionicSpectralTheory
public import Papers.arxiv_1510_02224.WronskianAndSolutionModule

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fundamental Matrices and Solution Algorithms for Linear QDEs

This module formalizes, under standard Lean axioms, the fundamental matrix theory, general and
initial-value solution representations, commuting nonautonomous diagonal integration,
constant-matrix exponential algorithms, right-eigenmode fundamental matrices, and concrete worked
examples for two-dimensional homogeneous linear quaternion differential equations (QDEs) over
`ℍ[ℝ]`.

## Main declarations

- `matCol`, `IsQDESolutionMatrixOn`, `IsQDESolutionMatrix`, `IsFundamentalMatrixOn`,
  `IsFundamentalMatrix`, `IsNormalFundamentalMatrixOn`, `IsNormalFundamentalMatrix`: column-matrix
  predicates, matrix-ODE equivalence (`M'(t) = A(t) M(t)`), right-multiplication closure, and
  non-uniqueness witnesses.
- `isFundamentalMatrixOn_iff_forall_quatDDet_ne_zero`,
  `isFundamentalMatrixOn_iff_exists_quatDDet_ne_zero`,
  `quatDDet_ne_zero_of_isQDESolutionMatrixOn`, `isUnit_of_isFundamentalMatrixOn`: Study double
  determinant criteria and propagation along order-connected intervals.
- `existsUnique_eq_mulVec_of_isFundamentalMatrixOn`,
  `eqOn_mul_ringInverse_mulVec_of_isFundamentalMatrixOn`,
  `isNormalFundamentalMatrixOn_mul_ringInverse`, `IsFundamentalMatrixOn.mul_const_of_isUnit`,
  `existsUnique_units_mul_eq_of_isFundamentalMatrixOn`, `exists_normalFundamentalMatrixOn`,
  `existsUnique_normalFundamentalMatrix`: general solution `x(t) = M(t) q`, IVP formula
  `x(t) = M(t) M(t₀)⁻¹ x₀`, `GL₂(ℍ)` transition action, and normal fundamental matrix existence.
- `isFundamentalMatrix_exp_smul`, `isNormalFundamentalMatrix_exp_sub_smul`,
  `eq_exp_sub_smul_mulVec_of_isLinearQDESol`, `exists_constQDE_ivp_ne_exp_sub_wrong_shift`:
  autonomous `exp(t A)`, IVP `exp((t - t₀) A) x₀`, and wrong-shift counterexample.
- `diagIntegralFundMatrix`, `isNormalFundamentalMatrixOn_diagIntegralFundMatrix`,
  `eqOn_diagIntegralFundMatrix_mulVec`: commuting nonautonomous diagonal fundamental matrix.
- `ex1Coeff`, `ex1FundMatrix`, `isFundamentalMatrix_ex1FundMatrix`, `ex2Coeff`, `ex2FundMatrix`,
  `isFundamentalMatrix_ex2FundMatrix`, `isFundamentalMatrix_rightEigenpairs_of_linearIndependent`,
  `isFundamentalMatrix_rightEigenpairs_of_not_isQuatSimilar`, `ex3Coeff`, `ex3Eigvec₁`,
  `ex3Eigvec₁_def`, `ex3Eigvec₂`, `ex3Eigvec₂_def`, `ex3FundMatrix`,
  `isFundamentalMatrix_ex3FundMatrix`: diagonal/Jordan exponential algorithms, right-eigenmode
  fundamental matrices, Examples 1-3, and non-vacuity witnesses.

## Source correspondence

- `QDE1-2017-9-1-PRE.tex`, Section 5 (`lines 1810-2089`):
  - Definition 5.7 (`1810-1823`), Remark 5.8 (`1825-1830`, `1976`), Theorem 5.9 (`1835-1844`),
    Theorem 5.10 (`1848-1850`), Example 1 (`1854-1965`), Corollaries 5.11–5.12 (`1969-2012`),
    Theorem 5.13 (`2023-2043`), Theorem 5.14 (`2069-2089`).
- `QDE1-2017-9-1-PRE.tex`, Section 6 (`lines 2092-2719`):
  - Theorems 6.1–6.2 & Example 2 (`2103-2329`), Theorem 6.5 & Corollary 6.7 (`2481-2511`),
    Example 3 (`2538-2717`).

## Formalization notes

See `README.md` (`## Formalization Notes`) for the full list of Section 5–6 statement
discrepancies and typographical notes, including:
- Definition 5.7 (`line 1813`), Example 1 (`line 1856`), and Example 3 (`line 2711`) write
  `M(t) = (x_1(t), x_2(t))^T` (or `(\phi_1(t), \phi_2(t))^T`) for the column matrix
  `[x₁(t) x₂(t)]` (`colPairMatrix`), whereas lines 1815-1820, 2484, and 2638 display the
  intended column-matrix orientation.
- Corollary 5.11 (`line 1969`, `arXiv:1510.02224`) cites Eq. (5.5) twice in place of Eq. (3.1),
  while its proof (`lines 1972-1985`) applies to the general linear system Eq. (3.1); formalized
  for general `A(t)`.
- Theorem 5.13 (`line 2030`, `arXiv:1510.02224`) writes the IVP solution for `x(t₀) = x⁰` as
  `x(t) = \exp\{A(t - s)\} x⁰` with an undefined shift `s` in place of `t₀`. For `A = 1`,
  `t₀ = 0`, `x₀ = ![1, 0]`, and `s = 1`, `exp((0 - 1) • 1) *ᵥ x₀ ≠ x₀` at `t = 0`
  (`exists_constQDE_ivp_ne_exp_sub_wrong_shift`); the corrected formula with `t - t₀` is proved in
  `eq_exp_sub_smul_mulVec_of_isLinearQDESol`.
- Minor typographical slips in Section 6: Theorem 6.5 (`line 2482`) prints `$q_1$ and $q_1$` for
  `$q_1$ and $q_2$`, and Example 3 (`line 2645`) cites Theorem 6.1 in place of Theorem 6.5.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Real Set Topology
open scoped Quaternion Matrix

namespace Papers.arxiv_1510_02224

/-! ### 1. Matrix Columns, Solution / Fundamental Matrices, and Non-Uniqueness -/

/-- The `j`-th column `fun i ↦ M i j` of a `2 × 2` quaternionic matrix `M`. -/
def matCol (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (j : Fin 2) : Fin 2 → ℍ[ℝ] := fun i ↦ M i j
theorem matCol_def (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (j : Fin 2) :
    matCol M j = fun i ↦ M i j := rfl
@[simp, grind =] theorem matCol_apply (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (j i : Fin 2) :
    matCol M j i = M i j := rfl

@[simp] theorem colPairMatrix_matCol (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    colPairMatrix (matCol M 0) (matCol M 1) = M :=
  Matrix.ext fun _ j ↦ by fin_cases j <;> rfl
@[simp] theorem matCol_colPairMatrix_zero (x₁ x₂ : Fin 2 → ℍ[ℝ]) :
    matCol (colPairMatrix x₁ x₂) 0 = x₁ := rfl
@[simp] theorem matCol_colPairMatrix_one (x₁ x₂ : Fin 2 → ℍ[ℝ]) :
    matCol (colPairMatrix x₁ x₂) 1 = x₂ := rfl

theorem matCol_mul (M Q : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (j : Fin 2) :
    matCol (M * Q) j = M *ᵥ matCol Q j := by
  funext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem matCol_mul_eq (M Q : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (j : Fin 2) :
    matCol (M * Q) j = fun i ↦ matCol M 0 i * Q 0 j + matCol M 1 i * Q 1 j := by
  funext i; simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem mulVec_eq_matCol_sum (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (q : Fin 2 → ℍ[ℝ]) :
    M *ᵥ q = fun i ↦ matCol M 0 i * q 0 + matCol M 1 i * q 1 := by
  funext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp] theorem matCol_neg (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (j : Fin 2) :
    matCol (-M) j = -matCol M j := rfl

/-- A matrix curve `M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]` is a **solution matrix** of
`x'(t) = A(t) x(t)` on `I` when both of its columns satisfy `IsLinearQDESolOn A I`. -/
def IsQDESolutionMatrixOn (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (I : Set ℝ)
    (M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : Prop :=
  ∀ j : Fin 2, IsLinearQDESolOn A I (fun t ↦ matCol (M t) j)

theorem isQDESolutionMatrixOn_def (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (I : Set ℝ)
    (M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsQDESolutionMatrixOn A I M =
      ∀ j : Fin 2, IsLinearQDESolOn A I (fun t ↦ matCol (M t) j) := rfl

@[grind =] theorem isQDESolutionMatrixOn_iff (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (I : Set ℝ)
    (M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsQDESolutionMatrixOn A I M ↔
      ∀ j : Fin 2, IsLinearQDESolOn A I (fun t ↦ matCol (M t) j) := Iff.rfl

theorem isQDESolutionMatrixOn_iff_cols (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (I : Set ℝ)
    (M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsQDESolutionMatrixOn A I M ↔
      IsLinearQDESolOn A I (fun t ↦ matCol (M t) 0) ∧
        IsLinearQDESolOn A I (fun t ↦ matCol (M t) 1) := by
  rw [isQDESolutionMatrixOn_iff, Fin.forall_fin_two]

@[simp] theorem isQDESolutionMatrixOn_colPairMatrix (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    (I : Set ℝ) (x₁ x₂ : ℝ → Fin 2 → ℍ[ℝ]) :
    IsQDESolutionMatrixOn A I (fun t ↦ colPairMatrix (x₁ t) (x₂ t)) ↔
      IsLinearQDESolOn A I x₁ ∧ IsLinearQDESolOn A I x₂ := by
  rw [isQDESolutionMatrixOn_iff_cols]
  simp only [matCol_colPairMatrix_zero, matCol_colPairMatrix_one]

/-- A matrix curve `M` is a **global solution matrix** of `x'(t) = A(t) x(t)` on `ℝ` when both of
its columns satisfy `IsLinearQDESol A`. -/
def IsQDESolutionMatrix (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    (M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : Prop :=
  ∀ j : Fin 2, IsLinearQDESol A (fun t ↦ matCol (M t) j)

theorem isQDESolutionMatrix_def (A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsQDESolutionMatrix A M = ∀ j : Fin 2, IsLinearQDESol A (fun t ↦ matCol (M t) j) := rfl
@[grind =] theorem isQDESolutionMatrix_iff (A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsQDESolutionMatrix A M ↔ ∀ j : Fin 2, IsLinearQDESol A (fun t ↦ matCol (M t) j) := Iff.rfl

theorem isQDESolutionMatrix_iff_cols (A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsQDESolutionMatrix A M ↔
      IsLinearQDESol A (fun t ↦ matCol (M t) 0) ∧
        IsLinearQDESol A (fun t ↦ matCol (M t) 1) := by
  rw [isQDESolutionMatrix_iff, Fin.forall_fin_two]

@[simp] theorem isQDESolutionMatrix_colPairMatrix (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    (x₁ x₂ : ℝ → Fin 2 → ℍ[ℝ]) :
    IsQDESolutionMatrix A (fun t ↦ colPairMatrix (x₁ t) (x₂ t)) ↔
      IsLinearQDESol A x₁ ∧ IsLinearQDESol A x₂ := by
  rw [isQDESolutionMatrix_iff_cols]
  simp only [matCol_colPairMatrix_zero, matCol_colPairMatrix_one]

theorem IsQDESolutionMatrix.isQDESolutionMatrixOn {A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hM : IsQDESolutionMatrix A M) (I : Set ℝ) : IsQDESolutionMatrixOn A I M :=
  fun j ↦ (hM j).isLinearQDESolOn I

@[simp] theorem isQDESolutionMatrixOn_univ_iff (A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsQDESolutionMatrixOn A Set.univ M ↔ IsQDESolutionMatrix A M := by
  simp only [isQDESolutionMatrixOn_iff, isQDESolutionMatrix_iff, isLinearQDESolOn_univ_iff]

theorem IsQDESolutionMatrixOn.mono {A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} {S I : Set ℝ}
    (hSI : S ⊆ I) (hM : IsQDESolutionMatrixOn A I M) : IsQDESolutionMatrixOn A S M :=
  fun j t ht ↦ (hM j t (hSI ht)).mono hSI

/-- A matrix curve `M` is a **fundamental matrix** of `x'(t) = A(t) x(t)` on `I` when it is a
solution matrix on `I` whose two columns are right linearly independent on `I`. -/
def IsFundamentalMatrixOn (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (I : Set ℝ)
    (M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : Prop :=
  IsQDESolutionMatrixOn A I M ∧
    AreRightLinearlyIndependentOn I (fun t ↦ matCol (M t) 0) (fun t ↦ matCol (M t) 1)

theorem isFundamentalMatrixOn_def (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (I : Set ℝ)
    (M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsFundamentalMatrixOn A I M = (IsQDESolutionMatrixOn A I M ∧
      AreRightLinearlyIndependentOn I (fun t ↦ matCol (M t) 0) (fun t ↦ matCol (M t) 1)) := rfl

@[grind =] theorem isFundamentalMatrixOn_iff (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (I : Set ℝ)
    (M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsFundamentalMatrixOn A I M ↔ IsQDESolutionMatrixOn A I M ∧
      AreRightLinearlyIndependentOn I (fun t ↦ matCol (M t) 0) (fun t ↦ matCol (M t) 1) := Iff.rfl

@[simp] theorem isFundamentalMatrixOn_colPairMatrix (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    (I : Set ℝ) (x₁ x₂ : ℝ → Fin 2 → ℍ[ℝ]) :
    IsFundamentalMatrixOn A I (fun t ↦ colPairMatrix (x₁ t) (x₂ t)) ↔
      IsLinearQDESolOn A I x₁ ∧ IsLinearQDESolOn A I x₂ ∧
        AreRightLinearlyIndependentOn I x₁ x₂ := by
  rw [isFundamentalMatrixOn_iff, isQDESolutionMatrixOn_colPairMatrix, and_assoc]; rfl

/-- A matrix curve `M` is a **global fundamental matrix** of `x'(t) = A(t) x(t)` on `ℝ` when it is
a global solution matrix whose columns are right linearly independent on `ℝ`. -/
def IsFundamentalMatrix (A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : Prop :=
  IsQDESolutionMatrix A M ∧
    AreRightLinearlyIndependentOn Set.univ (fun t ↦ matCol (M t) 0) (fun t ↦ matCol (M t) 1)

theorem isFundamentalMatrix_def (A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsFundamentalMatrix A M = (IsQDESolutionMatrix A M ∧
      AreRightLinearlyIndependentOn Set.univ
        (fun t ↦ matCol (M t) 0) (fun t ↦ matCol (M t) 1)) := rfl

@[grind =] theorem isFundamentalMatrix_iff (A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsFundamentalMatrix A M ↔ IsQDESolutionMatrix A M ∧
      AreRightLinearlyIndependentOn Set.univ
        (fun t ↦ matCol (M t) 0) (fun t ↦ matCol (M t) 1) := Iff.rfl

@[simp] theorem isFundamentalMatrix_colPairMatrix (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    (x₁ x₂ : ℝ → Fin 2 → ℍ[ℝ]) :
    IsFundamentalMatrix A (fun t ↦ colPairMatrix (x₁ t) (x₂ t)) ↔
      IsLinearQDESol A x₁ ∧ IsLinearQDESol A x₂ ∧ AreRightLinearlyIndependentOn Set.univ x₁ x₂ := by
  rw [isFundamentalMatrix_iff, isQDESolutionMatrix_colPairMatrix, and_assoc]; rfl

@[simp] theorem isFundamentalMatrixOn_univ_iff (A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsFundamentalMatrixOn A Set.univ M ↔ IsFundamentalMatrix A M := by
  simp only [isFundamentalMatrixOn_iff, isFundamentalMatrix_iff, isQDESolutionMatrixOn_univ_iff]

theorem IsFundamentalMatrix.isFundamentalMatrixOn {A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hM : IsFundamentalMatrix A M) : IsFundamentalMatrixOn A Set.univ M :=
  (isFundamentalMatrixOn_univ_iff A M).mpr hM

/-- A matrix curve `M` is a **normal fundamental matrix** at `t₀ ∈ I` if it is a fundamental matrix
on `I` satisfying `M t₀ = 1`. -/
def IsNormalFundamentalMatrixOn (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (I : Set ℝ) (t₀ : ℝ)
    (M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : Prop :=
  IsFundamentalMatrixOn A I M ∧ t₀ ∈ I ∧ M t₀ = 1

theorem isNormalFundamentalMatrixOn_def (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (I : Set ℝ)
    (t₀ : ℝ) (M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsNormalFundamentalMatrixOn A I t₀ M = (IsFundamentalMatrixOn A I M ∧ t₀ ∈ I ∧ M t₀ = 1) :=
  rfl
@[grind =] theorem isNormalFundamentalMatrixOn_iff (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    (I : Set ℝ) (t₀ : ℝ) (M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsNormalFundamentalMatrixOn A I t₀ M ↔ IsFundamentalMatrixOn A I M ∧ t₀ ∈ I ∧ M t₀ = 1 :=
  Iff.rfl

/-- A matrix curve `M` is a **global normal fundamental matrix** at `t₀` if it is a global
fundamental matrix satisfying `M t₀ = 1`. -/
def IsNormalFundamentalMatrix (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (t₀ : ℝ)
    (M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : Prop :=
  IsFundamentalMatrix A M ∧ M t₀ = 1

theorem isNormalFundamentalMatrix_def (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (t₀ : ℝ)
    (M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsNormalFundamentalMatrix A t₀ M = (IsFundamentalMatrix A M ∧ M t₀ = 1) := rfl
@[grind =] theorem isNormalFundamentalMatrix_iff (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (t₀ : ℝ)
    (M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsNormalFundamentalMatrix A t₀ M ↔ IsFundamentalMatrix A M ∧ M t₀ = 1 := Iff.rfl

@[simp] theorem isNormalFundamentalMatrixOn_univ_iff (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    (t₀ : ℝ) (M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsNormalFundamentalMatrixOn A Set.univ t₀ M ↔ IsNormalFundamentalMatrix A t₀ M := by
  simp only [isNormalFundamentalMatrixOn_iff, isNormalFundamentalMatrix_iff,
    isFundamentalMatrixOn_univ_iff, Set.mem_univ, true_and]

theorem IsNormalFundamentalMatrix.isNormalFundamentalMatrixOn
    {A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} {t₀ : ℝ} (hM : IsNormalFundamentalMatrix A t₀ M) :
    IsNormalFundamentalMatrixOn A Set.univ t₀ M :=
  (isNormalFundamentalMatrixOn_univ_iff A t₀ M).mpr hM

theorem quatWronskian_matCol_eq_quatDDet (M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (t : ℝ) :
    quatWronskian (fun s ↦ matCol (M s) 0) (fun s ↦ matCol (M s) 1) t = quatDDet (M t) := by
  rw [quatWronskian_apply, colPairMatrix_matCol]

/-- Matrix-ODE equivalence: `M` is a solution matrix of `x'(t) = A(t) x(t)` on `I` if and only
if `M'(t) = A(t) M(t)` within `I` at every `t ∈ I`. -/
theorem isQDESolutionMatrixOn_iff_hasDerivWithinAt (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    (I : Set ℝ) (M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsQDESolutionMatrixOn A I M ↔ ∀ t ∈ I, HasDerivWithinAt M (A t * M t) I t := by
  rw [isQDESolutionMatrixOn_iff]
  refine ⟨fun hM t ht ↦ ?_, fun hM j t ht ↦ ?_⟩
  · rw [hasDerivWithinAt_quatMatrix_iff]; intro i j
    simpa only [matCol_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
      (hasDerivWithinAt_quatVec_iff _ _ I t).mp (hM j t ht) i
  · rw [hasDerivWithinAt_quatVec_iff]; intro i
    simpa only [matCol_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
      (hasDerivWithinAt_quatMatrix_iff M (A t * M t) I t).mp (hM t ht) i j

/-- Global matrix-ODE equivalence: `M` is a global solution matrix of `x'(t) = A(t) x(t)` if and
only if `M'(t) = A(t) M(t)` at every `t : ℝ`. -/
theorem isQDESolutionMatrix_iff_hasDerivAt (A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsQDESolutionMatrix A M ↔ ∀ t : ℝ, HasDerivAt M (A t * M t) t := by
  rw [← isQDESolutionMatrixOn_univ_iff, isQDESolutionMatrixOn_iff_hasDerivWithinAt]
  simp_rw [Set.mem_univ, forall_true_left, hasDerivWithinAt_quatMatrix_iff,
    hasDerivAt_quatMatrix_iff, hasDerivWithinAt_univ]

theorem IsQDESolutionMatrixOn.continuousOn {A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} {I : Set ℝ}
    (hM : IsQDESolutionMatrixOn A I M) : ContinuousOn M I := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_matrix fun i j ↦ ?_
  have hd := (isQDESolutionMatrixOn_iff_hasDerivWithinAt A I M).mp hM
  exact (continuousOn_iff_continuous_domRestrict.mp fun t ht ↦
    ((hasDerivWithinAt_quatMatrix_iff M (A t * M t) I t).mp (hd t ht) i j).continuousWithinAt :
      Continuous (I.domRestrict fun t ↦ M t i j))

/-- Right-multiplication closure for solution matrices: if `M(t)` is a solution matrix of `A(t)`
on `I` and `Q` is a constant matrix, then `M(t) * Q` is also a solution matrix on `I`. -/
theorem IsQDESolutionMatrixOn.mul_const {A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} {I : Set ℝ}
    (hM : IsQDESolutionMatrixOn A I M) (Q : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsQDESolutionMatrixOn A I (fun t ↦ M t * Q) := fun j ↦ by
  have hcols := (isQDESolutionMatrixOn_iff_cols A I M).mp hM
  simpa only [matCol_mul_eq] using hcols.1.rightLinearComb hcols.2 (Q 0 j) (Q 1 j)

theorem IsQDESolutionMatrix.mul_const {A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hM : IsQDESolutionMatrix A M) (Q : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsQDESolutionMatrix A (fun t ↦ M t * Q) :=
  (isQDESolutionMatrixOn_univ_iff A _).mp ((hM.isQDESolutionMatrixOn Set.univ).mul_const Q)

/-- Negating a fundamental matrix on `I` yields another fundamental matrix on `I`. -/
theorem IsFundamentalMatrixOn.neg {A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} {I : Set ℝ}
    (hM : IsFundamentalMatrixOn A I M) : IsFundamentalMatrixOn A I (fun t ↦ -M t) := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · have heq : (fun t ↦ matCol (-M t) j) = fun t i ↦ matCol (M t) j i * (-1) :=
      funext fun t ↦ funext fun i ↦ by simp
    rw [heq]; exact (hM.1 j).mul_const_right (-1)
  · rw [areRightLinearlyIndependentOn_iff]
    refine fun q₁ q₂ hrel ↦ hM.2 q₁ q₂ fun t ht ↦ funext fun i ↦ ?_
    have hi := congr_fun (hrel t ht) i
    simp only [matCol_apply, Matrix.neg_apply, neg_mul, Pi.zero_apply] at hi
    rw [← neg_add, neg_eq_zero] at hi; exact hi

theorem IsFundamentalMatrix.neg {A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hM : IsFundamentalMatrix A M) : IsFundamentalMatrix A (fun t ↦ -M t) :=
  (isFundamentalMatrixOn_univ_iff A _).mp hM.isFundamentalMatrixOn.neg

/-- Fundamental matrices are non-unique: every fundamental matrix `M` on `I` admits a distinct
fundamental matrix `-M` on `I`. -/
theorem exists_ne_isFundamentalMatrixOn {A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} {I : Set ℝ}
    (hM : IsFundamentalMatrixOn A I M) :
    ∃ M' : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ], IsFundamentalMatrixOn A I M' ∧ M' ≠ M := by
  refine ⟨fun t ↦ -M t, hM.neg, fun hneg ↦ ?_⟩
  have h2ne : ((2 : ℝ) : ℍ[ℝ]) ≠ 0 := fun h ↦ by
    have hre := congrArg QuaternionAlgebra.re h; norm_num at hre
  have hzero : ∀ t ∈ I, (fun i ↦ matCol (M t) 0 i * 1 + matCol (M t) 1 i * 0) = 0 := by
    intro t _
    have h2 : M t + M t = 0 := add_eq_zero_iff_eq_neg.mpr (congr_fun hneg t).symm
    have hM0 : M t = 0 := Matrix.ext fun i j ↦ by
      have hij := congr_fun₂ h2 i j
      simp only [Matrix.add_apply, Matrix.zero_apply] at hij
      have hreal : ((2 : ℝ) : ℍ[ℝ]) * M t i j = 0 := by
        rw [Quaternion.coe_mul_eq_smul, two_smul]; exact hij
      exact (mul_eq_zero.mp hreal).resolve_left h2ne
    funext i; simp [hM0]
  exact one_ne_zero (hM.2 1 0 hzero).1

theorem exists_ne_isFundamentalMatrix {A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hM : IsFundamentalMatrix A M) :
    ∃ M' : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ], IsFundamentalMatrix A M' ∧ M' ≠ M := by
  obtain ⟨M', hM', hne⟩ := exists_ne_isFundamentalMatrixOn hM.isFundamentalMatrixOn
  exact ⟨M', (isFundamentalMatrixOn_univ_iff A M').mp hM', hne⟩

/-- Explicit non-uniqueness for `x' = 0`: the constant matrices `1` and `-1` are distinct global
fundamental matrices. -/
theorem exists_distinct_fundamentalMatrices_zero :
    ∃ M₁ M₂ : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ],
      IsFundamentalMatrix 0 M₁ ∧ IsFundamentalMatrix 0 M₂ ∧ M₁ ≠ M₂ := by
  let M₁ : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ] := fun _ ↦ 1
  have h1 : IsFundamentalMatrix 0 M₁ := by
    refine ⟨(isQDESolutionMatrix_iff_hasDerivAt _ _).mpr fun t ↦ ?_, ?_⟩
    · rw [hasDerivAt_quatMatrix_iff]; intro i j
      simpa [M₁] using hasDerivAt_const t ((1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) i j)
    · rw [areRightLinearlyIndependentOn_iff]
      intro q₁ q₂ hrel
      exact ⟨by simpa [M₁] using congr_fun (hrel 0 (Set.mem_univ 0)) 0,
        by simpa [M₁] using congr_fun (hrel 0 (Set.mem_univ 0)) 1⟩
  obtain ⟨M₂, h2, hne⟩ := exists_ne_isFundamentalMatrix h1
  exact ⟨M₁, M₂, h1, h2, hne.symm⟩

/-! ### 2. Fundamental Matrix Criteria, Representation, and Corollaries -/

/-- **Liouville formula for solution matrices**: for any solution matrix `M` on an order-connected
interval `I` where `A` is continuous,
`ddet M(t) = exp (∫ s in t₀..t, tr(A(s) + A⁺(s))) ddet M(t₀)`. -/
theorem quatDDet_eq_exp_integral_trace_of_isQDESolutionMatrixOn {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : ContinuousOn A I)
    {M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hM : IsQDESolutionMatrixOn A I M)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    quatDDet (M t) =
      Real.exp (∫ s in t₀..t, (A s + (A s)ᴴ).trace.re) * quatDDet (M t₀) := by
  have hcols := (isQDESolutionMatrixOn_iff_cols A I M).mp hM
  simpa only [quatWronskian_matCol_eq_quatDDet] using
    quatWronskian_eq_exp_integral_trace hI hA hcols.1 hcols.2 ht₀ ht

/-- **Pointwise double-determinant criterion**: on a nonempty order-connected interval `I` where `A`
is continuous, a solution matrix `M` is fundamental iff `quatDDet (M t) ≠ 0` for all `t ∈ I`. -/
theorem isFundamentalMatrixOn_iff_forall_quatDDet_ne_zero {I : Set ℝ} (hI : I.OrdConnected)
    (hIne : I.Nonempty) {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : ContinuousOn A I)
    {M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hM : IsQDESolutionMatrixOn A I M) :
    IsFundamentalMatrixOn A I M ↔ ∀ t ∈ I, quatDDet (M t) ≠ 0 := by
  have hcols := (isQDESolutionMatrixOn_iff_cols A I M).mp hM
  rw [isFundamentalMatrixOn_iff, and_iff_right hM]
  simpa only [quatWronskian_matCol_eq_quatDDet] using
    areRightLinearlyIndependentOn_iff_forall_quatWronskian_ne_zero hI hIne hA hcols.1 hcols.2

/-- **Existential double-determinant criterion**: on a nonempty order-connected interval `I` where
`A` is continuous, a solution matrix `M` is fundamental iff `quatDDet (M t₀) ≠ 0` at some
`t₀ ∈ I`. -/
theorem isFundamentalMatrixOn_iff_exists_quatDDet_ne_zero {I : Set ℝ} (hI : I.OrdConnected)
    (hIne : I.Nonempty) {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : ContinuousOn A I)
    {M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hM : IsQDESolutionMatrixOn A I M) :
    IsFundamentalMatrixOn A I M ↔ ∃ t₀ ∈ I, quatDDet (M t₀) ≠ 0 := by
  have hcols := (isQDESolutionMatrixOn_iff_cols A I M).mp hM
  rw [isFundamentalMatrixOn_iff, and_iff_right hM]
  simpa only [quatWronskian_matCol_eq_quatDDet] using
    areRightLinearlyIndependentOn_iff_exists_quatWronskian_ne_zero hI hIne hA hcols.1 hcols.2

/-- Point-to-interval double-determinant nonvanishing propagation for solution matrices on an
order-connected interval `I`. -/
theorem quatDDet_ne_zero_of_isQDESolutionMatrixOn {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : ContinuousOn A I)
    {M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hM : IsQDESolutionMatrixOn A I M)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hdet : quatDDet (M t₀) ≠ 0) : ∀ t ∈ I, quatDDet (M t) ≠ 0 :=
  (isFundamentalMatrixOn_iff_forall_quatDDet_ne_zero hI ⟨t₀, ht₀⟩ hA hM).mp
    ((isFundamentalMatrixOn_iff_exists_quatDDet_ne_zero hI ⟨t₀, ht₀⟩ hA hM).mpr ⟨t₀, ht₀, hdet⟩)

/-- Every fundamental matrix `M` of continuous `A` on an order-connected interval `I` is pointwise
two-sided invertible (`IsUnit (M t)`) at every `t ∈ I`. -/
theorem isUnit_of_isFundamentalMatrixOn {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : ContinuousOn A I)
    {M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hM : IsFundamentalMatrixOn A I M)
    {t : ℝ} (ht : t ∈ I) : IsUnit (M t) :=
  (isUnit_iff_quatDDet_ne_zero (M t)).mpr
    ((isFundamentalMatrixOn_iff_forall_quatDDet_ne_zero hI ⟨t, ht⟩ hA hM.1).mp hM t ht)

theorem isFundamentalMatrix_iff_forall_quatDDet_ne_zero {A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hA : Continuous A) (hM : IsQDESolutionMatrix A M) :
    IsFundamentalMatrix A M ↔ ∀ t : ℝ, quatDDet (M t) ≠ 0 := by
  rw [← isFundamentalMatrixOn_univ_iff]
  simpa only [Set.mem_univ, forall_true_left] using
    isFundamentalMatrixOn_iff_forall_quatDDet_ne_zero ordConnected_univ Set.univ_nonempty
      hA.continuousOn (hM.isQDESolutionMatrixOn Set.univ)

theorem isFundamentalMatrix_iff_exists_quatDDet_ne_zero {A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hA : Continuous A) (hM : IsQDESolutionMatrix A M) :
    IsFundamentalMatrix A M ↔ ∃ t₀ : ℝ, quatDDet (M t₀) ≠ 0 := by
  rw [← isFundamentalMatrixOn_univ_iff]
  simpa only [Set.mem_univ, true_and] using
    isFundamentalMatrixOn_iff_exists_quatDDet_ne_zero ordConnected_univ Set.univ_nonempty
      hA.continuousOn (hM.isQDESolutionMatrixOn Set.univ)

theorem quatDDet_ne_zero_of_isQDESolutionMatrix {A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hA : Continuous A) (hM : IsQDESolutionMatrix A M) {t₀ : ℝ} (hdet : quatDDet (M t₀) ≠ 0) :
    ∀ t : ℝ, quatDDet (M t) ≠ 0 := fun t ↦
  quatDDet_ne_zero_of_isQDESolutionMatrixOn ordConnected_univ hA.continuousOn
    (hM.isQDESolutionMatrixOn Set.univ) (Set.mem_univ t₀) hdet t (Set.mem_univ t)

theorem isUnit_of_isFundamentalMatrix {A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hA : Continuous A) (hM : IsFundamentalMatrix A M) (t : ℝ) : IsUnit (M t) :=
  isUnit_of_isFundamentalMatrixOn ordConnected_univ hA.continuousOn hM.isFundamentalMatrixOn
    (Set.mem_univ t)

theorem isNormalFundamentalMatrixOn_of_isQDESolutionMatrixOn_eq_one {I : Set ℝ}
    (hI : I.OrdConnected) {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : ContinuousOn A I)
    {M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hM : IsQDESolutionMatrixOn A I M) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) (hinit : M t₀ = 1) : IsNormalFundamentalMatrixOn A I t₀ M :=
  ⟨(isFundamentalMatrixOn_iff_exists_quatDDet_ne_zero hI ⟨t₀, ht₀⟩ hA hM).mpr
    ⟨t₀, ht₀, by rw [hinit, quatDDet_one]; exact one_ne_zero⟩, ht₀, hinit⟩

/-- If `M` is a solution matrix of `A` on `I` and `q : Fin 2 → ℍ[ℝ]` is constant, then
`t ↦ M t *ᵥ q` solves `x'(t) = A(t) x(t)` on `I`. -/
theorem isLinearQDESolOn_mulVec {A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} {I : Set ℝ}
    (hM : IsQDESolutionMatrixOn A I M) (q : Fin 2 → ℍ[ℝ]) :
    IsLinearQDESolOn A I (fun t ↦ M t *ᵥ q) := by
  have hcols := (isQDESolutionMatrixOn_iff_cols A I M).mp hM
  simpa only [mulVec_eq_matCol_sum] using hcols.1.rightLinearComb hcols.2 (q 0) (q 1)

theorem isLinearQDESol_mulVec {A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hM : IsQDESolutionMatrix A M) (q : Fin 2 → ℍ[ℝ]) : IsLinearQDESol A (fun t ↦ M t *ᵥ q) :=
  (isLinearQDESolOn_univ_iff _ _).mp (isLinearQDESolOn_mulVec (hM.isQDESolutionMatrixOn Set.univ) q)

/-- **Unique general solution representation**: if `M` is a fundamental matrix of continuous `A` on
a nonempty order-connected interval `I`, then every solution `x` on `I` is uniquely `M t *ᵥ q` for
a constant quaternionic vector `q`. -/
theorem existsUnique_eq_mulVec_of_isFundamentalMatrixOn {I : Set ℝ} (hI : I.OrdConnected)
    (hIne : I.Nonempty) {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : ContinuousOn A I)
    {M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hM : IsFundamentalMatrixOn A I M)
    {x : ℝ → Fin 2 → ℍ[ℝ]} (hx : IsLinearQDESolOn A I x) :
    ∃! q : Fin 2 → ℍ[ℝ], ∀ t ∈ I, x t = M t *ᵥ q := by
  have hcols := (isQDESolutionMatrixOn_iff_cols A I M).mp hM.1
  obtain ⟨q₁, q₂, hrep⟩ := exists_eq_rightLinearComb_of_areRightLinearlyIndependentOn hI hIne hA
    hcols.1 hcols.2 hM.2 hx
  refine ⟨![q₁, q₂], fun t ht ↦ ?_, fun q' hq' ↦ ?_⟩
  · simpa only [mulVec_eq_matCol_sum, Matrix.cons_val_zero, Matrix.cons_val_one] using hrep t ht
  · obtain ⟨t₀, ht₀⟩ := hIne
    have hunit := isUnit_of_isFundamentalMatrixOn hI hA hM ht₀
    have hmul : M t₀ *ᵥ q' = M t₀ *ᵥ ![q₁, q₂] := by
      rw [← hq' t₀ ht₀]
      simpa only [mulVec_eq_matCol_sum, Matrix.cons_val_zero, Matrix.cons_val_one] using hrep t₀ ht₀
    have hsub : M t₀ *ᵥ (q' - ![q₁, q₂]) = 0 := by rw [Matrix.mulVec_sub, hmul, sub_self]
    have hq0 : q' - ![q₁, q₂] = 0 := by
      calc q' - ![q₁, q₂] = (Ring.inverse (M t₀) * M t₀) *ᵥ (q' - ![q₁, q₂]) := by
            rw [Ring.inverse_mul_cancel (M t₀) hunit, Matrix.one_mulVec]
        _ = 0 := by rw [← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_zero]
    exact sub_eq_zero.mp hq0

theorem exists_eq_mulVec_of_isFundamentalMatrixOn {I : Set ℝ} (hI : I.OrdConnected)
    (hIne : I.Nonempty) {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : ContinuousOn A I)
    {M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hM : IsFundamentalMatrixOn A I M)
    {x : ℝ → Fin 2 → ℍ[ℝ]} (hx : IsLinearQDESolOn A I x) :
    ∃ q : Fin 2 → ℍ[ℝ], ∀ t ∈ I, x t = M t *ᵥ q :=
  (existsUnique_eq_mulVec_of_isFundamentalMatrixOn hI hIne hA hM hx).exists

theorem existsUnique_eq_mulVec_of_isFundamentalMatrix {A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hA : Continuous A) (hM : IsFundamentalMatrix A M) {x : ℝ → Fin 2 → ℍ[ℝ]}
    (hx : IsLinearQDESol A x) : ∃! q : Fin 2 → ℍ[ℝ], ∀ t : ℝ, x t = M t *ᵥ q := by
  simpa only [Set.mem_univ, forall_true_left] using
    existsUnique_eq_mulVec_of_isFundamentalMatrixOn ordConnected_univ Set.univ_nonempty
      hA.continuousOn hM.isFundamentalMatrixOn (hx.isLinearQDESolOn Set.univ)

theorem exists_eq_mulVec_of_isFundamentalMatrix {A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hA : Continuous A) (hM : IsFundamentalMatrix A M) {x : ℝ → Fin 2 → ℍ[ℝ]}
    (hx : IsLinearQDESol A x) : ∃ q : Fin 2 → ℍ[ℝ], ∀ t : ℝ, x t = M t *ᵥ q :=
  (existsUnique_eq_mulVec_of_isFundamentalMatrix hA hM hx).exists

theorem mul_ringInverse_of_isFundamentalMatrixOn {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : ContinuousOn A I)
    {M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hM : IsFundamentalMatrixOn A I M)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) : M t₀ * Ring.inverse (M t₀) = 1 :=
  Ring.mul_inverse_cancel (M t₀) (isUnit_of_isFundamentalMatrixOn hI hA hM ht₀)

theorem ringInverse_mul_of_isFundamentalMatrixOn {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : ContinuousOn A I)
    {M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hM : IsFundamentalMatrixOn A I M)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) : Ring.inverse (M t₀) * M t₀ = 1 :=
  Ring.inverse_mul_cancel (M t₀) (isUnit_of_isFundamentalMatrixOn hI hA hM ht₀)

/-- **Initial-value representation via `Ring.inverse`**: any solution `x` on `I` satisfying
`x t₀ = x₀` at `t₀ ∈ I` satisfies `x t = (M t * Ring.inverse (M t₀)) *ᵥ x₀` for all `t ∈ I`. -/
theorem eqOn_mul_ringInverse_mulVec_of_isFundamentalMatrixOn {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : ContinuousOn A I)
    {M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hM : IsFundamentalMatrixOn A I M)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {x : ℝ → Fin 2 → ℍ[ℝ]} (hx : IsLinearQDESolOn A I x)
    {x₀ : Fin 2 → ℍ[ℝ]} (hx₀ : x t₀ = x₀) :
    ∀ t ∈ I, x t = (M t * Ring.inverse (M t₀)) *ᵥ x₀ := by
  obtain ⟨q, hq⟩ := exists_eq_mulVec_of_isFundamentalMatrixOn hI ⟨t₀, ht₀⟩ hA hM hx
  have hunit := isUnit_of_isFundamentalMatrixOn hI hA hM ht₀
  have hq_eq : q = Ring.inverse (M t₀) *ᵥ x₀ := by
    calc q = (Ring.inverse (M t₀) * M t₀) *ᵥ q := by
          rw [Ring.inverse_mul_cancel (M t₀) hunit, Matrix.one_mulVec]
      _ = Ring.inverse (M t₀) *ᵥ x₀ := by rw [← Matrix.mulVec_mulVec, ← hq t₀ ht₀, hx₀]
  exact fun t ht ↦ by rw [hq t ht, hq_eq, Matrix.mulVec_mulVec]

/-- **Initial-value representation via `Units` inverse**. -/
theorem eqOn_mul_unitInv_mulVec_of_isFundamentalMatrixOn {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : ContinuousOn A I)
    {M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hM : IsFundamentalMatrixOn A I M)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {x : ℝ → Fin 2 → ℍ[ℝ]} (hx : IsLinearQDESolOn A I x)
    {x₀ : Fin 2 → ℍ[ℝ]} (hx₀ : x t₀ = x₀) :
    ∀ t ∈ I, x t = (M t * (((isUnit_of_isFundamentalMatrixOn hI hA hM ht₀).unit⁻¹ :
      (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ])) *ᵥ x₀ := fun t ht ↦ by
  rw [← Ring.inverse_of_isUnit (isUnit_of_isFundamentalMatrixOn hI hA hM ht₀)]
  exact eqOn_mul_ringInverse_mulVec_of_isFundamentalMatrixOn hI hA hM ht₀ hx hx₀ t ht

theorem eq_mul_ringInverse_mulVec_of_isFundamentalMatrix {A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hA : Continuous A) (hM : IsFundamentalMatrix A M) (t₀ : ℝ) {x : ℝ → Fin 2 → ℍ[ℝ]}
    (hx : IsLinearQDESol A x) {x₀ : Fin 2 → ℍ[ℝ]} (hx₀ : x t₀ = x₀) (t : ℝ) :
    x t = (M t * Ring.inverse (M t₀)) *ᵥ x₀ :=
  eqOn_mul_ringInverse_mulVec_of_isFundamentalMatrixOn ordConnected_univ hA.continuousOn
    hM.isFundamentalMatrixOn (Set.mem_univ t₀) (hx.isLinearQDESolOn Set.univ) hx₀ t (Set.mem_univ t)

/-- Right-multiplying a fundamental matrix `M` on `I` by an invertible constant matrix `Q`
yields another fundamental matrix on `I`. -/
theorem IsFundamentalMatrixOn.mul_const_of_isUnit {A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    {I : Set ℝ} (hM : IsFundamentalMatrixOn A I M) {Q : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hQ : IsUnit Q) : IsFundamentalMatrixOn A I (fun t ↦ M t * Q) := by
  refine ⟨hM.1.mul_const Q, ?_⟩
  rw [areRightLinearlyIndependentOn_iff]; intro c₁ c₂ hrel
  let c : Fin 2 → ℍ[ℝ] := ![c₁, c₂]
  have hQc : ∀ t ∈ I, (fun i ↦ matCol (M t) 0 i * (Q *ᵥ c) 0 + matCol (M t) 1 i * (Q *ᵥ c) 1) =
      0 := fun t ht ↦ by
    have hmul : M t *ᵥ (Q *ᵥ c) = 0 := by
      rw [Matrix.mulVec_mulVec, mulVec_eq_matCol_sum]
      simpa only [c, Matrix.cons_val_zero, Matrix.cons_val_one] using hrel t ht
    simpa only [mulVec_eq_matCol_sum] using hmul
  have hQc0 : Q *ᵥ c = 0 := by
    have hpair := hM.2 ((Q *ᵥ c) 0) ((Q *ᵥ c) 1) hQc
    funext j; fin_cases j <;> [exact hpair.1; exact hpair.2]
  have hc0 : c = 0 := by
    calc c = (Ring.inverse Q * Q) *ᵥ c := by rw [Ring.inverse_mul_cancel Q hQ, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, hQc0, Matrix.mulVec_zero]
  exact ⟨congr_fun hc0 0, congr_fun hc0 1⟩

theorem IsFundamentalMatrixOn.mul_units {A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} {I : Set ℝ}
    (hM : IsFundamentalMatrixOn A I M) (Q : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) :
    IsFundamentalMatrixOn A I (fun t ↦ M t * (Q : Matrix (Fin 2) (Fin 2) ℍ[ℝ])) :=
  hM.mul_const_of_isUnit Q.isUnit
theorem IsFundamentalMatrixOn.mul_const_of_quatDDet_ne_zero
    {A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} {I : Set ℝ} (hM : IsFundamentalMatrixOn A I M)
    {Q : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hQ : quatDDet Q ≠ 0) :
    IsFundamentalMatrixOn A I (fun t ↦ M t * Q) :=
  hM.mul_const_of_isUnit ((isUnit_iff_quatDDet_ne_zero Q).mpr hQ)
theorem IsFundamentalMatrix.mul_const_of_isUnit {A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hM : IsFundamentalMatrix A M) {Q : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hQ : IsUnit Q) :
    IsFundamentalMatrix A (fun t ↦ M t * Q) :=
  (isFundamentalMatrixOn_univ_iff A _).mp (hM.isFundamentalMatrixOn.mul_const_of_isUnit hQ)
theorem IsFundamentalMatrix.mul_units {A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hM : IsFundamentalMatrix A M) (Q : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) :
    IsFundamentalMatrix A (fun t ↦ M t * (Q : Matrix (Fin 2) (Fin 2) ℍ[ℝ])) :=
  hM.mul_const_of_isUnit Q.isUnit

/-- Normalizing a fundamental matrix `M` at `t₀ ∈ I` via `t ↦ M t * Ring.inverse (M t₀)` yields a
normal fundamental matrix of `A` on `I` at `t₀`. -/
theorem isNormalFundamentalMatrixOn_mul_ringInverse {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : ContinuousOn A I)
    {M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hM : IsFundamentalMatrixOn A I M)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    IsNormalFundamentalMatrixOn A I t₀ (fun t ↦ M t * Ring.inverse (M t₀)) := by
  have hunit := isUnit_of_isFundamentalMatrixOn hI hA hM ht₀
  have hinv_unit : IsUnit (Ring.inverse (M t₀)) := by
    rw [Ring.inverse_of_isUnit hunit]; exact (hunit.unit⁻¹).isUnit
  exact ⟨hM.mul_const_of_isUnit hinv_unit, ht₀,
    mul_ringInverse_of_isFundamentalMatrixOn hI hA hM ht₀⟩

theorem isNormalFundamentalMatrix_mul_ringInverse {A M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hA : Continuous A) (hM : IsFundamentalMatrix A M) (t₀ : ℝ) :
    IsNormalFundamentalMatrix A t₀ (fun t ↦ M t * Ring.inverse (M t₀)) :=
  (isNormalFundamentalMatrixOn_univ_iff A t₀ _).mp (isNormalFundamentalMatrixOn_mul_ringInverse
    ordConnected_univ hA.continuousOn hM.isFundamentalMatrixOn (Set.mem_univ t₀))

/-- **Unique relation between two fundamental matrices**: if `M` and `Ψ` are fundamental matrices
of continuous `A` on a nonempty order-connected interval `I`, then there is a unique constant unit
matrix `Q` such that `Ψ t = M t * Q` for all `t ∈ I`. -/
theorem existsUnique_units_mul_eq_of_isFundamentalMatrixOn {I : Set ℝ} (hI : I.OrdConnected)
    (hIne : I.Nonempty) {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : ContinuousOn A I)
    {M Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hM : IsFundamentalMatrixOn A I M) (hΨ : IsFundamentalMatrixOn A I Ψ) :
    ∃! Q : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ,
      ∀ t ∈ I, Ψ t = M t * (Q : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  have hΨcols := (isQDESolutionMatrixOn_iff_cols A I Ψ).mp hΨ.1
  obtain ⟨q₀, hq₀⟩ := exists_eq_mulVec_of_isFundamentalMatrixOn hI hIne hA hM hΨcols.1
  obtain ⟨q₁, hq₁⟩ := exists_eq_mulVec_of_isFundamentalMatrixOn hI hIne hA hM hΨcols.2
  let Qmat : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := colPairMatrix q₀ q₁
  have hrep : ∀ t ∈ I, Ψ t = M t * Qmat := fun t ht ↦ by
    rw [← colPairMatrix_matCol (Ψ t), hq₀ t ht, hq₁ t ht, mul_colPairMatrix]
  obtain ⟨t₀, ht₀⟩ := hIne
  have hdetΨ : quatDDet (Ψ t₀) ≠ 0 :=
    (isFundamentalMatrixOn_iff_forall_quatDDet_ne_zero hI ⟨t₀, ht₀⟩ hA hΨ.1).mp hΨ t₀ ht₀
  have hdetQ : quatDDet Qmat ≠ 0 := fun h0 ↦
    hdetΨ (by rw [hrep t₀ ht₀, quatDDet_mul, h0, mul_zero])
  obtain ⟨Q, hQ⟩ := (isUnit_iff_quatDDet_ne_zero Qmat).mpr hdetQ
  refine ⟨Q, fun t ht ↦ by rw [hQ, hrep t ht], fun Q' hQ' ↦ Units.ext ?_⟩
  exact (isUnit_of_isFundamentalMatrixOn hI hA hM ht₀).mul_left_cancel
    ((hQ' t₀ ht₀).symm.trans (by rw [hQ, hrep t₀ ht₀]))

theorem exists_units_mul_eq_of_isFundamentalMatrixOn {I : Set ℝ} (hI : I.OrdConnected)
    (hIne : I.Nonempty) {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : ContinuousOn A I)
    {M Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hM : IsFundamentalMatrixOn A I M) (hΨ : IsFundamentalMatrixOn A I Ψ) :
    ∃ Q : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ,
      ∀ t ∈ I, Ψ t = M t * (Q : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :=
  (existsUnique_units_mul_eq_of_isFundamentalMatrixOn hI hIne hA hM hΨ).exists

theorem existsUnique_units_mul_eq_of_isFundamentalMatrix {A M Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hA : Continuous A) (hM : IsFundamentalMatrix A M) (hΨ : IsFundamentalMatrix A Ψ) :
    ∃! Q : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ,
      ∀ t : ℝ, Ψ t = M t * (Q : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  simpa only [Set.mem_univ, forall_true_left] using
    existsUnique_units_mul_eq_of_isFundamentalMatrixOn ordConnected_univ Set.univ_nonempty
      hA.continuousOn hM.isFundamentalMatrixOn hΨ.isFundamentalMatrixOn

theorem exists_units_mul_eq_of_isFundamentalMatrix {A M Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hA : Continuous A) (hM : IsFundamentalMatrix A M) (hΨ : IsFundamentalMatrix A Ψ) :
    ∃ Q : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ,
      ∀ t : ℝ, Ψ t = M t * (Q : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :=
  (existsUnique_units_mul_eq_of_isFundamentalMatrix hA hM hΨ).exists

/-- Uniqueness of normal fundamental matrices at `t₀ ∈ I` on an order-connected interval `I`. -/
theorem eqOn_of_isNormalFundamentalMatrixOn {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : ContinuousOn A I) {t₀ : ℝ}
    {M Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hM : IsNormalFundamentalMatrixOn A I t₀ M) (hΨ : IsNormalFundamentalMatrixOn A I t₀ Ψ) :
    EqOn Ψ M I := by
  obtain ⟨Q, hQ, _⟩ := existsUnique_units_mul_eq_of_isFundamentalMatrixOn hI ⟨t₀, hM.2.1⟩ hA
    hM.1 hΨ.1
  have hQ1 : (Q : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) = 1 := by
    have h0 := hQ t₀ hM.2.1; rw [hΨ.2.2, hM.2.2, one_mul] at h0; exact h0.symm
  exact fun t ht ↦ by rw [hQ t ht, hQ1, mul_one]

theorem eq_of_isNormalFundamentalMatrix {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : Continuous A)
    {t₀ : ℝ} {M Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hM : IsNormalFundamentalMatrix A t₀ M) (hΨ : IsNormalFundamentalMatrix A t₀ Ψ) : Ψ = M :=
  funext fun t ↦ eqOn_of_isNormalFundamentalMatrixOn ordConnected_univ hA.continuousOn
    hM.isNormalFundamentalMatrixOn hΨ.isNormalFundamentalMatrixOn (Set.mem_univ t)

/-- Existence of a normal fundamental matrix on any compact interval `[a, b]` with `t₀ ∈ [a, b]`. -/
theorem exists_normalFundamentalMatrixOn_icc {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hA : ContinuousOn A (Icc a b)) :
    ∃ M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ], IsNormalFundamentalMatrixOn A (Icc a b) t₀ M := by
  obtain ⟨x₁, hx₁_sol, hx₁_init⟩ := exists_linearQDESolOn_icc A ht₀ hA ![1, 0]
  obtain ⟨x₂, hx₂_sol, hx₂_init⟩ := exists_linearQDESolOn_icc A ht₀ hA ![0, 1]
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ] := fun t ↦ colPairMatrix (x₁ t) (x₂ t)
  have hM_sol : IsQDESolutionMatrixOn A (Icc a b) M :=
    (isQDESolutionMatrixOn_colPairMatrix A (Icc a b) x₁ x₂).mpr ⟨hx₁_sol, hx₂_sol⟩
  have hM_init : M t₀ = 1 :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [M, hx₁_init, hx₂_init]
  exact ⟨M, isNormalFundamentalMatrixOn_of_isQDESolutionMatrixOn_eq_one ordConnected_Icc hA hM_sol
    ht₀ hM_init⟩

private lemma min_mem_of_mem {I : Set ℝ} {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : min x y ∈ I :=
  (le_total x y).elim (fun h ↦ by simpa [min_eq_left h] using hx)
    (fun h ↦ by simpa [min_eq_right h] using hy)

private lemma max_mem_of_mem {I : Set ℝ} {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : max x y ∈ I :=
  (le_total x y).elim (fun h ↦ by simpa [max_eq_right h] using hy)
    (fun h ↦ by simpa [max_eq_left h] using hx)

private lemma hasDerivWithinAt_of_ordConnected_uIcc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → E} {f' : E}
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I)
    (hlocal : ∀ u v : ℝ, u ≤ v → Icc u v ⊆ I → t₀ ∈ Icc u v → t ∈ Icc u v →
      ∀ S : Set ℝ, S ⊆ I → S ⊆ Icc u v → t ∈ S → HasDerivWithinAt f f' S t) :
    HasDerivWithinAt f f' I t := by
  have hsplit : I = (I ∩ Ici t) ∪ (I ∩ Iic t) := by
    ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iic]
    exact ⟨fun hx ↦ (le_total t x).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hstep : ∀ s ∈ I, ∀ S : Set ℝ, S ⊆ I → S ⊆ Icc (min t₀ (min t s)) (max t₀ (max t s)) →
      t ∈ S → HasDerivWithinAt f f' S t := fun s hs S hSI hSsub htS ↦
    hlocal _ _ ((min_le_left _ _).trans (le_max_left _ _))
      (hI.out (min_mem_of_mem ht₀ (min_mem_of_mem ht hs))
        (max_mem_of_mem ht₀ (max_mem_of_mem ht hs)))
      ⟨min_le_left _ _, le_max_left _ _⟩
      ⟨(min_le_right _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
      S hSI hSsub htS
  rw [hsplit]
  refine HasDerivWithinAt.union ?_ ?_
  · by_cases hr : (I ∩ Ioi t).Nonempty
    · obtain ⟨b, hbI, htb⟩ := hr
      have hnhds : (I ∩ Ici t) ∩ Iio b = I ∩ Ico t b := by
        ext r; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ici, Set.mem_Iio]; tauto
      exact (hasDerivWithinAt_inter (isOpen_Iio.mem_nhds htb)).mp (hnhds ▸ hstep b hbI (I ∩ Ico t b)
        Set.inter_subset_left (fun r hr ↦ ⟨(min_le_right t₀ _).trans
          ((min_le_left t b).trans hr.2.1), hr.2.2.le.trans
          ((le_max_right t b).trans (le_max_right t₀ _))⟩) ⟨ht, le_rfl, htb⟩)
    · have hsing : I ∩ Ici t = {t} := by
        ext r; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_singleton_iff]
        exact ⟨fun ⟨hrI, htr⟩ ↦ le_antisymm (not_lt.mp fun hlt ↦ hr ⟨r, hrI, hlt⟩) htr,
          by rintro rfl; exact ⟨ht, le_rfl⟩⟩
      exact hsing ▸ HasFDerivWithinAt.singleton
  · by_cases hl : (I ∩ Iio t).Nonempty
    · obtain ⟨c, hcI, hct⟩ := hl
      have hnhds : (I ∩ Iic t) ∩ Ioi c = I ∩ Ioc c t := by
        ext r; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, Set.mem_Ioi]; tauto
      exact (hasDerivWithinAt_inter (isOpen_Ioi.mem_nhds hct)).mp (hnhds ▸ hstep c hcI (I ∩ Ioc c t)
        Set.inter_subset_left (fun r hr ↦ ⟨(min_le_right t₀ _).trans
          ((min_le_right t c).trans hr.2.1.le), hr.2.2.trans
          ((le_max_left t c).trans (le_max_right t₀ _))⟩) ⟨ht, hct, le_rfl⟩)
    · have hsing : I ∩ Iic t = {t} := by
        ext r; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_singleton_iff]
        exact ⟨fun ⟨hrI, hrt⟩ ↦ le_antisymm hrt (not_lt.mp fun hlt ↦ hl ⟨r, hrI, hlt⟩),
          by rintro rfl; exact ⟨ht, le_rfl⟩⟩
      exact hsing ▸ HasFDerivWithinAt.singleton

private lemma exists_linearQDESolOn_of_ordConnected {n : Type*} [Fintype n] {I : Set ℝ}
    (hI : I.OrdConnected) {A : ℝ → Matrix n n ℍ[ℝ]} (hA : ContinuousOn A I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (ξ : n → ℍ[ℝ]) :
    ∃ Ψ : ℝ → (n → ℍ[ℝ]), IsLinearQDESolOn A I Ψ ∧ Ψ t₀ = ξ := by
  classical
  let solAt (t : ℝ) (ht : t ∈ I) : ℝ → (n → ℍ[ℝ]) :=
    (exists_linearQDESolOn_icc A (a := min t₀ t) (b := max t₀ t)
      ⟨min_le_left t₀ t, le_max_left t₀ t⟩ (hA.mono (hI.uIcc_subset ht₀ ht)) ξ).choose
  have hspec (t : ℝ) (ht : t ∈ I) :
      IsLinearQDESolOn A (Icc (min t₀ t) (max t₀ t)) (solAt t ht) ∧ solAt t ht t₀ = ξ :=
    (exists_linearQDESolOn_icc A (a := min t₀ t) (b := max t₀ t)
      ⟨min_le_left t₀ t, le_max_left t₀ t⟩ (hA.mono (hI.uIcc_subset ht₀ ht)) ξ).choose_spec
  let Ψ : ℝ → (n → ℍ[ℝ]) := fun t ↦ if ht : t ∈ I then solAt t ht t else 0
  have hinit : Ψ t₀ = ξ := by
    rw [show Ψ t₀ = solAt t₀ ht₀ t₀ from dite_eq_left ht₀]; exact (hspec t₀ ht₀).2
  have hsol : IsLinearQDESolOn A I Ψ := fun t ht ↦ by
    refine hasDerivWithinAt_of_ordConnected_uIcc hI ht₀ ht
      fun u v _ hsub ht₀_uv _ S hSI hSsub htS ↦ ?_
    obtain ⟨φ, hφ_sol, hφ_init⟩ := exists_linearQDESolOn_icc A ht₀_uv (hA.mono hsub) ξ
    have heq_on : ∀ r ∈ S, Ψ r = φ r := fun r hrS ↦ by
      have hrI := hSI hrS
      have hsub_r : Icc (min t₀ r) (max t₀ r) ⊆ Icc u v :=
        ordConnected_Icc.uIcc_subset ht₀_uv (hSsub hrS)
      have heq_r := eqOn_of_isLinearQDESolOn_icc (a := min t₀ r) (b := max t₀ r)
        ⟨min_le_left t₀ r, le_max_left t₀ r⟩ (hA.mono (hsub_r.trans hsub)) (hspec r hrI).1
        (fun w hw ↦ (hφ_sol w (hsub_r hw)).mono hsub_r) ((hspec r hrI).2.trans hφ_init.symm)
      calc Ψ r = solAt r hrI r := dite_eq_left hrI
        _ = φ r := heq_r ⟨min_le_right _ _, le_max_right _ _⟩
    have hφt : HasDerivWithinAt φ (A t *ᵥ Ψ t) S t := by
      rw [heq_on t htS]; exact (hφ_sol t (hSsub htS)).mono hSsub
    exact hφt.congr heq_on (heq_on t htS)
  exact ⟨Ψ, hsol, hinit⟩

/-- Existence of a normal fundamental matrix on any order-connected interval `I` where `A` is
continuous and `t₀ ∈ I`. -/
theorem exists_normalFundamentalMatrixOn {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : ContinuousOn A I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    ∃ M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ], IsNormalFundamentalMatrixOn A I t₀ M := by
  obtain ⟨x₁, hx₁_sol, hx₁_init⟩ := exists_linearQDESolOn_of_ordConnected hI hA ht₀ ![1, 0]
  obtain ⟨x₂, hx₂_sol, hx₂_init⟩ := exists_linearQDESolOn_of_ordConnected hI hA ht₀ ![0, 1]
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ] := fun t ↦ colPairMatrix (x₁ t) (x₂ t)
  have hM_sol : IsQDESolutionMatrixOn A I M :=
    (isQDESolutionMatrixOn_colPairMatrix A I x₁ x₂).mpr ⟨hx₁_sol, hx₂_sol⟩
  have hM_init : M t₀ = 1 :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [M, hx₁_init, hx₂_init]
  exact ⟨M, isNormalFundamentalMatrixOn_of_isQDESolutionMatrixOn_eq_one hI hA hM_sol ht₀ hM_init⟩

/-- Global existence and uniqueness of the normal fundamental matrix at `t₀ : ℝ` for continuous
`A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ]`. -/
theorem existsUnique_normalFundamentalMatrix (A : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    (hA : Continuous A) (t₀ : ℝ) :
    ∃! M : ℝ → Matrix (Fin 2) (Fin 2) ℍ[ℝ], IsNormalFundamentalMatrix A t₀ M := by
  obtain ⟨M, hM⟩ := exists_normalFundamentalMatrixOn ordConnected_univ hA.continuousOn
    (Set.mem_univ t₀)
  refine ⟨M, (isNormalFundamentalMatrixOn_univ_iff A t₀ M).mp hM, fun Ψ hΨ ↦ ?_⟩
  exact eq_of_isNormalFundamentalMatrix hA ((isNormalFundamentalMatrixOn_univ_iff A t₀ M).mp hM) hΨ

/-! ### 3. Autonomous Systems, Diagonal Commuting Systems, and Example 1 -/

/-- `t ↦ NormedSpace.exp (t • A)` is a global solution matrix of `x'(t) = A x(t)`. -/
theorem isQDESolutionMatrix_exp_smul (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsQDESolutionMatrix (fun _ ↦ A) (fun t ↦ NormedSpace.exp (t • A)) := by
  rw [isQDESolutionMatrix_iff_hasDerivAt]; intro t
  have hlin : HasDerivAt (fun s : ℝ ↦ s • A) A t :=
    (hasDerivAt_quatMatrix_iff _ A t).mpr fun i j ↦ by
      simpa using (hasDerivAt_id t).smul_const (A i j)
  exact hasDerivAt_exp_quatMatrix_of_commute' hlin ((Commute.refl A).smul_left t)

/-- **Fundamental matrix of autonomous QDEs**: `t ↦ NormedSpace.exp (t • A)` is a global
fundamental matrix of `x'(t) = A x(t)`. -/
theorem isFundamentalMatrix_exp_smul (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsFundamentalMatrix (fun _ ↦ A) (fun t ↦ NormedSpace.exp (t • A)) := by
  refine (isFundamentalMatrix_iff_exists_quatDDet_ne_zero continuous_const
    (isQDESolutionMatrix_exp_smul A)).mpr ⟨0, ?_⟩
  simp only [zero_smul, NormedSpace.exp_zero, quatDDet_one, ne_eq, one_ne_zero, not_false_eq_true]

/-- **Normal fundamental matrix at `t₀`**: `t ↦ NormedSpace.exp ((t - t₀) • A)` is the unique
global normal fundamental matrix of `x'(t) = A x(t)` at `t₀`. -/
theorem isNormalFundamentalMatrix_exp_sub_smul (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (t₀ : ℝ) :
    IsNormalFundamentalMatrix (fun _ ↦ A) t₀ (fun t ↦ NormedSpace.exp ((t - t₀) • A)) := by
  have hsol : IsQDESolutionMatrix (fun _ ↦ A) (fun t ↦ NormedSpace.exp ((t - t₀) • A)) := by
    rw [isQDESolutionMatrix_iff_hasDerivAt]; intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ (s - t₀) • A) A t :=
      (hasDerivAt_quatMatrix_iff _ A t).mpr fun i j ↦ by
        simpa using ((hasDerivAt_id t).sub_const t₀).smul_const (A i j)
    exact hasDerivAt_exp_quatMatrix_of_commute' hlin ((Commute.refl A).smul_left (t - t₀))
  refine ⟨(isFundamentalMatrix_iff_exists_quatDDet_ne_zero continuous_const hsol).mpr ⟨t₀, ?_⟩, ?_⟩
  · simp only [sub_self, zero_smul, NormedSpace.exp_zero, quatDDet_one, ne_eq, one_ne_zero,
      not_false_eq_true]
  · simp only [sub_self, zero_smul, NormedSpace.exp_zero]

theorem exp_smul_quatMatrix_mul_ringInverse (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (t t₀ : ℝ) :
    NormedSpace.exp (t • A) * Ring.inverse (NormedSpace.exp (t₀ • A)) =
      NormedSpace.exp ((t - t₀) • A) := by
  have hL : NormedSpace.exp ((-t₀) • A) * NormedSpace.exp (t₀ • A) = 1 := by
    rw [← exp_quatMatrix_add_of_commute (((Commute.refl A).smul_left (-t₀)).smul_right t₀),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  have hR : NormedSpace.exp (t₀ • A) * NormedSpace.exp ((-t₀) • A) = 1 := by
    rw [← exp_quatMatrix_add_of_commute (((Commute.refl A).smul_left t₀).smul_right (-t₀)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  let u : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
    ⟨NormedSpace.exp (t₀ • A), NormedSpace.exp ((-t₀) • A), hR, hL⟩
  have hinv : Ring.inverse (NormedSpace.exp (t₀ • A)) = NormedSpace.exp ((-t₀) • A) :=
    Ring.inverse_unit u
  rw [hinv, ← exp_quatMatrix_add_of_commute (((Commute.refl A).smul_left t).smul_right (-t₀)),
    ← add_smul, ← sub_eq_add_neg]

theorem existsUnique_eq_exp_smul_mulVec_of_isLinearQDESol (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    {x : ℝ → Fin 2 → ℍ[ℝ]} (hx : IsLinearQDESol (fun _ ↦ A) x) :
    ∃! q : Fin 2 → ℍ[ℝ], ∀ t : ℝ, x t = NormedSpace.exp (t • A) *ᵥ q :=
  existsUnique_eq_mulVec_of_isFundamentalMatrix continuous_const (isFundamentalMatrix_exp_smul A) hx

theorem exists_eq_exp_smul_mulVec_of_isLinearQDESol (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    {x : ℝ → Fin 2 → ℍ[ℝ]} (hx : IsLinearQDESol (fun _ ↦ A) x) :
    ∃ q : Fin 2 → ℍ[ℝ], ∀ t : ℝ, x t = NormedSpace.exp (t • A) *ᵥ q :=
  (existsUnique_eq_exp_smul_mulVec_of_isLinearQDESol A hx).exists

/-- **Autonomous IVP solution formula**: if `x` solves `x'(t) = A x(t)` with `x t₀ = x₀`, then
`x t = NormedSpace.exp ((t - t₀) • A) *ᵥ x₀` for all `t : ℝ`. -/
theorem eq_exp_sub_smul_mulVec_of_isLinearQDESol (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    {t₀ : ℝ} {x : ℝ → Fin 2 → ℍ[ℝ]} (hx : IsLinearQDESol (fun _ ↦ A) x)
    {x₀ : Fin 2 → ℍ[ℝ]} (hx₀ : x t₀ = x₀) (t : ℝ) :
    x t = NormedSpace.exp ((t - t₀) • A) *ᵥ x₀ := by
  rw [← exp_smul_quatMatrix_mul_ringInverse A t t₀]
  exact eq_mul_ringInverse_mulVec_of_isFundamentalMatrix continuous_const
    (isFundamentalMatrix_exp_smul A) t₀ hx hx₀ t

/-- Counterexample witnessing an undefined shift `s ≠ t₀` in the autonomous IVP formula: for
`A = 1`, `t₀ = 0`, `s = 1`, and `x₀ = ![1, 0]`, the IVP solution `x` satisfies
`x 0 = x₀ ≠ exp((0 - 1) • 1) *ᵥ x₀`. -/
theorem exists_constQDE_ivp_ne_exp_sub_wrong_shift :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (t₀ s : ℝ) (x : ℝ → Fin 2 → ℍ[ℝ])
      (x₀ : Fin 2 → ℍ[ℝ]),
      IsLinearQDESol (fun _ ↦ A) x ∧ x t₀ = x₀ ∧
        x 0 ≠ NormedSpace.exp ((0 - s) • A) *ᵥ x₀ := by
  let A : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := 1
  let x₀ : Fin 2 → ℍ[ℝ] := ![1, 0]
  let x : ℝ → Fin 2 → ℍ[ℝ] := fun t ↦ NormedSpace.exp (t • A) *ᵥ x₀
  refine ⟨A, 0, 1, x, x₀,
    isLinearQDESol_mulVec (isQDESolutionMatrix_exp_smul A) x₀, by simp [x], fun h ↦ ?_⟩
  have h0 := congr_fun h 0
  have hexp : NormedSpace.exp (((0 - 1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]))) =
      Matrix.diagonal (fun _ : Fin 2 ↦ NormedSpace.exp ((-1 : ℝ) • (1 : ℍ[ℝ]))) := by
    rw [show (0 - 1 : ℝ) = -1 by norm_num, ← Matrix.diagonal_one, exp_smul_diagonal_quat]
  have hx0 : x 0 0 = 1 := by simp [x, x₀]
  rw [hx0, hexp] at h0
  simp only [x₀, Matrix.mulVec_diagonal, Matrix.cons_val_zero, mul_one] at h0
  have hnorm := congrArg norm h0
  have he1 : ‖NormedSpace.exp ((-1 : ℝ) • (1 : ℍ[ℝ]))‖ = Real.exp (-1) := by
    rw [Quaternion.norm_exp]; simp [← Real.exp_eq_exp_ℝ, abs_of_pos (Real.exp_pos _)]
  rw [norm_one, he1] at hnorm
  exact (Real.exp_lt_one_iff.mpr (by norm_num)).ne hnorm.symm

private theorem hasDerivWithinAt_intervalIntegral_of_continuousOn_ordConnected {I : Set ℝ}
    (hI : I.OrdConnected) {f : ℝ → ℍ[ℝ]} (hf : ContinuousOn f I) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, f s) (f t) I t := by
  refine hasDerivWithinAt_of_ordConnected_uIcc hI ht₀ ht
    fun u v huv hsub ht₀_uv _ S _ hSsub htS ↦ ?_
  let g : ℝ → ℍ[ℝ] := fun τ ↦ f (projIcc u v huv τ)
  have hg : Continuous g := (hf.mono hsub).comp_continuous
    (continuous_subtype_val.comp (continuous_projIcc (h := huv))) fun τ ↦ (projIcc u v huv τ).2
  have hprim : HasDerivAt (fun r ↦ ∫ τ in t₀..r, g τ) (f t) t := by
    simpa only [g, projIcc_of_mem huv (hSsub htS)] using
      (hg.integral_hasStrictDerivAt t₀ t).hasDerivAt
  have heq_on : ∀ r ∈ S, ∫ τ in t₀..r, f τ = ∫ τ in t₀..r, g τ := fun r hrS ↦
    intervalIntegral.integral_congr fun τ hτ ↦ by
      simp only [g, projIcc_of_mem huv (uIcc_subset_Icc ht₀_uv (hSsub hrS) hτ)]
  exact hprim.hasDerivWithinAt.congr heq_on (heq_on t htS)

/-- Diagonal fundamental matrix `diag(exp(∫_{t₀}^t a₁(s) ds), exp(∫_{t₀}^t a₂(s) ds))` for the
commuting nonautonomous diagonal system. -/
noncomputable def diagIntegralFundMatrix (a₁ a₂ : ℝ → ℍ[ℝ]) (t₀ t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  Matrix.diagonal ![NormedSpace.exp (∫ s in t₀..t, a₁ s), NormedSpace.exp (∫ s in t₀..t, a₂ s)]

theorem diagIntegralFundMatrix_def (a₁ a₂ : ℝ → ℍ[ℝ]) (t₀ t : ℝ) :
    diagIntegralFundMatrix a₁ a₂ t₀ t = Matrix.diagonal
      ![NormedSpace.exp (∫ s in t₀..t, a₁ s), NormedSpace.exp (∫ s in t₀..t, a₂ s)] := rfl

@[simp, grind =] theorem diagIntegralFundMatrix_apply (a₁ a₂ : ℝ → ℍ[ℝ]) (t₀ t : ℝ)
    (i j : Fin 2) :
    diagIntegralFundMatrix a₁ a₂ t₀ t i j = if i = j then
      if i = 0 then NormedSpace.exp (∫ s in t₀..t, a₁ s)
      else NormedSpace.exp (∫ s in t₀..t, a₂ s) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [diagIntegralFundMatrix_def]

@[simp] theorem diagIntegralFundMatrix_self (a₁ a₂ : ℝ → ℍ[ℝ]) (t₀ : ℝ) :
    diagIntegralFundMatrix a₁ a₂ t₀ t₀ = 1 :=
  Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp

private lemma continuousOn_diagonal_fin_two {I : Set ℝ} {a₁ a₂ : ℝ → ℍ[ℝ]}
    (ha₁ : ContinuousOn a₁ I) (ha₂ : ContinuousOn a₂ I) :
    ContinuousOn (fun t ↦ Matrix.diagonal ![a₁ t, a₂ t]) I := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact (continuousOn_iff_continuous_domRestrict.mp ha₁ : Continuous (I.domRestrict a₁))
  · exact continuous_const
  · exact continuous_const
  · exact (continuousOn_iff_continuous_domRestrict.mp ha₂ : Continuous (I.domRestrict a₂))

/-- **Normal fundamental matrix of commuting diagonal QDEs**: if `a₁, a₂` are continuous on an
order-connected interval `I` containing `t₀` and `aᵢ(t)` commutes with `∫ s in t₀..t, aᵢ(s)` on
`I`, then `diagIntegralFundMatrix a₁ a₂ t₀` is a normal fundamental matrix of `diag(a₁, a₂)` on
`I` at `t₀`. -/
theorem isNormalFundamentalMatrixOn_diagIntegralFundMatrix {I : Set ℝ} (hI : I.OrdConnected)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {a₁ a₂ : ℝ → ℍ[ℝ]} (ha₁ : ContinuousOn a₁ I)
    (ha₂ : ContinuousOn a₂ I)
    (hcomm₁ : ∀ t ∈ I, Commute (a₁ t) (∫ s in t₀..t, a₁ s))
    (hcomm₂ : ∀ t ∈ I, Commute (a₂ t) (∫ s in t₀..t, a₂ s)) :
    IsNormalFundamentalMatrixOn (fun t ↦ Matrix.diagonal ![a₁ t, a₂ t]) I t₀
      (diagIntegralFundMatrix a₁ a₂ t₀) := by
  have hsol : IsQDESolutionMatrixOn (fun t ↦ Matrix.diagonal ![a₁ t, a₂ t]) I
      (diagIntegralFundMatrix a₁ a₂ t₀) := by
    rw [isQDESolutionMatrixOn_iff_hasDerivWithinAt]; intro t ht
    rw [hasDerivWithinAt_quatMatrix_iff]
    have hd₁ : HasDerivWithinAt (fun u ↦ NormedSpace.exp (∫ s in t₀..u, a₁ s))
        (a₁ t * NormedSpace.exp (∫ s in t₀..t, a₁ s)) I t :=
      (hasDerivWithinAt_exp_quat_of_commute
        (hasDerivWithinAt_intervalIntegral_of_continuousOn_ordConnected hI ha₁ ht₀ ht)
        (hcomm₁ t ht).symm).congr_deriv (hcomm₁ t ht).symm.exp_left.eq
    have hd₂ : HasDerivWithinAt (fun u ↦ NormedSpace.exp (∫ s in t₀..u, a₂ s))
        (a₂ t * NormedSpace.exp (∫ s in t₀..t, a₂ s)) I t :=
      (hasDerivWithinAt_exp_quat_of_commute
        (hasDerivWithinAt_intervalIntegral_of_continuousOn_ordConnected hI ha₂ ht₀ ht)
        (hcomm₂ t ht).symm).congr_deriv (hcomm₂ t ht).symm.exp_left.eq
    intro i j; fin_cases i <;> fin_cases j
    · simpa [Matrix.mul_apply] using hd₁
    · simpa [Matrix.mul_apply] using hasDerivWithinAt_const t I (0 : ℍ[ℝ])
    · simpa [Matrix.mul_apply] using hasDerivWithinAt_const t I (0 : ℍ[ℝ])
    · simpa [Matrix.mul_apply] using hd₂
  exact isNormalFundamentalMatrixOn_of_isQDESolutionMatrixOn_eq_one hI
    (continuousOn_diagonal_fin_two ha₁ ha₂) hsol ht₀ (diagIntegralFundMatrix_self a₁ a₂ t₀)

/-- Initial-value solution formula `x(t) = diagIntegralFundMatrix a₁ a₂ t₀ t *ᵥ x₀` for
commuting nonautonomous diagonal QDEs on an order-connected interval `I`. -/
theorem eqOn_diagIntegralFundMatrix_mulVec {I : Set ℝ} (hI : I.OrdConnected) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) {a₁ a₂ : ℝ → ℍ[ℝ]} (ha₁ : ContinuousOn a₁ I) (ha₂ : ContinuousOn a₂ I)
    (hcomm₁ : ∀ t ∈ I, Commute (a₁ t) (∫ s in t₀..t, a₁ s))
    (hcomm₂ : ∀ t ∈ I, Commute (a₂ t) (∫ s in t₀..t, a₂ s))
    {x : ℝ → Fin 2 → ℍ[ℝ]} (hx : IsLinearQDESolOn (fun t ↦ Matrix.diagonal ![a₁ t, a₂ t]) I x)
    {x₀ : Fin 2 → ℍ[ℝ]} (hx₀ : x t₀ = x₀) :
    ∀ t ∈ I, x t = diagIntegralFundMatrix a₁ a₂ t₀ t *ᵥ x₀ := by
  have hnorm := isNormalFundamentalMatrixOn_diagIntegralFundMatrix hI ht₀ ha₁ ha₂ hcomm₁ hcomm₂
  intro t ht
  have heq := eqOn_mul_ringInverse_mulVec_of_isFundamentalMatrixOn hI
    (continuousOn_diagonal_fin_two ha₁ ha₂) hnorm.1 ht₀ hx hx₀ t ht
  simpa only [hnorm.2.2, Ring.inverse_one, Matrix.mul_one] using heq

theorem isNormalFundamentalMatrix_diagIntegralFundMatrix (t₀ : ℝ) {a₁ a₂ : ℝ → ℍ[ℝ]}
    (ha₁ : Continuous a₁) (ha₂ : Continuous a₂)
    (hcomm₁ : ∀ t : ℝ, Commute (a₁ t) (∫ s in t₀..t, a₁ s))
    (hcomm₂ : ∀ t : ℝ, Commute (a₂ t) (∫ s in t₀..t, a₂ s)) :
    IsNormalFundamentalMatrix (fun t ↦ Matrix.diagonal ![a₁ t, a₂ t]) t₀
      (diagIntegralFundMatrix a₁ a₂ t₀) :=
  (isNormalFundamentalMatrixOn_univ_iff _ t₀ _).mp
    (isNormalFundamentalMatrixOn_diagIntegralFundMatrix ordConnected_univ (Set.mem_univ t₀)
      ha₁.continuousOn ha₂.continuousOn (fun t _ ↦ hcomm₁ t) (fun t _ ↦ hcomm₂ t))

/-- Upper-triangular non-commuting coefficient matrix `[[i, 1], [0, j]]`. -/
def ex1Coeff : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of fun i j : Fin 2 ↦
  if i = 0 ∧ j = 0 then quatI else if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then quatJ else 0
theorem ex1Coeff_def : ex1Coeff = Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then quatI else if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 1 then quatJ else 0 := rfl
@[simp, grind =] theorem ex1Coeff_apply (i j : Fin 2) : ex1Coeff i j =
    if i = 0 ∧ j = 0 then quatI else if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 1 then quatJ else 0 := rfl
private lemma ex1Coeff_00 : ex1Coeff 0 0 = quatI := rfl
private lemma ex1Coeff_01 : ex1Coeff 0 1 = 1 := rfl

/-- Explicit upper-triangular matrix curve
`[[exp(i t), exp(i t) ∫_{t₀}^t exp(-i s) exp(j s) ds], [0, exp(j t)]]`. -/
noncomputable def ex1FundMatrix (t₀ t : ℝ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then NormedSpace.exp (t • quatI)
    else if i = 0 ∧ j = 1 then NormedSpace.exp (t • quatI) *
      ∫ s in t₀..t, NormedSpace.exp ((-s) • quatI) * NormedSpace.exp (s • quatJ)
    else if i = 1 ∧ j = 1 then NormedSpace.exp (t • quatJ) else 0
theorem ex1FundMatrix_def (t₀ t : ℝ) : ex1FundMatrix t₀ t = Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then NormedSpace.exp (t • quatI)
    else if i = 0 ∧ j = 1 then NormedSpace.exp (t • quatI) *
      ∫ s in t₀..t, NormedSpace.exp ((-s) • quatI) * NormedSpace.exp (s • quatJ)
    else if i = 1 ∧ j = 1 then NormedSpace.exp (t • quatJ) else 0 := rfl
@[simp, grind =] theorem ex1FundMatrix_apply (t₀ t : ℝ) (i j : Fin 2) : ex1FundMatrix t₀ t i j =
    if i = 0 ∧ j = 0 then NormedSpace.exp (t • quatI)
    else if i = 0 ∧ j = 1 then NormedSpace.exp (t • quatI) *
      ∫ s in t₀..t, NormedSpace.exp ((-s) • quatI) * NormedSpace.exp (s • quatJ)
    else if i = 1 ∧ j = 1 then NormedSpace.exp (t • quatJ) else 0 := rfl
private lemma ex1FundMatrix_01 (t₀ t : ℝ) :
    ex1FundMatrix t₀ t 0 1 = NormedSpace.exp (t • quatI) *
      ∫ s in t₀..t, NormedSpace.exp ((-s) • quatI) * NormedSpace.exp (s • quatJ) := rfl
private lemma ex1FundMatrix_11 (t₀ t : ℝ) :
    ex1FundMatrix t₀ t 1 1 = NormedSpace.exp (t • quatJ) := rfl

/-- `ex1FundMatrix t₀` is a global solution matrix of `x'(t) = ex1Coeff *ᵥ x(t)` for every
`t₀`. -/
theorem isQDESolutionMatrix_ex1FundMatrix (t₀ : ℝ) :
    IsQDESolutionMatrix (fun _ ↦ ex1Coeff) (ex1FundMatrix t₀) := by
  let _ : NormedAlgebra ℚ ℍ[ℝ] := NormedAlgebra.restrictScalars ℚ ℝ ℍ[ℝ]
  rw [isQDESolutionMatrix_iff_hasDerivAt]; intro t; rw [hasDerivAt_quatMatrix_iff]
  have hf_cont : Continuous (fun s : ℝ ↦
      NormedSpace.exp ((-s) • quatI) * NormedSpace.exp (s • quatJ)) :=
    (NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)).mul
      (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))
  have hprim := (hf_cont.integral_hasStrictDerivAt t₀ t).hasDerivAt
  have hmul_cancel : NormedSpace.exp (t • quatI) *
      (NormedSpace.exp ((-t) • quatI) * NormedSpace.exp (t • quatJ)) =
      NormedSpace.exp (t • quatJ) := by
    rw [← mul_assoc, ← exp_quat_add_of_commute (((Commute.refl quatI).smul_left t).smul_right (-t)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, one_mul]
  have hd01 : HasDerivAt (fun u ↦ ex1FundMatrix t₀ u 0 1)
      (quatI * ex1FundMatrix t₀ t 0 1 + ex1FundMatrix t₀ t 1 1) t := by
    have hprod := (hasDerivAt_exp_smul_quat' quatI t).fun_mul hprim
    simpa only [ex1FundMatrix_01, ex1FundMatrix_11, mul_assoc, hmul_cancel] using hprod
  intro i j; fin_cases i <;> fin_cases j
  · change HasDerivAt (fun u ↦ ex1FundMatrix t₀ u 0 0) ((ex1Coeff * ex1FundMatrix t₀ t) 0 0) t
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_exp_smul_quat' quatI t
  · change HasDerivAt (fun u ↦ ex1FundMatrix t₀ u 0 1) ((ex1Coeff * ex1FundMatrix t₀ t) 0 1) t
    rw [Matrix.mul_apply, Fin.sum_univ_two, ex1Coeff_00, ex1Coeff_01, one_mul]; exact hd01
  · change HasDerivAt (fun u ↦ ex1FundMatrix t₀ u 1 0) ((ex1Coeff * ex1FundMatrix t₀ t) 1 0) t
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const t (0 : ℍ[ℝ])
  · change HasDerivAt (fun u ↦ ex1FundMatrix t₀ u 1 1) ((ex1Coeff * ex1FundMatrix t₀ t) 1 1) t
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_exp_smul_quat' quatJ t

private lemma norm_exp_smul_pure_im {q : ℍ[ℝ]} (hq : q.re = 0) (t : ℝ) :
    ‖NormedSpace.exp (t • q)‖ = 1 := by
  rw [Quaternion.norm_exp]; simp [hq]

theorem quatDDet_ex1FundMatrix_self (t₀ : ℝ) : quatDDet (ex1FundMatrix t₀ t₀) = 1 := by
  rw [quatDDet_apply]
  have h01 : ex1FundMatrix t₀ t₀ 0 1 = 0 := by simp
  have h10 : ex1FundMatrix t₀ t₀ 1 0 = 0 := rfl
  have h00 : ‖ex1FundMatrix t₀ t₀ 0 0‖ = 1 := norm_exp_smul_pure_im quatI_re t₀
  have h11 : ‖ex1FundMatrix t₀ t₀ 1 1‖ = 1 := norm_exp_smul_pure_im quatJ_re t₀
  rw [h01, h10, h00, h11]; norm_num

theorem quatDDet_ex1FundMatrix (t₀ t : ℝ) : quatDDet (ex1FundMatrix t₀ t) = 1 := by
  have hliouv := quatDDet_eq_exp_integral_trace_of_isQDESolutionMatrixOn ordConnected_univ
    continuousOn_const ((isQDESolutionMatrix_ex1FundMatrix t₀).isQDESolutionMatrixOn Set.univ)
    (Set.mem_univ t₀) (Set.mem_univ t)
  have htr : (ex1Coeff + ex1Coeffᴴ).trace.re = 0 := by
    rw [re_trace_add_conjTranspose]; simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  simp only [htr, intervalIntegral.integral_zero, Real.exp_zero, one_mul,
    quatDDet_ex1FundMatrix_self] at hliouv
  exact hliouv

/-- `ex1FundMatrix t₀` is a global fundamental matrix of `x'(t) = ex1Coeff *ᵥ x(t)` for every
`t₀ : ℝ`. -/
theorem isFundamentalMatrix_ex1FundMatrix (t₀ : ℝ) :
    IsFundamentalMatrix (fun _ ↦ ex1Coeff) (ex1FundMatrix t₀) :=
  (isFundamentalMatrix_iff_exists_quatDDet_ne_zero continuous_const
    (isQDESolutionMatrix_ex1FundMatrix t₀)).mpr ⟨t₀, by
      rw [quatDDet_ex1FundMatrix_self]; exact one_ne_zero⟩

theorem isNormalFundamentalMatrix_ex1FundMatrix_zero :
    IsNormalFundamentalMatrix (fun _ ↦ ex1Coeff) 0 (ex1FundMatrix 0) :=
  ⟨isFundamentalMatrix_ex1FundMatrix 0,
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩

theorem ex1FundMatrix_zero_eq_exp_smul (t : ℝ) :
    ex1FundMatrix 0 t = NormedSpace.exp (t • ex1Coeff) :=
  congr_fun (eq_of_isNormalFundamentalMatrix continuous_const
    (by simpa only [sub_zero] using isNormalFundamentalMatrix_exp_sub_smul ex1Coeff 0)
    isNormalFundamentalMatrix_ex1FundMatrix_zero) t

/-! ### 4. Algorithms for Constant-Coefficient Systems -/

/-- **Diagonal exponential algorithm**: `t ↦ Matrix.diagonal (fun i ↦ exp(t • d i))` is the
normal fundamental matrix at `0` for `x'(t) = Matrix.diagonal d *ᵥ x(t)`. -/
theorem isNormalFundamentalMatrix_exp_smul_diagonal (d : Fin 2 → ℍ[ℝ]) :
    IsNormalFundamentalMatrix (fun _ ↦ Matrix.diagonal d) 0
      (fun t ↦ Matrix.diagonal (fun i ↦ NormedSpace.exp (t • d i))) := by
  have heq : (fun t : ℝ ↦ Matrix.diagonal (fun i ↦ NormedSpace.exp (t • d i))) =
      fun t : ℝ ↦ NormedSpace.exp ((t - 0) • Matrix.diagonal d) :=
    funext fun t ↦ by rw [sub_zero, exp_smul_diagonal_quat_fin_two]
  rw [heq]; exact isNormalFundamentalMatrix_exp_sub_smul (Matrix.diagonal d) 0

/-- **Jordan-block exponential algorithm**: `t ↦ exp(t • quatJordanBlockTwo q)` is the normal
fundamental matrix at `0` for `quatJordanBlockTwo q`. -/
theorem isNormalFundamentalMatrix_exp_smul_quatJordanBlockTwo (q : ℍ[ℝ]) :
    IsNormalFundamentalMatrix (fun _ ↦ quatJordanBlockTwo q) 0
      (fun t ↦ Matrix.diagonal (fun _ : Fin 2 ↦ NormedSpace.exp (t • q)) *
        Matrix.of (fun i j : Fin 2 ↦
          if i = j then 1 else if i = 0 ∧ j = 1 then (t : ℍ[ℝ]) else 0)) := by
  have heq : (fun t : ℝ ↦ Matrix.diagonal (fun _ : Fin 2 ↦ NormedSpace.exp (t • q)) *
      Matrix.of (fun i j : Fin 2 ↦
        if i = j then 1 else if i = 0 ∧ j = 1 then (t : ℍ[ℝ]) else 0)) =
      fun t : ℝ ↦ NormedSpace.exp ((t - 0) • quatJordanBlockTwo q) :=
    funext fun t ↦ by rw [sub_zero, exp_smul_quatJordanBlockTwo]
  rw [heq]; exact isNormalFundamentalMatrix_exp_sub_smul (quatJordanBlockTwo q) 0

/-- Quaternionic Jordan block coefficient matrix `[[k, 1], [0, k]] = quatJordanBlockTwo quatK`. -/
def ex2Coeff : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := quatJordanBlockTwo quatK
theorem ex2Coeff_def : ex2Coeff = quatJordanBlockTwo quatK := rfl
@[simp, grind =] theorem ex2Coeff_apply (i j : Fin 2) :
    ex2Coeff i j = if i = j then quatK else if i = 0 ∧ j = 1 then 1 else 0 :=
  quatJordanBlockTwo_apply quatK i j

/-- Explicit Jordan-block fundamental matrix `[[exp(k t), t * exp(k t)], [0, exp(k t)]]`. -/
noncomputable def ex2FundMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then NormedSpace.exp (t • quatK)
    else if i = 0 ∧ j = 1 then (t : ℍ[ℝ]) * NormedSpace.exp (t • quatK)
    else if i = 1 ∧ j = 1 then NormedSpace.exp (t • quatK) else 0
theorem ex2FundMatrix_def (t : ℝ) : ex2FundMatrix t = Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then NormedSpace.exp (t • quatK)
    else if i = 0 ∧ j = 1 then (t : ℍ[ℝ]) * NormedSpace.exp (t • quatK)
    else if i = 1 ∧ j = 1 then NormedSpace.exp (t • quatK) else 0 := rfl
@[simp, grind =] theorem ex2FundMatrix_apply (t : ℝ) (i j : Fin 2) : ex2FundMatrix t i j =
    if i = 0 ∧ j = 0 then NormedSpace.exp (t • quatK)
    else if i = 0 ∧ j = 1 then (t : ℍ[ℝ]) * NormedSpace.exp (t • quatK)
    else if i = 1 ∧ j = 1 then NormedSpace.exp (t • quatK) else 0 := rfl

theorem exp_smul_ex2Coeff_eq_ex2FundMatrix (t : ℝ) :
    NormedSpace.exp (t • ex2Coeff) = ex2FundMatrix t := by
  rw [ex2Coeff_def, exp_smul_quatJordanBlockTwo]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Quaternion.coe_commutes]

/-- `ex2FundMatrix` is a global fundamental matrix of `x'(t) = ex2Coeff *ᵥ x(t)`. -/
theorem isFundamentalMatrix_ex2FundMatrix :
    IsFundamentalMatrix (fun _ ↦ ex2Coeff) ex2FundMatrix := by
  rw [show ex2FundMatrix = fun t ↦ NormedSpace.exp (t • ex2Coeff) from
    funext fun t ↦ (exp_smul_ex2Coeff_eq_ex2FundMatrix t).symm]
  exact isFundamentalMatrix_exp_smul ex2Coeff

theorem isNormalFundamentalMatrix_ex2FundMatrix :
    IsNormalFundamentalMatrix (fun _ ↦ ex2Coeff) 0 ex2FundMatrix := by
  rw [show ex2FundMatrix = fun t ↦ NormedSpace.exp ((t - 0) • ex2Coeff) from
    funext fun t ↦ by rw [sub_zero, exp_smul_ex2Coeff_eq_ex2FundMatrix]]
  exact isNormalFundamentalMatrix_exp_sub_smul ex2Coeff 0

/-- Equivalence between `AreRightLinearlyIndependentOn Set.univ` for constant vector curves and
`LinearIndependent ℍ[ℝ]ᵐᵒᵖ ![q₁, q₂]`. -/
theorem areRightLinearlyIndependentOn_const_iff_linearIndependent (q₁ q₂ : Fin 2 → ℍ[ℝ]) :
    AreRightLinearlyIndependentOn Set.univ (fun _ ↦ q₁) (fun _ ↦ q₂) ↔
      LinearIndependent ℍ[ℝ]ᵐᵒᵖ ![q₁, q₂] := by
  rw [areRightLinearlyIndependentOn_iff_linearIndependent]
  have hconst : ![Set.univ.domRestrict (fun _ : ℝ ↦ q₁),
      Set.univ.domRestrict (fun _ : ℝ ↦ q₂)] =
      fun j : Fin 2 ↦ fun _ : Set.univ ↦ ![q₁, q₂] j := by
    funext j ⟨_, _⟩ i; fin_cases j <;> rfl
  rw [hconst, Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  refine ⟨fun h g hg ↦ h g ?_, fun h g hg ↦ h g ?_⟩
  · funext ⟨_, _⟩ i
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using congr_fun hg i
  · funext i
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using
      congr_fun (congr_fun hg ⟨0, Set.mem_univ 0⟩) i

theorem linearIndependent_op_fin_two_iff_quatDDet_ne_zero (q₁ q₂ : Fin 2 → ℍ[ℝ]) :
    LinearIndependent ℍ[ℝ]ᵐᵒᵖ ![q₁, q₂] ↔ quatDDet (colPairMatrix q₁ q₂) ≠ 0 := by
  rw [← areRightLinearlyIndependentOn_const_iff_linearIndependent,
    ← not_areRightLinearlyDependentOn_iff, areRightLinearlyDependentOn_iff, ne_eq,
    ← exists_ne_zero_mulVec_eq_zero_iff_quatDDet_eq_zero]
  refine not_congr ⟨fun ⟨c₁, c₂, hne, hrel⟩ ↦ ?_, fun ⟨c, hcne, hMc⟩ ↦ ?_⟩
  · refine ⟨![c₁, c₂], fun h0 ↦ hne.elim
      (fun h1 ↦ h1 (congr_fun h0 0)) (fun h2 ↦ h2 (congr_fun h0 1)), ?_⟩
    rw [colPairMatrix_mulVec]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hrel 0 (Set.mem_univ 0)
  · refine ⟨c 0, c 1, ?_, fun _ _ ↦ by simpa only [colPairMatrix_mulVec] using hMc⟩
    by_contra hboth; rw [not_or, not_ne_iff, not_ne_iff] at hboth
    exact hcne (funext fun i ↦ by fin_cases i <;> [exact hboth.1; exact hboth.2])

/-- **Right-eigenmode fundamental matrix (`LinearIndependent` form)**: if `(q₁, μ₁)` and
`(q₂, μ₂)` are right eigenpairs of `A` with `q₁, q₂` right linearly independent over `ℍ[ℝ]`,
then `t ↦ colPairMatrix (fun i ↦ q₁ i * exp(t μ₁)) (fun i ↦ q₂ i * exp(t μ₂))` is a global
fundamental matrix of `x'(t) = A x(t)`. -/
theorem isFundamentalMatrix_rightEigenpairs_of_linearIndependent
    {A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} {q₁ q₂ : Fin 2 → ℍ[ℝ]} {μ₁ μ₂ : ℍ[ℝ]}
    (heig₁ : Matrix.IsRightEigenpair A q₁ μ₁) (heig₂ : Matrix.IsRightEigenpair A q₂ μ₂)
    (hli : LinearIndependent ℍ[ℝ]ᵐᵒᵖ ![q₁, q₂]) :
    IsFundamentalMatrix (fun _ ↦ A)
      (fun t ↦ colPairMatrix (fun i ↦ q₁ i * NormedSpace.exp (t • μ₁))
        (fun i ↦ q₂ i * NormedSpace.exp (t • μ₂))) := by
  have hsol : IsQDESolutionMatrix (fun _ ↦ A)
      (fun t ↦ colPairMatrix (fun i ↦ q₁ i * NormedSpace.exp (t • μ₁))
        (fun i ↦ q₂ i * NormedSpace.exp (t • μ₂))) :=
    (isQDESolutionMatrix_colPairMatrix (fun _ ↦ A) _ _).mpr
      ⟨hasDerivAt_rightEigenpair_exp heig₁, hasDerivAt_rightEigenpair_exp heig₂⟩
  refine (isFundamentalMatrix_iff_exists_quatDDet_ne_zero continuous_const hsol).mpr ⟨0, ?_⟩
  simpa only [zero_smul, NormedSpace.exp_zero, mul_one] using
    (linearIndependent_op_fin_two_iff_quatDDet_ne_zero q₁ q₂).mp hli

theorem isFundamentalMatrix_rightEigenpairs_of_areRightLinearlyIndependentOn
    {A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} {q₁ q₂ : Fin 2 → ℍ[ℝ]} {μ₁ μ₂ : ℍ[ℝ]}
    (heig₁ : Matrix.IsRightEigenpair A q₁ μ₁) (heig₂ : Matrix.IsRightEigenpair A q₂ μ₂)
    (hli : AreRightLinearlyIndependentOn Set.univ (fun _ ↦ q₁) (fun _ ↦ q₂)) :
    IsFundamentalMatrix (fun _ ↦ A)
      (fun t ↦ colPairMatrix (fun i ↦ q₁ i * NormedSpace.exp (t • μ₁))
        (fun i ↦ q₂ i * NormedSpace.exp (t • μ₂))) :=
  isFundamentalMatrix_rightEigenpairs_of_linearIndependent heig₁ heig₂
    ((areRightLinearlyIndependentOn_const_iff_linearIndependent q₁ q₂).mp hli)

/-- **Non-conjugate eigenmode fundamental matrix**: if `(q₁, μ₁)` and `(q₂, μ₂)` are right
eigenpairs of `A` with `¬ Quaternion.IsQuatSimilar μ₁ μ₂`, then
`t ↦ colPairMatrix (fun i ↦ q₁ i * exp(t μ₁)) (fun i ↦ q₂ i * exp(t μ₂))` is a global
fundamental matrix of `x'(t) = A x(t)`. -/
theorem isFundamentalMatrix_rightEigenpairs_of_not_isQuatSimilar
    {A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} {q₁ q₂ : Fin 2 → ℍ[ℝ]} {μ₁ μ₂ : ℍ[ℝ]}
    (heig₁ : Matrix.IsRightEigenpair A q₁ μ₁) (heig₂ : Matrix.IsRightEigenpair A q₂ μ₂)
    (hsim : ¬ Quaternion.IsQuatSimilar μ₁ μ₂) :
    IsFundamentalMatrix (fun _ ↦ A)
      (fun t ↦ colPairMatrix (fun i ↦ q₁ i * NormedSpace.exp (t • μ₁))
        (fun i ↦ q₂ i * NormedSpace.exp (t • μ₂))) := by
  refine isFundamentalMatrix_rightEigenpairs_of_areRightLinearlyIndependentOn heig₁ heig₂ ?_
  rw [areRightLinearlyIndependentOn_iff]
  exact fun _ _ hrel ↦ eq_zero_of_rightEigenpairs_not_similar_two heig₁ heig₂ hsim
    (hrel 0 (Set.mem_univ 0))

/-- Upper-triangular matrix `[[i, j], [0, i + j]]` with non-similar diagonal entries. -/
def ex3Coeff : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of fun i j : Fin 2 ↦
  if i = 0 ∧ j = 0 then quatI else if i = 0 ∧ j = 1 then quatJ
  else if i = 1 ∧ j = 1 then quatI + quatJ else 0
theorem ex3Coeff_def : ex3Coeff = Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then quatI else if i = 0 ∧ j = 1 then quatJ
    else if i = 1 ∧ j = 1 then quatI + quatJ else 0 := rfl
@[simp, grind =] theorem ex3Coeff_apply (i j : Fin 2) : ex3Coeff i j =
    if i = 0 ∧ j = 0 then quatI else if i = 0 ∧ j = 1 then quatJ
    else if i = 1 ∧ j = 1 then quatI + quatJ else 0 := rfl

theorem ex3Coeff_isUpperTriangular : ex3Coeff.IsUpperTriangular := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all [ex3Coeff_apply]

theorem quatI_mem_rightEigenvalues_ex3Coeff : quatI ∈ ex3Coeff.rightEigenvalues := by
  have h00 : ex3Coeff 0 0 = quatI := by simp
  rw [← h00]; exact diag_mem_rightEigenvalues_of_isUpperTriangular ex3Coeff_isUpperTriangular 0

theorem quatI_add_quatJ_mem_rightEigenvalues_ex3Coeff :
    quatI + quatJ ∈ ex3Coeff.rightEigenvalues := by
  have h11 : ex3Coeff 1 1 = quatI + quatJ := by simp
  rw [← h11]; exact diag_mem_rightEigenvalues_of_isUpperTriangular ex3Coeff_isUpperTriangular 1

theorem not_isQuatSimilar_quatI_add_quatJ : ¬ Quaternion.IsQuatSimilar quatI (quatI + quatJ) := by
  rw [Quaternion.isQuatSimilar_iff_re_eq_and_normSq_eq]; rintro ⟨_, hns⟩
  have h1 : Quaternion.normSq quatI = 1 := normSq_quatI
  have h2 : Quaternion.normSq (quatI + quatJ) = 2 := by simp [Quaternion.normSq_def']; norm_num
  rw [h1, h2] at hns; norm_num at hns

/-- First right eigenvector `ν₁ = ![1, 0]` of `ex3Coeff`. -/
def ex3Eigvec₁ : Fin 2 → ℍ[ℝ] := ![1, 0]
theorem ex3Eigvec₁_def : ex3Eigvec₁ = ![1, 0] := rfl
@[simp, grind =] theorem ex3Eigvec₁_apply_zero : ex3Eigvec₁ 0 = 1 := rfl
@[simp, grind =] theorem ex3Eigvec₁_apply_one : ex3Eigvec₁ 1 = 0 := rfl

/-- Second right eigenvector `ν₂ = ![1, 1]` of `ex3Coeff`. -/
def ex3Eigvec₂ : Fin 2 → ℍ[ℝ] := ![1, 1]
theorem ex3Eigvec₂_def : ex3Eigvec₂ = ![1, 1] := rfl
@[simp, grind =] theorem ex3Eigvec₂_apply_zero : ex3Eigvec₂ 0 = 1 := rfl
@[simp, grind =] theorem ex3Eigvec₂_apply_one : ex3Eigvec₂ 1 = 1 := rfl

theorem isRightEigenpair_ex3Coeff_eigvec₁ : Matrix.IsRightEigenpair ex3Coeff ex3Eigvec₁ quatI :=
  (Matrix.isRightEigenpair_iff _ _ _).mpr ⟨fun h0 ↦ one_ne_zero (congr_fun h0 0),
    funext fun i ↦ by fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩

theorem isRightEigenpair_ex3Coeff_eigvec₂ :
    Matrix.IsRightEigenpair ex3Coeff ex3Eigvec₂ (quatI + quatJ) :=
  (Matrix.isRightEigenpair_iff _ _ _).mpr ⟨fun h0 ↦ one_ne_zero (congr_fun h0 0),
    funext fun i ↦ by fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩

/-- Eigenmode matrix `[[exp(i t), exp((i + j) t)], [0, exp((i + j) t)]]` for `ex3Coeff`. -/
noncomputable def ex3FundMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  colPairMatrix (fun r ↦ ex3Eigvec₁ r * NormedSpace.exp (t • quatI))
    (fun r ↦ ex3Eigvec₂ r * NormedSpace.exp (t • (quatI + quatJ)))
theorem ex3FundMatrix_def (t : ℝ) : ex3FundMatrix t =
    colPairMatrix (fun r ↦ ex3Eigvec₁ r * NormedSpace.exp (t • quatI))
      (fun r ↦ ex3Eigvec₂ r * NormedSpace.exp (t • (quatI + quatJ))) := rfl
@[simp, grind =] theorem ex3FundMatrix_apply (t : ℝ) (i j : Fin 2) : ex3FundMatrix t i j =
    if i = 0 ∧ j = 0 then NormedSpace.exp (t • quatI)
    else if i = 0 ∧ j = 1 then NormedSpace.exp (t • (quatI + quatJ))
    else if i = 1 ∧ j = 1 then NormedSpace.exp (t • (quatI + quatJ)) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [ex3FundMatrix_def]

theorem isQDESolutionMatrix_ex3FundMatrix :
    IsQDESolutionMatrix (fun _ ↦ ex3Coeff) ex3FundMatrix := by
  rw [isQDESolutionMatrix_iff_hasDerivAt]; intro t; rw [hasDerivAt_quatMatrix_iff]; intro i j
  fin_cases i <;> fin_cases j
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_exp_smul_quat' quatI t
  · simpa [Matrix.mul_apply, Fin.sum_univ_two, ← add_mul] using
      hasDerivAt_exp_smul_quat' (quatI + quatJ) t
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const t (0 : ℍ[ℝ])
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_exp_smul_quat' (quatI + quatJ) t

theorem quatDDet_ex3FundMatrix_zero : quatDDet (ex3FundMatrix 0) = 1 := by
  have h0 : ex3FundMatrix 0 = colPairMatrix ex3Eigvec₁ ex3Eigvec₂ :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  rw [h0, quatDDet_apply]; simp [ex3Eigvec₁, ex3Eigvec₂]

/-- `ex3FundMatrix` is a global fundamental matrix of `x'(t) = ex3Coeff *ᵥ x(t)`. -/
theorem isFundamentalMatrix_ex3FundMatrix :
    IsFundamentalMatrix (fun _ ↦ ex3Coeff) ex3FundMatrix :=
  isFundamentalMatrix_rightEigenpairs_of_not_isQuatSimilar isRightEigenpair_ex3Coeff_eigvec₁
    isRightEigenpair_ex3Coeff_eigvec₂ not_isQuatSimilar_quatI_add_quatJ

/-! ### 5. Joint Intended-Domain Non-Vacuity & Sanity Witnesses -/

/-- Non-autonomous, non-commuting witness verifying that all hypotheses of the commuting diagonal
theorem are jointly satisfiable outside the constant-coefficient regime (`a₁(t) = t i`,
`a₂(t) = exp(t) j` on `Icc 0 1` at `t₀ = 0`). -/
theorem exists_nonautonomous_noncommuting_diag_witness :
    ∃ (I : Set ℝ) (t₀ : ℝ) (a₁ a₂ : ℝ → ℍ[ℝ]),
      I.OrdConnected ∧ t₀ ∈ I ∧ ContinuousOn a₁ I ∧ ContinuousOn a₂ I ∧
        a₁ 1 ≠ a₁ 0 ∧ a₁ 1 * a₂ 0 ≠ a₂ 0 * a₁ 1 ∧
        (∀ t ∈ I, Commute (a₁ t) (∫ s in t₀..t, a₁ s)) ∧
        (∀ t ∈ I, Commute (a₂ t) (∫ s in t₀..t, a₂ s)) ∧
        IsNormalFundamentalMatrixOn (fun t ↦ Matrix.diagonal ![a₁ t, a₂ t]) I t₀
          (diagIntegralFundMatrix a₁ a₂ t₀) := by
  let I : Set ℝ := Set.Icc 0 1
  let a₁ : ℝ → ℍ[ℝ] := fun t ↦ t • quatI
  let a₂ : ℝ → ℍ[ℝ] := fun t ↦ Real.exp t • quatJ
  have ha₁ : ContinuousOn a₁ I := (continuous_id.smul continuous_const).continuousOn
  have ha₂ : ContinuousOn a₂ I := (Real.continuous_exp.smul continuous_const).continuousOn
  have hcomm₁ : ∀ t ∈ I, Commute (a₁ t) (∫ s in (0 : ℝ)..t, a₁ s) := fun t _ ↦ by
    rw [show (∫ s in (0 : ℝ)..t, a₁ s) = (∫ s in (0 : ℝ)..t, s) • quatI from
      intervalIntegral.integral_smul_const (f := fun s : ℝ ↦ s) quatI]
    exact ((Commute.refl quatI).smul_left t).smul_right _
  have hcomm₂ : ∀ t ∈ I, Commute (a₂ t) (∫ s in (0 : ℝ)..t, a₂ s) := fun t _ ↦ by
    rw [show (∫ s in (0 : ℝ)..t, a₂ s) = (∫ s in (0 : ℝ)..t, Real.exp s) • quatJ from
      intervalIntegral.integral_smul_const (f := Real.exp) quatJ]
    exact ((Commute.refl quatJ).smul_left (Real.exp t)).smul_right _
  have hne_time : a₁ 1 ≠ a₁ 0 := fun h ↦ by
    have him := congrArg QuaternionAlgebra.imI h; simp [a₁] at him
  have hnoncomm : a₁ 1 * a₂ 0 ≠ a₂ 0 * a₁ 1 := fun h ↦ by
    have hk := congrArg QuaternionAlgebra.imK h; simp [a₁, a₂] at hk; linarith
  exact ⟨I, 0, a₁, a₂, ordConnected_Icc, ⟨le_rfl, zero_le_one⟩, ha₁, ha₂, hne_time, hnoncomm,
    hcomm₁, hcomm₂,
    isNormalFundamentalMatrixOn_diagIntegralFundMatrix ordConnected_Icc ⟨le_rfl, zero_le_one⟩
      ha₁ ha₂ hcomm₁ hcomm₂⟩

/-- Witness showing the right-eigenmode fundamental-matrix theorem applies even when the two
eigenvalues are distinct yet conjugate (`i` and `-i = j⁻¹ i j` for `diag(i, -i)`). -/
theorem exists_conjugate_rightEigenpairs_fundamentalMatrix :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (q₁ q₂ : Fin 2 → ℍ[ℝ]) (μ₁ μ₂ : ℍ[ℝ]),
      μ₁ ≠ μ₂ ∧ Quaternion.IsQuatSimilar μ₁ μ₂ ∧
        Matrix.IsRightEigenpair A q₁ μ₁ ∧ Matrix.IsRightEigenpair A q₂ μ₂ ∧
        LinearIndependent ℍ[ℝ]ᵐᵒᵖ ![q₁, q₂] ∧
        IsFundamentalMatrix (fun _ ↦ A)
          (fun t ↦ colPairMatrix (fun i ↦ q₁ i * NormedSpace.exp (t • μ₁))
            (fun i ↦ q₂ i * NormedSpace.exp (t • μ₂))) := by
  let A : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.diagonal ![quatI, -quatI]
  let q₁ : Fin 2 → ℍ[ℝ] := ![1, 0]; let q₂ : Fin 2 → ℍ[ℝ] := ![0, 1]
  have hne : quatI ≠ -quatI := fun h ↦ by
    have him := congrArg QuaternionAlgebra.imI h; simp at him; linarith
  have hsim : Quaternion.IsQuatSimilar quatI (-quatI) := (Quaternion.isQuatSimilar_iff _ _).mpr
    ⟨quatJ, quatJ_ne_zero, by ext <;> simp [inv_eq_star_div_norm_sq quatJ_ne_zero]⟩
  have heig₁ : Matrix.IsRightEigenpair A q₁ quatI := (Matrix.isRightEigenpair_iff _ _ _).mpr
    ⟨fun h0 ↦ one_ne_zero (congr_fun h0 0),
      funext fun i ↦ by fin_cases i <;> simp [A, q₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  have heig₂ : Matrix.IsRightEigenpair A q₂ (-quatI) := (Matrix.isRightEigenpair_iff _ _ _).mpr
    ⟨fun h0 ↦ one_ne_zero (congr_fun h0 1),
      funext fun i ↦ by fin_cases i <;> simp [A, q₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hli : LinearIndependent ℍ[ℝ]ᵐᵒᵖ ![q₁, q₂] := by
    rw [linearIndependent_op_fin_two_iff_quatDDet_ne_zero]
    have hmat : colPairMatrix q₁ q₂ = 1 :=
      Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [q₁, q₂]
    rw [hmat, quatDDet_one]; exact one_ne_zero
  exact ⟨A, q₁, q₂, quatI, -quatI, hne, hsim, heig₁, heig₂, hli,
    isFundamentalMatrix_rightEigenpairs_of_linearIndependent heig₁ heig₂ hli⟩

/-- Bundled joint non-vacuity check for Examples 1-3, normal vs non-normal fundamental matrices,
and the unique invertible right-transition matrix relating `ex1FundMatrix 0` and `ex1FundMatrix 1`.
-/
theorem ex1_ex2_ex3_joint_nonvacuity :
    (ex1Coeff 0 0 * quatJ ≠ quatJ * ex1Coeff 0 0) ∧
    (ex3Coeff 0 0 * ex3Coeff 0 1 ≠ ex3Coeff 0 1 * ex3Coeff 0 0) ∧
    IsNormalFundamentalMatrix (fun _ ↦ ex1Coeff) 0 (ex1FundMatrix 0) ∧
    IsFundamentalMatrix (fun _ ↦ ex1Coeff) (ex1FundMatrix 1) ∧
    IsNormalFundamentalMatrix (fun _ ↦ ex2Coeff) 0 ex2FundMatrix ∧
    IsFundamentalMatrix (fun _ ↦ ex3Coeff) ex3FundMatrix ∧
    ¬ IsNormalFundamentalMatrix (fun _ ↦ ex3Coeff) 0 ex3FundMatrix ∧
    IsNormalFundamentalMatrix (fun _ ↦ ex3Coeff) 0
      (fun t ↦ ex3FundMatrix t * Ring.inverse (ex3FundMatrix 0)) ∧
    ∃ Q : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ,
      (Q : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) = ex1FundMatrix 1 0 ∧
      ∀ t : ℝ, ex1FundMatrix 1 t = ex1FundMatrix 0 t * (Q : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  have hnc1 : ex1Coeff 0 0 * quatJ ≠ quatJ * ex1Coeff 0 0 := fun h ↦ by
    have hk := congrArg QuaternionAlgebra.imK h; simp [ex1Coeff_apply] at hk; linarith
  have hnc3 : ex3Coeff 0 0 * ex3Coeff 0 1 ≠ ex3Coeff 0 1 * ex3Coeff 0 0 := fun h ↦ by
    have hk := congrArg QuaternionAlgebra.imK h; simp [ex3Coeff_apply] at hk; linarith
  have hnotnorm : ¬ IsNormalFundamentalMatrix (fun _ ↦ ex3Coeff) 0 ex3FundMatrix := by
    rintro ⟨_, h1⟩; have h01 := congr_fun₂ h1 0 1; simp at h01
  obtain ⟨Q, hQ, _⟩ := existsUnique_units_mul_eq_of_isFundamentalMatrix continuous_const
    (isFundamentalMatrix_ex1FundMatrix 0) (isFundamentalMatrix_ex1FundMatrix 1)
  have hQ0 : (Q : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) = ex1FundMatrix 1 0 := by
    have heq := hQ 0
    rw [isNormalFundamentalMatrix_ex1FundMatrix_zero.2, one_mul] at heq; exact heq.symm
  exact ⟨hnc1, hnc3, isNormalFundamentalMatrix_ex1FundMatrix_zero,
    isFundamentalMatrix_ex1FundMatrix 1, isNormalFundamentalMatrix_ex2FundMatrix,
    isFundamentalMatrix_ex3FundMatrix, hnotnorm,
    isNormalFundamentalMatrix_mul_ringInverse continuous_const
      isFundamentalMatrix_ex3FundMatrix 0, ⟨Q, hQ0, hQ⟩⟩

end Papers.arxiv_1510_02224

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zengying Zhu, Jinchi Chen, Weiguo Gao,
   "Blind super-resolution of point sources via fast iterative hard thresholding",
   arXiv:2109.11414 (v3), https://arxiv.org/abs/2109.11414. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Vectorized Hankel Lift, Sensing Operators, and Compact Singular Value Decomposition

This module formalizes the vectorized Hankel lifting operators, diagonal weight scaling,
Moore--Penrose pseudoinverse, normalized Hankel operators, blind super-resolution sensing model,
and compact singular value decomposition interface for `arXiv:2109.11414v3`:

1. **Row/block indexing and steering-vector signal model**: block-row equivalence
   `hankelRowEquiv`, block extraction `blockRow`, complex Fourier steering vectors `steeringVec`,
   ground-truth point-source matrix `groundTruthSignal`, and flattened columnwise Khatri--Rao
   product `khatriRao` (reindexing `Matrix.khatriRao`).
2. **Vectorized Hankel lift and normalized operators**: index map `hankelIndex`, vectorized Hankel
   lift `hankelLift` ($\mathcal{H}$) with its Khatri--Rao factorization and rank bound `≤ r` on
   `groundTruthSignal`, Frobenius adjoint `hankelAdjoint` ($\mathcal{H}^*$), diagonal multiplicity
   weights `hankelWeight` ($w_i$), diagonal scaling `hankelDiagScale` ($\mathcal{D}$) and
   `hankelDiagScaleInv` ($\mathcal{D}^{-1}$), Moore--Penrose pseudoinverse `hankelPseudoinv`
   ($\mathcal{H}^\dagger = \mathcal{D}^{-2} \mathcal{H}^*$), and normalized operators
   `hankelNormLift` ($\mathcal{G} = \mathcal{H} \mathcal{D}^{-1}$) and `hankelNormAdjoint`
   ($\mathcal{G}^* = \mathcal{D}^{-1} \mathcal{H}^*$), including self-adjoint idempotence and
   Frobenius contraction/isometry properties of $\mathcal{G}\mathcal{G}^*$.
3. **Blind super-resolution sensing operator**: linear sensing map `sensingOp` ($\mathcal{A}$) and
   adjoint `sensingAdjoint` ($\mathcal{A}^*$), exact Euclidean/Frobenius adjointness, columnwise
   commutation with $\mathcal{D}$ and $\mathcal{D}^{-1}$, the lifted identity
   $\mathcal{H}\mathcal{A}^*\mathcal{A}\mathcal{H}^\dagger =
   \mathcal{G}\mathcal{A}^*\mathcal{A}\mathcal{G}^*$, and spectral/Frobenius operator bounds under
   entrywise incoherence.
4. **Compact SVD API (`IsCompactSVD`)**: exact characterizations of matrix rank, Euclidean spectral
   norm `‖Z‖`, smallest positive singular value `Z.minPosSingularValue`, `r`-th singular value
   `Matrix.rthSingularValue r Z`, column/row orthogonal projectors `Matrix.colProj` and
   `Matrix.rowProj`, and the fixed-rank tangent space `Matrix.lowRankTangentSubspace` and tangent
   projector `Matrix.lowRankTangentProj` from a compact singular value decomposition.

## Main declarations

- `Papers.arxiv_2109_11414.hankelRowEquiv`, `Papers.arxiv_2109_11414.blockRow`,
  `Papers.arxiv_2109_11414.steeringVec`, `Papers.arxiv_2109_11414.groundTruthSignal`,
  `Papers.arxiv_2109_11414.khatriRao`, `Papers.arxiv_2109_11414.khatriRao_eq_submatrix`.
- `Papers.arxiv_2109_11414.hankelIndex`, `Papers.arxiv_2109_11414.hankelLift`,
  `Papers.arxiv_2109_11414.hankelLiftLinearMap`,
  `Papers.arxiv_2109_11414.hankelLift_groundTruthSignal_eq`,
  `Papers.arxiv_2109_11414.rank_hankelLift_groundTruthSignal_le`,
  `Papers.arxiv_2109_11414.hankelAdjoint`, `Papers.arxiv_2109_11414.hankelAdjointLinearMap`,
  `Papers.arxiv_2109_11414.trace_conjTranspose_hankelLift_mul`,
  `Papers.arxiv_2109_11414.hankelWeight`, `Papers.arxiv_2109_11414.one_le_hankelWeight`,
  `Papers.arxiv_2109_11414.hankelWeight_le_min`,
  `Papers.arxiv_2109_11414.hankelAdjoint_hankelLift_apply`.
- `Papers.arxiv_2109_11414.hankelDiagScale`, `Papers.arxiv_2109_11414.hankelDiagScaleInv`,
  `Papers.arxiv_2109_11414.hankelPseudoinv`, `Papers.arxiv_2109_11414.hankelNormLift`,
  `Papers.arxiv_2109_11414.hankelNormAdjoint`,
  `Papers.arxiv_2109_11414.hankelPseudoinv_hankelLift`,
  `Papers.arxiv_2109_11414.hankelNormAdjoint_hankelNormLift`,
  `Papers.arxiv_2109_11414.hankelNormLift_hankelNormAdjoint_eq`,
  `Papers.arxiv_2109_11414.hankelNormLift_proj_idem`,
  `Papers.arxiv_2109_11414.trace_conjTranspose_hankelNormLift_proj_mul`,
  `Papers.arxiv_2109_11414.hankelNormLift_proj_hankelLift`,
  `Papers.arxiv_2109_11414.matrixFrobNorm_hankelNormLift_proj_le`,
  `Papers.arxiv_2109_11414.matrixFrobNorm_hankelNormAdjoint_le`,
  `Papers.arxiv_2109_11414.matrixFrobNorm_hankelNormLift`,
  `Papers.arxiv_2109_11414.matrixFrobNorm_hankelPseudoinv_le`,
  `Papers.arxiv_2109_11414.hankelLift_eq_hankelNormLift_hankelDiagScale`.
- `Papers.arxiv_2109_11414.sensingOp`, `Papers.arxiv_2109_11414.sensingOpLinearMap`,
  `Papers.arxiv_2109_11414.sensingAdjoint`, `Papers.arxiv_2109_11414.sensingAdjointLinearMap`,
  `Papers.arxiv_2109_11414.inner_sensingOp_left`,
  `Papers.arxiv_2109_11414.hankelDiagScale_sensingAdjoint_sensingOp_comm`,
  `Papers.arxiv_2109_11414.hankelDiagScaleInv_sensingAdjoint_sensingOp_comm`,
  `Papers.arxiv_2109_11414.hankelLift_sensingAdjoint_sensingOp_hankelPseudoinv`,
  `Papers.arxiv_2109_11414.norm_sensingOp_le_sqrt_mul`,
  `Papers.arxiv_2109_11414.matrixFrobNorm_sensingAdjoint_le_sqrt_mul`.
- `Papers.arxiv_2109_11414.IsCompactSVD`,
  `Papers.arxiv_2109_11414.rank_eq_of_isCompactSVD`,
  `Papers.arxiv_2109_11414.l2_opNorm_eq_sigma_zero_of_isCompactSVD`,
  `Papers.arxiv_2109_11414.minPosSingularValue_eq_sigma_last_of_isCompactSVD`,
  `Papers.arxiv_2109_11414.rthSingularValue_eq_sigma_last_of_isCompactSVD`,
  `Papers.arxiv_2109_11414.colProj_eq_mul_conjTranspose_of_isCompactSVD`,
  `Papers.arxiv_2109_11414.rowProj_eq_mul_conjTranspose_of_isCompactSVD`,
  `Papers.arxiv_2109_11414.lowRankTangentProj_eq_of_isCompactSVD`,
  `Papers.arxiv_2109_11414.mem_lowRankTangentSubspace_iff_of_isCompactSVD`.

## Source correspondence

- `main.tex` (`arXiv:2109.11414v3`), Section 1 (Introduction and Notations and preliminaries,
  Eq. (1.5) and tangent-space projectors), Section 2, and Section 5 (operator bounds and lifted
  normal equations).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

namespace Papers.arxiv_2109_11414

/-! ### 1. Row/Block Indexing and Steering-Vector Signal Model -/

section IndexingAndSignal

/-- Equivalence identifying block-row index pairs `(j, ℓ) : Fin n₁ × Fin s` with flattened row
indices in `Fin (s * n₁)` via `(j, ℓ) ↦ j * s + ℓ`. -/
@[expose, nolint defsWithUnderscore]
def hankelRowEquiv (s n₁ : ℕ) : Fin n₁ × Fin s ≃ Fin (s * n₁) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n₁ s))

/-- Linear-index formula `(hankelRowEquiv s n₁ (j, ℓ)).val = j.1 * s + ℓ.1`. -/
@[simp]
theorem hankelRowEquiv_apply_val (s n₁ : ℕ) (j : Fin n₁) (ℓ : Fin s) :
    (hankelRowEquiv s n₁ (j, ℓ)).val = j.1 * s + ℓ.1 := by
  simp [hankelRowEquiv, finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

/-- Inverse unfolding of `(hankelRowEquiv s n₁).symm` into quotient and remainder indices. -/
@[simp]
theorem hankelRowEquiv_symm_apply (s n₁ : ℕ) (i : Fin (s * n₁)) :
    (hankelRowEquiv s n₁).symm i =
      (⟨i.1 / s, Nat.div_lt_of_lt_mul i.2⟩,
       ⟨i.1 % s, Nat.mod_lt i.1
         (Nat.pos_of_ne_zero fun hs ↦ by rw [hs, zero_mul] at i; exact Nat.not_lt_zero i.1 i.2)⟩) :=
  rfl

/-- Extraction of the `j`-th `s × m` block row `Z[j*s : (j+1)*s - 1, :]` from a block-stacked
matrix `Z : Matrix (Fin (s * n₁)) m ℂ`. -/
@[expose, nolint defsWithUnderscore]
def blockRow {s n₁ : ℕ} {m : Type*} (Z : Matrix (Fin (s * n₁)) m ℂ) (j : Fin n₁) :
    Matrix (Fin s) m ℂ :=
  fun ℓ q ↦ Z (hankelRowEquiv s n₁ (j, ℓ)) q

/-- Definitional expansion of `blockRow`. -/
theorem blockRow_def {s n₁ : ℕ} {m : Type*} (Z : Matrix (Fin (s * n₁)) m ℂ) (j : Fin n₁) :
    blockRow Z j = fun ℓ q ↦ Z (hankelRowEquiv s n₁ (j, ℓ)) q := rfl

/-- Entrywise evaluation of `blockRow`. -/
@[simp, grind =]
theorem blockRow_apply {s n₁ : ℕ} {m : Type*} (Z : Matrix (Fin (s * n₁)) m ℂ) (j : Fin n₁)
    (ℓ : Fin s) (q : m) :
    blockRow Z j ℓ q = Z (hankelRowEquiv s n₁ (j, ℓ)) q := rfl

@[simp] theorem blockRow_zero {s n₁ : ℕ} {m : Type*} (j : Fin n₁) :
    blockRow (0 : Matrix (Fin (s * n₁)) m ℂ) j = 0 := rfl
@[simp] theorem blockRow_add {s n₁ : ℕ} {m : Type*} (A B : Matrix (Fin (s * n₁)) m ℂ)
    (j : Fin n₁) : blockRow (A + B) j = blockRow A j + blockRow B j := rfl
@[simp] theorem blockRow_sub {s n₁ : ℕ} {m : Type*} (A B : Matrix (Fin (s * n₁)) m ℂ)
    (j : Fin n₁) : blockRow (A - B) j = blockRow A j - blockRow B j := rfl
@[simp] theorem blockRow_smul {s n₁ : ℕ} {m : Type*} (c : ℂ) (A : Matrix (Fin (s * n₁)) m ℂ)
    (j : Fin n₁) : blockRow (c • A) j = c • blockRow A j := rfl

/-- Complex Fourier steering vector `a_τ ∈ ℂ^n` with entries `j ↦ exp (-2π i τ j)`. -/
@[expose, nolint defsWithUnderscore]
def steeringVec (n : ℕ) (τ : ℝ) : Fin n → ℂ :=
  fun j ↦ Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * (j.1 : ℂ))

/-- Definitional expansion of `steeringVec`. -/
theorem steeringVec_def (n : ℕ) (τ : ℝ) :
    steeringVec n τ = fun j ↦ Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * (j.1 : ℂ)) := rfl

/-- Entrywise evaluation of `steeringVec`. -/
@[simp, grind =]
theorem steeringVec_apply (n : ℕ) (τ : ℝ) (j : Fin n) :
    steeringVec n τ j = Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * (j.1 : ℂ)) := rfl

/-- The `0`-th coordinate of `steeringVec n τ` is `1` whenever `0 < n`. -/
theorem steeringVec_zero_idx (n : ℕ) (hn : 0 < n) (τ : ℝ) :
    steeringVec n τ ⟨0, hn⟩ = 1 := by
  simp [steeringVec_apply]

/-- Multiplicative splitting of `steeringVec` at an index sum `j + q`. -/
theorem steeringVec_add_idx (n n₁ n₂ : ℕ) (τ : ℝ) (j : Fin n₁) (q : Fin n₂) (h : j.1 + q.1 < n) :
    steeringVec n τ ⟨j.1 + q.1, h⟩ = steeringVec n₁ τ j * steeringVec n₂ τ q := by
  simp only [steeringVec_apply, Nat.cast_add, mul_add, Complex.exp_add]

/-- Ground-truth point-source signal matrix `X^♮ = ∑_{k=0}^{r-1} d_k h_k a_{τ_k}^⊤ ∈ ℂ^{s × n}`. -/
@[expose, nolint defsWithUnderscore]
def groundTruthSignal (s n r : ℕ) (d : Fin r → ℂ) (h : Fin r → EuclideanSpace ℂ (Fin s))
    (τ : Fin r → ℝ) : Matrix (Fin s) (Fin n) ℂ :=
  ∑ k : Fin r, d k • Matrix.vecMulVec (h k).ofLp (steeringVec n (τ k))

/-- Definitional expansion of `groundTruthSignal`. -/
theorem groundTruthSignal_def (s n r : ℕ) (d : Fin r → ℂ) (h : Fin r → EuclideanSpace ℂ (Fin s))
    (τ : Fin r → ℝ) :
    groundTruthSignal s n r d h τ =
      ∑ k : Fin r, d k • Matrix.vecMulVec (h k).ofLp (steeringVec n (τ k)) := rfl

/-- Entrywise evaluation of `groundTruthSignal`. -/
@[simp, grind =]
theorem groundTruthSignal_apply (s n r : ℕ) (d : Fin r → ℂ) (h : Fin r → EuclideanSpace ℂ (Fin s))
    (τ : Fin r → ℝ) (ℓ : Fin s) (i : Fin n) :
    groundTruthSignal s n r d h τ ℓ i =
      ∑ k : Fin r, d k * (h k).ofLp ℓ * steeringVec n (τ k) i := by
  simp [groundTruthSignal_def, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_assoc]

/-- Flattened columnwise Khatri--Rao product `A ⊙ B ∈ ℂ^{(s * n₁) × r}` of
`A : Matrix (Fin n₁) (Fin r) ℂ` and `B : Matrix (Fin s) (Fin r) ℂ`, obtained by reindexing the
canonical Khatri--Rao product `Matrix.khatriRao A B` along `(hankelRowEquiv s n₁).symm`. -/
@[expose, nolint defsWithUnderscore]
def khatriRao {n₁ s r : ℕ} (A : Matrix (Fin n₁) (Fin r) ℂ) (B : Matrix (Fin s) (Fin r) ℂ) :
    Matrix (Fin (s * n₁)) (Fin r) ℂ :=
  (Matrix.khatriRao A B).submatrix (hankelRowEquiv s n₁).symm id

/-- `khatriRao A B` is the row-reindexed submatrix of `Matrix.khatriRao A B`. -/
theorem khatriRao_eq_submatrix {n₁ s r : ℕ} (A : Matrix (Fin n₁) (Fin r) ℂ)
    (B : Matrix (Fin s) (Fin r) ℂ) :
    khatriRao A B = (Matrix.khatriRao A B).submatrix (hankelRowEquiv s n₁).symm id := rfl

/-- Definitional expansion of `khatriRao` into coordinatewise products. -/
theorem khatriRao_def {n₁ s r : ℕ} (A : Matrix (Fin n₁) (Fin r) ℂ) (B : Matrix (Fin s) (Fin r) ℂ) :
    khatriRao A B =
      fun i k ↦ A ((hankelRowEquiv s n₁).symm i).1 k * B ((hankelRowEquiv s n₁).symm i).2 k := by
  ext i k
  simp [khatriRao_eq_submatrix, Matrix.khatriRao_apply]

/-- Entrywise evaluation of `khatriRao`. -/
@[simp, grind =]
theorem khatriRao_apply {n₁ s r : ℕ} (A : Matrix (Fin n₁) (Fin r) ℂ)
    (B : Matrix (Fin s) (Fin r) ℂ) (i : Fin (s * n₁)) (k : Fin r) :
    khatriRao A B i k =
      A ((hankelRowEquiv s n₁).symm i).1 k * B ((hankelRowEquiv s n₁).symm i).2 k := by
  simp [khatriRao_eq_submatrix, Matrix.khatriRao_apply]

/-- Evaluation of `khatriRao` on a block-row index pair `(j, ℓ)`. -/
theorem khatriRao_hankelRowEquiv {n₁ s r : ℕ} (A : Matrix (Fin n₁) (Fin r) ℂ)
    (B : Matrix (Fin s) (Fin r) ℂ) (j : Fin n₁) (ℓ : Fin s) (k : Fin r) :
    khatriRao A B (hankelRowEquiv s n₁ (j, ℓ)) k = A j k * B ℓ k := by
  simp [khatriRao_apply]

end IndexingAndSignal

/-! ### 2. Vectorized Hankel Lift, Adjoint, Weight Scaling, and Pseudoinverse -/

section HankelOperators

/-- Column index `j + q ∈ Fin n` corresponding to block row `j : Fin n₁` and block column
`q : Fin n₂` under `n₁ + n₂ = n + 1`. -/
@[expose, nolint defsWithUnderscore]
def hankelIndex (n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) (j : Fin n₁) (q : Fin n₂) : Fin n :=
  ⟨j.1 + q.1, by omega⟩

/-- Natural-number value of `hankelIndex`. -/
@[simp]
theorem hankelIndex_val (n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) (j : Fin n₁) (q : Fin n₂) :
    (hankelIndex n n₁ n₂ hn j q).val = j.1 + q.1 := rfl

/-- Vectorized Hankel lift operator `ℋ : ℂ^{s × n} → ℂ^{(s * n₁) × n₂}` mapping `X` to the
block-Hankel matrix whose `(j, q)` block of size `s × 1` is column `j + q` of `X`. -/
@[expose, nolint defsWithUnderscore]
def hankelLift (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) (X : Matrix (Fin s) (Fin n) ℂ) :
    Matrix (Fin (s * n₁)) (Fin n₂) ℂ :=
  fun i q ↦
    X ((hankelRowEquiv s n₁).symm i).2 (hankelIndex n n₁ n₂ hn ((hankelRowEquiv s n₁).symm i).1 q)

/-- Definitional expansion of `hankelLift`. -/
theorem hankelLift_def (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) (X : Matrix (Fin s) (Fin n) ℂ) :
    hankelLift s n n₁ n₂ hn X =
      fun i q ↦
        X ((hankelRowEquiv s n₁).symm i).2
          (hankelIndex n n₁ n₂ hn ((hankelRowEquiv s n₁).symm i).1 q) := rfl

/-- Entrywise evaluation of `hankelLift`. -/
@[simp, grind =]
theorem hankelLift_apply (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) (X : Matrix (Fin s) (Fin n) ℂ)
    (i : Fin (s * n₁)) (q : Fin n₂) :
    hankelLift s n n₁ n₂ hn X i q =
      X ((hankelRowEquiv s n₁).symm i).2
        (hankelIndex n n₁ n₂ hn ((hankelRowEquiv s n₁).symm i).1 q) := rfl

/-- Block-row entry evaluation of `hankelLift`. -/
theorem blockRow_hankelLift (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) (X : Matrix (Fin s) (Fin n) ℂ)
    (j : Fin n₁) (ℓ : Fin s) (q : Fin n₂) :
    blockRow (hankelLift s n n₁ n₂ hn X) j ℓ q = X ℓ (hankelIndex n n₁ n₂ hn j q) := by
  simp [blockRow_apply, hankelLift_apply]

@[simp] theorem hankelLift_zero (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) :
    hankelLift s n n₁ n₂ hn 0 = 0 := rfl
@[simp] theorem hankelLift_add (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (X Y : Matrix (Fin s) (Fin n) ℂ) :
    hankelLift s n n₁ n₂ hn (X + Y) = hankelLift s n n₁ n₂ hn X + hankelLift s n n₁ n₂ hn Y := rfl
@[simp] theorem hankelLift_sub (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (X Y : Matrix (Fin s) (Fin n) ℂ) :
    hankelLift s n n₁ n₂ hn (X - Y) = hankelLift s n n₁ n₂ hn X - hankelLift s n n₁ n₂ hn Y := rfl
@[simp] theorem hankelLift_neg (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (X : Matrix (Fin s) (Fin n) ℂ) :
    hankelLift s n n₁ n₂ hn (-X) = -hankelLift s n n₁ n₂ hn X := rfl
@[simp] theorem hankelLift_smul (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) (c : ℂ)
    (X : Matrix (Fin s) (Fin n) ℂ) :
    hankelLift s n n₁ n₂ hn (c • X) = c • hankelLift s n n₁ n₂ hn X := rfl

/-- Bundled `ℂ`-linear map for the vectorized Hankel lift `hankelLift`. -/
@[expose, nolint defsWithUnderscore]
def hankelLiftLinearMap (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) :
    Matrix (Fin s) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin (s * n₁)) (Fin n₂) ℂ where
  toFun := hankelLift s n n₁ n₂ hn
  map_add' := hankelLift_add s n n₁ n₂ hn
  map_smul' := hankelLift_smul s n n₁ n₂ hn

/-- Evaluation of `hankelLiftLinearMap`. -/
@[simp]
theorem hankelLiftLinearMap_apply (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (X : Matrix (Fin s) (Fin n) ℂ) :
    hankelLiftLinearMap s n n₁ n₂ hn X = hankelLift s n n₁ n₂ hn X := rfl

/-- Khatri--Rao factorization `ℋ(X^♮) = (E_L ⊙ H) diag(d) E_R^⊤` of the lifted ground-truth
point-source signal. -/
theorem hankelLift_groundTruthSignal_eq (s n n₁ n₂ r : ℕ) (hn : n₁ + n₂ = n + 1)
    (d : Fin r → ℂ) (h : Fin r → EuclideanSpace ℂ (Fin s)) (τ : Fin r → ℝ) :
    hankelLift s n n₁ n₂ hn (groundTruthSignal s n r d h τ) =
      khatriRao (fun j k ↦ steeringVec n₁ (τ k) j) (fun ℓ k ↦ (h k).ofLp ℓ) *
        Matrix.diagonal d * (fun q k ↦ steeringVec n₂ (τ k) q)ᵀ := by
  let EL : Matrix (Fin n₁) (Fin r) ℂ := fun j k ↦ steeringVec n₁ (τ k) j
  let H : Matrix (Fin s) (Fin r) ℂ := fun ℓ k ↦ (h k).ofLp ℓ
  let ER : Matrix (Fin n₂) (Fin r) ℂ := fun q k ↦ steeringVec n₂ (τ k) q
  change hankelLift s n n₁ n₂ hn (groundTruthSignal s n r d h τ) =
    khatriRao EL H * Matrix.diagonal d * ERᵀ
  ext i q
  rw [hankelLift_apply, groundTruthSignal_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [khatriRao_apply, Matrix.transpose_apply]
  unfold hankelIndex
  rw [steeringVec_add_idx n n₁ n₂ (τ k) ((hankelRowEquiv s n₁).symm i).1 q (by omega)]
  dsimp only [EL, H, ER]
  ring

/-- The vectorized Hankel lift of an `r`-source `groundTruthSignal` has matrix rank at most `r`. -/
theorem rank_hankelLift_groundTruthSignal_le (s n n₁ n₂ r : ℕ) (hn : n₁ + n₂ = n + 1)
    (d : Fin r → ℂ) (h : Fin r → EuclideanSpace ℂ (Fin s)) (τ : Fin r → ℝ) :
    (hankelLift s n n₁ n₂ hn (groundTruthSignal s n r d h τ)).rank ≤ r := by
  rw [hankelLift_groundTruthSignal_eq]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

/-- Frobenius adjoint `ℋ^* : ℂ^{(s * n₁) × n₂} → ℂ^{s × n}` of the vectorized Hankel lift,
summing block-Hankel antidiagonals `j + q = i`. -/
@[expose, nolint defsWithUnderscore]
def hankelAdjoint (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) : Matrix (Fin s) (Fin n) ℂ :=
  fun ℓ i ↦
    ∑ p ∈ (Finset.univ : Finset (Fin n₁ × Fin n₂)).filter
      (fun p ↦ hankelIndex n n₁ n₂ hn p.1 p.2 = i), blockRow Z p.1 ℓ p.2

/-- Definitional expansion of `hankelAdjoint`. -/
theorem hankelAdjoint_def (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    hankelAdjoint s n n₁ n₂ hn Z =
      fun ℓ i ↦
        ∑ p ∈ (Finset.univ : Finset (Fin n₁ × Fin n₂)).filter
          (fun p ↦ hankelIndex n n₁ n₂ hn p.1 p.2 = i), blockRow Z p.1 ℓ p.2 := rfl

/-- Entrywise evaluation of `hankelAdjoint` over index pairs `(j, q)` with `j + q = i`. -/
@[simp, grind =]
theorem hankelAdjoint_apply (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) (ℓ : Fin s) (i : Fin n) :
    hankelAdjoint s n n₁ n₂ hn Z ℓ i =
      ∑ p ∈ (Finset.univ : Finset (Fin n₁ × Fin n₂)).filter (fun p ↦ p.1.1 + p.2.1 = i.1),
        blockRow Z p.1 ℓ p.2 := by
  unfold hankelAdjoint
  congr 1 with p

@[simp] theorem hankelAdjoint_zero (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) :
    hankelAdjoint s n n₁ n₂ hn 0 = 0 := by ext ℓ i; simp [hankelAdjoint_apply]
@[simp] theorem hankelAdjoint_add (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (A B : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    hankelAdjoint s n n₁ n₂ hn (A + B) =
      hankelAdjoint s n n₁ n₂ hn A + hankelAdjoint s n n₁ n₂ hn B := by
  ext ℓ i; simp [hankelAdjoint_apply, Finset.sum_add_distrib]
@[simp] theorem hankelAdjoint_sub (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (A B : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    hankelAdjoint s n n₁ n₂ hn (A - B) =
      hankelAdjoint s n n₁ n₂ hn A - hankelAdjoint s n n₁ n₂ hn B := by
  ext ℓ i; simp [hankelAdjoint_apply, Finset.sum_sub_distrib]
@[simp] theorem hankelAdjoint_smul (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) (c : ℂ)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    hankelAdjoint s n n₁ n₂ hn (c • Z) = c • hankelAdjoint s n n₁ n₂ hn Z := by
  ext ℓ i; simp [hankelAdjoint_apply, Finset.mul_sum]

/-- Bundled `ℂ`-linear map for the Hankel adjoint `hankelAdjoint`. -/
@[expose, nolint defsWithUnderscore]
def hankelAdjointLinearMap (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) :
    Matrix (Fin (s * n₁)) (Fin n₂) ℂ →ₗ[ℂ] Matrix (Fin s) (Fin n) ℂ where
  toFun := hankelAdjoint s n n₁ n₂ hn
  map_add' := hankelAdjoint_add s n n₁ n₂ hn
  map_smul' := hankelAdjoint_smul s n n₁ n₂ hn

/-- Evaluation of `hankelAdjointLinearMap`. -/
@[simp]
theorem hankelAdjointLinearMap_apply (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    hankelAdjointLinearMap s n n₁ n₂ hn Z = hankelAdjoint s n n₁ n₂ hn Z := rfl

private lemma sum_hankel_fib {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (f : Fin s → Fin n → ℂ) (g : Fin n₁ → Fin s → Fin n₂ → ℂ) :
    (∑ q : Fin n₂, ∑ j : Fin n₁, ∑ ℓ : Fin s,
      f ℓ (hankelIndex n n₁ n₂ hn j q) * g j ℓ q) =
    ∑ i : Fin n, ∑ ℓ : Fin s,
      f ℓ i * ∑ p ∈ (Finset.univ : Finset (Fin n₁ × Fin n₂)).filter
        (fun p ↦ hankelIndex n n₁ n₂ hn p.1 p.2 = i), g p.1 ℓ p.2 := by
  have hfib (ℓ : Fin s) :
      (∑ i : Fin n, f ℓ i *
        ∑ p ∈ (Finset.univ : Finset (Fin n₁ × Fin n₂)).filter
          (fun p ↦ hankelIndex n n₁ n₂ hn p.1 p.2 = i), g p.1 ℓ p.2) =
      ∑ q : Fin n₂, ∑ j : Fin n₁,
        f ℓ (hankelIndex n n₁ n₂ hn j q) * g j ℓ q := by
    simp_rw [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Fintype.sum_prod_type_right _
  symm
  rw [Finset.sum_comm]
  simp_rw [hfib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm

/-- Exact Frobenius inner-product adjointness `⟪ℋ(X), Z⟫_F = ⟪X, ℋ^*(Z)⟫_F`. -/
theorem trace_conjTranspose_hankelLift_mul (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (X : Matrix (Fin s) (Fin n) ℂ) (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    ((hankelLift s n n₁ n₂ hn X)ᴴ * Z).trace =
      (Xᴴ * hankelAdjoint s n n₁ n₂ hn Z).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    hankelAdjoint_def]
  calc ∑ q : Fin n₂, ∑ r : Fin (s * n₁), star (hankelLift s n n₁ n₂ hn X r q) * Z r q
      = ∑ q : Fin n₂, ∑ p : Fin n₁ × Fin s,
          star (hankelLift s n n₁ n₂ hn X (hankelRowEquiv s n₁ p) q) *
            Z (hankelRowEquiv s n₁ p) q := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        exact (Fintype.sum_equiv (hankelRowEquiv s n₁) _ _ fun _ ↦ rfl).symm
    _ = ∑ q : Fin n₂, ∑ j : Fin n₁, ∑ ℓ : Fin s,
          star (X ℓ (hankelIndex n n₁ n₂ hn j q)) * blockRow Z j ℓ q := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
        simp [hankelLift_apply, blockRow_apply]
    _ = ∑ i : Fin n, ∑ ℓ : Fin s,
          star (X ℓ i) *
            ∑ p ∈ (Finset.univ : Finset (Fin n₁ × Fin n₂)).filter
              (fun p ↦ hankelIndex n n₁ n₂ hn p.1 p.2 = i), blockRow Z p.1 ℓ p.2 :=
        sum_hankel_fib hn (fun ℓ i ↦ star (X ℓ i)) (fun j ℓ q ↦ blockRow Z j ℓ q)

/-- Antidiagonal multiplicity weight `w_i = #{(j, q) ∈ Fin n₁ × Fin n₂ | j + q = i}`. -/
@[expose, nolint defsWithUnderscore]
def hankelWeight (n n₁ n₂ : ℕ) (i : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin n₁ × Fin n₂)).filter fun p ↦ p.1.1 + p.2.1 = i.1).card

/-- Definitional expansion of `hankelWeight`. -/
theorem hankelWeight_def (n n₁ n₂ : ℕ) (i : Fin n) :
    hankelWeight n n₁ n₂ i =
      ((Finset.univ : Finset (Fin n₁ × Fin n₂)).filter fun p ↦ p.1.1 + p.2.1 = i.1).card := rfl

/-- Every antidiagonal weight `w_i` is at least `1` when `n₁ + n₂ = n + 1` and `n₁, n₂ > 0`. -/
theorem one_le_hankelWeight {n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (i : Fin n) :
    1 ≤ hankelWeight n n₁ n₂ i := by
  rw [hankelWeight_def, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  by_cases hi : i.1 < n₁
  · refine ⟨(⟨i.1, hi⟩, ⟨0, hn₂⟩), by simp⟩
  · refine ⟨(⟨n₁ - 1, Nat.sub_lt hn₁ Nat.one_pos⟩, ⟨i.1 - (n₁ - 1), by omega⟩), ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega

/-- Every antidiagonal weight `w_i` is at most `min n₁ n₂`. -/
theorem hankelWeight_le_min (n n₁ n₂ : ℕ) (i : Fin n) :
    hankelWeight n n₁ n₂ i ≤ min n₁ n₂ := by
  rw [hankelWeight_def, le_min_iff]
  constructor
  · have hinj : Set.InjOn Prod.fst
        ((Finset.univ : Finset (Fin n₁ × Fin n₂)).filter fun p ↦ p.1.1 + p.2.1 = i.1 :
          Set (Fin n₁ × Fin n₂)) := by
      intro p hp q hq hpq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
      exact Prod.ext hpq (Fin.ext (by omega))
    calc ((Finset.univ : Finset (Fin n₁ × Fin n₂)).filter fun p ↦ p.1.1 + p.2.1 = i.1).card
        = (((Finset.univ : Finset (Fin n₁ × Fin n₂)).filter
            fun p ↦ p.1.1 + p.2.1 = i.1).image Prod.fst).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin n₁)).card := Finset.card_le_univ _
      _ = n₁ := Fintype.card_fin n₁
  · have hinj : Set.InjOn Prod.snd
        ((Finset.univ : Finset (Fin n₁ × Fin n₂)).filter fun p ↦ p.1.1 + p.2.1 = i.1 :
          Set (Fin n₁ × Fin n₂)) := by
      intro p hp q hq hpq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
      exact Prod.ext (Fin.ext (by omega)) hpq
    calc ((Finset.univ : Finset (Fin n₁ × Fin n₂)).filter fun p ↦ p.1.1 + p.2.1 = i.1).card
        = (((Finset.univ : Finset (Fin n₁ × Fin n₂)).filter
            fun p ↦ p.1.1 + p.2.1 = i.1).image Prod.snd).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin n₂)).card := Finset.card_le_univ _
      _ = n₂ := Fintype.card_fin n₂

/-- Composition `ℋ^*(ℋ(X))` scales column `i` of `X` by the antidiagonal weight `w_i`. -/
theorem hankelAdjoint_hankelLift_apply (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (X : Matrix (Fin s) (Fin n) ℂ) (ℓ : Fin s) (i : Fin n) :
    hankelAdjoint s n n₁ n₂ hn (hankelLift s n n₁ n₂ hn X) ℓ i =
      (hankelWeight n n₁ n₂ i : ℂ) * X ℓ i := by
  rw [hankelAdjoint_apply, hankelWeight_def]
  have hcongr :
      ∑ p ∈ (Finset.univ : Finset (Fin n₁ × Fin n₂)).filter (fun p ↦ p.1.1 + p.2.1 = i.1),
        blockRow (hankelLift s n n₁ n₂ hn X) p.1 ℓ p.2 =
      ∑ _p ∈ (Finset.univ : Finset (Fin n₁ × Fin n₂)).filter (fun p ↦ p.1.1 + p.2.1 = i.1),
        X ℓ i := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [blockRow_hankelLift]
    congr 1
    exact Fin.ext hp
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]

/-- Diagonal column-scaling operator `𝒟(X)[ℓ, i] = √w_i · X[ℓ, i]`. -/
@[expose, nolint defsWithUnderscore]
def hankelDiagScale (s n n₁ n₂ : ℕ) (X : Matrix (Fin s) (Fin n) ℂ) : Matrix (Fin s) (Fin n) ℂ :=
  fun ℓ i ↦ (Real.sqrt (hankelWeight n n₁ n₂ i : ℝ) : ℂ) * X ℓ i

/-- Definitional expansion of `hankelDiagScale`. -/
theorem hankelDiagScale_def (s n n₁ n₂ : ℕ) (X : Matrix (Fin s) (Fin n) ℂ) :
    hankelDiagScale s n n₁ n₂ X =
      fun ℓ i ↦ (Real.sqrt (hankelWeight n n₁ n₂ i : ℝ) : ℂ) * X ℓ i := rfl

/-- Entrywise evaluation of `hankelDiagScale`. -/
@[simp, grind =]
theorem hankelDiagScale_apply (s n n₁ n₂ : ℕ) (X : Matrix (Fin s) (Fin n) ℂ)
    (ℓ : Fin s) (i : Fin n) :
    hankelDiagScale s n n₁ n₂ X ℓ i =
      (Real.sqrt (hankelWeight n n₁ n₂ i : ℝ) : ℂ) * X ℓ i := rfl

/-- Bundled `ℂ`-linear map for `hankelDiagScale`. -/
@[expose, nolint defsWithUnderscore]
def hankelDiagScaleLinearMap (s n n₁ n₂ : ℕ) :
    Matrix (Fin s) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin s) (Fin n) ℂ where
  toFun := hankelDiagScale s n n₁ n₂
  map_add' _ _ := by ext ℓ i; simp [mul_add]
  map_smul' _ _ := by ext ℓ i; simp [mul_left_comm]

/-- Evaluation of `hankelDiagScaleLinearMap`. -/
@[simp]
theorem hankelDiagScaleLinearMap_apply (s n n₁ n₂ : ℕ) (X : Matrix (Fin s) (Fin n) ℂ) :
    hankelDiagScaleLinearMap s n n₁ n₂ X = hankelDiagScale s n n₁ n₂ X := rfl

/-- Inverse diagonal column-scaling operator `𝒟⁻¹(X)[ℓ, i] = (√w_i)⁻¹ · X[ℓ, i]`. -/
@[expose, nolint defsWithUnderscore]
def hankelDiagScaleInv (s n n₁ n₂ : ℕ) (X : Matrix (Fin s) (Fin n) ℂ) :
    Matrix (Fin s) (Fin n) ℂ :=
  fun ℓ i ↦ ((Real.sqrt (hankelWeight n n₁ n₂ i : ℝ))⁻¹ : ℂ) * X ℓ i

/-- Definitional expansion of `hankelDiagScaleInv`. -/
theorem hankelDiagScaleInv_def (s n n₁ n₂ : ℕ) (X : Matrix (Fin s) (Fin n) ℂ) :
    hankelDiagScaleInv s n n₁ n₂ X =
      fun ℓ i ↦ ((Real.sqrt (hankelWeight n n₁ n₂ i : ℝ))⁻¹ : ℂ) * X ℓ i := rfl

/-- Entrywise evaluation of `hankelDiagScaleInv`. -/
@[simp, grind =]
theorem hankelDiagScaleInv_apply (s n n₁ n₂ : ℕ) (X : Matrix (Fin s) (Fin n) ℂ)
    (ℓ : Fin s) (i : Fin n) :
    hankelDiagScaleInv s n n₁ n₂ X ℓ i =
      ((Real.sqrt (hankelWeight n n₁ n₂ i : ℝ))⁻¹ : ℂ) * X ℓ i := rfl

/-- Bundled `ℂ`-linear map for `hankelDiagScaleInv`. -/
@[expose, nolint defsWithUnderscore]
def hankelDiagScaleInvLinearMap (s n n₁ n₂ : ℕ) :
    Matrix (Fin s) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin s) (Fin n) ℂ where
  toFun := hankelDiagScaleInv s n n₁ n₂
  map_add' _ _ := by ext ℓ i; simp [mul_add]
  map_smul' _ _ := by ext ℓ i; simp [mul_left_comm]

/-- Evaluation of `hankelDiagScaleInvLinearMap`. -/
@[simp]
theorem hankelDiagScaleInvLinearMap_apply (s n n₁ n₂ : ℕ) (X : Matrix (Fin s) (Fin n) ℂ) :
    hankelDiagScaleInvLinearMap s n n₁ n₂ X = hankelDiagScaleInv s n n₁ n₂ X := rfl

/-- Moore--Penrose pseudoinverse `ℋ† = 𝒟⁻² ℋ^*` of the vectorized Hankel lift. -/
@[expose, nolint defsWithUnderscore]
def hankelPseudoinv (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) : Matrix (Fin s) (Fin n) ℂ :=
  hankelDiagScaleInv s n n₁ n₂ (hankelDiagScaleInv s n n₁ n₂ (hankelAdjoint s n n₁ n₂ hn Z))

/-- Definitional expansion of `hankelPseudoinv`. -/
theorem hankelPseudoinv_def (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    hankelPseudoinv s n n₁ n₂ hn Z =
      hankelDiagScaleInv s n n₁ n₂ (hankelDiagScaleInv s n n₁ n₂ (hankelAdjoint s n n₁ n₂ hn Z)) :=
  rfl

/-- Entrywise evaluation `ℋ†(Z)[ℓ, i] = w_i⁻¹ · ℋ^*(Z)[ℓ, i]`. -/
@[simp, grind =]
theorem hankelPseudoinv_apply (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) (ℓ : Fin s) (i : Fin n) :
    hankelPseudoinv s n n₁ n₂ hn Z ℓ i =
      ((hankelWeight n n₁ n₂ i : ℝ)⁻¹ : ℂ) * hankelAdjoint s n n₁ n₂ hn Z ℓ i := by
  simp only [hankelPseudoinv_def, hankelDiagScaleInv_apply, ← mul_assoc]
  congr 1
  norm_cast
  rw [← mul_inv, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Bundled `ℂ`-linear map for `hankelPseudoinv`. -/
@[expose, nolint defsWithUnderscore]
def hankelPseudoinvLinearMap (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) :
    Matrix (Fin (s * n₁)) (Fin n₂) ℂ →ₗ[ℂ] Matrix (Fin s) (Fin n) ℂ where
  toFun := hankelPseudoinv s n n₁ n₂ hn
  map_add' A B := by
    ext ℓ i
    simp only [hankelPseudoinv_apply, Matrix.add_apply, hankelAdjoint_add, mul_add]
  map_smul' c Z := by
    ext ℓ i
    simp only [hankelPseudoinv_apply, Matrix.smul_apply, hankelAdjoint_smul, smul_eq_mul,
      RingHom.id_apply, mul_left_comm]

/-- Evaluation of `hankelPseudoinvLinearMap`. -/
@[simp]
theorem hankelPseudoinvLinearMap_apply (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    hankelPseudoinvLinearMap s n n₁ n₂ hn Z = hankelPseudoinv s n n₁ n₂ hn Z := rfl

/-- Normalized vectorized Hankel lift `𝒢 = ℋ 𝒟⁻¹`. -/
@[expose, nolint defsWithUnderscore]
def hankelNormLift (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) (X : Matrix (Fin s) (Fin n) ℂ) :
    Matrix (Fin (s * n₁)) (Fin n₂) ℂ :=
  hankelLift s n n₁ n₂ hn (hankelDiagScaleInv s n n₁ n₂ X)

/-- Definitional expansion of `hankelNormLift`. -/
theorem hankelNormLift_def (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) (X : Matrix (Fin s) (Fin n) ℂ) :
    hankelNormLift s n n₁ n₂ hn X = hankelLift s n n₁ n₂ hn (hankelDiagScaleInv s n n₁ n₂ X) :=
  rfl

/-- Entrywise evaluation of `hankelNormLift`. -/
@[simp, grind =]
theorem hankelNormLift_apply (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (X : Matrix (Fin s) (Fin n) ℂ) (i : Fin (s * n₁)) (q : Fin n₂) :
    hankelNormLift s n n₁ n₂ hn X i q =
      ((Real.sqrt (hankelWeight n n₁ n₂
        (hankelIndex n n₁ n₂ hn ((hankelRowEquiv s n₁).symm i).1 q) : ℝ))⁻¹ : ℂ) *
        X ((hankelRowEquiv s n₁).symm i).2
          (hankelIndex n n₁ n₂ hn ((hankelRowEquiv s n₁).symm i).1 q) := rfl

@[simp] theorem hankelNormLift_add (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (X Y : Matrix (Fin s) (Fin n) ℂ) :
    hankelNormLift s n n₁ n₂ hn (X + Y) =
      hankelNormLift s n n₁ n₂ hn X + hankelNormLift s n n₁ n₂ hn Y := by
  ext i q; simp [hankelNormLift_apply, mul_add]

@[simp] theorem hankelNormLift_sub (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (X Y : Matrix (Fin s) (Fin n) ℂ) :
    hankelNormLift s n n₁ n₂ hn (X - Y) =
      hankelNormLift s n n₁ n₂ hn X - hankelNormLift s n n₁ n₂ hn Y := by
  ext i q; simp [hankelNormLift_apply, mul_sub]

@[simp] theorem hankelNormLift_smul (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) (c : ℂ)
    (X : Matrix (Fin s) (Fin n) ℂ) :
    hankelNormLift s n n₁ n₂ hn (c • X) = c • hankelNormLift s n n₁ n₂ hn X := by
  ext i q; simp [hankelNormLift_apply, mul_left_comm]

/-- Bundled `ℂ`-linear map for `hankelNormLift`. -/
@[expose, nolint defsWithUnderscore]
def hankelNormLiftLinearMap (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) :
    Matrix (Fin s) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin (s * n₁)) (Fin n₂) ℂ where
  toFun := hankelNormLift s n n₁ n₂ hn
  map_add' := hankelNormLift_add s n n₁ n₂ hn
  map_smul' := hankelNormLift_smul s n n₁ n₂ hn

/-- Evaluation of `hankelNormLiftLinearMap`. -/
@[simp]
theorem hankelNormLiftLinearMap_apply (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (X : Matrix (Fin s) (Fin n) ℂ) :
    hankelNormLiftLinearMap s n n₁ n₂ hn X = hankelNormLift s n n₁ n₂ hn X := rfl

/-- Adjoint `𝒢^* = 𝒟⁻¹ ℋ^*` of the normalized vectorized Hankel lift. -/
@[expose, nolint defsWithUnderscore]
def hankelNormAdjoint (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) : Matrix (Fin s) (Fin n) ℂ :=
  hankelDiagScaleInv s n n₁ n₂ (hankelAdjoint s n n₁ n₂ hn Z)

/-- Definitional expansion of `hankelNormAdjoint`. -/
theorem hankelNormAdjoint_def (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    hankelNormAdjoint s n n₁ n₂ hn Z =
      hankelDiagScaleInv s n n₁ n₂ (hankelAdjoint s n n₁ n₂ hn Z) := rfl

/-- Entrywise evaluation of `hankelNormAdjoint`. -/
@[simp, grind =]
theorem hankelNormAdjoint_apply (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) (ℓ : Fin s) (i : Fin n) :
    hankelNormAdjoint s n n₁ n₂ hn Z ℓ i =
      ((Real.sqrt (hankelWeight n n₁ n₂ i : ℝ))⁻¹ : ℂ) * hankelAdjoint s n n₁ n₂ hn Z ℓ i := rfl

@[simp] theorem hankelNormAdjoint_add (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (A B : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    hankelNormAdjoint s n n₁ n₂ hn (A + B) =
      hankelNormAdjoint s n n₁ n₂ hn A + hankelNormAdjoint s n n₁ n₂ hn B := by
  ext ℓ i
  simp only [hankelNormAdjoint_apply, Matrix.add_apply, hankelAdjoint_add, mul_add]

@[simp] theorem hankelNormAdjoint_sub (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (A B : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    hankelNormAdjoint s n n₁ n₂ hn (A - B) =
      hankelNormAdjoint s n n₁ n₂ hn A - hankelNormAdjoint s n n₁ n₂ hn B := by
  ext ℓ i
  simp only [hankelNormAdjoint_apply, Matrix.sub_apply, hankelAdjoint_sub, mul_sub]

@[simp] theorem hankelNormAdjoint_smul (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) (c : ℂ)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    hankelNormAdjoint s n n₁ n₂ hn (c • Z) = c • hankelNormAdjoint s n n₁ n₂ hn Z := by
  ext ℓ i
  simp only [hankelNormAdjoint_apply, Matrix.smul_apply, hankelAdjoint_smul, smul_eq_mul,
    mul_left_comm]

/-- Bundled `ℂ`-linear map for `hankelNormAdjoint`. -/
@[expose, nolint defsWithUnderscore]
def hankelNormAdjointLinearMap (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) :
    Matrix (Fin (s * n₁)) (Fin n₂) ℂ →ₗ[ℂ] Matrix (Fin s) (Fin n) ℂ where
  toFun := hankelNormAdjoint s n n₁ n₂ hn
  map_add' := hankelNormAdjoint_add s n n₁ n₂ hn
  map_smul' := hankelNormAdjoint_smul s n n₁ n₂ hn

/-- Evaluation of `hankelNormAdjointLinearMap`. -/
@[simp]
theorem hankelNormAdjointLinearMap_apply (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    hankelNormAdjointLinearMap s n n₁ n₂ hn Z = hankelNormAdjoint s n n₁ n₂ hn Z := rfl

private lemma hankelNormAdjoint_hankelNormLift_of_support {s n n₁ n₂ : ℕ}
    (hn : n₁ + n₂ = n + 1) {Y : Matrix (Fin s) (Fin n) ℂ}
    (hY : ∀ ℓ i, hankelWeight n n₁ n₂ i = 0 → Y ℓ i = 0) :
    hankelNormAdjoint s n n₁ n₂ hn (hankelNormLift s n n₁ n₂ hn Y) = Y := by
  ext ℓ i
  rcases eq_or_ne (hankelWeight n n₁ n₂ i) 0 with hw0 | hwne
  · simp [hankelNormAdjoint_apply, hw0, hY ℓ i hw0]
  · rw [hankelNormAdjoint_apply, hankelNormLift_def, hankelAdjoint_hankelLift_apply,
      hankelDiagScaleInv_apply, ← mul_assoc, ← mul_assoc]
    have hsqrt : Real.sqrt (hankelWeight n n₁ n₂ i : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hwne))).ne'
    have hcsqrt : (Real.sqrt (hankelWeight n n₁ n₂ i : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsqrt
    have hsq : (hankelWeight n n₁ n₂ i : ℂ) =
        (Real.sqrt (hankelWeight n n₁ n₂ i : ℝ) : ℂ) *
          (Real.sqrt (hankelWeight n n₁ n₂ i : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rw [hsq, ← mul_assoc ((Real.sqrt _ : ℝ)⁻¹ : ℂ) (Real.sqrt _ : ℂ), inv_mul_cancel₀ hcsqrt,
      one_mul, mul_inv_cancel₀ hcsqrt, one_mul]

/-- Left-inverse property `ℋ†(ℋ(X)) = X` of the Moore--Penrose pseudoinverse when `n₁, n₂ > 0`. -/
theorem hankelPseudoinv_hankelLift (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) (hn₁ : 0 < n₁)
    (hn₂ : 0 < n₂) (X : Matrix (Fin s) (Fin n) ℂ) :
    hankelPseudoinv s n n₁ n₂ hn (hankelLift s n n₁ n₂ hn X) = X := by
  ext ℓ i
  rw [hankelPseudoinv_apply, hankelAdjoint_hankelLift_apply, ← mul_assoc]
  have hw : (hankelWeight n n₁ n₂ i : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mp (one_le_hankelWeight hn hn₁ hn₂ i))
  have hcw : ((hankelWeight n n₁ n₂ i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
  rw [← Complex.ofReal_natCast, inv_mul_cancel₀ hcw, one_mul]

/-- Left-isometry property `𝒢^*(𝒢(X)) = X` of the normalized Hankel lift when `n₁, n₂ > 0`. -/
theorem hankelNormAdjoint_hankelNormLift (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) (hn₁ : 0 < n₁)
    (hn₂ : 0 < n₂) (X : Matrix (Fin s) (Fin n) ℂ) :
    hankelNormAdjoint s n n₁ n₂ hn (hankelNormLift s n n₁ n₂ hn X) = X :=
  hankelNormAdjoint_hankelNormLift_of_support hn fun _ i hw0 ↦ by
    have := one_le_hankelWeight hn hn₁ hn₂ i
    omega

/-- Exact equality `𝒢(𝒢^*(Z)) = ℋ(ℋ†(Z))`. -/
theorem hankelNormLift_hankelNormAdjoint_eq (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    hankelNormLift s n n₁ n₂ hn (hankelNormAdjoint s n n₁ n₂ hn Z) =
      hankelLift s n n₁ n₂ hn (hankelPseudoinv s n n₁ n₂ hn Z) := rfl

/-- Exact Frobenius inner-product adjointness `⟪𝒢(X), Z⟫_F = ⟪X, 𝒢^*(Z)⟫_F`. -/
theorem trace_conjTranspose_hankelNormLift_mul (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (X : Matrix (Fin s) (Fin n) ℂ) (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    ((hankelNormLift s n n₁ n₂ hn X)ᴴ * Z).trace =
      (Xᴴ * hankelNormAdjoint s n n₁ n₂ hn Z).trace := by
  rw [hankelNormLift_def, trace_conjTranspose_hankelLift_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    hankelDiagScaleInv_apply, hankelNormAdjoint_apply, star_mul', star_inv₀, Complex.star_def,
    Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
  ring

/-- Idempotence `𝒢𝒢^*(𝒢𝒢^*(Z)) = 𝒢𝒢^*(Z)` of the normalized Hankel projector. -/
theorem hankelNormLift_proj_idem (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    hankelNormLift s n n₁ n₂ hn
      (hankelNormAdjoint s n n₁ n₂ hn
        (hankelNormLift s n n₁ n₂ hn (hankelNormAdjoint s n n₁ n₂ hn Z))) =
      hankelNormLift s n n₁ n₂ hn (hankelNormAdjoint s n n₁ n₂ hn Z) := by
  congr 1
  exact hankelNormAdjoint_hankelNormLift_of_support hn fun ℓ i hw0 ↦ by
    simp [hankelNormAdjoint_apply, hw0]

/-- Frobenius self-adjointness `⟪𝒢𝒢^*(A), B⟫_F = ⟪A, 𝒢𝒢^*(B)⟫_F`. -/
theorem trace_conjTranspose_hankelNormLift_proj_mul (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (A B : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    ((hankelNormLift s n n₁ n₂ hn (hankelNormAdjoint s n n₁ n₂ hn A))ᴴ * B).trace =
      (Aᴴ * hankelNormLift s n n₁ n₂ hn (hankelNormAdjoint s n n₁ n₂ hn B)).trace := by
  rw [trace_conjTranspose_hankelNormLift_mul]
  have hsymm :
      (Aᴴ * hankelNormLift s n n₁ n₂ hn (hankelNormAdjoint s n n₁ n₂ hn B)).trace =
        star (((hankelNormLift s n n₁ n₂ hn (hankelNormAdjoint s n n₁ n₂ hn B))ᴴ * A).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [hsymm, trace_conjTranspose_hankelNormLift_mul, ← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Reproduction `𝒢𝒢^*(ℋ(X)) = ℋ(X)` on the range of `ℋ`. -/
theorem hankelNormLift_proj_hankelLift (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (X : Matrix (Fin s) (Fin n) ℂ) :
    hankelNormLift s n n₁ n₂ hn
      (hankelNormAdjoint s n n₁ n₂ hn (hankelLift s n n₁ n₂ hn X)) =
      hankelLift s n n₁ n₂ hn X := by
  ext i q
  rw [hankelNormLift_hankelNormAdjoint_eq, hankelLift_apply, hankelLift_apply,
    hankelPseudoinv_apply, hankelAdjoint_hankelLift_apply, ← mul_assoc]
  set p := (hankelRowEquiv s n₁).symm i
  set idx := hankelIndex n n₁ n₂ hn p.1 q
  have hmem : (p.1, q) ∈
      (Finset.univ : Finset (Fin n₁ × Fin n₂)).filter (fun r ↦ r.1.1 + r.2.1 = idx.1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hwpos : 0 < hankelWeight n n₁ n₂ idx := Finset.card_pos.mpr ⟨(p.1, q), hmem⟩
  have hcw : ((hankelWeight n n₁ n₂ idx : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hwpos.ne')
  rw [← Complex.ofReal_natCast, inv_mul_cancel₀ hcw, one_mul]

/-- Frobenius contraction `‖𝒢𝒢^*(Z)‖_F ≤ ‖Z‖_F`. -/
theorem matrixFrobNorm_hankelNormLift_proj_le (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    Matrix.matrixFrobNorm
      (hankelNormLift s n n₁ n₂ hn (hankelNormAdjoint s n n₁ n₂ hn Z)) ≤
      Matrix.matrixFrobNorm Z := by
  let P := hankelNormLift s n n₁ n₂ hn (hankelNormAdjoint s n n₁ n₂ hn Z)
  have horth : (Pᴴ * (Z - P)).trace = 0 := by
    rw [trace_conjTranspose_hankelNormLift_proj_mul, hankelNormAdjoint_sub, hankelNormLift_sub,
      hankelNormLift_proj_idem, sub_self, Matrix.mul_zero, Matrix.trace_zero]
  have horth' : ((Z - P)ᴴ * P).trace = 0 := by
    have hstar := congrArg star horth
    simpa only [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, star_zero] using hstar
  have hsplit : Z = P + (Z - P) := by abel
  have hpyth : Matrix.matrixFrobNorm Z ^ 2 =
      Matrix.matrixFrobNorm P ^ 2 + Matrix.matrixFrobNorm (Z - P) ^ 2 := by
    conv_lhs => rw [hsplit]
    simp only [Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, Matrix.conjTranspose_add,
      Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, horth, horth', add_zero, zero_add,
      map_add]
  refine (sq_le_sq₀ (Matrix.matrixFrobNorm_nonneg _) (Matrix.matrixFrobNorm_nonneg _)).mp ?_
  linarith [sq_nonneg (Matrix.matrixFrobNorm (Z - P))]

/-- Frobenius contraction `‖𝒢^*(Z)‖_F ≤ ‖Z‖_F`. -/
theorem matrixFrobNorm_hankelNormAdjoint_le (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    Matrix.matrixFrobNorm (hankelNormAdjoint s n n₁ n₂ hn Z) ≤ Matrix.matrixFrobNorm Z := by
  have heq :
      Matrix.matrixFrobNorm (hankelNormAdjoint s n n₁ n₂ hn Z) =
        Matrix.matrixFrobNorm
          (hankelNormLift s n n₁ n₂ hn (hankelNormAdjoint s n n₁ n₂ hn Z)) := by
    refine (sq_eq_sq₀ (Matrix.matrixFrobNorm_nonneg _) (Matrix.matrixFrobNorm_nonneg _)).mp ?_
    rw [Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
      Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
      trace_conjTranspose_hankelNormLift_mul,
      hankelNormAdjoint_hankelNormLift_of_support hn fun ℓ i hw0 ↦ by
        simp [hankelNormAdjoint_apply, hw0]]
  rw [heq]
  exact matrixFrobNorm_hankelNormLift_proj_le s n n₁ n₂ hn Z

/-- Frobenius isometry `‖𝒢(X)‖_F = ‖X‖_F` when `n₁, n₂ > 0`. -/
theorem matrixFrobNorm_hankelNormLift (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1) (hn₁ : 0 < n₁)
    (hn₂ : 0 < n₂) (X : Matrix (Fin s) (Fin n) ℂ) :
    Matrix.matrixFrobNorm (hankelNormLift s n n₁ n₂ hn X) = Matrix.matrixFrobNorm X := by
  refine (sq_eq_sq₀ (Matrix.matrixFrobNorm_nonneg _) (Matrix.matrixFrobNorm_nonneg _)).mp ?_
  rw [Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
    Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
    trace_conjTranspose_hankelNormLift_mul,
    hankelNormAdjoint_hankelNormLift s n n₁ n₂ hn hn₁ hn₂ X]

/-- Frobenius contraction `‖ℋ†(Z)‖_F ≤ ‖Z‖_F`. -/
theorem matrixFrobNorm_hankelPseudoinv_le (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    Matrix.matrixFrobNorm (hankelPseudoinv s n n₁ n₂ hn Z) ≤ Matrix.matrixFrobNorm Z := by
  have hle :
      Matrix.matrixFrobNorm (hankelPseudoinv s n n₁ n₂ hn Z) ≤
        Matrix.matrixFrobNorm (hankelNormAdjoint s n n₁ n₂ hn Z) := by
    refine (sq_le_sq₀ (Matrix.matrixFrobNorm_nonneg _) (Matrix.matrixFrobNorm_nonneg _)).mp ?_
    rw [Matrix.matrixFrobNorm_sq, Matrix.matrixFrobNorm_sq]
    refine Finset.sum_le_sum fun ℓ _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
    rcases eq_or_ne (hankelWeight n n₁ n₂ i) 0 with hw0 | hwne
    · simp [hankelPseudoinv_apply, hankelNormAdjoint_apply, hw0]
    · have hw1 : (1 : ℝ) ≤ (hankelWeight n n₁ n₂ i : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hwne
      have hsqrt1 : 1 ≤ Real.sqrt (hankelWeight n n₁ n₂ i : ℝ) := by
        simpa using Real.sqrt_le_sqrt hw1
      have hinv1 : (Real.sqrt (hankelWeight n n₁ n₂ i : ℝ))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ hsqrt1
      have hrel :
          hankelPseudoinv s n n₁ n₂ hn Z ℓ i =
            ((Real.sqrt (hankelWeight n n₁ n₂ i : ℝ))⁻¹ : ℂ) *
              hankelNormAdjoint s n n₁ n₂ hn Z ℓ i := by
        rw [hankelPseudoinv_def, hankelNormAdjoint_def, hankelDiagScaleInv_apply]
      have hnorm_le :
          ‖hankelPseudoinv s n n₁ n₂ hn Z ℓ i‖ ≤ ‖hankelNormAdjoint s n n₁ n₂ hn Z ℓ i‖ := by
        rw [hrel, norm_mul, norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) hinv1
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  exact hle.trans (matrixFrobNorm_hankelNormAdjoint_le s n n₁ n₂ hn Z)

/-- Factorization `ℋ(X) = 𝒢(𝒟(X))` when `n₁, n₂ > 0`. -/
theorem hankelLift_eq_hankelNormLift_hankelDiagScale (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (X : Matrix (Fin s) (Fin n) ℂ) :
    hankelLift s n n₁ n₂ hn X = hankelNormLift s n n₁ n₂ hn (hankelDiagScale s n n₁ n₂ X) := by
  rw [hankelNormLift_def]
  congr 1
  ext ℓ i
  rw [hankelDiagScaleInv_apply, hankelDiagScale_apply, ← mul_assoc]
  have hwpos : 0 < (hankelWeight n n₁ n₂ i : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (one_le_hankelWeight hn hn₁ hn₂ i))
  have hcsqrt : (Real.sqrt (hankelWeight n n₁ n₂ i : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hwpos).ne'
  rw [inv_mul_cancel₀ hcsqrt, one_mul]

end HankelOperators

/-! ### 3. Blind Super-Resolution Sensing Operator and Adjoint -/

section SensingOperator

/-- Linear sensing operator `𝒜 : ℂ^{s × n} → ℂ^n` defined by `𝒜(X)[j] = ⟪b_j, X[:, j]⟫`. -/
@[expose, nolint defsWithUnderscore]
def sensingOp {s n : ℕ} (B : Fin n → EuclideanSpace ℂ (Fin s)) (X : Matrix (Fin s) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun j ↦ ∑ ℓ : Fin s, star ((B j).ofLp ℓ) * X ℓ j

/-- Definitional expansion of `sensingOp`. -/
theorem sensingOp_def {s n : ℕ} (B : Fin n → EuclideanSpace ℂ (Fin s))
    (X : Matrix (Fin s) (Fin n) ℂ) :
    sensingOp B X = WithLp.toLp 2 fun j ↦ ∑ ℓ : Fin s, star ((B j).ofLp ℓ) * X ℓ j := rfl

/-- Coordinate evaluation of `sensingOp`. -/
@[simp, grind =]
theorem sensingOp_apply {s n : ℕ} (B : Fin n → EuclideanSpace ℂ (Fin s))
    (X : Matrix (Fin s) (Fin n) ℂ) (j : Fin n) :
    (sensingOp B X).ofLp j = ∑ ℓ : Fin s, star ((B j).ofLp ℓ) * X ℓ j := rfl

@[simp] theorem sensingOp_zero {s n : ℕ} (B : Fin n → EuclideanSpace ℂ (Fin s)) :
    sensingOp B 0 = 0 := by ext j; simp [sensingOp_apply]
@[simp] theorem sensingOp_add {s n : ℕ} (B : Fin n → EuclideanSpace ℂ (Fin s))
    (X Y : Matrix (Fin s) (Fin n) ℂ) :
    sensingOp B (X + Y) = sensingOp B X + sensingOp B Y := by
  ext j; simp [sensingOp_apply, mul_add, Finset.sum_add_distrib]
@[simp] theorem sensingOp_sub {s n : ℕ} (B : Fin n → EuclideanSpace ℂ (Fin s))
    (X Y : Matrix (Fin s) (Fin n) ℂ) :
    sensingOp B (X - Y) = sensingOp B X - sensingOp B Y := by
  ext j; simp [sensingOp_apply, mul_sub, Finset.sum_sub_distrib]
@[simp] theorem sensingOp_smul {s n : ℕ} (B : Fin n → EuclideanSpace ℂ (Fin s)) (c : ℂ)
    (X : Matrix (Fin s) (Fin n) ℂ) :
    sensingOp B (c • X) = c • sensingOp B X := by
  ext j; simp [sensingOp_apply, Finset.mul_sum, mul_left_comm]

/-- Bundled `ℂ`-linear map for `sensingOp`. -/
@[expose, nolint defsWithUnderscore]
def sensingOpLinearMap {s n : ℕ} (B : Fin n → EuclideanSpace ℂ (Fin s)) :
    Matrix (Fin s) (Fin n) ℂ →ₗ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun := sensingOp B
  map_add' := sensingOp_add B
  map_smul' := sensingOp_smul B

/-- Evaluation of `sensingOpLinearMap`. -/
@[simp]
theorem sensingOpLinearMap_apply {s n : ℕ} (B : Fin n → EuclideanSpace ℂ (Fin s))
    (X : Matrix (Fin s) (Fin n) ℂ) :
    sensingOpLinearMap B X = sensingOp B X := rfl

/-- Adjoint sensing operator `𝒜^* : ℂ^n → ℂ^{s × n}` defined by `𝒜^*(y)[ℓ, j] = y[j] · b_j[ℓ]`. -/
@[expose, nolint defsWithUnderscore]
def sensingAdjoint {s n : ℕ} (B : Fin n → EuclideanSpace ℂ (Fin s))
    (y : EuclideanSpace ℂ (Fin n)) : Matrix (Fin s) (Fin n) ℂ :=
  fun ℓ j ↦ y.ofLp j * (B j).ofLp ℓ

/-- Definitional expansion of `sensingAdjoint`. -/
theorem sensingAdjoint_def {s n : ℕ} (B : Fin n → EuclideanSpace ℂ (Fin s))
    (y : EuclideanSpace ℂ (Fin n)) :
    sensingAdjoint B y = fun ℓ j ↦ y.ofLp j * (B j).ofLp ℓ := rfl

/-- Entrywise evaluation of `sensingAdjoint`. -/
@[simp, grind =]
theorem sensingAdjoint_apply {s n : ℕ} (B : Fin n → EuclideanSpace ℂ (Fin s))
    (y : EuclideanSpace ℂ (Fin n)) (ℓ : Fin s) (j : Fin n) :
    sensingAdjoint B y ℓ j = y.ofLp j * (B j).ofLp ℓ := rfl

@[simp] theorem sensingAdjoint_zero {s n : ℕ} (B : Fin n → EuclideanSpace ℂ (Fin s)) :
    sensingAdjoint B 0 = 0 := by ext ℓ j; simp [sensingAdjoint_apply]
@[simp] theorem sensingAdjoint_add {s n : ℕ} (B : Fin n → EuclideanSpace ℂ (Fin s))
    (y z : EuclideanSpace ℂ (Fin n)) :
    sensingAdjoint B (y + z) = sensingAdjoint B y + sensingAdjoint B z := by
  ext ℓ j; simp [sensingAdjoint_apply, add_mul]
@[simp] theorem sensingAdjoint_sub {s n : ℕ} (B : Fin n → EuclideanSpace ℂ (Fin s))
    (y z : EuclideanSpace ℂ (Fin n)) :
    sensingAdjoint B (y - z) = sensingAdjoint B y - sensingAdjoint B z := by
  ext ℓ j; simp [sensingAdjoint_apply, sub_mul]
@[simp] theorem sensingAdjoint_smul {s n : ℕ} (B : Fin n → EuclideanSpace ℂ (Fin s)) (c : ℂ)
    (y : EuclideanSpace ℂ (Fin n)) :
    sensingAdjoint B (c • y) = c • sensingAdjoint B y := by
  ext ℓ j; simp [sensingAdjoint_apply, mul_assoc]

/-- Bundled `ℂ`-linear map for `sensingAdjoint`. -/
@[expose, nolint defsWithUnderscore]
def sensingAdjointLinearMap {s n : ℕ} (B : Fin n → EuclideanSpace ℂ (Fin s)) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] Matrix (Fin s) (Fin n) ℂ where
  toFun := sensingAdjoint B
  map_add' := sensingAdjoint_add B
  map_smul' := sensingAdjoint_smul B

/-- Evaluation of `sensingAdjointLinearMap`. -/
@[simp]
theorem sensingAdjointLinearMap_apply {s n : ℕ} (B : Fin n → EuclideanSpace ℂ (Fin s))
    (y : EuclideanSpace ℂ (Fin n)) :
    sensingAdjointLinearMap B y = sensingAdjoint B y := rfl

/-- Exact adjoint identity `⟪y, 𝒜(X)⟫_ℂ = ⟪𝒜^*(y), X⟫_F`. -/
theorem inner_sensingOp_left {s n : ℕ} (B : Fin n → EuclideanSpace ℂ (Fin s))
    (X : Matrix (Fin s) (Fin n) ℂ) (y : EuclideanSpace ℂ (Fin n)) :
    ⟪y, sensingOp B X⟫_ℂ = ((sensingAdjoint B y)ᴴ * X).trace := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', sensingOp_apply, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, sensingAdjoint_apply,
    Finset.mul_sum, star_mul', Complex.star_def]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
  ring

/-- Columnwise commutation `𝒟 ∘ 𝒜^* ∘ 𝒜 = 𝒜^* ∘ 𝒜 ∘ 𝒟`. -/
theorem hankelDiagScale_sensingAdjoint_sensingOp_comm (s n n₁ n₂ : ℕ)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (X : Matrix (Fin s) (Fin n) ℂ) :
    hankelDiagScale s n n₁ n₂ (sensingAdjoint B (sensingOp B X)) =
      sensingAdjoint B (sensingOp B (hankelDiagScale s n n₁ n₂ X)) := by
  ext ℓ j
  simp only [hankelDiagScale_apply, sensingAdjoint_apply, sensingOp_apply, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
  ring

/-- Columnwise commutation `𝒟⁻¹ ∘ 𝒜^* ∘ 𝒜 = 𝒜^* ∘ 𝒜 ∘ 𝒟⁻¹`. -/
theorem hankelDiagScaleInv_sensingAdjoint_sensingOp_comm (s n n₁ n₂ : ℕ)
    (B : Fin n → EuclideanSpace ℂ (Fin s)) (X : Matrix (Fin s) (Fin n) ℂ) :
    hankelDiagScaleInv s n n₁ n₂ (sensingAdjoint B (sensingOp B X)) =
      sensingAdjoint B (sensingOp B (hankelDiagScaleInv s n n₁ n₂ X)) := by
  ext ℓ j
  simp only [hankelDiagScaleInv_apply, sensingAdjoint_apply, sensingOp_apply, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
  ring

/-- Lifted normal-operator identity `ℋ(𝒜^*(𝒜(ℋ†(Z)))) = 𝒢(𝒜^*(𝒜(𝒢^*(Z))))`. -/
theorem hankelLift_sensingAdjoint_sensingOp_hankelPseudoinv (s n n₁ n₂ : ℕ)
    (hn : n₁ + n₂ = n + 1) (B : Fin n → EuclideanSpace ℂ (Fin s))
    (Z : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    hankelLift s n n₁ n₂ hn (sensingAdjoint B (sensingOp B (hankelPseudoinv s n n₁ n₂ hn Z))) =
      hankelNormLift s n n₁ n₂ hn
        (sensingAdjoint B (sensingOp B (hankelNormAdjoint s n n₁ n₂ hn Z))) := by
  change hankelLift s n n₁ n₂ hn
    (sensingAdjoint B (sensingOp B
      (hankelDiagScaleInv s n n₁ n₂ (hankelNormAdjoint s n n₁ n₂ hn Z)))) = _
  rw [← hankelDiagScaleInv_sensingAdjoint_sensingOp_comm, hankelNormLift_def]

/-- Euclidean-to-Frobenius operator norm bound `‖𝒜(X)‖ ≤ √(μ₀ s) · ‖X‖_F`. -/
theorem norm_sensingOp_le_sqrt_mul {s n : ℕ} {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀)
    {B : Fin n → EuclideanSpace ℂ (Fin s)} (hB : ∀ j ℓ, ‖(B j).ofLp ℓ‖ ^ 2 ≤ μ₀)
    (X : Matrix (Fin s) (Fin n) ℂ) :
    ‖sensingOp B X‖ ≤ Real.sqrt (μ₀ * s) * Matrix.matrixFrobNorm X := by
  have hμs : 0 ≤ μ₀ * s := mul_nonneg hμ₀ (Nat.cast_nonneg s)
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Matrix.matrixFrobNorm_nonneg X))).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt hμs, Matrix.matrixFrobNorm_sq]
  have hcol : ∀ j : Fin n,
      ‖(sensingOp B X).ofLp j‖ ^ 2 ≤ (μ₀ * s) * ∑ ℓ : Fin s, ‖X ℓ j‖ ^ 2 := by
    intro j
    let xj : EuclideanSpace ℂ (Fin s) := WithLp.toLp 2 fun ℓ ↦ X ℓ j
    have hinner : (sensingOp B X).ofLp j = ⟪B j, xj⟫_ℂ := by
      simp [sensingOp_apply, PiLp.inner_apply, mul_comm, xj]
    have hcs : ‖(sensingOp B X).ofLp j‖ ^ 2 ≤ ‖B j‖ ^ 2 * ‖xj‖ ^ 2 := by
      rw [hinner, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (B j) xj) 2
    have hBj : ‖B j‖ ^ 2 ≤ μ₀ * s := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ ℓ : Fin s, ‖(B j).ofLp ℓ‖ ^ 2
          ≤ ∑ _ℓ : Fin s, μ₀ := Finset.sum_le_sum fun ℓ _ ↦ hB j ℓ
        _ = (s : ℝ) * μ₀ := by simp
        _ = μ₀ * s := mul_comm _ _
    have hxj : ‖xj‖ ^ 2 = ∑ ℓ : Fin s, ‖X ℓ j‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
    rw [hxj] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hBj (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  calc ∑ j : Fin n, ‖(sensingOp B X).ofLp j‖ ^ 2
      ≤ ∑ j : Fin n, (μ₀ * s) * ∑ ℓ : Fin s, ‖X ℓ j‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
    _ = (μ₀ * s) * ∑ j : Fin n, ∑ ℓ : Fin s, ‖X ℓ j‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = (μ₀ * s) * ∑ ℓ : Fin s, ∑ j : Fin n, ‖X ℓ j‖ ^ 2 := by rw [Finset.sum_comm]

/-- Frobenius operator norm bound `‖𝒜^*(y)‖_F ≤ √(μ₀ s) · ‖y‖`. -/
theorem matrixFrobNorm_sensingAdjoint_le_sqrt_mul {s n : ℕ} {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀)
    {B : Fin n → EuclideanSpace ℂ (Fin s)} (hB : ∀ j ℓ, ‖(B j).ofLp ℓ‖ ^ 2 ≤ μ₀)
    (y : EuclideanSpace ℂ (Fin n)) :
    Matrix.matrixFrobNorm (sensingAdjoint B y) ≤ Real.sqrt (μ₀ * s) * ‖y‖ := by
  have hμs : 0 ≤ μ₀ * s := mul_nonneg hμ₀ (Nat.cast_nonneg s)
  refine (sq_le_sq₀ (Matrix.matrixFrobNorm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg y))).mp ?_
  rw [Matrix.matrixFrobNorm_sq, mul_pow, Real.sq_sqrt hμs, PiLp.norm_sq_eq_of_L2]
  have hBj : ∀ j : Fin n, ∑ ℓ : Fin s, ‖(B j).ofLp ℓ‖ ^ 2 ≤ μ₀ * s := by
    intro j
    calc ∑ ℓ : Fin s, ‖(B j).ofLp ℓ‖ ^ 2
        ≤ ∑ _ℓ : Fin s, μ₀ := Finset.sum_le_sum fun ℓ _ ↦ hB j ℓ
      _ = (s : ℝ) * μ₀ := by simp
      _ = μ₀ * s := mul_comm _ _
  calc ∑ ℓ : Fin s, ∑ j : Fin n, ‖sensingAdjoint B y ℓ j‖ ^ 2
      = ∑ j : Fin n, ∑ ℓ : Fin s, ‖y.ofLp j‖ ^ 2 * ‖(B j).ofLp ℓ‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [sensingAdjoint_apply, norm_mul, mul_pow]
    _ = ∑ j : Fin n, ‖y.ofLp j‖ ^ 2 * ∑ ℓ : Fin s, ‖(B j).ofLp ℓ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ j : Fin n, ‖y.ofLp j‖ ^ 2 * (μ₀ * s) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hBj j) (sq_nonneg _)
    _ = (μ₀ * s) * ∑ j : Fin n, ‖y.ofLp j‖ ^ 2 := by
        rw [← Finset.sum_mul, mul_comm]

end SensingOperator

/-! ### 4. Compact Singular Value Decomposition API -/

section CompactSVD

/-- Compact singular value decomposition `Z = U diag(σ) Vᴴ` of rank `r` with orthonormal columns
`Uᴴ * U = 1`, `Vᴴ * V = 1`, and strictly positive nonincreasing singular values `σ : Fin r → ℝ`. -/
@[expose, nolint defsWithUnderscore]
def IsCompactSVD {m n : Type*} [Fintype m] [Fintype n]
    (Z : Matrix m n ℂ) (r : ℕ) (U : Matrix m (Fin r) ℂ) (V : Matrix n (Fin r) ℂ)
    (σ : Fin r → ℝ) : Prop :=
  Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ (∀ k, 0 < σ k) ∧ Antitone σ ∧
    Z = U * Matrix.diagonal (fun k ↦ (σ k : ℂ)) * Vᴴ

/-- Definitional equivalence for `IsCompactSVD`. -/
theorem isCompactSVD_def {m n : Type*} [Fintype m] [Fintype n]
    (Z : Matrix m n ℂ) (r : ℕ) (U : Matrix m (Fin r) ℂ) (V : Matrix n (Fin r) ℂ)
    (σ : Fin r → ℝ) :
    IsCompactSVD Z r U V σ ↔
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ (∀ k, 0 < σ k) ∧ Antitone σ ∧
        Z = U * Matrix.diagonal (fun k ↦ (σ k : ℂ)) * Vᴴ := Iff.rfl

/-- Conjugate transpose swaps the left and right singular vector matrices in `IsCompactSVD`. -/
theorem IsCompactSVD.conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    {Z : Matrix m n ℂ} {r : ℕ}
    {U : Matrix m (Fin r) ℂ} {V : Matrix n (Fin r) ℂ} {σ : Fin r → ℝ}
    (hSVD : IsCompactSVD Z r U V σ) :
    IsCompactSVD Zᴴ r V U σ := by
  rcases hSVD with ⟨hU, hV, hpos, hanti, hZ⟩
  refine ⟨hV, hU, hpos, hanti, ?_⟩
  rw [hZ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j
  simp [Matrix.diagonal_apply]

/-- A matrix admitting a rank-`r` compact SVD has rank equal to `r`. -/
theorem rank_eq_of_isCompactSVD {m n : Type*} [Fintype m] [Fintype n]
    {Z : Matrix m n ℂ} {r : ℕ}
    {U : Matrix m (Fin r) ℂ} {V : Matrix n (Fin r) ℂ} {σ : Fin r → ℝ}
    (hSVD : IsCompactSVD Z r U V σ) :
    Z.rank = r := by
  classical
  rcases hSVD with ⟨hU, hV, hpos, -, hZ⟩
  have hle : Z.rank ≤ r := by
    rw [hZ]
    calc (U * Matrix.diagonal (fun k ↦ (σ k : ℂ)) * Vᴴ).rank
        ≤ Vᴴ.rank := Matrix.rank_mul_le_right _ _
      _ = V.rank := Matrix.rank_conjTranspose V
      _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width V
      _ = r := Fintype.card_fin r
  have hge : r ≤ Z.rank := by
    let D := Matrix.diagonal (fun k ↦ (σ k : ℂ))
    have hDunit : IsUnit D := by
      refine Matrix.isUnit_iff_isUnit_det D |>.mpr ?_
      rw [Matrix.det_diagonal]
      exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦
        Complex.ofReal_ne_zero.mpr (hpos k).ne')
    have hUZV : Uᴴ * Z * V = D := by
      rw [hZ]
      calc Uᴴ * (U * D * Vᴴ) * V
          = (Uᴴ * U) * D * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
        _ = D := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
    calc r = Fintype.card (Fin r) := (Fintype.card_fin r).symm
      _ = D.rank := (Matrix.rank_of_isUnit D hDunit).symm
      _ = (Uᴴ * Z * V).rank := by rw [hUZV]
      _ ≤ (Uᴴ * Z).rank := Matrix.rank_mul_le_left _ _
      _ ≤ Z.rank := Matrix.rank_mul_le_right _ _
  exact le_antisymm hle hge

private lemma norm_toEuclideanLin_eq_of_conjTranspose_mul_self {m r : Type*}
    [Fintype m] [Fintype r] [DecidableEq r]
    {U : Matrix m r ℂ} (hU : Uᴴ * U = 1) (x : EuclideanSpace ℂ r) :
    ‖U.toEuclideanLin x‖ = ‖x‖ := by
  classical
  have hinner : ⟪U.toEuclideanLin x, U.toEuclideanLin x⟫_ℂ = ⟪x, x⟫_ℂ := by
    have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin U (1 : Matrix m m ℂ) x
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      hU] using h1
  simp only [inner_self_eq_norm_sq_to_K] at hinner
  norm_cast at hinner
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hinner

private lemma l2_opNorm_le_one_of_conjTranspose_mul_self {m r : Type*}
    [Fintype m] [Fintype r] [DecidableEq r]
    {U : Matrix m r ℂ} (hU : Uᴴ * U = 1) :
    ‖U‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  exact (norm_toEuclideanLin_eq_of_conjTranspose_mul_self hU x).le

private lemma l2_opNorm_isometry_mul_diagonal_mul_conjTranspose {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    {U : Matrix m r ℂ} {V : Matrix n r ℂ} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    {d : r → ℝ} (hd : ∀ k, 0 ≤ d k) (k₀ : r) (hk₀ : ∀ k, d k ≤ d k₀) :
    ‖U * Matrix.diagonal (fun k ↦ (d k : ℂ)) * Vᴴ‖ = d k₀ := by
  let D : Matrix r r ℂ := Matrix.diagonal (fun k ↦ (d k : ℂ))
  have hDnorm : ‖D‖ = d k₀ := by
    rw [Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (hd k₀)).mpr fun k ↦ ?_
      rw [Complex.norm_of_nonneg (hd k)]
      exact hk₀ k
    · simpa only [Complex.norm_of_nonneg (hd k₀)] using
        norm_le_pi_norm (fun k ↦ (d k : ℂ)) k₀
  have hle : ‖U * D * Vᴴ‖ ≤ d k₀ := by
    calc ‖U * D * Vᴴ‖
        ≤ ‖U * D‖ * ‖Vᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖U‖ * ‖D‖) * ‖Vᴴ‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * d k₀) * 1 := by
          rw [Matrix.l2_opNorm_conjTranspose, hDnorm]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right (l2_opNorm_le_one_of_conjTranspose_mul_self hU) (hd k₀))
            (l2_opNorm_le_one_of_conjTranspose_mul_self hV) (norm_nonneg _)
            (mul_nonneg zero_le_one (hd k₀))
      _ = d k₀ := by ring
  have hge : d k₀ ≤ ‖U * D * Vᴴ‖ := by
    let e : EuclideanSpace ℂ r := EuclideanSpace.single k₀ 1
    have he : ‖e‖ = 1 := by simp [e]
    let y : EuclideanSpace ℂ n := V.toEuclideanLin e
    have hy : ‖y‖ = 1 :=
      (norm_toEuclideanLin_eq_of_conjTranspose_mul_self hV e).trans he
    have hact : (U * D * Vᴴ).toEuclideanLin y = U.toEuclideanLin ((d k₀ : ℂ) • e) := by
      have hmul : (U * D * Vᴴ).toEuclideanLin y =
          ((U * D) * (Vᴴ * V)).toEuclideanLin e := by
        simp only [y, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
          Matrix.mul_assoc]
      rw [hmul, hV, Matrix.mul_one]
      have hDe : D.toEuclideanLin e = (d k₀ : ℂ) • e := by
        ext k
        simp only [D, e, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
          PiLp.single_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        rcases eq_or_ne k k₀ with rfl | hne
        · simp
        · simp [hne]
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      change U.toEuclideanLin (D.toEuclideanLin e) = _
      rw [hDe]
    calc d k₀
        = ‖(d k₀ : ℂ) • e‖ := by
          rw [norm_smul, Complex.norm_of_nonneg (hd k₀), he, mul_one]
      _ = ‖U.toEuclideanLin ((d k₀ : ℂ) • e)‖ :=
          (norm_toEuclideanLin_eq_of_conjTranspose_mul_self hU _).symm
      _ = ‖(U * D * Vᴴ).toEuclideanLin y‖ := by rw [hact]
      _ ≤ ‖U * D * Vᴴ‖ * ‖y‖ := by
          rw [Matrix.l2_opNorm_def]
          exact ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
            (U * D * Vᴴ)).le_opNorm y
      _ = ‖U * D * Vᴴ‖ := by rw [hy, mul_one]
  exact le_antisymm hle hge

/-- The Euclidean spectral norm of `Z` equals its largest singular value `σ 0` when `0 < r`. -/
theorem l2_opNorm_eq_sigma_zero_of_isCompactSVD {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Z : Matrix m n ℂ} {r : ℕ}
    {U : Matrix m (Fin r) ℂ} {V : Matrix n (Fin r) ℂ} {σ : Fin r → ℝ}
    (hSVD : IsCompactSVD Z r U V σ) (hr : 0 < r) :
    ‖Z‖ = σ ⟨0, hr⟩ := by
  rcases hSVD with ⟨hU, hV, hpos, hanti, hZ⟩
  rw [hZ]
  exact l2_opNorm_isometry_mul_diagonal_mul_conjTranspose hU hV (fun k ↦ (hpos k).le) ⟨0, hr⟩
    fun k ↦ hanti (Nat.zero_le k.1)

private lemma singularValues_eq_of_isCompactSVD {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Z : Matrix m n ℂ} {r : ℕ}
    {U : Matrix m (Fin r) ℂ} {V : Matrix n (Fin r) ℂ} {σ : Fin r → ℝ}
    (hSVD : IsCompactSVD Z r U V σ) (k : Fin r) :
    Z.toEuclideanLin.singularValues k = σ k := by
  rcases hSVD with ⟨hU, hV, hpos, hanti, hZ⟩
  let uIso : EuclideanSpace ℂ (Fin r) →ₗᵢ[ℂ] EuclideanSpace ℂ m :=
    { U.toEuclideanLin with norm_map' := norm_toEuclideanLin_eq_of_conjTranspose_mul_self hU }
  let vIso : EuclideanSpace ℂ (Fin r) →ₗᵢ[ℂ] EuclideanSpace ℂ n :=
    { V.toEuclideanLin with norm_map' := norm_toEuclideanLin_eq_of_conjTranspose_mul_self hV }
  have hZlin : Z.toEuclideanLin =
      uIso.toLinearMap ∘ₗ ((Matrix.diagonal (fun j ↦ (σ j : ℂ))).toEuclideanLin ∘ₗ
        LinearMap.adjoint vIso.toLinearMap) := by
    rw [hZ, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    simp [uIso, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.mul_assoc]
  rw [hZlin, LinearMap.singularValues_linearIsometry_comp,
    LinearMap.singularValues_comp_adjoint_linearIsometry]
  have hnorm (j : Fin r) : ‖(σ j : ℂ)‖ = σ j := Complex.norm_of_nonneg (hpos j).le
  simpa only [Matrix.toEuclideanLin_eq_toLin_orthonormal, Equiv.refl_apply, hnorm] using
    Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin r) ℂ)
      (fun j ↦ (σ j : ℂ)) (Equiv.refl _)
      (by simpa only [Equiv.refl_apply, hnorm] using hanti) k

/-- The smallest positive singular value of `Z` equals `σ (r - 1)` when `0 < r`. -/
theorem minPosSingularValue_eq_sigma_last_of_isCompactSVD {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Z : Matrix m n ℂ} {r : ℕ}
    {U : Matrix m (Fin r) ℂ} {V : Matrix n (Fin r) ℂ} {σ : Fin r → ℝ}
    (hSVD : IsCompactSVD Z r U V σ) (hr : 0 < r) :
    Z.minPosSingularValue = σ ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := by
  rw [Matrix.minPosSingularValue_def, rank_eq_of_isCompactSVD hSVD]
  exact singularValues_eq_of_isCompactSVD hSVD ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩

/-- The `r`-th (`1`-indexed) singular value `Matrix.rthSingularValue r Z` equals `σ (r - 1)` when
`0 < r`. -/
theorem rthSingularValue_eq_sigma_last_of_isCompactSVD {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Z : Matrix m n ℂ} {r : ℕ}
    {U : Matrix m (Fin r) ℂ} {V : Matrix n (Fin r) ℂ} {σ : Fin r → ℝ}
    (hSVD : IsCompactSVD Z r U V σ) (hr : 0 < r) :
    Matrix.rthSingularValue r Z = σ ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := by
  rw [Matrix.rthSingularValue_of_one_le hr,
    ← minPosSingularValue_eq_sigma_last_of_isCompactSVD hSVD hr, Matrix.minPosSingularValue_def,
    rank_eq_of_isCompactSVD hSVD]

/-- The column-space orthogonal projector `Matrix.colProj Z` equals `U * Uᴴ`. -/
theorem colProj_eq_mul_conjTranspose_of_isCompactSVD {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {Z : Matrix m n ℂ} {r : ℕ}
    {U : Matrix m (Fin r) ℂ} {V : Matrix n (Fin r) ℂ} {σ : Fin r → ℝ}
    (hSVD : IsCompactSVD Z r U V σ) :
    Matrix.colProj Z = U * Uᴴ := by
  rcases hSVD with ⟨hU, hV, hpos, -, hZ⟩
  have hrange : LinearMap.range Z.toEuclideanLin = LinearMap.range U.toEuclideanLin := by
    ext y
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(Matrix.diagonal (fun k ↦ (σ k : ℂ)) * Vᴴ).toEuclideanLin x, ?_⟩
      rw [hZ]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.mul_assoc]
    · rintro ⟨c, rfl⟩
      refine ⟨(V * Matrix.diagonal (fun k ↦ ((σ k : ℝ)⁻¹ : ℂ))).toEuclideanLin c, ?_⟩
      have hprod :
          Z * (V * Matrix.diagonal (fun k ↦ ((σ k : ℝ)⁻¹ : ℂ))) = U := by
        calc Z * (V * Matrix.diagonal (fun k ↦ ((σ k : ℝ)⁻¹ : ℂ)))
            = U * (Matrix.diagonal (fun k ↦ (σ k : ℂ)) * (Vᴴ * V) *
                Matrix.diagonal (fun k ↦ ((σ k : ℝ)⁻¹ : ℂ))) := by
              rw [hZ]; simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun k ↦ (σ k : ℂ)) *
                Matrix.diagonal (fun k ↦ ((σ k : ℝ)⁻¹ : ℂ))) := by
              rw [hV, Matrix.mul_one]
          _ = U * (1 : Matrix (Fin r) (Fin r) ℂ) := by
              congr 1
              ext i j
              simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
              split_ifs with hij
              · norm_cast; exact mul_inv_cancel₀ (hpos i).ne'
              · rfl
          _ = U := Matrix.mul_one U
      calc Z.toEuclideanLin ((V * Matrix.diagonal (fun k ↦ ((σ k : ℝ)⁻¹ : ℂ))).toEuclideanLin c)
          = (Z * (V * Matrix.diagonal (fun k ↦ ((σ k : ℝ)⁻¹ : ℂ)))).toEuclideanLin c := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
        _ = U.toEuclideanLin c := by rw [hprod]
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun w ↦ ?_
  simp only [Matrix.toEuclideanLin_colProj, ContinuousLinearMap.coe_coe]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [hrange]
    refine ⟨Uᴴ.toEuclideanLin w, ?_⟩
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  · intro u hu
    rw [hrange] at hu
    rcases hu with ⟨c, rfl⟩
    rw [inner_sub_left]
    have hinner :
        ⟪(U * Uᴴ).toEuclideanLin w, U.toEuclideanLin c⟫_ℂ = ⟪w, U.toEuclideanLin c⟫_ℂ := by
      calc ⟪(U * Uᴴ).toEuclideanLin w, U.toEuclideanLin c⟫_ℂ
          = ⟪U.toEuclideanLin (Uᴴ.toEuclideanLin w), U.toEuclideanLin c⟫_ℂ := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
        _ = ⟪Uᴴ.toEuclideanLin w, (LinearMap.adjoint U.toEuclideanLin) (U.toEuclideanLin c)⟫_ℂ :=
            (LinearMap.adjoint_inner_right _ _ _).symm
        _ = ⟪Uᴴ.toEuclideanLin w, Uᴴ.toEuclideanLin (U.toEuclideanLin c)⟫_ℂ := by
            rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        _ = ⟪Uᴴ.toEuclideanLin w, (Uᴴ * U).toEuclideanLin c⟫_ℂ := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
        _ = ⟪Uᴴ.toEuclideanLin w, c⟫_ℂ := by
            simp [hU, Matrix.toEuclideanLin, Matrix.toLpLin_one]
        _ = ⟪w, (LinearMap.adjoint Uᴴ.toEuclideanLin) c⟫_ℂ :=
            (LinearMap.adjoint_inner_right _ _ _).symm
        _ = ⟪w, U.toEuclideanLin c⟫_ℂ := by
            rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
              Matrix.conjTranspose_conjTranspose]
    rw [hinner, sub_self]

/-- The row-space orthogonal projector `Matrix.rowProj Z` equals `V * Vᴴ`. -/
theorem rowProj_eq_mul_conjTranspose_of_isCompactSVD {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {Z : Matrix m n ℂ} {r : ℕ}
    {U : Matrix m (Fin r) ℂ} {V : Matrix n (Fin r) ℂ} {σ : Fin r → ℝ}
    (hSVD : IsCompactSVD Z r U V σ) :
    Matrix.rowProj Z = V * Vᴴ :=
  colProj_eq_mul_conjTranspose_of_isCompactSVD hSVD.conjTranspose

/-- Explicit SVD formula
`Matrix.lowRankTangentProj Z W = U * Uᴴ * W + W * V * Vᴴ - U * Uᴴ * W * V * Vᴴ`
for the orthogonal projection onto the fixed-rank tangent space at `Z`. -/
theorem lowRankTangentProj_eq_of_isCompactSVD {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {Z : Matrix m n ℂ} {r : ℕ}
    {U : Matrix m (Fin r) ℂ} {V : Matrix n (Fin r) ℂ} {σ : Fin r → ℝ}
    (hSVD : IsCompactSVD Z r U V σ) (W : Matrix m n ℂ) :
    Matrix.lowRankTangentProj Z W = U * Uᴴ * W + W * V * Vᴴ - U * Uᴴ * W * V * Vᴴ := by
  rw [Matrix.lowRankTangentProj_def, colProj_eq_mul_conjTranspose_of_isCompactSVD hSVD,
    rowProj_eq_mul_conjTranspose_of_isCompactSVD hSVD]
  simp only [Matrix.mul_assoc]

/-- Explicit SVD parameterization of the fixed-rank tangent space `Matrix.lowRankTangentSubspace Z`:
`W ∈ Matrix.lowRankTangentSubspace Z ↔ ∃ M N, W = U * Nᴴ + M * Vᴴ`. -/
theorem mem_lowRankTangentSubspace_iff_of_isCompactSVD {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {Z W : Matrix m n ℂ} {r : ℕ}
    {U : Matrix m (Fin r) ℂ} {V : Matrix n (Fin r) ℂ} {σ : Fin r → ℝ}
    (hSVD : IsCompactSVD Z r U V σ) :
    W ∈ Matrix.lowRankTangentSubspace Z ↔
      ∃ (M : Matrix m (Fin r) ℂ) (N : Matrix n (Fin r) ℂ), W = U * Nᴴ + M * Vᴴ := by
  refine ⟨fun hW ↦ ?_, ?_⟩
  · have hproj := (Matrix.mem_lowRankTangentSubspace_iff.mp hW).symm
    rw [lowRankTangentProj_eq_of_isCompactSVD hSVD W] at hproj
    refine ⟨W * V - U * Uᴴ * W * V, Wᴴ * U, ?_⟩
    conv_lhs => rw [hproj]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.sub_mul]
    simp only [Matrix.mul_assoc, add_sub_assoc]
  · rintro ⟨M, N, rfl⟩
    rw [Matrix.mem_lowRankTangentSubspace_iff_compl_eq_zero,
      colProj_eq_mul_conjTranspose_of_isCompactSVD hSVD,
      rowProj_eq_mul_conjTranspose_of_isCompactSVD hSVD]
    have hU0 : (1 - U * Uᴴ) * U = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hSVD.1, Matrix.mul_one, sub_self]
    have hV0 : Vᴴ * (1 - V * Vᴴ) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hSVD.2.1, Matrix.one_mul, sub_self]
    calc (1 - U * Uᴴ) * (U * Nᴴ + M * Vᴴ) * (1 - V * Vᴴ)
        = ((1 - U * Uᴴ) * U) * Nᴴ * (1 - V * Vᴴ) +
            (1 - U * Uᴴ) * M * (Vᴴ * (1 - V * Vᴴ)) := by
          rw [Matrix.mul_add, Matrix.add_mul]
          simp only [Matrix.mul_assoc]
      _ = 0 := by simp [hU0, hV0]

end CompactSVD

end Papers.arxiv_2109_11414

end

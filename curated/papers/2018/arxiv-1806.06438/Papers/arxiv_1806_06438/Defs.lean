module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dave Van Veen, Ajil Jalal, Mahdi
   Soltanolkotabi, Eric Price, Sriram Vishwanath, Alexandros G. Dimakis, "Compressed Sensing
   with Deep Image Prior and Learned Regularization", arXiv:1806.06438 (v4),
   https://arxiv.org/abs/1806.06438. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SubmatrixSingularValues
public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.Probability.RandomMatrix.SubspaceSensing
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Core Definitions for Overparameterized Deep Image Prior Analysis

Core definitions, canonical-carrier bridges, Jacobian identities, compressed-sensing reductions,
and gradient-descent iteration maps for the formalization of Van Veen, Jalal, Soltanolkotabi,
Price, Vishwanath, and Dimakis, *Compressed Sensing with Deep Image Prior and Learned
Regularization* (`arXiv:1806.06438v4`, 2018, updated 2020).

## Main declarations

* `Papers.arxiv_1806_06438.vecMat`, `unvecMat`, `vecMatEquiv`, `opVecNorm`: row-major matrix
  vectorization, Frobenius isometry with `EuclideanSpace`, and dominated spectral seminorm.
* `Papers.arxiv_1806_06438.minRowSingVal`: minimum row singular value `Jᵀ.minSingularValue`
  of a wide matrix `J`, with coercivity, spectral-perturbation, and Rayleigh lower-bound API.
* `Papers.arxiv_1806_06438.reluDeriv`, `reluDerivVec`, `rowKhatriRao`, `dipOutput`,
  `dipResidual`, `dipLoss`, `dipJacobian`: single-hidden-layer ReLU generator (Eq. (7)) and
  Jacobian (`proofs.tex:39`).
* `Papers.arxiv_1806_06438.csDipOutput`, `csDipResidual`, `csDipLoss`, `csDipJacobian`,
  `csDipGdStep`, `csDipGdIterate`: compressed-sensing forward operator `A G(z; W, V)` for
  Theorem 4.1 (`theory.tex:16-32`) and algebraic reductions to `A * V`.
* `Papers.arxiv_1806_06438.dipJacobian_mul_transpose`,
  `Papers.arxiv_1806_06438.dipJacobian_sub_mul_transpose`,
  `Papers.arxiv_1806_06438.dipJacobian_opNorm_le`,
  `Papers.arxiv_1806_06438.dipOutput_sub_eq_integral_dipJacobian`: Gram identities (Eq. (8)) and
  segment fundamental theorem of calculus for the ReLU network.
* `Papers.arxiv_1806_06438.gdStep`, `gdIterate`, `dipGdStep`, `dipGdIterate`: Euclidean
  gradient descent iterates and matrix/vector equivalence.
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_1806_06438

/-! ### 1. Matrix Vectorization, Euclidean Norms, and Row Singular Values -/

section Vectorization

/-- Row-major vectorization `vecMat W ∈ ℝ^{d k}` of `W : Matrix (Fin d) (Fin k) ℝ`. -/
def vecMat {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) : Fin (d * k) → ℝ :=
  fun r ↦ W (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2

/-- Definitional expansion of `vecMat`. -/
theorem vecMat_def {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) :
    vecMat W = fun r ↦ W (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 := by rfl

/-- Coordinate evaluation of `vecMat` at `finProdFinEquiv (i, j)`. -/
@[simp]
theorem vecMat_apply {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) (i : Fin d) (j : Fin k) :
    vecMat W (finProdFinEquiv (i, j)) = W i j := by
  simp [vecMat]

/-- Inverse matricization `unvecMat θ : Matrix (Fin d) (Fin k) ℝ` of `θ : Fin (d * k) → ℝ`. -/
def unvecMat {d k : ℕ} (θ : Fin (d * k) → ℝ) : Matrix (Fin d) (Fin k) ℝ :=
  Matrix.of fun i j ↦ θ (finProdFinEquiv (i, j))

/-- Definitional expansion of `unvecMat`. -/
theorem unvecMat_def {d k : ℕ} (θ : Fin (d * k) → ℝ) :
    unvecMat θ = Matrix.of fun i j ↦ θ (finProdFinEquiv (i, j)) := by rfl

/-- Entrywise evaluation of `unvecMat`. -/
@[simp]
theorem unvecMat_apply {d k : ℕ} (θ : Fin (d * k) → ℝ) (i : Fin d) (j : Fin k) :
    unvecMat θ i j = θ (finProdFinEquiv (i, j)) := by rfl

@[simp]
theorem unvecMat_vecMat {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) :
    unvecMat (vecMat W) = W := by
  ext i j; simp

@[simp]
theorem vecMat_unvecMat {d k : ℕ} (θ : Fin (d * k) → ℝ) :
    vecMat (unvecMat θ) = θ := by
  ext r
  rw [vecMat_def]
  dsimp only
  rw [unvecMat_apply, Prod.mk.eta, finProdFinEquiv.apply_symm_apply]

/-- `vecMat` as a linear equivalence `Matrix (Fin d) (Fin k) ℝ ≃ₗ[ℝ] (Fin (d * k) → ℝ)`. -/
def vecMatEquiv (d k : ℕ) : Matrix (Fin d) (Fin k) ℝ ≃ₗ[ℝ] (Fin (d * k) → ℝ) where
  toFun := vecMat
  invFun := unvecMat
  left_inv := unvecMat_vecMat
  right_inv := vecMat_unvecMat
  map_add' W₁ W₂ := by ext r; simp [vecMat]
  map_smul' c W := by ext r; simp [vecMat]

@[simp]
theorem vecMatEquiv_apply {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) :
    vecMatEquiv d k W = vecMat W := by rfl

@[simp]
theorem vecMatEquiv_symm_apply {d k : ℕ} (θ : Fin (d * k) → ℝ) :
    (vecMatEquiv d k).symm θ = unvecMat θ := by rfl

@[simp]
theorem vecMat_add {d k : ℕ} (W₁ W₂ : Matrix (Fin d) (Fin k) ℝ) :
    vecMat (W₁ + W₂) = vecMat W₁ + vecMat W₂ :=
  (vecMatEquiv d k).map_add W₁ W₂

@[simp]
theorem vecMat_sub {d k : ℕ} (W₁ W₂ : Matrix (Fin d) (Fin k) ℝ) :
    vecMat (W₁ - W₂) = vecMat W₁ - vecMat W₂ :=
  (vecMatEquiv d k).map_sub W₁ W₂

@[simp]
theorem vecMat_smul {d k : ℕ} (c : ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    vecMat (c • W) = c • vecMat W :=
  (vecMatEquiv d k).map_smul c W

@[simp]
theorem vecMat_zero {d k : ℕ} : vecMat (0 : Matrix (Fin d) (Fin k) ℝ) = 0 :=
  (vecMatEquiv d k).map_zero

@[simp]
theorem unvecMat_add {d k : ℕ} (θ₁ θ₂ : Fin (d * k) → ℝ) :
    unvecMat (θ₁ + θ₂) = unvecMat θ₁ + unvecMat θ₂ :=
  (vecMatEquiv d k).symm.map_add θ₁ θ₂

@[simp]
theorem unvecMat_sub {d k : ℕ} (θ₁ θ₂ : Fin (d * k) → ℝ) :
    unvecMat (θ₁ - θ₂) = unvecMat θ₁ - unvecMat θ₂ :=
  (vecMatEquiv d k).symm.map_sub θ₁ θ₂

@[simp]
theorem unvecMat_smul {d k : ℕ} (c : ℝ) (θ : Fin (d * k) → ℝ) :
    unvecMat (c • θ) = c • unvecMat θ :=
  (vecMatEquiv d k).symm.map_smul c θ

@[simp]
theorem unvecMat_zero {d k : ℕ} : unvecMat (0 : Fin (d * k) → ℝ) = 0 :=
  (vecMatEquiv d k).symm.map_zero

/-- Squared Euclidean norm of `vecMat W` equals the sum of squared entries of `W`. -/
theorem norm_toLp_vecMat_sq {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) :
    ‖WithLp.toLp 2 (vecMat W)‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin k, W i j ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  calc ∑ r : Fin (d * k), vecMat W r ^ 2
      = ∑ p : Fin d × Fin k, vecMat W (finProdFinEquiv p) ^ 2 :=
        Fintype.sum_equiv finProdFinEquiv.symm
          (fun r ↦ vecMat W r ^ 2) (fun p ↦ vecMat W (finProdFinEquiv p) ^ 2)
          (fun r ↦ by rw [finProdFinEquiv.apply_symm_apply])
    _ = ∑ i : Fin d, ∑ j : Fin k, W i j ^ 2 := by
        rw [Fintype.sum_prod_type]
        simp_rw [vecMat_apply]

/-- Operator spectral norm of `unvecMat θ` as a `Seminorm` on `Fin (d * k) → ℝ`. -/
def opVecNorm (d k : ℕ) : Seminorm ℝ (Fin (d * k) → ℝ) where
  toFun θ := Matrix.spectralNorm (unvecMat θ)
  map_zero' := by simp
  add_le' θ₁ θ₂ := by rw [unvecMat_add]; exact Matrix.spectralNorm_add_le _ _
  neg' θ := by
    rw [show -θ = (-1 : ℝ) • θ by simp, unvecMat_smul, Matrix.spectralNorm_smul]
    simp
  smul' c θ := by rw [unvecMat_smul, Matrix.spectralNorm_smul]; simp

@[simp]
theorem opVecNorm_apply {d k : ℕ} (θ : Fin (d * k) → ℝ) :
    opVecNorm d k θ = Matrix.spectralNorm (unvecMat θ) := by rfl

/-- The spectral norm of `unvecMat θ` is dominated by the Euclidean Frobenius norm of `θ`. -/
theorem opVecNorm_le_euclidean {d k : ℕ} (θ : Fin (d * k) → ℝ) :
    opVecNorm d k θ ≤ ‖WithLp.toLp 2 θ‖ := by
  rw [opVecNorm_apply]
  refine (Matrix.spectralNorm_le_iff (norm_nonneg _)).mpr fun x ↦ ?_
  have hnorm : ‖WithLp.toLp 2 θ‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin k, unvecMat θ i j ^ 2 := by
    conv_lhs => rw [← vecMat_unvecMat θ]
    exact norm_toLp_vecMat_sq (unvecMat θ)
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg x)), mul_pow,
    hnorm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ unvecMat θ i j) (fun j ↦ x.ofLp j)

end Vectorization

/-! ### 2. Minimum Row Singular Value of Wide Matrices -/

section MinRowSingVal

/-- Minimum row singular value `σ_n(J) = σ_{n - 1}(J) = (Jᵀ).minSingularValue` of an `n × p`
matrix `J`, coinciding with `√(λ_min(J Jᵀ))` when `n ≥ 1`. -/
def minRowSingVal {n p : ℕ} (J : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  Jᵀ.minSingularValue

theorem minRowSingVal_def {n p : ℕ} (J : Matrix (Fin n) (Fin p) ℝ) :
    minRowSingVal J = Jᵀ.minSingularValue := by rfl

theorem minRowSingVal_nonneg {n p : ℕ} (J : Matrix (Fin n) (Fin p) ℝ) :
    0 ≤ minRowSingVal J :=
  Matrix.minSingularValue_nonneg Jᵀ

theorem minRowSingVal_eq_singularValue {n p : ℕ} (J : Matrix (Fin n) (Fin p) ℝ) :
    minRowSingVal J = J.singularValue (n - 1) := by
  rw [minRowSingVal_def, Matrix.minSingularValue_def, ← Matrix.singularValue_def,
    Matrix.singularValue_transpose]
  simp [Fintype.card_fin]

theorem minRowSingVal_mul_norm_le {n p : ℕ} (J : Matrix (Fin n) (Fin p) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) :
    minRowSingVal J * ‖r‖ ≤ ‖Jᵀ.toEuclideanLin r‖ :=
  Matrix.minSingularValue_mul_norm_le Jᵀ r

theorem abs_minRowSingVal_sub_le {n p : ℕ} (J J₀ : Matrix (Fin n) (Fin p) ℝ) :
    |minRowSingVal J - minRowSingVal J₀| ≤ Matrix.spectralNorm (J - J₀) := by
  rw [minRowSingVal_eq_singularValue, minRowSingVal_eq_singularValue]
  exact Matrix.abs_singularValue_sub_le J J₀ (n - 1)

theorem le_minRowSingVal_of_sq_le {n p : ℕ} (hn : 0 < n) (J : Matrix (Fin n) (Fin p) ℝ)
    {c : ℝ} (hc : 0 ≤ c)
    (hquad : ∀ u : EuclideanSpace ℝ (Fin n),
      c ^ 2 * ‖u‖ ^ 2 ≤ ⟪u, (J * Jᵀ).toEuclideanLin u⟫) :
    c ≤ minRowSingVal J := by
  have hfin : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace] using hn
  let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨n - 1, by simpa [finrank_euclideanSpace] using Nat.sub_lt hn Nat.one_pos⟩
  let A := Jᵀ.toEuclideanLin
  let u := A.rightSingularBasis i₀
  have hu_norm : ‖u‖ = 1 := A.rightSingularBasis.orthonormal.1 i₀
  have hAu : ‖A u‖ = minRowSingVal J := by
    have h1 := A.norm_apply_rightSingularBasis i₀
    rw [minRowSingVal_def, Matrix.minSingularValue_def, Fintype.card_fin]
    exact h1
  have hinner : ⟪u, (J * Jᵀ).toEuclideanLin u⟫ = ‖A u‖ ^ 2 := by
    calc ⟪u, (J * Jᵀ).toEuclideanLin u⟫
        = ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin p, (J i r * u.ofLp i) * (J j r * u.ofLp j) := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
            Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ r : Fin p, ∑ i : Fin n, ∑ j : Fin n, (J i r * u.ofLp i) * (J j r * u.ofLp j) := by
          calc ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin p, (J i r * u.ofLp i) * (J j r * u.ofLp j)
              = ∑ i : Fin n, ∑ r : Fin p, ∑ j : Fin n, (J i r * u.ofLp i) * (J j r * u.ofLp j) :=
                Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
            _ = _ := Finset.sum_comm
      _ = ∑ r : Fin p, (∑ i : Fin n, Jᵀ r i * u.ofLp i) ^ 2 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [sq, Finset.sum_mul, Finset.mul_sum, Matrix.transpose_apply]
          exact Finset.sum_comm
      _ = ‖A u‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
  have hsq : c ^ 2 ≤ minRowSingVal J ^ 2 := by
    have h := hquad u
    rw [hu_norm, one_pow, mul_one, hinner, hAu] at h
    exact h
  exact (pow_le_pow_iff_left₀ hc (minRowSingVal_nonneg J) two_ne_zero).mp hsq

end MinRowSingVal

/-! ### 3. ReLU Subderivative, Rowwise Khatri–Rao, Network, and Jacobian -/

section NetworkAndJacobian

/-- Scalar ReLU indicator subderivative `φ'(t) = 1_{t ≥ 0}` (`proofs.tex:6`). -/
def reluDeriv (t : ℝ) : ℝ := if 0 ≤ t then 1 else 0

theorem reluDeriv_def (t : ℝ) : reluDeriv t = if 0 ≤ t then 1 else 0 := by rfl

@[simp]
theorem reluDeriv_of_nonneg {t : ℝ} (ht : 0 ≤ t) : reluDeriv t = 1 := by
  simp [reluDeriv, ht]

@[simp]
theorem reluDeriv_of_neg {t : ℝ} (ht : t < 0) : reluDeriv t = 0 := by
  simp [reluDeriv, ht.not_ge]

@[simp]
theorem reluDeriv_mul_self (t : ℝ) : reluDeriv t * reluDeriv t = reluDeriv t := by
  by_cases h : 0 ≤ t <;> simp [reluDeriv, h]

@[simp]
theorem reluDeriv_sq (t : ℝ) : reluDeriv t ^ 2 = reluDeriv t := by
  rw [sq, reluDeriv_mul_self]

theorem abs_reluDeriv_sub_le_one (t₁ t₂ : ℝ) : |reluDeriv t₁ - reluDeriv t₂| ≤ 1 := by
  by_cases h₁ : 0 ≤ t₁ <;> by_cases h₂ : 0 ≤ t₂ <;> simp [reluDeriv, h₁, h₂]

/-- Coordinatewise ReLU indicator subderivative on `ℝ^d`. -/
def reluDerivVec {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ := fun i ↦ reluDeriv (x i)

theorem reluDerivVec_def {d : ℕ} (x : Fin d → ℝ) :
    reluDerivVec x = fun i ↦ reluDeriv (x i) := by rfl

@[simp]
theorem reluDerivVec_apply {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    reluDerivVec x i = reluDeriv (x i) := by rfl

/-- Row-wise Khatri–Rao product `(Bᵀ.khatriRao Cᵀ)ᵀ` reindexed to `Fin (d₁ * d₂)` columns
(`proofs.tex:6`, `(B * C)_{i, (a, b)} = B_{i, a} C_{i, b}`). -/
def rowKhatriRao {n d₁ d₂ : ℕ} (B : Matrix (Fin n) (Fin d₁) ℝ)
    (C : Matrix (Fin n) (Fin d₂) ℝ) : Matrix (Fin n) (Fin (d₁ * d₂)) ℝ :=
  Matrix.reindex (Equiv.refl (Fin n)) finProdFinEquiv (Bᵀ.khatriRao Cᵀ)ᵀ

theorem rowKhatriRao_def {n d₁ d₂ : ℕ} (B : Matrix (Fin n) (Fin d₁) ℝ)
    (C : Matrix (Fin n) (Fin d₂) ℝ) :
    rowKhatriRao B C = Matrix.reindex (Equiv.refl (Fin n)) finProdFinEquiv (Bᵀ.khatriRao Cᵀ)ᵀ := by
  rfl

@[simp]
theorem rowKhatriRao_apply {n d₁ d₂ : ℕ} (B : Matrix (Fin n) (Fin d₁) ℝ)
    (C : Matrix (Fin n) (Fin d₂) ℝ) (i : Fin n) (a : Fin d₁) (b : Fin d₂) :
    rowKhatriRao B C i (finProdFinEquiv (a, b)) = B i a * C i b := by
  simp [rowKhatriRao]

theorem rowKhatriRao_apply_raw {n d₁ d₂ : ℕ} (B : Matrix (Fin n) (Fin d₁) ℝ)
    (C : Matrix (Fin n) (Fin d₂) ℝ) (i : Fin n) (r : Fin (d₁ * d₂)) :
    rowKhatriRao B C i r =
      B i (finProdFinEquiv.symm r).1 * C i (finProdFinEquiv.symm r).2 := by
  simp [rowKhatriRao]

/-- Gram–Hadamard product formula for row-wise Khatri–Rao products:
`(rowKhatriRao B C) * (rowKhatriRao B' C')ᵀ = (B * B'ᵀ) ⊙ (C * C'ᵀ)`. -/
theorem rowKhatriRao_mul_transpose {n d₁ d₂ : ℕ}
    (B B' : Matrix (Fin n) (Fin d₁) ℝ) (C C' : Matrix (Fin n) (Fin d₂) ℝ) :
    rowKhatriRao B C * (rowKhatriRao B' C')ᵀ =
      Matrix.of fun i j ↦ (B * B'ᵀ) i j * (C * C'ᵀ) i j := by
  ext i j
  rw [Matrix.mul_apply, Matrix.of_apply]
  have h1 : ∑ r : Fin (d₁ * d₂), rowKhatriRao B C i r * (rowKhatriRao B' C')ᵀ r j =
      ∑ p : Fin d₁ × Fin d₂, (B i p.1 * B' j p.1) * (C i p.2 * C' j p.2) := by
    calc ∑ r : Fin (d₁ * d₂), rowKhatriRao B C i r * (rowKhatriRao B' C')ᵀ r j
        = ∑ p : Fin d₁ × Fin d₂,
            rowKhatriRao B C i (finProdFinEquiv p) *
              rowKhatriRao B' C' j (finProdFinEquiv p) :=
          Fintype.sum_equiv finProdFinEquiv.symm
            (fun r ↦ rowKhatriRao B C i r * (rowKhatriRao B' C')ᵀ r j)
            (fun p ↦ rowKhatriRao B C i (finProdFinEquiv p) *
              rowKhatriRao B' C' j (finProdFinEquiv p))
            (fun r ↦ by
              rw [Matrix.transpose_apply, finProdFinEquiv.apply_symm_apply])
      _ = ∑ p : Fin d₁ × Fin d₂, (B i p.1 * B' j p.1) * (C i p.2 * C' j p.2) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [rowKhatriRao_apply, rowKhatriRao_apply]; ring
  rw [h1, Fintype.sum_prod_type]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul_sum]

/-- Single-hidden-layer ReLU generator output `G(z; W, V) = V *ᵥ ReLU(W *ᵥ z)`
(Eq. (7), `theory.tex:10-13`). -/
def dipOutput {n d k : ℕ} (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ)
    (W : Matrix (Fin d) (Fin k) ℝ) : Fin n → ℝ :=
  V *ᵥ TauCeti.Probability.reluVec (W *ᵥ z)

theorem dipOutput_def {n d k : ℕ} (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ)
    (W : Matrix (Fin d) (Fin k) ℝ) :
    dipOutput V z W = V *ᵥ TauCeti.Probability.reluVec (W *ᵥ z) := by rfl

@[simp]
theorem dipOutput_apply {n d k : ℕ} (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ)
    (W : Matrix (Fin d) (Fin k) ℝ) (i : Fin n) :
    dipOutput V z W i = ∑ ℓ : Fin d, V i ℓ * TauCeti.Probability.relu ((W *ᵥ z) ℓ) := by
  simp [dipOutput, Matrix.mulVec, dotProduct]

/-- Residual vector `r(W) = V *ᵥ ReLU(W *ᵥ z) - y` (`theory.tex:21`, `proofs.tex:279`). -/
def dipResidual {n d k : ℕ} (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ)
    (y : Fin n → ℝ) (W : Matrix (Fin d) (Fin k) ℝ) : Fin n → ℝ :=
  dipOutput V z W - y

theorem dipResidual_def {n d k : ℕ} (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ)
    (y : Fin n → ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    dipResidual V z y W = dipOutput V z W - y := by rfl

@[simp]
theorem dipResidual_apply {n d k : ℕ} (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ)
    (y : Fin n → ℝ) (W : Matrix (Fin d) (Fin k) ℝ) (i : Fin n) :
    dipResidual V z y W i = dipOutput V z W i - y i := by rfl

/-- Squared least-squares training objective `L(W) = (1 / 2) * ‖V ReLU(Wz) - y‖²`
(`theory.tex:21`, identity sensing case `A = I`). -/
def dipLoss {n d k : ℕ} (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ)
    (y : Fin n → ℝ) (W : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (dipResidual V z y W)‖ ^ 2

theorem dipLoss_def {n d k : ℕ} (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ)
    (y : Fin n → ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    dipLoss V z y W = (1 / 2 : ℝ) * ‖WithLp.toLp 2 (dipResidual V z y W)‖ ^ 2 := by rfl

/-- Jacobian matrix `J(W) = (V diag(φ'(W z))) * (1 zᵀ) ∈ ℝ^{n × (d k)}` (`proofs.tex:39`). -/
def dipJacobian {n d k : ℕ} (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ)
    (W : Matrix (Fin d) (Fin k) ℝ) : Matrix (Fin n) (Fin (d * k)) ℝ :=
  rowKhatriRao (V * Matrix.diagonal (reluDerivVec (W *ᵥ z))) (Matrix.of fun _ j ↦ z j)

theorem dipJacobian_def {n d k : ℕ} (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ)
    (W : Matrix (Fin d) (Fin k) ℝ) :
    dipJacobian V z W =
      rowKhatriRao (V * Matrix.diagonal (reluDerivVec (W *ᵥ z))) (Matrix.of fun _ j ↦ z j) := by
  rfl

@[simp]
theorem dipJacobian_apply {n d k : ℕ} (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ)
    (W : Matrix (Fin d) (Fin k) ℝ) (i : Fin n) (ℓ : Fin d) (j : Fin k) :
    dipJacobian V z W i (finProdFinEquiv (ℓ, j)) =
      V i ℓ * reluDeriv ((W *ᵥ z) ℓ) * z j := by
  simp [dipJacobian, Matrix.mul_diagonal]

@[simp]
theorem dipJacobian_smul_left {n d k : ℕ} (ν : ℝ) (V : Matrix (Fin n) (Fin d) ℝ)
    (z : Fin k → ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    dipJacobian (ν • V) z W = ν • dipJacobian V z W := by
  ext i r
  obtain ⟨⟨ℓ, j⟩, rfl⟩ := finProdFinEquiv.surjective r
  simp [mul_assoc]

/-- Rank-1 outer product `1 zᵀ` Gram matrix identity. -/
private lemma ones_mul_z_mul_transpose {n k : ℕ} (z : Fin k → ℝ) :
    (Matrix.of fun (_ : Fin n) (j : Fin k) ↦ z j) *
      (Matrix.of fun (_ : Fin n) (j : Fin k) ↦ z j)ᵀ =
      Matrix.of fun _ _ ↦ z ⬝ᵥ z := by
  ext i j; simp [Matrix.mul_apply, dotProduct]

/-- Identity Eq. (8) (`proofs.tex:42-48`):
`J(W) * J(W)ᵀ = ‖z‖² • (V * diagonal(φ'(W z)) * Vᵀ)`. -/
theorem dipJacobian_mul_transpose {n d k : ℕ} (V : Matrix (Fin n) (Fin d) ℝ)
    (z : Fin k → ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    dipJacobian V z W * (dipJacobian V z W)ᵀ =
      (z ⬝ᵥ z) • (V * Matrix.diagonal (reluDerivVec (W *ᵥ z)) * Vᵀ) := by
  rw [dipJacobian_def, rowKhatriRao_mul_transpose, ones_mul_z_mul_transpose]
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_comm (z ⬝ᵥ z)]
  congr 1
  have hdiag : Matrix.diagonal (reluDerivVec (W *ᵥ z)) *
      Matrix.diagonal (reluDerivVec (W *ᵥ z)) = Matrix.diagonal (reluDerivVec (W *ᵥ z)) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext a b; simp [Matrix.diagonal_apply]
  calc (V * Matrix.diagonal (reluDerivVec (W *ᵥ z)) *
          (V * Matrix.diagonal (reluDerivVec (W *ᵥ z)))ᵀ) i j
      = (V * (Matrix.diagonal (reluDerivVec (W *ᵥ z)) *
          Matrix.diagonal (reluDerivVec (W *ᵥ z))) * Vᵀ) i j := by
        rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc V, Matrix.mul_assoc V,
          Matrix.mul_assoc]
    _ = (V * Matrix.diagonal (reluDerivVec (W *ᵥ z)) * Vᵀ) i j := by
        rw [hdiag]

/-- Difference of Jacobians expressed as a rowwise Khatri–Rao product. -/
theorem dipJacobian_sub_eq_rowKhatriRao {n d k : ℕ} (V : Matrix (Fin n) (Fin d) ℝ)
    (z : Fin k → ℝ) (W W₀ : Matrix (Fin d) (Fin k) ℝ) :
    dipJacobian V z W - dipJacobian V z W₀ =
      rowKhatriRao (V * Matrix.diagonal (fun ℓ ↦ reluDeriv ((W *ᵥ z) ℓ) - reluDeriv ((W₀ *ᵥ z) ℓ)))
        (Matrix.of fun _ j ↦ z j) := by
  ext i r
  obtain ⟨⟨ℓ, j⟩, rfl⟩ := finProdFinEquiv.surjective r
  simp [Matrix.mul_diagonal]; ring

/-- Jacobian difference Gram identity (`proofs.tex:197-201`):
`(J(W) - J(W₀)) (J(W) - J(W₀))ᵀ = ‖z‖² • (V * diag((φ'(Wz) - φ'(W₀z))²) * Vᵀ)`. -/
theorem dipJacobian_sub_mul_transpose {n d k : ℕ} (V : Matrix (Fin n) (Fin d) ℝ)
    (z : Fin k → ℝ) (W W₀ : Matrix (Fin d) (Fin k) ℝ) :
    (dipJacobian V z W - dipJacobian V z W₀) * (dipJacobian V z W - dipJacobian V z W₀)ᵀ =
      (z ⬝ᵥ z) •
        (V * Matrix.diagonal (fun ℓ ↦ (reluDeriv ((W *ᵥ z) ℓ) - reluDeriv ((W₀ *ᵥ z) ℓ)) ^ 2) *
          Vᵀ) := by
  rw [dipJacobian_sub_eq_rowKhatriRao, rowKhatriRao_mul_transpose, ones_mul_z_mul_transpose]
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_comm (z ⬝ᵥ z)]
  congr 1
  simp only [Matrix.mul_assoc, Matrix.transpose_mul, Matrix.diagonal_transpose]
  rw [← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  simp only [← sq]

/-- Spectral-norm bound for a matrix `M` satisfying `M * Mᵀ = c • (B * Bᵀ)` (`0 ≤ c`). -/
theorem spectralNorm_le_of_mul_transpose_eq {n p q : ℕ} (M : Matrix (Fin n) (Fin p) ℝ)
    (B : Matrix (Fin n) (Fin q) ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hgram : M * Mᵀ = c • (B * Bᵀ)) :
    Matrix.spectralNorm M ≤ Real.sqrt c * Matrix.spectralNorm B := by
  have h1 : Matrix.spectralNorm M ^ 2 = c * Matrix.spectralNorm B ^ 2 := by
    rw [← Matrix.spectralNorm_mul_transpose_self M, hgram, Matrix.spectralNorm_smul,
      abs_of_nonneg hc, Matrix.spectralNorm_mul_transpose_self B]
  have h2 : (Real.sqrt c * Matrix.spectralNorm B) ^ 2 = c * Matrix.spectralNorm B ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc]
  exact (pow_le_pow_iff_left₀ (Matrix.spectralNorm_nonneg M)
    (mul_nonneg (Real.sqrt_nonneg c) (Matrix.spectralNorm_nonneg B)) two_ne_zero).mp
    (h1.trans h2.symm).le

/-- Spectral norm of `dipJacobian V z W` is bounded by `‖z‖₂ * ‖V‖₂` (`proofs.tex:266-269`). -/
theorem dipJacobian_opNorm_le {n d k : ℕ} (V : Matrix (Fin n) (Fin d) ℝ)
    (z : Fin k → ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    Matrix.spectralNorm (dipJacobian V z W) ≤
      ‖WithLp.toLp 2 z‖ * Matrix.spectralNorm V := by
  have hz_sq : z ⬝ᵥ z = ‖WithLp.toLp 2 z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  have hz_sqrt : Real.sqrt (z ⬝ᵥ z) = ‖WithLp.toLp 2 z‖ := by
    rw [hz_sq, Real.sqrt_sq (norm_nonneg _)]
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (reluDerivVec (W *ᵥ z))
  have hD_sq : D * Dᵀ = Matrix.diagonal (reluDerivVec (W *ᵥ z)) := by
    simp only [D, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext a b; simp [Matrix.diagonal_apply]
  have hgram : dipJacobian V z W * (dipJacobian V z W)ᵀ =
      (z ⬝ᵥ z) • ((V * D) * (V * D)ᵀ) := by
    rw [dipJacobian_mul_transpose]
    congr 1
    calc V * Matrix.diagonal (reluDerivVec (W *ᵥ z)) * Vᵀ
        = V * (D * Dᵀ) * Vᵀ := by rw [hD_sq]
      _ = (V * D) * (V * D)ᵀ := by simp [Matrix.mul_assoc, Matrix.transpose_mul]
  have h1 := spectralNorm_le_of_mul_transpose_eq (dipJacobian V z W) (V * D)
    (hz_sq ▸ sq_nonneg _) hgram
  rw [hz_sqrt] at h1
  have hD_op : Matrix.spectralNorm D ≤ 1 := by
    refine (Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.toLpLin_apply, D, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs]
    rw [mul_pow]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    by_cases h : 0 ≤ (W *ᵥ z) i <;> simp [reluDeriv, h]
  calc Matrix.spectralNorm (dipJacobian V z W)
      ≤ ‖WithLp.toLp 2 z‖ * Matrix.spectralNorm (V * D) := h1
    _ ≤ ‖WithLp.toLp 2 z‖ * (Matrix.spectralNorm V * Matrix.spectralNorm D) :=
        mul_le_mul_of_nonneg_left (Matrix.spectralNorm_mul_le V D) (norm_nonneg _)
    _ ≤ ‖WithLp.toLp 2 z‖ * (Matrix.spectralNorm V * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hD_op (Matrix.spectralNorm_nonneg V)) (norm_nonneg _)
    _ = ‖WithLp.toLp 2 z‖ * Matrix.spectralNorm V := by ring

/-- Spectral norm of `J(W) - J(W₀)` bounded via diagonal sign-change mask on `V`
(Eq. (12), `proofs.tex:203-205`). -/
theorem dipJacobian_sub_opNorm_le {n d k : ℕ} (V : Matrix (Fin n) (Fin d) ℝ)
    (z : Fin k → ℝ) (W W₀ : Matrix (Fin d) (Fin k) ℝ) :
    Matrix.spectralNorm (dipJacobian V z W - dipJacobian V z W₀) ≤
      ‖WithLp.toLp 2 z‖ *
        Matrix.spectralNorm
          (V * Matrix.diagonal
            (fun ℓ ↦ reluDeriv ((W *ᵥ z) ℓ) - reluDeriv ((W₀ *ᵥ z) ℓ))) := by
  have hz_sq : z ⬝ᵥ z = ‖WithLp.toLp 2 z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  let D : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.diagonal (fun ℓ ↦ reluDeriv ((W *ᵥ z) ℓ) - reluDeriv ((W₀ *ᵥ z) ℓ))
  have hgram : (dipJacobian V z W - dipJacobian V z W₀) *
      (dipJacobian V z W - dipJacobian V z W₀)ᵀ = (z ⬝ᵥ z) • ((V * D) * (V * D)ᵀ) := by
    rw [dipJacobian_sub_mul_transpose]
    congr 1
    simp only [D, Matrix.mul_assoc, Matrix.transpose_mul, Matrix.diagonal_transpose]
    rw [← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    simp only [← sq]
  have h1 := spectralNorm_le_of_mul_transpose_eq _ (V * D) (hz_sq ▸ sq_nonneg _) hgram
  simpa [hz_sq, Real.sqrt_sq (norm_nonneg _)] using h1

end NetworkAndJacobian

/-! ### 4. Scalar ReLU and Matrix Segment Fundamental Theorem of Calculus -/

section SegmentFTC

private lemma intervalIntegral_reluDeriv_line_of_le {a b : ℝ} (hab : a ≤ b) :
    TauCeti.Probability.relu b - TauCeti.Probability.relu a =
      (b - a) * ∫ t in (0 : ℝ)..1, reluDeriv (a + t * (b - a)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  by_cases ha : 0 ≤ a
  · have hb : 0 ≤ b := ha.trans hlt.le
    rw [TauCeti.Probability.relu_of_nonneg hb, TauCeti.Probability.relu_of_nonneg ha]
    have hcongr : Set.EqOn (fun t ↦ reluDeriv (a + t * (b - a))) (fun _ ↦ (1 : ℝ))
        (Set.uIcc 0 1) := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact reluDeriv_of_nonneg (by nlinarith [ht.1, ht.2, hlt])
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one, mul_one]
  · push Not at ha
    by_cases hb : b ≤ 0
    · rw [TauCeti.Probability.relu_of_nonpos hb, TauCeti.Probability.relu_of_nonpos ha.le,
        sub_self]
      have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 1)),
          reluDeriv (a + t * (b - a)) = 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht hne
        have ht1 : t < 1 := lt_of_le_of_ne ht.2 hne
        exact reluDeriv_of_neg (by nlinarith [ht.1, ht1, ha, hb, hlt])
      rw [intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_eq_zero_of_ae hae, mul_zero]
    · push Not at hb
      rw [TauCeti.Probability.relu_of_nonpos ha.le, TauCeti.Probability.relu_of_nonneg hb.le,
        sub_zero]
      let t₀ : ℝ := (-a) / (b - a)
      have hba : 0 < b - a := sub_pos.mpr hlt
      have ht0_pos : 0 < t₀ := div_pos (neg_pos.mpr ha) hba
      have ht0_lt : t₀ < 1 := (div_lt_one hba).mpr (by linarith)
      have hlin : a + t₀ * (b - a) = 0 := by
        dsimp only [t₀]; field_simp [hba.ne']; ring
      have hint1 : IntervalIntegrable (fun t ↦ reluDeriv (a + t * (b - a))) volume 0 t₀ := by
        refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc,
          compl_mem_ae_iff.mpr (measure_singleton t₀)] with t ht hne
        rw [Set.uIoc_of_le ht0_pos.le] at ht
        have hlt_t0 : t < t₀ := lt_of_le_of_ne ht.2 hne
        exact (reluDeriv_of_neg (by nlinarith [ht.1, hlt_t0, hba, hlin])).symm
      have hint2 : IntervalIntegrable (fun t ↦ reluDeriv (a + t * (b - a))) volume t₀ 1 := by
        refine (intervalIntegrable_const (c := (1 : ℝ))).congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
        rw [Set.uIoc_of_le ht0_lt.le] at ht
        exact (reluDeriv_of_nonneg (by nlinarith [ht.1, ht.2, hba, hlin])).symm
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hI1 : ∫ t in (0 : ℝ)..t₀, reluDeriv (a + t * (b - a)) = 0 := by
        rw [intervalIntegral.integral_of_le ht0_pos.le]
        refine MeasureTheory.integral_eq_zero_of_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          compl_mem_ae_iff.mpr (measure_singleton t₀)] with t ht hne
        have hlt_t0 : t < t₀ := lt_of_le_of_ne ht.2 hne
        exact reluDeriv_of_neg (by nlinarith [ht.1, hlt_t0, hba, hlin])
      have hI2 : ∫ t in t₀..1, reluDeriv (a + t * (b - a)) = 1 - t₀ := by
        have hcongr : Set.EqOn (fun t ↦ reluDeriv (a + t * (b - a))) (fun _ ↦ (1 : ℝ))
            (Set.uIcc t₀ 1) := fun t ht ↦ by
          rw [Set.uIcc_of_le ht0_lt.le] at ht
          exact reluDeriv_of_nonneg (by nlinarith [ht.1, ht.2, hba, hlin])
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul,
          mul_one]
      rw [hI1, hI2, zero_add]
      dsimp only [t₀]; field_simp [hba.ne']; ring

/-- Exact segment integral identity for scalar ReLU. -/
theorem relu_sub_eq_intervalIntegral (a b : ℝ) :
    TauCeti.Probability.relu b - TauCeti.Probability.relu a =
      (b - a) * ∫ t in (0 : ℝ)..1, reluDeriv (a + t * (b - a)) := by
  rcases le_total a b with hab | hba
  · exact intervalIntegral_reluDeriv_line_of_le hab
  · have h := intervalIntegral_reluDeriv_line_of_le hba
    have hflip : ∫ t in (0 : ℝ)..1, reluDeriv (b + t * (a - b)) =
        ∫ t in (0 : ℝ)..1, reluDeriv (a + t * (b - a)) := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun s ↦ reluDeriv (b + s * (a - b))) (a := (0 : ℝ)) (b := (1 : ℝ)) 1
      have heq : (fun t ↦ reluDeriv (b + (1 - t) * (a - b))) =
          fun t ↦ reluDeriv (a + t * (b - a)) := by
        ext t; congr 1; ring
      rw [heq, sub_zero, sub_self] at hsub
      exact hsub.symm
    rw [hflip] at h
    linarith

private lemma line_mulVec_apply {d k : ℕ} (W W' : Matrix (Fin d) (Fin k) ℝ)
    (z : Fin k → ℝ) (ℓ : Fin d) (t : ℝ) :
    ((W + t • (W' - W)) *ᵥ z) ℓ = (W *ᵥ z) ℓ + t * ((W' - W) *ᵥ z) ℓ := by
  simp [Matrix.add_mulVec, Matrix.smul_mulVec]

/-- Entrywise integrability of `t ↦ dipJacobian V z (W + t • (W' - W))` on `[0, 1]`. -/
theorem intervalIntegrable_dipJacobian_segment {n d k : ℕ} (V : Matrix (Fin n) (Fin d) ℝ)
    (z : Fin k → ℝ) (W W' : Matrix (Fin d) (Fin k) ℝ)
    (i : Fin n) (r : Fin (d * k)) :
    IntervalIntegrable (fun t ↦ dipJacobian V z (W + t • (W' - W)) i r) volume 0 1 := by
  obtain ⟨⟨ℓ, j⟩, rfl⟩ := finProdFinEquiv.surjective r
  simp_rw [dipJacobian_apply]
  have h1 : IntervalIntegrable
      (fun t ↦ reluDeriv (((W + t • (W' - W)) *ᵥ z) ℓ)) volume 0 1 := by
    let g : ℝ → ℝ := fun t ↦ reluDeriv (((W + t • (W' - W)) *ᵥ z) ℓ)
    have hmeas : Measurable g := by
      have hlin : Measurable (fun t : ℝ ↦ ((W + t • (W' - W)) *ᵥ z) ℓ) := by
        have hlin_eq : (fun t : ℝ ↦ ((W + t • (W' - W)) *ᵥ z) ℓ) =
            fun t ↦ (W *ᵥ z) ℓ + t * ((W' - W) *ᵥ z) ℓ :=
          funext fun t ↦ line_mulVec_apply W W' z ℓ t
        rw [hlin_eq]; exact measurable_const.add (measurable_id.mul_const _)
      exact (Measurable.ite measurableSet_Ici measurable_const measurable_const).comp hlin
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hdom : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Set.Ioc 0 1)) :=
      integrable_const (1 : ℝ)
    exact hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun t ↦ by
      by_cases h : 0 ≤ ((W + t • (W' - W)) *ᵥ z) ℓ <;>
        simp [reluDeriv, h])
  exact (h1.const_mul (V i ℓ)).mul_const (z j)

/-- Exact segment Fundamental Theorem of Calculus for `dipOutput` and `dipJacobian`:
`dipOutput V z W' - dipOutput V z W = J_avg *ᵥ vecMat (W' - W)` where `J_avg` is the entrywise
segment integral of `dipJacobian V z (W + t • (W' - W))` over `t ∈ [0, 1]`. -/
theorem dipOutput_sub_eq_integral_dipJacobian {n d k : ℕ} (V : Matrix (Fin n) (Fin d) ℝ)
    (z : Fin k → ℝ) (W W' : Matrix (Fin d) (Fin k) ℝ) :
    dipOutput V z W' - dipOutput V z W =
      (Matrix.of fun i r ↦ ∫ t in (0 : ℝ)..1, dipJacobian V z (W + t • (W' - W)) i r) *ᵥ
        vecMat (W' - W) := by
  ext i
  simp only [Pi.sub_apply, dipOutput_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hrhs_prod :
      (∑ r : Fin (d * k),
          (∫ t in (0 : ℝ)..1, dipJacobian V z (W + t • (W' - W)) i r) * vecMat (W' - W) r) =
        ∑ p : Fin d × Fin k,
          (∫ t in (0 : ℝ)..1,
            V i p.1 * reluDeriv (((W + t • (W' - W)) *ᵥ z) p.1) * z p.2) *
            (W' - W) p.1 p.2 := by
    calc ∑ r : Fin (d * k),
          (∫ t in (0 : ℝ)..1, dipJacobian V z (W + t • (W' - W)) i r) * vecMat (W' - W) r
        = ∑ p : Fin d × Fin k,
            (∫ t in (0 : ℝ)..1, dipJacobian V z (W + t • (W' - W)) i (finProdFinEquiv p)) *
              vecMat (W' - W) (finProdFinEquiv p) :=
          Fintype.sum_equiv finProdFinEquiv.symm
            (fun r ↦
              (∫ t in (0 : ℝ)..1, dipJacobian V z (W + t • (W' - W)) i r) * vecMat (W' - W) r)
            (fun p ↦
              (∫ t in (0 : ℝ)..1, dipJacobian V z (W + t • (W' - W)) i (finProdFinEquiv p)) *
                vecMat (W' - W) (finProdFinEquiv p))
            (fun r ↦ by rw [finProdFinEquiv.apply_symm_apply])
      _ = _ := by
          refine Finset.sum_congr rfl fun ⟨ℓ, j⟩ _ ↦ ?_
          simp only [dipJacobian_apply, vecMat_apply]
  rw [hrhs_prod, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hinner :
      ∑ j : Fin k,
          (∫ t in (0 : ℝ)..1, V i ℓ * reluDeriv (((W + t • (W' - W)) *ᵥ z) ℓ) * z j) *
            (W' - W) ℓ j =
        V i ℓ * (((W' - W) *ᵥ z) ℓ *
          ∫ t in (0 : ℝ)..1, reluDeriv ((W *ᵥ z) ℓ + t * ((W' - W) *ᵥ z) ℓ)) := by
    have hpull : ∀ j : Fin k,
        (∫ t in (0 : ℝ)..1, V i ℓ * reluDeriv (((W + t • (W' - W)) *ᵥ z) ℓ) * z j) =
          V i ℓ * z j * ∫ t in (0 : ℝ)..1, reluDeriv ((W *ᵥ z) ℓ + t * ((W' - W) *ᵥ z) ℓ) :=
      fun j ↦ by
        have hcon : (fun t : ℝ ↦ V i ℓ * reluDeriv (((W + t • (W' - W)) *ᵥ z) ℓ) * z j) =
            fun t ↦ (V i ℓ * z j) * reluDeriv ((W *ᵥ z) ℓ + t * ((W' - W) *ᵥ z) ℓ) := by
          ext t; rw [line_mulVec_apply]; ring
        rw [hcon, intervalIntegral.integral_const_mul]
    simp_rw [hpull]
    have hprod : ∑ j : Fin k, (W' - W) ℓ j * z j = ((W' - W) *ᵥ z) ℓ := by
      simp [Matrix.mulVec, dotProduct]
    calc ∑ j : Fin k,
          V i ℓ * z j *
            (∫ t in (0 : ℝ)..1, reluDeriv ((W *ᵥ z) ℓ + t * ((W' - W) *ᵥ z) ℓ)) *
            (W' - W) ℓ j
        = V i ℓ * (∫ t in (0 : ℝ)..1, reluDeriv ((W *ᵥ z) ℓ + t * ((W' - W) *ᵥ z) ℓ)) *
            ∑ j : Fin k, (W' - W) ℓ j * z j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = V i ℓ * (((W' - W) *ᵥ z) ℓ *
            ∫ t in (0 : ℝ)..1, reluDeriv ((W *ᵥ z) ℓ + t * ((W' - W) *ᵥ z) ℓ)) := by
          rw [hprod]; ring
  rw [hinner, ← mul_sub]
  congr 1
  have hdiff : ((W' - W) *ᵥ z) ℓ = (W' *ᵥ z) ℓ - (W *ᵥ z) ℓ := by
    simp [Matrix.sub_mulVec]
  rw [hdiff]
  exact relu_sub_eq_intervalIntegral ((W *ᵥ z) ℓ) ((W' *ᵥ z) ℓ)

end SegmentFTC

/-! ### 5. Gradient Descent Iteration Maps -/

section GradientDescent

/-- Single step of general gradient descent `θ ↦ θ - η • J(θ)ᵀ *ᵥ (f(θ) - y)`
(`proofs.tex:12-16, 100`). -/
def gdStep {p n : ℕ} (f : (Fin p → ℝ) → (Fin n → ℝ))
    (J : (Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (η : ℝ)
    (θ : Fin p → ℝ) : Fin p → ℝ :=
  θ - η • ((J θ)ᵀ *ᵥ (f θ - y))

theorem gdStep_def {p n : ℕ} (f : (Fin p → ℝ) → (Fin n → ℝ))
    (J : (Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (η : ℝ)
    (θ : Fin p → ℝ) :
    gdStep f J y η θ = θ - η • ((J θ)ᵀ *ᵥ (f θ - y)) := by rfl

/-- `τ`-th iterate of general gradient descent starting from `θ₀`. -/
def gdIterate {p n : ℕ} (f : (Fin p → ℝ) → (Fin n → ℝ))
    (J : (Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (η : ℝ)
    (θ₀ : Fin p → ℝ) (τ : ℕ) : Fin p → ℝ :=
  (gdStep f J y η)^[τ] θ₀

@[simp]
theorem gdIterate_zero {p n : ℕ} (f : (Fin p → ℝ) → (Fin n → ℝ))
    (J : (Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (η : ℝ)
    (θ₀ : Fin p → ℝ) :
    gdIterate f J y η θ₀ 0 = θ₀ := by rfl

@[simp]
theorem gdIterate_succ {p n : ℕ} (f : (Fin p → ℝ) → (Fin n → ℝ))
    (J : (Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (η : ℝ)
    (θ₀ : Fin p → ℝ) (τ : ℕ) :
    gdIterate f J y η θ₀ (τ + 1) = gdStep f J y η (gdIterate f J y η θ₀ τ) := by
  simp [gdIterate, Function.iterate_succ_apply']

/-- Single step of DIP gradient descent `W ↦ W - η • unvecMat (J(W)ᵀ *ᵥ r(W))`
(`theory.tex:19`, `proofs.tex:12-16`). -/
def dipGdStep {n d k : ℕ} (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ)
    (y : Fin n → ℝ) (η : ℝ) (W : Matrix (Fin d) (Fin k) ℝ) : Matrix (Fin d) (Fin k) ℝ :=
  W - η • unvecMat ((dipJacobian V z W)ᵀ *ᵥ dipResidual V z y W)

theorem dipGdStep_def {n d k : ℕ} (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ)
    (y : Fin n → ℝ) (η : ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    dipGdStep V z y η W =
      W - η • unvecMat ((dipJacobian V z W)ᵀ *ᵥ dipResidual V z y W) := by rfl

/-- `τ`-th iterate `W_τ` of DIP gradient descent starting from `W₀`. -/
def dipGdIterate {n d k : ℕ} (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ)
    (y : Fin n → ℝ) (η : ℝ) (W₀ : Matrix (Fin d) (Fin k) ℝ) (τ : ℕ) :
    Matrix (Fin d) (Fin k) ℝ :=
  (dipGdStep V z y η)^[τ] W₀

@[simp]
theorem dipGdIterate_zero {n d k : ℕ} (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ)
    (y : Fin n → ℝ) (η : ℝ) (W₀ : Matrix (Fin d) (Fin k) ℝ) :
    dipGdIterate V z y η W₀ 0 = W₀ := by rfl

@[simp]
theorem dipGdIterate_succ {n d k : ℕ} (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ)
    (y : Fin n → ℝ) (η : ℝ) (W₀ : Matrix (Fin d) (Fin k) ℝ) (τ : ℕ) :
    dipGdIterate V z y η W₀ (τ + 1) =
      dipGdStep V z y η (dipGdIterate V z y η W₀ τ) := by
  simp [dipGdIterate, Function.iterate_succ_apply']

/-- Matrix gradient descent iterates correspond via `vecMat` to Euclidean vector GD iterates. -/
theorem vecMat_dipGdIterate {n d k : ℕ} (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ)
    (y : Fin n → ℝ) (η : ℝ) (W₀ : Matrix (Fin d) (Fin k) ℝ) (τ : ℕ) :
    vecMat (dipGdIterate V z y η W₀ τ) =
      gdIterate (fun θ ↦ dipOutput V z (unvecMat θ))
        (fun θ ↦ dipJacobian V z (unvecMat θ)) y η (vecMat W₀) τ := by
  induction τ with
  | zero => simp
  | succ τ ih =>
    rw [dipGdIterate_succ, gdIterate_succ, dipGdStep_def, gdStep_def, vecMat_sub, vecMat_smul,
      vecMat_unvecMat, ih, dipResidual_def]
    have hW : dipGdIterate V z y η W₀ τ =
        unvecMat (gdIterate (fun θ ↦ dipOutput V z (unvecMat θ))
          (fun θ ↦ dipJacobian V z (unvecMat θ)) y η (vecMat W₀) τ) := by
      rw [← ih, unvecMat_vecMat]
    rw [hW]

end GradientDescent

/-! ### 6. Compressed-Sensing Forward Model (`Theorem 4.1`, `theory.tex:16-32`) -/

section CompressedSensing

/-- Compressed-sensing generator output `A G(z; W, V) = A *ᵥ (V *ᵥ ReLU(W *ᵥ z))`
(Theorem 4.1, `theory.tex:17-22`). -/
def csDipOutput {m n d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin d) ℝ)
    (z : Fin k → ℝ) (W : Matrix (Fin d) (Fin k) ℝ) : Fin m → ℝ :=
  A *ᵥ dipOutput V z W

/-- Definitional expansion of `csDipOutput`. -/
theorem csDipOutput_def {m n d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    csDipOutput A V z W = A *ᵥ dipOutput V z W := by rfl

/-- Associativity reduction `A G(z; W, V) = G(z; W, A V)` (`proofs.tex:3`). -/
theorem csDipOutput_eq_dipOutput {m n d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    csDipOutput A V z W = dipOutput (A * V) z W := by
  simp [csDipOutput, dipOutput, Matrix.mulVec_mulVec]

/-- Compressed-sensing measurement residual `A V ReLU(W z) - y` (Theorem 4.1, `theory.tex:21`). -/
def csDipResidual {m n d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin d) ℝ)
    (z : Fin k → ℝ) (y : Fin m → ℝ) (W : Matrix (Fin d) (Fin k) ℝ) : Fin m → ℝ :=
  csDipOutput A V z W - y

/-- Definitional expansion of `csDipResidual`. -/
theorem csDipResidual_def {m n d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ) (y : Fin m → ℝ)
    (W : Matrix (Fin d) (Fin k) ℝ) :
    csDipResidual A V z y W = csDipOutput A V z W - y := by rfl

/-- Coordinate evaluation of `csDipResidual`. -/
@[simp]
theorem csDipResidual_apply {m n d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ) (y : Fin m → ℝ)
    (W : Matrix (Fin d) (Fin k) ℝ) (i : Fin m) :
    csDipResidual A V z y W i = csDipOutput A V z W i - y i := by rfl

/-- Reduction of `csDipResidual` to `dipResidual (A * V)`. -/
theorem csDipResidual_eq_dipResidual {m n d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ) (y : Fin m → ℝ)
    (W : Matrix (Fin d) (Fin k) ℝ) :
    csDipResidual A V z y W = dipResidual (A * V) z y W := by
  rw [csDipResidual_def, dipResidual_def, csDipOutput_eq_dipOutput]

/-- Compressed-sensing least-squares loss `L(W) = (1 / 2) * ‖A V ReLU(W z) - y‖₂²`
(Theorem 4.1, `theory.tex:21`). -/
def csDipLoss {m n d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin d) ℝ)
    (z : Fin k → ℝ) (y : Fin m → ℝ) (W : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (csDipResidual A V z y W)‖ ^ 2

/-- Definitional expansion of `csDipLoss`. -/
theorem csDipLoss_def {m n d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ) (y : Fin m → ℝ)
    (W : Matrix (Fin d) (Fin k) ℝ) :
    csDipLoss A V z y W = (1 / 2 : ℝ) * ‖WithLp.toLp 2 (csDipResidual A V z y W)‖ ^ 2 := by rfl

/-- Reduction of `csDipLoss` to `dipLoss (A * V)`. -/
theorem csDipLoss_eq_dipLoss {m n d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ) (y : Fin m → ℝ)
    (W : Matrix (Fin d) (Fin k) ℝ) :
    csDipLoss A V z y W = dipLoss (A * V) z y W := by
  rw [csDipLoss_def, dipLoss_def, csDipResidual_eq_dipResidual]

/-- Compressed-sensing Jacobian `A * J(W) ∈ ℝ^{m × (d k)}` of `W ↦ A G(z; W, V)`. -/
def csDipJacobian {m n d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin d) ℝ)
    (z : Fin k → ℝ) (W : Matrix (Fin d) (Fin k) ℝ) : Matrix (Fin m) (Fin (d * k)) ℝ :=
  A * dipJacobian V z W

/-- Definitional expansion of `csDipJacobian`. -/
theorem csDipJacobian_def {m n d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    csDipJacobian A V z W = A * dipJacobian V z W := by rfl

/-- Reduction of `csDipJacobian` to `dipJacobian (A * V)`. -/
theorem csDipJacobian_eq_dipJacobian {m n d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    csDipJacobian A V z W = dipJacobian (A * V) z W := by
  ext i r
  obtain ⟨⟨ℓ, j⟩, rfl⟩ := finProdFinEquiv.surjective r
  simp only [csDipJacobian, Matrix.mul_apply, dipJacobian_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

/-- Single gradient-descent step on the compressed-sensing loss `csDipLoss A V z y`
(Theorem 4.1, `theory.tex:19-22`). -/
def csDipGdStep {m n d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin d) ℝ)
    (z : Fin k → ℝ) (y : Fin m → ℝ) (η : ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin d) (Fin k) ℝ :=
  W - η • unvecMat ((csDipJacobian A V z W)ᵀ *ᵥ csDipResidual A V z y W)

/-- Definitional expansion of `csDipGdStep`. -/
theorem csDipGdStep_def {m n d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ) (y : Fin m → ℝ) (η : ℝ)
    (W : Matrix (Fin d) (Fin k) ℝ) :
    csDipGdStep A V z y η W =
      W - η • unvecMat ((csDipJacobian A V z W)ᵀ *ᵥ csDipResidual A V z y W) := by rfl

/-- Reduction of `csDipGdStep` to `dipGdStep (A * V)`. -/
theorem csDipGdStep_eq_dipGdStep {m n d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ) (y : Fin m → ℝ) (η : ℝ)
    (W : Matrix (Fin d) (Fin k) ℝ) :
    csDipGdStep A V z y η W = dipGdStep (A * V) z y η W := by
  rw [csDipGdStep_def, dipGdStep_def, csDipJacobian_eq_dipJacobian, csDipResidual_eq_dipResidual]

/-- `τ`-th iterate `W_τ` of compressed-sensing DIP gradient descent starting from `W₀`
(Theorem 4.1, `theory.tex:19-29`). -/
def csDipGdIterate {m n d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin d) ℝ)
    (z : Fin k → ℝ) (y : Fin m → ℝ) (η : ℝ) (W₀ : Matrix (Fin d) (Fin k) ℝ) (τ : ℕ) :
    Matrix (Fin d) (Fin k) ℝ :=
  (csDipGdStep A V z y η)^[τ] W₀

@[simp]
theorem csDipGdIterate_zero {m n d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ) (y : Fin m → ℝ) (η : ℝ)
    (W₀ : Matrix (Fin d) (Fin k) ℝ) :
    csDipGdIterate A V z y η W₀ 0 = W₀ := by rfl

@[simp]
theorem csDipGdIterate_succ {m n d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ) (y : Fin m → ℝ) (η : ℝ)
    (W₀ : Matrix (Fin d) (Fin k) ℝ) (τ : ℕ) :
    csDipGdIterate A V z y η W₀ (τ + 1) =
      csDipGdStep A V z y η (csDipGdIterate A V z y η W₀ τ) := by
  simp [csDipGdIterate, Function.iterate_succ_apply']

/-- Reduction of `csDipGdIterate` to `dipGdIterate (A * V)` (`proofs.tex:3`). -/
theorem csDipGdIterate_eq_dipGdIterate {m n d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin d) ℝ) (z : Fin k → ℝ) (y : Fin m → ℝ) (η : ℝ)
    (W₀ : Matrix (Fin d) (Fin k) ℝ) (τ : ℕ) :
    csDipGdIterate A V z y η W₀ τ = dipGdIterate (A * V) z y η W₀ τ := by
  induction τ with
  | zero => rfl
  | succ τ ih =>
    rw [csDipGdIterate_succ, dipGdIterate_succ, csDipGdStep_eq_dipGdStep, ih]

end CompressedSensing

end Papers.arxiv_1806_06438

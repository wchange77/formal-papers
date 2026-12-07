module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Wolf, Jalal Fadili, Jin Guo, Roy Y.
   He, "Physics Matters in PnP: Recovery Guarantees with the MMSE and NN Denoisers",
   arXiv:2607.29525, https://arxiv.org/abs/2607.29525. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Spectrum
public import TauCeti.Probability.Process.EmpiricalMeasure

import TauCeti.Analysis.Convex.Caratheodory

/-!
# Core Definitions and Basic MMSE API for PnP with MMSE and NN Denoisers

This module introduces the foundational definitions and basic algebraic/analytic API used across
the formalization of Wolf, Fadili, Guo, and He (arXiv:2607.29525):

1. Linear-algebraic subspace and spectral primitives: `IsOrthonormalCols`, `subspaceV`,
   `reducedCov`, `precisionOp`, `weightedInner`, `weightedNorm`, `lambdaMin`, `lambdaMax`, and
   extremal eigenvalue bounds for positive semidefinite and positive definite matrices.
2. Standing model predicates: `SupportsInCompact`, `NoiseCovModel`, `SupportedInV`, `RangeBInV`.
3. Gaussian MMSE denoiser primitives: `outerProd`, `gaussianKernel`, `marginalDensity`,
   `mmseDenoiser`, `posteriorMeasure`, `condCovMatrix`, `noiseMeasure`, `mmseRisk`, `pnpStep`,
   `pnpIterate`, together with basic properties (positivity, posterior probability measure,
   convex-hull barycenter membership, empirical Nadaraya–Watson formula, conditional covariance
   positive semidefiniteness and quadratic bound).
4. Conical geometry, projections, neural network feasible class, and core outer limit:
   `convexTangentCone`, `parallelSubspace`, `relativeInterior`, `conicalMinSingVal`,
   `conicalMinRayleigh`, `conicalCondNum`, `conicalCondNumRE`, `unifMinSingVal`,
   `unifMinRayleigh`, `metricProj`, `weightedDist`, `weightedProj`, `limitDenoiser`,
   `weightedLimitDenoiser`, `nnNonzeroWeights`, `nnMaxWeightAbs`, `InNNFeasibleSet`,
   `coreOuterLimit`.
-/

public section

namespace Papers.arxiv_2607_29525

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace ENNReal

noncomputable section

/-! ### 1. Linear Algebra, Subspace `V`, Covariance `Σ_Υ`, Precision `U`, and Eigenvalues -/

section LinearAlgebra

private lemma toEuclideanLin_mul_apply {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin u = A.toEuclideanLin (B.toEuclideanLin u) := by
  have h := Matrix.toLin_mul
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin l) ℝ).toBasis A B
  simpa [Matrix.toEuclideanLin_eq_toLin_orthonormal] using LinearMap.congr_fun h u

private lemma toEuclideanLin_one_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin u = u := by
  simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]

private lemma adjoint_toEuclideanLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A.toEuclideanLin.adjoint = Aᵀ.toEuclideanLin := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm

/-- A matrix `P ∈ ℝ^{n × r}` has orthonormal columns if `Pᵀ * P = 1`. -/
def IsOrthonormalCols {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  Pᵀ * P = 1

@[simp]
lemma isOrthonormalCols_iff {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ) :
    IsOrthonormalCols P ↔ Pᵀ * P = 1 := by
  rfl

/-- Applying `Pᵀ` after `P` is the identity when `P` has orthonormal columns. -/
theorem toEuclideanLin_transpose_mul_self {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    (hP : IsOrthonormalCols P) (u : EuclideanSpace ℝ (Fin r)) :
    Pᵀ.toEuclideanLin (P.toEuclideanLin u) = u := by
  rw [← toEuclideanLin_mul_apply, hP, toEuclideanLin_one_apply]

/-- A matrix with orthonormal columns preserves inner products. -/
theorem inner_toEuclideanLin_of_isOrthonormalCols {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    (hP : IsOrthonormalCols P) (u v : EuclideanSpace ℝ (Fin r)) :
    ⟪P.toEuclideanLin u, P.toEuclideanLin v⟫ = ⟪u, v⟫ := by
  rw [← LinearMap.adjoint_inner_right, adjoint_toEuclideanLin,
    toEuclideanLin_transpose_mul_self hP]

/-- A matrix with orthonormal columns preserves Euclidean norms. -/
theorem norm_toEuclideanLin_of_isOrthonormalCols {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    (hP : IsOrthonormalCols P) (u : EuclideanSpace ℝ (Fin r)) :
    ‖P.toEuclideanLin u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_toEuclideanLin_of_isOrthonormalCols hP]

/-- A vector lies in `range P` if and only if it is fixed by the orthogonal projector `P * Pᵀ`. -/
theorem mem_range_toEuclideanLin_iff_proj {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    (hP : IsOrthonormalCols P) (z : EuclideanSpace ℝ (Fin n)) :
    z ∈ LinearMap.range P.toEuclideanLin ↔ (P * Pᵀ).toEuclideanLin z = z := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [toEuclideanLin_mul_apply, toEuclideanLin_transpose_mul_self hP]
  · intro hz
    refine ⟨Pᵀ.toEuclideanLin z, ?_⟩
    rw [← toEuclideanLin_mul_apply, hz]

/-- The subspace `V = range(P)` spanned by the columns of `P`. -/
def subspaceV {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.range P.toEuclideanLin

lemma subspaceV_def {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ) :
    subspaceV P = LinearMap.range P.toEuclideanLin := by
  rfl

@[simp]
lemma mem_subspaceV_iff {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    z ∈ subspaceV P ↔ z ∈ LinearMap.range P.toEuclideanLin := by
  rfl

lemma toEuclideanLin_mem_subspaceV {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (u : EuclideanSpace ℝ (Fin r)) :
    P.toEuclideanLin u ∈ subspaceV P :=
  LinearMap.mem_range_self _ u

/-- Reduced covariance matrix `Σ̃_Υ = Pᵀ Σ_Υ P ∈ ℝ^{r × r}`. -/
def reducedCov {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_Υ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Pᵀ * S_Υ * P

lemma reducedCov_def {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_Υ : Matrix (Fin n) (Fin n) ℝ) :
    reducedCov P S_Υ = Pᵀ * S_Υ * P := by
  rfl

/-- Precision operator `U = P Σ̃_Υ⁻¹ Pᵀ ∈ ℝ^{n × n}`. -/
def precisionOp {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_tilde : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  P * S_tilde⁻¹ * Pᵀ

lemma precisionOp_def {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_tilde : Matrix (Fin r) (Fin r) ℝ) :
    precisionOp P S_tilde = P * S_tilde⁻¹ * Pᵀ := by
  rfl

/-- Weighted inner product `⟪x, U y⟫` induced by a matrix `U`. -/
def weightedInner {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪x, U.toEuclideanLin y⟫

@[simp]
lemma weightedInner_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    weightedInner U x y = ⟪x, U.toEuclideanLin y⟫ := by
  rfl

/-- Weighted seminorm `‖x‖_U = √⟪x, U x⟫` induced by a positive semidefinite matrix `U`. -/
def weightedNorm {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (weightedInner U x x)

@[simp]
lemma weightedNorm_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    weightedNorm U x = Real.sqrt (weightedInner U x x) := by
  rfl

lemma weightedNorm_nonneg {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ weightedNorm U x :=
  Real.sqrt_nonneg _

lemma weightedInner_precisionOp_eq {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_tilde : Matrix (Fin r) (Fin r) ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    weightedInner (precisionOp P S_tilde) x y =
      ⟪Pᵀ.toEuclideanLin x, S_tilde⁻¹.toEuclideanLin (Pᵀ.toEuclideanLin y)⟫ := by
  rw [weightedInner_apply, precisionOp_def, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
    ← LinearMap.adjoint_inner_left, adjoint_toEuclideanLin]

lemma precisionOp_posSemidef {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef) :
    (precisionOp P S_tilde).PosSemidef := by
  rw [precisionOp_def]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.inv.posSemidef.mul_mul_conjTranspose_same P

lemma weightedInner_nonneg {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ weightedInner U x x := by
  rw [weightedInner_apply, real_inner_comm]
  exact ((Matrix.isPositive_toEuclideanLin_iff (A := U)).mpr hU).re_inner_nonneg_left x

lemma sq_weightedNorm {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) :
    weightedNorm U x ^ 2 = weightedInner U x x :=
  Real.sq_sqrt (weightedInner_nonneg hU x)

/-- Minimal Rayleigh quotient `λ_min(S)` over the unit sphere in `ℝ^d`. -/
def lambdaMin {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sInf {⟪S.toEuclideanLin u, u⟫ | (u : EuclideanSpace ℝ (Fin d)) (_ : ‖u‖ = 1)}

lemma lambdaMin_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    lambdaMin S =
      sInf {⟪S.toEuclideanLin u, u⟫ | (u : EuclideanSpace ℝ (Fin d)) (_ : ‖u‖ = 1)} := by
  rfl

/-- Maximal Rayleigh quotient `λ_max(S)` over the unit sphere in `ℝ^d`. -/
def lambdaMax {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sSup {⟪S.toEuclideanLin u, u⟫ | (u : EuclideanSpace ℝ (Fin d)) (_ : ‖u‖ = 1)}

lemma lambdaMax_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    lambdaMax S =
      sSup {⟪S.toEuclideanLin u, u⟫ | (u : EuclideanSpace ℝ (Fin d)) (_ : ‖u‖ = 1)} := by
  rfl

private lemma inner_toEuclideanLin_eq_sum_eigenvalues {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪S.toEuclideanLin u, u⟫ =
      ∑ j : Fin d, hS.eigenvalues j * (⟪hS.eigenvectorBasis j, u⟫) ^ 2 := by
  have hu : u = ∑ j : Fin d, ⟪hS.eigenvectorBasis j, u⟫ • hS.eigenvectorBasis j :=
    (hS.eigenvectorBasis.sum_repr' u).symm
  conv_lhs => rw [hu]
  rw [real_inner_comm, hS.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_eq_sum_eigenvectorBasis_sq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ^ 2 = ∑ j : Fin d, (⟪hS.eigenvectorBasis j, u⟫) ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using (hS.eigenvectorBasis.sum_sq_norm_inner_right u).symm

private lemma norm_toEuclideanLin_sq_eq_sum_eigenvalues {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) (u : EuclideanSpace ℝ (Fin d)) :
    ‖S.toEuclideanLin u‖ ^ 2 =
      ∑ j : Fin d, (hS.eigenvalues j) ^ 2 * (⟪hS.eigenvectorBasis j, u⟫) ^ 2 := by
  rw [← hS.eigenvectorBasis.sum_sq_norm_inner_right (S.toEuclideanLin u)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hadj : S.toEuclideanLin.adjoint = S.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hS.eq]
  have hij : ⟪hS.eigenvectorBasis j, S.toEuclideanLin u⟫ =
      hS.eigenvalues j * ⟪hS.eigenvectorBasis j, u⟫ := by
    rw [← LinearMap.adjoint_inner_left, hadj, hS.toEuclideanLin_eigenvectorBasis,
      real_inner_smul_left]
    simp
  rw [hij, Real.norm_eq_abs, sq_abs, mul_pow]

private lemma le_weighted_sum {d : ℕ} {w c : Fin d → ℝ}
    (hc : ∑ j, (c j) ^ 2 = 1) {a : ℝ} (ha : ∀ j, a ≤ w j) :
    a ≤ ∑ j, w j * (c j) ^ 2 := by
  calc a = ∑ j, a * (c j) ^ 2 := by rw [← Finset.mul_sum, hc, mul_one]
    _ ≤ ∑ j, w j * (c j) ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (ha j) (sq_nonneg _)

private lemma weighted_sum_le {d : ℕ} {w c : Fin d → ℝ}
    (hc : ∑ j, (c j) ^ 2 = 1) {b : ℝ} (hb : ∀ j, w j ≤ b) :
    ∑ j, w j * (c j) ^ 2 ≤ b := by
  calc ∑ j, w j * (c j) ^ 2
      ≤ ∑ j, b * (c j) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hb j) (sq_nonneg _)
    _ = b := by rw [← Finset.mul_sum, hc, mul_one]

/-- For a Hermitian matrix on `ℝ^d` (`d > 0`), `lambdaMin S` equals the smallest eigenvalue. -/
theorem lambdaMin_eq_inf' {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) (hd : 0 < d) :
    lambdaMin S =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd))
        hS.eigenvalues := by
  have hne : Finset.univ.Nonempty := Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)
  set m := Finset.univ.inf' hne hS.eigenvalues
  have hlb : ∀ x ∈ {⟪S.toEuclideanLin u, u⟫ | (u : EuclideanSpace ℝ (Fin d)) (_ : ‖u‖ = 1)},
      m ≤ x := by
    rintro _ ⟨u, hu, rfl⟩
    rw [inner_toEuclideanLin_eq_sum_eigenvalues hS u]
    have hsum : ∑ j : Fin d, (⟪hS.eigenvectorBasis j, u⟫) ^ 2 = 1 := by
      rw [← norm_sq_eq_sum_eigenvectorBasis_sq hS u, hu, one_pow]
    exact le_weighted_sum hsum fun j ↦ Finset.inf'_le hS.eigenvalues (Finset.mem_univ j)
  rw [lambdaMin_def]
  apply le_antisymm
  · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' hne hS.eigenvalues
    refine csInf_le ⟨m, hlb⟩ ⟨hS.eigenvectorBasis j₀, hS.eigenvectorBasis.orthonormal.1 j₀, ?_⟩
    rw [hS.toEuclideanLin_eigenvectorBasis, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hS.eigenvectorBasis.orthonormal.1 j₀]
    simpa using hj₀.symm
  · exact le_csInf ⟨_, hS.eigenvectorBasis ⟨0, hd⟩,
      hS.eigenvectorBasis.orthonormal.1 ⟨0, hd⟩, rfl⟩ hlb

/-- For a Hermitian matrix on `ℝ^d` (`d > 0`), `lambdaMax S` equals the largest eigenvalue. -/
theorem lambdaMax_eq_sup' {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) (hd : 0 < d) :
    lambdaMax S =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd))
        hS.eigenvalues := by
  have hne : Finset.univ.Nonempty := Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)
  set M := Finset.univ.sup' hne hS.eigenvalues
  have hub : ∀ x ∈ {⟪S.toEuclideanLin u, u⟫ | (u : EuclideanSpace ℝ (Fin d)) (_ : ‖u‖ = 1)},
      x ≤ M := by
    rintro _ ⟨u, hu, rfl⟩
    rw [inner_toEuclideanLin_eq_sum_eigenvalues hS u]
    have hsum : ∑ j : Fin d, (⟪hS.eigenvectorBasis j, u⟫) ^ 2 = 1 := by
      rw [← norm_sq_eq_sum_eigenvectorBasis_sq hS u, hu, one_pow]
    exact weighted_sum_le hsum fun j ↦ Finset.le_sup' hS.eigenvalues (Finset.mem_univ j)
  rw [lambdaMax_def]
  apply le_antisymm
  · exact csSup_le ⟨_, hS.eigenvectorBasis ⟨0, hd⟩,
      hS.eigenvectorBasis.orthonormal.1 ⟨0, hd⟩, rfl⟩ hub
  · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne hS.eigenvalues
    refine le_csSup ⟨M, hub⟩ ⟨hS.eigenvectorBasis j₀, hS.eigenvectorBasis.orthonormal.1 j₀, ?_⟩
    rw [hS.toEuclideanLin_eigenvectorBasis, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hS.eigenvectorBasis.orthonormal.1 j₀]
    simpa using hj₀.symm

theorem lambdaMin_nonneg {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hd : 0 < d) : 0 ≤ lambdaMin S := by
  rw [lambdaMin_eq_inf' hS.isHermitian hd, Finset.le_inf'_iff]
  intro j _
  exact hS.eigenvalues_nonneg j

theorem lambdaMin_le_lambdaMax {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hd : 0 < d) : lambdaMin S ≤ lambdaMax S := by
  rw [lambdaMin_eq_inf' hS.isHermitian hd, lambdaMax_eq_sup' hS.isHermitian hd]
  exact le_trans (Finset.inf'_le hS.isHermitian.eigenvalues (Finset.mem_univ ⟨0, hd⟩))
    (Finset.le_sup' hS.isHermitian.eigenvalues (Finset.mem_univ ⟨0, hd⟩))

theorem lambdaMin_mul_norm_sq_le_inner {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hd : 0 < d) (u : EuclideanSpace ℝ (Fin d)) :
    lambdaMin S * ‖u‖ ^ 2 ≤ ⟪S.toEuclideanLin u, u⟫ := by
  rw [inner_toEuclideanLin_eq_sum_eigenvalues hS.isHermitian u,
    norm_sq_eq_sum_eigenvectorBasis_sq hS.isHermitian u, Finset.mul_sum,
    lambdaMin_eq_inf' hS.isHermitian hd]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
    (Finset.inf'_le hS.isHermitian.eigenvalues (Finset.mem_univ j)) (sq_nonneg _)

theorem inner_le_lambdaMax_mul_norm_sq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hd : 0 < d) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪S.toEuclideanLin u, u⟫ ≤ lambdaMax S * ‖u‖ ^ 2 := by
  rw [inner_toEuclideanLin_eq_sum_eigenvalues hS.isHermitian u,
    norm_sq_eq_sum_eigenvectorBasis_sq hS.isHermitian u, Finset.mul_sum,
    lambdaMax_eq_sup' hS.isHermitian hd]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
    (Finset.le_sup' hS.isHermitian.eigenvalues (Finset.mem_univ j)) (sq_nonneg _)

theorem norm_toEuclideanLin_sq_le_lambdaMax_mul_inner {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hd : 0 < d) (u : EuclideanSpace ℝ (Fin d)) :
    ‖S.toEuclideanLin u‖ ^ 2 ≤ lambdaMax S * ⟪S.toEuclideanLin u, u⟫ := by
  rw [norm_toEuclideanLin_sq_eq_sum_eigenvalues hS.isHermitian u,
    inner_toEuclideanLin_eq_sum_eigenvalues hS.isHermitian u, Finset.mul_sum,
    lambdaMax_eq_sup' hS.isHermitian hd]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hnn : 0 ≤ hS.isHermitian.eigenvalues j := hS.eigenvalues_nonneg j
  have hle := Finset.le_sup' hS.isHermitian.eigenvalues (Finset.mem_univ j)
  have hfac : 0 ≤ hS.isHermitian.eigenvalues j * (⟪hS.isHermitian.eigenvectorBasis j, u⟫) ^ 2 :=
    mul_nonneg hnn (sq_nonneg _)
  calc (hS.isHermitian.eigenvalues j) ^ 2 * (⟪hS.isHermitian.eigenvectorBasis j, u⟫) ^ 2
      = hS.isHermitian.eigenvalues j *
          (hS.isHermitian.eigenvalues j * (⟪hS.isHermitian.eigenvectorBasis j, u⟫) ^ 2) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hle hfac

theorem norm_toEuclideanLin_le_lambdaMax_mul_norm {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hd : 0 < d) (u : EuclideanSpace ℝ (Fin d)) :
    ‖S.toEuclideanLin u‖ ≤ lambdaMax S * ‖u‖ := by
  have hlam : 0 ≤ lambdaMax S :=
    le_trans (lambdaMin_nonneg hS hd) (lambdaMin_le_lambdaMax hS hd)
  have hsq : ‖S.toEuclideanLin u‖ ^ 2 ≤ (lambdaMax S * ‖u‖) ^ 2 := by
    calc ‖S.toEuclideanLin u‖ ^ 2
        ≤ lambdaMax S * ⟪S.toEuclideanLin u, u⟫ :=
          norm_toEuclideanLin_sq_le_lambdaMax_mul_inner hS hd u
      _ ≤ lambdaMax S * (lambdaMax S * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (inner_le_lambdaMax_mul_norm_sq hS hd u) hlam
      _ = (lambdaMax S * ‖u‖) ^ 2 := by ring
  nlinarith [norm_nonneg (S.toEuclideanLin u), mul_nonneg hlam (norm_nonneg u)]

theorem trace_le_lambdaMax_mul_dim {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hd : 0 < d) :
    Matrix.trace S ≤ lambdaMax S * d := by
  have htr : Matrix.trace S = ∑ j : Fin d, hS.isHermitian.eigenvalues j := by
    simpa using hS.isHermitian.trace_pow_eq_sum_eigenvalues_pow 1
  rw [htr, lambdaMax_eq_sup' hS.isHermitian hd]
  have hne : Finset.univ.Nonempty := Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)
  calc ∑ j : Fin d, hS.isHermitian.eigenvalues j
      ≤ ∑ _j : Fin d, Finset.univ.sup' hne hS.isHermitian.eigenvalues :=
        Finset.sum_le_sum fun j _ ↦ Finset.le_sup' hS.isHermitian.eigenvalues (Finset.mem_univ j)
    _ = Finset.univ.sup' hne hS.isHermitian.eigenvalues * d := by simp [mul_comm]

theorem lambdaMin_pos {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hd : 0 < d) : 0 < lambdaMin S := by
  rw [lambdaMin_eq_inf' hS.isHermitian hd, Finset.lt_inf'_iff]
  intro j _
  exact hS.eigenvalues_pos j

theorem posDef_inv {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    S⁻¹.PosDef :=
  hS.inv

private lemma toEuclideanLin_inv_eigenvectorBasis {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (j : Fin d) :
    S⁻¹.toEuclideanLin (hS.isHermitian.eigenvectorBasis j) =
      (hS.isHermitian.eigenvalues j)⁻¹ • hS.isHermitian.eigenvectorBasis j := by
  have hdet : IsUnit S.det := isUnit_iff_ne_zero.mpr (ne_of_gt hS.det_pos)
  have h1 : S⁻¹.toEuclideanLin (S.toEuclideanLin (hS.isHermitian.eigenvectorBasis j)) =
      hS.isHermitian.eigenvectorBasis j := by
    rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul S hdet, toEuclideanLin_one_apply]
  rw [hS.isHermitian.toEuclideanLin_eigenvectorBasis, map_smul] at h1
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
  have hpos : hS.isHermitian.eigenvalues j ≠ 0 := ne_of_gt (hS.eigenvalues_pos j)
  calc S⁻¹.toEuclideanLin (hS.isHermitian.eigenvectorBasis j)
      = (hS.isHermitian.eigenvalues j)⁻¹ •
          ((hS.isHermitian.eigenvalues j) •
            S⁻¹.toEuclideanLin (hS.isHermitian.eigenvectorBasis j)) := by
        rw [smul_smul, inv_mul_cancel₀ hpos, one_smul]
    _ = (hS.isHermitian.eigenvalues j)⁻¹ • hS.isHermitian.eigenvectorBasis j := by rw [h1]

private lemma inner_toEuclideanLin_inv_eq_sum {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪S⁻¹.toEuclideanLin u, u⟫ =
      ∑ j : Fin d,
        (hS.isHermitian.eigenvalues j)⁻¹ * (⟪hS.isHermitian.eigenvectorBasis j, u⟫) ^ 2 := by
  set e := hS.isHermitian.eigenvectorBasis
  have hu : u = ∑ j : Fin d, ⟪e j, u⟫ • e j := (e.sum_repr' u).symm
  have hSu : S⁻¹.toEuclideanLin u =
      ∑ j : Fin d, (⟪e j, u⟫ * (hS.isHermitian.eigenvalues j)⁻¹) • e j := by
    conv_lhs => rw [hu]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, toEuclideanLin_inv_eigenvectorBasis hS j, smul_smul]
  rw [hSu, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left]
  ring

theorem lambdaMax_inv {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hd : 0 < d) :
    lambdaMax S⁻¹ = (lambdaMin S)⁻¹ := by
  have hne : Finset.univ.Nonempty := Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)
  have hmin_pos : 0 < lambdaMin S := lambdaMin_pos hS hd
  have hub : ∀ x ∈ {⟪S⁻¹.toEuclideanLin u, u⟫ | (u : EuclideanSpace ℝ (Fin d)) (_ : ‖u‖ = 1)},
      x ≤ (lambdaMin S)⁻¹ := by
    rintro _ ⟨u, hu, rfl⟩
    rw [inner_toEuclideanLin_inv_eq_sum hS u]
    have hsum : ∑ j : Fin d, (⟪hS.isHermitian.eigenvectorBasis j, u⟫) ^ 2 = 1 := by
      rw [← norm_sq_eq_sum_eigenvectorBasis_sq hS.isHermitian u, hu, one_pow]
    refine weighted_sum_le hsum fun j ↦ ?_
    rw [lambdaMin_eq_inf' hS.isHermitian hd] at hmin_pos ⊢
    exact inv_anti₀ hmin_pos (Finset.inf'_le hS.isHermitian.eigenvalues (Finset.mem_univ j))
  rw [lambdaMax_def]
  apply le_antisymm
  · exact csSup_le ⟨_, hS.isHermitian.eigenvectorBasis ⟨0, hd⟩,
      hS.isHermitian.eigenvectorBasis.orthonormal.1 ⟨0, hd⟩, rfl⟩ hub
  · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' hne hS.isHermitian.eigenvalues
    refine le_csSup ⟨(lambdaMin S)⁻¹, hub⟩
      ⟨hS.isHermitian.eigenvectorBasis j₀, hS.isHermitian.eigenvectorBasis.orthonormal.1 j₀, ?_⟩
    rw [toEuclideanLin_inv_eigenvectorBasis hS j₀, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hS.isHermitian.eigenvectorBasis.orthonormal.1 j₀,
      lambdaMin_eq_inf' hS.isHermitian hd]
    simp [hj₀]

theorem lambdaMin_inv {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hd : 0 < d) :
    lambdaMin S⁻¹ = (lambdaMax S)⁻¹ := by
  have hne : Finset.univ.Nonempty := Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)
  have hlb : ∀ x ∈ {⟪S⁻¹.toEuclideanLin u, u⟫ | (u : EuclideanSpace ℝ (Fin d)) (_ : ‖u‖ = 1)},
      (lambdaMax S)⁻¹ ≤ x := by
    rintro _ ⟨u, hu, rfl⟩
    rw [inner_toEuclideanLin_inv_eq_sum hS u]
    have hsum : ∑ j : Fin d, (⟪hS.isHermitian.eigenvectorBasis j, u⟫) ^ 2 = 1 := by
      rw [← norm_sq_eq_sum_eigenvectorBasis_sq hS.isHermitian u, hu, one_pow]
    refine le_weighted_sum hsum fun j ↦ ?_
    rw [lambdaMax_eq_sup' hS.isHermitian hd]
    exact inv_anti₀ (hS.eigenvalues_pos j)
      (Finset.le_sup' hS.isHermitian.eigenvalues (Finset.mem_univ j))
  rw [lambdaMin_def]
  apply le_antisymm
  · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne hS.isHermitian.eigenvalues
    refine csInf_le ⟨(lambdaMax S)⁻¹, hlb⟩
      ⟨hS.isHermitian.eigenvectorBasis j₀, hS.isHermitian.eigenvectorBasis.orthonormal.1 j₀, ?_⟩
    rw [toEuclideanLin_inv_eigenvectorBasis hS j₀, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hS.isHermitian.eigenvectorBasis.orthonormal.1 j₀,
      lambdaMax_eq_sup' hS.isHermitian hd]
    simp [hj₀]
  · exact le_csInf ⟨_, hS.isHermitian.eigenvectorBasis ⟨0, hd⟩,
      hS.isHermitian.eigenvectorBasis.orthonormal.1 ⟨0, hd⟩, rfl⟩ hlb

/-- Two-sided quadratic bounds for the precision operator `U = P S⁻¹ Pᵀ` on `V = range(P)`. -/
theorem precisionOp_quadratic_bounds {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S : Matrix (Fin r) (Fin r) ℝ} (hP : IsOrthonormalCols P) (hS : S.PosDef) (hr : 0 < r)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ subspaceV P) :
    (lambdaMax S)⁻¹ * ‖z‖ ^ 2 ≤ ⟪(precisionOp P S).toEuclideanLin z, z⟫ ∧
      ⟪(precisionOp P S).toEuclideanLin z, z⟫ ≤ (lambdaMin S)⁻¹ * ‖z‖ ^ 2 := by
  rcases hz with ⟨u, rfl⟩
  have hnorm : ‖P.toEuclideanLin u‖ = ‖u‖ := norm_toEuclideanLin_of_isOrthonormalCols hP u
  have hquad : ⟪(precisionOp P S).toEuclideanLin (P.toEuclideanLin u), P.toEuclideanLin u⟫ =
      ⟪S⁻¹.toEuclideanLin u, u⟫ := by
    rw [real_inner_comm, ← weightedInner_apply, weightedInner_precisionOp_eq,
      toEuclideanLin_transpose_mul_self hP, real_inner_comm]
  rw [hnorm, hquad, ← lambdaMin_inv hS hr, ← lambdaMax_inv hS hr]
  exact ⟨lambdaMin_mul_norm_sq_le_inner hS.inv.posSemidef hr u,
    inner_le_lambdaMax_mul_norm_sq hS.inv.posSemidef hr u⟩

end LinearAlgebra

/-! ### 2. Standing Assumptions (A-2 through A-5) -/

section Assumptions

/-- Assumption (A-2) with bound `M > 0`: `X` is compact, `‖x‖ ≤ M` on `X`, and `μ(Xᶜ) = 0`. -/
def SupportsInCompact {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) (M : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsCompact X ∧ 0 < M ∧ (∀ x ∈ X, ‖x‖ ≤ M) ∧ μ Xᶜ = 0

@[simp]
lemma supportsInCompact_iff {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) (M : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    SupportsInCompact X M μ ↔ IsCompact X ∧ 0 < M ∧ (∀ x ∈ X, ‖x‖ ≤ M) ∧ μ Xᶜ = 0 := by
  rfl

lemma SupportsInCompact.support_subset {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : SupportsInCompact X M μ) :
    μ.support ⊆ X := by
  intro x hx
  by_contra hxX
  exact (Measure.notMem_support_iff_exists.mpr
    ⟨Xᶜ, h.1.isClosed.isOpen_compl.mem_nhds hxX, h.2.2.2⟩) hx

lemma SupportsInCompact.isCompact_support {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : SupportsInCompact X M μ) :
    IsCompact μ.support :=
  h.1.of_isClosed_subset Measure.isClosed_support h.support_subset

lemma SupportsInCompact.isCompact_convexHull_support {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (h : SupportsInCompact X M μ) :
    IsCompact (convexHull ℝ μ.support) :=
  h.isCompact_support.convexHull

/-- Assumption (A-3) together with an orthonormal basis `P` for `V = range(S_Υ)`. -/
def NoiseCovModel {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_Υ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  0 < r ∧ IsOrthonormalCols P ∧ S_Υ.PosSemidef ∧
    LinearMap.range S_Υ.toEuclideanLin = subspaceV P ∧ (reducedCov P S_Υ).PosDef

@[simp]
lemma noiseCovModel_iff {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_Υ : Matrix (Fin n) (Fin n) ℝ) :
    NoiseCovModel P S_Υ ↔
      0 < r ∧ IsOrthonormalCols P ∧ S_Υ.PosSemidef ∧
        LinearMap.range S_Υ.toEuclideanLin = subspaceV P ∧ (reducedCov P S_Υ).PosDef := by
  rfl

/-- Assumption (A-4): `conv(supp(μ)) ⊆ V`. -/
def SupportedInV {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  convexHull ℝ μ.support ⊆ (subspaceV P : Set (EuclideanSpace ℝ (Fin n)))

@[simp]
lemma supportedInV_iff {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    SupportedInV P μ ↔
      convexHull ℝ μ.support ⊆ (subspaceV P : Set (EuclideanSpace ℝ (Fin n))) := by
  rfl

/-- Assumption (A-5): `range(B) ≤ V`. -/
def RangeBInV {n r m : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  LinearMap.range B.toEuclideanLin ≤ subspaceV P

@[simp]
lemma rangeBInV_iff {n r m : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    RangeBInV P B ↔ LinearMap.range B.toEuclideanLin ≤ subspaceV P := by
  rfl

end Assumptions

/-! ### 3. Gaussian Kernel, Marginal Density, MMSE Denoiser, Conditional Covariance, and PnP -/

section MMSE

/-- Outer product matrix `(u vᵀ)_{i j} = u_i v_j`. -/
def outerProd {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ u i * v j

lemma outerProd_def {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    outerProd u v = Matrix.of fun i j ↦ u i * v j := by
  rfl

@[simp]
lemma outerProd_apply {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    outerProd u v i j = u i * v j := by
  rfl

lemma outerProd_toEuclideanLin_apply {n : ℕ} (u v s : EuclideanSpace ℝ (Fin n)) :
    (outerProd u v).toEuclideanLin s = ⟪v, s⟫ • u := by
  ext i
  rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.inner_apply]
  simp only [outerProd_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

lemma inner_outerProd_toEuclideanLin {n : ℕ} (u v s t : EuclideanSpace ℝ (Fin n)) :
    ⟪(outerProd u v).toEuclideanLin s, t⟫ = ⟪v, s⟫ * ⟪u, t⟫ := by
  rw [outerProd_toEuclideanLin_apply, real_inner_smul_left]

/-- Unnormalized Gaussian kernel `φ(v; Σ̃) = exp(-½ ⟨v, P Σ̃⁻¹ Pᵀ v⟩)`. -/
def gaussianKernel {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_tilde : Matrix (Fin r) (Fin r) ℝ) (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-(weightedInner (precisionOp P S_tilde) v v) / 2)

@[simp]
lemma gaussianKernel_apply {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_tilde : Matrix (Fin r) (Fin r) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    gaussianKernel P S_tilde v = Real.exp (-(weightedInner (precisionOp P S_tilde) v v) / 2) := by
  rfl

lemma gaussianKernel_pos {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_tilde : Matrix (Fin r) (Fin r) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    0 < gaussianKernel P S_tilde v :=
  Real.exp_pos _

lemma gaussianKernel_le_one {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef) (v : EuclideanSpace ℝ (Fin n)) :
    gaussianKernel P S_tilde v ≤ 1 := by
  rw [gaussianKernel_apply, Real.exp_le_one_iff]
  linarith [weightedInner_nonneg (precisionOp_posSemidef P hS) v]

lemma continuous_gaussianKernel {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_tilde : Matrix (Fin r) (Fin r) ℝ) :
    Continuous (gaussianKernel P S_tilde) := by
  have hlin : Continuous (precisionOp P S_tilde).toEuclideanLin :=
    LinearMap.continuous_of_finiteDimensional _
  exact Real.continuous_exp.comp ((continuous_id.inner hlin).neg.div_const 2)

/-- Unnormalized marginal density `p_μ(z) = ∫ φ(z - x; Σ̃) dμ(x)`. -/
def marginalDensity {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_tilde : Matrix (Fin r) (Fin r) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x, gaussianKernel P S_tilde (z - x) ∂μ

@[simp]
lemma marginalDensity_apply {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_tilde : Matrix (Fin r) (Fin r) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) :
    marginalDensity P S_tilde μ z = ∫ x, gaussianKernel P S_tilde (z - x) ∂μ := by
  rfl

lemma integrable_gaussianKernel_sub {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (z : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x ↦ gaussianKernel P S_tilde (z - x)) μ := by
  have hcont : Continuous fun x ↦ gaussianKernel P S_tilde (z - x) :=
    (continuous_gaussianKernel P S_tilde).comp (continuous_const.sub continuous_id)
  refine Integrable.mono' (integrable_const (1 : ℝ)) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (le_of_lt (gaussianKernel_pos P S_tilde _))]
  exact gaussianKernel_le_one P hS _

/-- The marginal density `p_μ(z)` is strictly positive for compactly supported probability `μ`. -/
theorem marginalDensity_pos {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : IsCompact X) (hμX : μ Xᶜ = 0)
    (z : EuclideanSpace ℝ (Fin n)) :
    0 < marginalDensity P S_tilde μ z := by
  have hXne : X.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h] at hμX
  have hcont : Continuous fun x ↦ gaussianKernel P S_tilde (z - x) :=
    (continuous_gaussianKernel P S_tilde).comp (continuous_const.sub continuous_id)
  obtain ⟨x₀, _, hx₀⟩ := hX.exists_isMinOn hXne hcont.continuousOn
  set c := gaussianKernel P S_tilde (z - x₀)
  have hle : ∀ᵐ x ∂μ, c ≤ gaussianKernel P S_tilde (z - x) :=
    ((ae_iff.mpr (by simpa [Set.compl_def] using hμX)) : ∀ᵐ x ∂μ, x ∈ X).mono fun x hx ↦ hx₀ hx
  calc 0 < c := gaussianKernel_pos P S_tilde _
    _ = ∫ _x, c ∂μ := by simp
    _ ≤ ∫ x, gaussianKernel P S_tilde (z - x) ∂μ :=
        integral_mono_ae (integrable_const c) (integrable_gaussianKernel_sub P hS z) hle

/-- MMSE denoiser `D_μ(z) = p_μ(z)⁻¹ • ∫ x φ(z - x; Σ̃) dμ(x)`. -/
def mmseDenoiser {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_tilde : Matrix (Fin r) (Fin r) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (marginalDensity P S_tilde μ z)⁻¹ • ∫ x, gaussianKernel P S_tilde (z - x) • x ∂μ

@[simp]
lemma mmseDenoiser_apply {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_tilde : Matrix (Fin r) (Fin r) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) :
    mmseDenoiser P S_tilde μ z =
      (marginalDensity P S_tilde μ z)⁻¹ • ∫ x, gaussianKernel P S_tilde (z - x) • x ∂μ := by
  rfl

/-- Posterior measure `μ_{X|z}` with density `φ(z - x; Σ̃) / p_μ(z)` relative to `μ`. -/
def posteriorMeasure {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_tilde : Matrix (Fin r) (Fin r) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) : Measure (EuclideanSpace ℝ (Fin n)) :=
  μ.withDensity fun x ↦
    ENNReal.ofReal (gaussianKernel P S_tilde (z - x) / marginalDensity P S_tilde μ z)

lemma posteriorMeasure_def {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_tilde : Matrix (Fin r) (Fin r) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) :
    posteriorMeasure P S_tilde μ z =
      μ.withDensity fun x ↦
        ENNReal.ofReal (gaussianKernel P S_tilde (z - x) / marginalDensity P S_tilde μ z) := by
  rfl

/-- The posterior measure `μ_{X|z}` is a probability measure. -/
theorem isProbabilityMeasure_posteriorMeasure {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : IsCompact X) (hμX : μ Xᶜ = 0)
    (z : EuclideanSpace ℝ (Fin n)) :
    IsProbabilityMeasure (posteriorMeasure P S_tilde μ z) := by
  constructor
  rw [posteriorMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hp : 0 < marginalDensity P S_tilde μ z := marginalDensity_pos P hS hX hμX z
  have hint : Integrable (fun x ↦ gaussianKernel P S_tilde (z - x) /
      marginalDensity P S_tilde μ z) μ :=
    (integrable_gaussianKernel_sub P hS (μ := μ) z).div_const _
  have hnn : 0 ≤ᵐ[μ] fun x ↦ gaussianKernel P S_tilde (z - x) / marginalDensity P S_tilde μ z :=
    Filter.Eventually.of_forall fun x ↦
      div_nonneg (le_of_lt (gaussianKernel_pos P S_tilde _)) (le_of_lt hp)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_div, ← marginalDensity_apply,
    div_self (ne_of_gt hp), ENNReal.ofReal_one]

/-- The MMSE denoiser `D_μ(z)` is the expectation of `posteriorMeasure P S_tilde μ z`. -/
theorem mmseDenoiser_eq_integral_posteriorMeasure {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : IsCompact X) (hμX : μ Xᶜ = 0)
    (z : EuclideanSpace ℝ (Fin n)) :
    mmseDenoiser P S_tilde μ z = ∫ x, x ∂(posteriorMeasure P S_tilde μ z) := by
  have hp : 0 < marginalDensity P S_tilde μ z := marginalDensity_pos P hS hX hμX z
  have hmeas : Measurable fun x ↦
      gaussianKernel P S_tilde (z - x) / marginalDensity P S_tilde μ z :=
    ((continuous_gaussianKernel P S_tilde).comp (continuous_const.sub continuous_id)).measurable
      |>.div_const _
  have hnn : ∀ x, 0 ≤ gaussianKernel P S_tilde (z - x) / marginalDensity P S_tilde μ z :=
    fun x ↦ div_nonneg (le_of_lt (gaussianKernel_pos P S_tilde _)) (le_of_lt hp)
  rw [posteriorMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hnn _), div_eq_inv_mul, mul_smul]
  rw [integral_smul, mmseDenoiser_apply]

/-- Remark 2.3 (`rem:mmseconvX`): `D_μ(z) ∈ conv(supp(μ))`. -/
theorem mmseDenoiser_mem_convexHull_support {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (z : EuclideanSpace ℝ (Fin n)) :
    mmseDenoiser P S_tilde μ z ∈ convexHull ℝ μ.support := by
  have : IsProbabilityMeasure (posteriorMeasure P S_tilde μ z) :=
    isProbabilityMeasure_posteriorMeasure P hS hX.1 hX.2.2.2 z
  rw [mmseDenoiser_eq_integral_posteriorMeasure P hS hX.1 hX.2.2.2 z]
  have hac : posteriorMeasure P S_tilde μ z ≪ μ := withDensity_absolutelyContinuous _ _
  have hae_supp : ∀ᵐ x ∂(posteriorMeasure P S_tilde μ z), x ∈ μ.support :=
    ae_iff.mpr (hac Measure.measure_compl_support)
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x)
      (posteriorMeasure P S_tilde μ z) :=
    Integrable.mono' (integrable_const M) aestronglyMeasurable_id
      (hae_supp.mono fun x hx ↦ hX.2.2.1 x (hX.support_subset hx))
  exact (convex_convexHull ℝ μ.support).integral_mem hX.isCompact_convexHull_support.isClosed
    (hae_supp.mono fun x hx ↦ subset_convexHull ℝ μ.support hx) hint

/-- Under Assumption (A-4), `D_μ(z) ∈ V` for every `z`. -/
theorem mmseDenoiser_mem_subspaceV {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hV : SupportedInV P μ)
    (z : EuclideanSpace ℝ (Fin n)) :
    mmseDenoiser P S_tilde μ z ∈ subspaceV P :=
  hV (mmseDenoiser_mem_convexHull_support P hS hX z)

/-- Empirical MMSE / Nadaraya–Watson formula (`eq:Ndmmsegauss`). -/
theorem mmseDenoiser_empirical {n r : ℕ} {κ : Type*} [Fintype κ] [Nonempty κ]
    (P : Matrix (Fin n) (Fin r) ℝ) (S_tilde : Matrix (Fin r) (Fin r) ℝ)
    (x : κ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    mmseDenoiser P S_tilde
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin n))) z =
      (∑ i, gaussianKernel P S_tilde (z - x i))⁻¹ •
        ∑ i, gaussianKernel P S_tilde (z - x i) • x i := by
  have hcont_k : Continuous fun y ↦ gaussianKernel P S_tilde (z - y) :=
    (continuous_gaussianKernel P S_tilde).comp (continuous_const.sub continuous_id)
  have hden : marginalDensity P S_tilde
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) z =
      ((Fintype.card κ : ℝ)⁻¹) * ∑ i, gaussianKernel P S_tilde (z - x i) := by
    rw [marginalDensity_apply,
      TauCeti.Probability.integral_empiricalMeasureOfFintype hcont_k.stronglyMeasurable,
      smul_eq_mul]
  have hnum : ∫ y, gaussianKernel P S_tilde (z - y) • y ∂
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) =
      ((Fintype.card κ : ℝ)⁻¹) • ∑ i, gaussianKernel P S_tilde (z - x i) • x i :=
    TauCeti.Probability.integral_empiricalMeasureOfFintype
      (hcont_k.smul continuous_id).stronglyMeasurable
  have hcard : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mmseDenoiser_apply, hden, hnum, mul_inv, inv_inv, smul_smul]
  congr 1
  field_simp [hcard]

/-- Conditional covariance matrix `Σ_{X|z}` with `(i, j)`-entry
`p_μ(z)⁻¹ ∫ x_i x_j φ(z-x) dμ(x) - D_μ(z)_i D_μ(z)_j`. -/
def condCovMatrix {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_tilde : Matrix (Fin r) (Fin r) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (marginalDensity P S_tilde μ z)⁻¹ *
        (∫ x, gaussianKernel P S_tilde (z - x) * (x i * x j) ∂μ) -
      mmseDenoiser P S_tilde μ z i * mmseDenoiser P S_tilde μ z j

lemma condCovMatrix_def {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_tilde : Matrix (Fin r) (Fin r) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) :
    condCovMatrix P S_tilde μ z =
      Matrix.of fun i j ↦
        (marginalDensity P S_tilde μ z)⁻¹ *
            (∫ x, gaussianKernel P S_tilde (z - x) * (x i * x j) ∂μ) -
          mmseDenoiser P S_tilde μ z i * mmseDenoiser P S_tilde μ z j := by
  rfl

@[simp]
lemma condCovMatrix_apply {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_tilde : Matrix (Fin r) (Fin r) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    condCovMatrix P S_tilde μ z i j =
      (marginalDensity P S_tilde μ z)⁻¹ *
          (∫ x, gaussianKernel P S_tilde (z - x) * (x i * x j) ∂μ) -
        mmseDenoiser P S_tilde μ z i * mmseDenoiser P S_tilde μ z j := by
  rfl

private lemma integrable_gaussianKernel_mul_coord {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (z : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      gaussianKernel P S_tilde (z - x) * (x i * x j)) μ := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      gaussianKernel P S_tilde (z - x) * (x i * x j) :=
    ((continuous_gaussianKernel P S_tilde).comp (continuous_const.sub continuous_id)).mul
      ((PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j))
  have haeX : ∀ᵐ x ∂μ, x ∈ X := ae_iff.mpr (by simpa [Set.compl_def] using hX.2.2.2)
  refine Integrable.mono' (integrable_const (M ^ 2)) hcont.aestronglyMeasurable
    (haeX.mono fun x hx ↦ ?_)
  have hk0 : 0 ≤ gaussianKernel P S_tilde (z - x) := le_of_lt (gaussianKernel_pos P S_tilde _)
  have hk1 : gaussianKernel P S_tilde (z - x) ≤ 1 := gaussianKernel_le_one P hS _
  have hi : |x i| ≤ M := le_trans (PiLp.norm_apply_le x i) (hX.2.2.1 x hx)
  have hj : |x j| ≤ M := le_trans (PiLp.norm_apply_le x j) (hX.2.2.1 x hx)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hk0]
  have hij : |x i| * |x j| ≤ M ^ 2 := by
    rw [sq]
    exact mul_le_mul hi hj (abs_nonneg _) (le_of_lt hX.2.1)
  calc gaussianKernel P S_tilde (z - x) * (|x i| * |x j|)
      ≤ 1 * (M ^ 2) := mul_le_mul hk1 hij (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
    _ = M ^ 2 := one_mul _

private lemma inner_condCovMatrix_eq_sub {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ)
    (z s : EuclideanSpace ℝ (Fin n)) :
    ⟪(condCovMatrix P S_tilde μ z).toEuclideanLin s, s⟫ =
      (∫ x, (⟪x, s⟫) ^ 2 ∂(posteriorMeasure P S_tilde μ z)) -
        (⟪mmseDenoiser P S_tilde μ z, s⟫) ^ 2 := by
  have hp : 0 < marginalDensity P S_tilde μ z := marginalDensity_pos P hS hX.1 hX.2.2.2 z
  have hmeas_w : Measurable fun x ↦
      gaussianKernel P S_tilde (z - x) / marginalDensity P S_tilde μ z :=
    ((continuous_gaussianKernel P S_tilde).comp (continuous_const.sub continuous_id)).measurable
      |>.div_const _
  have hnn_w : ∀ x, 0 ≤ gaussianKernel P S_tilde (z - x) / marginalDensity P S_tilde μ z :=
    fun x ↦ div_nonneg (le_of_lt (gaussianKernel_pos P S_tilde _)) (le_of_lt hp)
  have hquad : ⟪(condCovMatrix P S_tilde μ z).toEuclideanLin s, s⟫ =
      ∑ i : Fin n, ∑ j : Fin n, s i * s j * condCovMatrix P S_tilde μ z i j := by
    rw [PiLp.inner_apply]
    simp_rw [RCLike.inner_apply, conj_trivial, ← Matrix.toEuclideanCLM_apply,
      Matrix.toEuclideanCLM_apply_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hquad]
  simp_rw [condCovMatrix_apply, mul_sub, Finset.sum_sub_distrib]
  have hterm2 : ∑ i : Fin n, ∑ j : Fin n,
      s i * s j * (mmseDenoiser P S_tilde μ z i * mmseDenoiser P S_tilde μ z j) =
      (⟪mmseDenoiser P S_tilde μ z, s⟫) ^ 2 := by
    rw [sq, PiLp.inner_apply, Finset.sum_mul]
    simp_rw [RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hterm2]
  congr 1
  have hterm1 : ∑ i : Fin n, ∑ j : Fin n,
      s i * s j * ((marginalDensity P S_tilde μ z)⁻¹ *
        ∫ x, gaussianKernel P S_tilde (z - x) * (x i * x j) ∂μ) =
      (marginalDensity P S_tilde μ z)⁻¹ *
        ∫ x, gaussianKernel P S_tilde (z - x) * (⟪x, s⟫) ^ 2 ∂μ := by
    have hpull : ∀ i j : Fin n, s i * s j * ((marginalDensity P S_tilde μ z)⁻¹ *
        ∫ x, gaussianKernel P S_tilde (z - x) * (x i * x j) ∂μ) =
        (marginalDensity P S_tilde μ z)⁻¹ *
          ∫ x, s i * s j * (gaussianKernel P S_tilde (z - x) * (x i * x j)) ∂μ := by
      intro i j
      rw [integral_const_mul]
      ring
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1
    have hint_sum : ∀ (t : Finset (Fin n)) (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ a ∈ t, Integrable (g a) μ) →
        Integrable (fun x ↦ ∑ a ∈ t, g a x) μ ∧
          ∑ a ∈ t, ∫ x, g a x ∂μ = ∫ x, ∑ a ∈ t, g a x ∂μ := by
      intro t g hg
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        obtain ⟨hi, heq⟩ := ih (fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))
        have ha' : Integrable (g a) μ := hg a (Finset.mem_insert_self a t)
        refine ⟨(ha'.add hi).congr (Filter.Eventually.of_forall fun x ↦ by
          change g a x + ∑ b ∈ t, g b x = ∑ b ∈ insert a t, g b x
          exact (Finset.sum_insert (f := fun b ↦ g b x) ha).symm), ?_⟩
        rw [Finset.sum_insert ha, heq, ← integral_add ha' hi]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        simp [Finset.sum_insert ha]
    have hint_ij : ∀ i j : Fin n, Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        s i * s j * (gaussianKernel P S_tilde (z - x) * (x i * x j))) μ :=
      fun i j ↦ (integrable_gaussianKernel_mul_coord P hS hX z i j).const_mul _
    have hinner : ∀ i : Fin n,
        ∑ j : Fin n, ∫ x, s i * s j * (gaussianKernel P S_tilde (z - x) * (x i * x j)) ∂μ =
        ∫ x, ∑ j : Fin n, s i * s j * (gaussianKernel P S_tilde (z - x) * (x i * x j)) ∂μ :=
      fun i ↦ (hint_sum Finset.univ _ fun j _ ↦ hint_ij i j).2
    have houter := (hint_sum Finset.univ
      (fun i x ↦ ∑ j : Fin n, s i * s j * (gaussianKernel P S_tilde (z - x) * (x i * x j)))
      fun i _ ↦ (hint_sum Finset.univ _ fun j _ ↦ hint_ij i j).1).2
    simp_rw [hinner]
    rw [houter]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [sq, PiLp.inner_apply, Finset.sum_mul, Finset.mul_sum]
    simp_rw [RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hterm1, ← integral_const_mul, posteriorMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hmeas_w.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hnn_w _), smul_eq_mul, div_eq_inv_mul, mul_assoc]

private lemma integrable_inner_posterior {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ)
    (z s : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x) (posteriorMeasure P S_tilde μ z) ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, s⟫) (posteriorMeasure P S_tilde μ z) ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (⟪x, s⟫) ^ 2)
        (posteriorMeasure P S_tilde μ z) := by
  have : IsProbabilityMeasure (posteriorMeasure P S_tilde μ z) :=
    isProbabilityMeasure_posteriorMeasure P hS hX.1 hX.2.2.2 z
  have haeX : ∀ᵐ x ∂(posteriorMeasure P S_tilde μ z), x ∈ X :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_iff.mpr (by simpa [Set.compl_def] using hX.2.2.2))
  refine ⟨Integrable.mono' (integrable_const M) aestronglyMeasurable_id
      (haeX.mono fun x hx ↦ hX.2.2.1 x hx),
    Integrable.mono' (integrable_const (M * ‖s‖))
      (continuous_id.inner continuous_const).aestronglyMeasurable (haeX.mono fun x hx ↦ ?_),
    Integrable.mono' (integrable_const (M ^ 2 * ‖s‖ ^ 2))
      ((continuous_id.inner continuous_const).pow 2).aestronglyMeasurable
      (haeX.mono fun x hx ↦ ?_)⟩
  · rw [Real.norm_eq_abs]
    exact le_trans (abs_real_inner_le_norm x s)
      (mul_le_mul_of_nonneg_right (hX.2.2.1 x hx) (norm_nonneg s))
  · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (⟪x, s⟫)]
    have h1 : |⟪x, s⟫| ≤ M * ‖s‖ :=
      le_trans (abs_real_inner_le_norm x s)
        (mul_le_mul_of_nonneg_right (hX.2.2.1 x hx) (norm_nonneg s))
    nlinarith [abs_nonneg (⟪x, s⟫), mul_nonneg (le_of_lt hX.2.1) (norm_nonneg s)]

private lemma inner_condCovMatrix_eq_integral {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ)
    (z s : EuclideanSpace ℝ (Fin n)) :
    ⟪(condCovMatrix P S_tilde μ z).toEuclideanLin s, s⟫ =
      ∫ x, (⟪x - mmseDenoiser P S_tilde μ z, s⟫) ^ 2 ∂(posteriorMeasure P S_tilde μ z) := by
  have : IsProbabilityMeasure (posteriorMeasure P S_tilde μ z) :=
    isProbabilityMeasure_posteriorMeasure P hS hX.1 hX.2.2.2 z
  obtain ⟨hint_x, hint_xs, hint_xs2⟩ := integrable_inner_posterior P hS hX z s
  have hmean : ∫ x, ⟪x, s⟫ ∂(posteriorMeasure P S_tilde μ z) =
      ⟪mmseDenoiser P S_tilde μ z, s⟫ := by
    rw [mmseDenoiser_eq_integral_posteriorMeasure P hS hX.1 hX.2.2.2 z, real_inner_comm,
      ← integral_inner hint_x]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)
  rw [inner_condCovMatrix_eq_sub P hS hX z s]
  have hexpand : ∀ x, (⟪x - mmseDenoiser P S_tilde μ z, s⟫) ^ 2 =
      ((⟪x, s⟫) ^ 2 - (2 * ⟪mmseDenoiser P S_tilde μ z, s⟫) * ⟪x, s⟫) +
        (⟪mmseDenoiser P S_tilde μ z, s⟫) ^ 2 := fun x ↦ by
    rw [inner_sub_left]; ring
  simp_rw [hexpand]
  have hcmul : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (2 * ⟪mmseDenoiser P S_tilde μ z, s⟫) * ⟪x, s⟫) (posteriorMeasure P S_tilde μ z) :=
    hint_xs.const_mul _
  have hsub : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (⟪x, s⟫) ^ 2 - (2 * ⟪mmseDenoiser P S_tilde μ z, s⟫) * ⟪x, s⟫)
      (posteriorMeasure P S_tilde μ z) :=
    hint_xs2.sub hcmul
  rw [integral_add hsub (integrable_const _), integral_sub hint_xs2 hcmul, integral_const_mul,
    hmean, integral_const]
  simp
  ring

/-- The conditional covariance matrix `Σ_{X|z}` is symmetric and positive semidefinite. -/
theorem condCovMatrix_posSemidef {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ)
    (z : EuclideanSpace ℝ (Fin n)) :
    (condCovMatrix P S_tilde μ z).PosSemidef := by
  have hsymm : (condCovMatrix P S_tilde μ z).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, condCovMatrix_apply]
    have hmul : (fun x : EuclideanSpace ℝ (Fin n) ↦
        gaussianKernel P S_tilde (z - x) * (x j * x i)) =
        (fun x : EuclideanSpace ℝ (Fin n) ↦
        gaussianKernel P S_tilde (z - x) * (x i * x j)) := by
      funext x; rw [mul_comm (x j)]
    rw [hmul, mul_comm (mmseDenoiser P S_tilde μ z j)]
  rw [← Matrix.isPositive_toEuclideanLin_iff]
  refine ⟨(Matrix.isSymmetric_toEuclideanLin_iff).mpr hsymm, fun s ↦ ?_⟩
  rw [RCLike.re_to_real, inner_condCovMatrix_eq_integral P hS hX z s]
  exact integral_nonneg fun x ↦ sq_nonneg _

/-- Quadratic upper bound `⟪Σ_{X|z} s, s⟫ ≤ M^2 * ‖s‖^2`. -/
theorem inner_condCovMatrix_le_sq {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ)
    (z s : EuclideanSpace ℝ (Fin n)) :
    ⟪(condCovMatrix P S_tilde μ z).toEuclideanLin s, s⟫ ≤ M ^ 2 * ‖s‖ ^ 2 := by
  have : IsProbabilityMeasure (posteriorMeasure P S_tilde μ z) :=
    isProbabilityMeasure_posteriorMeasure P hS hX.1 hX.2.2.2 z
  obtain ⟨_, _, hint_xs2⟩ := integrable_inner_posterior P hS hX z s
  have haeX : ∀ᵐ x ∂(posteriorMeasure P S_tilde μ z), x ∈ X :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_iff.mpr (by simpa [Set.compl_def] using hX.2.2.2))
  rw [inner_condCovMatrix_eq_sub P hS hX z s]
  have hle : ∫ x, (⟪x, s⟫) ^ 2 ∂(posteriorMeasure P S_tilde μ z) ≤
      ∫ _x, M ^ 2 * ‖s‖ ^ 2 ∂(posteriorMeasure P S_tilde μ z) := by
    refine integral_mono_ae hint_xs2 (integrable_const _) (haeX.mono fun x hx ↦ ?_)
    dsimp only
    have h1 : |⟪x, s⟫| ≤ M * ‖s‖ :=
      le_trans (abs_real_inner_le_norm x s)
        (mul_le_mul_of_nonneg_right (hX.2.2.1 x hx) (norm_nonneg s))
    rw [← sq_abs (⟪x, s⟫)]
    nlinarith [abs_nonneg (⟪x, s⟫), mul_nonneg (le_of_lt hX.2.1) (norm_nonneg s)]
  have hconst : ∫ _x, M ^ 2 * ‖s‖ ^ 2 ∂(posteriorMeasure P S_tilde μ z) = M ^ 2 * ‖s‖ ^ 2 := by
    simp
  linarith [sq_nonneg (⟪mmseDenoiser P S_tilde μ z, s⟫)]

/-- Degenerate Gaussian noise distribution `N(0, Σ_Υ)` supported on `V = range(P)`. -/
def noiseMeasure {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_tilde : Matrix (Fin r) (Fin r) ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (ProbabilityTheory.multivariateGaussian 0 S_tilde).map P.toEuclideanLin

lemma noiseMeasure_def {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_tilde : Matrix (Fin r) (Fin r) ℝ) :
    noiseMeasure P S_tilde =
      (ProbabilityTheory.multivariateGaussian 0 S_tilde).map P.toEuclideanLin := by
  rfl

/-- MMSE risk `R(D) = E[‖D(X + Υ) - X‖^2]` for independent `X ~ μ` and `Υ ~ N(0, Σ_Υ)`. -/
def mmseRisk {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_tilde : Matrix (Fin r) (Fin r) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
    ‖D (p.1 + p.2) - p.1‖ ^ 2 ∂(μ.prod (noiseMeasure P S_tilde))

lemma mmseRisk_def {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_tilde : Matrix (Fin r) (Fin r) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    mmseRisk P S_tilde μ D =
      ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ‖D (p.1 + p.2) - p.1‖ ^ 2 ∂(μ.prod (noiseMeasure P S_tilde)) := by
  rfl

/-- Single PnP-FBS step `T_{D, γ}(z; y) = D(z + γ B (y - A z))`. -/
def pnpStep {n m : ℕ} (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  D (z + γ • B.toEuclideanLin (y - A.toEuclideanLin z))

@[simp]
lemma pnpStep_apply {n m : ℕ} (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    pnpStep D A B γ y z = D (z + γ • B.toEuclideanLin (y - A.toEuclideanLin z)) := by
  rfl

/-- `k`-th PnP-FBS iterate `x_k = T_{D, γ}^k(x_0; y)`. -/
def pnpIterate {n m : ℕ} (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (pnpStep D A B γ y)^[k] x₀

lemma pnpIterate_def {n m : ℕ} (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pnpIterate D A B γ y x₀ k = (pnpStep D A B γ y)^[k] x₀ := by
  rfl

@[simp]
lemma pnpIterate_zero {n m : ℕ} (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    pnpIterate D A B γ y x₀ 0 = x₀ := by
  rfl

@[simp]
lemma pnpIterate_succ {n m : ℕ} (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pnpIterate D A B γ y x₀ (k + 1) =
      pnpStep D A B γ y (pnpIterate D A B γ y x₀ k) :=
  Function.iterate_succ_apply' _ _ _

end MMSE

/-! ### 4. Cones, Conical Singular Values, Projections, NN Feasible Class, and Core Outer Limit -/

section ConesAndNN

/-- Tangent cone `T_C(x) = cl(ℝ_+ (C - x))` of a convex set `C` at `x`. -/
def convexTangentCone {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  closure {z | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ C, z = t • (y - x)}

lemma convexTangentCone_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    convexTangentCone C x = closure {z | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ C, z = t • (y - x)} := by
  rfl

/-- Parallel subspace `Par(C) = direction(aff(C))`. -/
def parallelSubspace {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (affineSpan ℝ C).direction

lemma parallelSubspace_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) :
    parallelSubspace C = (affineSpan ℝ C).direction := by
  rfl

/-- Relative interior `ri(C)` of `C` inside its affine hull `aff(C)`. -/
def relativeInterior {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ C | ∃ ε > 0, ∀ y ∈ (affineSpan ℝ C : Set (EuclideanSpace ℝ (Fin n))),
    ‖y - x‖ < ε → y ∈ C}

lemma relativeInterior_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) :
    relativeInterior C =
      {x ∈ C | ∃ ε > 0, ∀ y ∈ (affineSpan ℝ C : Set (EuclideanSpace ℝ (Fin n))),
        ‖y - x‖ < ε → y ∈ C} := by
  rfl

@[simp]
lemma mem_relativeInterior_iff {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ relativeInterior C ↔
      x ∈ C ∧ ∃ ε > 0, ∀ y ∈ (affineSpan ℝ C : Set (EuclideanSpace ℝ (Fin n))),
        ‖y - x‖ < ε → y ∈ C := by
  rfl

/-- Minimal conical singular value `λ_min(M; K) = inf_{z ∈ K ∩ S^{n-1}} ‖M z‖`. -/
def conicalMinSingVal {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf {‖M.toEuclideanLin z‖ | z ∈ K ∩ Metric.sphere 0 1}

lemma conicalMinSingVal_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    conicalMinSingVal M K = sInf {‖M.toEuclideanLin z‖ | z ∈ K ∩ Metric.sphere 0 1} := by
  rfl

/-- Minimal conical Rayleigh quotient `inf_{z ∈ K ∩ S^{n-1}} ⟪M z, z⟫`. -/
def conicalMinRayleigh {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf {⟪M.toEuclideanLin z, z⟫ | z ∈ K ∩ Metric.sphere 0 1}

lemma conicalMinRayleigh_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    conicalMinRayleigh M K = sInf {⟪M.toEuclideanLin z, z⟫ | z ∈ K ∩ Metric.sphere 0 1} := by
  rfl

/-- Conical condition number `κ(M; K) = λ_max(M) / λ_min(M; K)`. -/
def conicalCondNum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  lambdaMax M / conicalMinSingVal M K

lemma conicalCondNum_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    conicalCondNum M K = lambdaMax M / conicalMinSingVal M K := by
  rfl

/-- Restricted-eigenvalue conical condition number `λ_max(M) / inf_{K ∩ S^{n-1}} ⟪M z, z⟫`. -/
def conicalCondNumRE {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  lambdaMax M / conicalMinRayleigh M K

lemma conicalCondNumRE_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    conicalCondNumRE M K = lambdaMax M / conicalMinRayleigh M K := by
  rfl

/-- Uniform minimal conical singular value `inf_{x ∈ S} λ_min(M; T_{conv(S)}(x))`. -/
def unifMinSingVal {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf {conicalMinSingVal M (convexTangentCone (convexHull ℝ S) x) | x ∈ S}

lemma unifMinSingVal_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    unifMinSingVal M S =
      sInf {conicalMinSingVal M (convexTangentCone (convexHull ℝ S) x) | x ∈ S} := by
  rfl

/-- Uniform minimal conical Rayleigh quotient over `x ∈ S`. -/
def unifMinRayleigh {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf {conicalMinRayleigh M (convexTangentCone (convexHull ℝ S) x) | x ∈ S}

lemma unifMinRayleigh_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    unifMinRayleigh M S =
      sInf {conicalMinRayleigh M (convexTangentCone (convexHull ℝ S) x) | x ∈ S} := by
  rfl

/-- Set-valued Euclidean metric projection `P_S(z) = {x ∈ S | ‖x - z‖ = dist(z, S)}`. -/
def metricProj {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ S | ‖x - z‖ = Metric.infDist z S}

lemma metricProj_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) :
    metricProj S z = {x ∈ S | ‖x - z‖ = Metric.infDist z S} := by
  rfl

@[simp]
lemma mem_metricProj_iff {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (z x : EuclideanSpace ℝ (Fin n)) :
    x ∈ metricProj S z ↔ x ∈ S ∧ ‖x - z‖ = Metric.infDist z S := by
  rfl

/-- Weighted distance `d_Λ(z, S) = inf_{x ∈ S} ‖x - z‖_Λ`. -/
def weightedDist {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf ((fun x ↦ weightedNorm Λ (x - z)) '' S)

lemma weightedDist_def {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (z : EuclideanSpace ℝ (Fin n)) :
    weightedDist Λ S z = sInf ((fun x ↦ weightedNorm Λ (x - z)) '' S) := by
  rfl

/-- Weighted metric projection `P_S^Λ(z) = {x ∈ S | ‖x - z‖_Λ = d_Λ(z, S)}`. -/
def weightedProj {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (z : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ S | weightedNorm Λ (x - z) = weightedDist Λ S z}

lemma weightedProj_def {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (z : EuclideanSpace ℝ (Fin n)) :
    weightedProj Λ S z = {x ∈ S | weightedNorm Λ (x - z) = weightedDist Λ S z} := by
  rfl

@[simp]
lemma mem_weightedProj_iff {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (z x : EuclideanSpace ℝ (Fin n)) :
    x ∈ weightedProj Λ S z ↔ x ∈ S ∧ weightedNorm Λ (x - z) = weightedDist Λ S z := by
  rfl

/-- Set-valued zero-noise limit denoiser `D^0(z) = conv(P_S(z))`. -/
def limitDenoiser {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (metricProj S z)

lemma limitDenoiser_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) :
    limitDenoiser S z = convexHull ℝ (metricProj S z) := by
  rfl

/-- Weighted set-valued zero-noise limit denoiser `D^{0,Λ}(z) = conv(P_S^Λ(z))`. -/
def weightedLimitDenoiser {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (z : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (weightedProj Λ S z)

lemma weightedLimitDenoiser_def {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (z : EuclideanSpace ℝ (Fin n)) :
    weightedLimitDenoiser Λ S z = convexHull ℝ (weightedProj Λ S z) := by
  rfl

private def affineLayerNonzeroWeights {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) : ℕ :=
  Nat.card {p : Fin n × Fin m // L.weight p.1 p.2 ≠ 0} +
    Nat.card {i : Fin n // L.bias i ≠ 0}

private def annChainNonzeroWeights : {m n : ℕ} → NeuralNetwork.ANNChain m n → ℕ
  | _, _, .single L => affineLayerNonzeroWeights L
  | _, _, .cons head tail => affineLayerNonzeroWeights head + annChainNonzeroWeights tail

/-- Total number `W(Φ)` of nonzero weight and bias entries across all layers of `Φ`. -/
def nnNonzeroWeights (Φ : NeuralNetwork.ANN) : ℕ :=
  annChainNonzeroWeights Φ.chain

lemma nnNonzeroWeights_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    nnNonzeroWeights (NeuralNetwork.ANN.single L) =
      Nat.card {p : Fin n × Fin m // L.weight p.1 p.2 ≠ 0} +
        Nat.card {i : Fin n // L.bias i ≠ 0} := by
  rfl

private def affineLayerMaxWeightAbs {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) : ℝ :=
  max ((Finset.univ : Finset (Fin n × Fin m)).fold max 0 fun p ↦ |L.weight p.1 p.2|)
    ((Finset.univ : Finset (Fin n)).fold max 0 fun i ↦ |L.bias i|)

private def annChainMaxWeightAbs : {m n : ℕ} → NeuralNetwork.ANNChain m n → ℝ
  | _, _, .single L => affineLayerMaxWeightAbs L
  | _, _, .cons head tail => max (affineLayerMaxWeightAbs head) (annChainMaxWeightAbs tail)

/-- Maximum absolute value of all weight and bias entries across all layers of `Φ`. -/
def nnMaxWeightAbs (Φ : NeuralNetwork.ANN) : ℝ :=
  annChainMaxWeightAbs Φ.chain

lemma nnMaxWeightAbs_nonneg (Φ : NeuralNetwork.ANN) : 0 ≤ nnMaxWeightAbs Φ := by
  have hfold : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ), 0 ≤ s.fold max 0 f := by
    intro ι s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.fold_cons]
      exact le_max_of_le_right ih
  have hchain : ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n), 0 ≤ annChainMaxWeightAbs c := by
    intro m n c
    induction c with
    | single L => exact le_max_of_le_left (hfold _ _)
    | cons _ _ ih => exact le_max_of_le_right ih
  exact hchain Φ.chain

/-- Membership in the ReLU neural network feasible class `NN(W, L, β)` preserving `Q ⊆ ℝ^r`. -/
def InNNFeasibleSet (r W L : ℕ) (β : ℝ) (Q : Set (EuclideanSpace ℝ (Fin r)))
    (Φ : NeuralNetwork.ANN) : Prop :=
  ∃ (hin : Φ.inDim = r) (hout : Φ.outDim = r),
    nnNonzeroWeights Φ ≤ W ∧ Φ.length ≤ L ∧ nnMaxWeightAbs Φ ≤ β ∧
      ∀ x ∈ Q, Φ.realizeEuclidVec NeuralNetwork.relu hin hout x ∈ Q

@[simp]
lemma inNNFeasibleSet_iff (r W L : ℕ) (β : ℝ) (Q : Set (EuclideanSpace ℝ (Fin r)))
    (Φ : NeuralNetwork.ANN) :
    InNNFeasibleSet r W L β Q Φ ↔
      ∃ (hin : Φ.inDim = r) (hout : Φ.outDim = r),
        nnNonzeroWeights Φ ≤ W ∧ Φ.length ≤ L ∧ nnMaxWeightAbs Φ ≤ β ∧
          ∀ x ∈ Q, Φ.realizeEuclidVec NeuralNetwork.relu hin hout x ∈ Q := by
  rfl

/-- Core outer limit `limsup^∘ C_k` of a sequence of sets (Appendix A, Luc 2008). -/
def coreOuterLimit {n : ℕ} (C : ℕ → Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ (lam : ℕ → ℝ) (y : ℕ → EuclideanSpace ℝ (Fin n)),
    (∀ k, y k ∈ C k) ∧ Filter.Tendsto lam Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun k ↦ lam k • y k) Filter.atTop (nhds x)}

lemma coreOuterLimit_def {n : ℕ} (C : ℕ → Set (EuclideanSpace ℝ (Fin n))) :
    coreOuterLimit C =
      {x | ∃ (lam : ℕ → ℝ) (y : ℕ → EuclideanSpace ℝ (Fin n)),
        (∀ k, y k ∈ C k) ∧ Filter.Tendsto lam Filter.atTop Filter.atTop ∧
          Filter.Tendsto (fun k ↦ lam k • y k) Filter.atTop (nhds x)} := by
  rfl

@[simp]
lemma mem_coreOuterLimit_iff {n : ℕ} (C : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ coreOuterLimit C ↔
      ∃ (lam : ℕ → ℝ) (y : ℕ → EuclideanSpace ℝ (Fin n)),
        (∀ k, y k ∈ C k) ∧ Filter.Tendsto lam Filter.atTop Filter.atTop ∧
          Filter.Tendsto (fun k ↦ lam k • y k) Filter.atTop (nhds x) := by
  rfl

end ConesAndNN

end

end Papers.arxiv_2607_29525

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eviatar Bach, Ricardo Baptista, Enoch Luk,
   Andrew Stuart, "Learning Optimal Filters Using Variational Inference", arXiv:2406.18066 (v1),
   https://arxiv.org/abs/2406.18066. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.Lorenz96
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import PaperLib.Probability.Filtering.EnsembleFilter
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Dynamical Forecast Models, Covariance Localization and Shrinkage, and Ensemble Kalman Filtering

Formalization under standard Lean axioms of the forecast and observation model problems,
Gaussian distance localization, Ledoit–Wolf covariance shrinkage, and the ensemble square-root
Kalman filter (EnKF) with its empirical measure and permutation-invariance theory from
Eviatar Bach, Ricardo Baptista, Enoch Luk, and Andrew Stuart,
*Learning Optimal Filters Using Variational Inference* (`arXiv:2406.18066v1`).

## Main declarations

* **Stable linear model**: `symmetrizeMatrix`, `maxAbsEigenvalue`, `rescaledEigenvalue`,
  `stableLinearMatrix`, `stableLinearMatrix_eq_smul_symmetrizeMatrix`,
  `abs_eigenvalue_stableLinearMatrix_lt_one`, `abs_dotProduct_stableLinearMatrix_pow_le`,
  `processNoiseCov`, `posDef_processNoiseCov`.
* **Lorenz '96 & RK4**: `lorenz96RHS`, `cyclicShift`, `lorenz96RHS_cyclicShift`,
  `lorenz96RHS_const_eq_zero_iff`, `rk4Step`, `rk4Step_cyclicShift`,
  `rk4Step_lorenz96RHS_cyclicShift`, `iterate_rk4Step_lorenz96RHS_cyclicShift`,
  `contDiff_lorenz96RHS`, `differentiable_lorenz96RHS`, `contDiff_rk4Step_lorenz96RHS`,
  `differentiable_rk4Step_lorenz96RHS`.
* **Kuramoto–Sivashinsky**: `ksFlux`, `ksSpatialOp`, `ksEquationResidual`,
  `ksSpatialOp_eq_deriv_ksFlux`, `ksSpatialOp_comp_add_const`, `Function.Periodic.ksSpatialOp`,
  `ksSpatialOp_odd_reflection`.
* **Localization & Ledoit–Wolf shrinkage**: `localizationMatrix`, `ledoitWolfShrinkage`,
  `posDef_ledoitWolfShrinkage`, `det_ledoitWolfShrinkage_pos`, `isUnit_ledoitWolfShrinkage`,
  `le_dotProduct_ledoitWolfShrinkage`, `trace_ledoitWolfShrinkage`,
  `exists_mulVec_ensembleCovarianceMatrix_eq_zero`,
  `det_ensembleCovarianceMatrix_eq_zero_of_le_card`,
  `not_posDef_ensembleCovarianceMatrix_of_le_card`.
* **EnKF & Sakov–Bertino square-root update**: `enkfPropagateEnsemble`, `enkfForecastMean`,
  `enkfInflatedEnsemble`, `enkfLocalizedForecastCov`, `posSemidef_enkfLocalizedForecastCov`,
  `posDef_enkfLocalizedForecastCov`, `enkfKalmanGain`, `enkfAnalysisMean`, `enkfInnerFactor`,
  `enkfSqrtFactor`, `posDef_enkfInnerFactor`, `enkfSqrtFactor_sq`,
  `enkfSqrtFactor_mul_cov_mul_transpose`, `enkfAnalysisEnsemble`, `enkfStep`,
  `enkfEmpiricalMeasure`, `integral_enkfEmpiricalMeasure`, `ensembleMean_enkfStep`,
  `ensembleCovarianceMatrix_enkfAnalysisEnsemble_eq_kalmanMeasUpdateCov`,
  `enkfStep_comp_perm`, `enkfEmpiricalMeasure_enkfStep_comp_perm`.

## Source correspondence

* `ex_article.tex`:
  * Section 2.3 (`\label{ssec:samples}`, lines 294–310): empirical measures and permutation
    invariance (`enkfEmpiricalMeasure`, `integral_enkfEmpiricalMeasure`, `enkfStep_comp_perm`,
    `enkfEmpiricalMeasure_enkfStep_comp_perm`).
  * Section 3.2 (`\label{ssec:model}`, lines 378–399) & Section 3.4 (`\label{ssec:gain2}`,
    lines 476–504): stable linear model (`stableLinearMatrix`, `processNoiseCov`), Lorenz '96
    Eq. (3.1) and RK4 (`lorenz96RHS`, `rk4Step`, `differentiable_rk4Step_lorenz96RHS`), and
    Kuramoto–Sivashinsky Eq. (3.2) (`ksSpatialOp`).
  * Section 3.5 (`\label{ssec:I&L}`, lines 514–526): Gaussian localization `localizationMatrix`
    with canonical `Matrix.hadamard`, sample covariance rank deficiency for $N \le D$
    (`not_posDef_ensembleCovarianceMatrix_of_le_card`,
    `det_ensembleCovarianceMatrix_eq_zero_of_le_card`), and Ledoit–Wolf shrinkage
    `ledoitWolfShrinkage`.
  * Appendix A.3 (`\label{sec:enkf}`, Eqs. (A.6a)–(A.6g), (A.7), lines 660–679): seven-stage
    EnKF `enkfStep`, canonical `CFC.sqrt` factor `enkfSqrtFactor`, and `enkfEmpiricalMeasure`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2406_18066

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

/-! ### Forecast and observation model problems: stable linear model construction -/
section StableLinearModel
variable {ι : Type*}

/-- Matrix symmetrization $W' = \frac{1}{2}(W + W^\top)$. -/
noncomputable def symmetrizeMatrix (W : Matrix ι ι ℝ) : Matrix ι ι ℝ := (2⁻¹ : ℝ) • (W + Wᵀ)
/-- Definitional unfolding of `symmetrizeMatrix W`. -/
lemma symmetrizeMatrix_def (W : Matrix ι ι ℝ) :
    symmetrizeMatrix W = (2⁻¹ : ℝ) • (W + Wᵀ) := by rfl
/-- Entry `(i, j)` of `symmetrizeMatrix W`. -/
@[simp, grind =] lemma symmetrizeMatrix_apply (W : Matrix ι ι ℝ) (i j : ι) :
    symmetrizeMatrix W i j = (2⁻¹ : ℝ) * (W i j + W j i) := by rfl
/-- The symmetrized matrix `symmetrizeMatrix W` is symmetric for every matrix $W$. -/
theorem isSymm_symmetrizeMatrix (W : Matrix ι ι ℝ) : (symmetrizeMatrix W).IsSymm := by
  ext i j; simp [symmetrizeMatrix_apply, add_comm]
/-- The symmetrized matrix `symmetrizeMatrix W` is Hermitian. -/
theorem isHermitian_symmetrizeMatrix (W : Matrix ι ι ℝ) : (symmetrizeMatrix W).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmetrizeMatrix W)
/-- A symmetric matrix is a fixed point of `symmetrizeMatrix`. -/
theorem symmetrizeMatrix_eq_self {W : Matrix ι ι ℝ} (hW : W.IsSymm) :
    symmetrizeMatrix W = W := by
  rw [symmetrizeMatrix_def, hW.eq, ← two_smul ℝ W, smul_smul]; norm_num
/-- Idempotence of matrix symmetrization. -/
@[simp] theorem symmetrizeMatrix_idem (W : Matrix ι ι ℝ) :
    symmetrizeMatrix (symmetrizeMatrix W) = symmetrizeMatrix W :=
  symmetrizeMatrix_eq_self (isSymm_symmetrizeMatrix W)
/-- Matrix symmetrization is invariant under transposition. -/
@[simp] theorem symmetrizeMatrix_transpose (W : Matrix ι ι ℝ) :
    symmetrizeMatrix Wᵀ = symmetrizeMatrix W := by
  ext i j; simp [symmetrizeMatrix_apply, add_comm]

/-- Spectral stability rescaling $\mu \mapsto \mu / (\lambda_{\max} + \delta)$. -/
noncomputable def rescaledEigenvalue (lamMax δ μ : ℝ) : ℝ := μ / (lamMax + δ)
/-- Definitional unfolding of `rescaledEigenvalue lamMax δ`. -/
lemma rescaledEigenvalue_def (lamMax δ : ℝ) :
    rescaledEigenvalue lamMax δ = fun μ ↦ μ / (lamMax + δ) := by rfl
/-- Pointwise evaluation of `rescaledEigenvalue lamMax δ μ`. -/
@[simp, grind =] lemma rescaledEigenvalue_apply (lamMax δ μ : ℝ) :
    rescaledEigenvalue lamMax δ μ = μ / (lamMax + δ) := by rfl
/-- Modulus bound $|\mu / (\lambda_{\max} + \delta)| \le \lambda_{\max} / (\lambda_{\max} + \delta)$
when $|\mu| \le \lambda_{\max}$, $\lambda_{\max} \ge 0$, and $\delta > 0$. -/
theorem abs_rescaledEigenvalue_le {lamMax δ μ : ℝ} (hμ : |μ| ≤ lamMax) (hlam : 0 ≤ lamMax)
    (hδ : 0 < δ) : |rescaledEigenvalue lamMax δ μ| ≤ lamMax / (lamMax + δ) := by
  have hden : 0 < lamMax + δ := by linarith
  rw [rescaledEigenvalue_apply, abs_div, abs_of_pos hden]
  exact div_le_div_of_nonneg_right hμ hden.le
/-- Strict spectral stability bound $|\mathrm{rescaledEigenvalue}\;\lambda_{\max}\;\delta\;\mu| < 1$
when $|\mu| \le \lambda_{\max}$, $\lambda_{\max} \ge 0$, and $\delta > 0$. -/
theorem abs_rescaledEigenvalue_lt_one {lamMax δ μ : ℝ} (hμ : |μ| ≤ lamMax) (hlam : 0 ≤ lamMax)
    (hδ : 0 < δ) : |rescaledEigenvalue lamMax δ μ| < 1 := by
  have hden : 0 < lamMax + δ := by linarith
  exact (abs_rescaledEigenvalue_le hμ hlam hδ).trans_lt ((div_lt_one hden).mpr (by linarith))
/-- Specialization of `abs_rescaledEigenvalue_lt_one` to $\delta = 1/10$. -/
theorem abs_rescaledEigenvalue_one_tenth_lt_one {lamMax μ : ℝ} (hμ : |μ| ≤ lamMax)
    (hlam : 0 ≤ lamMax) : |rescaledEigenvalue lamMax (1 / 10 : ℝ) μ| < 1 :=
  abs_rescaledEigenvalue_lt_one hμ hlam (by norm_num)
/-- Geometric power bound $|(\mathrm{rescaledEigenvalue}\;\lambda_{\max}\;\delta\;\mu)^k| \le
(\lambda_{\max} / (\lambda_{\max} + \delta))^k$ for all $k \in \mathbb{N}$. -/
theorem abs_rescaledEigenvalue_pow_le {lamMax δ μ : ℝ} (hμ : |μ| ≤ lamMax) (hlam : 0 ≤ lamMax)
    (hδ : 0 < δ) (k : ℕ) :
    |(rescaledEigenvalue lamMax δ μ) ^ k| ≤ (lamMax / (lamMax + δ)) ^ k := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_rescaledEigenvalue_le hμ hlam hδ) k

/-- Maximum eigenvalue modulus $\lambda_{\max} = \max_i |\mu_i(W')|$ of
$W' = \frac{1}{2}(W + W^\top)$, equal to $0$ on an empty index type. -/
noncomputable def maxAbsEigenvalue [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) : ℝ :=
  ((Finset.univ.sup fun i : ι ↦
    Real.toNNReal |(isHermitian_symmetrizeMatrix W).eigenvalues i| : ℝ≥0) : ℝ)
/-- Definitional unfolding of `maxAbsEigenvalue W`. -/
lemma maxAbsEigenvalue_def [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) :
    maxAbsEigenvalue W =
      ((Finset.univ.sup fun i : ι ↦
        Real.toNNReal |(isHermitian_symmetrizeMatrix W).eigenvalues i| : ℝ≥0) : ℝ) := by rfl
/-- Nonnegativity $0 \le \lambda_{\max}$ of the maximum eigenvalue modulus. -/
theorem maxAbsEigenvalue_nonneg [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) :
    0 ≤ maxAbsEigenvalue W := NNReal.coe_nonneg _
/-- Every eigenvalue $\mu_i$ of $W'$ satisfies $|\mu_i| \le \lambda_{\max}$. -/
theorem abs_eigenvalues_le_maxAbsEigenvalue [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ)
    (i : ι) : |(isHermitian_symmetrizeMatrix W).eigenvalues i| ≤ maxAbsEigenvalue W := by
  have hle :
      Real.toNNReal |(isHermitian_symmetrizeMatrix W).eigenvalues i| ≤
        Finset.univ.sup fun j : ι ↦
          Real.toNNReal |(isHermitian_symmetrizeMatrix W).eigenvalues j| :=
    Finset.le_sup
      (f := fun j : ι ↦ Real.toNNReal |(isHermitian_symmetrizeMatrix W).eigenvalues j|)
      (Finset.mem_univ i)
  simpa [maxAbsEigenvalue_def, Real.coe_toNNReal _ (abs_nonneg _)] using NNReal.coe_le_coe.mpr hle

/-- Stable linear forecast matrix $A = U\,\mathrm{diag}(\mu_i / (\lambda_{\max} + \delta))\,U^\top$
reconstituted from the spectral decomposition of $W' = \frac{1}{2}(W + W^\top)$. -/
noncomputable def stableLinearMatrix [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (δ : ℝ) : Matrix ι ι ℝ :=
  let hW' := isHermitian_symmetrizeMatrix W
  (hW'.eigenvectorUnitary : Matrix ι ι ℝ) *
    Matrix.diagonal (fun i ↦ rescaledEigenvalue (maxAbsEigenvalue W) δ (hW'.eigenvalues i)) *
    (hW'.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ
/-- Definitional unfolding of `stableLinearMatrix W δ`. -/
lemma stableLinearMatrix_def [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) (δ : ℝ) :
    stableLinearMatrix W δ =
      let hW' := isHermitian_symmetrizeMatrix W
      (hW'.eigenvectorUnitary : Matrix ι ι ℝ) *
        Matrix.diagonal (fun i ↦ rescaledEigenvalue (maxAbsEigenvalue W) δ (hW'.eigenvalues i)) *
        (hW'.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by rfl
/-- Entry `(i, j)` of `stableLinearMatrix W δ`. -/
@[simp, grind =] lemma stableLinearMatrix_apply [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (δ : ℝ) (i j : ι) :
    stableLinearMatrix W δ i j =
      ((let hW' := isHermitian_symmetrizeMatrix W
        (hW'.eigenvectorUnitary : Matrix ι ι ℝ) *
          Matrix.diagonal
            (fun k ↦ rescaledEigenvalue (maxAbsEigenvalue W) δ (hW'.eigenvalues k)) *
          (hW'.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ)) i j := by rfl
/-- Symmetry of `stableLinearMatrix W δ`. -/
theorem isSymm_stableLinearMatrix [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) (δ : ℝ) :
    (stableLinearMatrix W δ).IsSymm := by
  rw [stableLinearMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
/-- Hermiticity of `stableLinearMatrix W δ`. -/
theorem isHermitian_stableLinearMatrix [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) (δ : ℝ) :
    (stableLinearMatrix W δ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_stableLinearMatrix W δ)

private lemma eigenvectorUnitary_mul_transpose [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℝ) * (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_mul_star_self hA.eigenvectorUnitary
private lemma eigenvectorUnitary_transpose_mul [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * (hA.eigenvectorUnitary : Matrix ι ι ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self hA.eigenvectorUnitary

/-- By `Matrix.IsHermitian.spectral_theorem`, reconstituting $W'$ from its rescaled eigenvalues
yields exact scalar rescaling $A = (\lambda_{\max} + \delta)^{-1} W'$. -/
theorem stableLinearMatrix_eq_smul_symmetrizeMatrix [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (δ : ℝ) :
    stableLinearMatrix W δ = (maxAbsEigenvalue W + δ)⁻¹ • symmetrizeMatrix W := by
  set hW' := isHermitian_symmetrizeMatrix W
  have hspec : symmetrizeMatrix W =
      (hW'.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal hW'.eigenvalues *
        (hW'.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hW'.spectral_theorem
  have hdiag :
      Matrix.diagonal (fun i ↦ rescaledEigenvalue (maxAbsEigenvalue W) δ (hW'.eigenvalues i)) =
        (maxAbsEigenvalue W + δ)⁻¹ • Matrix.diagonal hW'.eigenvalues := by
    ext i j
    by_cases h : i = j
    · subst h; simp [rescaledEigenvalue_apply, div_eq_inv_mul]
    · simp [Matrix.diagonal_apply_ne _ h]
  rw [stableLinearMatrix_def]
  dsimp only
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, ← hspec]

/-- Spectral power formula $A^k = U\,\mathrm{diag}((\mu_i / (\lambda_{\max} + \delta))^k)\,U^\top$.
-/
theorem stableLinearMatrix_pow [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) (δ : ℝ) (k : ℕ) :
    (stableLinearMatrix W δ) ^ k =
      let hW' := isHermitian_symmetrizeMatrix W
      (hW'.eigenvectorUnitary : Matrix ι ι ℝ) *
        Matrix.diagonal
          (fun i ↦ (rescaledEigenvalue (maxAbsEigenvalue W) δ (hW'.eigenvalues i)) ^ k) *
        (hW'.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  set hW' := isHermitian_symmetrizeMatrix W
  set U : Matrix ι ι ℝ := (hW'.eigenvectorUnitary : Matrix ι ι ℝ)
  set r : ι → ℝ := fun i ↦ rescaledEigenvalue (maxAbsEigenvalue W) δ (hW'.eigenvalues i)
  have hU : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose hW'
  have hUtU : Uᵀ * U = 1 := eigenvectorUnitary_transpose_mul hW'
  induction k with
  | zero => simpa [Matrix.diagonal_one] using hU.symm
  | succ k ih =>
    rw [pow_succ, ih, stableLinearMatrix_def]
    calc
      U * Matrix.diagonal (fun i ↦ r i ^ k) * Uᵀ * (U * Matrix.diagonal r * Uᵀ)
        = U * Matrix.diagonal (fun i ↦ r i ^ k) * (Uᵀ * U) * Matrix.diagonal r * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ r i ^ k) * Matrix.diagonal r) * Uᵀ := by
          rw [hUtU, Matrix.mul_one, Matrix.mul_assoc U]
      _ = U * Matrix.diagonal (fun i ↦ r i ^ (k + 1)) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]; rfl

/-- Geometric quadratic-form decay bound
$|\langle x, A^k x \rangle| \le (\lambda_{\max} / (\lambda_{\max} + \delta))^k \langle x, x \rangle$
for all $k \in \mathbb{N}$ and $\delta > 0$. -/
theorem abs_dotProduct_stableLinearMatrix_pow_le [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ)
    {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (x : ι → ℝ) :
    |dotProduct x (((stableLinearMatrix W δ) ^ k).mulVec x)| ≤
      (maxAbsEigenvalue W / (maxAbsEigenvalue W + δ)) ^ k * dotProduct x x := by
  set hW' := isHermitian_symmetrizeMatrix W
  set U : Matrix ι ι ℝ := (hW'.eigenvectorUnitary : Matrix ι ι ℝ)
  set r : ι → ℝ := fun i ↦ rescaledEigenvalue (maxAbsEigenvalue W) δ (hW'.eigenvalues i)
  have hU : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose hW'
  rw [stableLinearMatrix_pow W δ k]
  set y : ι → ℝ := Uᵀ.mulVec x
  have hyy : dotProduct y y = dotProduct x x := by
    calc
      dotProduct (Uᵀ.mulVec x) (Uᵀ.mulVec x)
        = dotProduct x ((U * Uᵀ).mulVec x) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.transpose_transpose, dotProduct_comm]
      _ = dotProduct x x := by rw [hU, Matrix.one_mulVec]
  have hquad : dotProduct x ((U * Matrix.diagonal (fun i ↦ r i ^ k) * Uᵀ).mulVec x) =
      ∑ i : ι, r i ^ k * (y i * y i) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
    simp [y, dotProduct, Matrix.mulVec_diagonal, mul_left_comm]
  rw [hquad, ← hyy]
  calc
    |∑ i : ι, r i ^ k * (y i * y i)|
      ≤ ∑ i : ι, |r i ^ k * (y i * y i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, |r i ^ k| * (y i * y i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (mul_self_nonneg (y i))]
    _ ≤ ∑ i : ι, (maxAbsEigenvalue W / (maxAbsEigenvalue W + δ)) ^ k * (y i * y i) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (abs_rescaledEigenvalue_pow_le (abs_eigenvalues_le_maxAbsEigenvalue W i)
            (maxAbsEigenvalue_nonneg W) hδ k) (mul_self_nonneg (y i))
    _ = (maxAbsEigenvalue W / (maxAbsEigenvalue W + δ)) ^ k * dotProduct y y := by
        rw [← Finset.mul_sum, dotProduct]

/-- Strict Rayleigh quotient contraction $|\langle x, A x \rangle| < \langle x, x \rangle$ for
every nonzero $x$ and $\delta > 0$. -/
theorem abs_dotProduct_stableLinearMatrix_lt [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ)
    {δ : ℝ} (hδ : 0 < δ) {x : ι → ℝ} (hx : x ≠ 0) :
    |dotProduct x ((stableLinearMatrix W δ).mulVec x)| < dotProduct x x := by
  have hle := abs_dotProduct_stableLinearMatrix_pow_le W hδ 1 x
  rw [pow_one, pow_one] at hle
  have hratio : maxAbsEigenvalue W / (maxAbsEigenvalue W + δ) < 1 :=
    (div_lt_one (by linarith [maxAbsEigenvalue_nonneg W])).mpr (by linarith)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hxx : 0 < dotProduct x x := lt_of_lt_of_le (mul_self_pos.mpr hi₀)
    (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (x i)) (Finset.mem_univ i₀))
  calc
    |dotProduct x ((stableLinearMatrix W δ).mulVec x)|
      ≤ (maxAbsEigenvalue W / (maxAbsEigenvalue W + δ)) * dotProduct x x := hle
    _ < 1 * dotProduct x x := mul_lt_mul_of_pos_right hratio hxx
    _ = dotProduct x x := one_mul _

/-- Every rescaled eigenvalue of $W'$ lies strictly inside $(-1, 1)$ whenever $\delta > 0$. -/
theorem abs_rescaled_eigenvalue_stableLinearMatrix_lt_one [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) {δ : ℝ} (hδ : 0 < δ) (i : ι) :
    |rescaledEigenvalue (maxAbsEigenvalue W) δ
      ((isHermitian_symmetrizeMatrix W).eigenvalues i)| < 1 :=
  abs_rescaledEigenvalue_lt_one (abs_eigenvalues_le_maxAbsEigenvalue W i)
    (maxAbsEigenvalue_nonneg W) hδ

/-- Every eigenvalue of `stableLinearMatrix W δ` lies strictly inside $(-1, 1)$
whenever $\delta > 0$. -/
theorem abs_eigenvalue_stableLinearMatrix_lt_one [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) {δ : ℝ} (hδ : 0 < δ) (i : ι) :
    |(isHermitian_stableLinearMatrix W δ).eigenvalues i| < 1 := by
  set hA := isHermitian_stableLinearMatrix W δ
  set v : ι → ℝ := ⇑(hA.eigenvectorBasis i)
  have hv_ne : v ≠ 0 := by
    intro h0
    have hnorm := hA.eigenvectorBasis.orthonormal.1 i
    have hzero : hA.eigenvectorBasis i = 0 := by ext j; exact congr_fun h0 j
    rw [hzero, norm_zero] at hnorm; norm_num at hnorm
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_ne
  have hvv : 0 < dotProduct v v := lt_of_lt_of_le (mul_self_pos.mpr hj)
    (Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (v k)) (Finset.mem_univ j))
  have hlt := abs_dotProduct_stableLinearMatrix_lt W hδ hv_ne
  rw [hA.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos hvv] at hlt
  exact (mul_lt_iff_lt_one_left hvv).mp hlt

/-- Specialization of `abs_eigenvalue_stableLinearMatrix_lt_one` to $\delta = 1/10$. -/
theorem abs_eigenvalue_stableLinearMatrix_one_tenth_lt_one [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (i : ι) :
    |(isHermitian_stableLinearMatrix W (1 / 10 : ℝ)).eigenvalues i| < 1 :=
  abs_eigenvalue_stableLinearMatrix_lt_one W (by norm_num) i

/-- Process noise covariance matrix $\Sigma = Q Q^\top + \gamma I$. -/
noncomputable def processNoiseCov [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (γ : ℝ) : Matrix ι ι ℝ := Q * Qᵀ + γ • 1
/-- Definitional unfolding of `processNoiseCov Q γ`. -/
lemma processNoiseCov_def [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) (γ : ℝ) :
    processNoiseCov Q γ = Q * Qᵀ + γ • 1 := by rfl
/-- Entry `(i, j)` of `processNoiseCov Q γ`. -/
@[simp, grind =] lemma processNoiseCov_apply [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (γ : ℝ) (i j : ι) :
    processNoiseCov Q γ i j = (Q * Qᵀ) i j + γ * (1 : Matrix ι ι ℝ) i j := by rfl
/-- Symmetry of `processNoiseCov Q γ`. -/
theorem isSymm_processNoiseCov [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) (γ : ℝ) :
    (processNoiseCov Q γ).IsSymm := by
  rw [processNoiseCov_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one]
/-- Strict positive definiteness of $\Sigma = Q Q^\top + \gamma I$ for $\gamma > 0$. -/
theorem posDef_processNoiseCov [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) {γ : ℝ}
    (hγ : 0 < γ) : (processNoiseCov Q γ).PosDef := by
  rw [processNoiseCov_def]
  have hQQ : (Q * Qᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose Q
  exact (Matrix.PosDef.one.smul hγ).posSemidef_add hQQ
/-- Strict positive definiteness of $\Sigma = Q Q^\top + \frac{1}{10} I$. -/
theorem posDef_processNoiseCov_one_tenth [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) :
    (processNoiseCov Q (1 / 10 : ℝ)).PosDef := posDef_processNoiseCov Q (by norm_num)

end StableLinearModel

/-! ### Lorenz '96 atmospheric model, cyclic shift isotropy, and fourth-order Runge–Kutta -/
section Lorenz96Model
open PaperLib

/-- Lorenz '96 vector field $\frac{dx_i}{dt} = -x_{i-1}(x_{i-2} + x_{i+1}) - x_i + F$ on
`ZMod D`. -/
def lorenz96RHS {D : ℕ} (F : ℝ) (x : ZMod D → ℝ) (i : ZMod D) : ℝ :=
  -x (i - 1) * (x (i - 2) + x (i + 1)) - x i + F
/-- Definitional unfolding of `lorenz96RHS F`. -/
lemma lorenz96RHS_def {D : ℕ} (F : ℝ) :
    lorenz96RHS F = fun (x : ZMod D → ℝ) (i : ZMod D) ↦
      -x (i - 1) * (x (i - 2) + x (i + 1)) - x i + F := by rfl
/-- Coordinate `i` of `lorenz96RHS F x`. -/
@[simp, grind =] lemma lorenz96RHS_apply {D : ℕ} (F : ℝ) (x : ZMod D → ℝ) (i : ZMod D) :
    lorenz96RHS F x i = -x (i - 1) * (x (i - 2) + x (i + 1)) - x i + F := by rfl

/-- Cyclic spatial translation operator $(S_k x)_i = x_{i + k}$ on `ZMod D → ℝ`. -/
def cyclicShift {D : ℕ} (k : ZMod D) (x : ZMod D → ℝ) (i : ZMod D) : ℝ := x (i + k)
/-- Definitional unfolding of `cyclicShift k`. -/
lemma cyclicShift_def {D : ℕ} (k : ZMod D) :
    cyclicShift k = fun (x : ZMod D → ℝ) (i : ZMod D) ↦ x (i + k) := by rfl
/-- Coordinate `i` of `cyclicShift k x`. -/
@[simp, grind =] lemma cyclicShift_apply {D : ℕ} (k : ZMod D) (x : ZMod D → ℝ) (i : ZMod D) :
    cyclicShift k x i = x (i + k) := by rfl
/-- Shifting by $0 \in \mathrm{ZMod}\;D$ is the identity operator. -/
@[simp] theorem cyclicShift_zero {D : ℕ} (x : ZMod D → ℝ) : cyclicShift 0 x = x := by
  ext i; simp [cyclicShift_apply]
/-- Composition of cyclic shifts adds their translation offsets in `ZMod D`. -/
theorem cyclicShift_comp {D : ℕ} (j k : ZMod D) (x : ZMod D → ℝ) :
    cyclicShift j (cyclicShift k x) = cyclicShift (j + k) x := by
  ext i; simp [cyclicShift_apply, add_assoc]
/-- Additivity of `cyclicShift k` with respect to vector addition. -/
@[simp] theorem cyclicShift_add {D : ℕ} (k : ZMod D) (x y : ZMod D → ℝ) :
    cyclicShift k (x + y) = cyclicShift k x + cyclicShift k y := by rfl
/-- Homogeneity of `cyclicShift k` with respect to scalar multiplication. -/
@[simp] theorem cyclicShift_smul {D : ℕ} (k : ZMod D) (c : ℝ) (x : ZMod D → ℝ) :
    cyclicShift k (c • x) = c • cyclicShift k x := by rfl

/-- Cyclic shift equivariance (spatial isotropy) of `lorenz96RHS F`. -/
theorem lorenz96RHS_cyclicShift {D : ℕ} (F : ℝ) (k : ZMod D) (x : ZMod D → ℝ) :
    lorenz96RHS F (cyclicShift k x) = cyclicShift k (lorenz96RHS F x) := by
  ext i
  simp only [lorenz96RHS_apply, cyclicShift_apply]
  have h1 : i - 1 + k = i + k - 1 := by ring
  have h2 : i - 2 + k = i + k - 2 := by ring
  have h3 : i + 1 + k = i + k + 1 := by ring
  rw [h1, h2, h3]
/-- Evaluation of `lorenz96RHS F` on a spatially uniform state $x_i = c$. -/
theorem lorenz96RHS_const {D : ℕ} (F c : ℝ) (i : ZMod D) :
    lorenz96RHS F (fun _ : ZMod D ↦ c) i = -2 * c ^ 2 - c + F := by
  simp only [lorenz96RHS_apply]; ring
/-- A uniform profile $x_i = c$ is a Lorenz '96 equilibrium iff $-2 c^2 - c + F = 0$. -/
theorem lorenz96RHS_const_eq_zero_iff {D : ℕ} (F c : ℝ) :
    lorenz96RHS F (fun _ : ZMod D ↦ c) = 0 ↔ -2 * c ^ 2 - c + F = 0 := by
  constructor
  · intro h
    have h0 := congr_fun h (0 : ZMod D)
    rw [lorenz96RHS_const, Pi.zero_apply] at h0
    exact h0
  · intro hc; ext i; rw [lorenz96RHS_const, Pi.zero_apply, hc]

/-- Classical fourth-order Runge–Kutta (RK4) one-step integrator with step size `dt`. -/
@[expose] noncomputable def rk4Step {α : Type*} (dt : ℝ) (f : (α → ℝ) → (α → ℝ))
    (x : α → ℝ) : α → ℝ :=
  _root_.rk4Step (fun _ ↦ f) dt 0 x
/-- Definitional unfolding of `rk4Step dt f`. -/
lemma rk4Step_def {α : Type*} (dt : ℝ) (f : (α → ℝ) → (α → ℝ)) :
    rk4Step dt f = fun x ↦
      let k1 := f x
      let k2 := f (x + (dt / 2) • k1)
      let k3 := f (x + (dt / 2) • k2)
      let k4 := f (x + dt • k3)
      x + (dt / 6) • (k1 + (2 : ℝ) • k2 + (2 : ℝ) • k3 + k4) := by
  funext x
  exact _root_.rk4Step_eq_add_div_six_smul (fun _ ↦ f) dt 0 x
/-- Pointwise evaluation of `rk4Step dt f x i`. -/
@[simp, grind =] lemma rk4Step_apply {α : Type*} (dt : ℝ) (f : (α → ℝ) → (α → ℝ))
    (x : α → ℝ) (i : α) :
    rk4Step dt f x i = x i + (dt / 6) * (f x i + 2 * f (x + (dt / 2) • f x) i +
      2 * f (x + (dt / 2) • f (x + (dt / 2) • f x)) i +
      f (x + dt • f (x + (dt / 2) • f (x + (dt / 2) • f x))) i) := by
  rw [rk4Step_def]
  rfl
/-- At $\Delta t = 0$, the RK4 one-step update is the identity map. -/
@[simp] theorem rk4Step_zero {α : Type*} (f : (α → ℝ) → (α → ℝ)) (x : α → ℝ) :
    rk4Step 0 f x = x :=
  _root_.rk4Step_zero (fun _ ↦ f) 0 x
/-- Any vector field `f` commuting with `cyclicShift k` induces a shift-equivariant RK4 step. -/
theorem rk4Step_cyclicShift {D : ℕ} (dt : ℝ) {f : (ZMod D → ℝ) → (ZMod D → ℝ)} (k : ZMod D)
    (hf : ∀ x, f (cyclicShift k x) = cyclicShift k (f x)) (x : ZMod D → ℝ) :
    rk4Step dt f (cyclicShift k x) = cyclicShift k (rk4Step dt f x) := by
  rw [rk4Step_def]
  dsimp only
  have hk1 : f (cyclicShift k x) = cyclicShift k (f x) := hf x
  have hk2 : f (cyclicShift k x + (dt / 2) • f (cyclicShift k x)) =
      cyclicShift k (f (x + (dt / 2) • f x)) := by
    rw [hk1, ← cyclicShift_smul, ← cyclicShift_add, hf]
  have hk3 : f (cyclicShift k x +
      (dt / 2) • f (cyclicShift k x + (dt / 2) • f (cyclicShift k x))) =
      cyclicShift k (f (x + (dt / 2) • f (x + (dt / 2) • f x))) := by
    rw [hk2, ← cyclicShift_smul, ← cyclicShift_add, hf]
  have hk4 : f (cyclicShift k x +
      dt • f (cyclicShift k x +
        (dt / 2) • f (cyclicShift k x + (dt / 2) • f (cyclicShift k x)))) =
      cyclicShift k (f (x + dt • f (x + (dt / 2) • f (x + (dt / 2) • f x)))) := by
    rw [hk3, ← cyclicShift_smul, ← cyclicShift_add, hf]
  rw [hk4, hk3, hk2, hk1]
  simp only [← cyclicShift_smul, ← cyclicShift_add]
/-- Cyclic shift equivariance of the RK4-discretized Lorenz '96 forecast operator. -/
theorem rk4Step_lorenz96RHS_cyclicShift {D : ℕ} (dt F : ℝ) (k : ZMod D) (x : ZMod D → ℝ) :
    rk4Step dt (lorenz96RHS F) (cyclicShift k x) =
      cyclicShift k (rk4Step dt (lorenz96RHS F) x) :=
  rk4Step_cyclicShift dt k (lorenz96RHS_cyclicShift F k) x
/-- Iterated multi-step RK4 Lorenz '96 flow commutes with `cyclicShift k`. -/
theorem iterate_rk4Step_lorenz96RHS_cyclicShift {D : ℕ} (dt F : ℝ) (k : ZMod D) (m : ℕ)
    (x : ZMod D → ℝ) :
    (rk4Step dt (lorenz96RHS F))^[m] (cyclicShift k x) =
      cyclicShift k ((rk4Step dt (lorenz96RHS F))^[m] x) :=
  Function.Commute.iterate_left (rk4Step_lorenz96RHS_cyclicShift dt F k) m x

/-- Comparison between Eq. (3.1) of `ex_article.tex`,
$-x_{i-1}(x_{i-2} + x_{i+1}) - x_i + F$, and the standard Lorenz '96 vector field
`Dynamics.lorenz96Vec F x i = (x (i + 1) - x (i - 2)) * x (i - 1) - x i + F`. -/
theorem lorenz96RHS_eq_lorenz96Vec_sub {D : ℕ} (F : ℝ) (x : ZMod D → ℝ) (i : ZMod D) :
    lorenz96RHS F x i = Dynamics.lorenz96Vec F x i - 2 * x (i - 1) * x (i + 1) := by
  simp only [lorenz96RHS_apply, Dynamics.lorenz96Vec_def, Dynamics.lorenz96Advection_def]
  ring

/-- Bridge from `rk4Step` to the canonical `PaperLib` autonomous RK4 operator `_root_.rk4Step`.
-/
theorem rk4Step_eq_root_rk4Step {α : Type*} (dt : ℝ) (f : (α → ℝ) → (α → ℝ)) (x : α → ℝ) :
    rk4Step dt f x = _root_.rk4Step (fun _ ↦ f) dt 0 x := rfl

/-- Smoothness of `lorenz96RHS F` of arbitrary order $m \in \mathbb{N} \cup \{\infty, \omega\}$
(`WithTop ℕ∞`) on `ZMod D → ℝ` for `[NeZero D]`. -/
theorem contDiff_lorenz96RHS {D : ℕ} [NeZero D] (F : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (lorenz96RHS (D := D) F) := by
  rw [contDiff_pi]; intro i
  have hp : ∀ j : ZMod D, ContDiff ℝ m (fun y : ZMod D → ℝ ↦ y j) :=
    fun j ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod D ↦ ℝ) j).contDiff
  simpa [lorenz96RHS_def] using
    (((hp (i - 1)).neg.mul ((hp (i - 2)).add (hp (i + 1)))).sub (hp i)).add contDiff_const

/-- Global Fréchet differentiability of `lorenz96RHS F` on `ZMod D → ℝ` for `[NeZero D]`. -/
theorem differentiable_lorenz96RHS {D : ℕ} [NeZero D] (F : ℝ) :
    Differentiable ℝ (lorenz96RHS (D := D) F) :=
  (contDiff_lorenz96RHS (m := (⊤ : ℕ∞)) F).differentiable (by simp)

/-- Smoothness of `rk4Step dt f` of arbitrary order `m : WithTop ℕ∞` on `α → ℝ` whenever `f` is
`ContDiff ℝ m` and `α` is finite. -/
theorem contDiff_rk4Step {α : Type*} [Fintype α] {dt : ℝ} {f : (α → ℝ) → (α → ℝ)}
    {m : WithTop ℕ∞} (hf : ContDiff ℝ m f) : ContDiff ℝ m (rk4Step dt f) := by
  have hk2 : ContDiff ℝ m (fun x ↦ f (x + (dt / 2) • f x)) :=
    hf.comp (contDiff_id.add (hf.const_smul (dt / 2)))
  have hk3 : ContDiff ℝ m (fun x ↦ f (x + (dt / 2) • f (x + (dt / 2) • f x))) :=
    hf.comp (contDiff_id.add (hk2.const_smul (dt / 2)))
  have hk4 : ContDiff ℝ m
      (fun x ↦ f (x + dt • f (x + (dt / 2) • f (x + (dt / 2) • f x)))) :=
    hf.comp (contDiff_id.add (hk3.const_smul dt))
  rw [rk4Step_def]
  exact contDiff_id.add
    ((((hf.add (hk2.const_smul (2 : ℝ))).add (hk3.const_smul (2 : ℝ))).add hk4).const_smul
      (dt / 6))

/-- Smoothness of the RK4-discretized Lorenz '96 forecast operator `rk4Step dt (lorenz96RHS F)`
of arbitrary order $m \in \mathbb{N} \cup \{\infty, \omega\}$ on `ZMod D → ℝ` for `[NeZero D]`. -/
theorem contDiff_rk4Step_lorenz96RHS {D : ℕ} [NeZero D] (dt F : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (rk4Step dt (lorenz96RHS (D := D) F)) :=
  contDiff_rk4Step (contDiff_lorenz96RHS (D := D) F)

/-- Global Fréchet differentiability of the RK4-discretized Lorenz '96 forecast operator
`rk4Step dt (lorenz96RHS F)` on `ZMod D → ℝ` for `[NeZero D]`, justifying the tangent
Jacobian $J_j = D\Psi(m_j)$ in Section 3.4. -/
theorem differentiable_rk4Step_lorenz96RHS {D : ℕ} [NeZero D] (dt F : ℝ) :
    Differentiable ℝ (rk4Step dt (lorenz96RHS (D := D) F)) :=
  (contDiff_rk4Step_lorenz96RHS (D := D) (m := (⊤ : ℕ∞)) dt F).differentiable (by simp)

end Lorenz96Model

/-! ### Kuramoto–Sivashinsky PDE operator, conservation flux, and spatial symmetries -/
section KuramotoSivashinskyModel

/-- Nonlinear spatial flux $J(u, u_x, u_{xxx}) = u_{xxx} + u_x + \frac{1}{2} u^2$. -/
noncomputable def ksFlux (u ux uxxx : ℝ) : ℝ := uxxx + ux + (2⁻¹ : ℝ) * u ^ 2
/-- Definitional unfolding of `ksFlux`. -/
lemma ksFlux_def : ksFlux = fun u ux uxxx : ℝ ↦ uxxx + ux + (2⁻¹ : ℝ) * u ^ 2 := by rfl
/-- Evaluation of `ksFlux u ux uxxx`. -/
@[simp, grind =] lemma ksFlux_apply (u ux uxxx : ℝ) :
    ksFlux u ux uxxx = uxxx + ux + (2⁻¹ : ℝ) * u ^ 2 := by rfl

/-- Spatial Kuramoto–Sivashinsky operator $\mathcal{L}_{\mathrm{KS}}(u) = u_{xxxx} + u_{xx} +
u u_x$. -/
noncomputable def ksSpatialOp (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv^[4] u x + deriv^[2] u x + u x * deriv u x
/-- Definitional unfolding of `ksSpatialOp u`. -/
lemma ksSpatialOp_def (u : ℝ → ℝ) :
    ksSpatialOp u = fun x ↦ deriv^[4] u x + deriv^[2] u x + u x * deriv u x := by rfl
/-- Pointwise evaluation of `ksSpatialOp u x`. -/
@[simp, grind =] lemma ksSpatialOp_apply (u : ℝ → ℝ) (x : ℝ) :
    ksSpatialOp u x = deriv^[4] u x + deriv^[2] u x + u x * deriv u x := by rfl

/-- Space-time Kuramoto–Sivashinsky PDE residual $u_t + u_{xxxx} + u_{xx} + u u_x$. -/
noncomputable def ksEquationResidual (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ u s x) t + ksSpatialOp (u t) x
/-- Definitional unfolding of `ksEquationResidual u`. -/
lemma ksEquationResidual_def (u : ℝ → ℝ → ℝ) :
    ksEquationResidual u = fun t x ↦ deriv (fun s ↦ u s x) t + ksSpatialOp (u t) x := by rfl
/-- Pointwise evaluation of `ksEquationResidual u t x`. -/
@[simp, grind =] lemma ksEquationResidual_apply (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    ksEquationResidual u t x = deriv (fun s ↦ u s x) t + ksSpatialOp (u t) x := by rfl
/-- The constant zero profile has vanishing Kuramoto–Sivashinsky spatial operator. -/
theorem ksSpatialOp_zero (x : ℝ) : ksSpatialOp (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := by
  change deriv (deriv (deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))))) x +
    deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) x + 0 * deriv (fun _ : ℝ ↦ (0 : ℝ)) x = 0
  simp [deriv_const']
/-- Any spatially constant profile $u(x) = c$ is a stationary solution of `ksSpatialOp`. -/
theorem ksSpatialOp_const (c x : ℝ) : ksSpatialOp (fun _ : ℝ ↦ c) x = 0 := by
  have h1 : deriv (fun _ : ℝ ↦ c) = fun _ : ℝ ↦ (0 : ℝ) := deriv_const' c
  change deriv (deriv (deriv (deriv (fun _ : ℝ ↦ c)))) x +
    deriv (deriv (fun _ : ℝ ↦ c)) x + c * deriv (fun _ : ℝ ↦ c) x = 0
  simp [h1]
/-- Conservative divergence form $\mathcal{L}_{\mathrm{KS}}(u) = \partial_x J(u, u_x, u_{xxx})$. -/
theorem ksSpatialOp_eq_deriv_ksFlux {u : ℝ → ℝ} {x : ℝ}
    (hu0 : DifferentiableAt ℝ u x) (hu1 : DifferentiableAt ℝ (deriv u) x)
    (hu3 : DifferentiableAt ℝ (deriv^[3] u) x) :
    ksSpatialOp u x = deriv (fun y ↦ ksFlux (u y) (deriv u y) (deriv^[3] u y)) x := by
  have hpow : HasDerivAt (fun y ↦ (2⁻¹ : ℝ) * (u y) ^ 2) (u x * deriv u x) x := by
    convert (hu0.hasDerivAt.pow 2).const_mul (2⁻¹ : ℝ) using 1; ring
  have hsum : HasDerivAt (fun y ↦ ksFlux (u y) (deriv u y) (deriv^[3] u y))
      (deriv (deriv^[3] u) x + deriv (deriv u) x + u x * deriv u x) x :=
    (hu3.hasDerivAt.add hu1.hasDerivAt).add hpow
  rw [hsum.deriv, ksSpatialOp_apply]; rfl

private lemma iterate_deriv_comp_add_const (k : ℕ) (u : ℝ → ℝ) (a : ℝ) :
    deriv^[k] (fun y ↦ u (y + a)) = fun x ↦ deriv^[k] u (x + a) := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    have hd : deriv (fun y ↦ u (y + a)) = fun y ↦ deriv u (y + a) :=
      funext fun y ↦ deriv_comp_add_const u a y
    rw [Function.iterate_succ, Function.comp_apply, hd, ih (deriv u)]; rfl
/-- Spatial translation equivariance of `ksSpatialOp`. -/
theorem ksSpatialOp_comp_add_const (u : ℝ → ℝ) (a x : ℝ) :
    ksSpatialOp (fun y ↦ u (y + a)) x = ksSpatialOp u (x + a) := by
  simp only [ksSpatialOp_apply, iterate_deriv_comp_add_const, deriv_comp_add_const]
/-- Periodicity preservation on $\mathbb{S}_L$: if $u$ is $L$-periodic, so is `ksSpatialOp u`. -/
theorem Function.Periodic.ksSpatialOp {u : ℝ → ℝ} {L : ℝ} (hu : Function.Periodic u L) :
    Function.Periodic (ksSpatialOp u) L := fun x ↦ by
  rw [← ksSpatialOp_comp_add_const, show (fun y ↦ u (y + L)) = u from funext hu]

private lemma deriv_even_reflection (u : ℝ → ℝ) :
    deriv (fun y ↦ u (-y)) = fun x ↦ -deriv u (-x) := by
  ext x
  by_cases hu : DifferentiableAt ℝ u (-x)
  · have h := (hu.hasDerivAt.comp x (hasDerivAt_neg' x)).deriv
    dsimp only [Function.comp_def] at h; linarith
  · have hcomp : ¬ DifferentiableAt ℝ (fun y ↦ u (-y)) x :=
      fun h ↦ hu (differentiableAt_comp_neg.mp h)
    rw [deriv_zero_of_not_differentiableAt hcomp, deriv_zero_of_not_differentiableAt hu, neg_zero]
private lemma deriv_odd_reflection (u : ℝ → ℝ) :
    deriv (fun y ↦ -u (-y)) = fun x ↦ deriv u (-x) := by
  ext x; rw [deriv.fun_neg, congr_fun (deriv_even_reflection u) x, neg_neg]
/-- Odd-reflection equivariance $\mathcal{L}_{\mathrm{KS}}(-u(-\cdot))(x) =
-\mathcal{L}_{\mathrm{KS}}(u)(-x)$. -/
theorem ksSpatialOp_odd_reflection (u : ℝ → ℝ) (x : ℝ) :
    ksSpatialOp (fun y ↦ -u (-y)) x = -ksSpatialOp u (-x) := by
  have hd1 : deriv (fun y ↦ -u (-y)) = fun y ↦ deriv u (-y) := deriv_odd_reflection u
  have hd2 : deriv^[2] (fun y ↦ -u (-y)) = fun y ↦ -deriv^[2] u (-y) := by
    change deriv (deriv (fun y ↦ -u (-y))) = _; rw [hd1, deriv_even_reflection (deriv u)]; rfl
  have hd3 : deriv^[3] (fun y ↦ -u (-y)) = fun y ↦ deriv^[3] u (-y) := by
    change deriv (deriv^[2] (fun y ↦ -u (-y))) = _
    rw [hd2, deriv_odd_reflection (deriv^[2] u)]; rfl
  have hd4 : deriv^[4] (fun y ↦ -u (-y)) = fun y ↦ -deriv^[4] u (-y) := by
    change deriv (deriv^[3] (fun y ↦ -u (-y))) = _
    rw [hd3, deriv_even_reflection (deriv^[3] u)]; rfl
  simp only [ksSpatialOp_apply, hd1, hd2, hd4]; ring

end KuramotoSivashinskyModel

/-! ### Gaussian distance localization and Ledoit–Wolf covariance shrinkage -/
section LocalizationAndShrinkage
variable {ι : Type*}

/-- Gaussian distance localization matrix $(L)_{ik} = \exp(-D_{ik}^2 / \ell)$. -/
noncomputable def localizationMatrix (dist : ι → ι → ℝ) (ℓ : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i k ↦ Real.exp (-(dist i k) ^ 2 / ℓ)
/-- Definitional unfolding of `localizationMatrix dist ℓ`. -/
lemma localizationMatrix_def (dist : ι → ι → ℝ) (ℓ : ℝ) :
    localizationMatrix dist ℓ = Matrix.of fun i k ↦ Real.exp (-(dist i k) ^ 2 / ℓ) := by rfl
/-- Entry `(i, k)` of `localizationMatrix dist ℓ`. -/
@[simp, grind =] lemma localizationMatrix_apply (dist : ι → ι → ℝ) (ℓ : ℝ) (i k : ι) :
    localizationMatrix dist ℓ i k = Real.exp (-(dist i k) ^ 2 / ℓ) := by rfl
/-- Symmetry of `localizationMatrix dist ℓ` whenever `dist` is symmetric. -/
theorem isSymm_localizationMatrix {dist : ι → ι → ℝ} (hdist : ∀ i k, dist i k = dist k i)
    (ℓ : ℝ) : (localizationMatrix dist ℓ).IsSymm := by
  ext i k; simp [localizationMatrix_apply, hdist i k]
/-- Unit diagonal $(L)_{ii} = 1$ when $D_{ii} = 0$. -/
theorem localizationMatrix_diag_eq_one {dist : ι → ι → ℝ} (hdiag : ∀ i, dist i i = 0)
    (ℓ : ℝ) (i : ι) : localizationMatrix dist ℓ i i = 1 := by
  simp [localizationMatrix_apply, hdiag i]
/-- Strict entrywise positivity $0 < (L)_{ik}$. -/
theorem localizationMatrix_pos (dist : ι → ι → ℝ) (ℓ : ℝ) (i k : ι) :
    0 < localizationMatrix dist ℓ i k := Real.exp_pos _
/-- Entrywise damping bound $(L)_{ik} \le 1$ for $\ell > 0$. -/
theorem localizationMatrix_le_one (dist : ι → ι → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (i k : ι) :
    localizationMatrix dist ℓ i k ≤ 1 := by
  rw [localizationMatrix_apply, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg (dist i k))) hℓ.le

/-- Ledoit–Wolf covariance shrinkage $C \mapsto (1 - \gamma) C + \gamma I$. -/
noncomputable def ledoitWolfShrinkage [DecidableEq ι] (γ : ℝ) (C : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 - γ) • C + γ • 1
/-- Definitional unfolding of `ledoitWolfShrinkage γ C`. -/
lemma ledoitWolfShrinkage_def [DecidableEq ι] (γ : ℝ) (C : Matrix ι ι ℝ) :
    ledoitWolfShrinkage γ C = (1 - γ) • C + γ • 1 := by rfl
/-- Entry `(i, j)` of `ledoitWolfShrinkage γ C`. -/
@[simp, grind =] lemma ledoitWolfShrinkage_apply [DecidableEq ι] (γ : ℝ) (C : Matrix ι ι ℝ)
    (i j : ι) :
    ledoitWolfShrinkage γ C i j = (1 - γ) * C i j + γ * (1 : Matrix ι ι ℝ) i j := by rfl
/-- At $\gamma = 0$, `ledoitWolfShrinkage 0 C` equals $C$. -/
@[simp] theorem ledoitWolfShrinkage_zero [DecidableEq ι] (C : Matrix ι ι ℝ) :
    ledoitWolfShrinkage 0 C = C := by simp [ledoitWolfShrinkage_def]
/-- At $\gamma = 1$, `ledoitWolfShrinkage 1 C` equals $I$. -/
@[simp] theorem ledoitWolfShrinkage_one [DecidableEq ι] (C : Matrix ι ι ℝ) :
    ledoitWolfShrinkage 1 C = 1 := by simp [ledoitWolfShrinkage_def]
/-- Ledoit–Wolf shrinkage preserves matrix symmetry. -/
theorem isSymm_ledoitWolfShrinkage [DecidableEq ι] (γ : ℝ) {C : Matrix ι ι ℝ} (hC : C.IsSymm) :
    (ledoitWolfShrinkage γ C).IsSymm := by
  rw [ledoitWolfShrinkage_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_one, hC.eq]
/-- Rank-deficiency regularization: `(1 - γ) C + γ I` is strictly positive definite for any
positive semidefinite $C$ and $\gamma \in (0, 1]$. -/
theorem posDef_ledoitWolfShrinkage [DecidableEq ι] {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    (ledoitWolfShrinkage γ C).PosDef := by
  rw [ledoitWolfShrinkage_def]
  exact (Matrix.PosDef.one.smul hγ0).posSemidef_add (hC.smul (sub_nonneg.mpr hγ1))
/-- Strict positivity of $\det((1 - \gamma) C + \gamma I)$ for $C \succeq 0$ and $\gamma \in (0,1]$.
-/
theorem det_ledoitWolfShrinkage_pos [Fintype ι] [DecidableEq ι] {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    0 < (ledoitWolfShrinkage γ C).det := (posDef_ledoitWolfShrinkage hγ0 hγ1 hC).det_pos
/-- Invertibility of `ledoitWolfShrinkage γ C` for $C \succeq 0$ and $\gamma \in (0, 1]$. -/
theorem isUnit_ledoitWolfShrinkage [Fintype ι] [DecidableEq ι] {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    IsUnit (ledoitWolfShrinkage γ C) := (posDef_ledoitWolfShrinkage hγ0 hγ1 hC).isUnit
/-- Uniform quadratic lower bound $\gamma \langle x, x \rangle \le
\langle x, ((1 - \gamma) C + \gamma I) x \rangle$ for $C \succeq 0$ and $\gamma \le 1$. -/
theorem le_dotProduct_ledoitWolfShrinkage [Fintype ι] [DecidableEq ι] {γ : ℝ} (hγ1 : γ ≤ 1)
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (x : ι → ℝ) :
    γ * dotProduct x x ≤ dotProduct x ((ledoitWolfShrinkage γ C).mulVec x) := by
  rw [ledoitWolfShrinkage_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hCx : 0 ≤ dotProduct x (C.mulVec x) := by simpa using hC.dotProduct_mulVec_nonneg x
  have h1 : 0 ≤ (1 - γ) * dotProduct x (C.mulVec x) := mul_nonneg (sub_nonneg.mpr hγ1) hCx
  linarith
/-- Trace formula
$\mathrm{tr}((1 - \gamma) C + \gamma I) = (1 - \gamma)\,\mathrm{tr}(C) + \gamma d$. -/
theorem trace_ledoitWolfShrinkage [Fintype ι] [DecidableEq ι] (γ : ℝ) (C : Matrix ι ι ℝ) :
    (ledoitWolfShrinkage γ C).trace = (1 - γ) * C.trace + γ * (Fintype.card ι : ℝ) := by
  rw [ledoitWolfShrinkage_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, smul_eq_mul, smul_eq_mul]
/-- For any ensemble of size $N \ge 2$ and $\gamma \in (0, 1]$, the Ledoit–Wolf shrunk sample
covariance is strictly positive definite. -/
theorem posDef_ledoitWolfShrinkage_ensembleCovarianceMatrix [Finite ι] [DecidableEq ι] {N : ℕ}
    (hN : 2 ≤ N) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (E : Fin N → ι → ℝ) :
    (ledoitWolfShrinkage γ (ProbabilityTheory.ensembleCovarianceMatrix E)).PosDef :=
  posDef_ledoitWolfShrinkage hγ0 hγ1 (ProbabilityTheory.posSemidef_ensembleCovarianceMatrix hN E)
/-- Benchmark $\gamma = 1/10$ specialization of
`posDef_ledoitWolfShrinkage_ensembleCovarianceMatrix`. -/
theorem posDef_ledoitWolfShrinkage_one_tenth_ensembleCovarianceMatrix [Finite ι] [DecidableEq ι]
    {N : ℕ} (hN : 2 ≤ N) (E : Fin N → ι → ℝ) :
    (ledoitWolfShrinkage (1 / 10 : ℝ) (ProbabilityTheory.ensembleCovarianceMatrix E)).PosDef :=
  posDef_ledoitWolfShrinkage_ensembleCovarianceMatrix hN (by norm_num) (by norm_num) E
/-- For an ensemble of size $N \ge 2$ with $N \le \mathrm{card}(\iota)$, the Bessel-corrected
sample covariance matrix admits a nontrivial null vector $x \ne 0$ with $P(E) x = 0$. -/
theorem exists_mulVec_ensembleCovarianceMatrix_eq_zero [Fintype ι] {N : ℕ}
    (hN : 2 ≤ N) (hND : N ≤ Fintype.card ι) (E : Fin N → ι → ℝ) :
    ∃ x : ι → ℝ, x ≠ 0 ∧ (ProbabilityTheory.ensembleCovarianceMatrix E).mulVec x = 0 := by
  classical
  let A : Matrix ι (Fin N) ℝ := ProbabilityTheory.ensembleAnomalyMatrix E
  let σ : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
    ∑ n : Fin N, LinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) n
  have hσ_surj : Function.Surjective σ := by
    intro c
    refine ⟨fun _ ↦ c / (N : ℝ), ?_⟩
    simp only [σ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ c (Nat.cast_ne_zero.mpr (by omega))
  have hσ_ker : Module.finrank ℝ (LinearMap.ker σ) = N - 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker σ
    rw [LinearMap.range_eq_top.mpr hσ_surj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at hrk
    omega
  let T : (ι → ℝ) →ₗ[ℝ] (Fin N → ℝ) := Aᵀ.mulVecLin
  have hT_le : LinearMap.range T ≤ LinearMap.ker σ := by
    rintro v ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    simp only [σ, T, LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
    have hsum : ∑ n : Fin N, (A.vecMul x) n = ∑ i : ι, x i * ∑ n : Fin N, A i n := by
      simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    have hzero : ∀ i : ι, ∑ n : Fin N, A i n = 0 :=
      fun i ↦ ProbabilityTheory.sum_ensembleAnomalyMatrix_eq_zero (by omega) E i
    rw [hsum]
    simp only [hzero, mul_zero, Finset.sum_const_zero]
  have hT_rk : Module.finrank ℝ (LinearMap.range T) ≤ N - 1 :=
    (Submodule.finrank_mono hT_le).trans_eq hσ_ker
  have hT_ker : 0 < Module.finrank ℝ (LinearMap.ker T) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker T
    rw [Module.finrank_pi] at hrk
    omega
  have : Nontrivial (LinearMap.ker T) := Module.finrank_pos_iff.mp hT_ker
  obtain ⟨⟨x, hx_ker⟩, hx_ne⟩ := exists_ne (0 : LinearMap.ker T)
  have hx0 : x ≠ 0 := fun h ↦ hx_ne (Subtype.ext h)
  have hTx : Aᵀ.mulVec x = 0 := LinearMap.mem_ker.mp hx_ker
  refine ⟨x, hx0, ?_⟩
  rw [ProbabilityTheory.ensembleCovarianceMatrix_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  change ((N : ℝ) - 1)⁻¹ • (A.mulVec (Aᵀ.mulVec x)) = 0
  rw [hTx, Matrix.mulVec_zero, smul_zero]
/-- Rank-deficiency determinant vanishing: for any ensemble of size $N \ge 2$ with
$N \le \mathrm{card}(\iota)$ (in particular whenever $N < \mathrm{card}(\iota)$),
$\det P(E) = 0$. -/
theorem det_ensembleCovarianceMatrix_eq_zero_of_le_card [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 2 ≤ N) (hND : N ≤ Fintype.card ι) (E : Fin N → ι → ℝ) :
    (ProbabilityTheory.ensembleCovarianceMatrix E).det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mp
    (exists_mulVec_ensembleCovarianceMatrix_eq_zero hN hND E)
/-- Rank deficiency of sample covariance matrices: for any ensemble of size $N \ge 2$ with
$N \le \mathrm{card}(\iota)$ (in particular whenever $N < \mathrm{card}(\iota)$), the sample
covariance matrix $P(E)$ fails to be positive definite, preventing direct use of the Gaussian
KL divergence formula without Ledoit–Wolf shrinkage or localization. -/
theorem not_posDef_ensembleCovarianceMatrix_of_le_card [Fintype ι] {N : ℕ}
    (hN : 2 ≤ N) (hND : N ≤ Fintype.card ι) (E : Fin N → ι → ℝ) :
    ¬ (ProbabilityTheory.ensembleCovarianceMatrix E).PosDef := by
  intro hPos
  obtain ⟨x, hx, hMx⟩ := exists_mulVec_ensembleCovarianceMatrix_eq_zero hN hND E
  have hlt := hPos.dotProduct_mulVec_pos hx
  rw [hMx, dotProduct_zero] at hlt
  exact lt_irrefl 0 hlt
/-- Strict-inequality specialization ($N < \mathrm{card}(\iota)$) of
`not_posDef_ensembleCovarianceMatrix_of_le_card`. -/
theorem not_posDef_ensembleCovarianceMatrix_of_lt_card [Fintype ι] {N : ℕ}
    (hN : 2 ≤ N) (hND : N < Fintype.card ι) (E : Fin N → ι → ℝ) :
    ¬ (ProbabilityTheory.ensembleCovarianceMatrix E).PosDef :=
  not_posDef_ensembleCovarianceMatrix_of_le_card hN hND.le E
/-- Strict-inequality specialization ($N < \mathrm{card}(\iota)$) of
`det_ensembleCovarianceMatrix_eq_zero_of_le_card`. -/
theorem det_ensembleCovarianceMatrix_eq_zero_of_lt_card [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 2 ≤ N) (hND : N < Fintype.card ι) (E : Fin N → ι → ℝ) :
    (ProbabilityTheory.ensembleCovarianceMatrix E).det = 0 :=
  det_ensembleCovarianceMatrix_eq_zero_of_le_card hN hND.le E

end LocalizationAndShrinkage

/-! ### Ensemble Square-Root Kalman Filter (EnKF) equations and structural properties -/
section EnsembleKalmanFilter
variable {N : ℕ} {ι κ : Type*}

/-- EnKF forecast propagation $\widetilde{E}_{j+1}^{(n)} = \Psi(E_j^{(n)})$. -/
def enkfPropagateEnsemble (Ψ : (ι → ℝ) → (ι → ℝ)) (E : Fin N → ι → ℝ) (n : Fin N) : ι → ℝ :=
  Ψ (E n)
/-- Definitional unfolding of `enkfPropagateEnsemble Ψ E`. -/
lemma enkfPropagateEnsemble_def (Ψ : (ι → ℝ) → (ι → ℝ)) (E : Fin N → ι → ℝ) :
    enkfPropagateEnsemble Ψ E = fun n ↦ Ψ (E n) := by rfl
/-- Member `n` of `enkfPropagateEnsemble Ψ E`. -/
@[simp, grind =] lemma enkfPropagateEnsemble_apply (Ψ : (ι → ℝ) → (ι → ℝ))
    (E : Fin N → ι → ℝ) (n : Fin N) : enkfPropagateEnsemble Ψ E n = Ψ (E n) := by rfl

/-- EnKF forecast mean $\widehat{m}_{j+1} = \frac{1}{N} \sum_{n=1}^N \widetilde{E}_{j+1}^{(n)}$. -/
noncomputable def enkfForecastMean (E_tilde : Fin N → ι → ℝ) : ι → ℝ :=
  ProbabilityTheory.ensembleMean E_tilde
/-- Definitional unfolding of `enkfForecastMean E_tilde`. -/
lemma enkfForecastMean_def (E_tilde : Fin N → ι → ℝ) :
    enkfForecastMean E_tilde = ProbabilityTheory.ensembleMean E_tilde := by rfl
/-- Coordinate `i` of `enkfForecastMean E_tilde`. -/
@[simp, grind =] lemma enkfForecastMean_apply (E_tilde : Fin N → ι → ℝ) (i : ι) :
    enkfForecastMean E_tilde i = (N : ℝ)⁻¹ * ∑ n : Fin N, E_tilde n i := by rfl

/-- EnKF multiplicative forecast inflation
$\widehat{E}_{j+1} = \lambda(\widetilde{E}_{j+1} - \widehat{m}_{j+1}\mathbf{1}^\top) +
\widehat{m}_{j+1}\mathbf{1}^\top$. -/
noncomputable def enkfInflatedEnsemble (lam : ℝ) (E_tilde : Fin N → ι → ℝ) : Fin N → ι → ℝ :=
  ProbabilityTheory.inflateEnsemble lam E_tilde
/-- Definitional unfolding of `enkfInflatedEnsemble lam E_tilde`. -/
lemma enkfInflatedEnsemble_def (lam : ℝ) (E_tilde : Fin N → ι → ℝ) :
    enkfInflatedEnsemble lam E_tilde = ProbabilityTheory.inflateEnsemble lam E_tilde := by rfl
/-- Pointwise evaluation of `enkfInflatedEnsemble lam E_tilde n i`. -/
@[simp, grind =] lemma enkfInflatedEnsemble_apply (lam : ℝ) (E_tilde : Fin N → ι → ℝ)
    (n : Fin N) (i : ι) :
    enkfInflatedEnsemble lam E_tilde n i =
      ProbabilityTheory.ensembleMean E_tilde i +
        lam * (E_tilde n i - ProbabilityTheory.ensembleMean E_tilde i) := by rfl

/-- EnKF localized forecast covariance $\widehat{C}_{j+1} = L \odot P(\widehat{E}_{j+1}) + \Sigma$
using Mathlib's canonical Hadamard product `Matrix.hadamard`. -/
noncomputable def enkfLocalizedForecastCov (L SigmaCov : Matrix ι ι ℝ) (E_hat : Fin N → ι → ℝ) :
    Matrix ι ι ℝ :=
  Matrix.hadamard L (ProbabilityTheory.ensembleCovarianceMatrix E_hat) + SigmaCov
/-- Definitional unfolding of `enkfLocalizedForecastCov L SigmaCov E_hat`. -/
lemma enkfLocalizedForecastCov_def (L SigmaCov : Matrix ι ι ℝ) (E_hat : Fin N → ι → ℝ) :
    enkfLocalizedForecastCov L SigmaCov E_hat =
      Matrix.hadamard L (ProbabilityTheory.ensembleCovarianceMatrix E_hat) + SigmaCov := by rfl
/-- Entry `(i, k)` of `enkfLocalizedForecastCov L SigmaCov E_hat`. -/
@[simp, grind =] lemma enkfLocalizedForecastCov_apply (L SigmaCov : Matrix ι ι ℝ)
    (E_hat : Fin N → ι → ℝ) (i k : ι) :
    enkfLocalizedForecastCov L SigmaCov E_hat i k =
      L i k * ProbabilityTheory.ensembleCovarianceMatrix E_hat i k + SigmaCov i k := by rfl
/-- Symmetry of `enkfLocalizedForecastCov` when $L$ and $\Sigma$ are symmetric. -/
theorem isSymm_enkfLocalizedForecastCov {L SigmaCov : Matrix ι ι ℝ} (hL : L.IsSymm)
    (hSigma : SigmaCov.IsSymm) (E_hat : Fin N → ι → ℝ) :
    (enkfLocalizedForecastCov L SigmaCov E_hat).IsSymm := by
  ext i k
  rw [Matrix.transpose_apply, enkfLocalizedForecastCov_apply, enkfLocalizedForecastCov_apply,
    hL.apply, hSigma.apply, (ProbabilityTheory.isSymm_ensembleCovarianceMatrix E_hat).apply]
/-- With $L_{ik} = 1$ and $\Sigma = 0$, `enkfLocalizedForecastCov` equals the sample covariance. -/
@[simp] theorem enkfLocalizedForecastCov_ones_zero (E_hat : Fin N → ι → ℝ) :
    enkfLocalizedForecastCov (Matrix.of fun _ _ ↦ (1 : ℝ)) 0 E_hat =
      ProbabilityTheory.ensembleCovarianceMatrix E_hat := by
  ext i k; simp [enkfLocalizedForecastCov_apply]
/-- By the Schur product theorem (`Matrix.PosSemidef.hadamard`), `enkfLocalizedForecastCov` is
positive semidefinite when $N \ge 2$, $L \succeq 0$, and $\Sigma \succeq 0$. -/
theorem posSemidef_enkfLocalizedForecastCov [Finite ι] (hN : 2 ≤ N)
    {L SigmaCov : Matrix ι ι ℝ} (hL : L.PosSemidef) (hSigma : SigmaCov.PosSemidef)
    (E_hat : Fin N → ι → ℝ) :
    (enkfLocalizedForecastCov L SigmaCov E_hat).PosSemidef := by
  have := Fintype.ofFinite ι
  rw [enkfLocalizedForecastCov_def]
  exact (hL.hadamard (ProbabilityTheory.posSemidef_ensembleCovarianceMatrix hN E_hat)).add hSigma
/-- By the Schur product theorem, `enkfLocalizedForecastCov` is strictly positive definite when
$N \ge 2$, $L \succeq 0$, and $\Sigma \succ 0$. -/
theorem posDef_enkfLocalizedForecastCov [Finite ι] (hN : 2 ≤ N)
    {L SigmaCov : Matrix ι ι ℝ} (hL : L.PosSemidef) (hSigma : SigmaCov.PosDef)
    (E_hat : Fin N → ι → ℝ) :
    (enkfLocalizedForecastCov L SigmaCov E_hat).PosDef := by
  have := Fintype.ofFinite ι
  rw [enkfLocalizedForecastCov_def]
  exact hSigma.posSemidef_add
    (hL.hadamard (ProbabilityTheory.posSemidef_ensembleCovarianceMatrix hN E_hat))

/-- EnKF Kalman gain
$K_{j+1} = \widehat{C}_{j+1} H^\top (H \widehat{C}_{j+1} H^\top + \Gamma)^{-1}$. -/
noncomputable def enkfKalmanGain [Fintype ι] [Fintype κ] [DecidableEq κ]
    (H : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) (CHat : Matrix ι ι ℝ) : Matrix ι κ ℝ :=
  ProbabilityTheory.kalmanFilterGain H Γ CHat
/-- Definitional unfolding of `enkfKalmanGain H Γ CHat`. -/
lemma enkfKalmanGain_def [Fintype ι] [Fintype κ] [DecidableEq κ]
    (H : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) (CHat : Matrix ι ι ℝ) :
    enkfKalmanGain H Γ CHat = ProbabilityTheory.kalmanFilterGain H Γ CHat := by rfl
/-- Entry `(i, k)` of `enkfKalmanGain H Γ CHat`. -/
@[simp, grind =] lemma enkfKalmanGain_apply [Fintype ι] [Fintype κ] [DecidableEq κ]
    (H : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) (CHat : Matrix ι ι ℝ) (i : ι) (k : κ) :
    enkfKalmanGain H Γ CHat i k = (CHat * Hᵀ * (H * CHat * Hᵀ + Γ)⁻¹) i k := by rfl

/-- EnKF analysis mean update $m_{j+1} = \widehat{m}_{j+1} + K_{j+1}(y^\dagger_{j+1} -
H \widehat{m}_{j+1})$. -/
def enkfAnalysisMean [Fintype ι] [Fintype κ] (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ)
    (mHat : ι → ℝ) (y : κ → ℝ) : ι → ℝ := mHat + K.mulVec (y - H.mulVec mHat)
/-- Definitional unfolding of `enkfAnalysisMean H K mHat y`. -/
lemma enkfAnalysisMean_def [Fintype ι] [Fintype κ] (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ)
    (mHat : ι → ℝ) (y : κ → ℝ) :
    enkfAnalysisMean H K mHat y = mHat + K.mulVec (y - H.mulVec mHat) := by rfl
/-- Coordinate `i` of `enkfAnalysisMean H K mHat y`. -/
@[simp, grind =] lemma enkfAnalysisMean_apply [Fintype ι] [Fintype κ] (H : Matrix κ ι ℝ)
    (K : Matrix ι κ ℝ) (mHat : ι → ℝ) (y : κ → ℝ) (i : ι) :
    enkfAnalysisMean H K mHat y i = mHat i + K.mulVec (y - H.mulVec mHat) i := by rfl

/-- Symmetric inner factor
$B = I - \widehat{C}^{1/2} H^\top (H \widehat{C} H^\top + \Gamma)^{-1} H \widehat{C}^{1/2}$
in the Sakov–Bertino square-root factorization of $I - K H$. -/
noncomputable def enkfInnerFactor [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (H : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) (CHat : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  1 - CFC.sqrt CHat * Hᵀ * (H * CHat * Hᵀ + Γ)⁻¹ * H * CFC.sqrt CHat
/-- Definitional unfolding of `enkfInnerFactor H Γ CHat`. -/
lemma enkfInnerFactor_def [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (H : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) (CHat : Matrix ι ι ℝ) :
    enkfInnerFactor H Γ CHat =
      1 - CFC.sqrt CHat * Hᵀ * (H * CHat * Hᵀ + Γ)⁻¹ * H * CFC.sqrt CHat := by rfl
/-- Entry `(i, j)` of `enkfInnerFactor H Γ CHat`. -/
@[simp, grind =] lemma enkfInnerFactor_apply [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (H : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) (CHat : Matrix ι ι ℝ) (i j : ι) :
    enkfInnerFactor H Γ CHat i j =
      ((1 : Matrix ι ι ℝ) - CFC.sqrt CHat * Hᵀ * (H * CHat * Hᵀ + Γ)⁻¹ * H * CFC.sqrt CHat) i j :=
  by rfl

/-- Canonical Sakov–Bertino square-root matrix
$(I - K H)^{1/2} = \widehat{C}^{1/2} B^{1/2} \widehat{C}^{-1/2}$ constructed via `CFC.sqrt`. -/
noncomputable def enkfSqrtFactor [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (H : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) (CHat : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  CFC.sqrt CHat * CFC.sqrt (enkfInnerFactor H Γ CHat) * (CFC.sqrt CHat)⁻¹
/-- Definitional unfolding of `enkfSqrtFactor H Γ CHat`. -/
lemma enkfSqrtFactor_def [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (H : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) (CHat : Matrix ι ι ℝ) :
    enkfSqrtFactor H Γ CHat =
      CFC.sqrt CHat * CFC.sqrt (enkfInnerFactor H Γ CHat) * (CFC.sqrt CHat)⁻¹ := by rfl
/-- Entry `(i, j)` of `enkfSqrtFactor H Γ CHat`. -/
@[simp, grind =] lemma enkfSqrtFactor_apply [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (H : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) (CHat : Matrix ι ι ℝ) (i j : ι) :
    enkfSqrtFactor H Γ CHat i j =
      (CFC.sqrt CHat * CFC.sqrt (enkfInnerFactor H Γ CHat) * (CFC.sqrt CHat)⁻¹) i j := by rfl

private lemma cfcSqrt_transpose [Fintype ι]
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint]
    (A : Matrix ι ι ℝ) : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  classical
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian.eq]
private lemma cfcSqrt_mul_inv [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A))
private lemma cfcSqrt_inv_mul [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A))

private lemma sqrt_mul_enkfInnerFactor_mul_sqrt [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (H : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) {CHat : Matrix ι ι ℝ}
    (hC : CHat.PosSemidef) :
    CFC.sqrt CHat * enkfInnerFactor H Γ CHat * CFC.sqrt CHat =
      ProbabilityTheory.kalmanMeasUpdateCov H Γ CHat := by
  have hS : CFC.sqrt CHat * CFC.sqrt CHat = CHat := CFC.sqrt_mul_sqrt_self CHat hC.nonneg
  rw [enkfInnerFactor_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    ProbabilityTheory.kalmanMeasUpdateCov_eq_sub, ProbabilityTheory.kalmanFilterGain_def]
  have hterm :
      CFC.sqrt CHat * (CFC.sqrt CHat * Hᵀ * (H * CHat * Hᵀ + Γ)⁻¹ * H * CFC.sqrt CHat) *
          CFC.sqrt CHat = CHat * Hᵀ * (H * CHat * Hᵀ + Γ)⁻¹ * H * CHat := by
    calc
      CFC.sqrt CHat * (CFC.sqrt CHat * Hᵀ * (H * CHat * Hᵀ + Γ)⁻¹ * H * CFC.sqrt CHat) *
          CFC.sqrt CHat
        = (CFC.sqrt CHat * CFC.sqrt CHat) * Hᵀ * (H * CHat * Hᵀ + Γ)⁻¹ * H *
            (CFC.sqrt CHat * CFC.sqrt CHat) := by simp only [Matrix.mul_assoc]
      _ = CHat * Hᵀ * (H * CHat * Hᵀ + Γ)⁻¹ * H * CHat := by rw [hS]
  rw [hS, hterm]

/-- Strict positive definiteness of `enkfInnerFactor H Γ CHat` when $\widehat{C} \succ 0$ and
$\Gamma \succ 0$. -/
theorem posDef_enkfInnerFactor [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (H : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ} {CHat : Matrix ι ι ℝ}
    (hC : CHat.PosDef) (hΓ : Γ.PosDef) : (enkfInnerFactor H Γ CHat).PosDef := by
  set S : Matrix ι ι ℝ := CFC.sqrt CHat
  have hS_inv_unit : IsUnit S⁻¹ :=
    Matrix.isUnit_nonsing_inv_iff.2 (hC.isStrictlyPositive.isUnit_cfcSqrt CHat)
  have hstar : star S⁻¹ = S⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_nonsing_inv, cfcSqrt_transpose CHat]
  have hconj : enkfInnerFactor H Γ CHat =
      star S⁻¹ * ProbabilityTheory.kalmanMeasUpdateCov H Γ CHat * S⁻¹ := by
    rw [hstar, ← sqrt_mul_enkfInnerFactor_mul_sqrt H Γ hC.posSemidef]
    calc
      enkfInnerFactor H Γ CHat
        = (S⁻¹ * S) * enkfInnerFactor H Γ CHat * (S * S⁻¹) := by
          rw [cfcSqrt_inv_mul hC, cfcSqrt_mul_inv hC, Matrix.one_mul, Matrix.mul_one]
      _ = S⁻¹ * (S * enkfInnerFactor H Γ CHat * S) * S⁻¹ := by simp only [Matrix.mul_assoc]
  rw [hconj]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hS_inv_unit).2
    (ProbabilityTheory.posDef_kalmanMeasUpdateCov_of_posDef H hC hΓ)

/-- Exact square-root identity $S_{\mathrm{sqrt}}^2 = I - K H$ when $\widehat{C} \succ 0$ and
$\Gamma \succ 0$. -/
theorem enkfSqrtFactor_sq [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (H : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ} {CHat : Matrix ι ι ℝ}
    (hC : CHat.PosDef) (hΓ : Γ.PosDef) :
    enkfSqrtFactor H Γ CHat * enkfSqrtFactor H Γ CHat =
      1 - ProbabilityTheory.kalmanFilterGain H Γ CHat * H := by
  set S : Matrix ι ι ℝ := CFC.sqrt CHat
  set B : Matrix ι ι ℝ := enkfInnerFactor H Γ CHat
  have hS_sq : S * S = CHat := CFC.sqrt_mul_sqrt_self CHat hC.posSemidef.nonneg
  have hB_sq : CFC.sqrt B * CFC.sqrt B = B :=
    CFC.sqrt_mul_sqrt_self B (posDef_enkfInnerFactor H hC hΓ).posSemidef.nonneg
  calc
    enkfSqrtFactor H Γ CHat * enkfSqrtFactor H Γ CHat
      = S * CFC.sqrt B * (S⁻¹ * S) * CFC.sqrt B * S⁻¹ := by
        simp only [enkfSqrtFactor_def, S, B, Matrix.mul_assoc]
    _ = S * (CFC.sqrt B * CFC.sqrt B) * S⁻¹ := by
        rw [cfcSqrt_inv_mul hC, Matrix.mul_one, Matrix.mul_assoc S]
    _ = S * B * S⁻¹ := by rw [hB_sq]
    _ = S * 1 * S⁻¹ - (S * S) * Hᵀ * (H * CHat * Hᵀ + Γ)⁻¹ * H * (S * S⁻¹) := by
        rw [show B = 1 - S * Hᵀ * (H * CHat * Hᵀ + Γ)⁻¹ * H * S from rfl,
          Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
    _ = 1 - ProbabilityTheory.kalmanFilterGain H Γ CHat * H := by
        rw [Matrix.mul_one, cfcSqrt_mul_inv hC, hS_sq, Matrix.mul_one,
          ProbabilityTheory.kalmanFilterGain_def]

/-- Exact Kalman covariance update $S_{\mathrm{sqrt}} \widehat{C} S_{\mathrm{sqrt}}^\top =
(I - K H)\widehat{C}$ for `enkfSqrtFactor H Γ CHat`. -/
theorem enkfSqrtFactor_mul_cov_mul_transpose [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (H : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ} {CHat : Matrix ι ι ℝ}
    (hC : CHat.PosDef) (hΓ : Γ.PosDef) :
    enkfSqrtFactor H Γ CHat * CHat * (enkfSqrtFactor H Γ CHat)ᵀ =
      ProbabilityTheory.kalmanMeasUpdateCov H Γ CHat := by
  set S : Matrix ι ι ℝ := CFC.sqrt CHat
  set B : Matrix ι ι ℝ := enkfInnerFactor H Γ CHat
  have hS_sq : S * S = CHat := CFC.sqrt_mul_sqrt_self CHat hC.posSemidef.nonneg
  have hB_sq : CFC.sqrt B * CFC.sqrt B = B :=
    CFC.sqrt_mul_sqrt_self B (posDef_enkfInnerFactor H hC hΓ).posSemidef.nonneg
  have htr : (enkfSqrtFactor H Γ CHat)ᵀ = S⁻¹ * CFC.sqrt B * S := by
    rw [enkfSqrtFactor_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_nonsing_inv, cfcSqrt_transpose CHat, cfcSqrt_transpose B, Matrix.mul_assoc]
  calc
    enkfSqrtFactor H Γ CHat * CHat * (enkfSqrtFactor H Γ CHat)ᵀ
      = (S * CFC.sqrt B * S⁻¹) * (S * S) * (S⁻¹ * CFC.sqrt B * S) := by
        rw [htr, enkfSqrtFactor_def]
        conv_lhs => arg 1; arg 2; rw [← hS_sq]
    _ = S * CFC.sqrt B * (S⁻¹ * S) * (S * S⁻¹) * CFC.sqrt B * S := by
        simp only [Matrix.mul_assoc]
    _ = S * (CFC.sqrt B * CFC.sqrt B) * S := by
        rw [cfcSqrt_inv_mul hC, cfcSqrt_mul_inv hC, Matrix.mul_one, Matrix.mul_one,
          Matrix.mul_assoc S]
    _ = S * B * S := by rw [hB_sq]
    _ = ProbabilityTheory.kalmanMeasUpdateCov H Γ CHat :=
        sqrt_mul_enkfInnerFactor_mul_sqrt H Γ hC.posSemidef

/-- EnKF square-root analysis ensemble update
$E_{j+1}^{(n)} = m_{j+1} + \lambda S_{\mathrm{sqrt}}(\widehat{E}_{j+1}^{(n)} - \widehat{m}_{j+1})$.
-/
noncomputable def enkfAnalysisEnsemble [Fintype ι] (lam : ℝ) (m_ana : ι → ℝ)
    (S_sqrt : Matrix ι ι ℝ) (E_hat : Fin N → ι → ℝ) (n : Fin N) : ι → ℝ :=
  m_ana + lam • S_sqrt.mulVec (E_hat n - ProbabilityTheory.ensembleMean E_hat)
/-- Definitional unfolding of `enkfAnalysisEnsemble lam m_ana S_sqrt E_hat`. -/
lemma enkfAnalysisEnsemble_def [Fintype ι] (lam : ℝ) (m_ana : ι → ℝ)
    (S_sqrt : Matrix ι ι ℝ) (E_hat : Fin N → ι → ℝ) :
    enkfAnalysisEnsemble lam m_ana S_sqrt E_hat = fun n ↦
      m_ana + lam • S_sqrt.mulVec (E_hat n - ProbabilityTheory.ensembleMean E_hat) := by rfl
/-- Pointwise evaluation of `enkfAnalysisEnsemble lam m_ana S_sqrt E_hat n i`. -/
@[simp, grind =] lemma enkfAnalysisEnsemble_apply [Fintype ι] (lam : ℝ) (m_ana : ι → ℝ)
    (S_sqrt : Matrix ι ι ℝ) (E_hat : Fin N → ι → ℝ) (n : Fin N) (i : ι) :
    enkfAnalysisEnsemble lam m_ana S_sqrt E_hat n i =
      m_ana i + lam * S_sqrt.mulVec (E_hat n - ProbabilityTheory.ensembleMean E_hat) i := by rfl

/-- Full seven-stage EnKF step composing Equations (A.6a)–(A.6g) with `enkfSqrtFactor`. -/
noncomputable def enkfStep [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Ψ : (ι → ℝ) → (ι → ℝ)) (H : Matrix κ ι ℝ) (L SigmaCov : Matrix ι ι ℝ)
    (Γ : Matrix κ κ ℝ) (lam : ℝ) (y : κ → ℝ) (E : Fin N → ι → ℝ) : Fin N → ι → ℝ :=
  let E_tilde := enkfPropagateEnsemble Ψ E
  let E_hat := enkfInflatedEnsemble lam E_tilde
  let CHat := enkfLocalizedForecastCov L SigmaCov E_hat
  let m_ana := enkfAnalysisMean H (enkfKalmanGain H Γ CHat) (enkfForecastMean E_tilde) y
  enkfAnalysisEnsemble lam m_ana (enkfSqrtFactor H Γ CHat) E_hat
/-- Definitional unfolding of `enkfStep`. -/
lemma enkfStep_def [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Ψ : (ι → ℝ) → (ι → ℝ)) (H : Matrix κ ι ℝ) (L SigmaCov : Matrix ι ι ℝ)
    (Γ : Matrix κ κ ℝ) (lam : ℝ) (y : κ → ℝ) (E : Fin N → ι → ℝ) :
    enkfStep Ψ H L SigmaCov Γ lam y E =
      let E_tilde := enkfPropagateEnsemble Ψ E
      let E_hat := enkfInflatedEnsemble lam E_tilde
      let CHat := enkfLocalizedForecastCov L SigmaCov E_hat
      let m_ana := enkfAnalysisMean H (enkfKalmanGain H Γ CHat) (enkfForecastMean E_tilde) y
      enkfAnalysisEnsemble lam m_ana (enkfSqrtFactor H Γ CHat) E_hat := by rfl
/-- Member `n` of `enkfStep Ψ H L SigmaCov Γ lam y E`. -/
@[simp, grind =] lemma enkfStep_apply [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Ψ : (ι → ℝ) → (ι → ℝ)) (H : Matrix κ ι ℝ) (L SigmaCov : Matrix ι ι ℝ)
    (Γ : Matrix κ κ ℝ) (lam : ℝ) (y : κ → ℝ) (E : Fin N → ι → ℝ) (n : Fin N) :
    enkfStep Ψ H L SigmaCov Γ lam y E n =
      let E_tilde := enkfPropagateEnsemble Ψ E
      let E_hat := enkfInflatedEnsemble lam E_tilde
      let CHat := enkfLocalizedForecastCov L SigmaCov E_hat
      let m_ana := enkfAnalysisMean H (enkfKalmanGain H Γ CHat) (enkfForecastMean E_tilde) y
      enkfAnalysisEnsemble lam m_ana (enkfSqrtFactor H Γ CHat) E_hat n := by rfl

/-- Empirical EnKF filtering measure $\Pi_j^{\mathrm{EnKF}} = \frac{1}{N} \sum_{n=1}^N
\delta_{E_j^{(n)}}$, bridged directly to `TauCeti.Probability.empiricalFiniteMeasure`. -/
noncomputable def enkfEmpiricalMeasure [MeasurableSpace (ι → ℝ)] (E : Fin N → ι → ℝ) :
    Measure (ι → ℝ) := (TauCeti.Probability.empiricalFiniteMeasure E : Measure (ι → ℝ))
/-- Definitional unfolding of `enkfEmpiricalMeasure E`. -/
lemma enkfEmpiricalMeasure_def [MeasurableSpace (ι → ℝ)] (E : Fin N → ι → ℝ) :
    enkfEmpiricalMeasure E =
      (TauCeti.Probability.empiricalFiniteMeasure E : Measure (ι → ℝ)) := by rfl
/-- Explicit Dirac-average representation of `enkfEmpiricalMeasure E`. -/
theorem enkfEmpiricalMeasure_eq_smul_sum_dirac [MeasurableSpace (ι → ℝ)] (E : Fin N → ι → ℝ) :
    enkfEmpiricalMeasure E = (N : ℝ≥0∞)⁻¹ • ∑ n : Fin N, Measure.dirac (E n) := by
  rw [enkfEmpiricalMeasure_def, TauCeti.Probability.empiricalFiniteMeasure_toMeasure,
    Fintype.card_fin, Finset.smul_sum]
/-- Evaluation of `enkfEmpiricalMeasure E` on a measurable set $s$. -/
@[simp, grind =] lemma enkfEmpiricalMeasure_apply [MeasurableSpace (ι → ℝ)]
    (E : Fin N → ι → ℝ) {s : Set (ι → ℝ)} (hs : MeasurableSet s) :
    enkfEmpiricalMeasure E s = (N : ℝ≥0∞)⁻¹ * ∑ n : Fin N, s.indicator 1 (E n) := by
  simpa [enkfEmpiricalMeasure_def, Fintype.card_fin] using
    TauCeti.Probability.empiricalFiniteMeasure_apply (x := E) hs
/-- For $N \ge 1$, `enkfEmpiricalMeasure E` is a probability measure. -/
theorem isProbabilityMeasure_enkfEmpiricalMeasure [MeasurableSpace (ι → ℝ)] (hN : 0 < N)
    (E : Fin N → ι → ℝ) : IsProbabilityMeasure (enkfEmpiricalMeasure E) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  exact TauCeti.Probability.isProbabilityMeasure_empiricalFiniteMeasure E
/-- Bochner integral against `enkfEmpiricalMeasure E` equals the sample average. -/
theorem integral_enkfEmpiricalMeasure [MeasurableSpace (ι → ℝ)] (E : Fin N → ι → ℝ)
    {f : (ι → ℝ) → ℝ} (hf : Measurable f) :
    ∫ v, f v ∂(enkfEmpiricalMeasure E) = (N : ℝ)⁻¹ * ∑ n : Fin N, f (E n) := by
  simpa [enkfEmpiricalMeasure_def, Fintype.card_fin, smul_eq_mul] using
    TauCeti.Probability.integral_empiricalFiniteMeasure (x := E) hf.stronglyMeasurable

/-- Mean invariance of forecast inflation for $N \ge 1$. -/
theorem ensembleMean_enkfInflatedEnsemble (hN : 0 < N) (lam : ℝ) (E_tilde : Fin N → ι → ℝ) :
    ProbabilityTheory.ensembleMean (enkfInflatedEnsemble lam E_tilde) =
      enkfForecastMean E_tilde := ProbabilityTheory.ensembleMean_inflateEnsemble hN lam E_tilde
/-- Anomaly scaling of forecast inflation for $N \ge 1$. -/
theorem ensembleAnomalyMatrix_enkfInflatedEnsemble (hN : 0 < N) (lam : ℝ)
    (E_tilde : Fin N → ι → ℝ) :
    ProbabilityTheory.ensembleAnomalyMatrix (enkfInflatedEnsemble lam E_tilde) =
      lam • ProbabilityTheory.ensembleAnomalyMatrix E_tilde :=
  ProbabilityTheory.ensembleAnomalyMatrix_inflateEnsemble hN lam E_tilde
/-- Sample covariance scaling of forecast inflation for $N \ge 1$. -/
theorem ensembleCovarianceMatrix_enkfInflatedEnsemble (hN : 0 < N) (lam : ℝ)
    (E_tilde : Fin N → ι → ℝ) :
    ProbabilityTheory.ensembleCovarianceMatrix (enkfInflatedEnsemble lam E_tilde) =
      (lam ^ 2) • ProbabilityTheory.ensembleCovarianceMatrix E_tilde :=
  ProbabilityTheory.ensembleCovarianceMatrix_inflateEnsemble hN lam E_tilde

/-- Exact analysis mean recovery for `enkfAnalysisEnsemble` when $N \ge 1$. -/
theorem ensembleMean_enkfAnalysisEnsemble [Fintype ι] (hN : 0 < N) (lam : ℝ) (m_ana : ι → ℝ)
    (S_sqrt : Matrix ι ι ℝ) (E_hat : Fin N → ι → ℝ) :
    ProbabilityTheory.ensembleMean (enkfAnalysisEnsemble lam m_ana S_sqrt E_hat) = m_ana := by
  ext i
  rw [ProbabilityTheory.ensembleMean_apply]
  have hsum_anom :
      ∀ k : ι, ∑ n : Fin N, (E_hat n k - ProbabilityTheory.ensembleMean E_hat k) = 0 :=
    fun k ↦ ProbabilityTheory.sum_ensembleAnomalyMatrix_eq_zero hN E_hat k
  have hsum_mulVec :
      ∑ n : Fin N, S_sqrt.mulVec (E_hat n - ProbabilityTheory.ensembleMean E_hat) i = 0 := by
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hsum_anom, mul_zero, Finset.sum_const_zero]
  simp only [enkfAnalysisEnsemble_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_mulVec,
    mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]
/-- Exact mean recovery for the full seven-stage EnKF step `enkfStep`. -/
theorem ensembleMean_enkfStep [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (hN : 0 < N) (Ψ : (ι → ℝ) → (ι → ℝ)) (H : Matrix κ ι ℝ) (L SigmaCov : Matrix ι ι ℝ)
    (Γ : Matrix κ κ ℝ) (lam : ℝ) (y : κ → ℝ) (E : Fin N → ι → ℝ) :
    ProbabilityTheory.ensembleMean (enkfStep Ψ H L SigmaCov Γ lam y E) =
      enkfAnalysisMean H
        (enkfKalmanGain H Γ
          (enkfLocalizedForecastCov L SigmaCov
            (enkfInflatedEnsemble lam (enkfPropagateEnsemble Ψ E))))
        (enkfForecastMean (enkfPropagateEnsemble Ψ E)) y := by
  rw [enkfStep_def]; exact ensembleMean_enkfAnalysisEnsemble hN lam _ _ _
/-- Analysis anomaly matrix factorization $\lambda S_{\mathrm{sqrt}} A(\widehat{E})$. -/
theorem ensembleAnomalyMatrix_enkfAnalysisEnsemble [Fintype ι] (hN : 0 < N) (lam : ℝ)
    (m_ana : ι → ℝ) (S_sqrt : Matrix ι ι ℝ) (E_hat : Fin N → ι → ℝ) :
    ProbabilityTheory.ensembleAnomalyMatrix (enkfAnalysisEnsemble lam m_ana S_sqrt E_hat) =
      lam • (S_sqrt * ProbabilityTheory.ensembleAnomalyMatrix E_hat) := by
  ext i n
  rw [ProbabilityTheory.ensembleAnomalyMatrix_apply,
    ensembleMean_enkfAnalysisEnsemble hN lam m_ana S_sqrt E_hat,
    enkfAnalysisEnsemble_apply, add_sub_cancel_left]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
/-- Analysis sample covariance factorization $\lambda^2 S_{\mathrm{sqrt}} P(\widehat{E})
S_{\mathrm{sqrt}}^\top$. -/
theorem ensembleCovarianceMatrix_enkfAnalysisEnsemble [Fintype ι] (hN : 0 < N) (lam : ℝ)
    (m_ana : ι → ℝ) (S_sqrt : Matrix ι ι ℝ) (E_hat : Fin N → ι → ℝ) :
    ProbabilityTheory.ensembleCovarianceMatrix (enkfAnalysisEnsemble lam m_ana S_sqrt E_hat) =
      (lam ^ 2) • (S_sqrt * ProbabilityTheory.ensembleCovarianceMatrix E_hat * S_sqrtᵀ) := by
  rw [ProbabilityTheory.ensembleCovarianceMatrix_def,
    ProbabilityTheory.ensembleCovarianceMatrix_def,
    ensembleAnomalyMatrix_enkfAnalysisEnsemble hN lam m_ana S_sqrt E_hat,
    Matrix.transpose_smul, Matrix.transpose_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]; congr 1; ring
/-- Uninflated, unlocalized analysis covariance equals $S_{\mathrm{sqrt}}\widehat{C}
S_{\mathrm{sqrt}}^\top$. -/
theorem ensembleCovarianceMatrix_enkfAnalysisEnsemble_ones_zero [Fintype ι] (hN : 0 < N)
    (m_ana : ι → ℝ) (S_sqrt : Matrix ι ι ℝ) (E_hat : Fin N → ι → ℝ) :
    ProbabilityTheory.ensembleCovarianceMatrix (enkfAnalysisEnsemble 1 m_ana S_sqrt E_hat) =
      S_sqrt * enkfLocalizedForecastCov (Matrix.of fun _ _ ↦ (1 : ℝ)) 0 E_hat * S_sqrtᵀ := by
  rw [ensembleCovarianceMatrix_enkfAnalysisEnsemble hN 1 m_ana S_sqrt E_hat, one_pow, one_smul,
    enkfLocalizedForecastCov_ones_zero]
/-- Exact Kalman covariance matching of the Sakov–Bertino EnKF update: for $N \ge 1$,
$P(\widehat{E}) \succ 0$, and $\Gamma \succ 0$, the uninflated analysis sample covariance equals
$(I - K H) P(\widehat{E})$. -/
theorem ensembleCovarianceMatrix_enkfAnalysisEnsemble_eq_kalmanMeasUpdateCov [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] (hN : 0 < N) (m_ana : ι → ℝ)
    (H : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ} (E_hat : Fin N → ι → ℝ)
    (hC : (ProbabilityTheory.ensembleCovarianceMatrix E_hat).PosDef) (hΓ : Γ.PosDef) :
    ProbabilityTheory.ensembleCovarianceMatrix
        (enkfAnalysisEnsemble 1 m_ana
          (enkfSqrtFactor H Γ (ProbabilityTheory.ensembleCovarianceMatrix E_hat)) E_hat) =
      ProbabilityTheory.kalmanMeasUpdateCov H Γ
        (ProbabilityTheory.ensembleCovarianceMatrix E_hat) := by
  rw [ensembleCovarianceMatrix_enkfAnalysisEnsemble hN 1 m_ana _ E_hat, one_pow, one_smul]
  exact enkfSqrtFactor_mul_cov_mul_transpose H hC hΓ

end EnsembleKalmanFilter

/-! ### Ensemble permutation equivariance and empirical measure invariance -/
section EnsemblePermutationInvariance
variable {N : ℕ} {ι κ : Type*}

/-- Forecast propagation commutes with ensemble permutations. -/
theorem enkfPropagateEnsemble_comp_perm (Ψ : (ι → ℝ) → (ι → ℝ)) (E : Fin N → ι → ℝ)
    (σ : Equiv.Perm (Fin N)) :
    enkfPropagateEnsemble Ψ (E ∘ σ) = (enkfPropagateEnsemble Ψ E) ∘ σ := by rfl
/-- The empirical ensemble mean is permutation invariant. -/
theorem ensembleMean_comp_perm (E : Fin N → ι → ℝ) (σ : Equiv.Perm (Fin N)) :
    ProbabilityTheory.ensembleMean (E ∘ σ) = ProbabilityTheory.ensembleMean E := by
  ext i; simp only [ProbabilityTheory.ensembleMean_apply, Function.comp_apply]
  rw [Equiv.sum_comp σ fun n ↦ E n i]
/-- The EnKF forecast mean is permutation invariant. -/
theorem enkfForecastMean_comp_perm (E_tilde : Fin N → ι → ℝ) (σ : Equiv.Perm (Fin N)) :
    enkfForecastMean (E_tilde ∘ σ) = enkfForecastMean E_tilde :=
  ensembleMean_comp_perm E_tilde σ
/-- Multiplicative ensemble inflation commutes with ensemble permutations. -/
theorem enkfInflatedEnsemble_comp_perm (lam : ℝ) (E_tilde : Fin N → ι → ℝ)
    (σ : Equiv.Perm (Fin N)) :
    enkfInflatedEnsemble lam (E_tilde ∘ σ) = (enkfInflatedEnsemble lam E_tilde) ∘ σ := by
  ext n i
  simp only [enkfInflatedEnsemble_apply, Function.comp_apply, ensembleMean_comp_perm E_tilde σ]
/-- The Bessel-corrected sample covariance matrix is permutation invariant. -/
theorem ensembleCovarianceMatrix_comp_perm (E_hat : Fin N → ι → ℝ) (σ : Equiv.Perm (Fin N)) :
    ProbabilityTheory.ensembleCovarianceMatrix (E_hat ∘ σ) =
      ProbabilityTheory.ensembleCovarianceMatrix E_hat := by
  ext i k
  simp only [ProbabilityTheory.ensembleCovarianceMatrix_apply, ensembleMean_comp_perm E_hat σ,
    Function.comp_apply]
  rw [Equiv.sum_comp σ fun n ↦
    (E_hat n i - ProbabilityTheory.ensembleMean E_hat i) *
      (E_hat n k - ProbabilityTheory.ensembleMean E_hat k)]
/-- The localized forecast covariance matrix is permutation invariant. -/
theorem enkfLocalizedForecastCov_comp_perm (L SigmaCov : Matrix ι ι ℝ) (E_hat : Fin N → ι → ℝ)
    (σ : Equiv.Perm (Fin N)) :
    enkfLocalizedForecastCov L SigmaCov (E_hat ∘ σ) =
      enkfLocalizedForecastCov L SigmaCov E_hat := by
  rw [enkfLocalizedForecastCov_def, enkfLocalizedForecastCov_def,
    ensembleCovarianceMatrix_comp_perm E_hat σ]
/-- The square-root analysis ensemble update commutes with ensemble permutations. -/
theorem enkfAnalysisEnsemble_comp_perm [Fintype ι] (lam : ℝ) (m_ana : ι → ℝ)
    (S_sqrt : Matrix ι ι ℝ) (E_hat : Fin N → ι → ℝ) (σ : Equiv.Perm (Fin N)) :
    enkfAnalysisEnsemble lam m_ana S_sqrt (E_hat ∘ σ) =
      (enkfAnalysisEnsemble lam m_ana S_sqrt E_hat) ∘ σ := by
  ext n i
  simp only [enkfAnalysisEnsemble_apply, Function.comp_apply, ensembleMean_comp_perm E_hat σ]
/-- Full seven-stage EnKF step permutation equivariance. -/
theorem enkfStep_comp_perm [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Ψ : (ι → ℝ) → (ι → ℝ)) (H : Matrix κ ι ℝ) (L SigmaCov : Matrix ι ι ℝ)
    (Γ : Matrix κ κ ℝ) (lam : ℝ) (y : κ → ℝ) (E : Fin N → ι → ℝ)
    (σ : Equiv.Perm (Fin N)) :
    enkfStep Ψ H L SigmaCov Γ lam y (E ∘ σ) = (enkfStep Ψ H L SigmaCov Γ lam y E) ∘ σ := by
  simp only [enkfStep_def, enkfPropagateEnsemble_comp_perm, enkfInflatedEnsemble_comp_perm,
    enkfLocalizedForecastCov_comp_perm, enkfForecastMean_comp_perm, enkfAnalysisEnsemble_comp_perm]
/-- The empirical EnKF filtering distribution is permutation invariant. -/
theorem enkfEmpiricalMeasure_comp_perm [MeasurableSpace (ι → ℝ)] (E : Fin N → ι → ℝ)
    (σ : Equiv.Perm (Fin N)) :
    enkfEmpiricalMeasure (E ∘ σ) = enkfEmpiricalMeasure E := by
  rw [enkfEmpiricalMeasure_def, enkfEmpiricalMeasure_def,
    TauCeti.Probability.empiricalFiniteMeasure_comp_equiv σ E]
/-- Single-stage analysis empirical measure permutation invariance. -/
theorem enkfEmpiricalMeasure_enkfAnalysisEnsemble_comp_perm [Fintype ι]
    [MeasurableSpace (ι → ℝ)] (lam : ℝ) (m_ana : ι → ℝ) (S_sqrt : Matrix ι ι ℝ)
    (E_hat : Fin N → ι → ℝ) (σ : Equiv.Perm (Fin N)) :
    enkfEmpiricalMeasure (enkfAnalysisEnsemble lam m_ana S_sqrt (E_hat ∘ σ)) =
      enkfEmpiricalMeasure (enkfAnalysisEnsemble lam m_ana S_sqrt E_hat) := by
  rw [enkfAnalysisEnsemble_comp_perm, enkfEmpiricalMeasure_comp_perm]
/-- Full seven-stage EnKF empirical measure permutation invariance. -/
theorem enkfEmpiricalMeasure_enkfStep_comp_perm [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [MeasurableSpace (ι → ℝ)] (Ψ : (ι → ℝ) → (ι → ℝ)) (H : Matrix κ ι ℝ)
    (L SigmaCov : Matrix ι ι ℝ) (Γ : Matrix κ κ ℝ) (lam : ℝ) (y : κ → ℝ)
    (E : Fin N → ι → ℝ) (σ : Equiv.Perm (Fin N)) :
    enkfEmpiricalMeasure (enkfStep Ψ H L SigmaCov Γ lam y (E ∘ σ)) =
      enkfEmpiricalMeasure (enkfStep Ψ H L SigmaCov Γ lam y E) := by
  rw [enkfStep_comp_perm, enkfEmpiricalMeasure_comp_perm]

end EnsemblePermutationInvariance

end Papers.arxiv_2406_18066

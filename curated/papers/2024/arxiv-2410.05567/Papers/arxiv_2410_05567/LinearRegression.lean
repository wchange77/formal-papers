module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zifeng Zhang, Peng Ding, Wen Zhou, Haonan
   Wang, "With random regressors, least squares inference is robust to correlated errors with
   unknown correlation structure", arXiv:2410.05567, https://arxiv.org/abs/2410.05567v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
public import PaperLib.Probability.EmpiricalProcess.ExpPowerOrlicz
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Concentration.HansonWright.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Random-Design Linear Regression, OLS Statistics, and Regularity Conditions

Canonical definitions, exchangeable matrices, and Assumption 1 (`RegularityConditions`)
for OLS inference under random regressors and correlated errors (`arXiv:2410.05567v1`, Sections 1--4
and Supplementary Materials Sections A--C).

## Main declarations

- `stdNormalCdf`, `stdNormalTail`, `stdNormalPdf`, `oneVec`, `basisVec`: standard Gaussian CDF,
  upper tail, PDF, all-ones vector, and coordinate basis vectors.
- `olsSigmaHatSq`, `olsStdErr`, `olsTStat`, `olsTrueTStat`, `olsTestStat`, `colProjMatrix`,
  `unitCovariateDir`, `selfNormErrorVec`, `errorQuadStat`, `singValMin`, `singValMax`:
  OLS variance estimator, standard error, pivotal and oracle $t$-statistics, projection matrix
  $P_M$, normalized direction $u_j$, self-normalized error vector $v$, quadratic statistic $\delta$,
  and extreme singular values.
- `localPower`, `exchangeableCorrMatrix`, `blockDiagCorrMatrix`, `exchangeableLocalPower`,
  `blockExchangeableLocalPower`: asymptotic local power functions and exchangeable correlation
  matrices.
- `RegularityConditions`: Assumption 1 together with
  derived structural consequences (`d_lt`, `var_eps_eq`, `sq_sigma_mem_Icc`, `diag_V_le`,
  `ae_eps_ne_zero`, `minEigenvalue_V_le_one`, `maxEigenvalue_V_le_card`).

## Source correspondence

From `ArxivVersionFinal.tex` (`arXiv:2410.05567v1`):
- Section 1 & Assumption 1 (`\label{assumption::regularity-conditions}`, lines 514--663)
- Theorem 2.1, Theorem 3.1, Corollary 3.1, and Corollary S.1 statistical functionals

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal
  RealInnerProductSpace Topology

namespace Papers.arxiv_2410_05567

local instance instNonUnitalCFCMatrix {ι : Type*} [Fintype ι] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint := by
  classical
  open scoped Matrix.Norms.L2Operator in
  infer_instance

/-! ### 1. Gaussian Reference Functions and Basic Vectors -/

/-- Standard Gaussian cumulative distribution function $\Phi(x)$. -/
noncomputable def stdNormalCdf (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

/-- Standard Gaussian upper tail probability $\overline{\Phi}(x) = 1 - \Phi(x)$. -/
noncomputable def stdNormalTail (x : ℝ) : ℝ :=
  1 - stdNormalCdf x

/-- Standard Gaussian probability density function $\phi(x)$. -/
noncomputable def stdNormalPdf (x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 1 x

/-- The all-ones vector $1_n \in \mathbb{R}^n$. -/
def oneVec (n : ℕ) : Fin n → ℝ := fun _ ↦ 1

/-- The $j$-th standard basis vector $e_j \in \mathbb{R}^d$. -/
def basisVec (d : ℕ) (j : Fin d) : Fin d → ℝ := Pi.single j 1

lemma stdNormalCdf_def (x : ℝ) :
    stdNormalCdf x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := rfl

lemma stdNormalTail_def (x : ℝ) :
    stdNormalTail x = 1 - stdNormalCdf x := rfl

lemma stdNormalPdf_def (x : ℝ) :
    stdNormalPdf x = ProbabilityTheory.gaussianPDFReal 0 1 x := rfl

lemma oneVec_def (n : ℕ) : oneVec n = fun _ ↦ 1 := rfl

lemma basisVec_def (d : ℕ) (j : Fin d) : basisVec d j = Pi.single j 1 := rfl

@[simp, grind =] lemma oneVec_apply (n : ℕ) (i : Fin n) : oneVec n i = 1 := rfl

@[simp, grind =] lemma basisVec_apply (d : ℕ) (j k : Fin d) :
    basisVec d j k = if k = j then 1 else 0 := by
  simp [basisVec, Pi.single_apply]

lemma basisVec_ne_zero {d : ℕ} (j : Fin d) : basisVec d j ≠ 0 := by
  intro h0
  have := congrFun h0 j
  simp [basisVec_apply] at this

lemma dotProduct_basisVec_left {d : ℕ} (j : Fin d) (v : Fin d → ℝ) :
    basisVec d j ⬝ᵥ v = v j := by
  simp [dotProduct, basisVec, Pi.single_apply]

lemma dotProduct_basisVec_right {d : ℕ} (v : Fin d → ℝ) (j : Fin d) :
    v ⬝ᵥ basisVec d j = v j := by
  simp [dotProduct, basisVec, Pi.single_apply]

lemma basisVec_dotProduct_matrix_mulVec_basisVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (j : Fin d) :
    basisVec d j ⬝ᵥ (A *ᵥ basisVec d j) = A j j := by
  simp [dotProduct, Matrix.mulVec, basisVec, Pi.single_apply]

lemma dotProduct_oneVec_self (n : ℕ) : oneVec n ⬝ᵥ oneVec n = n := by
  simp [dotProduct, oneVec]

/-! ### 2. OLS Quantities, Projections, and Spectral Statistics -/

/-- Classical OLS residual variance estimator
$\widehat{\sigma}^2 = \frac{1}{n - d} \|y - X \widehat{\beta}\|_2^2$. -/
noncomputable def olsSigmaHatSq {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : Fin n → ℝ) : ℝ :=
  ProbabilityTheory.olsObjective X y (ProbabilityTheory.multipleOlsEstimate X y) /
    ((n : ℝ) - (d : ℝ))

/-- Classical OLS standard error $L_j = \sqrt{\widehat{\sigma}^2 (X^\top X)^{-1}_{jj}}$. -/
noncomputable def olsStdErr {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : Fin n → ℝ) (j : Fin d) : ℝ :=
  Real.sqrt (olsSigmaHatSq X y * (ProbabilityTheory.gramMatrix X)⁻¹ j j)

/-- Classical OLS $t$-statistic $T_j = (\widehat{\beta}_j - \beta_j) / L_j$. -/
noncomputable def olsTStat {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : Fin n → ℝ) (β : Fin d → ℝ) (j : Fin d) : ℝ :=
  (ProbabilityTheory.multipleOlsEstimate X y j - β j) / olsStdErr X y j

/-- Oracle $t$-statistic $T_j' = (\widehat{\beta}_j - \beta_j) /
\sqrt{\sigma^2 (X^\top X)^{-1}_{jj}}$ using the true variance $\sigma^2$. -/
noncomputable def olsTrueTStat {n d : ℕ} (σ : ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : Fin n → ℝ) (β : Fin d → ℝ) (j : Fin d) : ℝ :=
  (ProbabilityTheory.multipleOlsEstimate X y j - β j) /
    Real.sqrt (σ ^ 2 * (ProbabilityTheory.gramMatrix X)⁻¹ j j)

/-- One-sided OLS test statistic $\widehat{\beta}_j / L_j$. -/
noncomputable def olsTestStat {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : Fin n → ℝ) (j : Fin d) : ℝ :=
  ProbabilityTheory.multipleOlsEstimate X y j / olsStdErr X y j

/-- Orthogonal projection matrix $P_M = M (M^\top M)^{-1} M^\top$ onto the column space of
`M : Matrix (Fin n) (Fin d) ℝ`. -/
noncomputable def colProjMatrix {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  M * (ProbabilityTheory.gramMatrix M)⁻¹ * Mᵀ

/-- Normalized direction vector $u_j = \Sigma^{-1/2} e_j / \sqrt{e_j^\top \Sigma^{-1} e_j}$
in $\mathbb{R}^d$. -/
noncomputable def unitCovariateDir {d : ℕ} (SigmaX : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    Fin d → ℝ :=
  (Real.sqrt (SigmaX⁻¹ j j))⁻¹ • ((CFC.sqrt SigmaX)⁻¹ *ᵥ basisVec d j)

/-- Self-normalized error vector $v = \varepsilon / \|\varepsilon\|_2 \in \mathbb{R}^n$. -/
noncomputable def selfNormErrorVec {n : ℕ} (ε : Fin n → ℝ) : Fin n → ℝ :=
  (‖WithLp.toLp 2 ε‖)⁻¹ • ε

/-- Quadratic error average statistic $\delta = w^\top V w / n$. -/
noncomputable def errorQuadStat {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) : ℝ :=
  (w ⬝ᵥ (V *ᵥ w)) / (n : ℝ)

/-- Smallest singular value $s_{\min}(M) = \sqrt{\lambda_{\min}(M^\top M)}$ of an $n \times d$
real matrix ($d \ge 1$). -/
noncomputable def singValMin {n d : ℕ} [NeZero d] (M : Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  Real.sqrt (ProbabilityTheory.gramMatrix_posSemidef M).isHermitian.minEigenvalue

/-- Largest singular value $s_{\max}(M) = \sqrt{\lambda_{\max}(M^\top M)}$ of an $n \times d$
real matrix ($d \ge 1$). -/
noncomputable def singValMax {n d : ℕ} [NeZero d] (M : Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  Real.sqrt (ProbabilityTheory.gramMatrix_posSemidef M).isHermitian.maxEigenvalue

/-- Single-cluster ($G = 1$) Liang--Zeger cluster-robust sandwich covariance estimator
$(X^\top X)^{-1} (X^\top \widehat{\varepsilon})(X^\top \widehat{\varepsilon})^\top (X^\top X)^{-1}$,
where $\widehat{\varepsilon} = y - X \widehat{\beta}$ is the OLS residual vector
(Remark 2.1, `ArxivVersionFinal.tex:L755-758`). -/
noncomputable def singleClusterLiangZegerCov {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : Fin n → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let s := Xᵀ *ᵥ ProbabilityTheory.multipleOlsResidual X y
  (ProbabilityTheory.gramMatrix X)⁻¹ * Matrix.vecMulVec s s * (ProbabilityTheory.gramMatrix X)⁻¹

lemma olsSigmaHatSq_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    olsSigmaHatSq X y =
      ProbabilityTheory.olsObjective X y (ProbabilityTheory.multipleOlsEstimate X y) /
        ((n : ℝ) - (d : ℝ)) := rfl

lemma olsStdErr_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (j : Fin d) :
    olsStdErr X y j =
      Real.sqrt (olsSigmaHatSq X y * (ProbabilityTheory.gramMatrix X)⁻¹ j j) := rfl

lemma olsTStat_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (β : Fin d → ℝ) (j : Fin d) :
    olsTStat X y β j =
      (ProbabilityTheory.multipleOlsEstimate X y j - β j) / olsStdErr X y j := rfl

lemma olsTrueTStat_def {n d : ℕ} (σ : ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (β : Fin d → ℝ) (j : Fin d) :
    olsTrueTStat σ X y β j =
      (ProbabilityTheory.multipleOlsEstimate X y j - β j) /
        Real.sqrt (σ ^ 2 * (ProbabilityTheory.gramMatrix X)⁻¹ j j) := rfl

lemma olsTestStat_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (j : Fin d) :
    olsTestStat X y j = ProbabilityTheory.multipleOlsEstimate X y j / olsStdErr X y j := rfl

lemma colProjMatrix_def {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) :
    colProjMatrix M = M * (ProbabilityTheory.gramMatrix M)⁻¹ * Mᵀ := rfl

lemma unitCovariateDir_def {d : ℕ} (SigmaX : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    unitCovariateDir SigmaX j =
      (Real.sqrt (SigmaX⁻¹ j j))⁻¹ • ((CFC.sqrt SigmaX)⁻¹ *ᵥ basisVec d j) := rfl

lemma selfNormErrorVec_def {n : ℕ} (ε : Fin n → ℝ) :
    selfNormErrorVec ε = (‖WithLp.toLp 2 ε‖)⁻¹ • ε := rfl

lemma errorQuadStat_def {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    errorQuadStat V w = (w ⬝ᵥ (V *ᵥ w)) / (n : ℝ) := rfl

lemma singValMin_def {n d : ℕ} [NeZero d] (M : Matrix (Fin n) (Fin d) ℝ) :
    singValMin M =
      Real.sqrt (ProbabilityTheory.gramMatrix_posSemidef M).isHermitian.minEigenvalue := rfl

lemma singValMax_def {n d : ℕ} [NeZero d] (M : Matrix (Fin n) (Fin d) ℝ) :
    singValMax M =
      Real.sqrt (ProbabilityTheory.gramMatrix_posSemidef M).isHermitian.maxEigenvalue := rfl

lemma singleClusterLiangZegerCov_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    singleClusterLiangZegerCov X y =
      let s := Xᵀ *ᵥ ProbabilityTheory.multipleOlsResidual X y
      (ProbabilityTheory.gramMatrix X)⁻¹ * Matrix.vecMulVec s s *
        (ProbabilityTheory.gramMatrix X)⁻¹ := rfl

/-- **Remark 2.1** (`\label{remark::single-cluster}`, `ArxivVersionFinal.tex:L755-758`):
when all $n$ observations belong to a single cluster ($G = 1$), the Liang--Zeger cluster-robust
covariance estimator collapses identically to zero whenever $X^\top X$ is nonsingular, by the OLS
normal equations $X^\top \widehat{\varepsilon} = 0$. -/
theorem singleClusterLiangZegerCov_eq_zero {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : IsUnit (ProbabilityTheory.gramMatrix X)) (y : Fin n → ℝ) :
    singleClusterLiangZegerCov X y = 0 := by
  have hdet : IsUnit (ProbabilityTheory.gramMatrix X).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hX
  rw [singleClusterLiangZegerCov_def]
  dsimp only
  rw [ProbabilityTheory.transpose_mulVec_multipleOlsResidual hdet y]
  ext i k
  simp [Matrix.mul_apply]

lemma olsSigmaHatSq_nonneg {n d : ℕ} (hd : d < n) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : Fin n → ℝ) : 0 ≤ olsSigmaHatSq X y :=
  div_nonneg (ProbabilityTheory.olsObjective_nonneg X y _) (by
    have : (d : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hd; linarith)

lemma olsStdErr_nonneg {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (j : Fin d) : 0 ≤ olsStdErr X y j :=
  Real.sqrt_nonneg _

lemma errorQuadStat_eq_div_norm_sq {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef)
    {σ : ℝ} (hσ : σ ≠ 0) (w : Fin n → ℝ) :
    errorQuadStat V w =
      ‖WithLp.toLp 2 (σ • (CFC.sqrt V *ᵥ w))‖ ^ 2 / ((n : ℝ) * σ ^ 2) := by
  have hsq : CFC.sqrt V * CFC.sqrt V = V := CFC.sqrt_mul_sqrt_self V hV.posSemidef.nonneg
  have hsym : (CFC.sqrt V)ᵀ = CFC.sqrt V := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hV.posDef_cfc_sqrt.isHermitian.eq]
  have hnorm : ‖WithLp.toLp 2 (σ • (CFC.sqrt V *ᵥ w))‖ ^ 2 = σ ^ 2 * (w ⬝ᵥ (V *ᵥ w)) := by
    change ‖σ • WithLp.toLp 2 (CFC.sqrt V *ᵥ w)‖ ^ 2 = σ ^ 2 * (w ⬝ᵥ (V *ᵥ w))
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    congr 1
    rw [EuclideanSpace.real_norm_sq_eq]
    have hdot : (∑ i : Fin n, ((CFC.sqrt V *ᵥ w) i) ^ 2) =
        (CFC.sqrt V *ᵥ w) ⬝ᵥ (CFC.sqrt V *ᵥ w) := by
      simp only [dotProduct, sq]
    rw [hdot, Matrix.dotProduct_mulVec]
    conv_lhs => lhs; arg 2; rw [← hsym]
    rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hsq, dotProduct_comm]
  rw [errorQuadStat, hnorm]
  by_cases hn : (n : ℝ) = 0
  · simp [hn]
  · field_simp [hσ, hn]

lemma norm_selfNormErrorVec {n : ℕ} {ε : Fin n → ℝ} (hε : ε ≠ 0) :
    ‖WithLp.toLp 2 (selfNormErrorVec ε)‖ = 1 := by
  have hn : ‖WithLp.toLp 2 ε‖ ≠ 0 := by
    intro h0
    apply hε
    ext i
    have hlp : WithLp.toLp 2 ε = 0 := norm_eq_zero.mp h0
    exact congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hlp
  rw [selfNormErrorVec]
  change ‖(‖WithLp.toLp 2 ε‖)⁻¹ • WithLp.toLp 2 ε‖ = 1
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]

lemma selfNormErrorVec_eq_selfNorm_w {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef)
    {σ : ℝ} (hσ : 0 < σ) (w : Fin n → ℝ) :
    selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w)) =
      (Real.sqrt (w ⬝ᵥ (V *ᵥ w)))⁻¹ • (CFC.sqrt V *ᵥ w) := by
  have hsq : CFC.sqrt V * CFC.sqrt V = V := CFC.sqrt_mul_sqrt_self V hV.posSemidef.nonneg
  have hsym : (CFC.sqrt V)ᵀ = CFC.sqrt V := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hV.posDef_cfc_sqrt.isHermitian.eq]
  have hnorm_sq : ‖WithLp.toLp 2 (CFC.sqrt V *ᵥ w)‖ ^ 2 = w ⬝ᵥ (V *ᵥ w) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hdot : (∑ i : Fin n, ((CFC.sqrt V *ᵥ w) i) ^ 2) =
        (CFC.sqrt V *ᵥ w) ⬝ᵥ (CFC.sqrt V *ᵥ w) := by
      simp only [dotProduct, sq]
    rw [hdot, Matrix.dotProduct_mulVec]
    conv_lhs => lhs; arg 2; rw [← hsym]
    rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hsq, dotProduct_comm]
  have hnorm_eq : ‖WithLp.toLp 2 (σ • (CFC.sqrt V *ᵥ w))‖ =
      σ * Real.sqrt (w ⬝ᵥ (V *ᵥ w)) := by
    rw [show WithLp.toLp 2 (σ • (CFC.sqrt V *ᵥ w)) =
        σ • WithLp.toLp 2 (CFC.sqrt V *ᵥ w) from rfl,
      norm_smul, Real.norm_of_nonneg hσ.le, ← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [selfNormErrorVec, hnorm_eq, mul_inv, smul_smul]
  congr 1
  field_simp [hσ.ne']

lemma norm_unitCovariateDir {d : ℕ} {SigmaX : Matrix (Fin d) (Fin d) ℝ} (hSigma : SigmaX.PosDef)
    (j : Fin d) : ‖WithLp.toLp 2 (unitCovariateDir SigmaX j)‖ = 1 := by
  have hinv_posDef : SigmaX⁻¹.PosDef := hSigma.inv
  have hbj : basisVec d j ≠ 0 := by
    intro h0
    have := congrFun h0 j
    simp [basisVec] at this
  have hdiag_pos : 0 < SigmaX⁻¹ j j := by
    simpa only [star_trivial, basisVec_dotProduct_matrix_mulVec_basisVec] using
      hinv_posDef.dotProduct_mulVec_pos hbj
  have hsq_pos : 0 < Real.sqrt (SigmaX⁻¹ j j) := Real.sqrt_pos.mpr hdiag_pos
  have hmul :
      (CFC.sqrt SigmaX)⁻¹ * (CFC.sqrt SigmaX)⁻¹ᵀ = SigmaX⁻¹ := hSigma.inv_cfc_sqrt_mul_transpose
  have hsym : (CFC.sqrt SigmaX)⁻¹ᵀ = (CFC.sqrt SigmaX)⁻¹ := hSigma.inv_cfc_sqrt_transpose
  have hmul' : (CFC.sqrt SigmaX)⁻¹ * (CFC.sqrt SigmaX)⁻¹ = SigmaX⁻¹ := by
    conv_lhs => rhs; rw [← hsym]
    exact hmul
  have hvec_sq : ‖WithLp.toLp 2 ((CFC.sqrt SigmaX)⁻¹ *ᵥ basisVec d j)‖ ^ 2 = SigmaX⁻¹ j j := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hdot : (∑ i : Fin d, (((CFC.sqrt SigmaX)⁻¹ *ᵥ basisVec d j) i) ^ 2) =
        ((CFC.sqrt SigmaX)⁻¹ *ᵥ basisVec d j) ⬝ᵥ ((CFC.sqrt SigmaX)⁻¹ *ᵥ basisVec d j) := by
      simp only [dotProduct, sq]
    rw [hdot, Matrix.dotProduct_mulVec]
    conv_lhs => lhs; arg 2; rw [← hsym]
    rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hmul', dotProduct_comm]
    exact basisVec_dotProduct_matrix_mulVec_basisVec SigmaX⁻¹ j
  rw [unitCovariateDir]
  change ‖(Real.sqrt (SigmaX⁻¹ j j))⁻¹ •
    WithLp.toLp 2 ((CFC.sqrt SigmaX)⁻¹ *ᵥ basisVec d j)‖ = 1
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hsq_pos.le,
    ← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 ((CFC.sqrt SigmaX)⁻¹ *ᵥ basisVec d j))),
    hvec_sq, inv_mul_cancel₀ hsq_pos.ne']

open scoped Matrix.Norms.L2Operator in
lemma singValMax_eq_spectralNorm {n d : ℕ} [NeZero d] (M : Matrix (Fin n) (Fin d) ℝ) :
    singValMax M = Matrix.spectralNorm M := by
  rw [singValMax, Matrix.spectralNorm_eq_l2OpNorm]
  have hpsd := ProbabilityTheory.gramMatrix_posSemidef M
  have heq : hpsd.isHermitian.maxEigenvalue = ‖ProbabilityTheory.gramMatrix M‖ :=
    hpsd.l2_opNorm_eq_maxEigenvalue.symm
  rw [heq, ProbabilityTheory.gramMatrix_def]
  have hnorm_sq : ‖M‖ ^ 2 = ‖Mᵀ * M‖ := by
    rw [pow_two, ← Matrix.conjTranspose_eq_transpose_of_trivial M,
      Matrix.l2_opNorm_conjTranspose_mul_self]
  rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg M)]

lemma singValMin_nonneg {n d : ℕ} [NeZero d] (M : Matrix (Fin n) (Fin d) ℝ) :
    0 ≤ singValMin M :=
  Real.sqrt_nonneg _

lemma singValMin_le_singValMax {n d : ℕ} [NeZero d] (M : Matrix (Fin n) (Fin d) ℝ) :
    singValMin M ≤ singValMax M :=
  Real.sqrt_le_sqrt
    (ProbabilityTheory.gramMatrix_posSemidef M).isHermitian.minEigenvalue_le_maxEigenvalue

/-! ### 3. Local Power Functions and Exchangeable Correlation Matrices -/

/-- General asymptotic local power function $\pi(h, V) =
\mathbb{E}[\Phi(h \delta^{-1/2} - z_\alpha)]$, where $\delta = w^\top V w / n$. -/
noncomputable def localPower (h zα : ℝ) {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (V : Matrix (Fin n) (Fin n) ℝ) (w : Ω → Fin n → ℝ) : ℝ :=
  ∫ ω, stdNormalCdf (h / Real.sqrt (errorQuadStat V (w ω)) - zα) ∂P

/-- Exchangeable correlation matrix $V_{1, \rho} = (1 - \rho) I_n + \rho 1_n 1_n^\top$. -/
def exchangeableCorrMatrix (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - ρ) • (1 : Matrix (Fin n) (Fin n) ℝ) + ρ • Matrix.of (fun _ _ ↦ 1)

/-- Block-diagonal exchangeable correlation matrix
$\mathrm{diag}(V_{1,\rho_1}, \dots, V_{1,\rho_K})$ of total size `n`. -/
noncomputable def blockDiagCorrMatrix {K : ℕ} (blk : Fin K → ℕ)
    (ρ : Fin K → ℝ) : Matrix (Fin (∑ k : Fin K, blk k)) (Fin (∑ k : Fin K, blk k)) ℝ :=
  Matrix.of fun i j ↦
    let p := finSigmaFinEquiv.symm i
    let q := finSigmaFinEquiv.symm j
    if p.1 = q.1 then
      if i = j then 1 else ρ p.1
    else 0

/-- Exchangeable Gaussian asymptotic power function
$\pi(h, \rho) = \mathbb{E}[\Phi(h (\rho \chi_1^2 + 1 - \rho)^{-1/2} - z_\alpha)]$
written as an expectation over $Z \sim \mathcal{N}(0, 1)$ (equal to the $\chi_1^2$ expectation). -/
noncomputable def exchangeableLocalPower (h zα ρ : ℝ) : ℝ :=
  ∫ z : ℝ, stdNormalCdf (h / Real.sqrt (ρ * z ^ 2 + 1 - ρ) - zα) ∂gaussianReal 0 1

/-- Block-diagonal Gaussian asymptotic power function
$\pi(h, \rho_1, \dots, \rho_K, r_1, \dots, r_K)$. -/
noncomputable def blockExchangeableLocalPower {K : ℕ} (h zα : ℝ) (ρ r : Fin K → ℝ) : ℝ :=
  ∫ z : Fin K → ℝ,
    stdNormalCdf (h / Real.sqrt (∑ k : Fin K, r k * (ρ k * z k ^ 2 + 1 - ρ k)) - zα)
    ∂Measure.pi (fun _ ↦ gaussianReal 0 1)

lemma localPower_def (h zα : ℝ) {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (V : Matrix (Fin n) (Fin n) ℝ) (w : Ω → Fin n → ℝ) :
    localPower h zα P V w =
      ∫ ω, stdNormalCdf (h / Real.sqrt (errorQuadStat V (w ω)) - zα) ∂P := rfl

lemma exchangeableCorrMatrix_def (n : ℕ) (ρ : ℝ) :
    exchangeableCorrMatrix n ρ =
      (1 - ρ) • (1 : Matrix (Fin n) (Fin n) ℝ) + ρ • Matrix.of (fun _ _ ↦ 1) := rfl

lemma blockDiagCorrMatrix_def {K : ℕ} (blk : Fin K → ℕ) (ρ : Fin K → ℝ) :
    blockDiagCorrMatrix blk ρ =
      Matrix.of fun i j ↦
        let p := finSigmaFinEquiv.symm i
        let q := finSigmaFinEquiv.symm j
        if p.1 = q.1 then
          if i = j then 1 else ρ p.1
        else 0 := rfl

lemma exchangeableLocalPower_def (h zα ρ : ℝ) :
    exchangeableLocalPower h zα ρ =
      ∫ z : ℝ, stdNormalCdf (h / Real.sqrt (ρ * z ^ 2 + 1 - ρ) - zα) ∂gaussianReal 0 1 := rfl

lemma blockExchangeableLocalPower_def {K : ℕ} (h zα : ℝ) (ρ r : Fin K → ℝ) :
    blockExchangeableLocalPower h zα ρ r =
      ∫ z : Fin K → ℝ,
        stdNormalCdf (h / Real.sqrt (∑ k : Fin K, r k * (ρ k * z k ^ 2 + 1 - ρ k)) - zα)
        ∂Measure.pi (fun _ ↦ gaussianReal 0 1) := rfl

lemma exchangeableCorrMatrix_isSymm (n : ℕ) (ρ : ℝ) :
    (exchangeableCorrMatrix n ρ).IsSymm := by
  ext i j
  simp [exchangeableCorrMatrix, Matrix.one_apply, eq_comm]

lemma exchangeableCorrMatrix_isHermitian (n : ℕ) (ρ : ℝ) :
    (exchangeableCorrMatrix n ρ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact exchangeableCorrMatrix_isSymm n ρ

lemma exchangeableCorrMatrix_trace (n : ℕ) (ρ : ℝ) :
    (exchangeableCorrMatrix n ρ).trace = n := by
  simp only [exchangeableCorrMatrix, Matrix.trace, Matrix.diag, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one, Matrix.of_apply,
    sub_add_cancel, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma exchangeableCorrMatrix_dotProduct_mulVec (n : ℕ) (ρ : ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (exchangeableCorrMatrix n ρ *ᵥ x) =
      (1 - ρ) * (x ⬝ᵥ x) + ρ * (∑ i : Fin n, x i) ^ 2 := by
  have h1 : x ⬝ᵥ ((Matrix.of fun _ _ : Fin n ↦ (1 : ℝ)) *ᵥ x) = (∑ i : Fin n, x i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, sq, Finset.sum_mul]
  simp only [exchangeableCorrMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, Matrix.one_mulVec, smul_eq_mul, h1]

lemma exchangeableCorrMatrix_posDef {n : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) : (exchangeableCorrMatrix n ρ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (exchangeableCorrMatrix_isHermitian n ρ) ?_
  intro x hx
  simp only [star_trivial]
  rw [exchangeableCorrMatrix_dotProduct_mulVec]
  have hdot_pos : 0 < x ⬝ᵥ x := by
    rcases Function.ne_iff.mp hx with ⟨i, hi⟩
    refine lt_of_lt_of_le (sq_pos_iff.mpr hi) ?_
    simpa [dotProduct, sq] using
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
  have h1 : 0 < (1 - ρ) * (x ⬝ᵥ x) := mul_pos (sub_pos.mpr hρ1) hdot_pos
  have h2 : 0 ≤ ρ * (∑ i : Fin n, x i) ^ 2 := mul_nonneg hρ0 (sq_nonneg _)
  linarith

lemma minEigenvalue_ge_of_forall_dotProduct {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {c : ℝ} (hc : ∀ x : Fin n → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x) :
    c ≤ hA.minEigenvalue := by
  obtain ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
  rw [← hi]
  set v : Fin n → ℝ := (hA.eigenvectorBasis i).ofLp
  have hv_norm : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.norm_eq_one i
  have hv_dot : v ⬝ᵥ v = 1 := by
    have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
    have hv_eq : WithLp.toLp 2 v = hA.eigenvectorBasis i := rfl
    rw [← hsq, hv_eq, hv_norm, one_pow]
  have hmul : A *ᵥ v = hA.eigenvalues i • v := hA.mulVec_eigenvectorBasis i
  have hle := hc v
  rw [hmul, dotProduct_smul, smul_eq_mul, hv_dot, mul_one, mul_one] at hle
  exact hle

lemma maxEigenvalue_le_of_forall_dotProduct {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {C : ℝ} (hC : ∀ x : Fin n → ℝ, x ⬝ᵥ A *ᵥ x ≤ C * (x ⬝ᵥ x)) :
    hA.maxEigenvalue ≤ C := by
  obtain ⟨i, hi⟩ := hA.isGreatest_range_eigenvalues_maxEigenvalue.1
  rw [← hi]
  set v : Fin n → ℝ := (hA.eigenvectorBasis i).ofLp
  have hv_norm : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.norm_eq_one i
  have hv_dot : v ⬝ᵥ v = 1 := by
    have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
    have hv_eq : WithLp.toLp 2 v = hA.eigenvectorBasis i := rfl
    rw [← hsq, hv_eq, hv_norm, one_pow]
  have hmul : A *ᵥ v = hA.eigenvalues i • v := hA.mulVec_eigenvectorBasis i
  have hle := hC v
  rw [hmul, dotProduct_smul, smul_eq_mul, hv_dot, mul_one, mul_one] at hle
  exact hle

lemma exchangeableCorrMatrix_minEigenvalue_ge {n : ℕ} [NeZero n] {ρ : ℝ} (hρ0 : 0 ≤ ρ) :
    1 - ρ ≤ (exchangeableCorrMatrix_isHermitian n ρ).minEigenvalue := by
  refine minEigenvalue_ge_of_forall_dotProduct (exchangeableCorrMatrix_isHermitian n ρ)
    fun x ↦ ?_
  rw [exchangeableCorrMatrix_dotProduct_mulVec]
  linarith [mul_nonneg hρ0 (sq_nonneg (∑ i : Fin n, x i))]

lemma exchangeableCorrMatrix_minEigenvalue_eq {n : ℕ} [NeZero n] {ρ : ℝ} (hρ0 : 0 ≤ ρ) :
    2 ≤ n → (exchangeableCorrMatrix_isHermitian n ρ).minEigenvalue = 1 - ρ := by
  intro hn2
  refine le_antisymm ?_ (exchangeableCorrMatrix_minEigenvalue_ge hρ0)
  let x : Fin n → ℝ := fun i ↦ if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then -1 else 0
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hdot : x ⬝ᵥ x = 2 := by
    simp only [dotProduct, x]
    rw [Finset.sum_eq_add_of_mem i0 i1 (Finset.mem_univ _) (Finset.mem_univ _) h01]
    · simp [i0, i1]; norm_num
    · intro k _ ⟨hk0, hk1⟩
      have hk0' : (k : ℕ) ≠ 0 := fun h ↦ hk0 (Fin.ext h)
      have hk1' : (k : ℕ) ≠ 1 := fun h ↦ hk1 (Fin.ext h)
      simp [hk0', hk1']
  have hsum : ∑ i : Fin n, x i = 0 := by
    simp only [x]
    rw [Finset.sum_eq_add_of_mem i0 i1 (Finset.mem_univ _) (Finset.mem_univ _) h01]
    · simp [i0, i1]
    · intro k _ ⟨hk0, hk1⟩
      have hk0' : (k : ℕ) ≠ 0 := fun h ↦ hk0 (Fin.ext h)
      have hk1' : (k : ℕ) ≠ 1 := fun h ↦ hk1 (Fin.ext h)
      simp [hk0', hk1']
  have hquad := (exchangeableCorrMatrix_isHermitian n ρ).minEigenvalue_mul_dotProduct_le x
  rw [exchangeableCorrMatrix_dotProduct_mulVec, hdot, hsum, zero_pow two_ne_zero, mul_zero,
    add_zero] at hquad
  linarith

/-! ### 4. Assumption 1 (`RegularityConditions`) and Structural Consequences -/

/-- Assumption 1 for random-design linear regression
with sub-Gaussian errors $\varepsilon = \sigma V^{1/2} w$ and sub-Gaussian regressors
$X = Z \Sigma^{1/2}$ indexed by sample size $n \ge n_0$. -/
structure RegularityConditions
    (n₀ : ℕ) (d : ℕ → ℕ)
    {Ω : ℕ → Type*} [mΩ : ∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n))
    (V : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (SigmaX : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ)
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (d n)) ℝ)
    (w : ∀ n, Ω n → Fin n → ℝ)
    (σ : ℕ → ℝ) (K_w K_z V_lo V_up : ℝ) : Prop where
  /-- Initial threshold sample size is positive ($n_0 \ge 1$). -/
  n₀_pos : 1 ≤ n₀
  /-- `P n` is a probability measure for every $n \ge n_0$. -/
  prob : ∀ n, n₀ ≤ n → IsProbabilityMeasure (P n)
  /-- Predictor dimension is positive ($d_n \ge 1$) for every $n \ge n_0$. -/
  d_pos : ∀ n, n₀ ≤ n → 0 < d n
  /-- Asymptotic dimension growth $d_n / \sqrt{n} \to 0$ as $n \to \infty$. -/
  d_o_sqrt : Tendsto (fun n : ℕ ↦ (d n : ℝ) / Real.sqrt n) atTop (𝓝 0)
  /-- Positive sub-Gaussian bound $K_w > 0$ on error innovations. -/
  K_w_pos : 0 < K_w
  /-- Positive sub-Gaussian bound $K_z > 0$ on covariate innovations. -/
  K_z_pos : 0 < K_z
  /-- Positive lower heteroskedasticity bound $V_{\mathrm{lo}} > 0$. -/
  V_lo_pos : 0 < V_lo
  /-- Positive upper heteroskedasticity bound $V_{\mathrm{up}} > 0$. -/
  V_up_pos : 0 < V_up
  /-- Positive scale factor $\sigma_n > 0$ for every $n \ge n_0$. -/
  σ_pos : ∀ n, n₀ ≤ n → 0 < σ n
  /-- Correlation matrix $V_n \in \mathbb{R}^{n \times n}$ is positive definite. -/
  V_posDef : ∀ n, n₀ ≤ n → (V n).PosDef
  /-- Trace normalization $\mathrm{tr}(V_n) = n$. -/
  V_trace : ∀ n, n₀ ≤ n → (V n).trace = (n : ℝ)
  /-- Covariate covariance matrix $\Sigma_n \in \mathbb{R}^{d_n \times d_n}$ is positive
  definite. -/
  SigmaX_posDef : ∀ n, n₀ ≤ n → (SigmaX n).PosDef
  /-- Measurability of $w_n$. -/
  w_meas : ∀ n, n₀ ≤ n → Measurable (w n)
  /-- Mutual independence of coordinates $(w_{n,i})_{i=1}^n$. -/
  w_indep : ∀ n, n₀ ≤ n → iIndepFun (fun i ω ↦ w n ω i) (P n)
  /-- Zero mean $\mathbb{E}[w_{n,i}] = 0$. -/
  w_mean : ∀ n, n₀ ≤ n → ∀ i : Fin n, ∫ ω, w n ω i ∂(P n) = 0
  /-- Unit variance $\mathrm{var}(w_{n,i}) = 1$. -/
  w_var : ∀ n, n₀ ≤ n → ∀ i : Fin n, Var[fun ω ↦ w n ω i; P n] = 1
  /-- Uniform $\psi_2$-Orlicz bound $\max_i \|w_{n,i}\|_{\psi_2} \le K_w$ (extended Luxemburg
  norm, ruling out infinite-Orlicz heavy tails). -/
  w_psi2 : ∀ n, n₀ ≤ n → ∀ i : Fin n,
    MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 2)
      (fun ω ↦ w n ω i) (P n) ≤ ENNReal.ofReal K_w
  /-- Measurability of $Z_n$. -/
  Z_meas : ∀ n, n₀ ≤ n → Measurable (Z n)
  /-- Mutual independence of all entries $(Z_{n,ij})_{i,j}$. -/
  Z_indep : ∀ n, n₀ ≤ n →
    iIndepFun (fun p : Fin n × Fin (d n) ↦ fun ω ↦ Z n ω p.1 p.2) (P n)
  /-- Zero mean $\mathbb{E}[Z_{n,ij}] = 0$. -/
  Z_mean : ∀ n, n₀ ≤ n → ∀ i : Fin n, ∀ j : Fin (d n), ∫ ω, Z n ω i j ∂(P n) = 0
  /-- Unit variance $\mathrm{var}(Z_{n,ij}) = 1$. -/
  Z_var : ∀ n, n₀ ≤ n → ∀ i : Fin n, ∀ j : Fin (d n), Var[fun ω ↦ Z n ω i j; P n] = 1
  /-- Uniform $\psi_2$-Orlicz bound $\max_{i,j} \|Z_{n,ij}\|_{\psi_2} \le K_z$ (extended
  Luxemburg norm, ruling out infinite-Orlicz heavy tails). -/
  Z_psi2 : ∀ n, n₀ ≤ n → ∀ i : Fin n, ∀ j : Fin (d n),
    MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 2)
      (fun ω ↦ Z n ω i j) (P n) ≤ ENNReal.ofReal K_z
  /-- Independence between $Z_n$ and $w_n$. -/
  indep_Z_w : ∀ n, n₀ ≤ n → IndepFun (Z n) (w n) (P n)
  /-- Almost-sure nonsingularity $\mathbb{P}(Z_n^\top Z_n\ \text{is singular}) = 0$. -/
  gramZ_nonsing_ae : ∀ n, n₀ ≤ n →
    P n {ω | ¬ IsUnit (ProbabilityTheory.gramMatrix (Z n ω))} = 0
  /-- Uniform variance bounds
  $V_{\mathrm{lo}} \le \mathrm{var}(\varepsilon_{n,i}) \le V_{\mathrm{up}}$
  on $\varepsilon_n = \sigma_n V_n^{1/2} w_n$. -/
  var_eps_bounds : ∀ n, n₀ ≤ n → ∀ i : Fin n,
    let ε := fun ω ↦ σ n • (CFC.sqrt (V n) *ᵥ w n ω)
    V_lo ≤ Var[fun ω ↦ ε ω i; P n] ∧ Var[fun ω ↦ ε ω i; P n] ≤ V_up
  /-- Almost-sure nondegeneracy $\mathbb{P}(\widehat{\sigma}^2 = 0) = 0$. -/
  sigmaHatSq_ae_ne_zero : ∀ n, n₀ ≤ n →
    let ε := fun ω ↦ σ n • (CFC.sqrt (V n) *ᵥ w n ω)
    let X := fun ω ↦ Z n ω * CFC.sqrt (SigmaX n)
    P n {ω | olsSigmaHatSq (X ω) (ε ω) = 0} = 0

namespace RegularityConditions

section Consequences

variable {n₀ : ℕ} {d : ℕ → ℕ} {Ω : ℕ → Type*} [mΩ : ∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} {V : ∀ n, Matrix (Fin n) (Fin n) ℝ}
  {SigmaX : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ}
  {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (d n)) ℝ}
  {w : ∀ n, Ω n → Fin n → ℝ}
  {σ : ℕ → ℝ} {K_w K_z V_lo V_up : ℝ}

/-- From $\mathbb{P}(Z_n^\top Z_n \text{ singular}) = 0$ and $\mathbb{P}(\widehat{\sigma}^2 = 0)
= 0$, every $n \ge n_0$ necessarily satisfies $d_n < n$. -/
theorem d_lt (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up)
    {n : ℕ} (hn : n₀ ≤ n) : d n < n := by
  have : IsProbabilityMeasure (P n) := h.prob n hn
  by_contra hge
  rw [not_lt] at hge
  rcases eq_or_lt_of_le hge with h_eq | h_gt
  · have h_all : {ω | olsSigmaHatSq (Z n ω * CFC.sqrt (SigmaX n))
        (σ n • (CFC.sqrt (V n) *ᵥ w n ω)) = 0} = Set.univ := by
      ext ω
      simp only [Set.mem_univ, iff_true, Set.mem_ofPred_eq]
      dsimp only [olsSigmaHatSq]
      have hden : (n : ℝ) - (d n : ℝ) = 0 :=
        sub_eq_zero.mpr (congrArg (Nat.cast : ℕ → ℝ) h_eq)
      rw [hden, div_zero]
    have h0 := h.sigmaHatSq_ae_ne_zero n hn
    dsimp only at h0
    rw [h_all, measure_univ] at h0
    exact one_ne_zero h0
  · have h_all : {ω | ¬ IsUnit (ProbabilityTheory.gramMatrix (Z n ω))} = Set.univ := by
      ext ω
      simp only [Set.mem_univ, iff_true, Set.mem_ofPred_eq]
      intro hunit
      have hr1 : (ProbabilityTheory.gramMatrix (Z n ω)).rank = d n := by
        simpa using Matrix.rank_of_isUnit _ hunit
      have hr2 : (ProbabilityTheory.gramMatrix (Z n ω)).rank ≤ n := by
        rw [ProbabilityTheory.gramMatrix_def]
        exact (Matrix.rank_mul_le_right _ _).trans (by
          simpa [Fintype.card_fin] using Matrix.rank_le_card_height (Z n ω))
      omega
    have h0 := h.gramZ_nonsing_ae n hn
    rw [h_all, measure_univ] at h0
    exact one_ne_zero h0

/-- For every $n \ge n_0$, `V_lo ≤ V_up`. -/
theorem V_lo_le_V_up (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up) :
    V_lo ≤ V_up := by
  have hn1 : 0 < n₀ := h.n₀_pos
  have hbnd := h.var_eps_bounds n₀ le_rfl ⟨0, hn1⟩
  exact hbnd.1.trans hbnd.2

/-- Each error entry satisfies $\mathrm{var}(\varepsilon_{n,i}) = \sigma_n^2 (V_n)_{ii}$ when
$w_{n,k}$ are pairwise independent square-integrable with zero mean and unit variance. -/
theorem var_eps_eq (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up)
    {n : ℕ} (hn : n₀ ≤ n) (i : Fin n) :
    Var[fun ω ↦ (σ n • (CFC.sqrt (V n) *ᵥ w n ω)) i; P n] = (σ n) ^ 2 * V n i i := by
  have : IsProbabilityMeasure (P n) := h.prob n hn
  have hw_m : ∀ k : Fin n, Measurable (fun ω ↦ w n ω k) := fun k ↦
    (measurable_pi_apply k).comp (h.w_meas n hn)
  have hw_mem2 : ∀ k : Fin n, MemLp (fun ω ↦ w n ω k) 2 (P n) := fun k ↦
    ProbabilityTheory.memLp_two_of_variance_ne_zero (hw_m k).aestronglyMeasurable
      (by rw [h.w_var n hn k]; exact one_ne_zero)
  have hw_sq_int : ∀ k : Fin n, Integrable (fun ω ↦ w n ω k ^ 2) (P n) := fun k ↦
    (hw_mem2 k).integrable_sq
  have hw_int : ∀ k : Fin n, Integrable (fun ω ↦ w n ω k) (P n) := fun k ↦
    (hw_mem2 k).integrable one_le_two
  have hw_es2 : ∀ k : Fin n, ∫ ω, w n ω k ^ 2 ∂(P n) = 1 := fun k ↦ by
    have hv := ProbabilityTheory.variance_eq_sub (hw_mem2 k)
    rw [h.w_var n hn k, h.w_mean n hn k, zero_pow two_ne_zero, sub_zero] at hv
    simpa [Pi.pow_apply] using hv.symm
  have hw_prod_int : ∀ k l : Fin n, k ≠ l →
      Integrable (fun ω ↦ w n ω k * w n ω l) (P n) := fun k l hkl ↦
    ((h.w_indep n hn).indepFun hkl).integrable_mul (hw_int k) (hw_int l)
  have hw_prod_eq : ∀ k l : Fin n, k ≠ l →
      ∫ ω, w n ω k * w n ω l ∂(P n) = 0 := fun k l hkl ↦ by
    rw [((h.w_indep n hn).indepFun hkl).integral_fun_mul_eq_mul_integral
      (hw_int k).aestronglyMeasurable (hw_int l).aestronglyMeasurable,
      h.w_mean n hn k, zero_mul]
  let S := CFC.sqrt (V n)
  have hS_sym : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (h.V_posDef n hn).posDef_cfc_sqrt.isHermitian.eq]
  have hS_sq : S * S = V n := CFC.sqrt_mul_sqrt_self (V n) (h.V_posDef n hn).posSemidef.nonneg
  have hlin_mem2 : MemLp (fun ω ↦ ∑ k : Fin n, S i k * w n ω k) 2 (P n) := by
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction with
    | empty => simp
    | @insert k s hks ih =>
      simp_rw [Finset.sum_insert hks]
      exact ((hw_mem2 k).const_mul (S i k)).add ih
  have heps_eq : (fun ω ↦ (σ n • (S *ᵥ w n ω)) i) =
      fun ω ↦ σ n * ∑ k : Fin n, S i k * w n ω k := by
    ext ω; simp [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  rw [heps_eq, ProbabilityTheory.variance_const_mul (σ n) (fun ω ↦ ∑ k : Fin n, S i k * w n ω k)]
  have hmean0 : ∫ ω, (∑ k : Fin n, S i k * w n ω k) ∂(P n) = 0 := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ (hw_int k).const_mul _]
    simp [integral_const_mul, h.w_mean n hn]
  have hv_sum : Var[fun ω ↦ ∑ k : Fin n, S i k * w n ω k; P n] =
      ∑ k : Fin n, (S i k) ^ 2 := by
    rw [ProbabilityTheory.variance_eq_sub hlin_mem2, hmean0, zero_pow two_ne_zero, sub_zero]
    have hsq_exp : (fun ω ↦ (∑ k : Fin n, S i k * w n ω k) ^ 2) =
        fun ω ↦ ∑ k : Fin n, ∑ l : Fin n, (S i k * S i l) * (w n ω k * w n ω l) := by
      ext ω; rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    simp only [Pi.pow_apply, hsq_exp]
    rw [integral_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ ?_]
    · calc
        ∑ k : Fin n, ∫ ω, (∑ l : Fin n, S i k * S i l * (w n ω k * w n ω l)) ∂(P n)
            = ∑ k : Fin n, ∑ l : Fin n,
                (S i k * S i l) * ∫ ω, w n ω k * w n ω l ∂(P n) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [integral_finsetSum Finset.univ fun l _ ↦ ?_]
              · exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
              · by_cases hkl : k = l
                · subst hkl; simpa only [← sq] using (hw_sq_int k).const_mul _
                · exact (hw_prod_int k l hkl).const_mul _
        _ = ∑ k : Fin n, (S i k) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_eq_single k]
              · have hsq_k : ∫ ω, w n ω k * w n ω k ∂(P n) = 1 := by
                  simpa [sq] using hw_es2 k
                rw [hsq_k, mul_one, sq]
              · intro l _ hlk
                rw [hw_prod_eq k l (Ne.symm hlk), mul_zero]
              · intro hk; exact absurd (Finset.mem_univ k) hk
    · by_cases hkl : k = l
      · subst hkl; simpa only [← sq] using (hw_sq_int k).const_mul _
      · exact (hw_prod_int k l hkl).const_mul _
  have hVii : ∑ k : Fin n, S i k ^ 2 = V n i i := by
    have hmul := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i i) hS_sq
    rw [Matrix.mul_apply] at hmul
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hmul
    have hki : S k i = S i k := by
      simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i k) hS_sym
    rw [hki, sq]
  rw [hv_sum, hVii]

/-- Average variance bounds $V_{\mathrm{lo}} \le \sigma_n^2 \le V_{\mathrm{up}}$ for all
$n \ge n_0$. -/
theorem sq_sigma_mem_Icc (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up)
    {n : ℕ} (hn : n₀ ≤ n) :
    V_lo ≤ σ n ^ 2 ∧ σ n ^ 2 ≤ V_up := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le h.n₀_pos hn)
  have hsum : ∑ i : Fin n, (σ n ^ 2 * V n i i) = n * σ n ^ 2 := by
    rw [← Finset.mul_sum]
    have htr : ∑ i : Fin n, V n i i = (V n).trace := rfl
    rw [htr, h.V_trace n hn, mul_comm]
  have hlo : n * V_lo ≤ ∑ i : Fin n, (σ n ^ 2 * V n i i) := by
    calc
      (n : ℝ) * V_lo = ∑ _i : Fin n, V_lo := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin n, (σ n ^ 2 * V n i i) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← h.var_eps_eq hn i]
            exact (h.var_eps_bounds n hn i).1
  have hhi : ∑ i : Fin n, (σ n ^ 2 * V n i i) ≤ n * V_up := by
    calc
      ∑ i : Fin n, (σ n ^ 2 * V n i i) ≤ ∑ _i : Fin n, V_up := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← h.var_eps_eq hn i]
            exact (h.var_eps_bounds n hn i).2
      _ = (n : ℝ) * V_up := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum] at hlo hhi
  exact ⟨le_of_mul_le_mul_left hlo hn_pos, le_of_mul_le_mul_left hhi hn_pos⟩

/-- Diagonal bound $(V_n)_{ii} \le V_{\mathrm{up}} / V_{\mathrm{lo}}$ for all $n \ge n_0$. -/
theorem diag_V_le (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up)
    {n : ℕ} (hn : n₀ ≤ n) (i : Fin n) :
    V n i i ≤ V_up / V_lo := by
  have hsig := h.sq_sigma_mem_Icc hn
  have hvar := h.var_eps_bounds n hn i
  dsimp only at hvar
  rw [h.var_eps_eq hn i] at hvar
  have hsig_pos : 0 < σ n ^ 2 := sq_pos_of_pos (h.σ_pos n hn)
  calc
    V n i i = (σ n ^ 2 * V n i i) / σ n ^ 2 := (mul_div_cancel_left₀ (V n i i) hsig_pos.ne').symm
    _ ≤ V_up / V_lo := div_le_div₀ h.V_up_pos.le hvar.2 h.V_lo_pos hsig.1

/-- Since $\mathrm{tr}(V_n) = n$ and $n \ge 1$, $\lambda_{\min}(V_n) \le 1$. -/
theorem minEigenvalue_V_le_one (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up)
    {n : ℕ} [NeZero n] (hn : n₀ ≤ n) :
    (h.V_posDef n hn).isHermitian.minEigenvalue ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsum : ∑ i : Fin n, (h.V_posDef n hn).isHermitian.eigenvalues i = (V n).trace := by
    simpa [Matrix.trace] using (h.V_posDef n hn).isHermitian.trace_eq_sum_eigenvalues.symm
  have hle : (n : ℝ) * (h.V_posDef n hn).isHermitian.minEigenvalue ≤ (n : ℝ) := by
    calc
      (n : ℝ) * (h.V_posDef n hn).isHermitian.minEigenvalue
          = ∑ _i : Fin n, (h.V_posDef n hn).isHermitian.minEigenvalue := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin n, (h.V_posDef n hn).isHermitian.eigenvalues i :=
            Finset.sum_le_sum fun i _ ↦ (h.V_posDef n hn).isHermitian.minEigenvalue_le_eigenvalues i
      _ = (V n).trace := hsum
      _ = (n : ℝ) := h.V_trace n hn
  nlinarith

/-- Since $V_n$ is positive definite with $\mathrm{tr}(V_n) = n$, $\lambda_{\max}(V_n) \le n$. -/
theorem maxEigenvalue_V_le_card (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up)
    {n : ℕ} [NeZero n] (hn : n₀ ≤ n) :
    (h.V_posDef n hn).isHermitian.maxEigenvalue ≤ (n : ℝ) := by
  rw [← h.V_trace n hn, Matrix.IsHermitian.maxEigenvalue_def]
  exact (h.V_posDef n hn).posSemidef.eigenvalues₀_zero_le_trace

/-- Under Assumption 1(v), $\mathbb{P}(\varepsilon_n = 0) = 0$ for all $n \ge n_0$. -/
theorem ae_eps_ne_zero (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up)
    {n : ℕ} (hn : n₀ ≤ n) :
    P n {ω | σ n • (CFC.sqrt (V n) *ᵥ w n ω) = 0} = 0 := by
  have hsub : {ω | σ n • (CFC.sqrt (V n) *ᵥ w n ω) = 0} ⊆
      {ω | olsSigmaHatSq (Z n ω * CFC.sqrt (SigmaX n))
        (σ n • (CFC.sqrt (V n) *ᵥ w n ω)) = 0} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hω, olsSigmaHatSq, ProbabilityTheory.olsObjective_def,
      ProbabilityTheory.multipleOlsEstimate_def, Matrix.mulVec_zero, Matrix.mulVec_zero,
      Matrix.mulVec_zero]
    simp
  exact measure_mono_null hsub (h.sigmaHatSq_ae_ne_zero n hn)

end Consequences

end RegularityConditions

end Papers.arxiv_2410_05567


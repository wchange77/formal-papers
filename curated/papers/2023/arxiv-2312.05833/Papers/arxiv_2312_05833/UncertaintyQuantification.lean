module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Pilipovsky, Panagiotis Tsiotras,
   "Data-Driven Robust Covariance Control for Uncertain Linear Systems", arXiv:2312.05833 (v1),
   https://arxiv.org/abs/2312.05833. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Papers.arxiv_2312_05833.MaximumLikelihood
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared
public import TauCeti.Probability.Quantile

/-!
# Uncertainty Quantification for Data-Driven Robust Covariance Control

This module formalizes Subsection 4.2 and Appendices D–F of Joshua Pilipovsky and Panagiotis
Tsiotras, *"Data-Driven Robust Covariance Control for Uncertain Linear Systems"*
(`arXiv:2312.05833v1`), covering vectorized MLE and constrained Fisher Information Matrix (FIM)
error covariance propagation, exact Gaussian pushforward laws for the MLE estimation error,
high-probability chi-squared spectral ambiguity sets, and the singular-covariance regularized
spectrum limit and probabilistic error bound under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_05833.vec_dotProduct_one_kronecker_mulVec`,
  `Papers.arxiv_2312_05833.vecMLEObj`, `Papers.arxiv_2312_05833.vecMLEConstraint`,
  `Papers.arxiv_2312_05833.mleErrorCov`,
  `Papers.arxiv_2312_05833.constrainedFIM_proj_eq_mleErrorCov`,
  `Papers.arxiv_2312_05833.vec_sub_mleNoiseEst_eq_kronecker_mulVec`,
  `Papers.arxiv_2312_05833.dataProj_kronecker_cov_propagation`: vectorized MLE and constrained
  FIM error covariance $\Sigma_\Delta = S^\dagger S \otimes \Sigma_\xi$.
- `Papers.arxiv_2312_05833.chiSqInvCdf`, `Papers.arxiv_2312_05833.chiInvCdf`,
  `Papers.arxiv_2312_05833.ambiguityRadius`,
  `Papers.arxiv_2312_05833.ellipsoidalUncertaintySet`,
  `Papers.arxiv_2312_05833.frobeniusUncertaintySet`,
  `Papers.arxiv_2312_05833.spectralUncertaintySet`,
  `Papers.arxiv_2312_05833.prop_ambiguity_sets_inclusion`,
  `Papers.arxiv_2312_05833.prop_ambiguity_sets_prob_ge`,
  `Papers.arxiv_2312_05833.gaussianErrorMeasure`,
  `Papers.arxiv_2312_05833.gaussianErrorMeasure_spectralUncertaintySet_ge`: chi-squared quantiles
  and $(1-\delta)$-confidence spectral ambiguity sets.
- `Papers.arxiv_2312_05833.cfc_sqrt_kronecker_of_posSemidef`,
  `Papers.arxiv_2312_05833.cfc_sqrt_dataProj_eq`,
  `Papers.arxiv_2312_05833.map_mleError_gaussianErrorMeasure`,
  `Papers.arxiv_2312_05833.map_sub_mleNoiseEst_gaussianErrorMeasure`: Lemma 1 exact Gaussian
  pushforward law of $\Delta\Xi_{0,T} = \Xi_{0,T} - \Xi_{0,T}^\star$.
- `Papers.arxiv_2312_05833.mleNoiseErrorBound`, `Papers.arxiv_2312_05833.regularizedErrorCov`,
  `Papers.arxiv_2312_05833.minEigenvalue_inv_regularizedErrorCov`,
  `Papers.arxiv_2312_05833.ambiguityRadius_regularizedErrorCov`,
  `Papers.arxiv_2312_05833.tendsto_ambiguityRadius_regularizedErrorCov`,
  `Papers.arxiv_2312_05833.norm_mleError_le_mleNoiseErrorBound`,
  `Papers.arxiv_2312_05833.gaussianErrorMeasure_mleErrorCov_frobeniusUncertaintySet_ge`,
  `Papers.arxiv_2312_05833.gaussianErrorMeasure_mleErrorCov_spectralUncertaintySet_ge`:
  regularized covariance spectrum limit, direct error bound $\rho = \|\Sigma_\xi^{1/2}\|
  \chi_{nT, 1-\delta}$, and unconditional singular-covariance probabilistic Corollary 2 guarantees.

## Source correspondence

- Subsection 4.2 and Appendices D–F:
  Equation (22), Lemma 1,
  Proposition 1, Corollary 2.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped Matrix MatrixOrder Kronecker ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2312_05833

/-! ### Subsection 4.2 & Appendix D: Vectorized MLE and Constrained FIM Error Covariance -/

section VectorizedMLEAndFIM

variable {m n : Type*} [Fintype m] [Fintype n] {T : ℕ}

/-- For $\Xi_{0,T} \in \mathbb{R}^{n \times T}$ and $M \in \mathbb{R}^{n \times n}$,
$\mathrm{vec}(\Xi_{0,T})^\intercal (I_T \otimes M) \mathrm{vec}(\Xi_{0,T}) =
\mathrm{tr}(\Xi_{0,T}^\intercal M \Xi_{0,T})$. -/
theorem vec_dotProduct_one_kronecker_mulVec (Ξ₀ : Matrix n (Fin T) ℝ) (M : Matrix n n ℝ) :
    Ξ₀.vec ⬝ᵥ ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ M) *ᵥ Ξ₀.vec = (Ξ₀ᵀ * M * Ξ₀).trace := by
  rw [← Matrix.vec_mul_eq_mulVec M Ξ₀, Matrix.vec_dotProduct_vec, Matrix.mul_assoc]

/-- The constrained MLE error covariance $\Sigma_\Delta := S^\dagger S \otimes \Sigma_\xi$. -/
def mleErrorCov (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ)
    (S_ξ : Matrix n n ℝ) : Matrix (Fin T × n) (Fin T × n) ℝ := dataProj U₀ X₀ ⊗ₖ S_ξ

/-- Definitional expansion of `mleErrorCov`. -/
theorem mleErrorCov_def (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ)
    (S_ξ : Matrix n n ℝ) : mleErrorCov U₀ X₀ S_ξ = dataProj U₀ X₀ ⊗ₖ S_ξ := by rfl

section DecidableNFIM

variable [DecidableEq n]

/-- Vectorized quadratic MLE cost $\frac{1}{2} \xi^\intercal (I_T \otimes \Sigma_\xi^{-1}) \xi$. -/
def vecMLEObj (S_ξ : Matrix n n ℝ) (ξ : Fin T × n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (ξ ⬝ᵥ ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ S_ξ⁻¹) *ᵥ ξ)

/-- Definitional expansion of `vecMLEObj`. -/
theorem vecMLEObj_def (S_ξ : Matrix n n ℝ) (ξ : Fin T × n → ℝ) :
    vecMLEObj S_ξ ξ =
      (1 / 2 : ℝ) * (ξ ⬝ᵥ ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ S_ξ⁻¹) *ᵥ ξ) := by rfl

/-- Vectorized consistency constraint residual $C(\xi) := (\Gamma \otimes I_n)\xi -
\mathrm{vec}(\Lambda)$. -/
def vecMLEConstraint (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ : Matrix n (Fin T) ℝ)
    (ξ : Fin T × n → ℝ) : Fin T × n → ℝ :=
  (consistencyProj U₀ X₀ ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ ξ - (mleNoiseEst U₀ X₀ X₁).vec

/-- Definitional expansion of `vecMLEConstraint`. -/
theorem vecMLEConstraint_def (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ : Matrix n (Fin T) ℝ)
    (ξ : Fin T × n → ℝ) :
    vecMLEConstraint U₀ X₀ X₁ ξ =
      (consistencyProj U₀ X₀ ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ ξ - (mleNoiseEst U₀ X₀ X₁).vec := by rfl

/-- Evaluating `vecMLEObj S_ξ` on $\xi = \mathrm{vec}(\Xi_{0,T})$ recovers the matrix trace cost. -/
theorem vecMLEObj_vec_eq (S_ξ : Matrix n n ℝ) (Ξ₀ : Matrix n (Fin T) ℝ) :
    vecMLEObj S_ξ Ξ₀.vec = (1 / 2 : ℝ) * (Ξ₀ᵀ * S_ξ⁻¹ * Ξ₀).trace := by
  rw [vecMLEObj_def, vec_dotProduct_one_kronecker_mulVec]

/-- Evaluating `vecMLEConstraint U₀ X₀ X₁` on $\xi = \mathrm{vec}(\Xi_{0,T})$ equals
$-\mathrm{vec}((X_{1,T} - \Xi_{0,T})\Gamma)$. -/
theorem vecMLEConstraint_vec_eq (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ) :
    vecMLEConstraint U₀ X₀ X₁ Ξ₀.vec = -((X₁ - Ξ₀) * consistencyProj U₀ X₀).vec := by
  rw [vecMLEConstraint_def, Matrix.kronecker_mulVec_vec, Matrix.one_mul,
    transpose_consistencyProj, mleNoiseEst_def, ← Matrix.vec_sub, ← Matrix.sub_mul,
    ← neg_sub X₁ Ξ₀, Matrix.neg_mul, Matrix.vec_neg]

/-- The vectorized constraint $C(\mathrm{vec}(\Xi_{0,T})) = 0$ is equivalent to
`IsDataConsistent U₀ X₀ X₁ Ξ₀`. -/
@[simp, grind =]
theorem vecMLEConstraint_vec_eq_zero_iff
    (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ) :
    vecMLEConstraint U₀ X₀ X₁ Ξ₀.vec = 0 ↔ IsDataConsistent U₀ X₀ X₁ Ξ₀ := by
  rw [vecMLEConstraint_vec_eq, neg_eq_zero, Matrix.vec_eq_zero_iff, isDataConsistent_iff]

/-- When $J = \Gamma \otimes I_n$ and $\mathcal{I}^{-1} = I_T \otimes \Sigma_\xi$,
$J \mathcal{I}^{-1} J^\intercal = \Gamma \otimes \Sigma_\xi$. -/
theorem consistencyProj_kronecker_mul_inv_fim_mul_transpose
    (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) (S_ξ : Matrix n n ℝ) :
    (consistencyProj U₀ X₀ ⊗ₖ (1 : Matrix n n ℝ)) *
        ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ S_ξ) *
        (consistencyProj U₀ X₀ ⊗ₖ (1 : Matrix n n ℝ))ᵀ = consistencyProj U₀ X₀ ⊗ₖ S_ξ := by
  rw [Matrix.transpose_kronecker, Matrix.transpose_one, transpose_consistencyProj,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    consistencyProj_mul_self, Matrix.one_mul, Matrix.mul_one]

/-- For $\Sigma_\xi \succ 0$, the Moore–Penrose pseudoinverse of $\Gamma \otimes \Sigma_\xi$ is
$\Gamma \otimes \Sigma_\xi^{-1}$. -/
theorem isMoorePenroseInverse_consistencyProj_kronecker
    (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) {S_ξ : Matrix n n ℝ} (hS : S_ξ.PosDef) :
    Matrix.IsMoorePenroseInverse
      (consistencyProj U₀ X₀ ⊗ₖ S_ξ) (consistencyProj U₀ X₀ ⊗ₖ S_ξ⁻¹) := by
  have hdet : IsUnit S_ξ.det := (Matrix.isUnit_iff_isUnit_det S_ξ).mp hS.isUnit
  have hmul1 : (consistencyProj U₀ X₀ ⊗ₖ S_ξ) * (consistencyProj U₀ X₀ ⊗ₖ S_ξ⁻¹) =
      consistencyProj U₀ X₀ ⊗ₖ (1 : Matrix n n ℝ) := by
    rw [← Matrix.mul_kronecker_mul, consistencyProj_mul_self, Matrix.mul_nonsing_inv S_ξ hdet]
  have hmul2 : (consistencyProj U₀ X₀ ⊗ₖ S_ξ⁻¹) * (consistencyProj U₀ X₀ ⊗ₖ S_ξ) =
      consistencyProj U₀ X₀ ⊗ₖ (1 : Matrix n n ℝ) := by
    rw [← Matrix.mul_kronecker_mul, consistencyProj_mul_self, Matrix.nonsing_inv_mul S_ξ hdet]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmul1, ← Matrix.mul_kronecker_mul, consistencyProj_mul_self, Matrix.one_mul]
  · rw [hmul2, ← Matrix.mul_kronecker_mul, consistencyProj_mul_self, Matrix.one_mul]
  · rw [hmul1]; exact (isHermitian_consistencyProj U₀ X₀).kronecker isHermitian_one
  · rw [hmul2]; exact (isHermitian_consistencyProj U₀ X₀).kronecker isHermitian_one

/-- Exact Moore–Penrose pseudoinverse formula $(\Gamma \otimes \Sigma_\xi)^\dagger = \Gamma \otimes
\Sigma_\xi^{-1}$ for $\Sigma_\xi \succ 0$. -/
theorem pinv_consistencyProj_kronecker
    (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) {S_ξ : Matrix n n ℝ} (hS : S_ξ.PosDef) :
    (consistencyProj U₀ X₀ ⊗ₖ S_ξ).pinv = consistencyProj U₀ X₀ ⊗ₖ S_ξ⁻¹ :=
  Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
    (isMoorePenroseInverse_consistencyProj_kronecker U₀ X₀ hS)

/-- **Lemma 1 & Appendix D (constrained FIM covariance projection)**:
$\mathcal{I}^{-1} - \mathcal{I}^{-1} J^\intercal (J \mathcal{I}^{-1} J^\intercal)^\dagger J
\mathcal{I}^{-1} = \Sigma_\Delta$. -/
theorem constrainedFIM_proj_eq_mleErrorCov
    (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) {S_ξ : Matrix n n ℝ} (hS : S_ξ.PosDef) :
    let I_inv := (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ S_ξ
    let J := consistencyProj U₀ X₀ ⊗ₖ (1 : Matrix n n ℝ)
    I_inv - I_inv * Jᵀ * (J * I_inv * Jᵀ).pinv * J * I_inv = mleErrorCov U₀ X₀ S_ξ := by
  dsimp only
  have hdet : IsUnit S_ξ.det := (Matrix.isUnit_iff_isUnit_det S_ξ).mp hS.isUnit
  rw [consistencyProj_kronecker_mul_inv_fim_mul_transpose,
    pinv_consistencyProj_kronecker U₀ X₀ hS, Matrix.transpose_kronecker,
    transpose_consistencyProj, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, consistencyProj_mul_self,
    Matrix.mul_nonsing_inv S_ξ hdet]
  have hsum : (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ S_ξ =
      dataProj U₀ X₀ ⊗ₖ S_ξ + consistencyProj U₀ X₀ ⊗ₖ S_ξ := by
    rw [← Matrix.add_kronecker, dataProj_add_consistencyProj]
  rw [hsum, add_sub_cancel_right, mleErrorCov_def]

/-- Explicit form of the Appendix D constrained FIM projection with
$(J \mathcal{I}^{-1} J^\intercal)^{-1}$ represented by $\Gamma \otimes \Sigma_\xi^{-1}$. -/
theorem constrainedFIM_proj_explicit_eq_mleErrorCov
    (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) {S_ξ : Matrix n n ℝ} (hS : S_ξ.PosDef) :
    let I_inv := (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ S_ξ
    let J := consistencyProj U₀ X₀ ⊗ₖ (1 : Matrix n n ℝ)
    let J_I_inv_Jt_pinv := consistencyProj U₀ X₀ ⊗ₖ S_ξ⁻¹
    I_inv - I_inv * Jᵀ * J_I_inv_Jt_pinv * J * I_inv = mleErrorCov U₀ X₀ S_ξ := by
  have h := constrainedFIM_proj_eq_mleErrorCov U₀ X₀ hS; dsimp only at h ⊢
  rwa [consistencyProj_kronecker_mul_inv_fim_mul_transpose,
    pinv_consistencyProj_kronecker U₀ X₀ hS] at h

/-- Under any consistent realization, $\mathrm{vec}(\Xi_{0,T} - \Xi_{0,T}^\star) =
(S^\dagger S \otimes I_n) \mathrm{vec}(\Xi_{0,T})$. -/
theorem vec_sub_mleNoiseEst_eq_kronecker_mulVec
    {U₀ : Matrix m (Fin T) ℝ} {X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ}
    (hΞ : IsDataConsistent U₀ X₀ X₁ Ξ₀) :
    (Ξ₀ - mleNoiseEst U₀ X₀ X₁).vec = (dataProj U₀ X₀ ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ Ξ₀.vec := by
  rw [hΞ.sub_mleNoiseEst_eq_mul_dataProj, Matrix.kronecker_mulVec_vec, Matrix.one_mul,
    transpose_dataProj]

/-- Exact linear-transformation covariance propagation:
$(S^\dagger S \otimes I_n)(I_T \otimes \Sigma_\xi)(S^\dagger S \otimes I_n)^\intercal =
\Sigma_\Delta$. -/
theorem dataProj_kronecker_cov_propagation
    (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) (S_ξ : Matrix n n ℝ) :
    (dataProj U₀ X₀ ⊗ₖ (1 : Matrix n n ℝ)) *
        ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ S_ξ) *
        (dataProj U₀ X₀ ⊗ₖ (1 : Matrix n n ℝ))ᵀ = mleErrorCov U₀ X₀ S_ξ := by
  rw [Matrix.transpose_kronecker, transpose_dataProj, Matrix.transpose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, dataProj_mul_self,
    Matrix.one_mul, Matrix.mul_one, mleErrorCov_def]

end DecidableNFIM

end VectorizedMLEAndFIM

/-! ### Subsection 4.2 & Appendix E: Chi-Squared Quantiles and Ambiguity Sets (Proposition 1) -/

section AmbiguitySets

/-- The $q$-quantile (generalized inverse CDF) $\chi_{p,q}^2$ of `chiSquaredMeasure p`. -/
def chiSqInvCdf (p q : ℝ) : ℝ := (TauCeti.Probability.chiSquaredMeasure p).quantile q

/-- Definitional expansion of `chiSqInvCdf`. -/
theorem chiSqInvCdf_def (p q : ℝ) :
    chiSqInvCdf p q = (TauCeti.Probability.chiSquaredMeasure p).quantile q := by rfl

/-- The square-root chi-squared quantile $\chi_{p,q} := \sqrt{\chi_{p,q}^2}$. -/
def chiInvCdf (p q : ℝ) : ℝ := Real.sqrt (chiSqInvCdf p q)

/-- Definitional expansion of `chiInvCdf`. -/
theorem chiInvCdf_def (p q : ℝ) : chiInvCdf p q = Real.sqrt (chiSqInvCdf p q) := by rfl

private lemma cdf_chiSquaredMeasure_of_neg (p : ℝ) {x : ℝ} (hx : x < 0) :
    ProbabilityTheory.cdf (TauCeti.Probability.chiSquaredMeasure p) x = 0 := by
  rcases lt_or_ge p 0 with hp | hp
  · rw [TauCeti.Probability.chiSquaredMeasure_of_neg hp, ProbabilityTheory.cdf_zero,
      ite_eq_right (not_le.mpr hx)]
  · let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure p) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hp
    rw [ProbabilityTheory.cdf_eq_real, MeasureTheory.measureReal_eq_zero_iff,
      MeasureTheory.measure_eq_zero_iff_ae_notMem]
    exact (TauCeti.Probability.ae_nonneg_chiSquaredMeasure p).mono fun y hy hyx ↦
      not_le.mpr hx (hy.trans hyx)

/-- The chi-squared inverse CDF `chiSqInvCdf p q` is nonnegative for all $p, q \in \mathbb{R}$. -/
theorem chiSqInvCdf_nonneg (p q : ℝ) : 0 ≤ chiSqInvCdf p q := by
  rw [chiSqInvCdf_def]
  rcases le_or_gt q 0 with hq | hq
  · rw [MeasureTheory.Measure.quantile_of_nonpos _ hq]
  · rw [MeasureTheory.Measure.quantile_def]
    by_cases hne : {x : ℝ | q ≤ ProbabilityTheory.cdf (TauCeti.Probability.chiSquaredMeasure p) x}
        |>.Nonempty
    · refine le_csInf hne fun x hx ↦ ?_
      by_contra hlt; rw [not_le] at hlt
      exact not_le.mpr hq (hx.trans_eq (cdf_chiSquaredMeasure_of_neg p hlt))
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- The square-root chi-squared quantile `chiInvCdf p q` is nonnegative. -/
theorem chiInvCdf_nonneg (p q : ℝ) : 0 ≤ chiInvCdf p q := Real.sqrt_nonneg _

/-- Squaring `chiInvCdf p q` recovers `chiSqInvCdf p q`. -/
@[simp, grind =]
theorem chiInvCdf_sq (p q : ℝ) : chiInvCdf p q ^ 2 = chiSqInvCdf p q :=
  Real.sq_sqrt (chiSqInvCdf_nonneg p q)

variable {n : Type*} [Fintype n] {T : ℕ}

/-- The Frobenius-norm matrix uncertainty set $\Delta_{\mathrm{F}}(\rho) := \{\Delta\Xi_{0,T} \mid
\|\Delta\Xi_{0,T}\|_{\mathrm{F}} \le \rho\}$. -/
def frobeniusUncertaintySet (ρ : ℝ) : Set (Matrix n (Fin T) ℝ) :=
  by open scoped Matrix.Norms.Frobenius in exact {ΔΞ | ‖ΔΞ‖ ≤ ρ}

/-- Definitional expansion of `frobeniusUncertaintySet`. -/
theorem frobeniusUncertaintySet_def (ρ : ℝ) :
    frobeniusUncertaintySet (n := n) (T := T) ρ =
      by open scoped Matrix.Norms.Frobenius in exact {ΔΞ | ‖ΔΞ‖ ≤ ρ} := by rfl

/-- The spectral-norm matrix uncertainty set $\Delta(\rho) := \{\Delta\Xi_{0,T} \mid
\|\Delta\Xi_{0,T}\| \le \rho\}$. -/
def spectralUncertaintySet (ρ : ℝ) : Set (Matrix n (Fin T) ℝ) :=
  by open scoped Matrix.Norms.L2Operator in exact {ΔΞ | ‖ΔΞ‖ ≤ ρ}

/-- Definitional expansion of `spectralUncertaintySet`. -/
theorem spectralUncertaintySet_def (ρ : ℝ) :
    spectralUncertaintySet (n := n) (T := T) ρ =
      by open scoped Matrix.Norms.L2Operator in exact {ΔΞ | ‖ΔΞ‖ ≤ ρ} := by rfl

/-- **Appendix E Frobenius–vectorization identity**:
$\|\Delta\Xi_{0,T}\|_{\mathrm{F}}^2 = \mathrm{tr}(\Delta\Xi_{0,T}^\intercal \Delta\Xi_{0,T}) =
\mathrm{vec}(\Delta\Xi_{0,T})^\intercal \mathrm{vec}(\Delta\Xi_{0,T})$. -/
theorem frobenius_norm_sq_eq_trace_eq_vec_dotProduct (ΔΞ : Matrix n (Fin T) ℝ) :
    (by open scoped Matrix.Norms.Frobenius in exact ‖ΔΞ‖ ^ 2) = (ΔΞᵀ * ΔΞ).trace ∧
      (ΔΞᵀ * ΔΞ).trace = ΔΞ.vec ⬝ᵥ ΔΞ.vec := by
  open scoped Matrix.Norms.Frobenius in
  refine ⟨?_, (Matrix.vec_dotProduct_vec ΔΞ ΔΞ).symm⟩
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    RCLike.re_to_real, conjTranspose_eq_transpose_of_trivial]

private lemma l2_opNorm_le_frobenius_norm (A : Matrix n (Fin T) ℝ) :
    @Norm.norm (Matrix n (Fin T) ℝ) instL2OpNormedAddCommGroup.toNorm A ≤
      @Norm.norm (Matrix n (Fin T) ℝ) frobeniusNormedAddCommGroup.toNorm A := by
  let fN : ℝ := @Norm.norm (Matrix n (Fin T) ℝ) frobeniusNormedAddCommGroup.toNorm A
  have hfN_nonneg : 0 ≤ fN := by open scoped Matrix.Norms.Frobenius in exact norm_nonneg A
  have hfN_sq : fN ^ 2 = ∑ i : n, ∑ j : Fin T, ‖A i j‖ ^ 2 := by
    open scoped Matrix.Norms.Frobenius in
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul, RCLike.re_to_real]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs, sq]
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hfN_nonneg fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hfN_nonneg (norm_nonneg x))).mp ?_
  rw [mul_pow, hfN_sq, Finset.sum_mul, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrow : ‖((toEuclideanLin A).toContinuousLinearMap x).ofLp i‖ =
      |⟪WithLp.toLp 2 (A i), x⟫| := by
    rw [Real.norm_eq_abs]; congr 1
    simp [PiLp.inner_apply, toEuclideanLin, Matrix.mulVec, dotProduct, mul_comm]
  have hcs := abs_real_inner_le_norm (WithLp.toLp 2 (A i)) x
  have hrow_norm : ‖WithLp.toLp 2 (A i)‖ ^ 2 = ∑ j : Fin T, ‖A i j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  calc
    ‖((toEuclideanLin A).toContinuousLinearMap x).ofLp i‖ ^ 2 =
        |⟪WithLp.toLp 2 (A i), x⟫| ^ 2 := by rw [hrow]
    _ ≤ (‖WithLp.toLp 2 (A i)‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    _ = (∑ j : Fin T, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 := by rw [mul_pow, hrow_norm]

/-- Every matrix in `frobeniusUncertaintySet ρ` belongs to `spectralUncertaintySet ρ`. -/
theorem frobeniusUncertaintySet_subset_spectralUncertaintySet (ρ : ℝ) :
    frobeniusUncertaintySet (n := n) (T := T) ρ ⊆
      spectralUncertaintySet (n := n) (T := T) ρ :=
  fun ΔΞ hΔΞ ↦ (l2_opNorm_le_frobenius_norm ΔΞ).trans hΔΞ

section DecidableNAmbiguity

variable [DecidableEq n]

/-- The spectral ambiguity set radius
$\rho(\Sigma_\Delta, \delta) := \chi_{nT, 1-\delta} / \sqrt{\lambda_{\min}(\Sigma_\Delta^{-1})}$
from Proposition 1. -/
def ambiguityRadius [Nonempty (Fin T)] [Nonempty n]
    {S_Δ : Matrix (Fin T × n) (Fin T × n) ℝ} (hS_Δ : S_Δ.PosDef) (δ : ℝ) : ℝ :=
  chiInvCdf ((Fintype.card n : ℝ) * (T : ℝ)) (1 - δ) /
    Real.sqrt hS_Δ.inv.isHermitian.minEigenvalue

/-- Definitional expansion of `ambiguityRadius`. -/
theorem ambiguityRadius_def [Nonempty (Fin T)] [Nonempty n]
    {S_Δ : Matrix (Fin T × n) (Fin T × n) ℝ} (hS_Δ : S_Δ.PosDef) (δ : ℝ) :
    ambiguityRadius hS_Δ δ =
      chiInvCdf ((Fintype.card n : ℝ) * (T : ℝ)) (1 - δ) /
        Real.sqrt hS_Δ.inv.isHermitian.minEigenvalue := by rfl

/-- `ambiguityRadius hS_Δ δ` is always nonnegative. -/
theorem ambiguityRadius_nonneg [Nonempty (Fin T)] [Nonempty n]
    {S_Δ : Matrix (Fin T × n) (Fin T × n) ℝ} (hS_Δ : S_Δ.PosDef) (δ : ℝ) :
    0 ≤ ambiguityRadius hS_Δ δ := div_nonneg (chiInvCdf_nonneg _ _) (Real.sqrt_nonneg _)

/-- The vectorized ellipsoidal uncertainty set $\Delta_\xi := \{\Delta\xi \in \mathbb{R}^{nT} \mid
\Delta\xi^\intercal \Sigma_\Delta^{-1} \Delta\xi \le \chi_{nT, 1-\delta}^2\}$. -/
def ellipsoidalUncertaintySet (S_Δ : Matrix (Fin T × n) (Fin T × n) ℝ) (δ : ℝ) :
    Set (Fin T × n → ℝ) :=
  {Δξ | Δξ ⬝ᵥ S_Δ⁻¹ *ᵥ Δξ ≤ chiInvCdf ((Fintype.card n : ℝ) * (T : ℝ)) (1 - δ) ^ 2}

/-- Definitional expansion of `ellipsoidalUncertaintySet`. -/
theorem ellipsoidalUncertaintySet_def (S_Δ : Matrix (Fin T × n) (Fin T × n) ℝ) (δ : ℝ) :
    ellipsoidalUncertaintySet S_Δ δ =
      {Δξ | Δξ ⬝ᵥ S_Δ⁻¹ *ᵥ Δξ ≤ chiInvCdf ((Fintype.card n : ℝ) * (T : ℝ)) (1 - δ) ^ 2} := by
  rfl

/-- Membership characterization for `ellipsoidalUncertaintySet S_Δ δ`. -/
@[simp, grind =]
theorem mem_ellipsoidalUncertaintySet_iff (S_Δ : Matrix (Fin T × n) (Fin T × n) ℝ) (δ : ℝ)
    (Δξ : Fin T × n → ℝ) :
    Δξ ∈ ellipsoidalUncertaintySet S_Δ δ ↔
      Δξ ⬝ᵥ S_Δ⁻¹ *ᵥ Δξ ≤ chiSqInvCdf ((Fintype.card n : ℝ) * (T : ℝ)) (1 - δ) := by
  rw [ellipsoidalUncertaintySet_def, Set.mem_ofPred_eq, chiInvCdf_sq]

/-- **Appendix E quadratic-form bounds (equation (E.2))**: for $\Sigma_\Delta \succ 0$,
$\lambda_{\min}(\Sigma_\Delta^{-1}) \|\Delta\xi\|^2 \le \Delta\xi^\intercal \Sigma_\Delta^{-1}
\Delta\xi \le \lambda_{\max}(\Sigma_\Delta^{-1}) \|\Delta\xi\|^2$. -/
theorem inv_cov_quadratic_bounds [Nonempty (Fin T)] [Nonempty n]
    {S_Δ : Matrix (Fin T × n) (Fin T × n) ℝ} (hS_Δ : S_Δ.PosDef) (Δξ : Fin T × n → ℝ) :
    hS_Δ.inv.isHermitian.minEigenvalue * (Δξ ⬝ᵥ Δξ) ≤ Δξ ⬝ᵥ S_Δ⁻¹ *ᵥ Δξ ∧
      Δξ ⬝ᵥ S_Δ⁻¹ *ᵥ Δξ ≤ hS_Δ.inv.isHermitian.maxEigenvalue * (Δξ ⬝ᵥ Δξ) :=
  ⟨hS_Δ.inv.isHermitian.minEigenvalue_mul_dotProduct_le Δξ,
    hS_Δ.inv.isHermitian.dotProduct_le_maxEigenvalue_mul Δξ⟩

/-- **Proposition 1 & Appendix E (ellipsoidal-to-Frobenius-to-spectral over-approximation)**:
if $\mathrm{vec}(\Delta\Xi_{0,T}) \in \Delta_\xi$, then
$\Delta\Xi_{0,T} \in \Delta_{\mathrm{F}}(\rho)$ and $\Delta\Xi_{0,T} \in \Delta(\rho)$. -/
theorem prop_ambiguity_sets_inclusion [Nonempty (Fin T)] [Nonempty n]
    {S_Δ : Matrix (Fin T × n) (Fin T × n) ℝ} (hS_Δ : S_Δ.PosDef) (δ : ℝ)
    {ΔΞ : Matrix n (Fin T) ℝ} (hmem : ΔΞ.vec ∈ ellipsoidalUncertaintySet S_Δ δ) :
    ΔΞ ∈ frobeniusUncertaintySet (ambiguityRadius hS_Δ δ) ∧
      ΔΞ ∈ spectralUncertaintySet (ambiguityRadius hS_Δ δ) := by
  have hF : ΔΞ ∈ frobeniusUncertaintySet (ambiguityRadius hS_Δ δ) := by
    open scoped Matrix.Norms.Frobenius in
    change ‖ΔΞ‖ ≤ ambiguityRadius hS_Δ δ
    have hlam : 0 < hS_Δ.inv.isHermitian.minEigenvalue := hS_Δ.inv.minEigenvalue_pos
    have hlow := (inv_cov_quadratic_bounds hS_Δ ΔΞ.vec).1
    have hup : ΔΞ.vec ⬝ᵥ S_Δ⁻¹ *ᵥ ΔΞ.vec ≤
        chiInvCdf ((Fintype.card n : ℝ) * (T : ℝ)) (1 - δ) ^ 2 := hmem
    have hnorm_sq : ‖ΔΞ‖ ^ 2 = ΔΞ.vec ⬝ᵥ ΔΞ.vec :=
      (frobenius_norm_sq_eq_trace_eq_vec_dotProduct ΔΞ).1.trans
        (frobenius_norm_sq_eq_trace_eq_vec_dotProduct ΔΞ).2
    have hdiv : ‖ΔΞ‖ ^ 2 ≤ ambiguityRadius hS_Δ δ ^ 2 := by
      rw [ambiguityRadius_def, div_pow, Real.sq_sqrt hlam.le, le_div_iff₀' hlam, hnorm_sq]
      exact hlow.trans hup
    exact (sq_le_sq₀ (norm_nonneg ΔΞ) (ambiguityRadius_nonneg hS_Δ δ)).mp hdiv
  exact ⟨hF, frobeniusUncertaintySet_subset_spectralUncertaintySet _ hF⟩

/-- **Proposition 1 (measure-theoretic $(1-\delta)$-quantile guarantee)**: if
$\mathrm{vec}(\Delta\Xi_{0,T})^\intercal \Sigma_\Delta^{-1} \mathrm{vec}(\Delta\Xi_{0,T}) \sim
\chi_{nT}^2$ under $P$ and $\delta > 0$, then $P(\Delta(\rho)) \ge 1 - \delta$. -/
theorem prop_ambiguity_sets_prob_ge [Nonempty (Fin T)] [Nonempty n]
    {S_Δ : Matrix (Fin T × n) (Fin T × n) ℝ} (hS_Δ : S_Δ.PosDef)
    {P : Measure (Matrix n (Fin T) ℝ)} [IsProbabilityMeasure P]
    (hLaw : ProbabilityTheory.HasLaw
      (fun ΔΞ : Matrix n (Fin T) ℝ ↦ ΔΞ.vec ⬝ᵥ S_Δ⁻¹ *ᵥ ΔΞ.vec)
      (TauCeti.Probability.chiSquaredMeasure ((Fintype.card n : ℝ) * (T : ℝ))) P)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ P.real (spectralUncertaintySet (ambiguityRadius hS_Δ δ)) := by
  set ν := TauCeti.Probability.chiSquaredMeasure ((Fintype.card n : ℝ) * (T : ℝ))
  set q := fun ΔΞ : Matrix n (Fin T) ℝ ↦ ΔΞ.vec ⬝ᵥ S_Δ⁻¹ *ᵥ ΔΞ.vec
  have h1δ : 1 - δ < 1 := by linarith
  have hcdf : 1 - δ ≤ ProbabilityTheory.cdf ν (chiSqInvCdf ((Fintype.card n : ℝ) * (T : ℝ))
      (1 - δ)) := MeasureTheory.Measure.le_cdf_quantile ν h1δ
  have hmap : ProbabilityTheory.cdf ν (chiSqInvCdf ((Fintype.card n : ℝ) * (T : ℝ)) (1 - δ)) =
      P.real {ΔΞ | ΔΞ.vec ∈ ellipsoidalUncertaintySet S_Δ δ} := by
    rw [← hLaw.map_eq, MeasureTheory.Measure.cdf_map P q hLaw.aemeasurable]
    congr 1; ext ΔΞ; simp [q]
  have hsub : {ΔΞ : Matrix n (Fin T) ℝ | ΔΞ.vec ∈ ellipsoidalUncertaintySet S_Δ δ} ⊆
      spectralUncertaintySet (ambiguityRadius hS_Δ δ) :=
    fun ΔΞ hΔΞ ↦ (prop_ambiguity_sets_inclusion hS_Δ δ hΔΞ).2
  exact (hcdf.trans_eq hmap).trans (MeasureTheory.measureReal_mono hsub)

/-- Canonical zero-mean Gaussian distribution on $\mathbb{R}^{n \times T}$ with vectorized
covariance $\Sigma_\Delta \in \mathbb{R}^{nT \times nT}$. -/
def gaussianErrorMeasure (S_Δ : Matrix (Fin T × n) (Fin T × n) ℝ) :
    Measure (Matrix n (Fin T) ℝ) :=
  (Measure.pi fun _ : Fin T × n ↦ ProbabilityTheory.gaussianReal 0 1).map
    (fun w : Fin T × n → ℝ ↦ Matrix.of fun i k ↦ (CFC.sqrt S_Δ *ᵥ w) (k, i))

/-- Definitional expansion of `gaussianErrorMeasure`. -/
theorem gaussianErrorMeasure_def (S_Δ : Matrix (Fin T × n) (Fin T × n) ℝ) :
    gaussianErrorMeasure S_Δ =
      (Measure.pi fun _ : Fin T × n ↦ ProbabilityTheory.gaussianReal 0 1).map
        (fun w : Fin T × n → ℝ ↦ Matrix.of fun i k ↦ (CFC.sqrt S_Δ *ᵥ w) (k, i)) := by rfl

/-- `gaussianErrorMeasure S_Δ` is a probability measure on `Matrix n (Fin T) ℝ`. -/
instance isProbabilityMeasure_gaussianErrorMeasure (S_Δ : Matrix (Fin T × n) (Fin T × n) ℝ) :
    IsProbabilityMeasure (gaussianErrorMeasure S_Δ) := by
  rw [gaussianErrorMeasure_def]
  have hcont : Continuous
      (fun w : Fin T × n → ℝ ↦ (Matrix.of fun i k ↦ (CFC.sqrt S_Δ *ᵥ w) (k, i) :
        Matrix n (Fin T) ℝ)) := by fun_prop
  exact (Measure.isProbabilityMeasure_map_iff hcont.aemeasurable).2 inferInstance

private lemma cfc_sqrt_transpose_mul_inv_mul_cfc_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : (CFC.sqrt S)ᵀ * S⁻¹ * CFC.sqrt S = 1 := by
  have hsym : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hunit : IsUnit (CFC.sqrt S) := hS.isStrictlyPositive.isUnit_cfcSqrt S
  rw [hsym]; refine hunit.mul_right_inj.mp ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hsq, Matrix.mul_nonsing_inv S hdet,
    Matrix.one_mul, Matrix.mul_one]

/-- Under `gaussianErrorMeasure S_Δ` with $\Sigma_\Delta \succ 0$, the whitened quadratic form has
law `chiSquaredMeasure (card n * T)`. -/
theorem hasLaw_quadForm_gaussianErrorMeasure
    {S_Δ : Matrix (Fin T × n) (Fin T × n) ℝ} (hS_Δ : S_Δ.PosDef) :
    ProbabilityTheory.HasLaw
      (fun ΔΞ : Matrix n (Fin T) ℝ ↦ ΔΞ.vec ⬝ᵥ S_Δ⁻¹ *ᵥ ΔΞ.vec)
      (TauCeti.Probability.chiSquaredMeasure ((Fintype.card n : ℝ) * (T : ℝ)))
      (gaussianErrorMeasure S_Δ) := by
  set μ₀ := Measure.pi fun _ : Fin T × n ↦ ProbabilityTheory.gaussianReal (0 : ℝ) 1
  set f : (Fin T × n → ℝ) → Matrix n (Fin T) ℝ :=
    fun w ↦ Matrix.of fun i k ↦ (CFC.sqrt S_Δ *ᵥ w) (k, i)
  set q : Matrix n (Fin T) ℝ → ℝ := fun ΔΞ ↦ ΔΞ.vec ⬝ᵥ S_Δ⁻¹ *ᵥ ΔΞ.vec
  have hf : Continuous f := by fun_prop
  have hq : Continuous q := by
    change Continuous fun ΔΞ : Matrix n (Fin T) ℝ ↦
      ∑ ik : Fin T × n, ΔΞ ik.2 ik.1 * ∑ jl : Fin T × n, S_Δ⁻¹ ik jl * ΔΞ jl.2 jl.1
    fun_prop
  have hcomp : q ∘ f = fun w : Fin T × n → ℝ ↦ ∑ i : Fin T × n, w i ^ 2 := by
    funext w
    change (CFC.sqrt S_Δ *ᵥ w) ⬝ᵥ S_Δ⁻¹ *ᵥ (CFC.sqrt S_Δ *ᵥ w) = ∑ i : Fin T × n, w i ^ 2
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, cfc_sqrt_transpose_mul_inv_mul_cfc_sqrt hS_Δ, Matrix.one_mulVec]
    simp [dotProduct, sq]
  have hindep : ProbabilityTheory.iIndepFun (fun (i : Fin T × n) (w : Fin T × n → ℝ) ↦ w i) μ₀ :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hstd := (TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩).map_eq
  have hcard : (Fintype.card (Fin T × n) : ℝ) = (Fintype.card n : ℝ) * (T : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_comm]
  refine ⟨hq.measurable.aemeasurable, ?_⟩
  rw [gaussianErrorMeasure_def, Measure.map_map hq.measurable hf.measurable, hcomp, hstd, hcard]

/-- **Unconditional Proposition 1 confidence bound on `gaussianErrorMeasure S_Δ`** for
$\Sigma_\Delta \succ 0$ and $\delta > 0$. -/
theorem gaussianErrorMeasure_spectralUncertaintySet_ge [Nonempty (Fin T)] [Nonempty n]
    {S_Δ : Matrix (Fin T × n) (Fin T × n) ℝ} (hS_Δ : S_Δ.PosDef)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (gaussianErrorMeasure S_Δ).real (spectralUncertaintySet (ambiguityRadius hS_Δ δ)) :=
  prop_ambiguity_sets_prob_ge hS_Δ (hasLaw_quadForm_gaussianErrorMeasure hS_Δ) hδ

end DecidableNAmbiguity

end AmbiguitySets

/-! ### Subsection 4.2 & Appendix F: Exact Pushforward Law (Lemma 1), Limit, and Corollary 2 -/

section NoiseErrorBound

variable {m n : Type*} {T : ℕ}

/-- The Kronecker product of two positive-semidefinite real matrices is positive semidefinite. -/
theorem posSemidef_kronecker [Finite n] {A : Matrix (Fin T) (Fin T) ℝ} {B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊗ₖ B).PosSemidef := by
  cases nonempty_fintype n; classical
  have hLA : (CFC.sqrt A)ᴴ * CFC.sqrt A = A := by
    rw [(Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self A hA.nonneg]
  have hLB : (CFC.sqrt B)ᴴ * CFC.sqrt B = B := by
    rw [(Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg B)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self B hB.nonneg]
  have hkr : A ⊗ₖ B = (CFC.sqrt A ⊗ₖ CFC.sqrt B)ᴴ * (CFC.sqrt A ⊗ₖ CFC.sqrt B) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hLA, hLB]
  rw [hkr]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The Kronecker product of two positive-definite real matrices is positive definite. -/
theorem posDef_kronecker [Finite n] {A : Matrix (Fin T) (Fin T) ℝ} {B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) : (A ⊗ₖ B).PosDef := by
  cases nonempty_fintype n; classical
  have hLA : (CFC.sqrt A)ᴴ * CFC.sqrt A = A := by
    rw [(Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  have hLB : (CFC.sqrt B)ᴴ * CFC.sqrt B = B := by
    rw [(Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg B)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
  have hkr : A ⊗ₖ B = (CFC.sqrt A ⊗ₖ CFC.sqrt B)ᴴ * (CFC.sqrt A ⊗ₖ CFC.sqrt B) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hLA, hLB]
  rw [hkr]
  exact Matrix.PosDef.conjTranspose_mul_self _ (Matrix.mulVec_kronecker_injective
    (Matrix.mulVec_injective_of_isUnit (hA.isStrictlyPositive.isUnit_cfcSqrt A))
    (Matrix.mulVec_injective_of_isUnit (hB.isStrictlyPositive.isUnit_cfcSqrt B)))

variable [Fintype m] [Fintype n]

/-- The matrix square root distributes over Kronecker products of positive-semidefinite matrices:
$(A \otimes B)^{1/2} = A^{1/2} \otimes B^{1/2}$. -/
theorem cfc_sqrt_kronecker_of_posSemidef
    {A : Matrix (Fin T) (Fin T) ℝ} {B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (by classical exact CFC.sqrt (A ⊗ₖ B) = CFC.sqrt A ⊗ₖ CFC.sqrt B) := by
  classical
  have hmul : (CFC.sqrt A ⊗ₖ CFC.sqrt B) * (CFC.sqrt A ⊗ₖ CFC.sqrt B) = A ⊗ₖ B := by
    rw [← Matrix.mul_kronecker_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg,
      CFC.sqrt_mul_sqrt_self B hB.nonneg]
  have hnn : 0 ≤ CFC.sqrt A ⊗ₖ CFC.sqrt B :=
    Matrix.nonneg_iff_posSemidef.mpr <|
      posSemidef_kronecker (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A))
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B))
  exact CFC.sqrt_unique hmul hnn

/-- Because `dataProj U₀ X₀` is an orthogonal projector, it equals its own positive-semidefinite
square root: $(S^\dagger S)^{1/2} = S^\dagger S$. -/
theorem cfc_sqrt_dataProj_eq (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) :
    CFC.sqrt (dataProj U₀ X₀) = dataProj U₀ X₀ :=
  CFC.sqrt_unique (dataProj_mul_self U₀ X₀) (posSemidef_dataProj U₀ X₀).nonneg

/-- **Lemma 1 (exact Gaussian pushforward law of $\Xi_{0,T} S^\dagger S$)**: pushing forward the
i.i.d. disturbance law $\mathcal{N}(0, I_T \otimes \Sigma_\xi)$ along
$\Xi_{0,T} \mapsto \Xi_{0,T} S^\dagger S$ yields `gaussianErrorMeasure (mleErrorCov U₀ X₀ S_ξ)`. -/
theorem map_mleError_gaussianErrorMeasure [DecidableEq n]
    (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ)
    {S_ξ : Matrix n n ℝ} (hS : S_ξ.PosSemidef) :
    (gaussianErrorMeasure ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ S_ξ)).map
        (fun Ξ₀ ↦ Ξ₀ * dataProj U₀ X₀) =
      gaussianErrorMeasure (mleErrorCov U₀ X₀ S_ξ) := by
  set f₁ : (Fin T × n → ℝ) → Matrix n (Fin T) ℝ :=
    fun w ↦ Matrix.of fun i k ↦ (CFC.sqrt ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ S_ξ) *ᵥ w) (k, i)
  set g : Matrix n (Fin T) ℝ → Matrix n (Fin T) ℝ := fun Ξ₀ ↦ Ξ₀ * dataProj U₀ X₀
  set f₂ : (Fin T × n → ℝ) → Matrix n (Fin T) ℝ :=
    fun w ↦ Matrix.of fun i k ↦ (CFC.sqrt (mleErrorCov U₀ X₀ S_ξ) *ᵥ w) (k, i)
  have hf₁ : Continuous f₁ := by fun_prop
  have hg : Continuous g := by fun_prop
  have h1sqrt : CFC.sqrt ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ S_ξ) =
      (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ CFC.sqrt S_ξ := by
    rw [cfc_sqrt_kronecker_of_posSemidef Matrix.PosSemidef.one hS, CFC.sqrt_one]
  have hmsqrt : CFC.sqrt (mleErrorCov U₀ X₀ S_ξ) = dataProj U₀ X₀ ⊗ₖ CFC.sqrt S_ξ := by
    rw [mleErrorCov_def, cfc_sqrt_kronecker_of_posSemidef (posSemidef_dataProj U₀ X₀) hS,
      cfc_sqrt_dataProj_eq]
  have hcomp : g ∘ f₁ = f₂ := by
    funext w
    have hvec : (g (f₁ w)).vec = (f₂ w).vec := by
      have hf₁vec : (f₁ w).vec = ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ CFC.sqrt S_ξ) *ᵥ w := by
        rw [← h1sqrt]; rfl
      have hf₂vec : (f₂ w).vec = (dataProj U₀ X₀ ⊗ₖ CFC.sqrt S_ξ) *ᵥ w := by
        rw [← hmsqrt]; rfl
      calc
        (g (f₁ w)).vec = ((1 : Matrix n n ℝ) * f₁ w * (dataProj U₀ X₀)ᵀ).vec := by
          rw [Matrix.one_mul, transpose_dataProj]
        _ = (dataProj U₀ X₀ ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ (f₁ w).vec :=
          (Matrix.kronecker_mulVec_vec _ _ _).symm
        _ = ((dataProj U₀ X₀ ⊗ₖ (1 : Matrix n n ℝ)) *
              ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ CFC.sqrt S_ξ)) *ᵥ w := by
          rw [hf₁vec, Matrix.mulVec_mulVec]
        _ = (dataProj U₀ X₀ ⊗ₖ CFC.sqrt S_ξ) *ᵥ w := by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
        _ = (f₂ w).vec := hf₂vec.symm
    ext i k
    exact congrFun hvec (k, i)
  rw [gaussianErrorMeasure_def, gaussianErrorMeasure_def,
    Measure.map_map hg.measurable hf₁.measurable, hcomp]

/-- **Lemma 1 (exact Gaussian pushforward law of $\Xi_{0,T} - \Xi_{0,T}^\star$)**: for any true
linear dynamics $X_{1,T} = A X_{0,T} + B U_{0,T} + \Xi_{0,T}$, the estimation error
$\Xi_{0,T} - \Xi_{0,T}^\star$ has exact law `gaussianErrorMeasure (mleErrorCov U₀ X₀ S_ξ)`. -/
theorem map_sub_mleNoiseEst_gaussianErrorMeasure [DecidableEq n]
    (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {S_ξ : Matrix n n ℝ} (hS : S_ξ.PosSemidef) :
    (gaussianErrorMeasure ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ S_ξ)).map
        (fun Ξ₀ ↦ Ξ₀ - mleNoiseEst U₀ X₀ (A * X₀ + B * U₀ + Ξ₀)) =
      gaussianErrorMeasure (mleErrorCov U₀ X₀ S_ξ) := by
  have heq : (fun Ξ₀ : Matrix n (Fin T) ℝ ↦ Ξ₀ - mleNoiseEst U₀ X₀ (A * X₀ + B * U₀ + Ξ₀)) =
      fun Ξ₀ ↦ Ξ₀ * dataProj U₀ X₀ := by
    funext Ξ₀
    have hCons : IsDataConsistent U₀ X₀ (A * X₀ + B * U₀ + Ξ₀) Ξ₀ :=
      (isDataConsistent_iff_exists_linear_model U₀ X₀ _ Ξ₀).mpr ⟨A, B, rfl⟩
    exact hCons.sub_mleNoiseEst_eq_mul_dataProj
  rw [heq]
  exact map_mleError_gaussianErrorMeasure U₀ X₀ hS

/-- The $\epsilon$-regularized estimation error covariance matrix
$\Sigma_\Delta^\epsilon := (S^\dagger S + \epsilon I_T) \otimes \Sigma_\xi$ from Appendix F. -/
def regularizedErrorCov (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ)
    (S_ξ : Matrix n n ℝ) (ε : ℝ) : Matrix (Fin T × n) (Fin T × n) ℝ :=
  (dataProj U₀ X₀ + ε • 1) ⊗ₖ S_ξ

/-- Definitional expansion of `regularizedErrorCov`. -/
theorem regularizedErrorCov_def (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ)
    (S_ξ : Matrix n n ℝ) (ε : ℝ) :
    regularizedErrorCov U₀ X₀ S_ξ ε = (dataProj U₀ X₀ + ε • 1) ⊗ₖ S_ξ := by rfl

/-- At $\epsilon = 0$, `regularizedErrorCov U₀ X₀ S_ξ 0` reduces to `mleErrorCov U₀ X₀ S_ξ`. -/
@[simp, grind =]
theorem regularizedErrorCov_zero (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ)
    (S_ξ : Matrix n n ℝ) : regularizedErrorCov U₀ X₀ S_ξ 0 = mleErrorCov U₀ X₀ S_ξ := by
  rw [regularizedErrorCov_def, zero_smul, add_zero, mleErrorCov_def]

/-- For $\epsilon > 0$, $S^\dagger S + \epsilon I_T \succ 0$. -/
theorem posDef_dataProj_add_smul_one (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ)
    {ε : ℝ} (hε : 0 < ε) : (dataProj U₀ X₀ + ε • (1 : Matrix (Fin T) (Fin T) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add (posSemidef_dataProj U₀ X₀) (Matrix.PosDef.one.smul hε)

/-- For $\Sigma_\xi \succ 0$ and $\epsilon > 0$, `regularizedErrorCov U₀ X₀ S_ξ ε` is positive
definite. -/
theorem posDef_regularizedErrorCov (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ)
    {S_ξ : Matrix n n ℝ} (hS : S_ξ.PosDef) {ε : ℝ} (hε : 0 < ε) :
    (regularizedErrorCov U₀ X₀ S_ξ ε).PosDef :=
  posDef_kronecker (posDef_dataProj_add_smul_one U₀ X₀ hε) hS

/-- For any $\epsilon > 0$, $\lambda_{\max}(S^\dagger S + \epsilon I_T) \le 1 + \epsilon$. -/
theorem maxEigenvalue_dataProj_add_smul_one_le [Nonempty (Fin T)]
    (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) {ε : ℝ} (hε : 0 < ε) :
    (posDef_dataProj_add_smul_one U₀ X₀ hε).isHermitian.maxEigenvalue ≤ 1 + ε := by
  set hPE := (posDef_dataProj_add_smul_one U₀ X₀ hε).isHermitian
  obtain ⟨i, hi⟩ := hPE.isGreatest_range_eigenvalues_maxEigenvalue.1
  set u := (hPE.eigenvectorBasis i).ofLp
  have hu1 : u ⬝ᵥ u = 1 := by
    have hnorm : ‖hPE.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hPE.eigenvectorBasis.norm_eq_one i, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm; simpa [u, dotProduct, Real.norm_eq_abs, sq] using hnorm
  have hq : u ⬝ᵥ (dataProj U₀ X₀ + ε • 1) *ᵥ u = hPE.maxEigenvalue := by
    rw [hPE.mulVec_eigenvectorBasis i, hi, dotProduct_smul, smul_eq_mul, hu1, mul_one]
  have hcons : 0 ≤ u ⬝ᵥ consistencyProj U₀ X₀ *ᵥ u := by
    simpa only [star_trivial] using (posSemidef_consistencyProj U₀ X₀).dotProduct_mulVec_nonneg u
  have hsum : u ⬝ᵥ (dataProj U₀ X₀ + ε • 1) *ᵥ u + u ⬝ᵥ consistencyProj U₀ X₀ *ᵥ u = 1 + ε := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, add_right_comm, dataProj_add_consistencyProj,
      Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul, hu1, mul_one]
  linarith

/-- Whenever $S^\dagger S \ne 0$ (equivalently $S = [U_{0,T}; X_{0,T}] \ne 0$),
$\lambda_{\max}(S^\dagger S + \epsilon I_T) = 1 + \epsilon$. -/
theorem maxEigenvalue_dataProj_add_smul_one_eq [Nonempty (Fin T)]
    (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ)
    (hS : stackedDataMatrix U₀ X₀ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    (posDef_dataProj_add_smul_one U₀ X₀ hε).isHermitian.maxEigenvalue = 1 + ε := by
  refine le_antisymm (maxEigenvalue_dataProj_add_smul_one_le U₀ X₀ hε) ?_
  have hP0 : dataProj U₀ X₀ ≠ 0 := fun h ↦ hS ((dataProj_eq_zero_iff U₀ X₀).mp h)
  have hex : ∃ j : Fin T, dataProj U₀ X₀ *ᵥ Pi.single j (1 : ℝ) ≠ 0 := by
    by_contra hfor; push Not at hfor
    refine hP0 (Matrix.ext fun i j ↦ ?_)
    have hj := congrFun (hfor j) i; simpa [Matrix.mulVec_single] using hj
  obtain ⟨j, hj⟩ := hex; set y := dataProj U₀ X₀ *ᵥ Pi.single j (1 : ℝ)
  have hy_pos : 0 < y ⬝ᵥ y := by
    simpa using (Matrix.PosDef.one : (1 : Matrix (Fin T) (Fin T) ℝ).PosDef).dotProduct_mulVec_pos hj
  have hPy : dataProj U₀ X₀ *ᵥ y = y := by
    dsimp only [y]; rw [Matrix.mulVec_mulVec, dataProj_mul_self]
  have hPEy : (dataProj U₀ X₀ + ε • 1) *ᵥ y = (1 + ε) • y := by
    rw [Matrix.add_mulVec, hPy, Matrix.smul_mulVec, Matrix.one_mulVec, add_smul, one_smul]
  have hle := (posDef_dataProj_add_smul_one U₀ X₀ hε).isHermitian.dotProduct_le_maxEigenvalue_mul y
  rw [hPEy, dotProduct_smul, smul_eq_mul] at hle; exact le_of_mul_le_mul_right hle hy_pos

section DecidableNCor2

variable [DecidableEq n]

/-- The closed-form spectral noise error bound $\rho := \|\Sigma_\xi^{1/2}\| \chi_{nT, 1-\delta}$
from Corollary 2. -/
def mleNoiseErrorBound (S_ξ : Matrix n n ℝ) (T : ℕ) (δ : ℝ) : ℝ :=
  by open scoped Matrix.Norms.L2Operator in
    exact ‖CFC.sqrt S_ξ‖ * chiInvCdf ((Fintype.card n : ℝ) * (T : ℝ)) (1 - δ)

/-- Definitional expansion of `mleNoiseErrorBound`. -/
theorem mleNoiseErrorBound_def (S_ξ : Matrix n n ℝ) (T : ℕ) (δ : ℝ) :
    mleNoiseErrorBound S_ξ T δ =
      by open scoped Matrix.Norms.L2Operator in
        exact ‖CFC.sqrt S_ξ‖ * chiInvCdf ((Fintype.card n : ℝ) * (T : ℝ)) (1 - δ) := by rfl

/-- `mleNoiseErrorBound S_ξ T δ` is always nonnegative. -/
theorem mleNoiseErrorBound_nonneg (S_ξ : Matrix n n ℝ) (T : ℕ) (δ : ℝ) :
    0 ≤ mleNoiseErrorBound S_ξ T δ := by
  open scoped Matrix.Norms.L2Operator in exact mul_nonneg (norm_nonneg _) (chiInvCdf_nonneg _ _)

open scoped Matrix.Norms.L2Operator in
/-- **Spectral norm square of $\Sigma_\xi^{1/2}$**: $\|\Sigma_\xi^{1/2}\|^2 =
\lambda_{\max}(\Sigma_\xi)$ for $\Sigma_\xi \succ 0$. -/
theorem l2_opNorm_cfc_sqrt_sq_eq_maxEigenvalue [Nonempty n] {S_ξ : Matrix n n ℝ}
    (hS : S_ξ.PosDef) : ‖CFC.sqrt S_ξ‖ ^ 2 = hS.isHermitian.maxEigenvalue := by
  have hsym : (CFC.sqrt S_ξ)ᴴ = CFC.sqrt S_ξ :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S_ξ)).isHermitian.eq
  have hsq : CFC.sqrt S_ξ * CFC.sqrt S_ξ = S_ξ := CFC.sqrt_mul_sqrt_self S_ξ hS.posSemidef.nonneg
  calc
    ‖CFC.sqrt S_ξ‖ ^ 2 = ‖CFC.sqrt S_ξ‖ * ‖CFC.sqrt S_ξ‖ := sq _
    _ = ‖(CFC.sqrt S_ξ)ᴴ * CFC.sqrt S_ξ‖ := (Matrix.l2_opNorm_conjTranspose_mul_self _).symm
    _ = ‖S_ξ‖ := by rw [hsym, hsq]
    _ = hS.isHermitian.maxEigenvalue := hS.posSemidef.l2_opNorm_eq_maxEigenvalue

open scoped Matrix.Norms.L2Operator in
/-- For $\Sigma_\xi \succ 0$ on a nonempty index type, $\|\Sigma_\xi^{1/2}\| > 0$. -/
theorem l2_opNorm_cfc_sqrt_pos [Nonempty n] {S_ξ : Matrix n n ℝ} (hS : S_ξ.PosDef) :
    0 < ‖CFC.sqrt S_ξ‖ := by
  have hmax : 0 < hS.isHermitian.maxEigenvalue :=
    hS.minEigenvalue_pos.trans_le hS.isHermitian.minEigenvalue_le_maxEigenvalue
  rw [← l2_opNorm_cfc_sqrt_sq_eq_maxEigenvalue hS, sq] at hmax
  exact pos_of_mul_pos_right hmax (norm_nonneg _)

open scoped Matrix.Norms.L2Operator in
/-- For $\Sigma_\xi \succ 0$ on a nonempty index type,
$\lambda_{\min}(\Sigma_\xi^{-1}) = \|\Sigma_\xi^{1/2}\|^{-2}$. -/
theorem minEigenvalue_inv_eq_inv_l2_opNorm_cfc_sqrt_sq [Nonempty n] {S_ξ : Matrix n n ℝ}
    (hS : S_ξ.PosDef) : hS.inv.isHermitian.minEigenvalue = (‖CFC.sqrt S_ξ‖ ^ 2)⁻¹ := by
  rw [hS.minEigenvalue_inv, l2_opNorm_cfc_sqrt_sq_eq_maxEigenvalue hS]

private lemma dotProduct_one_kronecker_bounds [Nonempty n]
    {B : Matrix n n ℝ} (hB : B.IsHermitian) (M : Matrix n (Fin T) ℝ) :
    hB.minEigenvalue * (M.vec ⬝ᵥ M.vec) ≤ M.vec ⬝ᵥ ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ B) *ᵥ M.vec ∧
      M.vec ⬝ᵥ ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ B) *ᵥ M.vec ≤
        hB.maxEigenvalue * (M.vec ⬝ᵥ M.vec) := by
  have hquad : M.vec ⬝ᵥ ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ B) *ᵥ M.vec =
      ∑ k : Fin T, (fun i ↦ M i k) ⬝ᵥ (B *ᵥ fun i ↦ M i k) := by
    rw [vec_dotProduct_one_kronecker_mulVec, ← sum_col_dotProduct_mulVec_eq_trace]
  have hnorm : M.vec ⬝ᵥ M.vec = ∑ k : Fin T, (fun i ↦ M i k) ⬝ᵥ fun i ↦ M i k := by
    rw [Matrix.vec_dotProduct_vec, ← Matrix.mul_one Mᵀ, ← sum_col_dotProduct_mulVec_eq_trace]
    simp only [Matrix.one_mulVec]
  rw [hquad, hnorm, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun k _ ↦ hB.minEigenvalue_mul_dotProduct_le _,
    Finset.sum_le_sum fun k _ ↦ hB.dotProduct_le_maxEigenvalue_mul _⟩

private lemma dotProduct_kronecker_one_bounds [Nonempty (Fin T)]
    {A : Matrix (Fin T) (Fin T) ℝ} (hA : A.IsHermitian) (W : Matrix n (Fin T) ℝ) :
    hA.minEigenvalue * (W.vec ⬝ᵥ W.vec) ≤ W.vec ⬝ᵥ (A ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ W.vec ∧
      W.vec ⬝ᵥ (A ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ W.vec ≤
        hA.maxEigenvalue * (W.vec ⬝ᵥ W.vec) := by
  have hA_sym : Aᵀ = A := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA
  have hquad : W.vec ⬝ᵥ (A ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ W.vec =
      ∑ i : n, W i ⬝ᵥ (A *ᵥ W i) := by
    rw [Matrix.kronecker_mulVec_vec, Matrix.one_mul, hA_sym, Matrix.vec_dotProduct_vec,
      Matrix.trace_mul_comm]; exact (sum_col_dotProduct_mulVec_eq_trace Wᵀ A).symm
  have hnorm : W.vec ⬝ᵥ W.vec = ∑ i : n, W i ⬝ᵥ W i := by
    have h1 := (sum_col_dotProduct_mulVec_eq_trace Wᵀ (1 : Matrix (Fin T) (Fin T) ℝ)).symm
    rw [Matrix.transpose_transpose, Matrix.mul_one] at h1
    rw [Matrix.vec_dotProduct_vec, Matrix.trace_mul_comm, h1]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Matrix.one_mulVec]; rfl
  rw [hquad, hnorm, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦ hA.minEigenvalue_mul_dotProduct_le _,
    Finset.sum_le_sum fun i _ ↦ hA.dotProduct_le_maxEigenvalue_mul _⟩

private lemma dotProduct_kronecker_bounds [Nonempty (Fin T)] [Nonempty n]
    {A : Matrix (Fin T) (Fin T) ℝ} {B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (w : Fin T × n → ℝ) :
    (hA.isHermitian.minEigenvalue * hB.isHermitian.minEigenvalue) * (w ⬝ᵥ w) ≤
        w ⬝ᵥ (A ⊗ₖ B) *ᵥ w ∧
      w ⬝ᵥ (A ⊗ₖ B) *ᵥ w ≤
        (hA.isHermitian.maxEigenvalue * hB.isHermitian.maxEigenvalue) * (w ⬝ᵥ w) := by
  let W : Matrix n (Fin T) ℝ := Matrix.of fun i k ↦ w (k, i); have hW : W.vec = w := rfl
  let L : Matrix (Fin T) (Fin T) ℝ := CFC.sqrt A
  have hL_sym : Lᵀ = L := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian
  have hLL : L * L = A := CFC.sqrt_mul_sqrt_self A hA.nonneg; let M : Matrix n (Fin T) ℝ := W * L
  have hA_sym : Aᵀ = A := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA.isHermitian
  have hM_quad : M.vec ⬝ᵥ ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ B) *ᵥ M.vec =
      W.vec ⬝ᵥ (A ⊗ₖ B) *ᵥ W.vec := by
    rw [vec_dotProduct_one_kronecker_mulVec, Matrix.kronecker_mulVec_vec,
      Matrix.vec_dotProduct_vec, hA_sym]; dsimp only [M]
    rw [Matrix.transpose_mul, hL_sym, Matrix.mul_assoc L Wᵀ B, Matrix.mul_assoc L (Wᵀ * B) (W * L),
      Matrix.trace_mul_comm L]; simp only [Matrix.mul_assoc, hLL]
  have hM_norm : M.vec ⬝ᵥ M.vec = W.vec ⬝ᵥ (A ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ W.vec := by
    rw [Matrix.kronecker_mulVec_vec, Matrix.one_mul, hA_sym, Matrix.vec_dotProduct_vec,
      Matrix.vec_dotProduct_vec]; dsimp only [M]
    rw [Matrix.transpose_mul, hL_sym, Matrix.mul_assoc L Wᵀ (W * L), Matrix.trace_mul_comm L]
    simp only [Matrix.mul_assoc, hLL]
  have hB_min : 0 ≤ hB.isHermitian.minEigenvalue :=
    hB.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hB
  have hB_max : 0 ≤ hB.isHermitian.maxEigenvalue :=
    hB_min.trans hB.isHermitian.minEigenvalue_le_maxEigenvalue
  have h1 := dotProduct_one_kronecker_bounds hB.isHermitian M
  have h2 := dotProduct_kronecker_one_bounds hA.isHermitian W
  rw [← hW, ← hM_quad]; rw [hM_norm] at h1
  refine ⟨?_, ?_⟩
  · calc
      (hA.isHermitian.minEigenvalue * hB.isHermitian.minEigenvalue) * (W.vec ⬝ᵥ W.vec) =
          hB.isHermitian.minEigenvalue * (hA.isHermitian.minEigenvalue * (W.vec ⬝ᵥ W.vec)) := by
            ring
      _ ≤ hB.isHermitian.minEigenvalue * (W.vec ⬝ᵥ (A ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ W.vec) :=
            mul_le_mul_of_nonneg_left h2.1 hB_min
      _ ≤ M.vec ⬝ᵥ ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ B) *ᵥ M.vec := h1.1
  · calc
      M.vec ⬝ᵥ ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ B) *ᵥ M.vec ≤
          hB.isHermitian.maxEigenvalue * (W.vec ⬝ᵥ (A ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ W.vec) := h1.2
      _ ≤ hB.isHermitian.maxEigenvalue * (hA.isHermitian.maxEigenvalue * (W.vec ⬝ᵥ W.vec)) :=
            mul_le_mul_of_nonneg_left h2.2 hB_max
      _ = (hA.isHermitian.maxEigenvalue * hB.isHermitian.maxEigenvalue) * (W.vec ⬝ᵥ W.vec) := by
            ring

private lemma exists_unit_eigenvector_of_mem_range {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {μ : ℝ} (hμ : μ ∈ Set.range hM.eigenvalues) :
    ∃ u : ι → ℝ, u ⬝ᵥ u = 1 ∧ M *ᵥ u = μ • u := by
  obtain ⟨i, rfl⟩ := hμ
  refine ⟨(hM.eigenvectorBasis i).ofLp, ?_, hM.mulVec_eigenvectorBasis i⟩
  have hnorm : ‖hM.eigenvectorBasis i‖ ^ 2 = 1 := by
    rw [hM.eigenvectorBasis.norm_eq_one i, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hnorm; simpa [dotProduct, Real.norm_eq_abs, sq] using hnorm

/-- For $A \succeq 0$ and $B \succeq 0$,
$\lambda_{\max}(A \otimes B) = \lambda_{\max}(A) \lambda_{\max}(B)$. -/
theorem maxEigenvalue_kronecker_of_posSemidef [Nonempty (Fin T)] [Nonempty n]
    {A : Matrix (Fin T) (Fin T) ℝ} {B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (posSemidef_kronecker hA hB).isHermitian.maxEigenvalue =
      hA.isHermitian.maxEigenvalue * hB.isHermitian.maxEigenvalue := by
  set hAB := (posSemidef_kronecker hA hB).isHermitian
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw1, hwe⟩ := exists_unit_eigenvector_of_mem_range hAB
      hAB.isGreatest_range_eigenvalues_maxEigenvalue.1
    have hq : w ⬝ᵥ (A ⊗ₖ B) *ᵥ w = hAB.maxEigenvalue := by
      rw [hwe, dotProduct_smul, smul_eq_mul, hw1, mul_one]
    have hup := (dotProduct_kronecker_bounds hA hB w).2
    rw [hq, hw1, mul_one] at hup; exact hup
  · obtain ⟨u, hu1, hue⟩ := exists_unit_eigenvector_of_mem_range hA.isHermitian
      hA.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
    obtain ⟨v, hv1, hve⟩ := exists_unit_eigenvector_of_mem_range hB.isHermitian
      hB.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
    let w : Fin T × n → ℝ := fun ij ↦ u ij.1 * v ij.2
    have hw_eig : (A ⊗ₖ B) *ᵥ w =
        (hA.isHermitian.maxEigenvalue * hB.isHermitian.maxEigenvalue) • w :=
      Matrix.kronecker_mulVec_mul_of_mulVec_eq_smul hue hve
    have hw1 : w ⬝ᵥ w = 1 := by
      simp only [w, dotProduct, Fintype.sum_prod_type]
      have hmul : (∑ x : Fin T, ∑ y : n, u x * v y * (u x * v y)) =
          (∑ x : Fin T, u x * u x) * (∑ y : n, v y * v y) := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hmul]; change (u ⬝ᵥ u) * (v ⬝ᵥ v) = 1; rw [hu1, hv1, mul_one]
    have hle := hAB.dotProduct_le_maxEigenvalue_mul w
    rw [hw_eig, dotProduct_smul, smul_eq_mul, hw1, mul_one, mul_one] at hle; exact hle

/-- For $A \succ 0$ and $B \succ 0$,
$\lambda_{\min}((A \otimes B)^{-1}) = (\lambda_{\max}(A) \lambda_{\max}(B))^{-1}$. -/
theorem minEigenvalue_inv_kronecker_of_posDef [Nonempty (Fin T)] [Nonempty n]
    {A : Matrix (Fin T) (Fin T) ℝ} {B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (posDef_kronecker hA hB).inv.isHermitian.minEigenvalue =
      (hA.isHermitian.maxEigenvalue * hB.isHermitian.maxEigenvalue)⁻¹ := by
  rw [(posDef_kronecker hA hB).minEigenvalue_inv]
  exact congrArg Inv.inv (maxEigenvalue_kronecker_of_posSemidef hA.posSemidef hB.posSemidef)

open scoped Matrix.Norms.L2Operator in
/-- **Appendix F regularized inverse minimum eigenvalue formula**:
$\lambda_{\min}((\Sigma_\Delta^\epsilon)^{-1}) = ((1 + \epsilon) \|\Sigma_\xi^{1/2}\|^2)^{-1}$. -/
theorem minEigenvalue_inv_regularizedErrorCov [Nonempty (Fin T)] [Nonempty n]
    (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ)
    (hS_ne : stackedDataMatrix U₀ X₀ ≠ 0) {S_ξ : Matrix n n ℝ} (hS : S_ξ.PosDef)
    {ε : ℝ} (hε : 0 < ε) :
    (posDef_regularizedErrorCov U₀ X₀ hS hε).inv.isHermitian.minEigenvalue =
      ((1 + ε) * ‖CFC.sqrt S_ξ‖ ^ 2)⁻¹ := by
  change (posDef_kronecker (posDef_dataProj_add_smul_one U₀ X₀ hε)
    hS).inv.isHermitian.minEigenvalue = _
  rw [minEigenvalue_inv_kronecker_of_posDef (posDef_dataProj_add_smul_one U₀ X₀ hε) hS,
    maxEigenvalue_dataProj_add_smul_one_eq U₀ X₀ hS_ne hε,
    l2_opNorm_cfc_sqrt_sq_eq_maxEigenvalue hS]

/-- **Appendix F regularized ambiguity radius formula**:
$\rho(\Sigma_\Delta^\epsilon, \delta) = \sqrt{1 + \epsilon} \, \|\Sigma_\xi^{1/2}\|
\chi_{nT, 1-\delta}$. -/
theorem ambiguityRadius_regularizedErrorCov [Nonempty (Fin T)] [Nonempty n]
    (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ)
    (hS_ne : stackedDataMatrix U₀ X₀ ≠ 0) {S_ξ : Matrix n n ℝ} (hS : S_ξ.PosDef)
    {ε : ℝ} (hε : 0 < ε) (δ : ℝ) :
    ambiguityRadius (posDef_regularizedErrorCov U₀ X₀ hS hε) δ =
      Real.sqrt (1 + ε) * mleNoiseErrorBound S_ξ T δ := by
  open scoped Matrix.Norms.L2Operator in
  rw [ambiguityRadius_def, minEigenvalue_inv_regularizedErrorCov U₀ X₀ hS_ne hS hε,
    Real.sqrt_inv, div_inv_eq_mul, Real.sqrt_mul (by linarith),
    Real.sqrt_sq (norm_nonneg (CFC.sqrt S_ξ)), mleNoiseErrorBound_def]
  ring

open scoped Matrix.Norms.L2Operator in
/-- **Appendix F limit of $\lambda_{\min}((\Sigma_\Delta^\epsilon)^{-1})$ as $\epsilon \to 0^+$**:
the actual minimum eigenvalue of $(\Sigma_\Delta^\epsilon)^{-1}$ converges to
$\|\Sigma_\xi^{1/2}\|^{-2}$ along `𝓝[>] (0 : ℝ)`. -/
theorem tendsto_minEigenvalue_inv_regularizedErrorCov [Nonempty (Fin T)] [Nonempty n]
    (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ)
    (hS_ne : stackedDataMatrix U₀ X₀ ≠ 0) {S_ξ : Matrix n n ℝ} (hS : S_ξ.PosDef) :
    Tendsto
      (fun ε : ℝ ↦
        if hε : 0 < ε then (posDef_regularizedErrorCov U₀ X₀ hS hε).inv.isHermitian.minEigenvalue
        else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 ((‖CFC.sqrt S_ξ‖ ^ 2)⁻¹)) := by
  have hne : ‖CFC.sqrt S_ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (l2_opNorm_cfc_sqrt_pos hS).ne'
  have hcont : ContinuousAt (fun ε : ℝ ↦ ((1 + ε) * ‖CFC.sqrt S_ξ‖ ^ 2)⁻¹) 0 := by
    refine ContinuousAt.inv₀ (by fun_prop) ?_; simpa using hne
  have hlim : Tendsto (fun ε : ℝ ↦ ((1 + ε) * ‖CFC.sqrt S_ξ‖ ^ 2)⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 ((‖CFC.sqrt S_ξ‖ ^ 2)⁻¹)) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hpos : 0 < ε := hε
  rw [dite_eq_left hpos, minEigenvalue_inv_regularizedErrorCov U₀ X₀ hS_ne hS hpos]

/-- **Appendix F & Corollary 2 limit of the regularized ambiguity radius as $\epsilon \to 0^+$**:
the actual radius `ambiguityRadius (posDef_regularizedErrorCov U₀ X₀ hS hε) δ` converges to
`mleNoiseErrorBound S_ξ T δ` along `𝓝[>] (0 : ℝ)`. -/
theorem tendsto_ambiguityRadius_regularizedErrorCov [Nonempty (Fin T)] [Nonempty n]
    (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ)
    (hS_ne : stackedDataMatrix U₀ X₀ ≠ 0) {S_ξ : Matrix n n ℝ} (hS : S_ξ.PosDef) (δ : ℝ) :
    Tendsto
      (fun ε : ℝ ↦
        if hε : 0 < ε then ambiguityRadius (posDef_regularizedErrorCov U₀ X₀ hS hε) δ else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (mleNoiseErrorBound S_ξ T δ)) := by
  have hcont : Continuous (fun ε : ℝ ↦ Real.sqrt (1 + ε) * mleNoiseErrorBound S_ξ T δ) := by
    fun_prop
  have hlim : Tendsto (fun ε : ℝ ↦ Real.sqrt (1 + ε) * mleNoiseErrorBound S_ξ T δ)
      (𝓝[>] (0 : ℝ)) (𝓝 (mleNoiseErrorBound S_ξ T δ)) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hpos : 0 < ε := hε
  rw [dite_eq_left hpos, ambiguityRadius_regularizedErrorCov U₀ X₀ hS_ne hS hpos δ]

/-- **Corollary 2 (direct unregularized MLE error bound)**: if $\Xi_{0,T}$ is consistent and lies in
the $(1-\delta)$-ellipsoid, then $\Xi_{0,T} - \Xi_{0,T}^\star \in
\Delta_{\mathrm{F}}(\|\Sigma_\xi^{1/2}\| \chi_{nT, 1-\delta}) \cap
\Delta(\|\Sigma_\xi^{1/2}\| \chi_{nT, 1-\delta})$. -/
theorem norm_mleError_le_mleNoiseErrorBound [Nonempty n]
    {U₀ : Matrix m (Fin T) ℝ} {X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ}
    {S_ξ : Matrix n n ℝ} (hS : S_ξ.PosDef) (hΞ : IsDataConsistent U₀ X₀ X₁ Ξ₀) (δ : ℝ)
    (hellip : Ξ₀.vec ⬝ᵥ ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ S_ξ⁻¹) *ᵥ Ξ₀.vec ≤
      chiInvCdf ((Fintype.card n : ℝ) * (T : ℝ)) (1 - δ) ^ 2) :
    (Ξ₀ - mleNoiseEst U₀ X₀ X₁) ∈ frobeniusUncertaintySet (mleNoiseErrorBound S_ξ T δ) ∧
      (Ξ₀ - mleNoiseEst U₀ X₀ X₁) ∈ spectralUncertaintySet (mleNoiseErrorBound S_ξ T δ) := by
  set ΔΞ := Ξ₀ - mleNoiseEst U₀ X₀ X₁
  have hF : ΔΞ ∈ frobeniusUncertaintySet (mleNoiseErrorBound S_ξ T δ) := by
    open scoped Matrix.Norms.Frobenius in
    change ‖ΔΞ‖ ≤ mleNoiseErrorBound S_ξ T δ
    have hpyth := hΞ.trace_quadOverLin_eq_add S_ξ⁻¹
    have hnn := trace_transpose_mul_inv_mul_nonneg hS (mleNoiseEst U₀ X₀ X₁)
    have hΔ_quad : ΔΞ.vec ⬝ᵥ ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ S_ξ⁻¹) *ᵥ ΔΞ.vec ≤
        chiInvCdf ((Fintype.card n : ℝ) * (T : ℝ)) (1 - δ) ^ 2 := by
      rw [vec_dotProduct_one_kronecker_mulVec] at hellip ⊢; linarith
    have hlow := (dotProduct_one_kronecker_bounds hS.inv.isHermitian ΔΞ).1
    have hnorm_sq : ‖ΔΞ‖ ^ 2 = ΔΞ.vec ⬝ᵥ ΔΞ.vec :=
      (frobenius_norm_sq_eq_trace_eq_vec_dotProduct ΔΞ).1.trans
        (frobenius_norm_sq_eq_trace_eq_vec_dotProduct ΔΞ).2
    have hpos : 0 < @Norm.norm (Matrix n n ℝ) instL2OpNormedAddCommGroup.toNorm (CFC.sqrt S_ξ) :=
      l2_opNorm_cfc_sqrt_pos hS
    have hmin : hS.inv.isHermitian.minEigenvalue =
        (@Norm.norm (Matrix n n ℝ) instL2OpNormedAddCommGroup.toNorm (CFC.sqrt S_ξ) ^ 2)⁻¹ :=
      minEigenvalue_inv_eq_inv_l2_opNorm_cfc_sqrt_sq hS
    have hsq : ‖ΔΞ‖ ^ 2 ≤ mleNoiseErrorBound S_ξ T δ ^ 2 := by
      rw [mleNoiseErrorBound_def, mul_pow, ← inv_mul_le_iff₀ (pow_pos hpos 2), ← hmin, hnorm_sq]
      exact hlow.trans hΔ_quad
    exact (sq_le_sq₀ (norm_nonneg ΔΞ) (mleNoiseErrorBound_nonneg S_ξ T δ)).mp hsq
  exact ⟨hF, frobeniusUncertaintySet_subset_spectralUncertaintySet _ hF⟩

/-- **Corollary 2 (unconditional singular-covariance Frobenius probabilistic guarantee)**:
for any $\Sigma_\xi \succ 0$ and $\delta > 0$, the exact MLE estimation error law
`gaussianErrorMeasure (mleErrorCov U₀ X₀ S_ξ)` assigns probability at least $1 - \delta$ to the
Frobenius ambiguity ball of radius $\rho = \|\Sigma_\xi^{1/2}\| \chi_{nT, 1-\delta}$. -/
theorem gaussianErrorMeasure_mleErrorCov_frobeniusUncertaintySet_ge [Nonempty n]
    (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ)
    {S_ξ : Matrix n n ℝ} (hS : S_ξ.PosDef) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (gaussianErrorMeasure (mleErrorCov U₀ X₀ S_ξ)).real
      (frobeniusUncertaintySet (mleNoiseErrorBound S_ξ T δ)) := by
  set S₁ : Matrix (Fin T × n) (Fin T × n) ℝ := (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ S_ξ
  have hS₁ : S₁.PosDef := posDef_kronecker Matrix.PosDef.one hS
  have hS₁_inv : S₁⁻¹ = (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ S_ξ⁻¹ := by
    have hdet : IsUnit S_ξ.det := (Matrix.isUnit_iff_isUnit_det S_ξ).mp hS.isUnit
    refine Matrix.inv_eq_right_inv ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_nonsing_inv S_ξ hdet,
      Matrix.one_kronecker_one]
  set g : Matrix n (Fin T) ℝ → Matrix n (Fin T) ℝ := fun Ξ₀ ↦ Ξ₀ * dataProj U₀ X₀
  have hg : Continuous g := by fun_prop
  set ρ := mleNoiseErrorBound S_ξ T δ
  set F : Set (Matrix n (Fin T) ℝ) := frobeniusUncertaintySet ρ
  have hF_eq : F = {ΔΞ : Matrix n (Fin T) ℝ | ΔΞ.vec ⬝ᵥ ΔΞ.vec ≤ ρ ^ 2} := by
    ext ΔΞ
    open scoped Matrix.Norms.Frobenius in
    have hnsq : ‖ΔΞ‖ ^ 2 = ΔΞ.vec ⬝ᵥ ΔΞ.vec :=
      (frobenius_norm_sq_eq_trace_eq_vec_dotProduct ΔΞ).1.trans
        (frobenius_norm_sq_eq_trace_eq_vec_dotProduct ΔΞ).2
    change ‖ΔΞ‖ ≤ ρ ↔ ΔΞ.vec ⬝ᵥ ΔΞ.vec ≤ ρ ^ 2
    rw [← hnsq, sq_le_sq₀ (norm_nonneg ΔΞ) (mleNoiseErrorBound_nonneg S_ξ T δ)]
  have hdot_cont : Continuous (fun ΔΞ : Matrix n (Fin T) ℝ ↦ ΔΞ.vec ⬝ᵥ ΔΞ.vec) := by
    change Continuous fun ΔΞ : Matrix n (Fin T) ℝ ↦
      ∑ ik : Fin T × n, ΔΞ ik.2 ik.1 * ΔΞ ik.2 ik.1
    fun_prop
  have hF_meas : MeasurableSet F := by
    rw [hF_eq]
    exact (isClosed_le hdot_cont continuous_const).measurableSet
  have hLaw := hasLaw_quadForm_gaussianErrorMeasure hS₁
  set ν := TauCeti.Probability.chiSquaredMeasure ((Fintype.card n : ℝ) * (T : ℝ))
  set q : Matrix n (Fin T) ℝ → ℝ := fun ΔΞ ↦ ΔΞ.vec ⬝ᵥ S₁⁻¹ *ᵥ ΔΞ.vec
  have hcdf : 1 - δ ≤ ProbabilityTheory.cdf ν (chiSqInvCdf ((Fintype.card n : ℝ) * (T : ℝ))
      (1 - δ)) := MeasureTheory.Measure.le_cdf_quantile ν (by linarith)
  have hmap : ProbabilityTheory.cdf ν (chiSqInvCdf ((Fintype.card n : ℝ) * (T : ℝ)) (1 - δ)) =
      (gaussianErrorMeasure S₁).real {Ξ₀ | Ξ₀.vec ∈ ellipsoidalUncertaintySet S₁ δ} := by
    rw [← hLaw.map_eq, MeasureTheory.Measure.cdf_map _ q hLaw.aemeasurable]
    congr 1; ext Ξ₀; simp [q]
  have hsub : {Ξ₀ : Matrix n (Fin T) ℝ | Ξ₀.vec ∈ ellipsoidalUncertaintySet S₁ δ} ⊆ g ⁻¹' F := by
    intro Ξ₀ hmem
    have hellip : Ξ₀.vec ⬝ᵥ ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ S_ξ⁻¹) *ᵥ Ξ₀.vec ≤
        chiInvCdf ((Fintype.card n : ℝ) * (T : ℝ)) (1 - δ) ^ 2 := by
      simpa [ellipsoidalUncertaintySet_def, hS₁_inv] using hmem
    have hCons : IsDataConsistent U₀ X₀ Ξ₀ Ξ₀ := by
      rw [isDataConsistent_iff, sub_self, Matrix.zero_mul]
    have hFmem := (norm_mleError_le_mleNoiseErrorBound hS hCons δ hellip).1
    rw [hCons.sub_mleNoiseEst_eq_mul_dataProj] at hFmem
    exact hFmem
  rw [← map_mleError_gaussianErrorMeasure U₀ X₀ hS.posSemidef,
    MeasureTheory.map_measureReal_apply hg.measurable hF_meas]
  exact (hcdf.trans_eq hmap).trans (MeasureTheory.measureReal_mono hsub)

/-- **Corollary 2 (unconditional singular-covariance spectral probabilistic guarantee)**:
for any $\Sigma_\xi \succ 0$ and $\delta > 0$, the exact MLE estimation error law
`gaussianErrorMeasure (mleErrorCov U₀ X₀ S_ξ)` assigns probability at least $1 - \delta$ to the
spectral ambiguity ball of radius $\rho = \|\Sigma_\xi^{1/2}\| \chi_{nT, 1-\delta}$. -/
theorem gaussianErrorMeasure_mleErrorCov_spectralUncertaintySet_ge [Nonempty n]
    (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ)
    {S_ξ : Matrix n n ℝ} (hS : S_ξ.PosDef) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (gaussianErrorMeasure (mleErrorCov U₀ X₀ S_ξ)).real
      (spectralUncertaintySet (mleNoiseErrorBound S_ξ T δ)) :=
  (gaussianErrorMeasure_mleErrorCov_frobeniusUncertaintySet_ge U₀ X₀ hS hδ).trans
    (MeasureTheory.measureReal_mono (frobeniusUncertaintySet_subset_spectralUncertaintySet _))

end DecidableNCor2

end NoiseErrorBound

end Papers.arxiv_2312_05833

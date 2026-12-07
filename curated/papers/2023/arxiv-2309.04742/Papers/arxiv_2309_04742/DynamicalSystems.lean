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

public import Papers.arxiv_2309_04742.Defs
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Ensemble Statistics, Interacting Particle Systems, Mean-Field ODEs, and Affine Invariance

Ensemble empirical statistics, homotopy and deterministic second-order interacting particle
systems (IPSs), mean-field Gaussian ODEs and equilibria, and exact affine equivariance for
Diksha Bhandari, Jakiw Pidstrigach, and Sebastian Reich, *Affine Invariant ensemble transform
methods to improve predictive uncertainty in neural networks* (`arXiv:2309.04742v1`,
Sections 2 and 3.1):

1. **Ensemble empirical statistics and measure moments (`Section 2`)**: empirical measure
   `empMeasure` ($\mu_\theta$), mean `empMean` ($m_\theta$), deviation matrix `ensDev` ($\Theta$),
   and covariance `empCov` ($P_\theta = \frac{1}{J}\Theta\Theta^{\mathrm{T}}$), linked to
   `TauCeti.finiteMean`, `Matrix.sampleCovariance`, `TauCeti.covMatrix`, and
   `multivariateGaussian`.
2. **Homotopy and deterministic second-order dynamical samplers (`Section 2.1`, `Section 2.2`,
   `Section 3.1`)**: measure-dependent drifts `homotopyDrift` and `aldiDrift`, equivalence of the
   $J$-particle ODEs with the mean and deviation ODEs, empirical covariance ODEs, mean-field
   Gaussian ODEs (`meanFieldMeanRHS`, `meanFieldCovRHS`) and equilibria
   (`meanFieldEquilibrium_iff`), and exact affine equivariance (`aldiDrift_affine_equivariant`,
   `aldiParticleRHS_linear_equivariant`).

## Main declarations

- `Papers.arxiv_2309_04742.empMeasure`, `Papers.arxiv_2309_04742.empMean`,
  `Papers.arxiv_2309_04742.ensDev`, `Papers.arxiv_2309_04742.empCov`,
  `Papers.arxiv_2309_04742.measureMean`, `Papers.arxiv_2309_04742.measureCov`,
  `Papers.arxiv_2309_04742.measureExp`, `Papers.arxiv_2309_04742.measureExpMat`,
  `Papers.arxiv_2309_04742.posSemidef_empCov`, `Papers.arxiv_2309_04742.trace_empCov_eq`.
- `Papers.arxiv_2309_04742.homotopyDrift`, `Papers.arxiv_2309_04742.homotopyParticleRHS`,
  `Papers.arxiv_2309_04742.homotopyMeanRHS`, `Papers.arxiv_2309_04742.homotopyDevRHS`,
  `Papers.arxiv_2309_04742.homotopyCovRHS`,
  `Papers.arxiv_2309_04742.homotopyParticleODE_iff_mean_dev`,
  `Papers.arxiv_2309_04742.hasDerivAt_empCov_of_homotopyParticleODE`.
- `Papers.arxiv_2309_04742.aldiDrift`, `Papers.arxiv_2309_04742.aldiParticleRHS`,
  `Papers.arxiv_2309_04742.aldiMeanRHS`, `Papers.arxiv_2309_04742.aldiDevRHS`,
  `Papers.arxiv_2309_04742.aldiCovRHS`,
  `Papers.arxiv_2309_04742.aldiParticleODE_iff_mean_dev`,
  `Papers.arxiv_2309_04742.hasDerivAt_empCov_of_aldiParticleODE`.
- `Papers.arxiv_2309_04742.meanFieldMeanRHS`, `Papers.arxiv_2309_04742.meanFieldCovRHS`,
  `Papers.arxiv_2309_04742.aldiMeanFieldParticleRHS`,
  `Papers.arxiv_2309_04742.meanFieldEquilibrium_iff`,
  `Papers.arxiv_2309_04742.affineTransformEnsemble`,
  `Papers.arxiv_2309_04742.aldiDrift_affine_equivariant`,
  `Papers.arxiv_2309_04742.aldiParticleRHS_linear_equivariant`.

## Source correspondence

- `journal.tex` (`arXiv:2309.04742v1`):
  - Section 2 (`\label{sec:methods}`, lines 195–220): `empMean`,
    `empCov`, `ensDev`, `empMeasure`.
  - Section 2.1 (`\label{sec:homotopy_som}`, lines 246–270): `homotopyDrift`,
    `homotopyParticleODE_iff_mean_dev`.
  - Section 2.2 (`\label{sec:infinite_det_som}`, lines 289–309) & Section 3.1 (lines 457–505,
    555–558): `aldiDrift`, `aldiParticleODE_iff_mean_dev`, `meanFieldMeanRHS`,
    `meanFieldCovRHS`, `meanFieldEquilibrium_iff`,
    `aldiDrift_affine_equivariant`, `aldiParticleRHS_linear_equivariant`.

## Formalization notes

In Section 3.1 (`\label{equ:aldi mf particles}`, line 487), the compiled source prints `+` on the
prior precision term despite `-` in `\label{equ:aldiode}` (line 295) and
`\label{equ:mflmeancovevolution}` (lines 476–479); `aldiMeanFieldParticleRHS` uses the consistent
`-` sign and `Errata.lean` documents the sign discrepancy.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2309_04742

/-! ### 1. Ensemble Empirical Statistics and Measure Moments (`Section 2`) -/

section EnsembleStatistics

variable {D J : ℕ}

/-- Empirical probability measure `μ_θ = (1 / J) ∑_j δ_{θ^j}` of a $J$-particle ensemble. -/
def empMeasure (θ : Fin J → EuclideanSpace ℝ (Fin D)) : Measure (EuclideanSpace ℝ (Fin D)) :=
  (TauCeti.Probability.empiricalFiniteMeasure θ : Measure (EuclideanSpace ℝ (Fin D)))

theorem empMeasure_def (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    empMeasure θ =
      (TauCeti.Probability.empiricalFiniteMeasure θ : Measure (EuclideanSpace ℝ (Fin D))) :=
  (rfl)

/-- Empirical mean `m_θ = (1 / J) ∑_j θ^j` (`eqn:emp_mean`). -/
def empMean (θ : Fin J → EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  TauCeti.finiteMean ℝ θ

theorem empMean_def (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    empMean θ = TauCeti.finiteMean ℝ θ := (rfl)

theorem empMean_eq_smul_sum (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    empMean θ = ((J : ℝ)⁻¹) • ∑ j : Fin J, θ j := by
  simp [empMean, TauCeti.finiteMean_eq_inv_smul_sum]

/-- Ensemble deviation matrix `Θ ∈ ℝ^{D × J}` with entries `Θ_{i,j} = (θ^j - m_θ)_i`
(`eqn:ens_dev`). -/
def ensDev (θ : Fin J → EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin J) ℝ :=
  fun i j ↦ (θ j - empMean θ) i

theorem ensDev_def (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    ensDev θ = fun i j ↦ (θ j - empMean θ) i := (rfl)

@[simp]
theorem ensDev_apply (θ : Fin J → EuclideanSpace ℝ (Fin D)) (i : Fin D) (j : Fin J) :
    ensDev θ i j = (θ j - empMean θ) i := (rfl)

/-- Empirical covariance matrix `P_θ = (1 / J) Θ Θᵀ` (`eqn:emp_cov`). -/
def empCov (θ : Fin J → EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.sampleCovariance (ensDev θ)

theorem empCov_def (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    empCov θ = Matrix.sampleCovariance (ensDev θ) := (rfl)

/-- Symmetry of the empirical covariance matrix. -/
theorem isSymm_empCov (θ : Fin J → EuclideanSpace ℝ (Fin D)) : (empCov θ).IsSymm :=
  (Matrix.isHermitian_sampleCovariance (ensDev θ)).isSymm

/-- Positive semidefiniteness of the empirical covariance matrix. -/
theorem posSemidef_empCov (θ : Fin J → EuclideanSpace ℝ (Fin D)) : (empCov θ).PosSemidef :=
  Matrix.posSemidef_sampleCovariance (ensDev θ)

/-- Explicit sum formula `P_θ = (1 / J) • ∑_j (θ^j - m_θ) ⊗ (θ^j - m_θ)` (`eqn:emp_cov`). -/
theorem empCov_eq_smul_sum_vecMulVec (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    empCov θ =
      (1 / (J : ℝ)) • ∑ j : Fin J,
        Matrix.vecMulVec (θ j - empMean θ).ofLp (θ j - empMean θ).ofLp := by
  ext i k
  simp only [empCov_def, Matrix.sampleCovariance_apply, Matrix.smul_apply, smul_eq_mul,
    one_div, Matrix.sum_apply, Matrix.vecMulVec_apply, Fintype.card_fin, star_trivial, ensDev_apply]

/-- Explicit matrix product formula `P_θ = (1 / J) • (Θ * Θᵀ)` (`eqn:emp_cov`). -/
theorem empCov_eq_smul_ensDev_mul_transpose (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    empCov θ = (1 / (J : ℝ)) • (ensDev θ * (ensDev θ)ᵀ) := by
  ext i k
  simp only [empCov_def, Matrix.sampleCovariance_apply, Matrix.smul_apply, smul_eq_mul,
    one_div, Matrix.mul_apply, Matrix.transpose_apply, Fintype.card_fin, star_trivial, ensDev_apply]

/-- Trace identity `tr(P_θ) = (1 / J) * ∑_j ‖θ^j - m_θ‖^2`. -/
theorem trace_empCov_eq (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    (empCov θ).trace = (1 / (J : ℝ)) * ∑ j : Fin J, ‖θ j - empMean θ‖ ^ 2 := by
  rw [empCov_def, ← RCLike.re_to_real (x := (Matrix.sampleCovariance (ensDev θ)).trace),
    Matrix.re_trace_sampleCovariance]
  simp only [Fintype.card_fin]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Centered ensemble deviations sum to zero when `0 < J`. -/
theorem sum_sub_empMean_eq_zero (hJ : 0 < J) (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    ∑ j : Fin J, (θ j - empMean θ) = 0 := by
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    empMean_eq_smul_sum, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hJ0, one_smul,
    sub_self]

/-- Measure-level mean `m_μ = ∫ x dμ(x)`. -/
def measureMean (μ : Measure (EuclideanSpace ℝ (Fin D))) : EuclideanSpace ℝ (Fin D) :=
  ∫ x, x ∂μ

theorem measureMean_def (μ : Measure (EuclideanSpace ℝ (Fin D))) :
    measureMean μ = ∫ x, x ∂μ := (rfl)

/-- Measure-level covariance `P_μ = covMatrix μ`. -/
def measureCov (μ : Measure (EuclideanSpace ℝ (Fin D))) : Matrix (Fin D) (Fin D) ℝ :=
  TauCeti.covMatrix μ

theorem measureCov_def (μ : Measure (EuclideanSpace ℝ (Fin D))) :
    measureCov μ = TauCeti.covMatrix μ := (rfl)

/-- Measure-level expectation `μ[f] = ∫ f(x) dμ(x)`. -/
def measureExp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure (EuclideanSpace ℝ (Fin D))) (f : EuclideanSpace ℝ (Fin D) → E) : E :=
  ∫ x, f x ∂μ

theorem measureExp_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure (EuclideanSpace ℝ (Fin D))) (f : EuclideanSpace ℝ (Fin D) → E) :
    measureExp μ f = ∫ x, f x ∂μ := (rfl)

/-- Entrywise measure-level expectation `μ[F]_{i,j} = ∫ F(x)_{i,j} dμ(x)` for matrix-valued
integrands. -/
def measureExpMat {m n : Type*} (μ : Measure (EuclideanSpace ℝ (Fin D)))
    (F : EuclideanSpace ℝ (Fin D) → Matrix m n ℝ) : Matrix m n ℝ :=
  fun i j ↦ ∫ x, F x i j ∂μ

theorem measureExpMat_def {m n : Type*} (μ : Measure (EuclideanSpace ℝ (Fin D)))
    (F : EuclideanSpace ℝ (Fin D) → Matrix m n ℝ) :
    measureExpMat μ F = fun i j ↦ ∫ x, F x i j ∂μ := (rfl)

@[simp]
theorem measureExpMat_apply {m n : Type*} (μ : Measure (EuclideanSpace ℝ (Fin D)))
    (F : EuclideanSpace ℝ (Fin D) → Matrix m n ℝ) (i : m) (j : n) :
    measureExpMat μ F i j = ∫ x, F x i j ∂μ := (rfl)

/-- Expectation against `empMeasure θ` equals the ensemble average. -/
theorem measureExp_empMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (θ : Fin J → EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → E) :
    measureExp (empMeasure θ) f = ((J : ℝ)⁻¹) • ∑ j : Fin J, f (θ j) := by
  simpa [measureExp, empMeasure] using
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass (x := θ) f

/-- Matrix-valued expectation against `empMeasure θ` equals the ensemble average. -/
theorem measureExpMat_empMeasure {m n : Type*} (θ : Fin J → EuclideanSpace ℝ (Fin D))
    (F : EuclideanSpace ℝ (Fin D) → Matrix m n ℝ) :
    measureExpMat (empMeasure θ) F = ((J : ℝ)⁻¹) • ∑ j : Fin J, F (θ j) := by
  ext i k
  have h := measureExp_empMeasure θ (fun x ↦ F x i k)
  simpa [measureExp, smul_eq_mul, Matrix.sum_apply] using h

/-- `measureMean (empMeasure θ) = empMean θ`. -/
@[simp]
theorem measureMean_empMeasure (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    measureMean (empMeasure θ) = empMean θ := by
  rw [measureMean, ← measureExp, measureExp_empMeasure, empMean_eq_smul_sum]

/-- `measureCov (empMeasure θ) = empCov θ` whenever `0 < J`. -/
@[simp]
theorem measureCov_empMeasure (hJ : 0 < J) (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    measureCov (empMeasure θ) = empCov θ := by
  have : Nonempty (Fin J) := Fin.pos_iff_nonempty.mp hJ
  ext i k
  rw [measureCov, TauCeti.covMatrix_apply, covariance, empCov_eq_smul_sum_vecMulVec]
  have hmi : ∫ z : EuclideanSpace ℝ (Fin D), z i ∂empMeasure θ = empMean θ i := by
    have hi := measureExp_empMeasure θ (fun z ↦ z i)
    simpa [measureExp, empMean_eq_smul_sum, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul] using hi
  have hmk : ∫ z : EuclideanSpace ℝ (Fin D), z k ∂empMeasure θ = empMean θ k := by
    have hk := measureExp_empMeasure θ (fun z ↦ z k)
    simpa [measureExp, empMean_eq_smul_sum, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul] using hk
  rw [hmi, hmk]
  have hint : ∫ z : EuclideanSpace ℝ (Fin D), (z i - empMean θ i) * (z k - empMean θ k)
      ∂empMeasure θ = ((J : ℝ)⁻¹) * ∑ j : Fin J, (θ j i - empMean θ i) * (θ j k - empMean θ k) := by
    simpa [measureExp, smul_eq_mul] using
      measureExp_empMeasure θ (fun z ↦ (z i - empMean θ i) * (z k - empMean θ k))
  rw [hint]
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply, one_div]

/-- For a Gaussian `μ = N(m, P)`, `measureMean μ = m`. -/
@[simp]
theorem measureMean_multivariateGaussian (m : EuclideanSpace ℝ (Fin D))
    (P : Matrix (Fin D) (Fin D) ℝ) :
    measureMean (multivariateGaussian m P) = m :=
  integral_id_multivariateGaussian

/-- For a Gaussian `μ = N(m, P)` with `P` positive semidefinite, `measureCov μ = P`. -/
@[simp]
theorem measureCov_multivariateGaussian (m : EuclideanSpace ℝ (Fin D))
    {P : Matrix (Fin D) (Fin D) ℝ} (hP : P.PosSemidef) :
    measureCov (multivariateGaussian m P) = P :=
  TauCeti.Probability.covMatrix_multivariateGaussian m hP

/-- `measureExpMat μ (logisticWeightMat Φ)` is symmetric for every measure `μ`. -/
theorem isSymm_measureExpMat_logisticWeightMat {N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin D))) :
    (measureExpMat μ (logisticWeightMat Φ)).IsSymm := by
  ext i k
  simp only [Matrix.transpose_apply, measureExpMat_apply]
  congr 1
  ext x
  exact (isSymm_logisticWeightMat Φ x).apply i k

/-- `measureExpMat μ (logisticWeightMat Φ)` is positive semidefinite for every measure `μ`. -/
theorem posSemidef_measureExpMat_logisticWeightMat {N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin D))) :
    (measureExpMat μ (logisticWeightMat Φ)).PosSemidef := by
  have hdiag : measureExpMat μ (logisticWeightMat Φ) =
      Matrix.diagonal (fun n ↦ ∫ x, logisticProb Φ x n * (1 - logisticProb Φ x n) ∂μ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [measureExpMat_apply, logisticWeightMat_apply_self, Matrix.diagonal_apply_eq]
    · simp only [measureExpMat_apply, logisticWeightMat_apply_ne Φ _ hij, integral_zero,
        Matrix.diagonal_apply_ne _ hij]
  rw [hdiag]
  refine Matrix.PosSemidef.diagonal fun n ↦ integral_nonneg fun x ↦ ?_
  change 0 ≤ logisticProb Φ x n * (1 - logisticProb Φ x n)
  rw [logisticProb_apply]
  exact sigmoid_mul_one_sub_nonneg _

/-- Operator norm bound `matOpNorm (measureExpMat μ (logisticWeightMat Φ)) ≤ 1 / 4`
for any probability measure `μ`. -/
theorem matOpNorm_measureExpMat_logisticWeightMat_le {N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin D))) [IsProbabilityMeasure μ] :
    matOpNorm (measureExpMat μ (logisticWeightMat Φ)) ≤ 1 / 4 := by
  have hdiag : measureExpMat μ (logisticWeightMat Φ) =
      Matrix.diagonal (fun n ↦ ∫ x, logisticProb Φ x n * (1 - logisticProb Φ x n) ∂μ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [measureExpMat_apply, logisticWeightMat_apply_self, Matrix.diagonal_apply_eq]
    · simp only [measureExpMat_apply, logisticWeightMat_apply_ne Φ _ hij, integral_zero,
        Matrix.diagonal_apply_ne _ hij]
  rw [hdiag]
  refine matOpNorm_diagonal_le (by norm_num) fun n ↦ ?_
  have hcont_sig : Continuous Real.sigmoid := continuous_sigmoid
  have hcont_fn : Continuous (fun x : EuclideanSpace ℝ (Fin D) ↦
      logisticProb Φ x n * (1 - logisticProb Φ x n)) := by
    simp_rw [logisticProb_apply]
    have hin : Continuous (fun x : EuclideanSpace ℝ (Fin D) ↦ ⟪x, featureCol Φ n⟫) :=
      continuous_inner.comp (continuous_id.prodMk (continuous_const (y := featureCol Φ n)))
    exact (hcont_sig.comp hin).mul (continuous_const.sub (hcont_sig.comp hin))
  have hint : Integrable (fun x ↦ logisticProb Φ x n * (1 - logisticProb Φ x n)) μ := by
    refine Integrable.of_bound hcont_fn.aestronglyMeasurable (1 / 4 : ℝ)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, logisticProb_apply, abs_of_nonneg (sigmoid_mul_one_sub_nonneg _)]
    exact sigmoid_mul_one_sub_le _
  have hnonneg : 0 ≤ ∫ x, logisticProb Φ x n * (1 - logisticProb Φ x n) ∂μ := by
    refine integral_nonneg fun x ↦ ?_
    change 0 ≤ logisticProb Φ x n * (1 - logisticProb Φ x n)
    rw [logisticProb_apply]
    exact sigmoid_mul_one_sub_nonneg _
  rw [abs_of_nonneg hnonneg]
  calc
    ∫ x, logisticProb Φ x n * (1 - logisticProb Φ x n) ∂μ
        ≤ ∫ _x, (1 / 4 : ℝ) ∂μ := by
          refine integral_mono hint (integrable_const (1 / 4 : ℝ)) fun x ↦ ?_
          change logisticProb Φ x n * (1 - logisticProb Φ x n) ≤ 1 / 4
          rw [logisticProb_apply]
          exact sigmoid_mul_one_sub_le _
    _ = 1 / 4 := by simp

end EnsembleStatistics

/-! ### 2. Homotopy and Second-Order IPS ODEs, Equilibria, and Affine Invariance -/

section InteractingParticleSystems

variable {D N J : ℕ}

private lemma toEuclideanLin_mul {m n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin := by
  ext x i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma hasDerivAt_piLp_iff {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)} {s : ℝ} :
    HasDerivAt f v s ↔ ∀ i : Fin n, HasDerivAt (fun t ↦ f t i) (v i) s := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  constructor
  · intro h i
    exact hasDerivAt_pi.mp (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s h) i
  · intro h
    have hpi : HasDerivAt (fun t ↦ (f t).ofLp) v.ofLp s := hasDerivAt_pi.mpr h
    have hcomp : HasDerivAt (fun t ↦ e.symm (f t).ofLp) (e.symm v.ofLp) s :=
      e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hpi
    exact hcomp

private lemma hasDerivAt_matrix_iff {m n : Type*} [Finite m] [Finite n]
    {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} {s : ℝ} :
    HasDerivAt A A' s ↔ ∀ (i : m) (j : n), HasDerivAt (fun t ↦ A t i j) (A' i j) s := by
  cases nonempty_fintype m
  cases nonempty_fintype n
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · have hlim : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (A (s + t) - A s)) (nhdsWithin 0 {0}ᶜ)
        (nhds ((ContinuousLinearMap.toSpanSingleton ℝ A') 1)) := by
      refine (h.hasFDerivAt.hasFDerivWithinAt (s := Set.univ)).lim
        (Filter.tendsto_id.mono_left nhdsWithin_le_nhds)
        (Filter.Eventually.of_forall fun _ ↦ trivial) ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (inv_mul_cancel₀ ht).symm
    have h1 : (ContinuousLinearMap.toSpanSingleton ℝ A') 1 = A' := by simp
    rw [h1] at hlim
    have helem : Continuous (fun M : Matrix m n ℝ ↦ M i j) := continuous_id.matrix_elem i j
    exact hasDerivAt_iff_tendsto_slope_zero.mpr ((helem.tendsto A').comp hlim)
  · let φ : ℝ → (m → n → ℝ) := fun t i j ↦ A t i j
    let φ' : m → n → ℝ := fun i j ↦ A' i j
    have hφ : HasDerivAt φ φ' s :=
      hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h i j
    let toMat : (m → n → ℝ) →L[ℝ] Matrix m n ℝ :=
      { toFun := Matrix.of
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        cont := continuous_id.matrixOf }
    have hcomp := (toMat.hasFDerivAt.comp s hφ.hasFDerivAt).hasDerivAt
    have hfn : ⇑toMat ∘ φ = A := rfl
    have hval : (toMat.comp (ContinuousLinearMap.toSpanSingleton ℝ φ')) 1 = A' := by
      ext i j
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul]
      rfl
    rwa [hfn, hval] at hcomp

private lemma hasDerivAt_matrix_mul {m n k : Type*} [Finite m] [Fintype n] [Finite k]
    {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ}
    {B : ℝ → Matrix n k ℝ} {B' : Matrix n k ℝ} {s : ℝ}
    (hA : HasDerivAt A A' s) (hB : HasDerivAt B B' s) :
    HasDerivAt (fun t ↦ A t * B t) (A' * B s + A s * B') s := by
  rw [hasDerivAt_matrix_iff] at hA hB ⊢
  intro i j
  have hterm : ∀ r : n,
      HasDerivAt (fun t ↦ A t i r * B t r j) (A' i r * B s r j + A s i r * B' r j) s :=
    fun r ↦ (hA i r).mul (hB r j)
  have hsum := HasDerivAt.sum fun r (_ : r ∈ (Finset.univ : Finset n)) ↦ hterm r
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply, Finset.sum_add_distrib]

private lemma hasDerivAt_matrix_const_smul {m n : Type*} [Finite m] [Finite n] (c : ℝ)
    {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} {s : ℝ}
    (hA : HasDerivAt A A' s) :
    HasDerivAt (fun t ↦ c • A t) (c • A') s := by
  rw [hasDerivAt_matrix_iff] at hA ⊢
  intro i j
  exact (hA i j).const_smul c

private lemma hasDerivAt_matrix_transpose {m n : Type*} [Finite m] [Finite n]
    {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} {s : ℝ}
    (hA : HasDerivAt A A' s) :
    HasDerivAt (fun t ↦ (A t)ᵀ) A'ᵀ s := by
  rw [hasDerivAt_matrix_iff] at hA ⊢
  intro j i
  exact hA i j

private lemma integrable_finset_sum' {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add ha_int hs_int, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma hasDerivAt_finset_sum' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {f' : ι → E} {t₀ : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t₀) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) t₀ :=
  (HasDerivAt.sum fun i hi ↦ hf i hi).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (Finset.sum_apply t s f).symm)

private lemma toEuclideanLin_mulVec_ensDev {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (θ : Fin k → EuclideanSpace ℝ (Fin n)) (j : Fin k) (i : Fin m) :
    (A.toEuclideanLin (θ j - empMean θ)) i = (A * ensDev θ) i j := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, ensDev_apply]

/-- Drift vector field `b_hom(μ)(θ)` for the homotopy moment-matching IPS (`equ:homotopy_ode`):
`b_hom(μ)(θ) = -(1 / 2) P_μ Φ (μ[R] Φᵀ (θ - m_μ) + 2 (μ[y] - d))`. -/
def homotopyDrift (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (μ : Measure (EuclideanSpace ℝ (Fin D))) (θ : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  -(1 / 2 : ℝ) • (measureCov μ).toEuclideanLin
    (Φ.toEuclideanLin
      ((measureExpMat μ (logisticWeightMat Φ)).toEuclideanLin
          (Φᵀ.toEuclideanLin (θ - measureMean μ)) +
        (2 : ℝ) • (measureExp μ (logisticProb Φ) - d)))

theorem homotopyDrift_def (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (μ : Measure (EuclideanSpace ℝ (Fin D))) (θ : EuclideanSpace ℝ (Fin D)) :
    homotopyDrift Φ d μ θ =
      -(1 / 2 : ℝ) • (measureCov μ).toEuclideanLin
        (Φ.toEuclideanLin
          ((measureExpMat μ (logisticWeightMat Φ)).toEuclideanLin
              (Φᵀ.toEuclideanLin (θ - measureMean μ)) +
            (2 : ℝ) • (measureExp μ (logisticProb Φ) - d))) :=
  (rfl)

/-- Measure-valued expression in `equ:homotopy_ode` using `D^2 Ψ` and `∇ Ψ`:
`-(1 / 2) P_μ (μ[D^2 Ψ] (θ - m_μ) + 2 μ[∇ Ψ])`. -/
theorem homotopyDrift_eq_hess_grad (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (μ : Measure (EuclideanSpace ℝ (Fin D)))
    [IsProbabilityMeasure μ] (θ : EuclideanSpace ℝ (Fin D)) :
    homotopyDrift Φ d μ θ =
      -(1 / 2 : ℝ) • (measureCov μ).toEuclideanLin
        ((measureExpMat μ (logisticHess Φ)).toEuclideanLin (θ - measureMean μ) +
          (2 : ℝ) • measureExp μ (logisticGrad Φ d)) := by
  have hcont_sig : Continuous Real.sigmoid := continuous_sigmoid
  have hcontR : ∀ r s : Fin N, Continuous (fun x ↦ logisticWeightMat Φ x r s) := by
    intro r s
    by_cases hrs : r = s
    · subst hrs
      simp only [logisticWeightMat_apply_self, logisticProb_apply]
      have hin : Continuous (fun x : EuclideanSpace ℝ (Fin D) ↦ ⟪x, featureCol Φ r⟫) :=
        continuous_inner.comp (continuous_id.prodMk (continuous_const (y := featureCol Φ r)))
      exact (hcont_sig.comp hin).mul (continuous_const.sub (hcont_sig.comp hin))
    · simp [logisticWeightMat_apply_ne Φ _ hrs, continuous_const]
  have hintR : ∀ r s : Fin N, Integrable (fun x ↦ logisticWeightMat Φ x r s) μ := fun r s ↦
    Integrable.of_bound (hcontR r s).aestronglyMeasurable (1 / 4 : ℝ)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        by_cases hrs : r = s
        · subst hrs
          rw [logisticWeightMat_apply_self, logisticProb_apply,
            abs_of_nonneg (sigmoid_mul_one_sub_nonneg _)]
          exact sigmoid_mul_one_sub_le _
        · simp [logisticWeightMat_apply_ne Φ x hrs])
  let eN : EuclideanSpace ℝ (Fin N) ≃L[ℝ] (Fin N → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)
  have hconty : Continuous (logisticProb Φ) := by
    have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin D) ↦ fun n : Fin N ↦
        logisticProb Φ x n) := by
      refine continuous_pi fun n ↦ ?_
      simp_rw [logisticProb_apply]
      exact hcont_sig.comp
        (continuous_inner.comp (continuous_id.prodMk (continuous_const (y := featureCol Φ n))))
    exact (eN.symm.continuous.comp hcoord).congr fun x ↦ by ext n; rfl
  have hinty : Integrable (logisticProb Φ) μ :=
    Integrable.of_bound hconty.aestronglyMeasurable (Real.sqrt N)
      (Filter.Eventually.of_forall fun x ↦ norm_logisticProb_le Φ x)
  have hHess : measureExpMat μ (logisticHess Φ) =
      Φ * measureExpMat μ (logisticWeightMat Φ) * Φᵀ := by
    ext i k
    simp only [measureExpMat_apply, logisticHess_def, Matrix.mul_apply, Matrix.transpose_apply]
    have h1 : ∀ r : Fin N,
        (∫ x, (∑ s : Fin N, Φ i s * logisticWeightMat Φ x s r) * Φ k r ∂μ) =
          (∑ s : Fin N, Φ i s * ∫ x, logisticWeightMat Φ x s r ∂μ) * Φ k r := fun r ↦ by
      rw [integral_mul_const]
      congr 1
      rw [integral_finset_sum' Finset.univ (fun s _ ↦ (hintR s r).const_mul (Φ i s))]
      exact Finset.sum_congr rfl fun s _ ↦ integral_const_mul (Φ i s) _
    rw [integral_finset_sum' Finset.univ (fun r _ ↦
      (integrable_finset_sum' Finset.univ fun s _ ↦
        (hintR s r).const_mul (Φ i s)).mul_const (Φ k r))]
    exact Finset.sum_congr rfl fun r _ ↦ h1 r
  have hGrad : measureExp μ (logisticGrad Φ d) =
      Φ.toEuclideanLin (measureExp μ (logisticProb Φ) - d) := by
    simp only [measureExp, logisticGrad_def]
    have h1 := Φ.toEuclideanLin.toContinuousLinearMap.integral_comp_comm
      (hinty.sub (integrable_const d))
    simpa [integral_sub hinty (integrable_const d)] using h1
  rw [homotopyDrift, hHess, hGrad, toEuclideanLin_mul, toEuclideanLin_mul]
  simp only [LinearMap.comp_apply, map_add, map_smul, smul_add]

/-- Right-hand side of the homotopy IPS particle ODE (`equ:homotopy_ode`). -/
def homotopyParticleRHS (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) (j : Fin J) : EuclideanSpace ℝ (Fin D) :=
  homotopyDrift Φ d (empMeasure θ) (θ j)

theorem homotopyParticleRHS_def (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) (j : Fin J) :
    homotopyParticleRHS Φ d θ j = homotopyDrift Φ d (empMeasure θ) (θ j) := (rfl)

/-- Explicit formula for `homotopyParticleRHS` when `0 < J`. -/
theorem homotopyParticleRHS_eq (hJ : 0 < J) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (θ : Fin J → EuclideanSpace ℝ (Fin D)) (j : Fin J) :
    homotopyParticleRHS Φ d θ j =
      -(1 / 2 : ℝ) • (empCov θ).toEuclideanLin
        (Φ.toEuclideanLin
          ((measureExpMat (empMeasure θ) (logisticWeightMat Φ)).toEuclideanLin
              (Φᵀ.toEuclideanLin (θ j - empMean θ)) +
            (2 : ℝ) • (measureExp (empMeasure θ) (logisticProb Φ) - d))) := by
  rw [homotopyParticleRHS, homotopyDrift, measureMean_empMeasure, measureCov_empMeasure hJ]

/-- Right-hand side of the homotopy mean ODE (`eqn:hom_mean_ode`). -/
def homotopyMeanRHS (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  -(empCov θ).toEuclideanLin (Φ.toEuclideanLin (measureExp (empMeasure θ) (logisticProb Φ) - d))

theorem homotopyMeanRHS_def (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    homotopyMeanRHS Φ d θ =
      -(empCov θ).toEuclideanLin
        (Φ.toEuclideanLin (measureExp (empMeasure θ) (logisticProb Φ) - d)) :=
  (rfl)

/-- Right-hand side of the homotopy ensemble deviation ODE (`eqn:hom_dev_ode`). -/
def homotopyDevRHS (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin J) ℝ :=
  -(1 / 2 : ℝ) •
    (empCov θ * Φ * measureExpMat (empMeasure θ) (logisticWeightMat Φ) * Φᵀ * ensDev θ)

theorem homotopyDevRHS_def (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    homotopyDevRHS Φ θ =
      -(1 / 2 : ℝ) •
        (empCov θ * Φ * measureExpMat (empMeasure θ) (logisticWeightMat Φ) * Φᵀ * ensDev θ) :=
  (rfl)

/-- Right-hand side of the homotopy empirical covariance ODE. -/
def homotopyCovRHS (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  -(empCov θ * Φ * measureExpMat (empMeasure θ) (logisticWeightMat Φ) * Φᵀ * empCov θ)

theorem homotopyCovRHS_def (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    homotopyCovRHS Φ θ =
      -(empCov θ * Φ * measureExpMat (empMeasure θ) (logisticWeightMat Φ) * Φᵀ * empCov θ) :=
  (rfl)

/-- Equivalence between the homotopy particle ODE (`equ:homotopy_ode`) and the coupled mean and
deviation ODEs (`eqn:hom_mean_ode`–`eqn:hom_dev_ode`). -/
theorem homotopyParticleODE_iff_mean_dev (hJ : 0 < J) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (θ : ℝ → Fin J → EuclideanSpace ℝ (Fin D)) (s : ℝ) :
    (∀ j : Fin J, HasDerivAt (fun t ↦ θ t j) (homotopyParticleRHS Φ d (θ s) j) s) ↔
      HasDerivAt (fun t ↦ empMean (θ t)) (homotopyMeanRHS Φ d (θ s)) s ∧
      HasDerivAt (fun t ↦ ensDev (θ t)) (homotopyDevRHS Φ (θ s)) s := by
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  set Rbar := measureExpMat (empMeasure (θ s)) (logisticWeightMat Φ)
  set ybar := measureExp (empMeasure (θ s)) (logisticProb Φ)
  let L : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D) :=
    -(1 / 2 : ℝ) • ((empCov (θ s)).toEuclideanLin.comp
      (Φ.toEuclideanLin.comp (Rbar.toEuclideanLin.comp Φᵀ.toEuclideanLin)))
  let v : EuclideanSpace ℝ (Fin D) :=
    -(empCov (θ s)).toEuclideanLin (Φ.toEuclideanLin (ybar - d))
  have hrhs_eq : ∀ j : Fin J, homotopyParticleRHS Φ d (θ s) j = L (θ s j - empMean (θ s)) + v := by
    intro j
    rw [homotopyParticleRHS_eq hJ]
    simp only [L, v, map_add, map_smul, smul_add, smul_smul, neg_smul]
    norm_num
    abel
  have hsumL : ∑ j : Fin J, L (θ s j - empMean (θ s)) = 0 := by
    rw [← map_sum, sum_sub_empMean_eq_zero hJ, map_zero]
  have hdev_eq : ∀ j : Fin J,
      (fun i ↦ (L (θ s j - empMean (θ s))) i) = fun i ↦ homotopyDevRHS Φ (θ s) i j := by
    intro j
    ext i
    have hLmat : L =
        (-(1 / 2 : ℝ) • (empCov (θ s) * Φ * Rbar * Φᵀ)).toEuclideanLin := by
      have hcomp :
          (empCov (θ s)).toEuclideanLin.comp
            (Φ.toEuclideanLin.comp (Rbar.toEuclideanLin.comp Φᵀ.toEuclideanLin)) =
            (empCov (θ s) * Φ * Rbar * Φᵀ).toEuclideanLin := by
        rw [toEuclideanLin_mul, toEuclideanLin_mul, toEuclideanLin_mul]
        simp only [LinearMap.comp_assoc]
      ext x k
      simp only [L, hcomp, map_smul, LinearMap.smul_apply]
    rw [hLmat, toEuclideanLin_mulVec_ensDev]
    simp [homotopyDevRHS, Rbar, Matrix.mul_assoc]
  constructor
  · intro hpart
    have hmean : HasDerivAt (fun t ↦ empMean (θ t)) (homotopyMeanRHS Φ d (θ s)) s := by
      have hsum : HasDerivAt (fun t ↦ ((J : ℝ)⁻¹) • ∑ j : Fin J, θ t j)
          (((J : ℝ)⁻¹) • ∑ j : Fin J, homotopyParticleRHS Φ d (θ s) j) s :=
        (hasDerivAt_finset_sum' Finset.univ fun j _ ↦ hpart j).const_smul ((J : ℝ)⁻¹)
      have heq_fn : (fun t ↦ ((J : ℝ)⁻¹) • ∑ j : Fin J, θ t j) = fun t ↦ empMean (θ t) := by
        ext t i; simp [empMean_eq_smul_sum]
      rw [heq_fn] at hsum
      refine hsum.congr_deriv ?_
      simp_rw [hrhs_eq, Finset.sum_add_distrib, hsumL, zero_add, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hJ0, one_smul]
      rfl
    refine ⟨hmean, ?_⟩
    rw [hasDerivAt_matrix_iff]
    intro i j
    have hij := hasDerivAt_piLp_iff.mp ((hpart j).sub hmean) i
    refine hij.congr_deriv ?_
    rw [PiLp.sub_apply, hrhs_eq j]
    change (L (θ s j - empMean (θ s)) + v - v) i = homotopyDevRHS Φ (θ s) i j
    rw [add_sub_cancel_right]
    exact congrFun (hdev_eq j) i
  · rintro ⟨hmean, hdev⟩ j
    rw [hasDerivAt_matrix_iff] at hdev
    have hsub : HasDerivAt (fun t ↦ θ t j - empMean (θ t)) (L (θ s j - empMean (θ s))) s := by
      rw [hasDerivAt_piLp_iff]
      intro i
      refine (hdev i j).congr_deriv ?_
      exact (congrFun (hdev_eq j) i).symm
    have hadd : HasDerivAt (fun t ↦ (θ t j - empMean (θ t)) + empMean (θ t))
        (L (θ s j - empMean (θ s)) + v) s := hsub.add hmean
    simpa [sub_add_cancel, ← map_sub, ← hrhs_eq j] using hadd

/-- Along any solution of the homotopy particle ODE, the empirical covariance satisfies
`dP_θ/ds = -P_θ Φ μ_θ[R] Φᵀ P_θ`. -/
theorem hasDerivAt_empCov_of_homotopyParticleODE (hJ : 0 < J) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (θ : ℝ → Fin J → EuclideanSpace ℝ (Fin D)) (s : ℝ)
    (hpart : ∀ j : Fin J, HasDerivAt (fun t ↦ θ t j) (homotopyParticleRHS Φ d (θ s) j) s) :
    HasDerivAt (fun t ↦ empCov (θ t)) (homotopyCovRHS Φ (θ s)) s := by
  have hdev := (homotopyParticleODE_iff_mean_dev hJ Φ d θ s).1 hpart |>.2
  have hdevT : HasDerivAt (fun t ↦ (ensDev (θ t))ᵀ) (homotopyDevRHS Φ (θ s))ᵀ s :=
    hasDerivAt_matrix_transpose hdev
  have hprod : HasDerivAt (fun t ↦ (1 / (J : ℝ)) • (ensDev (θ t) * (ensDev (θ t))ᵀ))
      ((1 / (J : ℝ)) • (homotopyDevRHS Φ (θ s) * (ensDev (θ s))ᵀ +
        ensDev (θ s) * (homotopyDevRHS Φ (θ s))ᵀ)) s :=
    hasDerivAt_matrix_const_smul (1 / (J : ℝ)) (hasDerivAt_matrix_mul hdev hdevT)
  have heq_fn : (fun t ↦ (1 / (J : ℝ)) • (ensDev (θ t) * (ensDev (θ t))ᵀ)) =
      fun t ↦ empCov (θ t) := by
    ext t i k
    rw [empCov_eq_smul_ensDev_mul_transpose]
  rw [heq_fn] at hprod
  have hM :
      ((1 / (J : ℝ)) • (homotopyDevRHS Φ (θ s) * (ensDev (θ s))ᵀ +
        ensDev (θ s) * (homotopyDevRHS Φ (θ s))ᵀ)) = homotopyCovRHS Φ (θ s) := by
    let Rbar := measureExpMat (empMeasure (θ s)) (logisticWeightMat Φ)
    let Q := empCov (θ s) * Φ * Rbar * Φᵀ
    have hR_symm : Rbarᵀ = Rbar := isSymm_measureExpMat_logisticWeightMat Φ (empMeasure (θ s))
    have hP_symm : (empCov (θ s))ᵀ = empCov (θ s) := isSymm_empCov (θ s)
    have hP_eq : (1 / (J : ℝ)) • (ensDev (θ s) * (ensDev (θ s))ᵀ) = empCov (θ s) :=
      (empCov_eq_smul_ensDev_mul_transpose (θ s)).symm
    have hdev_simp : homotopyDevRHS Φ (θ s) = -(1 / 2 : ℝ) • (Q * ensDev (θ s)) := rfl
    have hQT : Qᵀ = Φ * Rbar * Φᵀ * empCov (θ s) := by
      simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose, hR_symm, hP_symm,
        Matrix.mul_assoc]
    have h1 : (1 / (J : ℝ)) • (homotopyDevRHS Φ (θ s) * (ensDev (θ s))ᵀ) =
        -(1 / 2 : ℝ) • (Q * empCov (θ s)) := by
      rw [hdev_simp, Matrix.smul_mul, Matrix.mul_assoc, smul_comm, ← Matrix.mul_smul, hP_eq]
    have h2 : (1 / (J : ℝ)) • (ensDev (θ s) * (homotopyDevRHS Φ (θ s))ᵀ) =
        -(1 / 2 : ℝ) • (Q * empCov (θ s)) := by
      rw [hdev_simp, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.mul_smul,
        ← Matrix.mul_assoc, smul_comm, ← Matrix.smul_mul, hP_eq, hQT]
      simp only [Q, Matrix.mul_assoc]
    rw [smul_add, h1, h2]
    ext i k
    simp only [homotopyCovRHS, Q, Rbar, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul, Matrix.mul_assoc]
    ring
  exact hM ▸ hprod

/-- Drift vector field `b_aldi(μ)(θ)` for the deterministic second-order dynamical sampler
(`equ:aldiode`, `equ:aldi mf particles`):
`b_aldi(μ)(θ) = -(1/2) P_μ (Φ (μ[R] Φᵀ (θ - m_μ) + 2 (μ[y] - d)) + P_prior⁻¹ (θ + m_μ - 2 m_prior))`
`+ (1/2) (θ - m_μ)`. -/
def aldiDrift (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin D))) (θ : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  -(1 / 2 : ℝ) • (measureCov μ).toEuclideanLin
    (Φ.toEuclideanLin
      ((measureExpMat μ (logisticWeightMat Φ)).toEuclideanLin
          (Φᵀ.toEuclideanLin (θ - measureMean μ)) +
        (2 : ℝ) • (measureExp μ (logisticProb Φ) - d)) +
      P_prior⁻¹.toEuclideanLin (θ + measureMean μ - (2 : ℝ) • m_prior)) +
    (1 / 2 : ℝ) • (θ - measureMean μ)

theorem aldiDrift_def (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin D))) (θ : EuclideanSpace ℝ (Fin D)) :
    aldiDrift Φ d m_prior P_prior μ θ =
      -(1 / 2 : ℝ) • (measureCov μ).toEuclideanLin
        (Φ.toEuclideanLin
          ((measureExpMat μ (logisticWeightMat Φ)).toEuclideanLin
              (Φᵀ.toEuclideanLin (θ - measureMean μ)) +
            (2 : ℝ) • (measureExp μ (logisticProb Φ) - d)) +
          P_prior⁻¹.toEuclideanLin (θ + measureMean μ - (2 : ℝ) • m_prior)) +
        (1 / 2 : ℝ) • (θ - measureMean μ) :=
  (rfl)

/-- Right-hand side of the deterministic second-order IPS particle ODE (`equ:aldiode`). -/
def aldiParticleRHS (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) (j : Fin J) : EuclideanSpace ℝ (Fin D) :=
  aldiDrift Φ d m_prior P_prior (empMeasure θ) (θ j)

theorem aldiParticleRHS_def (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) (j : Fin J) :
    aldiParticleRHS Φ d m_prior P_prior θ j =
      aldiDrift Φ d m_prior P_prior (empMeasure θ) (θ j) :=
  (rfl)

/-- Explicit formula for `aldiParticleRHS` when `0 < J`. -/
theorem aldiParticleRHS_eq (hJ : 0 < J) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (m_prior : EuclideanSpace ℝ (Fin D))
    (P_prior : Matrix (Fin D) (Fin D) ℝ) (θ : Fin J → EuclideanSpace ℝ (Fin D)) (j : Fin J) :
    aldiParticleRHS Φ d m_prior P_prior θ j =
      -(1 / 2 : ℝ) • (empCov θ).toEuclideanLin
        (Φ.toEuclideanLin
          ((measureExpMat (empMeasure θ) (logisticWeightMat Φ)).toEuclideanLin
              (Φᵀ.toEuclideanLin (θ j - empMean θ)) +
            (2 : ℝ) • (measureExp (empMeasure θ) (logisticProb Φ) - d)) +
          P_prior⁻¹.toEuclideanLin (θ j + empMean θ - (2 : ℝ) • m_prior)) +
        (1 / 2 : ℝ) • (θ j - empMean θ) := by
  rw [aldiParticleRHS, aldiDrift, measureMean_empMeasure, measureCov_empMeasure hJ]

/-- Right-hand side of the deterministic second-order mean ODE (`eqn:aldi_mean_ode`). -/
def aldiMeanRHS (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  -(empCov θ).toEuclideanLin
    (Φ.toEuclideanLin (measureExp (empMeasure θ) (logisticProb Φ) - d) +
      P_prior⁻¹.toEuclideanLin (empMean θ - m_prior))

theorem aldiMeanRHS_def (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    aldiMeanRHS Φ d m_prior P_prior θ =
      -(empCov θ).toEuclideanLin
        (Φ.toEuclideanLin (measureExp (empMeasure θ) (logisticProb Φ) - d) +
          P_prior⁻¹.toEuclideanLin (empMean θ - m_prior)) :=
  (rfl)

/-- Right-hand side of the deterministic second-order deviation ODE (`eqn:aldi_dev_ode`). -/
def aldiDevRHS (Φ : Matrix (Fin D) (Fin N) ℝ) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin J) ℝ :=
  -(1 / 2 : ℝ) •
    (empCov θ * (Φ * measureExpMat (empMeasure θ) (logisticWeightMat Φ) * Φᵀ + P_prior⁻¹) *
      ensDev θ) +
    (1 / 2 : ℝ) • ensDev θ

theorem aldiDevRHS_def (Φ : Matrix (Fin D) (Fin N) ℝ) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    aldiDevRHS Φ P_prior θ =
      -(1 / 2 : ℝ) •
        (empCov θ * (Φ * measureExpMat (empMeasure θ) (logisticWeightMat Φ) * Φᵀ + P_prior⁻¹) *
          ensDev θ) +
        (1 / 2 : ℝ) • ensDev θ :=
  (rfl)

/-- Right-hand side of the deterministic second-order empirical covariance ODE. -/
def aldiCovRHS (Φ : Matrix (Fin D) (Fin N) ℝ) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  -(empCov θ * Φ * measureExpMat (empMeasure θ) (logisticWeightMat Φ) * Φᵀ * empCov θ) -
    empCov θ * P_prior⁻¹ * empCov θ + empCov θ

theorem aldiCovRHS_def (Φ : Matrix (Fin D) (Fin N) ℝ) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    aldiCovRHS Φ P_prior θ =
      -(empCov θ * Φ * measureExpMat (empMeasure θ) (logisticWeightMat Φ) * Φᵀ * empCov θ) -
        empCov θ * P_prior⁻¹ * empCov θ + empCov θ :=
  (rfl)

/-- Equivalence between the deterministic second-order particle ODE (`equ:aldiode`) and the
coupled mean and deviation ODEs (`eqn:aldi_mean_ode`–`eqn:aldi_dev_ode`). -/
theorem aldiParticleODE_iff_mean_dev (hJ : 0 < J) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (m_prior : EuclideanSpace ℝ (Fin D))
    (P_prior : Matrix (Fin D) (Fin D) ℝ) (θ : ℝ → Fin J → EuclideanSpace ℝ (Fin D)) (s : ℝ) :
    (∀ j : Fin J,
      HasDerivAt (fun t ↦ θ t j) (aldiParticleRHS Φ d m_prior P_prior (θ s) j) s) ↔
      HasDerivAt (fun t ↦ empMean (θ t)) (aldiMeanRHS Φ d m_prior P_prior (θ s)) s ∧
      HasDerivAt (fun t ↦ ensDev (θ t)) (aldiDevRHS Φ P_prior (θ s)) s := by
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  set Rbar := measureExpMat (empMeasure (θ s)) (logisticWeightMat Φ)
  set ybar := measureExp (empMeasure (θ s)) (logisticProb Φ)
  let L : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D) :=
    -(1 / 2 : ℝ) • ((empCov (θ s)).toEuclideanLin.comp
      (Φ.toEuclideanLin.comp (Rbar.toEuclideanLin.comp Φᵀ.toEuclideanLin) +
        P_prior⁻¹.toEuclideanLin)) + (1 / 2 : ℝ) • LinearMap.id
  let v : EuclideanSpace ℝ (Fin D) :=
    -(empCov (θ s)).toEuclideanLin
      (Φ.toEuclideanLin (ybar - d) + P_prior⁻¹.toEuclideanLin (empMean (θ s) - m_prior))
  have hrhs_eq : ∀ j : Fin J,
      aldiParticleRHS Φ d m_prior P_prior (θ s) j = L (θ s j - empMean (θ s)) + v := by
    intro j
    rw [aldiParticleRHS_eq hJ]
    have hsplit : θ s j + empMean (θ s) - (2 : ℝ) • m_prior =
        (θ s j - empMean (θ s)) + (2 : ℝ) • (empMean (θ s) - m_prior) := by
      rw [two_smul, two_smul]
      abel
    rw [hsplit]
    simp only [L, v, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
      map_smul, smul_add, smul_smul, neg_smul]
    norm_num
    abel
  have hsumL : ∑ j : Fin J, L (θ s j - empMean (θ s)) = 0 := by
    rw [← map_sum, sum_sub_empMean_eq_zero hJ, map_zero]
  have hdev_eq : ∀ j : Fin J,
      (fun i ↦ (L (θ s j - empMean (θ s))) i) = fun i ↦ aldiDevRHS Φ P_prior (θ s) i j := by
    intro j
    ext i
    let M : Matrix (Fin D) (Fin D) ℝ := Φ * Rbar * Φᵀ + P_prior⁻¹
    have hMlin : M.toEuclideanLin =
        Φ.toEuclideanLin.comp (Rbar.toEuclideanLin.comp Φᵀ.toEuclideanLin) +
          P_prior⁻¹.toEuclideanLin := by
      simp only [M, map_add]
      rw [toEuclideanLin_mul, toEuclideanLin_mul]
      simp only [LinearMap.comp_assoc]
    have hPM : (empCov (θ s) * M).toEuclideanLin =
        (empCov (θ s)).toEuclideanLin.comp M.toEuclideanLin :=
      toEuclideanLin_mul (empCov (θ s)) M
    have hLmat : L =
        (-(1 / 2 : ℝ) • (empCov (θ s) * M) +
          (1 / 2 : ℝ) • (1 : Matrix (Fin D) (Fin D) ℝ)).toEuclideanLin := by
      ext x k
      simp only [L, ← hMlin, ← hPM, map_add, map_smul, Matrix.toLpLin_one,
        LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [hLmat, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      toEuclideanLin_mulVec_ensDev, toEuclideanLin_mulVec_ensDev, Matrix.one_mul]
    rfl
  constructor
  · intro hpart
    have hmean : HasDerivAt (fun t ↦ empMean (θ t)) (aldiMeanRHS Φ d m_prior P_prior (θ s)) s := by
      have hsum : HasDerivAt (fun t ↦ ((J : ℝ)⁻¹) • ∑ j : Fin J, θ t j)
          (((J : ℝ)⁻¹) • ∑ j : Fin J, aldiParticleRHS Φ d m_prior P_prior (θ s) j) s :=
        (hasDerivAt_finset_sum' Finset.univ fun j _ ↦ hpart j).const_smul ((J : ℝ)⁻¹)
      have heq_fn : (fun t ↦ ((J : ℝ)⁻¹) • ∑ j : Fin J, θ t j) = fun t ↦ empMean (θ t) := by
        ext t i; simp [empMean_eq_smul_sum]
      rw [heq_fn] at hsum
      refine hsum.congr_deriv ?_
      simp_rw [hrhs_eq, Finset.sum_add_distrib, hsumL, zero_add, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hJ0, one_smul]
      rfl
    refine ⟨hmean, ?_⟩
    rw [hasDerivAt_matrix_iff]
    intro i j
    have hij := hasDerivAt_piLp_iff.mp ((hpart j).sub hmean) i
    refine hij.congr_deriv ?_
    rw [PiLp.sub_apply, hrhs_eq j]
    change (L (θ s j - empMean (θ s)) + v - v) i = aldiDevRHS Φ P_prior (θ s) i j
    rw [add_sub_cancel_right]
    exact congrFun (hdev_eq j) i
  · rintro ⟨hmean, hdev⟩ j
    rw [hasDerivAt_matrix_iff] at hdev
    have hsub : HasDerivAt (fun t ↦ θ t j - empMean (θ t)) (L (θ s j - empMean (θ s))) s := by
      rw [hasDerivAt_piLp_iff]
      intro i
      refine (hdev i j).congr_deriv ?_
      exact (congrFun (hdev_eq j) i).symm
    have hadd : HasDerivAt (fun t ↦ (θ t j - empMean (θ t)) + empMean (θ t))
        (L (θ s j - empMean (θ s)) + v) s := hsub.add hmean
    simpa [sub_add_cancel, ← map_sub, ← hrhs_eq j] using hadd

/-- Along any solution of `equ:aldiode`, when `P_prior` is symmetric, the empirical covariance
satisfies `dP_θ/ds = -P_θ Φ μ_θ[R] Φᵀ P_θ - P_θ P_prior⁻¹ P_θ + P_θ`. -/
theorem hasDerivAt_empCov_of_aldiParticleODE (hJ : 0 < J) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (m_prior : EuclideanSpace ℝ (Fin D))
    {P_prior : Matrix (Fin D) (Fin D) ℝ} (hPprior : P_prior.IsSymm)
    (θ : ℝ → Fin J → EuclideanSpace ℝ (Fin D)) (s : ℝ)
    (hpart : ∀ j : Fin J,
      HasDerivAt (fun t ↦ θ t j) (aldiParticleRHS Φ d m_prior P_prior (θ s) j) s) :
    HasDerivAt (fun t ↦ empCov (θ t)) (aldiCovRHS Φ P_prior (θ s)) s := by
  have hdev := (aldiParticleODE_iff_mean_dev hJ Φ d m_prior P_prior θ s).1 hpart |>.2
  have hdevT : HasDerivAt (fun t ↦ (ensDev (θ t))ᵀ) (aldiDevRHS Φ P_prior (θ s))ᵀ s :=
    hasDerivAt_matrix_transpose hdev
  have hprod : HasDerivAt (fun t ↦ (1 / (J : ℝ)) • (ensDev (θ t) * (ensDev (θ t))ᵀ))
      ((1 / (J : ℝ)) • (aldiDevRHS Φ P_prior (θ s) * (ensDev (θ s))ᵀ +
        ensDev (θ s) * (aldiDevRHS Φ P_prior (θ s))ᵀ)) s :=
    hasDerivAt_matrix_const_smul (1 / (J : ℝ)) (hasDerivAt_matrix_mul hdev hdevT)
  have heq_fn : (fun t ↦ (1 / (J : ℝ)) • (ensDev (θ t) * (ensDev (θ t))ᵀ)) =
      fun t ↦ empCov (θ t) := by
    ext t i k
    rw [empCov_eq_smul_ensDev_mul_transpose]
  rw [heq_fn] at hprod
  have hM :
      ((1 / (J : ℝ)) • (aldiDevRHS Φ P_prior (θ s) * (ensDev (θ s))ᵀ +
        ensDev (θ s) * (aldiDevRHS Φ P_prior (θ s))ᵀ)) = aldiCovRHS Φ P_prior (θ s) := by
    let Rbar := measureExpMat (empMeasure (θ s)) (logisticWeightMat Φ)
    let M : Matrix (Fin D) (Fin D) ℝ := Φ * Rbar * Φᵀ + P_prior⁻¹
    have hR_symm : Rbarᵀ = Rbar := isSymm_measureExpMat_logisticWeightMat Φ (empMeasure (θ s))
    have hPinv_symm : (P_prior⁻¹)ᵀ = P_prior⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hPprior.eq]
    have hM_symm : Mᵀ = M := by
      simp only [M, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
        hR_symm, hPinv_symm, Matrix.mul_assoc]
    have hP_symm : (empCov (θ s))ᵀ = empCov (θ s) := isSymm_empCov (θ s)
    have hP_eq : (1 / (J : ℝ)) • (ensDev (θ s) * (ensDev (θ s))ᵀ) = empCov (θ s) :=
      (empCov_eq_smul_ensDev_mul_transpose (θ s)).symm
    have hdev_simp : aldiDevRHS Φ P_prior (θ s) =
        -(1 / 2 : ℝ) • (empCov (θ s) * M * ensDev (θ s)) + (1 / 2 : ℝ) • ensDev (θ s) := rfl
    have h1 : (1 / (J : ℝ)) • (aldiDevRHS Φ P_prior (θ s) * (ensDev (θ s))ᵀ) =
        -(1 / 2 : ℝ) • (empCov (θ s) * M * empCov (θ s)) + (1 / 2 : ℝ) • empCov (θ s) := by
      rw [hdev_simp, Matrix.add_mul, smul_add, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_assoc (empCov (θ s) * M), smul_comm (1 / (J : ℝ)),
        ← Matrix.mul_smul, hP_eq, smul_comm (1 / (J : ℝ)), hP_eq]
    have h2 : (1 / (J : ℝ)) • (ensDev (θ s) * (aldiDevRHS Φ P_prior (θ s))ᵀ) =
        -(1 / 2 : ℝ) • (empCov (θ s) * M * empCov (θ s)) + (1 / 2 : ℝ) • empCov (θ s) := by
      rw [hdev_simp, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
        Matrix.transpose_mul, Matrix.transpose_mul, hM_symm, hP_symm,
        Matrix.mul_add, smul_add, Matrix.mul_smul, Matrix.mul_smul,
        ← Matrix.mul_assoc (ensDev (θ s)) (ensDev (θ s))ᵀ,
        smul_comm (1 / (J : ℝ)) (-(1 / 2 : ℝ)), ← Matrix.smul_mul, hP_eq,
        smul_comm (1 / (J : ℝ)) (1 / 2 : ℝ), hP_eq, Matrix.mul_assoc]
    rw [smul_add, h1, h2]
    ext i k
    simp only [aldiCovRHS, M, Rbar, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.neg_apply, smul_eq_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    ring
  exact hM ▸ hprod

/-- Right-hand side for `dm_s/ds` in the homotopy mean-field ODE system (Section 3.1.1):
`-P_s Φ (μ_s[y] - d)`. -/
def homotopyMeanFieldMeanRHS (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m : EuclideanSpace ℝ (Fin D)) (P : Matrix (Fin D) (Fin D) ℝ) :
    EuclideanSpace ℝ (Fin D) :=
  -P.toEuclideanLin (Φ.toEuclideanLin (measureExp (multivariateGaussian m P) (logisticProb Φ) - d))

theorem homotopyMeanFieldMeanRHS_def (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m : EuclideanSpace ℝ (Fin D)) (P : Matrix (Fin D) (Fin D) ℝ) :
    homotopyMeanFieldMeanRHS Φ d m P =
      -P.toEuclideanLin
        (Φ.toEuclideanLin (measureExp (multivariateGaussian m P) (logisticProb Φ) - d)) :=
  (rfl)

/-- Right-hand side for `dP_s/ds` in the homotopy mean-field ODE system (Section 3.1.1):
`-P_s Φ μ_s[R] Φᵀ P_s`. -/
def homotopyMeanFieldCovRHS (Φ : Matrix (Fin D) (Fin N) ℝ)
    (m : EuclideanSpace ℝ (Fin D)) (P : Matrix (Fin D) (Fin D) ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  -(P * Φ * measureExpMat (multivariateGaussian m P) (logisticWeightMat Φ) * Φᵀ * P)

theorem homotopyMeanFieldCovRHS_def (Φ : Matrix (Fin D) (Fin N) ℝ)
    (m : EuclideanSpace ℝ (Fin D)) (P : Matrix (Fin D) (Fin D) ℝ) :
    homotopyMeanFieldCovRHS Φ m P =
      -(P * Φ * measureExpMat (multivariateGaussian m P) (logisticWeightMat Φ) * Φᵀ * P) :=
  (rfl)

/-- Gradient form `homotopyMeanFieldMeanRHS Φ d m P = -P μ_s[∇_θ Ψ]` (Section 3.1.1). -/
theorem homotopyMeanFieldMeanRHS_eq_grad (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (m : EuclideanSpace ℝ (Fin D))
    (P : Matrix (Fin D) (Fin D) ℝ) :
    homotopyMeanFieldMeanRHS Φ d m P =
      -P.toEuclideanLin (measureExp (multivariateGaussian m P) (logisticGrad Φ d)) := by
  let μ := multivariateGaussian m P
  have hcont_sig : Continuous Real.sigmoid := continuous_sigmoid
  let eN : EuclideanSpace ℝ (Fin N) ≃L[ℝ] (Fin N → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)
  have hconty : Continuous (logisticProb Φ) := by
    have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin D) ↦ fun n : Fin N ↦
        logisticProb Φ x n) := by
      refine continuous_pi fun n ↦ ?_
      simp_rw [logisticProb_apply]
      exact hcont_sig.comp
        (continuous_inner.comp (continuous_id.prodMk (continuous_const (y := featureCol Φ n))))
    exact (eN.symm.continuous.comp hcoord).congr fun x ↦ by ext n; rfl
  have hinty : Integrable (logisticProb Φ) μ :=
    Integrable.of_bound hconty.aestronglyMeasurable (Real.sqrt N)
      (Filter.Eventually.of_forall fun x ↦ norm_logisticProb_le Φ x)
  have hGrad : measureExp μ (logisticGrad Φ d) =
      Φ.toEuclideanLin (measureExp μ (logisticProb Φ) - d) := by
    simp only [measureExp, logisticGrad_def]
    have h1 := Φ.toEuclideanLin.toContinuousLinearMap.integral_comp_comm
      (hinty.sub (integrable_const d))
    simpa [integral_sub hinty (integrable_const d)] using h1
  rw [homotopyMeanFieldMeanRHS, ← hGrad]

/-- Hessian form `homotopyMeanFieldCovRHS Φ m P = -P μ_s[D^2_θ Ψ] P` (Section 3.1.1). -/
theorem homotopyMeanFieldCovRHS_eq_hess (Φ : Matrix (Fin D) (Fin N) ℝ)
    (m : EuclideanSpace ℝ (Fin D)) (P : Matrix (Fin D) (Fin D) ℝ) :
    homotopyMeanFieldCovRHS Φ m P =
      -(P * measureExpMat (multivariateGaussian m P) (logisticHess Φ) * P) := by
  let μ := multivariateGaussian m P
  have hcont_sig : Continuous Real.sigmoid := continuous_sigmoid
  have hcontR : ∀ r s : Fin N, Continuous (fun x ↦ logisticWeightMat Φ x r s) := by
    intro r s
    by_cases hrs : r = s
    · subst hrs
      simp only [logisticWeightMat_apply_self, logisticProb_apply]
      have hin : Continuous (fun x : EuclideanSpace ℝ (Fin D) ↦ ⟪x, featureCol Φ r⟫) :=
        continuous_inner.comp (continuous_id.prodMk (continuous_const (y := featureCol Φ r)))
      exact (hcont_sig.comp hin).mul (continuous_const.sub (hcont_sig.comp hin))
    · simp [logisticWeightMat_apply_ne Φ _ hrs, continuous_const]
  have hintR : ∀ r s : Fin N, Integrable (fun x ↦ logisticWeightMat Φ x r s) μ := fun r s ↦
    Integrable.of_bound (hcontR r s).aestronglyMeasurable (1 / 4 : ℝ)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        by_cases hrs : r = s
        · subst hrs
          rw [logisticWeightMat_apply_self, logisticProb_apply,
            abs_of_nonneg (sigmoid_mul_one_sub_nonneg _)]
          exact sigmoid_mul_one_sub_le _
        · simp [logisticWeightMat_apply_ne Φ x hrs])
  have hHess : measureExpMat μ (logisticHess Φ) =
      Φ * measureExpMat μ (logisticWeightMat Φ) * Φᵀ := by
    ext i k
    simp only [measureExpMat_apply, logisticHess_def, Matrix.mul_apply, Matrix.transpose_apply]
    have h1 : ∀ r : Fin N,
        (∫ x, (∑ s : Fin N, Φ i s * logisticWeightMat Φ x s r) * Φ k r ∂μ) =
          (∑ s : Fin N, Φ i s * ∫ x, logisticWeightMat Φ x s r ∂μ) * Φ k r := fun r ↦ by
      rw [integral_mul_const]
      congr 1
      rw [integral_finset_sum' Finset.univ (fun s _ ↦ (hintR s r).const_mul (Φ i s))]
      exact Finset.sum_congr rfl fun s _ ↦ integral_const_mul (Φ i s) _
    rw [integral_finset_sum' Finset.univ (fun r _ ↦
      (integrable_finset_sum' Finset.univ fun s _ ↦
        (hintR s r).const_mul (Φ i s)).mul_const (Φ k r))]
    exact Finset.sum_congr rfl fun r _ ↦ h1 r
  rw [homotopyMeanFieldCovRHS, hHess]
  simp only [μ, Matrix.mul_assoc]

/-- Right-hand side for `dm_s/ds` in the mean-field ODE system (`equ:mflmeancovevolution`):
`-P_s Φ (μ_s[y] - d) - P_s P_prior⁻¹ (m_s - m_prior)`. -/
def meanFieldMeanRHS (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m : EuclideanSpace ℝ (Fin D)) (P : Matrix (Fin D) (Fin D) ℝ) :
    EuclideanSpace ℝ (Fin D) :=
  -P.toEuclideanLin
    (Φ.toEuclideanLin (measureExp (multivariateGaussian m P) (logisticProb Φ) - d) +
      P_prior⁻¹.toEuclideanLin (m - m_prior))

theorem meanFieldMeanRHS_def (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m : EuclideanSpace ℝ (Fin D)) (P : Matrix (Fin D) (Fin D) ℝ) :
    meanFieldMeanRHS Φ d m_prior P_prior m P =
      -P.toEuclideanLin
        (Φ.toEuclideanLin (measureExp (multivariateGaussian m P) (logisticProb Φ) - d) +
          P_prior⁻¹.toEuclideanLin (m - m_prior)) :=
  (rfl)

/-- Right-hand side for `dP_s/ds` in the mean-field ODE system (`equ:mflmeancovevolution`):
`-P_s Φ μ_s[R] Φᵀ P_s - P_s P_prior⁻¹ P_s + P_s`. -/
def meanFieldCovRHS (Φ : Matrix (Fin D) (Fin N) ℝ) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m : EuclideanSpace ℝ (Fin D)) (P : Matrix (Fin D) (Fin D) ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  -(P * Φ * measureExpMat (multivariateGaussian m P) (logisticWeightMat Φ) * Φᵀ * P) -
    P * P_prior⁻¹ * P + P

theorem meanFieldCovRHS_def (Φ : Matrix (Fin D) (Fin N) ℝ) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m : EuclideanSpace ℝ (Fin D)) (P : Matrix (Fin D) (Fin D) ℝ) :
    meanFieldCovRHS Φ P_prior m P =
      -(P * Φ * measureExpMat (multivariateGaussian m P) (logisticWeightMat Φ) * Φᵀ * P) -
        P * P_prior⁻¹ * P + P :=
  (rfl)

/-- Right-hand side of the mean-field particle ODE (`equ:aldi mf particles`, with consistent prior
precision sign matching `equ:aldiode` and `equ:mflmeancovevolution`). -/
def aldiMeanFieldParticleRHS (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m : EuclideanSpace ℝ (Fin D)) (P : Matrix (Fin D) (Fin D) ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  aldiDrift Φ d m_prior P_prior (multivariateGaussian m P) x

theorem aldiMeanFieldParticleRHS_def (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m : EuclideanSpace ℝ (Fin D)) (P : Matrix (Fin D) (Fin D) ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    aldiMeanFieldParticleRHS Φ d m_prior P_prior m P x =
      aldiDrift Φ d m_prior P_prior (multivariateGaussian m P) x :=
  (rfl)

/-- Explicit formula for `aldiMeanFieldParticleRHS` when `P.PosSemidef`. -/
theorem aldiMeanFieldParticleRHS_eq (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (m_prior : EuclideanSpace ℝ (Fin D))
    (P_prior : Matrix (Fin D) (Fin D) ℝ) (m : EuclideanSpace ℝ (Fin D))
    {P : Matrix (Fin D) (Fin D) ℝ} (hP : P.PosSemidef) (x : EuclideanSpace ℝ (Fin D)) :
    aldiMeanFieldParticleRHS Φ d m_prior P_prior m P x =
      -(1 / 2 : ℝ) • P.toEuclideanLin
        (Φ.toEuclideanLin
          ((measureExpMat (multivariateGaussian m P) (logisticWeightMat Φ)).toEuclideanLin
              (Φᵀ.toEuclideanLin (x - m)) +
            (2 : ℝ) • (measureExp (multivariateGaussian m P) (logisticProb Φ) - d)) +
          P_prior⁻¹.toEuclideanLin (x + m - (2 : ℝ) • m_prior)) +
        (1 / 2 : ℝ) • (x - m) := by
  rw [aldiMeanFieldParticleRHS, aldiDrift, measureMean_multivariateGaussian,
    measureCov_multivariateGaussian m hP]

/-- Equilibrium characterization (`equ:second_order_mfl_equ_mean`, `equ:second_order_mfl_equ_cov`):
for positive-definite `P_*` and `P_prior`, `(m_*, P_*)` is an equilibrium of the mean-field
system if and only if `m_* = m_prior - P_prior Φ (μ_*[y] - d)` and
`P_* = (Φ μ_*[R] Φᵀ + P_prior⁻¹)⁻¹`. -/
theorem meanFieldEquilibrium_iff (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) {P_prior m_cov : Matrix (Fin D) (Fin D) ℝ}
    (hPprior : P_prior.PosDef) (hP : m_cov.PosDef) (m : EuclideanSpace ℝ (Fin D)) :
    (meanFieldMeanRHS Φ d m_prior P_prior m m_cov = 0 ∧
      meanFieldCovRHS Φ P_prior m m_cov = 0) ↔
      (m = m_prior - P_prior.toEuclideanLin
        (Φ.toEuclideanLin (measureExp (multivariateGaussian m m_cov) (logisticProb Φ) - d)) ∧
      m_cov = (Φ * measureExpMat (multivariateGaussian m m_cov) (logisticWeightMat Φ) * Φᵀ +
        P_prior⁻¹)⁻¹) := by
  let Rstar := measureExpMat (multivariateGaussian m m_cov) (logisticWeightMat Φ)
  let ystar := measureExp (multivariateGaussian m m_cov) (logisticProb Φ)
  have hPunit : IsUnit m_cov.det := (Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit
  have hPriorUnit : IsUnit P_prior.det := (Matrix.isUnit_iff_isUnit_det _).mp hPprior.isUnit
  have hinv_mul_P : m_cov⁻¹ * m_cov = 1 := Matrix.nonsing_inv_mul m_cov hPunit
  have hPrior_mul_inv : P_prior * P_prior⁻¹ = 1 := Matrix.mul_nonsing_inv P_prior hPriorUnit
  have hPriorInv_mul : P_prior⁻¹ * P_prior = 1 := Matrix.nonsing_inv_mul P_prior hPriorUnit
  have hmean_iff : meanFieldMeanRHS Φ d m_prior P_prior m m_cov = 0 ↔
      m = m_prior - P_prior.toEuclideanLin (Φ.toEuclideanLin (ystar - d)) := by
    rw [meanFieldMeanRHS, neg_eq_zero]
    have hinj : Function.Injective m_cov.toEuclideanLin := by
      intro x y hxy
      have h1 := congrArg m_cov⁻¹.toEuclideanLin hxy
      rw [← LinearMap.comp_apply, ← toEuclideanLin_mul, hinv_mul_P,
        ← LinearMap.comp_apply, ← toEuclideanLin_mul, hinv_mul_P] at h1
      simpa using h1
    rw [← map_zero m_cov.toEuclideanLin, hinj.eq_iff]
    constructor
    · intro h
      have h1 : P_prior⁻¹.toEuclideanLin (m - m_prior) = -Φ.toEuclideanLin (ystar - d) :=
        eq_neg_of_add_eq_zero_right h
      have h2 := congrArg P_prior.toEuclideanLin h1
      rw [← LinearMap.comp_apply, ← toEuclideanLin_mul, hPrior_mul_inv] at h2
      have h3 : m - m_prior = -P_prior.toEuclideanLin (Φ.toEuclideanLin (ystar - d)) := by
        simpa using h2
      exact sub_eq_iff_eq_add.mp h3 |>.trans (add_comm _ _) |>.trans (sub_eq_add_neg _ _).symm
    · intro h
      have h1 : m - m_prior = -P_prior.toEuclideanLin (Φ.toEuclideanLin (ystar - d)) := by
        rw [h]; abel
      have h2 := congrArg P_prior⁻¹.toEuclideanLin h1
      rw [map_neg, ← LinearMap.comp_apply, ← toEuclideanLin_mul, hPriorInv_mul] at h2
      have h3 : P_prior⁻¹.toEuclideanLin (m - m_prior) = -Φ.toEuclideanLin (ystar - d) := by
        simpa using h2
      rw [h3, add_neg_cancel]
  have hcov_iff : meanFieldCovRHS Φ P_prior m m_cov = 0 ↔
      m_cov = (Φ * Rstar * Φᵀ + P_prior⁻¹)⁻¹ := by
    let M : Matrix (Fin D) (Fin D) ℝ := Φ * Rstar * Φᵀ + P_prior⁻¹
    have hRHS : meanFieldCovRHS Φ P_prior m m_cov = m_cov * (1 - M * m_cov) := by
      simp only [meanFieldCovRHS, M, Rstar, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_assoc]
      abel
    rw [hRHS]
    constructor
    · intro h
      have h1 : 1 - M * m_cov = 0 := by
        calc
          1 - M * m_cov = (m_cov⁻¹ * m_cov) * (1 - M * m_cov) := by rw [hinv_mul_P, Matrix.one_mul]
          _ = m_cov⁻¹ * (m_cov * (1 - M * m_cov)) := by rw [Matrix.mul_assoc]
          _ = 0 := by rw [h, Matrix.mul_zero]
      have hMm : M * m_cov = 1 := (sub_eq_zero.mp h1).symm
      exact (Matrix.inv_eq_right_inv hMm).symm
    · intro h
      have hMm : M * m_cov = 1 := by
        have hMunit : IsUnit M.det := by
          by_contra hMu
          have hD : 0 < D := Nat.pos_of_ne_zero fun hD0 ↦ by
            subst hD0
            exact hMu (by simp)
          let _ : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hD
          have h0 : M⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit M hMu
          rw [h0] at h
          exact hP.isUnit.ne_zero h
        rw [h, Matrix.mul_nonsing_inv M hMunit]
      rw [hMm, sub_self, Matrix.mul_zero]
  exact and_congr hmean_iff hcov_iff

/-- Affine parameter transformation `(A, b)` (`A ∈ GL_D(ℝ)`, `b ∈ ℝ^D`) acting on an ensemble. -/
def affineTransformEnsemble (A : Matrix.GeneralLinearGroup (Fin D) ℝ)
    (b : EuclideanSpace ℝ (Fin D)) (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    Fin J → EuclideanSpace ℝ (Fin D) :=
  fun j ↦ (A : Matrix (Fin D) (Fin D) ℝ).toEuclideanLin (θ j) + b

theorem affineTransformEnsemble_def (A : Matrix.GeneralLinearGroup (Fin D) ℝ)
    (b : EuclideanSpace ℝ (Fin D)) (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    affineTransformEnsemble A b θ =
      fun j ↦ (A : Matrix (Fin D) (Fin D) ℝ).toEuclideanLin (θ j) + b :=
  (rfl)

/-- Empirical mean transforms affinely under `θ ↦ A θ + b`. -/
theorem empMean_affineTransform (hJ : 0 < J) (A : Matrix.GeneralLinearGroup (Fin D) ℝ)
    (b : EuclideanSpace ℝ (Fin D)) (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    empMean (affineTransformEnsemble A b θ) =
      (A : Matrix (Fin D) (Fin D) ℝ).toEuclideanLin (empMean θ) + b := by
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  simp only [empMean_eq_smul_sum, affineTransformEnsemble, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← map_sum, smul_add, map_smul,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hJ0, one_smul]

/-- Empirical covariance transforms by congruence `P_{A θ + b} = A P_θ Aᵀ` under `θ ↦ A θ + b`. -/
theorem empCov_affineTransform (hJ : 0 < J) (A : Matrix.GeneralLinearGroup (Fin D) ℝ)
    (b : EuclideanSpace ℝ (Fin D)) (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    empCov (affineTransformEnsemble A b θ) =
      (A : Matrix (Fin D) (Fin D) ℝ) * empCov θ * (A : Matrix (Fin D) (Fin D) ℝ)ᵀ := by
  let A0 : Matrix (Fin D) (Fin D) ℝ := A
  have hdiff : ∀ j : Fin J,
      affineTransformEnsemble A b θ j - empMean (affineTransformEnsemble A b θ) =
        A0.toEuclideanLin (θ j - empMean θ) := fun j ↦ by
    rw [empMean_affineTransform hJ, affineTransformEnsemble, map_sub]
    abel
  have hterm : ∀ j : Fin J,
      Matrix.vecMulVec (A0.toEuclideanLin (θ j - empMean θ)).ofLp
          (A0.toEuclideanLin (θ j - empMean θ)).ofLp =
        A0 * Matrix.vecMulVec (θ j - empMean θ).ofLp (θ j - empMean θ).ofLp * A0ᵀ := fun j ↦ by
    ext i k
    simp only [Matrix.vecMulVec_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  rw [empCov_eq_smul_sum_vecMulVec, empCov_eq_smul_sum_vecMulVec]
  simp_rw [hdiff, hterm]
  rw [← Finset.sum_mul, ← Finset.mul_sum, Matrix.mul_smul, Matrix.smul_mul]

/-- **Affine equivariance of the deterministic second-order IPS drift (`equ:aldiode`,
Section 3.1 remark)**: under an invertible affine change of coordinates `θ ↦ A θ + b` with
`m_prior' = A m_prior + b` and `P_prior' = A P_prior Aᵀ` (`IsUnit P_prior`), the drift transforms
equivariantly as `b_aldi'(A θ + b)^j = A b_aldi(θ)^j`. -/
theorem aldiDrift_affine_equivariant (hJ : 0 < J)
    (A : Matrix.GeneralLinearGroup (Fin D) ℝ) (b : EuclideanSpace ℝ (Fin D))
    (m_prior : EuclideanSpace ℝ (Fin D)) {P_prior : Matrix (Fin D) (Fin D) ℝ}
    (hPprior : IsUnit P_prior)
    (g_mean : EuclideanSpace ℝ (Fin D)) (H_mean : Matrix (Fin D) (Fin D) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) (j : Fin J) :
    let θ' := affineTransformEnsemble A b θ;
    let A0 : Matrix (Fin D) (Fin D) ℝ := A;
    let Ainv : Matrix (Fin D) (Fin D) ℝ := (A⁻¹ : Matrix.GeneralLinearGroup (Fin D) ℝ);
    let m_prior' := A0.toEuclideanLin m_prior + b;
    let P_prior' := A0 * P_prior * A0ᵀ;
    let g_mean' := Ainvᵀ.toEuclideanLin g_mean;
    let H_mean' := Ainvᵀ * H_mean * Ainv;
    -(1 / 2 : ℝ) • (empCov θ').toEuclideanLin
        (H_mean'.toEuclideanLin (θ' j - empMean θ') + (2 : ℝ) • g_mean' +
          (P_prior')⁻¹.toEuclideanLin (θ' j + empMean θ' - (2 : ℝ) • m_prior')) +
      (1 / 2 : ℝ) • (θ' j - empMean θ') =
      A0.toEuclideanLin
        (-(1 / 2 : ℝ) • (empCov θ).toEuclideanLin
          (H_mean.toEuclideanLin (θ j - empMean θ) + (2 : ℝ) • g_mean +
            P_prior⁻¹.toEuclideanLin (θ j + empMean θ - (2 : ℝ) • m_prior)) +
          (1 / 2 : ℝ) • (θ j - empMean θ)) := by
  intro θ' A0 Ainv m_prior' P_prior' g_mean' H_mean'
  have hAAinv : A0 * Ainv = 1 := by
    change ((A * A⁻¹ : Matrix.GeneralLinearGroup (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ) = 1
    simp
  have hAinvA : Ainv * A0 = 1 := by
    change ((A⁻¹ * A : Matrix.GeneralLinearGroup (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ) = 1
    simp
  have hATinv : A0ᵀ * Ainvᵀ = 1 := by
    rw [← Matrix.transpose_mul, hAinvA, Matrix.transpose_one]
  have hAinvT : Ainvᵀ * A0ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hAAinv, Matrix.transpose_one]
  have hdiff : θ' j - empMean θ' = A0.toEuclideanLin (θ j - empMean θ) := by
    rw [empMean_affineTransform hJ]
    simp only [θ', affineTransformEnsemble, map_sub]
    abel
  have hsum_prior : θ' j + empMean θ' - (2 : ℝ) • m_prior' =
      A0.toEuclideanLin (θ j + empMean θ - (2 : ℝ) • m_prior) := by
    rw [empMean_affineTransform hJ]
    simp only [θ', affineTransformEnsemble, m_prior', two_smul, map_add, map_sub]
    abel
  have hPprior_inv : (P_prior')⁻¹ = Ainvᵀ * P_prior⁻¹ * Ainv := by
    have h1 : (Ainvᵀ * P_prior⁻¹ * Ainv) * (A0 * P_prior * A0ᵀ) =
        Ainvᵀ * (P_prior⁻¹ * (Ainv * A0) * P_prior) * A0ᵀ := by
      simp only [Matrix.mul_assoc]
    rw [hAinvA, Matrix.mul_one] at h1
    have h2 : Ainvᵀ * (P_prior⁻¹ * P_prior) * A0ᵀ = 1 := by
      rw [Matrix.nonsing_inv_mul P_prior ((Matrix.isUnit_iff_isUnit_det _).mp hPprior),
        Matrix.mul_one, hAinvT]
    exact Matrix.inv_eq_left_inv (h1.trans h2)
  have hP' : empCov θ' = A0 * empCov θ * A0ᵀ := empCov_affineTransform hJ A b θ
  have hH_term : (empCov θ').toEuclideanLin (H_mean'.toEuclideanLin (θ' j - empMean θ')) =
      A0.toEuclideanLin ((empCov θ).toEuclideanLin (H_mean.toEuclideanLin (θ j - empMean θ))) := by
    rw [hP', hdiff]
    have hmat : (A0 * empCov θ * A0ᵀ) * H_mean' * A0 = A0 * empCov θ * H_mean := by
      calc
        (A0 * empCov θ * A0ᵀ) * (Ainvᵀ * H_mean * Ainv) * A0
            = A0 * empCov θ * (A0ᵀ * Ainvᵀ) * H_mean * (Ainv * A0) := by
              simp only [Matrix.mul_assoc]
        _ = A0 * empCov θ * H_mean := by
              rw [hATinv, hAinvA, Matrix.mul_one, Matrix.mul_one]
    have hlin := congrArg
      (fun M : Matrix (Fin D) (Fin D) ℝ ↦ M.toEuclideanLin (θ j - empMean θ)) hmat
    simpa only [toEuclideanLin_mul, LinearMap.comp_apply, Matrix.mul_assoc] using hlin
  have hg_term : (empCov θ').toEuclideanLin g_mean' =
      A0.toEuclideanLin ((empCov θ).toEuclideanLin g_mean) := by
    rw [hP']
    have hmat : (A0 * empCov θ * A0ᵀ) * Ainvᵀ = A0 * empCov θ := by
      calc
        (A0 * empCov θ * A0ᵀ) * Ainvᵀ = A0 * empCov θ * (A0ᵀ * Ainvᵀ) := by
          simp only [Matrix.mul_assoc]
        _ = A0 * empCov θ := by rw [hATinv, Matrix.mul_one]
    have hlin := congrArg (fun M : Matrix (Fin D) (Fin D) ℝ ↦ M.toEuclideanLin g_mean) hmat
    simpa only [g_mean', toEuclideanLin_mul, LinearMap.comp_apply, Matrix.mul_assoc] using hlin
  have hprior_term : (empCov θ').toEuclideanLin
      ((P_prior')⁻¹.toEuclideanLin (θ' j + empMean θ' - (2 : ℝ) • m_prior')) =
      A0.toEuclideanLin ((empCov θ).toEuclideanLin
        (P_prior⁻¹.toEuclideanLin (θ j + empMean θ - (2 : ℝ) • m_prior))) := by
    rw [hP', hPprior_inv, hsum_prior]
    have hmat : (A0 * empCov θ * A0ᵀ) * (Ainvᵀ * P_prior⁻¹ * Ainv) * A0 =
        A0 * empCov θ * P_prior⁻¹ := by
      calc
        (A0 * empCov θ * A0ᵀ) * (Ainvᵀ * P_prior⁻¹ * Ainv) * A0
            = A0 * empCov θ * (A0ᵀ * Ainvᵀ) * P_prior⁻¹ * (Ainv * A0) := by
              simp only [Matrix.mul_assoc]
        _ = A0 * empCov θ * P_prior⁻¹ := by
              rw [hATinv, hAinvA, Matrix.mul_one, Matrix.mul_one]
    have hlin := congrArg
      (fun M : Matrix (Fin D) (Fin D) ℝ ↦ M.toEuclideanLin (θ j + empMean θ - (2 : ℝ) • m_prior))
      hmat
    simpa only [toEuclideanLin_mul, LinearMap.comp_apply, Matrix.mul_assoc] using hlin
  simp only [map_add, map_smul, smul_add]
  rw [hH_term, hg_term, hprior_term, hdiff]

/-- **Linear equivariance of `aldiParticleRHS` (`equ:aldiode`)** for logistic regression under
`θ ↦ A θ` (`A ∈ GL_D(ℝ)`) with transformed feature matrix `Φ' = (A⁻¹)ᵀ Φ`, `m_prior' = A m_prior`,
and `P_prior' = A P_prior Aᵀ`. -/
theorem aldiParticleRHS_linear_equivariant (hJ : 0 < J)
    (A : Matrix.GeneralLinearGroup (Fin D) ℝ)
    (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) {P_prior : Matrix (Fin D) (Fin D) ℝ}
    (hPprior : IsUnit P_prior)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) (j : Fin J) :
    let A0 : Matrix (Fin D) (Fin D) ℝ := A;
    let Ainv : Matrix (Fin D) (Fin D) ℝ := (A⁻¹ : Matrix.GeneralLinearGroup (Fin D) ℝ);
    let Φ' : Matrix (Fin D) (Fin N) ℝ := Ainvᵀ * Φ;
    let θ' : Fin J → EuclideanSpace ℝ (Fin D) := affineTransformEnsemble A 0 θ;
    aldiParticleRHS Φ' d (A0.toEuclideanLin m_prior) (A0 * P_prior * A0ᵀ) θ' j =
      A0.toEuclideanLin (aldiParticleRHS Φ d m_prior P_prior θ j) := by
  intro A0 Ainv Φ' θ'
  have hAinvA : Ainv * A0 = 1 := by
    change ((A⁻¹ * A : Matrix.GeneralLinearGroup (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ) = 1
    simp
  have hinner : ∀ k : Fin J, ∀ n : Fin N,
      ⟪θ' k, featureCol Φ' n⟫ = ⟪θ k, featureCol Φ n⟫ := by
    intro k n
    rw [inner_featureCol, inner_featureCol]
    have hΦ'T : Φ'ᵀ = Φᵀ * Ainv := by
      simp [Φ', Matrix.transpose_mul, Matrix.transpose_transpose]
    have hθ' : (θ' k).ofLp = A0 *ᵥ (θ k).ofLp := by
      ext i
      simp [θ', affineTransformEnsemble, Matrix.toLpLin_apply, A0]
    rw [hΦ'T, hθ']
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hAinvA, Matrix.mul_one]
  have hy_eq : ∀ k : Fin J, logisticProb Φ' (θ' k) = logisticProb Φ (θ k) := by
    intro k; ext n; simp [logisticProb_apply, hinner k n]
  have hR_eq : ∀ k : Fin J, logisticWeightMat Φ' (θ' k) = logisticWeightMat Φ (θ k) := by
    intro k; ext i l
    by_cases hil : i = l
    · subst hil; simp [hy_eq k]
    · simp [logisticWeightMat_apply_ne _ _ hil]
  have hybar : measureExp (empMeasure θ') (logisticProb Φ') =
      measureExp (empMeasure θ) (logisticProb Φ) := by
    simp [measureExp_empMeasure, hy_eq]
  have hRbar : measureExpMat (empMeasure θ') (logisticWeightMat Φ') =
      measureExpMat (empMeasure θ) (logisticWeightMat Φ) := by
    simp [measureExpMat_empMeasure, hR_eq]
  rw [aldiParticleRHS_eq hJ, aldiParticleRHS_eq hJ, hybar, hRbar]
  have hmain := aldiDrift_affine_equivariant hJ A 0 m_prior hPprior
    (Φ.toEuclideanLin (measureExp (empMeasure θ) (logisticProb Φ) - d))
    (Φ * measureExpMat (empMeasure θ) (logisticWeightMat Φ) * Φᵀ) θ j
  dsimp only at hmain
  have hadd0 : A0.toEuclideanLin m_prior + 0 = A0.toEuclideanLin m_prior := add_zero _
  rw [hadd0] at hmain
  have hg' : Ainvᵀ.toEuclideanLin
      (Φ.toEuclideanLin (measureExp (empMeasure θ) (logisticProb Φ) - d)) =
      Φ'.toEuclideanLin (measureExp (empMeasure θ) (logisticProb Φ) - d) := by
    rw [← LinearMap.comp_apply, ← toEuclideanLin_mul]
  have hH' :
      (Ainvᵀ * (Φ * measureExpMat (empMeasure θ) (logisticWeightMat Φ) * Φᵀ) *
        Ainv).toEuclideanLin (θ' j - empMean θ') =
      Φ'.toEuclideanLin ((measureExpMat (empMeasure θ) (logisticWeightMat Φ)).toEuclideanLin
        (Φ'ᵀ.toEuclideanLin (θ' j - empMean θ'))) := by
    have hΦ'T : Φ'ᵀ = Φᵀ * Ainv := by
      simp [Φ', Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hΦ'T, toEuclideanLin_mul, toEuclideanLin_mul, toEuclideanLin_mul]
    simp only [LinearMap.comp_apply, Φ', toEuclideanLin_mul]
  have hH_orig :
      (Φ * measureExpMat (empMeasure θ) (logisticWeightMat Φ) * Φᵀ).toEuclideanLin
        (θ j - empMean θ) =
      Φ.toEuclideanLin ((measureExpMat (empMeasure θ) (logisticWeightMat Φ)).toEuclideanLin
        (Φᵀ.toEuclideanLin (θ j - empMean θ))) := by
    rw [toEuclideanLin_mul, toEuclideanLin_mul]
    simp only [LinearMap.comp_apply]
  rw [hg', hH', hH_orig] at hmain
  simpa only [map_add, map_smul] using hmain

end InteractingParticleSystems

end Papers.arxiv_2309_04742

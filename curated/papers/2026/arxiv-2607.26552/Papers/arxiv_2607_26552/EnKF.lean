module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoji Toyota and Yuto Miyatake, "Bayesian
   Inference of Discretization Error Means in ODEs via Ensemble Kalman Filtering",
   arXiv:2607.26552v1
   (2026-07-29), https://arxiv.org/abs/2607.26552v1. Original paper copyright (c) 2026 the
   author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.EnsembleFilter
public import Papers.arxiv_2607_26552.WoodburyBayes

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.SampleMean
import TauCeti.Topology.Instances.Matrix

/-!
# Ensemble Kalman Filter Correction Step and Consistency

Formalization of Section 2.3.2 (Theorem 2.1) and Appendix A of Shoji Toyota and Yuto Miyatake,
*Bayesian Inference of Discretization Error Means in ODEs via Ensemble Kalman Filtering*
(`arXiv:2607.26552v1`), covering:

1. **EnKF correction-step operators**: empirical innovation covariance `enkfInnovCov`,
   Kalman gain `enkfGain`, perturbed-observation ensemble member update `enkfAnalysisMember`,
   empirical analysis mean `enkfAnalysisMean`, and Bessel-corrected sample analysis covariance
   `enkfAnalysisCov`, reusing `ProbabilityTheory.ensembleMean`,
   `ProbabilityTheory.ensembleCovarianceMatrix`, `ProbabilityTheory.kalmanInnovCov`, and
   `ProbabilityTheory.kalmanFilterGain`.
2. **Exact finite-$N_e$ algebraic identities**: exact sample-mean update `enkfAnalysisMean_eq`
   ($N_e \ge 1$), ensemble-perturbation cross-covariance `enkfCrossCov`, and the Joseph-plus-cross
   covariance decomposition `enkfAnalysisCov_eq` ($N_e \ge 2$).
3. **Varying-space convergence in probability and WLLN**: continuous mapping at a deterministic
   limit `tendsto_prob_continuousAt_const`, Chebyshev weak law `tendsto_prob_sampleMean_of_iid`
   for pairwise independent square-integrable triangular arrays, consistency of Gaussian ensemble
   means and sample covariances (`tendsto_prob_ensembleMean_multivariateGaussian`,
   `tendsto_prob_ensembleCovarianceMatrix_multivariateGaussian`), and vanishing of the
   ensemble-perturbation cross-covariance `tendsto_prob_enkfCrossCov_zero`.
4. **Main consistency theorem (Theorem 2.1)**: convergence in probability of the EnKF sample mean
   and sample covariance to the Gaussian Bayesian posterior mean and covariance in triangular-array
   form (`tendsto_prob_enkfAnalysisMean_and_enkfAnalysisCov`), single-space `TendstoInMeasure` form
   (`tendstoInMeasure_enkfAnalysisMean_and_enkfAnalysisCov`), and explicit identification with the
   regular conditional distribution `condDistrib`
   (`enkfAnalysisMean_and_enkfAnalysisCov_limit_eq_condDistrib`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2607_26552`:

- `enkfInnovCov`, `enkfInnovCov_eq_kalmanInnovCov`, `posDef_enkfInnovCov`,
  `det_enkfInnovCov_pos`, `isUnit_enkfInnovCov`, `enkfGain`, `enkfGain_eq_kalmanFilterGain`,
  `enkfGain_eq_gaussianBayesGain`, `enkfAnalysisMember`, `enkfAnalysisMean`, `enkfAnalysisCov`.
- `enkfAnalysisMean_eq`, `enkfCrossCov`, `enkfAnalysisCov_eq`.
- `tendsto_prob_continuousAt_const`, `tendsto_prob_nhds_iff_dist`, `tendsto_prob_prodMk_const`,
  `tendsto_prob_pi_const`, `tendsto_prob_const_of_tendsto`, `tendsto_prob_congr_eventually`,
  `tendsto_prob_sampleMean_of_iid_abs`, `tendsto_prob_sampleMean_of_iid`,
  `tendsto_prob_ensembleMean_multivariateGaussian`,
  `tendsto_prob_ensembleCovarianceMatrix_multivariateGaussian`, `tendsto_prob_enkfCrossCov_zero`.
- `tendsto_prob_enkfAnalysisMean_and_enkfAnalysisCov`,
  `tendstoInMeasure_enkfAnalysisMean_and_enkfAnalysisCov`,
  `enkfAnalysisMean_and_enkfAnalysisCov_limit_eq_condDistrib`.

## Source correspondence

- Section 2.3.2:
  - Eq. (10): `ensembleCovarianceMatrix`, `enkfInnovCov`.
  - Eq. (11): `enkfGain`.
  - Eq. (12): `enkfAnalysisMember`.
  - Theorem 2.1: `tendsto_prob_enkfAnalysisMean_and_enkfAnalysisCov`,
    `tendstoInMeasure_enkfAnalysisMean_and_enkfAnalysisCov`,
    `enkfAnalysisMean_and_enkfAnalysisCov_limit_eq_condDistrib`.
- Appendix A (Proof of Theorem 2.1):
  - Sample-mean update identity: `enkfAnalysisMean_eq`.
  - Covariance decomposition terms `(A)`, `(B)`, `(*)`: `enkfCrossCov`, `enkfAnalysisCov_eq`.
  - Vanishing cross-covariance: `tendsto_prob_enkfCrossCov_zero`.
  - Mean and Joseph-form covariance convergence:
    `tendsto_prob_enkfAnalysisMean_and_enkfAnalysisCov`.
-/

@[expose] public section

namespace Papers.arxiv_2607_26552

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Topology

/-! ### Section 1: EnKF Correction-Step Operators -/

section EnKFOperators

variable {N_e dX dY : ℕ}

/-- Empirical EnKF innovation covariance matrix `H * P_ens * Hᵀ + H * errCov * Hᵀ + Γ`
for observation operator `H`, discretization-error covariance `errCov`, observation-noise
covariance `Γ`, and prior ensemble covariance `P_ens`. -/
def enkfInnovCov (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (P_ens : Matrix (Fin dX) (Fin dX) ℝ) :
    Matrix (Fin dY) (Fin dY) ℝ :=
  H * P_ens * Hᵀ + H * errCov * Hᵀ + Γ

/-- Definitional unfolding of `enkfInnovCov`. -/
lemma enkfInnovCov_def (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (P_ens : Matrix (Fin dX) (Fin dX) ℝ) :
    enkfInnovCov H errCov Γ P_ens = H * P_ens * Hᵀ + H * errCov * Hᵀ + Γ := rfl

/-- Entry `(i, j)` of `enkfInnovCov`. -/
@[simp, grind =]
lemma enkfInnovCov_apply (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (P_ens : Matrix (Fin dX) (Fin dX) ℝ) (i j : Fin dY) :
    enkfInnovCov H errCov Γ P_ens i j = (H * P_ens * Hᵀ + H * errCov * Hᵀ + Γ) i j := rfl

/-- Equivalence between `enkfInnovCov` and `kalmanInnovCov` with effective observation noise
covariance `H * errCov * Hᵀ + Γ`. -/
theorem enkfInnovCov_eq_kalmanInnovCov (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (P_ens : Matrix (Fin dX) (Fin dX) ℝ) :
    enkfInnovCov H errCov Γ P_ens = kalmanInnovCov H (H * errCov * Hᵀ + Γ) P_ens := by
  rw [enkfInnovCov_def, kalmanInnovCov_def, add_assoc]

/-- Strict positive definiteness of `enkfInnovCov` when `P_ens` and `errCov` are positive
semidefinite and `Γ` is positive definite. -/
theorem posDef_enkfInnovCov (H : Matrix (Fin dY) (Fin dX) ℝ)
    {errCov : Matrix (Fin dX) (Fin dX) ℝ} {Γ : Matrix (Fin dY) (Fin dY) ℝ}
    {P_ens : Matrix (Fin dX) (Fin dX) ℝ}
    (hP : P_ens.PosSemidef) (hErr : errCov.PosSemidef) (hΓ : Γ.PosDef) :
    (enkfInnovCov H errCov Γ P_ens).PosDef := by
  rw [enkfInnovCov_eq_kalmanInnovCov]
  exact posDef_kalmanInnovCov H hP (posDef_kalmanInnovCov H hErr hΓ)

/-- Strict positivity of `(enkfInnovCov H errCov Γ P_ens).det` when `P_ens` and `errCov` are
positive semidefinite and `Γ` is positive definite. -/
theorem det_enkfInnovCov_pos (H : Matrix (Fin dY) (Fin dX) ℝ)
    {errCov : Matrix (Fin dX) (Fin dX) ℝ} {Γ : Matrix (Fin dY) (Fin dY) ℝ}
    {P_ens : Matrix (Fin dX) (Fin dX) ℝ}
    (hP : P_ens.PosSemidef) (hErr : errCov.PosSemidef) (hΓ : Γ.PosDef) :
    0 < (enkfInnovCov H errCov Γ P_ens).det :=
  (posDef_enkfInnovCov H hP hErr hΓ).det_pos

/-- Matrix invertibility (`IsUnit`) of `enkfInnovCov` when `P_ens` and `errCov` are positive
semidefinite and `Γ` is positive definite. -/
theorem isUnit_enkfInnovCov (H : Matrix (Fin dY) (Fin dX) ℝ)
    {errCov : Matrix (Fin dX) (Fin dX) ℝ} {Γ : Matrix (Fin dY) (Fin dY) ℝ}
    {P_ens : Matrix (Fin dX) (Fin dX) ℝ}
    (hP : P_ens.PosSemidef) (hErr : errCov.PosSemidef) (hΓ : Γ.PosDef) :
    IsUnit (enkfInnovCov H errCov Γ P_ens) :=
  (posDef_enkfInnovCov H hP hErr hΓ).isUnit

/-- EnKF Kalman gain `P_ens * Hᵀ * (enkfInnovCov H errCov Γ P_ens)⁻¹`. -/
noncomputable def enkfGain (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (P_ens : Matrix (Fin dX) (Fin dX) ℝ) : Matrix (Fin dX) (Fin dY) ℝ :=
  P_ens * Hᵀ * (enkfInnovCov H errCov Γ P_ens)⁻¹

/-- Definitional unfolding of `enkfGain`. -/
lemma enkfGain_def (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (P_ens : Matrix (Fin dX) (Fin dX) ℝ) :
    enkfGain H errCov Γ P_ens = P_ens * Hᵀ * (enkfInnovCov H errCov Γ P_ens)⁻¹ := rfl

/-- Entry `(i, j)` of `enkfGain`. -/
@[simp, grind =]
lemma enkfGain_apply (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (P_ens : Matrix (Fin dX) (Fin dX) ℝ)
    (i : Fin dX) (j : Fin dY) :
    enkfGain H errCov Γ P_ens i j =
      (P_ens * Hᵀ * (enkfInnovCov H errCov Γ P_ens)⁻¹) i j := rfl

/-- Equivalence between `enkfGain` and `kalmanFilterGain` with effective observation noise
covariance `H * errCov * Hᵀ + Γ`. -/
theorem enkfGain_eq_kalmanFilterGain (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (P_ens : Matrix (Fin dX) (Fin dX) ℝ) :
    enkfGain H errCov Γ P_ens = kalmanFilterGain H (H * errCov * Hᵀ + Γ) P_ens := by
  rw [enkfGain_def, enkfInnovCov_def, kalmanFilterGain_def, add_assoc]

/-- Equivalence between `enkfGain` and `gaussianBayesGain` with effective observation noise
covariance `H * errCov * Hᵀ + Γ`. -/
theorem enkfGain_eq_gaussianBayesGain (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (P_ens : Matrix (Fin dX) (Fin dX) ℝ) :
    enkfGain H errCov Γ P_ens = gaussianBayesGain H P_ens (H * errCov * Hᵀ + Γ) := by
  rw [enkfGain_eq_kalmanFilterGain, gaussianBayesGain_def]

/-- Perturbed-observation EnKF analysis update for ensemble member `n`:
`μ_ens n + K_hat *ᵥ (yObs + w_ens n - H *ᵥ (xNum + μ_ens n))`, where
`K_hat = enkfGain H errCov Γ (ensembleCovarianceMatrix μ_ens)`. -/
noncomputable def enkfAnalysisMember (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (yObs : Fin dY → ℝ) (xNum : Fin dX → ℝ)
    (μ_ens : Fin N_e → Fin dX → ℝ) (w_ens : Fin N_e → Fin dY → ℝ)
    (n : Fin N_e) : Fin dX → ℝ :=
  μ_ens n + (enkfGain H errCov Γ (ensembleCovarianceMatrix μ_ens)).mulVec
    (yObs + w_ens n - H.mulVec (xNum + μ_ens n))

/-- Definitional unfolding of `enkfAnalysisMember`. -/
lemma enkfAnalysisMember_def (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (yObs : Fin dY → ℝ) (xNum : Fin dX → ℝ)
    (μ_ens : Fin N_e → Fin dX → ℝ) (w_ens : Fin N_e → Fin dY → ℝ) (n : Fin N_e) :
    enkfAnalysisMember H errCov Γ yObs xNum μ_ens w_ens n =
      μ_ens n + (enkfGain H errCov Γ (ensembleCovarianceMatrix μ_ens)).mulVec
        (yObs + w_ens n - H.mulVec (xNum + μ_ens n)) := rfl

/-- Coordinate `r` of `enkfAnalysisMember`. -/
@[simp, grind =]
lemma enkfAnalysisMember_apply (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (yObs : Fin dY → ℝ) (xNum : Fin dX → ℝ)
    (μ_ens : Fin N_e → Fin dX → ℝ) (w_ens : Fin N_e → Fin dY → ℝ)
    (n : Fin N_e) (r : Fin dX) :
    enkfAnalysisMember H errCov Γ yObs xNum μ_ens w_ens n r =
      μ_ens n r + ((enkfGain H errCov Γ (ensembleCovarianceMatrix μ_ens)).mulVec
        (yObs + w_ens n - H.mulVec (xNum + μ_ens n))) r := rfl

/-- Sample mean `ensembleMean` of the EnKF analysis ensemble `enkfAnalysisMember`. -/
noncomputable def enkfAnalysisMean (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (yObs : Fin dY → ℝ) (xNum : Fin dX → ℝ)
    (μ_ens : Fin N_e → Fin dX → ℝ) (w_ens : Fin N_e → Fin dY → ℝ) : Fin dX → ℝ :=
  ensembleMean (enkfAnalysisMember H errCov Γ yObs xNum μ_ens w_ens)

/-- Definitional unfolding of `enkfAnalysisMean`. -/
lemma enkfAnalysisMean_def (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (yObs : Fin dY → ℝ) (xNum : Fin dX → ℝ)
    (μ_ens : Fin N_e → Fin dX → ℝ) (w_ens : Fin N_e → Fin dY → ℝ) :
    enkfAnalysisMean H errCov Γ yObs xNum μ_ens w_ens =
      ensembleMean (enkfAnalysisMember H errCov Γ yObs xNum μ_ens w_ens) := rfl

/-- Coordinate `r` of `enkfAnalysisMean`. -/
@[simp, grind =]
lemma enkfAnalysisMean_apply (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (yObs : Fin dY → ℝ) (xNum : Fin dX → ℝ)
    (μ_ens : Fin N_e → Fin dX → ℝ) (w_ens : Fin N_e → Fin dY → ℝ) (r : Fin dX) :
    enkfAnalysisMean H errCov Γ yObs xNum μ_ens w_ens r =
      ensembleMean (enkfAnalysisMember H errCov Γ yObs xNum μ_ens w_ens) r := rfl

/-- Bessel-corrected sample covariance matrix `ensembleCovarianceMatrix` of the EnKF analysis
ensemble `enkfAnalysisMember`. -/
noncomputable def enkfAnalysisCov (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (yObs : Fin dY → ℝ) (xNum : Fin dX → ℝ)
    (μ_ens : Fin N_e → Fin dX → ℝ) (w_ens : Fin N_e → Fin dY → ℝ) :
    Matrix (Fin dX) (Fin dX) ℝ :=
  ensembleCovarianceMatrix (enkfAnalysisMember H errCov Γ yObs xNum μ_ens w_ens)

/-- Definitional unfolding of `enkfAnalysisCov`. -/
lemma enkfAnalysisCov_def (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (yObs : Fin dY → ℝ) (xNum : Fin dX → ℝ)
    (μ_ens : Fin N_e → Fin dX → ℝ) (w_ens : Fin N_e → Fin dY → ℝ) :
    enkfAnalysisCov H errCov Γ yObs xNum μ_ens w_ens =
      ensembleCovarianceMatrix (enkfAnalysisMember H errCov Γ yObs xNum μ_ens w_ens) := rfl

/-- Entry `(i, j)` of `enkfAnalysisCov`. -/
@[simp, grind =]
lemma enkfAnalysisCov_apply (H : Matrix (Fin dY) (Fin dX) ℝ)
    (errCov : Matrix (Fin dX) (Fin dX) ℝ) (Γ : Matrix (Fin dY) (Fin dY) ℝ)
    (yObs : Fin dY → ℝ) (xNum : Fin dX → ℝ)
    (μ_ens : Fin N_e → Fin dX → ℝ) (w_ens : Fin N_e → Fin dY → ℝ) (i j : Fin dX) :
    enkfAnalysisCov H errCov Γ yObs xNum μ_ens w_ens i j =
      ensembleCovarianceMatrix (enkfAnalysisMember H errCov Γ yObs xNum μ_ens w_ens) i j := rfl

end EnKFOperators

/-! ### Section 2: Exact Finite-Ensemble Algebraic Identities -/

section FiniteEnsembleIdentities

variable {N_e dX dY : ℕ}

/-- Exact finite-ensemble analysis-mean identity for `N_e ≥ 1`:
`enkfAnalysisMean = ensembleMean μ_ens + K_hat *ᵥ (yObs + ensembleMean w_ens - H *ᵥ (xNum +
ensembleMean μ_ens))`. -/
theorem enkfAnalysisMean_eq (hN : 1 ≤ N_e)
    (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (yObs : Fin dY → ℝ) (xNum : Fin dX → ℝ)
    (μ_ens : Fin N_e → Fin dX → ℝ) (w_ens : Fin N_e → Fin dY → ℝ) :
    enkfAnalysisMean H errCov Γ yObs xNum μ_ens w_ens =
      ensembleMean μ_ens + (enkfGain H errCov Γ (ensembleCovarianceMatrix μ_ens)).mulVec
        (yObs + ensembleMean w_ens - H.mulVec (xNum + ensembleMean μ_ens)) := by
  have hNNe : (N_e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext r
  rw [enkfAnalysisMean_apply, ensembleMean_apply, Pi.add_apply]
  simp only [enkfAnalysisMember_apply, Finset.sum_add_distrib, mul_add]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.mul_sum, mul_left_comm (N_e : ℝ)⁻¹]
  congr 1
  have hH : ∑ n : Fin N_e, ∑ j : Fin dX, H c j * (xNum j + μ_ens n j) =
      ∑ j : Fin dX, ((N_e : ℝ) * (H c j * xNum j) + H c j * ∑ n : Fin N_e, μ_ens n j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hInner : (N_e : ℝ)⁻¹ * ∑ n : Fin N_e,
        (yObs c + w_ens n c - ∑ j : Fin dX, H c j * (xNum j + μ_ens n j)) =
      yObs c + (N_e : ℝ)⁻¹ * ∑ n : Fin N_e, w_ens n c -
        ∑ j : Fin dX, H c j * (xNum j + (N_e : ℝ)⁻¹ * ∑ n : Fin N_e, μ_ens n j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hH, mul_sub, mul_add, inv_mul_cancel_left₀ hNNe]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_add, inv_mul_cancel_left₀ hNNe, mul_left_comm (N_e : ℝ)⁻¹ (H c j), ← mul_add]
  simpa only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct, ensembleMean_apply] using
    hInner

/-- Bessel-corrected sample cross-covariance `((N_e : ℝ) - 1)⁻¹ • (A(μ_ens) * A(w_ens)ᵀ)` between
the prior state ensemble `μ_ens` and the observation-perturbation ensemble `w_ens`. -/
noncomputable def enkfCrossCov (μ_ens : Fin N_e → Fin dX → ℝ)
    (w_ens : Fin N_e → Fin dY → ℝ) : Matrix (Fin dX) (Fin dY) ℝ :=
  ((N_e : ℝ) - 1)⁻¹ • (ensembleAnomalyMatrix μ_ens * (ensembleAnomalyMatrix w_ens)ᵀ)

/-- Definitional unfolding of `enkfCrossCov`. -/
lemma enkfCrossCov_def (μ_ens : Fin N_e → Fin dX → ℝ) (w_ens : Fin N_e → Fin dY → ℝ) :
    enkfCrossCov μ_ens w_ens =
      ((N_e : ℝ) - 1)⁻¹ • (ensembleAnomalyMatrix μ_ens * (ensembleAnomalyMatrix w_ens)ᵀ) := rfl

/-- Entry `(i, j)` of `enkfCrossCov`. -/
@[simp, grind =]
lemma enkfCrossCov_apply (μ_ens : Fin N_e → Fin dX → ℝ) (w_ens : Fin N_e → Fin dY → ℝ)
    (i : Fin dX) (j : Fin dY) :
    enkfCrossCov μ_ens w_ens i j = ((N_e : ℝ) - 1)⁻¹ *
      ∑ n : Fin N_e, (μ_ens n i - ensembleMean μ_ens i) * (w_ens n j - ensembleMean w_ens j) := by
  simp only [enkfCrossCov_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, ensembleAnomalyMatrix_apply]

private lemma ensembleAnomalyMatrix_enkfAnalysisMember (hN : 1 ≤ N_e)
    (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (yObs : Fin dY → ℝ) (xNum : Fin dX → ℝ)
    (μ_ens : Fin N_e → Fin dX → ℝ) (w_ens : Fin N_e → Fin dY → ℝ) :
    ensembleAnomalyMatrix (enkfAnalysisMember H errCov Γ yObs xNum μ_ens w_ens) =
      (1 - enkfGain H errCov Γ (ensembleCovarianceMatrix μ_ens) * H) *
        ensembleAnomalyMatrix μ_ens +
      enkfGain H errCov Γ (ensembleCovarianceMatrix μ_ens) *
        ensembleAnomalyMatrix w_ens := by
  set K_hat := enkfGain H errCov Γ (ensembleCovarianceMatrix μ_ens)
  have hDiff : ∀ n : Fin N_e,
      (yObs + w_ens n - H.mulVec (xNum + μ_ens n)) -
        (yObs + ensembleMean w_ens - H.mulVec (xNum + ensembleMean μ_ens)) =
      (w_ens n - ensembleMean w_ens) - H.mulVec (μ_ens n - ensembleMean μ_ens) := fun n ↦ by
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_sub]
    abel
  have hVec : ∀ n : Fin N_e,
      enkfAnalysisMember H errCov Γ yObs xNum μ_ens w_ens n -
        enkfAnalysisMean H errCov Γ yObs xNum μ_ens w_ens =
      ((1 : Matrix (Fin dX) (Fin dX) ℝ) - K_hat * H).mulVec (μ_ens n - ensembleMean μ_ens) +
        K_hat.mulVec (w_ens n - ensembleMean w_ens) := fun n ↦ by
    rw [enkfAnalysisMean_eq hN, enkfAnalysisMember_def]
    change (μ_ens n + K_hat.mulVec (yObs + w_ens n - H.mulVec (xNum + μ_ens n))) -
        (ensembleMean μ_ens +
          K_hat.mulVec (yObs + ensembleMean w_ens - H.mulVec (xNum + ensembleMean μ_ens))) =
      ((1 : Matrix (Fin dX) (Fin dX) ℝ) - K_hat * H).mulVec (μ_ens n - ensembleMean μ_ens) +
        K_hat.mulVec (w_ens n - ensembleMean w_ens)
    have hK_split :
        K_hat.mulVec (yObs + w_ens n - H.mulVec (xNum + μ_ens n)) -
          K_hat.mulVec (yObs + ensembleMean w_ens - H.mulVec (xNum + ensembleMean μ_ens)) =
        K_hat.mulVec (w_ens n - ensembleMean w_ens) -
          (K_hat * H).mulVec (μ_ens n - ensembleMean μ_ens) := by
      rw [← Matrix.mulVec_sub, hDiff n, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    have hSub :
        (μ_ens n + K_hat.mulVec (yObs + w_ens n - H.mulVec (xNum + μ_ens n))) -
          (ensembleMean μ_ens +
            K_hat.mulVec (yObs + ensembleMean w_ens - H.mulVec (xNum + ensembleMean μ_ens))) =
        (μ_ens n - ensembleMean μ_ens) +
          (K_hat.mulVec (yObs + w_ens n - H.mulVec (xNum + μ_ens n)) -
            K_hat.mulVec (yObs + ensembleMean w_ens - H.mulVec (xNum + ensembleMean μ_ens))) := by
      abel
    rw [hSub, hK_split, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  ext i n
  rw [ensembleAnomalyMatrix_apply, ← enkfAnalysisMean_def]
  change (enkfAnalysisMember H errCov Γ yObs xNum μ_ens w_ens n -
      enkfAnalysisMean H errCov Γ yObs xNum μ_ens w_ens) i = _
  rw [hVec n, Pi.add_apply]
  simp only [Matrix.add_apply, Matrix.mul_apply, ensembleAnomalyMatrix_apply, Matrix.mulVec,
    dotProduct, Pi.sub_apply]

/-- Exact finite-ensemble analysis-covariance decomposition for `N_e ≥ 2`:
`enkfAnalysisCov = (1 - K_hat * H) * Σ_hat * (1 - K_hat * H)ᵀ + K_hat * R_hat * K_hatᵀ +`
`(1 - K_hat * H) * C_hat * K_hatᵀ + K_hat * C_hatᵀ * (1 - K_hat * H)ᵀ`. -/
theorem enkfAnalysisCov_eq (hN : 2 ≤ N_e)
    (H : Matrix (Fin dY) (Fin dX) ℝ) (errCov : Matrix (Fin dX) (Fin dX) ℝ)
    (Γ : Matrix (Fin dY) (Fin dY) ℝ) (yObs : Fin dY → ℝ) (xNum : Fin dX → ℝ)
    (μ_ens : Fin N_e → Fin dX → ℝ) (w_ens : Fin N_e → Fin dY → ℝ) :
    enkfAnalysisCov H errCov Γ yObs xNum μ_ens w_ens =
      (1 - enkfGain H errCov Γ (ensembleCovarianceMatrix μ_ens) * H) *
          ensembleCovarianceMatrix μ_ens *
          (1 - enkfGain H errCov Γ (ensembleCovarianceMatrix μ_ens) * H)ᵀ +
        enkfGain H errCov Γ (ensembleCovarianceMatrix μ_ens) *
          ensembleCovarianceMatrix w_ens *
          (enkfGain H errCov Γ (ensembleCovarianceMatrix μ_ens))ᵀ +
        (1 - enkfGain H errCov Γ (ensembleCovarianceMatrix μ_ens) * H) *
          enkfCrossCov μ_ens w_ens *
          (enkfGain H errCov Γ (ensembleCovarianceMatrix μ_ens))ᵀ +
        enkfGain H errCov Γ (ensembleCovarianceMatrix μ_ens) *
          (enkfCrossCov μ_ens w_ens)ᵀ *
          (1 - enkfGain H errCov Γ (ensembleCovarianceMatrix μ_ens) * H)ᵀ := by
  have hN1 : 1 ≤ N_e := by omega
  set K_hat := enkfGain H errCov Γ (ensembleCovarianceMatrix μ_ens)
  set M := 1 - K_hat * H
  set A_μ := ensembleAnomalyMatrix μ_ens
  set A_w := ensembleAnomalyMatrix w_ens
  rw [enkfAnalysisCov_def, ensembleCovarianceMatrix_def,
    ensembleAnomalyMatrix_enkfAnalysisMember hN1 H errCov Γ yObs xNum μ_ens w_ens]
  change ((N_e : ℝ) - 1)⁻¹ • ((M * A_μ + K_hat * A_w) * (M * A_μ + K_hat * A_w)ᵀ) = _
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, smul_add, smul_add, smul_add]
  simp only [ensembleCovarianceMatrix_def, enkfCrossCov_def, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  abel

end FiniteEnsembleIdentities

/-! ### Section 3: Convergence in Probability and Weak Law of Large Numbers -/

section ConvergenceInProbability

/-- Continuous mapping theorem for convergence in probability to a deterministic constant across
varying probability spaces: if `X i → c` in probability along `l` and `ContinuousAt φ c`, then
`φ (X i) → φ c` in probability along `l`. -/
theorem tendsto_prob_continuousAt_const
    {ι E F : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    [TopologicalSpace E] [TopologicalSpace F]
    {X : ∀ i, Ω i → E} {c : E} {φ : E → F}
    (hX : ∀ U ∈ 𝓝 c, Tendsto (fun i ↦ (P i).real {ω | X i ω ∉ U}) l (𝓝 0))
    (hφ : ContinuousAt φ c) :
    ∀ V ∈ 𝓝 (φ c), Tendsto (fun i ↦ (P i).real {ω | φ (X i ω) ∉ V}) l (𝓝 0) :=
  fun V hV ↦ hX (φ ⁻¹' V) (hφ hV)

/-- On any pseudometric space, topological neighborhood convergence in probability to a constant `c`
is equivalent to convergence in probability of `dist (X i ω) c` to `0`. -/
theorem tendsto_prob_nhds_iff_dist
    {ι E : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)]
    [PseudoMetricSpace E] {X : ∀ i, Ω i → E} {c : E} :
    (∀ U ∈ 𝓝 c, Tendsto (fun i ↦ (P i).real {ω | X i ω ∉ U}) l (𝓝 0)) ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (X i ω) c}) l (𝓝 0) := by
  refine ⟨fun h ε hε ↦ ?_, fun h U hU ↦ ?_⟩
  · have hEq : ∀ i, {ω | ε ≤ dist (X i ω) c} = {ω | X i ω ∉ Metric.ball c ε} := fun i ↦ by
      ext ω
      simp [Metric.mem_ball, dist_comm]
    simp_rw [hEq]
    exact h (Metric.ball c ε) (Metric.ball_mem_nhds c hε)
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ measureReal_mono fun ω hω ↦ ?_)
      (h ε hε)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra! hlt
    exact hω (hball (by simpa [Metric.mem_ball, dist_comm] using hlt))

/-- Pairwise convergence in probability to deterministic constants implies joint convergence in
probability in the product topology. -/
theorem tendsto_prob_prodMk_const
    {ι E F : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)]
    [TopologicalSpace E] [TopologicalSpace F]
    {X : ∀ i, Ω i → E} {Y : ∀ i, Ω i → F} {c₁ : E} {c₂ : F}
    (hX : ∀ U ∈ 𝓝 c₁, Tendsto (fun i ↦ (P i).real {ω | X i ω ∉ U}) l (𝓝 0))
    (hY : ∀ V ∈ 𝓝 c₂, Tendsto (fun i ↦ (P i).real {ω | Y i ω ∉ V}) l (𝓝 0)) :
    ∀ W ∈ 𝓝 (c₁, c₂), Tendsto (fun i ↦ (P i).real {ω | (X i ω, Y i ω) ∉ W}) l (𝓝 0) := by
  intro W hW
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
  have hsub : ∀ i, {ω | (X i ω, Y i ω) ∉ W} ⊆ {ω | X i ω ∉ U} ∪ {ω | Y i ω ∉ V} := by
    intro i ω hω
    by_contra hmem
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hmem
    exact hω (hUV ⟨hmem.1, hmem.2⟩)
  have hsum : Tendsto (fun i ↦ (P i).real {ω | X i ω ∉ U} + (P i).real {ω | Y i ω ∉ V}) l
      (𝓝 0) := by
    simpa only [add_zero] using (hX U hU).add (hY V hV)
  exact squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun i ↦ (measureReal_mono (hsub i)).trans (measureReal_union_le _ _)) hsum

/-- Coordinatewise convergence in probability to a deterministic vector on a finite index type `κ`
implies convergence in probability in the product topology on `κ → E`. -/
theorem tendsto_prob_pi_const
    {ι κ E : Type*} [Finite κ] {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)]
    [TopologicalSpace E] {X : ∀ i, Ω i → κ → E} {c : κ → E}
    (hX : ∀ k : κ, ∀ U ∈ 𝓝 (c k), Tendsto (fun i ↦ (P i).real {ω | X i ω k ∉ U}) l (𝓝 0)) :
    ∀ W ∈ 𝓝 c, Tendsto (fun i ↦ (P i).real {ω | X i ω ∉ W}) l (𝓝 0) := by
  cases nonempty_fintype κ
  intro W hW
  rw [nhds_pi, Filter.mem_pi] at hW
  obtain ⟨I, hI, t, ht, htW⟩ := hW
  have hsub : ∀ i, {ω | X i ω ∉ W} ⊆ ⋃ k : κ, {ω | X i ω k ∉ t k} := by
    intro i ω hω
    by_contra hmem
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hmem
    exact hω (htW fun k _ ↦ hmem k)
  have hsum : Tendsto (fun i ↦ ∑ k : κ, (P i).real {ω | X i ω k ∉ t k}) l (𝓝 0) := by
    simpa only [Finset.sum_const, nsmul_zero] using
      tendsto_finsetSum Finset.univ fun k _ ↦ hX k (t k) (ht k)
  exact squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun i ↦ (measureReal_mono (hsub i)).trans (measureReal_iUnion_fintype_le _)) hsum

/-- Any deterministic net converging to `c` converges to `c` in probability across varying
probability spaces. -/
theorem tendsto_prob_const_of_tendsto
    {ι E : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    [TopologicalSpace E] {a : ι → E} {c : E} (ha : Tendsto a l (𝓝 c)) :
    ∀ U ∈ 𝓝 c, Tendsto (fun i ↦ (P i).real {_ω | a i ∉ U}) l (𝓝 0) := by
  intro U hU
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ha.eventually hU] with i hi
  have hempty : {_ω : Ω i | a i ∉ U} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h hi
  rw [hempty, measureReal_empty]

/-- Invariance of convergence in probability under eventual equality of random variables. -/
theorem tendsto_prob_congr_eventually
    {ι E : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    [TopologicalSpace E] {X Y : ∀ i, Ω i → E} {c : E}
    (hXY : ∀ᶠ i in l, ∀ ω, X i ω = Y i ω)
    (hX : ∀ U ∈ 𝓝 c, Tendsto (fun i ↦ (P i).real {ω | X i ω ∉ U}) l (𝓝 0)) :
    ∀ U ∈ 𝓝 c, Tendsto (fun i ↦ (P i).real {ω | Y i ω ∉ U}) l (𝓝 0) := by
  intro U hU
  refine (hX U hU).congr' ?_
  filter_upwards [hXY] with i hi
  congr 1
  ext ω
  simp [hi ω]

/-- Weak law of large numbers for triangular arrays of pairwise independent real random variables
with common mean `m` and uniformly bounded second moments about `m` (`dist` / `abs` form). -/
theorem tendsto_prob_sampleMean_of_iid_abs
    {Ω : ℕ → Type*} [∀ N_e, MeasurableSpace (Ω N_e)]
    {P : ∀ N_e, Measure (Ω N_e)} [∀ N_e, IsProbabilityMeasure (P N_e)]
    (X : ∀ N_e, Fin N_e → Ω N_e → ℝ) (m γ : ℝ)
    (hMem : ∀ N_e n, MemLp (X N_e n) 2 (P N_e))
    (hMean : ∀ N_e n, ∫ ω, X N_e n ω ∂(P N_e) = m)
    (hIndep : ∀ N_e, Pairwise fun a b ↦ IndepFun (X N_e a) (X N_e b) (P N_e))
    (hVar : ∀ N_e n, ∫ ω, (X N_e n ω - m) ^ 2 ∂(P N_e) ≤ γ) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N_e ↦ (P N_e).real {ω | ε ≤ |(N_e : ℝ)⁻¹ * ∑ n, X N_e n ω - m|})
        atTop (𝓝 0) := by
  intro ε hε
  have hBound : Tendsto (fun N_e : ℕ ↦ (γ / (N_e : ℝ)) / ε ^ 2) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N_e : ℕ ↦ (N_e : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun N_e : ℕ ↦ (γ * (N_e : ℝ)⁻¹) / ε ^ 2) atTop (𝓝 ((γ * 0) / ε ^ 2)) :=
      ((tendsto_const_nhds.mul hinv).div_const (ε ^ 2))
    simpa [div_eq_mul_inv, mul_zero, zero_div] using hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with N_e hN
  let _ : Nonempty (Fin N_e) := ⟨⟨0, hN⟩⟩
  let Y : Ω N_e → ℝ := fun ω ↦ (N_e : ℝ)⁻¹ * ∑ n, X N_e n ω - m
  have hY_eq : Y = fun ω ↦ TauCeti.finiteMean ℝ (fun n ↦ X N_e n ω) - m := by
    ext ω
    simp [Y, TauCeti.finiteMean_eq_inv_smul_sum]
  have hY_mem : MemLp Y 2 (P N_e) := by
    have hsum : MemLp (fun ω ↦ ∑ n : Fin N_e, X N_e n ω) 2 (P N_e) :=
      memLp_finsetSum Finset.univ fun n _ ↦ hMem N_e n
    exact (hsum.const_mul (N_e : ℝ)⁻¹).sub (memLp_const m)
  have hY_sq_int : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) (P N_e) :=
    (memLp_two_iff_integrable_sq_norm hY_mem.aestronglyMeasurable).mp hY_mem
  have hCheb := TauCeti.meas_ge_le_integral_norm_sq_div_sq hY_sq_int hε
  have hMSE : ∫ ω, ‖Y ω‖ ^ 2 ∂(P N_e) ≤ γ / (N_e : ℝ) := by
    have h := TauCeti.integral_finiteMean_sub_sq (Z := X N_e) (hMem N_e) (hMean N_e) (hIndep N_e)
    have hle : ∫ ω, (TauCeti.finiteMean ℝ (X N_e · ω) - m) ^ 2 ∂(P N_e) ≤ γ / (N_e : ℝ) := by
      have hr : (0 : ℝ) < (Fintype.card (Fin N_e) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      rw [h]
      calc ((Fintype.card (Fin N_e) : ℝ) ^ 2)⁻¹ *
            ∑ n : Fin N_e, ∫ ω, (X N_e n ω - m) ^ 2 ∂(P N_e)
          ≤ ((Fintype.card (Fin N_e) : ℝ) ^ 2)⁻¹ * ∑ _n : Fin N_e, γ := by
            gcongr with n
            exact hVar N_e n
        _ = γ / (N_e : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
    simpa only [hY_eq, Real.norm_eq_abs, sq_abs] using hle
  have hENN : (P N_e) {ω | ε ≤ |Y ω|} ≤ ENNReal.ofReal ((γ / (N_e : ℝ)) / ε ^ 2) := by
    have h1 : (P N_e) {ω | ε ≤ ‖Y ω‖} ≤ ENNReal.ofReal ((∫ ω, ‖Y ω‖ ^ 2 ∂(P N_e)) / ε ^ 2) :=
      hCheb
    have h2 : ENNReal.ofReal ((∫ ω, ‖Y ω‖ ^ 2 ∂(P N_e)) / ε ^ 2) ≤
        ENNReal.ofReal ((γ / (N_e : ℝ)) / ε ^ 2) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hMSE (sq_nonneg ε))
    simpa only [Real.norm_eq_abs] using h1.trans h2
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (div_nonneg
    ((integral_nonneg fun ω ↦ sq_nonneg (X N_e ⟨0, hN⟩ ω - m)).trans (hVar N_e ⟨0, hN⟩))
    (Nat.cast_nonneg N_e)) (sq_nonneg ε)) hENN

/-- Weak law of large numbers for triangular arrays of pairwise independent real random variables
with common mean `m` and uniformly bounded second moments about `m` (neighborhood form). -/
theorem tendsto_prob_sampleMean_of_iid
    {Ω : ℕ → Type*} [∀ N_e, MeasurableSpace (Ω N_e)]
    {P : ∀ N_e, Measure (Ω N_e)} [∀ N_e, IsProbabilityMeasure (P N_e)]
    (X : ∀ N_e, Fin N_e → Ω N_e → ℝ) (m γ : ℝ)
    (hMem : ∀ N_e n, MemLp (X N_e n) 2 (P N_e))
    (hMean : ∀ N_e n, ∫ ω, X N_e n ω ∂(P N_e) = m)
    (hIndep : ∀ N_e, Pairwise fun a b ↦ IndepFun (X N_e a) (X N_e b) (P N_e))
    (hVar : ∀ N_e n, ∫ ω, (X N_e n ω - m) ^ 2 ∂(P N_e) ≤ γ) :
    ∀ U ∈ 𝓝 m,
      Tendsto (fun N_e ↦ (P N_e).real {ω | (N_e : ℝ)⁻¹ * ∑ n, X N_e n ω ∉ U})
        atTop (𝓝 0) :=
  tendsto_prob_nhds_iff_dist.mpr fun ε hε ↦ by
    simpa only [Real.dist_eq] using
      tendsto_prob_sampleMean_of_iid_abs X m γ hMem hMean hIndep hVar ε hε

private lemma hasLaw_eval_multivariateGaussian_moments {dX : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Fin dX → ℝ} {μ : EuclideanSpace ℝ (Fin dX)} {S_mat : Matrix (Fin dX) (Fin dX) ℝ}
    (hS : S_mat.PosSemidef)
    (hLaw : HasLaw (fun ω ↦ WithLp.toLp 2 (X ω)) (multivariateGaussian μ S_mat) P)
    (i : Fin dX) :
    MemLp (fun ω ↦ X ω i) 2 P ∧
      ∫ ω, X ω i ∂P = μ i ∧
      ∫ ω, (X ω i - μ i) ^ 2 ∂P = S_mat i i := by
  have hi2 : MemLp (fun z : EuclideanSpace ℝ (Fin dX) ↦ z i) 2 (multivariateGaussian μ S_mat) :=
    IsGaussian.memLp_dual (multivariateGaussian μ S_mat) (EuclideanSpace.proj i) 2 (by simp)
  have hmem : MemLp (fun ω ↦ X ω i) 2 P := by
    have hcomp : MemLp ((fun z : EuclideanSpace ℝ (Fin dX) ↦ z i) ∘
        fun ω ↦ WithLp.toLp 2 (X ω)) 2 P :=
      (memLp_map_measure_iff (by fun_prop) hLaw.aemeasurable).mp (hLaw.map_eq.symm ▸ hi2)
    simpa only [Function.comp_def, WithLp.ofLp_toLp] using hcomp
  have hmean : ∫ ω, X ω i ∂P = μ i := by
    rw [← TauCeti.Probability.integral_eval_multivariateGaussian μ S_mat i]
    exact hLaw.integral_comp (f := fun z : EuclideanSpace ℝ (Fin dX) ↦ z i) (by fun_prop)
  have hvar : ∫ ω, (X ω i - μ i) ^ 2 ∂P = S_mat i i := by
    have hcov := covariance_eval_multivariateGaussian (μ := μ) hS i i
    rw [covariance, TauCeti.Probability.integral_eval_multivariateGaussian] at hcov
    have hsq : ∫ z : EuclideanSpace ℝ (Fin dX), (z i - μ i) ^ 2
        ∂multivariateGaussian μ S_mat = S_mat i i := by
      simpa only [sq] using hcov
    rw [← hsq]
    exact hLaw.integral_comp (f := fun z : EuclideanSpace ℝ (Fin dX) ↦ (z i - μ i) ^ 2)
      (by fun_prop)
  exact ⟨hmem, hmean, hvar⟩

/-- Convergence in probability of the empirical ensemble mean `ensembleMean (μ_ens N_e · ω)` to
`μ_pred.ofLp` for i.i.d. multivariate Gaussian ensemble members with `S_pred.PosSemidef`. -/
theorem tendsto_prob_ensembleMean_multivariateGaussian {dX : ℕ}
    {Ω : ℕ → Type*} [∀ N_e, MeasurableSpace (Ω N_e)]
    {P : ∀ N_e, Measure (Ω N_e)} [∀ N_e, IsProbabilityMeasure (P N_e)]
    {μ_ens : ∀ N_e, Fin N_e → Ω N_e → Fin dX → ℝ}
    {μ_pred : EuclideanSpace ℝ (Fin dX)} {S_pred : Matrix (Fin dX) (Fin dX) ℝ}
    (hS : S_pred.PosSemidef)
    (hLaw : ∀ N_e n,
      HasLaw (fun ω ↦ WithLp.toLp 2 (μ_ens N_e n ω))
        (multivariateGaussian μ_pred S_pred) (P N_e))
    (hIndep : ∀ N_e, Pairwise fun a b ↦
      IndepFun (fun ω ↦ WithLp.toLp 2 (μ_ens N_e a ω))
        (fun ω ↦ WithLp.toLp 2 (μ_ens N_e b ω)) (P N_e)) :
    ∀ U ∈ 𝓝 μ_pred.ofLp,
      Tendsto (fun N_e ↦ (P N_e).real {ω | ensembleMean (μ_ens N_e · ω) ∉ U})
        atTop (𝓝 0) := by
  refine tendsto_prob_pi_const fun i ↦ ?_
  have hMom := fun N_e n ↦ hasLaw_eval_multivariateGaussian_moments hS (hLaw N_e n) i
  have hInd_i : ∀ N_e, Pairwise fun a b ↦
      IndepFun (fun ω ↦ μ_ens N_e a ω i) (fun ω ↦ μ_ens N_e b ω i) (P N_e) := by
    intro N_e a b hab
    have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin dX) ↦ z i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
    exact (hIndep N_e hab).comp hmeas hmeas
  simpa only [ensembleMean_apply] using
    tendsto_prob_sampleMean_of_iid (fun N_e n ω ↦ μ_ens N_e n ω i) (μ_pred.ofLp i) (S_pred i i)
      (fun N_e n ↦ (hMom N_e n).1) (fun N_e n ↦ (hMom N_e n).2.1) hInd_i
      (fun N_e n ↦ (hMom N_e n).2.2.le)

private lemma hasLaw_prod_eval_multivariateGaussian_moments {dX : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Fin dX → ℝ} {μ : EuclideanSpace ℝ (Fin dX)} {S_mat : Matrix (Fin dX) (Fin dX) ℝ}
    (hS : S_mat.PosSemidef)
    (hLaw : HasLaw (fun ω ↦ WithLp.toLp 2 (X ω)) (multivariateGaussian μ S_mat) P)
    (i j : Fin dX) :
    MemLp (fun ω ↦ (X ω i - μ i) * (X ω j - μ j)) 2 P ∧
      ∫ ω, (X ω i - μ i) * (X ω j - μ j) ∂P = S_mat i j ∧
      ∫ ω, ((X ω i - μ i) * (X ω j - μ j) - S_mat i j) ^ 2 ∂P =
        ∫ z : EuclideanSpace ℝ (Fin dX), ((z i - μ i) * (z j - μ j) - S_mat i j) ^ 2
          ∂multivariateGaussian μ S_mat := by
  have hi4 : MemLp (fun z : EuclideanSpace ℝ (Fin dX) ↦ z i - μ i) 4
      (multivariateGaussian μ S_mat) :=
    (IsGaussian.memLp_dual (multivariateGaussian μ S_mat) (EuclideanSpace.proj i) 4 (by simp)).sub
      (memLp_const _)
  have hj4 : MemLp (fun z : EuclideanSpace ℝ (Fin dX) ↦ z j - μ j) 4
      (multivariateGaussian μ S_mat) :=
    (IsGaussian.memLp_dual (multivariateGaussian μ S_mat) (EuclideanSpace.proj j) 4 (by simp)).sub
      (memLp_const _)
  let _ : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
      ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
  have hij2 : MemLp (fun z : EuclideanSpace ℝ (Fin dX) ↦ (z i - μ i) * (z j - μ j)) 2
      (multivariateGaussian μ S_mat) := hi4.fun_mul hj4
  have hmem : MemLp (fun ω ↦ (X ω i - μ i) * (X ω j - μ j)) 2 P := by
    have hcomp : MemLp ((fun z : EuclideanSpace ℝ (Fin dX) ↦ (z i - μ i) * (z j - μ j)) ∘
        fun ω ↦ WithLp.toLp 2 (X ω)) 2 P :=
      (memLp_map_measure_iff (by fun_prop) hLaw.aemeasurable).mp (hLaw.map_eq.symm ▸ hij2)
    simpa only [Function.comp_def, WithLp.ofLp_toLp] using hcomp
  have hmean : ∫ ω, (X ω i - μ i) * (X ω j - μ j) ∂P = S_mat i j := by
    have hcov := covariance_eval_multivariateGaussian (μ := μ) hS i j
    rw [covariance, TauCeti.Probability.integral_eval_multivariateGaussian,
      TauCeti.Probability.integral_eval_multivariateGaussian] at hcov
    rw [← hcov]
    exact hLaw.integral_comp (f := fun z : EuclideanSpace ℝ (Fin dX) ↦ (z i - μ i) * (z j - μ j))
      (by fun_prop)
  have hvar :
      ∫ ω, ((X ω i - μ i) * (X ω j - μ j) - S_mat i j) ^ 2 ∂P =
        ∫ z : EuclideanSpace ℝ (Fin dX), ((z i - μ i) * (z j - μ j) - S_mat i j) ^ 2
          ∂multivariateGaussian μ S_mat :=
    hLaw.integral_comp
      (f := fun z : EuclideanSpace ℝ (Fin dX) ↦ ((z i - μ i) * (z j - μ j) - S_mat i j) ^ 2)
      (by fun_prop)
  exact ⟨hmem, hmean, hvar⟩

/-- Convergence in probability of the Bessel-corrected empirical ensemble covariance matrix
`ensembleCovarianceMatrix (μ_ens N_e · ω)` to `S_pred` for i.i.d. multivariate Gaussian ensemble
members with `S_pred.PosSemidef`. -/
theorem tendsto_prob_ensembleCovarianceMatrix_multivariateGaussian {dX : ℕ}
    {Ω : ℕ → Type*} [∀ N_e, MeasurableSpace (Ω N_e)]
    {P : ∀ N_e, Measure (Ω N_e)} [∀ N_e, IsProbabilityMeasure (P N_e)]
    {μ_ens : ∀ N_e, Fin N_e → Ω N_e → Fin dX → ℝ}
    {μ_pred : EuclideanSpace ℝ (Fin dX)} {S_pred : Matrix (Fin dX) (Fin dX) ℝ}
    (hS : S_pred.PosSemidef)
    (hLaw : ∀ N_e n,
      HasLaw (fun ω ↦ WithLp.toLp 2 (μ_ens N_e n ω))
        (multivariateGaussian μ_pred S_pred) (P N_e))
    (hIndep : ∀ N_e, Pairwise fun a b ↦
      IndepFun (fun ω ↦ WithLp.toLp 2 (μ_ens N_e a ω))
        (fun ω ↦ WithLp.toLp 2 (μ_ens N_e b ω)) (P N_e)) :
    ∀ U ∈ 𝓝 S_pred,
      Tendsto (fun N_e ↦ (P N_e).real {ω | ensembleCovarianceMatrix (μ_ens N_e · ω) ∉ U})
        atTop (𝓝 0) := by
  have hMeanProb := tendsto_prob_ensembleMean_multivariateGaussian hS hLaw hIndep
  have hScale_lim : Tendsto (fun N_e : ℕ ↦ (N_e : ℝ) / ((N_e : ℝ) - 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun N_e : ℕ ↦ (N_e : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hdiv : Tendsto (fun N_e : ℕ ↦ 1 / (1 - (N_e : ℝ)⁻¹)) atTop (𝓝 (1 / (1 - 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub hinv) (by norm_num)
    simp only [sub_zero, div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N_e hN
    have hN0 : (N_e : ℝ) ≠ 0 := by positivity
    field_simp [hN0]
  have hScaleProb : ∀ U ∈ 𝓝 (1 : ℝ),
      Tendsto (fun N_e ↦ (P N_e).real {ω : Ω N_e | ((N_e : ℝ) / ((N_e : ℝ) - 1)) ∉ U})
        atTop (𝓝 0) :=
    tendsto_prob_const_of_tendsto hScale_lim
  change ∀ U ∈ 𝓝 (fun i j ↦ S_pred i j),
    Tendsto (fun N_e ↦ (P N_e).real
      {ω | (fun i j ↦ ensembleCovarianceMatrix (μ_ens N_e · ω) i j) ∉ U}) atTop (𝓝 0)
  refine tendsto_prob_pi_const fun i ↦ tendsto_prob_pi_const fun j ↦ ?_
  let γ : ℝ := ∫ z : EuclideanSpace ℝ (Fin dX),
    ((z i - μ_pred i) * (z j - μ_pred j) - S_pred i j) ^ 2 ∂multivariateGaussian μ_pred S_pred
  have hMom := fun N_e n ↦ hasLaw_prod_eval_multivariateGaussian_moments hS (hLaw N_e n) i j
  have hInd_ij : ∀ N_e, Pairwise fun a b ↦
      IndepFun (fun ω ↦ (μ_ens N_e a ω i - μ_pred i) * (μ_ens N_e a ω j - μ_pred j))
        (fun ω ↦ (μ_ens N_e b ω i - μ_pred i) * (μ_ens N_e b ω j - μ_pred j)) (P N_e) := by
    intro N_e a b hab
    have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin dX) ↦
        (z i - μ_pred i) * (z j - μ_pred j)) := by fun_prop
    exact (hIndep N_e hab).comp hmeas hmeas
  have hSampleProb := tendsto_prob_sampleMean_of_iid
    (fun N_e n ω ↦ (μ_ens N_e n ω i - μ_pred i) * (μ_ens N_e n ω j - μ_pred j))
    (S_pred i j) γ (fun N_e n ↦ (hMom N_e n).1) (fun N_e n ↦ (hMom N_e n).2.1) hInd_ij
    (fun N_e n ↦ (hMom N_e n).2.2.le)
  have hTuple := tendsto_prob_prodMk_const hScaleProb
    (tendsto_prob_prodMk_const hSampleProb hMeanProb)
  let φ : ℝ × ℝ × (Fin dX → ℝ) → ℝ := fun q ↦
    q.1 * (q.2.1 - (q.2.2 i - μ_pred i) * (q.2.2 j - μ_pred j))
  have hφ_cont : ContinuousAt φ (1, S_pred i j, μ_pred.ofLp) := by
    change ContinuousAt (fun q : ℝ × ℝ × (Fin dX → ℝ) ↦
      q.1 * (q.2.1 - (q.2.2 i - μ_pred.ofLp i) * (q.2.2 j - μ_pred.ofLp j))) _
    fun_prop
  have hφ_val : φ (1, S_pred i j, μ_pred.ofLp) = S_pred i j := by
    simp [φ]
  have hMap := tendsto_prob_continuousAt_const hTuple hφ_cont
  rw [hφ_val] at hMap
  refine tendsto_prob_congr_eventually ?_ hMap
  filter_upwards [eventually_ge_atTop 2] with N_e hN ω
  have hN1 : (N_e : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N_e : ℝ) := by exact_mod_cast hN
    linarith
  have hN0 : (N_e : ℝ) ≠ 0 := by positivity
  simp only [φ, ensembleCovarianceMatrix_apply]
  set xbar := ensembleMean (μ_ens N_e · ω)
  have hsum_i : ∑ n : Fin N_e, (μ_ens N_e n ω i - μ_pred i) =
      (N_e : ℝ) * (xbar i - μ_pred i) := by
    simp only [xbar, ensembleMean_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hN0, one_mul]
  have hsum_j : ∑ n : Fin N_e, (μ_ens N_e n ω j - μ_pred j) =
      (N_e : ℝ) * (xbar j - μ_pred j) := by
    simp only [xbar, ensembleMean_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hN0, one_mul]
  have hCenter : ∑ n : Fin N_e, (μ_ens N_e n ω i - xbar i) * (μ_ens N_e n ω j - xbar j) =
      (∑ n : Fin N_e, (μ_ens N_e n ω i - μ_pred i) * (μ_ens N_e n ω j - μ_pred j)) -
        (N_e : ℝ) * ((xbar i - μ_pred i) * (xbar j - μ_pred j)) := by
    have hpt : ∀ n : Fin N_e,
        (μ_ens N_e n ω i - xbar i) * (μ_ens N_e n ω j - xbar j) =
          (μ_ens N_e n ω i - μ_pred i) * (μ_ens N_e n ω j - μ_pred j) -
            (μ_ens N_e n ω i - μ_pred i) * (xbar j - μ_pred j) -
            (xbar i - μ_pred i) * (μ_ens N_e n ω j - μ_pred j) +
            (xbar i - μ_pred i) * (xbar j - μ_pred j) := fun n ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hsum_i, hsum_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [hCenter]
  field_simp [hN0, hN1]

private lemma cross_prod_moments_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {m σX σY : ℝ}
    (hX : MemLp X 2 P ∧ ∫ ω, X ω ∂P = m ∧ ∫ ω, (X ω - m) ^ 2 ∂P = σX)
    (hY : MemLp Y 2 P ∧ ∫ ω, Y ω ∂P = 0 ∧ ∫ ω, (Y ω - 0) ^ 2 ∂P = σY)
    (hInd : IndepFun (fun ω ↦ X ω - m) Y P) :
    MemLp (fun ω ↦ (X ω - m) * Y ω) 2 P ∧
      ∫ ω, (X ω - m) * Y ω ∂P = 0 ∧
      ∫ ω, ((X ω - m) * Y ω - 0) ^ 2 ∂P ≤ σX * σY := by
  have h1 : MemLp (fun ω ↦ X ω - m) 2 P := hX.1.sub (memLp_const _)
  have h2 : MemLp Y 2 P := hY.1
  have h1_sq : Integrable (fun ω ↦ (X ω - m) ^ 2) P := by
    simpa only [Real.norm_eq_abs, sq_abs] using h1.integrable_sq
  have h2_sq : Integrable (fun ω ↦ Y ω ^ 2) P := by
    simpa only [Real.norm_eq_abs, sq_abs] using h2.integrable_sq
  have hind_sq : IndepFun (fun ω ↦ (X ω - m) ^ 2) (fun ω ↦ Y ω ^ 2) P :=
    hInd.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hsq_eq : (fun ω ↦ ((X ω - m) * Y ω) ^ 2) = fun ω ↦ (X ω - m) ^ 2 * Y ω ^ 2 := by
    ext ω; ring
  have hsq_int : Integrable (fun ω ↦ ((X ω - m) * Y ω) ^ 2) P := by
    rw [hsq_eq]
    exact hind_sq.integrable_mul h1_sq h2_sq
  have hae : AEStronglyMeasurable (fun ω ↦ (X ω - m) * Y ω) P :=
    h1.aestronglyMeasurable.mul h2.aestronglyMeasurable
  refine ⟨(memLp_two_iff_integrable_sq hae).mpr hsq_int, ?_, ?_⟩
  · rw [hInd.integral_fun_mul_eq_mul_integral h1.aestronglyMeasurable h2.aestronglyMeasurable,
      hY.2.1, mul_zero]
  · have hsq_eq0 : (fun ω ↦ ((X ω - m) * Y ω - 0) ^ 2) = fun ω ↦ (X ω - m) ^ 2 * Y ω ^ 2 := by
      ext ω; ring
    have hY_sq_val : ∫ ω, Y ω ^ 2 ∂P = σY := by simpa only [sub_zero] using hY.2.2
    rw [hsq_eq0, hind_sq.integral_fun_mul_eq_mul_integral (h1.aestronglyMeasurable.pow 2)
      (h2.aestronglyMeasurable.pow 2), hX.2.2, hY_sq_val]

/-- Vanishing in probability of the ensemble-perturbation cross-covariance
`enkfCrossCov (μ_ens N_e · ω) (w_ens N_e · ω)` as `N_e → ∞` when `(μ_ens, w_ens)` forms an
independent family of `N(μ_pred, S_pred)` and `N(0, R_obs)` samples. -/
theorem tendsto_prob_enkfCrossCov_zero {dX dY : ℕ}
    {Ω : ℕ → Type*} [∀ N_e, MeasurableSpace (Ω N_e)]
    {P : ∀ N_e, Measure (Ω N_e)} [∀ N_e, IsProbabilityMeasure (P N_e)]
    {μ_ens : ∀ N_e, Fin N_e → Ω N_e → Fin dX → ℝ}
    {w_ens : ∀ N_e, Fin N_e → Ω N_e → Fin dY → ℝ}
    {μ_pred : EuclideanSpace ℝ (Fin dX)}
    {S_pred : Matrix (Fin dX) (Fin dX) ℝ} {R_obs : Matrix (Fin dY) (Fin dY) ℝ}
    (hS : S_pred.PosSemidef) (hR : R_obs.PosSemidef)
    (hLaw_μ : ∀ N_e n,
      HasLaw (fun ω ↦ WithLp.toLp 2 (μ_ens N_e n ω))
        (multivariateGaussian μ_pred S_pred) (P N_e))
    (hLaw_w : ∀ N_e n,
      HasLaw (fun ω ↦ WithLp.toLp 2 (w_ens N_e n ω))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin dY)) R_obs) (P N_e))
    (hIndep : ∀ N_e, iIndepFun (Sum.elim
      (fun n ω ↦ (Sum.inl (WithLp.toLp 2 (μ_ens N_e n ω)) :
        EuclideanSpace ℝ (Fin dX) ⊕ EuclideanSpace ℝ (Fin dY)))
      (fun n ω ↦ Sum.inr (WithLp.toLp 2 (w_ens N_e n ω)))) (P N_e)) :
    ∀ U ∈ 𝓝 (0 : Matrix (Fin dX) (Fin dY) ℝ),
      Tendsto (fun N_e ↦ (P N_e).real {ω | enkfCrossCov (μ_ens N_e · ω) (w_ens N_e · ω) ∉ U})
        atTop (𝓝 0) := by
  have hInd_μ : ∀ N_e, Pairwise fun a b ↦
      IndepFun (fun ω ↦ WithLp.toLp 2 (μ_ens N_e a ω))
        (fun ω ↦ WithLp.toLp 2 (μ_ens N_e b ω)) (P N_e) := by
    intro N_e a b hab
    have hind := (hIndep N_e).indepFun (i := Sum.inl a) (j := Sum.inl b) (by simp [hab])
    have hproj : Measurable (Sum.elim id (fun _ : EuclideanSpace ℝ (Fin dY) ↦
        (0 : EuclideanSpace ℝ (Fin dX)))) := by fun_prop
    exact hind.comp hproj hproj
  have hInd_w : ∀ N_e, Pairwise fun a b ↦
      IndepFun (fun ω ↦ WithLp.toLp 2 (w_ens N_e a ω))
        (fun ω ↦ WithLp.toLp 2 (w_ens N_e b ω)) (P N_e) := by
    intro N_e a b hab
    have hind := (hIndep N_e).indepFun (i := Sum.inr a) (j := Sum.inr b) (by simp [hab])
    have hproj : Measurable (Sum.elim (fun _ : EuclideanSpace ℝ (Fin dX) ↦
        (0 : EuclideanSpace ℝ (Fin dY))) id) := by fun_prop
    exact hind.comp hproj hproj
  have hMean_μ := tendsto_prob_ensembleMean_multivariateGaussian hS hLaw_μ hInd_μ
  have hMean_w : ∀ U ∈ 𝓝 (0 : Fin dY → ℝ),
      Tendsto (fun N_e ↦ (P N_e).real {ω | ensembleMean (w_ens N_e · ω) ∉ U})
        atTop (𝓝 0) := by
    simpa only [WithLp.ofLp_zero] using
      tendsto_prob_ensembleMean_multivariateGaussian hR hLaw_w hInd_w
  have hScale_lim : Tendsto (fun N_e : ℕ ↦ (N_e : ℝ) / ((N_e : ℝ) - 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun N_e : ℕ ↦ (N_e : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hdiv : Tendsto (fun N_e : ℕ ↦ 1 / (1 - (N_e : ℝ)⁻¹)) atTop (𝓝 (1 / (1 - 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub hinv) (by norm_num)
    simp only [sub_zero, div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N_e hN
    have hN0 : (N_e : ℝ) ≠ 0 := by positivity
    field_simp [hN0]
  have hScaleProb : ∀ U ∈ 𝓝 (1 : ℝ),
      Tendsto (fun N_e ↦ (P N_e).real {ω : Ω N_e | ((N_e : ℝ) / ((N_e : ℝ) - 1)) ∉ U})
        atTop (𝓝 0) :=
    tendsto_prob_const_of_tendsto hScale_lim
  change ∀ U ∈ 𝓝 (fun (_ : Fin dX) (_ : Fin dY) ↦ (0 : ℝ)),
    Tendsto (fun N_e ↦ (P N_e).real
      {ω | (fun i j ↦ enkfCrossCov (μ_ens N_e · ω) (w_ens N_e · ω) i j) ∉ U}) atTop (𝓝 0)
  refine tendsto_prob_pi_const fun i ↦ tendsto_prob_pi_const fun j ↦ ?_
  have hMom_μ := fun N_e n ↦ hasLaw_eval_multivariateGaussian_moments hS (hLaw_μ N_e n) i
  have hMom_w := fun N_e n ↦ hasLaw_eval_multivariateGaussian_moments hR (hLaw_w N_e n) j
  have hInd_pair : ∀ N_e, Pairwise fun a b ↦
      IndepFun (fun ω ↦ (μ_ens N_e a ω i - μ_pred i) * w_ens N_e a ω j)
        (fun ω ↦ (μ_ens N_e b ω i - μ_pred i) * w_ens N_e b ω j) (P N_e) := by
    intro N_e a b hab
    have hmeas_sum : ∀ s : Fin N_e ⊕ Fin N_e, AEMeasurable (Sum.elim
        (fun n ω ↦ (Sum.inl (WithLp.toLp 2 (μ_ens N_e n ω)) :
          EuclideanSpace ℝ (Fin dX) ⊕ EuclideanSpace ℝ (Fin dY)))
        (fun n ω ↦ Sum.inr (WithLp.toLp 2 (w_ens N_e n ω))) s) (P N_e) := by
      rintro (n | n)
      · exact measurable_inl.comp_aemeasurable (hLaw_μ N_e n).aemeasurable
      · exact measurable_inr.comp_aemeasurable (hLaw_w N_e n).aemeasurable
    have hind := (hIndep N_e).indepFun_prodMk_prodMk₀ hmeas_sum
      (Sum.inl a) (Sum.inr a) (Sum.inl b) (Sum.inr b)
      (by simp [hab]) (by simp) (by simp) (by simp [hab])
    have hproj : Measurable (fun p :
        (EuclideanSpace ℝ (Fin dX) ⊕ EuclideanSpace ℝ (Fin dY)) ×
        (EuclideanSpace ℝ (Fin dX) ⊕ EuclideanSpace ℝ (Fin dY)) ↦
        (Sum.elim (fun x ↦ x i - μ_pred i) (fun _ ↦ 0) p.1) *
          (Sum.elim (fun _ ↦ 0) (fun y ↦ y j) p.2)) := by
      fun_prop
    exact hind.comp hproj hproj
  have hInd_same : ∀ N_e n,
      IndepFun (fun ω ↦ μ_ens N_e n ω i - μ_pred i) (fun ω ↦ w_ens N_e n ω j) (P N_e) := by
    intro N_e n
    have hind := (hIndep N_e).indepFun (i := Sum.inl n) (j := Sum.inr n) (by simp)
    have hproj1 : Measurable (Sum.elim (fun x : EuclideanSpace ℝ (Fin dX) ↦ x i - μ_pred i)
        (fun _ : EuclideanSpace ℝ (Fin dY) ↦ (0 : ℝ))) := by fun_prop
    have hproj2 : Measurable (Sum.elim (fun _ : EuclideanSpace ℝ (Fin dX) ↦ (0 : ℝ))
        (fun y : EuclideanSpace ℝ (Fin dY) ↦ y j)) := by fun_prop
    exact hind.comp hproj1 hproj2
  have hCrossMom := fun N_e n ↦ cross_prod_moments_of_indep (hMom_μ N_e n)
    ⟨(hMom_w N_e n).1, by simpa using (hMom_w N_e n).2.1, by simpa using (hMom_w N_e n).2.2⟩
    (hInd_same N_e n)
  have hSampleProb := tendsto_prob_sampleMean_of_iid
    (fun N_e n ω ↦ (μ_ens N_e n ω i - μ_pred i) * w_ens N_e n ω j)
    0 (S_pred i i * R_obs j j) (fun N_e n ↦ (hCrossMom N_e n).1)
    (fun N_e n ↦ (hCrossMom N_e n).2.1) hInd_pair (fun N_e n ↦ (hCrossMom N_e n).2.2)
  have hTuple := tendsto_prob_prodMk_const hScaleProb
    (tendsto_prob_prodMk_const hSampleProb (tendsto_prob_prodMk_const hMean_μ hMean_w))
  let φ : ℝ × ℝ × (Fin dX → ℝ) × (Fin dY → ℝ) → ℝ := fun q ↦
    q.1 * (q.2.1 - (q.2.2.1 i - μ_pred i) * q.2.2.2 j)
  have hφ_cont : ContinuousAt φ (1, 0, μ_pred.ofLp, 0) := by
    change ContinuousAt (fun q : ℝ × ℝ × (Fin dX → ℝ) × (Fin dY → ℝ) ↦
      q.1 * (q.2.1 - (q.2.2.1 i - μ_pred.ofLp i) * q.2.2.2 j)) _
    fun_prop
  have hφ_val : φ (1, 0, μ_pred.ofLp, 0) = 0 := by simp [φ]
  have hMap := tendsto_prob_continuousAt_const hTuple hφ_cont
  rw [hφ_val] at hMap
  refine tendsto_prob_congr_eventually ?_ hMap
  filter_upwards [eventually_ge_atTop 2] with N_e hN ω
  have hN1 : (N_e : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N_e : ℝ) := by exact_mod_cast hN
    linarith
  have hN0 : (N_e : ℝ) ≠ 0 := by positivity
  simp only [φ, enkfCrossCov_apply]
  set μbar := ensembleMean (μ_ens N_e · ω)
  set wbar := ensembleMean (w_ens N_e · ω)
  have hsum_μ : ∑ n : Fin N_e, (μ_ens N_e n ω i - μ_pred i) =
      (N_e : ℝ) * (μbar i - μ_pred i) := by
    simp only [μbar, ensembleMean_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hN0, one_mul]
  have hsum_w : ∑ n : Fin N_e, w_ens N_e n ω j = (N_e : ℝ) * wbar j := by
    simp only [wbar, ensembleMean_apply, ← mul_assoc, mul_inv_cancel₀ hN0, one_mul]
  have hCenter : ∑ n : Fin N_e, (μ_ens N_e n ω i - μbar i) * (w_ens N_e n ω j - wbar j) =
      (∑ n : Fin N_e, (μ_ens N_e n ω i - μ_pred i) * w_ens N_e n ω j) -
        (N_e : ℝ) * ((μbar i - μ_pred i) * wbar j) := by
    have hpt : ∀ n : Fin N_e,
        (μ_ens N_e n ω i - μbar i) * (w_ens N_e n ω j - wbar j) =
          (μ_ens N_e n ω i - μ_pred i) * w_ens N_e n ω j -
            (μ_ens N_e n ω i - μ_pred i) * wbar j -
            (μbar i - μ_pred i) * w_ens N_e n ω j +
            (μbar i - μ_pred i) * wbar j := fun n ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hsum_μ, hsum_w, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [hCenter]
  field_simp [hN0, hN1]

end ConvergenceInProbability

/-! ### Section 4: EnKF Consistency and Bayesian Posterior Correspondence -/

section FilteringCorrespondence

private lemma continuousAt_matrix_mul {X m n p : Type*} [TopologicalSpace X]
    [Fintype n] {A : X → Matrix m n ℝ} {B : X → Matrix n p ℝ} {x : X}
    (hA : ContinuousAt A x) (hB : ContinuousAt B x) :
    ContinuousAt (fun y ↦ A y * B y) x :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.comp (hA.prodMk hB)

private lemma continuousAt_matrix_mulVec {X m n : Type*} [TopologicalSpace X]
    [Fintype n] {A : X → Matrix m n ℝ} {v : X → n → ℝ} {x : X}
    (hA : ContinuousAt A x) (hv : ContinuousAt v x) :
    ContinuousAt (fun y ↦ A y *ᵥ v y) x :=
  (continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp (hA.prodMk hv)

private lemma continuousAt_matrix_transpose {X m n : Type*} [TopologicalSpace X]
    {A : X → Matrix m n ℝ} {x : X} (hA : ContinuousAt A x) :
    ContinuousAt (fun y ↦ (A y)ᵀ) x :=
  continuous_id.matrix_transpose.continuousAt.comp hA

/-- Consistency of the EnKF correction step (triangular-array / varying-space form):
under `errCov.PosSemidef`, `Γ.PosDef`, and `S_pred.PosSemidef`, for i.i.d. prior ensemble
members `μ_ens` distributed as `N(μ_pred, S_pred)` and mutually independent observation
perturbations `w_ens` distributed as `N(0, H * errCov * Hᵀ + Γ)`, both the analysis mean
`enkfAnalysisMean` and sample covariance `enkfAnalysisCov` converge in probability as `N_e → ∞` to
the exact Gaussian Bayesian posterior mean `gaussianBayesMean` and covariance `gaussianBayesCov`. -/
theorem tendsto_prob_enkfAnalysisMean_and_enkfAnalysisCov {dX dY : ℕ}
    (H : Matrix (Fin dY) (Fin dX) ℝ)
    {errCov : Matrix (Fin dX) (Fin dX) ℝ} (hErr : errCov.PosSemidef)
    {Γ : Matrix (Fin dY) (Fin dY) ℝ} (hΓ : Γ.PosDef)
    (μ_pred : EuclideanSpace ℝ (Fin dX))
    {S_pred : Matrix (Fin dX) (Fin dX) ℝ} (hS : S_pred.PosSemidef)
    (xNum : EuclideanSpace ℝ (Fin dX)) (yObs : EuclideanSpace ℝ (Fin dY))
    {Ω : ℕ → Type*} [∀ N_e, MeasurableSpace (Ω N_e)]
    {P : ∀ N_e, Measure (Ω N_e)} [∀ N_e, IsProbabilityMeasure (P N_e)]
    {μ_ens : ∀ N_e, Fin N_e → Ω N_e → Fin dX → ℝ}
    {w_ens : ∀ N_e, Fin N_e → Ω N_e → Fin dY → ℝ}
    (hLaw_μ : ∀ N_e n,
      HasLaw (fun ω ↦ WithLp.toLp 2 (μ_ens N_e n ω))
        (multivariateGaussian μ_pred S_pred) (P N_e))
    (hLaw_w : ∀ N_e n,
      HasLaw (fun ω ↦ WithLp.toLp 2 (w_ens N_e n ω))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin dY)) (H * errCov * Hᵀ + Γ))
        (P N_e))
    (hIndep : ∀ N_e, iIndepFun (Sum.elim
      (fun n ω ↦ (Sum.inl (WithLp.toLp 2 (μ_ens N_e n ω)) :
        EuclideanSpace ℝ (Fin dX) ⊕ EuclideanSpace ℝ (Fin dY)))
      (fun n ω ↦ Sum.inr (WithLp.toLp 2 (w_ens N_e n ω)))) (P N_e)) :
    (∀ U ∈ 𝓝 (gaussianBayesMean H μ_pred S_pred (H.toEuclideanLin xNum)
          (H * errCov * Hᵀ + Γ) yObs).ofLp,
        Tendsto (fun N_e ↦ (P N_e).real
          {ω | enkfAnalysisMean H errCov Γ yObs.ofLp xNum.ofLp
            (μ_ens N_e · ω) (w_ens N_e · ω) ∉ U}) atTop (𝓝 0)) ∧
      (∀ V ∈ 𝓝 (gaussianBayesCov H S_pred (H * errCov * Hᵀ + Γ)),
        Tendsto (fun N_e ↦ (P N_e).real
          {ω | enkfAnalysisCov H errCov Γ yObs.ofLp xNum.ofLp
            (μ_ens N_e · ω) (w_ens N_e · ω) ∉ V}) atTop (𝓝 0)) := by
  have hR_pd : (H * errCov * Hᵀ + Γ).PosDef := posDef_kalmanInnovCov H hErr hΓ
  have hInd_μ : ∀ N_e, Pairwise fun a b ↦
      IndepFun (fun ω ↦ WithLp.toLp 2 (μ_ens N_e a ω))
        (fun ω ↦ WithLp.toLp 2 (μ_ens N_e b ω)) (P N_e) := by
    intro N_e a b hab
    have hind := (hIndep N_e).indepFun (i := Sum.inl a) (j := Sum.inl b) (by simp [hab])
    have hproj : Measurable (Sum.elim id (fun _ : EuclideanSpace ℝ (Fin dY) ↦
        (0 : EuclideanSpace ℝ (Fin dX)))) := by fun_prop
    exact hind.comp hproj hproj
  have hInd_w : ∀ N_e, Pairwise fun a b ↦
      IndepFun (fun ω ↦ WithLp.toLp 2 (w_ens N_e a ω))
        (fun ω ↦ WithLp.toLp 2 (w_ens N_e b ω)) (P N_e) := by
    intro N_e a b hab
    have hind := (hIndep N_e).indepFun (i := Sum.inr a) (j := Sum.inr b) (by simp [hab])
    have hproj : Measurable (Sum.elim (fun _ : EuclideanSpace ℝ (Fin dX) ↦
        (0 : EuclideanSpace ℝ (Fin dY))) id) := by fun_prop
    exact hind.comp hproj hproj
  have hMean_μ := tendsto_prob_ensembleMean_multivariateGaussian hS hLaw_μ hInd_μ
  have hMean_w : ∀ U ∈ 𝓝 (0 : Fin dY → ℝ),
      Tendsto (fun N_e ↦ (P N_e).real {ω | ensembleMean (w_ens N_e · ω) ∉ U})
        atTop (𝓝 0) := by
    simpa only [WithLp.ofLp_zero] using
      tendsto_prob_ensembleMean_multivariateGaussian hR_pd.posSemidef hLaw_w hInd_w
  have hCov_μ := tendsto_prob_ensembleCovarianceMatrix_multivariateGaussian hS hLaw_μ hInd_μ
  have hCov_w := tendsto_prob_ensembleCovarianceMatrix_multivariateGaussian hR_pd.posSemidef
    hLaw_w hInd_w
  have hCross := tendsto_prob_enkfCrossCov_zero hS hR_pd.posSemidef hLaw_μ hLaw_w hIndep
  have hTuple := tendsto_prob_prodMk_const hMean_μ
    (tendsto_prob_prodMk_const hMean_w
      (tendsto_prob_prodMk_const hCov_μ (tendsto_prob_prodMk_const hCov_w hCross)))
  let c₀ : (Fin dX → ℝ) × (Fin dY → ℝ) × Matrix (Fin dX) (Fin dX) ℝ ×
      Matrix (Fin dY) (Fin dY) ℝ × Matrix (Fin dX) (Fin dY) ℝ :=
    (μ_pred.ofLp, 0, S_pred, H * errCov * Hᵀ + Γ, 0)
  let K_fn : Matrix (Fin dX) (Fin dX) ℝ → Matrix (Fin dX) (Fin dY) ℝ :=
    fun P_ens ↦ enkfGain H errCov Γ P_ens
  let φMean : (Fin dX → ℝ) × (Fin dY → ℝ) × Matrix (Fin dX) (Fin dX) ℝ ×
      Matrix (Fin dY) (Fin dY) ℝ × Matrix (Fin dX) (Fin dY) ℝ → (Fin dX → ℝ) :=
    fun q ↦ q.1 + (K_fn q.2.2.1).mulVec (yObs.ofLp + q.2.1 - H.mulVec (xNum.ofLp + q.1))
  let φCov : (Fin dX → ℝ) × (Fin dY → ℝ) × Matrix (Fin dX) (Fin dX) ℝ ×
      Matrix (Fin dY) (Fin dY) ℝ × Matrix (Fin dX) (Fin dY) ℝ → Matrix (Fin dX) (Fin dX) ℝ :=
    fun q ↦
      (1 - K_fn q.2.2.1 * H) * q.2.2.1 * (1 - K_fn q.2.2.1 * H)ᵀ +
        K_fn q.2.2.1 * q.2.2.2.1 * (K_fn q.2.2.1)ᵀ +
        (1 - K_fn q.2.2.1 * H) * q.2.2.2.2 * (K_fn q.2.2.1)ᵀ +
        K_fn q.2.2.1 * (q.2.2.2.2)ᵀ * (1 - K_fn q.2.2.1 * H)ᵀ
  have hK_cont : ContinuousAt K_fn S_pred := by
    have hInnov_cont : Continuous (fun P_ens : Matrix (Fin dX) (Fin dX) ℝ ↦
        enkfInnovCov H errCov Γ P_ens) := by
      simp_rw [enkfInnovCov_def]
      fun_prop
    have hInv_cont : ContinuousAt (fun P_ens : Matrix (Fin dX) (Fin dX) ℝ ↦
        (enkfInnovCov H errCov Γ P_ens)⁻¹) S_pred :=
      ContinuousAt.matrix_inv hInnov_cont.continuousAt
        (det_enkfInnovCov_pos H hS hErr hΓ).ne'
    have hPH_cont : ContinuousAt (fun P_ens : Matrix (Fin dX) (Fin dX) ℝ ↦ P_ens * Hᵀ) S_pred := by
      fun_prop
    exact continuousAt_matrix_mul hPH_cont hInv_cont
  have hK_comp : ContinuousAt (fun q : (Fin dX → ℝ) × (Fin dY → ℝ) × Matrix (Fin dX) (Fin dX) ℝ ×
      Matrix (Fin dY) (Fin dY) ℝ × Matrix (Fin dX) (Fin dY) ℝ ↦ K_fn q.2.2.1) c₀ := by
    have hp : Continuous (fun q : (Fin dX → ℝ) × (Fin dY → ℝ) × Matrix (Fin dX) (Fin dX) ℝ ×
        Matrix (Fin dY) (Fin dY) ℝ × Matrix (Fin dX) (Fin dY) ℝ ↦ q.2.2.1) := by fun_prop
    exact ContinuousAt.comp (g := K_fn) hK_cont hp.continuousAt
  have hMean_cont : ContinuousAt φMean c₀ := by
    have hArg : ContinuousAt (fun q : (Fin dX → ℝ) × (Fin dY → ℝ) × Matrix (Fin dX) (Fin dX) ℝ ×
        Matrix (Fin dY) (Fin dY) ℝ × Matrix (Fin dX) (Fin dY) ℝ ↦
        yObs.ofLp + q.2.1 - H.mulVec (xNum.ofLp + q.1)) c₀ := by fun_prop
    exact (continuous_fst.continuousAt).add (continuousAt_matrix_mulVec hK_comp hArg)
  have hCov_cont : ContinuousAt φCov c₀ := by
    have hM : ContinuousAt (fun q : (Fin dX → ℝ) × (Fin dY → ℝ) × Matrix (Fin dX) (Fin dX) ℝ ×
        Matrix (Fin dY) (Fin dY) ℝ × Matrix (Fin dX) (Fin dY) ℝ ↦
        1 - K_fn q.2.2.1 * H) c₀ :=
      continuousAt_const.sub (continuousAt_matrix_mul hK_comp continuousAt_const)
    have hMt := continuousAt_matrix_transpose hM
    have hKt := continuousAt_matrix_transpose hK_comp
    have hPμ : ContinuousAt (fun q : (Fin dX → ℝ) × (Fin dY → ℝ) × Matrix (Fin dX) (Fin dX) ℝ ×
        Matrix (Fin dY) (Fin dY) ℝ × Matrix (Fin dX) (Fin dY) ℝ ↦ q.2.2.1) c₀ := by
      fun_prop
    have hPw : ContinuousAt (fun q : (Fin dX → ℝ) × (Fin dY → ℝ) × Matrix (Fin dX) (Fin dX) ℝ ×
        Matrix (Fin dY) (Fin dY) ℝ × Matrix (Fin dX) (Fin dY) ℝ ↦ q.2.2.2.1) c₀ := by
      fun_prop
    have hC : ContinuousAt (fun q : (Fin dX → ℝ) × (Fin dY → ℝ) × Matrix (Fin dX) (Fin dX) ℝ ×
        Matrix (Fin dY) (Fin dY) ℝ × Matrix (Fin dX) (Fin dY) ℝ ↦ q.2.2.2.2) c₀ := by
      fun_prop
    have hCt := continuousAt_matrix_transpose hC
    have hA : ContinuousAt (fun q ↦ (1 - K_fn q.2.2.1 * H) * q.2.2.1 *
        (1 - K_fn q.2.2.1 * H)ᵀ) c₀ :=
      continuousAt_matrix_mul (continuousAt_matrix_mul hM hPμ) hMt
    have hB : ContinuousAt (fun q ↦ K_fn q.2.2.1 * q.2.2.2.1 * (K_fn q.2.2.1)ᵀ) c₀ :=
      continuousAt_matrix_mul (continuousAt_matrix_mul hK_comp hPw) hKt
    have hC1 : ContinuousAt (fun q ↦ (1 - K_fn q.2.2.1 * H) * q.2.2.2.2 *
        (K_fn q.2.2.1)ᵀ) c₀ :=
      continuousAt_matrix_mul (continuousAt_matrix_mul hM hC) hKt
    have hC2 : ContinuousAt (fun q ↦ K_fn q.2.2.1 * (q.2.2.2.2)ᵀ *
        (1 - K_fn q.2.2.1 * H)ᵀ) c₀ :=
      continuousAt_matrix_mul (continuousAt_matrix_mul hK_comp hCt) hMt
    exact ((hA.add hB).add hC1).add hC2
  have hMean_val : φMean c₀ = (gaussianBayesMean H μ_pred S_pred (H.toEuclideanLin xNum)
      (H * errCov * Hᵀ + Γ) yObs).ofLp := by
    ext r
    simp only [φMean, c₀, K_fn, enkfGain_eq_gaussianBayesGain, gaussianBayesMean_apply]
    have hLin : (H.toEuclideanLin xNum).ofLp = H.mulVec xNum.ofLp := by
      simpa only [Matrix.toEuclideanLin, Matrix.toLin'_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2) H xNum
    have hVec : (yObs.ofLp + 0 - H.mulVec (xNum.ofLp + μ_pred.ofLp)) =
        (yObs - H.toEuclideanLin μ_pred - H.toEuclideanLin xNum).ofLp := by
      ext j
      simp only [WithLp.ofLp_sub, Pi.sub_apply, add_zero]
      have hLin_μ : (H.toEuclideanLin μ_pred).ofLp = H.mulVec μ_pred.ofLp := by
        simpa only [Matrix.toEuclideanLin, Matrix.toLin'_apply] using
          Matrix.ofLp_toLpLin (p := 2) (q := 2) H μ_pred
      rw [hLin, hLin_μ, Matrix.mulVec_add]
      simp only [Pi.add_apply]
      ring
    have hK_mul :
        ((gaussianBayesGain H S_pred (H * errCov * Hᵀ + Γ)).toEuclideanLin
          (yObs - H.toEuclideanLin μ_pred - H.toEuclideanLin xNum)).ofLp =
        (gaussianBayesGain H S_pred (H * errCov * Hᵀ + Γ)).mulVec
          (yObs - H.toEuclideanLin μ_pred - H.toEuclideanLin xNum).ofLp := by
      simpa only [Matrix.toEuclideanLin, Matrix.toLin'_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2)
          (gaussianBayesGain H S_pred (H * errCov * Hᵀ + Γ))
          (yObs - H.toEuclideanLin μ_pred - H.toEuclideanLin xNum)
    rw [Pi.add_apply, hVec]
    change μ_pred.ofLp r + ((gaussianBayesGain H S_pred (H * errCov * Hᵀ + Γ)).mulVec
        (yObs - H.toEuclideanLin μ_pred - H.toEuclideanLin xNum).ofLp) r =
      μ_pred.ofLp r + ((gaussianBayesGain H S_pred (H * errCov * Hᵀ + Γ)).toEuclideanLin
        (yObs - H.toEuclideanLin μ_pred - H.toEuclideanLin xNum)).ofLp r
    rw [hK_mul]
  have hCov_val : φCov c₀ = gaussianBayesCov H S_pred (H * errCov * Hᵀ + Γ) := by
    simp only [φCov, c₀, K_fn, enkfGain_eq_kalmanFilterGain, gaussianBayesCov_def,
      Matrix.mul_zero, Matrix.transpose_zero, Matrix.zero_mul, add_zero]
    exact (kalmanMeasUpdateCov_eq_joseph H hS hR_pd).symm
  refine ⟨?_, ?_⟩
  · have hMapMean := tendsto_prob_continuousAt_const hTuple hMean_cont
    rw [hMean_val] at hMapMean
    refine tendsto_prob_congr_eventually ?_ hMapMean
    filter_upwards [eventually_ge_atTop 1] with N_e hN ω
    exact (enkfAnalysisMean_eq hN H errCov Γ yObs.ofLp xNum.ofLp
      (μ_ens N_e · ω) (w_ens N_e · ω)).symm
  · have hMapCov := tendsto_prob_continuousAt_const hTuple hCov_cont
    rw [hCov_val] at hMapCov
    refine tendsto_prob_congr_eventually ?_ hMapCov
    filter_upwards [eventually_ge_atTop 2] with N_e hN ω
    exact (enkfAnalysisCov_eq hN H errCov Γ yObs.ofLp xNum.ofLp
      (μ_ens N_e · ω) (w_ens N_e · ω)).symm

section SingleSpaceTendstoInMeasure

open scoped Matrix.Norms.Elementwise

/-- Single-space `TendstoInMeasure` corollary of
`tendsto_prob_enkfAnalysisMean_and_enkfAnalysisCov` for infinite mutually independent Gaussian
sequences `μ_seq : ℕ → Ω → Fin dX → ℝ` and `w_seq : ℕ → Ω → Fin dY → ℝ`. -/
theorem tendstoInMeasure_enkfAnalysisMean_and_enkfAnalysisCov {dX dY : ℕ}
    (H : Matrix (Fin dY) (Fin dX) ℝ)
    {errCov : Matrix (Fin dX) (Fin dX) ℝ} (hErr : errCov.PosSemidef)
    {Γ : Matrix (Fin dY) (Fin dY) ℝ} (hΓ : Γ.PosDef)
    (μ_pred : EuclideanSpace ℝ (Fin dX))
    {S_pred : Matrix (Fin dX) (Fin dX) ℝ} (hS : S_pred.PosSemidef)
    (xNum : EuclideanSpace ℝ (Fin dX)) (yObs : EuclideanSpace ℝ (Fin dY))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ_seq : ℕ → Ω → Fin dX → ℝ} {w_seq : ℕ → Ω → Fin dY → ℝ}
    (hLaw_μ : ∀ n,
      HasLaw (fun ω ↦ WithLp.toLp 2 (μ_seq n ω)) (multivariateGaussian μ_pred S_pred) P)
    (hLaw_w : ∀ n,
      HasLaw (fun ω ↦ WithLp.toLp 2 (w_seq n ω))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin dY)) (H * errCov * Hᵀ + Γ)) P)
    (hIndep : iIndepFun (Sum.elim
      (fun n ω ↦ (Sum.inl (WithLp.toLp 2 (μ_seq n ω)) :
        EuclideanSpace ℝ (Fin dX) ⊕ EuclideanSpace ℝ (Fin dY)))
      (fun n ω ↦ Sum.inr (WithLp.toLp 2 (w_seq n ω)))) P) :
    TendstoInMeasure P
      (fun N_e ω ↦ enkfAnalysisMean H errCov Γ yObs.ofLp xNum.ofLp
        (fun n : Fin N_e ↦ μ_seq n ω) (fun n : Fin N_e ↦ w_seq n ω))
      atTop
      (fun _ ↦ (gaussianBayesMean H μ_pred S_pred (H.toEuclideanLin xNum)
        (H * errCov * Hᵀ + Γ) yObs).ofLp) ∧
    TendstoInMeasure P
      (fun N_e ω ↦ enkfAnalysisCov H errCov Γ yObs.ofLp xNum.ofLp
        (fun n : Fin N_e ↦ μ_seq n ω) (fun n : Fin N_e ↦ w_seq n ω))
      atTop
      (fun _ ↦ gaussianBayesCov H S_pred (H * errCov * Hᵀ + Γ)) := by
  have hInd_fin : ∀ N_e, iIndepFun (Sum.elim
      (fun (n : Fin N_e) ω ↦ (Sum.inl (WithLp.toLp 2 (μ_seq n ω)) :
        EuclideanSpace ℝ (Fin dX) ⊕ EuclideanSpace ℝ (Fin dY)))
      (fun (n : Fin N_e) ω ↦ Sum.inr (WithLp.toLp 2 (w_seq n ω)))) P := by
    intro N_e
    have hinj : Function.Injective (Sum.map (Fin.val : Fin N_e → ℕ) (Fin.val : Fin N_e → ℕ)) :=
      Sum.map_injective.mpr ⟨Fin.val_injective, Fin.val_injective⟩
    convert hIndep.precomp hinj using 1
    funext s ω
    rcases s with n | n <;> rfl
  obtain ⟨hMean, hCov⟩ := tendsto_prob_enkfAnalysisMean_and_enkfAnalysisCov H hErr hΓ μ_pred hS
    xNum yObs (Ω := fun _ ↦ Ω) (P := fun _ ↦ P)
    (μ_ens := fun N_e n ω ↦ μ_seq n ω) (w_ens := fun N_e n ω ↦ w_seq n ω)
    (fun N_e n ↦ hLaw_μ n) (fun N_e n ↦ hLaw_w n) hInd_fin
  rw [tendsto_prob_nhds_iff_dist] at hMean
  rw [tendstoInMeasure_iff_measureReal_dist, tendstoInMeasure_iff_measureReal_dist]
  refine ⟨hMean, fun ε hε ↦ ?_⟩
  let A := gaussianBayesCov H S_pred (H * errCov * Hᵀ + Γ)
  let U : Set (Matrix (Fin dX) (Fin dX) ℝ) := {B | ∀ i j, B i j ∈ Metric.ball (A i j) ε}
  have hU_eq : U = ⋂ i : Fin dX, ⋂ j : Fin dX,
      (fun B : Matrix (Fin dX) (Fin dX) ℝ ↦ B i j) ⁻¹' Metric.ball (A i j) ε := by
    ext B
    simp [U]
  have hU_open : IsOpen U :=
    hU_eq ▸ isOpen_iInter_of_finite fun i ↦
      isOpen_iInter_of_finite fun j ↦ Metric.isOpen_ball.preimage (continuous_id.matrix_elem i j)
  have hU_mem : U ∈ @nhds (Matrix (Fin dX) (Fin dX) ℝ) instTopologicalSpaceMatrix A :=
    hU_open.mem_nhds fun i j ↦ Metric.mem_ball_self hε
  have hEq : ∀ N_e,
      {ω | ε ≤ dist (enkfAnalysisCov H errCov Γ yObs.ofLp xNum.ofLp
          (fun n : Fin N_e ↦ μ_seq n ω) (fun n : Fin N_e ↦ w_seq n ω)) A} =
      {ω | enkfAnalysisCov H errCov Γ yObs.ofLp xNum.ofLp
          (fun n : Fin N_e ↦ μ_seq n ω) (fun n : Fin N_e ↦ w_seq n ω) ∉ U} := by
    intro N_e
    ext ω
    simp only [Set.mem_ofPred_eq, dist_eq_norm, U, Metric.mem_ball, not_forall, not_lt]
    constructor
    · intro hle
      by_contra! hlt
      have hnorm : ‖enkfAnalysisCov H errCov Γ yObs.ofLp xNum.ofLp
          (fun n : Fin N_e ↦ μ_seq n ω) (fun n : Fin N_e ↦ w_seq n ω) - A‖ < ε :=
        (Matrix.norm_lt_iff hε).mpr fun i j ↦ by
          simpa only [Matrix.sub_apply, Real.norm_eq_abs, Real.dist_eq] using hlt i j
      exact not_lt_of_ge hle hnorm
    · rintro ⟨i, j, hij⟩
      have hle : ‖(enkfAnalysisCov H errCov Γ yObs.ofLp xNum.ofLp
          (fun n : Fin N_e ↦ μ_seq n ω) (fun n : Fin N_e ↦ w_seq n ω) - A) i j‖ ≤
          ‖enkfAnalysisCov H errCov Γ yObs.ofLp xNum.ofLp
            (fun n : Fin N_e ↦ μ_seq n ω) (fun n : Fin N_e ↦ w_seq n ω) - A‖ :=
        Matrix.norm_apply_le_norm _
      simpa only [Matrix.sub_apply, Real.norm_eq_abs, Real.dist_eq] using hij.trans hle
  refine (hCov U hU_mem).congr fun N_e ↦ ?_
  rw [hEq N_e]

end SingleSpaceTendstoInMeasure

/-- Explicit Bayesian posterior bridge for the EnKF correction step: for a latent state
`μ_state ~ N(μ_pred, S_pred)` and independent observation noise
`ε_obs ~ N(H xNum, H * errCov * Hᵀ + Γ)` forming `Y_obs = H μ_state + ε_obs`, for
`(P₀.map Y_obs)`-almost every observation `yObs`:
1. the conditional mean of `condDistrib μ_state Y_obs P₀ yObs` equals `gaussianBayesMean ... yObs`,
2. the conditional covariance matrix `TauCeti.covMatrix (condDistrib μ_state Y_obs P₀ yObs)`
   equals `gaussianBayesCov ...`, and
3. the EnKF analysis mean `enkfAnalysisMean` and sample covariance `enkfAnalysisCov` converge in
   probability to that exact conditional mean and conditional covariance matrix. -/
theorem enkfAnalysisMean_and_enkfAnalysisCov_limit_eq_condDistrib {dX dY : ℕ}
    (H : Matrix (Fin dY) (Fin dX) ℝ)
    {errCov : Matrix (Fin dX) (Fin dX) ℝ} (hErr : errCov.PosSemidef)
    {Γ : Matrix (Fin dY) (Fin dY) ℝ} (hΓ : Γ.PosDef)
    (μ_pred : EuclideanSpace ℝ (Fin dX))
    {S_pred : Matrix (Fin dX) (Fin dX) ℝ} (hS : S_pred.PosSemidef)
    (xNum : EuclideanSpace ℝ (Fin dX))
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsFiniteMeasure P₀]
    {μ_state : Ω₀ → EuclideanSpace ℝ (Fin dX)} {ε_obs : Ω₀ → EuclideanSpace ℝ (Fin dY)}
    (hState : HasLaw μ_state (multivariateGaussian μ_pred S_pred) P₀)
    (hObs : HasLaw ε_obs
      (multivariateGaussian (H.toEuclideanLin xNum) (H * errCov * Hᵀ + Γ)) P₀)
    (hStateInd : μ_state ⟂ᵢ[P₀] ε_obs)
    {Ω : ℕ → Type*} [∀ N_e, MeasurableSpace (Ω N_e)]
    {P : ∀ N_e, Measure (Ω N_e)} [∀ N_e, IsProbabilityMeasure (P N_e)]
    {μ_ens : ∀ N_e, Fin N_e → Ω N_e → Fin dX → ℝ}
    {w_ens : ∀ N_e, Fin N_e → Ω N_e → Fin dY → ℝ}
    (hLaw_μ : ∀ N_e n,
      HasLaw (fun ω ↦ WithLp.toLp 2 (μ_ens N_e n ω))
        (multivariateGaussian μ_pred S_pred) (P N_e))
    (hLaw_w : ∀ N_e n,
      HasLaw (fun ω ↦ WithLp.toLp 2 (w_ens N_e n ω))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin dY)) (H * errCov * Hᵀ + Γ))
        (P N_e))
    (hIndep : ∀ N_e, iIndepFun (Sum.elim
      (fun n ω ↦ (Sum.inl (WithLp.toLp 2 (μ_ens N_e n ω)) :
        EuclideanSpace ℝ (Fin dX) ⊕ EuclideanSpace ℝ (Fin dY)))
      (fun n ω ↦ Sum.inr (WithLp.toLp 2 (w_ens N_e n ω)))) (P N_e)) :
    ∀ᵐ yObs ∂(P₀.map (fun ω ↦ H.toEuclideanLin (μ_state ω) + ε_obs ω)),
      ∫ z, z ∂(condDistrib μ_state (fun ω ↦ H.toEuclideanLin (μ_state ω) + ε_obs ω) P₀ yObs) =
          gaussianBayesMean H μ_pred S_pred (H.toEuclideanLin xNum)
            (H * errCov * Hᵀ + Γ) yObs ∧
        TauCeti.covMatrix
            (condDistrib μ_state (fun ω ↦ H.toEuclideanLin (μ_state ω) + ε_obs ω) P₀ yObs) =
          gaussianBayesCov H S_pred (H * errCov * Hᵀ + Γ) ∧
        (∀ U ∈ 𝓝 (∫ z, z ∂(condDistrib μ_state
              (fun ω ↦ H.toEuclideanLin (μ_state ω) + ε_obs ω) P₀ yObs)).ofLp,
          Tendsto (fun N_e ↦ (P N_e).real
            {ω | enkfAnalysisMean H errCov Γ yObs.ofLp xNum.ofLp
              (μ_ens N_e · ω) (w_ens N_e · ω) ∉ U}) atTop (𝓝 0)) ∧
        (∀ V ∈ 𝓝 (TauCeti.covMatrix
              (condDistrib μ_state (fun ω ↦ H.toEuclideanLin (μ_state ω) + ε_obs ω) P₀ yObs)),
          Tendsto (fun N_e ↦ (P N_e).real
            {ω | enkfAnalysisCov H errCov Γ yObs.ofLp xNum.ofLp
              (μ_ens N_e · ω) (w_ens N_e · ω) ∉ V}) atTop (𝓝 0)) := by
  have hR_pd : (H * errCov * Hᵀ + Γ).PosDef := posDef_kalmanInnovCov H hErr hΓ
  have hPost_psd : (gaussianBayesCov H S_pred (H * errCov * Hᵀ + Γ)).PosSemidef :=
    posSemidef_gaussianBayesCov H hS hR_pd
  have hCond := condDistrib_linearGaussianObs_ae_eq H hS hR_pd hState hObs hStateInd
  filter_upwards [hCond] with yObs hyObs
  have hMean_eq :
      ∫ z, z ∂(condDistrib μ_state (fun ω ↦ H.toEuclideanLin (μ_state ω) + ε_obs ω) P₀ yObs) =
        gaussianBayesMean H μ_pred S_pred (H.toEuclideanLin xNum)
          (H * errCov * Hᵀ + Γ) yObs := by
    rw [hyObs, integral_id_multivariateGaussian]
  have hCov_eq :
      TauCeti.covMatrix
          (condDistrib μ_state (fun ω ↦ H.toEuclideanLin (μ_state ω) + ε_obs ω) P₀ yObs) =
        gaussianBayesCov H S_pred (H * errCov * Hᵀ + Γ) := by
    rw [hyObs, TauCeti.Probability.covMatrix_multivariateGaussian _ hPost_psd]
  obtain ⟨hMeanLim, hCovLim⟩ := tendsto_prob_enkfAnalysisMean_and_enkfAnalysisCov H hErr hΓ
    μ_pred hS xNum yObs hLaw_μ hLaw_w hIndep
  rw [← hMean_eq] at hMeanLim
  rw [← hCov_eq] at hCovLim
  exact ⟨hMean_eq, hCov_eq, hMeanLim, hCovLim⟩

end FilteringCorrespondence

end Papers.arxiv_2607_26552

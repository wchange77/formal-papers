module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuming Chen, Daniel Sanz-Alonso, Rebecca
   Willett, "Reduced-order autodifferentiable ensemble Kalman filters", arXiv:2301.11961,
   https://arxiv.org/abs/2301.11961, DOI: https://doi.org/10.1088/1361-6420/acff14. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11961.SequentialFiltering
public import Papers.arxiv_2301_11961.WoodburyAndRegularization

/-!
# Stochastic EnKF Recursion, Woodbury Equivalence, and TBPTT Decomposition

Sequential stochastic Ensemble Kalman Filter (EnKF) prediction-analysis recursion, single-instance
and mini-batch EnKF log-likelihood estimators, exact Gaussian convolution density bridge for
possibly rank-deficient forecast observation covariances ($N - 1 < d_y$), end-to-end $O(N^3)$
Sherman–Morrison–Woodbury particle trajectory and log-likelihood equivalence, and Truncated
Backpropagation Through Time (TBPTT) multi-subwindow log-likelihood decomposition from Chen,
Sanz-Alonso, and Willett, *Reduced-Order Autodifferentiable Ensemble Kalman Filters*
(`arXiv:2301.11961`).

## Main declarations

- `Papers.arxiv_2301_11961.enkfForecastStep`, `Papers.arxiv_2301_11961.enkfObsEnsemble`,
  `Papers.arxiv_2301_11961.enkfForecastMean`, `Papers.arxiv_2301_11961.enkfForecastObsMean`,
  `Papers.arxiv_2301_11961.enkfAnalysisStep`, `Papers.arxiv_2301_11961.enkfLogLikelihoodStep`,
  `Papers.arxiv_2301_11961.exp_enkfLogLikelihoodStep_eq_gaussian_conv`: single-step stochastic
  EnKF
  prediction-analysis primitives, empirical forecast moments, and exact Gaussian convolution
  density bridge.
- `Papers.arxiv_2301_11961.enkfParticles`, `Papers.arxiv_2301_11961.enkfForecastParticles`,
  `Papers.arxiv_2301_11961.enkfLogLikelihood`, `Papers.arxiv_2301_11961.batchEnKFLogLikelihood`,
  `Papers.arxiv_2301_11961.card_mul_batchEnKFLogLikelihood`,
  `Papers.arxiv_2301_11961.batchEnKFLogLikelihood_eq_of_const`: sequential multi-step EnKF
  recursion and
  single-instance / mini-batch log-likelihood estimators.
- `Papers.arxiv_2301_11961.enkfWoodburyAnalysisStep`,
  `Papers.arxiv_2301_11961.enkfWoodburyLogLikelihoodStep`,
  `Papers.arxiv_2301_11961.enkfWoodburyParticles`,
  `Papers.arxiv_2301_11961.enkfWoodburyForecastParticles`,
  `Papers.arxiv_2301_11961.enkfWoodburyLogLikelihood`,
  `Papers.arxiv_2301_11961.enkfWoodburyParticles_eq_enkfParticles`,
  `Papers.arxiv_2301_11961.enkfWoodburyForecastParticles_eq_enkfForecastParticles`,
  `Papers.arxiv_2301_11961.enkfWoodburyLogLikelihood_eq_enkfLogLikelihood`: $O(N^3)$ Woodbury EnKF
  recursion and exact trajectory and log-likelihood equivalence with direct $O(d_y^3)$ EnKF.
- `Papers.arxiv_2301_11961.enkfSubwindowLogLikelihood`,
  `Papers.arxiv_2301_11961.enkfSubwindowLogLikelihood_add_adjacent`,
  `Papers.arxiv_2301_11961.enkfSubwindowLogLikelihood_split`,
  `Papers.arxiv_2301_11961.sum_enkfSubwindowLogLikelihood_eq_enkfLogLikelihood`,
  `Papers.arxiv_2301_11961.sum_uniform_enkfSubwindowLogLikelihood_eq_enkfLogLikelihood`: TBPTT
  subwindow
  log-likelihoods and multi-subwindow additivity.

## Source correspondence

Labels refer to `ROAD-EnKF.tex`:
- `\label{ssec:enkf_loglike}`, `\label{eq:EnKF_like_alg}`:
  `enkfForecastStep`, `enkfObsEnsemble`, `enkfForecastMean`, `enkfForecastMean_eq_smul_sum`,
  `enkfForecastObsMean`, `enkfForecastObsMean_eq_smul_sum`, `enkfAnalysisStep`,
  `enkfAnalysisStep_eq_add_toEuclideanLin`, `enkfLogLikelihoodStep`,
  `enkfLogLikelihoodStep_eq_log_multivariateGaussianPDFReal`,
  `exp_enkfLogLikelihoodStep_eq_gaussian_conv`, `enkfParticles`, `enkfForecastParticles`,
  `enkfParticles_eq_analysis_of_pos`, `enkfLogLikelihood`, `batchEnKFLogLikelihood`,
  `card_mul_batchEnKFLogLikelihood`, `batchEnKFLogLikelihood_eq_of_const`.
- `\label{ssec:computational_efficiency}`, `\label{eq:solve_system}` (and TBPTT, line 416):
  `enkfWoodburyAnalysisStep`, `enkfWoodburyLogLikelihoodStep`, `enkfWoodburyParticles`,
  `enkfWoodburyForecastParticles`, `enkfWoodburyLogLikelihood`,
  `enkfWoodburyAnalysisStep_eq_enkfAnalysisStep`,
  `enkfWoodburyLogLikelihoodStep_eq_enkfLogLikelihoodStep`,
  `enkfWoodburyParticles_eq_enkfParticles`,
  `enkfWoodburyForecastParticles_eq_enkfForecastParticles`,
  `enkfWoodburyLogLikelihood_eq_enkfLogLikelihood`, `enkfSubwindowLogLikelihood`,
  `enkfSubwindowLogLikelihood_zero`, `enkfSubwindowLogLikelihood_add_adjacent`,
  `enkfSubwindowLogLikelihood_split`, `sum_enkfSubwindowLogLikelihood_eq_enkfLogLikelihood`,
  `sum_uniform_enkfSubwindowLogLikelihood_eq_enkfLogLikelihood`.

## Formalization Notes

None.
-/
@[expose] public section

open Matrix MeasureTheory TauCeti.Probability
open scoped Matrix ProbabilityTheory

open ProbabilityTheory

namespace Papers.arxiv_2301_11961

/-! ### 1. Stochastic EnKF Recursion, Multi-Instance Log-Likelihood, and Convolution Bridge -/

section EnKFSingleStepPrimitives
variable {N : ℕ} {dz dy : Type*}

/-- Stochastic EnKF prediction step $\widehat{z}_t^n = G(z_{t-1}^n) + \zeta_t^n$ propagating an
$N$-particle Euclidean latent ensemble `zPrev` through `G` with additive perturbations `ζ`. -/
def enkfForecastStep (G : EuclideanSpace ℝ dz → EuclideanSpace ℝ dz)
    (zPrev ζ : Fin N → EuclideanSpace ℝ dz) (n : Fin N) : EuclideanSpace ℝ dz :=
  G (zPrev n) + ζ n

lemma enkfForecastStep_def (G : EuclideanSpace ℝ dz → EuclideanSpace ℝ dz)
    (zPrev ζ : Fin N → EuclideanSpace ℝ dz) :
    enkfForecastStep G zPrev ζ = fun n ↦ G (zPrev n) + ζ n := rfl

@[simp, grind =] lemma enkfForecastStep_apply (G : EuclideanSpace ℝ dz → EuclideanSpace ℝ dz)
    (zPrev ζ : Fin N → EuclideanSpace ℝ dz) (n : Fin N) :
    enkfForecastStep G zPrev ζ n = G (zPrev n) + ζ n := rfl

/-- Coordinate forecast observation ensemble $y_t^{f,n} = \mathcal{H}(z_t^{f,n})$ associated to a
latent forecast ensemble `zf` and observation operator `obsOp`. -/
def enkfObsEnsemble (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy)
    (zf : Fin N → EuclideanSpace ℝ dz) (n : Fin N) : dy → ℝ :=
  (obsOp (zf n)).ofLp

lemma enkfObsEnsemble_def (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy)
    (zf : Fin N → EuclideanSpace ℝ dz) :
    enkfObsEnsemble obsOp zf = fun n ↦ (obsOp (zf n)).ofLp := rfl

@[simp, grind =] lemma enkfObsEnsemble_apply (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy)
    (zf : Fin N → EuclideanSpace ℝ dz) (n : Fin N) :
    enkfObsEnsemble obsOp zf n = (obsOp (zf n)).ofLp := rfl

/-- Empirical forecast latent state mean $\widehat{m}_t = \frac{1}{N} \sum_{n=1}^N \widehat{z}_t^n$
in `EuclideanSpace ℝ dz`. -/
noncomputable def enkfForecastMean (zf : Fin N → EuclideanSpace ℝ dz) : EuclideanSpace ℝ dz :=
  WithLp.toLp 2 (ensembleMean fun n ↦ (zf n).ofLp)

lemma enkfForecastMean_def (zf : Fin N → EuclideanSpace ℝ dz) :
    enkfForecastMean zf = WithLp.toLp 2 (ensembleMean fun n ↦ (zf n).ofLp) := rfl

@[simp, grind =] lemma enkfForecastMean_ofLp (zf : Fin N → EuclideanSpace ℝ dz) :
    (enkfForecastMean zf).ofLp = ensembleMean fun n ↦ (zf n).ofLp := rfl

/-- Vector-sum representation $\widehat{m}_t = N^{-1} \sum_{n=1}^N \widehat{z}_t^n$ of
`enkfForecastMean`. -/
theorem enkfForecastMean_eq_smul_sum (zf : Fin N → EuclideanSpace ℝ dz) :
    enkfForecastMean zf = (N : ℝ)⁻¹ • ∑ n : Fin N, zf n := by
  ext i; simp [ensembleMean_apply]

/-- Empirical forecast observation mean
$\widehat{\mathcal{H}}_t = \frac{1}{N} \sum_{n=1}^N \mathcal{H}(\widehat{z}_t^n)$ in
`EuclideanSpace ℝ dy`. -/
noncomputable def enkfForecastObsMean (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy)
    (zf : Fin N → EuclideanSpace ℝ dz) : EuclideanSpace ℝ dy :=
  WithLp.toLp 2 (ensembleMean (enkfObsEnsemble obsOp zf))

lemma enkfForecastObsMean_def (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy)
    (zf : Fin N → EuclideanSpace ℝ dz) :
    enkfForecastObsMean obsOp zf = WithLp.toLp 2 (ensembleMean (enkfObsEnsemble obsOp zf)) := rfl

@[simp, grind =] lemma enkfForecastObsMean_ofLp (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy)
    (zf : Fin N → EuclideanSpace ℝ dz) :
    (enkfForecastObsMean obsOp zf).ofLp = ensembleMean (enkfObsEnsemble obsOp zf) := rfl

/-- Vector-sum representation
$\widehat{\mathcal{H}}_t = N^{-1} \sum_{n=1}^N \mathcal{H}(\widehat{z}_t^n)$ of
`enkfForecastObsMean`. -/
theorem enkfForecastObsMean_eq_smul_sum (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy)
    (zf : Fin N → EuclideanSpace ℝ dz) :
    enkfForecastObsMean obsOp zf = (N : ℝ)⁻¹ • ∑ n : Fin N, obsOp (zf n) := by
  ext j; simp [ensembleMean_apply]

section FiniteObs
variable [Fintype dy] [DecidableEq dy] (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy)

/-- Stochastic EnKF analysis step
$z_t^n = \widehat{z}_t^n + \widehat{\mathcal{K}}_t (y_t + \eta_t^n - \mathcal{H}(\widehat{z}_t^n))$
updating each forecast particle via `enkfAnalysisParticle`. -/
noncomputable def enkfAnalysisStep (R : Matrix dy dy ℝ) (y : EuclideanSpace ℝ dy)
    (zf : Fin N → EuclideanSpace ℝ dz) (η : Fin N → EuclideanSpace ℝ dy) (n : Fin N) :
    EuclideanSpace ℝ dz :=
  WithLp.toLp 2 (enkfAnalysisParticle (fun m ↦ (zf m).ofLp) (enkfObsEnsemble obsOp zf) R
    y.ofLp (η n).ofLp n)

lemma enkfAnalysisStep_def (R : Matrix dy dy ℝ) (y : EuclideanSpace ℝ dy)
    (zf : Fin N → EuclideanSpace ℝ dz) (η : Fin N → EuclideanSpace ℝ dy) (n : Fin N) :
    enkfAnalysisStep obsOp R y zf η n =
      WithLp.toLp 2 (enkfAnalysisParticle (fun m ↦ (zf m).ofLp) (enkfObsEnsemble obsOp zf) R
        y.ofLp (η n).ofLp n) := rfl

@[simp, grind =] lemma enkfAnalysisStep_ofLp (R : Matrix dy dy ℝ) (y : EuclideanSpace ℝ dy)
    (zf : Fin N → EuclideanSpace ℝ dz) (η : Fin N → EuclideanSpace ℝ dy) (n : Fin N) :
    (enkfAnalysisStep obsOp R y zf η n).ofLp =
      enkfAnalysisParticle (fun m ↦ (zf m).ofLp) (enkfObsEnsemble obsOp zf) R
        y.ofLp (η n).ofLp n := rfl

/-- Euclidean linear-operator representation of `enkfAnalysisStep`:
$z_t^n = \widehat{z}_t^n + \widehat{\mathcal{K}}_t (y_t + \eta_t^n - \mathcal{H}(\widehat{z}_t^n))$.
-/
theorem enkfAnalysisStep_eq_add_toEuclideanLin (R : Matrix dy dy ℝ) (y : EuclideanSpace ℝ dy)
    (zf : Fin N → EuclideanSpace ℝ dz) (η : Fin N → EuclideanSpace ℝ dy) (n : Fin N) :
    enkfAnalysisStep obsOp R y zf η n = zf n +
      (enkfKalmanGain (fun m ↦ (zf m).ofLp) (enkfObsEnsemble obsOp zf) R).toEuclideanLin
        (y + η n - obsOp (zf n)) := by
  ext i
  have happly := congr_fun (Matrix.ofLp_toLpLin (p := 2) (q := 2)
    (enkfKalmanGain (fun m ↦ (zf m).ofLp) (enkfObsEnsemble obsOp zf) R)
    (y + η n - obsOp (zf n))) i
  rw [Matrix.toLin'_apply] at happly
  simp only [enkfAnalysisStep_ofLp, enkfAnalysisParticle_apply, enkfObsEnsemble_apply,
    PiLp.add_apply]
  rw [happly]; rfl

/-- Single-step EnKF Gaussian innovation log-likelihood increment
$\log \mathcal{N}(y_t; \widehat{\mathcal{H}}_t, \widehat{C}_{yy,t} + R_t)$ evaluated via
`gaussianInnovLogLikelihoodStep`. -/
noncomputable def enkfLogLikelihoodStep (R : Matrix dy dy ℝ) (y : EuclideanSpace ℝ dy)
    (zf : Fin N → EuclideanSpace ℝ dz) : ℝ :=
  gaussianInnovLogLikelihoodStep (enkfInnovationCov (enkfObsEnsemble obsOp zf) R)
    (y.ofLp - ensembleMean (enkfObsEnsemble obsOp zf))

lemma enkfLogLikelihoodStep_def (R : Matrix dy dy ℝ) (y : EuclideanSpace ℝ dy)
    (zf : Fin N → EuclideanSpace ℝ dz) :
    enkfLogLikelihoodStep obsOp R y zf =
      gaussianInnovLogLikelihoodStep (enkfInnovationCov (enkfObsEnsemble obsOp zf) R)
        (y.ofLp - ensembleMean (enkfObsEnsemble obsOp zf)) := rfl

/-- For $N \ge 2$ and $R \succ 0$, `enkfLogLikelihoodStep obsOp R y zf` equals the exact Gaussian
log-density $\log \mathcal{N}(y; \widehat{\mathcal{H}}, \widehat{C}_{yy} + R)$. -/
theorem enkfLogLikelihoodStep_eq_log_multivariateGaussianPDFReal (hN : 2 ≤ N)
    {R : Matrix dy dy ℝ} (hR : R.PosDef) (y : EuclideanSpace ℝ dy)
    (zf : Fin N → EuclideanSpace ℝ dz) :
    enkfLogLikelihoodStep obsOp R y zf =
      Real.log (multivariateGaussianPDFReal (enkfForecastObsMean obsOp zf)
        (enkfInnovationCov (enkfObsEnsemble obsOp zf) R) y) := by
  rw [enkfLogLikelihoodStep_def, enkfForecastObsMean_def,
    log_multivariateGaussianPDFReal_enkfInnovationCov hN (enkfObsEnsemble obsOp zf) hR y]

/-- **Exact EnKF Gaussian Convolution Density Bridge**: for every ensemble size $N \ge 2$ and
positive-definite observation noise covariance $R \succ 0$ (including rank-deficient empirical
forecast observation covariances $\widehat{C}_{yy}$ when $N - 1 < d_y$),
$\exp(\ell_{\mathrm{EnKF}})$ equals both the Gaussian density
$\mathcal{N}(y; \widehat{\mathcal{H}}, \widehat{C}_{yy} + R)$ and the exact convolution integral
$\int \mathcal{N}(y; w, R)\,\mathrm{d}\mathcal{N}(\widehat{\mathcal{H}}, \widehat{C}_{yy})(w)$. -/
theorem exp_enkfLogLikelihoodStep_eq_gaussian_conv (hN : 2 ≤ N)
    {R : Matrix dy dy ℝ} (hR : R.PosDef) (y : EuclideanSpace ℝ dy)
    (zf : Fin N → EuclideanSpace ℝ dz) :
    Real.exp (enkfLogLikelihoodStep obsOp R y zf) =
      multivariateGaussianPDFReal
        (WithLp.toLp 2 (ensembleMean (enkfObsEnsemble obsOp zf)))
        (enkfInnovationCov (enkfObsEnsemble obsOp zf) R) y ∧
    Real.exp (enkfLogLikelihoodStep obsOp R y zf) =
      ∫ w, multivariateGaussianPDFReal w R y ∂
        (multivariateGaussian
          (WithLp.toLp 2 (ensembleMean (enkfObsEnsemble obsOp zf)))
          (ensembleCovarianceMatrix (enkfObsEnsemble obsOp zf))) := by
  set yf := enkfObsEnsemble obsOp zf
  set m : EuclideanSpace ℝ dy := WithLp.toLp 2 (ensembleMean yf)
  have hpdf_pos : 0 < multivariateGaussianPDFReal m (enkfInnovationCov yf R) y :=
    multivariateGaussianPDFReal_pos (det_enkfInnovationCov_pos hN yf hR) m y
  have hexp : Real.exp (enkfLogLikelihoodStep obsOp R y zf) =
      multivariateGaussianPDFReal m (enkfInnovationCov yf R) y := by
    rw [enkfLogLikelihoodStep_eq_log_multivariateGaussianPDFReal obsOp hN hR y zf,
      enkfForecastObsMean_def, Real.exp_log hpdf_pos]
  refine ⟨hexp, ?_⟩
  rw [hexp, enkfInnovationCov_def,
    ← integral_multivariateGaussianPDFReal_multivariateGaussian m y
      (posSemidef_ensembleCovarianceMatrix hN yf) hR]

end FiniteObs
end EnKFSingleStepPrimitives

section EnKFSequentialRecursion
variable {N : ℕ} {dz du dy : Type*} [Fintype du] [DecidableEq du] [Fintype dy] [DecidableEq dy]

section SingleInstance
variable (M : ReducedOrderSSM dz du dy) (y : ℕ → EuclideanSpace ℝ dy)
  (z₀ : Fin N → EuclideanSpace ℝ dz) (ζ : ℕ → Fin N → EuclideanSpace ℝ dz)
  (η : ℕ → Fin N → EuclideanSpace ℝ dy)

/-- Sequential stochastic EnKF filtered particle trajectory $z_t^{1:N}$ (`t : ℕ`) for a
reduced-order SSM `M`, initialized at `z₀` for `t = 0` and alternating `enkfForecastStep` and
`enkfAnalysisStep` for `t + 1`. -/
noncomputable def enkfParticles : ℕ → Fin N → EuclideanSpace ℝ dz
  | 0 => z₀
  | t + 1 =>
    enkfAnalysisStep (M.combinedObsOp (t + 1)) (M.R (t + 1)) (y (t + 1))
      (enkfForecastStep M.G (enkfParticles t) (ζ (t + 1))) (η (t + 1))

@[simp, grind =] lemma enkfParticles_zero : enkfParticles M y z₀ ζ η 0 = z₀ := rfl

@[simp, grind =] lemma enkfParticles_succ (t : ℕ) :
    enkfParticles M y z₀ ζ η (t + 1) =
      enkfAnalysisStep (M.combinedObsOp (t + 1)) (M.R (t + 1)) (y (t + 1))
        (enkfForecastStep M.G (enkfParticles M y z₀ ζ η t) (ζ (t + 1))) (η (t + 1)) := rfl

/-- Forecast latent particle ensemble $\widehat{z}_t^{1:N} = G(z_{t-1}^{1:N}) + \zeta_t^{1:N}$ at
assimilation step `t` (`1 ≤ t`). -/
noncomputable def enkfForecastParticles (t : ℕ) : Fin N → EuclideanSpace ℝ dz :=
  enkfForecastStep M.G (enkfParticles M y z₀ ζ η (t - 1)) (ζ t)

lemma enkfForecastParticles_def (t : ℕ) :
    enkfForecastParticles M y z₀ ζ η t =
      enkfForecastStep M.G (enkfParticles M y z₀ ζ η (t - 1)) (ζ t) := rfl

@[simp, grind =] lemma enkfForecastParticles_succ (t : ℕ) :
    enkfForecastParticles M y z₀ ζ η (t + 1) =
      enkfForecastStep M.G (enkfParticles M y z₀ ζ η t) (ζ (t + 1)) := rfl

/-- At every assimilation step `1 ≤ t`, `enkfParticles` is obtained by applying `enkfAnalysisStep`
to `enkfForecastParticles`. -/
theorem enkfParticles_eq_analysis_of_pos {t : ℕ} (ht : 1 ≤ t) :
    enkfParticles M y z₀ ζ η t =
      enkfAnalysisStep (M.combinedObsOp t) (M.R t) (y t)
        (enkfForecastParticles M y z₀ ζ η t) (η t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht); rfl

/-- Sequential $T$-step EnKF data log-likelihood estimator
$\mathcal{L}_{\mathrm{EnKF}}(\theta) = \sum_{t=1}^T \log \mathcal{N}(y_t; \widehat{\mathcal{H}}_t,
\widehat{C}_{yy,t} + R_t)$. -/
noncomputable def enkfLogLikelihood (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T,
    enkfLogLikelihoodStep (M.combinedObsOp t) (M.R t) (y t)
      (enkfForecastParticles M y z₀ ζ η t)

lemma enkfLogLikelihood_def (T : ℕ) :
    enkfLogLikelihood M y z₀ ζ η T =
      ∑ t ∈ Finset.Icc 1 T,
        enkfLogLikelihoodStep (M.combinedObsOp t) (M.R t) (y t)
          (enkfForecastParticles M y z₀ ζ η t) := rfl

@[simp, grind =] lemma enkfLogLikelihood_zero : enkfLogLikelihood M y z₀ ζ η 0 = 0 := by
  simp [enkfLogLikelihood_def]

@[simp, grind =] lemma enkfLogLikelihood_succ (T : ℕ) :
    enkfLogLikelihood M y z₀ ζ η (T + 1) =
      enkfLogLikelihood M y z₀ ζ η T +
        enkfLogLikelihoodStep (M.combinedObsOp (T + 1)) (M.R (T + 1)) (y (T + 1))
          (enkfForecastStep M.G (enkfParticles M y z₀ ζ η T) (ζ (T + 1))) := by
  rw [enkfLogLikelihood_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 T),
    ← enkfLogLikelihood_def, enkfForecastParticles_succ]

end SingleInstance

/-- Mini-batch / multi-instance averaged EnKF log-likelihood estimator
$|\mathcal{I}_B|^{-1} \sum_{i \in \mathcal{I}_B} \mathcal{L}_{\mathrm{EnKF}}^{(i)}(\theta)$ across
observation instances indexed by `IB : Finset ι`. -/
noncomputable def batchEnKFLogLikelihood {ι : Type*} (M : ReducedOrderSSM dz du dy)
    (IB : Finset ι) (y : ι → ℕ → EuclideanSpace ℝ dy) (z₀ : ι → Fin N → EuclideanSpace ℝ dz)
    (ζ : ι → ℕ → Fin N → EuclideanSpace ℝ dz) (η : ι → ℕ → Fin N → EuclideanSpace ℝ dy)
    (T : ℕ) : ℝ :=
  (IB.card : ℝ)⁻¹ * ∑ i ∈ IB, enkfLogLikelihood M (y i) (z₀ i) (ζ i) (η i) T

lemma batchEnKFLogLikelihood_def {ι : Type*} (M : ReducedOrderSSM dz du dy) (IB : Finset ι)
    (y : ι → ℕ → EuclideanSpace ℝ dy) (z₀ : ι → Fin N → EuclideanSpace ℝ dz)
    (ζ : ι → ℕ → Fin N → EuclideanSpace ℝ dz) (η : ι → ℕ → Fin N → EuclideanSpace ℝ dy)
    (T : ℕ) :
    batchEnKFLogLikelihood M IB y z₀ ζ η T =
      (IB.card : ℝ)⁻¹ * ∑ i ∈ IB, enkfLogLikelihood M (y i) (z₀ i) (ζ i) (η i) T := rfl

@[simp, grind =] lemma batchEnKFLogLikelihood_singleton {ι : Type*} (M : ReducedOrderSSM dz du dy)
    (i : ι) (y : ι → ℕ → EuclideanSpace ℝ dy) (z₀ : ι → Fin N → EuclideanSpace ℝ dz)
    (ζ : ι → ℕ → Fin N → EuclideanSpace ℝ dz) (η : ι → ℕ → Fin N → EuclideanSpace ℝ dy)
    (T : ℕ) :
    batchEnKFLogLikelihood M {i} y z₀ ζ η T =
      enkfLogLikelihood M (y i) (z₀ i) (ζ i) (η i) T := by
  simp [batchEnKFLogLikelihood_def]

/-- Cleared-denominator sum identity $|\mathcal{I}_B| \cdot \bar{\mathcal{L}}_{\mathrm{EnKF}} =
\sum_{i \in \mathcal{I}_B} \mathcal{L}_{\mathrm{EnKF}}^{(i)}$ on any nonempty batch `IB`. -/
theorem card_mul_batchEnKFLogLikelihood {ι : Type*} (M : ReducedOrderSSM dz du dy)
    {IB : Finset ι} (hIB : IB.Nonempty) (y : ι → ℕ → EuclideanSpace ℝ dy)
    (z₀ : ι → Fin N → EuclideanSpace ℝ dz) (ζ : ι → ℕ → Fin N → EuclideanSpace ℝ dz)
    (η : ι → ℕ → Fin N → EuclideanSpace ℝ dy) (T : ℕ) :
    (IB.card : ℝ) * batchEnKFLogLikelihood M IB y z₀ ζ η T =
      ∑ i ∈ IB, enkfLogLikelihood M (y i) (z₀ i) (ζ i) (η i) T := by
  have hne : (IB.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hIB.card_pos.ne'
  rw [batchEnKFLogLikelihood_def, mul_inv_cancel_left₀ hne]

/-- When all instances in a nonempty batch `IB` share a common log-likelihood value `c`,
`batchEnKFLogLikelihood` equals `c`. -/
theorem batchEnKFLogLikelihood_eq_of_const {ι : Type*} (M : ReducedOrderSSM dz du dy)
    {IB : Finset ι} (hIB : IB.Nonempty) (y : ι → ℕ → EuclideanSpace ℝ dy)
    (z₀ : ι → Fin N → EuclideanSpace ℝ dz) (ζ : ι → ℕ → Fin N → EuclideanSpace ℝ dz)
    (η : ι → ℕ → Fin N → EuclideanSpace ℝ dy) (T : ℕ) {c : ℝ}
    (hc : ∀ i ∈ IB, enkfLogLikelihood M (y i) (z₀ i) (ζ i) (η i) T = c) :
    batchEnKFLogLikelihood M IB y z₀ ζ η T = c := by
  have hne : (IB.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hIB.card_pos.ne'
  rw [batchEnKFLogLikelihood_def, Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul,
    inv_mul_cancel_left₀ hne]

end EnKFSequentialRecursion

/-! ### 2. $O(N^3)$ Woodbury / Linear-System EnKF Equivalence and Subwindow TBPTT -/

section WoodburySingleStep
variable {N : ℕ} {dz dy : Type*} [Fintype dy] [DecidableEq dy]

/-- $O(N^3)$ Woodbury linear-system EnKF analysis step solving the $N \times N$ capacitance system
via `enkfCapacitanceSol` and updating each particle via `enkfLinearSystemParticle`. -/
noncomputable def enkfWoodburyAnalysisStep (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy)
    (R : Matrix dy dy ℝ) (y : EuclideanSpace ℝ dy) (zf : Fin N → EuclideanSpace ℝ dz)
    (η : Fin N → EuclideanSpace ℝ dy) (n : Fin N) : EuclideanSpace ℝ dz :=
  let yf := enkfObsEnsemble obsOp zf
  let δ := y.ofLp + (η n).ofLp - yf n
  WithLp.toLp 2 (enkfLinearSystemParticle (fun m ↦ (zf m).ofLp) yf R δ
    (enkfCapacitanceSol yf R δ) n)

lemma enkfWoodburyAnalysisStep_def (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy)
    (R : Matrix dy dy ℝ) (y : EuclideanSpace ℝ dy) (zf : Fin N → EuclideanSpace ℝ dz)
    (η : Fin N → EuclideanSpace ℝ dy) (n : Fin N) :
    enkfWoodburyAnalysisStep obsOp R y zf η n =
      let yf := enkfObsEnsemble obsOp zf
      let δ := y.ofLp + (η n).ofLp - yf n
      WithLp.toLp 2 (enkfLinearSystemParticle (fun m ↦ (zf m).ofLp) yf R δ
        (enkfCapacitanceSol yf R δ) n) := rfl

@[simp, grind =] lemma enkfWoodburyAnalysisStep_ofLp
    (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy) (R : Matrix dy dy ℝ)
    (y : EuclideanSpace ℝ dy) (zf : Fin N → EuclideanSpace ℝ dz)
    (η : Fin N → EuclideanSpace ℝ dy) (n : Fin N) :
    (enkfWoodburyAnalysisStep obsOp R y zf η n).ofLp =
      enkfLinearSystemParticle (fun m ↦ (zf m).ofLp) (enkfObsEnsemble obsOp zf) R
        (y.ofLp + (η n).ofLp - enkfObsEnsemble obsOp zf n)
        (enkfCapacitanceSol (enkfObsEnsemble obsOp zf) R
          (y.ofLp + (η n).ofLp - enkfObsEnsemble obsOp zf n)) n := rfl

/-- $O(N^3)$ Woodbury/Sylvester single-step EnKF log-likelihood increment evaluating the
log-determinant and Mahalanobis quadratic form through the $N \times N$ capacitance matrix
$I_N + Y^\top R^{-1} Y$. -/
noncomputable def enkfWoodburyLogLikelihoodStep
    (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy)
    (R : Matrix dy dy ℝ) (y : EuclideanSpace ℝ dy) (zf : Fin N → EuclideanSpace ℝ dz) : ℝ :=
  let yf := enkfObsEnsemble obsOp zf
  let δ := y.ofLp - ensembleMean yf
  let v := ((normalizedAnomalyMatrix yf)ᵀ * R⁻¹) *ᵥ δ;
  -(1 / 2 : ℝ) * ((Fintype.card dy : ℝ) * Real.log (2 * Real.pi) +
    Real.log (enkfEnsembleCapacitance yf R).det + Real.log R.det +
    (dotProduct δ (R⁻¹ *ᵥ δ) - dotProduct v ((enkfEnsembleCapacitance yf R)⁻¹ *ᵥ v)))

lemma enkfWoodburyLogLikelihoodStep_def (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy)
    (R : Matrix dy dy ℝ) (y : EuclideanSpace ℝ dy) (zf : Fin N → EuclideanSpace ℝ dz) :
    enkfWoodburyLogLikelihoodStep obsOp R y zf =
      let yf := enkfObsEnsemble obsOp zf
      let δ := y.ofLp - ensembleMean yf
      let v := ((normalizedAnomalyMatrix yf)ᵀ * R⁻¹) *ᵥ δ;
      -(1 / 2 : ℝ) * ((Fintype.card dy : ℝ) * Real.log (2 * Real.pi) +
        Real.log (enkfEnsembleCapacitance yf R).det + Real.log R.det +
        (dotProduct δ (R⁻¹ *ᵥ δ) - dotProduct v ((enkfEnsembleCapacitance yf R)⁻¹ *ᵥ v))) := rfl

/-- Single-step particle update agreement between $O(N^3)$ `enkfWoodburyAnalysisStep` and direct
$O(d_y^3)$ `enkfAnalysisStep` for $N \ge 2$ and $R \succ 0$. -/
theorem enkfWoodburyAnalysisStep_eq_enkfAnalysisStep (hN : 2 ≤ N)
    (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy) {R : Matrix dy dy ℝ} (hR : R.PosDef)
    (y : EuclideanSpace ℝ dy) (zf : Fin N → EuclideanSpace ℝ dz)
    (η : Fin N → EuclideanSpace ℝ dy) :
    enkfWoodburyAnalysisStep obsOp R y zf η = enkfAnalysisStep obsOp R y zf η := by
  funext n; ext i
  set yf := enkfObsEnsemble obsOp zf
  set δ := y.ofLp + (η n).ofLp - yf n
  have hu : (enkfEnsembleCapacitance yf R).mulVec (enkfCapacitanceSol yf R δ) =
      ((normalizedAnomalyMatrix yf)ᵀ * R⁻¹).mulVec δ :=
    (enkfEnsembleCapacitance_mulVec_eq_iff yf hR δ _).mpr rfl
  exact congr_fun
    (enkfAnalysisParticle_eq_of_linearSystem hN (fun m ↦ (zf m).ofLp) yf hR y.ofLp (η n).ofLp
      n hu).symm i

/-- Single-step log-likelihood agreement between $O(N^3)$ `enkfWoodburyLogLikelihoodStep` and
direct $O(d_y^3)$ `enkfLogLikelihoodStep` for $N \ge 2$ and $R \succ 0$. -/
theorem enkfWoodburyLogLikelihoodStep_eq_enkfLogLikelihoodStep (hN : 2 ≤ N)
    (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy) {R : Matrix dy dy ℝ} (hR : R.PosDef)
    (y : EuclideanSpace ℝ dy) (zf : Fin N → EuclideanSpace ℝ dz) :
    enkfWoodburyLogLikelihoodStep obsOp R y zf = enkfLogLikelihoodStep obsOp R y zf := by
  rw [enkfLogLikelihoodStep_def, enkfWoodburyLogLikelihoodStep_def,
    enkfLogLikelihoodStep_eq_woodbury hN (enkfObsEnsemble obsOp zf) hR]

end WoodburySingleStep

section WoodburySequentialAndTBPTT
variable {N : ℕ} {dz du dy : Type*} [Fintype du] [DecidableEq du] [Fintype dy] [DecidableEq dy]

section WoodburyDefsAndTBPTT
variable (M : ReducedOrderSSM dz du dy) (y : ℕ → EuclideanSpace ℝ dy)
  (z₀ : Fin N → EuclideanSpace ℝ dz) (ζ : ℕ → Fin N → EuclideanSpace ℝ dz)
  (η : ℕ → Fin N → EuclideanSpace ℝ dy)

/-- Sequential $O(N^3)$ Woodbury/linear-system EnKF filtered particle trajectory $z_t^{1:N}$. -/
noncomputable def enkfWoodburyParticles : ℕ → Fin N → EuclideanSpace ℝ dz
  | 0 => z₀
  | t + 1 =>
    enkfWoodburyAnalysisStep (M.combinedObsOp (t + 1)) (M.R (t + 1)) (y (t + 1))
      (enkfForecastStep M.G (enkfWoodburyParticles t) (ζ (t + 1))) (η (t + 1))

@[simp, grind =] lemma enkfWoodburyParticles_zero : enkfWoodburyParticles M y z₀ ζ η 0 = z₀ := rfl

@[simp, grind =] lemma enkfWoodburyParticles_succ (t : ℕ) :
    enkfWoodburyParticles M y z₀ ζ η (t + 1) =
      enkfWoodburyAnalysisStep (M.combinedObsOp (t + 1)) (M.R (t + 1)) (y (t + 1))
        (enkfForecastStep M.G (enkfWoodburyParticles M y z₀ ζ η t) (ζ (t + 1))) (η (t + 1)) := rfl

/-- Forecast latent particle ensemble along the $O(N^3)$ Woodbury EnKF recursion. -/
noncomputable def enkfWoodburyForecastParticles (t : ℕ) : Fin N → EuclideanSpace ℝ dz :=
  enkfForecastStep M.G (enkfWoodburyParticles M y z₀ ζ η (t - 1)) (ζ t)

lemma enkfWoodburyForecastParticles_def (t : ℕ) :
    enkfWoodburyForecastParticles M y z₀ ζ η t =
      enkfForecastStep M.G (enkfWoodburyParticles M y z₀ ζ η (t - 1)) (ζ t) := rfl

@[simp, grind =] lemma enkfWoodburyForecastParticles_succ (t : ℕ) :
    enkfWoodburyForecastParticles M y z₀ ζ η (t + 1) =
      enkfForecastStep M.G (enkfWoodburyParticles M y z₀ ζ η t) (ζ (t + 1)) := rfl

/-- Sequential $T$-step $O(N^3)$ Woodbury EnKF log-likelihood estimator. -/
noncomputable def enkfWoodburyLogLikelihood (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T,
    enkfWoodburyLogLikelihoodStep (M.combinedObsOp t) (M.R t) (y t)
      (enkfWoodburyForecastParticles M y z₀ ζ η t)

lemma enkfWoodburyLogLikelihood_def (T : ℕ) :
    enkfWoodburyLogLikelihood M y z₀ ζ η T =
      ∑ t ∈ Finset.Icc 1 T,
        enkfWoodburyLogLikelihoodStep (M.combinedObsOp t) (M.R t) (y t)
          (enkfWoodburyForecastParticles M y z₀ ζ η t) := rfl

@[simp, grind =] lemma enkfWoodburyLogLikelihood_zero :
    enkfWoodburyLogLikelihood M y z₀ ζ η 0 = 0 := by simp [enkfWoodburyLogLikelihood_def]

@[simp, grind =] lemma enkfWoodburyLogLikelihood_succ (T : ℕ) :
    enkfWoodburyLogLikelihood M y z₀ ζ η (T + 1) =
      enkfWoodburyLogLikelihood M y z₀ ζ η T +
        enkfWoodburyLogLikelihoodStep (M.combinedObsOp (T + 1)) (M.R (T + 1)) (y (T + 1))
          (enkfForecastStep M.G (enkfWoodburyParticles M y z₀ ζ η T) (ζ (T + 1))) := by
  rw [enkfWoodburyLogLikelihood_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 T),
    ← enkfWoodburyLogLikelihood_def, enkfWoodburyForecastParticles_succ]

/-- Subwindow EnKF log-likelihood $\sum_{t \in (t_0, t_1]} \ell_{\mathrm{EnKF}, t}(\theta)$ over
the half-open time interval `Finset.Ioc t₀ t₁` for Truncated Backpropagation Through Time
(TBPTT). -/
noncomputable def enkfSubwindowLogLikelihood (t₀ t₁ : ℕ) : ℝ :=
  ∑ t ∈ Finset.Ioc t₀ t₁,
    enkfLogLikelihoodStep (M.combinedObsOp t) (M.R t) (y t)
      (enkfForecastParticles M y z₀ ζ η t)

lemma enkfSubwindowLogLikelihood_def (t₀ t₁ : ℕ) :
    enkfSubwindowLogLikelihood M y z₀ ζ η t₀ t₁ =
      ∑ t ∈ Finset.Ioc t₀ t₁,
        enkfLogLikelihoodStep (M.combinedObsOp t) (M.R t) (y t)
          (enkfForecastParticles M y z₀ ζ η t) := rfl

@[simp, grind =] lemma enkfSubwindowLogLikelihood_self (t : ℕ) :
    enkfSubwindowLogLikelihood M y z₀ ζ η t t = 0 := by simp [enkfSubwindowLogLikelihood_def]

/-- Over `(0, T]`, `enkfSubwindowLogLikelihood` coincides with the full horizon-$T$
`enkfLogLikelihood`. -/
@[simp, grind =] theorem enkfSubwindowLogLikelihood_zero (T : ℕ) :
    enkfSubwindowLogLikelihood M y z₀ ζ η 0 T = enkfLogLikelihood M y z₀ ζ η T := by
  rw [enkfSubwindowLogLikelihood_def, enkfLogLikelihood_def]
  have hset : Finset.Ioc 0 T = Finset.Icc 1 T := by
    ext t; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hset]

/-- Exact additivity of `enkfSubwindowLogLikelihood` across contiguous subwindows `(t₀, t₁]` and
`(t₁, t₂]` whenever `t₀ ≤ t₁ ≤ t₂`. -/
theorem enkfSubwindowLogLikelihood_add_adjacent {t₀ t₁ t₂ : ℕ} (h₀₁ : t₀ ≤ t₁) (h₁₂ : t₁ ≤ t₂) :
    enkfSubwindowLogLikelihood M y z₀ ζ η t₀ t₁ +
      enkfSubwindowLogLikelihood M y z₀ ζ η t₁ t₂ =
      enkfSubwindowLogLikelihood M y z₀ ζ η t₀ t₂ := by
  have hdisj : Disjoint (Finset.Ioc t₀ t₁) (Finset.Ioc t₁ t₂) :=
    Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
      simp only [Finset.mem_Ioc] at ht1 ht2; omega
  have hunion : Finset.Ioc t₀ t₁ ∪ Finset.Ioc t₁ t₂ = Finset.Ioc t₀ t₂ := by
    ext t; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
  rw [enkfSubwindowLogLikelihood_def, enkfSubwindowLogLikelihood_def,
    enkfSubwindowLogLikelihood_def, ← Finset.sum_union hdisj, hunion]

/-- Two-window TBPTT split of `enkfLogLikelihood` at any intermediate checkpoint `T_split ≤ T`. -/
theorem enkfSubwindowLogLikelihood_split {T_split T : ℕ} (hsplit : T_split ≤ T) :
    enkfSubwindowLogLikelihood M y z₀ ζ η 0 T_split +
      enkfSubwindowLogLikelihood M y z₀ ζ η T_split T =
      enkfLogLikelihood M y z₀ ζ η T := by
  rw [enkfSubwindowLogLikelihood_add_adjacent M y z₀ ζ η (Nat.zero_le T_split) hsplit,
    enkfSubwindowLogLikelihood_zero]

private lemma sum_enkfSubwindowLogLikelihood_range_aux {τ : ℕ → ℕ} {k : ℕ}
    (hmono : ∀ j < k, τ j ≤ τ (j + 1)) :
    (τ 0 ≤ τ k) ∧
      ∑ j ∈ Finset.range k, enkfSubwindowLogLikelihood M y z₀ ζ η (τ j) (τ (j + 1)) =
        enkfSubwindowLogLikelihood M y z₀ ζ η (τ 0) (τ k) := by
  induction k with
  | zero => exact ⟨le_rfl, by simp⟩
  | succ m ih =>
    obtain ⟨hle, hsum⟩ := ih fun j hj ↦ hmono j (Nat.lt_succ_of_lt hj)
    have hm : τ m ≤ τ (m + 1) := hmono m (Nat.lt_succ_self m)
    refine ⟨le_trans hle hm, ?_⟩
    rw [Finset.sum_range_succ, hsum, enkfSubwindowLogLikelihood_add_adjacent M y z₀ ζ η hle hm]

/-- **Multi-Window TBPTT Decomposition**: for any `k`-subwindow boundary schedule `τ : ℕ → ℕ` with
`τ 0 = 0`, `τ k = T`, and `τ j ≤ τ (j + 1)` for `j < k`, the sum of subwindow log-likelihoods
equals the full horizon-$T$ `enkfLogLikelihood`. -/
theorem sum_enkfSubwindowLogLikelihood_eq_enkfLogLikelihood {τ : ℕ → ℕ} {k T : ℕ}
    (h₀ : τ 0 = 0) (hk : τ k = T) (hmono : ∀ j < k, τ j ≤ τ (j + 1)) :
    ∑ j ∈ Finset.range k, enkfSubwindowLogLikelihood M y z₀ ζ η (τ j) (τ (j + 1)) =
      enkfLogLikelihood M y z₀ ζ η T := by
  rw [(sum_enkfSubwindowLogLikelihood_range_aux M y z₀ ζ η hmono).2, h₀, hk,
    enkfSubwindowLogLikelihood_zero]

/-- Uniform-length TBPTT decomposition across `k` subwindows of length `L` (`T = k * L`). -/
theorem sum_uniform_enkfSubwindowLogLikelihood_eq_enkfLogLikelihood (k L : ℕ) :
    ∑ j ∈ Finset.range k, enkfSubwindowLogLikelihood M y z₀ ζ η (j * L) ((j + 1) * L) =
      enkfLogLikelihood M y z₀ ζ η (k * L) :=
  sum_enkfSubwindowLogLikelihood_eq_enkfLogLikelihood M y z₀ ζ η (Nat.zero_mul L) rfl
    fun j _ ↦ Nat.mul_le_mul_right L (Nat.le_succ j)

end WoodburyDefsAndTBPTT

/-- **End-to-End Particle Trajectory Equivalence**: for $N \ge 2$ and positive-definite observation
noise covariances $R_s \succ 0$ on $1 \le s \le T$, the $O(N^3)$ Woodbury linear-system EnKF
recursion produces identically the same particle ensemble $z_t^{1:N}$ as direct $O(d_y^3)$ EnKF at
every time step $t \le T$. -/
theorem enkfWoodburyParticles_eq_enkfParticles (hN : 2 ≤ N) (M : ReducedOrderSSM dz du dy) {T : ℕ}
    (hR : ∀ s ∈ Finset.Icc 1 T, (M.R s).PosDef)
    (y : ℕ → EuclideanSpace ℝ dy) (z₀ : Fin N → EuclideanSpace ℝ dz)
    (ζ : ℕ → Fin N → EuclideanSpace ℝ dz) (η : ℕ → Fin N → EuclideanSpace ℝ dy)
    {t : ℕ} (ht : t ≤ T) :
    enkfWoodburyParticles M y z₀ ζ η t = enkfParticles M y z₀ ζ η t := by
  induction t with
  | zero => rfl
  | succ s ih =>
    have hsT : s ≤ T := Nat.le_of_succ_le ht
    have hs_mem : s + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨Nat.succ_pos s, ht⟩
    rw [enkfWoodburyParticles_succ, enkfParticles_succ, ih hsT,
      enkfWoodburyAnalysisStep_eq_enkfAnalysisStep hN (M.combinedObsOp (s + 1))
        (hR (s + 1) hs_mem)]

/-- Forecast ensemble agreement between $O(N^3)$ Woodbury EnKF and direct $O(d_y^3)$ EnKF for
every $t \in \mathrm{Icc}\,1\,T$ when $N \ge 2$ and $R_s \succ 0$ on $1 \le s \le T$. -/
theorem enkfWoodburyForecastParticles_eq_enkfForecastParticles (hN : 2 ≤ N)
    (M : ReducedOrderSSM dz du dy) {T : ℕ} (hR : ∀ s ∈ Finset.Icc 1 T, (M.R s).PosDef)
    (y : ℕ → EuclideanSpace ℝ dy) (z₀ : Fin N → EuclideanSpace ℝ dz)
    (ζ : ℕ → Fin N → EuclideanSpace ℝ dz) (η : ℕ → Fin N → EuclideanSpace ℝ dy)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    enkfWoodburyForecastParticles M y z₀ ζ η t = enkfForecastParticles M y z₀ ζ η t := by
  have hprev : t - 1 ≤ T := Nat.le_trans (Nat.sub_le t 1) (Finset.mem_Icc.mp ht).2
  rw [enkfWoodburyForecastParticles_def, enkfForecastParticles_def,
    enkfWoodburyParticles_eq_enkfParticles hN M hR y z₀ ζ η hprev]

/-- **End-to-End Log-Likelihood Equivalence**: for $N \ge 2$ and $R_t \succ 0$ on $1 \le t \le T$,
the $O(N^3)$ Woodbury EnKF log-likelihood estimator equals the direct $O(d_y^3)$ EnKF
log-likelihood estimator identically across the full $T$-step assimilation horizon. -/
theorem enkfWoodburyLogLikelihood_eq_enkfLogLikelihood (hN : 2 ≤ N)
    (M : ReducedOrderSSM dz du dy) {T : ℕ} (hR : ∀ t ∈ Finset.Icc 1 T, (M.R t).PosDef)
    (y : ℕ → EuclideanSpace ℝ dy) (z₀ : Fin N → EuclideanSpace ℝ dz)
    (ζ : ℕ → Fin N → EuclideanSpace ℝ dz) (η : ℕ → Fin N → EuclideanSpace ℝ dy) :
    enkfWoodburyLogLikelihood M y z₀ ζ η T = enkfLogLikelihood M y z₀ ζ η T := by
  rw [enkfWoodburyLogLikelihood_def, enkfLogLikelihood_def]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [enkfWoodburyForecastParticles_eq_enkfForecastParticles hN M hR y z₀ ζ η ht,
    enkfWoodburyLogLikelihoodStep_eq_enkfLogLikelihoodStep hN (M.combinedObsOp t) (hR t ht)]

end WoodburySequentialAndTBPTT

end Papers.arxiv_2301_11961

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

public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2406_18066.KalmanGainLearning

import Mathlib.Probability.Independence.InfinitePi

/-!
# Linear 3DVar Filter: Multi-Step Moments, Error Covariance, and Observation Covariance

This module formalizes the perturbed-observation linear 3DVar filter recursion, its single-step
and multi-step inductive conditional mean and Joseph covariance derivations, unconditional mean
unbiasedness, multi-step state-estimation error covariance propagation (for both the deterministic
filter mean and the perturbed-observation trajectory), and the observation covariance identities
(together with 1D Gaussian product-measure realizations) from Appendix A.1 of Eviatar Bach,
Ricardo Baptista, Enoch Luk, and Andrew Stuart, *Learning Optimal Filters Using Variational
Inference*, arXiv:2406.18066 (v1), under standard Lean axioms.

## Main declarations

- State, observation, 3DVar, and estimation-error trajectories (`Papers.arxiv_2406_18066`):
  `trueStateSeq`, `trueObsSeq`, `linear3DVarForecastStep`, `linear3DVarAnalysisStep`,
  `linear3DVarSeq`, `linear3DVarForecastStep_sub_mean`, `forecastError_eq`,
  `linear3DVar_analysis_centered_eq`, `analysisError_eq`, `estimationErrorSeq`,
  `estimationErrorSeq_zero`, `estimationErrorSeq_succ`, `perturbedErrorSeq`,
  `perturbedErrorSeq_def`, `perturbedErrorSeq_apply`, `perturbedErrorSeq_zero`,
  `perturbedErrorSeq_succ`.
- Single-step and multi-step conditional moments (`Papers.arxiv_2406_18066`):
  `vecMean_linear3DVarForecastStep`, `vecMean_linear3DVarAnalysisStep_const`,
  `linear3DVar_forecast_cov_eq`, `linear3DVar_analysis_cov_eq_joseph`, `memLp_trueStateSeq`,
  `memLp_linear3DVarSeq`, `vecMean_linear3DVarSeq_const`,
  `vecMean_linear3DVarForecastStep_const`, `vecCov_linear3DVarSeq_const`,
  `vecCov_linear3DVarForecastStep_const`.
- Unconditional mean unbiasedness and multi-step error covariance (`Papers.arxiv_2406_18066`):
  `vecMean_trueStateSeq_succ`, `unbiased_mean_linear3DVar`, `vecMean_perturbedErrorSeq_eq_zero`,
  `errorCov_step_eq_joseph`, `memLp_estimationErrorSeq`,
  `vecCov_estimationErrorSeq_eq_fixedGainCovSeq`, `vecCov_eq_secondMoment_of_vecMean_eq_zero`,
  `memLp_perturbedErrorSeq`, `vecCov_perturbedErrorSeq_eq_two_smul_fixedGainCovSeq`,
  `exists_perturbedErrorSeq_cov_ne_fixedGainCovSeq`.
- Observation covariance and 1D Gaussian counterexample (`Papers.arxiv_2406_18066`):
  `obs_conditional_residual_cov_eq_gamma`, `obs_unconditional_cov_eq_add_state_cov`,
  `exists_obs_unconditional_cov_ne_gamma`.

## Source correspondence

- Appendix A.1 (`\label{sec:gain_appendix}`, Eq. `\label{eq:3dvar_linear}`, and derivation of
  Eqs. `\label{eq:kalman_fixed_cov_pred}`–`\label{eq:kalman_fixed_cov_cov_ana}`):
  `trueStateSeq`, `trueObsSeq`, `linear3DVarForecastStep`, `linear3DVarAnalysisStep`,
  `linear3DVarSeq`, `estimationErrorSeq`, `perturbedErrorSeq`, `perturbedErrorSeq_succ`,
  `vecMean_linear3DVarForecastStep`, `vecMean_linear3DVarAnalysisStep_const`,
  `linear3DVar_forecast_cov_eq`, `linear3DVar_analysis_cov_eq_joseph`,
  `vecMean_linear3DVarSeq_const`, `vecMean_linear3DVarForecastStep_const`,
  `vecCov_linear3DVarSeq_const`, `vecCov_linear3DVarForecastStep_const`,
  `unbiased_mean_linear3DVar`, `vecMean_perturbedErrorSeq_eq_zero`, `errorCov_step_eq_joseph`,
  `vecCov_estimationErrorSeq_eq_fixedGainCovSeq`, `vecCov_eq_secondMoment_of_vecMean_eq_zero`,
  `vecCov_perturbedErrorSeq_eq_two_smul_fixedGainCovSeq`,
  `exists_perturbedErrorSeq_cov_ne_fixedGainCovSeq`, `obs_conditional_residual_cov_eq_gamma`,
  `obs_unconditional_cov_eq_add_state_cov`, `exists_obs_unconditional_cov_ne_gamma`.

## Formalization notes

- Appendix A.1 (`ex_article.tex`, line 605): the text writes that
  $\mathbb{E}[(y^\dagger_j - H \mathbb{E}[v_j])(y^\dagger_j - H \mathbb{E}[v_j])^\top] = \Gamma$.
  The unconditional covariance around $H \mathbb{E}[v^\dagger_j]$ is
  $H\,\mathrm{Cov}(v^\dagger_j)\,H^\top + \Gamma$ (`obs_unconditional_cov_eq_add_state_cov`),
  while the residual $y^\dagger_j - H v^\dagger_j$ has covariance $\Gamma$
  (`obs_conditional_residual_cov_eq_gamma`). A 1D Gaussian product-measure realization where
  $H\,\mathrm{Cov}(v^\dagger)\,H^\top + \Gamma = 2 \neq 1 = \Gamma$ is proved in
  `exists_obs_unconditional_cov_ne_gamma`.
- Appendix A.1 (`ex_article.tex`, line 616): the text states that the Joseph covariance update for
  $C_j$ coincides with $\mathbb{E}[(v^\dagger_j - v_j)(v^\dagger_j - v_j)^\top]$. This holds for
  the deterministic filter mean $m_j$ (`vecCov_estimationErrorSeq_eq_fixedGainCovSeq` on
  `estimationErrorSeq`), whereas for the perturbed-observation random vector $v_j$
  (`linear3DVarSeq`) with independent synthetic noises $\xi_j, \eta_j$ and initial $v_0$, the
  error $v^\dagger_j - v_j$ (`perturbedErrorSeq`) has zero mean
  (`vecMean_perturbedErrorSeq_eq_zero`), so its uncentered second moment equals its covariance
  (`vecCov_eq_secondMoment_of_vecMean_eq_zero`), which is $2 C_j$
  (`vecCov_perturbedErrorSeq_eq_two_smul_fixedGainCovSeq`,
  `exists_perturbedErrorSeq_cov_ne_fixedGainCovSeq`).
-/

public section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MatrixOrder

namespace Papers.arxiv_2406_18066

/-! ### 1. State, Observation, 3DVar, and Estimation-Error Trajectories -/

section Linear3DVarTrajectories

variable {Ω ι κ : Type*} [Fintype ι]

/-- True linear state sequence $v^\dagger_{j+1}(\omega) = A v^\dagger_j(\omega) + \xi_j(\omega)$
initialized at $v_0$. -/
def trueStateSeq (A : Matrix ι ι ℝ) (v₀ : Ω → ι → ℝ) (ξ : ℕ → Ω → ι → ℝ) : ℕ → Ω → ι → ℝ
  | 0 => v₀
  | j + 1 => fun ω ↦ A *ᵥ trueStateSeq A v₀ ξ j ω + ξ j ω

/-- Definitional recursor form of `trueStateSeq`. -/
lemma trueStateSeq_def (A : Matrix ι ι ℝ) (v₀ : Ω → ι → ℝ) (ξ : ℕ → Ω → ι → ℝ) :
    trueStateSeq A v₀ ξ = Nat.rec v₀ fun j vj ω ↦ A *ᵥ vj ω + ξ j ω := by
  funext j
  induction j with
  | zero => rfl
  | succ j ih =>
    funext ω
    change A *ᵥ trueStateSeq A v₀ ξ j ω + ξ j ω = _
    rw [ih]

/-- Initial true state `trueStateSeq A v₀ ξ 0 = v₀`. -/
@[simp, grind =] lemma trueStateSeq_zero (A : Matrix ι ι ℝ) (v₀ : Ω → ι → ℝ)
    (ξ : ℕ → Ω → ι → ℝ) : trueStateSeq A v₀ ξ 0 = v₀ := by rfl

/-- One-step transition of `trueStateSeq` at step $j + 1$. -/
@[simp, grind =] lemma trueStateSeq_succ (A : Matrix ι ι ℝ) (v₀ : Ω → ι → ℝ)
    (ξ : ℕ → Ω → ι → ℝ) (j : ℕ) (ω : Ω) :
    trueStateSeq A v₀ ξ (j + 1) ω = A *ᵥ trueStateSeq A v₀ ξ j ω + ξ j ω := by rfl

/-- True linear observation sequence
$y^\dagger_{j+1}(\omega) = H v^\dagger_{j+1}(\omega) + \eta^\dagger_{j+1}(\omega)$ indexed by
$j \in \mathbb{N}$ (representing observation epoch $j + 1$). -/
def trueObsSeq (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (v₀ : Ω → ι → ℝ)
    (ξ : ℕ → Ω → ι → ℝ) (η : ℕ → Ω → κ → ℝ) (j : ℕ) (ω : Ω) : κ → ℝ :=
  H *ᵥ trueStateSeq A v₀ ξ (j + 1) ω + η j ω

/-- Definitional unfolding of `trueObsSeq`. -/
lemma trueObsSeq_def (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (v₀ : Ω → ι → ℝ)
    (ξ : ℕ → Ω → ι → ℝ) (η : ℕ → Ω → κ → ℝ) :
    trueObsSeq A H v₀ ξ η =
      fun j ω ↦ H *ᵥ trueStateSeq A v₀ ξ (j + 1) ω + η j ω := by rfl

/-- Pointwise evaluation of `trueObsSeq` at step $j$ and sample $\omega$. -/
@[simp, grind =] lemma trueObsSeq_apply (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (v₀ : Ω → ι → ℝ)
    (ξ : ℕ → Ω → ι → ℝ) (η : ℕ → Ω → κ → ℝ) (j : ℕ) (ω : Ω) :
    trueObsSeq A H v₀ ξ η j ω = H *ᵥ trueStateSeq A v₀ ξ (j + 1) ω + η j ω := by rfl

/-- Single-step perturbed-observation linear 3DVar forecast random vector
$\widehat{v}_{j+1}(\omega) = A v_j(\omega) + \xi_j(\omega)$. -/
def linear3DVarForecastStep (A : Matrix ι ι ℝ) (v : Ω → ι → ℝ) (ξ : Ω → ι → ℝ) (ω : Ω) :
    ι → ℝ := A *ᵥ v ω + ξ ω

/-- Definitional unfolding of `linear3DVarForecastStep`. -/
lemma linear3DVarForecastStep_def (A : Matrix ι ι ℝ) (v : Ω → ι → ℝ) (ξ : Ω → ι → ℝ) :
    linear3DVarForecastStep A v ξ = fun ω ↦ A *ᵥ v ω + ξ ω := by rfl

/-- Pointwise evaluation of `linear3DVarForecastStep`. -/
@[simp, grind =] lemma linear3DVarForecastStep_apply (A : Matrix ι ι ℝ) (v : Ω → ι → ℝ)
    (ξ : Ω → ι → ℝ) (ω : Ω) :
    linear3DVarForecastStep A v ξ ω = A *ᵥ v ω + ξ ω := by rfl

/-- Pointwise centered forecast identity
$\widehat{v}_{j+1}(\omega) - \widehat{m}_{j+1} = A (v_j(\omega) - m_j) + \xi_j(\omega)$. -/
theorem linear3DVarForecastStep_sub_mean (A : Matrix ι ι ℝ) (v : Ω → ι → ℝ)
    (ξ : Ω → ι → ℝ) (m : ι → ℝ) (ω : Ω) :
    linear3DVarForecastStep A v ξ ω - fixedGainForecastMean A m =
      A *ᵥ (v ω - m) + ξ ω := by
  rw [linear3DVarForecastStep_apply, fixedGainForecastMean_def, mulVec_sub]; abel

/-- One-step state-estimation forecast error recursion:
$(A v^\dagger_j(\omega) + \xi^\dagger_j(\omega)) - A m_j(\omega) =
A (v^\dagger_j(\omega) - m_j(\omega)) + \xi^\dagger_j(\omega)$. -/
theorem forecastError_eq (A : Matrix ι ι ℝ) (vDag m ξDag : Ω → ι → ℝ) (ω : Ω) :
    (A *ᵥ vDag ω + ξDag ω) - fixedGainForecastMean A (m ω) =
      A *ᵥ (vDag ω - m ω) + ξDag ω := by
  rw [fixedGainForecastMean_def, mulVec_sub]; abel

variable [Fintype κ]

/-- Single-step perturbed-observation linear 3DVar analysis random vector
$v_{j+1}(\omega) = \widehat{v}_{j+1}(\omega) + K (y_{j+1}(\omega) + \eta_{j+1}(\omega) -
H \widehat{v}_{j+1}(\omega))$. -/
def linear3DVarAnalysisStep (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ)
    (vHat : Ω → ι → ℝ) (y : Ω → κ → ℝ) (η : Ω → κ → ℝ) (ω : Ω) : ι → ℝ :=
  vHat ω + K *ᵥ (y ω + η ω - H *ᵥ vHat ω)

/-- Definitional unfolding of `linear3DVarAnalysisStep`. -/
lemma linear3DVarAnalysisStep_def (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ)
    (vHat : Ω → ι → ℝ) (y : Ω → κ → ℝ) (η : Ω → κ → ℝ) :
    linear3DVarAnalysisStep H K vHat y η =
      fun ω ↦ vHat ω + K *ᵥ (y ω + η ω - H *ᵥ vHat ω) := by rfl

/-- Pointwise evaluation of `linear3DVarAnalysisStep`. -/
@[simp, grind =] lemma linear3DVarAnalysisStep_apply (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ)
    (vHat : Ω → ι → ℝ) (y : Ω → κ → ℝ) (η : Ω → κ → ℝ) (ω : Ω) :
    linear3DVarAnalysisStep H K vHat y η ω =
      vHat ω + K *ᵥ (y ω + η ω - H *ᵥ vHat ω) := by rfl

/-- Multi-step perturbed-observation linear 3DVar state sequence $v_j(\omega)$. -/
def linear3DVarSeq (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ)
    (v₀ : Ω → ι → ℝ) (y : ℕ → Ω → κ → ℝ) (ξ : ℕ → Ω → ι → ℝ) (η : ℕ → Ω → κ → ℝ) :
    ℕ → Ω → ι → ℝ
  | 0 => v₀
  | j + 1 =>
      linear3DVarAnalysisStep H K
        (linear3DVarForecastStep A (linear3DVarSeq A H K v₀ y ξ η j) (ξ j))
        (y j) (η j)

/-- Definitional recursor form of `linear3DVarSeq`. -/
lemma linear3DVarSeq_def (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ)
    (v₀ : Ω → ι → ℝ) (y : ℕ → Ω → κ → ℝ) (ξ : ℕ → Ω → ι → ℝ) (η : ℕ → Ω → κ → ℝ) :
    linear3DVarSeq A H K v₀ y ξ η =
      Nat.rec v₀ fun j vj ↦
        linear3DVarAnalysisStep H K (linear3DVarForecastStep A vj (ξ j)) (y j) (η j) := by
  funext j
  induction j with
  | zero => rfl
  | succ j ih =>
    change linear3DVarAnalysisStep H K
      (linear3DVarForecastStep A (linear3DVarSeq A H K v₀ y ξ η j) (ξ j)) (y j) (η j) = _
    rw [ih]

/-- Initial 3DVar state `linear3DVarSeq A H K v₀ y ξ η 0 = v₀`. -/
@[simp, grind =] lemma linear3DVarSeq_zero (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ)
    (K : Matrix ι κ ℝ) (v₀ : Ω → ι → ℝ) (y : ℕ → Ω → κ → ℝ) (ξ : ℕ → Ω → ι → ℝ)
    (η : ℕ → Ω → κ → ℝ) : linear3DVarSeq A H K v₀ y ξ η 0 = v₀ := by rfl

/-- One-step transition of `linear3DVarSeq` at step $j + 1$. -/
@[simp, grind =] lemma linear3DVarSeq_succ (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ)
    (K : Matrix ι κ ℝ) (v₀ : Ω → ι → ℝ) (y : ℕ → Ω → κ → ℝ) (ξ : ℕ → Ω → ι → ℝ)
    (η : ℕ → Ω → κ → ℝ) (j : ℕ) (ω : Ω) :
    linear3DVarSeq A H K v₀ y ξ η (j + 1) ω =
      linear3DVarAnalysisStep H K
        (linear3DVarForecastStep A (linear3DVarSeq A H K v₀ y ξ η j) (ξ j))
        (y j) (η j) ω := by rfl

/-- Pointwise centered analysis identity for a deterministic observation vector $y$:
$v_{j+1}(\omega) - m_{j+1} = (I - K H)(\widehat{v}_{j+1}(\omega) - \widehat{m}_{j+1}) +
K \eta_{j+1}(\omega)$. -/
theorem linear3DVar_analysis_centered_eq [DecidableEq ι] (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ)
    (vHat : Ω → ι → ℝ) (mHat : ι → ℝ) (y : κ → ℝ) (η : Ω → κ → ℝ) (ω : Ω) :
    linear3DVarAnalysisStep H K vHat (fun _ ↦ y) η ω -
        fixedGainAnalysisMean H K mHat y =
      (1 - K * H) *ᵥ (vHat ω - mHat) + K *ᵥ η ω := by
  rw [linear3DVarAnalysisStep_apply, fixedGainAnalysisMean_def]
  simp only [mulVec_sub, mulVec_add, sub_mulVec, one_mulVec, mulVec_mulVec]; abel

/-- One-step state-estimation analysis error recursion: when
$y^\dagger_{j+1}(\omega) = H v^\dagger_{j+1}(\omega) + \eta^\dagger_{j+1}(\omega)$ and
$m_{j+1}(\omega) = \widehat{m}_{j+1}(\omega) + K(y^\dagger_{j+1}(\omega) -
H \widehat{m}_{j+1}(\omega))$, the state-estimation error
$e_{j+1}(\omega) = v^\dagger_{j+1}(\omega) - m_{j+1}(\omega)$ satisfies
$e_{j+1}(\omega) = (I - K H)(v^\dagger_{j+1}(\omega) - \widehat{m}_{j+1}(\omega)) -
K \eta^\dagger_{j+1}(\omega)$. -/
theorem analysisError_eq [DecidableEq ι] (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ)
    (vDagNext mHat : Ω → ι → ℝ) (ηDag : Ω → κ → ℝ) (ω : Ω) :
    vDagNext ω - fixedGainAnalysisMean H K (mHat ω) (H *ᵥ vDagNext ω + ηDag ω) =
      (1 - K * H) *ᵥ (vDagNext ω - mHat ω) - K *ᵥ ηDag ω := by
  rw [fixedGainAnalysisMean_def]
  simp only [mulVec_add, mulVec_sub, sub_mulVec, one_mulVec, mulVec_mulVec]; abel

/-- Multi-step state-estimation error sequence
$e_j(\omega) = v^\dagger_j(\omega) - m_j(\omega)$ for the fixed-gain linear filter driven by the
true observation trajectory $y^\dagger(\omega)$. -/
def estimationErrorSeq (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ)
    (m₀ : ι → ℝ) (v₀Dag : Ω → ι → ℝ) (ξDag : ℕ → Ω → ι → ℝ) (ηDag : ℕ → Ω → κ → ℝ)
    (j : ℕ) (ω : Ω) : ι → ℝ :=
  trueStateSeq A v₀Dag ξDag j ω -
    fixedGainMeanSeq A H K m₀ (fun k ↦ trueObsSeq A H v₀Dag ξDag ηDag k ω) j

/-- Definitional unfolding of `estimationErrorSeq`. -/
lemma estimationErrorSeq_def (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ)
    (m₀ : ι → ℝ) (v₀Dag : Ω → ι → ℝ) (ξDag : ℕ → Ω → ι → ℝ) (ηDag : ℕ → Ω → κ → ℝ) :
    estimationErrorSeq A H K m₀ v₀Dag ξDag ηDag = fun j ω ↦
      trueStateSeq A v₀Dag ξDag j ω -
        fixedGainMeanSeq A H K m₀ (fun k ↦ trueObsSeq A H v₀Dag ξDag ηDag k ω) j := by rfl

/-- Pointwise evaluation of `estimationErrorSeq`. -/
@[simp, grind =] lemma estimationErrorSeq_apply (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ)
    (K : Matrix ι κ ℝ) (m₀ : ι → ℝ) (v₀Dag : Ω → ι → ℝ) (ξDag : ℕ → Ω → ι → ℝ)
    (ηDag : ℕ → Ω → κ → ℝ) (j : ℕ) (ω : Ω) :
    estimationErrorSeq A H K m₀ v₀Dag ξDag ηDag j ω =
      trueStateSeq A v₀Dag ξDag j ω -
        fixedGainMeanSeq A H K m₀ (fun k ↦ trueObsSeq A H v₀Dag ξDag ηDag k ω) j := by rfl

/-- Initial state-estimation error $e_0(\omega) = v^\dagger_0(\omega) - m_0$. -/
lemma estimationErrorSeq_zero (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ)
    (m₀ : ι → ℝ) (v₀Dag : Ω → ι → ℝ) (ξDag : ℕ → Ω → ι → ℝ) (ηDag : ℕ → Ω → κ → ℝ) (ω : Ω) :
    estimationErrorSeq A H K m₀ v₀Dag ξDag ηDag 0 ω = v₀Dag ω - m₀ := by
  rw [estimationErrorSeq_apply, trueStateSeq_zero, fixedGainMeanSeq_zero]

/-- One-step recursion for the state-estimation error:
$e_{j+1}(\omega) = (I - K H)(A e_j(\omega) + \xi^\dagger_j(\omega)) - K \eta^\dagger_j(\omega)$. -/
theorem estimationErrorSeq_succ [DecidableEq ι] (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ)
    (K : Matrix ι κ ℝ) (m₀ : ι → ℝ) (v₀Dag : Ω → ι → ℝ) (ξDag : ℕ → Ω → ι → ℝ)
    (ηDag : ℕ → Ω → κ → ℝ) (j : ℕ) (ω : Ω) :
    estimationErrorSeq A H K m₀ v₀Dag ξDag ηDag (j + 1) ω =
      (1 - K * H) *ᵥ (A *ᵥ estimationErrorSeq A H K m₀ v₀Dag ξDag ηDag j ω + ξDag j ω) -
        K *ᵥ ηDag j ω := by
  rw [estimationErrorSeq_apply, fixedGainMeanSeq_succ, trueObsSeq_apply,
    analysisError_eq H K (trueStateSeq A v₀Dag ξDag (j + 1))
      (fun ω' ↦ fixedGainForecastMean A
        (fixedGainMeanSeq A H K m₀ (fun k ↦ trueObsSeq A H v₀Dag ξDag ηDag k ω') j))
      (ηDag j) ω,
    trueStateSeq_succ,
    forecastError_eq A (trueStateSeq A v₀Dag ξDag j)
      (fun ω' ↦ fixedGainMeanSeq A H K m₀ (fun k ↦ trueObsSeq A H v₀Dag ξDag ηDag k ω') j)
      (ξDag j) ω,
    ← estimationErrorSeq_apply]

/-- Perturbed-observation 3DVar state-estimation error sequence
$\widetilde{e}_j(\omega) = v^\dagger_j(\omega) - v_j(\omega)$ for the perturbed-observation
linear 3DVar trajectory `linear3DVarSeq` driven by the true observation sequence
`trueObsSeq`. -/
def perturbedErrorSeq (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ)
    (v₀ v₀Dag : Ω → ι → ℝ) (ξ ξDag : ℕ → Ω → ι → ℝ) (η ηDag : ℕ → Ω → κ → ℝ)
    (j : ℕ) (ω : Ω) : ι → ℝ :=
  trueStateSeq A v₀Dag ξDag j ω -
    linear3DVarSeq A H K v₀ (trueObsSeq A H v₀Dag ξDag ηDag) ξ η j ω

/-- Definitional unfolding of `perturbedErrorSeq`. -/
lemma perturbedErrorSeq_def (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ)
    (v₀ v₀Dag : Ω → ι → ℝ) (ξ ξDag : ℕ → Ω → ι → ℝ) (η ηDag : ℕ → Ω → κ → ℝ) :
    perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag = fun j ω ↦
      trueStateSeq A v₀Dag ξDag j ω -
        linear3DVarSeq A H K v₀ (trueObsSeq A H v₀Dag ξDag ηDag) ξ η j ω := by rfl

/-- Pointwise evaluation of `perturbedErrorSeq`. -/
@[simp, grind =] lemma perturbedErrorSeq_apply (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ)
    (K : Matrix ι κ ℝ) (v₀ v₀Dag : Ω → ι → ℝ) (ξ ξDag : ℕ → Ω → ι → ℝ)
    (η ηDag : ℕ → Ω → κ → ℝ) (j : ℕ) (ω : Ω) :
    perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag j ω =
      trueStateSeq A v₀Dag ξDag j ω -
        linear3DVarSeq A H K v₀ (trueObsSeq A H v₀Dag ξDag ηDag) ξ η j ω := by rfl

/-- Initial perturbed-observation 3DVar error
$\widetilde{e}_0(\omega) = v^\dagger_0(\omega) - v_0(\omega)$. -/
lemma perturbedErrorSeq_zero (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ)
    (v₀ v₀Dag : Ω → ι → ℝ) (ξ ξDag : ℕ → Ω → ι → ℝ) (η ηDag : ℕ → Ω → κ → ℝ) (ω : Ω) :
    perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag 0 ω = v₀Dag ω - v₀ ω := by rfl

/-- One-step recursion for the perturbed-observation 3DVar error:
$\widetilde{e}_{j+1}(\omega) =
(I - K H)(A \widetilde{e}_j(\omega) + (\xi^\dagger_j(\omega) - \xi_j(\omega))) -
K(\eta^\dagger_j(\omega) + \eta_j(\omega))$. -/
theorem perturbedErrorSeq_succ [DecidableEq ι] (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ)
    (K : Matrix ι κ ℝ) (v₀ v₀Dag : Ω → ι → ℝ) (ξ ξDag : ℕ → Ω → ι → ℝ)
    (η ηDag : ℕ → Ω → κ → ℝ) (j : ℕ) (ω : Ω) :
    perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag (j + 1) ω =
      (1 - K * H) *ᵥ (A *ᵥ perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag j ω +
        (ξDag j ω - ξ j ω)) - K *ᵥ (ηDag j ω + η j ω) := by
  simp only [perturbedErrorSeq_apply, linear3DVarSeq_succ, linear3DVarAnalysisStep_apply,
    linear3DVarForecastStep_apply, trueObsSeq_apply, trueStateSeq_succ, mulVec_add, mulVec_sub,
    sub_mulVec, one_mulVec, mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  abel

end Linear3DVarTrajectories

/-! ### 2. Single-Step and Multi-Step Conditional Moments -/

section Linear3DVarMoments

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- First-moment propagation for `linear3DVarForecastStep`: if $\mathbb{E}[\xi] = 0$, then
$\mathbb{E}[A v + \xi] = A \mathbb{E}[v]$. -/
theorem vecMean_linear3DVarForecastStep {P : Measure Ω} (A : Matrix ι ι ℝ)
    {v ξ : Ω → ι → ℝ} (hv : ∀ i, Integrable (fun ω ↦ v ω i) P)
    (hξ : ∀ i, Integrable (fun ω ↦ ξ ω i) P) (hξ_mean : vecMean P ξ = 0) :
    vecMean P (linear3DVarForecastStep A v ξ) = fixedGainForecastMean A (vecMean P v) := by
  have hAv : ∀ i, Integrable (fun ω ↦ (A *ᵥ v ω) i) P := fun i ↦ by
    simp only [mulVec, dotProduct]
    exact integrable_finsetSum Finset.univ fun j _ ↦ (hv j).const_mul (A i j)
  rw [linear3DVarForecastStep_def, vecMean_add hAv hξ, vecMean_mulVec A hv, hξ_mean, add_zero,
    fixedGainForecastMean_def]

/-- First-moment propagation for `linear3DVarAnalysisStep` conditioned on a deterministic
observation vector $y$: if $\mathbb{E}[\eta] = 0$, then
$\mathbb{E}[v_{j+1}] = \widehat{m}_{j+1} + K(y - H \widehat{m}_{j+1})$. -/
theorem vecMean_linear3DVarAnalysisStep_const [Fintype κ] {P : Measure Ω}
    [IsProbabilityMeasure P] (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ)
    {vHat : Ω → ι → ℝ} (y : κ → ℝ) {η : Ω → κ → ℝ}
    (hv : ∀ i, Integrable (fun ω ↦ vHat ω i) P)
    (hη : ∀ k, Integrable (fun ω ↦ η ω k) P) (hη_mean : vecMean P η = 0) :
    vecMean P (linear3DVarAnalysisStep H K vHat (fun _ ↦ y) η) =
      fixedGainAnalysisMean H K (vecMean P vHat) y := by
  have hHv : ∀ k, Integrable (fun ω ↦ (H *ᵥ vHat ω) k) P := fun k ↦ by
    simp only [mulVec, dotProduct]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hv i).const_mul (H k i)
  have hyη : ∀ k, Integrable (fun ω ↦ (y + η ω) k) P :=
    fun k ↦ (integrable_const (y k)).add (hη k)
  have hInnov : ∀ k, Integrable (fun ω ↦ (y + η ω - H *ᵥ vHat ω) k) P :=
    fun k ↦ (hyη k).sub (hHv k)
  have hK : ∀ i, Integrable (fun ω ↦ (K *ᵥ (y + η ω - H *ᵥ vHat ω)) i) P := fun i ↦ by
    simp only [mulVec, dotProduct]
    exact integrable_finsetSum Finset.univ fun k _ ↦ (hInnov k).const_mul (K i k)
  rw [linear3DVarAnalysisStep_def, vecMean_add hv hK, vecMean_mulVec K hInnov,
    vecMean_sub (X := fun ω ↦ y + η ω) (Y := fun ω ↦ H *ᵥ vHat ω) hyη hHv,
    vecMean_add (X := fun _ ↦ y) (Y := η) (fun k ↦ integrable_const (y k)) hη,
    vecMean_const P y, hη_mean, add_zero, vecMean_mulVec H hv, fixedGainAnalysisMean_def]

/-- Forecast covariance derivation in the linear 3DVar model: if $v$ and $\xi$ are uncorrelated
with $\mathrm{Cov}(v) = C$ and $\mathrm{Cov}(\xi) = \Sigma$, then
$\mathrm{Cov}(A v + \xi) = A C A^\top + \Sigma$. -/
theorem linear3DVar_forecast_cov_eq {P : Measure Ω} [IsFiniteMeasure P] (A : Matrix ι ι ℝ)
    {v ξ : Ω → ι → ℝ} (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 P)
    (hξ : ∀ i, MemLp (fun ω ↦ ξ ω i) 2 P) (hUncorr : IsVecUncorrelated P v ξ) :
    vecCov P (linear3DVarForecastStep A v ξ) =
      fixedGainForecastCov A (vecCov P ξ) (vecCov P v) := by
  rw [linear3DVarForecastStep_def,
    vecCov_add_of_isVecUncorrelated (memLp_mulVec A hv) hξ
      (isVecUncorrelated_mulVec_left hv hξ hUncorr A),
    vecCov_mulVec A hv, fixedGainForecastCov_def]

/-- Analysis covariance derivation (Joseph formula) in the linear 3DVar model conditioned on a
deterministic observation vector $y$: if $\widehat{v}$ and $\eta$ are uncorrelated with
$\mathrm{Cov}(\widehat{v}) = \widehat{C}$ and $\mathrm{Cov}(\eta) = \Gamma$, then
$\mathrm{Cov}(v_{j+1}) = (I - K H)\widehat{C}(I - K H)^\top + K \Gamma K^\top$. -/
theorem linear3DVar_analysis_cov_eq_joseph [Fintype κ] [DecidableEq ι] {P : Measure Ω}
    [IsProbabilityMeasure P] (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ)
    {vHat : Ω → ι → ℝ} (y : κ → ℝ) {η : Ω → κ → ℝ}
    (hv : ∀ i, MemLp (fun ω ↦ vHat ω i) 2 P) (hη : ∀ k, MemLp (fun ω ↦ η ω k) 2 P)
    (hUncorr : IsVecUncorrelated P vHat η) :
    vecCov P (linear3DVarAnalysisStep H K vHat (fun _ ↦ y) η) =
      fixedGainAnalysisCov H (vecCov P η) K (vecCov P vHat) := by
  have hpt : linear3DVarAnalysisStep H K vHat (fun _ ↦ y) η =
      fun ω ↦ ((1 - K * H) *ᵥ vHat ω + K *ᵥ η ω) + K *ᵥ y := by
    funext ω
    simp only [linear3DVarAnalysisStep_apply, mulVec_sub, mulVec_add, sub_mulVec, one_mulVec,
      mulVec_mulVec]
    abel
  have h1 : ∀ i, MemLp (fun ω ↦ ((1 - K * H) *ᵥ vHat ω) i) 2 P :=
    memLp_mulVec (1 - K * H) hv
  have h2 : ∀ i, MemLp (fun ω ↦ (K *ᵥ η ω) i) 2 P := memLp_mulVec K hη
  have h12_int : ∀ i, Integrable
      (fun ω ↦ (((1 - K * H) *ᵥ vHat ω + K *ᵥ η ω) : ι → ℝ) i) P :=
    fun i ↦ ((h1 i).integrable one_le_two).add ((h2 i).integrable one_le_two)
  have hUncorr' : IsVecUncorrelated P (fun ω ↦ (1 - K * H) *ᵥ vHat ω) (fun ω ↦ K *ᵥ η ω) :=
    isVecUncorrelated_mulVec_right h1 hη
      (isVecUncorrelated_mulVec_left hv hη hUncorr (1 - K * H)) K
  rw [hpt, vecCov_add_const h12_int (K *ᵥ y),
    vecCov_add_of_isVecUncorrelated h1 h2 hUncorr',
    vecCov_mulVec (1 - K * H) hv, vecCov_mulVec K hη, fixedGainAnalysisCov_def]

/-- Coordinatewise $L^2(P)$ integrability of `trueStateSeq` at every step $j \in \mathbb{N}$. -/
lemma memLp_trueStateSeq {P : Measure Ω} (A : Matrix ι ι ℝ) {v₀ : Ω → ι → ℝ}
    {ξ : ℕ → Ω → ι → ℝ} (hv₀ : ∀ i, MemLp (fun ω ↦ v₀ ω i) 2 P)
    (hξ : ∀ j i, MemLp (fun ω ↦ ξ j ω i) 2 P) (j : ℕ) (i : ι) :
    MemLp (fun ω ↦ trueStateSeq A v₀ ξ j ω i) 2 P := by
  induction j generalizing i with
  | zero => exact hv₀ i
  | succ j ih => exact (memLp_mulVec A ih i).add (hξ j i)

/-- Coordinatewise integrability of `trueStateSeq` at every step $j \in \mathbb{N}$. -/
lemma integrable_trueStateSeq {P : Measure Ω} (A : Matrix ι ι ℝ) {v₀ : Ω → ι → ℝ}
    {ξ : ℕ → Ω → ι → ℝ} (hv₀ : ∀ i, Integrable (fun ω ↦ v₀ ω i) P)
    (hξ : ∀ j i, Integrable (fun ω ↦ ξ j ω i) P) (j : ℕ) (i : ι) :
    Integrable (fun ω ↦ trueStateSeq A v₀ ξ j ω i) P := by
  induction j generalizing i with
  | zero => exact hv₀ i
  | succ j ih =>
    have hA : Integrable (fun ω ↦ (A *ᵥ trueStateSeq A v₀ ξ j ω) i) P := by
      simp only [mulVec, dotProduct]
      exact integrable_finsetSum Finset.univ fun l _ ↦ (ih l).const_mul (A i l)
    exact hA.add (hξ j i)

/-- Coordinatewise integrability of `trueObsSeq` at every step $j \in \mathbb{N}$. -/
lemma integrable_trueObsSeq {P : Measure Ω} (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ)
    {v₀ : Ω → ι → ℝ} {ξ : ℕ → Ω → ι → ℝ} {η : ℕ → Ω → κ → ℝ}
    (hv₀ : ∀ i, Integrable (fun ω ↦ v₀ ω i) P)
    (hξ : ∀ j i, Integrable (fun ω ↦ ξ j ω i) P)
    (hη : ∀ j k, Integrable (fun ω ↦ η j ω k) P) (j : ℕ) (k : κ) :
    Integrable (fun ω ↦ trueObsSeq A H v₀ ξ η j ω k) P := by
  have hv1 := integrable_trueStateSeq A hv₀ hξ (j + 1)
  have hH : Integrable (fun ω ↦ (H *ᵥ trueStateSeq A v₀ ξ (j + 1) ω) k) P := by
    simp only [mulVec, dotProduct]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hv1 i).const_mul (H k i)
  exact hH.add (hη j k)

/-- Coordinatewise integrability of `linear3DVarSeq` at every step $j \in \mathbb{N}$. -/
lemma integrable_linear3DVarSeq [Fintype κ] {P : Measure Ω} (A : Matrix ι ι ℝ)
    (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ) {v₀ : Ω → ι → ℝ} {y : ℕ → Ω → κ → ℝ}
    {ξ : ℕ → Ω → ι → ℝ} {η : ℕ → Ω → κ → ℝ}
    (hv₀ : ∀ i, Integrable (fun ω ↦ v₀ ω i) P)
    (hy : ∀ j k, Integrable (fun ω ↦ y j ω k) P)
    (hξ : ∀ j i, Integrable (fun ω ↦ ξ j ω i) P)
    (hη : ∀ j k, Integrable (fun ω ↦ η j ω k) P) (j : ℕ) (i : ι) :
    Integrable (fun ω ↦ linear3DVarSeq A H K v₀ y ξ η j ω i) P := by
  induction j generalizing i with
  | zero => exact hv₀ i
  | succ j ih =>
    have hForecast : ∀ l, Integrable
        (fun ω ↦ linear3DVarForecastStep A (linear3DVarSeq A H K v₀ y ξ η j) (ξ j) ω l) P :=
      fun l ↦ by
        have hA : Integrable (fun ω ↦ (A *ᵥ linear3DVarSeq A H K v₀ y ξ η j ω) l) P := by
          simp only [mulVec, dotProduct]
          exact integrable_finsetSum Finset.univ fun m _ ↦ (ih m).const_mul (A l m)
        exact hA.add (hξ j l)
    have hH : ∀ k, Integrable
        (fun ω ↦ (H *ᵥ linear3DVarForecastStep A
          (linear3DVarSeq A H K v₀ y ξ η j) (ξ j) ω) k) P := fun k ↦ by
      simp only [mulVec, dotProduct]
      exact integrable_finsetSum Finset.univ fun l _ ↦ (hForecast l).const_mul (H k l)
    have hInnov : ∀ k, Integrable
        (fun ω ↦ (y j ω + η j ω - H *ᵥ linear3DVarForecastStep A
          (linear3DVarSeq A H K v₀ y ξ η j) (ξ j) ω) k) P := fun k ↦
      ((hy j k).add (hη j k)).sub (hH k)
    have hK : Integrable
        (fun ω ↦ (K *ᵥ (y j ω + η j ω - H *ᵥ linear3DVarForecastStep A
          (linear3DVarSeq A H K v₀ y ξ η j) (ξ j) ω)) i) P := by
      simp only [mulVec, dotProduct]
      exact integrable_finsetSum Finset.univ fun k _ ↦ (hInnov k).const_mul (K i k)
    exact (hForecast i).add hK

/-- Coordinatewise $L^2(P)$ integrability of `linear3DVarSeq` at every step $j \in \mathbb{N}$. -/
lemma memLp_linear3DVarSeq [Fintype κ] {P : Measure Ω} (A : Matrix ι ι ℝ)
    (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ) {v₀ : Ω → ι → ℝ} {y : ℕ → Ω → κ → ℝ}
    {ξ : ℕ → Ω → ι → ℝ} {η : ℕ → Ω → κ → ℝ}
    (hv₀ : ∀ i, MemLp (fun ω ↦ v₀ ω i) 2 P)
    (hy : ∀ j k, MemLp (fun ω ↦ y j ω k) 2 P)
    (hξ : ∀ j i, MemLp (fun ω ↦ ξ j ω i) 2 P)
    (hη : ∀ j k, MemLp (fun ω ↦ η j ω k) 2 P) (j : ℕ) (i : ι) :
    MemLp (fun ω ↦ linear3DVarSeq A H K v₀ y ξ η j ω i) 2 P := by
  induction j generalizing i with
  | zero => exact hv₀ i
  | succ j ih =>
    have hForecast : ∀ l, MemLp
        (fun ω ↦ linear3DVarForecastStep A (linear3DVarSeq A H K v₀ y ξ η j) (ξ j) ω l) 2 P :=
      fun l ↦ (memLp_mulVec A ih l).add (hξ j l)
    have hH : ∀ k, MemLp
        (fun ω ↦ (H *ᵥ linear3DVarForecastStep A
          (linear3DVarSeq A H K v₀ y ξ η j) (ξ j) ω) k) 2 P :=
      memLp_mulVec H hForecast
    have hInnov : ∀ k, MemLp
        (fun ω ↦ (y j ω + η j ω - H *ᵥ linear3DVarForecastStep A
          (linear3DVarSeq A H K v₀ y ξ η j) (ξ j) ω) k) 2 P :=
      fun k ↦ ((hy j k).add (hη j k)).sub (hH k)
    exact (hForecast i).add (memLp_mulVec K hInnov i)

/-- Multi-step conditional analysis mean identity for the linear 3DVar filter driven by a
deterministic observation sequence $y$: if $\mathbb{E}[v_0] = m_0$ and all noises $\xi_j, \eta_j$
have zero mean, then $\mathbb{E}[v_j] = m_j$ for every $j \in \mathbb{N}$. -/
theorem vecMean_linear3DVarSeq_const [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ) (m₀ : ι → ℝ)
    (y : ℕ → κ → ℝ) {v₀ : Ω → ι → ℝ} {ξ : ℕ → Ω → ι → ℝ} {η : ℕ → Ω → κ → ℝ}
    (hv₀ : ∀ i, Integrable (fun ω ↦ v₀ ω i) P)
    (hξ : ∀ j i, Integrable (fun ω ↦ ξ j ω i) P)
    (hη : ∀ j k, Integrable (fun ω ↦ η j ω k) P)
    (hm₀ : vecMean P v₀ = m₀)
    (hξ_mean : ∀ j, vecMean P (ξ j) = 0)
    (hη_mean : ∀ j, vecMean P (η j) = 0) (j : ℕ) :
    vecMean P (linear3DVarSeq A H K v₀ (fun k _ ↦ y k) ξ η j) =
      fixedGainMeanSeq A H K m₀ y j := by
  induction j with
  | zero => rw [linear3DVarSeq_zero, fixedGainMeanSeq_zero]; exact hm₀
  | succ j ih =>
    have hy_int : ∀ k l, Integrable (fun _ : Ω ↦ y k l) P := fun k l ↦ integrable_const (y k l)
    have hv_int := integrable_linear3DVarSeq A H K hv₀ hy_int hξ hη j
    have hForecast_int : ∀ i, Integrable
        (fun ω ↦ linear3DVarForecastStep A
          (linear3DVarSeq A H K v₀ (fun k _ ↦ y k) ξ η j) (ξ j) ω i) P := fun i ↦ by
      have hA : Integrable
          (fun ω ↦ (A *ᵥ linear3DVarSeq A H K v₀ (fun k _ ↦ y k) ξ η j ω) i) P := by
        simp only [mulVec, dotProduct]
        exact integrable_finsetSum Finset.univ fun l _ ↦ (hv_int l).const_mul (A i l)
      exact hA.add (hξ j i)
    change vecMean P (linear3DVarAnalysisStep H K
      (linear3DVarForecastStep A (linear3DVarSeq A H K v₀ (fun k _ ↦ y k) ξ η j) (ξ j))
      (fun _ ↦ y j) (η j)) =
      fixedGainMeanSeq A H K m₀ y (j + 1)
    rw [vecMean_linear3DVarAnalysisStep_const H K (y j) hForecast_int (hη j) (hη_mean j),
      vecMean_linear3DVarForecastStep A hv_int (hξ j) (hξ_mean j), ih, fixedGainMeanSeq_succ]

/-- Multi-step conditional forecast mean identity for the linear 3DVar filter driven by a
deterministic observation sequence $y$: $\mathbb{E}[\widehat{v}_{j+1}] = \widehat{m}_{j+1}$ for
every $j \in \mathbb{N}$. -/
theorem vecMean_linear3DVarForecastStep_const [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ) (m₀ : ι → ℝ)
    (y : ℕ → κ → ℝ) {v₀ : Ω → ι → ℝ} {ξ : ℕ → Ω → ι → ℝ} {η : ℕ → Ω → κ → ℝ}
    (hv₀ : ∀ i, Integrable (fun ω ↦ v₀ ω i) P)
    (hξ : ∀ j i, Integrable (fun ω ↦ ξ j ω i) P)
    (hη : ∀ j k, Integrable (fun ω ↦ η j ω k) P)
    (hm₀ : vecMean P v₀ = m₀)
    (hξ_mean : ∀ j, vecMean P (ξ j) = 0)
    (hη_mean : ∀ j, vecMean P (η j) = 0) (j : ℕ) :
    vecMean P (linear3DVarForecastStep A
        (linear3DVarSeq A H K v₀ (fun k _ ↦ y k) ξ η j) (ξ j)) =
      fixedGainForecastMeanSeq A H K m₀ y j := by
  have hy_int : ∀ k l, Integrable (fun _ : Ω ↦ y k l) P := fun k l ↦ integrable_const (y k l)
  have hv_int := integrable_linear3DVarSeq A H K hv₀ hy_int hξ hη j
  rw [vecMean_linear3DVarForecastStep A hv_int (hξ j) (hξ_mean j),
    vecMean_linear3DVarSeq_const A H K m₀ y hv₀ hξ hη hm₀ hξ_mean hη_mean j,
    fixedGainForecastMeanSeq_apply]

private lemma isVecUncorrelated_linear3DVarSeq_const_of_lt [Fintype κ]
    {τ : Type*} {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ) (y : ℕ → κ → ℝ)
    {v₀ : Ω → ι → ℝ} {ξ : ℕ → Ω → ι → ℝ} {η : ℕ → Ω → κ → ℝ} {Z : Ω → τ → ℝ}
    (hv₀ : ∀ i, MemLp (fun ω ↦ v₀ ω i) 2 P)
    (hξ : ∀ k i, MemLp (fun ω ↦ ξ k ω i) 2 P)
    (hη : ∀ k l, MemLp (fun ω ↦ η k ω l) 2 P)
    (hZ : ∀ t, MemLp (fun ω ↦ Z ω t) 2 P)
    (j : ℕ)
    (hv₀Z : IsVecUncorrelated P v₀ Z)
    (hξZ : ∀ k < j, IsVecUncorrelated P (ξ k) Z)
    (hηZ : ∀ k < j, IsVecUncorrelated P (η k) Z) :
    IsVecUncorrelated P (linear3DVarSeq A H K v₀ (fun k _ ↦ y k) ξ η j) Z := by
  classical
  induction j with
  | zero => exact hv₀Z
  | succ j ih =>
    have hy_mem : ∀ k l, MemLp (fun _ : Ω ↦ y k l) 2 P := fun k l ↦ memLp_const (y k l)
    have hvj_mem := memLp_linear3DVarSeq A H K hv₀ hy_mem hξ hη j
    have hvjZ : IsVecUncorrelated P (linear3DVarSeq A H K v₀ (fun k _ ↦ y k) ξ η j) Z :=
      ih (fun k hk ↦ hξZ k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hηZ k (Nat.lt_succ_of_lt hk))
    have hForecast_mem : ∀ i, MemLp
        (fun ω ↦ linear3DVarForecastStep A
          (linear3DVarSeq A H K v₀ (fun k _ ↦ y k) ξ η j) (ξ j) ω i) 2 P :=
      fun i ↦ (memLp_mulVec A hvj_mem i).add (hξ j i)
    have hForecastZ : IsVecUncorrelated P
        (linear3DVarForecastStep A (linear3DVarSeq A H K v₀ (fun k _ ↦ y k) ξ η j) (ξ j)) Z :=
      isVecUncorrelated_add_left (memLp_mulVec A hvj_mem) (hξ j) hZ
        (isVecUncorrelated_mulVec_left hvj_mem hZ hvjZ A) (hξZ j (Nat.lt_succ_self j))
    have hpt : linear3DVarSeq A H K v₀ (fun k _ ↦ y k) ξ η (j + 1) =
        fun ω ↦ ((1 - K * H) *ᵥ
          linear3DVarForecastStep A (linear3DVarSeq A H K v₀ (fun k _ ↦ y k) ξ η j) (ξ j) ω +
          K *ᵥ η j ω) + K *ᵥ y j := by
      funext ω
      simp only [linear3DVarSeq_succ, linear3DVarAnalysisStep_apply, mulVec_sub, mulVec_add,
        sub_mulVec, one_mulVec, mulVec_mulVec]
      abel
    have h1_mem := memLp_mulVec (1 - K * H) hForecast_mem
    have h2_mem := memLp_mulVec K (hη j)
    have h12_mem : ∀ i, MemLp
        (fun ω ↦ (((1 - K * H) *ᵥ
          linear3DVarForecastStep A (linear3DVarSeq A H K v₀ (fun k _ ↦ y k) ξ η j) (ξ j) ω +
          K *ᵥ η j ω) : ι → ℝ) i) 2 P :=
      fun i ↦ (h1_mem i).add (h2_mem i)
    have h12Z : IsVecUncorrelated P
        (fun ω ↦ (1 - K * H) *ᵥ
          linear3DVarForecastStep A (linear3DVarSeq A H K v₀ (fun k _ ↦ y k) ξ η j) (ξ j) ω +
          K *ᵥ η j ω) Z :=
      isVecUncorrelated_add_left h1_mem h2_mem hZ
        (isVecUncorrelated_mulVec_left hForecast_mem hZ hForecastZ (1 - K * H))
        (isVecUncorrelated_mulVec_left (hη j) hZ (hηZ j (Nat.lt_succ_self j)) K)
    rw [hpt]
    exact isVecUncorrelated_add_left h12_mem (fun i ↦ memLp_const ((K *ᵥ y j) i)) hZ
      h12Z (isVecUncorrelated_const_left (K *ᵥ y j) Z)

/-- Uncorrelatedness of the linear 3DVar state $v_j$ with future process and observation noises
$\xi_m, \eta_m$ ($m \ge j$) for a deterministic observation sequence $y$, derived from primitive
mutual uncorrelatedness of $(v_0, \xi, \eta)$. -/
theorem isVecUncorrelated_linear3DVarSeq_const_of_ge [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ) (y : ℕ → κ → ℝ)
    {v₀ : Ω → ι → ℝ} {ξ : ℕ → Ω → ι → ℝ} {η : ℕ → Ω → κ → ℝ}
    (hv₀ : ∀ i, MemLp (fun ω ↦ v₀ ω i) 2 P)
    (hξ : ∀ k i, MemLp (fun ω ↦ ξ k ω i) 2 P)
    (hη : ∀ k l, MemLp (fun ω ↦ η k ω l) 2 P)
    (hv₀ξ : ∀ k, IsVecUncorrelated P v₀ (ξ k))
    (hv₀η : ∀ k, IsVecUncorrelated P v₀ (η k))
    (hξξ : ∀ j k, j ≠ k → IsVecUncorrelated P (ξ j) (ξ k))
    (hηη : ∀ j k, j ≠ k → IsVecUncorrelated P (η j) (η k))
    (hξη : ∀ j k, IsVecUncorrelated P (ξ j) (η k))
    {j m : ℕ} (hjm : j ≤ m) :
    IsVecUncorrelated P (linear3DVarSeq A H K v₀ (fun k _ ↦ y k) ξ η j) (ξ m) ∧
      IsVecUncorrelated P (linear3DVarSeq A H K v₀ (fun k _ ↦ y k) ξ η j) (η m) :=
  ⟨isVecUncorrelated_linear3DVarSeq_const_of_lt A H K y hv₀ hξ hη (hξ m) j (hv₀ξ m)
      (fun k hk ↦ hξξ k m (Nat.ne_of_lt (Nat.lt_of_lt_of_le hk hjm)))
      (fun k _ ↦ (hξη m k).symm),
   isVecUncorrelated_linear3DVarSeq_const_of_lt A H K y hv₀ hξ hη (hη m) j (hv₀η m)
      (fun k _ ↦ hξη k m)
      (fun k hk ↦ hηη k m (Nat.ne_of_lt (Nat.lt_of_lt_of_le hk hjm)))⟩

/-- Multi-step conditional analysis covariance identity (Joseph recursion) for the linear 3DVar
filter driven by a deterministic observation sequence $y$: under primitive mutual uncorrelatedness
of $(v_0, \xi, \eta)$ with $\mathrm{Cov}(v_0) = C_0$, $\mathrm{Cov}(\xi_j) = Q$, and
$\mathrm{Cov}(\eta_j) = \Gamma$, $\mathrm{Cov}(v_j) = C_j$ for every $j \in \mathbb{N}$. -/
theorem vecCov_linear3DVarSeq_const [Fintype κ] [DecidableEq ι] {P : Measure Ω}
    [IsProbabilityMeasure P] (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (Q : Matrix ι ι ℝ)
    (Γ : Matrix κ κ ℝ) (K : Matrix ι κ ℝ) (C₀ : Matrix ι ι ℝ) (y : ℕ → κ → ℝ)
    {v₀ : Ω → ι → ℝ} {ξ : ℕ → Ω → ι → ℝ} {η : ℕ → Ω → κ → ℝ}
    (hv₀ : ∀ i, MemLp (fun ω ↦ v₀ ω i) 2 P)
    (hξ : ∀ k i, MemLp (fun ω ↦ ξ k ω i) 2 P)
    (hη : ∀ k l, MemLp (fun ω ↦ η k ω l) 2 P)
    (hC₀ : vecCov P v₀ = C₀)
    (hQ : ∀ k, vecCov P (ξ k) = Q)
    (hΓ : ∀ k, vecCov P (η k) = Γ)
    (hv₀ξ : ∀ k, IsVecUncorrelated P v₀ (ξ k))
    (hv₀η : ∀ k, IsVecUncorrelated P v₀ (η k))
    (hξξ : ∀ j k, j ≠ k → IsVecUncorrelated P (ξ j) (ξ k))
    (hηη : ∀ j k, j ≠ k → IsVecUncorrelated P (η j) (η k))
    (hξη : ∀ j k, IsVecUncorrelated P (ξ j) (η k)) (j : ℕ) :
    vecCov P (linear3DVarSeq A H K v₀ (fun k _ ↦ y k) ξ η j) =
      fixedGainCovSeq A H Q Γ K C₀ j := by
  induction j with
  | zero => rw [linear3DVarSeq_zero, fixedGainCovSeq_zero]; exact hC₀
  | succ j ih =>
    have hy_mem : ∀ k l, MemLp (fun _ : Ω ↦ y k l) 2 P := fun k l ↦ memLp_const (y k l)
    have hvj_mem := memLp_linear3DVarSeq A H K hv₀ hy_mem hξ hη j
    have ⟨hvjξ, hvjη⟩ :=
      isVecUncorrelated_linear3DVarSeq_const_of_ge A H K y hv₀ hξ hη hv₀ξ hv₀η hξξ hηη hξη
        (le_refl j)
    have hForecast_mem : ∀ i, MemLp
        (fun ω ↦ linear3DVarForecastStep A
          (linear3DVarSeq A H K v₀ (fun k _ ↦ y k) ξ η j) (ξ j) ω i) 2 P :=
      fun i ↦ (memLp_mulVec A hvj_mem i).add (hξ j i)
    have hForecastη : IsVecUncorrelated P
        (linear3DVarForecastStep A (linear3DVarSeq A H K v₀ (fun k _ ↦ y k) ξ η j) (ξ j))
        (η j) :=
      isVecUncorrelated_add_left (memLp_mulVec A hvj_mem) (hξ j) (hη j)
        (isVecUncorrelated_mulVec_left hvj_mem (hη j) hvjη A) (hξη j j)
    change vecCov P (linear3DVarAnalysisStep H K
      (linear3DVarForecastStep A (linear3DVarSeq A H K v₀ (fun k _ ↦ y k) ξ η j) (ξ j))
      (fun _ ↦ y j) (η j)) =
      fixedGainCovSeq A H Q Γ K C₀ (j + 1)
    rw [linear3DVar_analysis_cov_eq_joseph H K (y j) hForecast_mem (hη j) hForecastη,
      linear3DVar_forecast_cov_eq A hvj_mem (hξ j) hvjξ,
      ih, hQ j, hΓ j, fixedGainCovSeq_succ]

/-- Multi-step conditional forecast covariance identity for the linear 3DVar filter driven by a
deterministic observation sequence $y$: $\mathrm{Cov}(\widehat{v}_{j+1}) = \widehat{C}_{j+1}$ for
every $j \in \mathbb{N}$. -/
theorem vecCov_linear3DVarForecastStep_const [Fintype κ] [DecidableEq ι] {P : Measure Ω}
    [IsProbabilityMeasure P] (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (Q : Matrix ι ι ℝ)
    (Γ : Matrix κ κ ℝ) (K : Matrix ι κ ℝ) (C₀ : Matrix ι ι ℝ) (y : ℕ → κ → ℝ)
    {v₀ : Ω → ι → ℝ} {ξ : ℕ → Ω → ι → ℝ} {η : ℕ → Ω → κ → ℝ}
    (hv₀ : ∀ i, MemLp (fun ω ↦ v₀ ω i) 2 P)
    (hξ : ∀ k i, MemLp (fun ω ↦ ξ k ω i) 2 P)
    (hη : ∀ k l, MemLp (fun ω ↦ η k ω l) 2 P)
    (hC₀ : vecCov P v₀ = C₀)
    (hQ : ∀ k, vecCov P (ξ k) = Q)
    (hΓ : ∀ k, vecCov P (η k) = Γ)
    (hv₀ξ : ∀ k, IsVecUncorrelated P v₀ (ξ k))
    (hv₀η : ∀ k, IsVecUncorrelated P v₀ (η k))
    (hξξ : ∀ j k, j ≠ k → IsVecUncorrelated P (ξ j) (ξ k))
    (hηη : ∀ j k, j ≠ k → IsVecUncorrelated P (η j) (η k))
    (hξη : ∀ j k, IsVecUncorrelated P (ξ j) (η k)) (j : ℕ) :
    vecCov P (linear3DVarForecastStep A
        (linear3DVarSeq A H K v₀ (fun k _ ↦ y k) ξ η j) (ξ j)) =
      fixedGainForecastCovSeq A H Q Γ K C₀ j := by
  have hy_mem : ∀ k l, MemLp (fun _ : Ω ↦ y k l) 2 P := fun k l ↦ memLp_const (y k l)
  have hvj_mem := memLp_linear3DVarSeq A H K hv₀ hy_mem hξ hη j
  have hvjξ :=
    (isVecUncorrelated_linear3DVarSeq_const_of_ge A H K y hv₀ hξ hη hv₀ξ hv₀η hξξ hηη hξη
      (le_refl j)).1
  rw [linear3DVar_forecast_cov_eq A hvj_mem (hξ j) hvjξ,
    vecCov_linear3DVarSeq_const A H Q Γ K C₀ y hv₀ hξ hη hC₀ hQ hΓ hv₀ξ hv₀η hξξ hηη hξη j,
    hQ j, fixedGainForecastCovSeq_apply]

end Linear3DVarMoments

/-! ### 3. Unconditional Mean Unbiasedness and Multi-Step Error Covariance -/

section UnbiasednessAndErrorCov

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Exact expectation recursion $\mathbb{E}[v^\dagger_{j+1}] = A \mathbb{E}[v^\dagger_j]$ for the
true state trajectory when the process noise $\xi^\dagger_j$ has zero mean. -/
theorem vecMean_trueStateSeq_succ {P : Measure Ω} (A : Matrix ι ι ℝ) {v₀ : Ω → ι → ℝ}
    {ξ : ℕ → Ω → ι → ℝ} (hv₀ : ∀ i, Integrable (fun ω ↦ v₀ ω i) P)
    (hξ : ∀ j i, Integrable (fun ω ↦ ξ j ω i) P)
    (hξ_mean : ∀ j, vecMean P (ξ j) = 0) (j : ℕ) :
    vecMean P (trueStateSeq A v₀ ξ (j + 1)) = A *ᵥ vecMean P (trueStateSeq A v₀ ξ j) := by
  have hvj := integrable_trueStateSeq A hv₀ hξ j
  have hAvj : ∀ i, Integrable (fun ω ↦ (A *ᵥ trueStateSeq A v₀ ξ j ω) i) P := fun i ↦ by
    simp only [mulVec, dotProduct]
    exact integrable_finsetSum Finset.univ fun l _ ↦ (hvj l).const_mul (A i l)
  change vecMean P (fun ω ↦ A *ᵥ trueStateSeq A v₀ ξ j ω + ξ j ω) =
    A *ᵥ vecMean P (trueStateSeq A v₀ ξ j)
  rw [vecMean_add hAvj (hξ j), vecMean_mulVec A hvj, hξ_mean j, add_zero]

/-- Unconditional mean unbiasedness of the linear 3DVar filter: if
$\mathbb{E}[v_0] = \mathbb{E}[v^\dagger_0]$ and the noises
$\xi^\dagger_j, \eta^\dagger_j, \xi_j, \eta_j$ all have zero mean, then
$\mathbb{E}[v_j] = \mathbb{E}[v^\dagger_j]$ and
$\mathbb{E}[y^\dagger_{j+1}] = H \mathbb{E}[v^\dagger_{j+1}]$ for every $j \in \mathbb{N}$. -/
theorem unbiased_mean_linear3DVar [Fintype κ] {P : Measure Ω} (A : Matrix ι ι ℝ)
    (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ) {v₀ v₀Dag : Ω → ι → ℝ} {ξ ξDag : ℕ → Ω → ι → ℝ}
    {η ηDag : ℕ → Ω → κ → ℝ}
    (hv₀ : ∀ i, Integrable (fun ω ↦ v₀ ω i) P)
    (hv₀Dag : ∀ i, Integrable (fun ω ↦ v₀Dag ω i) P)
    (hξ : ∀ j i, Integrable (fun ω ↦ ξ j ω i) P)
    (hξDag : ∀ j i, Integrable (fun ω ↦ ξDag j ω i) P)
    (hη : ∀ j k, Integrable (fun ω ↦ η j ω k) P)
    (hηDag : ∀ j k, Integrable (fun ω ↦ ηDag j ω k) P)
    (hm₀ : vecMean P v₀ = vecMean P v₀Dag)
    (hξ_mean : ∀ j, vecMean P (ξ j) = 0)
    (hξDag_mean : ∀ j, vecMean P (ξDag j) = 0)
    (hη_mean : ∀ j, vecMean P (η j) = 0)
    (hηDag_mean : ∀ j, vecMean P (ηDag j) = 0) (j : ℕ) :
    vecMean P (linear3DVarSeq A H K v₀ (trueObsSeq A H v₀Dag ξDag ηDag) ξ η j) =
        vecMean P (trueStateSeq A v₀Dag ξDag j) ∧
      vecMean P (trueObsSeq A H v₀Dag ξDag ηDag j) =
        H *ᵥ vecMean P (trueStateSeq A v₀Dag ξDag (j + 1)) := by
  have hy_mean : ∀ m : ℕ,
      vecMean P (trueObsSeq A H v₀Dag ξDag ηDag m) =
        H *ᵥ vecMean P (trueStateSeq A v₀Dag ξDag (m + 1)) := fun m ↦ by
    have hv1 := integrable_trueStateSeq A hv₀Dag hξDag (m + 1)
    have hH : ∀ k, Integrable (fun ω ↦ (H *ᵥ trueStateSeq A v₀Dag ξDag (m + 1) ω) k) P :=
      fun k ↦ by
        simp only [mulVec, dotProduct]
        exact integrable_finsetSum Finset.univ fun i _ ↦ (hv1 i).const_mul (H k i)
    rw [trueObsSeq_def, vecMean_add hH (hηDag m), vecMean_mulVec H hv1, hηDag_mean m, add_zero]
  refine ⟨?_, hy_mean j⟩
  induction j with
  | zero => exact hm₀
  | succ j ih =>
    set ySeq := trueObsSeq A H v₀Dag ξDag ηDag
    have hy_int := integrable_trueObsSeq A H hv₀Dag hξDag hηDag
    have hv_int := integrable_linear3DVarSeq A H K hv₀ hy_int hξ hη j
    have hForecast_int : ∀ i, Integrable
        (fun ω ↦ linear3DVarForecastStep A
          (linear3DVarSeq A H K v₀ ySeq ξ η j) (ξ j) ω i) P := fun i ↦ by
      have hA : Integrable (fun ω ↦ (A *ᵥ linear3DVarSeq A H K v₀ ySeq ξ η j ω) i) P := by
        simp only [mulVec, dotProduct]
        exact integrable_finsetSum Finset.univ fun l _ ↦ (hv_int l).const_mul (A i l)
      exact hA.add (hξ j i)
    have hForecast_mean : vecMean P
        (linear3DVarForecastStep A (linear3DVarSeq A H K v₀ ySeq ξ η j) (ξ j)) =
          vecMean P (trueStateSeq A v₀Dag ξDag (j + 1)) := by
      rw [vecMean_linear3DVarForecastStep A hv_int (hξ j) (hξ_mean j),
        fixedGainForecastMean_def, ih,
        vecMean_trueStateSeq_succ A hv₀Dag hξDag hξDag_mean j]
    have hH_int : ∀ k, Integrable
        (fun ω ↦ (H *ᵥ linear3DVarForecastStep A
          (linear3DVarSeq A H K v₀ ySeq ξ η j) (ξ j) ω) k) P := fun k ↦ by
      simp only [mulVec, dotProduct]
      exact integrable_finsetSum Finset.univ fun i _ ↦ (hForecast_int i).const_mul (H k i)
    have hyη_int : ∀ k, Integrable (fun ω ↦ (ySeq j ω + η j ω) k) P :=
      fun k ↦ (hy_int j k).add (hη j k)
    have hInnov_int : ∀ k, Integrable
        (fun ω ↦ (ySeq j ω + η j ω - H *ᵥ linear3DVarForecastStep A
          (linear3DVarSeq A H K v₀ ySeq ξ η j) (ξ j) ω) k) P := fun k ↦
      (hyη_int k).sub (hH_int k)
    have hK_int : ∀ i, Integrable
        (fun ω ↦ (K *ᵥ (ySeq j ω + η j ω - H *ᵥ linear3DVarForecastStep A
          (linear3DVarSeq A H K v₀ ySeq ξ η j) (ξ j) ω)) i) P := fun i ↦ by
      simp only [mulVec, dotProduct]
      exact integrable_finsetSum Finset.univ fun k _ ↦ (hInnov_int k).const_mul (K i k)
    change vecMean P (linear3DVarAnalysisStep H K
      (linear3DVarForecastStep A (linear3DVarSeq A H K v₀ ySeq ξ η j) (ξ j))
      (ySeq j) (η j)) = vecMean P (trueStateSeq A v₀Dag ξDag (j + 1))
    rw [linear3DVarAnalysisStep_def, vecMean_add hForecast_int hK_int,
      vecMean_mulVec K hInnov_int,
      vecMean_sub (X := fun ω ↦ ySeq j ω + η j ω)
        (Y := fun ω ↦ H *ᵥ linear3DVarForecastStep A
          (linear3DVarSeq A H K v₀ ySeq ξ η j) (ξ j) ω) hyη_int hH_int,
      vecMean_add (X := ySeq j) (Y := η j) (hy_int j) (hη j), hη_mean j, add_zero,
      vecMean_mulVec H hForecast_int, hForecast_mean, hy_mean j, sub_self, mulVec_zero, add_zero]

/-- Under the unbiasedness hypotheses of `unbiased_mean_linear3DVar`, the perturbed-observation
3DVar error $\widetilde{e}_j = v^\dagger_j - v_j$ has zero mean:
$\mathbb{E}[\widetilde{e}_j] = 0$ for every $j \in \mathbb{N}$. -/
theorem vecMean_perturbedErrorSeq_eq_zero [Fintype κ] {P : Measure Ω} (A : Matrix ι ι ℝ)
    (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ) {v₀ v₀Dag : Ω → ι → ℝ} {ξ ξDag : ℕ → Ω → ι → ℝ}
    {η ηDag : ℕ → Ω → κ → ℝ}
    (hv₀ : ∀ i, Integrable (fun ω ↦ v₀ ω i) P)
    (hv₀Dag : ∀ i, Integrable (fun ω ↦ v₀Dag ω i) P)
    (hξ : ∀ j i, Integrable (fun ω ↦ ξ j ω i) P)
    (hξDag : ∀ j i, Integrable (fun ω ↦ ξDag j ω i) P)
    (hη : ∀ j k, Integrable (fun ω ↦ η j ω k) P)
    (hηDag : ∀ j k, Integrable (fun ω ↦ ηDag j ω k) P)
    (hm₀ : vecMean P v₀ = vecMean P v₀Dag)
    (hξ_mean : ∀ j, vecMean P (ξ j) = 0)
    (hξDag_mean : ∀ j, vecMean P (ξDag j) = 0)
    (hη_mean : ∀ j, vecMean P (η j) = 0)
    (hηDag_mean : ∀ j, vecMean P (ηDag j) = 0) (j : ℕ) :
    vecMean P (perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag j) = 0 := by
  have hpt : perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag j = fun ω ↦
      trueStateSeq A v₀Dag ξDag j ω -
        linear3DVarSeq A H K v₀ (trueObsSeq A H v₀Dag ξDag ηDag) ξ η j ω :=
    funext (perturbedErrorSeq_apply A H K v₀ v₀Dag ξ ξDag η ηDag j)
  have hvDag_int := integrable_trueStateSeq A hv₀Dag hξDag j
  have hv_int := integrable_linear3DVarSeq A H K hv₀
    (integrable_trueObsSeq A H hv₀Dag hξDag hηDag) hξ hη j
  have hUnbiased := (unbiased_mean_linear3DVar A H K hv₀ hv₀Dag hξ hξDag hη hηDag hm₀ hξ_mean
    hξDag_mean hη_mean hηDag_mean j).1
  rw [hpt, vecMean_sub hvDag_int hv_int, hUnbiased, sub_self]

/-- One-step state-estimation error covariance satisfies the Joseph formula: if the forecast error
$\widehat{e} = v^\dagger_{j+1} - \widehat{m}_{j+1}$ and the observation noise $\eta^\dagger_{j+1}$
are uncorrelated with $\mathrm{Cov}(\widehat{e}) = \widehat{C}$ and
$\mathrm{Cov}(\eta^\dagger_{j+1}) = \Gamma$, then the analysis error
$e_{j+1} = (I - K H)\widehat{e} - K \eta^\dagger_{j+1}$ has covariance
$(I - K H)\widehat{C}(I - K H)^\top + K \Gamma K^\top$. -/
theorem errorCov_step_eq_joseph [Fintype κ] [DecidableEq ι] {P : Measure Ω} [IsFiniteMeasure P]
    (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ) {eHat : Ω → ι → ℝ} {ηDag : Ω → κ → ℝ}
    (he : ∀ i, MemLp (fun ω ↦ eHat ω i) 2 P)
    (hη : ∀ k, MemLp (fun ω ↦ ηDag ω k) 2 P)
    (hUncorr : IsVecUncorrelated P eHat ηDag) :
    vecCov P (fun ω ↦ (1 - K * H) *ᵥ eHat ω - K *ᵥ ηDag ω) =
      fixedGainAnalysisCov H (vecCov P ηDag) K (vecCov P eHat) := by
  have hsub : (fun ω ↦ (1 - K * H) *ᵥ eHat ω - K *ᵥ ηDag ω) =
      fun ω ↦ (1 - K * H) *ᵥ eHat ω + (-K) *ᵥ ηDag ω := by
    ext ω i; simp [neg_mulVec, sub_eq_add_neg]
  have h1 : ∀ i, MemLp (fun ω ↦ ((1 - K * H) *ᵥ eHat ω) i) 2 P :=
    memLp_mulVec (1 - K * H) he
  have h2 : ∀ i, MemLp (fun ω ↦ ((-K) *ᵥ ηDag ω) i) 2 P := memLp_mulVec (-K) hη
  have hUncorr' : IsVecUncorrelated P (fun ω ↦ (1 - K * H) *ᵥ eHat ω)
      (fun ω ↦ (-K) *ᵥ ηDag ω) :=
    isVecUncorrelated_mulVec_right h1 hη
      (isVecUncorrelated_mulVec_left he hη hUncorr (1 - K * H)) (-K)
  rw [hsub, vecCov_add_of_isVecUncorrelated h1 h2 hUncorr',
    vecCov_mulVec (1 - K * H) he, vecCov_mulVec (-K) hη]
  simp only [Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, neg_neg,
    fixedGainAnalysisCov_def]

/-- Coordinatewise $L^2(P)$ integrability of `estimationErrorSeq` at every step
$j \in \mathbb{N}$. -/
lemma memLp_estimationErrorSeq [Fintype κ] {P : Measure Ω} [IsFiniteMeasure P]
    (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ) (m₀ : ι → ℝ)
    {v₀Dag : Ω → ι → ℝ} {ξDag : ℕ → Ω → ι → ℝ} {ηDag : ℕ → Ω → κ → ℝ}
    (hv₀ : ∀ i, MemLp (fun ω ↦ v₀Dag ω i) 2 P)
    (hξ : ∀ j i, MemLp (fun ω ↦ ξDag j ω i) 2 P)
    (hη : ∀ j k, MemLp (fun ω ↦ ηDag j ω k) 2 P) (j : ℕ) (i : ι) :
    MemLp (fun ω ↦ estimationErrorSeq A H K m₀ v₀Dag ξDag ηDag j ω i) 2 P := by
  classical
  induction j generalizing i with
  | zero =>
    simp only [estimationErrorSeq_zero, Pi.sub_apply]
    exact (hv₀ i).sub (memLp_const (m₀ i))
  | succ j ih =>
    have hpt : (fun ω ↦ estimationErrorSeq A H K m₀ v₀Dag ξDag ηDag (j + 1) ω i) =
        fun ω ↦ (((1 - K * H) *ᵥ
          (A *ᵥ estimationErrorSeq A H K m₀ v₀Dag ξDag ηDag j ω + ξDag j ω) -
          K *ᵥ ηDag j ω) : ι → ℝ) i := by
      funext ω; rw [estimationErrorSeq_succ]
    rw [hpt]
    have heHat : ∀ l, MemLp
        (fun ω ↦ (A *ᵥ estimationErrorSeq A H K m₀ v₀Dag ξDag ηDag j ω + ξDag j ω) l) 2 P :=
      fun l ↦ (memLp_mulVec A ih l).add (hξ j l)
    exact (memLp_mulVec (1 - K * H) heHat i).sub (memLp_mulVec K (hη j) i)

private lemma isVecUncorrelated_estimationErrorSeq_of_lt [Fintype κ]
    {τ : Type*} {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ) (m₀ : ι → ℝ)
    {v₀Dag : Ω → ι → ℝ} {ξDag : ℕ → Ω → ι → ℝ} {ηDag : ℕ → Ω → κ → ℝ} {Z : Ω → τ → ℝ}
    (hv₀ : ∀ i, MemLp (fun ω ↦ v₀Dag ω i) 2 P)
    (hξ : ∀ k i, MemLp (fun ω ↦ ξDag k ω i) 2 P)
    (hη : ∀ k l, MemLp (fun ω ↦ ηDag k ω l) 2 P)
    (hZ : ∀ t, MemLp (fun ω ↦ Z ω t) 2 P)
    (j : ℕ)
    (hv₀Z : IsVecUncorrelated P v₀Dag Z)
    (hξZ : ∀ k < j, IsVecUncorrelated P (ξDag k) Z)
    (hηZ : ∀ k < j, IsVecUncorrelated P (ηDag k) Z) :
    IsVecUncorrelated P (estimationErrorSeq A H K m₀ v₀Dag ξDag ηDag j) Z := by
  classical
  induction j with
  | zero =>
    have hpt : estimationErrorSeq A H K m₀ v₀Dag ξDag ηDag 0 = fun ω ↦ v₀Dag ω - m₀ :=
      funext (estimationErrorSeq_zero A H K m₀ v₀Dag ξDag ηDag)
    rw [hpt]
    exact isVecUncorrelated_sub_left hv₀ (fun i ↦ memLp_const (m₀ i)) hZ hv₀Z
      (isVecUncorrelated_const_left m₀ Z)
  | succ j ih =>
    have hej_mem := memLp_estimationErrorSeq A H K m₀ hv₀ hξ hη j
    have hejZ : IsVecUncorrelated P (estimationErrorSeq A H K m₀ v₀Dag ξDag ηDag j) Z :=
      ih (fun k hk ↦ hξZ k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hηZ k (Nat.lt_succ_of_lt hk))
    have heHat_mem : ∀ i, MemLp
        (fun ω ↦ (A *ᵥ estimationErrorSeq A H K m₀ v₀Dag ξDag ηDag j ω + ξDag j ω) i) 2 P :=
      fun i ↦ (memLp_mulVec A hej_mem i).add (hξ j i)
    have heHatZ : IsVecUncorrelated P
        (fun ω ↦ A *ᵥ estimationErrorSeq A H K m₀ v₀Dag ξDag ηDag j ω + ξDag j ω) Z :=
      isVecUncorrelated_add_left (memLp_mulVec A hej_mem) (hξ j) hZ
        (isVecUncorrelated_mulVec_left hej_mem hZ hejZ A) (hξZ j (Nat.lt_succ_self j))
    have hpt : estimationErrorSeq A H K m₀ v₀Dag ξDag ηDag (j + 1) =
        fun ω ↦ (1 - K * H) *ᵥ
          (A *ᵥ estimationErrorSeq A H K m₀ v₀Dag ξDag ηDag j ω + ξDag j ω) -
          K *ᵥ ηDag j ω := by
      funext ω; exact estimationErrorSeq_succ A H K m₀ v₀Dag ξDag ηDag j ω
    rw [hpt]
    exact isVecUncorrelated_sub_left (memLp_mulVec (1 - K * H) heHat_mem)
      (memLp_mulVec K (hη j)) hZ
      (isVecUncorrelated_mulVec_left heHat_mem hZ heHatZ (1 - K * H))
      (isVecUncorrelated_mulVec_left (hη j) hZ (hηZ j (Nat.lt_succ_self j)) K)

/-- Multi-step state-estimation error covariance Joseph theorem: under primitive mutual
uncorrelatedness of $(v^\dagger_0, \xi^\dagger, \eta^\dagger)$ with
$\mathrm{Cov}(v^\dagger_0) = C_0$, $\mathrm{Cov}(\xi^\dagger_j) = Q$, and
$\mathrm{Cov}(\eta^\dagger_j) = \Gamma$, the state-estimation error $e_j = v^\dagger_j - m_j$
satisfies $\mathrm{Cov}(e_j) = C_j$ for every $j \in \mathbb{N}$. -/
theorem vecCov_estimationErrorSeq_eq_fixedGainCovSeq [Fintype κ] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (Q : Matrix ι ι ℝ) (Γ : Matrix κ κ ℝ)
    (K : Matrix ι κ ℝ) (m₀ : ι → ℝ) (C₀ : Matrix ι ι ℝ)
    {v₀Dag : Ω → ι → ℝ} {ξDag : ℕ → Ω → ι → ℝ} {ηDag : ℕ → Ω → κ → ℝ}
    (hv₀ : ∀ i, MemLp (fun ω ↦ v₀Dag ω i) 2 P)
    (hξ : ∀ k i, MemLp (fun ω ↦ ξDag k ω i) 2 P)
    (hη : ∀ k l, MemLp (fun ω ↦ ηDag k ω l) 2 P)
    (hC₀ : vecCov P v₀Dag = C₀)
    (hQ : ∀ k, vecCov P (ξDag k) = Q)
    (hΓ : ∀ k, vecCov P (ηDag k) = Γ)
    (hv₀ξ : ∀ k, IsVecUncorrelated P v₀Dag (ξDag k))
    (hv₀η : ∀ k, IsVecUncorrelated P v₀Dag (ηDag k))
    (hξξ : ∀ j k, j ≠ k → IsVecUncorrelated P (ξDag j) (ξDag k))
    (hηη : ∀ j k, j ≠ k → IsVecUncorrelated P (ηDag j) (ηDag k))
    (hξη : ∀ j k, IsVecUncorrelated P (ξDag j) (ηDag k)) (j : ℕ) :
    vecCov P (estimationErrorSeq A H K m₀ v₀Dag ξDag ηDag j) =
      fixedGainCovSeq A H Q Γ K C₀ j := by
  induction j with
  | zero =>
    have hpt : estimationErrorSeq A H K m₀ v₀Dag ξDag ηDag 0 = fun ω ↦ v₀Dag ω - m₀ :=
      funext (estimationErrorSeq_zero A H K m₀ v₀Dag ξDag ηDag)
    rw [hpt, vecCov_sub_const (fun i ↦ (hv₀ i).integrable one_le_two) m₀, hC₀,
      fixedGainCovSeq_zero]
  | succ j ih =>
    have hej_mem := memLp_estimationErrorSeq A H K m₀ hv₀ hξ hη j
    have hejξ : IsVecUncorrelated P (estimationErrorSeq A H K m₀ v₀Dag ξDag ηDag j) (ξDag j) :=
      isVecUncorrelated_estimationErrorSeq_of_lt A H K m₀ hv₀ hξ hη (hξ j) j (hv₀ξ j)
        (fun k hk ↦ hξξ k j (Nat.ne_of_lt hk)) (fun k _ ↦ (hξη j k).symm)
    have hejη : IsVecUncorrelated P (estimationErrorSeq A H K m₀ v₀Dag ξDag ηDag j) (ηDag j) :=
      isVecUncorrelated_estimationErrorSeq_of_lt A H K m₀ hv₀ hξ hη (hη j) j (hv₀η j)
        (fun k _ ↦ hξη k j) (fun k hk ↦ hηη k j (Nat.ne_of_lt hk))
    have heHat_mem : ∀ i, MemLp
        (fun ω ↦ (A *ᵥ estimationErrorSeq A H K m₀ v₀Dag ξDag ηDag j ω + ξDag j ω) i) 2 P :=
      fun i ↦ (memLp_mulVec A hej_mem i).add (hξ j i)
    have heHatη : IsVecUncorrelated P
        (fun ω ↦ A *ᵥ estimationErrorSeq A H K m₀ v₀Dag ξDag ηDag j ω + ξDag j ω) (ηDag j) :=
      isVecUncorrelated_add_left (memLp_mulVec A hej_mem) (hξ j) (hη j)
        (isVecUncorrelated_mulVec_left hej_mem (hη j) hejη A) (hξη j j)
    have hpt : estimationErrorSeq A H K m₀ v₀Dag ξDag ηDag (j + 1) =
        fun ω ↦ (1 - K * H) *ᵥ
          (A *ᵥ estimationErrorSeq A H K m₀ v₀Dag ξDag ηDag j ω + ξDag j ω) -
          K *ᵥ ηDag j ω := by
      funext ω; exact estimationErrorSeq_succ A H K m₀ v₀Dag ξDag ηDag j ω
    have heHat_cov :
        vecCov P (fun ω ↦ A *ᵥ estimationErrorSeq A H K m₀ v₀Dag ξDag ηDag j ω + ξDag j ω) =
          fixedGainForecastCov A Q (fixedGainCovSeq A H Q Γ K C₀ j) := by
      rw [vecCov_add_of_isVecUncorrelated (memLp_mulVec A hej_mem) (hξ j)
          (isVecUncorrelated_mulVec_left hej_mem (hξ j) hejξ A),
        vecCov_mulVec A hej_mem, ih, hQ j, fixedGainForecastCov_def]
    rw [hpt, errorCov_step_eq_joseph H K heHat_mem (hη j) heHatη, heHat_cov, hΓ j,
      fixedGainCovSeq_succ]

omit [Fintype ι] in
private lemma vecCov_neg (P : Measure Ω) (X : Ω → ι → ℝ) :
    vecCov P (fun ω ↦ -X ω) = vecCov P X := by
  ext i j; simp only [vecCov_apply]
  change cov[fun ω ↦ -X ω i, fun ω ↦ -X ω j; P] = cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P]
  rw [covariance_fun_neg_left, covariance_fun_neg_right, neg_neg]

omit [Fintype ι] in
private lemma vecCov_sub_of_isVecUncorrelated {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : Ω → ι → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P) (hXY : IsVecUncorrelated P X Y) :
    vecCov P (fun ω ↦ X ω - Y ω) = vecCov P X + vecCov P Y := by
  have hsub : (fun ω ↦ X ω - Y ω) = fun ω ↦ X ω + (-Y ω) := by ext ω i; simp [sub_eq_add_neg]
  have hYneg : ∀ i, MemLp (fun ω ↦ (-Y ω) i) 2 P := fun i ↦ (hY i).neg
  rw [hsub, vecCov_add_of_isVecUncorrelated hX hYneg (isVecUncorrelated_neg_right hXY), vecCov_neg]

omit [Fintype ι] in
/-- When a random vector $X$ has zero mean (`vecMean P X = 0`), its covariance entries coincide
with the uncentered second moment $\mathrm{Cov}(X)_{i, l} = \mathbb{E}[X_i X_l]$. -/
theorem vecCov_eq_secondMoment_of_vecMean_eq_zero {P : Measure Ω} {X : Ω → ι → ℝ}
    (hX : vecMean P X = 0) (i l : ι) :
    vecCov P X i l = ∫ ω, X ω i * X ω l ∂P := by
  have hi : ∫ ω, X ω i ∂P = 0 := by simpa [vecMean_apply] using congrFun hX i
  have hl : ∫ ω, X ω l ∂P = 0 := by simpa [vecMean_apply] using congrFun hX l
  simp only [vecCov_apply, covariance, hi, hl, sub_zero]

/-- Coordinatewise $L^2(P)$ integrability of `perturbedErrorSeq` at every step
$j \in \mathbb{N}$. -/
lemma memLp_perturbedErrorSeq [Fintype κ] {P : Measure Ω}
    (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ)
    {v₀ v₀Dag : Ω → ι → ℝ} {ξ ξDag : ℕ → Ω → ι → ℝ} {η ηDag : ℕ → Ω → κ → ℝ}
    (hv₀ : ∀ i, MemLp (fun ω ↦ v₀ ω i) 2 P) (hv₀Dag : ∀ i, MemLp (fun ω ↦ v₀Dag ω i) 2 P)
    (hξ : ∀ j i, MemLp (fun ω ↦ ξ j ω i) 2 P) (hξDag : ∀ j i, MemLp (fun ω ↦ ξDag j ω i) 2 P)
    (hη : ∀ j k, MemLp (fun ω ↦ η j ω k) 2 P) (hηDag : ∀ j k, MemLp (fun ω ↦ ηDag j ω k) 2 P)
    (j : ℕ) (i : ι) :
    MemLp (fun ω ↦ perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag j ω i) 2 P := by
  have hy : ∀ k l, MemLp (fun ω ↦ trueObsSeq A H v₀Dag ξDag ηDag k ω l) 2 P := fun k l ↦
    (memLp_mulVec H (memLp_trueStateSeq A hv₀Dag hξDag (k + 1)) l).add (hηDag k l)
  exact (memLp_trueStateSeq A hv₀Dag hξDag j i).sub
    (memLp_linear3DVarSeq A H K hv₀ hy hξ hη j i)

private lemma isVecUncorrelated_perturbedErrorSeq_of_lt [Fintype κ]
    {τ : Type*} {P : Measure Ω} [IsFiniteMeasure P]
    (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (K : Matrix ι κ ℝ)
    {v₀ v₀Dag : Ω → ι → ℝ} {ξ ξDag : ℕ → Ω → ι → ℝ} {η ηDag : ℕ → Ω → κ → ℝ} {Z : Ω → τ → ℝ}
    (hv₀ : ∀ i, MemLp (fun ω ↦ v₀ ω i) 2 P) (hv₀Dag : ∀ i, MemLp (fun ω ↦ v₀Dag ω i) 2 P)
    (hξ : ∀ k i, MemLp (fun ω ↦ ξ k ω i) 2 P) (hξDag : ∀ k i, MemLp (fun ω ↦ ξDag k ω i) 2 P)
    (hη : ∀ k l, MemLp (fun ω ↦ η k ω l) 2 P) (hηDag : ∀ k l, MemLp (fun ω ↦ ηDag k ω l) 2 P)
    (hZ : ∀ t, MemLp (fun ω ↦ Z ω t) 2 P) (j : ℕ)
    (hv₀Z : IsVecUncorrelated P v₀ Z) (hv₀DagZ : IsVecUncorrelated P v₀Dag Z)
    (hξZ : ∀ k < j, IsVecUncorrelated P (ξ k) Z)
    (hξDagZ : ∀ k < j, IsVecUncorrelated P (ξDag k) Z)
    (hηZ : ∀ k < j, IsVecUncorrelated P (η k) Z)
    (hηDagZ : ∀ k < j, IsVecUncorrelated P (ηDag k) Z) :
    IsVecUncorrelated P (perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag j) Z := by
  classical
  induction j with
  | zero =>
    have hpt : perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag 0 = fun ω ↦ v₀Dag ω - v₀ ω := rfl
    rw [hpt]; exact isVecUncorrelated_sub_left hv₀Dag hv₀ hZ hv₀DagZ hv₀Z
  | succ j ih =>
    have hej_mem := memLp_perturbedErrorSeq A H K hv₀ hv₀Dag hξ hξDag hη hηDag j
    have hejZ : IsVecUncorrelated P (perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag j) Z :=
      ih (fun k hk ↦ hξZ k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hξDagZ k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hηZ k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hηDagZ k (Nat.lt_succ_of_lt hk))
    have hξDiff_mem : ∀ i, MemLp (fun ω ↦ (ξDag j ω - ξ j ω) i) 2 P :=
      fun i ↦ (hξDag j i).sub (hξ j i)
    have hξDiffZ : IsVecUncorrelated P (fun ω ↦ ξDag j ω - ξ j ω) Z :=
      isVecUncorrelated_sub_left (hξDag j) (hξ j) hZ
        (hξDagZ j (Nat.lt_succ_self j)) (hξZ j (Nat.lt_succ_self j))
    have heHat_mem : ∀ i, MemLp (fun ω ↦ (A *ᵥ perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag j ω +
        (ξDag j ω - ξ j ω)) i) 2 P :=
      fun i ↦ (memLp_mulVec A hej_mem i).add (hξDiff_mem i)
    have heHatZ : IsVecUncorrelated P (fun ω ↦ A *ᵥ perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag
        j ω + (ξDag j ω - ξ j ω)) Z :=
      isVecUncorrelated_add_left (memLp_mulVec A hej_mem) hξDiff_mem hZ
        (isVecUncorrelated_mulVec_left hej_mem hZ hejZ A) hξDiffZ
    have hηSum_mem : ∀ k, MemLp (fun ω ↦ (ηDag j ω + η j ω) k) 2 P :=
      fun k ↦ (hηDag j k).add (hη j k)
    have hηSumZ : IsVecUncorrelated P (fun ω ↦ ηDag j ω + η j ω) Z :=
      isVecUncorrelated_add_left (hηDag j) (hη j) hZ
        (hηDagZ j (Nat.lt_succ_self j)) (hηZ j (Nat.lt_succ_self j))
    have hpt : perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag (j + 1) = fun ω ↦ (1 - K * H) *ᵥ
        (A *ᵥ perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag j ω + (ξDag j ω - ξ j ω)) -
        K *ᵥ (ηDag j ω + η j ω) := by
      funext ω; exact perturbedErrorSeq_succ A H K v₀ v₀Dag ξ ξDag η ηDag j ω
    rw [hpt]
    exact isVecUncorrelated_sub_left (memLp_mulVec (1 - K * H) heHat_mem)
      (memLp_mulVec K hηSum_mem) hZ (isVecUncorrelated_mulVec_left heHat_mem hZ heHatZ (1 - K * H))
      (isVecUncorrelated_mulVec_left hηSum_mem hZ hηSumZ K)

/-- Multi-step error covariance theorem for the perturbed-observation 3DVar trajectory: under
$L^2(P)$ integrability and mutual uncorrelatedness of $(v^\dagger_0, v_0, \xi^\dagger, \xi,
\eta^\dagger, \eta)$ with $\mathrm{Cov}(v^\dagger_0) = \mathrm{Cov}(v_0) = C_0$,
$\mathrm{Cov}(\xi^\dagger_k) = \mathrm{Cov}(\xi_k) = Q$, and
$\mathrm{Cov}(\eta^\dagger_k) = \mathrm{Cov}(\eta_k) = \Gamma$, the perturbed error
$\widetilde{e}_j = v^\dagger_j - v_j$ satisfies $\mathrm{Cov}(\widetilde{e}_j) = 2 C_j$ for every
$j \in \mathbb{N}$. -/
theorem vecCov_perturbedErrorSeq_eq_two_smul_fixedGainCovSeq [Fintype κ] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P]
    (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (Q : Matrix ι ι ℝ) (Γ : Matrix κ κ ℝ)
    (K : Matrix ι κ ℝ) (C₀ : Matrix ι ι ℝ)
    {v₀ v₀Dag : Ω → ι → ℝ} {ξ ξDag : ℕ → Ω → ι → ℝ} {η ηDag : ℕ → Ω → κ → ℝ}
    (hv₀ : ∀ i, MemLp (fun ω ↦ v₀ ω i) 2 P) (hv₀Dag : ∀ i, MemLp (fun ω ↦ v₀Dag ω i) 2 P)
    (hξ : ∀ k i, MemLp (fun ω ↦ ξ k ω i) 2 P) (hξDag : ∀ k i, MemLp (fun ω ↦ ξDag k ω i) 2 P)
    (hη : ∀ k l, MemLp (fun ω ↦ η k ω l) 2 P) (hηDag : ∀ k l, MemLp (fun ω ↦ ηDag k ω l) 2 P)
    (hC₀ : vecCov P v₀ = C₀) (hC₀Dag : vecCov P v₀Dag = C₀)
    (hQ : ∀ k, vecCov P (ξ k) = Q) (hQDag : ∀ k, vecCov P (ξDag k) = Q)
    (hΓ : ∀ k, vecCov P (η k) = Γ) (hΓDag : ∀ k, vecCov P (ηDag k) = Γ)
    (hv₀Dag_v₀ : IsVecUncorrelated P v₀Dag v₀)
    (hv₀_ξ : ∀ k, IsVecUncorrelated P v₀ (ξ k)) (hv₀_ξDag : ∀ k, IsVecUncorrelated P v₀ (ξDag k))
    (hv₀_η : ∀ k, IsVecUncorrelated P v₀ (η k)) (hv₀_ηDag : ∀ k, IsVecUncorrelated P v₀ (ηDag k))
    (hv₀Dag_ξ : ∀ k, IsVecUncorrelated P v₀Dag (ξ k))
    (hv₀Dag_ξDag : ∀ k, IsVecUncorrelated P v₀Dag (ξDag k))
    (hv₀Dag_η : ∀ k, IsVecUncorrelated P v₀Dag (η k))
    (hv₀Dag_ηDag : ∀ k, IsVecUncorrelated P v₀Dag (ηDag k))
    (hξ_ξ : ∀ j k, j ≠ k → IsVecUncorrelated P (ξ j) (ξ k))
    (hξDag_ξDag : ∀ j k, j ≠ k → IsVecUncorrelated P (ξDag j) (ξDag k))
    (hξDag_ξ : ∀ j k, IsVecUncorrelated P (ξDag j) (ξ k))
    (hη_η : ∀ j k, j ≠ k → IsVecUncorrelated P (η j) (η k))
    (hηDag_ηDag : ∀ j k, j ≠ k → IsVecUncorrelated P (ηDag j) (ηDag k))
    (hηDag_η : ∀ j k, IsVecUncorrelated P (ηDag j) (η k))
    (hξ_η : ∀ j k, IsVecUncorrelated P (ξ j) (η k))
    (hξ_ηDag : ∀ j k, IsVecUncorrelated P (ξ j) (ηDag k))
    (hξDag_η : ∀ j k, IsVecUncorrelated P (ξDag j) (η k))
    (hξDag_ηDag : ∀ j k, IsVecUncorrelated P (ξDag j) (ηDag k)) (j : ℕ) :
    vecCov P (perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag j) =
      (2 : ℝ) • fixedGainCovSeq A H Q Γ K C₀ j := by
  induction j with
  | zero =>
    have hpt : perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag 0 = fun ω ↦ v₀Dag ω - v₀ ω := rfl
    rw [hpt, vecCov_sub_of_isVecUncorrelated hv₀Dag hv₀ hv₀Dag_v₀, hC₀Dag, hC₀,
      ← two_smul ℝ C₀, fixedGainCovSeq_zero]
  | succ j ih =>
    have hej_mem := memLp_perturbedErrorSeq A H K hv₀ hv₀Dag hξ hξDag hη hηDag j
    have hej_ξ : IsVecUncorrelated P (perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag j) (ξ j) :=
      isVecUncorrelated_perturbedErrorSeq_of_lt A H K hv₀ hv₀Dag hξ hξDag hη hηDag (hξ j) j
        (hv₀_ξ j) (hv₀Dag_ξ j) (fun k hk ↦ hξ_ξ k j (Nat.ne_of_lt hk)) (fun k _ ↦ hξDag_ξ k j)
        (fun k _ ↦ (hξ_η j k).symm) (fun k _ ↦ (hξ_ηDag j k).symm)
    have hej_ξDag :
        IsVecUncorrelated P (perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag j) (ξDag j) :=
      isVecUncorrelated_perturbedErrorSeq_of_lt A H K hv₀ hv₀Dag hξ hξDag hη hηDag (hξDag j) j
        (hv₀_ξDag j) (hv₀Dag_ξDag j) (fun k _ ↦ (hξDag_ξ j k).symm)
        (fun k hk ↦ hξDag_ξDag k j (Nat.ne_of_lt hk)) (fun k _ ↦ (hξDag_η j k).symm)
        (fun k _ ↦ (hξDag_ηDag j k).symm)
    have hej_η : IsVecUncorrelated P (perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag j) (η j) :=
      isVecUncorrelated_perturbedErrorSeq_of_lt A H K hv₀ hv₀Dag hξ hξDag hη hηDag (hη j) j
        (hv₀_η j) (hv₀Dag_η j) (fun k _ ↦ hξ_η k j) (fun k _ ↦ hξDag_η k j)
        (fun k hk ↦ hη_η k j (Nat.ne_of_lt hk)) (fun k _ ↦ hηDag_η k j)
    have hej_ηDag :
        IsVecUncorrelated P (perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag j) (ηDag j) :=
      isVecUncorrelated_perturbedErrorSeq_of_lt A H K hv₀ hv₀Dag hξ hξDag hη hηDag (hηDag j) j
        (hv₀_ηDag j) (hv₀Dag_ηDag j) (fun k _ ↦ hξ_ηDag k j) (fun k _ ↦ hξDag_ηDag k j)
        (fun k _ ↦ (hηDag_η j k).symm) (fun k hk ↦ hηDag_ηDag k j (Nat.ne_of_lt hk))
    have hξDiff_mem : ∀ i, MemLp (fun ω ↦ (ξDag j ω - ξ j ω) i) 2 P :=
      fun i ↦ (hξDag j i).sub (hξ j i)
    have hηSum_mem : ∀ l, MemLp (fun ω ↦ (ηDag j ω + η j ω) l) 2 P :=
      fun l ↦ (hηDag j l).add (hη j l)
    have heHat_mem : ∀ i, MemLp (fun ω ↦ (A *ᵥ perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag j ω +
        (ξDag j ω - ξ j ω)) i) 2 P :=
      fun i ↦ (memLp_mulVec A hej_mem i).add (hξDiff_mem i)
    have hej_ηSum : IsVecUncorrelated P (perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag j)
        (fun ω ↦ ηDag j ω + η j ω) :=
      isVecUncorrelated_add_right hej_mem (hηDag j) (hη j) hej_ηDag hej_η
    have hξDiff_ηSum :
        IsVecUncorrelated P (fun ω ↦ ξDag j ω - ξ j ω) (fun ω ↦ ηDag j ω + η j ω) :=
      isVecUncorrelated_sub_left (hξDag j) (hξ j) hηSum_mem
        (isVecUncorrelated_add_right (hξDag j) (hηDag j) (hη j) (hξDag_ηDag j j) (hξDag_η j j))
        (isVecUncorrelated_add_right (hξ j) (hηDag j) (hη j) (hξ_ηDag j j) (hξ_η j j))
    have heHat_ηSum : IsVecUncorrelated P (fun ω ↦ A *ᵥ perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η
        ηDag j ω + (ξDag j ω - ξ j ω)) (fun ω ↦ ηDag j ω + η j ω) :=
      isVecUncorrelated_add_left (memLp_mulVec A hej_mem) hξDiff_mem hηSum_mem
        (isVecUncorrelated_mulVec_left hej_mem hηSum_mem hej_ηSum A) hξDiff_ηSum
    have hej_ξDiff : IsVecUncorrelated P (perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag j)
        (fun ω ↦ ξDag j ω - ξ j ω) :=
      isVecUncorrelated_sub_right hej_mem (hξDag j) (hξ j) hej_ξDag hej_ξ
    have heHat_cov : vecCov P (fun ω ↦ A *ᵥ perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag j ω +
        (ξDag j ω - ξ j ω)) =
          (2 : ℝ) • fixedGainForecastCov A Q (fixedGainCovSeq A H Q Γ K C₀ j) := by
      rw [vecCov_add_of_isVecUncorrelated (memLp_mulVec A hej_mem) hξDiff_mem
          (isVecUncorrelated_mulVec_left hej_mem hξDiff_mem hej_ξDiff A),
        vecCov_mulVec A hej_mem, ih, vecCov_sub_of_isVecUncorrelated (hξDag j) (hξ j)
          (hξDag_ξ j j), hQDag j, hQ j, ← two_smul ℝ Q, fixedGainForecastCov_def,
        Matrix.mul_smul, Matrix.smul_mul, smul_add]
    have hηSum_cov : vecCov P (fun ω ↦ ηDag j ω + η j ω) = (2 : ℝ) • Γ := by
      rw [vecCov_add_of_isVecUncorrelated (hηDag j) (hη j) (hηDag_η j j),
        hΓDag j, hΓ j, ← two_smul ℝ Γ]
    have hpt : perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag (j + 1) = fun ω ↦ (1 - K * H) *ᵥ
        (A *ᵥ perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag j ω + (ξDag j ω - ξ j ω)) -
        K *ᵥ (ηDag j ω + η j ω) := by
      funext ω; exact perturbedErrorSeq_succ A H K v₀ v₀Dag ξ ξDag η ηDag j ω
    rw [hpt, errorCov_step_eq_joseph H K heHat_mem hηSum_mem heHat_ηSum, heHat_cov, hηSum_cov,
      fixedGainCovSeq_succ, fixedGainAnalysisCov_def, fixedGainAnalysisCov_def,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add]

/-- Explicit 1D Gaussian product-measure realization showing that the perturbed-observation
3DVar error covariance $\mathrm{Cov}(v^\dagger_j - v_j) = 2 C_j$ does not coincide with $C_j$:
on $((\mathrm{Fin}\;2 \oplus \mathrm{Fin}\;4 \times \mathbb{N}) \to \mathbb{R})$ equipped with
the infinite product standard Gaussian measure $\bigotimes \mathcal{N}(0, 1)$, with $A = 1$,
$H = 1$, $Q = 1$, $\Gamma = 1$, $C_0 = 1$, and $K = \frac{1}{2}$, all standing assumptions of
`vecCov_perturbedErrorSeq_eq_two_smul_fixedGainCovSeq` hold and
$\mathrm{Cov}(v^\dagger_0 - v_0) = 2 \neq 1 = C_0$,
$\mathrm{Cov}(v^\dagger_1 - v_1) = \frac{3}{2} \neq \frac{3}{4} = C_1$, and
$\mathrm{Cov}(v^\dagger_j - v_j) \neq C_j$ for every $j \in \mathbb{N}$. -/
theorem exists_perturbedErrorSeq_cov_ne_fixedGainCovSeq :
    ∃ (P : Measure ((Fin 2 ⊕ Fin 4 × ℕ) → ℝ)) (_ : IsProbabilityMeasure P)
      (A H Q Γ K C₀ : Matrix (Fin 1) (Fin 1) ℝ)
      (v₀ v₀Dag : ((Fin 2 ⊕ Fin 4 × ℕ) → ℝ) → Fin 1 → ℝ)
      (ξ ξDag η ηDag : ℕ → ((Fin 2 ⊕ Fin 4 × ℕ) → ℝ) → Fin 1 → ℝ),
      HasLaw (fun ω ↦ v₀ ω 0) (gaussianReal 0 1) P ∧
      HasLaw (fun ω ↦ v₀Dag ω 0) (gaussianReal 0 1) P ∧
      (∀ k, HasLaw (fun ω ↦ ξ k ω 0) (gaussianReal 0 1) P) ∧
      (∀ k, HasLaw (fun ω ↦ ξDag k ω 0) (gaussianReal 0 1) P) ∧
      (∀ k, HasLaw (fun ω ↦ η k ω 0) (gaussianReal 0 1) P) ∧
      (∀ k, HasLaw (fun ω ↦ ηDag k ω 0) (gaussianReal 0 1) P) ∧
      (∀ i, MemLp (fun ω ↦ v₀ ω i) 2 P) ∧ (∀ i, MemLp (fun ω ↦ v₀Dag ω i) 2 P) ∧
      (∀ k i, MemLp (fun ω ↦ ξ k ω i) 2 P) ∧ (∀ k i, MemLp (fun ω ↦ ξDag k ω i) 2 P) ∧
      (∀ k l, MemLp (fun ω ↦ η k ω l) 2 P) ∧ (∀ k l, MemLp (fun ω ↦ ηDag k ω l) 2 P) ∧
      vecMean P v₀ = 0 ∧ vecMean P v₀Dag = 0 ∧
      (∀ k, vecMean P (ξ k) = 0) ∧ (∀ k, vecMean P (ξDag k) = 0) ∧
      (∀ k, vecMean P (η k) = 0) ∧ (∀ k, vecMean P (ηDag k) = 0) ∧
      vecCov P v₀ = C₀ ∧ vecCov P v₀Dag = C₀ ∧
      (∀ k, vecCov P (ξ k) = Q) ∧ (∀ k, vecCov P (ξDag k) = Q) ∧
      (∀ k, vecCov P (η k) = Γ) ∧ (∀ k, vecCov P (ηDag k) = Γ) ∧
      C₀.PosDef ∧ Q.PosDef ∧ Γ.PosDef ∧ IsVecUncorrelated P v₀Dag v₀ ∧
      (∀ k, IsVecUncorrelated P v₀ (ξ k)) ∧ (∀ k, IsVecUncorrelated P v₀ (ξDag k)) ∧
      (∀ k, IsVecUncorrelated P v₀ (η k)) ∧ (∀ k, IsVecUncorrelated P v₀ (ηDag k)) ∧
      (∀ k, IsVecUncorrelated P v₀Dag (ξ k)) ∧ (∀ k, IsVecUncorrelated P v₀Dag (ξDag k)) ∧
      (∀ k, IsVecUncorrelated P v₀Dag (η k)) ∧ (∀ k, IsVecUncorrelated P v₀Dag (ηDag k)) ∧
      (∀ j k, j ≠ k → IsVecUncorrelated P (ξ j) (ξ k)) ∧
      (∀ j k, j ≠ k → IsVecUncorrelated P (ξDag j) (ξDag k)) ∧
      (∀ j k, IsVecUncorrelated P (ξDag j) (ξ k)) ∧
      (∀ j k, j ≠ k → IsVecUncorrelated P (η j) (η k)) ∧
      (∀ j k, j ≠ k → IsVecUncorrelated P (ηDag j) (ηDag k)) ∧
      (∀ j k, IsVecUncorrelated P (ηDag j) (η k)) ∧
      (∀ j k, IsVecUncorrelated P (ξ j) (η k)) ∧ (∀ j k, IsVecUncorrelated P (ξ j) (ηDag k)) ∧
      (∀ j k, IsVecUncorrelated P (ξDag j) (η k)) ∧
      (∀ j k, IsVecUncorrelated P (ξDag j) (ηDag k)) ∧
      (∀ j, vecCov P (perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag j) =
        (2 : ℝ) • fixedGainCovSeq A H Q Γ K C₀ j) ∧
      vecCov P (perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag 0) 0 0 = 2 ∧
      fixedGainCovSeq A H Q Γ K C₀ 0 0 0 = 1 ∧
      vecCov P (perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag 1) 0 0 = 3 / 2 ∧
      fixedGainCovSeq A H Q Γ K C₀ 1 0 0 = 3 / 4 ∧
      vecCov P (perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag 0) ≠
        fixedGainCovSeq A H Q Γ K C₀ 0 ∧
      vecCov P (perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag 1) ≠
        fixedGainCovSeq A H Q Γ K C₀ 1 ∧
      (∀ j, vecCov P (perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag j) ≠
        fixedGainCovSeq A H Q Γ K C₀ j) := by
  let P : Measure ((Fin 2 ⊕ Fin 4 × ℕ) → ℝ) := Measure.infinitePi (fun _ ↦ gaussianReal 0 1)
  have hP : IsProbabilityMeasure P := inferInstance
  let mkVec : (Fin 2 ⊕ Fin 4 × ℕ) → ((Fin 2 ⊕ Fin 4 × ℕ) → ℝ) → Fin 1 → ℝ := fun idx ω _ ↦ ω idx
  let v₀Dag := mkVec (Sum.inl 0); let v₀ := mkVec (Sum.inl 1)
  let ξDag : ℕ → ((Fin 2 ⊕ Fin 4 × ℕ) → ℝ) → Fin 1 → ℝ := fun k ↦ mkVec (Sum.inr (0, k))
  let ξ : ℕ → ((Fin 2 ⊕ Fin 4 × ℕ) → ℝ) → Fin 1 → ℝ := fun k ↦ mkVec (Sum.inr (1, k))
  let ηDag : ℕ → ((Fin 2 ⊕ Fin 4 × ℕ) → ℝ) → Fin 1 → ℝ := fun k ↦ mkVec (Sum.inr (2, k))
  let η : ℕ → ((Fin 2 ⊕ Fin 4 × ℕ) → ℝ) → Fin 1 → ℝ := fun k ↦ mkVec (Sum.inr (3, k))
  have hLaw : ∀ idx, HasLaw (fun ω ↦ mkVec idx ω 0) (gaussianReal 0 1) P := fun idx ↦
    ⟨(measurable_pi_apply idx).aemeasurable,
      Measure.infinitePi_map_eval (fun _ ↦ gaussianReal 0 1) idx⟩
  have hIndep : iIndepFun (fun idx (ω : (Fin 2 ⊕ Fin 4 × ℕ) → ℝ) ↦ ω idx) P :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hMemId : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by norm_num)
  have hMem : ∀ idx i, MemLp (fun ω ↦ mkVec idx ω i) 2 P := fun idx i ↦ by
    fin_cases i; exact (hLaw idx).memLp hMemId
  have hMean : ∀ idx, vecMean P (mkVec idx) = 0 := fun idx ↦ by
    ext i; fin_cases i; rw [vecMean_apply, (hLaw idx).integral_eq, integral_id_gaussianReal]; rfl
  have hCov : ∀ idx, vecCov P (mkVec idx) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun idx ↦ by
    ext i j; fin_cases i; fin_cases j
    rw [vecCov_apply, covariance_self (measurable_pi_apply idx).aemeasurable,
      (hLaw idx).variance_eq, variance_id_gaussianReal]; simp
  have hUncorr : ∀ {idx₁ idx₂}, idx₁ ≠ idx₂ → IsVecUncorrelated P (mkVec idx₁) (mkVec idx₂) :=
    fun {idx₁ idx₂} hne ↦ ((hIndep.indepFun hne).comp (measurable_pi_iff.mpr fun _ ↦ measurable_id)
      (measurable_pi_iff.mpr fun _ ↦ measurable_id)).isVecUncorrelated (hMem idx₁) (hMem idx₂)
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1; let H : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Q : Matrix (Fin 1) (Fin 1) ℝ := 1; let Γ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let K : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1; let C₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hEq : ∀ j, vecCov P (perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag j) =
      (2 : ℝ) • fixedGainCovSeq A H Q Γ K C₀ j :=
    vecCov_perturbedErrorSeq_eq_two_smul_fixedGainCovSeq A H Q Γ K C₀ (hMem _) (hMem _)
      (fun _ ↦ hMem _) (fun _ ↦ hMem _) (fun _ ↦ hMem _) (fun _ ↦ hMem _) (hCov _) (hCov _)
      (fun _ ↦ hCov _) (fun _ ↦ hCov _) (fun _ ↦ hCov _) (fun _ ↦ hCov _) (hUncorr (by simp))
      (fun _ ↦ hUncorr (by simp)) (fun _ ↦ hUncorr (by simp)) (fun _ ↦ hUncorr (by simp))
      (fun _ ↦ hUncorr (by simp)) (fun _ ↦ hUncorr (by simp)) (fun _ ↦ hUncorr (by simp))
      (fun _ ↦ hUncorr (by simp)) (fun _ ↦ hUncorr (by simp))
      (fun _ _ hjk ↦ hUncorr (by simp [hjk])) (fun _ _ hjk ↦ hUncorr (by simp [hjk]))
      (fun _ _ ↦ hUncorr (by simp)) (fun _ _ hjk ↦ hUncorr (by simp [hjk]))
      (fun _ _ hjk ↦ hUncorr (by simp [hjk])) (fun _ _ ↦ hUncorr (by simp))
      (fun _ _ ↦ hUncorr (by simp)) (fun _ _ ↦ hUncorr (by simp))
      (fun _ _ ↦ hUncorr (by simp)) (fun _ _ ↦ hUncorr (by simp))
  have hFGC0 : fixedGainCovSeq A H Q Γ K C₀ 0 0 0 = 1 := by simp [C₀]
  have hPE0 : vecCov P (perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag 0) 0 0 = 2 := by
    rw [hEq 0, Matrix.smul_apply, smul_eq_mul, hFGC0]; norm_num
  have hFGC1 : fixedGainCovSeq A H Q Γ K C₀ 1 0 0 = 3 / 4 := by
    simp [fixedGainForecastCov_def, Matrix.mul_apply, A, H, Q, Γ, K, C₀]; norm_num
  have hPE1 : vecCov P (perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag 1) 0 0 = 3 / 2 := by
    rw [hEq 1, Matrix.smul_apply, smul_eq_mul, hFGC1]; norm_num
  have hNe : ∀ j, vecCov P (perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag j) ≠
      fixedGainCovSeq A H Q Γ K C₀ j := by
    intro j hCon
    have hPos : (fixedGainCovSeq A H Q Γ K C₀ j).PosDef :=
      posDef_fixedGainCovSeq A H K Matrix.PosDef.one Matrix.PosDef.one Matrix.PosDef.one j
    have hpos00 : 0 < fixedGainCovSeq A H Q Γ K C₀ j 0 0 := by
      have hne : (![1] : Fin 1 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
      simpa [dotProduct, Matrix.mulVec] using hPos.dotProduct_mulVec_pos hne
    have h00 := congr_fun (congr_fun ((hEq j).symm.trans hCon) 0) 0
    simp only [Matrix.smul_apply, smul_eq_mul] at h00; linarith
  exact ⟨P, hP, A, H, Q, Γ, K, C₀, v₀, v₀Dag, ξ, ξDag, η, ηDag, hLaw _, hLaw _, fun _ ↦ hLaw _,
    fun _ ↦ hLaw _, fun _ ↦ hLaw _, fun _ ↦ hLaw _, hMem _, hMem _, fun _ ↦ hMem _,
    fun _ ↦ hMem _, fun _ ↦ hMem _, fun _ ↦ hMem _, hMean _, hMean _, fun _ ↦ hMean _,
    fun _ ↦ hMean _, fun _ ↦ hMean _, fun _ ↦ hMean _, hCov _, hCov _, fun _ ↦ hCov _,
    fun _ ↦ hCov _, fun _ ↦ hCov _, fun _ ↦ hCov _, Matrix.PosDef.one, Matrix.PosDef.one,
    Matrix.PosDef.one, hUncorr (by simp), fun _ ↦ hUncorr (by simp), fun _ ↦ hUncorr (by simp),
    fun _ ↦ hUncorr (by simp), fun _ ↦ hUncorr (by simp), fun _ ↦ hUncorr (by simp),
    fun _ ↦ hUncorr (by simp), fun _ ↦ hUncorr (by simp), fun _ ↦ hUncorr (by simp),
    fun _ _ hjk ↦ hUncorr (by simp [hjk]), fun _ _ hjk ↦ hUncorr (by simp [hjk]),
    fun _ _ ↦ hUncorr (by simp), fun _ _ hjk ↦ hUncorr (by simp [hjk]),
    fun _ _ hjk ↦ hUncorr (by simp [hjk]), fun _ _ ↦ hUncorr (by simp),
    fun _ _ ↦ hUncorr (by simp), fun _ _ ↦ hUncorr (by simp), fun _ _ ↦ hUncorr (by simp),
    fun _ _ ↦ hUncorr (by simp), hEq, hPE0, hFGC0, hPE1, hFGC1, hNe 0, hNe 1, hNe⟩

end UnbiasednessAndErrorCov

/-! ### 4. Observation Covariance and 1D Gaussian Product-Measure Counterexample -/

section ObservationCovariance

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Conditional observation residual covariance: for $y^\dagger = H v^\dagger + \eta^\dagger$, the
observation residual around the random state $H v^\dagger$ equals $\eta^\dagger$ and therefore has
covariance $\mathrm{Cov}(\eta^\dagger) = \Gamma$. -/
theorem obs_conditional_residual_cov_eq_gamma {P : Measure Ω} (H : Matrix κ ι ℝ)
    (vDag : Ω → ι → ℝ) (ηDag : Ω → κ → ℝ) :
    vecCov P (fun ω ↦ (H *ᵥ vDag ω + ηDag ω) - H *ᵥ vDag ω) = vecCov P ηDag := by
  have h : (fun ω ↦ (H *ᵥ vDag ω + ηDag ω) - H *ᵥ vDag ω) = ηDag := by ext ω k; simp
  rw [h]

/-- Unconditional observation covariance around $H \mathbb{E}[v^\dagger]$: when $v^\dagger$ is
uncorrelated with the observation noise $\eta^\dagger$, the centered observation deviation
$y^\dagger - H \mathbb{E}[v^\dagger] = H v^\dagger + \eta^\dagger - H \mathbb{E}[v^\dagger]$ has
unconditional covariance $H\,\mathrm{Cov}(v^\dagger)\,H^\top + \mathrm{Cov}(\eta^\dagger)$. -/
theorem obs_unconditional_cov_eq_add_state_cov {P : Measure Ω} [IsProbabilityMeasure P]
    (H : Matrix κ ι ℝ) {vDag : Ω → ι → ℝ} {ηDag : Ω → κ → ℝ}
    (hv : ∀ i, MemLp (fun ω ↦ vDag ω i) 2 P)
    (hη : ∀ k, MemLp (fun ω ↦ ηDag ω k) 2 P)
    (hUncorr : IsVecUncorrelated P vDag ηDag) :
    vecCov P (fun ω ↦ (H *ᵥ vDag ω + ηDag ω) - H *ᵥ vecMean P vDag) =
      H * vecCov P vDag * Hᵀ + vecCov P ηDag := by
  have hHv : ∀ k, MemLp (fun ω ↦ (H *ᵥ vDag ω) k) 2 P := memLp_mulVec H hv
  have hSum_int : ∀ k, Integrable (fun ω ↦ ((H *ᵥ vDag ω + ηDag ω) : κ → ℝ) k) P :=
    fun k ↦ ((hHv k).integrable one_le_two).add ((hη k).integrable one_le_two)
  rw [vecCov_sub_const hSum_int (H *ᵥ vecMean P vDag),
    vecCov_add_of_isVecUncorrelated hHv hη (isVecUncorrelated_mulVec_left hv hη hUncorr H),
    vecCov_mulVec H hv]

/-- Counterexample showing that the unconditional observation covariance around
$H \mathbb{E}[v^\dagger]$ does not equal $\Gamma$: on $\mathbb{R} \times \mathbb{R}$ equipped
with the product standard Gaussian measure $\mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$, the
independent standard Gaussian state and observation noise $v^\dagger, \eta^\dagger \sim
\mathcal{N}(0, 1)$ with $H = I$ satisfy $\mathrm{Cov}(v^\dagger) = 1 \succ 0$,
$\Gamma = \mathrm{Cov}(\eta^\dagger) = 1 \succ 0$, and
$\mathrm{Cov}(y^\dagger - H \mathbb{E}[v^\dagger]) = H\,\mathrm{Cov}(v^\dagger)\,H^\top + \Gamma =
2 \neq 1 = \Gamma$. -/
theorem exists_obs_unconditional_cov_ne_gamma :
    ∃ (P : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P)
      (H : Matrix (Fin 1) (Fin 1) ℝ) (vDag ηDag : ℝ × ℝ → Fin 1 → ℝ),
      HasLaw (fun ω ↦ vDag ω 0) (gaussianReal 0 1) P ∧
      HasLaw (fun ω ↦ ηDag ω 0) (gaussianReal 0 1) P ∧
      IndepFun vDag ηDag P ∧
      (∀ i, MemLp (fun ω ↦ vDag ω i) 2 P) ∧
      (∀ k, MemLp (fun ω ↦ ηDag ω k) 2 P) ∧
      vecMean P vDag = 0 ∧ vecMean P ηDag = 0 ∧
      IsVecUncorrelated P vDag ηDag ∧
      vecCov P vDag = 1 ∧ vecCov P ηDag = 1 ∧
      (vecCov P vDag).PosDef ∧ (vecCov P ηDag).PosDef ∧
      vecCov P (fun ω ↦ (H *ᵥ vDag ω + ηDag ω) - H *ᵥ vecMean P vDag) 0 0 = 2 ∧
      vecCov P ηDag 0 0 = 1 ∧
      vecCov P (fun ω ↦ (H *ᵥ vDag ω + ηDag ω) - H *ᵥ vecMean P vDag) ≠ vecCov P ηDag := by
  let μ : Measure ℝ := gaussianReal 0 1
  let P : Measure (ℝ × ℝ) := μ.prod μ
  have hP : IsProbabilityMeasure P := inferInstance
  let vDag : ℝ × ℝ → Fin 1 → ℝ := fun ω _ ↦ ω.1
  let ηDag : ℝ × ℝ → Fin 1 → ℝ := fun ω _ ↦ ω.2
  have hv_law : HasLaw (fun ω ↦ vDag ω 0) (gaussianReal 0 1) P :=
    (measurePreserving_fst (μ := μ) (ν := μ)).hasLaw
  have hη_law : HasLaw (fun ω ↦ ηDag ω 0) (gaussianReal 0 1) P :=
    (measurePreserving_snd (μ := μ) (ν := μ)).hasLaw
  have hIndep_coords : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    have hid : (fun ω : ℝ × ℝ ↦ (ω.1, ω.2)) = id := rfl
    rw [hid, Measure.map_id, (measurePreserving_fst (μ := μ) (ν := μ)).map_eq,
      (measurePreserving_snd (μ := μ) (ν := μ)).map_eq]
  have hIndep : IndepFun vDag ηDag P :=
    hIndep_coords.comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_id)
      (measurable_pi_iff.mpr fun _ ↦ measurable_id)
  have hMemId : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) :=
    memLp_id_gaussianReal' 2 (by norm_num)
  have hv_mem : ∀ i, MemLp (fun ω ↦ vDag ω i) 2 P := fun i ↦ by
    fin_cases i; exact hv_law.memLp hMemId
  have hη_mem : ∀ k, MemLp (fun ω ↦ ηDag ω k) 2 P := fun k ↦ by
    fin_cases k; exact hη_law.memLp hMemId
  have hUncorr : IsVecUncorrelated P vDag ηDag := hIndep.isVecUncorrelated hv_mem hη_mem
  have hv_mean : vecMean P vDag = 0 := by
    ext i; fin_cases i
    rw [vecMean_apply, hv_law.integral_eq, integral_id_gaussianReal]; rfl
  have hη_mean : vecMean P ηDag = 0 := by
    ext k; fin_cases k
    rw [vecMean_apply, hη_law.integral_eq, integral_id_gaussianReal]; rfl
  have hv_cov : vecCov P vDag = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    rw [vecCov_apply, covariance_self measurable_fst.aemeasurable, hv_law.variance_eq,
      variance_id_gaussianReal]
    simp
  have hη_cov : vecCov P ηDag = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    rw [vecCov_apply, covariance_self measurable_snd.aemeasurable, hη_law.variance_eq,
      variance_id_gaussianReal]
    simp
  have hObs_cov :
      vecCov P (fun ω ↦ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ vDag ω + ηDag ω) -
        (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ vecMean P vDag) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [obs_unconditional_cov_eq_add_state_cov (1 : Matrix (Fin 1) (Fin 1) ℝ)
      hv_mem hη_mem hUncorr, hv_cov, hη_cov, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_one]
  refine ⟨P, hP, 1, vDag, ηDag, hv_law, hη_law, hIndep, hv_mem, hη_mem, hv_mean, hη_mean,
    hUncorr, hv_cov, hη_cov,
    by rw [hv_cov]; exact Matrix.PosDef.one,
    by rw [hη_cov]; exact Matrix.PosDef.one,
    by rw [hObs_cov]; norm_num,
    by rw [hη_cov]; rfl,
    fun hEq ↦ ?_⟩
  have h00 := congr_fun (congr_fun hEq 0) 0
  rw [hObs_cov, hη_cov] at h00; norm_num at h00

end ObservationCovariance

end Papers.arxiv_2406_18066

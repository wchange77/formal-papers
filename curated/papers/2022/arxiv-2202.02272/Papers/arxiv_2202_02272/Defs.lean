module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eviatar Bach, Michael Ghil, "A multi-model
   ensemble Kalman filter for data assimilation and forecasting", arXiv:2202.02272 (v1),
   https://arxiv.org/abs/2202.02272, DOI: https://doi.org/10.1029/2022MS003123. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Probability.Filtering.EnsembleFilter
public import PaperLib.Probability.Filtering.KalmanRecursion
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse

/-!
# Core Definitions for Multi-Model Data Assimilation and the Multi-Model Ensemble Kalman Filter

Shared definitions and immediate algebraic evaluation lemmas for `arXiv:2202.02272v1`:
1. **Variational and direct multi-model data assimilation (MM-DA)**: weighted quadratic forms
   `weightedQuadForm`, single-model and multi-model 3D-Var cost functionals `singleModelObjective`
   and `multiModelObjective`, direct precision/information operators `mmForecastPrecision`,
   `mmForecastInfoVec`, `mmAnalysisPrecision`, and `mmAnalysisInfoVec`, direct multi-model Kalman
   analysis and forecast-only solutions `mmAnalysisCov`, `mmAnalysisState`, `mmForecastOnlyCov`,
   and `mmForecastOnlyState`, model-space projections `mmModelAnalysisState` and
   `mmModelAnalysisCov`, and linear error propagation `linearForecastState`, `predictabilityCov`,
   and `forecastCovProp`.
2. **Iterative MM-DA and two-model synchronization**: Moore–Penrose pseudoinverse Kalman update
   operators `kalmanPseudoGain`, `kalmanPseudoState`, `kalmanPseudoCov`, and `kalmanPseudoStep`,
   sequential model-assimilation folds `mmIterativeForecast` and `mmIterativeAnalysis` (alongside
   abstract nonlinear `daFoldModels` / `daAssimilateObs` wrappers), order-indexed sequential updates
   `mmSequentialAssimilate`, and two-model mutual nudging `syncGain` and `syncState`.
3. **Minimum-variance linear unbiased fusion and innovation-based estimation primitives**:
   multi-source linear estimators `linearFusionEstimator`, unbiased weight constraint
   `IsLinearUnbiasedWeights`, error covariance and trace risk `mvlueErrorCovFormula` and
   `mvlueTraceObjective`, optimal fusion weights `mvluePrecision`, `mvlueOptimalCov`, and
   `mvlueOptimalWeights`, repaired model observation operator `modelObsOperator` (via
   `Matrix.pinv`), innovation vector `innovationVec`, and exponential temporal smoothing
   `expSmooth`.

## Main declarations

* `Papers.arxiv_2202_02272.weightedQuadForm`,
  `Papers.arxiv_2202_02272.singleModelObjective`,
  `Papers.arxiv_2202_02272.multiModelObjective`.
* `Papers.arxiv_2202_02272.mmForecastPrecision`,
  `Papers.arxiv_2202_02272.mmForecastOnlyCov`,
  `Papers.arxiv_2202_02272.mmForecastOnlyState`,
  `Papers.arxiv_2202_02272.mmAnalysisPrecision`,
  `Papers.arxiv_2202_02272.mmAnalysisCov`,
  `Papers.arxiv_2202_02272.mmAnalysisState`,
  `Papers.arxiv_2202_02272.mmModelAnalysisState`,
  `Papers.arxiv_2202_02272.mmModelAnalysisCov`,
  `Papers.arxiv_2202_02272.predictabilityCov`,
  `Papers.arxiv_2202_02272.forecastCovProp`.
* `Papers.arxiv_2202_02272.kalmanPseudoGain`,
  `Papers.arxiv_2202_02272.kalmanPseudoState`,
  `Papers.arxiv_2202_02272.kalmanPseudoCov`,
  `Papers.arxiv_2202_02272.mmIterativeForecast`,
  `Papers.arxiv_2202_02272.mmIterativeAnalysis`,
  `Papers.arxiv_2202_02272.daFoldModels`,
  `Papers.arxiv_2202_02272.daAssimilateObs`,
  `Papers.arxiv_2202_02272.syncGain`,
  `Papers.arxiv_2202_02272.syncState`.
* `Papers.arxiv_2202_02272.linearFusionEstimator`,
  `Papers.arxiv_2202_02272.IsLinearUnbiasedWeights`,
  `Papers.arxiv_2202_02272.mvlueErrorCovFormula`,
  `Papers.arxiv_2202_02272.mvlueTraceObjective`,
  `Papers.arxiv_2202_02272.mvlueOptimalCov`,
  `Papers.arxiv_2202_02272.mvlueOptimalWeights`,
  `Papers.arxiv_2202_02272.modelObsOperator`,
  `Papers.arxiv_2202_02272.innovationVec`,
  `Papers.arxiv_2202_02272.expSmooth`.

## Source correspondence

* `mmda_arxiv_final.tex` (`arXiv:2202.02272v1`):
  * , : `weightedQuadForm`,
    `singleModelObjective`, `multiModelObjective`.
  * , , , ,
    , , : `mmAnalysisPrecision`,
    `mmAnalysisInfoVec`, `mmAnalysisCov`, `mmAnalysisState`, `mmModelAnalysisState`,
    `mmModelAnalysisCov`, `linearForecastState`, `predictabilityCov`, `forecastCovProp`,
    `mmForecastPrecision`, `mmForecastInfoVec`, `mmForecastOnlyCov`, `mmForecastOnlyState`.
  * , , ,
    , , , ,
    , , :
    `kalmanPseudoGain`, `kalmanPseudoState`, `kalmanPseudoCov`, `kalmanPseudoStep`,
    `mmIterativeForecast`, `mmIterativeAnalysis`, `daFoldModels`, `daAssimilateObs`.
  * : `modelObsOperator`, `innovationVec`.
  * : `syncGain`, `syncState`.
  * , , :
    `linearFusionEstimator`, `IsLinearUnbiasedWeights`, `mvlueErrorCovFormula`,
    `mvlueTraceObjective`, `mvluePrecision`, `mvlueOptimalCov`, `mvlueOptimalWeights`.
  * : `expSmooth`.

## Formalization Notes

* In  (line 242), the first factor $\mathbf{H}$ omits the transpose and is
  repaired to $\mathbf{H}^\top$ in `kalmanPseudoGain` / `mmIterativeAnalysis` so that the matrix
  product is conformable and agrees with –.
* In  (line 315), the factor order $\mathbf{G}_m^\dagger \mathbf{H}$ is repaired to
  $\mathbf{H} \mathbf{G}_m^\dagger$ in `modelObsOperator` so that $\mathbf{H}_m : \mathbb{R}^{n_m}
  \to \mathbb{R}^p$ satisfies $\mathbf{H}_m \mathbf{G}_m = \mathbf{H}$ when $\mathbf{G}_m$ is
  injective.
-/

public section

namespace Papers.arxiv_2202_02272

open Matrix ProbabilityTheory
open scoped Matrix

/-! ### Variational objectives and direct multi-model Kalman equations -/

section VariationalAndDirect

/-- Quadratic form $\|\mathbf{v}\|_{\mathbf{A}}^2 = \mathbf{v}^\top \mathbf{A} \mathbf{v}$. -/
def weightedQuadForm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ :=
  dotProduct v (A *ᵥ v)

/-- Unapplied definitional unfolding of `weightedQuadForm`. -/
lemma weightedQuadForm_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    weightedQuadForm A = fun v ↦ dotProduct v (A *ᵥ v) := by rfl

@[simp, grind =]
lemma weightedQuadForm_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    weightedQuadForm A v = dotProduct v (A *ᵥ v) := by rfl

/-- Single-model variational assimilation cost functional
$\mathcal{I}[\mathbf{x}] =
\|\mathbf{x} - \mathbf{x}^{\mathrm{f}}\|_{(\mathbf{P}^{\mathrm{f}})^{-1}}^2 +
\|\mathbf{H}\mathbf{x} - \mathbf{y}\|_{\mathbf{R}^{-1}}^2$. -/
noncomputable def singleModelObjective {nx ny : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype ny] [DecidableEq ny] (Pf : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (H : Matrix ny nx ℝ) (xf : nx → ℝ) (y : ny → ℝ) (x : nx → ℝ) : ℝ :=
  weightedQuadForm Pf⁻¹ (x - xf) + weightedQuadForm R⁻¹ (H *ᵥ x - y)

/-- Unapplied definitional unfolding of `singleModelObjective`. -/
lemma singleModelObjective_def {nx ny : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype ny] [DecidableEq ny] (Pf : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (H : Matrix ny nx ℝ) (xf : nx → ℝ) (y : ny → ℝ) :
    singleModelObjective Pf R H xf y =
      fun x ↦ weightedQuadForm Pf⁻¹ (x - xf) + weightedQuadForm R⁻¹ (H *ᵥ x - y) := by rfl

@[simp, grind =]
lemma singleModelObjective_apply {nx ny : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype ny] [DecidableEq ny] (Pf : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (H : Matrix ny nx ℝ) (xf : nx → ℝ) (y : ny → ℝ) (x : nx → ℝ) :
    singleModelObjective Pf R H xf y x =
      weightedQuadForm Pf⁻¹ (x - xf) + weightedQuadForm R⁻¹ (H *ᵥ x - y) := by rfl

/-- Multi-model variational assimilation cost functional
$\mathcal{J}[\mathbf{x}] = \sum_m \|\mathbf{G}_m \mathbf{x} -
\mathbf{x}_m^{\mathrm{f}}\|_{(\mathbf{P}_m^{\mathrm{f}})^{-1}}^2 +
\|\mathbf{H}\mathbf{x} - \mathbf{y}\|_{\mathbf{R}^{-1}}^2$. -/
noncomputable def multiModelObjective {μ nx ny : Type*} {nm : μ → Type*}
    [Fintype μ] [Fintype nx] [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    [Fintype ny] [DecidableEq ny]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : ∀ m, Matrix (nm m) (nm m) ℝ)
    (R : Matrix ny ny ℝ) (H : Matrix ny nx ℝ)
    (xf : ∀ m, nm m → ℝ) (y : ny → ℝ) (x : nx → ℝ) : ℝ :=
  (∑ m : μ, weightedQuadForm (Pf m)⁻¹ (G m *ᵥ x - xf m)) +
    weightedQuadForm R⁻¹ (H *ᵥ x - y)

/-- Unapplied definitional unfolding of `multiModelObjective`. -/
lemma multiModelObjective_def {μ nx ny : Type*} {nm : μ → Type*}
    [Fintype μ] [Fintype nx] [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    [Fintype ny] [DecidableEq ny]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : ∀ m, Matrix (nm m) (nm m) ℝ)
    (R : Matrix ny ny ℝ) (H : Matrix ny nx ℝ) (xf : ∀ m, nm m → ℝ) (y : ny → ℝ) :
    multiModelObjective G Pf R H xf y = fun x ↦
      (∑ m : μ, weightedQuadForm (Pf m)⁻¹ (G m *ᵥ x - xf m)) +
        weightedQuadForm R⁻¹ (H *ᵥ x - y) := by rfl

@[simp, grind =]
lemma multiModelObjective_apply {μ nx ny : Type*} {nm : μ → Type*}
    [Fintype μ] [Fintype nx] [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    [Fintype ny] [DecidableEq ny]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : ∀ m, Matrix (nm m) (nm m) ℝ)
    (R : Matrix ny ny ℝ) (H : Matrix ny nx ℝ)
    (xf : ∀ m, nm m → ℝ) (y : ny → ℝ) (x : nx → ℝ) :
    multiModelObjective G Pf R H xf y x =
      (∑ m : μ, weightedQuadForm (Pf m)⁻¹ (G m *ᵥ x - xf m)) +
        weightedQuadForm R⁻¹ (H *ᵥ x - y) := by rfl

/-- Combined multi-model forecast precision matrix
$\sum_m \mathbf{G}_m^\top (\mathbf{P}_m^{\mathrm{f}})^{-1} \mathbf{G}_m$. -/
noncomputable def mmForecastPrecision {μ nx : Type*} {nm : μ → Type*}
    [Fintype μ] [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : ∀ m, Matrix (nm m) (nm m) ℝ) : Matrix nx nx ℝ :=
  ∑ m : μ, (G m)ᵀ * (Pf m)⁻¹ * G m

/-- Unapplied definitional unfolding of `mmForecastPrecision`. -/
lemma mmForecastPrecision_def {μ nx : Type*} {nm : μ → Type*}
    [Fintype μ] [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : ∀ m, Matrix (nm m) (nm m) ℝ) :
    mmForecastPrecision G Pf = ∑ m : μ, (G m)ᵀ * (Pf m)⁻¹ * G m := by rfl

@[simp, grind =]
lemma mmForecastPrecision_apply {μ nx : Type*} {nm : μ → Type*}
    [Fintype μ] [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : ∀ m, Matrix (nm m) (nm m) ℝ) (i j : nx) :
    mmForecastPrecision G Pf i j = (∑ m : μ, (G m)ᵀ * (Pf m)⁻¹ * G m) i j := by rfl

/-- Precision-weighted forecast information vector
$\sum_m \mathbf{G}_m^\top (\mathbf{P}_m^{\mathrm{f}})^{-1} \mathbf{x}_m^{\mathrm{f}}$. -/
noncomputable def mmForecastInfoVec {μ nx : Type*} {nm : μ → Type*}
    [Fintype μ] [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : ∀ m, Matrix (nm m) (nm m) ℝ)
    (xf : ∀ m, nm m → ℝ) : nx → ℝ :=
  ∑ m : μ, ((G m)ᵀ * (Pf m)⁻¹) *ᵥ xf m

/-- Unapplied definitional unfolding of `mmForecastInfoVec`. -/
lemma mmForecastInfoVec_def {μ nx : Type*} {nm : μ → Type*}
    [Fintype μ] [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : ∀ m, Matrix (nm m) (nm m) ℝ)
    (xf : ∀ m, nm m → ℝ) :
    mmForecastInfoVec G Pf xf = ∑ m : μ, ((G m)ᵀ * (Pf m)⁻¹) *ᵥ xf m := by rfl

@[simp, grind =]
lemma mmForecastInfoVec_apply {μ nx : Type*} {nm : μ → Type*}
    [Fintype μ] [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : ∀ m, Matrix (nm m) (nm m) ℝ)
    (xf : ∀ m, nm m → ℝ) (i : nx) :
    mmForecastInfoVec G Pf xf i = (∑ m : μ, ((G m)ᵀ * (Pf m)⁻¹) *ᵥ xf m) i := by rfl

/-- Direct multi-model forecast-only covariance matrix
$\mathbf{P}_{\mathrm{fcst}}^{\mathrm{a}} =
(\sum_m \mathbf{G}_m^\top (\mathbf{P}_m^{\mathrm{f}})^{-1} \mathbf{G}_m)^{-1}$
with no observations assimilated. -/
noncomputable def mmForecastOnlyCov {μ nx : Type*} {nm : μ → Type*}
    [Fintype μ] [Fintype nx] [DecidableEq nx] [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : ∀ m, Matrix (nm m) (nm m) ℝ) : Matrix nx nx ℝ :=
  (mmForecastPrecision G Pf)⁻¹

/-- Definitional unfolding of `mmForecastOnlyCov`. -/
lemma mmForecastOnlyCov_def {μ nx : Type*} {nm : μ → Type*}
    [Fintype μ] [Fintype nx] [DecidableEq nx] [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : ∀ m, Matrix (nm m) (nm m) ℝ) :
    mmForecastOnlyCov G Pf = (mmForecastPrecision G Pf)⁻¹ := by rfl

/-- Direct multi-model forecast-only combined state
$\mathbf{x}_{\mathrm{fcst}}^{\mathrm{a}} = \mathbf{P}_{\mathrm{fcst}}^{\mathrm{a}}
(\sum_m \mathbf{G}_m^\top (\mathbf{P}_m^{\mathrm{f}})^{-1} \mathbf{x}_m^{\mathrm{f}})$. -/
noncomputable def mmForecastOnlyState {μ nx : Type*} {nm : μ → Type*}
    [Fintype μ] [Fintype nx] [DecidableEq nx] [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : ∀ m, Matrix (nm m) (nm m) ℝ)
    (xf : ∀ m, nm m → ℝ) : nx → ℝ :=
  mmForecastOnlyCov G Pf *ᵥ mmForecastInfoVec G Pf xf

/-- Definitional unfolding of `mmForecastOnlyState`. -/
lemma mmForecastOnlyState_def {μ nx : Type*} {nm : μ → Type*}
    [Fintype μ] [Fintype nx] [DecidableEq nx] [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : ∀ m, Matrix (nm m) (nm m) ℝ)
    (xf : ∀ m, nm m → ℝ) :
    mmForecastOnlyState G Pf xf = mmForecastOnlyCov G Pf *ᵥ mmForecastInfoVec G Pf xf := by rfl

/-- Full multi-model posterior precision matrix
$\sum_m \mathbf{G}_m^\top (\mathbf{P}_m^{\mathrm{f}})^{-1} \mathbf{G}_m +
\mathbf{H}^\top \mathbf{R}^{-1} \mathbf{H}$. -/
noncomputable def mmAnalysisPrecision {μ nx ny : Type*} {nm : μ → Type*}
    [Fintype μ] [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    [Fintype ny] [DecidableEq ny]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : ∀ m, Matrix (nm m) (nm m) ℝ)
    (R : Matrix ny ny ℝ) (H : Matrix ny nx ℝ) : Matrix nx nx ℝ :=
  mmForecastPrecision G Pf + Hᵀ * R⁻¹ * H

/-- Definitional unfolding of `mmAnalysisPrecision`. -/
lemma mmAnalysisPrecision_def {μ nx ny : Type*} {nm : μ → Type*}
    [Fintype μ] [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    [Fintype ny] [DecidableEq ny]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : ∀ m, Matrix (nm m) (nm m) ℝ)
    (R : Matrix ny ny ℝ) (H : Matrix ny nx ℝ) :
    mmAnalysisPrecision G Pf R H = mmForecastPrecision G Pf + Hᵀ * R⁻¹ * H := by rfl

@[simp, grind =]
lemma mmAnalysisPrecision_apply {μ nx ny : Type*} {nm : μ → Type*}
    [Fintype μ] [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    [Fintype ny] [DecidableEq ny]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : ∀ m, Matrix (nm m) (nm m) ℝ)
    (R : Matrix ny ny ℝ) (H : Matrix ny nx ℝ) (i j : nx) :
    mmAnalysisPrecision G Pf R H i j =
      (mmForecastPrecision G Pf + Hᵀ * R⁻¹ * H) i j := by rfl

/-- Full multi-model precision-weighted information vector
$\sum_m \mathbf{G}_m^\top (\mathbf{P}_m^{\mathrm{f}})^{-1} \mathbf{x}_m^{\mathrm{f}} +
\mathbf{H}^\top \mathbf{R}^{-1} \mathbf{y}$. -/
noncomputable def mmAnalysisInfoVec {μ nx ny : Type*} {nm : μ → Type*}
    [Fintype μ] [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    [Fintype ny] [DecidableEq ny]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : ∀ m, Matrix (nm m) (nm m) ℝ)
    (R : Matrix ny ny ℝ) (H : Matrix ny nx ℝ)
    (xf : ∀ m, nm m → ℝ) (y : ny → ℝ) : nx → ℝ :=
  mmForecastInfoVec G Pf xf + (Hᵀ * R⁻¹) *ᵥ y

/-- Definitional unfolding of `mmAnalysisInfoVec`. -/
lemma mmAnalysisInfoVec_def {μ nx ny : Type*} {nm : μ → Type*}
    [Fintype μ] [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    [Fintype ny] [DecidableEq ny]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : ∀ m, Matrix (nm m) (nm m) ℝ)
    (R : Matrix ny ny ℝ) (H : Matrix ny nx ℝ)
    (xf : ∀ m, nm m → ℝ) (y : ny → ℝ) :
    mmAnalysisInfoVec G Pf R H xf y = mmForecastInfoVec G Pf xf + (Hᵀ * R⁻¹) *ᵥ y := by rfl

@[simp, grind =]
lemma mmAnalysisInfoVec_apply {μ nx ny : Type*} {nm : μ → Type*}
    [Fintype μ] [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    [Fintype ny] [DecidableEq ny]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : ∀ m, Matrix (nm m) (nm m) ℝ)
    (R : Matrix ny ny ℝ) (H : Matrix ny nx ℝ)
    (xf : ∀ m, nm m → ℝ) (y : ny → ℝ) (i : nx) :
    mmAnalysisInfoVec G Pf R H xf y i =
      (mmForecastInfoVec G Pf xf + (Hᵀ * R⁻¹) *ᵥ y) i := by rfl

/-- Direct multi-model analysis error covariance matrix
$\mathbf{P}^{\mathrm{a}} = (\sum_m \mathbf{G}_m^\top (\mathbf{P}_m^{\mathrm{f}})^{-1} \mathbf{G}_m +
\mathbf{H}^\top \mathbf{R}^{-1} \mathbf{H})^{-1}$. -/
noncomputable def mmAnalysisCov {μ nx ny : Type*} {nm : μ → Type*}
    [Fintype μ] [Fintype nx] [DecidableEq nx] [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    [Fintype ny] [DecidableEq ny]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : ∀ m, Matrix (nm m) (nm m) ℝ)
    (R : Matrix ny ny ℝ) (H : Matrix ny nx ℝ) : Matrix nx nx ℝ :=
  (mmAnalysisPrecision G Pf R H)⁻¹

/-- Definitional unfolding of `mmAnalysisCov`. -/
lemma mmAnalysisCov_def {μ nx ny : Type*} {nm : μ → Type*}
    [Fintype μ] [Fintype nx] [DecidableEq nx] [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    [Fintype ny] [DecidableEq ny]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : ∀ m, Matrix (nm m) (nm m) ℝ)
    (R : Matrix ny ny ℝ) (H : Matrix ny nx ℝ) :
    mmAnalysisCov G Pf R H = (mmAnalysisPrecision G Pf R H)⁻¹ := by rfl

/-- Direct multi-model analysis state
$\mathbf{x}^{\mathrm{a}} = \mathbf{P}^{\mathrm{a}}(\sum_m \mathbf{G}_m^\top
(\mathbf{P}_m^{\mathrm{f}})^{-1} \mathbf{x}_m^{\mathrm{f}} +
\mathbf{H}^\top \mathbf{R}^{-1} \mathbf{y})$. -/
noncomputable def mmAnalysisState {μ nx ny : Type*} {nm : μ → Type*}
    [Fintype μ] [Fintype nx] [DecidableEq nx] [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    [Fintype ny] [DecidableEq ny]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : ∀ m, Matrix (nm m) (nm m) ℝ)
    (R : Matrix ny ny ℝ) (H : Matrix ny nx ℝ)
    (xf : ∀ m, nm m → ℝ) (y : ny → ℝ) : nx → ℝ :=
  mmAnalysisCov G Pf R H *ᵥ mmAnalysisInfoVec G Pf R H xf y

/-- Definitional unfolding of `mmAnalysisState`. -/
lemma mmAnalysisState_def {μ nx ny : Type*} {nm : μ → Type*}
    [Fintype μ] [Fintype nx] [DecidableEq nx] [∀ m, Fintype (nm m)] [∀ m, DecidableEq (nm m)]
    [Fintype ny] [DecidableEq ny]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pf : ∀ m, Matrix (nm m) (nm m) ℝ)
    (R : Matrix ny ny ℝ) (H : Matrix ny nx ℝ)
    (xf : ∀ m, nm m → ℝ) (y : ny → ℝ) :
    mmAnalysisState G Pf R H xf y =
      mmAnalysisCov G Pf R H *ᵥ mmAnalysisInfoVec G Pf R H xf y := by rfl

/-- Analysis state $\mathbf{x}_m^{\mathrm{a}} = \mathbf{G}_m \mathbf{x}^{\mathrm{a}}$ mapped into
the state space of model $m$. -/
def mmModelAnalysisState {μ nx : Type*} {nm : μ → Type*} [Fintype nx]
    (G : ∀ m, Matrix (nm m) nx ℝ) (xa : nx → ℝ) (m : μ) : nm m → ℝ :=
  G m *ᵥ xa

/-- Definitional unfolding of `mmModelAnalysisState`. -/
lemma mmModelAnalysisState_def {μ nx : Type*} {nm : μ → Type*} [Fintype nx]
    (G : ∀ m, Matrix (nm m) nx ℝ) (xa : nx → ℝ) (m : μ) :
    mmModelAnalysisState G xa m = G m *ᵥ xa := by rfl

@[simp, grind =]
lemma mmModelAnalysisState_apply {μ nx : Type*} {nm : μ → Type*} [Fintype nx]
    (G : ∀ m, Matrix (nm m) nx ℝ) (xa : nx → ℝ) (m : μ) (i : nm m) :
    mmModelAnalysisState G xa m i = (G m *ᵥ xa) i := by rfl

/-- Analysis error covariance $\mathbf{P}_m^{\mathrm{a}} = \mathbf{G}_m \mathbf{P}^{\mathrm{a}}
\mathbf{G}_m^\top$ mapped into the state space of model $m$. -/
def mmModelAnalysisCov {μ nx : Type*} {nm : μ → Type*} [Fintype nx]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pa : Matrix nx nx ℝ) (m : μ) : Matrix (nm m) (nm m) ℝ :=
  G m * Pa * (G m)ᵀ

/-- Definitional unfolding of `mmModelAnalysisCov`. -/
lemma mmModelAnalysisCov_def {μ nx : Type*} {nm : μ → Type*} [Fintype nx]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pa : Matrix nx nx ℝ) (m : μ) :
    mmModelAnalysisCov G Pa m = G m * Pa * (G m)ᵀ := by rfl

@[simp, grind =]
lemma mmModelAnalysisCov_apply {μ nx : Type*} {nm : μ → Type*} [Fintype nx]
    (G : ∀ m, Matrix (nm m) nx ℝ) (Pa : Matrix nx nx ℝ) (m : μ) (i j : nm m) :
    mmModelAnalysisCov G Pa m i j = (G m * Pa * (G m)ᵀ) i j := by rfl

/-- Single-step linear forecast state $\mathbf{M}_m \mathbf{x}_m^{\mathrm{a}}$. -/
def linearForecastState {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (xa : ι → ℝ) : ι → ℝ :=
  M *ᵥ xa

/-- Definitional unfolding of `linearForecastState`. -/
lemma linearForecastState_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    linearForecastState M = fun xa ↦ M *ᵥ xa := by rfl

@[simp, grind =]
lemma linearForecastState_apply {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (xa : ι → ℝ) (i : ι) :
    linearForecastState M xa i = (M *ᵥ xa) i := by rfl

/-- Predictability error covariance $\mathbf{P}^{\mathrm{p}} = \mathbf{M} \mathbf{P}^{\mathrm{a}}
\mathbf{M}^\top$ due to initial-condition uncertainty propagated under $\mathbf{M}$. -/
def predictabilityCov {ι : Type*} [Fintype ι] (M Pa : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  M * Pa * Mᵀ

/-- Definitional unfolding of `predictabilityCov`. -/
lemma predictabilityCov_def {ι : Type*} [Fintype ι] (M Pa : Matrix ι ι ℝ) :
    predictabilityCov M Pa = M * Pa * Mᵀ := by rfl

@[simp, grind =]
lemma predictabilityCov_apply {ι : Type*} [Fintype ι] (M Pa : Matrix ι ι ℝ) (i j : ι) :
    predictabilityCov M Pa i j = (M * Pa * Mᵀ) i j := by rfl

/-- Total linear forecast error covariance $\mathbf{P}^{\mathrm{f}} = \mathbf{M}
\mathbf{P}^{\mathrm{a}} \mathbf{M}^\top + \mathbf{Q}$ combining predictability and model error. -/
def forecastCovProp {ι : Type*} [Fintype ι] (M Pa Q : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  predictabilityCov M Pa + Q

/-- Definitional unfolding of `forecastCovProp`. -/
lemma forecastCovProp_def {ι : Type*} [Fintype ι] (M Pa Q : Matrix ι ι ℝ) :
    forecastCovProp M Pa Q = predictabilityCov M Pa + Q := by rfl

@[simp, grind =]
lemma forecastCovProp_apply {ι : Type*} [Fintype ι] (M Pa Q : Matrix ι ι ℝ) (i j : ι) :
    forecastCovProp M Pa Q i j = (M * Pa * Mᵀ + Q) i j := by rfl

end VariationalAndDirect

/-! ### Iterative solution and two-model synchronization -/

section IterativeAndSynchronization

/-- Moore–Penrose pseudoinverse Kalman gain
$\mathbf{K} = \mathbf{P} \mathbf{H}^\top (\mathbf{H} \mathbf{P} \mathbf{H}^\top +
\mathbf{R})^\dagger$, allowing singular covariance matrices. -/
noncomputable def kalmanPseudoGain {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]
    (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) : Matrix nx nz ℝ :=
  P * Hᵀ * (H * P * Hᵀ + R).covariancePseudoInverse

/-- Definitional unfolding of `kalmanPseudoGain`. -/
lemma kalmanPseudoGain_def {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]
    (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) :
    kalmanPseudoGain H R P = P * Hᵀ * (H * P * Hᵀ + R).covariancePseudoInverse := by rfl

@[simp, grind =]
lemma kalmanPseudoGain_apply {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]
    (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) (i : nx) (j : nz) :
    kalmanPseudoGain H R P i j =
      (P * Hᵀ * (H * P * Hᵀ + R).covariancePseudoInverse) i j := by rfl

/-- State update $\mathbf{x}^+ = \mathbf{x}^{\mathrm{f}} + \mathbf{K}(\mathbf{y} -
\mathbf{H}\mathbf{x}^{\mathrm{f}})$ using `kalmanPseudoGain`. -/
noncomputable def kalmanPseudoState {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]
    (xf : nx → ℝ) (P : Matrix nx nx ℝ) (y : nz → ℝ) (R : Matrix nz nz ℝ)
    (H : Matrix nz nx ℝ) : nx → ℝ :=
  xf + kalmanPseudoGain H R P *ᵥ (y - H *ᵥ xf)

/-- Definitional unfolding of `kalmanPseudoState`. -/
lemma kalmanPseudoState_def {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]
    (xf : nx → ℝ) (P : Matrix nx nx ℝ) (y : nz → ℝ) (R : Matrix nz nz ℝ)
    (H : Matrix nz nx ℝ) :
    kalmanPseudoState xf P y R H = xf + kalmanPseudoGain H R P *ᵥ (y - H *ᵥ xf) := by rfl

@[simp, grind =]
lemma kalmanPseudoState_apply {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]
    (xf : nx → ℝ) (P : Matrix nx nx ℝ) (y : nz → ℝ) (R : Matrix nz nz ℝ)
    (H : Matrix nz nx ℝ) (i : nx) :
    kalmanPseudoState xf P y R H i = (xf + kalmanPseudoGain H R P *ᵥ (y - H *ᵥ xf)) i := by rfl

/-- Covariance update $\mathbf{P}^+ = (\mathbf{I} - \mathbf{K}\mathbf{H})\mathbf{P}$ using
`kalmanPseudoGain`. -/
noncomputable def kalmanPseudoCov {nx nz : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nz] [DecidableEq nz] (P : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (H : Matrix nz nx ℝ) : Matrix nx nx ℝ :=
  (1 - kalmanPseudoGain H R P * H) * P

/-- Definitional unfolding of `kalmanPseudoCov`. -/
lemma kalmanPseudoCov_def {nx nz : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nz] [DecidableEq nz] (P : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (H : Matrix nz nx ℝ) :
    kalmanPseudoCov P R H = (1 - kalmanPseudoGain H R P * H) * P := by rfl

@[simp, grind =]
lemma kalmanPseudoCov_apply {nx nz : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nz] [DecidableEq nz] (P : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (H : Matrix nz nx ℝ) (i j : nx) :
    kalmanPseudoCov P R H i j =
      (((1 : Matrix nx nx ℝ) - kalmanPseudoGain H R P * H) * P) i j := by rfl

/-- Paired state-and-covariance single-step Kalman assimilation update with pseudoinverse gain. -/
noncomputable def kalmanPseudoStep {nx nz : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nz] [DecidableEq nz] (xf : nx → ℝ) (P : Matrix nx nx ℝ) (y : nz → ℝ)
    (R : Matrix nz nz ℝ) (H : Matrix nz nx ℝ) : (nx → ℝ) × Matrix nx nx ℝ :=
  (kalmanPseudoState xf P y R H, kalmanPseudoCov P R H)

@[simp, grind =]
lemma kalmanPseudoStep_fst {nx nz : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nz] [DecidableEq nz] (xf : nx → ℝ) (P : Matrix nx nx ℝ) (y : nz → ℝ)
    (R : Matrix nz nz ℝ) (H : Matrix nz nx ℝ) :
    (kalmanPseudoStep xf P y R H).1 = kalmanPseudoState xf P y R H := by rfl

@[simp, grind =]
lemma kalmanPseudoStep_snd {nx nz : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nz] [DecidableEq nz] (xf : nx → ℝ) (P : Matrix nx nx ℝ) (y : nz → ℝ)
    (R : Matrix nz nz ℝ) (H : Matrix nz nx ℝ) :
    (kalmanPseudoStep xf P y R H).2 = kalmanPseudoCov P R H := by rfl

/-- Sequential fold of a general single-model DA update $\mathcal{F}_{\mathrm{DA}}$ across $K$
additional models (`m = 2, ..., M` in 1-based indexing, where `M = K + 1`), allowing nonlinear
inter-model operators $\mathcal{G}_k$. -/
def daFoldModels {nx : Type*} :
    ∀ {K : ℕ} {nm : Fin K → Type*},
      (∀ k : Fin K,
        (nx → ℝ) → Matrix nx nx ℝ → (nm k → ℝ) → Matrix (nm k) (nm k) ℝ →
          ((nx → ℝ) → (nm k → ℝ)) → (nx → ℝ) × Matrix nx nx ℝ) →
      ((nx → ℝ) × Matrix nx nx ℝ) →
      (∀ k : Fin K, nm k → ℝ) →
      (∀ k : Fin K, Matrix (nm k) (nm k) ℝ) →
      (∀ k : Fin K, (nx → ℝ) → (nm k → ℝ)) →
      (nx → ℝ) × Matrix nx nx ℝ
  | 0, _, _, init, _, _, _ => init
  | K + 1, _, fda, init, xf, Pf, calG =>
      let prev := daFoldModels (K := K)
        (fun k ↦ fda k.castSucc) init (fun k ↦ xf k.castSucc)
        (fun k ↦ Pf k.castSucc) (fun k ↦ calG k.castSucc)
      fda (Fin.last K) prev.1 prev.2 (xf (Fin.last K)) (Pf (Fin.last K)) (calG (Fin.last K))

@[simp, grind =]
lemma daFoldModels_zero {nx : Type*} {nm : Fin 0 → Type*}
    (fda : ∀ k : Fin 0,
      (nx → ℝ) → Matrix nx nx ℝ → (nm k → ℝ) → Matrix (nm k) (nm k) ℝ →
        ((nx → ℝ) → (nm k → ℝ)) → (nx → ℝ) × Matrix nx nx ℝ)
    (init : (nx → ℝ) × Matrix nx nx ℝ) (xf : ∀ k : Fin 0, nm k → ℝ)
    (Pf : ∀ k : Fin 0, Matrix (nm k) (nm k) ℝ)
    (calG : ∀ k : Fin 0, (nx → ℝ) → (nm k → ℝ)) :
    daFoldModels fda init xf Pf calG = init := by rfl

@[simp, grind =]
lemma daFoldModels_succ {nx : Type*} {K : ℕ} {nm : Fin (K + 1) → Type*}
    (fda : ∀ k : Fin (K + 1),
      (nx → ℝ) → Matrix nx nx ℝ → (nm k → ℝ) → Matrix (nm k) (nm k) ℝ →
        ((nx → ℝ) → (nm k → ℝ)) → (nx → ℝ) × Matrix nx nx ℝ)
    (init : (nx → ℝ) × Matrix nx nx ℝ) (xf : ∀ k : Fin (K + 1), nm k → ℝ)
    (Pf : ∀ k : Fin (K + 1), Matrix (nm k) (nm k) ℝ)
    (calG : ∀ k : Fin (K + 1), (nx → ℝ) → (nm k → ℝ)) :
    daFoldModels fda init xf Pf calG =
      let prev := daFoldModels (K := K)
        (fun k ↦ fda k.castSucc) init (fun k ↦ xf k.castSucc)
        (fun k ↦ Pf k.castSucc) (fun k ↦ calG k.castSucc)
      fda (Fin.last K) prev.1 prev.2 (xf (Fin.last K)) (Pf (Fin.last K))
        (calG (Fin.last K)) := by rfl

/-- Final observation assimilation step $(\mathbf{x}^{\mathrm{a}}, \mathbf{P}^{\mathrm{a}}) =
\mathcal{F}_{\mathrm{DA}}(\mathbf{x}_{1:M}^{\mathrm{f}'}, \mathbf{P}_{1:M}^{\mathrm{f}'},
\mathbf{y}, \mathbf{R}, \mathcal{H})$ following `daFoldModels`. -/
def daAssimilateObs {nx ny : Type*}
    (fdaObs : (nx → ℝ) → Matrix nx nx ℝ → (ny → ℝ) → Matrix ny ny ℝ →
      ((nx → ℝ) → (ny → ℝ)) → (nx → ℝ) × Matrix nx nx ℝ)
    (combined : (nx → ℝ) × Matrix nx nx ℝ) (y : ny → ℝ) (R : Matrix ny ny ℝ)
    (calH : (nx → ℝ) → (ny → ℝ)) : (nx → ℝ) × Matrix nx nx ℝ :=
  fdaObs combined.1 combined.2 y R calH

@[simp, grind =]
lemma daAssimilateObs_apply {nx ny : Type*}
    (fdaObs : (nx → ℝ) → Matrix nx nx ℝ → (ny → ℝ) → Matrix ny ny ℝ →
      ((nx → ℝ) → (ny → ℝ)) → (nx → ℝ) × Matrix nx nx ℝ)
    (combined : (nx → ℝ) × Matrix nx nx ℝ) (y : ny → ℝ) (R : Matrix ny ny ℝ)
    (calH : (nx → ℝ) → (ny → ℝ)) :
    daAssimilateObs fdaObs combined y R calH = fdaObs combined.1 combined.2 y R calH := by rfl

/-- Sequential linear Kalman fold over a list of indexed observations/models
`l : List ι`, assimilating `(G i, P i, z i)` at each step into `(x, P_curr)`. -/
noncomputable def mmSequentialAssimilate {ι nx : Type*} {nz : ι → Type*}
    [Fintype nx] [DecidableEq nx] [∀ i, Fintype (nz i)] [∀ i, DecidableEq (nz i)]
    (G : ∀ i, Matrix (nz i) nx ℝ) (P : ∀ i, Matrix (nz i) (nz i) ℝ) (z : ∀ i, nz i → ℝ)
    (init : (nx → ℝ) × Matrix nx nx ℝ) (l : List ι) : (nx → ℝ) × Matrix nx nx ℝ :=
  l.foldl (fun acc i ↦ kalmanPseudoStep acc.1 acc.2 (z i) (P i) (G i)) init

/-- Definitional unfolding of `mmSequentialAssimilate`. -/
lemma mmSequentialAssimilate_def {ι nx : Type*} {nz : ι → Type*}
    [Fintype nx] [DecidableEq nx] [∀ i, Fintype (nz i)] [∀ i, DecidableEq (nz i)]
    (G : ∀ i, Matrix (nz i) nx ℝ) (P : ∀ i, Matrix (nz i) (nz i) ℝ) (z : ∀ i, nz i → ℝ)
    (init : (nx → ℝ) × Matrix nx nx ℝ) (l : List ι) :
    mmSequentialAssimilate G P z init l =
      l.foldl (fun acc i ↦ kalmanPseudoStep acc.1 acc.2 (z i) (P i) (G i)) init := by rfl

@[simp, grind =]
lemma mmSequentialAssimilate_nil {ι nx : Type*} {nz : ι → Type*}
    [Fintype nx] [DecidableEq nx] [∀ i, Fintype (nz i)] [∀ i, DecidableEq (nz i)]
    (G : ∀ i, Matrix (nz i) nx ℝ) (P : ∀ i, Matrix (nz i) (nz i) ℝ) (z : ∀ i, nz i → ℝ)
    (init : (nx → ℝ) × Matrix nx nx ℝ) :
    mmSequentialAssimilate G P z init [] = init := by rfl

@[simp, grind =]
lemma mmSequentialAssimilate_cons {ι nx : Type*} {nz : ι → Type*}
    [Fintype nx] [DecidableEq nx] [∀ i, Fintype (nz i)] [∀ i, DecidableEq (nz i)]
    (G : ∀ i, Matrix (nz i) nx ℝ) (P : ∀ i, Matrix (nz i) (nz i) ℝ) (z : ∀ i, nz i → ℝ)
    (init : (nx → ℝ) × Matrix nx nx ℝ) (i : ι) (l : List ι) :
    mmSequentialAssimilate G P z init (i :: l) =
      mmSequentialAssimilate G P z (kalmanPseudoStep init.1 init.2 (z i) (P i) (G i)) l := by rfl

/-- Iterative multi-model forecast combination $(\mathbf{x}_{1:M}^{\mathrm{f}'},
\mathbf{P}_{1:M}^{\mathrm{f}'})$ starting from reference model $0$ (`(xf₀, Pf₀)`) and sequentially
assimilating `K` additional models via `kalmanPseudoStep`. -/
noncomputable def mmIterativeForecast {nx : Type*} {K : ℕ} {nm : Fin K → Type*}
    [Fintype nx] [DecidableEq nx] [∀ k, Fintype (nm k)] [∀ k, DecidableEq (nm k)]
    (xf₀ : nx → ℝ) (Pf₀ : Matrix nx nx ℝ)
    (G : ∀ k : Fin K, Matrix (nm k) nx ℝ) (Pf : ∀ k : Fin K, Matrix (nm k) (nm k) ℝ)
    (xf : ∀ k : Fin K, nm k → ℝ) : (nx → ℝ) × Matrix nx nx ℝ :=
  mmSequentialAssimilate G Pf xf (xf₀, Pf₀) (List.finRange K)

/-- Definitional unfolding of `mmIterativeForecast`. -/
lemma mmIterativeForecast_def {nx : Type*} {K : ℕ} {nm : Fin K → Type*}
    [Fintype nx] [DecidableEq nx] [∀ k, Fintype (nm k)] [∀ k, DecidableEq (nm k)]
    (xf₀ : nx → ℝ) (Pf₀ : Matrix nx nx ℝ)
    (G : ∀ k : Fin K, Matrix (nm k) nx ℝ) (Pf : ∀ k : Fin K, Matrix (nm k) (nm k) ℝ)
    (xf : ∀ k : Fin K, nm k → ℝ) :
    mmIterativeForecast xf₀ Pf₀ G Pf xf =
      mmSequentialAssimilate G Pf xf (xf₀, Pf₀) (List.finRange K) := by rfl

/-- Full iterative multi-model Kalman analysis $(\mathbf{x}^{\mathrm{a}}, \mathbf{P}^{\mathrm{a}})$
computing `mmIterativeForecast` and then assimilating observation $(\mathbf{y}, \mathbf{R},
\mathbf{H})$ via repaired `kalmanPseudoStep`. -/
noncomputable def mmIterativeAnalysis {nx ny : Type*} {K : ℕ} {nm : Fin K → Type*}
    [Fintype nx] [DecidableEq nx] [∀ k, Fintype (nm k)] [∀ k, DecidableEq (nm k)]
    [Fintype ny] [DecidableEq ny]
    (xf₀ : nx → ℝ) (Pf₀ : Matrix nx nx ℝ)
    (G : ∀ k : Fin K, Matrix (nm k) nx ℝ) (Pf : ∀ k : Fin K, Matrix (nm k) (nm k) ℝ)
    (xf : ∀ k : Fin K, nm k → ℝ)
    (y : ny → ℝ) (R : Matrix ny ny ℝ) (H : Matrix ny nx ℝ) : (nx → ℝ) × Matrix nx nx ℝ :=
  let fcst := mmIterativeForecast xf₀ Pf₀ G Pf xf
  kalmanPseudoStep fcst.1 fcst.2 y R H

/-- Definitional unfolding of `mmIterativeAnalysis`. -/
lemma mmIterativeAnalysis_def {nx ny : Type*} {K : ℕ} {nm : Fin K → Type*}
    [Fintype nx] [DecidableEq nx] [∀ k, Fintype (nm k)] [∀ k, DecidableEq (nm k)]
    [Fintype ny] [DecidableEq ny]
    (xf₀ : nx → ℝ) (Pf₀ : Matrix nx nx ℝ)
    (G : ∀ k : Fin K, Matrix (nm k) nx ℝ) (Pf : ∀ k : Fin K, Matrix (nm k) (nm k) ℝ)
    (xf : ∀ k : Fin K, nm k → ℝ)
    (y : ny → ℝ) (R : Matrix ny ny ℝ) (H : Matrix ny nx ℝ) :
    mmIterativeAnalysis xf₀ Pf₀ G Pf xf y R H =
      kalmanPseudoStep (mmIterativeForecast xf₀ Pf₀ G Pf xf).1
        (mmIterativeForecast xf₀ Pf₀ G Pf xf).2 y R H := by rfl

/-- Two-model synchronization gain $\mathbf{K}_2 = \mathbf{P}_1^{\mathrm{f}}
\mathbf{G}_{1\to 2}^\top (\mathbf{G}_{1\to 2} \mathbf{P}_1^{\mathrm{f}}
\mathbf{G}_{1\to 2}^\top + \mathbf{P}_2^{\mathrm{f}})^{-1}$ nudging model 1 towards model 2. -/
noncomputable def syncGain {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    (P₁ : Matrix n₁ n₁ ℝ) (P₂ : Matrix n₂ n₂ ℝ) (G₁₂ : Matrix n₂ n₁ ℝ) : Matrix n₁ n₂ ℝ :=
  kalmanFilterGain G₁₂ P₂ P₁

/-- Definitional unfolding of `syncGain`. -/
lemma syncGain_def {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    (P₁ : Matrix n₁ n₁ ℝ) (P₂ : Matrix n₂ n₂ ℝ) (G₁₂ : Matrix n₂ n₁ ℝ) :
    syncGain P₁ P₂ G₁₂ = P₁ * G₁₂ᵀ * (G₁₂ * P₁ * G₁₂ᵀ + P₂)⁻¹ := by rfl

/-- Two-model impulsive synchronization state $\mathbf{x}_1 = \mathbf{x}_1^{\mathrm{f}} +
\mathbf{K}_2 (\mathbf{x}_2^{\mathrm{f}} - \mathbf{G}_{1\to 2} \mathbf{x}_1^{\mathrm{f}})$. -/
noncomputable def syncState {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    (P₁ : Matrix n₁ n₁ ℝ) (P₂ : Matrix n₂ n₂ ℝ) (G₁₂ : Matrix n₂ n₁ ℝ)
    (xf₁ : n₁ → ℝ) (xf₂ : n₂ → ℝ) : n₁ → ℝ :=
  xf₁ + syncGain P₁ P₂ G₁₂ *ᵥ (xf₂ - G₁₂ *ᵥ xf₁)

/-- Definitional unfolding of `syncState`. -/
lemma syncState_def {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    (P₁ : Matrix n₁ n₁ ℝ) (P₂ : Matrix n₂ n₂ ℝ) (G₁₂ : Matrix n₂ n₁ ℝ)
    (xf₁ : n₁ → ℝ) (xf₂ : n₂ → ℝ) :
    syncState P₁ P₂ G₁₂ xf₁ xf₂ = xf₁ + syncGain P₁ P₂ G₁₂ *ᵥ (xf₂ - G₁₂ *ᵥ xf₁) := by rfl

@[simp, grind =]
lemma syncState_apply {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    (P₁ : Matrix n₁ n₁ ℝ) (P₂ : Matrix n₂ n₂ ℝ) (G₁₂ : Matrix n₂ n₁ ℝ)
    (xf₁ : n₁ → ℝ) (xf₂ : n₂ → ℝ) (i : n₁) :
    syncState P₁ P₂ G₁₂ xf₁ xf₂ i = (xf₁ + syncGain P₁ P₂ G₁₂ *ᵥ (xf₂ - G₁₂ *ᵥ xf₁)) i := by rfl

end IterativeAndSynchronization

/-! ### Minimum-variance linear unbiased estimation and model error estimation primitives -/

section FusionAndEstimation

/-- Multi-source linear state estimator $\hat{\mathbf{x}} = \sum_\ell \mathbf{A}_\ell
\hat{\mathbf{x}}_\ell$. -/
def linearFusionEstimator {ι κ : Type*} {n : κ → Type*} [Fintype κ] [∀ ℓ, Fintype (n ℓ)]
    (A : ∀ ℓ, Matrix ι (n ℓ) ℝ) (xHat : ∀ ℓ, n ℓ → ℝ) : ι → ℝ :=
  ∑ ℓ : κ, A ℓ *ᵥ xHat ℓ

/-- Definitional unfolding of `linearFusionEstimator`. -/
lemma linearFusionEstimator_def {ι κ : Type*} {n : κ → Type*} [Fintype κ] [∀ ℓ, Fintype (n ℓ)]
    (A : ∀ ℓ, Matrix ι (n ℓ) ℝ) (xHat : ∀ ℓ, n ℓ → ℝ) :
    linearFusionEstimator A xHat = ∑ ℓ : κ, A ℓ *ᵥ xHat ℓ := by rfl

@[simp, grind =]
lemma linearFusionEstimator_apply {ι κ : Type*} {n : κ → Type*} [Fintype κ] [∀ ℓ, Fintype (n ℓ)]
    (A : ∀ ℓ, Matrix ι (n ℓ) ℝ) (xHat : ∀ ℓ, n ℓ → ℝ) (i : ι) :
    linearFusionEstimator A xHat i = ∑ ℓ : κ, (A ℓ *ᵥ xHat ℓ) i := by
  simp [linearFusionEstimator]

/-- Algebraic unbiasedness constraint $\sum_{\ell=1}^L \mathbf{A}_\ell \mathbf{G}_\ell = \mathbf{I}$
for linear fusion weights. -/
def IsLinearUnbiasedWeights {ι κ : Type*} {n : κ → Type*}
    [Fintype κ] [DecidableEq ι] [∀ ℓ, Fintype (n ℓ)]
    (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) (A : ∀ ℓ, Matrix ι (n ℓ) ℝ) : Prop :=
  (∑ ℓ : κ, A ℓ * G ℓ) = 1

@[simp, grind =]
lemma isLinearUnbiasedWeights_iff {ι κ : Type*} {n : κ → Type*}
    [Fintype κ] [DecidableEq ι] [∀ ℓ, Fintype (n ℓ)]
    (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) (A : ∀ ℓ, Matrix ι (n ℓ) ℝ) :
    IsLinearUnbiasedWeights G A ↔ (∑ ℓ : κ, A ℓ * G ℓ) = 1 := by rfl

/-- Error covariance matrix $\mathbf{P}(\mathbf{A}) = \sum_\ell \mathbf{A}_\ell \mathbf{P}_\ell
\mathbf{A}_\ell^\top$ of an unbiased linear fusion estimator under mutually uncorrelated errors. -/
def mvlueErrorCovFormula {ι κ : Type*} {n : κ → Type*} [Fintype κ] [∀ ℓ, Fintype (n ℓ)]
    (P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ) (A : ∀ ℓ, Matrix ι (n ℓ) ℝ) : Matrix ι ι ℝ :=
  ∑ ℓ : κ, A ℓ * P ℓ * (A ℓ)ᵀ

/-- Definitional unfolding of `mvlueErrorCovFormula`. -/
lemma mvlueErrorCovFormula_def {ι κ : Type*} {n : κ → Type*} [Fintype κ] [∀ ℓ, Fintype (n ℓ)]
    (P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ) (A : ∀ ℓ, Matrix ι (n ℓ) ℝ) :
    mvlueErrorCovFormula P A = ∑ ℓ : κ, A ℓ * P ℓ * (A ℓ)ᵀ := by rfl

@[simp, grind =]
lemma mvlueErrorCovFormula_apply {ι κ : Type*} {n : κ → Type*} [Fintype κ] [∀ ℓ, Fintype (n ℓ)]
    (P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ) (A : ∀ ℓ, Matrix ι (n ℓ) ℝ) (i j : ι) :
    mvlueErrorCovFormula P A i j = (∑ ℓ : κ, A ℓ * P ℓ * (A ℓ)ᵀ) i j := by rfl

/-- Scalar minimum-variance trace objective $J(\mathbf{A}) = \mathrm{tr}(\mathbf{P}(\mathbf{A})) =
\sum_\ell \mathrm{tr}(\mathbf{A}_\ell \mathbf{P}_\ell \mathbf{A}_\ell^\top)$. -/
def mvlueTraceObjective {ι κ : Type*} {n : κ → Type*}
    [Fintype ι] [Fintype κ] [∀ ℓ, Fintype (n ℓ)]
    (P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ) (A : ∀ ℓ, Matrix ι (n ℓ) ℝ) : ℝ :=
  (mvlueErrorCovFormula P A).trace

/-- Definitional unfolding of `mvlueTraceObjective`. -/
lemma mvlueTraceObjective_def {ι κ : Type*} {n : κ → Type*}
    [Fintype ι] [Fintype κ] [∀ ℓ, Fintype (n ℓ)]
    (P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ) (A : ∀ ℓ, Matrix ι (n ℓ) ℝ) :
    mvlueTraceObjective P A = (mvlueErrorCovFormula P A).trace := by rfl

@[simp, grind =]
lemma mvlueTraceObjective_apply {ι κ : Type*} {n : κ → Type*}
    [Fintype ι] [Fintype κ] [∀ ℓ, Fintype (n ℓ)]
    (P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ) (A : ∀ ℓ, Matrix ι (n ℓ) ℝ) :
    mvlueTraceObjective P A = ∑ ℓ : κ, (A ℓ * P ℓ * (A ℓ)ᵀ).trace := by
  simp [mvlueTraceObjective, mvlueErrorCovFormula, Matrix.trace_sum]

/-- Information matrix $\sum_{\ell'} \mathbf{G}_{\ell'}^\top \mathbf{P}_{\ell'}^{-1}
\mathbf{G}_{\ell'}$ of the multi-source linear estimation problem. -/
noncomputable def mvluePrecision {ι κ : Type*} {n : κ → Type*}
    [Fintype κ] [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)]
    (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) (P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ) : Matrix ι ι ℝ :=
  mmForecastPrecision G P

/-- Definitional unfolding of `mvluePrecision`. -/
lemma mvluePrecision_def {ι κ : Type*} {n : κ → Type*}
    [Fintype κ] [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)]
    (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) (P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ) :
    mvluePrecision G P = ∑ ℓ : κ, (G ℓ)ᵀ * (P ℓ)⁻¹ * G ℓ := by rfl

/-- Optimal minimum-variance fusion covariance
$(\sum_{\ell'} \mathbf{G}_{\ell'}^\top \mathbf{P}_{\ell'}^{-1} \mathbf{G}_{\ell'})^{-1}$. -/
noncomputable def mvlueOptimalCov {ι κ : Type*} {n : κ → Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)]
    (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) (P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ) : Matrix ι ι ℝ :=
  (mvluePrecision G P)⁻¹

/-- Definitional unfolding of `mvlueOptimalCov`. -/
lemma mvlueOptimalCov_def {ι κ : Type*} {n : κ → Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)]
    (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) (P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ) :
    mvlueOptimalCov G P = (mvluePrecision G P)⁻¹ := by rfl

/-- Optimal linear minimum-variance weight matrices
$\mathbf{A}_\ell = (\sum_{\ell'} \mathbf{G}_{\ell'}^\top \mathbf{P}_{\ell'}^{-1}
\mathbf{G}_{\ell'})^{-1} \mathbf{G}_\ell^\top \mathbf{P}_\ell^{-1}$. -/
noncomputable def mvlueOptimalWeights {ι κ : Type*} {n : κ → Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)]
    (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) (P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ) (ℓ : κ) : Matrix ι (n ℓ) ℝ :=
  mvlueOptimalCov G P * (G ℓ)ᵀ * (P ℓ)⁻¹

/-- Definitional unfolding of `mvlueOptimalWeights`. -/
lemma mvlueOptimalWeights_def {ι κ : Type*} {n : κ → Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)]
    (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) (P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ) (ℓ : κ) :
    mvlueOptimalWeights G P ℓ = mvlueOptimalCov G P * (G ℓ)ᵀ * (P ℓ)⁻¹ := by rfl

@[simp, grind =]
lemma mvlueOptimalWeights_apply {ι κ : Type*} {n : κ → Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)]
    (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) (P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ)
    (ℓ : κ) (i : ι) (j : n ℓ) :
    mvlueOptimalWeights G P ℓ i j = (mvlueOptimalCov G P * (G ℓ)ᵀ * (P ℓ)⁻¹) i j := by rfl

/-- Repaired model-space observation operator $\mathbf{H}_m = \mathbf{H} \mathbf{G}_m^\dagger :
\mathbb{R}^{n_m} \to \mathbb{R}^p$ for an injective reference-to-model operator $\mathbf{G}_m$,
using `Matrix.pinv` from `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`. -/
noncomputable def modelObsOperator {nx nm ny : Type*} [Fintype nx] [Fintype nm]
    (G : Matrix nm nx ℝ) (H : Matrix ny nx ℝ) : Matrix ny nm ℝ :=
  H * G.pinv

/-- Definitional unfolding of `modelObsOperator`. -/
lemma modelObsOperator_def {nx nm ny : Type*} [Fintype nx] [Fintype nm]
    (G : Matrix nm nx ℝ) (H : Matrix ny nx ℝ) :
    modelObsOperator G H = H * G.pinv := by rfl

@[simp, grind =]
lemma modelObsOperator_apply {nx nm ny : Type*} [Fintype nx] [Fintype nm]
    (G : Matrix nm nx ℝ) (H : Matrix ny nx ℝ) (i : ny) (j : nm) :
    modelObsOperator G H i j = (H * G.pinv) i j := by rfl

/-- Innovation vector $\mathbf{d} = \mathbf{y} - \mathbf{H}\mathbf{x}^{\mathrm{f}}$ measuring the
observation-minus-forecast discrepancy. -/
def innovationVec {nx ny : Type*} [Fintype nx] (H : Matrix ny nx ℝ) (y : ny → ℝ)
    (xf : nx → ℝ) : ny → ℝ :=
  y - H *ᵥ xf

/-- Definitional unfolding of `innovationVec`. -/
lemma innovationVec_def {nx ny : Type*} [Fintype nx] (H : Matrix ny nx ℝ) (y : ny → ℝ)
    (xf : nx → ℝ) : innovationVec H y xf = y - H *ᵥ xf := by rfl

@[simp, grind =]
lemma innovationVec_apply {nx ny : Type*} [Fintype nx] (H : Matrix ny nx ℝ) (y : ny → ℝ)
    (xf : nx → ℝ) (i : ny) : innovationVec H y xf i = y i - (H *ᵥ xf) i := by rfl

/-- Exponential temporal smoothing step $\widetilde{q}_{k+1} = \delta \hat{q}_k +
(1 - \delta) \widetilde{q}_k$ over any real module (scalars or matrices). -/
def expSmooth {E : Type*} [AddCommGroup E] [Module ℝ E] (δ : ℝ) (est prev : E) : E :=
  δ • est + (1 - δ) • prev

/-- Definitional unfolding of `expSmooth`. -/
lemma expSmooth_def {E : Type*} [AddCommGroup E] [Module ℝ E] (δ : ℝ) (est prev : E) :
    expSmooth δ est prev = δ • est + (1 - δ) • prev := by rfl

@[simp, grind =]
lemma expSmooth_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (δ : ℝ) (est prev : E) :
    expSmooth δ est prev = δ • est + (1 - δ) • prev := by rfl

end FusionAndEstimation

end Papers.arxiv_2202_02272

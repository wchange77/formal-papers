module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Qi, "Optimal Depth of Neural
   Networks", arXiv:2506.16862 (v1), https://arxiv.org/abs/2506.16862. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2506_16862.FiniteHorizonPolicy
public import Papers.arxiv_2506_16862.ResNetProcess

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Depth Regularization Objective, Utility Instantiations, and ASTI Loss

This module formalizes Sections 5, 6, and Section 9.2.1 (`\label{sec:objective}`,
`\eqref{eq:depth_loss}`, `\eqref{eq:asti_loss}`) of Qian Qi, *"Optimal
Depth of Neural Networks"* (`arXiv:2506.16862v1`).

* **Section 5 (Depth Regularization Objective)**:
  * `depthRegularizationLoss` (`\eqref{eq:depth_loss}`) and `totalTrainingObjective`, with
    nonnegativity, monotonicity in horizon `L`, and termwise domination bounds.
  * `sq_expected_norm_residual_le_expected_sq`: Jensen's inequality
    `(E[‖f_l(h_l)‖])^2 ≤ E[‖f_l(h_l)‖^2]`.
  * `expected_norm_residual_le_of_depthRegularizationLoss` and
    `negative_expected_utility_drift_of_depthRegularizationLoss`: linking `depthRegularizationLoss`
    directly to `negative_expected_utility_drift`.
  * `polyDepthWeight` (`w_l = (l + 1)^α`) and `quadDepthWeight` (`w_l = (l / L)^2`) with
    positivity/nonnegativity and strict monotonicity.
* **Section 6 & Section 9.2.1 (Concrete Utility Instantiations)**:
  * `softmaxProb` and `softmaxVec` on `EuclideanSpace ℝ (Fin K)` with positivity, unit-sum,
    unit-ball norm bound, and `LipschitzWith 1 softmaxVec` via Fréchet derivative bounds.
  * `softmaxConfidence` and `confidenceUtility`: prediction-confidence utility satisfying
    Assumption A1 (`IsBoundedUtility (confidenceUtility head) (1 / K) 1`) and Assumption A2
    (`HasCompactLipschitzTrajectory` with Lipschitz constant `‖head‖₊`).
  * `crossEntropyLoss` and `clfUtility`: negative cross-entropy utility with log-sum-exp identity,
    nonnegativity/nonpositivity, `LipschitzWith 2` on logits, `LipschitzWith (2 * ‖head‖₊)` on
    hidden states, and compact-set boundedness.
  * `infoUtility`: mutual-information utility `I(h_l; Y)` with nonnegativity, data processing
    inequality `mutualInfoRV_resnetState_succ_le`, and `infoUtility_succ_sub_lt_cost`.
  * Universal regularizer drift bounds `expected_utility_drift_le_of_depthRegularizationLoss` and
    `negative_expected_utility_drift_of_depthRegularizationLoss_strict`.
  * `astiSampleLoss`, `intermediateSupervisionLoss`, and `expectedAstiLoss` (`\eqref{eq:asti_loss}`)
    decomposing into final task loss, `β`-weighted intermediate supervision, and
    `λ`-weighted depth regularization.
* **Intended-Domain Witness**:
  * `exists_trainingAndUtility_witness` on `EuclideanSpace ℝ (Fin 2)` with `Fin 2` classes and
    fair-coin `Bool`, instantiating `confidenceUtility`, `clfUtility`, `infoUtility`,
    `depthRegularizationLoss`, `polyDepthWeight`, and `expectedAstiLoss`.

## Main declarations

* `Papers.arxiv_2506_16862.depthRegularizationLoss`
* `Papers.arxiv_2506_16862.totalTrainingObjective`
* `Papers.arxiv_2506_16862.sq_expected_norm_residual_le_expected_sq`
* `Papers.arxiv_2506_16862.expected_norm_residual_le_of_depthRegularizationLoss`
* `Papers.arxiv_2506_16862.negative_expected_utility_drift_of_depthRegularizationLoss`
* `Papers.arxiv_2506_16862.polyDepthWeight`
* `Papers.arxiv_2506_16862.quadDepthWeight`
* `Papers.arxiv_2506_16862.softmaxProb`
* `Papers.arxiv_2506_16862.softmaxVec`
* `Papers.arxiv_2506_16862.lipschitzWith_softmaxVec`
* `Papers.arxiv_2506_16862.softmaxConfidence`
* `Papers.arxiv_2506_16862.confidenceUtility`
* `Papers.arxiv_2506_16862.isBoundedUtility_confidenceUtility`
* `Papers.arxiv_2506_16862.lipschitzWith_confidenceUtility`
* `Papers.arxiv_2506_16862.hasCompactLipschitzTrajectory_confidenceUtility`
* `Papers.arxiv_2506_16862.crossEntropyLoss`
* `Papers.arxiv_2506_16862.clfUtility`
* `Papers.arxiv_2506_16862.lipschitzWith_crossEntropyLoss`
* `Papers.arxiv_2506_16862.lipschitzWith_clfUtility`
* `Papers.arxiv_2506_16862.hasCompactLipschitzTrajectory_clfUtility`
* `Papers.arxiv_2506_16862.exists_isBoundedUtility_clfUtility_on_compact`
* `Papers.arxiv_2506_16862.infoUtility`
* `Papers.arxiv_2506_16862.mutualInfoRV_resnetState_succ_le`
* `Papers.arxiv_2506_16862.infoUtility_succ_sub_lt_cost`
* `Papers.arxiv_2506_16862.expected_utility_drift_le_of_depthRegularizationLoss`
* `Papers.arxiv_2506_16862.negative_expected_utility_drift_of_depthRegularizationLoss_strict`
* `Papers.arxiv_2506_16862.astiSampleLoss`
* `Papers.arxiv_2506_16862.expectedAstiLoss`
* `Papers.arxiv_2506_16862.exists_trainingAndUtility_witness`

## Source correspondence

All labels and equation numbers below refer to `neurips_2025.tex`:

* Section 5 (`\label{sec:objective}`, `\eqref{eq:depth_loss}`): `depthRegularizationLoss`,
  `depthRegularizationLoss_def`, `depthRegularizationLoss_zero`, `depthRegularizationLoss_succ`,
  `depthRegularizationLoss_nonneg`, `depthRegularizationLoss_mono`,
  `monotone_depthRegularizationLoss`, `term_le_depthRegularizationLoss`, `totalTrainingObjective`,
  `totalTrainingObjective_def`, `totalTrainingObjective_zero`, `le_totalTrainingObjective`,
  `totalTrainingObjective_mono`, `sq_expected_norm_residual_le_expected_sq`,
  `expected_norm_residual_le_of_depthRegularizationLoss`,
  `negative_expected_utility_drift_of_depthRegularizationLoss`,
  `negative_expected_utility_drift_of_depthRegularizationLoss_of_lipschitzWith`,
  `polyDepthWeight`, `polyDepthWeight_def`, `polyDepthWeight_pos`, `polyDepthWeight_nonneg`,
  `strictMono_polyDepthWeight`, `quadDepthWeight`, `quadDepthWeight_def`,
  `quadDepthWeight_nonneg`, `strictMono_quadDepthWeight`, `quadDepthWeight_le_one`.
* Section 6.1: `crossEntropyLoss`, `crossEntropyLoss_def`,
  `clfUtility`, `clfUtility_def`, `clfUtility_eq_log_softmaxProb`,
  `crossEntropyLoss_eq_log_sum_exp_sub`, `crossEntropyLoss_nonneg`, `clfUtility_nonpos`,
  `lipschitzWith_crossEntropyLoss`, `lipschitzWith_clfUtility`,
  `hasCompactLipschitzTrajectory_clfUtility`, `exists_isBoundedUtility_clfUtility_on_compact`.
* Section 6.2: `infoUtility`, `infoUtility_def`, `infoUtility_nonneg`,
  `mutualInfoRV_resnetState_succ_le`, `infoUtility_succ_le`, `infoUtility_succ_sub_nonpos`,
  `infoUtility_succ_sub_lt_cost`.
* Section 6.3: `expected_utility_drift_le_of_depthRegularizationLoss`,
  `expected_utility_drift_le_of_depthRegularizationLoss_of_lipschitzWith`,
  `negative_expected_utility_drift_of_depthRegularizationLoss_strict`,
  `negative_expected_utility_drift_of_depthRegularizationLoss_strict_of_lipschitzWith`.
* Section 9.2.1 (`\eqref{eq:asti_loss}`): `softmaxProb`, `softmaxProb_def`, `softmaxVec`,
  `softmaxVec_def`, `softmaxVec_apply`, `softmaxProb_pos`, `softmaxProb_nonneg`,
  `sum_softmaxProb_eq_one`, `softmaxProb_le_one`, `norm_softmaxVec_le_one`,
  `lipschitzWith_softmaxVec`, `softmaxConfidence`, `softmaxConfidence_def`,
  `softmaxProb_le_softmaxConfidence`, `softmaxConfidence_le_one`, `one_div_le_softmaxConfidence`,
  `confidenceUtility`, `confidenceUtility_def`, `isBoundedUtility_confidenceUtility`,
  `lipschitzWith_softmaxConfidence`, `lipschitzWith_confidenceUtility`,
  `hasCompactLipschitzTrajectory_confidenceUtility`, `astiSampleLoss`, `astiSampleLoss_def`,
  `astiSampleLoss_nonneg`, `intermediateSupervisionLoss`, `intermediateSupervisionLoss_def`,
  `expectedAstiLoss`, `expectedAstiLoss_def`, `expectedAstiLoss_eq`,
  `expectedAstiLoss_eq_totalTrainingObjective`, `expectedAstiLoss_crossEntropy_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped MeasureTheory NNReal ENNReal ProbabilityTheory

namespace Papers.arxiv_2506_16862

/-! ### Section 5: Depth regularization objective and Jensen's inequality -/

section DepthRegularizationObjective

/-- Auxiliary depth-regularization loss
`L_depth = ∑ l ∈ range L, w l * E[‖f_l(h_l)‖^2]` encouraging residual blocks to have small
expected squared norm on deeper layers. -/
noncomputable def depthRegularizationLoss {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (w : ℕ → ℝ) (h₀ : Ω → E) (f : ℕ → E → E)
    (P : Measure Ω) (L : ℕ) : ℝ :=
  ∑ l ∈ Finset.range L, w l * ∫ x, ‖f l (resnetState h₀ f l x)‖ ^ 2 ∂P

/-- Definitional unfolding of `depthRegularizationLoss`. -/
theorem depthRegularizationLoss_def {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (w : ℕ → ℝ) (h₀ : Ω → E) (f : ℕ → E → E)
    (P : Measure Ω) (L : ℕ) :
    depthRegularizationLoss w h₀ f P L =
      ∑ l ∈ Finset.range L, w l * ∫ x, ‖f l (resnetState h₀ f l x)‖ ^ 2 ∂P :=
  rfl

/-- At horizon `L = 0`, `depthRegularizationLoss` vanishes. -/
@[simp, grind =]
theorem depthRegularizationLoss_zero {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (w : ℕ → ℝ) (h₀ : Ω → E) (f : ℕ → E → E) (P : Measure Ω) :
    depthRegularizationLoss w h₀ f P 0 = 0 := by
  simp [depthRegularizationLoss]

/-- One-step recursion for `depthRegularizationLoss` when incrementing the horizon `L`. -/
theorem depthRegularizationLoss_succ {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (w : ℕ → ℝ) (h₀ : Ω → E) (f : ℕ → E → E)
    (P : Measure Ω) (L : ℕ) :
    depthRegularizationLoss w h₀ f P (L + 1) =
      depthRegularizationLoss w h₀ f P L + w L * ∫ x, ‖f L (resnetState h₀ f L x)‖ ^ 2 ∂P := by
  simp [depthRegularizationLoss, Finset.sum_range_succ]

/-- `depthRegularizationLoss` is nonnegative whenever all layer weights `w l` (`l < L`) are
nonnegative. -/
theorem depthRegularizationLoss_nonneg {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {w : ℕ → ℝ} (h₀ : Ω → E) (f : ℕ → E → E)
    (P : Measure Ω) {L : ℕ} (hw : ∀ l < L, 0 ≤ w l) :
    0 ≤ depthRegularizationLoss w h₀ f P L := by
  refine Finset.sum_nonneg fun l hl ↦ ?_
  exact mul_nonneg (hw l (Finset.mem_range.mp hl)) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- `depthRegularizationLoss` is monotone in the horizon `L` when layer weights are nonnegative. -/
theorem depthRegularizationLoss_mono {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {w : ℕ → ℝ} (h₀ : Ω → E) (f : ℕ → E → E)
    (P : Measure Ω) {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) (hw : ∀ l < L₂, 0 ≤ w l) :
    depthRegularizationLoss w h₀ f P L₁ ≤ depthRegularizationLoss w h₀ f P L₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun l ↦ w l * ∫ x, ‖f l (resnetState h₀ f l x)‖ ^ 2 ∂P)
    (Finset.range_mono hL)
    (fun l hl _ ↦ mul_nonneg (hw l (Finset.mem_range.mp hl)) (integral_nonneg fun _ ↦ sq_nonneg _))

/-- `depthRegularizationLoss` is a monotone function of the horizon `L` when `∀ l, 0 ≤ w l`. -/
theorem monotone_depthRegularizationLoss {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {w : ℕ → ℝ} (h₀ : Ω → E) (f : ℕ → E → E)
    (P : Measure Ω) (hw : ∀ l, 0 ≤ w l) :
    Monotone (depthRegularizationLoss w h₀ f P) :=
  fun _ _ hL ↦ depthRegularizationLoss_mono h₀ f P hL (fun l _ ↦ hw l)

/-- Each weighted layer term `w l * E[‖f_l(h_l)‖^2]` (`l < L`) is bounded above by
`depthRegularizationLoss w h₀ f P L` when all weights `w k` (`k < L`) are nonnegative. -/
theorem term_le_depthRegularizationLoss {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {w : ℕ → ℝ} (h₀ : Ω → E) (f : ℕ → E → E)
    (P : Measure Ω) {L l : ℕ} (hw : ∀ k < L, 0 ≤ w k) (hl : l < L) :
    w l * ∫ x, ‖f l (resnetState h₀ f l x)‖ ^ 2 ∂P ≤ depthRegularizationLoss w h₀ f P L :=
  Finset.single_le_sum
    (f := fun k ↦ w k * ∫ x, ‖f k (resnetState h₀ f k x)‖ ^ 2 ∂P)
    (fun k hk ↦ mul_nonneg (hw k (Finset.mem_range.mp hk)) (integral_nonneg fun _ ↦ sq_nonneg _))
    (Finset.mem_range.mpr hl)

/-- Full regularized training objective `L = L_task + λ * L_depth`. -/
noncomputable def totalTrainingObjective {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (lTask lam : ℝ) (w : ℕ → ℝ) (h₀ : Ω → E)
    (f : ℕ → E → E) (P : Measure Ω) (L : ℕ) : ℝ :=
  lTask + lam * depthRegularizationLoss w h₀ f P L

/-- Definitional unfolding of `totalTrainingObjective`. -/
theorem totalTrainingObjective_def {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (lTask lam : ℝ) (w : ℕ → ℝ) (h₀ : Ω → E)
    (f : ℕ → E → E) (P : Measure Ω) (L : ℕ) :
    totalTrainingObjective lTask lam w h₀ f P L =
      lTask + lam * depthRegularizationLoss w h₀ f P L :=
  rfl

/-- At horizon `L = 0`, `totalTrainingObjective` reduces to `lTask`. -/
@[simp, grind =]
theorem totalTrainingObjective_zero {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (lTask lam : ℝ) (w : ℕ → ℝ) (h₀ : Ω → E)
    (f : ℕ → E → E) (P : Measure Ω) :
    totalTrainingObjective lTask lam w h₀ f P 0 = lTask := by
  simp [totalTrainingObjective]

/-- When `0 ≤ lam` and `∀ l < L, 0 ≤ w l`, `totalTrainingObjective` is at least `lTask`. -/
theorem le_totalTrainingObjective {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (lTask : ℝ) {lam : ℝ} {w : ℕ → ℝ} (h₀ : Ω → E)
    (f : ℕ → E → E) (P : Measure Ω) {L : ℕ} (hlam : 0 ≤ lam) (hw : ∀ l < L, 0 ≤ w l) :
    lTask ≤ totalTrainingObjective lTask lam w h₀ f P L := by
  rw [totalTrainingObjective_def]
  exact le_add_of_nonneg_right (mul_nonneg hlam (depthRegularizationLoss_nonneg h₀ f P hw))

/-- `totalTrainingObjective` is monotone in the horizon `L` when `0 ≤ lam` and layer weights
are nonnegative. -/
theorem totalTrainingObjective_mono {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (lTask : ℝ) {lam : ℝ} {w : ℕ → ℝ} (h₀ : Ω → E)
    (f : ℕ → E → E) (P : Measure Ω) {L₁ L₂ : ℕ} (hlam : 0 ≤ lam) (hL : L₁ ≤ L₂)
    (hw : ∀ l < L₂, 0 ≤ w l) :
    totalTrainingObjective lTask lam w h₀ f P L₁ ≤
      totalTrainingObjective lTask lam w h₀ f P L₂ := by
  rw [totalTrainingObjective_def, totalTrainingObjective_def]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left (depthRegularizationLoss_mono h₀ f P hL hw) hlam) lTask

/-- Jensen's inequality for the residual norm: `(E[‖f_l(h_l)‖])^2 ≤ E[‖f_l(h_l)‖^2]` on a
probability space `(Ω, P)`. -/
theorem sq_expected_norm_residual_le_expected_sq {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E]
    (h₀ : Ω → E) (f : ℕ → E → E) (l : ℕ)
    (hint : Integrable (fun x ↦ ‖f l (resnetState h₀ f l x)‖) P)
    (hint_sq : Integrable (fun x ↦ ‖f l (resnetState h₀ f l x)‖ ^ 2) P) :
    (∫ x, ‖f l (resnetState h₀ f l x)‖ ∂P) ^ 2 ≤
      ∫ x, ‖f l (resnetState h₀ f l x)‖ ^ 2 ∂P := by
  let φ : Ω → ℝ := fun x ↦ ‖f l (resnetState h₀ f l x)‖
  let m : ℝ := ∫ x, φ x ∂P
  have hnonneg : 0 ≤ ∫ x, (φ x ^ 2 - 2 * m * φ x + m ^ 2) ∂P := by
    refine integral_nonneg fun x ↦ ?_
    change (0 : ℝ) ≤ φ x ^ 2 - 2 * m * φ x + m ^ 2
    have hsq : (0 : ℝ) ≤ (φ x - m) ^ 2 := sq_nonneg _
    linarith
  have hint_sub : Integrable (fun x ↦ φ x ^ 2 - 2 * m * φ x) P :=
    hint_sq.sub (hint.const_mul (2 * m))
  have hid :
      ∫ x, (φ x ^ 2 - 2 * m * φ x + m ^ 2) ∂P =
        (∫ x, φ x ^ 2 ∂P) - 2 * m * m + m ^ 2 := by
    rw [integral_add hint_sub (integrable_const (m ^ 2)),
      integral_sub hint_sq (hint.const_mul (2 * m)), integral_const_mul, integral_const,
      smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  change m ^ 2 ≤ ∫ x, φ x ^ 2 ∂P
  linarith

/-- Upper bound on the expected residual norm `E[‖f_l(h_l)‖]` at layer `l < L` in terms of
`depthRegularizationLoss w h₀ f P L` and positive weight `w l`. -/
theorem expected_norm_residual_le_of_depthRegularizationLoss {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E]
    {w : ℕ → ℝ} {h₀ : Ω → E} {f : ℕ → E → E} {L l : ℕ}
    (hw : ∀ k < L, 0 ≤ w k) (hl : l < L) (hwl : 0 < w l)
    (hint : Integrable (fun x ↦ ‖f l (resnetState h₀ f l x)‖) P)
    (hint_sq : Integrable (fun x ↦ ‖f l (resnetState h₀ f l x)‖ ^ 2) P) :
    ∫ x, ‖f l (resnetState h₀ f l x)‖ ∂P ≤
      Real.sqrt (depthRegularizationLoss w h₀ f P L / w l) := by
  refine Real.le_sqrt_of_sq_le ?_
  refine (sq_expected_norm_residual_le_expected_sq P h₀ f l hint hint_sq).trans ?_
  rw [le_div_iff₀ hwl, mul_comm]
  exact term_le_depthRegularizationLoss h₀ f P hw hl

/-- Connecting `depthRegularizationLoss` directly to negative expected utility drift under
Assumption A2 (`HasCompactLipschitzTrajectory`): if `0 ≤ δ`, weights are nonnegative below `L`,
`0 < w l` and `L_depth ≤ w l * δ^2` for `l ∈ [L₀, L)`, and `K_g * δ < c`, then
`E[g(h_{l+1}) - g(h_l)] < c` for all `l ∈ [L₀, L)`. -/
theorem negative_expected_utility_drift_of_depthRegularizationLoss {Ω E : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {w : ℕ → ℝ} {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {K : Set E} {Kg : NNReal}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg) (L₀ L : ℕ) {δ c : ℝ}
    (hw_nonneg : ∀ k < L, 0 ≤ w k) (hδ : 0 ≤ δ)
    (hw_bound : ∀ l ∈ Set.Ico L₀ L,
      0 < w l ∧ depthRegularizationLoss w h₀ f P L ≤ w l * δ ^ 2)
    (hc : (Kg : ℝ) * δ < c) :
    ∀ l ∈ Set.Ico L₀ L,
      ∫ x, (g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) ∂P < c := by
  intro l hl
  obtain ⟨hwl, hloss⟩ := hw_bound l hl
  have hl_lt : l < L := (Set.mem_Ico.mp hl).2
  have hres_le : ∫ x, ‖f l (resnetState h₀ f l x)‖ ∂P ≤ δ := by
    have hsqrt := expected_norm_residual_le_of_depthRegularizationLoss P hw_nonneg hl_lt hwl
      (integrable_norm_residual_of_hasCompactLipschitzTrajectory P hh₀ hf hA2 l)
      (integrable_norm_sq_residual_of_hasCompactLipschitzTrajectory P hh₀ hf hA2 l)
    have hdiv : depthRegularizationLoss w h₀ f P L / w l ≤ δ ^ 2 :=
      (div_le_iff₀ hwl).mpr (hloss.trans_eq (mul_comm _ _))
    exact hsqrt.trans ((Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq hδ))
  calc
    ∫ x, (g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) ∂P
      ≤ (Kg : ℝ) * ∫ x, ‖f l (resnetState h₀ f l x)‖ ∂P :=
        expected_utility_drift_le_mul_residual_norm P hh₀ hf hA2 l
    _ ≤ (Kg : ℝ) * δ := mul_le_mul_of_nonneg_left hres_le Kg.coe_nonneg
    _ < c := hc

/-- Global-Lipschitz version connecting `depthRegularizationLoss` directly to negative expected
utility drift (`negative_expected_utility_drift_of_lipschitzWith`). -/
theorem negative_expected_utility_drift_of_depthRegularizationLoss_of_lipschitzWith {Ω E : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {w : ℕ → ℝ} {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {Kg : NNReal}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (hg_lip : LipschitzWith Kg g)
    (L₀ L : ℕ) {δ c : ℝ} (hw_nonneg : ∀ k < L, 0 ≤ w k) (hδ : 0 ≤ δ)
    (hint_res : ∀ l ∈ Set.Ico L₀ L, Integrable (fun x ↦ ‖f l (resnetState h₀ f l x)‖) P)
    (hint_sq : ∀ l ∈ Set.Ico L₀ L, Integrable (fun x ↦ ‖f l (resnetState h₀ f l x)‖ ^ 2) P)
    (hw_bound : ∀ l ∈ Set.Ico L₀ L,
      0 < w l ∧ depthRegularizationLoss w h₀ f P L ≤ w l * δ ^ 2)
    (hc : (Kg : ℝ) * δ < c) :
    ∀ l ∈ Set.Ico L₀ L,
      ∫ x, (g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) ∂P < c := by
  intro l hl
  obtain ⟨hwl, hloss⟩ := hw_bound l hl
  have hl_lt : l < L := (Set.mem_Ico.mp hl).2
  have hres_le : ∫ x, ‖f l (resnetState h₀ f l x)‖ ∂P ≤ δ := by
    have hsqrt := expected_norm_residual_le_of_depthRegularizationLoss P hw_nonneg hl_lt hwl
      (hint_res l hl) (hint_sq l hl)
    have hdiv : depthRegularizationLoss w h₀ f P L / w l ≤ δ ^ 2 :=
      (div_le_iff₀ hwl).mpr (hloss.trans_eq (mul_comm _ _))
    exact hsqrt.trans ((Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq hδ))
  calc
    ∫ x, (g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) ∂P
      ≤ (Kg : ℝ) * ∫ x, ‖f l (resnetState h₀ f l x)‖ ∂P :=
        expected_utility_drift_le_mul_residual_norm_of_lipschitzWith
          P hh₀ hf hg_lip l (hint_res l hl)
    _ ≤ (Kg : ℝ) * δ := mul_le_mul_of_nonneg_left hres_le Kg.coe_nonneg
    _ < c := hc

/-- Polynomial depth weight schedule `w_l = (l + 1)^α` from Section 5.1. -/
noncomputable def polyDepthWeight (α : ℝ) (l : ℕ) : ℝ :=
  (l + 1 : ℝ) ^ α

/-- Definitional unfolding of `polyDepthWeight`. -/
theorem polyDepthWeight_def (α : ℝ) (l : ℕ) :
    polyDepthWeight α l = (l + 1 : ℝ) ^ α :=
  rfl

/-- `polyDepthWeight α l` is strictly positive for every exponent `α : ℝ` and layer `l : ℕ`. -/
theorem polyDepthWeight_pos (α : ℝ) (l : ℕ) : 0 < polyDepthWeight α l :=
  Real.rpow_pos_of_pos (by positivity) α

/-- `polyDepthWeight α l` is nonnegative for every exponent `α : ℝ` and layer `l : ℕ`. -/
theorem polyDepthWeight_nonneg (α : ℝ) (l : ℕ) : 0 ≤ polyDepthWeight α l :=
  (polyDepthWeight_pos α l).le

/-- `polyDepthWeight α` is strictly monotone increasing in layer index `l` whenever `0 < α`. -/
theorem strictMono_polyDepthWeight {α : ℝ} (hα : 0 < α) :
    StrictMono (polyDepthWeight α) := by
  intro m n hmn
  refine Real.rpow_lt_rpow (by positivity) ?_ hα
  exact_mod_cast Nat.succ_lt_succ hmn

/-- Quadratic depth weight schedule `w_l = (l / L)^2` from Section 10.1.2. -/
noncomputable def quadDepthWeight (L l : ℕ) : ℝ :=
  ((l : ℝ) / (L : ℝ)) ^ 2

/-- Definitional unfolding of `quadDepthWeight`. -/
theorem quadDepthWeight_def (L l : ℕ) :
    quadDepthWeight L l = ((l : ℝ) / (L : ℝ)) ^ 2 :=
  rfl

/-- `quadDepthWeight L l` is nonnegative for all `L, l : ℕ`. -/
theorem quadDepthWeight_nonneg (L l : ℕ) : 0 ≤ quadDepthWeight L l :=
  sq_nonneg _

/-- `quadDepthWeight L` is strictly monotone increasing in layer index `l` whenever `0 < L`. -/
theorem strictMono_quadDepthWeight {L : ℕ} (hL : 0 < L) :
    StrictMono (quadDepthWeight L) := by
  intro m n hmn
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hdiv_nonneg : 0 ≤ (m : ℝ) / (L : ℝ) := div_nonneg (Nat.cast_nonneg m) hL_pos.le
  have hdiv_lt : (m : ℝ) / (L : ℝ) < (n : ℝ) / (L : ℝ) :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hmn) hL_pos
  exact pow_lt_pow_left₀ hdiv_lt hdiv_nonneg (by norm_num)

/-- For `l ≤ L`, `quadDepthWeight L l ≤ 1`. -/
theorem quadDepthWeight_le_one {L l : ℕ} (hl : l ≤ L) :
    quadDepthWeight L l ≤ 1 := by
  rw [quadDepthWeight_def]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hdiv_nonneg : 0 ≤ (l : ℝ) / (L : ℝ) := div_nonneg (Nat.cast_nonneg l) hL_pos.le
    have hdiv_le : (l : ℝ) / (L : ℝ) ≤ 1 :=
      (div_le_one hL_pos).mpr (Nat.cast_le.mpr hl)
    nlinarith

end DepthRegularizationObjective

/-! ### Section 6 & Section 9.2.1: Softmax and concrete utility instantiations -/

section SoftmaxAndConfidenceUtility

/-- Softmax probability `exp(z_k) / ∑_j exp(z_j)` of class `k : Fin K` for logit vector
`z : EuclideanSpace ℝ (Fin K)`. -/
noncomputable def softmaxProb {K : ℕ} (z : EuclideanSpace ℝ (Fin K)) (k : Fin K) : ℝ :=
  Real.exp (z k) / ∑ j : Fin K, Real.exp (z j)

/-- Definitional unfolding of `softmaxProb`. -/
theorem softmaxProb_def {K : ℕ} (z : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    softmaxProb z k = Real.exp (z k) / ∑ j : Fin K, Real.exp (z j) :=
  rfl

/-- Softmax probability vector `softmax(z) ∈ EuclideanSpace ℝ (Fin K)`. -/
noncomputable def softmaxVec {K : ℕ} (z : EuclideanSpace ℝ (Fin K)) :
    EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun k ↦ softmaxProb z k)

/-- Definitional unfolding of `softmaxVec`. -/
theorem softmaxVec_def {K : ℕ} (z : EuclideanSpace ℝ (Fin K)) :
    softmaxVec z = WithLp.toLp 2 (fun k ↦ softmaxProb z k) :=
  rfl

/-- Coordinate evaluation of `softmaxVec z` at class `k : Fin K`. -/
@[simp, grind =]
theorem softmaxVec_apply {K : ℕ} (z : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    softmaxVec z k = softmaxProb z k :=
  rfl

private lemma sum_exp_pos {K : ℕ} [NeZero K] (z : EuclideanSpace ℝ (Fin K)) :
    0 < ∑ j : Fin K, Real.exp (z j) :=
  Finset.sum_pos (fun j _ ↦ Real.exp_pos (z j)) Finset.univ_nonempty

/-- Every softmax probability `softmaxProb z k` is strictly positive when `NeZero K`. -/
theorem softmaxProb_pos {K : ℕ} [NeZero K] (z : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    0 < softmaxProb z k :=
  div_pos (Real.exp_pos (z k)) (sum_exp_pos z)

/-- Every softmax probability `softmaxProb z k` is nonnegative. -/
theorem softmaxProb_nonneg {K : ℕ} (z : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    0 ≤ softmaxProb z k :=
  div_nonneg (Real.exp_nonneg (z k)) (Finset.sum_nonneg fun j _ ↦ Real.exp_nonneg (z j))

/-- The softmax probabilities over `Fin K` sum to `1` when `NeZero K`. -/
theorem sum_softmaxProb_eq_one {K : ℕ} [NeZero K] (z : EuclideanSpace ℝ (Fin K)) :
    ∑ k : Fin K, softmaxProb z k = 1 := by
  simp only [softmaxProb_def, ← Finset.sum_div]
  exact div_self (sum_exp_pos z).ne'

/-- Every softmax probability `softmaxProb z k` is at most `1`. -/
theorem softmaxProb_le_one {K : ℕ} (z : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    softmaxProb z k ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Finset.sum_nonneg fun j _ ↦ Real.exp_nonneg (z j))
  exact Finset.single_le_sum (fun j _ ↦ Real.exp_nonneg (z j)) (Finset.mem_univ k)

/-- The Euclidean norm of `softmaxVec z` is at most `1`. -/
theorem norm_softmaxVec_le_one {K : ℕ} [NeZero K] (z : EuclideanSpace ℝ (Fin K)) :
    ‖softmaxVec z‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg (softmaxVec z)), PiLp.norm_sq_eq_of_L2]
  calc
    ∑ k : Fin K, ‖softmaxVec z k‖ ^ 2
      = ∑ k : Fin K, softmaxProb z k ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [softmaxVec_apply, Real.norm_of_nonneg (softmaxProb_nonneg z k)]
    _ ≤ ∑ k : Fin K, softmaxProb z k := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        nlinarith [softmaxProb_nonneg z k, softmaxProb_le_one z k]
    _ = 1 := sum_softmaxProb_eq_one z

private lemma sum_sq_softmax_deriv_le {K : ℕ}
    (p : Fin K → ℝ) (hp_nonneg : ∀ k, 0 ≤ p k) (hp_le_one : ∀ k, p k ≤ 1)
    (hp_sum : ∑ k : Fin K, p k = 1) (v : EuclideanSpace ℝ (Fin K)) :
    ∑ k : Fin K, (p k * (v k - ∑ j : Fin K, p j * v j)) ^ 2 ≤ ‖v‖ ^ 2 := by
  let μ : ℝ := ∑ j : Fin K, p j * v j
  have h1 : ∑ k : Fin K, (p k * (v k - μ)) ^ 2 ≤ ∑ k : Fin K, p k * (v k - μ) ^ 2 := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hp_sq : p k ^ 2 ≤ p k := by nlinarith [hp_nonneg k, hp_le_one k]
    calc
      (p k * (v k - μ)) ^ 2 = p k ^ 2 * (v k - μ) ^ 2 := by ring
      _ ≤ p k * (v k - μ) ^ 2 := mul_le_mul_of_nonneg_right hp_sq (sq_nonneg _)
  have h2 : ∑ k : Fin K, p k * (v k - μ) ^ 2 = (∑ k : Fin K, p k * v k ^ 2) - μ ^ 2 := by
    have hexpand : ∀ k : Fin K,
        p k * (v k - μ) ^ 2 = p k * v k ^ 2 - 2 * μ * (p k * v k) + μ ^ 2 * p k := fun k ↦ by
      ring
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum]
    change (∑ k : Fin K, p k * v k ^ 2) - 2 * μ * μ + μ ^ 2 * 1 = _
    ring
  have h3 : (∑ k : Fin K, p k * v k ^ 2) - μ ^ 2 ≤ ∑ k : Fin K, p k * v k ^ 2 :=
    sub_le_self _ (sq_nonneg μ)
  have h4 : ∑ k : Fin K, p k * v k ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg (v k)) (hp_le_one k)
  exact h1.trans (h2.le.trans (h3.trans h4))

private lemma hasFDerivAt_logSumExp {K : ℕ} [NeZero K] (z : EuclideanSpace ℝ (Fin K)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin K) ↦ Real.log (∑ j : Fin K, Real.exp (w j)))
      (∑ j : Fin K, (softmaxProb z j) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin K ↦ ℝ) j) z := by
  have hsum : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin K) ↦ ∑ j : Fin K, Real.exp (w j))
      (∑ j : Fin K, (Real.exp (z j)) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin K ↦ ℝ) j) z :=
    HasFDerivAt.fun_sum fun j _ ↦
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin K ↦ ℝ) j).hasFDerivAt.exp
  convert hsum.log (sum_exp_pos z).ne' using 1
  ext v
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    PiLp.proj_apply, smul_eq_mul, softmaxProb_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma hasFDerivAt_softmaxProb {K : ℕ} [NeZero K]
    (z : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin K) ↦ softmaxProb w k)
      ((softmaxProb z k) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin K ↦ ℝ) k -
        (softmaxProb z k) •
          ∑ j : Fin K, (softmaxProb z j) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin K ↦ ℝ) j) z := by
  have heq : (fun w : EuclideanSpace ℝ (Fin K) ↦ softmaxProb w k) =
      fun w ↦ Real.exp ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin K ↦ ℝ) k) w -
        Real.log (∑ j : Fin K, Real.exp (w j))) := by
    ext w
    rw [PiLp.proj_apply, Real.exp_sub, Real.exp_log (sum_exp_pos w), softmaxProb_def]
  rw [heq]
  have hsub := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin K ↦ ℝ) k).hasFDerivAt).fun_sub
    (hasFDerivAt_logSumExp z)
  convert hsub.exp using 1
  have hexp_eq :
      Real.exp ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin K ↦ ℝ) k) z -
        Real.log (∑ j : Fin K, Real.exp (z j))) = softmaxProb z k := by
    rw [PiLp.proj_apply, Real.exp_sub, Real.exp_log (sum_exp_pos z), softmaxProb_def]
  rw [hexp_eq, smul_sub]

/-- The softmax map `softmaxVec : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)` is
globally `1`-Lipschitz. -/
theorem lipschitzWith_softmaxVec {K : ℕ} [NeZero K] :
    LipschitzWith 1 (softmaxVec (K := K)) := by
  let E := EuclideanSpace ℝ (Fin K)
  let e : (Fin K → ℝ) →L[ℝ] E :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin K ↦ ℝ)).symm.toContinuousLinearMap
  let D : E → (E →L[ℝ] E) := fun z ↦
    e.comp (ContinuousLinearMap.pi fun k ↦
      (softmaxProb z k) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin K ↦ ℝ) k -
        (softmaxProb z k) •
          ∑ j : Fin K, (softmaxProb z j) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin K ↦ ℝ) j)
  have hderiv : ∀ z : E, HasFDerivAt softmaxVec (D z) z := by
    intro z
    have hpi : HasFDerivAt (fun w : E ↦ fun k : Fin K ↦ softmaxProb w k)
        (ContinuousLinearMap.pi fun k ↦
          (softmaxProb z k) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin K ↦ ℝ) k -
            (softmaxProb z k) •
              ∑ j : Fin K, (softmaxProb z j) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin K ↦ ℝ) j) z :=
      hasFDerivAt_pi.mpr fun k ↦ hasFDerivAt_softmaxProb z k
    exact e.hasFDerivAt.comp z hpi
  have hdiff : Differentiable ℝ (softmaxVec (K := K)) := fun z ↦ ⟨D z, hderiv z⟩
  refine lipschitzWith_of_nnNorm_fderiv_le hdiff fun z ↦ ?_
  rw [(hderiv z).fderiv]
  refine ContinuousLinearMap.opNNNorm_le_bound _ 1 fun v ↦ ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm, NNReal.coe_one, one_mul]
  suffices hsq : ‖(D z) v‖ ^ 2 ≤ ‖v‖ ^ 2 by
    nlinarith [norm_nonneg ((D z) v), norm_nonneg v]
  rw [PiLp.norm_sq_eq_of_L2]
  have hcoord : ∀ k : Fin K,
      ‖(D z v) k‖ ^ 2 = (softmaxProb z k * (v k - ∑ j : Fin K, softmaxProb z j * v j)) ^ 2 := by
    intro k
    have hval : (D z v) k =
        softmaxProb z k * (v k - ∑ j : Fin K, softmaxProb z j * v j) := by
      simp only [D, e, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply,
        FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_sum, Pi.sub_apply, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul]
      change softmaxProb z k * v k - softmaxProb z k * ∑ j, softmaxProb z j * v j = _
      ring
    rw [hval, Real.norm_eq_abs, sq_abs]
  simp_rw [hcoord]
  exact sum_sq_softmax_deriv_le (softmaxProb z) (softmaxProb_nonneg z)
    (softmaxProb_le_one z) (sum_softmaxProb_eq_one z) v

/-- Maximum softmax prediction confidence `max_k softmax(z)_k` on logits
`z : EuclideanSpace ℝ (Fin K)`. -/
noncomputable def softmaxConfidence {K : ℕ} [NeZero K] (z : EuclideanSpace ℝ (Fin K)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (softmaxProb z)

/-- Definitional unfolding of `softmaxConfidence`. -/
theorem softmaxConfidence_def {K : ℕ} [NeZero K] (z : EuclideanSpace ℝ (Fin K)) :
    softmaxConfidence z = Finset.univ.sup' Finset.univ_nonempty (softmaxProb z) :=
  rfl

/-- Every class probability `softmaxProb z k` is bounded above by `softmaxConfidence z`. -/
theorem softmaxProb_le_softmaxConfidence {K : ℕ} [NeZero K]
    (z : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    softmaxProb z k ≤ softmaxConfidence z :=
  Finset.le_sup' (softmaxProb z) (Finset.mem_univ k)

/-- `softmaxConfidence z` is bounded above by `1`. -/
theorem softmaxConfidence_le_one {K : ℕ} [NeZero K] (z : EuclideanSpace ℝ (Fin K)) :
    softmaxConfidence z ≤ 1 :=
  Finset.sup'_le Finset.univ_nonempty (softmaxProb z) fun k _ ↦ softmaxProb_le_one z k

/-- `softmaxConfidence z` is bounded below by `1 / K`. -/
theorem one_div_le_softmaxConfidence {K : ℕ} [NeZero K] (z : EuclideanSpace ℝ (Fin K)) :
    1 / (K : ℝ) ≤ softmaxConfidence z := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  refine (div_le_iff₀' hK_pos).mpr ?_
  calc
    (1 : ℝ) = ∑ k : Fin K, softmaxProb z k := (sum_softmaxProb_eq_one z).symm
    _ ≤ ∑ _k : Fin K, softmaxConfidence z :=
      Finset.sum_le_sum fun k _ ↦ softmaxProb_le_softmaxConfidence z k
    _ = (K : ℝ) * softmaxConfidence z := by simp

/-- Prediction-confidence utility function `g(h) = max(softmax(head(h)))` from Section 9.2.1. -/
noncomputable def confidenceUtility {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} [NeZero K] (head : E →L[ℝ] EuclideanSpace ℝ (Fin K)) (h : E) : ℝ :=
  softmaxConfidence (head h)

/-- Definitional unfolding of `confidenceUtility`. -/
theorem confidenceUtility_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} [NeZero K] (head : E →L[ℝ] EuclideanSpace ℝ (Fin K)) (h : E) :
    confidenceUtility head h = softmaxConfidence (head h) :=
  rfl

/-- `confidenceUtility head` satisfies Assumption A1 (`IsBoundedUtility`) with bounds
`gMin = 1 / K` and `gMax = 1`. -/
theorem isBoundedUtility_confidenceUtility {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ℕ} [NeZero K] (head : E →L[ℝ] EuclideanSpace ℝ (Fin K)) :
    IsBoundedUtility (confidenceUtility head) (1 / (K : ℝ)) 1 := fun h ↦
  ⟨one_div_le_softmaxConfidence (head h), softmaxConfidence_le_one (head h)⟩

private lemma softmaxConfidence_sub_le {K : ℕ} [NeZero K]
    (z₁ z₂ : EuclideanSpace ℝ (Fin K)) :
    softmaxConfidence z₁ - softmaxConfidence z₂ ≤ ‖z₁ - z₂‖ := by
  rw [sub_le_iff_le_add]
  refine Finset.sup'_le Finset.univ_nonempty (softmaxProb z₁) fun k _ ↦ ?_
  have hcoord : softmaxProb z₁ k - softmaxProb z₂ k ≤ ‖z₁ - z₂‖ := by
    have habs : |softmaxProb z₁ k - softmaxProb z₂ k| ≤ ‖z₁ - z₂‖ := by
      have h1 : |softmaxProb z₁ k - softmaxProb z₂ k| = ‖(softmaxVec z₁ - softmaxVec z₂) k‖ := by
        simp [Real.norm_eq_abs]
      have h2 : ‖(softmaxVec z₁ - softmaxVec z₂) k‖ ≤ ‖softmaxVec z₁ - softmaxVec z₂‖ :=
        PiLp.norm_apply_le _ k
      have h3 : ‖softmaxVec z₁ - softmaxVec z₂‖ ≤ ‖z₁ - z₂‖ := by
        simpa [dist_eq_norm] using (lipschitzWith_softmaxVec (K := K)).dist_le_mul z₁ z₂
      exact h1.trans_le (h2.trans h3)
    exact (le_abs_self _).trans habs
  linarith [softmaxProb_le_softmaxConfidence z₂ k]

/-- `softmaxConfidence : EuclideanSpace ℝ (Fin K) → ℝ` is globally `1`-Lipschitz. -/
theorem lipschitzWith_softmaxConfidence {K : ℕ} [NeZero K] :
    LipschitzWith 1 (softmaxConfidence (K := K)) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  refine abs_sub_le_iff.mpr ⟨softmaxConfidence_sub_le z₁ z₂, ?_⟩
  rw [norm_sub_rev]
  exact softmaxConfidence_sub_le z₂ z₁

/-- `confidenceUtility head` is globally `‖head‖₊`-Lipschitz on `E`. -/
theorem lipschitzWith_confidenceUtility {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ℕ} [NeZero K] (head : E →L[ℝ] EuclideanSpace ℝ (Fin K)) :
    LipschitzWith ‖head‖₊ (confidenceUtility head) := by
  have hcomp : confidenceUtility head = softmaxConfidence ∘ head := rfl
  rw [hcomp]
  simpa only [one_mul] using (lipschitzWith_softmaxConfidence (K := K)).comp head.lipschitzWith

/-- Under compact trajectory confinement `∀ l x, h_l(x) ∈ C`, `confidenceUtility head` satisfies
Assumption A2 (`HasCompactLipschitzTrajectory`) with Lipschitz constant `‖head‖₊`. -/
theorem hasCompactLipschitzTrajectory_confidenceUtility {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ} [NeZero K]
    (head : E →L[ℝ] EuclideanSpace ℝ (Fin K)) (h₀ : Ω → E) (f : ℕ → E → E)
    {C : Set E} (hC : IsCompact C) (htraj : ∀ l x, resnetState h₀ f l x ∈ C) :
    HasCompactLipschitzTrajectory h₀ f (confidenceUtility head) C ‖head‖₊ :=
  ⟨hC, htraj, (lipschitzWith_confidenceUtility head).lipschitzOnWith⟩

end SoftmaxAndConfidenceUtility

section TaskPerformanceUtility

/-- Cross-entropy loss `L_CE(z, y) = -log(softmax(z)_y)` for logits
`z : EuclideanSpace ℝ (Fin K)` and true class label `y : Fin K`. -/
noncomputable def crossEntropyLoss {K : ℕ} (z : EuclideanSpace ℝ (Fin K)) (y : Fin K) : ℝ :=
  -Real.log (softmaxProb z y)

/-- Definitional unfolding of `crossEntropyLoss`. -/
theorem crossEntropyLoss_def {K : ℕ} (z : EuclideanSpace ℝ (Fin K)) (y : Fin K) :
    crossEntropyLoss z y = -Real.log (softmaxProb z y) :=
  rfl

/-- Task-performance utility `g_clf(h) = -L_CE(head(h), y)` from Section 6.1. -/
noncomputable def clfUtility {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} (head : E →L[ℝ] EuclideanSpace ℝ (Fin K)) (y : Fin K) (h : E) : ℝ :=
  -crossEntropyLoss (head h) y

/-- Definitional unfolding of `clfUtility`. -/
theorem clfUtility_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} (head : E →L[ℝ] EuclideanSpace ℝ (Fin K)) (y : Fin K) (h : E) :
    clfUtility head y h = -crossEntropyLoss (head h) y :=
  rfl

/-- `clfUtility head y h` equals `Real.log (softmaxProb (head h) y)`. -/
@[simp, grind =]
theorem clfUtility_eq_log_softmaxProb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} (head : E →L[ℝ] EuclideanSpace ℝ (Fin K)) (y : Fin K) (h : E) :
    clfUtility head y h = Real.log (softmaxProb (head h) y) := by
  rw [clfUtility_def, crossEntropyLoss_def, neg_neg]

/-- Log-sum-exp identity `crossEntropyLoss z y = Real.log (∑ j, Real.exp (z j)) - z y`. -/
theorem crossEntropyLoss_eq_log_sum_exp_sub {K : ℕ}
    (z : EuclideanSpace ℝ (Fin K)) (y : Fin K) :
    crossEntropyLoss z y = Real.log (∑ j : Fin K, Real.exp (z j)) - z y := by
  have : NeZero K := ⟨Nat.ne_of_gt (Fin.pos y)⟩
  rw [crossEntropyLoss_def, softmaxProb_def,
    Real.log_div (Real.exp_pos (z y)).ne' (sum_exp_pos z).ne', Real.log_exp]
  ring

/-- `crossEntropyLoss z y` is always nonnegative. -/
theorem crossEntropyLoss_nonneg {K : ℕ} (z : EuclideanSpace ℝ (Fin K)) (y : Fin K) :
    0 ≤ crossEntropyLoss z y := by
  have : NeZero K := ⟨Nat.ne_of_gt (Fin.pos y)⟩
  rw [crossEntropyLoss_def, neg_nonneg]
  exact Real.log_nonpos (softmaxProb_pos z y).le (softmaxProb_le_one z y)

/-- `clfUtility head y h` is always nonpositive. -/
theorem clfUtility_nonpos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ}
    (head : E →L[ℝ] EuclideanSpace ℝ (Fin K)) (y : Fin K) (h : E) :
    clfUtility head y h ≤ 0 := by
  rw [clfUtility_def, neg_nonpos]
  exact crossEntropyLoss_nonneg (head h) y

/-- `fun z ↦ crossEntropyLoss z y` is globally `2`-Lipschitz on `EuclideanSpace ℝ (Fin K)`. -/
theorem lipschitzWith_crossEntropyLoss {K : ℕ} (y : Fin K) :
    LipschitzWith 2 (fun z : EuclideanSpace ℝ (Fin K) ↦ crossEntropyLoss z y) := by
  have : NeZero K := ⟨Nat.ne_of_gt (Fin.pos y)⟩
  let E := EuclideanSpace ℝ (Fin K)
  have heq : (fun z : E ↦ crossEntropyLoss z y) =
      fun z : E ↦ Real.log (∑ j : Fin K, Real.exp (z j)) - z y :=
    funext fun z ↦ crossEntropyLoss_eq_log_sum_exp_sub z y
  rw [heq]
  let D : E → (E →L[ℝ] ℝ) := fun z ↦
    (∑ j : Fin K, (softmaxProb z j) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin K ↦ ℝ) j) -
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin K ↦ ℝ) y
  have hderiv : ∀ z : E,
      HasFDerivAt (fun w : E ↦ Real.log (∑ j : Fin K, Real.exp (w j)) - w y) (D z) z :=
    fun z ↦ (hasFDerivAt_logSumExp z).fun_sub
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin K ↦ ℝ) y).hasFDerivAt
  have hdiff : Differentiable ℝ (fun z : E ↦ Real.log (∑ j : Fin K, Real.exp (z j)) - z y) :=
    fun z ↦ ⟨D z, hderiv z⟩
  refine lipschitzWith_of_nnNorm_fderiv_le hdiff fun z ↦ ?_
  rw [(hderiv z).fderiv]
  refine ContinuousLinearMap.opNNNorm_le_bound _ 2 fun v ↦ ?_
  have hval : D z v = (∑ j : Fin K, softmaxProb z j * v j) - v y := by
    simp only [D, FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_sum, Pi.sub_apply,
      Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rfl
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, hval]
  have hsum_le : |∑ j : Fin K, softmaxProb z j * v j| ≤ ‖v‖ := by
    calc
      |∑ j : Fin K, softmaxProb z j * v j|
        ≤ ∑ j : Fin K, |softmaxProb z j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin K, softmaxProb z j * |v j| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (softmaxProb_nonneg z j)]
      _ ≤ ∑ j : Fin K, softmaxProb z j * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_left
          ((Real.norm_eq_abs (v j)).symm ▸ PiLp.norm_apply_le v j)
          (softmaxProb_nonneg z j)
      _ = (∑ j : Fin K, softmaxProb z j) * ‖v‖ := (Finset.sum_mul _ _ _).symm
      _ = ‖v‖ := by rw [sum_softmaxProb_eq_one z, one_mul]
  have hvy_le : |v y| ≤ ‖v‖ := (Real.norm_eq_abs (v y)).symm ▸ PiLp.norm_apply_le v y
  calc
    |(∑ j : Fin K, softmaxProb z j * v j) - v y|
      ≤ |∑ j : Fin K, softmaxProb z j * v j| + |v y| := abs_sub _ _
    _ ≤ ‖v‖ + ‖v‖ := add_le_add hsum_le hvy_le
    _ = ((2 : ℝ≥0) : ℝ) * ‖v‖ := by norm_num; ring

/-- `clfUtility head y` is globally `(2 * ‖head‖₊)`-Lipschitz on `E`. -/
theorem lipschitzWith_clfUtility {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} (head : E →L[ℝ] EuclideanSpace ℝ (Fin K)) (y : Fin K) :
    LipschitzWith (2 * ‖head‖₊) (clfUtility head y) := by
  change LipschitzWith (2 * ‖head‖₊)
    (((-id) ∘ fun z : EuclideanSpace ℝ (Fin K) ↦ crossEntropyLoss z y) ∘ head)
  simpa only [one_mul] using
    (LipschitzWith.id.neg.comp (lipschitzWith_crossEntropyLoss y)).comp head.lipschitzWith

/-- Under compact trajectory confinement `∀ l x, h_l(x) ∈ C`, `clfUtility head y` satisfies
Assumption A2 (`HasCompactLipschitzTrajectory`) with Lipschitz constant `2 * ‖head‖₊`. -/
theorem hasCompactLipschitzTrajectory_clfUtility {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ}
    (head : E →L[ℝ] EuclideanSpace ℝ (Fin K)) (y : Fin K)
    (h₀ : Ω → E) (f : ℕ → E → E) {C : Set E}
    (hC : IsCompact C) (htraj : ∀ l x, resnetState h₀ f l x ∈ C) :
    HasCompactLipschitzTrajectory h₀ f (clfUtility head y) C (2 * ‖head‖₊) :=
  ⟨hC, htraj, (lipschitzWith_clfUtility head y).lipschitzOnWith⟩

/-- On any compact set `C ⊆ E`, `clfUtility head y` attains finite lower and upper bounds. -/
theorem exists_isBoundedUtility_clfUtility_on_compact {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ}
    (head : E →L[ℝ] EuclideanSpace ℝ (Fin K)) (y : Fin K)
    {C : Set E} (hC : IsCompact C) :
    ∃ gMin gMax : ℝ, ∀ h ∈ C, gMin ≤ clfUtility head y h ∧ clfUtility head y h ≤ gMax := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, 0, fun _ h ↦ False.elim h⟩
  · have himg : IsCompact (clfUtility head y '' C) :=
      hC.image_of_continuousOn (lipschitzWith_clfUtility head y).continuous.continuousOn
    obtain ⟨gMin, _, hgMin⟩ := himg.exists_isLeast (hne.image _)
    obtain ⟨gMax, _, hgMax⟩ := himg.exists_isGreatest (hne.image _)
    exact ⟨gMin, gMax, fun h hh ↦ ⟨hgMin ⟨h, hh, rfl⟩, hgMax ⟨h, hh, rfl⟩⟩⟩

end TaskPerformanceUtility

/-! ### Section 6.2 & Section 6.3: Information-theoretic utility and universal drift bound -/

section InformationTheoreticAndUniversalDrift

/-- Information-theoretic utility `g_info(h_l) = I(h_l; Y)` measured by the real-valued
mutual information between representation `h_l` and ground-truth label `Y` under `P`. -/
noncomputable def infoUtility {Ω E β : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace β] (h_l : Ω → E) (Y : Ω → β) (P : Measure Ω) : ℝ :=
  (InformationTheory.mutualInfoRV h_l Y P).toReal

/-- Definitional unfolding of `infoUtility`. -/
theorem infoUtility_def {Ω E β : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace β] (h_l : Ω → E) (Y : Ω → β) (P : Measure Ω) :
    infoUtility h_l Y P = (InformationTheory.mutualInfoRV h_l Y P).toReal :=
  rfl

/-- `infoUtility h_l Y P` is always nonnegative. -/
theorem infoUtility_nonneg {Ω E β : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace β] (h_l : Ω → E) (Y : Ω → β) (P : Measure Ω) :
    0 ≤ infoUtility h_l Y P :=
  ENNReal.toReal_nonneg

/-- Data processing inequality along ResNet layers: deterministic residual updates cannot
increase mutual information with the target `Y`. -/
theorem mutualInfoRV_resnetState_succ_le {Ω E β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] (P : Measure Ω) [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {h₀ : Ω → E} {f : ℕ → E → E} {Y : Ω → β}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (hY : AEMeasurable Y P) (l : ℕ) :
    InformationTheory.mutualInfoRV (resnetState h₀ f (l + 1)) Y P ≤
      InformationTheory.mutualInfoRV (resnetState h₀ f l) Y P := by
  rw [resnetState_succ_eq_comp]
  exact InformationTheory.mutualInfoRV_comp_le
    (measurable_resnetState hh₀ hf l).aemeasurable hY (measurable_id.add (hf l)) measurable_id

/-- Real-valued data processing inequality for `infoUtility` when `I(h_l; Y) < ∞`. -/
theorem infoUtility_succ_le {Ω E β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] (P : Measure Ω) [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {h₀ : Ω → E} {f : ℕ → E → E} {Y : Ω → β}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (hY : AEMeasurable Y P)
    (l : ℕ) (hfin : InformationTheory.mutualInfoRV (resnetState h₀ f l) Y P ≠ ⊤) :
    infoUtility (resnetState h₀ f (l + 1)) Y P ≤ infoUtility (resnetState h₀ f l) Y P :=
  ENNReal.toReal_mono hfin (mutualInfoRV_resnetState_succ_le P hh₀ hf hY l)

/-- One-step change in `infoUtility` is nonpositive whenever `I(h_l; Y) < ∞`. -/
theorem infoUtility_succ_sub_nonpos {Ω E β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] (P : Measure Ω) [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {h₀ : Ω → E} {f : ℕ → E → E} {Y : Ω → β}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (hY : AEMeasurable Y P)
    (l : ℕ) (hfin : InformationTheory.mutualInfoRV (resnetState h₀ f l) Y P ≠ ⊤) :
    infoUtility (resnetState h₀ f (l + 1)) Y P - infoUtility (resnetState h₀ f l) Y P ≤ 0 :=
  sub_nonpos.mpr (infoUtility_succ_le P hh₀ hf hY l hfin)

/-- For any positive layer cost `0 < c`, the one-step change in `infoUtility` is strictly less
than `c` whenever `I(h_l; Y) < ∞`. -/
theorem infoUtility_succ_sub_lt_cost {Ω E β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] (P : Measure Ω) [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {h₀ : Ω → E} {f : ℕ → E → E} {Y : Ω → β}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (hY : AEMeasurable Y P)
    (l : ℕ) (hfin : InformationTheory.mutualInfoRV (resnetState h₀ f l) Y P ≠ ⊤)
    {c : ℝ} (hc : 0 < c) :
    infoUtility (resnetState h₀ f (l + 1)) Y P - infoUtility (resnetState h₀ f l) Y P < c :=
  (infoUtility_succ_sub_nonpos P hh₀ hf hY l hfin).trans_lt hc

/-- Universal regularizer drift bound (Section 6.3) under Assumption A2: for any `Kg`-Lipschitz
utility `g` on compact `K`, the expected one-step utility gain at layer `l < L` is bounded by
`K_g * sqrt(L_depth / w_l)`. -/
theorem expected_utility_drift_le_of_depthRegularizationLoss {Ω E : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {w : ℕ → ℝ} {h₀ : Ω → E} {f : ℕ → E → E}
    {g : E → ℝ} {K : Set E} {Kg : NNReal}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg) {L l : ℕ}
    (hw : ∀ k < L, 0 ≤ w k) (hl : l < L) (hwl : 0 < w l) :
    ∫ x, (g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) ∂P ≤
      (Kg : ℝ) * Real.sqrt (depthRegularizationLoss w h₀ f P L / w l) := by
  have hdrift := expected_utility_drift_le_mul_residual_norm P hh₀ hf hA2 l
  have hnorm := expected_norm_residual_le_of_depthRegularizationLoss P hw hl hwl
    (integrable_norm_residual_of_hasCompactLipschitzTrajectory P hh₀ hf hA2 l)
    (integrable_norm_sq_residual_of_hasCompactLipschitzTrajectory P hh₀ hf hA2 l)
  exact hdrift.trans (mul_le_mul_of_nonneg_left hnorm Kg.coe_nonneg)

/-- Global-Lipschitz version of the universal regularizer drift bound (Section 6.3). -/
theorem expected_utility_drift_le_of_depthRegularizationLoss_of_lipschitzWith {Ω E : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {w : ℕ → ℝ} {h₀ : Ω → E} {f : ℕ → E → E}
    {g : E → ℝ} {Kg : NNReal}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (hg_lip : LipschitzWith Kg g)
    {L l : ℕ} (hw : ∀ k < L, 0 ≤ w k) (hl : l < L) (hwl : 0 < w l)
    (hint_res : Integrable (fun x ↦ ‖f l (resnetState h₀ f l x)‖) P)
    (hint_sq : Integrable (fun x ↦ ‖f l (resnetState h₀ f l x)‖ ^ 2) P) :
    ∫ x, (g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) ∂P ≤
      (Kg : ℝ) * Real.sqrt (depthRegularizationLoss w h₀ f P L / w l) := by
  have hdrift := expected_utility_drift_le_mul_residual_norm_of_lipschitzWith
    P hh₀ hf hg_lip l hint_res
  have hnorm := expected_norm_residual_le_of_depthRegularizationLoss
    P hw hl hwl hint_res hint_sq
  exact hdrift.trans (mul_le_mul_of_nonneg_left hnorm Kg.coe_nonneg)

private lemma mul_sqrt_div_lt_of_sq_mul_lt {Kg Ldepth w c : ℝ}
    (hKg : 0 ≤ Kg) (hw : 0 < w) (hc : 0 < c) (hstrict : Kg ^ 2 * Ldepth < w * c ^ 2) :
    Kg * Real.sqrt (Ldepth / w) < c := by
  have hnonneg : 0 ≤ Kg * Real.sqrt (Ldepth / w) := mul_nonneg hKg (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hnonneg, ← Real.sqrt_sq hc.le]
  refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
  rcases le_or_gt 0 Ldepth with hL | hL
  · rw [mul_pow, Real.sq_sqrt (div_nonneg hL hw.le), ← mul_div_assoc, div_lt_iff₀ hw]
    linarith
  · have hdiv_neg : Ldepth / w < 0 := div_neg_of_neg_of_pos hL hw
    rw [Real.sqrt_eq_zero_of_nonpos hdiv_neg.le, mul_zero, sq_eq_zero_iff.mpr rfl]
    exact sq_pos_of_pos hc

/-- Strict universal negative expected utility drift condition (Section 6.3): whenever
`K_g^2 * L_depth < w_l * c^2` (with `0 < c` and nonnegative weights), every layer `l ∈ [L₀, L)`
satisfies `E[g(h_{l+1}) - g(h_l)] < c`. -/
theorem negative_expected_utility_drift_of_depthRegularizationLoss_strict {Ω E : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {w : ℕ → ℝ} {h₀ : Ω → E} {f : ℕ → E → E}
    {g : E → ℝ} {K : Set E} {Kg : NNReal}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg) (L₀ L : ℕ) {c : ℝ} (hc : 0 < c)
    (hw_nonneg : ∀ k < L, 0 ≤ w k)
    (hstrict : ∀ l ∈ Set.Ico L₀ L,
      0 < w l ∧ (Kg : ℝ) ^ 2 * depthRegularizationLoss w h₀ f P L < w l * c ^ 2) :
    ∀ l ∈ Set.Ico L₀ L,
      ∫ x, (g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) ∂P < c := by
  intro l hl
  obtain ⟨hwl, hlt⟩ := hstrict l hl
  have hl_lt : l < L := (Set.mem_Ico.mp hl).2
  have hdrift := expected_utility_drift_le_of_depthRegularizationLoss
    P hh₀ hf hA2 hw_nonneg hl_lt hwl
  exact hdrift.trans_lt (mul_sqrt_div_lt_of_sq_mul_lt Kg.coe_nonneg hwl hc hlt)

/-- Global-Lipschitz version of `negative_expected_utility_drift_of_depthRegularizationLoss_strict`.
-/
theorem negative_expected_utility_drift_of_depthRegularizationLoss_strict_of_lipschitzWith
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {w : ℕ → ℝ} {h₀ : Ω → E} {f : ℕ → E → E}
    {g : E → ℝ} {Kg : NNReal}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (hg_lip : LipschitzWith Kg g)
    (L₀ L : ℕ) {c : ℝ} (hc : 0 < c) (hw_nonneg : ∀ k < L, 0 ≤ w k)
    (hint_res : ∀ l ∈ Set.Ico L₀ L, Integrable (fun x ↦ ‖f l (resnetState h₀ f l x)‖) P)
    (hint_sq : ∀ l ∈ Set.Ico L₀ L, Integrable (fun x ↦ ‖f l (resnetState h₀ f l x)‖ ^ 2) P)
    (hstrict : ∀ l ∈ Set.Ico L₀ L,
      0 < w l ∧ (Kg : ℝ) ^ 2 * depthRegularizationLoss w h₀ f P L < w l * c ^ 2) :
    ∀ l ∈ Set.Ico L₀ L,
      ∫ x, (g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x)) ∂P < c := by
  intro l hl
  obtain ⟨hwl, hlt⟩ := hstrict l hl
  have hl_lt : l < L := (Set.mem_Ico.mp hl).2
  have hdrift := expected_utility_drift_le_of_depthRegularizationLoss_of_lipschitzWith
    P hh₀ hf hg_lip hw_nonneg hl_lt hwl (hint_res l hl) (hint_sq l hl)
  exact hdrift.trans_lt (mul_sqrt_div_lt_of_sq_mul_lt Kg.coe_nonneg hwl hc hlt)

end InformationTheoreticAndUniversalDrift

/-! ### Section 9.2.1: ASTI training objective -/

section AstiTrainingObjective

/-- Per-sample ASTI training loss (`\eqref{eq:asti_loss}`) combining final task loss,
`β`-weighted intermediate early-exit supervision across layers `1 ≤ l < L`, and `λ`-weighted
depth regularization across layers `0 ≤ l < L`. -/
def astiSampleLoss {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E] {K : ℕ}
    (taskLoss : EuclideanSpace ℝ (Fin K) → Fin K → ℝ)
    (head : E →L[ℝ] EuclideanSpace ℝ (Fin K)) (β lam : ℝ) (w : ℕ → ℝ)
    (h₀ : Ω → E) (f : ℕ → E → E) (y : Ω → Fin K) (L : ℕ) (x : Ω) : ℝ :=
  taskLoss (head (resnetState h₀ f L x)) (y x) +
    β * ∑ l ∈ Finset.Ico 1 L, taskLoss (head (resnetState h₀ f l x)) (y x) +
    lam * ∑ l ∈ Finset.range L, w l * ‖f l (resnetState h₀ f l x)‖ ^ 2

/-- Definitional unfolding of `astiSampleLoss`. -/
theorem astiSampleLoss_def {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E] {K : ℕ}
    (taskLoss : EuclideanSpace ℝ (Fin K) → Fin K → ℝ)
    (head : E →L[ℝ] EuclideanSpace ℝ (Fin K)) (β lam : ℝ) (w : ℕ → ℝ)
    (h₀ : Ω → E) (f : ℕ → E → E) (y : Ω → Fin K) (L : ℕ) (x : Ω) :
    astiSampleLoss taskLoss head β lam w h₀ f y L x =
      taskLoss (head (resnetState h₀ f L x)) (y x) +
        β * ∑ l ∈ Finset.Ico 1 L, taskLoss (head (resnetState h₀ f l x)) (y x) +
        lam * ∑ l ∈ Finset.range L, w l * ‖f l (resnetState h₀ f l x)‖ ^ 2 :=
  rfl

/-- Pointwise nonnegativity of `astiSampleLoss` when `taskLoss` is nonnegative and `β`, `lam`, and
layer weights `w l` (`l < L`) are nonnegative. -/
theorem astiSampleLoss_nonneg {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E] {K : ℕ}
    {taskLoss : EuclideanSpace ℝ (Fin K) → Fin K → ℝ}
    (htask : ∀ z k, 0 ≤ taskLoss z k)
    (head : E →L[ℝ] EuclideanSpace ℝ (Fin K)) {β lam : ℝ} (hβ : 0 ≤ β) (hlam : 0 ≤ lam)
    {w : ℕ → ℝ} (h₀ : Ω → E) (f : ℕ → E → E) (y : Ω → Fin K) {L : ℕ}
    (hw : ∀ l < L, 0 ≤ w l) (x : Ω) :
    0 ≤ astiSampleLoss taskLoss head β lam w h₀ f y L x := by
  rw [astiSampleLoss_def]
  refine add_nonneg (add_nonneg (htask _ _) ?_) ?_
  · exact mul_nonneg hβ (Finset.sum_nonneg fun l _ ↦ htask _ _)
  · exact mul_nonneg hlam (Finset.sum_nonneg fun l hl ↦
      mul_nonneg (hw l (Finset.mem_range.mp hl)) (sq_nonneg _))

/-- Expected intermediate supervision loss `∑_{l=1}^{L-1} E[L_task(head(h_l), y)]` in ASTI. -/
noncomputable def intermediateSupervisionLoss {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [Module ℝ E] {K : ℕ}
    (taskLoss : EuclideanSpace ℝ (Fin K) → Fin K → ℝ)
    (head : E →L[ℝ] EuclideanSpace ℝ (Fin K))
    (h₀ : Ω → E) (f : ℕ → E → E) (y : Ω → Fin K) (P : Measure Ω) (L : ℕ) : ℝ :=
  ∑ l ∈ Finset.Ico 1 L, ∫ x, taskLoss (head (resnetState h₀ f l x)) (y x) ∂P

/-- Definitional unfolding of `intermediateSupervisionLoss`. -/
theorem intermediateSupervisionLoss_def {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [Module ℝ E] {K : ℕ}
    (taskLoss : EuclideanSpace ℝ (Fin K) → Fin K → ℝ)
    (head : E →L[ℝ] EuclideanSpace ℝ (Fin K))
    (h₀ : Ω → E) (f : ℕ → E → E) (y : Ω → Fin K) (P : Measure Ω) (L : ℕ) :
    intermediateSupervisionLoss taskLoss head h₀ f y P L =
      ∑ l ∈ Finset.Ico 1 L, ∫ x, taskLoss (head (resnetState h₀ f l x)) (y x) ∂P :=
  rfl

/-- Expected ASTI training objective `E[astiSampleLoss ...]` (`\eqref{eq:asti_loss}`). -/
noncomputable def expectedAstiLoss {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [Module ℝ E] {K : ℕ}
    (taskLoss : EuclideanSpace ℝ (Fin K) → Fin K → ℝ)
    (head : E →L[ℝ] EuclideanSpace ℝ (Fin K)) (β lam : ℝ) (w : ℕ → ℝ)
    (h₀ : Ω → E) (f : ℕ → E → E) (y : Ω → Fin K) (P : Measure Ω) (L : ℕ) : ℝ :=
  ∫ x, astiSampleLoss taskLoss head β lam w h₀ f y L x ∂P

/-- Definitional unfolding of `expectedAstiLoss`. -/
theorem expectedAstiLoss_def {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [Module ℝ E] {K : ℕ}
    (taskLoss : EuclideanSpace ℝ (Fin K) → Fin K → ℝ)
    (head : E →L[ℝ] EuclideanSpace ℝ (Fin K)) (β lam : ℝ) (w : ℕ → ℝ)
    (h₀ : Ω → E) (f : ℕ → E → E) (y : Ω → Fin K) (P : Measure Ω) (L : ℕ) :
    expectedAstiLoss taskLoss head β lam w h₀ f y P L =
      ∫ x, astiSampleLoss taskLoss head β lam w h₀ f y L x ∂P :=
  rfl

private lemma integrable_and_integral_sum_fn {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) P ∧ (∫ x, ∑ i ∈ s, f i x ∂P) = ∑ i ∈ s, ∫ x, f i x ∂P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    exact ⟨ha_int.add hint_s, by rw [integral_add ha_int hint_s, heq_s]⟩

/-- Decomposition of `expectedAstiLoss` into final task loss, `β`-weighted intermediate
supervision, and `λ`-weighted `depthRegularizationLoss`. -/
theorem expectedAstiLoss_eq {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [Module ℝ E] {K : ℕ} (taskLoss : EuclideanSpace ℝ (Fin K) → Fin K → ℝ)
    (head : E →L[ℝ] EuclideanSpace ℝ (Fin K)) (β lam : ℝ) (w : ℕ → ℝ)
    (h₀ : Ω → E) (f : ℕ → E → E) (y : Ω → Fin K) (P : Measure Ω) (L : ℕ)
    (hint_task : ∀ l ≤ L, Integrable (fun x ↦ taskLoss (head (resnetState h₀ f l x)) (y x)) P)
    (hint_res : ∀ l < L, Integrable (fun x ↦ ‖f l (resnetState h₀ f l x)‖ ^ 2) P) :
    expectedAstiLoss taskLoss head β lam w h₀ f y P L =
      (∫ x, taskLoss (head (resnetState h₀ f L x)) (y x) ∂P) +
        β * intermediateSupervisionLoss taskLoss head h₀ f y P L +
        lam * depthRegularizationLoss w h₀ f P L := by
  let final : Ω → ℝ := fun x ↦ taskLoss (head (resnetState h₀ f L x)) (y x)
  let mid : Ω → ℝ := fun x ↦ ∑ l ∈ Finset.Ico 1 L, taskLoss (head (resnetState h₀ f l x)) (y x)
  let depth : Ω → ℝ := fun x ↦ ∑ l ∈ Finset.range L, w l * ‖f l (resnetState h₀ f l x)‖ ^ 2
  have hmid_terms : ∀ l ∈ Finset.Ico 1 L,
      Integrable (fun x ↦ taskLoss (head (resnetState h₀ f l x)) (y x)) P :=
    fun l hl ↦ hint_task l (Finset.mem_Ico.mp hl).2.le
  have hdepth_terms : ∀ l ∈ Finset.range L,
      Integrable (fun x ↦ w l * ‖f l (resnetState h₀ f l x)‖ ^ 2) P :=
    fun l hl ↦ (hint_res l (Finset.mem_range.mp hl)).const_mul (w l)
  have hfinal_int : Integrable final P := hint_task L le_rfl
  obtain ⟨hmid_int, hmid_eq⟩ := integrable_and_integral_sum_fn _ hmid_terms
  obtain ⟨hdepth_int, hdepth_eq_sum⟩ := integrable_and_integral_sum_fn _ hdepth_terms
  have hfun : astiSampleLoss taskLoss head β lam w h₀ f y L =
      fun x ↦ final x + β * mid x + lam * depth x :=
    rfl
  rw [expectedAstiLoss_def, hfun,
    integral_add (f := fun x ↦ final x + β * mid x) (g := fun x ↦ lam * depth x)
      (hfinal_int.add (hmid_int.const_mul β)) (hdepth_int.const_mul lam),
    integral_add (f := final) (g := fun x ↦ β * mid x) hfinal_int (hmid_int.const_mul β),
    integral_const_mul β mid, integral_const_mul lam depth, hmid_eq, hdepth_eq_sum]
  have hdepth_eq :
      (∑ l ∈ Finset.range L, ∫ x, w l * ‖f l (resnetState h₀ f l x)‖ ^ 2 ∂P) =
        depthRegularizationLoss w h₀ f P L := by
    rw [depthRegularizationLoss_def]
    exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul (w l) _
  rw [hdepth_eq]
  rfl

/-- Expressing `expectedAstiLoss` as an instance of `totalTrainingObjective` with combined
classification loss `E[L_task(head(h_L), y)] + β * intermediateSupervisionLoss`. -/
theorem expectedAstiLoss_eq_totalTrainingObjective {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [Module ℝ E] {K : ℕ}
    (taskLoss : EuclideanSpace ℝ (Fin K) → Fin K → ℝ)
    (head : E →L[ℝ] EuclideanSpace ℝ (Fin K)) (β lam : ℝ) (w : ℕ → ℝ)
    (h₀ : Ω → E) (f : ℕ → E → E) (y : Ω → Fin K) (P : Measure Ω) (L : ℕ)
    (hint_task : ∀ l ≤ L, Integrable (fun x ↦ taskLoss (head (resnetState h₀ f l x)) (y x)) P)
    (hint_res : ∀ l < L, Integrable (fun x ↦ ‖f l (resnetState h₀ f l x)‖ ^ 2) P) :
    expectedAstiLoss taskLoss head β lam w h₀ f y P L =
      totalTrainingObjective
        ((∫ x, taskLoss (head (resnetState h₀ f L x)) (y x) ∂P) +
          β * intermediateSupervisionLoss taskLoss head h₀ f y P L)
        lam w h₀ f P L :=
  expectedAstiLoss_eq taskLoss head β lam w h₀ f y P L hint_task hint_res

private lemma integrable_crossEntropyLoss_of_compact {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {K : ℕ}
    (head : E →L[ℝ] EuclideanSpace ℝ (Fin K)) (h₀ : Ω → E) (f : ℕ → E → E) (y : Ω → Fin K)
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (hy : Measurable y)
    {C : Set E} (hC : IsCompact C) (htraj : ∀ l x, resnetState h₀ f l x ∈ C) (l : ℕ) :
    Integrable (fun x ↦ crossEntropyLoss (head (resnetState h₀ f l x)) (y x)) P := by
  by_cases hΩ : Nonempty Ω
  · obtain ⟨x₀⟩ := hΩ
    obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
    let v₀ : E := resnetState h₀ f 0 x₀
    have hv₀ : v₀ ∈ C := htraj 0 x₀
    have hR_nonneg : 0 ≤ R := (norm_nonneg v₀).trans (hR v₀ hv₀)
    have hsum_eq :
        (fun x ↦ crossEntropyLoss (head (resnetState h₀ f l x)) (y x)) =
          fun x ↦ ∑ k : Fin K,
            if y x = k then crossEntropyLoss (head (resnetState h₀ f l x)) k else 0 := by
      ext x
      simp
    have hmeas : Measurable (fun x ↦ crossEntropyLoss (head (resnetState h₀ f l x)) (y x)) := by
      rw [hsum_eq]
      refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
      have hterm : Measurable (fun x ↦ crossEntropyLoss (head (resnetState h₀ f l x)) k) :=
        ((lipschitzWith_crossEntropyLoss k).continuous.comp head.continuous).measurable.comp
          (measurable_resnetState hh₀ hf l)
      exact Measurable.ite (hy (measurableSet_singleton k)) hterm measurable_const
    let M : ℝ := ∑ k : Fin K, (crossEntropyLoss (head v₀) k + 2 * ‖head‖ * (R + R))
    refine Integrable.of_bound hmeas.aestronglyMeasurable M (ae_of_all P fun x ↦ ?_)
    rw [Real.norm_of_nonneg (crossEntropyLoss_nonneg _ _)]
    have hdist :
        |crossEntropyLoss (head (resnetState h₀ f l x)) (y x) - crossEntropyLoss (head v₀) (y x)| ≤
          2 * ‖head‖ * (R + R) := by
      have hlip := (lipschitzWith_crossEntropyLoss (y x)).dist_le_mul
        (head (resnetState h₀ f l x)) (head v₀)
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_ofNat, ← map_sub] at hlip
      have hhead : ‖head (resnetState h₀ f l x - v₀)‖ ≤ ‖head‖ * (R + R) := by
        refine (head.le_opNorm _).trans ?_
        exact mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (add_le_add (hR _ (htraj l x)) (hR _ hv₀)))
          (norm_nonneg head)
      linarith
    have hle_y :
        crossEntropyLoss (head (resnetState h₀ f l x)) (y x) ≤
          crossEntropyLoss (head v₀) (y x) + 2 * ‖head‖ * (R + R) := by
      linarith [(le_abs_self _).trans hdist]
    refine hle_y.trans ?_
    exact Finset.single_le_sum
      (f := fun k ↦ crossEntropyLoss (head v₀) k + 2 * ‖head‖ * (R + R))
      (fun k _ ↦ add_nonneg (crossEntropyLoss_nonneg _ _) (by positivity))
      (Finset.mem_univ (y x))
  · let : IsEmpty Ω := not_nonempty_iff.mp hΩ
    rw [Measure.eq_zero_of_isEmpty P]
    exact integrable_zero_measure

/-- Decomposition of `expectedAstiLoss` with `crossEntropyLoss` whenever trajectories stay in a
compact set `C`, discharging integrability automatically. -/
theorem expectedAstiLoss_crossEntropy_eq {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {K : ℕ}
    (head : E →L[ℝ] EuclideanSpace ℝ (Fin K)) (β lam : ℝ) (w : ℕ → ℝ)
    (h₀ : Ω → E) (f : ℕ → E → E) (y : Ω → Fin K)
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (hy : Measurable y)
    {C : Set E} (hC : IsCompact C) (htraj : ∀ l x, resnetState h₀ f l x ∈ C) (L : ℕ) :
    expectedAstiLoss crossEntropyLoss head β lam w h₀ f y P L =
      (∫ x, crossEntropyLoss (head (resnetState h₀ f L x)) (y x) ∂P) +
        β * intermediateSupervisionLoss crossEntropyLoss head h₀ f y P L +
        lam * depthRegularizationLoss w h₀ f P L := by
  have hint_task : ∀ l ≤ L,
      Integrable (fun x ↦ crossEntropyLoss (head (resnetState h₀ f l x)) (y x)) P :=
    fun l _ ↦ integrable_crossEntropyLoss_of_compact P head h₀ f y hh₀ hf hy hC htraj l
  have hA2 : HasCompactLipschitzTrajectory h₀ f (fun _ ↦ (0 : ℝ)) C 0 :=
    ⟨hC, htraj, LipschitzWith.const' (0 : ℝ) |>.lipschitzOnWith⟩
  have hint_res : ∀ l < L, Integrable (fun x ↦ ‖f l (resnetState h₀ f l x)‖ ^ 2) P :=
    fun l _ ↦ integrable_norm_sq_residual_of_hasCompactLipschitzTrajectory P hh₀ hf hA2 l
  exact expectedAstiLoss_eq crossEntropyLoss head β lam w h₀ f y P L hint_task hint_res

end AstiTrainingObjective

/-! ### Intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private noncomputable def trainingWitnessH0 (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if b then !₂[1, 0] else !₂[0, 1]

private noncomputable def trainingWitnessResidual (_ : ℕ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  -(1 / 2 : ℝ) • v

private def trainingWitnessLabel (b : Bool) : Fin 2 :=
  if b then 0 else 1

private lemma trainingWitnessState_succ_eq (l : ℕ) (b : Bool) :
    resnetState trainingWitnessH0 trainingWitnessResidual (l + 1) b =
      (1 / 2 : ℝ) • resnetState trainingWitnessH0 trainingWitnessResidual l b := by
  rw [resnetState_succ, trainingWitnessResidual]
  calc
    resnetState trainingWitnessH0 trainingWitnessResidual l b +
        -(1 / 2 : ℝ) • resnetState trainingWitnessH0 trainingWitnessResidual l b
      = (1 : ℝ) • resnetState trainingWitnessH0 trainingWitnessResidual l b +
          (-(1 / 2 : ℝ)) • resnetState trainingWitnessH0 trainingWitnessResidual l b := by
        rw [one_smul, neg_smul]
    _ = ((1 : ℝ) + -(1 / 2 : ℝ)) •
          resnetState trainingWitnessH0 trainingWitnessResidual l b := (add_smul _ _ _).symm
    _ = (1 / 2 : ℝ) • resnetState trainingWitnessH0 trainingWitnessResidual l b := by norm_num

private lemma norm_trainingWitnessState_le (l : ℕ) (b : Bool) :
    ‖resnetState trainingWitnessH0 trainingWitnessResidual l b‖ ≤ (1 / 2 : ℝ) ^ l := by
  induction l with
  | zero =>
    cases b <;> simp [trainingWitnessH0, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  | succ k ih =>
    rw [trainingWitnessState_succ_eq, norm_smul, Real.norm_of_nonneg (by norm_num), pow_succ']
    exact mul_le_mul_of_nonneg_left ih (by norm_num)

private lemma mutualInfoRV_id_uniformBool :
    InformationTheory.mutualInfoRV (id : Bool → Bool) (id : Bool → Bool)
      InformationTheory.uniformBoolMeasure = ENNReal.ofReal (Real.log 2) := by
  rw [InformationTheory.mutualInfoRV_def, ← InformationTheory.mutualInfo_diagonalBoolMeasure,
    InformationTheory.diagonalBoolMeasure_def]
  rfl

private lemma infoWitness_mutualInfoRV_eq :
    InformationTheory.mutualInfoRV trainingWitnessH0 trainingWitnessLabel
      InformationTheory.uniformBoolMeasure = ENNReal.ofReal (Real.log 2) := by
  let P := InformationTheory.uniformBoolMeasure
  have hh0 : Measurable trainingWitnessH0 := Measurable.of_discrete
  have hy : Measurable trainingWitnessLabel := Measurable.of_discrete
  have hle :
      InformationTheory.mutualInfoRV trainingWitnessH0 trainingWitnessLabel P ≤
        InformationTheory.mutualInfoRV (id : Bool → Bool) (id : Bool → Bool) P := by
    have hcomp1 : trainingWitnessH0 = trainingWitnessH0 ∘ (id : Bool → Bool) := rfl
    have hcomp2 : trainingWitnessLabel = trainingWitnessLabel ∘ (id : Bool → Bool) := rfl
    rw [hcomp1, hcomp2]
    exact InformationTheory.mutualInfoRV_comp_le measurable_id.aemeasurable
      measurable_id.aemeasurable hh0 hy
  let invH0 : EuclideanSpace ℝ (Fin 2) → Bool := fun v ↦ if v = !₂[1, 0] then true else false
  let invY : Fin 2 → Bool := fun k ↦ if k = 0 then true else false
  have hinvH0_meas : Measurable invH0 :=
    Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
  have hinvY_meas : Measurable invY := Measurable.of_discrete
  have hinvH0_comp : invH0 ∘ trainingWitnessH0 = id := by
    ext b
    cases b
    · simp only [Function.comp_apply, trainingWitnessH0, Bool.false_eq_true, ↓reduceIte,
        invH0, id_eq, ite_eq_right_iff, Bool.true_eq_false]
      intro heq
      have h0 : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) 0 =
          (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 0 :=
        congrArg (fun v ↦ v 0) heq
      norm_num at h0
    · simp [invH0, trainingWitnessH0]
  have hinvY_comp : invY ∘ trainingWitnessLabel = id := by
    ext b
    cases b <;> simp [invY, trainingWitnessLabel]
  have hge :
      InformationTheory.mutualInfoRV (id : Bool → Bool) (id : Bool → Bool) P ≤
        InformationTheory.mutualInfoRV trainingWitnessH0 trainingWitnessLabel P := by
    nth_rw 1 [← hinvH0_comp]
    nth_rw 1 [← hinvY_comp]
    exact InformationTheory.mutualInfoRV_comp_le hh0.aemeasurable hy.aemeasurable
      hinvH0_meas hinvY_meas
  exact (le_antisymm hle hge).trans mutualInfoRV_id_uniformBool

/-- Non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` with `Fin 2` classes over the fair-coin
probability space on `Bool`, instantiating `confidenceUtility`, `clfUtility`, `infoUtility`,
`depthRegularizationLoss`, `polyDepthWeight`, and `expectedAstiLoss`. -/
theorem exists_trainingAndUtility_witness :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (h₀ : Bool → EuclideanSpace ℝ (Fin 2))
      (f : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (y : Bool → Fin 2)
      (head : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      h₀ true ≠ h₀ false ∧
      f 0 (h₀ true) ≠ 0 ∧
      y true ≠ y false ∧
      head ≠ 0 ∧
      StrictMono (polyDepthWeight (1 : ℝ)) ∧
      IsBoundedUtility (confidenceUtility head) (1 / 2 : ℝ) 1 ∧
      HasCompactLipschitzTrajectory h₀ f (confidenceUtility head)
        (Metric.closedBall 0 1) ‖head‖₊ ∧
      HasCompactLipschitzTrajectory h₀ f (clfUtility head 0)
        (Metric.closedBall 0 1) (2 * ‖head‖₊) ∧
      (0 < infoUtility h₀ y P ∧
        ∀ l, infoUtility (resnetState h₀ f (l + 1)) y P -
          infoUtility (resnetState h₀ f l) y P < (1 : ℝ)) ∧
      (depthRegularizationLoss (polyDepthWeight (1 : ℝ)) h₀ f P 3 ≤ 1 ∧
        ∀ l ∈ Set.Ico 2 3,
          ∫ x, (confidenceUtility head (resnetState h₀ f (l + 1) x) -
            confidenceUtility head (resnetState h₀ f l x)) ∂P < (1 : ℝ)) ∧
      expectedAstiLoss crossEntropyLoss head (1 / 2 : ℝ) (1 : ℝ)
        (polyDepthWeight (1 : ℝ)) h₀ f y P 3 =
        (∫ x, crossEntropyLoss (head (resnetState h₀ f 3 x)) (y x) ∂P) +
          (1 / 2 : ℝ) * intermediateSupervisionLoss crossEntropyLoss head h₀ f y P 3 +
          (1 : ℝ) * depthRegularizationLoss (polyDepthWeight (1 : ℝ)) h₀ f P 3 := by
  let P := InformationTheory.uniformBoolMeasure
  let head : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hh0 : Measurable trainingWitnessH0 := Measurable.of_discrete
  have hf : ∀ l, Measurable (trainingWitnessResidual l) :=
    fun _ ↦ (continuous_const_smul (-(1 / 2 : ℝ))).measurable
  have hy : Measurable trainingWitnessLabel := Measurable.of_discrete
  have hne_h0 : trainingWitnessH0 true ≠ trainingWitnessH0 false := by
    intro heq
    have h0 : trainingWitnessH0 true 0 = trainingWitnessH0 false 0 := congrArg (fun v ↦ v 0) heq
    norm_num [trainingWitnessH0] at h0
  have hne_f0 : trainingWitnessResidual 0 (trainingWitnessH0 true) ≠ 0 := by
    intro heq
    have h0 : trainingWitnessResidual 0 (trainingWitnessH0 true) 0 =
        (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun v ↦ v 0) heq
    norm_num [trainingWitnessResidual, trainingWitnessH0] at h0
  have hne_y : trainingWitnessLabel true ≠ trainingWitnessLabel false := by decide
  have hne_head : head ≠ 0 := by
    intro heq
    have h0 : head !₂[1, 0] 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
      congrArg (fun φ ↦ φ !₂[1, 0] 0) heq
    norm_num [head] at h0
  have htraj : ∀ l b,
      resnetState trainingWitnessH0 trainingWitnessResidual l b ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun l b ↦
    mem_closedBall_zero_iff.mpr
      ((norm_trainingWitnessState_le l b).trans (pow_le_one₀ (by norm_num) (by norm_num)))
  have hA1 : IsBoundedUtility (confidenceUtility head) (1 / 2 : ℝ) 1 := by
    simpa using isBoundedUtility_confidenceUtility head
  have hA2_conf : HasCompactLipschitzTrajectory trainingWitnessH0 trainingWitnessResidual
      (confidenceUtility head) (Metric.closedBall 0 1) ‖head‖₊ :=
    hasCompactLipschitzTrajectory_confidenceUtility head trainingWitnessH0
      trainingWitnessResidual (isCompact_closedBall 0 1) htraj
  have hA2_clf : HasCompactLipschitzTrajectory trainingWitnessH0 trainingWitnessResidual
      (clfUtility head 0) (Metric.closedBall 0 1) (2 * ‖head‖₊) :=
    hasCompactLipschitzTrajectory_clfUtility head 0 trainingWitnessH0
      trainingWitnessResidual (isCompact_closedBall 0 1) htraj
  have hinfo_pos : 0 < infoUtility trainingWitnessH0 trainingWitnessLabel P := by
    rw [infoUtility_def, infoWitness_mutualInfoRV_eq,
      ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]
    exact Real.log_pos one_lt_two
  have hinfo_lt : ∀ l,
      infoUtility (resnetState trainingWitnessH0 trainingWitnessResidual (l + 1))
        trainingWitnessLabel P -
      infoUtility (resnetState trainingWitnessH0 trainingWitnessResidual l)
        trainingWitnessLabel P < (1 : ℝ) := by
    intro l
    refine infoUtility_succ_sub_lt_cost P hh0 hf hy.aemeasurable l ?_ zero_lt_one
    have hle_id :
        InformationTheory.mutualInfoRV (resnetState trainingWitnessH0 trainingWitnessResidual l)
          trainingWitnessLabel P ≤
        InformationTheory.mutualInfoRV (id : Bool → Bool) (id : Bool → Bool) P := by
      have h1 : resnetState trainingWitnessH0 trainingWitnessResidual l =
          resnetState trainingWitnessH0 trainingWitnessResidual l ∘ (id : Bool → Bool) := rfl
      have h2 : trainingWitnessLabel = trainingWitnessLabel ∘ (id : Bool → Bool) := rfl
      rw [h1, h2]
      exact InformationTheory.mutualInfoRV_comp_le measurable_id.aemeasurable
        measurable_id.aemeasurable (measurable_resnetState hh0 hf l) hy
    have hid_ne_top :
        InformationTheory.mutualInfoRV (id : Bool → Bool) (id : Bool → Bool) P ≠ ⊤ := by
      rw [mutualInfoRV_id_uniformBool]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hid_ne_top hle_id
  have hdepth_bound :
      depthRegularizationLoss (polyDepthWeight (1 : ℝ)) trainingWitnessH0
        trainingWitnessResidual P 3 ≤ 27 / 64 := by
    have hterm : ∀ l,
        ∫ x, ‖trainingWitnessResidual l
          (resnetState trainingWitnessH0 trainingWitnessResidual l x)‖ ^ 2 ∂P ≤
          (1 / 4 : ℝ) ^ (l + 1) := by
      intro l
      have hint := integrable_norm_sq_residual_of_hasCompactLipschitzTrajectory
        P hh0 hf hA2_conf l
      have hpt : ∀ x,
          ‖trainingWitnessResidual l
            (resnetState trainingWitnessH0 trainingWitnessResidual l x)‖ ^ 2 ≤
            (1 / 4 : ℝ) ^ (l + 1) := by
        intro x
        rw [trainingWitnessResidual, neg_smul, norm_neg, norm_smul,
          Real.norm_of_nonneg (by norm_num)]
        have hle : (1 / 2 : ℝ) *
            ‖resnetState trainingWitnessH0 trainingWitnessResidual l x‖ ≤
            (1 / 2 : ℝ) ^ (l + 1) := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left (norm_trainingWitnessState_le l x) (by norm_num)
        have hsq : ((1 / 2 : ℝ) *
            ‖resnetState trainingWitnessH0 trainingWitnessResidual l x‖) ^ 2 ≤
            ((1 / 2 : ℝ) ^ (l + 1)) ^ 2 :=
          sq_le_sq'
            (by linarith [norm_nonneg (resnetState trainingWitnessH0 trainingWitnessResidual l x)])
            hle
        have hpow : ((1 / 2 : ℝ) ^ (l + 1)) ^ 2 = (1 / 4 : ℝ) ^ (l + 1) := by
          rw [← pow_mul, mul_comm (l + 1) 2, pow_mul]
          norm_num
        exact hsq.trans_eq hpow
      calc
        ∫ x, ‖trainingWitnessResidual l
            (resnetState trainingWitnessH0 trainingWitnessResidual l x)‖ ^ 2 ∂P
          ≤ ∫ _ : Bool, (1 / 4 : ℝ) ^ (l + 1) ∂P :=
              integral_mono hint (integrable_const _) hpt
        _ = (1 / 4 : ℝ) ^ (l + 1) := by
              rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
                one_mul]
    rw [depthRegularizationLoss_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have hw0 : polyDepthWeight (1 : ℝ) 0 = 1 := by simp [polyDepthWeight]
    have hw1 : polyDepthWeight (1 : ℝ) 1 = 2 := by simp [polyDepthWeight]; norm_num
    have hw2 : polyDepthWeight (1 : ℝ) 2 = 3 := by simp [polyDepthWeight]; norm_num
    rw [hw0, hw1, hw2]
    linarith [hterm 0, hterm 1, hterm 2]
  have hdepth_le :
      depthRegularizationLoss (polyDepthWeight (1 : ℝ)) trainingWitnessH0
        trainingWitnessResidual P 3 ≤ 1 := by
    linarith
  have hdrift : ∀ l ∈ Set.Ico 2 3,
      ∫ x, (confidenceUtility head
        (resnetState trainingWitnessH0 trainingWitnessResidual (l + 1) x) -
        confidenceUtility head
        (resnetState trainingWitnessH0 trainingWitnessResidual l x)) ∂P < (1 : ℝ) := by
    refine negative_expected_utility_drift_of_depthRegularizationLoss
      P hh0 hf hA2_conf 2 3 (δ := 1 / 2) (c := 1)
      (fun k _ ↦ polyDepthWeight_nonneg 1 k) (by norm_num) ?_ ?_
    · intro l hl
      have hl2 : l = 2 := by
        have hmem := Set.mem_Ico.mp hl
        omega
      subst hl2
      have hw2 : polyDepthWeight (1 : ℝ) 2 = 3 := by simp [polyDepthWeight]; norm_num
      rw [hw2]
      refine ⟨by norm_num, ?_⟩
      linarith
    · have hhead_norm : (‖head‖₊ : ℝ) ≤ 1 := by
        change ‖head‖ ≤ 1
        exact ContinuousLinearMap.norm_id_le
      linarith
  have hasti := expectedAstiLoss_crossEntropy_eq P head (1 / 2 : ℝ) (1 : ℝ)
    (polyDepthWeight (1 : ℝ)) trainingWitnessH0 trainingWitnessResidual trainingWitnessLabel
    hh0 hf hy (isCompact_closedBall 0 1) htraj 3
  exact ⟨P, inferInstance, trainingWitnessH0, trainingWitnessResidual, trainingWitnessLabel,
    head, hne_h0, hne_f0, hne_y, hne_head, strictMono_polyDepthWeight zero_lt_one,
    hA1, hA2_conf, hA2_clf, ⟨hinfo_pos, hinfo_lt⟩, ⟨hdepth_le, hdrift⟩, hasti⟩

end Witnesses

end Papers.arxiv_2506_16862

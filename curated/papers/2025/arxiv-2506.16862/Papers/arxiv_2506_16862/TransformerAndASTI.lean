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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2506_16862.FiniteHorizonPolicy
public import Papers.arxiv_2506_16862.InfiniteHorizon
public import Papers.arxiv_2506_16862.ResNetProcess
public import Papers.arxiv_2506_16862.TrainingAndUtility
public import TauCeti.Probability.Process.StoppedValue

/-!
# Transformer Generalization and Adaptive Stopping-Time Inference (ASTI)

This module formalizes Section 8 (`\label{sec:generalization}`,
`\eqref{eq:depth_loss_transformer}`) and Section 9 (`\label{sec:algorithm}`,
`\eqref{eq:practical_rule}`, Algorithm 1) of Qian Qi,
*"Optimal Depth of Neural Networks"* (`arXiv:2506.16862v1`).

* **Section 8 (Generalization to the Transformer Architecture)**:
  * `transformerResidual` and `transformerState`: sequence of token representation matrices
    `h_l ∈ ℝ^{N × d}` (`Matrix (Fin N) (Fin d) ℝ` equipped with the Frobenius norm) evolving
    via `h_{l+1} = TransformerBlock_l(h_l) = h_l + (TransformerBlock_l(h_l) - h_l)`.
  * `markov_property_transformer`: specialization of the Markov property
    to Transformer token trajectories.
  * `transformerDepthRegularizationLoss` (`\eqref{eq:depth_loss_transformer}`): Frobenius-norm
    depth regularizer `L_depth^Trans = ∑_{l=0}^{L-1} w_l * E[‖TransformerBlock_l(h_l) - h_l‖_F^2]`,
    its entrywise expansion, link to negative expected utility drift, and finite expected optimal
    stopping depth (`finiteness_of_expected_optimal_depth_transformer`).
* **Section 9 (ASTI: Adaptive Stopping-Time Inference)**:
  * `oneStepLookahead_stop_iff` (`\eqref{eq:practical_rule}`): equivalence of the one-step
    lookahead reward comparison `g(h_l) - c * l ≥ g(h_{l+1}) - c * (l + 1)` with the marginal
    utility gain threshold `g(h_{l+1}) - g(h_l) ≤ c`.
  * `astiStoppingTime` and `astiPredict` (Algorithm 1 & Remark `\label{rem:look_then_leap}`):
    the look-then-leap stopping depth `τ_ASTI ∈ {1, ..., L}` halting at `l + 1` on the first
    layer `l ∈ {0, ..., L - 2}` with `g(h_{l+1}) - g(h_l) ≤ c` (or defaulting to `L`), together
    with proof that `τ_ASTI` is a valid `IsFiniteStoppingTime`
    (`isFiniteStoppingTime_astiStoppingTime`) and `IsAdmissibleStoppingTime`
    (`isAdmissibleStoppingTime_astiStoppingTime`), and cost-monotone early exit
    (`astiStoppingTime_anti_cost`).
  * `exists_transformer_and_asti_witness`: non-degenerate intended-domain witness on
    `Matrix (Fin 2) (Fin 2) ℝ` and `EuclideanSpace ℝ (Fin 2)` over the fair-coin probability space
    on `Bool`.

## Main declarations

* `Papers.arxiv_2506_16862.transformerResidual`
* `Papers.arxiv_2506_16862.transformerState`
* `Papers.arxiv_2506_16862.markov_property_transformer`
* `Papers.arxiv_2506_16862.transformerDepthRegularizationLoss`
* `Papers.arxiv_2506_16862.transformerDepthRegularizationLoss_eq_entrywise`
* `Papers.arxiv_2506_16862.negative_expected_utility_drift_of_transformerDepthRegularizationLoss`
* `Papers.arxiv_2506_16862.finiteness_of_expected_optimal_depth_transformer`
* `Papers.arxiv_2506_16862.oneStepLookahead_stop_iff`
* `Papers.arxiv_2506_16862.astiStoppingTime`
* `Papers.arxiv_2506_16862.isFiniteStoppingTime_astiStoppingTime`
* `Papers.arxiv_2506_16862.isAdmissibleStoppingTime_astiStoppingTime`
* `Papers.arxiv_2506_16862.astiStoppingTime_anti_cost`
* `Papers.arxiv_2506_16862.argmaxLogit`
* `Papers.arxiv_2506_16862.astiPredict`
* `Papers.arxiv_2506_16862.exists_transformer_and_asti_witness`

## Source correspondence

All labels and equation numbers below refer to `neurips_2025.tex`:

* Section 8.1: `transformerResidual`,
  `transformerResidual_def`, `transformerState`, `transformerState_def`, `transformerState_zero`,
  `transformerState_succ`, `measurable_transformerState`, `markov_property_transformer`.
* Section 8.2 (`\eqref{eq:depth_loss_transformer}`):
  `transformerDepthRegularizationLoss`, `transformerDepthRegularizationLoss_def`,
  `transformerDepthRegularizationLoss_eq_depthRegularizationLoss`,
  `transformerDepthRegularizationLoss_eq_entrywise`, `transformerDepthRegularizationLoss_nonneg`,
  `negative_expected_utility_drift_of_transformerDepthRegularizationLoss`,
  `finiteness_of_expected_optimal_depth_transformer`.
* Section 9.1 (`\eqref{eq:practical_rule}`): `oneStepLookahead_state_stop_iff`,
  `oneStepLookahead_stop_iff`.
* Section 9.2.2 (`\label{rem:look_then_leap}`, Algorithm 1): `astiStoppingTime`,
  `astiStoppingTime_def`, `astiStoppingTime_le`, `one_le_astiStoppingTime`,
  `astiStoppingTime_eq_succ_iff`, `astiStoppingTime_eq_horizon_iff`,
  `isFiniteStoppingTime_astiStoppingTime`, `isAdmissibleStoppingTime_astiStoppingTime`,
  `astiStoppingTime_anti_cost`, `argmaxLogit`, `le_argmaxLogit`, `astiPredict`,
  `astiPredict_def`, `le_head_astiPredict`, `exists_transformer_and_asti_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped MeasureTheory NNReal ENNReal ProbabilityTheory

namespace Papers.arxiv_2506_16862

/-! ### Section 8: Generalization to the Transformer Architecture -/

section TransformerGeneralization

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

/-- Residual increment `TransformerBlock_l(H) - H` expressing a Transformer layer update
`H_{l+1} = TransformerBlock_l(H_l)` in additive residual form `H_l + f_l(H_l)`. -/
def transformerResidual {N d : ℕ}
    (block : ℕ → Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin d) ℝ)
    (l : ℕ) (H : Matrix (Fin N) (Fin d) ℝ) : Matrix (Fin N) (Fin d) ℝ :=
  block l H - H

/-- Definitional unfolding of `transformerResidual`. -/
theorem transformerResidual_def {N d : ℕ}
    (block : ℕ → Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin d) ℝ)
    (l : ℕ) (H : Matrix (Fin N) (Fin d) ℝ) :
    transformerResidual block l H = block l H - H :=
  rfl

/-- Sequence of token representation matrices `h_l : Ω → Matrix (Fin N) (Fin d) ℝ` generated by
repeatedly applying `block l`, starting from `h₀`. -/
def transformerState {Ω : Type*} {N d : ℕ}
    (h₀ : Ω → Matrix (Fin N) (Fin d) ℝ)
    (block : ℕ → Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin d) ℝ)
    (l : ℕ) (x : Ω) : Matrix (Fin N) (Fin d) ℝ :=
  resnetState h₀ (transformerResidual block) l x

/-- Definitional unfolding of `transformerState`. -/
theorem transformerState_def {Ω : Type*} {N d : ℕ}
    (h₀ : Ω → Matrix (Fin N) (Fin d) ℝ)
    (block : ℕ → Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin d) ℝ)
    (l : ℕ) (x : Ω) :
    transformerState h₀ block l x = resnetState h₀ (transformerResidual block) l x :=
  rfl

/-- Initial token representation `transformerState h₀ block 0 x = h₀ x`. -/
@[simp, grind =]
theorem transformerState_zero {Ω : Type*} {N d : ℕ}
    (h₀ : Ω → Matrix (Fin N) (Fin d) ℝ)
    (block : ℕ → Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin d) ℝ) (x : Ω) :
    transformerState h₀ block 0 x = h₀ x :=
  rfl

/-- Transformer layer step
`transformerState h₀ block (l + 1) x = block l (transformerState h₀ block l x)`. -/
@[simp, grind =]
theorem transformerState_succ {Ω : Type*} {N d : ℕ}
    (h₀ : Ω → Matrix (Fin N) (Fin d) ℝ)
    (block : ℕ → Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin d) ℝ)
    (l : ℕ) (x : Ω) :
    transformerState h₀ block (l + 1) x = block l (transformerState h₀ block l x) := by
  rw [transformerState_def, resnetState_succ, transformerResidual_def, add_sub_cancel]
  rfl

/-- Measurability of `transformerState h₀ block l` when `h₀` and each `block l` are measurable. -/
theorem measurable_transformerState {Ω : Type*} [MeasurableSpace Ω] {N d : ℕ}
    {mM : MeasurableSpace (Matrix (Fin N) (Fin d) ℝ)}
    [@BorelSpace (Matrix (Fin N) (Fin d) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace mM]
    [@SecondCountableTopology (Matrix (Fin N) (Fin d) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace]
    [@MeasurableSub₂ (Matrix (Fin N) (Fin d) ℝ) mM _]
    {h₀ : Ω → Matrix (Fin N) (Fin d) ℝ}
    {block : ℕ → Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin d) ℝ}
    (hh₀ : Measurable h₀) (hblock : ∀ l, Measurable (block l)) (l : ℕ) :
    Measurable (transformerState h₀ block l) := by
  have hres : ∀ k, Measurable (transformerResidual block k) := fun k ↦
    (hblock k).sub measurable_id
  exact measurable_resnetState hh₀ hres l

/-- Markov property for Transformer token-representation trajectories:
conditioning `{h_{l+1} ∈ A}` on the full layer history `ℱ_l` agrees `P`-almost everywhere with
conditioning on the current layer representation `σ(h_l)`. -/
theorem markov_property_transformer {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N d : ℕ}
    {mM : MeasurableSpace (Matrix (Fin N) (Fin d) ℝ)}
    [@BorelSpace (Matrix (Fin N) (Fin d) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace mM]
    [@SecondCountableTopology (Matrix (Fin N) (Fin d) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace]
    [@MeasurableSub₂ (Matrix (Fin N) (Fin d) ℝ) mM _]
    (h₀ : Ω → Matrix (Fin N) (Fin d) ℝ)
    (block : ℕ → Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin d) ℝ)
    (hh₀ : Measurable h₀) (hblock : ∀ l, Measurable (block l))
    (l : ℕ) {A : Set (Matrix (Fin N) (Fin d) ℝ)} (hA : MeasurableSet A) :
    P[Set.indicator (transformerState h₀ block (l + 1) ⁻¹' A) (fun _ ↦ (1 : ℝ)) |
      resnetFiltration h₀ (transformerResidual block) hh₀
        (fun k ↦ (hblock k).sub measurable_id) l] =ᵐ[P]
    P[Set.indicator (transformerState h₀ block (l + 1) ⁻¹' A) (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap (transformerState h₀ block l) inferInstance] :=
  markov_property_resnet P h₀ (transformerResidual block) hh₀
    (fun k ↦ (hblock k).sub measurable_id) l hA

/-- Transformer depth regularizer (`\eqref{eq:depth_loss_transformer}`):
`L_depth^Trans = ∑_{l=0}^{L-1} w_l * E[‖TransformerBlock_l(h_l) - h_l‖_F^2]`. -/
noncomputable def transformerDepthRegularizationLoss {Ω : Type*} [MeasurableSpace Ω] {N d : ℕ}
    (w : ℕ → ℝ) (h₀ : Ω → Matrix (Fin N) (Fin d) ℝ)
    (block : ℕ → Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin d) ℝ)
    (P : Measure Ω) (L : ℕ) : ℝ :=
  ∑ l ∈ Finset.range L,
    w l * ∫ x, ‖block l (transformerState h₀ block l x) - transformerState h₀ block l x‖ ^ 2 ∂P

/-- Definitional unfolding of `transformerDepthRegularizationLoss`. -/
theorem transformerDepthRegularizationLoss_def {Ω : Type*} [MeasurableSpace Ω] {N d : ℕ}
    (w : ℕ → ℝ) (h₀ : Ω → Matrix (Fin N) (Fin d) ℝ)
    (block : ℕ → Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin d) ℝ)
    (P : Measure Ω) (L : ℕ) :
    transformerDepthRegularizationLoss w h₀ block P L =
      ∑ l ∈ Finset.range L,
        w l * ∫ x,
          ‖block l (transformerState h₀ block l x) - transformerState h₀ block l x‖ ^ 2 ∂P :=
  rfl

/-- `transformerDepthRegularizationLoss` coincides with `depthRegularizationLoss` applied to
`transformerResidual block` under the Frobenius norm on `Matrix (Fin N) (Fin d) ℝ`. -/
theorem transformerDepthRegularizationLoss_eq_depthRegularizationLoss
    {Ω : Type*} [MeasurableSpace Ω] {N d : ℕ}
    (w : ℕ → ℝ) (h₀ : Ω → Matrix (Fin N) (Fin d) ℝ)
    (block : ℕ → Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin d) ℝ)
    (P : Measure Ω) (L : ℕ) :
    transformerDepthRegularizationLoss w h₀ block P L =
      depthRegularizationLoss w h₀ (transformerResidual block) P L :=
  rfl

/-- Entrywise expansion of the squared Frobenius norm inside
`transformerDepthRegularizationLoss`: `‖A‖_F^2 = ∑_{i, j} (A i j)^2`. -/
theorem transformerDepthRegularizationLoss_eq_entrywise
    {Ω : Type*} [MeasurableSpace Ω] {N d : ℕ}
    (w : ℕ → ℝ) (h₀ : Ω → Matrix (Fin N) (Fin d) ℝ)
    (block : ℕ → Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin d) ℝ)
    (P : Measure Ω) (L : ℕ) :
    transformerDepthRegularizationLoss w h₀ block P L =
      ∑ l ∈ Finset.range L,
        w l * ∫ x,
          (∑ i : Fin N, ∑ j : Fin d,
            (block l (transformerState h₀ block l x) i j -
              transformerState h₀ block l x i j) ^ 2) ∂P := by
  rw [transformerDepthRegularizationLoss_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  refine integral_congr_ae (ae_of_all P fun x ↦ ?_)
  dsimp only
  rw [Matrix.frobenius_norm_def]
  have hsum_nonneg :
      0 ≤ ∑ i : Fin N, ∑ j : Fin d,
        ‖(block l (transformerState h₀ block l x) -
          transformerState h₀ block l x) i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hsum_nonneg,
    one_div_mul_cancel two_ne_zero, Real.rpow_one]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := rfl
  rw [Matrix.sub_apply, Real.norm_eq_abs, h2, Real.rpow_natCast]
  exact sq_abs
    (block l (transformerState h₀ block l x) i j - transformerState h₀ block l x i j)

/-- Nonnegativity of `transformerDepthRegularizationLoss` when weights `w l` are nonnegative. -/
theorem transformerDepthRegularizationLoss_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {N d : ℕ} {L : ℕ}
    {w : ℕ → ℝ} (hw : ∀ l < L, 0 ≤ w l)
    (h₀ : Ω → Matrix (Fin N) (Fin d) ℝ)
    (block : ℕ → Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin d) ℝ)
    (P : Measure Ω) :
    0 ≤ transformerDepthRegularizationLoss w h₀ block P L :=
  depthRegularizationLoss_nonneg h₀ (transformerResidual block) P hw

/-- Negative expected utility drift induced by a small
Transformer Frobenius depth regularizer `transformerDepthRegularizationLoss`. -/
theorem negative_expected_utility_drift_of_transformerDepthRegularizationLoss
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {N d L₀ L : ℕ}
    {mM : MeasurableSpace (Matrix (Fin N) (Fin d) ℝ)}
    [@BorelSpace (Matrix (Fin N) (Fin d) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace mM]
    [@SecondCountableTopology (Matrix (Fin N) (Fin d) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace]
    [@MeasurableSub₂ (Matrix (Fin N) (Fin d) ℝ) mM _]
    {w : ℕ → ℝ} (hw_nonneg : ∀ l < L, 0 ≤ w l)
    {h₀ : Ω → Matrix (Fin N) (Fin d) ℝ}
    {block : ℕ → Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin d) ℝ}
    {g : Matrix (Fin N) (Fin d) ℝ → ℝ} {Kg : NNReal}
    (hh₀ : Measurable h₀) (hblock : ∀ l, Measurable (block l))
    (hg_lip : LipschitzWith Kg g)
    (hint_res : ∀ l ∈ Set.Ico L₀ L,
      Integrable (fun x ↦
        ‖block l (transformerState h₀ block l x) - transformerState h₀ block l x‖) P)
    (hint_sq : ∀ l ∈ Set.Ico L₀ L,
      Integrable (fun x ↦
        ‖block l (transformerState h₀ block l x) - transformerState h₀ block l x‖ ^ 2) P)
    {δ c : ℝ} (hδ : 0 ≤ δ)
    (hreg : ∀ l ∈ Set.Ico L₀ L,
      0 < w l ∧ transformerDepthRegularizationLoss w h₀ block P L ≤ w l * δ ^ 2)
    (hc : (Kg : ℝ) * δ < c) :
    ∀ l ∈ Set.Ico L₀ L,
      ∫ x, (g (transformerState h₀ block (l + 1) x) -
        g (transformerState h₀ block l x)) ∂P < c := by
  have hres_meas : ∀ l, Measurable (transformerResidual block l) :=
    fun l ↦ (hblock l).sub measurable_id
  have hres_eq : ∀ k x,
      ‖transformerResidual block k (resnetState h₀ (transformerResidual block) k x)‖ =
        ‖block k (transformerState h₀ block k x) - transformerState h₀ block k x‖ :=
    fun _ _ ↦ rfl
  exact negative_expected_utility_drift_of_depthRegularizationLoss_of_lipschitzWith
    P hh₀ hres_meas hg_lip L₀ L hw_nonneg hδ
    (fun l hl ↦ by simpa only [hres_eq] using hint_res l hl)
    (fun l hl ↦ by simpa only [hres_eq] using hint_sq l hl)
    hreg hc

/-- Finiteness of expected optimal stopping depth for a Transformer
architecture under bounded utility (A1) and diminishing Frobenius residual norms. -/
theorem finiteness_of_expected_optimal_depth_transformer
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {N d : ℕ}
    {mM : MeasurableSpace (Matrix (Fin N) (Fin d) ℝ)}
    [@BorelSpace (Matrix (Fin N) (Fin d) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace mM]
    [@SecondCountableTopology (Matrix (Fin N) (Fin d) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace]
    [@MeasurableSub₂ (Matrix (Fin N) (Fin d) ℝ) mM _]
    {h₀ : Ω → Matrix (Fin N) (Fin d) ℝ}
    {block : ℕ → Matrix (Fin N) (Fin d) ℝ → Matrix (Fin N) (Fin d) ℝ}
    {g : Matrix (Fin N) (Fin d) ℝ → ℝ} {gMin gMax : ℝ} {Kg : NNReal}
    (hh₀ : Measurable h₀) (hblock : ∀ l, Measurable (block l))
    (hg_bdd : IsBoundedUtility g gMin gMax)
    (hg_lip : LipschitzWith Kg g)
    (L₀ : ℕ) (δ c : ℝ)
    (hint_res : ∀ l ≥ L₀,
      Integrable (fun x ↦
        ‖block l (transformerState h₀ block l x) - transformerState h₀ block l x‖) P)
    (hres_le : ∀ l ≥ L₀,
      ∫ x, ‖block l (transformerState h₀ block l x) - transformerState h₀ block l x‖ ∂P ≤ δ)
    (hc_drift : (Kg : ℝ) * δ < c) :
    Integrable
      (fun x ↦
        (infiniteResnetOptimalStoppingTime h₀ (transformerResidual block) g gMin gMax c x : ℝ))
      P ∧
    (∫ x,
        (infiniteResnetOptimalStoppingTime h₀ (transformerResidual block) g gMin gMax c x : ℝ)
        ∂P ≤
      (gMax - ∫ x, g (transformerState h₀ block L₀ x) ∂P) / c + (L₀ : ℝ)) ∧
    (∫⁻ x,
      (infiniteResnetOptimalStoppingTime h₀ (transformerResidual block) g gMin gMax c x :
        ℝ≥0∞) ∂P < ⊤) := by
  have hres_meas : ∀ l, Measurable (transformerResidual block l) :=
    fun l ↦ (hblock l).sub measurable_id
  have hres_eq : ∀ k x,
      ‖transformerResidual block k (resnetState h₀ (transformerResidual block) k x)‖ =
        ‖block k (transformerState h₀ block k x) - transformerState h₀ block k x‖ :=
    fun _ _ ↦ rfl
  exact finiteness_of_expected_optimal_depth_of_lipschitzWith
    P hh₀ hres_meas hg_lip hg_bdd L₀ δ c
    (fun l hl ↦ by simpa only [hres_eq] using hint_res l hl)
    (fun l hl ↦ by simpa only [hres_eq] using hres_le l hl)
    hc_drift

end TransformerGeneralization

/-! ### Section 9: ASTI — Adaptive Stopping-Time Inference -/

section ASTIAlgorithm

/-- Algebraic derivation of the practical one-step lookahead rule (`\eqref{eq:practical_rule}`)
on states: `g(h) - c * l ≥ g(h + f_l(h)) - c * (l + 1)` iff `g(h + f_l(h)) - g(h) ≤ c`. -/
theorem oneStepLookahead_state_stop_iff {E : Type*} [Add E]
    (f : ℕ → E → E) (g : E → ℝ) (c : ℝ) (l : ℕ) (h : E) :
    g (h + f l h) - c * ((l + 1 : ℕ) : ℝ) ≤ g h - c * (l : ℝ) ↔
      g (h + f l h) - g h ≤ c := by
  push_cast
  constructor <;> intro hle <;> linarith

/-- Trajectory form of the one-step lookahead stopping rule (`\eqref{eq:practical_rule}`):
`Y_{l+1}(x) ≤ Y_l(x)` iff `g(h_{l+1}(x)) - g(h_l(x)) ≤ c`. -/
theorem oneStepLookahead_stop_iff {Ω E : Type*} [Add E]
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) (c : ℝ) (l : ℕ) (x : Ω) :
    rewardProcess h₀ f g c (l + 1) x ≤ rewardProcess h₀ f g c l x ↔
      g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x) ≤ c := by
  rw [rewardProcess_apply, rewardProcess_apply, resnetState_succ]
  exact oneStepLookahead_state_stop_iff f g c l (resnetState h₀ f l x)

/-- Look-then-leap Adaptive Stopping-Time Inference (ASTI) stopping depth
(`\label{rem:look_then_leap}`, Algorithm 1): scans `l = 0, ..., L - 2` and returns `l + 1` for
the first `l` satisfying `g(h_{l+1}(x)) - g(h_l(x)) ≤ c`, or defaults to `L`. -/
noncomputable def astiStoppingTime {Ω E : Type*} [Add E]
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) (c : ℝ) (L : ℕ) (x : Ω) : ℕ := by
  classical
  exact if h : ∃ l ∈ Finset.range (L - 1),
      g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x) ≤ c then
    ({l ∈ Finset.range (L - 1) |
      g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x) ≤ c}.min'
        (let ⟨l, hl, hcond⟩ := h; ⟨l, Finset.mem_filter.mpr ⟨hl, hcond⟩⟩)) + 1
  else
    L

/-- Definitional unfolding of `astiStoppingTime`. -/
theorem astiStoppingTime_def {Ω E : Type*} [Add E]
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) (c : ℝ) (L : ℕ) (x : Ω) :
    astiStoppingTime h₀ f g c L x = by
      classical
      exact if h : ∃ l ∈ Finset.range (L - 1),
          g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x) ≤ c then
        ({l ∈ Finset.range (L - 1) |
          g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x) ≤ c}.min'
            (let ⟨l, hl, hcond⟩ := h; ⟨l, Finset.mem_filter.mpr ⟨hl, hcond⟩⟩)) + 1
      else
        L :=
  rfl

/-- Upper bound `astiStoppingTime h₀ f g c L x ≤ L`. -/
theorem astiStoppingTime_le {Ω E : Type*} [Add E]
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) (c : ℝ) (L : ℕ) (x : Ω) :
    astiStoppingTime h₀ f g c L x ≤ L := by
  classical
  rw [astiStoppingTime_def]
  split_ifs with h
  · obtain ⟨l, hl, hc⟩ := h
    have hs : {k ∈ Finset.range (L - 1) |
        g (resnetState h₀ f (k + 1) x) - g (resnetState h₀ f k x) ≤ c}.Nonempty :=
      ⟨l, Finset.mem_filter.mpr ⟨hl, hc⟩⟩
    have hmem :
        {k ∈ Finset.range (L - 1) |
          g (resnetState h₀ f (k + 1) x) - g (resnetState h₀ f k x) ≤ c}.min' hs ∈
          Finset.range (L - 1) :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hs)).1
    have hlt := Finset.mem_range.mp hmem
    omega
  · exact le_rfl

/-- Lower bound `1 ≤ astiStoppingTime h₀ f g c L x` whenever `1 ≤ L`. -/
theorem one_le_astiStoppingTime {Ω E : Type*} [Add E]
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) (c : ℝ) {L : ℕ} (hL : 1 ≤ L) (x : Ω) :
    1 ≤ astiStoppingTime h₀ f g c L x := by
  classical
  rw [astiStoppingTime_def]
  split_ifs
  · omega
  · exact hL

/-- Characterization of early exit at layer `l + 1` (`l < L - 1`) for `astiStoppingTime`:
`astiStoppingTime ... x = l + 1` iff `g(h_{j+1}(x)) - g(h_j(x)) > c` for all `j < l` and
`g(h_{l+1}(x)) - g(h_l(x)) ≤ c`. -/
theorem astiStoppingTime_eq_succ_iff {Ω E : Type*} [Add E]
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) (c : ℝ) (L : ℕ) (x : Ω)
    {l : ℕ} (hl : l < L - 1) :
    astiStoppingTime h₀ f g c L x = l + 1 ↔
      (∀ j < l, c < g (resnetState h₀ f (j + 1) x) - g (resnetState h₀ f j x)) ∧
        g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x) ≤ c := by
  classical
  rw [astiStoppingTime_def]
  constructor
  · intro heq
    split_ifs at heq with hex
    · obtain ⟨k₀, hk₀, hc₀⟩ := hex
      let s := {k ∈ Finset.range (L - 1) |
        g (resnetState h₀ f (k + 1) x) - g (resnetState h₀ f k x) ≤ c}
      have hs : s.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨hk₀, hc₀⟩⟩
      have hmin_eq : s.min' hs = l := Nat.succ.inj heq
      have hmin_mem : s.min' hs ∈ s := Finset.min'_mem s hs
      rw [hmin_eq] at hmin_mem
      refine ⟨fun j hj ↦ ?_, (Finset.mem_filter.mp hmin_mem).2⟩
      refine lt_of_not_ge fun hle_j ↦ ?_
      have hj_mem : j ∈ s :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hj.trans hl), hle_j⟩
      have hle : s.min' hs ≤ j := Finset.min'_le s j hj_mem
      omega
    · omega
  · rintro ⟨hprev, hcurr⟩
    have hex : ∃ k ∈ Finset.range (L - 1),
        g (resnetState h₀ f (k + 1) x) - g (resnetState h₀ f k x) ≤ c :=
      ⟨l, Finset.mem_range.mpr hl, hcurr⟩
    split_ifs
    congr 1
    let s := {k ∈ Finset.range (L - 1) |
      g (resnetState h₀ f (k + 1) x) - g (resnetState h₀ f k x) ≤ c}
    have hs : s.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, hcurr⟩⟩
    refine le_antisymm
      (Finset.min'_le s l (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, hcurr⟩))
      (Finset.le_min' s hs l fun k hk ↦ ?_)
    refine le_of_not_gt fun hlt ↦ ?_
    exact not_lt_of_ge (Finset.mem_filter.mp hk).2 (hprev k hlt)

/-- Characterization of default exit at layer `L` (`1 ≤ L`) for `astiStoppingTime`:
`astiStoppingTime ... x = L` iff `g(h_{j+1}(x)) - g(h_j(x)) > c` for all `j < L - 1`. -/
theorem astiStoppingTime_eq_horizon_iff {Ω E : Type*} [Add E]
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) (c : ℝ) {L : ℕ} (hL : 1 ≤ L) (x : Ω) :
    astiStoppingTime h₀ f g c L x = L ↔
      ∀ j < L - 1, c < g (resnetState h₀ f (j + 1) x) - g (resnetState h₀ f j x) := by
  classical
  rw [astiStoppingTime_def]
  split_ifs with hex
  · obtain ⟨k₀, hk₀, hc₀⟩ := hex
    have hs : {k ∈ Finset.range (L - 1) |
        g (resnetState h₀ f (k + 1) x) - g (resnetState h₀ f k x) ≤ c}.Nonempty :=
      ⟨k₀, Finset.mem_filter.mpr ⟨hk₀, hc₀⟩⟩
    have hlt :
        {k ∈ Finset.range (L - 1) |
          g (resnetState h₀ f (k + 1) x) - g (resnetState h₀ f k x) ≤ c}.min' hs < L - 1 :=
      Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ hs)).1
    constructor
    · intro heq
      omega
    · intro hall
      exact False.elim (not_lt_of_ge hc₀ (hall k₀ (Finset.mem_range.mp hk₀)))
  · refine ⟨fun _ j hj ↦ ?_, fun _ ↦ rfl⟩
    refine lt_of_not_ge fun hle_j ↦ ?_
    exact hex ⟨j, Finset.mem_range.mpr hj, hle_j⟩

/-- Look-then-leap stopping-time validity: `astiStoppingTime`
is a valid `IsFiniteStoppingTime` with respect to the natural filtration `(ℱ_l)_{l=0}^L`,
because the decision to halt at layer `m = l + 1` depends only on `(h_0, ..., h_{l+1})`. -/
theorem isFiniteStoppingTime_astiStoppingTime {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    {g : E → ℝ} (hg : Measurable g) (c : ℝ) (L : ℕ) :
    IsFiniteStoppingTime (resnetFiltration h₀ f hh₀ hf) L (astiStoppingTime h₀ f g c L) := by
  rw [isFiniteStoppingTime_iff]
  refine ⟨fun x ↦ astiStoppingTime_le h₀ f g c L x, fun m hm ↦ ?_⟩
  have hstep_meas : ∀ j ≤ m,
      Measurable[resnetFiltration h₀ f hh₀ hf m]
        (fun x ↦ g (resnetState h₀ f j x)) := by
    intro j hj
    have hle : resnetFiltration h₀ f hh₀ hf j ≤ resnetFiltration h₀ f hh₀ hf m :=
      (resnetFiltration h₀ f hh₀ hf).mono hj
    exact hg.comp ((measurable_resnetState_filtration h₀ f hh₀ hf j).mono hle le_rfl)
  by_cases hL0 : L = 0
  · subst hL0
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    have heq : {x | astiStoppingTime h₀ f g c 0 x = 0} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact Nat.eq_zero_of_le_zero (astiStoppingTime_le h₀ f g c 0 x)
    rw [heq]
    exact @MeasurableSet.univ Ω (resnetFiltration h₀ f hh₀ hf 0)
  · have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr hL0
    rcases lt_or_eq_of_le hm with hm_lt | hm_eq
    · cases m with
      | zero =>
        have heq : {x | astiStoppingTime h₀ f g c L x = 0} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          have h1 := one_le_astiStoppingTime h₀ f g c hL1 x
          omega
        rw [heq]
        exact @MeasurableSet.empty Ω (resnetFiltration h₀ f hh₀ hf 0)
      | succ l =>
        have hl : l < L - 1 := by omega
        have heq :
            {x | astiStoppingTime h₀ f g c L x = l + 1} =
              (⋂ j ∈ Finset.range l,
                {x | c < g (resnetState h₀ f (j + 1) x) - g (resnetState h₀ f j x)}) ∩
              {x | g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x) ≤ c} := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range]
          exact astiStoppingTime_eq_succ_iff h₀ f g c L x hl
        rw [heq]
        refine MeasurableSet.inter ?_ ?_
        · refine Finset.measurableSet_biInter (Finset.range l) fun j hj ↦ ?_
          have hj_lt : j < l := Finset.mem_range.mp hj
          have hj1_le : j + 1 ≤ l + 1 := by omega
          have hj_le : j ≤ l + 1 := by omega
          exact measurableSet_lt measurable_const
            ((hstep_meas (j + 1) hj1_le).sub (hstep_meas j hj_le))
        · exact measurableSet_le
            ((hstep_meas (l + 1) le_rfl).sub (hstep_meas l (Nat.le_succ l))) measurable_const
    · cases hm_eq
      have heq :
          {x | astiStoppingTime h₀ f g c L x = L} =
            ⋂ j ∈ Finset.range (L - 1),
              {x | c < g (resnetState h₀ f (j + 1) x) - g (resnetState h₀ f j x)} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
        exact astiStoppingTime_eq_horizon_iff h₀ f g c hL1 x
      rw [heq]
      refine Finset.measurableSet_biInter (Finset.range (L - 1)) fun j hj ↦ ?_
      have hj_lt : j < L - 1 := Finset.mem_range.mp hj
      have hj1_le : j + 1 ≤ L := by omega
      have hj_le : j ≤ L := by omega
      exact measurableSet_lt measurable_const ((hstep_meas (j + 1) hj1_le).sub (hstep_meas j hj_le))

/-- Bridge of `isFiniteStoppingTime_astiStoppingTime` to
`ProbabilityTheory.IsAdmissibleStoppingTime`. -/
theorem isAdmissibleStoppingTime_astiStoppingTime {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    {g : E → ℝ} (hg : Measurable g) (c : ℝ) (L : ℕ) :
    ProbabilityTheory.IsAdmissibleStoppingTime (resnetFiltration h₀ f hh₀ hf) 0 L
      (fun x ↦ (astiStoppingTime h₀ f g c L x : WithTop ℕ)) :=
  isFiniteStoppingTime_iff_isAdmissibleStoppingTime.mp
    (isFiniteStoppingTime_astiStoppingTime h₀ f hh₀ hf hg c L)

/-- Monotonicity of `astiStoppingTime` with respect to the per-layer cost parameter `c`:
a larger cost penalty `c₁ ≤ c₂` triggers earlier or equal exit `τ_ASTI(c₂) ≤ τ_ASTI(c₁)`. -/
theorem astiStoppingTime_anti_cost {Ω E : Type*} [Add E]
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (L : ℕ) (x : Ω) :
    astiStoppingTime h₀ f g c₂ L x ≤ astiStoppingTime h₀ f g c₁ L x := by
  classical
  rw [astiStoppingTime_def, astiStoppingTime_def]
  split_ifs with h2 h1 h1
  · obtain ⟨k₁, hk₁, hc₁⟩ := h1
    let s1 := {l ∈ Finset.range (L - 1) |
      g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x) ≤ c₁}
    let s2 := {l ∈ Finset.range (L - 1) |
      g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x) ≤ c₂}
    have hs1 : s1.Nonempty := ⟨k₁, Finset.mem_filter.mpr ⟨hk₁, hc₁⟩⟩
    have hmem2 : s1.min' hs1 ∈ s2 := by
      have hmem1 := Finset.mem_filter.mp (Finset.min'_mem s1 hs1)
      exact Finset.mem_filter.mpr ⟨hmem1.1, hmem1.2.trans hc⟩
    exact Nat.add_le_add_right (Finset.min'_le s2 _ hmem2) 1
  · obtain ⟨k₂, hk₂, hc₂⟩ := h2
    have hs2 : {l ∈ Finset.range (L - 1) |
        g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x) ≤ c₂}.Nonempty :=
      ⟨k₂, Finset.mem_filter.mpr ⟨hk₂, hc₂⟩⟩
    have hlt :
        {l ∈ Finset.range (L - 1) |
          g (resnetState h₀ f (l + 1) x) - g (resnetState h₀ f l x) ≤ c₂}.min' hs2 < L - 1 :=
      Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ hs2)).1
    omega
  · obtain ⟨l, hl, hcond⟩ := h1
    exact False.elim (h2 ⟨l, hl, hcond.trans hc⟩)
  · exact le_rfl

/-- Argmax index `argmaxLogit z : Fin K` maximizing `z k` over `k : Fin K`. -/
noncomputable def argmaxLogit {K : ℕ} [NeZero K] (z : EuclideanSpace ℝ (Fin K)) : Fin K := by
  classical
  exact (Finset.exists_max_image Finset.univ (fun k : Fin K ↦ z k) Finset.univ_nonempty).choose

/-- Optimality property of `argmaxLogit`: `z j ≤ z (argmaxLogit z)` for every `j : Fin K`. -/
theorem le_argmaxLogit {K : ℕ} [NeZero K] (z : EuclideanSpace ℝ (Fin K)) (j : Fin K) :
    z j ≤ z (argmaxLogit z) := by
  classical
  exact (Finset.exists_max_image Finset.univ (fun k : Fin K ↦ z k)
    Finset.univ_nonempty).choose_spec.2 j (Finset.mem_univ j)

/-- ASTI predicted class label `ŷ = argmax(head(h_{τ_ASTI}))` returned at stopping depth
`τ_ASTI` (Algorithm 1, Steps 3(c) and 4). -/
noncomputable def astiPredict {Ω E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {K : ℕ} [NeZero K] (head : E →L[ℝ] EuclideanSpace ℝ (Fin K))
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) (c : ℝ) (L : ℕ) (x : Ω) : Fin K :=
  argmaxLogit (head (resnetState h₀ f (astiStoppingTime h₀ f g c L x) x))

/-- Definitional unfolding of `astiPredict`. -/
theorem astiPredict_def {Ω E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {K : ℕ} [NeZero K] (head : E →L[ℝ] EuclideanSpace ℝ (Fin K))
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) (c : ℝ) (L : ℕ) (x : Ω) :
    astiPredict head h₀ f g c L x =
      argmaxLogit (head (resnetState h₀ f (astiStoppingTime h₀ f g c L x) x)) :=
  rfl

/-- Logit maximality of `astiPredict`: the predicted class `astiPredict head h₀ f g c L x`
achieves at least the logit of every class `j : Fin K` at the ASTI stopping state. -/
theorem le_head_astiPredict {Ω E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {K : ℕ} [NeZero K] (head : E →L[ℝ] EuclideanSpace ℝ (Fin K))
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) (c : ℝ) (L : ℕ) (x : Ω) (j : Fin K) :
    head (resnetState h₀ f (astiStoppingTime h₀ f g c L x) x) j ≤
      head (resnetState h₀ f (astiStoppingTime h₀ f g c L x) x)
        (astiPredict head h₀ f g c L x) :=
  le_argmaxLogit _ j

end ASTIAlgorithm

/-! ### Non-degenerate intended-domain witness -/

section Witness

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

private noncomputable def fairBoolMeasureASTI : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance instIsProbabilityMeasureFairBoolASTI :
    IsProbabilityMeasure fairBoolMeasureASTI :=
  ⟨by
    simp only [fairBoolMeasureASTI, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem, Set.mem_univ, smul_eq_mul, mul_one, one_div,
      ENNReal.inv_two_add_inv_two]⟩

private noncomputable def astiWitnessInit : Bool → EuclideanSpace ℝ (Fin 2)
  | true => !₂[(1 : ℝ), (0 : ℝ)]
  | false => !₂[(0 : ℝ), (0 : ℝ)]

private noncomputable def astiWitnessRes (l : ℕ) (h : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if l = 0 then
    !₂[(1 - h 0) / 2, (1 - h 0) * 2]
  else
    (0 : EuclideanSpace ℝ (Fin 2))

private noncomputable def astiWitnessUtility (h : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  h 0 + h 1

private noncomputable def transformerWitnessInit : Bool → Matrix (Fin 2) (Fin 2) ℝ
  | true => Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
  | false => Matrix.of ![![0, 0], ![0, (1 : ℝ)]]

private noncomputable def transformerWitnessBlock (l : ℕ) (H : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  if l = 0 then (1 / 2 : ℝ) • H else H

/-- Non-degenerate intended-domain witness jointly instantiating the Transformer Frobenius
regularization framework (Section 8) and the ASTI stopping rule (Section 9) over the fair-coin
probability space on `Bool`:
1. `transformerDepthRegularizationLoss` is strictly positive (`5 / 8 > 0`) on
   `Matrix (Fin 2) (Fin 2) ℝ`.
2. For `L = 2` and `c = 1`, `astiStoppingTime` is an admissible stopping time exhibiting genuine
   input-adaptive early exit (`astiStoppingTime ... true = 1` vs `astiStoppingTime ... false = 2`),
   and `astiPredict` classifies `true` as class `0` and `false` as class `1`. -/
theorem exists_transformer_and_asti_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (hT₀ : Ω → Matrix (Fin 2) (Fin 2) ℝ)
      (block : ℕ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (h₀ : Ω → EuclideanSpace ℝ (Fin 2))
      (f : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
      (g : EuclideanSpace ℝ (Fin 2) → ℝ) (_ : Measurable g)
      (head : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (x₁ x₂ : Ω),
      0 < transformerDepthRegularizationLoss (polyDepthWeight 1) hT₀ block P 2 ∧
      IsFiniteStoppingTime (resnetFiltration h₀ f hh₀ hf) 2 (astiStoppingTime h₀ f g 1 2) ∧
      astiStoppingTime h₀ f g 1 2 x₁ = 1 ∧
      astiStoppingTime h₀ f g 1 2 x₂ = 2 ∧
      astiStoppingTime h₀ f g 1 2 x₁ ≠ astiStoppingTime h₀ f g 1 2 x₂ ∧
      astiPredict head h₀ f g 1 2 x₁ = (0 : Fin 2) ∧
      astiPredict head h₀ f g 1 2 x₂ = (1 : Fin 2) := by
  let : MeasurableSpace Bool := ⊤
  have hh₀ : Measurable astiWitnessInit := Measurable.of_discrete
  have hproj0 : Measurable (fun h : EuclideanSpace ℝ (Fin 2) ↦ h 0) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).continuous.measurable
  have hproj1 : Measurable (fun h : EuclideanSpace ℝ (Fin 2) ↦ h 1) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).continuous.measurable
  have hf : ∀ l, Measurable (astiWitnessRes l) := fun l ↦ by
    unfold astiWitnessRes
    split_ifs
    · have hvec : Measurable
          (fun h : EuclideanSpace ℝ (Fin 2) ↦ fun i : Fin 2 ↦
            if i = 0 then (1 - h 0) / 2 else (1 - h 0) * 2) :=
        Measurable.of_eval fun i ↦ by
          fin_cases i
          · exact (measurable_const.sub hproj0).div_const 2
          · exact (measurable_const.sub hproj0).mul_const 2
      have heq_fn :
          (fun h : EuclideanSpace ℝ (Fin 2) ↦
            (!₂[(1 - h 0) / 2, (1 - h 0) * 2] : EuclideanSpace ℝ (Fin 2))) =
          fun h ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
            (fun i : Fin 2 ↦ if i = 0 then (1 - h 0) / 2 else (1 - h 0) * 2) := by
        ext h i
        fin_cases i <;> rfl
      rw [heq_fn]
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.measurable.comp
        hvec
    · exact measurable_const
  have hg : Measurable astiWitnessUtility := hproj0.add hproj1
  let head : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have htau_true :
      astiStoppingTime astiWitnessInit astiWitnessRes astiWitnessUtility 1 2 true = 1 := by
    rw [astiStoppingTime_eq_succ_iff astiWitnessInit astiWitnessRes astiWitnessUtility 1 2 true
      (l := 0) (by omega)]
    refine ⟨fun j hj ↦ by omega, ?_⟩
    simp [resnetState_succ, astiWitnessInit, astiWitnessRes, astiWitnessUtility]
  have htau_false :
      astiStoppingTime astiWitnessInit astiWitnessRes astiWitnessUtility 1 2 false = 2 := by
    rw [astiStoppingTime_eq_horizon_iff astiWitnessInit astiWitnessRes astiWitnessUtility 1
      (by omega) false]
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [resnetState_succ, astiWitnessInit, astiWitnessRes, astiWitnessUtility]
    norm_num
  refine ⟨Bool, ⊤, fairBoolMeasureASTI, inferInstance,
    transformerWitnessInit, transformerWitnessBlock,
    astiWitnessInit, astiWitnessRes, hh₀, hf, astiWitnessUtility, hg, head,
    true, false, ?_,
    isFiniteStoppingTime_astiStoppingTime astiWitnessInit astiWitnessRes hh₀ hf hg 1 2,
    htau_true, htau_false, by omega, ?_, ?_⟩
  · rw [transformerDepthRegularizationLoss_eq_entrywise]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h0 :
        ∫ x, (∑ i : Fin 2, ∑ j : Fin 2,
          (transformerWitnessBlock 0 (transformerState transformerWitnessInit
            transformerWitnessBlock 0 x) i j -
            transformerState transformerWitnessInit transformerWitnessBlock 0 x i j) ^ 2)
          ∂fairBoolMeasureASTI = 1 / 4 := by
      rw [MeasureTheory.integral_fintype]
      · simp [Measure.real, fairBoolMeasureASTI, transformerWitnessBlock, transformerWitnessInit,
          Fin.sum_univ_two]
        norm_num
      · exact Integrable.of_finite
    have h1 :
        ∫ x, (∑ i : Fin 2, ∑ j : Fin 2,
          (transformerWitnessBlock 1 (transformerState transformerWitnessInit
            transformerWitnessBlock 1 x) i j -
            transformerState transformerWitnessInit transformerWitnessBlock 1 x i j) ^ 2)
          ∂fairBoolMeasureASTI = 0 := by
      simp [transformerWitnessBlock]
    rw [h0, h1, polyDepthWeight_def, polyDepthWeight_def]
    norm_num
  · have hle :=
      le_head_astiPredict head astiWitnessInit astiWitnessRes astiWitnessUtility 1 2 true 0
    rw [astiPredict_def, htau_true] at hle ⊢
    set idx := argmaxLogit (head (resnetState astiWitnessInit astiWitnessRes 1 true))
    rcases (by omega : idx.1 = 0 ∨ idx.1 = 1) with h0 | h1
    · exact Fin.ext h0
    · exfalso
      have hidx1 : idx = 1 := Fin.ext h1
      rw [hidx1] at hle
      simp [head, resnetState_succ, astiWitnessInit, astiWitnessRes] at hle
      norm_num at hle
  · have hle :=
      le_head_astiPredict head astiWitnessInit astiWitnessRes astiWitnessUtility 1 2 false 1
    rw [astiPredict_def, htau_false] at hle ⊢
    set idx := argmaxLogit (head (resnetState astiWitnessInit astiWitnessRes 2 false))
    rcases (by omega : idx.1 = 0 ∨ idx.1 = 1) with h0 | h1
    · exfalso
      have hidx0 : idx = 0 := Fin.ext h0
      rw [hidx0] at hle
      simp [head, resnetState_succ, astiWitnessInit, astiWitnessRes] at hle
      norm_num at hle
    · exact Fin.ext h1

end Witness

end Papers.arxiv_2506_16862

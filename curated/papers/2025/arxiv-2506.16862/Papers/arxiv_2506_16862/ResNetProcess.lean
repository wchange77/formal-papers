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

public import PaperLib.Probability.OptimalStopping.SnellEnvelope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Probability.Process.StoppedValue

/-!
# ResNet Forward Pass as a Sequential Decision Process

This module formalizes Sections 2, 3, and Section 4.1 (Assumptions A1–A2) of Qian Qi,
*"Optimal Depth of Neural Networks"* (`arXiv:2506.16862v1`).

We model the layer-by-layer forward pass of a Residual Network (ResNet) with fixed pre-trained
weights over an input probability space `(Ω, P)` taking values in a real normed space `E`
(such as `EuclideanSpace ℝ (Fin d)`):

* `resnetState`: recursive hidden-state trajectory `h_{l + 1}(x) = h_l(x) + f_l(h_l(x))` with
  measurability and strong measurability results (`measurable_resnetState`,
  `stronglyMeasurable_resnetState`).
* `resnetFiltration`: natural filtration `ℱ_l = σ(h_0, h_1, ..., h_l)` via
  `MeasureTheory.Filtration.natural`, strong adaptedness (`stronglyAdapted_resnetState`), and
  σ-finiteness (`sigmaFiniteFiltration_resnetFiltration`).
* `IsFiniteStoppingTime`: finite-horizon stopping times `τ : Ω → ℕ` bounded by `L` with
  `{x | τ x = l} ∈ ℱ_l`, bridged via `isFiniteStoppingTime_iff_isAdmissibleStoppingTime` to
  `ProbabilityTheory.IsAdmissibleStoppingTime`.
* `rewardProcess`: net stopping reward `Y_l(x) = g(h_l(x)) - c * l`, adaptedness
  (`stronglyAdapted_rewardProcess`), and measurability (`measurable_rewardProcess`).
* `IsBoundedUtility` and `HasCompactLipschitzTrajectory`: Assumptions A1 and A2, together with
  integrability of the utility, reward process, residual norm `‖f_l(h_l)‖`, and squared residual
  norm `‖f_l(h_l)‖^2`.
* `resnetSnellEnvelope` and `resnetOptimalStoppingTime`: finite-horizon Snell envelope and first
  optimal stopping time `min {l ≤ L | U_l = Y_l}`, with Bellman recursion, domination,
  characterization `U_l x ≤ Y_l x ↔ U_l x = Y_l x` (`resnetOptimalStoppingTime_eq_min_eq`), and
  expected-reward optimality (`isGreatest_expectedReward_resnetOptimalStoppingTime` and
  `isGreatest_expectedReward_isFiniteStoppingTime`).
* `markov_property_resnet` and `markov_property_resnet_eq_indicator`: Markov property of the
  ResNet hidden-state sequence showing that `P(h_{l + 1} ∈ A | ℱ_l)` equals
  `P(h_{l + 1} ∈ A | σ(h_l))` and coincides `P`-almost everywhere with `1_A(h_l + f_l(h_l))`.

## Main declarations

* `Papers.arxiv_2506_16862.resnetState`
* `Papers.arxiv_2506_16862.resnetFiltration`
* `Papers.arxiv_2506_16862.IsFiniteStoppingTime`
* `Papers.arxiv_2506_16862.isFiniteStoppingTime_iff_isAdmissibleStoppingTime`
* `Papers.arxiv_2506_16862.rewardProcess`
* `Papers.arxiv_2506_16862.IsBoundedUtility`
* `Papers.arxiv_2506_16862.HasCompactLipschitzTrajectory`
* `Papers.arxiv_2506_16862.integrable_rewardProcess_of_isBoundedUtility`
* `Papers.arxiv_2506_16862.integrable_utility_of_hasCompactLipschitzTrajectory`
* `Papers.arxiv_2506_16862.integrable_rewardProcess_of_hasCompactLipschitzTrajectory`
* `Papers.arxiv_2506_16862.integrable_norm_residual_of_hasCompactLipschitzTrajectory`
* `Papers.arxiv_2506_16862.integrable_norm_sq_residual_of_hasCompactLipschitzTrajectory`
* `Papers.arxiv_2506_16862.resnetSnellEnvelope`
* `Papers.arxiv_2506_16862.resnetOptimalStoppingTime`
* `Papers.arxiv_2506_16862.resnetOptimalStoppingTime_eq_min_eq`
* `Papers.arxiv_2506_16862.isGreatest_expectedReward_resnetOptimalStoppingTime`
* `Papers.arxiv_2506_16862.isGreatest_expectedReward_isFiniteStoppingTime`
* `Papers.arxiv_2506_16862.markov_property_resnet`
* `Papers.arxiv_2506_16862.markov_property_resnet_eq_indicator`

## Source correspondence

All labels and equation numbers below refer to `neurips_2025.tex`:

* Section 2.1 (`\eqref{eq:resnet}`): `resnetState`, `resnetState_def`, `resnetState_zero`,
  `resnetState_succ`, `resnetState_succ_eq_comp`, `measurable_resnetState`,
  `stronglyMeasurable_resnetState`.
* Section 2.2: `IsFiniteStoppingTime`, `isFiniteStoppingTime_def`,
  `isFiniteStoppingTime_iff`, `isFiniteStoppingTime_const`,
  `isFiniteStoppingTime_iff_isAdmissibleStoppingTime`.
* Section 2.2 (`\label{def:snell_envelope}`, `\eqref{eq:snell_base}`, `\eqref{eq:snell_step}`,
  `\eqref{eq:snell_rule}`): `resnetSnellEnvelope`, `resnetSnellEnvelope_def`,
  `resnetSnellEnvelope_self`, `resnetSnellEnvelope_of_lt`,
  `rewardProcess_le_resnetSnellEnvelope`, `resnetOptimalStoppingTime`,
  `resnetOptimalStoppingTime_def`, `isAdmissible_resnetOptimalStoppingTime`,
  `resnetOptimalStoppingTime_le`, `resnetOptimalStoppingTime_eq_min_eq`,
  `isGreatest_expectedReward_resnetOptimalStoppingTime`,
  `isGreatest_expectedReward_isFiniteStoppingTime`.
* Section 3.2 & Appendix A.1: `resnetFiltration`,
  `resnetFiltration_def`, `stronglyAdapted_resnetState`, `measurable_resnetState_filtration`,
  `comap_resnetState_le_resnetFiltration`, `sigmaFiniteFiltration_resnetFiltration`,
  `markov_property_resnet`, `markov_property_resnet_eq_indicator`.
* Section 3.3 (`\eqref{eq:reward_func}`): `rewardProcess`, `rewardProcess_def`,
  `rewardProcess_apply`, `measurable_rewardProcess`, `stronglyAdapted_rewardProcess`.
* Section 4.1 (`\textbf{A1.}`, `\textbf{A2.}`): `IsBoundedUtility`, `isBoundedUtility_def`,
  `isBoundedUtility_iff`, `HasCompactLipschitzTrajectory`, `hasCompactLipschitzTrajectory_def`,
  `hasCompactLipschitzTrajectory_iff`, `integrable_rewardProcess_of_isBoundedUtility`,
  `integrable_utility_of_hasCompactLipschitzTrajectory`,
  `integrable_rewardProcess_of_hasCompactLipschitzTrajectory`,
  `integrable_norm_residual_of_hasCompactLipschitzTrajectory`,
  `integrable_norm_sq_residual_of_hasCompactLipschitzTrajectory`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped MeasureTheory NNReal ENNReal ProbabilityTheory

namespace Papers.arxiv_2506_16862

/-! ### ResNet state evolution and natural filtration -/

section StateAndFiltration

/-- Hidden representation trajectory `(h_l)_{l ≥ 0}` of a Residual Network with initial
representation `h₀ : Ω → E` and layer residual functions `f : ℕ → E → E`, defined recursively
by `h_0(x) = h₀(x)` and `h_{l + 1}(x) = h_l(x) + f l (h_l(x))`. -/
def resnetState {Ω E : Type*} [Add E] (h₀ : Ω → E) (f : ℕ → E → E) : ℕ → Ω → E
  | 0 => h₀
  | l + 1 => fun x ↦ resnetState h₀ f l x + f l (resnetState h₀ f l x)

/-- Definitional characterization of `resnetState` by recursion on the layer index. -/
theorem resnetState_def {Ω E : Type*} [Add E] (h₀ : Ω → E) (f : ℕ → E → E) (l : ℕ) (x : Ω) :
    resnetState h₀ f l x = match l with
      | 0 => h₀ x
      | k + 1 => resnetState h₀ f k x + f k (resnetState h₀ f k x) := by
  cases l <;> rfl

/-- At layer `0`, `resnetState h₀ f 0` agrees pointwise with the initial representation `h₀`. -/
@[simp, grind =]
theorem resnetState_zero {Ω E : Type*} [Add E] (h₀ : Ω → E) (f : ℕ → E → E) (x : Ω) :
    resnetState h₀ f 0 x = h₀ x :=
  rfl

/-- At layer `l + 1`, `resnetState h₀ f (l + 1)` equals `h_l + f l h_l`. -/
@[simp, grind =]
theorem resnetState_succ {Ω E : Type*} [Add E] (h₀ : Ω → E) (f : ℕ → E → E) (l : ℕ) (x : Ω) :
    resnetState h₀ f (l + 1) x = resnetState h₀ f l x + f l (resnetState h₀ f l x) :=
  rfl

/-- Function-level recurrence expressing `resnetState h₀ f (l + 1)` as the composition of
`fun v ↦ v + f l v` with `resnetState h₀ f l`. -/
theorem resnetState_succ_eq_comp {Ω E : Type*} [Add E] (h₀ : Ω → E) (f : ℕ → E → E) (l : ℕ) :
    resnetState h₀ f (l + 1) = (fun v ↦ v + f l v) ∘ resnetState h₀ f l :=
  rfl

/-- Each layer state `resnetState h₀ f l` is measurable when `h₀` and every `f k` are measurable. -/
theorem measurable_resnetState {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (l : ℕ) :
    Measurable (resnetState h₀ f l) := by
  induction l with
  | zero => exact hh₀
  | succ k ih =>
    rw [resnetState_succ_eq_comp]
    exact (measurable_id.add (hf k)).comp ih

/-- Each layer state `resnetState h₀ f l` is strongly measurable when `h₀` and every `f k` are
measurable. -/
theorem stronglyMeasurable_resnetState {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (l : ℕ) :
    StronglyMeasurable (resnetState h₀ f l) :=
  (measurable_resnetState hh₀ hf l).stronglyMeasurable

/-- Natural filtration `ℱ_l = σ(h_0, h_1, ..., h_l)` generated by the ResNet hidden-state
process `resnetState h₀ f`. -/
def resnetFiltration {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) :
    Filtration ℕ mΩ :=
  Filtration.natural (resnetState h₀ f) (stronglyMeasurable_resnetState hh₀ hf)

/-- Definitional unfolding of `resnetFiltration` at layer `l`. -/
theorem resnetFiltration_def {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (l : ℕ) :
    resnetFiltration h₀ f hh₀ hf l =
      ⨆ j ≤ l, MeasurableSpace.comap (resnetState h₀ f j) inferInstance :=
  rfl

/-- The hidden-state process `resnetState h₀ f` is strongly adapted to its natural filtration
`resnetFiltration h₀ f hh₀ hf`. -/
theorem stronglyAdapted_resnetState {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) :
    StronglyAdapted (resnetFiltration h₀ f hh₀ hf) (resnetState h₀ f) :=
  Filtration.stronglyAdapted_natural (stronglyMeasurable_resnetState hh₀ hf)

/-- At each layer `l`, `resnetState h₀ f l` is measurable with respect to
`resnetFiltration h₀ f hh₀ hf l`. -/
theorem measurable_resnetState_filtration {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (l : ℕ) :
    Measurable[resnetFiltration h₀ f hh₀ hf l] (resnetState h₀ f l) :=
  (stronglyAdapted_resnetState h₀ f hh₀ hf l).measurable

/-- The σ-algebra `σ(h_l)` generated by the current state is contained in the history
σ-algebra `resnetFiltration h₀ f hh₀ hf l`. -/
theorem comap_resnetState_le_resnetFiltration {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (l : ℕ) :
    MeasurableSpace.comap (resnetState h₀ f l) inferInstance ≤
      resnetFiltration h₀ f hh₀ hf l :=
  (measurable_resnetState_filtration h₀ f hh₀ hf l).comap_le

/-- Any probability measure `P` is σ-finite with respect to `resnetFiltration`. -/
theorem sigmaFiniteFiltration_resnetFiltration {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) :
    SigmaFiniteFiltration P (resnetFiltration h₀ f hh₀ hf) :=
  inferInstance

end StateAndFiltration

/-! ### Finite-horizon stopping times -/

section StoppingTimes

/-- A finite-horizon stopping time `τ : Ω → ℕ` with horizon `L` with respect to a filtration
`ℱ` takes values in `{0, ..., L}` and satisfies `{x | τ x = l} ∈ ℱ l` for all `l ≤ L`. -/
def IsFiniteStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (L : ℕ) (τ : Ω → ℕ) : Prop :=
  (∀ x, τ x ≤ L) ∧ ∀ l ≤ L, MeasurableSet[ℱ l] {x | τ x = l}

/-- Definitional unfolding of `IsFiniteStoppingTime`. -/
theorem isFiniteStoppingTime_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (L : ℕ) (τ : Ω → ℕ) :
    IsFiniteStoppingTime ℱ L τ =
      ((∀ x, τ x ≤ L) ∧ ∀ l ≤ L, MeasurableSet[ℱ l] {x | τ x = l}) :=
  rfl

/-- Equivalence characterizing `IsFiniteStoppingTime` via range bound and level-set
measurability. -/
@[simp, grind =]
theorem isFiniteStoppingTime_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {L : ℕ} {τ : Ω → ℕ} :
    IsFiniteStoppingTime ℱ L τ ↔
      (∀ x, τ x ≤ L) ∧ ∀ l ≤ L, MeasurableSet[ℱ l] {x | τ x = l} :=
  Iff.rfl

/-- Any deterministic layer `k ≤ L` defines a valid finite stopping time with horizon `L`. -/
theorem isFiniteStoppingTime_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) {k L : ℕ} (hk : k ≤ L) :
    IsFiniteStoppingTime ℱ L (fun _ ↦ k) := by
  refine ⟨fun _ ↦ hk, fun l _ ↦ ?_⟩
  by_cases hkl : k = l
  · subst hkl; simp
  · have hemp : {x : Ω | k = l} = ∅ := by ext; simp [hkl]
    rw [hemp]
    exact @MeasurableSet.empty _ (ℱ l)

/-- Equivalence between `IsFiniteStoppingTime ℱ L τ` for `τ : Ω → ℕ` and
`ProbabilityTheory.IsAdmissibleStoppingTime ℱ 0 L (fun x ↦ (τ x : WithTop ℕ))`. -/
theorem isFiniteStoppingTime_iff_isAdmissibleStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {L : ℕ} {τ : Ω → ℕ} :
    IsFiniteStoppingTime ℱ L τ ↔
      ProbabilityTheory.IsAdmissibleStoppingTime ℱ 0 L (fun x ↦ (τ x : WithTop ℕ)) := by
  rw [isFiniteStoppingTime_iff, ProbabilityTheory.isAdmissibleStoppingTime_iff]
  constructor
  · rintro ⟨hbound, heq⟩
    refine ⟨fun l ↦ ?_, fun _ ↦ bot_le, fun x ↦ WithTop.coe_le_coe.mpr (hbound x)⟩
    change MeasurableSet[ℱ l] {ω : Ω | (τ ω : WithTop ℕ) ≤ (l : WithTop ℕ)}
    rcases le_or_gt l L with hlL | hLl
    · have hunion : {ω : Ω | (τ ω : WithTop ℕ) ≤ (l : WithTop ℕ)} =
          ⋃ k ∈ Finset.Iic l, {x : Ω | τ x = k} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Iic, exists_prop,
          exists_eq_right']
        exact WithTop.coe_le_coe
      rw [hunion]
      refine Finset.measurableSet_biUnion _ fun k hk ↦ ?_
      have hkl : k ≤ l := Finset.mem_Iic.mp hk
      exact ℱ.mono hkl _ (heq k (hkl.trans hlL))
    · have huniv : {ω : Ω | (τ ω : WithTop ℕ) ≤ (l : WithTop ℕ)} = Set.univ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact WithTop.coe_le_coe.mpr ((hbound x).trans hLl.le)
      rw [huniv]
      exact @MeasurableSet.univ _ (ℱ l)
  · rintro ⟨hstop, _, hbound⟩
    refine ⟨fun x ↦ WithTop.coe_le_coe.mp (hbound x), fun l _ ↦ ?_⟩
    have heq : {x : Ω | τ x = l} = {x : Ω | (τ x : WithTop ℕ) = (l : WithTop ℕ)} := by
      ext x
      simp
    rw [heq]
    exact hstop.measurableSet_eq l

private lemma isFiniteStoppingTime_untopA_of_isAdmissible {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {L : ℕ} {σ : Ω → WithTop ℕ}
    (hσ : ProbabilityTheory.IsAdmissibleStoppingTime ℱ 0 L σ) :
    IsFiniteStoppingTime ℱ L (fun x ↦ (σ x).untopA) ∧
      (fun x ↦ ((σ x).untopA : WithTop ℕ)) = σ := by
  have hcoe : (fun x ↦ ((σ x).untopA : WithTop ℕ)) = σ := by
    ext x
    have hne : σ x ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hσ.2.2 x)
    cases h : σ x with
    | top => exact absurd h hne
    | coe n => rfl
  refine ⟨isFiniteStoppingTime_iff_isAdmissibleStoppingTime.mpr ?_, hcoe⟩
  simpa only [hcoe] using hσ

end StoppingTimes

/-! ### Reward process and Assumptions A1–A2 -/

section RewardAndAssumptions

/-- Net reward process `Y_l(x) = g(h_l(x)) - c * l` for stopping at layer `l` with utility
function `g : E → ℝ` and per-layer computational cost `c : ℝ`. -/
def rewardProcess {Ω E : Type*} [Add E] (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) (c : ℝ)
    (l : ℕ) (x : Ω) : ℝ :=
  g (resnetState h₀ f l x) - c * (l : ℝ)

/-- Definitional unfolding of `rewardProcess`. -/
theorem rewardProcess_def {Ω E : Type*} [Add E] (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ)
    (c : ℝ) :
    rewardProcess h₀ f g c = fun l x ↦ g (resnetState h₀ f l x) - c * (l : ℝ) :=
  rfl

/-- Pointwise evaluation of `rewardProcess` at layer `l` and sample `x`. -/
@[simp, grind =]
theorem rewardProcess_apply {Ω E : Type*} [Add E] (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ)
    (c : ℝ) (l : ℕ) (x : Ω) :
    rewardProcess h₀ f g c l x = g (resnetState h₀ f l x) - c * (l : ℝ) :=
  rfl

/-- Each slice `rewardProcess h₀ f g c l` is measurable when `h₀`, all `f k`, and `g` are
measurable. -/
theorem measurable_rewardProcess {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (hg : Measurable g) (c : ℝ) (l : ℕ) :
    Measurable (rewardProcess h₀ f g c l) :=
  (hg.comp (measurable_resnetState hh₀ hf l)).sub measurable_const

/-- The reward process `rewardProcess h₀ f g c` is strongly adapted to `resnetFiltration`
whenever `h₀`, all `f k`, and `g` are measurable. -/
theorem stronglyAdapted_rewardProcess {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (hg : Measurable g) (c : ℝ) :
    StronglyAdapted (resnetFiltration h₀ f hh₀ hf) (rewardProcess h₀ f g c) := fun l ↦
  ((hg.comp (measurable_resnetState_filtration h₀ f hh₀ hf l)).sub
    measurable_const).stronglyMeasurable

/-- Assumption A1: the utility function `g : E → ℝ` is globally bounded between constants `gMin`
and `gMax`, i.e., `gMin ≤ g h ≤ gMax` for all `h : E`. -/
def IsBoundedUtility {E : Type*} (g : E → ℝ) (gMin gMax : ℝ) : Prop :=
  ∀ h : E, gMin ≤ g h ∧ g h ≤ gMax

/-- Definitional unfolding of `IsBoundedUtility`. -/
theorem isBoundedUtility_def {E : Type*} (g : E → ℝ) (gMin gMax : ℝ) :
    IsBoundedUtility g gMin gMax = (∀ h : E, gMin ≤ g h ∧ g h ≤ gMax) :=
  rfl

/-- Pointwise characterization of `IsBoundedUtility`. -/
@[simp, grind =]
theorem isBoundedUtility_iff {E : Type*} {g : E → ℝ} {gMin gMax : ℝ} :
    IsBoundedUtility g gMin gMax ↔ ∀ h : E, gMin ≤ g h ∧ g h ≤ gMax :=
  Iff.rfl

/-- Assumption A2: all hidden-state trajectories `(h_l(x))_{l ≥ 0}` remain inside a compact
subset `K ⊆ E`, and the utility function `g` is `Kg`-Lipschitz continuous on `K`. -/
def HasCompactLipschitzTrajectory {Ω E : Type*} [Add E] [TopologicalSpace E] [PseudoMetricSpace E]
    (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) (K : Set E) (Kg : NNReal) : Prop :=
  IsCompact K ∧ (∀ l x, resnetState h₀ f l x ∈ K) ∧ LipschitzOnWith Kg g K

/-- Definitional unfolding of `HasCompactLipschitzTrajectory`. -/
theorem hasCompactLipschitzTrajectory_def {Ω E : Type*} [Add E] [TopologicalSpace E]
    [PseudoMetricSpace E] (h₀ : Ω → E) (f : ℕ → E → E) (g : E → ℝ) (K : Set E) (Kg : NNReal) :
    HasCompactLipschitzTrajectory h₀ f g K Kg =
      (IsCompact K ∧ (∀ l x, resnetState h₀ f l x ∈ K) ∧ LipschitzOnWith Kg g K) :=
  rfl

/-- Characterization of `HasCompactLipschitzTrajectory`. -/
@[simp, grind =]
theorem hasCompactLipschitzTrajectory_iff {Ω E : Type*} [Add E] [TopologicalSpace E]
    [PseudoMetricSpace E] {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {K : Set E} {Kg : NNReal} :
    HasCompactLipschitzTrajectory h₀ f g K Kg ↔
      IsCompact K ∧ (∀ l x, resnetState h₀ f l x ∈ K) ∧ LipschitzOnWith Kg g K :=
  Iff.rfl

/-- Under Assumption A1 (`IsBoundedUtility`) and measurability of `h₀`, `f`, and `g`, each
slice `rewardProcess h₀ f g c l` is integrable with respect to `P`. -/
theorem integrable_rewardProcess_of_isBoundedUtility {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {gMin gMax : ℝ}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (hg : Measurable g)
    (hg_bdd : IsBoundedUtility g gMin gMax) (c : ℝ) (l : ℕ) :
    Integrable (rewardProcess h₀ f g c l) P := by
  refine Integrable.of_bound (measurable_rewardProcess hh₀ hf hg c l).aestronglyMeasurable
    (max |gMin| |gMax| + |c * (l : ℝ)|) (ae_of_all P fun x ↦ ?_)
  obtain ⟨hmin, hmax⟩ := hg_bdd (resnetState h₀ f l x)
  have hg_norm : ‖g (resnetState h₀ f l x)‖ ≤ max |gMin| |gMax| := by
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, hmax.trans ((le_abs_self gMax).trans (le_max_right _ _))⟩
    calc
      -max |gMin| |gMax| ≤ -|gMin| := neg_le_neg (le_max_left _ _)
      _ ≤ gMin := neg_abs_le gMin
      _ ≤ g (resnetState h₀ f l x) := hmin
  calc
    ‖rewardProcess h₀ f g c l x‖ = ‖g (resnetState h₀ f l x) - c * (l : ℝ)‖ := rfl
    _ ≤ ‖g (resnetState h₀ f l x)‖ + ‖c * (l : ℝ)‖ := norm_sub_le _ _
    _ ≤ max |gMin| |gMax| + |c * (l : ℝ)| := add_le_add hg_norm (Real.norm_eq_abs _).le

/-- Under Assumption A2 (`HasCompactLipschitzTrajectory`), the reward process is strongly adapted
to `resnetFiltration` without requiring global measurability of `g`. -/
theorem stronglyAdapted_rewardProcess_of_hasCompactLipschitzTrajectory {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {K : Set E}
    {Kg : NNReal} (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg) (c : ℝ) :
    StronglyAdapted (resnetFiltration h₀ f hh₀ hf) (rewardProcess h₀ f g c) := fun l ↦ by
  have hcomp :
      (fun x ↦ g (resnetState h₀ f l x)) =
        (K.domRestrict g) ∘ (fun x ↦ (⟨resnetState h₀ f l x, hA2.2.1 l x⟩ : K)) :=
    rfl
  have hg_meas : Measurable[resnetFiltration h₀ f hh₀ hf l] (fun x ↦ g (resnetState h₀ f l x)) := by
    rw [hcomp]
    exact (continuousOn_iff_continuous_domRestrict.mp hA2.2.2.continuousOn).measurable.comp
      ((measurable_resnetState_filtration h₀ f hh₀ hf l).subtype_mk)
  exact (hg_meas.sub measurable_const).stronglyMeasurable

/-- Under Assumption A2 (`HasCompactLipschitzTrajectory`), the utility `fun x ↦ g (h_l(x))` at
each layer `l` is integrable with respect to `P`. -/
theorem integrable_utility_of_hasCompactLipschitzTrajectory {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {K : Set E} {Kg : NNReal}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg) (l : ℕ) :
    Integrable (fun x ↦ g (resnetState h₀ f l x)) P := by
  by_cases hΩ : Nonempty Ω
  · obtain ⟨x₀⟩ := hΩ
    obtain ⟨hK, htraj, hlip⟩ := hA2
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    let v₀ : E := resnetState h₀ f 0 x₀
    have hv₀ : v₀ ∈ K := htraj 0 x₀
    have hcomp :
        (fun x ↦ g (resnetState h₀ f l x)) =
          (K.domRestrict g) ∘ (fun x ↦ (⟨resnetState h₀ f l x, htraj l x⟩ : K)) :=
      rfl
    have hmeas : Measurable (fun x ↦ g (resnetState h₀ f l x)) := by
      rw [hcomp]
      exact (continuousOn_iff_continuous_domRestrict.mp hlip.continuousOn).measurable.comp
        ((measurable_resnetState hh₀ hf l).subtype_mk)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (‖g v₀‖ + (Kg : ℝ) * (R + R))
      (ae_of_all P fun x ↦ ?_)
    have hdist : ‖g (resnetState h₀ f l x) - g v₀‖ ≤ (Kg : ℝ) * ‖resnetState h₀ f l x - v₀‖ := by
      simpa only [Real.dist_eq, dist_eq_norm] using
        hlip.dist_le_mul (resnetState h₀ f l x) (htraj l x) v₀ hv₀
    have hnorm_diff : ‖resnetState h₀ f l x - v₀‖ ≤ R + R :=
      (norm_sub_le _ _).trans (add_le_add (hR _ (htraj l x)) (hR _ hv₀))
    calc
      ‖g (resnetState h₀ f l x)‖
        = ‖(g (resnetState h₀ f l x) - g v₀) + g v₀‖ := by ring_nf
      _ ≤ ‖g (resnetState h₀ f l x) - g v₀‖ + ‖g v₀‖ := norm_add_le _ _
      _ ≤ (Kg : ℝ) * ‖resnetState h₀ f l x - v₀‖ + ‖g v₀‖ := add_le_add hdist le_rfl
      _ ≤ (Kg : ℝ) * (R + R) + ‖g v₀‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hnorm_diff Kg.coe_nonneg) le_rfl
      _ = ‖g v₀‖ + (Kg : ℝ) * (R + R) := add_comm _ _
  · let : IsEmpty Ω := not_nonempty_iff.mp hΩ
    rw [Measure.eq_zero_of_isEmpty P]
    exact integrable_zero_measure

/-- Under Assumption A2 (`HasCompactLipschitzTrajectory`), the reward process
`rewardProcess h₀ f g c l` is integrable with respect to `P` at every layer `l`. -/
theorem integrable_rewardProcess_of_hasCompactLipschitzTrajectory {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {K : Set E} {Kg : NNReal}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg) (c : ℝ) (l : ℕ) :
    Integrable (rewardProcess h₀ f g c l) P :=
  (integrable_utility_of_hasCompactLipschitzTrajectory P hh₀ hf hA2 l).sub (integrable_const _)

private lemma norm_residual_le_of_hasCompactLipschitzTrajectory {Ω E : Type*} [NormedAddCommGroup E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {K : Set E} {Kg : NNReal}
    (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ l x, ‖f l (resnetState h₀ f l x)‖ ≤ R := by
  obtain ⟨hK, htraj, _⟩ := hA2
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  refine ⟨max (B + B) 0, le_max_right _ _, fun l x ↦ ?_⟩
  have hres : f l (resnetState h₀ f l x) = resnetState h₀ f (l + 1) x - resnetState h₀ f l x :=
    eq_sub_of_add_eq' (resnetState_succ h₀ f l x).symm
  rw [hres]
  exact ((norm_sub_le _ _).trans (add_le_add (hB _ (htraj (l + 1) x)) (hB _ (htraj l x)))).trans
    (le_max_left _ _)

/-- Under Assumption A2 (`HasCompactLipschitzTrajectory`), the residual norm
`fun x ↦ ‖f l (h_l(x))‖` is integrable with respect to `P` at every layer `l`. -/
theorem integrable_norm_residual_of_hasCompactLipschitzTrajectory {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {K : Set E} {Kg : NNReal}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg) (l : ℕ) :
    Integrable (fun x ↦ ‖f l (resnetState h₀ f l x)‖) P := by
  obtain ⟨R, _, hR⟩ := norm_residual_le_of_hasCompactLipschitzTrajectory hA2
  have hmeas : Measurable (fun x ↦ ‖f l (resnetState h₀ f l x)‖) :=
    ((hf l).comp (measurable_resnetState hh₀ hf l)).norm
  refine Integrable.of_bound hmeas.aestronglyMeasurable R (ae_of_all P fun x ↦ ?_)
  simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hR l x

/-- Under Assumption A2 (`HasCompactLipschitzTrajectory`), the squared residual norm
`fun x ↦ ‖f l (h_l(x))‖ ^ 2` is integrable with respect to `P` at every layer `l`. -/
theorem integrable_norm_sq_residual_of_hasCompactLipschitzTrajectory {Ω E : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {K : Set E} {Kg : NNReal}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg) (l : ℕ) :
    Integrable (fun x ↦ ‖f l (resnetState h₀ f l x)‖ ^ 2) P := by
  obtain ⟨R, hR_nonneg, hR⟩ := norm_residual_le_of_hasCompactLipschitzTrajectory hA2
  have hmeas : Measurable (fun x ↦ ‖f l (resnetState h₀ f l x)‖ ^ 2) :=
    ((hf l).comp (measurable_resnetState hh₀ hf l)).norm.pow_const 2
  refine Integrable.of_bound hmeas.aestronglyMeasurable (R ^ 2) (ae_of_all P fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) hR_nonneg).mpr (hR l x)

end RewardAndAssumptions

/-! ### Finite-horizon Snell envelope and optimal stopping time -/

section SnellEnvelopeAndOptimalStopping

/-- Finite-horizon Snell envelope `(U_l)_{l=0}^L` of the ResNet reward process `rewardProcess`
with respect to the natural filtration `resnetFiltration` and probability measure `P`. -/
noncomputable def resnetSnellEnvelope {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (g : E → ℝ) (c : ℝ) (P : Measure Ω) (L l : ℕ) (x : Ω) : ℝ :=
  ProbabilityTheory.snellEnvelope (rewardProcess h₀ f g c)
    (resnetFiltration h₀ f hh₀ hf) P L l x

/-- Definitional unfolding of `resnetSnellEnvelope`. -/
theorem resnetSnellEnvelope_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (g : E → ℝ) (c : ℝ) (P : Measure Ω) (L l : ℕ) (x : Ω) :
    resnetSnellEnvelope h₀ f hh₀ hf g c P L l x =
      ProbabilityTheory.snellEnvelope (rewardProcess h₀ f g c)
        (resnetFiltration h₀ f hh₀ hf) P L l x :=
  rfl

/-- At the terminal horizon `L`, the Snell envelope `U_L` agrees pointwise with `Y_L`. -/
@[simp, grind =]
theorem resnetSnellEnvelope_self {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (g : E → ℝ) (c : ℝ) (P : Measure Ω) (L : ℕ) (x : Ω) :
    resnetSnellEnvelope h₀ f hh₀ hf g c P L L x = rewardProcess h₀ f g c L x :=
  ProbabilityTheory.snellEnvelope_self _ _ _ _ _

/-- Backward Bellman dynamic programming recursion `U_l = max(Y_l, E[U_{l+1} | ℱ_l])` for any
pre-horizon layer `l < L`. -/
theorem resnetSnellEnvelope_of_lt {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (g : E → ℝ) (c : ℝ) (P : Measure Ω) {L l : ℕ} (hl : l < L) (x : Ω) :
    resnetSnellEnvelope h₀ f hh₀ hf g c P L l x =
      max (rewardProcess h₀ f g c l x)
        (P[resnetSnellEnvelope h₀ f hh₀ hf g c P L (l + 1) |
          resnetFiltration h₀ f hh₀ hf l] x) :=
  ProbabilityTheory.snellEnvelope_of_lt _ _ _ hl x

/-- The Snell envelope pointwise majorizes the reward process: `Y_l(x) ≤ U_l(x)`. -/
theorem rewardProcess_le_resnetSnellEnvelope {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (g : E → ℝ) (c : ℝ) (P : Measure Ω) (L l : ℕ) (x : Ω) :
    rewardProcess h₀ f g c l x ≤ resnetSnellEnvelope h₀ f hh₀ hf g c P L l x :=
  ProbabilityTheory.le_snellEnvelope _ _ _ _ _ _

/-- Pointwise equivalence between `U_l(x) ≤ Y_l(x)` and `U_l(x) = Y_l(x)`, since
`Y_l(x) ≤ U_l(x)` everywhere. -/
theorem resnetSnellEnvelope_le_iff_eq {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (g : E → ℝ) (c : ℝ) (P : Measure Ω) (L l : ℕ) (x : Ω) :
    resnetSnellEnvelope h₀ f hh₀ hf g c P L l x ≤ rewardProcess h₀ f g c l x ↔
      resnetSnellEnvelope h₀ f hh₀ hf g c P L l x = rewardProcess h₀ f g c l x :=
  ⟨fun h ↦ le_antisymm h (rewardProcess_le_resnetSnellEnvelope h₀ f hh₀ hf g c P L l x),
    fun h ↦ h.le⟩

/-- First optimal stopping time `τ^* = min {l ∈ {0, ..., L} | U_l = Y_l}` for the finite-horizon
ResNet optimal stopping problem. -/
noncomputable def resnetOptimalStoppingTime {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (g : E → ℝ) (c : ℝ) (P : Measure Ω) (L : ℕ) (x : Ω) : WithTop ℕ :=
  ProbabilityTheory.firstOptimalStoppingTime (rewardProcess h₀ f g c)
    (resnetFiltration h₀ f hh₀ hf) P L 0 x

/-- Definitional unfolding of `resnetOptimalStoppingTime`. -/
theorem resnetOptimalStoppingTime_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (g : E → ℝ) (c : ℝ) (P : Measure Ω) (L : ℕ) (x : Ω) :
    resnetOptimalStoppingTime h₀ f hh₀ hf g c P L x =
      ProbabilityTheory.firstOptimalStoppingTime (rewardProcess h₀ f g c)
        (resnetFiltration h₀ f hh₀ hf) P L 0 x :=
  rfl

/-- `resnetOptimalStoppingTime` is an admissible stopping time on `[0, L]` with respect to
`resnetFiltration`. -/
theorem isAdmissible_resnetOptimalStoppingTime {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (g : E → ℝ) (hg : Measurable g) (c : ℝ) (P : Measure Ω) (L : ℕ) :
    ProbabilityTheory.IsAdmissibleStoppingTime (resnetFiltration h₀ f hh₀ hf) 0 L
      (resnetOptimalStoppingTime h₀ f hh₀ hf g c P L) :=
  ProbabilityTheory.isAdmissibleStoppingTime_firstOptimalStoppingTime (Nat.zero_le L)
    (fun k _ ↦ stronglyAdapted_rewardProcess hh₀ hf hg c k)

/-- `resnetOptimalStoppingTime` is pointwise bounded above by the horizon `L`. -/
theorem resnetOptimalStoppingTime_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (g : E → ℝ) (c : ℝ) (P : Measure Ω) (L : ℕ) (x : Ω) :
    resnetOptimalStoppingTime h₀ f hh₀ hf g c P L x ≤ (L : WithTop ℕ) :=
  ProbabilityTheory.firstOptimalStoppingTime_le _ _ _ (Nat.zero_le L) x

/-- Characterization of `resnetOptimalStoppingTime` as the minimum of
`{l ∈ Finset.Icc 0 L | U_l(x) = Y_l(x)}` coerced to `WithTop ℕ`, using `U_l(x) ≤ Y_l(x) ↔
U_l(x) = Y_l(x)`. -/
theorem resnetOptimalStoppingTime_eq_min_eq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (g : E → ℝ) (c : ℝ) (P : Measure Ω) (L : ℕ) (x : Ω) :
    resnetOptimalStoppingTime h₀ f hh₀ hf g c P L x =
      ((({l ∈ Finset.Icc 0 L |
        resnetSnellEnvelope h₀ f hh₀ hf g c P L l x = rewardProcess h₀ f g c l x}).min'
        ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le L, le_rfl⟩,
          resnetSnellEnvelope_self h₀ f hh₀ hf g c P L x⟩⟩ : ℕ) : WithTop ℕ) := by
  classical
  rw [resnetOptimalStoppingTime_def, ProbabilityTheory.firstOptimalStoppingTime_def]
  simp only [Nat.zero_le, ↓reduceDIte]
  let s₁ : Finset ℕ := {l ∈ Finset.Icc 0 L |
    ProbabilityTheory.snellEnvelope (rewardProcess h₀ f g c)
      (resnetFiltration h₀ f hh₀ hf) P L l x ≤ rewardProcess h₀ f g c l x}
  let s₂ : Finset ℕ := {l ∈ Finset.Icc 0 L |
    resnetSnellEnvelope h₀ f hh₀ hf g c P L l x = rewardProcess h₀ f g c l x}
  have hs₁ : s₁.Nonempty := ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le L, le_rfl⟩,
    (ProbabilityTheory.snellEnvelope_self _ _ _ _ _).le⟩⟩
  have hs₂ : s₂.Nonempty := ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le L, le_rfl⟩,
    resnetSnellEnvelope_self h₀ f hh₀ hf g c P L x⟩⟩
  have hfilt : s₁ = s₂ :=
    Finset.filter_congr fun l _ ↦ resnetSnellEnvelope_le_iff_eq h₀ f hh₀ hf g c P L l x
  change ((s₁.min' hs₁ : ℕ) : WithTop ℕ) = ((s₂.min' hs₂ : ℕ) : WithTop ℕ)
  congr 1
  refine le_antisymm
    (Finset.le_min' s₂ hs₂ (s₁.min' hs₁) fun k hk ↦ Finset.min'_le s₁ k (hfilt ▸ hk))
    (Finset.le_min' s₁ hs₁ (s₂.min' hs₂) fun k hk ↦ Finset.min'_le s₂ k (hfilt.symm ▸ hk))

/-- The expected stopped reward at `resnetOptimalStoppingTime` equals the expected initial Snell
envelope `∫ x, U_0(x) ∂P`. -/
theorem expectedReward_resnetOptimalStoppingTime_eq {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (g : E → ℝ) (hg : Measurable g) (c : ℝ) (L : ℕ)
    (hY_int : ∀ l ≤ L, Integrable (rewardProcess h₀ f g c l) P) :
    ∫ x, MeasureTheory.stoppedValue (rewardProcess h₀ f g c)
      (resnetOptimalStoppingTime h₀ f hh₀ hf g c P L) x ∂P =
      ∫ x, resnetSnellEnvelope h₀ f hh₀ hf g c P L 0 x ∂P :=
  (ProbabilityTheory.integral_snellEnvelope_eq_stoppedValue_firstOptimalStoppingTime
    (Nat.zero_le L) (fun k _ ↦ stronglyAdapted_rewardProcess hh₀ hf hg c k) hY_int).symm

/-- `resnetOptimalStoppingTime` attains the maximum expected reward over all admissible stopping
times in `[0, L]`. -/
theorem isGreatest_expectedReward_resnetOptimalStoppingTime {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (g : E → ℝ) (hg : Measurable g) (c : ℝ) (L : ℕ)
    (hY_int : ∀ l ≤ L, Integrable (rewardProcess h₀ f g c l) P) :
    IsGreatest
      ((fun τ ↦ ∫ x, MeasureTheory.stoppedValue (rewardProcess h₀ f g c) τ x ∂P) ''
        {τ | ProbabilityTheory.IsAdmissibleStoppingTime
          (resnetFiltration h₀ f hh₀ hf) 0 L τ})
      (∫ x, MeasureTheory.stoppedValue (rewardProcess h₀ f g c)
        (resnetOptimalStoppingTime h₀ f hh₀ hf g c P L) x ∂P) := by
  rw [expectedReward_resnetOptimalStoppingTime_eq P h₀ f hh₀ hf g hg c L hY_int]
  exact ProbabilityTheory.isGreatest_integral_stoppedValue (Nat.zero_le L)
    (fun k _ ↦ stronglyAdapted_rewardProcess hh₀ hf hg c k) hY_int

/-- The untopped optimal stopping time attains the maximum expected reward `E[g(h_τ) - c * τ]`
over all `ℕ`-valued finite stopping times `τ` satisfying `IsFiniteStoppingTime`. -/
theorem isGreatest_expectedReward_isFiniteStoppingTime {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (g : E → ℝ) (hg : Measurable g) (c : ℝ) (L : ℕ)
    (hY_int : ∀ l ≤ L, Integrable (rewardProcess h₀ f g c l) P) :
    IsGreatest
      ((fun τ : Ω → ℕ ↦ ∫ x, rewardProcess h₀ f g c (τ x) x ∂P) ''
        {τ | IsFiniteStoppingTime (resnetFiltration h₀ f hh₀ hf) L τ})
      (∫ x, rewardProcess h₀ f g c
        ((resnetOptimalStoppingTime h₀ f hh₀ hf g c P L x).untopA) x ∂P) := by
  have hadm := isAdmissible_resnetOptimalStoppingTime h₀ f hh₀ hf g hg c P L
  obtain ⟨hfin_opt, hcoe_opt⟩ := isFiniteStoppingTime_untopA_of_isAdmissible hadm
  have hgreat := isGreatest_expectedReward_resnetOptimalStoppingTime P h₀ f hh₀ hf g hg c L hY_int
  have hval_opt :
      (∫ x, rewardProcess h₀ f g c
        ((resnetOptimalStoppingTime h₀ f hh₀ hf g c P L x).untopA) x ∂P) =
      (∫ x, MeasureTheory.stoppedValue (rewardProcess h₀ f g c)
        (resnetOptimalStoppingTime h₀ f hh₀ hf g c P L) x ∂P) := by
    have hfun :
        (fun x ↦ rewardProcess h₀ f g c
          ((resnetOptimalStoppingTime h₀ f hh₀ hf g c P L x).untopA) x) =
        MeasureTheory.stoppedValue (rewardProcess h₀ f g c)
          (resnetOptimalStoppingTime h₀ f hh₀ hf g c P L) := by
      ext x
      have hx :
          resnetOptimalStoppingTime h₀ f hh₀ hf g c P L x =
            ((resnetOptimalStoppingTime h₀ f hh₀ hf g c P L x).untopA : WithTop ℕ) :=
        (congrFun hcoe_opt x).symm
      exact (MeasureTheory.stoppedValue_of_eq hx).symm
    rw [hfun]
  rw [hval_opt]
  refine ⟨⟨_, hfin_opt, hval_opt⟩, ?_⟩
  rintro y ⟨τ, hτ, rfl⟩
  dsimp only
  have hτ_adm :
      ProbabilityTheory.IsAdmissibleStoppingTime (resnetFiltration h₀ f hh₀ hf) 0 L
        (fun x ↦ (τ x : WithTop ℕ)) :=
    isFiniteStoppingTime_iff_isAdmissibleStoppingTime.mp hτ
  exact hgreat.2 ⟨_, hτ_adm, rfl⟩

/-- Under Assumption A1 (`IsBoundedUtility`), `resnetOptimalStoppingTime` attains the maximum
expected reward over all finite stopping times `τ` satisfying `IsFiniteStoppingTime`. -/
theorem isGreatest_expectedReward_isFiniteStoppingTime_of_isBoundedUtility {Ω E : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {gMin gMax : ℝ}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l)) (hg : Measurable g)
    (hg_bdd : IsBoundedUtility g gMin gMax) (c : ℝ) (L : ℕ) :
    IsGreatest
      ((fun τ : Ω → ℕ ↦ ∫ x, rewardProcess h₀ f g c (τ x) x ∂P) ''
        {τ | IsFiniteStoppingTime (resnetFiltration h₀ f hh₀ hf) L τ})
      (∫ x, rewardProcess h₀ f g c
        ((resnetOptimalStoppingTime h₀ f hh₀ hf g c P L x).untopA) x ∂P) :=
  isGreatest_expectedReward_isFiniteStoppingTime P h₀ f hh₀ hf g hg c L
    (fun l _ ↦ integrable_rewardProcess_of_isBoundedUtility P hh₀ hf hg hg_bdd c l)

/-- Under Assumption A2 (`HasCompactLipschitzTrajectory`), `resnetOptimalStoppingTime` is an
admissible stopping time on `[0, L]` without requiring global measurability of `g`. -/
theorem isAdmissible_resnetOptimalStoppingTime_of_hasCompactLipschitzTrajectory {Ω E : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {K : Set E}
    {Kg : NNReal} (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg) (c : ℝ) (P : Measure Ω) (L : ℕ) :
    ProbabilityTheory.IsAdmissibleStoppingTime (resnetFiltration h₀ f hh₀ hf) 0 L
      (resnetOptimalStoppingTime h₀ f hh₀ hf g c P L) :=
  ProbabilityTheory.isAdmissibleStoppingTime_firstOptimalStoppingTime (Nat.zero_le L)
    (fun k _ ↦ stronglyAdapted_rewardProcess_of_hasCompactLipschitzTrajectory hh₀ hf hA2 c k)

/-- Under Assumption A2 (`HasCompactLipschitzTrajectory`), `resnetOptimalStoppingTime` attains the
maximum expected reward over all finite stopping times `τ` satisfying `IsFiniteStoppingTime`. -/
theorem isGreatest_expectedReward_isFiniteStoppingTime_of_hasCompactLipschitzTrajectory
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {h₀ : Ω → E} {f : ℕ → E → E} {g : E → ℝ} {K : Set E} {Kg : NNReal}
    (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (hA2 : HasCompactLipschitzTrajectory h₀ f g K Kg) (c : ℝ) (L : ℕ) :
    IsGreatest
      ((fun τ : Ω → ℕ ↦ ∫ x, rewardProcess h₀ f g c (τ x) x ∂P) ''
        {τ | IsFiniteStoppingTime (resnetFiltration h₀ f hh₀ hf) L τ})
      (∫ x, rewardProcess h₀ f g c
        ((resnetOptimalStoppingTime h₀ f hh₀ hf g c P L x).untopA) x ∂P) := by
  have hadm :=
    isAdmissible_resnetOptimalStoppingTime_of_hasCompactLipschitzTrajectory hh₀ hf hA2 c P L
  obtain ⟨hfin_opt, hcoe_opt⟩ := isFiniteStoppingTime_untopA_of_isAdmissible hadm
  have hY_meas : ∀ k ≤ L, StronglyMeasurable[resnetFiltration h₀ f hh₀ hf k]
      (rewardProcess h₀ f g c k) :=
    fun k _ ↦ stronglyAdapted_rewardProcess_of_hasCompactLipschitzTrajectory hh₀ hf hA2 c k
  have hY_int : ∀ k ≤ L, Integrable (rewardProcess h₀ f g c k) P :=
    fun k _ ↦ integrable_rewardProcess_of_hasCompactLipschitzTrajectory P hh₀ hf hA2 c k
  have hgreat := ProbabilityTheory.isGreatest_integral_stoppedValue (Nat.zero_le L) hY_meas hY_int
  have heq_snell :
      ∫ x, MeasureTheory.stoppedValue (rewardProcess h₀ f g c)
        (resnetOptimalStoppingTime h₀ f hh₀ hf g c P L) x ∂P =
        ∫ x, resnetSnellEnvelope h₀ f hh₀ hf g c P L 0 x ∂P :=
    (ProbabilityTheory.integral_snellEnvelope_eq_stoppedValue_firstOptimalStoppingTime
      (Nat.zero_le L) hY_meas hY_int).symm
  have hval_opt :
      (∫ x, rewardProcess h₀ f g c
        ((resnetOptimalStoppingTime h₀ f hh₀ hf g c P L x).untopA) x ∂P) =
      (∫ x, resnetSnellEnvelope h₀ f hh₀ hf g c P L 0 x ∂P) := by
    have hfun :
        (fun x ↦ rewardProcess h₀ f g c
          ((resnetOptimalStoppingTime h₀ f hh₀ hf g c P L x).untopA) x) =
        MeasureTheory.stoppedValue (rewardProcess h₀ f g c)
          (resnetOptimalStoppingTime h₀ f hh₀ hf g c P L) := by
      ext x
      have hx :
          resnetOptimalStoppingTime h₀ f hh₀ hf g c P L x =
            ((resnetOptimalStoppingTime h₀ f hh₀ hf g c P L x).untopA : WithTop ℕ) :=
        (congrFun hcoe_opt x).symm
      exact (MeasureTheory.stoppedValue_of_eq hx).symm
    rw [hfun, heq_snell]
  rw [hval_opt]
  refine ⟨⟨_, hfin_opt, hval_opt⟩, ?_⟩
  rintro y ⟨τ, hτ, rfl⟩
  dsimp only
  exact hgreat.2 ⟨_, isFiniteStoppingTime_iff_isAdmissibleStoppingTime.mp hτ, rfl⟩

end SnellEnvelopeAndOptimalStopping

/-! ### Markov property of the ResNet hidden-state process -/

section MarkovProperty

/-- Conditional probability that `h_{l + 1} ∈ A` given either `resnetFiltration l` or `σ(h_l)`
equals the deterministic indicator `1_A(h_l + f_l(h_l))` `P`-almost everywhere. -/
theorem markov_property_resnet_eq_indicator {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (l : ℕ) {A : Set E} (hA : MeasurableSet A) :
    P[Set.indicator (resnetState h₀ f (l + 1) ⁻¹' A) (fun _ ↦ (1 : ℝ)) |
      resnetFiltration h₀ f hh₀ hf l] =ᵐ[P]
      (fun x ↦ Set.indicator A (fun _ ↦ (1 : ℝ))
        (resnetState h₀ f l x + f l (resnetState h₀ f l x))) ∧
    P[Set.indicator (resnetState h₀ f (l + 1) ⁻¹' A) (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap (resnetState h₀ f l) inferInstance] =ᵐ[P]
      (fun x ↦ Set.indicator A (fun _ ↦ (1 : ℝ))
        (resnetState h₀ f l x + f l (resnetState h₀ f l x))) := by
  let indFun : Ω → ℝ := fun x ↦
    Set.indicator A (fun _ ↦ (1 : ℝ)) (resnetState h₀ f l x + f l (resnetState h₀ f l x))
  have hpre : Set.indicator (resnetState h₀ f (l + 1) ⁻¹' A) (fun _ ↦ (1 : ℝ)) = indFun := by
    ext x
    rfl
  have hφ : Measurable (fun v : E ↦ Set.indicator A (fun _ ↦ (1 : ℝ)) (v + f l v)) :=
    (measurable_const.indicator hA).comp (measurable_id.add (hf l))
  have hcomap_meas :
      StronglyMeasurable[MeasurableSpace.comap (resnetState h₀ f l) inferInstance] indFun :=
    (hφ.comp (comap_measurable (resnetState h₀ f l))).stronglyMeasurable
  have hfilt_meas : StronglyMeasurable[resnetFiltration h₀ f hh₀ hf l] indFun :=
    hcomap_meas.mono (comap_resnetState_le_resnetFiltration h₀ f hh₀ hf l)
  have hind_int : Integrable indFun P := by
    refine Integrable.of_bound
      (hφ.comp (measurable_resnetState hh₀ hf l)).aestronglyMeasurable 1 (ae_of_all P fun x ↦ ?_)
    by_cases hx : resnetState h₀ f l x + f l (resnetState h₀ f l x) ∈ A
    · simp [indFun, hx]
    · simp [indFun, hx]
  have hle_comap :
      MeasurableSpace.comap (resnetState h₀ f l) inferInstance ≤ ‹MeasurableSpace Ω› :=
    (measurable_resnetState hh₀ hf l).comap_le
  have hle_filt : resnetFiltration h₀ f hh₀ hf l ≤ ‹MeasurableSpace Ω› :=
    (resnetFiltration h₀ f hh₀ hf).le l
  rw [hpre]
  refine ⟨EventuallyEq.of_eq ?_, EventuallyEq.of_eq ?_⟩
  · exact condExp_of_stronglyMeasurable hle_filt hfilt_meas hind_int
  · exact condExp_of_stronglyMeasurable hle_comap hcomap_meas hind_int

/-- Markov property of the ResNet hidden-state sequence: for any layer `l` and any Borel set
`A ⊆ E`, the conditional probability of `h_{l + 1} ∈ A` given the full history
`resnetFiltration l` equals the conditional probability given only the current state `σ(h_l)`
`P`-almost everywhere. -/
theorem markov_property_resnet {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (h₀ : Ω → E) (f : ℕ → E → E) (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
    (l : ℕ) {A : Set E} (hA : MeasurableSet A) :
    P[Set.indicator (resnetState h₀ f (l + 1) ⁻¹' A) (fun _ ↦ (1 : ℝ)) |
      resnetFiltration h₀ f hh₀ hf l] =ᵐ[P]
    P[Set.indicator (resnetState h₀ f (l + 1) ⁻¹' A) (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap (resnetState h₀ f l) inferInstance] := by
  obtain ⟨hfilt, hcomap⟩ := markov_property_resnet_eq_indicator P h₀ f hh₀ hf l hA
  exact hfilt.trans hcomap.symm

end MarkovProperty

/-! ### Intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private noncomputable def witnessMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance : IsProbabilityMeasure witnessMeasure :=
  ⟨by
    simp only [witnessMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem, Set.mem_univ, smul_eq_mul, mul_one, one_div,
      ENNReal.inv_two_add_inv_two]⟩

private noncomputable def witnessH0 (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if b then !₂[1, 0] else !₂[0, 1]

private noncomputable def witnessResidual (_ : ℕ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  -v

private noncomputable def witnessUtility (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  min 2 ‖v‖

/-- Non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` with fair-coin input space `Bool`:
constructs a non-constant initial state `h₀`, non-zero residual maps `f`, compact closed ball `K`,
and Lipschitz bounded utility `g` satisfying both Assumptions A1 (`IsBoundedUtility`) and A2
(`HasCompactLipschitzTrajectory`), `IsFiniteStoppingTime`, and optimal stopping attainment. -/
theorem exists_resnetProcess_witness :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (h₀ : Bool → EuclideanSpace ℝ (Fin 2))
      (f : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (hh₀ : Measurable h₀) (hf : ∀ l, Measurable (f l))
      (g : EuclideanSpace ℝ (Fin 2) → ℝ) (K : Set (EuclideanSpace ℝ (Fin 2))),
      h₀ true ≠ h₀ false ∧
      f 0 (h₀ true) ≠ 0 ∧
      IsBoundedUtility g 0 2 ∧
      HasCompactLipschitzTrajectory h₀ f g K 1 ∧
      P[Set.indicator (resnetState h₀ f 1 ⁻¹' K) (fun _ ↦ (1 : ℝ)) |
        resnetFiltration h₀ f hh₀ hf 0] =ᵐ[P]
      P[Set.indicator (resnetState h₀ f 1 ⁻¹' K) (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap (resnetState h₀ f 0) inferInstance] ∧
      ∃ τ : Bool → ℕ, IsFiniteStoppingTime (resnetFiltration h₀ f hh₀ hf) 1 τ ∧
        IsGreatest
          ((fun σ : Bool → ℕ ↦ ∫ x, rewardProcess h₀ f g 1 (σ x) x ∂P) ''
            {σ | IsFiniteStoppingTime (resnetFiltration h₀ f hh₀ hf) 1 σ})
          (∫ x, rewardProcess h₀ f g 1 (τ x) x ∂P) := by
  have hh₀ : Measurable witnessH0 := Measurable.of_discrete
  have hf : ∀ l, Measurable (witnessResidual l) := fun _ ↦ continuous_neg.measurable
  have hne_h0 : witnessH0 true ≠ witnessH0 false := by
    intro heq
    have h0 : witnessH0 true 0 = witnessH0 false 0 := congrArg (fun v ↦ v 0) heq
    norm_num [witnessH0] at h0
  have hne_f0 : witnessResidual 0 (witnessH0 true) ≠ 0 := by
    intro heq
    have h0 : witnessResidual 0 (witnessH0 true) 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
      congrArg (fun v ↦ v 0) heq
    norm_num [witnessResidual, witnessH0] at h0
  have hbdd : IsBoundedUtility witnessUtility 0 2 := fun v ↦
    ⟨le_min (by norm_num) (norm_nonneg v), min_le_left _ _⟩
  have hstate_norm : ∀ l b, ‖resnetState witnessH0 witnessResidual l b‖ ≤ 1 := by
    intro l b
    induction l with
    | zero =>
      cases b <;> simp [witnessH0, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    | succ k _ =>
      simp [resnetState_succ, witnessResidual]
  have hA2 : HasCompactLipschitzTrajectory witnessH0 witnessResidual witnessUtility
      (Metric.closedBall 0 1) 1 := by
    refine ⟨isCompact_closedBall 0 1,
      fun l b ↦ (mem_closedBall_zero_iff).mpr (hstate_norm l b), ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    have hu2 : ‖u‖ ≤ 2 := (mem_closedBall_zero_iff.mp hu).trans (by norm_num)
    have hv2 : ‖v‖ ≤ 2 := (mem_closedBall_zero_iff.mp hv).trans (by norm_num)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, witnessUtility, min_eq_right hu2,
      min_eq_right hv2]
    exact (abs_norm_sub_norm_le u v).trans_eq (dist_eq_norm u v).symm
  have hmarkov := markov_property_resnet witnessMeasure witnessH0 witnessResidual hh₀ hf 0
    (measurableSet_closedBall : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
  have hadm := isAdmissible_resnetOptimalStoppingTime_of_hasCompactLipschitzTrajectory
    hh₀ hf hA2 1 witnessMeasure 1
  obtain ⟨hfin, _⟩ := isFiniteStoppingTime_untopA_of_isAdmissible hadm
  have hgreat := isGreatest_expectedReward_isFiniteStoppingTime_of_hasCompactLipschitzTrajectory
    witnessMeasure hh₀ hf hA2 1 1
  exact ⟨witnessMeasure, inferInstance, witnessH0, witnessResidual, hh₀, hf, witnessUtility,
    Metric.closedBall 0 1, hne_h0, hne_f0, hbdd, hA2, hmarkov, ⟨_, hfin, hgreat⟩⟩

end Witnesses

end Papers.arxiv_2506_16862

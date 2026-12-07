module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirmehdi Jafari Fesharaki, Mohammadamin
   Rami, Aslan Tchamkerten, "Effective Context in Transformers: An Analysis of Fragmentation and
   Tokenization", arXiv:2605.13485 (v1), https://arxiv.org/abs/2605.13485. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.MarkovChain
public import PaperLib.Statistics.TimeSeries.Cyclostationary
public import PaperLib.Probability.Ergodic.StationaryProcess
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Dynamics.BirkhoffSum.Average

/-!
# Background Definitions, Finite-Context Predictors, and Log-Loss Optimality

Formalizes Section 2 (`sec:background`) of `arXiv:2605.13485v1` (*Effective Context in
Transformers: An Analysis of Fragmentation and Tokenization*): two-sided stationary, ergodic, and
cyclostationary processes on `ℤ`, $k$-th order Markov processes via block conditional independence,
base-2 discrete Shannon/conditional entropies and mutual information, finite-context predictors
$\mathcal{Q}_w^{\mathcal{Y}}$, population and empirical log-loss, optimal loss $\mathcal{L}_Y(w)$,
Gibbs optimality $\mathcal{L}_Y(w) = H_2(Y_0 \mid Y_{-w}^{-1})$, monotonicity, Markov saturation,
and Birkhoff almost-sure convergence of normalized empirical log-loss.

## Main declarations

- `Papers.arxiv_2605_13485.shiftInt`, `Papers.arxiv_2605_13485.pathLawZ`,
  `Papers.arxiv_2605_13485.posView`, `Papers.arxiv_2605_13485.IsTwoSidedStationary`,
  `Papers.arxiv_2605_13485.IsTwoSidedErgodic`,
  `Papers.arxiv_2605_13485.IsTwoSidedCyclostationary`.
- `Papers.arxiv_2605_13485.pastWindow`, `Papers.arxiv_2605_13485.IsKthOrderMarkov`.
- `Papers.arxiv_2605_13485.negLog2ENNReal`, `Papers.arxiv_2605_13485.shannonEntropy2`,
  `Papers.arxiv_2605_13485.condEntropy2`, `Papers.arxiv_2605_13485.condMutualInfo2`,
  `Papers.arxiv_2605_13485.ContextPredictor`,
  `Papers.arxiv_2605_13485.sourceLossENNReal`, `Papers.arxiv_2605_13485.sourceLossReal`,
  `Papers.arxiv_2605_13485.optimalSourceLoss`,
  `Papers.arxiv_2605_13485.empiricalLossENNReal`,
  `Papers.arxiv_2605_13485.empiricalLossReal`.
- `Papers.arxiv_2605_13485.optimalSourceLoss_eq_condEntropy2`,
  `Papers.arxiv_2605_13485.optimalSourceLoss_antitone`,
  `Papers.arxiv_2605_13485.optimalSourceLoss_eq_of_isKthOrderMarkov`,
  `Papers.arxiv_2605_13485.tendsto_ae_empiricalSourceLoss`.

## Source correspondence

In `main.tex` (Section 2, lines 284–370):
- `k`-th order Markov definition (`main.tex:287-294`): `IsKthOrderMarkov`,
  `IsKthOrderMarkov.condExp_indicator_eq`.
- Cyclostationarity definition (`main.tex:296-305`): `IsTwoSidedCyclostationary`.
- Population log-loss (`main.tex:320-329`): `ContextPredictor`, `sourceLossENNReal`,
  `sourceLossReal`.
- Eq. (1) (`main.tex:331-336`): `optimalSourceLoss`.
- Empirical-to-population log-loss (`main.tex:337-350`): `empiricalLossENNReal`,
  `empiricalLossReal`, `tendsto_ae_empiricalSourceLoss`.
- Optimal loss equals conditional entropy (`main.tex:355-360`): `optimalSourceLoss_eq_condEntropy2`.
- Markov loss saturation (`main.tex:362-368`): `optimalSourceLoss_antitone`,
  `optimalSourceLoss_eq_of_isKthOrderMarkov`.

## Formalization Notes

None in Section 2.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace Papers.arxiv_2605_13485

/-! ### 1. Two-Sided Stationary, Ergodic, and Cyclostationary Processes -/

section TwoSidedProcesses

variable {Ω α : Type*}

/-- Two-sided integer shift `y ↦ (i ↦ y (i + m))` on bi-infinite trajectories `ℤ → α`. -/
def shiftInt (α : Type*) (m : ℤ) (y : ℤ → α) : ℤ → α :=
  fun i ↦ y (i + m)

/-- Definitional unfolding of `shiftInt`. -/
lemma shiftInt_def (α : Type*) (m : ℤ) (y : ℤ → α) :
    shiftInt α m y = fun i ↦ y (i + m) := by rfl

@[simp, grind =]
lemma shiftInt_apply (α : Type*) (m : ℤ) (y : ℤ → α) (i : ℤ) :
    shiftInt α m y i = y (i + m) := by rfl

@[simp]
lemma shiftInt_zero (α : Type*) : shiftInt α 0 = id := by
  ext y i; simp

lemma shiftInt_add (α : Type*) (m n : ℤ) (y : ℤ → α) :
    shiftInt α m (shiftInt α n y) = shiftInt α (m + n) y := by
  ext i; simp only [shiftInt_apply]; rw [add_assoc]

lemma shiftInt_iterate_nat (α : Type*) (m : ℕ) (y : ℤ → α) :
    (shiftInt α 1)^[m] y = shiftInt α m y := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    ext i
    rw [Function.iterate_succ_apply, ih]
    simp; ring_nf

lemma measurable_shiftInt [MeasurableSpace α] (m : ℤ) : Measurable (shiftInt α m) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i + m)

/-- Measurable equivalence on `ℤ → α` induced by `shiftInt α m`. -/
def shiftIntMeasurableEquiv (α : Type*) [MeasurableSpace α] (m : ℤ) :
    (ℤ → α) ≃ᵐ (ℤ → α) where
  toEquiv :=
    { toFun := shiftInt α m
      invFun := shiftInt α (-m)
      left_inv := fun y ↦ by rw [shiftInt_add]; simp
      right_inv := fun y ↦ by rw [shiftInt_add]; simp }
  measurable_toFun := measurable_shiftInt m
  measurable_invFun := measurable_shiftInt (-m)

@[simp]
lemma shiftIntMeasurableEquiv_apply [MeasurableSpace α] (m : ℤ) (y : ℤ → α) :
    shiftIntMeasurableEquiv α m y = shiftInt α m y := by rfl

@[simp]
lemma shiftIntMeasurableEquiv_symm_apply [MeasurableSpace α] (m : ℤ) (y : ℤ → α) :
    (shiftIntMeasurableEquiv α m).symm y = shiftInt α (-m) y := by rfl

/-- Joint trajectory law of a two-sided process `Y : ℤ → Ω → α` on `ℤ → α`. -/
def pathLawZ [MeasurableSpace Ω] [MeasurableSpace α] (μ : Measure Ω) (Y : ℤ → Ω → α) :
    Measure (ℤ → α) :=
  μ.map fun ω i ↦ Y i ω

lemma pathLawZ_def [MeasurableSpace Ω] [MeasurableSpace α] (μ : Measure Ω) (Y : ℤ → Ω → α) :
    pathLawZ μ Y = μ.map fun ω i ↦ Y i ω := by rfl

/-- One-sided nonnegative-time slice `n ↦ Y (i₀ + n)` starting at integer offset `i₀`. -/
def posView (Y : ℤ → Ω → α) (i₀ : ℤ) : ℕ → Ω → α :=
  fun n ω ↦ Y (i₀ + n) ω

lemma posView_def (Y : ℤ → Ω → α) (i₀ : ℤ) :
    posView Y i₀ = fun (n : ℕ) ω ↦ Y (i₀ + n) ω := by rfl

@[simp, grind =]
lemma posView_apply (Y : ℤ → Ω → α) (i₀ : ℤ) (n : ℕ) (ω : Ω) :
    posView Y i₀ n ω = Y (i₀ + n) ω := by rfl

variable [MeasurableSpace Ω] [MeasurableSpace α]

/-- A two-sided discrete-time process `Y : ℤ → Ω → α` is strictly stationary under `μ` if every
coordinate is `μ`-a.e. measurable and the two-sided unit shift preserves `pathLawZ μ Y`. -/
def IsTwoSidedStationary (Y : ℤ → Ω → α) (μ : Measure Ω) : Prop :=
  (∀ i : ℤ, AEMeasurable (Y i) μ) ∧
    MeasurePreserving (shiftInt α 1) (pathLawZ μ Y) (pathLawZ μ Y)

lemma isTwoSidedStationary_def (Y : ℤ → Ω → α) (μ : Measure Ω) :
    IsTwoSidedStationary Y μ = ((∀ i : ℤ, AEMeasurable (Y i) μ) ∧
      MeasurePreserving (shiftInt α 1) (pathLawZ μ Y) (pathLawZ μ Y)) := by rfl

@[simp, grind =]
lemma isTwoSidedStationary_iff {Y : ℤ → Ω → α} {μ : Measure Ω} :
    IsTwoSidedStationary Y μ ↔ (∀ i : ℤ, AEMeasurable (Y i) μ) ∧
      MeasurePreserving (shiftInt α 1) (pathLawZ μ Y) (pathLawZ μ Y) := by exact Iff.rfl

/-- A two-sided process is strictly stationary and ergodic under `μ` if every coordinate is
`μ`-a.e. measurable and the unit shift on `ℤ → α` is ergodic with respect to `pathLawZ μ Y`. -/
def IsTwoSidedErgodic (Y : ℤ → Ω → α) (μ : Measure Ω) : Prop :=
  (∀ i : ℤ, AEMeasurable (Y i) μ) ∧ Ergodic (shiftInt α 1) (pathLawZ μ Y)

lemma isTwoSidedErgodic_def (Y : ℤ → Ω → α) (μ : Measure Ω) :
    IsTwoSidedErgodic Y μ = ((∀ i : ℤ, AEMeasurable (Y i) μ) ∧
      Ergodic (shiftInt α 1) (pathLawZ μ Y)) := by rfl

@[simp, grind =]
lemma isTwoSidedErgodic_iff {Y : ℤ → Ω → α} {μ : Measure Ω} :
    IsTwoSidedErgodic Y μ ↔ (∀ i : ℤ, AEMeasurable (Y i) μ) ∧
      Ergodic (shiftInt α 1) (pathLawZ μ Y) := by exact Iff.rfl

lemma IsTwoSidedErgodic.isTwoSidedStationary {Y : ℤ → Ω → α} {μ : Measure Ω}
    (hY : IsTwoSidedErgodic Y μ) : IsTwoSidedStationary Y μ :=
  ⟨hY.1, hY.2.toMeasurePreserving⟩

/-- A two-sided process `X : ℤ → Ω → α` is cyclostationary with period `M` under `μ` if every
coordinate is `μ`-a.e. measurable and the `M`-step shift preserves `pathLawZ μ X`. -/
def IsTwoSidedCyclostationary (X : ℤ → Ω → α) (μ : Measure Ω) (M : ℕ) : Prop :=
  (∀ j : ℤ, AEMeasurable (X j) μ) ∧
    MeasurePreserving (shiftInt α M) (pathLawZ μ X) (pathLawZ μ X)

lemma isTwoSidedCyclostationary_def (X : ℤ → Ω → α) (μ : Measure Ω) (M : ℕ) :
    IsTwoSidedCyclostationary X μ M = ((∀ j : ℤ, AEMeasurable (X j) μ) ∧
      MeasurePreserving (shiftInt α M) (pathLawZ μ X) (pathLawZ μ X)) := by rfl

@[simp, grind =]
lemma isTwoSidedCyclostationary_iff {X : ℤ → Ω → α} {μ : Measure Ω} {M : ℕ} :
    IsTwoSidedCyclostationary X μ M ↔ (∀ j : ℤ, AEMeasurable (X j) μ) ∧
      MeasurePreserving (shiftInt α M) (pathLawZ μ X) (pathLawZ μ X) := by exact Iff.rfl

lemma IsTwoSidedStationary.aemeasurable {Y : ℤ → Ω → α} {μ : Measure Ω}
    (hY : IsTwoSidedStationary Y μ) (i : ℤ) : AEMeasurable (Y i) μ := hY.1 i

lemma IsTwoSidedStationary.aemeasurable_path {Y : ℤ → Ω → α} {μ : Measure Ω}
    (hY : IsTwoSidedStationary Y μ) : AEMeasurable (fun ω i ↦ Y i ω) μ :=
  AEMeasurable.of_eval hY.1

lemma IsTwoSidedStationary.measurePreserving_shiftInt {Y : ℤ → Ω → α} {μ : Measure Ω}
    (hY : IsTwoSidedStationary Y μ) (m : ℤ) :
    MeasurePreserving (shiftInt α m) (pathLawZ μ Y) (pathLawZ μ Y) := by
  have h1 : MeasurePreserving (shiftIntMeasurableEquiv α 1) (pathLawZ μ Y) (pathLawZ μ Y) :=
    hY.2
  have hneg : MeasurePreserving (shiftInt α (-1)) (pathLawZ μ Y) (pathLawZ μ Y) :=
    h1.symm (shiftIntMeasurableEquiv α 1)
  cases m with
  | ofNat n =>
    have hit : (shiftInt α 1)^[n] = shiftInt α (Int.ofNat n) := by
      ext y i; exact congrFun (shiftInt_iterate_nat α n y) i
    exact hit ▸ hY.2.iterate n
  | negSucc n =>
    have hit : (shiftInt α (-1))^[n + 1] = shiftInt α (Int.negSucc n) := by
      ext y i
      have hi : ∀ k : ℕ, ((shiftInt α (-1))^[k] y) i = y (i - k) := by
        intro k
        induction k generalizing y with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply, ih]
          simp; ring_nf
      rw [hi (n + 1), shiftInt_apply]
      exact congrArg y (by omega)
    exact hit ▸ hneg.iterate (n + 1)

/-- Finite-dimensional marginal invariance of a two-sided strictly stationary process under
arbitrary signed integer shifts `s : ℤ`. -/
theorem IsTwoSidedStationary.identDistrib_fin {Y : ℤ → Ω → α} {μ : Measure Ω}
    (hY : IsTwoSidedStationary Y μ) {k : ℕ} (idx : Fin k → ℤ) (s : ℤ) :
    IdentDistrib (fun ω i ↦ Y (idx i) ω) (fun ω i ↦ Y (idx i + s) ω) μ μ := by
  let evalIdx : (ℤ → α) → Fin k → α := fun y i ↦ y (idx i)
  have heval : Measurable evalIdx := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (idx i)
  refine ⟨AEMeasurable.of_eval fun i ↦ hY.1 (idx i),
    AEMeasurable.of_eval fun i ↦ hY.1 (idx i + s), ?_⟩
  rw [← show evalIdx ∘ (fun ω i ↦ Y i ω) = fun ω i ↦ Y (idx i) ω from rfl,
    ← show (evalIdx ∘ shiftInt α s) ∘ (fun ω i ↦ Y i ω) =
      fun ω i ↦ Y (idx i + s) ω from rfl]
  rw [← AEMeasurable.map_map_of_aemeasurable heval.aemeasurable hY.aemeasurable_path,
    ← AEMeasurable.map_map_of_aemeasurable (heval.comp (measurable_shiftInt s)).aemeasurable
      hY.aemeasurable_path,
    ← pathLawZ_def, ← Measure.map_map heval (measurable_shiftInt s),
    (hY.measurePreserving_shiftInt s).map_eq]

/-- Single-coordinate marginal invariance of a two-sided strictly stationary process. -/
theorem IsTwoSidedStationary.identDistrib_apply {Y : ℤ → Ω → α} {μ : Measure Ω}
    (hY : IsTwoSidedStationary Y μ) (i j : ℤ) : IdentDistrib (Y i) (Y j) μ μ := by
  have hid := hY.identDistrib_fin (fun _ : Fin 1 ↦ i) (j - i)
  have hcomp := hid.comp (measurable_pi_apply (0 : Fin 1))
  simpa [Function.comp_def] using hcomp

/-- Any one-sided forward slice `posView Y i₀` of a two-sided stationary process is strictly
stationary. -/
theorem IsTwoSidedStationary.isStationaryProcess_posView {Y : ℤ → Ω → α} {μ : Measure Ω}
    (hY : IsTwoSidedStationary Y μ) (i₀ : ℤ) : IsStationaryProcess (posView Y i₀) μ := by
  refine ⟨fun n ↦ hY.1 (i₀ + n), TauCeti.Probability.measurable_shift, ?_⟩
  let res : (ℤ → α) → ℕ → α := fun y n ↦ y (i₀ + n)
  have hres : Measurable res := measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (i₀ + n)
  have hcomm : TauCeti.Probability.shift α ∘ res = res ∘ shiftInt α 1 := by
    ext y n; simp [res, add_assoc]
  have hlaw : TauCeti.Probability.pathLaw μ (posView Y i₀) = (pathLawZ μ Y).map res := by
    rw [TauCeti.Probability.pathLaw_def, pathLawZ_def,
      AEMeasurable.map_map_of_aemeasurable hres.aemeasurable hY.aemeasurable_path]
    rfl
  rw [hlaw, Measure.map_map TauCeti.Probability.measurable_shift hres, hcomm,
    ← Measure.map_map hres (measurable_shiftInt 1), hY.2.map_eq]

/-- Any one-sided forward slice `posView Y i₀` of a two-sided ergodic process is ergodic. -/
theorem IsTwoSidedErgodic.isErgodicProcess_posView {Y : ℤ → Ω → α} {μ : Measure Ω}
    (hY : IsTwoSidedErgodic Y μ) (i₀ : ℤ) : IsErgodicProcess (posView Y i₀) μ := by
  have hstat := hY.isTwoSidedStationary
  refine ⟨fun n ↦ hY.1 (i₀ + n), ?_⟩
  let res : (ℤ → α) → ℕ → α := fun y n ↦ y (i₀ + n)
  have hres : Measurable res := measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (i₀ + n)
  have hcomm : Function.Semiconj res (shiftInt α 1) (TauCeti.Probability.shift α) := by
    intro y; ext n; simp [res, add_assoc]
  have hlaw : TauCeti.Probability.pathLaw μ (posView Y i₀) = (pathLawZ μ Y).map res := by
    rw [TauCeti.Probability.pathLaw_def, pathLawZ_def,
      AEMeasurable.map_map_of_aemeasurable hres.aemeasurable hstat.aemeasurable_path]
    rfl
  rw [hlaw]
  exact MeasurePreserving.ergodic_of_ergodic_semiconj ⟨hres, rfl⟩ hY.2
    TauCeti.Probability.measurable_shift hcomm

/-- A one-sided process `X : ℕ → Ω → α` is cyclostationary with period `M` under `μ` if every
coordinate is `μ`-a.e. measurable and the `M`-step shift preserves `pathLaw μ X`. -/
def IsCyclostationary (X : ℕ → Ω → α) (μ : Measure Ω) (M : ℕ) : Prop :=
  (∀ n, AEMeasurable (X n) μ) ∧
    MeasurePreserving (fun (u : ℕ → α) n ↦ u (n + M))
      (TauCeti.Probability.pathLaw μ X) (TauCeti.Probability.pathLaw μ X)

/-- Any one-sided forward slice `posView X j₀` of a two-sided `M`-cyclostationary process is
cyclostationary with period `M`. -/
theorem IsTwoSidedCyclostationary.isCyclostationary_posView {X : ℤ → Ω → α} {μ : Measure Ω}
    {M : ℕ} (hX : IsTwoSidedCyclostationary X μ M) (j₀ : ℤ) :
    IsCyclostationary (posView X j₀) μ M := by
  let res : (ℤ → α) → ℕ → α := fun x n ↦ x (j₀ + n)
  have hres : Measurable res := measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (j₀ + n)
  have hcomm : (fun (u : ℕ → α) n ↦ u (n + M)) ∘ res = res ∘ shiftInt α M := by
    ext x n; simp [res]; ring_nf
  have hpath : AEMeasurable (fun ω j ↦ X j ω) μ := AEMeasurable.of_eval hX.1
  have hlaw : TauCeti.Probability.pathLaw μ (posView X j₀) = (pathLawZ μ X).map res := by
    rw [TauCeti.Probability.pathLaw_def, pathLawZ_def,
      AEMeasurable.map_map_of_aemeasurable hres.aemeasurable hpath]
    rfl
  refine ⟨fun n ↦ hX.1 (j₀ + n), ?_⟩
  rw [hlaw]
  refine ⟨measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + M), ?_⟩
  rw [Measure.map_map (measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + M)) hres,
    hcomm, ← Measure.map_map hres (measurable_shiftInt M), hX.2.map_eq]

/-- Finite-dimensional invariance under `M`-step time shifts for a two-sided `M`-cyclostationary
process. -/
theorem IsTwoSidedCyclostationary.identDistrib_fin {X : ℤ → Ω → α} {μ : Measure Ω} {M : ℕ}
    (hX : IsTwoSidedCyclostationary X μ M) {k : ℕ} (idx : Fin k → ℤ) :
    IdentDistrib (fun ω i ↦ X (idx i) ω) (fun ω i ↦ X (idx i + M) ω) μ μ := by
  let evalIdx : (ℤ → α) → Fin k → α := fun x i ↦ x (idx i)
  have heval : Measurable evalIdx := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (idx i)
  have hpath : AEMeasurable (fun ω j ↦ X j ω) μ := AEMeasurable.of_eval hX.1
  refine ⟨AEMeasurable.of_eval fun i ↦ hX.1 (idx i),
    AEMeasurable.of_eval fun i ↦ hX.1 (idx i + M), ?_⟩
  rw [← show evalIdx ∘ (fun ω j ↦ X j ω) = fun ω i ↦ X (idx i) ω from rfl,
    ← show (evalIdx ∘ shiftInt α M) ∘ (fun ω j ↦ X j ω) =
      fun ω i ↦ X (idx i + M) ω from rfl]
  rw [← AEMeasurable.map_map_of_aemeasurable heval.aemeasurable hpath,
    ← AEMeasurable.map_map_of_aemeasurable (heval.comp (measurable_shiftInt M)).aemeasurable hpath,
    ← pathLawZ_def, ← Measure.map_map heval (measurable_shiftInt M), hX.2.map_eq]

end TwoSidedProcesses

/-! ### 2. Past Windows and $k$-th Order Markov Processes -/

section PastAndMarkov

variable {Ω α : Type*}

/-- Finite length-`w` past context window `(Y (i - w), ..., Y (i - 1))` preceding time `i`. -/
def pastWindow (Y : ℤ → Ω → α) (i : ℤ) (w : ℕ) (ω : Ω) : Fin w → α :=
  fun j ↦ Y (i - w + j.1) ω

lemma pastWindow_def (Y : ℤ → Ω → α) (i : ℤ) (w : ℕ) :
    pastWindow Y i w = fun ω (j : Fin w) ↦ Y (i - w + j.1) ω := by rfl

@[simp, grind =]
lemma pastWindow_apply (Y : ℤ → Ω → α) (i : ℤ) (w : ℕ) (ω : Ω) (j : Fin w) :
    pastWindow Y i w ω j = Y (i - w + j.1) ω := by rfl

lemma measurable_pastWindow [MeasurableSpace Ω] [MeasurableSpace α] {Y : ℤ → Ω → α}
    (hY : ∀ t, Measurable (Y t)) (i : ℤ) (w : ℕ) : Measurable (pastWindow Y i w) :=
  measurable_pi_iff.mpr fun j ↦ hY (i - w + j.1)

lemma aemeasurable_pastWindow [MeasurableSpace Ω] [MeasurableSpace α] {Y : ℤ → Ω → α}
    {μ : Measure Ω} (hY : ∀ t, AEMeasurable (Y t) μ) (i : ℤ) (w : ℕ) :
    AEMeasurable (pastWindow Y i w) μ :=
  AEMeasurable.of_eval fun j ↦ hY (i - w + j.1)

/-- Measurable equivalence between coordinate block `Y_{[i - w, i - 1]}` and `Fin w → α`. -/
def pastWindowEquivCoordBlock (α : Type*) [MeasurableSpace α] (i : ℤ) (w : ℕ) :
    (∀ _ : Finset.Ico (i - w) i, α) ≃ᵐ (Fin w → α) where
  toEquiv :=
    { toFun := fun f j ↦ f ⟨i - w + j.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
      invFun := fun g r ↦ g ⟨(r.1 - (i - w)).toNat, by
        have hr := Finset.mem_Ico.mp r.2; omega⟩
      left_inv := fun f ↦ funext fun ⟨r, hr⟩ ↦ by
        have h := Finset.mem_Ico.mp hr
        exact congrArg f (Subtype.ext (by dsimp; omega))
      right_inv := fun g ↦ funext fun j ↦ congrArg g (Fin.ext (by dsimp; omega)) }
  measurable_toFun := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.mpr fun r ↦ measurable_pi_apply _

lemma pastWindow_eq_equiv_coordBlock (α : Type*) [MeasurableSpace α]
    (Y : ℤ → Ω → α) (i : ℤ) (w : ℕ) :
    pastWindow Y i w =
      pastWindowEquivCoordBlock α i w ∘ coordBlock Y (Finset.Ico (i - w) i) := by rfl

/-- A two-sided process `Y : ℤ → Ω → α` is $k$-th order Markov under `μ` if for every `i : ℤ`,
`Y_i` and the full infinite past `Y_{< i}` are conditionally independent given `Y_{[i-k, i-1]}`. -/
def IsKthOrderMarkov [MeasurableSpace Ω] [MeasurableSpace α]
    (Y : ℤ → Ω → α) (μ : Measure Ω) (k : ℕ) : Prop :=
  ∀ i : ℤ, blockCondIndep Y μ {i} (Set.Iio i) (Set.Ico (i - k) i)

lemma isKthOrderMarkov_def [MeasurableSpace Ω] [MeasurableSpace α]
    (Y : ℤ → Ω → α) (μ : Measure Ω) (k : ℕ) :
    IsKthOrderMarkov Y μ k =
      ∀ i : ℤ, blockCondIndep Y μ {i} (Set.Iio i) (Set.Ico (i - k) i) := by rfl

@[simp, grind =]
lemma isKthOrderMarkov_iff [MeasurableSpace Ω] [MeasurableSpace α]
    {Y : ℤ → Ω → α} {μ : Measure Ω} {k : ℕ} :
    IsKthOrderMarkov Y μ k ↔
      ∀ i : ℤ, blockCondIndep Y μ {i} (Set.Iio i) (Set.Ico (i - k) i) := by exact Iff.rfl

/-- Conditional-expectation form of the $k$-th order Markov property (`eq:kth-order-markov`). -/
theorem IsKthOrderMarkov.condExp_indicator_eq [MeasurableSpace Ω] [MeasurableSpace α]
    {Y : ℤ → Ω → α} {μ : Measure Ω} [IsFiniteMeasure μ] {k : ℕ}
    (hM : IsKthOrderMarkov Y μ k) (hY : ∀ t, Measurable (Y t)) (i : ℤ)
    {s : Set Ω} (hs : MeasurableSet[blockSigma Y ({i} : Set ℤ)] s) :
    μ[s.indicator (fun _ ↦ (1 : ℝ)) | blockSigma Y (Set.Iio i)] =ᵐ[μ]
      μ[s.indicator (fun _ ↦ (1 : ℝ)) | blockSigma Y (Set.Ico (i - k) i)] := by
  have hm_le : ∀ S : Set ℤ, blockSigma Y S ≤ _ := fun S ↦ blockSigma_le S fun t _ ↦ hY t
  have hsub : blockSigma Y (Set.Ico (i - k) i) ≤ blockSigma Y (Set.Iio i) :=
    blockSigma_mono fun t ht ↦ ht.2
  have hproj := (subsigmaCondIndep_iff_condExp_indicator_eq (hm_le _) (hm_le _) (hm_le _)).mp
    (hM i) hs
  rwa [sup_of_le_left hsub] at hproj

end PastAndMarkov

/-! ### 3. Base-2 Entropies, Finite-Context Predictors, and Log-Loss -/

section EntropyAndLoss

variable {Ω α β γ : Type*}

private lemma log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num : (1 : ℝ) < 2)

/-- Extended base-2 negative log-likelihood `-log₂ r ∈ [0, ∞]` for `r : ℝ≥0∞`, returning `∞` at
`r = 0` so zero-probability predictions cannot achieve spuriously small loss. -/
def negLog2ENNReal (r : ℝ≥0∞) : ℝ≥0∞ :=
  (-ENNReal.log r).toENNReal / ENNReal.ofReal (Real.log 2)

lemma negLog2ENNReal_def (r : ℝ≥0∞) :
    negLog2ENNReal r = (-ENNReal.log r).toENNReal / ENNReal.ofReal (Real.log 2) := by rfl

@[simp]
lemma negLog2ENNReal_zero : negLog2ENNReal 0 = ∞ := by
  rw [negLog2ENNReal_def, ENNReal.log_zero, EReal.neg_bot, EReal.toENNReal_top,
    ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]

@[simp]
lemma negLog2ENNReal_one : negLog2ENNReal 1 = 0 := by
  simp [negLog2ENNReal_def]

lemma negLog2ENNReal_eq_ofReal {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr_top : r ≠ ∞) :
    negLog2ENNReal r = ENNReal.ofReal (-Real.logb 2 r.toReal) := by
  rw [negLog2ENNReal_def, ENNReal.log_pos_real hr0 hr_top, ← EReal.coe_neg,
    EReal.real_coe_toENNReal, Real.logb, ← neg_div]
  exact (ENNReal.ofReal_div_of_pos log_two_pos).symm

lemma toReal_negLog2ENNReal {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr1 : r ≤ 1) :
    (negLog2ENNReal r).toReal = -Real.logb 2 r.toReal := by
  have hr_top : r ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hr1
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hr_le1 : r.toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top hr1
  have hnn : 0 ≤ -Real.logb 2 r.toReal := by
    rw [Real.logb, neg_nonneg]
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hr_pos.le hr_le1) log_two_pos.le
  rw [negLog2ENNReal_eq_ofReal hr0 hr_top, ENNReal.toReal_ofReal hnn]

lemma negLog2ENNReal_ne_top_iff {r : ℝ≥0∞} (hr_top : r ≠ ∞) :
    negLog2ENNReal r ≠ ∞ ↔ r ≠ 0 := by
  refine ⟨fun h h0 ↦ h (h0 ▸ negLog2ENNReal_zero), fun h0 ↦ ?_⟩
  rw [negLog2ENNReal_eq_ofReal h0 hr_top]
  exact ENNReal.ofReal_ne_top

/-- Base-2 Shannon entropy of a random variable `U` on `(Ω, P)`. -/
def shannonEntropy2 [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    (U : Ω → α) (P : Measure Ω) : ℝ :=
  shannonEntropyRVReal U P / Real.log 2

/-- Base-2 conditional Shannon entropy `H₂(U ∣ V)` under measure `P`. -/
def condEntropy2 [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] (U : Ω → α) (V : Ω → β) (P : Measure Ω) : ℝ :=
  condEntropyRVReal U V P / Real.log 2

/-- Base-2 conditional mutual information `I₂(U ; V ∣ W)` under measure `P`. -/
def condMutualInfo2 [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (U : Ω → α) (V : Ω → β) (W : Ω → γ) (P : Measure Ω) : ℝ :=
  condMutualInfoRVReal U V W P / Real.log 2

lemma shannonEntropy2_def [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    (U : Ω → α) (P : Measure Ω) :
    shannonEntropy2 U P = shannonEntropyRVReal U P / Real.log 2 := by rfl

lemma condEntropy2_def [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] (U : Ω → α) (V : Ω → β) (P : Measure Ω) :
    condEntropy2 U V P = condEntropyRVReal U V P / Real.log 2 := by rfl

lemma condMutualInfo2_def [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (U : Ω → α) (V : Ω → β) (W : Ω → γ) (P : Measure Ω) :
    condMutualInfo2 U V W P = condMutualInfoRVReal U V W P / Real.log 2 := by rfl

lemma condEntropy2_nonneg [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (U : Ω → α) (V : Ω → β) (P : Measure Ω)
    [IsProbabilityMeasure P] : 0 ≤ condEntropy2 U V P :=
  div_nonneg (condEntropyRVReal_nonneg U V P) log_two_pos.le

lemma condMutualInfo2_nonneg [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    0 ≤ condMutualInfo2 U V W P :=
  div_nonneg (condMutualInfoRVReal_nonneg hU hV hW) log_two_pos.le

lemma condMutualInfo2_eq_cond_sub [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfo2 U V W P = condEntropy2 U W P - condEntropy2 U (fun ω ↦ (V ω, W ω)) P := by
  rw [condMutualInfo2_def, condMutualInfoRVReal_eq_cond_sub hU hV hW, sub_div,
    condEntropy2_def, condEntropy2_def]

lemma condEntropy2_prod_left [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condEntropy2 (fun ω ↦ (U ω, V ω)) W P =
      condEntropy2 V W P + condEntropy2 U (fun ω ↦ (V ω, W ω)) P := by
  rw [condEntropy2_def, condEntropyRVReal_prod_left hU hV hW, add_div,
    condEntropy2_def, condEntropy2_def]

lemma condEntropy2_comp_equiv_left [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    (e : α ≃ᵐ β) {U : Ω → α} {V : Ω → γ} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropy2 (e ∘ U) V P = condEntropy2 U V P := by
  rw [condEntropy2_def, condEntropy2_def, condEntropyRVReal_comp_equiv_left e hU hV]

lemma condEntropy2_comp_equiv_right [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass γ]
    (e : β ≃ᵐ γ) {U : Ω → α} {V : Ω → β} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropy2 U (e ∘ V) P = condEntropy2 U V P := by
  rw [condEntropy2_def, condEntropy2_def, condEntropyRVReal_comp_equiv_right e hU hV]

lemma condEntropy2_le_comp_right [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) {h : β → γ} (hh : Measurable h) :
    condEntropy2 U V P ≤ condEntropy2 U (h ∘ V) P :=
  div_le_div_of_nonneg_right (condEntropyRVReal_le_comp_right hU hV hh) log_two_pos.le

/-- The class `𝒬_w^α` of `w`-context next-symbol predictors on alphabet `α`: each length-`w`
context `c : Fin w → α` maps to a probability mass function `PMF α`. -/
abbrev ContextPredictor (w : ℕ) (α : Type*) : Type _ :=
  (Fin w → α) → PMF α

/-- Extended population log-loss `L_Y(q) ∈ [0, ∞]` of `q ∈ 𝒬_w^α` on process `Y` under `μ`. -/
def sourceLossENNReal [MeasurableSpace Ω] (Y : ℤ → Ω → α) (μ : Measure Ω) (w : ℕ)
    (q : ContextPredictor w α) : ℝ≥0∞ :=
  ∫⁻ ω, negLog2ENNReal (q (pastWindow Y 0 w ω) (Y 0 ω)) ∂μ

lemma sourceLossENNReal_def [MeasurableSpace Ω] (Y : ℤ → Ω → α) (μ : Measure Ω) (w : ℕ)
    (q : ContextPredictor w α) :
    sourceLossENNReal Y μ w q =
      ∫⁻ ω, negLog2ENNReal (q (pastWindow Y 0 w ω) (Y 0 ω)) ∂μ := by rfl

/-- Real-valued population log-loss `L_Y(q)` (well-defined whenever `sourceLossENNReal ≠ ∞`). -/
def sourceLossReal [MeasurableSpace Ω] (Y : ℤ → Ω → α) (μ : Measure Ω) (w : ℕ)
    (q : ContextPredictor w α) : ℝ :=
  (sourceLossENNReal Y μ w q).toReal

lemma sourceLossReal_def [MeasurableSpace Ω] (Y : ℤ → Ω → α) (μ : Measure Ω) (w : ℕ)
    (q : ContextPredictor w α) :
    sourceLossReal Y μ w q = (sourceLossENNReal Y μ w q).toReal := by rfl

/-- Optimal population `w`-context log-loss `ℒ_Y(w) := inf_{q ∈ 𝒬_w^α} L_Y(q)` in bits. -/
def optimalSourceLoss [MeasurableSpace Ω] (Y : ℤ → Ω → α) (μ : Measure Ω) (w : ℕ) : ℝ :=
  (⨅ q : ContextPredictor w α, sourceLossENNReal Y μ w q).toReal

lemma optimalSourceLoss_def [MeasurableSpace Ω] (Y : ℤ → Ω → α) (μ : Measure Ω) (w : ℕ) :
    optimalSourceLoss Y μ w =
      (⨅ q : ContextPredictor w α, sourceLossENNReal Y μ w q).toReal := by rfl

/-- Extended empirical log-loss `ℓ(q; s) := ∑_{i = w + 1}^{|s|} -log₂ q(s_i ∣ s_{i-w}^{i-1})`. -/
def empiricalLossENNReal {w : ℕ} (q : ContextPredictor w α) (s : List α) : ℝ≥0∞ :=
  ∑ i : Fin (s.length - w),
    negLog2ENNReal (q (fun j : Fin w ↦ s[i.1 + j.1]'(by omega)) (s[i.1 + w]'(by omega)))

lemma empiricalLossENNReal_def {w : ℕ} (q : ContextPredictor w α) (s : List α) :
    empiricalLossENNReal q s = ∑ i : Fin (s.length - w),
      negLog2ENNReal (q (fun j : Fin w ↦ s[i.1 + j.1]'(by omega)) (s[i.1 + w]'(by omega))) := by
  rfl

/-- Real-valued empirical log-loss `ℓ(q; s)` (finite whenever all transition probabilities along `s`
are nonzero). -/
def empiricalLossReal {w : ℕ} (q : ContextPredictor w α) (s : List α) : ℝ :=
  (empiricalLossENNReal q s).toReal

lemma empiricalLossReal_def {w : ℕ} (q : ContextPredictor w α) (s : List α) :
    empiricalLossReal q s = (empiricalLossENNReal q s).toReal := by rfl

lemma empiricalLossENNReal_of_le {w : ℕ} (q : ContextPredictor w α) {s : List α}
    (hs : s.length ≤ w) : empiricalLossENNReal q s = 0 := by
  rw [empiricalLossENNReal_def]
  exact Finset.sum_eq_zero fun i _ ↦ False.elim (by have hi := i.isLt; omega)

lemma empiricalLossENNReal_ne_top_of_pos {w : ℕ} {q : ContextPredictor w α}
    (hq : ∀ c y, q c y ≠ 0) (s : List α) : empiricalLossENNReal q s ≠ ∞ := by
  rw [empiricalLossENNReal_def, ENNReal.sum_ne_top]
  intro i _
  exact (negLog2ENNReal_ne_top_iff (PMF.apply_ne_top _ _)).2 (hq _ _)

lemma empiricalLossReal_eq_sum_of_ne_top {w : ℕ} {q : ContextPredictor w α} {s : List α}
    (h : ∀ i : Fin (s.length - w),
      q (fun j : Fin w ↦ s[i.1 + j.1]'(by omega)) (s[i.1 + w]'(by omega)) ≠ 0) :
    empiricalLossReal q s = ∑ i : Fin (s.length - w), -Real.logb 2
      (q (fun j : Fin w ↦ s[i.1 + j.1]'(by omega)) (s[i.1 + w]'(by omega))).toReal := by
  rw [empiricalLossReal_def, empiricalLossENNReal_def,
    ENNReal.toReal_sum fun i _ ↦ (negLog2ENNReal_ne_top_iff (PMF.apply_ne_top _ _)).2 (h i)]
  exact Finset.sum_congr rfl fun i _ ↦
    toReal_negLog2ENNReal (h i) (PMF.coe_le_one _ _)

private lemma measurable_of_finite_msc {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] (f : X → Y) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

/-- General conditional cross-entropy Gibbs decomposition on finite alphabets: for any measurable
`(U, V)` into finite spaces and any predictor `q : β → PMF α`,
`∫⁻ ω, -log₂ q (V ω) (U ω) ∂μ` is bounded below by `H₂(U ∣ V)`, with equality at the conditional
law of `U` given `V`. -/
theorem lintegral_negLog2ENNReal_ge_condEntropy2 [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → α} {V : Ω → β} (hU : AEMeasurable U μ) (hV : AEMeasurable V μ)
    (q : β → PMF α) :
    ENNReal.ofReal (condEntropy2 U V μ) ≤ ∫⁻ ω, negLog2ENNReal (q (V ω) (U ω)) ∂μ := by
  classical
  set P : Measure (α × β) := μ.map fun ω ↦ (U ω, V ω)
  have _ : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (hU.prodMk hV)).mpr inferInstance
  have hlog2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.log 2) :=
    ENNReal.ofReal_pos.mpr log_two_pos
  have hmeas_q : Measurable (fun p : α × β ↦ negLog2ENNReal (q p.2 p.1)) :=
    measurable_of_finite_msc _
  have hloss : ∫⁻ ω, negLog2ENNReal (q (V ω) (U ω)) ∂μ =
      ∑ b : β, ∑ a : α, P {(a, b)} * negLog2ENNReal (q b a) := by
    rw [← lintegral_map' hmeas_q.aemeasurable (hU.prodMk hV)]
    rw [lintegral_fintype, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  have hsnd_sum : ∀ b : β, P.snd {b} = ∑ a : α, P {(a, b)} := fun b ↦ by
    rw [Measure.snd_apply (measurableSet_singleton b), show Prod.snd ⁻¹' ({b} : Set β) =
        ((Finset.univ ×ˢ ({b} : Finset β) : Finset (α × β)) : Set (α × β)) by
      ext ⟨a', b'⟩; simp [eq_comm], ← sum_measure_singleton, Finset.sum_product_right,
      Finset.sum_singleton]
  have hsnd_real_sum : ∀ b : β, P.snd.real {b} = ∑ a : α, P.real {(a, b)} := fun b ↦ by
    rw [Measure.real, hsnd_sum b, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]; rfl
  have hce_sum : ENNReal.ofReal (condEntropy2 U V μ) =
      (∑ b : β, if hb : P.snd {b} ≠ 0 then
        P.snd {b} * pmfShannonEntropy (PMF.ofFintype (fun a ↦ P {(a, b)} * (P.snd {b})⁻¹) (by
          rw [← Finset.sum_mul, ← hsnd_sum b,
            ENNReal.mul_inv_cancel hb (measure_ne_top P.snd _)]))
      else 0) / ENNReal.ofReal (Real.log 2) := by
    rw [condEntropy2_def, condEntropyRVReal_def,
      show μ.map (fun ω ↦ (U ω, V ω)) = P from rfl, ENNReal.ofReal_div_of_pos log_two_pos]
    congr 1
    rw [condEntropyReal_def, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hb : P.snd {b} = 0
      · have hb_real : P.snd.real {b} = 0 := by simp [Measure.real, hb]
        have ha0 : ∀ a : α, P.real {(a, b)} = 0 := fun a ↦ by
          have hle : P {(a, b)} ≤ P.snd {b} := by
            rw [hsnd_sum b]
            exact Finset.single_le_sum (f := fun x ↦ P {(x, b)}) (fun _ _ ↦ zero_le)
              (Finset.mem_univ a)
          have hP0 : P {(a, b)} = 0 := nonpos_iff_eq_zero.mp (hle.trans_eq hb)
          simp [Measure.real, hP0]
        simp [hb, ha0]
      · simp only [hb, ne_eq, not_false_eq_true, ↓reduceDIte]
        set pc : PMF α := PMF.ofFintype (fun a ↦ P {(a, b)} * (P.snd {b})⁻¹) (by
          rw [← Finset.sum_mul, ← hsnd_sum b, ENNReal.mul_inv_cancel hb (measure_ne_top P.snd _)])
        have hsh : pmfShannonEntropy pc = ENNReal.ofReal (pmfShannonEntropyReal pc) :=
          pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal pc
        rw [hsh, ← ENNReal.ofReal_toReal (measure_ne_top P.snd {b}),
          ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        congr 1
        rw [pmfShannonEntropyReal_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hpc : (pc a).toReal = P.real {(a, b)} / P.snd.real {b} := by
          simp [pc, Measure.real, ENNReal.toReal_mul, div_eq_mul_inv]
        rw [hpc, Real.negMulLog]
        have hb_pos : 0 < P.snd.real {b} := ENNReal.toReal_pos hb (measure_ne_top P.snd {b})
        have hsr : (P.snd {b}).toReal = P.snd.real {b} := rfl
        rw [hsr]
        by_cases ha : P.real {(a, b)} = 0
        · simp [ha]
        · rw [← inv_div (P.real {(a, b)}) (P.snd.real {b}), Real.log_inv]
          field_simp [hb_pos.ne']
    · intro b _
      by_cases hb : P.snd {b} = 0
      · have hle : ∀ a : α, P {(a, b)} = 0 := fun a ↦ nonpos_iff_eq_zero.mp
          ((hsnd_sum b ▸ Finset.single_le_sum (f := fun x ↦ P {(x, b)}) (fun _ _ ↦ zero_le)
            (Finset.mem_univ a)).trans_eq hb)
        simp [Measure.real, hle]
      · refine Finset.sum_nonneg fun a _ ↦ ?_
        by_cases ha : P.real {(a, b)} = 0
        · simp [ha]
        · have ha_pos : 0 < P.real {(a, b)} :=
            lt_of_le_of_ne measureReal_nonneg (Ne.symm ha)
          have hle : P.real {(a, b)} ≤ P.snd.real {b} := by
            rw [hsnd_real_sum b]
            exact Finset.single_le_sum (f := fun x ↦ P.real {(x, b)})
              (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ a)
          have h1 : 1 ≤ P.snd.real {b} / P.real {(a, b)} := (one_le_div ha_pos).2 hle
          exact mul_nonneg measureReal_nonneg (Real.log_nonneg h1)
  rw [hloss, hce_sum, ENNReal.div_le_iff_le_mul (Or.inl hlog2_pos.ne')
    (Or.inl ENNReal.ofReal_ne_top)]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  by_cases hb : P.snd {b} = 0
  · have hle : ∀ a : α, P {(a, b)} = 0 := fun a ↦ nonpos_iff_eq_zero.mp
      ((hsnd_sum b ▸ Finset.single_le_sum (f := fun x ↦ P {(x, b)}) (fun _ _ ↦ zero_le)
        (Finset.mem_univ a)).trans_eq hb)
    simp [hb, hle]
  · simp only [hb, ne_eq, not_false_eq_true, ↓reduceDIte]
    set pc : PMF α := PMF.ofFintype (fun a ↦ P {(a, b)} * (P.snd {b})⁻¹) (by
      rw [← Finset.sum_mul, ← hsnd_sum b, ENNReal.mul_inv_cancel hb (measure_ne_top P.snd _)])
    calc
      P.snd {b} * pmfShannonEntropy pc
          ≤ P.snd {b} * pmfCrossEntropy pc (q b) := by
        gcongr; exact pmfShannonEntropy_le_pmfCrossEntropy pc (q b)
      _ = ∑ a : α, P.snd {b} * (pc a * (-ENNReal.log (q b a)).toENNReal) := by
        rw [pmfCrossEntropy_def, tsum_fintype, Finset.mul_sum]
      _ = (∑ a : α, P {(a, b)} * negLog2ENNReal (q b a)) * ENNReal.ofReal (Real.log 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hc : P.snd {b} * pc a = P {(a, b)} := by
          simp only [pc, PMF.ofFintype_apply]
          rw [mul_comm (P {(a, b)}), ← mul_assoc,
            ENNReal.mul_inv_cancel hb (measure_ne_top P.snd _), one_mul]
        rw [← mul_assoc, hc, mul_assoc, negLog2ENNReal_def,
          ENNReal.div_mul_cancel hlog2_pos.ne' ENNReal.ofReal_ne_top]

/-- Existence of an optimal finite-alphabet conditional predictor achieving `H₂(U ∣ V)`. -/
theorem exists_lintegral_negLog2ENNReal_eq_condEntropy2 [MeasurableSpace Ω] [Fintype α]
    [Fintype β] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → α} {V : Ω → β} (hU : AEMeasurable U μ) (hV : AEMeasurable V μ) :
    ∃ q : β → PMF α,
      ∫⁻ ω, negLog2ENNReal (q (V ω) (U ω)) ∂μ = ENNReal.ofReal (condEntropy2 U V μ) := by
  classical
  have _ : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure μ
  let _ : Nonempty α := ⟨U (Classical.arbitrary Ω)⟩
  set P : Measure (α × β) := μ.map fun ω ↦ (U ω, V ω)
  have _ : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (hU.prodMk hV)).mpr inferInstance
  have hsnd_sum : ∀ b : β, P.snd {b} = ∑ a : α, P {(a, b)} := fun b ↦ by
    rw [Measure.snd_apply (measurableSet_singleton b), show Prod.snd ⁻¹' ({b} : Set β) =
        ((Finset.univ ×ˢ ({b} : Finset β) : Finset (α × β)) : Set (α × β)) by
      ext ⟨a', b'⟩; simp [eq_comm], ← sum_measure_singleton, Finset.sum_product_right,
      Finset.sum_singleton]
  let q : β → PMF α := fun b ↦
    if hb : P.snd {b} = 0 then PMF.uniformFintype α
    else PMF.ofFintype (fun a ↦ P {(a, b)} * (P.snd {b})⁻¹) (by
      rw [← Finset.sum_mul, ← hsnd_sum b, ENNReal.mul_inv_cancel hb (measure_ne_top P.snd _)])
  refine ⟨q, le_antisymm ?_ (lintegral_negLog2ENNReal_ge_condEntropy2 hU hV q)⟩
  have hlog2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.log 2) :=
    ENNReal.ofReal_pos.mpr log_two_pos
  have hmeas_q : Measurable (fun p : α × β ↦ negLog2ENNReal (q p.2 p.1)) :=
    measurable_of_finite_msc _
  have hloss : ∫⁻ ω, negLog2ENNReal (q (V ω) (U ω)) ∂μ =
      ∑ b : β, ∑ a : α, P {(a, b)} * negLog2ENNReal (q b a) := by
    rw [← lintegral_map' hmeas_q.aemeasurable (hU.prodMk hV)]
    rw [lintegral_fintype, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  rw [hloss, condEntropy2_def, condEntropyRVReal_def,
    show μ.map (fun ω ↦ (U ω, V ω)) = P from rfl, ENNReal.ofReal_div_of_pos log_two_pos]
  rw [ENNReal.le_div_iff_mul_le (Or.inl hlog2_pos.ne') (Or.inl ENNReal.ofReal_ne_top)]
  rw [Finset.sum_mul, condEntropyReal_def]
  have hsum_nn : ∑ b : β, ∑ a : α, P.real {(a, b)} * Real.log (P.snd.real {b} / P.real {(a, b)}) =
      ∑ b : β, if hb : P.snd {b} = 0 then 0 else
        (P.snd {b} * pmfShannonEntropy (q b)).toReal := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : P.snd {b} = 0
    · have ha0 : ∀ a : α, P.real {(a, b)} = 0 := fun a ↦ by
        have hle : P {(a, b)} ≤ P.snd {b} := by
          rw [hsnd_sum b]
          exact Finset.single_le_sum (f := fun x ↦ P {(x, b)}) (fun _ _ ↦ zero_le)
            (Finset.mem_univ a)
        have hP0 : P {(a, b)} = 0 := nonpos_iff_eq_zero.mp (hle.trans_eq hb)
        simp [Measure.real, hP0]
      simp [hb, ha0]
    · simp only [hb, ↓reduceDIte]
      have hq_b : q b = PMF.ofFintype (fun a ↦ P {(a, b)} * (P.snd {b})⁻¹) (by
          rw [← Finset.sum_mul, ← hsnd_sum b,
            ENNReal.mul_inv_cancel hb (measure_ne_top P.snd _)]) := by
        simp only [q, hb, ↓reduceDIte]
      rw [pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pmfShannonEntropyReal_nonneg _), pmfShannonEntropyReal_def,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hpc : (q b a).toReal = P.real {(a, b)} / P.snd.real {b} := by
        rw [hq_b, PMF.ofFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv]; rfl
      rw [hpc, Real.negMulLog]
      have hb_pos : 0 < P.snd.real {b} := ENNReal.toReal_pos hb (measure_ne_top P.snd {b})
      have hsr : (P.snd {b}).toReal = P.snd.real {b} := rfl
      rw [hsr]
      by_cases ha : P.real {(a, b)} = 0
      · simp [ha]
      · rw [← inv_div (P.real {(a, b)}) (P.snd.real {b}), Real.log_inv]
        field_simp [hb_pos.ne']
  rw [hsum_nn, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_le_sum fun b _ ↦ ?_
    by_cases hb : P.snd {b} = 0
    · have hle : ∀ a : α, P {(a, b)} = 0 := fun a ↦ nonpos_iff_eq_zero.mp
        ((hsnd_sum b ▸ Finset.single_le_sum (f := fun x ↦ P {(x, b)}) (fun _ _ ↦ zero_le)
          (Finset.mem_univ a)).trans_eq hb)
      simp [hb, hle]
    · simp only [hb, ↓reduceDIte]
      rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top (measure_ne_top _ _)
          (pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal (q b) ▸ ENNReal.ofReal_ne_top)),
        ← pmfCrossEntropy_self (q b), pmfCrossEntropy_def, tsum_fintype, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ ↦ le_of_eq ?_
      have hc : P.snd {b} * q b a = P {(a, b)} := by
        simp only [q, hb, ↓reduceDIte, PMF.ofFintype_apply]
        rw [mul_comm (P {(a, b)}), ← mul_assoc,
          ENNReal.mul_inv_cancel hb (measure_ne_top P.snd _), one_mul]
      rw [mul_assoc, negLog2ENNReal_def,
        ENNReal.div_mul_cancel hlog2_pos.ne' ENNReal.ofReal_ne_top, ← mul_assoc, hc]
  · intro b _
    by_cases hb : P.snd {b} = 0
    · simp [hb]
    · simp only [hb, ↓reduceDIte]
      exact ENNReal.toReal_nonneg

/-- **Optimal finite-context loss equals conditional entropy (`eq:optimal-loss-entropy`).** -/
theorem optimalSourceLoss_eq_condEntropy2 [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {Y : ℤ → Ω → α} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hY : ∀ i, AEMeasurable (Y i) μ) (w : ℕ) :
    optimalSourceLoss Y μ w = condEntropy2 (Y 0) (pastWindow Y 0 w) μ := by
  have hU := hY 0
  have hV := aemeasurable_pastWindow hY 0 w
  obtain ⟨q_opt, hq_opt⟩ := exists_lintegral_negLog2ENNReal_eq_condEntropy2 hU hV
  have hinf : (⨅ q : ContextPredictor w α, sourceLossENNReal Y μ w q) =
      ENNReal.ofReal (condEntropy2 (Y 0) (pastWindow Y 0 w) μ) := by
    refine le_antisymm ((iInf_le _ q_opt).trans_eq hq_opt) (le_iInf fun q ↦ ?_)
    exact lintegral_negLog2ENNReal_ge_condEntropy2 hU hV q
  rw [optimalSourceLoss_def, hinf, ENNReal.toReal_ofReal (condEntropy2_nonneg _ _ μ)]

/-- Existence of an optimal `w`-context source predictor attaining `optimalSourceLoss Y μ w`. -/
theorem exists_optimal_sourcePredictor [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {Y : ℤ → Ω → α} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hY : ∀ i, AEMeasurable (Y i) μ) (w : ℕ) :
    ∃ q : ContextPredictor w α,
      sourceLossENNReal Y μ w q = ENNReal.ofReal (optimalSourceLoss Y μ w) := by
  have _ : Fintype α := Fintype.ofFinite α
  obtain ⟨q, hq⟩ :=
    exists_lintegral_negLog2ENNReal_eq_condEntropy2 (hY 0) (aemeasurable_pastWindow hY 0 w)
  exact ⟨q, hq.trans (congrArg ENNReal.ofReal (optimalSourceLoss_eq_condEntropy2 hY w)).symm⟩

/-- Monotonicity of optimal source loss in the context window length (`eq:markov-loss-saturation`,
first part): `w₁ ≤ w₂ → ℒ_Y(w₂) ≤ ℒ_Y(w₁)`. -/
theorem optimalSourceLoss_antitone [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {Y : ℤ → Ω → α} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hY : ∀ i, AEMeasurable (Y i) μ) {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) :
    optimalSourceLoss Y μ w₂ ≤ optimalSourceLoss Y μ w₁ := by
  have _ : Fintype α := Fintype.ofFinite α
  rw [optimalSourceLoss_eq_condEntropy2 hY w₂, optimalSourceLoss_eq_condEntropy2 hY w₁]
  let restrictSuffix : (Fin w₂ → α) → (Fin w₁ → α) :=
    fun c j ↦ c ⟨w₂ - w₁ + j.1, by omega⟩
  have hcomp : pastWindow Y 0 w₁ = restrictSuffix ∘ pastWindow Y 0 w₂ := by
    ext ω j
    simp [restrictSuffix, pastWindow_apply]
    congr 1; omega
  rw [hcomp]
  exact condEntropy2_le_comp_right (hY 0) (aemeasurable_pastWindow hY 0 w₂)
    (measurable_of_finite_msc restrictSuffix)

/-- **Markov loss saturation (`eq:markov-loss-saturation`).** If `{Y_i}` is $k$-th order Markov and
`k ≤ w`, then `ℒ_Y(w) = ℒ_Y(k)`. -/
theorem optimalSourceLoss_eq_of_isKthOrderMarkov [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {Y : ℤ → Ω → α} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hY : ∀ i, Measurable (Y i)) {k w : ℕ}
    (hM : IsKthOrderMarkov Y μ k) (hkw : k ≤ w) :
    optimalSourceLoss Y μ w = optimalSourceLoss Y μ k := by
  have _ : Fintype α := Fintype.ofFinite α
  have hYa : ∀ i, AEMeasurable (Y i) μ := fun i ↦ (hY i).aemeasurable
  rw [optimalSourceLoss_eq_condEntropy2 hYa w, optimalSourceLoss_eq_condEntropy2 hYa k,
    pastWindow_eq_equiv_coordBlock α Y 0 w, pastWindow_eq_equiv_coordBlock α Y 0 k,
    condEntropy2_comp_equiv_right _ (hYa 0) (aemeasurable_coordBlock hYa _),
    condEntropy2_comp_equiv_right _ (hYa 0) (aemeasurable_coordBlock hYa _),
    condEntropy2_def, condEntropy2_def]
  congr 1
  set S₁ : Finset ℤ := Finset.Ico (0 - k) 0
  set S₂ : Finset ℤ := Finset.Ico (0 - w) 0
  have hS : S₁ ⊆ S₂ := Finset.Ico_subset_Ico (by omega) le_rfl
  have hCI : blockCondIndep Y μ {0} ((S₂ \ S₁ : Finset ℤ) : Set ℤ) (S₁ : Set ℤ) := by
    have hsub : ((S₂ \ S₁ : Finset ℤ) : Set ℤ) ⊆ Set.Iio (0 : ℤ) := by
      intro j hj
      rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_Ico] at hj
      exact hj.1.2
    have hcoe : (S₁ : Set ℤ) = Set.Ico ((0 : ℤ) - k) 0 := by
      ext j; simp [S₁]
    rw [hcoe]
    exact (hM 0).mono_right (blockSigma_mono hsub)
  exact condEntropyRVReal_coordBlock_eq_of_blockCondIndep hY 0 hS hCI

/-- Every strictly positive finite-context predictor on a finite alphabet has finite population
log-loss. -/
lemma sourceLossENNReal_ne_top_of_pos [MeasurableSpace Ω] [Finite α]
    {Y : ℤ → Ω → α} {μ : Measure Ω} [IsFiniteMeasure μ] (w : ℕ) {q : ContextPredictor w α}
    (hq : ∀ c y, q c y ≠ 0) : sourceLossENNReal Y μ w q ≠ ∞ := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  let M : ℝ≥0∞ := ∑ p : (Fin w → α) × α, negLog2ENNReal (q p.1 p.2)
  have hM_ne_top : M ≠ ∞ := ENNReal.sum_ne_top.mpr fun p _ ↦
    (negLog2ENNReal_ne_top_iff (PMF.apply_ne_top _ _)).2 (hq p.1 p.2)
  have hle : ∀ ω, negLog2ENNReal (q (pastWindow Y 0 w ω) (Y 0 ω)) ≤ M := fun ω ↦
    Finset.single_le_sum (f := fun p : (Fin w → α) × α ↦ negLog2ENNReal (q p.1 p.2))
      (fun _ _ ↦ zero_le) (Finset.mem_univ (pastWindow Y 0 w ω, Y 0 ω))
  rw [sourceLossENNReal_def]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hM_ne_top (measure_ne_top μ Set.univ))
    ((lintegral_mono hle).trans_eq (lintegral_const M))

lemma sourceLossENNReal_ne_top_iff_ae [MeasurableSpace Ω] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {Y : ℤ → Ω → α} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hY : ∀ i, AEMeasurable (Y i) μ) (w : ℕ) (q : ContextPredictor w α) :
    sourceLossENNReal Y μ w q ≠ ∞ ↔ ∀ᵐ ω ∂μ, q (pastWindow Y 0 w ω) (Y 0 ω) ≠ 0 := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  have hmeas : AEMeasurable (fun ω ↦ negLog2ENNReal (q (pastWindow Y 0 w ω) (Y 0 ω))) μ :=
    (measurable_of_finite_msc
      (fun p : α × (Fin w → α) ↦ negLog2ENNReal (q p.2 p.1))).comp_aemeasurable
      ((hY 0).prodMk (aemeasurable_pastWindow hY 0 w))
  refine ⟨fun htop ↦ ?_, fun hae ↦ ?_⟩
  · have hlt := ae_lt_top' hmeas htop
    filter_upwards [hlt] with ω hω
    exact (negLog2ENNReal_ne_top_iff (PMF.apply_ne_top _ _)).1 hω.ne
  · let M : ℝ≥0∞ :=
      ∑ p : {p : (Fin w → α) × α // q p.1 p.2 ≠ 0}, negLog2ENNReal (q p.1.1 p.1.2)
    have hM_ne_top : M ≠ ∞ := ENNReal.sum_ne_top.mpr fun p _ ↦
      (negLog2ENNReal_ne_top_iff (PMF.apply_ne_top _ _)).2 p.2
    have hle : (fun ω ↦ negLog2ENNReal (q (pastWindow Y 0 w ω) (Y 0 ω))) ≤ᵐ[μ] fun _ ↦ M := by
      filter_upwards [hae] with ω hω
      exact Finset.single_le_sum (f := fun p : {p : (Fin w → α) × α // q p.1 p.2 ≠ 0} ↦
        negLog2ENNReal (q p.1.1 p.1.2)) (fun _ _ ↦ zero_le)
        (Finset.mem_univ ⟨(pastWindow Y 0 w ω, Y 0 ω), hω⟩)
    rw [sourceLossENNReal_def]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hM_ne_top (measure_ne_top μ Set.univ))
      ((lintegral_mono_ae hle).trans_eq (lintegral_const M))

lemma sourceLossReal_eq_integral_of_ne_top [MeasurableSpace Ω] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {Y : ℤ → Ω → α} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hY : ∀ i, AEMeasurable (Y i) μ) (w : ℕ) {q : ContextPredictor w α}
    (hq : sourceLossENNReal Y μ w q ≠ ∞) :
    sourceLossReal Y μ w q =
      ∫ ω, (negLog2ENNReal (q (pastWindow Y 0 w ω) (Y 0 ω))).toReal ∂μ := by
  have _ : Fintype α := Fintype.ofFinite α
  have hmeas : AEMeasurable (fun ω ↦ negLog2ENNReal (q (pastWindow Y 0 w ω) (Y 0 ω))) μ :=
    (measurable_of_finite_msc
      (fun p : α × (Fin w → α) ↦ negLog2ENNReal (q p.2 p.1))).comp_aemeasurable
      ((hY 0).prodMk (aemeasurable_pastWindow hY 0 w))
  have hae : ∀ᵐ ω ∂μ, negLog2ENNReal (q (pastWindow Y 0 w ω) (Y 0 ω)) < ∞ := by
    filter_upwards [(sourceLossENNReal_ne_top_iff_ae hY w q).1 hq] with ω hω
    exact lt_top_iff_ne_top.mpr ((negLog2ENNReal_ne_top_iff (PMF.apply_ne_top _ _)).2 hω)
  rw [sourceLossReal_def, sourceLossENNReal_def, integral_toReal hmeas hae]

/-- **Ergodic empirical-to-population log-loss convergence (`eq:empirical-to-population-loss`).**
For any two-sided ergodic source `{Y_i}` on a finite alphabet and any `w`-context predictor `q`
with finite expected log-loss (`sourceLossENNReal Y μ w q ≠ ∞`), the normalized empirical log-loss
`(n : ℝ)⁻¹ * empiricalLossReal q (Y_1^n)` converges `μ`-almost surely to `L_Y(q)`. -/
theorem tendsto_ae_empiricalSourceLoss [MeasurableSpace Ω] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {Y : ℤ → Ω → α} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : IsTwoSidedErgodic Y μ) (w : ℕ) {q : ContextPredictor w α}
    (hq : sourceLossENNReal Y μ w q ≠ ∞) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * empiricalLossReal q (List.ofFn fun i : Fin n ↦ Y (i.1 + 1) ω))
      atTop (𝓝 (sourceLossReal Y μ w q)) := by
  have _ : Fintype α := Fintype.ofFinite α
  have _ : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure μ
  have _ : Nonempty α := ⟨Y 0 (Classical.arbitrary Ω)⟩
  have hstat := hY.isTwoSidedStationary
  have hpos_erg : IsErgodicProcess (posView Y 1) μ := hY.isErgodicProcess_posView 1
  let Φ : (ℕ → α) → Fin (w + 1) → α := fun x j ↦ x j.1
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1
  let W : ℕ → Ω → Fin (w + 1) → α := slidingBlockFactor Φ (posView Y 1)
  have hW_erg : IsErgodicProcess W μ := hpos_erg.slidingBlockFactor hΦ
  let lossFn : (Fin (w + 1) → α) → ℝ := fun u ↦
    (negLog2ENNReal (q (fun j : Fin w ↦ u j.castSucc) (u (Fin.last w)))).toReal
  have hloss_meas : Measurable lossFn := measurable_of_finite_msc lossFn
  have hloss_int : Integrable (fun ω ↦ lossFn (W 0 ω)) μ := by
    let B : ℝ := Finset.univ.sup' Finset.univ_nonempty fun u : Fin (w + 1) → α ↦ |lossFn u|
    refine Integrable.of_bound
      ((hloss_meas.comp_aemeasurable (hW_erg.aemeasurable 0)).aestronglyMeasurable) B ?_
    exact ae_of_all μ fun ω ↦ by
      simpa only [Real.norm_eq_abs] using
        Finset.le_sup' (f := fun u : Fin (w + 1) → α ↦ |lossFn u|) (Finset.mem_univ (W 0 ω))
  have hbirkhoff := hW_erg.ae_tendsto_cesaro_integral hloss_meas hloss_int
  have hae0 : ∀ᵐ ω ∂μ, q (pastWindow Y 0 w ω) (Y 0 ω) ≠ 0 :=
    (sourceLossENNReal_ne_top_iff_ae hstat.1 w q).1 hq
  have hae_k : ∀ᵐ ω ∂μ, ∀ k : ℕ,
      q (fun j : Fin w ↦ W k ω j.castSucc) (W k ω (Fin.last w)) ≠ 0 := by
    rw [ae_all_iff]
    intro k
    have hid : IdentDistrib (fun ω ↦ (pastWindow Y 0 w ω, Y 0 ω))
        (fun ω ↦ (fun j : Fin w ↦ W k ω j.castSucc, W k ω (Fin.last w))) μ μ := by
      let idx : Fin (w + 1) → ℤ := fun j ↦ if hj : j.1 < w then (0 : ℤ) - w + j.1 else 0
      have hid0 := hstat.identDistrib_fin idx (k + w + 1)
      let split : (Fin (w + 1) → α) → (Fin w → α) × α :=
        fun u ↦ (fun j : Fin w ↦ u j.castSucc, u (Fin.last w))
      have hsplit : Measurable split := measurable_of_finite_msc split
      have hlhs : split ∘ (fun ω i ↦ Y (idx i) ω) =
          fun ω ↦ (pastWindow Y 0 w ω, Y 0 ω) := by
        ext ω <;> simp [split, idx, pastWindow_apply]
      have hrhs : split ∘ (fun ω i ↦ Y (idx i + (k + w + 1)) ω) =
          fun ω ↦ (fun j : Fin w ↦ W k ω j.castSucc, W k ω (Fin.last w)) := by
        ext ω
        · simp only [Function.comp_apply, split, W, slidingBlockFactor_apply,
            TauCeti.Probability.processShift_apply, posView_apply, Fin.val_castSucc,
            Fin.is_lt, ↓reduceDIte, idx, Φ]
          congr 1; omega
        · simp only [Function.comp_apply, split, W, slidingBlockFactor_apply,
            TauCeti.Probability.processShift_apply, posView_apply, Fin.val_last, lt_self_iff_false,
            ↓reduceDIte, idx, Φ]
          congr 1; omega
      simpa only [hlhs, hrhs] using hid0.comp hsplit
    have hm : MeasurableSet {u : (Fin w → α) × α | q u.1 u.2 = 0} :=
      (Set.toFinite _).measurableSet
    rw [ae_iff] at hae0 ⊢
    have heq := hid.measure_mem_eq hm
    simp only [Set.preimage, Set.mem_ofPred_eq, not_not] at heq hae0 ⊢
    exact heq.symm.trans hae0
  have hint_eq : ∫ ω', lossFn (W 0 ω') ∂μ = sourceLossReal Y μ w q := by
    rw [sourceLossReal_eq_integral_of_ne_top hstat.1 w hq]
    let idx : Fin (w + 1) → ℤ := fun j ↦ (1 : ℤ) + j.1
    have hid := (hstat.identDistrib_fin idx (-((w : ℤ) + 1))).symm
    have hlhs : (fun ω (j : Fin (w + 1)) ↦ Y (idx j + -((w : ℤ) + 1)) ω) =
        fun ω j ↦ if hj : j.1 < w then pastWindow Y 0 w ω ⟨j.1, hj⟩ else Y 0 ω := by
      ext ω j
      by_cases hj : j.1 < w
      · simp [idx, hj, pastWindow_apply]; congr 1; omega
      · have hjw : j.1 = w := by omega
        simp [idx, hjw]; congr 1; omega
    have hrhs : (fun ω (j : Fin (w + 1)) ↦ Y (idx j) ω) = W 0 := by
      ext ω j
      simp [idx, W, slidingBlockFactor_apply, TauCeti.Probability.processShift_apply,
        posView_apply, Φ]
    rw [hrhs, hlhs] at hid
    have heq := (hid.comp hloss_meas).integral_eq
    refine heq.symm.trans (integral_congr_ae (ae_of_all μ fun ω ↦ ?_))
    have h1 : (fun j : Fin w ↦ if hj : (j.castSucc : Fin (w + 1)).1 < w then
        pastWindow Y 0 w ω ⟨(j.castSucc : Fin (w + 1)).1, hj⟩ else Y 0 ω) =
        pastWindow Y 0 w ω := by
      ext j; simp [j.isLt]
    have h2 : (if hj : (Fin.last w).1 < w then
        pastWindow Y 0 w ω ⟨(Fin.last w).1, hj⟩ else Y 0 ω) = Y 0 ω := by
      simp
    dsimp only [Function.comp_apply, lossFn]
    rw [h1, h2]
  filter_upwards [hbirkhoff, hae_k] with ω hω_birk hω_nz
  rw [hint_eq] at hω_birk
  have hsub_tendsto : Tendsto (fun n : ℕ ↦ n - w) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + w, fun n hn ↦ by omega⟩
  have hcomp := hω_birk.comp hsub_tendsto
  have hratio : Tendsto (fun n : ℕ ↦ ((n - w : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h1 : (fun n : ℕ ↦ ((n - w : ℕ) : ℝ) / (n : ℝ)) =ᶠ[atTop]
        fun n : ℕ ↦ 1 - (w : ℝ) / (n : ℝ) := by
      rw [Filter.EventuallyEq, eventually_atTop]
      refine ⟨max w 1, fun n hn ↦ ?_⟩
      have hnw : w ≤ n := (le_max_left w 1).trans hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hnw, sub_div, div_self hn0]
    have hlim : Tendsto (fun n : ℕ ↦ 1 - (w : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hlim
    exact hlim.congr' h1.symm
  have hmul := hratio.mul hcomp
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  rw [Filter.EventuallyEq, eventually_atTop]
  refine ⟨w + 1, fun n hn ↦ ?_⟩
  have hnw_pos : 0 < n - w := by omega
  have hnw_ne : ((n - w : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnw_pos.ne'
  dsimp only [Function.comp_apply]
  rw [div_eq_mul_inv]
  have hmul_eq : (↑(n - w) * (↑n : ℝ)⁻¹) *
      ((↑(n - w))⁻¹ * ∑ k ∈ Finset.range (n - w), lossFn (W k ω)) =
      (↑n)⁻¹ * ∑ k ∈ Finset.range (n - w), lossFn (W k ω) := by
    field_simp [hnw_ne]
  rw [hmul_eq]
  congr 1
  symm
  have hsum_eq : empiricalLossReal q (List.ofFn fun i : Fin n ↦ Y (i.1 + 1) ω) =
      ∑ i : Fin (n - w), lossFn (W i.1 ω) := by
    have hlen : (List.ofFn fun i : Fin n ↦ Y (i.1 + 1) ω).length = n := List.length_ofFn
    have h1 (i : ℕ) (hi : i + w < n) :
        (fun j : Fin w ↦ (List.ofFn fun k : Fin n ↦ Y (k.1 + 1) ω)[i + j.1]'(by omega)) =
          fun j : Fin w ↦ W i ω j.castSucc := by
      ext j
      simp only [List.getElem_ofFn, W, slidingBlockFactor_apply,
        TauCeti.Probability.processShift_apply, posView_apply, Φ, Fin.val_castSucc]
      exact congrArg (Y · ω) (by omega)
    have h2 (i : ℕ) (hi : i + w < n) :
        (List.ofFn fun k : Fin n ↦ Y (k.1 + 1) ω)[i + w]'(by omega) = W i ω (Fin.last w) := by
      simp only [List.getElem_ofFn, W, slidingBlockFactor_apply,
        TauCeti.Probability.processShift_apply, posView_apply, Φ, Fin.val_last]
      exact congrArg (Y · ω) (by omega)
    have hnz : ∀ i : Fin ((List.ofFn fun i : Fin n ↦ Y (i.1 + 1) ω).length - w),
        negLog2ENNReal (q
          (fun j : Fin w ↦ (List.ofFn fun k : Fin n ↦ Y (k.1 + 1) ω)[i.1 + j.1]'(by omega))
          ((List.ofFn fun k : Fin n ↦ Y (k.1 + 1) ω)[i.1 + w]'(by omega))) ≠ ∞ := by
      intro i
      have hi : i.1 + w < n := by have := i.isLt; omega
      rw [h1 i.1 hi, h2 i.1 hi]
      exact (negLog2ENNReal_ne_top_iff (PMF.apply_ne_top _ _)).2 (hω_nz i.1)
    rw [empiricalLossReal_def, empiricalLossENNReal_def, ENNReal.toReal_sum fun i _ ↦ hnz i]
    let eFin : Fin ((List.ofFn fun i : Fin n ↦ Y (i.1 + 1) ω).length - w) ≃ Fin (n - w) :=
      finCongr (by rw [hlen])
    refine Finset.sum_equiv eFin (fun _ ↦ by simp) fun i _ ↦ ?_
    have hi : i.1 + w < n := by have := i.isLt; omega
    dsimp only [lossFn]
    rw [show (eFin i).1 = i.1 from rfl, h1 i.1 hi, h2 i.1 hi]
  rw [hsum_eq, Fin.sum_univ_eq_sum_range (fun k ↦ lossFn (W k ω)) (n - w)]

end EntropyAndLoss

end Papers.arxiv_2605_13485


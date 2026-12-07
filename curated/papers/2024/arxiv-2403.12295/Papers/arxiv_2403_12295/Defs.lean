module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Gazin, Ruth Heller, Ariane Marandon,
   Etienne Roquain, "Selecting informative conformal prediction sets with false coverage rate
   control", arXiv:2403.12295 (v2), https://arxiv.org/abs/2403.12295, DOI:
   https://doi.org/10.1093/jrsssb/qkae120. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.MultipleTesting.StepUp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.LeftRight

import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Measure.Real

/-!
# Core Definitions for Informative Selective Conformal Prediction Sets

Core conformal and selective-inference definitions for Gazin, Heller, Marandon, and Roquain,
*Selecting informative conformal prediction sets with false coverage rate control*
(`arXiv:2403.12295v2`, `GHRM24_Rev.tex`).

## Main declarations

- **Conformal prediction sets**: `conformalPredSet`, `conformalFinPredSet`.
- **Score regularity, calibrated $p$-values, and calibration order statistics**:
  `HasNoScoreTies`, `IsCadlagScore`, `fullCalibratedPValue`, `classCalibratedPValue`,
  `calScoreOrderStat`, `calScoreOrderStatReal`.
- **Informative subset collections and $\mathcal{I}$-adjusted $p$-values**:
  `IsDownwardClosed`, `IsIntervalDownwardClosed`, `IsRightContInformativeAt`, `adjustedPValue`.
- **Selective prediction set procedures, error/power criteria, `InfoSP`, post-processing, and
  iterative BH**: `SelectivePredSet`, `SelectivePredSet.IsInformative`, `selectiveFCP`,
  `selectiveFCR`, `resolutionAdjustedPowerClassif`, `resolutionAdjustedPowerRegress`,
  `informativeFDP`, `informativeFDR`, `infoSPSelection`, `infoSPThreshold`, `infoSPProc`,
  `postProcessClassif`, `postProcessClassifFull`, `iterativeBHStep`, `iterativeBH`.

## Source correspondence

From `GHRM24_Rev.tex` (`arXiv:2403.12295v2`):
- `\eqref{PSuncorrected}`, `\label{as:noties}`, `\eqref{standardpvalue}`, `\eqref{confpvalues0}`,
  `\label{rem:caldepth}`: `conformalPredSet`, `conformalFinPredSet`, `HasNoScoreTies`,
  `IsCadlagScore`, `fullCalibratedPValue`, `classCalibratedPValue`, `calScoreOrderStat`,
  `calScoreOrderStatReal`.
- `\label{assI}`, `\eqref{qformula}`: `IsDownwardClosed`, `IsIntervalDownwardClosed`,
  `IsRightContInformativeAt`, `adjustedPValue`.
- `\eqref{equFSP}`--`\eqref{equFDRcondmodel}`, `\eqref{equPower}`, `\label{def:basic}`,
  `\label{rem:iterativeBH}`, and Section 5 post-processing: `SelectivePredSet`,
  `SelectivePredSet.IsInformative`, `selectiveFCP`, `selectiveFCR`,
  `resolutionAdjustedPowerClassif`, `resolutionAdjustedPowerRegress`, `informativeFDP`,
  `informativeFDR`, `infoSPSelection`, `infoSPThreshold`, `infoSPProc`, `postProcessClassif`,
  `postProcessClassifFull`, `iterativeBHStep`, `iterativeBH`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Finset ENNReal

namespace Papers.arxiv_2403_12295

open Statistics

/-! ### 1. Conformal prediction sets -/

section ConformalPredictionSets

/-- Uncorrected conformal prediction set `{y | t < p y}` at threshold `t`. -/
def conformalPredSet {𝒴 : Type*} (p : 𝒴 → ℝ) (t : ℝ) : Set 𝒴 :=
  {y | t < p y}

/-- Definitional equality for `conformalPredSet`. -/
theorem conformalPredSet_def {𝒴 : Type*} (p : 𝒴 → ℝ) (t : ℝ) :
    conformalPredSet p t = {y | t < p y} := rfl

@[simp, grind =]
theorem mem_conformalPredSet_iff {𝒴 : Type*} (p : 𝒴 → ℝ) (t : ℝ) (y : 𝒴) :
    y ∈ conformalPredSet p t ↔ t < p y := Iff.rfl

/-- `conformalPredSet p` is antitone in the level `t`. -/
theorem conformalPredSet_anti_level {𝒴 : Type*} (p : 𝒴 → ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    conformalPredSet p t₂ ⊆ conformalPredSet p t₁ := fun _ hy ↦ lt_of_le_of_lt ht hy

/-- `conformalPredSet · t` is monotone in the `p`-value function `p`. -/
theorem conformalPredSet_mono_pvalues {𝒴 : Type*} {p₁ p₂ : 𝒴 → ℝ} (hp : ∀ y, p₁ y ≤ p₂ y)
    (t : ℝ) : conformalPredSet p₁ t ⊆ conformalPredSet p₂ t :=
  fun y hy ↦ lt_of_lt_of_le hy (hp y)

/-- Finite conformal prediction set `{y ∈ univ | t < p y}` on a finite label space `𝒴`. -/
noncomputable def conformalFinPredSet {𝒴 : Type*} [Fintype 𝒴] (p : 𝒴 → ℝ) (t : ℝ) : Finset 𝒴 :=
  by classical exact Finset.univ.filter fun y ↦ t < p y

/-- Definitional equality for `conformalFinPredSet`. -/
theorem conformalFinPredSet_def {𝒴 : Type*} [Fintype 𝒴] (p : 𝒴 → ℝ) (t : ℝ) :
    conformalFinPredSet p t = @Finset.filter 𝒴 (fun y ↦ t < p y) (Classical.decPred _)
      Finset.univ := by
  classical
  unfold conformalFinPredSet
  congr! 1

@[simp, grind =]
theorem mem_conformalFinPredSet_iff {𝒴 : Type*} [Fintype 𝒴] (p : 𝒴 → ℝ) (t : ℝ) (y : 𝒴) :
    y ∈ conformalFinPredSet p t ↔ t < p y := by
  classical
  simp [conformalFinPredSet]

@[simp]
theorem coe_conformalFinPredSet {𝒴 : Type*} [Fintype 𝒴] (p : 𝒴 → ℝ) (t : ℝ) :
    (conformalFinPredSet p t : Set 𝒴) = conformalPredSet p t := by
  ext y
  simp


end ConformalPredictionSets

/-! ### 2. Regularity assumptions, conformal p-values, and order-statistic threshold -/

section ConformalPValues

/-- Almost-sure no-ties condition on calibration and test nonconformity scores
`j ↦ S (Y j ω) (X j ω)`. -/
def HasNoScoreTies {κ 𝒳 𝒴 Ω : Type*} [MeasurableSpace Ω] (S : 𝒴 → 𝒳 → ℝ)
    (X : κ → Ω → 𝒳) (Y : κ → Ω → 𝒴) (μ : Measure Ω) : Prop :=
  ∀ᵐ ω ∂μ, Function.Injective fun j : κ ↦ S (Y j ω) (X j ω)

/-- Definitional equality for `HasNoScoreTies`. -/
theorem hasNoScoreTies_def {κ 𝒳 𝒴 Ω : Type*} [MeasurableSpace Ω] (S : 𝒴 → 𝒳 → ℝ)
    (X : κ → Ω → 𝒳) (Y : κ → Ω → 𝒴) (μ : Measure Ω) :
    HasNoScoreTies S X Y μ = ∀ᵐ ω ∂μ, Function.Injective fun j : κ ↦ S (Y j ω) (X j ω) := rfl

@[simp, grind =]
theorem hasNoScoreTies_iff {κ 𝒳 𝒴 Ω : Type*} [MeasurableSpace Ω] (S : 𝒴 → 𝒳 → ℝ)
    (X : κ → Ω → 𝒳) (Y : κ → Ω → 𝒴) (μ : Measure Ω) :
    HasNoScoreTies S X Y μ ↔ ∀ᵐ ω ∂μ, Function.Injective fun j : κ ↦ S (Y j ω) (X j ω) :=
  Iff.rfl

/-- Càdlàg score regularity in regression: for every `x : 𝒳`, `y ↦ S y x` is right-continuous
(`ContinuousWithinAt _ (Set.Ici y) y`) and admits finite left limits. -/
def IsCadlagScore {𝒳 : Type*} (S : ℝ → 𝒳 → ℝ) : Prop :=
  ∀ x : 𝒳, (∀ y : ℝ, ContinuousWithinAt (fun y' ↦ S y' x) (Set.Ici y) y) ∧
    (∀ y : ℝ, ∃ l : ℝ, Tendsto (fun y' ↦ S y' x) (𝓝[Set.Iio y] y) (𝓝 l))

/-- Definitional equality for `IsCadlagScore`. -/
theorem isCadlagScore_def {𝒳 : Type*} (S : ℝ → 𝒳 → ℝ) :
    IsCadlagScore S =
      (∀ x : 𝒳, (∀ y : ℝ, ContinuousWithinAt (fun y' ↦ S y' x) (Set.Ici y) y) ∧
        (∀ y : ℝ, ∃ l : ℝ, Tendsto (fun y' ↦ S y' x) (𝓝[Set.Iio y] y) (𝓝 l))) := rfl

@[simp, grind =]
theorem isCadlagScore_iff {𝒳 : Type*} (S : ℝ → 𝒳 → ℝ) :
    IsCadlagScore S ↔
      (∀ x : 𝒳, (∀ y : ℝ, ContinuousWithinAt (fun y' ↦ S y' x) (Set.Ici y) y) ∧
        (∀ y : ℝ, ∃ l : ℝ, Tendsto (fun y' ↦ S y' x) (𝓝[Set.Iio y] y) (𝓝 l))) :=
  Iff.rfl

/-- Any score function continuous in `y` for each fixed `x` satisfies `IsCadlagScore`. -/
theorem IsCadlagScore.of_continuous {𝒳 : Type*} {S : ℝ → 𝒳 → ℝ}
    (hS : ∀ x : 𝒳, Continuous fun y ↦ S y x) : IsCadlagScore S :=
  fun x ↦ ⟨fun _ ↦ (hS x).continuousAt.continuousWithinAt,
    fun y ↦ ⟨S y x, (hS x).continuousAt.continuousWithinAt⟩⟩

/-- Full-calibrated conformal `p`-value:
`((1 + #{j | S y x ≤ S (Ycal j) (Xcal j)}) : ℝ) / (#κ + 1)`. -/
noncomputable def fullCalibratedPValue {κ 𝒳 𝒴 : Type*} [Fintype κ] (S : 𝒴 → 𝒳 → ℝ)
    (Xcal : κ → 𝒳) (Ycal : κ → 𝒴) (x : 𝒳) (y : 𝒴) : ℝ := by
  classical
  exact ((1 + #(Finset.univ.filter fun j : κ ↦ S y x ≤ S (Ycal j) (Xcal j)) : ℕ) : ℝ) /
    ((Fintype.card κ + 1 : ℕ) : ℝ)

/-- Definitional equality for `fullCalibratedPValue`. -/
theorem fullCalibratedPValue_def {κ 𝒳 𝒴 : Type*} [Fintype κ] (S : 𝒴 → 𝒳 → ℝ)
    (Xcal : κ → 𝒳) (Ycal : κ → 𝒴) (x : 𝒳) (y : 𝒴) :
    fullCalibratedPValue S Xcal Ycal x y =
      ((1 + #(@Finset.filter κ (fun j : κ ↦ S y x ≤ S (Ycal j) (Xcal j))
        (Classical.decPred _) Finset.univ) : ℕ) : ℝ) / ((Fintype.card κ + 1 : ℕ) : ℝ) := by
  classical
  unfold fullCalibratedPValue
  congr! 2

/-- Lower bound `1 / (#κ + 1) ≤ fullCalibratedPValue`. -/
theorem one_div_le_fullCalibratedPValue {κ 𝒳 𝒴 : Type*} [Fintype κ] (S : 𝒴 → 𝒳 → ℝ)
    (Xcal : κ → 𝒳) (Ycal : κ → 𝒴) (x : 𝒳) (y : 𝒴) :
    1 / ((Fintype.card κ + 1 : ℕ) : ℝ) ≤ fullCalibratedPValue S Xcal Ycal x y := by
  classical
  rw [fullCalibratedPValue_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  norm_cast
  omega

/-- Positivity of `fullCalibratedPValue`. -/
theorem fullCalibratedPValue_pos {κ 𝒳 𝒴 : Type*} [Fintype κ] (S : 𝒴 → 𝒳 → ℝ)
    (Xcal : κ → 𝒳) (Ycal : κ → 𝒴) (x : 𝒳) (y : 𝒴) :
    0 < fullCalibratedPValue S Xcal Ycal x y :=
  lt_of_lt_of_le (by positivity) (one_div_le_fullCalibratedPValue S Xcal Ycal x y)

/-- Upper bound `fullCalibratedPValue ≤ 1`. -/
theorem fullCalibratedPValue_le_one {κ 𝒳 𝒴 : Type*} [Fintype κ] (S : 𝒴 → 𝒳 → ℝ)
    (Xcal : κ → 𝒳) (Ycal : κ → 𝒴) (x : 𝒳) (y : 𝒴) :
    fullCalibratedPValue S Xcal Ycal x y ≤ 1 := by
  classical
  rw [fullCalibratedPValue_def, div_le_one (by positivity)]
  norm_cast
  have hle : #(Finset.univ.filter fun j : κ ↦ S y x ≤ S (Ycal j) (Xcal j)) ≤ Fintype.card κ := by
    simpa using Finset.card_filter_le Finset.univ (fun j : κ ↦ S y x ≤ S (Ycal j) (Xcal j))
  omega

/-- `fullCalibratedPValue` takes values in `[0, 1]`. -/
theorem fullCalibratedPValue_mem_Icc {κ 𝒳 𝒴 : Type*} [Fintype κ] (S : 𝒴 → 𝒳 → ℝ)
    (Xcal : κ → 𝒳) (Ycal : κ → 𝒴) (x : 𝒳) (y : 𝒴) :
    fullCalibratedPValue S Xcal Ycal x y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(fullCalibratedPValue_pos S Xcal Ycal x y).le, fullCalibratedPValue_le_one S Xcal Ycal x y⟩

/-- `fullCalibratedPValue` is antitone in the test score `S y x`. -/
theorem fullCalibratedPValue_anti_score {κ 𝒳 𝒴 : Type*} [Fintype κ] (S : 𝒴 → 𝒳 → ℝ)
    (Xcal : κ → 𝒳) (Ycal : κ → 𝒴) {x x' : 𝒳} {y y' : 𝒴} (h : S y x ≤ S y' x') :
    fullCalibratedPValue S Xcal Ycal x' y' ≤ fullCalibratedPValue S Xcal Ycal x y := by
  classical
  rw [fullCalibratedPValue_def, fullCalibratedPValue_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  norm_cast
  refine Nat.add_le_add_left (Finset.card_le_card fun j hj ↦ ?_) 1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact h.trans hj

/-- Measurability of `ω ↦ fullCalibratedPValue S (Xcal · ω) (Ycal · ω) (Xtest ω) y`. -/
theorem measurable_fullCalibratedPValue {κ 𝒳 𝒴 Ω : Type*} [Fintype κ] [MeasurableSpace Ω]
    (S : 𝒴 → 𝒳 → ℝ) (Xcal : κ → Ω → 𝒳) (Ycal : κ → Ω → 𝒴) (Xtest : Ω → 𝒳) (y : 𝒴)
    (hcal : ∀ j, Measurable fun ω ↦ S (Ycal j ω) (Xcal j ω))
    (htest : Measurable fun ω ↦ S y (Xtest ω)) :
    Measurable fun ω ↦ fullCalibratedPValue S (fun j ↦ Xcal j ω) (fun j ↦ Ycal j ω)
      (Xtest ω) y := by
  classical
  have h_eq : (fun ω ↦ fullCalibratedPValue S (fun j ↦ Xcal j ω) (fun j ↦ Ycal j ω)
      (Xtest ω) y) = fun ω ↦
      ((1 + ∑ j : κ, (if S y (Xtest ω) ≤ S (Ycal j ω) (Xcal j ω) then (1 : ℕ) else 0) : ℕ) : ℝ) /
        ((Fintype.card κ + 1 : ℕ) : ℝ) := by
    ext ω
    rw [fullCalibratedPValue_def, Finset.card_filter]
  rw [h_eq]
  have hsum : Measurable fun ω ↦
      ∑ j : κ, (if S y (Xtest ω) ≤ S (Ycal j ω) (Xcal j ω) then (1 : ℕ) else 0) :=
    Finset.measurable_fun_sum _ fun j _ ↦
      Measurable.ite (measurableSet_le htest (hcal j)) measurable_const measurable_const
  exact ((measurable_of_countable (α := ℕ) Nat.cast).comp (measurable_const.add hsum)).div_const _

/-- Class-calibrated conformal `p`-value restricting calibration to examples with `Ycal j = y`. -/
noncomputable def classCalibratedPValue {κ 𝒳 𝒴 : Type*} [Fintype κ] (S : 𝒴 → 𝒳 → ℝ)
    (Xcal : κ → 𝒳) (Ycal : κ → 𝒴) (x : 𝒳) (y : 𝒴) : ℝ := by
  classical
  let D := Finset.univ.filter fun j : κ ↦ Ycal j = y
  exact ((1 + #(D.filter fun j ↦ S y x ≤ S y (Xcal j)) : ℕ) : ℝ) / ((#D + 1 : ℕ) : ℝ)

/-- Definitional equality for `classCalibratedPValue`. -/
theorem classCalibratedPValue_def {κ 𝒳 𝒴 : Type*} [Fintype κ] (S : 𝒴 → 𝒳 → ℝ)
    (Xcal : κ → 𝒳) (Ycal : κ → 𝒴) (x : 𝒳) (y : 𝒴) :
    classCalibratedPValue S Xcal Ycal x y =
      let D := @Finset.filter κ (fun j : κ ↦ Ycal j = y) (Classical.decPred _) Finset.univ
      ((1 + #(@Finset.filter κ (fun j ↦ S y x ≤ S y (Xcal j)) (Classical.decPred _) D) : ℕ) : ℝ) /
        ((#D + 1 : ℕ) : ℝ) := by
  classical
  unfold classCalibratedPValue
  dsimp only

/-- Positivity of `classCalibratedPValue`. -/
theorem classCalibratedPValue_pos {κ 𝒳 𝒴 : Type*} [Fintype κ] (S : 𝒴 → 𝒳 → ℝ)
    (Xcal : κ → 𝒳) (Ycal : κ → 𝒴) (x : 𝒳) (y : 𝒴) :
    0 < classCalibratedPValue S Xcal Ycal x y := by
  classical
  rw [classCalibratedPValue_def]
  dsimp only
  positivity

/-- Upper bound `classCalibratedPValue ≤ 1`. -/
theorem classCalibratedPValue_le_one {κ 𝒳 𝒴 : Type*} [Fintype κ] (S : 𝒴 → 𝒳 → ℝ)
    (Xcal : κ → 𝒳) (Ycal : κ → 𝒴) (x : 𝒳) (y : 𝒴) :
    classCalibratedPValue S Xcal Ycal x y ≤ 1 := by
  classical
  rw [classCalibratedPValue_def]
  dsimp only
  rw [div_le_one (by positivity)]
  norm_cast
  have hle := Finset.card_filter_le (Finset.univ.filter fun j : κ ↦ Ycal j = y)
    (fun j ↦ S y x ≤ S y (Xcal j))
  omega

/-- `classCalibratedPValue` takes values in `[0, 1]`. -/
theorem classCalibratedPValue_mem_Icc {κ 𝒳 𝒴 : Type*} [Fintype κ] (S : 𝒴 → 𝒳 → ℝ)
    (Xcal : κ → 𝒳) (Ycal : κ → 𝒴) (x : 𝒳) (y : 𝒴) :
    classCalibratedPValue S Xcal Ycal x y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(classCalibratedPValue_pos S Xcal Ycal x y).le, classCalibratedPValue_le_one S Xcal Ycal x y⟩

/-- When no calibration example has label `y`, `classCalibratedPValue` equals `1`. -/
theorem classCalibratedPValue_eq_one_of_forall_ne {κ 𝒳 𝒴 : Type*} [Fintype κ] (S : 𝒴 → 𝒳 → ℝ)
    (Xcal : κ → 𝒳) (Ycal : κ → 𝒴) (x : 𝒳) (y : 𝒴) (h : ∀ j : κ, Ycal j ≠ y) :
    classCalibratedPValue S Xcal Ycal x y = 1 := by
  classical
  rw [classCalibratedPValue_def]
  have hD : (Finset.univ.filter fun j : κ ↦ Ycal j = y) = ∅ := by
    ext j
    simp [h j]
  simp [hD]

/-- Measurability of `ω ↦ classCalibratedPValue S (Xcal · ω) Ycal (Xtest ω) y` when calibration
labels `Ycal` are deterministic. -/
theorem measurable_classCalibratedPValue {κ 𝒳 𝒴 Ω : Type*} [Fintype κ] [MeasurableSpace Ω]
    (S : 𝒴 → 𝒳 → ℝ) (Xcal : κ → Ω → 𝒳) (Ycal : κ → 𝒴) (Xtest : Ω → 𝒳) (y : 𝒴)
    (hcal : ∀ j, Measurable fun ω ↦ S y (Xcal j ω))
    (htest : Measurable fun ω ↦ S y (Xtest ω)) :
    Measurable fun ω ↦ classCalibratedPValue S (fun j ↦ Xcal j ω) Ycal (Xtest ω) y := by
  classical
  let D : Finset κ := Finset.univ.filter fun j : κ ↦ Ycal j = y
  have h_eq : (fun ω ↦ classCalibratedPValue S (fun j ↦ Xcal j ω) Ycal (Xtest ω) y) =
      fun ω ↦ ((1 + ∑ j ∈ D, (if S y (Xtest ω) ≤ S y (Xcal j ω) then (1 : ℕ) else 0) : ℕ) : ℝ) /
        ((#D + 1 : ℕ) : ℝ) := by
    ext ω
    rw [classCalibratedPValue_def]
    dsimp only
    rw [Finset.card_filter]
  rw [h_eq]
  have hsum : Measurable fun ω ↦
      ∑ j ∈ D, (if S y (Xtest ω) ≤ S y (Xcal j ω) then (1 : ℕ) else 0) :=
    Finset.measurable_fun_sum _ fun j _ ↦
      Measurable.ite (measurableSet_le htest (hcal j)) measurable_const measurable_const
  exact ((measurable_of_countable (α := ℕ) Nat.cast).comp (measurable_const.add hsum)).div_const _

/-- `k`-th order statistic (`1`-indexed) of `s : Fin n → ℝ` in `EReal`, returning `⊥` at `k = 0`
and `⊤` when `n < k`. -/
noncomputable def calScoreOrderStat {n : ℕ} (s : Fin n → ℝ) (k : ℕ) : EReal :=
  if h0 : k = 0 then ⊥
  else if hle : k ≤ n then ((s (Tuple.sort s ⟨k - 1, by omega⟩) : ℝ) : EReal)
  else ⊤

/-- Real-valued `k`-th order statistic (`1`-indexed) of `s : Fin n → ℝ`, returning `0` outside
`1 ≤ k ≤ n`. -/
noncomputable def calScoreOrderStatReal {n : ℕ} (s : Fin n → ℝ) (k : ℕ) : ℝ :=
  if h : 1 ≤ k ∧ k ≤ n then s (Tuple.sort s ⟨k - 1, by omega⟩) else 0

/-- Definitional equality for `calScoreOrderStat`. -/
theorem calScoreOrderStat_def {n : ℕ} (s : Fin n → ℝ) (k : ℕ) :
    calScoreOrderStat s k =
      if h0 : k = 0 then ⊥
      else if hle : k ≤ n then ((s (Tuple.sort s ⟨k - 1, by omega⟩) : ℝ) : EReal)
      else ⊤ := rfl

/-- Definitional equality for `calScoreOrderStatReal`. -/
theorem calScoreOrderStatReal_def {n : ℕ} (s : Fin n → ℝ) (k : ℕ) :
    calScoreOrderStatReal s k =
      if h : 1 ≤ k ∧ k ≤ n then s (Tuple.sort s ⟨k - 1, by omega⟩) else 0 := rfl

/-- `0`-th order statistic is `⊥`. -/
@[simp]
theorem calScoreOrderStat_zero {n : ℕ} (s : Fin n → ℝ) :
    calScoreOrderStat s 0 = ⊥ := by simp [calScoreOrderStat_def]

/-- Order statistic beyond the sample size `n` is `⊤`. -/
@[simp]
theorem calScoreOrderStat_of_lt {n : ℕ} (s : Fin n → ℝ) {k : ℕ} (hk : n < k) :
    calScoreOrderStat s k = ⊤ := by
  have hk0 : k ≠ 0 := by omega
  have hle : ¬ k ≤ n := not_le.mpr hk
  simp [calScoreOrderStat_def, hk0, hle]

/-- Inside `1 ≤ k ≤ n`, `calScoreOrderStat` coerces `calScoreOrderStatReal` to `EReal`. -/
theorem calScoreOrderStat_eq_coe {n : ℕ} (s : Fin n → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n) :
    calScoreOrderStat s k = (calScoreOrderStatReal s k : EReal) := by
  have hk0 : k ≠ 0 := by omega
  simp [calScoreOrderStat_def, calScoreOrderStatReal_def, hk0, hk1, hk2]


end ConformalPValues

/-! ### 3. Informative families and adjusted p-values -/

section AdjustedPValues

/-- Downward closure of a collection of prediction sets `ℐ : Set (Set 𝒴)`. -/
def IsDownwardClosed {𝒴 : Type*} (ℐ : Set (Set 𝒴)) : Prop :=
  ∀ ⦃C C' : Set 𝒴⦄, C' ⊆ C → C ∈ ℐ → C' ∈ ℐ

/-- Definitional equality for `IsDownwardClosed`. -/
theorem isDownwardClosed_def {𝒴 : Type*} (ℐ : Set (Set 𝒴)) :
    IsDownwardClosed ℐ = ∀ ⦃C C' : Set 𝒴⦄, C' ⊆ C → C ∈ ℐ → C' ∈ ℐ := rfl

@[simp, grind =]
theorem isDownwardClosed_iff {𝒴 : Type*} (ℐ : Set (Set 𝒴)) :
    IsDownwardClosed ℐ ↔ ∀ ⦃C C' : Set 𝒴⦄, C' ⊆ C → C ∈ ℐ → C' ∈ ℐ := Iff.rfl

/-- Downward closure restricted to intervals (`Set.OrdConnected`) of `ℝ`. -/
def IsIntervalDownwardClosed (ℐ : Set (Set ℝ)) : Prop :=
  ∀ ⦃C C' : Set ℝ⦄, C.OrdConnected → C'.OrdConnected → C' ⊆ C → C ∈ ℐ → C' ∈ ℐ

/-- Definitional equality for `IsIntervalDownwardClosed`. -/
theorem isIntervalDownwardClosed_def (ℐ : Set (Set ℝ)) :
    IsIntervalDownwardClosed ℐ =
      ∀ ⦃C C' : Set ℝ⦄, C.OrdConnected → C'.OrdConnected → C' ⊆ C → C ∈ ℐ → C' ∈ ℐ := rfl

@[simp, grind =]
theorem isIntervalDownwardClosed_iff (ℐ : Set (Set ℝ)) :
    IsIntervalDownwardClosed ℐ ↔
      ∀ ⦃C C' : Set ℝ⦄, C.OrdConnected → C'.OrdConnected → C' ⊆ C → C ∈ ℐ → C' ∈ ℐ := Iff.rfl

/-- Right-continuity of the informativeness indicator `t ↦ 1{conformalPredSet p t ∈ ℐ}` at
every `α ∈ (0, 1]`. -/
def IsRightContInformativeAt {𝒴 : Type*} (ℐ : Set (Set 𝒴)) (p : 𝒴 → ℝ) : Prop := by
  classical
  exact ∀ α ∈ Set.Ioc (0 : ℝ) 1,
    ContinuousWithinAt (fun t : ℝ ↦ if conformalPredSet p t ∈ ℐ then (1 : ℝ) else 0)
      (Set.Ici α) α

/-- Definitional equality for `IsRightContInformativeAt`. -/
theorem isRightContInformativeAt_def {𝒴 : Type*} (ℐ : Set (Set 𝒴)) (p : 𝒴 → ℝ) :
    IsRightContInformativeAt ℐ p =
      (∀ α ∈ Set.Ioc (0 : ℝ) 1,
        ContinuousWithinAt (fun t : ℝ ↦
          @ite ℝ (conformalPredSet p t ∈ ℐ) (Classical.propDecidable _) 1 0)
          (Set.Ici α) α) := rfl


/-- `ℐ`-adjusted `p`-value:
`inf {α ∈ (0, 1] | conformalPredSet p α ∈ ℐ}`, defaulting to `1` if the set is empty. -/
noncomputable def adjustedPValue {𝒴 : Type*} (ℐ : Set (Set 𝒴)) (p : 𝒴 → ℝ) : ℝ := by
  classical
  exact if ({α ∈ Set.Ioc (0 : ℝ) 1 | conformalPredSet p α ∈ ℐ}).Nonempty
    then sInf {α ∈ Set.Ioc (0 : ℝ) 1 | conformalPredSet p α ∈ ℐ}
    else 1

/-- Definitional equality for `adjustedPValue`. -/
theorem adjustedPValue_def {𝒴 : Type*} (ℐ : Set (Set 𝒴)) (p : 𝒴 → ℝ) :
    adjustedPValue ℐ p = by
      classical
      exact if ({α ∈ Set.Ioc (0 : ℝ) 1 | conformalPredSet p α ∈ ℐ}).Nonempty
        then sInf {α ∈ Set.Ioc (0 : ℝ) 1 | conformalPredSet p α ∈ ℐ}
        else 1 := rfl

/-- `0 ≤ adjustedPValue ℐ p`. -/
theorem adjustedPValue_nonneg {𝒴 : Type*} (ℐ : Set (Set 𝒴)) (p : 𝒴 → ℝ) :
    0 ≤ adjustedPValue ℐ p := by
  classical
  rw [adjustedPValue_def]
  split_ifs with hne
  · exact le_csInf hne fun α hα ↦ (Set.mem_ofPred_eq.mp hα).1.1.le
  · norm_num

/-- `adjustedPValue ℐ p ≤ 1`. -/
theorem adjustedPValue_le_one {𝒴 : Type*} (ℐ : Set (Set 𝒴)) (p : 𝒴 → ℝ) :
    adjustedPValue ℐ p ≤ 1 := by
  classical
  rw [adjustedPValue_def]
  split_ifs with hne
  · obtain ⟨α, hα⟩ := hne
    have hα' := Set.mem_ofPred_eq.mp hα
    exact (csInf_le ⟨0, fun _ ht ↦ (Set.mem_ofPred_eq.mp ht).1.1.le⟩ hα).trans hα'.1.2
  · exact le_rfl

/-- `adjustedPValue ℐ p ∈ [0, 1]`. -/
theorem adjustedPValue_mem_Icc {𝒴 : Type*} (ℐ : Set (Set 𝒴)) (p : 𝒴 → ℝ) :
    adjustedPValue ℐ p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨adjustedPValue_nonneg ℐ p, adjustedPValue_le_one ℐ p⟩


end AdjustedPValues

/-! ### 4. Selective prediction sets, FCP/FCR, FDP/FDR, Power, InfoSP, and iterative BH -/

section SelectiveProcedures

/-- A selective prediction set procedure on index set `ι` and label space `𝒴`: a selected
subset `sel : Finset ι` paired with prediction sets `pred : ι → Set 𝒴`. -/
@[ext]
structure SelectivePredSet (ι 𝒴 : Type*) where
  /-- Selected test indices. -/
  sel : Finset ι
  /-- Constructed prediction set at each test index. -/
  pred : ι → Set 𝒴

/-- A selective prediction set procedure `R` is `ℐ`-informative if every selected prediction set
belongs to `ℐ`. -/
def SelectivePredSet.IsInformative {ι 𝒴 : Type*} (ℐ : Set (Set 𝒴))
    (R : SelectivePredSet ι 𝒴) : Prop :=
  ∀ i ∈ R.sel, R.pred i ∈ ℐ

/-- Definitional equality for `SelectivePredSet.IsInformative`. -/
theorem selectivePredSet_isInformative_def {ι 𝒴 : Type*} (ℐ : Set (Set 𝒴))
    (R : SelectivePredSet ι 𝒴) :
    R.IsInformative ℐ = ∀ i ∈ R.sel, R.pred i ∈ ℐ := rfl

@[simp, grind =]
theorem selectivePredSet_isInformative_iff {ι 𝒴 : Type*} (ℐ : Set (Set 𝒴))
    (R : SelectivePredSet ι 𝒴) :
    R.IsInformative ℐ ↔ ∀ i ∈ R.sel, R.pred i ∈ ℐ := Iff.rfl

/-- False coverage proportion (FCP) of a selective prediction set procedure `R` at true labels
`Y : ι → 𝒴`: `(# {i ∈ R.sel | Y i ∉ R.pred i}) / (max 1 #R.sel)`. -/
noncomputable def selectiveFCP {ι 𝒴 : Type*} (R : SelectivePredSet ι 𝒴) (Y : ι → 𝒴) : ℝ :=
  ((#(@Finset.filter ι (fun i ↦ Y i ∉ R.pred i) (Classical.decPred _) R.sel) : ℕ) : ℝ) /
    ((max 1 #(R.sel) : ℕ) : ℝ)

/-- Definitional equality for `selectiveFCP`. -/
theorem selectiveFCP_def {ι 𝒴 : Type*} (R : SelectivePredSet ι 𝒴) (Y : ι → 𝒴) :
    selectiveFCP R Y =
      ((#(@Finset.filter ι (fun i ↦ Y i ∉ R.pred i) (Classical.decPred _) R.sel) : ℕ) : ℝ) /
        ((max 1 #(R.sel) : ℕ) : ℝ) := rfl

/-- `0 ≤ selectiveFCP R Y`. -/
theorem selectiveFCP_nonneg {ι 𝒴 : Type*} (R : SelectivePredSet ι 𝒴) (Y : ι → 𝒴) :
    0 ≤ selectiveFCP R Y := by
  rw [selectiveFCP_def]
  positivity

/-- `selectiveFCP R Y ≤ 1`. -/
theorem selectiveFCP_le_one {ι 𝒴 : Type*} (R : SelectivePredSet ι 𝒴) (Y : ι → 𝒴) :
    selectiveFCP R Y ≤ 1 := by
  rw [selectiveFCP_def, div_le_one (by positivity)]
  norm_cast
  exact (@Finset.card_filter_le ι R.sel (fun i ↦ Y i ∉ R.pred i) (Classical.decPred _)).trans
    (le_max_right 1 #(R.sel))

/-- `selectiveFCP R Y = 0` when `R.sel = ∅`. -/
@[simp]
theorem selectiveFCP_of_sel_empty {ι 𝒴 : Type*} (R : SelectivePredSet ι 𝒴)
    (hsel : R.sel = ∅) (Y : ι → 𝒴) : selectiveFCP R Y = 0 := by
  simp [selectiveFCP_def, hsel]

/-- False coverage rate (FCR): `∫ ω, selectiveFCP (R ω) (Y ω) ∂μ`. -/
noncomputable def selectiveFCR {ι 𝒴 Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : Ω → SelectivePredSet ι 𝒴) (Y : Ω → ι → 𝒴) : ℝ :=
  ∫ ω, selectiveFCP (R ω) (Y ω) ∂μ

/-- Definitional equality for `selectiveFCR`. -/
theorem selectiveFCR_def {ι 𝒴 Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : Ω → SelectivePredSet ι 𝒴) (Y : Ω → ι → 𝒴) :
    selectiveFCR μ R Y = ∫ ω, selectiveFCP (R ω) (Y ω) ∂μ := rfl

/-- Resolution-adjusted power in classification:
`∫ ω, ∑ i ∈ (R ω).sel, if Y ω i ∈ (R ω).pred i then ((R ω).pred i).ncard⁻¹ else 0 ∂μ`. -/
noncomputable def resolutionAdjustedPowerClassif {ι 𝒴 Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (R : Ω → SelectivePredSet ι 𝒴) (Y : Ω → ι → 𝒴) : ℝ := by
  classical
  exact ∫ ω, (∑ i ∈ (R ω).sel,
    if Y ω i ∈ (R ω).pred i then (((R ω).pred i).ncard : ℝ)⁻¹ else 0) ∂μ

/-- Definitional equality for `resolutionAdjustedPowerClassif`. -/
theorem resolutionAdjustedPowerClassif_def {ι 𝒴 Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (R : Ω → SelectivePredSet ι 𝒴) (Y : Ω → ι → 𝒴) :
    resolutionAdjustedPowerClassif μ R Y = by
      classical
      exact ∫ ω, (∑ i ∈ (R ω).sel,
        if Y ω i ∈ (R ω).pred i then (((R ω).pred i).ncard : ℝ)⁻¹ else 0) ∂μ := rfl

/-- Resolution-adjusted power in regression (`volume` replacing cardinality):
`∫ ω, ∑ i ∈ (R ω).sel, if Y ω i ∈ (R ω).pred i then (volume ((R ω).pred i)).toReal⁻¹ else 0 ∂μ`. -/
noncomputable def resolutionAdjustedPowerRegress {ι Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (R : Ω → SelectivePredSet ι ℝ) (Y : Ω → ι → ℝ) : ℝ := by
  classical
  exact ∫ ω, (∑ i ∈ (R ω).sel,
    if Y ω i ∈ (R ω).pred i then (volume ((R ω).pred i)).toReal⁻¹ else 0) ∂μ

/-- Definitional equality for `resolutionAdjustedPowerRegress`. -/
theorem resolutionAdjustedPowerRegress_def {ι Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (R : Ω → SelectivePredSet ι ℝ) (Y : Ω → ι → ℝ) :
    resolutionAdjustedPowerRegress μ R Y = by
      classical
      exact ∫ ω, (∑ i ∈ (R ω).sel,
        if Y ω i ∈ (R ω).pred i then (volume ((R ω).pred i)).toReal⁻¹ else 0) ∂μ := rfl

/-- Informative false discovery proportion (FDP):
`(# {i ∈ S | Y i ∉ ⋃₀ ℐ}) / (max 1 #S)`. -/
noncomputable def informativeFDP {ι 𝒴 : Type*} (ℐ : Set (Set 𝒴)) (S : Finset ι)
    (Y : ι → 𝒴) : ℝ :=
  ((#(@Finset.filter ι (fun i ↦ Y i ∉ ⋃₀ ℐ) (Classical.decPred _) S) : ℕ) : ℝ) /
    ((max 1 #S : ℕ) : ℝ)

/-- Definitional equality for `informativeFDP`. -/
theorem informativeFDP_def {ι 𝒴 : Type*} (ℐ : Set (Set 𝒴)) (S : Finset ι) (Y : ι → 𝒴) :
    informativeFDP ℐ S Y =
      ((#(@Finset.filter ι (fun i ↦ Y i ∉ ⋃₀ ℐ) (Classical.decPred _) S) : ℕ) : ℝ) /
        ((max 1 #S : ℕ) : ℝ) := rfl

/-- Informative false discovery rate (FDR): `∫ ω, informativeFDP ℐ (S ω) (Y ω) ∂μ`. -/
noncomputable def informativeFDR {ι 𝒴 Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℐ : Set (Set 𝒴)) (S : Ω → Finset ι) (Y : Ω → ι → 𝒴) : ℝ :=
  ∫ ω, informativeFDP ℐ (S ω) (Y ω) ∂μ

/-- Definitional equality for `informativeFDR`. -/
theorem informativeFDR_def {ι 𝒴 Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℐ : Set (Set 𝒴)) (S : Ω → Finset ι) (Y : Ω → ι → 𝒴) :
    informativeFDR μ ℐ S Y = ∫ ω, informativeFDP ℐ (S ω) (Y ω) ∂μ := rfl


/-- `InfoSP` selection set: `bhRejectionSet α (fun i ↦ adjustedPValue ℐ (p i))`. -/
noncomputable def infoSPSelection {ι 𝒴 : Type*} [Fintype ι] (ℐ : Set (Set 𝒴))
    (p : ι → 𝒴 → ℝ) (α : ℝ) : Finset ι :=
  bhRejectionSet α fun i ↦ adjustedPValue ℐ (p i)

/-- Definitional equality for `infoSPSelection`. -/
theorem infoSPSelection_def {ι 𝒴 : Type*} [Fintype ι] (ℐ : Set (Set 𝒴))
    (p : ι → 𝒴 → ℝ) (α : ℝ) :
    infoSPSelection ℐ p α = bhRejectionSet α fun i ↦ adjustedPValue ℐ (p i) := rfl

/-- `InfoSP` reduced level `α * #(infoSPSelection ℐ p α) / #ι`. -/
noncomputable def infoSPThreshold {ι 𝒴 : Type*} [Fintype ι] (ℐ : Set (Set 𝒴))
    (p : ι → 𝒴 → ℝ) (α : ℝ) : ℝ :=
  α * (#(infoSPSelection ℐ p α) : ℝ) / (Fintype.card ι : ℝ)

/-- Definitional equality for `infoSPThreshold`. -/
theorem infoSPThreshold_def {ι 𝒴 : Type*} [Fintype ι] (ℐ : Set (Set 𝒴))
    (p : ι → 𝒴 → ℝ) (α : ℝ) :
    infoSPThreshold ℐ p α = α * (#(infoSPSelection ℐ p α) : ℝ) / (Fintype.card ι : ℝ) := rfl

/-- `InfoSP` selective prediction set procedure: selects `infoSPSelection ℐ p α` and constructs
`conformalPredSet (p i) (infoSPThreshold ℐ p α)`. -/
noncomputable def infoSPProc {ι 𝒴 : Type*} [Fintype ι] (ℐ : Set (Set 𝒴))
    (p : ι → 𝒴 → ℝ) (α : ℝ) : SelectivePredSet ι 𝒴 where
  sel := infoSPSelection ℐ p α
  pred := fun i ↦ conformalPredSet (p i) (infoSPThreshold ℐ p α)

/-- Definitional equality for `(infoSPProc ℐ p α).sel`. -/
theorem infoSPProc_sel {ι 𝒴 : Type*} [Fintype ι] (ℐ : Set (Set 𝒴))
    (p : ι → 𝒴 → ℝ) (α : ℝ) :
    (infoSPProc ℐ p α).sel = infoSPSelection ℐ p α := rfl

/-- Definitional equality for `(infoSPProc ℐ p α).pred`. -/
theorem infoSPProc_pred {ι 𝒴 : Type*} [Fintype ι] (ℐ : Set (Set 𝒴))
    (p : ι → 𝒴 → ℝ) (α : ℝ) (i : ι) :
    (infoSPProc ℐ p α).pred i = conformalPredSet (p i) (infoSPThreshold ℐ p α) := rfl


/-- Classification post-processing: if a constructed prediction set `R.pred i` is empty at
`i ∈ R.sel`, replace it by `{y₀ i}`. -/
noncomputable def postProcessClassif {ι 𝒴 : Type*} (y₀ : ι → 𝒴) (R : SelectivePredSet ι 𝒴) :
    SelectivePredSet ι 𝒴 where
  sel := R.sel
  pred := fun i ↦ by classical exact if R.pred i = ∅ then {y₀ i} else R.pred i

@[simp]
theorem postProcessClassif_sel {ι 𝒴 : Type*} (y₀ : ι → 𝒴) (R : SelectivePredSet ι 𝒴) :
    (postProcessClassif y₀ R).sel = R.sel := rfl

@[simp]
theorem postProcessClassif_pred {ι 𝒴 : Type*} (y₀ : ι → 𝒴) (R : SelectivePredSet ι 𝒴) (i : ι) :
    (postProcessClassif y₀ R).pred i =
      @ite (Set 𝒴) (R.pred i = ∅) (Classical.propDecidable _) {y₀ i} (R.pred i) := rfl

/-- Classification post-processing choosing a label minimizing the nonconformity score
`S : 𝒴 → 𝒳 → ℝ` on a finite nonempty label space `𝒴`. -/
noncomputable def postProcessClassifFull {ι 𝒳 𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    (S : 𝒴 → 𝒳 → ℝ) (Xtest : ι → 𝒳) (R : SelectivePredSet ι 𝒴) :
    SelectivePredSet ι 𝒴 :=
  postProcessClassif
    (fun i ↦ Classical.choose (Finset.exists_min_image Finset.univ (fun y ↦ S y (Xtest i))
      Finset.univ_nonempty))
    R

/-- Iterative Benjamini--Hochberg step:
`S ↦ {i ∈ S | conformalPredSet (p i) (α * #S / #ι) ∈ ℐ}`. -/
noncomputable def iterativeBHStep {ι 𝒴 : Type*} [Fintype ι] (ℐ : Set (Set 𝒴))
    (p : ι → 𝒴 → ℝ) (α : ℝ) (S : Finset ι) : Finset ι := by
  classical
  exact S.filter fun i ↦ conformalPredSet (p i) (α * (#S : ℝ) / (Fintype.card ι : ℝ)) ∈ ℐ

/-- Definitional equality for `iterativeBHStep`. -/
theorem iterativeBHStep_def {ι 𝒴 : Type*} [Fintype ι] (ℐ : Set (Set 𝒴))
    (p : ι → 𝒴 → ℝ) (α : ℝ) (S : Finset ι) :
    iterativeBHStep ℐ p α S =
      @Finset.filter ι (fun i ↦ conformalPredSet (p i) (α * (#S : ℝ) / (Fintype.card ι : ℝ)) ∈ ℐ)
        (Classical.decPred _) S := by
  classical
  unfold iterativeBHStep
  congr! 1

/-- `t`-step iterate of `iterativeBHStep` starting from `Finset.univ`. -/
noncomputable def iterativeBH {ι 𝒴 : Type*} [Fintype ι] (ℐ : Set (Set 𝒴))
    (p : ι → 𝒴 → ℝ) (α : ℝ) : ℕ → Finset ι
  | 0 => Finset.univ
  | t + 1 => iterativeBHStep ℐ p α (iterativeBH ℐ p α t)

@[simp]
theorem iterativeBH_zero {ι 𝒴 : Type*} [Fintype ι] (ℐ : Set (Set 𝒴))
    (p : ι → 𝒴 → ℝ) (α : ℝ) :
    iterativeBH ℐ p α 0 = Finset.univ := rfl

@[simp]
theorem iterativeBH_succ {ι 𝒴 : Type*} [Fintype ι] (ℐ : Set (Set 𝒴))
    (p : ι → 𝒴 → ℝ) (α : ℝ) (t : ℕ) :
    iterativeBH ℐ p α (t + 1) = iterativeBHStep ℐ p α (iterativeBH ℐ p α t) := rfl

end SelectiveProcedures

end Papers.arxiv_2403_12295

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadyot Bhatnagar, Huan Wang, Caiming Xiong,
   Yu Bai, "Improved Online Conformal Prediction via Strongly Adaptive Online Learning",
   arXiv:2302.07869 (v1), https://arxiv.org/abs/2302.07869. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.ConformalPrediction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Core Definitions and Algorithms for SAOCP (`arXiv:2302.07869v1`)

Core definitions, algorithms, and evaluation metrics from Bhatnagar, Wang, Xiong, and Bai,
*Improved Online Conformal Prediction via Strongly Adaptive Online Learning* (`arXiv:2302.07869v1`):

1. **Nested conformal prediction sets and true radii (`prelim.tex`)**:
   `NestedPredictionSets`, `trueRadius`, `miscoverage`, and bridges to
   `Statistics.conformalPredictionSetReal` (for score-based sets) and symmetric prediction
   intervals `[f x - s, f x + s]`.
2. **Pinball loss (`eq:quantile_loss`) and subgradient (`eq:grad_loss`)**:
   Defined directly via `Statistics.quantileLoss (1 - α) (S - s)` so all upstream properties
   (convexity, Lipschitzness, Knight's identity, population quantile minimization) transfer
   without duplication.
3. **Scale-Free Online Gradient Descent (`alg:ogd`, `eq:ogd_update`)**:
   `sfogdIterates`, `sfogdIteratesFrom`, `sfogdIteratesAt` with closed-form cumulative
   gradient norm denominator.
4. **Expert lifetime and SAOCP / CBCE meta-algorithm (`eq:lifetime`, `alg:cbce`)**:
   `lifetime`, `activeExperts`, `cbcePrior`, and parameterized `saocpState` / `saocpPred` /
   `saocpWeight` / `saocpProb` / `saocpExpertPred` taking `(lossScale : ℝ)` and `(ktShift : ℕ)`
   so both the literal paper recursion (`lossScale = D`, `ktShift = 0`) and the repaired
   KT-normalized recursion (`lossScale = (1 + 1 / √3) * D`, `ktShift = 1`) share one definition.
   Also provides `saocpStateGen` for general expert weight schemes (`appendix:subsume_discussion`).
5. **Performance metrics (`eq:aci_coverage`, `eq:aci_regret`, `eq:sa_regret`, `S_β(T)`)**:
   `empiricalCoverageError`, `regret`, `intervalRegret`, `stronglyAdaptiveRegret`, `pathLength`,
   and the weight smoothness functional `weightSmoothness`.

All declarations live strictly in `namespace Papers.arxiv_2302_07869`.
-/

namespace Papers.arxiv_2302_07869

@[expose] public section

open scoped BigOperators

/-! ### 1. Nested Prediction Sets, True Radii, and Pinball Loss -/

section NestedSets

/-- A family of nested prediction sets `C_t(x, s) ⊆ 𝒴` indexed by radius `s : ℝ`
(`prelim.tex:16-17`): larger radii yield larger prediction sets (`s ≤ s' → C t x s ⊆ C t x s'`),
and `C t x` is eventually reached by every `y` when bounded true radii exist.
Note: using 1-based paper indexing via `t : ℕ` (active horizon `1 ≤ t ≤ T`). -/
structure NestedPredictionSets (𝒳 𝒴 : Type*) where
  /-- The prediction set at time `t`, input `x`, and radius `s`. -/
  set : ℕ → 𝒳 → ℝ → Set 𝒴
  /-- Nesting monotonicity in the radius parameter `s`. -/
  mono : ∀ t x {s s' : ℝ}, s ≤ s' → set t x s ⊆ set t x s'

/-- Score-induced conformal prediction sets `{y ∈ Yset | score t x y ≤ s}` form a
`NestedPredictionSets` backed directly by `Statistics.conformalPredictionSetReal`. -/
def scoreNestedPredictionSets {𝒳 𝒴 : Type*} (Yset : Set 𝒴) (score : ℕ → 𝒳 → 𝒴 → ℝ) :
    NestedPredictionSets 𝒳 𝒴 where
  set t x s := Statistics.conformalPredictionSetReal Yset (score t) s x
  mono t _ _ _ h := Statistics.conformalPredictionSetReal_mono Yset (score t) h _

@[simp]
theorem scoreNestedPredictionSets_set {𝒳 𝒴 : Type*} (Yset : Set 𝒴) (score : ℕ → 𝒳 → 𝒴 → ℝ)
    (t : ℕ) (x : 𝒳) (s : ℝ) :
    (scoreNestedPredictionSets Yset score).set t x s =
      Statistics.conformalPredictionSetReal Yset (score t) s x := rfl

/-- Symmetric regression prediction interval `[f t x - s, f t x + s]` (`prelim.tex:16`)
expressed as `scoreNestedPredictionSets Set.univ (fun t x y ↦ |y - f t x|)`. -/
def intervalPredictionSets {𝒳 : Type*} (f : ℕ → 𝒳 → ℝ) : NestedPredictionSets 𝒳 ℝ :=
  scoreNestedPredictionSets Set.univ (fun t x y ↦ |y - f t x|)

@[simp]
theorem mem_intervalPredictionSets_iff {𝒳 : Type*} (f : ℕ → 𝒳 → ℝ) (t : ℕ) (x : 𝒳)
    (s y : ℝ) :
    y ∈ (intervalPredictionSets f).set t x s ↔ |y - f t x| ≤ s := by
  simp [intervalPredictionSets]

theorem mem_intervalPredictionSets_iff_mem_Icc {𝒳 : Type*} (f : ℕ → 𝒳 → ℝ) (t : ℕ) (x : 𝒳)
    (s y : ℝ) :
    y ∈ (intervalPredictionSets f).set t x s ↔ y ∈ Set.Icc (f t x - s) (f t x + s) := by
  rw [mem_intervalPredictionSets_iff, abs_sub_le_iff, Set.mem_Icc]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The true radius `S_t := sInf {s : ℝ | y ∈ C.set t x s}` (`prelim.tex:20`). -/
noncomputable def trueRadius {𝒳 𝒴 : Type*} (C : NestedPredictionSets 𝒳 𝒴)
    (t : ℕ) (x : 𝒳) (y : 𝒴) : ℝ :=
  sInf {s : ℝ | y ∈ C.set t x s}

theorem trueRadius_def {𝒳 𝒴 : Type*} (C : NestedPredictionSets 𝒳 𝒴)
    (t : ℕ) (x : 𝒳) (y : 𝒴) :
    trueRadius C t x y = sInf {s : ℝ | y ∈ C.set t x s} := rfl

/-- When the nested family comes from a nonnegative score `score` on `Yset` and `y ∈ Yset`,
`trueRadius` equals `score t x y`. -/
theorem trueRadius_scoreNestedPredictionSets {𝒳 𝒴 : Type*} (Yset : Set 𝒴)
    (score : ℕ → 𝒳 → 𝒴 → ℝ) {t : ℕ} {x : 𝒳} {y : 𝒴} (hy : y ∈ Yset) :
    trueRadius (scoreNestedPredictionSets Yset score) t x y = score t x y := by
  have hset : {s : ℝ | y ∈ (scoreNestedPredictionSets Yset score).set t x s} =
      Set.Ici (score t x y) := by
    ext s
    simp [hy]
  rw [trueRadius_def, hset, csInf_Ici]

/-- For symmetric regression intervals `[f t x - s, f t x + s]`, `trueRadius = |y - f t x|`. -/
@[simp]
theorem trueRadius_intervalPredictionSets {𝒳 : Type*} (f : ℕ → 𝒳 → ℝ)
    (t : ℕ) (x : 𝒳) (y : ℝ) :
    trueRadius (intervalPredictionSets f) t x y = |y - f t x| :=
  trueRadius_scoreNestedPredictionSets Set.univ (fun t x y ↦ |y - f t x|) (Set.mem_univ y)

/-- If `{s : ℝ | y ∈ C.set t x s}` is bounded below and right-continuous at `S` (or `score`-based),
membership in `C.set t x s` matches `trueRadius ≤ s`; in general `trueRadius < s` suffices for
membership when bounded below, and `y ∈ C.set t x s` implies `trueRadius ≤ s` when bounded below. -/
theorem trueRadius_le_of_mem {𝒳 𝒴 : Type*} (C : NestedPredictionSets 𝒳 𝒴) {t : ℕ} {x : 𝒳}
    {y : 𝒴} {s : ℝ} (hbdd : BddBelow {r : ℝ | y ∈ C.set t x r}) (hy : y ∈ C.set t x s) :
    trueRadius C t x y ≤ s :=
  csInf_le hbdd hy

theorem mem_of_trueRadius_lt {𝒳 𝒴 : Type*} (C : NestedPredictionSets 𝒳 𝒴) {t : ℕ} {x : 𝒳}
    {y : 𝒴} {s : ℝ} (hne : {r : ℝ | y ∈ C.set t x r}.Nonempty)
    (hlt : trueRadius C t x y < s) : y ∈ C.set t x s := by
  obtain ⟨r, hr, hrs⟩ := exists_lt_of_csInf_lt hne hlt
  exact C.mono t x hrs.le hr

/-- Right-continuous nested prediction sets (paper's standing convention `Y_t ∈ C_t(X_t, s) ↔
S_t ≤ s`, e.g. `prelim.tex:20,75`, `basics.tex:75`, `distribution-aware.tex:106`). Holds
automatically for every `scoreNestedPredictionSets` and `intervalPredictionSets`. -/
def NestedPredictionSets.IsRightClosed {𝒳 𝒴 : Type*} (C : NestedPredictionSets 𝒳 𝒴)
    (X : ℕ → 𝒳) (Y : ℕ → 𝒴) : Prop :=
  ∀ t, Y t ∈ C.set t (X t) (trueRadius C t (X t) (Y t)) ∧
    BddBelow {s : ℝ | Y t ∈ C.set t (X t) s}

theorem NestedPredictionSets.mem_iff_trueRadius_le {𝒳 𝒴 : Type*}
    {C : NestedPredictionSets 𝒳 𝒴} {X : ℕ → 𝒳} {Y : ℕ → 𝒴}
    (hrc : C.IsRightClosed X Y) (t : ℕ) (s : ℝ) :
    Y t ∈ C.set t (X t) s ↔ trueRadius C t (X t) (Y t) ≤ s := by
  refine ⟨fun hy ↦ trueRadius_le_of_mem C (hrc t).2 hy, fun hle ↦ ?_⟩
  exact C.mono t (X t) hle (hrc t).1

theorem isRightClosed_scoreNestedPredictionSets {𝒳 𝒴 : Type*} (Yset : Set 𝒴)
    (score : ℕ → 𝒳 → 𝒴 → ℝ) (X : ℕ → 𝒳) (Y : ℕ → 𝒴) (hY : ∀ t, Y t ∈ Yset) :
    (scoreNestedPredictionSets Yset score).IsRightClosed X Y := by
  intro t
  rw [trueRadius_scoreNestedPredictionSets Yset score (hY t)]
  refine ⟨⟨hY t, le_rfl⟩, ⟨score t (X t) (Y t), fun s hs ↦ ?_⟩⟩
  simp only [Set.mem_ofPred_eq, scoreNestedPredictionSets_set,
    Statistics.mem_conformalPredictionSetReal_iff] at hs
  exact hs.2

/-- Miscoverage indicator `err_t = 1{s < S}` as a real number in `{0, 1}` (`prelim.tex:32`).
For right-closed nested sets, `err_t = 1` iff `Y_t ∉ C_t(X_t, s)`. -/
noncomputable def miscoverage (S s : ℝ) : ℝ :=
  if s < S then 1 else 0

@[simp]
theorem miscoverage_of_lt {S s : ℝ} (h : s < S) : miscoverage S s = 1 :=
  ite_eq_left h

@[simp]
theorem miscoverage_of_le {S s : ℝ} (h : S ≤ s) : miscoverage S s = 0 :=
  ite_eq_right (not_lt.mpr h)

theorem miscoverage_eq_zero_or_one (S s : ℝ) : miscoverage S s = 0 ∨ miscoverage S s = 1 := by
  by_cases h : s < S
  · right; exact miscoverage_of_lt h
  · left; exact miscoverage_of_le (not_lt.mp h)

theorem miscoverage_nonneg (S s : ℝ) : 0 ≤ miscoverage S s := by
  by_cases h : s < S
  · simp [h]
  · simp [not_lt.mp h]

theorem miscoverage_le_one (S s : ℝ) : miscoverage S s ≤ 1 := by
  by_cases h : s < S
  · simp [h]
  · simp [not_lt.mp h]

theorem miscoverage_eq_not_mem_indicator {𝒳 𝒴 : Type*}
    {C : NestedPredictionSets 𝒳 𝒴} {X : ℕ → 𝒳} {Y : ℕ → 𝒴}
    (hrc : C.IsRightClosed X Y) (t : ℕ) (s : ℝ) :
    miscoverage (trueRadius C t (X t) (Y t)) s =
      @ite ℝ (Y t ∉ C.set t (X t) s) (Classical.propDecidable _) 1 0 := by
  rw [NestedPredictionSets.mem_iff_trueRadius_le hrc t s, not_le, miscoverage]

end NestedSets

namespace Statistics

/-- The `τ`-quantile (check / pinball) loss `max (τ * u) ((τ - 1) * u)`. -/
noncomputable def quantileLoss (τ u : ℝ) : ℝ :=
  max (τ * u) ((τ - 1) * u)

theorem quantileLoss_eq_max (τ u : ℝ) :
    quantileLoss τ u = max (τ * u) ((τ - 1) * u) := rfl

@[simp]
theorem quantileLoss_zero (τ : ℝ) : quantileLoss τ 0 = 0 := by
  simp [quantileLoss]

theorem quantileLoss_nonneg {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (u : ℝ) :
    0 ≤ quantileLoss τ u := by
  rw [quantileLoss_eq_max]
  rcases le_total 0 u with hu | hu
  · exact le_max_of_le_left (mul_nonneg h0 hu)
  · exact le_max_of_le_right (mul_nonneg_of_nonpos_of_nonpos (by linarith) hu)

theorem quantileLoss_of_pos (τ : ℝ) {u : ℝ} (hu : 0 < u) :
    quantileLoss τ u = τ * u := by
  rw [quantileLoss_eq_max, max_eq_left]
  nlinarith

theorem quantileLoss_of_nonpos (τ : ℝ) {u : ℝ} (hu : u ≤ 0) :
    quantileLoss τ u = (τ - 1) * u := by
  rw [quantileLoss_eq_max, max_eq_right]
  nlinarith

theorem quantileLoss_sub_ge (τ u v : ℝ) :
    quantileLoss τ u - quantileLoss τ v ≤ quantileLoss τ (u - v) := by
  simp only [quantileLoss_eq_max]
  rw [sub_le_iff_le_add]
  exact max_le
    (by
      have h1 : τ * (u - v) ≤ max (τ * (u - v)) ((τ - 1) * (u - v)) := le_max_left _ _
      have h2 : τ * v ≤ max (τ * v) ((τ - 1) * v) := le_max_left _ _
      linarith)
    (by
      have h1 : (τ - 1) * (u - v) ≤ max (τ * (u - v)) ((τ - 1) * (u - v)) := le_max_right _ _
      have h2 : (τ - 1) * v ≤ max (τ * v) ((τ - 1) * v) := le_max_right _ _
      linarith)

/-- Scale constant `max τ (1 - τ)` bounding `quantileLoss τ u ≤ quantileScale τ * |u|`. -/
noncomputable def quantileScale (τ : ℝ) : ℝ := max τ (1 - τ)

theorem quantileScale_def (τ : ℝ) : quantileScale τ = max τ (1 - τ) := rfl

theorem quantileLoss_le_quantileScale_mul_abs (τ u : ℝ) :
    quantileLoss τ u ≤ quantileScale τ * |u| := by
  rw [quantileLoss_eq_max, quantileScale_def]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, max_eq_left (by nlinarith : (τ - 1) * u ≤ τ * u)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hu
  · rw [abs_of_nonpos hu, max_eq_right (by nlinarith : τ * u ≤ (τ - 1) * u)]
    have hneg : 0 ≤ -u := neg_nonneg.mpr hu
    have heq : (τ - 1) * u = (1 - τ) * (-u) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hneg

theorem continuous_quantileLoss (τ : ℝ) : Continuous (quantileLoss τ) := by
  unfold quantileLoss
  fun_prop

theorem measurable_quantileLoss (τ : ℝ) : Measurable (quantileLoss τ) :=
  (continuous_quantileLoss τ).measurable

private lemma quantileLoss_sub_sub_quantileLoss_sub (τ sStar s y : ℝ) :
    quantileLoss τ (y - s) - quantileLoss τ (y - sStar) =
      ((Set.Iic sStar).indicator (fun _ ↦ s - sStar) y + (-τ) * (s - sStar)) +
        ((Set.Ioc sStar s).indicator (fun z ↦ s - z) y +
          (Set.Ioc s sStar).indicator (fun z ↦ z - s) y) := by
  simp only [quantileLoss_eq_max, Set.indicator_apply, Set.mem_Iic, Set.mem_Ioc]
  by_cases h1 : y ≤ sStar <;> by_cases h2 : y ≤ s
  · rw [max_eq_right (by nlinarith), max_eq_right (by nlinarith)]
    simp only [h1, h2, not_lt.mpr h1, not_lt.mpr h2, false_and, ↓reduceIte]
    ring
  · rw [max_eq_left (by nlinarith), max_eq_right (by nlinarith)]
    have hgt : s < y := lt_of_not_ge h2
    simp only [h1, hgt, not_lt.mpr h1, false_and, and_self, ↓reduceIte]
    ring
  · rw [max_eq_right (by nlinarith), max_eq_left (by nlinarith)]
    have hgt : sStar < y := lt_of_not_ge h1
    simp only [h1, h2, hgt, not_lt.mpr h2, and_self, ↓reduceIte]
    ring
  · rw [max_eq_left (by nlinarith), max_eq_left (by nlinarith)]
    simp only [h1, h2, and_false, ↓reduceIte]
    ring

/-- Knight's identity for integrated quantile loss differences. -/
theorem integral_quantileLoss_sub_sub_quantileLoss_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : MeasureTheory.Integrable X μ) (τ sStar s : ℝ) :
    ∫ ω, (quantileLoss τ (X ω - s) - quantileLoss τ (X ω - sStar)) ∂μ =
      (s - sStar) * (μ.real {ω | X ω ≤ sStar} - τ) +
        (∫ ω, (Set.Ioc sStar s).indicator (fun y ↦ s - y) (X ω) ∂μ +
          ∫ ω, (Set.Ioc s sStar).indicator (fun y ↦ y - s) (X ω) ∂μ) := by
  set X' : Ω → ℝ := hX.aemeasurable.mk X
  have hX'_meas : Measurable X' := hX.aemeasurable.measurable_mk
  have hX'_ae : X =ᵐ[μ] X' := hX.aemeasurable.ae_eq_mk
  have hX'_int : MeasureTheory.Integrable X' μ := hX.congr hX'_ae
  have hset_ae : ({ω | X ω ≤ sStar} : Set Ω) =ᵐ[μ] {ω | X' ω ≤ sStar} := by
    filter_upwards [hX'_ae] with ω hω
    rw [hω]
  have hreal_eq : μ.real {ω | X ω ≤ sStar} = μ.real {ω | X' ω ≤ sStar} :=
    MeasureTheory.measureReal_congr hset_ae
  have hlhs_ae : ∫ ω, (quantileLoss τ (X ω - s) - quantileLoss τ (X ω - sStar)) ∂μ =
      ∫ ω, (quantileLoss τ (X' ω - s) - quantileLoss τ (X' ω - sStar)) ∂μ :=
    MeasureTheory.integral_congr_ae (hX'_ae.mono fun ω hω ↦ by simp [hω])
  have hrhs1_ae : ∫ ω, (Set.Ioc sStar s).indicator (fun y ↦ s - y) (X ω) ∂μ =
      ∫ ω, (Set.Ioc sStar s).indicator (fun y ↦ s - y) (X' ω) ∂μ :=
    MeasureTheory.integral_congr_ae (hX'_ae.mono fun ω hω ↦ by simp [hω])
  have hrhs2_ae : ∫ ω, (Set.Ioc s sStar).indicator (fun y ↦ y - s) (X ω) ∂μ =
      ∫ ω, (Set.Ioc s sStar).indicator (fun y ↦ y - s) (X' ω) ∂μ :=
    MeasureTheory.integral_congr_ae (hX'_ae.mono fun ω hω ↦ by simp [hω])
  rw [hlhs_ae, hreal_eq, hrhs1_ae, hrhs2_ae]
  have hpw : ∀ ω, quantileLoss τ (X' ω - s) - quantileLoss τ (X' ω - sStar) =
      ((Set.Iic sStar).indicator (fun _ ↦ s - sStar) (X' ω) + (-τ) * (s - sStar)) +
        ((Set.Ioc sStar s).indicator (fun y ↦ s - y) (X' ω) +
          (Set.Ioc s sStar).indicator (fun y ↦ y - s) (X' ω)) :=
    fun ω ↦ quantileLoss_sub_sub_quantileLoss_sub τ sStar s (X' ω)
  simp_rw [hpw]
  have hms_iic : MeasurableSet (X' ⁻¹' Set.Iic sStar) := measurableSet_Iic.preimage hX'_meas
  have hms_ioc1 : MeasurableSet (X' ⁻¹' Set.Ioc sStar s) := measurableSet_Ioc.preimage hX'_meas
  have hms_ioc2 : MeasurableSet (X' ⁻¹' Set.Ioc s sStar) := measurableSet_Ioc.preimage hX'_meas
  have hind0 : (fun ω ↦ (Set.Iic sStar).indicator (fun _ ↦ s - sStar) (X' ω)) =
      (X' ⁻¹' Set.Iic sStar).indicator (fun _ ↦ s - sStar) := by
    ext ω; by_cases h : X' ω ∈ Set.Iic sStar <;> simp [h]
  have hind1 : (fun ω ↦ (Set.Ioc sStar s).indicator (fun y ↦ s - y) (X' ω)) =
      (X' ⁻¹' Set.Ioc sStar s).indicator (fun ω ↦ s - X' ω) := by
    ext ω; by_cases h : X' ω ∈ Set.Ioc sStar s <;> simp [h]
  have hind2 : (fun ω ↦ (Set.Ioc s sStar).indicator (fun y ↦ y - s) (X' ω)) =
      (X' ⁻¹' Set.Ioc s sStar).indicator (fun ω ↦ X' ω - s) := by
    ext ω; by_cases h : X' ω ∈ Set.Ioc s sStar <;> simp [h]
  have hint0 : MeasureTheory.Integrable
      (fun ω ↦ (Set.Iic sStar).indicator (fun _ ↦ s - sStar) (X' ω)) μ := by
    rw [hind0]
    exact (MeasureTheory.integrable_const (s - sStar)).indicator hms_iic
  have hintc : MeasureTheory.Integrable (fun _ : Ω ↦ (-τ) * (s - sStar)) μ :=
    MeasureTheory.integrable_const _
  have hint1 : MeasureTheory.Integrable
      (fun ω ↦ (Set.Ioc sStar s).indicator (fun y ↦ s - y) (X' ω)) μ := by
    rw [hind1]
    exact ((MeasureTheory.integrable_const s).sub hX'_int).indicator hms_ioc1
  have hint2 : MeasureTheory.Integrable
      (fun ω ↦ (Set.Ioc s sStar).indicator (fun y ↦ y - s) (X' ω)) μ := by
    rw [hind2]
    exact (hX'_int.sub (MeasureTheory.integrable_const s)).indicator hms_ioc2
  have hint0c : MeasureTheory.Integrable
      (fun ω ↦ (Set.Iic sStar).indicator (fun _ ↦ s - sStar) (X' ω) + (-τ) * (s - sStar)) μ :=
    hint0.add hintc
  have hint12 : MeasureTheory.Integrable
      (fun ω ↦ (Set.Ioc sStar s).indicator (fun y ↦ s - y) (X' ω) +
        (Set.Ioc s sStar).indicator (fun y ↦ y - s) (X' ω)) μ :=
    hint1.add hint2
  rw [MeasureTheory.integral_add hint0c hint12,
    MeasureTheory.integral_add hint0 hintc,
    MeasureTheory.integral_add hint1 hint2]
  have hI0 : ∫ ω, (Set.Iic sStar).indicator (fun _ ↦ s - sStar) (X' ω) ∂μ =
      μ.real {ω | X' ω ≤ sStar} * (s - sStar) := by
    rw [hind0, MeasureTheory.integral_indicator_const _ hms_iic, smul_eq_mul]
    rfl
  have hIc : ∫ _ : Ω, (-τ) * (s - sStar) ∂μ = (-τ) * (s - sStar) := by
    simp [MeasureTheory.integral_const, MeasureTheory.measureReal_def]
  rw [hI0, hIc]
  ring

end Statistics

section PinballLoss

/-- The `(1 - α)`-quantile (pinball) loss `ℓ_{1 - α}(S, s)` (`eq:quantile_loss`), backed
directly by `Statistics.quantileLoss (1 - α) (S - s)`. -/
noncomputable def pinballLoss (α S s : ℝ) : ℝ :=
  Statistics.quantileLoss (1 - α) (S - s)

theorem pinballLoss_def (α S s : ℝ) :
    pinballLoss α S s = Statistics.quantileLoss (1 - α) (S - s) := rfl

/-- Exact variational form `max ((1 - α)(S - s)) (α (s - S))` (`eq:quantile_loss`). -/
theorem pinballLoss_eq_max (α S s : ℝ) :
    pinballLoss α S s = max ((1 - α) * (S - s)) (α * (s - S)) := by
  rw [pinballLoss_def, Statistics.quantileLoss_eq_max]
  congr 1
  ring

@[simp]
theorem pinballLoss_self (α S : ℝ) : pinballLoss α S S = 0 := by
  simp [pinballLoss_def]

theorem pinballLoss_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (S s : ℝ) :
    0 ≤ pinballLoss α S s :=
  Statistics.quantileLoss_nonneg (sub_nonneg.mpr hα1) (sub_le_self 1 hα0) (S - s)

theorem pinballLoss_of_lt {α S s : ℝ} (h : s < S) :
    pinballLoss α S s = (1 - α) * (S - s) :=
  Statistics.quantileLoss_of_pos (1 - α) (sub_pos.mpr h)

theorem pinballLoss_of_le {α S s : ℝ} (h : S ≤ s) :
    pinballLoss α S s = α * (s - S) := by
  rw [pinballLoss_def, Statistics.quantileLoss_of_nonpos (1 - α) (sub_nonpos.mpr h)]
  ring

/-- `1`-Lipschitzness of `pinballLoss` in both `s` and `S` for `α ∈ [0, 1]`. -/
theorem abs_pinballLoss_sub_le_of_arg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (S s s' : ℝ) :
    |pinballLoss α S s - pinballLoss α S s'| ≤ |s - s'| := by
  have h1 := Statistics.quantileLoss_sub_ge (1 - α) (S - s) (S - s')
  have h2 := Statistics.quantileLoss_sub_ge (1 - α) (S - s') (S - s)
  have hS1 : (S - s) - (S - s') = s' - s := by ring
  have hS2 : (S - s') - (S - s) = s - s' := by ring
  have hqs : Statistics.quantileScale (1 - α) ≤ 1 := by
    rw [Statistics.quantileScale_def, show 1 - (1 - α) = α by ring]
    exact max_le (by linarith) hα1
  have hb1 : Statistics.quantileLoss (1 - α) (s' - s) ≤ |s - s'| := by
    calc Statistics.quantileLoss (1 - α) (s' - s)
        ≤ Statistics.quantileScale (1 - α) * |s' - s| :=
          Statistics.quantileLoss_le_quantileScale_mul_abs (1 - α) (s' - s)
      _ ≤ 1 * |s' - s| := mul_le_mul_of_nonneg_right hqs (abs_nonneg _)
      _ = |s - s'| := by rw [one_mul, abs_sub_comm]
  have hb2 : Statistics.quantileLoss (1 - α) (s - s') ≤ |s - s'| := by
    calc Statistics.quantileLoss (1 - α) (s - s')
        ≤ Statistics.quantileScale (1 - α) * |s - s'| :=
          Statistics.quantileLoss_le_quantileScale_mul_abs (1 - α) (s - s')
      _ ≤ 1 * |s - s'| := mul_le_mul_of_nonneg_right hqs (abs_nonneg _)
      _ = |s - s'| := one_mul _
  rw [hS1] at h1
  rw [hS2] at h2
  rw [pinballLoss_def, pinballLoss_def, abs_sub_le_iff]
  exact ⟨h1.trans hb1, h2.trans hb2⟩

theorem abs_pinballLoss_sub_le_of_radius {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (S S' s : ℝ) :
    |pinballLoss α S s - pinballLoss α S' s| ≤ |S - S'| := by
  have h1 := Statistics.quantileLoss_sub_ge (1 - α) (S - s) (S' - s)
  have h2 := Statistics.quantileLoss_sub_ge (1 - α) (S' - s) (S - s)
  have hS1 : (S - s) - (S' - s) = S - S' := by ring
  have hS2 : (S' - s) - (S - s) = S' - S := by ring
  have hqs : Statistics.quantileScale (1 - α) ≤ 1 := by
    rw [Statistics.quantileScale_def, show 1 - (1 - α) = α by ring]
    exact max_le (by linarith) hα1
  have hb1 : Statistics.quantileLoss (1 - α) (S - S') ≤ |S - S'| :=
    (Statistics.quantileLoss_le_quantileScale_mul_abs _ _).trans
      ((mul_le_mul_of_nonneg_right hqs (abs_nonneg _)).trans_eq (one_mul _))
  have hb2 : Statistics.quantileLoss (1 - α) (S' - S) ≤ |S - S'| :=
    (Statistics.quantileLoss_le_quantileScale_mul_abs _ _).trans
      ((mul_le_mul_of_nonneg_right hqs (abs_nonneg _)).trans_eq
        (by rw [one_mul, abs_sub_comm]))
  rw [hS1] at h1
  rw [hS2] at h2
  rw [pinballLoss_def, pinballLoss_def, abs_sub_le_iff]
  exact ⟨h1.trans hb1, h2.trans hb2⟩

/-- Subgradient `∇ℓ^{(t)}(s) = α - 1{s < S}` (`eq:grad_loss`). -/
noncomputable def pinballGrad (α S s : ℝ) : ℝ :=
  α - miscoverage S s

theorem pinballGrad_def (α S s : ℝ) : pinballGrad α S s = α - miscoverage S s := rfl

theorem pinballGrad_of_lt {α S s : ℝ} (h : s < S) : pinballGrad α S s = -(1 - α) := by
  rw [pinballGrad_def, miscoverage_of_lt h]; ring

theorem pinballGrad_of_le {α S s : ℝ} (h : S ≤ s) : pinballGrad α S s = α := by
  rw [pinballGrad_def, miscoverage_of_le h]; ring

/-- Subgradient inequality for the convex pinball loss: `ℓ(S, s) - ℓ(S, s') ≤ g(s) * (s - s')`. -/
theorem pinballLoss_sub_le_pinballGrad_mul (α S s s' : ℝ) :
    pinballLoss α S s - pinballLoss α S s' ≤ pinballGrad α S s * (s - s') := by
  rw [pinballLoss_eq_max, pinballLoss_eq_max]
  by_cases hlt : s < S
  · rw [pinballGrad_of_lt hlt, max_eq_left (by nlinarith : α * (s - S) ≤ (1 - α) * (S - s))]
    have hle := le_max_left ((1 - α) * (S - s')) (α * (s' - S))
    linarith
  · have hleS : S ≤ s := not_lt.mp hlt
    rw [pinballGrad_of_le hleS, max_eq_right (by nlinarith : (1 - α) * (S - s) ≤ α * (s - S))]
    have hle := le_max_right ((1 - α) * (S - s')) (α * (s' - S))
    linarith

/-- Lower and upper magnitude bounds `min α (1 - α) ≤ |∇ℓ(S, s)| ≤ max α (1 - α) ≤ 1` for
`α ∈ [0, 1]` (repaired sharp version of the paper's `|∇ℓ| ≥ α`, which fails for `α > 1/2`). -/
theorem min_le_abs_pinballGrad {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (S s : ℝ) :
    min α (1 - α) ≤ |pinballGrad α S s| := by
  by_cases h : s < S
  · rw [pinballGrad_of_lt h, abs_neg, abs_of_nonneg (sub_nonneg.mpr hα1)]
    exact min_le_right _ _
  · rw [pinballGrad_of_le (not_lt.mp h), abs_of_nonneg hα0]
    exact min_le_left _ _

theorem abs_pinballGrad_le_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (S s : ℝ) :
    |pinballGrad α S s| ≤ 1 := by
  by_cases h : s < S
  · rw [pinballGrad_of_lt h, abs_neg, abs_of_nonneg (sub_nonneg.mpr hα1)]
    linarith
  · rw [pinballGrad_of_le (not_lt.mp h), abs_of_nonneg hα0]
    exact hα1

theorem pinballLoss_le_of_bounds {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {S s B : ℝ}
    (_hS : S ∈ Set.Icc (0 : ℝ) B) (hs : |s - S| ≤ B) :
    pinballLoss α S s ≤ B := by
  rw [pinballLoss_def]
  have h1 := Statistics.quantileLoss_le_quantileScale_mul_abs (1 - α) (S - s)
  have hqs : Statistics.quantileScale (1 - α) ≤ 1 := by
    rw [Statistics.quantileScale_def, show 1 - (1 - α) = α by ring]
    exact max_le (by linarith) hα1
  calc Statistics.quantileLoss (1 - α) (S - s)
      ≤ Statistics.quantileScale (1 - α) * |S - s| := h1
    _ ≤ 1 * |S - s| := mul_le_mul_of_nonneg_right hqs (abs_nonneg _)
    _ = |s - S| := by rw [one_mul, abs_sub_comm]
    _ ≤ B := hs

end PinballLoss

/-! ### 2. Scale-Free Online Gradient Descent (`alg:ogd`) -/

section SFOGD

/-- Joint state of SF-OGD (`alg:ogd`, `eq:ogd_update`) started at 1-based time `t₀ ≥ 1`
(for standalone `alg:ogd`, `t₀ = 1`), tracked as `(s_hat, G_sq)` at the end of step `n ≥ 0`
(after `n` gradient updates from `(sInit, 0)`). Namely, after `n` steps:
- `sfogdState α η sInit S t₀ n = (ŝ_{t₀ + n}, ∑_{j = t₀}^{t₀ + n - 1} (∇ℓ^{(j)}(ŝ_j))^2)`. -/
noncomputable def sfogdState (α η sInit : ℝ) (S : ℕ → ℝ) (t₀ : ℕ) : ℕ → ℝ × ℝ
  | 0 => (sInit, 0)
  | n + 1 =>
    let st := sfogdState α η sInit S t₀ n
    let g := pinballGrad α (S (t₀ + n)) st.1
    let gsq := st.2 + g ^ 2
    let sNext := if gsq = 0 then st.1 else st.1 - η * g / Real.sqrt gsq
    (sNext, gsq)

/-- Predicted radius `ŝ_{t₀ + n}` of an SF-OGD instance started at `t₀` after `n` updates. -/
noncomputable def sfogdPredRel (α η sInit : ℝ) (S : ℕ → ℝ) (t₀ n : ℕ) : ℝ :=
  (sfogdState α η sInit S t₀ n).1

/-- Cumulative squared gradient norm `∑_{j = t₀}^{t₀ + n - 1} (∇ℓ^{(j)}(ŝ_j))^2`. -/
noncomputable def sfogdGradSqRel (α η sInit : ℝ) (S : ℕ → ℝ) (t₀ n : ℕ) : ℝ :=
  (sfogdState α η sInit S t₀ n).2

/-- 1-based predicted radius `ŝ_t` of standalone SF-OGD (`alg:ogd`) starting at `t = 1` with `ŝ_1
= sInit`. -/
noncomputable def sfogdPred (α η sInit : ℝ) (S : ℕ → ℝ) (t : ℕ) : ℝ :=
  sfogdPredRel α η sInit S 1 (t - 1)

theorem sfogdPred_def (α η sInit : ℝ) (S : ℕ → ℝ) (t : ℕ) :
    sfogdPred α η sInit S t = sfogdPredRel α η sInit S 1 (t - 1) := rfl

/-- 1-based predicted radius `ŝ_{i, t}` of expert `𝒜_i` (`t ≥ i`). -/
noncomputable def sfogdExpertPred (α η sInit : ℝ) (S : ℕ → ℝ) (i t : ℕ) : ℝ :=
  sfogdPredRel α η sInit S i (t - i)

theorem sfogdExpertPred_def (α η sInit : ℝ) (S : ℕ → ℝ) (i t : ℕ) :
    sfogdExpertPred α η sInit S i t = sfogdPredRel α η sInit S i (t - i) := rfl

@[simp]
theorem sfogdState_zero (α η sInit : ℝ) (S : ℕ → ℝ) (t₀ : ℕ) :
    sfogdState α η sInit S t₀ 0 = (sInit, 0) := rfl

theorem sfogdState_succ (α η sInit : ℝ) (S : ℕ → ℝ) (t₀ n : ℕ) :
    sfogdState α η sInit S t₀ (n + 1) =
      let st := sfogdState α η sInit S t₀ n
      let g := pinballGrad α (S (t₀ + n)) st.1
      let gsq := st.2 + g ^ 2
      let sNext := if gsq = 0 then st.1 else st.1 - η * g / Real.sqrt gsq
      (sNext, gsq) := rfl

@[simp]
theorem sfogdPredRel_zero (α η sInit : ℝ) (S : ℕ → ℝ) (t₀ : ℕ) :
    sfogdPredRel α η sInit S t₀ 0 = sInit := rfl

@[simp]
theorem sfogdGradSqRel_zero (α η sInit : ℝ) (S : ℕ → ℝ) (t₀ : ℕ) :
    sfogdGradSqRel α η sInit S t₀ 0 = 0 := rfl

theorem sfogdGradSqRel_succ (α η sInit : ℝ) (S : ℕ → ℝ) (t₀ n : ℕ) :
    sfogdGradSqRel α η sInit S t₀ (n + 1) =
      sfogdGradSqRel α η sInit S t₀ n +
        (pinballGrad α (S (t₀ + n)) (sfogdPredRel α η sInit S t₀ n)) ^ 2 := rfl

theorem sfogdPredRel_succ (α η sInit : ℝ) (S : ℕ → ℝ) (t₀ n : ℕ) :
    sfogdPredRel α η sInit S t₀ (n + 1) =
      let g := pinballGrad α (S (t₀ + n)) (sfogdPredRel α η sInit S t₀ n)
      let gsq := sfogdGradSqRel α η sInit S t₀ (n + 1)
      if gsq = 0 then sfogdPredRel α η sInit S t₀ n else
        sfogdPredRel α η sInit S t₀ n - η * g / Real.sqrt gsq := rfl

theorem sfogdGradSqRel_eq_sum (α η sInit : ℝ) (S : ℕ → ℝ) (t₀ n : ℕ) :
    sfogdGradSqRel α η sInit S t₀ n =
      ∑ j ∈ Finset.range n, (pinballGrad α (S (t₀ + j)) (sfogdPredRel α η sInit S t₀ j)) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [sfogdGradSqRel_succ, ih, Finset.sum_range_succ]

theorem sfogdGradSqRel_nonneg (α η sInit : ℝ) (S : ℕ → ℝ) (t₀ n : ℕ) :
    0 ≤ sfogdGradSqRel α η sInit S t₀ n := by
  rw [sfogdGradSqRel_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem sfogdPred_one (α η sInit : ℝ) (S : ℕ → ℝ) :
    sfogdPred α η sInit S 1 = sInit := rfl

theorem sfogdPred_succ {α η sInit : ℝ} {S : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t) :
    sfogdPred α η sInit S (t + 1) =
      let g := pinballGrad α (S t) (sfogdPred α η sInit S t)
      let gsq := sfogdGradSqRel α η sInit S 1 t
      if gsq = 0 then sfogdPred α η sInit S t else
        sfogdPred α η sInit S t - η * g / Real.sqrt gsq := by
  have h1 : t + 1 - 1 = (t - 1) + 1 := by omega
  have h2 : 1 + (t - 1) = t := by omega
  have h3 : t - 1 + 1 = t := by omega
  simp only [sfogdPred, h1]
  rw [sfogdPredRel_succ]
  simp only [h2, h3]

@[simp]
theorem sfogdExpertPred_self (α η sInit : ℝ) (S : ℕ → ℝ) (i : ℕ) :
    sfogdExpertPred α η sInit S i i = sInit := by
  simp [sfogdExpertPred]

theorem sfogdExpertPred_succ {α η sInit : ℝ} {S : ℕ → ℝ} {i t : ℕ} (hit : i ≤ t) :
    sfogdExpertPred α η sInit S i (t + 1) =
      let g := pinballGrad α (S t) (sfogdExpertPred α η sInit S i t)
      let gsq := sfogdGradSqRel α η sInit S i (t - i + 1)
      if gsq = 0 then sfogdExpertPred α η sInit S i t else
        sfogdExpertPred α η sInit S i t - η * g / Real.sqrt gsq := by
  have h1 : t + 1 - i = (t - i) + 1 := by omega
  have h2 : i + (t - i) = t := by omega
  simp only [sfogdExpertPred, h1]
  rw [sfogdPredRel_succ]
  simp only [h2]

end SFOGD

/-! ### 3. Lifetime, Active Set, Prior, and SAOCP (`alg:cbce`) -/

section SAOCP

/-- Dyadic 2-adic valuation scale `u(t) = max {2^n | 2^n ∣ t}` for `t ≥ 1` (`0` for `t = 0`),
matching `proofs.tex:7` (`u(t) := max_n {2^n : t ≡ 0 mod 2^n}`). -/
def dyadicScale (t : ℕ) : ℕ :=
  if t = 0 then 0 else 2 ^ t.factorization 2

/-- Expert lifetime `L(t) = g * u(t)` (`eq:lifetime`). -/
def lifetime (g t : ℕ) : ℕ :=
  g * dyadicScale t

theorem dyadicScale_zero : dyadicScale 0 = 0 := rfl

theorem dyadicScale_pos {t : ℕ} (ht : t ≠ 0) : 0 < dyadicScale t := by
  simp [dyadicScale, ht]

theorem dyadicScale_dvd (t : ℕ) : dyadicScale t ∣ t := by
  by_cases ht : t = 0
  · simp [ht]
  · simpa [dyadicScale, ht] using Nat.ordProj_dvd t 2

theorem dyadicScale_le {t : ℕ} (ht : 0 < t) : dyadicScale t ≤ t :=
  Nat.le_of_dvd ht (dyadicScale_dvd t)

theorem dyadicScale_odd_mul {k n : ℕ} (hk : Odd k) : dyadicScale (k * 2 ^ n) = 2 ^ n := by
  have hne : k * 2 ^ n ≠ 0 := mul_ne_zero hk.pos.ne' (by positivity)
  have h2notdvd : ¬ (2 ∣ k) := by
    obtain ⟨m, rfl⟩ := hk
    intro ⟨q, hq⟩
    omega
  have hfact : (k * 2 ^ n).factorization 2 = n := by
    rw [Nat.factorization_mul hk.pos.ne' (by positivity), Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h2notdvd, zero_add,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  simp [dyadicScale, hne, hfact]

theorem dyadicScale_eq_pow_iff {t n : ℕ} (ht : t ≠ 0) :
    2 ^ n ∣ t → 2 ^ n ≤ dyadicScale t := by
  intro hdvd
  rw [dyadicScale, ite_eq_right ht]
  exact Nat.pow_le_pow_right two_pos ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ht).mp
    hdvd)

theorem lifetime_pos {g t : ℕ} (hg : 1 ≤ g) (ht : 1 ≤ t) : 0 < lifetime g t :=
  Nat.mul_pos hg (dyadicScale_pos (by omega))

/-- Set of active experts at time `t` (`alg:cbce`, Line 2: `{i ∈ [1..t] | t - L(i) < i ≤ t}`,
equivalently `i ≤ t < i + L(i)`). Using `Finset.Icc 1 t`. -/
def activeExperts (g t : ℕ) : Finset ℕ :=
  (Finset.Icc 1 t).filter fun i ↦ t < i + lifetime g i

theorem mem_activeExperts_iff {g t i : ℕ} :
    i ∈ activeExperts g t ↔ 1 ≤ i ∧ i ≤ t ∧ t < i + lifetime g i := by
  simp [activeExperts, Finset.mem_Icc, and_assoc]

theorem self_mem_activeExperts {g t : ℕ} (hg : 1 ≤ g) (ht : 1 ≤ t) :
    t ∈ activeExperts g t := by
  rw [mem_activeExperts_iff]
  exact ⟨ht, le_rfl, Nat.lt_add_of_pos_right (lifetime_pos hg ht)⟩

/-- Unnormalized prior weight `π_i = i^{-2} * (1 + ⌊log₂ i⌋)^{-1}` for `i ≥ 1` (`alg:cbce`
Line 3). Using `Nat.log 2 i = ⌊log₂ i⌋` cleanly for exact integer arithmetic. -/
noncomputable def cbcePrior (i : ℕ) : ℝ :=
  if i = 0 then 0 else ((i : ℝ) ^ 2 * (1 + (Nat.log 2 i : ℝ)))⁻¹

theorem cbcePrior_pos {i : ℕ} (hi : 1 ≤ i) : 0 < cbcePrior i := by
  have hi0 : i ≠ 0 := by omega
  rw [cbcePrior, ite_eq_right hi0]
  have h1 : (0 : ℝ) < (i : ℝ) ^ 2 := by positivity
  have h2 : (0 : ℝ) < 1 + (Nat.log 2 i : ℝ) := by positivity
  exact inv_pos.mpr (mul_pos h1 h2)

theorem cbcePrior_nonneg (i : ℕ) : 0 ≤ cbcePrior i := by
  by_cases hi : i = 0
  · simp [cbcePrior, hi]
  · exact (cbcePrior_pos (Nat.one_le_iff_ne_zero.mpr hi)).le

/-- Single-step coin-betting weight update for expert `i` at round `t` given `t` rounds of history:
`w_{i, t+1} = (1 / (t - i + 1 + ktShift)) * sumG * (1 + sumWG)`.
- `ktShift = 0`: literal paper denominator `t - i + 1` (`alg:cbce` Line 10).
- `ktShift = 1`: corrected KT denominator `t - i + 2`. -/
noncomputable def cbceWeightUpdate (ktShift i t : ℕ) (sumG sumWG : ℝ) : ℝ :=
  (1 / ((t - i + 1 + ktShift : ℕ) : ℝ)) * sumG * (1 + sumWG)

/-- Instantaneous expert weight aggregation probability vector `p_{t, i}` at step `t` given
expert weights `w_i` (`alg:cbce` Lines 3-5):
unnormalized `w_hat_i = π_i * max (w_i) 0` on `Active(t)`; normalized if positive sum, else
normalized `π_i` over `Active(t)`. -/
noncomputable def cbceProbFromWeights (g t : ℕ) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i ∈ activeExperts g t then
    let active := activeExperts g t
    let unnorm := fun j ↦ cbcePrior j * max (w j) 0
    let Zhat := ∑ j ∈ active, unnorm j
    if 0 < Zhat then unnorm i / Zhat
    else cbcePrior i / (∑ j ∈ active, cbcePrior j)
  else 0

theorem cbceProbFromWeights_nonneg (g t : ℕ) (w : ℕ → ℝ) (i : ℕ) :
    0 ≤ cbceProbFromWeights g t w i := by
  rw [cbceProbFromWeights]
  by_cases h1 : i ∈ activeExperts g t
  · rw [ite_eq_left h1]
    dsimp only
    by_cases h2 : 0 < ∑ j ∈ activeExperts g t, cbcePrior j * max (w j) 0
    · rw [ite_eq_left h2]
      exact div_nonneg (mul_nonneg (cbcePrior_nonneg i) (le_max_right _ _)) h2.le
    · rw [ite_eq_right h2]
      exact div_nonneg (cbcePrior_nonneg i) (Finset.sum_nonneg fun _ _ ↦ cbcePrior_nonneg _)
  · rw [ite_eq_right h1]

theorem sum_cbceProbFromWeights_eq_one {g t : ℕ} (hg : 1 ≤ g) (ht : 1 ≤ t) (w : ℕ → ℝ) :
    ∑ i ∈ activeExperts g t, cbceProbFromWeights g t w i = 1 := by
  set active := activeExperts g t
  set Zhat := ∑ j ∈ active, cbcePrior j * max (w j) 0
  have hZpi : 0 < ∑ j ∈ active, cbcePrior j := by
    refine Finset.sum_pos' (fun j _ ↦ cbcePrior_nonneg j) ⟨t, self_mem_activeExperts hg ht, ?_⟩
    exact cbcePrior_pos ht
  by_cases hZ : 0 < Zhat
  · calc ∑ i ∈ active, cbceProbFromWeights g t w i
        = ∑ i ∈ active, (cbcePrior i * max (w i) 0) / Zhat := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp [cbceProbFromWeights, active, Zhat, hi, hZ]
      _ = Zhat / Zhat := (Finset.sum_div _ _ _).symm
      _ = 1 := div_self hZ.ne'
  · calc ∑ i ∈ active, cbceProbFromWeights g t w i
        = ∑ i ∈ active, cbcePrior i / (∑ j ∈ active, cbcePrior j) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp [cbceProbFromWeights, active, Zhat, hi, hZ]
      _ = (∑ j ∈ active, cbcePrior j) / (∑ j ∈ active, cbcePrior j) :=
          (Finset.sum_div _ _ _).symm
      _ = 1 := div_self hZpi.ne'

/-- Online state of SAOCP (`alg:cbce`) at the end of time `t : ℕ`:
- `pred t` = `ŝ_t` (`ŝ_0 = 0`, `ŝ_1 = 0`, and for `t ≥ 2` the convex combination over `Active(t)`)
- `expertPred t i` = `ŝ_{i, t}` (current prediction of expert `i` after updates before `t`)
- `expertGradSq t i` = cumulative squared gradient of expert `i` before round `t`
- `weight t i` = `w_{i, t}` (initialized `w_{t, t} = 0` at start of round `t`)
- `sumG t i` = `∑_{j=i}^{t-1} g_{i, j}`
- `sumWG t i` = `∑_{j=i}^{t-1} w_{i, j} g_{i, j}`. -/
structure SAOCPState where
  /-- Meta-algorithm prediction `ŝ_t` at round `t`. -/
  pred : ℝ
  /-- Individual expert prediction `ŝ_{i, t}`. -/
  expertPred : ℕ → ℝ
  /-- Individual expert cumulative squared gradient norm. -/
  expertGradSq : ℕ → ℝ
  /-- Coin-betting betting fraction `w_{i, t}`. -/
  weight : ℕ → ℝ
  /-- Cumulative coin outcomes `∑_{j=i}^{t-1} g_{i,j}`. -/
  sumG : ℕ → ℝ
  /-- Cumulative wealth gain `∑_{j=i}^{t-1} w_{i,j} g_{i,j}`. -/
  sumWG : ℕ → ℝ

/-- Parameterized SAOCP state sequence (`alg:cbce`):
returns the state **after** completing round `t` (so `saocpStep ... 0` is initial empty state
with `pred = 0`, and round `t ≥ 1` computes `ŝ_t`, observes `S_t`, and updates active experts
`i ∈ Active(t)` to produce `w_{i, t+1}`, `ŝ_{i, t+1}`).
Specifically, `saocpStep ... t` holds:
- `(saocpStep ... t).pred = ŝ_t` (for `t ≥ 1`, and `0` for `t = 0`),
- `(saocpStep ... t).weight i = w_{i, t+1}` (for `i ∈ Active(t)`),
- `(saocpStep ... t).expertPred i = ŝ_{i, t+1}`.
This avoids mutual recursion and keeps `ŝ_t` directly computable from `saocpStep ... (t - 1)`. -/
noncomputable def saocpStep (α D η lossScale : ℝ) (ktShift g : ℕ) (S : ℕ → ℝ) :
    ℕ → SAOCPState
  | 0 => {
      pred := 0
      expertPred := fun _ ↦ 0
      expertGradSq := fun _ ↦ 0
      weight := fun _ ↦ 0
      sumG := fun _ ↦ 0
      sumWG := fun _ ↦ 0 }
  | t + 1 =>
    -- Round index is `tNow := t + 1 ≥ 1`.
    let prev := saocpStep α D η lossScale ktShift g S t
    let tNow := t + 1
    let active := activeExperts g tNow
    -- Initialize expert `tNow` with `ŝ_{tNow, tNow} := ŝ_t` (`prev.pred`, with `ŝ_0 = 0`)
    -- and `w_{tNow, tNow} := 0`.
    let sExpBefore : ℕ → ℝ := fun i ↦ if i = tNow then prev.pred else prev.expertPred i
    let gsqBefore : ℕ → ℝ := fun i ↦ if i = tNow then 0 else prev.expertGradSq i
    let wBefore : ℕ → ℝ := fun i ↦ if i = tNow then 0 else prev.weight i
    let sumGBefore : ℕ → ℝ := fun i ↦ if i = tNow then 0 else prev.sumG i
    let sumWGBefore : ℕ → ℝ := fun i ↦ if i = tNow then 0 else prev.sumWG i
    -- Line 6 (`line:cbce_aggregation`): `ŝ_1 = 0`, else aggregate over `Active(tNow)`.
    let pNow : ℕ → ℝ := cbceProbFromWeights g tNow wBefore
    let sHatNow : ℝ := if tNow = 1 then 0 else ∑ i ∈ active, pNow i * sExpBefore i
    -- Observe `S_{tNow}` and compute loss `ℓ^{(tNow)}`
    let lMeta : ℝ := pinballLoss α (S tNow) sHatNow
    -- Update all `i ∈ Active(tNow)` (`Lines 8-11`)
    let sExpAfter : ℕ → ℝ := fun i ↦
      if i ∈ active then
        let grad := pinballGrad α (S tNow) (sExpBefore i)
        let gsqNew := gsqBefore i + grad ^ 2
        if gsqNew = 0 then sExpBefore i else sExpBefore i - η * grad / Real.sqrt gsqNew
      else sExpBefore i
    let gsqAfter : ℕ → ℝ := fun i ↦
      if i ∈ active then gsqBefore i + (pinballGrad α (S tNow) (sExpBefore i)) ^ 2 else gsqBefore i
    let gCoin : ℕ → ℝ := fun i ↦
      let diff := (lMeta - pinballLoss α (S tNow) (sExpBefore i)) / lossScale
      if 0 < wBefore i then diff else max diff 0
    let sumGAfter : ℕ → ℝ := fun i ↦
      if i ∈ active then sumGBefore i + gCoin i else sumGBefore i
    let sumWGAfter : ℕ → ℝ := fun i ↦
      if i ∈ active then sumWGBefore i + wBefore i * gCoin i else sumWGBefore i
    let wAfter : ℕ → ℝ := fun i ↦
      if i ∈ active then cbceWeightUpdate ktShift i tNow (sumGAfter i) (sumWGAfter i)
      else wBefore i
    { pred := sHatNow
      expertPred := sExpAfter
      expertGradSq := gsqAfter
      weight := wAfter
      sumG := sumGAfter
      sumWG := sumWGAfter }

/-- Predicted radius `ŝ_t` produced by SAOCP (`alg:cbce`) at round `t ≥ 1`. -/
noncomputable def saocpPred (α D η lossScale : ℝ) (ktShift g : ℕ) (S : ℕ → ℝ) (t : ℕ) : ℝ :=
  (saocpStep α D η lossScale ktShift g S t).pred

/-- Expert weight vector `p_{t, i}` used by SAOCP (`alg:cbce`) at round `t ≥ 1`. -/
noncomputable def saocpProb (α D η lossScale : ℝ) (ktShift g : ℕ) (S : ℕ → ℝ) (t i : ℕ) : ℝ :=
  if t = 0 then 0 else
    let prev := saocpStep α D η lossScale ktShift g S (t - 1)
    let wBefore : ℕ → ℝ := fun j ↦ if j = t then 0 else prev.weight j
    cbceProbFromWeights g t wBefore i

/-- Expert prediction `ŝ_{i, t}` at the beginning of round `t` (before round `t`'s update). -/
noncomputable def saocpExpertPredBefore (α D η lossScale : ℝ) (ktShift g : ℕ) (S : ℕ → ℝ)
    (t i : ℕ) : ℝ :=
  if t = 0 then 0 else
    let prev := saocpStep α D η lossScale ktShift g S (t - 1)
    if i = t then prev.pred else prev.expertPred i

/-- Coin-betting bet `w_{i, t}` at the beginning of round `t` (before round `t`'s update). -/
noncomputable def saocpWeightBefore (α D η lossScale : ℝ) (ktShift g : ℕ) (S : ℕ → ℝ)
    (t i : ℕ) : ℝ :=
  if t = 0 then 0 else
    let prev := saocpStep α D η lossScale ktShift g S (t - 1)
    if i = t then 0 else prev.weight i

/-- Coin outcome `g_{i, t}` observed at round `t` for `i ∈ Active(t)`. -/
noncomputable def saocpCoin (α D η lossScale : ℝ) (ktShift g : ℕ) (S : ℕ → ℝ)
    (t i : ℕ) : ℝ :=
  let w := saocpWeightBefore α D η lossScale ktShift g S t i
  let diff := (pinballLoss α (S t) (saocpPred α D η lossScale ktShift g S t) -
    pinballLoss α (S t) (saocpExpertPredBefore α D η lossScale ktShift g S t i)) / lossScale
  if 0 < w then diff else max diff 0

/-- Literal paper specialization of SAOCP (`alg:cbce`):
`η = D / √3`, `lossScale = D`, `ktShift = 0`. -/
noncomputable def saocpPaperPred (α D : ℝ) (g : ℕ) (S : ℕ → ℝ) (t : ℕ) : ℝ :=
  saocpPred α D (D / Real.sqrt 3) D 0 g S t

/-- Normalized KT-sound specialization of SAOCP: `η = D / √3`,
`lossScale = (1 + 1 / √3) * D`, `ktShift = 1` (ensuring `g_{i,t} ∈ [-1, 1]` and valid KT
wealth positivity via `(t - i + 2)`). -/
noncomputable def saocpNormPred (α D : ℝ) (g : ℕ) (S : ℕ → ℝ) (t : ℕ) : ℝ :=
  saocpPred α D (D / Real.sqrt 3) ((1 + 1 / Real.sqrt 3) * D) 1 g S t

@[simp]
theorem saocpStep_zero (α D η lossScale : ℝ) (ktShift g : ℕ) (S : ℕ → ℝ) :
    (saocpStep α D η lossScale ktShift g S 0).pred = 0 := rfl

@[simp]
theorem saocpPred_zero (α D η lossScale : ℝ) (ktShift g : ℕ) (S : ℕ → ℝ) :
    saocpPred α D η lossScale ktShift g S 0 = 0 := rfl

@[simp]
theorem saocpPred_one (α D η lossScale : ℝ) (ktShift g : ℕ) (S : ℕ → ℝ) :
    saocpPred α D η lossScale ktShift g S 1 = 0 := by
  simp [saocpPred, saocpStep]

theorem saocpPred_succ {α D η lossScale : ℝ} {ktShift g : ℕ} {S : ℕ → ℝ} {t : ℕ} (_ht : 1 ≤ t) :
    saocpPred α D η lossScale ktShift g S (t + 1) =
      ∑ i ∈ activeExperts g (t + 1),
        saocpProb α D η lossScale ktShift g S (t + 1) i *
          saocpExpertPredBefore α D η lossScale ktShift g S (t + 1) i := by
  have hne1 : t + 1 ≠ 1 := by omega
  have hne0 : t + 1 ≠ 0 := by omega
  rw [saocpPred, saocpStep]
  simp only [ite_eq_right hne1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [saocpProb, saocpExpertPredBefore, Nat.add_sub_cancel, ite_eq_right hne0]

theorem saocpProb_nonneg (α D η lossScale : ℝ) (ktShift g : ℕ) (S : ℕ → ℝ) (t i : ℕ) :
    0 ≤ saocpProb α D η lossScale ktShift g S t i := by
  by_cases ht : t = 0
  · simp [saocpProb, ht]
  · simp only [saocpProb, ht, ↓reduceIte]
    exact cbceProbFromWeights_nonneg _ _ _ _

theorem saocpProb_eq_zero_of_notMem {α D η lossScale : ℝ} {ktShift g : ℕ} {S : ℕ → ℝ}
    {t i : ℕ} (hi : i ∉ activeExperts g t) :
    saocpProb α D η lossScale ktShift g S t i = 0 := by
  by_cases ht : t = 0
  · simp [saocpProb, ht]
  · simp [saocpProb, ht, cbceProbFromWeights, hi]

theorem sum_saocpProb_active {α D η lossScale : ℝ} {ktShift g : ℕ} {S : ℕ → ℝ}
    {t : ℕ} (hg : 1 ≤ g) (ht : 1 ≤ t) :
    ∑ i ∈ activeExperts g t, saocpProb α D η lossScale ktShift g S t i = 1 := by
  have ht0 : t ≠ 0 := by omega
  simp only [saocpProb, ht0, ↓reduceIte]
  exact sum_cbceProbFromWeights_eq_one hg ht _

end SAOCP

/-! ### 4. Evaluation Metrics (`Err`, `Reg`, `SAReg`, `S_β(T)`) -/

section Metrics

/-- Empirical miscoverage error `Err(T) = |(1 / T) * ∑_{t=1}^T err_t - α|` (`eq:aci_coverage`). -/
noncomputable def empiricalCoverageError (α : ℝ) (S sHat : ℕ → ℝ) (T : ℕ) : ℝ :=
  |((∑ t ∈ Finset.Icc 1 T, miscoverage (S t) (sHat t)) / (T : ℝ)) - α|

theorem empiricalCoverageError_def (α : ℝ) (S sHat : ℕ → ℝ) (T : ℕ) :
    empiricalCoverageError α S sHat T =
      |((∑ t ∈ Finset.Icc 1 T, miscoverage (S t) (sHat t)) / (T : ℝ)) - α| := rfl

/-- Interval regret on `[τ, τ + k - 1]` against comparator `s* : ℝ` (`proofs.tex:11`). -/
noncomputable def intervalRegret (α : ℝ) (S sHat : ℕ → ℝ) (τ k : ℕ) (sStar : ℝ) : ℝ :=
  ∑ t ∈ Finset.Icc τ (τ + k - 1), (pinballLoss α (S t) (sHat t) - pinballLoss α (S t) sStar)

theorem intervalRegret_def (α : ℝ) (S sHat : ℕ → ℝ) (τ k : ℕ) (sStar : ℝ) :
    intervalRegret α S sHat τ k sStar =
      ∑ t ∈ Finset.Icc τ (τ + k - 1), (pinballLoss α (S t) (sHat t) - pinballLoss α (S t) sStar) :=
  rfl

/-- Standard full-horizon regret `Reg(T) = ∑_{t=1}^T ℓ^{(t)}(ŝ_t) - inf_{s* ∈ ℝ} ∑_{t=1}^T
ℓ^{(t)}(s*)` (`eq:aci_regret`), realized cleanly as
`⨆ sStar : ℝ, intervalRegret α S sHat 1 T sStar`.
Note: since `∑_{t=1}^T ℓ^{(t)}(s*) ≥ 0` and grows linearly as `|s*| → ∞`, the supremum is finite
and attained on `[0, D]` whenever `S_t ∈ [0, D]`. -/
noncomputable def regret (α : ℝ) (S sHat : ℕ → ℝ) (T : ℕ) : ℝ :=
  ⨆ sStar : ℝ, intervalRegret α S sHat 1 T sStar

theorem regret_def (α : ℝ) (S sHat : ℕ → ℝ) (T : ℕ) :
    regret α S sHat T = ⨆ sStar : ℝ, intervalRegret α S sHat 1 T sStar := rfl

/-- `intervalRegret α S sHat τ k` is bounded above over all `s* : ℝ` when `α ∈ [0, 1]`. -/
theorem bddAbove_intervalRegret {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (S sHat : ℕ → ℝ) (τ k : ℕ) :
    BddAbove (Set.range fun sStar : ℝ ↦ intervalRegret α S sHat τ k sStar) := by
  refine ⟨∑ t ∈ Finset.Icc τ (τ + k - 1), pinballLoss α (S t) (sHat t), ?_⟩
  rintro _ ⟨sStar, rfl⟩
  dsimp only
  rw [intervalRegret_def]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  linarith [pinballLoss_nonneg hα0 hα1 (S t) sStar]

/-- Strongly adaptive regret `SAReg(T, k) = max_{1 ≤ τ, τ + k - 1 ≤ T} sup_{s* ∈ ℝ} Regret_τ^k(s*)`
(`eq:sa_regret`), returning `0` when no length-`k` sub-interval `[τ, τ + k - 1] ⊆ [1, T]` exists
(`k = 0` or `k > T`). -/
noncomputable def stronglyAdaptiveRegret (α : ℝ) (S sHat : ℕ → ℝ) (T k : ℕ) : ℝ :=
  if hk : 1 ≤ k ∧ k ≤ T then
    (Finset.Icc 1 (T + 1 - k)).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      fun τ ↦ ⨆ sStar : ℝ, intervalRegret α S sHat τ k sStar
  else 0

theorem stronglyAdaptiveRegret_def (α : ℝ) (S sHat : ℕ → ℝ) (T k : ℕ) :
    stronglyAdaptiveRegret α S sHat T k =
      if hk : 1 ≤ k ∧ k ≤ T then
        (Finset.Icc 1 (T + 1 - k)).sup'
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
          fun τ ↦ ⨆ sStar : ℝ, intervalRegret α S sHat τ k sStar
      else 0 := rfl

/-- Every valid length-`k` sub-window `[τ, τ + k - 1] ⊆ [1, T]` has interval regret against any
comparator `sStar : ℝ` bounded above by `stronglyAdaptiveRegret α S sHat T k` when `α ∈ [0, 1]`. -/
theorem le_stronglyAdaptiveRegret {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (S sHat : ℕ → ℝ) {T k τ : ℕ} (hk : 1 ≤ k) (hτ : 1 ≤ τ) (hτk : τ + k - 1 ≤ T)
    (sStar : ℝ) :
    intervalRegret α S sHat τ k sStar ≤ stronglyAdaptiveRegret α S sHat T k := by
  rw [stronglyAdaptiveRegret_def, dite_eq_left (⟨hk, by omega⟩ : 1 ≤ k ∧ k ≤ T)]
  exact (le_ciSup (bddAbove_intervalRegret hα0 hα1 S sHat τ k) sStar).trans
    (Finset.le_sup' (fun j ↦ ⨆ s : ℝ, intervalRegret α S sHat j k s)
      (Finset.mem_Icc.mpr ⟨hτ, by omega⟩))

/-- At horizon length `k = T` (`T ≥ 1`), `SAReg(T, T) = Reg(T)` (`algorithm.tex:15`). -/
theorem stronglyAdaptiveRegret_self_eq_regret (α : ℝ) (S sHat : ℕ → ℝ) {T : ℕ}
    (hT : 1 ≤ T) :
    stronglyAdaptiveRegret α S sHat T T = regret α S sHat T := by
  rw [stronglyAdaptiveRegret_def, regret_def, dite_eq_left (⟨hT, le_rfl⟩ : 1 ≤ T ∧ T ≤ T)]
  refine le_antisymm (Finset.sup'_le _ _ fun τ hτ ↦ ?_) ?_
  · have hτ1 : τ = 1 := by rw [Finset.mem_Icc] at hτ; omega
    rw [hτ1]
  · exact Finset.le_sup' (fun τ ↦ ⨆ sStar : ℝ, intervalRegret α S sHat τ T sStar)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)

/-- Path length `V_{[τ, τ + k - 1]} = ∑_{t = τ + 1}^{τ + k - 1} |S_t - S_{t - 1}|`
(`prop:cbce_dynamic_regret`). -/
noncomputable def pathLength (S : ℕ → ℝ) (τ k : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc (τ + 1) (τ + k - 1), |S t - S (t - 1)|

theorem pathLength_def (S : ℕ → ℝ) (τ k : ℕ) :
    pathLength S τ k = ∑ t ∈ Finset.Icc (τ + 1) (τ + k - 1), |S t - S (t - 1)| := rfl

/-- Even block grouping end-time `t_j(L, T) = min (j * L) T` (`eq:ogd_grouping`). -/
def groupEnd (L T j : ℕ) : ℕ :=
  min (j * L) T

theorem groupEnd_def (L T j : ℕ) : groupEnd L T j = min (j * L) T := rfl

/-- Cumulative squared gradient norm `G^i_{i:t} = √(∑_{τ=i}^t (err_{τ,i} - α)^2)` for expert `i`
from `i` to `t` (`thm:cbce_coverage_nonexp_full`). -/
noncomputable def expertGradNorm (α : ℝ) (S : ℕ → ℝ) (sExp : ℕ → ℕ → ℝ) (i t : ℕ) : ℝ :=
  Real.sqrt (∑ τ ∈ Finset.Icc i t, (pinballGrad α (S τ) (sExp i τ)) ^ 2)

theorem expertGradNorm_def (α : ℝ) (S : ℕ → ℝ) (sExp : ℕ → ℕ → ℝ) (i t : ℕ) :
    expertGradNorm α S sExp i t =
      Real.sqrt (∑ τ ∈ Finset.Icc i t, (pinballGrad α (S τ) (sExp i τ)) ^ 2) := rfl

/-- Single-group weight smoothness contribution `max_{t ∈ G_j} ∑_{i=1}^t |p_{t,i} - ...|`. -/
noncomputable def groupWeightVariation (α : ℝ) (S : ℕ → ℝ) (p : ℕ → ℕ → ℝ)
    (sExp : ℕ → ℕ → ℝ) (L T j : ℕ) : ℝ :=
  let tPrev := groupEnd L T (j - 1)
  let tCurr := groupEnd L T j
  let G := Finset.Icc (tPrev + 1) tCurr
  if hG : G.Nonempty then
    Finset.sup' G hG fun t ↦
      ∑ i ∈ Finset.Icc 1 t,
        |p t i - (if i ≤ tPrev then p tPrev i *
          (expertGradNorm α S sExp i tPrev / expertGradNorm α S sExp i t) else 0)|
  else 0

theorem groupWeightVariation_def (α : ℝ) (S : ℕ → ℝ) (p : ℕ → ℕ → ℝ)
    (sExp : ℕ → ℕ → ℝ) (L T j : ℕ) :
    groupWeightVariation α S p sExp L T j =
      let tPrev := groupEnd L T (j - 1)
      let tCurr := groupEnd L T j
      let G := Finset.Icc (tPrev + 1) tCurr
      if hG : G.Nonempty then
        Finset.sup' G hG fun t ↦
          ∑ i ∈ Finset.Icc 1 t,
            |p t i - (if i ≤ tPrev then p tPrev i *
              (expertGradNorm α S sExp i tPrev / expertGradNorm α S sExp i t) else 0)|
      else 0 := rfl

/-- Weight smoothness functional `S_β(T)` from `thm:cbce_coverage_nonexp_full`
(`proofs.tex:160`), with `p_{t_{j-1}, i} = 0` for `i > t_{j-1}` and `0 / 0 = 0` for `G^i_{i:t}`. -/
noncomputable def weightSmoothness (α : ℝ) (S : ℕ → ℝ) (p : ℕ → ℕ → ℝ)
    (sExp : ℕ → ℕ → ℝ) (T : ℕ) (β : ℝ) : ℝ :=
  let L := Nat.ceil ((T : ℝ) ^ β)
  let K := Nat.ceil ((T : ℝ) / (L : ℝ))
  1 + ∑ j ∈ Finset.Icc 2 K, groupWeightVariation α S p sExp L T j

theorem weightSmoothness_def (α : ℝ) (S : ℕ → ℝ) (p : ℕ → ℕ → ℝ)
    (sExp : ℕ → ℕ → ℝ) (T : ℕ) (β : ℝ) :
    weightSmoothness α S p sExp T β =
      let L := Nat.ceil ((T : ℝ) ^ β)
      let K := Nat.ceil ((T : ℝ) / (L : ℝ))
      1 + ∑ j ∈ Finset.Icc 2 K, groupWeightVariation α S p sExp L T j := rfl

theorem groupWeightVariation_nonneg (α : ℝ) (S : ℕ → ℝ) (p : ℕ → ℕ → ℝ)
    (sExp : ℕ → ℕ → ℝ) (L T j : ℕ) :
    0 ≤ groupWeightVariation α S p sExp L T j := by
  dsimp only [groupWeightVariation]
  by_cases hG : (Finset.Icc (groupEnd L T (j - 1) + 1) (groupEnd L T j)).Nonempty
  · rw [dite_eq_left hG]
    obtain ⟨t, ht⟩ := hG
    let f : ℕ → ℝ := fun t ↦ ∑ i ∈ Finset.Icc 1 t,
      |p t i - (if i ≤ groupEnd L T (j - 1) then p (groupEnd L T (j - 1)) i *
        (expertGradNorm α S sExp i (groupEnd L T (j - 1)) / expertGradNorm α S sExp i t)
        else 0)|
    have hnn : 0 ≤ f t := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    exact le_trans hnn (Finset.le_sup' f ht)
  · rw [dite_eq_right hG]

theorem le_groupWeightVariation {α : ℝ} {S : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    {sExp : ℕ → ℕ → ℝ} {L T j t : ℕ}
    (ht : t ∈ Finset.Icc (groupEnd L T (j - 1) + 1) (groupEnd L T j)) :
    ∑ i ∈ Finset.Icc 1 t,
      |p t i - (if i ≤ groupEnd L T (j - 1) then p (groupEnd L T (j - 1)) i *
        (expertGradNorm α S sExp i (groupEnd L T (j - 1)) / expertGradNorm α S sExp i t)
        else 0)| ≤ groupWeightVariation α S p sExp L T j := by
  dsimp only [groupWeightVariation]
  have hG : (Finset.Icc (groupEnd L T (j - 1) + 1) (groupEnd L T j)).Nonempty := ⟨t, ht⟩
  rw [dite_eq_left hG]
  let f : ℕ → ℝ := fun t ↦ ∑ i ∈ Finset.Icc 1 t,
    |p t i - (if i ≤ groupEnd L T (j - 1) then p (groupEnd L T (j - 1)) i *
      (expertGradNorm α S sExp i (groupEnd L T (j - 1)) / expertGradNorm α S sExp i t)
      else 0)|
  exact Finset.le_sup' f ht

theorem one_le_weightSmoothness (α : ℝ) (S : ℕ → ℝ) (p : ℕ → ℕ → ℝ)
    (sExp : ℕ → ℕ → ℝ) (T : ℕ) (β : ℝ) :
    1 ≤ weightSmoothness α S p sExp T β := by
  dsimp only [weightSmoothness]
  have hnn : 0 ≤ ∑ j ∈ Finset.Icc 2 (Nat.ceil ((T : ℝ) / (Nat.ceil ((T : ℝ) ^ β) : ℝ))),
      groupWeightVariation α S p sExp (Nat.ceil ((T : ℝ) ^ β)) T j :=
    Finset.sum_nonneg fun j _ ↦
      groupWeightVariation_nonneg α S p sExp (Nat.ceil ((T : ℝ) ^ β)) T j
  linarith

end Metrics

end

end Papers.arxiv_2302_07869

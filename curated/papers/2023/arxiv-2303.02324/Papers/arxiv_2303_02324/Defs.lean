module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Brucks, Taposh Banerjee, Rahul Mishra,
   "Modeling and Quickest Detection of a Rapidly Approaching Object", arXiv:2303.02324 (v1),
   https://arxiv.org/abs/2303.02324v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.NeymanPearson
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Process.Stopping

/-!
# Exploding Processes and Minimax Change-Point Formulations

Core definitions and structural properties from Section 2 of Brucks, Banerjee, and Mishra
(`arXiv:2303.02324v1`):

- Monotone likelihood ratio (`MLRDominates`, $f \prec h$) and exploding stochastic processes
  (`IsExplodingProcess`, Definition 2.1 / ), bridging to
  `ProbabilityTheory.HasMonotoneLikelihoodRatio`.
- Pre- and post-change point model (`IsExplodingChangePointModel`, Section 2.2).
- Natural observation filtration `obsFiltration`, conditional essential supremum `condEssSup`,
  Lorden (`lordenWorstCaseDelay`, `\eqref{eq:lorden}`) and Pollak (`pollakWorstCaseDelay`,
  `\eqref{eq:pollak}`) worst-case detection delays, average run length to false alarm
  (`arlFalseAlarm`), and the universal inequality `pollakWorstCaseDelay_le_lordenWorstCaseDelay`.

## Main declarations

- `Papers.arxiv_2303_02324.MLRDominates`
- `Papers.arxiv_2303_02324.IsExplodingProcess`
- `Papers.arxiv_2303_02324.IsExplodingChangePointModel`
- `Papers.arxiv_2303_02324.obsFiltration`
- `Papers.arxiv_2303_02324.lordenDelay`, `Papers.arxiv_2303_02324.pollakDelay`
- `Papers.arxiv_2303_02324.condEssSup`
- `Papers.arxiv_2303_02324.lordenWorstCaseDelay`,
  `Papers.arxiv_2303_02324.pollakWorstCaseDelay`
- `Papers.arxiv_2303_02324.arlFalseAlarm`
- `Papers.arxiv_2303_02324.pollakWorstCaseDelay_le_lordenWorstCaseDelay`

## Source correspondence

- `SQA_exploding_qcd.tex` Section 2.1 (lines 142–163): Definition 2.1.
- `SQA_exploding_qcd.tex` Section 2.2 (lines 166–177): exploding change-point model.
- `SQA_exploding_qcd.tex` Section 2.3 (lines 180–198): Eqs. `\eqref{eq:lorden}` and
  `\eqref{eq:pollak}`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_02324

/-! ### 1. Monotone likelihood ratio order and exploding processes (Section 2.1) -/

section ExplodingModel

/-- **Monotone likelihood ratio (MLR) dominance** `f ≺ h` on `ℝ` with respect to a reference
measure `μ`: both densities are nonnegative `μ`-integrable with total integral `1`, `f` is strictly
positive, and the likelihood ratio `x ↦ h x / f x` is monotone nondecreasing on `ℝ`. -/
def MLRDominates (μ : Measure ℝ) (f h : ℝ → ℝ) : Prop :=
  Measurable f ∧ Measurable h ∧
  (∀ x, 0 < f x) ∧ (∀ x, 0 ≤ h x) ∧
  ∫ x, f x ∂μ = 1 ∧ ∫ x, h x ∂μ = 1 ∧
  Monotone (fun x ↦ h x / f x)

/-- Definitional unfolding of `MLRDominates`. -/
theorem mlrDominates_def (μ : Measure ℝ) (f h : ℝ → ℝ) :
    MLRDominates μ f h = (Measurable f ∧ Measurable h ∧ (∀ x, 0 < f x) ∧ (∀ x, 0 ≤ h x) ∧
      ∫ x, f x ∂μ = 1 ∧ ∫ x, h x ∂μ = 1 ∧ Monotone (fun x ↦ h x / f x)) := by rfl

/-- Characterization of `MLRDominates`. -/
@[simp, grind =]
theorem mlrDominates_iff {μ : Measure ℝ} {f h : ℝ → ℝ} :
    MLRDominates μ f h ↔ Measurable f ∧ Measurable h ∧ (∀ x, 0 < f x) ∧ (∀ x, 0 ≤ h x) ∧
      ∫ x, f x ∂μ = 1 ∧ ∫ x, h x ∂μ = 1 ∧ Monotone (fun x ↦ h x / f x) := by rfl

/-- Cross-multiplication inequality `h x * f y ≤ h y * f x` for `x ≤ y` under `MLRDominates`. -/
theorem MLRDominates.mul_le_mul {μ : Measure ℝ} {f h : ℝ → ℝ} (hmlr : MLRDominates μ f h)
    {x y : ℝ} (hxy : x ≤ y) : h x * f y ≤ h y * f x := by
  rcases hmlr with ⟨_, _, hf_pos, _, _, _, hmono⟩
  have hdiv : h x / f x ≤ h y / f y := hmono hxy
  rw [div_le_div_iff₀ (hf_pos x) (hf_pos y)] at hdiv
  exact hdiv

/-- Transitivity of `MLRDominates`. -/
theorem MLRDominates.trans {μ : Measure ℝ} {f₁ f₂ f₃ : ℝ → ℝ}
    (h12 : MLRDominates μ f₁ f₂) (h23 : MLRDominates μ f₂ f₃) : MLRDominates μ f₁ f₃ := by
  rcases h12 with ⟨mf1, mf2, hf1_pos, hf2_nn, int1, int2, mono12⟩
  rcases h23 with ⟨_, mf3, hf2_pos, hf3_nn, _, int3, mono23⟩
  refine ⟨mf1, mf3, hf1_pos, hf3_nn, int1, int3, fun x y hxy ↦ ?_⟩
  have h1 : f₂ x / f₁ x ≤ f₂ y / f₁ y := mono12 hxy
  have h2 : f₃ x / f₂ x ≤ f₃ y / f₂ y := mono23 hxy
  have hmul : (f₃ x / f₂ x) * (f₂ x / f₁ x) ≤ (f₃ y / f₂ y) * (f₂ y / f₁ y) :=
    _root_.mul_le_mul h2 h1
      (div_nonneg (hf2_nn x) (hf1_pos x).le) (div_nonneg (hf3_nn y) (hf2_pos y).le)
  rwa [div_mul_div_cancel₀ (hf2_pos x).ne', div_mul_div_cancel₀ (hf2_pos y).ne'] at hmul

/-- Under `MLRDominates μ f h`, `f` is `μ`-integrable. -/
theorem MLRDominates.integrable_left {μ : Measure ℝ} {f h : ℝ → ℝ}
    (hmlr : MLRDominates μ f h) : Integrable f μ := by
  by_contra hni
  have h1 := hmlr.2.2.2.2.1
  rw [integral_undef hni] at h1
  exact zero_ne_one h1

/-- Under `MLRDominates μ f h`, `h` is `μ`-integrable. -/
theorem MLRDominates.integrable_right {μ : Measure ℝ} {f h : ℝ → ℝ}
    (hmlr : MLRDominates μ f h) : Integrable h μ := by
  by_contra hni
  have h1 := hmlr.2.2.2.2.2.1
  rw [integral_undef hni] at h1
  exact zero_ne_one h1

/-- Under `MLRDominates μ f h`, `f` is measurable. -/
theorem MLRDominates.measurable_left {μ : Measure ℝ} {f h : ℝ → ℝ}
    (hmlr : MLRDominates μ f h) : Measurable f := hmlr.1

/-- Under `MLRDominates μ f h`, `h` is measurable. -/
theorem MLRDominates.measurable_right {μ : Measure ℝ} {f h : ℝ → ℝ}
    (hmlr : MLRDominates μ f h) : Measurable h := hmlr.2.1

/-- Under `MLRDominates μ f h`, `f` is everywhere strictly positive. -/
theorem MLRDominates.pos_left {μ : Measure ℝ} {f h : ℝ → ℝ}
    (hmlr : MLRDominates μ f h) (x : ℝ) : 0 < f x := hmlr.2.2.1 x

/-- Under `MLRDominates μ f h`, `h` is everywhere nonnegative. -/
theorem MLRDominates.nonneg_right {μ : Measure ℝ} {f h : ℝ → ℝ}
    (hmlr : MLRDominates μ f h) (x : ℝ) : 0 ≤ h x := hmlr.2.2.2.1 x

/-- Under `MLRDominates μ f h`, `∫ f ∂μ = 1`. -/
theorem MLRDominates.integral_left {μ : Measure ℝ} {f h : ℝ → ℝ}
    (hmlr : MLRDominates μ f h) : ∫ x, f x ∂μ = 1 := hmlr.2.2.2.2.1

/-- Under `MLRDominates μ f h`, `∫ h ∂μ = 1`. -/
theorem MLRDominates.integral_right {μ : Measure ℝ} {f h : ℝ → ℝ}
    (hmlr : MLRDominates μ f h) : ∫ x, h x ∂μ = 1 := hmlr.2.2.2.2.2.1

/-- Under `MLRDominates μ f h`, the ratio `x ↦ h x / f x` is monotone nondecreasing. -/
theorem MLRDominates.monotone_ratio {μ : Measure ℝ} {f h : ℝ → ℝ}
    (hmlr : MLRDominates μ f h) : Monotone (fun x ↦ h x / f x) := hmlr.2.2.2.2.2.2

/-- Under `MLRDominates μ f h`, `μ.withDensity (ofReal ∘ f)` is a probability measure. -/
theorem MLRDominates.isProbabilityMeasure_left {μ : Measure ℝ} {f h : ℝ → ℝ}
    (hmlr : MLRDominates μ f h) :
    IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hmlr.integrable_left
      (Eventually.of_forall fun x ↦ (hmlr.pos_left x).le),
    hmlr.2.2.2.2.1, ENNReal.ofReal_one]⟩

/-- Under `MLRDominates μ f h`, `μ.withDensity (ofReal ∘ h)` is a probability measure. -/
theorem MLRDominates.isProbabilityMeasure_right {μ : Measure ℝ} {f h : ℝ → ℝ}
    (hmlr : MLRDominates μ f h) :
    IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (h x)) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hmlr.integrable_right
      (Eventually.of_forall hmlr.nonneg_right),
    hmlr.2.2.2.2.2.1, ENNReal.ofReal_one]⟩

/-- Under `MLRDominates μ f h`, the reference measure `μ` is `σ`-finite because `f > 0`
everywhere and `f` is `μ`-integrable. -/
theorem MLRDominates.sigmaFinite {μ : Measure ℝ} {f h : ℝ → ℝ}
    (hmlr : MLRDominates μ f h) : SigmaFinite μ := by
  refine ⟨⟨⟨fun n ↦ {x : ℝ | (1 : ℝ) / ((n : ℝ) + 1) ≤ f x}, fun _ ↦ mem_univ _,
    fun n ↦ ?_, ?_⟩⟩⟩
  · have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    have hbound : ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1)) *
        μ {x : ℝ | (1 : ℝ) / ((n : ℝ) + 1) ≤ f x} ≤
        ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
      rw [← setLIntegral_const]
      exact (setLIntegral_mono' (hmlr.measurable_left measurableSet_Ici) fun x hx ↦
        ENNReal.ofReal_le_ofReal hx).trans (setLIntegral_le_lintegral _ _)
    have hint_lt : ∫⁻ x, ENNReal.ofReal (f x) ∂μ < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hmlr.integrable_left
        (Eventually.of_forall fun x ↦ (hmlr.pos_left x).le), hmlr.2.2.2.2.1, ENNReal.ofReal_one]
      exact ENNReal.one_lt_top
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne'] at hbound
    exact hint_lt.not_ge hbound
  · ext x
    simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hmlr.pos_left x)
    exact ⟨n, by simpa only [Nat.cast_add, Nat.cast_one] using hn.le⟩

/-- Bridge from `MLRDominates` to `ProbabilityTheory.HasMonotoneLikelihoodRatio`. -/
theorem MLRDominates.hasMonotoneLikelihoodRatio {μ : Measure ℝ} {f h : ℝ → ℝ}
    (hmlr : MLRDominates μ f h) :
    HasMonotoneLikelihoodRatio μ id (fun b : Bool ↦ if b then h else f) := by
  rcases hmlr with ⟨_, _, hf_pos, hf_nn, _, _, hmono⟩
  rw [hasMonotoneLikelihoodRatio_iff]
  intro b₀ b₁ hb
  cases b₀ <;> cases b₁
  · exact ⟨fun _ ↦ 1, monotone_const, fun _ ↦ zero_le_one, Eventually.of_forall fun x ↦ by simp⟩
  · refine ⟨fun x ↦ h x / f x, hmono, fun x ↦ div_nonneg (hf_nn x) (hf_pos x).le,
      Eventually.of_forall fun x ↦ ?_⟩
    simp [div_mul_cancel₀ _ (hf_pos x).ne']
  · exact absurd (hb rfl) Bool.noConfusion
  · exact ⟨fun _ ↦ 1, monotone_const, fun _ ↦ zero_le_one, Eventually.of_forall fun x ↦ by simp⟩

/-- **Exploding process** (Definition 2.1, ): a sequence of real-valued
random variables `{X_n}_{n ≥ 1}` on `(Ω, P)` with densities `{f_n}_{n ≥ 0}` with respect to `μ`
such that:
1. `{X_n}_{n ≥ 1}` are jointly independent under `P`,
2. `X_n` has law `μ.withDensity (fun x ↦ ENNReal.ofReal (f (n - 1) x))` for every `n ≥ 1`, and
3. `MLRDominates μ (f n) (f (n + 1))` holds for every `n ≥ 0`. -/
def IsExplodingProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μ : Measure ℝ)
    (X : ℕ → Ω → ℝ) (f : ℕ → ℝ → ℝ) : Prop :=
  (∀ n ≥ 1, Measurable (X n)) ∧
  iIndepFun (fun k : ℕ ↦ X (k + 1)) P ∧
  (∀ n ≥ 1, P.map (X n) = μ.withDensity (fun x ↦ ENNReal.ofReal (f (n - 1) x))) ∧
  (∀ n : ℕ, MLRDominates μ (f n) (f (n + 1)))

/-- Definitional unfolding of `IsExplodingProcess`. -/
theorem isExplodingProcess_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μ : Measure ℝ)
    (X : ℕ → Ω → ℝ) (f : ℕ → ℝ → ℝ) :
    IsExplodingProcess P μ X f =
      ((∀ n ≥ 1, Measurable (X n)) ∧
        iIndepFun (fun k : ℕ ↦ X (k + 1)) P ∧
        (∀ n ≥ 1, P.map (X n) = μ.withDensity (fun x ↦ ENNReal.ofReal (f (n - 1) x))) ∧
        (∀ n : ℕ, MLRDominates μ (f n) (f (n + 1)))) := by rfl

/-- Characterization of `IsExplodingProcess`. -/
@[simp, grind =]
theorem isExplodingProcess_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
    {X : ℕ → Ω → ℝ} {f : ℕ → ℝ → ℝ} :
    IsExplodingProcess P μ X f ↔
      (∀ n ≥ 1, Measurable (X n)) ∧
      iIndepFun (fun k : ℕ ↦ X (k + 1)) P ∧
      (∀ n ≥ 1, P.map (X n) = μ.withDensity (fun x ↦ ENNReal.ofReal (f (n - 1) x))) ∧
      (∀ n : ℕ, MLRDominates μ (f n) (f (n + 1))) := by rfl

/-- Bridge from `IsExplodingProcess` to `ProbabilityTheory.HasMonotoneLikelihoodRatio`. -/
theorem IsExplodingProcess.hasMonotoneLikelihoodRatio {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} {X : ℕ → Ω → ℝ} {f : ℕ → ℝ → ℝ}
    (hexp : IsExplodingProcess P μ X f) : HasMonotoneLikelihoodRatio μ id f := by
  have hmlr_le : ∀ n d : ℕ, MLRDominates μ (f n) (f (n + d)) := by
    intro n d
    induction d with
    | zero =>
      refine ⟨(hexp.2.2.2 n).measurable_left, (hexp.2.2.2 n).measurable_left,
        (hexp.2.2.2 n).pos_left, fun x ↦ ((hexp.2.2.2 n).pos_left x).le,
        (hexp.2.2.2 n).2.2.2.2.1, (hexp.2.2.2 n).2.2.2.2.1, fun x y _ ↦ ?_⟩
      simp [div_self ((hexp.2.2.2 n).pos_left _).ne']
    | succ d ih => exact ih.trans (hexp.2.2.2 (n + d))
  rw [hasMonotoneLikelihoodRatio_iff]
  intro n₀ n₁ hle
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  have h := hmlr_le n₀ d
  refine ⟨fun x ↦ f (n₀ + d) x / f n₀ x, h.2.2.2.2.2.2,
    fun x ↦ div_nonneg (h.nonneg_right x) (h.pos_left x).le,
    Eventually.of_forall fun x ↦ ?_⟩
  simp [div_mul_cancel₀ _ (h.pos_left x).ne']

/-- **Change-point model** for an exploding post-change process (Section 2.2):
- `g ≺ f 0` and `{f_n}_{n ≥ 0}` forms an MLR-increasing chain `f n ≺ f (n + 1)`.
- Under `P_inf` (`P_∞`), `{X_n}_{n ≥ 1}` are i.i.d. with density `g`.
- For every change point `ν ≥ 1`, under `P_nu ν` (`P_ν`), `{X_n}_{n ≥ 1}` are jointly independent
  with `X_n ~ g` for `1 ≤ n < ν` and `X_n ~ f (n - ν)` for `n ≥ ν`. -/
def IsExplodingChangePointModel {Ω : Type*} [MeasurableSpace Ω]
    (P_inf : Measure Ω) (P_nu : ℕ → Measure Ω) (μ : Measure ℝ)
    (X : ℕ → Ω → ℝ) (g : ℝ → ℝ) (f : ℕ → ℝ → ℝ) : Prop :=
  IsProbabilityMeasure P_inf ∧
  (∀ ν ≥ 1, IsProbabilityMeasure (P_nu ν)) ∧
  (∀ n ≥ 1, Measurable (X n)) ∧
  MLRDominates μ g (f 0) ∧
  (∀ n : ℕ, MLRDominates μ (f n) (f (n + 1))) ∧
  iIndepFun (fun k : ℕ ↦ X (k + 1)) P_inf ∧
  (∀ n ≥ 1, P_inf.map (X n) = μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) ∧
  (∀ ν ≥ 1, iIndepFun (fun k : ℕ ↦ X (k + 1)) (P_nu ν)) ∧
  (∀ ν ≥ 1, ∀ n ≥ 1, n < ν →
    (P_nu ν).map (X n) = μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) ∧
  (∀ ν ≥ 1, ∀ n ≥ 1, ν ≤ n →
    (P_nu ν).map (X n) = μ.withDensity (fun x ↦ ENNReal.ofReal (f (n - ν) x)))

/-- Definitional unfolding of `IsExplodingChangePointModel`. -/
theorem isExplodingChangePointModel_def {Ω : Type*} [MeasurableSpace Ω]
    (P_inf : Measure Ω) (P_nu : ℕ → Measure Ω) (μ : Measure ℝ)
    (X : ℕ → Ω → ℝ) (g : ℝ → ℝ) (f : ℕ → ℝ → ℝ) :
    IsExplodingChangePointModel P_inf P_nu μ X g f =
      (IsProbabilityMeasure P_inf ∧
        (∀ ν ≥ 1, IsProbabilityMeasure (P_nu ν)) ∧
        (∀ n ≥ 1, Measurable (X n)) ∧
        MLRDominates μ g (f 0) ∧
        (∀ n : ℕ, MLRDominates μ (f n) (f (n + 1))) ∧
        iIndepFun (fun k : ℕ ↦ X (k + 1)) P_inf ∧
        (∀ n ≥ 1, P_inf.map (X n) = μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) ∧
        (∀ ν ≥ 1, iIndepFun (fun k : ℕ ↦ X (k + 1)) (P_nu ν)) ∧
        (∀ ν ≥ 1, ∀ n ≥ 1, n < ν →
          (P_nu ν).map (X n) = μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) ∧
        (∀ ν ≥ 1, ∀ n ≥ 1, ν ≤ n →
          (P_nu ν).map (X n) = μ.withDensity (fun x ↦ ENNReal.ofReal (f (n - ν) x)))) := by rfl

/-- Characterization of `IsExplodingChangePointModel`. -/
@[simp, grind =]
theorem isExplodingChangePointModel_iff {Ω : Type*} [MeasurableSpace Ω]
    {P_inf : Measure Ω} {P_nu : ℕ → Measure Ω} {μ : Measure ℝ}
    {X : ℕ → Ω → ℝ} {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ} :
    IsExplodingChangePointModel P_inf P_nu μ X g f ↔
      IsProbabilityMeasure P_inf ∧
      (∀ ν ≥ 1, IsProbabilityMeasure (P_nu ν)) ∧
      (∀ n ≥ 1, Measurable (X n)) ∧
      MLRDominates μ g (f 0) ∧
      (∀ n : ℕ, MLRDominates μ (f n) (f (n + 1))) ∧
      iIndepFun (fun k : ℕ ↦ X (k + 1)) P_inf ∧
      (∀ n ≥ 1, P_inf.map (X n) = μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) ∧
      (∀ ν ≥ 1, iIndepFun (fun k : ℕ ↦ X (k + 1)) (P_nu ν)) ∧
      (∀ ν ≥ 1, ∀ n ≥ 1, n < ν →
        (P_nu ν).map (X n) = μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) ∧
      (∀ ν ≥ 1, ∀ n ≥ 1, ν ≤ n →
        (P_nu ν).map (X n) = μ.withDensity (fun x ↦ ENNReal.ofReal (f (n - ν) x))) := by rfl

/-- Observation measurability extracted from `IsExplodingChangePointModel`. -/
theorem IsExplodingChangePointModel.measurable_X {Ω : Type*} [MeasurableSpace Ω]
    {P_inf : Measure Ω} {P_nu : ℕ → Measure Ω} {μ : Measure ℝ}
    {X : ℕ → Ω → ℝ} {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (h : IsExplodingChangePointModel P_inf P_nu μ X g f) :
    ∀ n ≥ 1, Measurable (X n) := h.2.2.1

/-- `MLRDominates μ g (f 0)` extracted from `IsExplodingChangePointModel`. -/
theorem IsExplodingChangePointModel.mlr_g_f0 {Ω : Type*} [MeasurableSpace Ω]
    {P_inf : Measure Ω} {P_nu : ℕ → Measure Ω} {μ : Measure ℝ}
    {X : ℕ → Ω → ℝ} {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (h : IsExplodingChangePointModel P_inf P_nu μ X g f) :
    MLRDominates μ g (f 0) := h.2.2.2.1

/-- Stepwise MLR dominance `f n ≺ f (n + 1)` extracted from `IsExplodingChangePointModel`. -/
theorem IsExplodingChangePointModel.mlr_succ {Ω : Type*} [MeasurableSpace Ω]
    {P_inf : Measure Ω} {P_nu : ℕ → Measure Ω} {μ : Measure ℝ}
    {X : ℕ → Ω → ℝ} {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (h : IsExplodingChangePointModel P_inf P_nu μ X g f) (n : ℕ) :
    MLRDominates μ (f n) (f (n + 1)) := h.2.2.2.2.1 n

/-- `MLRDominates μ g (f k)` for every `k : ℕ` under `IsExplodingChangePointModel`. -/
theorem IsExplodingChangePointModel.mlr_g_f {Ω : Type*} [MeasurableSpace Ω]
    {P_inf : Measure Ω} {P_nu : ℕ → Measure Ω} {μ : Measure ℝ}
    {X : ℕ → Ω → ℝ} {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (h : IsExplodingChangePointModel P_inf P_nu μ X g f) (k : ℕ) :
    MLRDominates μ g (f k) := by
  induction k with
  | zero => exact h.2.2.2.1
  | succ k ih => exact ih.trans (h.2.2.2.2.1 k)

/-- Under `IsExplodingChangePointModel`, at change point `ν = 1`, `{X_n}_{n ≥ 1}` under `P_nu 1`
is an exploding process with densities `{f_n}_{n ≥ 0}`. -/
theorem IsExplodingChangePointModel.isExplodingProcess_one {Ω : Type*} [MeasurableSpace Ω]
    {P_inf : Measure Ω} {P_nu : ℕ → Measure Ω} {μ : Measure ℝ}
    {X : ℕ → Ω → ℝ} {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (h : IsExplodingChangePointModel P_inf P_nu μ X g f) :
    IsExplodingProcess (P_nu 1) μ X f := by
  rcases h with ⟨_, _, hX_meas, _, hf_mlr, _, _, hind_nu, _, hpost⟩
  exact ⟨hX_meas, hind_nu 1 le_rfl, fun n hn ↦ hpost 1 le_rfl n hn hn, hf_mlr⟩

end ExplodingModel

/-! ### 2. Filtration, Lorden and Pollak minimax delay criteria (Section 2.3) -/

section MinimaxFormulations

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Natural filtration `ℱ_n = σ(X_1, ..., X_n)` (`ℱ_0 = ⊥`) generated by observations
`{X_n}_{n ≥ 1}`. -/
def obsFiltration (X : ℕ → Ω → ℝ) (hX : ∀ n ≥ 1, Measurable (X n)) : Filtration ℕ m0 where
  seq n := ⨆ i ∈ Finset.Icc 1 n, MeasurableSpace.comap (X i) inferInstance
  mono' _ _ hij := iSup_le fun k ↦ iSup_le fun hk ↦
    le_iSup₂_of_le k
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans hij⟩)
      le_rfl
  le' _ := iSup_le fun k ↦ iSup_le fun hk ↦
    (hX k (Finset.mem_Icc.mp hk).1).comap_le

/-- Definitional unfolding of `obsFiltration`. -/
theorem obsFiltration_apply (X : ℕ → Ω → ℝ) (hX : ∀ n ≥ 1, Measurable (X n)) (n : ℕ) :
    obsFiltration X hX n = ⨆ i ∈ Finset.Icc 1 n, MeasurableSpace.comap (X i) inferInstance := by
  rfl

/-- At `n = 0`, `obsFiltration X hX 0 = ⊥`. -/
@[simp, grind =]
theorem obsFiltration_zero (X : ℕ → Ω → ℝ) (hX : ∀ n ≥ 1, Measurable (X n)) :
    obsFiltration X hX 0 = ⊥ := by
  rw [obsFiltration_apply]
  refine le_antisymm (iSup_le fun i ↦ iSup_le fun hi ↦ ?_) bot_le
  have := Finset.mem_Icc.mp hi
  omega

/-- For `1 ≤ i ≤ n`, `X i` is measurable with respect to `obsFiltration X hX n`. -/
theorem measurable_obsFiltration_of_mem_Icc {X : ℕ → Ω → ℝ} (hX : ∀ n ≥ 1, Measurable (X n))
    {i n : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    Measurable[obsFiltration X hX n] (X i) := by
  rw [obsFiltration_apply]
  exact Measurable.mono (comap_measurable (X i))
    (le_iSup₂_of_le i (Finset.mem_Icc.mpr ⟨hi1, hin⟩) le_rfl) le_rfl

/-- Pathwise Lorden delay `(τ - ν + 1)^+` in `ℝ≥0∞`. -/
noncomputable def lordenDelay (ν : ℕ) (τ : Ω → WithTop ℕ) (ω : Ω) : ℝ≥0∞ :=
  match τ ω with
  | ⊤ => ⊤
  | (m : ℕ) => ((m + 1 - ν : ℕ) : ℝ≥0∞)

/-- Definitional unfolding of `lordenDelay`. -/
theorem lordenDelay_def (ν : ℕ) (τ : Ω → WithTop ℕ) (ω : Ω) :
    lordenDelay ν τ ω = match τ ω with | ⊤ => ⊤ | (m : ℕ) => ((m + 1 - ν : ℕ) : ℝ≥0∞) := by rfl

/-- Evaluation of `lordenDelay` when `τ ω = ⊤`. -/
@[simp, grind =]
theorem lordenDelay_top (ν : ℕ) (τ : Ω → WithTop ℕ) {ω : Ω} (h : τ ω = ⊤) :
    lordenDelay ν τ ω = ⊤ := by
  simp [lordenDelay, h]

/-- Evaluation of `lordenDelay` at a finite stopping time value `τ ω = m`. -/
theorem lordenDelay_coe (ν : ℕ) (τ : Ω → WithTop ℕ) {m : ℕ} {ω : Ω} (h : τ ω = (m : WithTop ℕ)) :
    lordenDelay ν τ ω = ((m + 1 - ν : ℕ) : ℝ≥0∞) := by
  rw [lordenDelay_def, h]
  rfl

/-- Pathwise Pollak excess delay `τ - ν` in `ℝ≥0∞` (evaluated on `{τ ≥ ν}`). -/
noncomputable def pollakDelay (ν : ℕ) (τ : Ω → WithTop ℕ) (ω : Ω) : ℝ≥0∞ :=
  match τ ω with
  | ⊤ => ⊤
  | (m : ℕ) => ((m - ν : ℕ) : ℝ≥0∞)

/-- Definitional unfolding of `pollakDelay`. -/
theorem pollakDelay_def (ν : ℕ) (τ : Ω → WithTop ℕ) (ω : Ω) :
    pollakDelay ν τ ω = match τ ω with | ⊤ => ⊤ | (m : ℕ) => ((m - ν : ℕ) : ℝ≥0∞) := by rfl

/-- Evaluation of `pollakDelay` when `τ ω = ⊤`. -/
@[simp, grind =]
theorem pollakDelay_top (ν : ℕ) (τ : Ω → WithTop ℕ) {ω : Ω} (h : τ ω = ⊤) :
    pollakDelay ν τ ω = ⊤ := by
  simp [pollakDelay, h]

/-- Evaluation of `pollakDelay` at a finite stopping time value `τ ω = m`. -/
theorem pollakDelay_coe (ν : ℕ) (τ : Ω → WithTop ℕ) {m : ℕ} {ω : Ω} (h : τ ω = (m : WithTop ℕ)) :
    pollakDelay ν τ ω = ((m - ν : ℕ) : ℝ≥0∞) := by
  rw [pollakDelay_def, h]
  rfl

/-- Pointwise inequality `pollakDelay ν τ ω ≤ lordenDelay ν τ ω`. -/
theorem pollakDelay_le_lordenDelay (ν : ℕ) (τ : Ω → WithTop ℕ) (ω : Ω) :
    pollakDelay ν τ ω ≤ lordenDelay ν τ ω := by
  cases h : τ ω with
  | top => simp [h]
  | coe m =>
    rw [pollakDelay_coe ν τ h, lordenDelay_coe ν τ h, Nat.cast_le]
    omega

/-- Conditional essential supremum `ess sup E_P[Y | m]` of a nonnegative observable `Y : Ω → ℝ≥0∞`
given a sub-`σ`-algebra `m ≤ m0`, realized as the supremum of `(∫⁻ ω in B, Y ω ∂P) / P B` over
`m`-measurable conditioning events `B` of positive `P`-measure. -/
noncomputable def condEssSup (P : Measure Ω) (m : MeasurableSpace Ω) (Y : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (B : Set Ω) (_ : MeasurableSet[m] B) (_ : 0 < P B), (∫⁻ ω in B, Y ω ∂P) / P B

/-- Definitional unfolding of `condEssSup`. -/
theorem condEssSup_def (P : Measure Ω) (m : MeasurableSpace Ω) (Y : Ω → ℝ≥0∞) :
    condEssSup P m Y =
      ⨆ (B : Set Ω) (_ : MeasurableSet[m] B) (_ : 0 < P B), (∫⁻ ω in B, Y ω ∂P) / P B := by rfl

/-- Upper bound criterion for `condEssSup P m Y ≤ c`: it suffices that `∫⁻ ω in B, Y ω ∂P ≤ c * P B`
for every `m`-measurable set `B`. -/
theorem condEssSup_le_of_setLIntegral_le {P : Measure Ω}
    {m : MeasurableSpace Ω} {Y : Ω → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ B : Set Ω, MeasurableSet[m] B → ∫⁻ ω in B, Y ω ∂P ≤ c * P B) :
    condEssSup P m Y ≤ c := by
  rw [condEssSup_def]
  refine iSup_le fun B ↦ iSup_le fun hB ↦ iSup_le fun _ ↦ ?_
  exact ENNReal.div_le_of_le_mul (h B hB)

/-- Lower bound from a single `m`-measurable event `B` with `0 < P B`. -/
theorem div_setLIntegral_le_condEssSup {P : Measure Ω} {m : MeasurableSpace Ω}
    {Y : Ω → ℝ≥0∞} {B : Set Ω} (hB : MeasurableSet[m] B) (hpos : 0 < P B) :
    (∫⁻ ω in B, Y ω ∂P) / P B ≤ condEssSup P m Y := by
  rw [condEssSup_def]
  exact le_iSup₂_of_le B hB (le_iSup_of_le hpos le_rfl)

/-- **Lorden's worst-case detection delay** (`\eqref{eq:lorden}`):
`sup_{ν ≥ 1} ess sup E_ν[(τ - ν + 1)^+ | X_1, ..., X_{ν-1}]`. -/
noncomputable def lordenWorstCaseDelay (P_nu : ℕ → Measure Ω) (ℱ : Filtration ℕ m0)
    (τ : Ω → WithTop ℕ) : ℝ≥0∞ :=
  ⨆ (ν : ℕ) (_ : 1 ≤ ν), condEssSup (P_nu ν) (ℱ (ν - 1)) (lordenDelay ν τ)

/-- Definitional unfolding of `lordenWorstCaseDelay`. -/
theorem lordenWorstCaseDelay_def (P_nu : ℕ → Measure Ω) (ℱ : Filtration ℕ m0)
    (τ : Ω → WithTop ℕ) :
    lordenWorstCaseDelay P_nu ℱ τ =
      ⨆ (ν : ℕ) (_ : 1 ≤ ν), condEssSup (P_nu ν) (ℱ (ν - 1)) (lordenDelay ν τ) := by rfl

/-- **Pollak's worst-case conditional expected detection delay** (`\eqref{eq:pollak}`):
`sup_{ν ≥ 1} E_ν[τ - ν | τ ≥ ν]`. -/
noncomputable def pollakWorstCaseDelay (P_nu : ℕ → Measure Ω) (τ : Ω → WithTop ℕ) : ℝ≥0∞ :=
  ⨆ (ν : ℕ) (_ : 1 ≤ ν),
    (∫⁻ ω in {ω | (ν : WithTop ℕ) ≤ τ ω}, pollakDelay ν τ ω ∂P_nu ν) /
      P_nu ν {ω | (ν : WithTop ℕ) ≤ τ ω}

/-- Definitional unfolding of `pollakWorstCaseDelay`. -/
theorem pollakWorstCaseDelay_def (P_nu : ℕ → Measure Ω) (τ : Ω → WithTop ℕ) :
    pollakWorstCaseDelay P_nu τ =
      ⨆ (ν : ℕ) (_ : 1 ≤ ν),
        (∫⁻ ω in {ω | (ν : WithTop ℕ) ≤ τ ω}, pollakDelay ν τ ω ∂P_nu ν) /
          P_nu ν {ω | (ν : WithTop ℕ) ≤ τ ω} := by rfl

/-- **Mean time to false alarm** `E_∞[τ]` in `ℝ≥0∞`. -/
noncomputable def arlFalseAlarm (P_inf : Measure Ω) (τ : Ω → WithTop ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (τ ω) ∂P_inf

/-- Definitional unfolding of `arlFalseAlarm`. -/
theorem arlFalseAlarm_def (P_inf : Measure Ω) (τ : Ω → WithTop ℕ) :
    arlFalseAlarm P_inf τ = ∫⁻ ω, ENat.toENNReal (τ ω) ∂P_inf := by rfl

/-- For every `ℱ`-stopping time `τ`, Pollak's worst-case delay is bounded above by Lorden's
worst-case delay (Eqs. 244–245 and 303–304). -/
theorem pollakWorstCaseDelay_le_lordenWorstCaseDelay {P_nu : ℕ → Measure Ω}
    {ℱ : Filtration ℕ m0} {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    pollakWorstCaseDelay P_nu τ ≤ lordenWorstCaseDelay P_nu ℱ τ := by
  rw [pollakWorstCaseDelay_def, lordenWorstCaseDelay_def]
  refine iSup_le fun ν ↦ iSup_le fun hν ↦ ?_
  rcases eq_or_ne (P_nu ν {ω | (ν : WithTop ℕ) ≤ τ ω}) 0 with h0 | hne
  · simp [h0, Measure.restrict_eq_zero.mpr h0]
  · have hmeas_ge : MeasurableSet[ℱ (ν - 1)] {ω | (ν : WithTop ℕ) ≤ τ ω} := by
      have heq : {ω | (ν : WithTop ℕ) ≤ τ ω} = {ω | τ ω ≤ ((ν - 1 : ℕ) : WithTop ℕ)}ᶜ := by
        ext ω; simp only [mem_ofPred_eq, mem_compl_iff, not_le]
        cases hτw : τ ω with
        | top => simp
        | coe m =>
          have hcast (k : ℕ) : (k : WithTop ℕ) = WithTop.some k := by
            induction k with | zero => rfl | succ j ih => rw [Nat.cast_succ, ih]; rfl
          rw [hcast ν, hcast (ν - 1), WithTop.coe_le_coe, WithTop.coe_lt_coe]
          omega
      rw [heq]
      exact (hτ (ν - 1)).compl
    have hlint_le :
        ∫⁻ ω in {ω | (ν : WithTop ℕ) ≤ τ ω}, pollakDelay ν τ ω ∂P_nu ν ≤
        ∫⁻ ω in {ω | (ν : WithTop ℕ) ≤ τ ω}, lordenDelay ν τ ω ∂P_nu ν :=
      setLIntegral_mono' ((ℱ.le (ν - 1)) _ hmeas_ge)
        (fun ω _ ↦ pollakDelay_le_lordenDelay ν τ ω)
    have h1 :
        (∫⁻ ω in {ω | (ν : WithTop ℕ) ≤ τ ω}, pollakDelay ν τ ω ∂P_nu ν) /
          P_nu ν {ω | (ν : WithTop ℕ) ≤ τ ω} ≤
        (∫⁻ ω in {ω | (ν : WithTop ℕ) ≤ τ ω}, lordenDelay ν τ ω ∂P_nu ν) /
          P_nu ν {ω | (ν : WithTop ℕ) ≤ τ ω} :=
      ENNReal.div_le_div_right hlint_le _
    exact h1.trans ((div_setLIntegral_le_condEssSup hmeas_ge (pos_iff_ne_zero.mpr hne)).trans
      (le_iSup₂_of_le ν hν le_rfl))

end MinimaxFormulations

end Papers.arxiv_2303_02324

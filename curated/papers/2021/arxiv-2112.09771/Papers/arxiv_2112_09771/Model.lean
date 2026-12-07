module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phillip Lee, Kevin Smith, "Privacy Leakage
   over Dependent Attributes in One-Sided Differential Privacy", arXiv:2112.09771 (v1),
   https://arxiv.org/abs/2112.09771. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Defs
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# One-Sided Differential Privacy Model and OSDPRR Mechanisms

Formalizes the foundational definitions and Markov kernel constructions from
`Model.tex` and the binary random-variable
setup from `main.tex` (`\label{sec:main}`, lines 3–22):

1. **Exclusion-attack freedom** (`\label{def:exclusion}`, Eq. `\label{eq:exclusion}`):
   `Papers.arxiv_2112_09771.IsExclusionFree`, stated via the cross-multiplied probability
   inequality guarding zero-denominator events, together with its ratio equivalence
   `isExclusionFree_iff_div`, discrete formulation, and monotonicity in $\epsilon$.
2. **One-Sided Differential Privacy Randomized Response (OSDPRR)**:
   `Papers.arxiv_2112_09771.Suppressed`, `Papers.arxiv_2112_09771.osdprrPMF`, discrete Markov
   kernel bridge `Papers.arxiv_2112_09771.osdprrDiscreteKernel`, measurable Markov kernels
   `Papers.arxiv_2112_09771.osdprrKernel`, `Papers.arxiv_2112_09771.osdprrPiKernel`,
   `Papers.arxiv_2112_09771.osdprrRepeatedKernel`,
   `Papers.arxiv_2112_09771.osdprrPiRepeatedKernel`, and joint database-response measures
   `osdprrSingleMeasure`, `osdprrPiMeasure`, `osdprrRepeatedMeasure`, and
   `osdprrPiRepeatedMeasure`.
3. **Binary sensitivity/release indicators and multi-query predicates** (`main.tex` lines 3–22):
   `Papers.arxiv_2112_09771.releaseIndicator`,
   `Papers.arxiv_2112_09771.IsOSDPRRMechanismWeak`,
   `Papers.arxiv_2112_09771.IsOSDPRRMechanism`,
   `Papers.arxiv_2112_09771.allSuppressedIndicator`,
   `Papers.arxiv_2112_09771.IsCondMutIndepGiven`, and
   `Papers.arxiv_2112_09771.IsOSDPRRRepeated`.

## Main declarations

- `Papers.arxiv_2112_09771.IsExclusionFree`, `isExclusionFree_iff_div`, `IsExclusionFree.mono`.
- `Papers.arxiv_2112_09771.Suppressed`, `released`, `suppressed`, `osdprrPMF`,
  `osdprrDiscreteKernel`, `isDiscreteMarkovKernel_osdprrDiscreteKernel`, `osdprrKernel`,
  `osdprrKernel_apply_le_exp_mul`, `osdprrSingleMeasure`, `osdprrPiKernel`, `osdprrPiMeasure`,
  `osdprrRepeatedKernel`, `osdprrRepeatedMeasure`, `osdprrPiRepeatedKernel`,
  `osdprrPiRepeatedMeasure`.
- `Papers.arxiv_2112_09771.releaseIndicator`, `IsOSDPRRMechanismWeak`, `IsOSDPRRMechanism`,
  `allSuppressedIndicator`, `IsCondMutIndepGiven`, `IsOSDPRRRepeated`.

## Source correspondence

- `Model.tex`:
  - Definition 1: `IsExclusionFree`.
  - Definition 2: `Suppressed`, `osdprrPMF`, `osdprrDiscreteKernel`,
    `osdprrKernel`.
- `main.tex` (`\label{sec:main}`, lines 3–22, Eq.
  `\label{eq:composition}`, Corollary `\label{cor:composition}`):
  - Binary release indicator $M_i$ and sensitivity indicator $X_i$: `releaseIndicator`,
    `IsOSDPRRMechanism`, `IsOSDPRRMechanismWeak`, `allSuppressedIndicator`, `IsOSDPRRRepeated`,
    `osdprrPiRepeatedKernel`, `osdprrPiRepeatedMeasure`.

## Formalization Notes

None in this module. All results rely strictly on standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2112_09771

/-! ### Exclusion-attack freedom -/

section ExclusionFreedom

variable {Ω R Out : Type*} [MeasurableSpace Ω] [MeasurableSpace Out]

/-- A mechanism producing output `M` on a probability space `(Ω, μ)` satisfies
$\epsilon$-freedom from exclusion attacks for target record `r` and sensitivity policy
`P : R → Fin 2` (`0` = sensitive, `1` = non-sensitive) if for every sensitive value `x`
(`P x = 0`), every measurable output event `O ⊆ Set.range M`, and every value `y`,
$\mu[\mid M^{-1}(O)](r = x)\mu(r = y) \le e^\epsilon \mu[\mid M^{-1}(O)](r = y)\mu(r = x)$.
This cross-multiplied formulation avoids division-by-zero vacuity when a posterior or prior
denominator vanishes while agreeing with the likelihood-ratio bound whenever denominators are
positive. -/
def IsExclusionFree (μ : Measure Ω) (r : Ω → R) (M : Ω → Out) (P : R → Fin 2)
    (ε : ℝ) : Prop :=
  ∀ x : R, P x = 0 →
    ∀ O : Set Out, O ⊆ Set.range M → MeasurableSet O →
      ∀ y : R,
        (μ[|M ⁻¹' O]).real (r ⁻¹' {x}) * μ.real (r ⁻¹' {y}) ≤
          Real.exp ε * ((μ[|M ⁻¹' O]).real (r ⁻¹' {y}) * μ.real (r ⁻¹' {x}))

/-- Definitional unfolding of `IsExclusionFree`. -/
lemma isExclusionFree_def (μ : Measure Ω) (r : Ω → R) (M : Ω → Out) (P : R → Fin 2)
    (ε : ℝ) :
    IsExclusionFree μ r M P ε =
      (∀ x : R, P x = 0 →
        ∀ O : Set Out, O ⊆ Set.range M → MeasurableSet O →
          ∀ y : R,
            (μ[|M ⁻¹' O]).real (r ⁻¹' {x}) * μ.real (r ⁻¹' {y}) ≤
              Real.exp ε * ((μ[|M ⁻¹' O]).real (r ⁻¹' {y}) * μ.real (r ⁻¹' {x}))) := by
  rfl

/-- Characterization of `IsExclusionFree`. -/
@[grind =]
lemma isExclusionFree_iff (μ : Measure Ω) (r : Ω → R) (M : Ω → Out) (P : R → Fin 2)
    (ε : ℝ) :
    IsExclusionFree μ r M P ε ↔
      ∀ x : R, P x = 0 →
        ∀ O : Set Out, O ⊆ Set.range M → MeasurableSet O →
          ∀ y : R,
            (μ[|M ⁻¹' O]).real (r ⁻¹' {x}) * μ.real (r ⁻¹' {y}) ≤
              Real.exp ε * ((μ[|M ⁻¹' O]).real (r ⁻¹' {y}) * μ.real (r ⁻¹' {x})) := by
  rfl

/-- On a discrete outcome space with measurable singletons, `IsExclusionFree` quantifies over
every subset `O ⊆ Set.range M` without an explicit measurability hypothesis. -/
lemma isExclusionFree_iff_of_discrete [Countable Out] [MeasurableSingletonClass Out]
    (μ : Measure Ω) (r : Ω → R) (M : Ω → Out) (P : R → Fin 2) (ε : ℝ) :
    IsExclusionFree μ r M P ε ↔
      ∀ x : R, P x = 0 →
        ∀ O : Set Out, O ⊆ Set.range M →
          ∀ y : R,
            (μ[|M ⁻¹' O]).real (r ⁻¹' {x}) * μ.real (r ⁻¹' {y}) ≤
              Real.exp ε * ((μ[|M ⁻¹' O]).real (r ⁻¹' {y}) * μ.real (r ⁻¹' {x})) := by
  simp [isExclusionFree_iff, MeasurableSet.of_discrete]

/-- Whenever the prior and posterior weights of `r = y` are strictly positive, `IsExclusionFree`
yields the explicit posterior-to-prior ratio inequality of Eq. `\label{eq:exclusion}`. -/
lemma IsExclusionFree.div_le {μ : Measure Ω} {r : Ω → R} {M : Ω → Out} {P : R → Fin 2}
    {ε : ℝ} (h : IsExclusionFree μ r M P ε) {x y : R} (hx : P x = 0)
    {O : Set Out} (hO : O ⊆ Set.range M) (hmO : MeasurableSet O)
    (hy : 0 < μ.real (r ⁻¹' {y})) (hcy : 0 < (μ[|M ⁻¹' O]).real (r ⁻¹' {y})) :
    (μ[|M ⁻¹' O]).real (r ⁻¹' {x}) / (μ[|M ⁻¹' O]).real (r ⁻¹' {y}) ≤
      Real.exp ε * (μ.real (r ⁻¹' {x}) / μ.real (r ⁻¹' {y})) := by
  have hmul := h x hx O hO hmO y
  rw [div_le_iff₀ hcy]
  calc (μ[|M ⁻¹' O]).real (r ⁻¹' {x})
      = ((μ[|M ⁻¹' O]).real (r ⁻¹' {x}) * μ.real (r ⁻¹' {y})) / μ.real (r ⁻¹' {y}) := by
          field_simp
    _ ≤ (Real.exp ε * ((μ[|M ⁻¹' O]).real (r ⁻¹' {y}) * μ.real (r ⁻¹' {x}))) /
          μ.real (r ⁻¹' {y}) := div_le_div_of_nonneg_right hmul hy.le
    _ = Real.exp ε * (μ.real (r ⁻¹' {x}) / μ.real (r ⁻¹' {y})) *
          (μ[|M ⁻¹' O]).real (r ⁻¹' {y}) := by ring

/-- Equivalence between `IsExclusionFree` and the guarded likelihood-ratio form for finite
measures. -/
lemma isExclusionFree_iff_div (μ : Measure Ω) [IsFiniteMeasure μ] (r : Ω → R) (M : Ω → Out)
    (P : R → Fin 2) (ε : ℝ) :
    IsExclusionFree μ r M P ε ↔
      ∀ x : R, P x = 0 →
        ∀ O : Set Out, O ⊆ Set.range M → MeasurableSet O →
          ∀ y : R, μ (r ⁻¹' {y}) ≠ 0 → μ (M ⁻¹' O) ≠ 0 →
            ((μ[|M ⁻¹' O]).real (r ⁻¹' {y}) = 0 → (μ[|M ⁻¹' O]).real (r ⁻¹' {x}) = 0) ∧
            ((μ[|M ⁻¹' O]).real (r ⁻¹' {x}) / (μ[|M ⁻¹' O]).real (r ⁻¹' {y}) ≤
              Real.exp ε * (μ.real (r ⁻¹' {x}) / μ.real (r ⁻¹' {y}))) := by
  rw [isExclusionFree_iff]
  constructor
  · intro h x hx O hO hmO y hy hMO
    have hmul := h x hx O hO hmO y
    have hy_pos : 0 < μ.real (r ⁻¹' {y}) := ENNReal.toReal_pos hy (measure_ne_top μ _)
    refine ⟨fun hcy0 ↦ ?_, ?_⟩
    · rw [hcy0, zero_mul, mul_zero] at hmul
      exact le_antisymm (by nlinarith) measureReal_nonneg
    · by_cases hcy0 : (μ[|M ⁻¹' O]).real (r ⁻¹' {y}) = 0
      · rw [hcy0, div_zero]
        positivity [Real.exp_nonneg ε, measureReal_nonneg (μ := μ) (s := r ⁻¹' {x})]
      · have hcy_pos : 0 < (μ[|M ⁻¹' O]).real (r ⁻¹' {y}) :=
          lt_of_le_of_ne measureReal_nonneg (Ne.symm hcy0)
        exact IsExclusionFree.div_le h hx hO hmO hy_pos hcy_pos
  · intro h x hx O hO hmO y
    by_cases hy0 : μ (r ⁻¹' {y}) = 0
    · have hcy0 : μ[|M ⁻¹' O] (r ⁻¹' {y}) = 0 := cond_absolutelyContinuous hy0
      simp [Measure.real, hy0, hcy0]
    by_cases hMO0 : μ (M ⁻¹' O) = 0
    · have hcond0 : μ[|M ⁻¹' O] = 0 := by simp [ProbabilityTheory.cond, hMO0]
      simp only [hcond0, Measure.real, FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero,
        zero_mul]
      positivity [Real.exp_nonneg ε, measureReal_nonneg (μ := μ) (s := r ⁻¹' {y})]
    · obtain ⟨hzero, hdiv⟩ := h x hx O hO hmO y hy0 hMO0
      have hy_pos : 0 < μ.real (r ⁻¹' {y}) := ENNReal.toReal_pos hy0 (measure_ne_top μ _)
      by_cases hcy0 : (μ[|M ⁻¹' O]).real (r ⁻¹' {y}) = 0
      · simp [hzero hcy0, hcy0]
      · have hcy_pos : 0 < (μ[|M ⁻¹' O]).real (r ⁻¹' {y}) :=
          lt_of_le_of_ne measureReal_nonneg (Ne.symm hcy0)
        rw [div_le_iff₀ hcy_pos] at hdiv
        calc (μ[|M ⁻¹' O]).real (r ⁻¹' {x}) * μ.real (r ⁻¹' {y})
            ≤ (Real.exp ε * (μ.real (r ⁻¹' {x}) / μ.real (r ⁻¹' {y})) *
                (μ[|M ⁻¹' O]).real (r ⁻¹' {y})) * μ.real (r ⁻¹' {y}) :=
              mul_le_mul_of_nonneg_right hdiv hy_pos.le
          _ = Real.exp ε * ((μ[|M ⁻¹' O]).real (r ⁻¹' {y}) * μ.real (r ⁻¹' {x})) := by
              field_simp

/-- Monotonicity of `IsExclusionFree` in the privacy parameter $\epsilon$. -/
lemma IsExclusionFree.mono {μ : Measure Ω} {r : Ω → R} {M : Ω → Out} {P : R → Fin 2}
    {ε₁ ε₂ : ℝ} (h : IsExclusionFree μ r M P ε₁) (hε : ε₁ ≤ ε₂) :
    IsExclusionFree μ r M P ε₂ := by
  intro x hx O hO hmO y
  refine (h x hx O hO hmO y).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hε)
    (mul_nonneg measureReal_nonneg measureReal_nonneg)

end ExclusionFreedom

/-! ### OSDPRR mechanism -/

section OSDPRRMechanism

/-- Response type `Suppressed R := R ⊕ Unit` of a single-record OSDP mechanism: either
`released r = Sum.inl r` (the true record is released) or `suppressed = Sum.inr ()` (the
record is suppressed). -/
abbrev Suppressed (R : Type*) : Type _ := R ⊕ Unit

/-- Released outcome `released r` carrying record value `r : R`. -/
abbrev released {R : Type*} (r : R) : Suppressed R := Sum.inl r

/-- Suppressed (withheld) outcome `suppressed`. -/
abbrev suppressed {R : Type*} : Suppressed R := Sum.inr ()

/-- `{suppressed}` is measurable in `Suppressed R` for any measurable space `R`. -/
lemma measurableSet_singleton_suppressed (R : Type*) [MeasurableSpace R] :
    MeasurableSet ({suppressed} : Set (Suppressed R)) := by
  have heq : ({suppressed} : Set (Suppressed R)) = Sum.inr '' ({()} : Set Unit) := by
    ext (r | ⟨⟩) <;> simp [suppressed]
  rw [heq]
  exact (measurableSet_singleton ()).inr_image

/-- `{released r}` is measurable in `Suppressed R` when `{r}` is measurable in `R`. -/
lemma measurableSet_singleton_released {R : Type*} [MeasurableSpace R] [MeasurableSingletonClass R]
    (r : R) : MeasurableSet ({released r} : Set (Suppressed R)) := by
  have heq : ({released r} : Set (Suppressed R)) = Sum.inl '' ({r} : Set R) := by
    ext (z | ⟨⟩) <;> simp [released]
  rw [heq]
  exact (measurableSet_singleton r).inl_image

private instance instMeasurableSingletonClassSuppressed {R : Type*} [MeasurableSpace R]
    [MeasurableSingletonClass R] : MeasurableSingletonClass (Suppressed R) where
  measurableSet_singleton
    | Sum.inl r => measurableSet_singleton_released r
    | Sum.inr () => measurableSet_singleton_suppressed R

/-- Non-release (suppression) probability $\min(1, e^{-\epsilon}) \in \mathbb{R}_{\ge 0}$ for
a non-sensitive record under OSDPRR, agreeing with $e^{-\epsilon}$ whenever $\epsilon \ge 0$. -/
noncomputable def suppressionProb (ε : ℝ) : NNReal :=
  ⟨min 1 (Real.exp (-ε)), le_min zero_le_one (Real.exp_nonneg _)⟩

/-- Unfolding formula for `suppressionProb`. -/
lemma suppressionProb_def (ε : ℝ) :
    (suppressionProb ε : ℝ) = min 1 (Real.exp (-ε)) := by
  rfl

/-- `suppressionProb ε` is always at most `1`. -/
@[simp]
lemma suppressionProb_le_one (ε : ℝ) : suppressionProb ε ≤ 1 :=
  min_le_left 1 (Real.exp (-ε))

/-- For $\epsilon \ge 0$, `(suppressionProb ε : ℝ) = Real.exp (-ε)`. -/
@[simp]
lemma suppressionProb_coe_of_nonneg {ε : ℝ} (hε : 0 ≤ ε) :
    (suppressionProb ε : ℝ) = Real.exp (-ε) :=
  min_eq_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε))

private noncomputable def osdprrBoolPMF (ε : ℝ) : PMF Bool :=
  PMF.ofFintype
    (fun b : Bool ↦ if b then (suppressionProb ε : ℝ≥0∞) else 1 - suppressionProb ε) (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.coe_one, ← ENNReal.coe_sub, ← ENNReal.coe_add,
        add_tsub_cancel_of_le (suppressionProb_le_one ε), ENNReal.coe_one])

private lemma osdprrBoolPMF_apply (ε : ℝ) (b : Bool) :
    osdprrBoolPMF ε b = if b then (suppressionProb ε : ℝ≥0∞) else 1 - suppressionProb ε := by
  simp [osdprrBoolPMF]

/-- One-Sided Differential Privacy Randomized Response (OSDPRR) as a probability mass function on
`Suppressed R`: if `P r = 0` (sensitive), it always outputs `suppressed`; if `P r = 1`
(non-sensitive), it suppresses (`suppressed`) with probability `suppressionProb ε = min 1 (e^{-ε})`
and releases `released r` with probability `1 - suppressionProb ε` (so for $\epsilon \ge 0$, it
releases `released r` with probability $1 - e^{-\epsilon}$ and suppresses with probability
$e^{-\epsilon}$). -/
noncomputable def osdprrPMF {R : Type*} (P : R → Fin 2) (ε : ℝ) (r : R) :
    PMF (Suppressed R) :=
  if P r = 0 then PMF.pure suppressed
  else (osdprrBoolPMF ε).map fun b ↦ if b then suppressed else released r

/-- When `P r = 0` (sensitive), `osdprrPMF` suppresses the record with probability `1`. -/
@[simp, grind =]
lemma osdprrPMF_apply_suppressed_of_zero {R : Type*} {P : R → Fin 2} (ε : ℝ) {r : R}
    (hr : P r = 0) : osdprrPMF P ε r suppressed = 1 := by
  simp [osdprrPMF, hr]

/-- When `P r = 0` (sensitive), `osdprrPMF` releases `released z` with probability `0`. -/
@[simp, grind =]
lemma osdprrPMF_apply_released_of_zero {R : Type*} {P : R → Fin 2} (ε : ℝ) {r : R}
    (hr : P r = 0) (z : R) : osdprrPMF P ε r (released z) = 0 := by
  simp [osdprrPMF, hr]

/-- For $\epsilon \ge 0$ and `P r = 1` (non-sensitive), `osdprrPMF` suppresses with probability
$e^{-\epsilon}$. -/
@[simp, grind =]
lemma osdprrPMF_apply_suppressed_of_one {R : Type*} {P : R → Fin 2} {ε : ℝ} (hε : 0 ≤ ε)
    {r : R} (hr : P r = 1) :
    osdprrPMF P ε r suppressed = ENNReal.ofReal (Real.exp (-ε)) := by
  have hne : P r ≠ 0 := by simp [hr]
  have hsr : (suppressed : Suppressed R) ≠ released r := by simp [suppressed, released]
  rw [osdprrPMF, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), PMF.map_apply, tsum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, hsr, osdprrBoolPMF_apply, zero_add]
  rw [← ENNReal.ofReal_coe_nnreal, suppressionProb_coe_of_nonneg hε]

/-- For $\epsilon \ge 0$ and `P r = 1` (non-sensitive), `osdprrPMF` releases `released r` with
probability $1 - e^{-\epsilon}$. -/
@[simp, grind =]
lemma osdprrPMF_apply_released_self_of_one {R : Type*} {P : R → Fin 2} {ε : ℝ} (hε : 0 ≤ ε)
    {r : R} (hr : P r = 1) :
    osdprrPMF P ε r (released r) = ENNReal.ofReal (1 - Real.exp (-ε)) := by
  have hne : P r ≠ 0 := by simp [hr]
  have hrs : (released r : Suppressed R) ≠ suppressed := by simp [released, suppressed]
  rw [osdprrPMF, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), PMF.map_apply, tsum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, hrs, osdprrBoolPMF_apply, add_zero]
  rw [ENNReal.ofReal_sub _ (Real.exp_nonneg _), ENNReal.ofReal_one,
    ← ENNReal.ofReal_coe_nnreal, suppressionProb_coe_of_nonneg hε]

/-- For `z ≠ r`, `osdprrPMF` assigns probability `0` to `released z`. -/
@[simp, grind =]
lemma osdprrPMF_apply_released_of_ne {R : Type*} (P : R → Fin 2) (ε : ℝ) {r z : R}
    (hz : z ≠ r) : osdprrPMF P ε r (released z) = 0 := by
  by_cases hr : P r = 0
  · simp [hr]
  · rw [osdprrPMF, ite_eq_right_iff.mpr (fun h ↦ absurd h hr), PMF.map_apply, tsum_bool]
    have h1 : (released z : Suppressed R) ≠ suppressed := by simp [released, suppressed]
    have h2 : (released z : Suppressed R) ≠ released r := by simp [released, hz]
    simp [h1, h2]

/-- Real-valued discrete Markov kernel representation of OSDPRR, connecting directly to
`InformationTheory.IsDiscreteMarkovKernel`. -/
noncomputable def osdprrDiscreteKernel {R : Type*} (P : R → Fin 2) (ε : ℝ) (r : R)
    (y : Suppressed R) : ℝ :=
  (osdprrPMF P ε r y).toReal

/-- Unfolding formula for `osdprrDiscreteKernel`. -/
lemma osdprrDiscreteKernel_def {R : Type*} (P : R → Fin 2) (ε : ℝ) (r : R)
    (y : Suppressed R) :
    osdprrDiscreteKernel P ε r y = (osdprrPMF P ε r y).toReal := by
  rfl

/-- On any finite record space `R`, `osdprrDiscreteKernel P ε` is a discrete Markov kernel
(`InformationTheory.IsDiscreteMarkovKernel`). -/
theorem isDiscreteMarkovKernel_osdprrDiscreteKernel {R : Type*} [Fintype R]
    (P : R → Fin 2) (ε : ℝ) :
    InformationTheory.IsDiscreteMarkovKernel (osdprrDiscreteKernel P ε) := by
  rw [InformationTheory.isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun r ↦ ?_⟩
  have hsum := (osdprrPMF P ε r).tsum_coe
  rw [tsum_fintype] at hsum
  simp_rw [osdprrDiscreteKernel_def]
  rw [← ENNReal.toReal_sum (fun y _ ↦ (osdprrPMF P ε r).apply_ne_top y), hsum, ENNReal.toReal_one]

/-- Measurable Markov kernel `ProbabilityTheory.Kernel R (Suppressed R)` induced by OSDPRR for
any measurable policy `P : R → Fin 2`. -/
noncomputable def osdprrKernel {R : Type*} [MeasurableSpace R] (P : R → Fin 2)
    (hP : Measurable P) (ε : ℝ) : ProbabilityTheory.Kernel R (Suppressed R) where
  toFun r := (osdprrPMF P ε r).toMeasure
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun r ↦ (osdprrPMF P ε r).toMeasure s) = fun r ↦
        if P r = 0 then s.indicator 1 suppressed
        else (suppressionProb ε : ℝ≥0∞) * s.indicator 1 suppressed +
          (1 - suppressionProb ε : ℝ≥0∞) * s.indicator 1 (released r) := by
      ext r
      by_cases hr : P r = 0
      · rw [osdprrPMF, ite_eq_left_iff.mpr (fun h ↦ absurd hr h), PMF.toMeasure_pure,
          Measure.dirac_apply' _ hs, Set.indicator_apply]
        simp [hr]
      · have hm :
            Measurable (fun b : Bool ↦ if b then (suppressed : Suppressed R) else released r) :=
          Measurable.of_discrete
        rw [osdprrPMF, ite_eq_right_iff.mpr (fun h ↦ absurd h hr),
          ← PMF.toMeasure_map (f := fun b : Bool ↦ if b then suppressed else released r)
            (osdprrBoolPMF ε) hm,
          Measure.map_apply hm hs, PMF.toMeasure_apply_fintype, Fintype.sum_bool]
        simp [osdprrBoolPMF_apply, Set.indicator_apply, mul_comm, hr]
    rw [heq]
    exact Measurable.ite (hP (measurableSet_singleton 0)) measurable_const
      (Measurable.add measurable_const
        (Measurable.const_mul ((measurable_const.indicator hs).comp measurable_inl) _))

/-- Unfolding formula for `osdprrKernel`. -/
lemma osdprrKernel_apply {R : Type*} [MeasurableSpace R] (P : R → Fin 2)
    (hP : Measurable P) (ε : ℝ) (r : R) :
    osdprrKernel P hP ε r = (osdprrPMF P ε r).toMeasure := by
  rfl

/-- `osdprrKernel` is a Markov kernel (`ProbabilityTheory.IsMarkovKernel`). -/
instance isMarkovKernel_osdprrKernel {R : Type*} [MeasurableSpace R] (P : R → Fin 2)
    (hP : Measurable P) (ε : ℝ) :
    ProbabilityTheory.IsMarkovKernel (osdprrKernel P hP ε) :=
  ⟨fun r ↦ PMF.toMeasure.isProbabilityMeasure (osdprrPMF P ε r)⟩

/-- Pointwise likelihood-ratio bound for `osdprrKernel`: for $\epsilon \ge 0$, `P x = 0`, any
`y : R`, and any subset `A : Set (Suppressed R)`, `(osdprrKernel P hP ε x) A ≤ e^\epsilon *
(osdprrKernel P hP ε y) A`. -/
lemma osdprrKernel_apply_le_exp_mul {R : Type*} [MeasurableSpace R] (P : R → Fin 2)
    (hP : Measurable P) {ε : ℝ} (hε : 0 ≤ ε) {x : R} (hx : P x = 0) (y : R)
    (A : Set (Suppressed R)) :
    (osdprrKernel P hP ε x) A ≤ ENNReal.ofReal (Real.exp ε) * (osdprrKernel P hP ε y) A := by
  rw [osdprrKernel_apply, osdprrPMF, ite_eq_left_iff.mpr (fun h ↦ absurd hx h), PMF.toMeasure_pure]
  by_cases hsup : suppressed ∈ A
  · rw [Measure.dirac_apply_of_mem hsup]
    have hle : ENNReal.ofReal (Real.exp (-ε)) ≤ (osdprrKernel P hP ε y) A := by
      refine le_trans ?_ (measure_mono (Set.singleton_subset_iff.mpr hsup))
      rw [osdprrKernel_apply, (osdprrPMF P ε y).toMeasure_apply_singleton suppressed
        (measurableSet_singleton_suppressed R)]
      have hy : P y = 0 ∨ P y = 1 := by omega
      rcases hy with hy0 | hy1
      · rw [osdprrPMF_apply_suppressed_of_zero ε hy0]
        exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε))
      · rw [osdprrPMF_apply_suppressed_of_one hε hy1]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (Real.exp (-ε)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg ε), ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (Real.exp ε) * (osdprrKernel P hP ε y) A := mul_le_mul_right hle _
  · have hzero : Measure.dirac (suppressed : Suppressed R) A = 0 := by
      refine le_antisymm ((measure_mono (Set.subset_compl_singleton_iff.mpr hsup)).trans ?_)
        bot_le
      rw [Measure.dirac_apply' _ (measurableSet_singleton_suppressed R).compl]
      simp
    rw [hzero]
    exact bot_le

/-- Canonical joint probability measure on `R × Suppressed R` for a single record drawn from `μ`
and released through OSDPRR with policy `P` and parameter `ε`. -/
noncomputable def osdprrSingleMeasure {R : Type*} [MeasurableSpace R] (μ : Measure R)
    (P : R → Fin 2) (hP : Measurable P) (ε : ℝ) : Measure (R × Suppressed R) :=
  μ.compProd (osdprrKernel P hP ε)

/-- Unfolding formula for `osdprrSingleMeasure`. -/
lemma osdprrSingleMeasure_def {R : Type*} [MeasurableSpace R] (μ : Measure R) (P : R → Fin 2)
    (hP : Measurable P) (ε : ℝ) :
    osdprrSingleMeasure μ P hP ε = μ.compProd (osdprrKernel P hP ε) := by
  rfl

/-- `osdprrSingleMeasure` is a probability measure whenever `μ` is a probability measure. -/
instance isProbabilityMeasure_osdprrSingleMeasure {R : Type*} [MeasurableSpace R]
    (μ : Measure R) [IsProbabilityMeasure μ] (P : R → Fin 2) (hP : Measurable P) (ε : ℝ) :
    IsProbabilityMeasure (osdprrSingleMeasure μ P hP ε) := by
  rw [osdprrSingleMeasure_def]
  infer_instance

/-- Product Markov kernel applying OSDPRR independently across each attribute `i : ι`. -/
noncomputable def osdprrPiKernel {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ i, MeasurableSpace (R i)] (P : ∀ i, R i → Fin 2) (hP : ∀ i, Measurable (P i))
    (ε : ι → ℝ) :
    ProbabilityTheory.Kernel (∀ i, R i) (∀ i, Suppressed (R i)) where
  toFun r := Measure.pi fun i ↦ osdprrKernel (P i) (hP i) (ε i) (r i)
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [Set.mem_univ_pi] at hs
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod Finset.univ fun i _ ↦
      ((osdprrKernel (P i) (hP i) (ε i)).measurable_coe (hs i)).comp (measurable_pi_apply i)

/-- Unfolding formula for `osdprrPiKernel`. -/
lemma osdprrPiKernel_apply {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ i, MeasurableSpace (R i)] (P : ∀ i, R i → Fin 2) (hP : ∀ i, Measurable (P i))
    (ε : ι → ℝ) (r : ∀ i, R i) :
    osdprrPiKernel P hP ε r = Measure.pi fun i ↦ osdprrKernel (P i) (hP i) (ε i) (r i) := by
  rfl

/-- `osdprrPiKernel` is a Markov kernel (`ProbabilityTheory.IsMarkovKernel`). -/
instance isMarkovKernel_osdprrPiKernel {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ i, MeasurableSpace (R i)] (P : ∀ i, R i → Fin 2) (hP : ∀ i, Measurable (P i))
    (ε : ι → ℝ) :
    ProbabilityTheory.IsMarkovKernel (osdprrPiKernel P hP ε) :=
  ⟨fun r ↦ by
    rw [osdprrPiKernel_apply]
    exact Measure.pi.instIsProbabilityMeasure fun i ↦ osdprrKernel (P i) (hP i) (ε i) (r i)⟩

/-- Canonical joint probability measure on `(∀ i, R i) × (∀ i, Suppressed (R i))` for a database
of attributes drawn from `μ` and released independently via OSDPRR. -/
noncomputable def osdprrPiMeasure {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ i, MeasurableSpace (R i)] (μ : Measure (∀ i, R i))
    (P : ∀ i, R i → Fin 2) (hP : ∀ i, Measurable (P i)) (ε : ι → ℝ) :
    Measure ((∀ i, R i) × (∀ i, Suppressed (R i))) :=
  μ.compProd (osdprrPiKernel P hP ε)

/-- Unfolding formula for `osdprrPiMeasure`. -/
lemma osdprrPiMeasure_def {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ i, MeasurableSpace (R i)] (μ : Measure (∀ i, R i))
    (P : ∀ i, R i → Fin 2) (hP : ∀ i, Measurable (P i)) (ε : ι → ℝ) :
    osdprrPiMeasure μ P hP ε = μ.compProd (osdprrPiKernel P hP ε) := by
  rfl

/-- `osdprrPiMeasure` is a probability measure whenever `μ` is a probability measure. -/
instance isProbabilityMeasure_osdprrPiMeasure {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ i, MeasurableSpace (R i)] (μ : Measure (∀ i, R i))
    [IsProbabilityMeasure μ]
    (P : ∀ i, R i → Fin 2) (hP : ∀ i, Measurable (P i)) (ε : ι → ℝ) :
    IsProbabilityMeasure (osdprrPiMeasure μ P hP ε) := by
  rw [osdprrPiMeasure_def]
  infer_instance

/-- Repeated `n`-query Markov kernel applying `n` independent OSDPRR queries on a record. -/
noncomputable def osdprrRepeatedKernel {R : Type*} [MeasurableSpace R] (P : R → Fin 2)
    (hP : Measurable P) (ε : ℝ) (n : ℕ) :
    ProbabilityTheory.Kernel R (Fin n → Suppressed R) where
  toFun r := Measure.pi fun _ : Fin n ↦ osdprrKernel P hP ε r
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [Set.mem_univ_pi] at hs
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod Finset.univ fun k _ ↦
      (osdprrKernel P hP ε).measurable_coe (hs k)

/-- Unfolding formula for `osdprrRepeatedKernel`. -/
lemma osdprrRepeatedKernel_apply {R : Type*} [MeasurableSpace R] (P : R → Fin 2)
    (hP : Measurable P) (ε : ℝ) (n : ℕ) (r : R) :
    osdprrRepeatedKernel P hP ε n r = Measure.pi fun _ : Fin n ↦ osdprrKernel P hP ε r := by
  rfl

/-- `osdprrRepeatedKernel` is a Markov kernel. -/
instance isMarkovKernel_osdprrRepeatedKernel {R : Type*} [MeasurableSpace R] (P : R → Fin 2)
    (hP : Measurable P) (ε : ℝ) (n : ℕ) :
    ProbabilityTheory.IsMarkovKernel (osdprrRepeatedKernel P hP ε n) :=
  ⟨fun r ↦ by
    rw [osdprrRepeatedKernel_apply]
    exact Measure.pi.instIsProbabilityMeasure fun _ ↦ osdprrKernel P hP ε r⟩

/-- Canonical joint probability measure on `R × (Fin n → Suppressed R)` for `n` independent
consecutive OSDPRR queries on a single attribute. -/
noncomputable def osdprrRepeatedMeasure {R : Type*} [MeasurableSpace R] (μ : Measure R)
    (P : R → Fin 2) (hP : Measurable P) (ε : ℝ) (n : ℕ) :
    Measure (R × (Fin n → Suppressed R)) :=
  μ.compProd (osdprrRepeatedKernel P hP ε n)

/-- Unfolding formula for `osdprrRepeatedMeasure`. -/
lemma osdprrRepeatedMeasure_def {R : Type*} [MeasurableSpace R] (μ : Measure R) (P : R → Fin 2)
    (hP : Measurable P) (ε : ℝ) (n : ℕ) :
    osdprrRepeatedMeasure μ P hP ε n = μ.compProd (osdprrRepeatedKernel P hP ε n) := by
  rfl

/-- `osdprrRepeatedMeasure` is a probability measure whenever `μ` is a probability measure. -/
instance isProbabilityMeasure_osdprrRepeatedMeasure {R : Type*} [MeasurableSpace R]
    (μ : Measure R) [IsProbabilityMeasure μ] (P : R → Fin 2) (hP : Measurable P)
    (ε : ℝ) (n : ℕ) :
    IsProbabilityMeasure (osdprrRepeatedMeasure μ P hP ε n) := by
  rw [osdprrRepeatedMeasure_def]
  infer_instance

/-- Multi-attribute repeated `n`-query Markov kernel applying `n` independent consecutive OSDPRR
queries to attribute `i` of a database tuple `r : ∀ k, R k` (Corollary 1). -/
noncomputable def osdprrPiRepeatedKernel {ι : Type*} {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k))
    (i : ι) (εᵢ : ℝ) (n : ℕ) :
    ProbabilityTheory.Kernel (∀ k, R k) (Fin n → Suppressed (R i)) :=
  (osdprrRepeatedKernel (P i) (hP i) εᵢ n).comap (fun r ↦ r i) (measurable_pi_apply i)

/-- Unfolding formula for `osdprrPiRepeatedKernel`. -/
lemma osdprrPiRepeatedKernel_apply {ι : Type*} {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k))
    (i : ι) (εᵢ : ℝ) (n : ℕ) (r : ∀ k, R k) :
    osdprrPiRepeatedKernel P hP i εᵢ n r = osdprrRepeatedKernel (P i) (hP i) εᵢ n (r i) := by
  rfl

/-- `osdprrPiRepeatedKernel` is a Markov kernel. -/
instance isMarkovKernel_osdprrPiRepeatedKernel {ι : Type*} {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k))
    (i : ι) (εᵢ : ℝ) (n : ℕ) :
    ProbabilityTheory.IsMarkovKernel (osdprrPiRepeatedKernel P hP i εᵢ n) := by
  dsimp [osdprrPiRepeatedKernel]
  infer_instance

/-- Canonical joint probability measure on `(∀ k, R k) × (Fin n → Suppressed (R i))` for a
multi-attribute database drawn from `μ` with `n` independent consecutive OSDPRR queries on
attribute `i`. -/
noncomputable def osdprrPiRepeatedMeasure {ι : Type*} {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k))
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) (i : ι) (εᵢ : ℝ) (n : ℕ) :
    Measure ((∀ k, R k) × (Fin n → Suppressed (R i))) :=
  μ.compProd (osdprrPiRepeatedKernel P hP i εᵢ n)

/-- Unfolding formula for `osdprrPiRepeatedMeasure`. -/
lemma osdprrPiRepeatedMeasure_def {ι : Type*} {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k))
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) (i : ι) (εᵢ : ℝ) (n : ℕ) :
    osdprrPiRepeatedMeasure μ P hP i εᵢ n =
      μ.compProd (osdprrPiRepeatedKernel P hP i εᵢ n) := by
  rfl

/-- `osdprrPiRepeatedMeasure` is a probability measure whenever `μ` is a probability measure. -/
instance isProbabilityMeasure_osdprrPiRepeatedMeasure {ι : Type*} {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k)) [IsProbabilityMeasure μ]
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) (i : ι) (εᵢ : ℝ) (n : ℕ) :
    IsProbabilityMeasure (osdprrPiRepeatedMeasure μ P hP i εᵢ n) := by
  rw [osdprrPiRepeatedMeasure_def]
  infer_instance

end OSDPRRMechanism

/-! ### Binary sensitivity/release indicators and multi-query predicates (`main.tex`) -/

section BinaryIndicators

/-- Binary release indicator $M_i \in \{0, 1\}$ (`main.tex` lines 4–11): `0` if suppressed,
`1` if released. -/
def releaseIndicator {R : Type*} : Suppressed R → Fin 2
  | Sum.inl _ => 1
  | Sum.inr _ => 0

/-- `releaseIndicator` maps `suppressed` to `0`. -/
@[simp]
lemma releaseIndicator_suppressed {R : Type*} :
    releaseIndicator (suppressed : Suppressed R) = 0 := by
  rfl

/-- `releaseIndicator` maps `released r` to `1`. -/
@[simp]
lemma releaseIndicator_released {R : Type*} (r : R) :
    releaseIndicator (released r) = 1 := by
  rfl

/-- `releaseIndicator` equals `0` iff the outcome is `suppressed`. -/
@[simp]
lemma releaseIndicator_eq_zero_iff {R : Type*} (o : Suppressed R) :
    releaseIndicator o = 0 ↔ o = suppressed := by
  rcases o with r | ⟨⟩ <;> simp [releaseIndicator, suppressed]

/-- `releaseIndicator` is measurable on any measurable space `R`. -/
@[fun_prop]
lemma measurable_releaseIndicator {R : Type*} [MeasurableSpace R] :
    Measurable (releaseIndicator : Suppressed R → Fin 2) := by
  classical
  intro s _
  rw [show (releaseIndicator : Suppressed R → Fin 2) ⁻¹' s =
      (if (1 : Fin 2) ∈ s then Sum.inl '' Set.univ else ∅) ∪
      (if (0 : Fin 2) ∈ s then Sum.inr '' Set.univ else ∅) by
    ext (r | ⟨⟩) <;> simp [releaseIndicator]]
  refine MeasurableSet.union ?_ ?_ <;> split_ifs
  · exact MeasurableSet.univ.inl_image
  · exact MeasurableSet.empty
  · exact MeasurableSet.univ.inr_image
  · exact MeasurableSet.empty

/-- Binary indicator `allSuppressedIndicator Mseq` for $\mathcal{M}_i^n = 0$: equals `0` iff all
`n` query indicators `Mseq k` equal `0`, and `1` otherwise. -/
def allSuppressedIndicator {n : ℕ} (Mseq : Fin n → Fin 2) : Fin 2 :=
  if ∀ k : Fin n, Mseq k = 0 then 0 else 1

/-- `allSuppressedIndicator Mseq = 0` iff every coordinate equals `0`. -/
@[simp]
lemma allSuppressedIndicator_eq_zero_iff {n : ℕ} (Mseq : Fin n → Fin 2) :
    allSuppressedIndicator Mseq = 0 ↔ ∀ k : Fin n, Mseq k = 0 := by
  dsimp [allSuppressedIndicator]
  split_ifs with h <;> simp [h]

/-- `allSuppressedIndicator` is measurable on `Fin n → Fin 2`. -/
@[fun_prop]
lemma measurable_allSuppressedIndicator (n : ℕ) :
    Measurable (allSuppressedIndicator : (Fin n → Fin 2) → Fin 2) :=
  Measurable.of_discrete

/-- Weak OSDPRR mechanism predicate allowing $\epsilon \ge 0$ (used for the $\epsilon = 0$
boundary case in `main.tex` line 97): `X` is the binary sensitivity indicator (`0` = sensitive,
`1` = non-sensitive) and `M` is the binary release indicator (`0` = suppressed, `1` = released). -/
def IsOSDPRRMechanismWeak {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X M : Ω → Fin 2) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ Measurable X ∧ Measurable M ∧
    μ (X ⁻¹' {0} ∩ M ⁻¹' {0}) = μ (X ⁻¹' {0}) ∧
    μ (X ⁻¹' {1} ∩ M ⁻¹' {0}) = ENNReal.ofReal (Real.exp (-ε)) * μ (X ⁻¹' {1})

/-- Definitional unfolding of `IsOSDPRRMechanismWeak`. -/
lemma isOSDPRRMechanismWeak_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X M : Ω → Fin 2) (ε : ℝ) :
    IsOSDPRRMechanismWeak μ X M ε =
      (0 ≤ ε ∧ Measurable X ∧ Measurable M ∧
        μ (X ⁻¹' {0} ∩ M ⁻¹' {0}) = μ (X ⁻¹' {0}) ∧
        μ (X ⁻¹' {1} ∩ M ⁻¹' {0}) = ENNReal.ofReal (Real.exp (-ε)) * μ (X ⁻¹' {1})) := by
  rfl

/-- OSDPRR mechanism predicate (`\label{def:osdprr}`, `main.tex` lines 3–22): requires
$\epsilon > 0$, measurability of `X` and `M`, suppression probability `1` when $X = 0$, and
suppression probability $e^{-\epsilon}$ when $X = 1$. -/
def IsOSDPRRMechanism {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X M : Ω → Fin 2) (ε : ℝ) : Prop :=
  0 < ε ∧ Measurable X ∧ Measurable M ∧
    μ (X ⁻¹' {0} ∩ M ⁻¹' {0}) = μ (X ⁻¹' {0}) ∧
    μ (X ⁻¹' {1} ∩ M ⁻¹' {0}) = ENNReal.ofReal (Real.exp (-ε)) * μ (X ⁻¹' {1})

/-- Definitional unfolding of `IsOSDPRRMechanism`. -/
lemma isOSDPRRMechanism_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X M : Ω → Fin 2) (ε : ℝ) :
    IsOSDPRRMechanism μ X M ε =
      (0 < ε ∧ Measurable X ∧ Measurable M ∧
        μ (X ⁻¹' {0} ∩ M ⁻¹' {0}) = μ (X ⁻¹' {0}) ∧
        μ (X ⁻¹' {1} ∩ M ⁻¹' {0}) = ENNReal.ofReal (Real.exp (-ε)) * μ (X ⁻¹' {1})) := by
  rfl

/-- Characterization of `IsOSDPRRMechanism`. -/
@[grind =]
lemma isOSDPRRMechanism_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X M : Ω → Fin 2) (ε : ℝ) :
    IsOSDPRRMechanism μ X M ε ↔
      0 < ε ∧ Measurable X ∧ Measurable M ∧
        μ (X ⁻¹' {0} ∩ M ⁻¹' {0}) = μ (X ⁻¹' {0}) ∧
        μ (X ⁻¹' {1} ∩ M ⁻¹' {0}) = ENNReal.ofReal (Real.exp (-ε)) * μ (X ⁻¹' {1}) := by
  rfl

/-- Every `IsOSDPRRMechanism` satisfies `IsOSDPRRMechanismWeak`. -/
lemma IsOSDPRRMechanism.weak {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X M : Ω → Fin 2} {ε : ℝ} (h : IsOSDPRRMechanism μ X M ε) :
    IsOSDPRRMechanismWeak μ X M ε :=
  ⟨h.1.le, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Conditional mutual independence of a finite family of random variables `Mseq : Ω → Fin n → α`
given `C : Ω → γ` under `μ`. -/
def IsCondMutIndepGiven {Ω α γ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (Mseq : Ω → Fin n → α) (C : Ω → γ) : Prop :=
  ∀ (c : γ) (m : Fin n → α), μ (C ⁻¹' {c}) ≠ 0 →
    μ[|C ⁻¹' {c}] (⋂ k : Fin n, (fun ω ↦ Mseq ω k) ⁻¹' {m k}) =
      ∏ k : Fin n, μ[|C ⁻¹' {c}] ((fun ω ↦ Mseq ω k) ⁻¹' {m k})

/-- Definitional unfolding of `IsCondMutIndepGiven`. -/
lemma isCondMutIndepGiven_def {Ω α γ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (Mseq : Ω → Fin n → α) (C : Ω → γ) :
    IsCondMutIndepGiven μ Mseq C =
      (∀ (c : γ) (m : Fin n → α), μ (C ⁻¹' {c}) ≠ 0 →
        μ[|C ⁻¹' {c}] (⋂ k : Fin n, (fun ω ↦ Mseq ω k) ⁻¹' {m k}) =
          ∏ k : Fin n, μ[|C ⁻¹' {c}] ((fun ω ↦ Mseq ω k) ⁻¹' {m k})) := by
  rfl

/-- Predicate modeling `n` conditionally independent consecutive OSDPRR($\epsilon$) queries
`Mseq : Ω → Fin n → Fin 2` on sensitivity variable `X : Ω → Fin 2` (`main.tex` Eq.
`\label{eq:composition}` and Corollary `\label{cor:composition}`). -/
def IsOSDPRRRepeated {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (X : Ω → Fin 2) (Mseq : Ω → Fin n → Fin 2) (ε : ℝ) : Prop :=
  0 < ε ∧ Measurable X ∧ (∀ k : Fin n, IsOSDPRRMechanism μ X (fun ω ↦ Mseq ω k) ε) ∧
    IsCondMutIndepGiven μ Mseq X

/-- Definitional unfolding of `IsOSDPRRRepeated`. -/
lemma isOSDPRRRepeated_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (X : Ω → Fin 2) (Mseq : Ω → Fin n → Fin 2) (ε : ℝ) :
    IsOSDPRRRepeated μ X Mseq ε =
      (0 < ε ∧ Measurable X ∧ (∀ k : Fin n, IsOSDPRRMechanism μ X (fun ω ↦ Mseq ω k) ε) ∧
        IsCondMutIndepGiven μ Mseq X) := by
  rfl

section OSDPRRWeakAPI

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X M : Ω → Fin 2} {ε : ℝ}

lemma IsOSDPRRMechanismWeak.eps_nonneg (h : IsOSDPRRMechanismWeak μ X M ε) : 0 ≤ ε := h.1
lemma IsOSDPRRMechanismWeak.measurable_X (h : IsOSDPRRMechanismWeak μ X M ε) : Measurable X := h.2.1

lemma IsOSDPRRMechanismWeak.measurable_M (h : IsOSDPRRMechanismWeak μ X M ε) :
    Measurable M := h.2.2.1

lemma IsOSDPRRMechanismWeak.measure_zero_zero (h : IsOSDPRRMechanismWeak μ X M ε) :
    μ (X ⁻¹' {0} ∩ M ⁻¹' {0}) = μ (X ⁻¹' {0}) := h.2.2.2.1

lemma IsOSDPRRMechanismWeak.measure_one_zero (h : IsOSDPRRMechanismWeak μ X M ε) :
    μ (X ⁻¹' {1} ∩ M ⁻¹' {0}) = ENNReal.ofReal (Real.exp (-ε)) * μ (X ⁻¹' {1}) := h.2.2.2.2

omit [MeasurableSpace Ω] in
private lemma fin_two_preimage_compl_zero (f : Ω → Fin 2) :
    (f ⁻¹' {0})ᶜ = f ⁻¹' {1} := by
  ext ω
  have h : f ω = 0 ∨ f ω = 1 := by omega
  rcases h with h | h <;> simp [h]

lemma IsOSDPRRMechanismWeak.measure_zero_one [IsFiniteMeasure μ]
    (h : IsOSDPRRMechanismWeak μ X M ε) :
    μ (X ⁻¹' {0} ∩ M ⁻¹' {1}) = 0 := by
  have hm0 : MeasurableSet (M ⁻¹' {0}) := h.measurable_M (measurableSet_singleton 0)
  have hsum := measure_inter_add_sdiff (X ⁻¹' {0}) hm0 (μ := μ)
  rw [Set.sdiff_eq_compl_inter, Set.inter_comm (M ⁻¹' {0})ᶜ, fin_two_preimage_compl_zero,
    h.measure_zero_zero, add_comm] at hsum
  have hfin : μ (X ⁻¹' {0}) ≠ ⊤ := measure_ne_top μ _
  exact (ENNReal.eq_sub_of_add_eq hfin hsum).trans (tsub_self _)

lemma IsOSDPRRMechanismWeak.measure_one_one [IsFiniteMeasure μ]
    (h : IsOSDPRRMechanismWeak μ X M ε) :
    μ (X ⁻¹' {1} ∩ M ⁻¹' {1}) = ENNReal.ofReal (1 - Real.exp (-ε)) * μ (X ⁻¹' {1}) := by
  have hm0 : MeasurableSet (M ⁻¹' {0}) := h.measurable_M (measurableSet_singleton 0)
  have hsum := measure_inter_add_sdiff (X ⁻¹' {1}) hm0 (μ := μ)
  rw [Set.sdiff_eq_compl_inter, Set.inter_comm (M ⁻¹' {0})ᶜ, fin_two_preimage_compl_zero,
    h.measure_one_zero, add_comm] at hsum
  have hfin : ENNReal.ofReal (Real.exp (-ε)) * μ (X ⁻¹' {1}) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)
  rw [ENNReal.ofReal_sub _ (Real.exp_nonneg _), ENNReal.ofReal_one,
    ENNReal.sub_mul (fun _ _ ↦ measure_ne_top μ (X ⁻¹' {1})), one_mul]
  exact ENNReal.eq_sub_of_add_eq hfin hsum

lemma IsOSDPRRMechanismWeak.measureReal_zero_zero
    (h : IsOSDPRRMechanismWeak μ X M ε) :
    μ.real (X ⁻¹' {0} ∩ M ⁻¹' {0}) = μ.real (X ⁻¹' {0}) := by
  simp [Measure.real, h.measure_zero_zero]

lemma IsOSDPRRMechanismWeak.measureReal_zero_one [IsFiniteMeasure μ]
    (h : IsOSDPRRMechanismWeak μ X M ε) :
    μ.real (X ⁻¹' {0} ∩ M ⁻¹' {1}) = 0 := by
  simp [Measure.real, h.measure_zero_one]

lemma IsOSDPRRMechanismWeak.measureReal_one_zero
    (h : IsOSDPRRMechanismWeak μ X M ε) :
    μ.real (X ⁻¹' {1} ∩ M ⁻¹' {0}) = Real.exp (-ε) * μ.real (X ⁻¹' {1}) := by
  simp [Measure.real, h.measure_one_zero, ENNReal.toReal_mul, Real.exp_nonneg]

lemma IsOSDPRRMechanismWeak.measureReal_one_one [IsFiniteMeasure μ]
    (h : IsOSDPRRMechanismWeak μ X M ε) :
    μ.real (X ⁻¹' {1} ∩ M ⁻¹' {1}) = (1 - Real.exp (-ε)) * μ.real (X ⁻¹' {1}) := by
  have h1 : 0 ≤ 1 - Real.exp (-ε) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.eps_nonneg))
  simp [Measure.real, h.measure_one_one, ENNReal.toReal_mul, h1]

lemma IsOSDPRRMechanismWeak.measureReal_M_zero [IsFiniteMeasure μ]
    (h : IsOSDPRRMechanismWeak μ X M ε) :
    μ.real (M ⁻¹' {0}) = μ.real (X ⁻¹' {0}) + Real.exp (-ε) * μ.real (X ⁻¹' {1}) := by
  have hx0 : MeasurableSet (X ⁻¹' {0}) := h.measurable_X (measurableSet_singleton 0)
  have hsplit := measure_inter_add_sdiff (M ⁻¹' {0}) hx0 (μ := μ)
  rw [Set.sdiff_eq_compl_inter, Set.inter_comm (X ⁻¹' {0})ᶜ, fin_two_preimage_compl_zero,
    Set.inter_comm (M ⁻¹' {0}), Set.inter_comm (M ⁻¹' {0}),
    h.measure_zero_zero, h.measure_one_zero] at hsplit
  have hfin0 : μ (X ⁻¹' {0}) ≠ ⊤ := measure_ne_top μ _
  have hfin1 : ENNReal.ofReal (Real.exp (-ε)) * μ (X ⁻¹' {1}) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)
  rw [Measure.real, ← hsplit, ENNReal.toReal_add hfin0 hfin1, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), Measure.real, Measure.real]

lemma IsOSDPRRMechanismWeak.measureReal_M_one [IsFiniteMeasure μ]
    (h : IsOSDPRRMechanismWeak μ X M ε) :
    μ.real (M ⁻¹' {1}) = (1 - Real.exp (-ε)) * μ.real (X ⁻¹' {1}) := by
  have hx0 : MeasurableSet (X ⁻¹' {0}) := h.measurable_X (measurableSet_singleton 0)
  have hsplit := measure_inter_add_sdiff (M ⁻¹' {1}) hx0 (μ := μ)
  rw [Set.sdiff_eq_compl_inter, Set.inter_comm (X ⁻¹' {0})ᶜ, fin_two_preimage_compl_zero,
    Set.inter_comm (M ⁻¹' {1}), Set.inter_comm (M ⁻¹' {1}),
    h.measure_zero_one, zero_add] at hsplit
  rw [Measure.real, ← hsplit, ← Measure.real, h.measureReal_one_one]

lemma IsOSDPRRMechanismWeak.measureReal_M_zero_pos [IsProbabilityMeasure μ]
    (h : IsOSDPRRMechanismWeak μ X M ε) :
    0 < μ.real (M ⁻¹' {0}) := by
  rw [h.measureReal_M_zero]
  have hx0 : MeasurableSet (X ⁻¹' {0}) := h.measurable_X (measurableSet_singleton 0)
  have htot : μ.real (X ⁻¹' {0}) + μ.real (X ⁻¹' {1}) = 1 := by
    have hsplit := measure_inter_add_sdiff (Set.univ : Set Ω) hx0 (μ := μ)
    rw [Set.univ_inter, Set.sdiff_eq_compl_inter, Set.inter_univ,
      fin_two_preimage_compl_zero] at hsplit
    have h1 := congrArg ENNReal.toReal hsplit
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
      measure_univ, ENNReal.toReal_one] at h1
    rw [Measure.real, Measure.real]
    exact h1
  have hexp : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := X ⁻¹' {1})) with h1 | h1
  · rw [← h1, mul_zero, add_zero]
    linarith
  · have h0 : 0 ≤ μ.real (X ⁻¹' {0}) := measureReal_nonneg
    positivity

end OSDPRRWeakAPI

lemma IsOSDPRRMechanism.eps_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X M : Ω → Fin 2} {ε : ℝ} (h : IsOSDPRRMechanism μ X M ε) : 0 < ε := h.1

lemma IsOSDPRRMechanism.measureReal_M_one_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X M : Ω → Fin 2} {ε : ℝ} (h : IsOSDPRRMechanism μ X M ε)
    (hX1 : 0 < μ.real (X ⁻¹' {1})) :
    0 < μ.real (M ⁻¹' {1}) := by
  rw [h.weak.measureReal_M_one]
  exact mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h.eps_pos))) hX1

end BinaryIndicators

end Papers.arxiv_2112_09771

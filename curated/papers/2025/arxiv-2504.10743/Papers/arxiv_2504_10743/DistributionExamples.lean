module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Moseley, Heather Newman, Kirk
   Pruhs, Rudy Zhou, "Robust Gittins for Stochastic Scheduling", arXiv:2504.10743 (v1),
   https://arxiv.org/abs/2504.10743v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_10743.AlphaClose
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Pareto.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Examples of Alpha-Close Distributions (Discrete Shifts, Exponential, Pareto)

This module formalizes Section 2.2 of `arXiv:2504.10743v1`: countable nonnegative discrete
distributions, vertical, horizontal, and combined histogram shifts, soundness of combined shifts
for `α`-closeness, separation showing `α`-closeness strictly generalizes combined shifts, and
closed-form `α`-closeness bounds for exponential and Pareto families (together with non-closeness
under Pareto shape perturbations).

## Main declarations

- `discreteDist`: countable discrete probability measure over atoms `(s_i, p_i)`.
- `IsDiscreteDist`: predicate asserting a measure on `ℝ` is a countable discrete probability
  distribution with injective atom locations and strictly positive weights.
- `IsVerticalShift`, `IsHorizontalShift`, `IsCombinedShift`: histogram perturbation operations.
- `alphaClose_of_isCombinedShift`: combined shifts with parameter `α` yield `α`-close pairs.
- `exists_alphaClose_not_combinedShift`: for any `α > 1`, `α`-close discrete distributions need
  not be obtainable by a combined shift in either direction.
- `alphaClose_expMeasure`: `Exp(λ)` and `Exp(λ')` are `(λ' / λ)`-close for `0 < λ ≤ λ'`.
- `alphaClose_paretoMeasure`: `Pareto(m, β)` and `Pareto(m', β)` are `(m' / m)`-close for
  `0 < m ≤ m'` and `β > 0`.
- `not_alphaClose_paretoMeasure_of_lt_shape`: `Pareto(1, β)` and `Pareto(1, β')` with
  `0 < β < β'` are not `α`-close for any `α ≥ 1`.

## Source correspondence

Corresponds to `arxiv-main.tex` (`arXiv:2504.10743v1`):

- `\label{ex: discrete}`: `discreteDist`, `IsDiscreteDist`, `IsVerticalShift`,
  `IsHorizontalShift`, `IsCombinedShift`.
- `\label{prop: shift}`: `alphaClose_of_isCombinedShift`.
- `\label{prop: shift_ex}`: `exists_alphaClose_not_combinedShift`.
- `\label{prop exp_close}`: `alphaClose_expMeasure`.
- `\label{prop pareto_close}`: `alphaClose_paretoMeasure`.
- Section `\label{subsec: measure-examples}` Pareto shape remark:
  `not_alphaClose_paretoMeasure_of_lt_shape`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2504_10743

/-! ### Discrete distributions and shift operations (`ex: discrete`) -/

/-- A countable discrete measure on `ℝ` with atom locations `s : I → ℝ` and weights `p : I → ℝ`.
-/
@[expose]
def discreteDist {I : Type*} (s p : I → ℝ) : Measure ℝ :=
  Measure.sum (fun i ↦ ENNReal.ofReal (p i) • Measure.dirac (s i))

lemma discreteDist_def {I : Type*} (s p : I → ℝ) :
    discreteDist s p = Measure.sum (fun i ↦ ENNReal.ofReal (p i) • Measure.dirac (s i)) := rfl

/-- Evaluating `discreteDist` on a measurable set `A`. -/
lemma discreteDist_apply {I : Type*} (s p : I → ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    discreteDist s p A = ∑' i : I, ENNReal.ofReal (p i) * Measure.dirac (s i) A := by
  rw [discreteDist_def, Measure.sum_apply _ hA]
  rfl

/-- Real-valued measure of a measurable set `A` under a normalized nonnegative `discreteDist`. -/
lemma discreteDist_real_apply {I : Type*} {s p : I → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : Summable p) {A : Set ℝ} (hA : MeasurableSet A) :
    (discreteDist s p).real A = ∑' i : I, A.indicator (fun _ ↦ p i) (s i) := by
  let g : I → ℝ := fun i ↦ A.indicator (fun _ ↦ p i) (s i)
  have hg_nonneg : ∀ i, 0 ≤ g i := fun i ↦ Set.indicator_nonneg (fun _ _ ↦ hp_nonneg i) _
  have hg_le : ∀ i, g i ≤ p i := fun i ↦
    Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ hp_nonneg i)
  have hg_sum : Summable g := Summable.of_nonneg_of_le hg_nonneg hg_le hp_sum
  have hmeas : discreteDist s p A = ENNReal.ofReal (∑' i : I, g i) := by
    rw [discreteDist_apply s p hA, ENNReal.ofReal_tsum_of_nonneg hg_nonneg hg_sum]
    refine tsum_congr fun i ↦ ?_
    rw [Measure.dirac_apply' _ hA]
    dsimp [g]
    by_cases hi : s i ∈ A
    · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem hi, mul_zero, ENNReal.ofReal_zero]
  rw [measureReal_def, hmeas, ENNReal.toReal_ofReal (tsum_nonneg hg_nonneg)]

/-- A normalized nonnegative discrete distribution is a probability measure. -/
lemma isProbabilityMeasure_discreteDist {I : Type*} {s p : I → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_one : HasSum p 1) :
    IsProbabilityMeasure (discreteDist s p) := by
  refine ⟨?_⟩
  rw [discreteDist_apply s p MeasurableSet.univ]
  have hp_sum : Summable p := hp_one.summable
  have h : (∑' i : I, ENNReal.ofReal (p i) * Measure.dirac (s i) univ) =
      ∑' i : I, ENNReal.ofReal (p i) := tsum_congr fun i ↦ by simp
  rw [h, ← ENNReal.ofReal_tsum_of_nonneg hp_nonneg hp_sum, hp_one.tsum_eq, ENNReal.ofReal_one]

/-- A discrete distribution supported on `[0, ∞)` with weights summing to `1` satisfies
`IsNonnegDist`. -/
lemma isNonnegDist_discreteDist {I : Type*} {s p : I → ℝ}
    (hs_nonneg : ∀ i, 0 ≤ s i) (hp_nonneg : ∀ i, 0 ≤ p i) (hp_one : HasSum p 1) :
    IsNonnegDist (discreteDist s p) := by
  refine ⟨isProbabilityMeasure_discreteDist hp_nonneg hp_one, ?_⟩
  rw [discreteDist_apply s p measurableSet_Iio]
  have hzero : ∀ i : I, ENNReal.ofReal (p i) * Measure.dirac (s i) (Iio 0) = 0 := by
    intro i
    rw [Measure.dirac_apply' _ measurableSet_Iio]
    have hnot : s i ∉ Iio (0 : ℝ) := by simpa [mem_Iio, not_lt] using hs_nonneg i
    rw [Set.indicator_of_notMem hnot, mul_zero]
  simp_rw [hzero, tsum_zero]

/-- A probability measure on `ℝ` is discrete if it equals `discreteDist s p` for a countable
index set `I`, injective atom locations `s : I → ℝ`, and strictly positive weights `p : I → ℝ`
summing to `1` (`ex: discrete`). -/
@[expose]
def IsDiscreteDist (μ : Measure ℝ) : Prop :=
  ∃ (I : Type) (_ : Countable I) (s p : I → ℝ),
    (∀ i, 0 < p i) ∧ Function.Injective s ∧ HasSum p 1 ∧ μ = discreteDist s p

/-- Combined shift of a countable discrete distribution `(s, p)` with parameter `α ≥ 1`:
each atom `(s i, p i)` is split into countable atoms `(s' i k, p' i k)` with support points in
`[s i / α, α * s i]` and total mass in `[p i / α, α * p i]` (`ex: discrete`). -/
@[expose]
def IsCombinedShift (α : ℝ) {I : Type*} (s p : I → ℝ) (K : I → Type*)
    (s' p' : ∀ i, K i → ℝ) : Prop :=
  1 ≤ α ∧
  (∀ i k, 0 ≤ p' i k) ∧
  HasSum (fun ik : Σ i, K i ↦ p' ik.1 ik.2) 1 ∧
  (∀ i k, s i / α ≤ s' i k ∧ s' i k ≤ α * s i) ∧
  (∀ i, Summable (p' i) ∧ p i / α ≤ (∑' k, p' i k) ∧ (∑' k, p' i k) ≤ α * p i)

/-- Vertical shift of a countable discrete distribution: keeps atom locations fixed and perturbs
probabilities within `[p i / α, α * p i]` (`ex: discrete`). -/
@[expose]
def IsVerticalShift (α : ℝ) {I : Type*} (p p' : I → ℝ) : Prop :=
  1 ≤ α ∧ (∀ i, 0 ≤ p' i) ∧ HasSum p' 1 ∧ ∀ i, p i / α ≤ p' i ∧ p' i ≤ α * p i

lemma isVerticalShift_to_combinedShift {α : ℝ} {I : Type*} {s p p' : I → ℝ}
    (h : IsVerticalShift α p p') (hs : ∀ i, 0 ≤ s i) :
    IsCombinedShift α s p (fun _ ↦ Unit) (fun i _ ↦ s i) (fun i _ ↦ p' i) := by
  refine ⟨h.1, fun i _ ↦ h.2.1 i, ?_, fun i _ ↦ ⟨?_, ?_⟩, fun i ↦ ?_⟩
  · let e : (Σ _ : I, Unit) ≃ I := Equiv.sigmaUnique I (fun _ ↦ Unit)
    exact (e.hasSum_iff.mpr h.2.2.1)
  · exact div_le_self (hs i) h.1
  · exact le_mul_of_one_le_left (hs i) h.1
  · refine ⟨(hasSum_fintype _).summable, ?_⟩
    simpa [tsum_fintype] using h.2.2.2 i

/-- Horizontal shift of a countable discrete distribution: splits each atom `s i` into locations
within `[s i / α, α * s i]` preserving total mass `p i` (`ex: discrete`). -/
@[expose]
def IsHorizontalShift (α : ℝ) {I : Type*} (s p : I → ℝ) (K : I → Type*)
    (s' p' : ∀ i, K i → ℝ) : Prop :=
  1 ≤ α ∧ (∀ i k, 0 ≤ p' i k) ∧ HasSum (fun ik : Σ i, K i ↦ p' ik.1 ik.2) 1 ∧
  (∀ i k, s i / α ≤ s' i k ∧ s' i k ≤ α * s i) ∧ (∀ i, HasSum (p' i) (p i))

lemma isHorizontalShift_to_combinedShift {α : ℝ} {I : Type*} {s p : I → ℝ} {K : I → Type*}
    {s' p' : ∀ i, K i → ℝ} (h : IsHorizontalShift α s p K s' p') :
    IsCombinedShift α s p K s' p' := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i ↦ ?_⟩
  have hi := h.2.2.2.2 i
  have hsum : Summable (p' i) := hi.summable
  have hp_nonneg : 0 ≤ p i := by
    rw [← hi.tsum_eq]
    exact tsum_nonneg (h.2.1 i)
  refine ⟨hsum, ?_, ?_⟩
  · rw [hi.tsum_eq]
    exact div_le_self hp_nonneg h.1
  · rw [hi.tsum_eq]
    exact le_mul_of_one_le_left hp_nonneg h.1

/-- Any combined shift with parameter `α` produces an `α`-close distribution (`prop: shift`). -/
theorem alphaClose_of_isCombinedShift {α : ℝ} {I : Type*}
    {s p : I → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i) (hp_one : HasSum p 1)
    {K : I → Type*} {s' p' : ∀ i, K i → ℝ}
    (hshift : IsCombinedShift α s p K s' p') :
    AlphaClose α (discreteDist s p)
      (discreteDist (fun ik : Σ i, K i ↦ s' ik.1 ik.2) (fun ik ↦ p' ik.1 ik.2)) := by
  classical
  have hα : 1 ≤ α := hshift.1
  have hαpos : 0 < α := by linarith
  have hp'_nonneg := hshift.2.1
  have hp'_one := hshift.2.2.1
  have hs'_bounds := hshift.2.2.2.1
  have hp'_bounds := hshift.2.2.2.2
  have hp_sum : Summable p := hp_one.summable
  have hp'_sum : Summable (fun ik : Σ i, K i ↦ p' ik.1 ik.2) := hp'_one.summable
  refine ⟨hα, fun x _ ↦ ⟨?_, ?_⟩⟩
  · rw [discreteDist_real_apply hp_nonneg hp_sum measurableSet_Ioi,
      discreteDist_real_apply (fun ik : Σ i, K i ↦ hp'_nonneg ik.1 ik.2) hp'_sum
        measurableSet_Ioi]
    let f : I → ℝ := fun i ↦ (Ioi (α * x)).indicator (fun _ ↦ p i) (s i)
    let g : I → ℝ := fun i ↦ ∑' k : K i, (Ioi x).indicator (fun _ ↦ p' i k) (s' i k)
    have hf_le : ∀ i, f i ≤ α * g i := by
      intro i
      dsimp [f, g]
      by_cases hi : α * x < s i
      · rw [Set.indicator_of_mem (by simpa using hi)]
        have hgt : ∀ k : K i, s' i k ∈ Ioi x := by
          intro k
          have hlow := (hs'_bounds i k).1
          have h1 : x < s i / α := (lt_div_iff₀ hαpos).mpr (by linarith)
          exact lt_of_lt_of_le h1 hlow
        have htsum : (∑' k : K i, (Ioi x).indicator (fun _ ↦ p' i k) (s' i k)) =
            ∑' k : K i, p' i k := tsum_congr fun k ↦ Set.indicator_of_mem (hgt k) _
        rw [htsum]
        have hmass := (hp'_bounds i).2.1
        calc
          p i = α * (p i / α) := by field_simp [hαpos.ne']
          _ ≤ α * ∑' k : K i, p' i k := by gcongr
      · rw [Set.indicator_of_notMem (by simpa using hi)]
        exact mul_nonneg hαpos.le (tsum_nonneg fun k ↦
          Set.indicator_nonneg (fun _ _ ↦ hp'_nonneg i k) _)
    have hf_sum : Summable f := Summable.of_nonneg_of_le
      (fun i ↦ Set.indicator_nonneg (fun _ _ ↦ hp_nonneg i) _)
      (fun i ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ hp_nonneg i))
      hp_sum
    let h_pair : (Σ i, K i) → ℝ := fun ik ↦ (Ioi x).indicator (fun _ ↦ p' ik.1 ik.2) (s' ik.1 ik.2)
    have hh_sum : Summable h_pair := Summable.of_nonneg_of_le
      (fun ik ↦ Set.indicator_nonneg (fun _ _ ↦ hp'_nonneg ik.1 ik.2) _)
      (fun ik ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ hp'_nonneg ik.1 ik.2))
      hp'_sum
    have hg_sum : Summable g := hh_sum.sigma
    have htsum_eq : (∑' ik : Σ i, K i, h_pair ik) = ∑' i : I, g i := hh_sum.tsum_sigma
    have hmain : (∑' i, f i) ≤ α * ∑' i, g i := by
      rw [← tsum_mul_left]
      exact hf_sum.tsum_le_tsum hf_le (hg_sum.mul_left α)
    rw [← htsum_eq] at hmain
    have hdiv : (1 / α) * (∑' i, f i) ≤ ∑' ik, h_pair ik := by
      calc
        (1 / α) * (∑' i, f i) ≤ (1 / α) * (α * ∑' ik, h_pair ik) := by gcongr
        _ = ∑' ik, h_pair ik := by field_simp [hαpos.ne']
    exact hdiv
  · rw [discreteDist_real_apply hp_nonneg hp_sum measurableSet_Ioi,
      discreteDist_real_apply (fun ik : Σ i, K i ↦ hp'_nonneg ik.1 ik.2) hp'_sum
        measurableSet_Ioi]
    let f : I → ℝ := fun i ↦ (Ioi (x / α)).indicator (fun _ ↦ p i) (s i)
    let g : I → ℝ := fun i ↦ ∑' k : K i, (Ioi x).indicator (fun _ ↦ p' i k) (s' i k)
    have hg_le : ∀ i, g i ≤ α * f i := by
      intro i
      dsimp [f, g]
      by_cases hi : x / α < s i
      · rw [Set.indicator_of_mem (by simpa using hi)]
        have hsum_i := (hp'_bounds i).1
        have hle_sum : (∑' k : K i, (Ioi x).indicator (fun _ ↦ p' i k) (s' i k)) ≤
            ∑' k : K i, p' i k := by
          refine Summable.tsum_le_tsum ?_ (Summable.of_nonneg_of_le
            (fun k ↦ Set.indicator_nonneg (fun _ _ ↦ hp'_nonneg i k) _)
            (fun k ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ hp'_nonneg i k)) hsum_i)
            hsum_i
          intro k
          exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ hp'_nonneg i k)
        exact hle_sum.trans (hp'_bounds i).2.2
      · rw [Set.indicator_of_notMem (by simpa using hi), mul_zero]
        have hs_le : s i ≤ x / α := not_lt.mp hi
        have hnot : ∀ k : K i, s' i k ∉ Ioi x := by
          intro k hlt
          have hup := (hs'_bounds i k).2
          have hmul : α * s i ≤ α * (x / α) := mul_le_mul_of_nonneg_left hs_le hαpos.le
          rw [mul_div_cancel₀ x hαpos.ne'] at hmul
          simp only [mem_Ioi] at hlt
          linarith
        have hzero : (∑' k : K i, (Ioi x).indicator (fun _ ↦ p' i k) (s' i k)) = 0 := by
          rw [tsum_congr fun k ↦ Set.indicator_of_notMem (hnot k) _, tsum_zero]
        rw [hzero]
    have hf_sum : Summable f := Summable.of_nonneg_of_le
      (fun i ↦ Set.indicator_nonneg (fun _ _ ↦ hp_nonneg i) _)
      (fun i ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ hp_nonneg i))
      hp_sum
    let h_pair : (Σ i, K i) → ℝ := fun ik ↦ (Ioi x).indicator (fun _ ↦ p' ik.1 ik.2) (s' ik.1 ik.2)
    have hh_sum : Summable h_pair := Summable.of_nonneg_of_le
      (fun ik ↦ Set.indicator_nonneg (fun _ _ ↦ hp'_nonneg ik.1 ik.2) _)
      (fun ik ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ hp'_nonneg ik.1 ik.2))
      hp'_sum
    have hg_sum : Summable g := hh_sum.sigma
    have htsum_eq : (∑' ik : Σ i, K i, h_pair ik) = ∑' i : I, g i := hh_sum.tsum_sigma
    have hmain : (∑' i, g i) ≤ α * ∑' i, f i := by
      rw [← tsum_mul_left]
      exact hg_sum.tsum_le_tsum hg_le (hf_sum.mul_left α)
    rw [← htsum_eq] at hmain
    exact hmain

/-- For any `α > 1`, there exist nonnegative discrete distributions `μ` and `ν` that are
`α`-close, yet neither can be obtained from any discrete presentation of the other by a combined
shift (`prop: shift_ex`). -/
theorem exists_alphaClose_not_combinedShift {α : ℝ} (hα : 1 < α) :
    ∃ μ ν : Measure ℝ, IsNonnegDist μ ∧ IsNonnegDist ν ∧ IsDiscreteDist μ ∧ IsDiscreteDist ν ∧
      AlphaClose α μ ν ∧
      (∀ {I : Type} [Countable I] {s p : I → ℝ} {K : I → Type} [∀ i, Countable (K i)]
        {s' p' : ∀ i, K i → ℝ},
        (∀ i, 0 ≤ p i) → HasSum p 1 → μ = discreteDist s p →
        IsCombinedShift α s p K s' p' →
        ν ≠ discreteDist (fun ik : Σ i, K i ↦ s' ik.1 ik.2) (fun ik ↦ p' ik.1 ik.2)) ∧
      (∀ {I : Type} [Countable I] {s p : I → ℝ} {K : I → Type} [∀ i, Countable (K i)]
        {s' p' : ∀ i, K i → ℝ},
        (∀ i, 0 ≤ p i) → HasSum p 1 → ν = discreteDist s p →
        IsCombinedShift α s p K s' p' →
        μ ≠ discreteDist (fun ik : Σ i, K i ↦ s' ik.1 ik.2) (fun ik ↦ p' ik.1 ik.2)) := by
  have hαpos : 0 < α := by linarith
  have hα2pos : 0 < α ^ 2 := by positivity
  let μ : Measure ℝ := Measure.dirac 1
  let ν : Measure ℝ := ENNReal.ofReal (1 - 1 / α) • Measure.dirac (1 / α ^ 2) +
    ENNReal.ofReal (1 / α) • Measure.dirac 1
  have h1a : 0 ≤ 1 - 1 / α := by
    rw [sub_nonneg]
    exact (div_le_one hαpos).mpr hα.le
  have ha_nonneg : 0 ≤ 1 / α := by positivity
  have hμ_nonneg : IsNonnegDist μ := by
    refine ⟨inferInstance, ?_⟩
    have hnot : (1 : ℝ) ∉ Iio (0 : ℝ) := by simp
    rw [show μ = Measure.dirac 1 from rfl, Measure.dirac_apply' _ measurableSet_Iio,
      Set.indicator_of_notMem hnot]
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    have hadd : ν univ = ENNReal.ofReal (1 - 1 / α) * Measure.dirac (1 / α ^ 2) univ +
        ENNReal.ofReal (1 / α) * Measure.dirac (1 : ℝ) univ := rfl
    rw [hadd, measure_univ, measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add h1a ha_nonneg]
    norm_num
  have hν_nonneg : IsNonnegDist ν := by
    refine ⟨hν_prob, ?_⟩
    have h1 : (1 / α ^ 2 : ℝ) ∉ Iio (0 : ℝ) := by
      simp only [mem_Iio, not_lt]
      positivity
    have h2 : (1 : ℝ) ∉ Iio (0 : ℝ) := by simp
    have hadd : ν (Iio 0) = ENNReal.ofReal (1 - 1 / α) * Measure.dirac (1 / α ^ 2) (Iio 0) +
        ENNReal.ofReal (1 / α) * Measure.dirac (1 : ℝ) (Iio 0) := rfl
    rw [hadd, Measure.dirac_apply' _ measurableSet_Iio, Measure.dirac_apply' _ measurableSet_Iio,
      Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    simp
  have hclose : AlphaClose α μ ν := by
    rw [alphaClose_comm]
    refine ⟨hα.le, fun x hx ↦ ⟨?_, ?_⟩⟩
    · have hν_le_μ : ∀ y : ℝ, ν.real (Ioi y) ≤ μ.real (Ioi y) := by
        intro y
        simp only [μ, ν, measureReal_def, add_apply, smul_apply, smul_eq_mul]
        rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
          Measure.dirac_apply' _ measurableSet_Ioi,
          Measure.dirac_apply' _ measurableSet_Ioi]
        simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1a, ENNReal.toReal_ofReal ha_nonneg,
          Set.indicator_apply, Set.mem_Ioi, Pi.one_apply]
        by_cases hy1 : y < 1
        · split_ifs <;> simp only [ENNReal.toReal_one, ENNReal.toReal_zero] <;> linarith
        · have hy2 : ¬ y < 1 / α ^ 2 := by
            have h1 : 1 / α ^ 2 < 1 := by
              rw [div_lt_one hα2pos]
              nlinarith
            linarith
          simp only [hy1, hy2, ↓reduceIte, ENNReal.toReal_zero, mul_zero, add_zero, le_refl]
      calc
        (1 / α) * ν.real (Ioi (α * x)) ≤ 1 * ν.real (Ioi (α * x)) := by
              gcongr
              exact (div_le_one hαpos).mpr hα.le
        _ = ν.real (Ioi (α * x)) := one_mul _
        _ ≤ ν.real (Ioi x) := measureReal_Ioi_anti ν (le_mul_of_one_le_left hx hα.le)
        _ ≤ μ.real (Ioi x) := hν_le_μ x
    · by_cases hx1 : 1 ≤ x
      · have hμ0 : μ.real (Ioi x) = 0 := by
          have hnot : (1 : ℝ) ∉ Ioi x := by simpa [mem_Ioi, not_lt] using hx1
          rw [show μ = Measure.dirac 1 from rfl, measureReal_def,
            Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_notMem hnot,
            ENNReal.toReal_zero]
        rw [hμ0]
        positivity
      · push Not at hx1
        have hμ1 : μ.real (Ioi x) = 1 := by
          have hmem : (1 : ℝ) ∈ Ioi x := by simpa [mem_Ioi] using hx1
          rw [show μ = Measure.dirac 1 from rfl, measureReal_def,
            Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_mem hmem,
            Pi.one_apply, ENNReal.toReal_one]
        have hxdiv : x / α < 1 := (div_lt_iff₀ hαpos).mpr (by linarith)
        have hν_ge : 1 / α ≤ ν.real (Ioi (x / α)) := by
          simp only [ν, measureReal_def, add_apply, smul_apply, smul_eq_mul]
          rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
            Measure.dirac_apply' _ measurableSet_Ioi,
            Measure.dirac_apply' _ measurableSet_Ioi]
          simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1a, ENNReal.toReal_ofReal ha_nonneg,
            Set.indicator_apply, Set.mem_Ioi, Pi.one_apply, hxdiv, ↓reduceIte, mul_one]
          split_ifs <;> simp only [ENNReal.toReal_one, ENNReal.toReal_zero] <;> linarith
        rw [hμ1]
        calc
          (1 : ℝ) = α * (1 / α) := by field_simp [hαpos.ne']
          _ ≤ α * ν.real (Ioi (x / α)) := by gcongr
  have hα_lt : 1 / α ^ 2 < 1 / α := by
    have : 1 / α ^ 2 < 1 / α ↔ α < α ^ 2 := by
      rw [div_lt_div_iff₀ hα2pos hαpos, one_mul, one_mul]
    exact this.mpr (by nlinarith)
  have hν_atom : 0 < ν.real {1 / α ^ 2} := by
    have hne : (1 / α ^ 2 : ℝ) ≠ 1 := by
      have : 1 / α ^ 2 < 1 := lt_trans hα_lt ((div_lt_one hαpos).mpr hα)
      exact this.ne
    have hadd : ν {1 / α ^ 2} = ENNReal.ofReal (1 - 1 / α) * Measure.dirac (1 / α ^ 2) {1 / α ^ 2} +
        ENNReal.ofReal (1 / α) * Measure.dirac (1 : ℝ) {1 / α ^ 2} := rfl
    rw [measureReal_def, hadd, Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton _),
      Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff, eq_comm] using hne),
      Pi.one_apply, mul_one, mul_zero, add_zero, ENNReal.toReal_ofReal h1a]
    exact sub_pos.mpr ((div_lt_one hαpos).mpr hα)
  have h1_lt : 1 / α ^ 2 < 1 := by
    rw [div_lt_one hα2pos]
    nlinarith
  have hμ_disc : IsDiscreteDist μ := by
    refine ⟨Unit, inferInstance, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ one_pos, ?_, ?_, ?_⟩
    · intro a b _
      exact Subsingleton.elim a b
    · simp
    · ext A hA
      rw [discreteDist_apply _ _ hA, tsum_fintype]
      simp [μ]
  have hν_disc : IsDiscreteDist ν := by
    refine ⟨Bool, inferInstance, fun b ↦ if b then 1 / α ^ 2 else 1,
      fun b ↦ if b then 1 - 1 / α else 1 / α, ?_, ?_, ?_, ?_⟩
    · intro b
      cases b
      · simpa using div_pos one_pos hαpos
      · simpa using sub_pos.mpr ((div_lt_one hαpos).mpr hα)
    · intro a b hab
      cases a <;> cases b
      · rfl
      · simp only [Bool.false_eq_true, ↓reduceIte] at hab
        exact absurd hab h1_lt.ne'
      · simp only [Bool.false_eq_true, ↓reduceIte] at hab
        exact absurd hab h1_lt.ne
      · rfl
    · simpa [Fintype.sum_bool] using
        hasSum_fintype (fun b : Bool ↦ if b then 1 - 1 / α else 1 / α)
    · ext A hA
      rw [discreteDist_apply _ _ hA, tsum_bool]
      simp [ν, add_comm]
  refine ⟨μ, ν, hμ_nonneg, hν_nonneg, hμ_disc, hν_disc, hclose, ?_, ?_⟩
  · intro I _ s p K _ s' p' hp0 hp1 hμeq hshift hνeq
    have hν_atom' := hν_atom
    rw [hνeq, discreteDist_real_apply (fun ik : Σ i, K i ↦ hshift.2.1 ik.1 ik.2)
      hshift.2.2.1.summable (measurableSet_singleton _)] at hν_atom'
    have hex : ∃ ik : Σ i, K i, 0 < ({1 / α ^ 2} : Set ℝ).indicator
        (fun _ ↦ p' ik.1 ik.2) (s' ik.1 ik.2) := by
      by_contra hnone
      push Not at hnone
      have hle0 : ∀ ik : Σ i, K i, ({1 / α ^ 2} : Set ℝ).indicator
          (fun _ ↦ p' ik.1 ik.2) (s' ik.1 ik.2) = 0 := fun ik ↦
        le_antisymm (hnone ik) (Set.indicator_nonneg (fun _ _ ↦ hshift.2.1 ik.1 ik.2) _)
      simp_rw [hle0, tsum_zero] at hν_atom'
      exact lt_irrefl 0 hν_atom'
    rcases hex with ⟨⟨i, k⟩, hik⟩
    by_cases hloc : s' i k = 1 / α ^ 2
    · have hp'_pos : 0 < p' i k := by
        rw [Set.indicator_of_mem (show s' i k ∈ ({1 / α ^ 2} : Set ℝ) from hloc)] at hik
        exact hik
      have hsum_i := (hshift.2.2.2.2 i).1
      have hk_le : p' i k ≤ ∑' k', p' i k' := hsum_i.le_tsum k (fun k' _ ↦ hshift.2.1 i k')
      have hp_pos : 0 < p i := (mul_pos_iff_of_pos_left hαpos).mp
        (lt_of_lt_of_le (lt_of_lt_of_le hp'_pos hk_le) (hshift.2.2.2.2 i).2.2)
      have hμ_atom : 0 < μ.real {s i} := by
        rw [hμeq, discreteDist_real_apply hp0 hp1.summable (measurableSet_singleton _)]
        have hsum_ind : Summable (fun j ↦ ({s i} : Set ℝ).indicator (fun _ ↦ p j) (s j)) :=
          Summable.of_nonneg_of_le
            (fun j ↦ Set.indicator_nonneg (fun _ _ ↦ hp0 j) _)
            (fun j ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ hp0 j))
            hp1.summable
        have hi_le : p i ≤ ∑' j, ({s i} : Set ℝ).indicator (fun _ ↦ p j) (s j) := by
          have hs_mem : ({s i} : Set ℝ).indicator (fun _ ↦ p i) (s i) = p i :=
            Set.indicator_of_mem (Set.mem_singleton _) _
          rw [← hs_mem]
          exact hsum_ind.le_tsum i (fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ hp0 j) _)
        exact lt_of_lt_of_le hp_pos hi_le
      have hsi_eq : s i = 1 := by
        by_contra hne
        have hzero : μ.real {s i} = 0 := by
          rw [show μ = Measure.dirac 1 from rfl, measureReal_def,
            Measure.dirac_apply' _ (measurableSet_singleton _),
            Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff, eq_comm] using hne),
            ENNReal.toReal_zero]
        linarith
      have hlow := (hshift.2.2.2.1 i k).1
      rw [hsi_eq, hloc] at hlow
      linarith
    · have hnot : s' i k ∉ ({1 / α ^ 2} : Set ℝ) := by simpa using hloc
      rw [Set.indicator_of_notMem hnot] at hik
      exact lt_irrefl 0 hik
  · intro I _ s p K _ s' p' hp0 hp1 hνeq hshift hμeq
    have hν_atom' := hν_atom
    rw [hνeq, discreteDist_real_apply hp0 hp1.summable (measurableSet_singleton _)] at hν_atom'
    have hex_i : ∃ i : I, 0 < ({1 / α ^ 2} : Set ℝ).indicator (fun _ ↦ p i) (s i) := by
      by_contra hnone
      push Not at hnone
      have hle0 : ∀ i : I, ({1 / α ^ 2} : Set ℝ).indicator (fun _ ↦ p i) (s i) = 0 := fun i ↦
        le_antisymm (hnone i) (Set.indicator_nonneg (fun _ _ ↦ hp0 i) _)
      simp_rw [hle0, tsum_zero] at hν_atom'
      exact lt_irrefl 0 hν_atom'
    rcases hex_i with ⟨i, hi⟩
    by_cases hsi_eq : s i = 1 / α ^ 2
    · have hp_pos : 0 < p i := by
        rw [Set.indicator_of_mem (show s i ∈ ({1 / α ^ 2} : Set ℝ) from hsi_eq)] at hi
        exact hi
      have hsum_pos : 0 < ∑' k : K i, p' i k := by
        have hlow := (hshift.2.2.2.2 i).2.1
        have : 0 < p i / α := div_pos hp_pos hαpos
        linarith
      have hex_k : ∃ k : K i, 0 < p' i k := by
        by_contra hnone
        push Not at hnone
        have hle0 : ∀ k : K i, p' i k = 0 := fun k ↦ le_antisymm (hnone k) (hshift.2.1 i k)
        simp_rw [hle0, tsum_zero] at hsum_pos
        exact lt_irrefl 0 hsum_pos
      rcases hex_k with ⟨k, hk⟩
      have hμ_atom : 0 < μ.real {s' i k} := by
        rw [hμeq, discreteDist_real_apply (fun ik : Σ j, K j ↦ hshift.2.1 ik.1 ik.2)
          hshift.2.2.1.summable (measurableSet_singleton _)]
        have hsum_ind : Summable (fun ik : Σ j, K j ↦
            ({s' i k} : Set ℝ).indicator (fun _ ↦ p' ik.1 ik.2) (s' ik.1 ik.2)) :=
          Summable.of_nonneg_of_le
            (fun ik ↦ Set.indicator_nonneg (fun _ _ ↦ hshift.2.1 ik.1 ik.2) _)
            (fun ik ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ hshift.2.1 ik.1 ik.2))
            hshift.2.2.1.summable
        have hle := hsum_ind.le_tsum ⟨i, k⟩
          (fun ik _ ↦ Set.indicator_nonneg (fun _ _ ↦ hshift.2.1 ik.1 ik.2) _)
        have hself : ({s' i k} : Set ℝ).indicator (fun _ ↦ p' i k) (s' i k) = p' i k :=
          Set.indicator_of_mem (Set.mem_singleton _) _
        rw [hself] at hle
        exact lt_of_lt_of_le hk hle
      have hs'_eq : s' i k = 1 := by
        by_contra hne
        have hzero : μ.real {s' i k} = 0 := by
          rw [show μ = Measure.dirac 1 from rfl, measureReal_def,
            Measure.dirac_apply' _ (measurableSet_singleton _),
            Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff, eq_comm] using hne),
            ENNReal.toReal_zero]
        linarith
      have hup := (hshift.2.2.2.1 i k).2
      rw [hsi_eq, hs'_eq] at hup
      have hmul : α * (1 / α ^ 2) = 1 / α := by field_simp [hαpos.ne']
      rw [hmul] at hup
      have h1_lt : 1 / α < 1 := (div_lt_one hαpos).mpr hα
      linarith
    · have hnot : s i ∉ ({1 / α ^ 2} : Set ℝ) := by simpa using hsi_eq
      rw [Set.indicator_of_notMem hnot] at hi
      exact lt_irrefl 0 hi

/-! ### Exponential and Pareto families (`prop exp_close`, `prop pareto_close`) -/

/-- Exponential distributions `Exp(λ)` and `Exp(λ')` with `0 < λ ≤ λ'` are
`(λ' / λ)`-close (`prop exp_close`). -/
theorem alphaClose_expMeasure {r r' : ℝ} (hr : 0 < r) (hrr' : r ≤ r') :
    AlphaClose (r' / r) (expMeasure r) (expMeasure r') := by
  have hr' : 0 < r' := lt_of_lt_of_le hr hrr'
  have hα : 1 ≤ r' / r := (one_le_div hr).mpr hrr'
  refine ⟨hα, fun x hx ↦ ⟨?_, ?_⟩⟩
  · have hmul_nonneg : 0 ≤ (r' / r) * x := mul_nonneg (by linarith) hx
    rw [TauCeti.Probability.measureReal_Ioi_expMeasure hr,
      TauCeti.Probability.measureReal_Ioi_expMeasure hr']
    simp only [hmul_nonneg, hx, ↓reduceIte]
    have h1 : r * ((r' / r) * x) = r' * x := by field_simp [hr.ne']
    rw [h1]
    calc
      (1 / (r' / r)) * rexp (-(r' * x)) ≤ 1 * rexp (-(r' * x)) := by
            gcongr
            exact (div_le_one (div_pos hr' hr)).mpr hα
      _ = rexp (-(r' * x)) := one_mul _
  · have hdiv_nonneg : 0 ≤ x / (r' / r) := div_nonneg hx (by linarith)
    rw [TauCeti.Probability.measureReal_Ioi_expMeasure hr,
      TauCeti.Probability.measureReal_Ioi_expMeasure hr']
    simp only [hx, hdiv_nonneg, ↓reduceIte]
    have hexp_le : r * (x / (r' / r)) ≤ r' * x := by
      have hrew : r * (x / (r' / r)) = (r * (r / r')) * x := by
        field_simp [hr.ne', hr'.ne']
      have hr2 : r * (r / r') ≤ r' := by
        calc
          r * (r / r') ≤ r' * 1 := by
                gcongr
                exact (div_le_one hr').mpr hrr'
          _ = r' := mul_one _
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hr2 hx
    calc
      rexp (-(r' * x)) ≤ rexp (-(r * (x / (r' / r)))) :=
            Real.exp_le_exp.mpr (neg_le_neg hexp_le)
      _ = 1 * rexp (-(r * (x / (r' / r)))) := (one_mul _).symm
      _ ≤ (r' / r) * rexp (-(r * (x / (r' / r)))) := by gcongr

/-- Tail probability of a Pareto distribution `Pareto(t, r)` for `t > 0, r > 0`. -/
lemma measureReal_Ioi_paretoMeasure {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (x : ℝ) :
    (paretoMeasure t r).real (Ioi x) = if x < t then 1 else (t / x) ^ r := by
  have : IsProbabilityMeasure (paretoMeasure t r) := isProbabilityMeasure_paretoMeasure ht hr
  rw [measureReal_Ioi_eq_one_sub_cdf, TauCeti.Probability.cdf_paretoMeasure_eq ht hr x]
  split_ifs <;> ring

/-- Pareto distributions `Pareto(m, β)` and `Pareto(m', β)` with `0 < m ≤ m'` and `β > 0`
are `(m' / m)`-close (`prop pareto_close`). -/
theorem alphaClose_paretoMeasure {m m' β : ℝ} (hm : 0 < m) (hmm' : m ≤ m') (hβ : 0 < β) :
    AlphaClose (m' / m) (paretoMeasure m β) (paretoMeasure m' β) := by
  have hm' : 0 < m' := lt_of_lt_of_le hm hmm'
  have hα : 1 ≤ m' / m := (one_le_div hm).mpr hmm'
  have hαpos : 0 < m' / m := by linarith
  refine ⟨hα, fun x hx ↦ ⟨?_, ?_⟩⟩
  · by_cases hx_lt : x < m'
    · rw [measureReal_Ioi_paretoMeasure hm' hβ x]
      simp only [hx_lt, ↓reduceIte]
      have hle1 : (paretoMeasure m β).real (Ioi ((m' / m) * x)) ≤ 1 := by
        have : IsProbabilityMeasure (paretoMeasure m β) := isProbabilityMeasure_paretoMeasure hm hβ
        exact measureReal_le_one
      calc
        (1 / (m' / m)) * (paretoMeasure m β).real (Ioi ((m' / m) * x))
            ≤ 1 * 1 := by
              gcongr
              exact (div_le_one hαpos).mpr hα
        _ = 1 := one_mul 1
    · have hm'_le : m' ≤ x := not_lt.mp hx_lt
      have hxpos : 0 < x := lt_of_lt_of_le hm' hm'_le
      have hmul_ge : m ≤ (m' / m) * x := by
        calc
          m ≤ m' := hmm'
          _ = 1 * m' := (one_mul _).symm
          _ ≤ (m' / m) * x := mul_le_mul hα hm'_le hm'.le hαpos.le
      rw [measureReal_Ioi_paretoMeasure hm hβ ((m' / m) * x),
        measureReal_Ioi_paretoMeasure hm' hβ x]
      simp only [not_lt.mpr hmul_ge, hx_lt, ↓reduceIte]
      have hbase_le : m / ((m' / m) * x) ≤ m' / x := by
        have hpos : 0 < (m' / m) * x := mul_pos hαpos hxpos
        rw [div_le_div_iff₀ hpos hxpos]
        calc
          m * x ≤ m' * x := mul_le_mul_of_nonneg_right hmm' hxpos.le
          _ ≤ m' * ((m' / m) * x) := by
                gcongr
                exact le_mul_of_one_le_left hxpos.le hα
      have hrpow_le : (m / ((m' / m) * x)) ^ β ≤ (m' / x) ^ β :=
        Real.rpow_le_rpow (by positivity) hbase_le hβ.le
      calc
        (1 / (m' / m)) * (m / ((m' / m) * x)) ^ β
            ≤ 1 * (m / ((m' / m) * x)) ^ β := by
              gcongr
              exact (div_le_one hαpos).mpr hα
        _ = (m / ((m' / m) * x)) ^ β := one_mul _
        _ ≤ (m' / x) ^ β := hrpow_le
  · by_cases hx_lt : x < m'
    · have hdiv_lt : x / (m' / m) < m := by
        rw [div_lt_iff₀ hαpos]
        calc
          x < m' := hx_lt
          _ = m * (m' / m) := by field_simp [hm.ne']
      rw [measureReal_Ioi_paretoMeasure hm' hβ x,
        measureReal_Ioi_paretoMeasure hm hβ (x / (m' / m))]
      simp only [hx_lt, hdiv_lt, ↓reduceIte, mul_one]
      exact hα
    · have hm'_le : m' ≤ x := not_lt.mp hx_lt
      have hxpos : 0 < x := lt_of_lt_of_le hm' hm'_le
      have hdiv_ge : m ≤ x / (m' / m) := by
        rw [le_div_iff₀ hαpos]
        have heq : m * (m' / m) = m' := by field_simp [hm.ne']
        rw [heq]
        exact hm'_le
      rw [measureReal_Ioi_paretoMeasure hm' hβ x,
        measureReal_Ioi_paretoMeasure hm hβ (x / (m' / m))]
      simp only [hx_lt, not_lt.mpr hdiv_ge, ↓reduceIte]
      have hratio : m / (x / (m' / m)) = m' / x := by
        field_simp [hm.ne', hm'.ne', hxpos.ne']
      rw [hratio]
      exact le_mul_of_one_le_left (by positivity) hα

/-- Varying the Pareto shape parameter (`0 < β < β'`) produces distributions that are not
`α`-close for any `α ≥ 1` (`subsec: measure-examples`). -/
theorem not_alphaClose_paretoMeasure_of_lt_shape {β β' : ℝ} (hβ : 0 < β) (hββ' : β < β') :
    ∀ α : ℝ, 1 ≤ α → ¬ AlphaClose α (paretoMeasure 1 β) (paretoMeasure 1 β') := by
  intro α hα hclose
  have hαpos : 0 < α := by linarith
  have hβ' : 0 < β' := lt_trans hβ hββ'
  have hdiff : 0 < β' - β := sub_pos.mpr hββ'
  let x : ℝ := max 2 (α ^ ((β + 1) / (β' - β)) + 1)
  have hx2 : 2 ≤ x := le_max_left _ _
  have hx1 : 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hαx1 : 1 ≤ α * x := one_le_mul_of_one_le_of_one_le hα hx1
  have hlow := hclose.lower_bound hxpos.le
  rw [measureReal_Ioi_paretoMeasure one_pos hβ (α * x),
    measureReal_Ioi_paretoMeasure one_pos hβ' x] at hlow
  simp only [not_lt.mpr hαx1, not_lt.mpr hx1, ↓reduceIte] at hlow
  have hrpow1 : (1 / (α * x)) ^ β = α ^ (-β) * x ^ (-β) := by
    rw [one_div, Real.inv_rpow (mul_nonneg hαpos.le hxpos.le),
      Real.mul_rpow hαpos.le hxpos.le, mul_inv,
      Real.rpow_neg hαpos.le, Real.rpow_neg hxpos.le]
  have hrpow2 : (1 / x) ^ β' = x ^ (-β') := by
    rw [one_div, Real.inv_rpow hxpos.le, Real.rpow_neg hxpos.le]
  rw [hrpow1, hrpow2] at hlow
  have hpow_gt : α ^ (β + 1) < x ^ (β' - β) := by
    have hgt : α ^ ((β + 1) / (β' - β)) < x := by
      have h1 : α ^ ((β + 1) / (β' - β)) < α ^ ((β + 1) / (β' - β)) + 1 := by linarith
      exact lt_of_lt_of_le h1 (le_max_right _ _)
    have hbase : 0 ≤ α ^ ((β + 1) / (β' - β)) := by positivity
    have hstep := Real.rpow_lt_rpow hbase hgt hdiff
    rw [← Real.rpow_mul hαpos.le, div_mul_cancel₀ _ hdiff.ne'] at hstep
    exact hstep
  have hcontra : x ^ (-β') < (1 / α) * (α ^ (-β) * x ^ (-β)) := by
    have h1 : (1 / α) * α ^ (-β) = α ^ (-(β + 1)) := by
      rw [one_div, ← Real.rpow_neg_one α, ← Real.rpow_add hαpos]
      congr 1
      ring
    rw [← mul_assoc, h1]
    have hx_split : x ^ (-β) = x ^ (β' - β) * x ^ (-β') := by
      rw [← Real.rpow_add hxpos]
      congr 1
      ring
    rw [hx_split, ← mul_assoc]
    have hgt_one : 1 < α ^ (-(β + 1)) * x ^ (β' - β) := by
      have hpos : 0 < α ^ (β + 1) := by positivity
      have hinv : α ^ (-(β + 1)) = (α ^ (β + 1))⁻¹ := Real.rpow_neg hαpos.le _
      rw [hinv, ← div_eq_inv_mul, one_lt_div hpos]
      exact hpow_gt
    calc
      x ^ (-β') = 1 * x ^ (-β') := (one_mul _).symm
      _ < (α ^ (-(β + 1)) * x ^ (β' - β)) * x ^ (-β') :=
            mul_lt_mul_of_pos_right hgt_one (by positivity)
  linarith

end Papers.arxiv_2504_10743

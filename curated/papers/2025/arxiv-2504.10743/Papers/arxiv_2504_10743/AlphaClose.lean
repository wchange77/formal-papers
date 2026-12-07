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

public import PaperLib.Probability.Cdf.LevyDistance
public import Mathlib.Probability.CDF

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Multiplicative Tail-Closeness Error Measure for Nonnegative Distributions

This module formalizes the multiplicative upper-tail error measure (`α`-closeness) introduced for
probability distributions over `ℝ≥0` and finite families thereof, together with its symmetry,
monotonicity, equality characterization at `α = 1`, multiplicative triangle inequality
(composition), and separation from the additive Lévy metric (`ProbabilityTheory.levyDist`).

## Main declarations

- `IsNonnegDist`: probability measures on `ℝ` assigning zero measure to `(-∞, 0)`.
- `AlphaClose`: `α`-closeness (`α ≥ 1`) between two distributions via multiplicative upper-tail
  bounds `(1 / α) * μ(Ioi (α * x)) ≤ ν(Ioi x) ≤ α * μ(Ioi (x / α))` for `x ≥ 0`.
- `AlphaCloseFamily`: pairwise `α`-closeness for indexed families of distributions.
- `alphaClose_symm`: symmetry of `α`-closeness.
- `alphaClose_mono`: monotonicity in `α`, and `alphaClose_one_iff`: `1`-closeness iff equality
  for nonnegative probability distributions.
- `alphaClose_trans`: multiplicative composition (`α₁`-close and `α₂`-close imply
  `(α₁ * α₂)`-close).
- `exists_levyClose_not_alphaClose`: arbitrarily small Lévy distance (`ProbabilityTheory.levyDist`)
  does not imply bounded `α`-closeness.

## Source correspondence

Corresponds to `arxiv-main.tex` (`arXiv:2504.10743v1`):

- `\label{def: dist_err}`: `AlphaClose`, `alphaClose_def`, `alphaClose_iff`.
- `\label{def: dist_err_family}`: `AlphaCloseFamily`, `alphaCloseFamily_iff`.
- `\label{lem: dist_sym}`: `alphaClose_symm`, `alphaClose_comm`.
- `\label{lem: dist_mono}`: `alphaClose_mono`, `alphaClose_one_iff`.
- `\label{lem: dist_comp}`: `alphaClose_trans`, `alphaCloseFamily_trans`.
- Section `\label{subsec: relation-distances}`: `exists_levyClose_not_alphaClose`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2504_10743

/-- A probability distribution on `ℝ` supported on `[0, ∞)` (i.e. assigning zero measure to
`(-∞, 0)`). -/
@[expose]
def IsNonnegDist (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Iio 0) = 0

lemma isNonnegDist_def (μ : Measure ℝ) :
    IsNonnegDist μ = (IsProbabilityMeasure μ ∧ μ (Iio 0) = 0) := rfl

@[simp]
lemma isNonnegDist_iff {μ : Measure ℝ} :
    IsNonnegDist μ ↔ IsProbabilityMeasure μ ∧ μ (Iio 0) = 0 := Iff.rfl

lemma IsNonnegDist.isProbabilityMeasure {μ : Measure ℝ} (h : IsNonnegDist μ) :
    IsProbabilityMeasure μ := h.1

lemma IsNonnegDist.measure_Iio_zero {μ : Measure ℝ} (h : IsNonnegDist μ) :
    μ (Iio 0) = 0 := h.2

/-- For a nonnegative probability distribution `μ`, `cdf μ x = 0` whenever `x < 0`. -/
lemma IsNonnegDist.cdf_eq_zero_of_neg {μ : Measure ℝ} (h : IsNonnegDist μ) {x : ℝ}
    (hx : x < 0) : cdf μ x = 0 := by
  have : IsProbabilityMeasure μ := h.1
  rw [cdf_eq_real]
  have hsub : Iic x ⊆ Iio 0 := fun y hy ↦ lt_of_le_of_lt hy hx
  have hzero : μ (Iic x) = 0 := measure_mono_null hsub h.2
  simp [measureReal_def, hzero]

/-- For any probability measure `μ` on `ℝ`, the upper tail `μ.real (Ioi x)` equals
`1 - cdf μ x`. -/
lemma measureReal_Ioi_eq_one_sub_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    μ.real (Ioi x) = 1 - cdf μ x := by
  rw [cdf_eq_real]
  have hcompl : Ioi x = (Iic x)ᶜ := by ext y; simp
  rw [hcompl, measureReal_compl measurableSet_Iic, probReal_univ]

/-- Upper tails `x ↦ μ.real (Ioi x)` are antitone on `ℝ`. -/
lemma measureReal_Ioi_anti (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Antitone (fun x : ℝ ↦ μ.real (Ioi x)) := by
  intro a b hab
  exact measureReal_mono (Ioi_subset_Ioi hab)

/-- Two probability distributions `μ, ν` on `ℝ` are `α`-close (`α ≥ 1`) when their upper tails
satisfy `(1 / α) * μ.real (Ioi (α * x)) ≤ ν.real (Ioi x) ≤ α * μ.real (Ioi (x / α))` for all
`x ≥ 0`. -/
@[expose]
def AlphaClose (α : ℝ) (μ ν : Measure ℝ) : Prop :=
  1 ≤ α ∧ ∀ x : ℝ, 0 ≤ x →
    (1 / α) * μ.real (Ioi (α * x)) ≤ ν.real (Ioi x) ∧
      ν.real (Ioi x) ≤ α * μ.real (Ioi (x / α))

lemma alphaClose_def (α : ℝ) (μ ν : Measure ℝ) :
    AlphaClose α μ ν = (1 ≤ α ∧ ∀ x : ℝ, 0 ≤ x →
      (1 / α) * μ.real (Ioi (α * x)) ≤ ν.real (Ioi x) ∧
        ν.real (Ioi x) ≤ α * μ.real (Ioi (x / α))) := rfl

lemma alphaClose_iff {α : ℝ} {μ ν : Measure ℝ} :
    AlphaClose α μ ν ↔ 1 ≤ α ∧ ∀ x : ℝ, 0 ≤ x →
      (1 / α) * μ.real (Ioi (α * x)) ≤ ν.real (Ioi x) ∧
        ν.real (Ioi x) ≤ α * μ.real (Ioi (x / α)) := Iff.rfl

lemma AlphaClose.one_le {α : ℝ} {μ ν : Measure ℝ} (h : AlphaClose α μ ν) : 1 ≤ α := h.1

lemma AlphaClose.lower_bound {α : ℝ} {μ ν : Measure ℝ} (h : AlphaClose α μ ν) {x : ℝ}
    (hx : 0 ≤ x) : (1 / α) * μ.real (Ioi (α * x)) ≤ ν.real (Ioi x) :=
  (h.2 x hx).1

lemma AlphaClose.upper_bound {α : ℝ} {μ ν : Measure ℝ} (h : AlphaClose α μ ν) {x : ℝ}
    (hx : 0 ≤ x) : ν.real (Ioi x) ≤ α * μ.real (Ioi (x / α)) :=
  (h.2 x hx).2

/-- Any distribution is `α`-close to itself for every `α ≥ 1`. -/
theorem alphaClose_refl (μ : Measure ℝ) [IsFiniteMeasure μ] {α : ℝ} (hα : 1 ≤ α) :
    AlphaClose α μ μ := by
  refine ⟨hα, fun x hx ↦ ⟨?_, ?_⟩⟩
  · have hαpos : 0 < α := by linarith
    have hle : x ≤ α * x := le_mul_of_one_le_left hx hα
    calc
      (1 / α) * μ.real (Ioi (α * x))
          ≤ 1 * μ.real (Ioi (α * x)) := by
            gcongr
            exact div_le_one_of_le₀ hα hαpos.le
      _ = μ.real (Ioi (α * x)) := one_mul _
      _ ≤ μ.real (Ioi x) := measureReal_Ioi_anti μ hle
  · have hle : x / α ≤ x := div_le_self hx hα
    calc
      μ.real (Ioi x) ≤ μ.real (Ioi (x / α)) := measureReal_Ioi_anti μ hle
      _ = 1 * μ.real (Ioi (x / α)) := (one_mul _).symm
      _ ≤ α * μ.real (Ioi (x / α)) := by gcongr

/-- Symmetry of `α`-closeness (`lem: dist_sym`). -/
theorem alphaClose_symm {α : ℝ} {μ ν : Measure ℝ} (h : AlphaClose α μ ν) :
    AlphaClose α ν μ := by
  have hα : 1 ≤ α := h.1
  have hαpos : 0 < α := by linarith
  refine ⟨hα, fun x' hx' ↦ ⟨?_, ?_⟩⟩
  · have hup := h.upper_bound (mul_nonneg hαpos.le hx')
    have hdiv : α * x' / α = x' := mul_div_cancel_left₀ x' hαpos.ne'
    rw [hdiv] at hup
    have hmul : (1 / α) * ν.real (Ioi (α * x')) ≤ (1 / α) * (α * μ.real (Ioi x')) := by
      gcongr
    have hcancel : (1 / α) * (α * μ.real (Ioi x')) = μ.real (Ioi x') := by
      field_simp [hαpos.ne']
    linarith
  · have hlow := h.lower_bound (div_nonneg hx' hαpos.le)
    have hmul' : α * (x' / α) = x' := mul_div_cancel₀ x' hαpos.ne'
    rw [hmul'] at hlow
    have hmul : α * ((1 / α) * μ.real (Ioi x')) ≤ α * ν.real (Ioi (x' / α)) := by
      gcongr
    have hcancel : α * ((1 / α) * μ.real (Ioi x')) = μ.real (Ioi x') := by
      field_simp [hαpos.ne']
    linarith

/-- Symmetry equivalence for `α`-closeness. -/
theorem alphaClose_comm {α : ℝ} {μ ν : Measure ℝ} :
    AlphaClose α μ ν ↔ AlphaClose α ν μ :=
  ⟨alphaClose_symm, alphaClose_symm⟩

/-- Monotonicity of `α`-closeness in the parameter `α` (`lem: dist_mono`, first part). -/
theorem alphaClose_mono {α α' : ℝ} {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    (h : AlphaClose α μ ν) (hα' : α ≤ α') : AlphaClose α' μ ν := by
  have hα1 : 1 ≤ α := h.1
  have hαpos : 0 < α := by linarith
  have hα'nonneg : 0 ≤ α' := by linarith
  refine ⟨hα1.trans hα', fun x hx ↦ ⟨?_, ?_⟩⟩
  · have h1 : (1 / α') ≤ (1 / α) := one_div_le_one_div_of_le hαpos hα'
    have h2 : μ.real (Ioi (α' * x)) ≤ μ.real (Ioi (α * x)) :=
      measureReal_Ioi_anti μ (mul_le_mul_of_nonneg_right hα' hx)
    calc
      (1 / α') * μ.real (Ioi (α' * x))
          ≤ (1 / α) * μ.real (Ioi (α' * x)) := by gcongr
      _ ≤ (1 / α) * μ.real (Ioi (α * x)) := by gcongr
      _ ≤ ν.real (Ioi x) := h.lower_bound hx
  · have h2 : μ.real (Ioi (x / α)) ≤ μ.real (Ioi (x / α')) :=
      measureReal_Ioi_anti μ (div_le_div_of_nonneg_left hx hαpos hα')
    calc
      ν.real (Ioi x) ≤ α * μ.real (Ioi (x / α)) := h.upper_bound hx
      _ ≤ α' * μ.real (Ioi (x / α)) := by gcongr
      _ ≤ α' * μ.real (Ioi (x / α')) := by gcongr

/-- Nonnegative probability distributions are `1`-close if and only if they are identical
(`lem: dist_mono`, second part). -/
theorem alphaClose_one_iff {μ ν : Measure ℝ} (hμ : IsNonnegDist μ) (hν : IsNonnegDist ν) :
    AlphaClose 1 μ ν ↔ μ = ν := by
  have : IsProbabilityMeasure μ := hμ.1
  have : IsProbabilityMeasure ν := hν.1
  constructor
  · intro h
    refine Measure.eq_of_cdf _ _ ?_
    ext x
    by_cases hx : 0 ≤ x
    · have hlow := h.lower_bound hx
      have hup := h.upper_bound hx
      simp only [one_mul, div_one] at hlow hup
      have htail : μ.real (Ioi x) = ν.real (Ioi x) := le_antisymm hlow hup
      rw [measureReal_Ioi_eq_one_sub_cdf, measureReal_Ioi_eq_one_sub_cdf] at htail
      linarith
    · push Not at hx
      rw [hμ.cdf_eq_zero_of_neg hx, hν.cdf_eq_zero_of_neg hx]
  · intro heq
    subst heq
    exact alphaClose_refl μ le_rfl

/-- Multiplicative composition ("triangle inequality") for `α`-closeness (`lem: dist_comp`). -/
theorem alphaClose_trans {α₁ α₂ : ℝ} {μ₁ μ₂ μ₃ : Measure ℝ}
    (h12 : AlphaClose α₁ μ₁ μ₂) (h23 : AlphaClose α₂ μ₂ μ₃) :
    AlphaClose (α₁ * α₂) μ₁ μ₃ := by
  have h1 : 1 ≤ α₁ := h12.1
  have h2 : 1 ≤ α₂ := h23.1
  have h2pos : 0 < α₂ := by linarith
  refine ⟨one_le_mul_of_one_le_of_one_le h1 h2, fun x hx ↦ ⟨?_, ?_⟩⟩
  · have ha := h23.lower_bound hx
    have hb := h12.lower_bound (mul_nonneg h2pos.le hx)
    have hmul : (1 / α₂) * ((1 / α₁) * μ₁.real (Ioi (α₁ * (α₂ * x)))) ≤
        (1 / α₂) * μ₂.real (Ioi (α₂ * x)) := by gcongr
    have hcalc : (1 / (α₁ * α₂)) * μ₁.real (Ioi ((α₁ * α₂) * x)) =
        (1 / α₂) * ((1 / α₁) * μ₁.real (Ioi (α₁ * (α₂ * x)))) := by
      rw [mul_assoc, mul_comm α₁ α₂]
      ring
    rw [hcalc]
    exact hmul.trans ha
  · have ha := h23.upper_bound hx
    have hb := h12.upper_bound (div_nonneg hx h2pos.le)
    have hmul : α₂ * μ₂.real (Ioi (x / α₂)) ≤ α₂ * (α₁ * μ₁.real (Ioi ((x / α₂) / α₁))) := by
      gcongr
    have hcalc : α₁ * α₂ * μ₁.real (Ioi (x / (α₁ * α₂))) =
        α₂ * (α₁ * μ₁.real (Ioi ((x / α₂) / α₁))) := by
      rw [div_div, mul_comm α₂ α₁]
      ring
    rw [hcalc]
    exact ha.trans hmul

/-- Pairwise `α`-closeness for two indexed families of distributions (`def: dist_err_family`). -/
@[expose]
def AlphaCloseFamily {J : Type*} (α : ℝ) (μ ν : J → Measure ℝ) : Prop :=
  ∀ j : J, AlphaClose α (μ j) (ν j)

lemma alphaCloseFamily_def {J : Type*} (α : ℝ) (μ ν : J → Measure ℝ) :
    AlphaCloseFamily α μ ν = (∀ j : J, AlphaClose α (μ j) (ν j)) := rfl

@[simp]
lemma alphaCloseFamily_iff {J : Type*} {α : ℝ} {μ ν : J → Measure ℝ} :
    AlphaCloseFamily α μ ν ↔ ∀ j : J, AlphaClose α (μ j) (ν j) := Iff.rfl

theorem alphaCloseFamily_symm {J : Type*} {α : ℝ} {μ ν : J → Measure ℝ}
    (h : AlphaCloseFamily α μ ν) : AlphaCloseFamily α ν μ :=
  fun j ↦ alphaClose_symm (h j)

theorem alphaCloseFamily_mono {J : Type*} {α α' : ℝ} {μ ν : J → Measure ℝ}
    [∀ j, IsFiniteMeasure (μ j)] (h : AlphaCloseFamily α μ ν) (hα' : α ≤ α') :
    AlphaCloseFamily α' μ ν :=
  fun j ↦ alphaClose_mono (h j) hα'

theorem alphaCloseFamily_trans {J : Type*} {α₁ α₂ : ℝ} {μ₁ μ₂ μ₃ : J → Measure ℝ}
    (h12 : AlphaCloseFamily α₁ μ₁ μ₂) (h23 : AlphaCloseFamily α₂ μ₂ μ₃) :
    AlphaCloseFamily (α₁ * α₂) μ₁ μ₃ :=
  fun j ↦ alphaClose_trans (h12 j) (h23 j)

/-! ### Relation to the Lévy metric (`subsec: relation-distances`) -/

/-- Separation between the Lévy metric (`ProbabilityTheory.levyDist`) and `α`-closeness
(`subsec: relation-distances`): for any `ε ∈ (0, 1]` and `M ≥ 1`, the distributions `δ₁` and
`(1 - ε) δ₁ + ε δ_M` have Lévy distance at most `ε`, yet are not `α`-close for any `α < M`. -/
theorem exists_levyClose_not_alphaClose {ε M : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hM : 1 ≤ M) :
    ∃ μ ν : Measure ℝ, IsNonnegDist μ ∧ IsNonnegDist ν ∧
      ProbabilityTheory.levyDist μ ν ≤ ε ∧ ∀ α : ℝ, 1 ≤ α → α < M → ¬ AlphaClose α μ ν := by
  let μ : Measure ℝ := ENNReal.ofReal (1 - ε) • Measure.dirac 1 +
    ENNReal.ofReal ε • Measure.dirac M
  let ν : Measure ℝ := Measure.dirac 1
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have h1 : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
    have hadd : μ univ = ENNReal.ofReal (1 - ε) * (Measure.dirac (1 : ℝ) univ) +
        ENNReal.ofReal ε * (Measure.dirac M univ) := rfl
    rw [hadd, measure_univ, measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add h1 hε0.le]
    norm_num
  have hμ_nonneg : IsNonnegDist μ := by
    refine ⟨hμ_prob, ?_⟩
    have h1lt : ¬ (1 : ℝ) < 0 := by norm_num
    have hMlt : ¬ M < 0 := not_lt.mpr (by linarith)
    simp [μ, Measure.dirac_apply', h1lt, hMlt]
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hν_nonneg : IsNonnegDist ν := by
    refine ⟨hν_prob, ?_⟩
    have h1lt : ¬ (1 : ℝ) < 0 := by norm_num
    simp [ν, Measure.dirac_apply', h1lt]
  have hcdf_ν : ∀ y : ℝ, cdf ν y = if 1 ≤ y then 1 else 0 := by
    intro y
    rw [cdf_eq_real]
    by_cases hy : 1 ≤ y
    · simp [ν, measureReal_def, Measure.dirac_apply', hy]
    · simp [ν, measureReal_def, Measure.dirac_apply', hy]
  refine ⟨μ, ν, hμ_nonneg, hν_nonneg, ?_, ?_⟩
  · rw [ProbabilityTheory.levyDist_symm]
    refine ProbabilityTheory.levyDist_le_of_forall_cdf_nonneg hε0.le fun x ↦ ⟨?_, ?_⟩
    · have hcdf_μ : cdf μ x =
          (1 - ε) * (if 1 ≤ x then 1 else 0) + ε * (if M ≤ x then 1 else 0) := by
        rw [cdf_eq_real]
        simp only [μ, measureReal_def, add_apply, smul_apply, smul_eq_mul]
        rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
          Measure.dirac_apply' _ measurableSet_Iic,
          Measure.dirac_apply' _ measurableSet_Iic]
        simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1),
          ENNReal.toReal_ofReal hε0.le, Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
        by_cases hx1 : 1 ≤ x <;> by_cases hxM : M ≤ x <;> simp [hx1, hxM]
      rw [hcdf_ν (x - ε), hcdf_μ]
      split_ifs with hxe hx1 hxM <;> linarith
    · have hcdf_μ : cdf μ x ≤ 1 := cdf_le_one μ x
      rw [hcdf_ν (x + ε)]
      split_ifs with hxe
      · linarith
      · have hxlt1 : x < 1 := by linarith
        have hxltM : x < M := lt_of_lt_of_le hxlt1 hM
        have hμ0 : cdf μ x = 0 := by
          rw [cdf_eq_real]
          have hsub1 : ¬ (1 : ℝ) ≤ x := not_le.mpr hxlt1
          have hsubM : ¬ M ≤ x := not_le.mpr hxltM
          simp [μ, measureReal_def, Measure.dirac_apply', hsub1, hsubM]
        linarith
  · intro α hα1 hαM hclose
    have hαpos : 0 < α := by linarith
    have hlow := (alphaClose_symm hclose).upper_bound hαpos.le
    have hdiv : α / α = 1 := div_self hαpos.ne'
    rw [hdiv] at hlow
    have hν0 : ν.real (Ioi 1) = 0 := by
      simp [ν, measureReal_def, Measure.dirac_apply']
    have hμ_ge : ε ≤ μ.real (Ioi α) := by
      simp only [μ, measureReal_def, add_apply, smul_apply, smul_eq_mul]
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
        Measure.dirac_apply' _ measurableSet_Ioi,
        Measure.dirac_apply' _ measurableSet_Ioi]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1),
        ENNReal.toReal_ofReal hε0.le, Set.indicator_apply, Set.mem_Ioi, Pi.one_apply]
      have h1_not : ¬ α < 1 := not_lt.mpr hα1
      simp [h1_not, hαM]
    rw [hν0, mul_zero] at hlow
    linarith

end Papers.arxiv_2504_10743

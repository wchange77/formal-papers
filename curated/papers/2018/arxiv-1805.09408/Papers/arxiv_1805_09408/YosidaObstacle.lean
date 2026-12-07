module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iván Ramírez, Gonzalo Galiano, Emanuele
   Schiavi, "Non-convex non-local flows for saliency detection", arXiv:1805.09408 (v1),
   https://arxiv.org/abs/1805.09408. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Yosida
public import Papers.arxiv_1805_09408.VariationalModel

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Obstacle Subdifferential, Yosida Approximants, and Nonlocal Integration by Parts

This module formalizes the bilateral $[0, 1]$-obstacle subdifferential, its decomposition via
maximal monotone graphs $\beta$ and $\gamma$, their Yosida approximants $\beta_r, \gamma_r$,
the characteristic multiplier representation $u \chi_0 + (u - 1) \chi_1$, and the nonlocal
integration-by-parts and sign inequalities from Sections 2.3 and 3.1 of Ramírez, Galiano, and
Schiavi (`arXiv:1805.09408v1`).

## Main declarations

* `Papers.arxiv_1805_09408.subdifferential_indicator_unit_eq_normalCone`,
  `Papers.arxiv_1805_09408.mem_subdifferential_indicator_unit_iff`: exact formula for
  $\partial \mathcal{I}_{[0, 1]}$ in terms of `VariationalAnalysis.convexNormalCone`.
* `Papers.arxiv_1805_09408.betaGraph`, `Papers.arxiv_1805_09408.gammaGraph`,
  `Papers.arxiv_1805_09408.isMaximalMonotone_betaGraph`,
  `Papers.arxiv_1805_09408.isMaximalMonotone_gammaGraph`,
  `Papers.arxiv_1805_09408.subdifferential_indicator_unit_eq_beta_add_gamma`: maximal monotone
  graphs $\beta, \gamma \subset \mathbb{R} \times \mathbb{R}$ and the decomposition
  $\partial \mathcal{I}_{[0, 1]}(s) = \beta(s) + \gamma(s - 1)$.
* `Papers.arxiv_1805_09408.yosidaApprox_betaGraph`,
  `Papers.arxiv_1805_09408.yosidaApprox_gammaGraph`,
  `Papers.arxiv_1805_09408.chiZero`, `Papers.arxiv_1805_09408.chiOne`,
  `Papers.arxiv_1805_09408.yosidaPenalty`: closed-form Yosida approximants
  $\beta_r, \gamma_r$, Lagrange-multiplier representation, and pointwise sign bounds.
* `Papers.arxiv_1805_09408.integral_semiImplicitNonlocalFlux_mul_eq`,
  `Papers.arxiv_1805_09408.integral_nonlocalFlux_mul_eq`,
  `Papers.arxiv_1805_09408.integral_nonlocalFlux_mul_negPart_nonneg`,
  `Papers.arxiv_1805_09408.integral_nonlocalFlux_mul_sub_one_posPart_nonpos`:
  nonlocal Green integration-by-parts identities and positivity bounds for $u^-$, $(u-1)^+$,
  and $u$.

## Source correspondence (`arXiv:1805.09408v1`, `arxiv.tex`)

* Section 2.3 (`arxiv.tex:357–373`): `subdifferential_indicator_unit_zero`,
  `subdifferential_indicator_unit_Ioo`, `subdifferential_indicator_unit_one`,
  `subdifferential_indicator_unit_notMem`, `mem_subdifferential_indicator_unit_iff`.
* Section 3.1 (`arxiv.tex:467–535`, Eq. (9)): `betaGraph`, `gammaGraph`,
  `isMaximalMonotone_betaGraph`, `isMaximalMonotone_gammaGraph`,
  `subdifferential_indicator_unit_eq_beta_add_gamma`, `yosidaApprox_betaGraph`,
  `yosidaApprox_gammaGraph`, `chiZero`, `chiOne`, `yosidaPenalty`, `yosidaPenalty_eq_chi`.
* Section 3.1 (`arxiv.tex:561–575`, Eq. (12)): `integral_nonlocalFlux_mul_eq`,
  `integral_nonlocalFlux_mul_negPart_nonneg`, `integral_nonlocalFlux_mul_sub_one_posPart_nonpos`.

## Formalization notes

* In Section 3.1 (`arxiv.tex:513`), the second Yosida approximant term following Eq. (9) is printed
  as $\gamma_r(u(t,x)) = \frac{1}{r}(u(t,x) - 1)\chi_1(t,x)$, omitting the $-1$ shift inside
  $\gamma_r$; the actual shift matching Eq. (9) (`arxiv.tex:502`) is $\gamma_r(u(t,x) - 1)$
  (`yosidaPenalty_eq_add_yosidaApprox`).
-/

public section

noncomputable section

namespace Papers.arxiv_1805_09408

open MeasureTheory Set
open scoped ENNReal

/-! ### 1. Bilateral Obstacle Subdifferential and Maximal Monotone Graphs -/

section SubdifferentialAndYosida

/-- On `ℝ`, the subdifferential of the extended-real indicator of `[0, 1]` equals the convex
normal cone `VariationalAnalysis.convexNormalCone (Set.Icc 0 1)`. -/
theorem subdifferential_indicator_unit_eq_normalCone :
    TauCeti.subdifferential (innerₗ ℝ) (MonotoneOperator.indicatorEReal (Set.Icc (0 : ℝ) 1)) =
      VariationalAnalysis.convexNormalCone (Set.Icc (0 : ℝ) 1) :=
  MonotoneOperator.subdifferential_indicatorEReal_eq_convexNormalCone _

/-- At `s = 0`, the subdifferential `∂I_[0,1](0)` equals `(-∞, 0]`. -/
theorem subdifferential_indicator_unit_zero :
    TauCeti.subdifferential (innerₗ ℝ)
      (MonotoneOperator.indicatorEReal (Set.Icc (0 : ℝ) 1)) (0 : ℝ) = Set.Iic 0 := by
  rw [subdifferential_indicator_unit_eq_normalCone]
  ext v
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  simp only [Set.mem_Icc, le_refl, zero_le_one, and_self, true_and, sub_zero,
    Real.inner_apply, Set.mem_Iic]
  refine ⟨fun hv ↦ ?_, fun hv y hy ↦ mul_nonpos_of_nonpos_of_nonneg hv hy.1⟩
  simpa using hv 1 ⟨zero_le_one, le_rfl⟩

/-- On the open interior `(0, 1)`, the subdifferential `∂I_[0,1](s)` equals `{0}`. -/
theorem subdifferential_indicator_unit_Ioo {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    TauCeti.subdifferential (innerₗ ℝ)
      (MonotoneOperator.indicatorEReal (Set.Icc (0 : ℝ) 1)) s = {0} := by
  rw [subdifferential_indicator_unit_eq_normalCone]
  ext v
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  simp only [Set.mem_Icc, hs0.le, hs1.le, and_self, true_and, Real.inner_apply,
    Set.mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, fun hv y _ ↦ by simp [hv]⟩
  have h0 := hv 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hv 1 ⟨zero_le_one, le_rfl⟩
  rw [zero_sub] at h0
  nlinarith

/-- At `s = 1`, the subdifferential `∂I_[0,1](1)` equals `[0, +∞)`. -/
theorem subdifferential_indicator_unit_one :
    TauCeti.subdifferential (innerₗ ℝ)
      (MonotoneOperator.indicatorEReal (Set.Icc (0 : ℝ) 1)) (1 : ℝ) = Set.Ici 0 := by
  rw [subdifferential_indicator_unit_eq_normalCone]
  ext v
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  simp only [Set.mem_Icc, zero_le_one, le_refl, and_self, true_and, Real.inner_apply,
    Set.mem_Ici]
  refine ⟨fun hv ↦ ?_, fun hv y hy ↦ mul_nonpos_of_nonneg_of_nonpos hv (sub_nonpos.mpr hy.2)⟩
  have h0 := hv 0 ⟨le_rfl, zero_le_one⟩
  linarith

/-- Outside `[0, 1]`, the subdifferential `∂I_[0,1](s)` is empty. -/
theorem subdifferential_indicator_unit_notMem {s : ℝ} (hs : s ∉ Set.Icc (0 : ℝ) 1) :
    TauCeti.subdifferential (innerₗ ℝ)
      (MonotoneOperator.indicatorEReal (Set.Icc (0 : ℝ) 1)) s = ∅ := by
  rw [subdifferential_indicator_unit_eq_normalCone]
  exact VariationalAnalysis.convexNormalCone_of_notMem hs

/-- Combined piecewise membership characterization for `∂I_[0,1]`. -/
theorem mem_subdifferential_indicator_unit_iff {s v : ℝ} :
    v ∈ TauCeti.subdifferential (innerₗ ℝ)
      (MonotoneOperator.indicatorEReal (Set.Icc (0 : ℝ) 1)) s ↔
      (s = 0 ∧ v ≤ 0) ∨ (0 < s ∧ s < 1 ∧ v = 0) ∨ (s = 1 ∧ 0 ≤ v) := by
  by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
  · rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · rw [subdifferential_indicator_unit_zero, Set.mem_Iic]
      constructor
      · intro hv; exact Or.inl ⟨rfl, hv⟩
      · rintro (⟨_, hv⟩ | ⟨h0, _⟩ | ⟨h1, _⟩)
        · exact hv
        · exact absurd h0 (lt_irrefl 0)
        · norm_num at h1
    · rcases eq_or_lt_of_le hs.2 with rfl | hs1
      · rw [subdifferential_indicator_unit_one, Set.mem_Ici]
        constructor
        · intro hv; exact Or.inr (Or.inr ⟨rfl, hv⟩)
        · rintro (⟨h0, _⟩ | ⟨_, hlt, _⟩ | ⟨_, hv⟩)
          · norm_num at h0
          · exact absurd hlt (lt_irrefl 1)
          · exact hv
      · rw [subdifferential_indicator_unit_Ioo hs0 hs1, Set.mem_singleton_iff]
        constructor
        · intro hv; exact Or.inr (Or.inl ⟨hs0, hs1, hv⟩)
        · rintro (⟨rfl, _⟩ | ⟨_, _, hv⟩ | ⟨rfl, _⟩)
          · exact absurd hs0 (lt_irrefl 0)
          · exact hv
          · exact absurd hs1 (lt_irrefl 1)
  · rw [subdifferential_indicator_unit_notMem hs]
    simp only [Set.mem_empty_iff_false, false_iff]
    rintro (⟨rfl, _⟩ | ⟨h0, h1, _⟩ | ⟨rfl, _⟩)
    · exact hs ⟨le_rfl, zero_le_one⟩
    · exact hs ⟨h0.le, h1.le⟩
    · exact hs ⟨zero_le_one, le_rfl⟩

/-- Lower-obstacle maximal monotone graph `β = N_{[0, ∞)}`. -/
def betaGraph (s : ℝ) : Set ℝ :=
  VariationalAnalysis.convexNormalCone (Set.Ici (0 : ℝ)) s

/-- Definitional formula for `betaGraph`. -/
theorem betaGraph_def (s : ℝ) :
    betaGraph s = VariationalAnalysis.convexNormalCone (Set.Ici (0 : ℝ)) s := (rfl)

/-- Upper-obstacle maximal monotone graph `γ = N_{(-∞, 0]}`. -/
def gammaGraph (s : ℝ) : Set ℝ :=
  VariationalAnalysis.convexNormalCone (Set.Iic (0 : ℝ)) s

/-- Definitional formula for `gammaGraph`. -/
theorem gammaGraph_def (s : ℝ) :
    gammaGraph s = VariationalAnalysis.convexNormalCone (Set.Iic (0 : ℝ)) s := (rfl)

/-- `betaGraph` is maximally monotone on `ℝ`. -/
theorem isMaximalMonotone_betaGraph : MonotoneOperator.IsMaximalMonotone betaGraph :=
  MonotoneOperator.isMaximalMonotone_convexNormalCone
    ⟨0, Set.mem_Ici.mpr le_rfl⟩ isClosed_Ici (convex_Ici 0)

/-- `gammaGraph` is maximally monotone on `ℝ`. -/
theorem isMaximalMonotone_gammaGraph : MonotoneOperator.IsMaximalMonotone gammaGraph :=
  MonotoneOperator.isMaximalMonotone_convexNormalCone
    ⟨0, Set.mem_Iic.mpr le_rfl⟩ isClosed_Iic (convex_Iic 0)

theorem betaGraph_neg {s : ℝ} (hs : s < 0) : betaGraph s = ∅ := by
  rw [betaGraph_def]
  exact VariationalAnalysis.convexNormalCone_of_notMem (by simp [hs])

theorem betaGraph_zero : betaGraph 0 = Set.Iic 0 := by
  rw [betaGraph_def]
  ext v
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  simp only [Set.mem_Ici, le_refl, true_and, sub_zero, Real.inner_apply, Set.mem_Iic]
  refine ⟨fun hv ↦ ?_, fun hv y hy ↦ mul_nonpos_of_nonpos_of_nonneg hv hy⟩
  simpa using hv 1 zero_le_one

theorem betaGraph_pos {s : ℝ} (hs : 0 < s) : betaGraph s = {0} := by
  rw [betaGraph_def]
  ext v
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  simp only [Set.mem_Ici, hs.le, true_and, Real.inner_apply, Set.mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, fun hv y _ ↦ by simp [hv]⟩
  have h0 := hv 0 le_rfl
  have h2 := hv (2 * s) (by linarith)
  nlinarith

theorem mem_betaGraph_iff {s v : ℝ} :
    v ∈ betaGraph s ↔ (s = 0 ∧ v ≤ 0) ∨ (0 < s ∧ v = 0) := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [betaGraph_neg hs]
    simp [hs.ne, hs.not_gt]
  · rw [betaGraph_zero]
    simp
  · rw [betaGraph_pos hs]
    simp [hs, hs.ne']

theorem gammaGraph_neg {s : ℝ} (hs : s < 0) : gammaGraph s = {0} := by
  rw [gammaGraph_def]
  ext v
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  simp only [Set.mem_Iic, hs.le, true_and, Real.inner_apply, Set.mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, fun hv y _ ↦ by simp [hv]⟩
  have h0 := hv 0 le_rfl
  have h2 := hv (2 * s) (by linarith)
  nlinarith

theorem gammaGraph_zero : gammaGraph 0 = Set.Ici 0 := by
  rw [gammaGraph_def]
  ext v
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  simp only [Set.mem_Iic, le_refl, true_and, sub_zero, Real.inner_apply, Set.mem_Ici]
  refine ⟨fun hv ↦ ?_, fun hv y hy ↦ mul_nonpos_of_nonneg_of_nonpos hv hy⟩
  have h := hv (-1) (by norm_num)
  linarith

theorem gammaGraph_pos {s : ℝ} (hs : 0 < s) : gammaGraph s = ∅ := by
  rw [gammaGraph_def]
  exact VariationalAnalysis.convexNormalCone_of_notMem (by simp [hs])

theorem mem_gammaGraph_iff {s v : ℝ} :
    v ∈ gammaGraph s ↔ (s < 0 ∧ v = 0) ∨ (s = 0 ∧ 0 ≤ v) := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [gammaGraph_neg hs]
    simp [hs, hs.ne]
  · rw [gammaGraph_zero]
    simp
  · rw [gammaGraph_pos hs]
    simp [not_lt_of_gt hs, hs.ne']

/-- Exact decomposition `∂I_[0,1](s) = β(s) + γ(s - 1)`. -/
theorem subdifferential_indicator_unit_eq_beta_add_gamma :
    TauCeti.subdifferential (innerₗ ℝ) (MonotoneOperator.indicatorEReal (Set.Icc (0 : ℝ) 1)) =
      MonotoneOperator.opAdd betaGraph (fun s ↦ gammaGraph (s - 1)) := by
  funext s
  ext w
  rw [mem_subdifferential_indicator_unit_iff, MonotoneOperator.mem_opAdd_iff]
  simp only [mem_betaGraph_iff, mem_gammaGraph_iff]
  constructor
  · rintro (⟨rfl, hw⟩ | ⟨hs0, hs1, rfl⟩ | ⟨rfl, hw⟩)
    · exact ⟨w, Or.inl ⟨rfl, hw⟩, 0, Or.inl ⟨by norm_num, rfl⟩, add_zero w⟩
    · exact ⟨0, Or.inr ⟨hs0, rfl⟩, 0, Or.inl ⟨by linarith, rfl⟩, zero_add 0⟩
    · exact ⟨0, Or.inr ⟨zero_lt_one, rfl⟩, w, Or.inr ⟨sub_self 1, hw⟩, zero_add w⟩
  · rintro ⟨u, (⟨rfl, hu⟩ | ⟨hs0, rfl⟩), v, (⟨hs1, rfl⟩ | ⟨hs1, hv⟩), rfl⟩
    · exact Or.inl ⟨rfl, by simpa using hu⟩
    · norm_num at hs1
    · exact Or.inr (Or.inl ⟨hs0, by linarith, by ring⟩)
    · exact Or.inr (Or.inr ⟨by linarith, by simpa using hv⟩)

/-- Exact resolvent of `betaGraph`: `J_{r β}(s) = max s 0` for `r > 0`. -/
theorem resolvent_betaGraph {r : ℝ} (hr : 0 < r) (s : ℝ) :
    MonotoneOperator.resolvent betaGraph r s = max s 0 := by
  symm
  rw [isMaximalMonotone_betaGraph.eq_resolvent_iff_mem hr, smul_eq_mul, mem_betaGraph_iff]
  rcases le_or_gt s 0 with hs | hs
  · left
    rw [max_eq_right hs, sub_zero]
    exact ⟨rfl, mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hr).le hs⟩
  · right
    rw [max_eq_left hs.le, sub_self, mul_zero]
    exact ⟨hs, rfl⟩

/-- Exact resolvent of `gammaGraph`: `J_{r γ}(s) = min s 0` for `r > 0`. -/
theorem resolvent_gammaGraph {r : ℝ} (hr : 0 < r) (s : ℝ) :
    MonotoneOperator.resolvent gammaGraph r s = min s 0 := by
  symm
  rw [isMaximalMonotone_gammaGraph.eq_resolvent_iff_mem hr, smul_eq_mul, mem_gammaGraph_iff]
  rcases lt_or_ge s 0 with hs | hs
  · left
    rw [min_eq_left hs.le, sub_self, mul_zero]
    exact ⟨hs, rfl⟩
  · right
    rw [min_eq_right hs, sub_zero]
    exact ⟨rfl, mul_nonneg (inv_pos.mpr hr).le hs⟩

/-- Closed-form Yosida approximant `β_r(s) = -max (-s) 0 / r`. -/
theorem yosidaApprox_betaGraph {r : ℝ} (hr : 0 < r) (s : ℝ) :
    MonotoneOperator.yosidaApprox betaGraph r s = -(max (-s) 0) / r := by
  rw [MonotoneOperator.yosidaApprox_apply, resolvent_betaGraph hr, smul_eq_mul]
  rcases le_or_gt s 0 with hs | hs
  · rw [max_eq_right hs, sub_zero, max_eq_left (neg_nonneg.mpr hs), neg_neg, div_eq_inv_mul]
  · rw [max_eq_left hs.le, sub_self, mul_zero, max_eq_right (neg_nonpos.mpr hs.le), neg_zero,
      zero_div]

/-- Piecewise branch form of `β_r(s)`. -/
theorem yosidaApprox_betaGraph_ite {r : ℝ} (hr : 0 < r) (s : ℝ) :
    MonotoneOperator.yosidaApprox betaGraph r s = if s ≤ 0 then s / r else 0 := by
  rw [yosidaApprox_betaGraph hr]
  split_ifs with hs
  · rw [max_eq_left (neg_nonneg.mpr hs), neg_neg]
  · push Not at hs
    rw [max_eq_right (neg_nonpos.mpr hs.le), neg_zero, zero_div]

/-- Closed-form Yosida approximant `γ_r(s) = max s 0 / r`. -/
theorem yosidaApprox_gammaGraph {r : ℝ} (hr : 0 < r) (s : ℝ) :
    MonotoneOperator.yosidaApprox gammaGraph r s = max s 0 / r := by
  rw [MonotoneOperator.yosidaApprox_apply, resolvent_gammaGraph hr, smul_eq_mul]
  rcases lt_or_ge s 0 with hs | hs
  · rw [min_eq_left hs.le, sub_self, mul_zero, max_eq_right hs.le, zero_div]
  · rw [min_eq_right hs, sub_zero, max_eq_left hs, div_eq_inv_mul]

/-- Piecewise branch form of `γ_r(s)`. -/
theorem yosidaApprox_gammaGraph_ite {r : ℝ} (hr : 0 < r) (s : ℝ) :
    MonotoneOperator.yosidaApprox gammaGraph r s = if s < 0 then 0 else s / r := by
  rw [yosidaApprox_gammaGraph hr]
  split_ifs with hs
  · rw [max_eq_right hs.le, zero_div]
  · push Not at hs
    rw [max_eq_left hs]

end SubdifferentialAndYosida

/-! ### 2. Characteristic Multipliers and Penalized Obstacle Term -/

section ObstacleMultipliers

/-- Indicator `χ₀` of `{x | u x ≤ 0} = X \ {x | u x > 0}`. -/
def chiZero {X : Type*} (u : X → ℝ) (x : X) : ℝ :=
  Set.indicator {y | u y ≤ 0} (fun _ ↦ 1) x

/-- Definitional formula for `chiZero`. -/
theorem chiZero_def {X : Type*} (u : X → ℝ) :
    chiZero u = Set.indicator {y | u y ≤ 0} (fun _ ↦ 1) := (rfl)

/-- Pointwise evaluation of `chiZero`. -/
@[simp, grind =]
theorem chiZero_apply {X : Type*} (u : X → ℝ) (x : X) :
    chiZero u x = if u x ≤ 0 then 1 else 0 := (rfl)

/-- Indicator `χ₁` of `{x | 1 ≤ u x} = X \ {x | u x < 1}`. -/
def chiOne {X : Type*} (u : X → ℝ) (x : X) : ℝ :=
  Set.indicator {y | 1 ≤ u y} (fun _ ↦ 1) x

/-- Definitional formula for `chiOne`. -/
theorem chiOne_def {X : Type*} (u : X → ℝ) :
    chiOne u = Set.indicator {y | 1 ≤ u y} (fun _ ↦ 1) := (rfl)

/-- Pointwise evaluation of `chiOne`. -/
@[simp, grind =]
theorem chiOne_apply {X : Type*} (u : X → ℝ) (x : X) :
    chiOne u x = if 1 ≤ u x then 1 else 0 := (rfl)

/-- Combined Yosida obstacle penalty `(1 / r) * (-max (-s) 0 + max (s - 1) 0)` (`eq:yosida`). -/
def yosidaPenalty (r s : ℝ) : ℝ :=
  (1 / r) * (-(max (-s) 0) + max (s - 1) 0)

/-- Definitional formula for `yosidaPenalty`. -/
theorem yosidaPenalty_def (r : ℝ) :
    yosidaPenalty r = fun s ↦ (1 / r) * (-(max (-s) 0) + max (s - 1) 0) := (rfl)

/-- Pointwise evaluation of `yosidaPenalty`. -/
@[simp, grind =]
theorem yosidaPenalty_apply (r s : ℝ) :
    yosidaPenalty r s = (1 / r) * (-(max (-s) 0) + max (s - 1) 0) := (rfl)

/-- Pointwise identity `u χ₀ = -u⁻`. -/
theorem mul_chiZero_eq_neg_negPart {X : Type*} (u : X → ℝ) (x : X) :
    u x * chiZero u x = -(max (-u x) 0) := by
  rw [chiZero_apply]
  split_ifs with h
  · rw [mul_one, max_eq_left (neg_nonneg.mpr h), neg_neg]
  · push Not at h
    rw [mul_zero, max_eq_right (neg_nonpos.mpr h.le), neg_zero]

/-- Pointwise identity `(u - 1) χ₁ = (u - 1)⁺`. -/
theorem sub_one_mul_chiOne_eq_posPart {X : Type*} (u : X → ℝ) (x : X) :
    (u x - 1) * chiOne u x = max (u x - 1) 0 := by
  rw [chiOne_apply]
  split_ifs with h
  · rw [mul_one, max_eq_left (sub_nonneg.mpr h)]
  · push Not at h
    rw [mul_zero, max_eq_right (sub_nonpos.mpr h.le)]

/-- Orthogonality `χ₀(u) χ₁(u) = 0`. -/
theorem chiZero_mul_chiOne {X : Type*} (u : X → ℝ) (x : X) :
    chiZero u x * chiOne u x = 0 := by
  rw [chiZero_apply, chiOne_apply]
  split_ifs with h0 h1
  · linarith
  · simp
  · simp
  · simp

/-- Pointwise orthogonality `χ₁(u) u⁻ = 0`. -/
theorem chiOne_mul_negPart {X : Type*} (u : X → ℝ) (x : X) :
    chiOne u x * max (-u x) 0 = 0 := by
  rw [chiOne_apply]
  split_ifs with h
  · rw [max_eq_right (by linarith), mul_zero]
  · simp

/-- Orthogonality `χ₀(u) (u - 1)⁺ = 0`. -/
theorem chiZero_mul_sub_one_posPart {X : Type*} (u : X → ℝ) (x : X) :
    chiZero u x * max (u x - 1) 0 = 0 := by
  rw [chiZero_apply]
  split_ifs with h
  · rw [max_eq_right (by linarith), mul_zero]
  · simp

/-- `yosidaPenalty r s = β_r(s) + γ_r(s - 1)` for `r > 0`. -/
theorem yosidaPenalty_eq_add_yosidaApprox {r : ℝ} (hr : 0 < r) (s : ℝ) :
    yosidaPenalty r s =
      MonotoneOperator.yosidaApprox betaGraph r s +
        MonotoneOperator.yosidaApprox gammaGraph r (s - 1) := by
  rw [yosidaPenalty_apply, yosidaApprox_betaGraph hr, yosidaApprox_gammaGraph hr]
  ring

/-- `yosidaPenalty r (u x) = (1 / r) * (u x * chiZero u x + (u x - 1) * chiOne u x)`
in terms of `chiZero` and `chiOne`. -/
theorem yosidaPenalty_eq_chi {X : Type*} (r : ℝ) (u : X → ℝ) (x : X) :
    yosidaPenalty r (u x) = (1 / r) * (u x * chiZero u x + (u x - 1) * chiOne u x) := by
  rw [yosidaPenalty_apply, mul_chiZero_eq_neg_negPart, sub_one_mul_chiOne_eq_posPart]

/-- Testing `yosidaPenalty` against `-s⁻` isolates `(1 / r) * (s⁻)²`. -/
theorem yosidaPenalty_mul_neg_negPart (r s : ℝ) :
    yosidaPenalty r s * (-max (-s) 0) = (1 / r) * (max (-s) 0) ^ 2 := by
  rw [yosidaPenalty_apply]
  have hcross : max (s - 1) 0 * max (-s) 0 = 0 := by
    rcases le_or_gt s 0 with hs | hs
    · rw [max_eq_right (by linarith : s - 1 ≤ 0), zero_mul]
    · rw [max_eq_right (by linarith : -s ≤ 0), mul_zero]
  calc (1 / r) * (-(max (-s) 0) + max (s - 1) 0) * (-max (-s) 0)
      = (1 / r) * ((max (-s) 0) ^ 2 - max (s - 1) 0 * max (-s) 0) := by ring
    _ = (1 / r) * (max (-s) 0) ^ 2 := by rw [hcross, sub_zero]

/-- Testing `yosidaPenalty` against `(s - 1)⁺` isolates `(1 / r) * ((s - 1)⁺)²`
for `r > 0`. -/
theorem yosidaPenalty_mul_sub_one_posPart (r s : ℝ) :
    yosidaPenalty r s * max (s - 1) 0 = (1 / r) * (max (s - 1) 0) ^ 2 := by
  rw [yosidaPenalty_apply]
  have hcross : max (-s) 0 * max (s - 1) 0 = 0 := by
    rcases le_or_gt s 0 with hs | hs
    · rw [max_eq_right (by linarith : s - 1 ≤ 0), mul_zero]
    · rw [max_eq_right (by linarith : -s ≤ 0), zero_mul]
  calc (1 / r) * (-(max (-s) 0) + max (s - 1) 0) * max (s - 1) 0
      = (1 / r) * (-(max (-s) 0 * max (s - 1) 0) + (max (s - 1) 0) ^ 2) := by ring
    _ = (1 / r) * (max (s - 1) 0) ^ 2 := by rw [hcross, neg_zero, zero_add]

/-- Testing `yosidaPenalty` against `s` is always nonnegative for `r ≥ 0`. -/
theorem yosidaPenalty_mul_self_nonneg {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    0 ≤ yosidaPenalty r s * s := by
  rw [yosidaPenalty_apply, mul_assoc]
  refine mul_nonneg (by positivity) ?_
  rcases le_or_gt s 0 with hs0 | hs0
  · rw [max_eq_left (neg_nonneg.mpr hs0), max_eq_right (by linarith), neg_neg, add_zero]
    exact mul_self_nonneg s
  · rcases le_or_gt s 1 with hs1 | hs1
    · rw [max_eq_right (neg_nonpos.mpr hs0.le), max_eq_right (sub_nonpos.mpr hs1)]
      norm_num
    · rw [max_eq_right (neg_nonpos.mpr hs0.le), max_eq_left (by linarith), neg_zero, zero_add]
      exact mul_nonneg (by linarith) hs0.le

end ObstacleMultipliers

/-! ### 3. Nonlocal Integration by Parts and Positivity Bounds -/

section NonlocalIntegrationByParts

variable {X : Type*} [MeasurableSpace X]

/-- Pointwise `MemLp` preservation for `u⁻ = x ↦ max (-u x) 0` without finite-measure hypotheses. -/
theorem memLp_negPart {μ : Measure X} {u : X → ℝ} (hu : MemLp u 2 μ) :
    MemLp (fun x ↦ max (-u x) 0) 2 μ := by
  have h0 : MemLp (fun _ : X ↦ (0 : ℝ)) 2 μ := by
    simpa only [zero_mul] using hu.const_mul (0 : ℝ)
  exact hu.neg.sup h0

/-- Pointwise `MemLp` preservation for `(u - 1)⁺ = x ↦ max (u x - 1) 0` without finite-measure
hypotheses, since `0 ≤ max (s - 1) 0 ≤ |s|`. -/
theorem memLp_sub_one_posPart {μ : Measure X} {u : X → ℝ} (hu : MemLp u 2 μ) :
    MemLp (fun x ↦ max (u x - 1) 0) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ max (u x - 1) 0) μ :=
    ((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable
      hu.aestronglyMeasurable
  refine hu.norm.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
  rcases le_or_gt (u x) 1 with h | h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    exact abs_nonneg _
  · rw [max_eq_left (sub_nonneg.mpr h.le), abs_of_nonneg (by linarith)]
    linarith

/-- Pointwise bridge between `nonlocalFlux` and `TauCeti.PDE.nonlocalOperator`. -/
theorem nonlocalFlux_eq_neg_nonlocalOperator (μ : Measure X) (w : X → X → ℝ) (ε p : ℝ)
    (u : X → ℝ) (x : X) :
    nonlocalFlux μ w ε p u x =
      -(TauCeti.PDE.nonlocalOperator μ
        (fun a b ↦ w a b * ((u b - u a) ^ 2 + ε ^ 2) ^ ((p - 2) / 2)) u x) := by
  rw [nonlocalFlux_apply, TauCeti.PDE.nonlocalOperator_apply, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [diffKernel_apply]
  ring

/-- Pointwise monotonicity inequality `0 ≤ (a - b) * (φ a - φ b)` for any monotone map `φ`. -/
theorem sub_mul_sub_nonneg_of_monotone {φ : ℝ → ℝ} (hφ : Monotone φ) (a b : ℝ) :
    0 ≤ (a - b) * (φ a - φ b) := by
  rcases le_total a b with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hφ h))
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hφ h))

/-- Pointwise anti-monotonicity inequality `(a - b) * (ψ a - ψ b) ≤ 0` for any antitone map `ψ`. -/
theorem sub_mul_sub_nonpos_of_antitone {ψ : ℝ → ℝ} (hψ : Antitone ψ) (a b : ℝ) :
    (a - b) * (ψ a - ψ b) ≤ 0 := by
  rcases le_total a b with h | h
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr (hψ h))
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr (hψ h))

/-- Semi-implicit nonlocal Green integration by parts:
when `w` is symmetric and `(x, y) ↦ w x y * \tilde k_{ε,p}(u y - u x, v y - v x) * g x` is
`(μ ⊗ μ)`-integrable, `x ↦ \tilde K_{ε,p}(u, v)(x) * g(x)` is integrable and equals
`-1/2 ∫∫ w(x,y) \tilde k_{ε,p}(u(y)-u(x), v(y)-v(x)) (g(y) - g(x)) d(μ ⊗ μ)`. -/
theorem integral_semiImplicitNonlocalFlux_mul_eq {μ : Measure X} [SigmaFinite μ]
    {w : X → X → ℝ} (hw_symm : ∀ x y, w x y = w y x) (ε p : ℝ) {u v g : X → ℝ}
    (hF : Integrable (fun z : X × X ↦
      w z.1 z.2 * semiImplicitKernel ε p (u z.2 - u z.1) (v z.2 - v z.1) * g z.1) (μ.prod μ)) :
    Integrable (fun x ↦ semiImplicitNonlocalFlux μ w ε p u v x * g x) μ ∧
      ∫ x, semiImplicitNonlocalFlux μ w ε p u v x * g x ∂μ =
        -(1 / 2 : ℝ) * ∫ z : X × X,
          w z.1 z.2 * semiImplicitKernel ε p (u z.2 - u z.1) (v z.2 - v z.1) *
            (g z.2 - g z.1) ∂(μ.prod μ) := by
  let F : X × X → ℝ := fun z ↦
    w z.1 z.2 * semiImplicitKernel ε p (u z.2 - u z.1) (v z.2 - v z.1) * g z.1
  let G : X × X → ℝ := fun z ↦
    w z.1 z.2 * semiImplicitKernel ε p (u z.2 - u z.1) (v z.2 - v z.1) * g z.2
  have hG_eq : G = fun z ↦ -F z.swap := by
    ext ⟨x, y⟩
    simp only [G, F, Prod.swap_prod_mk, hw_symm y x,
      show u x - u y = -(u y - u x) by ring, show v x - v y = -(v y - v x) by ring,
      semiImplicitKernel_neg_left, semiImplicitKernel_neg_right]
    ring
  have hG : Integrable G (μ.prod μ) := hG_eq ▸ hF.swap.neg
  have hG_int : ∫ z, G z ∂(μ.prod μ) = -∫ z, F z ∂(μ.prod μ) := by
    rw [hG_eq, integral_neg, integral_prod_swap]
  have hdiff : (fun z : X × X ↦
      w z.1 z.2 * semiImplicitKernel ε p (u z.2 - u z.1) (v z.2 - v z.1) * (g z.2 - g z.1)) =
      fun z ↦ G z - F z := by
    ext z
    dsimp only [F, G]
    ring
  have hslice : (fun x ↦ semiImplicitNonlocalFlux μ w ε p u v x * g x) =
      fun x ↦ ∫ y, F (x, y) ∂μ := by
    ext x
    rw [semiImplicitNonlocalFlux_apply, ← integral_mul_const]
  refine ⟨hslice ▸ hF.integral_prod_left, ?_⟩
  rw [hslice, ← integral_prod F hF, hdiff, integral_sub hG hF, hG_int]
  ring

/-- Nonlocal Green integration by parts for `nonlocalFlux`. -/
theorem integral_nonlocalFlux_mul_eq {μ : Measure X} [SigmaFinite μ]
    {w : X → X → ℝ} (hw_symm : ∀ x y, w x y = w y x) (ε p : ℝ) {u g : X → ℝ}
    (hF : Integrable (fun z : X × X ↦
      w z.1 z.2 * diffKernel ε p (u z.2 - u z.1) * g z.1) (μ.prod μ)) :
    Integrable (fun x ↦ nonlocalFlux μ w ε p u x * g x) μ ∧
      ∫ x, nonlocalFlux μ w ε p u x * g x ∂μ =
        -(1 / 2 : ℝ) * ∫ z : X × X,
          w z.1 z.2 * diffKernel ε p (u z.2 - u z.1) * (g z.2 - g z.1) ∂(μ.prod μ) := by
  simpa only [← semiImplicitNonlocalFlux_self, ← semiImplicitKernel_self] using
    integral_semiImplicitNonlocalFlux_mul_eq hw_symm ε p (u := u) (v := u) (g := g)
      (by simpa only [← semiImplicitKernel_self] using hF)

/-- General positivity bound: `0 ≤ ∫ K̃(u, v) g dμ` whenever `g` is antitone in `v`
(i.e. `(v y - v x) * (g y - g x) ≤ 0`). -/
theorem integral_semiImplicitNonlocalFlux_mul_nonneg_of_antitone {μ : Measure X} [SigmaFinite μ]
    {w : X → X → ℝ} (hw_symm : ∀ x y, w x y = w y x) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (ε p : ℝ) {u v g : X → ℝ}
    (hF : Integrable (fun z : X × X ↦
      w z.1 z.2 * semiImplicitKernel ε p (u z.2 - u z.1) (v z.2 - v z.1) * g z.1) (μ.prod μ))
    (hanti : ∀ x y, (v y - v x) * (g y - g x) ≤ 0) :
    0 ≤ ∫ x, semiImplicitNonlocalFlux μ w ε p u v x * g x ∂μ := by
  rw [(integral_semiImplicitNonlocalFlux_mul_eq hw_symm ε p hF).2]
  refine mul_nonneg_of_nonpos_of_nonpos (by norm_num) (integral_nonpos fun z ↦ ?_)
  rw [mul_assoc]
  exact mul_nonpos_of_nonneg_of_nonpos (hw_nonneg z.1 z.2)
    (semiImplicitKernel_sub_mul_nonpos_of_mul_nonpos ε p (u z.2 - u z.1) (hanti z.1 z.2))

/-- General nonpositivity bound: `∫ K̃(u, v) g dμ ≤ 0` whenever `g` is monotone in `v`
(i.e. `0 ≤ (v y - v x) * (g y - g x)`). -/
theorem integral_semiImplicitNonlocalFlux_mul_nonpos_of_monotone {μ : Measure X} [SigmaFinite μ]
    {w : X → X → ℝ} (hw_symm : ∀ x y, w x y = w y x) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (ε p : ℝ) {u v g : X → ℝ}
    (hF : Integrable (fun z : X × X ↦
      w z.1 z.2 * semiImplicitKernel ε p (u z.2 - u z.1) (v z.2 - v z.1) * g z.1) (μ.prod μ))
    (hmono : ∀ x y, 0 ≤ (v y - v x) * (g y - g x)) :
    ∫ x, semiImplicitNonlocalFlux μ w ε p u v x * g x ∂μ ≤ 0 := by
  rw [(integral_semiImplicitNonlocalFlux_mul_eq hw_symm ε p hF).2]
  refine mul_nonpos_of_nonpos_of_nonneg (by norm_num) (integral_nonneg fun z ↦ ?_)
  rw [mul_assoc]
  exact mul_nonneg (hw_nonneg z.1 z.2)
    (semiImplicitKernel_sub_mul_nonneg_of_mul_nonneg ε p (u z.2 - u z.1) (hmono z.1 z.2))

/-- Nonnegativity `0 ≤ ∫ K̃_{ε,p}(u, v) v⁻ dμ` under product integrability. -/
theorem integral_semiImplicitNonlocalFlux_mul_negPart_nonneg_of_integrable
    {μ : Measure X} [SigmaFinite μ] {w : X → X → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (ε p : ℝ) {u v : X → ℝ}
    (hF : Integrable (fun z : X × X ↦ w z.1 z.2 *
      semiImplicitKernel ε p (u z.2 - u z.1) (v z.2 - v z.1) * max (-v z.1) 0) (μ.prod μ)) :
    0 ≤ ∫ x, semiImplicitNonlocalFlux μ w ε p u v x * max (-v x) 0 ∂μ := by
  refine integral_semiImplicitNonlocalFlux_mul_nonneg_of_antitone hw_symm hw_nonneg ε p hF
    fun x y ↦ sub_mul_sub_nonpos_of_antitone (ψ := fun t : ℝ ↦ max (-t) 0)
      (fun a b hab ↦ max_le_max_right 0 (neg_le_neg hab)) (v y) (v x)

/-- Nonnegativity `0 ≤ ∫ K̃_{ε,p}(u, v) v⁻ dμ` on finite measure spaces for `0 < ε`, `p ≤ 2`. -/
theorem integral_semiImplicitNonlocalFlux_mul_negPart_nonneg
    {μ : Measure X} [IsFiniteMeasure μ] {w : X → X → ℝ} {Mw : ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_meas : AEStronglyMeasurable (Function.uncurry w) (μ.prod μ))
    (hw_bdd : ∀ x y, |w x y| ≤ Mw) {ε p : ℝ} (hε : 0 < ε) (hp : p ≤ 2)
    {u v : X → ℝ} (hu_meas : AEStronglyMeasurable u μ) (hv : MemLp v 2 μ) :
    0 ≤ ∫ x, semiImplicitNonlocalFlux μ w ε p u v x * max (-v x) 0 ∂μ :=
  integral_semiImplicitNonlocalFlux_mul_negPart_nonneg_of_integrable hw_symm hw_nonneg ε p
    (integrable_prod_semiImplicitKernel_mul hw_meas hw_bdd hε hp hu_meas hv (memLp_negPart hv))

/-- Nonnegativity of the nonlocal obstacle pairing:
`0 ≤ ∫ K_{ε,p}(u) u⁻ dμ` under product integrability (arbitrary `p > 0`). -/
theorem integral_nonlocalFlux_mul_negPart_nonneg_of_integrable
    {μ : Measure X} [SigmaFinite μ] {w : X → X → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (ε p : ℝ) {u : X → ℝ}
    (hF : Integrable (fun z : X × X ↦
      w z.1 z.2 * diffKernel ε p (u z.2 - u z.1) * max (-u z.1) 0) (μ.prod μ)) :
    0 ≤ ∫ x, nonlocalFlux μ w ε p u x * max (-u x) 0 ∂μ := by
  simpa only [← semiImplicitNonlocalFlux_self] using
    integral_semiImplicitNonlocalFlux_mul_negPart_nonneg_of_integrable hw_symm hw_nonneg ε p
      (by simpa only [← semiImplicitKernel_self] using hF)

/-- Nonnegativity of the nonlocal obstacle pairing on finite measure spaces:
`0 ≤ ∫ K_{ε,p}(u) u⁻ dμ` on finite measure spaces for `0 < ε`, `p ≤ 2`, `u ∈ L²(μ)`. -/
theorem integral_nonlocalFlux_mul_negPart_nonneg
    {μ : Measure X} [IsFiniteMeasure μ] {w : X → X → ℝ} {Mw : ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_meas : AEStronglyMeasurable (Function.uncurry w) (μ.prod μ))
    (hw_bdd : ∀ x y, |w x y| ≤ Mw) {ε p : ℝ} (hε : 0 < ε) (hp : p ≤ 2)
    {u : X → ℝ} (hu : MemLp u 2 μ) :
    0 ≤ ∫ x, nonlocalFlux μ w ε p u x * max (-u x) 0 ∂μ := by
  simpa only [← semiImplicitNonlocalFlux_self] using
    integral_semiImplicitNonlocalFlux_mul_negPart_nonneg hw_symm hw_nonneg hw_meas hw_bdd hε hp
      hu.aestronglyMeasurable hu

/-- Upper-obstacle diffusion sign bound: `∫ K̃_{ε,p}(u, v) (v - 1)⁺ dμ ≤ 0`
under product integrability. -/
theorem integral_semiImplicitNonlocalFlux_mul_sub_one_posPart_nonpos_of_integrable
    {μ : Measure X} [SigmaFinite μ] {w : X → X → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (ε p : ℝ) {u v : X → ℝ}
    (hF : Integrable (fun z : X × X ↦ w z.1 z.2 *
      semiImplicitKernel ε p (u z.2 - u z.1) (v z.2 - v z.1) * max (v z.1 - 1) 0) (μ.prod μ)) :
    ∫ x, semiImplicitNonlocalFlux μ w ε p u v x * max (v x - 1) 0 ∂μ ≤ 0 := by
  refine integral_semiImplicitNonlocalFlux_mul_nonpos_of_monotone hw_symm hw_nonneg ε p hF
    fun x y ↦ sub_mul_sub_nonneg_of_monotone (φ := fun t : ℝ ↦ max (t - 1) 0)
      (fun a b hab ↦ max_le_max_right 0 (sub_le_sub_right hab 1)) (v y) (v x)

/-- Upper-obstacle diffusion sign bound: `∫ K̃_{ε,p}(u, v) (v - 1)⁺ dμ ≤ 0` on finite measure
spaces for `0 < ε`, `p ≤ 2`. -/
theorem integral_semiImplicitNonlocalFlux_mul_sub_one_posPart_nonpos
    {μ : Measure X} [IsFiniteMeasure μ] {w : X → X → ℝ} {Mw : ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_meas : AEStronglyMeasurable (Function.uncurry w) (μ.prod μ))
    (hw_bdd : ∀ x y, |w x y| ≤ Mw) {ε p : ℝ} (hε : 0 < ε) (hp : p ≤ 2)
    {u v : X → ℝ} (hu_meas : AEStronglyMeasurable u μ) (hv : MemLp v 2 μ) :
    ∫ x, semiImplicitNonlocalFlux μ w ε p u v x * max (v x - 1) 0 ∂μ ≤ 0 :=
  integral_semiImplicitNonlocalFlux_mul_sub_one_posPart_nonpos_of_integrable hw_symm hw_nonneg ε p
    (integrable_prod_semiImplicitKernel_mul hw_meas hw_bdd hε hp hu_meas hv
      (memLp_sub_one_posPart hv))

/-- Upper-obstacle diffusion sign bound: `∫ K_{ε,p}(u) (u - 1)⁺ dμ ≤ 0` under product
integrability (arbitrary `p > 0`). -/
theorem integral_nonlocalFlux_mul_sub_one_posPart_nonpos_of_integrable
    {μ : Measure X} [SigmaFinite μ] {w : X → X → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (ε p : ℝ) {u : X → ℝ}
    (hF : Integrable (fun z : X × X ↦
      w z.1 z.2 * diffKernel ε p (u z.2 - u z.1) * max (u z.1 - 1) 0) (μ.prod μ)) :
    ∫ x, nonlocalFlux μ w ε p u x * max (u x - 1) 0 ∂μ ≤ 0 := by
  simpa only [← semiImplicitNonlocalFlux_self] using
    integral_semiImplicitNonlocalFlux_mul_sub_one_posPart_nonpos_of_integrable hw_symm hw_nonneg ε p
      (by simpa only [← semiImplicitKernel_self] using hF)

/-- Upper-obstacle diffusion sign bound: `∫ K_{ε,p}(u) (u - 1)⁺ dμ ≤ 0` on finite measure
spaces for `0 < ε`, `p ≤ 2`, `u ∈ L²(μ)`. -/
theorem integral_nonlocalFlux_mul_sub_one_posPart_nonpos
    {μ : Measure X} [IsFiniteMeasure μ] {w : X → X → ℝ} {Mw : ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_meas : AEStronglyMeasurable (Function.uncurry w) (μ.prod μ))
    (hw_bdd : ∀ x y, |w x y| ≤ Mw) {ε p : ℝ} (hε : 0 < ε) (hp : p ≤ 2)
    {u : X → ℝ} (hu : MemLp u 2 μ) :
    ∫ x, nonlocalFlux μ w ε p u x * max (u x - 1) 0 ∂μ ≤ 0 := by
  simpa only [← semiImplicitNonlocalFlux_self] using
    integral_semiImplicitNonlocalFlux_mul_sub_one_posPart_nonpos hw_symm hw_nonneg hw_meas hw_bdd
      hε hp hu.aestronglyMeasurable hu

/-- Dissipativity `∫ K̃_{ε,p}(u, v) v dμ ≤ 0` under product integrability. -/
theorem integral_semiImplicitNonlocalFlux_mul_self_nonpos_of_integrable
    {μ : Measure X} [SigmaFinite μ] {w : X → X → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (ε p : ℝ) {u v : X → ℝ}
    (hF : Integrable (fun z : X × X ↦
      w z.1 z.2 * semiImplicitKernel ε p (u z.2 - u z.1) (v z.2 - v z.1) * v z.1) (μ.prod μ)) :
    ∫ x, semiImplicitNonlocalFlux μ w ε p u v x * v x ∂μ ≤ 0 :=
  integral_semiImplicitNonlocalFlux_mul_nonpos_of_monotone hw_symm hw_nonneg ε p hF
    fun _ _ ↦ mul_self_nonneg _

/-- Dissipativity `∫ K_{ε,p}(u) u dμ ≤ 0` under product integrability. -/
theorem integral_nonlocalFlux_mul_self_nonpos_of_integrable
    {μ : Measure X} [SigmaFinite μ] {w : X → X → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (ε p : ℝ) {u : X → ℝ}
    (hF : Integrable (fun z : X × X ↦
      w z.1 z.2 * diffKernel ε p (u z.2 - u z.1) * u z.1) (μ.prod μ)) :
    ∫ x, nonlocalFlux μ w ε p u x * u x ∂μ ≤ 0 := by
  simpa only [← semiImplicitNonlocalFlux_self] using
    integral_semiImplicitNonlocalFlux_mul_self_nonpos_of_integrable hw_symm hw_nonneg ε p
      (by simpa only [← semiImplicitKernel_self] using hF)

end NonlocalIntegrationByParts

end Papers.arxiv_1805_09408

end

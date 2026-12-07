module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiwei Liu and Tianping Chen, "Consensus Problems in Networks of Agents under Nonlinear Protocols
with Directed Interaction Topology", arXiv:0804.3628v1 (2008-04-22),
https://arxiv.org/abs/0804.3628. Original paper copyright (c) 2008 Xiwei Liu and Tianping Chen,
licensed under Creative Commons Attribution 3.0 Unported (CC BY 3.0)
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Order.Monotone

/-!
# Lyapunov Potential Functions for Nonlinear Consensus Protocols

This module formalizes the integral potential and shifted Bregman-type weighted Lyapunov potential
for monotone and strictly increasing scalar consensus protocols `h : ℝ → ℝ`:

$$V_c(x) = \sum_{i \in V} \xi_i \int_c^{x_i} (h(s) - h(c))\,ds.$$

The monotonicity, convexity, local Lipschitz regularity, radial coercivity (compact sublevel sets),
absolute continuity along differentiable curves with bounded velocity, and almost-everywhere chain
rule are proved without assuming continuity of `h`, while classical Fréchet and scalar derivatives
are proved under `Continuous h`.

## Main declarations (`namespace Papers.«arxiv-0804.3628»`)

* `scalarPotential`: `∫ s in c..u, (h s - h c)`, with `scalarPotential_def`,
  `scalarPotential_self`, `scalarPotential_sub_eq`, `scalarPotential_eq_integral_sub`, and
  `scalarPotential_eq_zero_sub`.
* `scalarPotential_nonneg`, `scalarPotential_sub_ge_mul`, `scalarPotential_le_mul_abs`,
  `lipschitzOnWith_scalarPotential`, `continuous_scalarPotential`: convexity, bounds, local
  Lipschitz continuity, and continuity for arbitrary `Monotone h`.
* `scalarPotential_ge_sq_of_mul_le`, `scalarPotential_ge_sq_of_chord_lb`: quadratic lower bound
  `(α / 2) * (u - c)^2 ≤ scalarPotential h c u` under a chord lower bound.
* `absolutelyContinuousOnInterval_scalarPotential_comp`, `ae_hasDerivAt_scalarPotential_comp`,
  `ae_deriv_scalarPotential_comp`: absolute continuity and almost-everywhere chain rule along curves
  with bounded derivative on `Set.Icc a b` for arbitrary `Monotone h`.
* `scalarPotential_eq_zero_iff`, `scalarPotential_linear_lower_bound`: positivity away from `c`
  and linear coercivity for arbitrary `StrictMono h`.
* `hasDerivAt_scalarPotential`: classical derivative when `Continuous h`.
* `weightedPotential`: `∑ i, ξ i * scalarPotential h c (x i)` on `V → ℝ`, with
  `weightedPotential_def`, `weightedPotential_const`, `weightedPotential_eq_sub`,
  `weightedPotential_nonneg`, `weightedPotential_eq_zero_iff`, `continuous_weightedPotential`,
  `isCompact_sublevel_weightedPotential`, `hasFDerivAt_weightedPotential`,
  `hasDerivWithinAt_weightedPotential_comp`,
  `absolutelyContinuousOnInterval_weightedPotential_comp`,
  `ae_hasDerivAt_weightedPotential_comp`, and `ae_deriv_weightedPotential_comp`.

## Source correspondence

* `chent.tex` (`arXiv:0804.3628v1`, Section III.C):
  * Definition of the integral Lyapunov function `V(x) = ∑ i, ξ i * ∫_{0}^{x_i} h(s) ds` (Eq. (8))
    and its shifted form `V_c(x) = ∑ i, ξ i * ∫_{c}^{x_i} (h(s) - h(c)) ds` around a general
    agreement level `c`: `scalarPotential`, `weightedPotential`, `weightedPotential_eq_sub`.
  * Nonnegativity, radial unboundedness (compact sublevel sets), and zero-set characterization
    used in the proof of Theorem 1: `weightedPotential_nonneg`, `weightedPotential_eq_zero_iff`,
    `isCompact_sublevel_weightedPotential`.
  * Differentiation along trajectories (generalized to possibly discontinuous monotone `h` via
    absolute continuity and a.e. differentiability, plus classical derivatives for continuous `h`):
    `hasDerivAt_scalarPotential`, `hasFDerivAt_weightedPotential`,
    `absolutelyContinuousOnInterval_weightedPotential_comp`, `ae_deriv_weightedPotential_comp`.
  * Remark 3 secant lower bound `(h(w₁) - h(w₂)) / (w₁ - w₂) ≥ α`:
    `scalarPotential_ge_sq_of_chord_lb`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_0804_3628

section ScalarPotential

/-- Shifted scalar potential `∫ s in c..u, (h s - h c)` associated with a protocol `h : ℝ → ℝ`
and reference value `c : ℝ`. -/
noncomputable def scalarPotential (h : ℝ → ℝ) (c u : ℝ) : ℝ :=
  ∫ s in c..u, (h s - h c)

/-- Definitional formula for `scalarPotential`. -/
theorem scalarPotential_def (h : ℝ → ℝ) (c u : ℝ) :
    scalarPotential h c u = ∫ s in c..u, (h s - h c) := by rfl

@[simp]
theorem scalarPotential_self (h : ℝ → ℝ) (c : ℝ) :
    scalarPotential h c c = 0 := by
  simp [scalarPotential_def]

/-- Difference of shifted scalar potentials expressed as a single interval integral. -/
theorem scalarPotential_sub_eq {h : ℝ → ℝ} {c u v : ℝ}
    (hu : IntervalIntegrable h volume c u) (hv : IntervalIntegrable h volume c v) :
    scalarPotential h c v - scalarPotential h c u = ∫ s in u..v, (h s - h c) := by
  simp only [scalarPotential_def]
  exact intervalIntegral.integral_interval_sub_left
    (hv.sub intervalIntegrable_const) (hu.sub intervalIntegrable_const)

/-- Expansion of `scalarPotential h c u` as `(∫ s in c..u, h s) - h c * (u - c)`. -/
theorem scalarPotential_eq_integral_sub {h : ℝ → ℝ} {c u : ℝ}
    (hu : IntervalIntegrable h volume c u) :
    scalarPotential h c u = (∫ s in c..u, h s) - h c * (u - c) := by
  rw [scalarPotential_def, intervalIntegral.integral_sub hu intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- Relation between the shifted scalar potential around `c` and the unshifted integral from `0`. -/
theorem scalarPotential_eq_zero_sub {h : ℝ → ℝ} {c u : ℝ}
    (hc : IntervalIntegrable h volume 0 c) (hu : IntervalIntegrable h volume 0 u) :
    scalarPotential h c u =
      (∫ s in (0 : ℝ)..u, h s) - (∫ s in (0 : ℝ)..c, h s) - h c * (u - c) := by
  rw [scalarPotential_eq_integral_sub (hc.symm.trans hu),
    intervalIntegral.integral_interval_sub_left hu hc]

end ScalarPotential

section MonotoneScalar

/-- For any monotone function `h : ℝ → ℝ`, `scalarPotential h c u` is nonnegative for all `c` and
`u`. -/
theorem scalarPotential_nonneg {h : ℝ → ℝ} (hh : Monotone h) (c u : ℝ) :
    0 ≤ scalarPotential h c u := by
  rw [scalarPotential_def]
  rcases le_total c u with hcu | huc
  · refine intervalIntegral.integral_nonneg hcu fun s hs ↦ ?_
    exact sub_nonneg.mpr (hh hs.1)
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg huc fun s hs ↦ ?_
    simpa [neg_sub] using sub_nonneg.mpr (hh hs.2)

/-- First-order convexity (subgradient) inequality for `scalarPotential` when `h` is monotone:
`(h u - h c) * (v - u) ≤ scalarPotential h c v - scalarPotential h c u` for all `c, u, v`. -/
theorem scalarPotential_sub_ge_mul {h : ℝ → ℝ} (hh : Monotone h) (c u v : ℝ) :
    (h u - h c) * (v - u) ≤ scalarPotential h c v - scalarPotential h c u := by
  rw [scalarPotential_sub_eq hh.intervalIntegrable hh.intervalIntegrable]
  have hsplit : (fun s ↦ h s - h c) = (fun s ↦ (h s - h u) + (h u - h c)) := by
    ext s; ring
  rw [hsplit, intervalIntegral.integral_add
    (hh.intervalIntegrable.sub intervalIntegrable_const) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm (v - u)]
  linarith [scalarPotential_nonneg hh u v, scalarPotential_def h u v]

/-- Upper bound `scalarPotential h c u ≤ |u - c| * |h u - h c|` for monotone `h`. -/
theorem scalarPotential_le_mul_abs {h : ℝ → ℝ} (hh : Monotone h) (c u : ℝ) :
    scalarPotential h c u ≤ |u - c| * |h u - h c| := by
  have hsub := scalarPotential_sub_ge_mul hh c u c
  rw [scalarPotential_self, zero_sub] at hsub
  have hprod : scalarPotential h c u ≤ (h u - h c) * (u - c) := by linarith
  calc scalarPotential h c u ≤ (h u - h c) * (u - c) := hprod
    _ ≤ |(h u - h c) * (u - c)| := le_abs_self _
    _ = |u - c| * |h u - h c| := by rw [abs_mul, mul_comm]

/-- For monotone `h`, `scalarPotential h c` is Lipschitz on every closed interval `Set.Icc a b`. -/
theorem lipschitzOnWith_scalarPotential {h : ℝ → ℝ} (hh : Monotone h) (c a b : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (scalarPotential h c) (Set.Icc a b) := by
  let K : ℝ≥0 := ⟨max |h a - h c| |h b - h c|, by positivity⟩
  refine ⟨K, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro u hu v hv
  have hbound : ∀ w ∈ Set.Icc a b, |h w - h c| ≤ max |h a - h c| |h b - h c| := fun w hw ↦ by
    have h1 : h a - h c ≤ h w - h c := sub_le_sub_right (hh hw.1) _
    have h2 : h w - h c ≤ h b - h c := sub_le_sub_right (hh hw.2) _
    rw [abs_le]
    constructor
    · exact le_trans (neg_le_neg (le_max_left _ _)) (neg_abs_le _ |>.trans h1)
    · exact h2.trans ((le_abs_self _).trans (le_max_right _ _))
  have hlo := scalarPotential_sub_ge_mul hh c u v
  have hhi := scalarPotential_sub_ge_mul hh c v u
  have habs_uv : |scalarPotential h c u - scalarPotential h c v| ≤
      max |h a - h c| |h b - h c| * |u - v| := by
    rw [abs_le]
    have hKu := hbound u hu
    have hKv := hbound v hv
    have hu_mul : -(max |h a - h c| |h b - h c| * |u - v|) ≤ (h u - h c) * (v - u) := by
      have h1 : -(max |h a - h c| |h b - h c| * |u - v|) ≤ -|(h u - h c) * (v - u)| := by
        rw [neg_le_neg_iff, abs_mul, abs_sub_comm v u]
        exact mul_le_mul_of_nonneg_right hKu (abs_nonneg _)
      exact h1.trans (neg_abs_le _)
    have hv_mul : -(max |h a - h c| |h b - h c| * |u - v|) ≤ (h v - h c) * (u - v) := by
      have h1 : -(max |h a - h c| |h b - h c| * |u - v|) ≤ -|(h v - h c) * (u - v)| := by
        rw [neg_le_neg_iff, abs_mul]
        exact mul_le_mul_of_nonneg_right hKv (abs_nonneg _)
      exact h1.trans (neg_abs_le _)
    constructor <;> linarith
  rw [Real.dist_eq, Real.dist_eq]
  exact habs_uv

/-- For monotone `h`, `scalarPotential h c` is continuous everywhere on `ℝ`. -/
theorem continuous_scalarPotential {h : ℝ → ℝ} (hh : Monotone h) (c : ℝ) :
    Continuous (scalarPotential h c) := by
  rw [continuous_iff_continuousAt]
  intro u
  obtain ⟨K, hK⟩ := lipschitzOnWith_scalarPotential hh c (u - 1) (u + 1)
  exact hK.continuousOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- Quadratic lower bound `(α / 2) * (u - c) ^ 2 ≤ scalarPotential h c u` for monotone `h`
satisfying the one-sided secant product bound `α * (s - c) ^ 2 ≤ (h s - h c) * (s - c)`. -/
theorem scalarPotential_ge_sq_of_mul_le {h : ℝ → ℝ} (hh : Monotone h) {α c : ℝ}
    (hchord : ∀ s, α * (s - c) ^ 2 ≤ (h s - h c) * (s - c)) (u : ℝ) :
    (α / 2) * (u - c) ^ 2 ≤ scalarPotential h c u := by
  have hint_lin : IntervalIntegrable (fun s ↦ α * (s - c)) volume c u :=
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable c u
  have hval : ∫ s in c..u, α * (s - c) = (α / 2) * (u - c) ^ 2 := by
    have hderiv : ∀ s ∈ Set.uIcc c u,
        HasDerivAt (fun t ↦ (α / 2) * (t - c) ^ 2) (α * (s - c)) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t - c) ^ 2) (2 * (s - c)) s := by
        simpa using ((hasDerivAt_id s).sub_const c).fun_pow 2
      convert h1.const_mul (α / 2) using 1
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_lin
    simpa using hftc
  rw [← hval, scalarPotential_def]
  rcases le_total c u with hcu | huc
  · refine intervalIntegral.integral_mono_on hcu hint_lin
      (hh.intervalIntegrable.sub intervalIntegrable_const) fun s hs ↦ ?_
    rcases hs.1.eq_or_lt with rfl | hcs
    · simp
    · have hsc : 0 < s - c := sub_pos.mpr hcs
      have hs' := hchord s
      nlinarith
  · rw [intervalIntegral.integral_symm (f := fun s ↦ α * (s - c)),
      intervalIntegral.integral_symm (f := fun s ↦ h s - h c),
      ← intervalIntegral.integral_neg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on huc hint_lin.symm.neg
      (hh.intervalIntegrable.sub intervalIntegrable_const).symm.neg fun s hs ↦ ?_
    rcases hs.2.eq_or_lt with rfl | hsc
    · simp
    · have hcs : 0 < c - s := sub_pos.mpr hsc
      have hs' := hchord s
      nlinarith

/-- Quadratic lower bound `(α / 2) * (u - c) ^ 2 ≤ scalarPotential h c u` when `0 ≤ α` and
every chord slope `(h w₁ - h w₂) / (w₁ - w₂)` is bounded below by `α`. -/
theorem scalarPotential_ge_sq_of_chord_lb {h : ℝ → ℝ} {α c : ℝ} (hα : 0 ≤ α)
    (hchord : ∀ w₁ w₂, w₁ ≠ w₂ → α ≤ (h w₁ - h w₂) / (w₁ - w₂)) (u : ℝ) :
    (α / 2) * (u - c) ^ 2 ≤ scalarPotential h c u := by
  have hh : Monotone h := fun w₁ w₂ hle ↦ by
    rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have h1 := hchord w₂ w₁ hlt.ne'
      have hpos : 0 < w₂ - w₁ := sub_pos.mpr hlt
      have h2 : α * (w₂ - w₁) ≤ h w₂ - h w₁ := (le_div_iff₀ hpos).mp h1
      linarith [mul_nonneg hα hpos.le]
  refine scalarPotential_ge_sq_of_mul_le hh (fun s ↦ ?_) u
  rcases eq_or_ne s c with rfl | hne
  · simp
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hchord s c hlt.ne
      have hneg : s - c < 0 := sub_neg.mpr hlt
      have h2 : h s - h c ≤ α * (s - c) := (le_div_iff_of_neg hneg).mp h1
      nlinarith
    · have h1 := hchord s c hgt.ne'
      have hpos : 0 < s - c := sub_pos.mpr hgt
      have h2 : α * (s - c) ≤ h s - h c := (le_div_iff₀ hpos).mp h1
      nlinarith

private lemma absolutelyContinuousOnInterval_scalarPotential_of_ac {h γ : ℝ → ℝ}
    (hh : Monotone h) {c a b : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ scalarPotential h c (γ t)) a b := by
  have hcont : ContinuousOn γ (uIcc a b) := hγ.continuousOn
  have hcomp : IsCompact (γ '' uIcc a b) := isCompact_uIcc.image_of_continuousOn hcont
  obtain ⟨A, hA⟩ := hcomp.bddBelow
  obtain ⟨B, hB⟩ := hcomp.bddAbove
  obtain ⟨K, hK⟩ := lipschitzOnWith_scalarPotential hh c A B
  have hmaps : MapsTo γ (uIcc a b) (Set.Icc A B) := fun t ht ↦
    ⟨hA (mem_image_of_mem γ ht), hB (mem_image_of_mem γ ht)⟩
  exact hK.comp_absolutelyContinuousOnInterval hmaps hγ

/-- If `h` is monotone and `γ` is differentiable within `Set.Icc a b` (`a ≤ b`) with bounded
derivative on `Set.Icc a b`, then `t ↦ scalarPotential h c (γ t)` is absolutely continuous on
`a..b`. -/
theorem absolutelyContinuousOnInterval_scalarPotential_comp {h γ γ' : ℝ → ℝ}
    (hh : Monotone h) {c a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt γ (γ' t) (Set.Icc a b) t)
    (hbdd : ∃ M, ∀ t ∈ Set.Icc a b, |γ' t| ≤ M) :
    AbsolutelyContinuousOnInterval (fun t ↦ scalarPotential h c (γ t)) a b := by
  obtain ⟨M, hM⟩ := hbdd
  let M' : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  have hγ_lip : LipschitzOnWith M' γ (Set.Icc a b) :=
    (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hγ fun t ht ↦
      Subtype.mk_le_mk.mpr ((hM t ht).trans (le_max_left _ _))
  rw [← uIcc_of_le hab] at hγ_lip
  exact absolutelyContinuousOnInterval_scalarPotential_of_ac hh
    hγ_lip.absolutelyContinuousOnInterval

private lemma hasDerivAt_scalarPotential_of_continuousAt {h : ℝ → ℝ}
    (hh : Monotone h) {c u : ℝ} (hcu : ContinuousAt h u) :
    HasDerivAt (scalarPotential h c) (h u - h c) u := by
  have hint : IntervalIntegrable (fun s ↦ h s - h c) volume c u :=
    hh.intervalIntegrable.sub intervalIntegrable_const
  have hmeas : StronglyMeasurableAtFilter (fun s ↦ h s - h c) (𝓝 u) :=
    (hh.measurable.sub_const _).stronglyMeasurable.stronglyMeasurableAtFilter
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas (hcu.sub continuousAt_const)

private lemma hasDerivAt_scalarPotential_comp_zero {h γ : ℝ → ℝ}
    (hh : Monotone h) {c t : ℝ} (hγ : HasDerivAt γ 0 t) :
    HasDerivAt (fun s ↦ scalarPotential h c (γ s)) 0 t := by
  obtain ⟨K, hK⟩ := lipschitzOnWith_scalarPotential hh c (γ t - 1) (γ t + 1)
  have hev : ∀ᶠ s in 𝓝 t, γ s ∈ Set.Icc (γ t - 1) (γ t + 1) :=
    hγ.continuousAt.tendsto (Icc_mem_nhds (by linarith) (by linarith))
  have hO : (fun s ↦ scalarPotential h c (γ s) - scalarPotential h c (γ t)) =O[𝓝 t]
      (fun s ↦ γ s - γ t) := by
    refine Asymptotics.IsBigO.of_bound (K : ℝ) ?_
    filter_upwards [hev] with s hs
    simpa [Real.dist_eq, Real.norm_eq_abs] using
      hK.dist_le_mul (γ s) hs (γ t) (by constructor <;> linarith)
  have hl : (fun s ↦ γ s - γ t) =o[𝓝 t] (fun s ↦ s - t) := by
    simpa using hγ.isLittleO
  exact hasDerivAt_iff_isLittleO.mpr (by simpa using hO.trans_isLittleO hl)

private lemma countable_isolated_preimage_of_hasDerivAt {γ γ' : ℝ → ℝ} {a b x₀ : ℝ}
    (hγ : ∀ t ∈ Set.Ioo a b, HasDerivAt γ (γ' t) t) :
    {t ∈ Set.Ioo a b | γ t = x₀ ∧ γ' t ≠ 0}.Countable := by
  let S : Set ℝ := {t ∈ Set.Ioo a b | γ t = x₀ ∧ γ' t ≠ 0}
  have hdisc : DiscreteTopology S := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro ⟨t, ht_oo, htx, ht'⟩
    have ht_der := hγ t ht_oo
    have ht_slope : Tendsto (slope γ t) (𝓝[≠] t) (𝓝 (γ' t)) :=
      hasDerivAt_iff_tendsto_slope.mp ht_der
    have hne : ∀ᶠ s in 𝓝[≠] t, slope γ t s ≠ 0 :=
      ht_slope.eventually_ne ht'
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne
    obtain ⟨δ, hδ_pos, hδ⟩ := hne
    have hsub : ({⟨t, ht_oo, htx, ht'⟩} : Set S) = (Subtype.val ⁻¹' Metric.ball t δ) := by
      ext ⟨s, hs_oo, hsx, hs'⟩
      simp only [Set.mem_singleton_iff, Subtype.ext_iff, Set.mem_preimage, Metric.mem_ball]
      constructor
      · rintro rfl
        exact Metric.mem_ball_self hδ_pos
      · intro hs_ball
        by_contra hst
        have hslope_ne : slope γ t s ≠ 0 := hδ hs_ball hst
        apply hslope_ne
        simp [slope_def_field, hsx, htx]
    rw [hsub]
    exact Metric.isOpen_ball.preimage continuous_subtype_val
  exact countable_coe_iff.mp countable_of_Lindelof_of_discrete

/-- Almost-everywhere chain rule for `scalarPotential h c ∘ γ` (in `HasDerivAt` form) along any
curve `γ` differentiable within `Set.Icc a b`, without assuming continuity of the monotone
protocol `h`. -/
theorem ae_hasDerivAt_scalarPotential_comp {h γ γ' : ℝ → ℝ}
    (hh : Monotone h) {c a b : ℝ}
    (hγ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt γ (γ' t) (Set.Icc a b) t) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc a b),
      HasDerivAt (fun s ↦ scalarPotential h c (γ s)) ((h (γ t) - h c) * γ' t) t := by
  rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
  let D : Set ℝ := {x : ℝ | ¬ ContinuousAt h x}
  have hD_count : D.Countable := hh.countable_not_continuousAt
  have hder_oo : ∀ t ∈ Set.Ioo a b, HasDerivAt γ (γ' t) t := fun t ht ↦
    (hγ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  let B : Set ℝ := ⋃ x₀ ∈ D, {t ∈ Set.Ioo a b | γ t = x₀ ∧ γ' t ≠ 0}
  have hB_count : B.Countable :=
    hD_count.biUnion fun x₀ _ ↦ countable_isolated_preimage_of_hasDerivAt hder_oo
  have hB_ae : ∀ᵐ t ∂volume, t ∉ B := hB_count.ae_notMem volume
  filter_upwards [hB_ae] with t htB ht_oo
  by_cases hcont : ContinuousAt h (γ t)
  · exact (hasDerivAt_scalarPotential_of_continuousAt hh hcont).comp t (hder_oo t ht_oo)
  · have hγ'_zero : γ' t = 0 := by
      by_contra hne
      apply htB
      exact mem_biUnion hcont ⟨ht_oo, rfl, hne⟩
    rw [hγ'_zero, mul_zero]
    exact hasDerivAt_scalarPotential_comp_zero hh (hγ'_zero ▸ hder_oo t ht_oo)

/-- Almost-everywhere chain rule for `deriv (fun s ↦ scalarPotential h c (γ s))` along any curve
`γ` differentiable within `Set.Icc a b`, without assuming continuity of the monotone protocol
`h`. -/
theorem ae_deriv_scalarPotential_comp {h γ γ' : ℝ → ℝ}
    (hh : Monotone h) {c a b : ℝ}
    (hγ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt γ (γ' t) (Set.Icc a b) t) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc a b),
      deriv (fun s ↦ scalarPotential h c (γ s)) t = (h (γ t) - h c) * γ' t :=
  (ae_hasDerivAt_scalarPotential_comp hh hγ).mono fun _ h ↦ h.deriv

end MonotoneScalar

section StrictMonoScalar

/-- For strictly increasing `h : ℝ → ℝ`, `scalarPotential h c u = 0` if and only if `u = c`. -/
theorem scalarPotential_eq_zero_iff {h : ℝ → ℝ} (hh : StrictMono h) (c u : ℝ) :
    scalarPotential h c u = 0 ↔ u = c := by
  constructor
  · intro hzero
    by_contra hne
    rcases lt_or_gt_of_ne hne with huc | hcu
    · have hint : IntervalIntegrable (fun s ↦ h c - h s) volume u c :=
        intervalIntegrable_const.sub hh.monotone.intervalIntegrable
      have hpos : 0 < ∫ s in u..c, (h c - h s) :=
        intervalIntegral.intervalIntegral_pos_of_pos_on hint
          (fun s hs ↦ sub_pos.mpr (hh hs.2)) huc
      have heq : scalarPotential h c u = ∫ s in u..c, (h c - h s) := by
        rw [scalarPotential_def, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        ring
      linarith
    · have hint : IntervalIntegrable (fun s ↦ h s - h c) volume c u :=
        hh.monotone.intervalIntegrable.sub intervalIntegrable_const
      have hpos : 0 < scalarPotential h c u :=
        intervalIntegral.intervalIntegral_pos_of_pos_on hint
          (fun s hs ↦ sub_pos.mpr (hh hs.1)) hcu
      linarith
  · rintro rfl
    exact scalarPotential_self h _

/-- Linear coercivity lower bound for `scalarPotential` when `h : ℝ → ℝ` is strictly
increasing (without assuming continuity). -/
theorem scalarPotential_linear_lower_bound {h : ℝ → ℝ} (hh : StrictMono h) (c : ℝ) :
    ∃ a > 0, ∃ b : ℝ, ∀ u, a * |u - c| - b ≤ scalarPotential h c u := by
  let a₁ := h (c + 1) - h c
  let a₂ := h c - h (c - 1)
  have ha₁ : 0 < a₁ := sub_pos.mpr (hh (by linarith))
  have ha₂ : 0 < a₂ := sub_pos.mpr (hh (by linarith))
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, min a₁ a₂, fun u ↦ ?_⟩
  set a := min a₁ a₂
  have ha_pos : 0 < a := lt_min ha₁ ha₂
  rcases le_or_gt (c + 1) u with hu_hi | hu_lt_hi
  · have hge := scalarPotential_sub_ge_mul hh.monotone c (c + 1) u
    have hnn := scalarPotential_nonneg hh.monotone c (c + 1)
    have hsub : 0 ≤ u - (c + 1) := sub_nonneg.mpr hu_hi
    have hmul : a * (u - (c + 1)) ≤ a₁ * (u - (c + 1)) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hsub
    have habs : |u - c| = u - c := abs_of_nonneg (by linarith)
    rw [habs]
    linarith
  · rcases le_or_gt u (c - 1) with hu_lo | hu_gt_lo
    · have hge := scalarPotential_sub_ge_mul hh.monotone c (c - 1) u
      have hnn := scalarPotential_nonneg hh.monotone c (c - 1)
      have hsub : 0 ≤ (c - 1) - u := sub_nonneg.mpr hu_lo
      have hmul : a * ((c - 1) - u) ≤ a₂ * ((c - 1) - u) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hsub
      have habs : |u - c| = c - u := by rw [abs_of_nonpos (by linarith)]; ring
      calc a * |u - c| - a
          = a * ((c - 1) - u) := by rw [habs]; ring
        _ ≤ a₂ * ((c - 1) - u) := hmul
        _ = (h (c - 1) - h c) * (u - (c - 1)) := by dsimp [a₂]; ring
        _ ≤ scalarPotential h c u - scalarPotential h c (c - 1) := hge
        _ ≤ scalarPotential h c u := by linarith
    · have habs : |u - c| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hle : a * |u - c| - a ≤ 0 := by
        nlinarith [mul_le_mul_of_nonneg_left habs ha_pos.le]
      exact hle.trans (scalarPotential_nonneg hh.monotone c u)

end StrictMonoScalar

section ContinuousScalar

/-- When `h : ℝ → ℝ` is continuous, `scalarPotential h c` is differentiable everywhere with
derivative `h u - h c`. -/
theorem hasDerivAt_scalarPotential {h : ℝ → ℝ} (hh : Continuous h) (c u : ℝ) :
    HasDerivAt (scalarPotential h c) (h u - h c) u :=
  ((hh.sub continuous_const).integral_hasStrictDerivAt c u).hasDerivAt

end ContinuousScalar

section WeightedPotential

/-- Weighted finite-sum shifted Lyapunov potential
`∑ i, ξ i * scalarPotential h c (x i)` on `V → ℝ`. -/
noncomputable def weightedPotential {V : Type*} [Fintype V]
    (ξ : V → ℝ) (h : ℝ → ℝ) (c : ℝ) (x : V → ℝ) : ℝ :=
  ∑ i, ξ i * scalarPotential h c (x i)

/-- Definitional formula for `weightedPotential`. -/
theorem weightedPotential_def {V : Type*} [Fintype V]
    (ξ : V → ℝ) (h : ℝ → ℝ) (c : ℝ) (x : V → ℝ) :
    weightedPotential ξ h c x = ∑ i, ξ i * scalarPotential h c (x i) := by rfl

@[simp]
theorem weightedPotential_const {V : Type*} [Fintype V]
    (ξ : V → ℝ) (h : ℝ → ℝ) (c : ℝ) :
    weightedPotential ξ h c (fun _ ↦ c) = 0 := by
  simp [weightedPotential_def]

/-- Relation between the shifted weighted potential `V_c(x)` and the unshifted integral potential
`∑ i, ξ i * ∫ s in 0..x i, h s` for monotone `h`. -/
theorem weightedPotential_eq_sub {V : Type*} [Fintype V] {h : ℝ → ℝ} (hh : Monotone h)
    (ξ : V → ℝ) (c : ℝ) (x : V → ℝ) :
    weightedPotential ξ h c x =
      (∑ i, ξ i * (∫ s in (0 : ℝ)..(x i), h s)) - (∑ i, ξ i) * (∫ s in (0 : ℝ)..c, h s) -
        h c * ((∑ i, ξ i * x i) - (∑ i, ξ i) * c) := by
  calc weightedPotential ξ h c x
      = ∑ i, (ξ i * (∫ s in (0 : ℝ)..(x i), h s) -
          (ξ i * (∫ s in (0 : ℝ)..c, h s) + (ξ i * x i * h c - ξ i * c * h c))) := by
        rw [weightedPotential_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [scalarPotential_eq_zero_sub hh.intervalIntegrable hh.intervalIntegrable]
        ring
    _ = (∑ i, ξ i * (∫ s in (0 : ℝ)..(x i), h s)) -
          (∑ i, ξ i) * (∫ s in (0 : ℝ)..c, h s) -
          h c * ((∑ i, ξ i * x i) - (∑ i, ξ i) * c) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
        ring

/-- Nonnegativity of `weightedPotential` for nonnegative weights `ξ` and monotone `h`. -/
theorem weightedPotential_nonneg {V : Type*} [Fintype V] {ξ : V → ℝ} {h : ℝ → ℝ}
    (hξ : ∀ i, 0 ≤ ξ i) (hh : Monotone h) (c : ℝ) (x : V → ℝ) :
    0 ≤ weightedPotential ξ h c x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hξ i) (scalarPotential_nonneg hh c (x i))

/-- For strictly positive weights `ξ` and strictly increasing `h`, `weightedPotential ξ h c x = 0`
if and only if `x` is the consensus vector `fun _ ↦ c`. -/
theorem weightedPotential_eq_zero_iff {V : Type*} [Fintype V] {ξ : V → ℝ} {h : ℝ → ℝ}
    (hξ : ∀ i, 0 < ξ i) (hh : StrictMono h) (c : ℝ) (x : V → ℝ) :
    weightedPotential ξ h c x = 0 ↔ x = fun _ ↦ c := by
  rw [weightedPotential_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (hξ i).le (scalarPotential_nonneg hh.monotone c (x i))]
  simp only [Finset.mem_univ, forall_true_left, mul_eq_zero]
  constructor
  · intro hzero
    ext i
    rcases hzero i with hξi | hpot
    · exact absurd hξi (hξ i).ne'
    · exact (scalarPotential_eq_zero_iff hh c (x i)).mp hpot
  · rintro rfl i
    exact Or.inr (scalarPotential_self h c)

/-- Continuity of `weightedPotential ξ h c` on `V → ℝ` for any monotone `h`. -/
theorem continuous_weightedPotential {V : Type*} [Fintype V] {h : ℝ → ℝ}
    (hh : Monotone h) (ξ : V → ℝ) (c : ℝ) :
    Continuous (weightedPotential ξ h c) := by
  unfold weightedPotential
  refine continuous_finsetSum _ fun i _ ↦ ?_
  exact continuous_const.mul ((continuous_scalarPotential hh c).comp (continuous_apply i))

/-- Sublevel sets `{x : V → ℝ | weightedPotential ξ h c x ≤ M}` are compact whenever `ξ` is
strictly positive and `h` is strictly increasing (no continuity of `h` required). -/
theorem isCompact_sublevel_weightedPotential {V : Type*} [Fintype V] {ξ : V → ℝ} {h : ℝ → ℝ}
    (hξ : ∀ i, 0 < ξ i) (hh : StrictMono h) (c M : ℝ) :
    IsCompact {x : V → ℝ | weightedPotential ξ h c x ≤ M} := by
  obtain ⟨a, ha_pos, b, hab⟩ := scalarPotential_linear_lower_bound hh c
  let r : V → ℝ := fun i ↦ (M / ξ i + b) / a
  let K : Set (V → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc (c - r i) (c + r i)
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : {x : V → ℝ | weightedPotential ξ h c x ≤ M} ⊆ K := fun x hx i _ ↦ by
    have hterm_le : ξ i * scalarPotential h c (x i) ≤ weightedPotential ξ h c x :=
      Finset.single_le_sum (f := fun j ↦ ξ j * scalarPotential h c (x j))
        (fun j _ ↦ mul_nonneg (hξ j).le (scalarPotential_nonneg hh.monotone c (x j)))
        (Finset.mem_univ i)
    have hpot_le : scalarPotential h c (x i) ≤ M / ξ i :=
      (le_div_iff₀ (hξ i)).mpr (by rw [mul_comm]; exact hterm_le.trans hx)
    have hlin := hab (x i)
    have habs : |x i - c| ≤ r i := by
      dsimp [r]
      exact (le_div_iff₀ ha_pos).mpr (by rw [mul_comm]; linarith)
    rw [abs_le] at habs
    exact ⟨by linarith, by linarith⟩
  have hclosed : IsClosed {x : V → ℝ | weightedPotential ξ h c x ≤ M} :=
    isClosed_le (continuous_weightedPotential hh.monotone ξ c) continuous_const
  exact hK_comp.of_isClosed_subset hclosed hsub

/-- Fréchet differentiability of `weightedPotential ξ h c` on `V → ℝ` when `h` is continuous. -/
theorem hasFDerivAt_weightedPotential {V : Type*} [Fintype V] {h : ℝ → ℝ}
    (hh : Continuous h) (ξ : V → ℝ) (c : ℝ) (x : V → ℝ) :
    HasFDerivAt (weightedPotential ξ h c)
      (∑ i : V, (ξ i * (h (x i) - h c)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) x := by
  have hsum : HasFDerivAt (fun y : V → ℝ ↦ ∑ i : V, ξ i * scalarPotential h c (y i))
      (∑ i : V, (ξ i * (h (x i) - h c)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) x := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hcomp := (hasDerivAt_scalarPotential hh c (x i)).comp_hasFDerivAt x
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : V ↦ ℝ) i x)
    simpa [smul_smul] using hcomp.const_mul (ξ i)
  exact hsum

/-- Derivative along a curve `x : ℝ → V → ℝ` for `weightedPotential ξ h c` when `h` is
continuous. -/
theorem hasDerivWithinAt_weightedPotential_comp {V : Type*} [Fintype V] {h : ℝ → ℝ}
    (hh : Continuous h) (ξ : V → ℝ) (c : ℝ) {x : ℝ → V → ℝ} {x' : V → ℝ} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x x' s t) :
    HasDerivWithinAt (fun u ↦ weightedPotential ξ h c (x u))
      (∑ i, ξ i * (h (x t i) - h c) * x' i) s t := by
  have hcomp := (hasFDerivAt_weightedPotential hh ξ c (x t)).comp_hasDerivWithinAt t hx
  refine hcomp.congr_deriv ?_
  simp [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_assoc]

private lemma absolutelyContinuousOnInterval_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ s, f i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (LipschitzOnWith.absolutelyContinuousOnInterval (K := 0)
      (fun _ _ _ _ ↦ by simp))
  | @insert i s hi ih =>
    have hsum : (fun t ↦ ∑ j ∈ insert i s, f j t) =
        (fun t ↦ f i t + ∑ j ∈ s, f j t) := by
      ext t; exact Finset.sum_insert hi
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s)).fun_add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Absolute continuity of `t ↦ weightedPotential ξ h c (x t)` along any curve `x : ℝ → V → ℝ`
differentiable within `Set.Icc a b` (`a ≤ b`) with bounded velocity, for any monotone `h`. -/
theorem absolutelyContinuousOnInterval_weightedPotential_comp
    {V : Type*} [Fintype V] {ξ : V → ℝ} {h : ℝ → ℝ} (hh : Monotone h)
    {x x' : ℝ → V → ℝ} {c a b : ℝ} (hab : a ≤ b)
    (hx : ∀ t ∈ Set.Icc a b, HasDerivWithinAt x (x' t) (Set.Icc a b) t)
    (hbdd : ∃ M, ∀ t ∈ Set.Icc a b, ‖x' t‖ ≤ M) :
    AbsolutelyContinuousOnInterval (fun t ↦ weightedPotential ξ h c (x t)) a b := by
  obtain ⟨M, hM⟩ := hbdd
  have hcomp : ∀ i : V,
      AbsolutelyContinuousOnInterval (fun t ↦ ξ i * scalarPotential h c (x t i)) a b := by
    intro i
    refine (absolutelyContinuousOnInterval_scalarPotential_comp hh hab (fun t ht ↦ ?_)
      ⟨M, fun t ht ↦ (norm_le_pi_norm (x' t) i).trans (hM t ht)⟩).const_mul (ξ i)
    have hfi := hasFDerivWithinAt_pi'.mp (hx t ht).hasFDerivWithinAt i
    simpa using hfi.hasDerivWithinAt
  simpa [weightedPotential_def] using
    absolutelyContinuousOnInterval_finset_sum Finset.univ fun i _ ↦ hcomp i

/-- Almost-everywhere chain rule for `weightedPotential ξ h c ∘ x` (in `HasDerivAt` form) along
any curve `x : ℝ → V → ℝ` differentiable within `Set.Icc a b`, for any monotone `h`. -/
theorem ae_hasDerivAt_weightedPotential_comp
    {V : Type*} [Fintype V] {ξ : V → ℝ} {h : ℝ → ℝ} (hh : Monotone h)
    {x x' : ℝ → V → ℝ} {c a b : ℝ}
    (hx : ∀ t ∈ Set.Icc a b, HasDerivWithinAt x (x' t) (Set.Icc a b) t) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc a b),
      HasDerivAt (fun s ↦ weightedPotential ξ h c (x s))
        (∑ i, ξ i * (h (x t i) - h c) * x' t i) t := by
  have hcoord : ∀ i : V, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc a b),
      HasDerivAt (fun s ↦ scalarPotential h c (x s i)) ((h (x t i) - h c) * x' t i) t := by
    intro i
    refine ae_hasDerivAt_scalarPotential_comp hh fun t ht ↦ ?_
    simpa using (hasFDerivWithinAt_pi'.mp (hx t ht).hasFDerivWithinAt i).hasDerivWithinAt
  filter_upwards [ae_all_iff.mpr hcoord] with t ht
  have hsum : HasDerivAt (fun s ↦ ∑ i : V, ξ i * scalarPotential h c (x s i))
      (∑ i : V, ξ i * ((h (x t i) - h c) * x' t i)) t :=
    HasDerivAt.fun_sum fun i _ ↦ (ht i).const_mul (ξ i)
  simpa [weightedPotential_def, mul_assoc] using hsum

/-- Almost-everywhere chain rule for `deriv (fun s ↦ weightedPotential ξ h c (x s))` along any
curve `x : ℝ → V → ℝ` differentiable within `Set.Icc a b`, for any monotone `h`. -/
theorem ae_deriv_weightedPotential_comp
    {V : Type*} [Fintype V] {ξ : V → ℝ} {h : ℝ → ℝ} (hh : Monotone h)
    {x x' : ℝ → V → ℝ} {c a b : ℝ}
    (hx : ∀ t ∈ Set.Icc a b, HasDerivWithinAt x (x' t) (Set.Icc a b) t) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc a b),
      deriv (fun s ↦ weightedPotential ξ h c (x s)) t =
        ∑ i, ξ i * (h (x t i) - h c) * x' t i :=
  (ae_hasDerivAt_weightedPotential_comp hh hx).mono fun _ h ↦ h.deriv

end WeightedPotential

end Papers.arxiv_0804_3628

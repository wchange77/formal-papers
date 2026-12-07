module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Ben-Basat, Yaniv Ben-Itzhak, Michael
   Mitzenmacher, Shay Vargaftik, "Optimal and Near-Optimal Adaptive Vector Quantization",
   arXiv:2402.03158 (v1), https://arxiv.org/abs/2402.03158v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03158.QuiverDP
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.OrderClosed

/-!
# The Accelerated QUIVER Algorithm via Closed-Form Two-Step Costs

This module formalizes the two-step interval variance cost `C^2[k, j]`, its continuous
one-midpoint relaxation `Q(q)`, its constant-time closed-form minimizer `b^*_{k, j}`, the
quadrangle inequality for `C^2`, the Accelerated QUIVER dynamic program (`accQuiverDP`,
`accQuiverK`, `accQuiverTrace`, `accQuiverQueries`) halving the number of SMAWK invocations,
and the two-midpoint continuous relaxation `Q(b, u)` illustrating why placing two or more
intermediate quantization values does not yield a unique sign-change minimizer, from
`neurips_2024.tex` (`arXiv:2402.03158v1`), under standard Lean
axioms.

## Main declarations

* `twoStepCost`, `twoStepCost_self`, `twoStepCost_le`, `twoStepCost_nonneg`,
  `twoStepCost_antitone_left`:
  two-interval quantization variance cost `C^2[k, j] = min_{b ∈ [k, j]} (C[k, b] + C[b, j])`.
* `midQuantObj`, `midQuantSlope`, `midQuantObj_xAt_eq`, `midQuantObj_eq_val_interval`,
  `hasDerivAt_midQuantObj`, `midQuantObj_sub_bounds`, `midQuantSlope_monotone`,
  `midQuantSlope_eq_on_Ico`:
  continuous one-midpoint objective `Q(q)`, value-interval identity, piecewise derivative
  `dQ(q)/dq` away from `coordSet X`, convexity subgradient bounds, slope monotonicity, and
  constancy of the slope on each interval `[x_ℓ, x_{ℓ+1})`.
* `twoMidIdx`, `twoMidIdx_mem_Icc`, `twoStep_diff_succ`, `midQuantSlope_twoMidIdx_nonneg`,
  `twoStepCost_eq_twoMidIdx`, `midQuantObj_ge_twoMidIdx`:
  closed-form `O(1)` midpoint index `b^*_{k, j}`, right-hand slope sign condition, and optimality
  over both discrete indices and all real midpoints `q ∈ ℝ`.
* `twoStepCost_quadrangle`, `twoStepCost_fin_isQuadrangle`:
  quadrangle inequality for `C^2` and its `Fin d` instance.
* `accQuiverRowMinima`, `accQuiverDP`, `accQuiverK`, `accQuiverTrace`, `accQuiverQueries`,
  `dpMSE_three_eq_twoStepCost`, `dpMSE_add_two_eq_inf'`, `dpMSE_add_two_eq_Icc_pred`,
  `accQuiverDP_eq_dpMSE`, `accQuiverDP_eq_optMSE`, `accQuiverTrace_correct`,
  `accQuiverQueries_le`:
  Accelerated QUIVER algorithm, sharp repaired lower-index reduction `k ∈ [i - 1, j]`, equivalence
  to `dpMSE` and `optMSE`, traceback correctness, and halved `24 * d * (s / 2 - 1)` SMAWK query
  bound.
* `twoMidQuantObj`, `twoMidPartialB`, `twoMidPartialU`, `hasDerivAt_twoMidQuantObj_left`,
  `hasDerivAt_twoMidQuantObj_right`, `exists_distinct_twoMid_signChange`:
  two-midpoint objective `Q(b, u)`, interval partial derivatives, and concrete sorted vector
  exhibiting distinct simultaneous sign-change pairs.

## Source correspondence

Corresponds to `neurips_2024.tex` (`arXiv:2402.03158v1`),
Section 5 (`\label{sec:accquiver}`, Algorithm 2 `\label{alg:accconcdp}`, Lemma
`\label{quadrangle}`), Appendix C, and Appendix D. Uncompiled `%iffalse` / `%-commented` draft
blocks at lines
803–877 are excluded.

## Formalization Notes

In `neurips_2024.tex` line 886 (`arXiv:2402.03158v1`), the two-step DP recurrence writes
`k ∈ {i, ..., j}` instead of `k ∈ {i - 2, ..., j}` (in 1-based indexing); here
`dpMSE_add_two_eq_inf'` and `accQuiverDP` minimize over `k ∈ [0, j]` in 0-based indexing, and
`dpMSE_add_two_eq_Icc_pred` proves equality with the sharp repaired range `k ∈ [i - 1, j]` for
`dpMSE X (i + 2) j` (formal counterexamples appear in `Errata.lean`). As a 1-based vs. 0-based
indexing alignment, Algorithm 2 line 794 writes `{0, ..., j}` and
`C[0, b]` where 1-based indexing uses `{1, ..., j}` and `C[1, b]` (matching `DP[3, j] = C^2[1, j]`
at line 777), which corresponds in 0-based indexing to `twoMidIdx X 0 j` used by
`accQuiverTraceSteps`.
-/

public section

namespace Papers.arxiv_2402_03158

private lemma sum_Icc_split_Ioc {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ ℓ ∈ Finset.Icc a c, f ℓ =
      (∑ ℓ ∈ Finset.Icc a b, f ℓ) + ∑ ℓ ∈ Finset.Ioc b c, f ℓ := by
  have hU : Finset.Icc a c = Finset.Icc a b ∪ Finset.Ioc b c := by
    ext ℓ; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hD : Disjoint (Finset.Icc a b) (Finset.Ioc b c) := by
    rw [Finset.disjoint_left]; intro ℓ h1 h2; rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2
    omega
  rw [hU, Finset.sum_union hD]

private lemma hasDerivAt_ite_le {x t d₁ d₂ : ℝ} {f₁ f₂ : ℝ → ℝ} (hne : x ≠ t)
    (h1 : HasDerivAt f₁ d₁ t) (h2 : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun y ↦ if x ≤ y then f₁ y else f₂ y) (if x ≤ t then d₁ else d₂) t := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt.le)]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hlt] with y hy
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hy.le)
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim ((not_le_of_gt hgt) h)]
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by linarith : t - 1 < t) hgt] with y hy
    exact ite_eq_right_iff.mpr fun h ↦ False.elim ((not_le_of_gt hy.2) h)

section TwoStepCost

/-- Optimal two-interval quantization variance cost
`C^2[k, j] = min_{b ∈ [k, j]} (C[k, b] + C[b, j])` (totalized to `0` when `j < k`). -/
noncomputable def twoStepCost {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (k j : ℕ) : ℝ :=
  if hkj : k ≤ j then
    (Finset.Icc k j).inf' ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, hkj⟩⟩
      (fun b ↦ intervalCost X k b + intervalCost X b j)
  else 0

theorem twoStepCost_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (k j : ℕ) :
    twoStepCost X k j =
      if hkj : k ≤ j then
        (Finset.Icc k j).inf' ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, hkj⟩⟩
          (fun b ↦ intervalCost X k b + intervalCost X b j)
      else 0 := by rfl

/-- Unfolding `twoStepCost X k j` as a `Finset.inf'` over `Finset.Icc k j` when `k ≤ j`. -/
theorem twoStepCost_of_le {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {k j : ℕ} (hkj : k ≤ j) :
    twoStepCost X k j =
      (Finset.Icc k j).inf' ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, hkj⟩⟩
        (fun b ↦ intervalCost X k b + intervalCost X b j) := by
  rw [twoStepCost_def]; split_ifs; rfl

@[simp]
theorem twoStepCost_self {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    twoStepCost X j j = 0 := by
  rw [twoStepCost_of_le X le_rfl]; simp

/-- Every midpoint index `b ∈ [k, j]` upper-bounds `twoStepCost X k j`. -/
theorem twoStepCost_le {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {k b j : ℕ}
    (hkb : k ≤ b) (hbj : b ≤ j) :
    twoStepCost X k j ≤ intervalCost X k b + intervalCost X b j := by
  rw [twoStepCost_of_le X (hkb.trans hbj)]
  exact Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hkb, hbj⟩)

/-- Nonnegativity of `twoStepCost X k j` for sorted `X` and `j < d`. -/
theorem twoStepCost_nonneg {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {k j : ℕ} (hjd : j < d) : 0 ≤ twoStepCost X k j := by
  rw [twoStepCost_def]
  split_ifs with hkj
  · refine (Finset.le_inf'_iff _ _).mpr fun b hb ↦ ?_
    rw [Finset.mem_Icc] at hb
    exact add_nonneg (intervalCost_nonneg hX (lt_of_le_of_lt hb.2 hjd))
      (intervalCost_nonneg hX hjd)
  · exact le_rfl

end TwoStepCost

section ContinuousRelaxation

/-- Continuous one-midpoint quantization variance objective `Q(q)` over subarray `[k, j]`. -/
noncomputable def midQuantObj {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (k j : ℕ) (q : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc k j,
    if xAt X ℓ ≤ q then (q - xAt X ℓ) * (xAt X ℓ - xAt X k)
    else (xAt X j - xAt X ℓ) * (xAt X ℓ - q)

theorem midQuantObj_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (k j : ℕ) (q : ℝ) :
    midQuantObj X k j q =
      ∑ ℓ ∈ Finset.Icc k j,
        if xAt X ℓ ≤ q then (q - xAt X ℓ) * (xAt X ℓ - xAt X k)
        else (xAt X j - xAt X ℓ) * (xAt X ℓ - q) := by rfl

/-- Right-hand slope `dQ(q)/dq` of `midQuantObj X k j` at `q`. -/
noncomputable def midQuantSlope {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (k j : ℕ) (q : ℝ) :
    ℝ :=
  ∑ ℓ ∈ Finset.Icc k j, if xAt X ℓ ≤ q then xAt X ℓ - xAt X k else -(xAt X j - xAt X ℓ)

theorem midQuantSlope_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (k j : ℕ) (q : ℝ) :
    midQuantSlope X k j q =
      ∑ ℓ ∈ Finset.Icc k j,
        if xAt X ℓ ≤ q then xAt X ℓ - xAt X k else -(xAt X j - xAt X ℓ) := by rfl

/-- Evaluating `midQuantObj X k j` at any coordinate `x_b` with `k ≤ b ≤ j < d` recovers
`C[k, b] + C[b, j]`. -/
theorem midQuantObj_xAt_eq {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {k b j : ℕ} (hkb : k ≤ b) (hbj : b ≤ j) (hjd : j < d) :
    midQuantObj X k j (xAt X b) = intervalCost X k b + intervalCost X b j := by
  rw [midQuantObj_def, sum_Icc_split_Ioc _ hkb hbj, intervalCost_def, intervalCost_eq_Ioc X hbj]
  congr 1
  · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [Finset.mem_Icc] at hℓ
    simp [xAt_monotone hX hℓ.2 (lt_of_le_of_lt hbj hjd)]
  · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [Finset.mem_Ioc] at hℓ
    have hge : xAt X b ≤ xAt X ℓ := xAt_monotone hX hℓ.1.le (lt_of_le_of_lt hℓ.2 hjd)
    split_ifs with hle
    · rw [le_antisymm hle hge]; ring
    · rfl

/-- Value-interval decomposition of `Q(q)` (`neurips_2024.tex` line 710): for sorted `X`,
`k ≤ j < d`, and `q ∈ [x_k, x_j]`, `midQuantObj X k j q` equals
`∑_{x_ℓ ∈ [x_k, q]} (q - x_ℓ)(x_ℓ - x_k) + ∑_{x_ℓ ∈ (q, x_j]} (x_j - x_ℓ)(x_ℓ - q)`. -/
theorem midQuantObj_eq_val_interval {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {k j : ℕ} (hkj : k ≤ j) (hjd : j < d) {q : ℝ} (hkq : xAt X k ≤ q) (hqj : q ≤ xAt X j) :
    midQuantObj X k j q =
      (∑ ℓ : Fin d, if xAt X k ≤ X ℓ ∧ X ℓ ≤ q then
        (q - X ℓ) * (X ℓ - xAt X k) else 0) +
      (∑ ℓ : Fin d, if q < X ℓ ∧ X ℓ ≤ xAt X j then
        (xAt X j - X ℓ) * (X ℓ - q) else 0) := by
  rw [midQuantObj_def, ← Finset.sum_add_distrib]
  have h1 :
      (∑ ℓ : Fin d, ((if xAt X k ≤ X ℓ ∧ X ℓ ≤ q then (q - X ℓ) * (X ℓ - xAt X k) else 0) +
        (if q < X ℓ ∧ X ℓ ≤ xAt X j then (xAt X j - X ℓ) * (X ℓ - q) else 0))) =
      ∑ ℓ ∈ Finset.range d, if k ≤ ℓ ∧ ℓ ≤ j then
        (if xAt X ℓ ≤ q then (q - xAt X ℓ) * (xAt X ℓ - xAt X k)
          else (xAt X j - xAt X ℓ) * (xAt X ℓ - q)) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [xAt_of_lt X ℓ.isLt]
    by_cases h_in : k ≤ ℓ.1 ∧ ℓ.1 ≤ j
    · have hkℓ : xAt X k ≤ X ℓ := by
        rw [← xAt_of_lt X ℓ.isLt]; exact xAt_monotone hX h_in.1 ℓ.isLt
      have hℓj : X ℓ ≤ xAt X j := by
        rw [← xAt_of_lt X ℓ.isLt]; exact xAt_monotone hX h_in.2 hjd
      by_cases hq : X ℓ ≤ q
      · simp [h_in, hkℓ, hq, not_lt.mpr hq]
      · simp [h_in, hq, lt_of_not_ge hq, hℓj]
    · simp only [h_in, ↓reduceIte]
      have h_or : ℓ.1 < k ∨ j < ℓ.1 := by omega
      rcases h_or with hlt | hgt
      · have hle : X ℓ ≤ xAt X k := by
          rw [← xAt_of_lt X ℓ.isLt]; exact xAt_monotone hX hlt.le (lt_of_le_of_lt hkj hjd)
        have hnot_gt : ¬ q < X ℓ := not_lt.mpr (hle.trans hkq)
        simp only [hnot_gt, false_and, ↓reduceIte, add_zero]
        split_ifs with h2
        · rw [le_antisymm hle h2.1]; ring
        · rfl
      · have hge : xAt X j ≤ X ℓ := by
          rw [← xAt_of_lt X ℓ.isLt]; exact xAt_monotone hX hgt.le ℓ.isLt
        have h1_z : (if xAt X k ≤ X ℓ ∧ X ℓ ≤ q then (q - X ℓ) * (X ℓ - xAt X k) else 0) = 0 := by
          split_ifs with h2
          · rw [le_antisymm h2.2 (hqj.trans hge)]; ring
          · rfl
        have h2_z : (if q < X ℓ ∧ X ℓ ≤ xAt X j then (xAt X j - X ℓ) * (X ℓ - q) else 0) = 0 := by
          split_ifs with h2
          · rw [le_antisymm h2.2 hge]; ring
          · rfl
        rw [h1_z, h2_z, add_zero]
  rw [h1, ← Finset.sum_filter]
  have hfilt : (Finset.range d).filter (fun ℓ ↦ k ≤ ℓ ∧ ℓ ≤ j) = Finset.Icc k j := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_le_of_lt h.2 hjd, h⟩⟩
  rw [hfilt]

/-- Outside the coordinate set `coordSet X`, `midQuantObj X k j` is differentiable at `q`
with derivative `midQuantSlope X k j q`. -/
theorem hasDerivAt_midQuantObj {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} {k j : ℕ} (hjd : j < d)
    {q : ℝ} (hq : q ∉ coordSet X) :
    HasDerivAt (midQuantObj X k j) (midQuantSlope X k j q) q := by
  have hfun : midQuantObj X k j = fun y ↦ ∑ ℓ ∈ Finset.Icc k j,
      if xAt X ℓ ≤ y then (y - xAt X ℓ) * (xAt X ℓ - xAt X k)
      else (xAt X j - xAt X ℓ) * (xAt X ℓ - y) := by ext y; rw [midQuantObj_def]
  rw [hfun, midQuantSlope_def]
  refine HasDerivAt.fun_sum fun ℓ hℓ ↦ ?_
  have hℓd : ℓ < d := lt_of_le_of_lt (Finset.mem_Icc.mp hℓ).2 hjd
  have hne : xAt X ℓ ≠ q := fun heq ↦
    hq (mem_coordSet_iff.mpr ⟨⟨ℓ, hℓd⟩, by rwa [xAt_of_lt X hℓd] at heq⟩)
  exact hasDerivAt_ite_le hne
    (by simpa using ((hasDerivAt_id q).sub_const (xAt X ℓ)).mul_const (xAt X ℓ - xAt X k))
    (by
      simpa using HasDerivAt.const_mul (xAt X j - xAt X ℓ)
        ((hasDerivAt_const q (xAt X ℓ)).sub (hasDerivAt_id q)))

/-- Convexity subgradient lower bound for `midQuantObj X k j` with subgradient
`midQuantSlope X k j q₁`. -/
theorem midQuantObj_sub_ge_mul_slope {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {k j : ℕ} (hjd : j < d) (q₁ q₂ : ℝ) :
    (q₂ - q₁) * midQuantSlope X k j q₁ ≤ midQuantObj X k j q₂ - midQuantObj X k j q₁ := by
  rw [midQuantSlope_def, midQuantObj_def, midQuantObj_def, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
  rw [Finset.mem_Icc] at hℓ
  have hkj : xAt X k ≤ xAt X j := xAt_monotone hX (hℓ.1.trans hℓ.2) hjd
  by_cases h1 : xAt X ℓ ≤ q₁ <;> by_cases h2 : xAt X ℓ ≤ q₂
  · simp only [h1, h2, ↓reduceIte]; linarith
  · simp only [h1, h2, ↓reduceIte]
    linarith [mul_nonneg (sub_nonneg.mpr (lt_of_not_ge h2).le) (sub_nonneg.mpr hkj)]
  · simp only [h1, h2, ↓reduceIte]
    linarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hkj)]
  · simp only [h1, h2, ↓reduceIte]; linarith

/-- Convexity subgradient upper bound for `midQuantObj X k j` with subgradient
`midQuantSlope X k j q₂`. -/
theorem midQuantObj_sub_le_mul_slope {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {k j : ℕ} (hjd : j < d) (q₁ q₂ : ℝ) :
    midQuantObj X k j q₂ - midQuantObj X k j q₁ ≤ (q₂ - q₁) * midQuantSlope X k j q₂ := by
  linarith [midQuantObj_sub_ge_mul_slope (k := k) hX hjd q₂ q₁]

/-- Two-sided subgradient sandwich for `midQuantObj X k j`. -/
theorem midQuantObj_sub_bounds {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {k j : ℕ} (hjd : j < d) (q₁ q₂ : ℝ) :
    (q₂ - q₁) * midQuantSlope X k j q₁ ≤ midQuantObj X k j q₂ - midQuantObj X k j q₁ ∧
      midQuantObj X k j q₂ - midQuantObj X k j q₁ ≤ (q₂ - q₁) * midQuantSlope X k j q₂ :=
  ⟨midQuantObj_sub_ge_mul_slope hX hjd q₁ q₂, midQuantObj_sub_le_mul_slope hX hjd q₁ q₂⟩

/-- Monotonicity of the right-hand derivative `midQuantSlope X k j` for sorted `X`. -/
theorem midQuantSlope_monotone {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {k j : ℕ} (hjd : j < d) : Monotone (midQuantSlope X k j) := by
  intro q₁ q₂ h12
  rw [midQuantSlope_def, midQuantSlope_def]
  refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
  rw [Finset.mem_Icc] at hℓ
  have hkj : xAt X k ≤ xAt X j := xAt_monotone hX (hℓ.1.trans hℓ.2) hjd
  by_cases h1 : xAt X ℓ ≤ q₁
  · simp [h1, h1.trans h12]
  · simp only [h1, ↓reduceIte]; split_ifs <;> linarith

/-- For sorted `X` and `k ≤ ℓ`, `ℓ + 1 ≤ j < d`, the slope `midQuantSlope X k j q` is constant
(independent of `q`) across `q ∈ [x_ℓ, x_{ℓ+1})`. -/
theorem midQuantSlope_eq_on_Ico {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {k ℓ j : ℕ} (hkℓ : k ≤ ℓ) (hℓj : ℓ + 1 ≤ j) (hjd : j < d) {q : ℝ}
    (hq1 : xAt X ℓ ≤ q) (hq2 : q < xAt X (ℓ + 1)) :
    midQuantSlope X k j q =
      (∑ r ∈ Finset.Icc k ℓ, (xAt X r - xAt X k)) +
        (∑ r ∈ Finset.Ioc ℓ j, -(xAt X j - xAt X r)) := by
  have hℓ_le_j : ℓ ≤ j := Nat.le_of_succ_le hℓj
  rw [midQuantSlope_def, sum_Icc_split_Ioc _ hkℓ hℓ_le_j]
  congr 1
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    have hrℓ : xAt X r ≤ q :=
      (xAt_monotone hX hr.2 (lt_of_le_of_lt hℓ_le_j hjd)).trans hq1
    simp [hrℓ]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Ioc] at hr
    have hqr : ¬ xAt X r ≤ q := not_le_of_gt
      (hq2.trans_le (xAt_monotone hX (Nat.succ_le_of_lt hr.1) (lt_of_le_of_lt hr.2 hjd)))
    simp [hqr]

end ContinuousRelaxation

section ClosedFormMinimizer

/-- Closed-form constant-time optimal midpoint index
`b^*_{k, j} = ⌈(j x_j - k x_k - (β_j - β_k)) / (x_j - x_k)⌉` when `x_k < x_j` (defaulting to
`k` when `x_j ≤ x_k`). -/
noncomputable def twoMidIdx {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (k j : ℕ) : ℕ :=
  if xAt X k < xAt X j then
    Nat.ceil (((j : ℝ) * xAt X j - (k : ℝ) * xAt X k - (prefSum X j - prefSum X k)) /
      (xAt X j - xAt X k))
  else k

theorem twoMidIdx_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (k j : ℕ) :
    twoMidIdx X k j =
      if xAt X k < xAt X j then
        Nat.ceil (((j : ℝ) * xAt X j - (k : ℝ) * xAt X k - (prefSum X j - prefSum X k)) /
          (xAt X j - xAt X k))
      else k := by rfl

/-- For sorted `X` and `k ≤ j < d`, the closed-form midpoint `twoMidIdx X k j` lies in
`[k, j]`. -/
theorem twoMidIdx_mem_Icc {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {k j : ℕ} (hkj : k ≤ j) (hjd : j < d) :
    k ≤ twoMidIdx X k j ∧ twoMidIdx X k j ≤ j := by
  rw [twoMidIdx_def]
  split_ifs with hlt
  · have hD : 0 < xAt X j - xAt X k := sub_pos.mpr hlt
    have hcard : ((Finset.Ioc k j).card : ℝ) = (j : ℝ) - (k : ℝ) := by
      rw [Nat.card_Ioc, Nat.cast_sub hkj]
    have hps := prefSum_sub_eq_Ioc X hkj hjd
    have hlo_sum : 0 ≤ ∑ ℓ ∈ Finset.Ioc k j, (xAt X j - xAt X ℓ) :=
      Finset.sum_nonneg fun ℓ hℓ ↦
        sub_nonneg.mpr (xAt_monotone hX (Finset.mem_Ioc.mp hℓ).2 hjd)
    have hhi_sum : 0 ≤ ∑ ℓ ∈ Finset.Ioc k j, (xAt X ℓ - xAt X k) :=
      Finset.sum_nonneg fun ℓ hℓ ↦ sub_nonneg.mpr (xAt_monotone hX
        (Finset.mem_Ioc.mp hℓ).1.le (lt_of_le_of_lt (Finset.mem_Ioc.mp hℓ).2 hjd))
    have hlo_id : ∑ ℓ ∈ Finset.Ioc k j, (xAt X j - xAt X ℓ) =
        ((j : ℝ) * xAt X j - (k : ℝ) * xAt X k - (prefSum X j - prefSum X k)) -
          (k : ℝ) * (xAt X j - xAt X k) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← hps]; ring
    have hhi_id : ∑ ℓ ∈ Finset.Ioc k j, (xAt X ℓ - xAt X k) =
        (j : ℝ) * (xAt X j - xAt X k) -
          ((j : ℝ) * xAt X j - (k : ℝ) * xAt X k - (prefSum X j - prefSum X k)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← hps]; ring
    have hk_div : (k : ℝ) ≤
        ((j : ℝ) * xAt X j - (k : ℝ) * xAt X k - (prefSum X j - prefSum X k)) /
          (xAt X j - xAt X k) := (le_div_iff₀ hD).mpr (by linarith)
    have hj_div :
        ((j : ℝ) * xAt X j - (k : ℝ) * xAt X k - (prefSum X j - prefSum X k)) /
          (xAt X j - xAt X k) ≤ (j : ℝ) := (div_le_iff₀ hD).mpr (by linarith)
    exact ⟨Nat.cast_le.mp (hk_div.trans (Nat.le_ceil _)), Nat.ceil_le.mpr hj_div⟩
  · exact ⟨le_rfl, hkj⟩

private lemma slopeSplit_eq {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {k m j : ℕ}
    (hkm : k ≤ m) (hmj : m ≤ j) (hjd : j < d) :
    (∑ ℓ ∈ Finset.Icc k m, (xAt X ℓ - xAt X k)) +
        (∑ ℓ ∈ Finset.Ioc m j, -(xAt X j - xAt X ℓ)) =
      (m : ℝ) * (xAt X j - xAt X k) -
        ((j : ℝ) * xAt X j - (k : ℝ) * xAt X k - (prefSum X j - prefSum X k)) := by
  rw [sum_Icc_split_Ioc _ le_rfl hkm]
  have hkk : ∑ ℓ ∈ Finset.Icc k k, (xAt X ℓ - xAt X k) = 0 := by simp
  have hneg : (∑ ℓ ∈ Finset.Ioc m j, -(xAt X j - xAt X ℓ)) =
      ∑ ℓ ∈ Finset.Ioc m j, (xAt X ℓ - xAt X j) :=
    Finset.sum_congr rfl fun ℓ _ ↦ by ring
  have hU : Finset.Ioc k j = Finset.Ioc k m ∪ Finset.Ioc m j := by
    ext ℓ; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  have hD : Disjoint (Finset.Ioc k m) (Finset.Ioc m j) := by
    rw [Finset.disjoint_left]; intro ℓ ha hb; rw [Finset.mem_Ioc] at ha hb; omega
  have hps : ∑ ℓ ∈ Finset.Ioc k m, xAt X ℓ + ∑ ℓ ∈ Finset.Ioc m j, xAt X ℓ =
      prefSum X j - prefSum X k := by
    rw [← Finset.sum_union hD, ← hU, ← prefSum_sub_eq_Ioc X (hkm.trans hmj) hjd]
  have hc1 : ((Finset.Ioc k m).card : ℝ) = (m : ℝ) - (k : ℝ) := by
    rw [Nat.card_Ioc, Nat.cast_sub hkm]
  have hc2 : ((Finset.Ioc m j).card : ℝ) = (j : ℝ) - (m : ℝ) := by
    rw [Nat.card_Ioc, Nat.cast_sub hmj]
  rw [hkk, zero_add, hneg, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hc1, hc2]
  linarith

/-- Exact discrete forward-difference identity for `b ↦ C[k, b] + C[b, j]` on `k ≤ m < j < d`. -/
theorem twoStep_diff_succ {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {k m j : ℕ}
    (hkm : k ≤ m) (hmj : m + 1 ≤ j) (hjd : j < d) :
    (intervalCost X k (m + 1) + intervalCost X (m + 1) j) -
        (intervalCost X k m + intervalCost X m j) =
      (xAt X (m + 1) - xAt X m) *
        ((m : ℝ) * (xAt X j - xAt X k) -
          ((j : ℝ) * xAt X j - (k : ℝ) * xAt X k - (prefSum X j - prefSum X k))) := by
  have h1 : Finset.Icc k (m + 1) = insert (m + 1) (Finset.Icc k m) := by
    ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h2 : Finset.Ioc m j = insert (m + 1) (Finset.Ioc (m + 1) j) := by
    ext ℓ; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  have hleft : intervalCost X k (m + 1) - intervalCost X k m =
      (xAt X (m + 1) - xAt X m) * ∑ ℓ ∈ Finset.Icc k m, (xAt X ℓ - xAt X k) := by
    rw [intervalCost_def, intervalCost_def, h1, Finset.sum_insert (by simp), sub_self, zero_mul,
      zero_add, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  have hright : intervalCost X (m + 1) j - intervalCost X m j =
      (xAt X (m + 1) - xAt X m) * ∑ ℓ ∈ Finset.Ioc m j, -(xAt X j - xAt X ℓ) := by
    have hm1 : intervalCost X (m + 1) j =
        ∑ ℓ ∈ Finset.Ioc m j, (xAt X j - xAt X ℓ) * (xAt X ℓ - xAt X (m + 1)) := by
      rw [intervalCost_eq_Ioc X hmj, h2, Finset.sum_insert (by simp), sub_self, mul_zero,
        zero_add]
    rw [hm1, intervalCost_eq_Ioc X (by omega : m ≤ j), ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  calc
    (intervalCost X k (m + 1) + intervalCost X (m + 1) j) -
        (intervalCost X k m + intervalCost X m j)
        = (intervalCost X k (m + 1) - intervalCost X k m) +
            (intervalCost X (m + 1) j - intervalCost X m j) := by ring
    _ = (xAt X (m + 1) - xAt X m) *
          ((∑ ℓ ∈ Finset.Icc k m, (xAt X ℓ - xAt X k)) +
            (∑ ℓ ∈ Finset.Ioc m j, -(xAt X j - xAt X ℓ))) := by rw [hleft, hright]; ring
    _ = (xAt X (m + 1) - xAt X m) *
          ((m : ℝ) * (xAt X j - xAt X k) -
            ((j : ℝ) * xAt X j - (k : ℝ) * xAt X k - (prefSum X j - prefSum X k))) := by
          rw [slopeSplit_eq X hkm (by omega) hjd]

private noncomputable def midQuantLeftSlope {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (k j : ℕ)
    (q : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc k j, if xAt X ℓ < q then xAt X ℓ - xAt X k else -(xAt X j - xAt X ℓ)

private lemma midQuantObj_sub_ge_mul_leftSlope {d : ℕ} {X : EuclideanSpace ℝ (Fin d)}
    (hX : Monotone X) {k j : ℕ} (hjd : j < d) (q₁ q₂ : ℝ) :
    (q₂ - q₁) * midQuantLeftSlope X k j q₁ ≤ midQuantObj X k j q₂ - midQuantObj X k j q₁ := by
  rw [midQuantLeftSlope, midQuantObj_def, midQuantObj_def, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
  rw [Finset.mem_Icc] at hℓ
  have hkj : xAt X k ≤ xAt X j := xAt_monotone hX (hℓ.1.trans hℓ.2) hjd
  by_cases h1 : xAt X ℓ < q₁ <;> by_cases h2 : xAt X ℓ ≤ q₂
  · simp only [h1, h1.le, h2, ↓reduceIte]; linarith
  · simp only [h1, h1.le, h2, ↓reduceIte]
    linarith [mul_nonneg (sub_nonneg.mpr (lt_of_not_ge h2).le) (sub_nonneg.mpr hkj)]
  · simp only [h1, h2, ↓reduceIte]
    split_ifs with hle1
    · rw [le_antisymm hle1 (not_lt.mp h1)] at h2 ⊢
      linarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hkj)]
    · linarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hkj)]
  · simp only [h1, h2, ↓reduceIte]
    split_ifs with hle1
    · rw [le_antisymm hle1 (not_lt.mp h1)]; ring_nf; exact le_rfl
    · linarith

/-- Right-hand derivative sign condition `lim_{h → 0^+} dQ(u + h)/dq ≥ 0` at
`u = x_{b^*_{k, j}}` (`neurips_2024.tex` line 724). -/
theorem midQuantSlope_twoMidIdx_nonneg {d : ℕ} {X : EuclideanSpace ℝ (Fin d)}
    (hX : Monotone X) {k j : ℕ} (hkj : k ≤ j) (hjd : j < d) :
    0 ≤ midQuantSlope X k j (xAt X (twoMidIdx X k j)) := by
  by_cases hlt : xAt X k < xAt X j
  · have hD : 0 < xAt X j - xAt X k := sub_pos.mpr hlt
    have hb_mem := twoMidIdx_mem_Icc hX hkj hjd
    have hceil : (((j : ℝ) * xAt X j - (k : ℝ) * xAt X k - (prefSum X j - prefSum X k)) /
        (xAt X j - xAt X k)) ≤ (twoMidIdx X k j : ℝ) := by
      rw [twoMidIdx_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt)]; exact Nat.le_ceil _
    have hge0 : 0 ≤ (twoMidIdx X k j : ℝ) * (xAt X j - xAt X k) -
        ((j : ℝ) * xAt X j - (k : ℝ) * xAt X k - (prefSum X j - prefSum X k)) := by
      linarith [(div_le_iff₀ hD).mp hceil]
    rw [← slopeSplit_eq X hb_mem.1 hb_mem.2 hjd] at hge0
    refine hge0.trans ?_
    rw [midQuantSlope_def, sum_Icc_split_Ioc _ hb_mem.1 hb_mem.2]
    refine add_le_add (Finset.sum_le_sum fun ℓ hℓ ↦ ?_) (Finset.sum_le_sum fun ℓ hℓ ↦ ?_)
    · rw [Finset.mem_Icc] at hℓ
      simp [xAt_monotone hX hℓ.2 (lt_of_le_of_lt hb_mem.2 hjd)]
    · rw [Finset.mem_Ioc] at hℓ; split_ifs <;> linarith [hlt.le]
  · have hxj_eq : xAt X j = xAt X k := le_antisymm (not_lt.mp hlt) (xAt_monotone hX hkj hjd)
    rw [midQuantSlope_def]
    refine Finset.sum_nonneg fun ℓ hℓ ↦ ?_
    rw [Finset.mem_Icc] at hℓ
    have h1 : xAt X k ≤ xAt X ℓ := xAt_monotone hX hℓ.1 (lt_of_le_of_lt hℓ.2 hjd)
    have h2 : xAt X ℓ ≤ xAt X j := xAt_monotone hX hℓ.2 hjd
    split_ifs <;> linarith

private lemma midQuantLeftSlope_twoMidIdx_nonpos {d : ℕ} {X : EuclideanSpace ℝ (Fin d)}
    (hX : Monotone X) {k j : ℕ} (hkj : k ≤ j) (hjd : j < d) :
    midQuantLeftSlope X k j (xAt X (twoMidIdx X k j)) ≤ 0 := by
  classical
  let u := xAt X (twoMidIdx X k j)
  by_cases huk : u ≤ xAt X k
  · rw [midQuantLeftSlope]
    refine Finset.sum_nonpos fun ℓ hℓ ↦ ?_
    rw [Finset.mem_Icc] at hℓ
    have hkℓ : xAt X k ≤ xAt X ℓ := xAt_monotone hX hℓ.1 (lt_of_le_of_lt hℓ.2 hjd)
    have hℓj : xAt X ℓ ≤ xAt X j := xAt_monotone hX hℓ.2 hjd
    rw [ite_eq_right_iff.mpr fun hlt ↦ False.elim ((huk.trans hkℓ).not_gt hlt)]; linarith
  · have hku : xAt X k < u := lt_of_not_ge huk
    have hb_mem := twoMidIdx_mem_Icc hX hkj hjd
    have hlt_kj : xAt X k < xAt X j := hku.trans_le (xAt_monotone hX hb_mem.2 hjd)
    have hD : 0 < xAt X j - xAt X k := sub_pos.mpr hlt_kj
    let S := (Finset.Icc k j).filter (fun ℓ ↦ xAt X ℓ < u)
    have hS_ne : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hkj⟩, hku⟩⟩
    let m := S.max' hS_ne
    have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
    have hm_Icc : k ≤ m ∧ m ≤ j := Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1
    have hxm_lt : xAt X m < u := (Finset.mem_filter.mp hm_mem).2
    have hm_lt_b : m < twoMidIdx X k j := by
      by_contra hnot
      exact hxm_lt.not_ge (xAt_monotone hX (not_lt.mp hnot) (lt_of_le_of_lt hm_Icc.2 hjd))
    have hm_ceil : m <
        Nat.ceil (((j : ℝ) * xAt X j - (k : ℝ) * xAt X k - (prefSum X j - prefSum X k)) /
          (xAt X j - xAt X k)) := by
      rwa [twoMidIdx_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt_kj)] at hm_lt_b
    have hm_lt_div := (lt_div_iff₀ hD).mp (Nat.lt_ceil.mp hm_ceil)
    have hsl_eq : midQuantLeftSlope X k j u =
        (∑ ℓ ∈ Finset.Icc k m, (xAt X ℓ - xAt X k)) +
          (∑ ℓ ∈ Finset.Ioc m j, -(xAt X j - xAt X ℓ)) := by
      rw [midQuantLeftSlope, sum_Icc_split_Ioc _ hm_Icc.1 hm_Icc.2]
      congr 1
      · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        rw [Finset.mem_Icc] at hℓ
        simp [(xAt_monotone hX hℓ.2 (lt_of_le_of_lt hm_Icc.2 hjd)).trans_lt hxm_lt]
      · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        rw [Finset.mem_Ioc] at hℓ
        have hnot_lt : ¬ xAt X ℓ < u := fun hlt ↦ hℓ.1.not_ge (Finset.le_max' S ℓ
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_Icc.1.trans hℓ.1.le, hℓ.2⟩, hlt⟩))
        simp [hnot_lt]
    change midQuantLeftSlope X k j u ≤ 0
    rw [hsl_eq, slopeSplit_eq X hm_Icc.1 hm_Icc.2 hjd]; linarith

/-- **Continuous Global Optimality of `twoMidIdx`**: for sorted `X` and `k ≤ j < d`, the
coordinate `x_{b^*_{k, j}}` minimizes `midQuantObj X k j` over all real numbers `q ∈ ℝ`. -/
theorem midQuantObj_ge_twoMidIdx {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {k j : ℕ} (hkj : k ≤ j) (hjd : j < d) (q : ℝ) :
    midQuantObj X k j (xAt X (twoMidIdx X k j)) ≤ midQuantObj X k j q := by
  rcases le_or_gt (xAt X (twoMidIdx X k j)) q with hge | hlt
  · linarith [midQuantObj_sub_ge_mul_slope (k := k) hX hjd (xAt X (twoMidIdx X k j)) q,
      mul_nonneg (sub_nonneg.mpr hge) (midQuantSlope_twoMidIdx_nonneg hX hkj hjd)]
  · linarith [midQuantObj_sub_ge_mul_leftSlope (k := k) hX hjd (xAt X (twoMidIdx X k j)) q,
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le)
        (midQuantLeftSlope_twoMidIdx_nonpos hX hkj hjd)]

/-- **Closed-Form Evaluation of `twoStepCost`**: for sorted `X` and `k ≤ j < d`,
`twoStepCost X k j` equals `C[k, b^*_{k, j}] + C[b^*_{k, j}, j]` where
`b^*_{k, j} = twoMidIdx X k j`. -/
theorem twoStepCost_eq_twoMidIdx {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {k j : ℕ} (hkj : k ≤ j) (hjd : j < d) :
    twoStepCost X k j =
      intervalCost X k (twoMidIdx X k j) + intervalCost X (twoMidIdx X k j) j := by
  have hb := twoMidIdx_mem_Icc hX hkj hjd
  apply le_antisymm (twoStepCost_le X hb.1 hb.2)
  rw [twoStepCost_of_le X hkj]
  refine (Finset.le_inf'_iff _ _).mpr fun b hmem ↦ ?_
  rw [Finset.mem_Icc] at hmem
  rw [← midQuantObj_xAt_eq hX hb.1 hb.2 hjd, ← midQuantObj_xAt_eq hX hmem.1 hmem.2 hjd]
  exact midQuantObj_ge_twoMidIdx hX hkj hjd (xAt X b)

/-- Antitonicity of `twoStepCost X k j` in the left endpoint `k` for sorted `X`. -/
theorem twoStepCost_antitone_left {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {k₁ k₂ j : ℕ} (h12 : k₁ ≤ k₂) (h2j : k₂ ≤ j) (hjd : j < d) :
    twoStepCost X k₂ j ≤ twoStepCost X k₁ j := by
  have h1j : k₁ ≤ j := h12.trans h2j
  have hb := twoMidIdx_mem_Icc hX h1j hjd
  rw [twoStepCost_eq_twoMidIdx hX h1j hjd]
  rcases le_or_gt k₂ (twoMidIdx X k₁ j) with hk₂b | hbk₂
  · linarith [twoStepCost_le X hk₂b hb.2,
      intervalCost_antitone_left hX h12 hk₂b (lt_of_le_of_lt hb.2 hjd)]
  · have h22 : intervalCost X k₂ k₂ = 0 := intervalCost_self X k₂
    linarith [twoStepCost_le X (le_rfl : k₂ ≤ k₂) h2j,
      intervalCost_antitone_left hX hbk₂.le h2j hjd,
      intervalCost_nonneg (k := k₁) hX (lt_of_le_of_lt hb.2 hjd)]

end ClosedFormMinimizer

section TwoStepQuadrangle

/-- **Quadrangle Inequality for `twoStepCost`**: for sorted `X` and `a ≤ b ≤ c ≤ e < d`,
`C^2[a, c] + C^2[b, e] ≤ C^2[a, e] + C^2[b, c]`. -/
theorem twoStepCost_quadrangle {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {a b c e : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) (hed : e < d) :
    twoStepCost X a c + twoStepCost X b e ≤ twoStepCost X a e + twoStepCost X b c := by
  have hae : a ≤ e := (hab.trans hbc).trans hce
  have hcd : c < d := lt_of_le_of_lt hce hed
  let bBC := twoMidIdx X b c
  let bAE := twoMidIdx X a e
  have hbBC : b ≤ bBC ∧ bBC ≤ c := twoMidIdx_mem_Icc hX hbc hcd
  have hbAE : a ≤ bAE ∧ bAE ≤ e := twoMidIdx_mem_Icc hX hae hed
  have h_bc_eq : twoStepCost X b c = intervalCost X b bBC + intervalCost X bBC c :=
    twoStepCost_eq_twoMidIdx hX hbc hcd
  have h_ae_eq : twoStepCost X a e = intervalCost X a bAE + intervalCost X bAE e :=
    twoStepCost_eq_twoMidIdx hX hae hed
  rcases le_or_gt bBC bAE with hcase | hcase
  · linarith [twoStepCost_le X (hab.trans hbBC.1) hbBC.2,
      twoStepCost_le X (hbBC.1.trans hcase) hbAE.2,
      intervalCost_quadrangle hX hab hbBC.1 hcase (lt_of_le_of_lt hbAE.2 hed)]
  · linarith [twoStepCost_le X hbAE.1 (hcase.le.trans hbBC.2),
      twoStepCost_le X hbBC.1 (hbBC.2.trans hce),
      intervalCost_quadrangle hX hcase.le hbBC.2 hce hed]

/-- On `Fin d`, `twoStepCost X` satisfies `Optimization.IsQuadrangle` for sorted `X`. -/
theorem twoStepCost_fin_isQuadrangle {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X) :
    Optimization.IsQuadrangle (fun a b : Fin d ↦ twoStepCost X a.1 b.1) :=
  fun _ _ _ e hab hbc hce ↦ twoStepCost_quadrangle hX hab hbc hce e.isLt

end TwoStepQuadrangle

section AcceleratedQuiver

/-- Single-level SMAWK row-minima computation for Accelerated QUIVER, calling
`Optimization.smawkRowMinima` on `dpMatrix dp (twoStepCost X) 0` over
`natRangeList 0 (d - 1)`. -/
noncomputable def accQuiverRowMinima {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (dp : ℕ → ℝ) :
    List ℕ := by
  classical
  exact Optimization.smawkRowMinima (Optimization.dpMatrix dp (twoStepCost X) 0)
    (Optimization.natRangeList 0 (d - 1)) (Optimization.natRangeList 0 (d - 1))

theorem accQuiverRowMinima_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (dp : ℕ → ℝ) :
    accQuiverRowMinima X dp = by
      classical
      exact Optimization.smawkRowMinima (Optimization.dpMatrix dp (twoStepCost X) 0)
        (Optimization.natRangeList 0 (d - 1)) (Optimization.natRangeList 0 (d - 1)) := by rfl

/-- Accelerated QUIVER dynamic programming table `accQuiverDP X parity t j`, where `parity`
selects odd (`true`, base `twoStepCost X 0 j`) vs. even (`false`, base `intervalCost X 0 j`)
quantization budgets and `t` counts two-value SMAWK transitions. -/
noncomputable def accQuiverDP {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (parity : Bool) :
    ℕ → ℕ → ℝ
  | 0, j => if parity then twoStepCost X 0 j else intervalCost X 0 j
  | t + 1, j =>
    let mins := accQuiverRowMinima X (accQuiverDP X parity t)
    let k := if h : j < mins.length then mins[j] else 0
    accQuiverDP X parity t k + twoStepCost X k j

/-- Optimal two-step predecessor index `K[t, j]` stored by Accelerated QUIVER. -/
noncomputable def accQuiverK {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (parity : Bool) :
    ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, j =>
    let mins := accQuiverRowMinima X (accQuiverDP X parity t)
    if h : j < mins.length then mins[j] else 0

@[simp]
theorem accQuiverDP_zero_false {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    accQuiverDP X false 0 j = intervalCost X 0 j := by rfl

@[simp]
theorem accQuiverDP_zero_true {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    accQuiverDP X true 0 j = twoStepCost X 0 j := by rfl

theorem accQuiverDP_succ {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (parity : Bool) (t j : ℕ) :
    accQuiverDP X parity (t + 1) j =
      accQuiverDP X parity t (accQuiverK X parity (t + 1) j) +
        twoStepCost X (accQuiverK X parity (t + 1) j) j := by rfl

theorem accQuiverK_succ {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (parity : Bool) (t j : ℕ) :
    accQuiverK X parity (t + 1) j =
      let mins := accQuiverRowMinima X (accQuiverDP X parity t)
      if h : j < mins.length then mins[j] else 0 := by rfl

/-- Step-indexed traceback reconstruction for Accelerated QUIVER, using the odd-`s` base midpoint
`twoMidIdx X 0 j`. -/
noncomputable def accQuiverTraceSteps {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (parity : Bool) :
    ℕ → ℕ → Finset ℝ
  | 0, j =>
    if parity then {xAt X 0, xAt X (twoMidIdx X 0 j), xAt X j} else {xAt X 0, xAt X j}
  | t + 1, j =>
    let k := accQuiverK X parity (t + 1) j
    insert (xAt X j) (insert (xAt X (twoMidIdx X k j)) (accQuiverTraceSteps X parity t k))

theorem accQuiverTraceSteps_succ {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (parity : Bool)
    (t j : ℕ) :
    accQuiverTraceSteps X parity (t + 1) j =
      insert (xAt X j)
        (insert (xAt X (twoMidIdx X (accQuiverK X parity (t + 1) j) j))
          (accQuiverTraceSteps X parity t (accQuiverK X parity (t + 1) j))) := by rfl

/-- Accelerated QUIVER traceback reconstruction of the quantization set `Q` for budget `s`
ending at index `j`. -/
noncomputable def accQuiverTrace {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (s j : ℕ) : Finset ℝ :=
  if s = 0 then ∅
  else if s = 1 then {xAt X j}
  else accQuiverTraceSteps X (decide (s % 2 = 1)) (s / 2 - 1) j

theorem accQuiverTrace_of_ge_two {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {s : ℕ} (hs : 2 ≤ s)
    (j : ℕ) :
    accQuiverTrace X s j = accQuiverTraceSteps X (decide (s % 2 = 1)) (s / 2 - 1) j := by
  simp [accQuiverTrace, show s ≠ 0 by omega, show s ≠ 1 by omega]

/-- Step-indexed SMAWK transition-matrix query counter for Accelerated QUIVER. -/
noncomputable def accQuiverQueriesSteps {d : ℕ} (X : EuclideanSpace ℝ (Fin d))
    (parity : Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    accQuiverQueriesSteps X parity t + by
      classical
      exact Optimization.smawkQueries
        (Optimization.dpMatrix (accQuiverDP X parity t) (twoStepCost X) 0)
        (Optimization.natRangeList 0 (d - 1)) (Optimization.natRangeList 0 (d - 1))

/-- Total number of two-step transition-matrix entry queries performed by Accelerated QUIVER
for quantization budget `s`. -/
noncomputable def accQuiverQueries {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (s : ℕ) : ℕ :=
  if s < 2 then 0 else accQuiverQueriesSteps X (decide (s % 2 = 1)) (s / 2 - 1)

theorem accQuiverQueries_of_ge_two {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {s : ℕ}
    (hs : 2 ≤ s) :
    accQuiverQueries X s = accQuiverQueriesSteps X (decide (s % 2 = 1)) (s / 2 - 1) := by
  simp [accQuiverQueries, show ¬ s < 2 by omega]

/-- At level `i = 3`, `dpMSE X 3 j` coincides with `twoStepCost X 0 j`. -/
theorem dpMSE_three_eq_twoStepCost {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    dpMSE X 3 j = twoStepCost X 0 j := by
  rw [dpMSE_succ_eq_inf' X (le_rfl : 2 ≤ 2) j, twoStepCost_of_le X (Nat.zero_le j)]
  exact Finset.inf'_congr _ rfl fun b _ ↦ by rw [dpMSE_two]

/-- Two-step dynamic programming recurrence: for `2 ≤ i`, `dpMSE X (i + 2) j` minimizes
`dpMSE X i k + twoStepCost X k j` over `k ∈ [0, j]`. -/
theorem dpMSE_add_two_eq_inf' {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {i : ℕ} (hi : 2 ≤ i)
    (j : ℕ) :
    dpMSE X (i + 2) j =
      (Finset.Icc 0 j).inf' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le j⟩⟩
        (fun k ↦ dpMSE X i k + twoStepCost X k j) := by
  have hi1 : 2 ≤ i + 1 := by omega
  apply le_antisymm
  · refine (Finset.le_inf'_iff _ _).mpr fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [twoStepCost_of_le X hk.2]
    obtain ⟨b, hb_mem, hb_eq⟩ := Finset.exists_mem_eq_inf'
      ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, hk.2⟩⟩ (fun b ↦ intervalCost X k b + intervalCost X b j)
    rw [Finset.mem_Icc] at hb_mem
    linarith [dpMSE_le_of_step X hi1 hb_mem.2, dpMSE_le_of_step X hi hb_mem.1]
  · rw [dpMSE_succ_eq_inf' X hi1 j]
    obtain ⟨b, hb_mem, hb_eq⟩ := Finset.exists_mem_eq_inf'
      ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le j⟩⟩
      (fun b ↦ dpMSE X (i + 1) b + intervalCost X b j)
    rw [Finset.mem_Icc] at hb_mem
    rw [hb_eq, dpMSE_succ_eq_inf' X hi b]
    obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_inf'
      ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le b⟩⟩
      (fun k ↦ dpMSE X i k + intervalCost X k b)
    rw [Finset.mem_Icc] at hk_mem
    have hinf : (Finset.Icc 0 j).inf' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le j⟩⟩
        (fun r ↦ dpMSE X i r + twoStepCost X r j) ≤ dpMSE X i k + twoStepCost X k j :=
      Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨Nat.zero_le k, hk_mem.2.trans hb_mem.2⟩)
    linarith [twoStepCost_le X hk_mem.2 hb_mem.2]

/-- **Repaired Two-Step DP Recurrence (`neurips_2024.tex` line 886)**: for sorted `X`, `2 ≤ i`,
and `i - 1 ≤ j < d`, minimizing `dpMSE X i k + twoStepCost X k j` over `k ∈ [0, j]` equals
minimizing over the sharp range `k ∈ [i - 1, j]` (corresponding to 1-based `k ∈ {m - 2, ..., j}`
at level `m = i + 2`, rather than `k ∈ {m, ..., j}`). -/
theorem dpMSE_add_two_eq_Icc_pred {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {i j : ℕ} (hi : 2 ≤ i) (hij : i - 1 ≤ j) (hjd : j < d) :
    dpMSE X (i + 2) j =
      (Finset.Icc (i - 1) j).inf' ⟨i - 1, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩
        (fun k ↦ dpMSE X i k + twoStepCost X k j) := by
  rw [dpMSE_add_two_eq_inf' X hi j]
  apply le_antisymm
  · refine (Finset.le_inf'_iff _ _).mpr fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    exact Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨Nat.zero_le k, hk.2⟩)
  · refine (Finset.le_inf'_iff _ _).mpr fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    by_cases hkm : i - 1 ≤ k
    · exact Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hkm, hk.2⟩)
    · have hk_lt : k < i := by omega
      have hkd : k < d := lt_of_le_of_lt hk.2 hjd
      have hmid_d : i - 1 < d := lt_of_le_of_lt hij hjd
      have hmid0 : dpMSE X i (i - 1) = 0 := dpMSE_zero_of_lt hX hi (by omega) hmid_d
      have hk0 : dpMSE X i k = 0 := dpMSE_zero_of_lt hX hi hk_lt hkd
      have hcost : twoStepCost X (i - 1) j ≤ twoStepCost X k j :=
        twoStepCost_antitone_left hX (by omega) hij hjd
      have hinf : (Finset.Icc (i - 1) j).inf' ⟨i - 1, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩
          (fun r ↦ dpMSE X i r + twoStepCost X r j) ≤
          dpMSE X i (i - 1) + twoStepCost X (i - 1) j :=
        Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨le_rfl, hij⟩)
      linarith

private lemma twoStepCost_quadrangle_pred {d : ℕ} (hd : 0 < d) {X : EuclideanSpace ℝ (Fin d)}
    (hX : Monotone X) :
    ∀ ⦃a b c e : ℕ⦄, 0 ≤ a → a ≤ b → b ≤ c → c ≤ e → e ≤ d - 1 →
      twoStepCost X a c + twoStepCost X b e ≤ twoStepCost X a e + twoStepCost X b c :=
  fun _ _ _ _ _ hab hbc hce hed ↦
    twoStepCost_quadrangle hX hab hbc hce (lt_of_le_of_lt hed (Nat.sub_lt hd Nat.one_pos))

/-- Correctness of one Accelerated QUIVER SMAWK step `accQuiverK X parity (t + 1) j` for sorted
`X` and `j < d`. -/
theorem accQuiverK_spec {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    (parity : Bool) (t : ℕ) {j : ℕ} (hj : j < d) :
    accQuiverK X parity (t + 1) j ≤ j ∧
      (∀ k ∈ Finset.Icc 0 j,
        accQuiverDP X parity t (accQuiverK X parity (t + 1) j) +
            twoStepCost X (accQuiverK X parity (t + 1) j) j ≤
          accQuiverDP X parity t k + twoStepCost X k j) ∧
      accQuiverDP X parity (t + 1) j =
        (Finset.Icc 0 j).inf' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le j⟩⟩
          (fun k ↦ accQuiverDP X parity t k + twoStepCost X k j) := by
  classical
  have hd : 0 < d := Nat.zero_lt_of_lt hj
  rcases bounded_quadrangle_dp_step_eq_smawk (twoStepCost_quadrangle_pred hd hX)
      (accQuiverDP X parity t) (Nat.zero_le (d - 1)) with ⟨hlen, _, hmin⟩
  obtain ⟨hk_range, hk_opt, hk_inf⟩ := hmin j (Nat.zero_le j) (Nat.le_pred_of_lt hj)
  have hlen' : (accQuiverRowMinima X (accQuiverDP X parity t)).length = d - 1 + 1 - 0 := by
    rw [accQuiverRowMinima_def]; exact hlen
  have hjl : j < (accQuiverRowMinima X (accQuiverDP X parity t)).length := by omega
  have hk_eq : accQuiverK X parity (t + 1) j =
      (Optimization.smawkRowMinima
        (Optimization.dpMatrix (accQuiverDP X parity t) (twoStepCost X) 0)
        (Optimization.natRangeList 0 (d - 1)) (Optimization.natRangeList 0 (d - 1)))[j - 0]'(by
          omega) := by
    rw [accQuiverK_succ]; dsimp only; split_ifs
    · simp only [accQuiverRowMinima_def, Nat.sub_zero]
  rw [← hk_eq] at hk_range hk_opt hk_inf
  exact ⟨hk_range.2, hk_opt, by rw [accQuiverDP_succ, hk_inf]⟩

/-- Equivalence between `accQuiverDP X parity t j` and
`dpMSE X (2 * t + (if parity then 3 else 2)) j` for sorted `X` and `j < d`. -/
theorem accQuiverDP_eq_dpMSE_steps {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    (parity : Bool) :
    ∀ (t : ℕ) {j : ℕ}, j < d →
      accQuiverDP X parity t j = dpMSE X (2 * t + if parity then 3 else 2) j := by
  intro t
  induction t with
  | zero => intro j _; cases parity <;> simp [dpMSE_three_eq_twoStepCost]
  | succ t ih =>
    intro j hj
    have hlvl : 2 ≤ 2 * t + if parity then 3 else 2 := by cases parity <;> simp
    have hlvl_succ : 2 * (t + 1) + (if parity then 3 else 2) =
        (2 * t + if parity then 3 else 2) + 2 := by
      cases parity <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    rw [hlvl_succ, (accQuiverK_spec hX parity t hj).2.2, dpMSE_add_two_eq_inf' X hlvl j]
    exact Finset.inf'_congr _ rfl fun k hk ↦ by
      rw [ih (lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 hj)]

/-- Equivalence between Accelerated QUIVER and the exact dynamic program `dpMSE X s j` for
all sorted `X`, budgets `2 ≤ s`, and indices `j < d`. -/
theorem accQuiverDP_eq_dpMSE {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {s j : ℕ} (hs : 2 ≤ s) (hj : j < d) :
    accQuiverDP X (decide (s % 2 = 1)) (s / 2 - 1) j = dpMSE X s j := by
  rw [accQuiverDP_eq_dpMSE_steps hX (decide (s % 2 = 1)) (s / 2 - 1) hj]
  have hs_eq : 2 * (s / 2 - 1) + (if decide (s % 2 = 1) then 3 else 2) = s := by
    by_cases hodd : s % 2 = 1 <;> simp [hodd] <;> omega
  rw [hs_eq]

/-- **Optimality Equivalence of Accelerated QUIVER**: for nonempty sorted `X` and `2 ≤ s`,
`accQuiverDP X (decide (s % 2 = 1)) (s / 2 - 1) (d - 1) = optMSE X s`. -/
theorem accQuiverDP_eq_optMSE {d : ℕ} (hd : 0 < d) {X : EuclideanSpace ℝ (Fin d)}
    (hX : Monotone X) {s : ℕ} (hs : 2 ≤ s) :
    accQuiverDP X (decide (s % 2 = 1)) (s / 2 - 1) (d - 1) = optMSE X s := by
  rw [accQuiverDP_eq_dpMSE hX hs (Nat.sub_lt hd Nat.one_pos), dpMSE_eq_optMSE hd hX hs]

/-- Cardinality bound `(accQuiverTrace X s j).card ≤ s` for `2 ≤ s`. -/
theorem accQuiverTrace_card_le {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {s : ℕ} (hs : 2 ≤ s)
    (j : ℕ) : (accQuiverTrace X s j).card ≤ s := by
  have hsteps : ∀ (p : Bool) (t r : ℕ),
      (accQuiverTraceSteps X p t r).card ≤ 2 * t + if p then 3 else 2 := by
    intro p t; induction t with
    | zero =>
      intro r; cases p
      · exact (Finset.card_insert_le _ _).trans (by simp)
      · exact (Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    | succ t ih =>
      intro r; rw [accQuiverTraceSteps_succ]
      have h1 := Finset.card_insert_le (xAt X r)
        (insert (xAt X (twoMidIdx X (accQuiverK X p (t + 1) r) r))
          (accQuiverTraceSteps X p t (accQuiverK X p (t + 1) r)))
      have h2 := Finset.card_insert_le (xAt X (twoMidIdx X (accQuiverK X p (t + 1) r) r))
        (accQuiverTraceSteps X p t (accQuiverK X p (t + 1) r))
      have h3 := ih (accQuiverK X p (t + 1) r)
      cases p <;> simp only [Bool.false_eq_true, ↓reduceIte] at h3 ⊢ <;> omega
  rw [accQuiverTrace_of_ge_two X hs j]
  refine (hsteps _ _ _).trans_eq ?_
  by_cases hodd : s % 2 = 1 <;> simp [hodd] <;> omega

private lemma prefixMSE_insert_le {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {k j : ℕ} (hkj : k ≤ j) (hjd : j < d) {Q : Finset ℝ}
    (hx0 : xAt X 0 ∈ Q) (hxk : xAt X k ∈ Q) :
    (∑ ℓ : Fin d, if ℓ.1 ≤ j then
        (upperQuant (insert (xAt X j) Q) (X ℓ) - X ℓ) *
          (X ℓ - lowerQuant (insert (xAt X j) Q) (X ℓ)) else 0) ≤
      (∑ ℓ : Fin d, if ℓ.1 ≤ k then
        (upperQuant Q (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q (X ℓ)) else 0) +
        intervalCost X k j := by
  let Q' := insert (xAt X j) Q
  have hsum_split :
      (∑ ℓ : Fin d, if ℓ.1 ≤ j then
        (upperQuant Q' (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q' (X ℓ)) else 0) =
      (∑ ℓ : Fin d, if ℓ.1 ≤ k then
        (upperQuant Q' (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q' (X ℓ)) else 0) +
      (∑ ℓ : Fin d, if k < ℓ.1 ∧ ℓ.1 ≤ j then
        (upperQuant Q' (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q' (X ℓ)) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    by_cases h1 : ℓ.1 ≤ k <;> by_cases h2 : ℓ.1 ≤ j
    · simp [h1, h2]
    · exact False.elim (h2 (h1.trans hkj))
    · simp [h1, h2, Nat.lt_of_not_ge h1]
    · simp [h1, h2]
  rw [hsum_split]
  refine add_le_add (Finset.sum_le_sum fun ℓ _ ↦ ?_) ?_
  · split_ifs with hℓk
    · have h0X : xAt X 0 ≤ X ℓ := by
        rw [← xAt_of_lt X ℓ.isLt]; exact xAt_monotone hX (Nat.zero_le ℓ.1) ℓ.isLt
      have hXk : X ℓ ≤ xAt X k := by
        rw [← xAt_of_lt X ℓ.isLt]; exact xAt_monotone hX hℓk (lt_of_le_of_lt hkj hjd)
      have hsub : Q ⊆ Q' := Finset.subset_insert _ _
      exact mul_le_mul
        (sub_le_sub_right (upperQuant_le_upperQuant_of_subset hsub ⟨xAt X k, hxk, hXk⟩) _)
        (sub_le_sub_left (lowerQuant_le_lowerQuant_of_subset hsub ⟨xAt X 0, hx0, h0X⟩) _)
        (sub_nonneg.mpr (lowerQuant_le ⟨xAt X 0, hsub hx0, h0X⟩))
        (sub_nonneg.mpr (le_upperQuant ⟨xAt X k, hxk, hXk⟩))
    · exact le_rfl
  · rw [intervalCost_eq_Ioc X hkj]
    have h_ioc :
        (∑ ℓ : Fin d, if k < ℓ.1 ∧ ℓ.1 ≤ j then (xAt X j - X ℓ) * (X ℓ - xAt X k) else 0) =
          ∑ ℓ ∈ Finset.Ioc k j, (xAt X j - xAt X ℓ) * (xAt X ℓ - xAt X k) := by
      have h1 :
          (∑ ℓ : Fin d, if k < ℓ.1 ∧ ℓ.1 ≤ j then (xAt X j - X ℓ) * (X ℓ - xAt X k) else 0) =
            ∑ ℓ ∈ Finset.range d, if k < ℓ ∧ ℓ ≤ j then
              (xAt X j - xAt X ℓ) * (xAt X ℓ - xAt X k) else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [xAt_of_lt X ℓ.isLt]
      rw [h1, ← Finset.sum_filter]
      congr 1; ext ℓ; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_le_of_lt h.2 hjd, h⟩⟩
    rw [← h_ioc]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    split_ifs with hℓ
    · have hkX : xAt X k ≤ X ℓ := by
        rw [← xAt_of_lt X ℓ.isLt]; exact xAt_monotone hX hℓ.1.le ℓ.isLt
      have hXj : X ℓ ≤ xAt X j := by
        rw [← xAt_of_lt X ℓ.isLt]; exact xAt_monotone hX hℓ.2 hjd
      have hxk_mem : xAt X k ∈ Q' := Finset.mem_insert_of_mem hxk
      exact mul_le_mul (sub_le_sub_right (upperQuant_le (Finset.mem_insert_self _ _) hXj) _)
        (sub_le_sub_left (le_lowerQuant hxk_mem hkX) _)
        (sub_nonneg.mpr (lowerQuant_le ⟨xAt X k, hxk_mem, hkX⟩)) (sub_nonneg.mpr hXj)
    · exact le_rfl

private lemma prefixMSE_insert_twoMidIdx_le {d : ℕ} {X : EuclideanSpace ℝ (Fin d)}
    (hX : Monotone X) {k j : ℕ} (hkj : k ≤ j) (hjd : j < d) {Q : Finset ℝ}
    (hx0 : xAt X 0 ∈ Q) (hxk : xAt X k ∈ Q) :
    (∑ ℓ : Fin d, if ℓ.1 ≤ j then
        (upperQuant (insert (xAt X j) (insert (xAt X (twoMidIdx X k j)) Q)) (X ℓ) - X ℓ) *
          (X ℓ - lowerQuant (insert (xAt X j) (insert (xAt X (twoMidIdx X k j)) Q)) (X ℓ))
        else 0) ≤
      (∑ ℓ : Fin d, if ℓ.1 ≤ k then
        (upperQuant Q (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q (X ℓ)) else 0) +
        twoStepCost X k j := by
  have hb := twoMidIdx_mem_Icc hX hkj hjd
  linarith [prefixMSE_insert_le hX hb.1 (lt_of_le_of_lt hb.2 hjd) hx0 hxk,
    prefixMSE_insert_le hX hb.2 hjd (Finset.mem_insert_of_mem hx0)
      (Finset.mem_insert_self (xAt X (twoMidIdx X k j)) Q),
    twoStepCost_eq_twoMidIdx hX hkj hjd]

/-- **Correctness of Accelerated QUIVER Traceback**: for nonempty sorted `X` and `2 ≤ s`,
`accQuiverTrace X s (d - 1)` is a covering subset of `coordSet X` of size at most `s` attaining
`optMSE X s`. -/
theorem accQuiverTrace_correct {d : ℕ} (hd : 0 < d) {X : EuclideanSpace ℝ (Fin d)}
    (hX : Monotone X) {s : ℕ} (hs : 2 ≤ s) :
    accQuiverTrace X s (d - 1) ⊆ coordSet X ∧
      (accQuiverTrace X s (d - 1)).card ≤ s ∧
      IsCoveringQ (accQuiverTrace X s (d - 1)) X ∧
      asqMSE (accQuiverTrace X s (d - 1)) X = optMSE X s := by
  have hd1 : d - 1 < d := Nat.sub_lt hd Nat.one_pos
  have hzero_base : (∑ ℓ : Fin d, if ℓ.1 ≤ 0 then
      (upperQuant {xAt X 0} (X ℓ) - X ℓ) * (X ℓ - lowerQuant {xAt X 0} (X ℓ)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    split_ifs with hℓ
    · have hℓ_fin : ℓ = ⟨0, hd⟩ := Fin.ext (show ℓ.1 = 0 by omega)
      have hX0 : X ℓ = xAt X 0 := by rw [hℓ_fin, xAt_of_lt X hd]
      simp [hX0]
    · rfl
  have hx_mem : ∀ {r : ℕ}, r < d → xAt X r ∈ coordSet X := fun {r} hr ↦ by
    rw [xAt_of_lt X hr]; exact mem_coordSet_iff.mpr ⟨_, rfl⟩
  have h_inv : ∀ (parity : Bool) (t : ℕ) {j : ℕ}, j < d →
      accQuiverTraceSteps X parity t j ⊆ coordSet X ∧
        xAt X 0 ∈ accQuiverTraceSteps X parity t j ∧
        xAt X j ∈ accQuiverTraceSteps X parity t j ∧
        (∑ ℓ : Fin d, if ℓ.1 ≤ j then
          (upperQuant (accQuiverTraceSteps X parity t j) (X ℓ) - X ℓ) *
            (X ℓ - lowerQuant (accQuiverTraceSteps X parity t j) (X ℓ)) else 0) ≤
          accQuiverDP X parity t j := by
    intro parity t; induction t with
    | zero =>
      intro j hj; cases parity
      · change {xAt X 0, xAt X j} ⊆ coordSet X ∧ _
        have hsub : ({xAt X 0, xAt X j} : Finset ℝ) ⊆ coordSet X := fun q hq ↦ by
          rcases Finset.mem_insert.mp hq with rfl | hq
          · exact hx_mem hd
          · rw [Finset.mem_singleton.mp hq]; exact hx_mem hj
        have h0 := prefixMSE_insert_le hX (Nat.zero_le j) hj
          (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
        have hpair : insert (xAt X j) ({xAt X 0} : Finset ℝ) = {xAt X 0, xAt X j} := by
          ext x; simp [or_comm]
        rw [hpair, hzero_base, zero_add] at h0
        exact ⟨hsub, Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h0⟩
      · change {xAt X 0, xAt X (twoMidIdx X 0 j), xAt X j} ⊆ coordSet X ∧ _
        have hb := twoMidIdx_mem_Icc hX (Nat.zero_le j) hj
        have hsub : ({xAt X 0, xAt X (twoMidIdx X 0 j), xAt X j} : Finset ℝ) ⊆ coordSet X :=
          fun q hq ↦ by
            rcases Finset.mem_insert.mp hq with rfl | hq
            · exact hx_mem hd
            · rcases Finset.mem_insert.mp hq with rfl | hq
              · exact hx_mem (lt_of_le_of_lt hb.2 hj)
              · rw [Finset.mem_singleton.mp hq]; exact hx_mem hj
        have h0 := prefixMSE_insert_twoMidIdx_le hX (Nat.zero_le j) hj
          (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
        have htriple :
            insert (xAt X j) (insert (xAt X (twoMidIdx X 0 j)) ({xAt X 0} : Finset ℝ)) =
              {xAt X 0, xAt X (twoMidIdx X 0 j), xAt X j} := by ext x; simp [or_comm, or_left_comm]
        rw [htriple, hzero_base, zero_add] at h0
        exact ⟨hsub, Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), h0⟩
    | succ t ih =>
      intro j hj
      obtain ⟨hkj, _, _⟩ := accQuiverK_spec hX parity t hj
      have hb := twoMidIdx_mem_Icc hX hkj hj
      obtain ⟨hsub_k, hx0_k, hxk_k, hsum_k⟩ := ih (lt_of_le_of_lt hkj hj)
      rw [accQuiverTraceSteps_succ, accQuiverDP_succ]
      refine ⟨fun q hq ↦ ?_,
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx0_k),
        Finset.mem_insert_self _ _,
        by linarith [prefixMSE_insert_twoMidIdx_le hX hkj hj hx0_k hxk_k]⟩
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hx_mem hj
      · rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hx_mem (lt_of_le_of_lt hb.2 hj)
        · exact hsub_k hq
  obtain ⟨hsub, hx0, hxd, hsum⟩ := h_inv (decide (s % 2 = 1)) (s / 2 - 1) hd1
  rw [← accQuiverTrace_of_ge_two X hs (d - 1)] at hsub hx0 hxd hsum
  have hcov : IsCoveringQ (accQuiverTrace X s (d - 1)) X := isCoveringQ_iff.mpr fun ℓ ↦
    ⟨⟨xAt X 0, hx0, by rw [← xAt_of_lt X ℓ.isLt]; exact xAt_monotone hX (Nat.zero_le ℓ.1) ℓ.isLt⟩,
      ⟨xAt X (d - 1), hxd,
        by rw [← xAt_of_lt X ℓ.isLt]; exact xAt_monotone hX (Nat.le_pred_of_lt ℓ.isLt) hd1⟩⟩
  have h_eq : (∑ ℓ : Fin d, if ℓ.1 ≤ d - 1 then
      (upperQuant (accQuiverTrace X s (d - 1)) (X ℓ) - X ℓ) *
        (X ℓ - lowerQuant (accQuiverTrace X s (d - 1)) (X ℓ)) else 0) =
      asqMSE (accQuiverTrace X s (d - 1)) X := by
    rw [asqMSE_def]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    exact ite_eq_left_iff.mpr fun hℓ ↦ False.elim (hℓ (Nat.le_pred_of_lt ℓ.isLt))
  rw [h_eq, accQuiverDP_eq_optMSE hd hX hs] at hsum
  have hcard := accQuiverTrace_card_le X hs (d - 1)
  exact ⟨hsub, hcard, hcov, le_antisymm hsum (optMSE_le hcard hcov)⟩

/-- **Halved SMAWK Query Complexity of Accelerated QUIVER**: for nonempty sorted `X` and
`2 ≤ s`, Accelerated QUIVER performs at most `24 * d * (s / 2 - 1)` two-step transition-matrix
queries across its `s / 2 - 1` SMAWK invocations. -/
theorem accQuiverQueries_le {d : ℕ} (hd : 0 < d) {X : EuclideanSpace ℝ (Fin d)}
    (hX : Monotone X) {s : ℕ} (hs : 2 ≤ s) :
    accQuiverQueries X s ≤ 24 * d * (s / 2 - 1) := by
  have hsteps : ∀ (p : Bool) (t : ℕ), accQuiverQueriesSteps X p t ≤ 24 * d * t := by
    intro p t; induction t with
    | zero => simp [accQuiverQueriesSteps]
    | succ t ih =>
      change accQuiverQueriesSteps X p t + _ ≤ 24 * d * (t + 1)
      have hstep : (by
            classical
            exact Optimization.smawkQueries
              (Optimization.dpMatrix (accQuiverDP X p t) (twoStepCost X) 0)
              (Optimization.natRangeList 0 (d - 1)) (Optimization.natRangeList 0 (d - 1))) ≤
          24 * (d - 1 + 1 - 0) := by
        classical
        exact (bounded_quadrangle_dp_step_eq_smawk
          (twoStepCost_quadrangle_pred hd hX) (accQuiverDP X p t) (Nat.zero_le (d - 1))).2.1
      rw [show d - 1 + 1 - 0 = d by omega] at hstep
      exact (Nat.add_le_add ih hstep).trans_eq (by ring)
  rw [accQuiverQueries_of_ge_two X hs]
  exact hsteps (decide (s % 2 = 1)) (s / 2 - 1)

end AcceleratedQuiver

section TwoMidpointObstruction

/-- Continuous two-midpoint quantization variance objective `Q(b, u)` over subarray `[a, c]`
for `b ≤ u`. -/
noncomputable def twoMidQuantObj {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (a c : ℕ)
    (b u : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc a c,
    if xAt X ℓ ≤ b then (b - xAt X ℓ) * (xAt X ℓ - xAt X a)
    else if xAt X ℓ ≤ u then (u - xAt X ℓ) * (xAt X ℓ - b)
    else (xAt X c - xAt X ℓ) * (xAt X ℓ - u)

theorem twoMidQuantObj_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (a c : ℕ) (b u : ℝ) :
    twoMidQuantObj X a c b u =
      ∑ ℓ ∈ Finset.Icc a c,
        if xAt X ℓ ≤ b then (b - xAt X ℓ) * (xAt X ℓ - xAt X a)
        else if xAt X ℓ ≤ u then (u - xAt X ℓ) * (xAt X ℓ - b)
        else (xAt X c - xAt X ℓ) * (xAt X ℓ - u) := by rfl

/-- Right-hand partial derivative `∂Q(b, u)/∂b` of `twoMidQuantObj X a c` with respect to `b`. -/
noncomputable def twoMidPartialB {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (a c : ℕ)
    (b u : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc a c,
    if xAt X ℓ ≤ b then xAt X ℓ - xAt X a else if xAt X ℓ ≤ u then -(u - xAt X ℓ) else 0

theorem twoMidPartialB_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (a c : ℕ) (b u : ℝ) :
    twoMidPartialB X a c b u =
      ∑ ℓ ∈ Finset.Icc a c,
        if xAt X ℓ ≤ b then xAt X ℓ - xAt X a
        else if xAt X ℓ ≤ u then -(u - xAt X ℓ) else 0 := by rfl

/-- Right-hand partial derivative `∂Q(b, u)/∂u` of `twoMidQuantObj X a c` with respect to `u`. -/
noncomputable def twoMidPartialU {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (a c : ℕ)
    (b u : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc a c,
    if xAt X ℓ ≤ b then 0 else if xAt X ℓ ≤ u then xAt X ℓ - b else -(xAt X c - xAt X ℓ)

theorem twoMidPartialU_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (a c : ℕ) (b u : ℝ) :
    twoMidPartialU X a c b u =
      ∑ ℓ ∈ Finset.Icc a c,
        if xAt X ℓ ≤ b then 0
        else if xAt X ℓ ≤ u then xAt X ℓ - b else -(xAt X c - xAt X ℓ) := by rfl

/-- Evaluating `twoMidQuantObj X a c` at `(x_i, x_j)` with `a ≤ i ≤ j ≤ c < d` recovers the
three-interval cost `C[a, i] + C[i, j] + C[j, c]`. -/
theorem twoMidQuantObj_xAt_eq {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {a i j c : ℕ} (hai : a ≤ i) (hij : i ≤ j) (hjc : j ≤ c) (hcd : c < d) :
    twoMidQuantObj X a c (xAt X i) (xAt X j) =
      intervalCost X a i + intervalCost X i j + intervalCost X j c := by
  rw [twoMidQuantObj_def, sum_Icc_split_Ioc _ (hai.trans hij) hjc, sum_Icc_split_Ioc _ hai hij,
    intervalCost_def, intervalCost_eq_Ioc X hij, intervalCost_eq_Ioc X hjc]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [Finset.mem_Icc] at hℓ
      simp [xAt_monotone hX hℓ.2 (lt_of_le_of_lt (hij.trans hjc) hcd)]
    · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [Finset.mem_Ioc] at hℓ
      have hge_i := xAt_monotone hX hℓ.1.le (lt_of_le_of_lt (hℓ.2.trans hjc) hcd)
      have hle_j := xAt_monotone hX hℓ.2 (lt_of_le_of_lt hjc hcd)
      split_ifs with hle_i
      · rw [le_antisymm hle_i hge_i]; ring
      · rfl
  · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [Finset.mem_Ioc] at hℓ
    have hge_j := xAt_monotone hX hℓ.1.le (lt_of_le_of_lt hℓ.2 hcd)
    have hij_x := xAt_monotone hX hij (lt_of_le_of_lt hjc hcd)
    split_ifs with hle_i hle_j
    · have heq_j : xAt X ℓ = xAt X j := le_antisymm (hle_i.trans hij_x) hge_j
      have heq_i : xAt X ℓ = xAt X i := le_antisymm hle_i (hij_x.trans hge_j)
      rw [heq_j] at heq_i ⊢; rw [← heq_i]; ring
    · rw [le_antisymm hle_j hge_j]; ring
    · rfl

/-- Partial derivative of `twoMidQuantObj X a c` with respect to `b` at any `b ∉ coordSet X`. -/
theorem hasDerivAt_twoMidQuantObj_left {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} {a c : ℕ}
    (hcd : c < d) {b : ℝ} (hb : b ∉ coordSet X) (u : ℝ) :
    HasDerivAt (fun b' ↦ twoMidQuantObj X a c b' u) (twoMidPartialB X a c b u) b := by
  have hfun : (fun b' ↦ twoMidQuantObj X a c b' u) = fun b' ↦ ∑ ℓ ∈ Finset.Icc a c,
      if xAt X ℓ ≤ b' then (b' - xAt X ℓ) * (xAt X ℓ - xAt X a)
      else if xAt X ℓ ≤ u then (u - xAt X ℓ) * (xAt X ℓ - b')
      else (xAt X c - xAt X ℓ) * (xAt X ℓ - u) := by ext b'; rw [twoMidQuantObj_def]
  rw [hfun, twoMidPartialB_def]
  refine HasDerivAt.fun_sum fun ℓ hℓ ↦ ?_
  have hℓd : ℓ < d := lt_of_le_of_lt (Finset.mem_Icc.mp hℓ).2 hcd
  have hne : xAt X ℓ ≠ b := fun heq ↦
    hb (mem_coordSet_iff.mpr ⟨⟨ℓ, hℓd⟩, by rwa [xAt_of_lt X hℓd] at heq⟩)
  refine hasDerivAt_ite_le hne
    (by simpa using ((hasDerivAt_id b).sub_const (xAt X ℓ)).mul_const (xAt X ℓ - xAt X a)) ?_
  split_ifs
  · simpa using HasDerivAt.const_mul (u - xAt X ℓ)
      ((hasDerivAt_const b (xAt X ℓ)).sub (hasDerivAt_id b))
  · exact hasDerivAt_const b _

/-- Partial derivative of `twoMidQuantObj X a c` with respect to `u` at any `u ∉ coordSet X`. -/
theorem hasDerivAt_twoMidQuantObj_right {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} {a c : ℕ}
    (hcd : c < d) (b : ℝ) {u : ℝ} (hu : u ∉ coordSet X) :
    HasDerivAt (fun u' ↦ twoMidQuantObj X a c b u') (twoMidPartialU X a c b u) u := by
  have hfun : (fun u' ↦ twoMidQuantObj X a c b u') = fun u' ↦ ∑ ℓ ∈ Finset.Icc a c,
      if xAt X ℓ ≤ b then (b - xAt X ℓ) * (xAt X ℓ - xAt X a)
      else if xAt X ℓ ≤ u' then (u' - xAt X ℓ) * (xAt X ℓ - b)
      else (xAt X c - xAt X ℓ) * (xAt X ℓ - u') := by ext u'; rw [twoMidQuantObj_def]
  rw [hfun, twoMidPartialU_def]
  refine HasDerivAt.fun_sum fun ℓ hℓ ↦ ?_
  by_cases hle_b : xAt X ℓ ≤ b
  · simp only [hle_b, ↓reduceIte]; exact hasDerivAt_const u _
  · simp only [hle_b, ↓reduceIte]
    have hℓd : ℓ < d := lt_of_le_of_lt (Finset.mem_Icc.mp hℓ).2 hcd
    have hne : xAt X ℓ ≠ u := fun heq ↦
      hu (mem_coordSet_iff.mpr ⟨⟨ℓ, hℓd⟩, by rwa [xAt_of_lt X hℓd] at heq⟩)
    exact hasDerivAt_ite_le hne
      (by simpa using ((hasDerivAt_id u).sub_const (xAt X ℓ)).mul_const (xAt X ℓ - b))
      (by
        simpa using HasDerivAt.const_mul (xAt X c - xAt X ℓ)
          ((hasDerivAt_const u (xAt X ℓ)).sub (hasDerivAt_id u)))

/-- **Non-Uniqueness of Two-Midpoint Sign-Change Pairs**: there exists a strictly increasing
sorted vector `X ∈ ℝ^6` and two distinct interior index pairs `(i₁, j₁) ≠ (i₂, j₂)`
(`0 < i < j < 5`) at both of which `twoMidPartialB` and `twoMidPartialU` strictly cross zero
from negative to positive, with strictly unequal objective values `Q(x_{i₂}, x_{j₂}) <
Q(x_{i₁}, x_{j₁})`. -/
theorem exists_distinct_twoMid_signChange :
    ∃ (X : EuclideanSpace ℝ (Fin 6)) (i₁ j₁ i₂ j₂ : ℕ),
      StrictMono X ∧
      (i₁, j₁) ≠ (i₂, j₂) ∧
      0 < i₁ ∧ i₁ < j₁ ∧ j₁ < 5 ∧
      0 < i₂ ∧ i₂ < j₂ ∧ j₂ < 5 ∧
      twoMidPartialB X 0 5 (xAt X (i₁ - 1)) (xAt X j₁) < 0 ∧
      0 < twoMidPartialB X 0 5 (xAt X i₁) (xAt X j₁) ∧
      twoMidPartialU X 0 5 (xAt X i₁) (xAt X (j₁ - 1)) < 0 ∧
      0 < twoMidPartialU X 0 5 (xAt X i₁) (xAt X j₁) ∧
      twoMidPartialB X 0 5 (xAt X (i₂ - 1)) (xAt X j₂) < 0 ∧
      0 < twoMidPartialB X 0 5 (xAt X i₂) (xAt X j₂) ∧
      twoMidPartialU X 0 5 (xAt X i₂) (xAt X (j₂ - 1)) < 0 ∧
      0 < twoMidPartialU X 0 5 (xAt X i₂) (xAt X j₂) ∧
      twoMidQuantObj X 0 5 (xAt X i₂) (xAt X j₂) <
        twoMidQuantObj X 0 5 (xAt X i₁) (xAt X j₁) := by
  let v : Fin 6 → ℝ := fun i ↦
    match i.1 with | 0 => 0 | 1 => 6 | 2 => 8 | 3 => 12 | 4 => 14 | _ => 21
  let X : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 v
  have hx : ∀ k : Fin 6, X k = v k := fun _ ↦ rfl
  have hIcc : Finset.Icc 0 5 = ({0, 1, 2, 3, 4, 5} : Finset ℕ) := by
    ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  refine ⟨X, 1, 3, 2, 4, ?_, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp only [Fin.lt_def, hx, v] at hab ⊢ <;>
      first | omega | norm_num
  all_goals
    norm_num [twoMidPartialB_def, twoMidPartialU_def, twoMidQuantObj_def, hIcc, xAt_of_lt, hx, v]

end TwoMidpointObstruction

end Papers.arxiv_2402_03158

end

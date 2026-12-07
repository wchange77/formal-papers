module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Li, "Guaranteed Fast Implementation of
   the Split Covariance Intersection Filter: Nested Newton Method Thanks to the Fourth-Order
   Convexity of w-Optimization", arXiv:2606.09505 (v1), https://arxiv.org/abs/2606.09505v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2606_09505.ProblemSetup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nested Newton Method: Formalism, Envelopes, and One-Step Nestedness

Formalization of Section 4 (`sec:nested_newton`, Subsections 4.1 and the one-step nestedness of
4.2) of Hao Li, *"Guaranteed Fast Implementation of the Split Covariance Intersection Filter:
Nested Newton Method Thanks to the Fourth-Order Convexity of $w$-Optimization"*,
`arXiv:2606.09505v1`.

For an objective $f : \mathbb{R} \to \mathbb{R}$ possessing both second-order convexity
(`IsSecondOrderConvexOn f [a, b]`) and fourth-order convexity (`IsFourthOrderConvexOn f [a, b]`),
and an initial bracket $[a, b]$ with $f'(a) < 0 < f'(b)$, the Nested Newton method updates both
endpoints simultaneously by solving the quadratic derivative majorant rooted at $a$ and the
quadratic derivative minorant rooted at $b$.

## Main declarations

* Higher-order convexity calculus on closed intervals:
  `monotoneOn_deriv_of_isSecondOrderConvexOn`, `convexOn_of_contDiff_isSecondOrderConvexOn`,
  `convexOn_iteratedDeriv_two_of_isFourthOrderConvexOn`.
* Nested Newton operators and quadratic envelopes:
  `nestedNewtonSlope`, `nestedNewtonLeft`, `nestedNewtonRight`, `nestedNewtonStep`,
  `nestedNewtonIter`, `nestedNewtonMajorant`, `nestedNewtonMinorant`, with `_def` unfolding
  lemmas and reduction to the classical Newton step when `nestedNewtonSlope f a b = 0`.
* Quadratic envelope bounds, discriminant/denominator positivity, and one-step nestedness:
  `iteratedDeriv_two_le_secant`, `deriv_le_nestedNewtonMajorant`, `nestedNewtonMinorant_le_deriv`,
  `discriminant_left_nonneg`, `discriminant_left_pos`, `denom_left_pos`,
  `nestedNewtonMajorant_nestedNewtonLeft_eq_zero`, `nestedNewtonLeft_gt_left`,
  `nestedNewtonLeft_le_right`, `nestedNewtonLeft_lt_right`, `nestedNewtonLeft_le_root`,
  symmetric right-step bounds (`discriminant_right_nonneg`, `discriminant_right_pos`,
  `denom_right_pos`, `nestedNewtonMinorant_nestedNewtonRight_eq_zero`,
  `nestedNewtonRight_lt_right`, `left_le_nestedNewtonRight`, `left_lt_nestedNewtonRight`,
  `root_le_nestedNewtonRight`), `exists_root_Ioo_of_deriv_neg_pos`, `nestedNewton_mem_Icc`, and
  `nestedNewton_Icc_subset`.

## Source correspondence

* `LI_Hao_EFISCIF.tex`:
  * `\label{eq:fx_convexC2}`, `\label{eq:fx_convexC4}`:
    `monotoneOn_deriv_of_isSecondOrderConvexOn`, `convexOn_of_contDiff_isSecondOrderConvexOn`,
    `convexOn_iteratedDeriv_two_of_isFourthOrderConvexOn`.
  * `\label{eq:nested_newton}`: `nestedNewtonSlope`, `nestedNewtonLeft`, `nestedNewtonRight`,
    `nestedNewtonStep`, `nestedNewtonIter`, `nestedNewtonLeft_of_slope_eq_zero`,
    `nestedNewtonRight_of_slope_eq_zero`.
  * `\label{eq:gx_def}`, `\label{eq:gx_geq_dot_f}`: `nestedNewtonMajorant`,
    `nestedNewtonMinorant`, `deriv_le_nestedNewtonMajorant`, `nestedNewtonMinorant_le_deriv`.
  * `\label{eq:nestedness}`, `\label{eq:xa_star_leq_x_star}`: `nestedNewtonLeft_gt_left`,
    `nestedNewtonLeft_le_root`, `root_le_nestedNewtonRight`, `nestedNewtonRight_lt_right`,
    `exists_root_Ioo_of_deriv_neg_pos`, `nestedNewton_mem_Icc`, `nestedNewton_Icc_subset`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_09505

/-! ### Higher-Order Convexity Calculus on Closed Intervals -/

section ConvexityCalculus

private lemma iteratedDeriv_two_eq (f : ℝ → ℝ) :
    iteratedDeriv 2 f = deriv (deriv f) := by
  ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma contDiffAt_deriv_of_contDiffAt {f : ℝ → ℝ} {a b x : ℝ} (n : ℕ)
    (hC : ∀ y ∈ Set.Icc a b, ContDiffAt ℝ (n + 1 : ℕ) f y) (hx : x ∈ Set.Icc a b) :
    ContDiffAt ℝ n (deriv f) x :=
  (hC x hx).derivWithin (by norm_cast)

private lemma contDiffAt_deriv_of_contDiffAt4 {f : ℝ → ℝ} {a b x : ℝ} (n : ℕ) (hn : n ≤ 3)
    (hC4 : ∀ y ∈ Set.Icc a b, ContDiffAt ℝ 4 f y) (hx : x ∈ Set.Icc a b) :
    ContDiffAt ℝ n (deriv f) x :=
  (hC4 x hx).derivWithin (by norm_cast; omega)

/-- A `C^2` function satisfying `IsSecondOrderConvexOn f (Set.Icc a b)` has monotone first
derivative on `[a, b]`. -/
theorem monotoneOn_deriv_of_isSecondOrderConvexOn {f : ℝ → ℝ} {a b : ℝ}
    (hC2 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a b)) :
    MonotoneOn (deriv f) (Set.Icc a b) := by
  have hC1 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ (1 : ℕ) (deriv f) x :=
    fun x hx ↦ contDiffAt_deriv_of_contDiffAt 1 hC2 hx
  have hcont : ContinuousOn (deriv f) (Set.Icc a b) :=
    fun x hx ↦ (hC1 x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (deriv f) (interior (Set.Icc a b)) :=
    fun x hx ↦ (hC1 x (interior_subset hx)).differentiableAt_one.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff fun x hx ↦ ?_
  rw [← iteratedDeriv_two_eq]
  exact h2 x (interior_subset hx)

/-- A `C^2` function satisfying `IsSecondOrderConvexOn f (Set.Icc a b)` is convex on `[a, b]`.
-/
theorem convexOn_of_contDiff_isSecondOrderConvexOn {f : ℝ → ℝ} {a b : ℝ}
    (hC2 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a b)) :
    ConvexOn ℝ (Set.Icc a b) f := by
  have hcont : ContinuousOn f (Set.Icc a b) :=
    fun x hx ↦ (hC2 x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc a b)) :=
    fun x hx ↦ ((hC2 x (interior_subset hx)).differentiableAt (by norm_num)).differentiableWithinAt
  exact (monotoneOn_deriv_of_isSecondOrderConvexOn hC2 h2).mono interior_subset
    |>.convexOn_of_deriv (convex_Icc a b) hcont hdiff

/-- A `C^4` function satisfying `IsFourthOrderConvexOn f (Set.Icc a b)` has convex second
derivative `iteratedDeriv 2 f` on `[a, b]`. -/
theorem convexOn_iteratedDeriv_two_of_isFourthOrderConvexOn {f : ℝ → ℝ} {a b : ℝ}
    (hC4 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 4 f x)
    (h4 : IsFourthOrderConvexOn f (Set.Icc a b)) :
    ConvexOn ℝ (Set.Icc a b) (iteratedDeriv 2 f) := by
  have hC2 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 (iteratedDeriv 2 f) x := fun x hx ↦ by
    rw [iteratedDeriv_two_eq]
    exact contDiffAt_deriv_of_contDiffAt 2
      (fun y hy ↦ contDiffAt_deriv_of_contDiffAt4 3 (by omega) hC4 hy) hx
  exact convexOn_of_contDiff_isSecondOrderConvexOn hC2
    ((isFourthOrderConvexOn_iff_isSecondOrderConvexOn_iteratedDeriv_two f (Set.Icc a b)).mp h4)

end ConvexityCalculus

/-! ### Nested Newton Operators and Quadratic Envelopes -/

section Operators

/-- Secant slope `(f''(b) - f''(a)) / (b - a)` of the second derivative on `[a, b]`. -/
def nestedNewtonSlope (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (iteratedDeriv 2 f b - iteratedDeriv 2 f a) / (b - a)

/-- Definitional unfolding of `nestedNewtonSlope`. -/
theorem nestedNewtonSlope_def (f : ℝ → ℝ) (a b : ℝ) :
    nestedNewtonSlope f a b = (iteratedDeriv 2 f b - iteratedDeriv 2 f a) / (b - a) :=
  rfl

/-- Left Nested Newton update point on `[a, b]`, solving the quadratic derivative majorant
rooted at `a`. -/
def nestedNewtonLeft (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  a - (2 * deriv f a) /
    (iteratedDeriv 2 f a + √(iteratedDeriv 2 f a ^ 2 - 2 * deriv f a * nestedNewtonSlope f a b))

/-- Definitional unfolding of `nestedNewtonLeft`. -/
theorem nestedNewtonLeft_def (f : ℝ → ℝ) (a b : ℝ) :
    nestedNewtonLeft f a b = a - (2 * deriv f a) /
      (iteratedDeriv 2 f a +
        √(iteratedDeriv 2 f a ^ 2 - 2 * deriv f a * nestedNewtonSlope f a b)) :=
  rfl

/-- Right Nested Newton update point on `[a, b]`, solving the quadratic derivative minorant
rooted at `b`. -/
def nestedNewtonRight (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  b - (2 * deriv f b) /
    (iteratedDeriv 2 f b + √(iteratedDeriv 2 f b ^ 2 - 2 * deriv f b * nestedNewtonSlope f a b))

/-- Definitional unfolding of `nestedNewtonRight`. -/
theorem nestedNewtonRight_def (f : ℝ → ℝ) (a b : ℝ) :
    nestedNewtonRight f a b = b - (2 * deriv f b) /
      (iteratedDeriv 2 f b +
        √(iteratedDeriv 2 f b ^ 2 - 2 * deriv f b * nestedNewtonSlope f a b)) :=
  rfl

/-- One simultaneous two-sided Nested Newton bracket step on `p = (a, b)`. -/
def nestedNewtonStep (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if p.1 < p.2 then
    (if deriv f p.1 < 0 then nestedNewtonLeft f p.1 p.2 else p.1,
     if 0 < deriv f p.2 then nestedNewtonRight f p.1 p.2 else p.2)
  else p

/-- Definitional unfolding of `nestedNewtonStep`. -/
theorem nestedNewtonStep_def (f : ℝ → ℝ) (p : ℝ × ℝ) :
    nestedNewtonStep f p =
      if p.1 < p.2 then
        (if deriv f p.1 < 0 then nestedNewtonLeft f p.1 p.2 else p.1,
         if 0 < deriv f p.2 then nestedNewtonRight f p.1 p.2 else p.2)
      else p :=
  rfl

/-- The `n`-th bracket pair generated by iterating `nestedNewtonStep f` from `p`. -/
def nestedNewtonIter (f : ℝ → ℝ) (p : ℝ × ℝ) (n : ℕ) : ℝ × ℝ :=
  (nestedNewtonStep f)^[n] p

/-- Definitional unfolding of `nestedNewtonIter`. -/
theorem nestedNewtonIter_def (f : ℝ → ℝ) (p : ℝ × ℝ) (n : ℕ) :
    nestedNewtonIter f p n = (nestedNewtonStep f)^[n] p :=
  rfl

/-- Zero-th iterate of `nestedNewtonIter`. -/
@[simp, grind =]
theorem nestedNewtonIter_zero (f : ℝ → ℝ) (p : ℝ × ℝ) :
    nestedNewtonIter f p 0 = p :=
  rfl

/-- Successor iterate of `nestedNewtonIter`. -/
@[simp, grind =]
theorem nestedNewtonIter_succ (f : ℝ → ℝ) (p : ℝ × ℝ) (n : ℕ) :
    nestedNewtonIter f p (n + 1) = nestedNewtonStep f (nestedNewtonIter f p n) :=
  Function.iterate_succ_apply' (nestedNewtonStep f) n p

/-- Quadratic majorant of `deriv f` on `[a, b]` anchored at `a`. -/
def nestedNewtonMajorant (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  deriv f a + iteratedDeriv 2 f a * (x - a) + (nestedNewtonSlope f a b / 2) * (x - a) ^ 2

/-- Definitional unfolding of `nestedNewtonMajorant`. -/
theorem nestedNewtonMajorant_def (f : ℝ → ℝ) (a b x : ℝ) :
    nestedNewtonMajorant f a b x =
      deriv f a + iteratedDeriv 2 f a * (x - a) + (nestedNewtonSlope f a b / 2) * (x - a) ^ 2 :=
  rfl

/-- Quadratic minorant of `deriv f` on `[a, b]` anchored at `b`. -/
def nestedNewtonMinorant (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  deriv f b + iteratedDeriv 2 f b * (x - b) + (nestedNewtonSlope f a b / 2) * (x - b) ^ 2

/-- Definitional unfolding of `nestedNewtonMinorant`. -/
theorem nestedNewtonMinorant_def (f : ℝ → ℝ) (a b x : ℝ) :
    nestedNewtonMinorant f a b x =
      deriv f b + iteratedDeriv 2 f b * (x - b) + (nestedNewtonSlope f a b / 2) * (x - b) ^ 2 :=
  rfl

/-- When `nestedNewtonSlope f a b = 0` and `0 < iteratedDeriv 2 f a`, `nestedNewtonLeft` reduces
to the classical Newton step `a - deriv f a / iteratedDeriv 2 f a`. -/
theorem nestedNewtonLeft_of_slope_eq_zero {f : ℝ → ℝ} {a b : ℝ}
    (hs : nestedNewtonSlope f a b = 0) (ha2 : 0 < iteratedDeriv 2 f a) :
    nestedNewtonLeft f a b = a - deriv f a / iteratedDeriv 2 f a := by
  rw [nestedNewtonLeft_def, hs]
  simp only [mul_zero, sub_zero, Real.sqrt_sq ha2.le]
  field_simp [ha2.ne']
  ring

/-- When `nestedNewtonSlope f a b = 0` and `0 < iteratedDeriv 2 f b`, `nestedNewtonRight` reduces
to the classical Newton step `b - deriv f b / iteratedDeriv 2 f b`. -/
theorem nestedNewtonRight_of_slope_eq_zero {f : ℝ → ℝ} {a b : ℝ}
    (hs : nestedNewtonSlope f a b = 0) (hb2 : 0 < iteratedDeriv 2 f b) :
    nestedNewtonRight f a b = b - deriv f b / iteratedDeriv 2 f b := by
  rw [nestedNewtonRight_def, hs]
  simp only [mul_zero, sub_zero, Real.sqrt_sq hb2.le]
  field_simp [hb2.ne']
  ring

end Operators

/-! ### Reflection Symmetry Helpers and Envelope Bounds -/

section ReflectionAndEnvelopes

/-- First derivative of `t ↦ f (-t)` at `x` equals `-deriv f (-x)`. -/
theorem deriv_comp_neg_eq (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun t ↦ f (-t)) x = -deriv f (-x) := by
  rw [← iteratedDeriv_one, iteratedDeriv_comp_neg 1 f x, iteratedDeriv_one]
  simp

/-- Second iterated derivative of `t ↦ f (-t)` at `x` equals `iteratedDeriv 2 f (-x)`. -/
theorem iteratedDeriv_two_comp_neg_eq (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 (fun t ↦ f (-t)) x = iteratedDeriv 2 f (-x) := by
  rw [iteratedDeriv_comp_neg 2 f x]
  simp

/-- Transfer of `ContDiffAt ℝ 4` on `[a, b]` to `t ↦ f (-t)` on `[-b, -a]`. -/
theorem contDiffAt4_comp_neg {f : ℝ → ℝ} {a b : ℝ}
    (hC4 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 4 f x) :
    ∀ x ∈ Set.Icc (-b) (-a), ContDiffAt ℝ 4 (fun t ↦ f (-t)) x :=
  fun x hx ↦ (hC4 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).comp x contDiff_neg.contDiffAt

/-- Even-order convexity transfers under reflection `t ↦ f (-t)` from `[a, b]` to `[-b, -a]`.
-/
theorem isOrderConvexOn_comp_neg {m : ℕ} (hm : Even m) {f : ℝ → ℝ} {a b : ℝ}
    (h : IsOrderConvexOn m f (Set.Icc a b)) :
    IsOrderConvexOn m (fun t ↦ f (-t)) (Set.Icc (-b) (-a)) := by
  intro x hx
  rw [iteratedDeriv_comp_neg m f x, smul_eq_mul, hm.neg_one_pow, one_mul]
  exact h (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- Secant slope reflection identity for `t ↦ f (-t)`. -/
theorem nestedNewtonSlope_comp_neg (f : ℝ → ℝ) (a b : ℝ) :
    nestedNewtonSlope (fun t ↦ f (-t)) (-b) (-a) = -nestedNewtonSlope f a b := by
  rw [nestedNewtonSlope_def, nestedNewtonSlope_def, iteratedDeriv_two_comp_neg_eq,
    iteratedDeriv_two_comp_neg_eq, neg_neg, neg_neg]
  ring

/-- Reflection duality between `nestedNewtonLeft` and `nestedNewtonRight`. -/
theorem nestedNewtonLeft_comp_neg (f : ℝ → ℝ) (a b : ℝ) :
    nestedNewtonLeft (fun t ↦ f (-t)) (-b) (-a) = -nestedNewtonRight f a b := by
  rw [nestedNewtonLeft_def, nestedNewtonRight_def, deriv_comp_neg_eq,
    iteratedDeriv_two_comp_neg_eq, nestedNewtonSlope_comp_neg, neg_neg]
  have h1 : 2 * -deriv f b = -(2 * deriv f b) := by ring
  have h2 : iteratedDeriv 2 f b ^ 2 - -(2 * deriv f b) * -nestedNewtonSlope f a b =
      iteratedDeriv 2 f b ^ 2 - 2 * deriv f b * nestedNewtonSlope f a b := by ring
  rw [h1, h2]
  ring

/-- Reflection duality between `nestedNewtonRight` and `nestedNewtonLeft`. -/
theorem nestedNewtonRight_comp_neg (f : ℝ → ℝ) (a b : ℝ) :
    nestedNewtonRight (fun t ↦ f (-t)) (-b) (-a) = -nestedNewtonLeft f a b := by
  rw [nestedNewtonRight_def, nestedNewtonLeft_def, deriv_comp_neg_eq,
    iteratedDeriv_two_comp_neg_eq, nestedNewtonSlope_comp_neg, neg_neg]
  have h1 : 2 * -deriv f a = -(2 * deriv f a) := by ring
  have h2 : iteratedDeriv 2 f a ^ 2 - -(2 * deriv f a) * -nestedNewtonSlope f a b =
      iteratedDeriv 2 f a ^ 2 - 2 * deriv f a * nestedNewtonSlope f a b := by ring
  rw [h1, h2]
  ring

/-- Reflection duality between `nestedNewtonMajorant` and `nestedNewtonMinorant`. -/
theorem nestedNewtonMajorant_comp_neg (f : ℝ → ℝ) (a b x : ℝ) :
    nestedNewtonMajorant (fun t ↦ f (-t)) (-b) (-a) (-x) = -nestedNewtonMinorant f a b x := by
  rw [nestedNewtonMajorant_def, nestedNewtonMinorant_def, deriv_comp_neg_eq,
    iteratedDeriv_two_comp_neg_eq, nestedNewtonSlope_comp_neg, neg_neg]
  ring

/-- Secant upper bound on `iteratedDeriv 2 f` over `[a, b]` for fourth-order convex functions. -/
theorem iteratedDeriv_two_le_secant {f : ℝ → ℝ} {a b x : ℝ} (hab : a < b)
    (hC4 : ∀ y ∈ Set.Icc a b, ContDiffAt ℝ 4 f y)
    (h4 : IsFourthOrderConvexOn f (Set.Icc a b))
    (hx : x ∈ Set.Icc a b) :
    iteratedDeriv 2 f x ≤ iteratedDeriv 2 f a + nestedNewtonSlope f a b * (x - a) := by
  have hconv := convexOn_iteratedDeriv_two_of_isFourthOrderConvexOn hC4 h4
  have hba : 0 < b - a := sub_pos.mpr hab
  set t : ℝ := (x - a) / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hba.le
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hba).mpr (sub_le_sub_right hx.2 a))
  have hcomb : (1 - t) • a + t • b = x := by
    simp only [smul_eq_mul, t]; field_simp [hba.ne']; ring
  have hineq := hconv.2 (Set.left_mem_Icc.2 hab.le) (Set.right_mem_Icc.2 hab.le) ht1 ht0 (by ring)
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hineq
  have hrhs : (1 - t) * iteratedDeriv 2 f a + t * iteratedDeriv 2 f b =
      iteratedDeriv 2 f a + nestedNewtonSlope f a b * (x - a) := by
    simp only [nestedNewtonSlope_def, t]; field_simp [hba.ne']; ring
  linarith

/-- Quadratic derivative majorant bound: `deriv f x ≤ nestedNewtonMajorant f a b x` for all
`x ∈ [a, b]`. -/
theorem deriv_le_nestedNewtonMajorant {f : ℝ → ℝ} {a b x : ℝ} (hab : a < b)
    (hC4 : ∀ y ∈ Set.Icc a b, ContDiffAt ℝ 4 f y)
    (h4 : IsFourthOrderConvexOn f (Set.Icc a b))
    (hx : x ∈ Set.Icc a b) :
    deriv f x ≤ nestedNewtonMajorant f a b x := by
  let g : ℝ → ℝ := fun y ↦ nestedNewtonMajorant f a b y - deriv f y
  have hderiv : ∀ y ∈ Set.Icc a b,
      HasDerivAt g (iteratedDeriv 2 f a + nestedNewtonSlope f a b * (y - a) -
        iteratedDeriv 2 f y) y := by
    intro y hy
    have h1 : HasDerivAt (fun z ↦ deriv f a + iteratedDeriv 2 f a * (z - a))
        (iteratedDeriv 2 f a) y := by
      simpa using (((hasDerivAt_id y).sub_const a).const_mul (iteratedDeriv 2 f a)).const_add
        (deriv f a)
    have h2 : HasDerivAt (fun z ↦ (nestedNewtonSlope f a b / 2) * (z - a) ^ 2)
        (nestedNewtonSlope f a b * (y - a)) y := by
      have hp : HasDerivAt (fun z : ℝ ↦ (z - a) * (z - a)) (1 * (y - a) + (y - a) * 1) y :=
        ((hasDerivAt_id y).sub_const a).mul ((hasDerivAt_id y).sub_const a)
      convert hp.const_mul (nestedNewtonSlope f a b / 2) using 1
      · ext z; ring
      · ring
    have h3 : HasDerivAt (deriv f) (iteratedDeriv 2 f y) y := by
      rw [iteratedDeriv_two_eq]
      exact (contDiffAt_deriv_of_contDiffAt4 1 (by omega) hC4 hy).differentiableAt_one.hasDerivAt
    exact (h1.add h2).sub h3
  have hmono : MonotoneOn g (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun y hy ↦ (hderiv y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hderiv y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      fun y hy ↦ ?_
    rw [(hderiv y (interior_subset hy)).deriv]
    exact sub_nonneg.mpr (iteratedDeriv_two_le_secant hab hC4 h4 (interior_subset hy))
  have hle : g a ≤ g x := hmono (Set.left_mem_Icc.2 hab.le) hx hx.1
  have hga : g a = 0 := by simp [g, nestedNewtonMajorant_def]
  rw [hga] at hle
  exact sub_nonneg.mp hle

/-- Quadratic derivative minorant bound: `nestedNewtonMinorant f a b x ≤ deriv f x` for all
`x ∈ [a, b]`. -/
theorem nestedNewtonMinorant_le_deriv {f : ℝ → ℝ} {a b x : ℝ} (hab : a < b)
    (hC4 : ∀ y ∈ Set.Icc a b, ContDiffAt ℝ 4 f y)
    (h4 : IsFourthOrderConvexOn f (Set.Icc a b))
    (hx : x ∈ Set.Icc a b) :
    nestedNewtonMinorant f a b x ≤ deriv f x := by
  have hmaj := deriv_le_nestedNewtonMajorant (f := fun t ↦ f (-t)) (neg_lt_neg hab)
    (contDiffAt4_comp_neg hC4) (isOrderConvexOn_comp_neg (by decide) h4)
    (x := -x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [deriv_comp_neg_eq, nestedNewtonMajorant_comp_neg, neg_neg] at hmaj
  linarith

end ReflectionAndEnvelopes

/-! ### Discriminants, Denominators, and One-Step Nestedness -/

section OneStep

private lemma discriminant_left_eq_right_form (f : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b) :
    iteratedDeriv 2 f a ^ 2 - 2 * deriv f a * nestedNewtonSlope f a b =
      iteratedDeriv 2 f b ^ 2 - 2 * nestedNewtonSlope f a b * nestedNewtonMajorant f a b b := by
  rw [nestedNewtonSlope_def, nestedNewtonMajorant_def, nestedNewtonSlope_def]
  field_simp [sub_ne_zero.mpr hab.symm]
  ring

/-- Nonnegativity of the left Nested Newton discriminant when `f'(a) < 0 ≤ f'(b)`. -/
theorem discriminant_left_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hC4 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 4 f x)
    (h4 : IsFourthOrderConvexOn f (Set.Icc a b))
    (ha : deriv f a < 0) (hb : 0 ≤ deriv f b) :
    0 ≤ iteratedDeriv 2 f a ^ 2 - 2 * deriv f a * nestedNewtonSlope f a b := by
  by_cases hs : 0 ≤ nestedNewtonSlope f a b
  · nlinarith [sq_nonneg (iteratedDeriv 2 f a)]
  · push Not at hs
    rw [discriminant_left_eq_right_form f hab.ne]
    have hmaj : 0 ≤ nestedNewtonMajorant f a b b :=
      hb.trans (deriv_le_nestedNewtonMajorant hab hC4 h4 (Set.right_mem_Icc.2 hab.le))
    nlinarith [sq_nonneg (iteratedDeriv 2 f b)]

/-- Strict positivity of the left Nested Newton discriminant whenever the majorant at `b` is
strictly positive. -/
theorem discriminant_left_pos_of_majorant_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (ha : deriv f a < 0) (hmaj : 0 < nestedNewtonMajorant f a b b) :
    0 < iteratedDeriv 2 f a ^ 2 - 2 * deriv f a * nestedNewtonSlope f a b := by
  rcases lt_trichotomy (nestedNewtonSlope f a b) 0 with hs | hs | hs
  · rw [discriminant_left_eq_right_form f hab.ne]
    nlinarith [sq_nonneg (iteratedDeriv 2 f b)]
  · rw [hs, mul_zero, sub_zero]
    have hmaj_eq : nestedNewtonMajorant f a b b = deriv f a + iteratedDeriv 2 f a * (b - a) := by
      rw [nestedNewtonMajorant_def, hs]; ring
    have ha2 : 0 < iteratedDeriv 2 f a :=
      pos_of_mul_pos_left (by linarith) (sub_pos.mpr hab).le
    exact sq_pos_of_pos ha2
  · nlinarith [sq_nonneg (iteratedDeriv 2 f a)]

/-- Strict positivity of the left Nested Newton discriminant when `f'(a) < 0 < f'(b)`. -/
theorem discriminant_left_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hC4 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 4 f x)
    (h4 : IsFourthOrderConvexOn f (Set.Icc a b))
    (ha : deriv f a < 0) (hb : 0 < deriv f b) :
    0 < iteratedDeriv 2 f a ^ 2 - 2 * deriv f a * nestedNewtonSlope f a b :=
  discriminant_left_pos_of_majorant_pos hab ha
    (hb.trans_le (deriv_le_nestedNewtonMajorant hab hC4 h4 (Set.right_mem_Icc.2 hab.le)))

private lemma slope_eq_zero_of_discriminant_eq_zero {f : ℝ → ℝ} {a b : ℝ}
    (ha : deriv f a < 0) (ha2 : iteratedDeriv 2 f a = 0)
    (hD : iteratedDeriv 2 f a ^ 2 - 2 * deriv f a * nestedNewtonSlope f a b = 0) :
    nestedNewtonSlope f a b = 0 := by
  rw [ha2] at hD
  nlinarith

/-- Positivity of the left Nested Newton denominator when `f'(a) < 0 ≤ f'(b)`. -/
theorem denom_left_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hC4 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 4 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a b))
    (h4 : IsFourthOrderConvexOn f (Set.Icc a b))
    (ha : deriv f a < 0) (hb : 0 ≤ deriv f b) :
    0 < iteratedDeriv 2 f a +
      √(iteratedDeriv 2 f a ^ 2 - 2 * deriv f a * nestedNewtonSlope f a b) := by
  have hD : 0 ≤ iteratedDeriv 2 f a ^ 2 - 2 * deriv f a * nestedNewtonSlope f a b :=
    discriminant_left_nonneg hab hC4 h4 ha hb
  have ha2 : 0 ≤ iteratedDeriv 2 f a := h2 a (Set.left_mem_Icc.2 hab.le)
  have hsq : 0 ≤ √(iteratedDeriv 2 f a ^ 2 - 2 * deriv f a * nestedNewtonSlope f a b) :=
    Real.sqrt_nonneg _
  rcases eq_or_lt_of_le (add_nonneg ha2 hsq) with hzero | hpos
  · exfalso
    have ha2_eq : iteratedDeriv 2 f a = 0 := by linarith [ha2, hsq, hzero]
    have hsq_eq : √(iteratedDeriv 2 f a ^ 2 - 2 * deriv f a * nestedNewtonSlope f a b) = 0 := by
      linarith [ha2, hsq, hzero]
    have hD_eq : iteratedDeriv 2 f a ^ 2 - 2 * deriv f a * nestedNewtonSlope f a b = 0 :=
      (Real.sqrt_eq_zero hD).mp hsq_eq
    have hs_eq : nestedNewtonSlope f a b = 0 :=
      slope_eq_zero_of_discriminant_eq_zero ha ha2_eq hD_eq
    have hmaj_eq : nestedNewtonMajorant f a b b = deriv f a := by
      rw [nestedNewtonMajorant_def, ha2_eq, hs_eq]; ring
    have hmaj_ge : 0 ≤ nestedNewtonMajorant f a b b :=
      hb.trans (deriv_le_nestedNewtonMajorant hab hC4 h4 (Set.right_mem_Icc.2 hab.le))
    linarith
  · exact hpos

/-- The left Nested Newton update point is an exact root of `nestedNewtonMajorant f a b`. -/
theorem nestedNewtonMajorant_nestedNewtonLeft_eq_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hC4 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 4 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a b))
    (h4 : IsFourthOrderConvexOn f (Set.Icc a b))
    (ha : deriv f a < 0) (hb : 0 ≤ deriv f b) :
    nestedNewtonMajorant f a b (nestedNewtonLeft f a b) = 0 := by
  set A : ℝ := iteratedDeriv 2 f a
  set S : ℝ := nestedNewtonSlope f a b
  set D : ℝ := A ^ 2 - 2 * deriv f a * S
  have hD : 0 ≤ D := discriminant_left_nonneg hab hC4 h4 ha hb
  have hden : 0 < A + √D := denom_left_pos hab hC4 h2 h4 ha hb
  have hsq : A ^ 2 - √D ^ 2 = 2 * deriv f a * S := by linarith [Real.sq_sqrt hD]
  have hsub : nestedNewtonLeft f a b - a = -(2 * deriv f a) / (A + √D) := by
    rw [nestedNewtonLeft_def]; ring
  rw [nestedNewtonMajorant_def]
  change deriv f a + A * (nestedNewtonLeft f a b - a) +
    (S / 2) * (nestedNewtonLeft f a b - a) ^ 2 = 0
  rw [hsub]
  field_simp [hden.ne']
  linear_combination -deriv f a * hsq

/-- Strict left progress: `a < nestedNewtonLeft f a b` whenever `f'(a) < 0 ≤ f'(b)`. -/
theorem nestedNewtonLeft_gt_left {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hC4 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 4 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a b))
    (h4 : IsFourthOrderConvexOn f (Set.Icc a b))
    (ha : deriv f a < 0) (hb : 0 ≤ deriv f b) :
    a < nestedNewtonLeft f a b := by
  have hden := denom_left_pos hab hC4 h2 h4 ha hb
  have hpos : 0 < -(2 * deriv f a) /
      (iteratedDeriv 2 f a +
        √(iteratedDeriv 2 f a ^ 2 - 2 * deriv f a * nestedNewtonSlope f a b)) :=
    div_pos (by linarith) hden
  rw [neg_div] at hpos
  rw [nestedNewtonLeft_def]
  linarith

private lemma majorant_factorization (f : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hC4 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 4 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a b))
    (h4 : IsFourthOrderConvexOn f (Set.Icc a b))
    (ha : deriv f a < 0) (hb : 0 ≤ deriv f b) (x : ℝ) :
    nestedNewtonMajorant f a b x = (x - nestedNewtonLeft f a b) *
      ((iteratedDeriv 2 f a + nestedNewtonSlope f a b * (x - a)) +
        √(iteratedDeriv 2 f a ^ 2 - 2 * deriv f a * nestedNewtonSlope f a b)) / 2 := by
  set A : ℝ := iteratedDeriv 2 f a
  set S : ℝ := nestedNewtonSlope f a b
  set D : ℝ := A ^ 2 - 2 * deriv f a * S
  have hD : 0 ≤ D := discriminant_left_nonneg hab hC4 h4 ha hb
  have hden : 0 < A + √D := denom_left_pos hab hC4 h2 h4 ha hb
  have hsq : A ^ 2 - √D ^ 2 = 2 * deriv f a * S := by linarith [Real.sq_sqrt hD]
  have hzero := nestedNewtonMajorant_nestedNewtonLeft_eq_zero hab hC4 h2 h4 ha hb
  have hsub : nestedNewtonMajorant f a b x =
      nestedNewtonMajorant f a b x - nestedNewtonMajorant f a b (nestedNewtonLeft f a b) := by
    rw [hzero, sub_zero]
  rw [hsub, nestedNewtonMajorant_def, nestedNewtonMajorant_def]
  have hAS : A + S * (nestedNewtonLeft f a b - a) = √D := by
    rw [nestedNewtonLeft_def]
    have hdiff : a - 2 * deriv f a / (A + √D) - a = -(2 * deriv f a) / (A + √D) := by ring
    rw [hdiff]
    field_simp [hden.ne']
    linear_combination hsq
  have hmid : (x - nestedNewtonLeft f a b) * ((A + S * (x - a)) + √D) / 2 =
      (x - nestedNewtonLeft f a b) *
        ((A + S * (x - a)) + (A + S * (nestedNewtonLeft f a b - a))) / 2 := by
    rw [hAS]
  rw [hmid]
  ring

private lemma secant_nonneg_on_Icc {f : ℝ → ℝ} {a b x : ℝ} (hab : a < b)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) :
    0 ≤ iteratedDeriv 2 f a + nestedNewtonSlope f a b * (x - a) := by
  have ha2 : 0 ≤ iteratedDeriv 2 f a := h2 a (Set.left_mem_Icc.2 hab.le)
  have hb2 : 0 ≤ iteratedDeriv 2 f b := h2 b (Set.right_mem_Icc.2 hab.le)
  have hba : 0 < b - a := sub_pos.mpr hab
  have heq : iteratedDeriv 2 f a + nestedNewtonSlope f a b * (x - a) =
      ((b - x) * iteratedDeriv 2 f a + (x - a) * iteratedDeriv 2 f b) / (b - a) := by
    rw [nestedNewtonSlope_def]; field_simp [hba.ne']; ring
  rw [heq]
  exact div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) ha2)
    (mul_nonneg (sub_nonneg.mpr hx.1) hb2)) hba.le

/-- Weak right containment: `nestedNewtonLeft f a b ≤ b` whenever `f'(a) < 0 ≤ f'(b)`. -/
theorem nestedNewtonLeft_le_right {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hC4 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 4 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a b))
    (h4 : IsFourthOrderConvexOn f (Set.Icc a b))
    (ha : deriv f a < 0) (hb : 0 ≤ deriv f b) :
    nestedNewtonLeft f a b ≤ b := by
  set A : ℝ := iteratedDeriv 2 f a
  set B : ℝ := iteratedDeriv 2 f b
  set S : ℝ := nestedNewtonSlope f a b
  set D : ℝ := A ^ 2 - 2 * deriv f a * S
  have hD : 0 ≤ D := discriminant_left_nonneg hab hC4 h4 ha hb
  have hden : 0 < A + √D := denom_left_pos hab hC4 h2 h4 ha hb
  have hb2 : 0 ≤ B := h2 b (Set.right_mem_Icc.2 hab.le)
  rcases eq_or_lt_of_le (add_nonneg hb2 (Real.sqrt_nonneg D)) with hzero | hpos
  · have hB0 : B = 0 := by linarith [Real.sqrt_nonneg D, hzero]
    have hsq0 : √D = 0 := by linarith [hb2, hzero]
    have hD0 : D = 0 := (Real.sqrt_eq_zero hD).mp hsq0
    have hApos : 0 < A := by linarith
    have hS_eq : S = -A / (b - a) := by
      dsimp only [S, A, B] at hB0 ⊢
      rw [nestedNewtonSlope_def, hB0]
      ring
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    have hA_eq : A = -(2 * deriv f a) / (b - a) := by
      have h1 : A ^ 2 - 2 * deriv f a * S = 0 := hD0
      rw [hS_eq] at h1
      field_simp [hba] at h1 ⊢
      nlinarith
    have hL_eq : nestedNewtonLeft f a b = b := by
      rw [nestedNewtonLeft_def]
      change a - (2 * deriv f a) / (A + √D) = b
      rw [hsq0, add_zero, hA_eq]
      field_simp [hba, ha.ne]
      ring
    exact hL_eq.le
  · have hmaj : 0 ≤ nestedNewtonMajorant f a b b :=
      hb.trans (deriv_le_nestedNewtonMajorant hab hC4 h4 (Set.right_mem_Icc.2 hab.le))
    rw [majorant_factorization f hab hC4 h2 h4 ha hb b] at hmaj
    have hsec : A + S * (b - a) = B := by
      dsimp only [A, B, S]; rw [nestedNewtonSlope_def]; field_simp [(sub_pos.mpr hab).ne']; ring
    rw [hsec] at hmaj
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (by linarith) hpos)

/-- Strict right containment when `nestedNewtonMajorant f a b b > 0`. -/
theorem nestedNewtonLeft_lt_right_of_majorant_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hC4 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 4 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a b))
    (h4 : IsFourthOrderConvexOn f (Set.Icc a b))
    (ha : deriv f a < 0) (hb : 0 ≤ deriv f b)
    (hmaj : 0 < nestedNewtonMajorant f a b b) :
    nestedNewtonLeft f a b < b := by
  have hDpos := discriminant_left_pos_of_majorant_pos hab ha hmaj
  have hfac := majorant_factorization f hab hC4 h2 h4 ha hb b
  rw [hfac] at hmaj
  have hsec := secant_nonneg_on_Icc hab h2 (Set.right_mem_Icc.2 hab.le)
  have hden2 : 0 < (iteratedDeriv 2 f a + nestedNewtonSlope f a b * (b - a)) +
      √(iteratedDeriv 2 f a ^ 2 - 2 * deriv f a * nestedNewtonSlope f a b) :=
    add_pos_of_nonneg_of_pos hsec (Real.sqrt_pos.mpr hDpos)
  exact sub_pos.mp (pos_of_mul_pos_left (by linarith) hden2.le)

/-- Strict right containment `nestedNewtonLeft f a b < b` when `f'(a) < 0 < f'(b)`. -/
theorem nestedNewtonLeft_lt_right {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hC4 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 4 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a b))
    (h4 : IsFourthOrderConvexOn f (Set.Icc a b))
    (ha : deriv f a < 0) (hb : 0 < deriv f b) :
    nestedNewtonLeft f a b < b :=
  nestedNewtonLeft_lt_right_of_majorant_pos hab hC4 h2 h4 ha hb.le
    (hb.trans_le (deriv_le_nestedNewtonMajorant hab hC4 h4 (Set.right_mem_Icc.2 hab.le)))

/-- Left Nested Newton update never overshoots any stationary point in `[a, b]`. -/
theorem nestedNewtonLeft_le_root {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hC4 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 4 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a b))
    (h4 : IsFourthOrderConvexOn f (Set.Icc a b))
    (ha : deriv f a < 0) (hb : 0 ≤ deriv f b) :
    ∀ xstar ∈ Set.Icc a b, deriv f xstar = 0 → nestedNewtonLeft f a b ≤ xstar := by
  intro xstar hxstar hroot
  have hax : a < xstar := lt_of_le_of_ne hxstar.1 (fun heq ↦ by rw [← heq] at hroot; linarith)
  rcases eq_or_lt_of_le hxstar.2 with rfl | hxb
  · exact nestedNewtonLeft_le_right hab hC4 h2 h4 ha hb
  · have hmaj : 0 ≤ nestedNewtonMajorant f a b xstar := by
      rw [← hroot]; exact deriv_le_nestedNewtonMajorant hab hC4 h4 hxstar
    rw [majorant_factorization f hab hC4 h2 h4 ha hb xstar] at hmaj
    have hsec : 0 ≤ iteratedDeriv 2 f a + nestedNewtonSlope f a b * (xstar - a) :=
      secant_nonneg_on_Icc hab h2 hxstar
    have hD : 0 ≤ iteratedDeriv 2 f a ^ 2 - 2 * deriv f a * nestedNewtonSlope f a b :=
      discriminant_left_nonneg hab hC4 h4 ha hb
    have hsq : 0 ≤ √(iteratedDeriv 2 f a ^ 2 - 2 * deriv f a * nestedNewtonSlope f a b) :=
      Real.sqrt_nonneg _
    rcases eq_or_lt_of_le (add_nonneg hsec hsq) with hzero | hpos
    · exfalso
      have hsec0 : iteratedDeriv 2 f a + nestedNewtonSlope f a b * (xstar - a) = 0 := by
        linarith [hsec, hsq, hzero]
      have hsq0 : √(iteratedDeriv 2 f a ^ 2 - 2 * deriv f a * nestedNewtonSlope f a b) = 0 := by
        linarith [hsec, hsq, hzero]
      have hD0 : iteratedDeriv 2 f a ^ 2 - 2 * deriv f a * nestedNewtonSlope f a b = 0 :=
        (Real.sqrt_eq_zero hD).mp hsq0
      have hba : 0 < b - a := sub_pos.mpr hab
      have ha2 : 0 ≤ iteratedDeriv 2 f a := h2 a (Set.left_mem_Icc.2 hab.le)
      have hb2 : 0 ≤ iteratedDeriv 2 f b := h2 b (Set.right_mem_Icc.2 hab.le)
      have hsec_eq : (iteratedDeriv 2 f a + nestedNewtonSlope f a b * (xstar - a)) * (b - a) =
          (b - xstar) * iteratedDeriv 2 f a + (xstar - a) * iteratedDeriv 2 f b := by
        rw [nestedNewtonSlope_def]; field_simp [hba.ne']; ring
      have ha2_eq : iteratedDeriv 2 f a = 0 := by
        have h1 : 0 ≤ (b - xstar) * iteratedDeriv 2 f a := mul_nonneg (sub_pos.mpr hxb).le ha2
        have h2' : 0 ≤ (xstar - a) * iteratedDeriv 2 f b := mul_nonneg (sub_pos.mpr hax).le hb2
        have hmul0 : (b - xstar) * iteratedDeriv 2 f a = 0 := by
          rw [hsec0, zero_mul] at hsec_eq
          linarith
        rcases mul_eq_zero.mp hmul0 with h | h
        · linarith
        · exact h
      have hs_eq : nestedNewtonSlope f a b = 0 :=
        slope_eq_zero_of_discriminant_eq_zero ha ha2_eq hD0
      have hmaj_b : nestedNewtonMajorant f a b b = deriv f a := by
        rw [nestedNewtonMajorant_def, ha2_eq, hs_eq]; ring
      have hmaj_b_ge : 0 ≤ nestedNewtonMajorant f a b b :=
        hb.trans (deriv_le_nestedNewtonMajorant hab hC4 h4 (Set.right_mem_Icc.2 hab.le))
      linarith
    · exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (by linarith) hpos)

private lemma neg_deriv_neg_pos {f : ℝ → ℝ} {b : ℝ} (hb : 0 < deriv f b) :
    deriv (fun t ↦ f (-t)) (-b) < 0 := by
  rw [deriv_comp_neg_eq, neg_neg]; exact neg_lt_zero.mpr hb

private lemma neg_deriv_neg_nonneg {f : ℝ → ℝ} {a : ℝ} (ha : deriv f a ≤ 0) :
    0 ≤ deriv (fun t ↦ f (-t)) (-a) := by
  rw [deriv_comp_neg_eq, neg_neg]; exact neg_nonneg.mpr ha

/-- Nonnegativity of the right Nested Newton discriminant when `f'(a) ≤ 0 < f'(b)`. -/
theorem discriminant_right_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hC4 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 4 f x)
    (h4 : IsFourthOrderConvexOn f (Set.Icc a b))
    (ha : deriv f a ≤ 0) (hb : 0 < deriv f b) :
    0 ≤ iteratedDeriv 2 f b ^ 2 - 2 * deriv f b * nestedNewtonSlope f a b := by
  have h := discriminant_left_nonneg (neg_lt_neg hab) (contDiffAt4_comp_neg hC4)
    (isOrderConvexOn_comp_neg (by decide) h4) (neg_deriv_neg_pos hb) (neg_deriv_neg_nonneg ha)
  rw [iteratedDeriv_two_comp_neg_eq, deriv_comp_neg_eq, nestedNewtonSlope_comp_neg, neg_neg] at h
  linarith

/-- Strict positivity of the right Nested Newton discriminant whenever the minorant at `a` is
strictly negative. -/
theorem discriminant_right_pos_of_minorant_neg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hb : 0 < deriv f b) (hmin : nestedNewtonMinorant f a b a < 0) :
    0 < iteratedDeriv 2 f b ^ 2 - 2 * deriv f b * nestedNewtonSlope f a b := by
  have hmaj : 0 < nestedNewtonMajorant (fun t ↦ f (-t)) (-b) (-a) (-a) := by
    rw [nestedNewtonMajorant_comp_neg]; exact neg_pos.mpr hmin
  have h := discriminant_left_pos_of_majorant_pos (neg_lt_neg hab) (neg_deriv_neg_pos hb) hmaj
  rw [iteratedDeriv_two_comp_neg_eq, deriv_comp_neg_eq, nestedNewtonSlope_comp_neg, neg_neg] at h
  linarith

/-- Strict positivity of the right Nested Newton discriminant when `f'(a) < 0 < f'(b)`. -/
theorem discriminant_right_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hC4 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 4 f x)
    (h4 : IsFourthOrderConvexOn f (Set.Icc a b))
    (ha : deriv f a < 0) (hb : 0 < deriv f b) :
    0 < iteratedDeriv 2 f b ^ 2 - 2 * deriv f b * nestedNewtonSlope f a b :=
  discriminant_right_pos_of_minorant_neg hab hb
    ((nestedNewtonMinorant_le_deriv hab hC4 h4 (Set.left_mem_Icc.2 hab.le)).trans_lt ha)

/-- Positivity of the right Nested Newton denominator when `f'(a) ≤ 0 < f'(b)`. -/
theorem denom_right_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hC4 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 4 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a b))
    (h4 : IsFourthOrderConvexOn f (Set.Icc a b))
    (ha : deriv f a ≤ 0) (hb : 0 < deriv f b) :
    0 < iteratedDeriv 2 f b +
      √(iteratedDeriv 2 f b ^ 2 - 2 * deriv f b * nestedNewtonSlope f a b) := by
  have h := denom_left_pos (neg_lt_neg hab) (contDiffAt4_comp_neg hC4)
    (isOrderConvexOn_comp_neg (by decide) h2) (isOrderConvexOn_comp_neg (by decide) h4)
    (neg_deriv_neg_pos hb) (neg_deriv_neg_nonneg ha)
  rw [iteratedDeriv_two_comp_neg_eq, deriv_comp_neg_eq, nestedNewtonSlope_comp_neg, neg_neg] at h
  have hsq : 2 * -deriv f b * -nestedNewtonSlope f a b =
      2 * deriv f b * nestedNewtonSlope f a b := by ring
  rwa [hsq] at h

/-- The right Nested Newton update point is an exact root of `nestedNewtonMinorant f a b`. -/
theorem nestedNewtonMinorant_nestedNewtonRight_eq_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hC4 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 4 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a b))
    (h4 : IsFourthOrderConvexOn f (Set.Icc a b))
    (ha : deriv f a ≤ 0) (hb : 0 < deriv f b) :
    nestedNewtonMinorant f a b (nestedNewtonRight f a b) = 0 := by
  have h := nestedNewtonMajorant_nestedNewtonLeft_eq_zero (neg_lt_neg hab)
    (contDiffAt4_comp_neg hC4) (isOrderConvexOn_comp_neg (by decide) h2)
    (isOrderConvexOn_comp_neg (by decide) h4)
    (neg_deriv_neg_pos hb) (neg_deriv_neg_nonneg ha)
  rw [nestedNewtonLeft_comp_neg, nestedNewtonMajorant_comp_neg, neg_eq_zero] at h
  exact h

/-- Strict right progress: `nestedNewtonRight f a b < b` whenever `f'(a) ≤ 0 < f'(b)`. -/
theorem nestedNewtonRight_lt_right {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hC4 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 4 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a b))
    (h4 : IsFourthOrderConvexOn f (Set.Icc a b))
    (ha : deriv f a ≤ 0) (hb : 0 < deriv f b) :
    nestedNewtonRight f a b < b := by
  have h := nestedNewtonLeft_gt_left (neg_lt_neg hab) (contDiffAt4_comp_neg hC4)
    (isOrderConvexOn_comp_neg (by decide) h2) (isOrderConvexOn_comp_neg (by decide) h4)
    (neg_deriv_neg_pos hb) (neg_deriv_neg_nonneg ha)
  rw [nestedNewtonLeft_comp_neg] at h
  linarith

/-- Weak left containment: `a ≤ nestedNewtonRight f a b` whenever `f'(a) ≤ 0 < f'(b)`. -/
theorem left_le_nestedNewtonRight {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hC4 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 4 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a b))
    (h4 : IsFourthOrderConvexOn f (Set.Icc a b))
    (ha : deriv f a ≤ 0) (hb : 0 < deriv f b) :
    a ≤ nestedNewtonRight f a b := by
  have h := nestedNewtonLeft_le_right (neg_lt_neg hab) (contDiffAt4_comp_neg hC4)
    (isOrderConvexOn_comp_neg (by decide) h2) (isOrderConvexOn_comp_neg (by decide) h4)
    (neg_deriv_neg_pos hb) (neg_deriv_neg_nonneg ha)
  rw [nestedNewtonLeft_comp_neg] at h
  linarith

/-- Strict left containment `a < nestedNewtonRight f a b` when
`nestedNewtonMinorant f a b a < 0`. -/
theorem left_lt_nestedNewtonRight_of_minorant_neg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hC4 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 4 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a b))
    (h4 : IsFourthOrderConvexOn f (Set.Icc a b))
    (ha : deriv f a ≤ 0) (hb : 0 < deriv f b)
    (hmin : nestedNewtonMinorant f a b a < 0) :
    a < nestedNewtonRight f a b := by
  have hmaj : 0 < nestedNewtonMajorant (fun t ↦ f (-t)) (-b) (-a) (-a) := by
    rw [nestedNewtonMajorant_comp_neg]; exact neg_pos.mpr hmin
  have h := nestedNewtonLeft_lt_right_of_majorant_pos (neg_lt_neg hab) (contDiffAt4_comp_neg hC4)
    (isOrderConvexOn_comp_neg (by decide) h2) (isOrderConvexOn_comp_neg (by decide) h4)
    (neg_deriv_neg_pos hb) (neg_deriv_neg_nonneg ha) hmaj
  rw [nestedNewtonLeft_comp_neg] at h
  linarith

/-- Strict left containment `a < nestedNewtonRight f a b` when `f'(a) < 0 < f'(b)`. -/
theorem left_lt_nestedNewtonRight {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hC4 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 4 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a b))
    (h4 : IsFourthOrderConvexOn f (Set.Icc a b))
    (ha : deriv f a < 0) (hb : 0 < deriv f b) :
    a < nestedNewtonRight f a b :=
  left_lt_nestedNewtonRight_of_minorant_neg hab hC4 h2 h4 ha.le hb
    ((nestedNewtonMinorant_le_deriv hab hC4 h4 (Set.left_mem_Icc.2 hab.le)).trans_lt ha)

/-- Right Nested Newton update never overshoots any stationary point in `[a, b]`. -/
theorem root_le_nestedNewtonRight {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hC4 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 4 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a b))
    (h4 : IsFourthOrderConvexOn f (Set.Icc a b))
    (ha : deriv f a ≤ 0) (hb : 0 < deriv f b) :
    ∀ xstar ∈ Set.Icc a b, deriv f xstar = 0 → xstar ≤ nestedNewtonRight f a b := by
  intro xstar hxstar hroot
  have h := nestedNewtonLeft_le_root (neg_lt_neg hab) (contDiffAt4_comp_neg hC4)
    (isOrderConvexOn_comp_neg (by decide) h2) (isOrderConvexOn_comp_neg (by decide) h4)
    (neg_deriv_neg_pos hb) (neg_deriv_neg_nonneg ha)
    (-xstar) ⟨by linarith [hxstar.2], by linarith [hxstar.1]⟩
    (by rw [deriv_comp_neg_eq, neg_neg, hroot, neg_zero])
  rw [nestedNewtonLeft_comp_neg] at h
  linarith

/-- Existence of an interior stationary point `xstar ∈ (a, b)` when `f'(a) < 0 < f'(b)`. -/
theorem exists_root_Ioo_of_deriv_neg_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hC4 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 4 f x)
    (ha : deriv f a < 0) (hb : 0 < deriv f b) :
    ∃ xstar ∈ Set.Ioo a b, deriv f xstar = 0 := by
  have hcont : ContinuousOn (deriv f) (Set.Icc a b) :=
    fun x hx ↦ (contDiffAt_deriv_of_contDiffAt 3 hC4 hx).continuousAt.continuousWithinAt
  obtain ⟨xstar, hxstar, hroot⟩ := intermediate_value_Icc hab.le hcont ⟨ha.le, hb.le⟩
  exact ⟨xstar, ⟨lt_of_le_of_ne hxstar.1 (fun heq ↦ by rw [← heq] at hroot; linarith),
    lt_of_le_of_ne hxstar.2 (fun heq ↦ by rw [heq] at hroot; linarith)⟩, hroot⟩

/-- Combined one-step bracket nestedness: when `f'(a) < 0 < f'(b)`, every stationary point
`xstar ∈ [a, b]` satisfies `a < nestedNewtonLeft f a b ≤ xstar ≤ nestedNewtonRight f a b < b`. -/
theorem nestedNewton_mem_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hC4 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 4 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a b))
    (h4 : IsFourthOrderConvexOn f (Set.Icc a b))
    (ha : deriv f a < 0) (hb : 0 < deriv f b) :
    ∀ xstar ∈ Set.Icc a b, deriv f xstar = 0 →
      a < nestedNewtonLeft f a b ∧
      nestedNewtonLeft f a b ≤ xstar ∧
      xstar ≤ nestedNewtonRight f a b ∧
      nestedNewtonRight f a b < b := by
  intro xstar hxstar hroot
  exact ⟨nestedNewtonLeft_gt_left hab hC4 h2 h4 ha hb.le,
    nestedNewtonLeft_le_root hab hC4 h2 h4 ha hb.le xstar hxstar hroot,
    root_le_nestedNewtonRight hab hC4 h2 h4 ha.le hb xstar hxstar hroot,
    nestedNewtonRight_lt_right hab hC4 h2 h4 ha.le hb⟩

/-- Subbracket inclusion `[nestedNewtonLeft f a b, nestedNewtonRight f a b] ⊆ [a, b]`. -/
theorem nestedNewton_Icc_subset {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hC4 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 4 f x)
    (h2 : IsSecondOrderConvexOn f (Set.Icc a b))
    (h4 : IsFourthOrderConvexOn f (Set.Icc a b))
    (ha : deriv f a < 0) (hb : 0 < deriv f b) :
    Set.Icc (nestedNewtonLeft f a b) (nestedNewtonRight f a b) ⊆ Set.Icc a b :=
  Set.Icc_subset_Icc (nestedNewtonLeft_gt_left hab hC4 h2 h4 ha hb.le).le
    (nestedNewtonRight_lt_right hab hC4 h2 h4 ha.le hb).le

end OneStep

end Papers.arxiv_2606_09505

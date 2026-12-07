module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Eiras, Adel Bibi, Rudy Bunel,
   Krishnamurthy Dj Dvijotham, Philip Torr, M. Pawan Kumar, "Efficient Error Certification for
   Physics-Informed Neural Networks", arXiv:2305.10157 (v1), https://arxiv.org/abs/2305.10157.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2305_10157.PartialDerivatives

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Linear Relaxations for Initial Conditions: `-sin(πx)`, `2 sech(x)`, and `x² cos(πx)`

Formalizes Appendix D (`\label{app:sin_relaxation}`,
`main.tex:1584-1648`, Figures 8 and 9) and the initial-condition squared-error certification for
Burgers', 1D Nonlinear Schrödinger, and 1D Allen–Cahn PINNs (`main.tex:649-670, 688-701`) of
*Efficient Error Certification for Physics-Informed Neural Networks* (`arXiv:2305.10157v1`) under
standard Lean axioms:

1. **Appendix D.1 (`\label{app:sin_relaxation}`, `main.tex:1588-1643`)**:
   `burgersInitFun` (`x ↦ -sin(πx)`), derivatives `-π cos(πx)` and `π² sin(πx)`, concavity on
   `[-1, 0]` (`concaveOn_burgersInitFun_Icc_neg`) and convexity on `[0, 1]`
   (`convexOn_burgersInitFun_Icc_pos`), explicit counterexamples to the swapped convexity claims in
   `main.tex:1642` (`not_convexOn_burgersInitFun_Icc_neg`,
   `not_concaveOn_burgersInitFun_Icc_pos`, `burgersInitFun_gt_secantLine_neg_half`), all 3 sound
   region constructors (`burgersInitRelaxationNeg`, `burgersInitRelaxationPos`,
   `burgersInitRelaxationCross`), total `burgersInitRelaxation`, and Burgers initial-condition
   squared-error certification (`burgersInitError_sq_le`).
2. **Appendix D.2 (`\label{app:sech_relaxation}`, `main.tex:1644-1648`)**:
   `schrodingerInitFun` (`x ↦ 2 / cosh x`), derivatives `-2 tanh(x) / cosh(x)` and
   `2 * (2 tanh²(x) - 1) / cosh(x)`, inflection points `schrodingerInflectNeg`/`Pos`
   (`± arsinh 1`), `ConvexOn` on `(-∞, x₁]` and `[x₂, ∞)` and `ConcaveOn` on `[x₁, x₂]`, all 6
   Table-2-structured region constructors (`schrodingerInitRelaxationR1R1` through `R1R3`), total
   `schrodingerInitRelaxation` (on `ℝ` and specialized to `[-5, 5]` via
   `schrodingerInitRelaxationFive`), Schrödinger initial-condition squared-error certification
   (`schrodingerInitError_sq_le`), and concrete multi-region non-vacuity and strict-gap witnesses.
3. **Section 5.1 Allen–Cahn Initial Condition (`main.tex:670, 701`)**:
   `allenCahnInitFun` (`x ↦ x² cos(πx)`), first and second derivatives `allenCahnInitDeriv` and
   `allenCahnInitSecondDeriv`, uniform curvature bound `|u₀''(x)| ≤ 25` on `[-1, 1]`, quadratic
   convexification (`convexOn_allenCahn_add_quad`, `convexOn_quad_sub_allenCahn`), linear
   relaxation `allenCahnInitRelaxation` on any `[l, u] ⊆ [-1, 1]`, squared-error certification
   `allenCahnInitError_sq_le`, and strict interior-gap witness
   `exists_allenCahnInitRelaxation_witness`.

## Source correspondence

From `main.tex`:
- Lines `650-654, 688-690, 1588-1643`:
  `burgersInitFun`, `concaveOn_burgersInitFun_Icc_neg`, `convexOn_burgersInitFun_Icc_pos`,
  `burgersInitRelaxationNeg`, `burgersInitRelaxationPos`, `burgersInitRelaxationCross`,
  `burgersInitRelaxation`, `burgersInitError_sq_le`.
- Lines `658-663, 694-696, 1644-1648`: `schrodingerInitFun`, `schrodingerInflectPos`,
  `schrodingerInflectNeg`, `convexOn_schrodingerInitFun_Iic`, `concaveOn_schrodingerInitFun_Icc`,
  `convexOn_schrodingerInitFun_Ici`, `schrodingerInitRelaxationR1R1`..`R1R3`,
  `schrodingerInitRelaxation`, `schrodingerInitRelaxationFive`, `schrodingerInitError_sq_le`.
- Lines `670, 701`: `allenCahnInitFun`, `allenCahnInitDeriv`, `allenCahnInitSecondDeriv`,
  `allenCahnInitSecondDeriv_abs_le`, `convexOn_allenCahn_add_quad`,
  `convexOn_quad_sub_allenCahn`, `allenCahnInitRelaxation`, `allenCahnInitError_sq_le`.

## Source notes

In `arXiv:2305.10157v1`:
- Appendix D.1 (`main.tex:1642`, Figure 8) states that `f(x) = -sin(πx)` is convex on `[-1, 0]`
  and concave on `[0, 1]` (plotting `+sin(πx)` under the `-sin(πx)` label). Since
  `f''(x) = π² sin(πx)` satisfies `f''(x) ≤ 0` on `[-1, 0]` and `0 ≤ f''(x)` on `[0, 1]`,
  `burgersInitFun` is in fact concave on `[-1, 0]` (`f(-1/2) = 1 > 0 = secantLine(-1, 0)(-1/2)`)
  and convex on `[0, 1]`. We formalize both the explicit disproofs of the swapped prose claims and
  the repaired sound concave-convex relaxations across all 3 cases.
- Appendix D.2 (`main.tex:1647`) writes `f'(x) = 2 sech(x) tanh(x)`, omitting the minus sign in
  `(2 / cosh x)' = -2 tanh(x) / cosh(x)`; the inflection points `± arsinh 1` and the 3 convexity
  regions `(-∞, x₁]`, `[x₁, x₂]`, `[x₂, ∞)` are unaffected once combined via
  `AffineFun.convexComb`.
-/

public section

namespace Papers.arxiv_2305_10157

open NeuralNetwork NumericalAnalysis

noncomputable section

/-! ### Private Convexity and Squared-Error Helpers -/

private lemma affine_le_of_concaveOn_endpoints {f : ℝ → ℝ} {a b : ℝ}
    (hf : ConcaveOn ℝ (Set.Icc a b) f) {L : AffineFun}
    (ha : L.eval a ≤ f a) (hb : L.eval b ≤ f b) :
    ∀ y ∈ Set.Icc a b, L.eval y ≤ f y := by
  intro y hy
  by_cases heq : b = a
  · subst heq
    have hya : y = b := le_antisymm hy.2 hy.1
    subst hya; exact ha
  · have hlt : a < b := lt_of_le_of_ne (le_trans hy.1 hy.2) (Ne.symm heq)
    have hsec := secantLine_le_of_concaveOn hf y hy
    let t : ℝ := (y - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.1) (sub_pos.mpr hlt).le
    have ht1 : 0 ≤ 1 - t :=
      sub_nonneg.mpr ((div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hy.2]))
    have hsec_eq := secantLine_eval_eq_combo f heq y
    have hL_eq : L.eval y = (1 - t) * L.eval a + t * L.eval b := by
      have hy_eq : y = (1 - t) * a + t * b := by
        dsimp only [t]; field_simp [(sub_pos.mpr hlt).ne']; ring
      rw [AffineFun.eval_def, AffineFun.eval_def, AffineFun.eval_def, hy_eq]; ring
    rw [hL_eq]; nlinarith [hsec, hsec_eq]

private lemma convexOn_of_deriv2_nonneg {S : Set ℝ} (hS : Convex ℝ S)
    {f f' f'' : ℝ → ℝ} (hf : ContinuousOn f S) (hf' : ContinuousOn f' S)
    (hd1 : ∀ x, HasDerivAt f (f' x) x) (hd2 : ∀ x, HasDerivAt f' (f'' x) x)
    (hnn : ∀ x ∈ S, 0 ≤ f'' x) : ConvexOn ℝ S f := by
  refine MonotoneOn.convexOn_of_deriv hS hf
    (fun x _ ↦ (hd1 x).differentiableAt.differentiableWithinAt) ?_
  rw [show deriv f = f' from funext fun x ↦ (hd1 x).deriv]
  refine (monotoneOn_of_deriv_nonneg hS hf'
    (fun x _ ↦ (hd2 x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_).mono
    interior_subset
  rw [(hd2 x).deriv]; exact hnn x (interior_subset hx)

private lemma concaveOn_of_deriv2_nonpos {S : Set ℝ} (hS : Convex ℝ S)
    {f f' f'' : ℝ → ℝ} (hf : ContinuousOn f S) (hf' : ContinuousOn f' S)
    (hd1 : ∀ x, HasDerivAt f (f' x) x) (hd2 : ∀ x, HasDerivAt f' (f'' x) x)
    (hnp : ∀ x ∈ S, f'' x ≤ 0) : ConcaveOn ℝ S f := by
  refine AntitoneOn.concaveOn_of_deriv hS hf
    (fun x _ ↦ (hd1 x).differentiableAt.differentiableWithinAt) ?_
  rw [show deriv f = f' from funext fun x ↦ (hd1 x).deriv]
  refine (antitoneOn_of_deriv_nonpos hS hf'
    (fun x _ ↦ (hd2 x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_).mono
    interior_subset
  rw [(hd2 x).deriv]; exact hnp x (interior_subset hx)

private lemma sq_le_max_sq_of_bounds {lb ub v : ℝ} (hlb : lb ≤ v) (hub : v ≤ ub) :
    |v| ^ 2 ≤ max (lb ^ 2) (ub ^ 2) := by
  rw [sq_abs]
  rcases le_total 0 v with hv | hv
  · exact le_trans (pow_le_pow_left₀ hv hub 2) (le_max_right _ _)
  · refine le_trans ?_ (le_max_left _ _)
    rw [← neg_sq v, ← neg_sq lb]
    exact pow_le_pow_left₀ (neg_nonneg.mpr hv) (neg_le_neg hlb) 2

/-- Interval concretization of a 1D affine function `L` over `[l, u]`. -/
def affineIntervalOn (L : AffineFun) (l u : ℝ) : RealInterval where
  lo := min (L.eval l) (L.eval u)
  hi := max (L.eval l) (L.eval u)
  le := le_trans (min_le_left _ _) (le_max_left _ _)

@[simp, grind =]
lemma affineIntervalOn_lo (L : AffineFun) (l u : ℝ) :
    (affineIntervalOn L l u).lo = min (L.eval l) (L.eval u) := by rfl

@[simp, grind =]
lemma affineIntervalOn_hi (L : AffineFun) (l u : ℝ) :
    (affineIntervalOn L l u).hi = max (L.eval l) (L.eval u) := by rfl

/-- Soundness of `affineIntervalOn`: for any `x ∈ [l, u]`, `L.eval x` lies in
`affineIntervalOn L l u`. -/
theorem mem_affineIntervalOn (L : AffineFun) {l u x : ℝ} (hx : x ∈ Set.Icc l u) :
    (affineIntervalOn L l u).mem (L.eval x) := by
  rw [RealInterval.mem_def, affineIntervalOn]
  rcases le_total 0 L.slope with hs | hs
  · have h1 : L.eval l ≤ L.eval x := by
      rw [AffineFun.eval_def, AffineFun.eval_def]; nlinarith [hx.1]
    have h2 : L.eval x ≤ L.eval u := by
      rw [AffineFun.eval_def, AffineFun.eval_def]; nlinarith [hx.2]
    exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_right _ _)⟩
  · have h1 : L.eval u ≤ L.eval x := by
      rw [AffineFun.eval_def, AffineFun.eval_def]; nlinarith [hx.2]
    have h2 : L.eval x ≤ L.eval l := by
      rw [AffineFun.eval_def, AffineFun.eval_def]; nlinarith [hx.1]
    exact ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_left _ _)⟩

/-- Difference of an affine network slice `u(0, x)` bound and a `LinearRelaxation f l u`, yielding
affine lower and upper bounds on `u(0, x) - f(x)` over `[l, u]`. -/
def initialDiffLower {f : ℝ → ℝ} {l u : ℝ} (uLower : AffineFun)
    (R : LinearRelaxation f l u) : AffineFun :=
  uLower.add R.upper.negOut

/-- Upper affine bound on `u(0, x) - f(x)` over `[l, u]`. -/
def initialDiffUpper {f : ℝ → ℝ} {l u : ℝ} (uUpper : AffineFun)
    (R : LinearRelaxation f l u) : AffineFun :=
  uUpper.add R.lower.negOut

theorem initialDiffLower_def {f : ℝ → ℝ} {l u : ℝ} (uLower : AffineFun)
    (R : LinearRelaxation f l u) :
    initialDiffLower uLower R = uLower.add R.upper.negOut := by rfl

theorem initialDiffUpper_def {f : ℝ → ℝ} {l u : ℝ} (uUpper : AffineFun)
    (R : LinearRelaxation f l u) :
    initialDiffUpper uUpper R = uUpper.add R.lower.negOut := by rfl

@[simp, grind =]
lemma initialDiffLower_eval {f : ℝ → ℝ} {l u : ℝ} (uLower : AffineFun)
    (R : LinearRelaxation f l u) (x : ℝ) :
    (initialDiffLower uLower R).eval x = uLower.eval x - R.upper.eval x := by
  rw [initialDiffLower_def, AffineFun.eval_add, AffineFun.eval_negOut]; ring

@[simp, grind =]
lemma initialDiffUpper_eval {f : ℝ → ℝ} {l u : ℝ} (uUpper : AffineFun)
    (R : LinearRelaxation f l u) (x : ℝ) :
    (initialDiffUpper uUpper R).eval x = uUpper.eval x - R.lower.eval x := by
  rw [initialDiffUpper_def, AffineFun.eval_add, AffineFun.eval_negOut]; ring

private lemma initialDiff_bounds {f : ℝ → ℝ} {l u x : ℝ} {v : ℝ}
    {uLower uUpper : AffineFun} (huL : uLower.eval x ≤ v) (huU : v ≤ uUpper.eval x)
    (R : LinearRelaxation f l u) (hx : x ∈ Set.Icc l u) :
    (initialDiffLower uLower R).eval x ≤ v - f x ∧
      v - f x ≤ (initialDiffUpper uUpper R).eval x := by
  rw [initialDiffLower, initialDiffUpper, AffineFun.eval_add, AffineFun.eval_add,
    AffineFun.eval_negOut, AffineFun.eval_negOut]
  exact ⟨by linarith [R.le_upper x hx], by linarith [R.lower_le x hx]⟩

/-! ### Section 1: Appendix D.1 — `-sin(πx)` on `[-1, 1]` and Burgers' Initial Condition -/

section BurgersInitialRelaxation

/-- Burgers' PDE initial datum `u₀(x) = -sin(πx)` on `[-1, 1]` (`main.tex:654, 1588`). -/
def burgersInitFun (x : ℝ) : ℝ := -Real.sin (Real.pi * x)

/-- First derivative `u₀'(x) = -π cos(πx)` of `burgersInitFun`. -/
def burgersInitDeriv (x : ℝ) : ℝ := -Real.pi * Real.cos (Real.pi * x)

/-- Second derivative `u₀''(x) = π² sin(πx)` of `burgersInitFun`. -/
def burgersInitSecondDeriv (x : ℝ) : ℝ := Real.pi ^ 2 * Real.sin (Real.pi * x)

theorem burgersInitFun_def (x : ℝ) : burgersInitFun x = -Real.sin (Real.pi * x) := by rfl
theorem burgersInitDeriv_def (x : ℝ) :
    burgersInitDeriv x = -Real.pi * Real.cos (Real.pi * x) := by rfl
theorem burgersInitSecondDeriv_def (x : ℝ) :
    burgersInitSecondDeriv x = Real.pi ^ 2 * Real.sin (Real.pi * x) := by rfl

@[simp] theorem burgersInitFun_zero : burgersInitFun 0 = 0 := by simp [burgersInitFun_def]
@[simp] theorem burgersInitFun_one : burgersInitFun 1 = 0 := by simp [burgersInitFun_def]
theorem burgersInitFun_neg_one : burgersInitFun (-1) = 0 := by simp [burgersInitFun_def]
@[simp] theorem burgersInitFun_neg (x : ℝ) : burgersInitFun (-x) = -burgersInitFun x := by
  simp [burgersInitFun_def]

theorem burgersInitFun_half : burgersInitFun (1 / 2) = -1 := by
  rw [burgersInitFun_def, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]

theorem burgersInitFun_neg_half : burgersInitFun (-1 / 2) = 1 := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, burgersInitFun_neg, burgersInitFun_half]; norm_num

/-- First derivative of `burgersInitFun`: `d/dx (-sin(πx)) = -π cos(πx)`. -/
theorem hasDerivAt_burgersInitFun (x : ℝ) :
    HasDerivAt burgersInitFun (burgersInitDeriv x) x := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  convert ((Real.hasDerivAt_sin (Real.pi * x)).scomp x hlin).neg using 1
  · rfl
  · rw [burgersInitDeriv_def, smul_eq_mul]; ring

/-- Second derivative of `burgersInitFun`: `d/dx (-π cos(πx)) = π² sin(πx)`. -/
theorem hasDerivAt_burgersInitDeriv (x : ℝ) :
    HasDerivAt burgersInitDeriv (burgersInitSecondDeriv x) x := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  convert (((Real.hasDerivAt_cos (Real.pi * x)).scomp x hlin).const_mul (-Real.pi)) using 1
  · rfl
  · rw [burgersInitSecondDeriv_def, smul_eq_mul]; ring

theorem continuous_burgersInitFun : Continuous burgersInitFun :=
  (Real.continuous_sin.comp (continuous_const.mul continuous_id)).neg

theorem continuous_burgersInitDeriv : Continuous burgersInitDeriv :=
  continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))

private lemma hasDerivWithinAt_burgersInitFun (s : Set ℝ) (x : ℝ) :
    HasDerivWithinAt burgersInitFun (burgersInitDeriv x) s x :=
  (hasDerivAt_burgersInitFun x).hasDerivWithinAt

/-- Since `sin(πx) ≤ 0` for `x ∈ [-1, 0]`, `burgersInitSecondDeriv x ≤ 0`, so `burgersInitFun`
is **concave** on `[-1, 0]` (correcting the swapped prose statement in `main.tex:1642`). -/
theorem concaveOn_burgersInitFun_Icc_neg : ConcaveOn ℝ (Set.Icc (-1) 0) burgersInitFun := by
  refine concaveOn_of_deriv2_nonpos (convex_Icc (-1) 0) continuous_burgersInitFun.continuousOn
    continuous_burgersInitDeriv.continuousOn hasDerivAt_burgersInitFun hasDerivAt_burgersInitDeriv
    fun x hx ↦ ?_
  rw [burgersInitSecondDeriv_def]
  have hle0 : Real.pi * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hx.2
  have hge_neg_pi : -Real.pi ≤ Real.pi * x := by nlinarith [Real.pi_pos, hx.1]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (Real.sin_nonpos_of_nonpos_of_neg_pi_le hle0 hge_neg_pi)

/-- Since `0 ≤ sin(πx)` for `x ∈ [0, 1]`, `0 ≤ burgersInitSecondDeriv x`, so `burgersInitFun`
is **convex** on `[0, 1]` (correcting the swapped prose statement in `main.tex:1642`). -/
theorem convexOn_burgersInitFun_Icc_pos : ConvexOn ℝ (Set.Icc 0 1) burgersInitFun := by
  refine convexOn_of_deriv2_nonneg (convex_Icc 0 1) continuous_burgersInitFun.continuousOn
    continuous_burgersInitDeriv.continuousOn hasDerivAt_burgersInitFun hasDerivAt_burgersInitDeriv
    fun x hx ↦ ?_
  rw [burgersInitSecondDeriv_def]
  have hge0 : 0 ≤ Real.pi * x := mul_nonneg Real.pi_pos.le hx.1
  have hle_pi : Real.pi * x ≤ Real.pi := by nlinarith [Real.pi_pos, hx.2]
  exact mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hge0 hle_pi)

/-- Counterexample to the literal prose claim in `main.tex:1642`: the secant line of
`burgersInitFun` across `[-1, 0]` evaluates to `0` at `-1/2`, strictly below
`burgersInitFun (-1/2) = 1`. -/
theorem burgersInitFun_gt_secantLine_neg_half :
    (secantLine burgersInitFun (-1) 0).eval (-1 / 2) < burgersInitFun (-1 / 2) := by
  have hsec := secantLine_eval_eq_combo burgersInitFun (by norm_num : (0 : ℝ) ≠ -1) (-1 / 2)
  rw [burgersInitFun_neg_one, burgersInitFun_zero] at hsec
  rw [burgersInitFun_neg_half]; linarith

/-- Disproof of the literal `ConvexOn ℝ (Set.Icc (-1) 0) burgersInitFun` statement in
`main.tex:1642`. -/
theorem not_convexOn_burgersInitFun_Icc_neg : ¬ ConvexOn ℝ (Set.Icc (-1) 0) burgersInitFun := by
  intro hconv
  have hle := le_secantLine_of_convexOn hconv (-1 / 2) ⟨by norm_num, by norm_num⟩
  exact not_lt_of_ge hle burgersInitFun_gt_secantLine_neg_half

/-- Disproof of the literal `ConcaveOn ℝ (Set.Icc 0 1) burgersInitFun` statement in
`main.tex:1642`. -/
theorem not_concaveOn_burgersInitFun_Icc_pos : ¬ ConcaveOn ℝ (Set.Icc 0 1) burgersInitFun := by
  intro hconc
  have hle := secantLine_le_of_concaveOn hconc (1 / 2) ⟨by norm_num, by norm_num⟩
  have hsec := secantLine_eval_eq_combo burgersInitFun (by norm_num : (1 : ℝ) ≠ 0) (1 / 2)
  rw [burgersInitFun_zero, burgersInitFun_one] at hsec
  rw [burgersInitFun_half] at hle; linarith

/-- Repaired Case 1 (`-1 ≤ l ≤ u ≤ 0`, concave regime): tangent upper bound at an arbitrary
`d ∈ [l, u]` and secant lower bound (`main.tex:1642`). -/
def burgersInitRelaxationNeg (l u d : ℝ) (hl1 : -1 ≤ l) (hld : l ≤ d) (hdu : d ≤ u)
    (hu0 : u ≤ 0) : LinearRelaxation burgersInitFun l u :=
  LinearRelaxation.ofConcaveOn (f' := burgersInitDeriv)
    (concaveOn_burgersInitFun_Icc_neg.subset
      (fun _ hx ↦ ⟨le_trans hl1 hx.1, le_trans hx.2 hu0⟩) (convex_Icc l u))
    ⟨hld, hdu⟩ (hasDerivWithinAt_burgersInitFun (Set.Icc l u) d)

/-- Repaired Case 2 (`0 ≤ l ≤ u ≤ 1`, convex regime): secant upper bound and tangent lower bound at
an arbitrary `d ∈ [l, u]` (`main.tex:1642`). -/
def burgersInitRelaxationPos (l u d : ℝ) (hl0 : 0 ≤ l) (hld : l ≤ d) (hdu : d ≤ u)
    (hu1 : u ≤ 1) : LinearRelaxation burgersInitFun l u :=
  LinearRelaxation.ofConvexOn (f' := burgersInitDeriv)
    (convexOn_burgersInitFun_Icc_pos.subset
      (fun _ hx ↦ ⟨le_trans hl0 hx.1, le_trans hx.2 hu1⟩) (convex_Icc l u))
    ⟨hld, hdu⟩ (hasDerivWithinAt_burgersInitFun (Set.Icc l u) d)

private lemma burgers_cross_exists (l u : ℝ) (hl1 : -1 ≤ l) (hl0 : l ≤ 0)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∃ R : LinearRelaxation burgersInitFun l u,
      ((∃ d ∈ Set.Icc 0 u,
        R.lower = tangentLine burgersInitFun burgersInitDeriv d ∧
        R.lower.eval l = burgersInitFun l) ∨ R.lower = secantLine burgersInitFun l u) ∧
      ((∃ d ∈ Set.Icc l 0,
        R.upper = tangentLine burgersInitFun burgersInitDeriv d ∧
        R.upper.eval u = burgersInitFun u) ∨ R.upper = secantLine burgersInitFun l u) :=
  linearRelaxation_of_concave_convex (f := burgersInitFun) (f' := burgersInitDeriv) hl0 hu0
    (concaveOn_burgersInitFun_Icc_neg.subset
      (fun _ hx ↦ ⟨le_trans hl1 hx.1, hx.2⟩) (convex_Icc l 0))
    (convexOn_burgersInitFun_Icc_pos.subset
      (fun _ hx ↦ ⟨hx.1, le_trans hx.2 hu1⟩) (convex_Icc 0 u))
    continuous_burgersInitDeriv.continuousOn
    (fun x _ ↦ hasDerivWithinAt_burgersInitFun (Set.Icc l u) x)

/-- Repaired Case 3 (`-1 ≤ l ≤ 0 ≤ u ≤ 1`, concave-convex crossing regime): tangent-or-secant
lower and upper bounds (`main.tex:1642`). -/
def burgersInitRelaxationCross (l u : ℝ) (hl1 : -1 ≤ l) (hl0 : l ≤ 0)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : LinearRelaxation burgersInitFun l u :=
  Classical.choose (burgers_cross_exists l u hl1 hl0 hu0 hu1)

/-- Characterization of `burgersInitRelaxationCross`. -/
theorem burgersInitRelaxationCross_char (l u : ℝ) (hl1 : -1 ≤ l) (hl0 : l ≤ 0)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ((∃ d ∈ Set.Icc 0 u,
      (burgersInitRelaxationCross l u hl1 hl0 hu0 hu1).lower =
        tangentLine burgersInitFun burgersInitDeriv d ∧
      (burgersInitRelaxationCross l u hl1 hl0 hu0 hu1).lower.eval l = burgersInitFun l) ∨
      (burgersInitRelaxationCross l u hl1 hl0 hu0 hu1).lower =
        secantLine burgersInitFun l u) ∧
    ((∃ d ∈ Set.Icc l 0,
      (burgersInitRelaxationCross l u hl1 hl0 hu0 hu1).upper =
        tangentLine burgersInitFun burgersInitDeriv d ∧
      (burgersInitRelaxationCross l u hl1 hl0 hu0 hu1).upper.eval u = burgersInitFun u) ∨
      (burgersInitRelaxationCross l u hl1 hl0 hu0 hu1).upper =
        secantLine burgersInitFun l u) :=
  Classical.choose_spec (burgers_cross_exists l u hl1 hl0 hu0 hu1)

/-- Total linear relaxation selector for `burgersInitFun` on any subinterval `[l, u] ⊆ [-1, 1]`
across all 3 regimes (`main.tex:1642`). -/
def burgersInitRelaxation (l u : ℝ) (hl : -1 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
    LinearRelaxation burgersInitFun l u :=
  if hu0 : u ≤ 0 then
    burgersInitRelaxationNeg l u ((l + u) / 2) hl (by linarith) (by linarith) hu0
  else if hl0 : 0 ≤ l then
    burgersInitRelaxationPos l u ((l + u) / 2) hl0 (by linarith) (by linarith) hu
  else
    burgersInitRelaxationCross l u hl (not_le.mp hl0).le (not_le.mp hu0).le hu

theorem burgersInitRelaxation_of_nonpos {l u : ℝ} (hl : -1 ≤ l) (hlu : l ≤ u) (hu0 : u ≤ 0)
    (hu1 : u ≤ 1) :
    (burgersInitRelaxation l u hl hlu hu1).lower = secantLine burgersInitFun l u ∧
      (burgersInitRelaxation l u hl hlu hu1).upper =
        tangentLine burgersInitFun burgersInitDeriv ((l + u) / 2) := by
  simp only [burgersInitRelaxation, hu0, ↓reduceDIte, burgersInitRelaxationNeg]
  exact ⟨LinearRelaxation.ofConcaveOn_lower _ _ _, LinearRelaxation.ofConcaveOn_upper _ _ _⟩

theorem burgersInitRelaxation_of_pos {l u : ℝ} (hl : -1 ≤ l) (hl0 : 0 ≤ l) (hlu : l ≤ u)
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    (burgersInitRelaxation l u hl hlu hu1).lower =
        tangentLine burgersInitFun burgersInitDeriv ((l + u) / 2) ∧
      (burgersInitRelaxation l u hl hlu hu1).upper = secantLine burgersInitFun l u := by
  have hnu : ¬ u ≤ 0 := not_le.mpr hu0
  simp only [burgersInitRelaxation, hnu, ↓reduceDIte, hl0, burgersInitRelaxationPos]
  exact ⟨LinearRelaxation.ofConvexOn_lower _ _ _, LinearRelaxation.ofConvexOn_upper _ _ _⟩

/-- Burgers' PINN initial-condition squared-error certification on `[l, u] ⊆ [-1, 1]`
(Definition 1 condition 1, `main.tex:327, 654, 689`): given affine bounds `uLower, uUpper` on the
`t = 0` slice `x ↦ u(0, x)` over `[l, u]`, concretizing `initialDiffLower`/`initialDiffUpper`
yields `[err_lb, err_ub]` with `|u(0, x) - (-sin(πx))|^2 ≤ max (err_lb ^ 2) (err_ub ^ 2)`. -/
theorem burgersInitError_sq_le {u_net : (Fin 2 → ℝ) → ℝ} {l u : ℝ}
    (hl : -1 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1)
    {uLower uUpper : AffineFun}
    (hNet : ∀ x ∈ Set.Icc l u,
      uLower.eval x ≤ u_net (spaceTimeVec 0 (fun _ ↦ x)) ∧
        u_net (spaceTimeVec 0 (fun _ ↦ x)) ≤ uUpper.eval x) :
    let R := burgersInitRelaxation l u hl hlu hu
    let err_lb := (affineIntervalOn (initialDiffLower uLower R) l u).lo
    let err_ub := (affineIntervalOn (initialDiffUpper uUpper R) l u).hi
    ∀ x ∈ Set.Icc l u,
      |u_net (spaceTimeVec 0 (fun _ ↦ x)) - burgersInitFun x| ^ 2 ≤
        max (err_lb ^ 2) (err_ub ^ 2) := by
  intro R err_lb err_ub x hx
  obtain ⟨hL, hU⟩ := initialDiff_bounds (hNet x hx).1 (hNet x hx).2 R hx
  have hmemL := (mem_affineIntervalOn (initialDiffLower uLower R) hx).1
  have hmemU := (mem_affineIntervalOn (initialDiffUpper uUpper R) hx).2
  exact sq_le_max_sq_of_bounds (le_trans hmemL hL) (le_trans hU hmemU)

end BurgersInitialRelaxation

/-! ### Section 2: Appendix D.2 — `2 sech(x)` on `ℝ` and `[-5, 5]` and Schrödinger's IC -/

section SchrodingerInitialRelaxation

/-- 1D Nonlinear Schrödinger initial datum `u₀(x) = 2 sech(x) = 2 / cosh x`
(`main.tex:662, 1644`). -/
def schrodingerInitFun (x : ℝ) : ℝ := 2 / Real.cosh x

/-- First derivative `f'(x) = -2 tanh(x) / cosh(x)` of `schrodingerInitFun` (fixing the missing
minus sign in `main.tex:1647`). -/
def schrodingerInitDeriv (x : ℝ) : ℝ := -2 * Real.tanh x / Real.cosh x

/-- Second derivative `f''(x) = 2 * (2 tanh²(x) - 1) / cosh(x)` of `schrodingerInitFun`. -/
def schrodingerInitSecondDeriv (x : ℝ) : ℝ :=
  2 * (2 * Real.tanh x ^ 2 - 1) / Real.cosh x

theorem schrodingerInitFun_def (x : ℝ) : schrodingerInitFun x = 2 / Real.cosh x := by rfl
theorem schrodingerInitDeriv_def (x : ℝ) :
    schrodingerInitDeriv x = -2 * Real.tanh x / Real.cosh x := by rfl
theorem schrodingerInitSecondDeriv_def (x : ℝ) :
    schrodingerInitSecondDeriv x = 2 * (2 * Real.tanh x ^ 2 - 1) / Real.cosh x := by rfl

/-- Equivalent `sinh` form `(2 sinh²(x) - 2) / cosh³(x)` of `schrodingerInitSecondDeriv`. -/
theorem schrodingerInitSecondDeriv_eq_sinh (x : ℝ) :
    schrodingerInitSecondDeriv x = (2 * Real.sinh x ^ 2 - 2) / Real.cosh x ^ 3 := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hcs : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  rw [schrodingerInitSecondDeriv_def, Real.tanh_eq_sinh_div_cosh]
  field_simp [hc]
  nlinarith [hcs]

@[simp] theorem schrodingerInitFun_zero : schrodingerInitFun 0 = 2 := by
  simp [schrodingerInitFun_def]
@[simp] theorem schrodingerInitDeriv_zero : schrodingerInitDeriv 0 = 0 := by
  simp [schrodingerInitDeriv_def]
@[simp] theorem schrodingerInitFun_neg (x : ℝ) :
    schrodingerInitFun (-x) = schrodingerInitFun x := by
  simp [schrodingerInitFun_def, Real.cosh_neg]
@[simp] theorem schrodingerInitDeriv_neg (x : ℝ) :
    schrodingerInitDeriv (-x) = -schrodingerInitDeriv x := by
  rw [schrodingerInitDeriv_def, schrodingerInitDeriv_def, Real.tanh_neg, Real.cosh_neg]; ring
@[simp] theorem schrodingerInitSecondDeriv_neg (x : ℝ) :
    schrodingerInitSecondDeriv (-x) = schrodingerInitSecondDeriv x := by
  simp [schrodingerInitSecondDeriv_def, Real.tanh_neg, Real.cosh_neg]

theorem schrodingerInitFun_pos (x : ℝ) : 0 < schrodingerInitFun x := by
  rw [schrodingerInitFun_def]; exact div_pos zero_lt_two (Real.cosh_pos x)

theorem schrodingerInitFun_le_two (x : ℝ) : schrodingerInitFun x ≤ 2 := by
  rw [schrodingerInitFun_def, div_le_iff₀ (Real.cosh_pos x)]
  linarith [Real.one_le_cosh x]

theorem schrodingerInitDeriv_nonneg_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    0 ≤ schrodingerInitDeriv x := by
  rw [schrodingerInitDeriv_def]
  have hth : Real.tanh x ≤ 0 := by simpa [Real.tanh_zero] using Real.tanh_strictMono.monotone hx
  exact div_nonneg (by linarith) (Real.cosh_pos x).le

theorem schrodingerInitFun_antitoneOn_Ici : AntitoneOn schrodingerInitFun (Set.Ici 0) := by
  intro x hx y _ hxy
  rw [schrodingerInitFun_def, schrodingerInitFun_def]
  exact div_le_div_of_nonneg_left (by norm_num) (Real.cosh_pos x)
    ((Real.cosh_le_cosh).mpr (by rw [abs_of_nonneg hx, abs_of_nonneg (le_trans hx hxy)]; exact hxy))

/-- First derivative of `schrodingerInitFun`: `(2 / cosh x)' = -2 tanh(x) / cosh(x)`. -/
theorem hasDerivAt_schrodingerInitFun (x : ℝ) :
    HasDerivAt schrodingerInitFun (schrodingerInitDeriv x) x := by
  convert (Real.hasDerivAt_inv_cosh x).const_mul 2 using 1
  · funext s; rw [schrodingerInitFun_def, div_eq_mul_inv]
  · rw [schrodingerInitDeriv_def]; ring

/-- Second derivative of `schrodingerInitFun`:
`(-2 tanh(x) / cosh(x))' = 2 * (2 tanh²(x) - 1) / cosh(x)`. -/
theorem hasDerivAt_schrodingerInitDeriv (x : ℝ) :
    HasDerivAt schrodingerInitDeriv (schrodingerInitSecondDeriv x) x := by
  have h1 : HasDerivAt (fun s ↦ -2 * Real.tanh s) (-2 * (1 - Real.tanh x ^ 2)) x :=
    (hasDerivAt_tanh_one_sub_sq x).const_mul (-2)
  convert h1.mul (Real.hasDerivAt_inv_cosh x) using 1
  · funext s; simp only [Pi.mul_apply, schrodingerInitDeriv_def]; ring
  · rw [schrodingerInitSecondDeriv_def]; ring

theorem continuous_schrodingerInitFun : Continuous schrodingerInitFun :=
  continuous_const.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'

theorem continuous_schrodingerInitDeriv : Continuous schrodingerInitDeriv :=
  (continuous_const.mul Real.continuous_tanh).div Real.continuous_cosh
    fun x ↦ (Real.cosh_pos x).ne'

private lemma hasDerivWithinAt_schrodingerInitFun (s : Set ℝ) (x : ℝ) :
    HasDerivWithinAt schrodingerInitFun (schrodingerInitDeriv x) s x :=
  (hasDerivAt_schrodingerInitFun x).hasDerivWithinAt

/-- Positive inflection point `x₂ = arsinh 1 > 0` of `2 sech(x)`, where `sinh x₂ = 1` and
`tanh²(x₂) = 1/2` (`main.tex:1647`). -/
def schrodingerInflectPos : ℝ := Real.arsinh 1

/-- Negative inflection point `x₁ = -x₂ = -arsinh 1 < 0` of `2 sech(x)` (`main.tex:1647`). -/
def schrodingerInflectNeg : ℝ := -schrodingerInflectPos

theorem schrodingerInflectPos_def : schrodingerInflectPos = Real.arsinh 1 := by rfl
theorem schrodingerInflectNeg_def : schrodingerInflectNeg = -schrodingerInflectPos := by rfl

theorem schrodingerInflectPos_pos : 0 < schrodingerInflectPos :=
  Real.arsinh_pos_iff.mpr zero_lt_one

theorem schrodingerInflectNeg_neg : schrodingerInflectNeg < 0 :=
  neg_neg_of_pos schrodingerInflectPos_pos

theorem schrodingerInflectNeg_lt_pos : schrodingerInflectNeg < schrodingerInflectPos :=
  lt_trans schrodingerInflectNeg_neg schrodingerInflectPos_pos

@[simp] theorem sinh_schrodingerInflectPos : Real.sinh schrodingerInflectPos = 1 :=
  Real.sinh_arsinh 1

@[simp] theorem sinh_schrodingerInflectNeg : Real.sinh schrodingerInflectNeg = -1 := by
  rw [schrodingerInflectNeg_def, Real.sinh_neg, sinh_schrodingerInflectPos]

@[simp] theorem cosh_schrodingerInflectPos : Real.cosh schrodingerInflectPos = Real.sqrt 2 := by
  rw [schrodingerInflectPos_def, Real.cosh_arsinh]; norm_num

theorem tanh_schrodingerInflectPos_sq : Real.tanh schrodingerInflectPos ^ 2 = 1 / 2 := by
  rw [Real.tanh_eq_sinh_div_cosh, sinh_schrodingerInflectPos, cosh_schrodingerInflectPos,
    div_pow, one_pow, Real.sq_sqrt (by norm_num)]

theorem tanh_schrodingerInflectNeg_sq : Real.tanh schrodingerInflectNeg ^ 2 = 1 / 2 := by
  rw [schrodingerInflectNeg_def, Real.tanh_neg, neg_sq, tanh_schrodingerInflectPos_sq]

@[simp] theorem schrodingerInitSecondDeriv_inflectPos :
    schrodingerInitSecondDeriv schrodingerInflectPos = 0 := by
  rw [schrodingerInitSecondDeriv_def, tanh_schrodingerInflectPos_sq]; norm_num

@[simp] theorem schrodingerInitSecondDeriv_inflectNeg :
    schrodingerInitSecondDeriv schrodingerInflectNeg = 0 := by
  rw [schrodingerInitSecondDeriv_def, tanh_schrodingerInflectNeg_sq]; norm_num

private lemma schrodingerSecondDeriv_nonneg_of_le_neg {x : ℝ} (hx : x ≤ schrodingerInflectNeg) :
    0 ≤ schrodingerInitSecondDeriv x := by
  rw [schrodingerInitSecondDeriv_eq_sinh]
  have hs : Real.sinh x ≤ Real.sinh schrodingerInflectNeg := Real.sinh_strictMono.monotone hx
  rw [sinh_schrodingerInflectNeg] at hs
  exact div_nonneg (by nlinarith) (pow_pos (Real.cosh_pos x) 3).le

private lemma schrodingerSecondDeriv_nonneg_of_pos_le {x : ℝ} (hx : schrodingerInflectPos ≤ x) :
    0 ≤ schrodingerInitSecondDeriv x := by
  have h := schrodingerSecondDeriv_nonneg_of_le_neg (x := -x)
    (by rw [schrodingerInflectNeg_def]; linarith)
  simpa [schrodingerInitSecondDeriv_neg] using h

private lemma schrodingerSecondDeriv_nonpos_of_mem_Icc {x : ℝ}
    (hx : x ∈ Set.Icc schrodingerInflectNeg schrodingerInflectPos) :
    schrodingerInitSecondDeriv x ≤ 0 := by
  rw [schrodingerInitSecondDeriv_eq_sinh]
  have hlo : Real.sinh schrodingerInflectNeg ≤ Real.sinh x := Real.sinh_strictMono.monotone hx.1
  have hhi : Real.sinh x ≤ Real.sinh schrodingerInflectPos := Real.sinh_strictMono.monotone hx.2
  rw [sinh_schrodingerInflectNeg] at hlo; rw [sinh_schrodingerInflectPos] at hhi
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (pow_pos (Real.cosh_pos x) 3).le

/-- `2 sech(x)` is convex on `(-∞, x₁]` (`\mathcal{R}_1`, `main.tex:1647`). -/
theorem convexOn_schrodingerInitFun_Iic :
    ConvexOn ℝ (Set.Iic schrodingerInflectNeg) schrodingerInitFun :=
  convexOn_of_deriv2_nonneg (convex_Iic schrodingerInflectNeg)
    continuous_schrodingerInitFun.continuousOn continuous_schrodingerInitDeriv.continuousOn
    hasDerivAt_schrodingerInitFun hasDerivAt_schrodingerInitDeriv
    fun _ hx ↦ schrodingerSecondDeriv_nonneg_of_le_neg hx

/-- `2 sech(x)` is concave on `[x₁, x₂]` (`\mathcal{R}_2`, `main.tex:1647`). -/
theorem concaveOn_schrodingerInitFun_Icc :
    ConcaveOn ℝ (Set.Icc schrodingerInflectNeg schrodingerInflectPos) schrodingerInitFun :=
  concaveOn_of_deriv2_nonpos (convex_Icc schrodingerInflectNeg schrodingerInflectPos)
    continuous_schrodingerInitFun.continuousOn continuous_schrodingerInitDeriv.continuousOn
    hasDerivAt_schrodingerInitFun hasDerivAt_schrodingerInitDeriv
    fun _ hx ↦ schrodingerSecondDeriv_nonpos_of_mem_Icc hx

/-- `2 sech(x)` is convex on `[x₂, ∞)` (`\mathcal{R}_3`, `main.tex:1647`). -/
theorem convexOn_schrodingerInitFun_Ici :
    ConvexOn ℝ (Set.Ici schrodingerInflectPos) schrodingerInitFun :=
  convexOn_of_deriv2_nonneg (convex_Ici schrodingerInflectPos)
    continuous_schrodingerInitFun.continuousOn continuous_schrodingerInitDeriv.continuousOn
    hasDerivAt_schrodingerInitFun hasDerivAt_schrodingerInitDeriv
    fun _ hx ↦ schrodingerSecondDeriv_nonneg_of_pos_le hx

/-- Region `(R₁, R₁)` (`u ≤ x₁`): convex relaxation of `schrodingerInitFun`. -/
def schrodingerInitRelaxationR1R1 (l u d : ℝ) (hl : l ≤ d) (hd : d ≤ u)
    (hu : u ≤ schrodingerInflectNeg) : LinearRelaxation schrodingerInitFun l u :=
  LinearRelaxation.ofConvexOn (f' := schrodingerInitDeriv)
    (convexOn_schrodingerInitFun_Iic.subset (fun _ hx ↦ le_trans hx.2 hu) (convex_Icc l u))
    ⟨hl, hd⟩ (hasDerivWithinAt_schrodingerInitFun (Set.Icc l u) d)

/-- Region `(R₃, R₃)` (`x₂ ≤ l`): convex relaxation of `schrodingerInitFun`. -/
def schrodingerInitRelaxationR3R3 (l u d : ℝ) (h2 : schrodingerInflectPos ≤ l) (hl : l ≤ d)
    (hd : d ≤ u) : LinearRelaxation schrodingerInitFun l u :=
  LinearRelaxation.ofConvexOn (f' := schrodingerInitDeriv)
    (convexOn_schrodingerInitFun_Ici.subset (fun _ hx ↦ le_trans h2 hx.1) (convex_Icc l u))
    ⟨hl, hd⟩ (hasDerivWithinAt_schrodingerInitFun (Set.Icc l u) d)

/-- Region `(R₂, R₂)` (`x₁ ≤ l ≤ u ≤ x₂`): concave relaxation of `schrodingerInitFun`. -/
def schrodingerInitRelaxationR2R2 (l u d : ℝ) (h1 : schrodingerInflectNeg ≤ l) (hl : l ≤ d)
    (hd : d ≤ u) (hu : u ≤ schrodingerInflectPos) : LinearRelaxation schrodingerInitFun l u :=
  LinearRelaxation.ofConcaveOn (f' := schrodingerInitDeriv)
    (concaveOn_schrodingerInitFun_Icc.subset
      (fun _ hx ↦ ⟨le_trans h1 hx.1, le_trans hx.2 hu⟩) (convex_Icc l u))
    ⟨hl, hd⟩ (hasDerivWithinAt_schrodingerInitFun (Set.Icc l u) d)

private lemma schrodinger_r1r2_exists (l u : ℝ) (hl : l ≤ schrodingerInflectNeg)
    (h1u : schrodingerInflectNeg ≤ u) (hu : u ≤ schrodingerInflectPos) :
    ∃ R : LinearRelaxation schrodingerInitFun l u,
      ((∃ d ∈ Set.Icc l schrodingerInflectNeg,
        R.lower = tangentLine schrodingerInitFun schrodingerInitDeriv d ∧
        R.lower.eval u = schrodingerInitFun u) ∨ R.lower = secantLine schrodingerInitFun l u) ∧
      ((∃ d ∈ Set.Icc schrodingerInflectNeg u,
        R.upper = tangentLine schrodingerInitFun schrodingerInitDeriv d ∧
        R.upper.eval l = schrodingerInitFun l) ∨ R.upper = secantLine schrodingerInitFun l u) :=
  linearRelaxation_of_convex_concave (f := schrodingerInitFun) (f' := schrodingerInitDeriv) hl h1u
    (convexOn_schrodingerInitFun_Iic.subset (fun _ hx ↦ hx.2)
      (convex_Icc l schrodingerInflectNeg))
    (concaveOn_schrodingerInitFun_Icc.subset
      (fun _ hx ↦ ⟨hx.1, le_trans hx.2 hu⟩) (convex_Icc schrodingerInflectNeg u))
    continuous_schrodingerInitDeriv.continuousOn
    (fun x _ ↦ hasDerivWithinAt_schrodingerInitFun (Set.Icc l u) x)

/-- Region `(R₁, R₂)` (`l ≤ x₁ ≤ u ≤ x₂`): convex-concave relaxation of `schrodingerInitFun`. -/
def schrodingerInitRelaxationR1R2 (l u : ℝ) (hl : l ≤ schrodingerInflectNeg)
    (h1u : schrodingerInflectNeg ≤ u) (hu : u ≤ schrodingerInflectPos) :
    LinearRelaxation schrodingerInitFun l u :=
  Classical.choose (schrodinger_r1r2_exists l u hl h1u hu)

/-- Region `(R₂, R₃)` (`x₁ ≤ l ≤ x₂ ≤ u`): concave-convex relaxation of `schrodingerInitFun` via
even reflection across `0`. -/
def schrodingerInitRelaxationR2R3 (l u : ℝ) (h1 : schrodingerInflectNeg ≤ l)
    (hl2 : l ≤ schrodingerInflectPos) (hu : schrodingerInflectPos ≤ u) :
    LinearRelaxation schrodingerInitFun l u := by
  have hR := (schrodingerInitRelaxationR1R2 (-u) (-l)
    (by rw [schrodingerInflectNeg_def]; linarith)
    (by rw [schrodingerInflectNeg_def]; linarith)
    (by rw [schrodingerInflectNeg_def] at h1; linarith)).reflectEven
    (fun x _ ↦ schrodingerInitFun_neg x)
  simpa only [neg_neg] using hR

private lemma schrodinger_upper_ray_exists (l : ℝ) (hl : l ≤ schrodingerInflectNeg) :
    ∃ U : AffineFun,
      (∀ x ∈ Set.Ici l, schrodingerInitFun x ≤ U.eval x) ∧ U.eval l = schrodingerInitFun l := by
  obtain ⟨U, hU_bound, hU_char⟩ := linearRelaxation_of_convex_concave_upper
    (f := schrodingerInitFun) (f' := schrodingerInitDeriv)
    (l := l) (m := schrodingerInflectNeg) (u := 0) hl schrodingerInflectNeg_neg.le
    (convexOn_schrodingerInitFun_Iic.subset (fun _ hx ↦ hx.2)
      (convex_Icc l schrodingerInflectNeg))
    (concaveOn_schrodingerInitFun_Icc.subset
      (fun _ hx ↦ ⟨hx.1, le_trans hx.2 schrodingerInflectPos_pos.le⟩)
      (convex_Icc schrodingerInflectNeg 0))
    continuous_schrodingerInitDeriv.continuousOn
    (fun x _ ↦ hasDerivWithinAt_schrodingerInitFun (Set.Icc l 0) x)
  have hUl : U.eval l = schrodingerInitFun l := by
    rcases hU_char with ⟨_, _, rfl, h⟩ | rfl
    · exact h
    · exact secantLine_eval_left schrodingerInitFun l 0
  have hslope : 0 ≤ U.slope := by
    rcases hU_char with ⟨d, hd, rfl, _⟩ | rfl
    · rw [tangentLine_slope]; exact schrodingerInitDeriv_nonneg_of_nonpos hd.2
    · have hl0 : l < 0 := lt_of_le_of_lt hl schrodingerInflectNeg_neg
      rw [secantLine_slope_of_ne schrodingerInitFun hl0.ne']
      exact div_nonneg
        (sub_nonneg.mpr (by simpa using schrodingerInitFun_le_two l)) (sub_pos.mpr hl0).le
  refine ⟨U, fun x hx ↦ ?_, hUl⟩
  rcases le_total x 0 with hx0 | h0x
  · exact hU_bound x ⟨hx, hx0⟩
  · have hU0 : 2 ≤ U.eval 0 := by
      simpa using hU_bound 0 ⟨le_trans hl schrodingerInflectNeg_neg.le, le_rfl⟩
    have hUx : U.eval 0 ≤ U.eval x := by rw [AffineFun.eval_def, AffineFun.eval_def]; nlinarith
    exact le_trans (schrodingerInitFun_le_two x) (le_trans hU0 hUx)

private def schrodingerUpperRay (l : ℝ) (hl : l ≤ schrodingerInflectNeg) : AffineFun :=
  Classical.choose (schrodinger_upper_ray_exists l hl)

private lemma le_schrodingerUpperRay {l : ℝ} (hl : l ≤ schrodingerInflectNeg) {x : ℝ}
    (hx : l ≤ x) : schrodingerInitFun x ≤ (schrodingerUpperRay l hl).eval x :=
  (Classical.choose_spec (schrodinger_upper_ray_exists l hl)).1 x hx

private lemma schrodingerUpperRay_eval_left {l : ℝ} (hl : l ≤ schrodingerInflectNeg) :
    (schrodingerUpperRay l hl).eval l = schrodingerInitFun l :=
  (Classical.choose_spec (schrodinger_upper_ray_exists l hl)).2

private lemma schrodinger_lower_glue {l u : ℝ} (hl : l ≤ schrodingerInflectNeg)
    (hu : schrodingerInflectPos ≤ u) {L : AffineFun}
    (hleft : ∀ x ∈ Set.Icc l schrodingerInflectNeg, L.eval x ≤ schrodingerInitFun x)
    (hslope : 0 ≤ L.slope) (hLu : L.eval u ≤ schrodingerInitFun u) :
    ∀ x ∈ Set.Icc l u, L.eval x ≤ schrodingerInitFun x := by
  have hright : ∀ x ∈ Set.Icc schrodingerInflectPos u, L.eval x ≤ schrodingerInitFun x :=
    fun x hx ↦ by
      have hLx : L.eval x ≤ L.eval u := by
        rw [AffineFun.eval_def, AffineFun.eval_def]; nlinarith [hx.2]
      have hfu := schrodingerInitFun_antitoneOn_Ici (le_trans schrodingerInflectPos_pos.le hx.1)
        (le_trans schrodingerInflectPos_pos.le hu) hx.2
      exact le_trans (le_trans hLx hLu) hfu
  have hmid := affine_le_of_concaveOn_endpoints concaveOn_schrodingerInitFun_Icc
    (hleft _ ⟨hl, le_rfl⟩) (hright _ ⟨le_rfl, hu⟩)
  intro x hx
  rcases le_total x schrodingerInflectNeg with hx1 | h1x
  · exact hleft x ⟨hx.1, hx1⟩
  · rcases le_total x schrodingerInflectPos with hx2 | h2x
    · exact hmid x ⟨h1x, hx2⟩
    · exact hright x ⟨h2x, hx.2⟩

private lemma schrodinger_lower_r1r3_left_exists (l u : ℝ) (hl : l ≤ schrodingerInflectNeg)
    (hu : schrodingerInflectPos ≤ u) (hlu : u ≤ -l) :
    ∃ L : AffineFun, ∀ x ∈ Set.Icc l u, L.eval x ≤ schrodingerInitFun x := by
  have hlt_lu : l < u := lt_of_lt_of_le (lt_of_le_of_lt hl schrodingerInflectNeg_lt_pos) hu
  let g : ℝ → ℝ := fun d ↦
    (tangentLine schrodingerInitFun schrodingerInitDeriv d).eval u - schrodingerInitFun u
  have hg_cont : ContinuousOn g (Set.Icc l schrodingerInflectNeg) := by
    rw [show g = fun d ↦
        schrodingerInitFun d + schrodingerInitDeriv d * (u - d) - schrodingerInitFun u from
      funext fun d ↦ by dsimp only [g]; rw [tangentLine_eval]]
    exact ((continuous_schrodingerInitFun.add (continuous_schrodingerInitDeriv.mul
      (continuous_const.sub continuous_id))).sub continuous_const).continuousOn
  have hgx1 : 0 ≤ g schrodingerInflectNeg := by
    have htan := le_tangentLine_of_concaveOn concaveOn_schrodingerInitFun_Icc
      ⟨le_rfl, schrodingerInflectNeg_lt_pos.le⟩ (hasDerivWithinAt_schrodingerInitFun _ _)
      schrodingerInflectPos ⟨schrodingerInflectNeg_lt_pos.le, le_rfl⟩
    have hslope := schrodingerInitDeriv_nonneg_of_nonpos schrodingerInflectNeg_neg.le
    have hmon : (tangentLine schrodingerInitFun schrodingerInitDeriv schrodingerInflectNeg).eval
        schrodingerInflectPos ≤
        (tangentLine schrodingerInitFun schrodingerInitDeriv schrodingerInflectNeg).eval u := by
      rw [tangentLine_eval, tangentLine_eval]; nlinarith
    have hu_le := schrodingerInitFun_antitoneOn_Ici schrodingerInflectPos_pos.le
      (le_trans schrodingerInflectPos_pos.le hu) hu
    dsimp only [g]; linarith
  by_cases hgl : g l ≤ 0
  · obtain ⟨d, hd_mem, hgd⟩ := intermediate_value_Icc hl hg_cont ⟨hgl, hgx1⟩
    refine ⟨tangentLine schrodingerInitFun schrodingerInitDeriv d,
      schrodinger_lower_glue hl hu (fun x hx ↦ tangentLine_le_of_convexOn
        convexOn_schrodingerInitFun_Iic hd_mem.2 (hasDerivWithinAt_schrodingerInitFun _ _) x hx.2)
        ?_ (le_of_eq (sub_eq_zero.mp hgd))⟩
    rw [tangentLine_slope]
    exact schrodingerInitDeriv_nonneg_of_nonpos (le_trans hd_mem.2 schrodingerInflectNeg_neg.le)
  · have hgl_pos : 0 < g l := lt_of_not_ge hgl
    have hfl_le_fu : schrodingerInitFun l ≤ schrodingerInitFun u := by
      simpa [schrodingerInitFun_neg] using schrodingerInitFun_antitoneOn_Ici
        (le_trans schrodingerInflectPos_pos.le hu)
        (le_trans (le_trans schrodingerInflectPos_pos.le hu) hlu) hlu
    let L := secantLine schrodingerInitFun l u
    have hslope_nonneg : 0 ≤ L.slope := by
      rw [secantLine_slope_of_ne _ hlt_lu.ne']
      exact div_nonneg (sub_nonneg.mpr hfl_le_fu) (sub_pos.mpr hlt_lu).le
    have hslope_lt : L.slope < schrodingerInitDeriv l := by
      rw [secantLine_slope_of_ne _ hlt_lu.ne', div_lt_iff₀ (sub_pos.mpr hlt_lu)]
      dsimp only [g] at hgl_pos; rw [tangentLine_eval] at hgl_pos; linarith
    refine ⟨L, schrodinger_lower_glue hl hu (fun x hx ↦ ?_) hslope_nonneg
      (le_of_eq (secantLine_eval_right schrodingerInitFun l u))⟩
    have htan := tangentLine_le_of_convexOn convexOn_schrodingerInitFun_Iic hl
      (hasDerivWithinAt_schrodingerInitFun _ _) x hx.2
    rw [tangentLine_eval] at htan; rw [secantLine_eval_eq_left_add _ hlt_lu.ne' x]
    have hmul := mul_le_mul_of_nonneg_right
      ((secantLine_slope_of_ne _ hlt_lu.ne') ▸ hslope_lt.le) (sub_nonneg.mpr hx.1)
    linarith

private def schrodingerLowerR1R3Left (l u : ℝ) (hl : l ≤ schrodingerInflectNeg)
    (hu : schrodingerInflectPos ≤ u) (hlu : u ≤ -l) : AffineFun :=
  Classical.choose (schrodinger_lower_r1r3_left_exists l u hl hu hlu)

private lemma schrodingerLowerR1R3Left_le {l u : ℝ} (hl : l ≤ schrodingerInflectNeg)
    (hu : schrodingerInflectPos ≤ u) (hlu : u ≤ -l) {x : ℝ} (hx : x ∈ Set.Icc l u) :
    (schrodingerLowerR1R3Left l u hl hu hlu).eval x ≤ schrodingerInitFun x :=
  Classical.choose_spec (schrodinger_lower_r1r3_left_exists l u hl hu hlu) x hx

/-- Region `(R₁, R₃)` (`l ≤ x₁ < x₂ ≤ u`): relaxation of `schrodingerInitFun` with upper-bound
convex weight `α ∈ [0, 1]` (`main.tex:1647`). -/
def schrodingerInitRelaxationR1R3 (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (l u : ℝ)
    (hl : l ≤ schrodingerInflectNeg) (hu : schrodingerInflectPos ≤ u) :
    LinearRelaxation schrodingerInitFun l u where
  lower :=
    if hsym : u ≤ -l then schrodingerLowerR1R3Left l u hl hu hsym
    else (schrodingerLowerR1R3Left (-u) (-l) (by rw [schrodingerInflectNeg_def]; linarith)
      (by rw [schrodingerInflectNeg_def] at hl; linarith) (by linarith)).negInput
  upper := AffineFun.convexComb (1 - α) (schrodingerUpperRay l hl)
    (schrodingerUpperRay (-u) (by rw [schrodingerInflectNeg_def]; linarith)).negInput
  lower_le x hx := by
    split_ifs with hsym
    · exact schrodingerLowerR1R3Left_le hl hu hsym hx
    · rw [AffineFun.eval_negInput, ← schrodingerInitFun_neg x]
      exact schrodingerLowerR1R3Left_le _ _ _ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  le_upper x hx := by
    refine le_convexComb_of_le (s := Set.Icc l u) (sub_nonneg.mpr hα1) (by linarith)
      (fun z (hz : z ∈ Set.Icc l u) ↦ le_schrodingerUpperRay hl hz.1) ?_ x hx
    intro z hz; rw [AffineFun.eval_negInput, ← schrodingerInitFun_neg z]
    exact le_schrodingerUpperRay (by rw [schrodingerInflectNeg_def]; linarith)
      (by linarith [hz.2])

/-- Total linear relaxation of `schrodingerInitFun` (`2 sech(x)`) on any interval `[l, u]`
(`l ≤ u`) across all 6 Table-2 region combinations (`main.tex:1647`). -/
def schrodingerInitRelaxation (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (l u : ℝ) (hlu : l ≤ u) :
    LinearRelaxation schrodingerInitFun l u :=
  if hu1 : u ≤ schrodingerInflectNeg then
    schrodingerInitRelaxationR1R1 l u ((l + u) / 2) (by linarith) (by linarith) hu1
  else if hl2 : schrodingerInflectPos ≤ l then
    schrodingerInitRelaxationR3R3 l u ((l + u) / 2) hl2 (by linarith) (by linarith)
  else if hl1 : schrodingerInflectNeg ≤ l then
    if hu2 : u ≤ schrodingerInflectPos then
      schrodingerInitRelaxationR2R2 l u ((l + u) / 2) hl1 (by linarith) (by linarith) hu2
    else
      schrodingerInitRelaxationR2R3 l u hl1 (not_le.mp hl2).le (not_le.mp hu2).le
  else if hu2 : u ≤ schrodingerInflectPos then
    schrodingerInitRelaxationR1R2 l u (not_le.mp hl1).le (not_le.mp hu1).le hu2
  else
    schrodingerInitRelaxationR1R3 α hα0 hα1 l u (not_le.mp hl1).le (not_le.mp hu2).le

/-- Specialization of `schrodingerInitRelaxation` to subintervals `[l, u] ⊆ [-5, 5]` of the
Schrödinger spatial domain (`main.tex:658, 1644`). -/
def schrodingerInitRelaxationFive (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (l u : ℝ) (_hl5 : -5 ≤ l) (hlu : l ≤ u) (_hu5 : u ≤ 5) :
    LinearRelaxation schrodingerInitFun l u :=
  schrodingerInitRelaxation α hα0 hα1 l u hlu

/-- 1D Nonlinear Schrödinger initial-condition squared-error certification on `[l, u]` (including
`[l, u] ⊆ [-5, 5]`, `main.tex:662, 695`): for a complex-valued PINN `(u_re, u_im)` at `t = 0` with
affine bounds `(reLower, reUpper)` and `(imLower, imUpper)` on `[l, u]`, concretization bounds
`|u(0, x) - 2 sech(x)|² = |u_re(0, x) - 2 sech(x)|² + |u_im(0, x)|²`. -/
theorem schrodingerInitError_sq_le {u_re u_im : (Fin 2 → ℝ) → ℝ}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {l u : ℝ} (hlu : l ≤ u)
    {reLower reUpper imLower imUpper : AffineFun}
    (hRe : ∀ x ∈ Set.Icc l u,
      reLower.eval x ≤ u_re (spaceTimeVec 0 (fun _ ↦ x)) ∧
        u_re (spaceTimeVec 0 (fun _ ↦ x)) ≤ reUpper.eval x)
    (hIm : ∀ x ∈ Set.Icc l u,
      imLower.eval x ≤ u_im (spaceTimeVec 0 (fun _ ↦ x)) ∧
        u_im (spaceTimeVec 0 (fun _ ↦ x)) ≤ imUpper.eval x) :
    let R := schrodingerInitRelaxation α hα0 hα1 l u hlu
    let re_lb := (affineIntervalOn (initialDiffLower reLower R) l u).lo
    let re_ub := (affineIntervalOn (initialDiffUpper reUpper R) l u).hi
    let im_lb := (affineIntervalOn imLower l u).lo
    let im_ub := (affineIntervalOn imUpper l u).hi
    ∀ x ∈ Set.Icc l u,
      |u_re (spaceTimeVec 0 (fun _ ↦ x)) - schrodingerInitFun x| ^ 2 +
          |u_im (spaceTimeVec 0 (fun _ ↦ x))| ^ 2 ≤
        max (re_lb ^ 2) (re_ub ^ 2) + max (im_lb ^ 2) (im_ub ^ 2) := by
  intro R re_lb re_ub im_lb im_ub x hx
  obtain ⟨hRL, hRU⟩ := initialDiff_bounds (hRe x hx).1 (hRe x hx).2 R hx
  have hmRL := (mem_affineIntervalOn (initialDiffLower reLower R) hx).1
  have hmRU := (mem_affineIntervalOn (initialDiffUpper reUpper R) hx).2
  have hmIL := (mem_affineIntervalOn imLower hx).1
  have hmIU := (mem_affineIntervalOn imUpper hx).2
  exact add_le_add (sq_le_max_sq_of_bounds (le_trans hmRL hRL) (le_trans hRU hmRU))
    (sq_le_max_sq_of_bounds (le_trans hmIL (hIm x hx).1) (le_trans (hIm x hx).2 hmIU))

end SchrodingerInitialRelaxation

/-! ### Section 3: Section 5.1 — `x² cos(πx)` on `[-1, 1]` and Allen–Cahn's Initial Condition -/

section AllenCahnInitialRelaxation

/-- 1D Allen–Cahn initial datum `u₀(x) = x^2 cos(πx)` on `[-1, 1]` (`main.tex:670, 701`). -/
def allenCahnInitFun (x : ℝ) : ℝ := x ^ 2 * Real.cos (Real.pi * x)

/-- First derivative `u₀'(x) = 2x cos(πx) - π x^2 sin(πx)` of `allenCahnInitFun`. -/
def allenCahnInitDeriv (x : ℝ) : ℝ :=
  2 * x * Real.cos (Real.pi * x) - Real.pi * x ^ 2 * Real.sin (Real.pi * x)

/-- Second derivative `u₀''(x) = (2 - π^2 x^2) cos(πx) - 4πx sin(πx)` of
`allenCahnInitFun`. -/
def allenCahnInitSecondDeriv (x : ℝ) : ℝ :=
  (2 - Real.pi ^ 2 * x ^ 2) * Real.cos (Real.pi * x) -
    4 * Real.pi * x * Real.sin (Real.pi * x)

theorem allenCahnInitFun_def (x : ℝ) :
    allenCahnInitFun x = x ^ 2 * Real.cos (Real.pi * x) := by rfl

theorem allenCahnInitDeriv_def (x : ℝ) :
    allenCahnInitDeriv x =
      2 * x * Real.cos (Real.pi * x) - Real.pi * x ^ 2 * Real.sin (Real.pi * x) := by rfl

theorem allenCahnInitSecondDeriv_def (x : ℝ) :
    allenCahnInitSecondDeriv x =
      (2 - Real.pi ^ 2 * x ^ 2) * Real.cos (Real.pi * x) -
        4 * Real.pi * x * Real.sin (Real.pi * x) := by rfl

@[simp] theorem allenCahnInitFun_zero : allenCahnInitFun 0 = 0 := by
  simp [allenCahnInitFun_def]

@[simp] theorem allenCahnInitFun_one : allenCahnInitFun 1 = -1 := by
  simp [allenCahnInitFun_def]

@[simp] theorem allenCahnInitFun_neg_one : allenCahnInitFun (-1) = -1 := by
  simp [allenCahnInitFun_def]

theorem allenCahnInitFun_neg (x : ℝ) : allenCahnInitFun (-x) = allenCahnInitFun x := by
  simp [allenCahnInitFun_def]

@[simp] theorem allenCahnInitDeriv_zero : allenCahnInitDeriv 0 = 0 := by
  simp [allenCahnInitDeriv_def]

/-- First derivative of `allenCahnInitFun`:
`d/dx (x^2 cos(πx)) = 2x cos(πx) - π x^2 sin(πx)`. -/
theorem hasDerivAt_allenCahnInitFun (x : ℝ) :
    HasDerivAt allenCahnInitFun (allenCahnInitDeriv x) x := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi * s))
      (-Real.sin (Real.pi * x) * Real.pi) x := by
    convert (Real.hasDerivAt_cos (Real.pi * x)).scomp x hlin using 1
    · rfl
    · rw [smul_eq_mul]; ring
  convert h1.mul h2 using 1
  · rfl
  · rw [allenCahnInitDeriv_def]; ring

/-- Second derivative of `allenCahnInitFun`:
`d/dx (2x cos(πx) - π x^2 sin(πx)) = (2 - π^2 x^2) cos(πx) - 4πx sin(πx)`. -/
theorem hasDerivAt_allenCahnInitDeriv (x : ℝ) :
    HasDerivAt allenCahnInitDeriv (allenCahnInitSecondDeriv x) x := by
  have ha1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi * s))
      (-Real.sin (Real.pi * x) * Real.pi) x := by
    convert (Real.hasDerivAt_cos (Real.pi * x)).scomp x hlin using 1
    · rfl
    · rw [smul_eq_mul]; ring
  have hb1 : HasDerivAt (fun s : ℝ ↦ Real.pi * s ^ 2) (Real.pi * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul Real.pi
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * s))
      (Real.cos (Real.pi * x) * Real.pi) x := by
    convert (Real.hasDerivAt_sin (Real.pi * x)).scomp x hlin using 1
    · rfl
    · rw [smul_eq_mul]; ring
  convert (ha1.mul hcos).sub (hb1.mul hsin) using 1
  · rfl
  · rw [allenCahnInitSecondDeriv_def]; ring

theorem continuous_allenCahnInitFun : Continuous allenCahnInitFun :=
  (continuous_pow 2).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))

theorem continuous_allenCahnInitDeriv : Continuous allenCahnInitDeriv :=
  ((continuous_const.mul continuous_id).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).sub
    ((continuous_const.mul (continuous_pow 2)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))

/-- Uniform second-derivative bound `|u₀''(x)| ≤ 25` for `allenCahnInitFun` on `[-1, 1]`. -/
theorem allenCahnInitSecondDeriv_abs_le {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |allenCahnInitSecondDeriv x| ≤ 25 := by
  have hx_abs : |x| ≤ 1 := abs_le.mpr hx
  have hx_sq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_sq : Real.pi ^ 2 < 3.15 ^ 2 := by nlinarith
  have hpx_sq : |Real.pi ^ 2 * x ^ 2| ≤ 3.15 ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    nlinarith [sq_nonneg Real.pi]
  have hterm1 : |(2 - Real.pi ^ 2 * x ^ 2) * Real.cos (Real.pi * x)| ≤ 2 + 3.15 ^ 2 := by
    rw [abs_mul]
    calc |2 - Real.pi ^ 2 * x ^ 2| * |Real.cos (Real.pi * x)|
        ≤ |2 - Real.pi ^ 2 * x ^ 2| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ ≤ (|(2 : ℝ)| + |Real.pi ^ 2 * x ^ 2|) * 1 := by
          gcongr; exact abs_sub 2 _
      _ ≤ (2 + 3.15 ^ 2) * 1 := by norm_num at *; linarith
      _ = 2 + 3.15 ^ 2 := mul_one _
  have hterm2 : |4 * Real.pi * x * Real.sin (Real.pi * x)| ≤ 4 * 3.15 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hpi0]
    have hsin : |Real.sin (Real.pi * x)| ≤ 1 := Real.abs_sin_le_one _
    have h1 : 4 * Real.pi * |x| ≤ 4 * 3.15 := by nlinarith
    calc 4 * Real.pi * |x| * |Real.sin (Real.pi * x)|
        ≤ 4 * Real.pi * |x| * 1 :=
          mul_le_mul_of_nonneg_left hsin (by positivity)
      _ ≤ 4 * 3.15 := by linarith
  rw [allenCahnInitSecondDeriv_def]
  calc |(2 - Real.pi ^ 2 * x ^ 2) * Real.cos (Real.pi * x) -
          4 * Real.pi * x * Real.sin (Real.pi * x)|
      ≤ |(2 - Real.pi ^ 2 * x ^ 2) * Real.cos (Real.pi * x)| +
          |4 * Real.pi * x * Real.sin (Real.pi * x)| := abs_sub _ _
    _ ≤ (2 + 3.15 ^ 2) + 4 * 3.15 := add_le_add hterm1 hterm2
    _ ≤ 25 := by norm_num

/-- Quadratic convexification `x ↦ u₀(x) + (25 / 2) x^2` is convex on `[-1, 1]`. -/
theorem convexOn_allenCahn_add_quad :
    ConvexOn ℝ (Set.Icc (-1 : ℝ) 1)
      (fun x ↦ allenCahnInitFun x + (25 / 2 : ℝ) * x ^ 2) := by
  refine convexOn_of_deriv2_nonneg (convex_Icc (-1) 1)
    (f' := fun x ↦ allenCahnInitDeriv x + 25 * x)
    (f'' := fun x ↦ allenCahnInitSecondDeriv x + 25)
    (continuous_allenCahnInitFun.add (continuous_const.mul (continuous_pow 2))).continuousOn
    (continuous_allenCahnInitDeriv.add (continuous_const.mul continuous_id)).continuousOn
    (fun x ↦ ?_) (fun x ↦ ?_) fun x hx ↦ ?_
  · have hq : HasDerivAt (fun s : ℝ ↦ (25 / 2 : ℝ) * s ^ 2) (25 * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (25 / 2 : ℝ) using 1; ring
    exact (hasDerivAt_allenCahnInitFun x).add hq
  · have hq' : HasDerivAt (fun s : ℝ ↦ (25 : ℝ) * s) 25 x := by
      simpa using (hasDerivAt_id x).const_mul (25 : ℝ)
    exact (hasDerivAt_allenCahnInitDeriv x).add hq'
  · have habs := (abs_le.mp (allenCahnInitSecondDeriv_abs_le hx)).1
    linarith

/-- Quadratic convexification `x ↦ (25 / 2) x^2 - u₀(x)` is convex on `[-1, 1]`. -/
theorem convexOn_quad_sub_allenCahn :
    ConvexOn ℝ (Set.Icc (-1 : ℝ) 1)
      (fun x ↦ (25 / 2 : ℝ) * x ^ 2 - allenCahnInitFun x) := by
  refine convexOn_of_deriv2_nonneg (convex_Icc (-1) 1)
    (f' := fun x ↦ 25 * x - allenCahnInitDeriv x)
    (f'' := fun x ↦ 25 - allenCahnInitSecondDeriv x)
    ((continuous_const.mul (continuous_pow 2)).sub continuous_allenCahnInitFun).continuousOn
    ((continuous_const.mul continuous_id).sub continuous_allenCahnInitDeriv).continuousOn
    (fun x ↦ ?_) (fun x ↦ ?_) fun x hx ↦ ?_
  · have hq : HasDerivAt (fun s : ℝ ↦ (25 / 2 : ℝ) * s ^ 2) (25 * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (25 / 2 : ℝ) using 1; ring
    exact hq.sub (hasDerivAt_allenCahnInitFun x)
  · have hq' : HasDerivAt (fun s : ℝ ↦ (25 : ℝ) * s) 25 x := by
      simpa using (hasDerivAt_id x).const_mul (25 : ℝ)
    exact hq'.sub (hasDerivAt_allenCahnInitDeriv x)
  · have habs := (abs_le.mp (allenCahnInitSecondDeriv_abs_le hx)).2
    linarith

/-- Linear relaxation of `allenCahnInitFun` (`x^2 cos(πx)`) on any subinterval `[l, u] ⊆ [-1, 1]`
via quadratic convexification with curvature bound `M = 25` (`main.tex:670, 701`). -/
def allenCahnInitRelaxation (l u : ℝ) (hl : -1 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
    LinearRelaxation allenCahnInitFun l u :=
  let d : ℝ := (l + u) / 2
  let secSq : AffineFun := secantLine (fun s ↦ s ^ 2) l u
  let g : ℝ → ℝ := fun s ↦ allenCahnInitFun s + (25 / 2 : ℝ) * s ^ 2
  let g' : ℝ → ℝ := fun s ↦ allenCahnInitDeriv s + 25 * s
  let h : ℝ → ℝ := fun s ↦ (25 / 2 : ℝ) * s ^ 2 - allenCahnInitFun s
  let h' : ℝ → ℝ := fun s ↦ 25 * s - allenCahnInitDeriv s
  { lower := (tangentLine g g' d).add (secSq.smul (25 / 2)).negOut
    upper := (secSq.smul (25 / 2)).add (tangentLine h h' d).negOut
    lower_le := fun x hx ↦ by
      have hd_mem : d ∈ Set.Icc l u := by dsimp only [d]; exact ⟨by linarith, by linarith⟩
      have hg_conv : ConvexOn ℝ (Set.Icc l u) g :=
        convexOn_allenCahn_add_quad.subset
          (fun _ hy ↦ ⟨le_trans hl hy.1, le_trans hy.2 hu⟩) (convex_Icc l u)
      have hq_conv : ConvexOn ℝ (Set.Icc l u) (fun s : ℝ ↦ s ^ 2) :=
        (Even.convexOn_pow even_two).subset (Set.subset_univ _) (convex_Icc l u)
      have hq_deriv : HasDerivAt (fun s : ℝ ↦ (25 / 2 : ℝ) * s ^ 2) (25 * d) d := by
        convert (hasDerivAt_pow 2 d).const_mul (25 / 2 : ℝ) using 1; ring
      have hg_deriv : HasDerivWithinAt g (g' d) (Set.Icc l u) d :=
        ((hasDerivAt_allenCahnInitFun d).add hq_deriv).hasDerivWithinAt
      have htan := tangentLine_le_of_convexOn hg_conv hd_mem hg_deriv x hx
      have hsec := le_secantLine_of_convexOn hq_conv x hx
      simp only [AffineFun.eval_add, AffineFun.eval_negOut, AffineFun.eval_smul]
      dsimp only [g] at htan
      linarith
    le_upper := fun x hx ↦ by
      have hd_mem : d ∈ Set.Icc l u := by dsimp only [d]; exact ⟨by linarith, by linarith⟩
      have hh_conv : ConvexOn ℝ (Set.Icc l u) h :=
        convexOn_quad_sub_allenCahn.subset
          (fun _ hy ↦ ⟨le_trans hl hy.1, le_trans hy.2 hu⟩) (convex_Icc l u)
      have hq_conv : ConvexOn ℝ (Set.Icc l u) (fun s : ℝ ↦ s ^ 2) :=
        (Even.convexOn_pow even_two).subset (Set.subset_univ _) (convex_Icc l u)
      have hq_deriv : HasDerivAt (fun s : ℝ ↦ (25 / 2 : ℝ) * s ^ 2) (25 * d) d := by
        convert (hasDerivAt_pow 2 d).const_mul (25 / 2 : ℝ) using 1; ring
      have hh_deriv : HasDerivWithinAt h (h' d) (Set.Icc l u) d :=
        (hq_deriv.sub (hasDerivAt_allenCahnInitFun d)).hasDerivWithinAt
      have htan := tangentLine_le_of_convexOn hh_conv hd_mem hh_deriv x hx
      have hsec := le_secantLine_of_convexOn hq_conv x hx
      simp only [AffineFun.eval_add, AffineFun.eval_negOut, AffineFun.eval_smul]
      dsimp only [h] at htan
      linarith }

theorem allenCahnInitRelaxation_lower (l u : ℝ) (hl : -1 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
    (allenCahnInitRelaxation l u hl hlu hu).lower =
      (tangentLine (fun s ↦ allenCahnInitFun s + (25 / 2 : ℝ) * s ^ 2)
        (fun s ↦ allenCahnInitDeriv s + 25 * s) ((l + u) / 2)).add
        ((secantLine (fun s ↦ s ^ 2) l u).smul (25 / 2)).negOut := by rfl

theorem allenCahnInitRelaxation_upper (l u : ℝ) (hl : -1 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
    (allenCahnInitRelaxation l u hl hlu hu).upper =
      ((secantLine (fun s ↦ s ^ 2) l u).smul (25 / 2)).add
        (tangentLine (fun s ↦ (25 / 2 : ℝ) * s ^ 2 - allenCahnInitFun s)
          (fun s ↦ 25 * s - allenCahnInitDeriv s) ((l + u) / 2)).negOut := by rfl

/-- Allen–Cahn PINN initial-condition squared-error certification on `[l, u] ⊆ [-1, 1]`
(Definition 1 condition 1, `main.tex:327, 670, 701`): given affine bounds `uLower, uUpper` on the
`t = 0` slice `x ↦ u(0, x)` over `[l, u]`, concretizing `initialDiffLower`/`initialDiffUpper`
yields `[err_lb, err_ub]` with `|u(0, x) - x^2 cos(πx)|^2 ≤ max (err_lb ^ 2) (err_ub ^ 2)`. -/
theorem allenCahnInitError_sq_le {u_net : (Fin 2 → ℝ) → ℝ} {l u : ℝ}
    (hl : -1 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1)
    {uLower uUpper : AffineFun}
    (hNet : ∀ x ∈ Set.Icc l u,
      uLower.eval x ≤ u_net (spaceTimeVec 0 (fun _ ↦ x)) ∧
        u_net (spaceTimeVec 0 (fun _ ↦ x)) ≤ uUpper.eval x) :
    let R := allenCahnInitRelaxation l u hl hlu hu
    let err_lb := (affineIntervalOn (initialDiffLower uLower R) l u).lo
    let err_ub := (affineIntervalOn (initialDiffUpper uUpper R) l u).hi
    ∀ x ∈ Set.Icc l u,
      |u_net (spaceTimeVec 0 (fun _ ↦ x)) - allenCahnInitFun x| ^ 2 ≤
        max (err_lb ^ 2) (err_ub ^ 2) := by
  intro R err_lb err_ub x hx
  obtain ⟨hL, hU⟩ := initialDiff_bounds (hNet x hx).1 (hNet x hx).2 R hx
  have hmemL := (mem_affineIntervalOn (initialDiffLower uLower R) hx).1
  have hmemU := (mem_affineIntervalOn (initialDiffUpper uUpper R) hx).2
  exact sq_le_max_sq_of_bounds (le_trans hmemL hL) (le_trans hU hmemU)

end AllenCahnInitialRelaxation

/-! ### Section 4: Non-Vacuity and Strict Interior Gap Witnesses -/

section InitialRelaxationWitnesses

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]

private lemma schrodingerInflectPos_lt_five : schrodingerInflectPos < 5 := by
  have h1_lt_sinh5 : (1 : ℝ) < Real.sinh 5 := by
    rw [Real.sinh_eq]
    have he5 : (32 : ℝ) < Real.exp 5 := by
      rw [show Real.exp 5 = Real.exp 1 ^ 5 from by rw [← Real.exp_nat_mul]; norm_num]
      have h25 := pow_lt_pow_left₀ two_lt_exp_one (by norm_num) (by norm_num : 5 ≠ 0)
      linarith [show (2 : ℝ) ^ 5 = 32 from by norm_num]
    have hinv_lt : Real.exp (-5) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  rw [schrodingerInflectPos_def, ← Real.arsinh_sinh 5]
  exact Real.arsinh_lt_arsinh.mpr h1_lt_sinh5

private lemma schrodingerInitFun_five_lt_half : schrodingerInitFun 5 < 1 / 2 := by
  rw [schrodingerInitFun_def, div_lt_iff₀ (Real.cosh_pos 5), Real.cosh_eq]
  have he5 : (32 : ℝ) < Real.exp 5 := by
    rw [show Real.exp 5 = Real.exp 1 ^ 5 from by rw [← Real.exp_nat_mul]; norm_num]
    have h25 := pow_lt_pow_left₀ two_lt_exp_one (by norm_num) (by norm_num : 5 ≠ 0)
    linarith [show (2 : ℝ) ^ 5 = 32 from by norm_num]
  have hinv_pos : 0 < Real.exp (-5) := Real.exp_pos (-5)
  linarith

private lemma two_lt_schrodingerUpperRay_zero_five (h5 : -5 ≤ schrodingerInflectNeg) :
    2 < (schrodingerUpperRay (-5) h5).eval 0 := by
  set U := schrodingerUpperRay (-5) h5
  have hUm5 : U.eval (-5) = schrodingerInitFun (-5) := schrodingerUpperRay_eval_left h5
  have hUq : schrodingerInitFun (-1 / 10) ≤ U.eval (-1 / 10) :=
    le_schrodingerUpperRay h5 (by norm_num : (-5 : ℝ) ≤ -1 / 10)
  have hcosh_lt : Real.cosh (1 / 10 : ℝ) < 101 / 100 := by
    rw [Real.cosh_eq]
    have hp := Real.exp_bound (x := 1 / 10) (n := 2) (by norm_num) (by norm_num)
    have hm := Real.exp_bound (x := -(1 / 10)) (n := 2) (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hp hm
    linarith [(abs_le.mp hp).2, (abs_le.mp hm).2]
  have hval_q : (200 / 101 : ℝ) < schrodingerInitFun (-1 / 10) := by
    rw [show (-1 / 10 : ℝ) = -(1 / 10) by ring, schrodingerInitFun_neg, schrodingerInitFun_def,
      lt_div_iff₀ (Real.cosh_pos _)]
    linarith
  have hval_m5 : schrodingerInitFun (-5) < 1 / 2 := by
    rw [schrodingerInitFun_neg]; exact schrodingerInitFun_five_lt_half
  have haff : U.eval (-1 / 10) = (1 / 50 : ℝ) * U.eval (-5) + (49 / 50 : ℝ) * U.eval 0 := by
    rw [AffineFun.eval_def, AffineFun.eval_def, AffineFun.eval_def]; ring
  linarith

/-- Non-vacuity and strict-gap witness for `burgersInitRelaxation` on `[-1, 1]` (Appendix D.1):
the relaxation encloses `burgersInitFun` (`-sin(πx)`) across `[-1, 1]` and exhibits a strict
interior gap at `0` (`lower.eval 0 < 0 < upper.eval 0`). -/
theorem exists_burgersInitRelaxation_witness :
    let R := burgersInitRelaxation (-1) 1 le_rfl (by norm_num) le_rfl
    (∀ x ∈ Set.Icc (-1 : ℝ) 1,
      R.lower.eval x ≤ burgersInitFun x ∧ burgersInitFun x ≤ R.upper.eval x) ∧
    R.lower.eval 0 < burgersInitFun 0 ∧ burgersInitFun 0 < R.upper.eval 0 := by
  intro R
  have hlo0 : R.lower.eval 0 < 0 := by
    have hLm1 := R.lower_le (-1) ⟨le_rfl, by norm_num⟩
    have hLhalf := R.lower_le (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [burgersInitFun_neg_one] at hLm1; rw [burgersInitFun_half] at hLhalf
    have haff : R.lower.eval (1 / 2) =
        (3 / 2 : ℝ) * R.lower.eval 0 - (1 / 2 : ℝ) * R.lower.eval (-1) := by
      rw [AffineFun.eval_def, AffineFun.eval_def, AffineFun.eval_def]; ring
    linarith
  have hup0 : 0 < R.upper.eval 0 := by
    have hU1 := R.le_upper 1 ⟨by norm_num, le_rfl⟩
    have hUmhalf := R.le_upper (-1 / 2) ⟨by norm_num, by norm_num⟩
    rw [burgersInitFun_one] at hU1; rw [burgersInitFun_neg_half] at hUmhalf
    have haff : R.upper.eval (-1 / 2) =
        (3 / 2 : ℝ) * R.upper.eval 0 - (1 / 2 : ℝ) * R.upper.eval 1 := by
      rw [AffineFun.eval_def, AffineFun.eval_def, AffineFun.eval_def]; ring
    linarith
  rw [burgersInitFun_zero]
  exact ⟨fun x hx ↦ ⟨R.lower_le x hx, R.le_upper x hx⟩, hlo0, hup0⟩

/-- Non-vacuity and strict-gap witness for `schrodingerInitRelaxationFive` on `[-5, 5]`
(Appendix D.2, spanning `\mathcal{R}_1` to `\mathcal{R}_3`): for `α = 1/2`, the relaxation
encloses `schrodingerInitFun` (`2 sech(x)`) across `[-5, 5]` and exhibits a strict interior gap at
`0` (`lower.eval 0 < 2 < upper.eval 0`). -/
theorem exists_schrodingerInitRelaxation_witness :
    let R := schrodingerInitRelaxationFive (1 / 2) (by norm_num) (by norm_num)
      (-5) 5 le_rfl (by norm_num) le_rfl
    (-5 < schrodingerInflectNeg ∧ schrodingerInflectPos < 5) ∧
    (∀ x ∈ Set.Icc (-5 : ℝ) 5,
      R.lower.eval x ≤ schrodingerInitFun x ∧ schrodingerInitFun x ≤ R.upper.eval x) ∧
    R.lower.eval 0 < schrodingerInitFun 0 ∧ schrodingerInitFun 0 < R.upper.eval 0 := by
  intro R
  have hx2 := schrodingerInflectPos_lt_five
  have hx1 : (-5 : ℝ) < schrodingerInflectNeg := by rw [schrodingerInflectNeg_def]; linarith
  have hlo0 : R.lower.eval 0 < 2 := by
    have hLm5 := R.lower_le (-5) ⟨le_rfl, by norm_num⟩
    have hLp5 := R.lower_le 5 ⟨by norm_num, le_rfl⟩
    have hf5 := schrodingerInitFun_five_lt_half
    have hfm5 : schrodingerInitFun (-5) < 1 / 2 := by rw [schrodingerInitFun_neg]; exact hf5
    have haff : R.lower.eval 0 = (R.lower.eval (-5) + R.lower.eval 5) / 2 := by
      rw [AffineFun.eval_def, AffineFun.eval_def, AffineFun.eval_def]; ring
    linarith
  have hup0 : 2 < R.upper.eval 0 := by
    have hxn := schrodingerInflectNeg_neg; have hxp := schrodingerInflectPos_pos
    dsimp only [R, schrodingerInitRelaxationFive, schrodingerInitRelaxation]
    split_ifs <;> first | (exfalso; linarith) |
      (simp only [schrodingerInitRelaxationR1R3, AffineFun.eval_convexComb]
       have hU1 := two_lt_schrodingerUpperRay_zero_five (by linarith)
       have hU2 : 2 < (schrodingerUpperRay (-5)
           (by rw [schrodingerInflectNeg_def]; linarith)).negInput.eval 0 := by
         rw [AffineFun.eval_negInput, neg_zero]; exact two_lt_schrodingerUpperRay_zero_five _
       linarith)
  rw [schrodingerInitFun_zero]
  exact ⟨⟨hx1, hx2⟩, fun x hx ↦ ⟨R.lower_le x hx, R.le_upper x hx⟩, hlo0, hup0⟩

/-- Non-vacuity and strict-gap witness for `allenCahnInitRelaxation` on `[-1, 1]`
(`main.tex:670, 701`): the relaxation encloses `allenCahnInitFun` (`x^2 cos(πx)`) across `[-1, 1]`
and exhibits a strict interior gap at `0` (`lower.eval 0 < 0 < upper.eval 0`). -/
theorem exists_allenCahnInitRelaxation_witness :
    let R := allenCahnInitRelaxation (-1) 1 le_rfl (by norm_num) le_rfl
    (∀ x ∈ Set.Icc (-1 : ℝ) 1,
      R.lower.eval x ≤ allenCahnInitFun x ∧ allenCahnInitFun x ≤ R.upper.eval x) ∧
    R.lower.eval 0 < allenCahnInitFun 0 ∧ allenCahnInitFun 0 < R.upper.eval 0 := by
  intro R
  have hsec0 : (secantLine (fun s : ℝ ↦ s ^ 2) (-1) 1).eval 0 = 1 := by
    rw [secantLine_eval_eq_combo (fun s : ℝ ↦ s ^ 2) (by norm_num : (1 : ℝ) ≠ -1) 0]
    norm_num
  have hmid : ((-1 : ℝ) + 1) / 2 = 0 := by norm_num
  have hlo0 : R.lower.eval 0 < 0 := by
    rw [allenCahnInitRelaxation_lower, AffineFun.eval_add, AffineFun.eval_negOut,
      AffineFun.eval_smul, hmid, tangentLine_eval_self, hsec0, allenCahnInitFun_zero]
    norm_num
  have hup0 : 0 < R.upper.eval 0 := by
    rw [allenCahnInitRelaxation_upper, AffineFun.eval_add, AffineFun.eval_negOut,
      AffineFun.eval_smul, hmid, tangentLine_eval_self, hsec0, allenCahnInitFun_zero]
    norm_num
  rw [allenCahnInitFun_zero]
  exact ⟨fun x hx ↦ ⟨R.lower_le x hx, R.le_upper x hx⟩, hlo0, hup0⟩

end InitialRelaxationWitnesses

end

end Papers.arxiv_2305_10157

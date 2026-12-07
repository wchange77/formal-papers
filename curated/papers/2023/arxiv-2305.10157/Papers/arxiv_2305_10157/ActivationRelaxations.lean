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

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Papers.arxiv_2305_10157.PartialDerivatives

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Linear Relaxations of `Real.tanh`, `deriv Real.tanh`, and `iteratedDeriv 2 Real.tanh`

Formalizes Appendix C (`\label{app:tanh_relaxations}`, `main.tex:1407-1546`, Tables 2 and 3,
Figures 6 and 7) of *Efficient Error Certification for Physics-Informed Neural Networks*
(`arXiv:2305.10157v1`) under standard Lean axioms:

1. **Tangent-secant gap `τ` and factored affine lines (`main.tex:1412-1413`)**: `tangentSecantGap`,
   `tangentSecantGap_eq_zero_iff`, `factoredAffineFun`, factored `AffineFun`, `tangentLine`,
   and `secantLine`.
2. **Relaxing `σ(y) = Real.tanh y` (`main.tex:1414`)**: `tanhRelaxationConvex`,
   `tanhRelaxationConcave`, `tanhRelaxationCross`, `tanhActivationRelaxation`.
3. **Derivatives and regions of `σ'` and `σ''` (`main.tex:1468, 1541`)**: `tanhDeriv`,
   `tanhSecondDeriv`, `tanhThirdDeriv`, `tanhFourthDeriv`, inflection points
   `tanhDerivInflectNeg`/`Pos` (`± artanh(1/√3)`) and `tanhSecondDerivInflectNeg`/`Pos`
   (`± artanh(√(2/3))`), extrema `± 4/(3√3)`, and `ConvexOn`/`ConcaveOn` on each region.
4. **Table 2 relaxations for `σ'(y) = 1 - tanh²(y)` (`main.tex:1416-1475`)**: all 6 region-pair
   constructors `tanhDerivRelaxationR1R1`..`R1R3` and total `tanhDerivRelaxation`.
5. **Table 3 relaxations for `σ''(y)` (`main.tex:1476-1546`)**: all 10 region-pair constructors
   `tanhSecondDerivRelaxationR1R1`..`R1R4`, total `tanhSecondDerivRelaxation`, and witnesses.

## Source correspondence

From `main.tex`:
- Lines `1412-1414`: `tangentSecantGap`, `factoredAffineFun`, `tanhRelaxationConvex`,
  `tanhRelaxationConcave`, `tanhRelaxationCross`, `tanhActivationRelaxation`.
- Lines `1416-1475`: `tanhDerivRelaxationR1R1`..`R1R3`,
  `tanhDerivRelaxation`.
- Lines `1476-1546`:
  `tanhSecondDerivRelaxationR1R1`..`R1R4`, `tanhSecondDerivRelaxation`.

## Source notes

In `arXiv:2305.10157v1` (`main.tex:1426-1511`): Table 2 (`(R₁, R₃)`) and Table 3 (`(R₁, R₃)`,
`(R₂, R₄)`, `(R₁, R₄)`) combine upper/lower lines via `α β₁ + (1 - α) β₂` instead of
`AffineFun.convexComb`; several cells misprint `σ`/`σ'` for `σ'`/`σ''`, write
`τ_{y₁, u_b}(σ', l_b, d₃)` for `τ_{0, u_b}(σ'', l_b, d₃)`, or omit the endpoint secant fallback.
-/

public section

namespace Papers.arxiv_2305_10157

open NeuralNetwork NumericalAnalysis

noncomputable section

/-! ### Private Convexity, Derivative, and Transport Helpers -/

private lemma affine_le_of_concaveOn_endpoints {f : ℝ → ℝ} {a b : ℝ}
    (hf : ConcaveOn ℝ (Set.Icc a b) f) {L : AffineFun} (ha : L.eval a ≤ f a)
    (hb : L.eval b ≤ f b) : ∀ y ∈ Set.Icc a b, L.eval y ≤ f y := by
  intro y hy
  by_cases heq : b = a
  · have hya : y = a := le_antisymm (heq ▸ hy.2) hy.1; subst hya; exact ha
  · have hlt : a < b := lt_of_le_of_ne (le_trans hy.1 hy.2) (Ne.symm heq)
    have hsec := secantLine_le_of_concaveOn hf y hy; let t : ℝ := (y - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.1) (sub_pos.mpr hlt).le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hy.2]))
    have hsec_eq : (secantLine f a b).eval y = (1 - t) * f a + t * f b :=
      secantLine_eval_eq_combo f heq y
    have hL_eq : L.eval y = (1 - t) * L.eval a + t * L.eval b := by
      have hy_eq : y = (1 - t) * a + t * b := by
        dsimp only [t]; field_simp [(sub_pos.mpr hlt).ne']; ring
      rw [AffineFun.eval_def, AffineFun.eval_def, AffineFun.eval_def, hy_eq]; ring
    rw [hL_eq]; nlinarith [hsec, hsec_eq]

private lemma le_affine_of_convexOn_endpoints {f : ℝ → ℝ} {a b : ℝ}
    (hf : ConvexOn ℝ (Set.Icc a b) f) {U : AffineFun} (ha : f a ≤ U.eval a)
    (hb : f b ≤ U.eval b) : ∀ y ∈ Set.Icc a b, f y ≤ U.eval y := by
  intro y hy
  have hneg := affine_le_of_concaveOn_endpoints hf.neg (L := U.negOut)
    (by rw [AffineFun.eval_negOut]; exact neg_le_neg ha)
    (by rw [AffineFun.eval_negOut]; exact neg_le_neg hb) y hy
  rw [AffineFun.eval_negOut] at hneg; simp only [Pi.neg_apply] at hneg; linarith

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

private def transport_relaxation {f g : ℝ → ℝ} {l u : ℝ} (hfg : ∀ y, f y = g y)
    (R : LinearRelaxation f l u) : LinearRelaxation g l u where
  lower := R.lower; upper := R.upper
  lower_le y hy := by rw [← hfg y]; exact R.lower_le y hy
  le_upper y hy := by rw [← hfg y]; exact R.le_upper y hy

/-! ### Section 1: Tangent-Secant Gap `τ` and Factored Affine Lines -/

section TangentSecantInterface

/-- Tangent-secant gap `τ(h, p, d) = (h p - h d) / (p - d) - h' d` (`main.tex:1412`). -/
def tangentSecantGap (h h' : ℝ → ℝ) (p d : ℝ) : ℝ := (h p - h d) / (p - d) - h' d

/-- Definitional formula for `tangentSecantGap`. -/
theorem tangentSecantGap_def (h h' : ℝ → ℝ) (p d : ℝ) :
    tangentSecantGap h h' p d = (h p - h d) / (p - d) - h' d := by rfl

/-- For `p ≠ d`, `τ(h, p, d) = 0` iff the tangent line at `d` passes through `(p, h p)`. -/
theorem tangentSecantGap_eq_zero_iff (h h' : ℝ → ℝ) {p d : ℝ} (hne : p ≠ d) :
    tangentSecantGap h h' p d = 0 ↔ (tangentLine h h' d).eval p = h p := by
  have hpd : p - d ≠ 0 := sub_ne_zero.mpr hne
  rw [tangentSecantGap_def, tangentLine_eval, sub_eq_zero, div_eq_iff hpd]
  constructor <;> intro heq <;> linarith

/-- Factored affine line `y ↦ α * (y + β)` (`main.tex:1412`). -/
def factoredAffineFun (α β : ℝ) : AffineFun := ⟨α, α * β⟩

@[simp, grind =] lemma factoredAffineFun_slope (α β : ℝ) :
    (factoredAffineFun α β).slope = α := by rfl
@[simp, grind =] lemma factoredAffineFun_intercept (α β : ℝ) :
    (factoredAffineFun α β).intercept = α * β := by rfl
@[simp, grind =] theorem factoredAffineFun_eval (α β y : ℝ) :
    (factoredAffineFun α β).eval y = α * (y + β) := by
  rw [AffineFun.eval_def, factoredAffineFun_slope, factoredAffineFun_intercept]; ring

/-- Any `AffineFun` with nonzero slope factors as `y ↦ L.slope * (y + L.intercept / L.slope)`. -/
theorem affineFun_eq_factoredAffineFun {L : AffineFun} (hL : L.slope ≠ 0) :
    L = factoredAffineFun L.slope (L.intercept / L.slope) := by
  ext
  · rw [factoredAffineFun_slope]
  · rw [factoredAffineFun_intercept, mul_div_cancel₀ _ hL]

/-- Factored form of `tangentLine h h' d` when `h' d ≠ 0`: `β = h d / h' d - d`. -/
theorem tangentLine_eq_factored {h h' : ℝ → ℝ} {d : ℝ} (hd : h' d ≠ 0) :
    tangentLine h h' d = factoredAffineFun (h' d) (h d / h' d - d) := by
  ext
  · rw [tangentLine_slope, factoredAffineFun_slope]
  · rw [tangentLine_intercept, factoredAffineFun_intercept, mul_sub, mul_div_cancel₀ _ hd]

/-- Factored form of `secantLine h l u` when its slope `α = (h u - h l) / (u - l)` is nonzero:
`β = h l / α - l`. -/
theorem secantLine_eq_factored {h : ℝ → ℝ} {l u : ℝ} (hslope : (secantLine h l u).slope ≠ 0) :
    secantLine h l u =
      factoredAffineFun ((h u - h l) / (u - l)) (h l / ((h u - h l) / (u - l)) - l) := by
  have hne : u ≠ l := fun heq ↦ by rw [secantLine_eq_of_eq h heq] at hslope; exact hslope rfl
  have hsl_eq := secantLine_slope_of_ne h hne
  have hsl_ne : (h u - h l) / (u - l) ≠ 0 := hsl_eq ▸ hslope
  have hev := secantLine_eval_left h l u; rw [AffineFun.eval_def, hsl_eq] at hev
  ext
  · rw [hsl_eq, factoredAffineFun_slope]
  · rw [factoredAffineFun_intercept, mul_sub, mul_div_cancel₀ _ hsl_ne]; linarith

end TangentSecantInterface

/-! ### Section 2: Bounding `σ(y) = Real.tanh y` (`main.tex:1414`) -/

section TanhRelaxations

private lemma hasDerivWithinAt_tanh_deriv (s : Set ℝ) (y : ℝ) :
    HasDerivWithinAt Real.tanh (1 - Real.tanh y ^ 2) s y :=
  (hasDerivAt_tanh_one_sub_sq y).hasDerivWithinAt

/-- Convex-regime relaxation of `Real.tanh` on `[l, u] ⊆ (-∞, 0]` (`u ≤ 0`): secant upper bound
and tangent lower bound at an arbitrary `d ∈ [l, u]` (`main.tex:1414`). -/
def tanhRelaxationConvex (l u d : ℝ) (hl : l ≤ d) (hd : d ≤ u) (hu : u ≤ 0) :
    LinearRelaxation Real.tanh l u :=
  LinearRelaxation.ofConvexOn (f' := fun y ↦ 1 - Real.tanh y ^ 2)
    (convexOn_tanh_Iic.subset (fun _ hy ↦ le_trans hy.2 hu) (convex_Icc l u))
    ⟨hl, hd⟩ (hasDerivWithinAt_tanh_deriv (Set.Icc l u) d)

/-- Concave-regime relaxation of `Real.tanh` on `[l, u] ⊆ [0, ∞)` (`0 ≤ l`): tangent upper bound
at an arbitrary `d ∈ [l, u]` and secant lower bound (`main.tex:1414`). -/
def tanhRelaxationConcave (l u d : ℝ) (h0 : 0 ≤ l) (hl : l ≤ d) (hd : d ≤ u) :
    LinearRelaxation Real.tanh l u :=
  LinearRelaxation.ofConcaveOn (f' := fun y ↦ 1 - Real.tanh y ^ 2)
    (concaveOn_tanh_Ici.subset (fun _ hy ↦ le_trans h0 hy.1) (convex_Icc l u))
    ⟨hl, hd⟩ (hasDerivWithinAt_tanh_deriv (Set.Icc l u) d)

private lemma tanh_cross_exists (l u : ℝ) (hl : l ≤ 0) (hu : 0 ≤ u) :
    ∃ R : LinearRelaxation Real.tanh l u,
      ((∃ d ∈ Set.Icc l 0, R.lower = tangentLine Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) d ∧
        R.lower.eval u = Real.tanh u) ∨ R.lower = secantLine Real.tanh l u) ∧
      ((∃ d ∈ Set.Icc 0 u, R.upper = tangentLine Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) d ∧
        R.upper.eval l = Real.tanh l) ∨ R.upper = secantLine Real.tanh l u) :=
  linearRelaxation_of_convex_concave (f := Real.tanh) (f' := fun y ↦ 1 - Real.tanh y ^ 2) hl hu
    (convexOn_tanh_Iic.subset (fun _ hy ↦ hy.2) (convex_Icc l 0))
    (concaveOn_tanh_Ici.subset (fun _ hy ↦ hy.1) (convex_Icc 0 u))
    (continuous_const.sub (Real.continuous_tanh.pow 2)).continuousOn
    (fun y _ ↦ hasDerivWithinAt_tanh_deriv (Set.Icc l u) y)

/-- Crossing-regime relaxation of `Real.tanh` on `[l, u]` with `l ≤ 0 ≤ u`: S-shaped
tangent-or-secant upper and lower bounds (`main.tex:1414`). -/
def tanhRelaxationCross (l u : ℝ) (hl : l ≤ 0) (hu : 0 ≤ u) : LinearRelaxation Real.tanh l u :=
  Classical.choose (tanh_cross_exists l u hl hu)

/-- Characterization of `tanhRelaxationCross`: lower bound is either a tangent at `d₂ ∈ [l, 0]`
passing through `(u, tanh u)` or `secantLine`; upper bound is either a tangent at `d₁ ∈ [0, u]`
passing through `(l, tanh l)` or `secantLine`. -/
theorem tanhRelaxationCross_char (l u : ℝ) (hl : l ≤ 0) (hu : 0 ≤ u) :
    ((∃ d ∈ Set.Icc l 0,
      (tanhRelaxationCross l u hl hu).lower =
        tangentLine Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) d ∧
      (tanhRelaxationCross l u hl hu).lower.eval u = Real.tanh u) ∨
      (tanhRelaxationCross l u hl hu).lower = secantLine Real.tanh l u) ∧
    ((∃ d ∈ Set.Icc 0 u,
      (tanhRelaxationCross l u hl hu).upper =
        tangentLine Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) d ∧
      (tanhRelaxationCross l u hl hu).upper.eval l = Real.tanh l) ∨
      (tanhRelaxationCross l u hl hu).upper = secantLine Real.tanh l u) :=
  Classical.choose_spec (tanh_cross_exists l u hl hu)

/-- Total linear relaxation of `Real.tanh` on any interval `[l, u]` (`l ≤ u`), delegating to
canonical `crownTanhRelaxation` (`main.tex:1414`). -/
def tanhActivationRelaxation (l u : ℝ) (hlu : l ≤ u) : LinearRelaxation Real.tanh l u :=
  crownTanhRelaxation l u hlu

/-- Definitional agreement between `tanhActivationRelaxation` and `crownTanhRelaxation`. -/
theorem tanhActivationRelaxation_def (l u : ℝ) (hlu : l ≤ u) :
    tanhActivationRelaxation l u hlu = crownTanhRelaxation l u hlu := by rfl

end TanhRelaxations

/-! ### Section 3: Derivatives, Inflection Points, and Convexity Regions of `σ'` and `σ''` -/

section TanhDerivativesAndRegions

/-- First derivative `σ'(y) = 1 - tanh²(y)` (`main.tex:1416`). -/
def tanhDeriv (y : ℝ) : ℝ := 1 - Real.tanh y ^ 2
/-- Second derivative `σ''(y) = -2 tanh(y) (1 - tanh²(y))` (`main.tex:1468, 1476`). -/
def tanhSecondDeriv (y : ℝ) : ℝ := -2 * Real.tanh y * (1 - Real.tanh y ^ 2)
/-- Third derivative `σ'''(y) = (-2 + 6 tanh²(y)) (1 - tanh²(y))` (`main.tex:1541`). -/
def tanhThirdDeriv (y : ℝ) : ℝ := (-2 + 6 * Real.tanh y ^ 2) * (1 - Real.tanh y ^ 2)
/-- Fourth derivative `σ''''(y) = 8 tanh(y) (1 - tanh²(y)) (2 - 3 tanh²(y))`. -/
def tanhFourthDeriv (y : ℝ) : ℝ :=
  8 * Real.tanh y * (1 - Real.tanh y ^ 2) * (2 - 3 * Real.tanh y ^ 2)

theorem tanhDeriv_def (y : ℝ) : tanhDeriv y = 1 - Real.tanh y ^ 2 := by rfl
theorem tanhSecondDeriv_def (y : ℝ) :
    tanhSecondDeriv y = -2 * Real.tanh y * (1 - Real.tanh y ^ 2) := by rfl
theorem tanhThirdDeriv_def (y : ℝ) :
    tanhThirdDeriv y = (-2 + 6 * Real.tanh y ^ 2) * (1 - Real.tanh y ^ 2) := by rfl
theorem tanhFourthDeriv_def (y : ℝ) :
    tanhFourthDeriv y = 8 * Real.tanh y * (1 - Real.tanh y ^ 2) * (2 - 3 * Real.tanh y ^ 2) := by
  rfl

/-- Expanded polynomial form of `σ'''(y)` in `tanh y` (`main.tex:1541`). -/
theorem tanhThirdDeriv_eq (y : ℝ) :
    tanhThirdDeriv y = -2 + 8 * Real.tanh y ^ 2 - 6 * Real.tanh y ^ 4 := by
  rw [tanhThirdDeriv_def]; ring

theorem tanhDeriv_eq_deriv_tanh (y : ℝ) : tanhDeriv y = deriv Real.tanh y := (deriv_tanh_eq y).symm
theorem tanhSecondDeriv_eq_iteratedDeriv_two_tanh (y : ℝ) :
    tanhSecondDeriv y = iteratedDeriv 2 Real.tanh y := (iteratedDeriv_two_tanh_eq y).symm

@[simp] theorem tanhDeriv_zero : tanhDeriv 0 = 1 := by simp [tanhDeriv_def]
@[simp] theorem tanhSecondDeriv_zero : tanhSecondDeriv 0 = 0 := by simp [tanhSecondDeriv_def]
@[simp] theorem tanhThirdDeriv_zero : tanhThirdDeriv 0 = -2 := by
  rw [tanhThirdDeriv_def, Real.tanh_zero]; norm_num
@[simp] theorem tanhFourthDeriv_zero : tanhFourthDeriv 0 = 0 := by simp [tanhFourthDeriv_def]
@[simp] theorem tanhDeriv_neg (y : ℝ) : tanhDeriv (-y) = tanhDeriv y := by
  simp [tanhDeriv_def, Real.tanh_neg]
@[simp] theorem tanhSecondDeriv_neg (y : ℝ) : tanhSecondDeriv (-y) = -tanhSecondDeriv y := by
  simp [tanhSecondDeriv_def, Real.tanh_neg]
@[simp] theorem tanhThirdDeriv_neg (y : ℝ) : tanhThirdDeriv (-y) = tanhThirdDeriv y := by
  simp [tanhThirdDeriv_def, Real.tanh_neg]
@[simp] theorem tanhFourthDeriv_neg (y : ℝ) : tanhFourthDeriv (-y) = -tanhFourthDeriv y := by
  simp [tanhFourthDeriv_def, Real.tanh_neg]

theorem tanhDeriv_pos (y : ℝ) : 0 < tanhDeriv y := by
  rw [tanhDeriv_def, Real.one_sub_tanh_sq]; positivity
theorem tanhDeriv_le_one (y : ℝ) : tanhDeriv y ≤ 1 := by
  rw [tanhDeriv_def]; linarith [sq_nonneg (Real.tanh y)]
theorem abs_tanh_lt_one (y : ℝ) : |Real.tanh y| < 1 :=
  abs_lt.mpr (Real.tanh_bijOn.mapsTo (Set.mem_univ y))

theorem tanhSecondDeriv_nonneg_of_nonpos {y : ℝ} (hy : y ≤ 0) : 0 ≤ tanhSecondDeriv y := by
  rw [tanhSecondDeriv_def]
  have hth : Real.tanh y ≤ 0 := by simpa [Real.tanh_zero] using Real.tanh_strictMono.monotone hy
  have h1 : 0 ≤ 1 - Real.tanh y ^ 2 := (tanhDeriv_pos y).le
  nlinarith

theorem tanhSecondDeriv_nonpos_of_nonneg {y : ℝ} (hy : 0 ≤ y) : tanhSecondDeriv y ≤ 0 := by
  have h := tanhSecondDeriv_nonneg_of_nonpos (neg_nonpos.mpr hy)
  rw [tanhSecondDeriv_neg] at h; linarith

theorem tanhDeriv_antitoneOn_Ici : AntitoneOn tanhDeriv (Set.Ici 0) := by
  intro x hx y _ hxy; rw [tanhDeriv_def, tanhDeriv_def]
  have hx0 := Real.tanh_nonneg hx; have htxy := Real.tanh_strictMono.monotone hxy; nlinarith

theorem hasDerivAt_tanhDeriv (y : ℝ) : HasDerivAt tanhDeriv (tanhSecondDeriv y) y :=
  hasDerivAt_deriv_tanh y

theorem hasDerivAt_tanhSecondDeriv (y : ℝ) : HasDerivAt tanhSecondDeriv (tanhThirdDeriv y) y := by
  have h1 : HasDerivAt (fun s ↦ -2 * Real.tanh s) (-2 * (1 - Real.tanh y ^ 2)) y :=
    (hasDerivAt_tanh_one_sub_sq y).const_mul (-2)
  convert h1.mul (hasDerivAt_tanhDeriv y) using 1
  · funext s; simp only [Pi.mul_apply, tanhSecondDeriv_def, tanhDeriv_def]
  · simp only [tanhThirdDeriv_def, tanhSecondDeriv_def, tanhDeriv_def]; ring

theorem hasDerivAt_tanhThirdDeriv (y : ℝ) : HasDerivAt tanhThirdDeriv (tanhFourthDeriv y) y := by
  have h1 : HasDerivAt (fun s ↦ -2 + 6 * Real.tanh s ^ 2)
      (12 * Real.tanh y * (1 - Real.tanh y ^ 2)) y := by
    convert (((hasDerivAt_tanh_one_sub_sq y).pow 2).const_mul 6).const_add (-2) using 1; ring
  convert h1.mul (hasDerivAt_tanhDeriv y) using 1
  · funext s; simp only [Pi.mul_apply, tanhThirdDeriv_def, tanhDeriv_def]
  · simp only [tanhFourthDeriv_def, tanhSecondDeriv_def, tanhDeriv_def]; ring

theorem continuous_tanhDeriv : Continuous tanhDeriv :=
  continuous_const.sub (Real.continuous_tanh.pow 2)

theorem continuous_tanhSecondDeriv : Continuous tanhSecondDeriv :=
  (continuous_const.mul Real.continuous_tanh).mul continuous_tanhDeriv

theorem continuous_tanhThirdDeriv : Continuous tanhThirdDeriv :=
  (continuous_const.add (continuous_const.mul (Real.continuous_tanh.pow 2))).mul
    continuous_tanhDeriv

private lemma hasDerivWithinAt_tanhDeriv (s : Set ℝ) (y : ℝ) :
    HasDerivWithinAt tanhDeriv (tanhSecondDeriv y) s y := (hasDerivAt_tanhDeriv y).hasDerivWithinAt

private lemma hasDerivWithinAt_tanhSecondDeriv (s : Set ℝ) (y : ℝ) :
    HasDerivWithinAt tanhSecondDeriv (tanhThirdDeriv y) s y :=
  (hasDerivAt_tanhSecondDeriv y).hasDerivWithinAt

/-- Positive inflection point `y₂ > 0` of `σ'(y) = 1 - tanh²(y)`, where `tanh y₂ = 1 / √3`
(`main.tex:1468`). -/
def tanhDerivInflectPos : ℝ := Real.artanh (1 / Real.sqrt 3)

/-- Negative inflection point `y₁ = -y₂ < 0` of `σ'(y) = 1 - tanh²(y)` (`main.tex:1468`). -/
def tanhDerivInflectNeg : ℝ := -tanhDerivInflectPos

theorem tanhDerivInflectPos_def : tanhDerivInflectPos = Real.artanh (1 / Real.sqrt 3) := by rfl
theorem tanhDerivInflectNeg_def : tanhDerivInflectNeg = -tanhDerivInflectPos := by rfl

private lemma one_div_sqrt_three_mem_Ioo : (1 / Real.sqrt 3 : ℝ) ∈ Set.Ioo (-1) 1 := by
  have hsq : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
  exact ⟨by linarith, (div_lt_one (by positivity)).mpr hsq⟩

theorem tanhDerivInflectPos_pos : 0 < tanhDerivInflectPos :=
  Real.artanh_pos ⟨by positivity, one_div_sqrt_three_mem_Ioo.2⟩
theorem tanhDerivInflectNeg_neg : tanhDerivInflectNeg < 0 := neg_neg_of_pos tanhDerivInflectPos_pos
theorem tanhDerivInflectNeg_lt_pos : tanhDerivInflectNeg < tanhDerivInflectPos :=
  lt_trans tanhDerivInflectNeg_neg tanhDerivInflectPos_pos

@[simp] theorem tanh_tanhDerivInflectPos : Real.tanh tanhDerivInflectPos = 1 / Real.sqrt 3 :=
  Real.tanh_artanh one_div_sqrt_three_mem_Ioo
@[simp] theorem tanh_tanhDerivInflectNeg : Real.tanh tanhDerivInflectNeg = -(1 / Real.sqrt 3) := by
  rw [tanhDerivInflectNeg_def, Real.tanh_neg, tanh_tanhDerivInflectPos]
theorem tanh_tanhDerivInflectPos_sq : Real.tanh tanhDerivInflectPos ^ 2 = 1 / 3 := by
  rw [tanh_tanhDerivInflectPos, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
theorem tanh_tanhDerivInflectNeg_sq : Real.tanh tanhDerivInflectNeg ^ 2 = 1 / 3 := by
  rw [tanh_tanhDerivInflectNeg, neg_sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
@[simp] theorem tanhThirdDeriv_tanhDerivInflectPos : tanhThirdDeriv tanhDerivInflectPos = 0 := by
  rw [tanhThirdDeriv_def, tanh_tanhDerivInflectPos_sq]; norm_num
@[simp] theorem tanhThirdDeriv_tanhDerivInflectNeg : tanhThirdDeriv tanhDerivInflectNeg = 0 := by
  rw [tanhThirdDeriv_def, tanh_tanhDerivInflectNeg_sq]; norm_num

/-- Global maximum value `σ''(y₁) = 4 / (3 * √3)` (`main.tex:1468, 1541`). -/
theorem tanhSecondDeriv_tanhDerivInflectNeg :
    tanhSecondDeriv tanhDerivInflectNeg = 4 / (3 * Real.sqrt 3) := by
  rw [tanhSecondDeriv_def, tanh_tanhDerivInflectNeg, neg_sq, div_pow, one_pow,
    Real.sq_sqrt (by norm_num)]; ring

/-- Global minimum value `σ''(y₂) = -4 / (3 * √3)` (`main.tex:1468, 1541`). -/
theorem tanhSecondDeriv_tanhDerivInflectPos :
    tanhSecondDeriv tanhDerivInflectPos = -(4 / (3 * Real.sqrt 3)) := by
  rw [tanhSecondDeriv_def, tanh_tanhDerivInflectPos, div_pow, one_pow,
    Real.sq_sqrt (by norm_num)]; ring

theorem tanhSecondDeriv_le_max (y : ℝ) :
    tanhSecondDeriv y ≤ tanhSecondDeriv tanhDerivInflectNeg := by
  rw [tanhSecondDeriv_tanhDerivInflectNeg, tanhSecondDeriv_def]
  set t := Real.tanh y; set r := 1 / Real.sqrt 3
  have hr2 : r ^ 2 = 1 / 3 := by dsimp [r]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hr3 : 4 / (3 * Real.sqrt 3) = 4 / 3 * r := by dsimp [r]; ring
  have h2r : t < 2 * r := by
    have ht1 : t < 1 := (abs_lt.mp (abs_tanh_lt_one y)).2
    have h43 : (1 : ℝ) < 4 * r ^ 2 := by rw [hr2]; norm_num
    have h2r_pos : 0 < 2 * r := by dsimp [r]; positivity
    nlinarith
  have hfac : 2 * (2 * r - t) * (t + r) ^ 2 = 4 * r ^ 3 + 6 * r ^ 2 * t - 2 * t ^ 3 := by ring
  have hr3' : 4 * r ^ 3 = 4 / 3 * r := by rw [pow_succ, hr2]; ring
  have hr2t : 6 * r ^ 2 * t = 2 * t := by rw [hr2]; ring
  have hnonneg : 0 ≤ 2 * (2 * r - t) * (t + r) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h2r.le)) (sq_nonneg _)
  linarith

theorem min_le_tanhSecondDeriv (y : ℝ) :
    tanhSecondDeriv tanhDerivInflectPos ≤ tanhSecondDeriv y := by
  have h := tanhSecondDeriv_le_max (-y)
  rw [tanhSecondDeriv_neg, tanhDerivInflectNeg_def, tanhSecondDeriv_neg] at h; linarith

theorem tanhThirdDeriv_nonneg_of_le_neg {y : ℝ} (hy : y ≤ tanhDerivInflectNeg) :
    0 ≤ tanhThirdDeriv y := by
  rw [tanhThirdDeriv_def]
  have hth : Real.tanh y ≤ Real.tanh tanhDerivInflectNeg := Real.tanh_strictMono.monotone hy
  have hneg : Real.tanh tanhDerivInflectNeg ≤ 0 := by
    rw [tanh_tanhDerivInflectNeg]; exact neg_nonpos.mpr (by positivity)
  have hsq : Real.tanh tanhDerivInflectNeg ^ 2 ≤ Real.tanh y ^ 2 := by nlinarith
  rw [tanh_tanhDerivInflectNeg_sq] at hsq; exact mul_nonneg (by linarith) (tanhDeriv_pos y).le

theorem tanhThirdDeriv_nonneg_of_pos_le {y : ℝ} (hy : tanhDerivInflectPos ≤ y) :
    0 ≤ tanhThirdDeriv y := by
  have h := tanhThirdDeriv_nonneg_of_le_neg (y := -y) (by rw [tanhDerivInflectNeg_def]; linarith)
  simpa [tanhThirdDeriv_neg] using h

theorem tanhThirdDeriv_nonpos_of_mem_Icc {y : ℝ}
    (hy : y ∈ Set.Icc tanhDerivInflectNeg tanhDerivInflectPos) : tanhThirdDeriv y ≤ 0 := by
  rw [tanhThirdDeriv_def]
  have hlo : Real.tanh tanhDerivInflectNeg ≤ Real.tanh y := Real.tanh_strictMono.monotone hy.1
  have hhi : Real.tanh y ≤ Real.tanh tanhDerivInflectPos := Real.tanh_strictMono.monotone hy.2
  rw [tanh_tanhDerivInflectNeg] at hlo; rw [tanh_tanhDerivInflectPos] at hhi
  have hsq : Real.tanh y ^ 2 ≤ 1 / 3 := by
    have hr : (1 / Real.sqrt 3 : ℝ) ^ 2 = 1 / 3 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    nlinarith
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (tanhDeriv_pos y).le

/-- `σ'(y) = 1 - tanh²(y)` is convex on `(-∞, y₁]` (`\mathcal{R}_1`, `main.tex:1468`). -/
theorem convexOn_tanhDeriv_Iic : ConvexOn ℝ (Set.Iic tanhDerivInflectNeg) tanhDeriv :=
  convexOn_of_deriv2_nonneg (convex_Iic _) continuous_tanhDeriv.continuousOn
    continuous_tanhSecondDeriv.continuousOn hasDerivAt_tanhDeriv hasDerivAt_tanhSecondDeriv
    fun _ hx ↦ tanhThirdDeriv_nonneg_of_le_neg hx

/-- `σ'(y) = 1 - tanh²(y)` is concave on `[y₁, y₂]` (`\mathcal{R}_2`, `main.tex:1468`). -/
theorem concaveOn_tanhDeriv_Icc :
    ConcaveOn ℝ (Set.Icc tanhDerivInflectNeg tanhDerivInflectPos) tanhDeriv :=
  concaveOn_of_deriv2_nonpos (convex_Icc _ _) continuous_tanhDeriv.continuousOn
    continuous_tanhSecondDeriv.continuousOn hasDerivAt_tanhDeriv hasDerivAt_tanhSecondDeriv
    fun _ hx ↦ tanhThirdDeriv_nonpos_of_mem_Icc hx

/-- `σ'(y) = 1 - tanh²(y)` is convex on `[y₂, ∞)` (`\mathcal{R}_3`, `main.tex:1468`). -/
theorem convexOn_tanhDeriv_Ici : ConvexOn ℝ (Set.Ici tanhDerivInflectPos) tanhDeriv :=
  convexOn_of_deriv2_nonneg (convex_Ici _) continuous_tanhDeriv.continuousOn
    continuous_tanhSecondDeriv.continuousOn hasDerivAt_tanhDeriv hasDerivAt_tanhSecondDeriv
    fun _ hx ↦ tanhThirdDeriv_nonneg_of_pos_le hx

theorem tanhSecondDeriv_monotoneOn_Iic :
    MonotoneOn tanhSecondDeriv (Set.Iic tanhDerivInflectNeg) := by
  refine (monotoneOn_of_deriv_nonneg (convex_Iic _) continuous_tanhSecondDeriv.continuousOn
    (fun x _ ↦ (hasDerivAt_tanhSecondDeriv x).differentiableAt.differentiableWithinAt)
    fun y hy ↦ ?_).mono (by rfl)
  rw [(hasDerivAt_tanhSecondDeriv y).deriv]
  exact tanhThirdDeriv_nonneg_of_le_neg (interior_subset hy)

theorem tanhSecondDeriv_monotoneOn_Ici :
    MonotoneOn tanhSecondDeriv (Set.Ici tanhDerivInflectPos) := by
  refine (monotoneOn_of_deriv_nonneg (convex_Ici _) continuous_tanhSecondDeriv.continuousOn
    (fun x _ ↦ (hasDerivAt_tanhSecondDeriv x).differentiableAt.differentiableWithinAt)
    fun y hy ↦ ?_).mono (by rfl)
  rw [(hasDerivAt_tanhSecondDeriv y).deriv]
  exact tanhThirdDeriv_nonneg_of_pos_le (interior_subset hy)

/-- Positive nonzero inflection point `z₃ > 0` of `σ''`, where `tanh z₃ = √(2/3)`
(`main.tex:1541`). -/
def tanhSecondDerivInflectPos : ℝ := Real.artanh (Real.sqrt (2 / 3))

/-- Negative inflection point `z₁ = -z₃ < 0` of `σ''` (`main.tex:1541`). -/
def tanhSecondDerivInflectNeg : ℝ := -tanhSecondDerivInflectPos

theorem tanhSecondDerivInflectPos_def :
    tanhSecondDerivInflectPos = Real.artanh (Real.sqrt (2 / 3)) := by rfl
theorem tanhSecondDerivInflectNeg_def :
    tanhSecondDerivInflectNeg = -tanhSecondDerivInflectPos := by rfl

private lemma sqrt_two_thirds_mem_Ioo : Real.sqrt (2 / 3 : ℝ) ∈ Set.Ioo (-1) 1 := by
  have hpos : 0 < Real.sqrt (2 / 3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hlt1 : Real.sqrt (2 / 3 : ℝ) < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨by linarith, hlt1⟩

theorem tanhSecondDerivInflectPos_pos : 0 < tanhSecondDerivInflectPos :=
  Real.artanh_pos ⟨Real.sqrt_pos.mpr (by norm_num), sqrt_two_thirds_mem_Ioo.2⟩
theorem tanhSecondDerivInflectNeg_neg : tanhSecondDerivInflectNeg < 0 :=
  neg_neg_of_pos tanhSecondDerivInflectPos_pos

theorem tanhDerivInflectPos_lt_tanhSecondDerivInflectPos :
    tanhDerivInflectPos < tanhSecondDerivInflectPos := by
  rw [tanhDerivInflectPos_def, tanhSecondDerivInflectPos_def]
  refine Real.artanh_lt_artanh (by linarith [one_div_sqrt_three_mem_Ioo.1])
    sqrt_two_thirds_mem_Ioo.2 ?_
  rw [show (1 / Real.sqrt 3 : ℝ) = Real.sqrt (1 / 3) from by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem tanhSecondDerivInflectNeg_lt_tanhDerivInflectNeg :
    tanhSecondDerivInflectNeg < tanhDerivInflectNeg :=
  neg_lt_neg tanhDerivInflectPos_lt_tanhSecondDerivInflectPos

@[simp] theorem tanh_tanhSecondDerivInflectPos :
    Real.tanh tanhSecondDerivInflectPos = Real.sqrt (2 / 3) :=
  Real.tanh_artanh sqrt_two_thirds_mem_Ioo
@[simp] theorem tanh_tanhSecondDerivInflectNeg :
    Real.tanh tanhSecondDerivInflectNeg = -Real.sqrt (2 / 3) := by
  rw [tanhSecondDerivInflectNeg_def, Real.tanh_neg, tanh_tanhSecondDerivInflectPos]
theorem tanh_tanhSecondDerivInflectPos_sq :
    Real.tanh tanhSecondDerivInflectPos ^ 2 = 2 / 3 := by
  rw [tanh_tanhSecondDerivInflectPos, Real.sq_sqrt (by norm_num)]
theorem tanh_tanhSecondDerivInflectNeg_sq :
    Real.tanh tanhSecondDerivInflectNeg ^ 2 = 2 / 3 := by
  rw [tanh_tanhSecondDerivInflectNeg, neg_sq, Real.sq_sqrt (by norm_num)]

private lemma tanhFourthDeriv_nonneg_of_le_neg {y : ℝ} (hy : y ≤ tanhSecondDerivInflectNeg) :
    0 ≤ tanhFourthDeriv y := by
  rw [tanhFourthDeriv_def]
  have hth : Real.tanh y ≤ Real.tanh tanhSecondDerivInflectNeg := Real.tanh_strictMono.monotone hy
  have hneg : Real.tanh tanhSecondDerivInflectNeg ≤ 0 := by
    rw [tanh_tanhSecondDerivInflectNeg]; linarith [Real.sqrt_nonneg (2 / 3 : ℝ)]
  have hsq : 2 / 3 ≤ Real.tanh y ^ 2 := by rw [← tanh_tanhSecondDerivInflectNeg_sq]; nlinarith
  rw [mul_right_comm]
  exact mul_nonneg (by nlinarith) (tanhDeriv_pos y).le

private lemma tanhFourthDeriv_nonpos_of_mem_Icc_neg {y : ℝ}
    (hy : y ∈ Set.Icc tanhSecondDerivInflectNeg 0) : tanhFourthDeriv y ≤ 0 := by
  rw [tanhFourthDeriv_def]
  have hlo : Real.tanh tanhSecondDerivInflectNeg ≤ Real.tanh y := Real.tanh_strictMono.monotone hy.1
  have hhi : Real.tanh y ≤ 0 := by
    simpa [Real.tanh_zero] using Real.tanh_strictMono.monotone hy.2
  rw [tanh_tanhSecondDerivInflectNeg] at hlo
  have hsq : Real.tanh y ^ 2 ≤ 2 / 3 := by
    have h2 : (-Real.sqrt (2 / 3 : ℝ)) ^ 2 = 2 / 3 := by rw [neg_sq, Real.sq_sqrt (by norm_num)]
    nlinarith
  rw [mul_right_comm]
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (tanhDeriv_pos y).le

private lemma tanhFourthDeriv_nonneg_of_mem_Icc_pos {y : ℝ}
    (hy : y ∈ Set.Icc 0 tanhSecondDerivInflectPos) : 0 ≤ tanhFourthDeriv y := by
  have h := tanhFourthDeriv_nonpos_of_mem_Icc_neg (y := -y)
    ⟨by rw [tanhSecondDerivInflectNeg_def]; linarith [hy.2], by linarith [hy.1]⟩
  rw [tanhFourthDeriv_neg] at h; linarith

private lemma tanhFourthDeriv_nonpos_of_pos_le {y : ℝ} (hy : tanhSecondDerivInflectPos ≤ y) :
    tanhFourthDeriv y ≤ 0 := by
  have h := tanhFourthDeriv_nonneg_of_le_neg (y := -y)
    (by rw [tanhSecondDerivInflectNeg_def]; linarith)
  rw [tanhFourthDeriv_neg] at h; linarith

/-- `σ''(y)` is convex on `(-∞, z₁]` (`\mathcal{R}_1`, `main.tex:1541`). -/
theorem convexOn_tanhSecondDeriv_Iic :
    ConvexOn ℝ (Set.Iic tanhSecondDerivInflectNeg) tanhSecondDeriv :=
  convexOn_of_deriv2_nonneg (convex_Iic tanhSecondDerivInflectNeg)
    continuous_tanhSecondDeriv.continuousOn continuous_tanhThirdDeriv.continuousOn
    hasDerivAt_tanhSecondDeriv hasDerivAt_tanhThirdDeriv
    fun _ hx ↦ tanhFourthDeriv_nonneg_of_le_neg hx

/-- `σ''(y)` is concave on `[z₁, 0]` (`\mathcal{R}_2`, `main.tex:1541`). -/
theorem concaveOn_tanhSecondDeriv_Icc_neg :
    ConcaveOn ℝ (Set.Icc tanhSecondDerivInflectNeg 0) tanhSecondDeriv :=
  concaveOn_of_deriv2_nonpos (convex_Icc tanhSecondDerivInflectNeg 0)
    continuous_tanhSecondDeriv.continuousOn continuous_tanhThirdDeriv.continuousOn
    hasDerivAt_tanhSecondDeriv hasDerivAt_tanhThirdDeriv
    fun _ hx ↦ tanhFourthDeriv_nonpos_of_mem_Icc_neg hx

/-- `σ''(y)` is convex on `[0, z₃]` (`\mathcal{R}_3`, `main.tex:1541`). -/
theorem convexOn_tanhSecondDeriv_Icc_pos :
    ConvexOn ℝ (Set.Icc 0 tanhSecondDerivInflectPos) tanhSecondDeriv :=
  convexOn_of_deriv2_nonneg (convex_Icc 0 tanhSecondDerivInflectPos)
    continuous_tanhSecondDeriv.continuousOn continuous_tanhThirdDeriv.continuousOn
    hasDerivAt_tanhSecondDeriv hasDerivAt_tanhThirdDeriv
    fun _ hx ↦ tanhFourthDeriv_nonneg_of_mem_Icc_pos hx

/-- `σ''(y)` is concave on `[z₃, ∞)` (`\mathcal{R}_4`, `main.tex:1541`). -/
theorem concaveOn_tanhSecondDeriv_Ici :
    ConcaveOn ℝ (Set.Ici tanhSecondDerivInflectPos) tanhSecondDeriv :=
  concaveOn_of_deriv2_nonpos (convex_Ici tanhSecondDerivInflectPos)
    continuous_tanhSecondDeriv.continuousOn continuous_tanhThirdDeriv.continuousOn
    hasDerivAt_tanhSecondDeriv hasDerivAt_tanhThirdDeriv
    fun _ hx ↦ tanhFourthDeriv_nonpos_of_pos_le hx

end TanhDerivativesAndRegions

/-! ### Section 4: Relaxing `σ'(y) = 1 - tanh²(y)` (Table 2, `main.tex:1416-1475`) -/

section TanhDerivRelaxations

/-- Table 2 `(R₁, R₁)`: relaxation of `tanhDeriv` on `[l, u] ⊆ (-∞, y₁]`. -/
def tanhDerivRelaxationR1R1 (l u d : ℝ) (hl : l ≤ d) (hd : d ≤ u)
    (hu : u ≤ tanhDerivInflectNeg) : LinearRelaxation tanhDeriv l u :=
  LinearRelaxation.ofConvexOn (f' := tanhSecondDeriv)
    (convexOn_tanhDeriv_Iic.subset (fun _ hy ↦ le_trans hy.2 hu) (convex_Icc l u))
    ⟨hl, hd⟩ (hasDerivWithinAt_tanhDeriv (Set.Icc l u) d)

/-- Table 2 `(R₃, R₃)`: relaxation of `tanhDeriv` on `[l, u] ⊆ [y₂, ∞)`. -/
def tanhDerivRelaxationR3R3 (l u d : ℝ) (h2 : tanhDerivInflectPos ≤ l) (hl : l ≤ d)
    (hd : d ≤ u) : LinearRelaxation tanhDeriv l u :=
  LinearRelaxation.ofConvexOn (f' := tanhSecondDeriv)
    (convexOn_tanhDeriv_Ici.subset (fun _ hy ↦ le_trans h2 hy.1) (convex_Icc l u))
    ⟨hl, hd⟩ (hasDerivWithinAt_tanhDeriv (Set.Icc l u) d)

/-- Table 2 `(R₂, R₂)`: relaxation of `tanhDeriv` on `[l, u] ⊆ [y₁, y₂]`. -/
def tanhDerivRelaxationR2R2 (l u d : ℝ) (h1 : tanhDerivInflectNeg ≤ l) (hl : l ≤ d)
    (hd : d ≤ u) (hu : u ≤ tanhDerivInflectPos) : LinearRelaxation tanhDeriv l u :=
  LinearRelaxation.ofConcaveOn (f' := tanhSecondDeriv)
    (concaveOn_tanhDeriv_Icc.subset
      (fun _ hy ↦ ⟨le_trans h1 hy.1, le_trans hy.2 hu⟩) (convex_Icc l u))
    ⟨hl, hd⟩ (hasDerivWithinAt_tanhDeriv (Set.Icc l u) d)

private lemma tanhDeriv_r1r2_exists (l u : ℝ) (hl : l ≤ tanhDerivInflectNeg)
    (h1u : tanhDerivInflectNeg ≤ u) (hu : u ≤ tanhDerivInflectPos) :
    ∃ R : LinearRelaxation tanhDeriv l u,
      ((∃ d ∈ Set.Icc l tanhDerivInflectNeg,
        R.lower = tangentLine tanhDeriv tanhSecondDeriv d ∧ R.lower.eval u = tanhDeriv u) ∨
        R.lower = secantLine tanhDeriv l u) ∧
      ((∃ d ∈ Set.Icc tanhDerivInflectNeg u,
        R.upper = tangentLine tanhDeriv tanhSecondDeriv d ∧ R.upper.eval l = tanhDeriv l) ∨
        R.upper = secantLine tanhDeriv l u) :=
  linearRelaxation_of_convex_concave (f := tanhDeriv) (f' := tanhSecondDeriv) hl h1u
    (convexOn_tanhDeriv_Iic.subset (fun _ hy ↦ hy.2) (convex_Icc l tanhDerivInflectNeg))
    (concaveOn_tanhDeriv_Icc.subset
      (fun _ hy ↦ ⟨hy.1, le_trans hy.2 hu⟩) (convex_Icc tanhDerivInflectNeg u))
    continuous_tanhSecondDeriv.continuousOn
    (fun y _ ↦ hasDerivWithinAt_tanhDeriv (Set.Icc l u) y)

/-- Table 2 `(R₁, R₂)`: relaxation of `tanhDeriv` on `[l, u]` with `l ≤ y₁ ≤ u ≤ y₂`. -/
def tanhDerivRelaxationR1R2 (l u : ℝ) (hl : l ≤ tanhDerivInflectNeg)
    (h1u : tanhDerivInflectNeg ≤ u) (hu : u ≤ tanhDerivInflectPos) :
    LinearRelaxation tanhDeriv l u :=
  Classical.choose (tanhDeriv_r1r2_exists l u hl h1u hu)

/-- Table 2 `(R₂, R₃)`: relaxation of `tanhDeriv` on `[l, u]` with `y₁ ≤ l ≤ y₂ ≤ u`,
obtained by even reflection across `0` from `tanhDerivRelaxationR1R2`. -/
def tanhDerivRelaxationR2R3 (l u : ℝ) (h1 : tanhDerivInflectNeg ≤ l)
    (hl2 : l ≤ tanhDerivInflectPos) (hu : tanhDerivInflectPos ≤ u) :
    LinearRelaxation tanhDeriv l u := by
  have hR := (tanhDerivRelaxationR1R2 (-u) (-l)
    (by rw [tanhDerivInflectNeg_def]; linarith)
    (by rw [tanhDerivInflectNeg_def]; linarith)
    (by rw [← neg_neg tanhDerivInflectPos, ← tanhDerivInflectNeg_def]; linarith)).reflectEven
    (fun y _ ↦ tanhDeriv_neg y)
  simpa only [neg_neg] using hR

private lemma tanhDeriv_upper_ray_exists (l : ℝ) (hl : l ≤ tanhDerivInflectNeg) :
    ∃ U : AffineFun, (∀ y ∈ Set.Ici l, tanhDeriv y ≤ U.eval y) ∧ U.eval l = tanhDeriv l := by
  obtain ⟨U, hU_bound, hU_char⟩ := linearRelaxation_of_convex_concave_upper
    (f := tanhDeriv) (f' := tanhSecondDeriv) (l := l) (m := tanhDerivInflectNeg) (u := 0)
    hl tanhDerivInflectNeg_neg.le
    (convexOn_tanhDeriv_Iic.subset (fun _ hy ↦ hy.2) (convex_Icc l tanhDerivInflectNeg))
    (concaveOn_tanhDeriv_Icc.subset
      (fun _ hy ↦ ⟨hy.1, le_trans hy.2 tanhDerivInflectPos_pos.le⟩)
      (convex_Icc tanhDerivInflectNeg 0))
    continuous_tanhSecondDeriv.continuousOn
    (fun y _ ↦ hasDerivWithinAt_tanhDeriv (Set.Icc l 0) y)
  have hUl : U.eval l = tanhDeriv l := by
    rcases hU_char with ⟨_, _, rfl, h⟩ | rfl
    · exact h
    · exact secantLine_eval_left tanhDeriv l 0
  have hslope : 0 ≤ U.slope := by
    rcases hU_char with ⟨d, hd, rfl, _⟩ | rfl
    · rw [tangentLine_slope]; exact tanhSecondDeriv_nonneg_of_nonpos hd.2
    · have hl0 : l < 0 := lt_of_le_of_lt hl tanhDerivInflectNeg_neg
      rw [secantLine_slope_of_ne tanhDeriv hl0.ne']
      exact div_nonneg (sub_nonneg.mpr (by simpa using tanhDeriv_le_one l)) (sub_pos.mpr hl0).le
  refine ⟨U, fun y hy ↦ ?_, hUl⟩
  rcases le_total y 0 with hy0 | h0y
  · exact hU_bound y ⟨hy, hy0⟩
  · have hU0 : 1 ≤ U.eval 0 := by
      simpa using hU_bound 0 ⟨le_trans hl tanhDerivInflectNeg_neg.le, le_rfl⟩
    have hUy : U.eval 0 ≤ U.eval y := by rw [AffineFun.eval_def, AffineFun.eval_def]; nlinarith
    exact le_trans (tanhDeriv_le_one y) (le_trans hU0 hUy)

private def tanhDerivUpperRay (l : ℝ) (hl : l ≤ tanhDerivInflectNeg) : AffineFun :=
  Classical.choose (tanhDeriv_upper_ray_exists l hl)

private lemma le_tanhDerivUpperRay {l : ℝ} (hl : l ≤ tanhDerivInflectNeg) {y : ℝ} (hy : l ≤ y) :
    tanhDeriv y ≤ (tanhDerivUpperRay l hl).eval y :=
  (Classical.choose_spec (tanhDeriv_upper_ray_exists l hl)).1 y hy

private lemma tanhDerivUpperRay_eval_left {l : ℝ} (hl : l ≤ tanhDerivInflectNeg) :
    (tanhDerivUpperRay l hl).eval l = tanhDeriv l :=
  (Classical.choose_spec (tanhDeriv_upper_ray_exists l hl)).2

private lemma tanhDeriv_lower_glue {l u : ℝ} (hl : l ≤ tanhDerivInflectNeg)
    (hu : tanhDerivInflectPos ≤ u) {L : AffineFun}
    (hleft : ∀ y ∈ Set.Icc l tanhDerivInflectNeg, L.eval y ≤ tanhDeriv y)
    (hslope : 0 ≤ L.slope) (hLu : L.eval u ≤ tanhDeriv u) :
    ∀ y ∈ Set.Icc l u, L.eval y ≤ tanhDeriv y := by
  have hright : ∀ y ∈ Set.Icc tanhDerivInflectPos u, L.eval y ≤ tanhDeriv y := fun y hy ↦ by
    have hLy : L.eval y ≤ L.eval u := by
      rw [AffineFun.eval_def, AffineFun.eval_def]; nlinarith [hy.2]
    have hfu := tanhDeriv_antitoneOn_Ici (le_trans tanhDerivInflectPos_pos.le hy.1)
      (le_trans tanhDerivInflectPos_pos.le hu) hy.2
    exact le_trans (le_trans hLy hLu) hfu
  have hmid := affine_le_of_concaveOn_endpoints concaveOn_tanhDeriv_Icc
    (hleft _ ⟨hl, le_rfl⟩) (hright _ ⟨le_rfl, hu⟩)
  intro y hy
  rcases le_total y tanhDerivInflectNeg with hy1 | h1y
  · exact hleft y ⟨hy.1, hy1⟩
  · rcases le_total y tanhDerivInflectPos with hy2 | h2y
    · exact hmid y ⟨h1y, hy2⟩
    · exact hright y ⟨h2y, hy.2⟩

private lemma tanhDeriv_lower_r1r3_left_exists (l u : ℝ) (hl : l ≤ tanhDerivInflectNeg)
    (hu : tanhDerivInflectPos ≤ u) (hlu : u ≤ -l) :
    ∃ L : AffineFun, ∀ y ∈ Set.Icc l u, L.eval y ≤ tanhDeriv y := by
  have hlt_lu : l < u := lt_of_lt_of_le (lt_of_le_of_lt hl tanhDerivInflectNeg_lt_pos) hu
  let g : ℝ → ℝ := fun d ↦ (tangentLine tanhDeriv tanhSecondDeriv d).eval u - tanhDeriv u
  have hg_cont : ContinuousOn g (Set.Icc l tanhDerivInflectNeg) := by
    rw [show g = fun d ↦ tanhDeriv d + tanhSecondDeriv d * (u - d) - tanhDeriv u from
      funext fun d ↦ by dsimp only [g]; rw [tangentLine_eval]]
    exact ((continuous_tanhDeriv.add (continuous_tanhSecondDeriv.mul
      (continuous_const.sub continuous_id))).sub continuous_const).continuousOn
  have hgy1 : 0 ≤ g tanhDerivInflectNeg := by
    have htan := le_tangentLine_of_concaveOn concaveOn_tanhDeriv_Icc
      ⟨le_rfl, tanhDerivInflectNeg_lt_pos.le⟩ (hasDerivWithinAt_tanhDeriv _ _)
      tanhDerivInflectPos ⟨tanhDerivInflectNeg_lt_pos.le, le_rfl⟩
    have hslope := tanhSecondDeriv_nonneg_of_nonpos tanhDerivInflectNeg_neg.le
    have hmon : (tangentLine tanhDeriv tanhSecondDeriv tanhDerivInflectNeg).eval
        tanhDerivInflectPos ≤
        (tangentLine tanhDeriv tanhSecondDeriv tanhDerivInflectNeg).eval u := by
      rw [tangentLine_eval, tangentLine_eval]; nlinarith
    have hu_le := tanhDeriv_antitoneOn_Ici tanhDerivInflectPos_pos.le
      (le_trans tanhDerivInflectPos_pos.le hu) hu
    dsimp only [g]; linarith
  by_cases hgl : g l ≤ 0
  · obtain ⟨d, hd_mem, hgd⟩ := intermediate_value_Icc hl hg_cont ⟨hgl, hgy1⟩
    refine ⟨tangentLine tanhDeriv tanhSecondDeriv d, tanhDeriv_lower_glue hl hu (fun y hy ↦
      tangentLine_le_of_convexOn convexOn_tanhDeriv_Iic hd_mem.2
        (hasDerivWithinAt_tanhDeriv _ _) y hy.2) ?_ (le_of_eq (sub_eq_zero.mp hgd))⟩
    rw [tangentLine_slope]
    exact tanhSecondDeriv_nonneg_of_nonpos (le_trans hd_mem.2 tanhDerivInflectNeg_neg.le)
  · have hgl_pos : 0 < g l := lt_of_not_ge hgl
    have hfl_le_fu : tanhDeriv l ≤ tanhDeriv u := by
      simpa [tanhDeriv_neg] using tanhDeriv_antitoneOn_Ici (le_trans tanhDerivInflectPos_pos.le hu)
        (le_trans (le_trans tanhDerivInflectPos_pos.le hu) hlu) hlu
    let L := secantLine tanhDeriv l u
    have hslope_nonneg : 0 ≤ L.slope := by
      rw [secantLine_slope_of_ne _ hlt_lu.ne']
      exact div_nonneg (sub_nonneg.mpr hfl_le_fu) (sub_pos.mpr hlt_lu).le
    have hslope_lt : L.slope < tanhSecondDeriv l := by
      rw [secantLine_slope_of_ne _ hlt_lu.ne', div_lt_iff₀ (sub_pos.mpr hlt_lu)]
      dsimp only [g] at hgl_pos; rw [tangentLine_eval] at hgl_pos; linarith
    refine ⟨L, tanhDeriv_lower_glue hl hu (fun y hy ↦ ?_) hslope_nonneg
      (le_of_eq (secantLine_eval_right tanhDeriv l u))⟩
    have htan := tangentLine_le_of_convexOn convexOn_tanhDeriv_Iic hl
      (hasDerivWithinAt_tanhDeriv _ _) y hy.2
    rw [tangentLine_eval] at htan; rw [secantLine_eval_eq_left_add _ hlt_lu.ne' y]
    have hmul := mul_le_mul_of_nonneg_right
      ((secantLine_slope_of_ne _ hlt_lu.ne') ▸ hslope_lt.le) (sub_nonneg.mpr hy.1)
    linarith

private def tanhDerivLowerR1R3Left (l u : ℝ) (hl : l ≤ tanhDerivInflectNeg)
    (hu : tanhDerivInflectPos ≤ u) (hlu : u ≤ -l) : AffineFun :=
  Classical.choose (tanhDeriv_lower_r1r3_left_exists l u hl hu hlu)

private lemma tanhDerivLowerR1R3Left_le {l u : ℝ} (hl : l ≤ tanhDerivInflectNeg)
    (hu : tanhDerivInflectPos ≤ u) (hlu : u ≤ -l) {y : ℝ} (hy : y ∈ Set.Icc l u) :
    (tanhDerivLowerR1R3Left l u hl hu hlu).eval y ≤ tanhDeriv y :=
  Classical.choose_spec (tanhDeriv_lower_r1r3_left_exists l u hl hu hlu) y hy

/-- Table 2 `(R₁, R₃)`: relaxation of `tanhDeriv` on `[l, u]` spanning `l ≤ y₁ < y₂ ≤ u` with
upper-bound convex combination weight `α ∈ [0, 1]` (repaired via `AffineFun.convexComb`). -/
def tanhDerivRelaxationR1R3 (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (l u : ℝ)
    (hl : l ≤ tanhDerivInflectNeg) (hu : tanhDerivInflectPos ≤ u) :
    LinearRelaxation tanhDeriv l u where
  lower :=
    if hsym : u ≤ -l then tanhDerivLowerR1R3Left l u hl hu hsym
    else (tanhDerivLowerR1R3Left (-u) (-l) (by rw [tanhDerivInflectNeg_def]; linarith)
      (by rw [tanhDerivInflectNeg_def] at hl; linarith) (by linarith)).negInput
  upper := AffineFun.convexComb (1 - α) (tanhDerivUpperRay l hl)
    (tanhDerivUpperRay (-u) (by rw [tanhDerivInflectNeg_def]; linarith)).negInput
  lower_le y hy := by
    split_ifs with hsym
    · exact tanhDerivLowerR1R3Left_le hl hu hsym hy
    · rw [AffineFun.eval_negInput, ← tanhDeriv_neg y]
      exact tanhDerivLowerR1R3Left_le _ _ _ ⟨by linarith [hy.2], by linarith [hy.1]⟩
  le_upper y hy := by
    refine le_convexComb_of_le (s := Set.Icc l u) (sub_nonneg.mpr hα1) (by linarith)
      (fun z (hz : z ∈ Set.Icc l u) ↦ le_tanhDerivUpperRay hl hz.1) ?_ y hy
    intro z hz; rw [AffineFun.eval_negInput, ← tanhDeriv_neg z]
    exact le_tanhDerivUpperRay (by rw [tanhDerivInflectNeg_def]; linarith) (by linarith [hz.2])

/-- Total Table 2 linear relaxation of `tanhDeriv` on `[l, u]` (`l ≤ u`) across all 6 cases. -/
def tanhDerivRelaxationFun (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (l u : ℝ) (hlu : l ≤ u) :
    LinearRelaxation tanhDeriv l u :=
  if hu1 : u ≤ tanhDerivInflectNeg then
    tanhDerivRelaxationR1R1 l u ((l + u) / 2) (by linarith) (by linarith) hu1
  else if hl2 : tanhDerivInflectPos ≤ l then
    tanhDerivRelaxationR3R3 l u ((l + u) / 2) hl2 (by linarith) (by linarith)
  else if hl1 : tanhDerivInflectNeg ≤ l then
    if hu2 : u ≤ tanhDerivInflectPos then
      tanhDerivRelaxationR2R2 l u ((l + u) / 2) hl1 (by linarith) (by linarith) hu2
    else tanhDerivRelaxationR2R3 l u hl1 (not_le.mp hl2).le (not_le.mp hu2).le
  else if hu2 : u ≤ tanhDerivInflectPos then
    tanhDerivRelaxationR1R2 l u (not_le.mp hl1).le (not_le.mp hu1).le hu2
  else tanhDerivRelaxationR1R3 α hα0 hα1 l u (not_le.mp hl1).le (not_le.mp hu2).le

/-- Total Table 2 linear relaxation of `deriv Real.tanh` on `[l, u]` (`l ≤ u`), transported via
`deriv_tanh_eq`. -/
def tanhDerivRelaxation (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (l u : ℝ) (hlu : l ≤ u) :
    LinearRelaxation (deriv Real.tanh) l u :=
  transport_relaxation tanhDeriv_eq_deriv_tanh (tanhDerivRelaxationFun α hα0 hα1 l u hlu)

theorem tanhDerivRelaxation_of_le_neg (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {l u : ℝ}
    (hlu : l ≤ u) (hu : u ≤ tanhDerivInflectNeg) :
    (tanhDerivRelaxation α hα0 hα1 l u hlu).lower =
        tangentLine tanhDeriv tanhSecondDeriv ((l + u) / 2) ∧
      (tanhDerivRelaxation α hα0 hα1 l u hlu).upper = secantLine tanhDeriv l u := by
  simp only [tanhDerivRelaxation, transport_relaxation, tanhDerivRelaxationFun, hu, ↓reduceDIte,
    tanhDerivRelaxationR1R1]
  exact ⟨LinearRelaxation.ofConvexOn_lower _ _ _, LinearRelaxation.ofConvexOn_upper _ _ _⟩

theorem tanhDerivRelaxation_of_pos_le (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {l u : ℝ}
    (hlu : l ≤ u) (hl : tanhDerivInflectPos ≤ l) :
    (tanhDerivRelaxation α hα0 hα1 l u hlu).lower =
        tangentLine tanhDeriv tanhSecondDeriv ((l + u) / 2) ∧
      (tanhDerivRelaxation α hα0 hα1 l u hlu).upper = secantLine tanhDeriv l u := by
  have hu : ¬ u ≤ tanhDerivInflectNeg := by linarith [tanhDerivInflectNeg_lt_pos]
  simp only [tanhDerivRelaxation, transport_relaxation, tanhDerivRelaxationFun, hu, ↓reduceDIte,
    hl, tanhDerivRelaxationR3R3]
  exact ⟨LinearRelaxation.ofConvexOn_lower _ _ _, LinearRelaxation.ofConvexOn_upper _ _ _⟩

end TanhDerivRelaxations

/-! ### Section 5: Relaxing `σ''(y) = -2 tanh(y) (1 - tanh²(y))` (Table 3, `main.tex:1476-1546`) -/

section TanhSecondDerivRelaxations

/-- Table 3 `(R₁, R₁)`: relaxation of `tanhSecondDeriv` on `[l, u] ⊆ (-∞, z₁]`. -/
def tanhSecondDerivRelaxationR1R1 (l u d : ℝ) (hl : l ≤ d) (hd : d ≤ u)
    (hu : u ≤ tanhSecondDerivInflectNeg) : LinearRelaxation tanhSecondDeriv l u :=
  LinearRelaxation.ofConvexOn (f' := tanhThirdDeriv)
    (convexOn_tanhSecondDeriv_Iic.subset (fun _ hy ↦ le_trans hy.2 hu) (convex_Icc l u))
    ⟨hl, hd⟩ (hasDerivWithinAt_tanhSecondDeriv (Set.Icc l u) d)

/-- Table 3 `(R₂, R₂)`: relaxation of `tanhSecondDeriv` on `[l, u] ⊆ [z₁, 0]`. -/
def tanhSecondDerivRelaxationR2R2 (l u d : ℝ) (h1 : tanhSecondDerivInflectNeg ≤ l)
    (hl : l ≤ d) (hd : d ≤ u) (hu : u ≤ 0) : LinearRelaxation tanhSecondDeriv l u :=
  LinearRelaxation.ofConcaveOn (f' := tanhThirdDeriv)
    (concaveOn_tanhSecondDeriv_Icc_neg.subset
      (fun _ hy ↦ ⟨le_trans h1 hy.1, le_trans hy.2 hu⟩) (convex_Icc l u))
    ⟨hl, hd⟩ (hasDerivWithinAt_tanhSecondDeriv (Set.Icc l u) d)

/-- Table 3 `(R₃, R₃)`: relaxation of `tanhSecondDeriv` on `[l, u] ⊆ [0, z₃]`. -/
def tanhSecondDerivRelaxationR3R3 (l u d : ℝ) (h0 : 0 ≤ l) (hl : l ≤ d) (hd : d ≤ u)
    (hu : u ≤ tanhSecondDerivInflectPos) : LinearRelaxation tanhSecondDeriv l u :=
  LinearRelaxation.ofConvexOn (f' := tanhThirdDeriv)
    (convexOn_tanhSecondDeriv_Icc_pos.subset
      (fun _ hy ↦ ⟨le_trans h0 hy.1, le_trans hy.2 hu⟩) (convex_Icc l u))
    ⟨hl, hd⟩ (hasDerivWithinAt_tanhSecondDeriv (Set.Icc l u) d)

/-- Table 3 `(R₄, R₄)`: relaxation of `tanhSecondDeriv` on `[l, u] ⊆ [z₃, ∞)`. -/
def tanhSecondDerivRelaxationR4R4 (l u d : ℝ) (h3 : tanhSecondDerivInflectPos ≤ l)
    (hl : l ≤ d) (hd : d ≤ u) : LinearRelaxation tanhSecondDeriv l u :=
  LinearRelaxation.ofConcaveOn (f' := tanhThirdDeriv)
    (concaveOn_tanhSecondDeriv_Ici.subset (fun _ hy ↦ le_trans h3 hy.1) (convex_Icc l u))
    ⟨hl, hd⟩ (hasDerivWithinAt_tanhSecondDeriv (Set.Icc l u) d)

private lemma tanhSecondDeriv_r1r2_exists (l u : ℝ) (hl : l ≤ tanhSecondDerivInflectNeg)
    (h1u : tanhSecondDerivInflectNeg ≤ u) (hu : u ≤ 0) :
    ∃ R : LinearRelaxation tanhSecondDeriv l u,
      ((∃ d ∈ Set.Icc l tanhSecondDerivInflectNeg,
        R.lower = tangentLine tanhSecondDeriv tanhThirdDeriv d ∧
        R.lower.eval u = tanhSecondDeriv u) ∨ R.lower = secantLine tanhSecondDeriv l u) ∧
      ((∃ d ∈ Set.Icc tanhSecondDerivInflectNeg u,
        R.upper = tangentLine tanhSecondDeriv tanhThirdDeriv d ∧
        R.upper.eval l = tanhSecondDeriv l) ∨ R.upper = secantLine tanhSecondDeriv l u) :=
  linearRelaxation_of_convex_concave (f := tanhSecondDeriv) (f' := tanhThirdDeriv) hl h1u
    (convexOn_tanhSecondDeriv_Iic.subset (fun _ hy ↦ hy.2)
      (convex_Icc l tanhSecondDerivInflectNeg))
    (concaveOn_tanhSecondDeriv_Icc_neg.subset
      (fun _ hy ↦ ⟨hy.1, le_trans hy.2 hu⟩) (convex_Icc tanhSecondDerivInflectNeg u))
    continuous_tanhThirdDeriv.continuousOn
    (fun y _ ↦ hasDerivWithinAt_tanhSecondDeriv (Set.Icc l u) y)

/-- Table 3 `(R₁, R₂)`: relaxation of `tanhSecondDeriv` on `[l, u]` with `l ≤ z₁ ≤ u ≤ 0`. -/
def tanhSecondDerivRelaxationR1R2 (l u : ℝ) (hl : l ≤ tanhSecondDerivInflectNeg)
    (h1u : tanhSecondDerivInflectNeg ≤ u) (hu : u ≤ 0) : LinearRelaxation tanhSecondDeriv l u :=
  Classical.choose (tanhSecondDeriv_r1r2_exists l u hl h1u hu)

private lemma tanhSecondDeriv_r2r3_exists (l u : ℝ) (h1 : tanhSecondDerivInflectNeg ≤ l)
    (hl0 : l ≤ 0) (h0u : 0 ≤ u) (hu : u ≤ tanhSecondDerivInflectPos) :
    ∃ R : LinearRelaxation tanhSecondDeriv l u,
      ((∃ d ∈ Set.Icc 0 u,
        R.lower = tangentLine tanhSecondDeriv tanhThirdDeriv d ∧
        R.lower.eval l = tanhSecondDeriv l) ∨ R.lower = secantLine tanhSecondDeriv l u) ∧
      ((∃ d ∈ Set.Icc l 0,
        R.upper = tangentLine tanhSecondDeriv tanhThirdDeriv d ∧
        R.upper.eval u = tanhSecondDeriv u) ∨ R.upper = secantLine tanhSecondDeriv l u) :=
  linearRelaxation_of_concave_convex (f := tanhSecondDeriv) (f' := tanhThirdDeriv) hl0 h0u
    (concaveOn_tanhSecondDeriv_Icc_neg.subset
      (fun _ hy ↦ ⟨le_trans h1 hy.1, hy.2⟩) (convex_Icc l 0))
    (convexOn_tanhSecondDeriv_Icc_pos.subset
      (fun _ hy ↦ ⟨hy.1, le_trans hy.2 hu⟩) (convex_Icc 0 u))
    continuous_tanhThirdDeriv.continuousOn
    (fun y _ ↦ hasDerivWithinAt_tanhSecondDeriv (Set.Icc l u) y)

/-- Table 3 `(R₂, R₃)`: relaxation of `tanhSecondDeriv` on `[l, u]` with `z₁ ≤ l ≤ 0 ≤ u ≤ z₃`. -/
def tanhSecondDerivRelaxationR2R3 (l u : ℝ) (h1 : tanhSecondDerivInflectNeg ≤ l) (hl0 : l ≤ 0)
    (h0u : 0 ≤ u) (hu : u ≤ tanhSecondDerivInflectPos) : LinearRelaxation tanhSecondDeriv l u :=
  Classical.choose (tanhSecondDeriv_r2r3_exists l u h1 hl0 h0u hu)

/-- Table 3 `(R₃, R₄)`: relaxation of `tanhSecondDeriv` on `[l, u]` with `0 ≤ l ≤ z₃ ≤ u`,
obtained by odd reflection across `0` from `tanhSecondDerivRelaxationR1R2`. -/
def tanhSecondDerivRelaxationR3R4 (l u : ℝ) (h0 : 0 ≤ l)
    (hl3 : l ≤ tanhSecondDerivInflectPos) (hu : tanhSecondDerivInflectPos ≤ u) :
    LinearRelaxation tanhSecondDeriv l u := by
  have hR := (tanhSecondDerivRelaxationR1R2 (-u) (-l)
    (by rw [tanhSecondDerivInflectNeg_def]; linarith)
    (by rw [tanhSecondDerivInflectNeg_def]; linarith) (by linarith)).reflectOdd
    (fun y _ ↦ tanhSecondDeriv_neg y)
  simpa only [neg_neg] using hR

private lemma tanh_lt_self_of_pos {u : ℝ} (hu : 0 < u) : Real.tanh u < u := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun x ↦ 1 - Real.tanh x ^ 2)
    hu Real.continuous_tanh.continuousOn (fun x _ ↦ hasDerivAt_tanh_one_sub_sq x)
  have hc_pos : 0 < Real.tanh c := by simpa [Real.tanh_zero] using Real.tanh_strictMono hc.1
  have hlt1 : 1 - Real.tanh c ^ 2 < 1 := by nlinarith
  rw [Real.tanh_zero, sub_zero, sub_zero] at hslope
  rw [hslope] at hlt1; exact (div_lt_one hu).mp hlt1

private lemma neg_two_mul_lt_tanhSecondDeriv_of_pos {u : ℝ} (hu : 0 < u) :
    -2 * u < tanhSecondDeriv u := by
  rw [tanhSecondDeriv_def]
  have hth_pos : 0 < Real.tanh u := by simpa [Real.tanh_zero] using Real.tanh_strictMono hu
  have hth_lt : Real.tanh u < u := tanh_lt_self_of_pos hu
  have h1 : 1 - Real.tanh u ^ 2 < 1 := by nlinarith
  nlinarith

private lemma tanhSecondDeriv_lt_neg_two_mul_of_neg {l : ℝ} (hl : l < 0) :
    tanhSecondDeriv l < -2 * l := by
  have h := neg_two_mul_lt_tanhSecondDeriv_of_pos (neg_pos.mpr hl)
  rw [tanhSecondDeriv_neg] at h; linarith

private lemma tanhSecondDeriv_upper_ray_exists (l : ℝ) (hl : l ≤ tanhSecondDerivInflectNeg) :
    ∃ U : AffineFun, ∀ y ∈ Set.Ici l, tanhSecondDeriv y ≤ U.eval y := by
  have hm := tanhSecondDerivInflectNeg_lt_tanhDerivInflectNeg.le
  obtain ⟨U, hU_bound, hU_char⟩ := linearRelaxation_of_convex_concave_upper
    (f := tanhSecondDeriv) (f' := tanhThirdDeriv)
    (l := l) (m := tanhSecondDerivInflectNeg) (u := tanhDerivInflectNeg) hl hm
    (convexOn_tanhSecondDeriv_Iic.subset (fun _ hy ↦ hy.2)
      (convex_Icc l tanhSecondDerivInflectNeg))
    (concaveOn_tanhSecondDeriv_Icc_neg.subset
      (fun _ hy ↦ ⟨hy.1, le_trans hy.2 tanhDerivInflectNeg_neg.le⟩)
      (convex_Icc tanhSecondDerivInflectNeg tanhDerivInflectNeg))
    continuous_tanhThirdDeriv.continuousOn
    (fun y _ ↦ hasDerivWithinAt_tanhSecondDeriv (Set.Icc l tanhDerivInflectNeg) y)
  have hslope : 0 ≤ U.slope := by
    rcases hU_char with ⟨d, hd, rfl, _⟩ | rfl
    · rw [tangentLine_slope]; exact tanhThirdDeriv_nonneg_of_le_neg hd.2
    · have hlt := lt_of_le_of_lt hl tanhSecondDerivInflectNeg_lt_tanhDerivInflectNeg
      rw [secantLine_slope_of_ne _ hlt.ne']
      exact div_nonneg (sub_nonneg.mpr (tanhSecondDeriv_monotoneOn_Iic
        (le_trans hl hm) le_rfl hlt.le)) (sub_pos.mpr hlt).le
  refine ⟨U, fun y hy ↦ ?_⟩
  rcases le_total y tanhDerivInflectNeg with hy1 | h1y
  · exact hU_bound y ⟨hy, hy1⟩
  · have hUy1 := hU_bound _ ⟨le_trans hl hm, le_rfl⟩
    have hUmon : U.eval tanhDerivInflectNeg ≤ U.eval y := by
      rw [AffineFun.eval_def, AffineFun.eval_def]; nlinarith
    exact le_trans (tanhSecondDeriv_le_max y) (le_trans hUy1 hUmon)

private def tanhSecondDerivUpperRay (l : ℝ) (hl : l ≤ tanhSecondDerivInflectNeg) : AffineFun :=
  Classical.choose (tanhSecondDeriv_upper_ray_exists l hl)

private lemma le_tanhSecondDerivUpperRay {l : ℝ} (hl : l ≤ tanhSecondDerivInflectNeg)
    {y : ℝ} (hy : l ≤ y) : tanhSecondDeriv y ≤ (tanhSecondDerivUpperRay l hl).eval y :=
  Classical.choose_spec (tanhSecondDeriv_upper_ray_exists l hl) y hy

private lemma tanhSecondDeriv_upper_left_mid_exists (u : ℝ) (h0 : 0 ≤ u)
    (hu : u ≤ tanhSecondDerivInflectPos) :
    ∃ U : AffineFun, ∀ y ∈ Set.Iic u, tanhSecondDeriv y ≤ U.eval y := by
  obtain ⟨U, hU_bound, hU_char⟩ := linearRelaxation_of_concave_convex_upper
    (f := tanhSecondDeriv) (f' := tanhThirdDeriv)
    (l := tanhDerivInflectNeg) (m := 0) (u := u) tanhDerivInflectNeg_neg.le h0
    (concaveOn_tanhSecondDeriv_Icc_neg.subset
      (fun _ hy ↦ ⟨le_trans tanhSecondDerivInflectNeg_lt_tanhDerivInflectNeg.le hy.1, hy.2⟩)
      (convex_Icc tanhDerivInflectNeg 0))
    (convexOn_tanhSecondDeriv_Icc_pos.subset
      (fun _ hy ↦ ⟨hy.1, le_trans hy.2 hu⟩) (convex_Icc 0 u))
    continuous_tanhThirdDeriv.continuousOn
    (fun y _ ↦ hasDerivWithinAt_tanhSecondDeriv (Set.Icc tanhDerivInflectNeg u) y)
  have hslope : U.slope ≤ 0 := by
    rcases hU_char with ⟨d, hd, rfl, _⟩ | rfl
    · rw [tangentLine_slope]
      exact tanhThirdDeriv_nonpos_of_mem_Icc ⟨hd.1, le_trans hd.2 tanhDerivInflectPos_pos.le⟩
    · have hlt := lt_of_lt_of_le tanhDerivInflectNeg_neg h0
      rw [secantLine_slope_of_ne _ hlt.ne']
      have hu_nonpos := tanhSecondDeriv_nonpos_of_nonneg h0
      have hy1_pos : 0 < tanhSecondDeriv tanhDerivInflectNeg := by
        rw [tanhSecondDeriv_tanhDerivInflectNeg]; positivity
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hlt).le
  refine ⟨U, fun y hy ↦ ?_⟩
  rcases le_total y tanhDerivInflectNeg with hy1 | h1y
  · have hUy1 := hU_bound _ ⟨le_rfl, le_trans tanhDerivInflectNeg_neg.le h0⟩
    have hUmon : U.eval tanhDerivInflectNeg ≤ U.eval y := by
      rw [AffineFun.eval_def, AffineFun.eval_def]; nlinarith
    exact le_trans (tanhSecondDeriv_le_max y) (le_trans hUy1 hUmon)
  · exact hU_bound y ⟨h1y, hy⟩

private def tanhSecondDerivUpperLeftMid (u : ℝ) (h0 : 0 ≤ u)
    (hu : u ≤ tanhSecondDerivInflectPos) : AffineFun :=
  Classical.choose (tanhSecondDeriv_upper_left_mid_exists u h0 hu)

private lemma le_tanhSecondDerivUpperLeftMid {u : ℝ} (h0 : 0 ≤ u)
    (hu : u ≤ tanhSecondDerivInflectPos) {y : ℝ} (hy : y ≤ u) :
    tanhSecondDeriv y ≤ (tanhSecondDerivUpperLeftMid u h0 hu).eval y :=
  Classical.choose_spec (tanhSecondDeriv_upper_left_mid_exists u h0 hu) y hy

private lemma tanhSecondDeriv_upper_left_far_exists (u : ℝ)
    (hu : tanhSecondDerivInflectPos ≤ u) :
    ∃ U : AffineFun,
      (∀ y ∈ Set.Iic u, tanhSecondDeriv y ≤ U.eval y) ∧ U.eval u = tanhSecondDeriv u := by
  have hu_pos := lt_of_lt_of_le tanhSecondDerivInflectPos_pos hu
  have hy2u := le_trans tanhDerivInflectPos_lt_tanhSecondDerivInflectPos.le hu
  let h : ℝ → ℝ := fun d ↦
    (tangentLine tanhSecondDeriv tanhThirdDeriv d).eval u - tanhSecondDeriv u
  have hh_cont : ContinuousOn h (Set.Icc tanhDerivInflectNeg 0) := by
    rw [show h = fun d ↦ tanhSecondDeriv d + tanhThirdDeriv d * (u - d) - tanhSecondDeriv u from
      funext fun d ↦ by dsimp only [h]; rw [tangentLine_eval]]
    exact ((continuous_tanhSecondDeriv.add (continuous_tanhThirdDeriv.mul
      (continuous_const.sub continuous_id))).sub continuous_const).continuousOn
  have hh_hi : h 0 ≤ 0 := by
    dsimp only [h]; rw [tangentLine_eval, tanhSecondDeriv_zero, tanhThirdDeriv_zero]
    linarith [neg_two_mul_lt_tanhSecondDeriv_of_pos hu_pos]
  have hh_lo : 0 ≤ h tanhDerivInflectNeg := by
    dsimp only [h]; rw [tangentLine_eval, tanhThirdDeriv_tanhDerivInflectNeg]
    linarith [tanhSecondDeriv_le_max u]
  obtain ⟨d, hd_mem, hhd⟩ :=
    intermediate_value_Icc' tanhDerivInflectNeg_neg.le hh_cont ⟨hh_hi, hh_lo⟩
  let U := tangentLine tanhSecondDeriv tanhThirdDeriv d
  have hUu : U.eval u = tanhSecondDeriv u := sub_eq_zero.mp hhd
  have hslope : U.slope ≤ 0 := by
    rw [tangentLine_slope]
    exact tanhThirdDeriv_nonpos_of_mem_Icc ⟨hd_mem.1, le_trans hd_mem.2 tanhDerivInflectPos_pos.le⟩
  have hconc_Icc : ∀ y ∈ Set.Icc tanhDerivInflectNeg 0, tanhSecondDeriv y ≤ U.eval y := fun y hy ↦
    le_tangentLine_of_concaveOn concaveOn_tanhSecondDeriv_Icc_neg
      ⟨le_trans tanhSecondDerivInflectNeg_lt_tanhDerivInflectNeg.le hd_mem.1, hd_mem.2⟩
      (hasDerivWithinAt_tanhSecondDeriv _ _) y
      ⟨le_trans tanhSecondDerivInflectNeg_lt_tanhDerivInflectNeg.le hy.1, hy.2⟩
  have hinc_tail :
      ∀ y ∈ Set.Icc tanhDerivInflectPos u, tanhSecondDeriv y ≤ U.eval y := fun y hy ↦ by
    have hfu := tanhSecondDeriv_monotoneOn_Ici hy.1 hy2u hy.2
    have hUy : U.eval u ≤ U.eval y := by
      rw [AffineFun.eval_def, AffineFun.eval_def]; nlinarith [hy.2]
    rw [← hUu] at hfu; exact le_trans hfu hUy
  have hconv_mid := le_affine_of_convexOn_endpoints
    (convexOn_tanhSecondDeriv_Icc_pos.subset
      (fun _ hy ↦ ⟨hy.1, le_trans hy.2 tanhDerivInflectPos_lt_tanhSecondDerivInflectPos.le⟩)
      (convex_Icc 0 tanhDerivInflectPos))
    (hconc_Icc 0 ⟨tanhDerivInflectNeg_neg.le, le_rfl⟩)
    (hinc_tail tanhDerivInflectPos ⟨le_rfl, hy2u⟩)
  refine ⟨U, fun y hy ↦ ?_, hUu⟩
  rcases le_total y tanhDerivInflectNeg with hy1 | h1y
  · have hUy1 := hconc_Icc tanhDerivInflectNeg ⟨le_rfl, tanhDerivInflectNeg_neg.le⟩
    have hUmon : U.eval tanhDerivInflectNeg ≤ U.eval y := by
      rw [AffineFun.eval_def, AffineFun.eval_def]; nlinarith
    exact le_trans (tanhSecondDeriv_le_max y) (le_trans hUy1 hUmon)
  · rcases le_total y 0 with hy0 | h0y
    · exact hconc_Icc y ⟨h1y, hy0⟩
    · rcases le_total y tanhDerivInflectPos with hy2 | h2y
      · exact hconv_mid y ⟨h0y, hy2⟩
      · exact hinc_tail y ⟨h2y, hy⟩

private def tanhSecondDerivUpperLeftFar (u : ℝ) (hu : tanhSecondDerivInflectPos ≤ u) :
    AffineFun := Classical.choose (tanhSecondDeriv_upper_left_far_exists u hu)

private lemma le_tanhSecondDerivUpperLeftFar {u : ℝ} (hu : tanhSecondDerivInflectPos ≤ u)
    {y : ℝ} (hy : y ≤ u) : tanhSecondDeriv y ≤ (tanhSecondDerivUpperLeftFar u hu).eval y :=
  (Classical.choose_spec (tanhSecondDeriv_upper_left_far_exists u hu)).1 y hy

private lemma tanhSecondDerivUpperLeftFar_eval_right {u : ℝ}
    (hu : tanhSecondDerivInflectPos ≤ u) :
    (tanhSecondDerivUpperLeftFar u hu).eval u = tanhSecondDeriv u :=
  (Classical.choose_spec (tanhSecondDeriv_upper_left_far_exists u hu)).2

private lemma tanhSecondDeriv_r1r3_lower_glue {l u : ℝ} (hl : l ≤ tanhSecondDerivInflectNeg)
    (h0 : 0 ≤ u) {L : AffineFun} (hLl : L.eval l = tanhSecondDeriv l) (hslope : L.slope ≤ 0)
    (hright : ∀ y ∈ Set.Icc 0 u, L.eval y ≤ tanhSecondDeriv y) :
    ∀ y ∈ Set.Icc l u, L.eval y ≤ tanhSecondDeriv y := by
  have hm := tanhSecondDerivInflectNeg_lt_tanhDerivInflectNeg.le
  have hleft : ∀ y ∈ Set.Icc l tanhDerivInflectNeg, L.eval y ≤ tanhSecondDeriv y := fun y hy ↦ by
    have hLy : L.eval y ≤ L.eval l := by
      rw [AffineFun.eval_def, AffineFun.eval_def]; nlinarith [hy.1]
    have hfl := tanhSecondDeriv_monotoneOn_Iic (le_trans hl hm) hy.2 hy.1
    rw [hLl] at hLy; exact le_trans hLy hfl
  have hmid := affine_le_of_concaveOn_endpoints
    (concaveOn_tanhSecondDeriv_Icc_neg.subset
      (fun _ hy ↦ ⟨le_trans hm hy.1, hy.2⟩) (convex_Icc tanhDerivInflectNeg 0))
    (hleft _ ⟨le_trans hl hm, le_rfl⟩) (hright 0 ⟨le_rfl, h0⟩)
  intro y hy
  rcases le_total y tanhDerivInflectNeg with hy1 | h1y
  · exact hleft y ⟨hy.1, hy1⟩
  · rcases le_total y 0 with hy0 | h0y
    · exact hmid y ⟨h1y, hy0⟩
    · exact hright y ⟨h0y, hy.2⟩

private lemma tanhSecondDeriv_lower_r1r3_exists (l u : ℝ) (hl : l ≤ tanhSecondDerivInflectNeg)
    (h0 : 0 ≤ u) (hu : u ≤ tanhSecondDerivInflectPos) :
    ∃ L : AffineFun, ∀ y ∈ Set.Icc l u, L.eval y ≤ tanhSecondDeriv y := by
  have hl_neg := lt_of_le_of_lt hl tanhSecondDerivInflectNeg_neg
  have hlu := lt_of_lt_of_le hl_neg h0
  have hu_nonpos := tanhSecondDeriv_nonpos_of_nonneg h0
  let g : ℝ → ℝ := fun d ↦
    (tangentLine tanhSecondDeriv tanhThirdDeriv d).eval l - tanhSecondDeriv l
  have hg_cont : ContinuousOn g (Set.Icc 0 u) := by
    rw [show g = fun d ↦ tanhSecondDeriv d + tanhThirdDeriv d * (l - d) - tanhSecondDeriv l from
      funext fun d ↦ by dsimp only [g]; rw [tangentLine_eval]]
    exact ((continuous_tanhSecondDeriv.add (continuous_tanhThirdDeriv.mul
      (continuous_const.sub continuous_id))).sub continuous_const).continuousOn
  have hg0 : 0 ≤ g 0 := by
    dsimp only [g]; rw [tangentLine_eval, tanhSecondDeriv_zero, tanhThirdDeriv_zero]
    linarith [tanhSecondDeriv_lt_neg_two_mul_of_neg hl_neg]
  by_cases hgu : g u ≤ 0
  · obtain ⟨d, hd_mem, hgd⟩ := intermediate_value_Icc' h0 hg_cont ⟨hgu, hg0⟩
    let L := tangentLine tanhSecondDeriv tanhThirdDeriv d
    have hLl : L.eval l = tanhSecondDeriv l := sub_eq_zero.mp hgd
    have hslope : L.slope ≤ 0 := by
      have hld := lt_of_lt_of_le hl_neg hd_mem.1
      have hLd := tangentLine_eval_self tanhSecondDeriv tanhThirdDeriv d
      have hd_nonpos := tanhSecondDeriv_nonpos_of_nonneg hd_mem.1
      have hl_pos : 0 < tanhSecondDeriv l := by
        rw [tanhSecondDeriv_def]
        have hth := Real.tanh_neg_iff.mpr hl_neg
        have h1 : 0 < 1 - Real.tanh l ^ 2 := tanhDeriv_pos l
        nlinarith
      have hdiff : L.eval d - L.eval l = L.slope * (d - l) := by
        rw [AffineFun.eval_def, AffineFun.eval_def]; ring
      nlinarith
    exact ⟨L, tanhSecondDeriv_r1r3_lower_glue hl h0 hLl hslope fun y hy ↦
      tangentLine_le_of_convexOn convexOn_tanhSecondDeriv_Icc_pos
        ⟨hd_mem.1, le_trans hd_mem.2 hu⟩ (hasDerivWithinAt_tanhSecondDeriv _ _) y
        ⟨hy.1, le_trans hy.2 hu⟩⟩
  · have hgu_pos : 0 < g u := lt_of_not_ge hgu
    let L := secantLine tanhSecondDeriv l u
    have hslope_neg : L.slope ≤ 0 := by
      have hl_pos : 0 ≤ tanhSecondDeriv l := tanhSecondDeriv_nonneg_of_nonpos hl_neg.le
      rw [secantLine_slope_of_ne _ hlu.ne']
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hlu).le
    have hslope_gt : tanhThirdDeriv u < L.slope := by
      rw [secantLine_slope_of_ne _ hlu.ne', lt_div_iff₀ (sub_pos.mpr hlu)]
      dsimp only [g] at hgu_pos; rw [tangentLine_eval] at hgu_pos; linarith
    refine ⟨L, tanhSecondDeriv_r1r3_lower_glue hl h0 (secantLine_eval_left _ _ _) hslope_neg
      fun y hy ↦ ?_⟩
    have htan := tangentLine_le_of_convexOn convexOn_tanhSecondDeriv_Icc_pos ⟨h0, hu⟩
      (hasDerivWithinAt_tanhSecondDeriv _ _) y ⟨hy.1, le_trans hy.2 hu⟩
    rw [tangentLine_eval] at htan; rw [secantLine_eval_eq_right_add _ hlu.ne' y]
    have hmul := mul_le_mul_of_nonpos_right
      ((secantLine_slope_of_ne _ hlu.ne') ▸ hslope_gt.le) (sub_nonpos.mpr hy.2)
    linarith

private def tanhSecondDerivLowerR1R3 (l u : ℝ) (hl : l ≤ tanhSecondDerivInflectNeg)
    (h0 : 0 ≤ u) (hu : u ≤ tanhSecondDerivInflectPos) : AffineFun :=
  Classical.choose (tanhSecondDeriv_lower_r1r3_exists l u hl h0 hu)

private lemma tanhSecondDerivLowerR1R3_le {l u : ℝ} (hl : l ≤ tanhSecondDerivInflectNeg)
    (h0 : 0 ≤ u) (hu : u ≤ tanhSecondDerivInflectPos) {y : ℝ} (hy : y ∈ Set.Icc l u) :
    (tanhSecondDerivLowerR1R3 l u hl h0 hu).eval y ≤ tanhSecondDeriv y :=
  Classical.choose_spec (tanhSecondDeriv_lower_r1r3_exists l u hl h0 hu) y hy

/-- Table 3 `(R₁, R₃)`: relaxation of `tanhSecondDeriv` on `[l, u]` with `l ≤ z₁` and
`0 ≤ u ≤ z₃`, parameterized by upper-bound convex weight `α ∈ [0, 1]`. -/
def tanhSecondDerivRelaxationR1R3 (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (l u : ℝ)
    (hl : l ≤ tanhSecondDerivInflectNeg) (h0 : 0 ≤ u)
    (hu : u ≤ tanhSecondDerivInflectPos) : LinearRelaxation tanhSecondDeriv l u where
  lower := tanhSecondDerivLowerR1R3 l u hl h0 hu
  upper := AffineFun.convexComb (1 - α)
    (tanhSecondDerivUpperRay l hl) (tanhSecondDerivUpperLeftMid u h0 hu)
  lower_le _ hy := tanhSecondDerivLowerR1R3_le hl h0 hu hy
  le_upper y hy := le_convexComb_of_le (s := Set.Icc l u) (sub_nonneg.mpr hα1) (by linarith)
    (fun _ (hz : _ ∈ Set.Icc l u) ↦ le_tanhSecondDerivUpperRay hl hz.1)
    (fun _ (hz : _ ∈ Set.Icc l u) ↦ le_tanhSecondDerivUpperLeftMid h0 hu hz.2) y hy

/-- Table 3 `(R₂, R₄)`: relaxation of `tanhSecondDeriv` on `[l, u]` with `z₁ ≤ l ≤ 0` and
`z₃ ≤ u`, obtained by odd reflection across `0` from `tanhSecondDerivRelaxationR1R3`. -/
def tanhSecondDerivRelaxationR2R4 (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (l u : ℝ)
    (h1 : tanhSecondDerivInflectNeg ≤ l) (hl0 : l ≤ 0)
    (hu : tanhSecondDerivInflectPos ≤ u) : LinearRelaxation tanhSecondDeriv l u := by
  have hR := (tanhSecondDerivRelaxationR1R3 α hα0 hα1 (-u) (-l)
    (by rw [tanhSecondDerivInflectNeg_def]; linarith) (by linarith)
    (by rw [tanhSecondDerivInflectNeg_def] at h1; linarith)).reflectOdd
    (fun y _ ↦ tanhSecondDeriv_neg y)
  simpa only [neg_neg] using hR

private def tanhSecondDerivUpperR1R4 (αU : ℝ) (l u : ℝ)
    (hl : l ≤ tanhSecondDerivInflectNeg) (hu : tanhSecondDerivInflectPos ≤ u) : AffineFun :=
  AffineFun.convexComb (1 - αU)
    (tanhSecondDerivUpperRay l hl) (tanhSecondDerivUpperLeftFar u hu)

private lemma le_tanhSecondDerivUpperR1R4 {αU l u : ℝ} (hU0 : 0 ≤ αU) (hU1 : αU ≤ 1)
    (hl : l ≤ tanhSecondDerivInflectNeg) (hu : tanhSecondDerivInflectPos ≤ u)
    {y : ℝ} (hy : y ∈ Set.Icc l u) :
    tanhSecondDeriv y ≤ (tanhSecondDerivUpperR1R4 αU l u hl hu).eval y :=
  le_convexComb_of_le (s := Set.Icc l u) (sub_nonneg.mpr hU1) (by linarith)
    (fun _ (hz : _ ∈ Set.Icc l u) ↦ le_tanhSecondDerivUpperRay hl hz.1)
    (fun _ (hz : _ ∈ Set.Icc l u) ↦ le_tanhSecondDerivUpperLeftFar hu hz.2) y hy

/-- Table 3 `(R₁, R₄)`: relaxation of `tanhSecondDeriv` on `[l, u]` spanning `l ≤ z₁` and
`z₃ ≤ u`, parameterized by convex combination weights `αU, αL ∈ [0, 1]`. -/
def tanhSecondDerivRelaxationR1R4 (αU : ℝ) (hU0 : 0 ≤ αU) (hU1 : αU ≤ 1)
    (αL : ℝ) (hL0 : 0 ≤ αL) (hL1 : αL ≤ 1) (l u : ℝ)
    (hl : l ≤ tanhSecondDerivInflectNeg) (hu : tanhSecondDerivInflectPos ≤ u) :
    LinearRelaxation tanhSecondDeriv l u where
  lower :=
    (tanhSecondDerivUpperR1R4 αL (-u) (-l)
      (by rw [tanhSecondDerivInflectNeg_def]; linarith)
      (by rw [tanhSecondDerivInflectNeg_def] at hl; linarith)).negBoth
  upper := tanhSecondDerivUpperR1R4 αU l u hl hu
  lower_le y hy := by
    rw [AffineFun.eval_negBoth]
    have hU := le_tanhSecondDerivUpperR1R4 (l := -u) (u := -l) hL0 hL1
      (by rw [tanhSecondDerivInflectNeg_def]; linarith)
      (by rw [tanhSecondDerivInflectNeg_def] at hl; linarith)
      (y := -y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [tanhSecondDeriv_neg] at hU; linarith
  le_upper _ hy := le_tanhSecondDerivUpperR1R4 hU0 hU1 hl hu hy

/-- Total Table 3 linear relaxation of `tanhSecondDeriv` on `[l, u]` (`l ≤ u`) across all
10 region pairs. -/
def tanhSecondDerivRelaxationFun (αU : ℝ) (hU0 : 0 ≤ αU) (hU1 : αU ≤ 1)
    (αL : ℝ) (hL0 : 0 ≤ αL) (hL1 : αL ≤ 1) (l u : ℝ) (hlu : l ≤ u) :
    LinearRelaxation tanhSecondDeriv l u :=
  if hu1 : u ≤ tanhSecondDerivInflectNeg then
    tanhSecondDerivRelaxationR1R1 l u ((l + u) / 2) (by linarith) (by linarith) hu1
  else if hl3 : tanhSecondDerivInflectPos ≤ l then
    tanhSecondDerivRelaxationR4R4 l u ((l + u) / 2) hl3 (by linarith) (by linarith)
  else if hl1 : tanhSecondDerivInflectNeg ≤ l then
    if hu0 : u ≤ 0 then
      tanhSecondDerivRelaxationR2R2 l u ((l + u) / 2) hl1 (by linarith) (by linarith) hu0
    else if hl0 : 0 ≤ l then
      if hu3 : u ≤ tanhSecondDerivInflectPos then
        tanhSecondDerivRelaxationR3R3 l u ((l + u) / 2) hl0 (by linarith) (by linarith) hu3
      else tanhSecondDerivRelaxationR3R4 l u hl0 (not_le.mp hl3).le (not_le.mp hu3).le
    else if hu3 : u ≤ tanhSecondDerivInflectPos then
      tanhSecondDerivRelaxationR2R3 l u hl1 (not_le.mp hl0).le (not_le.mp hu0).le hu3
    else tanhSecondDerivRelaxationR2R4 αL hL0 hL1 l u hl1 (not_le.mp hl0).le (not_le.mp hu3).le
  else if hu0 : u ≤ 0 then
    tanhSecondDerivRelaxationR1R2 l u (not_le.mp hl1).le (not_le.mp hu1).le hu0
  else if hu3 : u ≤ tanhSecondDerivInflectPos then
    tanhSecondDerivRelaxationR1R3 αU hU0 hU1 l u (not_le.mp hl1).le (not_le.mp hu0).le hu3
  else tanhSecondDerivRelaxationR1R4 αU hU0 hU1 αL hL0 hL1 l u (not_le.mp hl1).le (not_le.mp hu3).le

/-- Total Table 3 linear relaxation of `iteratedDeriv 2 Real.tanh` on `[l, u]` (`l ≤ u`),
transported via `iteratedDeriv_two_tanh_eq`. -/
def tanhSecondDerivRelaxation (αU : ℝ) (hU0 : 0 ≤ αU) (hU1 : αU ≤ 1)
    (αL : ℝ) (hL0 : 0 ≤ αL) (hL1 : αL ≤ 1) (l u : ℝ) (hlu : l ≤ u) :
    LinearRelaxation (iteratedDeriv 2 Real.tanh) l u :=
  transport_relaxation tanhSecondDeriv_eq_iteratedDeriv_two_tanh
    (tanhSecondDerivRelaxationFun αU hU0 hU1 αL hL0 hL1 l u hlu)

theorem tanhSecondDerivRelaxation_of_le_neg (αU αL : ℝ) (hU0 : 0 ≤ αU) (hU1 : αU ≤ 1)
    (hL0 : 0 ≤ αL) (hL1 : αL ≤ 1) {l u : ℝ} (hlu : l ≤ u)
    (hu : u ≤ tanhSecondDerivInflectNeg) :
    (tanhSecondDerivRelaxation αU hU0 hU1 αL hL0 hL1 l u hlu).lower =
        tangentLine tanhSecondDeriv tanhThirdDeriv ((l + u) / 2) ∧
      (tanhSecondDerivRelaxation αU hU0 hU1 αL hL0 hL1 l u hlu).upper =
        secantLine tanhSecondDeriv l u := by
  simp only [tanhSecondDerivRelaxation, transport_relaxation, tanhSecondDerivRelaxationFun, hu,
    ↓reduceDIte, tanhSecondDerivRelaxationR1R1]
  exact ⟨LinearRelaxation.ofConvexOn_lower _ _ _, LinearRelaxation.ofConvexOn_upper _ _ _⟩

theorem tanhSecondDerivRelaxation_of_pos_le (αU αL : ℝ) (hU0 : 0 ≤ αU) (hU1 : αU ≤ 1)
    (hL0 : 0 ≤ αL) (hL1 : αL ≤ 1) {l u : ℝ} (hlu : l ≤ u)
    (hl : tanhSecondDerivInflectPos ≤ l) :
    (tanhSecondDerivRelaxation αU hU0 hU1 αL hL0 hL1 l u hlu).lower =
        secantLine tanhSecondDeriv l u ∧
      (tanhSecondDerivRelaxation αU hU0 hU1 αL hL0 hL1 l u hlu).upper =
        tangentLine tanhSecondDeriv tanhThirdDeriv ((l + u) / 2) := by
  have hu : ¬ u ≤ tanhSecondDerivInflectNeg := by
    linarith [tanhSecondDerivInflectNeg_neg, tanhSecondDerivInflectPos_pos]
  simp only [tanhSecondDerivRelaxation, transport_relaxation, tanhSecondDerivRelaxationFun, hu,
    ↓reduceDIte, hl, tanhSecondDerivRelaxationR4R4]
  exact ⟨LinearRelaxation.ofConcaveOn_lower _ _ _, LinearRelaxation.ofConcaveOn_upper _ _ _⟩

end TanhSecondDerivRelaxations

/-! ### Section 6: Multi-Region Non-Vacuity and Strict Gap Witnesses -/

section RelaxationWitnesses

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]

private lemma four_lt_exp_two : (4 : ℝ) < Real.exp 2 := by
  rw [show Real.exp 2 = Real.exp 1 ^ 2 from by rw [← Real.exp_nat_mul]; norm_num]
  nlinarith [two_lt_exp_one]

private lemma tanhDerivInflectPos_lt_one : tanhDerivInflectPos < 1 := by
  rw [tanhDerivInflectPos_def, Real.artanh_eq_half_log
    ⟨by linarith [one_div_sqrt_three_mem_Ioo.1], by linarith [one_div_sqrt_three_mem_Ioo.2]⟩]
  have hsqrt : (1 / Real.sqrt 3 : ℝ) < 3 / 5 := by
    rw [show (1 / Real.sqrt 3 : ℝ) = Real.sqrt (1 / 3) from by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one],
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < (1 + 1 / Real.sqrt 3 : ℝ) / (1 - 1 / Real.sqrt 3) :=
    div_pos (by linarith [one_div_sqrt_three_mem_Ioo.1])
      (by linarith [one_div_sqrt_three_mem_Ioo.2])
  have hrat : (1 + 1 / Real.sqrt 3 : ℝ) / (1 - 1 / Real.sqrt 3) < 4 := by
    rw [div_lt_iff₀ (by linarith [one_div_sqrt_three_mem_Ioo.2])]; linarith
  linarith [(Real.log_lt_iff_lt_exp hpos).mpr (lt_trans hrat four_lt_exp_two)]

private lemma tanhSecondDerivInflectPos_lt_two : tanhSecondDerivInflectPos < 2 := by
  rw [tanhSecondDerivInflectPos_def, Real.artanh_eq_half_log
    ⟨by linarith [sqrt_two_thirds_mem_Ioo.1], by linarith [sqrt_two_thirds_mem_Ioo.2]⟩]
  have hsqrt : Real.sqrt (2 / 3 : ℝ) < 5 / 6 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 6)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < (1 + Real.sqrt (2 / 3 : ℝ)) / (1 - Real.sqrt (2 / 3 : ℝ)) :=
    div_pos (by linarith [sqrt_two_thirds_mem_Ioo.1]) (by linarith [sqrt_two_thirds_mem_Ioo.2])
  have hrat : (1 + Real.sqrt (2 / 3 : ℝ)) / (1 - Real.sqrt (2 / 3 : ℝ)) < 11 := by
    rw [div_lt_iff₀ (by linarith [sqrt_two_thirds_mem_Ioo.2])]; linarith
  have hexp4 : (16 : ℝ) < Real.exp 4 := by
    rw [show Real.exp 4 = Real.exp 2 ^ 2 from by rw [← Real.exp_nat_mul]; norm_num]
    nlinarith [four_lt_exp_two]
  linarith [(Real.log_lt_iff_lt_exp hpos).mpr (lt_trans hrat (by linarith [hexp4]))]

private lemma tanhDeriv_two_lt_quarter : tanhDeriv 2 < 1 / 4 := by
  have he2 := four_lt_exp_two
  have hinv_eq : (Real.exp 2)⁻¹ * Real.exp 2 = 1 := inv_mul_cancel₀ (Real.exp_pos 2).ne'
  have hinv_pos : 0 < (Real.exp 2)⁻¹ := inv_pos.mpr (Real.exp_pos 2)
  have hth2 : (15 / 17 : ℝ) < Real.tanh 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    have hden : 0 < (Real.exp 2 + (Real.exp 2)⁻¹) / 2 := by positivity
    rw [lt_div_iff₀ hden]; nlinarith
  rw [tanhDeriv_def]; nlinarith

private lemma one_lt_tanhDerivUpperRay_zero_two (h2 : -2 ≤ tanhDerivInflectNeg) :
    1 < (tanhDerivUpperRay (-2) h2).eval 0 := by
  set U := tanhDerivUpperRay (-2) h2
  have hUm2 := tanhDerivUpperRay_eval_left h2
  have hUq := le_tanhDerivUpperRay h2 (by norm_num : (-2 : ℝ) ≤ -1 / 4)
  have hth_q := tanh_lt_self_of_pos (by norm_num : (0 : ℝ) < 1 / 4)
  have hth_q_pos : 0 < Real.tanh (1 / 4 : ℝ) := by
    simpa [Real.tanh_zero] using Real.tanh_strictMono (by norm_num : (0 : ℝ) < 1 / 4)
  have hdrv_q : (15 / 16 : ℝ) < tanhDeriv (-1 / 4) := by
    rw [show (-1 / 4 : ℝ) = -(1 / 4) by ring, tanhDeriv_neg, tanhDeriv_def]; nlinarith
  have hdrv_m2 : tanhDeriv (-2) < 1 / 4 := by rw [tanhDeriv_neg]; exact tanhDeriv_two_lt_quarter
  have haff : U.eval (-1 / 4) = 1 / 8 * U.eval (-2) + 7 / 8 * U.eval 0 := by
    rw [AffineFun.eval_def, AffineFun.eval_def, AffineFun.eval_def]; ring
  linarith

/-- Non-vacuity and strict-gap witness for `tanhDerivRelaxation` on `[-2, 2]` (spanning
`\mathcal{R}_1` to `\mathcal{R}_3`): for `α = 1/2`, the relaxation encloses `deriv Real.tanh` on
`[-2, 2]` and exhibits a strict interior gap at `0` (`lower.eval 0 < 1 < upper.eval 0`). -/
theorem exists_tanhDerivRelaxation_witness :
    let R := tanhDerivRelaxation (1 / 2) (by norm_num) (by norm_num) (-2) 2 (by norm_num)
    (-2 < tanhDerivInflectNeg ∧ tanhDerivInflectPos < 2) ∧
    (∀ y ∈ Set.Icc (-2 : ℝ) 2, R.lower.eval y ≤ deriv Real.tanh y ∧
      deriv Real.tanh y ≤ R.upper.eval y) ∧
    R.lower.eval 0 < deriv Real.tanh 0 ∧ deriv Real.tanh 0 < R.upper.eval 0 := by
  intro R
  have hy2 : tanhDerivInflectPos < 2 := lt_trans tanhDerivInflectPos_lt_one (by norm_num)
  have hy1 : (-2 : ℝ) < tanhDerivInflectNeg := by rw [tanhDerivInflectNeg_def]; linarith
  have h0_val : deriv Real.tanh 0 = 1 := by rw [← tanhDeriv_eq_deriv_tanh, tanhDeriv_zero]
  have hlo0_lt : R.lower.eval 0 < 1 := by
    have hL2 := R.lower_le (-2) ⟨le_rfl, by norm_num⟩
    have hLp2 := R.lower_le 2 ⟨by norm_num, le_rfl⟩
    have h2_lt_1 : deriv Real.tanh 2 < 1 := by
      rw [← tanhDeriv_eq_deriv_tanh, tanhDeriv_def]
      have hpos : 0 < Real.tanh 2 := by
        simpa [Real.tanh_zero] using Real.tanh_strictMono (by norm_num : (0 : ℝ) < 2)
      nlinarith
    have hm2 : deriv Real.tanh (-2) = deriv Real.tanh 2 := by
      rw [← tanhDeriv_eq_deriv_tanh, ← tanhDeriv_eq_deriv_tanh, tanhDeriv_neg]
    have haff : R.lower.eval 0 = (R.lower.eval (-2) + R.lower.eval 2) / 2 := by
      rw [AffineFun.eval_def, AffineFun.eval_def, AffineFun.eval_def]; ring
    linarith
  have h1_lt_up0 : 1 < R.upper.eval 0 := by
    have hyn := tanhDerivInflectNeg_neg; have hyp := tanhDerivInflectPos_pos
    dsimp only [R, tanhDerivRelaxation, transport_relaxation, tanhDerivRelaxationFun]
    split_ifs <;> first | (exfalso; linarith) |
      (simp only [tanhDerivRelaxationR1R3, AffineFun.eval_convexComb]
       have hU1 := one_lt_tanhDerivUpperRay_zero_two (by linarith)
       have hU2 : 1 < (tanhDerivUpperRay (-2)
           (by rw [tanhDerivInflectNeg_def]; linarith)).negInput.eval 0 := by
         rw [AffineFun.eval_negInput, neg_zero]; exact one_lt_tanhDerivUpperRay_zero_two _
       linarith)
  rw [h0_val]; exact ⟨⟨hy1, hy2⟩, fun y hy ↦ ⟨R.lower_le y hy, R.le_upper y hy⟩, hlo0_lt, h1_lt_up0⟩

private lemma zero_lt_tanhSecondDerivUpper_two (h2 : -2 ≤ tanhSecondDerivInflectNeg)
    (hp2 : tanhSecondDerivInflectPos ≤ 2) :
    0 < (tanhSecondDerivUpperR1R4 (1 / 2) (-2) 2 h2 hp2).eval 0 := by
  have hy1_neg := tanhDerivInflectNeg_neg
  have hy1_gt : (-1 : ℝ) < tanhDerivInflectNeg := by
    rw [tanhDerivInflectNeg_def]; linarith [tanhDerivInflectPos_lt_one]
  have hmax_pos : 0 < tanhSecondDeriv tanhDerivInflectNeg := by
    rw [tanhSecondDeriv_tanhDerivInflectNeg]; positivity
  have h2_ge : -tanhSecondDeriv tanhDerivInflectNeg ≤ tanhSecondDeriv 2 := by
    have hmin := min_le_tanhSecondDeriv 2
    rwa [tanhSecondDeriv_tanhDerivInflectPos, ← tanhSecondDeriv_tanhDerivInflectNeg] at hmin
  have h2_le0 : tanhSecondDeriv 2 ≤ 0 := tanhSecondDeriv_nonpos_of_nonneg (by norm_num)
  have hU₁_0 : 0 < (tanhSecondDerivUpperRay (-2) h2).eval 0 := by
    set U := tanhSecondDerivUpperRay (-2) h2
    have hU0_ge : 0 ≤ U.eval 0 := by
      simpa [tanhSecondDeriv_zero] using le_tanhSecondDerivUpperRay h2 (by norm_num : (-2 : ℝ) ≤ 0)
    by_contra hle
    have hUint : U.intercept = 0 := by simpa [AffineFun.eval_def] using (by linarith : U.eval 0 = 0)
    have hU_m2 := le_tanhSecondDerivUpperRay h2 (le_rfl : (-2 : ℝ) ≤ -2)
    have hU_2 := le_tanhSecondDerivUpperRay h2 (by norm_num : (-2 : ℝ) ≤ 2)
    have hU_y1 := le_tanhSecondDerivUpperRay h2 (by linarith : (-2 : ℝ) ≤ tanhDerivInflectNeg)
    have hUe2 : U.eval 2 = -U.eval (-2) := by
      rw [AffineFun.eval_def, AffineFun.eval_def, hUint]; ring
    have hUey1 : U.eval tanhDerivInflectNeg = (-tanhDerivInflectNeg / 2) * U.eval (-2) := by
      rw [AffineFun.eval_def, AffineFun.eval_def, hUint]; ring
    have hmul : (-tanhDerivInflectNeg / 2) * U.eval (-2) ≤
        (1 / 2) * tanhSecondDeriv tanhDerivInflectNeg := by nlinarith
    linarith
  have hU₂_0 : 0 < (tanhSecondDerivUpperLeftFar 2 hp2).eval 0 := by
    set U := tanhSecondDerivUpperLeftFar 2 hp2
    have hU0_ge : 0 ≤ U.eval 0 := by
      simpa [tanhSecondDeriv_zero] using
        le_tanhSecondDerivUpperLeftFar hp2 (by norm_num : (0 : ℝ) ≤ 2)
    by_contra hle
    have hUint : U.intercept = 0 := by simpa [AffineFun.eval_def] using (by linarith : U.eval 0 = 0)
    have hU2_eq : U.eval 2 = tanhSecondDeriv 2 := tanhSecondDerivUpperLeftFar_eval_right hp2
    have hUy1 := le_tanhSecondDerivUpperLeftFar hp2 (by linarith : tanhDerivInflectNeg ≤ 2)
    have hUey1 : U.eval tanhDerivInflectNeg = (tanhDerivInflectNeg / 2) * U.eval 2 := by
      rw [AffineFun.eval_def, AffineFun.eval_def, hUint]; ring
    rw [hU2_eq] at hUey1
    have hmul : (tanhDerivInflectNeg / 2) * tanhSecondDeriv 2 ≤
        (1 / 2) * tanhSecondDeriv tanhDerivInflectNeg := by nlinarith
    linarith
  rw [tanhSecondDerivUpperR1R4, AffineFun.eval_convexComb]; linarith

/-- Non-vacuity and strict-gap witness for `tanhSecondDerivRelaxation` on `[-2, 2]` (spanning
`\mathcal{R}_1` to `\mathcal{R}_4`): for `αU = αL = 1/2`, the relaxation encloses
`iteratedDeriv 2 Real.tanh` on `[-2, 2]` and exhibits a strict interior gap at `0`
(`lower.eval 0 < 0 < upper.eval 0`). -/
theorem exists_tanhSecondDerivRelaxation_witness :
    let R := tanhSecondDerivRelaxation (1 / 2) (by norm_num) (by norm_num)
      (1 / 2) (by norm_num) (by norm_num) (-2) 2 (by norm_num)
    (-2 < tanhSecondDerivInflectNeg ∧ tanhSecondDerivInflectPos < 2) ∧
    (∀ y ∈ Set.Icc (-2 : ℝ) 2, R.lower.eval y ≤ iteratedDeriv 2 Real.tanh y ∧
      iteratedDeriv 2 Real.tanh y ≤ R.upper.eval y) ∧
    R.lower.eval 0 < iteratedDeriv 2 Real.tanh 0 ∧
    iteratedDeriv 2 Real.tanh 0 < R.upper.eval 0 := by
  intro R
  have hz3 := tanhSecondDerivInflectPos_lt_two
  have hz1 : (-2 : ℝ) < tanhSecondDerivInflectNeg := by rw [tanhSecondDerivInflectNeg_def]; linarith
  have h0_val : iteratedDeriv 2 Real.tanh 0 = 0 := by
    rw [← tanhSecondDeriv_eq_iteratedDeriv_two_tanh, tanhSecondDeriv_zero]
  have hgap : R.lower.eval 0 < 0 ∧ 0 < R.upper.eval 0 := by
    have hzn := tanhSecondDerivInflectNeg_neg; have hzp := tanhSecondDerivInflectPos_pos
    dsimp only [R, tanhSecondDerivRelaxation, transport_relaxation, tanhSecondDerivRelaxationFun]
    split_ifs <;> first | (exfalso; linarith) |
      (simp only [tanhSecondDerivRelaxationR1R4, AffineFun.eval_negBoth]
       exact ⟨by simpa using neg_lt_zero.mpr (zero_lt_tanhSecondDerivUpper_two _ _),
         zero_lt_tanhSecondDerivUpper_two _ _⟩)
  rw [h0_val]; exact ⟨⟨hz1, hz3⟩, fun y hy ↦ ⟨R.lower_le y hy, R.le_upper y hy⟩, hgap.1, hgap.2⟩

end RelaxationWitnesses

end

end Papers.arxiv_2305_10157

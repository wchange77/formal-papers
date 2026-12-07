module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangyu Li, Xin Sun, Tianwei Hou, Anna Li,
   Yuanwei Liu, Arumugam Nallanathan, "Rate Maximization for Multi-Waveguide PASS: A
   Hierarchical User Scheduling and Joint Optimization Framework", arXiv:2605.29627 (v1),
   https://arxiv.org/abs/2605.29627v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29627.PhysicalModel
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Fractional Programming and SCA Power Allocation

This module formalizes the fractional-programming reformulation, variational calculus,
Wirtinger first-order Taylor surrogates, convexity/concavity properties, and monotonic ascent
analysis for the multi-waveguide pinching-antenna system (PASS) power allocation subproblem.

## Main declarations
- `dualTransformTerm`, `dualTransformSum`, `theorem1_dual_transform_eq`,
  `theorem1_dual_transform_le`, `dualTransformTerm_eq_iff`: Lagrangian dual reformulation and
  variational optimality.
- `appendixA_hasDerivAt`, `appendixA_hasDerivAt_second`, `appendixA_strictConcaveOn`,
  `appendixA_deriv_eq_zero_iff`: First/second derivative calculus and strict concavity in `\nu`.
- `quadTransformTerm`, `theorem2_quadratic_transform_eq`, `theorem2_quadratic_transform_le`,
  `quadTransformTerm_eq_iff`: Quadratic transform of the sum-of-ratios objective and optimality.
- `appendixB_hasDerivAt`, `appendixB_hasDerivAt_second`, `appendixB_strictConcaveOn`,
  `appendixB_deriv_eq_zero_iff`: First/second derivative calculus and strict concavity in `y`.
- `minRate_iff_pow_ineq`: Equivalence between logarithmic minimum-rate and polynomial SINR bounds.
- `erratum3_sqrtSurrogate_counterexample`, `erratum3_powSurrogate_counterexample`:
  Counterexamples showing that the literal first-order Taylor expressions in the source preprint
  omit a factor of `2` from Wirtinger differentiation and fail to lower-bound signal power.
- `sqrtPowerSurrogate`, `powerSurrogate`, `sqrtPowerSurrogate_le`, `powerSurrogate_le`,
  `hasFDerivAt_sqrtPower_eq`, `hasFDerivAt_power_eq`: Repaired Wirtinger surrogates, global
  lower bounds, and real Fréchet derivative tightness.
- `activeSigPow`, `activeInterfPlusNoise`, `powerScaObj`, `IsMinRateFeasible`,
  `IsSurrogateMinRateFeasible`, `IsPowerBudgetFeasible`, `concaveOn_powerScaObj`,
  `convexOn_surrogateMinRate`, `convexOn_powerBudget`, `powerScaStep_feasible_and_mono`:
  SCA subproblem convexity, feasibility preservation, and monotonic sum-rate ascent.

## Source correspondence
Formalizes Section III-C2, Appendices A and B, and the power-allocation subproblem of
Guangyu Li, Xin Sun, Tianwei Hou, Anna Li, Yuanwei Liu, and Arumugam Nallanathan,
*Rate Maximization for Multi-Waveguide PASS: A Hierarchical User Scheduling and Joint
Optimization Framework* (`arXiv:2605.29627v1`).
-/

@[expose] public section

namespace Papers.arxiv_2605_29627

/-! ### Lagrangian Dual Reformulation and Variational Calculus -/

/-- Single-user Lagrangian dual transform term
`\frac{1}{T}\log_2(1 + \nu) - \frac{\nu}{T \ln 2} + \frac{(1 + \nu) a}{T \ln 2 (a + b)}`. -/
noncomputable def dualTransformTerm (T : ℕ) (a b ν : ℝ) : ℝ :=
  (1 / (T : ℝ)) * Real.logb 2 (1 + ν) - ν / ((T : ℝ) * Real.log 2) +
    ((1 + ν) * a) / ((T : ℝ) * Real.log 2 * (a + b))

/-- Definitional unfolding lemma for `dualTransformTerm`. -/
@[simp] theorem dualTransformTerm_def (T : ℕ) (a b ν : ℝ) :
    dualTransformTerm T a b ν =
      (1 / (T : ℝ)) * Real.logb 2 (1 + ν) - ν / ((T : ℝ) * Real.log 2) +
        ((1 + ν) * a) / ((T : ℝ) * Real.log 2 * (a + b)) := rfl

/-- Multi-user Lagrangian dual transform sum across `K` users. -/
noncomputable def dualTransformSum {K : ℕ} (T : ℕ) (a b ν : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, dualTransformTerm T (a k) (b k) (ν k)

/-- Definitional unfolding lemma for `dualTransformSum`. -/
@[simp] theorem dualTransformSum_def {K : ℕ} (T : ℕ) (a b ν : Fin K → ℝ) :
    dualTransformSum T a b ν = ∑ k : Fin K, dualTransformTerm T (a k) (b k) (ν k) := rfl

/-- Exact evaluation of `dualTransformTerm` at the stationary dual variable `\nu = a / b`. -/
theorem dualTransformTerm_self {T : ℕ} (hT : 0 < T) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    dualTransformTerm T a b (a / b) = (1 / (T : ℝ)) * Real.logb 2 (1 + a / b) := by
  rw [dualTransformTerm_def]
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hab : a + b ≠ 0 := (add_pos_of_nonneg_of_pos ha hb).ne'
  have hb0 : b ≠ 0 := hb.ne'
  have hcancel : -(a / b) / ((T : ℝ) * Real.log 2) +
      ((1 + a / b) * a) / ((T : ℝ) * Real.log 2 * (a + b)) = 0 := by field_simp; ring
  calc (1 / (T : ℝ)) * Real.logb 2 (1 + a / b) - (a / b) / ((T : ℝ) * Real.log 2) +
        ((1 + a / b) * a) / ((T : ℝ) * Real.log 2 * (a + b))
      = (1 / (T : ℝ)) * Real.logb 2 (1 + a / b) + (-(a / b) / ((T : ℝ) * Real.log 2) +
          ((1 + a / b) * a) / ((T : ℝ) * Real.log 2 * (a + b))) := by ring
    _ = (1 / (T : ℝ)) * Real.logb 2 (1 + a / b) := by rw [hcancel, add_zero]

/-- Exact Lagrangian dual identity: setting `\nu_k = a_k / b_k` for each user recovers the
logarithmic sum rate. -/
theorem theorem1_dual_transform_eq {K T : ℕ} (hT : 0 < T)
    {a b ν : Fin K → ℝ} (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 < b k)
    (hν : ∀ k, ν k = a k / b k) :
    ∑ k : Fin K, (1 / (T : ℝ)) * Real.logb 2 (1 + a k / b k) =
      dualTransformSum T a b ν := by
  rw [dualTransformSum_def]
  exact Finset.sum_congr rfl fun k _ => by rw [hν k, dualTransformTerm_self hT (ha k) (hb k)]

private theorem dualTransformTerm_sub_rate_eq {T : ℕ} (hT : 0 < T) {a b ν : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hν : -1 < ν) :
    dualTransformTerm T a b ν - (1 / (T : ℝ)) * Real.logb 2 (1 + a / b) =
      (Real.log ((1 + ν) / (1 + a / b)) - ((1 + ν) / (1 + a / b) - 1)) /
        ((T : ℝ) * Real.log 2) := by
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hb0 : b ≠ 0 := hb.ne'
  have hab : a + b ≠ 0 := (add_pos_of_nonneg_of_pos ha hb).ne'
  rw [dualTransformTerm_def, Real.logb, Real.logb, Real.log_div (by linarith) (by positivity)]
  field_simp; ring

/-- Variational upper bound for the single-user Lagrangian dual transform term:
`dualTransformTerm T a b \nu \le \frac{1}{T} \log_2(1 + a / b)` for all `\nu > -1`. -/
theorem theorem1_dual_transform_le {T : ℕ} (hT : 0 < T) {a b ν : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hν : -1 < ν) :
    dualTransformTerm T a b ν ≤ (1 / (T : ℝ)) * Real.logb 2 (1 + a / b) := by
  rw [← sub_nonpos, dualTransformTerm_sub_rate_eq hT ha hb hν]
  have hu : 0 < (1 + ν) / (1 + a / b) := div_pos (by linarith) (by positivity)
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.log_le_sub_one_of_pos hu))
    (mul_pos (Nat.cast_pos.mpr hT) (Real.log_pos (by norm_num))).le

/-- Equality characterization for `dualTransformTerm`: equality with `\frac{1}{T}\log_2(1 + a/b)`
holds on `\nu > -1` if and only if `\nu = a / b`. -/
theorem dualTransformTerm_eq_iff {T : ℕ} (hT : 0 < T) {a b ν : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hν : -1 < ν) :
    dualTransformTerm T a b ν = (1 / (T : ℝ)) * Real.logb 2 (1 + a / b) ↔ ν = a / b := by
  constructor
  · intro heq; by_contra hne
    have h1ab : 0 < 1 + a / b := by positivity
    have hu : 0 < (1 + ν) / (1 + a / b) := div_pos (by linarith) h1ab
    have hu_ne : (1 + ν) / (1 + a / b) ≠ 1 := fun hu1 =>
      hne (by rw [div_eq_one_iff_eq h1ab.ne'] at hu1; linarith)
    have hlt := sub_neg.mpr (Real.log_lt_sub_one_of_pos hu hu_ne)
    have hden : 0 < (T : ℝ) * Real.log 2 :=
      mul_pos (Nat.cast_pos.mpr hT) (Real.log_pos (by norm_num))
    have hsub_lt : dualTransformTerm T a b ν - (1 / (T : ℝ)) * Real.logb 2 (1 + a / b) < 0 := by
      rw [dualTransformTerm_sub_rate_eq hT ha hb hν]; exact div_neg_of_neg_of_pos hlt hden
    linarith
  · rintro rfl; exact dualTransformTerm_self hT ha hb

/-- First derivative of `dualTransformTerm z a b` with respect to `\nu` on `(-1, \infty)`. -/
theorem appendixA_hasDerivAt {z : ℕ} (hz : 0 < z) {a b ν : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hν : -1 < ν) :
    HasDerivAt (dualTransformTerm z a b)
      ((1 / ((z : ℝ) * Real.log 2)) * (1 / (1 + ν) - 1 + a / (a + b))) ν := by
  have hT0 : (z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hab : a + b ≠ 0 := (add_pos_of_nonneg_of_pos ha hb).ne'
  have hid : HasDerivAt (fun x : ℝ => x) 1 ν := hasDerivAt_id ν
  have hlog := (hid.const_add 1).log (by linarith)
  have hterm1 : HasDerivAt (fun x : ℝ => (1 / (z : ℝ)) * Real.logb 2 (1 + x))
      ((1 / (z : ℝ)) * ((1 / (1 + ν)) / Real.log 2)) ν := by
    simpa [Real.logb] using (hlog.div_const (Real.log 2)).const_mul (1 / (z : ℝ))
  have hterm2 := hid.div_const ((z : ℝ) * Real.log 2)
  have hterm3 := ((hid.const_add 1).mul_const a).div_const ((z : ℝ) * Real.log 2 * (a + b))
  have hval : (1 / (z : ℝ)) * ((1 / (1 + ν)) / Real.log 2) - 1 / ((z : ℝ) * Real.log 2) +
      (1 * a) / ((z : ℝ) * Real.log 2 * (a + b)) =
      (1 / ((z : ℝ) * Real.log 2)) * (1 / (1 + ν) - 1 + a / (a + b)) := by field_simp
  exact hval ▸ (hterm1.sub hterm2).add hterm3

/-- Second derivative of `dualTransformTerm z a b` with respect to `\nu` on `(-1, \infty)`,
together with its strict negativity. -/
theorem appendixA_hasDerivAt_second {z : ℕ} (hz : 0 < z) {a b ν : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hν : -1 < ν) :
    HasDerivAt (deriv (dualTransformTerm z a b))
      (-1 / ((z : ℝ) * Real.log 2 * (1 + ν) ^ 2)) ν ∧
      -1 / ((z : ℝ) * Real.log 2 * (1 + ν) ^ 2) < 0 := by
  have hzpos : (0 : ℝ) < z := Nat.cast_pos.mpr hz
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hid : HasDerivAt (fun x : ℝ => x) 1 ν := hasDerivAt_id ν
  have hinv : HasDerivAt (fun x : ℝ => 1 / (1 + x)) (-1 / (1 + ν) ^ 2) ν := by
    convert (hid.const_add 1).inv (by linarith) using 1; ext x; simp [one_div]
  have hlin := ((hinv.sub_const 1).add_const (a / (a + b))).const_mul (1 / ((z : ℝ) * Real.log 2))
  have hev : deriv (dualTransformTerm z a b) =ᶠ[nhds ν]
      fun x : ℝ => (1 / ((z : ℝ) * Real.log 2)) * (1 / (1 + x) - 1 + a / (a + b)) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hν) fun x hx =>
      (appendixA_hasDerivAt hz ha hb hx).deriv
  have h2 : HasDerivAt (deriv (dualTransformTerm z a b))
      (-1 / ((z : ℝ) * Real.log 2 * (1 + ν) ^ 2)) ν := by
    convert hlin.congr_of_eventuallyEq hev using 1; field_simp
  refine ⟨h2, div_neg_of_neg_of_pos (by norm_num)
    (mul_pos (mul_pos hzpos hlog2pos) (sq_pos_of_pos (by linarith)))⟩

/-- Strict concavity of `dualTransformTerm z a b` in `\nu` on `(-1, \infty)`. -/
theorem appendixA_strictConcaveOn {z : ℕ} (hz : 0 < z) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    StrictConcaveOn ℝ (Set.Ioi (-1)) (dualTransformTerm z a b) := by
  refine strictConcaveOn_of_deriv2_neg' (convex_Ioi (-1))
    (fun ν hν => (appendixA_hasDerivAt hz ha hb hν).continuousAt.continuousWithinAt) fun ν hν => ?_
  obtain ⟨h2, _⟩ := appendixA_hasDerivAt_second hz ha hb hν
  change deriv (deriv (dualTransformTerm z a b)) ν < 0; rwa [h2.deriv]

/-- Stationarity equivalence for `dualTransformTerm`: on `\nu > -1`, the first derivative
vanishes if and only if `\nu = a / b`. -/
theorem appendixA_deriv_eq_zero_iff {z : ℕ} (hz : 0 < z) {a b ν : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hν : -1 < ν) :
    deriv (dualTransformTerm z a b) ν = 0 ↔ ν = a / b := by
  rw [(appendixA_hasDerivAt hz ha hb hν).deriv]
  have hzpos : (0 : ℝ) < z := Nat.cast_pos.mpr hz
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpre : 1 / ((z : ℝ) * Real.log 2) ≠ 0 := by positivity
  have h1ν : 1 + ν ≠ 0 := by linarith
  have hab : a + b ≠ 0 := (add_pos_of_nonneg_of_pos ha hb).ne'
  rw [mul_eq_zero, or_iff_right hpre]
  constructor
  · intro h
    have hmul : (1 + ν) * (a + b) * (1 / (1 + ν) - 1 + a / (a + b)) = 0 := by rw [h, mul_zero]
    have hpoly : (a + b) - (1 + ν) * (a + b) + (1 + ν) * a = 0 := by
      calc (a + b) - (1 + ν) * (a + b) + (1 + ν) * a
          = (1 + ν) * (a + b) * (1 / (1 + ν) - 1 + a / (a + b)) := by field_simp
        _ = 0 := hmul
    exact (eq_div_iff hb.ne').mpr (by linarith)
  · rintro rfl; field_simp; ring

/-! ### Quadratic Transform and Variational Calculus -/

/-- Quadratic transform term `2 y \sqrt{a} - y^2 (a + b)` for the ratio `a / (a + b)`. -/
noncomputable def quadTransformTerm (a b y : ℝ) : ℝ := 2 * y * Real.sqrt a - y ^ 2 * (a + b)

/-- Definitional unfolding lemma for `quadTransformTerm`. -/
@[simp] theorem quadTransformTerm_def (a b y : ℝ) :
    quadTransformTerm a b y = 2 * y * Real.sqrt a - y ^ 2 * (a + b) := rfl

private theorem quadTransformTerm_eq_sub_sq {a b : ℝ} (ha : 0 ≤ a) (hab : a + b ≠ 0) (y : ℝ) :
    quadTransformTerm a b y = a / (a + b) - (a + b) * (y - Real.sqrt a / (a + b)) ^ 2 := by
  rw [quadTransformTerm_def]
  have hid : 2 * y * Real.sqrt a - y ^ 2 * (a + b) =
      Real.sqrt a ^ 2 / (a + b) - (a + b) * (y - Real.sqrt a / (a + b)) ^ 2 := by field_simp; ring
  rwa [Real.sq_sqrt ha] at hid

/-- Exact evaluation of `quadTransformTerm` at `y = \sqrt{a} / (a + b)`. -/
theorem theorem2_quadratic_transform_eq {a b y : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hy : y = Real.sqrt a / (a + b)) : a / (a + b) = quadTransformTerm a b y := by
  have hab : a + b ≠ 0 := (add_pos_of_nonneg_of_pos ha hb).ne'
  rw [quadTransformTerm_eq_sub_sq ha hab y, hy, sub_self, sq, mul_zero, mul_zero, sub_zero]

/-- Variational upper bound for the quadratic transform:
`2 y \sqrt{a} - y^2 (a + b) \le a / (a + b)` for all `y \in \mathbb{R}`. -/
theorem theorem2_quadratic_transform_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (y : ℝ) :
    quadTransformTerm a b y ≤ a / (a + b) := by
  have hab : 0 < a + b := add_pos_of_nonneg_of_pos ha hb
  rw [quadTransformTerm_eq_sub_sq ha hab.ne' y]
  linarith [mul_nonneg hab.le (sq_nonneg (y - Real.sqrt a / (a + b)))]

/-- Equality characterization for `quadTransformTerm`: equality with `a / (a + b)` holds
if and only if `y = \sqrt{a} / (a + b)`. -/
theorem quadTransformTerm_eq_iff {a b y : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    quadTransformTerm a b y = a / (a + b) ↔ y = Real.sqrt a / (a + b) := by
  have hab : 0 < a + b := add_pos_of_nonneg_of_pos ha hb
  rw [quadTransformTerm_eq_sub_sq ha hab.ne' y]
  constructor
  · intro h
    have hzero : (a + b) * (y - Real.sqrt a / (a + b)) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hzero with hab0 | hsq0
    · exact absurd hab0 hab.ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · rintro rfl; simp

/-- First derivative of `quadTransformTerm a b` with respect to `y`. -/
theorem appendixB_hasDerivAt (a b y : ℝ) :
    HasDerivAt (quadTransformTerm a b) (2 * Real.sqrt a - 2 * y * (a + b)) y := by
  have hid : HasDerivAt (fun x : ℝ => x) 1 y := hasDerivAt_id y
  have h1 : HasDerivAt (fun x : ℝ => 2 * x * Real.sqrt a) (2 * Real.sqrt a) y := by
    convert hid.const_mul (2 * Real.sqrt a) using 1 <;> [ext x; skip] <;> ring
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2 * (a + b)) (2 * y * (a + b)) y := by
    simpa using (hasDerivAt_pow 2 y).mul_const (a + b)
  exact h1.sub h2

/-- Second derivative of `quadTransformTerm a b` with respect to `y`, together with its strict
negativity when `0 < a + b`. -/
theorem appendixB_hasDerivAt_second {a b : ℝ} (hab : 0 < a + b) (y : ℝ) :
    HasDerivAt (deriv (quadTransformTerm a b)) (-2 * (a + b)) y ∧ -2 * (a + b) < 0 := by
  have hderiv_fun :
      deriv (quadTransformTerm a b) = fun x : ℝ => 2 * Real.sqrt a - 2 * x * (a + b) :=
    funext fun x => (appendixB_hasDerivAt a b x).deriv
  rw [hderiv_fun]
  have hid : HasDerivAt (fun x : ℝ => x) 1 y := hasDerivAt_id y
  have hlin : HasDerivAt (fun x : ℝ => 2 * Real.sqrt a - 2 * x * (a + b)) (-2 * (a + b)) y := by
    convert (hid.const_mul (2 * (a + b))).const_sub (2 * Real.sqrt a) using 1 <;> [ext x; skip] <;>
      ring
  exact ⟨hlin, by linarith⟩

/-- Strict concavity of `quadTransformTerm a b` in `y` on `\mathbb{R}` whenever `0 < a + b`. -/
theorem appendixB_strictConcaveOn {a b : ℝ} (hab : 0 < a + b) :
    StrictConcaveOn ℝ Set.univ (quadTransformTerm a b) := by
  refine strictConcaveOn_univ_of_deriv2_neg
    (continuous_iff_continuousAt.mpr fun y => (appendixB_hasDerivAt a b y).continuousAt) fun y => ?_
  obtain ⟨h2, _⟩ := appendixB_hasDerivAt_second hab y
  change deriv (deriv (quadTransformTerm a b)) y < 0; rwa [h2.deriv]

/-- Stationarity equivalence for `quadTransformTerm`: when `0 < a + b`, the first derivative
vanishes if and only if `y = \sqrt{a} / (a + b)`. -/
theorem appendixB_deriv_eq_zero_iff {a b : ℝ} (hab : 0 < a + b) (y : ℝ) :
    deriv (quadTransformTerm a b) y = 0 ↔ y = Real.sqrt a / (a + b) := by
  rw [(appendixB_hasDerivAt a b y).deriv]
  constructor
  · intro h; rw [eq_div_iff hab.ne']; linarith
  · rintro rfl; field_simp; ring

/-! ### Minimum Rate Constraint Equivalence -/

/-- Equivalence between the logarithmic minimum-rate constraint `R_{\min} \le \frac{1}{T}
\log_2(1 + a / b)` and the polynomial SINR inequality `b (2^{T R_{\min}} - 1) \le a`. -/
theorem minRate_iff_pow_ineq {T : ℕ} (hT : 0 < T) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (R_min : ℝ) :
    R_min ≤ (1 / (T : ℝ)) * Real.logb 2 (1 + a / b) ↔
      b * (2 ^ ((T : ℝ) * R_min) - 1) ≤ a := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h1ab : 0 < 1 + a / b := by positivity
  rw [one_div_mul_eq_div, le_div_iff₀' hTpos,
    Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) h1ab,
    ← sub_le_iff_le_add', le_div_iff₀ hb, mul_comm]

/-! ### Wirtinger First-Order Taylor Surrogates and Counterexamples -/

/-- Signal power `|c w|^2` for scalar effective channel `c` and precoding coefficient `w`. -/
noncomputable def sigPow (c w : ℂ) : ℝ := ‖c * w‖ ^ 2

/-- Definitional unfolding lemma for `sigPow`. -/
@[simp] theorem sigPow_def (c w : ℂ) : sigPow c w = ‖c * w‖ ^ 2 := rfl

/-- Multiplicative expansion `|c w|^2 = |c|^2 |w|^2` of `sigPow`. -/
theorem sigPow_eq_mul (c w : ℂ) : sigPow c w = ‖c‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [sigPow_def, norm_mul, mul_pow]

/-- Nonnegativity of `sigPow`. -/
theorem sigPow_nonneg (c w : ℂ) : 0 ≤ sigPow c w := sq_nonneg _

/-- Positivity of `sigPow` when both `c` and `w` are nonzero. -/
theorem sigPow_pos {c w : ℂ} (hc : c ≠ 0) (hw : w ≠ 0) : 0 < sigPow c w :=
  sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero hc hw))

/-- Literal first-order Taylor expression for `\sqrt{a_{m,k}}` from the source preprint,
which omits the factor of `2` from Wirtinger differentiation. -/
noncomputable def litSqrtSurrogate (c w w₀ : ℂ) : ℝ :=
  Real.sqrt (sigPow c w₀) +
    (((‖c‖ ^ 2 / (2 * Real.sqrt (sigPow c w₀)) : ℝ) : ℂ) * (star w₀ * (w - w₀))).re

/-- Definitional unfolding lemma for `litSqrtSurrogate`. -/
@[simp] theorem litSqrtSurrogate_def (c w w₀ : ℂ) :
    litSqrtSurrogate c w w₀ =
      Real.sqrt (sigPow c w₀) +
        (((‖c‖ ^ 2 / (2 * Real.sqrt (sigPow c w₀)) : ℝ) : ℂ) * (star w₀ * (w - w₀))).re := rfl

/-- Literal first-order Taylor expression for `a_{m,k}` from the source preprint,
which omits the factor of `2` from Wirtinger differentiation. -/
noncomputable def litPowSurrogate (c w w₀ : ℂ) : ℝ :=
  sigPow c w₀ + (((‖c‖ ^ 2 : ℝ) : ℂ) * (star w₀ * (w - w₀))).re

/-- Definitional unfolding lemma for `litPowSurrogate`. -/
@[simp] theorem litPowSurrogate_def (c w w₀ : ℂ) :
    litPowSurrogate c w w₀ =
      sigPow c w₀ + (((‖c‖ ^ 2 : ℝ) : ℂ) * (star w₀ * (w - w₀))).re := rfl

private theorem re_conj_mul (z w : ℂ) : (star z * w).re = z.re * w.re + z.im * w.im := by
  simp [Complex.mul_re]

private theorem normSq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private theorem mul_conj_eq_normSq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ext_iff]; refine ⟨?_, ?_⟩
  · rw [mul_comm, re_conj_mul, normSq_eq_re_sq_add_im_sq, Complex.ofReal_re]; ring
  · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_im]; ring

/-- Counterexample showing that `litSqrtSurrogate` fails to lower-bound `\sqrt{sigPow c w}`:
at `c = 1`, `w_0 = 2`, `w = 1`, `litSqrtSurrogate 1 1 2 = 3 / 2 > 1 = \sqrt{sigPow 1 1}`. -/
theorem erratum3_sqrtSurrogate_counterexample :
    litSqrtSurrogate 1 1 2 = 3 / 2 ∧ Real.sqrt (sigPow 1 1) = 1 ∧
      Real.sqrt (sigPow 1 1) < litSqrtSurrogate 1 1 2 := by
  have h11 : sigPow 1 1 = 1 := by simp [sigPow_def]
  have h12 : sigPow 1 2 = 4 := by
    rw [sigPow_def, one_mul]; norm_num [normSq_eq_re_sq_add_im_sq]
  have hsqrt1 : Real.sqrt (sigPow 1 1) = 1 := by rw [h11, Real.sqrt_one]
  have hsqrt2 : Real.sqrt (sigPow 1 2) = 2 := by
    rw [h12, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlit : litSqrtSurrogate 1 1 2 = 3 / 2 := by
    rw [litSqrtSurrogate_def, hsqrt2]; simp only [norm_one, one_pow, Complex.re_ofReal_mul]
    have hre : (star (2 : ℂ) * ((1 : ℂ) - 2)).re = -2 := by rw [re_conj_mul]; norm_num
    rw [hre]; norm_num
  exact ⟨hlit, hsqrt1, by linarith⟩

/-- Counterexample showing that `litPowSurrogate` fails to lower-bound `sigPow c w` and fails
to form an inner approximation of the minimum-rate constraint: at `c = 1`, `w_0 = 1`, `w = 1 / 2`,
`litPowSurrogate 1 (1 / 2) 1 = 1 / 2 > 1 / 4 = sigPow 1 (1 / 2)`, and for `b = 1`, `T = 1`,
`R_{\min} = \log_2(7 / 5)`, `w = 1 / 2` satisfies the literal surrogate constraint while
violating the true minimum-rate constraint. -/
theorem erratum3_powSurrogate_counterexample :
    litPowSurrogate 1 (1 / 2) 1 = 1 / 2 ∧ sigPow 1 (1 / 2) = 1 / 4 ∧
      sigPow 1 (1 / 2) < litPowSurrogate 1 (1 / 2) 1 ∧
      let R_min : ℝ := Real.logb 2 (7 / 5)
      (1 : ℝ) * (2 ^ ((1 : ℝ) * R_min) - 1) ≤ litPowSurrogate 1 (1 / 2) 1 ∧
      ¬ ((1 : ℝ) * (2 ^ ((1 : ℝ) * R_min) - 1) ≤ sigPow 1 (1 / 2)) := by
  have h11 : sigPow 1 1 = 1 := by simp [sigPow_def]
  have h12 : sigPow 1 (1 / 2) = 1 / 4 := by
    rw [sigPow_def, one_mul, normSq_eq_re_sq_add_im_sq]; norm_num
  have hlit : litPowSurrogate 1 (1 / 2) 1 = 1 / 2 := by
    rw [litPowSurrogate_def, h11]; simp only [norm_one, one_pow, Complex.ofReal_one, one_mul]
    have hre : (star (1 : ℂ) * ((1 / 2 : ℂ) - 1)).re = -1 / 2 := by rw [re_conj_mul]; norm_num
    rw [hre]; norm_num
  have hrpow : (2 : ℝ) ^ ((1 : ℝ) * Real.logb 2 (7 / 5)) = 7 / 5 := by
    rw [one_mul]; exact Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hlit, h12, by linarith, ?_, ?_⟩
  · rw [hrpow, hlit]; norm_num
  · rw [hrpow, h12]; norm_num

/-- Repaired Wirtinger first-order Taylor surrogate for `\sqrt{|c w|^2}` around `w_0`:
`\sqrt{|c w_0|^2} + \mathrm{Re}\left\{\frac{|c|^2}{\sqrt{|c w_0|^2}} w_0^* (w - w_0)\right\}`. -/
noncomputable def sqrtPowerSurrogate (c w w₀ : ℂ) : ℝ :=
  Real.sqrt (sigPow c w₀) +
    (((‖c‖ ^ 2 / Real.sqrt (sigPow c w₀) : ℝ) : ℂ) * (star w₀ * (w - w₀))).re

/-- Definitional unfolding lemma for `sqrtPowerSurrogate`. -/
theorem sqrtPowerSurrogate_def (c w w₀ : ℂ) :
    sqrtPowerSurrogate c w w₀ =
      Real.sqrt (sigPow c w₀) +
        (((‖c‖ ^ 2 / Real.sqrt (sigPow c w₀) : ℝ) : ℂ) * (star w₀ * (w - w₀))).re := rfl

/-- Repaired Wirtinger first-order Taylor surrogate for `|c w|^2` around `w_0`:
`|c w_0|^2 + 2\,\mathrm{Re}\{|c|^2 w_0^* (w - w_0)\}`. -/
noncomputable def powerSurrogate (c w w₀ : ℂ) : ℝ :=
  sigPow c w₀ + 2 * (((‖c‖ ^ 2 : ℝ) : ℂ) * (star w₀ * (w - w₀))).re

/-- Definitional unfolding lemma for `powerSurrogate`. -/
theorem powerSurrogate_def (c w w₀ : ℂ) :
    powerSurrogate c w w₀ =
      sigPow c w₀ + 2 * (((‖c‖ ^ 2 : ℝ) : ℂ) * (star w₀ * (w - w₀))).re := rfl

/-- Simplified inner-product representation of `sqrtPowerSurrogate` when `c \ne 0` and
`w_0 \ne 0`. -/
theorem sqrtPowerSurrogate_eq {c w₀ : ℂ} (hc : c ≠ 0) (hw₀ : w₀ ≠ 0) (w : ℂ) :
    sqrtPowerSurrogate c w w₀ = ‖c‖ * ((star w₀ * w).re / ‖w₀‖) := by
  rw [sqrtPowerSurrogate_def, sigPow_eq_mul]
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hwpos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
  have hsqrt : Real.sqrt (‖c‖ ^ 2 * ‖w₀‖ ^ 2) = ‖c‖ * ‖w₀‖ := by
    rw [← mul_pow, Real.sqrt_sq (mul_nonneg hcpos.le hwpos.le)]
  rw [hsqrt, Complex.re_ofReal_mul]
  have hre_sub : (star w₀ * (w - w₀)).re = (star w₀ * w).re - ‖w₀‖ ^ 2 := by
    rw [mul_sub, Complex.sub_re, re_conj_mul, re_conj_mul, normSq_eq_re_sq_add_im_sq]; ring
  rw [hre_sub]; field_simp; ring

/-- Global lower-bound property of `sqrtPowerSurrogate`:
`sqrtPowerSurrogate c w w_0 \le \sqrt{|c w|^2}` for all `w \in \mathbb{C}`. -/
theorem sqrtPowerSurrogate_le {c w₀ : ℂ} (hc : c ≠ 0) (hw₀ : w₀ ≠ 0) (w : ℂ) :
    sqrtPowerSurrogate c w w₀ ≤ Real.sqrt (sigPow c w) := by
  rw [sqrtPowerSurrogate_eq hc hw₀ w, sigPow_eq_mul, ← mul_pow,
    Real.sqrt_sq (mul_nonneg (norm_nonneg c) (norm_nonneg w))]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
  rw [div_le_iff₀ (norm_pos_iff.mpr hw₀), mul_comm ‖w‖ ‖w₀‖]
  calc (star w₀ * w).re ≤ ‖star w₀ * w‖ := Complex.re_le_norm _
    _ = ‖star w₀‖ * ‖w‖ := norm_mul _ _
    _ = ‖w₀‖ * ‖w‖ := by rw [norm_star]

/-- Value tightness of `sqrtPowerSurrogate` at `w = w_0`. -/
@[simp]
theorem sqrtPowerSurrogate_self (c w₀ : ℂ) :
    sqrtPowerSurrogate c w₀ w₀ = Real.sqrt (sigPow c w₀) := by simp [sqrtPowerSurrogate_def]

/-- Quadratic-deficit identity for `powerSurrogate`:
`powerSurrogate c w w_0 = |c|^2 (|w|^2 - |w - w_0|^2)`. -/
theorem powerSurrogate_eq (c w w₀ : ℂ) :
    powerSurrogate c w w₀ = ‖c‖ ^ 2 * (‖w‖ ^ 2 - ‖w - w₀‖ ^ 2) := by
  rw [powerSurrogate_def, sigPow_eq_mul, Complex.re_ofReal_mul]
  have hre : (star w₀ * (w - w₀)).re = w₀.re * (w.re - w₀.re) + w₀.im * (w.im - w₀.im) := by
    rw [re_conj_mul]; simp
  rw [hre, normSq_eq_re_sq_add_im_sq w₀, normSq_eq_re_sq_add_im_sq w,
    normSq_eq_re_sq_add_im_sq (w - w₀)]
  simp only [Complex.sub_re, Complex.sub_im]; ring

/-- Global lower-bound property of `powerSurrogate`:
`powerSurrogate c w w_0 \le |c w|^2` for all `w, w_0 \in \mathbb{C}`. -/
theorem powerSurrogate_le (c w w₀ : ℂ) :
    powerSurrogate c w w₀ ≤ sigPow c w := by
  rw [powerSurrogate_eq, sigPow_eq_mul]
  exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖w - w₀‖]) (sq_nonneg _)

/-- Value tightness of `powerSurrogate` at `w = w_0`. -/
@[simp]
theorem powerSurrogate_self (c w₀ : ℂ) :
    powerSurrogate c w₀ w₀ = sigPow c w₀ := by simp [powerSurrogate_def]

private def linearReCLM (a : ℂ) : ℂ →L[ℝ] ℝ where
  toFun w := (a * w).re
  map_add' x y := by simp [mul_add]
  map_smul' r x := by
    simp only [Complex.real_smul, RingHom.id_apply, smul_eq_mul]
    rw [show a * ((r : ℂ) * x) = (r : ℂ) * (a * x) by ring, Complex.re_ofReal_mul]
  cont := by fun_prop

@[simp] private theorem linearReCLM_apply (a w : ℂ) : linearReCLM a w = (a * w).re := rfl

private theorem hasFDerivAt_sigPow (c w₀ : ℂ) :
    HasFDerivAt (fun w => sigPow c w)
      (linearReCLM (2 * ((‖c‖ ^ 2 : ℝ) : ℂ) * star w₀)) w₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  rw [Metric.eventually_nhds_iff]
  refine ⟨ε / (‖c‖ ^ 2 + 1), by positivity, fun {h} hh => ?_⟩
  rw [dist_zero_right] at hh
  have hlin : linearReCLM (2 * ((‖c‖ ^ 2 : ℝ) : ℂ) * star w₀) h =
      powerSurrogate c (w₀ + h) w₀ - sigPow c w₀ := by
    rw [powerSurrogate_def, linearReCLM_apply]
    have hmul : 2 * ((‖c‖ ^ 2 : ℝ) : ℂ) * star w₀ * h =
        ((2 : ℝ) : ℂ) * (((‖c‖ ^ 2 : ℝ) : ℂ) * (star w₀ * (w₀ + h - w₀))) := by push_cast; ring
    rw [hmul, Complex.re_ofReal_mul]; ring
  have hsurr : sigPow c (w₀ + h) - sigPow c w₀ -
      linearReCLM (2 * ((‖c‖ ^ 2 : ℝ) : ℂ) * star w₀) h = ‖c‖ ^ 2 * ‖h‖ ^ 2 := by
    calc sigPow c (w₀ + h) - sigPow c w₀ - linearReCLM (2 * ((‖c‖ ^ 2 : ℝ) : ℂ) * star w₀) h
        = sigPow c (w₀ + h) - powerSurrogate c (w₀ + h) w₀ := by rw [hlin]; ring
      _ = ‖c‖ ^ 2 * ‖h‖ ^ 2 := by
          rw [powerSurrogate_eq, sigPow_eq_mul]; simp only [add_sub_cancel_left]; ring
  rw [hsurr, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  have h1 : ‖c‖ ^ 2 * ‖h‖ ≤ (‖c‖ ^ 2 + 1) * (ε / (‖c‖ ^ 2 + 1)) :=
    mul_le_mul (by linarith) hh.le (norm_nonneg h) (by positivity)
  have h2 : (‖c‖ ^ 2 + 1) * (ε / (‖c‖ ^ 2 + 1)) = ε := by field_simp
  calc ‖c‖ ^ 2 * ‖h‖ ^ 2 = (‖c‖ ^ 2 * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right (h1.trans_eq h2) (norm_nonneg h)

/-- First-order real Fréchet derivative tightness of `powerSurrogate` at `w = w_0`. -/
theorem hasFDerivAt_power_eq (c w₀ : ℂ) :
    ∃ f' : ℂ →L[ℝ] ℝ,
      HasFDerivAt (fun w => sigPow c w) f' w₀ ∧
      HasFDerivAt (fun w => powerSurrogate c w w₀) f' w₀ := by
  refine ⟨linearReCLM (2 * ((‖c‖ ^ 2 : ℝ) : ℂ) * star w₀), hasFDerivAt_sigPow c w₀, ?_⟩
  have hfun : (fun w => powerSurrogate c w w₀) =
      fun w => linearReCLM (2 * ((‖c‖ ^ 2 : ℝ) : ℂ) * star w₀) w - sigPow c w₀ := by
    ext w; rw [powerSurrogate_def, linearReCLM_apply]
    have hmul : 2 * ((‖c‖ ^ 2 : ℝ) : ℂ) * star w₀ * w - 2 * ((‖c‖ ^ 2 : ℝ) : ℂ) * star w₀ * w₀ =
        ((2 : ℝ) : ℂ) * (((‖c‖ ^ 2 : ℝ) : ℂ) * (star w₀ * (w - w₀))) := by push_cast; ring
    have hself : (2 * ((‖c‖ ^ 2 : ℝ) : ℂ) * star w₀ * w₀).re = 2 * sigPow c w₀ := by
      have hmul0 : 2 * ((‖c‖ ^ 2 : ℝ) : ℂ) * star w₀ * w₀ =
          ((2 * ‖c‖ ^ 2 : ℝ) : ℂ) * (star w₀ * w₀) := by push_cast; ring
      rw [hmul0, Complex.re_ofReal_mul, re_conj_mul, sigPow_eq_mul,
        normSq_eq_re_sq_add_im_sq c, normSq_eq_re_sq_add_im_sq w₀]; ring
    have hsub : (2 * ((‖c‖ ^ 2 : ℝ) : ℂ) * star w₀ * w).re -
        (2 * ((‖c‖ ^ 2 : ℝ) : ℂ) * star w₀ * w₀).re =
        2 * (((‖c‖ ^ 2 : ℝ) : ℂ) * (star w₀ * (w - w₀))).re := by
      rw [← Complex.sub_re, hmul, Complex.re_ofReal_mul]
    linarith
  rw [hfun]
  exact (linearReCLM (2 * ((‖c‖ ^ 2 : ℝ) : ℂ) * star w₀)).hasFDerivAt.sub_const (sigPow c w₀)

/-- First-order real Fréchet derivative tightness of `sqrtPowerSurrogate` at `w = w_0`
when `c \ne 0` and `w_0 \ne 0`. -/
theorem hasFDerivAt_sqrtPower_eq {c w₀ : ℂ} (hc : c ≠ 0) (hw₀ : w₀ ≠ 0) :
    ∃ f' : ℂ →L[ℝ] ℝ,
      HasFDerivAt (fun w => Real.sqrt (sigPow c w)) f' w₀ ∧
      HasFDerivAt (fun w => sqrtPowerSurrogate c w w₀) f' w₀ := by
  let f' : ℂ →L[ℝ] ℝ := linearReCLM (((‖c‖ / ‖w₀‖ : ℝ) : ℂ) * star w₀)
  refine ⟨f', ?_, ?_⟩
  · have hcomp := (hasFDerivAt_sigPow c w₀).sqrt (sigPow_pos hc hw₀).ne'
    have hf' : (1 / (2 * Real.sqrt (sigPow c w₀))) •
        linearReCLM (2 * ((‖c‖ ^ 2 : ℝ) : ℂ) * star w₀) = f' := by
      ext w; simp only [f', smul_apply, smul_eq_mul, linearReCLM_apply]
      have hsqrt : Real.sqrt (sigPow c w₀) = ‖c‖ * ‖w₀‖ := by
        rw [sigPow_eq_mul, ← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg c) (norm_nonneg w₀))]
      have h1 : 2 * ((‖c‖ ^ 2 : ℝ) : ℂ) * star w₀ * w =
          ((2 * ‖c‖ ^ 2 : ℝ) : ℂ) * (star w₀ * w) := by push_cast; ring
      have h2 : (((‖c‖ / ‖w₀‖ : ℝ) : ℂ) * star w₀ * w) =
          ((‖c‖ / ‖w₀‖ : ℝ) : ℂ) * (star w₀ * w) := by ring
      rw [hsqrt, h1, h2, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      have hc0 : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
      field_simp
    rwa [hf'] at hcomp
  · have hfun : (fun w => sqrtPowerSurrogate c w w₀) = f' := by
      ext w; rw [sqrtPowerSurrogate_eq hc hw₀ w]; simp only [f', linearReCLM_apply]
      have h2 : (((‖c‖ / ‖w₀‖ : ℝ) : ℂ) * star w₀ * w) =
          ((‖c‖ / ‖w₀‖ : ℝ) : ℂ) * (star w₀ * w) := by ring
      rw [h2, Complex.re_ofReal_mul]; ring
    rw [hfun]; exact f'.hasFDerivAt

/-! ### SCA Power Allocation Convexity and Monotonic Ascent -/

/-- Desired signal power `|H_{k, m_k} w_{k, m_k}|^2` received by user `k` from its paired
waveguide `m_k`. -/
noncomputable def activeSigPow {K M : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (w : Fin K → Fin M → ℂ) (k : Fin K) : ℝ :=
  ‖H k (m_of k) * w k (m_of k)‖ ^ 2

/-- Definitional unfolding lemma for `activeSigPow`. -/
@[simp]
theorem activeSigPow_def {K M : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (w : Fin K → Fin M → ℂ) (k : Fin K) :
    activeSigPow H m_of w k = ‖H k (m_of k) * w k (m_of k)‖ ^ 2 := rfl

private theorem activeSigPow_eq_sigPow {K M : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (w : Fin K → Fin M → ℂ) (k : Fin K) :
    activeSigPow H m_of w k = sigPow (H k (m_of k)) (w k (m_of k)) := rfl

private theorem activeSigPow_nonneg {K M : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (w : Fin K → Fin M → ℂ) (k : Fin K) :
    0 ≤ activeSigPow H m_of w k := sq_nonneg _

/-- Coherent inter-waveguide interference plus noise power
`\left|\sum_{i \ne m_k} H_{k, i} w_{\kappa(i, t_k), i}\right|^2 + \sigma^2` at user `k`. -/
noncomputable def activeInterfPlusNoise {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (σSq : ℝ) (w : Fin K → Fin M → ℂ) (k : Fin K) : ℝ :=
  ‖∑ i ∈ Finset.univ.erase (m_of k), H k i * w (κ i (t_of k)) i‖ ^ 2 + σSq

/-- Definitional unfolding lemma for `activeInterfPlusNoise`. -/
@[simp] theorem activeInterfPlusNoise_def {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (σSq : ℝ) (w : Fin K → Fin M → ℂ) (k : Fin K) :
    activeInterfPlusNoise H m_of t_of κ σSq w k =
      ‖∑ i ∈ Finset.univ.erase (m_of k), H k i * w (κ i (t_of k)) i‖ ^ 2 + σSq := rfl

private theorem activeInterfPlusNoise_pos {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    {σSq : ℝ} (hσ : 0 < σSq) (w : Fin K → Fin M → ℂ) (k : Fin K) :
    0 < activeInterfPlusNoise H m_of t_of κ σSq w k := by
  rw [activeInterfPlusNoise_def]
  linarith [sq_nonneg ‖∑ i ∈ Finset.univ.erase (m_of k), H k i * w (κ i (t_of k)) i‖]

/-- Incoherent inter-waveguide interference plus noise power
`\sum_{i \ne m_k} |H_{k, i} w_{\kappa(i, t_k), i}|^2 + \sigma^2` at user `k`. -/
noncomputable def incoherentInterfPlusNoise {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (σSq : ℝ) (w : Fin K → Fin M → ℂ) (k : Fin K) : ℝ :=
  (∑ i ∈ Finset.univ.erase (m_of k), ‖H k i * w (κ i (t_of k)) i‖ ^ 2) + σSq

/-- Definitional unfolding lemma for `incoherentInterfPlusNoise`. -/
@[simp] theorem incoherentInterfPlusNoise_def {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (σSq : ℝ) (w : Fin K → Fin M → ℂ) (k : Fin K) :
    incoherentInterfPlusNoise H m_of t_of κ σSq w k =
      (∑ i ∈ Finset.univ.erase (m_of k), ‖H k i * w (κ i (t_of k)) i‖ ^ 2) + σSq := rfl

/-- Decomposition of the total received signal at user `k` in time slot `t_k` into the desired
signal from waveguide `m_k` and inter-waveguide interference from `i \ne m_k`. -/
theorem receivedSignal_split {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (hκ : ∀ k, κ (m_of k) (t_of k) = k) (w : Fin K → Fin M → ℂ) (k : Fin K) :
    (∑ i : Fin M, H k i * w (κ i (t_of k)) i) =
      H k (m_of k) * w k (m_of k) +
        ∑ i ∈ Finset.univ.erase (m_of k), H k i * w (κ i (t_of k)) i := by
  rw [← Finset.add_sum_erase Finset.univ (fun i => H k i * w (κ i (t_of k)) i)
    (Finset.mem_univ (m_of k)), hκ k]

/-- Achievable TDMA user rate `\frac{1}{T} \log_2(1 + a / b)`. -/
noncomputable def powerUserRate (T : ℕ) (a b : ℝ) : ℝ :=
  (1 / (T : ℝ)) * Real.logb 2 (1 + a / b)

/-- Definitional unfolding lemma for `powerUserRate`. -/
@[simp] theorem powerUserRate_def (T : ℕ) (a b : ℝ) :
    powerUserRate T a b = (1 / (T : ℝ)) * Real.logb 2 (1 + a / b) := rfl

/-- Total system sum rate across all `K` scheduled users for power allocation `w`. -/
noncomputable def powerSumRate {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (σSq : ℝ) (w : Fin K → Fin M → ℂ) : ℝ :=
  ∑ k : Fin K, powerUserRate T (activeSigPow H m_of w k)
    (activeInterfPlusNoise H m_of t_of κ σSq w k)

/-- Definitional unfolding lemma for `powerSumRate`. -/
@[simp] theorem powerSumRate_def {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (σSq : ℝ) (w : Fin K → Fin M → ℂ) :
    powerSumRate H m_of t_of κ σSq w =
      ∑ k : Fin K, powerUserRate T (activeSigPow H m_of w k)
        (activeInterfPlusNoise H m_of t_of κ σSq w k) := rfl

/-- Concave SCA surrogate objective for the power-allocation subproblem at expansion point `w_0`
with fixed auxiliary variables `\nu` and `y`. -/
noncomputable def powerScaObj {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (σSq : ℝ) (w w₀ : Fin K → Fin M → ℂ) (ν y : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, ((1 + ν k) / ((T : ℝ) * Real.log 2)) *
    (2 * y k * sqrtPowerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k)) -
      (y k) ^ 2 * (activeSigPow H m_of w k + activeInterfPlusNoise H m_of t_of κ σSq w k))

/-- Definitional unfolding lemma for `powerScaObj`. -/
@[simp] theorem powerScaObj_def {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (σSq : ℝ) (w w₀ : Fin K → Fin M → ℂ) (ν y : Fin K → ℝ) :
    powerScaObj H m_of t_of κ σSq w w₀ ν y =
      ∑ k : Fin K, ((1 + ν k) / ((T : ℝ) * Real.log 2)) *
        (2 * y k * sqrtPowerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k)) -
          (y k) ^ 2 * (activeSigPow H m_of w k + activeInterfPlusNoise H m_of t_of κ σSq w k)) :=
  rfl

/-- Per-user minimum rate feasibility predicate for power allocation `w`. -/
def IsMinRateFeasible {K M T : ℕ} (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M)
    (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K) (σSq R_min : ℝ)
    (w : Fin K → Fin M → ℂ) : Prop :=
  ∀ k : Fin K,
    R_min ≤ powerUserRate T (activeSigPow H m_of w k)
      (activeInterfPlusNoise H m_of t_of κ σSq w k)

/-- Definitional unfolding lemma for `IsMinRateFeasible`. -/
@[simp] theorem isMinRateFeasible_def {K M T : ℕ} (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M)
    (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K) (σSq R_min : ℝ)
    (w : Fin K → Fin M → ℂ) :
    IsMinRateFeasible H m_of t_of κ σSq R_min w ↔
      ∀ k : Fin K,
        R_min ≤ powerUserRate T (activeSigPow H m_of w k)
          (activeInterfPlusNoise H m_of t_of κ σSq w k) := Iff.rfl

/-- Convex SCA surrogate minimum-rate feasibility predicate around expansion point `w_0`. -/
def IsSurrogateMinRateFeasible {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (σSq R_min : ℝ) (w w₀ : Fin K → Fin M → ℂ) : Prop :=
  ∀ k : Fin K,
    activeInterfPlusNoise H m_of t_of κ σSq w k * (2 ^ ((T : ℝ) * R_min) - 1) -
      powerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k)) ≤ 0

/-- Definitional unfolding lemma for `IsSurrogateMinRateFeasible`. -/
@[simp] theorem isSurrogateMinRateFeasible_def {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (σSq R_min : ℝ) (w w₀ : Fin K → Fin M → ℂ) :
    IsSurrogateMinRateFeasible H m_of t_of κ σSq R_min w w₀ ↔
      ∀ k : Fin K,
        activeInterfPlusNoise H m_of t_of κ σSq w k * (2 ^ ((T : ℝ) * R_min) - 1) -
          powerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k)) ≤ 0 := Iff.rfl

/-- Per-slot transmit power budget feasibility predicate across all waveguides. -/
def IsPowerBudgetFeasible {K M T : ℕ} (κ : Fin M → Fin T → Fin K) (P : ℝ)
    (w : Fin K → Fin M → ℂ) : Prop :=
  ∀ t : Fin T, ∑ m : Fin M, ‖w (κ m t) m‖ ^ 2 ≤ P

/-- Definitional unfolding lemma for `IsPowerBudgetFeasible`. -/
@[simp] theorem isPowerBudgetFeasible_def {K M T : ℕ} (κ : Fin M → Fin T → Fin K) (P : ℝ)
    (w : Fin K → Fin M → ℂ) :
    IsPowerBudgetFeasible κ P w ↔
      ∀ t : Fin T, ∑ m : Fin M, ‖w (κ m t) m‖ ^ 2 ≤ P := Iff.rfl

/-- Inner approximation property: any power allocation feasible for the convex surrogate
minimum-rate constraint is feasible for the original minimum-rate constraint. -/
theorem minRate_of_surrogateMinRateFeasible {K M T : ℕ} (hT : 0 < T)
    (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M) (t_of : Fin K → Fin T)
    (κ : Fin M → Fin T → Fin K) {σSq : ℝ} (hσ : 0 < σSq) (R_min : ℝ)
    {w w₀ : Fin K → Fin M → ℂ}
    (hsurr : IsSurrogateMinRateFeasible H m_of t_of κ σSq R_min w w₀) :
    IsMinRateFeasible H m_of t_of κ σSq R_min w := by
  intro k
  rw [powerUserRate_def, minRate_iff_pow_ineq hT (activeSigPow_nonneg H m_of w k)
    (activeInterfPlusNoise_pos H m_of t_of κ hσ w k) R_min]
  exact (sub_nonpos.mp (hsurr k)).trans
    (powerSurrogate_le (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k)))

/-- Local feasibility tightness: if `w_0` satisfies the minimum-rate constraint, then `w_0`
satisfies the surrogate minimum-rate constraint centered at `w_0`. -/
theorem surrogateMinRateFeasible_self {K M T : ℕ} (hT : 0 < T)
    (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M) (t_of : Fin K → Fin T)
    (κ : Fin M → Fin T → Fin K) {σSq : ℝ} (hσ : 0 < σSq) (R_min : ℝ)
    {w₀ : Fin K → Fin M → ℂ}
    (hmin : IsMinRateFeasible H m_of t_of κ σSq R_min w₀) :
    IsSurrogateMinRateFeasible H m_of t_of κ σSq R_min w₀ w₀ := by
  intro k
  rw [sub_nonpos, powerSurrogate_self, ← activeSigPow_eq_sigPow]
  exact (minRate_iff_pow_ineq hT (activeSigPow_nonneg H m_of w₀ k)
    (activeInterfPlusNoise_pos H m_of t_of κ hσ w₀ k) R_min).mp (hmin k)

private lemma convexOn_normSq_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℂ) : ConvexOn ℝ Set.univ (fun w => ‖L w‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  dsimp only; rw [L.map_add, L.map_smul, L.map_smul]
  set u : ℂ := L x; set v : ℂ := L y
  simp only [Complex.real_smul, smul_eq_mul, normSq_eq_re_sq_add_im_sq, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  have hid :
      a * (u.re ^ 2 + u.im ^ 2) + b * (v.re ^ 2 + v.im ^ 2) -
        ((a * u.re - 0 * u.im + (b * v.re - 0 * v.im)) ^ 2 +
          (a * u.im + 0 * u.re + (b * v.im + 0 * v.re)) ^ 2) =
        a * b * ((u.re - v.re) ^ 2 + (u.im - v.im) ^ 2) := by
    linear_combination -(a * (u.re ^ 2 + u.im ^ 2) + b * (v.re ^ 2 + v.im ^ 2)) * hab
  linarith [mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg (u.re - v.re))
    (sq_nonneg (u.im - v.im)))]

private lemma concaveOn_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℝ) (L : E →ₗ[ℝ] ℝ) : ConcaveOn ℝ Set.univ (fun w => c + L w) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩
  dsimp only; rw [L.map_add, L.map_smul, L.map_smul, smul_eq_mul, smul_eq_mul]
  linear_combination c * hab

private def entryLinearMap {K M : ℕ} (k : Fin K) (m : Fin M) (α : ℂ) :
    (Fin K → Fin M → ℂ) →ₗ[ℝ] ℂ where
  toFun w := α * w k m
  map_add' x y := by simp [mul_add]
  map_smul' r x := by simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply]; ring

private def interfLinearMap {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (k : Fin K) : (Fin K → Fin M → ℂ) →ₗ[ℝ] ℂ where
  toFun w := ∑ i ∈ Finset.univ.erase (m_of k), H k i * w (κ i (t_of k)) i
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

private def weightedReLinearMap {K M : ℕ} (k : Fin K) (m : Fin M) (α : ℂ) :
    (Fin K → Fin M → ℂ) →ₗ[ℝ] ℝ where
  toFun w := (α * w k m).re
  map_add' x y := by simp [mul_add]
  map_smul' r x := by
    simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply, smul_eq_mul]
    rw [show α * ((r : ℂ) * x k m) = (r : ℂ) * (α * x k m) by ring, Complex.re_ofReal_mul]

private lemma convexOn_activeSigPow {K M : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (k : Fin K) :
    ConvexOn ℝ Set.univ (fun w => activeSigPow H m_of w k) := by
  simpa [activeSigPow_def, entryLinearMap] using
    convexOn_normSq_linear (entryLinearMap k (m_of k) (H k (m_of k)))

private lemma convexOn_activeInterfPlusNoise {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (σSq : ℝ) (k : Fin K) :
    ConvexOn ℝ Set.univ (fun w => activeInterfPlusNoise H m_of t_of κ σSq w k) := by
  simpa [activeInterfPlusNoise_def, interfLinearMap, Pi.add_def] using
    (convexOn_normSq_linear (interfLinearMap H m_of t_of κ k)).add_const σSq

/-- Convexity of the incoherent inter-waveguide interference plus noise power in `w`. -/
theorem convexOn_incoherentInterfPlusNoise {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (σSq : ℝ) (k : Fin K) :
    ConvexOn ℝ Set.univ (fun w => incoherentInterfPlusNoise H m_of t_of κ σSq w k) := by
  have hsum :
      ConvexOn ℝ Set.univ
        (fun w : Fin K → Fin M → ℂ =>
          ∑ i ∈ Finset.univ.erase (m_of k), ‖H k i * w (κ i (t_of k)) i‖ ^ 2) := by
    induction Finset.univ.erase (m_of k) using Finset.induction with
    | empty => simpa using convexOn_const (0 : ℝ) convex_univ
    | insert i s hi ih =>
      have hterm : ConvexOn ℝ Set.univ
          (fun w : Fin K → Fin M → ℂ => ‖H k i * w (κ i (t_of k)) i‖ ^ 2) := by
        simpa [entryLinearMap] using
          convexOn_normSq_linear (entryLinearMap (κ i (t_of k)) i (H k i))
      simpa [Finset.sum_insert hi, Pi.add_def] using hterm.add ih
  simpa [incoherentInterfPlusNoise_def, Pi.add_def] using hsum.add_const σSq

private lemma concaveOn_sqrtPowerSurrogate_entry {K M : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (w₀ : Fin K → Fin M → ℂ) (k : Fin K) :
    ConcaveOn ℝ Set.univ (fun w : Fin K → Fin M → ℂ =>
      sqrtPowerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k))) := by
  let c : ℂ := H k (m_of k); let u₀ : ℂ := w₀ k (m_of k)
  let α : ℂ := ((‖c‖ ^ 2 / Real.sqrt (sigPow c u₀) : ℝ) : ℂ) * star u₀
  have hfun : (fun w : Fin K → Fin M → ℂ => sqrtPowerSurrogate c (w k (m_of k)) u₀) =
      fun w => (Real.sqrt (sigPow c u₀) - (α * u₀).re) + weightedReLinearMap k (m_of k) α w := by
    ext w; simp only [sqrtPowerSurrogate_def, weightedReLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    have hmul : ((‖c‖ ^ 2 / Real.sqrt (sigPow c u₀) : ℝ) : ℂ) * (star u₀ * (w k (m_of k) - u₀)) =
        α * w k (m_of k) - α * u₀ := by simp only [α]; ring
    rw [hmul, Complex.sub_re]; ring
  rw [hfun]; exact concaveOn_affine _ _

private lemma concaveOn_powerSurrogate_entry {K M : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (w₀ : Fin K → Fin M → ℂ) (k : Fin K) :
    ConcaveOn ℝ Set.univ (fun w : Fin K → Fin M → ℂ =>
      powerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k))) := by
  let c : ℂ := H k (m_of k); let u₀ : ℂ := w₀ k (m_of k)
  let α : ℂ := ((2 * ‖c‖ ^ 2 : ℝ) : ℂ) * star u₀
  have hfun : (fun w : Fin K → Fin M → ℂ => powerSurrogate c (w k (m_of k)) u₀) =
      fun w => (sigPow c u₀ - (α * u₀).re) + weightedReLinearMap k (m_of k) α w := by
    ext w; simp only [powerSurrogate_def, weightedReLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    have hmul : (2 : ℂ) * (((‖c‖ ^ 2 : ℝ) : ℂ) * (star u₀ * (w k (m_of k) - u₀))) =
        α * w k (m_of k) - α * u₀ := by simp only [α]; push_cast; ring
    have h2 : 2 * (((‖c‖ ^ 2 : ℝ) : ℂ) * (star u₀ * (w k (m_of k) - u₀))).re =
        ((2 : ℂ) * (((‖c‖ ^ 2 : ℝ) : ℂ) * (star u₀ * (w k (m_of k) - u₀)))).re := by simp
    rw [h2, hmul, Complex.sub_re]; ring
  rw [hfun]; exact concaveOn_affine _ _

/-- Concavity of the SCA power-allocation surrogate objective `powerScaObj` in `w` over
`\mathbb{R}` whenever `0 < T`, `-1 < \nu_k`, and `0 \le y_k`. -/
theorem concaveOn_powerScaObj {K M T : ℕ} (hT : 0 < T) (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (σSq : ℝ) (w₀ : Fin K → Fin M → ℂ) {ν y : Fin K → ℝ}
    (hν : ∀ k, -1 < ν k) (hy : ∀ k, 0 ≤ y k) :
    ConcaveOn ℝ Set.univ (fun w => powerScaObj H m_of t_of κ σSq w w₀ ν y) := by
  have hden : 0 < (T : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr hT) (Real.log_pos (by norm_num))
  have hterm :
      ∀ k : Fin K, ConcaveOn ℝ Set.univ
        (fun w : Fin K → Fin M → ℂ => ((1 + ν k) / ((T : ℝ) * Real.log 2)) *
          (2 * y k * sqrtPowerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k)) -
            (y k) ^ 2 *
              (activeSigPow H m_of w k + activeInterfPlusNoise H m_of t_of κ σSq w k))) := by
    intro k
    have h1 : ConcaveOn ℝ Set.univ (fun w : Fin K → Fin M → ℂ => (2 * y k) •
        sqrtPowerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k))) :=
      (concaveOn_sqrtPowerSurrogate_entry H m_of w₀ k).smul (by linarith [hy k])
    have h2 : ConvexOn ℝ Set.univ (fun w : Fin K → Fin M → ℂ => ((y k) ^ 2) •
        (activeSigPow H m_of w k + activeInterfPlusNoise H m_of t_of κ σSq w k)) :=
      ((convexOn_activeSigPow H m_of k).add
        (convexOn_activeInterfPlusNoise H m_of t_of κ σSq k)).smul (sq_nonneg (y k))
    simpa [smul_eq_mul, Pi.sub_def] using
      (h1.sub h2).smul (div_nonneg (by linarith [hν k]) hden.le)
  have hsum :
      ∀ s : Finset (Fin K), ConcaveOn ℝ Set.univ (fun w : Fin K → Fin M → ℂ =>
        ∑ k ∈ s, ((1 + ν k) / ((T : ℝ) * Real.log 2)) * (2 * y k *
          sqrtPowerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k)) -
          (y k) ^ 2 * (activeSigPow H m_of w k + activeInterfPlusNoise H m_of t_of κ σSq w k))) :=
    fun s => Finset.induction_on s (by simpa using concaveOn_const (0 : ℝ) convex_univ)
      fun k s hk ih => by simpa [Finset.sum_insert hk, Pi.add_def] using (hterm k).add ih
  simpa [powerScaObj_def] using hsum Finset.univ

/-- Convexity of each surrogate minimum-rate constraint function in `w` over `\mathbb{R}`
whenever `0 \le R_{\min}`. -/
theorem convexOn_surrogateMinRate {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (σSq : ℝ) {R_min : ℝ} (hR : 0 ≤ R_min) (w₀ : Fin K → Fin M → ℂ) (k : Fin K) :
    ConvexOn ℝ Set.univ
      (fun w => activeInterfPlusNoise H m_of t_of κ σSq w k * (2 ^ ((T : ℝ) * R_min) - 1) -
        powerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k))) := by
  have hexp : 0 ≤ (2 : ℝ) ^ ((T : ℝ) * R_min) - 1 := by
    linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (mul_nonneg (Nat.cast_nonneg T) hR)]
  have h1 : ConvexOn ℝ Set.univ (fun w : Fin K → Fin M → ℂ =>
      ((2 : ℝ) ^ ((T : ℝ) * R_min) - 1) • activeInterfPlusNoise H m_of t_of κ σSq w k) :=
    (convexOn_activeInterfPlusNoise H m_of t_of κ σSq k).smul hexp
  simpa [smul_eq_mul, mul_comm, Pi.sub_def] using
    h1.sub (concaveOn_powerSurrogate_entry H m_of w₀ k)

/-- Convexity of the per-slot transmit power budget function
`w \mapsto \sum_m \|w_{\kappa(m, t), m}\|^2` in `w` over `\mathbb{R}`. -/
theorem convexOn_powerBudget {K M T : ℕ} (κ : Fin M → Fin T → Fin K) (t : Fin T) :
    ConvexOn ℝ Set.univ (fun w : Fin K → Fin M → ℂ => ∑ m : Fin M, ‖w (κ m t) m‖ ^ 2) := by
  have hsum : ∀ s : Finset (Fin M),
      ConvexOn ℝ Set.univ (fun w : Fin K → Fin M → ℂ => ∑ m ∈ s, ‖w (κ m t) m‖ ^ 2) :=
    fun s => Finset.induction_on s (by simpa using convexOn_const (0 : ℝ) convex_univ)
      fun m s hm ih => by
        simpa [Finset.sum_insert hm, Pi.add_def, entryLinearMap] using
          (convexOn_normSq_linear (entryLinearMap (κ m t) m 1)).add ih
  exact hsum Finset.univ

private lemma dual_quad_term_eq {T : ℕ} {a b ν y : ℝ}
    (hquad : 2 * y * Real.sqrt a - y ^ 2 * (a + b) = a / (a + b)) :
    (1 / (T : ℝ)) * Real.logb 2 (1 + ν) - ν / ((T : ℝ) * Real.log 2) +
      ((1 + ν) * a) / ((T : ℝ) * Real.log 2 * (a + b)) =
    ((1 / (T : ℝ)) * Real.logb 2 (1 + ν) - ν / ((T : ℝ) * Real.log 2)) +
      ((1 + ν) / ((T : ℝ) * Real.log 2)) * (2 * y * Real.sqrt a - y ^ 2 * (a + b)) := by
  rw [hquad, div_mul_div_comm]

/-- Single-step feasibility preservation and monotonic ascent of the true sum rate:
updating `(ν, y)` at `w_0` and choosing `w_1` feasible for the convex surrogate subproblem
with non-decreasing surrogate objective yields a feasible iterate `w_1` with
`powerSumRate w_0 \le powerSumRate w_1`. -/
theorem powerScaStep_feasible_and_mono {K M T : ℕ} (hT : 0 < T)
    (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M) (t_of : Fin K → Fin T)
    (κ : Fin M → Fin T → Fin K) (hH : ∀ k, H k (m_of k) ≠ 0)
    {σSq : ℝ} (hσ : 0 < σSq) (P R_min : ℝ) {w₀ w₁ : Fin K → Fin M → ℂ}
    (hw₀_ne : ∀ k, w₀ k (m_of k) ≠ 0)
    (hw₁_surr : IsSurrogateMinRateFeasible H m_of t_of κ σSq R_min w₁ w₀)
    (hw₁_pow : IsPowerBudgetFeasible κ P w₁)
    (hobj :
      let ν_next : Fin K → ℝ :=
        fun k => activeSigPow H m_of w₀ k / activeInterfPlusNoise H m_of t_of κ σSq w₀ k
      let y_next : Fin K → ℝ :=
        fun k => Real.sqrt (activeSigPow H m_of w₀ k) /
          (activeSigPow H m_of w₀ k + activeInterfPlusNoise H m_of t_of κ σSq w₀ k)
      powerScaObj H m_of t_of κ σSq w₀ w₀ ν_next y_next ≤
        powerScaObj H m_of t_of κ σSq w₁ w₀ ν_next y_next) :
    IsMinRateFeasible H m_of t_of κ σSq R_min w₁ ∧
      IsPowerBudgetFeasible κ P w₁ ∧
      powerSumRate H m_of t_of κ σSq w₀ ≤ powerSumRate H m_of t_of κ σSq w₁ := by
  refine ⟨minRate_of_surrogateMinRateFeasible hT H m_of t_of κ hσ R_min hw₁_surr, hw₁_pow, ?_⟩
  let a₀ := activeSigPow H m_of w₀; let b₀ := activeInterfPlusNoise H m_of t_of κ σSq w₀
  let a₁ := activeSigPow H m_of w₁; let b₁ := activeInterfPlusNoise H m_of t_of κ σSq w₁
  let ν_next : Fin K → ℝ := fun k => a₀ k / b₀ k
  let y_next : Fin K → ℝ := fun k => Real.sqrt (a₀ k) / (a₀ k + b₀ k)
  let constSum : ℝ :=
    ∑ k : Fin K, ((1 / (T : ℝ)) * Real.logb 2 (1 + ν_next k) - ν_next k / ((T : ℝ) * Real.log 2))
  have hν_gt : ∀ k, -1 < ν_next k := fun k => by
    linarith [div_nonneg (activeSigPow_nonneg H m_of w₀ k)
      (activeInterfPlusNoise_pos H m_of t_of κ hσ w₀ k).le]
  have hy_nn : ∀ k, 0 ≤ y_next k := fun k => div_nonneg (Real.sqrt_nonneg _)
    (add_pos_of_nonneg_of_pos (activeSigPow_nonneg H m_of w₀ k)
      (activeInterfPlusNoise_pos H m_of t_of κ hσ w₀ k)).le
  have hden : 0 < (T : ℝ) * Real.log 2 := mul_pos (Nat.cast_pos.mpr hT) (Real.log_pos (by norm_num))
  have hrate₀ : powerSumRate H m_of t_of κ σSq w₀ =
      constSum + powerScaObj H m_of t_of κ σSq w₀ w₀ ν_next y_next := by
    rw [powerSumRate_def]; simp only [powerUserRate_def]
    have hdual : ∑ k : Fin K, (1 / (T : ℝ)) * Real.logb 2 (1 + a₀ k / b₀ k) =
        dualTransformSum T a₀ b₀ ν_next := theorem1_dual_transform_eq hT
      (activeSigPow_nonneg H m_of w₀) (activeInterfPlusNoise_pos H m_of t_of κ hσ w₀) (fun _ => rfl)
    rw [hdual, dualTransformSum_def, powerScaObj_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dualTransformTerm_def, sqrtPowerSurrogate_self]
    exact dual_quad_term_eq (theorem2_quadratic_transform_eq
      (activeSigPow_nonneg H m_of w₀ k) (activeInterfPlusNoise_pos H m_of t_of κ hσ w₀ k) rfl).symm
  have hmid : constSum + powerScaObj H m_of t_of κ σSq w₁ w₀ ν_next y_next ≤
      dualTransformSum T a₁ b₁ ν_next := by
    rw [dualTransformSum_def, powerScaObj_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_; rw [dualTransformTerm_def]
    have hsqrt_le : sqrtPowerSurrogate (H k (m_of k)) (w₁ k (m_of k)) (w₀ k (m_of k)) ≤
        Real.sqrt (a₁ k) := sqrtPowerSurrogate_le (hH k) (hw₀_ne k) (w₁ k (m_of k))
    have hquad_le : 2 * y_next k * sqrtPowerSurrogate (H k (m_of k)) (w₁ k (m_of k))
        (w₀ k (m_of k)) - (y_next k) ^ 2 * (a₁ k + b₁ k) ≤ a₁ k / (a₁ k + b₁ k) := by
      calc 2 * y_next k * sqrtPowerSurrogate (H k (m_of k)) (w₁ k (m_of k)) (w₀ k (m_of k)) -
            (y_next k) ^ 2 * (a₁ k + b₁ k)
          ≤ 2 * y_next k * Real.sqrt (a₁ k) - (y_next k) ^ 2 * (a₁ k + b₁ k) := by
            gcongr; exact mul_nonneg (by norm_num) (hy_nn k)
        _ ≤ a₁ k / (a₁ k + b₁ k) := theorem2_quadratic_transform_le
            (activeSigPow_nonneg H m_of w₁ k) (activeInterfPlusNoise_pos H m_of t_of κ hσ w₁ k)
            (y_next k)
    have hmul_le : ((1 + ν_next k) / ((T : ℝ) * Real.log 2)) *
          (2 * y_next k * sqrtPowerSurrogate (H k (m_of k)) (w₁ k (m_of k)) (w₀ k (m_of k)) -
            (y_next k) ^ 2 * (a₁ k + b₁ k)) ≤
          ((1 + ν_next k) * a₁ k) / ((T : ℝ) * Real.log 2 * (a₁ k + b₁ k)) := by
      rw [← div_mul_div_comm]
      exact mul_le_mul_of_nonneg_left hquad_le (div_nonneg (by linarith [hν_gt k]) hden.le)
    linarith
  have hrate₁ : dualTransformSum T a₁ b₁ ν_next ≤ powerSumRate H m_of t_of κ σSq w₁ := by
    rw [dualTransformSum_def, powerSumRate_def]
    exact Finset.sum_le_sum fun k _ => theorem1_dual_transform_le hT
      (activeSigPow_nonneg H m_of w₁ k) (activeInterfPlusNoise_pos H m_of t_of κ hσ w₁ k) (hν_gt k)
  linarith

/-- Optimality-based SCA step: if `w_0` is feasible for the original problem and `w_1` maximizes
the concave surrogate objective over the convex surrogate feasible set, then `w_1` is feasible
for the original problem and achieves at least the true sum rate of `w_0`. -/
theorem powerScaStep_of_optimal {K M T : ℕ} (hT : 0 < T)
    (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M) (t_of : Fin K → Fin T)
    (κ : Fin M → Fin T → Fin K) (hH : ∀ k, H k (m_of k) ≠ 0)
    {σSq : ℝ} (hσ : 0 < σSq) (P R_min : ℝ) {w₀ w₁ : Fin K → Fin M → ℂ}
    (hw₀_ne : ∀ k, w₀ k (m_of k) ≠ 0) (hw₀_rate : IsMinRateFeasible H m_of t_of κ σSq R_min w₀)
    (hw₀_pow : IsPowerBudgetFeasible κ P w₀)
    (hw₁_surr : IsSurrogateMinRateFeasible H m_of t_of κ σSq R_min w₁ w₀)
    (hw₁_pow : IsPowerBudgetFeasible κ P w₁)
    (hw₁_opt :
      let ν_next : Fin K → ℝ :=
        fun k => activeSigPow H m_of w₀ k / activeInterfPlusNoise H m_of t_of κ σSq w₀ k
      let y_next : Fin K → ℝ :=
        fun k => Real.sqrt (activeSigPow H m_of w₀ k) /
          (activeSigPow H m_of w₀ k + activeInterfPlusNoise H m_of t_of κ σSq w₀ k)
      ∀ w, IsSurrogateMinRateFeasible H m_of t_of κ σSq R_min w w₀ →
        IsPowerBudgetFeasible κ P w →
        powerScaObj H m_of t_of κ σSq w w₀ ν_next y_next ≤
          powerScaObj H m_of t_of κ σSq w₁ w₀ ν_next y_next) :
    IsMinRateFeasible H m_of t_of κ σSq R_min w₁ ∧ IsPowerBudgetFeasible κ P w₁ ∧
      powerSumRate H m_of t_of κ σSq w₀ ≤ powerSumRate H m_of t_of κ σSq w₁ := by
  have hw₀_surr := surrogateMinRateFeasible_self hT H m_of t_of κ hσ R_min hw₀_rate
  exact powerScaStep_feasible_and_mono hT H m_of t_of κ hH hσ P R_min hw₀_ne
    hw₁_surr hw₁_pow (hw₁_opt w₀ hw₀_surr hw₀_pow)

/-- Uniform upper bound on the system sum rate under the per-slot transmit power budget `P`. -/
theorem powerSumRate_bddAbove {K M T : ℕ} (hT : 0 < T)
    (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M) (t_of : Fin K → Fin T)
    (κ : Fin M → Fin T → Fin K) (hκ : ∀ k, κ (m_of k) (t_of k) = k)
    {σSq : ℝ} (hσ : 0 < σSq) {P : ℝ} (hP : 0 ≤ P) :
    ∃ B : ℝ, ∀ w : Fin K → Fin M → ℂ,
      IsPowerBudgetFeasible κ P w → powerSumRate H m_of t_of κ σSq w ≤ B := by
  refine ⟨∑ k : Fin K, (1 / (T : ℝ)) * Real.logb 2 (1 + ‖H k (m_of k)‖ ^ 2 * P / σSq), ?_⟩
  intro w hw_pow; rw [powerSumRate_def]; refine Finset.sum_le_sum fun k _ => ?_
  rw [powerUserRate_def]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos zero_lt_one (Nat.cast_pos.mpr hT)).le
  have ha_nn := activeSigPow_nonneg H m_of w k
  have hb_pos := activeInterfPlusNoise_pos H m_of t_of κ hσ w k
  rw [Real.logb_le_logb (by norm_num) (by positivity) (by positivity)]
  have hw_le : ‖w k (m_of k)‖ ^ 2 ≤ P := by
    have hsingle := Finset.single_le_sum (fun m _ => sq_nonneg ‖w (κ m (t_of k)) m‖)
      (Finset.mem_univ (m_of k))
    rw [hκ k] at hsingle; exact hsingle.trans (hw_pow (t_of k))
  have ha_le : activeSigPow H m_of w k ≤ ‖H k (m_of k)‖ ^ 2 * P := by
    rw [activeSigPow_def, norm_mul, mul_pow]; exact mul_le_mul_of_nonneg_left hw_le (sq_nonneg _)
  have hσ_le : σSq ≤ activeInterfPlusNoise H m_of t_of κ σSq w k := by
    rw [activeInterfPlusNoise_def]
    linarith [sq_nonneg ‖∑ i ∈ Finset.univ.erase (m_of k), H k i * w (κ i (t_of k)) i‖]
  linarith [div_le_div₀ (mul_nonneg (sq_nonneg _) hP) ha_le hσ hσ_le]

/-- Nonvanishing of the active precoding weight when `0 < R_{\min}` and the minimum-rate
constraint holds. -/
theorem activeWeight_ne_zero_of_pos_minRate {K M T : ℕ} (hT : 0 < T)
    (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M) (t_of : Fin K → Fin T)
    (κ : Fin M → Fin T → Fin K) {σSq : ℝ} (hσ : 0 < σSq) {R_min : ℝ} (hR : 0 < R_min)
    {w : Fin K → Fin M → ℂ} (hmin : IsMinRateFeasible H m_of t_of κ σSq R_min w) (k : Fin K) :
    w k (m_of k) ≠ 0 := by
  intro hw0
  have hle := (minRate_iff_pow_ineq hT (activeSigPow_nonneg H m_of w k)
    (activeInterfPlusNoise_pos H m_of t_of κ hσ w k) R_min).mp (hmin k)
  have ha0 : activeSigPow H m_of w k = 0 := by simp [activeSigPow_def, hw0]
  have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ ((T : ℝ) * R_min) :=
    Real.one_lt_rpow (by norm_num) (mul_pos (Nat.cast_pos.mpr hT) hR)
  have hpos : 0 < activeInterfPlusNoise H m_of t_of κ σSq w k * (2 ^ ((T : ℝ) * R_min) - 1) :=
    mul_pos (activeInterfPlusNoise_pos H m_of t_of κ hσ w k) (by linarith)
  linarith

/-- Multi-step convergence of the SCA power allocation sequence when `0 < R_{\min}`:
feasibility is preserved at every iteration and the sequence of true sum rates is monotone
non-decreasing and converges to a finite limit. -/
theorem powerSca_iter_converges {K M T : ℕ} (hT : 0 < T)
    (H : Fin K → Fin M → ℂ) (m_of : Fin K → Fin M) (t_of : Fin K → Fin T)
    (κ : Fin M → Fin T → Fin K) (hκ : ∀ k, κ (m_of k) (t_of k) = k)
    (hH : ∀ k, H k (m_of k) ≠ 0) {σSq : ℝ} (hσ : 0 < σSq) {P : ℝ} (hP : 0 ≤ P)
    {R_min : ℝ} (hR : 0 < R_min) (w : ℕ → Fin K → Fin M → ℂ)
    (hw0_rate : IsMinRateFeasible H m_of t_of κ σSq R_min (w 0))
    (hw0_pow : IsPowerBudgetFeasible κ P (w 0))
    (hstep : ∀ n : ℕ,
      let ν_n : Fin K → ℝ :=
        fun k => activeSigPow H m_of (w n) k / activeInterfPlusNoise H m_of t_of κ σSq (w n) k
      let y_n : Fin K → ℝ :=
        fun k => Real.sqrt (activeSigPow H m_of (w n) k) /
          (activeSigPow H m_of (w n) k + activeInterfPlusNoise H m_of t_of κ σSq (w n) k)
      IsSurrogateMinRateFeasible H m_of t_of κ σSq R_min (w (n + 1)) (w n) ∧
        IsPowerBudgetFeasible κ P (w (n + 1)) ∧
        powerScaObj H m_of t_of κ σSq (w n) (w n) ν_n y_n ≤
          powerScaObj H m_of t_of κ σSq (w (n + 1)) (w n) ν_n y_n) :
    (∀ n : ℕ,
      IsMinRateFeasible H m_of t_of κ σSq R_min (w n) ∧ IsPowerBudgetFeasible κ P (w n)) ∧
      Monotone (fun n => powerSumRate H m_of t_of κ σSq (w n)) ∧
      ∃ L : ℝ, Filter.Tendsto (fun n => powerSumRate H m_of t_of κ σSq (w n))
        Filter.atTop (nhds L) := by
  have hinv : ∀ n : ℕ,
      IsMinRateFeasible H m_of t_of κ σSq R_min (w n) ∧ IsPowerBudgetFeasible κ P (w n) := by
    intro n; induction n with
    | zero => exact ⟨hw0_rate, hw0_pow⟩
    | succ n ih =>
      obtain ⟨hsurr, hpow, hobj⟩ := hstep n
      obtain ⟨hr1, hp1, _⟩ := powerScaStep_feasible_and_mono hT H m_of t_of κ hH hσ P R_min
        (activeWeight_ne_zero_of_pos_minRate hT H m_of t_of κ hσ hR ih.1) hsurr hpow hobj
      exact ⟨hr1, hp1⟩
  have hmono : Monotone (fun n => powerSumRate H m_of t_of κ σSq (w n)) := by
    refine monotone_nat_of_le_succ fun n => ?_
    obtain ⟨hsurr, hpow, hobj⟩ := hstep n
    exact (powerScaStep_feasible_and_mono hT H m_of t_of κ hH hσ P R_min
      (activeWeight_ne_zero_of_pos_minRate hT H m_of t_of κ hσ hR (hinv n).1)
      hsurr hpow hobj).2.2
  obtain ⟨B, hB⟩ := powerSumRate_bddAbove hT H m_of t_of κ hκ hσ hP
  exact ⟨hinv, hmono, ⟨_, tendsto_atTop_ciSup hmono
    ⟨B, by rintro _ ⟨n, rfl⟩; exact hB (w n) (hinv n).2⟩⟩⟩

/-! ### Physical Model Bridge and Benchmark Witness -/

/-- Effective waveguide-to-user channel matrix `H_{k, m} = \mathbf{h}_{m, k}^T \mathbf{g}_m`
constructed from the line-of-sight channel vectors `losChannelVec` of a `PassGeometry`. -/
noncomputable def passEffectiveChannel (g : PassGeometry) (K : ℕ)
    (x_u y_u : Fin K → ℝ) (x_pa : Fin g.M → Fin g.N → ℝ) (g_wg : Fin g.M → Fin g.N → ℂ) :
    Fin K → Fin g.M → ℂ :=
  fun k m => ∑ n : Fin g.N, losChannelVec g (x_u k) (y_u k) m (x_pa m) n * g_wg m n

/-- Definitional unfolding lemma for `passEffectiveChannel`. -/
@[simp] theorem passEffectiveChannel_apply (g : PassGeometry) (K : ℕ)
    (x_u y_u : Fin K → ℝ) (x_pa : Fin g.M → Fin g.N → ℝ) (g_wg : Fin g.M → Fin g.N → ℂ)
    (k : Fin K) (m : Fin g.M) :
    passEffectiveChannel g K x_u y_u x_pa g_wg k m =
      ∑ n : Fin g.N, losChannelVec g (x_u k) (y_u k) m (x_pa m) n * g_wg m n := rfl

/-- Non-vacuity witness showing that for any `PassGeometry` `g` (in particular
`benchmarkPassGeometry`), there exist valid user-waveguide scheduling maps `(m_of, t_of, \kappa)`,
non-vanishing effective channels `H` built from `losChannelVec`, and a strictly positive
feasible power allocation `w_0` satisfying all hypotheses of the SCA power allocation step. -/
theorem passGeometry_power_allocation_witness (g : PassGeometry) :
    ∃ (m_of : Fin (g.T * g.M) → Fin g.M) (t_of : Fin (g.T * g.M) → Fin g.T)
      (κ : Fin g.M → Fin g.T → Fin (g.T * g.M)) (H : Fin (g.T * g.M) → Fin g.M → ℂ)
      (w₀ : Fin (g.T * g.M) → Fin g.M → ℂ),
      (∀ k, κ (m_of k) (t_of k) = k) ∧ (∀ k, H k (m_of k) ≠ 0) ∧
      (∀ k, w₀ k (m_of k) ≠ 0) ∧ IsMinRateFeasible H m_of t_of κ 1 0 w₀ ∧
      IsPowerBudgetFeasible κ (g.M : ℝ) w₀ := by
  let m_of : Fin (g.T * g.M) → Fin g.M := fun k => ⟨k.val % g.M, Nat.mod_lt k.val g.hM⟩
  let t_of : Fin (g.T * g.M) → Fin g.T := fun k =>
    ⟨k.val / g.M, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm g.M g.T]; exact k.isLt)⟩
  let κ : Fin g.M → Fin g.T → Fin (g.T * g.M) := fun m t =>
    ⟨t.val * g.M + m.val, by
      calc t.val * g.M + m.val < t.val * g.M + g.M := Nat.add_lt_add_left m.isLt _
        _ = (t.val + 1) * g.M := by ring
        _ ≤ g.T * g.M := Nat.mul_le_mul_right g.M t.isLt⟩
  let H : Fin (g.T * g.M) → Fin g.M → ℂ :=
    passEffectiveChannel g (g.T * g.M) (fun _ => 0) (fun _ => 0) (fun _ _ => 0)
      (fun m n => star (losChannelVec g 0 0 m (fun _ => 0) n))
  let w₀ : Fin (g.T * g.M) → Fin g.M → ℂ := fun k m => if m = m_of k then 1 else 0
  refine ⟨m_of, t_of, κ, H, w₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; ext; dsimp [κ, m_of, t_of]; rw [Nat.mul_comm]; exact Nat.div_add_mod k.val g.M
  · intro k
    have hH_eq : H k (m_of k) =
        ((∑ n : Fin g.N, ‖losChannelVec g 0 0 (m_of k) (fun _ => 0) n‖ ^ 2 : ℝ) : ℂ) := by
      simp only [H, passEffectiveChannel_apply, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun n _ => mul_conj_eq_normSq _
    rw [hH_eq]
    exact Complex.ofReal_ne_zero.mpr (sum_normSq_losChannelVec_pos g 0 0 (m_of k) (fun _ => 0)).ne'
  · intro k; simp [w₀]
  · intro k; rw [powerUserRate_def]
    exact mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) (by
      linarith [div_nonneg (activeSigPow_nonneg H m_of w₀ k)
        (activeInterfPlusNoise_pos H m_of t_of κ zero_lt_one w₀ k).le]))
  · intro t
    have hm_of_κ : ∀ m : Fin g.M, m_of (κ m t) = m := fun m => by
      ext; dsimp [m_of, κ]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt m.isLt]
    simp [w₀, hm_of_κ]

/-- Canonical benchmark instantiation of `passGeometry_power_allocation_witness` on
`benchmarkPassGeometry`. -/
theorem benchmarkPassGeometry_power_allocation_witness :
    let g := benchmarkPassGeometry
    ∃ (m_of : Fin (g.T * g.M) → Fin g.M) (t_of : Fin (g.T * g.M) → Fin g.T)
      (κ : Fin g.M → Fin g.T → Fin (g.T * g.M)) (H : Fin (g.T * g.M) → Fin g.M → ℂ)
      (w₀ : Fin (g.T * g.M) → Fin g.M → ℂ),
      (∀ k, κ (m_of k) (t_of k) = k) ∧ (∀ k, H k (m_of k) ≠ 0) ∧
      (∀ k, w₀ k (m_of k) ≠ 0) ∧ IsMinRateFeasible H m_of t_of κ 1 0 w₀ ∧
      IsPowerBudgetFeasible κ (g.M : ℝ) w₀ :=
  passGeometry_power_allocation_witness benchmarkPassGeometry

end Papers.arxiv_2605_29627

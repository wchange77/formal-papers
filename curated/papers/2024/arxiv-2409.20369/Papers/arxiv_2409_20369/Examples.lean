module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo H. O. Salgado, João P. R.
   Romanelli, "Numerical solutions of ordinary differential equations using Spline-Integral
   Operator", arXiv:2409.20369, https://arxiv.org/abs/2409.20369. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20369.OrderAnalysis
public import Papers.arxiv_2409_20369.Stability

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Numerical Examples and Section 3 Counterexamples

Formalization of Section 5 (Examples 1–3 with $m = 3$, i.e. $\mathrm{SIO}(4)$) together with
joint intended-domain non-vacuity witnesses for `existsUnique_fixedPoint_sioOperator` and
`sioFixedPoint_sub_isBigO`, plus compiling counterexamples to the unguarded fixed-$w$ formulation
of Section 3 Proposition 3.1 (`prop:G_h(w)_approx_m`) on $y' = y$, $y(0) = 1$, from Salgado and
Romanelli, *Numerical solutions of ordinary differential equations using Spline-Integral Operator*
(`arXiv:2409.20369`).

## Main declarations

- `Papers.arxiv_2409_20369.sioOperator_exp_m2_one`,
  `Papers.arxiv_2409_20369.sioOperator_exp_m1_two`,
  `Papers.arxiv_2409_20369.exp_ivp_contraction_hypotheses`,
  `Papers.arxiv_2409_20369.not_isBigO_sioOperator_fixed_w_m2`,
  `Papers.arxiv_2409_20369.not_isBigO_sioOperator_fixed_w_m1`:
  counterexamples on $y' = y, y(0) = 1$ satisfying all contraction hypotheses of Theorem 2.2
  (`th:G_contraction`), disproving the fixed-$w$ reading of `prop:G_h(w)_approx_m`.
- `Papers.arxiv_2409_20369.example1RHS`, `Papers.arxiv_2409_20369.example1Sol`,
  `Papers.arxiv_2409_20369.example1Sol_isIVPSolutionOn`,
  `Papers.arxiv_2409_20369.sioTaylorPoly_example1Sol`,
  `Papers.arxiv_2409_20369.sioOperator_example1`,
  `Papers.arxiv_2409_20369.example1_fixedPoint_h01_val`,
  `Papers.arxiv_2409_20369.example1_joint_nonvacuity`:
  Example 1 (`eq:ex01`, $y' = -y + t + 2$, $y(0) = 2$), closed-form $\mathrm{SIO}(4)$ operator,
  Table 1 error verification at $h = 0.1$, and joint non-vacuity / $\mathcal{O}(h^5)$ witness.
- `Papers.arxiv_2409_20369.example2RHS`, `Papers.arxiv_2409_20369.example2Sol`,
  `Papers.arxiv_2409_20369.example2Sol_isIVPSolutionOn`,
  `Papers.arxiv_2409_20369.sioTaylorPoly_example2Sol`,
  `Papers.arxiv_2409_20369.sioOperator_example2`,
  `Papers.arxiv_2409_20369.example2_joint_nonvacuity`:
  Example 2 (`eq:ex02`, $y' = y^2$, $y(0) = 1$), exact polynomial $\mathrm{SIO}(4)$ evaluation,
  and joint non-vacuity / $\mathcal{O}(h^5)$ witness.
- `Papers.arxiv_2409_20369.example3RHS`, `Papers.arxiv_2409_20369.example3Sol`,
  `Papers.arxiv_2409_20369.example3Sol_isIVPSolutionOn`,
  `Papers.arxiv_2409_20369.sioTaylorPoly_example3Sol`,
  `Papers.arxiv_2409_20369.example3_joint_nonvacuity`:
  Example 3 (`eq:ex03`, $y' = \frac{1}{3y^2}$, $y(0) = 1$) and joint non-vacuity /
  $\mathcal{O}(h^5)$ witness (note: Table 3 quadrature values rely on order-5 Gauss quadrature,
  not formalized here).

## Source correspondence

- `manuscript_Spline_integral_operator.tex`:
  - Proposition 3.1: counterexamples `not_isBigO_sioOperator_fixed_w_m2`,
    `not_isBigO_sioOperator_fixed_w_m1`
  - Eq. (16), Table 1: `example1RHS`, `example1Sol`, `sioOperator_example1`,
    `example1_fixedPoint_h01_val`, `example1_joint_nonvacuity`
  - Eq. (17): `example2RHS`, `example2Sol`, `sioOperator_example2`,
    `example2_joint_nonvacuity`
  - Eq. (18): `example3RHS`, `example3Sol`, `example3_joint_nonvacuity`

## Formalization notes

See `README.md#formalization-notes` for Proposition 3.1 and the counterexamples proved below.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set
open scoped Topology Nat

namespace Papers.arxiv_2409_20369

/-! ### Section 3 Counterexamples: Fixed-$w$ Failure on $y' = y$, $y(0) = 1$ -/

private lemma iteratedDeriv_exp (k : ℕ) (t : ℝ) :
    iteratedDeriv k Real.exp t = Real.exp t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfn : iteratedDeriv k Real.exp = Real.exp := funext ih
    rw [hfn, Real.deriv_exp]

/-- For $y(t) = e^t$ and $m = 1$, $T_0(0, t) = 1$. -/
lemma sioTaylorPoly_exp_one (t : ℝ) : sioTaylorPoly Real.exp 1 0 t = 1 := by
  simp [sioTaylorPoly_apply]

/-- For $y(t) = e^t$ and $m = 2$, $T_1(0, t) = 1 + t$. -/
lemma sioTaylorPoly_exp_two (t : ℝ) : sioTaylorPoly Real.exp 2 0 t = 1 + t := by
  simp [sioTaylorPoly_apply, Finset.sum_range_succ, iteratedDeriv_exp]

private lemma integral_zero_pow (h : ℝ) (k : ℕ) :
    ∫ t in (0 : ℝ)..h, t ^ k = h ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  rw [integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
  push_cast
  rfl

private lemma integral_zero_id (h : ℝ) : ∫ t in (0 : ℝ)..h, t = h ^ 2 / 2 := by
  have hp := integral_zero_pow h 1
  simp only [pow_one] at hp
  rw [hp]
  norm_num

/-- Explicit $\mathrm{SIO}$ evaluation for $y' = y, y(0) = 1$ with $m = 2$ and fixed weight
$w = y_0 = 1$: $G_h(1) = 1 + h + \frac{h^2}{6}$ for $h \neq 0$. -/
theorem sioOperator_exp_m2_one {h : ℝ} (hh : h ≠ 0) :
    sioOperator (fun _ y ↦ y) Real.exp 2 0 h 1 = 1 + h + h ^ 2 / 6 := by
  rw [sioOperator_apply, zero_add, Real.exp_zero]
  have hsp : ∀ t : ℝ, sioSpline Real.exp 2 0 h 1 t = 1 + t + (-h⁻¹) * t ^ 2 := by
    intro t
    simp only [sioSpline_apply, sioCoeff_def, sioTaylorPoly_exp_two, zero_add, sub_zero]
    field_simp [hh]
    ring
  have hint : ∫ t in (0 : ℝ)..h, sioSpline Real.exp 2 0 h 1 t =
      ∫ t in (0 : ℝ)..h, (1 + t + (-h⁻¹) * t ^ 2) :=
    intervalIntegral.integral_congr fun t _ ↦ hsp t
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ (1 : ℝ) + t) volume 0 h :=
    (continuous_const.add continuous_id).intervalIntegrable 0 h
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ (-h⁻¹) * t ^ 2) volume 0 h :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 h
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 h :=
    continuous_const.intervalIntegrable 0 h
  have hid : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 h :=
    continuous_id.intervalIntegrable 0 h
  rw [hint, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_add hi0 hid,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    mul_one]
  have hp2 : ∫ t in (0 : ℝ)..h, t ^ 2 = h ^ 3 / 3 := by
    rw [integral_zero_pow h 2]
    norm_num
  rw [integral_zero_id h, hp2]
  field_simp [hh]
  ring

/-- Explicit $\mathrm{SIO}$ evaluation for $y' = y, y(0) = 1$ with $m = 1$ and fixed weight
$w = 2$: $G_h(2) = 1 + \frac{3}{2} h$ for all $h \in \mathbb{R}$. -/
theorem sioOperator_exp_m1_two (h : ℝ) :
    sioOperator (fun _ y ↦ y) Real.exp 1 0 h 2 = 1 + (3 / 2 : ℝ) * h := by
  by_cases hh : h = 0
  · subst hh; simp
  rw [sioOperator_apply, zero_add, Real.exp_zero]
  have hsp : ∀ t : ℝ, sioSpline Real.exp 1 0 h 2 t = 1 + h⁻¹ * t := by
    intro t
    simp only [sioSpline_apply, sioCoeff_def, sioTaylorPoly_exp_one, zero_add, sub_zero, pow_one]
    ring
  have hint : ∫ t in (0 : ℝ)..h, sioSpline Real.exp 1 0 h 2 t =
      ∫ t in (0 : ℝ)..h, (1 + h⁻¹ * t) :=
    intervalIntegral.integral_congr fun t _ ↦ hsp t
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 h :=
    continuous_const.intervalIntegrable 0 h
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ h⁻¹ * t) volume 0 h :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 h
  rw [hint, intervalIntegral.integral_add hi0 hi1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  rw [integral_zero_id h]
  field_simp [hh]
  ring

/-- The exponential IVP $y' = y, y(0) = 1$ on $\mathcal{R} = [-1, 1] \times [-2, 4]$ satisfies
every standing and contraction hypothesis for $m \in \{1, 2\}$, with $I = [0, 2]$ containing
both $w = 1$ and $w = 2$. -/
theorem exp_ivp_contraction_hypotheses :
    let f : ℝ → ℝ → ℝ := fun _ y ↦ y
    let t₀ : ℝ := 0
    let y₀ : ℝ := 1
    let a : ℝ := 1
    let b : ℝ := 3
    let M : ℝ := 4
    let K : NNReal := 1
    let h₀ : ℝ := 1 / 2
    0 < a ∧ 0 < b ∧ Real.exp t₀ = y₀ ∧
    IsIVPSolutionOn f t₀ y₀ Set.univ Real.exp ∧
    ContDiff ℝ ⊤ Real.exp ∧
    ContinuousOn (Function.uncurry f) (ivpRectangle t₀ y₀ a b) ∧
    (∀ t y, (t, y) ∈ ivpRectangle t₀ y₀ a b → |f t y| ≤ M) ∧
    (∀ t, |t - t₀| ≤ a → LipschitzOnWith K (f t) (Icc (y₀ - b) (y₀ + b))) ∧
    (1 : ℝ) ∈ Icc (y₀ - b / 3) (y₀ + b / 3) ∧
    (2 : ℝ) ∈ Icc (y₀ - b / 3) (y₀ + b / 3) ∧
    (∀ t, |t - t₀| ≤ |h₀| → |sioTaylorPoly Real.exp 1 t₀ t - y₀| < b / 3) ∧
    (∀ t, |t - t₀| ≤ |h₀| → |sioTaylorPoly Real.exp 2 t₀ t - y₀| < b / 3) := by
  refine ⟨one_pos, by norm_num, Real.exp_zero, ⟨Real.exp_zero, fun t _ ↦
    (Real.hasDerivAt_exp t).hasDerivWithinAt⟩, Real.contDiff_exp,
    continuous_snd.continuousOn, ?_, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · intro t y hmem
    rw [mem_ivpRectangle_iff] at hmem
    have hy := abs_sub_le_iff.mp hmem.2
    rw [abs_le]
    constructor <;> linarith [hy.1, hy.2]
  · intro _ _
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro y₁ _ y₂ _
    simp
  · intro t _
    simp only [sioTaylorPoly_exp_one, sub_self, abs_zero]
    norm_num
  · intro t ht
    rw [sub_zero] at ht
    simp only [sioTaylorPoly_exp_two, add_sub_cancel_left]
    have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    linarith

/-- Counterexample to the fixed-$w$ order claim for $m = 2$, $w = y_0 = 1$ on
$y' = y, y(0) = 1$: $G_h(1) - e^h = -\frac{1}{3}h^2 + \mathcal{O}(h^3) \notin \mathcal{O}(h^3)$. -/
theorem not_isBigO_sioOperator_fixed_w_m2 :
    ¬ ((fun h : ℝ ↦ sioOperator (fun _ y ↦ y) Real.exp 2 0 h 1 - Real.exp h) =O[𝓝 0]
      fun h ↦ h ^ 3) := by
  intro hbig
  rw [Asymptotics.isBigO_iff] at hbig
  obtain ⟨C, hC⟩ := hbig
  rw [Metric.eventually_nhds_iff] at hC
  obtain ⟨δ, hδ_pos, hδ⟩ := hC
  let C' : ℝ := max C 0
  let h : ℝ := min (δ / 2) (min (1 / 2) (1 / (6 * (C' + 1))))
  have hh_pos : 0 < h := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hh_lt_δ : dist h 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hh_le_one : |h| ≤ 1 := by
    rw [abs_of_pos hh_pos]
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num))
  have h1 := hδ hh_lt_δ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sioOperator_exp_m2_one hh_pos.ne'] at h1
  have h2 := Real.exp_bound hh_le_one (n := 3) (by decide)
  have hsum : ∑ m ∈ Finset.range 3, h ^ m / (m.factorial : ℝ) = 1 + h + h ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum, abs_of_pos hh_pos] at h2
  have hcoef : ((3 : ℕ).succ : ℝ) / ((3 : ℕ).factorial * (3 : ℕ)) = 2 / 9 := by norm_num
  rw [hcoef] at h2
  have htri : h ^ 2 / 3 ≤ |1 + h + h ^ 2 / 6 - Real.exp h| +
      |Real.exp h - (1 + h + h ^ 2 / 2)| := by
    have heq : -(h ^ 2 / 3) = (1 + h + h ^ 2 / 6 - Real.exp h) +
        (Real.exp h - (1 + h + h ^ 2 / 2)) := by ring
    have hneg : |-(h ^ 2 / 3)| = h ^ 2 / 3 := by rw [abs_neg, abs_of_nonneg (by positivity)]
    rw [← hneg, heq]
    exact abs_add_le _ _
  have hC_le : C * |h ^ 3| ≤ C' * h ^ 3 := by
    rw [abs_pow, abs_of_pos hh_pos]
    exact mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hh_pos.le 3)
  have hbd : h ^ 2 / 3 ≤ (C' + 2 / 9) * h ^ 3 := by linarith
  have hh_small : h ≤ 1 / (6 * (C' + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hh_mul : 6 * (C' + 1) * h ≤ 1 := (le_div_iff₀' (by positivity)).mp hh_small
  have hlt : (C' + 2 / 9) * h ^ 3 < h ^ 2 / 3 := by
    have hsq : 0 < h ^ 2 := pow_pos hh_pos 2
    have h13 : (C' + 2 / 9) * h < 1 / 3 := by nlinarith
    calc
      (C' + 2 / 9) * h ^ 3 = ((C' + 2 / 9) * h) * h ^ 2 := by ring
      _ < (1 / 3) * h ^ 2 := mul_lt_mul_of_pos_right h13 hsq
      _ = h ^ 2 / 3 := by ring
  linarith

/-- Counterexample to the fixed-$w$ order claim for $m = 1$, $w = 2$ on
$y' = y, y(0) = 1$: $G_h(2) - e^h = \frac{1}{2}h + \mathcal{O}(h^2) \notin \mathcal{O}(h^2)$. -/
theorem not_isBigO_sioOperator_fixed_w_m1 :
    ¬ ((fun h : ℝ ↦ sioOperator (fun _ y ↦ y) Real.exp 1 0 h 2 - Real.exp h) =O[𝓝 0]
      fun h ↦ h ^ 2) := by
  intro hbig
  rw [Asymptotics.isBigO_iff] at hbig
  obtain ⟨C, hC⟩ := hbig
  rw [Metric.eventually_nhds_iff] at hC
  obtain ⟨δ, hδ_pos, hδ⟩ := hC
  let C' : ℝ := max C 0
  let h : ℝ := min (δ / 2) (min (1 / 2) (1 / (4 * (C' + 2))))
  have hh_pos : 0 < h := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hh_lt_δ : dist h 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hh_le_one : |h| ≤ 1 := by
    rw [abs_of_pos hh_pos]
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num))
  have h1 := hδ hh_lt_δ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sioOperator_exp_m1_two h] at h1
  have h2 := Real.exp_bound hh_le_one (n := 2) (by decide)
  have hsum : ∑ m ∈ Finset.range 2, h ^ m / (m.factorial : ℝ) = 1 + h := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum, abs_of_pos hh_pos] at h2
  have hcoef : ((2 : ℕ).succ : ℝ) / ((2 : ℕ).factorial * (2 : ℕ)) = 3 / 4 := by norm_num
  rw [hcoef] at h2
  have htri : h / 2 ≤ |1 + (3 / 2 : ℝ) * h - Real.exp h| + |Real.exp h - (1 + h)| := by
    have heq : h / 2 = (1 + (3 / 2 : ℝ) * h - Real.exp h) + (Real.exp h - (1 + h)) := by ring
    have hpos : |h / 2| = h / 2 := abs_of_nonneg (by positivity)
    rw [← hpos, heq]
    exact abs_add_le _ _
  have hC_le : C * |h ^ 2| ≤ C' * h ^ 2 := by
    rw [abs_pow, abs_of_pos hh_pos]
    exact mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hh_pos.le 2)
  have hbd : h / 2 ≤ (C' + 3 / 4) * h ^ 2 := by linarith
  have hh_small : h ≤ 1 / (4 * (C' + 2)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hh_mul : 4 * (C' + 2) * h ≤ 1 := (le_div_iff₀' (by positivity)).mp hh_small
  have hlt : (C' + 3 / 4) * h ^ 2 < h / 2 := by
    have h12 : (C' + 3 / 4) * h < 1 / 2 := by nlinarith
    calc
      (C' + 3 / 4) * h ^ 2 = ((C' + 3 / 4) * h) * h := by ring
      _ < (1 / 2) * h := mul_lt_mul_of_pos_right h12 hh_pos
      _ = h / 2 := by ring
  linarith

/-- Counterexample showing that omitting $(k!)^{-1}$ in the Taylor expansion gives $3$ at
$y(t) = e^t$, $m = 3$, $t_0 = 0$, $t = 1$, whereas $T_2(0, 1) = 5/2$. -/
theorem taylor_m_sub_one_rhs_ne_sioTaylorPoly :
    Real.exp 0 + ∑ k ∈ Finset.Ico 1 3, iteratedDeriv (k - 1) Real.exp 0 * (1 - 0 : ℝ) ^ k ≠
      sioTaylorPoly Real.exp 3 0 1 := by
  have hico : Finset.Ico 1 3 = {1, 2} := by decide
  rw [hico, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  simp only [Nat.sub_self, Nat.reduceSub, Real.exp_zero, sub_zero, one_pow, mul_one,
    sioTaylorPoly_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_exp, Nat.factorial]
  norm_num

/-! ### Section 5 Example 1 (`eq:ex01`): $y' = -y + t + 2$, $y(0) = 2$ -/

/-- Right-hand side of the linear inhomogeneous IVP $f(t, y) = -y + t + 2$. -/
def example1RHS (t y : ℝ) : ℝ := -y + t + 2

/-- Analytic solution of $y' = -y + t + 2, y(0) = 2$: $y_1(t) = t + 1 + e^{-t}$. -/
noncomputable def example1Sol (t : ℝ) : ℝ := t + 1 + Real.exp (-t)

/-- `example1Sol` solves the IVP $y' = -y + t + 2$, $y(0) = 2$ on all of `ℝ`. -/
theorem example1Sol_isIVPSolutionOn :
    IsIVPSolutionOn example1RHS 0 2 Set.univ example1Sol := by
  refine ⟨by norm_num [example1Sol], fun t _ ↦ ?_⟩
  have hd : HasDerivAt example1Sol (1 - Real.exp (-t)) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x + 1) 1 t := (hasDerivAt_id t).add_const 1
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_neg t).exp
    have hadd := h1.fun_add h2
    rw [show (1 - Real.exp (-t) : ℝ) = 1 + Real.exp (-t) * (-1) by ring]
    exact hadd
  have heq : 1 - Real.exp (-t) = example1RHS t (example1Sol t) := by
    simp [example1RHS, example1Sol]; ring
  rw [← heq]
  exact hd.hasDerivWithinAt

private lemma example1RHS_bound (t y : ℝ) (hmem : (t, y) ∈ ivpRectangle 0 2 1 4) :
    |example1RHS t y| ≤ 5 := by
  rw [mem_ivpRectangle_iff] at hmem
  have h1 := abs_sub_le_iff.mp hmem.1
  have h2 := abs_sub_le_iff.mp hmem.2
  simp only [example1RHS]
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private lemma example1RHS_lip (t : ℝ) :
    LipschitzOnWith 1 (example1RHS t) (Icc (2 - 4) (2 + 4)) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro y₁ _ y₂ _
  simp only [example1RHS, Real.dist_eq, NNReal.coe_one, one_mul]
  have heq : (-y₁ + t + 2) - (-y₂ + t + 2) = -(y₁ - y₂) := by ring
  rw [heq, abs_neg]

/-- Derivatives of `example1Sol` at `0` up to order 2 (`y(0) = 2, y'(0) = 0, y''(0) = 1`). -/
lemma iteratedDeriv_example1Sol_zero :
    iteratedDeriv 0 example1Sol 0 = 2 ∧
    iteratedDeriv 1 example1Sol 0 = 0 ∧
    iteratedDeriv 2 example1Sol 0 = 1 := by
  have hd1 : ∀ t : ℝ, deriv example1Sol t = 1 - Real.exp (-t) := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ ↦ x + 1) 1 t := (hasDerivAt_id t).add_const 1
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_neg t).exp
    have hadd := h1.fun_add h2
    rw [show (1 - Real.exp (-t) : ℝ) = 1 + Real.exp (-t) * (-1) by ring]
    exact hadd.deriv
  have hd2 : ∀ t : ℝ, deriv (deriv example1Sol) t = Real.exp (-t) := by
    intro t
    rw [funext hd1]
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (0 - Real.exp (-t) * (-1)) t :=
      (hasDerivAt_const t 1).fun_sub (hasDerivAt_neg t).exp
    simpa using h2.deriv
  refine ⟨by norm_num [example1Sol], ?_, ?_⟩
  · rw [iteratedDeriv_one, hd1 0]; norm_num
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hd2 0]; norm_num

/-- For $y_1(t) = t + 1 + e^{-t}$ and $m = 3$, the Taylor polynomial $T_2(0, t)$ equals
$2 + \frac{t^2}{2}$. -/
theorem sioTaylorPoly_example1Sol (t : ℝ) :
    sioTaylorPoly example1Sol 3 0 t = 2 + t ^ 2 / 2 := by
  obtain ⟨h0, h1, h2⟩ := iteratedDeriv_example1Sol_zero
  simp only [sioTaylorPoly_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, sub_zero, h0, h1, h2, Nat.factorial]
  ring

/-- Closed-form $\mathrm{SIO}(4)$ ($m = 3$) operator for $y' = -y + t + 2, y(0) = 2$:
$G_h(w) = -\frac{h}{4} w + \left(2 + \frac{h}{2} + \frac{h^2}{2} - \frac{h^3}{24}\right)$. -/
theorem sioOperator_example1 (h w : ℝ) :
    sioOperator example1RHS example1Sol 3 0 h w =
      -(h / 4) * w + (2 + h / 2 + h ^ 2 / 2 - h ^ 3 / 24) := by
  by_cases hh : h = 0
  · subst hh; simp [example1Sol]; norm_num
  rw [sioOperator_apply, zero_add]
  have hy0 : example1Sol 0 = 2 := by norm_num [example1Sol]
  rw [hy0]
  let c : ℝ := (w - (2 + h ^ 2 / 2)) / h ^ 3
  have hint_fn : ∀ t : ℝ, example1RHS t (sioSpline example1Sol 3 0 h w t) =
      t + (-1 / 2 : ℝ) * t ^ 2 + (-c) * t ^ 3 := by
    intro t
    simp only [example1RHS, sioSpline_apply, sioCoeff_def, sioTaylorPoly_example1Sol, zero_add,
      sub_zero]
    change -(2 + t ^ 2 / 2 + c * t ^ 3) + t + 2 = t + (-1 / 2 : ℝ) * t ^ 2 + (-c) * t ^ 3
    ring
  have hint : ∫ t in (0 : ℝ)..h, example1RHS t (sioSpline example1Sol 3 0 h w t) =
      ∫ t in (0 : ℝ)..h, (t + (-1 / 2 : ℝ) * t ^ 2 + (-c) * t ^ 3) :=
    intervalIntegral.integral_congr fun t _ ↦ hint_fn t
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 h :=
    continuous_id.intervalIntegrable 0 h
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ (-1 / 2 : ℝ) * t ^ 2) volume 0 h :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 h
  have hi3 : IntervalIntegrable (fun t : ℝ ↦ (-c) * t ^ 3) volume 0 h :=
    (continuous_const.mul (continuous_id.pow 3)).intervalIntegrable 0 h
  rw [hint, intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hp2 : ∫ t in (0 : ℝ)..h, t ^ 2 = h ^ 3 / 3 := by
    rw [integral_zero_pow h 2]
    norm_num
  have hp3 : ∫ t in (0 : ℝ)..h, t ^ 3 = h ^ 4 / 4 := by
    rw [integral_zero_pow h 3]
    norm_num
  rw [integral_zero_id h, hp2, hp3]
  dsimp only [c]
  field_simp [hh]
  ring

/-- Fixed point equation for $y' = -y + t + 2, y(0) = 2$ (`1 + h / 4 ≠ 0`). -/
theorem example1_fixedPoint_iff {h : ℝ} (hh4 : 1 + h / 4 ≠ 0) (w : ℝ) :
    sioOperator example1RHS example1Sol 3 0 h w = w ↔
      w = (2 + h / 2 + h ^ 2 / 2 - h ^ 3 / 24) / (1 + h / 4) := by
  rw [sioOperator_example1 h w]
  have h4 : 4 + h ≠ 0 := by
    intro h0
    apply hh4
    linarith
  constructor
  · intro heq
    have hmul : w * (1 + h / 4) = 2 + h / 2 + h ^ 2 / 2 - h ^ 3 / 24 := by linarith
    exact eq_div_of_mul_eq hh4 hmul
  · rintro rfl
    field_simp [hh4, h4]
    ring

/-- One-step verification for $y' = -y + t + 2, y(0) = 2$ at $h = 0.1$: the unique
$\mathrm{SIO}(4)$ fixed point is $49319 / 24600 \approx 2.00483739837\dots$, matching $y_1(0.1)$ to
within $1.96 \times 10^{-8} < |\tilde{w}_1 - y_1(0.1)| < 1.97 \times 10^{-8}$. -/
theorem example1_fixedPoint_h01_val :
    let wStar : ℝ := 49319 / 24600
    sioOperator example1RHS example1Sol 3 0 (1 / 10) wStar = wStar ∧
    (196 / 10 ^ 10 : ℝ) < |wStar - example1Sol (1 / 10)| ∧
    |wStar - example1Sol (1 / 10)| < (197 / 10 ^ 10 : ℝ) := by
  have hb := Real.exp_bound (x := -(1 / 10 : ℝ)) (by norm_num) (n := 8) (by decide)
  have hsum : ∑ m ∈ Finset.range 8, (-(1 / 10 : ℝ)) ^ m / (m.factorial : ℝ) =
      5067089541 / 5600000000 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  rw [hsum] at hb
  have hbd_num : |(-(1 / 10 : ℝ))| ^ 8 *
      (((8 : ℕ).succ : ℝ) / ((8 : ℕ).factorial * (8 : ℕ))) = 1 / 3584000000000 := by
    norm_num [Nat.factorial]
  rw [hbd_num] at hb
  have hexp_range := abs_sub_le_iff.mp hb
  refine ⟨?_, ?_, ?_⟩
  · rw [example1_fixedPoint_iff (by norm_num)]
    norm_num
  · have hval : (196 / 10 ^ 10 : ℝ) < example1Sol (1 / 10) - 49319 / 24600 := by
      simp only [example1Sol]
      linarith [hexp_range.2]
    have hpos : 0 ≤ example1Sol (1 / 10) - 49319 / 24600 := by linarith
    rw [abs_sub_comm, abs_of_nonneg hpos]
    exact hval
  · simp only [example1Sol]
    rw [abs_lt]
    constructor <;> linarith [hexp_range.1, hexp_range.2]

/-- Joint intended-domain non-vacuity witness for $y' = -y + t + 2, y(0) = 2$ (`m = 3`,
$a = 1, b = 4, K = 1, M = 5, h = 1/2, \alpha = 1/10$): all contraction and asymptotic hypotheses
hold simultaneously, yielding a unique fixed point in $[2 - 4/3, 2 + 4/3]$ and $\mathcal{O}(h^5)$
accuracy. -/
theorem example1_joint_nonvacuity :
    (∃! w, w ∈ Icc ((2 : ℝ) - 4 / 3) (2 + 4 / 3) ∧
      sioOperator example1RHS example1Sol 3 0 (1 / 10) w = w) ∧
    ∃ wTilde : ℝ → ℝ,
      (∀ᶠ h in 𝓝 0, wTilde h ∈ Icc ((2 : ℝ) - 4 / 3) (2 + 4 / 3) ∧
        sioOperator example1RHS example1Sol 3 0 h (wTilde h) = wTilde h) ∧
      ((fun h ↦ wTilde h - example1Sol (0 + h)) =O[𝓝 0] fun h ↦ h ^ 5) := by
  have hy0 : example1Sol 0 = 2 := by norm_num [example1Sol]
  have hf_cont : ContinuousOn (Function.uncurry example1RHS) (ivpRectangle 0 2 1 4) :=
    (((continuous_snd.neg).add continuous_fst).add continuous_const).continuousOn
  have htay : ∀ t, |t - 0| ≤ |1 / 2| → |sioTaylorPoly example1Sol 3 0 t - 2| < (4 : ℝ) / 3 := by
    intro t ht
    rw [sub_zero, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at ht
    rw [sioTaylorPoly_example1Sol, add_sub_cancel_left, abs_div, abs_pow,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have hsq : |t| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht 2
    linarith
  have hsol_ev : ∀ᶠ t in 𝓝 0, HasDerivAt example1Sol (example1RHS t (example1Sol t)) t :=
    Eventually.of_forall fun t ↦
      (example1Sol_isIVPSolutionOn.2 t trivial).hasDerivAt Filter.univ_mem
  have hdiff : ContDiffAt ℝ (3 + 1) example1Sol 0 := by
    have hcd : ContDiff ℝ ⊤ example1Sol := by
      unfold example1Sol
      exact (contDiff_id.add contDiff_const).add (Real.contDiff_exp.comp contDiff_neg)
    exact (hcd.of_le le_top).contDiffAt
  refine ⟨existsUnique_fixedPoint_sioOperator (by norm_num) hy0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) htay hf_cont example1RHS_bound
    (fun t _ ↦ example1RHS_lip t), ?_⟩
  obtain ⟨wTilde, hwTilde⟩ := exists_eventually_fixedPoint_sioOperator (m := 3) (by decide)
    one_pos (by norm_num) hy0 hf_cont example1RHS_bound (fun t _ ↦ example1RHS_lip t)
  exact ⟨wTilde, hwTilde, sioFixedPoint_sub_isBigO (by decide) one_pos (by norm_num) hy0
    hsol_ev hdiff hf_cont (fun t _ ↦ example1RHS_lip t) hwTilde⟩

/-! ### Section 5 Example 2 (`eq:ex02`): $y' = y^2$, $y(0) = 1$ -/

/-- Right-hand side of the Riccati IVP $f(t, y) = y^2$. -/
def example2RHS (_ y : ℝ) : ℝ := y ^ 2

/-- Analytic solution of $y' = y^2, y(0) = 1$ on $(-\infty, 1)$: $y_2(t) = (1 - t)^{-1}$. -/
noncomputable def example2Sol (t : ℝ) : ℝ := (1 - t)⁻¹

/-- `example2Sol` solves the IVP $y' = y^2$, $y(0) = 1$ on `Iio 1`. -/
theorem example2Sol_isIVPSolutionOn :
    IsIVPSolutionOn example2RHS 0 1 (Iio 1) example2Sol := by
  refine ⟨by norm_num [example2Sol], fun t ht ↦ ?_⟩
  have hne : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
  have hd : HasDerivAt example2Sol (example2RHS t (example2Sol t)) t := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hinv := hsub.inv hne
    have hder : example2RHS t (example2Sol t) = -(-1) / (1 - t) ^ 2 := by
      simp only [example2RHS, example2Sol]
      field_simp [hne]
    rw [hder]
    exact hinv
  exact hd.hasDerivWithinAt

private lemma iteratedDeriv_example2Sol {k : ℕ} {t : ℝ} (ht : t < 1) :
    iteratedDeriv k example2Sol t = (k ! : ℝ) / (1 - t) ^ (k + 1) := by
  induction k generalizing t with
  | zero => simp [example2Sol]
  | succ k ih =>
    have hev : iteratedDeriv k example2Sol =ᶠ[𝓝 t] fun x ↦ (k ! : ℝ) / (1 - x) ^ (k + 1) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with x hx
      exact ih hx
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hne : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
    have hpow_ne : (1 - t) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hne
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hpow : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (1 - t) ^ k * (-1)) t :=
      hsub.pow (k + 1)
    have hdiv := hpow.inv hpow_ne |>.const_mul (k ! : ℝ)
    have hd_eq : deriv (fun x : ℝ ↦ (k ! : ℝ) * ((1 - x) ^ (k + 1))⁻¹) t =
        (k ! : ℝ) * (-(((k + 1 : ℕ) : ℝ) * (1 - t) ^ k * (-1)) /
          ((1 - t) ^ (k + 1)) ^ 2) := hdiv.deriv
    have hfn : (fun x : ℝ ↦ (k ! : ℝ) / (1 - x) ^ (k + 1)) =
        fun x : ℝ ↦ (k ! : ℝ) * ((1 - x) ^ (k + 1))⁻¹ := by
      ext x; ring
    rw [hfn, hd_eq, Nat.factorial_succ]
    push_cast
    field_simp [hne]
    ring

/-- For $y_2(t) = (1 - t)^{-1}$ and $m = 3$, the Taylor polynomial $T_2(0, t)$ equals
$1 + t + t^2$. -/
theorem sioTaylorPoly_example2Sol (t : ℝ) :
    sioTaylorPoly example2Sol 3 0 t = 1 + t + t ^ 2 := by
  have h0 : iteratedDeriv 0 example2Sol 0 = 1 := by
    simpa [Nat.factorial] using iteratedDeriv_example2Sol (k := 0) (t := 0) (by norm_num)
  have h1 : iteratedDeriv 1 example2Sol 0 = 1 := by
    simpa [Nat.factorial] using iteratedDeriv_example2Sol (k := 1) (t := 0) (by norm_num)
  have h2 : iteratedDeriv 2 example2Sol 0 = 2 := by
    simpa [Nat.factorial] using iteratedDeriv_example2Sol (k := 2) (t := 0) (by norm_num)
  simp only [sioTaylorPoly_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, sub_zero, h0, h1, h2, Nat.factorial]
  ring

/-- Exact closed-form $\mathrm{SIO}(4)$ ($m = 3$) operator for $y' = y^2, y(0) = 1$, expressing
$1 + \int_0^h (1 + t + t^2 + s_3 t^3)^2\,dt$ as a polynomial in $h$ and
$s_3 = (w - 1 - h - h^2) / h^3$. -/
theorem sioOperator_example2 (h w : ℝ) :
    let s : ℝ := (w - (1 + h + h ^ 2)) / h ^ 3
    sioOperator example2RHS example2Sol 3 0 h w =
      1 + h + h ^ 2 + h ^ 3 + (2 / 4 * s + 1 / 2) * h ^ 4 +
        (2 / 5 * s + 1 / 5) * h ^ 5 + (2 / 6 * s) * h ^ 6 + s ^ 2 / 7 * h ^ 7 := by
  intro s
  by_cases h = 0
  · simp_all [example2Sol]
  rw [sioOperator_apply, zero_add]
  have hy0 : example2Sol 0 = 1 := by norm_num [example2Sol]
  rw [hy0]
  have hsp : ∀ t : ℝ, example2RHS t (sioSpline example2Sol 3 0 h w t) =
      1 + 2 * t + 3 * t ^ 2 + (2 * s + 2) * t ^ 3 + (2 * s + 1) * t ^ 4 +
        (2 * s) * t ^ 5 + s ^ 2 * t ^ 6 := by
    intro t
    simp only [example2RHS, sioSpline_apply, sioCoeff_def, sioTaylorPoly_example2Sol, zero_add,
      sub_zero]
    change (1 + t + t ^ 2 + s * t ^ 3) ^ 2 = _
    ring
  have hint : ∫ t in (0 : ℝ)..h, example2RHS t (sioSpline example2Sol 3 0 h w t) =
      ∫ t in (0 : ℝ)..h, (1 + 2 * t + 3 * t ^ 2 + (2 * s + 2) * t ^ 3 +
        (2 * s + 1) * t ^ 4 + (2 * s) * t ^ 5 + s ^ 2 * t ^ 6) :=
    intervalIntegral.integral_congr fun t _ ↦ hsp t
  have hc0 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 h :=
    continuous_const.intervalIntegrable 0 h
  have hc1 : IntervalIntegrable (fun t : ℝ ↦ (2 : ℝ) * t) volume 0 h :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 h
  have hc2 : IntervalIntegrable (fun t : ℝ ↦ (3 : ℝ) * t ^ 2) volume 0 h :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 h
  have hc3 : IntervalIntegrable (fun t : ℝ ↦ (2 * s + 2) * t ^ 3) volume 0 h :=
    (continuous_const.mul (continuous_id.pow 3)).intervalIntegrable 0 h
  have hc4 : IntervalIntegrable (fun t : ℝ ↦ (2 * s + 1) * t ^ 4) volume 0 h :=
    (continuous_const.mul (continuous_id.pow 4)).intervalIntegrable 0 h
  have hc5 : IntervalIntegrable (fun t : ℝ ↦ (2 * s) * t ^ 5) volume 0 h :=
    (continuous_const.mul (continuous_id.pow 5)).intervalIntegrable 0 h
  have hc6 : IntervalIntegrable (fun t : ℝ ↦ s ^ 2 * t ^ 6) volume 0 h :=
    (continuous_const.mul (continuous_id.pow 6)).intervalIntegrable 0 h
  rw [hint,
    intervalIntegral.integral_add ((((hc0.add hc1).add hc2).add hc3).add hc4 |>.add hc5) hc6,
    intervalIntegral.integral_add ((((hc0.add hc1).add hc2).add hc3).add hc4) hc5,
    intervalIntegral.integral_add (((hc0.add hc1).add hc2).add hc3) hc4,
    intervalIntegral.integral_add ((hc0.add hc1).add hc2) hc3,
    intervalIntegral.integral_add (hc0.add hc1) hc2,
    intervalIntegral.integral_add hc0 hc1,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hp2 : ∫ t in (0 : ℝ)..h, t ^ 2 = h ^ 3 / 3 := by
    rw [integral_zero_pow h 2]
    norm_num
  have hp3 : ∫ t in (0 : ℝ)..h, t ^ 3 = h ^ 4 / 4 := by
    rw [integral_zero_pow h 3]
    norm_num
  have hp4 : ∫ t in (0 : ℝ)..h, t ^ 4 = h ^ 5 / 5 := by
    rw [integral_zero_pow h 4]
    norm_num
  have hp5 : ∫ t in (0 : ℝ)..h, t ^ 5 = h ^ 6 / 6 := by
    rw [integral_zero_pow h 5]
    norm_num
  have hp6 : ∫ t in (0 : ℝ)..h, t ^ 6 = h ^ 7 / 7 := by
    rw [integral_zero_pow h 6]
    norm_num
  rw [integral_zero_id h, hp2, hp3, hp4, hp5, hp6]
  ring

/-- Joint intended-domain non-vacuity witness for $y' = y^2, y(0) = 1$ (`m = 3`,
$a = 1/2, b = 2, K = 6, M = 9, h = 1/4, \alpha = 1/20$): all contraction and asymptotic
hypotheses hold simultaneously, yielding a unique fixed point in $[1 - 2/3, 1 + 2/3]$ and
$\mathcal{O}(h^5)$ accuracy. -/
theorem example2_joint_nonvacuity :
    (∃! w, w ∈ Icc ((1 : ℝ) - 2 / 3) (1 + 2 / 3) ∧
      sioOperator example2RHS example2Sol 3 0 (1 / 20) w = w) ∧
    ∃ wTilde : ℝ → ℝ,
      (∀ᶠ h in 𝓝 0, wTilde h ∈ Icc ((1 : ℝ) - 2 / 3) (1 + 2 / 3) ∧
        sioOperator example2RHS example2Sol 3 0 h (wTilde h) = wTilde h) ∧
      ((fun h ↦ wTilde h - example2Sol (0 + h)) =O[𝓝 0] fun h ↦ h ^ 5) := by
  have hy0 : example2Sol 0 = 1 := by norm_num [example2Sol]
  have hf_cont : ContinuousOn (Function.uncurry example2RHS) (ivpRectangle 0 1 (1 / 2) 2) :=
    (continuous_snd.pow 2).continuousOn
  have hf_bd : ∀ t y, (t, y) ∈ ivpRectangle 0 1 (1 / 2) 2 → |example2RHS t y| ≤ 9 := by
    intro t y hmem
    rw [mem_ivpRectangle_iff] at hmem
    have h2 := abs_sub_le_iff.mp hmem.2
    simp only [example2RHS, abs_pow]
    have hy_abs : |y| ≤ 3 := abs_le.mpr ⟨by linarith [h2.1, h2.2], by linarith [h2.1, h2.2]⟩
    nlinarith [abs_nonneg y]
  have hf_lip : ∀ t, |t - 0| ≤ 1 / 2 →
      LipschitzOnWith 6 (example2RHS t) (Icc (1 - 2) (1 + 2)) := by
    intro t _
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro y₁ hy₁ y₂ hy₂
    simp only [example2RHS, Real.dist_eq, NNReal.coe_ofNat]
    have hfac : y₁ ^ 2 - y₂ ^ 2 = (y₁ + y₂) * (y₁ - y₂) := by ring
    rw [hfac, abs_mul]
    have hsum : |y₁ + y₂| ≤ 6 := abs_le.mpr ⟨by linarith [hy₁.1, hy₂.1], by linarith [hy₁.2, hy₂.2]⟩
    exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
  have htay : ∀ t, |t - 0| ≤ |1 / 4| → |sioTaylorPoly example2Sol 3 0 t - 1| < (2 : ℝ) / 3 := by
    intro t ht
    rw [sub_zero, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num] at ht
    rw [sioTaylorPoly_example2Sol, show 1 + t + t ^ 2 - 1 = t + t ^ 2 by ring]
    have htri : |t + t ^ 2| ≤ |t| + |t| ^ 2 :=
      (abs_add_le t (t ^ 2)).trans_eq (by rw [abs_pow])
    have hsq : |t| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht 2
    linarith
  have hsol_ev : ∀ᶠ t in 𝓝 0, HasDerivAt example2Sol (example2RHS t (example2Sol t)) t := by
    filter_upwards [isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    exact ((example2Sol_isIVPSolutionOn.2 t ht).mono (by intro x hx; exact hx)).hasDerivAt
      (isOpen_Iio.mem_nhds ht)
  have hdiff : ContDiffAt ℝ (3 + 1) example2Sol 0 := by
    have hsub : ContDiffAt ℝ (3 + 1) (fun x : ℝ ↦ 1 - x) 0 :=
      contDiffAt_const.sub contDiffAt_id
    exact hsub.inv (by norm_num)
  refine ⟨existsUnique_fixedPoint_sioOperator (by norm_num) hy0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) htay hf_cont hf_bd hf_lip, ?_⟩
  obtain ⟨wTilde, hwTilde⟩ := exists_eventually_fixedPoint_sioOperator (m := 3) (by decide)
    (by norm_num) (by norm_num) hy0 hf_cont hf_bd hf_lip
  exact ⟨wTilde, hwTilde, sioFixedPoint_sub_isBigO (by decide) (by norm_num) (by norm_num) hy0
    hsol_ev hdiff hf_cont hf_lip hwTilde⟩

/-! ### Section 5 Example 3 (`eq:ex03`): $y' = \frac{1}{3y^2}$, $y(0) = 1$ -/

/-- Right-hand side of the nonlinear IVP $f(t, y) = (3 y^2)^{-1}$. -/
noncomputable def example3RHS (_ y : ℝ) : ℝ := (3 * y ^ 2)⁻¹

/-- Analytic solution of $y' = (3y^2)^{-1}, y(0) = 1$ on $(-1, \infty)$:
$y_3(t) = (t + 1)^{1/3}$. -/
noncomputable def example3Sol (t : ℝ) : ℝ := (t + 1) ^ ((1 : ℝ) / 3)

private lemma hasDerivAt_example3Sol {t : ℝ} (ht : -1 < t) :
    HasDerivAt example3Sol ((1 / 3 : ℝ) * (t + 1) ^ ((-2 : ℝ) / 3)) t := by
  have hpos : 0 < t + 1 := by linarith
  have hbase : HasDerivAt (fun x : ℝ ↦ x + 1) 1 t := (hasDerivAt_id t).add_const 1
  have hrpow := hbase.rpow_const (p := (1 / 3 : ℝ)) (Or.inl hpos.ne')
  unfold example3Sol
  convert hrpow using 1
  norm_num

/-- `example3Sol` solves the IVP $y' = \frac{1}{3y^2}$, $y(0) = 1$ on `Ioi (-1)`. -/
theorem example3Sol_isIVPSolutionOn :
    IsIVPSolutionOn example3RHS 0 1 (Ioi (-1)) example3Sol := by
  refine ⟨by norm_num [example3Sol], fun t ht ↦ ?_⟩
  have hpos : 0 < t + 1 := by linarith [Set.mem_Ioi.mp ht]
  have hd := hasDerivAt_example3Sol (Set.mem_Ioi.mp ht)
  have heq : (1 / 3 : ℝ) * (t + 1) ^ ((-2 : ℝ) / 3) = example3RHS t (example3Sol t) := by
    simp only [example3RHS, example3Sol]
    have hsq : ((t + 1) ^ ((1 : ℝ) / 3)) ^ 2 = (t + 1) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast ((t + 1) ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul hpos.le]
      norm_num
    rw [hsq, mul_inv, ← Real.rpow_neg hpos.le]
    ring_nf
  rw [← heq]
  exact hd.hasDerivWithinAt

/-- For $y_3(t) = (t + 1)^{1/3}$ and $m = 3$, the Taylor polynomial $T_2(0, t)$ equals
$1 + \frac{t}{3} - \frac{t^2}{9}$. -/
theorem sioTaylorPoly_example3Sol (t : ℝ) :
    sioTaylorPoly example3Sol 3 0 t = 1 + t / 3 - t ^ 2 / 9 := by
  have h0 : iteratedDeriv 0 example3Sol 0 = 1 := by
    norm_num [example3Sol]
  have hev : deriv example3Sol =ᶠ[𝓝 0] fun x : ℝ ↦ (1 / 3 : ℝ) * (x + 1) ^ ((-2 : ℝ) / 3) := by
    filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (-1 : ℝ) < 0)] with x hx
    exact (hasDerivAt_example3Sol hx).deriv
  have h1 : iteratedDeriv 1 example3Sol 0 = 1 / 3 := by
    rw [iteratedDeriv_one, hev.eq_of_nhds]
    norm_num
  have h2 : iteratedDeriv 2 example3Sol 0 = -2 / 9 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
    have hbase : HasDerivAt (fun x : ℝ ↦ x + 1) 1 0 := (hasDerivAt_id 0).add_const 1
    have hrpow := (hbase.rpow_const (p := (-2 / 3 : ℝ))
      (Or.inl (by norm_num : (0 : ℝ) + 1 ≠ 0))).const_mul (1 / 3 : ℝ)
    rw [hrpow.deriv]
    norm_num
  simp only [sioTaylorPoly_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, sub_zero, h0, h1, h2, Nat.factorial]
  ring

/-- Joint intended-domain non-vacuity witness for $y' = (3y^2)^{-1}, y(0) = 1$ (`m = 3`,
$a = 1/2, b = 1/2, K = 16, M = 4/3, h = 1/4, \alpha = 1/10$): all contraction and asymptotic
hypotheses hold simultaneously, yielding a unique fixed point in $[5/6, 7/6]$ and
$\mathcal{O}(h^5)$ accuracy. -/
theorem example3_joint_nonvacuity :
    (∃! w, w ∈ Icc ((1 : ℝ) - (1 / 2) / 3) (1 + (1 / 2) / 3) ∧
      sioOperator example3RHS example3Sol 3 0 (1 / 10) w = w) ∧
    ∃ wTilde : ℝ → ℝ,
      (∀ᶠ h in 𝓝 0, wTilde h ∈ Icc ((1 : ℝ) - (1 / 2) / 3) (1 + (1 / 2) / 3) ∧
        sioOperator example3RHS example3Sol 3 0 h (wTilde h) = wTilde h) ∧
      ((fun h ↦ wTilde h - example3Sol (0 + h)) =O[𝓝 0] fun h ↦ h ^ 5) := by
  have hy0 : example3Sol 0 = 1 := by norm_num [example3Sol]
  have hf_cont :
      ContinuousOn (Function.uncurry example3RHS) (ivpRectangle 0 1 (1 / 2) (1 / 2)) := by
    intro p hp
    rw [mem_ivpRectangle_iff] at hp
    have h2 := abs_sub_le_iff.mp hp.2
    have hpos : 0 < p.2 := by linarith [h2.1, h2.2]
    have hden : 3 * p.2 ^ 2 ≠ 0 := by positivity
    exact ((continuousAt_const.mul (continuousAt_snd.pow 2)).inv₀ hden).continuousWithinAt
  have hf_bd : ∀ t y, (t, y) ∈ ivpRectangle 0 1 (1 / 2) (1 / 2) →
      |example3RHS t y| ≤ 4 / 3 := by
    intro t y hmem
    rw [mem_ivpRectangle_iff] at hmem
    have h2 := abs_sub_le_iff.mp hmem.2
    have hy_ge : (1 / 2 : ℝ) ≤ y := by linarith [h2.2]
    simp only [example3RHS]
    rw [abs_of_nonneg (by positivity)]
    have hden : 3 / 4 ≤ 3 * y ^ 2 := by nlinarith
    exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by linarith)
  have hf_lip : ∀ t, |t - 0| ≤ 1 / 2 →
      LipschitzOnWith 16 (example3RHS t) (Icc (1 - 1 / 2) (1 + 1 / 2)) := by
    intro t _
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro y₁ hy₁ y₂ hy₂
    simp only [example3RHS, Real.dist_eq, NNReal.coe_ofNat]
    have hy1_pos : (1 / 2 : ℝ) ≤ y₁ := by linarith [hy₁.1]
    have hy2_pos : (1 / 2 : ℝ) ≤ y₂ := by linarith [hy₂.1]
    have hden_pos : 0 < 3 * y₁ ^ 2 * y₂ ^ 2 := by positivity
    have heq : (3 * y₁ ^ 2)⁻¹ - (3 * y₂ ^ 2)⁻¹ = (y₂ + y₁) * (y₂ - y₁) / (3 * y₁ ^ 2 * y₂ ^ 2) := by
      field_simp
      ring
    rw [heq, abs_div, abs_mul, abs_of_pos hden_pos, abs_sub_comm y₂ y₁]
    have hsum : |y₂ + y₁| ≤ 3 := abs_le.mpr ⟨by linarith [hy₁.1, hy₂.1], by linarith [hy₁.2, hy₂.2]⟩
    have hden_ge : (3 / 16 : ℝ) ≤ 3 * y₁ ^ 2 * y₂ ^ 2 := by
      have hsq1 : (1 / 4 : ℝ) ≤ y₁ ^ 2 := by nlinarith
      have hsq2 : (1 / 4 : ℝ) ≤ y₂ ^ 2 := by nlinarith
      nlinarith
    rw [div_le_iff₀ hden_pos]
    calc
      |y₂ + y₁| * |y₁ - y₂| ≤ 3 * |y₁ - y₂| := mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
      _ = 16 * (3 / 16 : ℝ) * |y₁ - y₂| := by ring
      _ ≤ 16 * (3 * y₁ ^ 2 * y₂ ^ 2) * |y₁ - y₂| := by
            gcongr
      _ = 16 * |y₁ - y₂| * (3 * y₁ ^ 2 * y₂ ^ 2) := by ring
  have htay : ∀ t, |t - 0| ≤ |1 / 4| →
      |sioTaylorPoly example3Sol 3 0 t - 1| < (1 / 2 : ℝ) / 3 := by
    intro t ht
    rw [sub_zero, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num] at ht
    rw [sioTaylorPoly_example3Sol, show 1 + t / 3 - t ^ 2 / 9 - 1 = t / 3 - t ^ 2 / 9 by ring]
    have htri : |t / 3 - t ^ 2 / 9| ≤ |t| / 3 + |t| ^ 2 / 9 := by
      calc
        |t / 3 - t ^ 2 / 9| ≤ |t / 3| + |t ^ 2 / 9| := abs_sub _ _
        _ = |t| / 3 + |t| ^ 2 / 9 := by rw [abs_div, abs_div, abs_pow]; norm_num
    have hsq : |t| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht 2
    linarith
  have hsol_ev : ∀ᶠ t in 𝓝 0, HasDerivAt example3Sol (example3RHS t (example3Sol t)) t := by
    filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
    exact (example3Sol_isIVPSolutionOn.2 t ht).hasDerivAt (isOpen_Ioi.mem_nhds ht)
  have hdiff : ContDiffAt ℝ (3 + 1) example3Sol 0 := by
    have hbase : ContDiffAt ℝ (3 + 1) (fun x : ℝ ↦ x + 1) 0 :=
      contDiffAt_id.add contDiffAt_const
    exact hbase.rpow_const_of_ne (by norm_num : (0 : ℝ) + 1 ≠ 0)
  refine ⟨existsUnique_fixedPoint_sioOperator (by norm_num) hy0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) htay hf_cont hf_bd hf_lip, ?_⟩
  obtain ⟨wTilde, hwTilde⟩ := exists_eventually_fixedPoint_sioOperator (m := 3) (by decide)
    (by norm_num) (by norm_num) hy0 hf_cont hf_bd hf_lip
  exact ⟨wTilde, hwTilde, sioFixedPoint_sub_isBigO (by decide) (by norm_num) (by norm_num) hy0
    hsol_ev hdiff hf_cont hf_lip hwTilde⟩

/-! ### Additional Order-Analysis, Implicit-Orbit, and Inner-Picard Instantiations -/

/-- Instantiation of `sioOperator_sub_isBigO_of_coeff_isBigO` on $y' = -y + t + 2, y(0) = 2$
(`m = 3`) using the polynomial predictor $w(h) = 2 + h^2 / 2$, achieving $\mathcal{O}(h^4)$
one-step accuracy. -/
theorem example1_sioOperator_sub_isBigO :
    (fun h ↦ sioOperator example1RHS example1Sol 3 0 h (2 + h ^ 2 / 2) - example1Sol h) =O[𝓝 0]
      fun h ↦ h ^ 4 := by
  have hy0 : example1Sol 0 = 2 := by norm_num [example1Sol]
  have hf_cont : ContinuousOn (Function.uncurry example1RHS) (ivpRectangle 0 2 1 4) :=
    (((continuous_snd.neg).add continuous_fst).add continuous_const).continuousOn
  have hsol_ev : ∀ᶠ t in 𝓝 0, HasDerivAt example1Sol (example1RHS t (example1Sol t)) t :=
    Eventually.of_forall fun t ↦
      (example1Sol_isIVPSolutionOn.2 t trivial).hasDerivAt Filter.univ_mem
  have hdiff : ContDiffAt ℝ 3 example1Sol 0 := by
    have hcd : ContDiff ℝ ⊤ example1Sol := by
      unfold example1Sol
      exact (contDiff_id.add contDiff_const).add (Real.contDiff_exp.comp contDiff_neg)
    exact (hcd.of_le le_top).contDiffAt
  have hw_mem : ∀ᶠ h in 𝓝 0, (2 + h ^ 2 / 2) ∈ Icc ((2 : ℝ) - 4 / 3) (2 + 4 / 3) := by
    filter_upwards [Metric.ball_mem_nhds 0 (one_pos)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hsq : h ^ 2 ≤ 1 := by nlinarith [abs_nonneg h, sq_abs h]
    constructor <;> linarith [sq_nonneg h]
  have hsm : (fun h ↦ sioCoeff example1Sol 3 0 h (2 + h ^ 2 / 2)) =O[𝓝[≠] 0]
      fun _ ↦ (1 : ℝ) := by
    have hzero : (fun h ↦ sioCoeff example1Sol 3 0 h (2 + h ^ 2 / 2)) = 0 := by
      ext h
      simp only [sioCoeff_def, zero_add, sioTaylorPoly_example1Sol, sub_self, zero_div]
      rfl
    rw [hzero]
    exact Asymptotics.isBigO_zero _ _
  simpa only [zero_add] using sioOperator_sub_isBigO_of_coeff_isBigO (by decide : 1 ≤ 3)
    one_pos (by norm_num) hy0 hsol_ev hdiff hf_cont (fun t _ ↦ example1RHS_lip t) hw_mem hsm

/-- Instantiation of `iterate_sioOperator_sub_isBigO` on $y' = -y + t + 2, y(0) = 2$
(`m = 3`, `n = 5` Picard iterates from $w_0 = 2$), achieving $\mathcal{O}(h^5)$ accuracy. -/
theorem example1_iterate_sioOperator_sub_isBigO :
    (fun h ↦ (sioOperator example1RHS example1Sol 3 0 h)^[5] 2 - example1Sol h) =O[𝓝 0]
      fun h ↦ h ^ 5 := by
  have hy0 : example1Sol 0 = 2 := by norm_num [example1Sol]
  have hf_cont : ContinuousOn (Function.uncurry example1RHS) (ivpRectangle 0 2 1 4) :=
    (((continuous_snd.neg).add continuous_fst).add continuous_const).continuousOn
  have hsol_ev : ∀ᶠ t in 𝓝 0, HasDerivAt example1Sol (example1RHS t (example1Sol t)) t :=
    Eventually.of_forall fun t ↦
      (example1Sol_isIVPSolutionOn.2 t trivial).hasDerivAt Filter.univ_mem
  have hdiff : ContDiffAt ℝ (3 + 1) example1Sol 0 := by
    have hcd : ContDiff ℝ ⊤ example1Sol := by
      unfold example1Sol
      exact (contDiff_id.add contDiff_const).add (Real.contDiff_exp.comp contDiff_neg)
    exact (hcd.of_le le_top).contDiffAt
  have hw₀ : ∀ᶠ _h in 𝓝 (0 : ℝ), (2 : ℝ) ∈ Icc ((2 : ℝ) - 4 / 3) (2 + 4 / 3) :=
    Eventually.of_forall fun _ ↦ by constructor <;> norm_num
  simpa only [zero_add] using iterate_sioOperator_sub_isBigO (by decide : 1 ≤ 3) (by decide)
    one_pos (by norm_num) hy0 hsol_ev hdiff hf_cont example1RHS_bound
    (fun t _ ↦ example1RHS_lip t) hw₀

/-- Canonical step operator equality, one-step implicit orbit membership, and geometric inner
Picard convergence (`norm_sioInnerIter_sub_fixedPoint_le`, rate `(1/40)^ell`) on
$y' = -y + t + 2, y(0) = 2$ at step size $h = 1/10$. -/
theorem example1_stepOperator_and_innerIter :
    let wStar : ℝ := 49319 / 24600
    (∀ h w, sioStepOperator example1RHS 3 0 h 2 w =
      sioOperator example1RHS example1Sol 3 0 h w) ∧
    IsSIOImplicitOrbit example1RHS 3 0 2 (1 / 10) 1 (fun i ↦ if i = 0 then 2 else wStar) ∧
    ∀ ell : ℕ, |sioInnerIter example1RHS 3 0 (1 / 10) 2 ell - wStar| ≤
      (1 / 40 : ℝ) ^ ell * |2 - wStar| := by
  have hy0 : example1Sol 0 = 2 := by norm_num [example1Sol]
  have hsol_ev : ∀ᶠ t in 𝓝 0, HasDerivAt example1Sol (example1RHS t (example1Sol t)) t :=
    Eventually.of_forall fun t ↦
      (example1Sol_isIVPSolutionOn.2 t trivial).hasDerivAt Filter.univ_mem
  have hf_diff : ContDiffAt ℝ 3 (Function.uncurry example1RHS) (0, example1Sol 0) := by
    have hcd : ContDiff ℝ ⊤ (Function.uncurry example1RHS) :=
      ((contDiff_snd.neg).add contDiff_fst).add contDiff_const
    exact (hcd.of_le le_top).contDiffAt
  have hstep : ∀ h w, sioStepOperator example1RHS 3 0 h 2 w =
      sioOperator example1RHS example1Sol 3 0 h w := by
    intro h w
    simpa only [hy0] using sioStepOperator_eq_sioOperator hsol_ev hf_diff h w
  have hfp_step : sioStepOperator example1RHS 3 0 (1 / 10) 2 (49319 / 24600) = 49319 / 24600 := by
    rw [hstep]
    exact example1_fixedPoint_h01_val.1
  have horbit : IsSIOImplicitOrbit example1RHS 3 0 2 (1 / 10) 1
      (fun i ↦ if i = 0 then 2 else 49319 / 24600) := by
    refine ⟨by simp, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    simpa using hfp_step
  have hf_cont : ContinuousOn (Function.uncurry example1RHS) (ivpRectangle 0 2 1 4) :=
    (((continuous_snd.neg).add continuous_fst).add continuous_const).continuousOn
  have htaylor : ∀ t : ℝ, |t - 0| ≤ |1 / 2| →
      |sioJetTaylorPoly (fun k ↦ sioODEJet example1RHS k 0 2) 3 0 t - 2| < (4 : ℝ) / 3 := by
    intro t ht
    have hpoly : sioJetTaylorPoly (fun k ↦ sioODEJet example1RHS k 0 2) 3 0 t =
        sioTaylorPoly example1Sol 3 0 t := by
      simp only [sioJetTaylorPoly_apply, sioTaylorPoly_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk3 : k ≤ 3 := (Finset.mem_range.mp hk).le
      rw [← hy0, sioODEJet_eq_iteratedDeriv hk3 hsol_ev hf_diff]
    rw [hpoly, sioTaylorPoly_example1Sol, add_sub_cancel_left, abs_div, abs_pow,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    rw [sub_zero, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at ht
    have hsq : |t| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht 2
    linarith
  have hwStar_mem : (49319 / 24600 : ℝ) ∈ Icc ((2 : ℝ) - 4 / 3) (2 + 4 / 3) := by
    constructor <;> norm_num
  have hconv : ∀ ell : ℕ, |sioInnerIter example1RHS 3 0 (1 / 10) 2 ell - 49319 / 24600| ≤
      (1 / 40 : ℝ) ^ ell * |2 - 49319 / 24600| := by
    intro ell
    have hle := norm_sioInnerIter_sub_fixedPoint_le (m := 3) (by decide) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) htaylor hf_cont example1RHS_bound
      (fun t _ ↦ example1RHS_lip t) hwStar_mem hfp_step ell
    have hrate : ((1 : NNReal) : ℝ) * |(1 / 10 : ℝ)| / (((3 : ℕ) : ℝ) + 1) = 1 / 40 := by
      norm_num
    rwa [hrate] at hle
  exact ⟨hstep, horbit, hconv⟩

/-- Concrete multi-step implicit orbit and linear stability witness for $y' = -y, y(0) = 1$
with $m = 1$ ($\mathrm{SIO}(2)$) and $h = 1$: the iterates $(1/3)^i$ form a genuine
`IsSIOImplicitOrbit` and decay to zero (`‖R₁(-1)‖ = 1/3 < 1`). -/
theorem linear_re_implicitOrbit_example :
    IsSIOImplicitOrbit (fun _ y ↦ (-1 : ℝ) * y) 1 0 1 1 10 (fun i ↦ (1 / 3 : ℝ) ^ i) ∧
    Filter.Tendsto (fun i : ℕ ↦ sioLinearFixedIterate (-1 : ℂ) 1 (1 : ℂ) 1 i)
      Filter.atTop (𝓝 0) := by
  have horb := isSIOImplicitOrbit_linear_re (-1 : ℝ) 1 0 1 one_ne_zero (by norm_num) 10
  have hval :
      (fun i : ℕ ↦ (sioLinearFixedIterate ((-1 : ℝ) : ℂ) 1 ((1 : ℝ) : ℂ) 1 i).re) =
        fun i : ℕ ↦ (1 / 3 : ℝ) ^ i := by
    ext i
    rw [sioLinearFixedIterate_one_eq]
    have hbase :
        (2 + ((-1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) / (2 - ((-1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) =
          ((1 / 3 : ℝ) : ℂ) := by norm_num
    rw [hbase, Complex.ofReal_one, one_mul, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hval] at horb
  have hstab := (sioLinearStability_iff (-1 : ℂ) 1 one_ne_zero one_ne_zero (by norm_num)).mpr ?_
  · exact ⟨horb, hstab⟩
  · rw [sioAmplification_one_eq]
    have hnorm : ‖(2 + (-1 : ℂ) * ((1 : ℝ) : ℂ)) / (2 - (-1 : ℂ) * ((1 : ℝ) : ℂ))‖ = 1 / 3 := by
      have heq : (2 + (-1 : ℂ) * ((1 : ℝ) : ℂ)) / (2 - (-1 : ℂ) * ((1 : ℝ) : ℂ)) =
          ((1 / 3 : ℝ) : ℂ) := by norm_num
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    linarith

end Papers.arxiv_2409_20369

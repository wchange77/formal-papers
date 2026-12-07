module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelia Nedich, Tatiana Tatarenko, "Huber
   Loss-Based Penalty Approach to Problems with Linear Constraints", arXiv:2311.00874 (v1),
   https://arxiv.org/abs/2311.00874. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2311_00874.IterateBounds

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Admissible Parameter Schedules and Convergence Rate in the Merely Convex Case

Polynomial-logarithmic penalty and stepsize schedules, truncated weighted ergodic iterate averages,
preliminary expected optimality/feasibility bounds, and the expected objective residual convergence
rate in the merely convex ($\mu = 0$) regime on `EuclideanSpace ℝ (Fin n)` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2311_00874.convexStepSeq`, `Papers.arxiv_2311_00874.convexPenSeq`,
  `Papers.arxiv_2311_00874.convexSmoothSeq`, `Papers.arxiv_2311_00874.lem_parameters_exact`,
  `Papers.arxiv_2311_00874.lem_parameters_isTheta`,
  `Papers.arxiv_2311_00874.lem_parameters_bigO_counterexample`: canonical parameter sequences,
  schedule admissibility, cumulative stepsize lower bound, $O(1)$ partial sums, and bare-$O(\cdot)$
  counterexample.
- `Papers.arxiv_2311_00874.truncWeightedAvg`,
  `Papers.arxiv_2311_00874.weightedAvg_eq_convex_comb_truncWeightedAvg`: truncated weighted
  averages and convex-combination decomposition of `weightedAvg`.
- `Papers.arxiv_2311_00874.convexRateNoise`, `Papers.arxiv_2311_00874.lem_prel_est`:
  per-step noise sequence $\beta_k$ and preliminary expected suboptimality/infeasibility bounds.
- `Papers.arxiv_2311_00874.prop_converg_rate`,
  `Papers.arxiv_2311_00874.prop_converg_rate_isTheta`,
  `Papers.arxiv_2311_00874.prop_converg_rate_near_inv_sqrt`,
  `Papers.arxiv_2311_00874.prop_converg_rate_bigO_counterexample`:
  $O((\ln t)^{1/2 + 3g/2} / t^{1 - c})$ expected objective residual rate, near-$t^{-1/2}$
  corollary, and bare-$O(\cdot)$ counterexample.

## Source correspondence

Corresponds to `final_revised2.tex` (`arXiv:2311.00874v1`):
- Parameter schedule (Lemma 9, lines 1056–1084): `convexStepSeq`, `convexPenSeq`,
  `convexSmoothSeq`, `lem_parameters_exact`, `lem_parameters_isTheta`,
  `lem_parameters_bigO_counterexample`.
- Truncated weighted averages (Section 4.3.1, lines 1238–1251):
  `truncWeightedAvg`, `weightedAvg_eq_convex_comb_truncWeightedAvg`.
- Preliminary expected estimates (Lemma 12, lines 1254–1372): `convexRateNoise`,
  `lem_prel_est`.
- Merely convex convergence rate (Proposition 4, lines 1406–1449):
  `prop_converg_rate`, `prop_converg_rate_isTheta`, `prop_converg_rate_near_inv_sqrt`,
  `prop_converg_rate_bigO_counterexample`.

## Formalization notes

1. In Lemma 9 (line 1058) and Proposition 4 (line 1408) of `arXiv:2311.00874v1`, upper-only
   $O(\cdot)$ bounds are written for $s_k, \gamma_k, \delta_k$, whereas the proofs (lines 1065–1083
   and 1419–1444) use the exact schedule (`lem_parameters_exact`, `prop_converg_rate`) or
   $\Theta(\cdot)$ bounds on $s_k, \gamma_k$ with monotone $\gamma_k \le \gamma_{k+1}$
   (`lem_parameters_isTheta`, `prop_converg_rate_isTheta`). Bare $O(\cdot)$ bounds admit
   $\gamma_k = 1$ and $s_k = 2^{-k}$ or $4^{-k}$, refuting both claims
   (`lem_parameters_bigO_counterexample`, `prop_converg_rate_bigO_counterexample`).
2. In the truncated weighted average displays (Section 4.3.1, lines 1239–1249), writing
   $\sum_{k=\tau}^t$ with normalizer $(S_t - S_\tau)^{-1}$ double-counts $k = \tau$ and divides by
   zero at $t = \tau$; indexing the tail over $\tau + 1 \le k \le t$ for $\tau < t$ yields the
   exact convex combination (`weightedAvg_eq_convex_comb_truncWeightedAvg`), while `lem_prel_est`
   holds for all $t \ge k_1$.
-/

public section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2311_00874

/-! ### 1. Polynomial-logarithmic parameter schedules (`lem:parameters`) -/

/-- Canonical stepsize sequence $s_k = 1 / (k^c (\ln(k + 1))^{(1 + 3g)/2})$. -/
noncomputable def convexStepSeq (c g : ℝ) (k : ℕ) : ℝ :=
  1 / ((k : ℝ) ^ c * (Real.log ((k : ℝ) + 1)) ^ ((1 + 3 * g) / 2))
/-- Unapplied definitional unfolding of `convexStepSeq`. -/
theorem convexStepSeq_def (c g : ℝ) : convexStepSeq c g =
    fun k : ℕ ↦ 1 / ((k : ℝ) ^ c * (Real.log ((k : ℝ) + 1)) ^ ((1 + 3 * g) / 2)) := by rfl
@[simp] theorem convexStepSeq_apply (c g : ℝ) (k : ℕ) : convexStepSeq c g k =
    1 / ((k : ℝ) ^ c * (Real.log ((k : ℝ) + 1)) ^ ((1 + 3 * g) / 2)) := by rfl

/-- Canonical polylogarithmic penalty sequence $\gamma_k = (\ln(k + 1))^g$. -/
noncomputable def convexPenSeq (g : ℝ) (k : ℕ) : ℝ := (Real.log ((k : ℝ) + 1)) ^ g
/-- Unapplied definitional unfolding of `convexPenSeq`. -/
theorem convexPenSeq_def (g : ℝ) : convexPenSeq g = fun k : ℕ ↦ (Real.log ((k : ℝ) + 1)) ^ g := by
  rfl
@[simp] theorem convexPenSeq_apply (g : ℝ) (k : ℕ) :
    convexPenSeq g k = (Real.log ((k : ℝ) + 1)) ^ g := by rfl

/-- Canonical polynomial Huber smoothing sequence $\delta_k = 1 / k^d$. -/
noncomputable def convexSmoothSeq (d : ℝ) (k : ℕ) : ℝ := 1 / (k : ℝ) ^ d
/-- Unapplied definitional unfolding of `convexSmoothSeq`. -/
theorem convexSmoothSeq_def (d : ℝ) : convexSmoothSeq d = fun k : ℕ ↦ 1 / (k : ℝ) ^ d := by rfl
@[simp] theorem convexSmoothSeq_apply (d : ℝ) (k : ℕ) : convexSmoothSeq d k = 1 / (k : ℝ) ^ d := by
  rfl

private lemma log_nat_add_one_pos {k : ℕ} (hk : 1 ≤ k) : 0 < Real.log ((k : ℝ) + 1) :=
  Real.log_pos (by linarith [Nat.one_le_cast (α := ℝ).mpr hk])

private lemma convexStepSeq_pos (c g : ℝ) {k : ℕ} (hk : 1 ≤ k) : 0 < convexStepSeq c g k := by
  rw [convexStepSeq_apply]
  have := Nat.cast_pos (α := ℝ).mpr hk; have := log_nat_add_one_pos hk; positivity

private lemma convexPenSeq_pos (g : ℝ) {k : ℕ} (hk : 1 ≤ k) : 0 < convexPenSeq g k := by
  rw [convexPenSeq_apply]; exact Real.rpow_pos_of_pos (log_nat_add_one_pos hk) g

private lemma convexSmoothSeq_pos (d : ℝ) {k : ℕ} (hk : 1 ≤ k) : 0 < convexSmoothSeq d k := by
  rw [convexSmoothSeq_apply]; have := Nat.cast_pos (α := ℝ).mpr hk; positivity

private lemma sum_Icc_one_eq_sum_range (u : ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ Finset.Icc 1 t, u k = ∑ j ∈ Finset.range t, u (j + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]

private lemma sum_Icc_sub (u : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, (u k - u (k + 1)) = u a - u (b + 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    have h : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h, Finset.sum_insert (by simp), ih]; ring

private lemma isBigO_one_sum_Icc_of_summable {u : ℕ → ℝ} (hu_nn : ∀ k, 1 ≤ k → 0 ≤ u k)
    (hu_sum : Summable (fun j : ℕ ↦ u (j + 1))) :
    (fun t : ℕ ↦ ∑ k ∈ Finset.Icc 1 t, u k) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound (∑' j : ℕ, u (j + 1)) (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k hk ↦ hu_nn k (Finset.mem_Icc.mp hk).1),
    norm_one, mul_one, sum_Icc_one_eq_sum_range]
  exact hu_sum.sum_le_tsum (Finset.range t) (fun j _ ↦ hu_nn (j + 1) (Nat.le_add_left 1 j))

private lemma summable_of_isBigO_nat {u v : ℕ → ℝ} (hv_nn : ∀ k, 1 ≤ k → 0 ≤ v k)
    (huv : u =O[atTop] v) (hv : Summable (fun j ↦ v (j + 1))) : Summable (fun j ↦ u (j + 1)) := by
  obtain ⟨C, hC⟩ := (huv.comp_tendsto (tendsto_add_atTop_nat 1)).bound
  refine Summable.of_norm_bounded_eventually_nat (hv.mul_left C) (hC.mono fun j hj ↦ ?_)
  simp only [Function.comp_apply] at hj
  rwa [Real.norm_of_nonneg (hv_nn (j + 1) (Nat.le_add_left 1 j))] at hj

private lemma rpow_one_sub_step_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {k : ℕ} (hk : 1 ≤ k) :
    (((k : ℝ) + 1) ^ (1 - c) - (k : ℝ) ^ (1 - c)) / (1 - c) ≤ 1 / (k : ℝ) ^ c := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
  have hd : ∀ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1),
      HasDerivAt (fun z : ℝ ↦ z ^ (1 - c)) ((1 - c) * x ^ ((1 - c) - 1)) x := fun x hx ↦
    Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hk_pos hx.1).ne')
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ ↦ z ^ (1 - c))
    (fun z : ℝ ↦ (1 - c) * z ^ ((1 - c) - 1)) (by linarith)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) (fun x hx ↦ hd x ⟨hx.1.le, hx.2.le⟩)
  have hξ_pos : 0 < ξ := lt_of_lt_of_le hk_pos hξ.1.le
  rw [add_sub_cancel_left, div_one, show (1 - c) - 1 = -c by ring,
    Real.rpow_neg hξ_pos.le] at hslope
  rw [div_le_iff₀ h1c_pos, ← hslope, mul_comm (1 - c), one_div]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (Real.rpow_pos_of_pos hk_pos c) (Real.rpow_le_rpow hk_pos.le hξ.1.le hc0)) h1c_pos.le

private lemma weightSum_convexStepSeq_ge {c g : ℝ} (hg : 0 < g) (hc : c ∈ Set.Ico (1 / 2 : ℝ) 1)
    {t : ℕ} (ht : 1 ≤ t) :
    (((t : ℝ) + 1) ^ (1 - c) - 1) / ((1 - c) * (Real.log ((t : ℝ) + 1)) ^ ((1 + 3 * g) / 2)) ≤
      weightSum (convexStepSeq c g) t := by
  let p : ℝ := (1 + 3 * g) / 2
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hden_pos : 0 < (Real.log ((t : ℝ) + 1)) ^ p :=
    Real.rpow_pos_of_pos (log_nat_add_one_pos ht) p
  have htel : ∑ k ∈ Finset.Icc 1 t, (((k : ℝ) + 1) ^ (1 - c) - (k : ℝ) ^ (1 - c)) =
      ((t : ℝ) + 1) ^ (1 - c) - 1 := by
    have h := congrArg Neg.neg (sum_Icc_sub (fun k : ℕ ↦ (k : ℝ) ^ (1 - c)) ht)
    rw [← Finset.sum_neg_distrib] at h; simp only [neg_sub] at h
    push_cast at h; linarith [Real.one_rpow (1 - c)]
  rw [← htel, Finset.sum_div, weightSum_apply]; refine Finset.sum_le_sum fun k hk ↦ ?_
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkt⟩
  have hlogk_pos : 0 < Real.log ((k : ℝ) + 1) := log_nat_add_one_pos hk1
  have hrpow_le : (Real.log ((k : ℝ) + 1)) ^ p ≤ (Real.log ((t : ℝ) + 1)) ^ p :=
    Real.rpow_le_rpow hlogk_pos.le (Real.log_le_log (by positivity) (by gcongr)) hp_pos.le
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk1
  calc (((k : ℝ) + 1) ^ (1 - c) - (k : ℝ) ^ (1 - c)) / ((1 - c) * (Real.log ((t : ℝ) + 1)) ^ p)
    _ = ((((k : ℝ) + 1) ^ (1 - c) - (k : ℝ) ^ (1 - c)) / (1 - c)) / (Real.log ((t : ℝ) + 1)) ^ p :=
      by rw [div_div]
    _ ≤ (1 / (k : ℝ) ^ c) / (Real.log ((t : ℝ) + 1)) ^ p :=
      div_le_div_of_nonneg_right (rpow_one_sub_step_le (by linarith [hc.1]) hc.2 hk1) hden_pos.le
    _ ≤ (1 / (k : ℝ) ^ c) / (Real.log ((k : ℝ) + 1)) ^ p :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlogk_pos p) hrpow_le
    _ = convexStepSeq c g k := by rw [convexStepSeq_apply, div_div]

private lemma tendsto_stepLowerBound_atTop {c g : ℝ} (hc1 : c < 1) :
    Tendsto (fun t : ℕ ↦ (((t : ℝ) + 1) ^ (1 - c) - 1) /
      ((1 - c) * (Real.log ((t : ℝ) + 1)) ^ ((1 + 3 * g) / 2))) atTop atTop := by
  let p : ℝ := (1 + 3 * g) / 2; let r : ℝ := (1 - c) / 2
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
  have hr_pos : 0 < r := half_pos h1c_pos
  have h_u : Tendsto (fun t : ℕ ↦ (t : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h_ur : Tendsto (fun t : ℕ ↦ ((t : ℝ) + 1) ^ r) atTop atTop :=
    (tendsto_rpow_atTop hr_pos).comp h_u
  refine tendsto_atTop_mono' atTop (f₁ := fun t : ℕ ↦ ((t : ℝ) + 1) ^ r / (2 * (1 - c))) ?_
    (h_ur.atTop_div_const (by positivity))
  filter_upwards [eventually_ge_atTop 1,
    h_u.eventually (isLittleO_log_rpow_rpow_atTop p hr_pos).eventuallyLE,
    h_ur.eventually (Ici_mem_atTop 2)] with t ht1 hlog hur
  have hu_pos : 0 < (t : ℝ) + 1 := by positivity
  have hlog' : (Real.log ((t : ℝ) + 1)) ^ p ≤ ((t : ℝ) + 1) ^ r := by
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (log_nat_add_one_pos ht1).le p),
      Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le r)] at hlog
  have hsplit : ((t : ℝ) + 1) ^ (1 - c) = ((t : ℝ) + 1) ^ r * ((t : ℝ) + 1) ^ r := by
    rw [← Real.rpow_add hu_pos]; congr 1; dsimp [r]; ring
  have hnum : (1 / 2 : ℝ) * ((t : ℝ) + 1) ^ (1 - c) ≤ ((t : ℝ) + 1) ^ (1 - c) - 1 := by
    have : (4 : ℝ) ≤ ((t : ℝ) + 1) ^ (1 - c) := by
      rw [hsplit]; nlinarith [show (2 : ℝ) ≤ ((t : ℝ) + 1) ^ r from hur]
    linarith
  have hur_pos : 0 < ((t : ℝ) + 1) ^ r := by linarith [show (2 : ℝ) ≤ _ from hur]
  calc ((t : ℝ) + 1) ^ r / (2 * (1 - c))
    _ = ((1 / 2 : ℝ) * ((t : ℝ) + 1) ^ (1 - c)) / ((1 - c) * ((t : ℝ) + 1) ^ r) := by
      rw [hsplit]; field_simp [h1c_pos.ne', hur_pos.ne']
    _ ≤ (((t : ℝ) + 1) ^ (1 - c) - 1) / ((1 - c) * ((t : ℝ) + 1) ^ r) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (((t : ℝ) + 1) ^ (1 - c) - 1) / ((1 - c) * (Real.log ((t : ℝ) + 1)) ^ p) :=
      div_le_div_of_nonneg_left (by linarith [Real.rpow_nonneg hu_pos.le (1 - c)])
        (mul_pos h1c_pos (Real.rpow_pos_of_pos (log_nat_add_one_pos ht1) p))
        (mul_le_mul_of_nonneg_left hlog' h1c_pos.le)

private lemma tendsto_weightSum_convexStepSeq_atTop {c g : ℝ} (hg : 0 < g)
    (hc : c ∈ Set.Ico (1 / 2 : ℝ) 1) : Tendsto (weightSum (convexStepSeq c g)) atTop atTop :=
  tendsto_atTop_mono' atTop
    (by filter_upwards [eventually_ge_atTop 1] with t ht using weightSum_convexStepSeq_ge hg hc ht)
    (tendsto_stepLowerBound_atTop hc.2)

private lemma summable_bertrand_tail {g : ℝ} (hg : 0 < g) :
    Summable (fun j : ℕ ↦
      1 / (((j + 2 : ℕ) : ℝ) * (Real.log (((j + 2 : ℕ) : ℝ) + 1)) ^ (1 + g))) := by
  let φ : ℝ → ℝ := fun x ↦ -(Real.log x) ^ (-g)
  have hstep : ∀ j : ℕ, 1 / (((j + 2 : ℕ) : ℝ) * (Real.log (((j + 2 : ℕ) : ℝ) + 1)) ^ (1 + g)) ≤
      (2 / g) * ((Real.log ((j + 2 : ℕ) : ℝ)) ^ (-g) -
        (Real.log (((j + 2 : ℕ) : ℝ) + 1)) ^ (-g)) := by
    intro j; let a : ℝ := ((j + 2 : ℕ) : ℝ)
    have ha2 : (2 : ℝ) ≤ a := by dsimp [a]; exact_mod_cast Nat.le_add_left 2 j
    have hd : ∀ x ∈ Set.Icc a (a + 1), HasDerivAt φ (g * (Real.log x) ^ (-g - 1) * x⁻¹) x := by
      intro x hx; have hx1 : 1 < x := by linarith [hx.1]
      exact ((Real.hasDerivAt_rpow_const (p := -g) (Or.inl (Real.log_pos hx1).ne')).comp x
        (Real.hasDerivAt_log (by linarith : x ≠ 0))).neg.congr_deriv (by ring)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ
      (fun x ↦ g * (Real.log x) ^ (-g - 1) * x⁻¹) (by linarith)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) (fun x hx ↦ hd x ⟨hx.1.le, hx.2.le⟩)
    rw [add_sub_cancel_left, div_one, show φ (a + 1) - φ a =
      (Real.log a) ^ (-g) - (Real.log (a + 1)) ^ (-g) by dsimp [φ]; ring] at hslope
    have hξ_pos : 0 < ξ := by linarith [hξ.1]
    have hlogξ_pos : 0 < Real.log ξ := Real.log_pos (by linarith [hξ.1])
    have hinv_log : ((Real.log (a + 1)) ^ (1 + g))⁻¹ ≤ (Real.log ξ) ^ (-g - 1) := by
      rw [show -g - 1 = -(1 + g) by ring, Real.rpow_neg hlogξ_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hlogξ_pos (1 + g))
        (Real.rpow_le_rpow hlogξ_pos.le (Real.log_le_log hξ_pos hξ.2.le) (by positivity))
    have hmul := mul_le_mul_of_nonneg_left ((mul_le_mul (mul_le_mul_of_nonneg_left hinv_log hg.le)
      (inv_anti₀ hξ_pos (by linarith [hξ.2] : ξ ≤ 2 * a)) (by positivity)
      (by positivity)).trans_eq hslope) (by positivity : 0 ≤ 2 / g)
    have ha_pos : 0 < a := by linarith
    have hloga_pos := Real.rpow_pos_of_pos (Real.log_pos (by linarith : 1 < a + 1)) (1 + g)
    rwa [show (2 / g) * (g * ((Real.log (a + 1)) ^ (1 + g))⁻¹ * (2 * a)⁻¹) =
      1 / (a * (Real.log (a + 1)) ^ (1 + g)) by
        field_simp [hg.ne', ha_pos.ne', hloga_pos.ne']] at hmul
  refine summable_of_sum_range_le (c := (2 / g) * (Real.log 2) ^ (-g))
    (fun j ↦ by have := log_nat_add_one_pos (by omega : 1 ≤ j + 2); positivity) fun N ↦ ?_
  calc ∑ j ∈ Finset.range N, 1 / (((j + 2 : ℕ) : ℝ) * (Real.log (((j + 2 : ℕ) : ℝ) + 1)) ^ (1 + g))
    _ ≤ (2 / g) * ∑ j ∈ Finset.range N,
          ((Real.log ((j + 2 : ℕ) : ℝ)) ^ (-g) - (Real.log ((j + 1 + 2 : ℕ) : ℝ)) ^ (-g)) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ (hstep j).trans_eq ?_
      congr 2; push_cast; ring_nf
    _ = (2 / g) * ((Real.log 2) ^ (-g) - (Real.log ((N + 2 : ℕ) : ℝ)) ^ (-g)) := by
      rw [Finset.sum_range_sub' (fun j : ℕ ↦ (Real.log ((j + 2 : ℕ) : ℝ)) ^ (-g)) N]; simp
    _ ≤ (2 / g) * (Real.log 2) ^ (-g) := mul_le_mul_of_nonneg_left
      (sub_le_self _ (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 2)))
        (-g))) (by positivity)

/-- Admissibility, monotonicity, cumulative stepsize lower bound, and bounded partial-sum
properties for the canonical schedule `(convexPenSeq g, convexSmoothSeq d, convexStepSeq c g)`
with $g > 0$, $c \in [1/2, 1)$, and $d > 1/2$. -/
theorem lem_parameters_exact {c g d : ℝ} (hg : 0 < g) (hc : c ∈ Set.Ico (1 / 2 : ℝ) 1)
    (hd : 1 / 2 < d) :
    PenaltyStepSchedule (convexPenSeq g) (convexSmoothSeq d) (convexStepSeq c g) ∧
      (∀ k : ℕ, 1 ≤ k → convexPenSeq g k ≤ convexPenSeq g (k + 1)) ∧
      (∀ t : ℕ, 1 ≤ t →
        (((t : ℝ) + 1) ^ (1 - c) - 1) / ((1 - c) * (Real.log ((t : ℝ) + 1)) ^ ((1 + 3 * g) / 2)) ≤
          weightSum (convexStepSeq c g) t) ∧
      ((fun t ↦ ∑ k ∈ Finset.Icc 1 t, (convexStepSeq c g k) ^ 2) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) ∧
      ((fun t ↦ ∑ k ∈ Finset.Icc 1 t, convexStepSeq c g k * convexPenSeq g k * convexSmoothSeq d k)
        =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) ∧
      ((fun t ↦ ∑ k ∈ Finset.Icc 1 t, (convexStepSeq c g k) ^ 2 * (convexPenSeq g k) ^ 2)
        =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) := by
  have hsched : PenaltyStepSchedule (convexPenSeq g) (convexSmoothSeq d) (convexStepSeq c g) := by
    rw [penaltyStepSchedule_iff]
    refine ⟨fun _ hk ↦ convexPenSeq_pos g hk, fun _ hk ↦ convexSmoothSeq_pos d hk,
      fun _ hk ↦ convexStepSeq_pos c g hk, ?_, ?_, ?_, ?_⟩
    · rw [convexPenSeq_def]; exact (tendsto_rpow_atTop hg).comp
        (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    · intro hsum
      obtain ⟨t, ht⟩ := ((tendsto_weightSum_convexStepSeq_atTop hg hc).eventually
        (Ioi_mem_atTop (∑' j : ℕ, convexStepSeq c g (j + 1)))).exists
      rw [weightSum_apply, sum_Icc_one_eq_sum_range] at ht
      exact not_lt_of_ge (hsum.sum_le_tsum (Finset.range t) fun j _ ↦
        (convexStepSeq_pos c g (Nat.le_add_left 1 j)).le) ht
    · have hp_sum : Summable (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) ^ (c + d))⁻¹) :=
        (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by linarith [hc.1]))
      have hlog2_pos : 0 < (Real.log 2) ^ ((1 + g) / 2) :=
        Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
      refine Summable.of_nonneg_of_le (fun j ↦ by
        have hk1 := Nat.le_add_left 1 j
        positivity [convexStepSeq_pos c g hk1, convexPenSeq_pos g hk1, convexSmoothSeq_pos d hk1])
        (fun j ↦ ?_) (hp_sum.mul_left ((Real.log 2) ^ ((1 + g) / 2))⁻¹)
      have hk1 : 1 ≤ j + 1 := Nat.le_add_left 1 j
      have hk_pos : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
      have hlog_pos : 0 < Real.log (((j + 1 : ℕ) : ℝ) + 1) := log_nat_add_one_pos hk1
      have hrpow_ge : (Real.log 2) ^ ((1 + g) / 2) ≤
          (Real.log (((j + 1 : ℕ) : ℝ) + 1)) ^ ((1 + g) / 2) :=
        Real.rpow_le_rpow (Real.log_pos one_lt_two).le
          (Real.log_le_log (by norm_num) (by linarith [Nat.one_le_cast (α := ℝ).mpr hk1]))
          (by positivity)
      rw [convexStepSeq_apply, convexPenSeq_apply, convexSmoothSeq_apply,
        show (Real.log (((j + 1 : ℕ) : ℝ) + 1)) ^ ((1 + 3 * g) / 2) =
          (Real.log (((j + 1 : ℕ) : ℝ) + 1)) ^ g *
            (Real.log (((j + 1 : ℕ) : ℝ) + 1)) ^ ((1 + g) / 2) by
          rw [← Real.rpow_add hlog_pos]; congr 1; ring]
      have h1 := Real.rpow_pos_of_pos hlog_pos g
      have h2 := Real.rpow_pos_of_pos hlog_pos ((1 + g) / 2)
      have h3 := Real.rpow_pos_of_pos hk_pos c; have h4 := Real.rpow_pos_of_pos hk_pos d
      refine (le_of_eq ?_).trans
        (mul_le_mul_of_nonneg_right (inv_anti₀ hlog2_pos hrpow_ge) (by positivity))
      rw [Real.rpow_add hk_pos c d]; field_simp [h1.ne', h2.ne', h3.ne', h4.ne']
    · rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
        (summable_bertrand_tail hg)
      have hk1 : 1 ≤ j + 2 := by omega
      have hk_pos : 0 < ((j + 2 : ℕ) : ℝ) := by positivity
      have hlog_pos : 0 < Real.log (((j + 2 : ℕ) : ℝ) + 1) := log_nat_add_one_pos hk1
      have h2c : ((j + 2 : ℕ) : ℝ) ≤ ((j + 2 : ℕ) : ℝ) ^ (2 * c) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk1)
          (by linarith [hc.1] : (1 : ℝ) ≤ 2 * c)
      rw [show j + 1 + 1 = j + 2 by omega, convexStepSeq_apply, convexPenSeq_apply]
      have hsq1 : (1 / (((j + 2 : ℕ) : ℝ) ^ c *
            (Real.log (((j + 2 : ℕ) : ℝ) + 1)) ^ ((1 + 3 * g) / 2))) ^ 2 =
          1 / (((j + 2 : ℕ) : ℝ) ^ (2 * c) * ((Real.log (((j + 2 : ℕ) : ℝ) + 1)) ^ (2 * g) *
            (Real.log (((j + 2 : ℕ) : ℝ) + 1)) ^ (1 + g))) := by
        rw [div_pow, one_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le,
          ← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le, ← Real.rpow_add hlog_pos]
        push_cast; ring_nf
      have hsq2 : ((Real.log (((j + 2 : ℕ) : ℝ) + 1)) ^ g) ^ 2 =
          (Real.log (((j + 2 : ℕ) : ℝ) + 1)) ^ (2 * g) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; push_cast; ring_nf
      rw [hsq1, hsq2]
      have h1 := Real.rpow_pos_of_pos hlog_pos (2 * g)
      have h2 := Real.rpow_pos_of_pos hlog_pos (1 + g)
      have h3 := Real.rpow_pos_of_pos hk_pos (2 * c)
      refine (le_of_eq (by field_simp [h1.ne', h2.ne', h3.ne'] : _ =
        1 / (((j + 2 : ℕ) : ℝ) ^ (2 * c) * (Real.log (((j + 2 : ℕ) : ℝ) + 1)) ^ (1 + g)))).trans ?_
      exact one_div_le_one_div_of_le (mul_pos hk_pos h2) (mul_le_mul_of_nonneg_right h2c h2.le)
  refine ⟨hsched, fun k hk ↦ ?_, fun t ht ↦ weightSum_convexStepSeq_ge hg hc ht,
    isBigO_one_sum_Icc_of_summable (fun _ _ ↦ sq_nonneg _) hsched.summable_sq_step,
    isBigO_one_sum_Icc_of_summable (fun k hk ↦ by
      positivity [convexStepSeq_pos c g hk, convexPenSeq_pos g hk, convexSmoothSeq_pos d hk])
      (penaltyStepSchedule_iff.mp hsched).2.2.2.2.2.1,
    isBigO_one_sum_Icc_of_summable (fun _ _ ↦ by positivity)
      (penaltyStepSchedule_iff.mp hsched).2.2.2.2.2.2⟩
  rw [convexPenSeq_apply, convexPenSeq_apply]
  exact Real.rpow_le_rpow (log_nat_add_one_pos hk).le
    (Real.log_le_log (by positivity) (by push_cast; linarith)) hg.le

private lemma weightSum_tail_le_of_isBigO {u v : ℕ → ℝ} (hu : ∀ k, 1 ≤ k → 0 < u k)
    (hv : ∀ k, 1 ≤ k → 0 < v k) (huv : u =O[atTop] v) :
    ∃ C > 0, ∃ K₁ ≥ 1, ∀ t ≥ K₁, weightSum u t ≤ weightSum u K₁ + C * weightSum v t := by
  obtain ⟨C, hC_pos, hC⟩ := isBigO_iff'.mp huv; obtain ⟨K, hK⟩ := eventually_atTop.mp hC
  let K₁ := max K 1; have hK₁ : 1 ≤ K₁ := le_max_right K 1
  refine ⟨C, hC_pos, K₁, hK₁, fun t ht ↦ ?_⟩; rw [weightSum_split u ht]
  have htail : ∑ k ∈ Finset.Icc (K₁ + 1) t, u k ≤ C * ∑ k ∈ Finset.Icc (K₁ + 1) t, v k := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := hK₁.trans (Nat.le_of_succ_le (Finset.mem_Icc.mp hk).1)
    have hb := hK k ((le_max_left K 1).trans (Nat.le_of_succ_le (Finset.mem_Icc.mp hk).1))
    rwa [Real.norm_of_nonneg (hu k hk1).le, Real.norm_of_nonneg (hv k hk1).le] at hb
  nlinarith [weightSum_pos hv hK₁, weightSum_split v ht]

private lemma isBigO_weightSum_of_isBigO {u v : ℕ → ℝ} (hu : ∀ k, 1 ≤ k → 0 < u k)
    (hv : ∀ k, 1 ≤ k → 0 < v k) (huv : u =O[atTop] v)
    (hv_top : Tendsto (weightSum v) atTop atTop) : weightSum u =O[atTop] weightSum v := by
  obtain ⟨C, _, K₁, hK₁, hle⟩ := weightSum_tail_le_of_isBigO hu hv huv
  refine IsBigO.of_bound (C + 1) ?_
  filter_upwards [eventually_ge_atTop K₁,
    hv_top.eventually (Ici_mem_atTop (weightSum u K₁))] with t ht hvt
  rw [Real.norm_of_nonneg (weightSum_pos hu (hK₁.trans ht)).le,
    Real.norm_of_nonneg (weightSum_pos hv (hK₁.trans ht)).le]
  linarith [hle t ht]

/-- Schedule admissibility, $\Theta$-equivalence of cumulative stepsizes, and bounded partial-sum
estimates for any positive sequences $(\gamma, \delta, s)$ satisfying
$s_k = \Theta(1 / (k^c (\ln(k + 1))^{(1 + 3g)/2}))$, $\gamma_k = \Theta((\ln(k + 1))^g)$, and
$\delta_k = O(1 / k^d)$ with $g > 0$, $c \in [1/2, 1)$, and $d > 1/2$. -/
theorem lem_parameters_isTheta {c g d : ℝ} (hg : 0 < g) (hc : c ∈ Set.Ico (1 / 2 : ℝ) 1)
    (hd : 1 / 2 < d) {γ δ s : ℕ → ℝ} (hγ_pos : ∀ k, 1 ≤ k → 0 < γ k)
    (hδ_pos : ∀ k, 1 ≤ k → 0 < δ k) (hs_pos : ∀ k, 1 ≤ k → 0 < s k)
    (hs : s =Θ[atTop] convexStepSeq c g) (hγ : γ =Θ[atTop] convexPenSeq g)
    (hδ : δ =O[atTop] convexSmoothSeq d) :
    PenaltyStepSchedule γ δ s ∧ (weightSum s =Θ[atTop] weightSum (convexStepSeq c g)) ∧
      ((fun t ↦ ∑ k ∈ Finset.Icc 1 t, (s k) ^ 2) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) ∧
      ((fun t ↦ ∑ k ∈ Finset.Icc 1 t, s k * γ k * δ k) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) ∧
      ((fun t ↦ ∑ k ∈ Finset.Icc 1 t, (s k) ^ 2 * (γ k) ^ 2) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) := by
  rcases penaltyStepSchedule_iff.mp (lem_parameters_exact hg hc hd).1 with
    ⟨_, _, _, hγ0_top, hs0_div, h0_prod, h0_sq⟩
  have hS0_top := tendsto_weightSum_convexStepSeq_atTop hg hc
  have hS_top : Tendsto (weightSum s) atTop atTop := by
    obtain ⟨C, hC_pos, K₁, _, hle⟩ :=
      weightSum_tail_le_of_isBigO (fun k hk ↦ convexStepSeq_pos c g hk) hs_pos hs.isBigO_symm
    refine tendsto_atTop_mono' atTop
      (f₁ := fun t : ℕ ↦ (weightSum (convexStepSeq c g) t - weightSum (convexStepSeq c g) K₁) / C)
      ?_ ((hS0_top.atTop_add tendsto_const_nhds).atTop_div_const hC_pos)
    filter_upwards [eventually_ge_atTop K₁] with t ht; rw [div_le_iff₀ hC_pos]; linarith [hle t ht]
  have hsched : PenaltyStepSchedule γ δ s := by
    rw [penaltyStepSchedule_iff]
    refine ⟨hγ_pos, hδ_pos, hs_pos, ?_, fun hsum_s ↦ hs0_div (summable_of_isBigO_nat
        (fun k hk ↦ (hs_pos k hk).le) hs.isBigO_symm hsum_s),
      summable_of_isBigO_nat (fun k hk ↦ by
        positivity [convexStepSeq_pos c g hk, convexPenSeq_pos g hk, convexSmoothSeq_pos d hk])
        ((hs.isBigO.mul hγ.isBigO).mul hδ) h0_prod,
      summable_of_isBigO_nat (fun _ _ ↦ by positivity)
        ((hs.isBigO.pow 2).mul (hγ.isBigO.pow 2)) h0_sq⟩
    obtain ⟨C, hC_pos, hC⟩ := isBigO_iff'.mp hγ.isBigO_symm
    refine tendsto_atTop_mono' atTop (f₁ := fun k ↦ convexPenSeq g k / C) ?_
      (hγ0_top.atTop_div_const hC_pos)
    filter_upwards [eventually_ge_atTop 1, hC] with k hk1 hkC
    rw [div_le_iff₀ hC_pos]
    rwa [Real.norm_of_nonneg (convexPenSeq_pos g hk1).le,
      Real.norm_of_nonneg (hγ_pos k hk1).le, mul_comm] at hkC
  exact ⟨hsched,
    ⟨isBigO_weightSum_of_isBigO hs_pos (fun k hk ↦ convexStepSeq_pos c g hk) hs.isBigO hS0_top,
      isBigO_weightSum_of_isBigO (fun k hk ↦ convexStepSeq_pos c g hk) hs_pos
        hs.isBigO_symm hS_top⟩,
    isBigO_one_sum_Icc_of_summable (fun _ _ ↦ sq_nonneg _) hsched.summable_sq_step,
    isBigO_one_sum_Icc_of_summable
      (fun k hk ↦ by positivity [hs_pos k hk, hγ_pos k hk, hδ_pos k hk])
      (penaltyStepSchedule_iff.mp hsched).2.2.2.2.2.1,
    isBigO_one_sum_Icc_of_summable (fun _ _ ↦ by positivity)
      (penaltyStepSchedule_iff.mp hsched).2.2.2.2.2.2⟩

private lemma half_pow_isBigO_convexStepSeq :
    (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) =O[atTop] convexStepSeq (1 / 2) 1 := by
  have hcube : ∀ k : ℕ, 10 ≤ k → k ^ 3 ≤ 2 ^ k := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have : 100 ≤ k * k := by nlinarith
      exact (by nlinarith : (k + 1) ^ 3 ≤ 2 * k ^ 3).trans
        ((Nat.mul_le_mul_left 2 ih).trans_eq (by rw [Nat.pow_succ, mul_comm]))
  refine IsBigO.of_bound 1 ?_; filter_upwards [eventually_ge_atTop 10] with k hk
  have hk1 : 1 ≤ k := by omega
  have hk_pos : 0 < (k : ℝ) := by positivity
  have hlog_pos : 0 < Real.log ((k : ℝ) + 1) := log_nat_add_one_pos hk1
  have hlog_le : Real.log ((k : ℝ) + 1) ≤ (k : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (k : ℝ) + 1)]
  have hrpow_k : (k : ℝ) ^ (1 / 2 : ℝ) ≤ (k : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk1) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hrpow_log : (Real.log ((k : ℝ) + 1)) ^ ((1 + 3 * (1 : ℝ)) / 2) ≤ (k : ℝ) ^ 2 := by
    rw [show (1 + 3 * (1 : ℝ)) / 2 = (2 : ℝ) by norm_num, Real.rpow_two]
    exact pow_le_pow_left₀ hlog_pos.le hlog_le 2
  have hden_le : (k : ℝ) ^ (1 / 2 : ℝ) *
      (Real.log ((k : ℝ) + 1)) ^ ((1 + 3 * (1 : ℝ)) / 2) ≤ (2 : ℝ) ^ k :=
    (mul_le_mul hrpow_k hrpow_log (by positivity) hk_pos.le).trans
      ((by push_cast; ring : (k : ℝ) * (k : ℝ) ^ 2 = ((k ^ 3 : ℕ) : ℝ)).trans_le
        ((Nat.cast_le.mpr (hcube k hk)).trans_eq (by push_cast; rfl)))
  rw [one_mul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (convexStepSeq_pos (1 / 2) 1 hk1).le, convexStepSeq_apply, one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) hden_le

/-- Concrete counterexample showing that upper-only $O(\cdot)$ parameter bounds ($c = 1/2$,
$g = 1$, $d = 1$) allow positive sequences $s_k = 2^{-k}$, $\gamma_k = 1$, $\delta_k = 1/k$ that
violate both `PenaltyStepSchedule` and the cumulative stepsize lower bound. -/
theorem lem_parameters_bigO_counterexample :
    let s : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    let γ : ℕ → ℝ := fun _ ↦ 1
    let δ : ℕ → ℝ := fun k ↦ 1 / (k : ℝ)
    (∀ k : ℕ, 1 ≤ k → 0 < γ k ∧ 0 < δ k ∧ 0 < s k) ∧ s =O[atTop] convexStepSeq (1 / 2) 1 ∧
      γ =O[atTop] convexPenSeq 1 ∧ δ =O[atTop] convexSmoothSeq 1 ∧ ¬ PenaltyStepSchedule γ δ s ∧
      ∃ t : ℕ, 1 ≤ t ∧ weightSum s t < (((t : ℝ) + 1) ^ (1 - (1 / 2 : ℝ)) - 1) /
        ((1 - (1 / 2 : ℝ)) * (Real.log ((t : ℝ) + 1)) ^ ((1 + 3 * (1 : ℝ)) / 2)) := by
  intro s γ δ
  have hγ_bigO : γ =O[atTop] convexPenSeq 1 := by
    refine IsBigO.of_bound ((Real.log 2)⁻¹) ?_; filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (convexPenSeq_pos 1 hk).le,
      convexPenSeq_apply, Real.rpow_one]
    have hlog2 := Real.log_pos one_lt_two
    exact (inv_mul_cancel₀ hlog2.ne').symm.trans_le (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by norm_num) (by linarith [Nat.one_le_cast (α := ℝ).mpr hk]))
      (inv_nonneg.mpr hlog2.le))
  have hδ_bigO : δ =O[atTop] convexSmoothSeq 1 := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with k _; simp [δ, convexSmoothSeq_apply]
  refine ⟨fun k hk ↦ ⟨zero_lt_one, div_pos zero_lt_one (Nat.cast_pos.mpr hk), by positivity⟩,
    half_pow_isBigO_convexStepSeq, hγ_bigO, hδ_bigO, fun hsched ↦ ?_, ?_⟩
  · obtain ⟨k, hk⟩ := ((penaltyStepSchedule_iff.mp hsched).2.2.2.1.eventually
      (Ici_mem_atTop (2 : ℝ))).exists
    dsimp [γ] at hk; linarith
  · obtain ⟨t, ht1, hgt⟩ := (eventually_ge_atTop 1 |>.and
      ((tendsto_stepLowerBound_atTop (c := 1 / 2) (g := 1) (by norm_num)).eventually
        (Ioi_mem_atTop 1))).exists
    refine ⟨t, ht1, lt_of_le_of_lt ?_ hgt⟩; rw [weightSum_apply, sum_Icc_one_eq_sum_range]
    have hgeom : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) :=
      (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    refine (hgeom.sum_le_tsum (Finset.range t) fun _ _ ↦ by positivity).trans_eq ?_
    rw [show (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) = fun j : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j by
      ext j; rw [pow_succ'], tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num

/-! ### 2. Truncated weighted averages (`eq-truncwaver`, `eq-averages`) -/

/-- Truncated $\nu$-weighted iterate average $(S_t - S_\tau)^{-1} \sum_{k=\tau+1}^t \nu_k x_k$. -/
noncomputable def truncWeightedAvg {n : ℕ} (ν : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (τ t : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (weightSum ν t - weightSum ν τ)⁻¹ • ∑ k ∈ Finset.Icc (τ + 1) t, ν k • x k
/-- Unapplied definitional unfolding of `truncWeightedAvg`. -/
theorem truncWeightedAvg_def {n : ℕ} (ν : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    truncWeightedAvg ν x =
      fun τ t ↦ (weightSum ν t - weightSum ν τ)⁻¹ • ∑ k ∈ Finset.Icc (τ + 1) t, ν k • x k := by rfl
/-- Pointwise evaluation of `truncWeightedAvg` in terms of `weightSum`. -/
theorem truncWeightedAvg_eq {n : ℕ} (ν : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (τ t : ℕ) :
    truncWeightedAvg ν x τ t =
      (weightSum ν t - weightSum ν τ)⁻¹ • ∑ k ∈ Finset.Icc (τ + 1) t, ν k • x k := by rfl
@[simp] theorem truncWeightedAvg_apply {n : ℕ} (ν : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (τ t : ℕ) : truncWeightedAvg ν x τ t =
      (∑ k ∈ Finset.Icc 1 t, ν k - ∑ k ∈ Finset.Icc 1 τ, ν k)⁻¹ •
        ∑ k ∈ Finset.Icc (τ + 1) t, ν k • x k := by
  rw [truncWeightedAvg_eq, weightSum_apply, weightSum_apply]

/-- Convex-combination identity relating `weightedAvg ν x t` to `weightedAvg ν x τ` and
`truncWeightedAvg ν x τ t` for $1 \le \tau < t$. -/
theorem weightedAvg_eq_convex_comb_truncWeightedAvg {n : ℕ} {ν : ℕ → ℝ}
    (hν : ∀ k, 1 ≤ k → 0 < ν k) (x : ℕ → EuclideanSpace ℝ (Fin n)) {τ t : ℕ} (hτ : 1 ≤ τ)
    (hτt : τ < t) :
    weightedAvg ν x t = (weightSum ν τ / weightSum ν t) • weightedAvg ν x τ +
      ((weightSum ν t - weightSum ν τ) / weightSum ν t) • truncWeightedAvg ν x τ t := by
  have hSτ : 0 < weightSum ν τ := weightSum_pos hν hτ
  have hdiff_pos : 0 < weightSum ν t - weightSum ν τ := by
    rw [show weightSum ν t - weightSum ν τ = ∑ k ∈ Finset.Icc (τ + 1) t, ν k by
      linarith [weightSum_split ν hτt.le]]
    exact Finset.sum_pos (fun k hk ↦ hν k (by linarith [(Finset.mem_Icc.mp hk).1]))
      ⟨τ + 1, Finset.mem_Icc.mpr ⟨le_rfl, hτt⟩⟩
  have hsum_vec : ∑ k ∈ Finset.Icc 1 t, ν k • x k =
      (∑ k ∈ Finset.Icc 1 τ, ν k • x k) + ∑ k ∈ Finset.Icc (τ + 1) t, ν k • x k := by
    rw [← Finset.sum_union]
    · congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    · rw [Finset.disjoint_left]; intro k hk₁ hk₂; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
  rw [weightedAvg_eq, weightedAvg_eq, truncWeightedAvg_eq, hsum_vec, smul_add, div_eq_mul_inv,
    mul_comm (weightSum ν τ), mul_smul, smul_inv_smul₀ hSτ.ne', div_eq_mul_inv,
    mul_comm (weightSum ν t - weightSum ν τ), mul_smul, smul_inv_smul₀ hdiff_pos.ne']

/-! ### 3. Preliminary expected optimality and feasibility bounds (`lem-prel-est`) -/

/-- Per-iteration residual variance/smoothing noise term
$\beta_k = s_k \gamma_k \delta_k / (2 \alpha_{\min}) + 2 s_k^2 (M^2 + \gamma_k^2)$. -/
noncomputable def convexRateNoise {n m : ℕ} [NeZero m]
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (M : ℝ) (γ δ s : ℕ → ℝ) (k : ℕ) : ℝ :=
  (s k * γ k * δ k) / (2 * minConstraintNorm a) + 2 * (s k) ^ 2 * (M ^ 2 + (γ k) ^ 2)
/-- Unapplied definitional unfolding of `convexRateNoise`. -/
theorem convexRateNoise_def {n m : ℕ} [NeZero m]
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (M : ℝ) (γ δ s : ℕ → ℝ) :
    convexRateNoise a M γ δ s = fun k ↦ (s k * γ k * δ k) / (2 * minConstraintNorm a) +
      2 * (s k) ^ 2 * (M ^ 2 + (γ k) ^ 2) := by rfl
@[simp] theorem convexRateNoise_apply {n m : ℕ} [NeZero m]
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (M : ℝ) (γ δ s : ℕ → ℝ) (k : ℕ) :
    convexRateNoise a M γ δ s k = (s k * γ k * δ k) / (2 * minConstraintNorm a) +
      2 * (s k) ^ 2 * (M ^ 2 + (γ k) ^ 2) := by rfl

private lemma integral_finset_sum_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (I : Finset ℕ) (s : ℕ → ℝ) {u : ℕ → Ω → ℝ} {P : Measure Ω}
    (hu : ∀ k ∈ I, Integrable (u k) P) :
    Integrable (fun ω ↦ ∑ k ∈ I, s k * u k ω) P ∧
      ∫ ω, ∑ k ∈ I, s k * u k ω ∂P = ∑ k ∈ I, s k * ∫ ω, u k ω ∂P := by
  refine ⟨integrable_finsetSum I fun k hk ↦ (hu k hk).const_mul (s k), ?_⟩
  induction I using Finset.cons_induction with
  | empty => simp
  | cons k I hk ih =>
    simp_rw [Finset.sum_cons]
    rw [integral_add ((hu k (Finset.mem_cons_self k I)).const_mul _)
      (integrable_finsetSum I fun j hj ↦ (hu j (Finset.mem_cons.mpr (.inr hj))).const_mul _),
      integral_const_mul, ih fun j hj ↦ hu j (Finset.mem_cons.mpr (.inr hj))]

private lemma integral_le_of_ae_le_add_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {lhs u v : Ω → ℝ} {c : ℝ}
    (hlhs : Integrable lhs P) (hu : Integrable u P) (hv : Integrable v P)
    (h : lhs ≤ᵐ[P] fun ω ↦ (u ω + v ω) + c) :
    ∫ ω, lhs ω ∂P ≤ ∫ ω, u ω ∂P + ∫ ω, v ω ∂P + c := by
  have h1 : Integrable (fun ω ↦ u ω + v ω) P := hu.add hv
  have h2 : Integrable (fun ω ↦ (u ω + v ω) + c) P := h1.add (integrable_const c)
  have hint := integral_mono_ae hlhs h2 h
  rw [integral_add h1 (integrable_const c), integral_add hu hv] at hint
  simpa [probReal_univ] using hint

private lemma integrable_infDist_of_integrable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hne : X.Nonempty)
    {z : Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hz : Integrable z P) : Integrable (fun ω ↦ Metric.infDist (z ω) X) P := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine (hz.norm.add (integrable_const ‖x₀‖)).mono'
    ((Metric.continuous_infDist_pt X).comp_aestronglyMeasurable hz.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg Metric.infDist_nonneg]
  exact (Metric.infDist_le_dist_of_mem hx₀).trans (dist_le_norm_add_norm (z ω) x₀)

private lemma integrable_sq_infDist_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hne : X.Nonempty)
    {z : Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hz : MemLp z 2 P) : Integrable (fun ω ↦ (Metric.infDist (z ω) X) ^ 2) P := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine ((hz.sub (memLp_const x₀)).norm.integrable_sq).mono'
    (((Metric.continuous_infDist_pt X).pow 2).comp_aestronglyMeasurable hz.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ Metric.infDist_nonneg
    (by simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hx₀) 2

private lemma integrable_obj_iter {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg_sub : ∀ z, g z ∈ subdiff f z)
    {z : Ω → EuclideanSpace ℝ (Fin n)} {M : ℝ} (hM : 0 ≤ M)
    {P : Measure Ω} [IsProbabilityMeasure P] (hz_int : Integrable z P)
    (hbdd : ∀ᵐ ω ∂P, ‖g (z ω)‖ ≤ M) : Integrable (fun ω ↦ f (z ω)) P := by
  obtain ⟨g₀, hg₀⟩ := subdiff_nonempty hf 0
  refine ((hz_int.norm.const_mul (M + ‖g₀‖)).add (integrable_const |f 0|)).mono'
    ((continuous_of_convexOn_univ hf).comp_aestronglyMeasurable hz_int.aestronglyMeasurable) ?_
  filter_upwards [hbdd] with ω hω
  have hlow := mem_subdiff_iff.mp hg₀ (z ω); rw [sub_zero] at hlow
  have hup := mem_subdiff_iff.mp (hg_sub (z ω)) 0; rw [zero_sub] at hup
  have hcs₁ := neg_le_of_abs_le (abs_real_inner_le_norm g₀ (z ω))
  have hcs₂ := neg_le_of_abs_le (abs_real_inner_le_norm (g (z ω)) (-z ω)); rw [norm_neg] at hcs₂
  have h2 := mul_le_mul_of_nonneg_right hω (norm_nonneg (z ω))
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_le]
  have := add_mul M ‖g₀‖ ‖z ω‖; have := mul_nonneg hM (norm_nonneg (z ω))
  have := mul_nonneg (norm_nonneg g₀) (norm_nonneg (z ω))
  refine ⟨?_, ?_⟩ <;> linarith [le_abs_self (f 0), neg_le_abs (f 0)]

private lemma integrable_weightedAvg {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (s : ℕ → ℝ) {x : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hx_int : ∀ k, 1 ≤ k → Integrable (x k) P) (t : ℕ) :
    Integrable (fun ω ↦ weightedAvg s (fun k ↦ x k ω) t) P := by
  rw [show (fun ω ↦ weightedAvg s (fun k ↦ x k ω) t) =
      (weightSum s t)⁻¹ • ∑ k ∈ Finset.Icc 1 t, s k • x k by
    ext ω; rw [weightedAvg_eq]; simp [Finset.sum_apply]]
  exact (integrable_finsetSum' (Finset.Icc 1 t) fun k hk ↦
    (hx_int k (Finset.mem_Icc.mp hk).1).smul (s k)).smul (weightSum s t)⁻¹

private lemma integrable_obj_weightedAvg {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {s : ℕ → ℝ} (hs : ∀ k, 1 ≤ k → 0 < s k)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hx_int : ∀ k, 1 ≤ k → Integrable (x k) P)
    (hfx_int : ∀ k, 1 ≤ k → Integrable (fun ω ↦ f (x k ω)) P) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ f (weightedAvg s (fun k ↦ x k ω) t)) P := by
  let xAv : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ weightedAvg s (fun k ↦ x k ω) t
  have hxAv_int : Integrable xAv P := integrable_weightedAvg s hx_int t
  obtain ⟨g₀, hg₀⟩ := subdiff_nonempty hf 0
  let low : Ω → ℝ := fun ω ↦ f 0 - ‖g₀‖ * ‖xAv ω‖
  let up : Ω → ℝ := fun ω ↦ (weightSum s t)⁻¹ * ∑ k ∈ Finset.Icc 1 t, s k * f (x k ω)
  have hlow_int : Integrable low P := (integrable_const (f 0)).sub (hxAv_int.norm.const_mul ‖g₀‖)
  have hup_int : Integrable up P := ((integral_finset_sum_mul (Finset.Icc 1 t) s
    fun k hk ↦ hfx_int k (Finset.mem_Icc.mp hk).1).1).const_mul _
  refine (hlow_int.norm.add hup_int.norm).mono'
    ((continuous_of_convexOn_univ hf).comp_aestronglyMeasurable hxAv_int.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  have hsub := mem_subdiff_iff.mp hg₀ (xAv ω); rw [sub_zero] at hsub
  have h1 : low ω ≤ f (xAv ω) := by
    dsimp [low]; linarith [neg_le_of_abs_le (abs_real_inner_le_norm g₀ (xAv ω))]
  have h2 : f (xAv ω) ≤ up ω := convexOn_weightedAvg_le hf hs ht (fun k ↦ x k ω)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_le]
  refine ⟨?_, ?_⟩ <;> linarith [le_abs_self (low ω), neg_le_abs (low ω),
    le_abs_self (up ω), neg_le_abs (up ω)]

/-- Preliminary expected objective-value and feasibility-distance bounds for the $s$-weighted
ergodic iterate averages $x_t^{\mathrm{av}}$ of the random incremental penalty method in the
merely convex case ($\mu = 0$) with monotone diverging penalty sequence $\gamma_k \uparrow \infty$.
-/
theorem lem_prel_est {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ} [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_meas : Measurable g) (hg_sub : ∀ z, g z ∈ subdiff f z)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ i, a i ≠ 0) {b : Fin m → ℝ}
    (hopt_ne : (optimalSet f (feasibleSet a b)).Nonempty) {β : ℝ} (hβ_pos : 0 < β)
    (hβ : ∀ z, Metric.infDist z (feasibleSet a b) ≤
      β * ∑ i : Fin m, Metric.infDist z (constraintSet a b i))
    {ℱ : Filtration ℕ mΩ} {x₁ : Ω → EuclideanSpace ℝ (Fin n)} {idx : ℕ → Ω → Fin m}
    {P : Measure Ω} [IsProbabilityMeasure P] (hsamp : IsUniformConstraintSampling ℱ x₁ idx P)
    (hx₁_L2 : MemLp x₁ 2 P) {γ δ s : ℕ → ℝ} (hs : ∀ k, 1 ≤ k → 0 < s k)
    (hγ : ∀ k, 1 ≤ k → 0 < γ k) (hδ : ∀ k, 1 ≤ k → 0 < δ k)
    (hγ_mono : ∀ k, 1 ≤ k → γ k ≤ γ (k + 1)) (hγ_top : Tendsto γ atTop atTop)
    {M : ℝ} (hbdd : BoundedIterSubgrad g (feasibleSet a b)
      (randIncrementalIter g γ δ s a b x₁ idx) M P) :
    let x := randIncrementalIter g γ δ s a b x₁ idx
    let xAv := fun t ω ↦ weightedAvg s (fun k ↦ x k ω) t
    let S := weightSum s; let X := feasibleSet a b; let βSeq := convexRateNoise a M γ δ s
    (∀ t : ℕ, 1 ≤ t → ∀ xStar ∈ optimalSet f X,
      ∫ ω, f (xAv t ω) ∂P - optimalValue f X ≤
        (∫ ω, ‖x₁ ω - xStar‖ ^ 2 ∂P) / (2 * S t) + (∑ k ∈ Finset.Icc 1 t, βSeq k) / (2 * S t)) ∧
    ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ t : ℕ, k₁ ≤ t →
      ∫ ω, Metric.infDist (xAv t ω) X ∂P ≤
        (S k₁ / S t) * ∫ ω, Metric.infDist (xAv k₁ ω) X ∂P +
          ((m : ℝ) * β * (γ k₁)⁻¹ / S t) * ∫ ω, (Metric.infDist (x k₁ ω) X) ^ 2 ∂P +
          ((m : ℝ) * β * ∑ k ∈ Finset.Icc k₁ t, (γ k)⁻¹ * βSeq k) / S t := by
  intro x xAv S X βSeq
  rcases boundedIterSubgrad_iff.mp hbdd with ⟨hM_pos, hbdd_k⟩
  have hne : X.Nonempty := hopt_ne.mono optimalSet_subset
  have hcl : IsClosed X := isClosed_feasibleSet a b
  have hXconv : Convex ℝ X := convex_feasibleSet a b
  have hf_sc : StrongConvexOn Set.univ 0 f := strongConvexOn_zero.mpr hf
  have hxk_L2 : ∀ k, MemLp (x k) 2 P :=
    memLp_two_randIncrementalIter_of_ae_norm_le hg_meas hM_pos.le (fun j hj ↦ (hγ j hj).le)
      (fun j hj ↦ (hδ j hj).le) a b hsamp hx₁_L2 (fun j hj ↦ (hbdd_k j hj).mono fun _ h ↦ h.1)
  have hxk_int : ∀ k, Integrable (x k) P := fun k ↦ (hxk_L2 k).integrable one_le_two
  have hfk_int : ∀ k, 1 ≤ k → Integrable (fun ω ↦ f (x k ω)) P := fun k hk ↦
    integrable_obj_iter hf hg_sub hM_pos.le (hxk_int k) ((hbdd_k k hk).mono fun _ h ↦ h.1)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  constructor
  · intro t ht xStar hxStar
    have hxStar_mem : xStar ∈ X := (mem_optimalSet_iff.mp hxStar).1
    have hstep_exp : ∀ k : ℕ, 1 ≤ k → 2 * s k * (∫ ω, f (x k ω) ∂P - optimalValue f X) ≤
        (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P - ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂P) + βSeq k := by
      intro k hk
      have hcond := lem_key_improved hf_sc le_rfl hg_meas hg_sub hγ hδ hs ha hne hβ_pos hβ
        hsamp hx₁_L2 hbdd hxStar_mem (η := 0) ⟨le_rfl, zero_le_one⟩ hk
      have hcond' : P[fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 2 | ℱ k] ≤ᵐ[P]
          fun ω ↦ (‖x k ω - xStar‖ ^ 2 + 2 * s k * (f xStar - f (x k ω))) + βSeq k := by
        filter_upwards [hcond] with ω hω
        have : 0 ≤ 2 * s k * (γ k / ((m : ℝ) * β)) * Metric.infDist (x k ω) X := by
          have := hs k hk; have := hγ k hk
          have := Metric.infDist_nonneg (x := x k ω) (s := X); positivity
        dsimp [x, X, βSeq] at hω ⊢; rw [convexRateNoise_apply]; linarith
      have hrhs1 : Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) P :=
        ((hxk_L2 k).sub (memLp_const xStar)).norm.integrable_sq
      have hrhs2 : Integrable (fun ω ↦ f xStar - f (x k ω)) P :=
        (integrable_const (f xStar)).sub (hfk_int k hk)
      have hint_le := integral_le_of_ae_le_add_const integrable_condExp hrhs1
        (hrhs2.const_mul (2 * s k)) hcond'
      rw [integral_condExp (ℱ.le k), integral_const_mul,
        integral_sub (integrable_const _) (hfk_int k hk)] at hint_le
      simp only [integral_const, probReal_univ, one_smul] at hint_le
      rw [optimalValue_eq_of_mem_optimalSet hxStar]; linarith
    have hsum_ineq : ∑ k ∈ Finset.Icc 1 t, 2 * s k * (∫ ω, f (x k ω) ∂P - optimalValue f X) ≤
        ∫ ω, ‖x₁ ω - xStar‖ ^ 2 ∂P + ∑ k ∈ Finset.Icc 1 t, βSeq k := by
      have h1 := Finset.sum_le_sum (s := Finset.Icc 1 t) fun k hk ↦
        hstep_exp k (Finset.mem_Icc.mp hk).1
      rw [Finset.sum_add_distrib, sum_Icc_sub (fun k ↦ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P) ht,
        show x 1 = x₁ from randIncrementalIter_one g γ δ s a b x₁ idx] at h1
      linarith [integral_nonneg (μ := P) fun ω ↦ sq_nonneg ‖x (t + 1) ω - xStar‖]
    obtain ⟨hsum_f_int, hsum_f_eq⟩ := integral_finset_sum_mul (Finset.Icc 1 t) s
      fun k hk ↦ hfk_int k (Finset.mem_Icc.mp hk).1
    have hjensen_int : ∫ ω, f (xAv t ω) ∂P ≤
        (S t)⁻¹ * ∑ k ∈ Finset.Icc 1 t, s k * ∫ ω, f (x k ω) ∂P := by
      have hint := integral_mono (integrable_obj_weightedAvg hf hs (fun k _ ↦ hxk_int k) hfk_int ht)
        (hsum_f_int.const_mul (S t)⁻¹) fun ω ↦ convexOn_weightedAvg_le hf hs ht (fun k ↦ x k ω)
      rwa [integral_const_mul, hsum_f_eq] at hint
    have hSt_pos : 0 < S t := weightSum_pos hs ht
    have hmul_j : 2 * S t * ∫ ω, f (xAv t ω) ∂P ≤
        ∑ k ∈ Finset.Icc 1 t, 2 * (s k * ∫ ω, f (x k ω) ∂P) :=
      (mul_le_mul_of_nonneg_left hjensen_int (by positivity : 0 ≤ 2 * S t)).trans_eq
        (by rw [show 2 * S t * ((S t)⁻¹ * ∑ k ∈ Finset.Icc 1 t, s k * ∫ ω, f (x k ω) ∂P) =
              2 * ∑ k ∈ Finset.Icc 1 t, s k * ∫ ω, f (x k ω) ∂P by field_simp [hSt_pos.ne'],
            Finset.mul_sum])
    have hsum_lhs : ∑ k ∈ Finset.Icc 1 t, 2 * s k * (∫ ω, f (x k ω) ∂P - optimalValue f X) =
        (∑ k ∈ Finset.Icc 1 t, 2 * (s k * ∫ ω, f (x k ω) ∂P)) - 2 * S t * optimalValue f X := by
      simp_rw [show ∀ k, 2 * s k * (∫ ω, f (x k ω) ∂P - optimalValue f X) =
        2 * (s k * ∫ ω, f (x k ω) ∂P) - 2 * optimalValue f X * s k from fun _ ↦ by ring,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp [S]; rw [weightSum_apply]; ring
    rw [← add_div, le_div_iff₀ (by positivity : 0 < 2 * S t)]; linarith
  · have hstep_dist : ∀ k : ℕ, 1 ≤ k → ∫ ω, (Metric.infDist (x (k + 1) ω) X) ^ 2 ∂P ≤
        ∫ ω, (Metric.infDist (x k ω) X) ^ 2 ∂P -
          2 * s k * (γ k / ((m : ℝ) * β) - M) * ∫ ω, Metric.infDist (x k ω) X ∂P + βSeq k := by
      intro k hk
      have hidx_m := ((isUniformConstraintSampling_iff.mp hsamp).2.1 k hk).mono
        (ℱ.le (k + 1)) le_rfl
      have hrand_int :
          Integrable (fun ω ↦ Metric.infDist (x k ω) (constraintSet a b (idx k ω))) P := by
        rw [show (fun ω ↦ Metric.infDist (x k ω) (constraintSet a b (idx k ω))) = ∑ i : Fin m,
            (idx k ⁻¹' {i}).indicator (fun ω' ↦ Metric.infDist (x k ω') (constraintSet a b i)) by
          ext ω; simp only [Finset.sum_apply]; rw [Finset.sum_eq_single (idx k ω)]
          · simp [Set.indicator_of_mem]
          · intro i _ hi
            simp [Set.indicator_of_notMem (show ω ∉ idx k ⁻¹' {i} from fun h ↦ hi h.symm)]
          · intro h; exact absurd (Finset.mem_univ _) h]
        refine integrable_finsetSum' Finset.univ fun i _ ↦ ?_
        have hne_i : (constraintSet a b i).Nonempty := by
          rw [constraintSet_eq_halfspace]; exact Optimization.nonempty_halfspace (ha i) (b i)
        exact (integrable_infDist_of_integrable hne_i (hxk_int k)).indicator
          (hidx_m (measurableSet_singleton i))
      have hpt : (fun ω ↦ (Metric.infDist (x (k + 1) ω) X) ^ 2) ≤ᵐ[P]
          fun ω ↦ (((Metric.infDist (x k ω) X) ^ 2 + 2 * s k * M * Metric.infDist (x k ω) X) +
            (-(2 * s k * γ k) *
              Metric.infDist (x k ω) (constraintSet a b (idx k ω)))) + βSeq k := by
        filter_upwards [hbdd_k k hk] with ω hω
        let px := euclideanProj X (x k ω)
        have hpx_mem : px ∈ X := euclideanProj_mem hne hcl hXconv (x k ω)
        have hiter := lem_basic_iter hf_sc le_rfl hg_sub (fun j hj ↦ (hγ j hj).le) hδ
          (fun j hj ↦ (hs j hj).le) ha (x₁ ω) (fun j ↦ idx j ω) hpx_mem hk
        have hd_next : (Metric.infDist (x (k + 1) ω) X) ^ 2 ≤ ‖x (k + 1) ω - px‖ ^ 2 :=
          pow_le_pow_left₀ Metric.infDist_nonneg
            (by simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hpx_mem) 2
        have hd_cur : ‖x k ω - px‖ ^ 2 = (Metric.infDist (x k ω) X) ^ 2 := by
          rw [norm_sub_euclideanProj_eq_infDist hne hcl hXconv (x k ω)]
        have hf_proj := (sub_proj_fvalues_bounds hf_sc le_rfl hne hcl hXconv hg_sub hω.1 hω.2).1
        have hsq : (‖g (x k ω)‖ + γ k) ^ 2 ≤ 2 * (M ^ 2 + (γ k) ^ 2) := by
          have := pow_le_pow_left₀ (by linarith [norm_nonneg (g (x k ω)), hγ k hk])
            (by linarith [hω.1] : ‖g (x k ω)‖ + γ k ≤ M + γ k) 2
          nlinarith [sq_nonneg (M - γ k)]
        have hmul_f := mul_le_mul_of_nonneg_left hf_proj (by linarith [hs k hk] : 0 ≤ 2 * s k)
        have hmul_sq := mul_le_mul_of_nonneg_left hsq (sq_nonneg (s k))
        dsimp only at hiter; dsimp [x, px, βSeq] at hiter hd_next hd_cur hf_proj hmul_f hmul_sq ⊢
        simp only [randIncrementalIter_apply, zero_mul, zero_div, sub_zero, one_mul]
          at hiter hd_next hd_cur hf_proj hmul_f hmul_sq ⊢
        rw [convexRateNoise_apply]; linarith
      have hd0_int := integrable_sq_infDist_of_memLp hne (hxk_L2 k)
      have hinf_int := integrable_infDist_of_integrable hne (hxk_int k)
      have hdet0_int : Integrable
          (fun ω ↦ (Metric.infDist (x k ω) X) ^ 2 + 2 * s k * M * Metric.infDist (x k ω) X) P :=
        hd0_int.add (hinf_int.const_mul (2 * s k * M))
      have hint_pt := integral_le_of_ae_le_add_const
        (integrable_sq_infDist_of_memLp hne (hxk_L2 (k + 1)))
        hdet0_int (hrand_int.const_mul (-(2 * s k * γ k))) hpt
      rw [integral_add hd0_int (hinf_int.const_mul _), integral_const_mul,
        integral_const_mul] at hint_pt
      have hhoff := condExp_infDist_constraintSet_ge_hoffman hg_meas γ δ s ha b hβ_pos hβ
        hsamp hk (hxk_int k)
      have hint_hoff := integral_mono_ae (hinf_int.div_const ((m : ℝ) * β)) integrable_condExp hhoff
      simp_rw [div_eq_inv_mul] at hint_hoff
      rw [integral_condExp (ℱ.le k), integral_const_mul] at hint_hoff
      have hmul_hoff := mul_le_mul_of_nonneg_left hint_hoff
        (by have := hs k hk; have := hγ k hk; positivity : 0 ≤ 2 * s k * γ k)
      have halg : -(2 * s k * γ k) * (((m : ℝ) * β)⁻¹ * ∫ ω, Metric.infDist (x k ω) X ∂P) +
            2 * s k * M * ∫ ω, Metric.infDist (x k ω) X ∂P =
          -(2 * s k * (γ k / ((m : ℝ) * β) - M) * ∫ ω, Metric.infDist (x k ω) X ∂P) := by ring
      linarith
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hγ_top.eventually (Ici_mem_atTop (2 * (m : ℝ) * β * M)))
    let k₁ := max K 1; have hk₁ : 1 ≤ k₁ := le_max_right K 1
    refine ⟨k₁, hk₁, fun t ht ↦ ?_⟩
    have hstep_div : ∀ k : ℕ, k₁ ≤ k → (s k * ∫ ω, Metric.infDist (x k ω) X ∂P) / ((m : ℝ) * β) ≤
        ((γ k)⁻¹ * ∫ ω, (Metric.infDist (x k ω) X) ^ 2 ∂P -
          (γ (k + 1))⁻¹ * ∫ ω, (Metric.infDist (x (k + 1) ω) X) ^ 2 ∂P) + (γ k)⁻¹ * βSeq k := by
      intro k hk
      have hk1 : 1 ≤ k := hk₁.trans hk
      have hγ_ge : 2 * (m : ℝ) * β * M ≤ γ k := hK k ((le_max_left K 1).trans hk)
      have hγk_pos : 0 < γ k := hγ k hk1; have hmβ_pos : 0 < (m : ℝ) * β := mul_pos hm_pos hβ_pos
      have hcoef : γ k / (2 * ((m : ℝ) * β)) ≤ γ k / ((m : ℝ) * β) - M := by
        have h1 : M ≤ γ k / (2 * ((m : ℝ) * β)) := (le_div_iff₀ (by positivity)).mpr (by linarith)
        linarith [show γ k / ((m : ℝ) * β) = 2 * (γ k / (2 * ((m : ℝ) * β))) by ring]
      have h2 : s k * γ k / ((m : ℝ) * β) * ∫ ω, Metric.infDist (x k ω) X ∂P ≤
          2 * s k * (γ k / ((m : ℝ) * β) - M) * ∫ ω, Metric.infDist (x k ω) X ∂P := by
        have hsk_pos := hs k hk1
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcoef (by positivity : 0 ≤ 2 * s k))
          (integral_nonneg (μ := P) fun ω ↦ Metric.infDist_nonneg (x := x k ω) (s := X))
        rwa [show 2 * s k * (γ k / (2 * ((m : ℝ) * β))) = s k * γ k / ((m : ℝ) * β) by ring] at hmul
      have h3 : ∫ ω, (Metric.infDist (x (k + 1) ω) X) ^ 2 ∂P ≤
          ∫ ω, (Metric.infDist (x k ω) X) ^ 2 ∂P -
            s k * γ k / ((m : ℝ) * β) * ∫ ω, Metric.infDist (x k ω) X ∂P + βSeq k := by
        linarith [hstep_dist k hk1]
      have hmul_inv := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hγk_pos.le)
      have hdrop := mul_le_mul_of_nonneg_right (inv_anti₀ hγk_pos (hγ_mono k hk1))
        (integral_nonneg (μ := P) fun ω ↦ sq_nonneg (Metric.infDist (x (k + 1) ω) X))
      have hid_mid : (γ k)⁻¹ * (s k * γ k / ((m : ℝ) * β) * ∫ ω, Metric.infDist (x k ω) X ∂P) =
          (s k * ∫ ω, Metric.infDist (x k ω) X ∂P) / ((m : ℝ) * β) := by
        field_simp [hγk_pos.ne', hmβ_pos.ne']
      linarith
    have hsum_tail : ∑ k ∈ Finset.Icc k₁ t, s k * ∫ ω, Metric.infDist (x k ω) X ∂P ≤
        (m : ℝ) * β * (γ k₁)⁻¹ * ∫ ω, (Metric.infDist (x k₁ ω) X) ^ 2 ∂P +
          (m : ℝ) * β * ∑ k ∈ Finset.Icc k₁ t, (γ k)⁻¹ * βSeq k := by
      have h1 := Finset.sum_le_sum (s := Finset.Icc k₁ t) fun k hk ↦
        hstep_div k (Finset.mem_Icc.mp hk).1
      rw [← Finset.sum_div, Finset.sum_add_distrib,
        sum_Icc_sub (fun k ↦ (γ k)⁻¹ * ∫ ω, (Metric.infDist (x k ω) X) ^ 2 ∂P) ht,
        div_le_iff₀ (mul_pos hm_pos hβ_pos)] at h1
      have hnn : 0 ≤ (γ (t + 1))⁻¹ * ∫ ω, (Metric.infDist (x (t + 1) ω) X) ^ 2 ∂P :=
        mul_nonneg (inv_nonneg.mpr (hγ (t + 1) (by omega)).le)
          (integral_nonneg (μ := P) fun ω ↦ sq_nonneg (Metric.infDist (x (t + 1) ω) X))
      nlinarith [mul_pos hm_pos hβ_pos]
    have hsub_sum : ∑ k ∈ Finset.Icc (k₁ + 1) t, s k * ∫ ω, Metric.infDist (x k ω) X ∂P ≤
        ∑ k ∈ Finset.Icc k₁ t, s k * ∫ ω, Metric.infDist (x k ω) X ∂P :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun k hk _ ↦ mul_nonneg (hs k (hk₁.trans (Finset.mem_Icc.mp hk).1)).le
          (integral_nonneg (μ := P) fun ω ↦ Metric.infDist_nonneg (x := x k ω) (s := X)))
    obtain ⟨htail_int, htail_eq⟩ := integral_finset_sum_mul (Finset.Icc (k₁ + 1) t) s
      fun k _ ↦ integrable_infDist_of_integrable hne (hxk_int k)
    have hsplit_int : S t * ∫ ω, Metric.infDist (xAv t ω) X ∂P ≤
        S k₁ * ∫ ω, Metric.infDist (xAv k₁ ω) X ∂P +
          ∑ k ∈ Finset.Icc (k₁ + 1) t, s k * ∫ ω, Metric.infDist (x k ω) X ∂P := by
      have hxAv_t_int := integrable_infDist_of_integrable hne
        (integrable_weightedAvg s (fun k _ ↦ hxk_int k) t)
      have hxAv_k1_int := integrable_infDist_of_integrable hne
        (integrable_weightedAvg s (fun k _ ↦ hxk_int k) k₁)
      have hsum_rhs_int : Integrable (fun ω ↦ S k₁ * Metric.infDist (xAv k₁ ω) X +
          ∑ k ∈ Finset.Icc (k₁ + 1) t, s k * Metric.infDist (x k ω) X) P :=
        (hxAv_k1_int.const_mul (S k₁)).add htail_int
      have hint := integral_mono (hxAv_t_int.const_mul (S t)) hsum_rhs_int fun ω ↦
        weightSum_mul_convexOn_weightedAvg_le_split (convexOn_infDist hXconv) hs hk₁ ht
          (fun k ↦ x k ω)
      rwa [integral_const_mul, integral_add (hxAv_k1_int.const_mul _) htail_int,
        integral_const_mul, htail_eq] at hint
    have hSt_pos : 0 < S t := weightSum_pos hs (hk₁.trans ht)
    have hmul := mul_le_mul_of_nonneg_left
      (hsplit_int.trans (add_le_add le_rfl (hsub_sum.trans hsum_tail))) (inv_nonneg.mpr hSt_pos.le)
    rw [inv_mul_cancel_left₀ hSt_pos.ne'] at hmul; exact hmul.trans_eq (by ring)

/-! ### 4. Convergence rate in the merely convex case (`prop-converg_rate`) -/

private lemma inv_weightSum_convexStepSeq_isBigO {c g : ℝ} (hg : 0 < g)
    (hc : c ∈ Set.Ico (1 / 2 : ℝ) 1) :
    (fun t : ℕ ↦ (weightSum (convexStepSeq c g) t)⁻¹) =O[atTop]
      (fun t : ℕ ↦ (Real.log (t : ℝ)) ^ ((1 : ℝ) / 2 + 3 * g / 2) / (t : ℝ) ^ (1 - c)) := by
  let p : ℝ := (1 : ℝ) / 2 + 3 * g / 2
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc.2
  have ht_pow := (tendsto_rpow_atTop h1c_pos).comp tendsto_natCast_atTop_atTop
  refine IsBigO.of_bound (2 * (1 - c) * (2 : ℝ) ^ p) ?_
  filter_upwards [eventually_ge_atTop 2, ht_pow.eventually (Ici_mem_atTop 2)] with t ht2 htpow
  have ht1 : 1 ≤ t := by omega
  have ht_pos : 0 < (t : ℝ) := by positivity
  have hlogt_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast ht2)
  have hS_pos := weightSum_pos (fun k hk ↦ convexStepSeq_pos c g hk) ht1
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le),
    Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hlogt_pos.le p) (by positivity))]
  have hge := weightSum_convexStepSeq_ge hg hc ht1
  rw [show (1 + 3 * g) / 2 = p by dsimp [p]; ring] at hge
  have hnum : (1 / 2 : ℝ) * (t : ℝ) ^ (1 - c) ≤ ((t : ℝ) + 1) ^ (1 - c) - 1 := by
    have := Real.rpow_le_rpow ht_pos.le (by linarith : (t : ℝ) ≤ (t : ℝ) + 1) h1c_pos.le
    linarith [show (2 : ℝ) ≤ (t : ℝ) ^ (1 - c) from htpow]
  have hlog2 : Real.log ((t : ℝ) + 1) ≤ 2 * Real.log (t : ℝ) := by
    have ht2' : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    exact (Real.log_le_log (by positivity)
      (by nlinarith : (t : ℝ) + 1 ≤ (t : ℝ) ^ (2 : ℕ))).trans_eq (by rw [Real.log_pow]; norm_num)
  have hrpow_log : (Real.log ((t : ℝ) + 1)) ^ p ≤ (2 : ℝ) ^ p * (Real.log (t : ℝ)) ^ p :=
    (Real.rpow_le_rpow (log_nat_add_one_pos ht1).le hlog2 hp_pos.le).trans_eq
      (Real.mul_rpow (by norm_num) hlogt_pos.le)
  have hS_lower : ((1 / 2 : ℝ) * (t : ℝ) ^ (1 - c)) /
      ((1 - c) * ((2 : ℝ) ^ p * (Real.log (t : ℝ)) ^ p)) ≤ weightSum (convexStepSeq c g) t :=
    (div_le_div_of_nonneg_right hnum (by positivity)).trans
      ((div_le_div_of_nonneg_left (by linarith [hnum, Real.rpow_nonneg ht_pos.le (1 - c)])
        (mul_pos h1c_pos (Real.rpow_pos_of_pos (log_nat_add_one_pos ht1) p))
        (mul_le_mul_of_nonneg_left hrpow_log h1c_pos.le)).trans hge)
  refine (inv_anti₀ (by positivity) hS_lower).trans_eq ?_
  have hrp_pos := Real.rpow_pos_of_pos hlogt_pos p
  have htp_pos := Real.rpow_pos_of_pos ht_pos (1 - c)
  field_simp [h1c_pos.ne', hrp_pos.ne', htp_pos.ne']

/-- Expected objective residual rate
$|\mathbb{E}[f(x_t^{\mathrm{av}})] - f^*| = O((\ln t)^{1/2 + 3g/2} / t^{1 - c})$ in the merely
convex case for any positive schedule $(\gamma, \delta, s)$ with monotone
$\gamma_k \le \gamma_{k+1}$, $s_k = \Theta(1 / (k^c (\ln(k + 1))^{(1 + 3g)/2}))$,
$\gamma_k = \Theta((\ln(k + 1))^g)$, and $\delta_k = O(1 / k^d)$ ($g > 0$, $c \in [1/2, 1)$,
$d > 1/2$). -/
theorem prop_converg_rate_isTheta {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ} [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {gMap : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_meas : Measurable gMap) (hg_sub : ∀ z, gMap z ∈ subdiff f z)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ i, a i ≠ 0) {b : Fin m → ℝ}
    (hopt_ne : (optimalSet f (feasibleSet a b)).Nonempty)
    {ℱ : Filtration ℕ mΩ} {x₁ : Ω → EuclideanSpace ℝ (Fin n)} {idx : ℕ → Ω → Fin m}
    {P : Measure Ω} [IsProbabilityMeasure P] (hsamp : IsUniformConstraintSampling ℱ x₁ idx P)
    (hx₁_L2 : MemLp x₁ 2 P) {c g d : ℝ} (hg : 0 < g) (hc : c ∈ Set.Ico (1 / 2 : ℝ) 1)
    (hd : 1 / 2 < d) {γ δ s : ℕ → ℝ} (hs_pos : ∀ k, 1 ≤ k → 0 < s k)
    (hγ_pos : ∀ k, 1 ≤ k → 0 < γ k) (hδ_pos : ∀ k, 1 ≤ k → 0 < δ k)
    (hγ_mono : ∀ k, 1 ≤ k → γ k ≤ γ (k + 1)) (hs_theta : s =Θ[atTop] convexStepSeq c g)
    (hγ_theta : γ =Θ[atTop] convexPenSeq g) (hδ_bigO : δ =O[atTop] convexSmoothSeq d)
    {M : ℝ} (hbdd : BoundedIterSubgrad gMap (feasibleSet a b)
      (randIncrementalIter gMap γ δ s a b x₁ idx) M P) :
    let x := randIncrementalIter gMap γ δ s a b x₁ idx
    (fun t : ℕ ↦ |∫ ω, f (weightedAvg s (fun k ↦ x k ω) t) ∂P - optimalValue f (feasibleSet a b)|)
      =O[atTop]
        (fun t : ℕ ↦ (Real.log (t : ℝ)) ^ ((1 : ℝ) / 2 + 3 * g / 2) / (t : ℝ) ^ (1 - c)) := by
  intro x; let X := feasibleSet a b
  have hne : X.Nonempty := hopt_ne.mono optimalSet_subset
  have hne_inter : (Optimization.halfspaceInter a b).Nonempty := by
    rwa [← feasibleSet_eq_halfspaceInter]
  have hβ_bound : ∀ z, Metric.infDist z X ≤
      Optimization.hoffmanConst a * ∑ i : Fin m, Metric.infDist z (constraintSet a b i) :=
    fun z ↦ by
      rw [show X = Optimization.halfspaceInter a b from feasibleSet_eq_halfspaceInter a b]
      simpa only [constraintSet_eq_halfspace] using
        Optimization.infDist_halfspaceInter_le_hoffmanConst_mul_sum a hne_inter z
  obtain ⟨hsched, hS_theta, _⟩ :=
    lem_parameters_isTheta hg hc hd hγ_pos hδ_pos hs_pos hs_theta hγ_theta hδ_bigO
  rcases penaltyStepSchedule_iff.mp hsched with ⟨_, _, _, hγ_top, _, hsum_prod, hsum_sqγ⟩
  obtain ⟨hprel_f, k₁, hk₁, hprel_d⟩ := lem_prel_est hf hg_meas hg_sub ha hopt_ne
    (Optimization.hoffmanConst_pos a) hβ_bound hsamp hx₁_L2 hs_pos hγ_pos hδ_pos hγ_mono hγ_top hbdd
  obtain ⟨xStar, hxStar⟩ := hopt_ne
  obtain ⟨gStar, _, _, hlow_pt⟩ := exists_mem_subdiff_sub_optimalValue_ge hf hne
    (isClosed_feasibleSet a b) (convex_feasibleSet a b) hxStar
  let βSeq := convexRateNoise a M γ δ s
  have hβ_nn : ∀ k, 1 ≤ k → 0 ≤ βSeq k := fun k hk ↦ by
    dsimp [βSeq]; rw [convexRateNoise_apply]
    have := hs_pos k hk; have := hγ_pos k hk; have := hδ_pos k hk; have := minConstraintNorm_pos ha
    positivity
  have hβ_sum : Summable (fun j : ℕ ↦ βSeq (j + 1)) := by
    rw [show (fun j : ℕ ↦ βSeq (j + 1)) = fun j : ℕ ↦
        (2 * minConstraintNorm a)⁻¹ * (s (j + 1) * γ (j + 1) * δ (j + 1)) +
          2 * M ^ 2 * (s (j + 1)) ^ 2 + 2 * ((s (j + 1)) ^ 2 * (γ (j + 1)) ^ 2) by
      ext j; dsimp [βSeq]; rw [convexRateNoise_apply]; ring]
    exact ((hsum_prod.mul_left _).add (hsched.summable_sq_step.mul_left _)).add
      (hsum_sqγ.mul_left _)
  let Bsum : ℝ := ∑' j : ℕ, βSeq (j + 1)
  have hβ_part : ∀ t : ℕ, ∑ k ∈ Finset.Icc 1 t, βSeq k ≤ Bsum := fun t ↦ by
    rw [sum_Icc_one_eq_sum_range]
    exact hβ_sum.sum_le_tsum (Finset.range t) fun j _ ↦ hβ_nn (j + 1) (Nat.le_add_left 1 j)
  have hγ_ge_k₁ : ∀ k : ℕ, k₁ ≤ k → γ k₁ ≤ γ k := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact ih.trans (hγ_mono k (hk₁.trans hk))
  have hβ_tail : ∀ t : ℕ, k₁ ≤ t → ∑ k ∈ Finset.Icc k₁ t, (γ k)⁻¹ * βSeq k ≤ (γ k₁)⁻¹ * Bsum := by
    intro t _
    have h1 : ∑ k ∈ Finset.Icc k₁ t, (γ k)⁻¹ * βSeq k ≤
        (γ k₁)⁻¹ * ∑ k ∈ Finset.Icc k₁ t, βSeq k := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_ge := (Finset.mem_Icc.mp hk).1
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (hγ_pos k₁ hk₁) (hγ_ge_k₁ k hk_ge))
        (hβ_nn k (hk₁.trans hk_ge))
    have h2 : ∑ k ∈ Finset.Icc k₁ t, βSeq k ≤ Bsum :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨hk₁.trans (Finset.mem_Icc.mp hk).1,
          (Finset.mem_Icc.mp hk).2⟩)
        (fun k hk _ ↦ hβ_nn k (Finset.mem_Icc.mp hk).1)).trans (hβ_part t)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (hγ_pos k₁ hk₁).le))
  rcases boundedIterSubgrad_iff.mp hbdd with ⟨hM_pos, hbdd_k⟩
  have hxk_int : ∀ k, Integrable (x k) P := fun k ↦
    (memLp_two_randIncrementalIter_of_ae_norm_le hg_meas hM_pos.le (fun j hj ↦ (hγ_pos j hj).le)
      (fun j hj ↦ (hδ_pos j hj).le) a b hsamp hx₁_L2
      (fun j hj ↦ (hbdd_k j hj).mono fun _ h ↦ h.1) k).integrable one_le_two
  have hfk_int : ∀ k, 1 ≤ k → Integrable (fun ω ↦ f (x k ω)) P := fun k hk ↦
    integrable_obj_iter hf hg_sub hM_pos.le (hxk_int k) ((hbdd_k k hk).mono fun _ h ↦ h.1)
  let C₁ : ℝ := ((∫ ω, ‖x₁ ω - xStar‖ ^ 2 ∂P) + Bsum) / 2
  let βH : ℝ := Optimization.hoffmanConst a
  let C₂ : ℝ := ‖gStar‖ * (weightSum s k₁ *
      ∫ ω, Metric.infDist (weightedAvg s (fun k ↦ x k ω) k₁) X ∂P +
      (m : ℝ) * βH * (γ k₁)⁻¹ * ∫ ω, (Metric.infDist (x k₁ ω) X) ^ 2 ∂P +
      (m : ℝ) * βH * ((γ k₁)⁻¹ * Bsum))
  have hres_inv : (fun t : ℕ ↦ |∫ ω, f (weightedAvg s (fun k ↦ x k ω) t) ∂P - optimalValue f X|)
      =O[atTop] (fun t : ℕ ↦ (weightSum s t)⁻¹) := by
    refine IsBigO.of_bound (max C₁ C₂) ?_; filter_upwards [eventually_ge_atTop k₁] with t ht
    have ht1 : 1 ≤ t := hk₁.trans ht
    have hSt_pos : 0 < weightSum s t := weightSum_pos hs_pos ht1
    rw [Real.norm_eq_abs, abs_abs, Real.norm_of_nonneg (inv_nonneg.mpr hSt_pos.le)]
    have hup : ∫ ω, f (weightedAvg s (fun k ↦ x k ω) t) ∂P - optimalValue f X ≤
        max C₁ C₂ * (weightSum s t)⁻¹ := by
      have h2 : (∫ ω, ‖x₁ ω - xStar‖ ^ 2 ∂P) / (2 * weightSum s t) +
          (∑ k ∈ Finset.Icc 1 t, βSeq k) / (2 * weightSum s t) ≤ C₁ * (weightSum s t)⁻¹ := by
        rw [← add_div, div_mul_eq_div_div, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (add_le_add le_rfl (hβ_part t)) zero_le_two)
          (inv_nonneg.mpr hSt_pos.le)
      exact ((hprel_f t ht1 xStar hxStar).trans h2).trans
        (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (inv_nonneg.mpr hSt_pos.le))
    have hlow : -(max C₁ C₂ * (weightSum s t)⁻¹) ≤
        ∫ ω, f (weightedAvg s (fun k ↦ x k ω) t) ∂P - optimalValue f X := by
      have hfAv_int := integrable_obj_weightedAvg hf hs_pos (fun k _ ↦ hxk_int k) hfk_int ht1
      have hdAv_int := integrable_infDist_of_integrable hne
        (integrable_weightedAvg s (fun k _ ↦ hxk_int k) t)
      have hsub_int : Integrable
          (fun ω ↦ f (weightedAvg s (fun k ↦ x k ω) t) - optimalValue f X) P :=
        hfAv_int.sub (integrable_const _)
      have hint_low := integral_mono (hdAv_int.const_mul (-‖gStar‖)) hsub_int
        (fun ω ↦ hlow_pt (weightedAvg s (fun k ↦ x k ω) t))
      rw [integral_const_mul, integral_sub hfAv_int (integrable_const _)] at hint_low
      simp only [integral_const, probReal_univ, one_smul] at hint_low
      have hβH_pos : 0 < βH := Optimization.hoffmanConst_pos a
      have htail_le : ((m : ℝ) * βH * ∑ k ∈ Finset.Icc k₁ t, (γ k)⁻¹ * βSeq k) / weightSum s t ≤
          ((m : ℝ) * βH * ((γ k₁)⁻¹ * Bsum)) / weightSum s t :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hβ_tail t ht) (by positivity)) hSt_pos.le
      have hd_le : ∫ ω, Metric.infDist (weightedAvg s (fun k ↦ x k ω) t) X ∂P ≤
          (weightSum s k₁ * ∫ ω, Metric.infDist (weightedAvg s (fun k ↦ x k ω) k₁) X ∂P +
            (m : ℝ) * βH * (γ k₁)⁻¹ * ∫ ω, (Metric.infDist (x k₁ ω) X) ^ 2 ∂P +
            (m : ℝ) * βH * ((γ k₁)⁻¹ * Bsum)) * (weightSum s t)⁻¹ :=
        ((hprel_d t ht).trans (add_le_add le_rfl htail_le)).trans_eq (by dsimp [βH]; ring)
      have hmul_g := mul_le_mul_of_nonneg_left hd_le (norm_nonneg gStar)
      have hmax_le := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (inv_nonneg.mpr hSt_pos.le)
      dsimp [C₂] at hmax_le; linarith
    exact abs_le.mpr ⟨hlow, hup⟩
  have hinv_S0 : (fun t : ℕ ↦ (weightSum s t)⁻¹) =O[atTop]
      (fun t : ℕ ↦ (weightSum (convexStepSeq c g) t)⁻¹) := by
    obtain ⟨C, _, hC⟩ := isBigO_iff'.mp hS_theta.isBigO_symm
    refine IsBigO.of_bound C ?_; filter_upwards [eventually_ge_atTop 1, hC] with t ht1 htC
    have hSt_pos := weightSum_pos hs_pos ht1
    have hS0_pos := weightSum_pos (fun k hk ↦ convexStepSeq_pos c g hk) ht1
    rw [Real.norm_of_nonneg hS0_pos.le, Real.norm_of_nonneg hSt_pos.le] at htC
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hSt_pos.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hS0_pos.le),
      inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hSt_pos hS0_pos]
    linarith
  exact (hres_inv.trans hinv_S0).trans (inv_weightSum_convexStepSeq_isBigO hg hc)

/-- Expected objective residual rate
$|\mathbb{E}[f(x_t^{\mathrm{av}})] - f^*| = O((\ln t)^{1/2 + 3g/2} / t^{1 - c})$ in the merely
convex case under the canonical schedule `(convexPenSeq g, convexSmoothSeq d, convexStepSeq c g)`
with $g > 0$, $c \in [1/2, 1)$, and $d > 1/2$. -/
theorem prop_converg_rate {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ} [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {gMap : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_meas : Measurable gMap) (hg_sub : ∀ z, gMap z ∈ subdiff f z)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ i, a i ≠ 0) {b : Fin m → ℝ}
    (hopt_ne : (optimalSet f (feasibleSet a b)).Nonempty)
    {ℱ : Filtration ℕ mΩ} {x₁ : Ω → EuclideanSpace ℝ (Fin n)} {idx : ℕ → Ω → Fin m}
    {P : Measure Ω} [IsProbabilityMeasure P] (hsamp : IsUniformConstraintSampling ℱ x₁ idx P)
    (hx₁_L2 : MemLp x₁ 2 P) {c g d : ℝ} (hg : 0 < g) (hc : c ∈ Set.Ico (1 / 2 : ℝ) 1)
    (hd : 1 / 2 < d) {M : ℝ} (hbdd : BoundedIterSubgrad gMap (feasibleSet a b)
      (randIncrementalIter gMap (convexPenSeq g) (convexSmoothSeq d) (convexStepSeq c g)
        a b x₁ idx) M P) :
    let s := convexStepSeq c g
    let x := randIncrementalIter gMap (convexPenSeq g) (convexSmoothSeq d) s a b x₁ idx
    (fun t : ℕ ↦ |∫ ω, f (weightedAvg s (fun k ↦ x k ω) t) ∂P - optimalValue f (feasibleSet a b)|)
      =O[atTop]
        (fun t : ℕ ↦ (Real.log (t : ℝ)) ^ ((1 : ℝ) / 2 + 3 * g / 2) / (t : ℝ) ^ (1 - c)) :=
  have hrefl : ∀ u : ℕ → ℝ, u =O[atTop] u := fun _ ↦ IsBigO.of_bound' (.of_forall fun _ ↦ le_rfl)
  prop_converg_rate_isTheta hf hg_meas hg_sub ha hopt_ne hsamp hx₁_L2 hg hc hd
    (fun _ hk ↦ convexStepSeq_pos c g hk) (fun _ hk ↦ convexPenSeq_pos g hk)
    (fun _ hk ↦ convexSmoothSeq_pos d hk) (lem_parameters_exact hg hc hd).2.1
    ⟨hrefl _, hrefl _⟩ ⟨hrefl _, hrefl _⟩ (hrefl _) hbdd

/-- Near-$O(t^{-1/2})$ convergence rate specialization: for any $\varepsilon > 0$ and $d > 1/2$,
choosing $c = 1/2$ and $g = 2\varepsilon / 3$ yields
$|\mathbb{E}[f(x_t^{\mathrm{av}})] - f^*| = O((\ln t)^{1/2 + \varepsilon} / \sqrt{t})$. -/
theorem prop_converg_rate_near_inv_sqrt {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ} [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {gMap : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_meas : Measurable gMap) (hg_sub : ∀ z, gMap z ∈ subdiff f z)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ i, a i ≠ 0) {b : Fin m → ℝ}
    (hopt_ne : (optimalSet f (feasibleSet a b)).Nonempty)
    {ℱ : Filtration ℕ mΩ} {x₁ : Ω → EuclideanSpace ℝ (Fin n)} {idx : ℕ → Ω → Fin m}
    {P : Measure Ω} [IsProbabilityMeasure P] (hsamp : IsUniformConstraintSampling ℱ x₁ idx P)
    (hx₁_L2 : MemLp x₁ 2 P) {ε d : ℝ} (hε : 0 < ε) (hd : 1 / 2 < d) {M : ℝ}
    (hbdd : BoundedIterSubgrad gMap (feasibleSet a b)
      (randIncrementalIter gMap (convexPenSeq (2 * ε / 3)) (convexSmoothSeq d)
        (convexStepSeq (1 / 2) (2 * ε / 3)) a b x₁ idx) M P) :
    let s := convexStepSeq (1 / 2) (2 * ε / 3)
    let x := randIncrementalIter gMap (convexPenSeq (2 * ε / 3)) (convexSmoothSeq d) s a b x₁ idx
    (fun t : ℕ ↦ |∫ ω, f (weightedAvg s (fun k ↦ x k ω) t) ∂P - optimalValue f (feasibleSet a b)|)
      =O[atTop] (fun t : ℕ ↦ (Real.log (t : ℝ)) ^ ((1 : ℝ) / 2 + ε) / Real.sqrt (t : ℝ)) := by
  refine (prop_converg_rate hf hg_meas hg_sub ha hopt_ne hsamp hx₁_L2
    (g := 2 * ε / 3) (c := 1 / 2) (by positivity) ⟨le_rfl, by norm_num⟩ hd hbdd).congr_right
    fun t ↦ ?_
  rw [show (1 : ℝ) / 2 + 3 * (2 * ε / 3) / 2 = (1 : ℝ) / 2 + ε by ring,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

/-- Concrete counterexample on $\mathbb{R}^1$ ($m = 1$, $X = (-\infty, 0]$,
$f(x) = \sqrt{x_0^2 + 1}$, $x_1 = 10$) showing that under upper-only $O(\cdot)$ parameter bounds
($s_k = 4^{-k}$, $\gamma_k = 1$, $\delta_k = 1/k$ for $c = 1/2$, $g = 1$, $d = 1$), all standing
objective, constraint, sampling, and bounded-subgradient assumptions hold, yet
$|\mathbb{E}[f(x_t^{\mathrm{av}})] - f^*| \ge 8$ for all $t \ge 1$ and the claimed
$O((\ln t)^2 / t^{1/2})$ convergence rate fails. -/
theorem prop_converg_rate_bigO_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ Real.sqrt ((z 0) ^ 2 + 1)
    let gMap : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun z ↦ EuclideanSpace.single 0 (z 0 / Real.sqrt ((z 0) ^ 2 + 1))
    let a : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
    let b : Fin 1 → ℝ := fun _ ↦ 0
    let P : Measure Unit := Measure.dirac ()
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
      ⟨fun _ ↦ ⊤, monotone_const, fun _ ↦ le_top⟩
    let x₁ : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 10
    let idx : ℕ → Unit → Fin 1 := fun _ _ ↦ 0
    let s : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) ^ k; let γ : ℕ → ℝ := fun _ ↦ 1
    let δ : ℕ → ℝ := fun k ↦ 1 / (k : ℝ); let x := randIncrementalIter gMap γ δ s a b x₁ idx
    ConvexOn ℝ Set.univ f ∧ Measurable gMap ∧ (∀ z, gMap z ∈ subdiff f z) ∧
      (∀ i, a i ≠ 0) ∧ (optimalSet f (feasibleSet a b)).Nonempty ∧
      IsUniformConstraintSampling ℱ x₁ idx P ∧ MemLp x₁ 2 P ∧
      BoundedIterSubgrad gMap (feasibleSet a b) x 1 P ∧
      (∀ k : ℕ, 1 ≤ k → 0 < γ k ∧ 0 < δ k ∧ 0 < s k) ∧ s =O[atTop] convexStepSeq (1 / 2) 1 ∧
      γ =O[atTop] convexPenSeq 1 ∧ δ =O[atTop] convexSmoothSeq 1 ∧
      (∀ t : ℕ, 1 ≤ t →
        8 ≤ |∫ ω, f (weightedAvg s (fun k ↦ x k ω) t) ∂P - optimalValue f (feasibleSet a b)|) ∧
      ¬ ((fun t : ℕ ↦
            |∫ ω, f (weightedAvg s (fun k ↦ x k ω) t) ∂P - optimalValue f (feasibleSet a b)|)
        =O[atTop] (fun t : ℕ ↦ (Real.log (t : ℝ)) ^ ((1 : ℝ) / 2 + 3 * (1 : ℝ) / 2) /
          (t : ℝ) ^ (1 - (1 / 2 : ℝ)))) := by
  intro f gMap a b P ℱ x₁ idx s γ δ x
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hg_sub : ∀ z, gMap z ∈ subdiff f z := by
    intro z; rw [mem_subdiff_iff]; intro y
    let su := Real.sqrt ((z 0) ^ 2 + 1); let sv := Real.sqrt ((y 0) ^ 2 + 1)
    have hsu_pos : 0 < su := Real.sqrt_pos.mpr (by positivity)
    have hsv_pos : 0 < sv := Real.sqrt_pos.mpr (by positivity)
    have hsu_sq : su ^ 2 = (z 0) ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hsv_sq : sv ^ 2 = (y 0) ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hcs : z 0 * y 0 + 1 ≤ su * sv := (abs_le_of_sq_le_sq'
      (by rw [mul_pow, hsu_sq, hsv_sq]; nlinarith [sq_nonneg (z 0 - y 0)]) (by positivity)).2
    change su + ⟪gMap z, y - z⟫_ℝ ≤ sv
    rw [show ⟪gMap z, y - z⟫_ℝ = (z 0 / su) * (y 0 - z 0) by
      dsimp [gMap, su]; rw [EuclideanSpace.inner_single_left]; simp,
      ← le_sub_iff_add_le', div_mul_eq_mul_div, div_le_iff₀ hsu_pos]
    nlinarith [hsu_sq]
  have hf_conv : ConvexOn ℝ Set.univ f := ⟨convex_univ, fun z₁ _ z₂ _ p q hp hq hpq ↦ by
    let w := p • z₁ + q • z₂
    have h1 := mul_le_mul_of_nonneg_left (mem_subdiff_iff.mp (hg_sub w) z₁) hp
    have h2 := mul_le_mul_of_nonneg_left (mem_subdiff_iff.mp (hg_sub w) z₂) hq
    have hw : p • (z₁ - w) + q • (z₂ - w) = 0 := by
      ext i; simp [w, show q = 1 - p by linarith]; ring
    have hlin : p * ⟪gMap w, z₁ - w⟫_ℝ + q * ⟪gMap w, z₂ - w⟫_ℝ = 0 := by
      rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, hw, inner_zero_right]
    have hfw : p * f w + q * f w = f w := by rw [← add_mul, hpq, one_mul]
    change f w ≤ p * f z₁ + q * f z₂; linarith⟩
  have hg_cont : Continuous gMap := by
    have hcoord : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) := PiLp.continuous_apply 2 _ 0
    have hsc : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 / Real.sqrt ((z 0) ^ 2 + 1)) :=
      hcoord.div ((hcoord.pow 2 |>.add continuous_const).sqrt)
        (fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
    have heq : gMap = fun z ↦ (z 0 / Real.sqrt ((z 0) ^ 2 + 1)) • e₀ := by
      ext z i; fin_cases i; simp [gMap, e₀]
    rw [heq]; exact hsc.smul continuous_const
  have hg_norm : ∀ z, ‖gMap z‖ ≤ 1 := fun z ↦ by
    have hsu_pos : 0 < Real.sqrt ((z 0) ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    rw [show ‖gMap z‖ = |z 0 / Real.sqrt ((z 0) ^ 2 + 1)| by
      dsimp [gMap]; rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs],
      abs_div, abs_of_pos hsu_pos, div_le_one hsu_pos, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have ha_nz : ∀ i, a i ≠ 0 := fun i h0 ↦ by
    have h1 : (a i) 0 = 0 := by rw [h0]; simp
    dsimp [a] at h1; norm_num at h1
  have h0_opt : (0 : EuclideanSpace ℝ (Fin 1)) ∈ optimalSet f (feasibleSet a b) := by
    rw [mem_optimalSet_iff]
    refine ⟨by rw [mem_feasibleSet_iff]; intro i; simp [a, b], fun y _ ↦ ?_⟩
    dsimp [f]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, Real.sqrt_one]
    exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg (y 0)])
  have hsamp : IsUniformConstraintSampling ℱ x₁ idx P := by
    rw [isUniformConstraintSampling_iff]
    refine ⟨stronglyMeasurable_const, fun _ _ ↦ measurable_const, fun _ _ ↦ ?_, fun _ _ i ↦ ?_⟩
    · rw [Indep_iff]; intro t₁ t₂ _ _
      by_cases h1 : () ∈ t₁ <;> by_cases h2 : () ∈ t₂ <;> simp [P, h1, h2]
    · rw [Subsingleton.elim i 0]; simp [P, idx]
  have hbdd : BoundedIterSubgrad gMap (feasibleSet a b) x 1 P :=
    boundedIterSubgrad_iff.mpr ⟨zero_lt_one, fun _ _ ↦ .of_forall fun _ ↦ ⟨hg_norm _, hg_norm _⟩⟩
  obtain ⟨_, hhalf_O, hγ_O, hδ_O, _, _⟩ := lem_parameters_bigO_counterexample
  have hs_O : s =O[atTop] convexStepSeq (1 / 2) 1 :=
    (IsBigO.of_bound 1 (.of_forall fun k ↦ by
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) k)).trans hhalf_O
  have hx_drift : ∀ k : ℕ, 1 ≤ k →
      ‖x k () - x₁ ()‖ ≤ (2 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (k - 1)) := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base => simp [show x 1 = x₁ from randIncrementalIter_one gMap γ δ s a b x₁ idx]
    | succ k hk ih =>
      have hrec : x (k + 1) () =
          x k () - s k • (gMap (x k ()) + γ k • huberPenaltyGrad (δ k) (a 0) (b 0) (x k ())) := by
        simpa [x, idx] using randIncrementalIter_succ gMap γ δ s a b x₁ idx hk ()
      have hh := norm_huberPenaltyGrad_le_one (by dsimp [δ]; positivity : 0 < δ k)
        (a 0) (b 0) (x k ())
      have hdir : ‖gMap (x k ()) + γ k • huberPenaltyGrad (δ k) (a 0) (b 0) (x k ())‖ ≤ 2 := by
        have htri : ‖gMap (x k ()) + γ k • huberPenaltyGrad (δ k) (a 0) (b 0) (x k ())‖ ≤
            ‖gMap (x k ())‖ + ‖huberPenaltyGrad (δ k) (a 0) (b 0) (x k ())‖ := by
          simpa [γ] using norm_add_le (gMap (x k ()))
            (γ k • huberPenaltyGrad (δ k) (a 0) (b 0) (x k ()))
        linarith [hg_norm (x k ())]
      have hstep : ‖x (k + 1) () - x k ()‖ ≤ 2 * (1 / 4 : ℝ) ^ k := by
        rw [hrec, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (by dsimp [s]; positivity)]
        exact (mul_le_mul_of_nonneg_left hdir (by positivity)).trans_eq (mul_comm _ _)
      calc ‖x (k + 1) () - x₁ ()‖
        _ ≤ ‖x (k + 1) () - x k ()‖ + ‖x k () - x₁ ()‖ := by
          rw [← sub_add_sub_cancel (x (k + 1) ()) (x k ()) (x₁ ())]; exact norm_add_le _ _
        _ ≤ 2 * (1 / 4 : ℝ) ^ k + (2 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (k - 1)) := add_le_add hstep ih
        _ = (2 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ ((k + 1) - 1)) := by
          have hpow : (1 / 4 : ℝ) ^ k = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (k - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hk]
          rw [Nat.add_sub_cancel, hpow]; ring
  have hx_coord : ∀ k : ℕ, 1 ≤ k → 9 ≤ (x k ()) 0 := fun k hk ↦ by
    have hd : ‖x k () - x₁ ()‖ ≤ 1 := by
      linarith [hx_drift k hk, show 0 ≤ (1 / 4 : ℝ) ^ (k - 1) by positivity]
    have hc0 : |(x k ()) 0 - 10| ≤ ‖x k () - x₁ ()‖ := by
      simpa [x₁] using PiLp.norm_apply_le (x k () - x₁ ()) 0
    linarith [(abs_le.mp (hc0.trans hd)).1]
  have hres_ge8 : ∀ t : ℕ, 1 ≤ t →
      8 ≤ |∫ ω, f (weightedAvg s (fun k ↦ x k ω) t) ∂P - optimalValue f (feasibleSet a b)| := by
    intro t ht
    have hs_pos : ∀ k, 1 ≤ k → 0 < s k := fun _ _ ↦ by dsimp [s]; positivity
    have hSt_pos : 0 < weightSum s t := weightSum_pos hs_pos ht
    have hAv_coord : 9 ≤ (weightedAvg s (fun k ↦ x k ()) t) 0 := by
      have he0 : ∀ v : EuclideanSpace ℝ (Fin 1), v 0 = ⟪e₀, v⟫_ℝ := fun v ↦ by
        dsimp [e₀]; rw [EuclideanSpace.inner_single_left]; simp
      rw [he0, weightedAvg_eq, inner_smul_right, inner_sum]; simp_rw [inner_smul_right, ← he0]
      have hsum_ge : 9 * weightSum s t ≤ ∑ k ∈ Finset.Icc 1 t, s k * (x k ()) 0 := by
        rw [weightSum_apply, Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk1 := (Finset.mem_Icc.mp hk).1; nlinarith [hx_coord k hk1, hs_pos k hk1]
      exact (le_inv_mul_iff₀ hSt_pos).mpr (by linarith)
    have hf_ge9 : 9 ≤ f (weightedAvg s (fun k ↦ x k ()) t) := by
      dsimp [f]; rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    rw [integral_dirac _ (), optimalValue_eq_of_mem_optimalSet h0_opt,
      show f 0 = 1 by dsimp [f]; simp]
    exact (by linarith : (8 : ℝ) ≤ f (weightedAvg s (fun k ↦ x k ()) t) - 1).trans (le_abs_self _)
  refine ⟨hf_conv, hg_cont.measurable, hg_sub, ha_nz, ⟨0, h0_opt⟩, hsamp, memLp_const _, hbdd,
    fun k hk ↦ ⟨zero_lt_one, div_pos zero_lt_one (Nat.cast_pos.mpr hk), by dsimp [s]; positivity⟩,
    hs_O, hγ_O, hδ_O, hres_ge8, fun hbigO ↦ ?_⟩
  obtain ⟨C, hC_pos, hC⟩ := isBigO_iff'.mp hbigO
  have h_lit := isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 2)
  have hev_small := tendsto_natCast_atTop_atTop.eventually
    (h_lit.def (show 0 < 1 / C by positivity))
  obtain ⟨t, ⟨ht1, hbound⟩, hsmall⟩ := (eventually_ge_atTop 1 |>.and hC |>.and hev_small).exists
  have h8 := hres_ge8 t ht1; have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht1
  rw [Real.norm_eq_abs, abs_abs, show (1 : ℝ) / 2 + 3 * (1 : ℝ) / 2 = 2 by norm_num,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.norm_of_nonneg (by positivity)] at hbound
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hsmall
  have hdiv_le : (Real.log (t : ℝ)) ^ (2 : ℝ) / (t : ℝ) ^ (1 / 2 : ℝ) ≤ 1 / C :=
    (div_le_iff₀ (Real.rpow_pos_of_pos ht_pos _)).mpr hsmall
  have hC1 : C * ((Real.log (t : ℝ)) ^ (2 : ℝ) / (t : ℝ) ^ (1 / 2 : ℝ)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hdiv_le hC_pos.le).trans_eq (mul_one_div_cancel hC_pos.ne')
  linarith

end Papers.arxiv_2311_00874

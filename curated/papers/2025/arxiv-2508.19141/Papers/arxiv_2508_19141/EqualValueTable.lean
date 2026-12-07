module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Chiariotti, Andrea Zanella, "A
   Theory of Goal-Oriented Medium Access: Protocol Design and Distributed Bandit Learning",
   arXiv:2508.19141 (v1), https://arxiv.org/abs/2508.19141. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Pareto
public import Papers.arxiv_2508_19141.BestResponse
public import Papers.arxiv_2508_19141.ContinuousDomain
public import Papers.arxiv_2508_19141.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Goal-Oriented Medium Access (GoMA): Equal-Value Strategies & Table I Analysis

Formalization of the equal-value strategy reward analysis and Table I (`tab:symmetrical_solutions`)
upper-tail conditional expectations and optimal symmetric thresholds in Section IV-B of Chiariotti
and Zanella under standard Lean axioms.

## Main declarations

- `equalValueDiscreteReward`, `equalValueDiscreteReward_eq`, `optimalEqualValueDiscrete`,
  `optimalEqualValueDiscrete_mem`, `le_equalValueDiscreteReward_optimalEqualValueDiscrete`: discrete
  equal-value expected reward and optimal threshold $v_{\mathrm{eq}}^* \in V$ over a finite support.
- `equalValueContReward`, `equalValueContReward_eq_contExpectedReward`,
  `symmetricIIDContEqualValueReward`, `equalValueContReward_const_fin`: continuous equal-value
  expected reward (Equation (18)) and its i.i.d. $N$-node specialization.
- `uniform_tail_cond_expectation`, `symmetricIIDContEqualValueReward_uniform`,
  `uniform_optimal_equalValue_maximizes`: Table I formulas and global optimality for
  Uniform $(0, V)$ nodes.
- `exponential_tail_cond_expectation`, `gaussian_tail_cond_expectation`,
  `pareto_tail_cond_expectation`, `pareto_optimal_equalValue_maximizes`: Table I upper-tail
  conditional expectations for Exponential, Gaussian, and Pareto laws, and global optimality of
  $v_{\mathrm{eq}}^* = z ((\alpha - 1)/(\alpha N - 1))^{-1/\alpha}$ for Pareto $(z, \alpha)$.
- `exists_pareto_table1_mismatch`: concrete witness at $N = 2, z = 1, \alpha = 2$ showing the
  typographical discrepancy in Table I's printed Pareto threshold formula.

## Source correspondence

- `paper.tex` (`arXiv:2508.19141v1`), Section IV-B,
  Equations (17)–(18), and Table I (`tab:symmetrical_solutions`).

## Formalization Notes

- In Table I (`tab:symmetrical_solutions`), the Pareto $(z, \alpha)$ optimal symmetric threshold
  at $\psi = 0$ is printed as $z (\alpha(N-1)/(\alpha N - 1))^{-1/\alpha}$, swapping the weights
  $\alpha - 1$ and $\alpha(N-1)$ in the numerator; the true global maximizer is
  $z ((\alpha - 1)/(\alpha N - 1))^{-1/\alpha}$ (`pareto_optimal_equalValue_maximizes`,
  `exists_pareto_table1_mismatch`).
-/

public section

namespace Papers.arxiv_2508_19141

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal Real

section EqualValueAndTableI

/-- Discrete expected GoMA reward under a common equal-value threshold `v_eq` across all nodes. -/
noncomputable def equalValueDiscreteReward {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ v_eq : ℝ) : ℝ :=
  thresholdExpectedReward V p ψ (fun _ ↦ v_eq)

/-- Definitional equation for `equalValueDiscreteReward`. -/
theorem equalValueDiscreteReward_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ v_eq : ℝ) :
    equalValueDiscreteReward V p ψ v_eq = thresholdExpectedReward V p ψ (fun _ ↦ v_eq) := by
  unfold equalValueDiscreteReward; rfl

/-- Closed-form expansion of `equalValueDiscreteReward` in terms of upper-tail sums. -/
theorem equalValueDiscreteReward_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ v_eq : ℝ) :
    equalValueDiscreteReward V p ψ v_eq =
      (∑ n : ι,
        (∑ v ∈ V with v_eq < v, v * p n v) *
          ∏ l ∈ Finset.univ.erase n, (1 - ∑ w ∈ V with v_eq < w, p l w)) -
        ψ * ∑ n : ι, ∑ w ∈ V with v_eq < w, p n w := by
  rw [equalValueDiscreteReward_def, thresholdExpectedReward_def, expectedReward_def]
  congr 1
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    have h_sil : otherSilenceProb V p (thresholdProfile (fun _ ↦ v_eq)) n =
        ∏ l ∈ Finset.univ.erase n, (1 - ∑ w ∈ V with v_eq < w, p l w) := by
      rw [otherSilenceProb_def]
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      rw [thresholdProfile_def, expectedTxProb_thresholdStrategy]
    have h_inner :
        (∑ v ∈ V, v * otherSilenceProb V p (thresholdProfile (fun _ ↦ v_eq)) n * p n v *
          thresholdProfile (fun _ ↦ v_eq) n v) =
        otherSilenceProb V p (thresholdProfile (fun _ ↦ v_eq)) n *
          ∑ v ∈ V with v_eq < v, v * p n v := by
      rw [← sum_mul_thresholdStrategy V (p n) v_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [thresholdProfile_def]; ring
    rw [h_inner, h_sil, mul_comm]
  · congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [thresholdProfile_def, expectedTxProb_thresholdStrategy]

/-- Optimal discrete equal-value threshold in a nonempty finite support `V`, maximizing
`equalValueDiscreteReward V p ψ` over `v ∈ V`. -/
noncomputable def optimalEqualValueDiscrete {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Finset ℝ) (hV : V.Nonempty) (p : ι → ℝ → ℝ) (ψ : ℝ) : ℝ :=
  (Finset.exists_max_image V (equalValueDiscreteReward V p ψ) hV).choose

/-- Definitional equation for `optimalEqualValueDiscrete`. -/
theorem optimalEqualValueDiscrete_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Finset ℝ) (hV : V.Nonempty) (p : ι → ℝ → ℝ) (ψ : ℝ) :
    optimalEqualValueDiscrete V hV p ψ =
      (Finset.exists_max_image V (equalValueDiscreteReward V p ψ) hV).choose := by
  unfold optimalEqualValueDiscrete; rfl

/-- `optimalEqualValueDiscrete` belongs to `V`. -/
theorem optimalEqualValueDiscrete_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Finset ℝ) (hV : V.Nonempty) (p : ι → ℝ → ℝ) (ψ : ℝ) :
    optimalEqualValueDiscrete V hV p ψ ∈ V :=
  (Finset.exists_max_image V (equalValueDiscreteReward V p ψ) hV).choose_spec.1

/-- `optimalEqualValueDiscrete` maximizes `equalValueDiscreteReward V p ψ` over all `v ∈ V`. -/
theorem le_equalValueDiscreteReward_optimalEqualValueDiscrete {ι : Type*} [Fintype ι]
    [DecidableEq ι] (V : Finset ℝ) (hV : V.Nonempty) (p : ι → ℝ → ℝ) (ψ : ℝ)
    {v : ℝ} (hv : v ∈ V) :
    equalValueDiscreteReward V p ψ v ≤
      equalValueDiscreteReward V p ψ (optimalEqualValueDiscrete V hV p ψ) :=
  (Finset.exists_max_image V (equalValueDiscreteReward V p ψ) hV).choose_spec.2 v hv

/-- Continuous expected GoMA reward under a common value-space threshold `v_eq` across all
nodes (Equation (18)). -/
noncomputable def equalValueContReward {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) (ψ v_eq : ℝ) : ℝ :=
  ∑ n : ι,
    ((∫ v in Set.Ioi v_eq, v ∂(μ n)) * (∏ m ∈ Finset.univ.erase n, cdf (μ m) v_eq) -
      ψ * (1 - cdf (μ n) v_eq))

/-- Definitional equation for `equalValueContReward`. -/
theorem equalValueContReward_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) (ψ v_eq : ℝ) :
    equalValueContReward μ ψ v_eq =
      ∑ n : ι,
        ((∫ v in Set.Ioi v_eq, v ∂(μ n)) * (∏ m ∈ Finset.univ.erase n, cdf (μ m) v_eq) -
          ψ * (1 - cdf (μ n) v_eq)) := by
  unfold equalValueContReward; rfl

/-- Bridge theorem identifying `equalValueContReward μ ψ v_eq` with the quantile-space
`contExpectedReward` at `fun n ↦ contThresholdStrategy (cdf (μ n) v_eq)`. -/
theorem equalValueContReward_eq_contExpectedReward {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)] (ψ v_eq : ℝ) :
    equalValueContReward μ ψ v_eq =
      contExpectedReward μ ψ (fun n ↦ contThresholdStrategy (cdf (μ n) v_eq)) := by
  rw [equalValueContReward_def, contExpectedReward_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have h_sil : contOtherSilenceProb (fun m ↦ contThresholdStrategy (cdf (μ m) v_eq)) n =
      ∏ m ∈ Finset.univ.erase n, cdf (μ m) v_eq := by
    rw [contOtherSilenceProb_def]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [contExpectedTxProb_contThresholdStrategy_cdf]; ring
  rw [h_sil, contExpectedReward_quantile_threshold_eq_setIntegral_Ioi (μ n) v_eq,
    contExpectedTxProb_contThresholdStrategy_cdf, mul_comm]

/-- Symmetric i.i.d. continuous equal-value reward for `N` nodes with common VoI law `μ`. -/
noncomputable def symmetricIIDContEqualValueReward (N : ℕ) (μ : Measure ℝ) (ψ v_eq : ℝ) : ℝ :=
  (N : ℝ) * ((∫ v in Set.Ioi v_eq, v ∂μ) * cdf μ v_eq ^ (N - 1) - ψ * (1 - cdf μ v_eq))

/-- Definitional equation for `symmetricIIDContEqualValueReward`. -/
theorem symmetricIIDContEqualValueReward_def (N : ℕ) (μ : Measure ℝ) (ψ v_eq : ℝ) :
    symmetricIIDContEqualValueReward N μ ψ v_eq =
      (N : ℝ) * ((∫ v in Set.Ioi v_eq, v ∂μ) * cdf μ v_eq ^ (N - 1) - ψ * (1 - cdf μ v_eq)) := by
  unfold symmetricIIDContEqualValueReward; rfl

/-- Specialization of `equalValueContReward` to `N` i.i.d. nodes indexed by `Fin N`. -/
theorem equalValueContReward_const_fin (N : ℕ) (μ : Measure ℝ) (ψ v_eq : ℝ) :
    equalValueContReward (fun _ : Fin N ↦ μ) ψ v_eq =
      symmetricIIDContEqualValueReward N μ ψ v_eq := by
  rw [equalValueContReward_def, symmetricIIDContEqualValueReward_def]
  have h_prod : ∀ n : Fin N, ∏ _m ∈ Finset.univ.erase n, cdf μ v_eq = cdf μ v_eq ^ (N - 1) := by
    intro n; rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ n), Finset.card_fin]
  simp only [h_prod, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private lemma weighted_rpow_mul_pow_le {m : ℕ} {α x y : ℝ}
    (hα : 0 < α) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y = 1) :
    x ^ α * y ^ m ≤
      (α / (α + (m : ℝ))) ^ α * ((m : ℝ) / (α + (m : ℝ))) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, add_zero, div_self hα.ne', pow_zero, mul_one, Real.one_rpow]
    exact Real.rpow_le_one hx (by linarith) hα.le
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have h_tot_pos : 0 < α + (m : ℝ) := by linarith
    let w1 : ℝ := α / (α + (m : ℝ))
    let w2 : ℝ := (m : ℝ) / (α + (m : ℝ))
    have hw1 : 0 < w1 := div_pos hα h_tot_pos
    have hw2 : 0 < w2 := div_pos hm_pos h_tot_pos
    have hw_sum : w1 + w2 = 1 := by dsimp [w1, w2]; rw [← add_div, div_self h_tot_pos.ne']
    have ha0 : 0 ≤ x / w1 := div_nonneg hx hw1.le
    have hb0 : 0 ≤ y / w2 := div_nonneg hy hw2.le
    have h_amgm := Real.geom_mean_le_arith_mean2_weighted hw1.le hw2.le ha0 hb0 hw_sum
    have h_arith : w1 * (x / w1) + w2 * (y / w2) = 1 := by
      rw [mul_div_cancel₀ _ hw1.ne', mul_div_cancel₀ _ hw2.ne', hxy]
    rw [h_arith] at h_amgm
    have h_pow := Real.rpow_le_rpow (by positivity) h_amgm h_tot_pos.le
    rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg ha0 _) (Real.rpow_nonneg hb0 _),
      ← Real.rpow_mul ha0, ← Real.rpow_mul hb0, div_mul_cancel₀ α h_tot_pos.ne',
      div_mul_cancel₀ (m : ℝ) h_tot_pos.ne', Real.rpow_natCast,
      Real.div_rpow hx hw1.le, div_pow] at h_pow
    refine (div_le_one (mul_pos (Real.rpow_pos_of_pos hw1 α) (pow_pos hw2 m))).mp ?_
    calc
      x ^ α * y ^ m / (w1 ^ α * w2 ^ m) = (x ^ α / w1 ^ α) * (y ^ m / w2 ^ m) := by ring
      _ ≤ 1 := h_pow

private lemma setIntegral_Ioi_uniformMeasure {V v_eq : ℝ} (hV : 0 < V)
    (hv0 : 0 ≤ v_eq) (hvV : v_eq ≤ V) :
    ∫ v in Set.Ioi v_eq, v ∂TauCeti.Probability.uniformMeasure 0 V =
      (V ^ 2 - v_eq ^ 2) / (2 * V) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, Measure.restrict_smul,
    integral_smul_measure, Measure.restrict_restrict measurableSet_Ioi]
  have h_inter : Set.Ioi v_eq ∩ Set.Ioc 0 V = Set.Ioc v_eq V := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hv0.trans_lt h1, h3⟩⟩
  rw [h_inter, ← intervalIntegral.integral_of_le hvV, integral_id]
  simp only [smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hV.le]
  field_simp [hV.ne']

private lemma cdf_uniformMeasure_of_mem_Icc {V v_eq : ℝ} (hV : 0 < V)
    (hv0 : 0 ≤ v_eq) (hvV : v_eq ≤ V) :
    cdf (TauCeti.Probability.uniformMeasure 0 V) v_eq = v_eq / V := by
  rw [TauCeti.Probability.cdf_uniformMeasure hV v_eq]
  split_ifs with h1 h2
  · have hv_eq0 : v_eq = 0 := le_antisymm h1 hv0; simp [hv_eq0]
  · have hv_eqV : v_eq = V := le_antisymm hvV h2; rw [hv_eqV, div_self hV.ne']
  · simp

/-- **Table I (Uniform $(0, V)$)**: upper-tail conditional expectation
$\mathbb{E}[V_n \mid V_n > v_{\mathrm{eq}}] = (V + v_{\mathrm{eq}}) / 2$
for $0 \le v_{\mathrm{eq}} < V$. -/
theorem uniform_tail_cond_expectation {V v_eq : ℝ} (hV : 0 < V)
    (hv0 : 0 ≤ v_eq) (hvV : v_eq < V) :
    (∫ v in Set.Ioi v_eq, v ∂TauCeti.Probability.uniformMeasure 0 V) /
        (1 - cdf (TauCeti.Probability.uniformMeasure 0 V) v_eq) =
      (V + v_eq) / 2 := by
  rw [setIntegral_Ioi_uniformMeasure hV hv0 hvV.le,
    cdf_uniformMeasure_of_mem_Icc hV hv0 hvV.le]
  field_simp [hV.ne', sub_ne_zero.mpr hvV.ne']; ring

/-- Closed-form evaluation of `symmetricIIDContEqualValueReward` at $\psi = 0$ for Uniform
$(0, V)$ nodes on $v_{\mathrm{eq}} \in [0, V]$. -/
theorem symmetricIIDContEqualValueReward_uniform (N : ℕ) {V v_eq : ℝ} (hV : 0 < V)
    (hv0 : 0 ≤ v_eq) (hvV : v_eq ≤ V) :
    symmetricIIDContEqualValueReward N (TauCeti.Probability.uniformMeasure 0 V) 0 v_eq =
      (N : ℝ) * ((V ^ 2 - v_eq ^ 2) / (2 * V)) * (v_eq / V) ^ (N - 1) := by
  rw [symmetricIIDContEqualValueReward_def, setIntegral_Ioi_uniformMeasure hV hv0 hvV,
    cdf_uniformMeasure_of_mem_Icc hV hv0 hvV]; ring

/-- **Table I (Uniform $(0, V)$ optimal symmetric threshold)**: for $2 \le N$ and $0 < V$,
$v_{\mathrm{eq}}^* = V \sqrt{(N - 1)/(N + 1)}$ globally maximizes `symmetricIIDContEqualValueReward`
at $\psi = 0$ over $[0, V]$. -/
theorem uniform_optimal_equalValue_maximizes {N : ℕ} (hN : 2 ≤ N) {V : ℝ} (hV : 0 < V)
    {v_eq : ℝ} (hv : v_eq ∈ Set.Icc 0 V) :
    symmetricIIDContEqualValueReward N (TauCeti.Probability.uniformMeasure 0 V) 0 v_eq ≤
      symmetricIIDContEqualValueReward N (TauCeti.Probability.uniformMeasure 0 V) 0
        (V * Real.sqrt (((N : ℝ) - 1) / ((N : ℝ) + 1))) := by
  let m : ℕ := N - 1
  have hm : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_cast : (m : ℝ) = (N : ℝ) - 1 := by simp [m, Nat.cast_sub (show 1 ≤ N by omega)]
  let t_star : ℝ := Real.sqrt ((m : ℝ) / ((m : ℝ) + 2))
  have h_rat : ((N : ℝ) - 1) / ((N : ℝ) + 1) = (m : ℝ) / ((m : ℝ) + 2) := by
    congr 1 <;> linarith
  have hv_star_eq : V * Real.sqrt (((N : ℝ) - 1) / ((N : ℝ) + 1)) = V * t_star := by
    dsimp [t_star]; rw [h_rat]
  have h_frac_nonneg : 0 ≤ (m : ℝ) / ((m : ℝ) + 2) := by positivity
  have h_frac_le_one : (m : ℝ) / ((m : ℝ) + 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have ht_star_sq : t_star ^ 2 = (m : ℝ) / ((m : ℝ) + 2) := Real.sq_sqrt h_frac_nonneg
  have hv_star_mem : V * t_star ∈ Set.Icc 0 V :=
    ⟨mul_nonneg hV.le (Real.sqrt_nonneg _),
      mul_le_of_le_one_right hV.le (Real.sqrt_le_one.mpr h_frac_le_one)⟩
  rw [hv_star_eq,
    symmetricIIDContEqualValueReward_uniform N hV hv.1 hv.2,
    symmetricIIDContEqualValueReward_uniform N hV hv_star_mem.1 hv_star_mem.2,
    mul_div_cancel_left₀ t_star hV.ne']
  set t : ℝ := v_eq / V
  have ht0 : 0 ≤ t := div_nonneg hv.1 hV.le
  have ht1 : t ≤ 1 := (div_le_one hV).mpr hv.2
  change (N : ℝ) * ((V ^ 2 - v_eq ^ 2) / (2 * V)) * t ^ m ≤
    (N : ℝ) * ((V ^ 2 - (V * t_star) ^ 2) / (2 * V)) * t_star ^ m
  have h_amgm := weighted_rpow_mul_pow_le (m := m) (α := 2) (x := 1 - t ^ 2) (y := t ^ 2)
    (by norm_num) (sub_nonneg.mpr (pow_le_one₀ ht0 ht1)) (sq_nonneg t) (by ring)
  rw [Real.rpow_two, Real.rpow_two] at h_amgm
  have h_star_id :
      ((2 : ℝ) / (2 + (m : ℝ))) ^ 2 * ((m : ℝ) / (2 + (m : ℝ))) ^ m =
        ((1 - t_star ^ 2) * t_star ^ m) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, ht_star_sq]
    congr 1
    · congr 1; field_simp [(by linarith : (2 : ℝ) + (m : ℝ) ≠ 0)]; ring
    · ring
  rw [h_star_id] at h_amgm
  have h_sq_lhs : ((1 - t ^ 2) * t ^ m) ^ 2 = (1 - t ^ 2) ^ 2 * (t ^ 2) ^ m := by
    rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
  rw [← h_sq_lhs] at h_amgm
  have h_lhs_nn : 0 ≤ (1 - t ^ 2) * t ^ m :=
    mul_nonneg (sub_nonneg.mpr (pow_le_one₀ ht0 ht1)) (pow_nonneg ht0 m)
  have h_rhs_nn : 0 ≤ (1 - t_star ^ 2) * t_star ^ m :=
    mul_nonneg (sub_nonneg.mpr (by rw [ht_star_sq]; exact h_frac_le_one))
      (pow_nonneg (Real.sqrt_nonneg _) m)
  have h_poly : (1 - t ^ 2) * t ^ m ≤ (1 - t_star ^ 2) * t_star ^ m := by
    nlinarith [sq_nonneg ((1 - t_star ^ 2) * t_star ^ m - (1 - t ^ 2) * t ^ m)]
  have h_lhs :
      (N : ℝ) * ((V ^ 2 - v_eq ^ 2) / (2 * V)) * t ^ m =
        (N : ℝ) * (V / 2) * ((1 - t ^ 2) * t ^ m) := by dsimp [t]; field_simp [hV.ne']
  have h_rhs :
      (N : ℝ) * ((V ^ 2 - (V * t_star) ^ 2) / (2 * V)) * t_star ^ m =
        (N : ℝ) * (V / 2) * ((1 - t_star ^ 2) * t_star ^ m) := by field_simp [hV.ne']
  rw [h_lhs, h_rhs]
  exact mul_le_mul_of_nonneg_left h_poly (by positivity)

/-- **Table I (Exponential $(\lambda)$)**: upper-tail conditional expectation
$\mathbb{E}[V_n \mid V_n > v_{\mathrm{eq}}] = 1 / \lambda + v_{\mathrm{eq}}$ for $\lambda > 0$
and $0 \le v_{\mathrm{eq}}$. -/
theorem exponential_tail_cond_expectation {lam v_eq : ℝ} (hlam : 0 < lam) (hv : 0 ≤ v_eq) :
    (∫ v in Set.Ioi v_eq, v ∂ProbabilityTheory.expMeasure lam) /
        (1 - cdf (ProbabilityTheory.expMeasure lam) v_eq) =
      1 / lam + v_eq := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure lam) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  have h_cdf : 1 - cdf (ProbabilityTheory.expMeasure lam) v_eq = Real.exp (-(lam * v_eq)) := by
    rw [ProbabilityTheory.cdf_expMeasure_eq hlam v_eq,
      ite_eq_left_iff.mpr fun h ↦ absurd hv h]
    ring
  have h_int_eq :
      ∫ v in Set.Ioi v_eq, v ∂ProbabilityTheory.expMeasure lam =
        ∫ v in Set.Ioi v_eq, lam * Real.exp (-(lam * v)) * v := by
    rw [← integral_indicator measurableSet_Ioi,
      TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hlam]
    have h_eq :
        Set.EqOn
          (fun x ↦ (lam * Real.exp (-(lam * x))) • (Set.Ioi v_eq).indicator (fun v ↦ v) x)
          ((Set.Ioi v_eq).indicator fun x ↦ lam * Real.exp (-(lam * x)) * x) (Set.Ioi 0) := by
      intro x _; by_cases hx : v_eq < x <;> simp [hx, smul_eq_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi h_eq,
      integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hv)]
  have h_shift :
      ∫ v in Set.Ioi v_eq, lam * Real.exp (-(lam * v)) * v =
        ∫ u in Set.Ioi (0 : ℝ), lam * Real.exp (-(lam * (u + v_eq))) * (u + v_eq) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self _ v_eq]
    congr 1; ext u
    by_cases hu : 0 < u
    · have huv : v_eq < u + v_eq := by linarith
      simp [hu, huv]
    · have huv : ¬ v_eq < u + v_eq := by linarith
      simp [hu, huv]
  have h_int1 : IntegrableOn (fun u ↦ lam * Real.exp (-(lam * u)) * u) (Set.Ioi (0 : ℝ)) := by
    have h_id : Integrable id (ProbabilityTheory.expMeasure lam) :=
      (TauCeti.Probability.memLp_id_expMeasure hlam).integrable (by norm_num)
    rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hlam] at h_id
    simpa [smul_eq_mul] using h_id
  have h_int2 : IntegrableOn (fun u ↦ lam * Real.exp (-(lam * u)) * v_eq) (Set.Ioi (0 : ℝ)) := by
    have h_eq : (fun u ↦ lam * Real.exp (-(lam * u)) * v_eq) =
        fun u ↦ lam * Real.exp ((-lam) * u) * v_eq := by ext u; ring_nf
    rw [h_eq]
    exact ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).const_mul lam).mul_const v_eq
  have h_val1 : ∫ u in Set.Ioi (0 : ℝ), lam * Real.exp (-(lam * u)) * u = 1 / lam := by
    have h1 := TauCeti.Probability.integral_id_expMeasure hlam
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hlam] at h1
    simpa [smul_eq_mul, one_div] using h1
  have h_val2 : ∫ u in Set.Ioi (0 : ℝ), lam * Real.exp (-(lam * u)) * v_eq = v_eq := by
    rw [integral_mul_const, integral_const_mul]
    have h_eq : (fun u ↦ Real.exp (-(lam * u))) = fun u ↦ Real.exp ((-lam) * u) := by
      ext u; ring_nf
    rw [h_eq, integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0]
    simp only [mul_zero, Real.exp_zero, neg_div, div_neg, neg_neg]
    field_simp [hlam.ne']
  have h_num :
      ∫ v in Set.Ioi v_eq, v ∂ProbabilityTheory.expMeasure lam =
        Real.exp (-(lam * v_eq)) * (1 / lam + v_eq) := by
    rw [h_int_eq, h_shift]
    have h_split :
        (fun u ↦ lam * Real.exp (-(lam * (u + v_eq))) * (u + v_eq)) =
          fun u ↦ Real.exp (-(lam * v_eq)) *
            (lam * Real.exp (-(lam * u)) * u + lam * Real.exp (-(lam * u)) * v_eq) := by
      ext u
      have hexp : Real.exp (-(lam * (u + v_eq))) =
          Real.exp (-(lam * v_eq)) * Real.exp (-(lam * u)) := by rw [← Real.exp_add]; ring_nf
      rw [hexp]; ring
    rw [h_split, integral_const_mul, integral_add h_int1 h_int2, h_val1, h_val2]
  rw [h_num, h_cdf, mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]

private lemma hasDerivAt_neg_sq_gaussianPDFReal (mu : ℝ) {σ : ℝ≥0} (hσ : 0 < σ) (x : ℝ) :
    HasDerivAt (fun t ↦ -(σ : ℝ) ^ 2 * ProbabilityTheory.gaussianPDFReal mu (σ ^ 2) t)
      (ProbabilityTheory.gaussianPDFReal mu (σ ^ 2) x * (x - mu)) x := by
  have hσ_ne : (σ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hσ.ne'
  have h_inner :
      HasDerivAt (fun t ↦ -(t - mu) ^ 2 / (2 * (σ : ℝ) ^ 2))
        (-(x - mu) / (σ : ℝ) ^ 2) x := by
    have h2 : HasDerivAt (fun t ↦ (t - mu) ^ 2) (2 * (x - mu) ^ 1 * 1) x :=
      ((hasDerivAt_id x).sub_const mu).pow 2
    convert (h2.neg.div_const (2 * (σ : ℝ) ^ 2)) using 1
    field_simp [hσ_ne]
  have h_full := (h_inner.exp.const_mul
    ((Real.sqrt (2 * Real.pi * ((σ ^ 2 : ℝ≥0) : ℝ)))⁻¹)).const_mul (-(σ : ℝ) ^ 2)
  refine h_full.congr_deriv ?_
  simp only [ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_pow]
  field_simp [hσ_ne]

private lemma tendsto_neg_sq_gaussianPDFReal_atTop (mu : ℝ) {σ : ℝ≥0} (hσ : 0 < σ) :
    Tendsto (fun t ↦ -(σ : ℝ) ^ 2 * ProbabilityTheory.gaussianPDFReal mu (σ ^ 2) t)
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ t - mu) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-mu) tendsto_id
  have h2 : Tendsto (fun t : ℝ ↦ (t - mu) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
  have h3 : Tendsto (fun t : ℝ ↦ -(t - mu) ^ 2 / (2 * (σ : ℝ) ^ 2)) atTop atBot := by
    convert tendsto_neg_atTop_atBot.comp
      (h2.atTop_div_const (by positivity : 0 < 2 * (σ : ℝ) ^ 2)) using 2
    dsimp; ring
  have h4 := ((Real.tendsto_exp_atBot.comp h3).const_mul
    ((Real.sqrt (2 * Real.pi * ((σ ^ 2 : ℝ≥0) : ℝ)))⁻¹)).const_mul (-(σ : ℝ) ^ 2)
  simpa [ProbabilityTheory.gaussianPDFReal_def] using h4

/-- **Table I (Gaussian $(\mu, \sigma^2)$)**: upper-tail conditional expectation
$\mathbb{E}[V_n \mid V_n > v_{\mathrm{eq}}] = \mu + \frac{\sigma e^{-(v_{\mathrm{eq}} - \mu)^2 /
(2\sigma^2)}}{\sqrt{2\pi}(1 - P_n(v_{\mathrm{eq}}))}$ for $\sigma > 0$. -/
theorem gaussian_tail_cond_expectation (mu : ℝ) {σ : ℝ≥0} (hσ : 0 < σ) (v_eq : ℝ) :
    (∫ v in Set.Ioi v_eq, v ∂ProbabilityTheory.gaussianReal mu (σ ^ 2)) /
        (1 - cdf (ProbabilityTheory.gaussianReal mu (σ ^ 2)) v_eq) =
      mu + (σ : ℝ) * Real.exp (-((v_eq - mu) ^ 2 / (2 * (σ : ℝ) ^ 2))) /
        (Real.sqrt (2 * Real.pi) *
          (1 - cdf (ProbabilityTheory.gaussianReal mu (σ ^ 2)) v_eq)) := by
  let v_var : ℝ≥0 := σ ^ 2
  have hv_ne : v_var ≠ 0 := pow_ne_zero 2 hσ.ne'
  have h_pdf_int : Integrable (ProbabilityTheory.gaussianPDFReal mu v_var) :=
    ProbabilityTheory.integrable_gaussianPDFReal mu v_var
  have h_id_int : Integrable (fun x ↦ ProbabilityTheory.gaussianPDFReal mu v_var x * x) := by
    have h1 : Integrable id (ProbabilityTheory.gaussianReal mu v_var) :=
      (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero mu hv_ne,
      integrable_withDensity_iff (ProbabilityTheory.measurable_gaussianPDF mu v_var)
        (ae_of_all _ fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top)] at h1
    simpa [ProbabilityTheory.toReal_gaussianPDF, mul_comm] using h1
  have h_sub_int :
      Integrable (fun x ↦ ProbabilityTheory.gaussianPDFReal mu v_var x * (x - mu)) := by
    convert h_id_int.sub (h_pdf_int.mul_const mu) using 1
    ext x; simp [mul_sub]
  have h_surv_eq :
      1 - cdf (ProbabilityTheory.gaussianReal mu v_var) v_eq =
        ∫ x in Set.Ioi v_eq, ProbabilityTheory.gaussianPDFReal mu v_var x := by
    have h_union :
        (ProbabilityTheory.gaussianReal mu v_var).real (Set.Iic v_eq) +
          (ProbabilityTheory.gaussianReal mu v_var).real (Set.Ioi v_eq) = 1 := by
      rw [← measureReal_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
        Set.Iic_union_Ioi, probReal_univ]
    have h_compl : 1 - cdf (ProbabilityTheory.gaussianReal mu v_var) v_eq =
        (ProbabilityTheory.gaussianReal mu v_var).real (Set.Ioi v_eq) := by
      rw [cdf_eq_real]; linarith
    rw [h_compl, Measure.real,
      ProbabilityTheory.gaussianReal_apply_eq_integral mu hv_ne (Set.Ioi v_eq),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun x _ ↦
        ProbabilityTheory.gaussianPDFReal_nonneg mu v_var x)]
  have h_surv_pos : 0 < 1 - cdf (ProbabilityTheory.gaussianReal mu v_var) v_eq := by
    rw [h_surv_eq, setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun x ↦ ProbabilityTheory.gaussianPDFReal_nonneg mu v_var x)
      h_pdf_int.integrableOn]
    have h_supp : Function.support (ProbabilityTheory.gaussianPDFReal mu v_var) = Set.univ := by
      ext x; simp [(ProbabilityTheory.gaussianPDFReal_pos mu v_var x hv_ne).ne']
    rw [h_supp, Set.univ_inter]; simp
  have h_tail_centered :
      ∫ v in Set.Ioi v_eq, ProbabilityTheory.gaussianPDFReal mu v_var v * (v - mu) =
        (σ : ℝ) ^ 2 * ProbabilityTheory.gaussianPDFReal mu v_var v_eq := by
    have h_ftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := v_eq)
      (fun x _ ↦ hasDerivAt_neg_sq_gaussianPDFReal mu hσ x)
      h_sub_int.integrableOn (tendsto_neg_sq_gaussianPDFReal_atTop mu hσ)
    linarith
  have h_num :
      ∫ v in Set.Ioi v_eq, v ∂ProbabilityTheory.gaussianReal mu v_var =
        mu * (1 - cdf (ProbabilityTheory.gaussianReal mu v_var) v_eq) +
          (σ : ℝ) ^ 2 * ProbabilityTheory.gaussianPDFReal mu v_var v_eq := by
    rw [← integral_indicator measurableSet_Ioi,
      ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv_ne]
    have h_ind_eq :
        (fun v ↦ ProbabilityTheory.gaussianPDFReal mu v_var v •
          (Set.Ioi v_eq).indicator (fun x ↦ x) v) =
        (Set.Ioi v_eq).indicator (fun v ↦ ProbabilityTheory.gaussianPDFReal mu v_var v * v) := by
      ext v; by_cases h : v ∈ Set.Ioi v_eq <;> simp [h, smul_eq_mul]
    rw [h_ind_eq, integral_indicator measurableSet_Ioi]
    have h_split :
        (fun v ↦ ProbabilityTheory.gaussianPDFReal mu v_var v * v) =
          fun v ↦ mu * ProbabilityTheory.gaussianPDFReal mu v_var v +
            ProbabilityTheory.gaussianPDFReal mu v_var v * (v - mu) := by ext v; ring
    rw [h_split, integral_add (h_pdf_int.const_mul mu).integrableOn h_sub_int.integrableOn,
      integral_const_mul, ← h_surv_eq, h_tail_centered]
  have h_pdf_simp :
      (σ : ℝ) ^ 2 * ProbabilityTheory.gaussianPDFReal mu v_var v_eq =
        (σ : ℝ) * Real.exp (-((v_eq - mu) ^ 2 / (2 * (σ : ℝ) ^ 2))) / Real.sqrt (2 * Real.pi) := by
    dsimp [v_var]
    rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_pow]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (NNReal.coe_nonneg σ)]
    have hσ_ne : (σ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hσ.ne'
    have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    field_simp [hσ_ne, hpi_ne]
  change (∫ v in Set.Ioi v_eq, v ∂ProbabilityTheory.gaussianReal mu v_var) /
      (1 - cdf (ProbabilityTheory.gaussianReal mu v_var) v_eq) =
    mu + (σ : ℝ) * Real.exp (-((v_eq - mu) ^ 2 / (2 * (σ : ℝ) ^ 2))) /
      (Real.sqrt (2 * Real.pi) * (1 - cdf (ProbabilityTheory.gaussianReal mu v_var) v_eq))
  rw [h_num, h_pdf_simp, add_div, mul_div_cancel_right₀ _ h_surv_pos.ne', div_div]

private lemma setIntegral_Ioi_paretoMeasure {z alpha v_eq : ℝ}
    (hz : 0 < z) (halpha : 1 < alpha) (hv : z ≤ v_eq) :
    ∫ v in Set.Ioi v_eq, v ∂ProbabilityTheory.paretoMeasure z alpha =
      (alpha * v_eq / (alpha - 1)) * (z / v_eq) ^ alpha := by
  have hv_pos : 0 < v_eq := hz.trans_le hv
  have h_alpha_pos : 0 < alpha := zero_lt_one.trans halpha
  rw [← integral_indicator measurableSet_Ioi,
    TauCeti.Probability.integral_paretoMeasure_eq hz.le h_alpha_pos.le]
  have h_ind_eq :
      (fun v ↦ ProbabilityTheory.paretoPDFReal z alpha v •
        (Set.Ioi v_eq).indicator (fun x ↦ x) v) =
      (Set.Ioi v_eq).indicator (fun v ↦ ProbabilityTheory.paretoPDFReal z alpha v * v) := by
    ext v; by_cases h : v ∈ Set.Ioi v_eq <;> simp [h, smul_eq_mul]
  rw [h_ind_eq, integral_indicator measurableSet_Ioi]
  have h_eq :
      Set.EqOn (fun v ↦ ProbabilityTheory.paretoPDFReal z alpha v * v)
        (fun v ↦ (alpha * z ^ alpha) * v ^ (-alpha)) (Set.Ioi v_eq) := by
    intro v hv_mem
    dsimp only
    have hzv : z ≤ v := hv.trans (Set.mem_Ioi.mp hv_mem).le
    have hv0 : 0 ≤ v := (hz.trans_le hzv).le
    have h_pdf : ProbabilityTheory.paretoPDFReal z alpha v =
        alpha * z ^ alpha * v ^ (-(alpha + 1)) := by
      have h1 := ProbabilityTheory.paretoPDF_of_le (r := alpha) hzv
      rw [ProbabilityTheory.paretoPDF, ENNReal.ofReal_eq_ofReal_iff
        (ProbabilityTheory.paretoPDFReal_nonneg hz.le h_alpha_pos.le v) (by positivity)] at h1
      exact h1
    have h_rpow : v ^ (-(alpha + 1)) * v = v ^ (-alpha) := by
      conv_lhs => rhs; rw [← Real.rpow_one v]
      rw [← Real.rpow_add (hz.trans_le hzv), show -(alpha + 1) + 1 = -alpha by ring]
    rw [h_pdf, mul_assoc, mul_assoc, h_rpow, ← mul_assoc]
  rw [setIntegral_congr_fun measurableSet_Ioi h_eq, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) hv_pos]
  have h_sub : -alpha + 1 = -(alpha - 1) := by ring
  rw [h_sub, div_neg, neg_div, neg_neg]
  have h_rpow_split : (z / v_eq) ^ alpha = z ^ alpha * v_eq ^ (-(alpha - 1)) * v_eq⁻¹ := by
    rw [Real.div_rpow hz.le hv_pos.le, div_eq_mul_inv, ← Real.rpow_neg hv_pos.le]
    have h1 : v_eq ^ (-(alpha - 1)) * v_eq ^ (-1 : ℝ) = v_eq ^ (-alpha) := by
      rw [← Real.rpow_add hv_pos]; ring_nf
    rw [mul_assoc, ← Real.rpow_neg_one v_eq, h1]
  rw [h_rpow_split]
  have h_alpha1_ne : alpha - 1 ≠ 0 := sub_ne_zero.mpr halpha.ne'
  field_simp [h_alpha1_ne, hv_pos.ne']

private lemma cdf_paretoMeasure_of_le {z alpha v_eq : ℝ} (hz : 0 < z) (halpha : 0 < alpha)
    (hv : z ≤ v_eq) :
    cdf (ProbabilityTheory.paretoMeasure z alpha) v_eq = 1 - (z / v_eq) ^ alpha := by
  rw [TauCeti.Probability.cdf_paretoMeasure_eq hz halpha v_eq]
  split_ifs with hlt
  · exact absurd hv (not_le.mpr hlt)
  · rfl

/-- **Table I (Pareto $(z, \alpha)$)**: upper-tail conditional expectation
$\mathbb{E}[V_n \mid V_n > v_{\mathrm{eq}}] = \frac{\alpha v_{\mathrm{eq}}}{\alpha - 1}$ for
$0 < z \le v_{\mathrm{eq}}$ and $\alpha > 1$. -/
theorem pareto_tail_cond_expectation {z alpha v_eq : ℝ}
    (hz : 0 < z) (halpha : 1 < alpha) (hv : z ≤ v_eq) :
    (∫ v in Set.Ioi v_eq, v ∂ProbabilityTheory.paretoMeasure z alpha) /
        (1 - cdf (ProbabilityTheory.paretoMeasure z alpha) v_eq) =
      alpha * v_eq / (alpha - 1) := by
  have hv_pos : 0 < v_eq := hz.trans_le hv
  have h_alpha_pos : 0 < alpha := zero_lt_one.trans halpha
  rw [setIntegral_Ioi_paretoMeasure hz halpha hv, cdf_paretoMeasure_of_le hz h_alpha_pos hv]
  have h_surv : 1 - (1 - (z / v_eq) ^ alpha) = (z / v_eq) ^ alpha := by ring
  rw [h_surv]
  exact mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (div_pos hz hv_pos) alpha).ne'

private lemma symmetricIIDContEqualValueReward_pareto (N : ℕ) {z alpha v_eq : ℝ}
    (hz : 0 < z) (halpha : 1 < alpha) (hv : z ≤ v_eq) :
    symmetricIIDContEqualValueReward N (ProbabilityTheory.paretoMeasure z alpha) 0 v_eq =
      (N : ℝ) * (alpha * z / (alpha - 1)) *
        ((z / v_eq) ^ alpha) ^ ((alpha - 1) / alpha) *
        (1 - (z / v_eq) ^ alpha) ^ (N - 1) := by
  have hv_pos : 0 < v_eq := hz.trans_le hv
  have h_alpha_pos : 0 < alpha := zero_lt_one.trans halpha
  rw [symmetricIIDContEqualValueReward_def, setIntegral_Ioi_paretoMeasure hz halpha hv,
    cdf_paretoMeasure_of_le hz h_alpha_pos hv]
  simp only [zero_mul, sub_zero]
  set u : ℝ := (z / v_eq) ^ alpha
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (div_pos hz hv_pos) alpha
  have hv_eq_u : v_eq * u = z * u ^ ((alpha - 1) / alpha) := by
    have h_u_inv : u ^ (1 / alpha) = z / v_eq := by
      dsimp [u]; rw [← Real.rpow_mul (div_nonneg hz.le hv_pos.le),
        mul_one_div_cancel h_alpha_pos.ne', Real.rpow_one]
    have h_split : u = u ^ (1 / alpha) * u ^ ((alpha - 1) / alpha) := by
      rw [← Real.rpow_add hu_pos]
      have he : 1 / alpha + (alpha - 1) / alpha = 1 := by field_simp [h_alpha_pos.ne']; ring
      rw [he, Real.rpow_one]
    conv_lhs => rw [h_split, h_u_inv]
    field_simp [hv_pos.ne']
  calc
    (N : ℝ) * (alpha * v_eq / (alpha - 1) * u * (1 - u) ^ (N - 1))
      = (N : ℝ) * (alpha * (v_eq * u) / (alpha - 1)) * (1 - u) ^ (N - 1) := by ring
    _ = (N : ℝ) * (alpha * (z * u ^ ((alpha - 1) / alpha)) / (alpha - 1)) *
          (1 - u) ^ (N - 1) := by rw [hv_eq_u]
    _ = (N : ℝ) * (alpha * z / (alpha - 1)) * u ^ ((alpha - 1) / alpha) *
          (1 - u) ^ (N - 1) := by ring

/-- **Table I (Pareto $(z, \alpha)$ optimal symmetric threshold)**: for $1 \le N$, $0 < z$, and
$1 < \alpha$, $v_{\mathrm{eq}}^* = z ((\alpha - 1)/(\alpha N - 1))^{-1/\alpha}$ globally
maximizes `symmetricIIDContEqualValueReward` at $\psi = 0$ on $[z, \infty)$. -/
theorem pareto_optimal_equalValue_maximizes {N : ℕ} (hN : 1 ≤ N) {z alpha : ℝ}
    (hz : 0 < z) (halpha : 1 < alpha) {v_eq : ℝ} (hv : v_eq ∈ Set.Ici z) :
    symmetricIIDContEqualValueReward N (ProbabilityTheory.paretoMeasure z alpha) 0 v_eq ≤
      symmetricIIDContEqualValueReward N (ProbabilityTheory.paretoMeasure z alpha) 0
        (z * (((alpha - 1) / (alpha * (N : ℝ) - 1)) ^ (-(1 / alpha)))) := by
  have h_alpha_pos : 0 < alpha := zero_lt_one.trans halpha
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have h_denom_pos : 0 < alpha * (N : ℝ) - 1 := by nlinarith
  let u_star : ℝ := (alpha - 1) / (alpha * (N : ℝ) - 1)
  have hu_star_pos : 0 < u_star := div_pos (by linarith) h_denom_pos
  have hu_star_le_one : u_star ≤ 1 := by rw [div_le_one h_denom_pos]; nlinarith
  let v_star : ℝ := z * u_star ^ (-(1 / alpha))
  have hv_star_ge_z : z ≤ v_star := by
    have h_rpow_ge_one : 1 ≤ u_star ^ (-(1 / alpha)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu_star_pos hu_star_le_one
        (neg_nonpos.mpr (div_nonneg zero_le_one h_alpha_pos.le))
    dsimp [v_star]; nlinarith
  have hv_pos : 0 < v_eq := hz.trans_le hv
  rw [symmetricIIDContEqualValueReward_pareto N hz halpha hv,
    symmetricIIDContEqualValueReward_pareto N hz halpha hv_star_ge_z]
  have h_u_star_id : (z / v_star) ^ alpha = u_star := by
    have h_div : z / v_star = u_star ^ (1 / alpha) := by
      dsimp [v_star]
      rw [div_mul_cancel_left₀ hz.ne', one_div, ← Real.rpow_neg hu_star_pos.le, neg_neg]
    rw [h_div, ← Real.rpow_mul hu_star_pos.le, one_div_mul_cancel h_alpha_pos.ne', Real.rpow_one]
  rw [h_u_star_id]
  let m : ℕ := N - 1
  have hm_cast : (m : ℝ) = (N : ℝ) - 1 := by simp [m, Nat.cast_sub hN]
  let β : ℝ := (alpha - 1) / alpha
  have hβ : 0 < β := div_pos (by linarith) h_alpha_pos
  have h_beta_m : β / (β + (m : ℝ)) = u_star := by
    dsimp [β, u_star]; rw [hm_cast]; field_simp [h_alpha_pos.ne', h_denom_pos.ne']; ring
  have h_m_beta : (m : ℝ) / (β + (m : ℝ)) = 1 - u_star := by
    have h_tot_ne : β + (m : ℝ) ≠ 0 := by positivity
    rw [← h_beta_m]; field_simp [h_tot_ne]; ring
  set u : ℝ := (z / v_eq) ^ alpha
  have hu0 : 0 < u := Real.rpow_pos_of_pos (div_pos hz hv_pos) alpha
  have hu1 : u ≤ 1 := Real.rpow_le_one (div_nonneg hz.le hv_pos.le) ((div_le_one hv_pos).mpr hv)
    h_alpha_pos.le
  have h_poly := weighted_rpow_mul_pow_le (m := m) (x := u) (y := 1 - u)
    hβ hu0.le (sub_nonneg.mpr hu1) (by ring)
  rw [h_beta_m, h_m_beta] at h_poly
  have hC : 0 ≤ (N : ℝ) * (alpha * z / (alpha - 1)) := by
    have : 0 < alpha - 1 := by linarith
    positivity
  rw [mul_assoc ((N : ℝ) * (alpha * z / (alpha - 1))),
    mul_assoc ((N : ℝ) * (alpha * z / (alpha - 1)))]
  exact mul_le_mul_of_nonneg_left h_poly hC

/-- Concrete witness at $N = 2, z = 1, \alpha = 2$ showing that the true optimal Pareto symmetric
threshold $v_{\mathrm{opt}} = \sqrt{3}$ achieves strictly higher expected reward than Table I's
printed formula $v_{\mathrm{table1}} = \sqrt{3/2}$. -/
theorem exists_pareto_table1_mismatch :
    let N : ℕ := 2
    let z : ℝ := 1
    let alpha : ℝ := 2
    let v_opt : ℝ := z * (((alpha - 1) / (alpha * (N : ℝ) - 1)) ^ (-(1 / alpha)))
    let v_table1 : ℝ :=
      z * ((alpha * ((N : ℝ) - 1) / (alpha * (N : ℝ) - 1)) ^ (-(1 / alpha)))
    v_opt ∈ Set.Ici z ∧ v_table1 ∈ Set.Ici z ∧
      symmetricIIDContEqualValueReward N (ProbabilityTheory.paretoMeasure z alpha) 0 v_table1 <
        symmetricIIDContEqualValueReward N (ProbabilityTheory.paretoMeasure z alpha) 0 v_opt := by
  intro N z alpha v_opt v_table1
  have hv_opt_eq : v_opt = Real.sqrt 3 := by
    dsimp [v_opt, N, z, alpha]; norm_num
    rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), inv_div, div_one,
      ← Real.sqrt_eq_rpow]
  have hv_tab_eq : v_table1 = Real.sqrt (3 / 2) := by
    dsimp [v_table1, N, z, alpha]; norm_num
    rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), inv_div, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_div (by norm_num) 2
  have hv_opt_ge1 : (1 : ℝ) ≤ v_opt := by
    rw [hv_opt_eq]; exact Real.one_le_sqrt.mpr (by norm_num)
  have hv_tab_ge1 : (1 : ℝ) ≤ v_table1 := by
    rw [hv_tab_eq]; exact Real.one_le_sqrt.mpr (by norm_num)
  refine ⟨hv_opt_ge1, hv_tab_ge1, ?_⟩
  rw [symmetricIIDContEqualValueReward_pareto N (by norm_num) (by norm_num) hv_tab_ge1,
    symmetricIIDContEqualValueReward_pareto N (by norm_num) (by norm_num) hv_opt_ge1,
    hv_tab_eq, hv_opt_eq]
  have h_u_tab : (1 / Real.sqrt (3 / 2)) ^ (2 : ℝ) = 2 / 3 := by
    rw [Real.rpow_two, one_div, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h_u_opt : (1 / Real.sqrt 3) ^ (2 : ℝ) = 1 / 3 := by
    rw [Real.rpow_two, one_div, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  dsimp [N, z, alpha]
  rw [h_u_tab, h_u_opt]; norm_num [← Real.sqrt_eq_rpow]
  have h_sqrt2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h_sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith [div_mul_cancel₀ (Real.sqrt 2) h_sqrt3_pos.ne', mul_inv_cancel₀ h_sqrt3_pos.ne']

end EqualValueAndTableI

end Papers.arxiv_2508_19141

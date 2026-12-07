module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, "Minimizing
   the Age of Incorrect Information for Real-time Tracking of Markov Remote Sources",
   arXiv:2102.03245 (v1), https://arxiv.org/abs/2102.03245. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Control.AverageOptimality
public import Papers.arxiv_2102_03245.CausalMDP
public import Papers.arxiv_2102_03245.Defs
public import Papers.arxiv_2102_03245.StationaryThreshold

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Threshold Policy Optimality, Canonical ACOE Solution, and Whittle Indexability

General structural optimality of increasing threshold policies and generic Whittle indexability
infrastructure for Saad Kriouile and Mohamad Assaad, *Minimizing the Age of Incorrect Information
for Real-time Tracking of Markov Remote Sources* (`arXiv:2102.03245v1`), Sections IV-B and IV-C
and Appendices C and E:

* Value iteration `valueIter` and monotonicity preservation (`monotone_valueIter`,
  `strictMono_valueIter_succ`).
* Discounted tail sums `thresholdTailSum`, steady-state average costs `thresholdSteadyAvgCost`,
  and threshold intersection points `thresholdIntersection`.
* Canonical ACOE and policy Poisson solution `(thresholdGain, thresholdRelVal)` establishing
  single-user causal optimality of `thresholdPolicy` in both linearly-coercive and bounded regimes.
* Generic indexability predicates `IsPassiveOptimalLinear`, `IsPassiveOptimalBdd`,
  `IsIndexable`, `whittleIndex`, gain uniqueness under coercivity, and sub-intersection
  impossibility `not_isCanonicalPolicy_false_of_lt_thresholdIntersection`.

## Source correspondence

* `age_belief.tex` (`arXiv:2102.03245v1`):
  * Sec. IV-B (`\label{eq:bellman_equation_time_t}`): `valueIter`.
  * App. C (`\label{app:theo:threshold_policy_2}`, `\label{lem:V_increasing}`):
    `monotone_valueIter`, `strictMono_valueIter_succ`.
  * Sec. IV-C (`\label{thresholdobjective}`, `\label{def:Whitt_index}`,
    `\label{theo:Whittle_index_expressions}`): `thresholdSteadyAvgCost`, `thresholdIntersection`,
    `thresholdGain`, `thresholdRelVal`, `IsPassiveOptimalLinear`, `IsPassiveOptimalBdd`,
    `IsIndexable`, `whittleIndex`.
  * App. E (`\label{app:theo:Whittle_index_expressions}`): `thresholdIntersection_eq`,
    `thresholdIntersection_succ_sub`, `strictMono_thresholdIntersection`.
-/

public section

open Filter Finset ProbabilityTheory Topology
open scoped BigOperators

namespace Papers.arxiv_2102_03245

/-! ### 1. Value Iteration and Monotonicity Preservation -/

section ValueIteration

/-- Finite-horizon value iteration `V_t(j)` for the average-cost Bellman operator at subsidy `W`
and scalar gain estimate `θ`. -/
def valueIter (cost : ℕ+ → ℝ) (ρ W θ : ℝ) : ℕ → ℕ+ → ℝ
  | 0, _ => 0
  | t + 1, j =>
    min (cost j + valueIter cost ρ W θ t (j + 1) - θ)
      (cost j + W + ρ * valueIter cost ρ W θ t 1 +
        (1 - ρ) * valueIter cost ρ W θ t (j + 1) - θ)

/-- Definitional formula for `valueIter` at step `0`. -/
@[simp, grind =]
lemma valueIter_zero (cost : ℕ+ → ℝ) (ρ W θ : ℝ) (j : ℕ+) :
    valueIter cost ρ W θ 0 j = 0 := by rfl

/-- Definitional recurrence for `valueIter` at step `t + 1`. -/
@[simp, grind =]
lemma valueIter_succ (cost : ℕ+ → ℝ) (ρ W θ : ℝ) (t : ℕ) (j : ℕ+) :
    valueIter cost ρ W θ (t + 1) j =
      min (cost j + valueIter cost ρ W θ t (j + 1) - θ)
        (cost j + W + ρ * valueIter cost ρ W θ t 1 +
          (1 - ρ) * valueIter cost ρ W θ t (j + 1) - θ) := by rfl

/-- Monotonicity of `cost` is preserved at every step `t` of value iteration when
`0 ≤ ρ ≤ 1`. -/
theorem monotone_valueIter {cost : ℕ+ → ℝ} (hcost : Monotone cost) {ρ : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ ≤ 1) (W θ : ℝ) : ∀ t : ℕ, Monotone (valueIter cost ρ W θ t)
  | 0 => fun _ _ _ ↦ le_rfl
  | t + 1 => fun j i hij ↦ by
    have ih := monotone_valueIter hcost hρ₀ hρ₁ W θ t
    have hsucc : j + 1 ≤ i + 1 := by
      change (j : ℕ) + 1 ≤ (i : ℕ) + 1
      have : (j : ℕ) ≤ (i : ℕ) := hij
      omega
    have hV : valueIter cost ρ W θ t (j + 1) ≤ valueIter cost ρ W θ t (i + 1) := ih hsucc
    have hc : cost j ≤ cost i := hcost hij
    have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ₁
    rw [valueIter_succ, valueIter_succ]
    refine min_le_min (by linarith) ?_
    have hmul : (1 - ρ) * valueIter cost ρ W θ t (j + 1) ≤
        (1 - ρ) * valueIter cost ρ W θ t (i + 1) := mul_le_mul_of_nonneg_left hV h1ρ
    linarith

/-- Strict monotonicity of `cost` produces strictly monotone iterates `valueIter ... (t + 1)`
when `0 ≤ ρ ≤ 1`. -/
theorem strictMono_valueIter_succ {cost : ℕ+ → ℝ} (hcost : StrictMono cost) {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (W θ : ℝ) (t : ℕ) :
    StrictMono (valueIter cost ρ W θ (t + 1)) := by
  intro j i hij
  have hmono := monotone_valueIter hcost.monotone hρ₀ hρ₁ W θ t
  have hsucc : j + 1 ≤ i + 1 := by
    change (j : ℕ) + 1 ≤ (i : ℕ) + 1
    have : (j : ℕ) < (i : ℕ) := hij
    omega
  have hV : valueIter cost ρ W θ t (j + 1) ≤ valueIter cost ρ W θ t (i + 1) := hmono hsucc
  have hc : cost j < cost i := hcost hij
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ₁
  rw [valueIter_succ, valueIter_succ]
  refine min_lt_min (by linarith) ?_
  have hmul : (1 - ρ) * valueIter cost ρ W θ t (j + 1) ≤
      (1 - ρ) * valueIter cost ρ W θ t (i + 1) := mul_le_mul_of_nonneg_left hV h1ρ
  linarith

end ValueIteration

/-! ### 2. Tail Discounted Sums, Steady-State Cost, and Threshold Intersections -/

section TailSumsAndIntersections

private lemma pnat_add_nat_succ (j : ℕ+) (k : ℕ) :
    (⟨(j : ℕ) + (k + 1), Nat.add_pos_left j.pos (k + 1)⟩ : ℕ+) =
      ⟨((j + 1 : ℕ+) : ℕ) + k, Nat.add_pos_left (j + 1).pos k⟩ := by
  apply Subtype.ext
  change (j : ℕ) + (k + 1) = (j : ℕ) + 1 + k
  omega

private lemma pnat_add_one_sub_one (n : ℕ+) : ((n + 1 : ℕ+) : ℕ) - 1 = (n : ℕ) := by
  change (n : ℕ) + 1 - 1 = (n : ℕ)
  omega

private lemma pnat_sub_one_add_one (n : ℕ+) : (n : ℕ) - 1 + 1 = (n : ℕ) := by
  have := n.pos
  omega

/-- Tail discounted sum `∑_{k ≥ 0} (1 - ρ)^k cost(j + k)` starting from state `j : ℕ+`. -/
noncomputable def thresholdTailSum (cost : ℕ+ → ℝ) (ρ : ℝ) (j : ℕ+) : ℝ :=
  ∑' k : ℕ, (1 - ρ) ^ k * cost ⟨(j : ℕ) + k, Nat.add_pos_left j.pos k⟩

/-- Definitional formula for `thresholdTailSum cost ρ`. -/
lemma thresholdTailSum_def (cost : ℕ+ → ℝ) (ρ : ℝ) :
    thresholdTailSum cost ρ = fun j : ℕ+ ↦
      ∑' k : ℕ, (1 - ρ) ^ k * cost ⟨(j : ℕ) + k, Nat.add_pos_left j.pos k⟩ := by rfl

/-- Pointwise evaluation formula for `thresholdTailSum`. -/
@[simp, grind =]
lemma thresholdTailSum_apply (cost : ℕ+ → ℝ) (ρ : ℝ) (j : ℕ+) :
    thresholdTailSum cost ρ j =
      ∑' k : ℕ, (1 - ρ) ^ k * cost ⟨(j : ℕ) + k, Nat.add_pos_left j.pos k⟩ := by rfl

/-- Summability of the tail discounted cost series for any linearly bounded `cost` and
`0 < ρ ≤ 1`. -/
theorem summable_thresholdTailSum {cost : ℕ+ → ℝ} {ρ A B : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hcost : ∀ m : ℕ+, |cost m| ≤ A * (m : ℝ) + B) (j : ℕ+) :
    Summable fun k : ℕ ↦ (1 - ρ) ^ k * cost ⟨(j : ℕ) + k, Nat.add_pos_left j.pos k⟩ := by
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ₁
  have hbound : Summable fun k : ℕ ↦
      A * ((k : ℝ) * (1 - ρ) ^ k) + (A * (j : ℝ) + B) * (1 - ρ) ^ k :=
    ((summable_nat_mul_geom hρ₀ hρ₁).mul_left A).add
      ((summable_geom_one_sub hρ₀ hρ₁).mul_left (A * (j : ℝ) + B))
  refine Summable.of_norm_bounded hbound fun k ↦ ?_
  set jk : ℕ+ := ⟨(j : ℕ) + k, Nat.add_pos_left j.pos k⟩
  have hcast : (jk : ℝ) = (j : ℝ) + (k : ℝ) := Nat.cast_add (j : ℕ) k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h1ρ k)]
  calc
    (1 - ρ) ^ k * |cost jk|
        ≤ (1 - ρ) ^ k * (A * (jk : ℝ) + B) :=
      mul_le_mul_of_nonneg_left (hcost jk) (pow_nonneg h1ρ k)
    _ = (1 - ρ) ^ k * (A * ((j : ℝ) + (k : ℝ)) + B) := by rw [hcast]
    _ = A * ((k : ℝ) * (1 - ρ) ^ k) + (A * (j : ℝ) + B) * (1 - ρ) ^ k := by ring

/-- One-step tail-sum recurrence: `T(j) = cost(j) + (1 - ρ) * T(j + 1)`. -/
theorem thresholdTailSum_eq_add {cost : ℕ+ → ℝ} {ρ A B : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hcost : ∀ m : ℕ+, |cost m| ≤ A * (m : ℝ) + B) (j : ℕ+) :
    thresholdTailSum cost ρ j = cost j + (1 - ρ) * thresholdTailSum cost ρ (j + 1) := by
  have hs := summable_thresholdTailSum hρ₀ hρ₁ hcost j
  rw [thresholdTailSum_apply, hs.tsum_eq_zero_add, pow_zero, one_mul]
  have hj0 : (⟨(j : ℕ) + 0, Nat.add_pos_left j.pos 0⟩ : ℕ+) = j := Subtype.ext (add_zero _)
  rw [hj0]
  congr 1
  rw [thresholdTailSum_apply, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [pnat_add_nat_succ, pow_succ', mul_assoc]

/-- Strict monotonicity of `thresholdTailSum cost ρ` when `cost` is strictly increasing. -/
theorem strictMono_thresholdTailSum {cost : ℕ+ → ℝ} (hcost : StrictMono cost) {ρ A B : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hbdd : ∀ m : ℕ+, |cost m| ≤ A * (m : ℝ) + B) :
    StrictMono (thresholdTailSum cost ρ) := by
  intro j i hij
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ₁
  have hle : ∀ k : ℕ,
      (1 - ρ) ^ k * cost ⟨(j : ℕ) + k, Nat.add_pos_left j.pos k⟩ ≤
        (1 - ρ) ^ k * cost ⟨(i : ℕ) + k, Nat.add_pos_left i.pos k⟩ := fun k ↦ by
    refine mul_le_mul_of_nonneg_left (le_of_lt (hcost ?_)) (pow_nonneg h1ρ k)
    change (j : ℕ) + k < (i : ℕ) + k
    have : (j : ℕ) < (i : ℕ) := hij
    omega
  have h0 : (1 - ρ) ^ 0 * cost ⟨(j : ℕ) + 0, Nat.add_pos_left j.pos 0⟩ <
      (1 - ρ) ^ 0 * cost ⟨(i : ℕ) + 0, Nat.add_pos_left i.pos 0⟩ := by
    have hj0 : (⟨(j : ℕ) + 0, Nat.add_pos_left j.pos 0⟩ : ℕ+) = j := Subtype.ext (add_zero _)
    have hi0 : (⟨(i : ℕ) + 0, Nat.add_pos_left i.pos 0⟩ : ℕ+) = i := Subtype.ext (add_zero _)
    rw [hj0, hi0, pow_zero, one_mul, one_mul]
    exact hcost hij
  rw [thresholdTailSum_apply, thresholdTailSum_apply]
  exact (summable_thresholdTailSum hρ₀ hρ₁ hbdd j).tsum_lt_tsum hle h0
    (summable_thresholdTailSum hρ₀ hρ₁ hbdd i)

/-- Linear growth bound on `|thresholdTailSum cost ρ j|` for linearly bounded `cost`. -/
theorem abs_thresholdTailSum_le_linear {cost : ℕ+ → ℝ} {ρ A B : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hcost : ∀ m : ℕ+, |cost m| ≤ A * (m : ℝ) + B) (j : ℕ+) :
    |thresholdTailSum cost ρ j| ≤
      (max A 0 / ρ) * (j : ℝ) + (max B 0 / ρ + max A 0 * (1 - ρ) / ρ ^ 2) := by
  let A' : ℝ := max A 0
  let B' : ℝ := max B 0
  have hA' : 0 ≤ A' := le_max_right A 0
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ₁
  have hcost' : ∀ m : ℕ+, |cost m| ≤ A' * (m : ℝ) + B' := fun m ↦
    (hcost m).trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left A 0)
      (Nat.cast_nonneg _)) (le_max_left B 0))
  have hterm : ∀ k : ℕ, ‖(1 - ρ) ^ k * cost ⟨(j : ℕ) + k, Nat.add_pos_left j.pos k⟩‖ ≤
      A' * ((k : ℝ) * (1 - ρ) ^ k) + (A' * (j : ℝ) + B') * (1 - ρ) ^ k := fun k ↦ by
    set jk : ℕ+ := ⟨(j : ℕ) + k, Nat.add_pos_left j.pos k⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h1ρ k)]
    have hcast : (jk : ℝ) = (j : ℝ) + (k : ℝ) := Nat.cast_add (j : ℕ) k
    have hjk := hcost' jk
    rw [hcast] at hjk
    calc
      (1 - ρ) ^ k * |cost jk|
          ≤ (1 - ρ) ^ k * (A' * ((j : ℝ) + (k : ℝ)) + B') :=
        mul_le_mul_of_nonneg_left hjk (pow_nonneg h1ρ k)
      _ = A' * ((k : ℝ) * (1 - ρ) ^ k) + (A' * (j : ℝ) + B') * (1 - ρ) ^ k := by ring
  have hsum_maj : Summable fun k : ℕ ↦
      A' * ((k : ℝ) * (1 - ρ) ^ k) + (A' * (j : ℝ) + B') * (1 - ρ) ^ k :=
    ((summable_nat_mul_geom hρ₀ hρ₁).mul_left A').add
      ((summable_geom_one_sub hρ₀ hρ₁).mul_left (A' * (j : ℝ) + B'))
  have hs_abs : Summable fun k : ℕ ↦
      ‖(1 - ρ) ^ k * cost ⟨(j : ℕ) + k, Nat.add_pos_left j.pos k⟩‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum_maj
  have hnorm : |thresholdTailSum cost ρ j| ≤
      ∑' k : ℕ, ‖(1 - ρ) ^ k * cost ⟨(j : ℕ) + k, Nat.add_pos_left j.pos k⟩‖ := by
    rw [thresholdTailSum_apply, ← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hs_abs
  have heval : ∑' k : ℕ, (A' * ((k : ℝ) * (1 - ρ) ^ k) + (A' * (j : ℝ) + B') * (1 - ρ) ^ k) =
      (A' / ρ) * (j : ℝ) + (B' / ρ + A' * (1 - ρ) / ρ ^ 2) := by
    rw [Summable.tsum_add ((summable_nat_mul_geom hρ₀ hρ₁).mul_left A')
      ((summable_geom_one_sub hρ₀ hρ₁).mul_left (A' * (j : ℝ) + B')),
      tsum_mul_left, tsum_mul_left, tsum_nat_mul_geom hρ₀ hρ₁, tsum_geom_zero hρ₀ hρ₁]
    ring
  exact hnorm.trans ((hs_abs.tsum_le_tsum hterm hsum_maj).trans_eq heval)

/-- Uniform bound on `|thresholdTailSum cost ρ j|` when `cost` is uniformly bounded by `M`. -/
theorem abs_thresholdTailSum_le_of_bdd {cost : ℕ+ → ℝ} {ρ M : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hcost : ∀ m : ℕ+, |cost m| ≤ M) (j : ℕ+) :
    |thresholdTailSum cost ρ j| ≤ M / ρ := by
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ₁
  have hterm : ∀ k : ℕ,
      ‖(1 - ρ) ^ k * cost ⟨(j : ℕ) + k, Nat.add_pos_left j.pos k⟩‖ ≤ M * (1 - ρ) ^ k := fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h1ρ k), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hcost _) (pow_nonneg h1ρ k)
  have hs_maj : Summable fun k : ℕ ↦ M * (1 - ρ) ^ k :=
    (summable_geom_one_sub hρ₀ hρ₁).mul_left M
  have hs_abs : Summable fun k : ℕ ↦
      ‖(1 - ρ) ^ k * cost ⟨(j : ℕ) + k, Nat.add_pos_left j.pos k⟩‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hs_maj
  have hnorm : |thresholdTailSum cost ρ j| ≤
      ∑' k : ℕ, ‖(1 - ρ) ^ k * cost ⟨(j : ℕ) + k, Nat.add_pos_left j.pos k⟩‖ := by
    rw [thresholdTailSum_apply, ← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hs_abs
  have heval : ∑' k : ℕ, M * (1 - ρ) ^ k = M / ρ := by
    rw [tsum_mul_left, tsum_geom_zero hρ₀ hρ₁, mul_one_div]
  exact hnorm.trans ((hs_abs.tsum_le_tsum hterm hs_maj).trans_eq heval)

/-- Steady-state average cost `∑_j u^n(j) * cost(j)` under increasing threshold policy `n`. -/
noncomputable def thresholdSteadyAvgCost (cost : ℕ+ → ℝ) (ρ : ℝ) (n : ℕ+) : ℝ :=
  ∑' j : ℕ+, thresholdStationaryWeight ρ n j * cost j

/-- Definitional formula for `thresholdSteadyAvgCost cost ρ`. -/
lemma thresholdSteadyAvgCost_def (cost : ℕ+ → ℝ) (ρ : ℝ) :
    thresholdSteadyAvgCost cost ρ = fun n ↦
      ∑' j : ℕ+, thresholdStationaryWeight ρ n j * cost j := by rfl

/-- Pointwise evaluation formula for `thresholdSteadyAvgCost`. -/
@[simp, grind =]
lemma thresholdSteadyAvgCost_apply (cost : ℕ+ → ℝ) (ρ : ℝ) (n : ℕ+) :
    thresholdSteadyAvgCost cost ρ n =
      ∑' j : ℕ+, thresholdStationaryWeight ρ n j * cost j := by rfl

/-- Finite-prefix plus discounted-tail formula for `thresholdSteadyAvgCost`. -/
theorem thresholdSteadyAvgCost_eq {cost : ℕ+ → ℝ} {ρ A B : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hcost : ∀ m : ℕ+, |cost m| ≤ A * (m : ℝ) + B) (n : ℕ+) :
    thresholdSteadyAvgCost cost ρ n =
      (ρ / thresholdStationaryDenom ρ n) *
        ((∑ k ∈ Finset.range ((n : ℕ) - 1), cost ⟨k + 1, Nat.succ_pos k⟩) +
          thresholdTailSum cost ρ n) := by
  have hs := summable_thresholdStationaryWeight_mul hρ₀ hρ₁ n hcost
  rw [thresholdSteadyAvgCost_apply, tsum_thresholdStationaryWeight_split n hs,
    thresholdTailSum_apply]

/-- `Finset.Ico 1 n` prefix plus discounted-tail formula for `thresholdSteadyAvgCost` of a `ℕ → ℝ`
cost sequence. -/
theorem thresholdSteadyAvgCost_eq_Ico {g : ℕ → ℝ} {ρ A B : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hg : ∀ m : ℕ+, |g (m : ℕ)| ≤ A * (m : ℝ) + B) (n : ℕ+) :
    thresholdSteadyAvgCost (fun j ↦ g (j : ℕ)) ρ n =
      (ρ / thresholdStationaryDenom ρ n) *
        ((∑ m ∈ Finset.Ico 1 (n : ℕ), g m) +
          thresholdTailSum (fun j ↦ g (j : ℕ)) ρ n) := by
  have hs := summable_thresholdStationaryWeight_mul hρ₀ hρ₁ n (f := fun j ↦ g (j : ℕ)) hg
  rw [thresholdSteadyAvgCost_apply, tsum_thresholdStationaryWeight_split_Ico n hs,
    thresholdTailSum_apply]
  rfl

/-- Threshold intersection subsidy `W(n) = (C_{n+1} - C_n) / (d_n - d_{n+1})` between thresholds
`n` and `n + 1`. -/
noncomputable def thresholdIntersection (cost : ℕ+ → ℝ) (ρ : ℝ) (n : ℕ+) : ℝ :=
  (thresholdSteadyAvgCost cost ρ (n + 1) - thresholdSteadyAvgCost cost ρ n) /
    (thresholdActiveAvg ρ n - thresholdActiveAvg ρ (n + 1))

/-- Definitional formula for `thresholdIntersection cost ρ`. -/
lemma thresholdIntersection_def (cost : ℕ+ → ℝ) (ρ : ℝ) :
    thresholdIntersection cost ρ = fun n ↦
      (thresholdSteadyAvgCost cost ρ (n + 1) - thresholdSteadyAvgCost cost ρ n) /
        (thresholdActiveAvg ρ n - thresholdActiveAvg ρ (n + 1)) := by rfl

/-- Pointwise evaluation formula for `thresholdIntersection`. -/
@[simp, grind =]
lemma thresholdIntersection_apply (cost : ℕ+ → ℝ) (ρ : ℝ) (n : ℕ+) :
    thresholdIntersection cost ρ n =
      (thresholdSteadyAvgCost cost ρ (n + 1) - thresholdSteadyAvgCost cost ρ n) /
        (thresholdActiveAvg ρ n - thresholdActiveAvg ρ (n + 1)) := by rfl

/-- Closed-form expression for `thresholdIntersection` in terms of `thresholdTailSum` and prefix
costs. -/
theorem thresholdIntersection_eq {cost : ℕ+ → ℝ} {ρ A B : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hcost : ∀ m : ℕ+, |cost m| ≤ A * (m : ℝ) + B) (n : ℕ+) :
    thresholdIntersection cost ρ n =
      ρ * ((n : ℝ) * ρ * thresholdTailSum cost ρ (n + 1) -
        ∑ k ∈ Finset.range (n : ℕ), cost ⟨k + 1, Nat.succ_pos k⟩) := by
  let D₀ := thresholdStationaryDenom ρ n
  let D₁ := thresholdStationaryDenom ρ (n + 1)
  let S := ∑ k ∈ Finset.range (n : ℕ), cost ⟨k + 1, Nat.succ_pos k⟩
  let T := thresholdTailSum cost ρ (n + 1)
  have hD₀ : D₀ ≠ 0 := (thresholdStationaryDenom_pos hρ₀.le n).ne'
  have hD₁ : D₁ ≠ 0 := (thresholdStationaryDenom_pos hρ₀.le (n + 1)).ne'
  have hS : (∑ k ∈ Finset.range ((n : ℕ) - 1), cost ⟨k + 1, Nat.succ_pos k⟩) + cost n = S := by
    have hlast : (⟨((n : ℕ) - 1) + 1, Nat.succ_pos _⟩ : ℕ+) = n :=
      Subtype.ext (pnat_sub_one_add_one n)
    calc
      (∑ k ∈ Finset.range ((n : ℕ) - 1), cost ⟨k + 1, Nat.succ_pos k⟩) + cost n
          = (∑ k ∈ Finset.range ((n : ℕ) - 1), cost ⟨k + 1, Nat.succ_pos k⟩) +
              cost ⟨((n : ℕ) - 1) + 1, Nat.succ_pos _⟩ := by rw [hlast]
      _ = ∑ k ∈ Finset.range (((n : ℕ) - 1) + 1), cost ⟨k + 1, Nat.succ_pos k⟩ :=
          (Finset.sum_range_succ (fun k ↦ cost ⟨k + 1, Nat.succ_pos k⟩) ((n : ℕ) - 1)).symm
      _ = S := by rw [pnat_sub_one_add_one n]
  have hC₀ : thresholdSteadyAvgCost cost ρ n =
      (ρ / D₀) * (S + (1 - ρ) * T) := by
    rw [thresholdSteadyAvgCost_eq hρ₀ hρ₁ hcost n,
      thresholdTailSum_eq_add hρ₀ hρ₁ hcost n, ← add_assoc, hS]
  have hC₁ : thresholdSteadyAvgCost cost ρ (n + 1) = (ρ / D₁) * (S + T) := by
    rw [thresholdSteadyAvgCost_eq hρ₀ hρ₁ hcost (n + 1), pnat_add_one_sub_one]
  rw [thresholdIntersection_apply, hC₁, hC₀, thresholdActiveAvg_sub_succ hρ₀.le n]
  change ((ρ / D₁) * (S + T) - (ρ / D₀) * (S + (1 - ρ) * T)) / (ρ / (D₀ * D₁)) =
    ρ * ((n : ℝ) * ρ * T - S)
  have hD₁_eq : D₁ = D₀ + ρ := thresholdStationaryDenom_succ ρ n
  have hD₀_eq : D₀ = (n : ℝ) * ρ + 1 - ρ := thresholdStationaryDenom_def ρ n
  field_simp [hρ₀.ne', hD₀, hD₁]
  rw [hD₁_eq, hD₀_eq]
  ring

/-- Consecutive step difference `thresholdIntersection (n + 1) - thresholdIntersection n`. -/
theorem thresholdIntersection_succ_sub {cost : ℕ+ → ℝ} {ρ A B : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hcost : ∀ m : ℕ+, |cost m| ≤ A * (m : ℝ) + B) (n : ℕ+) :
    thresholdIntersection cost ρ (n + 1) - thresholdIntersection cost ρ n =
      ρ * ((n : ℝ) * ρ + 1) * (ρ * thresholdTailSum cost ρ (n + 2) - cost (n + 1)) := by
  rw [thresholdIntersection_eq hρ₀ hρ₁ hcost (n + 1), thresholdIntersection_eq hρ₀ hρ₁ hcost n,
    thresholdTailSum_eq_add hρ₀ hρ₁ hcost (n + 1)]
  have hS : ∑ k ∈ Finset.range ((n + 1 : ℕ+) : ℕ), cost ⟨k + 1, Nat.succ_pos k⟩ =
      (∑ k ∈ Finset.range (n : ℕ), cost ⟨k + 1, Nat.succ_pos k⟩) + cost (n + 1) := by
    rw [PNat.add_coe, PNat.val_ofNat, Finset.sum_range_succ]
    congr 1
  have hn1 : ((n + 1 : ℕ+) : ℝ) = (n : ℝ) + 1 := by simp
  have hn2 : (n + 1 + 1 : ℕ+) = n + 2 := rfl
  rw [hS, hn1, hn2]
  ring

private lemma cost_le_mul_thresholdTailSum {cost : ℕ+ → ℝ} (hcost : Monotone cost) {ρ A B : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hbdd : ∀ m : ℕ+, |cost m| ≤ A * (m : ℝ) + B) (n : ℕ+) :
    cost n ≤ ρ * thresholdTailSum cost ρ n := by
  have hsum_le : ∑' k : ℕ, (1 - ρ) ^ k * cost n ≤ thresholdTailSum cost ρ n := by
    rw [thresholdTailSum_apply]
    refine ((summable_geom_one_sub hρ₀ hρ₁).mul_right (cost n)).tsum_le_tsum
      (fun k ↦ mul_le_mul_of_nonneg_left (hcost (by change (n : ℕ) ≤ (n : ℕ) + k; omega))
        (pow_nonneg (sub_nonneg.mpr hρ₁) k)) (summable_thresholdTailSum hρ₀ hρ₁ hbdd n)
  rw [tsum_mul_right, tsum_geom_zero hρ₀ hρ₁, one_div, inv_mul_eq_div] at hsum_le
  exact (div_le_iff₀' hρ₀).mp hsum_le

private lemma strictMono_pnat_of_step {f : ℕ+ → ℝ} (hstep : ∀ n : ℕ+, f n < f (n + 1)) :
    StrictMono f := by
  have hnat : StrictMono fun k : ℕ ↦ f ⟨k + 1, Nat.succ_pos k⟩ :=
    strictMono_nat_of_lt_succ fun k ↦ hstep ⟨k + 1, Nat.succ_pos k⟩
  intro a b hab
  have ha : a = ⟨(a : ℕ) - 1 + 1, Nat.succ_pos _⟩ :=
    Subtype.ext (by change (a : ℕ) = (a : ℕ) - 1 + 1; have := a.pos; omega)
  have hb : b = ⟨(b : ℕ) - 1 + 1, Nat.succ_pos _⟩ :=
    Subtype.ext (by change (b : ℕ) = (b : ℕ) - 1 + 1; have := b.pos; omega)
  rw [ha, hb]
  exact hnat (by have : (a : ℕ) < (b : ℕ) := hab; have := a.pos; omega)

/-- Strict positivity of `thresholdIntersection cost ρ n` for strictly increasing `cost`. -/
theorem thresholdIntersection_pos {cost : ℕ+ → ℝ} (hcost : StrictMono cost) {ρ A B : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hbdd : ∀ m : ℕ+, |cost m| ≤ A * (m : ℝ) + B) (n : ℕ+) :
    0 < thresholdIntersection cost ρ n := by
  rw [thresholdIntersection_eq hρ₀ hρ₁ hbdd n]
  have hT_ge := cost_le_mul_thresholdTailSum hcost.monotone hρ₀ hρ₁ hbdd (n + 1)
  have hS_lt : ∑ k ∈ Finset.range (n : ℕ), cost ⟨k + 1, Nat.succ_pos k⟩ <
      (n : ℝ) * cost (n + 1) := by
    have hlt_all : ∀ k ∈ Finset.range (n : ℕ), cost ⟨k + 1, Nat.succ_pos k⟩ < cost (n + 1) :=
      fun k hk ↦ hcost (by rw [Finset.mem_range] at hk; change k + 1 < (n : ℕ) + 1; omega)
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr n.pos⟩ hlt_all
  have hprod : (n : ℝ) * cost (n + 1) ≤ (n : ℝ) * (ρ * thresholdTailSum cost ρ (n + 1)) :=
    mul_le_mul_of_nonneg_left hT_ge (Nat.cast_nonneg _)
  exact mul_pos hρ₀ (by linarith)

/-- Strict monotonicity of `thresholdIntersection cost ρ` in the threshold `n` for strictly
increasing `cost`. -/
theorem strictMono_thresholdIntersection {cost : ℕ+ → ℝ} (hcost : StrictMono cost) {ρ A B : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hbdd : ∀ m : ℕ+, |cost m| ≤ A * (m : ℝ) + B) :
    StrictMono (thresholdIntersection cost ρ) :=
  strictMono_pnat_of_step fun n ↦ by
    rw [← sub_pos, thresholdIntersection_succ_sub hρ₀ hρ₁ hbdd n]
    have hT_ge := cost_le_mul_thresholdTailSum hcost.monotone hρ₀ hρ₁ hbdd (n + 2)
    have hlt : cost (n + 1) < cost (n + 2) :=
      hcost (by change (n : ℕ) + 1 < (n : ℕ) + 2; omega)
    exact mul_pos (by positivity) (by linarith)

end TailSumsAndIntersections

/-! ### 3. Canonical ACOE & Poisson Solution and Threshold Optimality -/

section CanonicalACOE

/-- Long-run penalized average cost `C_n + W * d_n` under threshold policy `n`. -/
noncomputable def thresholdGain (cost : ℕ+ → ℝ) (ρ W : ℝ) (n : ℕ+) : ℝ :=
  thresholdSteadyAvgCost cost ρ n + W * thresholdActiveAvg ρ n

/-- Definitional formula for `thresholdGain cost ρ W`. -/
lemma thresholdGain_def (cost : ℕ+ → ℝ) (ρ W : ℝ) :
    thresholdGain cost ρ W = fun n ↦
      thresholdSteadyAvgCost cost ρ n + W * thresholdActiveAvg ρ n := by rfl

/-- Pointwise evaluation formula for `thresholdGain`. -/
@[simp, grind =]
lemma thresholdGain_apply (cost : ℕ+ → ℝ) (ρ W : ℝ) (n : ℕ+) :
    thresholdGain cost ρ W n =
      thresholdSteadyAvgCost cost ρ n + W * thresholdActiveAvg ρ n := by rfl

/-- At `W = thresholdIntersection cost ρ n`, threshold `n` has gain `ρ * T(n + 1)`. -/
theorem thresholdGain_eq_at_intersection_left {cost : ℕ+ → ℝ} {ρ A B : ℝ} (hρ₀ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) (hcost : ∀ m : ℕ+, |cost m| ≤ A * (m : ℝ) + B) (n : ℕ+) :
    thresholdGain cost ρ (thresholdIntersection cost ρ n) n =
      ρ * thresholdTailSum cost ρ (n + 1) := by
  let D := thresholdStationaryDenom ρ n
  have hD : D ≠ 0 := (thresholdStationaryDenom_pos hρ₀.le n).ne'
  let S := ∑ k ∈ Finset.range (n : ℕ), cost ⟨k + 1, Nat.succ_pos k⟩
  have hS : (∑ k ∈ Finset.range ((n : ℕ) - 1), cost ⟨k + 1, Nat.succ_pos k⟩) + cost n = S := by
    have hlast : (⟨((n : ℕ) - 1) + 1, Nat.succ_pos _⟩ : ℕ+) = n :=
      Subtype.ext (pnat_sub_one_add_one n)
    calc
      (∑ k ∈ Finset.range ((n : ℕ) - 1), cost ⟨k + 1, Nat.succ_pos k⟩) + cost n
          = (∑ k ∈ Finset.range ((n : ℕ) - 1), cost ⟨k + 1, Nat.succ_pos k⟩) +
              cost ⟨((n : ℕ) - 1) + 1, Nat.succ_pos _⟩ := by rw [hlast]
      _ = ∑ k ∈ Finset.range (((n : ℕ) - 1) + 1), cost ⟨k + 1, Nat.succ_pos k⟩ :=
          (Finset.sum_range_succ (fun k ↦ cost ⟨k + 1, Nat.succ_pos k⟩) ((n : ℕ) - 1)).symm
      _ = S := by rw [pnat_sub_one_add_one n]
  rw [thresholdGain_apply, thresholdSteadyAvgCost_eq hρ₀ hρ₁ hcost n,
    thresholdTailSum_eq_add hρ₀ hρ₁ hcost n, ← add_assoc, hS,
    thresholdIntersection_eq hρ₀ hρ₁ hcost n, thresholdActiveAvg_def]
  change (ρ / D) * (S + (1 - ρ) * thresholdTailSum cost ρ (n + 1)) +
      ρ * ((n : ℝ) * ρ * thresholdTailSum cost ρ (n + 1) - S) * (1 / D) =
    ρ * thresholdTailSum cost ρ (n + 1)
  have hD_eq : D = (n : ℝ) * ρ + 1 - ρ := thresholdStationaryDenom_def ρ n
  field_simp [hD]
  rw [hD_eq]
  ring

/-- At `W = thresholdIntersection cost ρ n`, threshold `n + 1` also has gain `ρ * T(n + 1)`. -/
theorem thresholdGain_eq_at_intersection_right {cost : ℕ+ → ℝ} {ρ A B : ℝ} (hρ₀ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) (hcost : ∀ m : ℕ+, |cost m| ≤ A * (m : ℝ) + B) (n : ℕ+) :
    thresholdGain cost ρ (thresholdIntersection cost ρ n) (n + 1) =
      ρ * thresholdTailSum cost ρ (n + 1) := by
  have hsub : thresholdActiveAvg ρ n - thresholdActiveAvg ρ (n + 1) ≠ 0 := by
    rw [thresholdActiveAvg_sub_succ hρ₀.le n]
    exact div_ne_zero hρ₀.ne' (mul_ne_zero (thresholdStationaryDenom_pos hρ₀.le n).ne'
      (thresholdStationaryDenom_pos hρ₀.le (n + 1)).ne')
  have hdiff : thresholdGain cost ρ (thresholdIntersection cost ρ n) (n + 1) -
      thresholdGain cost ρ (thresholdIntersection cost ρ n) n = 0 := by
    rw [thresholdGain_apply, thresholdGain_apply, thresholdIntersection_apply]
    have hmul : (thresholdSteadyAvgCost cost ρ (n + 1) - thresholdSteadyAvgCost cost ρ n) /
        (thresholdActiveAvg ρ n - thresholdActiveAvg ρ (n + 1)) *
        (thresholdActiveAvg ρ n - thresholdActiveAvg ρ (n + 1)) =
        thresholdSteadyAvgCost cost ρ (n + 1) - thresholdSteadyAvgCost cost ρ n :=
      div_mul_cancel₀ _ hsub
    linarith
  linarith [thresholdGain_eq_at_intersection_left hρ₀ hρ₁ hcost n]

/-- Relative value function `V_n(j)` solving the policy Poisson equation for threshold `n`. -/
noncomputable def thresholdRelVal (cost : ℕ+ → ℝ) (ρ W : ℝ) (n j : ℕ+) : ℝ :=
  if j ≤ n then
    ∑ k ∈ Finset.range ((j : ℕ) - 1),
      (thresholdGain cost ρ W n - cost ⟨k + 1, Nat.succ_pos k⟩)
  else (W - thresholdGain cost ρ W n) / ρ + thresholdTailSum cost ρ j

/-- Definitional formula for `thresholdRelVal cost ρ W n`. -/
lemma thresholdRelVal_def (cost : ℕ+ → ℝ) (ρ W : ℝ) (n : ℕ+) :
    thresholdRelVal cost ρ W n = fun j : ℕ+ ↦
      if j ≤ n then
        ∑ k ∈ Finset.range ((j : ℕ) - 1),
          (thresholdGain cost ρ W n - cost ⟨k + 1, Nat.succ_pos k⟩)
      else (W - thresholdGain cost ρ W n) / ρ + thresholdTailSum cost ρ j := by rfl

/-- Pointwise evaluation formula for `thresholdRelVal`. -/
@[simp, grind =]
lemma thresholdRelVal_apply (cost : ℕ+ → ℝ) (ρ W : ℝ) (n j : ℕ+) :
    thresholdRelVal cost ρ W n j =
      if j ≤ n then
        ∑ k ∈ Finset.range ((j : ℕ) - 1),
          (thresholdGain cost ρ W n - cost ⟨k + 1, Nat.succ_pos k⟩)
      else (W - thresholdGain cost ρ W n) / ρ + thresholdTailSum cost ρ j := by rfl

/-- Normalization `thresholdRelVal cost ρ W n 1 = 0`. -/
lemma thresholdRelVal_one (cost : ℕ+ → ℝ) (ρ W : ℝ) (n : ℕ+) :
    thresholdRelVal cost ρ W n 1 = 0 := by
  rw [thresholdRelVal_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (show (1 : ℕ+) ≤ n from n.pos) h)]
  simp

/-- Prefix formula for `thresholdRelVal` when `j ≤ n`. -/
lemma thresholdRelVal_of_le (cost : ℕ+ → ℝ) (ρ W : ℝ) {n j : ℕ+} (hjn : j ≤ n) :
    thresholdRelVal cost ρ W n j =
      ∑ k ∈ Finset.range ((j : ℕ) - 1),
        (thresholdGain cost ρ W n - cost ⟨k + 1, Nat.succ_pos k⟩) := by
  rw [thresholdRelVal_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hjn h)]

/-- Tail-sum formula for `thresholdRelVal` for all `n ≤ j` (including `j = n`). -/
lemma thresholdRelVal_of_ge {cost : ℕ+ → ℝ} {ρ A B : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hcost : ∀ m : ℕ+, |cost m| ≤ A * (m : ℝ) + B) (W : ℝ) {n j : ℕ+} (hnj : n ≤ j) :
    thresholdRelVal cost ρ W n j =
      (W - thresholdGain cost ρ W n) / ρ + thresholdTailSum cost ρ j := by
  by_cases hjn : j ≤ n
  · cases le_antisymm hjn hnj
    rw [thresholdRelVal_of_le cost ρ W le_rfl]
    let θ := thresholdGain cost ρ W n
    let D := thresholdStationaryDenom ρ n
    have hD : D ≠ 0 := (thresholdStationaryDenom_pos hρ₀.le n).ne'
    have hθ : θ * D =
        ρ * ((∑ k ∈ Finset.range ((n : ℕ) - 1), cost ⟨k + 1, Nat.succ_pos k⟩) +
          thresholdTailSum cost ρ n) + W := by
      dsimp only [θ]
      rw [thresholdGain_apply, thresholdSteadyAvgCost_eq hρ₀ hρ₁ hcost n, thresholdActiveAvg_def]
      change ((ρ / D) * _ + W * (1 / D)) * D = _
      field_simp [hD]
    have hD_eq : D = ((n : ℕ) - 1 : ℕ) * ρ + 1 := by
      dsimp only [D]
      rw [thresholdStationaryDenom_def, Nat.cast_sub n.pos, Nat.cast_one]
      ring
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hD_eq] at hθ
    apply mul_left_cancel₀ hρ₀.ne'
    field_simp [hρ₀.ne']
    linarith
  · rw [thresholdRelVal_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hjn)]

/-- `(thresholdGain, thresholdRelVal)` solves the policy Poisson equation for `thresholdPolicy n`.
-/
theorem satisfiesPolicyPoisson_thresholdRelVal {cost : ℕ+ → ℝ} {ρ A B : ℝ} (hρ₀ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) (hcost : ∀ m : ℕ+, |cost m| ≤ A * (m : ℝ) + B) (W : ℝ) (n : ℕ+) :
    SatisfiesPolicyPoisson (fun j _ ↦ -cost j) (fun _ d ↦ boolInd d) (slotExpectationOp ρ) W
      (thresholdPolicy n) (-thresholdGain cost ρ W n) (fun j ↦ -thresholdRelVal cost ρ W n j) := by
  rw [satisfiesPolicyPoisson_neg_iff]
  intro j
  by_cases hjn : j < n
  · have hj1 : j + 1 ≤ n := by
      change (j : ℕ) + 1 ≤ (n : ℕ); have : (j : ℕ) < (n : ℕ) := hjn; omega
    have hj_sub : ((j + 1 : ℕ+) : ℕ) - 1 = ((j : ℕ) - 1) + 1 := by
      rw [PNat.add_coe, PNat.val_ofNat]; have := j.pos; omega
    have hlast : (⟨((j : ℕ) - 1) + 1, Nat.succ_pos _⟩ : ℕ+) = j :=
      Subtype.ext (pnat_sub_one_add_one j)
    rw [thresholdPolicy_of_lt hjn, boolInd_false, mul_zero, add_zero, slotExpectationOp_apply]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [thresholdRelVal_of_le cost ρ W hj1, thresholdRelVal_of_le cost ρ W hjn.le, hj_sub,
      Finset.sum_range_succ, hlast]
    ring
  · have hnj : n ≤ j := le_of_not_gt hjn
    have hnj1 : n ≤ j + 1 := hnj.trans (by change (j : ℕ) ≤ (j : ℕ) + 1; omega)
    rw [thresholdPolicy_of_le hnj, boolInd_true, mul_one, slotExpectationOp_apply]
    simp only [↓reduceIte, thresholdRelVal_one, mul_zero]
    rw [thresholdRelVal_of_ge hρ₀ hρ₁ hcost W hnj, thresholdRelVal_of_ge hρ₀ hρ₁ hcost W hnj1,
      thresholdTailSum_eq_add hρ₀ hρ₁ hcost j]
    field_simp [hρ₀.ne']
    ring

/-- Linear growth bound on `|thresholdRelVal cost ρ W n j|` for linearly bounded `cost`. -/
theorem abs_thresholdRelVal_le_linear {cost : ℕ+ → ℝ} {ρ A B : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hcost : ∀ m : ℕ+, |cost m| ≤ A * (m : ℝ) + B) (W : ℝ) (n : ℕ+) :
    ∃ C₁ C₀ : ℝ, ∀ j : ℕ+, |thresholdRelVal cost ρ W n j| ≤ C₁ * (j : ℝ) + C₀ := by
  let θ := thresholdGain cost ρ W n
  let C_pre : ℝ := |θ| + max A 0 * (n : ℝ) + max B 0
  let C₁_tail : ℝ := max A 0 / ρ
  let C₀_tail : ℝ := |(W - θ) / ρ| + (max B 0 / ρ + max A 0 * (1 - ρ) / ρ ^ 2)
  refine ⟨max C_pre C₁_tail, max 0 C₀_tail, fun j ↦ ?_⟩
  by_cases hjn : j ≤ n
  · rw [thresholdRelVal_of_le cost ρ W hjn]
    have hterm : ∀ k ∈ Finset.range ((j : ℕ) - 1),
        |θ - cost ⟨k + 1, Nat.succ_pos k⟩| ≤ C_pre := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      set pk : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
      have hk1 : pk ≤ n := by
        change k + 1 ≤ (n : ℕ); have : (j : ℕ) ≤ (n : ℕ) := hjn; omega
      have hcostk := hcost pk
      have hk_le : (pk : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk1
      have hA : A * (pk : ℝ) ≤ max A 0 * (n : ℝ) :=
        (mul_le_mul_of_nonneg_right (le_max_left A 0) (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hk_le (le_max_right A 0))
      have hB : B ≤ max B 0 := le_max_left B 0
      have hc : |cost pk| ≤ max A 0 * (n : ℝ) + max B 0 := hcostk.trans (add_le_add hA hB)
      exact (abs_sub _ _).trans (by dsimp only [C_pre]; linarith)
    have hsum : |∑ k ∈ Finset.range ((j : ℕ) - 1),
          (θ - cost ⟨k + 1, Nat.succ_pos k⟩)| ≤
        ((j : ℕ) - 1 : ℕ) * C_pre := by
      calc
        _ ≤ ∑ k ∈ Finset.range ((j : ℕ) - 1), |θ - cost ⟨k + 1, Nat.succ_pos k⟩| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range ((j : ℕ) - 1), C_pre := Finset.sum_le_sum hterm
        _ = ((j : ℕ) - 1 : ℕ) * C_pre := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hCpre_nn : 0 ≤ C_pre := by
      have : 0 ≤ max A 0 * (n : ℝ) := mul_nonneg (le_max_right A 0) (Nat.cast_nonneg _)
      have : 0 ≤ max B 0 := le_max_right B 0
      dsimp only [C_pre]
      positivity
    have hj_le : (((j : ℕ) - 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    calc
      |∑ k ∈ Finset.range ((j : ℕ) - 1), (θ - cost ⟨k + 1, Nat.succ_pos k⟩)|
          ≤ (((j : ℕ) - 1 : ℕ) : ℝ) * C_pre := hsum
      _ ≤ (j : ℝ) * C_pre := mul_le_mul_of_nonneg_right hj_le hCpre_nn
      _ ≤ max C_pre C₁_tail * (j : ℝ) + max 0 C₀_tail := by
        nlinarith [le_max_left C_pre C₁_tail, le_max_left (0 : ℝ) C₀_tail,
          (Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ (j : ℝ))]
  · rw [thresholdRelVal_of_ge hρ₀ hρ₁ hcost W (le_of_not_ge hjn)]
    have htail := abs_thresholdTailSum_le_linear hρ₀ hρ₁ hcost j
    have h1 : |((W - θ) / ρ) + thresholdTailSum cost ρ j| ≤
        C₁_tail * (j : ℝ) + C₀_tail :=
      (abs_add_le _ _).trans (by dsimp only [C₁_tail, C₀_tail]; linarith)
    nlinarith [le_max_right C_pre C₁_tail, le_max_right (0 : ℝ) C₀_tail,
      (Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ (j : ℝ))]

/-- Uniform bound on `|thresholdRelVal cost ρ W n j|` when `cost` is uniformly bounded by `M`. -/
theorem abs_thresholdRelVal_le_bdd {cost : ℕ+ → ℝ} {ρ M : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hcost : ∀ m : ℕ+, |cost m| ≤ M) (W : ℝ) (n : ℕ+) :
    ∃ B : ℝ, ∀ j : ℕ+, |thresholdRelVal cost ρ W n j| ≤ B := by
  let θ := thresholdGain cost ρ W n
  have hM0 : 0 ≤ M := (abs_nonneg (cost 1)).trans (hcost 1)
  refine ⟨max ((n : ℝ) * (|θ| + M)) (|(W - θ) / ρ| + M / ρ), fun j ↦ ?_⟩
  by_cases hjn : j ≤ n
  · rw [thresholdRelVal_of_le cost ρ W hjn]
    have hsum : |∑ k ∈ Finset.range ((j : ℕ) - 1), (θ - cost ⟨k + 1, Nat.succ_pos k⟩)| ≤
        ((j : ℕ) - 1 : ℕ) * (|θ| + M) := by
      calc
        _ ≤ ∑ k ∈ Finset.range ((j : ℕ) - 1), |θ - cost ⟨k + 1, Nat.succ_pos k⟩| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range ((j : ℕ) - 1), (|θ| + M) :=
          Finset.sum_le_sum fun k _ ↦ (abs_sub _ _).trans (add_le_add le_rfl (hcost _))
        _ = ((j : ℕ) - 1 : ℕ) * (|θ| + M) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hj_le : (((j : ℕ) - 1 : ℕ) : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr ((Nat.sub_le _ _).trans hjn)
    have hle : (((j : ℕ) - 1 : ℕ) : ℝ) * (|θ| + M) ≤ (n : ℝ) * (|θ| + M) :=
      mul_le_mul_of_nonneg_right hj_le (by positivity)
    exact (hsum.trans hle).trans (le_max_left _ _)
  · rw [thresholdRelVal_of_ge hρ₀ hρ₁ (A := 0) (B := M) (fun m ↦ by simpa using hcost m) W
      (le_of_not_ge hjn)]
    have htail := abs_thresholdTailSum_le_of_bdd hρ₀ hρ₁ hcost j
    exact ((abs_add_le _ _).trans (add_le_add le_rfl htail)).trans (le_max_right _ _)

/-- Strict monotonicity of `thresholdRelVal cost ρ W n` when `cost` is strictly increasing and
`n = 1` or `W ≥ thresholdIntersection cost ρ m` (`n = m + 1`). -/
theorem strictMono_thresholdRelVal {cost : ℕ+ → ℝ} (hcost : StrictMono cost) {ρ A B : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hbdd : ∀ m : ℕ+, |cost m| ≤ A * (m : ℝ) + B) (W : ℝ) {n : ℕ+}
    (hW : n = 1 ∨ ∃ m : ℕ+, n = m + 1 ∧ thresholdIntersection cost ρ m ≤ W) :
    StrictMono (thresholdRelVal cost ρ W n) :=
  strictMono_pnat_of_step fun j ↦ by
    by_cases hjn : j < n
    · have hj1 : j + 1 ≤ n := by
        change (j : ℕ) + 1 ≤ (n : ℕ); have : (j : ℕ) < (n : ℕ) := hjn; omega
      have hj_sub : ((j + 1 : ℕ+) : ℕ) - 1 = ((j : ℕ) - 1) + 1 := by
        rw [PNat.add_coe, PNat.val_ofNat]; have := j.pos; omega
      have hlast : (⟨((j : ℕ) - 1) + 1, Nat.succ_pos _⟩ : ℕ+) = j :=
        Subtype.ext (pnat_sub_one_add_one j)
      rw [← sub_pos, thresholdRelVal_of_le cost ρ W hj1, thresholdRelVal_of_le cost ρ W hjn.le,
        hj_sub, Finset.sum_range_succ, hlast]
      have hsub : (∑ k ∈ Finset.range ((j : ℕ) - 1),
            (thresholdGain cost ρ W n - cost ⟨k + 1, Nat.succ_pos k⟩)) +
            (thresholdGain cost ρ W n - cost j) -
          ∑ k ∈ Finset.range ((j : ℕ) - 1),
            (thresholdGain cost ρ W n - cost ⟨k + 1, Nat.succ_pos k⟩) =
          thresholdGain cost ρ W n - cost j := by ring
      rw [hsub, sub_pos]
      rcases hW with rfl | ⟨m, rfl, hmW⟩
      · exfalso; have := j.pos; have : (j : ℕ) < 1 := hjn; omega
      · have hgain_ge : ρ * thresholdTailSum cost ρ (m + 1) ≤
            thresholdGain cost ρ W (m + 1) := by
          rw [← thresholdGain_eq_at_intersection_right hρ₀ hρ₁ hbdd m, thresholdGain_apply,
            thresholdGain_apply]
          have := mul_le_mul_of_nonneg_left hmW (thresholdActiveAvg_pos hρ₀.le (m + 1)).le
          linarith
        exact (hcost hjn).trans_le
          ((cost_le_mul_thresholdTailSum hcost.monotone hρ₀ hρ₁ hbdd (m + 1)).trans hgain_ge)
    · have hnj : n ≤ j := le_of_not_gt hjn
      have hnj1 : n ≤ j + 1 := hnj.trans (by change (j : ℕ) ≤ (j : ℕ) + 1; omega)
      rw [thresholdRelVal_of_ge hρ₀ hρ₁ hbdd W hnj, thresholdRelVal_of_ge hρ₀ hρ₁ hbdd W hnj1]
      have hlt := strictMono_thresholdTailSum hcost hρ₀ hρ₁ hbdd
        (show j < j + 1 by change (j : ℕ) < (j : ℕ) + 1; omega)
      linarith

private lemma mul_thresholdRelVal_of_ge {cost : ℕ+ → ℝ} {ρ A B : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hbdd : ∀ m : ℕ+, |cost m| ≤ A * (m : ℝ) + B) (W : ℝ) {n k : ℕ+} (hnk : n ≤ k) :
    ρ * thresholdRelVal cost ρ W n k =
      W - thresholdGain cost ρ W n + ρ * thresholdTailSum cost ρ k := by
  rw [thresholdRelVal_of_ge hρ₀ hρ₁ hbdd W hnk]
  field_simp [hρ₀.ne']

private lemma thresholdGain_le_of_le_intersection {cost : ℕ+ → ℝ} {ρ A B : ℝ} (hρ₀ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) (hbdd : ∀ m : ℕ+, |cost m| ≤ A * (m : ℝ) + B) {W : ℝ} {n : ℕ+}
    (hW : W ≤ thresholdIntersection cost ρ n) :
    thresholdGain cost ρ W n ≤ ρ * thresholdTailSum cost ρ (n + 1) := by
  rw [← thresholdGain_eq_at_intersection_left hρ₀ hρ₁ hbdd n, thresholdGain_apply,
    thresholdGain_apply]
  have := mul_le_mul_of_nonneg_left hW (thresholdActiveAvg_pos hρ₀.le n).le
  linarith

private lemma thresholdGain_ge_of_ge_intersection {cost : ℕ+ → ℝ} {ρ A B : ℝ} (hρ₀ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) (hbdd : ∀ m : ℕ+, |cost m| ≤ A * (m : ℝ) + B) {W : ℝ} {m : ℕ+}
    (hW : thresholdIntersection cost ρ m ≤ W) :
    ρ * thresholdTailSum cost ρ (m + 1) ≤ thresholdGain cost ρ W (m + 1) := by
  rw [← thresholdGain_eq_at_intersection_right hρ₀ hρ₁ hbdd m, thresholdGain_apply,
    thresholdGain_apply]
  have := mul_le_mul_of_nonneg_left hW (thresholdActiveAvg_pos hρ₀.le (m + 1)).le
  linarith

/-- For `W ≤ thresholdIntersection cost ρ 1`, `thresholdPolicy 1` is a canonical optimal policy
for `(thresholdGain cost ρ W 1, thresholdRelVal cost ρ W 1)`. -/
theorem isCanonicalPolicy_thresholdPolicy_one {cost : ℕ+ → ℝ} (hcost : StrictMono cost)
    {ρ A B : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hbdd : ∀ m : ℕ+, |cost m| ≤ A * (m : ℝ) + B)
    {W : ℝ} (hW : W ≤ thresholdIntersection cost ρ 1) :
    IsCanonicalPolicy (fun j _ ↦ -cost j) (fun _ d ↦ boolInd d) (slotExpectationOp ρ) W
      (-thresholdGain cost ρ W 1) (fun j ↦ -thresholdRelVal cost ρ W 1 j)
      (thresholdPolicy 1) := by
  have hPoiss := satisfiesPolicyPoisson_thresholdRelVal hρ₀ hρ₁ hbdd W 1
  have hMono := strictMono_thresholdRelVal hcost hρ₀ hρ₁ hbdd W (Or.inl rfl)
  rw [isCanonicalPolicy_neg_iff]
  refine ⟨fun j ↦ ?_, (satisfiesPolicyPoisson_neg_iff _ _ _ _ _ _).mp hPoiss⟩
  have hj_poiss := (satisfiesPolicyPoisson_neg_iff _ _ _ _ _ _).mp hPoiss j
  rw [thresholdPolicy_of_le (show (1 : ℕ+) ≤ j from j.pos), boolInd_true, mul_one] at hj_poiss
  rw [hj_poiss, slotExpectationOp_apply, slotExpectationOp_apply]
  simp only [Bool.false_eq_true, ↓reduceIte, thresholdRelVal_one, mul_zero]
  symm
  refine min_eq_right ?_
  have hj2 : (1 : ℕ+) + 1 ≤ j + 1 := by change 2 ≤ (j : ℕ) + 1; have := j.pos; omega
  have hV2 := mul_le_mul_of_nonneg_left (hMono.monotone hj2) hρ₀.le
  have hgain := thresholdGain_le_of_le_intersection hρ₀ hρ₁ hbdd hW
  have hmul := mul_thresholdRelVal_of_ge hρ₀ hρ₁ hbdd W (show (1 : ℕ+) ≤ 1 + 1 by decide)
  linarith

/-- For `thresholdIntersection cost ρ m ≤ W ≤ thresholdIntersection cost ρ (m + 1)`,
`thresholdPolicy (m + 1)` is a canonical optimal policy for `(thresholdGain, thresholdRelVal)`. -/
theorem isCanonicalPolicy_thresholdPolicy_succ {cost : ℕ+ → ℝ} (hcost : StrictMono cost)
    {ρ A B : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hbdd : ∀ m : ℕ+, |cost m| ≤ A * (m : ℝ) + B)
    {W : ℝ} {m : ℕ+} (hm_lo : thresholdIntersection cost ρ m ≤ W)
    (hm_hi : W ≤ thresholdIntersection cost ρ (m + 1)) :
    IsCanonicalPolicy (fun j _ ↦ -cost j) (fun _ d ↦ boolInd d) (slotExpectationOp ρ) W
      (-thresholdGain cost ρ W (m + 1)) (fun j ↦ -thresholdRelVal cost ρ W (m + 1) j)
      (thresholdPolicy (m + 1)) := by
  have hPoiss := satisfiesPolicyPoisson_thresholdRelVal hρ₀ hρ₁ hbdd W (m + 1)
  have hMono := strictMono_thresholdRelVal hcost hρ₀ hρ₁ hbdd W (Or.inr ⟨m, rfl, hm_lo⟩)
  rw [isCanonicalPolicy_neg_iff]
  refine ⟨fun j ↦ ?_, (satisfiesPolicyPoisson_neg_iff _ _ _ _ _ _).mp hPoiss⟩
  have hj_poiss := (satisfiesPolicyPoisson_neg_iff _ _ _ _ _ _).mp hPoiss j
  by_cases hjm : j < m + 1
  · rw [thresholdPolicy_of_lt hjm, boolInd_false, mul_zero, add_zero] at hj_poiss
    rw [hj_poiss, slotExpectationOp_apply, slotExpectationOp_apply]
    simp only [Bool.false_eq_true, ↓reduceIte, thresholdRelVal_one, mul_zero]
    symm
    refine min_eq_left ?_
    have hj1 : j + 1 ≤ m + 1 := by
      change (j : ℕ) + 1 ≤ ((m + 1 : ℕ+) : ℕ); have : (j : ℕ) < ((m + 1 : ℕ+) : ℕ) := hjm; omega
    have hV_le := mul_le_mul_of_nonneg_left (hMono.monotone hj1) hρ₀.le
    have hgain := thresholdGain_ge_of_ge_intersection hρ₀ hρ₁ hbdd hm_lo
    have hmul := mul_thresholdRelVal_of_ge hρ₀ hρ₁ hbdd W (le_rfl : m + 1 ≤ m + 1)
    linarith
  · have hmj : m + 1 ≤ j := le_of_not_gt hjm
    rw [thresholdPolicy_of_le hmj, boolInd_true, mul_one] at hj_poiss
    rw [hj_poiss, slotExpectationOp_apply, slotExpectationOp_apply]
    simp only [Bool.false_eq_true, ↓reduceIte, thresholdRelVal_one, mul_zero]
    symm
    refine min_eq_right ?_
    have hj2 : (m + 1) + 1 ≤ j + 1 := by
      change (m : ℕ) + 2 ≤ (j : ℕ) + 1; have : (m : ℕ) + 1 ≤ (j : ℕ) := hmj; omega
    have hV_le := mul_le_mul_of_nonneg_left (hMono.monotone hj2) hρ₀.le
    have hgain := thresholdGain_le_of_le_intersection hρ₀ hρ₁ hbdd hm_hi
    have hmul := mul_thresholdRelVal_of_ge hρ₀ hρ₁ hbdd W
      (show m + 1 ≤ (m + 1) + 1 by change (m : ℕ) + 1 ≤ (m : ℕ) + 2; omega)
    linarith

/-- Long-run average penalized cost under stationary threshold policy `thresholdPolicy n` equals
`thresholdGain cost ρ W n` from any initial state `j₀`. -/
theorem singleCausalLongRunAvg_thresholdPolicy {cost : ℕ+ → ℝ} {ρ A B : ℝ} (hρ₀ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) (hcost : ∀ m : ℕ+, |cost m| ≤ A * (m : ℝ) + B) (W : ℝ) (n j₀ : ℕ+) :
    singleCausalLongRunAvg ρ hρ₀.le hρ₁ cost W (stationaryCausalPolicy (thresholdPolicy n)) j₀ =
      (thresholdGain cost ρ W n : EReal) := by
  obtain ⟨C₁, C₀, hV⟩ := abs_thresholdRelVal_le_linear hρ₀ hρ₁ hcost W n
  exact singleCausalLongRunAvg_stationary_eq_of_satisfiesPolicyPoisson_linear ρ hρ₀.le hρ₁
    (satisfiesPolicyPoisson_thresholdRelVal hρ₀ hρ₁ hcost W n) hV j₀
    (tendsto_iterate_threshold_age_div hρ₀ hρ₁ n j₀)

/-- Long-run average active time under `thresholdPolicy n` equals `thresholdActiveAvg ρ n`. -/
theorem singleCausalLongRunAvg_active_thresholdPolicy {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (n j₀ : ℕ+) :
    singleCausalLongRunAvg ρ hρ₀.le hρ₁ (fun _ ↦ 0) 1
        (stationaryCausalPolicy (thresholdPolicy n)) j₀ =
      (thresholdActiveAvg ρ n : EReal) := by
  have h := singleCausalLongRunAvg_thresholdPolicy (cost := fun _ ↦ (0 : ℝ)) hρ₀ hρ₁
    (A := 0) (B := 0) (fun _ ↦ by norm_num) 1 n j₀
  have hC0 : thresholdSteadyAvgCost (fun _ ↦ (0 : ℝ)) ρ n = 0 := by
    rw [thresholdSteadyAvgCost_apply]
    simp
  have hgain : thresholdGain (fun _ ↦ (0 : ℝ)) ρ 1 n = thresholdActiveAvg ρ n := by
    rw [thresholdGain_apply, hC0, zero_add, one_mul]
  rwa [hgain] at h

/-- Causal optimality of `thresholdPolicy n` in the linearly-coercive `0 ≤ W` regime. -/
theorem thresholdGain_le_singleCausalLongRunAvg_linear {cost : ℕ+ → ℝ} (hcost : StrictMono cost)
    {ρ A B c₀ c₁ W : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hbdd : ∀ m : ℕ+, |cost m| ≤ A * (m : ℝ) + B) (hW : 0 ≤ W) (hc₀ : 0 < c₀)
    (hage : ∀ j : ℕ+, (j : ℝ) ≤ c₀ * cost j + c₁) {n : ℕ+}
    (hn : (n = 1 ∧ W ≤ thresholdIntersection cost ρ 1) ∨
      ∃ m : ℕ+, n = m + 1 ∧ thresholdIntersection cost ρ m ≤ W ∧
        W ≤ thresholdIntersection cost ρ (m + 1))
    (φ : SingleCausalPolicy) (j₀ : ℕ+) :
    (thresholdGain cost ρ W n : EReal) ≤ singleCausalLongRunAvg ρ hρ₀.le hρ₁ cost W φ j₀ := by
  have hACOE : SatisfiesACOE (fun j _ ↦ -cost j) (fun _ d ↦ boolInd d) (slotExpectationOp ρ) W
      (-thresholdGain cost ρ W n) (fun j ↦ -thresholdRelVal cost ρ W n j) := by
    rcases hn with ⟨rfl, hW1⟩ | ⟨m, rfl, hlo, hhi⟩
    · exact (isCanonicalPolicy_thresholdPolicy_one hcost hρ₀ hρ₁ hbdd hW1).1
    · exact (isCanonicalPolicy_thresholdPolicy_succ hcost hρ₀ hρ₁ hbdd hlo hhi).1
  obtain ⟨C₁, C₀, hV⟩ := abs_thresholdRelVal_le_linear hρ₀ hρ₁ hbdd W n
  exact le_singleCausalLongRunAvg_of_satisfiesACOE_linear ρ hρ₀.le hρ₁ hACOE hW hc₀ hage
    (fun j ↦ (abs_le.mp (hV j)).2) φ j₀

/-- Causal optimality of `thresholdPolicy n` for uniformly bounded costs across ALL `W : ℝ`. -/
theorem thresholdGain_le_singleCausalLongRunAvg_bdd {cost : ℕ+ → ℝ} (hcost : StrictMono cost)
    {ρ M : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hbdd : ∀ m : ℕ+, |cost m| ≤ M) {W : ℝ} {n : ℕ+}
    (hn : (n = 1 ∧ W ≤ thresholdIntersection cost ρ 1) ∨
      ∃ m : ℕ+, n = m + 1 ∧ thresholdIntersection cost ρ m ≤ W ∧
        W ≤ thresholdIntersection cost ρ (m + 1))
    (φ : SingleCausalPolicy) (j₀ : ℕ+) :
    (thresholdGain cost ρ W n : EReal) ≤ singleCausalLongRunAvg ρ hρ₀.le hρ₁ cost W φ j₀ := by
  have hlin : ∀ m : ℕ+, |cost m| ≤ 0 * (m : ℝ) + M := fun m ↦ by simpa using hbdd m
  have hACOE : SatisfiesACOE (fun j _ ↦ -cost j) (fun _ d ↦ boolInd d) (slotExpectationOp ρ) W
      (-thresholdGain cost ρ W n) (fun j ↦ -thresholdRelVal cost ρ W n j) := by
    rcases hn with ⟨rfl, hW1⟩ | ⟨m, rfl, hlo, hhi⟩
    · exact (isCanonicalPolicy_thresholdPolicy_one hcost hρ₀ hρ₁ hlin hW1).1
    · exact (isCanonicalPolicy_thresholdPolicy_succ hcost hρ₀ hρ₁ hlin hlo hhi).1
  obtain ⟨B, hV⟩ := abs_thresholdRelVal_le_bdd hρ₀ hρ₁ hbdd W n
  exact le_singleCausalLongRunAvg_of_satisfiesACOE_bdd ρ hρ₀.le hρ₁ hACOE hV φ j₀

end CanonicalACOE

/-! ### 4. Generic Indexability and Whittle Index Infrastructure -/

section IndexabilityAndWhittle

/-- Passive action is optimal at state `j` under subsidy `W` in the linearly-bounded canonical
bellman sense. -/
def IsPassiveOptimalLinear (cost : ℕ+ → ℝ) (ρ W : ℝ) (j : ℕ+) : Prop :=
  ∃ (θ C₁ C₀ : ℝ) (V : ℕ+ → ℝ) (π : ℕ+ → Bool),
    (∀ k, |V k| ≤ C₁ * (k : ℝ) + C₀) ∧
    IsCanonicalPolicy (fun k _ ↦ -cost k) (fun _ d ↦ boolInd d) (slotExpectationOp ρ) W
      (-θ) (fun k ↦ -V k) π ∧
    π j = false

/-- Characterization of `IsPassiveOptimalLinear`. -/
@[simp, grind =]
lemma isPassiveOptimalLinear_iff (cost : ℕ+ → ℝ) (ρ W : ℝ) (j : ℕ+) :
    IsPassiveOptimalLinear cost ρ W j ↔
      ∃ (θ C₁ C₀ : ℝ) (V : ℕ+ → ℝ) (π : ℕ+ → Bool),
        (∀ k, |V k| ≤ C₁ * (k : ℝ) + C₀) ∧
        IsCanonicalPolicy (fun k _ ↦ -cost k) (fun _ d ↦ boolInd d) (slotExpectationOp ρ) W
          (-θ) (fun k ↦ -V k) π ∧
        π j = false := by rfl

/-- Passive action is optimal at state `j` under subsidy `W` in the uniformly-bounded canonical
Bellman sense. -/
def IsPassiveOptimalBdd (cost : ℕ+ → ℝ) (ρ W : ℝ) (j : ℕ+) : Prop :=
  ∃ (θ B : ℝ) (V : ℕ+ → ℝ) (π : ℕ+ → Bool),
    (∀ k, |V k| ≤ B) ∧
    IsCanonicalPolicy (fun k _ ↦ -cost k) (fun _ d ↦ boolInd d) (slotExpectationOp ρ) W
      (-θ) (fun k ↦ -V k) π ∧
    π j = false

/-- Characterization of `IsPassiveOptimalBdd`. -/
@[simp, grind =]
lemma isPassiveOptimalBdd_iff (cost : ℕ+ → ℝ) (ρ W : ℝ) (j : ℕ+) :
    IsPassiveOptimalBdd cost ρ W j ↔
      ∃ (θ B : ℝ) (V : ℕ+ → ℝ) (π : ℕ+ → Bool),
        (∀ k, |V k| ≤ B) ∧
        IsCanonicalPolicy (fun k _ ↦ -cost k) (fun _ d ↦ boolInd d) (slotExpectationOp ρ) W
          (-θ) (fun k ↦ -V k) π ∧
        π j = false := by rfl

/-- Passive-optimal state set `D(W)` in the linearly-bounded canonical regime. -/
def passiveOptimalSetLinear (cost : ℕ+ → ℝ) (ρ W : ℝ) : Set ℕ+ :=
  {j : ℕ+ | IsPassiveOptimalLinear cost ρ W j}

/-- Definitional formula for `passiveOptimalSetLinear cost ρ W`. -/
lemma passiveOptimalSetLinear_def (cost : ℕ+ → ℝ) (ρ W : ℝ) :
    passiveOptimalSetLinear cost ρ W = {j : ℕ+ | IsPassiveOptimalLinear cost ρ W j} := by rfl

/-- Membership characterization for `passiveOptimalSetLinear`. -/
@[simp, grind =]
lemma mem_passiveOptimalSetLinear (cost : ℕ+ → ℝ) (ρ W : ℝ) (j : ℕ+) :
    j ∈ passiveOptimalSetLinear cost ρ W ↔ IsPassiveOptimalLinear cost ρ W j := by rfl

/-- Passive-optimal state set `D(W)` in the uniformly-bounded canonical regime. -/
def passiveOptimalSetBdd (cost : ℕ+ → ℝ) (ρ W : ℝ) : Set ℕ+ :=
  {j : ℕ+ | IsPassiveOptimalBdd cost ρ W j}

/-- Definitional formula for `passiveOptimalSetBdd cost ρ W`. -/
lemma passiveOptimalSetBdd_def (cost : ℕ+ → ℝ) (ρ W : ℝ) :
    passiveOptimalSetBdd cost ρ W = {j : ℕ+ | IsPassiveOptimalBdd cost ρ W j} := by rfl

/-- Membership characterization for `passiveOptimalSetBdd`. -/
@[simp, grind =]
lemma mem_passiveOptimalSetBdd (cost : ℕ+ → ℝ) (ρ W : ℝ) (j : ℕ+) :
    j ∈ passiveOptimalSetBdd cost ρ W ↔ IsPassiveOptimalBdd cost ρ W j := by rfl

/-- Indexability of a family of passive-optimal sets `D : ℝ → Set ℕ+`. -/
def IsIndexable (D : ℝ → Set ℕ+) : Prop :=
  ∀ ⦃W' W : ℝ⦄, W' < W → D W' ⊆ D W

/-- Characterization of `IsIndexable`. -/
@[simp, grind =]
lemma isIndexable_iff (D : ℝ → Set ℕ+) :
    IsIndexable D ↔ ∀ ⦃W' W : ℝ⦄, W' < W → D W' ⊆ D W := by rfl

/-- Whittle index `sInf {W | j ∈ D W}` at state `j : ℕ+`. -/
noncomputable def whittleIndex (D : ℝ → Set ℕ+) (j : ℕ+) : ℝ :=
  sInf {W : ℝ | j ∈ D W}

/-- Definitional formula for `whittleIndex D`. -/
lemma whittleIndex_def (D : ℝ → Set ℕ+) :
    whittleIndex D = fun j : ℕ+ ↦ sInf {W : ℝ | j ∈ D W} := by rfl

/-- Pointwise evaluation formula for `whittleIndex`. -/
@[simp, grind =]
lemma whittleIndex_apply (D : ℝ → Set ℕ+) (j : ℕ+) :
    whittleIndex D j = sInf {W : ℝ | j ∈ D W} := by rfl

private lemma iterate_policyTransitionOp_abs_le {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {π : ℕ+ → Bool} {C₁ C₀ : ℝ} {V : ℕ+ → ℝ} (hV : ∀ k : ℕ+, |V k| ≤ C₁ * (k : ℝ) + C₀)
    (T : ℕ) (j₀ : ℕ+) :
    |((policyTransitionOp (slotExpectationOp ρ) π)^[T] V) j₀| ≤
      C₁ * ((policyTransitionOp (slotExpectationOp ρ) π)^[T] (fun k ↦ (k : ℝ))) j₀ + C₀ := by
  let P := policyTransitionOp (slotExpectationOp ρ) π
  have hP : IsMarkovExpectationOp P := IsMarkovExpectationOp.policyTransitionOp
    (fun d ↦ isMarkovExpectationOp_slotExpectationOp hρ₀ hρ₁ d) _
  have hlin : (P^[T] (fun j ↦ C₁ * (j : ℝ) + C₀)) j₀ =
      C₁ * (P^[T] (fun j ↦ (j : ℝ))) j₀ + C₀ := by
    change (P^[T] (C₁ • (fun j : ℕ+ ↦ (j : ℝ)) + fun _ ↦ C₀)) j₀ = _
    rw [← FunLike.coe_pow_eq_iterate, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, FunLike.coe_pow_eq_iterate, hP.iterate_map_const C₀ T]
  have hhi := (hP.iterate_mono T (fun j ↦ (abs_le.mp (hV j)).2) j₀).trans_eq hlin
  have hlo : -(C₁ * (P^[T] (fun j ↦ (j : ℝ))) j₀ + C₀) ≤ (P^[T] V) j₀ := by
    have h1 := hP.iterate_mono T (fun j ↦ (abs_le.mp (hV j)).1) j₀
    change (P^[T] (-(fun j : ℕ+ ↦ C₁ * (j : ℝ) + C₀))) j₀ ≤ _ at h1
    rw [← FunLike.coe_pow_eq_iterate, map_neg, Pi.neg_apply, FunLike.coe_pow_eq_iterate,
      hlin] at h1
    exact h1
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- Gain comparison `θ' ≤ θ` for coercive `cost`, any linearly-bounded `SatisfiesACOE` solution
`(θ', V')`, and any linearly-bounded `IsCanonicalPolicy` (or `SatisfiesPolicyPoisson`) solution
`(θ, V, π)` across ALL `W : ℝ`. -/
theorem gain_le_of_satisfiesACOE_of_policyPoisson_coercive {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {cost : ℕ+ → ℝ} {W c₀ c₁ : ℝ} (hc₀ : 0 < c₀)
    (hage : ∀ j : ℕ+, (j : ℝ) ≤ c₀ * cost j + c₁)
    {θ C₁ C₀ : ℝ} {V : ℕ+ → ℝ} {π : ℕ+ → Bool}
    (hPoiss : SatisfiesPolicyPoisson (fun k _ ↦ -cost k) (fun _ d ↦ boolInd d)
      (slotExpectationOp ρ) W π (-θ) (fun k ↦ -V k))
    (hV : ∀ k : ℕ+, |V k| ≤ C₁ * (k : ℝ) + C₀)
    {θ' C₁' C₀' : ℝ} {V' : ℕ+ → ℝ}
    (hACOE : SatisfiesACOE (fun k _ ↦ -cost k) (fun _ d ↦ boolInd d) (slotExpectationOp ρ) W
      (-θ') (fun k ↦ -V' k))
    (hV' : ∀ k : ℕ+, |V' k| ≤ C₁' * (k : ℝ) + C₀') :
    θ' ≤ θ := by
  let P := policyTransitionOp (slotExpectationOp ρ) π
  let φ := stationaryCausalPolicy π
  have hK : ∀ d : Bool, IsMarkovExpectationOp (slotExpectationOp ρ d) :=
    fun d ↦ isMarkovExpectationOp_slotExpectationOp hρ₀ hρ₁ d
  have hP : IsMarkovExpectationOp P := IsMarkovExpectationOp.policyTransitionOp hK π
  let a : ℕ → ℝ := fun t ↦ (P^[t] (fun k : ℕ+ ↦ (k : ℝ))) 1
  have ha_eq : ∀ t : ℕ,
      a t = singleCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ (j : ℝ)) φ 1 t := fun t ↦
    (singleCausalStepExpected_stationary ρ hρ₀ hρ₁ (fun j ↦ (j : ℝ)) π 1 t).symm
  have ha₀ : ∀ t : ℕ, 0 ≤ a t := fun t ↦ hP.iterate_nonneg t (fun _ ↦ Nat.cast_nonneg _) 1
  have htele : ∀ T : ℕ,
      ∑ t ∈ Finset.range T, (P^[t] (fun y ↦ cost y + W * boolInd (π y))) 1 =
        (T : ℝ) * θ + V 1 - (P^[T] V) 1 := fun T ↦ by
    have hneg := sum_iterate_policyTransitionOp_of_satisfiesPolicyPoisson hK hPoiss T 1
    have hfun : (fun y ↦ netReward (fun j _ ↦ -cost j) (fun _ d ↦ boolInd d) W y (π y)) =
        -(fun y ↦ cost y + W * boolInd (π y)) := by
      ext y; simp [netReward_apply]; ring
    have hsum_neg : ∑ t ∈ Finset.range T,
          (P^[t] (fun y ↦ netReward (fun j _ ↦ -cost j) (fun _ d ↦ boolInd d) W y (π y))) 1 =
        -∑ t ∈ Finset.range T, (P^[t] (fun y ↦ cost y + W * boolInd (π y))) 1 := by
      rw [hfun, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← FunLike.coe_pow_eq_iterate, map_neg, Pi.neg_apply, FunLike.coe_pow_eq_iterate]
    have hV_neg : (P^[T] (fun y ↦ -V y)) 1 = -(P^[T] V) 1 := by
      change (P^[T] (-V)) 1 = _
      rw [← FunLike.coe_pow_eq_iterate, map_neg, Pi.neg_apply, FunLike.coe_pow_eq_iterate]
    change ∑ t ∈ Finset.range T,
        (P^[t] (fun y ↦ netReward (fun j _ ↦ -cost j) (fun _ d ↦ boolInd d) W y (π y))) 1 =
      (T : ℝ) * (-θ) + (-V 1) - (P^[T] (fun y ↦ -V y)) 1 at hneg
    rw [hsum_neg, hV_neg] at hneg
    linarith
  let MW : ℝ := max (-W) 0
  have hMW_nn : ∀ d : Bool, 0 ≤ W * boolInd d + MW := fun d ↦ by
    cases d
    · simp [MW]
    · simp only [boolInd_true, mul_one, MW]; linarith [le_max_left (-W) 0]
  let cost_eff : ℕ+ → ℝ := fun k ↦ cost k + W * boolInd (π k) + MW
  have hage_eff : ∀ k : ℕ+, (k : ℝ) ≤ c₀ * cost_eff k + c₁ := fun k ↦ by
    dsimp only [cost_eff]
    nlinarith [hage k, hMW_nn (π k)]
  have hC1_nn : 0 ≤ C₁ := by
    by_contra hneg
    push Not at hneg
    obtain ⟨m, hm⟩ := exists_nat_gt (-C₀ / C₁)
    set pm : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
    have hv := (abs_nonneg _).trans (hV pm)
    have hm1 : (-C₀ / C₁) < ((m + 1 : ℕ) : ℝ) := by
      have : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    have hlt := (div_lt_iff_of_neg hneg).mp hm1
    have hcast : (pm : ℝ) = ((m + 1 : ℕ) : ℝ) := rfl
    rw [hcast] at hv
    linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (c₀ * C₁)
  have hMc : 0 < (M : ℝ) - c₀ * C₁ := sub_pos.mpr hM
  have hsum_age : ∀ T : ℕ, ∑ t ∈ Finset.range T, a t ≤
      c₀ * ((T : ℝ) * (θ + MW) + V 1 + C₀ + C₁ * a T) + (T : ℝ) * c₁ := fun T ↦ by
    have hpt : ∀ k : ℕ+, (k : ℝ) ≤ c₀ * (cost k + W * boolInd (π k)) + (c₀ * MW + c₁) := fun k ↦ by
      have := hage_eff k; dsimp only [cost_eff] at this; linarith
    have hiter_le : ∀ t : ℕ, a t ≤
        c₀ * (P^[t] (fun y ↦ cost y + W * boolInd (π y))) 1 + (c₀ * MW + c₁) := fun t ↦ by
      have hlin : (P^[t] (fun y ↦ c₀ * (cost y + W * boolInd (π y)) + (c₀ * MW + c₁))) 1 =
          c₀ * (P^[t] (fun y ↦ cost y + W * boolInd (π y))) 1 + (c₀ * MW + c₁) := by
        change (P^[t] (c₀ • (fun y ↦ cost y + W * boolInd (π y)) +
          fun _ ↦ c₀ * MW + c₁)) 1 = _
        rw [← FunLike.coe_pow_eq_iterate, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, FunLike.coe_pow_eq_iterate, hP.iterate_map_const (c₀ * MW + c₁) t]
      exact (hP.iterate_mono t hpt 1).trans_eq hlin
    calc
      ∑ t ∈ Finset.range T, a t
          ≤ ∑ t ∈ Finset.range T,
              (c₀ * (P^[t] (fun y ↦ cost y + W * boolInd (π y))) 1 + (c₀ * MW + c₁)) :=
        Finset.sum_le_sum fun t _ ↦ hiter_le t
      _ = c₀ * (∑ t ∈ Finset.range T, (P^[t] (fun y ↦ cost y + W * boolInd (π y))) 1) +
            (T : ℝ) * (c₀ * MW + c₁) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
      _ = c₀ * ((T : ℝ) * θ + V 1 - (P^[T] V) 1) + (T : ℝ) * (c₀ * MW + c₁) := by rw [htele T]
      _ ≤ c₀ * ((T : ℝ) * (θ + MW) + V 1 + C₀ + C₁ * a T) + (T : ℝ) * c₁ := by
          have hPV := (abs_le.mp (iterate_policyTransitionOp_abs_le (π := π) hρ₀ hρ₁ hV T 1)).1
          change -(C₁ * a T + C₀) ≤ (P^[T] V) 1 at hPV
          nlinarith [hc₀]
  have ha_div_bdd : ∃ K : ℝ, ∀ᶠ T : ℕ in atTop, a T / (T : ℝ) ≤ K := by
    let K : ℝ :=
      (max (c₀ * (θ + MW) + c₁) 0 +
        |c₀ * (V 1 + C₀) + (M : ℝ) * ((M : ℝ) + 1) / 2|) / ((M : ℝ) - c₀ * C₁)
    refine ⟨K, ?_⟩
    filter_upwards [eventually_ge_atTop (max M 1)] with T hT
    have hMT : M ≤ T := (le_max_left M 1).trans hT
    have hT1 : 1 ≤ T := (le_max_right M 1).trans hT
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul := mul_singleCausalStepExpected_age_le_sum ρ hρ₀ hρ₁ φ 1 hMT
    simp_rw [← ha_eq] at hmul
    have hsum := hsum_age T
    have hcomb : ((M : ℝ) - c₀ * C₁) * a T ≤
        (T : ℝ) * (c₀ * (θ + MW) + c₁) +
          (c₀ * (V 1 + C₀) + (M : ℝ) * ((M : ℝ) + 1) / 2) := by
      linarith
    have h1 : (T : ℝ) * (c₀ * (θ + MW) + c₁) ≤
        (T : ℝ) * max (c₀ * (θ + MW) + c₁) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hTpos.le
    have h2 : c₀ * (V 1 + C₀) + (M : ℝ) * ((M : ℝ) + 1) / 2 ≤
        (T : ℝ) * |c₀ * (V 1 + C₀) + (M : ℝ) * ((M : ℝ) + 1) / 2| := by
      have hTge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
      nlinarith [le_abs_self (c₀ * (V 1 + C₀) + (M : ℝ) * ((M : ℝ) + 1) / 2),
        abs_nonneg (c₀ * (V 1 + C₀) + (M : ℝ) * ((M : ℝ) + 1) / 2)]
    have h3 : ((M : ℝ) - c₀ * C₁) * a T ≤
        (T : ℝ) * (max (c₀ * (θ + MW) + c₁) 0 +
          |c₀ * (V 1 + C₀) + (M : ℝ) * ((M : ℝ) + 1) / 2|) := by linarith
    have hdiv := div_le_div_of_nonneg_right h3 (mul_pos hMc hTpos).le
    have hL : (((M : ℝ) - c₀ * C₁) * a T) / (((M : ℝ) - c₀ * C₁) * (T : ℝ)) = a T / (T : ℝ) := by
      field_simp [hMc.ne', hTpos.ne']
    have hR : ((T : ℝ) * (max (c₀ * (θ + MW) + c₁) 0 +
          |c₀ * (V 1 + C₀) + (M : ℝ) * ((M : ℝ) + 1) / 2|)) /
          (((M : ℝ) - c₀ * C₁) * (T : ℝ)) = K := by
      dsimp only [K]; field_simp [hMc.ne', hTpos.ne']
    linarith
  have hfin_eff : singleCausalLongRunAvg ρ hρ₀ hρ₁ cost_eff 0 φ 1 < ⊤ := by
    obtain ⟨K, hK_ev⟩ := ha_div_bdd
    let L : ℝ := θ + MW + |V 1 + C₀| + C₁ * max K 0
    have hL_ev : ∀ᶠ T : ℕ in atTop,
        singleCausalFiniteAvg ρ hρ₀ hρ₁ cost_eff 0 φ 1 T ≤ L := by
      filter_upwards [hK_ev, eventually_ge_atTop 1] with T hKT hT1
      have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsum_eff : ∑ t ∈ Finset.range T,
            singleCausalStepExpected ρ hρ₀ hρ₁ (fun j d ↦ cost_eff j + 0 * boolInd d) φ 1 t =
          (T : ℝ) * (θ + MW) + V 1 - (P^[T] V) 1 := by
        have hstep : ∀ t : ℕ,
            singleCausalStepExpected ρ hρ₀ hρ₁ (fun j d ↦ cost_eff j + 0 * boolInd d) φ 1 t =
              (P^[t] (fun y ↦ cost y + W * boolInd (π y))) 1 + MW := fun t ↦ by
          have h1 := singleCausalStepExpected_stationary ρ hρ₀ hρ₁ cost_eff π 1 t
          have hlin : (P^[t] cost_eff) 1 =
              (P^[t] (fun y ↦ cost y + W * boolInd (π y))) 1 + MW := by
            change (P^[t] ((fun y ↦ cost y + W * boolInd (π y)) + fun _ ↦ MW)) 1 = _
            rw [← FunLike.coe_pow_eq_iterate, map_add, Pi.add_apply, FunLike.coe_pow_eq_iterate,
              hP.iterate_map_const MW t]
          simpa only [zero_mul, add_zero, φ] using h1.trans hlin
        simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          htele T]
        ring
      change (∑ t ∈ Finset.range T,
        singleCausalStepExpected ρ hρ₀ hρ₁ (fun j d ↦ cost_eff j + 0 * boolInd d) φ 1 t) /
          (T : ℝ) ≤ L
      rw [hsum_eff]
      have hPV := (abs_le.mp (iterate_policyTransitionOp_abs_le (π := π) hρ₀ hρ₁ hV T 1)).1
      change -(C₁ * a T + C₀) ≤ (P^[T] V) 1 at hPV
      have h1 : ((T : ℝ) * (θ + MW) + V 1 - (P^[T] V) 1) / (T : ℝ) ≤
          (θ + MW) + (V 1 + C₀) / (T : ℝ) + C₁ * (a T / (T : ℝ)) := by
        have hnum : (T : ℝ) * (θ + MW) + V 1 - (P^[T] V) 1 ≤
            (T : ℝ) * (θ + MW) + (V 1 + C₀) + C₁ * a T := by linarith
        have hdiv := div_le_div_of_nonneg_right hnum hTpos.le
        have hEq : ((T : ℝ) * (θ + MW) + (V 1 + C₀) + C₁ * a T) / (T : ℝ) =
            (θ + MW) + (V 1 + C₀) / (T : ℝ) + C₁ * (a T / (T : ℝ)) := by
          field_simp [hTpos.ne']
        linarith
      have hTge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
      have hdiv_le : (V 1 + C₀) / (T : ℝ) ≤ |V 1 + C₀| :=
        (div_le_self (abs_nonneg _) hTge1).trans' (div_le_div_of_nonneg_right
          (le_abs_self _) hTpos.le)
      have hmul_le : C₁ * (a T / (T : ℝ)) ≤ C₁ * max K 0 :=
        mul_le_mul_of_nonneg_left (hKT.trans (le_max_left K 0)) hC1_nn
      dsimp only [L]; linarith
    have hlim_le : singleCausalLongRunAvg ρ hρ₀ hρ₁ cost_eff 0 φ 1 ≤ (L : EReal) := by
      change limsup (fun T : ℕ ↦
        (singleCausalFiniteAvg ρ hρ₀ hρ₁ cost_eff 0 φ 1 T : EReal)) atTop ≤ (L : EReal)
      refine (limsup_le_limsup (v := fun _ : ℕ ↦ (L : EReal)) ?_).trans_eq (limsup_const _)
      exact hL_ev.mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h
    exact hlim_le.trans_lt (EReal.coe_lt_top L)
  have hage_tendsto := tendsto_div_of_limsup_age_finite ρ hρ₀ hρ₁ le_rfl hc₀ hage_eff φ 1 hfin_eff
  have hage_P : Tendsto (fun T : ℕ ↦ a T / (T : ℝ)) atTop (𝓝 0) :=
    hage_tendsto.congr fun T ↦ by rw [ha_eq]
  have hfin_lim := tendsto_singleCausalFiniteAvg_of_satisfiesPolicyPoisson_linear ρ hρ₀ hρ₁ hPoiss
    hV 1 hage_P
  let C₁'' : ℝ := max C₁' 0
  have hC1''_nn : 0 ≤ C₁'' := le_max_right C₁' 0
  have hACOE_lim : Tendsto (fun T : ℕ ↦
      θ' + (V' 1 - C₀') / (T : ℝ) - C₁'' * (a T / (T : ℝ))) atTop (𝓝 θ') := by
    have hconst : Tendsto (fun T : ℕ ↦ (V' 1 - C₀') / (T : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [add_zero, sub_zero, mul_zero] using
      (tendsto_const_nhds.add hconst).sub (hage_P.const_mul C₁'')
  refine le_of_tendsto_of_tendsto hACOE_lim hfin_lim ?_
  filter_upwards [eventually_ge_atTop 1] with T hT1
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum := singleCausal_sum_ge_of_satisfiesACOE ρ hρ₀ hρ₁ hACOE φ 1 T
  have hV'T : singleCausalStepExpected ρ hρ₀ hρ₁ (fun j _ ↦ V' j) φ 1 T ≤
      C₁'' * a T + C₀' := by
    rw [singleCausalStepExpected_stationary]
    have hV'2 : ∀ k : ℕ+, |V' k| ≤ C₁'' * (k : ℝ) + C₀' := fun k ↦
      (hV' k).trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Nat.cast_nonneg _)) le_rfl)
    exact (le_abs_self _).trans (iterate_policyTransitionOp_abs_le hρ₀ hρ₁ hV'2 T 1)
  change θ' + (V' 1 - C₀') / (T : ℝ) - C₁'' * (a T / (T : ℝ)) ≤
    (∑ t ∈ Finset.range T,
      singleCausalStepExpected ρ hρ₀ hρ₁ (fun j d ↦ cost j + W * boolInd d) φ 1 t) / (T : ℝ)
  rw [le_div_iff₀ hTpos]
  have hmul : (θ' + (V' 1 - C₀') / (T : ℝ) - C₁'' * (a T / (T : ℝ))) * (T : ℝ) =
      (T : ℝ) * θ' + V' 1 - (C₁'' * a T + C₀') := by
    field_simp [hTpos.ne']; ring
  linarith

/-- Scalar gain uniqueness `θ₁ = θ₂` across any two linearly-bounded `IsCanonicalPolicy`
solutions when `cost` is linearly coercive (`∀ j, j ≤ c₀ * cost j + c₁`, `0 < c₀`). -/
theorem gain_eq_of_isCanonicalPolicy_coercive {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {cost : ℕ+ → ℝ} {W c₀ c₁ : ℝ} (hc₀ : 0 < c₀)
    (hage : ∀ j : ℕ+, (j : ℝ) ≤ c₀ * cost j + c₁)
    {θ₁ C₁ C₀ : ℝ} {V₁ : ℕ+ → ℝ} {π₁ : ℕ+ → Bool}
    (hCan₁ : IsCanonicalPolicy (fun k _ ↦ -cost k) (fun _ d ↦ boolInd d)
      (slotExpectationOp ρ) W (-θ₁) (fun k ↦ -V₁ k) π₁)
    (hV₁ : ∀ k : ℕ+, |V₁ k| ≤ C₁ * (k : ℝ) + C₀)
    {θ₂ C₁' C₀' : ℝ} {V₂ : ℕ+ → ℝ} {π₂ : ℕ+ → Bool}
    (hCan₂ : IsCanonicalPolicy (fun k _ ↦ -cost k) (fun _ d ↦ boolInd d)
      (slotExpectationOp ρ) W (-θ₂) (fun k ↦ -V₂ k) π₂)
    (hV₂ : ∀ k : ℕ+, |V₂ k| ≤ C₁' * (k : ℝ) + C₀') :
    θ₁ = θ₂ :=
  le_antisymm
    (gain_le_of_satisfiesACOE_of_policyPoisson_coercive hρ₀ hρ₁ hc₀ hage hCan₂.2 hV₂ hCan₁.1 hV₁)
    (gain_le_of_satisfiesACOE_of_policyPoisson_coercive hρ₀ hρ₁ hc₀ hage hCan₁.2 hV₁ hCan₂.1 hV₂)

/-- Impossibility of passive optimality (`π j = false`) in any bounded or linearly-growing
canonical solution at `θ = thresholdGain cost ρ W n` when `n ≤ j` and
`W < thresholdIntersection cost ρ j`. -/
theorem not_isCanonicalPolicy_false_of_lt_thresholdIntersection {cost : ℕ+ → ℝ}
    (hcost : StrictMono cost) {ρ A B : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hbdd : ∀ m : ℕ+, |cost m| ≤ A * (m : ℝ) + B) {W : ℝ} {n j : ℕ+} (hnj : n ≤ j)
    (hWj : W < thresholdIntersection cost ρ j)
    (hnW : n = 1 ∨ ∃ m : ℕ+, n = m + 1 ∧ thresholdIntersection cost ρ m ≤ W)
    (hWn : W ≤ thresholdIntersection cost ρ n)
    {θ : ℝ} {V : ℕ+ → ℝ} {π : ℕ+ → Bool}
    (hCan : IsCanonicalPolicy (fun k _ ↦ -cost k) (fun _ d ↦ boolInd d) (slotExpectationOp ρ) W
      (-θ) (fun k ↦ -V k) π)
    (hθ : θ = thresholdGain cost ρ W n) (hπj : π j = false)
    (hGrowth : (∃ B_V : ℝ, ∀ k : ℕ+, |V k| ≤ B_V) ∨
      ((∀ k : ℕ+, (k : ℝ) ≤ cost k) ∧ ∃ C₁ C₀ : ℝ, ∀ k : ℕ+, |V k| ≤ C₁ * (k : ℝ) + C₀)) :
    False := by
  subst hθ
  let V' : ℕ+ → ℝ := fun k ↦ V k - V 1
  have hV'1 : V' 1 = 0 := sub_self _
  rw [isCanonicalPolicy_neg_iff] at hCan
  have hACOE' : ∀ k : ℕ+, thresholdGain cost ρ W n + V' k =
      min (cost k + V' (k + 1)) (cost k + W + (1 - ρ) * V' (k + 1)) := fun k ↦ by
    have hk := hCan.1 k
    simp only [slotExpectationOp_apply, Bool.false_eq_true, ↓reduceIte] at hk
    have hmin_sub : min (cost k + V (k + 1))
          (cost k + W + (ρ * V 1 + (1 - ρ) * V (k + 1))) - V 1 =
        min (cost k + V' (k + 1)) (cost k + W + (1 - ρ) * V' (k + 1)) := by
      rw [← min_sub_sub_right]
      congr 1 <;> dsimp only [V'] <;> ring
    have h1 : thresholdGain cost ρ W n + V' k = thresholdGain cost ρ W n + V k - V 1 := by
      dsimp only [V']; ring
    rw [h1, hk, hmin_sub]
  have hpassive_j : ρ * V' (j + 1) ≤ W := by
    have hj_p := hCan.2 j
    have hj_a := hCan.1 j
    rw [hπj, boolInd_false, mul_zero, add_zero, slotExpectationOp_apply] at hj_p
    simp only [Bool.false_eq_true, ↓reduceIte, slotExpectationOp_apply] at hj_p hj_a
    have hle : cost j + V (j + 1) ≤ cost j + W + (ρ * V 1 + (1 - ρ) * V (j + 1)) := by
      rw [← hj_p, hj_a]; exact min_le_right _ _
    dsimp only [V']
    linarith
  have hθ_lt : thresholdGain cost ρ W n < ρ * thresholdTailSum cost ρ (j + 1) := by
    rcases eq_or_lt_of_le hnj with rfl | hlt
    · have h1 : thresholdGain cost ρ W n <
          thresholdGain cost ρ (thresholdIntersection cost ρ n) n := by
        rw [thresholdGain_apply, thresholdGain_apply]
        have := mul_lt_mul_of_pos_left hWj (thresholdActiveAvg_pos hρ₀.le n)
        linarith
      exact h1.trans_eq (thresholdGain_eq_at_intersection_left hρ₀ hρ₁ hbdd n)
    · have h1 : thresholdGain cost ρ W n ≤
          thresholdGain cost ρ (thresholdIntersection cost ρ n) n := by
        rw [thresholdGain_apply, thresholdGain_apply]
        have := mul_le_mul_of_nonneg_left hWn (thresholdActiveAvg_pos hρ₀.le n).le
        linarith
      have h2 := h1.trans_eq (thresholdGain_eq_at_intersection_left hρ₀ hρ₁ hbdd n)
      have hT : thresholdTailSum cost ρ (n + 1) < thresholdTailSum cost ρ (j + 1) := by
        refine strictMono_thresholdTailSum hcost hρ₀ hρ₁ hbdd ?_
        change (n : ℕ) + 1 < (j : ℕ) + 1
        have : (n : ℕ) < (j : ℕ) := hlt
        omega
      linarith [mul_lt_mul_of_pos_left hT hρ₀]
  rcases lt_or_eq_of_le hρ₁ with hρ_lt | rfl
  · have hCanStar : IsCanonicalPolicy (fun k _ ↦ -cost k) (fun _ d ↦ boolInd d)
        (slotExpectationOp ρ) W (-thresholdGain cost ρ W n)
        (fun k ↦ -thresholdRelVal cost ρ W n k) (thresholdPolicy n) := by
      rcases hnW with rfl | ⟨m, rfl, hmW⟩
      · exact isCanonicalPolicy_thresholdPolicy_one hcost hρ₀ hρ₁ hbdd hWn
      · exact isCanonicalPolicy_thresholdPolicy_succ hcost hρ₀ hρ₁ hbdd hmW hWn
    have hACOE_star : ∀ k : ℕ+, thresholdGain cost ρ W n + thresholdRelVal cost ρ W n k =
        min (cost k + thresholdRelVal cost ρ W n (k + 1))
          (cost k + W + (1 - ρ) * thresholdRelVal cost ρ W n (k + 1)) := fun k ↦ by
      have hk := (isCanonicalPolicy_neg_iff _ _ _ _ _ _).mp hCanStar |>.1 k
      simp only [slotExpectationOp_apply, Bool.false_eq_true, ↓reduceIte,
        thresholdRelVal_one, mul_zero, zero_add] at hk
      exact hk
    have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt
    have hg_inj : ∀ c u v : ℝ,
        min (c + u) (c + W + (1 - ρ) * u) = min (c + v) (c + W + (1 - ρ) * v) → u = v := by
      intro c u v huv
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · have := min_lt_min (by linarith : c + u < c + v)
          (by nlinarith : c + W + (1 - ρ) * u < c + W + (1 - ρ) * v)
        linarith
      · rfl
      · have := min_lt_min (by linarith : c + v < c + u)
          (by nlinarith : c + W + (1 - ρ) * v < c + W + (1 - ρ) * u)
        linarith
    have hnat : ∀ t : ℕ, V' ⟨t + 1, Nat.succ_pos t⟩ =
        thresholdRelVal cost ρ W n ⟨t + 1, Nat.succ_pos t⟩ := fun t ↦ by
      induction t with
      | zero =>
        change V' 1 = thresholdRelVal cost ρ W n 1
        rw [hV'1, thresholdRelVal_one]
      | succ t ih =>
        let pk : ℕ+ := ⟨t + 1, Nat.succ_pos t⟩
        have hsucc : (⟨t + 2, Nat.succ_pos (t + 1)⟩ : ℕ+) = pk + (1 : ℕ+) := Subtype.ext rfl
        rw [hsucc]
        refine hg_inj (cost pk) (V' (pk + 1)) (thresholdRelVal cost ρ W n (pk + 1)) ?_
        rw [← hACOE' pk, ← hACOE_star pk, ih]
    have hj_eq : V' (j + 1) = thresholdRelVal cost ρ W n (j + 1) := by
      have hp : j + 1 = ⟨((j + 1 : ℕ+) : ℕ) - 1 + 1, Nat.succ_pos _⟩ :=
        Subtype.ext (by change (j : ℕ) + 1 = (j : ℕ) + 1 - 1 + 1; omega)
      rw [hp]
      exact hnat (((j + 1 : ℕ+) : ℕ) - 1)
    have hVstar : thresholdRelVal cost ρ W n (j + 1) =
        (W - thresholdGain cost ρ W n) / ρ + thresholdTailSum cost ρ (j + 1) :=
      thresholdRelVal_of_ge hρ₀ hρ₁ hbdd W (hnj.trans (by change (j : ℕ) ≤ (j : ℕ) + 1; omega))
    have hmul : ρ * V' (j + 1) =
        W - thresholdGain cost ρ W n + ρ * thresholdTailSum cost ρ (j + 1) := by
      rw [hj_eq, hVstar]; field_simp [hρ₀.ne']
    linarith
  · have hT1 : thresholdTailSum cost 1 (j + 1) = cost (j + 1) := by
      rw [thresholdTailSum_apply, tsum_eq_single 0]
      · set j1 : ℕ+ := j + 1
        have hj0 : (⟨(j1 : ℕ) + 0, Nat.add_pos_left j1.pos 0⟩ : ℕ+) = j1 :=
          Subtype.ext (add_zero _)
        rw [hj0]; simp
      · intro k hk; simp [hk]
    rw [hT1, one_mul] at hθ_lt
    rw [one_mul] at hpassive_j
    let pt : ℕ → ℕ+ := fun t ↦ ⟨(j : ℕ) + 1 + t, by omega⟩
    have hpt0 : pt 0 = j + 1 := Subtype.ext (by change (j : ℕ) + 1 + 0 = (j : ℕ) + 1; omega)
    have hpt_succ : ∀ t : ℕ, pt (t + 1) = pt t + 1 := fun t ↦ Subtype.ext (by
      change (j : ℕ) + 1 + (t + 1) = (j : ℕ) + 1 + t + 1; omega)
    have hdecay : ∀ t : ℕ, V' (pt t) ≤ W ∧
        V' (pt t) = V' (j + 1) -
          ∑ s ∈ Finset.range t, (cost (pt s) - thresholdGain cost 1 W n) := fun t ↦ by
      induction t with
      | zero => simp [hpt0, hpassive_j]
      | succ t ih =>
        have hk_ge : j + 1 ≤ pt t := by
          change (j : ℕ) + 1 ≤ (j : ℕ) + 1 + t; omega
        have hcost_gt : thresholdGain cost 1 W n < cost (pt t) :=
          hθ_lt.trans_le (hcost.monotone hk_ge)
        have ha_eq := hACOE' (pt t)
        simp only [sub_self, zero_mul, add_zero] at ha_eq
        rw [← hpt_succ t] at ha_eq
        have hmin : cost (pt t) + min (V' (pt (t + 1))) W =
            min (cost (pt t) + V' (pt (t + 1))) (cost (pt t) + W) := by
          simp only [add_min]
        have hmin_lt : min (V' (pt (t + 1))) W < W := by
          have := ih.1
          linarith [hmin, ha_eq, hcost_gt]
        have hV_lt : V' (pt (t + 1)) < W := by
          by_contra hnot
          push Not at hnot
          rw [min_eq_right hnot] at hmin_lt
          exact lt_irrefl W hmin_lt
        have hV_eq : V' (pt (t + 1)) = V' (pt t) - (cost (pt t) - thresholdGain cost 1 W n) := by
          rw [← hmin, min_eq_left hV_lt.le] at ha_eq
          linarith
        refine ⟨hV_lt.le, ?_⟩
        rw [hV_eq, ih.2, Finset.sum_range_succ]
        ring
    rcases hGrowth with ⟨B_V, hBV⟩ | ⟨hcoerc, C₁, C₀, hVlin⟩
    · let B' : ℝ := B_V + |V 1|
      let δ : ℝ := cost (j + 1) - thresholdGain cost 1 W n
      have hδ : 0 < δ := sub_pos.mpr hθ_lt
      obtain ⟨t, ht⟩ := exists_nat_gt ((V' (j + 1) + B') / δ)
      have hsum_ge : (t : ℝ) * δ ≤
          ∑ s ∈ Finset.range t, (cost (pt s) - thresholdGain cost 1 W n) := by
        calc
          (t : ℝ) * δ = ∑ _s ∈ Finset.range t, δ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ s ∈ Finset.range t, (cost (pt s) - thresholdGain cost 1 W n) := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            have hle : j + 1 ≤ pt s := by change (j : ℕ) + 1 ≤ (j : ℕ) + 1 + s; omega
            linarith [hcost.monotone hle]
      have hV_lo : -B' ≤ V' (pt t) := by
        have h1 : |V' (pt t)| ≤ B' := (abs_sub _ _).trans (add_le_add (hBV _) le_rfl)
        exact (abs_le.mp h1).1
      have hmul := (div_lt_iff₀ hδ).mp ht
      linarith [(hdecay t).2]
    · let C₁' : ℝ := max C₁ 0
      let C₀' : ℝ := max C₀ 0 + |V 1|
      let θ₀ := thresholdGain cost 1 W n
      obtain ⟨M, hM⟩ := exists_nat_gt
        (max (θ₀ + 2 * C₁' + 1) (V' (j + 1) + C₁' * ((j : ℝ) + 1) + C₀' + 1))
      have hM1 : θ₀ + 2 * C₁' + 1 < (M : ℝ) := (le_max_left _ _).trans_lt hM
      have hM2 : V' (j + 1) + C₁' * ((j : ℝ) + 1) + C₀' + 1 < (M : ℝ) :=
        (le_max_right _ _).trans_lt hM
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hsum_pos : ∀ s : ℕ, 0 ≤ cost (pt s) - θ₀ := fun s ↦ by
        have hle : j + 1 ≤ pt s := by change (j : ℕ) + 1 ≤ (j : ℕ) + 1 + s; omega
        linarith [hcost.monotone hle]
      have hsum_ge : (M : ℝ) * ((M : ℝ) - θ₀) ≤
          ∑ s ∈ Finset.range (2 * M), (cost (pt s) - θ₀) := by
        have hIco : Finset.Ico M (2 * M) ⊆ Finset.range (2 * M) := fun s hs ↦
          Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2
        have hsub : ∑ s ∈ Finset.Ico M (2 * M), ((M : ℝ) - θ₀) ≤
            ∑ s ∈ Finset.Ico M (2 * M), (cost (pt s) - θ₀) := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          rw [Finset.mem_Ico] at hs
          have hc := hcoerc (pt s)
          have hpt_ge : (M : ℝ) ≤ (pt s : ℝ) := by
            have : M ≤ (pt s : ℕ) := by change M ≤ (j : ℕ) + 1 + s; omega
            exact Nat.cast_le.mpr this
          linarith
        have hcard : (Finset.Ico M (2 * M)).card = M := by rw [Nat.card_Ico]; omega
        have hconst : ∑ _s ∈ Finset.Ico M (2 * M), ((M : ℝ) - θ₀) =
            (M : ℝ) * ((M : ℝ) - θ₀) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
        exact hconst ▸ hsub.trans
          (Finset.sum_le_sum_of_subset_of_nonneg hIco fun s _ _ ↦ hsum_pos s)
      have hV_lo : -(C₁' * ((j : ℝ) + 1 + 2 * (M : ℝ)) + C₀') ≤ V' (pt (2 * M)) := by
        have h1 : |V' (pt (2 * M))| ≤ C₁' * (pt (2 * M) : ℝ) + C₀' := by
          have h2 := hVlin (pt (2 * M))
          have hC1 : C₁ * (pt (2 * M) : ℝ) ≤ C₁' * (pt (2 * M) : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (Nat.cast_nonneg _)
          have hC0 : C₀ ≤ max C₀ 0 := le_max_left C₀ 0
          exact (abs_sub _ _).trans (by dsimp only [C₀']; linarith)
        have hpt_cast : (pt (2 * M) : ℝ) = (j : ℝ) + 1 + 2 * (M : ℝ) := by
          have : (pt (2 * M) : ℕ) = (j : ℕ) + 1 + 2 * M := rfl
          rw [this]; push_cast; ring
        rw [hpt_cast] at h1
        exact (abs_le.mp h1).1
      have hdec := (hdecay (2 * M)).2
      have hquad : (M : ℝ) * ((M : ℝ) - (θ₀ + 2 * C₁')) ≤
          V' (j + 1) + C₁' * ((j : ℝ) + 1) + C₀' := by
        dsimp only [θ₀] at hsum_ge hdec ⊢; linarith
      have h1 : 1 ≤ (M : ℝ) - (θ₀ + 2 * C₁') := by linarith
      nlinarith

/-- Characterization of `IsLeast` and `whittleIndex` when membership in `D W` is `w ≤ W`. -/
theorem isLeast_whittleIndex_of_mem_iff {D : ℝ → Set ℕ+} {j : ℕ+} {w : ℝ}
    (hmem : ∀ W : ℝ, j ∈ D W ↔ w ≤ W) :
    IsLeast {W : ℝ | j ∈ D W} w ∧ whittleIndex D j = w := by
  have hleast : IsLeast {W : ℝ | j ∈ D W} w :=
    ⟨(hmem w).mpr le_rfl, fun W hW ↦ (hmem W).mp hW⟩
  exact ⟨hleast, (whittleIndex_apply D j).trans hleast.csInf_eq⟩

/-- Indexability from threshold characterization `j ∈ D W ↔ w j ≤ W`. -/
theorem isIndexable_of_mem_iff {D : ℝ → Set ℕ+} {w : ℕ+ → ℝ}
    (hmem : ∀ (j : ℕ+) (W : ℝ), j ∈ D W ↔ w j ≤ W) :
    IsIndexable D := by
  intro W' W hW'W j hj
  rw [hmem] at hj ⊢
  exact hj.trans hW'W.le

end IndexabilityAndWhittle

end Papers.arxiv_2102_03245

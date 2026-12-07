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
public import Papers.arxiv_2102_03245.ThresholdOptimality

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Age of Information Threshold Average Cost, Optimal Policy, and Whittle Index

Closed-form threshold average cost, causal optimality of increasing threshold policies,
indexability, and exact Whittle index characterization for the Age of Information (`aoiCost`)
metric in Saad Kriouile and Mohamad Assaad, *Minimizing the Age of Incorrect Information for
Real-time Tracking of Markov Remote Sources* (`arXiv:2102.03245v1`), proved completely under
standard Lean axioms:

* Discounted tail sum `thresholdTailSum_aoiCost`, closed-form steady-state average cost
  `aoiAvgCost` (`thresholdSteadyAvgCost_aoiCost`), exact paper fraction `aoiAvgCost_eq_paper`,
  strict monotonicity `strictMono_aoiAvgCost`, and causal long-run evaluation
  `singleCausalLongRunAvg_aoiCost_thresholdPolicy`.
* Closed-form Whittle index expression `aoiWhittleExpr`, threshold-intersection identity
  `thresholdIntersection_aoiCost`, strict monotonicity `strictMono_aoiWhittleExpr`, divergence
  `tendsto_aoiWhittleExpr_atTop`, and bracketing `exists_threshold_bracket_aoiWhittleExpr`.
* Explicit AoI average-cost Bellman equation `satisfiesACOE_aoiCost_iff`, value-iteration strict
  monotonicity `strictMono_valueIter_aoiCost_succ`, and existence of a causally optimal increasing
  threshold policy `exists_optimal_increasingThreshold_aoi` for every `W ≥ 0`.
* Exact passive-optimal state set characterization `mem_passiveOptimalSetLinear_aoiCost_iff`,
  indexability `isIndexable_aoiCost`, least-subsidy characterization `isLeast_aoiWhittleExpr`,
  and closed-form Whittle index `whittleIndex_aoiCost`.

## Source correspondence

* `age_belief.tex` (`arXiv:2102.03245v1`):
  * Sec. IV-B (`\label{eq:bellman_general}`, AoI specialization): `satisfiesACOE_aoiCost_iff`,
    `strictMono_valueIter_aoiCost_succ`, `exists_optimal_increasingThreshold_aoi`.
  * Sec. IV-C (Eq. `\ref{costgamma}`): `thresholdTailSum_aoiCost`, `aoiAvgCost`,
    `aoiAvgCost_eq_paper`, `thresholdSteadyAvgCost_aoiCost`,
    `singleCausalLongRunAvg_aoiCost_thresholdPolicy`.
  * Sec. IV-C (`\label{def:Whitt_index}`, `\label{theo:Whittle_index_expressions}`):
    `aoiWhittleExpr`, `thresholdIntersection_aoiCost`, `strictMono_aoiWhittleExpr`,
    `mem_passiveOptimalSetLinear_aoiCost_iff`, `isIndexable_aoiCost`, `isLeast_aoiWhittleExpr`,
    `whittleIndex_aoiCost`.
-/

public section

open Filter Finset ProbabilityTheory Topology
open scoped BigOperators

namespace Papers.arxiv_2102_03245

/-! ### 1. AoI Tail Sum, Closed-Form Steady-State Cost, and Causal Long-Run Average -/

section AoIAverageCost

private lemma aoiCost_abs_le (m : ℕ+) : |aoiCost m| ≤ 1 * (m : ℝ) + 0 := by
  rw [aoiCost_apply, abs_of_nonneg (Nat.cast_nonneg _), one_mul, add_zero]

private lemma age_le_aoiCost (j : ℕ+) : (j : ℝ) ≤ 1 * aoiCost j + 0 := by
  rw [aoiCost_apply, one_mul, add_zero]

private lemma sum_range_aoiCost (m : ℕ) :
    ∑ k ∈ Finset.range m, aoiCost ⟨k + 1, Nat.succ_pos k⟩ = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, aoiCost_apply (⟨m + 1, Nat.succ_pos m⟩ : ℕ+)]
    change (m : ℝ) * ((m : ℝ) + 1) / 2 + ((m + 1 : ℕ) : ℝ) =
      ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) / 2
    push_cast
    ring

/-- Closed-form discounted tail sum $\sum_{k=0}^\infty (1 - \rho)^k (j + k) = j / \rho +
(1 - \rho) / \rho^2$ for the Age of Information cost when $0 < \rho \le 1$. -/
theorem thresholdTailSum_aoiCost {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (j : ℕ+) :
    thresholdTailSum aoiCost ρ j = (j : ℝ) / ρ + (1 - ρ) / ρ ^ 2 := by
  rw [thresholdTailSum_apply]
  have hterm : ∀ k : ℕ,
      (1 - ρ) ^ k * aoiCost ⟨(j : ℕ) + k, Nat.add_pos_left j.pos k⟩ =
        (j : ℝ) * (1 - ρ) ^ k + (k : ℝ) * (1 - ρ) ^ k := fun k ↦ by
    rw [aoiCost_apply (⟨(j : ℕ) + k, Nat.add_pos_left j.pos k⟩ : ℕ+)]
    change (1 - ρ) ^ k * (((j : ℕ) + k : ℕ) : ℝ) = _
    push_cast
    ring
  simp_rw [hterm]
  rw [Summable.tsum_add ((summable_geom_one_sub hρ₀ hρ₁).mul_left (j : ℝ))
      (summable_nat_mul_geom hρ₀ hρ₁),
    tsum_mul_left, tsum_geom_zero hρ₀ hρ₁, tsum_nat_mul_geom hρ₀ hρ₁, mul_one_div]

/-- Closed-form steady-state average Age of Information $\overline{a^n}$ under increasing
threshold policy $n$. -/
noncomputable def aoiAvgCost (ρ : ℝ) (n : ℕ+) : ℝ :=
  (((n : ℝ) - 1) ^ 2 * ρ ^ 2 + ((n : ℝ) - 1) * ρ ^ 2 + 2 * ρ * ((n : ℝ) - 1) + 2) /
    (2 * ρ * (((n : ℝ) - 1) * ρ + 1))

/-- Unapplied definitional formula for `aoiAvgCost ρ`. -/
lemma aoiAvgCost_def (ρ : ℝ) :
    aoiAvgCost ρ = fun n : ℕ+ ↦
      (((n : ℝ) - 1) ^ 2 * ρ ^ 2 + ((n : ℝ) - 1) * ρ ^ 2 + 2 * ρ * ((n : ℝ) - 1) + 2) /
        (2 * ρ * (((n : ℝ) - 1) * ρ + 1)) := by rfl

/-- Pointwise evaluation formula for `aoiAvgCost`. -/
@[simp, grind =]
lemma aoiAvgCost_apply (ρ : ℝ) (n : ℕ+) :
    aoiAvgCost ρ n =
      (((n : ℝ) - 1) ^ 2 * ρ ^ 2 + ((n : ℝ) - 1) * ρ ^ 2 + 2 * ρ * ((n : ℝ) - 1) + 2) /
        (2 * ρ * (((n : ℝ) - 1) * ρ + 1)) := by rfl

/-- Exact two-fraction decomposition of `aoiAvgCost ρ n` matching the displayed average-cost
formula for Age of Information. -/
theorem aoiAvgCost_eq_paper (ρ : ℝ) (n : ℕ+) :
    aoiAvgCost ρ n =
      ((((n : ℝ) - 1) ^ 2 + ((n : ℝ) - 1)) * ρ ^ 2 + 2 * ρ * ((n : ℝ) - 1)) /
        (2 * ρ * (((n : ℝ) - 1) * ρ + 1)) +
      2 / (2 * ρ * (((n : ℝ) - 1) * ρ + 1)) := by
  rw [aoiAvgCost_apply, ← add_div]
  congr 1
  ring

/-- At threshold $n = 1$, `aoiAvgCost ρ 1` simplifies to $1 / \rho$ whenever $\rho \ne 0$. -/
theorem aoiAvgCost_one {ρ : ℝ} (hρ : ρ ≠ 0) : aoiAvgCost ρ 1 = 1 / ρ := by
  rw [aoiAvgCost_apply]
  simp only [PNat.val_ofNat, Nat.cast_one, sub_self, mul_zero, zero_mul, zero_add]
  field_simp [hρ]
  ring

/-- Strict positivity of `aoiAvgCost ρ n` for $0 < \rho$. -/
theorem aoiAvgCost_pos {ρ : ℝ} (hρ₀ : 0 < ρ) (n : ℕ+) : 0 < aoiAvgCost ρ n := by
  have hn : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast n.pos)
  rw [aoiAvgCost_apply]
  exact div_pos (by positivity) (by positivity)

/-- The stationary expected Age of Information `thresholdSteadyAvgCost aoiCost ρ n` equals the
closed-form expression `aoiAvgCost ρ n` for $0 < \rho \le 1$. -/
theorem thresholdSteadyAvgCost_aoiCost {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (n : ℕ+) :
    thresholdSteadyAvgCost aoiCost ρ n = aoiAvgCost ρ n := by
  rw [thresholdSteadyAvgCost_eq hρ₀ hρ₁ aoiCost_abs_le n, sum_range_aoiCost,
    thresholdTailSum_aoiCost hρ₀ hρ₁ n, aoiAvgCost_apply, thresholdStationaryDenom_def]
  have hcast : (((n : ℕ) - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub n.pos, Nat.cast_one]
  rw [hcast]
  have hden : ((n : ℝ) - 1) * ρ + 1 ≠ 0 := by
    have hpos := thresholdStationaryDenom_pos hρ₀.le n
    rw [thresholdStationaryDenom_def] at hpos
    linarith
  have hden' : (n : ℝ) * ρ + 1 - ρ = ((n : ℝ) - 1) * ρ + 1 := by ring
  rw [hden']
  field_simp [hρ₀.ne', hden]
  ring

/-- The causal long-run average Age of Information under stationary policy `thresholdPolicy n`
equals `(aoiAvgCost ρ n : EReal)` from every initial state `j₀`. -/
theorem singleCausalLongRunAvg_aoiCost_thresholdPolicy {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (n j₀ : ℕ+) :
    singleCausalLongRunAvg ρ hρ₀.le hρ₁ aoiCost 0
      (stationaryCausalPolicy (thresholdPolicy n)) j₀ = (aoiAvgCost ρ n : EReal) := by
  rw [singleCausalLongRunAvg_thresholdPolicy hρ₀ hρ₁ aoiCost_abs_le 0 n j₀, thresholdGain_apply,
    zero_mul, add_zero, thresholdSteadyAvgCost_aoiCost hρ₀ hρ₁ n]

/-- Strict monotonicity of the steady-state average Age of Information `aoiAvgCost ρ` with respect
to the threshold `n` for $0 < \rho \le 1$. -/
theorem strictMono_aoiAvgCost {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    StrictMono (aoiAvgCost ρ) := by
  intro a b hab
  simp_rw [← thresholdSteadyAvgCost_aoiCost hρ₀ hρ₁]
  have hstep : ∀ n : ℕ+,
      thresholdSteadyAvgCost aoiCost ρ n < thresholdSteadyAvgCost aoiCost ρ (n + 1) := fun n ↦ by
    have hint := thresholdIntersection_pos strictMono_aoiCost hρ₀ hρ₁ aoiCost_abs_le n
    rw [thresholdIntersection_apply] at hint
    have hd : 0 < thresholdActiveAvg ρ n - thresholdActiveAvg ρ (n + 1) :=
      sub_pos.mpr (strictAnti_thresholdActiveAvg hρ₀
        (show n < n + 1 by change (n : ℕ) < (n : ℕ) + 1; omega))
    exact sub_pos.mp ((div_pos_iff_of_pos_right hd).mp hint)
  have hnat : StrictMono fun k : ℕ ↦
      thresholdSteadyAvgCost aoiCost ρ ⟨k + 1, Nat.succ_pos k⟩ :=
    strictMono_nat_of_lt_succ fun k ↦ hstep ⟨k + 1, Nat.succ_pos k⟩
  have ha : a = ⟨(a : ℕ) - 1 + 1, Nat.succ_pos _⟩ :=
    Subtype.ext (by change (a : ℕ) = (a : ℕ) - 1 + 1; have := a.pos; omega)
  have hb : b = ⟨(b : ℕ) - 1 + 1, Nat.succ_pos _⟩ :=
    Subtype.ext (by change (b : ℕ) = (b : ℕ) - 1 + 1; have := b.pos; omega)
  rw [ha, hb]
  exact hnat (by have : (a : ℕ) < (b : ℕ) := hab; have := a.pos; omega)

end AoIAverageCost

/-! ### 2. AoI Closed-Form Whittle Index Expression & Strict Monotonicity -/

section AoIWhittleExpr

/-- Closed-form Age of Information Whittle index expression $W(a^n) = n (n - 1) \rho / 2 + n$. -/
noncomputable def aoiWhittleExpr (ρ : ℝ) (n : ℕ+) : ℝ :=
  (n : ℝ) * ((n : ℝ) - 1) * ρ / 2 + (n : ℝ)

/-- Unapplied definitional formula for `aoiWhittleExpr ρ`. -/
lemma aoiWhittleExpr_def (ρ : ℝ) :
    aoiWhittleExpr ρ = fun n : ℕ+ ↦ (n : ℝ) * ((n : ℝ) - 1) * ρ / 2 + (n : ℝ) := by rfl

/-- Pointwise evaluation formula for `aoiWhittleExpr`. -/
@[simp, grind =]
lemma aoiWhittleExpr_apply (ρ : ℝ) (n : ℕ+) :
    aoiWhittleExpr ρ n = (n : ℝ) * ((n : ℝ) - 1) * ρ / 2 + (n : ℝ) := by rfl

/-- At state $n = 1$, `aoiWhittleExpr ρ 1 = 1` for every $\rho \in \mathbb{R}$. -/
theorem aoiWhittleExpr_one (ρ : ℝ) : aoiWhittleExpr ρ 1 = 1 := by
  simp [aoiWhittleExpr_apply]

/-- Consecutive step increment `aoiWhittleExpr ρ (n + 1) - aoiWhittleExpr ρ n = n * ρ + 1`. -/
theorem aoiWhittleExpr_succ_sub (ρ : ℝ) (n : ℕ+) :
    aoiWhittleExpr ρ (n + 1) - aoiWhittleExpr ρ n = (n : ℝ) * ρ + 1 := by
  rw [aoiWhittleExpr_apply, aoiWhittleExpr_apply, PNat.add_coe, PNat.val_ofNat, Nat.cast_add,
    Nat.cast_one]
  ring

/-- Coercive lower bound `(n : ℝ) ≤ aoiWhittleExpr ρ n` whenever $0 \le \rho$. -/
theorem le_aoiWhittleExpr {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (n : ℕ+) :
    (n : ℝ) ≤ aoiWhittleExpr ρ n := by
  have hn : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast n.pos)
  rw [aoiWhittleExpr_apply]
  have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) * ρ / 2 := by positivity
  linarith

/-- Threshold intersection subsidy `thresholdIntersection aoiCost ρ n` equals `aoiWhittleExpr ρ n`
for $0 < \rho \le 1$. -/
theorem thresholdIntersection_aoiCost {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (n : ℕ+) :
    thresholdIntersection aoiCost ρ n = aoiWhittleExpr ρ n := by
  rw [thresholdIntersection_eq hρ₀ hρ₁ aoiCost_abs_le n, thresholdTailSum_aoiCost hρ₀ hρ₁ (n + 1),
    sum_range_aoiCost, aoiWhittleExpr_apply, PNat.add_coe, PNat.val_ofNat, Nat.cast_add,
    Nat.cast_one]
  field_simp [hρ₀.ne']
  ring

/-- Strict monotonicity of `aoiWhittleExpr ρ` on `ℕ+` whenever $0 \le \rho$. -/
theorem strictMono_aoiWhittleExpr {ρ : ℝ} (hρ₀ : 0 ≤ ρ) : StrictMono (aoiWhittleExpr ρ) := by
  have hnat : StrictMono fun k : ℕ ↦ aoiWhittleExpr ρ ⟨k + 1, Nat.succ_pos k⟩ :=
    strictMono_nat_of_lt_succ fun k ↦ by
      let pk : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
      have hsucc : (⟨k + 1 + 1, Nat.succ_pos (k + 1)⟩ : ℕ+) = pk + (1 : ℕ+) := Subtype.ext rfl
      rw [hsucc, ← sub_pos, aoiWhittleExpr_succ_sub]
      positivity
  intro a b hab
  have ha : a = ⟨(a : ℕ) - 1 + 1, Nat.succ_pos _⟩ :=
    Subtype.ext (by change (a : ℕ) = (a : ℕ) - 1 + 1; have := a.pos; omega)
  have hb : b = ⟨(b : ℕ) - 1 + 1, Nat.succ_pos _⟩ :=
    Subtype.ext (by change (b : ℕ) = (b : ℕ) - 1 + 1; have := b.pos; omega)
  rw [ha, hb]
  exact hnat (by have : (a : ℕ) < (b : ℕ) := hab; have := a.pos; omega)

/-- Unbounded divergence `aoiWhittleExpr ρ n → +∞` as `n → ∞` for $0 \le \rho$. -/
theorem tendsto_aoiWhittleExpr_atTop {ρ : ℝ} (hρ₀ : 0 ≤ ρ) :
    Tendsto (aoiWhittleExpr ρ) atTop atTop := by
  refine tendsto_atTop_mono (le_aoiWhittleExpr hρ₀) ?_
  exact PNat.tendsto_comp_val_iff.mpr tendsto_natCast_atTop_atTop

private lemma exists_strict_bracket_aoiWhittleExpr {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (W : ℝ) :
    W < aoiWhittleExpr ρ 1 ∨
      ∃ m : ℕ+, aoiWhittleExpr ρ m ≤ W ∧ W < aoiWhittleExpr ρ (m + 1) := by
  classical
  let f : ℕ → ℝ := fun k ↦ aoiWhittleExpr ρ ⟨k + 1, Nat.succ_pos k⟩
  obtain ⟨K, hK⟩ := exists_nat_gt W
  have hex : ∃ k : ℕ, W < f k := by
    refine ⟨K, hK.trans_le ?_⟩
    have hle := le_aoiWhittleExpr hρ₀ ⟨K + 1, Nat.succ_pos K⟩
    change (((K + 1 : ℕ) : ℝ)) ≤ f K at hle
    push_cast at hle
    linarith
  let k := Nat.find hex
  have hk : W < f k := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · left
    simpa [f, hk0] using hk
  · right
    let k' : ℕ := k - 1
    have hk_eq : k = k' + 1 := (Nat.sub_add_cancel hkpos).symm
    have hmin : ¬ W < f k' := Nat.find_min hex (by omega : k' < k)
    let m : ℕ+ := ⟨k' + 1, Nat.succ_pos k'⟩
    have hm1 : (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) = m + (1 : ℕ+) :=
      Subtype.ext (by change k + 1 = k' + 1 + 1; omega)
    refine ⟨m, not_lt.mp hmin, ?_⟩
    have hfk : f k = aoiWhittleExpr ρ (m + 1) := by
      dsimp only [f]
      rw [hm1]
    rwa [← hfk]

/-- Every real subsidy `W` either lies at or below `aoiWhittleExpr ρ 1` or falls in an interval
`[aoiWhittleExpr ρ m, aoiWhittleExpr ρ (m + 1)]` when $0 \le \rho$. -/
theorem exists_threshold_bracket_aoiWhittleExpr {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (W : ℝ) :
    W ≤ aoiWhittleExpr ρ 1 ∨
      ∃ m : ℕ+, aoiWhittleExpr ρ m ≤ W ∧ W ≤ aoiWhittleExpr ρ (m + 1) := by
  rcases exists_strict_bracket_aoiWhittleExpr hρ₀ W with hlt | ⟨m, hlo, hhi⟩
  · exact Or.inl hlt.le
  · exact Or.inr ⟨m, hlo, hhi.le⟩

end AoIWhittleExpr

/-! ### 3. AoI Bellman Equation and Optimal Increasing Threshold Policy -/

section AoIOptimalThreshold

/-- Explicit minimization average-cost Bellman equation for `aoiCost` at subsidy `W`. -/
theorem satisfiesACOE_aoiCost_iff (ρ W θ : ℝ) (V : ℕ+ → ℝ) :
    SatisfiesACOE (fun j _ ↦ -aoiCost j) (fun _ d ↦ boolInd d) (slotExpectationOp ρ) W (-θ)
        (fun j ↦ -V j) ↔
      ∀ j : ℕ+, θ + V j =
        min ((j : ℝ) + V (j + 1)) ((j : ℝ) + W + (ρ * V 1 + (1 - ρ) * V (j + 1))) := by
  rw [satisfiesACOE_neg_iff]
  refine forall_congr' fun j ↦ ?_
  simp [aoiCost_apply, slotExpectationOp_apply, add_assoc]

/-- Strict monotonicity of positive-step value-iteration iterates
`valueIter aoiCost ρ W θ (t + 1)` when $0 \le \rho \le 1$. -/
theorem strictMono_valueIter_aoiCost_succ {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (W θ : ℝ)
    (t : ℕ) : StrictMono (valueIter aoiCost ρ W θ (t + 1)) :=
  strictMono_valueIter_succ strictMono_aoiCost hρ₀ hρ₁ W θ t

/-- For any $0 < \rho \le 1$ and $W \ge 0$, there exists an increasing threshold policy
`thresholdPolicy n` that is both canonically Bellman-optimal and causally long-run average optimal
among all history-dependent `SingleCausalPolicy` policies from every initial state `j₀`. -/
theorem exists_optimal_increasingThreshold_aoi {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    {W : ℝ} (hW : 0 ≤ W) :
    ∃ n : ℕ+,
      IsIncreasingThresholdPolicy (thresholdPolicy n) ∧
      IsCanonicalPolicy (fun k _ ↦ -aoiCost k) (fun _ d ↦ boolInd d) (slotExpectationOp ρ) W
        (-thresholdGain aoiCost ρ W n) (fun k ↦ -thresholdRelVal aoiCost ρ W n k)
        (thresholdPolicy n) ∧
      ∀ (φ : SingleCausalPolicy) (j₀ : ℕ+),
        singleCausalLongRunAvg ρ hρ₀.le hρ₁ aoiCost W
          (stationaryCausalPolicy (thresholdPolicy n)) j₀ ≤
        singleCausalLongRunAvg ρ hρ₀.le hρ₁ aoiCost W φ j₀ := by
  rcases exists_threshold_bracket_aoiWhittleExpr hρ₀.le W with hW1 | ⟨m, hlo, hhi⟩
  · rw [← thresholdIntersection_aoiCost hρ₀ hρ₁ 1] at hW1
    refine ⟨1, ⟨1, rfl⟩,
      isCanonicalPolicy_thresholdPolicy_one strictMono_aoiCost hρ₀ hρ₁ aoiCost_abs_le hW1,
      fun φ j₀ ↦ ?_⟩
    rw [singleCausalLongRunAvg_thresholdPolicy hρ₀ hρ₁ aoiCost_abs_le W 1 j₀]
    exact thresholdGain_le_singleCausalLongRunAvg_linear strictMono_aoiCost hρ₀ hρ₁ aoiCost_abs_le
      hW zero_lt_one age_le_aoiCost (Or.inl ⟨rfl, hW1⟩) φ j₀
  · rw [← thresholdIntersection_aoiCost hρ₀ hρ₁ m] at hlo
    rw [← thresholdIntersection_aoiCost hρ₀ hρ₁ (m + 1)] at hhi
    refine ⟨m + 1, ⟨m + 1, rfl⟩,
      isCanonicalPolicy_thresholdPolicy_succ strictMono_aoiCost hρ₀ hρ₁ aoiCost_abs_le hlo hhi,
      fun φ j₀ ↦ ?_⟩
    rw [singleCausalLongRunAvg_thresholdPolicy hρ₀ hρ₁ aoiCost_abs_le W (m + 1) j₀]
    exact thresholdGain_le_singleCausalLongRunAvg_linear strictMono_aoiCost hρ₀ hρ₁ aoiCost_abs_le
      hW zero_lt_one age_le_aoiCost (Or.inr ⟨m, rfl, hlo, hhi⟩) φ j₀

end AoIOptimalThreshold

/-! ### 4. AoI Indexability and Exact Whittle Index Characterization -/

section AoIWhittleIndex

/-- Exact characterization of the Age of Information passive-optimal state set: state `j` belongs
to `passiveOptimalSetLinear aoiCost ρ W` if and only if `aoiWhittleExpr ρ j ≤ W`. -/
theorem mem_passiveOptimalSetLinear_aoiCost_iff {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (j : ℕ+) (W : ℝ) :
    j ∈ passiveOptimalSetLinear aoiCost ρ W ↔ aoiWhittleExpr ρ j ≤ W := by
  constructor
  · intro hj
    rw [mem_passiveOptimalSetLinear, isPassiveOptimalLinear_iff] at hj
    obtain ⟨θ, C₁, C₀, V, π, hV, hCan, hπj⟩ := hj
    by_contra hnot
    have hWj : W < aoiWhittleExpr ρ j := not_le.mp hnot
    have hWj' : W < thresholdIntersection aoiCost ρ j := by
      rwa [thresholdIntersection_aoiCost hρ₀ hρ₁ j]
    have hbracket : ∃ n : ℕ+, n ≤ j ∧
        (n = 1 ∨ ∃ m : ℕ+, n = m + 1 ∧ thresholdIntersection aoiCost ρ m ≤ W) ∧
        W ≤ thresholdIntersection aoiCost ρ n ∧
        IsCanonicalPolicy (fun k _ ↦ -aoiCost k) (fun _ d ↦ boolInd d) (slotExpectationOp ρ) W
          (-thresholdGain aoiCost ρ W n) (fun k ↦ -thresholdRelVal aoiCost ρ W n k)
          (thresholdPolicy n) := by
      rcases exists_threshold_bracket_aoiWhittleExpr hρ₀.le W with hW1 | ⟨m, hlo, hhi⟩
      · rw [← thresholdIntersection_aoiCost hρ₀ hρ₁ 1] at hW1
        exact ⟨1, j.pos, Or.inl rfl, hW1,
          isCanonicalPolicy_thresholdPolicy_one strictMono_aoiCost hρ₀ hρ₁ aoiCost_abs_le hW1⟩
      · have hmj : m < j := by
          by_contra hjm
          have hle := (strictMono_aoiWhittleExpr hρ₀.le).monotone (not_lt.mp hjm)
          linarith
        have hsucc_le : m + 1 ≤ j := by
          change (m : ℕ) + 1 ≤ (j : ℕ)
          have : (m : ℕ) < (j : ℕ) := hmj
          omega
        rw [← thresholdIntersection_aoiCost hρ₀ hρ₁ m] at hlo
        rw [← thresholdIntersection_aoiCost hρ₀ hρ₁ (m + 1)] at hhi
        exact ⟨m + 1, hsucc_le, Or.inr ⟨m, rfl, hlo⟩, hhi,
          isCanonicalPolicy_thresholdPolicy_succ strictMono_aoiCost hρ₀ hρ₁ aoiCost_abs_le
            hlo hhi⟩
    obtain ⟨n, hnj, hnW, hWn, hCanStar⟩ := hbracket
    obtain ⟨C₁', C₀', hVStar⟩ := abs_thresholdRelVal_le_linear hρ₀ hρ₁ aoiCost_abs_le W n
    have hθ : θ = thresholdGain aoiCost ρ W n :=
      gain_eq_of_isCanonicalPolicy_coercive hρ₀.le hρ₁ zero_lt_one age_le_aoiCost
        hCan hV hCanStar hVStar
    exact not_isCanonicalPolicy_false_of_lt_thresholdIntersection strictMono_aoiCost hρ₀ hρ₁
      aoiCost_abs_le hnj hWj' hnW hWn hCan hθ hπj
      (Or.inr ⟨fun k ↦ (aoiCost_apply k).ge, C₁, C₀, hV⟩)
  · intro hW
    have h1W : aoiWhittleExpr ρ 1 ≤ W :=
      ((strictMono_aoiWhittleExpr hρ₀.le).monotone j.pos).trans hW
    rcases exists_strict_bracket_aoiWhittleExpr hρ₀.le W with hlt1 | ⟨m, hlo, hhi⟩
    · linarith
    · have hj_lt : j < m + 1 := by
        by_contra hge
        have hle := (strictMono_aoiWhittleExpr hρ₀.le).monotone (not_lt.mp hge)
        linarith
      rw [← thresholdIntersection_aoiCost hρ₀ hρ₁ m] at hlo
      have hhi' : W ≤ thresholdIntersection aoiCost ρ (m + 1) := by
        rw [thresholdIntersection_aoiCost hρ₀ hρ₁ (m + 1)]
        exact hhi.le
      obtain ⟨C₁, C₀, hV⟩ := abs_thresholdRelVal_le_linear hρ₀ hρ₁ aoiCost_abs_le W (m + 1)
      rw [mem_passiveOptimalSetLinear, isPassiveOptimalLinear_iff]
      exact ⟨thresholdGain aoiCost ρ W (m + 1), C₁, C₀,
        thresholdRelVal aoiCost ρ W (m + 1), thresholdPolicy (m + 1), hV,
        isCanonicalPolicy_thresholdPolicy_succ strictMono_aoiCost hρ₀ hρ₁ aoiCost_abs_le hlo hhi',
        thresholdPolicy_of_lt hj_lt⟩

/-- Indexability of the single-user Age of Information subproblem for $0 < \rho \le 1$. -/
theorem isIndexable_aoiCost {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    IsIndexable (passiveOptimalSetLinear aoiCost ρ) :=
  isIndexable_of_mem_iff (mem_passiveOptimalSetLinear_aoiCost_iff hρ₀ hρ₁)

/-- `aoiWhittleExpr ρ j` is the least subsidy `W` at which the passive action is optimal in state
`j` for the Age of Information metric. -/
theorem isLeast_aoiWhittleExpr {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (j : ℕ+) :
    IsLeast {W : ℝ | j ∈ passiveOptimalSetLinear aoiCost ρ W} (aoiWhittleExpr ρ j) :=
  (isLeast_whittleIndex_of_mem_iff (mem_passiveOptimalSetLinear_aoiCost_iff hρ₀ hρ₁ j)).1

/-- Exact closed-form Whittle index for the Age of Information metric:
`whittleIndex (passiveOptimalSetLinear aoiCost ρ) j = n (n - 1) ρ / 2 + n` at `j = n`. -/
theorem whittleIndex_aoiCost {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (j : ℕ+) :
    whittleIndex (passiveOptimalSetLinear aoiCost ρ) j = aoiWhittleExpr ρ j :=
  (isLeast_whittleIndex_of_mem_iff (mem_passiveOptimalSetLinear_aoiCost_iff hρ₀ hρ₁ j)).2

/-- Strict monotonicity of the Age of Information Whittle index in the state `j` when
$0 < \rho \le 1$. -/
theorem strictMono_whittleIndex_aoiCost {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    StrictMono (whittleIndex (passiveOptimalSetLinear aoiCost ρ)) := by
  have hfun : whittleIndex (passiveOptimalSetLinear aoiCost ρ) = aoiWhittleExpr ρ :=
    funext (whittleIndex_aoiCost hρ₀ hρ₁)
  rw [hfun]
  exact strictMono_aoiWhittleExpr hρ₀.le

end AoIWhittleIndex

end Papers.arxiv_2102_03245

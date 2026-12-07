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
public import Papers.arxiv_2102_03245.MAoIIAverage
public import Papers.arxiv_2102_03245.StationaryThreshold
public import Papers.arxiv_2102_03245.ThresholdOptimality

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# MAoII Optimal Threshold Policies, Always-Passive Regime, and Whittle Index

Bellman optimality, causal threshold optimality below the asymptotic Whittle ceiling, exact
always-passive canonical solution at and above the Whittle ceiling, indexability, and closed-form
Whittle index characterization for the Mean Age of Incorrect Information (`maoiiCost`) metric in
Saad Kriouile and Mohamad Assaad, *Minimizing the Age of Incorrect Information for Real-time
Tracking of Markov Remote Sources* (`arXiv:2102.03245v1`), proved completely under standard Lean
axioms:

* Explicit MAoII average-cost Bellman equation `satisfiesACOE_maoiiCost_iff`, value-iteration
  monotonicity `monotone_valueIter_maoiiCost` and `strictMono_valueIter_maoiiCost_succ`, and
  subsidy bracketing `exists_threshold_bracket_maoiiWhittleExpr` below `maoiiWhittleLimit`.
* Existence of a canonically Bellman-optimal and causally long-run average optimal increasing
  threshold policy `exists_optimal_increasingThreshold_maoii` for `W < maoiiWhittleLimit N ρ r`.
* Exact bounded differential cost-to-go `maoiiPassiveRelVal` solving the policy Poisson and ACOE
  equations for the always-passive policy `fun _ ↦ false` when `maoiiWhittleLimit N ρ r ≤ W`
  (`isCanonicalPolicy_passive_maoii`, `singleCausalLongRunAvg_passive_maoii`,
  `maoiiCostLimit_le_singleCausalLongRunAvg_of_whittleLimit_le`), together with strict
  suboptimality of every finite threshold policy `thresholdPolicy n` in that high-subsidy regime
  (`passive_strictly_beats_threshold_of_whittleLimit_le`).
* Complete characterization of the bounded passive-optimal state set
  `mem_passiveOptimalSetBdd_maoiiCost_iff`, indexability `isIndexable_maoiiCost`, least-subsidy
  property `isLeast_maoiiWhittleExpr`, and closed-form Whittle index `whittleIndex_maoiiCost`.

## Source correspondence

* `age_belief.tex` (`arXiv:2102.03245v1`):
  * Sec. IV-B (`\label{eq:bellman_general}`, `\label{theo:threshold_policy_2}`) and App. C
    (`\label{app:theo:threshold_policy_2}`, `\label{lem:V_increasing}`):
    `satisfiesACOE_maoiiCost_iff`, `monotone_valueIter_maoiiCost`,
    `strictMono_valueIter_maoiiCost_succ`, `exists_threshold_bracket_maoiiWhittleExpr`,
    `exists_optimal_increasingThreshold_maoii`, `maoiiPassiveRelVal`,
    `isCanonicalPolicy_passive_maoii`, `passive_strictly_beats_threshold_of_whittleLimit_le`.
  * Sec. IV-C (`\label{def:Whitt_index}`, `\label{theo:Whittle_index_expressions}`):
    `mem_passiveOptimalSetBdd_maoiiCost_iff`, `isIndexable_maoiiCost`,
    `isLeast_maoiiWhittleExpr`, `whittleIndex_maoiiCost`, `strictMono_whittleIndex_maoiiCost`.

## Formalization notes

* In `age_belief.tex` Sec. IV-B (`\label{theo:threshold_policy_2}`, lines 686–688) and App. C
  (lines 1130–1140), the text asserts without restricting `W` that an increasing threshold policy
  `thresholdPolicy n` with finite threshold `n ∈ ℕ+` is optimal for the MAoII subproblem, arguing
  that because `ΔV(b^j) = ρ (W / ρ + V(b^1) - V(b^{j+1}))` decreases in `j`, it must eventually
  become negative. Because `maoiiCost p r j` is bounded above by `maoiiCostLimit N r =
  (N - 1) / (N r)`, the consecutive-threshold intersection subsidies `maoiiWhittleExpr N ρ r n`
  increase strictly to the finite ceiling `maoiiWhittleLimit N ρ r`. When `W <
  maoiiWhittleLimit N ρ r`, a finite optimal threshold `n ∈ ℕ+` exists
  (`exists_optimal_increasingThreshold_maoii`). When `maoiiWhittleLimit N ρ r ≤ W`, however, the
  bounded relative value `maoiiPassiveRelVal N r` satisfies `ΔV(b^j) > 0` at every state `j`, so
  the always-passive policy `fun _ ↦ false` is canonically optimal with gain `maoiiCostLimit N r`
  and strictly outperforms `thresholdPolicy n` for every finite threshold `n : ℕ+`
  (`isCanonicalPolicy_passive_maoii`, `passive_strictly_beats_threshold_of_whittleLimit_le`).
* In `age_belief.tex` Sec. IV-C (`\label{theo:Whittle_index_expressions}`, lines 790–796), the
  true Whittle index at state `j` equals the repaired closed-form expression
  `maoiiWhittleExpr N ρ r j` (`whittleIndex_maoiiCost`), incorporating the `maoiiTailDenomNR`
  geometric-tail denominator correction established in `MAoIIAverage`.
-/

public section

open Filter Finset ProbabilityTheory Topology
open scoped BigOperators

namespace Papers.arxiv_2102_03245

/-! ### 1. MAoII Bellman Equation, Value-Iteration Monotonicity, and Subsidy Bracketing -/

section ValueIterationAndBracketing

private lemma maoiiCost_abs_le_linear {N : ℕ} (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r) (hrp : r ≤ p)
    (hsum : p + ((N : ℝ) - 1) * r = 1) (j : ℕ+) :
    |maoiiCost p r j| ≤ 0 * (j : ℝ) + maoiiCostLimit N r := by
  simpa using abs_maoiiCost_le_limit hN hr hrp hsum j

/-- Explicit minimization average-cost Bellman equation for `maoiiCost p r` at subsidy `W`. -/
theorem satisfiesACOE_maoiiCost_iff (p r ρ W θ : ℝ) (V : ℕ+ → ℝ) :
    SatisfiesACOE (fun j _ ↦ -maoiiCost p r j) (fun _ d ↦ boolInd d) (slotExpectationOp ρ) W (-θ)
        (fun j ↦ -V j) ↔
      ∀ j : ℕ+, θ + V j =
        min (maoiiCost p r j + V (j + 1))
          (maoiiCost p r j + W + (ρ * V 1 + (1 - ρ) * V (j + 1))) := by
  rw [satisfiesACOE_neg_iff]
  refine forall_congr' fun j ↦ ?_
  simp [slotExpectationOp_apply, add_assoc]

/-- Monotonicity of finite-horizon value-iteration iterates `valueIter (maoiiCost p r) ρ W θ t`
for every step `t : ℕ` when `0 ≤ ρ ≤ 1`. -/
theorem monotone_valueIter_maoiiCost {N : ℕ} (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r) (hrp : r ≤ p)
    (hsum : p + ((N : ℝ) - 1) * r = 1) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (W θ : ℝ) (t : ℕ) :
    Monotone (valueIter (maoiiCost p r) ρ W θ t) :=
  monotone_valueIter (strictMono_maoiiCost hN hr hrp hsum).monotone hρ₀ hρ₁ W θ t

/-- Strict monotonicity of positive-step value-iteration iterates
`valueIter (maoiiCost p r) ρ W θ (t + 1)` when `0 ≤ ρ ≤ 1`. -/
theorem strictMono_valueIter_maoiiCost_succ {N : ℕ} (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r)
    (hrp : r ≤ p) (hsum : p + ((N : ℝ) - 1) * r = 1) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (W θ : ℝ) (t : ℕ) :
    StrictMono (valueIter (maoiiCost p r) ρ W θ (t + 1)) :=
  strictMono_valueIter_succ (strictMono_maoiiCost hN hr hrp hsum) hρ₀ hρ₁ W θ t

private lemma exists_strict_bracket_maoiiWhittleExpr {N : ℕ} (hN : 2 ≤ N) {ρ r : ℝ} (hr : 0 < r)
    (hNr : (N : ℝ) * r ≤ 1) {W : ℝ} (hW : W < maoiiWhittleLimit N ρ r) :
    W < maoiiWhittleExpr N ρ r 1 ∨
      ∃ m : ℕ+, maoiiWhittleExpr N ρ r m ≤ W ∧ W < maoiiWhittleExpr N ρ r (m + 1) := by
  classical
  let f : ℕ → ℝ := fun k ↦ maoiiWhittleExpr N ρ r ⟨k + 1, Nat.succ_pos k⟩
  have hev : ∀ᶠ n : ℕ+ in atTop, W < maoiiWhittleExpr N ρ r n :=
    (tendsto_maoiiWhittleExpr hN hr hNr).eventually (Ioi_mem_nhds hW)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  have hex : ∃ k : ℕ, W < f k := by
    refine ⟨(K : ℕ), hK ⟨(K : ℕ) + 1, Nat.succ_pos _⟩ ?_⟩
    change (K : ℕ) ≤ (K : ℕ) + 1
    omega
  let k := Nat.find hex
  have hk : W < f k := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · left
    simpa [f, hk0] using hk
  · right
    let k' : ℕ := k - 1
    have hmin : ¬ W < f k' := Nat.find_min hex (by omega : k' < k)
    let m : ℕ+ := ⟨k' + 1, Nat.succ_pos k'⟩
    have hm1 : (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) = m + (1 : ℕ+) :=
      Subtype.ext (by change k + 1 = k' + 1 + 1; omega)
    refine ⟨m, not_lt.mp hmin, ?_⟩
    have hfk : f k = maoiiWhittleExpr N ρ r (m + 1) := by
      dsimp only [f]
      rw [hm1]
    rwa [← hfk]

/-- Every subsidy `W < maoiiWhittleLimit N ρ r` either lies at or below `maoiiWhittleExpr N ρ r 1`
or falls in `[maoiiWhittleExpr N ρ r m, maoiiWhittleExpr N ρ r (m + 1)]`. -/
theorem exists_threshold_bracket_maoiiWhittleExpr {N : ℕ} (hN : 2 ≤ N) {ρ r : ℝ} (hr : 0 < r)
    (hNr : (N : ℝ) * r ≤ 1) {W : ℝ} (hW : W < maoiiWhittleLimit N ρ r) :
    W ≤ maoiiWhittleExpr N ρ r 1 ∨
      ∃ m : ℕ+, maoiiWhittleExpr N ρ r m ≤ W ∧ W ≤ maoiiWhittleExpr N ρ r (m + 1) := by
  rcases exists_strict_bracket_maoiiWhittleExpr hN hr hNr hW with hlt | ⟨m, hlo, hhi⟩
  · exact Or.inl hlt.le
  · exact Or.inr ⟨m, hlo, hhi.le⟩

end ValueIterationAndBracketing

/-! ### 2. Optimal Increasing Threshold Policy below `maoiiWhittleLimit` -/

section OptimalThresholdBelowLimit

/-- For every subsidy `W < maoiiWhittleLimit N ρ r` (with no lower bound on `W`), there exists an
increasing threshold policy `thresholdPolicy n` with uniformly bounded relative value function
`thresholdRelVal (maoiiCost p r) ρ W n` that is both canonically Bellman-optimal and causally
long-run average optimal among all history-dependent `SingleCausalPolicy` policies from every
initial state `j₀`. -/
theorem exists_optimal_increasingThreshold_maoii {N : ℕ} (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r)
    (hrp : r ≤ p) (hsum : p + ((N : ℝ) - 1) * r = 1) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    {W : ℝ} (hW : W < maoiiWhittleLimit N ρ r) :
    ∃ n : ℕ+,
      IsIncreasingThresholdPolicy (thresholdPolicy n) ∧
      (∃ B : ℝ, ∀ k, |thresholdRelVal (maoiiCost p r) ρ W n k| ≤ B) ∧
      IsCanonicalPolicy (fun k _ ↦ -maoiiCost p r k) (fun _ d ↦ boolInd d) (slotExpectationOp ρ) W
        (-thresholdGain (maoiiCost p r) ρ W n) (fun k ↦ -thresholdRelVal (maoiiCost p r) ρ W n k)
        (thresholdPolicy n) ∧
      ∀ (φ : SingleCausalPolicy) (j₀ : ℕ+),
        singleCausalLongRunAvg ρ hρ₀.le hρ₁ (maoiiCost p r) W
          (stationaryCausalPolicy (thresholdPolicy n)) j₀ ≤
        singleCausalLongRunAvg ρ hρ₀.le hρ₁ (maoiiCost p r) W φ j₀ := by
  have hNr : (N : ℝ) * r ≤ 1 := (source_param_bounds hN hr hrp hsum).1
  have hmono := strictMono_maoiiCost hN hr hrp hsum
  have hbdd := abs_maoiiCost_le_limit hN hr hrp hsum
  have hlin := maoiiCost_abs_le_linear hN hr hrp hsum
  rcases exists_threshold_bracket_maoiiWhittleExpr hN hr hNr hW with hW1 | ⟨m, hlo, hhi⟩
  · rw [← thresholdIntersection_maoiiCost hN hr hrp hsum hρ₀ hρ₁ 1] at hW1
    refine ⟨1, isIncreasingThresholdPolicy_iff.mpr ⟨1, rfl⟩,
      abs_thresholdRelVal_le_bdd hρ₀ hρ₁ hbdd W 1,
      isCanonicalPolicy_thresholdPolicy_one hmono hρ₀ hρ₁ hlin hW1,
      fun φ j₀ ↦ ?_⟩
    rw [singleCausalLongRunAvg_thresholdPolicy hρ₀ hρ₁ hlin W 1 j₀]
    exact thresholdGain_le_singleCausalLongRunAvg_bdd hmono hρ₀ hρ₁ hbdd (Or.inl ⟨rfl, hW1⟩) φ j₀
  · rw [← thresholdIntersection_maoiiCost hN hr hrp hsum hρ₀ hρ₁ m] at hlo
    rw [← thresholdIntersection_maoiiCost hN hr hrp hsum hρ₀ hρ₁ (m + 1)] at hhi
    refine ⟨m + 1, isIncreasingThresholdPolicy_iff.mpr ⟨m + 1, rfl⟩,
      abs_thresholdRelVal_le_bdd hρ₀ hρ₁ hbdd W (m + 1),
      isCanonicalPolicy_thresholdPolicy_succ hmono hρ₀ hρ₁ hlin hlo hhi,
      fun φ j₀ ↦ ?_⟩
    rw [singleCausalLongRunAvg_thresholdPolicy hρ₀ hρ₁ hlin W (m + 1) j₀]
    exact thresholdGain_le_singleCausalLongRunAvg_bdd hmono hρ₀ hρ₁ hbdd
      (Or.inr ⟨m, rfl, hlo, hhi⟩) φ j₀

end OptimalThresholdBelowLimit

/-! ### 3. Always-Passive Canonical Solution for `maoiiWhittleLimit ≤ W` -/

section AlwaysPassiveRegime

/-- Differential cost-to-go `V_∞(j)` solving the policy Poisson equation for the always-passive
policy `fun _ ↦ false` under `maoiiCost` with limiting average cost `maoiiCostLimit N r`. -/
noncomputable def maoiiPassiveRelVal (N : ℕ) (r : ℝ) (j : ℕ+) : ℝ :=
  -((1 - r) ^ ((j : ℕ) + 1) / r ^ 2 - (1 - (N : ℝ) * r) ^ ((j : ℕ) + 1) / ((N : ℝ) * r) ^ 2)

/-- Unapplied definitional formula for `maoiiPassiveRelVal N r`. -/
lemma maoiiPassiveRelVal_def (N : ℕ) (r : ℝ) :
    maoiiPassiveRelVal N r = fun j : ℕ+ ↦
      -((1 - r) ^ ((j : ℕ) + 1) / r ^ 2 -
        (1 - (N : ℝ) * r) ^ ((j : ℕ) + 1) / ((N : ℝ) * r) ^ 2) := by rfl

/-- Pointwise evaluation formula for `maoiiPassiveRelVal`. -/
@[simp, grind =]
lemma maoiiPassiveRelVal_apply (N : ℕ) (r : ℝ) (j : ℕ+) :
    maoiiPassiveRelVal N r j =
      -((1 - r) ^ ((j : ℕ) + 1) / r ^ 2 -
        (1 - (N : ℝ) * r) ^ ((j : ℕ) + 1) / ((N : ℝ) * r) ^ 2) := by rfl

/-- Exact algebraic relation `-ρ * maoiiPassiveRelVal N r 1 = maoiiWhittleLimit N ρ r`. -/
theorem neg_mul_maoiiPassiveRelVal_one (N : ℕ) (ρ r : ℝ) :
    -ρ * maoiiPassiveRelVal N r 1 = maoiiWhittleLimit N ρ r := by
  rw [maoiiPassiveRelVal_apply, maoiiWhittleLimit_apply]
  simp only [PNat.val_ofNat]
  ring

/-- Strict negativity `maoiiPassiveRelVal N r j < 0` for `2 ≤ N`, `0 < r`, and `N * r ≤ 1`. -/
theorem maoiiPassiveRelVal_neg {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : 0 < r)
    (hNr : (N : ℝ) * r ≤ 1) (j : ℕ+) :
    maoiiPassiveRelVal N r j < 0 := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNr0 : 0 ≤ 1 - (N : ℝ) * r := sub_nonneg.mpr hNr
  have hNr_lt : 1 - (N : ℝ) * r < 1 - r := by nlinarith
  have hpow_lt : (1 - (N : ℝ) * r) ^ ((j : ℕ) + 1) < (1 - r) ^ ((j : ℕ) + 1) :=
    pow_lt_pow_left₀ hNr_lt hNr0 (Nat.succ_ne_zero (j : ℕ))
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hden_le : r ^ 2 ≤ ((N : ℝ) * r) ^ 2 := by nlinarith
  have hdiv1 : (1 - (N : ℝ) * r) ^ ((j : ℕ) + 1) / ((N : ℝ) * r) ^ 2 ≤
      (1 - (N : ℝ) * r) ^ ((j : ℕ) + 1) / r ^ 2 :=
    div_le_div_of_nonneg_left (pow_nonneg hNr0 _) hr2 hden_le
  have hdiv2 : (1 - (N : ℝ) * r) ^ ((j : ℕ) + 1) / r ^ 2 <
      (1 - r) ^ ((j : ℕ) + 1) / r ^ 2 :=
    div_lt_div_of_pos_right hpow_lt hr2
  rw [maoiiPassiveRelVal_apply]
  linarith

/-- Uniform bound `|maoiiPassiveRelVal N r j| ≤ 1 / r ^ 2` across all states `j : ℕ+`. -/
theorem abs_maoiiPassiveRelVal_le {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : 0 < r)
    (hNr : (N : ℝ) * r ≤ 1) (j : ℕ+) :
    |maoiiPassiveRelVal N r j| ≤ 1 / r ^ 2 := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNr0 : 0 ≤ 1 - (N : ℝ) * r := sub_nonneg.mpr hNr
  have h1r0 : 0 ≤ 1 - r := by nlinarith
  have h1r1 : 1 - r ≤ 1 := by linarith
  have hpow_le : (1 - r) ^ ((j : ℕ) + 1) ≤ 1 := pow_le_one₀ h1r0 h1r1
  have hdiv_le : (1 - r) ^ ((j : ℕ) + 1) / r ^ 2 ≤ 1 / r ^ 2 :=
    div_le_div_of_nonneg_right hpow_le (sq_nonneg r)
  have hnonneg : 0 ≤ (1 - (N : ℝ) * r) ^ ((j : ℕ) + 1) / ((N : ℝ) * r) ^ 2 :=
    div_nonneg (pow_nonneg hNr0 _) (sq_nonneg _)
  rw [abs_of_neg (maoiiPassiveRelVal_neg hN hr hNr j), maoiiPassiveRelVal_apply, neg_neg]
  linarith

/-- Exact one-step difference `maoiiPassiveRelVal N r (j + 1) - maoiiPassiveRelVal N r j =
maoiiCostLimit N r - maoiiCost p r j`. -/
theorem maoiiPassiveRelVal_succ_sub {N : ℕ} (hN : N ≠ 0) {p r : ℝ} (hr : r ≠ 0)
    (hsum : p + ((N : ℝ) - 1) * r = 1) (j : ℕ+) :
    maoiiPassiveRelVal N r (j + 1) - maoiiPassiveRelVal N r j =
      maoiiCostLimit N r - maoiiCost p r j := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hpr : p - r = 1 - (N : ℝ) * r := by linarith
  have hj_coe : ((j + 1 : ℕ+) : ℕ) + 1 = ((j : ℕ) + 1) + 1 := by
    rw [PNat.add_coe, PNat.val_ofNat]
  rw [maoiiPassiveRelVal_apply, maoiiPassiveRelVal_apply, maoiiCostLimit_def,
    maoiiCost_eq_div hN hr hsum j, hpr, hj_coe, pow_succ (1 - r), pow_succ (1 - (N : ℝ) * r)]
  field_simp [hNne, hr]
  ring

/-- Strict monotonicity of `maoiiPassiveRelVal N r` on `ℕ+` for `2 ≤ N`, `0 < r`, and `N * r ≤ 1`.
-/
theorem strictMono_maoiiPassiveRelVal {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : 0 < r)
    (hNr : (N : ℝ) * r ≤ 1) :
    StrictMono (maoiiPassiveRelVal N r) := by
  let p : ℝ := 1 - ((N : ℝ) - 1) * r
  have hrp : r ≤ p := by dsimp [p]; linarith
  have hsum : p + ((N : ℝ) - 1) * r = 1 := by dsimp [p]; ring
  have hstep : ∀ j : ℕ+, maoiiPassiveRelVal N r j < maoiiPassiveRelVal N r (j + 1) := fun j ↦ by
    rw [← sub_pos, maoiiPassiveRelVal_succ_sub (by omega) hr.ne' hsum j]
    exact sub_pos.mpr (maoiiCost_lt_limit hN hr hrp hsum j)
  have hnat : StrictMono fun k : ℕ ↦ maoiiPassiveRelVal N r ⟨k + 1, Nat.succ_pos k⟩ :=
    strictMono_nat_of_lt_succ fun k ↦ hstep ⟨k + 1, Nat.succ_pos k⟩
  intro a b hab
  have ha : a = ⟨(a : ℕ) - 1 + 1, Nat.succ_pos _⟩ :=
    Subtype.ext (by change (a : ℕ) = (a : ℕ) - 1 + 1; have := a.pos; omega)
  have hb : b = ⟨(b : ℕ) - 1 + 1, Nat.succ_pos _⟩ :=
    Subtype.ext (by change (b : ℕ) = (b : ℕ) - 1 + 1; have := b.pos; omega)
  rw [ha, hb]
  exact hnat (by have : (a : ℕ) < (b : ℕ) := hab; have := a.pos; omega)

/-- `(maoiiCostLimit N r, maoiiPassiveRelVal N r)` solves the policy Poisson equation for the
always-passive policy `fun _ ↦ false` at every real subsidy `W`. -/
theorem satisfiesPolicyPoisson_passive_maoii {N : ℕ} (hN : N ≠ 0) {p r : ℝ} (hr : r ≠ 0)
    (hsum : p + ((N : ℝ) - 1) * r = 1) (ρ W : ℝ) :
    SatisfiesPolicyPoisson (fun k _ ↦ -maoiiCost p r k) (fun _ d ↦ boolInd d)
      (slotExpectationOp ρ) W (fun _ ↦ false) (-maoiiCostLimit N r)
      (fun k ↦ -maoiiPassiveRelVal N r k) := by
  rw [satisfiesPolicyPoisson_neg_iff]
  intro j
  simp only [boolInd_false, mul_zero, add_zero, slotExpectationOp_apply, Bool.false_eq_true,
    ↓reduceIte]
  linarith [maoiiPassiveRelVal_succ_sub hN hr hsum j]

/-- Whenever `maoiiWhittleLimit N ρ r ≤ W`, the always-passive stationary policy `fun _ ↦ false`
is a canonical Bellman-optimal policy for `(maoiiCostLimit N r, maoiiPassiveRelVal N r)`. -/
theorem isCanonicalPolicy_passive_maoii {N : ℕ} (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r)
    (hrp : r ≤ p) (hsum : p + ((N : ℝ) - 1) * r = 1) {ρ : ℝ} (hρ₀ : 0 ≤ ρ)
    {W : ℝ} (hW : maoiiWhittleLimit N ρ r ≤ W) :
    IsCanonicalPolicy (fun k _ ↦ -maoiiCost p r k) (fun _ d ↦ boolInd d) (slotExpectationOp ρ) W
      (-maoiiCostLimit N r) (fun k ↦ -maoiiPassiveRelVal N r k) (fun _ ↦ false) := by
  have hNr : (N : ℝ) * r ≤ 1 := (source_param_bounds hN hr hrp hsum).1
  have hPoiss := satisfiesPolicyPoisson_passive_maoii (by omega) hr.ne' hsum ρ W
  rw [isCanonicalPolicy_neg_iff]
  refine ⟨fun j ↦ ?_, (satisfiesPolicyPoisson_neg_iff _ _ _ _ _ _).mp hPoiss⟩
  have hj_poiss := (satisfiesPolicyPoisson_neg_iff _ _ _ _ _ _).mp hPoiss j
  simp only [boolInd_false, mul_zero, add_zero, slotExpectationOp_apply, Bool.false_eq_true,
    ↓reduceIte] at hj_poiss ⊢
  rw [hj_poiss]
  symm
  refine min_eq_left ?_
  have h1 := neg_mul_maoiiPassiveRelVal_one N ρ r
  have hprod : ρ * maoiiPassiveRelVal N r (j + 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hρ₀ (maoiiPassiveRelVal_neg hN hr hNr (j + 1)).le
  linarith

private lemma tendsto_singleCausalFiniteAvg_passive_maoii {N : ℕ} (hN : 2 ≤ N) {p r : ℝ}
    (hr : 0 < r) (hrp : r ≤ p) (hsum : p + ((N : ℝ) - 1) * r = 1) {ρ : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ ≤ 1) (W : ℝ) (j₀ : ℕ+) :
    Tendsto (singleCausalFiniteAvg ρ hρ₀ hρ₁ (maoiiCost p r) W
      (stationaryCausalPolicy (fun _ ↦ false)) j₀) atTop (𝓝 (maoiiCostLimit N r)) := by
  have hNr : (N : ℝ) * r ≤ 1 := (source_param_bounds hN hr hrp hsum).1
  have hK : ∀ d : Bool, IsMarkovExpectationOp (slotExpectationOp ρ d) :=
    fun d ↦ isMarkovExpectationOp_slotExpectationOp hρ₀ hρ₁ d
  have hPoiss := satisfiesPolicyPoisson_passive_maoii (by omega) hr.ne' hsum ρ W
  have hB : ∀ y : ℕ+, |-maoiiPassiveRelVal N r y| ≤ 1 / r ^ 2 := fun y ↦ by
    rw [abs_neg]; exact abs_maoiiPassiveRelVal_le hN hr hNr y
  have hneg := (tendsto_cesaro_of_satisfiesPolicyPoisson hK hPoiss hB j₀).neg
  rw [neg_neg] at hneg
  refine hneg.congr fun T ↦ ?_
  let P := policyTransitionOp (slotExpectationOp ρ) (fun _ ↦ false)
  have hfun : (fun y ↦ netReward (fun k _ ↦ -maoiiCost p r k) (fun _ d ↦ boolInd d) W y false) =
      -(fun y ↦ maoiiCost p r y + W * boolInd false) := by ext y; simp [netReward_apply]
  have hsum_neg : ∑ t ∈ Finset.range T,
        (P^[t] (fun y ↦ netReward (fun k _ ↦ -maoiiCost p r k) (fun _ d ↦ boolInd d) W y false))
          j₀ =
      -∑ t ∈ Finset.range T,
        singleCausalStepExpected ρ hρ₀ hρ₁ (fun j d ↦ maoiiCost p r j + W * boolInd d)
          (stationaryCausalPolicy (fun _ ↦ false)) j₀ t := by
    rw [hfun, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [singleCausalStepExpected_stationary_action ρ hρ₀ hρ₁
      (fun j d ↦ maoiiCost p r j + W * boolInd d) (fun _ ↦ false) j₀ t,
      ← FunLike.coe_pow_eq_iterate, map_neg, Pi.neg_apply, FunLike.coe_pow_eq_iterate]
  change -((∑ t ∈ Finset.range T, (P^[t] _) j₀) / (T : ℝ)) =
    (∑ t ∈ Finset.range T,
      singleCausalStepExpected ρ hρ₀ hρ₁ (fun j d ↦ maoiiCost p r j + W * boolInd d)
        (stationaryCausalPolicy (fun _ ↦ false)) j₀ t) / (T : ℝ)
  rw [hsum_neg, neg_div, neg_neg]

/-- Causal long-run average penalized MAoII cost under the always-passive stationary policy
`fun _ ↦ false` equals `(maoiiCostLimit N r : EReal)` from every initial state `j₀`. -/
theorem singleCausalLongRunAvg_passive_maoii {N : ℕ} (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r)
    (hrp : r ≤ p) (hsum : p + ((N : ℝ) - 1) * r = 1) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (W : ℝ) (j₀ : ℕ+) :
    singleCausalLongRunAvg ρ hρ₀ hρ₁ (maoiiCost p r) W
      (stationaryCausalPolicy (fun _ ↦ false)) j₀ = (maoiiCostLimit N r : EReal) :=
  ((continuous_coe_real_ereal.tendsto (maoiiCostLimit N r)).comp
    (tendsto_singleCausalFiniteAvg_passive_maoii hN hr hrp hsum hρ₀ hρ₁ W j₀)).limsup_eq

/-- When `maoiiWhittleLimit N ρ r ≤ W`, `(maoiiCostLimit N r : EReal)` is a global causal lower
bound on `singleCausalLongRunAvg` across all history-dependent `SingleCausalPolicy` policies. -/
theorem maoiiCostLimit_le_singleCausalLongRunAvg_of_whittleLimit_le {N : ℕ} (hN : 2 ≤ N)
    {p r : ℝ} (hr : 0 < r) (hrp : r ≤ p) (hsum : p + ((N : ℝ) - 1) * r = 1) {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {W : ℝ} (hW : maoiiWhittleLimit N ρ r ≤ W)
    (φ : SingleCausalPolicy) (j₀ : ℕ+) :
    (maoiiCostLimit N r : EReal) ≤ singleCausalLongRunAvg ρ hρ₀ hρ₁ (maoiiCost p r) W φ j₀ := by
  have hNr : (N : ℝ) * r ≤ 1 := (source_param_bounds hN hr hrp hsum).1
  exact le_singleCausalLongRunAvg_of_satisfiesACOE_bdd ρ hρ₀ hρ₁
    (isCanonicalPolicy_passive_maoii hN hr hrp hsum hρ₀ hW).1
    (abs_maoiiPassiveRelVal_le hN hr hNr) φ j₀

private lemma tendsto_thresholdGain_maoiiCost {N : ℕ} (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r)
    (hrp : r ≤ p) (hsum : p + ((N : ℝ) - 1) * r = 1) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (W : ℝ) :
    Tendsto (thresholdGain (maoiiCost p r) ρ W) atTop (𝓝 (maoiiCostLimit N r)) := by
  have hNr : (N : ℝ) * r ≤ 1 := (source_param_bounds hN hr hrp hsum).1
  have hden_atTop : Tendsto (fun k : ℕ ↦ (k : ℝ) * ρ + (1 - ρ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hρ₀).atTop_add (tendsto_const_nhds (x := 1 - ρ))
  have hact : Tendsto (thresholdActiveAvg ρ) atTop (𝓝 0) := by
    have hfun : thresholdActiveAvg ρ = fun n : ℕ+ ↦ 1 / (((n : ℕ) : ℝ) * ρ + (1 - ρ)) := by
      funext n; rw [thresholdActiveAvg_def, thresholdStationaryDenom_def]; ring
    rw [hfun]
    exact PNat.tendsto_comp_val_iff.mpr (tendsto_const_nhds.div_atTop hden_atTop)
  refine ((by simpa only [mul_zero, add_zero] using
    (tendsto_maoiiAvgCost hN hρ₀ hρ₁ hr hNr).add (hact.const_mul W) :
      Tendsto (fun n : ℕ+ ↦ maoiiAvgCost N ρ r n + W * thresholdActiveAvg ρ n)
        atTop (𝓝 (maoiiCostLimit N r)))).congr fun n ↦ ?_
  rw [thresholdGain_apply, thresholdSteadyAvgCost_maoiiCost hN hr hrp hsum hρ₀ hρ₁ n]

private lemma strictAnti_thresholdGain_maoiiCost_of_whittleLimit_le {N : ℕ} (hN : 2 ≤ N)
    {p r : ℝ} (hr : 0 < r) (hrp : r ≤ p) (hsum : p + ((N : ℝ) - 1) * r = 1) {ρ : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) {W : ℝ} (hW : maoiiWhittleLimit N ρ r ≤ W) :
    StrictAnti (thresholdGain (maoiiCost p r) ρ W) := by
  have hNr : (N : ℝ) * r ≤ 1 := (source_param_bounds hN hr hrp hsum).1
  have hstep : ∀ m : ℕ+, thresholdGain (maoiiCost p r) ρ W (m + 1) <
      thresholdGain (maoiiCost p r) ρ W m := fun m ↦ by
    have hd : 0 < thresholdActiveAvg ρ m - thresholdActiveAvg ρ (m + 1) :=
      sub_pos.mpr (strictAnti_thresholdActiveAvg hρ₀
        (show m < m + 1 by change (m : ℕ) < (m : ℕ) + 1; omega))
    have hint := thresholdIntersection_maoiiCost hN hr hrp hsum hρ₀ hρ₁ m
    rw [thresholdIntersection_apply] at hint
    have hCdiff := (div_eq_iff hd.ne').mp hint
    have hdiff : thresholdGain (maoiiCost p r) ρ W (m + 1) -
          thresholdGain (maoiiCost p r) ρ W m =
        (maoiiWhittleExpr N ρ r m - W) *
          (thresholdActiveAvg ρ m - thresholdActiveAvg ρ (m + 1)) := by
      rw [thresholdGain_apply, thresholdGain_apply]; linarith
    have hlt_lim : maoiiWhittleExpr N ρ r m < W :=
      (maoiiWhittleExpr_lt_limit hN hρ₀ hρ₁ hr hNr m).trans_le hW
    linarith [mul_neg_of_neg_of_pos (sub_neg.mpr hlt_lim) hd]
  have hnat : StrictAnti fun k : ℕ ↦
      thresholdGain (maoiiCost p r) ρ W ⟨k + 1, Nat.succ_pos k⟩ :=
    strictAnti_nat_of_succ_lt fun k ↦ hstep ⟨k + 1, Nat.succ_pos k⟩
  intro a b hab
  have ha : a = ⟨(a : ℕ) - 1 + 1, Nat.succ_pos _⟩ :=
    Subtype.ext (by change (a : ℕ) = (a : ℕ) - 1 + 1; have := a.pos; omega)
  have hb : b = ⟨(b : ℕ) - 1 + 1, Nat.succ_pos _⟩ :=
    Subtype.ext (by change (b : ℕ) = (b : ℕ) - 1 + 1; have := b.pos; omega)
  rw [ha, hb]
  exact hnat (by have : (a : ℕ) < (b : ℕ) := hab; have := a.pos; omega)

/-- When `maoiiWhittleLimit N ρ r ≤ W`, the limiting passive average cost `maoiiCostLimit N r` is
strictly below `thresholdGain (maoiiCost p r) ρ W n` for every finite threshold `n : ℕ+`. -/
theorem maoiiCostLimit_lt_thresholdGain_of_whittleLimit_le {N : ℕ} (hN : 2 ≤ N) {p r : ℝ}
    (hr : 0 < r) (hrp : r ≤ p) (hsum : p + ((N : ℝ) - 1) * r = 1) {ρ : ℝ} (hρ₀ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) {W : ℝ} (hW : maoiiWhittleLimit N ρ r ≤ W) (n : ℕ+) :
    maoiiCostLimit N r < thresholdGain (maoiiCost p r) ρ W n := by
  have hanti := strictAnti_thresholdGain_maoiiCost_of_whittleLimit_le hN hr hrp hsum hρ₀ hρ₁ hW
  have hlt : thresholdGain (maoiiCost p r) ρ W (n + 1) <
      thresholdGain (maoiiCost p r) ρ W n :=
    hanti (show n < n + 1 by change (n : ℕ) < (n : ℕ) + 1; omega)
  have hle : maoiiCostLimit N r ≤ thresholdGain (maoiiCost p r) ρ W (n + 1) :=
    hanti.antitone.le_of_tendsto
      (tendsto_thresholdGain_maoiiCost hN hr hrp hsum hρ₀ hρ₁ W) (n + 1)
  exact hle.trans_lt hlt

/-- When `maoiiWhittleLimit N ρ r ≤ W`, the always-passive policy `fun _ ↦ false` achieves a
strictly smaller causal long-run average cost than `thresholdPolicy n` for every finite threshold
`n : ℕ+` and every initial state `j₀ : ℕ+`. -/
theorem passive_strictly_beats_threshold_of_whittleLimit_le {N : ℕ} (hN : 2 ≤ N) {p r : ℝ}
    (hr : 0 < r) (hrp : r ≤ p) (hsum : p + ((N : ℝ) - 1) * r = 1) {ρ : ℝ} (hρ₀ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) {W : ℝ} (hW : maoiiWhittleLimit N ρ r ≤ W) (n j₀ : ℕ+) :
    singleCausalLongRunAvg ρ hρ₀.le hρ₁ (maoiiCost p r) W
        (stationaryCausalPolicy (fun _ ↦ false)) j₀ <
      singleCausalLongRunAvg ρ hρ₀.le hρ₁ (maoiiCost p r) W
        (stationaryCausalPolicy (thresholdPolicy n)) j₀ := by
  rw [singleCausalLongRunAvg_passive_maoii hN hr hrp hsum hρ₀.le hρ₁ W j₀,
    singleCausalLongRunAvg_thresholdPolicy hρ₀ hρ₁
      (maoiiCost_abs_le_linear hN hr hrp hsum) W n j₀,
    EReal.coe_lt_coe_iff]
  exact maoiiCostLimit_lt_thresholdGain_of_whittleLimit_le hN hr hrp hsum hρ₀ hρ₁ hW n

end AlwaysPassiveRegime

/-! ### 4. MAoII Indexability and Exact Whittle Index Characterization -/

section IndexabilityAndWhittleIndex

/-- Exact characterization of the MAoII bounded passive-optimal state set: state `j` belongs to
`passiveOptimalSetBdd (maoiiCost p r) ρ W` if and only if `maoiiWhittleExpr N ρ r j ≤ W`. -/
theorem mem_passiveOptimalSetBdd_maoiiCost_iff {N : ℕ} (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r)
    (hrp : r ≤ p) (hsum : p + ((N : ℝ) - 1) * r = 1) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (j : ℕ+) (W : ℝ) :
    j ∈ passiveOptimalSetBdd (maoiiCost p r) ρ W ↔ maoiiWhittleExpr N ρ r j ≤ W := by
  have hNr : (N : ℝ) * r ≤ 1 := (source_param_bounds hN hr hrp hsum).1
  have hmono := strictMono_maoiiCost hN hr hrp hsum
  have hbdd := abs_maoiiCost_le_limit hN hr hrp hsum
  have hlin := maoiiCost_abs_le_linear hN hr hrp hsum
  constructor
  · intro hj
    rw [mem_passiveOptimalSetBdd, isPassiveOptimalBdd_iff] at hj
    obtain ⟨θ, B, V, π, hV, hCan, hπj⟩ := hj
    by_contra hnot
    have hWj : W < maoiiWhittleExpr N ρ r j := not_le.mp hnot
    have hWlim : W < maoiiWhittleLimit N ρ r :=
      hWj.trans (maoiiWhittleExpr_lt_limit hN hρ₀ hρ₁ hr hNr j)
    have hWj' : W < thresholdIntersection (maoiiCost p r) ρ j := by
      rwa [thresholdIntersection_maoiiCost hN hr hrp hsum hρ₀ hρ₁ j]
    have hbracket : ∃ n : ℕ+, n ≤ j ∧
        (n = 1 ∨ ∃ m : ℕ+, n = m + 1 ∧ thresholdIntersection (maoiiCost p r) ρ m ≤ W) ∧
        W ≤ thresholdIntersection (maoiiCost p r) ρ n ∧
        IsCanonicalPolicy (fun k _ ↦ -maoiiCost p r k) (fun _ d ↦ boolInd d) (slotExpectationOp ρ)
          W (-thresholdGain (maoiiCost p r) ρ W n)
          (fun k ↦ -thresholdRelVal (maoiiCost p r) ρ W n k) (thresholdPolicy n) := by
      rcases exists_strict_bracket_maoiiWhittleExpr hN hr hNr hWlim with hlt1 | ⟨m, hlo, hhi⟩
      · have hW1 : W ≤ thresholdIntersection (maoiiCost p r) ρ 1 := by
          rw [thresholdIntersection_maoiiCost hN hr hrp hsum hρ₀ hρ₁ 1]
          exact hlt1.le
        exact ⟨1, j.pos, Or.inl rfl, hW1,
          isCanonicalPolicy_thresholdPolicy_one hmono hρ₀ hρ₁ hlin hW1⟩
      · have hmj : m < j := by
          by_contra hjm
          have hle := (strictMono_maoiiWhittleExpr hN hρ₀ hρ₁ hr hNr).monotone (not_lt.mp hjm)
          linarith
        have hsucc_le : m + 1 ≤ j := by
          change (m : ℕ) + 1 ≤ (j : ℕ)
          have : (m : ℕ) < (j : ℕ) := hmj
          omega
        rw [← thresholdIntersection_maoiiCost hN hr hrp hsum hρ₀ hρ₁ m] at hlo
        have hhi' : W ≤ thresholdIntersection (maoiiCost p r) ρ (m + 1) := by
          rw [thresholdIntersection_maoiiCost hN hr hrp hsum hρ₀ hρ₁ (m + 1)]
          exact hhi.le
        exact ⟨m + 1, hsucc_le, Or.inr ⟨m, rfl, hlo⟩, hhi',
          isCanonicalPolicy_thresholdPolicy_succ hmono hρ₀ hρ₁ hlin hlo hhi'⟩
    obtain ⟨n, hnj, hnW, hWn, hCanStar⟩ := hbracket
    obtain ⟨B', hB'⟩ := abs_thresholdRelVal_le_bdd hρ₀ hρ₁ hbdd W n
    have hK : ∀ d : Bool, IsMarkovExpectationOp (slotExpectationOp ρ d) :=
      fun d ↦ isMarkovExpectationOp_slotExpectationOp hρ₀.le hρ₁ d
    have hθ_neg : -θ = -thresholdGain (maoiiCost p r) ρ W n :=
      acoe_gain_unique_finite hK hCan.1 (fun k ↦ by simpa only [abs_neg] using hV k)
        hCanStar.1 (fun k ↦ by simpa only [abs_neg] using hB' k)
    have hθ : θ = thresholdGain (maoiiCost p r) ρ W n := neg_inj.mp hθ_neg
    exact not_isCanonicalPolicy_false_of_lt_thresholdIntersection hmono hρ₀ hρ₁ hlin
      hnj hWj' hnW hWn hCan hθ hπj (Or.inl ⟨B, hV⟩)
  · intro hW
    by_cases hlim : W < maoiiWhittleLimit N ρ r
    · have h1W : maoiiWhittleExpr N ρ r 1 ≤ W :=
        ((strictMono_maoiiWhittleExpr hN hρ₀ hρ₁ hr hNr).monotone j.pos).trans hW
      rcases exists_strict_bracket_maoiiWhittleExpr hN hr hNr hlim with hlt1 | ⟨m, hlo, hhi⟩
      · linarith
      · have hj_lt : j < m + 1 := by
          by_contra hge
          have hle := (strictMono_maoiiWhittleExpr hN hρ₀ hρ₁ hr hNr).monotone (not_lt.mp hge)
          linarith
        rw [← thresholdIntersection_maoiiCost hN hr hrp hsum hρ₀ hρ₁ m] at hlo
        have hhi' : W ≤ thresholdIntersection (maoiiCost p r) ρ (m + 1) := by
          rw [thresholdIntersection_maoiiCost hN hr hrp hsum hρ₀ hρ₁ (m + 1)]
          exact hhi.le
        obtain ⟨B, hB⟩ := abs_thresholdRelVal_le_bdd hρ₀ hρ₁ hbdd W (m + 1)
        rw [mem_passiveOptimalSetBdd, isPassiveOptimalBdd_iff]
        exact ⟨thresholdGain (maoiiCost p r) ρ W (m + 1), B,
          thresholdRelVal (maoiiCost p r) ρ W (m + 1), thresholdPolicy (m + 1), hB,
          isCanonicalPolicy_thresholdPolicy_succ hmono hρ₀ hρ₁ hlin hlo hhi',
          thresholdPolicy_of_lt hj_lt⟩
    · have hge : maoiiWhittleLimit N ρ r ≤ W := not_lt.mp hlim
      rw [mem_passiveOptimalSetBdd, isPassiveOptimalBdd_iff]
      exact ⟨maoiiCostLimit N r, 1 / r ^ 2, maoiiPassiveRelVal N r, fun _ ↦ false,
        abs_maoiiPassiveRelVal_le hN hr hNr,
        isCanonicalPolicy_passive_maoii hN hr hrp hsum hρ₀.le hge, rfl⟩

/-- Indexability of the single-user MAoII subproblem under the standing parameter assumptions. -/
theorem isIndexable_maoiiCost {N : ℕ} (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r) (hrp : r ≤ p)
    (hsum : p + ((N : ℝ) - 1) * r = 1) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    IsIndexable (passiveOptimalSetBdd (maoiiCost p r) ρ) :=
  isIndexable_of_mem_iff (mem_passiveOptimalSetBdd_maoiiCost_iff hN hr hrp hsum hρ₀ hρ₁)

/-- `maoiiWhittleExpr N ρ r j` is the least subsidy `W` at which the passive action is optimal in
state `j` for the MAoII metric. -/
theorem isLeast_maoiiWhittleExpr {N : ℕ} (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r) (hrp : r ≤ p)
    (hsum : p + ((N : ℝ) - 1) * r = 1) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (j : ℕ+) :
    IsLeast {W : ℝ | j ∈ passiveOptimalSetBdd (maoiiCost p r) ρ W} (maoiiWhittleExpr N ρ r j) :=
  (isLeast_whittleIndex_of_mem_iff
    (mem_passiveOptimalSetBdd_maoiiCost_iff hN hr hrp hsum hρ₀ hρ₁ j)).1

/-- Exact closed-form Whittle index for the MAoII metric:
`whittleIndex (passiveOptimalSetBdd (maoiiCost p r) ρ) j = maoiiWhittleExpr N ρ r j`. -/
theorem whittleIndex_maoiiCost {N : ℕ} (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r) (hrp : r ≤ p)
    (hsum : p + ((N : ℝ) - 1) * r = 1) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (j : ℕ+) :
    whittleIndex (passiveOptimalSetBdd (maoiiCost p r) ρ) j = maoiiWhittleExpr N ρ r j :=
  (isLeast_whittleIndex_of_mem_iff
    (mem_passiveOptimalSetBdd_maoiiCost_iff hN hr hrp hsum hρ₀ hρ₁ j)).2

/-- Strict monotonicity of the MAoII Whittle index in the state `j : ℕ+`. -/
theorem strictMono_whittleIndex_maoiiCost {N : ℕ} (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r)
    (hrp : r ≤ p) (hsum : p + ((N : ℝ) - 1) * r = 1) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    StrictMono (whittleIndex (passiveOptimalSetBdd (maoiiCost p r) ρ)) := by
  have hNr : (N : ℝ) * r ≤ 1 := (source_param_bounds hN hr hrp hsum).1
  have hfun : whittleIndex (passiveOptimalSetBdd (maoiiCost p r) ρ) = maoiiWhittleExpr N ρ r :=
    funext (whittleIndex_maoiiCost hN hr hrp hsum hρ₀ hρ₁)
  rw [hfun]
  exact strictMono_maoiiWhittleExpr hN hρ₀ hρ₁ hr hNr

/-- The MAoII passive-optimal set is empty if and only if `W < maoiiWhittleExpr N ρ r 1`. -/
theorem passiveOptimalSetBdd_maoiiCost_eq_empty_iff {N : ℕ} (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r)
    (hrp : r ≤ p) (hsum : p + ((N : ℝ) - 1) * r = 1) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (W : ℝ) :
    passiveOptimalSetBdd (maoiiCost p r) ρ W = ∅ ↔ W < maoiiWhittleExpr N ρ r 1 := by
  have hNr : (N : ℝ) * r ≤ 1 := (source_param_bounds hN hr hrp hsum).1
  rw [Set.eq_empty_iff_forall_notMem]
  simp_rw [mem_passiveOptimalSetBdd_maoiiCost_iff hN hr hrp hsum hρ₀ hρ₁, not_le]
  exact ⟨fun h ↦ h 1, fun h j ↦
    h.trans_le ((strictMono_maoiiWhittleExpr hN hρ₀ hρ₁ hr hNr).monotone j.pos)⟩

/-- The MAoII passive-optimal set equals `Set.univ` if and only if
`maoiiWhittleLimit N ρ r ≤ W`. -/
theorem passiveOptimalSetBdd_maoiiCost_eq_univ_iff {N : ℕ} (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r)
    (hrp : r ≤ p) (hsum : p + ((N : ℝ) - 1) * r = 1) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (W : ℝ) :
    passiveOptimalSetBdd (maoiiCost p r) ρ W = Set.univ ↔ maoiiWhittleLimit N ρ r ≤ W := by
  have hNr : (N : ℝ) * r ≤ 1 := (source_param_bounds hN hr hrp hsum).1
  rw [Set.eq_univ_iff_forall]
  simp_rw [mem_passiveOptimalSetBdd_maoiiCost_iff hN hr hrp hsum hρ₀ hρ₁]
  exact ⟨fun h ↦ le_of_tendsto' (tendsto_maoiiWhittleExpr hN hr hNr) h,
    fun h j ↦ (maoiiWhittleExpr_lt_limit hN hρ₀ hρ₁ hr hNr j).le.trans h⟩

end IndexabilityAndWhittleIndex

end Papers.arxiv_2102_03245

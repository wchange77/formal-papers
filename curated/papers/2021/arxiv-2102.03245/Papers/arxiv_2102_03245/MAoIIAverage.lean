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

public import Papers.arxiv_2102_03245.CausalMDP
public import Papers.arxiv_2102_03245.Defs
public import Papers.arxiv_2102_03245.StationaryThreshold
public import Papers.arxiv_2102_03245.ThresholdOptimality

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Closed-Form Average MAoII Cost, Whittle Index Expression, and Asymptotics

Closed-form evaluations, discrepancy formulas, monotonicity, and asymptotic limits for the Mean
Age of Incorrect Information metric under increasing threshold policies for Saad Kriouile and
Mohamad Assaad, *Minimizing the Age of Incorrect Information for Real-time Tracking of Markov
Remote Sources* (`arXiv:2102.03245v1`), Section IV-C and Appendix E, proved entirely under
standard Lean axioms:

* Uniform cost bound `abs_maoiiCost_le_limit`, discounted tail denominators `maoiiTailDenomR` and
  `maoiiTailDenomNR`, and exact discounted tail sum `thresholdTailSum_maoiiCost`.
* Repaired closed-form steady-state average MAoII cost `maoiiAvgCost`, causal long-run average
  attainment `singleCausalLongRunAvg_maoiiCost_thresholdPolicy`, and exact comparison against the
  printed formula `maoiiAvgCostPaper` (`maoiiAvgCost_sub_paper`, `maoiiAvgCost_eq_paper_iff`).
* Repaired closed-form MAoII Whittle index `maoiiWhittleExpr` matching `thresholdIntersection`,
  comparison with the printed expression `maoiiWhittleExprPaper`, exact step difference
  `maoiiWhittleExpr_succ_sub`, strict positivity, strict monotonicity, and asymptotic ceiling
  `maoiiWhittleLimit` (`tendsto_maoiiWhittleExpr`, `maoiiWhittleExpr_lt_limit`).
* Strict monotonicity, asymptotic limit `maoiiCostLimit`, and strict upper bound for
  `maoiiAvgCost` (`strictMono_maoiiAvgCost`, `tendsto_maoiiAvgCost`, `maoiiAvgCost_lt_limit`).

## Source correspondence

* `age_belief.tex` (`arXiv:2102.03245v1`):
  * Sec. IV-C (Proposition 3, Eq. (28), lines 738–745): `maoiiAvgConst`, `maoiiAvgCost`,
    `maoiiAvgCostPaper`, `thresholdSteadyAvgCost_maoiiCost`,
    `singleCausalLongRunAvg_maoiiCost_thresholdPolicy`.
  * Sec. IV-C (`\label{theo:Whittle_index_expressions}`, lines 790–798) and App. E
    (`\label{app:theo:Whittle_index_expressions}`, lines 1150–1192): `maoiiWhittleExpr`,
    `maoiiWhittleExprPaper`, `maoiiWhittleLimit`, `thresholdIntersection_maoiiCost`,
    `maoiiWhittleExpr_succ_sub`, `maoiiWhittleExpr_pos`, `strictMono_maoiiWhittleExpr`.

## Formalization notes

* In `age_belief.tex` Sec. IV-C (Proposition 3, Eq. (28), lines 738–742), the geometric tail
  series of $(p - r)^{j+1} =
  (1 - N r)^{j+1}$ weighted by $(1 - \rho)^{j-n}$ is summed with denominator
  $1 - (1 - \rho)(1 - r)$ (`maoiiTailDenomR`) instead of the true denominator
  $1 - (1 - \rho)(1 - N r)$ (`maoiiTailDenomNR`). Consequently, the printed expression
  `maoiiAvgCostPaper` differs from the true steady-state cost `maoiiAvgCost` whenever $\rho < 1$
  and $N r < 1$ (`maoiiAvgCost_sub_paper`, `maoiiAvgCost_eq_paper_iff`), and the same denominator
  substitution propagates into the printed Whittle index formula (`maoiiWhittleExprPaper`, lines
  791–796 and 1162–1166) and step difference (lines 1176–1178).
-/

public section

open Filter Finset ProbabilityTheory Topology
open scoped BigOperators

namespace Papers.arxiv_2102_03245

/-! ### 1. Boundedness, Tail Denominators, and Discounted Tail Sum -/

section TailDenominatorsAndSum

/-- Uniform bound `|maoiiCost p r j| ≤ maoiiCostLimit N r` under the standing source parameters.
-/
theorem abs_maoiiCost_le_limit {N : ℕ} (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r) (hrp : r ≤ p)
    (hsum : p + ((N : ℝ) - 1) * r = 1) (j : ℕ+) :
    |maoiiCost p r j| ≤ maoiiCostLimit N r := by
  rw [abs_of_pos (maoiiCost_pos hN hr hrp hsum j)]
  exact (maoiiCost_lt_limit hN hr hrp hsum j).le

private lemma abs_maoiiCost_le_linear {N : ℕ} (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r) (hrp : r ≤ p)
    (hsum : p + ((N : ℝ) - 1) * r = 1) (j : ℕ+) :
    |maoiiCost p r j| ≤ 0 * (j : ℝ) + maoiiCostLimit N r := by
  simpa using abs_maoiiCost_le_limit hN hr hrp hsum j

private lemma nr_param_bounds {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : 0 < r) (hNr : (N : ℝ) * r ≤ 1) :
    0 ≤ 1 - (N : ℝ) * r ∧ 1 - (N : ℝ) * r < 1 - r ∧ 0 < 1 - r ∧ 1 - r < 1 := by
  let p : ℝ := 1 - ((N : ℝ) - 1) * r
  have hrp : r ≤ p := by dsimp [p]; linarith
  have hsum : p + ((N : ℝ) - 1) * r = 1 := by dsimp [p]; ring
  have ⟨_, hpr0, hpr_lt, h1r0, h1r1⟩ := source_param_bounds hN hr hrp hsum
  have hpr_eq : p - r = 1 - (N : ℝ) * r := by dsimp [p]; ring
  rw [hpr_eq] at hpr0 hpr_lt
  exact ⟨hpr0, hpr_lt, h1r0, h1r1⟩

/-- Discounted geometric-tail denominator `1 - (1 - ρ) * (1 - r)` associated with `(1 - r)^j`. -/
def maoiiTailDenomR (ρ r : ℝ) : ℝ := 1 - (1 - ρ) * (1 - r)

/-- Definitional formula for `maoiiTailDenomR`. -/
lemma maoiiTailDenomR_def : maoiiTailDenomR = fun ρ r ↦ 1 - (1 - ρ) * (1 - r) := by rfl

/-- Pointwise evaluation formula for `maoiiTailDenomR`. -/
@[simp, grind =]
lemma maoiiTailDenomR_apply (ρ r : ℝ) : maoiiTailDenomR ρ r = 1 - (1 - ρ) * (1 - r) := by rfl

/-- Lower bound `ρ ≤ maoiiTailDenomR ρ r` whenever `ρ ≤ 1` and `0 ≤ r`. -/
lemma le_maoiiTailDenomR {ρ r : ℝ} (hρ₁ : ρ ≤ 1) (hr : 0 ≤ r) :
    ρ ≤ maoiiTailDenomR ρ r := by
  rw [maoiiTailDenomR_apply]
  have : 0 ≤ (1 - ρ) * r := mul_nonneg (sub_nonneg.mpr hρ₁) hr
  linarith

/-- Strict positivity of `maoiiTailDenomR ρ r` for `0 < ρ ≤ 1` and `0 ≤ r`. -/
theorem maoiiTailDenomR_pos {ρ r : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hr : 0 ≤ r) :
    0 < maoiiTailDenomR ρ r :=
  hρ₀.trans_le (le_maoiiTailDenomR hρ₁ hr)

/-- Discounted geometric-tail denominator `1 - (1 - ρ) * (1 - N * r)` associated with
`(1 - N * r)^j = (p - r)^j`. -/
def maoiiTailDenomNR (N : ℕ) (ρ r : ℝ) : ℝ := 1 - (1 - ρ) * (1 - (N : ℝ) * r)

/-- Definitional formula for `maoiiTailDenomNR N`. -/
lemma maoiiTailDenomNR_def (N : ℕ) :
    maoiiTailDenomNR N = fun ρ r ↦ 1 - (1 - ρ) * (1 - (N : ℝ) * r) := by rfl

/-- Pointwise evaluation formula for `maoiiTailDenomNR`. -/
@[simp, grind =]
lemma maoiiTailDenomNR_apply (N : ℕ) (ρ r : ℝ) :
    maoiiTailDenomNR N ρ r = 1 - (1 - ρ) * (1 - (N : ℝ) * r) := by rfl

/-- Lower bound `ρ ≤ maoiiTailDenomNR N ρ r` whenever `ρ ≤ 1` and `0 ≤ r`. -/
lemma le_maoiiTailDenomNR (N : ℕ) {ρ r : ℝ} (hρ₁ : ρ ≤ 1) (hr : 0 ≤ r) :
    ρ ≤ maoiiTailDenomNR N ρ r := by
  rw [maoiiTailDenomNR_apply]
  have hNr : 0 ≤ (N : ℝ) * r := mul_nonneg (Nat.cast_nonneg N) hr
  have : 0 ≤ (1 - ρ) * ((N : ℝ) * r) := mul_nonneg (sub_nonneg.mpr hρ₁) hNr
  linarith

/-- Strict positivity of `maoiiTailDenomNR N ρ r` for `0 < ρ ≤ 1` and `0 ≤ r`. -/
theorem maoiiTailDenomNR_pos (N : ℕ) {ρ r : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hr : 0 ≤ r) :
    0 < maoiiTailDenomNR N ρ r :=
  hρ₀.trans_le (le_maoiiTailDenomNR N hρ₁ hr)

/-- Ordering `maoiiTailDenomR ρ r ≤ maoiiTailDenomNR N ρ r` when `1 ≤ N`, `ρ ≤ 1`, and `0 ≤ r`.
-/
lemma maoiiTailDenomR_le_maoiiTailDenomNR {N : ℕ} (hN : 1 ≤ N) {ρ r : ℝ} (hρ₁ : ρ ≤ 1)
    (hr : 0 ≤ r) :
    maoiiTailDenomR ρ r ≤ maoiiTailDenomNR N ρ r := by
  rw [maoiiTailDenomR_apply, maoiiTailDenomNR_apply]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hdiff : 0 ≤ (1 - ρ) * (((N : ℝ) - 1) * r) :=
    mul_nonneg (sub_nonneg.mpr hρ₁) (mul_nonneg (by linarith) hr)
  linarith

/-- Exact closed-form evaluation of the discounted tail sum `thresholdTailSum (maoiiCost p r) ρ j`
for `2 ≤ N`, `0 < r ≤ p`, `p + (N - 1) * r = 1`, and `0 < ρ ≤ 1`. -/
theorem thresholdTailSum_maoiiCost {N : ℕ} (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r) (hrp : r ≤ p)
    (hsum : p + ((N : ℝ) - 1) * r = 1) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (j : ℕ+) :
    thresholdTailSum (maoiiCost p r) ρ j =
      (((N : ℝ) - 1) / ρ - (N : ℝ) * (1 - r) ^ ((j : ℕ) + 1) / maoiiTailDenomR ρ r +
        (1 - (N : ℝ) * r) ^ ((j : ℕ) + 1) / maoiiTailDenomNR N ρ r) / ((N : ℝ) * r) := by
  have ⟨_, hpr0, hpr_lt, h1r0, h1r1⟩ := source_param_bounds hN hr hrp hsum
  have hpr_eq : p - r = 1 - (N : ℝ) * r := by linarith
  have hNr0 : 0 ≤ 1 - (N : ℝ) * r := hpr_eq ▸ hpr0
  have hNr1 : 1 - (N : ℝ) * r < 1 := (hpr_eq ▸ hpr_lt).trans h1r1
  have h1ρ0 : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ₁
  have h1ρ1 : 1 - ρ < 1 := by linarith
  have hqR0 : 0 ≤ (1 - ρ) * (1 - r) := mul_nonneg h1ρ0 h1r0.le
  have hqR1 : (1 - ρ) * (1 - r) < 1 := by
    calc (1 - ρ) * (1 - r) ≤ (1 - ρ) * 1 := mul_le_mul_of_nonneg_left h1r1.le h1ρ0
      _ < 1 := by linarith
  have hqNR0 : 0 ≤ (1 - ρ) * (1 - (N : ℝ) * r) := mul_nonneg h1ρ0 hNr0
  have hqNR1 : (1 - ρ) * (1 - (N : ℝ) * r) < 1 := by
    calc (1 - ρ) * (1 - (N : ℝ) * r) ≤ (1 - ρ) * 1 := mul_le_mul_of_nonneg_left hNr1.le h1ρ0
      _ < 1 := by linarith
  have hs0 : HasSum (fun k : ℕ ↦ ((N : ℝ) - 1) * (1 - ρ) ^ k) (((N : ℝ) - 1) / ρ) := by
    simpa [sub_sub_cancel, div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one h1ρ0 h1ρ1).mul_left ((N : ℝ) - 1)
  have hs1 : HasSum
      (fun k : ℕ ↦ (N : ℝ) * (1 - r) ^ ((j : ℕ) + 1) * ((1 - ρ) * (1 - r)) ^ k)
      ((N : ℝ) * (1 - r) ^ ((j : ℕ) + 1) / maoiiTailDenomR ρ r) := by
    simpa [maoiiTailDenomR_apply, div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one hqR0 hqR1).mul_left ((N : ℝ) * (1 - r) ^ ((j : ℕ) + 1))
  have hs2 : HasSum
      (fun k : ℕ ↦ (1 - (N : ℝ) * r) ^ ((j : ℕ) + 1) * ((1 - ρ) * (1 - (N : ℝ) * r)) ^ k)
      ((1 - (N : ℝ) * r) ^ ((j : ℕ) + 1) / maoiiTailDenomNR N ρ r) := by
    simpa [maoiiTailDenomNR_apply, div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one hqNR0 hqNR1).mul_left ((1 - (N : ℝ) * r) ^ ((j : ℕ) + 1))
  have hcomb := ((hs0.sub hs1).add hs2).div_const ((N : ℝ) * r)
  have hcongr : (fun k : ℕ ↦
        (((N : ℝ) - 1) * (1 - ρ) ^ k -
          (N : ℝ) * (1 - r) ^ ((j : ℕ) + 1) * ((1 - ρ) * (1 - r)) ^ k +
          (1 - (N : ℝ) * r) ^ ((j : ℕ) + 1) * ((1 - ρ) * (1 - (N : ℝ) * r)) ^ k) /
          ((N : ℝ) * r)) =
      fun k : ℕ ↦ (1 - ρ) ^ k * maoiiCost p r (⟨(j : ℕ) + k, Nat.add_pos_left j.pos k⟩ : ℕ+) := by
    funext k
    set jk : ℕ+ := ⟨(j : ℕ) + k, Nat.add_pos_left j.pos k⟩
    have hval : (jk : ℕ) + 1 = ((j : ℕ) + 1) + k := by change (j : ℕ) + k + 1 = _; omega
    rw [maoiiCost_eq_div (by omega) hr.ne' hsum jk, hpr_eq, hval, pow_add, pow_add, mul_pow,
      mul_pow]
    ring
  rw [thresholdTailSum_apply, ← hcongr]
  exact hcomb.tsum_eq

end TailDenominatorsAndSum

/-! ### 2. Repaired and Printed Closed-Form Average MAoII Cost -/

section AverageCost

private lemma sum_range_pow_add_two {q : ℝ} (hq : 1 - q ≠ 0) (m : ℕ) :
    ∑ k ∈ Finset.range m, q ^ (k + 2) = (q ^ 2 - q ^ (m + 2)) / (1 - q) := by
  have hprod : ∀ n : ℕ, (1 - q) * ∑ k ∈ Finset.range n, q ^ (k + 2) = q ^ 2 - q ^ (n + 2) :=
    fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih, show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ]
        ring
  apply mul_left_cancel₀ hq
  rw [hprod m, mul_div_cancel₀ _ hq]

private lemma sum_range_maoiiCost {N : ℕ} (hN : N ≠ 0) {p r : ℝ} (hr : r ≠ 0)
    (hsum : p + ((N : ℝ) - 1) * r = 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, maoiiCost p r (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) =
      (m : ℝ) * ((N : ℝ) - 1) / ((N : ℝ) * r) +
        (1 - r) ^ (m + 2) / r ^ 2 - (1 - r) ^ 2 / r ^ 2 +
        (1 - (N : ℝ) * r) ^ 2 / ((N : ℝ) * r) ^ 2 -
        (1 - (N : ℝ) * r) ^ (m + 2) / ((N : ℝ) * r) ^ 2 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hNr : (N : ℝ) * r ≠ 0 := mul_ne_zero hNne hr
  have hpr : p - r = 1 - (N : ℝ) * r := by linarith
  have hcongr : ∑ k ∈ Finset.range m, maoiiCost p r (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) =
      ∑ k ∈ Finset.range m,
        (((N : ℝ) - 1 - (N : ℝ) * (1 - r) ^ (k + 2) + (1 - (N : ℝ) * r) ^ (k + 2)) /
          ((N : ℝ) * r)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set pk : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    have hval : (pk : ℕ) + 1 = k + 2 := rfl
    rw [maoiiCost_eq_div hN hr hsum pk, hpr, hval]
  have hrew : ∑ k ∈ Finset.range m, maoiiCost p r (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) =
      (∑ _k ∈ Finset.range m, ((N : ℝ) - 1) -
        (N : ℝ) * ∑ k ∈ Finset.range m, (1 - r) ^ (k + 2) +
        ∑ k ∈ Finset.range m, (1 - (N : ℝ) * r) ^ (k + 2)) / ((N : ℝ) * r) := by
    rw [hcongr, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  have h1 : 1 - (1 - r) = r := by ring
  have h2 : 1 - (1 - (N : ℝ) * r) = (N : ℝ) * r := by ring
  rw [hrew, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    sum_range_pow_add_two (q := 1 - r) (by rw [h1]; exact hr) m,
    sum_range_pow_add_two (q := 1 - (N : ℝ) * r) (by rw [h2]; exact hNr) m, h1, h2]
  field_simp [hNne, hr]
  ring

/-- Constant term `C` in the closed-form steady-state average MAoII cost formula. -/
noncomputable def maoiiAvgConst (N : ℕ) (ρ r : ℝ) : ℝ :=
  (1 - (N : ℝ) * r) ^ 2 / ((N : ℝ) * r) ^ 2 - (1 - r) ^ 2 / r ^ 2 +
    ((N : ℝ) - 1) * (1 - ρ) / ((N : ℝ) * r * ρ)

/-- Definitional formula for `maoiiAvgConst N`. -/
lemma maoiiAvgConst_def (N : ℕ) :
    maoiiAvgConst N = fun ρ r ↦
      (1 - (N : ℝ) * r) ^ 2 / ((N : ℝ) * r) ^ 2 - (1 - r) ^ 2 / r ^ 2 +
        ((N : ℝ) - 1) * (1 - ρ) / ((N : ℝ) * r * ρ) := by rfl

/-- Pointwise evaluation formula for `maoiiAvgConst`. -/
@[simp, grind =]
lemma maoiiAvgConst_apply (N : ℕ) (ρ r : ℝ) :
    maoiiAvgConst N ρ r =
      (1 - (N : ℝ) * r) ^ 2 / ((N : ℝ) * r) ^ 2 - (1 - r) ^ 2 / r ^ 2 +
        ((N : ℝ) - 1) * (1 - ρ) / ((N : ℝ) * r * ρ) := by rfl

/-- Repaired closed-form steady-state average MAoII cost under `thresholdPolicy n`, using
`maoiiTailDenomNR N ρ r` in the `(1 - N * r)^{n+2}` term. -/
noncomputable def maoiiAvgCost (N : ℕ) (ρ r : ℝ) (n : ℕ+) : ℝ :=
  (ρ / thresholdStationaryDenom ρ n) *
    ((n : ℝ) * ((N : ℝ) - 1) / ((N : ℝ) * r) -
      (1 - (N : ℝ) * r) ^ ((n : ℕ) + 2) / ((N : ℝ) * r) ^ 2 +
      (1 - r) ^ ((n : ℕ) + 2) / r ^ 2 +
      (1 - ρ) * (1 - (N : ℝ) * r) ^ ((n : ℕ) + 2) /
        ((N : ℝ) * r * maoiiTailDenomNR N ρ r) -
      (1 - ρ) * (1 - r) ^ ((n : ℕ) + 2) / (r * maoiiTailDenomR ρ r) +
      maoiiAvgConst N ρ r)

/-- Definitional formula for `maoiiAvgCost N ρ r`. -/
lemma maoiiAvgCost_def (N : ℕ) (ρ r : ℝ) :
    maoiiAvgCost N ρ r = fun n : ℕ+ ↦
      (ρ / thresholdStationaryDenom ρ n) *
        ((n : ℝ) * ((N : ℝ) - 1) / ((N : ℝ) * r) -
          (1 - (N : ℝ) * r) ^ ((n : ℕ) + 2) / ((N : ℝ) * r) ^ 2 +
          (1 - r) ^ ((n : ℕ) + 2) / r ^ 2 +
          (1 - ρ) * (1 - (N : ℝ) * r) ^ ((n : ℕ) + 2) /
            ((N : ℝ) * r * maoiiTailDenomNR N ρ r) -
          (1 - ρ) * (1 - r) ^ ((n : ℕ) + 2) / (r * maoiiTailDenomR ρ r) +
          maoiiAvgConst N ρ r) := by rfl

/-- Pointwise evaluation formula for `maoiiAvgCost`. -/
@[simp, grind =]
lemma maoiiAvgCost_apply (N : ℕ) (ρ r : ℝ) (n : ℕ+) :
    maoiiAvgCost N ρ r n =
      (ρ / thresholdStationaryDenom ρ n) *
        ((n : ℝ) * ((N : ℝ) - 1) / ((N : ℝ) * r) -
          (1 - (N : ℝ) * r) ^ ((n : ℕ) + 2) / ((N : ℝ) * r) ^ 2 +
          (1 - r) ^ ((n : ℕ) + 2) / r ^ 2 +
          (1 - ρ) * (1 - (N : ℝ) * r) ^ ((n : ℕ) + 2) /
            ((N : ℝ) * r * maoiiTailDenomNR N ρ r) -
          (1 - ρ) * (1 - r) ^ ((n : ℕ) + 2) / (r * maoiiTailDenomR ρ r) +
          maoiiAvgConst N ρ r) := by rfl

/-- Printed closed-form average MAoII cost expression from the source text, which places
`maoiiTailDenomR ρ r` instead of `maoiiTailDenomNR N ρ r` in the `(1 - N * r)^{n+2}` denominator.
-/
noncomputable def maoiiAvgCostPaper (N : ℕ) (ρ r : ℝ) (n : ℕ+) : ℝ :=
  (ρ / thresholdStationaryDenom ρ n) *
    ((n : ℝ) * ((N : ℝ) - 1) / ((N : ℝ) * r) -
      (1 - (N : ℝ) * r) ^ ((n : ℕ) + 2) / ((N : ℝ) * r) ^ 2 +
      (1 - r) ^ ((n : ℕ) + 2) / r ^ 2 +
      (1 - ρ) * (1 - (N : ℝ) * r) ^ ((n : ℕ) + 2) /
        ((N : ℝ) * r * maoiiTailDenomR ρ r) -
      (1 - ρ) * (1 - r) ^ ((n : ℕ) + 2) / (r * maoiiTailDenomR ρ r) +
      maoiiAvgConst N ρ r)

/-- Definitional formula for `maoiiAvgCostPaper N ρ r`. -/
lemma maoiiAvgCostPaper_def (N : ℕ) (ρ r : ℝ) :
    maoiiAvgCostPaper N ρ r = fun n : ℕ+ ↦
      (ρ / thresholdStationaryDenom ρ n) *
        ((n : ℝ) * ((N : ℝ) - 1) / ((N : ℝ) * r) -
          (1 - (N : ℝ) * r) ^ ((n : ℕ) + 2) / ((N : ℝ) * r) ^ 2 +
          (1 - r) ^ ((n : ℕ) + 2) / r ^ 2 +
          (1 - ρ) * (1 - (N : ℝ) * r) ^ ((n : ℕ) + 2) /
            ((N : ℝ) * r * maoiiTailDenomR ρ r) -
          (1 - ρ) * (1 - r) ^ ((n : ℕ) + 2) / (r * maoiiTailDenomR ρ r) +
          maoiiAvgConst N ρ r) := by rfl

/-- Pointwise evaluation formula for `maoiiAvgCostPaper`. -/
@[simp, grind =]
lemma maoiiAvgCostPaper_apply (N : ℕ) (ρ r : ℝ) (n : ℕ+) :
    maoiiAvgCostPaper N ρ r n =
      (ρ / thresholdStationaryDenom ρ n) *
        ((n : ℝ) * ((N : ℝ) - 1) / ((N : ℝ) * r) -
          (1 - (N : ℝ) * r) ^ ((n : ℕ) + 2) / ((N : ℝ) * r) ^ 2 +
          (1 - r) ^ ((n : ℕ) + 2) / r ^ 2 +
          (1 - ρ) * (1 - (N : ℝ) * r) ^ ((n : ℕ) + 2) /
            ((N : ℝ) * r * maoiiTailDenomR ρ r) -
          (1 - ρ) * (1 - r) ^ ((n : ℕ) + 2) / (r * maoiiTailDenomR ρ r) +
          maoiiAvgConst N ρ r) := by rfl

/-- Steady-state expected MAoII cost under `thresholdPolicy n` equals `maoiiAvgCost N ρ r n`. -/
theorem thresholdSteadyAvgCost_maoiiCost {N : ℕ} (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r)
    (hrp : r ≤ p) (hsum : p + ((N : ℝ) - 1) * r = 1) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (n : ℕ+) :
    thresholdSteadyAvgCost (maoiiCost p r) ρ n = maoiiAvgCost N ρ r n := by
  rw [thresholdSteadyAvgCost_eq hρ₀ hρ₁ (abs_maoiiCost_le_linear hN hr hrp hsum) n,
    sum_range_maoiiCost (by omega) hr.ne' hsum ((n : ℕ) - 1),
    thresholdTailSum_maoiiCost hN hr hrp hsum hρ₀ hρ₁ n, maoiiAvgCost_apply, maoiiAvgConst_apply]
  congr 1
  have hn_add : ((n : ℕ) - 1) + 2 = (n : ℕ) + 1 := by have := n.pos; omega
  have hn_cast : (((n : ℕ) - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub n.pos, Nat.cast_one]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrne : r ≠ 0 := hr.ne'
  have hρne : ρ ≠ 0 := hρ₀.ne'
  have hDR : maoiiTailDenomR ρ r ≠ 0 := (maoiiTailDenomR_pos hρ₀ hρ₁ hr.le).ne'
  have hDNR : maoiiTailDenomNR N ρ r ≠ 0 := (maoiiTailDenomNR_pos N hρ₀ hρ₁ hr.le).ne'
  have hexp : (n : ℕ) + 2 = ((n : ℕ) + 1) + 1 := by omega
  rw [hn_add, hn_cast, hexp, pow_succ (1 - r), pow_succ (1 - (N : ℝ) * r)]
  field_simp [hNne, hrne, hρne, hDR, hDNR]
  rw [maoiiTailDenomR_apply, maoiiTailDenomNR_apply]
  ring

/-- Causal long-run average MAoII cost under stationary threshold policy `thresholdPolicy n`
equals `(maoiiAvgCost N ρ r n : EReal)` from every initial state `j₀`. -/
theorem singleCausalLongRunAvg_maoiiCost_thresholdPolicy {N : ℕ} (hN : 2 ≤ N) {p r : ℝ}
    (hr : 0 < r) (hrp : r ≤ p) (hsum : p + ((N : ℝ) - 1) * r = 1) {ρ : ℝ} (hρ₀ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) (n j₀ : ℕ+) :
    singleCausalLongRunAvg ρ hρ₀.le hρ₁ (maoiiCost p r) 0
        (stationaryCausalPolicy (thresholdPolicy n)) j₀ =
      (maoiiAvgCost N ρ r n : EReal) := by
  rw [singleCausalLongRunAvg_thresholdPolicy hρ₀ hρ₁
      (abs_maoiiCost_le_linear hN hr hrp hsum) 0 n j₀,
    thresholdGain_apply, zero_mul, add_zero,
    thresholdSteadyAvgCost_maoiiCost hN hr hrp hsum hρ₀ hρ₁ n]

/-- Exact algebraic difference between the true average MAoII cost `maoiiAvgCost` and the printed
expression `maoiiAvgCostPaper`. -/
theorem maoiiAvgCost_sub_paper {N : ℕ} (hN : N ≠ 0) {ρ r : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hr : 0 < r) (n : ℕ+) :
    maoiiAvgCost N ρ r n - maoiiAvgCostPaper N ρ r n =
      -(ρ / thresholdStationaryDenom ρ n) *
        (((N : ℝ) - 1) * (1 - ρ) ^ 2 * (1 - (N : ℝ) * r) ^ ((n : ℕ) + 2) /
          ((N : ℝ) * maoiiTailDenomR ρ r * maoiiTailDenomNR N ρ r)) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hrne : r ≠ 0 := hr.ne'
  have hDen : thresholdStationaryDenom ρ n ≠ 0 := (thresholdStationaryDenom_pos hρ₀.le n).ne'
  have hDR : maoiiTailDenomR ρ r ≠ 0 := (maoiiTailDenomR_pos hρ₀ hρ₁ hr.le).ne'
  have hDNR : maoiiTailDenomNR N ρ r ≠ 0 := (maoiiTailDenomNR_pos N hρ₀ hρ₁ hr.le).ne'
  rw [maoiiAvgCost_apply, maoiiAvgCostPaper_apply]
  field_simp [hNne, hrne, hDen, hDR, hDNR]
  rw [maoiiTailDenomR_apply, maoiiTailDenomNR_apply]
  ring

/-- For `2 ≤ N`, `0 < ρ ≤ 1`, and `0 < r`, `maoiiAvgCost` and `maoiiAvgCostPaper` agree if and
only if either the channel is deterministic (`ρ = 1`) or the source transition has zero memory
(`N * r = 1`). -/
theorem maoiiAvgCost_eq_paper_iff {N : ℕ} (hN : 2 ≤ N) {ρ r : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hr : 0 < r) (n : ℕ+) :
    maoiiAvgCost N ρ r n = maoiiAvgCostPaper N ρ r n ↔ ρ = 1 ∨ (N : ℝ) * r = 1 := by
  rw [← sub_eq_zero, maoiiAvgCost_sub_paper (by omega) hρ₀ hρ₁ hr n]
  have hc1 : -(ρ / thresholdStationaryDenom ρ n) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero hρ₀.ne' (thresholdStationaryDenom_pos hρ₀.le n).ne')
  have hN1 : ((N : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hden : (N : ℝ) * maoiiTailDenomR ρ r * maoiiTailDenomNR N ρ r ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (maoiiTailDenomR_pos hρ₀ hρ₁ hr.le).ne') (maoiiTailDenomNR_pos N hρ₀ hρ₁ hr.le).ne'
  rw [mul_eq_zero, or_iff_right hc1, div_eq_zero_iff, or_iff_left hden, mul_eq_zero, mul_eq_zero,
    or_iff_right hN1, pow_eq_zero_iff two_ne_zero, pow_eq_zero_iff (by omega), sub_eq_zero,
    sub_eq_zero]
  exact or_congr eq_comm eq_comm

end AverageCost

/-! ### 3. Closed-Form MAoII Whittle Index, Monotonicity, and Ceiling -/

section WhittleIndex

/-- Repaired closed-form MAoII Whittle index expression at threshold state `n`, using
`ρ / (N * r * maoiiTailDenomNR N ρ r)` in the `(1 - N * r)^{n+2}` term. -/
noncomputable def maoiiWhittleExpr (N : ℕ) (ρ r : ℝ) (n : ℕ+) : ℝ :=
  (1 - r) ^ 2 * ρ / r ^ 2 - (1 - (N : ℝ) * r) ^ 2 * ρ / ((N : ℝ) * r) ^ 2 +
    (1 - (N : ℝ) * r) ^ ((n : ℕ) + 2) *
      ((n : ℝ) * ρ + 1 + ρ * (1 - (N : ℝ) * r) / ((N : ℝ) * r)) *
      (ρ / ((N : ℝ) * r * maoiiTailDenomNR N ρ r)) -
    (1 - r) ^ ((n : ℕ) + 2) * ((n : ℝ) * ρ + 1 + ρ * (1 - r) / r) *
      (ρ / (r * maoiiTailDenomR ρ r))

/-- Definitional formula for `maoiiWhittleExpr N ρ r`. -/
lemma maoiiWhittleExpr_def (N : ℕ) (ρ r : ℝ) :
    maoiiWhittleExpr N ρ r = fun n : ℕ+ ↦
      (1 - r) ^ 2 * ρ / r ^ 2 - (1 - (N : ℝ) * r) ^ 2 * ρ / ((N : ℝ) * r) ^ 2 +
        (1 - (N : ℝ) * r) ^ ((n : ℕ) + 2) *
          ((n : ℝ) * ρ + 1 + ρ * (1 - (N : ℝ) * r) / ((N : ℝ) * r)) *
          (ρ / ((N : ℝ) * r * maoiiTailDenomNR N ρ r)) -
        (1 - r) ^ ((n : ℕ) + 2) * ((n : ℝ) * ρ + 1 + ρ * (1 - r) / r) *
          (ρ / (r * maoiiTailDenomR ρ r)) := by rfl

/-- Pointwise evaluation formula for `maoiiWhittleExpr`. -/
@[simp, grind =]
lemma maoiiWhittleExpr_apply (N : ℕ) (ρ r : ℝ) (n : ℕ+) :
    maoiiWhittleExpr N ρ r n =
      (1 - r) ^ 2 * ρ / r ^ 2 - (1 - (N : ℝ) * r) ^ 2 * ρ / ((N : ℝ) * r) ^ 2 +
        (1 - (N : ℝ) * r) ^ ((n : ℕ) + 2) *
          ((n : ℝ) * ρ + 1 + ρ * (1 - (N : ℝ) * r) / ((N : ℝ) * r)) *
          (ρ / ((N : ℝ) * r * maoiiTailDenomNR N ρ r)) -
        (1 - r) ^ ((n : ℕ) + 2) * ((n : ℝ) * ρ + 1 + ρ * (1 - r) / r) *
          (ρ / (r * maoiiTailDenomR ρ r)) := by rfl

/-- Printed MAoII Whittle index expression from the source text, propagating the
`maoiiTailDenomR` denominator substitution from `maoiiAvgCostPaper`. -/
noncomputable def maoiiWhittleExprPaper (N : ℕ) (ρ r : ℝ) (n : ℕ+) : ℝ :=
  (1 - r) ^ 2 * ρ / r ^ 2 - (1 - (N : ℝ) * r) ^ 2 * ρ / ((N : ℝ) * r) ^ 2 +
    (1 - (N : ℝ) * r) ^ ((n : ℕ) + 2) *
      ((n : ℝ) * ρ + 1 + ρ * (1 - (N : ℝ) * r) / ((N : ℝ) * r)) *
      ((1 - (1 - ρ) * (1 + ((N : ℝ) - 1) * r)) / ((N : ℝ) * r * maoiiTailDenomR ρ r)) -
    (1 - r) ^ ((n : ℕ) + 2) * ((n : ℝ) * ρ + 1 + ρ * (1 - r) / r) *
      (ρ / (r * maoiiTailDenomR ρ r))

/-- Definitional formula for `maoiiWhittleExprPaper N ρ r`. -/
lemma maoiiWhittleExprPaper_def (N : ℕ) (ρ r : ℝ) :
    maoiiWhittleExprPaper N ρ r = fun n : ℕ+ ↦
      (1 - r) ^ 2 * ρ / r ^ 2 - (1 - (N : ℝ) * r) ^ 2 * ρ / ((N : ℝ) * r) ^ 2 +
        (1 - (N : ℝ) * r) ^ ((n : ℕ) + 2) *
          ((n : ℝ) * ρ + 1 + ρ * (1 - (N : ℝ) * r) / ((N : ℝ) * r)) *
          ((1 - (1 - ρ) * (1 + ((N : ℝ) - 1) * r)) / ((N : ℝ) * r * maoiiTailDenomR ρ r)) -
        (1 - r) ^ ((n : ℕ) + 2) * ((n : ℝ) * ρ + 1 + ρ * (1 - r) / r) *
          (ρ / (r * maoiiTailDenomR ρ r)) := by rfl

/-- Pointwise evaluation formula for `maoiiWhittleExprPaper`. -/
@[simp, grind =]
lemma maoiiWhittleExprPaper_apply (N : ℕ) (ρ r : ℝ) (n : ℕ+) :
    maoiiWhittleExprPaper N ρ r n =
      (1 - r) ^ 2 * ρ / r ^ 2 - (1 - (N : ℝ) * r) ^ 2 * ρ / ((N : ℝ) * r) ^ 2 +
        (1 - (N : ℝ) * r) ^ ((n : ℕ) + 2) *
          ((n : ℝ) * ρ + 1 + ρ * (1 - (N : ℝ) * r) / ((N : ℝ) * r)) *
          ((1 - (1 - ρ) * (1 + ((N : ℝ) - 1) * r)) / ((N : ℝ) * r * maoiiTailDenomR ρ r)) -
        (1 - r) ^ ((n : ℕ) + 2) * ((n : ℝ) * ρ + 1 + ρ * (1 - r) / r) *
          (ρ / (r * maoiiTailDenomR ρ r)) := by rfl

/-- Asymptotic ceiling `W_∞ = (1 - r)^2 * ρ / r^2 - (1 - N * r)^2 * ρ / (N * r)^2` of the MAoII
Whittle index as `n → ∞`. -/
noncomputable def maoiiWhittleLimit (N : ℕ) (ρ r : ℝ) : ℝ :=
  (1 - r) ^ 2 * ρ / r ^ 2 - (1 - (N : ℝ) * r) ^ 2 * ρ / ((N : ℝ) * r) ^ 2

/-- Definitional formula for `maoiiWhittleLimit N`. -/
lemma maoiiWhittleLimit_def (N : ℕ) :
    maoiiWhittleLimit N = fun ρ r ↦
      (1 - r) ^ 2 * ρ / r ^ 2 - (1 - (N : ℝ) * r) ^ 2 * ρ / ((N : ℝ) * r) ^ 2 := by rfl

/-- Pointwise evaluation formula for `maoiiWhittleLimit`. -/
@[simp, grind =]
lemma maoiiWhittleLimit_apply (N : ℕ) (ρ r : ℝ) :
    maoiiWhittleLimit N ρ r =
      (1 - r) ^ 2 * ρ / r ^ 2 - (1 - (N : ℝ) * r) ^ 2 * ρ / ((N : ℝ) * r) ^ 2 := by rfl

/-- Threshold intersection subsidy `thresholdIntersection (maoiiCost p r) ρ n` equals the
repaired closed-form MAoII Whittle expression `maoiiWhittleExpr N ρ r n`. -/
theorem thresholdIntersection_maoiiCost {N : ℕ} (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r)
    (hrp : r ≤ p) (hsum : p + ((N : ℝ) - 1) * r = 1) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (n : ℕ+) :
    thresholdIntersection (maoiiCost p r) ρ n = maoiiWhittleExpr N ρ r n := by
  rw [thresholdIntersection_eq hρ₀ hρ₁ (abs_maoiiCost_le_linear hN hr hrp hsum) n,
    thresholdTailSum_maoiiCost hN hr hrp hsum hρ₀ hρ₁ (n + 1),
    sum_range_maoiiCost (by omega) hr.ne' hsum (n : ℕ), maoiiWhittleExpr_apply]
  have hn1 : ((n + 1 : ℕ+) : ℕ) + 1 = (n : ℕ) + 2 := by rw [PNat.add_coe, PNat.val_ofNat]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrne : r ≠ 0 := hr.ne'
  have hρne : ρ ≠ 0 := hρ₀.ne'
  have hDR : maoiiTailDenomR ρ r ≠ 0 := (maoiiTailDenomR_pos hρ₀ hρ₁ hr.le).ne'
  have hDNR : maoiiTailDenomNR N ρ r ≠ 0 := (maoiiTailDenomNR_pos N hρ₀ hρ₁ hr.le).ne'
  rw [hn1]
  field_simp [hNne, hrne, hρne, hDR, hDNR]
  rw [maoiiTailDenomR_apply, maoiiTailDenomNR_apply]
  ring

/-- Exact algebraic difference between `maoiiWhittleExpr` and the printed expression
`maoiiWhittleExprPaper`. -/
theorem maoiiWhittleExpr_sub_paper {N : ℕ} (hN : N ≠ 0) {ρ r : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hr : 0 < r) (n : ℕ+) :
    maoiiWhittleExpr N ρ r n - maoiiWhittleExprPaper N ρ r n =
      (1 - (N : ℝ) * r) ^ ((n : ℕ) + 2) *
        ((n : ℝ) * ρ + 1 + ρ * (1 - (N : ℝ) * r) / ((N : ℝ) * r)) *
        (((N : ℝ) - 1) * (1 - ρ) ^ 2 * r /
          (maoiiTailDenomR ρ r * maoiiTailDenomNR N ρ r)) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hrne : r ≠ 0 := hr.ne'
  have hDR : maoiiTailDenomR ρ r ≠ 0 := (maoiiTailDenomR_pos hρ₀ hρ₁ hr.le).ne'
  have hDNR : maoiiTailDenomNR N ρ r ≠ 0 := (maoiiTailDenomNR_pos N hρ₀ hρ₁ hr.le).ne'
  rw [maoiiWhittleExpr_apply, maoiiWhittleExprPaper_apply]
  field_simp [hNne, hrne, hDR, hDNR]
  rw [maoiiTailDenomR_apply, maoiiTailDenomNR_apply]
  ring

/-- For `2 ≤ N`, `0 < ρ ≤ 1`, and `0 < r`, `maoiiWhittleExpr` and `maoiiWhittleExprPaper` agree
if and only if `ρ = 1` or `N * r = 1`. -/
theorem maoiiWhittleExpr_eq_paper_iff {N : ℕ} (hN : 2 ≤ N) {ρ r : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hr : 0 < r) (n : ℕ+) :
    maoiiWhittleExpr N ρ r n = maoiiWhittleExprPaper N ρ r n ↔ ρ = 1 ∨ (N : ℝ) * r = 1 := by
  rw [← sub_eq_zero, maoiiWhittleExpr_sub_paper (by omega) hρ₀ hρ₁ hr n]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNr_pos : 0 < (N : ℝ) * r := mul_pos hNpos hr
  have hfac_pos : 0 < (n : ℝ) * ρ + 1 + ρ * (1 - (N : ℝ) * r) / ((N : ℝ) * r) := by
    have hrew : 1 + ρ * (1 - (N : ℝ) * r) / ((N : ℝ) * r) =
        maoiiTailDenomNR N ρ r / ((N : ℝ) * r) := by
      rw [maoiiTailDenomNR_apply]
      field_simp [hNr_pos.ne']
      ring
    have hnρ : 0 < (n : ℝ) * ρ := mul_pos (Nat.cast_pos.mpr n.pos) hρ₀
    have hdiv : 0 < maoiiTailDenomNR N ρ r / ((N : ℝ) * r) :=
      div_pos (maoiiTailDenomNR_pos N hρ₀ hρ₁ hr.le) hNr_pos
    linarith
  have hN1 : ((N : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hden : maoiiTailDenomR ρ r * maoiiTailDenomNR N ρ r ≠ 0 :=
    mul_ne_zero (maoiiTailDenomR_pos hρ₀ hρ₁ hr.le).ne'
      (maoiiTailDenomNR_pos N hρ₀ hρ₁ hr.le).ne'
  rw [mul_eq_zero, mul_eq_zero, or_iff_left hfac_pos.ne', div_eq_zero_iff, or_iff_left hden,
    mul_eq_zero, or_iff_left hr.ne', mul_eq_zero, or_iff_right hN1,
    pow_eq_zero_iff (by omega), pow_eq_zero_iff two_ne_zero, sub_eq_zero, sub_eq_zero, or_comm]
  exact or_congr eq_comm eq_comm

/-- Exact consecutive step difference `maoiiWhittleExpr N ρ r (n + 1) - maoiiWhittleExpr N ρ r n`.
-/
theorem maoiiWhittleExpr_succ_sub {N : ℕ} (hN : N ≠ 0) {ρ r : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hr : 0 < r) (n : ℕ+) :
    maoiiWhittleExpr N ρ r (n + 1) - maoiiWhittleExpr N ρ r n =
      ρ * ((n : ℝ) * ρ + 1) *
        ((1 - r) ^ ((n : ℕ) + 2) / maoiiTailDenomR ρ r -
          (1 - (N : ℝ) * r) ^ ((n : ℕ) + 2) / maoiiTailDenomNR N ρ r) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hrne : r ≠ 0 := hr.ne'
  have hDR : maoiiTailDenomR ρ r ≠ 0 := (maoiiTailDenomR_pos hρ₀ hρ₁ hr.le).ne'
  have hDNR : maoiiTailDenomNR N ρ r ≠ 0 := (maoiiTailDenomNR_pos N hρ₀ hρ₁ hr.le).ne'
  have hn_coe : ((n + 1 : ℕ+) : ℕ) + 2 = ((n : ℕ) + 2) + 1 := by
    rw [PNat.add_coe, PNat.val_ofNat, Nat.add_right_comm]
  have hn_cast : ((n + 1 : ℕ+) : ℝ) = (n : ℝ) + 1 := by simp
  rw [maoiiWhittleExpr_apply, maoiiWhittleExpr_apply, hn_coe, hn_cast,
    pow_succ (1 - r), pow_succ (1 - (N : ℝ) * r)]
  field_simp [hNne, hrne, hDR, hDNR]
  rw [maoiiTailDenomR_apply, maoiiTailDenomNR_apply]
  ring

/-- Strict positivity `0 < maoiiWhittleExpr N ρ r n` under `2 ≤ N`, `0 < ρ ≤ 1`, `0 < r`, and
`N * r ≤ 1`. -/
theorem maoiiWhittleExpr_pos {N : ℕ} (hN : 2 ≤ N) {ρ r : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hr : 0 < r) (hNr : (N : ℝ) * r ≤ 1) (n : ℕ+) :
    0 < maoiiWhittleExpr N ρ r n := by
  let p : ℝ := 1 - ((N : ℝ) - 1) * r
  have hrp : r ≤ p := by dsimp [p]; linarith
  have hsum : p + ((N : ℝ) - 1) * r = 1 := by dsimp [p]; ring
  rw [← thresholdIntersection_maoiiCost hN hr hrp hsum hρ₀ hρ₁ n]
  exact thresholdIntersection_pos (strictMono_maoiiCost hN hr hrp hsum) hρ₀ hρ₁
    (abs_maoiiCost_le_linear hN hr hrp hsum) n

/-- Strict monotonicity of `maoiiWhittleExpr N ρ r` in the threshold `n`. -/
theorem strictMono_maoiiWhittleExpr {N : ℕ} (hN : 2 ≤ N) {ρ r : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hr : 0 < r) (hNr : (N : ℝ) * r ≤ 1) :
    StrictMono (maoiiWhittleExpr N ρ r) := by
  let p : ℝ := 1 - ((N : ℝ) - 1) * r
  have hrp : r ≤ p := by dsimp [p]; linarith
  have hsum : p + ((N : ℝ) - 1) * r = 1 := by dsimp [p]; ring
  have hfun : maoiiWhittleExpr N ρ r = thresholdIntersection (maoiiCost p r) ρ :=
    funext fun n ↦ (thresholdIntersection_maoiiCost hN hr hrp hsum hρ₀ hρ₁ n).symm
  rw [hfun]
  exact strictMono_thresholdIntersection (strictMono_maoiiCost hN hr hrp hsum) hρ₀ hρ₁
    (abs_maoiiCost_le_linear hN hr hrp hsum)

private lemma tendsto_pow_add_two_mul_affine {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (a b : ℝ) :
    Tendsto (fun k : ℕ ↦ q ^ (k + 2) * ((k : ℝ) * a + b)) atTop (𝓝 0) := by
  have hnorm : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hq₀]
    exact hq₁
  have hlin : Tendsto (fun k : ℕ ↦ (k : ℝ) * q ^ k) atTop (𝓝 0) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.tendsto_atTop_zero
  have hpow : Tendsto (fun k : ℕ ↦ q ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁
  have hcomb : Tendsto
      (fun k : ℕ ↦ (q ^ 2 * a) * ((k : ℝ) * q ^ k) + (q ^ 2 * b) * q ^ k) atTop (𝓝 0) := by
    simpa using (hlin.const_mul (q ^ 2 * a)).add (hpow.const_mul (q ^ 2 * b))
  refine hcomb.congr fun k ↦ ?_
  rw [pow_add]
  ring

/-- Asymptotic convergence `lim_{n → ∞} maoiiWhittleExpr N ρ r n = maoiiWhittleLimit N ρ r`. -/
theorem tendsto_maoiiWhittleExpr {N : ℕ} (hN : 2 ≤ N) {ρ r : ℝ} (hr : 0 < r)
    (hNr : (N : ℝ) * r ≤ 1) :
    Tendsto (maoiiWhittleExpr N ρ r) atTop (𝓝 (maoiiWhittleLimit N ρ r)) := by
  have ⟨hNr0, hNr_lt, h1r0, h1r1⟩ := nr_param_bounds hN hr hNr
  have hNr1 : 1 - (N : ℝ) * r < 1 := hNr_lt.trans h1r1
  let g : ℕ → ℝ := fun k ↦
    (1 - r) ^ 2 * ρ / r ^ 2 - (1 - (N : ℝ) * r) ^ 2 * ρ / ((N : ℝ) * r) ^ 2 +
      (1 - (N : ℝ) * r) ^ (k + 2) *
        ((k : ℝ) * ρ + 1 + ρ * (1 - (N : ℝ) * r) / ((N : ℝ) * r)) *
        (ρ / ((N : ℝ) * r * maoiiTailDenomNR N ρ r)) -
      (1 - r) ^ (k + 2) * ((k : ℝ) * ρ + 1 + ρ * (1 - r) / r) *
        (ρ / (r * maoiiTailDenomR ρ r))
  have hfun : maoiiWhittleExpr N ρ r = fun n : ℕ+ ↦ g (n : ℕ) :=
    funext fun n ↦ maoiiWhittleExpr_apply N ρ r n
  have hnat : Tendsto g atTop (𝓝 (maoiiWhittleLimit N ρ r)) := by
    have ht1 := (tendsto_pow_add_two_mul_affine hNr0 hNr1 ρ
      (1 + ρ * (1 - (N : ℝ) * r) / ((N : ℝ) * r))).mul_const
      (ρ / ((N : ℝ) * r * maoiiTailDenomNR N ρ r))
    have ht2 := (tendsto_pow_add_two_mul_affine h1r0.le h1r1 ρ
      (1 + ρ * (1 - r) / r)).mul_const (ρ / (r * maoiiTailDenomR ρ r))
    have h0 := ((tendsto_const_nhds (x := maoiiWhittleLimit N ρ r)).add ht1).sub ht2
    simp only [zero_mul, add_zero, sub_zero] at h0
    exact h0.congr fun k ↦ by dsimp [g]; rw [maoiiWhittleLimit_apply]; ring
  rw [hfun]
  exact PNat.tendsto_comp_val_iff.mpr hnat

/-- Strict ceiling bound `maoiiWhittleExpr N ρ r n < maoiiWhittleLimit N ρ r` for every `n : ℕ+`.
-/
theorem maoiiWhittleExpr_lt_limit {N : ℕ} (hN : 2 ≤ N) {ρ r : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hr : 0 < r) (hNr : (N : ℝ) * r ≤ 1) (n : ℕ+) :
    maoiiWhittleExpr N ρ r n < maoiiWhittleLimit N ρ r := by
  have hmono := strictMono_maoiiWhittleExpr hN hρ₀ hρ₁ hr hNr
  have hlt : maoiiWhittleExpr N ρ r n < maoiiWhittleExpr N ρ r (n + 1) :=
    hmono (show n < n + 1 by change (n : ℕ) < (n : ℕ) + 1; omega)
  exact hlt.trans_le
    (hmono.monotone.ge_of_tendsto (tendsto_maoiiWhittleExpr hN hr hNr) (n + 1))

/-- Strict positivity `0 < maoiiWhittleLimit N ρ r` of the asymptotic Whittle ceiling. -/
theorem maoiiWhittleLimit_pos {N : ℕ} (hN : 2 ≤ N) {ρ r : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hr : 0 < r) (hNr : (N : ℝ) * r ≤ 1) :
    0 < maoiiWhittleLimit N ρ r :=
  (maoiiWhittleExpr_pos hN hρ₀ hρ₁ hr hNr 1).trans
    (maoiiWhittleExpr_lt_limit hN hρ₀ hρ₁ hr hNr 1)

end WhittleIndex

/-! ### 4. Monotonicity, Asymptotic Limit, and Strict Upper Bound for Average MAoII Cost -/

section AverageCostAsymptotics

/-- Strict monotonicity of `maoiiAvgCost N ρ r` in the threshold `n`. -/
theorem strictMono_maoiiAvgCost {N : ℕ} (hN : 2 ≤ N) {ρ r : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hr : 0 < r) (hNr : (N : ℝ) * r ≤ 1) :
    StrictMono (maoiiAvgCost N ρ r) := by
  let p : ℝ := 1 - ((N : ℝ) - 1) * r
  have hrp : r ≤ p := by dsimp [p]; linarith
  have hsum : p + ((N : ℝ) - 1) * r = 1 := by dsimp [p]; ring
  have hstep : ∀ n : ℕ+, maoiiAvgCost N ρ r n < maoiiAvgCost N ρ r (n + 1) := fun n ↦ by
    have hW := maoiiWhittleExpr_pos hN hρ₀ hρ₁ hr hNr n
    rw [← thresholdIntersection_maoiiCost hN hr hrp hsum hρ₀ hρ₁ n, thresholdIntersection_apply,
      thresholdSteadyAvgCost_maoiiCost hN hr hrp hsum hρ₀ hρ₁ (n + 1),
      thresholdSteadyAvgCost_maoiiCost hN hr hrp hsum hρ₀ hρ₁ n] at hW
    have hd : 0 < thresholdActiveAvg ρ n - thresholdActiveAvg ρ (n + 1) :=
      sub_pos.mpr (strictAnti_thresholdActiveAvg hρ₀
        (show n < n + 1 by change (n : ℕ) < (n : ℕ) + 1; omega))
    exact sub_pos.mp ((div_pos_iff_of_pos_right hd).mp hW)
  have hnat : StrictMono fun k : ℕ ↦ maoiiAvgCost N ρ r ⟨k + 1, Nat.succ_pos k⟩ :=
    strictMono_nat_of_lt_succ fun k ↦ hstep ⟨k + 1, Nat.succ_pos k⟩
  intro a b hab
  have ha : a = ⟨(a : ℕ) - 1 + 1, Nat.succ_pos _⟩ :=
    Subtype.ext (by change (a : ℕ) = (a : ℕ) - 1 + 1; have := a.pos; omega)
  have hb : b = ⟨(b : ℕ) - 1 + 1, Nat.succ_pos _⟩ :=
    Subtype.ext (by change (b : ℕ) = (b : ℕ) - 1 + 1; have := b.pos; omega)
  rw [ha, hb]
  exact hnat (by have : (a : ℕ) < (b : ℕ) := hab; have := a.pos; omega)

/-- Asymptotic convergence `lim_{n → ∞} maoiiAvgCost N ρ r n = maoiiCostLimit N r`. -/
theorem tendsto_maoiiAvgCost {N : ℕ} (hN : 2 ≤ N) {ρ r : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hr : 0 < r) (hNr : (N : ℝ) * r ≤ 1) :
    Tendsto (maoiiAvgCost N ρ r) atTop (𝓝 (maoiiCostLimit N r)) := by
  have ⟨hNr0, hNr_lt, h1r0, h1r1⟩ := nr_param_bounds hN hr hNr
  have hNr1 : 1 - (N : ℝ) * r < 1 := hNr_lt.trans h1r1
  let den : ℕ → ℝ := fun k ↦ (k : ℝ) * ρ + (1 - ρ)
  let rem : ℕ → ℝ := fun k ↦
    -(1 - (N : ℝ) * r) ^ (k + 2) / ((N : ℝ) * r) ^ 2 + (1 - r) ^ (k + 2) / r ^ 2 +
      (1 - ρ) * (1 - (N : ℝ) * r) ^ (k + 2) / ((N : ℝ) * r * maoiiTailDenomNR N ρ r) -
      (1 - ρ) * (1 - r) ^ (k + 2) / (r * maoiiTailDenomR ρ r) + maoiiAvgConst N ρ r
  let g : ℕ → ℝ := fun k ↦
    ((ρ * (k : ℝ)) / den k) * (((N : ℝ) - 1) / ((N : ℝ) * r)) + (ρ / den k) * rem k
  have hfun : maoiiAvgCost N ρ r = fun n : ℕ+ ↦ g (n : ℕ) := by
    funext n
    have hden_eq : thresholdStationaryDenom ρ n = den (n : ℕ) := by
      rw [thresholdStationaryDenom_def]; dsimp [den]; ring
    rw [maoiiAvgCost_apply, hden_eq]
    dsimp [g, den, rem]
    ring
  have hden_atTop : Tendsto den atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hρ₀).atTop_add (tendsto_const_nhds (x := 1 - ρ))
  have hinv : Tendsto (fun k : ℕ ↦ ρ / den k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden_atTop
  have hratio : Tendsto (fun k : ℕ ↦ (ρ * (k : ℝ)) / den k) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ ↦ 1 - (1 - ρ) / den k) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden_atTop)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hden_pos : 0 < den k := by dsimp [den]; nlinarith
    dsimp [den]
    field_simp [hden_pos.ne']
    ring
  have hpowNR : Tendsto (fun k : ℕ ↦ (1 - (N : ℝ) * r) ^ (k + 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hNr0 hNr1).comp (tendsto_add_atTop_nat 2)
  have hpowR : Tendsto (fun k : ℕ ↦ (1 - r) ^ (k + 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one h1r0.le h1r1).comp (tendsto_add_atTop_nat 2)
  have hrem : Tendsto rem atTop (𝓝 (maoiiAvgConst N ρ r)) := by
    have ht1 : Tendsto (fun k : ℕ ↦ -(1 - (N : ℝ) * r) ^ (k + 2) / ((N : ℝ) * r) ^ 2)
        atTop (𝓝 0) := by simpa using hpowNR.neg.div_const (((N : ℝ) * r) ^ 2)
    have ht2 : Tendsto (fun k : ℕ ↦ (1 - r) ^ (k + 2) / r ^ 2) atTop (𝓝 0) := by
      simpa using hpowR.div_const (r ^ 2)
    have ht3 : Tendsto (fun k : ℕ ↦ (1 - ρ) * (1 - (N : ℝ) * r) ^ (k + 2) /
        ((N : ℝ) * r * maoiiTailDenomNR N ρ r)) atTop (𝓝 0) := by
      simpa using (hpowNR.const_mul (1 - ρ)).div_const ((N : ℝ) * r * maoiiTailDenomNR N ρ r)
    have ht4 : Tendsto (fun k : ℕ ↦ (1 - ρ) * (1 - r) ^ (k + 2) /
        (r * maoiiTailDenomR ρ r)) atTop (𝓝 0) := by
      simpa using (hpowR.const_mul (1 - ρ)).div_const (r * maoiiTailDenomR ρ r)
    simpa [rem] using (((ht1.add ht2).add ht3).sub ht4).add tendsto_const_nhds
  have hnat : Tendsto g atTop (𝓝 (maoiiCostLimit N r)) := by
    rw [maoiiCostLimit_def]
    simpa [g] using (hratio.mul_const (((N : ℝ) - 1) / ((N : ℝ) * r))).add (hinv.mul hrem)
  rw [hfun]
  exact PNat.tendsto_comp_val_iff.mpr hnat

/-- Strict upper bound `maoiiAvgCost N ρ r n < maoiiCostLimit N r` for every `n : ℕ+`. -/
theorem maoiiAvgCost_lt_limit {N : ℕ} (hN : 2 ≤ N) {ρ r : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hr : 0 < r) (hNr : (N : ℝ) * r ≤ 1) (n : ℕ+) :
    maoiiAvgCost N ρ r n < maoiiCostLimit N r := by
  have hmono := strictMono_maoiiAvgCost hN hρ₀ hρ₁ hr hNr
  have hlt : maoiiAvgCost N ρ r n < maoiiAvgCost N ρ r (n + 1) :=
    hmono (show n < n + 1 by change (n : ℕ) < (n : ℕ) + 1; omega)
  exact hlt.trans_le
    (hmono.monotone.ge_of_tendsto (tendsto_maoiiAvgCost hN hρ₀ hρ₁ hr hNr) (n + 1))

end AverageCostAsymptotics

end Papers.arxiv_2102_03245

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janavi Bhalala and B. Veena S. N. Rao,
   "Neural solver for sixth-order ordinary differential equations", arXiv:2509.11541 (v1),
   https://arxiv.org/abs/2509.11541. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LidstoneBVP
public import Papers.arxiv_2509_11541.Architecture

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases

/-!
# Section 3 Benchmark Sixth-Order BVPs, Quantitative Stability, and Table Audits

This module formalizes the Section 3 numerical benchmark boundary value problems (Examples 1 and 2),
their analytical solutions, uniqueness and quantitative residual-boundary stability theorems, and
machine-checked decimal audits of Tables 1 and 2 from `arXiv:2509.11541v1`:

1. **11-point benchmark evaluation grid and exponential Taylor enclosures**: the uniform grid
   `Papers.arxiv_2509_11541.benchmarkGrid` ($x_k = k / 10$ for $k \in \{0, \dots, 10\}$) on
   $[0, 1]$ used in Tables 1 and 2, its endpoint and strict-monotonicity properties, and a sharp
   degree-11 rational Taylor enclosure for $\exp(x_k)$ with remainder below $3 \times 10^{-9}$.
2. **Example 1 (linear sixth-order BVP, endpoint audit, uniqueness, stability, and Table 1)**:
   the differential operator $y^{(6)} - y = -6 e^x$, exact smoothness and closed-form $k$-th
   iterated derivative $(1 - k - x) e^x$ of $y(x) = (1 - x) e^x$, refutation of the printed left
   endpoint value $y(0) = 0$ (which yields unit boundary loss $\mathcal{L}_b = 1$ on $y$), global
   uniqueness of the repaired BVP ($y(0) = 1$) on $[0, 1]$, quantitative residual-boundary error
   transfer $|y_{\mathrm{hat}}(x) - y(x)| \le (584 \sqrt{\mathcal{L}_b} + R) / 511$ specialized to
   every 49-parameter `[1, 16, 1]` network `evalParamSolverFFNN θ`, and 8-decimal verification of
   all 11 rows of Table 1 together with $\mathrm{MAE} \le \mathrm{RMSE} \le \mathrm{MaxAE} <
   1.5 \times 10^{-4}$.
3. **Example 2 (nonlinear sixth-order BVP, dissipative uniqueness, stability, and Table 2)**:
   the nonlinear operator $y^{(6)} - e^{-x} y^2 = 0$, proof of non-affinity in $y$, verification
   and zero collocation loss of $y(x) = e^x$, arbitrary-amplitude global uniqueness on $[0, 1]$
   under $u(x) + e^x \ge 0$ (in particular for all nonnegative solutions $u \ge 0$) via the
   sixth-order Lidstone Green identity, contractive quantitative error transfer
   $|y_{\mathrm{hat}}(x) - e^x| \le (584 \sqrt{\mathcal{L}_b} + R) / (512 - M)$ specialized to
   `evalParamSolverFFNN θ` (with non-constant `[1, 16, 1]` subcritical witness `M = 19 < 512`),
   and 8-decimal verification of all 11 rows of Table 2 together with
   $\mathrm{MAE} \le \mathrm{RMSE} \le \mathrm{MaxAE} < 8.3 \times 10^{-3}$.

## Main declarations

- **Benchmark evaluation grid and exponential enclosures**:
  `Papers.arxiv_2509_11541.benchmarkGrid`, `Papers.arxiv_2509_11541.benchmarkGrid_def`,
  `Papers.arxiv_2509_11541.benchmarkGrid_apply`, `Papers.arxiv_2509_11541.benchmarkGrid_zero`,
  `Papers.arxiv_2509_11541.benchmarkGrid_last`,
  `Papers.arxiv_2509_11541.benchmarkGrid_mem_Icc`,
  `Papers.arxiv_2509_11541.strictMono_benchmarkGrid`,
  `Papers.arxiv_2509_11541.injective_benchmarkGrid`,
  `Papers.arxiv_2509_11541.abs_exp_benchmarkGrid_sub_taylor_le`.
- **Example 1 linear BVP, printed-BC refutation, repaired uniqueness, and stability**:
  `Papers.arxiv_2509_11541.example1Op`, `Papers.arxiv_2509_11541.example1RHS`,
  `Papers.arxiv_2509_11541.example1Exact`, `Papers.arxiv_2509_11541.contDiff_example1Exact`,
  `Papers.arxiv_2509_11541.iteratedDeriv_example1Exact`,
  `Papers.arxiv_2509_11541.isSixthOrderODESolutionOn_example1Exact`,
  `Papers.arxiv_2509_11541.example1PrintedBC`, `Papers.arxiv_2509_11541.example1Exact_zero`,
  `Papers.arxiv_2509_11541.not_matchesLidstoneValues_example1PrintedBC`,
  `Papers.arxiv_2509_11541.not_isSixthOrderBVPSolution_example1_printed`,
  `Papers.arxiv_2509_11541.lidstoneBoundaryLoss_example1_printed`,
  `Papers.arxiv_2509_11541.totalLossSum_example1_printed`,
  `Papers.arxiv_2509_11541.example1RepairedBC`,
  `Papers.arxiv_2509_11541.isSixthOrderBVPSolution_example1Exact`,
  `Papers.arxiv_2509_11541.eqOn_example1Exact_of_isSixthOrderBVPSolution`,
  `Papers.arxiv_2509_11541.totalLossSum_example1Exact_eq_zero`,
  `Papers.arxiv_2509_11541.totalLossSq_example1Exact_eq_zero`,
  `Papers.arxiv_2509_11541.abs_sub_example1Exact_le`,
  `Papers.arxiv_2509_11541.abs_evalParamSolverFFNN_sub_example1Exact_le`.
- **Table 1 decimal audit**:
  `Papers.arxiv_2509_11541.table1Analytical`, `Papers.arxiv_2509_11541.table1Numerical`,
  `Papers.arxiv_2509_11541.table1ReportedError`,
  `Papers.arxiv_2509_11541.table1_left_endpoint_eq_one`,
  `Papers.arxiv_2509_11541.table1_right_endpoint_eq_zero`,
  `Papers.arxiv_2509_11541.abs_table1Analytical_sub_example1Exact_lt`,
  `Papers.arxiv_2509_11541.abs_table1ReportedError_sub_lt`,
  `Papers.arxiv_2509_11541.table1_error_hierarchy_and_bound`.
- **Example 2 nonlinear BVP, dissipative uniqueness, and stability**:
  `Papers.arxiv_2509_11541.example2Op`, `Papers.arxiv_2509_11541.example2RHS`,
  `Papers.arxiv_2509_11541.example2BC`, `Papers.arxiv_2509_11541.example2Exact`,
  `Papers.arxiv_2509_11541.not_affine_example2Op`,
  `Papers.arxiv_2509_11541.isSixthOrderBVPSolution_example2Exact`,
  `Papers.arxiv_2509_11541.totalLossSum_example2Exact_eq_zero`,
  `Papers.arxiv_2509_11541.totalLossSq_example2Exact_eq_zero`,
  `Papers.arxiv_2509_11541.eqOn_example2Exact_of_isSixthOrderBVPSolution_nonnegSum`,
  `Papers.arxiv_2509_11541.eqOn_example2Exact_of_isSixthOrderBVPSolution_nonneg`,
  `Papers.arxiv_2509_11541.abs_sub_example2Exact_le`,
  `Papers.arxiv_2509_11541.abs_evalParamSolverFFNN_sub_example2Exact_le`,
  `Papers.arxiv_2509_11541.abs_exp_neg_mul_nontrivialSolverFFNN_add_exp_le`.
- **Table 2 decimal audit**:
  `Papers.arxiv_2509_11541.table2Analytical`, `Papers.arxiv_2509_11541.table2Numerical`,
  `Papers.arxiv_2509_11541.table2ReportedError`,
  `Papers.arxiv_2509_11541.table2_left_endpoint_discrepancy`,
  `Papers.arxiv_2509_11541.antitone_table2ReportedError`,
  `Papers.arxiv_2509_11541.abs_table2Analytical_sub_example2Exact_lt`,
  `Papers.arxiv_2509_11541.abs_table2ReportedError_sub_lt`,
  `Papers.arxiv_2509_11541.table2_error_hierarchy_and_bound`.

## Source correspondence

From `draft-HO-ODE.tex`:

- Section 3, Example 1, lines 329–349: `example1Op`, `example1RHS`, `example1Exact`,
  `example1PrintedBC`, `example1RepairedBC`, `iteratedDeriv_example1Exact`,
  `isSixthOrderODESolutionOn_example1Exact`, `not_matchesLidstoneValues_example1PrintedBC`,
  `not_isSixthOrderBVPSolution_example1_printed`, `lidstoneBoundaryLoss_example1_printed`,
  `isSixthOrderBVPSolution_example1Exact`, `eqOn_example1Exact_of_isSixthOrderBVPSolution`,
  `totalLossSum_example1Exact_eq_zero`, `abs_sub_example1Exact_le`,
  `abs_evalParamSolverFFNN_sub_example1Exact_le`.
- Section 3, Table 1, lines 352–373: `benchmarkGrid`,
  `table1Analytical`, `table1Numerical`, `table1ReportedError`, `table1_left_endpoint_eq_one`,
  `abs_table1Analytical_sub_example1Exact_lt`, `abs_table1ReportedError_sub_lt`,
  `table1_error_hierarchy_and_bound`.
- Section 3, Example 2, lines 386–406: `example2Op`, `example2RHS`, `example2BC`, `example2Exact`,
  `not_affine_example2Op`, `isSixthOrderBVPSolution_example2Exact`,
  `totalLossSum_example2Exact_eq_zero`,
  `eqOn_example2Exact_of_isSixthOrderBVPSolution_nonnegSum`,
  `eqOn_example2Exact_of_isSixthOrderBVPSolution_nonneg`, `abs_sub_example2Exact_le`,
  `abs_evalParamSolverFFNN_sub_example2Exact_le`.
- Section 3, Table 2, lines 409–430: `table2Analytical`,
  `table2Numerical`, `table2ReportedError`, `table2_left_endpoint_discrepancy`,
  `antitone_table2ReportedError`, `abs_table2Analytical_sub_example2Exact_lt`,
  `abs_table2ReportedError_sub_lt`, `table2_error_hierarchy_and_bound`.

## Formalization Notes

- **Example 1 left boundary value (`draft-HO-ODE.tex`, lines 335, 344, and 360)**: Equation (12b)
  prints the boundary value `y(0) = 0` and the unnumbered display on line 344 writes the first
  boundary penalty term as `(\widehat{y}(0))^2`, whereas the stated analytical solution
  `y(x) = (1 - x) e^x` satisfies `y(0) = 1` and Table 1 (`\label{tab:solution_comparison}`,
  line 360) reports `Analytical = 1.00000000`, `Numerical = 1.00000000`, `Error = 0.00000000` at
  `x = 0.0` (matching the Wazwaz 2001 benchmark `y(0) = 1`). Both the printed boundary tuple
  `example1PrintedBC` (refuted on `example1Exact` in `not_isSixthOrderBVPSolution_example1_printed`
  with residual `lidstoneBoundaryLoss_example1_printed = 1`) and the repaired boundary tuple
  `example1RepairedBC` (`y(0) = 1`, verified in `isSixthOrderBVPSolution_example1Exact`) are
  formalized explicitly.
- **Example 2 introductory prose and boundary penalty display (`draft-HO-ODE.tex`, lines 387 and
  401)**: Line 387 refers to Example 2 as a "linear, sixth-order boundary value problem" (whereas
  Section 3 line 311 and Section 4 line 444 describe the two benchmarks as one linear and one
  nonlinear, and Eq. (13a) `y^{(6)}(x) - e^{-x} y^2(x) = 0` is quadratic in `y`, proved non-affine
  in `not_affine_example2Op`). In addition, the unnumbered boundary loss display on line 401 omits
  `1` in `\left(\widehat{y}^{(4)}(0) - \right)^2`; `example2BC` uses `y^{(4)}(0) = 1` as stated in
  Eq. (13b) on line 392.
-/

@[expose] public section

namespace Papers.arxiv_2509_11541

/-! ### 1. 11-Point Benchmark Evaluation Grid and Sharp Exponential Enclosures -/

section BenchmarkGridAndExpBounds

/-- Uniform 11-point evaluation grid `x_k = k / 10` (`k ∈ Fin 11`) on `[0, 1]` used in Tables 1
and 2. -/
noncomputable def benchmarkGrid (k : Fin 11) : ℝ :=
  (k : ℝ) / 10

/-- Definitional formula for `Papers.arxiv_2509_11541.benchmarkGrid`. -/
lemma benchmarkGrid_def : benchmarkGrid = fun k : Fin 11 ↦ (k : ℝ) / 10 := rfl

@[simp, grind =]
lemma benchmarkGrid_apply (k : Fin 11) : benchmarkGrid k = (k : ℝ) / 10 := rfl

/-- Left endpoint of `benchmarkGrid`: `benchmarkGrid 0 = 0`. -/
theorem benchmarkGrid_zero : benchmarkGrid 0 = 0 := by
  simp

/-- Right endpoint of `benchmarkGrid`: `benchmarkGrid (Fin.last 10) = 1`. -/
theorem benchmarkGrid_last : benchmarkGrid (Fin.last 10) = 1 := by
  norm_num [benchmarkGrid_apply, Fin.last]

/-- Every evaluation node `benchmarkGrid k` (`k : Fin 11`) belongs to `[0, 1]`. -/
theorem benchmarkGrid_mem_Icc (k : Fin 11) : benchmarkGrid k ∈ Set.Icc 0 1 := by
  rw [benchmarkGrid_apply, Set.mem_Icc]
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k.1
  have hk10 : (k : ℝ) ≤ 10 := by exact_mod_cast Nat.le_of_lt_succ k.2
  constructor <;> linarith

/-- `benchmarkGrid` is strictly increasing across the 11 evaluation nodes. -/
theorem strictMono_benchmarkGrid : StrictMono benchmarkGrid := by
  intro i j hij
  rw [benchmarkGrid_apply, benchmarkGrid_apply]
  have hlt : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  linarith

/-- `benchmarkGrid` is injective on `Fin 11`. -/
theorem injective_benchmarkGrid : Function.Injective benchmarkGrid :=
  strictMono_benchmarkGrid.injective

private lemma sum_range_twelve_exp_eq (x : ℝ) :
    (∑ m ∈ Finset.range 12, x ^ m / (m.factorial : ℝ)) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
        x ^ 6 / 720 + x ^ 7 / 5040 + x ^ 8 / 40320 + x ^ 9 / 362880 +
        x ^ 10 / 3628800 + x ^ 11 / 39916800 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  norm_num

private lemma abs_exp_sub_poly12_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
      x ^ 6 / 720 + x ^ 7 / 5040 + x ^ 8 / 40320 + x ^ 9 / 362880 +
      x ^ 10 / 3628800 + x ^ 11 / 39916800)| ≤
      x ^ 12 * (13 / 5748019200) := by
  have habs : |x| ≤ 1 := abs_le.mpr ⟨by linarith, hx1⟩
  have hb := Real.exp_bound habs (n := 12) (by decide)
  rw [sum_range_twelve_exp_eq, abs_of_nonneg hx0] at hb
  refine hb.trans_eq ?_
  norm_num [Nat.factorial]

/-- Sharp rational degree-11 Taylor enclosure for `Real.exp (benchmarkGrid k)` across all `11`
nodes `k : Fin 11`, with uniform remainder at most `(k / 10) ^ 12 * (13 / 5748019200) < 3 × 10⁻⁹`.
-/
theorem abs_exp_benchmarkGrid_sub_taylor_le (k : Fin 11) :
    |Real.exp (benchmarkGrid k) - ∑ m ∈ Finset.range 12,
      benchmarkGrid k ^ m / (m.factorial : ℝ)| ≤
      benchmarkGrid k ^ 12 * (13 / 5748019200) ∧
    benchmarkGrid k ^ 12 * (13 / 5748019200) < 3 / 1000000000 := by
  have hx := benchmarkGrid_mem_Icc k
  refine ⟨?_, ?_⟩
  · rw [sum_range_twelve_exp_eq]
    exact abs_exp_sub_poly12_le hx.1 hx.2
  · have hpow : benchmarkGrid k ^ 12 ≤ 1 := pow_le_one₀ hx.1 hx.2
    linarith

private lemma abs_sub_exp_lt_of_poly12 {c x ε : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (h : |c - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
      x ^ 6 / 720 + x ^ 7 / 5040 + x ^ 8 / 40320 + x ^ 9 / 362880 +
      x ^ 10 / 3628800 + x ^ 11 / 39916800)| + x ^ 12 * (13 / 5748019200) < ε) :
    |c - Real.exp x| < ε := by
  let P := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
    x ^ 6 / 720 + x ^ 7 / 5040 + x ^ 8 / 40320 + x ^ 9 / 362880 +
    x ^ 10 / 3628800 + x ^ 11 / 39916800
  have hrem : |P - Real.exp x| ≤ x ^ 12 * (13 / 5748019200) := by
    rw [abs_sub_comm]
    exact abs_exp_sub_poly12_le hx0 hx1
  have htri := abs_sub_le c P (Real.exp x)
  linarith

private lemma abs_sub_one_sub_mul_exp_lt_of_poly12 {c x ε : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (h : |c - (1 - x) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
      x ^ 6 / 720 + x ^ 7 / 5040 + x ^ 8 / 40320 + x ^ 9 / 362880 +
      x ^ 10 / 3628800 + x ^ 11 / 39916800)| +
      (1 - x) * (x ^ 12 * (13 / 5748019200)) < ε) :
    |c - (1 - x) * Real.exp x| < ε := by
  let P := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
    x ^ 6 / 720 + x ^ 7 / 5040 + x ^ 8 / 40320 + x ^ 9 / 362880 +
    x ^ 10 / 3628800 + x ^ 11 / 39916800
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hrem : |(1 - x) * P - (1 - x) * Real.exp x| ≤
      (1 - x) * (x ^ 12 * (13 / 5748019200)) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg h1x, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (abs_exp_sub_poly12_le hx0 hx1) h1x
  have htri := abs_sub_le c ((1 - x) * P) ((1 - x) * Real.exp x)
  linarith

private lemma even_iteratedDeriv_eq_of_matchesLidstoneValues
    {a b : ℝ} {bc : LidstoneBoundaryValues} {u v : ℝ → ℝ}
    (hu : MatchesLidstoneValues a b bc u) (hv : MatchesLidstoneValues a b bc v) :
    ∀ k < 3,
      iteratedDeriv (2 * k) u a = iteratedDeriv (2 * k) v a ∧
      iteratedDeriv (2 * k) u b = iteratedDeriv (2 * k) v b := by
  rw [matchesLidstoneValues_iff] at hu hv
  intro k hk
  interval_cases k
  · simp [hu.1, hv.1, hu.2.2.2.1, hv.2.2.2.1]
  · simp [hu.2.1, hv.2.1, hu.2.2.2.2.1, hv.2.2.2.2.1]
  · exact ⟨hu.2.2.1.trans hv.2.2.1.symm, hu.2.2.2.2.2.trans hv.2.2.2.2.2.symm⟩

private lemma abs_even_iteratedDeriv_sub_le_sqrt_lidstoneBoundaryLoss
    {a b : ℝ} {bc : LidstoneBoundaryValues} {yHat v : ℝ → ℝ}
    (hv : MatchesLidstoneValues a b bc v) :
    ∀ k < 3,
      |iteratedDeriv (2 * k) yHat a - iteratedDeriv (2 * k) v a| ≤
        Real.sqrt (lidstoneBoundaryLoss a b bc yHat) ∧
      |iteratedDeriv (2 * k) yHat b - iteratedDeriv (2 * k) v b| ≤
        Real.sqrt (lidstoneBoundaryLoss a b bc yHat) := by
  rw [matchesLidstoneValues_iff] at hv
  have hsq_le : ∀ t : ℝ, t ^ 2 ≤ lidstoneBoundaryLoss a b bc yHat →
      |t| ≤ Real.sqrt (lidstoneBoundaryLoss a b bc yHat) := fun t ht ↦ by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ht
  have hl := lidstoneBoundaryLoss_def a b bc yHat
  have s0 := sq_nonneg (yHat a - bc.valLeft)
  have s1 := sq_nonneg (iteratedDeriv 2 yHat a - bc.deriv2Left)
  have s2 := sq_nonneg (iteratedDeriv 4 yHat a - bc.deriv4Left)
  have s3 := sq_nonneg (yHat b - bc.valRight)
  have s4 := sq_nonneg (iteratedDeriv 2 yHat b - bc.deriv2Right)
  have s5 := sq_nonneg (iteratedDeriv 4 yHat b - bc.deriv4Right)
  intro k hk
  interval_cases k
  · simp only [mul_zero, iteratedDeriv_zero, hv.1, hv.2.2.2.1]
    exact ⟨hsq_le _ (by linarith), hsq_le _ (by linarith)⟩
  · simp only [mul_one, hv.2.1, hv.2.2.2.2.1]
    exact ⟨hsq_le _ (by linarith), hsq_le _ (by linarith)⟩
  · rw [show 2 * 2 = 4 from rfl, hv.2.2.1, hv.2.2.2.2.2]
    exact ⟨hsq_le _ (by linarith), hsq_le _ (by linarith)⟩

private lemma diffLoss_eq_zero_of_forall {ι : Type*} [Fintype ι]
    {L_op : ℝ → (Fin 7 → ℝ) → ℝ} {f : ℝ → ℝ} (pts : ι → ℝ) {y : ℝ → ℝ}
    (hy : ∀ x : ℝ, L_op x (jet6 y x) = f x) :
    diffLoss L_op f pts y = 0 := by
  rw [diffLoss_def]
  exact NeuralNetwork.physicsLoss_eq_zero_of_exact
    (fun u x ↦ L_op x (jet6 u x)) f pts fun i ↦ hy (pts i)

private lemma lidstoneBoundaryLoss_eq_zero_of_matches
    {a b : ℝ} {bc : LidstoneBoundaryValues} {y : ℝ → ℝ}
    (hy : MatchesLidstoneValues a b bc y) :
    lidstoneBoundaryLoss a b bc y = 0 := by
  rw [matchesLidstoneValues_iff] at hy
  rw [lidstoneBoundaryLoss_def, hy.1, hy.2.1, hy.2.2.1,
    hy.2.2.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2]
  norm_num

end BenchmarkGridAndExpBounds

/-! ### 2. Example 1: Linear Sixth-Order BVP, Endpoint Audit, Stability, and Table 1 -/

section Example1

/-- Interior sixth-order linear differential operator `L_1(x, j) = j_6 - j_0` corresponding to
`y^{(6)}(x) - y(x)` in Example 1. -/
def example1Op : ℝ → (Fin 7 → ℝ) → ℝ :=
  fun _ j ↦ j 6 - j 0

/-- Definitional formula for `Papers.arxiv_2509_11541.example1Op`. -/
lemma example1Op_def : example1Op = fun _ j ↦ j 6 - j 0 := rfl

@[simp, grind =]
lemma example1Op_apply (x : ℝ) (j : Fin 7 → ℝ) : example1Op x j = j 6 - j 0 := rfl

/-- Right-hand side forcing function `f_1(x) = -6 e^x` in Example 1. -/
noncomputable def example1RHS (x : ℝ) : ℝ :=
  -6 * Real.exp x

/-- Definitional formula for `Papers.arxiv_2509_11541.example1RHS`. -/
lemma example1RHS_def : example1RHS = fun x : ℝ ↦ -6 * Real.exp x := rfl

@[simp, grind =]
lemma example1RHS_apply (x : ℝ) : example1RHS x = -6 * Real.exp x := rfl

/-- Exact analytical solution `y_1(x) = (1 - x) e^x` for Example 1. -/
noncomputable def example1Exact (x : ℝ) : ℝ :=
  (1 - x) * Real.exp x

/-- Definitional formula for `Papers.arxiv_2509_11541.example1Exact`. -/
lemma example1Exact_def : example1Exact = fun x : ℝ ↦ (1 - x) * Real.exp x := rfl

@[simp, grind =]
lemma example1Exact_apply (x : ℝ) : example1Exact x = (1 - x) * Real.exp x := rfl

/-- `example1Exact` is smooth (`ContDiff ℝ n` for every regularity order `n : WithTop ℕ∞`). -/
theorem contDiff_example1Exact {n : WithTop ℕ∞} : ContDiff ℝ n example1Exact := by
  rw [example1Exact_def]
  exact (contDiff_const.sub contDiff_id).mul Real.contDiff_exp

private lemma deriv_sub_mul_exp (c : ℝ) :
    deriv (fun t : ℝ ↦ (c - t) * Real.exp t) = fun t : ℝ ↦ (c - 1 - t) * Real.exp t := by
  ext x
  have hd : HasDerivAt (fun t : ℝ ↦ (c - t) * Real.exp t) ((c - 1 - x) * Real.exp x) x := by
    have h₁ : HasDerivAt (fun t : ℝ ↦ c - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub c
    convert h₁.mul (Real.hasDerivAt_exp x) using 1
    ring
  exact hd.deriv

private lemma iteratedDeriv_sub_mul_exp (k : ℕ) (c x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ (c - t) * Real.exp t) x = (c - (k : ℝ) - x) * Real.exp x := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', deriv_sub_mul_exp, ih (c - 1), Nat.cast_add, Nat.cast_one]
    ring

/-- Closed-form `k`-th iterated derivative of `example1Exact`:
`iteratedDeriv k example1Exact x = (1 - k - x) * Real.exp x` for all `k : ℕ` and `x : ℝ`. -/
theorem iteratedDeriv_example1Exact (k : ℕ) (x : ℝ) :
    iteratedDeriv k example1Exact x = (1 - (k : ℝ) - x) * Real.exp x := by
  rw [example1Exact_def]
  exact iteratedDeriv_sub_mul_exp k 1 x

/-- `example1Exact` satisfies the linear sixth-order ODE `y^{(6)}(x) - y(x) = -6 e^x` at every
point `x : ℝ`. -/
theorem example1Op_jet6_example1Exact (x : ℝ) :
    example1Op x (jet6 example1Exact x) = example1RHS x := by
  rw [example1Op_apply, jet6_apply, jet6_apply, example1RHS_apply]
  simp only [Fin.val_zero, show ((6 : Fin 7) : ℕ) = 6 from rfl, iteratedDeriv_example1Exact]
  ring

/-- `example1Exact` is a classical `C^6` solution of the Example 1 interior ODE on `(0, 1)`. -/
theorem isSixthOrderODESolutionOn_example1Exact :
    IsSixthOrderODESolutionOn example1Op example1RHS 0 1 example1Exact := by
  rw [isSixthOrderODESolutionOn_iff]
  exact ⟨zero_lt_one, contDiff_example1Exact, fun x _ ↦ example1Op_jet6_example1Exact x⟩

/-- Printed boundary value tuple `(0, -1, -3, 0, -2e, -4e)` in Example 1 with left value
`y(0) = 0`. -/
noncomputable def example1PrintedBC : LidstoneBoundaryValues :=
  ⟨0, -1, -3, 0, -2 * Real.exp 1, -4 * Real.exp 1⟩

/-- Definitional formula for `Papers.arxiv_2509_11541.example1PrintedBC`. -/
lemma example1PrintedBC_def :
    example1PrintedBC = ⟨0, -1, -3, 0, -2 * Real.exp 1, -4 * Real.exp 1⟩ := rfl

@[simp, grind =]
lemma valLeft_example1PrintedBC : example1PrintedBC.valLeft = 0 := rfl

@[simp, grind =]
lemma deriv2Left_example1PrintedBC : example1PrintedBC.deriv2Left = -1 := rfl

@[simp, grind =]
lemma deriv4Left_example1PrintedBC : example1PrintedBC.deriv4Left = -3 := rfl

@[simp, grind =]
lemma valRight_example1PrintedBC : example1PrintedBC.valRight = 0 := rfl

@[simp, grind =]
lemma deriv2Right_example1PrintedBC : example1PrintedBC.deriv2Right = -2 * Real.exp 1 := rfl

@[simp, grind =]
lemma deriv4Right_example1PrintedBC : example1PrintedBC.deriv4Right = -4 * Real.exp 1 := rfl

/-- At the left endpoint `x = 0`, `example1Exact 0 = 1`. -/
theorem example1Exact_zero : example1Exact 0 = 1 := by
  simp

/-- In particular, `example1Exact 0 ≠ 0`. -/
theorem example1Exact_zero_ne_zero : example1Exact 0 ≠ 0 := by
  rw [example1Exact_zero]
  exact one_ne_zero

/-- At the right endpoint `x = 1`, `example1Exact 1 = 0`. -/
theorem example1Exact_one : example1Exact 1 = 0 := by
  simp

/-- `example1Exact` does not satisfy `example1PrintedBC` on `[0, 1]` because `example1Exact 0 = 1`
whereas `example1PrintedBC.valLeft = 0`. -/
theorem not_matchesLidstoneValues_example1PrintedBC :
    ¬ MatchesLidstoneValues 0 1 example1PrintedBC example1Exact := by
  rw [matchesLidstoneValues_iff]
  intro h
  have h0 := h.1
  rw [example1Exact_zero, valLeft_example1PrintedBC] at h0
  exact one_ne_zero h0

/-- `example1Exact` is not a solution of the sixth-order BVP under the printed boundary tuple
`example1PrintedBC`. -/
theorem not_isSixthOrderBVPSolution_example1_printed :
    ¬ IsSixthOrderBVPSolution example1Op example1RHS 0 1 example1PrintedBC example1Exact := by
  rw [isSixthOrderBVPSolution_iff]
  exact fun h ↦ not_matchesLidstoneValues_example1PrintedBC h.2

/-- On any finite collocation grid `pts : ι → ℝ`, the interior differential collocation loss of
`example1Exact` vanishes identically. -/
theorem diffLoss_example1Exact_eq_zero {ι : Type*} [Fintype ι] (pts : ι → ℝ) :
    diffLoss example1Op example1RHS pts example1Exact = 0 :=
  diffLoss_eq_zero_of_forall pts example1Op_jet6_example1Exact

/-- Under the printed boundary tuple `example1PrintedBC`, the five derivative and right-endpoint
residuals of `example1Exact` vanish while `(example1Exact 0 - 0)^2 = 1`, yielding exact boundary
loss `1`. -/
theorem lidstoneBoundaryLoss_example1_printed :
    lidstoneBoundaryLoss 0 1 example1PrintedBC example1Exact = 1 := by
  rw [lidstoneBoundaryLoss_def]
  simp only [example1Exact_zero, example1Exact_one, iteratedDeriv_example1Exact,
    valLeft_example1PrintedBC, deriv2Left_example1PrintedBC, deriv4Left_example1PrintedBC,
    valRight_example1PrintedBC, deriv2Right_example1PrintedBC, deriv4Right_example1PrintedBC,
    Real.exp_zero]
  norm_num

/-- Under `example1PrintedBC`, the additive composite loss `totalLossSum` evaluated on
`example1Exact` equals `1` on every finite collocation grid `pts : ι → ℝ`. -/
theorem totalLossSum_example1_printed {ι : Type*} [Fintype ι] (pts : ι → ℝ) :
    totalLossSum example1Op example1RHS pts 0 1 example1PrintedBC example1Exact = 1 := by
  rw [totalLossSum_def, diffLoss_example1Exact_eq_zero, lidstoneBoundaryLoss_example1_printed,
    zero_add]

/-- Under `example1PrintedBC`, the squared-component composite loss `totalLossSq` evaluated on
`example1Exact` also equals `1` on every finite collocation grid `pts : ι → ℝ`. -/
theorem totalLossSq_example1_printed {ι : Type*} [Fintype ι] (pts : ι → ℝ) :
    totalLossSq example1Op example1RHS pts 0 1 example1PrintedBC example1Exact = 1 := by
  rw [totalLossSq_def, diffLoss_example1Exact_eq_zero, lidstoneBoundaryLoss_example1_printed]
  norm_num

/-- Repaired Lidstone boundary tuple `(1, -1, -3, 0, -2e, -4e)` for Example 1 with left endpoint
condition `y(0) = 1` matching `example1Exact` and Table 1. -/
noncomputable def example1RepairedBC : LidstoneBoundaryValues :=
  ⟨1, -1, -3, 0, -2 * Real.exp 1, -4 * Real.exp 1⟩

/-- Definitional formula for `Papers.arxiv_2509_11541.example1RepairedBC`. -/
lemma example1RepairedBC_def :
    example1RepairedBC = ⟨1, -1, -3, 0, -2 * Real.exp 1, -4 * Real.exp 1⟩ := rfl

@[simp, grind =]
lemma valLeft_example1RepairedBC : example1RepairedBC.valLeft = 1 := rfl

@[simp, grind =]
lemma deriv2Left_example1RepairedBC : example1RepairedBC.deriv2Left = -1 := rfl

@[simp, grind =]
lemma deriv4Left_example1RepairedBC : example1RepairedBC.deriv4Left = -3 := rfl

@[simp, grind =]
lemma valRight_example1RepairedBC : example1RepairedBC.valRight = 0 := rfl

@[simp, grind =]
lemma deriv2Right_example1RepairedBC : example1RepairedBC.deriv2Right = -2 * Real.exp 1 := rfl

@[simp, grind =]
lemma deriv4Right_example1RepairedBC : example1RepairedBC.deriv4Right = -4 * Real.exp 1 := rfl

/-- `example1Exact` matches all six repaired Lidstone boundary values on `[0, 1]`. -/
theorem matchesLidstoneValues_example1Exact :
    MatchesLidstoneValues 0 1 example1RepairedBC example1Exact := by
  rw [matchesLidstoneValues_iff]
  simp only [example1Exact_zero, example1Exact_one, iteratedDeriv_example1Exact,
    valLeft_example1RepairedBC, deriv2Left_example1RepairedBC, deriv4Left_example1RepairedBC,
    valRight_example1RepairedBC, deriv2Right_example1RepairedBC, deriv4Right_example1RepairedBC,
    Real.exp_zero]
  refine ⟨ trivial, by norm_num, by norm_num, trivial, by ring, by ring ⟩

/-- `example1Exact` is a classical sixth-order BVP solution of Example 1 under the repaired
boundary tuple `example1RepairedBC`. -/
theorem isSixthOrderBVPSolution_example1Exact :
    IsSixthOrderBVPSolution example1Op example1RHS 0 1 example1RepairedBC example1Exact := by
  rw [isSixthOrderBVPSolution_iff]
  exact ⟨isSixthOrderODESolutionOn_example1Exact, matchesLidstoneValues_example1Exact⟩

/-- **Unconditional global uniqueness for Example 1**: every classical `C^6` solution `u` of the
repaired Example 1 BVP agrees identically with `example1Exact` throughout `[0, 1]`. -/
theorem eqOn_example1Exact_of_isSixthOrderBVPSolution {u : ℝ → ℝ}
    (hu : IsSixthOrderBVPSolution example1Op example1RHS 0 1 example1RepairedBC u) :
    Set.EqOn u example1Exact (Set.Icc 0 1) := by
  rw [isSixthOrderBVPSolution_iff, isSixthOrderODESolutionOn_iff] at hu
  refine PaperLib.ODE.eqOn_Icc_of_lidstone_lipschitz (m := 3) (L := 1) zero_lt_one
    (by simpa using hu.1.2.1) contDiff_example1Exact
    (even_iteratedDeriv_eq_of_matchesLidstoneValues hu.2 matchesLidstoneValues_example1Exact)
    zero_le_one (by norm_num) fun x hx ↦ ?_
  have hu_ode := hu.1.2.2 x hx
  have hv_ode := example1Op_jet6_example1Exact x
  rw [example1Op_apply, jet6_apply, jet6_apply, example1RHS_apply] at hu_ode hv_ode
  simp only [Fin.val_zero, iteratedDeriv_zero, show ((6 : Fin 7) : ℕ) = 6 from rfl] at hu_ode hv_ode
  have hdiff : iteratedDeriv (2 * 3) u x - iteratedDeriv (2 * 3) example1Exact x =
      u x - example1Exact x := by
    change iteratedDeriv 6 u x - iteratedDeriv 6 example1Exact x = u x - example1Exact x
    linarith
  rw [hdiff, one_mul]

/-- The repaired Lidstone boundary loss of `example1Exact` vanishes. -/
theorem lidstoneBoundaryLoss_example1Exact_eq_zero :
    lidstoneBoundaryLoss 0 1 example1RepairedBC example1Exact = 0 :=
  lidstoneBoundaryLoss_eq_zero_of_matches matchesLidstoneValues_example1Exact

/-- On any finite collocation grid `pts : ι → ℝ`, the additive total loss `totalLossSum` of
`example1Exact` under `example1RepairedBC` vanishes. -/
theorem totalLossSum_example1Exact_eq_zero {ι : Type*} [Fintype ι] (pts : ι → ℝ) :
    totalLossSum example1Op example1RHS pts 0 1 example1RepairedBC example1Exact = 0 := by
  rw [totalLossSum_def, diffLoss_example1Exact_eq_zero,
    lidstoneBoundaryLoss_example1Exact_eq_zero, add_zero]

/-- On any finite collocation grid `pts : ι → ℝ`, the squared-component total loss `totalLossSq`
of `example1Exact` under `example1RepairedBC` vanishes. -/
theorem totalLossSq_example1Exact_eq_zero {ι : Type*} [Fintype ι] (pts : ι → ℝ) :
    totalLossSq example1Op example1RHS pts 0 1 example1RepairedBC example1Exact = 0 := by
  rw [totalLossSq_def, diffLoss_example1Exact_eq_zero, lidstoneBoundaryLoss_example1Exact_eq_zero]
  norm_num

/-- **Quantitative residual-boundary error bound for Example 1**: if `yHat : ℝ → ℝ` is `C^6` and
its interior ODE residual satisfies `|yHat^{(6)}(x) - yHat(x) + 6 e^x| ≤ R` (`0 ≤ R`) for all
`x ∈ (0, 1)`, then throughout `[0, 1]`,
`|yHat(x) - example1Exact(x)| ≤
  (584 * √(lidstoneBoundaryLoss 0 1 example1RepairedBC yHat) + R) / 511`. -/
theorem abs_sub_example1Exact_le {yHat : ℝ → ℝ} {R : ℝ}
    (hy : ContDiff ℝ 6 yHat) (hR : 0 ≤ R)
    (hres : ∀ x ∈ Set.Ioo 0 1, |iteratedDeriv 6 yHat x - yHat x + 6 * Real.exp x| ≤ R)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |yHat x - example1Exact x| ≤
      (584 * Real.sqrt (lidstoneBoundaryLoss 0 1 example1RepairedBC yHat) + R) / 511 := by
  have hbound := PaperLib.ODE.abs_sub_le_of_lidstone_residual (L := 1)
    (B := Real.sqrt (lidstoneBoundaryLoss 0 1 example1RepairedBC yHat)) (R := R)
    hy contDiff_example1Exact zero_le_one (by norm_num) (Real.sqrt_nonneg _) hR
    (abs_even_iteratedDeriv_sub_le_sqrt_lidstoneBoundaryLoss matchesLidstoneValues_example1Exact)
    (fun t ht ↦ ?_) hx
  · simpa [show (512 : ℝ) - 1 = 511 by norm_num] using hbound
  · have hv_ode := example1Op_jet6_example1Exact t
    rw [example1Op_apply, jet6_apply, jet6_apply, example1RHS_apply] at hv_ode
    simp only [Fin.val_zero, iteratedDeriv_zero, show ((6 : Fin 7) : ℕ) = 6 from rfl] at hv_ode
    have hsplit : iteratedDeriv 6 yHat t - iteratedDeriv 6 example1Exact t =
        (yHat t - example1Exact t) + (iteratedDeriv 6 yHat t - yHat t + 6 * Real.exp t) := by
      linarith
    rw [hsplit, one_mul]
    have htri := abs_add_le (yHat t - example1Exact t)
      (iteratedDeriv 6 yHat t - yHat t + 6 * Real.exp t)
    linarith [hres t ht]

/-- **Neural `[1, 16, 1]` specialization of the Example 1 error bound**: for every parameter vector
`θ : Fin 49 → ℝ` and interior residual bound `0 ≤ R`, `evalParamSolverFFNN θ` satisfies
`|evalParamSolverFFNN θ x - example1Exact x| ≤ (584 * √𝓛_b(θ) + R) / 511` for all `x ∈ [0, 1]`. -/
theorem abs_evalParamSolverFFNN_sub_example1Exact_le (θ : Fin 49 → ℝ) {R : ℝ}
    (hR : 0 ≤ R)
    (hres : ∀ x ∈ Set.Ioo 0 1,
      |iteratedDeriv 6 (evalParamSolverFFNN θ) x -
        evalParamSolverFFNN θ x + 6 * Real.exp x| ≤ R)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |evalParamSolverFFNN θ x - example1Exact x| ≤
      (584 * Real.sqrt (lidstoneBoundaryLoss 0 1 example1RepairedBC
        (evalParamSolverFFNN θ)) + R) / 511 :=
  abs_sub_example1Exact_le (contDiff_six_evalParamSolverFFNN θ) hR hres hx

/-- Non-vacuity contrast for `paramTotalLossSum` and `paramTotalLossSq` on Example 1: at the
untrained zero parameter vector `θ = 0`, both parameterized losses are strictly positive on any
finite collocation grid `pts : ι → ℝ`. -/
theorem paramTotalLoss_zero_example1_pos {ι : Type*} [Fintype ι] (pts : ι → ℝ) :
    0 < paramTotalLossSum example1Op example1RHS pts 0 1 example1RepairedBC 0 ∧
      0 < paramTotalLossSq example1Op example1RHS pts 0 1 example1RepairedBC 0 := by
  have hd_nn : 0 ≤ diffLoss example1Op example1RHS pts (evalParamSolverFFNN 0) := by
    rw [diffLoss_def]
    exact NeuralNetwork.physicsLoss_nonneg _ _ _ _
  have hzero : evalParamSolverFFNN 0 = 0 := funext evalParamSolverFFNN_zero
  have hb_pos : 1 ≤ lidstoneBoundaryLoss 0 1 example1RepairedBC (evalParamSolverFFNN 0) := by
    rw [hzero, lidstoneBoundaryLoss_def]
    have hd2 : ∀ t : ℝ, iteratedDeriv 2 (0 : ℝ → ℝ) t = 0 := fun _ ↦ by simp
    have hd4 : ∀ t : ℝ, iteratedDeriv 4 (0 : ℝ → ℝ) t = 0 := fun _ ↦ by simp
    simp only [Pi.zero_apply, hd2, hd4, valLeft_example1RepairedBC, deriv2Left_example1RepairedBC,
      deriv4Left_example1RepairedBC, valRight_example1RepairedBC, deriv2Right_example1RepairedBC,
      deriv4Right_example1RepairedBC]
    nlinarith [sq_nonneg (0 - -2 * Real.exp 1), sq_nonneg (0 - -4 * Real.exp 1)]
  rw [paramTotalLossSum_def, totalLossSum_def, paramTotalLossSq_def, totalLossSq_def]
  exact ⟨by linarith, by nlinarith⟩

/-! #### Table 1 Machine-Checked Decimal Audit -/

/-- Reported `Analytical` column of Table 1 across the 11 grid nodes `x = 0.0, 0.1, ..., 1.0`. -/
noncomputable def table1Analytical : Fin 11 → ℝ :=
  ![1.00000000, 0.99465383, 0.97712221, 0.94490117, 0.89509482,
    0.82436064, 0.72884752, 0.60412581, 0.44510819, 0.24596031, 0.00000000]

/-- Definitional formula for `Papers.arxiv_2509_11541.table1Analytical`. -/
lemma table1Analytical_def :
    table1Analytical =
      ![1.00000000, 0.99465383, 0.97712221, 0.94490117, 0.89509482,
        0.82436064, 0.72884752, 0.60412581, 0.44510819, 0.24596031, 0.00000000] := rfl

/-- Reported `Numerical` column of Table 1 across the 11 grid nodes `x = 0.0, 0.1, ..., 1.0`. -/
noncomputable def table1Numerical : Fin 11 → ℝ :=
  ![1.00000000, 0.99458730, 0.97701275, 0.94476765, 0.89495212,
    0.82422036, 0.72871995, 0.60401964, 0.44503129, 0.24591930, 0.00000000]

/-- Definitional formula for `Papers.arxiv_2509_11541.table1Numerical`. -/
lemma table1Numerical_def :
    table1Numerical =
      ![1.00000000, 0.99458730, 0.97701275, 0.94476765, 0.89495212,
        0.82422036, 0.72871995, 0.60401964, 0.44503129, 0.24591930, 0.00000000] := rfl

/-- Reported `Error` column of Table 1 across the 11 grid nodes `x = 0.0, 0.1, ..., 1.0`. -/
noncomputable def table1ReportedError : Fin 11 → ℝ :=
  ![0.00000000, 0.00006652, 0.00010945, 0.00013351, 0.00014270,
    0.00014028, 0.00012757, 0.00010617, 0.00007690, 0.00004101, 0.00000000]

/-- Definitional formula for `Papers.arxiv_2509_11541.table1ReportedError`. -/
lemma table1ReportedError_def :
    table1ReportedError =
      ![0.00000000, 0.00006652, 0.00010945, 0.00013351, 0.00014270,
        0.00014028, 0.00012757, 0.00010617, 0.00007690, 0.00004101, 0.00000000] := rfl

/-- At the left endpoint node `x = 0.0`, Table 1 reports `Analytical = 1`, `Numerical = 1`, and
`Error = 0` (confirming `y(0) = 1`). -/
theorem table1_left_endpoint_eq_one :
    table1Analytical 0 = 1 ∧ table1Numerical 0 = 1 ∧ table1ReportedError 0 = 0 := by
  norm_num [table1Analytical_def, table1Numerical_def, table1ReportedError_def]

/-- At the right endpoint node `x = 1.0`, Table 1 reports `Analytical = 0`, `Numerical = 0`, and
`Error = 0`. -/
theorem table1_right_endpoint_eq_zero :
    table1Analytical (Fin.last 10) = 0 ∧
      table1Numerical (Fin.last 10) = 0 ∧
      table1ReportedError (Fin.last 10) = 0 := by
  norm_num [table1Analytical_def, table1Numerical_def, table1ReportedError_def, Fin.last]

/-- Every entry of `table1Analytical` agrees with the exact value `example1Exact (benchmarkGrid k)`
to within `10⁻⁸`. -/
theorem abs_table1Analytical_sub_example1Exact_lt (k : Fin 11) :
    |table1Analytical k - example1Exact (benchmarkGrid k)| < 1 / 100000000 := by
  have hx := benchmarkGrid_mem_Icc k
  rw [example1Exact_apply]
  refine abs_sub_one_sub_mul_exp_lt_of_poly12 hx.1 hx.2 ?_
  fin_cases k <;>
    simp only [table1Analytical_def, benchmarkGrid_apply, Matrix.cons_val_zero, Fin.mk_zero,
      Fin.reduceFinMk] <;>
    norm_num

/-- Every entry of `table1ReportedError` matches `|table1Analytical k - table1Numerical k|` to
within `10⁻⁸` (1 unit in the 8th decimal place). -/
theorem abs_table1ReportedError_sub_lt (k : Fin 11) :
    |(|table1Analytical k - table1Numerical k|) - table1ReportedError k| ≤ 1 / 100000000 := by
  fin_cases k <;>
    simp only [table1Analytical_def, table1Numerical_def, table1ReportedError_def,
      Matrix.cons_val_zero, Fin.mk_zero, Fin.reduceFinMk] <;>
    norm_num

/-- Discrete error hierarchy and true uniform error certification for Table 1 against
`example1Exact ∘ benchmarkGrid`: `MAE ≤ RMSE ≤ MaxAE < 3 / 20000` (`1.5 × 10⁻⁴`). -/
theorem table1_error_hierarchy_and_bound :
    NeuralNetwork.meanAbsError table1Numerical (example1Exact ∘ benchmarkGrid) ≤
      NumericalAnalysis.rootMeanSquareError table1Numerical (example1Exact ∘ benchmarkGrid) ∧
    NumericalAnalysis.rootMeanSquareError table1Numerical (example1Exact ∘ benchmarkGrid) ≤
      NeuralNetwork.maxAbsError table1Numerical (example1Exact ∘ benchmarkGrid) ∧
    NeuralNetwork.maxAbsError table1Numerical (example1Exact ∘ benchmarkGrid) < 3 / 20000 := by
  refine ⟨NeuralNetwork.meanAbsError_le_rootMeanSquareError _ _,
    NeuralNetwork.rootMeanSquareError_le_maxAbsError _ _, ?_⟩
  have hle : NeuralNetwork.maxAbsError table1Numerical (example1Exact ∘ benchmarkGrid) ≤
      14271 / 100000000 := by
    rw [NeuralNetwork.maxAbsError_le_iff]
    intro k
    have hana := (abs_table1Analytical_sub_example1Exact_lt k).le
    have hnum : |table1Numerical k - table1Analytical k| ≤ 1427 / 10000000 := by
      fin_cases k <;>
        simp only [table1Numerical_def, table1Analytical_def, Matrix.cons_val_zero,
          Fin.mk_zero, Fin.reduceFinMk] <;>
        norm_num
    have htri := abs_sub_le (table1Numerical k) (table1Analytical k)
      ((example1Exact ∘ benchmarkGrid) k)
    simp only [Function.comp_apply] at htri ⊢
    linarith
  exact lt_of_le_of_lt hle (by norm_num)

end Example1

/-! ### 3. Example 2: Nonlinear Sixth-Order BVP, Dissipative Uniqueness, Stability, and Table 2 -/

section Example2

/-- Interior sixth-order nonlinear differential operator `L_2(x, j) = j_6 - e^{-x} j_0^2`
corresponding to `y^{(6)}(x) - e^{-x} y^2(x)` in Example 2. -/
noncomputable def example2Op : ℝ → (Fin 7 → ℝ) → ℝ :=
  fun x j ↦ j 6 - Real.exp (-x) * (j 0) ^ 2

/-- Definitional formula for `Papers.arxiv_2509_11541.example2Op`. -/
lemma example2Op_def : example2Op = fun x j ↦ j 6 - Real.exp (-x) * (j 0) ^ 2 := rfl

@[simp, grind =]
lemma example2Op_apply (x : ℝ) (j : Fin 7 → ℝ) :
    example2Op x j = j 6 - Real.exp (-x) * (j 0) ^ 2 := rfl

/-- Homogeneous zero right-hand side `f_2(x) = 0` in Example 2. -/
def example2RHS : ℝ → ℝ :=
  0

/-- Definitional formula for `Papers.arxiv_2509_11541.example2RHS`. -/
lemma example2RHS_def : example2RHS = 0 := rfl

@[simp, grind =]
lemma example2RHS_apply (x : ℝ) : example2RHS x = 0 := rfl

/-- Lidstone boundary tuple `(1, 1, 1, e, e, e)` for Example 2 on `[0, 1]`. -/
noncomputable def example2BC : LidstoneBoundaryValues :=
  ⟨1, 1, 1, Real.exp 1, Real.exp 1, Real.exp 1⟩

/-- Definitional formula for `Papers.arxiv_2509_11541.example2BC`. -/
lemma example2BC_def : example2BC = ⟨1, 1, 1, Real.exp 1, Real.exp 1, Real.exp 1⟩ := rfl

@[simp, grind =]
lemma valLeft_example2BC : example2BC.valLeft = 1 := rfl

@[simp, grind =]
lemma deriv2Left_example2BC : example2BC.deriv2Left = 1 := rfl

@[simp, grind =]
lemma deriv4Left_example2BC : example2BC.deriv4Left = 1 := rfl

@[simp, grind =]
lemma valRight_example2BC : example2BC.valRight = Real.exp 1 := rfl

@[simp, grind =]
lemma deriv2Right_example2BC : example2BC.deriv2Right = Real.exp 1 := rfl

@[simp, grind =]
lemma deriv4Right_example2BC : example2BC.deriv4Right = Real.exp 1 := rfl

/-- Exact analytical solution `y_2(x) = e^x` for Example 2. -/
noncomputable def example2Exact : ℝ → ℝ :=
  Real.exp

/-- Definitional formula for `Papers.arxiv_2509_11541.example2Exact`. -/
lemma example2Exact_def : example2Exact = Real.exp := rfl

@[simp, grind =]
lemma example2Exact_apply (x : ℝ) : example2Exact x = Real.exp x := rfl

/-- For every spatial coordinate `x : ℝ`, `example2Op x` is genuinely non-affine in the zeroth-order
jet coordinate `j 0` along `{j | j 6 = 0}` because `-e^{-x} < 0`. -/
theorem not_affine_example2Op (x : ℝ) :
    ¬ ∃ a b : ℝ, ∀ j : Fin 7 → ℝ, j 6 = 0 → example2Op x j = a * j 0 + b := by
  rintro ⟨a, b, hab⟩
  have h0 := hab 0 rfl
  have h1 := hab (fun i ↦ if i = 0 then 1 else 0) rfl
  have hm1 := hab (fun i ↦ if i = 0 then -1 else 0) rfl
  simp only [example2Op_apply, Pi.zero_apply, ↓reduceIte,
    show (6 : Fin 7) ≠ 0 by decide] at h0 h1 hm1
  have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
  nlinarith

/-- `example2Exact` is smooth (`ContDiff ℝ n` for every regularity order `n : WithTop ℕ∞`). -/
theorem contDiff_example2Exact {n : WithTop ℕ∞} : ContDiff ℝ n example2Exact := by
  rw [example2Exact_def]
  exact Real.contDiff_exp

/-- Every `k`-th iterated derivative of `example2Exact` equals `Real.exp x`. -/
theorem iteratedDeriv_example2Exact (k : ℕ) (x : ℝ) :
    iteratedDeriv k example2Exact x = Real.exp x := by
  rw [example2Exact_def, iteratedDeriv_eq_iterate, Real.iter_deriv_exp]

/-- `example2Exact` satisfies the nonlinear sixth-order ODE `y^{(6)}(x) - e^{-x} y(x)^2 = 0` at
every point `x : ℝ`. -/
theorem example2Op_jet6_example2Exact (x : ℝ) :
    example2Op x (jet6 example2Exact x) = example2RHS x := by
  rw [example2Op_apply, jet6_apply, jet6_apply, example2RHS_apply]
  simp only [Fin.val_zero, show ((6 : Fin 7) : ℕ) = 6 from rfl, iteratedDeriv_example2Exact]
  have hexp : Real.exp (-x) * Real.exp x ^ 2 = Real.exp x := by
    rw [sq, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  linarith

/-- `example2Exact` is a classical `C^6` solution of the Example 2 interior ODE on `(0, 1)`. -/
theorem isSixthOrderODESolutionOn_example2Exact :
    IsSixthOrderODESolutionOn example2Op example2RHS 0 1 example2Exact := by
  rw [isSixthOrderODESolutionOn_iff]
  exact ⟨zero_lt_one, contDiff_example2Exact, fun x _ ↦ example2Op_jet6_example2Exact x⟩

/-- `example2Exact` matches all six Lidstone boundary values in `example2BC` on `[0, 1]`. -/
theorem matchesLidstoneValues_example2Exact :
    MatchesLidstoneValues 0 1 example2BC example2Exact := by
  rw [matchesLidstoneValues_iff]
  simp [iteratedDeriv_example2Exact]

/-- `example2Exact` is a classical sixth-order BVP solution of Example 2 on `[0, 1]`. -/
theorem isSixthOrderBVPSolution_example2Exact :
    IsSixthOrderBVPSolution example2Op example2RHS 0 1 example2BC example2Exact := by
  rw [isSixthOrderBVPSolution_iff]
  exact ⟨isSixthOrderODESolutionOn_example2Exact, matchesLidstoneValues_example2Exact⟩

/-- On any finite collocation grid `pts : ι → ℝ`, the interior differential collocation loss of
`example2Exact` vanishes identically. -/
theorem diffLoss_example2Exact_eq_zero {ι : Type*} [Fintype ι] (pts : ι → ℝ) :
    diffLoss example2Op example2RHS pts example2Exact = 0 :=
  diffLoss_eq_zero_of_forall pts example2Op_jet6_example2Exact

/-- The Lidstone boundary loss of `example2Exact` under `example2BC` vanishes. -/
theorem lidstoneBoundaryLoss_example2Exact_eq_zero :
    lidstoneBoundaryLoss 0 1 example2BC example2Exact = 0 :=
  lidstoneBoundaryLoss_eq_zero_of_matches matchesLidstoneValues_example2Exact

/-- On any finite collocation grid `pts : ι → ℝ`, the additive total loss `totalLossSum` of
`example2Exact` vanishes. -/
theorem totalLossSum_example2Exact_eq_zero {ι : Type*} [Fintype ι] (pts : ι → ℝ) :
    totalLossSum example2Op example2RHS pts 0 1 example2BC example2Exact = 0 := by
  rw [totalLossSum_def, diffLoss_example2Exact_eq_zero,
    lidstoneBoundaryLoss_example2Exact_eq_zero, add_zero]

/-- On any finite collocation grid `pts : ι → ℝ`, the squared-component total loss `totalLossSq`
of `example2Exact` vanishes. -/
theorem totalLossSq_example2Exact_eq_zero {ι : Type*} [Fintype ι] (pts : ι → ℝ) :
    totalLossSq example2Op example2RHS pts 0 1 example2BC example2Exact = 0 := by
  rw [totalLossSq_def, diffLoss_example2Exact_eq_zero, lidstoneBoundaryLoss_example2Exact_eq_zero]
  norm_num

/-- **Arbitrary-amplitude global uniqueness for Example 2 under `0 ≤ u(x) + e^x`**: if `u` is a
classical `C^6` solution of the Example 2 BVP and `0 ≤ u(x) + e^x` for all `x ∈ (0, 1)`, then
`u` agrees identically with `example2Exact` (`e^x`) throughout `[0, 1]`. -/
theorem eqOn_example2Exact_of_isSixthOrderBVPSolution_nonnegSum {u : ℝ → ℝ}
    (hu : IsSixthOrderBVPSolution example2Op example2RHS 0 1 example2BC u)
    (hsum : ∀ x ∈ Set.Ioo 0 1, 0 ≤ u x + Real.exp x) :
    Set.EqOn u example2Exact (Set.Icc 0 1) := by
  rw [isSixthOrderBVPSolution_iff, isSixthOrderODESolutionOn_iff] at hu
  refine PaperLib.ODE.eqOn_Icc_of_lidstone_three_dissipative zero_lt_one hu.1.2.1
    contDiff_example2Exact
    (even_iteratedDeriv_eq_of_matchesLidstoneValues hu.2 matchesLidstoneValues_example2Exact)
    fun x hx ↦ ?_
  have hu_ode := hu.1.2.2 x hx
  have hv_ode := example2Op_jet6_example2Exact x
  rw [example2Op_apply, jet6_apply, jet6_apply, example2RHS_apply] at hu_ode hv_ode
  simp only [Fin.val_zero, iteratedDeriv_zero, show ((6 : Fin 7) : ℕ) = 6 from rfl,
    example2Exact_apply] at hu_ode hv_ode
  have hprod : (iteratedDeriv 6 u x - iteratedDeriv 6 example2Exact x) *
      (u x - example2Exact x) =
      Real.exp (-x) * (u x + Real.exp x) * (u x - Real.exp x) ^ 2 := by
    rw [example2Exact_apply]
    have hu6 : iteratedDeriv 6 u x = Real.exp (-x) * u x ^ 2 := sub_eq_zero.mp hu_ode
    have hv6 : iteratedDeriv 6 example2Exact x = Real.exp (-x) * Real.exp x ^ 2 :=
      sub_eq_zero.mp hv_ode
    rw [hu6, hv6]
    ring
  rw [hprod]
  exact mul_nonneg (mul_nonneg (Real.exp_pos (-x)).le (hsum x hx)) (sq_nonneg _)

/-- **Arbitrary-amplitude nonnegative uniqueness for Example 2**: every classical `C^6` solution
`u` of the Example 2 BVP satisfying `0 ≤ u(x)` on `(0, 1)` equals `example2Exact` on `[0, 1]`. -/
theorem eqOn_example2Exact_of_isSixthOrderBVPSolution_nonneg {u : ℝ → ℝ}
    (hu : IsSixthOrderBVPSolution example2Op example2RHS 0 1 example2BC u)
    (hnonneg : ∀ x ∈ Set.Ioo 0 1, 0 ≤ u x) :
    Set.EqOn u example2Exact (Set.Icc 0 1) :=
  eqOn_example2Exact_of_isSixthOrderBVPSolution_nonnegSum hu fun x hx ↦
    add_nonneg (hnonneg x hx) (Real.exp_pos x).le

/-- **Contractive quantitative residual-boundary error bound for Example 2**: if `yHat : ℝ → ℝ` is
`C^6`, `0 ≤ M < 512`, `0 ≤ R`, `|e^{-x} (yHat(x) + e^x)| ≤ M` on `(0, 1)`, and
`|yHat^{(6)}(x) - e^{-x} yHat(x)^2| ≤ R` on `(0, 1)`, then for all `x ∈ [0, 1]`,
`|yHat(x) - example2Exact(x)| ≤
  (584 * √(lidstoneBoundaryLoss 0 1 example2BC yHat) + R) / (512 - M)`. -/
theorem abs_sub_example2Exact_le {yHat : ℝ → ℝ} {M R : ℝ}
    (hy : ContDiff ℝ 6 yHat) (hM_nn : 0 ≤ M) (hM_lt : M < 512) (hR : 0 ≤ R)
    (hamp : ∀ x ∈ Set.Ioo 0 1, |Real.exp (-x) * (yHat x + Real.exp x)| ≤ M)
    (hres : ∀ x ∈ Set.Ioo 0 1, |iteratedDeriv 6 yHat x - Real.exp (-x) * yHat x ^ 2| ≤ R)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |yHat x - example2Exact x| ≤
      (584 * Real.sqrt (lidstoneBoundaryLoss 0 1 example2BC yHat) + R) / (512 - M) := by
  refine PaperLib.ODE.abs_sub_le_of_lidstone_residual (L := M)
    (B := Real.sqrt (lidstoneBoundaryLoss 0 1 example2BC yHat)) (R := R)
    hy contDiff_example2Exact hM_nn hM_lt (Real.sqrt_nonneg _) hR
    (abs_even_iteratedDeriv_sub_le_sqrt_lidstoneBoundaryLoss matchesLidstoneValues_example2Exact)
    (fun t ht ↦ ?_) hx
  have hv_ode := example2Op_jet6_example2Exact t
  rw [example2Op_apply, jet6_apply, jet6_apply, example2RHS_apply] at hv_ode
  simp only [Fin.val_zero, iteratedDeriv_zero, show ((6 : Fin 7) : ℕ) = 6 from rfl,
    example2Exact_apply] at hv_ode
  have hv6 : iteratedDeriv 6 example2Exact t = Real.exp (-t) * Real.exp t ^ 2 :=
    sub_eq_zero.mp hv_ode
  have hsplit : iteratedDeriv 6 yHat t - iteratedDeriv 6 example2Exact t =
      (Real.exp (-t) * (yHat t + Real.exp t)) * (yHat t - example2Exact t) +
      (iteratedDeriv 6 yHat t - Real.exp (-t) * yHat t ^ 2) := by
    rw [hv6, example2Exact_apply]
    ring
  rw [hsplit]
  calc
    |(Real.exp (-t) * (yHat t + Real.exp t)) * (yHat t - example2Exact t) +
        (iteratedDeriv 6 yHat t - Real.exp (-t) * yHat t ^ 2)|
      ≤ |(Real.exp (-t) * (yHat t + Real.exp t)) * (yHat t - example2Exact t)| +
          |iteratedDeriv 6 yHat t - Real.exp (-t) * yHat t ^ 2| := abs_add_le _ _
    _ = |Real.exp (-t) * (yHat t + Real.exp t)| * |yHat t - example2Exact t| +
          |iteratedDeriv 6 yHat t - Real.exp (-t) * yHat t ^ 2| := by rw [abs_mul]
    _ ≤ M * |yHat t - example2Exact t| + R :=
        add_le_add (mul_le_mul_of_nonneg_right (hamp t ht) (abs_nonneg _)) (hres t ht)

/-- **Neural `[1, 16, 1]` specialization of the Example 2 error bound**: for every `θ : Fin 49 → ℝ`
satisfying subcritical amplitude bound `0 ≤ M < 512` and interior residual bound `0 ≤ R` on
`(0, 1)`, `|evalParamSolverFFNN θ x - example2Exact x| ≤ (584 * √𝓛_b(θ) + R) / (512 - M)` for all
`x ∈ [0, 1]`. -/
theorem abs_evalParamSolverFFNN_sub_example2Exact_le (θ : Fin 49 → ℝ) {M R : ℝ}
    (hM_nn : 0 ≤ M) (hM_lt : M < 512) (hR : 0 ≤ R)
    (hamp : ∀ x ∈ Set.Ioo 0 1,
      |Real.exp (-x) * (evalParamSolverFFNN θ x + Real.exp x)| ≤ M)
    (hres : ∀ x ∈ Set.Ioo 0 1,
      |iteratedDeriv 6 (evalParamSolverFFNN θ) x -
        Real.exp (-x) * evalParamSolverFFNN θ x ^ 2| ≤ R)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |evalParamSolverFFNN θ x - example2Exact x| ≤
      (584 * Real.sqrt (lidstoneBoundaryLoss 0 1 example2BC
        (evalParamSolverFFNN θ)) + R) / (512 - M) :=
  abs_sub_example2Exact_le (contDiff_six_evalParamSolverFFNN θ) hM_nn hM_lt hR hamp hres hx

/-- Intended-domain subcritical non-vacuity check: the non-constant `[1, 16, 1]` network
`nontrivialSolverFFNN` (`16 * tanh(x)`) satisfies the Example 2 amplitude bound with explicit
subcritical constant `M = 19 < 512` across all `x ∈ (0, 1)`. -/
theorem abs_exp_neg_mul_nontrivialSolverFFNN_add_exp_le :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |Real.exp (-x) * (evalSolverFFNN nontrivialSolverFFNN rfl rfl x + Real.exp x)| ≤ 19 ∧
        (19 : ℝ) < 512 := by
  intro x hx
  refine ⟨?_, by norm_num⟩
  rw [evalSolverFFNN_nontrivialSolverFFNN, abs_mul, abs_of_pos (Real.exp_pos (-x))]
  have hexp_neg : Real.exp (-x) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith [hx.1])
  have htanh : |16 * Real.tanh x| ≤ 16 := by
    have hsq := (isSquashingOn_tanh.2 x)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
    have habs : |Real.tanh x| ≤ 1 := abs_le.mpr ⟨hsq.1, hsq.2⟩
    linarith
  have hexp1 : Real.exp 1 < 3 := by
    have h := abs_sub_exp_lt_of_poly12 (c := 271828183 / 100000000) (x := 1) (ε := 1 / 100000000)
      zero_le_one le_rfl (by norm_num)
    linarith [(abs_lt.mp h).1]
  have hexp_x : |Real.exp x| ≤ 3 := by
    rw [abs_of_pos (Real.exp_pos x)]
    exact (Real.exp_le_exp.mpr hx.2.le).trans hexp1.le
  have hsum : |16 * Real.tanh x + Real.exp x| ≤ 19 :=
    (abs_add_le _ _).trans (by linarith)
  nlinarith [Real.exp_pos (-x), abs_nonneg (16 * Real.tanh x + Real.exp x)]

/-! #### Table 2 Machine-Checked Decimal Audit -/

/-- Reported `Analytical Solution` column of Table 2 across `x = 0.0, 0.1, ..., 1.0`. -/
noncomputable def table2Analytical : Fin 11 → ℝ :=
  ![1.00000000, 1.10517092, 1.22140276, 1.34985881, 1.49182470,
    1.64872127, 1.82211880, 2.01375271, 2.22554093, 2.45960311, 2.71828183]

/-- Definitional formula for `Papers.arxiv_2509_11541.table2Analytical`. -/
lemma table2Analytical_def :
    table2Analytical =
      ![1.00000000, 1.10517092, 1.22140276, 1.34985881, 1.49182470,
        1.64872127, 1.82211880, 2.01375271, 2.22554093, 2.45960311, 2.71828183] := rfl

/-- Reported `ANN Solution` column of Table 2 across `x = 0.0, 0.1, ..., 1.0`. -/
noncomputable def table2Numerical : Fin 11 → ℝ :=
  ![1.00821758, 1.11291075, 1.22851976, 1.35623278, 1.49736021,
    1.65334737, 1.82578868, 2.01644319, 2.22725196, 2.46035723, 2.71812365]

/-- Definitional formula for `Papers.arxiv_2509_11541.table2Numerical`. -/
lemma table2Numerical_def :
    table2Numerical =
      ![1.00821758, 1.11291075, 1.22851976, 1.35623278, 1.49736021,
        1.65334737, 1.82578868, 2.01644319, 2.22725196, 2.46035723, 2.71812365] := rfl

/-- Reported `Error` column of Table 2 across `x = 0.0, 0.1, ..., 1.0`. -/
noncomputable def table2ReportedError : Fin 11 → ℝ :=
  ![0.00821758, 0.00773983, 0.00711700, 0.00637398, 0.00553551,
    0.00462610, 0.00366988, 0.00269048, 0.00171103, 0.00075411, 0.00015818]

/-- Definitional formula for `Papers.arxiv_2509_11541.table2ReportedError`. -/
lemma table2ReportedError_def :
    table2ReportedError =
      ![0.00821758, 0.00773983, 0.00711700, 0.00637398, 0.00553551,
        0.00462610, 0.00366988, 0.00269048, 0.00171103, 0.00075411, 0.00015818] := rfl

/-- Soft-penalty boundary residual at `x = 0.0` in Table 2: `table2Analytical 0 = 1` whereas
`table2Numerical 0 - table2Analytical 0 = 821758 / 100000000`. -/
theorem table2_left_endpoint_discrepancy :
    table2Analytical 0 = 1 ∧
      table2Numerical 0 - table2Analytical 0 = 821758 / 100000000 := by
  norm_num [table2Analytical_def, table2Numerical_def]

/-- In Table 2, `table2ReportedError` is monotone nonincreasing (`Antitone`) from `x = 0.0`
(`0.00821758`) to `x = 1.0` (`0.00015818`). -/
theorem antitone_table2ReportedError : Antitone table2ReportedError := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp only [table2ReportedError_def, Matrix.cons_val_zero, Fin.mk_zero,
      Fin.reduceFinMk] at hij ⊢ <;>
    first | omega | norm_num

/-- Every entry of `table2Analytical` agrees with the exact value `example2Exact (benchmarkGrid k)`
to within `10⁻⁸`. -/
theorem abs_table2Analytical_sub_example2Exact_lt (k : Fin 11) :
    |table2Analytical k - example2Exact (benchmarkGrid k)| < 1 / 100000000 := by
  have hx := benchmarkGrid_mem_Icc k
  rw [example2Exact_apply]
  refine abs_sub_exp_lt_of_poly12 hx.1 hx.2 ?_
  fin_cases k <;>
    simp only [table2Analytical_def, benchmarkGrid_apply, Matrix.cons_val_zero, Fin.mk_zero,
      Fin.reduceFinMk] <;>
    norm_num

/-- Every entry of `table2ReportedError` matches `|table2Analytical k - table2Numerical k|` to
within `10⁻⁸` (1 unit in the 8th decimal place). -/
theorem abs_table2ReportedError_sub_lt (k : Fin 11) :
    |(|table2Analytical k - table2Numerical k|) - table2ReportedError k| ≤ 1 / 100000000 := by
  fin_cases k <;>
    simp only [table2Analytical_def, table2Numerical_def, table2ReportedError_def,
      Matrix.cons_val_zero, Fin.mk_zero, Fin.reduceFinMk] <;>
    norm_num

/-- Discrete error hierarchy and true uniform error certification for Table 2 against
`example2Exact ∘ benchmarkGrid`: `MAE ≤ RMSE ≤ MaxAE < 83 / 10000` (`8.3 × 10⁻³`). -/
theorem table2_error_hierarchy_and_bound :
    NeuralNetwork.meanAbsError table2Numerical (example2Exact ∘ benchmarkGrid) ≤
      NumericalAnalysis.rootMeanSquareError table2Numerical (example2Exact ∘ benchmarkGrid) ∧
    NumericalAnalysis.rootMeanSquareError table2Numerical (example2Exact ∘ benchmarkGrid) ≤
      NeuralNetwork.maxAbsError table2Numerical (example2Exact ∘ benchmarkGrid) ∧
    NeuralNetwork.maxAbsError table2Numerical (example2Exact ∘ benchmarkGrid) < 83 / 10000 := by
  refine ⟨NeuralNetwork.meanAbsError_le_rootMeanSquareError _ _,
    NeuralNetwork.rootMeanSquareError_le_maxAbsError _ _, ?_⟩
  have hle : NeuralNetwork.maxAbsError table2Numerical (example2Exact ∘ benchmarkGrid) ≤
      821759 / 100000000 := by
    rw [NeuralNetwork.maxAbsError_le_iff]
    intro k
    have hana := (abs_table2Analytical_sub_example2Exact_lt k).le
    have hnum : |table2Numerical k - table2Analytical k| ≤ 821758 / 100000000 := by
      fin_cases k <;>
        simp only [table2Numerical_def, table2Analytical_def, Matrix.cons_val_zero,
          Fin.mk_zero, Fin.reduceFinMk] <;>
        norm_num
    have htri := abs_sub_le (table2Numerical k) (table2Analytical k)
      ((example2Exact ∘ benchmarkGrid) k)
    simp only [Function.comp_apply] at htri ⊢
    linarith
  exact lt_of_le_of_lt hle (by norm_num)

end Example2

end Papers.arxiv_2509_11541

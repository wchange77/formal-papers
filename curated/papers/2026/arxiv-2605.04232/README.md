# Probabilistic Floating-Point Round-Off Analysis via Concentration Inequalities

Lean 4 formalization of Yichen Tao, Hongfei Fu, Jiawei Chen, and Jean-Baptiste Jeannin,
*"Probabilistic Floating-Point Round-Off Analysis via Concentration Inequalities"*
(`arXiv:2605.04232v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside namespace `Papers.arxiv_2605_04232`.

## Formalization Notes

All formalizations, witnesses, and amended statements below are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) in namespace `Papers.arxiv_2605_04232`.

1. **Appendix A.3 — Laplace CDF denominator typo** (`tex/appendix.tex:72-78`)
   - *Source text*: Defines the double-exponential (Laplace) PDF with scale parameter $\sigma$ as
     $\varphi(x) = \frac{1}{2\sigma}\exp(-|x|/\sigma)$, and writes the CDF on lines 75–76 as
     $\Phi(x) = \frac{1}{2}\exp(x/b)$ for $x \le 0$ and $1 - \frac{1}{2}\exp(-x/b)$ for $x > 0$,
     using the upper truncation endpoint $b$ instead of the scale parameter $\sigma$.
   - *Formal witness*: `Papers.arxiv_2605_04232.laplace_cdf_appendix_formula_ne`
     (`DistributionMoments.lean`) shows for $\sigma = 1$, $[a, b] = [-2, 2]$, and $x = -1 \le 0$ that
     `(1 / 2 : ℝ) * Real.exp (x / b) ≠ cdf (laplaceMeasure 0 σ) x`.
   - *Repair*: `cdf_laplaceMeasure_of_nonpos` and `cdf_laplaceMeasure_of_pos` use $\sigma$.

2. **Section 3.2 — Example 2.3 order-2 variance calculation** (`tex/overview.tex:120-122`)
   - *Source text*: For $g(\mathbf{x}) = (x_1 x_2)/(x_3 + 5)$ on $[-1, 1]^3$ with $n = 2$ and
     $K_u(\mathbf{x}) = 3(|x_1||x_2|)\epsilon - (x_3 + 5)u$, lines 121–122 simplify $\mathrm{flag}_u$ to
     $(u^2/3 - 11\epsilon^2/48) / (9\epsilon^2/16 - 15u\epsilon/2 + 25u^2)$ and report
     $u^* \approx 7.68 \times 10^{-8}$ satisfying $\mathrm{flag}_u < 0.01$.
   - *Formal witness*: Since $|x_1|, |x_2| \sim \mathrm{Uniform}[0, 1]$ and
     $x_3 \sim \mathrm{Uniform}[-1, 1]$ are independent,
     $\mathbb{E}[|x_1|^2 |x_2|^2] - \mathbb{E}[|x_1||x_2|]^2 = 1/9 - 1/16 = 7/144$, so the exact
     second central moment of $K_u$ is $u^2/3 + (7/16)\epsilon^2$
     (`exDiv_sec32_centralMoment_two`). Consequently, at $n = 2$,
     `cmbFlagVal (Measure.pi exUniformDist) (exDivSec32K u) 2 > 1 / 100` for every $u$ satisfying
     the mean precondition $\mu < 0$ (`exDiv_sec32_order_two_gt_point01`), and specifically at
     $u = 7.68 \times 10^{-8}$ (`exDiv_sec32_order_two_at_u_star`).
   - *Repair*: Increasing to analysis order $n = 4$ certifies $\mathrm{flag}_u \le 1/100$ both at
     $u = 7.68 \times 10^{-8}$ (`exDiv_sec32_order_four_le_point01`) and for Algorithm 4's cleared
     polynomial at $u = 1.2 \times 10^{-7}$ (`exDiv_alg4_order_four_le_point01`), yielding total
     round-off bounds in `exDiv_total_roundoff_bound`. Alternatively, keeping $n = 2$ with a 2-bin
     partition of $x_2$ (`exDivX2Partition`) also achieves $\mathrm{flag}_u \le 1/100$ at
     $u = 1.2 \times 10^{-7}$ (`exDiv_sec32_partition_order_two_le_point01`).

3. **Theorem 4.2 — Non-strict inequality at zero first-order moment** (`tex/algorithm.tex:184-187`)
   - *Source text*: Theorem 4.2 states
     $\mathbb{P}[\mathrm{err}(f, \mathbf{x}) \ge U_c^*] \le 1 - c$ without assuming $\mathbb{E}[p(\mathbf{x})^n] > 0$
     (or strict exceedance $>$). When $p(\mathbf{x}) = 0$ almost everywhere and $U^{(2)} = |R_2| > 0$,
     Algorithm 2 gives $U_c^{(1)} = 0$ and $U_c^* = U^{(2)}$, so $\mathrm{err}(f, \mathbf{x}) = U_c^*$ holds
     almost surely and $\mathbb{P}[\mathrm{err}(f, \mathbf{x}) \ge U_c^*] = 1 > 1 - c$.
   - *Formal witness*: `Papers.arxiv_2605_04232.nm_zero_moment_counterexample` (`Algorithms.lean`)
     exhibits this on $f(x_0) = 0 \cdot x_0$, $x_0 \sim \mathrm{Uniform}[-1, 1]$, $\epsilon = 2^{-24}$,
     $\delta = 2^{-150}$, $c = 99/100$, $n = 2$, $u_2 = \delta$.
   - *Repair*: `nm_correct` adds `0 < symbolicExpectPoly D (pnDecomp sign f.partialEPoly ^ n)` for
     non-strict `≤`, while `nm_correct_strict` holds without positivity assumptions for strict `>`.
     (The same dichotomy is formalized in `cmb_correct` vs. `cmb_correct_strict`.)

4. **Theorem 4.7 & Algorithm 4 — Partial search termination condition** (`tex/algorithm.tex:365-390`)
   - *Source text*: Theorem 4.7 states unconditionally that Algorithm 4's
     output $U_c^*$ satisfies $\mathbb{P}[\mathrm{err}(f, \mathbf{x}) \ge U_c^*] \le 1 - c$, while the proof
     on line 399 qualifies "when the binary search at line 6 is able to output a value of
     $U_c^{(1)}$" (and the footnote on line 382 notes binary search is tentative). Even over the
     unbounded ray $(\ell, \infty)$, there exist admissible fractional inputs satisfying all
     requirements of Algorithm 4 for which $\mathrm{flag}_u > 1 - c$ for all $u > \ell$.
   - *Formal witness*: `Papers.arxiv_2605_04232.divFlagSym_gt_on_Ioi_example` (`Algorithms.lean`),
     using $f(x_0) = 1 / x_0$, $x_0 \sim \mathrm{Uniform}[1, 10]$, $\epsilon = 2^{-24}$, $n = 2$,
     $c = 99/100$, proves `1 - c < divFlagSym ... u 2` for every `u > divLeftEndpoint ...` and
     `divFirstOrderSearch ... steps = none` for all `steps`.
   - *Repair*: `divThreshold` returns `Option ℝ` and `div_correct` proves soundness whenever
     `divThreshold ... = some u_star`; `div_correct_of_rightEndpoint` gives sufficient conditions
     (`0 < divLeftEndpoint` and `divFlagSym ... r n ≤ 1 - c`) ensuring a certificate exists.

5. **Section 4.4 Illustrative Example — Missing sub-region weights in prose formula** (`tex/algorithm.tex:433`)
   - *Source text*: When walking through the 8-box uniform partition of Example 2.2, line 433 writes
     $\mathrm{flag}_u = \sum_{\mathbf{i} \in \{1, 2\}^3} \mathrm{flag}_{u, B_{\mathbf{i}}}$, omitting the sub-region
     weights $W_{\mathbf{i}} = 0.125$ included in Algorithm 5 (line 15) and Theorem 4.8 (line 520).
   - *Formal witness*: `Papers.arxiv_2605_04232.exPoly_twoBin_unweighted_sum_gt` (`PolyExamples.lean`)
     proves that at $u = 6.74 \times 10^{-7}$ the unweighted sum exceeds $1/100$ (and exceeds the
     weighted `partitionFlag`).
   - *Repair*: `exPoly_twoBin_partition_bound` uses the weighted `partitionFlag` from Algorithm 5 /
     Theorem 4.8 and certifies `< 1 / 100`.

6. **Appendix E Remark 5 — SMT pruning query polarity and boundary behavior** (`tex/appendix.tex:210-215`)
   - *Source text*: Line 212 proposes checking UNSAT of the implication
     $\mathbf{x} \in B \Rightarrow K_u(\mathbf{x}) > 0$ to conclude $K_u(\mathbf{x}) \le 0$ on $B$
     (line 213) and safely set $\mathrm{flag}_{u, B} := 0$ for $\mathbb{P}[K_u(\mathbf{x}) \ge 0 \mid \mathbf{x} \in B]$
     (line 214).
   - *Formal witnesses*:
     (a) For any proper sub-region $B \ne \mathbb{R}^m$, the implication
     $\mathbf{x} \in B \Rightarrow K_u(\mathbf{x}) > 0$ is trivially satisfiable by choosing
     $\mathbf{x} \notin B$, whereas UNSAT of the conjunction $\mathbf{x} \in B \wedge K_u(\mathbf{x}) > 0$
     is equivalent to $\forall \mathbf{x} \in B,\, K_u(\mathbf{x}) \le 0$
     (`smt_implication_query_sat_of_proper_subRegion`).
     (b) On $B = [-1, 0]$ under $\mathrm{Uniform}[-1, 1]$ with $K_u \equiv 0$, every $\mathbf{x} \in B$
     satisfies $K_u(\mathbf{x}) \le 0$ yet $\mathbb{P}[K_u(\mathbf{x}) \ge 0 \mid \mathbf{x} \in B] = 1 > 0$
     (`smt_pruning_boundary_witness`).
   - *Repair*: `smtPrunedPartitionFlag_nonneg_prob_le` soundly bounds $\mathbb{P}[K_u \ge 0]$ under
     strict negativity `K_u < 0` on pruned boxes, and `smtPrunedPartitionFlag_pos_prob_le` bounds
     the strict violation probability $\mathbb{P}[K_u > 0]$ under `¬ ∃ x ∈ B, 0 < K_u x`.

## Source & Attribution

- **Title**: *Probabilistic Floating-Point Round-Off Analysis via Concentration Inequalities*
- **Author(s)**: Yichen Tao, Hongfei Fu, Jiawei Chen, Jean-Baptiste Jeannin
- **Copyright**: Copyright © 2026 Yichen Tao, Hongfei Fu, Jiawei Chen, Jean-Baptiste Jeannin
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.04232 (`arXiv:2605.04232v1`; arXiv `cs.LO`, `cs.NA`,
  `cs.PL`, `math.NA`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Coverage

Every formalizable mathematical definition, construction, algorithm, lemma, theorem, remark, and
worked example in `arXiv:2605.04232v1` is formalized under standard Lean axioms, building on shared
canonical carriers from `Mathlib`, `TauCeti` (`Uniform`, `TruncatedNormal`, `Gaussian`, `Laplace`,
and `ConditionalProbability`), and `PaperLib.NumericalAnalysis.FloatingPoint.Basic`
(`FloatingPoint.IsFloatRound`, `flAdd`, `flSub`, `flMul`):

- **Preliminaries (Section 2)**: IEEE-style floating-point arithmetic (`ArithExpr.flModel`,
  `absRoundoffErr`, bridges to `FloatingPoint.IsFloatRound`), first-order Taylor expansion around
  zero (`taylor_expansion_flModel`, `absRoundoffErr_le`), Markov's inequality (`markov_ineq`), and
  its higher-moment extension (`markov_abs_pow_ineq`, Theorem 2.1).
- **PN Decomposition & Symbolic Moments (Sections 4.1, Appendix A)**: Algorithm 1 (`pnDecomp`),
  Theorem 4.1 (`pnDecomp_correct`, `firstOrderTerm_le_pnDecomp`), factor-group reduction
  (`ReducedFactor`, `reduceVarGroup`), symbolic polynomial expectation over product measures
  (`symbolicExpectPoly`, `symbolicExpectPoly_eq_integral`), and closed-form raw, `posPart`, and
  `negPart` moments for uniform, truncated standard normal, and truncated Laplace laws.
- **Division-Free Algorithms (Section 4.2, Appendix C)**: Naive Markov (Algorithm 2, Theorem 4.2 via
  `nm_correct` and `nm_correct_strict`) and Central-Moment-Based synthesis (Theorem 4.3
  `cmb_flag_bound`, Algorithm 3, monotonicity `antitoneOn_cmbFlagSym` / `strictAntiOn_cmbFlagSym`,
  Theorem 4.4 `cmb_correct` / `cmb_correct_strict`).
- **Fractional & Nested-Division Expressions (Section 4.3)**: Denominator clearance (Lemma 4.5
  `firstOrderTerm_div_eq_div_sq_of_isConstDivFree` and Remark 2 `firstOrderTerm_eq_div_commonDenPoly_sq`),
  fractional CMB flag bound (Theorem 4.6 `div_flag_bound`, `general_div_flag_bound`), and Extended
  CMB (Algorithm 4, Theorem 4.7 `div_correct` / `div_correct_of_rightEndpoint`).
- **Range Partition, SMT Pruning, and Second-Order Bounding (Section 4.4, Appendices D–E)**:
  Algorithm 5 (`symbolicPartitionFlag`, `partitionFlag`), Theorem 4.8 (`partition_correct`,
  `cmb_partition_correct`, `div_partition_correct`), Remark 3 (`nm_partition_eq_global`),
  Remark 4 (scoped expression domain without transcendentals), Appendix D brute-force second-order
  bound (`ArithExpr.bfBound`, `rem2_le_bfBound`, `nm_correct_bfBound`), and Appendix E Remark 5
  SMT sub-region pruning (`smtPrunedPartitionFlag_nonneg_prob_le`, `smtPrunedPartitionFlag_pos_prob_le`).
- **Worked Examples (Sections 2.3, 3.1, 3.2, 4.4)**: Full derivations and certified round-off
  bounds for Example 2.2 (`PolyExamples.lean`) and Example 2.3 (`DivExamples.lean`,
  `DivRefinementExamples.lean`), including direct proofs of the second-order bounds `3.56e-15` and
  `1.47e-14`.

Minor computational and statement discrepancies identified during formalization are logged with
machine-checked witnesses and sharp amended theorems in `## Formalization Notes`.
Section 5 and Appendix E empirical benchmark timings/ratios comparing `ProbTaylor` (OCaml) against
`PAF`, `PrAn`, `FPTaylor`, and `GELPIA` software executions are outside the scope of mathematical
theorems, while the mathematical bounds underlying those components are formalized above.

## Module Map

| File | Mathematical Content & Source Correspondence |
|:--- |:--- |
| `Papers/arxiv_2605_04232.lean` | Public umbrella exporting all modules below |
| `Papers/arxiv_2605_04232/ConcentrationCore.lean` | Markov/CMB/fractional flag bounds, bisection, range partition (Thm 2.1, 4.3, 4.6, 4.8; App C) |
| `Papers/arxiv_2605_04232/DistributionMoments.lean` | Uniform, truncated normal, and truncated Laplace `posPart`/`negPart` moments (App A) |
| `Papers/arxiv_2605_04232/ArithExpr.lean` | Expression AST, `flModel`, sensitivities, `bfBound` (Sec 2.1, 2.2; App D) |
| `Papers/arxiv_2605_04232/TaylorExpansion.lean` | Second-order Taylor theorem for `flModel` and `absRoundoffErr_le` (Sec 2.2) |
| `Papers/arxiv_2605_04232/PNDecomposition.lean` | PN decomposition, factor reduction, symbolic product expectation (Alg 1, Thm 4.1; App A) |
| `Papers/arxiv_2605_04232/FractionalClearance.lean` | Single- and nested-division denominator clearance (Lem 4.5; Rem 2) |
| `Papers/arxiv_2605_04232/Algorithms.lean` | NM, CMB, Extended CMB, Partition, SMT pruning, `bfBound` bridge (Algs 2–5, Thms 4.2–4.4, 4.6–4.8) |
| `Papers/arxiv_2605_04232/ExamplesSetup.lean` | IEEE single-precision constants and uniform product integral helpers |
| `Papers/arxiv_2605_04232/PolyExamples.lean` | Worked Example 2.2: polynomial Taylor, NM/CMB bounds, 2-bin/4-bin partitions (Sec 3.1, 4.4) |
| `Papers/arxiv_2605_04232/DivExamples.lean` | Worked Example 2.3: Section 3.2 moments, order-2 note, order-4 certificate |
| `Papers/arxiv_2605_04232/DivRefinementExamples.lean` | Worked Example 2.3: Algorithm 4, 2-bin `x_2` partition at order 2, total error bounds |

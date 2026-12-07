# Formalization of *An Abstraction-guided Approach to Scalable and Rigorous Floating-Point Error Analysis* (`arXiv:2004.11960v1`)

## Formalization Notes

The notes below record mathematical discrepancies observed in the compiled LaTeX source of
Arnab Das, Ian Briggs, Ganesh Gopalakrishnan, Pavel Panchekha, and Sriram Krishnamoorthy,
*An Abstraction-guided Approach to Scalable and Rigorous Floating-Point Error Analysis*
(`arXiv:2004.11960v1`), together with compiling counterexamples in
`Papers/arxiv_2004_11960/ErrataCounterexamples.lean` and the amended formulations used in the
formalization.

### 1. Product vs. Sum Aggregation Across Subexpressions (`contributions.tex`, Section 2, lines 337–343)

- **Compiled statement**: For subexpressions $\mathcal{E}_1, \dots, \mathcal{E}_K$ with
  effective path strengths $\mathcal{S}_i = \sum_{j=1}^M p_j$ and local errors
  $\mathcal{E}^{rr}_i$, `contributions.tex:337` writes the total output error as
  $\mathcal{E}^{rr} = \Pi_{i=1}^{K}\; \mathcal{S}_i \cdot \mathcal{E}^{rr}_i$ and compares
  concretizations of $\Pi_{i=1}^{K}\; \mathrm{abs}(\mathcal{S}_i \cdot \mathcal{E}^{rr}_i)$ and
  $\Pi_{i=1}^{K}\; \mathrm{abs}(\mathcal{S}_i) \cdot \mathrm{abs}(\mathcal{E}^{rr}_i)$
  (`contributions.tex:342-343`).
- **Note**: First-order error propagation aggregates contributions across subexpressions
  additively via $\sum_{i=1}^K \mathcal{S}_i \cdot \mathcal{E}^{rr}_i$ (matching
  `contributions.tex:170` and Equations `(3)`–`(5)` in `illustrative-example.tex`), rather than
  multiplicatively. Taking a product of $K$ $O(\mathbf{u})$ local error terms produces an
  $O(\mathbf{u}^K)$ quantity that strictly underestimates the true accumulated error when
  $K \ge 2$ and $\mathbf{u} < 1$.
- **Counterexample and formalization**: `erratum_product_vs_sum_counterexample` in
  `Papers/arxiv_2004_11960/ErrataCounterexamples.lean` constructs a two-node instance ($K = 2$)
  with $\mathcal{S}_0 = \mathcal{S}_1 = 1$ and $\mathcal{E}^{rr}_0 = \mathcal{E}^{rr}_1 =
  \mathbf{u} = 2^{-53}$, verifying $\prod_{i=1}^2 |\mathcal{S}_i \mathcal{E}^{rr}_i| =
  \mathbf{u}^2 < 2\mathbf{u} = \left|\sum_{i=1}^2 \mathcal{S}_i \mathcal{E}^{rr}_i\right|$.
  `FloatingPointModel.lean` formalizes the additive aggregation (`boxSupAbs_sum_le` and
  `boxSupAbs_mul_le`).

### 2. Taylor Index Typo and Concolic $\alpha$-Sum Absolute Values (`error-analysis.tex`, Section 4, lines 64, 72, and Equation `(11)`, lines 247–253)

- **Compiled statement**: In `error-analysis.tex:64, 72`, the final operand in $f_n(\dots)$ is
  printed as $s_{i-1} + e_{s_{n-1}}$. In Equation `(11)` (`error-analysis.tex:249-252`), the
  ground-abstracted sum over $s_j \in \alpha$ is written as
  $\left|\sum_{s_j \in \alpha} \frac{\partial s_n}{\partial s_j} E^{tr}(s_i)\right|$.
- **Note**: The index $s_{i-1}$ on lines 64 and 72 should read $s_{n-1}$. More
  substantially, in Equation `(11)` (besides printing $s_i$ inside $E^{tr}(s_i)$ in place of
  $s_j$), placing absolute-value bars outside the sum over $\alpha$ is unsound: because each
  abstracted node $s_j \in \alpha$ has only a magnitude bound $|e_{s_j}| \le E^{tr}(s_j)$ rather
  than a signed error expression, opposite-signed partial derivatives can cancel inside the outer
  absolute value while the actual node errors add constructively.
- **Counterexample and formalization**: `erratum_concolic_alpha_abs_counterexample` in
  `Papers/arxiv_2004_11960/ErrataCounterexamples.lean` constructs a concrete 3-step
  `StraightLineProgram 0 3` ($s_0 = 1$, $s_1 = 1$, $s_2 = s_0 - s_1$) with $\delta = (\mathbf{u},
  -\mathbf{u}, 0)$, $\alpha = \{0, 1\}$, and sound bounds $E^{tr}(s_0) = E^{tr}(s_1) = \mathbf{u}$,
  for which the outer-abs expression cancels to $0$ while the true error magnitude is
  $2\mathbf{u}$. `ErrorAnalysis.lean` (`abs_totalError_concolic_partition_le`) formalizes the
  amended bound $\sum_{s_j \in \alpha} \left|\frac{\partial s_n}{\partial s_j}\right| E^{tr}(s_j)$.

### 3. FFT $L^\infty$ Prefactor Evaluation and Rounding (`fft.tex`, Section 6, lines 41, 59–63, and 94–97)

- **Compiled statement**: In `fft.tex:41`, the second norm relation is printed as
  $\|Z\|_2 \le \sqrt{n}\|Z\|_\infty$ (with lowercase $n$ and output $Z$ in place of the input
  relation $\|z\|_2 \le \sqrt{N}\|z\|_\infty$ used to derive Equation `(14)`,
  $\|Z - \hat{Z}\|_\infty \le B \cdot N \sqrt{2}\|z\|_\infty$). In `fft.tex:59-63`, for a
  $1024$-point FFT with input samples in the interval $[0, 1]$ and $B \approx 30.99\,\mathbf{u}$,
  the text prints an intermediate bound of $78200\,\mathbf{u}$ (`fft.tex:60`) before concluding
  $4.98 \times 10^{-12}$ at $\mathbf{u} = 2^{-53}$ (`fft.tex:63`). Later in `fft.tex:94-97`, from
  $E_R \le 7.89 \times 10^{-13}$ and $E_I \le 7.67 \times 10^{-13}$, the text writes
  $E_T \le 1.1\text{E-}12$.
- **Note**: For complex input samples whose real and imaginary components lie in $[0, 1]$, each
  sample satisfies $|z_k| \le \sqrt{2}$, so $\|Z - \hat{Z}\|_\infty \le B \cdot N \|z\|_\infty
  \le B \cdot N \sqrt{2}$ (explaining the $\sqrt{2}$ factor in Equation `(14)`). Evaluating
  $B \cdot N \sqrt{2}$ with $B = 30.99\,\mathbf{u}$ and $N = 1024$ yields
  $30.99 \times 1024 \times \sqrt{2}\,\mathbf{u} \approx 44878.31\,\mathbf{u}$, which at
  $\mathbf{u} = 2^{-53}$ equals $4.9825 \times 10^{-12}$ (matching `4.98E-12` in `fft.tex:63`),
  whereas $78200 \times 2^{-53} \approx 8.68 \times 10^{-12}$. In `fft.tex:97`,
  $\sqrt{(7.89 \times 10^{-13})^2 + (7.67 \times 10^{-13})^2} =
  \sqrt{1.21081 \times 10^{-24}} \approx 1.100368 \times 10^{-12}$, which rounds to `1.1E-12` at
  two significant digits but strictly exceeds $1.1 \times 10^{-12}$.
- **Counterexample and formalization**: `erratum_fft_prefactor_discrepancy` in
  `Papers/arxiv_2004_11960/ErrataCounterexamples.lean` verifies
  $30.99 \cdot 1024 \cdot \sqrt{2} < 44880 < 78200$,
  $30.99 \cdot 1024 \cdot \sqrt{2} \cdot 2^{-53} < 4.99 \times 10^{-12}$, and
  $8.68 \times 10^{-12} < 78200 \cdot 2^{-53}$. `HeuristicsAndBenchmarks.lean` proves
  $\|Z - \hat{Z}\|_\infty \le B \cdot N \|z\|_\infty \le B \cdot N \sqrt{2} \|z\|_\infty$
  (`fft_lInf_error_bound`) and $\|Z - \hat{Z}\|_\infty \le B \cdot N \sqrt{2}\, M$ for
  componentwise real/imaginary bounds $|\mathrm{Re}\, z_k|, |\mathrm{Im}\, z_k| \le M$
  (`fft_lInf_error_bound_of_re_im_le`) using $\|z\|_2 \le \sqrt{N}\|z\|_\infty$, along with the
  sharp enclosure $1.1 \times 10^{-12} < \sqrt{E_R^2 + E_I^2} < 1.1004 \times 10^{-12}$
  (`fft_re_im_1024_enclosure`).

### 4. Relative Error Denominator Sign, Precision-Bits Orientation, and Shadow-Comparison Soundness (`fdtd-rel-error.tex`, Section 6, lines 14, 40, and Equation `(16)`, lines 82–90, 149–150)

- **Compiled statement**: `fdtd-rel-error.tex:14` defines relative error as
  $re(f) = |f - \tilde{f}| / f$ (omitting absolute value in the denominator, whereas Equation
  `(16)` in `fdtd-rel-error.tex:86-87` uses $|f_{dp}|$ and $|f_{qp}|$), and
  `fdtd-rel-error.tex:40` defines $\#\,\mathrm{bits\ lost} = p - \log_2(re(f) / \mathbf{u})$.
  For Equation `(16)` ($Q = qsat - qshadow$ with $qsat = E_{\max} / |f_{dp}|$ and
  $qshadow = |f_{qp} - f_{dp}| / |f_{qp}|$), `fdtd-rel-error.tex:149-150` states that $Q$ should
  always remain positive for soundness.
- **Note**: For $f < 0$, $|f - \tilde{f}| / f$ is negative rather than nonnegative. In
  addition, $p - \log_2(re(f) / \mathbf{u})$ decreases as $re(f)$ grows (equaling $p$ when
  $re(f) = \mathbf{u}$ and $0$ when $re(f) = 1$), measuring accurate significand bits retained
  rather than precision bits lost ($\log_2(re(f) / \mathbf{u})$). Finally, because $qsat$
  normalizes by the runtime double-precision denominator $|f_{dp}|$ whereas $qshadow$ normalizes
  by the high-precision denominator $|f_{qp}|$, an absolute-error bound $|f_{qp} - f_{dp}| \le
  E_{\max}$ alone does not imply $Q \ge 0$ when $|f_{dp}| > |f_{qp}|$ (for example, $f_{qp} = 1$,
  $f_{dp} = 1.1$, $E_{\max} = 0.1$ satisfies $|f_{qp} - f_{dp}| \le E_{\max}$ while
  $Q = \frac{1}{11} - \frac{1}{10} = -\frac{1}{110} < 0$). Ensuring $Q \ge 0$ requires either
  $|f_{dp}| \le |f_{qp}|$ or enough margin in $E_{\max}$ to offset the denominator ratio
  $|f_{dp}| / |f_{qp}| \le 1 + qshadow$.
- **Counterexample and formalization**: `erratum_rel_error_negative_denominator` and
  `erratum_bits_lost_orientation` in `Papers/arxiv_2004_11960/ErrataCounterexamples.lean` verify
  that for $f = -2$ and $\tilde{f} = -2(1 + \mathbf{u})$ ($\mathbf{u} = 2^{-53}$),
  $|f - \tilde{f}| / f = -\mathbf{u} < 0$ while $|f - \tilde{f}| / |f| = \mathbf{u}$, and that for
  $re(f) = 2^k \mathbf{u}$, $p - \log_2(re(f) / \mathbf{u}) = p - k$ while
  $\log_2(re(f) / \mathbf{u}) = k$. `HeuristicsAndBenchmarks.lean` formalizes
  `relError f f_hat = |f - f_hat| / |f|` alongside both `retainedBits` and `bitsLost`, characterizes
  `0 ≤ qDiff E_max f_dp f_qp` via `qDiff_nonneg_iff` ($|f_{qp} - f_{dp}| \cdot |f_{dp}| \le
  E_{\max} \cdot |f_{qp}|$ for $0 < |f_{dp}|, |f_{qp}|$), proves sufficient soundness under
  $|f_{dp}| \le |f_{qp}|$ (`qDiff_nonneg_of_bound`) and under the denominator-perturbation margin
  $|f_{qp} - f_{dp}| \cdot (1 + qShadow\, f_{qp}\, f_{dp}) \le E_{\max}$
  (`qDiff_nonneg_of_rel_margin`), and proves the nonnegative bit-difference equivalence
  `bitsLost_qSat_sub_qShadow_nonneg_iff` for `E_max > 0` and `f_qp ≠ f_dp`.

## Source & Attribution

- **Title**: *An Abstraction-guided Approach to Scalable and Rigorous Floating-Point Error Analysis*
- **Author(s)**: Arnab Das, Ian Briggs, Ganesh Gopalakrishnan, Pavel Panchekha, Sriram Krishnamoorthy
- **Copyright**: Copyright © 2020 Arnab Das, Ian Briggs, Ganesh Gopalakrishnan, Pavel Panchekha, Sriram Krishnamoorthy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2004.11960 (`arXiv:2004.11960v1`); arXiv cs.PL (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This Lean 4 formalization covers the mathematical definitions, error decompositions, first-order Taylor and reverse-mode automatic differentiation bounds, concolic node-abstraction soundness theorems, information-theoretic abstraction heuristics, and analytical benchmark bounds from the compiled LaTeX source of `arXiv:2004.11960v1` (`satire.tex` and its active `\input` files). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Included**:
  - Binary floating-point normal representations $s \cdot m \cdot 2^e$ on canonical `IsBinaryFloat`/`IsFiniteBinaryFloat` grids (including IEEE-754 single $p = 24$ and double $p = 53$), unit round-off $\mathbf{u} = \frac{1}{2}2^{1-p} = 2^{-p}$, standard rounding model $\circ(x \diamond y) = (x \diamond y)(1 + \delta)$ ($|\delta| \le \mathbf{u}$) for $\{+, -, \cdot, /\}$ and library transcendentals, affine arithmetic forms with self-subtraction cancellation, and effective path-strength factorization (`FloatingPointModel.lean`).
  - Illustrative AST analysis for $S = (x \cdot (x + y) + z) \cdot 3.5$ (Equations `(2)`–`(5)`), soundness of abstracting node $v_2$, and strict correlation loss when abstracting $v_1$ (`IllustrativeExample.lean`).
  - General causal straight-line programs (Equations `(6)`–`(11)`), first-order Taylor expansion with both explicit quadratic remainder bounds and asymptotic $O(\mathbf{u}^2)$ bounds, reverse-mode automatic differentiation chain-rule unrolling, concolic $(\alpha, \beta)$ partition bounds, and inductive cut-point abstraction soundness (`ErrorAnalysis.lean`).
  - Shannon depth/cost abstraction heuristics (Equation `(12)`), DQMOM algebraic canonicalization and interval enclosure bounds (Equation `(13)`), FFT $L^2 \to L^\infty$ error propagation and real/imaginary datapath bounds (Equation `(14)`), discrete Lorenz recurrence sensitivity and Lipschitz propagation (Equation `(15)`), and FDTD dynamic relative-error and precision-bits profile bounds (Equation `(16)`) (`HeuristicsAndBenchmarks.lean`).
  - Compiling counterexamples and repairs for formula and numerical discrepancies in the compiled source (`ErrataCounterexamples.lean` and `## Formalization Notes`).
- **Scope boundary**: Wall-clock execution times, external solver runtimes (Gelpia, FPTaylor, SimEngine), and Monte Carlo empirical simulation plots in Section 6 are experimental software benchmarks rather than mathematical theorems and are not formalized.

## Module Map

- [`Papers/arxiv_2004_11960/FloatingPointModel.lean`](Papers/arxiv_2004_11960/FloatingPointModel.lean): binary floating-point representation, rounding model (Equation `(1)`), affine forms, and path-strength factorization.
- [`Papers/arxiv_2004_11960/IllustrativeExample.lean`](Papers/arxiv_2004_11960/IllustrativeExample.lean): Section 3 AST decompositions (Equations `(2)`–`(5)`) and node abstraction trade-offs.
- [`Papers/arxiv_2004_11960/ErrorAnalysis.lean`](Papers/arxiv_2004_11960/ErrorAnalysis.lean): Section 4 causal straight-line program analysis, reverse-mode AD, concolic partitions, and cut-point abstraction soundness.
- [`Papers/arxiv_2004_11960/HeuristicsAndBenchmarks.lean`](Papers/arxiv_2004_11960/HeuristicsAndBenchmarks.lean): Section 5 heuristics and Section 6 DQMOM, FFT, Lorenz, and FDTD analytical bounds.
- [`Papers/arxiv_2004_11960/ErrataCounterexamples.lean`](Papers/arxiv_2004_11960/ErrataCounterexamples.lean): compiling counterexamples for source discrepancies documented in `## Formalization Notes`.
- `## Formalization Notes`: detailed notes on compiled source discrepancies and repairs.

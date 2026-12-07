# Distributed Finite-Time Termination of Consensus in the Presence of Delays

Lean 4 formalization of Mangal Prakash, Saurav Talukdar, Sandeep Attree, Vikas Yadav, and
Murti V. Salapaka, *Distributed Finite-Time Termination of Consensus in the Presence of Delays*
(`arXiv:1701.00021v1`).

## Formalization Notes

- **Section 3.B, Algorithm 1 (p. 5, lines 6–7 & 22–23), Theorem 3.2 (p. 6) & Section 4.A, Algorithm 2 (p. 7)** (`arXiv:1701.00021v1`, pp. 5–7, p. 14):
  1. Algorithm 1 resets its `MXP`/`MNP` auxiliary variables at each epoch $\theta T^*$ from the instantaneous node states $z_i \leftarrow x_i(\theta T^*)$ and $y_i \leftarrow x_i(\theta T^*)$, so the resulting spread $\beta(\theta) = \max_i x_i(\theta T^*) - \min_i x_i(\theta T^*)$ does not account for delayed values $x_j(\theta T^* - r)$ ($1 \le r \le \bar{\tau}$) still in transit.
     - Consequently, under the literal instantaneous reset, Algorithm 1 can terminate prematurely with $\beta(\theta) < \rho$ while the consensus error $|x_i(T_c) - \alpha|$ and post-termination spread still greatly exceed $\rho$ (`algo1_instant_premature_termination_counterexample`: 2-node complete digraph, doubly stochastic $P = \bigl[\begin{smallmatrix} 1/3 & 2/3 \\ 2/3 & 1/3 \end{smallmatrix}\bigr]$, unit off-diagonal delay $\bar{\tau} = 1$, $T^* = 3$, constant pre-history $[100, -100]^\top$, $\alpha = 0$, $\rho = 8$; triggers at $j = 1, T_c = 6$ with instantaneous spread $200/27 < 8$ while $|x_0(6) - 0| = 19900/729 > 8$).
     - Similarly, for Algorithm 2 with zero pre-history (`zeroPastInit`), initial instantaneous spreads for $x(0)$ and $w(0) = \mathbf{1}$ can vanish at $j = 0$, triggering premature termination at $T_c = T^*$ while violating Appendix C Equations (35)–(36) (`algo2_instant_premature_termination_counterexample`: same network with $x_0 = [100, 100]^\top$, $\alpha_0 = 60$, $\sigma_0 = 3/5$, $\rho = 1/10$; triggers at $j = 0, T_c = 3$ while $|x_0(3) - 60| = 320/27 > 1/10$ and $|w_0(3) - 3/5| = 16/135 > 1/10$).
     - **Formalization**: Initializing each epoch's `MXP` and `MNP` from the distributed local $\bar{\tau}$-horizon extrema `localHorizonMax` and `localHorizonMin` (Equations (2)–(3), already defined locally at every node) preserves the same reset period $T^*$ and yields $\bar{\alpha}(j) = M(j T^*)$, $\underline{\alpha}(j) = m(j T^*)$, and $\beta(j) = M(j T^*) - m(j T^*)$ (`algo1EpochMax_eq_horizonMax`, `algo1EpochMin_eq_horizonMin`, `algo1EpochSpread_eq_sub`). Combined with Lemma 3.1 / Lemma B.1, this certifies universal post-termination accuracy $|x_i(k') - \alpha| < \rho$ and $M(k') - m(k') < \rho$ for every termination time $T_c$ and all $k' \ge T_c$ (`algo1_termination_accuracy`, `theorem_3_2`, `theorem_3_2_timeVarying`), and couples Algorithm 2 termination directly to Appendix C's ratio-error bound (`algorithm_2_termination_accuracy`, `algorithm_2_finite_time_termination`, `algorithm_2_achieves_tolerance`).
  2. In Section 4.A (p. 6, col. 2), the paper chooses doubly stochastic weight matrices so that both Theorem 4.1 (column-stochastic) and Algorithm 1 (row-stochastic) apply simultaneously; the formalization reflects this explicitly via `IsAverageConsensusSetup`.

- **Section 4.A, Eqs. (16)–(18) & Appendix C, Eqs. (34)–(36)** (`arXiv:1701.00021v1`, pp. 6–7, p. 14):
  1. The two-sided ratio enclosure
     $$\frac{\tilde{\alpha} - \rho}{\tilde{\sigma} + \rho} \le c = \frac{\alpha}{\sigma} \le \frac{\tilde{\alpha} + \rho}{\tilde{\sigma} - \rho}$$
     and its rewritten percentage form in Equations (16)–(18) implicitly assume both $\rho < \tilde{\sigma}$ (so that $\tilde{\sigma} - \rho > 0$) and $\rho \le \tilde{\alpha}$ (equivalently $\tilde{\alpha} - \rho \ge 0$, ensuring $0 \le \alpha$ when deriving the cross-multiplied inequalities).
     - When initial conditions have negative total sum ($\sum_{i \in V} x_0(i) < 0$, e.g. negating Section 5.A's 4-node ring initial state to $x(0) = [-50, -70, -150, -30]^\top$, where $\alpha = -300/7 < 0$, $\sigma = 4/7 > 0$, $c = -75$), or when $\alpha = 0$ with $|\tilde{\alpha}| < \rho$, both bounds in the two-sided enclosure can fail even for small positive $\rho < \tilde{\sigma}$ (counterexamples: `appendix_C_negative_sum_counterexample` in `FiniteTimeTermination.lean` and `ring4_negative_init_counterexample` in `Examples.lean`).
     - Similarly, if $\rho \ge \tilde{\sigma}$, $\tilde{\sigma} - \rho \le 0$ reverses the upper bound even when $\tilde{\alpha} > 0$ (`appendix_C_large_rho_counterexample` in `FiniteTimeTermination.lean`).
     - **Formalization**: The sharp universal error bound
       $$\left|\frac{\tilde{\alpha}}{\tilde{\sigma}} - \frac{\alpha}{\sigma}\right| \le \frac{\rho(|\tilde{\alpha}| + \tilde{\sigma})}{\tilde{\sigma}(\tilde{\sigma} - \rho)}$$
       holds for all $\alpha, \tilde{\alpha} \in \mathbb{R}$ (positive, zero, or negative) whenever $|\tilde{\alpha} - \alpha| \le \rho$, $|\tilde{\sigma} - \sigma| \le \rho$, and $0 < \rho < \tilde{\sigma}$, and converges to $0$ as $\rho \to 0^+$ (`appendix_C_universal_bound` and `appendix_C_tendsto_zero`).
  2. In the unnumbered absolute-value inequality immediately following Equation (18) (p. 7, col. 1),
     $$\left|\frac{x_i(k)}{w_i(k)} - c\right| \le \frac{\tilde{\alpha}}{\tilde{\sigma}} - \frac{\tilde{\alpha}}{\tilde{\sigma}}\left(\frac{1 + \frac{\rho}{\tilde{\alpha}}}{1 - \frac{\rho}{\tilde{\sigma}}}\right),$$
     the subtraction order on the right-hand side is reversed relative to Equations (16)–(18): for $\tilde{\alpha} > 0$ and $0 < \rho < \tilde{\sigma}$, $\frac{1 + \rho/\tilde{\alpha}}{1 - \rho/\tilde{\sigma}} > 1$, so the printed right-hand side evaluates to $-\frac{\rho(\tilde{\alpha} + \tilde{\sigma})}{\tilde{\sigma}(\tilde{\sigma} - \rho)} < 0$, which is strictly negative and cannot upper-bound a nonnegative absolute value (`section_4_post_eq18_sign_counterexample`). Taking the opposite sign yields $\frac{\tilde{\alpha}}{\tilde{\sigma}}\left(\frac{1 + \rho/\tilde{\alpha}}{1 - \rho/\tilde{\sigma}}\right) - \frac{\tilde{\alpha}}{\tilde{\sigma}} = \frac{\rho(\tilde{\alpha} + \tilde{\sigma})}{\tilde{\sigma}(\tilde{\sigma} - \rho)} > 0$, or more generally $\frac{\rho(|\tilde{\alpha}| + \tilde{\sigma})}{\tilde{\sigma}(\tilde{\sigma} - \rho)}$ across all $\tilde{\alpha} \in \mathbb{R}$ (`appendix_C_universal_bound` and `appendix_C_ratio_bounds`).

## Source & Attribution

- **Title**: *Distributed Finite-Time Termination of Consensus in the Presence of Delays*
- **Author(s)**: Mangal Prakash, Saurav Talukdar, Sandeep Attree, Vikas Yadav, Murti V. Salapaka
- **Copyright**: Copyright © 2017 Mangal Prakash, Saurav Talukdar, Sandeep Attree, Vikas Yadav, Murti V. Salapaka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1701.00021 (`arXiv:1701.00021v1`); arXiv math.OC (submitted 2016-12-30, posted 2017-06-21)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal results are proved in Lean 4 under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms, including
self-contained proofs of the external asymptotic consensus results cited in Theorem 2.1 and
Theorem 4.1.

- **Sections 2–4 & Appendices A–C**: Completely formalized, covering standing assumptions A1–A5
  and B1–B4, fixed and time-varying bounded-delay consensus dynamics (Equations (1), (13)–(14),
  and (26)), ratio consensus (`ratioConsensusSeq`, Definition 2, Theorem 4.1), Lemmas 3.1–3.6,
  Lemmas B.1–B.3, Theorems 2.1, 3.1, 3.2, and 4.1, Corollaries 3.1–3.2, Remarks 1–4, finite-time
  convergence of the Maximum and Minimum Consensus Protocols (`MXP` and `MNP`), horizon-initialized
  Algorithm 1 and Algorithm 2 finite-time termination with universal post-termination accuracy,
  the repaired universal average-consensus ratio deviation bound (`appendix_C_universal_bound`),
  and the positive-regime Appendix C bounds (Equations (16)–(18) and (35)–(36)).
- **Formalization notes**: See `## Formalization Notes` above for the instantaneous-vs-horizon
  `MXP`/`MNP` reset analysis in Algorithms 1–2 (`algo1_instant_premature_termination_counterexample`,
  `algo2_instant_premature_termination_counterexample`), the domain guards $\rho < \tilde{\sigma}$
  and $\rho \le \tilde{\alpha}$ in Equations (16)–(18) / Appendix C, and the reversed sign in the
  unnumbered display after Equation (18).
- **Section 5**: Section 5.A's 4-node directed ring network (Figure 1(a)) and 5-node network
  (Figure 1(b)) are formalized with verified strong connectivity, graph diameters, doubly
  stochastic weight matrices, ratio consensus (`AchievesAverageConsensus`, exact limits), and
  finite-time termination with stopping-time accuracy of Algorithm 2
  (`ring4_algorithm_2_terminates`, `net5_algorithm_2_terminates`), as well as the negative
  counterexample showing single-variable delayed consensus fails average consensus
  (`ring4_single_not_achievesAverageConsensus`). Section 5.B describes physical Raspberry Pi / HTTP
  hardware measurements and empirical latency plots, which are outside the scope of formal
  mathematical proof.

## Module Map

All declarations live in `namespace Papers.arxiv_1701_00021` across five modules:

- [`Defs.lean`](Papers/arxiv_1701_00021/Defs.lean): Network assumptions A1–A5 and B1–B4, delayed linear consensus
  trajectories (`delayedConsensusSeq`, `fixedDelayConsensusSeq`, `ratioConsensusSeq`), consensus
  and average-consensus predicates (Definitions 1 and 2), finite-horizon extrema (Equations
  (2)–(5)), reset period $T^* = D(1 + \bar{\tau}) + \bar{\tau}$, `MXP`/`MNP` sequences (Equations
  (9)–(12)), and horizon-initialized (plus literal instantaneous-reset) Algorithm 1 / Algorithm 2
  termination criteria.
- [`ConsensusBounds.lean`](Papers/arxiv_1701_00021/ConsensusBounds.lean): Horizon invariance and strict contraction bounds
  for time-varying and fixed delays (Lemmas B.1–B.3 and 3.1–3.3), Theorem 3.1, Corollaries
  3.1(a)–(b) and 3.2, geometric decay of the horizon spread, and an unconditional proof of
  Theorem 2.1.
- [`MaxMinProtocol.lean`](Papers/arxiv_1701_00021/MaxMinProtocol.lean): Invariance and vertex persistence of initial
  network extrema (Lemma 3.4), finite-time exact convergence of `MXP` and `MNP` in
  $D(1 + \bar{\tau})$ steps (Lemma 3.5), and exact epoch evaluation identities for
  horizon-initialized (`algo1EpochMax_eq_horizonMax`, `algo1EpochMin_eq_horizonMin`,
  `algo1EpochSpread_eq_sub`) and instantaneous-reset Algorithm 1.
- [`FiniteTimeTermination.lean`](Papers/arxiv_1701_00021/FiniteTimeTermination.lean): Convergence of Algorithm 1 epoch
  bounds (Lemma 3.6), finite-time termination and universal post-termination accuracy of
  Algorithm 1 (`algo1_termination_accuracy`, `theorem_3_2`, Remark 4), instantaneous-reset
  premature-termination counterexamples, mass conservation for column-stochastic delayed
  iterations, Perron–Frobenius similarity reduction proving Theorem 4.1 and
  `AchievesAverageConsensus (ratioConsensusSeq P τ)`, universal and positive-regime Appendix C
  error bounds (`appendix_C_universal_bound`, `appendix_C_ratio_bounds`, `appendix_C_tendsto_zero`)
  with counterexamples, and Algorithm 2 finite-time termination, stopping-time accuracy, and
  end-to-end $\varepsilon$-accuracy (`algorithm_2_termination_accuracy`,
  `algorithm_2_finite_time_termination`, `algorithm_2_achieves_tolerance`).
- [`Examples.lean`](Papers/arxiv_1701_00021/Examples.lean): Concrete instantiations and verification of the 4-node directed
  ring (Figure 1(a)) and 5-node network (Figure 1(b)) from Section 5.A, including exact ratio
  limits, Algorithm 2 termination with accuracy bounds, single-variable non-average-consensus
  counterexample, and negative-sum counterexample.

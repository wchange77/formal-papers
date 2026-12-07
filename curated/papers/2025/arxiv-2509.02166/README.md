# Beamforming Design for Pinching Antenna Systems with Multiple Receive Antennas

This directory formalizes the mathematical model, placement optimization results, algorithmic
guarantees, and asymptotic analysis of Enzhi Zhou, Yue Xiao, Ziyue Liu, Sotiris A. Tegos,
Panagiotis D. Diamantoulakis, and George K. Karagiannidis,
*"Beamforming Design for Pinching Antenna Systems with Multiple Receive Antennas"*
(`arXiv:2509.02166v1`), in Lean 4 under standard Lean axioms.

## Formalization Notes

The notes below record statement discrepancies noted while formalizing the compiled source
`Multiple_Receive_Antenna_PAS_v3.tex` of Enzhi Zhou, Yue Xiao, Ziyue Liu, Sotiris A. Tegos,
Panagiotis D. Diamantoulakis, and George K. Karagiannidis,
*"Beamforming Design for Pinching Antenna Systems with Multiple Receive Antennas"*
(`arXiv:2509.02166v1`), together with compiling counterexamples and amended statements proved
under standard Lean axioms.

### 1. Post-MRC Effective SNR Power-Splitting Factor (Section II, after Eq. (4))

- **Source location**: `Multiple_Receive_Antenna_PAS_v3.tex`, Section II, lines 191–195
  (immediately following Eq. (4)).
- **Statement in source**: Eq. (3)–(4) split total transmit power $P$ uniformly across $N$
  pinching antennas, yielding the MRC combined output
  $y = \sqrt{P / N}\,\|\mathbf{h}\| s + \tilde{w}$ with normalized transmit symbol $s$ and
  post-processing noise $\tilde{w} \sim \mathcal{CN}(0, \sigma_n^2)$. Line 195 defines
  $\tilde{\gamma} = P / \sigma_n^2$ and writes the effective received SNR as
  $\gamma = \|\mathbf{h}\|^2 \tilde{\gamma}$, omitting the $1 / N$ power-allocation factor.
- **Counterexample and comparison**: Under Eq. (4), the signal-to-noise power ratio is
  $(\|\mathbf{h}\|^2 / N)(P / \sigma_n^2)$ (`physicalReceivedSnr`), which for $N \ge 2$, $P > 0$,
  $\sigma_n^2 > 0$, and $\|\mathbf{h}\|^2 > 0$ is strictly smaller than
  $\|\mathbf{h}\|^2 (P / \sigma_n^2)$ (`paperEffectiveSnr`). This strict inequality is proved in
  general in `physicalReceivedSnr_lt_paperEffectiveSnr` (and `physicalReceivedSnr_ne_paperEffectiveSnr`)
  and instantiated on an explicit feasible two-PA system ($N = 2, M = 1$) in
  `physicalReceivedSnr_lt_paperEffectiveSnr_two_pa_witness` (`SystemModel.lean`).
- **Formalized statement**: Both `physicalReceivedSnr` and `paperEffectiveSnr` are formalized in
  `SystemModel.lean`. For any fixed $N > 0$, $P > 0$, and $\sigma_n^2 > 0$, maximizing either SNR
  expression (as well as the achievable rate $\log_2(1 + \gamma)$) over feasible placements is
  proved strictly equivalent to maximizing $\|\mathbf{h}\|^2$
  (`physicalReceivedSnr_le_iff`, `achievableRate_physicalReceivedSnr_le_iff`,
  `isOptimalPlacement_iff_maximizes_snr`), leaving Problem (P1) unchanged.

### 2. Array-Span Condition in Symmetric Central Placement (Section III, Lemma 2)

- **Source location**: `Multiple_Receive_Antenna_PAS_v3.tex`, Section III, Lemma 2 (lines 253–262).
- **Statement in source**: Lemma 2 states that whenever the user receive antennas are
  symmetrically deployed around $\tilde{x}_c = 0.5(\tilde{x}_1 + \tilde{x}_M)$, the coordinate
  $x = \tilde{x}_c$ globally maximizes $L(x) = \sum_{m=1}^M ((x - \tilde{x}_m)^2 + d^2)^{-1}$.
  Its proof shows $L'(\tilde{x}_c) = 0$ by symmetric pair cancellation and concludes global
  optimality from stationarity without including the array-span condition
  $\tilde{x}_M - \tilde{x}_1 < d / \sqrt{3}$ established in Lemma 1(2).
- **Counterexample**: When the receive-antenna span exceeds the concavity threshold, $L(x)$
  becomes bimodal and $\tilde{x}_c$ is a strict local minimum rather than a global maximum. For
  $M = 2$, $d = 1 > 0$, and the monotone symmetric array $\tilde{x} = [-1, 1]$ centered at
  $\tilde{x}_c = 0$ (`isSymmetricArray_two`, `monotone_two`), stationarity $L'(0) = 0$ holds
  (`pathLossDeriv_center_eq_zero`), yet $L(0) = 1 < 6 / 5 = L(1)$, disproving global optimality at
  $x = 0$ (`not_isMaxOn_pathLossObjective_two_counterexample` in `CentralPlacement.lean`).
- **Formalized statement**: For $M = 2$ ($\tilde{x} = [-a, a]$ with $d > 0, a \ge 0$),
  `isMaxOn_pathLossObjective_two_iff` proves the sharp characterization that $x = 0$ globally
  maximizes $L$ on $\mathbb{R}$ if and only if $a \le d / \sqrt{3}$. For arbitrary $M \ge 1$,
  `isMaxOn_pathLossObjective_center` and `isMaxOn_pathLossObjective_center_of_monotone` prove that
  under the Lemma 1(2) width bound $\tilde{x}_M - \tilde{x}_1 < d / \sqrt{3}$, $\tilde{x}_c$ is
  the unique global maximizer of $L$ on $\mathbb{R}$ (verified for all Section IV simulation
  arrays in `Asymptotics.lean`).

### 3. Inward Neighbor Indexing and Reference-Phase Wrapping (Section III.B, Eq. (16) & Proposition 1)

- **Source location**: `Multiple_Receive_Antenna_PAS_v3.tex`, Section III.B:
  - Eq. (16) (lines 305–308);
  - Proposition 1 and Eq. (17) (lines 315–336);
  - Remark 1 (lines 338–344).
- **Statements in source**:
  1. Eq. (16) defines the feasible-region boundary for antenna $n \ne N / 2$
     as $x_n^s = x_{n-1} + \mathrm{sgn}(n - N / 2)\frac{\lambda}{2}$. Under the center-outward
     order $\pi = [N / 2, N / 2 + 1, \ldots, N, N / 2 - 1, \ldots, 1]$
     (Eq. (6)), antennas on the left branch $n < N / 2$ are placed
     from the center downward toward $n = 1$, so $x_{n-1}$ has not yet been placed (and is
     unindexed at $n = 1$), whereas the already-placed inward neighbor is $x_{n+1}$.
  2. Proposition 1 (Eq. (17)) writes the linearized candidate position as
     $x^o_{m,\pi(k),|z|} \approx (\tilde{\Theta}_{m,k-1} + 2 z \pi - \theta_{m,\pi(k)}^s) /
     \theta'_{m,\pi(k)} + x_{\pi(k)}^s$ with wrapped $\tilde{\Theta}_{m,k-1} \in [0, 2\pi)$ and
     unwrapped reference phase $\theta_{m,\pi(k)}^s$, and states (line 335 and Remark 1) that
     taking $z > 0$ ($z = 1$) for $\pi(k) > N / 2$ and $z < 0$ ($z = -1$) for $\pi(k) < N / 2$
     yields feasible outward positions.
- **Counterexamples**:
  1. On the left branch ($N = 6, n = 2 < N / 2$), imposing $x_2 \le x_1 - \lambda / 2$ (or
     $x_2 = x_1 - \lambda / 2$) yields $x_2 - x_1 < \lambda / 2$ whenever $\lambda > 0$, violating
     Eq. (5b) (`literalRefBoundary_violates_spacing` and
     `literalRefBoundary_violates_spacing_at_eq` in `PhaseAlignment.lean`).
  2. Because unwrapped $\theta_{m,\pi(k)}^s$ contains the waveguide propagation term
     $\frac{2\pi}{\lambda_g}(x_{\pi(k)}^s - x_f)$ and exceeds $2\pi$ whenever
     $x_{\pi(k)}^s - x_f \ge \lambda_g$, setting $z = 1$ with $\tilde{\Theta}_{m,k-1} \in [0, 2\pi)$
     places the candidate strictly to the left of $x_{\pi(k)}^s$
     (`candidatePosition_unwrapped_lt_ref_counterexample` and the concrete Section III.B
     physical-parameter witness `candidatePosition_unwrapped_channelPhaseDelay_lt_ref` in
     `PhaseAlignment.lean`).
- **Formalized statement**: `refBoundary` (`PhaseAlignment.lean`) references the already-placed
  inward neighbor ($x_{n-1} + \lambda / 2$ right of center and $x_{n+1} - \lambda / 2$ left of
  center), which is proved to guarantee $x_{i+1} - x_i \ge \lambda / 2$ across the entire array
  (`spacing_of_step_bounds`). Wrapping $\theta_{m,\pi(k)}^s$ into $[0, 2\pi)$ via `wrapTwoPi`
  (or equivalently indexing outward branches from `zStart` in `TwoStagePlacement.lean`) preserves
  modulo-$2\pi$ phase alignment while ensuring $x > x_{\pi(k)}^s$ for $z > 0$ and
  $x < x_{\pi(k)}^s$ for $z < 0$ (`candidatePosition_gt_ref_of_wrapped`,
  `candidatePosition_lt_ref_of_wrapped`, `singleAntennaStepPosition_feasible`,
  `antennaCandidateSet_subset_Ici`, `antennaCandidateSet_subset_Iic`). Additionally, Proposition 1's
  approximated slope `phaseDerivApprox` (Eq. (19)(a)) relies on the prose small-lateral-offset
  condition (line 335); precisely, `phaseDerivApprox > 0` holds if and only if
  $\tilde{x}_m - x_{\pi(k)}^s < n_{\mathrm{eff}} d$ (`phaseDerivApprox_pos_iff`, implied by
  $|x_{\pi(k)}^s - \tilde{x}_m| < d$ when $n_{\mathrm{eff}} \ge 1$ via
  `phaseDerivApprox_pos_of_abs_lt`), and turns nonpositive when
  $n_{\mathrm{eff}} d \le \tilde{x}_m - x_{\pi(k)}^s$ (`phaseDerivApprox_nonpos_of_le`).

### 4. Pointer Index Difference vs. Spatial Span in Algorithm 1 (Section III.C)

- **Source location**: `Multiple_Receive_Antenna_PAS_v3.tex`, Section III.C, Eq. (20)
  (referred to informally below as Problem (P2); lines 406–410) and Algorithm 1 (lines 412–433).
- **Statement in source**: Eq. (20) (Problem (P2)) seeks a covering subset $\mathcal{S}^o$
  minimizing the spatial coordinate span $\max(\mathcal{S}) - \min(\mathcal{S})$ subject to
  $\mathcal{X}_m \cap \mathcal{S} \ne \emptyset$ for all $m = 1, \ldots, M$. In Algorithm 1
  (lines 423–426), however, the incumbent update test is written in terms of the sorted-array
  pointer index difference `p_R - p_L < W_min` and `W_min = p_R - p_L` rather than the coordinate
  difference $x_{p_R} - x_{p_L} < W_{\min}$.
- **Counterexamples**: Because merged candidate coordinates across distinct receive antennas are
  non-uniformly spaced, minimizing pointer index difference fails to minimize spatial span:
  - For $M = 2$ with uniform cardinality $\tilde{Z} = 2$ ($\mathcal{X}_0 = \{0, 10\}$,
    $\mathcal{X}_1 = \{5, 11\}$, `counterexampleX2`), strict index-difference comparison selects
    $\{0, 5\}$ (span $5$) over the optimal covering pair $\{10, 11\}$ (span $1$)
    (`not_isMinRangeSelection_slidingWindowIndexDiffSelect_two` in `SlidingWindow.lean`).
  - For $M = 3$, both the variable-size array $\mathcal{X}_0 = \{0, 10\}$,
    $\mathcal{X}_1 = \{2.5, 10.1, 10.15\}$, $\mathcal{X}_2 = \{5, 10.2\}$ (`counterexampleX3`) and
    the uniform-cardinality ($\tilde{Z} = 3$) array $\mathcal{X}_0 = \{-10, 0, 10\}$,
    $\mathcal{X}_1 = \{2.5, 10.1, 10.15\}$, $\mathcal{X}_2 = \{5, 10.2, 20\}$
    (`counterexampleX3Uniform`, `counterexampleX3Uniform_card`) yield a suboptimal window
    $\{0, 2.5, 5\}$ with strictly smaller index difference ($2 < 3$) yet spatial span $5$, whereas
    the unique global minimum-range covering window $\{10, 10.1, 10.15, 10.2\}$ has spatial span
    $0.2$ (`not_isMinRangeSelection_slidingWindowIndexDiffSelect_three`,
    `not_isMinRangeSelection_slidingWindowIndexDiffSelect_three_uniform`,
    `isMinRangeSelection_counterexampleX3Uniform_opt`).
- **Formalized statement**: `slidingWindowSelect` and `slidingWindowSelectList` (`SlidingWindow.lean`)
  track the spatial span `indexWindowSpan` ($x_{p_R} - x_{p_L}$) and are proved globally optimal for
  Eq. (20) (Problem (P2)) whenever $M > 0$ and each $\mathcal{X}_m$ is nonempty
  (`isMinRangeSelection_slidingWindowSelect`, `isMinRangeSelection_slidingWindowSelectList`), while
  executing at most $2 M \tilde{Z}$ pointer increments per antenna placement
  (`slidingWindowSteps_sortedCandidates_le`, `slidingWindowSteps_perm_le`).

## Source & Attribution

- **Title**: *Beamforming Design for Pinching Antenna Systems with Multiple Receive Antennas*
- **Author(s)**: Enzhi Zhou, Yue Xiao, Ziyue Liu, Sotiris A. Tegos, Panagiotis D. Diamantoulakis, George K. Karagiannidis
- **Copyright**: Copyright © 2025 Enzhi Zhou, Yue Xiao, Ziyue Liu, Sotiris A. Tegos, Panagiotis D. Diamantoulakis, George K. Karagiannidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.02166 (`arXiv:2509.02166v1`); arXiv eess.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All Lean declarations in `Papers/arxiv_2509_02166/` and `Papers/arxiv_2509_02166.lean` reside
inside `namespace Papers.arxiv_2509_02166` and depend exclusively on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved
conjecture hypotheses.

- **Section II (System Model and Problem Formulation)**: 2D and 3D Euclidean geometry and their
  distance equivalence, free-space and guided-wavelength phase delay, per-antenna and aggregated
  complex channels, maximum ratio combining (MRC) Cauchy-Schwarz SNR optimality, circular complex
  Gaussian post-processing noise invariance $\tilde{w} \sim \mathcal{CN}(0, \sigma_n^2)$ (via
  `TauCeti.Probability.properComplexGaussianMeasure` for all variances $\sigma_n^2 \ge 0$),
  equivalence between SNR/rate maximization and $\|\mathbf{h}\|^2$ maximization, and compact
  existence of globally optimal feasible antenna placements for Problem (P1).
- **Section III (Proposed Strategy for PA Placement)**: center-outward deployment permutation
  $\pi$ on `Fin N`, inverse path-loss objective $L(x)$ localization to $[\tilde{x}_1, \tilde{x}_M]$,
  strict concavity and unique global optimality when $\tilde{x}_M - \tilde{x}_1 < d / \sqrt{3}$
  (Lemma 1), symmetric receive-array stationarity and repaired global optimality (Lemma 2),
  sequential Eq. (11) channel-approximation bounds and phase-alignment characterization via the law
  of cosines, neighbor-aware half-wavelength boundary preservation, quadratic Taylor and cubic slope
  bounds for Proposition 1, Remark 1's single-antenna specialization ($M = 1, \tilde{Z} = 1$),
  Remark 2's multi-antenna cluster phase/gain-loss and covering-midpoint bounds, Eq. (20)
  (Problem (P2)) global optimality of the spatial-span sliding-window algorithm (Algorithm 1),
  midpoint feasibility preservation, Proposition 1 `phaseDerivApprox`-based two-stage synthesis
  under the small-offset regime, and exact $\mathcal{O}(N M \tilde{Z} \log(M \tilde{Z}))$ unified
  merge-sort plus sliding-window pointer work bounds.
- **Section IV (Numerical Results and Discussions)**: virtual-user single-antenna benchmark
  placement and guided-wavelength $2\pi$-step feasibility, uniform $\mathcal{O}(1 / d^2)$ far-field
  decay of channel norm squared, received SNR, and achievable rate as $d \to \infty$ (for $N > 0$
  and $\sigma_n^2 > 0$), strict distance monotonicity of coherent phase-aligned capacity, optimality
  verification for the paper's concrete simulation receive-antenna arrays (`M = 2` and `M = 4` at
  `d ≥ 4`), and an analytical sub-millimeter convergence proof, incremental/global channel-gain
  bounds, and joint non-vacuity witness for the end-to-end two-stage algorithm on a multi-antenna
  simulation configuration. Empirical numerical rate-versus-power and rate-versus-distance plots in
  Figures 3–5 are simulation illustrations rather than theorem statements.

Statement discrepancies identified during formalization, together with their compiling
counterexamples and adjusted formulations, are documented in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2509_02166.lean`: top-level umbrella module exporting all formalization modules.
- `Papers/arxiv_2509_02166/SystemModel.lean`: Section II geometry, channel model, MRC optimality,
  circular complex Gaussian noise invariance (via `properComplexGaussianMeasure`), SNR/rate
  monotonicity, and Problem (P1) existence.
- `Papers/arxiv_2509_02166/CentralPlacement.lean`: Section III center-outward permutation $\pi$,
  Lemma 1 localization/concavity/uniqueness, Lemma 2 symmetric-array optimality, and exact
  two-antenna threshold analysis.
- `Papers/arxiv_2509_02166/PhaseAlignment.lean`: Section III.B sequential channel updates, Eq. (11)
  approximation bounds, law of cosines, modulo-$2\pi$ alignment, neighbor-aware $\lambda / 2$
  boundaries, Taylor/slope bounds, Proposition 1 candidate positions, Remark 1 single-antenna rule,
  and Remark 2 cluster and covering-midpoint gain bounds.
- `Papers/arxiv_2509_02166/SlidingWindow.lean`: Section III.C Eq. (20) (Problem (P2)) minimum-range
  covering selection, midpoint rule, global optimality and linear pointer complexity of spatial-span
  sliding-window search on sorted candidate permutations, and non-uniform and uniform
  ($\tilde{Z} = 3$) index-difference counterexamples.
- `Papers/arxiv_2509_02166/TwoStagePlacement.lean`: end-to-end Proposition 1 (`phaseDerivApprox`)
  two-stage placement synthesis wired to `mergeSortWithCount coordLe` and
  `slidingWindowSelectList`, Remark 1 specialization, step-wise and global channel gain bounds, full
  waveguide feasibility, and $\mathcal{O}(N M \tilde{Z} \log(M \tilde{Z}))$ total work bound.
- `Papers/arxiv_2509_02166/Asymptotics.lean`: Section IV virtual-user benchmark scheme, far-field
  asymptotic decay as $d \to \infty$, coherent gain distance monotonicity, and simulation array
  optimality.
- `Papers/arxiv_2509_02166/SimulationBounds.lean`: complex phasor cone bounds, generalized
  two-antenna pair midpoint selection, and simulation configuration phase-slope estimates.
- `Papers/arxiv_2509_02166/SimulationWitness.lean`: inductive sub-millimeter alignment bound,
  step-wise incremental and global `channelNormSq` bounds, and joint intended-domain non-vacuity
  witness on the multi-antenna simulation setup.

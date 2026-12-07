# Adapt or Wait: Quality Adaptation for Cache-aided Channels (`arXiv:2403.01558v1`)

Lean 4 formalization of:

- **Title**: *Adapt or Wait: Quality Adaptation for Cache-aided Channels*
- **Authors**: Eleftherios Lampiris, Giuseppe Caire
- **Source**: `arXiv:2403.01558v1` (`cs.IT` / `math.IT`, 2024), https://arxiv.org/abs/2403.01558

## Scope & Verification Status

All definitions, placement and delivery constructions, superposition coding Generalized Degrees of Freedom (GDoF) analysis, main theorems, corollaries, quality allocation algorithms, and worked examples from `adaptiveQualityDegCC.tex` (`arXiv:2403.01558v1`) are formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Module Structure

All declarations live in `namespace Papers.arxiv_2403_01558` across the following modules:

- [`Papers/arxiv_2403_01558/Defs.lean`](Papers/arxiv_2403_01558/Defs.lean): System parameters (`ChannelParams`, `QualityProfile`), quality layer increments (`qualityLayer`), Maddah-Ali–Niesen baseline delay (`tMAN`, Eq. (1)), Hockey-stick and Pascal binomial identities (Eqs. (3)–(4)), sub-signal and cumulative information loads (`subsignalLoad`, `cumulLoad`, Eqs. (10), (19), (20)–(21)), achievable Generalized Normalized Delivery Time (`deliveryTime`, Eq. (10)), closed-form two-type delivery time (`twoTypeDeliveryTime`, Eq. (11)) and optimal degraded-user quality (`twoTypeOptQuality`, Eq. (12)), and GDoF channel strength / GNDT definitions (Eqs. (7), (9)).
- [`Papers/arxiv_2403_01558/PlacementDelivery.lean`](Papers/arxiv_2403_01558/PlacementDelivery.lean): Maddah-Ali–Niesen uncoded cache placement (`subfileIndices`, `userCache`, Eq. (17)), scalable source bitvectors and multicast XOR messages (`multicastMsg`, Eq. (18)), lossless XOR multicast decoding (`multicastMsg_decode`), sub-signal assignment (`assignedSubsignal`, `multicast_coverage`), exact combinatorial derivation of `subsignalLoad` (`sum_assigned_eq_subsignalLoad`, Eq. (19) and Appendix C), and inductive derivation of `cumulLoad` (`sum_subsignalLoad_eq_cumulLoad`, Eqs. (20)–(21) and Appendix C) together with the two-type specialization (`cumulLoad_twoType`, Eq. (22)), all valid for `0 ≤ t < K`.
- [`Papers/arxiv_2403_01558/SuperpositionGdof.lean`](Papers/arxiv_2403_01558/SuperpositionGdof.lean): Bottleneck user selection (`bottleneckUser`, Eq. (23)), superposition power exponents and transmit power allocation (`powerExponent`, `subsignalPower`, Eq. (24)) with transmit power feasibility (`sum_subsignalPower_le_one`), successive interference cancellation / treating-interference-as-noise (SIC/TIN) decoding rates (`tinRate`, Eq. (26)), analytical GDoF rate limit (`tendsto_tinRate_div_log`, Eq. (27)), sub-signal GNDT equality (`subsignal_gndt_eq`, Eq. (28)), and Theorem 1 (`theorem_general_case`, Eq. (10)) for all `0 ≤ t < K`.
- [`Papers/arxiv_2403_01558/MainResults.lean`](Papers/arxiv_2403_01558/MainResults.lean): Theorem 2 (`theorem_two_type_le`, `theorem_two_type_eq`, Eq. (11)), Corollary 1 (`corollary_max_quality_delay`, `corollary_max_quality_optimal`, `corollary_max_quality_optimal_deliveryTime`, `corollary_max_quality_gt_baseline`, Eq. (12)), Corollary 2 (`corollary_alpha_guarantee`, Eq. (13), Appendix A), Corollary 3 (`corollary_maxMin_delay`, `corollary_maxMin_optimal`, Eqs. (14)–(15), Appendix B), and Corollary 4 (`corollary_fairness_guarantee`, Eq. (16)).
- [`Papers/arxiv_2403_01558/QualityAlgorithms.lean`](Papers/arxiv_2403_01558/QualityAlgorithms.lean): Section V quality allocation algorithms for general target delay $T_{\mathrm{tar}} \ge T_{\mathrm{MAN}}$:
  - Proportional Fairness Optimization (`propFairMultiplier`, `propFairProfile_feasible`, `propFairMultiplier_optimal`, Section V-A, Eq. (29) with constraints (C1)–(C2)) and iterative water-filling refinement (`propFairWaterfillStep`, `propFairWaterfillStep_ge`, `propFairWaterfillStep_feasible`, and `K`-step `propFairWaterfillIter` with unconditional `propFairWaterfillIter_feasible`, `propFairWaterfillIter_optimal_quality`, and `propFairWaterfillIter_optimal_multiplier`, Section V-A Note);
  - Max-Min Optimization (`maxMinGeneralScalar`, `maxMinGeneralProfile_feasible`, `maxMinGeneralProfile_optimal`, Section V-B, Eqs. (30)–(31));
  - Sum-Quality Maximization (`sumQualityProfile`, Section V-C, Eqs. (32)–(35) with constraints (C1)–(C2)) with feasibility (`sumQualityProfile_feasible`), componentwise domination over Max-Min (`maxMin_le_sumQuality`), and global sum-quality optimality (`sumQualityProfile_optimal`).
- [`Papers/arxiv_2403_01558/Examples.lean`](Papers/arxiv_2403_01558/Examples.lean): Exact rational verification of the two-type user example (Section VI-A, Eqs. (36)–(43)) and the 6-user multi-rate example (Section VI-B, Eqs. (44)–(50)), iterated water-filling optimality (`ex2_propFair_waterfillIter`), uncached `t = 0` Theorem 1 witness (`ex_t_zero_general_case`), together with counterexamples and repairs documented in `## Formalization Notes`.

## Formalization Notes

The following clarifications and minor discrepancies in the compiled source `adaptiveQualityDegCC.tex` (`arXiv:2403.01558v1`) were identified during formalization and verified in `Papers/arxiv_2403_01558/`:

1. **Equality condition in Theorem 2 (Section III, Eq. (11))**
   - **Compiled statement**: States exact equality for the two-type channel delivery time:
     $$T(K, \gamma, \alpha, Q) = \max\left\{\frac{Q}{\alpha}\cdot\frac{\binom{K}{K\gamma+1} - \binom{K-w}{K\gamma+1}}{\binom{K}{K\gamma}}, \, T_{\mathrm{MAN}}\right\}.$$
   - **Note**: Letting $t = K\gamma$, whenever $w > t$, $Q < 1$, and the degraded-group term $\frac{Q}{\alpha}\cdot\frac{\binom{K}{t+1} - \binom{K-w}{t+1}}{\binom{K}{t}}$ is strictly smaller than $T_{\mathrm{MAN}}$, the general delivery time from Theorem 1 (`deliveryTime`) is strictly below $T_{\mathrm{MAN}}$ (for instance, at $K = 4, t = 1, w = 2, \alpha = 1/2, Q = 1/2$, `deliveryTime` evaluates to $11/8 < 3/2 = T_{\mathrm{MAN}}$).
   - **Formalization & Lean verification**: `Papers.arxiv_2403_01558.theorem_two_type_le` (`MainResults.lean`) proves unconditionally that `deliveryTime ≤ twoTypeDeliveryTime`, preserving achievability of the stated bound for all parameters. Exact equality `deliveryTime = twoTypeDeliveryTime` is proved in `Papers.arxiv_2403_01558.theorem_two_type_eq` under the sharp condition `hcond : w ≤ t ∨ Q = 1 ∨ tMAN K t ≤ (Q / α) * (((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - w) (t + 1) : ℝ)) / (Nat.choose K t : ℝ))`.

2. **Initial superposition power exponent $\pi_0$ (Section IV-B, `adaptiveQualityDegCC.tex`, line 561)**
   - **Compiled statement**: Sets $\pi_0 = 1$ in $P_n = P^{-\pi_{n-1}} - P^{-\pi_n}$ (Eq. (24)).
   - **Note**: Because $\pi_1 = \frac{L_1}{L_w}\alpha_w \in (0, 1)$ whenever $w > 1$ or $\alpha_1 < 1$, setting $\pi_0 = 1$ makes $P_1 = P^{-1} - P^{-\pi_1} < 0$ for all $P > 1$ and gives GDoF rate $R_1 = \pi_1 - \pi_0 = \pi_1 - 1 \ne \frac{\ell_1}{L_w}\alpha_w$, contradicting Eq. (25) ($\sqrt{1 - P^{-\pi_1}}$) and Eq. (27) ($R_1 = \pi_1$).
   - **Repair & Lean verification**: Setting $\pi_0 = 0$ gives $P_1 = P^{-0} - P^{-\pi_1} = 1 - P^{-\pi_1} > 0$, total transmit power $\sum_{n=1}^K P_n = 1 - P^{-\pi_K} \le 1$, and $R_1 = \pi_1 - 0 = \frac{\ell_1}{L_w}\alpha_w$. Counterexample and repair are proved in `Papers.arxiv_2403_01558.errata_pi0_one_counterexample` (`Examples.lean`) and used in `SuperpositionGdof.lean`.

3. **Sum-quality maximization constraint index and unit cap (Section V-C, Eq. (32) constraint (C1) and Eqs. (33)–(35))**
   - **Compiled statement**: Constraint (C1) of Eq. (32) writes the numerator as $Q_k\binom{K-1}{K\gamma} + \dots + Q_1\binom{K-1}{K\gamma}$, and the iterative updates in Eqs. (33)–(35) omit an explicit cap at $1$.
   - **Note**: By Theorem 1 (Eq. (10)) and Eq. (21), the binomial coefficient multiplying $Q_1$ in the $k$-th cumulative load is $\binom{K-k}{K\gamma}$ rather than $\binom{K-1}{K\gamma}$. Moreover, because normalized qualities must satisfy $Q_n \le 1$ (as applied in Section VI-B where $Q_5 = Q_6 = 1$), each iterative step requires capping via $\min(\cdot, 1)$.
   - **Repair & Lean verification**: In `QualityAlgorithms.lean`, `sumQualityProfile` uses the exact cumulative load `cumulLoad` (with $\binom{K-k}{K\gamma}$ on $Q_1$) and applies the $\min(\cdot, 1)$ cap at each step; feasibility, domination over Max-Min, and global optimality are proved in `sumQualityProfile_feasible`, `maxMin_le_sumQuality`, and `sumQualityProfile_optimal`.

4. **Two-layer low-power delivery time in the two-type example (Section VI-A, Eq. (43), `adaptiveQualityDegCC.tex`, line 808)**
   - **Compiled statement**: For $K = 6$, $\gamma = 2/6$ ($K\gamma = 2$), $w = 2$, $\alpha = 2/3$, and $Q = 5/6$, states
     $$T_\ell = \frac{1 - Q}{1 - \alpha}\frac{\binom{K}{K\gamma+1} - \binom{w}{K\gamma+1}}{\binom{K}{K\gamma}} + \frac{1}{1 - \alpha}\frac{\binom{K-w}{K\gamma+1}}{\binom{K}{K\gamma}} = \frac{4}{3}.$$
   - **Note**: Substituting the example's parameters yields $\frac{1/6}{1/3}\cdot\frac{20 - 0}{15} + 3\cdot\frac{4}{15} = \frac{2}{3} + \frac{4}{5} = \frac{22}{15} \ne \frac{4}{3}$ because the first numerator writes $\binom{w}{K\gamma+1} = \binom{2}{3} = 0$ instead of $\binom{K-w}{K\gamma+1} = \binom{4}{3} = 4$. Replacing $\binom{w}{K\gamma+1}$ with $\binom{K-w}{K\gamma+1}$ yields $\frac{1}{2}\cdot\frac{16}{15} + 3\cdot\frac{4}{15} = \frac{4}{3} = T_{\mathrm{MAN}}$, matching the general multi-layer delivery scheme of Section IV.
   - **Repair & Lean verification**: Proved in `Papers.arxiv_2403_01558.ex1_Tl_ne_four_thirds`, `ex1_Tl_repaired`, and `ex1_deliveryTime` (`Examples.lean`).

5. **Arithmetic and vector-length slips in the multiple-rate example (Section VI-B, `adaptiveQualityDegCC.tex`, lines 848, 878, and 884)**
   - **Compiled statements**:
     - Line 848 evaluates the $k = 6$ proportional-fairness candidate bound $\frac{\frac{8}{8}\cdot 20 - 10 - 6}{\frac{7}{8}\cdot 3 + \frac{6}{8}\cdot 1}$ as $\frac{32}{22}$.
     - Line 878 (Eq. (48)) lists the second sub-signal load $\ell_2(\mathbf{Q}_{\mathrm{m}\Sigma})$ as $\frac{175}{16}$.
     - Line 884 (Eq. (50)) lists five power exponents $\pi = \{\frac{25}{64}, \frac{5}{8}, \frac{6}{8}, \frac{7}{8}, \frac{787}{800}\}$ for $K = 6$ users.
   - **Note**:
     - $\frac{4}{27/8} = \frac{32}{27} \ne \frac{32}{22}$ (the global minimum $\beta = \frac{140}{125} = \frac{28}{25}$ at $k = 4$ is unaffected).
     - $\ell_2(\mathbf{Q}_{\mathrm{m}\Sigma}) = L_2 - L_1 = \frac{25}{2} - \frac{125}{16} = \frac{75}{16} \ne \frac{175}{16}$.
     - The fifth user's power exponent $\pi_5 = \frac{L_5}{L_4}\alpha_4 = \frac{6057}{6400}$ is omitted between $\pi_4 = \frac{7}{8}$ and $\pi_6 = \frac{787}{800}$.
   - **Repair & Lean verification**: Proved in `Papers.arxiv_2403_01558.ex2_k6_ratio_ne`, `ex2_subsignalLoad_explicit`, `ex2_powerExponents_explicit`, and `ex2_sumQuality_loads_and_exponents` (`Examples.lean`).

## Source & Attribution

- **Title**: *Adapt or Wait: Quality Adaptation for Cache-aided Channels*
- **Author(s)**: Eleftherios Lampiris, Giuseppe Caire
- **Copyright**: Copyright © 2024 Eleftherios Lampiris, Giuseppe Caire (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.01558 (`arXiv:2403.01558v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

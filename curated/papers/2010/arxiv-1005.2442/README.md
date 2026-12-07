# Towards Finding the Critical Value for Kalman Filtering with Intermittent Observations

Complete Lean 4 formalization of `arXiv:1005.2442v1`, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`s inside
`namespace Papers.arxiv_1005_2442`.

## Formalization Notes

The following discrepancies in `journal2009kalman.tex`
(`arXiv:1005.2442v1`) were identified during formalization. Each amended statement is accompanied
by a compiling Lean 4 counterexample in `namespace Papers.arxiv_1005_2442` on concrete systems
satisfying the standing hypotheses `(H1)–(H3)`.

1. **Theorem 5 (`\label{theorem:critdeg}`, lines 178–200)**:
   - *Source text*: For $A = \mathrm{diag}(\lambda_1, \lambda_2)$ with $|\lambda_1| \ge |\lambda_2|$,
     states $p_c = \max(1 - |\lambda_1|^{-2}, 0)$ "if the system is non-degenerate, or in other
     word, if (1) $|\lambda_1| > |\lambda_2|$ or (2) $\mathrm{rank}(C) = 2$", and "Otherwise the
     system is degenerate and its critical value is $p_c = \max(1 - |\lambda_1|^{-2/(1 - D_M(\varphi/2\pi))}, 0)$
     where $\lambda_1 = \lambda_2 \exp(j\varphi)$."
   - *Adjustment*: First, when $|\lambda_1| = |\lambda_2| < 1$ and $\mathrm{rank}(C) \le 1$
     (e.g., $\lambda_1 = \lambda_2 = 1/2$, $C = [1, 0]$), neither (1) nor (2) holds, $p_c = 0$, and
     $\lambda_1 = \lambda_2$ forces $\varphi \equiv 0 \pmod{2\pi}$, where $1 - D_M(0) = 0$ leaves the
     exponent $-2 / (1 - D_M(\varphi/2\pi))$ undefined (whereas for $|\lambda_1| \ge 1$,
     detectability forces $\lambda_1 \ne \lambda_2$ when $\mathrm{rank}(C) < 2$, so the degenerate
     formula holds for all $|\lambda_1| \ge 1$). Second, for $A = \mathrm{diag}(2, 1/2)$ and
     $C = [1, 0]$, condition (1) holds and $p_c = 3/4$, yet the stable singleton equiblock $\{2\}$
     has zero observation column so the full system is degenerate; conditions `(1) ∨ (2)` characterize
     non-degeneracy of the *unstable and critically stable* equiblocks when $|\lambda_1| \ge 1$.
     `theorem_critdeg_diagonal`, `theorem_critdeg`, and `theorem_critdeg_real` handle the
     $|\lambda_1| \le 1$ regime explicitly and cover both critically stable and unstable degenerate
     systems for $|\lambda_1| \ge 1$.
   - *Counterexample*: `critdeg_stable_equal_eig_and_deg_block_counterexample`
     (`SecondOrderDichotomy.lean`).

2. **Theorem 7 (`\label{theorem:bound}`, line 324)**:
   - *Source text*: States "If the arrival probability $p \ge p_c$, then for all initial
     conditions, $\mathbb{E} P_k$ will be bounded for all $k$. Else if $p \le p_c$, for some
     initial conditions, $\mathbb{E} P_k$ is unbounded."
   - *Adjustment*: At the boundary $p = p_c = 1 - |\lambda_1|^{-2}$ (where $p_c \in (0, 1)$ since
     $|\lambda_i| > 1$), $\mathbb{E} P_k$ diverges for every $P_0 \ge 0$ (consistent with
     Theorem 1, lines 100–101). `theorem_bound` proves boundedness
     for $p \in (p_c, 1]$ and divergence for $p \in [0, p_c]$ across all $P_0 \ge 0$.
   - *Counterexample*: `theorem_bound_critical_unbounded_counterexample` (`NonDegenerate.lean`).

3. **Lemma 1 (`\label{lemma:kalmanerror}`, `\eqref{eq:kalmangain}`, lines 439 & 469)**:
   - *Source text*: Writes the batch estimator gain as
     $(\widetilde T_k^H \mathrm{Cov}(\widetilde e_k \mid \Gamma_k)^{-1} \widetilde T_k)^{-1} T_k^H \mathrm{Cov}(\widetilde e_k \mid \Gamma_k)^{-1} \widetilde Y_k$,
     omitting the tilde on the middle factor $T_k^H$.
   - *Adjustment*: Whenever at least one packet is dropped ($\gamma_i = 0$), $\widetilde T_k = \Gamma_k T_k$
     has strictly fewer rows than $T_k$, so untilded $T_k^H$ does not conform with
     $\mathrm{Cov}(\widetilde e_k \mid \Gamma_k)^{-1}$ (and using the unmasked batch expression
     ignores the packet drops). `batchFilterGain` and `lemma_kalmanerror` use $\widetilde T_k^H$.
   - *Counterexample*: `kalmangain_untilded_counterexample` (`BatchKalman.lean`).

4. **Proof of Theorem 7 (`\eqref{eq:finitesummation}`, line 740)**:
   - *Source text*: Writes
     $(\sum_{i=1}^\infty \gamma_i A^{-iH} C^H C A^{-i})^{-1} \ge (\sum_{j=1}^n A^{-i_j H} C^H C A^{-i_j})^{-1} \ge 2 \overline\beta \prod_{j=1}^n |\lambda_j|^{2 \Delta i_j}$.
   - *Adjustment*: Dropping positive semidefinite terms decreases the Gramian in the Loewner order,
     so matrix inversion reverses the inequality to $\le$ in both places, yielding the upper bound
     needed in line 744.
   - *Counterexample*: `finitesummation_reversed_inequality_counterexample` (`NonDegenerate.lean`).

5. **Proof of Theorem 7 (`\eqref{eq:probability}`, lines 746 & 753)**:
   - *Source text*: For $i_j = \inf\{i \ge \xi_j + i_{j-1} \mid \gamma_i = 1\}$ and
     $\Delta i_j = i_j - i_{j-1}$, writes $P(\Delta i_j = k) = (1 - p)^{k - \xi_j - 1} p$ for
     $k \ge \xi_j$ (producing $(1 - p)^{-1}$ at $k = \xi_j$).
   - *Adjustment*: The event $\{\Delta i_j = k\}$ specifies $k - \xi_j$ consecutive losses at
     indices $i_{j-1} + \xi_j, \dots, i_{j-1} + k - 1$ followed by one arrival at $i_{j-1} + k$, so
     the exact probability is $(1 - p)^{k - \xi_j} p$ (`measure_gapCylinderEvent` in
     `BernoulliStopping.lean`).
   - *Counterexample*: `probability_wrong_exponent_counterexample` (`NonDegenerate.lean`).

6. **Corollary 2 (`\label{corollary:highmoments}`, lines 777–779)**:
   - *Source text*: States $\sup_k \mathbb{E} P_k^q \le \infty \Leftrightarrow p_c > 1 - |\lambda_1|^{-2q}$
     where $q \in \mathbb{N}$.
   - *Adjustment*: First, $p_c = 1 - |\lambda_1|^{-2}$ is a fixed system constant whereas boundedness
     of the $q$-th moment depends on the channel arrival probability $p > 1 - |\lambda_1|^{-2q}$.
     Second, under the convention $0 \in \mathbb{N}$, at $q = 0$ one has $P_k^0 = I_n$ bounded even
     at $p = 0 = 1 - |\lambda_1|^0$. `corollary_highmoments` states the equivalence for $1 \le q$ in
     terms of $p > 1 - |\lambda_1|^{-2q}$.
   - *Counterexamples*: `highmoments_pc_vs_p_counterexample` and `highmoments_zero_counterexample`
     (`NonDegenerate.lean`).

7. **Theorem 9 (`\label{theorem:criticalvaluefordegsystem}`, `\eqref{eq:critvaluefor2degenerate}`, line 933)**:
   - *Source text*: Prints the exponent without parentheses in the theorem display,
     $p_c = 1 - |\lambda_1|^{-2q/q-1}$, whereas the proof conclusion `\eqref{eq:critvaluefor2degenerate}`
     derivation at line 1066 writes $p_c = 1 - \lambda^{-\frac{2q}{q-1}}$.
   - *Adjustment*: Standard operator precedence parses $-2q/q - 1 = -3$.
     `theorem_criticalvaluefordegsystem_diagonal`, `theorem_criticalvaluefordegsystem`, and
     `theorem_criticalvaluefordegsystem_real` formalize the intended parenthesized exponent
     $-2q / (q - 1)$.
   - *Counterexample*: `criticalvaluefordegsystem_missing_parens_counterexample`
     (`SecondOrderDichotomy.lean`).

8. **Section VI Complex Diagonalization & Rank-1 Gram Factorization (lines 176 & 949–952)**:
   - *Source text*: Motivates Section VI via real second-order systems with complex-conjugate
     eigenvalues, yet writes $A = \mathrm{diag}(\lambda_1, \lambda_2) \in \mathbb{R}^{2 \times 2}$
     (line 176) and $C^H C = \begin{bmatrix} a^2 & ab \\ ab & b^2 \end{bmatrix}$ with *real*
     constants $a, b \ne 0$ (lines 949–952).
   - *Adjustment*: When a real $2 \times 2$ matrix $A$ with complex-conjugate eigenvalues is
     diagonalized over $\mathbb{C}$ as $V^{-1} A V = \mathrm{diag}(\lambda_1, \lambda_2)$, the
     transformed observation matrix $\widetilde C = C V$ is complex and $\widetilde C^H \widetilde C$
     generally has non-real off-diagonal entries. `degenerate_fin2_gram_congruence`
     (`DegenerateOrderTwoAlg.lean`) proves the Hermitian congruence
     $\widetilde C^H \widetilde C = D^H \mathbf{1}_{2 \times 2} D$ with an invertible complex
     diagonal matrix $D$, so `theorem_criticalvaluefordegsystem_real`,
     `theorem_criticalvaluefordegsystem2_real`, and `theorem_critdeg_real` hold for all real
     complex-diagonalizable systems without restricting $\widetilde C^H \widetilde C$ to real entries.
   - *Counterexample*: `degenerate_real_system_complex_gram_counterexample`
     (`SecondOrderDichotomy.lean`).

9. **Proof of Theorem 9 (`\eqref{eq:boundfordet1}` line 1008 & `\eqref{eq:seriesproductfordegsystem}` line 1051)**:
   - *Source text*: In `\eqref{eq:boundfordet1}` (line 1008), the middle equality prints
     $\det(\Xi) = \sum_{i=1}^\infty \sum_{j - i \in \mathbb{S}_{q,\infty}} \gamma_i \gamma_j \lambda^{-2i} \lambda^{-2j}$,
     omitting the factor $(2 - z^{i-j} - z^{j-i})$ from `\eqref{eq:traceanddet42degsys}` (line 992)
     even though the surrounding bounds multiply by $2 - 2\cos(2\pi/q)$ and $4$. In
     `\eqref{eq:seriesproductfordegsystem}` (line 1051), the first factor prints
     $\sum_{i=1}^\infty p (1 - p)^i \lambda^{2i}$ instead of $\sum_{i=1}^\infty p (1 - p)^{i-1} \lambda^{2i}$
     from $P(\tau_1 = i) = (1 - p)^{i-1} p$ (line 1043).
   - *Adjustment*: `re_det_phaseGramian` (`DegenerateOrderTwoAlg.lean`) and `lintegral_pow_firstHit` /
     `lintegral_pow_secondFilteredHit` (`BernoulliStopping.lean`) retain the exact $(2 - 2\mathrm{Re}(z^{j-i}))$
     and $(1 - p)^{i-1} p$ factors.
   - *Counterexamples*: `boundfordet1_missing_factor_counterexample` and
     `firstHit_wrong_geom_exponent_counterexample` (`SecondOrderDichotomy.lean`).

## Source & Attribution

- **Title**: *Towards Finding the Critical Value for Kalman Filtering with Intermittent Observations*
- **Author(s)**: Yilin Mo, Bruno Sinopoli
- **Copyright**: Copyright © 2010 Yilin Mo, Bruno Sinopoli (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1005.2442 (`arXiv:1005.2442v1`); arXiv math.OC (2010)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, intermediate lemma, proposition, theorem, corollary, and Section III
benchmark example in `journal2009kalman.tex` (`arXiv:1005.2442v1`)
is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Uncompiled
`%`-commented draft material (`journal2009kalman.tex`, lines 1117–1190) is excluded. Minor
typographical and proof-step discrepancies in `arXiv:1005.2442v1` are documented with compiling
counterexamples in `## Formalization Notes`.

## Source-to-Lean Correspondence

All declarations reside in `namespace Papers.arxiv_1005_2442` and are re-exported by
`Papers/arxiv_1005_2442.lean`.

| Source item (`journal2009kalman.tex`) | Module | Main Lean declaration(s) |
|:--- |:--- |:--- |
| Section II Riccati recursion `\eqref{eq:recursive}` & Bernoulli expectation | `Defs.lean` | `intermittentKalmanStep`, `intermittentRiccati`, `expectedIntermittentRiccati`, `IsExpectedRiccatiBounded`, `criticalArrivalProb`, `uniformCriticalArrivalProb`, `normalizedCriticalProb` |
| Theorem 1 | `HomogeneousRiccati.lean`, `SinopoliThreshold.lean` | `gBarStep`, `expectedGBarRiccati`, `sinopoli_critical_threshold`, `theorem_lambdaCrit` |
| Section III definitions: blocks, equiblocks, $\mathcal D(A,C)$, one-step observability, non-degeneracy, $D_M(x)$ | `Defs.lean` | `blockMatrix`, `blockObs`, `IsEquiblock`, `maxEquiblockDim`, `IsOneStepObservable`, `IsDegenerateEquiblock`, `IsNonDegenerateSystem`, `IsUnstableCritNonDegenerateSystem`, `modifiedDirichlet` |
| Section III benchmark examples (lines 159–163) | `DeterminantAsymptotics.lean` | `isDegenerateEquiblock_two_negTwo`, `not_isNonDegenerateSystem_two_negTwo`, `isDetectable_diagonal_two_negTwo`, `isNonDegenerateSystem_two_negTwo_three_negThree`, `maxEquiblockDim_two_negTwo_three_negThree`, `not_isOneStepObservable_two_negTwo_three_negThree` |
| Theorem 2 | `IndependenceAndBlocks.lean` | `isExpectedRiccatiBounded_iff_normalized`, `theorem_independent` |
| Theorem 3 | `IndependenceAndBlocks.lean` | `theorem_criticalfunction` |
| Theorem 4 | `NonDegenerate.lean` | `theorem_critnondeg_diagonal`, `theorem_critnondeg` |
| Theorem 5 | `SecondOrderDichotomy.lean` | `theorem_critdeg_diagonal`, `theorem_critdeg`, `theorem_critdeg_real` |
| Theorem 6 | `InfiniteGramian.lean` | `infiniteIntermittentGramian`, `IsInfiniteGramianInvIntegrable`, `expectedInfiniteGramianInv`, `theorem_uniformbound_diagonal`, `theorem_uniformbound` |
| Theorem 7 | `NonDegenerate.lean` | `theorem_bound` |
| Theorem 8 | `LinearEstimator.lean`, `IndependenceAndBlocks.lean` | `theorem_relaxation`, `theorem_relaxation_diag_blocks` |
| Lemma 1 | `BatchKalman.lean` | `batchFilterGain`, `batchInfoMatrix`, `kalmanFilterState`, `lemma_kalmanerror` |
| Lemma 2 | `BatchSpectralBounds.lean` | `lemma_bound` |
| Lemma 3 | `BatchSpectralBounds.lean` | `lemma_pseudoinv` |
| Lemma 4 | `DeterminantAsymptotics.lean` | `exists_equiblock_dual_rows`, `lemma_gaussianelimination` |
| Lemma 5 | `DeterminantAsymptotics.lean` | `cumGap`, `scaledExpMatrix`, `lemma_determinant` |
| Lemma 6 | `DeterminantAsymptotics.lean` | `lemma_asymptotics_threshold`, `lemma_asymptotics` |
| Corollary 1 | `NonDegenerate.lean` | `corollary_generalineq` |
| Corollary 2 | `NonDegenerate.lean` | `corollary_highmoments` |
| Theorem 9 | `DegenerateOrderTwoAlg.lean`, `BernoulliStopping.lean`, `DegenerateOrderTwo.lean` | `theorem_criticalvaluefordegsystem_diagonal`, `theorem_criticalvaluefordegsystem`, `theorem_criticalvaluefordegsystem_real` |
| Theorem 10 | `DegenerateOrderTwoAlg.lean`, `BernoulliStopping.lean`, `DegenerateOrderTwo.lean` | `theorem_criticalvaluefordegsystem2_diagonal`, `theorem_criticalvaluefordegsystem2`, `theorem_criticalvaluefordegsystem2_real` |

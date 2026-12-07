# Stability Checking of Markov Jump Linear Systems via Probabilistic Temporal Logic (Extended Version)

Lean 4 formalization of `arXiv:2606.24880` by Lena Becker and Holger Hermanns. All definitions, lemmas, theorems, repaired statements, counterexamples, running-example properties, and non-vacuity witnesses are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Stability Checking of Markov Jump Linear Systems via Probabilistic Temporal Logic (Extended Version)*
- **Author(s)**: Lena Becker, Holger Hermanns
- **Copyright**: Copyright © 2026 Lena Becker, Holger Hermanns (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.24880 (`arXiv:2606.24880`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2606_24880` and are re-exported by `Papers/arxiv_2606_24880.lean`:

- **`Papers/arxiv_2606_24880/Defs.lean`** — Markov jump linear systems (`MJLS`), matrix/block-vector operators (`blockSum`, `modeKronVec`, `blkdiag`, `matVec`, `matUnvec`, `matVech`), valid finite/infinite paths and cylinder $\sigma$-algebra, the GMP lifting kernel (Eq. 1), the path probability measure via `TauCeti.Probability.markovChainLaw`, conditional/unconditional first and second moments, propagation operators $\mathcal{B}_{\mathfrak{J}}$ (`meanOp`) and $\mathcal{T}_{\mathfrak{J}}$ (`secondMomentOp`), and Eq. (2).
- **`Papers/arxiv_2606_24880/Stability.lean`** — Real spectral radius (`realSpectralRadius`), geometric power decay characterization, mean stability (`IsMeanStable`), mean-square stability (`IsMeanSquareStable`), conditional mean stability (`IsCondMeanStable`), `IsMeanSquareStable.isMeanStable`, and Theorem 1 (`thm:ms-and-mss-spectral-radius`).
- **`Papers/arxiv_2606_24880/PCTL.lean`** — PCTL and PCTL⁻ syntax and semantics over convex-polytope atomic propositions (`Cslib.Polyhedra.IsPolytope`), Theorem 2 (`thm:pctl-measurability`), Lemma 1 (`lem:gmp-equiv-algo`), and Theorem 3 (`thm:correctness-mc-boundedpctl`).
- **`Papers/arxiv_2606_24880/CesaroBasis.lean`** — Scalar asymptotics and linear independence (`jordanCesaro_linear_independence`, `vanish_of_tendsto_sum_unit_circle`) of diverging Jordan Cesàro basis sequences.
- **`Papers/arxiv_2606_24880/CesaroJordan.lean`** — Entrywise powers of `Matrix.elemJordanBlock` and `Matrix.jordanBlockMatrix`, and exact necessary-and-sufficient Cesàro convergence criteria (`tendsto_cesaro_linMap_pow_iff`, `tendsto_cesaro_linMap_pow_of_eigenbasis_iff`).
- **`Papers/arxiv_2606_24880/Expectation.lean`** — Extended PCTL moment operators ($\mathcal{E}^k_\Pi$, $\mathcal{E}_\Pi$, $\mathcal{V}^k_\Xi$, $\mathcal{V}_\Xi$), MS/MSS implications, Theorem 4 (`thm:correctness-mc-boundedexp`, repaired), formal symbolic vector algebra (`SymVec`), repaired Algorithm 1 (`satE`) and Theorem 5 (`thm:correctness-mc-exp`, repaired), mode-slice convexity, and Section 4.1 second-moment analogs (`sat_boundedVar_eq`, `sat_longTermVar_eq_satV`).
- **`Papers/arxiv_2606_24880/Counterexamples.lean`** — Compiling counterexamples for Theorem 1 (MS converse), Theorem 4 (lower sum index), Algorithm 1 (real-coordinate diagonalizable branch), the oscillating MS/Cesàro non-converse, the Appendix A.1 running example, and joint non-vacuity witnesses.
- **`Papers/arxiv_2606_24880/JordanCounterexample.lean`** — Basis-independent counterexample for Algorithm 1's literal block-indexed Jordan branch on an $8$-mode, $1$-dimensional non-diagonalizable MJLS.

## Theorem & Definition Correspondence

| Source (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2606_24880` | Status |
| :--- | :--- | :--- |
| Sec. 2: MJLS, paths, cylinder $\sigma$-algebra (`main.tex:307–349`) | `MJLS`, `MJLSState`, `MJLS.infPaths`, `MJLS.finPaths`, `MJLS.cylinder`, `MJLS.sigmaAlgebra`, `MJLS.pathMeasure` | Faithful |
| Eq. (1) (`eq:gmp-lifting`, `main.tex:377`) | `MJLS.gmpKernel`, `MJLS.gmpKernel_apply`, `MJLS.integral_gmpKernel` | Faithful |
| Sec. 2.2: Moments, $\mathcal{B}_{\mathfrak{J}}$, $\mathcal{T}_{\mathfrak{J}}$, Eq. (2) (`eq:exp-via-bj`, `main.tex:422–495, 713–715`) | `MJLS.firstMoment`, `MJLS.secondMoment`, `MJLS.meanOp`, `MJLS.secondMomentOp`, `MJLS.firstMoment_eq_blockSum_meanOp_pow`, `MJLS.matVec_secondMoment_eq_blockSum_secondMomentOp_pow` | Faithful |
| Sec. 2.2: MS, MSS, MSS $\Rightarrow$ MS (`main.tex:445–465`) | `MJLS.IsMeanStable`, `MJLS.IsMeanSquareStable`, `MJLS.IsMeanSquareStable.isMeanStable`, `MJLS.IsMeanSquareStable.isCondMeanStable` | Faithful |
| Theorem 1 (`thm:ms-and-mss-spectral-radius`, `main.tex:499–502`) | `MJLS.isMeanSquareStable_iff_realSpectralRadius_lt_one`, `MJLS.isMeanStable_of_realSpectralRadius_lt_one`, `MJLS.isCondMeanStable_iff_realSpectralRadius_lt_one`, `not_isMeanStable_imp_realSpectralRadius_lt_one` | MSS & MS $\Leftarrow$ faithful; MS $\Rightarrow$ repaired (see Note 1) |
| Sec. 3: PCTL / PCTL⁻ syntax & semantics (`main.tex:506–556`) | `PCTLStateFormula`, `PCTLPathFormula`, `PCTLStateFormula.IsPCTLMinus`, `BaseLabeling`, `SatState`, `SatPath`, `satSet` | Faithful |
| Theorem 2 (`thm:pctl-measurability`, `main.tex:540–544`) | `measurableSet_pctlPath` | Faithful |
| Lemma 1 (`lem:gmp-equiv-algo`, `main.tex:560–562`) | `SatGMP`, `satGMP_iff_satState` | Faithful |
| Theorem 3 (`thm:correctness-mc-boundedpctl`, `main.tex:567–583`) | `mcSatSet`, `satSet_tt`, `satSet_not`, `satSet_and`, `satSet_prob_next`, `satSet_prob_boundedUntil`, `satSet_atom_cont`, `satSet_atom_disc`, `satSet_eq_mcSatSet` | Faithful (see Note 2) |
| Sec. 4: Extended PCTL, MS/MSS connection & non-converse (`main.tex:642–676`) | `ExtendedAP`, `extendedLabeling`, `MJLS.hasLongTermVarIn_iff_tendsto_matVech`, `sat_longTermExp_eq_univ_of_isMeanStable`, `sat_longTermVar_eq_univ_of_isMeanSquareStable`, `oscillatingMJLS_sat_longTermExp_eq_univ`, `oscillatingMJLS_not_isMeanStable` | Faithful |
| Theorem 4 (`thm:correctness-mc-boundedexp`, `main.tex:718–724`) | `sat_boundedExp_eq`, `literalBoundedExpSatSet`, `sat_boundedExp_ne_literal_zero`, `sat_boundedExp_ne_literal_one` | Repaired (`i = 0`, see Note 3) |
| Algorithm 1 & Theorem 5 (`alg:sat-long-term-exp`, `thm:correctness-mc-exp`, `main.tex:782–845`) | `SymVec`, `repairedJordanSymEval`, `MJLS.satE`, `sat_longTermExp_eq_satE`, `rotationMJLS_sat_longTermExp_ne_literalDiagSatE`, `jordanCounterexample_sat_longTermExp_ne_literalJordanSatE` | Repaired (see Note 4) |
| Sec. 4: Mode-slice convexity (`main.tex:847–852`) | `convex_modeSlice_boundedExp`, `convex_modeSlice_longTermExp` | Faithful |
| Sec. 4.1: Second-moment model checking (`main.tex:882–900`) | `sat_boundedVar_eq`, `MJLS.satV`, `sat_longTermVar_eq_satV` | Faithful |
| Appendix A.1: Running example (`fig:running-example`, `main.tex:935–949`) | `runningExample`, `runningExample_meanOp_trace_lt`, `one_lt_realSpectralRadius_runningExample`, `runningExample_not_isCondMeanStable`, `runningExample_not_isMeanSquareStable` | Faithful |

## Upstream Libraries Reused

- **Mathlib**: `Matrix.rowStochastic`, `Matrix.kronecker`, `spectralRadius`, `gelfandRadius`, `Filter.Tendsto.cesaro_smul`, `ProbabilityTheory.Kernel`, `convexHull`.
- **TauCeti**: `TauCeti.Probability.markovChainLaw` and `Measure.markovChainLaw_map_shift_iterate` for the path probability measure and Markov shift identity.
- **CslibFrontier**: `Cslib.Polyhedra.IsPolytope` (`CslibFrontier.Foundations.Geometry.Polyhedra.Polytope`) for convex polytope regions $\Pi \subseteq \mathbb{R}^n$ and $\Xi \subseteq \mathbb{R}^{n(n+1)/2}$.
- **PaperLib**: `Matrix.elemJordanBlock`, `Matrix.jordanBlockMatrix`, `Matrix.exists_jordanBlockMatrix_complex` (`PaperLib.LinearAlgebra.Matrix.JordanForm.{Basic,Canonical}`), and `Matrix.IsDiagonalizable` (`PaperLib.LinearAlgebra.Matrix.Diagonalizable`).

## Formalization Notes

During formalization of `arXiv:2606.24880`, four discrepancies in the compiled preprint (`main.tex`) were identified, witnessed by compiling counterexamples under standard Lean axioms, and paired with their sharp repairs:

1. **Theorem 1 (`thm:ms-and-mss-spectral-radius`, `main.tex:499–502`) — Mean stability converse**: The mean-square stability equivalence (`MJLS.isMeanSquareStable_iff_realSpectralRadius_lt_one`) and the sufficient condition $\rho(\mathcal{B}_{\mathfrak{J}}) < 1 \Rightarrow \text{MS}$ (`MJLS.isMeanStable_of_realSpectralRadius_lt_one`) hold as stated. However, under the unconditional mean-stability definition at `main.tex:445–454` ($\exists \mu,\ \forall (x,\theta),\ \mathbb{E}_{(x,\theta)}[x(k)] \to \mu$), the converse implication $\text{MS} \Rightarrow \rho(\mathcal{B}_{\mathfrak{J}}) < 1$ does not hold: `Papers.arxiv_2606_24880.msCounterexample` is a $3$-mode, $1$-dimensional MJLS with strictly positive transition matrix (`msCounterexample_transition_pos`) for which $\mathbb{E}_{(x,\theta)}[x(k)] = 0$ identically for all $k \ge 2$ (`msCounterexample_isMeanStable`), yet $\mathcal{B}_{\mathfrak{J}}$ has eigenvalue $2$ in $\ker(\mathrm{sum}^3_1)$ (`two_le_realSpectralRadius_msCounterexample`, `not_isMeanStable_imp_realSpectralRadius_lt_one`). The sharp necessary-and-sufficient characterization of $\rho(\mathcal{B}_{\mathfrak{J}}) < 1$ is conditional mean stability (`MJLS.isCondMeanStable_iff_realSpectralRadius_lt_one`, matching the stacked conditional-moment stability condition in Costa–Fragoso–Marques 2005).
2. **Theorem 3 (`thm:correctness-mc-boundedpctl`, `main.tex:576`) — Discrete atomic proposition notation**: Line 576 prints $\mathrm{Sat}(a) = \mathbb{R}^n \times L_\theta(\theta)$ for $a \in AP_\theta$ (with $\theta$ unbound and $L_\theta(\theta) \subseteq AP_\theta$). The formalization proves the intended mode preimage characterization $\mathrm{Sat}(a) = \mathbb{R}^n \times \{\theta \mid a \in L_\theta(\theta)\}$ (`satSet_atom_disc`, `satSet_eq_mcSatSet`).
3. **Theorem 4 (`thm:correctness-mc-boundedexp`, `main.tex:722`) — Lower summation index**: Line 722 writes $\frac{1}{k+1}\sum_{i=1}^k \mathcal{B}_{\mathfrak{J}}^i$, omitting the $i = 0$ term present in the semantics of $\mathcal{E}^k_\Pi$ (`main.tex:656`) and in the second-moment analog (`main.tex:898`). On `zeroDynamicsMJLS` ($m = 1, n = 1, A_1 = [0], P = [1]$), `sat_boundedExp_ne_literal_zero` ($k = 0$) and `sat_boundedExp_ne_literal_one` ($k = 1$) show that the literal `i = 1` formula disagrees with $\mathrm{Sat}(\mathcal{E}^k_\Pi)$. Starting the sum at $i = 0$ restores exact equality (`sat_boundedExp_eq`).
4. **Algorithm 1 (`alg:sat-long-term-exp`, `main.tex:782–820`) & Theorem 5 (`thm:correctness-mc-exp`, `main.tex:839–845`)**: Three adjustments are required for exact equality $\mathrm{Sat}(\mathcal{E}_\Pi) = \textsc{SatE}(\Pi)$:
   - *Diagonalizable branch (`main.tex:795–801`)*: Restricting eigenvector coordinates $(a_1, \dots, a_{mn})$ to $\mathbb{R}^{mn}$ instead of $\mathbb{C}^{mn}$ fails for real matrices with complex eigenvalues. On the $90^\circ$-rotation MJLS `rotationMJLS` ($m = 1, n = 2, \rho(\mathcal{B}_{\mathfrak{J}}) = 1$, complex-diagonalizable with eigenvalues $\pm i$), `rotationMJLS_sat_longTermExp_ne_literalDiagSatE` proves that $\mathrm{Sat}(\mathcal{E}_{\{0\}}) = S_{\mathfrak{J}}$ strictly differs from `literalDiagSatE` for **every** invertible complex eigenbasis of $\mathcal{B}_{\mathfrak{J}}$.
   - *Jordan branch (`main.tex:775–778, 804–816`)*: Assigning distinct symbolic divergence indeterminates $\infty_{j, d}$ per Jordan block index $j$ rather than grouping blocks sharing the same eigenvalue $\lambda$ overlooks cancellation between distinct blocks of the same eigenvalue under $\mathrm{sum}^{mn}_n$. On the non-diagonalizable $8$-mode, $1$-dimensional MJLS `jordanCounterexample` ($\rho(\mathcal{B}_{\mathfrak{J}}) \ge 2$, generalized $2$-eigenspace $J_3(2) \oplus J_1(2)$), initial state $(1, 6)$ satisfies $\mathcal{E}_{\{0\}}$ (`jordanCounterexample_mem_sat_longTermExp`, with $\mathbb{E}_{(1,6)}[x(k)] = 0$ for all $k \ge 3$), yet `jordanCounterexample_sat_longTermExp_ne_literalJordanSatE` proves that $(1, 6)$ is excluded by `literalJordanSatE` for **every** complex Jordan decomposition of $\mathcal{B}_{\mathfrak{J}}$.
   - *Domain typo (`main.tex:815`)*: Line 815 ranges over $(x, \theta) \in U$ (where $U$ is only defined in the `elsif` branch as a set of coefficient vectors) instead of $(x, \theta) \in S_{\mathfrak{J}}$.

   With complex coordinates in the diagonalizable branch, eigenvalue-grouped divergence symbols `repairedJordanSymEval` in the Jordan branch, and domain $S_{\mathfrak{J}}$, the repaired procedure `MJLS.satE` satisfies Theorem 5 unconditionally (`sat_longTermExp_eq_satE`), and its Section 4.1 second-moment counterpart `MJLS.satV` satisfies `sat_longTermVar_eq_satV`.

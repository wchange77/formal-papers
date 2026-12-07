# Fast Orthogonal Matching Pursuit through Successive Regression (`arXiv:2404.00146v1`)

## Formalization Notes

All notes below refer to the compiled LaTeX source of Huiyuan Yu, Jia He, and Maggie Cheng, *Fast Orthogonal Matching Pursuit through Successive Regression* (`arXiv:2404.00146v1`, ICPR 2024).

### 1. Intercept Initialization $\boldsymbol{z}_0 = \mathbf{1}$ in Algorithm 1 (`alg:omp-sr`) and Algorithm 2 (`alg:bsr`)

- **Source locations**: Section 2, Algorithm 1 (`alg:omp-sr`, `model.tex:13-33`) and Algorithm 2 (`alg:bsr`, `model.tex:89-120`).
- **Note**:
  1. Both pseudocodes initialize $\boldsymbol{z}_0 = \mathbf{1}$ and regress selected atoms onto $\boldsymbol{z}_0$ (`model.tex:13,19,89,95-97`), while omitting $\boldsymbol{z}_0$ from the final residual $\boldsymbol{r}^t$ and reconstructed estimate $\boldsymbol{x}$ (`model.tex:30,32,116,119`). Consequently $\boldsymbol{r}^t$ is generally **not** orthogonal to selected atoms, and greedy selections diverge from OMP/gOMP.
  2. In Algorithm 2 (`alg:bsr`, `model.tex:97-101`), line 100 computes $\boldsymbol{\gamma}_{\Gamma_l, j} = Z_{\Gamma_l}^+ \boldsymbol{a}_j$ directly on $\boldsymbol{a}_j$ rather than on the sequentially updated vector; because earlier direction blocks are unconditionally mutually orthogonal (`transpose_bsrBlockDir_mul_eq_zero_of_lt` in `BsrAlgorithm.lean`, and `transpose_literalBsrBlockDir_mul_allOnesVec` in `AlgorithmErrata.lean`), this matches sequential projection unconditionally via Moore–Penrose identities without requiring full rank (`literalBsrBlockGamma_eq_pinv_updated` in `AlgorithmErrata.lean`). However, subtracting $\gamma_{0, j} \mathbf{1}$ across a block of size $c \ge 2$ can still collapse rank even when the selected columns of $\Phi$ are linearly independent.
- **Counterexamples (`AlgorithmErrata.lean`)**:
  - Concrete $4 \times 4$ non-orthogonal rational unit-column dictionary `literalAlgCeDict` satisfying $\mu = 12 / 37$, $(2k - 1)\mu = 36 / 37 < 1$, $\mu_1(1) + \mu_1(2) = 24 / 37 < 1$ for $k = 2$, and full column rank on every subset (`literalAlgCe_coherence_lt_one`):
    - For $c = 1$ and $\boldsymbol{x}_1 = (10, 1, 0, 0)$, the repaired algorithms (`ompSrRun`, `ompRun`, `bsrRun`, `gompRun`) all recover $\boldsymbol{x}_1$ in $2$ steps (`literalAlgCe_repaired_recovers`), whereas `literalOmpSrRun` selects $(0, 2)$ instead of $(0, 1)$ (`literalAlgCe_ompSrRun_ne_signal`), violates step-1 orthogonality with $\langle \boldsymbol{\varphi}_0, \boldsymbol{r}^1 \rangle = 24/7 \ne 0$ (`literalAlgCe_ompSr_residual_not_orth_of_seq`), and fails recovery for **every** atom sequence (`literalAlgCe_ompSrRun_ne_signal`). Similarly, closed-loop `literalBsrRun` at $c = 1, \delta = 0$ selects `{0}` then `{2}` and fails recovery (`literalAlgCe_bsr_c1_blocks`, `literalAlgCe_bsr_c1_fails_recovery`).
    - For $c = 2$ and $\boldsymbol{x}_2 = (17/25, 31/25, 0, 0)$, repaired `bsrRun` and `gompRun` recover $\boldsymbol{x}_2$ in $1$ step (`literalAlgCe_c2_repaired_recovers`), whereas closed-loop `literalBsrRun` selects `{0, 1}` yet `literalBsrInterceptProj` collapses rank from $2$ to $1$, yielding $\boldsymbol{r}^1 = (1/2, 1/2, 1/2, 1/2) \ne 0$ and failing recovery (`literalAlgCe_bsr_c2_fails_recovery`).
    - `literalAlgCe_bsr_two_step_collapse` additionally exhibits complete collapse of `literalBsrBlockDir` to $0$ at step $1$ while repaired `bsrBlockDir` remains nonzero.
- **Repairs (`Algorithms.lean`, `BsrAlgorithm.lean`)**:
  - Omitting the $\boldsymbol{z}_0 = \mathbf{1}$ intercept and regressing successively onto the previous direction vectors/blocks yields `ompSrRun` and `bsrRun`, proved unconditionally equal in residuals to `OMP` / `gOMP` and equal in coefficients and reconstructed signals (`ompSrRun_eq_bsrEstimate_and_ompRun`, `bsrRun_eq_gompRun`).

### 2. Unrestricted Strong Greedy Ratio $\rho_c(\boldsymbol{r}) < 1$ When $c \nmid k$ (Theorem 1)

- **Source locations**: Section 3.2 (`shorttheory.tex:31-48`, Eq. (1) `eq:rho-c-def`, Theorem 1 `thm:strong`, Eq. (2) `eq:rho-c`) and Appendix A (`appendix.tex:7-17`).
- **Note**: In Eq. (1) (`eq:rho-c-def`), the candidate $c$-blocks $\Omega_1, \Omega_2$ range over all $c$-element subsets of $\mathcal{J}$ without excluding previously selected atoms $\Gamma$. When $c \nmid k$, once fewer than $c$ optimal atoms remain unselected ($0 < |\Lambda_{\mathrm{opt}} \setminus \Gamma| < c$), a block $\Omega_2$ achieving the strictly largest overlap $|\Omega_2 \cap \Lambda_{\mathrm{opt}}|$ must include already-selected optimal atoms in $\Gamma$ (to which the residual $\boldsymbol{r}$ is orthogonal). Comparing the step's greedy block $\Omega_{\mathrm{mid}} \subseteq \mathcal{J} \setminus \Gamma$ against such an $\Omega_2$ can make $\rho_c(\boldsymbol{r}) \ge 1$ even when BSR only picks non-optimal filler on the last step and recovers $\boldsymbol{x}$ in $\lceil k / c \rceil$ iterations.
- **Counterexample (`Errata.lean`)**:
  - Concrete $5 \times 5$ non-orthogonal rational unit-column dictionary `remainderStepCeDict` with $\mu = 11 / 61 > 0$, $(2k - 1)\mu = 55 / 61 < 1$, and exact $3$-sparse signal $\boldsymbol{x} = (4, 3, 1, 0, 0)$ with $c = 2$: BSR uniquely selects $\Gamma_1 = \{0, 1\}$ and $\Gamma_2 = \{2, 3\}$, recovering $\boldsymbol{x}$ in $\lceil 3 / 2 \rceil = 2$ iterations (`remainderStepCe_stepOne`, `remainderStepCe_stepTwo_recovery`), yet on the active step-2 residual $\boldsymbol{r}_1 \ne 0$ the unrestricted ratio satisfies $\rho_2(\boldsymbol{r}_1) = 1$ with positive denominator (`remainderStepCe_strongGreedyRatio_fails`).
- **Repairs (`Defs.lean`, `StrongRecovery.lean`)**:
  - Restricting candidate $c$-blocks to unselected atoms $\Omega_1, \Omega_2 \subseteq \mathcal{J} \setminus \Gamma$ (`stepGreedyRatio`) recovers Theorem 1 (`thm:strong`) verbatim for all $k, c \ge 1$ (`bsr_strong_exact_recovery`). Under the original unrestricted condition $\rho_c(\boldsymbol{r}) < 1$, Theorem 1 also holds whenever $c \mid k$ (`bsr_strong_exact_recovery_of_dvd`).

### 3. Intermediate Neumann Subblock Inequality in the Proof of Lemma 2 (`eq:lm-mu`)

- **Source location**: Appendix D (`appendix.tex:114, 131-139`), proof of Lemma 2 (`eq:lm-mu`).
- **Note**: In item `2).` of Appendix D, the proof claims $\|( (X^\top X)^{-1} )_{\Pi, :}\|_1 \le (1 - \mu_1(l))^{-1}$, passing from $\|(-A)^k\|_1 \le \|A\|_1^k$ to $\sum_{k=0}^\infty \|A_{\Pi, :}\|_1^k$ on row subblocks. Because $(A^2)_{\Pi, :} = A_{\Pi, :} A$ pairs a row slice of $A$ with the full matrix $A$ (bounded by $\mu_1(n - 1)$ rather than $\mu_1(l)$), the subblock bound $(1 - \mu_1(l))^{-1}$ fails in general even when $\mu_1(l) + \mu_1(n) < 1$ holds.
- **Counterexample (`Errata.lean`)**:
  - Concrete $5 \times 4$ rational unit-column dictionary `neumannSubblockCeDict` ($\mu = 19 / 81$), $X_{\mathrm{set}} = \{0, 1, 2\}$ ($n = 3$), $\Pi = \{0, 1\}$, $k = 2$, $l = \min(|\Pi|, k - 1) = 1$: $\mu_1(1) + \mu_1(3) = 57 / 81 < 1$ and $X^\top X$ is invertible (`neumannSubblockCe_cumulativeCoherence`, `neumannSubblockCe_gram_inv`), yet $(1 - \mu_1(1))^{-1} = 81 / 62 < 6561 / 4300 = \|((X^\top X)^{-1})_{\Pi, :}\|_1$ (`neumannSubblockCe_subblock_norm_gt`).
- **Repair (`WeakRecovery.lean`)**:
  - Lemma 2 (`eq:lm-mu`) itself ($\max_{\boldsymbol{\psi} \in \Psi_{\bar{J}}} \|(X^+)_{\Pi, :} \boldsymbol{\psi}\|_1 < 1$ whenever $\mu_1(l) + \mu_1(n) < 1$) remains true and is proved directly from normal equations and extremal $k$-subset partitioning (`pinvSubblockColL1_lt_one_of_cumulativeCoherence`, `l1OpNorm_pinvRowBlock_lt_one_of_cumulativeCoherence`).

### 4. Strong Coherence Conditions in Lemma 3 (`lm-strong-mu`) and Theorem 3 (`eq:thm-strong-mu`) for Block Size $c \ge 2$

- **Source locations**: Section 3.2 (`shorttheory.tex:128-142`, Theorem 3 `eq:thm-strong-mu`, Eq. (7) `eq:ultimate`) and Appendix E (`appendix.tex:145-217`, Lemma 3 `lm-strong-mu`).
- **Note**: Both Lemma 3 (`lm-strong-mu`, $\mu_1(l) + \mu_1(n) < 1 \implies \rho_c(\boldsymbol{r}) < 1$) and Theorem 3 (`eq:thm-strong-mu`, $\mu(2k - 1) < 1$ guarantees recovery within $\lceil k / c \rceil$ iterations) fail when $c \ge 2$. Intuitively, even if the top non-optimal correlation is strictly smaller than the top optimal correlation ($\rho(\boldsymbol{r}) < 1$), a non-optimal atom can still have larger correlation than a *different*, smaller optimal atom, causing a non-optimal atom to swap in ahead of it and increase the block $\ell_2$ norm.
- **Counterexamples (`Errata.lean`)**:
  - Concrete $4 \times 4$ rational unit-column dictionary `strongCoherenceCeDict` ($\mu = 7 / 25$) and exact $2$-sparse signal $\boldsymbol{x} = (10, 1, 0, 0)$ satisfy $(2k - 1)\mu = 21 / 25 < 1$ and $\mu_1(1) + \mu_1(2) = 14 / 25 < 1$ (`strongCoherenceCe_strongMutualBound_lt_one`, `strongCoherenceCe_cumulativeCoherence`), yet for $c = 2$:
    - $\rho_2(\boldsymbol{y}) = \rho_2^{\mathrm{step}}(\boldsymbol{y}, \emptyset) = 1$ (violating $< 1$, `strongCoherenceCe_greedyRatios_eq_one`),
    - greedy selection uniquely picks $\{0, 2\}$ instead of $\{0, 1\}$, leaving nonzero residual $(0, 1, 0, 0)$ and failing $\lceil 2 / 2 \rceil = 1$-step recovery (`strongCoherenceCe_unique_max_block`, `strongCoherenceCe_oneStep_failure`).
  - On the $4 \times 3$ sub-dictionary `strongCoherenceCeSubDict` omitting the unused fourth column, both $1 < \rho_2(\boldsymbol{y}_3)$ and $1 < \rho_2^{\mathrm{step}}(\boldsymbol{y}_3, \emptyset)$ hold strictly (`strongCoherenceCeSub_greedyRatios_gt_one`).
- **Repairs (`StrongCoherence.lean`, `WeakRecovery.lean`)**:
  - For $c = 1$ (OMP-SR / single-atom BSR), Lemma 3 (`lm-strong-mu`) and Theorem 3 (`eq:thm-strong-mu`) hold verbatim and are proved in `StrongCoherence.lean` (`weakGreedyRatio_lt_one_of_cumulativeCoherence_subset`, `bsr_strong_coherence_recovery_c_one`). For general $c \ge 1$, recovery within $k$ steps holds under `weakGreedyRatio_lt_one` (`bsr_weak_exact_recovery`) and $\mu(2k - 1) < 1$ / $\mu_1(l) + \mu_1(n) < 1$ (`WeakRecovery.lean`).

## Source & Attribution

- **Title**: *Fast Orthogonal Matching Pursuit through Successive Regression*
- **Author(s)**: Huiyuan Yu, Jia He, Maggie Cheng
- **Copyright**: Copyright © 2025 Huiyuan Yu, Jia He, Maggie Cheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.00146 (`arXiv:2404.00146v1`); ICPR 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical definitions, algorithms, operation-count comparisons, exact recovery theorems, and noisy sparse-approximation properties in *Fast Orthogonal Matching Pursuit through Successive Regression* (`arXiv:2404.00146v1`, ICPR 2024), formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) strictly inside `namespace Papers.arxiv_2404_00146`.

- All mathematical theorems, lemmas, algorithmic equivalences, and complexity bounds from `introduction.tex`, `model.tex`, `shorttheory.tex`, and `appendix.tex` are proved under standard Lean axioms, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Matrix.pinv`, `Matrix.colEuclidean`, `Matrix.mutualCoherence`, `Matrix.toEuclideanLin`, `EuclideanSpace`).
- Discrepancies identified in the literal `z_0 = 1` pseudocode, remainder-step ratio (`c ∤ k`), intermediate Neumann subblock inequality, and `c ≥ 2` strong coherence sufficiency are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`, `Errata.lean`, and `AlgorithmErrata.lean`.
- Empirical image/graph experiments and wall-clock runtime measurements (`experiment.tex`, `tables.tex` except theoretical flop tables Table 1 `tbl:flops-qr` / Table 2 `tbl:flops-sr`) lie outside the mathematical theorem scope.

## Module Map

- [`Papers/arxiv_2404_00146.lean`](Papers/arxiv_2404_00146/): root export module importing all submodules in `Papers/arxiv_2404_00146/` below.
- [`Defs.lean`](Papers/arxiv_2404_00146/Defs.lean): dictionary setup (`IsUnitColumnDictionary`), signal support on canonical `EuclideanSpace.l0Norm` / `EuclideanSpace.l1Norm` and `LinearIsometry.piLpExtendByZero`, `(BP)` / `(MOF)` / `(OMP)` / `(Sparse Approximation)` problem formulations, Moore–Penrose least squares (`pinvLeastSquares`), matrix operator norms (`Matrix.l1OpNorm`, `Matrix.linftyOpNorm`), greedy ratios (`strongGreedyRatio`, `stepGreedyRatio`, `weakGreedyRatio`), cumulative coherence (`cumulativeCoherence`), and per-iteration flop bounds (`qrOmpTotalFlops`, `ompSrTotalFlops`).
- [`Algorithms.lean`](Papers/arxiv_2404_00146/Algorithms.lean): subspace residuals (`bsrResidual`), greedy selectors (`IsOmpGreedyChoice`, `IsBsrGreedyBlock`, `chooseOmpAtom`, `chooseBsrBlock`), trajectory predicates and runners (`ompRun`, `gompRun`), and repaired `OMP-SR` (`ompSrRun`) with equivalence `ompSrRun = ompRun`.
- [`BsrAlgorithm.lean`](Papers/arxiv_2404_00146/BsrAlgorithm.lean): repaired `BSR` (`bsrRun`) with equivalence `bsrRun = gompRun`, noisy sparse-approximation residual bounds, and literal $\boldsymbol{z}_0 = \mathbf{1}$ pseudocode models (`literalOmpSrRun`, `literalBsrRun`).
- [`WeakRecovery.lean`](Papers/arxiv_2404_00146/WeakRecovery.lean): weak exact recovery (Theorem 2, `thm:weak`), pseudoinverse subblock condition (Lemma 1, `eq:lm-rho`), direct proof of cumulative coherence bound (Lemma 2, `eq:lm-mu`), and single-atom recovery corollaries under cumulative and mutual coherence.
- [`StrongRecovery.lean`](Papers/arxiv_2404_00146/StrongRecovery.lean): repaired strong exact recovery (Theorem 1, `thm:strong`) within $\lceil k / c \rceil$ (`k ⌈/⌉ c`) steps via `stepGreedyRatio < 1`, and the $c \mid k$ specialization via `strongGreedyRatio < 1`.
- [`StrongCoherence.lean`](Papers/arxiv_2404_00146/StrongCoherence.lean): single-atom ($c = 1$) greedy-ratio equivalences, cumulative-coherence sufficiency (Lemma 3, `lm-strong-mu`), index bound $n + l \le 2k - 1$ (Eq. (12), `eq:n+l`), repaired Theorem 3 (`eq:thm-strong-mu`) for $c = 1$, and non-orthogonal joint non-vacuity witnesses (`nonvacuity_strong_recovery_witness`).
- [`Errata.lean`](Papers/arxiv_2404_00146/Errata.lean): compiling rational unit-column counterexamples for Lemma 3 (`lm-strong-mu`) and Theorem 3 (`eq:thm-strong-mu`) at $c = 2$, unrestricted $\rho_c(\boldsymbol{r}) < 1$ at $c \nmid k$ ($k = 3, c = 2$), and the Neumann subblock inequality in Appendix D.
- [`AlgorithmErrata.lean`](Papers/arxiv_2404_00146/AlgorithmErrata.lean): compiling rational unit-column counterexamples for the literal $\boldsymbol{z}_0 = \mathbf{1}$ pseudocode of Algorithm 1 (`alg:omp-sr`) and Algorithm 2 (`alg:bsr`) ($c = 1$ and $c = 2$), together with orthogonality analysis of $Z_{\Gamma_l}^+ \boldsymbol{a}_j$.

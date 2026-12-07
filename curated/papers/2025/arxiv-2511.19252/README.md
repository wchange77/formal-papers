# Exponential Consensus through Z-Control in High-Order Multi-Agent Systems

Lean 4 formalization of the analytical theory in Angela Monti and Fasma Diele,
*"Exponential Consensus through Z-Control in High-Order Multi-Agent Systems"*
(`arXiv:2511.19252v1`, `math.OC`, 2025).

## Formalization Notes

See `## Formalization Notes` for three statement-discrepancy notes recorded during formalization of `arXiv:2511.19252v1` (the recursion index convention in Section 3.1, the sign of `(z_\ell - z_k)` vs. `(z_k - z_\ell)` in `(4.20)` and `(4.22)`, and the minimum-norm qualification on least-squares uniqueness in `(5.4)`), together with their Lean counterexamples and amended formulations.

# Statement Discrepancies and Formalization Notes (`arXiv:2511.19252v1`)

This file records three minor statement discrepancies encountered while formalizing Angela Monti and Fasma Diele, *"Exponential Consensus through Z-Control in High-Order Multi-Agent Systems"* (`arXiv:2511.19252v1`) in Lean 4, together with the corresponding counterexamples and amended statements in `namespace Papers.arxiv_2511_19252`.

---

## Source & Attribution

- **Title**: *Exponential Consensus through Z-Control in High-Order Multi-Agent Systems*
- **Author(s)**: Angela Monti, Fasma Diele
- **Copyright**: Copyright © 2025 Angela Monti, Fasma Diele (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.19252 (`arXiv:2511.19252v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical model, definition, lemma, theorem, remark, compatibility identity, rank bound, least-squares and Tikhonov control synthesis, and analytical benchmark parameter regime across Sections 2–6 of `arXiv:2511.19252v1` is formalized under standard Lean axioms (including its supporting `PaperLib` prerequisites `PaperLib.Combinatorics.Digraph.WeightedLaplacian`, `PaperLib.Analysis.ODE.DampedHierarchy`, `PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`, and `PaperLib.Geometry.Euclidean.CayleyTransform`). Numerical trajectory plots (Figures 1–10) and empirical CPU-timing or numerical threshold tables (Tables 1–2 in Section 6) illustrate numerical ODE experiments and are outside theorem scope; note, however, that the rank deficiency `N d - d(d + 1)/2` observed numerically in `(5.3)` (`\eqref{rank}`) and Table 2 is proved rigorously as an analytical upper bound via the Euclidean rigid-motion subspace of `\ker(\mathbb{L}_B)`, together with strict left-kernel enlargement for `d ≥ 2` and an exact rank-attainment witness.

## Module Map

All paper-specific declarations reside in `namespace Papers.arxiv_2511_19252` and are exported by `Papers/arxiv_2511_19252.lean`:

- **`Papers/arxiv_2511_19252/ConsensusModel.lean`** (Sections 2 and 3.1):
  - General `(k + 1)`-th order continuous-time multi-agent consensus systems (`IsKthOrderConsensusSol`, `(2.1)`) over a finite agent set and a real normed space, using `Matrix.IsWeightBalanced` and `Matrix.outLaplacian` from `PaperLib.Combinatorics.Digraph.WeightedLaplacian`.
  - Conservation of the top-state population mean (`agentMean_top_eq_initial`, Lemma 1, witnessed by `kthOrderConsensus_fin3_euclidean2_witness`) and equivalence between asymptotic top-state consensus and decay of `\Gamma(t)` (`achievesTopConsensus_iff_tendsto_consensusParam`, `(2.2)`).
  - Direct actuation on the highest-order state (`IsDirectControlledSol`, `(3.2)`), exact characterization of mean preservation by zero-sum controls (`agentMean_preserved_iff_sum_control_eq_zero`, Theorem 1), closed-form exponential error decay and mean preservation under `directZControl` (`directZControl_preserves_mean_and_exponential_consensus`, Theorem 2), and conservation of the top-state mean under lower-order indirect actuation (`agentMean_top_eq_initial_of_isIndirectControlledSol`, Remark 1).
- **`Papers/arxiv_2511_19252/OpinionDynamics.lean`** (Section 4.1):
  - Directed-cycle skew-symmetric perturbation matrix `opinionCycleSkew`, adaptive perturbation scale `opinionEpsilon` (`(4.2)`), and directed state-dependent interaction matrix `opinionWeightMatrix`.
  - Proofs of nonnegativity, strict positivity, strong connectivity, equal row and column sums (`Matrix.IsWeightBalanced`), and genuine directed asymmetry (`not_isSymm_opinionWeightMatrix`).
  - Smoothed generalized Hegselmann–Krause influence kernel `smoothedHKInfluence` built from `Real.sigmoid`, direct Z-control consensus theorems (`opinion_directZControl_consensus`, `smoothedHKOpinion_directZControl_consensus`), and a concrete 10-agent planar witness (`smoothedHKOpinion_ten_agent_plane_witness`).
- **`Papers/arxiv_2511_19252/CuckerSmale.lean`** (Sections 4.2, 4.2.1, 4.3, and 4.3.1):
  - Cucker–Smale communication weights `csWeight` (`(4.3)`, `(4.9)`), first-order derivative weights `csDerivWeight` (`(4.5)`, `(4.15)`), and uncontrolled second-order derivative weights `csSecondDerivWeight0` (`(4.16)`).
  - Trajectory jet calculus (`hasDerivAt_csWeight`, `hasDerivAt_csWeight_of_add`, `hasDerivAt_outWeight_csWeight`, `hasDerivAt_csDerivWeight_mul_inner`) and pairwise difference expansions (`sum_cs_interaction_diff_expand`, `hasDerivAt_interaction_diff_expand`) on real inner product spaces.
  - Direct Z-control stabilization for second-order velocity flocking (`cuckerSmale2_directZControl_consensus`) and third-order acceleration flocking (`cuckerSmale3_directZControl_consensus`), with smooth witnesses in `\beta = 1 > 1/2`.
- **`Papers/arxiv_2511_19252/IndirectControl.lean`** (Sections 3.1, 4.2–4.3 Remarks 2–3, 5, and 6):
  - Agentwise damped consensus error hierarchy `agentDampedError` built on `PaperLib.Analysis.ODE.DampedHierarchy`, equivalence with the binomial differential operator, polynomial-exponential closed forms, and consensus decay (`indirectZControl_hierarchy_consensus`, `eq_closedForm_of_secondOrder_consensusError`, `agentMean_eq_initial_of_secondOrder_consensusError`).
  - General position- and velocity-actuated right-hand sides (`posIndirectRHS`, `velIndirectRHS`, `velIndirectRHSPaper`) and population zero-sum identities under weight balance.
  - Stacked block matrix `indirectBlockMatrix` (`\mathbb{L}_B`), zero-sum necessity `(5.2)`, embedding of Euclidean translations and skew-symmetric rotations into `\ker(\mathbb{L}_B)` and `\ker(\mathbb{L}_B^\top)`, analytical rank bound `\mathrm{rank}(\mathbb{L}_B) \le N d - d(d + 1)/2` (`rank_indirectBlockMatrix_le`, `(5.3)`), strict left-kernel dimension bound for `d \ge 2` (`finrank_ker_transpose_indirectBlockMatrix_ge`, `lt_finrank_ker_transpose_indirectBlockMatrix`), exact rank-attainment sharpness witness (`rank_indirectBlockMatrix_sharp_fin3_euclidean2`), agent-count threshold `one_le_rankBound_iff_ceil_le`, a witness showing zero-sum compatibility is not sufficient for exact solvability (`zero_sum_not_sufficient_indirectBlockMatrix_witness`), and Moore–Penrose minimum-norm and Tikhonov regularized controls (`indirectMinNormControl`, `existsUnique_indirectMinNormControl`, `indirectTikhonovControl`, `tendsto_indirectTikhonovControl`, `indirectTikhonovControl_minimizes_and_norm_le`) via `PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`.
- **`Papers/arxiv_2511_19252/CuckerSmaleIndirect.lean`** (Sections 4.2.2, 4.3.2, 4.3.3, and 5):
  - Complete closed-loop jet derivations, equivalences between the damped error ODEs and `\mathbb{L}_B U = -\mathcal{R}`, zero-sum compatibility theorems (`sum_cs2PosIndirectRHS_eq_zero` for Theorem 3, `sum_cs3PosIndirectRHS_eq_zero` for Theorem 4, and `sum_cs3VelIndirectRHS_eq_zero` / `sum_cs3VelIndirectRHSPaper_eq_zero` for Theorem 5), exponential consensus theorems, and smooth three-agent planar equilateral-triangle witnesses for all three indirect Cucker–Smale controllers.

## 1. Indexing of the Recursive Damped Error Sequence in Section 3.1

- **Source location**: `main.tex`, Section 3.1, lines 527–539 (p. 5 of `arXiv:2511.19252v1`).
- **Source statement**: Starting from $e_i^{[1]}(t) := x_i^{(k)}(t) - \bar{x}^{(k)}(t)$ and
  $$e_i^{[j]}(t) := \frac{d}{dt} e_i^{[j-1]}(t) + \lambda \, e_i^{[j-1]}(t), \qquad j = 2, \dots, r,$$
  the text states that $e_i^{[r]}(t) = 0_d$ is equivalent to the order-$r$ linear differential equation
  $$\sum_{j=0}^{r} \binom{r}{j} \lambda^j \frac{d^{r-j}}{dt^{r-j}} e_i^{[1]}(t) = 0_d.$$
- **Note**: Because $e_i^{[1]}$ has differential order $0$ in $e_i^{[1]}$, each recursion step increases the differential order by $1$, so $e_i^{[r]}$ has differential order $r - 1$ rather than $r$ (for example, $e_i^{[2]} = \dot{e}_i^{[1]} + \lambda e_i^{[1]}$ has order $1$, whereas the order-$2$ damped equation in Sections 4.2.2 and 4.3.2 corresponds to $e_i^{[3]} = 0_d$). Equivalently, indexing the base error at $0$ (or requiring $e_i^{[r+1]}(t) = 0_d$ in 1-based notation) restores exact equivalence with the order-$r$ binomial differential equation, consistent with Proposition 3.1 of Lacitignola, Diele, Marangi, and Provenzano (2021) and with the bullet list immediately following on line 543 of `main.tex`.
- **Lean counterexamples and amended theorem**:
  - `Papers.arxiv_2511_19252.indirectHierarchy_index_shift_trajectory_counterexample` and `Papers.arxiv_2511_19252.indirectHierarchy_index_shift_order2_counterexample` (`Papers/arxiv_2511_19252/IndirectControl.lean`):
    - At order $r = 1$ ($\lambda = 3$), `indirectHierarchy_index_shift_trajectory_counterexample` exhibits a smooth three-agent planar trajectory (`IsIndirectControlledSol (0 : Fin 1) A 0 x` under `Matrix.undirectedCycle3`) with $x_i^{(2)}(t) = e^{-3t} v_{0,i}$ and positive initial dispersion (`0 < consensusParam (x 1 0)`) satisfying the order-$1$ binomial equation `ODE.dampedBinomialOp 3 1 ... = 0` ($e_i^{[2]} = 0_d$) identically in time while `agentDampedError 3 (x 1) 0 0 0 ≠ 0` ($e_0^{[1]}(0) = v_{0,0} \ne 0_d$).
    - At order $r = 2$ ($\lambda = 1$), `indirectHierarchy_index_shift_order2_counterexample` exhibits a smooth zero-mean three-agent planar profile $w_i(t) = (1 + t) e^{-t} v_{0,i}$ with positive initial dispersion (`0 < consensusParam (w 0)`) satisfying the order-$2$ binomial equation `ODE.dampedBinomialOp 1 2 ... = 0` ($e_i^{[3]} = 0_d$) identically in time while `agentDampedError 1 w 1 0 0 ≠ 0` ($e_0^{[2]}(0) = v_{0,0} \ne 0_d$).
  - `Papers.arxiv_2511_19252.agentDampedError_eq_zero_iff_dampedBinomialOp_eq_zero` and `Papers.arxiv_2511_19252.indirectZControl_hierarchy_consensus` (`Papers/arxiv_2511_19252/IndirectControl.lean`): 0-based `agentDampedError lam w r` (`ODE.dampedError`) matches the order-$r$ binomial operator `ODE.dampedBinomialOp lam r` identically and yields exponential consensus decay.

---

## 2. Sign of the Triple-Sum Factor in Section 4.3.3 Equations `(4.20)` and `(4.22)`

- **Source location**: `main.tex`, Section 4.3.3, `\eqref{eq:dddotz}` (line 1533) and `\eqref{eq:R_itre}` (line 1584) of `arXiv:2511.19252v1`.
- **Source statement**: In the expansion of $\dddot{z}_i$ (`\eqref{eq:dddotz}`) and the resulting velocity-actuated right-hand side $\mathcal{R}_i$ (`\eqref{eq:R_itre}`), the triple sum arising from $\sum_{j,k=1}^N a_{ij}(x)\big(a_{jk}(x) - a_{ik}(x)\big)\dot{z}_k$ is written with the factor $(z_k - z_\ell)$:
  $$+\sum_{j,k=1}^N \sum_{\ell=1}^N a_{ij}(x)\,a_{k\ell}(x)\,\big(a_{jk}(x) - a_{ik}(x)\big)\,(z_k - z_\ell).$$
- **Note**: Substituting the top-level dynamics $\dot{z}_k = \sum_{\ell=1}^N a_{k\ell}(x)(z_\ell - z_k)$ (Section 4.3.3, line 1438) directly into $\sum_{j,k=1}^N a_{ij}(x)\big(a_{jk}(x) - a_{ik}(x)\big)\dot{z}_k$ produces $(z_\ell - z_k)$ rather than $(z_k - z_\ell)$. Because the triple sum has zero population sum over $i = 1, \dots, N$ under weight balance regardless of its overall sign, Theorem 5 (`\label{thm:compat-acc-via-v}`, $\sum_{i=1}^N \mathcal{R}_i = 0_d$) holds for both expressions; however, the exact equivalence between the third-order damped error equation `\eqref{eq:third-order-z}` and the linear block system $\mathbb{L}_B(x, z) U = -\mathcal{R}$ requires the $(z_\ell - z_k)$ sign.
- **Lean counterexample and amended theorems**:
  - `Papers.arxiv_2511_19252.cs3_velIndirect_paperRHS_discrepancy_witness` (`Papers/arxiv_2511_19252/CuckerSmaleIndirect.lean`): exhibits a smooth three-agent trajectory in $\mathbb{R}^2$ ($K = 1$, $\beta = 1$, $\lambda = 1/2$, with control $u_i = -z_i$ and positive initial dispersion `0 < consensusParam (x 2 0)`) solving the velocity-actuated controlled third-order Cucker–Smale system of Section 4.3.3 (`IsIndirectControlledSol (1 : Fin 2) (csWeight 1 1) u x`, `main.tex` lines 1435–1440) and the third-order damped error equation `\eqref{eq:third-order-z}` identically on $\mathbb{R}$, along which $\mathbb{L}_B(x(t), z(t)) U(t) = -\mathcal{R}^{\mathrm{true}}(t)$ holds for all $t$ while $\mathbb{L}_B(x(0), z(0)) U(0) \ne -\mathcal{R}^{\mathrm{paper}}(0)$.
  - `Papers.arxiv_2511_19252.cs3_velIndirect_errorODE_iff_blockMatrix` and `Papers.arxiv_2511_19252.cuckerSmale3_velIndirect_consensus` (`Papers/arxiv_2511_19252/CuckerSmaleIndirect.lean`) establish exact ODE-to-block-system equivalence and exponential consensus for `cs3VelIndirectRHS` (with `(z l - z k)`), while `Papers.arxiv_2511_19252.sum_cs3VelIndirectRHS_eq_zero` and `Papers.arxiv_2511_19252.sum_cs3VelIndirectRHSPaper_eq_zero` verify Theorem 5 for both `cs3VelIndirectRHS` and `cs3VelIndirectRHSPaper`.

---

## 3. Minimum-Norm Qualification for Least-Squares Uniqueness in Section 5 Equation `(5.4)`

- **Source location**: `main.tex`, Section 5, paragraph *"Minimum-norm solution"*, `\eqref{eq:baseline-stacked}` (lines 2306–2310 of `arXiv:2511.19252v1`).
- **Source statement**: Under the heading *"Minimum-norm solution"*, the text writes: *"we adopt a least-squares formulation and select the control as the unique minimizer of $\min_{U \in \mathbb{R}^{Nd}} \|\mathbb{L}_B U + \mathcal{R}\|_2^2$."*
- **Note**: As noted immediately preceding `\eqref{eq:baseline-stacked}`, $\mathbb{L}_B$ has vanishing block-row sums so that $\mathrm{span}\{\mathbf{1}_N \otimes c : c \in \mathbb{R}^d\} \subseteq \ker(\mathbb{L}_B)$ (and more generally all stacked rigid-motion velocities lie in $\ker(\mathbb{L}_B)$). Consequently, whenever $N \ge 1$ and $d \ge 1$, the set of unconstrained least-squares minimizers of $\|\mathbb{L}_B U + \mathcal{R}\|_2^2$ is an affine translate of $\ker(\mathbb{L}_B)$ of dimension at least $d \ge 1$ and is therefore not a singleton; uniqueness holds once one restricts to the minimum-Euclidean-norm least-squares minimizer $U^\star = -\mathbb{L}_B^\dagger \mathcal{R}$ indicated by the paragraph title *"Minimum-norm solution"*.
- **Lean counterexample and amended theorem**:
  - `Papers.arxiv_2511_19252.exists_ne_indirectMinNormControl_isLeastSquaresSol` (`Papers/arxiv_2511_19252/IndirectControl.lean`): for every non-empty finite agent set (`N ≥ 1`), positive state dimension (`d ≥ 1`), interaction weights, state/top-state configurations, and target vector $\mathcal{R}$, constructs a second least-squares minimizer $U' \ne U^\star$ achieving the same minimum residual norm $\|\mathbb{L}_B U' + \mathcal{R}\|_2 = \|\mathbb{L}_B U^\star + \mathcal{R}\|_2$ by translating along $\mathbf{1}_N \otimes c \in \ker(\mathbb{L}_B)$.
  - `Papers.arxiv_2511_19252.existsUnique_indirectMinNormControl` (`Papers/arxiv_2511_19252/IndirectControl.lean`): proves that `indirectMinNormControl` ($U^\star = -\mathbb{L}_B^\dagger \mathcal{R}$) is the unique least-squares minimizer of minimum Euclidean norm.

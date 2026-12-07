# Fast and Certifiable Trajectory Optimization (`arXiv:2406.05846`)

## Source & Attribution

- **Title**: *Fast and Certifiable Trajectory Optimization*
- **Author(s)**: Shucheng Kang, Xiaoyang Xu, Jay Sarva, Ling Liang, Heng Yang
- **Copyright**: Copyright © 2024 Shucheng Kang, Xiaoyang Xu, Jay Sarva, Ling Liang, Heng Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.05846 (`arXiv:2406.05846`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes the mathematical definitions, constructions, propositions, theorems, algorithms, and running examples in `arXiv:2406.05846` entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external `megatheorem` pillars. In particular, Lasserre's sparse Putinar Positivstellensatz used for Theorem 1(ii) is proved directly in `PaperLib.Optimization.SumOfSquares.SparsePositivstellensatz` (built on `PaperLib.Optimization.SparseMoments.Cliques`), and global convergence of Algorithm 1 (`sgsAdmmAlgoIter`) on the dual multi-block SDP is proved directly for all $\sigma > 0$ and $\tau \in (0, 2)$.

Two localized discrepancies in the source preprint (the exponent on `R_k` in Appendix C, Theorem 2, and the need for algebraic clique bounding constraints in Theorem 1) are documented in [Formalization Notes](#formalization-notes) together with formal counterexamples and sharp repairs, from which all downstream certification guarantees follow. Empirical CUDA/GPU runtime benchmarks, plots, and hardware experiments in Sections 4–5 and Appendices D–E are experimental evaluations rather than mathematical theorems and are not formalized.

## Module Map

| Module | Paper Sections & Content |
| :--- | :--- |
| `Papers.arxiv_2406_05846.Defs` | Definition 1 (chain-like sparsity & chain-sparse POP), Riesz functional, Proposition 1 sparse moment relaxation, multi-block symmetric matrix space $\Omega$ and PSD cone $\Omega_+$, standard multi-block SDP, and rank-1 lifting operator. |
| `Papers.arxiv_2406_05846.SparseMomentConvergence` | Proposition 1 weak duality and order monotonicity, exact suboptimality certificate, Theorem 1 (finite-order solvability, asymptotic convergence via sparse Putinar Positivstellensatz, and rank-1 tightness with minimizer extraction), and Theorem 1 counterexample without algebraic clique bounds. |
| `Papers.arxiv_2406_05846.MultiBlockSDP` | Multi-block PSD cone self-duality and blockwise projection $\Pi_{\Omega_+}$, multi-block SDP weak duality, and exact equivalence between the sparse moment relaxation and the standard multi-block SDP via $\mathcal{A}_{\mathrm{mom}}, \mathcal{A}_{\mathrm{ineq}}, \mathcal{A}_{\mathrm{eq}}, \mathcal{A}_{\mathrm{sen}}$. |
| `Papers.arxiv_2406_05846.SgsAdmmAndCertificate` | Algorithm 1 (sGS-ADMM) update operator, $S^{k+1} \in \Omega_+$, fixed-point / KKT optimality equivalence, direct global convergence of Algorithm 1 iterates `sgsAdmmAlgoIter` for all $\sigma > 0, \tau \in (0, 2)$, KKT residuals, regularized Gram positive definiteness and permuted $LDL^\top$ identity, and the refined spectral lower bound & suboptimality certificate. |
| `Papers.arxiv_2406_05846.TraceBoundsAndErrata` | Appendix C, Theorem 2 exact trace formulas, counterexamples to the literal $R_k^2$ / $R_k$ bounds, sharp repaired trace bounds, $R_k = 1$ unit-box specialization, and end-to-end certified suboptimality from clique box bounds. |
| `Papers.arxiv_2406_05846.Examples` | General polynomial trajectory optimization embedding into `ChainSparsePOP`, Example 1 (1-D nonlinear system, chain sparsity, non-vacuity, and Section 2.3 matrix/constraint identities), and Example 2 (Riesz functional identities). |

## Reused Library Foundations

- `PaperLib.Optimization.SparseMoments.Cliques` (clique covers, running intersection property, clique coordinate projections)
- `PaperLib.Optimization.SumOfSquares.SparsePositivstellensatz` (Lasserre's sparse Putinar Positivstellensatz for running-intersection clique decompositions)
- `PaperLib.Optimization.SumOfSquares.{GramMatrix, FlatTruncation, PolynomialOptimization}`
- `PaperLib.Optimization.Conic.{ProperCone, SymmFrobenius, SemidefiniteCone, VolumeLP}`
- `PaperLib.Optimization.FirstOrder.SubspaceGradientDescent` (`Optimization.IsSPD`)

## Formalization Notes

This file records verified discrepancies between compiled statements in Shucheng Kang, Xiaoyang Xu, Jay Sarva, Ling Liang, and Heng Yang, *Fast and Certifiable Trajectory Optimization* (`arXiv:2406.05846`, 2024) and the formally proved statements in `Papers/arxiv_2406_05846/`. All counterexamples and sharp repairs below are proved under standard Lean axioms.

### 1. Appendix C, Theorem 2 (`thm:strom:sgsadmm:existence-rbeta`, `sections/app-existance-Rbeta.tex:8-37`)

**Source statement**: Assuming $\|z(I_k)\|_\infty \le R_k$ for all $k \in [N]$, Theorem 2 claims that the rank-1 lifting trace upper bounds may be chosen as
$$R_\beta = s(|I_k|, \kappa) \cdot R_k^2$$
for each moment matrix block $M_k$, and
$$R_\beta = \max_{\|z(I_k)\|_\infty \le R_k} \{ g_{k,i}(z(I_k)) \} \cdot s(|I_k|, \kappa - d^g_{k,i}) \cdot R_k^2$$
for each localizing matrix block $L_{k,i}$ (the proof at `sections/app-existance-Rbeta.tex:25` writes $s(|I_k|, \kappa) \cdot R_k$ for the moment block).

**Discrepancy**: Because the monomial vector $[z(I_k)]_\kappa$ contains monomials of every degree $0 \le |\alpha| \le \kappa$, its squared Euclidean norm $\operatorname{tr}(M_k(z)) = \sum_{|\alpha| \le \kappa} (z(I_k)^\alpha)^2$ contains degree-$0$ term $1$ and degree-$\kappa$ terms up to $R_k^{2\kappa}$. Consequently, the fixed exponent $R_k^2$ (and $R_k$) fails both when $R_k > 1$ (with $\kappa \ge 2$) and when $0 < R_k < 1$ (where even the constant term $1$ can exceed $s(|I_k|, \kappa) R_k^2$). For localizing matrices $L_{k,i}(z) = g_{k,i}(z(I_k)) [z(I_k)]_{\kappa - d^g_{k,i}} [z(I_k)]_{\kappa - d^g_{k,i}}^\top$, the same exponent mismatch occurs (and bounding $g_{k,i}(z(I_k)) \cdot \|v\|_2^2$ by $(\max g_{k,i}) \cdot B$ also uses $g_{k,i}(z(I_k)) \ge 0$, which holds for every feasible $z$).

**Formal counterexamples** (in `Papers/arxiv_2406_05846/TraceBoundsAndErrata.lean`):
- `Papers.arxiv_2406_05846.counterexample_thm2_moment_gt_one`: for $d = 1, N = 1, I_0 = \{0\}, \kappa = 2, R_0 = 2, z = (2)$, $\|z(I_0)\|_\infty \le R_0$ holds, yet $\operatorname{tr}(M_0(z)) = 1 + 4 + 16 = 21 > 12 = s(1, 2) R_0^2 > 6 = s(1, 2) R_0$.
- `Papers.arxiv_2406_05846.counterexample_thm2_moment_lt_one`: for $d = 1, N = 1, I_0 = \{0\}, \kappa = 1, R_0 = 1/2, z = (0)$, $\operatorname{tr}(M_0(z)) = 1 > 1/2 = s(1, 1) R_0^2$.
- `Papers.arxiv_2406_05846.counterexample_thm2_localizing_gt_one`: with $g_{0,0}(x) = 1 + x^2$ ($d^g = 1$), $\kappa = 3$, $R_0 = 2$, $z = (2)$, $\operatorname{tr}(L_{0,0}(z)) = 105 > 60 = (\max_{|x|\le 2} g_{0,0}(x)) \cdot s(1, 2) R_0^2$.
- `Papers.arxiv_2406_05846.counterexample_thm2_localizing_lt_one`: with $g_{0,0}(x) = 1 + x^2$, $\kappa = 2$, $R_0 = 1/2$, $z = (1/2)$, $\operatorname{tr}(L_{0,0}(z)) = 25/16 > 10/16 = (\max_{|x|\le 1/2} g_{0,0}(x)) \cdot s(1, 1) R_0^2$.

**Sharp repair** (in `Papers/arxiv_2406_05846/TraceBoundsAndErrata.lean`):
- Exact tight sum (`Papers.arxiv_2406_05846.trace_rankOneMomentMatrix_le_exact`, sharpness attained at the corner `z = fun _ ↦ R` in `Papers.arxiv_2406_05846.trace_rankOneMomentMatrix_eq_exact_at_corner`):
  $$\operatorname{tr}(M_k(z)) \le \sum_{|\alpha| \le \kappa} R_k^{2|\alpha|}.$$
- Closed-form repaired bounds (`Papers.arxiv_2406_05846.trace_rankOneMomentMatrix_le_repaired`, `Papers.arxiv_2406_05846.trace_rankOneLocalizingMatrix_le_repaired`, and unified `Papers.arxiv_2406_05846.trace_rankOneLift_le_repairedTraceBound`):
  $$R_\beta = s(|I_k|, \kappa) \cdot \max(1, R_k)^{2\kappa}$$
  for $M_k$, and (for feasible $z$, so $g_{k,i}(z(I_k)) \ge 0$)
  $$R_\beta = \left(\sup_{\|w\|_\infty \le R_k} g_{k,i}(w)\right) \cdot s(|I_k|, \kappa - d^g_{k,i}) \cdot \max(1, R_k)^{2(\kappa - d^g_{k,i})}$$
  for $L_{k,i}$. On the rescaled unit box $R_k = 1$ used in Section 5 of the paper, these coincide with the paper's literal formulas (`Papers.arxiv_2406_05846.trace_rankOne_rescaled_unit_box`). Combining the repaired bounds with the spectral lower bound yields the full downstream suboptimality certificate (`Papers.arxiv_2406_05846.certified_suboptimality_of_box_bound`).

### 2. Section 2.2, Theorem 1 (`thm:strom:popsdp:convergence-sparsemoment`, `sections/pop-sdp-conversion.tex:164-172`)

**Source statement**: Theorem 1 cites Lasserre (2006) and states: "Suppose $\forall k \in [N]$, $\exists R_k > 0$ such that $\|z(I_k)\|_\infty \le R_k$. Then (i) Problem (6) is solvable for any $\kappa \ge \kappa_0$; (ii) $p_\kappa^\star \le p^\star$ and $p_\kappa^\star \to p^\star$ as $\kappa \to \infty$; (iii) $\operatorname{rank}(M_k^\star) = 1\;\forall k \implies p_\kappa^\star = p^\star$."

**Discrepancy**: If $\|z(I_k)\|_\infty \le R_k$ is read only as a geometric bound satisfied by feasible points of the POP rather than as an explicit algebraic bounding constraint included in the clique inequality list $\mathcal{G}_k$ (as required by Lasserre 2006, Assumption 3.1, and noted in the paper's Appendix E (`sections/app-experiments.tex:123`) discussion of the Archimedean condition), then part (i) (solvability) can fail even on a nonempty compact feasible set.

**Formal counterexample** (in `Papers/arxiv_2406_05846/SparseMomentConvergence.lean`):
- `Papers.arxiv_2406_05846.counterexample_thm1_unbounded_without_algebraic_bound`: for $d = 2, N = 1, I_0 = \{0, 1\}$, objective $-z_0$, and constraints $z_0 - 1/2 \ge 0$, $z_1 - 1/2 \ge 0$, $1 - z_0 z_1 \ge 0$, the feasible set is nonempty ($z = (1, 1)$) and satisfies $\|z(I_0)\|_\infty \le 2$, yet at $\kappa = 1 = \kappa_0$ the moment relaxation is unbounded below ($\forall M \in \mathbb{R}, \exists \varphi$ feasible with objective $\le M$), hence not solvable.

**Sharp repair** (in `Papers/arxiv_2406_05846/SparseMomentConvergence.lean`):
- Assuming nonemptiness of the feasible set and explicit algebraic clique ball or box constraints (`Papers.arxiv_2406_05846.ChainSparsePOP.HasCliqueBallOrBoxBounds`), all three parts of Theorem 1 hold (`Papers.arxiv_2406_05846.exists_sparseMoment_optimal`, `Papers.arxiv_2406_05846.tendsto_relaxVal_optVal`, `Papers.arxiv_2406_05846.relaxVal_eq_optVal_of_rank_one`, and bundled `Papers.arxiv_2406_05846.convergence_sparseMomentRelaxation`). Part (iii) (rank-1 tightness) holds without algebraic clique bounds.

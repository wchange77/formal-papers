# Decentralized Design of Consensus Protocols with Minimal Communication Links Based on Directed Spanning Tree

## Formalization Notes

Three mathematical discrepancies in `ccdc.tex` (`arXiv:2603.16182`, `v1`) are documented with formal counterexamples and amended statements in `## Formalization Notes`:

1. **Definition 1 (`ccdc.tex:179`)**: prints a union $\bigcup_{K \in \mathbf{K}_{\mathrm{D}}}$ instead of the intersection $\bigcap_{K \in \mathbf{K}_{\mathrm{D}}}$ in the definition of decentralized fixed modes.
2. **Section 3 (`ccdc.tex:269`)**: equates $(\|A^{-1}\|)^{-1}$ with $\min_i \sum_j |a_{ij}|$ rather than the induced $\ell_\infty$ lower bound $\inf_{\|x\|_\infty = 1} \|A x\|_\infty$.
3. **Section 3, Eq. (20) & Theorem 3, Eq. (22) (`ccdc.tex:241, 276`)**: omits the minus sign in $u_N = -K_N w_{N, n_l} (y_{n_1} + \dots + y_{n_l})$ (while keeping it in Eq. (21) and Example 2), applies $w_{N, n_m}$ instead of $w_{N, n_l}$ in Eq. (22), omits the extra diagonal term $-w_{N, n_l} B K_N$ for $i = n_1$ when bounding the $l$ return-link blocks, and writes non-strict $\le$ rather than strict $<$ over $\operatorname{Re} \lambda \ge 0$.

This document records mathematical inaccuracies identified in the compiled LaTeX source `ccdc.tex` (`arXiv:2603.16182`, `v1`, 2026-03-17), together with formal counterexamples and amended statements verified in Lean 4 under standard Lean axioms.

---

### Note 1: Union vs. Intersection in Decentralized Fixed Modes (Section 2, Definition 1 & Lemma 2, `ccdc.tex:179, 184-187`)

- **Compiled statement**: Definition 1 (`ccdc.tex:179`) writes the set of decentralized fixed modes as a union over all block-diagonal gains,
  $$\Lambda(C^*, A^*, B^*; \mathbf{K}_{\mathrm{D}}) = \bigcup_{K \in \mathbf{K}_{\mathrm{D}}} \sigma(A^* + B^* K C^*),$$
  and Lemma 2 (`ccdc.tex:184-187`) asserts that the multi-agent system can asymptotically achieve state consensus if and only if $\Lambda(C^*, A^*, B^*; \mathbf{K}_{\mathrm{D}})$ contains no eigenvalue of $A^*$ with $\operatorname{Re} \lambda \ge 0$.
- **Mathematical issue**: The union over all $K \in \mathbf{K}_{\mathrm{D}}$ collects every eigenvalue achievable by *any* gain, including destabilizing gains. With the union definition, Lemma 2 fails even for a two-agent scalar system that readily achieves consensus.
- **Counterexample (`FixedModes.lean`, `erratum_literalUnionDef1_counterexample`)**: Take $N = 2$ agents (`V = Fin 2`, root `r = 0`), scalar state and input ($n = m = 1$), $A = [1]$, $B = [1]$, and directed spanning tree edge $0 \to 1$ with $W = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$. Under $K_0 = [0], K_1 = [2]$, the closed-loop fundamental edge matrix is $[-1]$, which is Hurwitz stable, so the system achieves asymptotic consensus. However, choosing $K_0 = [0], K_1 = [0]$ yields $A^* + B^* K C^* = [1] = A^*$, so $\lambda = 1 \in \sigma(A^*)$ satisfies $\operatorname{Re} \lambda = 1 \ge 0$ and $1 \in \bigcup_{K \in \mathbf{K}_{\mathrm{D}}} \sigma(A^* + B^* K C^*)$ while not being a decentralized fixed mode.
- **Repair (`FixedModes.lean`, `isDecentralizedFixedMode`, `not_isAsymptoticConsensus_of_exists_unstable_isDecentralizedFixedMode`, `theorem1_bipartiteRank_of_isAsymptoticConsensus`)**: Using the standard Wang–Davison intersection $\Lambda_{\mathrm{DFM}}(C^*, A^*, B^*) = \bigcap_{K \in \mathbf{K}_{\mathrm{D}}} \sigma(A^* + B^* K C^*)$, every decentralized fixed mode lies in $\sigma(A^*) = \sigma(A)$, any decentralized fixed mode with $\operatorname{Re} \lambda \ge 0$ precludes asymptotic consensus for all $K \in \mathbf{K}_{\mathrm{D}}$, and the Anderson–Clements bipartite rank inequality $(N - 1) n \le \operatorname{rank} M_{\alpha, \beta}(\lambda_0)$ holds for every non-DFM $\lambda_0 \in \mathbb{C}$.

---

### Note 2: Induced $\ell_\infty$ Norm of a Matrix Inverse (Section 3, `ccdc.tex:269`)

- **Compiled statement**: In Section 3 (`ccdc.tex:269`), immediately before Theorem 3, the text writes
  $$\|A\| = \max_{1 \le i \le m} \sum_{j=1}^n |a_{ij}|, \qquad (\|A^{-1}\|)^{-1} = \min_{1 \le i \le m} \sum_{j=1}^n |a_{ij}|.$$
- **Mathematical issue**: While the first expression is the induced matrix $\ell_\infty$ norm $\|A\|_\infty$, the quantity $(\|A^{-1}\|_\infty)^{-1}$ for an invertible square matrix $A$ equals the lower-bound functional $\inf_{\|x\|_\infty = 1} \|A x\|_\infty$, not the minimum row $\ell_1$ sum $\min_i \sum_j |a_{ij}|$ (which in fact bounds $\|A\|_\infty$ from below, not $(\|A^{-1}\|_\infty)^{-1}$).
- **Counterexample (`MinimalLinkDesign.lean`, `erratum2_invNorm_formula_counterexample`)**: For the invertible matrix $A = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$, both row $\ell_1$ sums equal $2$, so $\min_i \sum_j |a_{ij}| = 2$. Meanwhile, $A^{-1} = \frac{1}{2} \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$ has $\|A^{-1}\|_\infty = 1$, hence $(\|A^{-1}\|_\infty)^{-1} = 1 \ne 2$.
- **Repair (`PaperLib/LinearAlgebra/Matrix/BlockGershgorin.lean`, `Matrix.blockLowerBound`, `Matrix.blockLowerBound_eq_inv_blockLinftyNorm_of_isUnit`)**: Replace $\min_i \sum_j |a_{ij}|$ with the induced $\ell_\infty$ lower bound $\operatorname{blockLowerBound}(X) = \inf \{\|X x\|_\infty : \|x\|_\infty = 1\}$, which satisfies $\operatorname{blockLowerBound}(X) = (\|X^{-1}\|_\infty)^{-1}$ whenever $X$ is invertible.

---

### Note 3: Single-Return Control Sign & Return-Link Block-Gershgorin Discs in Theorem 3 (Section 3, Eqs. (20) & (22), `ccdc.tex:241, 276`)

- **Compiled statement**: In Section 3, Equation (20) (`ccdc.tex:241`) writes $u_N = K_N w_{N, n_l}(y_{n_1} + \dots + y_{n_l})$, and when the DST root $N$ receives information from a single neighbor $n_l$ along the DST path $(N, n_1), (n_1, n_2), \dots, (n_{l-1}, n_l)$, Theorem 3 (`ccdc.tex:276`, Equation (22)) writes for the $p - 1$ root-child nodes ($k_i = N$) the Gershgorin region
  $$\left(\left\|(A - w_{i N} B K_i - \lambda I_n)^{-1}\right\|\right)^{-1} \leqq \sum_{m=1}^l \|-w_{N, n_m} B K_N\|$$
  and claims that if these circles and the non-root-child circles (23) lie in the open left half-plane, then the multi-agent system achieves asymptotic consensus.
- **Mathematical issue**: Four issues occur in Equations (20) and (22):
  1. By Equation (2) and Equation (19), $w_{N, n_l}(x_{n_l} - x_N) = -w_{N, n_l}(y_{n_1} + \dots + y_{n_l})$, so Equation (4) gives $u_N = -K_N w_{N, n_l}(y_{n_1} + \dots + y_{n_l})$ (with the minus sign that appears in Eq. (21) and Example 2; proven in `distributedControl_singleReturn`).
  2. In $u_N$, every term $y_{n_m}$ is multiplied by the return-link weight $w_{N, n_l}$, whereas Equation (22) prints $w_{N, n_m}$ (which vanishes when $(n_m, N)$ is not an edge for $m < l$).
  3. In the closed-loop block matrix (21), the $m = 1$ contribution $-w_{N, n_l} B K_N$ for the root child $i = n_1$ lies on the **diagonal** $(n_1, n_1)$ block $A - w_{n_1, N} B K_{n_1} - w_{N, n_l} B K_N$ (as the paper itself writes in Example 2, `ccdc.tex:373, 380`), not in the off-diagonal sum; for $i = n_1$, the off-diagonal row sum has $l - 1$ terms, whereas for the other $p - 2$ root children $i \ne n_1$, the diagonal block is $A - w_{i, N} B K_i$ and the off-diagonal row sum has $l$ terms (as in Example 2, `ccdc.tex:379`).
  4. Using non-strict $\le$ rather than strict $<$ allows eigenvalues on the imaginary axis ($\operatorname{Re} \lambda = 0$).
- **Counterexample (`MinimalLinkDesign.lean`, `erratum3_literalTheorem3_counterexample`)**: Take $N = 3$ agents (`V = Fin 3`, root `r = 2`), scalar state and input ($n = m = 1$), $A = [0]$, $B = [1]$, DST edges $2 \to 1$ and $1 \to 0$ ($l = 2$, $n_1 = 1$, $n_2 = n_l = 0$) with return edge $0 \to 2$ and weights $w_{1,2} = w_{0,1} = w_{2,0} = 1$ ($w_{2,1} = 0$), and gains $K_0 = [6], K_1 = [5], K_2 = [-3]$. The literal Equation (22) sum $\|-w_{2,1} B K_2\| + \|-w_{2,0} B K_2\| = 0 + 3 = 3 < 5$ and Equation (23) radius $5 < 6$ give discs strictly inside $\{\lambda \in \mathbb{C} : \operatorname{Re} \lambda < 0\}$, yet the closed-loop fundamental edge matrix is $\begin{pmatrix} -6 & 5 \\ 3 & -2 \end{pmatrix}$, whose determinant is $(-6)(-2) - 15 = -3 < 0$, so it has a positive real eigenvalue and asymptotic consensus fails.
- **Repair (`MinimalLinkDesign.lean`, `singleReturnBlockMatrix`, `theorem3_isAsymptoticConsensus_singleReturn`, `theorem3_isAsymptoticConsensus_singleReturn_of_eq22_eq23`)**: Form the exact closed-loop block matrix `singleReturnBlockMatrix` (with diagonal block $A - w_{n_1, r} B K_{n_1} - w_{r, n_l} B K_r$ and $l - 1$ off-diagonal blocks $-w_{r, n_l} B K_r$ at $i = n_1$, and diagonal block $A - w_{i, r} B K_i$ with $l$ off-diagonal blocks $-w_{r, n_l} B K_r$ at root children $i \ne n_1$) and require strict Feingold–Varga block-Gershgorin dominance for every $\lambda \in \mathbb{C}$ with $\operatorname{Re} \lambda \ge 0$ (or the explicit two-case Eq. (22)–(23) sufficient condition `theorem3_isAsymptoticConsensus_singleReturn_of_eq22_eq23` with $w_{r, n_l}$ on all $l$ terms).

## Source & Attribution

- **Title**: *Decentralized design of consensus protocols with minimal communication links based on directed spanning tree*
- **Author(s)**: Yangzhou Chen, Lanhao Zhao
- **Copyright**: Copyright © 2026 Yangzhou Chen, Lanhao Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.16182 (`arXiv:2603.16182`, version `v1`, 2026-03-17); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, lemmas, theorems, and numerical examples in Sections 2–4 of Chen and Zhao (`arXiv:2603.16182`, `v1`, compiled source `ccdc.tex`), proven under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

1. **Directed Spanning Tree (DST) Edge Reduction (Section 2, Eqs. (1)–(16), Lemma 1)**: models continuous-time linear multi-agent systems $\dot{x}_i = A x_i + B u_i$ over weighted directed communication topologies, proves that every edge state $x_{ji} = x_j - x_i$ is a $\{-1, 0, 1\}$-linear combination of the $N - 1$ fundamental DST edge states $y_i = x_{k_i} - x_i$ (`edgeState_eq_sum_fundamentalEdgeState`), derives the decentralized output-feedback closed-loop matrix $A^* + B^* K_{\mathrm{D}} C^*$, and establishes the equivalence between asymptotic state consensus and Hurwitz stability of $A^* + B^* K_{\mathrm{D}} C^*$ (`isAsymptoticConsensus_iff_isHurwitzStable_closedLoopEdgeMatrix`).
2. **Decentralized Fixed Modes & Bipartite Rank Criterion (Section 2, Def. 1, Lemma 2, Theorem 1)**: formalizes decentralized fixed modes via the standard Wang–Davison intersection $\bigcap_{K \in \mathbf{K}_{\mathrm{D}}} \sigma(A^* + B^* K C^*)$, proves the full equivalence that asymptotic consensus is achievable if and only if no eigenvalue in the closed right half-plane ($\operatorname{Re} \lambda \ge 0$) is a decentralized fixed mode (`lemma2_exists_isAsymptoticConsensus_iff`), proves the full Anderson–Clements bipartite rank equivalence $(N - 1) n \le \operatorname{rank} M_{\alpha, \beta}(\lambda_0)$ for all $\lambda_0 \in \sigma(A)$ with $\operatorname{Re} \lambda_0 \ge 0$ (`theorem1_exists_isAsymptoticConsensus_iff_bipartiteRank`), verifies non-vacuity (`lemma2_theorem1_nonvacuous_witness`), and constructs a counterexample showing that the literal union printed in Definition 1 fails Lemma 2 (`erratum_literalUnionDef1_counterexample`).
3. **Minimal-Link Decentralized Protocol Design (Section 3, Eqs. (17)–(23), Theorems 2 & 3)**: proves asymptotic consensus when the DST root has no incoming links and each non-root agent uses only its unique DST parent link (`theorem2_isAsymptoticConsensus_dstOnly`), formalizes the single-return-link control law (`distributedControl_singleReturn`) and proves the repaired Feingold–Varga block-Gershgorin consensus criteria when the DST root uses a single incoming neighbor link (`theorem3_isAsymptoticConsensus_singleReturn` and `theorem3_isAsymptoticConsensus_singleReturn_of_eq22_eq23`, with non-vacuity witness `theorem3_singleReturn_witness`), and constructs counterexamples to the uninverted row-sum formula and unadjusted return-link disc bound (`erratum2_invNorm_formula_counterexample` and `erratum3_literalTheorem3_counterexample`).
4. **Numerical Examples (Section 4, Examples 1 & 2)**: verifies asymptotic consensus for the $N = 4$ and $N = 6$ second-order oscillator networks (`example1_isAsymptoticConsensus`, `example2_isAsymptoticConsensus`, and `example2_zeroRoot_isAsymptoticConsensus`). Numerical trajectory plots (Figures 2–3 and 5–8) and topology diagrams (Figures 1 and 4, omitted from the source archive) are represented via the explicit state-space matrices, adjacency weights, and gain vectors given in Section 4.

## Module Map

| Module | Paper Reference | Main Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2603_16182.lean` | Root export | Re-exports `Defs`, `FixedModes`, `MinimalLinkDesign`, and `Examples` |
| `Papers/arxiv_2603_16182/Defs.lean` | Section 2, Eqs. (1)–(16), Lemma 1 | `IsMasTrajectory`, `IsDirectedSpanningTree`, `edgeState_eq_sum_fundamentalEdgeState`, `closedLoopEdgeMatrix`, `isAsymptoticConsensus_iff_isHurwitzStable_closedLoopEdgeMatrix` |
| `Papers/arxiv_2603_16182/FixedModes.lean` | Section 2, Def. 1, Lemma 2, Theorem 1 | `isDecentralizedFixedMode`, `lemma2_exists_isAsymptoticConsensus_iff`, `theorem1_exists_isAsymptoticConsensus_iff_bipartiteRank`, `lemma2_theorem1_nonvacuous_witness`, `erratum_literalUnionDef1_counterexample` |
| `Papers/arxiv_2603_16182/MinimalLinkDesign.lean` | Section 3, Eqs. (17)–(23), Theorems 2–3 | `dstOnlyWeights`, `theorem2_isAsymptoticConsensus_dstOnly`, `singleReturnWeights`, `distributedControl_singleReturn`, `singleReturnBlockMatrix`, `theorem3_isAsymptoticConsensus_singleReturn`, `theorem3_isAsymptoticConsensus_singleReturn_of_eq22_eq23`, `theorem3_singleReturn_witness`, `erratum2_invNorm_formula_counterexample`, `erratum3_literalTheorem3_counterexample` |
| `Papers/arxiv_2603_16182/Examples.lean` | Section 4, Examples 1–2 | `example1_isAsymptoticConsensus`, `example2_isAsymptoticConsensus`, `example2_zeroRoot_isAsymptoticConsensus` |
| `PaperLib/Analysis/Matrix/BlockTriangularHurwitz.lean` | Section 3, Theorem 2 prerequisite | Characteristic polynomial and Hurwitz stability equivalence for block-triangular matrices |
| `PaperLib/LinearAlgebra/Matrix/BlockGershgorin.lean` | Section 3, Theorem 3 prerequisite | Induced $\ell_\infty$ matrix norm, lower-bound functional, and Feingold–Varga block Gershgorin theorem |

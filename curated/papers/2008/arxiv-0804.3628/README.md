# Consensus Problems in Networks of Agents under Nonlinear Protocols with Directed Interaction Topology

Formalization in Lean 4 of Xiwei Liu and Tianping Chen's preprint (`arXiv:0804.3628v1`, 2008-04-22) on continuous-time multi-agent consensus under nonlinear interaction protocols on strongly connected directed graphs.

## Source & Attribution

- **Title**: *Consensus Problems in Networks of Agents under Nonlinear Protocols with Directed Interaction Topology*
- **Authors**: Xiwei Liu and Tianping Chen (Lab. of Nonlinear Mathematics Science, Institute of Mathematics, Fudan University, Shanghai 200433, P.R. China)
- **Copyright**: Copyright © 2008 Xiwei Liu and Tianping Chen (no verbatim copyright notice is included in the source `.tex`; copyright is retained by the authors under the Creative Commons license below).
- **Source**: [https://arxiv.org/abs/0804.3628](https://arxiv.org/abs/0804.3628) (`arXiv:0804.3628v1`, `math.DS`, `math.OC`, submitted `2008-04-22`).
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`), [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/), legal code [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind; see Sections 5 and 6 of the CC BY 3.0 legal code at [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-0804.3628.lean` and `Papers/arxiv-0804.3628/*.lean`), together with `README.md`, is an AI-generated formalization adapted from the source preprint, translating its definitions, lemmas, propositions, theorems, remarks, and numerical examples into Lean 4 (with formalization refinements recorded in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Formalization notes for Xiwei Liu and Tianping Chen, *"Consensus Problems in Networks of Agents under Nonlinear Protocols with Directed Interaction Topology"* (`arXiv:0804.3628v1`, submitted `2008-04-22`; compiled source `chent.tex` prior to `\end{document}`). All paper declarations reside in `namespace Papers.arxiv_0804_3628`.

---

### 1. Omitted continuity hypothesis for classical trajectory existence in Theorem 1 and Remark 3

- **Source location**: Section III.A and Section III.C, Theorem 1 and Remark 3 (`chent.tex`, lines 212–213, 254–261, and 333–345; `arXiv:0804.3628v1`).
- **Note**: Section III.A assumes only that `h : ℝ → ℝ` is strictly increasing with `h(0) = 0`, without stating continuity of `h`. Theorem 1 and Remark 3 conclude that consensus (respectively exponential consensus) is realized globally for all initial states under the continuous-time ODE protocol `(5)` ($\dot{x}_i(t) = -\sum_{j=1}^n l_{ij} h(x_j(t))$; equivalent to `(4)`).
- **Mathematical explanation**:
  - Convergence of *any existing* classical forward solution on $[0, \infty)$ is true without continuity of `h` or $h(0) = 0$: our theorems `reachesConsensus_of_strictMono` and `reachesConsensusExp_of_chord_lb` prove this unconditionally via absolute continuity of the integral Lyapunov potential along Lipschitz trajectories and an almost-everywhere chain rule.
  - However, global existence of a classical solution $x : [0, \infty) \to \mathbb{R}^n$ (`HasDerivWithinAt`) can fail when `h` has a jump discontinuity: from initial data on opposite sides of the jump, the vector field drives an agent monotonically toward the discontinuity threshold where classical differentiability fails.
- **Lean counterexample**: `not_exists_globalSolution_discontinuous_finTwo` in `Papers/arxiv-0804.3628/NonlinearConsensus.lean` instantiates the statement on genuine carriers satisfying all standing assumptions of the paper:
  - $A = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ (`A.IsNonnegWeightMatrix`, zero diagonal `∀ i, A i i = 0`, `A.IsStronglyConnected`);
  - $h(s) = s$ for $s < 1$ and $s + 1$ for $s \ge 1$ (`StrictMono h`, $h(0) = 0$, and global chord lower bound $(h(w_1) - h(w_2)) / (w_1 - w_2) \ge 1$);
  - initial state $x_0 = (2, 0)^T$;
  and proves that no forward solution $x$ on $[0, \infty)$ solving `HasDerivWithinAt x (-(A.outLaplacian *ᵥ (h ∘ x t))) (Set.Ici 0) t` exists.
- **Sharp amended statements**:
  - Unconditional trajectory convergence without continuity: `reachesConsensus_of_strictMono` and `reachesConsensusExp_of_chord_lb` (`Papers/arxiv-0804.3628/NonlinearConsensus.lean`).
  - Global classical Peano existence and convergence under `Continuous h`: `exists_globalSolution_and_reachesConsensus` and `exists_globalSolution_and_reachesConsensusExp` (`Papers/arxiv-0804.3628/NonlinearConsensus.lean`).

---

### 2. Intermediate matrix-entry notation in display `(6)`

- **Source location**: Section III.C, display `(6)` (`chent.tex`, line 268; `arXiv:0804.3628v1`).
- **Note**: In the calculation of $\dot{x}_\xi(t) = 0$ preceding Proposition 1, line 268 writes
  $$-\sum_{i=1}^n \xi_i \sum_{j=1}^n l_{ij} h(x_j(t)) = -\sum_{j=1}^n h(x_j(t)) \sum_{i=1}^n \xi_i a_{ij} = 0,$$
  substituting the adjacency entries $a_{ij}$ in place of the Laplacian entries $l_{ij}$ in the inner sum. Since $\xi_i > 0$ and $a_{ij} \ge 0$, $\sum_{i=1}^n \xi_i a_{ij} = 0$ holds only when column $j$ of $\mathcal{A}$ is identically zero (impossible for a strongly connected graph with $n \ge 2$).
- **Lean witness**: `stationaryWeights_vecMul_adj_ne_zero_sectionFour` in `Papers/arxiv-0804.3628/NonlinearConsensus.lean` evaluates the 3-agent strongly connected loopless digraph of Section IV (`exampleAdjMatrix`), verifying `(stationaryWeights A ᵥ* A.outLaplacian) 0 = 0` while `(stationaryWeights A ᵥ* A) 0 = 1 / 2 ≠ 0`.
- **Sharp amended statement**: Proposition 1 itself (`weightedDecision_invariant` in `Papers/arxiv-0804.3628/NonlinearConsensus.lean`) holds as stated by reversing the order of summation with $l_{ij}$ directly and applying $\sum_{i=1}^n \xi_i l_{ij} = 0$ (`stationaryWeights_vecMul_outLaplacian` from Lemma 3).

---

### 3. Neighbor-restricted inner sum in display `(9)`

- **Source location**: Section III.C, display `(9)` (`chent.tex`, lines 299–301; `arXiv:0804.3628v1`).
- **Note**: In differentiating $V(x(t))$, lines 299–301 write
  $$-\sum_{i=1}^n \xi_i h(x_i(t)) \sum_{j \in \mathcal{N}_i} l_{ij} h(x_j(t)) = -H(x(t))^T \Xi L H(x(t)).$$
  Because Definition 1 excludes self-loops ($i \notin \mathcal{N}_i$), restricting the inner summation to $j \in \mathcal{N}_i$ while keeping the Laplacian coefficients $l_{ij}$ omits the diagonal term $l_{ii} h(x_i(t))$ (since $l_{ii} = \sum_{k \ne i} a_{ik} > 0$ for $n \ge 2$).
- **Lean witness**: `neighborSum_dissipation_ne_quadForm_sectionFour` in `Papers/arxiv-0804.3628/NonlinearConsensus.lean` evaluates the 3-agent strongly connected loopless digraph `A` of Section IV at the consensus state $x = (1, 1, 1)^T$ with $h = \mathrm{id}$, proving
  $$-\sum_{i=1}^3 \xi_i x_i \sum_{j \in \mathcal{N}_i} l_{ij} x_j = \frac{5}{4} \neq 0 = -(x^T B x).$$
- **Sharp amended statement**: Replacing $\sum_{j \in \mathcal{N}_i} l_{ij} h(x_j(t))$ with the full sum $\sum_{j=1}^n l_{ij} h(x_j(t))$ (matching ODE `(5)`) yields the exact identity proved in `sum_stationaryWeights_mul_sub_protocol_eq_neg_quadForm` (`Papers/arxiv-0804.3628/NonlinearConsensus.lean`).

## Mathematical Scope

- **Source coverage**: Formalizes every mathematical definition, lemma, proposition, theorem, remark, and numerical example in Sections II, III, and IV of `chent.tex` strictly up to `\end{document}` (Sections I and V are narrative introduction and conclusion).
- **Sharp hypotheses & scope notes**:
  - Proposition 1 (`weightedDecision_invariant`), Theorem 1's trajectory convergence (`reachesConsensus_of_strictMono`), and Remark 3's exponential convergence (`reachesConsensusExp_of_chord_lb`) hold unconditionally for any classical forward solution on $[0, \infty)$ without requiring $h(0) = 0$ or continuity of $h$.
  - Global classical ODE trajectory existence in Theorem 1 (`exists_globalSolution_and_reachesConsensus`) and Remark 3 (`exists_globalSolution_and_reachesConsensusExp`) assumes `Continuous h` via Cauchy–Peano continuation; `not_exists_globalSolution_discontinuous_finTwo` shows that classical global existence can fail for discontinuous strictly increasing protocols even with $h(0) = 0$ and secant slope $\ge 1$ (`## Formalization Notes`).
  - In Section IV, the numerical simulations plotted in Figures 1 and 2 are formalized mathematically via exact global solution existence, uniqueness (where smooth or linear), exponential convergence to `9 / 4` and `13 / 10`, negative slopes and a non-consensus equilibrium trajectory in Example 1 (Case 2), piecewise differentiability off $\{-1, 0, 1\}$ with global strict chord bound $> 1 / 2$ for $h^\star$, and strict Lyapunov dissipation dominance over $x / 2$ at every non-consensus state.

## Module & Section Map

| Source section (`chent.tex`) | Module | Key declarations in `Papers.arxiv_0804_3628` |
|:--- |:--- |:--- |
| Section II (Defs. 1–3, Lemma 1, Eqs. (1)–(3)) | `Papers/arxiv-0804.3628/GraphLaplacian.lean` | `neighborFinset`, `outLaplacian_apply_eq_ite`, `isStronglyConnected_iff_exists_simpleDirectedPath`, `isStronglyConnected_iff_no_cut_outLaplacian`, `agreementSet`, `ReachesConsensus`, `ReachesConsensusExp`, `dotProduct_mulVec_eq_neg_sum_lt_of_isSymm_of_rowSum_zero` |
| Section III.C (Potential machinery, Eq. (8)) | `Papers/arxiv-0804.3628/LyapunovPotential.lean` | `scalarPotential`, `weightedPotential`, `isCompact_sublevel_weightedPotential`, `hasFDerivAt_weightedPotential`, `absolutelyContinuousOnInterval_weightedPotential_comp`, `ae_deriv_weightedPotential_comp` |
| Sections III.A–B (Protocol rewrite Eqs. (4)–(5), Lemma 2, Remark 1, Lemma 3) | `Papers/arxiv-0804.3628/SpectralTheory.lean` | `protocolRHS_eq_neg_outLaplacian_mulVec`, `HasDirectedSpanningTree`, `rank_outLaplacian_eq_card_sub_one`, `rootMultiplicity_zero_charpoly_outLaplacian`, `re_pos_of_aeval_charpoly_outLaplacian_eq_zero`, `exists_pos_vecMul_outLaplacian_eq_zero`, `stationaryWeights` |
| Section III.C (Prop. 1, Theorem 1, Remarks 2–3, Eqs. (6)–(12), note witnesses) | `Papers/arxiv-0804.3628/NonlinearConsensus.lean` | `weightedDecision`, `weightedDecision_invariant`, `symmWeightedLaplacian`, `exists_pos_spectralGap_symmWeightedLaplacian`, `reachesConsensus_of_strictMono`, `exists_globalSolution_and_reachesConsensus`, `linear_consensus_unique_exp`, `reachesConsensusExp_of_chord_lb`, `exists_globalSolution_and_reachesConsensusExp`, `not_exists_globalSolution_discontinuous_finTwo`, `stationaryWeights_vecMul_adj_ne_zero_sectionFour`, `neighborSum_dissipation_ne_quadForm_sectionFour` |
| Section IV (3-agent digraph Eq. (13), Examples 1–2, Eqs. (14)–(15)) | `Papers/arxiv-0804.3628/Examples.lean` | `exampleAdjMatrix`, `exampleLaplacian`, `exampleOneProtocol`, `exampleOne_alphaTwo_consensus`, `exampleOne_alphaHalf_nonConsensus_trajectory`, `exampleTwoNonlinear`, `exampleTwoNonlinear_consensus`, `exampleTwoLinear_consensus`, `exampleTwo_dissipation_strict_lt` |
| Umbrella export | `Papers/arxiv-0804.3628.lean` | Re-exports all five modules above |
| Formalization notes | `## Formalization Notes` | Clarified hypotheses, notation notes, and Lean witnesses |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_0804_3628'
```

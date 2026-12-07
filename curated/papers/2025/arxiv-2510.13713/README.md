# Don't Be Greedy, Just Relax! Pruning LLMs via Frank-Wolfe

Lean 4 formalization of the mathematical formulations, algorithms, and approximation guarantees in
Christophe Roux, Max Zimmer, Alexandre d'Aspremont, and Sebastian Pokutta,
*Don't Be Greedy, Just Relax! Pruning LLMs via Frank-Wolfe* (`arXiv:2510.13713v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Don't Be Greedy, Just Relax! Pruning LLMs via Frank-Wolfe*
- **Author(s)**: Christophe Roux, Max Zimmer, Alexandre d'Aspremont, Sebastian Pokutta
- **Copyright**: Copyright © 2025 Christophe Roux, Max Zimmer, Alexandre d'Aspremont, Sebastian Pokutta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.13713 (`arXiv:2510.13713v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

This formalization covers all theoretical definitions, algorithmic constructions, and mathematical
claims in `arXiv:2510.13713v1` (Sections 1, 2, 4, and Appendices B, D, E), while empirical
perplexity/accuracy benchmarks on pretrained language models (Section 3 and Appendix C) are
experimental evaluations outside the scope of formal proof:

1. **Top-$k$ Selection & Capped-Simplex LMO (`Papers/arxiv_2510_13713/TopK.lean`)**:
   Deterministic descending index ranking (`signedRank`), top-$k$ coordinate sets (`topKSet`),
   binary thresholding indicators (`topKIndicator`), convexity of the capped simplex
   $\{x \in [0, 1]^\iota : \sum_i x_i \le k\}$, and exact optimality of the sparse Linear
   Minimization Oracle (`lmoVec_inner_le`).
2. **Mask Polytopes & Sparse LMOs (`Papers/arxiv_2510_13713/Polytope.lean`)**:
   Unstructured relaxation polytope $\mathcal{C}_k$, convex hull and extreme-point
   characterizations (`convexHull_binaryMaskSet_eq_unstructuredMaskPolytope`,
   `extremePoints_unstructuredMaskPolytope`), Frobenius diameter bound $\|M_1 - M_2\|_F^2 \le 2k$,
   concrete 3D polytope vertex checks for $k \in \{1, 2\}$, matrix LMO optimality
   (`matrixLMO_inner_le`), and semi-structured $n:m$ block-sparsity polytope convexity and
   separable block-wise LMO optimality (`convex_semiStructuredMaskPolytope`,
   `semiStructuredLMO_inner_le`).
3. **Layerwise Pruning Objective, Gradient & Greedy Baselines (`Papers/arxiv_2510_13713/Objective.lean`)**:
   Squared Frobenius reconstruction loss $\|W X - (M \odot W) X\|_F^2$ (`pruningLoss`), row-wise
   decomposition (`pruningLoss_eq_sum_rowPruningLoss`), row-wise positive semidefinite Hessian
   $Q = \operatorname{Diag}(w)(XX^\top)\operatorname{Diag}(w)$ (`rowHessian`), quadratic form
   identity (`rowPruningLoss_eq_quadForm`), matrix trace formula via entrywise complement masks
   (`pruningLoss_eq_trace`), exact gradient using precomputed buffers $G = XX^\top$ and
   $H = WG$ (`pruningLossGrad`), quadratic Taylor expansions, and single-weight greedy optimality
   characterizations for SparseGPT (`sparseGPTGreedyVec_error`,
   `sparseGPT_single_weight_optimal`, `sparseGPT_single_weight_optimal_X`), Wanda
   (`wanda_single_weight_eq`), and RIA (`ria_eq_wanda_rescaled`).
4. **SparseFW Algorithms (`Papers/arxiv_2510_13713/Algorithm.lean`)**:
   Algorithm 1 (`sparseFW`) iterate feasibility, binary thresholding, and connection to
   Frank–Wolfe sequences (`rowSparseFWIterates_isFrankWolfeSeqOn`), together with Algorithm 2
   (`sparseFWFixed`) fixed-coordinate disjointness (`sparseFWFixedIterates_disjoint`) and binary
   feasibility (`sparseFWFixed_mem_binaryMaskSet`).
5. **Spectral Bounds, Rounding Guarantee & Frank–Wolfe Convergence (`Papers/arxiv_2510_13713/Guarantees.lean`)**:
   Top eigenvalue $\lambda_{\max}(Q)$ of real symmetric matrices (`maxEigenvalue`, linked to
   `Matrix.IsHermitian.maxEigenvalue`), spectral quadratic and bilinear bounds
   (`dotProduct_mulVec_le_maxEigenvalue`, `abs_dotProduct_mulVec_le_maxEigenvalue`), formal top-$k$
   rounding suboptimality bounds (`rounding_suboptimality_le`,
   `rounding_suboptimality_of_relaxed_opt`, `rounding_suboptimality_high_sparsity_le`, and the
   hypothesis-minimal loose bound `rounding_diff_loose_le`), Jaggi curvature $4k\lambda_{\max}(Q)$
   on the capped simplex, $O(1/T)$ Frank–Wolfe optimization rate
   (`rowPruningLoss_frankWolfe_sub_le`), and row-wise end-to-end suboptimality guarantees
   (`sparseFW_end_to_end_suboptimality_le` and `rowSparseFWIterates_end_to_end_suboptimality_le`).
6. **Full-Matrix Guarantees & Witnesses (`Papers/arxiv_2510_13713/MatrixGuarantees.lean`)**:
   Block-diagonal full-matrix Hessian (`fullHessian`), full-matrix Frank–Wolfe optimization rate
   (`pruningLoss_frankWolfe_sub_le`, `pruningLoss_frankWolfe_sub_le_div_T`), full-matrix top-$k$
   rounding and Algorithm 1 (`sparseFW`) end-to-end suboptimality bounds
   (`matrix_rounding_suboptimality_le`, `full_sparseFW_end_to_end_suboptimality_le`), a concrete
   counterexample to the unit-constant optimization-error display
   (`optimization_error_unit_const_counterexample`), and unconditional non-degenerate
   joint-hypothesis witnesses (`sparseFW_guarantees_nondegenerate_witness`).

## Formalization Notes

- **Optimization-error constant factor in Section 4 (`main.tex:718`, `arXiv:2510.13713v1`)**:
  Section 4 writes the Frank–Wolfe optimization-error bound for the continuous iterate $M_T$ as
  $\mathcal{L}(M_T) - \mathcal{L}(\hat{M}) \le k \lambda_{\max}(Q) / T$ (and carries $k / T$ into
  the informal statement of Lemma 1 at `main.tex:710`). As written with constant $1$, that
  optimization-error inequality does not hold in general under the standing assumptions:
  `Papers.arxiv_2510_13713.optimization_error_unit_const_counterexample` exhibits a concrete
  $1 \times 3$ instance ($W = [-3, 3, -2]$, $X = [1, 1, 1]^\top$, $k = 1$, $T = 1$, binary
  warm-start $M_0 = [1, 0, 0] \in \mathcal{C}_1$, global minimizer $\hat{M} = [2/3, 0, 0]$ with
  $\mathcal{L}(\hat{M}) = 0$) where $\lambda_{\max}(Q) \le 22$ while
  $\mathcal{L}(M_1) - \mathcal{L}(\hat{M}) = 25 > 22 = k \lambda_{\max}(Q) / T$. Because the
  quadratic objective has gradient Lipschitz constant $L = 2\lambda_{\max}(Q)$ and $\mathcal{C}_k$
  has squared $\ell_2$-diameter $D^2 \le 2k$, Jaggi's curvature constant is
  $C_f = L D^2 = 4k\lambda_{\max}(Q)$, giving the valid bound
  $\mathcal{L}(M_T) - \mathcal{L}(\hat{M}) \le 8k\lambda_{\max}(Q)/(T+2) \le 8k\lambda_{\max}(Q)/T$.
  The formalization proves this sharpened rate in
  `Papers.arxiv_2510_13713.rowPruningLoss_frankWolfe_sub_le`,
  `Papers.arxiv_2510_13713.pruningLoss_frankWolfe_sub_le`, and
  `Papers.arxiv_2510_13713.pruningLoss_frankWolfe_sub_le_div_T`, and combines it with the
  rounding bound to prove the full end-to-end guarantee
  `Papers.arxiv_2510_13713.full_sparseFW_end_to_end_suboptimality_le` with constant $8k/T$
  (and without extra cardinality or exact-sum hypotheses on $M_T$).

## Module Map

- `Papers/arxiv_2510_13713.lean`: Umbrella module re-exporting all formalization components.
- `Papers/arxiv_2510_13713/TopK.lean`: Signed top-$k$ ranking, binary indicators, capped simplex,
  and exact LMO optimality.
- `Papers/arxiv_2510_13713/Polytope.lean`: Unstructured and $n:m$ semi-structured mask polytopes,
  convex-hull and extreme-point theorems, diameter bound, 3D vertex checks, and exact matrix and
  block-wise LMOs.
- `Papers/arxiv_2510_13713/Objective.lean`: Layerwise/row-wise pruning objectives, quadratic form,
  trace and gradient identities, and SparseGPT/Wanda/RIA baseline characterizations.
- `Papers/arxiv_2510_13713/Algorithm.lean`: Algorithms 1 and 2 (`sparseFW`, `sparseFWFixed`),
  iterate feasibility, fixed-coordinate disjointness, and Frank–Wolfe trajectory certification.
- `Papers/arxiv_2510_13713/Guarantees.lean`: Spectral eigenvalue bounds, row-wise rounding
  suboptimality theorems, and Frank–Wolfe convergence guarantees.
- `Papers/arxiv_2510_13713/MatrixGuarantees.lean`: Full-matrix block-diagonal Hessian, matrix
  rounding and Algorithm 1 (`sparseFW`) end-to-end suboptimality bounds, unit-constant
  optimization-error counterexample, and non-degenerate witnesses.

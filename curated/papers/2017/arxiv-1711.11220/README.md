# RANSAC Algorithms for Subspace Recovery and Subspace Clustering (`arXiv:1711.11220v5`)

## Formalization Notes

Compiled source: Ery Arias-Castro and Jue Wang, *RANSAC Algorithms for Subspace Recovery and
Subspace Clustering*, `arXiv:1711.11220v5` (`paper-v5.tex`).

1. **Section 2.1, Proposition 1 proof (`paper-v5.tex:183`)**:
   - **Compiled statement**: *"(The reader is invited to verify that this still holds true as long
     as $d = o(m^2)$.)"*
   - **Note**: The intended growing-$d$ asymptotic regime for
     $1/\theta_1 = \binom{n}{d+1}/\binom{m}{d+1} \sim (n/m)^{d+1}$ is $d = o(m^{1/2})$, i.e.,
     $(d + 1)^2 / m \to 0$ (since $d + 1 \le m$ is needed for $\binom{m}{d+1} > 0$, and the
     correction factor $\prod_{i=0}^{d} \frac{1 - i/n}{1 - i/m}$ approaches $1$ when $d^2/m \to 0$).
   - **Formalization**: [`tendsto_inv_ransacRecoveryProb_div_pow_of_sq_div_tendsto`](Papers/arxiv_1711_11220/RansacRecovery.lean)
     proves the asymptotic equivalence under $d_k + 1 \le m_k \le n_k$ and
     $(d_k + 1)^2 / m_k \to 0$, alongside the fixed-$d$ theorem
     [`tendsto_inv_ransacRecoveryProb_div_pow`](Papers/arxiv_1711_11220/RansacRecovery.lean).

2. **Section 2.1, Remark 2 (`paper-v5.tex:189`)**:
   - **Compiled statement**: *"For this variant, the worst-case time complexity is
     $\binom{n}{d+1} - \binom{n}{d+1} + 1$."*
   - **Note**: The subtracted binomial coefficient has $n$ instead of $m$, collapsing the
     literal expression $\binom{n}{d+1} - \binom{n}{d+1} + 1$ to $1$ identically whenever
     $n \ge d + 1$. Since there are $\binom{n}{d+1}$ total $(d+1)$-tuples and $\binom{m}{d+1}$
     of them consist solely of inliers from $L$, sampling without replacement can exhaust all
     $\binom{n}{d+1} - \binom{m}{d+1}$ non-inlier $(d+1)$-tuples before drawing the first
     linearly dependent $(d+1)$-tuple on draw $\binom{n}{d+1} - \binom{m}{d+1} + 1$.
   - **Counterexample**: [`withoutReplacement_worstCase_typo_counterexample`](Papers/arxiv_1711_11220/Errata.lean) exhibits
     a valid general-position instance in $\mathbb{R}^3$ with $n = 4$, $d = 1$, $m = 2$, where
     $\binom{4}{2} - \binom{4}{2} + 1 = 1$, $\binom{4}{2} - \binom{2}{2} + 1 = 6$, and the first
     $5$ draws in an injective sequence of $6$ distinct pairs are linearly independent.
   - **Formalization**: [`withoutReplacement_worstCase_draws`](Papers/arxiv_1711_11220/RansacRecovery.lean) and
     [`withoutReplacement_worstCase_sharp`](Papers/arxiv_1711_11220/RansacRecovery.lean) prove that
     $\binom{n}{d+1} - \binom{m}{d+1} + 1$ draws always suffice and are tight.

3. **Section 2.1, Remark 3 (`paper-v5.tex:192-194`)**:
   - **Compiled statement**: *"If the dimension $d$ is unknown, a possible strategy is to start
     with $d = 1$, run the algorithm for a maximum number of iterations, and if no pair of points
     is found to be aligned with the origin, move to $d = 2$, and continue in that fashion,
     increasing the dimension."*
   - **Note**: Starting the dimension sweep at $d' = 1$ requires $1 \le d$ as intended for
     nontrivial subspaces. If $d = 0$ and $m \ge 1$, the unique subspace point is $0 \in \mathbb{R}^p$,
     so any pair containing an inlier and an outlier is already linearly dependent at $d' = 1$
     while spanning a $1$-dimensional line containing the outlier rather than $L = \bot$; see
     [`unknownDim_zero_dim_degenerate_pair`](Papers/arxiv_1711_11220/Errata.lean) and the sweep guarantee
     [`unknownDim_sweep_guarantee`](Papers/arxiv_1711_11220/RansacRecovery.lean) under $1 \le d$.

4. **Section 2.2, Algorithm 2 and Proposition 2 (`paper-v5.tex:208, 218`)**:
   - **Compiled statement**: *"Return the subspace spanned by any subset of linearly dependent
     points in the tuple."*
   - **Note**: A linearly dependent $p$-tuple that contains $d + 1$ inliers together with an
     outlier is itself linearly dependent, but its span strictly contains $L$ because it includes
     the outlier. Extracting a *minimal* linearly dependent subset (circuit) ensures that every
     selected point belongs to $L$ and that the returned span equals $L$ exactly.
   - **Formalization**: [`IsMinimalDependentTuple`](Papers/arxiv_1711_11220/Defs.lean),
     [`exists_minimalDependentTuple_subset`](Papers/arxiv_1711_11220/HardtMoitraRecovery.lean),
     [`minimalDependentTuple_subset_inliers_and_card_and_span`](Papers/arxiv_1711_11220/HardtMoitraRecovery.lean), and
     [`hardtMoitraRecovery_exact`](Papers/arxiv_1711_11220/HardtMoitraRecovery.lean).

5. **Section 2.2, $1/(2p^2 n)$ bound and Corollary 1 (`paper-v5.tex:223, 227-229`)**:
   - **Compiled statement**: *"If, in addition to $n > p$, it holds that $m/n \ge d/p$, with
     $d/p \le \tau$ and $p/n \le \tau$, for some fixed $\tau < 1$, then $\theta_2$ is bounded from
     below by a positive quantity that depends only on $\tau$. Consequently, Algorithm 2 has
     expected number of iterations of order $O(1)$."* (And similarly line 223 states
     $1/(2p^2 n)$ when $m/n \ge d/p$.)
   - **Note**: The standing assumptions do not exclude $d = 0$ (and $m = 0$). When
     $d = 0$ and $m = 0$, every $p$-tuple is linearly independent under general position, so
     $\theta_2 = \mathbb{P}(U \ge 1) = 0$ for any $n > p \ge 2$. Choosing $p = 2$ and
     $n = \lceil 2/\tau \rceil + 3$ satisfies $n > p$, $m/n = 0 \ge 0 = d/p$, $d/p = 0 \le \tau$,
     and $p/n \le \tau$ for any $\tau \in (0, 1)$, yet $\theta_2 = 0 < 1/(2p^2 n)$ and no
     positive lower bound holds. In addition, the formal proof of Corollary 1 proves the uniform
     constant lower bound $c(\tau) > 0$ directly across all finite and asymptotic regimes via
     hypergeometric variance, Chebyshev's inequality, and adjacent-term ratios (covering bounded-$d$
     cases such as $(n, p, d, m) = (4, 2, 1, 2)$ where $\theta_2 = 1/6 < 1/2$, outside the
     $\sigma \to \infty$ normal-approximation regime sketched on `paper-v5.tex:238-246`).
   - **Counterexample**: [`hardtMoitra_corollary_zero_dim_counterexample`](Papers/arxiv_1711_11220/Errata.lean) constructs
     the $d = 0, m = 0$ family of valid general-position instances in $\mathbb{R}^2$ for arbitrary
     $\tau \in (0, 1)$ with $\theta_2 = 0$.
   - **Formalization**: Adding $1 \le d < p$ yields
     [`hardtMoitraRecoveryProb_ge_inv_two_mul_sq_mul`](Papers/arxiv_1711_11220/HardtMoitraRecovery.lean) and
     [`hardtMoitraRecoveryProb_const_lower_bound`](Papers/arxiv_1711_11220/HardtMoitraConstBound.lean).

6. **Section 3.2, Algorithm 4 and Hardt–Moitra subspace clustering (`paper-v5.tex:327, 344`)**:
   - **Compiled statements**: *"Based on the fact that Algorithm 2 has expected number of
     iterations bounded by $2p^2 n$, the resulting algorithm for subspace clustering has expected
     number of iterations bounded by $2 K p^2 n$."* (`paper-v5.tex:327`) And: *"to avoid a
     situation where a $p$-tuple contains $d_j + 1$ points from $L_j$ and $d_k + 1$ points from
     $L_k$ (with $j \ne k$), in which case, assuming $d_j + d_k < p$, these points are linearly
     dependent but do not span one of the subspaces."* (`paper-v5.tex:344`)
   - **Note**: Applying the single-subspace $2 p^2 n$ bound stage by stage requires the per-cluster
     density condition $d_k / p \le m_k / n$ together with $1 \le d_k < p$ (and nonempty active
     cluster sets at each stage), which are left implicit in Section 3.2. Likewise, fitting
     $d_j + 1$ points from $L_j$ and $d_k + 1$ points from $L_k$ (from disjoint inlier sets)
     inside a single $p$-tuple requires $(d_j + 1) + (d_k + 1) = d_j + d_k + 2 \le p$ rather than
     merely $d_j + d_k < p$, and ruling out $L_j \sqcup L_k = L_r$ for every cluster $r$ uses
     distinct subspaces $L_j \ne L_k$ of equal dimension $d$.
   - **Formalization**: [`hardtMoitraClustering_stage_prob_ge`](Papers/arxiv_1711_11220/SubspaceClustering.lean) and
     [`hardtMoitraClustering_expected_iterations_le`](Papers/arxiv_1711_11220/SubspaceClustering.lean) include the explicit
     per-cluster guards $1 \le d_k < p$ and $d_k / p \le m_k / n$;
     [`hardtMoitraClustering_nonminimal_span_eq_sup`](Papers/arxiv_1711_11220/SubspaceClustering.lean) and
     [`hardtMoitraClustering_nonminimal_span_ne`](Papers/arxiv_1711_11220/SubspaceClustering.lean) formalize the mixed-tuple
     span join under $d_j + d_k + 2 \le p$ (and $2 d + 2 \le p$, $L_j \ne L_k$ for equal
     dimensions).

7. **Section 3.3, Chen–Lerman Spectral Curvature Clustering (`paper-v5.tex:352-357`)**:
   - **Compiled statement**: *"In the noiseless setting, one could take $\mathcal{A}$ to return 1
     if the tuple is linearly dependent and 0 otherwise. In that case, $W_{ij}$ is simply the
     number of $d$-tuples among the $c$ that were drawn with whom both $x_i$ and $x_j$ are linearly
     dependent."*
   - **Note**: Under the noiseless affinity $\mathcal{A}$, avoiding trivial linear dependence from
     repeated indices requires that each sampled $d$-tuple consist of distinct data indices
     (`hinj`) and that $x_i$ (or at least one of $x_i, x_j$) not appear inside the sampled
     $d$-tuple (`hi_ns` / `hsep`); otherwise repeating an outlier $x_i$ inside the tuple makes
     $(x_i, x_{1,s}, \dots, x_{d,s})$ trivially linearly dependent with $\mathcal{A} = 1$. The
     block-diagonal vanishing theorem also assumes $1 \le d$ so each sampled $d$-tuple is nonempty.
   - **Formalization**: [`noiselessSccSimilarity_outlier_eq_zero`](Papers/arxiv_1711_11220/SubspaceClustering.lean),
     [`noiselessSccSimilarity_block_diagonal`](Papers/arxiv_1711_11220/SubspaceClustering.lean), and
     [`noiselessSccSimilarity_intra_cluster_eq_card`](Papers/arxiv_1711_11220/SubspaceClustering.lean).

## Source & Attribution

- **Title**: *RANSAC Algorithms for Subspace Recovery and Subspace Clustering*
- **Author(s)**: Ery Arias-Castro, Jue Wang
- **Copyright**: Copyright © 2017 Ery Arias-Castro, Jue Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1711.11220 (`arXiv:1711.11220v5`); arXiv math.ST (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This repository formalizes the mathematical assumptions, algorithm exactness properties,
combinatorial probabilities, iteration-count distributions, finite-sample polynomial and
constant-order bounds, and spectral affinity matrix properties in Arias-Castro and Wang
(`arXiv:1711.11220v5`, `paper-v5.tex`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized results**: Sections 1.1–1.3 (Assumption 1, Assumption 2, Remark 1 linear vs.
  affine correspondence), Section 2.1 (Algorithm 1, Proposition 1, fixed-$d$ and
  $(d + 1)^2 / m \to 0$ asymptotics, Remark 2 worst-case and negative hypergeometric bounds,
  Remark 3 dimension sweep), Section 2.2 (Algorithm 2, Proposition 2, $1/(2p^2 n)$ and $2p^2 n$
  polynomial complexity bounds, Corollary 1 constant-order lower bound), and Sections 3.1–3.3
  (Algorithm 3, Proposition 3 including stage probabilities $p_j \in [\theta_1, 1]$, convolution
  preservation of stochastic tail domination on $\mathbb{N}$, and full $K$-fold stochastic
  domination of $I_1 + \dots + I_K$ by the shifted negative binomial distribution $(K, \theta_1)$,
  Algorithm 4, minimal-cardinality dependent subset extraction, $2 K p^2 n$ iteration bound, and
  Chen–Lerman Spectral Curvature Clustering similarity matrix properties).
- **Empirical sections outside mathematical proof scope**: Numerical simulations reported in
  Sections 2.3 and 3.4 (Tables 1–2 and Figure 2) are empirical experiments rather than mathematical
  theorems.
- **Clarified hypotheses and discrepancies**: Explicit counterexamples and adjusted formulations
  are recorded in `## Formalization Notes` above.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_1711_11220/Defs.lean) | Sections 1.1–1.3, 2.1–2.2, 3.1–3.3 (Assumptions 1–2, Remark 1) | `IsSubspaceRecoverySetting`, `IsSubspaceClusteringSetting`, `affineOfLinear`, `IsTupleLinearlyDependent`, `IsMinimalDependentTuple`, `IsMinCardDependentSubset`, `tupleSpan`, `ransacRecoveryProb`, `hardtMoitraRecoveryProb`, `ransacClusteringStageProb`, `posGeometricMeasure`, `sccSimilarity`, `noiselessSccAffinity` |
| [`RansacRecovery.lean`](Papers/arxiv_1711_11220/RansacRecovery.lean) | Section 2.1 (Algorithm 1, Proposition 1, Remarks 2–3) | `ransacRecovery_exact`, `card_filter_div_card_powersetCard`, `integral_posGeometricMeasure_ransacRecoveryProb`, `tendsto_inv_ransacRecoveryProb_div_pow`, `tendsto_inv_ransacRecoveryProb_div_pow_of_sq_div_tendsto`, `withoutReplacement_worstCase_draws`, `withoutReplacement_worstCase_sharp`, `integral_succ_negativeHypergeometricMeasure_le`, `unknownDim_sweep_guarantee` |
| [`HardtMoitraRecovery.lean`](Papers/arxiv_1711_11220/HardtMoitraRecovery.lean) | Section 2.2 (Algorithm 2, Proposition 2, `1/(2p^2 n)` bound) | `hardtMoitraRecovery_exact`, `hardtMoitraRecoveryProb_eq_sum`, `card_filter_powersetCard_isTupleLinearlyDependent`, `hardtMoitraRecovery_iteration_distribution`, `hardtMoitraRecoveryProb_ge_inv_two_mul_sq_mul` |
| [`HardtMoitraConstBound.lean`](Papers/arxiv_1711_11220/HardtMoitraConstBound.lean) | Section 2.2 (Corollary 1) | `hardtMoitraRecoveryProb_const_lower_bound` |
| [`SubspaceClustering.lean`](Papers/arxiv_1711_11220/SubspaceClustering.lean) | Sections 3.1–3.3 (Algorithm 3, Proposition 3, Algorithm 4, SCC) | `ransacClustering_stage_step`, `ransacClustering_stage_prob_eq`, `ransacClusteringStageProb_le_one`, `ransacClustering_expected_iterations_le`, `posGeometricMeasure_convolutionPower_eq_map_negativeBinomialMeasure`, `posGeometricMeasure_tail_le`, `conv_tail_le_of_tail_le`, `iteratedConv_tail_le`, `ransacClustering_totalIterations_tail_le`, `ransacClustering_sum_iIndepFun_tail_le`, `hardtMoitraClustering_exists_dependent_subset`, `hardtMoitraClustering_minCard_exact`, `hardtMoitraClustering_nonminimal_span_ne`, `hardtMoitraClustering_expected_iterations_le`, `sccSimilarity_posSemidef`, `noiselessSccSimilarity_block_diagonal`, `noiselessSccSimilarity_intra_cluster_eq_card` |
| [`Errata.lean`](Papers/arxiv_1711_11220/Errata.lean) | Sections 1–3 (Remarks 2–3, Corollary 1, non-vacuity witnesses) | `withoutReplacement_worstCase_typo_counterexample`, `hardtMoitra_corollary_zero_dim_counterexample`, `unknownDim_zero_dim_degenerate_pair`, `nonvacuous_subspaceRecoverySetting`, `nonvacuous_subspaceClusteringSetting`, `nonvacuous_hardtMoitraClustering_params` |

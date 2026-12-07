# Top-P Sensor Selection for Target Localization (`arXiv:2604.07020v2`)

Lean 4 formalization of **Kaan Buyukkalayci, Kyle Pak, Merve Karakas, Xinlin Li, and Christina Fragouli**, *"Top-P Sensor Selection for Target Localization"* (`arXiv:2604.07020v2`).

## Formalization Notes

- **Paper**: *Top-P Sensor Selection for Target Localization*
- **Authors**: Kaan Buyukkalayci, Kyle Pak, Merve Karakas, Xinlin Li, and Christina Fragouli
- **Version**: `arXiv:2604.07020v2` (https://arxiv.org/abs/2604.07020)

- **Section IV-B (Uniqueness of the constrained spline least-squares minimizer)**: The manuscript states that the continuity-constrained least-squares spline fitting problem is a convex quadratic program with a unique global minimizer. While existence of a global minimizer holds unconditionally on the finite-dimensional continuity subspace `SplineContinuitySubspace` (`exists_minimizer_splineLeastSquares`), strict convexity and uniqueness (`strictConvexOn_splineLeastSquaresLoss`, `unique_minimizer_splineLeastSquares`, `existsUnique_minimizer_splineLeastSquares`) additionally require the standard full-column-rank regularity condition that the per-sample prediction map `splineDesignMap` is injective on `SplineContinuitySubspace` (`hRank`, equivalently `LinearMap.ker (splineDesignMap samples) ⊓ SplineContinuitySubspace knots = ⊥`). This hypothesis is made explicit in Lean and witnessed on a non-degenerate 2-bin, 3-sample instance (`exists_nondegenerate_fullRank_splineLeastSquares`).
- **Corollary 1 (Implicit domain restriction `0 < p < s` and positive normalized noise `0 < σ̃_i`)**: Corollary 1 and its Appendix B order-statistic proof form both $U(\boldsymbol{h}) = \min_{i \in K(\boldsymbol{h})} \tilde{z}_i$ and $V(\boldsymbol{h}) = \max_{j \in K(\boldsymbol{h})^c} \tilde{z}_j$ and divide by $\tilde{\sigma}_i$, which implicitly requires $K(\boldsymbol{h})$ and $K(\boldsymbol{h})^c$ to be nonempty ($0 < p < s$) and $\tilde{\sigma}_i > 0$ for all sensors $i$. These implicit regularity conditions are stated explicitly in `cond_topMeasuredSensors_eq_oneDimIntegral`, `topPErrorFormula_eq_oneDimFormula`, `topPError_oneDim_normalized`, and `topPError_oneDim_rawModel`.

## Source & Attribution

- **Title**: *Top-P Sensor Selection for Target Localization*
- **Author(s)**: Kaan Buyukkalayci, Kyle Pak, Merve Karakas, Xinlin Li, Christina Fragouli
- **Copyright**: Copyright © 2026 Kaan Buyukkalayci, Kyle Pak, Merve Karakas, Xinlin Li, Christina Fragouli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.07020 (`arXiv:2604.07020v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, algorithms, intermediate lemmas, Theorem 1, and Corollary 1 are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, external megatheorems, or unproved conjecture hypotheses.

- **Formalized mathematical content (Sections II–IV, Appendices A–B, and algorithmic/grid structures of Appendix C)**:
  - Finite-set selection operators ($\mathrm{BottomM}$, $\mathrm{TopK}$), Euclidean $p$-closest sensor sets $K(\boldsymbol{h})$, normalized top-$p$ measurement rules $\widehat{K}$, and the tie-free grid distance condition (Section II).
  - Log-distance path-loss RSS propagation modeling, per-sensor affine normalization, pairwise difference matrices $A_K$, mean vectors $\mathbf{m}_K(\boldsymbol{h})$, covariance matrices $\boldsymbol{\Sigma}_K$, and uniform-prior fiber conditioning (Sections III-A and III-B).
  - **Theorem 1** (Error Probability under Top-$p$ Selection) and its full proof in **Appendix A** (Proof of Theorem 1), characterizing the exact error probability $P_e^{(p)}$ via $p(s-p)$-dimensional multivariate Gaussian orthant probabilities for normalized, raw path-loss, oracle-closest, and subset-sum maximization formulations.
  - **Corollary 1** and its full proof in **Appendix B** (Proof of Corollary 1), deriving the equivalent one-dimensional integral representation of $P_e^{(p)}$ via order-statistic conditioning on $U(\boldsymbol{h}) = \min_{i \in K(\boldsymbol{h})} \tilde{z}_i$ and $V(\boldsymbol{h}) = \max_{j \in K(\boldsymbol{h})^c} \tilde{z}_j$, together with integrability and equivalence to Theorem 1.
  - **Algorithm 1** (Bayesian List Construction via Aggregation, Section IV-A): single-target uniform-prior Bayesian posterior inference, top-$k$ / bottom-$m$ list aggregation $\widehat{\mathcal{S}}$, worst-case $km$ cardinality bounds, set-inclusion monotonicity, and empirical containment accuracy.
  - **Section IV-B** (Modeling via Spline Fitting): continuous $L$-bin piecewise-linear log-distance splines, global continuity in distance and $\log_{10}(d)$, online Gaussian likelihood evaluation, and continuity-constrained convex quadratic least-squares fitting with orthogonal-projection characterization and unique global minimizer under full column rank.
  - **Algorithm 2** (Multi-Target Bayesian List Construction with Synchronized Local Grids, Section IV-C and Appendix C.3): periodic synchronization anchors, step-expanded local square subgrids $B_q = B_{\lfloor q / t_{\mathrm{inc}} \rfloor}$, reduced Cartesian-product joint hypothesis spaces $\mathcal{H}_1(t) \times \cdots \times \mathcal{H}_N(t)$, scalar-domain multi-target RSS superposition $10\log_{10}\!\big(\sum_{r=1}^N 10^{\mu_{i,r}(\boldsymbol{h}^{(r)})/10}\big)$, joint Bayesian list construction, and multi-target empirical containment accuracy.
- **Empirical boundary (Section V and Appendix C)**:
  - Outdoor acoustic ATV field-test datasets, fitted empirical parameter plots, and numerical Monte Carlo / quadrature curves in Section V and Appendix C are empirical evaluations rather than mathematical theorems; their mathematical structures (including $8$-bin continuous splines, step-expanded local grids, and monotonicity of empirical containment accuracy in list-construction budgets) are formalized in the modules below.

## Module Map

All declarations reside in `namespace Papers.arxiv_2604_07020` and are exported by `Papers/arxiv_2604_07020.lean`:

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2604_07020/Selection.lean` | `bottomKBy`, `topKBy`, `closestSensors`, `topMeasuredSensors`, `DistinctSensorDistances`, optimality and characterization lemmas, and 2D distinct-distance witness |
| `Papers/arxiv_2604_07020/Model.lean` | `logDistMean`, `rawRssMean`, `normalizeRss`, `normalizedNoiseStd`, `diffPairMatrix`, `diffPairMean`, `diffPairCov`, `gaussianOrthantProb`, `topPErrorFormula`, uniform-prior conditioning laws, and product-space witness |
| `Papers/arxiv_2604_07020/TopPError.lean` | Proof of Theorem 1 and Appendix A (`diffPairVec`, `card_diffPairIndex`, `hasLaw_diffPairVec`, `cond_topMeasuredSensors_eq_gaussianOrthantProb`, `topPError_normalized`, `topPError_rawModel`, `topPError_of_closest_spec`, `topPError_subsetSumArgmax`) |
| `Papers/arxiv_2604_07020/TopPCorollary.lean` | Proof of Corollary 1 and Appendix B (`topPErrorOneDimIntegrand`, `topPErrorOneDimFormula`, `integrable_topPErrorOneDimIntegrand`, `cond_topMeasuredSensors_eq_oneDimIntegral`, `topPErrorFormula_eq_oneDimFormula`, `topPError_oneDim_normalized`, `topPError_oneDim_rawModel`, joint witness) |
| `Papers/arxiv_2604_07020/SplineModel.lean` | `splineLocalMean`, `LogLinearSpline`, `splineLookupBin`, `splineEval`, continuity on $(0,\infty)$ and in $\log_{10}(d)$, `splineGaussianLikelihood`, and 8-bin witness |
| `Papers/arxiv_2604_07020/SplineOptimization.lean` | `SplineContinuitySubspace`, `splineLeastSquaresLoss`, `splineDesignMap`, `convexOn_splineLeastSquaresLoss`, `strictConvexOn_splineLeastSquaresLoss`, `isMinOn_splineLeastSquares_iff_starProjection`, `existsUnique_minimizer_splineLeastSquares`, and full-rank witness |
| `Papers/arxiv_2604_07020/BayesianSelection.lean` | `jointSensorLikelihood`, `bayesPosterior`, `bayesianSensorList` (Algorithm 1), cardinality and monotonicity lemmas, `bayesianSuccess`, `empiricalAccuracy`, `splineBayesianSensorList`, and overlap witness |
| `Papers/arxiv_2604_07020/MultiTargetGrid.lean` | `syncTime`, `elapsedSinceSync`, `stepGridSide`, `localSquareSubgrid`, `jointLocalGrid`, `scalarTargetPower`, `multiTargetMean`, `multiTargetGaussianLikelihood`, and spline superposition instantiations |
| `Papers/arxiv_2604_07020/MultiTarget.lean` | `multiJointLikelihood`, `multiBayesPosterior`, `multiBayesianSensorList` (Algorithm 2), `multiBayesianSuccess`, `multiEmpiricalAccuracy`, spline posterior normalization, and 2-target 2D witness |

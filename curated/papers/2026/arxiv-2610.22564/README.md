# Deterministic Bounds on Accuracy and Stability of Metric-Space Regression and Classification

Lean 4 formalization of **Nina Maria Gottschling, Jakob Gawlikowski, and Michele Caprio**, *Deterministic Bounds on Accuracy and Stability of Metric-Space Regression and Classification* (`arXiv:2610.22564v1`).

## Formalization Notes

- **Title**: *Deterministic Bounds on Accuracy and Stability of Metric-Space Regression and Classification*
- **Author(s)**: Nina Maria Gottschling, Jakob Gawlikowski, Michele Caprio
- **Source**: `arXiv:2610.22564v1`

None.

## Source & Attribution

- **Title**: *Deterministic Bounds on Accuracy and Stability of Metric-Space Regression and Classification*
- **Author(s)**: Nina Maria Gottschling, Jakob Gawlikowski, Michele Caprio
- **Copyright**: Copyright © 2026 Nina Maria Gottschling, Jakob Gawlikowski, Michele Caprio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.22564 (`arXiv:2610.22564v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, standing assumptions, deterministic constructions, propositions, theorems, corollaries, theoretical remarks, and proofs from Sections 1, 2, and 8 of `arXiv:2610.22564v1` are formalized inside `namespace Papers.arxiv_2610_22564` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero conditional open-conjecture hypotheses.

Empirical dataset evaluations (synthetic surface regression, Tropical Cyclone wind-speed estimation, UCI Energy Efficiency and Concrete Compressive Strength, KAERI Critical Heat Flux, MNIST, CIFAR-10, and EUROSAT), trained baseline models, nearest-neighbor quantile bandwidth heuristics, and numerical ablation plots/tables in Section 3 and the Appendix are outside the mathematical theorem scope.

## Module Map

| Module | Contents & Source Correspondence (`arXiv:2610.22564v1`) |
|:--- |:--- |
| `Papers/arxiv_2610_22564/Defs.lean` | Feasible multisets, admissible dataset enlargements, Heine-Borel characterization, empirical Hausdorff regression loss, upper/lower hemicontinuity, local/global set-valued Lipschitz constants, threshold compatibility, feasible-set approximation algorithm, and average kernel size. |
| `Papers/arxiv_2610_22564/ClassificationDefs.lean` | Probability simplex $\Delta^{C-1}$ with half-$\ell_1$ metric (`SimplexTarget`), finite one-hot target space $\mathcal{Y}_C$ with normalized Hamming metric and standard Borel structure (`OneHotTarget`), Borel-measurable tie-breaking `argmax` decision rule, and empirical classification accuracy. |
| `Papers/arxiv_2610_22564/ProbabilisticDefs.lean` | Regular conditional distributions and existence plus almost-everywhere uniqueness on standard Borel spaces, pseudo-metric separation quotient $\overline{\mathcal{M}}_2$, regular conditional target law, distributional average kernel size, generalized risk and accuracy, Euclidean conditional mean, bounded target diameter $v_{\max}$, and ideal two-stage conditional-sampling specification and $U$-statistic estimator. |
| `Papers/arxiv_2610_22564/StabilityAndComparison.lean` | Accuracy-stability trade-off, global Lipschitz consequence, pointwise feasible-set diameter floor, admissibility and enlargement guarantees for Algorithm `\ref{alg:feasset}`, empirical loss bound between original and reassigned/constructed datasets, and threshold-control corollary. |
| `Papers/arxiv_2610_22564/DeterministicBounds.lean` | Full five-step proof of deterministic regression error bounds via average kernel size, Heine-Borel existence of anchor-wise optimal targets, and attainment by an explicit upper hemicontinuous compact/finite-valued set-valued regressor. |
| `Papers/arxiv_2610_22564/ClassificationBounds.lean` | Continuous and Lipschitz single-valued attainment on convex subsets of normed spaces and closed real intervals, accuracy bounds and attainment for upper hemicontinuous classifiers on $\mathcal{Y}_C$, simplex target extension on $\Delta^{C-1}$, and a non-degenerate multi-anchor witness. |
| `Papers/arxiv_2610_22564/DistributionalBounds.lean` | Exact Euclidean squared-loss bias-variance and pairwise kernel-size identity and Bayes RMSE characterization, together with positive generalization gaps for metric regression, Euclidean $L^2$ regression, and classification. |
| `Papers/arxiv_2610_22564/Concentration.lean` | Finite-sample Hoeffding concentration and convergence in probability as $K \to \infty$ for the ideal two-stage conditional-sampling $U$-statistic estimator, canonical infinite-product sample-space inhabitation, and concrete binary classification non-vacuity model. |
| `Papers/arxiv_2610_22564.lean` | Top-level umbrella module re-exporting all eight modules above. |

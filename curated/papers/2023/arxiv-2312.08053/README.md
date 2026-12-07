# Kimad: Adaptive Gradient Compression with Bandwidth Awareness

## Source & Attribution

- **Title**: *Kimad: Adaptive Gradient Compression with Bandwidth Awareness*
- **Author(s)**: Jihao Xin, Ivan Ilin, Shunkang Zhang, Marco Canini, Peter Richtárik
- **Copyright**: Copyright © 2023 Jihao Xin, Ivan Ilin, Shunkang Zhang, Marco Canini, Peter Richtárik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.08053 (`arXiv:2312.08053v1`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a Lean 4 formalization of Jihao Xin, Ivan Ilin, Shunkang Zhang, Marco Canini, and Peter Richtárik, *Kimad: Adaptive Gradient Compression with Bandwidth Awareness* (`arXiv:2312.08053v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical content**: All mathematical models, optimization formulations, algorithms, technical lemmas, dynamic programming optimality theorems, nonconvex $\mathcal{O}(1/K)$ convergence guarantees, and synthetic quadratic constructions in Sections 2.1, 3, 4.1, and Appendices A–F are formalized on canonical Hilbert, Euclidean (`EuclideanSpace ℝ (Fin d)`, `PiLp 2 H`), and probability (`MeasureTheory.Measure.infinitePi`, `MeasureTheory.Filtration.piFinset`) carriers.
- **Experimental evaluations**: Empirical simulation benchmarks on ResNet18/CIFAR-10 and numerical runtime plots in Section 4 are experimental system evaluations rather than formal mathematical theorems and are not formalized as theorem statements (though the underlying sinusoidal bandwidth trace and Top-$K$ budget schedules are modeled in `KimadAlgorithm.lean` and `SyntheticQuadratic.lean`).

## Section-to-Module Mapping

| Source Section / Appendix | Lean Module | Key Declarations (`Papers.arxiv_2312_08053`) |
|:--- |:--- |:--- |
| Section 2.1 (Eq. (1)) & Appendix A (Algorithm 1) | `Papers/arxiv_2312_08053/KimadAlgorithm.lean` | `distributedObjective`, `empiricalLoss`, `metaAlgorithmStep`, `metaAlgorithmIter`, `metaAlgorithmStep_gd`, `metaAlgorithm_minibatch_unbiased` |
| Section 3 (Algorithm 1), Section 3.1 (Eq. (2)), Section 4.2 & Appendix B (Algorithm 2) | `Papers/arxiv_2312_08053/KimadAlgorithm.lean` | `uplinkCommTime`, `downlinkCommTime`, `roundStepTime`, `compressionBudget`, `roundStepTime_le_iff_le_compressionBudget`, `sinusoidalBandwidth`, `KimadState`, `kimadRound`, `kimadIter`, `kimadIter_estimator_sync`, `kimadIter_eq_metaAlgorithmIter_of_id`, `kimadIter_single_worker_ef21` |
| Section 3.2 (Eqs. (2)–(3)) & Appendix C (Algorithm 3) | `Papers/arxiv_2312_08053/KimadPlus.lean` | `layerNormSqError_eq_sum`, `IsFeasibleAllocation`, `totalAllocationError`, `kimadPlusDPValue`, `kimadPlusOptChoice`, `kimadPlusOptChoice_feasible`, `kimadPlusOptChoice_optimal`, `kimadPlusDP_transition_count_le`, `kimadPlus_topK_optimal`, `exists_kimadPlus_strictly_better_than_uniform` |
| Section 3.3 (Eqs. (4)–(8), Theorem 1) & Appendices D–F (Assumptions 1–2, Lemmas 1–3) | `Papers/arxiv_2312_08053/LayerEF21.lean` | `HasLayerSmoothness`, `HasGlobalSmoothness`, `HasGlobalSmoothness.hasLayerSmoothness`, `layerEF21DetIter`, `layerEF21Iter`, `young_sq_norm_add_le`, `lem_relation`, `lem_descent`, `lem_theta_beta`, `SatisfiesMainStepsize`, `exists_mainStepsize`, `thm_main`, `thm_main_prod`, `thm_main_det` |
| Section 4.1 (Eq. (9), Synthetic Quadratic Experiments) | `Papers/arxiv_2312_08053/SyntheticQuadratic.lean` | `syntheticQuadObj`, `syntheticQuadGrad`, `layerQuadObj`, `hasLayerSmoothness_layerQuadObj`, `hasGlobalSmoothness_layerQuadObj`, `exists_synthetic_topK_ef21_convergence_witness`, `exists_synthetic_bernoulli_ef21_prod_witness`, `single_worker_kimad_synthetic_eq_ef21` |
| Root umbrella export | `Papers/arxiv_2312_08053.lean` | Re-exports all four paper modules |

## Statement-by-Statement Correspondence

- **Distributed empirical risk (`\eqref{eq:main}`)**: `distributedObjective` and `empiricalLoss` formalize $f(x) = \sum_{m=1}^M w_m f_m(x)$ with $f_m(x) = \mathbb{E}_{\xi \sim \mathcal{D}_m}[\ell(x, \xi)]$, together with uniform-weight specialization (`distributedObjective_uniform`), lower-bound preservation (`distributedObjective_ge_inf`), and smoothness inheritance (`hasLipschitzGrad_distributedObjective`, `isLayerSmooth_distributedObjective`).
- **Generic meta-algorithm (Algorithm `\ref{alg:META}`)**: `metaAlgorithmStep` and `metaAlgorithmIter` formalize $u_m^k = A_m^{\mathrm{update}}(x^k, \ell, \mathcal{D}_m)$ and $x^{k+1} = x^k - \gamma^k \sum_{m=1}^M w_m u_m^k$, proving the gradient descent (`metaAlgorithmStep_gd`) and unbiased mini-batch SGD (`metaAlgorithm_minibatch_unbiased`) reductions.
- **Bandwidth-aware compression budget (`\eqref{eq:budget}`)**: `roundStepTime` models $t = c/B_m^k + T_{\mathrm{comp}} + \alpha c/B_m^k$ and proves exact equivalence $T_{\mathrm{step}}(c, B, T_{\mathrm{comp}}, 1) \le t \iff c \le B \frac{t - T_{\mathrm{comp}}}{2}$ (`roundStepTime_le_iff_le_compressionBudget`).
- **Kimad bidirectional error-feedback protocol (Algorithms `\ref{alg:Kimad}` and `\ref{alg:KimadFull}`)**: `kimadRound` and `kimadIter` formalize the coupled server/worker model and update estimators, proving server–worker estimator synchronization across all rounds (`kimadIter_estimator_sync`), exact reduction to `metaAlgorithmIter` under identity compression (`kimadIter_eq_metaAlgorithmIter_of_id`), and exact reduction to single-worker EF21 (`kimadIter_single_worker_ef21`).
- **Kimad+ layer-wise allocation (`\eqref{eq:optimization}`, `\eqref{eq:norm_decomposition}`, Algorithm `\ref{alg:dp}`)**: `layerNormSqError_eq_sum` proves $\|\hat{u} - u\|^2 = \sum_i \|\hat{u}_i - u_i\|^2$ on `PiLp 2 H`, `kimadPlusDPValue` and `kimadPlusOptChoice` solve the discretized multiple-choice knapsack problem with proven feasibility (`kimadPlusOptChoice_feasible`), global optimality (`kimadPlusOptChoice_optimal`), transition-count bound $\sum_i w_i(c+1) \le \ell K (c+1)$ (`kimadPlusDP_transition_count_le`), and Top-$K$ squared-error optimality (`kimadPlus_topK_optimal`).
- **Layer-wise EF21 convergence (`\ref{thm:main}`)**: `HasLayerSmoothness` (Assumption `\ref{ass:L_i}`), `HasGlobalSmoothness` (Assumption `\ref{ass:L}`), `lem_relation` (Lemma `\ref{lem:relation}`), `lem_descent` (Lemma `\ref{lem:98u09ufd_897}`), and `lem_theta_beta` (Lemma `\ref{lem:theta-beta}`) combine to prove `thm_main` (general filtered probability spaces), `thm_main_prod` (canonical infinite-product probability spaces `Measure.infinitePi`), and `thm_main_det` (deterministic contractive compressors), together with step-size existence (`exists_mainStepsize`).
- **Synthetic quadratic benchmark (`\eqref{eq:simple_quad}`)**: `syntheticQuadObj` and `layerQuadObj` formalize $f(x) = \frac{1}{2}\sum_{j=1}^d a_j x_j^2$ ($a_j > 0$), proving nonnegativity ($f^{\inf} = 0$), layer/global smoothness, and concrete 2-layer Top-1 (`exists_synthetic_topK_ef21_convergence_witness`) and Bernoulli (`exists_synthetic_bernoulli_ef21_prod_witness`) convergence witnesses.

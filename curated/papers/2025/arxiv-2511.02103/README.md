# Efficient Quantification of Time-Series Prediction Error: Optimal Selection Conformal Prediction

Lean 4 formalization of the mathematical definitions, algorithms, lemmas, and theorems in
**Boyu Pang and Kostas Margellos**, *"Efficient Quantification of Time-Series Prediction Error:
Optimal Selection Conformal Prediction"*, `arXiv:2511.02103v4`.

## Source & Attribution

- **Title**: *Efficient Quantification of Time-Series Prediction Error: Optimal Selection Conformal Prediction*
- **Author(s)**: Boyu Pang, Kostas Margellos
- **Copyright**: Copyright © 2026 Boyu Pang, Kostas Margellos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.02103 (`arXiv:2511.02103v4`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**: Every mathematical definition, optimization problem,
  algorithmic specification, intermediate lemma, and theorem in Sections II–III and Appendices A–C
  of `Final_arXiv_version.tex` (`arXiv:2511.02103v4`):
  - **Section II (Problem Setting & ICP Preliminaries)**: trajectory residuals, decoupled product
    abstraction regions, Definition 1 (`IsExchangeableCollection`, via
    `ProbabilityTheory.IsExchangeable`, including strictness relative to mutual independence),
    Definition 2 (`IsValidPredictor` and decoupled simultaneous step-wise equivalence), inductive
    conformal quantile rank $p = \lceil (1 - \varepsilon)(N + 1) \rceil$ and guarded $1$-indexed
    order statistics (`TauCeti.orderStatistic`), finite-sample and unrestricted $\varepsilon \in
    (0, 1)$ inductive conformal validity (`icp_score_validity`, `icp_extended_validity`), canonical
    bridges to `ProbabilityTheory.conformalQuantile` (`coe_kthSmallest_eq_conformalQuantile`) and
    `ProbabilityTheory.splitConformalSet` (`icpRegion_eq_splitConformalSet`), and Definition 3
    (`IsMoreEfficient`).
  - **Section III-A (Motivation)**: minimal-radius characterization of the $p$-th smallest residual
    norm for single-step and multi-step norm balls, together with exact $p$-sample empirical
    coverage counts in the absence of score ties.
  - **Section III-B & Appendix A (OSCP Validity & Empirical Optimality)**: Definition 4
    (`normedResidualSeries`), the parameterized score $\mathcal{A}_r(\tilde{\mathbf{Y}}) =
    \max_t (\|\tilde{Y}_t\| - r_t)$, decoupled norm-ball prediction sets $\mathcal{C}_t = \{y \mid
    \|y - \hat{Y}_t\| \le R^{[p_2]} + r_t\}$ (unconditionally nonempty, closed, bounded, and
    convex), Theorem 1 (`oscp_validity_fixed`, `oscp_validity_split`, `oscp_validity_milp`,
    `oscp_validity_fastAlgo`, and `oscp_extended_validity_fastAlgo`), Lemma 1
    (`oscp_empirical_radius_lower_bound`), empirical quantile vanishing $R^{[p_1]} = 0$
    (`oscp_empirical_quantile_eq_zero`), and Theorem 2 (`isLeast_averageRadius_empirical_cp_region`
    and `isLeast_averageRadius_empirical_cp_region_fastAlgo`).
  - **Section III-C & Appendix B (MILP, MILP-fast & Algorithm 1)**: the mixed-integer
    linear program `(MILP)`, deterministic Borel-measurable global minimizer `canonicalMilpRadii`,
    the `TotalRes` sorting heuristic (`heuristicFeasRadii`), redundant constraint sets $S_1, S_2$
    and active set $S$, the reduced program `(MILP-fast)`, Theorem 3 (`equivalence_milp_and_milpFast`
    covering exact optimal-set coincidence for $|S_1| < p_1$ and unique order-statistic optimality
    for $|S_1| \ge p_1$), and Algorithm 1 (`oscpFastAlgo`, proved both globally `(MILP)`-optimal
    and Borel-measurable).
  - **Section III-B & Appendix C (Norm Shapes, Evaluation Metrics & Adaptive `OSCP-Ell`)**:
    $\ell_2$ (`EuclideanSpace`), $\ell_1$ (`PiLp 1`), $\ell_\infty$ (`Fin d → ℝ`), and positive-
    definite Mahalanobis ellipsoid (`EllipsoidVec`, bridged to `ProbabilityTheory.mahalanobisForm`
    and `ProbabilityTheory.mahalanobisDist`) norm-ball geometries; total step-wise diameter and
    Lebesgue volume metrics including the $d = 1$ equivalence between total Lebesgue volume and
    total width; test-set empirical coverage and volume metrics (`empiricalTestCoverage`,
    `empiricalTestVolume`) with expected test-set coverage lower bounds; per-step uncentered and
    mean-centered ridge-regularized empirical covariance estimation (`OSCP-Ell` with $\delta > 0$,
    built on `TauCeti.sampleSecondMoment` and `TauCeti.finiteMean` via $\hat{\Sigma} + \delta I_d$;
    `oscpEll_validity_fastAlgo`, `oscpEll_centered_validity_fastAlgo`,
    `isLeast_averageRadius_empirical_oscpEll`); unregularized ($\delta = 0$) SVD and
    Moore–Penrose pseudoinverse ellipsoid seminorm `pinvEllipsoidNorm` (`PinvEllipsoid.lean`, via
    `Matrix.canonicalThinSVD` and `Matrix.pinv`; `pinv_eq_sum_canonicalThinSVD`,
    `measurable_pinv`, `oscpEll_pinv_centered_validity_fastAlgo`, `oscpEll_pinv_validity_fastAlgo`,
    `isLeast_averageRadius_empirical_oscpEll_pinv`); and a joint intended-domain non-vacuity
    theorem (`exists_joint_oscp_and_oscpEll_timeSeries`) on a continuous two-dimensional, two-step
    temporally dependent trajectory model.
- **Numerical experiments**: Numerical RNN forecasting experiments, synthetic/Covid-19 dataset
  benchmarks, and Gurobi wall-clock runtime tables in Section IV and Appendix C-B are empirical
  evaluations rather than mathematical theorems; their mathematical evaluation functionals
  (`empiricalTestCoverage`, `empiricalTestVolume`, `sumStepVolumes`, `sumStepDiameters`) and the
  analytic $d = 1$ volume-equals-width identity are formalized in `RegionShapes.lean` and
  `OSCP.lean`.

## Module Map (`namespace Papers.arxiv_2511_02103`)

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2511_02103/Defs.lean` | Trajectory residuals, decoupled product sets, norm-ball products, horizon average radius, conformal quantile rank, guarded $1$-indexed order statistics, exchangeability, validity, and efficiency definitions. |
| `Papers/arxiv_2511_02103/InductiveConformal.lean` | Exchangeability vs. independence sharpness, augmented rank identity, split-calibration exchangeability preservation, inductive conformal validity, canonical `PaperLib` conformal quantile/set bridges, and minimal-radius norm-ball motivation. |
| `Papers/arxiv_2511_02103/EllipsoidNorm.lean` | Mahalanobis / ellipsoid norms, `PaperLib` Mahalanobis bridges, `EllipsoidVec` inner-product/normed carrier, uncentered and centered regularized empirical covariance estimators on `TauCeti.sampleSecondMoment` and `TauCeti.finiteMean`, and $2 \times 2$ anisotropic benchmark. |
| `Papers/arxiv_2511_02103/PinvEllipsoid.lean` | SVD and Moore–Penrose pseudoinverse ellipsoid seminorm `pinvEllipsoidNorm`, canonical thin-SVD expansion, Borel measurability of `Matrix.pinv`, unregularized ($\delta = 0$) `OSCP-Ell` validity and empirical optimality, and a rank-deficient $2 \times 2$ singular-covariance benchmark. |
| `Papers/arxiv_2511_02103/RegionShapes.lean` | $\ell_2$, $\ell_1$, $\ell_\infty$, and ellipsoid ball shapes, step-wise diameter and Lebesgue volume functionals, $d = 1$ volume-equals-width identity, and empirical test-set coverage and volume metrics. |
| `Papers/arxiv_2511_02103/Optimization.lean` | `(MILP)` formulation, subset envelopes, order-statistic lower bounds, deterministic Borel-measurable global minimizer `canonicalMilpRadii`, and `TotalRes` heuristic feasibility and measurability. |
| `Papers/arxiv_2511_02103/FastOptimization.lean` | Redundant sets $S_1, S_2$, active set $S$, `(MILP-fast)`, Theorem 3 equivalence ($\lvert S_1 \rvert < p_1$ and $\lvert S_1 \rvert \ge p_1$), Algorithm 1 (`oscpFastAlgo`) optimality and measurability, and concrete four-trajectory benchmark. |
| `Papers/arxiv_2511_02103/OSCP.lean` | Normed residual series, OSCP score and calibrated norm-ball regions, Theorem 1 finite-sample validity, Lemma 1 lower bound, $R^{[p_1]} = 0$, and Theorem 2 empirical average-radius minimization. |
| `Papers/arxiv_2511_02103/AdaptiveEllipsoid.lean` | Per-step covariance estimation and time-varying `OSCP-Ell` validity and empirical optimality, plus joint $d = 2, T = 2$ temporally dependent stochastic non-vacuity witness. |
| `Papers/arxiv_2511_02103.lean` | Top-level umbrella re-exporting all nine modules. |

## Formalization Notes

None.

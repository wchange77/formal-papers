# `arXiv:1608.05497v1`: Biswas–Qiao–Dempster SPUKF & ESPUKF

## Formalization Notes

The notes below record printed equations or derivations in Sanat K. Biswas, Li Qiao, and Andrew G.
Dempster, *"A Novel a priori State Computation Strategy for the Unscented Kalman Filter to Improve
Computational Efficiency"* (`arXiv:1608.05497v1`, compiled via `main.tex`), that require minor
adjustment or boundary clarification relative to the printed text under the paper's standing
assumptions, together with verified counterexamples and amended formulations.

1. **Matrix inverse perturbation formula in `Proposed_Strategy.tex` (Section III-A-2, eq. (36), lines 117–121)**:
   - **Printed claim**: The paper writes
     $$\bm{K} = (\widetilde{\bm{P}}_{YZ} + \bm{P}_{e_{YZ}})(\widetilde{\bm{S}} + \bm{S}_e)^{-1} = \widetilde{\bm{P}}_{YZ}\widetilde{\bm{S}}^{-1} + \bm{P}_{e_{YZ}}\widetilde{\bm{S}}^{-1} - (\widetilde{\bm{P}}_{YZ} + \bm{P}_{e_{YZ}})\bigl[\widetilde{\bm{S}}^{-1}\bm{S}_e(\bm{S}_e + \bm{S}_e\widetilde{\bm{S}}^{-1}\bm{S}_e)\bm{S}_e\widetilde{\bm{S}}^{-1}\bigr].$$
   - **Details**: Even for invertible $1\times 1$ matrices, the printed matrix inverse difference $(\widetilde{\bm{S}} + \bm{S}_e)^{-1} - \widetilde{\bm{S}}^{-1}$ omits the inverse superscript on $(\bm{S}_e + \bm{S}_e\widetilde{\bm{S}}^{-1}\bm{S}_e)$ in the Woodbury step (and therefore omits the first-order term $-\widetilde{\bm{S}}^{-1}\bm{S}_e\widetilde{\bm{S}}^{-1}$).
   - **Lean counterexample**: `Papers.arxiv_1608_05497.erratum_eq_K_KSP_counterexample` in [ApplicationsAndErrata.lean](Papers/arxiv_1608_05497/ApplicationsAndErrata.lean) exhibits $n = m = 1$, $\widetilde{\bm{P}} = 1$, $\bm{P}_e = 0$, $\widetilde{\bm{S}} = 1$, $\bm{S}_e = 1$, where the true Kalman gain `utKalmanGain (1 + 0) (1 + 1)` evaluates to $1/2$, while the printed right-hand side `erratum_eq_K_KSP_rhs 1 0 1 1` evaluates to $-1$.
   - **Formalized statement**: The exact resolvent identity proved unconditionally in `Papers.arxiv_1608_05497.inv_add_eq_sub_mul_inv` and `Papers.arxiv_1608_05497.utKalmanGain_eq_add` ([ExactErrorDecomposition.lean](Papers/arxiv_1608_05497/ExactErrorDecomposition.lean)) is
     $$(\widetilde{\bm{S}} + \bm{S}_e)^{-1} = \widetilde{\bm{S}}^{-1} - \widetilde{\bm{S}}^{-1}\bm{S}_e(\widetilde{\bm{S}} + \bm{S}_e)^{-1},$$
     so that $\bm{K} = \widetilde{\bm{K}} + \bm{K}_e$ with
     $$\bm{K}_e = \bm{P}_{e_{YZ}}\widetilde{\bm{S}}^{-1} - (\widetilde{\bm{P}}_{YZ} + \bm{P}_{e_{YZ}})\widetilde{\bm{S}}^{-1}\bm{S}_e(\widetilde{\bm{S}} + \bm{S}_e)^{-1},$$
     requiring no invertibility of $\bm{S}_e$ and preserving the paper's subsequent asymptotic deduction $\bm{K}_e = O(\|\bm{v}\|^p)$ in `Papers.arxiv_1608_05497.kalmanGainError_isBigO` ([AsymptoticAccuracy.lean](Papers/arxiv_1608_05497/AsymptoticAccuracy.lean)).

2. **Parameter name typo in worst-case ESPUKF efficiency formula in `complexity.tex` (Section IV-B, eq. (68), lines 173–175, and trailing polynomial on line 177)**:
   - **Printed claim**: While eqs. (64)–(66) and the denominator of eq. (68) write the parameter $j$ (the basic scalar operation count $j$ required to evaluate the dynamics function $\bm{f}$, defined in eq. (51)), the numerator of eq. (68) and the accompanying crossover polynomial on line 177 replace $j$ with an undefined symbol $k$:
     $$C_{ESP} = \frac{(26h - 2k - 18)n^2 + (8hk + 10h - 3k - 4)n - 6n^4 - 11n^3}{26hn^2 + (8hj + 23h)n + 4hj + 5h} \times 100\%.$$
   - **Details**: Whenever $k \neq j$, the numerator does not equal $\mathrm{maxTimeUKF}(n, h, j) - \mathrm{maxTimeESP}(n, h, j)$.
   - **Lean counterexample**: `Papers.arxiv_1608_05497.erratum_eq_C_ESP_counterexample` in [ApplicationsAndErrata.lean](Papers/arxiv_1608_05497/ApplicationsAndErrata.lean) verifies that for $n = 1$, $h = 1$, $j = 2$, $k = 1$, the printed formula `erratum_eq_C_ESP_rhs 1 1 2 1` equals $0$, whereas the true worst-case percentage reduction `efficiencyReduction (maxTimeUKF 1 1 2) (maxTimeESP 1 1 2)` equals $50/13$.
   - **Formalized statement**: Substituting $j$ for $k$ yields the exact identity proved in `Papers.arxiv_1608_05497.efficiencyReduction_maxTimeESP_eq` ([ComplexityAnalysis.lean](Papers/arxiv_1608_05497/ComplexityAnalysis.lean)):
     $$\frac{\mathrm{maxTimeUKF}(n, h, j) - \mathrm{maxTimeESP}(n, h, j)}{\mathrm{maxTimeUKF}(n, h, j)} \times 100 = \frac{(26h - 2j - 18)n^2 + (8hj + 10h - 3j - 4)n - 6n^4 - 11n^3}{26hn^2 + (8hj + 23h)n + 4hj + 5h} \times 100,$$
     and crossover polynomial `crossoverPolyESP` with unique positive root verified in `Papers.arxiv_1608_05497.existsUnique_pos_root_crossoverPolyESP`.

3. **ESPUKF half-step and total complexity upper bounds in `complexity.tex` (Section IV-B, eqs. (64)–(66), lines 139–147 and 161–165)**:
   - **Printed claim**: From $t_{N2} = t_{md} + t_a + t_m + t_{\bm{\mathcal{J}}} + t_e$, eq. (64) prints $t_{N2} \le [3n^3 + 3n^2 + (j + 5)n + j + 1]t_{\max}$, and eqs. (65)–(66) print $t_{ESP} \le [6n^4 + 11n^3 + (2j + 18)n^2 + (13h + 3j + 4)n + 4hj + 5h]t_{\max}$.
   - **Details**: Summing the component bounds in eqs. (46), (48), (50), (53), and (54) yields the tighter bound $t_{N2} \le [3n^3 + 3n^2 + (j + 5)n + 1]t_{\max}$ without the extra $+ j$ term in eq. (64). Substituting this into $t_{ESP} = t_{SP} + 2n t_{N2} + 2n t_{ms} + 2n t_a$ (eq. (63)) together with eq. (58) gives the sharp linear-in-$n$ term $(13h + j + 5)n$ rather than $(13h + 3j + 4)n$. The printed bound `maxTimeESP` exceeds the sharp bound by $(2j - 1)n t_{\max}$, so it holds whenever $1 \le j$ (every nontrivial dynamics evaluation) and fails at the boundary $j = 0$: for `unitOperationCosts 1 1 0` ($n = 1$, $h = 1$, $j = 0$, $t_{\max} = 1$), `tESP = 58 > 57 = maxTimeESP 1 1 0`.
   - **Formalized statement**: `Papers.arxiv_1608_05497.OperationCosts.tN2_le` and `Papers.arxiv_1608_05497.OperationCosts.tESP_le_tight` ([ComplexityAnalysis.lean](Papers/arxiv_1608_05497/ComplexityAnalysis.lean)) prove the sharp upper bounds unconditionally for all $j \in \mathbb{N}$, while `Papers.arxiv_1608_05497.OperationCosts.tESP_le` proves the printed bound `c.tESP ≤ maxTimeESP c.n c.h c.j * c.t_max` under the sharp guard `1 ≤ c.j`, preserving all downstream efficiency and crossover-root results.

4. **Leading cubic remainder coefficient in multi-dimensional Richardson extrapolation in `richardson.tex` (Section III-B, eq. (43), lines 39–44)**:
   - **Printed derivation**: Applying the heuristic midpoint substitution $\bm{F}(t, \widehat{\bm{Y}}^+(t), \bm{\nu}(t)) \approx \bm{F}(t, \widehat{\bm{Y}}^+(t) + \Delta\bm{Y}_i/2, \bm{\nu}(t))$ (line 39) to eq. (41), eq. (43) writes the leading third-order remainder as $-\frac{1}{2}\frac{\bm{D}^3_{\Delta\bm{Y}_i}}{3!}\bm{F}|_{\widehat{\bm{Y}}^+(t)}$.
   - **Details**: Expanding the midpoint second-order derivative directly around $\bm{y}_0 = \widehat{\bm{Y}}^+(t)$ adds $+\frac{3}{4}\frac{\bm{D}^3_{\Delta\bm{Y}_i}}{3!}\bm{F}|_{\bm{y}_0}$, giving the exact leading cubic remainder $+\frac{1}{4}\frac{\bm{D}^3_{\Delta\bm{Y}_i}}{3!}\bm{F}|_{\bm{y}_0}$ (for instance, on $G(x) = x^3$ at $y_0 = 0$, $G(v) - (2 N_2(v/2) - N_1(v)) = +\frac{1}{4} v^3$).
   - **Formalized statement**: The paper's stated $O(\|\Delta\bm{Y}_i\|^3)$ accuracy conclusion holds unconditionally; `Papers.arxiv_1608_05497.richardsonExtrap_sub_isBigO`, `Papers.arxiv_1608_05497.espukf_mean_and_predCov_error_isBigO`, and `Papers.arxiv_1608_05497.espukf_postError_isBigO` ([AsymptoticAccuracy.lean](Papers/arxiv_1608_05497/AsymptoticAccuracy.lean)) prove the exact $O(\|\bm{v}\|^3)$ and end-to-end $O(|\varepsilon|^3)$ bounds directly from `PeanoTaylor.IteratedDifferentiableAt 3 G y₀` without the heuristic midpoint substitution.

## Source & Attribution

- **Title**: *A Novel a priori State Computation Strategy for the Unscented Kalman Filter to Improve Computational Efficiency*
- **Author(s)**: Sanat Biswas, Li Qiao, Andrew Dempster
- **Copyright**: Copyright © 2016 Sanat Biswas, Li Qiao, Andrew Dempster (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1608.05497 (`arXiv:1608.05497v1`); DOI: https://doi.org/10.1109/TAC.2016.2599291; *IEEE Transactions on Automatic Control*, Volume 62, Issue 4, pp. 1852–1864, April 2017.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

This formalization covers all analytical results, algorithmic operators, asymptotic error bounds,
complexity analyses, physical state/measurement models, and formalization notes from the compiled
source (`main.tex`, `arXiv:1608.05497v1`). Every declaration lives inside
`namespace Papers.arxiv_1608_05497` and is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) using canonical shared types from `Mathlib` and `PaperLib`
(`Quadrature.SigmaPointIdx`, `Matrix.PosSemidef.choleskyLower`,
`ProbabilityTheory.kalmanInnovCov`, `ProbabilityTheory.kalmanFilterGain`,
`PeanoTaylor.IteratedDifferentiableAt`, and `NormedSpace.exp`).

* [UnscentedTransform.lean](Papers/arxiv_1608_05497/UnscentedTransform.lean) (`problem_statement.tex`,
  `Proposed_Strategy.tex`, `richardson.tex`): Julier–Uhlmann sigma-point weights
  (`ukfWeight`, `sum_ukfWeight`), Cholesky perturbations and exact mean/covariance recovery
  (`ukf_weightedMean_eq`, `ukf_weightedCov_eq`), unscented Kalman update operators compatible with
  linear Kalman recursions (`utInnovCov_linear`, `utKalmanGain_linear`), classical RK4 integrators
  (`rk4Step`, `rk4MultiStep`), first-order SPUKF propagation (`spukfApproxPoint`,
  `spukfSigmaPoints`), and two-stage multi-dimensional Richardson extrapolation
  (`richardsonN1`, `richardsonN2`, `richardsonExtrap`, `espukfSigmaPoints`).
* [ExactErrorDecomposition.lean](Papers/arxiv_1608_05497/ExactErrorDecomposition.lean) (`Proposed_Strategy.tex`): exact
  perturbation identities for predicted mean (`meanError_eq_weightedMean`,
  `utMean_sub_spukfMean_eq`), predicted covariance and cross-covariance (`weightedCrossCov_eq_add`,
  `ukf_weightedCov_eq_split`), innovation covariance (`utInnovCov_eq_add`), Kalman gain inversion
  perturbation (`inv_add_eq_sub_mul_inv`, `utKalmanGain_eq_add`), posterior state (`utPostMean_eq_add`),
  and posterior covariance (`utPostCov_eq_add`).
* [AsymptoticAccuracy.lean](Papers/arxiv_1608_05497/AsymptoticAccuracy.lean) (`Proposed_Strategy.tex`, `richardson.tex`):
  pointwise Taylor error bounds `spukfApproxPoint_sub_isBigO` ($O(\|\bm{v}\|^2)$) and
  `richardsonExtrap_sub_isBigO` ($O(\|\bm{v}\|^3)$), general $O(|\varepsilon|^p)$ propagation lemmas
  for means, cross-covariances, $C^1$ measurements, matrix inverses, Kalman gains, and posterior
  states/covariances, and end-to-end theorems `spukf_mean_and_predCov_error_isBigO`,
  `espukf_mean_and_predCov_error_isBigO`, `spukf_postError_isBigO` ($O(\varepsilon^2)$), and
  `espukf_postError_isBigO` ($O(\varepsilon^3)$).
* [ComplexityAnalysis.lean](Papers/arxiv_1608_05497/ComplexityAnalysis.lean) (`complexity.tex`): FLOP-time bounds for RK4,
  finite-difference Jacobians, eigendecomposition matrix exponentials, UKF, SPUKF, and ESPUKF
  (`tUKF_le`, `tSP_le`, `tN2_le`, `tESP_le_tight`, `tESP_le`), exact worst-case efficiency reduction
  identities (`efficiencyReduction_maxTimeSP_eq`, `efficiencyReduction_maxTimeESP_eq`),
  crossover-dimension characterizations (`maxTimeSP_lt_maxTimeUKF_iff`,
  `maxTimeESP_lt_maxTimeUKF_iff`), and existence, uniqueness, and strict comparison of the positive
  real crossover dimensions (`existsUnique_pos_root_crossoverPolySP`,
  `existsUnique_pos_root_crossoverPolyESP`, `pos_root_crossoverPolyESP_lt_SP`).
* [ApplicationsAndErrata.lean](Papers/arxiv_1608_05497/ApplicationsAndErrata.lean) (`Representative_case_study.tex`,
  `satnav.tex`, `Proposed_Strategy.tex`, `complexity.tex`): 3-dimensional ballistic re-entry
  tracking dynamics and scalar radar slant-range measurement model (`reentryDrift`, `radarRange`,
  `reentryInitCov_posDef`, `contDiff_reentryDrift`, `contDiffAt_radarRange`, `contDiff_radarRange`),
  8-dimensional LEO multi-GNSS (GPS/Galileo) orbital and clock-bias dynamics (`leoSatelliteDrift`,
  `gnssPseudorange`, `gnssPseudorangeGal`, `contDiff_leoSatelliteDrift`,
  `contDiffAt_gnssPseudorange`, `contDiffAt_gnssPseudorangeGal`), and verified counterexamples to
  two printed equations in the compiled source (`erratum_eq_K_KSP_counterexample`,
  `erratum_eq_C_ESP_counterexample`).

## Verification Scope

All analytical results, asymptotic error theorems, complexity bounds, crossover-root uniqueness
theorems, case-study regularity proofs, and formalization-note counterexamples in the compiled paper
are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Numerical simulation trajectories, Monte Carlo RMSE plots, and wall-clock benchmark
timing figures (`Figures/*.eps` in Section V and Section VI) are non-theorem empirical simulations
and are not asserted as axioms or wrappers.

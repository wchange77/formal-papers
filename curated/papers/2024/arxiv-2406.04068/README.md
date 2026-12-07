# Reassessing How to Compare and Improve the Calibration of Machine Learning Models (`arXiv:2406.04068v1`)

## Source & Attribution

- **Title**: *Reassessing How to Compare and Improve the Calibration of Machine Learning Models*
- **Author(s)**: Muthu Chidambaram, Rong Ge
- **Copyright**: Copyright © 2024 Muthu Chidambaram, Rong Ge (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.04068 (`arXiv:2406.04068v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2406.04068v1` (compiled source `iclr2025_conference.tex`).
- **Namespace**: All paper declarations live inside `namespace Papers.arxiv_2406_04068` and are exported via [`Papers/arxiv_2406_04068.lean`](Papers/arxiv_2406_04068/).
- **Scope notes**:
  - Empirical experiments, benchmark tables, and calibration-sharpness visualizations in Section 3 (Table 1), Section 5, and Appendices D–H contain no mathematical theorem statements and are omitted.
  - Appendix C's restated kernel-regression prerequisite (`theoremdevroye`) requires two mathematical refinements for dimension $d \ge 2$ and support regularity (documented with Lean counterexamples and repairs in [Formalization Notes](#formalization-notes)). The paper's main consistency results (`consistthm` and `consistencyprop`) apply in dimension $d = 1$ on compact nondegenerate interval confidence supports, where both repaired conditions hold automatically.

## Module Inventory

| Source Section / Result | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 2–3 (`calcondition`, `confcal`, `ecedef`, `trivialcal`) | [`Defs.lean`](Papers/arxiv_2406_04068/Defs.lean) | `simplexSet`, `condProbVec`, `IsFullCalibrated`, `IsConfCalibrated`, `confLqECE`, `ece`, `fullLqECE`, `IsProperScoringRule`, `constPredictor_isFullCalibrated`, `mrrConfidence`, `mrr_isConfCalibrated`, `mrr_ece_eq_zero` |
| Section 4, Appendix A (`bregmandecomp`, `resolution`, `lossub`, `lpece`) | [`BregmanCalibration.lean`](Papers/arxiv_2406_04068/BregmanCalibration.lean) | `bregmanDivergence_decomp`, `bregmanDivergence_decomp_simplex`, `resolution`, `lossub`, `symmetric_bregmanDivergence_iff_const_hessian`, `lpece` |
| Section 4.1, Appendix B (`counterex`) | [`AlwaysWrong.lean`](Papers/arxiv_2406_04068/AlwaysWrong.lean) | `alwaysWrongPredictor`, `counterex_exact`, `counterex`, `counterex_nonvacuous` |
| Section 4.1–4.2, Appendices B–C (`confbreglb`, `rhononneg`) | [`ConfidenceCalibration.lean`](Papers/arxiv_2406_04068/ConfidenceCalibration.lean) | `condExp_accuracyIndicator_eq_condExp_condProbVec`, `confbreglb`, `confbreglb_of_contDiff`, `pointwiseSharpnessGap`, `rhononneg_ae`, `rhononneg` |
| Section 4.1, Appendix B (`klbound`) | [`KLCalibrationBound.lean`](Papers/arxiv_2406_04068/KLCalibrationBound.lean) | `klPotential`, `binaryEntropyPotential`, `bregmanDivergence_binaryEntropyPotential_le_klPotential`, `klbound_ennreal`, `klbound_interior`, `klbound_bounded_interior` |
| Appendix C (`kernelassumpt`, `distassumpt`, VC & shell geometry) | [`KernelVC.lean`](Papers/arxiv_2406_04068/KernelVC.lean) | `allBalls`, `ratClosedBalls`, `hasVCDimLe_allBalls`, `prodSetFamily`, `hasVCDimLe_prodSetFamily`, `volume_closedBall_diff_le`, `IsPaperKernel`, `IsRepairedKernel`, `IsPaperDist`, `IsAhlforsRegularDist` |
| Appendix C (denominator positivity & uniform bias) | [`KernelRegressionDenom.lean`](Papers/arxiv_2406_04068/KernelRegressionDenom.lean) | `kernelRegDenom`, `kernelRegEstimator`, `euclidean1DEquiv`, `isAhlforsRegularDist_of_interval`, `eventually_denom_ge_of_ahlfors`, `bias_sup_tendsto_zero` |
| Appendix C (superlevel sets & VC slab transfer) | [`KernelBallTransfer.lean`](Papers/arxiv_2406_04068/KernelBallTransfer.lean) | `superlevelSet_antitone_radial`, `errMap`, `integral_indicator_mul_snd_errMap_eq_zero`, `uniform_ball_slab_transfer` |
| Appendix C (repaired `theoremdevroye`) | [`KernelRegressionUniform.lean`](Papers/arxiv_2406_04068/KernelRegressionUniform.lean) | `theoremdevroye_repaired`, `kernelRegEstimator1D`, `IsPaperKernel1D`, `IsPaperDist1D`, `theoremdevroye_interval_real` |
| Section 4.2, Appendix C (`consistthm`, `consistencyprop`) | [`KernelConsistency.lean`](Papers/arxiv_2406_04068/KernelConsistency.lean) | `pluginBregmanECE`, `tendsto_ae_pluginBregmanECE`, `consistthm`, `consistthm_of_contDiff`, `consistthm_brier`, `consistthm_kl_bounded_interior`, `consistencyprop` |
| Appendix C (`theoremdevroye` $d \ge 2$ note) | [`KernelDimCounterexample.lean`](Papers/arxiv_2406_04068/KernelDimCounterexample.lean) | `dimCeK`, `dimCeP`, `dimCeSigma`, `dimCe_essSup_eventually_ge`, `dimCe_fails_convergence` |
| Appendix C (`theoremdevroye` support-geometry note) | [`KernelSupportCounterexample.lean`](Papers/arxiv_2406_04068/KernelSupportCounterexample.lean) | `suppCeK`, `suppCeP`, `suppCeSigma`, `suppCe_essSup_eventually_ge`, `suppCe_fails_convergence` |

## Formalization Notes

All formalization items below refer to the compiled source of Muthu Chidambaram and Rong Ge,
*"Reassessing How to Compare and Improve the Calibration of Machine Learning Models"*
(`arXiv:2406.04068v1`, `iclr2025_conference.tex`).

### 1. Dimension dependence in the kernel tail condition (`Assumption \ref{kernelassumpt}` / `Theorem \ref{theoremdevroye}`)

- **Source location**: `iclr2025_conference.tex`, lines 514–539 (Appendix C).
- **Discrepancy**: Condition (3) of `Assumption \ref{kernelassumpt}` states only $\lim_{u \to \infty} u L(u) = 0$ independently of the dimension $d$, and `Theorem \ref{theoremdevroye}` asserts that under `Assumption \ref{kernelassumpt}`, `Assumption \ref{distassumpt}`, $\sigma_n \to 0$, and $n \sigma_n^{2d} / \log n \to \infty$,
  $$\operatorname{ess\,sup}_{x \in \operatorname{supp}(\pi_X)} \bigl|\hat{m}_{\sigma_n}(x) - \mathbb{E}[Y \mid X = x]\bigr| \to 0 \quad \text{a.s.}$$
  For $d \ge 2$, the tail decay $u L(u) \to 0$ is strictly weaker than the $d$-dimensional requirement $\lim_{u \to \infty} u^d L(u) = 0$ (which coincides with $u L(u) \to 0$ only when $d = 1$, the case used in `Theorem \ref{consistthm}`). Without $u^d L(u) \to 0$, distant sample points can contribute tail weight comparable to or larger than the local mass in a $d$-dimensional ball of radius $\sigma_n$.
- **Lean counterexample**: In [`KernelDimCounterexample.lean`](Papers/arxiv_2406_04068/KernelDimCounterexample.lean) (`dimCe_fails_convergence`), taking $d = 2$, $L(u) = (1 + \max(u, 0))^{-3/2}$ (`dimCeK`), bandwidth $\sigma_n = (n + 1)^{-1/5}$ (`dimCeSigma`), uniform covariate law $X \sim \mathrm{Unif}(\overline{B}(0, 2))$ (`dimCePX`), and noiseless target $Y = \|X\|$ (`dimCeP`), we prove:
  - all stated conditions hold: `IsPaperKernel 2 dimCeK`, `IsAhlforsRegularDist 2 dimCeP` (hence `IsPaperDist 2 dimCeP`), $0 < \sigma_n$, $\sigma_n \to 0$, and $n \sigma_n^4 / \log n \to \infty$;
  - almost surely for all sufficiently large $n$, the essential supremum error satisfies `1 / 1280 ≤ essSup ...` (`dimCe_essSup_eventually_ge`) and fails to converge to $0$ (`dimCe_not_tendsto_zero`).
- **Repair**: Strengthen condition (3) of `IsPaperKernel` to `IsRepairedKernel d K` ($\lim_{u \to \infty} u^d L(u) = 0$ in [`KernelVC.lean`](Papers/arxiv_2406_04068/KernelVC.lean), equivalent to `IsPaperKernel 1` via `isRepairedKernel_one_iff_isPaperKernel`), combined with local geometric regularity of the support below (`theoremdevroye_repaired` in [`KernelRegressionUniform.lean`](Papers/arxiv_2406_04068/KernelRegressionUniform.lean)). Note that `consistthm` and `consistencyprop` apply in $d = 1$, where $u L(u) \to 0$ and $u^d L(u) \to 0$ are identical.

### 2. Local geometric regularity of the support (`Assumption \ref{distassumpt}` / `Theorem \ref{theoremdevroye}`)

- **Source location**: `iclr2025_conference.tex`, lines 524–539 (Appendix C).
- **Discrepancy**: `Assumption \ref{distassumpt}` assumes only that $X$ has compact support $\operatorname{supp}(\pi_X)$ and a Lebesgue density bounded away from $0$ on $\operatorname{supp}(\pi_X)$, with $|Y - \mathbb{E}[Y \mid X]|$ bounded a.s. and $\mathbb{E}[Y \mid X = \cdot]$ continuous and bounded on $\operatorname{supp}(\pi_X)$. Even in dimension $d = 1$ (where $u^d L(u) \to 0$ holds), compact support with positive density on the support does not prevent $\operatorname{supp}(\pi_X)$ from containing thin accumulating islands whose local probability mass in radius $\sim \sigma_n$ is negligible compared to nonlocal kernel tail contributions from distant bulk regions when $K$ is not compactly supported.
- **Lean counterexample**: In [`KernelSupportCounterexample.lean`](Papers/arxiv_2406_04068/KernelSupportCounterexample.lean) (`suppCe_fails_convergence`), taking $d = 1$, $L(u) = (1 + \max(u, 0))^{-2}$ (`suppCeK`), bandwidth $\sigma_n = (n + 1)^{-1/4}$ (`suppCeSigma`), uniform covariate law on the compact set
  $$S = [0, 1/2] \cup \{1\} \cup \bigcup_{k \ge 30} \bigl[1 - 2^{-k},\, 1 - 2^{-k} + 2^{-k^2}\bigr]$$
  (`suppCeRealSet`, `suppCePX`), and noiseless target $Y = X_0$ (`suppCeP`), we prove:
  - all stated conditions hold: `IsRepairedKernel 1 suppCeK` (`IsPaperKernel 1 suppCeK`), `IsPaperDist 1 suppCeP` (with compact support $\operatorname{supp}(\pi_X) = S$, density $\ge 1$ on $S$, continuous bounded regression function, and zero noise), $0 < \sigma_n$, $\sigma_n \to 0$, and $n \sigma_n^2 / \log n \to \infty$;
  - almost surely for all sufficiently large $n$, the essential supremum error stays at least `1 / 8` (`suppCe_essSup_eventually_ge`) and fails to converge to $0$ (`suppCe_not_tendsto_zero`).
- **Repair**: Supplement `IsPaperDist d P` with local volume regularity `IsAhlforsRegularDist d P` (requiring $c_1 r^d \le \operatorname{vol}(\operatorname{supp}(\pi_X) \cap \overline{B}(x, r))$ for $x \in \operatorname{supp}(\pi_X)$ and $r \in (0, r_0]$; [`KernelVC.lean`](Papers/arxiv_2406_04068/KernelVC.lean)), under which uniform and `essSup` convergence holds in all $d \ge 1$ (`theoremdevroye_repaired` in [`KernelRegressionUniform.lean`](Papers/arxiv_2406_04068/KernelRegressionUniform.lean)). For $d = 1$ distributions supported on a nondegenerate compact interval $[a, b]$ ($a < b$), `IsAhlforsRegularDist 1 P` holds automatically (`isAhlforsRegularDist_of_interval` in [`KernelRegressionDenom.lean`](Papers/arxiv_2406_04068/KernelRegressionDenom.lean)), yielding `theoremdevroye_interval_real` and preserving `consistthm` and `consistencyprop` in [`KernelConsistency.lean`](Papers/arxiv_2406_04068/KernelConsistency.lean).

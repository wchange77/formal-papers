# Formalization of `arXiv:2108.10411v1`: *StreaMRAK a Streaming Multi-Resolution Adaptive Kernel Algorithm*

## Source & Attribution

- **Title**: *StreaMRAK a Streaming Multi-Resolution Adaptive Kernel Algorithm*
- **Author(s)**: Andreas Oslandsbotn, Zeljko Kereta, Valeriya Naumova, Yoav Freund, Alexander Cloninger
- **Copyright**: Copyright © 2021 Andreas Oslandsbotn, Zeljko Kereta, Valeriya Naumova, Yoav Freund, Alexander Cloninger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.10411 (`arXiv:2108.10411v1`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation (see [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This directory formalizes the mathematical definitions, algorithms, data structures, complexity bounds, Laplacian-pyramid kernel ridge regression (LP-KRR) spectral convergence theory, and experimental benchmark formulations in `arXiv:2108.10411v1` (`manuscript.tex` and `Appendix.tex`).

- **Wendland Gaussian stability bound**: Wendland's separation-distance Gaussian minimum-eigenvalue lower bound (`RadialBasis.wendland_gaussian_minEigenvalue_bound`, Wendland, *Scattered Data Approximation*, 2004, Theorem 12.3 & Corollary 12.4) is proved unconditionally under standard Lean axioms in `PaperLib.NumericalAnalysis.ScatteredData.GaussianStability` and `PaperLib.NumericalAnalysis.ScatteredData.RadialPolynomialWindow` and applied in [`ConvergenceRates.lean`](Papers/arxiv_2108_10411/ConvergenceRates.lean) (`lp_krr_wendland_rate_bound`) to obtain Theorem 5.5.
- **Deterministic and expected-value specifications**: Empirical runtime and mean-squared-error tables (Tables 1–4) and stochastic streaming sample-path simulations are represented via their deterministic and expected-value mathematical specifications rather than numerical runs.
- **Module overview**:
  1. [`DoublingDimension.lean`](Papers/arxiv_2108_10411/DoublingDimension.lean): Local $(r/2)$-ball covering numbers $\kappa(\mathcal{A}, \mathbf{x}, r)$, point and range doubling dimensions $\mathrm{ddim}(\mathcal{A}, r)$ and $\mathrm{ddim}(\mathcal{A}, \mathcal{I})$, special-case bounds for large radii, ambient $\mathbb{R}^D$, and sub-separation radii, Euclidean volume-packing cardinality bounds for separated sets in balls (Lemmas C.1 and C.5, together with the 1D $\mathcal{F}(p) = 1$ counterexample `lemma_c1_counterexample_dim_one`), and a concrete $2$-dimensional square benchmark.
  2. [`DampedCoverTree.lean`](Papers/arxiv_2108_10411/DampedCoverTree.lean): Dyadic radii $r_l = 2^{-l} r_0$, Lebesgue volume covering fractions $\mathcal{F}(p)$, the Damped Cover Tree (DCT) data structure with its covering `(I1)`, separation `(I2)`, and damping `(I3)` invariants, the exponential running-average covering-fraction estimator and its finite-sum expansion (Appendix B.1), the Bernoulli separation-relaxation probability, candidate landmarks and landmark sets, level covering fractions, and a multi-level non-vacuity witness.
  3. [`DampedCoverTreeInsertion.lean`](Papers/arxiv_2108_10411/DampedCoverTreeInsertion.lean): Single-level and top-down invariant-preserving DCT insertion (`CanInsertChild`, `insertChildAt`, `insertDescend`, Algorithm A.1), covering-fraction update step (`updateCoverFraction`, Algorithm A.3), and concrete multi-level insertion non-vacuity witnesses (`rootOnlyTree`, `witnessTree_insertDescend_right`, `witnessTree_insertChildAt_grandchild_maxLevel`).
  4. [`KernelPyramid.lean`](Papers/arxiv_2108_10411/KernelPyramid.lean): Multi-scale dyadic Gaussian kernels $k^{(l)}(\mathbf{x}, \mathbf{y}) = \exp(-\|\mathbf{x} - \mathbf{y}\|^2 / (2 r_l^2))$ and strict positive definiteness on $\mathbb{R}^D$, KRR Gram and regularized systems with Kolmogorov RKHS variational equivalence (Appendix B.2), FALKON Nyström subspace regression, congruence preconditioning, and exact rank-$t$ streaming updates, recursive KRR-LP and FALKON-LP estimators, the sufficient-training-points stabilization criterion (Definition 4.1), and a concrete two-level witness on $\mathbb{R}^2$.
  5. [`Convergence.lean`](Papers/arxiv_2108_10411/Convergence.lean): Spectral convergence analysis of LP-KRR (Section 5.3 Eq. (5.3), Theorem 5.4, Corollary 5.6, and Appendix C.1 & C.3), including the exact residual recurrence (`lpApprox_error_succ_eq_mat_mulVec`), product contraction (`lp_krr_convergence`, `lp_krr_convergence_of_minEigenvalue_le`), spectrally band-limited subspace contraction (`bandLimited_step_norm_le`, `bandLimited_lpResidual_norm_le`), and Lean counterexamples for the Eq. (5.3)/Theorem 5.4 and Corollary 5.6 discrepancies.
  6. [`ConvergenceRates.lean`](Papers/arxiv_2108_10411/ConvergenceRates.lean): Two-regime LP-KRR convergence rate bounds (Section 5.3 Theorem 5.5 and Appendix C.2), including the dyadic Wendland constants and specialization (`wendlandLevelC1`, `wendlandLevelC2`, `wendlandLevelBound`, `wendland_bound_level_eq`, `lp_krr_wendland_rate_bound`), a fortiori constants and optimal resolution levels (`wendlandOptimalLevel_eq`, `wendlandAFortioriOptimalLevel_eq`, `wendlandLevelBound_le_optimalLevel`, `wendlandLevelBound_strictMonoOn_optimalLevel`), Hermitian Gershgorin eigenvalue localization (`hermitian_gershgorin_eigenvalue_bound`), Gaussian off-diagonal annulus sum (`gaussian_offDiag_sum_lt`), sharp large-level Gershgorin rate bound (`lp_krr_gershgorin_rate_bound`), and counterexamples to the un-halved exponent and low-threshold denominator in Eq. (5.5).
  7. [`Analysis.lean`](Papers/arxiv_2108_10411/Analysis.lean): End-to-end `StreaMRAKPyramid` assembly and non-vacuity witness (`StreaMRAKPyramid`, `witnessPyramid`, `witnessPyramid_wellFormed_and_posDef`, Section 4 and Algorithm A.2), together with coupon-collector and harmonic stopping-time bounds for DCT node and level filling (`log_add_half_le_harmonic`, `couponCollector_expected_trials_eq`, `dct_node_trials_bounds`, `dct_level_trials_bounds`, `dct_node_trials_ambient_bounds`, `dct_node_trials_bounds_of_separated_dim_one`, `lemma_c1_coveringFraction_counterexample`, Section 5.1, Problem 1, Assumption 1, Equations (5.1)–(5.2)).
  8. [`Complexity.lean`](Papers/arxiv_2108_10411/Complexity.lean): Memory and time complexity bounds for the DCT and FALKON solver (`streamrak_memory_bound`, `dct_streamrak_memory_bound`, `dct_insertion_ops_bound`, `dct_insertion_ops_le_five_pow_mul`, `falkon_solver_ops_bound`, `multiRegion_memory_bound`, `multiRegion_insertion_ops_bound`, Section 5.2, Propositions 5.1–5.3 and partitioned-domain complexity), together with the normalized MSE and regression/double-pendulum benchmark formulations (`normalizedMse`, `targetRange`, `varSinusTarget`, `dumbbellTarget`, `doublePendulumLagrangian`, `doublePendulumKinetic_sub_potential_eq_lagrangian`, `doublePendulumCenterOfMassX`, `doublePendulumEnergy_low_lt_high`, Section 6, Equations (6.1)–(6.4)).

See [Formalization Notes](#formalization-notes) for a detailed account of the four statement discrepancies in Sections 5.1, 5.3, and Appendix C of `arXiv:2108.10411v1`, together with their formalized counterexamples and sharp repaired theorems.

## Section-to-Module Mapping

| Paper section (`arXiv:2108.10411v1`) | Source items | Lean module | Key declarations / contents |
| :--- | :--- | :--- | :--- |
| Section 1 & Section 1.1 (`manuscript.tex`, lines 6–129) | Definitions 1.1–1.2 ($\kappa(\mathcal{A}, \mathbf{x}, r)$, $\mathrm{ddim}(\mathcal{A}, r)$, $\mathrm{ddim}(\mathcal{A}, \mathcal{I})$), special cases of doubling dimension | [`DoublingDimension.lean`](Papers/arxiv_2108_10411/DoublingDimension.lean) | `IsBallCover`, `coveringNumber`, `pointDoublingDim`, `natPointDoublingDim`, `rangeDoublingDim`, `pointDoublingDim_eq_zero_of_large_radius`, `pointDoublingDim_le_ambient_mul_logb_five`, `rangeDoublingDim_eq_zero_of_lt_min_dist` |
| Section 1.1 & Section 6.3 (`manuscript.tex`, lines 63–72, 749–793) | Double-pendulum state space, Lagrangian Eq. (6.4), low/high energy initializations, center of mass $\overline{M}_x(\mathbf{s}_t)$ | [`Complexity.lean`](Papers/arxiv_2108_10411/Complexity.lean) | `doublePendulumPos1`, `doublePendulumPos2`, `doublePendulumKinetic`, `doublePendulumPotential`, `doublePendulumLagrangian`, `doublePendulumKinetic_sub_potential_eq_lagrangian`, `doublePendulumCenterOfMassX`, `doublePendulumLowEnergyInit`, `doublePendulumHighEnergyInit`, `doublePendulumEnergy_low_lt_high` |
| Section 2 (`manuscript.tex`, lines 137–241) & Appendix B.2 (`Appendix.tex`, lines 119–137) | KRR Eq. (2.1) & RKHS equivalence, FALKON Eqs. (2.2)–(2.3), streaming updates Eqs. (2.4)–(2.5), LP Eqs. (2.6)–(2.10), Gaussian kernel Remark 2.1 | [`KernelPyramid.lean`](Papers/arxiv_2108_10411/KernelPyramid.lean) | `gaussianLevelKernel`, `krrKernelMatrix`, `krrLinearSystemMatrix`, `krrEstimator_kolmogorov_eq_krrEval`, `falkonSystemMatrix`, `falkon_normal_eq_iff_isMinOn`, `falkon_precond_iff`, `crossKernelMatrix_transpose_mul_append_apply`, `falkonRhs_append_apply`, `lpApprox`, `lpResidual`, `falkonLpApprox`, `falkonLpResidual` |
| Section 3 (`manuscript.tex`, lines 248–401) & Appendix B.1 (`Appendix.tex`, lines 104–116) | Dyadic radii $r_l = 2^{-l} r_0$, Definition 3.1 ($\mathcal{F}(p)$), invariants `(I1)`–`(I3)`, Eqs. (3.1)–(3.4), Definition 3.3 (landmarks) | [`DampedCoverTree.lean`](Papers/arxiv_2108_10411/DampedCoverTree.lean) | `levelRadius`, `coveringFraction`, `DampedCoverTree`, `DampedCoverTree.HasCoveringInvariant`, `DampedCoverTree.HasSeparationInvariant`, `DampedCoverTree.HasDampingInvariant`, `DampedCoverTree.IsWellFormed`, `cfEstimator`, `cfEstimator_eq_sum`, `bernoulliFailProb`, `DampedCoverTree.candidateLandmarks`, `DampedCoverTree.IsLandmarkSet`, `witnessTree` |
| Section 3.1 (`manuscript.tex`, lines 315–345) & Appendix A (`Appendix.tex`, lines 21–45, 69–79) | DCT sequential insertion Algorithms A.1 & A.3, invariant preservation, running-average update | [`DampedCoverTreeInsertion.lean`](Papers/arxiv_2108_10411/DampedCoverTreeInsertion.lean) | `DampedCoverTree.CanInsertChild`, `DampedCoverTree.insertChildAt`, `DampedCoverTree.insertChildAt_isWellFormed`, `DampedCoverTree.insertDescend`, `DampedCoverTree.insertDescend_isWellFormed`, `updateCoverFraction`, `rootOnlyTree`, `witnessTree_insertDescend_right`, `witnessTree_insertChildAt_grandchild_maxLevel` |
| Section 4 (`manuscript.tex`, lines 407–443) & Appendix A (`Appendix.tex`, lines 47–67) | Eq. (4.1) landmark kernel matrix, Definition 4.1 (sufficient training points), three-thread StreaMRAK workflow & Algorithm A.2 | [`KernelPyramid.lean`](Papers/arxiv_2108_10411/KernelPyramid.lean), [`Analysis.lean`](Papers/arxiv_2108_10411/Analysis.lean) | `IsSufficientTrainingPoints`, `isSufficientTrainingPoints_of_streaming_step`, `kernelPyramid_finTwo_witness` (`KernelPyramid.lean`); `StreaMRAKPyramid`, `StreaMRAKPyramid.predict`, `StreaMRAKPyramid.landmarks_separated`, `StreaMRAKPyramid.landmarkKernelMatrix_posDef`, `StreaMRAKPyramid.falkonSystemMatrix_posDef`, `witnessPyramid` (`Analysis.lean`) |
| Section 5.1 (`manuscript.tex`, lines 454–511) | Problem 1, Assumption 1, coupon-collector harmonic stopping-time bounds Eqs. (5.1)–(5.2) | [`Analysis.lean`](Papers/arxiv_2108_10411/Analysis.lean) | `log_add_half_le_harmonic`, `couponCollector_expected_trials_eq`, `dct_node_trials_bounds`, `dct_node_couponCollector_bounds`, `dct_level_trials_bounds`, `dct_level_couponCollector_bounds`, `dct_node_trials_ambient_bounds`, `dct_node_trials_bounds_of_separated_dim_one`, `lemma_c1_coveringFraction_counterexample` |
| Section 5.2 (`manuscript.tex`, lines 513–570) | Proposition 5.1 (memory $\mathcal{O}(\sum_{l=0}^L c_d^l)$), Proposition 5.2 (DCT insertion $\mathcal{O}(c_d L)$), Proposition 5.3 (solver $\mathcal{O}(\delta_3 m^{(l)} + (m^{(l)})^3)$), partitioned-domain bounds | [`Complexity.lean`](Papers/arxiv_2108_10411/Complexity.lean) | `dctNodeMemory`, `falkonLevelMemory`, `streamrak_memory_bound`, `dct_streamrak_memory_bound`, `dct_insertion_ops_bound`, `dct_children_card_le_five_pow`, `dct_insertion_ops_le_five_pow_mul`, `falkonSolverOps`, `falkon_solver_ops_bound`, `multiRegion_memory_bound`, `multiRegion_insertion_ops_bound` |
| Section 5.3 (`manuscript.tex`, lines 572–593, 625–628) & Appendix C.1, C.3 (`Appendix.tex`, lines 166–213, 339–342) | Eq. (5.3), Lemma C.2, Theorem 5.4, Corollary 5.6 | [`Convergence.lean`](Papers/arxiv_2108_10411/Convergence.lean) | `lpApprox_error_succ_eq_mat_mulVec`, `lp_krr_convergence`, `lp_krr_convergence_of_minEigenvalue_le`, `bandLimited_step_norm_le`, `bandLimited_lpResidual_norm_le`, and Section 5.3 counterexamples |
| Section 5.3 (`manuscript.tex`, lines 594–624) & Appendix C.2 (`Appendix.tex`, lines 214–338) | Theorem 5.5 Eqs. (5.4)–(5.5), Remark C.3, Corollary C.4 | [`ConvergenceRates.lean`](Papers/arxiv_2108_10411/ConvergenceRates.lean) | `wendlandLevelBound`, `wendland_bound_level_eq`, `lp_krr_wendland_rate_bound`, `wendlandOptimalLevel_eq`, `wendlandAFortioriOptimalLevel_eq`, `wendlandLevelBound_le_optimalLevel`, `wendlandLevelBound_strictMonoOn_optimalLevel`, `hermitian_gershgorin_eigenvalue_bound`, `gaussian_offDiag_sum_lt`, `lp_krr_gershgorin_rate_bound`, and Eq. (5.5) counterexamples |
| Section 6 (`manuscript.tex`, lines 635–793) | Normalized MSE Eq. (6.1), multi-resolution benchmark Eq. (6.2) (§6.1), dumbbell $C^1$ benchmark Eq. (6.3) (§6.2), double pendulum (§6.3) | [`Complexity.lean`](Papers/arxiv_2108_10411/Complexity.lean) | `normalizedMse`, `targetRange`, `varSinusTarget`, `varSinusTarget_abs_le_one`, `dumbbellTarget`, `dumbbellTarget_eq_one_outside`, `doublePendulumLagrangian`, `doublePendulumKinetic_sub_potential_eq_lagrangian`, `doublePendulumCenterOfMassX`, `doublePendulumEnergy_low_lt_high` |
| Appendix C (`Appendix.tex`, lines 157–164, 272–281) | Lemma C.1 ($2^{\mathrm{ddim}-1} \le c_d \le 5^{\mathrm{ddim}}$), Lemma C.5 (separated-set packing in balls) | [`DoublingDimension.lean`](Papers/arxiv_2108_10411/DoublingDimension.lean) | `card_le_pow_of_separated_in_ball`, `two_pow_pointDoublingDim_sub_one_le_card`, `card_le_five_pow_dim_of_half_separated_in_ball`, `card_le_five_pow_doublingDim_of_dim_le`, `card_le_five_pow_doublingDim_dim_one`, `lemma_c1_counterexample_dim_one`, `squareFinset_bounds` |

## Verification

From the repository root, build all eight `Papers.arxiv_2108_10411.*` submodules with:

```bash
lake build --no-ansi -q \
  Papers.arxiv_2108_10411.DoublingDimension \
  Papers.arxiv_2108_10411.DampedCoverTree \
  Papers.arxiv_2108_10411.DampedCoverTreeInsertion \
  Papers.arxiv_2108_10411.KernelPyramid \
  Papers.arxiv_2108_10411.Convergence \
  Papers.arxiv_2108_10411.ConvergenceRates \
  Papers.arxiv_2108_10411.Analysis \
  Papers.arxiv_2108_10411.Complexity
```

## Formalization Notes

This section records four mathematical statement discrepancies identified in the compiled LaTeX source of Andreas Oslandsbotn, Željko Kereta, Valeriya Naumova, Yoav Freund, and Alexander Cloninger, *StreaMRAK a Streaming Multi-Resolution Adaptive Kernel Algorithm*, `arXiv:2108.10411v1` (`manuscript.tex` and `Appendix.tex`), together with the Lean 4 counterexamples and sharp repaired theorems formalized in [`Papers/arxiv_2108_10411/DoublingDimension.lean`](Papers/arxiv_2108_10411/DoublingDimension.lean), [`Papers/arxiv_2108_10411/Analysis.lean`](Papers/arxiv_2108_10411/Analysis.lean), [`Papers/arxiv_2108_10411/Convergence.lean`](Papers/arxiv_2108_10411/Convergence.lean), and [`Papers/arxiv_2108_10411/ConvergenceRates.lean`](Papers/arxiv_2108_10411/ConvergenceRates.lean).

---

### 1. Off-by-One Level Index in the LP Residual Recurrence and Product Bound

### Compiled source location (`arXiv:2108.10411v1`)

- `manuscript.tex`, Section 5.3, Eq. (5.3) (line 579) and Theorem 5.4 (line 586).
- `Appendix.tex`, Appendix C.1, lines 194 and 199; see also Lemma C.2 (lines 166–188).

### Compiled source statement

With $\mathbf{P}_{nn}^{(l)} := \mathbf{K}_{nn}^{(l)}(\mathbf{K}_{nn}^{(l)} + \lambda n \mathbf{I})^{-1}$, Eq. (5.3) states

$$\widehat{f}^{(l+1)}([\mathbf{x}_n]) - f([\mathbf{x}_n]) = (\mathbf{I} - \mathbf{P}_{nn}^{(l)})\bigl(\widehat{f}^{(l)}([\mathbf{x}_n]) - f([\mathbf{x}_n])\bigr),$$

and Theorem 5.4 states that for $L > 0$,

$$\|\widehat{f}^{(L+1)}([\mathbf{x}_n]) - f([\mathbf{x}_n])\| \le \prod_{l=0}^L (1 - \varepsilon(l)) \|\widehat{f}^{(0)}([\mathbf{x}_n]) - f([\mathbf{x}_n])\|, \quad \text{where} \quad \varepsilon(l) = \frac{\sigma_{l,n}}{n\lambda + \sigma_{l,n}}.$$

### Explanation

In Section 2.2 (`manuscript.tex`, Eq. (2.9), line 220), the residual vector used to fit level $l \ge 1$ is defined as $\mathbf{d}^{(l)} = \mathbf{y} - \widehat{f}^{(l-1)}([\mathbf{x}_n])$ (with $\mathbf{d}^{(0)} = \mathbf{y}$). In the noiseless setting $\mathbf{y} = f([\mathbf{x}_n])$, one therefore has

$$\mathbf{d}^{(l+1)} = f([\mathbf{x}_n]) - \widehat{f}^{(l)}([\mathbf{x}_n]),$$

which is the discrepancy of $\widehat{f}^{(l)}$ *before* adding the level-$(l+1)$ correction $s^{(l+1)}([\mathbf{x}_n]) = \mathbf{P}_{nn}^{(l+1)} \mathbf{d}^{(l+1)}$, rather than $f([\mathbf{x}_n]) - \widehat{f}^{(l+1)}([\mathbf{x}_n])$ as written in `Appendix.tex` line 194. Since $\widehat{f}^{(l+1)} = \widehat{f}^{(l)} + s^{(l+1)}$, advancing from $\widehat{f}^{(l)}$ to $\widehat{f}^{(l+1)}$ applies $\mathbf{I} - \mathbf{P}_{nn}^{(l+1)}$ rather than $\mathbf{I} - \mathbf{P}_{nn}^{(l)}$:

$$\widehat{f}^{(l+1)}([\mathbf{x}_n]) - f([\mathbf{x}_n]) = (\mathbf{I} - \mathbf{P}_{nn}^{(l+1)})\bigl(\widehat{f}^{(l)}([\mathbf{x}_n]) - f([\mathbf{x}_n])\bigr).$$

Iterating from $l = 0$ to $L$ yields the shifted product over levels $1, \dots, L+1$:

$$\|\widehat{f}^{(L+1)}([\mathbf{x}_n]) - f([\mathbf{x}_n])\|_2 \le \left(\prod_{l=1}^{L+1} (1 - \varepsilon(l))\right) \|\widehat{f}^{(0)}([\mathbf{x}_n]) - f([\mathbf{x}_n])\|_2,$$

and relative to $\|f([\mathbf{x}_n])\|_2$ (since $\widehat{f}^{(0)}([\mathbf{x}_n]) - f([\mathbf{x}_n]) = -(\mathbf{I} - \mathbf{P}_{nn}^{(0)})f([\mathbf{x}_n])$),

$$\|\widehat{f}^{(L+1)}([\mathbf{x}_n]) - f([\mathbf{x}_n])\|_2 \le \left(\prod_{l=0}^{L+1} (1 - \varepsilon(l))\right) \|f([\mathbf{x}_n])\|_2.$$

For general strictly positive-definite multiscale radial kernels $k^{(l)}(\mathbf{u}, \mathbf{v}) = \Phi(\|\mathbf{u} - \mathbf{v}\| / r_l)$ of Section 2.2 Eq. (2.6) (`manuscript.tex`, line 200) with $r_l = 2^{-l} r_0$ and $\Phi(0) = 1$, the smallest eigenvalue $\sigma_{l,n}$ need not be non-decreasing in $l$. In particular, for the strictly positive-definite oscillatory radial profile $\Phi(t) = \mathrm{e}^{-t^2 / 32} \cos(\frac{\pi}{2} t) \cos^2(\frac{\pi}{4} t)$ on $n = 2$ distinct points $x = (0, 1) \in \mathbb{R}^1$ with $r_0 = 1$, constant regularization $\lambda = 1 > 0$, and $L = 1 > 0$, one has $\sigma_{0,2} = \sigma_{1,2} = 1 > 1 - \mathrm{e}^{-1/2} = \sigma_{2,2} > 0$, so $1 - \varepsilon(2) > 1 - \varepsilon(0)$ and the actual error ratio $\|\widehat{f}^{(2)}([\mathbf{x}_2]) - f([\mathbf{x}_2])\|_2 / \|\widehat{f}^{(0)}([\mathbf{x}_2]) - f([\mathbf{x}_2])\|_2$ strictly exceeds the unshifted product $\prod_{l=0}^1 (1 - \varepsilon(l))$. By contrast, for Remark 2.1's Gaussian multiscale kernel $k^{(l)}(\mathbf{x}, \mathbf{y}) = \exp(-\|\mathbf{x} - \mathbf{y}\|^2 / (2 r_l^2))$ (`manuscript.tex`, lines 234–240), halving $r_l$ multiplies $\mathbf{K}_{nn}^{(l)}$ entrywise (Hadamard/Schur product) by the unit-diagonal positive-semidefinite Gaussian Gram matrix $[\exp(-3\|\mathbf{x}_i - \mathbf{x}_j\|^2 / (2 r_l^2))]_{i,j}$, so $\sigma_{l,n} \le \sigma_{l+1,n}$ holds unconditionally for all $l \in \mathbb{N}$; hence $1 - \varepsilon(L+1) \le 1 - \varepsilon(0)$, and Theorem 5.4's literal unshifted inequality $\prod_{l=0}^L (1 - \varepsilon(l))$ holds unconditionally for `gaussianLevelKernel` with constant $\lambda > 0$. (In addition, in Lemma C.2 at `Appendix.tex`, line 179, the intermediate display for $l = 1$ writes $\mathbf{K}_{nn}^{(l)}\boldsymbol{\alpha}^{(0)}$ and $(\mathbf{I} - \mathbf{K}_{nn}^{(0)})(\mathbf{K}_{nn}^{(0)} + \lambda n \mathbf{I})^{-1}\mathbf{y}$ for $\mathbf{K}_{nn}^{(0)}\boldsymbol{\alpha}^{(0)}$ and $(\mathbf{I} - \mathbf{P}_{nn}^{(0)})\mathbf{y}$, though the resulting identity $\mathbf{d}^{(l+1)} = (\mathbf{I} - \mathbf{P}_{nn}^{(l)})\mathbf{d}^{(l)}$ holds for $\mathbf{d}^{(l)} = \mathbf{y} - \widehat{f}^{(l-1)}([\mathbf{x}_n])$.)

### Counterexamples and repaired statements (`Papers/arxiv_2108_10411/Convergence.lean`)

- **Counterexamples**:
  - `lp_eq_5_3_gaussian_counterexample`: constructs an explicit `gaussianLevelKernel 1` instance on $n = 2$ distinct points $x = (0, 1) \in \mathbb{R}^1$ with $\lambda = 1$ where $\widehat{f}^{(1)}([\mathbf{x}_2]) - f([\mathbf{x}_2]) \neq (\mathbf{I} - \mathbf{P}_{nn}^{(0)})(\widehat{f}^{(0)}([\mathbf{x}_2]) - f([\mathbf{x}_2]))$.
  - `lp_thm_5_1_index_counterexample`: constructs a strictly positive-definite unit-diagonal Eq. (2.6) multiscale radial kernel (`oscillatoryRadialLevelKernel 1`, `isStrictlyPosDefKernel_oscillatoryRadialLevelKernel`) on $n = 2$ distinct points $x = (0, 1) \in \mathbb{R}^1$ with constant $\lambda = 1 > 0$ and $L = 1 > 0$ where $0 < \sigma_{2,2} < \sigma_{0,2} = \sigma_{1,2} = 1$ and $\|\widehat{f}^{(L+1)}([\mathbf{x}_2]) - f([\mathbf{x}_2])\|_2 > \bigl(\prod_{l=0}^L (1 - \varepsilon(l))\bigr)\|\widehat{f}^{(0)}([\mathbf{x}_2]) - f([\mathbf{x}_2])\|_2$.
- **Repaired and Gaussian-specialized statements**:
  - `lpApprox_error_succ_eq_mat_mulVec`: establishes the exact recurrence $\widehat{f}^{(l+1)}([\mathbf{x}_n]) - f([\mathbf{x}_n]) = (\mathbf{I} - \mathbf{P}_{nn}^{(l+1)})(\widehat{f}^{(l)}([\mathbf{x}_n]) - f([\mathbf{x}_n]))$.
  - `lp_krr_convergence`: proves both $\|\widehat{f}^{(L+1)}([\mathbf{x}_n]) - f([\mathbf{x}_n])\|_2 \le \bigl(\prod_{l=1}^{L+1} (1 - \varepsilon(l))\bigr) \|\widehat{f}^{(0)}([\mathbf{x}_n]) - f([\mathbf{x}_n])\|_2$ and $\|\widehat{f}^{(L+1)}([\mathbf{x}_n]) - f([\mathbf{x}_n])\|_2 \le \bigl(\prod_{l=0}^{L+1} (1 - \varepsilon(l))\bigr) \|f([\mathbf{x}_n])\|_2$ for arbitrary positive-semidefinite multiscale kernels.
  - `minEigenvalue_gaussianLevelKernel_mono`, `minEigenvalue_gaussianLevelKernel_le`, and `lp_krr_gaussian_convergence`: prove $\sigma_{l,n} \le \sigma_{l+1,n}$ unconditionally for `gaussianLevelKernel` via Schur-product positivity and deduce Theorem 5.4's unshifted product bound $\prod_{l=0}^L (1 - \varepsilon(l))$ unconditionally for `gaussianLevelKernel` (alongside the general conditional corollary `lp_krr_convergence_of_minEigenvalue_le`).

---

### 2. Factor-of-$1/2$ Exponent, Series Threshold, and Denominator Positivity in the Gershgorin Rate Bound

### Compiled source location (`arXiv:2108.10411v1`)

- `manuscript.tex`, Section 5.3, Theorem 5.5, Eq. (5.5) (lines 607–612).
- `Appendix.tex`, Appendix C.2, lines 264–337 (especially lines 266 and 334).

### Compiled source statement

Theorem 5.5 states that for $l > \log_2(\sqrt{D/2}(r_0/\delta))$,

$$1 - \varepsilon(l) < \left(1 + \frac{1 - 2^{1 + \frac{1}{\ln 2}(C_3 D - g(l))}}{n\lambda}\right)^{-1},$$

where $g(l) = 4^{l - \log_2(r_0/\delta)}$ and $C_3 = \ln(1 + 1/4) + 2\ln 2$.

### Explanation

Four mathematical points arise in the Appendix C.2 derivation (`Appendix.tex`, lines 264–337):

1. **Gershgorin circle inequality (`Appendix.tex`, line 266)**: Gershgorin's theorem guarantees that each eigenvalue $\sigma_{l,i}$ of $\mathbf{K}_{nn}^{(l)}$ lies in at least one closed Gershgorin disc, so
   $$|\sigma_{l,i} - [\mathbf{K}_{nn}^{(l)}]_{jj}| = |\sigma_{l,i} - 1| \le \sum_{\substack{q=1 \\ q \neq j}}^n |[\mathbf{K}_{nn}^{(l)}]_{jq}|$$
   holds for **some** row index $j \in [n]$ with **weak** inequality $\le$, rather than for all $j \in [n]$ simultaneously with strict inequality $<$ (at $n = 1$, both sides equal $0$ and strict inequality fails; for $n \ge 2$ with distinct nodes, strict inequality holds against the strictly larger annulus upper bound).
2. **Geometric series convergence threshold (`Appendix.tex`, line 306)**: Bounding $\sum_{t=0}^\infty 2^{t(D - T)} = (1 - 2^{D-T})^{-1} \le 2$ requires $2^{D-T} \le 1/2$, i.e., $T \ge D + 1$, rather than merely $T > D$ (as $T \to D^+$, the sum $(1 - 2^{D-T})^{-1}$ diverges to $+\infty$).
3. **Dropped $2^{-T/2}$ factor when simplifying $2^{T/2} C_T$ (`Appendix.tex`, lines 307–327)**: With $C_T = (T / (2e))^{T/2} = 2^{-T/2} e^{-T/2} T^{T/2}$, the factor $2^{T/2} C_T$ equals $e^{-T/2} T^{T/2} = 2^{-\frac{T}{2\ln 2}} T^{T/2}$, whereas line 309 retains $(2e)^{-T/2} = 2^{-\frac{T}{2}(1 + 1/\ln 2)}$ (citing $\exp(1) \ge 2^{1 + 1/\ln 2}$ at line 310, whereas $2^{1 + 1/\ln 2} = 2e > e$, dropping a $2^{-T/2}$ factor relative to $2^{T/2} C_T$). Minimizing $e^{-T/2} T^{T/2} (r_l / \delta)^T$ over $T$ attains its minimum at $T^{**} = (\delta / r_l)^2 = 4^{l - \log_2(r_0/\delta)} = g(l)$ (requiring $g(l) \ge D + 1$) with value $e^{-g(l)/2} = 2^{-\frac{g(l)}{2\ln 2}}$ rather than $2^{-\frac{g(l)}{\ln 2}}$. Consequently, the Gershgorin upper bound on $1 - \sigma_{l,n}$ carries the exponent $1 + \frac{1}{\ln 2}(C_3 D - g(l)/2)$ rather than $1 + \frac{1}{\ln 2}(C_3 D - g(l))$. On a two-point configuration in $\mathbb{R}$ with $r_0 = \delta = 1$, the exact smallest eigenvalue is $\sigma_{l,2} = 1 - e^{-4^l / 2} = 1 - 2^{-g(l)/(2\ln 2)}$, so $1 - \sigma_{l,2}$ decays at rate $e^{-g(l)/2}$ and violates the $e^{-g(l)}$ bound in Eq. (5.5) for all sufficiently large $l$.
4. **Denominator positivity (`Appendix.tex`, lines 330–334)**: Passing from $\sigma_{l,n} \ge 1 - \eta$ to $\frac{n\lambda}{n\lambda + \sigma_{l,n}} \le \bigl(1 + (1 - \eta)/(n\lambda)\bigr)^{-1}$ requires the denominator $1 + (1 - \eta)/(n\lambda)$ to be strictly positive (i.e., $\eta < 1 + n\lambda$, or $\eta < 1$ if $\sigma_{l,n} > 0$ is deduced from Gershgorin alone). Just above $l > \log_2(\sqrt{D/2}(r_0/\delta))$, one only has $g(l) > D/2$, for which $C_3 D - g(l) > 0$; when $n\lambda$ is sufficiently small, $1 + (1 - 2^{1 + (C_3 D - g(l))/\ln 2})/(n\lambda) < 0$, making the right-hand side of Eq. (5.5) strictly negative while $1 - \varepsilon(l) > 0$.

### Counterexamples and repaired statements (`Papers/arxiv_2108_10411/ConvergenceRates.lean`)

- **Counterexamples**:
  - `lp_thm_5_2_second_bound_counterexample_large_level`: constructs a two-point Gaussian configuration in $\mathbb{R}$ satisfying $l > \log_2(\sqrt{D/2}(r_0/\delta))$ where $1 - \sigma_{l,2} = e^{-g(l)/2}$ exceeds the $e^{-g(l)}$ decay in Eq. (5.5).
  - `lp_thm_5_2_second_bound_counterexample_neg_rhs`: shows that for $l > \log_2(\sqrt{D/2}(r_0/\delta))$ with $C_3 D - g(l)$ large relative to $n\lambda$, the right-hand side of Eq. (5.5) is negative while $1 - \varepsilon(l) > 0$.
- **Repaired statements**:
  - `hermitian_gershgorin_eigenvalue_bound`: proves that for every eigenvalue $\mu$ of a Hermitian matrix $A$, there exists a row index $j$ such that $|\mu - A_{jj}| \le \sum_{q \neq j} |A_{jq}|$.
  - `gaussian_offDiag_sum_lt`: proves the strict annulus-packing upper bound on the off-diagonal Gaussian row sum for $n \ge 2$ distinct points.
  - `lp_krr_gershgorin_rate_bound`: establishes
    $$1 - \varepsilon(l) \le \left(1 + \frac{1 - 2^{1 + \frac{1}{\ln 2}(C_3 D - g(l)/2)}}{n\lambda}\right)^{-1}$$
    under $g(l) \ge D + 1$ and the denominator-positivity condition $2^{1 + \frac{1}{\ln 2}(C_3 D - g(l)/2)} < 1 + n\lambda$ (with strict inequality $<$ for $n \ge 2$ distinct points).

---

### 3. Matrix-Level vs. Subspace-Level Contraction in the Spectrally Band-Limited Residual Bound

### Compiled source location (`arXiv:2108.10411v1`)

- `manuscript.tex`, Section 5.3, Corollary 5.6 (lines 625–627).
- `Appendix.tex`, Appendix C.3 (lines 339–341).

### Compiled source statement

Corollary 5.6 states that if the residual $\mathbf{d}^{(l)}$ at level $l$ projects non-trivially only onto eigenvectors of $\mathbf{K}_{nn}^{(l)}$ with eigenvalues $\ge \sigma_{\text{cut-off}}$, then

$$1 - \varepsilon(l) < \frac{n\lambda}{n\lambda + \sigma_{\text{cut-off}}}.$$

### Explanation

By definition (`manuscript.tex`, line 586; `Appendix.tex`, line 207), $1 - \varepsilon(l) = \|\mathbf{I} - \mathbf{P}_{nn}^{(l)}\|_2 = n\lambda / (n\lambda + \sigma_{l,n})$ is determined solely by the global minimum eigenvalue $\sigma_{l,n}$ of $\mathbf{K}_{nn}^{(l)}$ and is independent of the residual vector. Whenever $\mathbf{K}_{nn}^{(l)}$ has an eigenvalue $\sigma_{l,n} < \sigma_{\text{cut-off}}$, a residual supported entirely on eigenvectors with eigenvalues $\ge \sigma_{\text{cut-off}}$ is spectrally band-limited, yet

$$1 - \varepsilon(l) = \frac{n\lambda}{n\lambda + \sigma_{l,n}} > \frac{n\lambda}{n\lambda + \sigma_{\text{cut-off}}}.$$

Furthermore, even when $\sigma_{l,n} = \sigma_{\text{cut-off}}$, equality $1 - \varepsilon(l) = n\lambda / (n\lambda + \sigma_{\text{cut-off}})$ holds rather than strict inequality $<$. What the orthogonal spectral decomposition in Appendix C.3 establishes is a **subspace-restricted Euclidean norm contraction** on the band-limited residual vector itself: when the error vector $\widehat{f}^{(l)}([\mathbf{x}_n]) - f([\mathbf{x}_n])$ (or the residual $\mathbf{d}^{(l)}$) lies in the span of eigenvectors of $\mathbf{K}_{nn}^{(l+1)}$ (respectively $\mathbf{K}_{nn}^{(l)}$) with eigenvalues $\ge \sigma_{\text{cut-off}}$, applying $\mathbf{I} - \mathbf{P}_{nn}^{(l+1)}$ (respectively $\mathbf{I} - \mathbf{P}_{nn}^{(l)}$) contracts its Euclidean norm by at most $n\lambda / (n\lambda + \sigma_{\text{cut-off}})$:

$$\|\mathbf{d}^{(l+1)}\|_2 \le \frac{n\lambda}{n\lambda + \sigma_{\text{cut-off}}} \|\mathbf{d}^{(l)}\|_2,$$

with weak inequality $\le$ because equality is attained on $\sigma_{\text{cut-off}}$-eigenvectors and at $\mathbf{d}^{(l)} = 0$. (In Corollary 5.6's prose, $\mathbf{d}^{(l)}$ is also written as $\widehat{f}^{(l)}([\mathbf{x}_n]) - f([\mathbf{x}_n])$ rather than $\mathbf{y} - \widehat{f}^{(l-1)}([\mathbf{x}_n])$ as in Eq. (2.9), and $\sigma_{l,n} \ge \sigma_{\text{cut-off}}$ refers to the eigenvalues in the spectral support of the residual rather than the global minimum eigenvalue $\sigma_{l,n}$.)

### Counterexample and repaired statements (`Papers/arxiv_2108_10411/Convergence.lean`)

- **Counterexample**:
  - `bandLimited_corollary_counterexample`: constructs a two-point Gaussian kernel matrix with eigenvalues $1 + e^{-1/2} > 1 > 1 - e^{-1/2}$ and residual $\mathbf{d} = (1, 1)^\top$ aligned with the top eigenvector, showing that $\mathbf{d}$ is spectrally band-limited at cut-off $\sigma_{\text{cut-off}} = 1$ while $1 - \varepsilon(0) = \frac{2}{3 - e^{-1/2}} > \frac{2}{3} = \frac{n\lambda}{n\lambda + \sigma_{\text{cut-off}}}$.
- **Repaired statements**:
  - `bandLimited_step_norm_le`: proves $\|(\mathbf{I} - \mathbf{P}_{nn}^{(l)})\mathbf{v}\|_2 \le \frac{n\lambda}{n\lambda + \sigma_{\text{cut-off}}} \|\mathbf{v}\|_2$ whenever $\mathbf{v}$ is orthogonal to all eigenvectors of $\mathbf{K}_{nn}^{(l)}$ with eigenvalue $< \sigma_{\text{cut-off}}$.
  - `bandLimited_lpResidual_norm_le`: applies this subspace contraction bound directly to the Laplacian-pyramid residual and error recurrence.

---

### 4. Ambient $5^D$ vs. Doubling-Dimension $5^{\mathrm{ddim}(S, r)}$ Upper Bound in Lemma C.1 and Eq. (5.1)

### Compiled source location (`arXiv:2108.10411v1`)

- `Appendix.tex`, Appendix C, Lemma C.1 (lines 157–164).
- `manuscript.tex`, Section 5.1, line 485 and Eq. (5.1) (lines 498–501).

### Compiled source statement

For a ball $\mathcal{B}(\mathbf{x}_p, r) \subset \mathcal{X} \subset \mathbb{R}^D$ and a pairwise $\delta$-separated subset $S \subset \mathcal{B}(\mathbf{x}_p, r)$ (applied at $\delta = r/2$) with $\mathrm{dd} := \mathrm{ddim}(S, r)$ and $c_d := |S|$ when $\mathcal{F}(p) = 1$, Lemma C.1 states

$$2^{\mathrm{dd} - 1} \le c_d \le 5^{\mathrm{dd}},$$

and substituting Lemma C.1 into $\mathbb{E}[N_t \mid \text{Node } p] = c_d H_{c_d}$ in Section 5.1 yields Eq. (5.1):

$$2^{\mathrm{dd} - 1}\bigl((\mathrm{dd} - 1)\ln 2 + \tfrac{1}{2}\bigr) \le \mathbb{E}[N_t \mid \text{Node } p] \le 5^{\mathrm{dd}}(\mathrm{dd} \ln 5 + 1).$$

### Explanation

The proof of Lemma C.1 (`Appendix.tex`, line 163) derives the upper bound on $c_d$ from Lemma C.5 with $r = r_0$ and $\delta = r_0 / 2$. Because Lemma C.5 bounds $|S|$ by $(2 r / \delta + 1)^D = 5^D$ in the **ambient** dimension $D$, that argument establishes $c_d \le 5^D$ rather than $c_d \le 5^{\mathrm{ddim}(S, r)}$. Under Definition 1.1 (`manuscript.tex`, lines 39–44), $\kappa(S, \mathbf{x}, r)$ counts the minimum number of radius-$(r/2)$ balls needed to cover $S \cap \mathcal{B}(\mathbf{x}, r)$ (with centers allowed in $\mathbb{R}^D$). For $D = 1$, $\mathbf{x}_p = 0$, $r = 1$, and $S = \{-1/2, 1/2\} \subset \mathcal{B}(0, 1)$:

1. Distinct points of $S$ satisfy $|-1/2 - 1/2| = 1 > 1/2 = r/2$ (strict $(r/2)$-separation).
2. The open child balls $(-1, 0) \cup (0, 1)$ cover $(-1, 1) \setminus \{0\}$, whose complement in $\mathcal{B}(0, 1)$ is the Lebesgue-null singleton $\{0\}$, so the volume covering fraction satisfies $\mathcal{F}(p) = \mathrm{vol}(\mathcal{B}(0, 1) \cap ((-1, 0) \cup (0, 1))) / \mathrm{vol}(\mathcal{B}(0, 1)) = 1$ (and the closed radius-$1/2$ balls $[-1, 0] \cup [0, 1]$ cover $[-1, 1]$ pointwise).
3. Under closed radius-$1/2$ covering balls, the single ball $[-1/2, 1/2]$ centered at $0$ covers all of $S = \{-1/2, 1/2\}$, giving $\kappa(S, \mathbf{x}, 1) = 1$ for every $\mathbf{x} \in S$; under open radius-$1/2$ covering balls (used in `IsBallCover`), for $\mathbf{x} = \pm 1/2$ the intersection $S \cap \mathcal{B}(\pm 1/2, 1) = \{\pm 1/2\}$ is a singleton covered by $\mathcal{B}(\pm 1/2, 1/2)$, again giving $\kappa(S, \mathbf{x}, 1) = 1$ for every $\mathbf{x} \in S$.

Hence $\mathrm{dd} = \mathrm{ddim}(S, 1) = \lceil \log_2 1 \rceil = 0$, while $c_d = |S| = 2 > 1 = 5^0$ and $c_d H_{c_d} = 2 \cdot (3/2) = 3 > 1 = 5^0(0 \cdot \ln 5 + 1)$. By contrast, in dimension $D = 1$ under pointwise open-ball covering $\mathcal{B}(\mathbf{x}_p, r) \subseteq \bigcup_{\mathbf{y} \in S} \mathcal{B}(\mathbf{y}, r/2)$, the midpoint $0 \in \mathcal{B}(\mathbf{x}_p, r)$ must lie in at least one open ball $\mathcal{B}(\mathbf{y}_0, r/2)$, forcing $|S| \ge 3$, $\kappa(S, \mathbf{y}_0, r) \ge 2$, $\mathrm{ddim}(S, r) \ge 1$, and $|S| \le 5^1 \le 5^{\mathrm{ddim}(S, r)}$.

### Counterexamples and repaired statements (`DoublingDimension.lean` and `Analysis.lean`)

- **Counterexamples**:
  - `lemma_c1_counterexample_dim_one` (`DoublingDimension.lean`): proves for $D = 1$, $\mathbf{x}_p = 0$, $r = 1$, and $S = \{-1/2, 1/2\} \subset \mathcal{B}(0, 1)$ that $S$ is strictly $(r/2)$-separated, $\mathrm{vol}(\mathcal{B}(0, 1) \setminus \bigcup_{y \in S} \mathcal{B}(y, 1/2)) = 0$, $\mathrm{ddim}(S, 1) = 0$, and $5^0 < |S|$.
  - `lemma_c1_coveringFraction_counterexample` (`Analysis.lean`): proves directly on `coveringFraction` that `coveringFraction 1 1 0 S = 1`, `pointDoublingDim S 1 = 0`, $5^0 < |S|$, and $5^0(0 \cdot \ln 5 + 1) < |S| H_{|S|}$.
- **Repaired statements**:
  - `card_le_five_pow_dim_of_half_separated_in_ball` and `card_le_five_pow_doublingDim_of_dim_le` (`DoublingDimension.lean`): prove the unconditional ambient bound $|S| \le 5^D$ for every $(r/2)$-separated subset of $\mathcal{B}(\mathbf{x}_p, r)$ in $\mathbb{R}^D$, and deduce $|S| \le 5^{\mathrm{ddim}(S, r)}$ whenever $D \le \mathrm{ddim}(S, r)$.
  - `card_le_five_pow_doublingDim_dim_one` (`DoublingDimension.lean`): proves $1 \le \mathrm{ddim}(S, r)$ and $|S| \le 5^{\mathrm{ddim}(S, r)}$ in dimension $D = 1$ under pointwise open-ball covering $\mathcal{B}(\mathbf{x}_p, r) \subseteq \bigcup_{y \in S} \mathcal{B}(y, r/2)$.
  - `dct_node_trials_ambient_bounds` and `dct_node_trials_bounds_of_separated_dim_one` (`Analysis.lean`): prove the unconditional sandwich $2^{\mathrm{dd}-1}((\mathrm{dd}-1)\ln 2 + 1/2) \le |S| H_{|S|} \le 5^D(D \ln 5 + 1)$ across all dimensions $D$ (and the $5^{\mathrm{dd}}$ sandwich for $D = 1$ under open-ball covering), alongside the conditional coupon-collector sandwiches `dct_node_trials_bounds` and `dct_level_trials_bounds`.

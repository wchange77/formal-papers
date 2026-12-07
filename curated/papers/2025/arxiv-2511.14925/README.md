# Formalization of `arXiv:2511.14925v1` (PAS-Net)

Lean 4 formalization of the mathematical definitions, architecture, Neural Tangent Kernel (NTK)
gradient-flow convergence theory, and adaptive-scale spectral results from Changhong Mou, Yeyu Zhang,
Xuewen Zhu, and Qiao Zhuang, *PAS-Net: Physics-informed Adaptive Scale Deep Operator Network*
(`arXiv:2511.14925v1`). Two spectral claims in Section 2.3.1 — continuous $L^2(\mu)$ integral-operator
eigenvalue enlargement under inverse coordinate scaling (Proposition 2, `main.tex:390-424`) and the
unqualified strict-inequality sufficiency clause in Proposition 3 (`main.tex:428-463`) — are false as
stated and are formally refuted under standard Lean axioms (`prop2_adaptive_eig_counterexample`,
`prop2_gaussian_kernel_integral_collapse`, `prop2_gaussian_kernel_l2_operator_collapse`,
`prop3_strict_inequality_counterexample`), with repaired theorems proved alongside them (see
`## Refuted Key Results` and [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *PAS-Net: Physics-informed Adaptive Scale Deep Operator Network*
- **Author(s)**: Changhong Mou, Yeyu Zhang, Xuewen Zhu, Qiao Zhuang
- **Copyright**: Copyright © 2025 Changhong Mou, Yeyu Zhang, Xuewen Zhu, Qiao Zhuang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.14925 (`arXiv:2511.14925v1`); arXiv physics.comp-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Two spectral claims in Section 2.3.1 of `arXiv:2511.14925v1` fail under their stated hypotheses and
are formally disproved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `Papers.arxiv_2511_14925.prop2_adaptive_eig_counterexample` ([`IntegralOperatorCounterexample.lean`](Papers/arxiv_2511_14925/IntegralOperatorCounterexample.lean)) — disproof of Proposition 2 (`main.tex:390-424`, `arXiv:2511.14925v1`), proved from `Papers.arxiv_2511_14925.prop2_gaussian_kernel_integral_collapse` ([`Counterexamples.lean`](Papers/arxiv_2511_14925/Counterexamples.lean)) and `Papers.arxiv_2511_14925.prop2_gaussian_kernel_l2_operator_collapse` ([`IntegralOperatorCounterexample.lean`](Papers/arxiv_2511_14925/IntegralOperatorCounterexample.lean)): for the $C^\infty$, strictly positive definite, radially decreasing Gaussian kernel $K(z, z') = \exp(-\|z - z'\|^2)$ on $[0, 1]$ with Lebesgue measure, every eigenvalue and Rayleigh quotient of $\mathcal{T}_{K_\varepsilon}$ shrinks below any fixed $\lambda_0 > 0$ as $\varepsilon \to 0^+$ rather than satisfying $\lambda_{\min}(K_\varepsilon) \ge \lambda_{\min}(K)$ (see [Formalization Notes](#formalization-notes)). Dependent downstream claim omitted (depends on refuted Proposition 2): Eq. `(2.22)` (`main.tex:412-420`) for the literal composed kernel $K_\varepsilon(x, x') = K(\phi_\varepsilon(x), \phi_\varepsilon(x'))$ on continuous $L^2(\mu)$ (repaired replacements proved in [`NTKSemigroup.lean`](Papers/arxiv_2511_14925/NTKSemigroup.lean) and [`NTKConvergence.lean`](Papers/arxiv_2511_14925/NTKConvergence.lean)).
- `Papers.arxiv_2511_14925.prop3_strict_inequality_counterexample` ([`Counterexamples.lean`](Papers/arxiv_2511_14925/Counterexamples.lean)) — disproof of Proposition 3 strict-inequality sufficiency & Eq. `(2.24)` (`main.tex:428-463`, `arXiv:2511.14925v1`): $G_x = (1, 0, 0)^\top$ and $G_\xi = (0, 1, 0)^\top$ satisfy $K = G_x G_x^\top \succeq 0$ and $\mathrm{range}(G_\xi) \not\subseteq \mathrm{range}(G_x)$, yet $\lambda_{\min}(K_\varepsilon) = 0 = \lambda_{\min}(K)$ (see [Formalization Notes](#formalization-notes)). Dependent downstream claim omitted (depends on refuted Proposition 3 strict-inequality clause): strict spectral-gap enlargement $\lambda_{\min}(K_\varepsilon) > \lambda_{\min}(K)$ assuming only $\mathrm{range}(G_\xi) \not\subseteq \mathrm{range}(G_x)$ without requiring every minimal-eigenvalue eigenvector of $K$ to lie outside $\ker(G_\xi^\top)$ (or $\dim\ker(G_x^\top) = 1$) (repaired theorems proved in [`NTKConvergence.lean`](Papers/arxiv_2511_14925/NTKConvergence.lean)).

## Module Map

- [`Papers/arxiv_2511_14925.lean`](Papers/arxiv_2511_14925/): Root umbrella re-exporting all modules in
  `namespace Papers.arxiv_2511_14925`.
- [`Papers/arxiv_2511_14925/Architecture.lean`](Papers/arxiv_2511_14925/Architecture.lean):
  - Evolution PDE residual operator (`evolutionPdeResidual`) with concrete temporal differentiation
    and specializations to the 1D viscous Burgers equation (`burgersPdeResidual`,
    `burgersPdeResidual_eq_evolutionPdeResidual`, `initialConditionResidual`, `burgersPeriodicBC`)
    and 1D nonlinear diffusion–reaction equation (`diffusionReactionPdeResidual`,
    `diffusionReactionPdeResidual_eq_evolutionPdeResidual`), plus the 2D eikonal equation
    (`eikonalPdeResidual`) and exact signed-distance solution (`eikonalSignedDistance`,
    `eikonalSignedDistance_ball`, `eikonalPdeResidual_signedDistance_ball`).
  - Multi-scale adaptive coordinate embedding $\Psi_\Gamma$ (`multiScaleEmbedding`), single-scale
    embedding $\Psi$ (`singleScaleEmbedding`), and inverse-scale feature map $\phi_\varepsilon$
    (`inverseScaleFeatureMap`), with center vanishing, continuity, Euclidean distance expansion,
    and $C^k$ smoothness.
  - Scalar DeepONet (`deepONetScalarEval`) and PAS-Net (`pasNetTrunkEval`, `pasNetScalarEval`,
    `pasNetSingleScaleEval`) realizations built on `DeepOperator.DeepONet`, smoothness under
    `Real.tanh`, exact reduction to PI-DeepONet when adaptive-scale trunk outputs are invariant
    (`pasNetScalarEval_eq_deepONetScalarEval_of_invariant`), and exact parameter counts for the
    three benchmark configurations (`burgers_pasNet_paramCount`,
    `diffusionReaction_pasNet_paramCount`, `eikonal_pasNet_paramCount`).
  - Empirical population and solver data losses (`empiricalPopulationDataLoss`,
    `empiricalSolverDataLoss`), physics-informed operator loss (`physicsInformedOperatorLoss`),
    spatiotemporal discrete $L^2$ error and ensemble mean/standard deviation metrics
    (`spatiotemporalL2Error`, `ensembleMeanL2Error`, `ensembleStdL2Error`), and the steep-gradient
    1D benchmark target (`steepTransitionTarget`).
- [`Papers/arxiv_2511_14925/NTKSemigroup.lean`](Papers/arxiv_2511_14925/NTKSemigroup.lean):
  - Continuous NTK Gram kernel (`ntkKernelGram`), bounded feature operator (`ntkFeatureOp`),
    Bochner-integral adjoint, and self-adjoint positive-semidefinite $L^2(\mu)$ NTK integral
    operator (`ntkIntegralOp`, `ntkIntegralOp_ae_eq_integral`).
  - Linearized population loss (`ntkLinearizedLoss`), exact Fréchet gradient
    (`hasGradientAt_ntkLinearizedLoss`, `gradient_ntkLinearizedLoss`), lazy-training error ODE in
    both pointwise and $L^2(\mu)$ forms (`lazyTraining_error_deriv_of_gradient_flow`,
    `hasDerivAt_ntkLinearizedErrorLp_of_gradient_flow`), closed-form operator-exponential solution
    `NormedSpace.exp` (`ntk_hilbert_error_eq_exp`, `ntk_lp_error_eq_exp`), and end-to-end
    exponential $L^2(\mu)$ convergence (`ntk_lp_gradient_flow_convergence`, Proposition 1 and
    Remark 1).
  - Additive-channel $L^2(\mu)$ spectral-gap preservation and exponential error decay under
    `inverseScaleFeatureMap` (`adaptiveScale_additive_integralOp_spectral_gap_ge`,
    `adaptiveScale_additive_ntkIntegralOp_convergence`) and radial kernel contraction
    (`inverseScale_radiallyAntitone_kernel_le`).
- [`Papers/arxiv_2511_14925/NTKConvergence.lean`](Papers/arxiv_2511_14925/NTKConvergence.lean):
  - Coordinatewise empirical parameter-block Jacobians (`paramJacobianMatrix`,
    `paramBlockJacobian_sum_eq_augmentedJacobian`), matrix NTK decomposition
    $K_\varepsilon = K + G_\xi G_\xi^\top$ (`augmentedNTKMatrix_eq_add`), Courant–Fischer
    eigenvalue monotonicity $\lambda_{\min}(K) \le \lambda_{\min}(K_\varepsilon)$
    (`minEigenvalue_baselineNTKMatrix_le_augmented`), closed-form matrix-exponential error and
    decay (`empirical_ntk_error_eq_exp`, `empirical_ntk_error_decay`), necessary and sufficient
    condition for strict improvement $\lambda_{\min}(K) < \lambda_{\min}(K_\varepsilon)$
    (`minEigenvalue_baselineNTKMatrix_lt_augmented_iff`,
    `minEigenvalue_baselineNTKMatrix_lt_augmented_of_finrank_ker_eq_one`), accelerated empirical
    NTK decay (`adaptiveScale_accelerated_empirical_ntk_decay`), and the finite-sample distinct-point
    radial-kernel $\varepsilon \to 0^+$ strict-enlargement theorem
    (`empirical_radial_inverseScale_minEigenvalue_lt`).
- [`Papers/arxiv_2511_14925/Counterexamples.lean`](Papers/arxiv_2511_14925/Counterexamples.lean):
  - Parameterized PAS-Net family (`witnessParamPasNet`) and joint intended-domain witness achieving
    spatially nonconstant predictions and strict empirical NTK spectral-gap improvement via genuine
    parameter derivatives (`exists_nontrivial_pasNet_strict_ntk_improvement`).
  - Explicit counterexamples for the unqualified strict-inequality claim in Proposition 3
    (`prop3_strict_inequality_counterexample`) and the continuous Lebesgue integral-operator claim
    in Proposition 2 (`prop2_gaussian_kernel_integral_collapse`).
- [`Papers/arxiv_2511_14925/IntegralOperatorCounterexample.lean`](Papers/arxiv_2511_14925/IntegralOperatorCounterexample.lean):
  - Bounded linear $L^2([0, 1])$ integral operators (`unitIntervalMeasure`,
    `unitIntervalKernelOp`), operator-level eigenvalue collapse
    (`prop2_gaussian_kernel_l2_operator_collapse`), and direct propositional Rayleigh-quotient
    refutation (`prop2_adaptive_eig_counterexample`) for Proposition 2, plus joint non-vacuity
    witnesses for Proposition 1 (`exists_nontrivial_ntk_lp_gradient_flow`) and finite-sample
    Proposition 2 (`exists_nontrivial_empirical_radial_inverseScale_improvement`).
- [Formalization Notes](#formalization-notes): Mathematical discrepancies identified in
  `arXiv:2511.14925v1` together with formalized counterexamples and repaired statements.

## Scope

Covers every mathematical definition, proposition, remark, loss formulation, and benchmark PDE
construction in `arXiv:2511.14925v1`, together with formal disproofs and sharp replacements for
the two refuted spectral claims in Section 2.3.1 (`## Refuted Key Results`). Empirical training
runs, SGD/Adam wall-clock timings, and numerical experiment plots in Sections 3–4 are benchmark
measurements rather than mathematical theorem statements.

## Formalization Notes

This document records mathematical discrepancies identified while formalizing
`main.tex` (`arXiv:2511.14925v1`), together with machine-checked
counterexamples and repaired theorems in `namespace Papers.arxiv_2511_14925`.

### 1. Sufficiency of $\mathrm{range}(G_\xi) \not\subseteq \mathrm{range}(G_x)$ for Strict Eigenvalue Enlargement (Section 2.3.1, Proposition 3, Eq. (2.24))

- **Source location**: `main.tex:428-463`
  (Proposition 3, Eq. (2.24), `arXiv:2511.14925v1`).
- **Statement in source**: Proposition 3 states that if $K = G_x G_x^\top \succeq 0$ and
  $K_\varepsilon = G_\varepsilon G_\varepsilon^\top$ with $G_\varepsilon = [G_x \;\; G_\xi]$, then
  $\lambda_{\min}(K_\varepsilon) \ge \lambda_{\min}(K)$, and claims that if
  $\mathrm{range}(G_\xi) \not\subseteq \mathrm{range}(G_x)$ then
  $\lambda_{\min}(K_\varepsilon) > \lambda_{\min}(K)$. The proof (line 462) asserts that for any
  unit vector $v_\star$ minimizing $v^\top K v$, the condition
  $\mathrm{range}(G_\xi) \not\subseteq \mathrm{range}(G_x)$ forces $G_\xi^\top v_\star \neq 0$.
  In addition, Eq. (2.24) (lines 439–440) writes
  $G_\varepsilon G_\varepsilon^\top = G_x G_x^\top + G_\xi G_\xi^\top + G_x G_\xi^\top + G_\xi G_x^\top$,
  which is dimensionally well-formed only when $G_x$ and $G_\xi$ have the same number of columns.
- **Discrepancy**:
  1. For the column block matrix $G_\varepsilon = [G_x \;\; G_\xi] \in \mathbb{R}^{N \times (p + q)}$,
     block multiplication gives $G_\varepsilon G_\varepsilon^\top = G_x G_x^\top + G_\xi G_\xi^\top$
     with no cross-terms $G_x G_\xi^\top + G_\xi G_x^\top$.
  2. When $\dim\ker(G_x^\top) \ge 2$, $\mathrm{range}(G_\xi) \not\subseteq \mathrm{range}(G_x)$ is
     equivalent to $\ker(G_x^\top) \not\subseteq \ker(G_\xi^\top)$, which only guarantees that *some*
     vector in $\ker(G_x^\top)$ lies outside $\ker(G_\xi^\top)$, not that *every* minimal
     eigenvector $v_\star$ satisfies $G_\xi^\top v_\star \neq 0$. Taking $N = 3$, $p = q = 1$,
     $G_x = (1, 0, 0)^\top$, and $G_\xi = (0, 1, 0)^\top$ yields $K = \mathrm{diag}(1, 0, 0) \succeq 0$
     and $\mathrm{range}(G_\xi) = \mathrm{span}\{(0, 1, 0)^\top\} \not\subseteq \mathrm{range}(G_x)$,
     yet $K_\varepsilon = \mathrm{diag}(1, 1, 0)$ still has $(0, 0, 1)^\top \in \ker(K_\varepsilon)$,
     so $\lambda_{\min}(K_\varepsilon) = 0 = \lambda_{\min}(K)$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2511_14925.prop3_strict_inequality_counterexample` in
    [`Papers/arxiv_2511_14925/Counterexamples.lean`](Papers/arxiv_2511_14925/Counterexamples.lean).
  - Exact identity and repairs: `augmentedNTKMatrix_eq_add` ($K_\varepsilon = K + G_\xi G_\xi^\top$),
    `minEigenvalue_baselineNTKMatrix_le_augmented` ($\lambda_{\min}(K) \le \lambda_{\min}(K_\varepsilon)$),
    `minEigenvalue_baselineNTKMatrix_lt_augmented_iff` (necessary and sufficient characterization:
    $\lambda_{\min}(K) < \lambda_{\min}(K_\varepsilon)$ iff no unit eigenvector of $K$ at
    $\lambda_{\min}(K)$ lies in $\ker(G_\xi^\top)$), and
    `minEigenvalue_baselineNTKMatrix_lt_augmented_of_finrank_ker_eq_one` (the strict inequality
    holds from $\mathrm{range}(G_\xi) \not\subseteq \mathrm{range}(G_x)$ when
    $\dim\ker(G_x^\top) = 1$) in
    [`Papers/arxiv_2511_14925/NTKConvergence.lean`](Papers/arxiv_2511_14925/NTKConvergence.lean).

### 2. Continuous Integral-Operator Spectrum under Inverse Feature Scaling (Section 2.3.1, Proposition 2, Eq. (2.21))

- **Source location**: `main.tex:390-424`
  (Proposition 2, Eqs. (2.21)–(2.22), `arXiv:2511.14925v1`).
- **Statement in source**: Proposition 2 considers a smooth, strictly positive-definite kernel
  $K(z, z') = \kappa(\|z - z'\|)$ with $\kappa$ radially nonincreasing and smallest nonzero
  eigenvalue $\lambda_{\min}(K) > 0$, defines the feature map
  $\phi_\varepsilon(x) = [x, \varepsilon^{-1}(x - x_c)]$ and induced kernel
  $K_\varepsilon(x, x') = K(\phi_\varepsilon(x), \phi_\varepsilon(x'))$, and claims that for
  sufficiently small $\varepsilon > 0$ the associated $L^2(\mu)$ integral operators satisfy
  $\lambda_{\min}(K_\varepsilon) \ge \lambda_{\min}(K)$ (Eq. (2.21), with strict inequality
  $\lambda_{\min}(K_\varepsilon) > \lambda_{\min}(K)$ in Eq. (2.22)).
- **Discrepancy**:
  For the $C^\infty$, strictly positive-definite, radially strictly decreasing Gaussian kernel
  $K(z, z') = \exp(-\|z - z'\|^2)$ on $[0, 1]$ equipped with Lebesgue measure $\mu$, the baseline
  integral operator $\mathcal{T}_K$ is compact, self-adjoint, and nonzero (since
  $\langle \mathcal{T}_K \mathbf{1}, \mathbf{1}\rangle_{L^2([0,1])} =
  \int_0^1 \int_0^1 e^{-(x - y)^2}\,dy\,dx \ge e^{-1} > 1/3$), hence possesses at least one
  strictly positive eigenvalue $\lambda_0 > 0$. By contrast, under $\phi_\varepsilon$,
  $\|\phi_\varepsilon(x) - \phi_\varepsilon(y)\|^2 = (1 + \varepsilon^{-2})\|x - y\|^2$, so for
  every $\lambda_0 > 0$ there exists $\varepsilon_0 > 0$ such that for all
  $\varepsilon \in (0, \varepsilon_0)$:
  1. every row integral satisfies $\int_0^1 K_\varepsilon(x, y)\,dy \le \lambda_0$ for all
     $x \in [0, 1]$, and
  2. by Schur's bound, every continuous $\varphi : \mathbb{R} \to \mathbb{R}$ satisfies
     $\langle \mathcal{T}_{K_\varepsilon} \varphi, \varphi\rangle_{L^2([0,1])} =
     \int_0^1 \int_0^1 K_\varepsilon(x, y)\,\varphi(x)\,\varphi(y)\,dy\,dx \le
     \lambda_0 \int_0^1 \varphi(x)^2\,dx$.
  Consequently, $\|\mathcal{T}_{K_\varepsilon}\|_{\mathrm{op}} \to 0$ as $\varepsilon \to 0^+$ on
  $L^2([0, 1])$, so every eigenvalue of $\mathcal{T}_{K_\varepsilon}$ shrinks below any fixed
  positive $\lambda_0 > 0$ for all sufficiently small $\varepsilon > 0$ rather than exceeding the
  positive eigenvalues of $\mathcal{T}_K$. (Note also that on $L^2([0, 1])$ a compact positive
  operator has infinitely many positive eigenvalues accumulating at $0$, so there is no positive
  "smallest nonzero eigenvalue" unless restricted to a finite-dimensional subspace or finite
  empirical measure.)
- **Formalization**:
  - Continuous Lebesgue and $L^2([0, 1])$ integral-operator counterexamples
    ($\forall \lambda_0 > 0,\ \exists \varepsilon_0 > 0,\ \forall \varepsilon \in (0, \varepsilon_0)$)
    and direct Rayleigh-quotient refutation:
    `Papers.arxiv_2511_14925.prop2_gaussian_kernel_integral_collapse` in
    [`Papers/arxiv_2511_14925/Counterexamples.lean`](Papers/arxiv_2511_14925/Counterexamples.lean), and
    `Papers.arxiv_2511_14925.prop2_gaussian_kernel_l2_operator_collapse` and
    `Papers.arxiv_2511_14925.prop2_adaptive_eig_counterexample` in
    [`Papers/arxiv_2511_14925/IntegralOperatorCounterexample.lean`](Papers/arxiv_2511_14925/IntegralOperatorCounterexample.lean).
  - Repaired finite-sample and additive-channel theorems:
    1. On any finite empirical sample of $N \ge 2$ pairwise distinct points $x_1, \dots, x_N$
       (equivalently, uniform empirical measure on distinct collocation points) with $\lim_{r\to\infty}\kappa(r)=0$
       and at least one nonzero off-diagonal entry $\kappa(\|x_{i_0} - x_{j_0}\|) \neq 0$,
       $K_\varepsilon \to \kappa(0) I_N$ as $\varepsilon \to 0^+$, so there exists $\varepsilon_0 > 0$
       with $\lambda_{\min}(K) < \lambda_{\min}(K_\varepsilon)$ for all $\varepsilon \in (0, \varepsilon_0)$
       (`empirical_radial_inverseScale_minEigenvalue_lt` in
       [`Papers/arxiv_2511_14925/NTKConvergence.lean`](Papers/arxiv_2511_14925/NTKConvergence.lean)).
    2. When adaptive-scale features enter as an orthogonal additive parameter channel
       $g_x \oplus (g_\xi \circ \phi_\varepsilon)$ on $L^2(\mu)$, the combined integral operator
       $\mathcal{T}_K + \mathcal{T}_{K_{\xi,\varepsilon}}$ preserves every Rayleigh-quotient
       spectral lower bound $\lambda_{\min}$ of $\mathcal{T}_K$ and its exponential $L^2(\mu)$
       error decay (`adaptiveScale_additive_integralOp_spectral_gap_ge` and
       `adaptiveScale_additive_ntkIntegralOp_convergence` in
       [`Papers/arxiv_2511_14925/NTKSemigroup.lean`](Papers/arxiv_2511_14925/NTKSemigroup.lean)).

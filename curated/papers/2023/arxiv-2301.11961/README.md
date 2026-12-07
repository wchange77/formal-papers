# Reduced-Order Autodifferentiable Ensemble Kalman Filters

Lean 4 formalization of the mathematical models, sequential Bayesian filtering identities,
$O(N^3)$ Sherman–Morrison–Woodbury ensemble Kalman filter (EnKF) reformulations, spectral
convolutional Fourier neural decoders, pathwise autodifferentiation theorems, and benchmark
dynamical-system discretizations from Yuming Chen, Daniel Sanz-Alonso, and Rebecca Willett,
*Reduced-Order Autodifferentiable Ensemble Kalman Filters* (`arXiv:2301.11961`).

## Formalization Notes

The following three statement discrepancies were identified in the compiled LaTeX source
`ROAD-EnKF.tex` (`arXiv:2301.11961`, DOI
`10.1088/1361-6420/acff14`) during formalization. Each discrepancy is accompanied by a compiling
counterexample on the intended mathematical carriers and a sharp amended theorem in
`Papers/arxiv_2301_11961/`.

### 1. Omission of the DC Mode in Spectral-Convolution Weight Conjugate Symmetry

- **Source location**: Section 4.1 (Surrogate Latent Dynamics and Decoder Design), Footnote 1 of
  `ROAD-EnKF.tex`.
- **Compiled statement**: Footnote 1 states that a complex weight tensor
  $W \in \mathbb{C}^{n_{\mathrm{out}} \times n_{\mathrm{in}} \times d_u}$ satisfying
  $W_{i,j,k} = \overline{W}_{i,j,d_u + 2 - k}$ for all $i, j$ and all $1$-based frequencies
  $k \ge 2$ guarantees that the inverse discrete Fourier transform of $\lambda_{\mathrm{out}}$ is
  real for every real input $v_{\mathrm{in}} \in \mathbb{R}^{n_{\mathrm{in}} \times d_u}$.
- **Discrepancy & counterexample**: Restricting the symmetry condition to $1$-based $k \ge 2$
  ($0$-based index $k \ge 1$) leaves the zero-frequency (DC) mode $k = 1$ ($0$-based $k = 0$)
  unconstrained. For any $d_u \ge 1$, choosing $W_{0,0,0} = \mathrm{i}$ and $W_{i,j,k} = 0$
  elsewhere satisfies Footnote 1 (`IsFootnoteOneWeightSymmetric W`), yet for the constant real
  signal $v_{\mathrm{in}} \equiv 1$ the output of `IDFT(W × DFT(v_in))` has constant imaginary
  part $1 \ne 0$.
- **Formalized counterexample & adjusted formulation** (`Papers/arxiv_2301_11961/SpatialDFT.lean`):
  - Counterexamples: `Papers.arxiv_2301_11961.exists_footnoteOneWeightSymmetric_im_idft_ne_zero`
    (for every $d_u \ge 1$) and
    `Papers.arxiv_2301_11961.exists_footnoteOneWeightSymmetric_im_idft_ne_zero_finTwo` ($d_u = 2$).
  - Sharp characterization:
    `Papers.arxiv_2301_11961.isWeightConjugateSymmetric_iff_footnoteOne_and_dc_real` and
    `Papers.arxiv_2301_11961.forall_im_channelIDFT_specChannelMix_eq_zero_iff` prove that real
    IDFT output for all real inputs holds if and only if $W$ satisfies Footnote 1 **and**
    $\mathrm{Im}(W_{i,j,0}) = 0$ for all $i, j$.

### 2. Output vs. Input Decoder Rescaling for Nonlinear Decoders

- **Source location**: Section 4.3 (Latent-space regularization) of `ROAD-EnKF.tex`.
- **Compiled statement**: To motivate latent-space Tikhonov regularization, Section 4.3 writes that if
  $(z, \mathcal{D}_\gamma(\cdot))$ provides a good estimate of $u_t$, then so does
  $(c z, \frac{1}{c}\mathcal{D}_\gamma(\cdot))$ for any constant $c \ne 0$.
- **Discrepancy & counterexample**: Evaluating the output-rescaled decoder
  $\widetilde{\mathcal{D}}(w) = c^{-1}\mathcal{D}_\gamma(w)$ at $w = c z$ gives
  $c^{-1}\mathcal{D}_\gamma(c z)$, which equals $\mathcal{D}_\gamma(z)$ for all $z$ if and only if
  $\mathcal{D}_\gamma$ is positively $1$-homogeneous at scale $c$. For nonlinear decoders—including
  both the paper's Fourier Neural Decoder (Section 4.1) and the cubic Legendre
  decoder in Section 5.1—this fails: for instance, on the cubic Legendre
  decoder `lorenz63LegendreDecoder du` ($d_u \ge 2$) at $z = (40, 0, 0)^\top$ and $c = 2$,
  $\frac{1}{2}\mathcal{D}(2z) \ne \mathcal{D}(z)$.
- **Formalized counterexample & adjusted formulation**
  (`Papers/arxiv_2301_11961/WoodburyAndRegularization.lean` & `Papers/arxiv_2301_11961/Benchmarks.lean`):
  - Counterexamples: `Papers.arxiv_2301_11961.exists_nonlinear_decoder_outputRescaled_ne` and
    `Papers.arxiv_2301_11961.outputRescaledDecoder_lorenz63LegendreDecoder_ne`.
  - Sharp characterization & intended scaling symmetry:
    `Papers.arxiv_2301_11961.forall_outputRescaledDecoder_apply_smul_eq_iff` proves equivalence
    with $1$-homogeneity, while `Papers.arxiv_2301_11961.inputRescaledDecoder_apply_smul` and
    `Papers.arxiv_2301_11961.exists_inputRescaledDecoder_norm_gt` establish universal scaling
    non-identifiability for input-rescaled decoders $w \mapsto \mathcal{D}_\gamma(c^{-1}w)$
    (absorbing $c^{-1}$ into the initial weight matrix $W_0$ of `FourierNeuralDecoder`).

### 3. Typographic Duplicate Index in the Kuramoto–Sivashinsky Fourth-Difference Stencil

- **Source location**: Section 5.3 (Kuramoto–Sivashinsky equation, semi-discrete scheme) of
  `ROAD-EnKF.tex`.
- **Compiled statement**: The semi-discrete fourth-order spatial derivative term in the
  discretized Kuramoto–Sivashinsky equation (Section 5.3) is printed as
  $$-\nu \frac{u^{(i-2)} - 4u^{(i-1)} + 6u^{(i)} - 4u^{(i+2)} + u^{(i+2)}}{\Delta x^4},$$
  repeating $u^{(i+2)}$ in the fourth term instead of $-4u^{(i+1)} + u^{(i+2)}$.
- **Discrepancy & counterexample**: Because of the duplicate $u^{(i+2)}$ term, the printed
  stencil does not annihilate non-constant affine functions $u(k) = a + b k \Delta x$ (whose exact
  fourth derivative $\partial_x^4(a + bx) \equiv 0$): it evaluates to $-4b / \Delta x^3 \ne 0$
  whenever $b \ne 0$ and $\Delta x \ne 0$, blowing up as $O(\Delta x^{-3})$ as $\Delta x \to 0^+$.
- **Formalized counterexample & adjusted formulation** (`Papers/arxiv_2301_11961/Benchmarks.lean`):
  - Counterexamples: `Papers.arxiv_2301_11961.ksFourthDiffPrinted_linear_eq` and
    `Papers.arxiv_2301_11961.ksFourthDiffPrinted_linear_ne_zero`.
  - Adjusted formulation: `Papers.arxiv_2301_11961.ksFourthDiffRepaired` uses the standard second-order
    centered fourth-difference stencil $(u^{(i-2)} - 4u^{(i-1)} + 6u^{(i)} - 4u^{(i+1)} +
    u^{(i+2)}) / \Delta x^4$, which vanishes identically on all cubic polynomials
    (`Papers.arxiv_2301_11961.ksFourthDiffRepaired_cubic_eq_zero`) and reproduces the exact fourth
    derivative $24 c_4$ on all quartic polynomials
    (`Papers.arxiv_2301_11961.ksFourthDiffRepaired_quartic_eq`).

## Source & Attribution

- **Title**: *Reduced-order autodifferentiable ensemble Kalman filters*
- **Author(s)**: Yuming Chen, Daniel Sanz-Alonso, Rebecca Willett
- **Copyright**: Copyright © 2023 Yuming Chen, Daniel Sanz-Alonso, Rebecca Willett (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.11961 (`arXiv:2301.11961`); DOI: https://doi.org/10.1088/1361-6420/acff14; *Inverse Problems*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, constructions, and theorems are formalized inside `namespace Papers.arxiv_2301_11961`
  and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
  zero `sorry`s and zero custom axioms.
- The formalization covers all analytical and algorithmic results in Sections 2–5 and Appendix A
  of `ROAD-EnKF.tex` (`arXiv:2301.11961`), together with three
  statement discrepancies documented with compiling counterexamples and adjusted formulations in
  `## Formalization Notes`. Empirical wall-clock timings, stochastic training curves, and
  experimental RMSE tables (`Tables 2–5` and experimental figures) are outside the scope of
  deductive proof.

## Module Structure

- [`Papers/arxiv_2301_11961.lean`](Papers/arxiv_2301_11961/) — Top-level umbrella exporting all
  formalized modules.
- [`Papers/arxiv_2301_11961/StateSpaceModels.lean`](Papers/arxiv_2301_11961/StateSpaceModels.lean) — Full-order and reduced-order state-space
  models (`FullOrderSSM`, `ReducedOrderSSM`), canonical product-measure realizations, autonomous
  ODE flows, explicit Euler and fourth-order Runge–Kutta (`rk4Step`) integrators, and uniform
  spatial grids (`Section 2`).
- [`Papers/arxiv_2301_11961/SequentialFiltering.lean`](Papers/arxiv_2301_11961/SequentialFiltering.lean) — Sequential Bayesian prediction and
  analysis density recursions, normalizing-constant decomposition of the marginal data
  log-likelihood (`log_ssmJointMarginalObsDensity_eq_sum`), and multivariate Gaussian pushforward
  and convolution identities for $C \succeq 0, R \succ 0$ (`Sections 3.1–3.2`).
- [`Papers/arxiv_2301_11961/SpatialDFT.lean`](Papers/arxiv_2301_11961/SpatialDFT.lean) — 1D spatial DFT/IDFT, `Matrix.dftMatrix` inversion and
  Plancherel bridges, modular Hermitian conjugate symmetry, channel-mixing spectral convolution
  (`specConvLayer`), circular-shift equivariance, and Footnote 1 analysis (`Section 4.1`).
- [`Papers/arxiv_2301_11961/FourierDecoder.lean`](Papers/arxiv_2301_11961/FourierDecoder.lean) — Residual `FourierLayer` stacks, one-sided
  Hermitian latent lifting, `FourierNeuralDecoder` ($\mathcal{D}_\gamma$), Appendix A
  `FourierDynamicsNet` ($F_\alpha$), and global $\mathbb{R}$-differentiability (`Section 4.1`,
  `Appendix A`).
- [`Papers/arxiv_2301_11961/WoodburyAndRegularization.lean`](Papers/arxiv_2301_11961/WoodburyAndRegularization.lean) — Empirical EnKF
  cross-covariances, $O(N^3)$ Sherman–Morrison–Woodbury matrix-inverse, Sylvester
  log-determinant, and $N \times N$ linear-system analysis equivalence (`d_y > N`), nonlinear
  decoder rescaling analysis, and Tikhonov augmented observation models (`Sections 3.2, 4.2–4.3`).
- [`Papers/arxiv_2301_11961/EnsembleKalmanRecursion.lean`](Papers/arxiv_2301_11961/EnsembleKalmanRecursion.lean) — Sequential stochastic EnKF
  recursion (`Algorithm 1`), exact Gaussian convolution bridge for rank-deficient empirical
  covariances ($N - 1 < d_y$), end-to-end $O(N^3)$ Woodbury trajectory and log-likelihood
  equivalence, and Truncated Backpropagation Through Time (TBPTT) multi-subwindow decomposition
  (`Sections 3.2, 4.2`).
- [`Papers/arxiv_2301_11961/RoadEnkfAlgorithm.lean`](Papers/arxiv_2301_11961/RoadEnkfAlgorithm.lean) — Gaussian reparameterization trick,
  pathwise Fréchet differentiability (`Differentiable ℝ`) of EnKF particle trajectories and
  single-instance/mini-batch/TBPTT log-likelihoods, `Algorithm 2` (`ROAD-EnKF`) regularized
  training and open-loop forecasting, and empirical particle pushforwards (`Section 3.3`).
- [`Papers/arxiv_2301_11961/EvaluationAndObservation.lean`](Papers/arxiv_2301_11961/EvaluationAndObservation.lean) — Burn-in reconstruction RMSE
  (`reconstructionRMSE`), lead-time forecast RMSE (`forecastRMSE`), Minkowski triangle
  inequalities, and full/partial coordinate observation matrices (`Section 5`).
- [`Papers/arxiv_2301_11961/Benchmarks.lean`](Papers/arxiv_2301_11961/Benchmarks.lean) — Embedded chaotic Lorenz-63 with Legendre cubic decoder
  (`Section 5.1`), semi-discrete viscous Burgers equation with discrete energy dissipation
  (`Section 5.2`), semi-discrete Kuramoto–Sivashinsky equation with fourth-difference stencil
  repair (`Section 5.3`), and an intended-domain partial-observation benchmark witness.

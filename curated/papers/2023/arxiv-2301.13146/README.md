# Enhancing Neural Network Differential Equation Solvers (`arXiv:2301.13146v1`)

Lean 4 (`v4.36.0`) formalization of the mathematical theory and analytical benchmark PDEs in
Matthew J. H. Wright, *Enhancing Neural Network Differential Equation Solvers*
(`arXiv:2301.13146v1`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` of
Matthew J. H. Wright, *Enhancing Neural Network Differential Equation Solvers*,
`arXiv:2301.13146v1` (December 2022). Routine formalization hypotheses (such as positive ambient
dimension `d ≥ 1` for Dirichlet uniqueness, `σ : ℝ → ℝ` in Theorem 1 per line 59 rather than
`σ ∈ C^m(ℝ^d)` on line 68, and nonzero denominator in the discrete relative error) are made
explicit quietly and are not listed below.

---

### 1. Theorem 4 and Equation (3)

- **Source location**: Section 2.2, Theorem 4 and Equation (3),
  `main.tex`, lines 147–160 (`arXiv:2301.13146v1`).
- **Note**:
  1. Equation (3) (line 151) adapts the polynomial-growth first-order nonlinearity
     hypothesis of Sirignano and Spiliopoulos (2018, Theorem 7.1) to Poisson's equation as
     $$|\nabla^2\mathcal{N} - \nabla^2\phi| \le \left(\|\nabla\mathcal{N}\|^{\frac{a}{2}} + \|\nabla\phi\|^{\frac{b}{2}}\right)\|\nabla\mathcal{N} - \nabla\phi\|.$$
     For any dimension $d \ge 1$, any nonempty domain $\Omega \subset \mathbb{R}^d$, any bounded
     nonconstant activation $\sigma \in \mathcal{C}^2(\mathbb{R})$, any target $\phi$, and any
     exponents $a, b \in \mathbb{R}$, this inequality cannot hold across $\mathcal{N} \in
     \mathscr{A}(\sigma)$: fixing $x_0 \in \Omega$, one can match $\nabla\mathcal{N}(x_0) =
     \nabla\phi(x_0)$ with a single neuron where $\sigma'(t_1) \ne 0$ while shifting
     $\nabla^2\mathcal{N}(x_0)$ via a symmetric neuron pair centered at $t_2$ with
     $\sigma''(t_2) \ne 0$, making the right-hand side zero while the left-hand side is strictly
     positive. Assuming Equation (3) universally on $\mathscr{A}(\sigma)$ would therefore make the
     hypotheses of Theorem 4 vacuous.
  2. Line 154 writes "for all $\epsilon > 0$, there exists a constant $\kappa > 0$ such that there
     exists a function $\mathcal{N} \in \mathscr{A}(\sigma)$ with $\mathcal{J}(\mathcal{N}) \le
     \kappa\epsilon$", whereas line 199 of the proof notes that $\kappa > 0$ depends on $\phi$
     independently of $\epsilon$ ($\exists \kappa > 0,\ \forall \epsilon > 0,\ \exists \mathcal{N}
     \in \mathscr{A}(\sigma),\ \mathcal{J}(\mathcal{N}) \le \kappa\epsilon$).
- **Counterexample in Lean**:
  `Papers.arxiv_2301_13146.not_forall_singleLayerSet_laplacian_sub_le_grad_diff` in
  `Papers/arxiv-2301.13146/ObjectiveMinimization.lean`.
- **Amended statements in Lean**:
  - `Papers.arxiv_2301_13146.exists_kappa_forall_pos_exists_singleLayerSet_dgmObjective_le` and
    `Papers.arxiv_2301_13146.forall_pos_exists_singleLayerSet_dgmObjective_lt` in
    `Papers/arxiv-2301.13146/ObjectiveMinimization.lean` prove Theorem 4 unconditionally (with
    $\exists \kappa > 0,\ \forall \epsilon > 0$ and without Equation (3)) for any compact
    $\Omega \subset \mathbb{R}^d$, finite Borel measures $\nu_1, \nu_2$, bounded nonconstant
    $\sigma \in \mathcal{C}^2(\mathbb{R})$, and $\phi \in \mathcal{C}^2(\mathbb{R}^d)$ solving
    Poisson's equation via Theorem 1 at order $m = 2$ (jointly inhabited in dimension $3$ by
    `Papers.arxiv_2301_13146.witness_intended_domain_poisson_ball_dim3`).
  - `Papers.arxiv_2301_13146.exists_kappa_forall_pos_exists_singleLayerSet_semilinearDgmObjective_le`
    in `Papers/arxiv-2301.13146/ObjectiveMinimization.lean` also formalizes the Young–Hölder
    polynomial-growth gradient-difference estimate from lines 163–192 for semilinear operators
    $\nabla^2\phi + F(x, \nabla\phi) = f$ where $|F(x, p) - F(x, q)| \le (\|p\|^{a/2} +
    \|q\|^{b/2})\|p - q\|$.

---

### 2. Corollary 6 and Corollary 7

- **Source location**: Section 3.3, Corollary 6 (lines 333–345) and Corollary 7
  (lines 390–417), `main.tex`
  (`arXiv:2301.13146v1`).
- **Note**:
  Corollary 6 states that if $\mathbf{F}_0 : \mathbb{R} \to \mathbb{R}$ in (5) is continuously
  differentiable near $\phi^*$, $D\mathbf{F}_0[\phi^*]$ is invertible, and $\mathbf{F}_0[\phi^*] =
  0$, then there is a neighborhood of $0$ small enough such that $\mathbf{F}_0[\mathcal{N}] \to 0
  \implies \mathcal{N} \to \phi^*$; Corollary 7 states the analogous implication for
  $\mathbf{F}_k[\mathcal{N}_k] \to 0 \implies \mathcal{N}_k \to \phi_k^*$ together with
  $|\mathcal{N}^{(k)} - \phi| = \mathcal{O}(|\mathbf{F}_k[\mathcal{N}_k]|)$. As used explicitly on
  line 341 of the proof ("For $\mathcal{N} \in U$, the continuity of $\mathbf{F}_0^{-1}$ implies
  ..."), the iterates $\mathcal{N}$ (resp. $\mathcal{N}_k$) must also be restricted to the local
  diffeomorphism neighborhood $U$ around $\phi^*$ (resp. $W$ around $\phi_k^*$). Even under the
  standing uniqueness assumption of Section 3.3 (line 322), the smooth operator
  $$\mathbf{F}_0(u) = u - \frac{u^3}{1 + u^2} + 0 = \frac{u}{1 + u^2}$$
  is $\mathcal{C}^\infty$ on $\mathbb{R}$, has $\phi^* = 0$ as its unique real zero, and satisfies
  $\mathbf{F}_0'(0) = 1 \ne 0$, yet $\mathcal{N}_m = m + 1$ satisfies $\mathbf{F}_0(\mathcal{N}_m)
  \to 0$ (eventually entering every neighborhood of $0$) while $\mathcal{N}_m \to +\infty$ and
  $|\mathcal{N}_m - 0| / |\mathbf{F}_0(\mathcal{N}_m)| = 1 + (m + 1)^2 \to +\infty$.
- **Counterexample in Lean**:
  `Papers.arxiv_2301_13146.counterexample_global_residual_convergence` in
  `Papers/arxiv-2301.13146/ErrorCorrection.lean`.
- **Amended statements in Lean**:
  `Papers.arxiv_2301_13146.tendsto_of_tendsto_initialDiffOp_zero_on_nhds` and
  `Papers.arxiv_2301_13146.tendsto_and_abs_cumulativeApprox_sub_le_errorCorrectionOp` (together
  with their $\mathbb{R}^n$ generalizations) in `Papers/arxiv-2301.13146/ErrorCorrection.lean`
  establish both local convergence on a neighborhood of $\phi^*$ (resp. $\phi_k^*$) and the
  explicit local Lipschitz and asymptotic `=O[𝓝 φ_k^*]` error bounds.

---

### 3. Section 4.2(i), Equation (9)

- **Source location**: Section 4.2(i), Figure 4 caption (line 515) and Equation (9)
  (lines 520–525), `main.tex`
  (`arXiv:2301.13146v1`).
- **Note**:
  Figure 4 specifies the oscillatory 2D benchmark solution
  $\phi(x, y) = \sin(20x)\sin(20y)$ on $\Omega = [-\pi, \pi]^2$, whose Laplacian is
  $\nabla^2\phi(x, y) = -800\sin(20x)\sin(20y)$, whereas Equation (9) (line 522)
  prints the right-hand side $-800\sin(5x)\sin(5y)$ (retained from the 3D example in Equation (8)).
  At $(x, y) = (\pi/10, \pi/10) \in (-\pi, \pi)^2$, $\nabla^2(\sin(20x)\sin(20y)) = 0 \ne -800 =
  -800\sin(\pi/2)\sin(\pi/2)$.
- **Counterexample in Lean**:
  `Papers.arxiv_2301_13146.not_isDirichletPoissonSolution_poisson2DOscSol_printed` in
  `Papers/arxiv-2301.13146/PoissonBenchmarks.lean`.
- **Amended statements in Lean**:
  `Papers.arxiv_2301_13146.isDirichletPoissonSolution_poisson2DOscSol` and
  `Papers.arxiv_2301_13146.unique_isDirichletPoissonSolution_poisson2DOscSol` prove that
  $\phi(x, y) = \sin(20x)\sin(20y)$ is the unique Dirichlet solution on $[-\pi, \pi]^2$ for the
  repaired right-hand side $-800\sin(20x)\sin(20y)$, while
  `Papers.arxiv_2301_13146.isDirichletPoissonSolution_poisson2DOscPrintedSol` and
  `Papers.arxiv_2301_13146.unique_isDirichletPoissonSolution_poisson2DOscPrintedSol` prove that
  $16\sin(5x)\sin(5y)$ is the unique Dirichlet solution on $[-\pi, \pi]^2$ for the literal printed
  right-hand side $-800\sin(5x)\sin(5y)$.

## Source & Attribution

- **Title**: Enhancing Neural Network Differential Equation Solvers
- **Author**: Matthew J. H. Wright
- **Copyright**: Copyright © 2022 Matthew J. H. Wright (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2301.13146 (`arXiv:2301.13146v1`, December 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical URL: https://creativecommons.org/licenses/by/4.0/ ; legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original work is licensed "as-is" without warranties or
  conditions of any kind, as set forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-2301.13146/` (and
  `Papers/arxiv-2301.13146.lean`) together with `README.md` constitute an
  AI-generated formal mathematical adaptation and translation of statements, constructions, and
  proofs from `arXiv:2301.13146v1` into Lean 4. No endorsement by, or affiliation with, the
  original author or copyright holder is implied.

## Mathematical Scope

All mathematical definitions, lemmas, theorems, corollaries, operator identities, complexity
formulas, and closed-form 2D and 3D Dirichlet Poisson benchmark problems in `arXiv:2301.13146v1`
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero custom axioms or external megatheorems:

- **Universal approximation (`UniversalApprox.lean`)**: single-hidden-layer feedforward networks
  $\mathscr{A}^n(\sigma)$ with output bias (`Papers.arxiv_2301_13146.BiasParams`,
  `Papers.arxiv_2301_13146.singleLayerWidthSet`) and their arbitrary-width union
  $\mathscr{A}(\sigma) = \bigcup_{n=1}^\infty \mathscr{A}^n(\sigma)$
  (`Papers.arxiv_2301_13146.singleLayerSet`) on `EuclideanSpace ℝ (Fin d)`, multi-index partial
  derivatives $\partial_x^{(\alpha)}$ (`Papers.arxiv_2301_13146.euclidPartialDeriv`), and
  Hornik's uniform $C^m$ density theorem on compact domains (Theorem 1).
- **Dirichlet Poisson uniqueness & Deep Galerkin method (`StochasticGalerkin.lean`)**: classical
  Dirichlet Poisson solutions on compact domains $\Omega \subset \mathbb{R}^d$, uniqueness via the
  weak maximum principle (Lemma 2, plus sharpness at $d = 0$), population objective
  $\mathcal{J}(\mathcal{N})$ and zero-objective uniqueness, empirical minibatch Deep Galerkin loss
  $\mathcal{L}(\theta)$ and gradient-descent step, and unbiasedness of the stochastic gradient
  (Lemma 3) in both expectation and measure-theoretic conditional expectation
  $\mathbb{E}[\nabla_\theta\mathcal{L}(\theta_t) \mid \theta_t] =
  \nabla_\theta\mathcal{J}(\mathcal{N}(\cdot; \theta_t))$, instantiated unconditionally on smooth
  shallow neural networks.
- **Objective minimisation & error-correction existence (`ObjectiveMinimization.lean`)**:
  minimisation of $\mathcal{J}(\mathcal{N})$ over $\mathscr{A}(\sigma)$ (Theorem 4)
  proved unconditionally with quantifier order
  $\exists \kappa > 0,\ \forall \epsilon > 0$, semilinear polynomial-growth Young–Hölder gradient
  estimates, $C^m$ universality of sinusoidal networks $\mathscr{A}(\sin)$ for all $m \in \mathbb{N}$,
  and arbitrary-stage Poisson error-correction approximation guarantees.
- **SIREN vs. ReLU dichotomy & random Fourier features (`FourierFeatures.lean`)**: $C^\infty$
  smoothness of deep sinusoidal representation networks (SIRENs), $C^0$ universality vs.
  second-derivative/Laplacian vanishing and approximation failure of ReLU ridge networks on domains
  with nonempty interior, the Fourier feature mapping
  $\gamma(\mathbf{x}) = [\cos(2\pi\mathbf{Bx}), \sin(2\pi\mathbf{Bx})]^T$ (Eq. (4)), exact
  cosine-sum inner-product and shift-invariant Neural Tangent Kernel identities, and exact Gaussian
  expectation $\exp(-2\pi^2\Sigma^2\|\mathbf{x} - \mathbf{x}'\|^2)$ with strict bandwidth
  monotonicity in $\Sigma$.
- **Recursive error correction, inverse function theorem & complexity (`ErrorCorrection.lean`)**:
  Poisson and nonlinear Poisson–Boltzmann error equations, recursive $k$-th order operator
  formulation $\mathbf{F}_k[\phi_k] = 0$ (Eq. (5), Eq. (6)), the identity
  $\mathbf{F}_k[\mathcal{N}_k] = \mathbf{F}_0[\mathcal{N}^{(k)}]$ (Remark), stage collocation loss
  $\mathcal{L}_k$ (Eq. (7)), instantiation on the $C^2(\mathbb{R}^d, \mathbb{R})$ submodule,
  the inverse function theorem on $\mathbb{R}^n$ (Theorem 5), local residual-to-error
  convergence and $\mathcal{O}(|\mathbf{F}_k[\mathcal{N}_k]|)$ bounds (Corollaries 6 and 7), and
  uncached $\Theta(EB(k+1)^2)$ vs. cached $EB(k+1)$ forward-pass counts (Section 5).
- **Analytical 2D and 3D Poisson benchmarks (`PoissonBenchmarks.lean`)**: guarded discrete relative
  error metric and closed-form solution verification and uniqueness on $[-\pi, \pi]^3$ and
  $[-\pi, \pi]^2$ for all three benchmark problems in Section 4 (Eq. (8), Eq. (9), Eq. (10)).

**Empirical boundary**: Section 4 also describes numerical Adam training runs and plots per-epoch
losses and relative errors on CPU hardware (Figures 1–8); those empirical optimization experiments
are computational experiments rather than formal theorems. See `## Formalization Notes` for three statement
discrepancies in `arXiv:2301.13146v1` accompanied by compiling counterexamples and repaired
theorems.

## Section-to-Module Mapping

| Paper Section (`arXiv:2301.13146v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2.1 Universal approximation (Eq. (1), Theorem 1) | `Papers/arxiv-2301.13146/UniversalApprox.lean` | `Papers.arxiv_2301_13146.BiasParams`, `Papers.arxiv_2301_13146.singleLayerSet`, `Papers.arxiv_2301_13146.euclidPartialDeriv`, `Papers.arxiv_2301_13146.exists_mem_singleLayerSet_max_sup_euclidPartialDeriv_sub_lt` |
| §2.2 Poisson's equation & Deep Galerkin method (Eq. (2), Lemmas 2–3) | `Papers/arxiv-2301.13146/StochasticGalerkin.lean` | `Papers.arxiv_2301_13146.IsDirichletPoissonSolution`, `Papers.arxiv_2301_13146.eqOn_of_isDirichletPoissonSolution`, `Papers.arxiv_2301_13146.dgmObjective`, `Papers.arxiv_2301_13146.condExp_gradient_dgmEmpiricalLoss_ae_eq`, `Papers.arxiv_2301_13146.witness_condExp_gradient_dgmEmpiricalLoss_shallowEuclidNet` |
| §2.2 Objective minimisation (Theorem 4), §3.1 $\sin$ $C^m$ density, §3.3 stage existence | `Papers/arxiv-2301.13146/ObjectiveMinimization.lean` | `Papers.arxiv_2301_13146.not_forall_singleLayerSet_laplacian_sub_le_grad_diff`, `Papers.arxiv_2301_13146.exists_kappa_forall_pos_exists_singleLayerSet_dgmObjective_le`, `Papers.arxiv_2301_13146.forall_pos_exists_singleLayerSet_errorCorrection_dgmObjective_lt`, `Papers.arxiv_2301_13146.witness_semilinear_dgmObjective_dim2` |
| §3.1 SIREN vs. ReLU, §3.2 Random Fourier features (Eq. (4)) | `Papers/arxiv-2301.13146/FourierFeatures.lean` | `Papers.arxiv_2301_13146.ANN.contDiff_realizeEuclidScalar_sin`, `Papers.arxiv_2301_13146.not_exists_reluRidgeNet_laplacian_approx`, `Papers.arxiv_2301_13146.fourierFeatureMap`, `Papers.arxiv_2301_13146.integral_normalized_inner_fourierFeatureMap_gaussian`, `Papers.arxiv_2301_13146.witness_gaussian_fourierFeature_kernel` |
| §3.3 Error correction (Eq. (5), Theorem 5, Corollaries 6–7, Eq. (6), Eq. (7)), §5 Complexity | `Papers/arxiv-2301.13146/ErrorCorrection.lean` | `Papers.arxiv_2301_13146.errorCorrectionOp`, `Papers.arxiv_2301_13146.exists_local_inverse_contDiffOn`, `Papers.arxiv_2301_13146.counterexample_global_residual_convergence`, `Papers.arxiv_2301_13146.tendsto_and_abs_cumulativeApprox_sub_le_errorCorrectionOp`, `Papers.arxiv_2301_13146.witness_errorCorrection_corollaries`, `Papers.arxiv_2301_13146.uncachedForwardPasses_bounds` |
| §4 Analytical 3D & 2D Poisson benchmarks (Eq. (8), Eq. (9), Eq. (10)) | `Papers/arxiv-2301.13146/PoissonBenchmarks.lean` | `Papers.arxiv_2301_13146.discreteRelativeError`, `Papers.arxiv_2301_13146.witness_discreteRelativeError_benchmark`, `Papers.arxiv_2301_13146.isDirichletPoissonSolution_poisson3DSol`, `Papers.arxiv_2301_13146.isDirichletPoissonSolution_poisson2DOscSol`, `Papers.arxiv_2301_13146.isDirichletPoissonSolution_poisson2DWavySol` |

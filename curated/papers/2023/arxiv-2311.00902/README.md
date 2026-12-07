# Formalization of `arXiv:2311.00902v1`

Lean 4 formalization of the mathematical definitions, assumptions, lemmas, propositions, and
theorems of Jinchao Feng, Charles Kulick, and Sui Tang, *"Data-Driven Model Selections of
Second-Order Particle Dynamics via Integrating Gaussian Processes with Low-Dimensional Interacting
Structures"* (`arXiv:2311.00902v1`), proved under standard Lean axioms.

## Formalization Notes

All mathematical statements in `Papers/arxiv_2311_00902/` are formalized from the compiled source
`ms.tex` of Jinchao Feng, Charles Kulick, and Sui Tang, *"Data-Driven Model Selections of
Second-Order Particle Dynamics via Integrating Gaussian Processes with Low-Dimensional Interacting
Structures"* (`arXiv:2311.00902v1`, https://arxiv.org/abs/2311.00902), under standard Lean axioms.

### 1. Unequal-Regularization Ratio in the Basis-Coefficient Matrix Formula (Equations (3.5) and (D.9))

- **Compiled location**: Theorem 3.1, equation `(3.5)` (`ms.tex:957–958`), and Appendix D,
  Theorem D.2, equation `(D.9)` (`ms.tex:2335–2336`) together with the factoring step in
  `ms.tex:2392–2393`.
- **Mathematical note**:
  1. The first conclusion of Theorem 3.1 — that for **all** $\lambda^E > 0$, $\lambda^A > 0$, and
     $\sigma > 0$, the Gaussian-process posterior mean $(\bar{\phi}^E, \bar{\phi}^A)$ under the
     rescaled priors $\tilde{K}^E = \frac{\sigma^2 K^E}{MNL\lambda^E}$ and
     $\tilde{K}^A = \frac{\sigma^2 K^A}{MNL\lambda^A}$ coincides with the unique minimizer
     $\phi_{\mathcal{H}_{K^E}\times\mathcal{H}_{K^A}}^{\boldsymbol{\lambda}, M}$ of the regularized
     empirical risk functional $\mathcal{E}^{\boldsymbol{\lambda}, M}$ (equation `(3.3)`)
     — holds in full generality, including when $\lambda^E \neq \lambda^A$. Likewise, the
     normal-equation $2 \times 2$ block matrix system `(D.12)` (`ms.tex:2360–2363`)
     and the Gram factorization identity `(D.13)` (`ms.tex:2370`) hold for all
     $\lambda^E, \lambda^A > 0$.
  2. However, when factoring $\frac{\sigma^2}{MNL\lambda^E}$ out of
     $(\tilde{K}_{\mathbf{f}_{\boldsymbol{\phi}}}(\mathbb{Y}_M, \mathbb{Y}_M) + \sigma^2 I)^{-1}$ in
     `ms.tex:2392–2393` (and solving `(D.12)` in `(D.9)` / `(3.5)`), note that
     $$\tilde{K}_{\mathbf{f}_{\boldsymbol{\phi}}}(\mathbb{Y}_M, \mathbb{Y}_M)
       = \frac{\sigma^2}{MNL\lambda^E} K_{\mathbf{f}_{\phi^E}}(\mathbb{X}_M, \mathbb{X}_M)
       + \frac{\sigma^2}{MNL\lambda^A} K_{\mathbf{f}_{\phi^A}}(\mathbb{Y}_M, \mathbb{Y}_M).$$
     Dividing by $\frac{\sigma^2}{MNL\lambda^E}$ scales the alignment block by the ratio
     $\frac{\lambda^E}{\lambda^A}$ (and symmetrically $\frac{\lambda^A}{\lambda^E}$ on the energy
     block for $\hat{\mathbf{c}}_{r^v}$). Consequently, the exact basis-coefficient vectors for
     general $\lambda^E, \lambda^A > 0$ are
     $$\hat{\mathbf{c}}_{r^x} = \frac{1}{N} \mathbf{r}_{\mathbb{X}_M}^\top
       \left( K_{\mathbf{f}_{\phi^E}}(\mathbb{X}_M, \mathbb{X}_M)
         + \frac{\lambda^E}{\lambda^A} K_{\mathbf{f}_{\phi^A}}(\mathbb{Y}_M, \mathbb{Y}_M)
         + \lambda^E N M L I_{dNML} \right)^{-1} \mathbb{Z}_{\sigma^2, M},$$
     $$\hat{\mathbf{c}}_{r^v} = \frac{1}{N} \mathbf{r}_{\mathbb{V}_M}^\top
       \left( \frac{\lambda^A}{\lambda^E} K_{\mathbf{f}_{\phi^E}}(\mathbb{X}_M, \mathbb{X}_M)
         + K_{\mathbf{f}_{\phi^A}}(\mathbb{Y}_M, \mathbb{Y}_M)
         + \lambda^A N M L I_{dNML} \right)^{-1} \mathbb{Z}_{\sigma^2, M}.$$
     When $\lambda^E = \lambda^A$, $\frac{\lambda^E}{\lambda^A} = \frac{\lambda^A}{\lambda^E} = 1$,
     so $K_{\mathbf{f}_{\phi^E}} + K_{\mathbf{f}_{\phi^A}} = K_{\mathbf{f}_{\boldsymbol{\phi}}}$ and
     equations `(3.5)` and `(D.9)` hold verbatim. When $\lambda^E \neq \lambda^A$, omitting the
     ratios $\frac{\lambda^E}{\lambda^A}$ and $\frac{\lambda^A}{\lambda^E}$ in `(3.5)` / `(D.9)`
     generally disagrees with both the empirical risk minimizer and the Gaussian-process posterior
     mean.
  3. Also, in equations `(3.4)` (`ms.tex:952`) and `(D.7)` (`ms.tex:2326`), the second component is
     written with the index notation $(r^x, r^v) \in r_{\mathbb{X}_M} \times r_{\mathbb{V}_M}$ to
     indicate paired position and velocity differences along the same $MLN^2$ ordered agent pairs
     $(m, l, i, j)$ (rather than an $MLN^2 \times MLN^2$ Cartesian double sum), matching the
     length-$MLN^2$ vector $\hat{\mathbf{c}}_{r^v} \in \mathbb{R}^{MLN^2}$ in `(3.5)` and `(D.9)`.
- **Formalization & counterexample**:
  - `Papers.arxiv_2311_00902.representer_theorem` and
    `Papers.arxiv_2311_00902.krrMinimizer_eq_basis_sum` in
    `Papers/arxiv_2311_00902/Representer.lean` prove the exact equivalence and basis-coefficient
    representation for all $\lambda^E, \lambda^A > 0$, and
    `Papers.arxiv_2311_00902.representerCoeff_eq_unscaled_of_eq` recovers the verbatim `(3.5)` /
    `(D.9)` formula when $\lambda^E = \lambda^A$.
  - `Papers.arxiv_2311_00902.representer_unequal_lambda_counterexample` in
    `Papers/arxiv_2311_00902/Representer.lean` constructs a genuine Mercer-kernel RKHS instance
    satisfying Assumption 3.1 ($R = 1$, $d = 1$, $N = 2$, $M = L = 1$, $K^E = K^A \equiv 1$,
    $\lambda^E = 1/2$, $\lambda^A = 1$, positions $(0, 1)$, velocities $(0, 1)$, observation
    $(1, -1)$) where the unique minimizer of $\mathcal{E}^{\boldsymbol{\lambda}, 1}$ (and the
    rescaled Gaussian-process posterior mean) evaluates to $(4/7, 2/7)$, whereas the unscaled
    formula `(3.5)` / `(D.9)` evaluates to $(1/2, 1/3) \neq (4/7, 2/7)$.

### 2. Coercivity Does Not Transfer Under Bare Measure Equivalence (`ms.tex:1017`)

- **Compiled location**: Section 3.2.1, `ms.tex:1017` (*"Finally, we remark that the coercivity
  condition (3.10) holds on measure pairs $(\rho_1, \rho_2)$ equivalent to
  $(\tilde\rho_r^E, \tilde\rho_r^A)$."*), under the definition of measure equivalence in
  `ms.tex:607` (mutual absolute continuity: $\rho_1 \ll \tilde{\rho}_r^E \ll \rho_1$ and
  $\rho_2 \ll \tilde{\rho}_r^A \ll \rho_2$).
- **Mathematical note**:
  1. Mutual absolute continuity alone does not preserve coercivity (`(3.10)`), even
     when $(\rho_1, \rho_2)$ are probability measures. Because the exploration measure
     $\tilde{\rho}_r^E$ integrates pairwise distances weighted by $r^2$ (`(3.8)`), near
     $r = 0$ a mutually absolutely continuous probability measure $\rho_1 = Z_1 w \, \tilde{\rho}_r^E$
     can carry an unbounded Radon–Nikodym derivative (for instance $w(r) = r^{-2}$ on $(0, 1]$),
     inflating $\|\varphi^E\|_{L^2(\rho_1)}^2$ arbitrarily relative to
     $\|\varphi^E\|_{L^2(\tilde{\rho}_r^E)}^2$ on compactly supported RKHS elements.
  2. Coercivity *does* transfer whenever $\rho_1, \rho_2$ are boundedly dominated by the
     exploration measures ($\rho_1 \le C_1 \tilde{\rho}_r^E$ and $\rho_2 \le C_2 \tilde{\rho}_r^A$
     for constants $C_1, C_2 > 0$, i.e. bounded Radon–Nikodym densities
     $d\rho_1 / d\tilde{\rho}_r^E \le C_1$, $d\rho_2 / d\tilde{\rho}_r^A \le C_2$), yielding adjusted
     coercivity constants $c_E / C_1, c_A / C_2 > 0$.
- **Formalization & counterexample**:
  - `Papers.arxiv_2311_00902.exists_equiv_measures_not_coercive` in
    `Papers/arxiv_2311_00902/IllPosedness.lean` constructs an explicit uniform-cube model ($R = 1$,
    $d = 1$, $N = 2$, $\mu_X = \mu_V = \mathrm{Unif}([0, 1])$) and Mercer-kernel RKHSs satisfying all
    standing assumptions (`MercerKernelAssump`, `SatisfiesCoercivity`, `IsNonDegeneratePairMeasure`)
    together with probability measures $(\rho_1, \rho_2)$ mutually absolutely continuous with
    $(\tilde{\rho}_r^E, \tilde{\rho}_r^A)$ (using $w(r) = r^{-2}$ on $(0, 1]$ and a dyadic
    bump-hat Mercer kernel) for which **no** coercivity constants $c_1, c_2 > 0$ exist.
  - `Papers.arxiv_2311_00902.coercivity_bound_of_measure_domination` and
    `Papers.arxiv_2311_00902.exists_coercivity_of_measure_domination` in
    `Papers/arxiv_2311_00902/ExplorationMeasures.lean` formalize the bounded-domination transfer.

### 3. Notational Clarifications for Harmless Source Typos

- Equation `(3.3)` (`ms.tex:948`) omits the $1/N$ agent normalization present in equations `(1.3)`
  (`ms.tex:597`), `(1.4)` (`ms.tex:602`), and the Appendix D empirical risk definition; the
  formalization retains the $1/(LMN)$ empirical normalization throughout (`EmpiricalTrajSpace`,
  `regularizedEmpiricalRisk_eq_sum`), matching Appendix D, equation `(D.12)`, and `(3.5)`/`(D.9)`.
- `ms.tex:1886` writes $\sigma^2 \boldsymbol{\epsilon}^{(m,l)}$ where `ms.tex:660, 1901, 1918` take
  noise variance $\sigma^2$; `ms.tex:1904` omits the scalar mass $\mathbf{m}$ restored in
  `ms.tex:1908–1910` (both general `mMass` and `mMass = 1` statements are formalized);
  `ms.tex:1979–1980` writes $\mathbf{r}_{ij}$ for the summation dummy index $\mathbf{r}_{ik}$
  ($k \neq i$); and `ms.tex:2355` prints $r_{\mathbb{X}_M} \times r_{\mathbb{X}_M}$
  for $r_{\mathbb{X}_M} \times r_{\mathbb{V}_M}$.

## Source & Attribution

- **Title**: *Data-Driven Model Selections of Second-Order Particle Dynamics via Integrating Gaussian Processes with Low-Dimensional Interacting Structures*
- **Author(s)**: Jinchao Feng, Charles Kulick, Sui Tang
- **Copyright**: Copyright © 2023 Jinchao Feng, Charles Kulick, Sui Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.00902 (`arXiv:2311.00902v1`); arXiv stat.ML (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled mathematical theorem, proposition, lemma, definition, assumption, and analytic
property in `ms.tex` (Sections 1–3 and Appendices A, C, and D) is formalized on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`RKHS`, `IsGaussianProcess`,
`IsMeanCovGaussianProcess`, `multivariateGaussian`, `multivariateGaussianPDFReal`, `mvnNegLogLik`,
`TauCeti.cholesky`, `condDistrib`, `IsCompactOperator`, and Bochner `Lp` spaces) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or unproved
conjecture hypotheses. Mathematical discrepancies in `arXiv:2311.00902v1` are documented with
compiling genuine-carrier counterexamples and adjusted formulations in `## Formalization Notes`:

- **Module `Defs.lean`**: $N$-agent position and phase-space configurations in $\mathbb{R}^d$,
  energy- and alignment-based radial interaction force fields $\mathbf{f}_{\boldsymbol{\phi}}$
  (equations `(1.1)`, `(1.2)`, and `(3.1)`), Mercer-kernel RKHS hypotheses (Assumption 3.1,
  `ms.tex:937–940`), exploration measures $\tilde{\rho}_r^E, \tilde{\rho}_r^A$ (equations
  `(3.8)`–`(3.9)`), normalized state $L^2(\rho_{\mathbf{Y}})$ norm (equation `(1.4)`), RKHS
  coercivity (Definition 3.1), and open-positivity non-degeneracy (Assumption 3.2).
- **Module `EmpiricalSpace.lean`**: Trajectory vectorization maps, block-diagonal pairwise
  difference matrices $\mathbf{r}_{\mathbb{X}_M}, \mathbf{r}_{\mathbb{V}_M}$, Gram factorization
  (equation `(D.13)`, `ms.tex:2370`), interaction-force covariance and cross-covariance matrices,
  and the weighted empirical trajectory Hilbert space (equation `(1.3)`, `ms.tex:597`).
- **Module `GaussianPrior.lean`**: Independent centered Gaussian-process priors (`ms.tex:634–640`,
  bridged to `IsMeanCovGaussianProcess`), the two-time joint Gaussian prior law and block covariance
  formula (Lemma A.1), the noisy trajectory marginal Gaussian law and negative log marginal
  likelihood via `ProbabilityTheory.mvnNegLogLik` (Proposition A.2, equation `(2.5)`), kriging
  posterior formulas (`simpleKrigingPredMean`, `simpleKrigingPredCov`), exact partial derivatives of
  the log marginal likelihood with respect to $\boldsymbol{\alpha}$, $\boldsymbol{\theta}$, and
  $\sigma$ (Proposition A.3, equations `(A.13)`–`(A.15)`), and the preconditioned log-determinant
  decomposition (`ms.tex:879`).
- **Module `GaussianPosterior.lean`**: Joint Gaussian marginal and regular conditional distribution
  with Schur-complement covariance (Lemma D.3), the predictive Gaussian posterior distribution of
  $\phi^E(r^*)$ and $\phi^A(r^*)$ given noisy trajectory observations (Theorem A.4,
  `ms.tex:1948–1961`, equations `(2.8)`–`(2.9)`), lower-triangular positive-diagonal Cholesky
  factorization via `TauCeti.cholesky`, and exact algebraic equivalence of the Cholesky posterior
  formulas in Algorithm 1 (`ms.tex:789–809`).
- **Module `SamplingOperator.lean`**: Continuous linear empirical sampling operator $A_M$, explicit
  finite-rank adjoint $A_M^*$ and normal operator $B_M = A_M^* A_M$, and existence, uniqueness, and
  normal-equation formula $(B_M + \boldsymbol{\lambda})^{-1} A_M^* \mathbb{Z}_{\sigma^2, M}$ for the
  minimizer of the regularized empirical risk $\mathcal{E}^{\boldsymbol{\lambda}, M}$ (Proposition D.1
  and equation `(3.3)`).
- **Module `Representer.lean`**: Basis-expansion representation and normal-equation block matrix
  identities for the kernel ridge minimizer (Theorem D.2, equation `(D.12)`), the two-kernel
  Representer Theorem equating the Gaussian-process posterior mean under rescaled priors
  $\tilde{K}^E = \frac{\sigma^2 K^E}{MNL\lambda^E}, \tilde{K}^A = \frac{\sigma^2 K^A}{MNL\lambda^A}$
  with the empirical risk minimizer for all $\lambda^E, \lambda^A > 0$ (Theorem 3.1), the general
  $(\lambda^E, \lambda^A)$-weighted basis-coefficient formula, its verbatim reduction to equations
  `(3.5)` / `(D.9)` when $\lambda^E = \lambda^A$, a concrete Mercer-kernel RKHS counterexample when
  $\lambda^E \neq \lambda^A$ (`## Formalization Notes` §1), and a joint product probability-space
  witness (`exists_joint_gp_krr_witness`) realizing the GP prior, noise, predictive conditional
  distributions, and Representer Theorem simultaneously.
- **Module `ExplorationMeasures.lean`**: Integral identities and finiteness of $\tilde{\rho}_r^E$
  and $\tilde{\rho}_r^A$, continuous embedding of $\mathcal{H}_{K^E} \times \mathcal{H}_{K^A}$ into
  $L^2(\tilde{\rho}_r^E) \times L^2(\tilde{\rho}_r^A)$, boundedness of the forward operator $A$ into
  $L^2(\rho_{\mathbf{Y}})$ (`ms.tex:991–993`), inverse Lipschitz stability on the range under
  coercivity, coercivity transfer under bounded Radon–Nikodym measure domination (the adjusted
  formulation of `ms.tex:1017`; `## Formalization Notes` §2), and injectivity of $A$ on
  $\mathcal{H}_{K^E} \times \mathcal{H}_{K^A}$ under coercivity and Assumption 3.2 (`ms.tex:1027`).
- **Module `Coercivity.lean`**: Expectation nonnegativity of difference products for three i.i.d.
  random vectors (Lemma C.2), the i.i.d. compact-support coercivity theorem with sharp constant
  $\frac{N-1}{N^2}$ (Theorems 3.3 and C.1), and joint satisfiability of Assumptions 3.1 and 3.2,
  coercivity, and RKHS injectivity for uniform cube distributions (`ms.tex:1025`).
- **Module `IllPosedness.lean`**: Compactness of the forward interaction operator
  $A : \mathcal{H}_{K^E} \times \mathcal{H}_{K^A} \to L^2(\rho_{\mathbf{Y}})$ via Arzelà–Ascoli
  (`isCompactOperator_forwardOpRKHS`), impossibility of a coercive lower bound or bounded linear
  left inverse when $\mathcal{H}_{K^E} \times \mathcal{H}_{K^A}$ is infinite-dimensional
  (`not_bounded_below_forwardOpRKHS`, `not_exists_leftInv_forwardOpRKHS`; `ms.tex:1027`), and an
  explicit uniform-cube counterexample (`exists_equiv_measures_not_coercive`;
  `## Formalization Notes` §2) refuting coercivity transfer under bare mutual absolute continuity
  (`ms.tex:1017`).

Empirical ODE simulation error tables, real fish trajectory benchmarks, and floating-point iterative
acceleration pseudocode in Sections 4–5 and Appendix B (the PCG, stochastic trace estimation, and
Nyström preconditioner algorithms) are numerical experiments rather than mathematical theorems and are
outside the theorem scope.

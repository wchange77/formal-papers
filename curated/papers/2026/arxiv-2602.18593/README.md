# Sparse Dictionary-Based Solution of Dynamic Inverse Problems (`arXiv:2602.18593v1`)

Lean 4 formalization of the mathematical models, spatiotemporal Kronecker dictionaries, hierarchical
Bayesian sparsity-promoting priors, Iterative Alternating Sequential (IAS) block coordinate descent
algorithm, and compressed sensing Alternating Direction Method of Multipliers (ADMM) baseline from
`arXiv:2602.18593v1`.

## Source & Attribution

- **Title**: *Sparse Dictionary-Based Solution of Dynamic Inverse Problems*
- **Authors**: Aidan Mason-Mackay, Daniela Calvetti, Erkki Somersalo, Antti Aarnio, Mikko Kettunen,
  Ekaterina Paasonen, Olli Gröhn, and Ville Kolehmainen
- **Copyright**: Copyright © 2026 Aidan Mason-Mackay, Daniela Calvetti, Erkki Somersalo, Antti
  Aarnio, Mikko Kettunen, Ekaterina Paasonen, Olli Gröhn, and Ville Kolehmainen (retained under the
  source license)
- **Source**: [https://arxiv.org/abs/2602.18593](https://arxiv.org/abs/2602.18593), formalized from
  version `arXiv:2602.18593v1` (2026-02-20, `Spotlight_Arxiv.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided "as-is" without warranties of any
  kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the
  `CC BY 4.0` legal code.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2602_18593/`, the
  umbrella module `Papers/arxiv_2602_18593.lean`, and the accompanying `README.md` file are an
  AI-generated formalization adapted from `arXiv:2602.18593v1`, translating the paper's mathematical
  definitions, derivations, algorithms, and convergence properties into machine-checked Lean 4
  theorems. No endorsement by, or affiliation with, the original authors or copyright holders is
  implied.

## Mathematical Scope

- **Formalized sections**:
  - **Section 1 (`Introduction`) & Section 5.3 (`Hyperparameters`)**: Joint strict convexity of the
    IAS Gibbs objective without rank assumptions on the forward/dictionary operator, existence and
    uniqueness of the global Maximum A Posteriori (MAP) minimizer, global convergence of the
    two-stage IAS sequence to the MAP minimizer from any positive initial variance vector, single-step
    exactness at zero background, expectation $\beta \vartheta = (\frac{3}{2} + \eta)\vartheta \to
    \frac{3}{2}\vartheta$ of the Gamma hyperprior, and the $\eta \to 0^+$ limit of both the profile
    Gibbs functional and the IAS MAP solution toward the weighted $\ell_1$-penalized problem.
  - **Section 2 (`Problem Definition`)**: Time-series state and
    observation matrices, equivalence between per-frame forward systems and the vectorized
    block-diagonal system, Hermitian positive-definite Kronecker noise covariances $I_{N_T} \otimes
    \Gamma$, spectral whitening $I_{N_T} \otimes \Gamma^{-1/2}$, and the whitened dictionary
    Gaussian likelihood misfit.
  - **Section 3 (`Derivation of the Spatiotemporal Dictionary`)**:
    Columnwise spatial and rowwise temporal dictionary factorizations, reconciled spatiotemporal
    factorization $X = S Z E^T$, Kronecker dictionary $W = E \otimes S$ via column-stacking
    vectorization, and equivalence between explicit Kronecker multiplication and the matrix-free
    forward and conjugate-transpose operators (`Algorithms 2–3`), including exact Hilbert-space adjointness.
  - **Section 4 (`Sparsity-Promoting Hierarchical Bayesian Model`)**: Normalized
    real and circularly symmetric complex conditionally Gaussian priors, independent Gamma
    hyperpriors, joint Bayes posterior factorization into the Gibbs energy, and equivalence between
    posterior density maximization and Gibbs energy minimization on the positive variance orthant.
  - **Section 5 (`The Iterative Alternating Sequential Algorithm`)**: Stage 1
    stacked least-squares and whitened change of variables $\mathbf{z} = L_{\boldsymbol{\theta}}^{1/2}
    \boldsymbol{\zeta}$, unconditional positive definiteness and unique solvability of the normal
    equations $(A_{\boldsymbol{\theta}}^H A_{\boldsymbol{\theta}} + I)\boldsymbol{\zeta} =
    A_{\boldsymbol{\theta}}^H \mathbf{b}$, Stage 2 quadratic optimality and closed-form positive root,
    and reconciled `Algorithm 1`.
  - **Section 6 (`Results`, lines 516–554)**: Invertible first-order backward
    finite-difference matrix $L$, exact inverse cumulative-sum temporal dictionary $E = L^{-1}$,
    zero-past initial-frame identity, and a concrete multi-frame 2-point orthonormal Haar +
    cumulative-sum dynamic inverse problem benchmark instantiating both IAS and ADMM.
  - **Appendix (`Baseline Comparison: ADMM`)**: Dual-penalty compressed sensing
    cost convexity, stacked constraint splitting $H\mathbf{x} - \mathbf{q} = 0$, scaled augmented
    Lagrangian bridge to `PaperLib.Optimization.ADMM`, normal-equation and soft-thresholding
    subproblem characterizations, and global $O(1/N)$ ergodic convergence.
- **Empirical experiments boundary**: Subsections 6.1–6.2 (`Spotlight_Arxiv.tex`, lines 548–607,
  Figures 1–6) report numerical reconstructions, SSIM sensitivity heatmaps, and runtime curves on
  external experimental micro-CT (`STEMPO`) and rat brain glioma `DCE-MRI` datasets; these empirical
  evaluations on external measurement files are outside the scope of mathematical formalization.

## Module Architecture & Section Correspondence

| Source section (`Spotlight_Arxiv.tex`) | Lean module | Core mathematical content |
| :--- | :--- | :--- |
| Section 2, Section 3, Algorithms 2–3, Section 6 | [`ForwardDictionary.lean`](Papers/arxiv_2602_18593/ForwardDictionary.lean) | Block-diagonal forward operator, Kronecker covariance whitening, spatiotemporal Kronecker dictionary $E \otimes S$, matrix-free forward/adjoint operators, and temporal finite-difference / cumulative-sum inverse pair |
| Section 4, Section 5.3 (`Hyperparameters`) | [`HierarchicalPriors.lean`](Papers/arxiv_2602_18593/HierarchicalPriors.lean) | Normalized real and complex conditionally Gaussian prior densities, Mathlib/TauCeti Gaussian bridges, i.i.d. Gamma hyperprior, expectation $\beta\vartheta$, and $\eta \to 0^+$ hyperparameter limits |
| Section 4, Section 5.3 (`Hyperparameters`) | [`HierarchicalBayesian.lean`](Papers/arxiv_2602_18593/HierarchicalBayesian.lean) | Joint Bayes posterior densities and `gibbsDensity` bridge, Gibbs energy factorization, perspective identity, joint strict convexity, sublevel compactness, and unique MAP existence |
| Section 1, Section 5, Section 5.3, Section 6 | [`IASAlgorithm.lean`](Papers/arxiv_2602_18593/IASAlgorithm.lean) | IAS Stages 1–2, positive-definite normal equations, closed-form variance update, two-stage block descent, global convergence to `iasMAP`, zero-background exactness, $\eta \to 0^+$ $\ell_1$ MAP limit, and Haar–cumsum benchmark |
| Appendix | [`CompressedSensingADMM.lean`](Papers/arxiv_2602_18593/CompressedSensingADMM.lean) | Dual-transform compressed sensing objective, stacked equality splitting, scaled augmented Lagrangian, normal-equation and soft-thresholding subproblems, global minimizer existence, and $O(1/N)$ ergodic convergence |
| Sections 3, 5.2, and Appendix statement discrepancies | [`Errata.lean`](Papers/arxiv_2602_18593/Errata.lean) | Counterexamples on concrete non-degenerate carriers and sharp repaired theorems for sign, scaling, and transpose discrepancies |

## Formalization Notes

The following minor notational, sign, scaling, and transpose discrepancies in
`Spotlight_Arxiv.tex` (`arXiv:2602.18593v1`) are reconciled in the
Lean formalization and verified with concrete counterexamples and repaired theorems in
[`Errata.lean`](Papers/arxiv_2602_18593/Errata.lean):

1. **IAS Stage 2 hyperparameter sign and inverse-variance sign (`Spotlight_Arxiv.tex`, Section 5.2,
   lines 439–455, vs. Section 5.3, line 504)**:
   - Section 4 (`\label{eqn:Gibbs}`, lines 380–381) writes the log-variance term as
     $\sum_{i=1}^P (\theta_i / \vartheta + (3/2 - \beta)\ln(\theta_i))$. Section 5.2
     (`\label{eqn:IAS2}`, lines 439–441) introduces the shorthand $\eta = 3/2 - \beta$ with
     $+\eta\ln(\theta_i) + (z_i)^2 / (2\theta_i)$, writes $-\frac{z_i^2}{2}\theta_i^{-1}$ in line
     446, differentiates it as $\frac{1}{\vartheta} - \eta \theta_i^{-1} - \frac{z_i^2}{2\theta_i^2}
     = 0$ in line 450, and states the closed-form root (`\label{eqn:Stage2Analytic}`, line 454),
     whereas Section 5.3 (line 504) defines $\eta = \beta - 3/2 > 0$.
   - The negated inverse-variance expression in line 446 diverges to $-\infty$ as $\theta_0 \to 0^+$
     for any $\vartheta > 0$, $\eta \in \mathbb{R}$, and $z_0 \neq 0$
     (`Papers.arxiv_2602_18593.tendsto_iasStage2_neg_term_atBot`,
     `Papers.arxiv_2602_18593.not_exists_isMinOn_iasStage2_neg_term`), and using
     $\eta = 3/2 - \beta$ in `\label{eqn:Stage2Analytic}` fails to minimize `\label{eqn:IAS2}`
     whenever $\eta \neq 0$ and $z_0 \neq 0$ (both for $3/2 < \beta$, e.g. at
     $(\vartheta, \beta, z_0) = (1, 5/2, \sqrt{2})$, and for $0 < \beta < 3/2$, e.g. at
     $(\vartheta, \beta, z_0) = (1, 1/2, \sqrt{2})$;
     `Papers.arxiv_2602_18593.not_isMinOn_iasStage2_flipped_eta_gt_three_halves`,
     `Papers.arxiv_2602_18593.not_isMinOn_iasStage2_flipped_eta_lt_three_halves`).
   - Adopting Section 5.3's positive sparsity parameter $\eta = \beta - 3/2 > 0$ (so
     $3/2 - \beta = -\eta$ and the componentwise objective is
     $\theta_i/\vartheta - \eta\ln(\theta_i) + \lVert z_i \rVert^2 / (2\theta_i)$) makes
     `\label{eqn:Stage2Analytic}` the unique global minimizer on $(0, \infty)$
     (`Papers.arxiv_2602_18593.isMinOn_iasStage2_iff_eq_closedForm` and
     `Papers.arxiv_2602_18593.isMinOn_iasGibbsEnergy_snd_iff_eq_iasThetaUpdate`).

2. **Prior-variance scaling in `Algorithm 1` Step 2 (`Spotlight_Arxiv.tex`, Section 5.2, lines
   467–468)**:
   - Step 1 solves $(A_{\boldsymbol{\theta}_{(k)}}^H A_{\boldsymbol{\theta}_{(k)}} + I)
     \boldsymbol{\zeta}_{(k)} = A_{\boldsymbol{\theta}_{(k)}}^H \hat{\mathbf{b}}$ with
     $\mathbf{z}_{(k)} = L_{\boldsymbol{\theta}_{(k)}}^{1/2} \boldsymbol{\zeta}_{(k)}$, while Step 2
     writes $\boldsymbol{\zeta}_{(k+1)}^2 / (2\vartheta)$ without $\boldsymbol{\theta}_{(k)}$
     under the square root (and indexes $\boldsymbol{\zeta}$ at $k+1$). Because
     $\lvert z_{(k),i} \rvert^2 = \theta_{(k),i} \lvert \zeta_{(k),i} \rvert^2$, omitting
     $\theta_{(k),i}$ does not minimize the Stage 2 Gibbs energy whenever $\theta_{(k),i} \neq 1$
     and $\zeta_{(k),i} \neq 0$ (e.g. on $A = 1$, $\vartheta = 2$, $\eta = 1$, $\theta_{(k)} = 4$,
     $\hat{b} = 5$, yielding $1 + \sqrt{5}$ instead of $1 + \sqrt{17}$;
     `Papers.arxiv_2602_18593.not_isMinOn_iasGibbsEnergy_unscaled_step2`).
   - Including $\theta_{(k),i}$ under the radical recovers the exact Stage 2 minimizer
     (`Papers.arxiv_2602_18593.variance_weighted_step2_eq_stage2_closedForm`,
     `Papers.arxiv_2602_18593.isMinOn_iasGibbsEnergy_variance_weighted_step2`, and
     `Papers.arxiv_2602_18593.iasThetaUpdate_iasDiagSqrt_mulVec`).

3. **Penalty factor $\rho$ in the scaled-form ADMM dual update (`Spotlight_Arxiv.tex`, Appendix,
   lines 642, 649 & 658)**:
   - The Appendix uses the scaled dual variable $\mathbf{u} = \frac{1}{\rho}\boldsymbol{\lambda}$ in
     the augmented Lagrangian and in both primal updates, but writes $\mathbf{u}^{(k+1)} =
     \mathbf{u}^{(k)} + \rho(H\mathbf{x}^{(k+1)} - \mathbf{q}^{(k+1)})$ with an extra factor
     $\rho$. On the positive-definite 1D instance $\hat{F} = I_1$, $\hat{b} = 10$, $\mu_1 = \mu_2
     = 1$, $H_1 = H_2 = I_1$, and $\rho = 3$ from $(\mathbf{q}^{(0)}, \mathbf{u}^{(0)}) = (0, 0)$,
     this raw dual step fails to converge to the unique minimizer $x^* = 8$ or any finite limit
     (`Papers.arxiv_2602_18593.not_tendsto_of_isCsPaperRawAdmmTrajectory`,
     `Papers.arxiv_2602_18593.csPaperRawDualUpdate_divergence_counterexample`).
   - Removing the extra factor $\rho$ gives the unit-step scaled dual update
     $\mathbf{u}^{(k+1)} = \mathbf{u}^{(k)} + (H\mathbf{x}^{(k+1)} - \mathbf{q}^{(k+1)})$
     (`Papers.arxiv_2602_18593.IsCsAdmmTrajectory`), which guarantees global $O(1/N)$ ergodic
     convergence for every $\rho > 0$
     (`Papers.arxiv_2602_18593.csAdmm_stacked_csObjective_ergodic_rate` and
     `Papers.arxiv_2602_18593.csPaperRawDualUpdate_repaired_convergence`).

4. **Transpose in the intermediate temporal coefficient relation (`Spotlight_Arxiv.tex`, Section 3,
   lines 302–310)**:
   - Reconciling $X = S\Omega$, $X^T = E\Xi$ (`X = \Xi^T E^T`), and $X = S Z E^T$ requires
     $\Xi = (S Z)^T$ rather than $S Z = \Xi$
     (`Papers.arxiv_2602_18593.exists_invertible_spatiotemporal_transpose_counterexample`,
     repaired in `Papers.arxiv_2602_18593.spatiotemporal_ansatz_reconcile`).

5. **Real vs. complex conditionally Gaussian determinant prefactor (`Spotlight_Arxiv.tex`, Section 4, lines 348–381)**:
   - Equation `\label{eq:CondGauss}` writes the prefactor $\prod_{i=1}^P \theta_i^{-1/2}$
     (contributing $-\frac{1}{2}\sum_{i=1}^P \ln(\theta_i)$ and $3/2 - \beta$ in `\label{eqn:Gibbs}`)
     alongside $\mathrm{Re}(z_i)^2 + \mathrm{Im}(z_i)^2$. For real coefficients $z : P \to \mathbb{R}$,
     the normalized 1D Gaussian product yields $3/2 - \beta$ (`exp_neg_iasGibbsEnergy_real`),
     whereas for circularly symmetric complex coefficients $z : P \to \mathbb{C}$ with independent
     $\mathcal{N}(0, \theta_i)$ real and imaginary parts, the normalized 2D Gaussian product has
     prefactor $\prod_{i=1}^P (2\pi \theta_i)^{-1}$ and yields $2 - \beta$
     (`exp_neg_iasGibbsEnergy_complex`). Both cases unify in `iasGibbsEnergy b A ϑ η`.

6. **Minor dimension notation normalized by dependent matrix types (`Spotlight_Arxiv.tex`, Section 2,
   lines 224–225, 238; Section 3, line 297)**:
   - The prose writes $\boldsymbol{\epsilon}^{(t)} \in \mathbb{C}^{N_P}$, $\Gamma \in
     \mathbb{C}^{N_T \times N_T}$, swaps $M = N_P N_T$ with $N = N_D N_T$, and writes
     $1 \le j \le N_s$ instead of $N_p$; Lean's typed matrices `Matrix nD nP ℂ` and
     `Matrix (nT × nD) (nT × nP) ℂ` enforce the compatible row and column index types directly.

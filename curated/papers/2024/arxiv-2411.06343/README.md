# A Novel Algorithm for Optimizing Bundle Adjustment in Image Sequence Alignment

Lean 4 formalization of the mathematical models, algorithms, and convergence theory in Hailin Xu, Hongxia Wang, Renmin Han, and Huanshui Zhang, *"A novel algorithm for optimizing bundle adjustment in image sequence alignment"* (`arXiv:2411.06343v2`, `2025-04-01`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization notes and statement discrepancies identified while formalizing Hailin Xu, Hongxia Wang, Renmin Han, and Huanshui Zhang, *"A novel algorithm for optimizing bundle adjustment in image sequence alignment"* (`arXiv:2411.06343v2`, `2025-04-01`, compiled source `main.tex`). All declarations referenced below reside in `namespace Papers.arxiv_2411_06343`.

### 1. Algorithm 1, Line 127: Gain Ratio Numerator Sign and Symbol

- **Location**: Section 2.1, Algorithm 1 (`main.tex`, line 127), compared with Equation (4) (`\label{etak}`, line 87).
- **Note**: Equation (4) defines the trust-region gain ratio using the scalar objective $\Phi(x) = \frac{1}{2} \|\varphi(x)\|^2$ as
  $$\xi_k = \frac{\Phi(x_{k+1}) - \Phi(x_k)}{P(d_k) - \Phi(x_k)},$$
  where $P(d_k) - \Phi(x_k) < 0$ at any non-stationary step. Line 127 of Algorithm 1 prints
  $$\xi_k = \frac{\varphi(x_k) - \varphi(x_{k+1})}{P(d_k) - \varphi(x_k)},$$
  which substitutes the residual vector $\varphi$ for the scalar objective $\Phi$ and reverses the numerator subtraction order.
- **Formalization & Counterexamples** (`Papers/arxiv_2411_06343/LevenbergMarquardt.lean`):
  - `lmGainRatio` implements Equation (4) and `lmIterStep` uses `lmGainRatio`.
  - `alg1ReversedGainRatio_eq_neg_lmGainRatio` proves that reversing the numerator negates $\xi_k$ everywhere; `lmDampingUpdate_affine_discrepancy` and `exists_fin_two_gainRatio_discrepancy` prove that on every non-stationary affine problem Equation (4) yields $\xi_k = 1 > 0.75$ ($\mu_{k+1} = 0.1 \mu_k$) while the reversed numerator yields $\xi_k = -1 < 0.25$ ($\mu_{k+1} = 10 \mu_k$).
  - `fin_one_literal_phi_gainRatio_discrepancy` exhibits an explicit $1 \times 1$ linear witness ($\varphi(x) = x$, $x_0 = 2$, $\mu_0 = 1$) where Equation (4) gives $\xi_0 = 1$ ($\mu_1 = 0.1$) whereas the literal expression with $\varphi$ gives $\xi_0 = -2/3 < 0.25$ ($\mu_1 = 10$).

### 2. Equation (14): Lower Summation Index in the Optimal Control Objective

- **Location**: Section 3.2, Equation (14) (`\label{OCP}`, `main.tex`, line 264).
- **Note**: Equation (14) prints the performance index starting at $k = 1$,
  $$\sum_{k=1}^N \left(f(x_k) + \frac{1}{2} d_k^\top R d_k\right) + f(x_{N+1}), \qquad x_{k+1} = x_k + d_k,$$
  which omits the control-energy penalty $\frac{1}{2} d_0^\top R d_0$ on the initial control $d_0$ even though $x_1 = x_0 + d_0$ depends on $d_0$ and the Pontryagin optimal controller in Equation (15) ($k = 0, \dots, N$) includes $d_0 = -R^{-1} \sum_{i=1}^{N+1} \nabla f(x_i)$.
- **Formalization & Counterexamples** (`Papers/arxiv_2411_06343/OptimalControlProblem.lean`):
  - `ocpObjective` includes the $k = 0$ stage cost $\frac{1}{2} d_0^\top R d_0$, under which `ocp_optimal_controller` and `existsUnique_ocpObjective_min` recover Equation (15).
  - `literalOCPObjective_counterexample_quadratic` proves for $f(x) = \frac{1}{2} x^2$, $N = 1$, $R = 1$, $x_0 = 1$ that the literal $k = 1$ sum does not achieve its minimum at the Equation (15) controller, and `literalOCPObjective_not_bddBelow_linear` proves that for $f(x) = x$ the literal $k = 1$ sum is unbounded below.

### 3. Equations (18)–(19): Terminal Gradient and Lower Summation Index

- **Location**: Section 3.2, Equations (18)–(19) (`\label{taysum}`, `main.tex`, lines 286–287).
- **Note**:
  1. Equation (18) prints $d_N(x_k) = [R + H(x_k)]^{-1} f(x_N)$, writing the scalar objective value $f(x_N)$ instead of the gradient vector $\nabla f(x_N)$ (matching $d_0(x_k) = [R + H(x_k)]^{-1} \nabla f(x_k)$ in Equation (21) and Algorithm 2 line 312).
  2. Equation (19) prints the backward sum starting at $i = k + 1$ rather than $i = l + 1$ for $l = N - 1, \dots, k$.
- **Formalization & Counterexamples** (`Papers/arxiv_2411_06343/OptimalControlProblem.lean`):
  - `repairedTaylorBackward` uses the terminal gradient $\nabla f(x_k)$ and sums over $l < i \le N$, and `repairedTaylorBackward_sub_eq_ocaDir` proves exact agreement with the forward direction `ocaDir`.
  - `literal_eq18_scalar_value_counterexample` ($f(x) = \frac{1}{2} x^2 + 1$ at $x = 0$) and `literal_eq19_lower_limit_counterexample` ($N = 2, k = 0, l = 1$) exhibit explicit witnesses where the literal expressions differ from `ocaDir`.

### 4. Section 3.2, Line 334: Positivity Condition for Spectral Contraction

- **Location**: Section 3.2 (`main.tex`, line 334).
- **Note**: The text states that for $R = \lambda I$ ($\lambda > 0$), under the condition $(R + H(x_0)) > 0$, smaller values of $\lambda$ lead to faster convergence of the OCA. When $H(x_0)$ is symmetric positive definite, the spectral radius $\rho((R + H(x_0))^{-1} R)$ is indeed strictly increasing in $\lambda > 0$ and strictly less than $1$. However, $(R + H(x_0)) \succ 0$ alone does not rule out negative eigenvalues of $H(x_0)$, in which case the iteration matrix has spectral radius strictly greater than $1$.
- **Formalization & Counterexamples** (`Papers/arxiv_2411_06343/OptimalControlAlgorithm.lean`):
  - `spectralRadius_ocaIterMatrix_smul_one_lt_one` and `spectralRadius_ocaIterMatrix_smul_one_strictMono` prove contraction and strict monotonicity in $\lambda > 0$ under `H.PosDef`.
  - `one_lt_spectralRadius_ocaIterMatrix_smul_one_of_not_posSemidef` proves that whenever symmetric $H$ is not positive semidefinite while $(\lambda I + H) \succ 0$, $\rho((\lambda I + H)^{-1} (\lambda I)) > 1$.

### 5. Algorithm 3, Lines 354 and 392: Weight Subscript and Varying-Hessian Spectral Radius

- **Location**: Section 3.2, Algorithm 3 line 354 and line 392 (`main.tex`, lines 354 and 392).
- **Note**:
  1. Line 354 prints $g_j(x_k) = [R_k + H(x_k)]^{-1} [\nabla f(x_k) + R g_{j-1}(x_k)]$, omitting the subscript $k$ on the second $R_k$.
  2. Line 392 states that because $\lambda_k$ is non-increasing, the spectral radius $\rho((R_k + H(x_k))^{-1} R_k)$ is also non-increasing. While this holds for fixed or Loewner-increasing Hessians ($H(x_{k+1}) \succeq H(x_k)$), when $H(x_k)$ decreases along a trajectory (for example, as iterates approach the origin for a strongly convex quartic objective), $\rho((R_k + H(x_k))^{-1} R_k)$ can increase even while $\lambda_k$ decreases. Local Q-superlinear convergence of Algorithm 3 still holds unconditionally around any strongly convex $C^2$ critical point because $\lambda_k \le \max(\lambda_0, \lambda_1)$ yields a uniform contraction bound.
- **Formalization & Counterexamples** (`Papers/arxiv_2411_06343/OptimalControlAlgorithm.lean` and `Papers/arxiv_2411_06343/OptimalControlConvergence.lean`):
  - `ocaAlg3Step` uses $R_k = \lambda_k I$ consistently, `ocaAlg3Trajectory_lam_antitone` proves $\lambda_k$ is non-increasing, `spectralRadius_ocaIterMatrix_smul_one_anti_loewner` proves spectral-radius monotonicity under $H_2 \succeq H_1 \succ 0$, and `exists_ball_convergesQSuperlinearlyTo_ocaAlg3Trajectory` proves local Q-superlinear convergence of Algorithm 3.
  - `alg3_spectralRadius_not_antitone_counterexample` constructs an explicit smooth strongly convex quartic objective $f(x) = \frac{1}{2} x^2 + x^4$ on $\mathbb{R}$ with $\lambda_0 = \lambda_1 = 1/5$ and $x_0 = 1$ where $\lambda_0 \ge \lambda_1 \ge \lambda_2 = 1/10$ yet $\rho_0 < \rho_1 < \rho_2$.

## Source & Attribution

- **Title**: *A novel algorithm for optimizing bundle adjustment in image sequence alignment*
- **Author(s)**: Hailin Xu, Hongxia Wang, Renmin Han, Huanshui Zhang
- **Copyright**: Copyright © 2025 Hailin Xu, Hongxia Wang, Renmin Han, and Huanshui Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.06343 (`arXiv:2411.06343v2`, `v2`, `2025-04-01`; arXiv `math.OC`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live inside `namespace Papers.arxiv_2411_06343` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Formalized in full**:
  - **Section 2.1 (Levenberg–Marquardt algorithm)**: nonlinear least-squares objective, Euclidean gradient $\nabla \Phi(x) = J^\top \varphi(x)$, damped normal equations $(J^\top J + \mu I) d = -J^\top \varphi(x)$, gradient-descent ($\mu \to +\infty$) and Gauss–Newton ($\mu \to 0^+$) asymptotic regimes, quadratic predicted model $P(d)$, regularized global optimality, trust-region gain ratio $\xi_k$, piecewise damping update $\mu_{k+1}$, adaptive damping trajectories, and formal discrepancy analysis for Algorithm 1 line 127.
  - **Section 3.1 (Cryo-ET projection model)**: orthogonal projection matrix $\mathbf{P}$, Euler rotation matrices $\mathbf{R}_\alpha, \mathbf{R}_\beta, \mathbf{R}_\gamma \in \mathrm{SO}(3)/\mathrm{SO}(2)$, 6-parameter camera vector $\mathbf{x}_c = (s, \alpha, \beta, \gamma, t_0, t_1)^\top$, reprojection map $\mathbf{h}(\mathbf{x}_c, \mathbf{x}_p)$, $C^\infty$ smoothness away from $s = 0$, 3D translation and global scale gauge invariances, masked bundle adjustment objective, average $L_1$ residual bound, and two-view tilt triangulation positive definiteness and injectivity.
  - **Section 3.2 (Optimal control algorithm & adaptive bisection)**: discrete-time state rollout $x_{k+1} = x_k + d_k$, optimal control performance index, backward Pontryagin costate, necessary and sufficient convex optimality, repaired frozen-point backward Taylor expansion and exact index-reversal equivalence with the forward OCA recurrence, Householder–John spectral contraction, scalar weight $R = \lambda I$ monotonicity and Loewner anti-monotonicity, $\lambda \to 0^+$ Newton limit, exact quadratic and local $C^2$ strongly convex Q-superlinear convergence for fixed and adaptive scalar weights, and terminating $0.1$-bisection weight updates (Algorithm 3).
  - **Section 4 structural triangulation & joint bundle adjustment**: two-view triangulation positive definiteness on the 64-view Centriole (`-61°` to `+65°`, step `2°`) and 21-view VEEV (`-50°` to `+50°`, step `5°`) schedules, resilience under up to `30%` invisible projections, unique global minimizer for noisy/outlier multi-marker triangulation, and a concrete 9D nonlinear joint camera-and-point witness with full-column-rank `16 × 9` Jacobian and positive-definite `9 × 9` exact Hessian.
- **Outside formal scope**:
  - Empirical MATLAB R2023b and CasADi numerical experiments and wall-clock execution timings in Section 4 (Tables 1–3 and Figure 1).

## Module Structure

- `Papers/arxiv_2411_06343.lean`: Top-level export module importing all six submodules.
- `Papers/arxiv_2411_06343/ProjectionModel.lean`: Cryo-ET projection geometry, gauge invariances, bundle adjustment objective, average $L_1$ residual, two-view triangulation, and Centriole/VEEV tilt schedules.
- `Papers/arxiv_2411_06343/LevenbergMarquardt.lean`: Nonlinear least squares, damped normal equations, asymptotic limits, quadratic trust-region model, damping updates, and Algorithm 1 line 127 analysis.
- `Papers/arxiv_2411_06343/OptimalControlProblem.lean`: Discrete-time optimal control reformulation, Pontryagin costate, global convex optimality, repaired backward Taylor expansion, and forward OCA direction recurrence.
- `Papers/arxiv_2411_06343/OptimalControlAlgorithm.lean`: Canonical Euclidean Hessian, outer OCA step, Stein–Lyapunov contraction, spectral radius monotonicity, Newton limit, and negative-eigenvalue instability boundary.
- `Papers/arxiv_2411_06343/OptimalControlConvergence.lean`: Quadratic and local $C^2$ strongly convex Q-superlinear convergence, adaptive scalar weights, Algorithm 3 bisection loop, and varying-Hessian spectral-radius counterexample.
- `Papers/arxiv_2411_06343/JointBundleAdjustment.lean`: Joint $(6m + 3n)$ bundle adjustment smoothness, gradient, zero-residual Hessian, occlusion-resilient triangulation, noisy multi-marker uniqueness, and 9D nonlinear joint witness.

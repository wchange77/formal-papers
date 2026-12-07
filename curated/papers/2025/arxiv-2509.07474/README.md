# DKFNet: Differentiable Kalman Filter for Field Inversion and Machine Learning

Lean 4 formalization of **Yuan Wu and Sicheng He**, *DKFNet: Differentiable Kalman Filter for Field Inversion and Machine Learning*, `arXiv:2509.07474v1` (2025).

## Formalization Notes

The notes below record three mathematical statement discrepancies identified in the compiled LaTeX source of Yuan Wu and Sicheng He, *DKFNet: Differentiable Kalman Filter for Field Inversion and Machine Learning* (`arXiv:2509.07474v1`, `main.tex`), together with their compiling counterexamples and repaired Lean 4 formulations in `namespace Papers.arxiv_2509_07474`.

---

### 1. Prior-vs.-Posterior Subscript and Vector-Contraction Order in $A_{k, k-1, x, P}$

- **Compiled location**: Section 3.1.2, Eq. (14) (`main.tex`, lines 525–526), and Appendix B (`main.tex`, lines 1378–1417 and 1489–1490).
- **Printed statement**:
  $$A_{k, k-1, x, P} = -\left[\left(S_k^{-\top} H_k\right) \otimes \left(I - K_k H_k\right)\right] (F_k \otimes F_k)(z_k - H_k x_{k-1}),$$
  with Appendix B line 1381 writing $S_k \triangleq H_k P_{k-1} H_k^\top + R_k$ (and line 1392 writing $P_{k-1}$ in the first expansion line before switching to $P_{k|k-1}$ on lines 1395–1405).
- **Note**:
  1. In the residual equations (Section 2, Eqs. (3)–(4)), $r_{x, k} = x_k - (I - K_k H_k) x_{k|k-1} - K_k z_k = x_k - x_{k|k-1} - K_k (z_k - H_k x_{k|k-1})$, where $x_{k|k-1} = F_k x_{k-1} + B_k u_k + f_k$ and $K_k = P_{k|k-1} H_k^\top S_k^{-1}$ with prior innovation covariance $S_k = H_k P_{k|k-1} H_k^\top + R_k$ and $P_{k|k-1} = F_k P_{k-1} F_k^\top + Q_k$ (Appendix A). Differentiating $r_{x, k}$ with respect to $P_{k-1}$ therefore contracts $-\mathrm{d}K_k$ against the **prior innovation** $z_k - H_k x_{k|k-1}$ (with $S_k = H_k P_{k|k-1} H_k^\top + R_k$), rather than $z_k - H_k x_{k-1}$ and $P_{k-1}$. Whenever $x_{k|k-1} \neq x_{k-1}$ (for instance when $F_k \neq I$), replacing $x_{k|k-1}$ by $x_{k-1}$ alters the derivative.
  2. For general state and measurement dimensions $n_x, n_z \ge 1$, the matrix $(S_k^{-\top} H_k \otimes (I - K_k H_k))(F_k \otimes F_k)$ has size $(n_x n_z) \times n_x^2$, whereas $z_k - H_k x_{k|k-1}$ has dimension $n_z$; applying $\mathrm{vec}((\mathrm{d}K_k) w) = (w^\top \otimes I_{n_x})\,\mathrm{vec}(\mathrm{d}K_k)$ contracts the $n_z$-vector $w = z_k - H_k x_{k|k-1}$ on the left via $((w^\top S_k^{-\top} H_k) \otimes (I - K_k H_k))(F_k \otimes F_k) \in \mathbb{R}^{n_x \times n_x^2}$ (which coincides with right-multiplication only when $n_x = n_z = 1$).
- **Counterexample & amended theorem**:
  - Counterexample on `Fin 2` with positive definite $P_{k-1} = Q_k = R_k = I_2$, $H_k = I_2$, and $F_k = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix} \neq I_2$: `Papers.arxiv_2509_07474.exists_dkf_errata_counterexample_xP_fin_two` (`Papers/arxiv-2509.07474/FieldInversionSensitivity.lean`).
  - Repaired analytic Jacobian (proved together with asymptotic central finite-difference convergence): `Papers.arxiv_2509_07474.matrixVecActionJac_kalmanStateStepResidual_prev`, `Papers.arxiv_2509_07474.matrixVecActionJac_kalmanStateStepResidual_prev_eq_chain`, and `Papers.arxiv_2509_07474.tendsto_centralDiffJacobian_kalmanStateStepResidual_prev_cov` (`Papers/arxiv-2509.07474/ResidualJacobians.lean`).

---

### 2. Prior-vs.-Posterior Covariance Subscript in $A_{k, k-1, P, P}$

- **Compiled location**: Section 3.1.2, Eq. (14) (`main.tex`, lines 528–529), and Appendix B (`main.tex`, lines 1425–1453 and 1492–1493).
- **Printed statement**:
  $$A_{k, k-1, P, P} = \left[\left(P_{k-1}^\top H_k^\top S_k^{-\top} H_k - I\right) F_k\right] \otimes \left[(I - K_k H_k) F_k\right].$$
- **Note**:
  In Section 2, Eq. (3), the covariance step residual is $R_{P, k} = P_k - (I - K_k H_k) P_{k|k-1}$ with $P_{k|k-1} = F_k P_{k-1} F_k^\top + Q_k$. Differentiating with respect to $P_{k-1}$ gives
  $$\mathrm{d}R_{P, k} = (\mathrm{d}K_k) H_k P_{k|k-1} - (I - K_k H_k)\,\mathrm{d}P_{k|k-1} = -(I - K_k H_k) F_k (\mathrm{d}P_{k-1}) F_k^\top (I - H_k^\top S_k^{-1} H_k P_{k|k-1}),$$
  whose column-major vectorized Jacobian is
  $$A_{k, k-1, P, P} = \left[\left(P_{k|k-1}^\top H_k^\top S_k^{-\top} H_k - I\right) F_k\right] \otimes \left[(I - K_k H_k) F_k\right].$$
  In Appendix B lines 1425–1431, $P_{k|k-1}$ was written as $P_{k-1}$ before substituting $\mathrm{d}P_{k|k-1} = F_k (\mathrm{d}P_{k-1}) F_k^\top$, leaving $P_{k-1}^\top$ instead of $P_{k|k-1}^\top$ in the first Kronecker factor. Whenever $P_{k|k-1} \neq P_{k-1}$ (for example under positive definite $Q_k$ and invertible $H_k, F_k$), the two matrices differ.
- **Counterexample & amended theorem**:
  - Counterexample on `Fin 2` with positive definite $P_{k-1} = Q_k = R_k = I_2$, $H_k = I_2$, and $F_k = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$: `Papers.arxiv_2509_07474.exists_dkf_errata_counterexample_PP_fin_two` (`Papers/arxiv-2509.07474/FieldInversionSensitivity.lean`).
  - Repaired analytic Jacobian (with symmetric specialization and central finite-difference convergence): `Papers.arxiv_2509_07474.matrixCoordJac_kalmanCovStepResidual_prev`, `Papers.arxiv_2509_07474.matrixCoordJac_kalmanCovStepResidual_prev_of_isSymm`, and `Papers.arxiv_2509_07474.tendsto_centralDiffJacobian_kalmanCovStepResidual_prev` (`Papers/arxiv-2509.07474/ResidualJacobians.lean`).

---

### 3. Parenthesization and Zero-Node Values in the Allen–Cahn Stripe Template $b(x) \in \{0, 1\}$

- **Compiled location**: Section 4.2.1 (`main.tex`, line 842).
- **Printed statement**:
  $$b(x) \coloneqq \frac{1 + \mathrm{sgn}\!\left(\frac{\sin(2\pi m_{\mathrm{stripes}}) x}{l}\right)}{2} \in \{0, 1\}, \qquad m_{\mathrm{stripes}} \in \mathbb{N}.$$
- **Note**:
  1. As parenthesized in line 842, the sine function is applied to the integer multiple $2\pi m_{\mathrm{stripes}}$ ($m_{\mathrm{stripes}} \in \mathbb{N}$) before multiplying by $x / l$. Since $\sin(2\pi m_{\mathrm{stripes}}) = 0$ for every $m_{\mathrm{stripes}} \in \mathbb{N}$ and $\mathrm{sgn}(0) = 0$, the printed expression evaluates identically to $b(x) = 1/2 \notin \{0, 1\}$ for all $x \in \mathbb{R}$ and $l > 0$.
  2. Even with the intended grouping $\sin(2\pi m_{\mathrm{stripes}} x / l)$, at every sinusoidal node where $\sin(2\pi m_{\mathrm{stripes}} x / l) = 0$ (including the left endpoint $x = 0$ and half-period grid points on $[0, l]$), the standard sign function $\mathrm{sgn}(0) = 0$ still yields $(1 + 0)/2 = 1/2 \notin \{0, 1\}$.
- **Counterexample & amended formulation**:
  - Formal disproofs of $\{0, 1\}$-membership for both the literal parenthesization and the node $x = 0$ of the regrouped sine formula (including at the benchmark parameters $l = 1$, $m_{\mathrm{stripes}} = 8$): `Papers.arxiv_2509_07474.paperStripeTemplate_eq_half`, `Papers.arxiv_2509_07474.paperStripeTemplate_not_mem_zero_one`, `Papers.arxiv_2509_07474.intendedSineStripe_zero`, and `Papers.arxiv_2509_07474.stripe_erratum_intended_witness` (`Papers/arxiv-2509.07474/AllenCahnModel.lean`).
  - Repaired $\{0, 1\}$-valued $l$-periodic stripe indicator (`if 0 ≤ Real.sin (2 * Real.pi * m * x / l) then 1 else 0`): `Papers.arxiv_2509_07474.repairedStripeTemplate`, `Papers.arxiv_2509_07474.repairedStripeTemplate_mem_zero_one`, and `Papers.arxiv_2509_07474.repairedStripeTemplate_periodic` (`Papers/arxiv-2509.07474/AllenCahnModel.lean`).

## Source & Attribution

- **Title**: *DKFNet: Differentiable Kalman Filter for Field Inversion and Machine Learning*
- **Author(s)**: Yuan Wu, Sicheng He
- **Copyright**: Copyright © 2025 Yuan Wu, Sicheng He (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.07474 (`arXiv:2509.07474v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, derivations, identities, and analytical case-study equations in `arXiv:2509.07474v1` (Sections 2–4 and Appendices A–C) are formalized in `namespace Papers.arxiv_2509_07474` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture or preprint hypotheses. Numerical optimization runs, neural-network training curves, and timing plots in Sections 4.1–4.2 are empirical experiments rather than mathematical theorems; their governing dynamical models, discretizations, loss functions, exact linearized operators, and finite-difference sensitivity verifications are formalized in full. Three statement discrepancies in the preprint are documented with formal counterexamples and amended formulations in `## Formalization Notes`.

## Module Map

- **`Papers/arxiv-2509.07474.lean`**: Top-level umbrella module exporting all formalization modules for `arXiv:2509.07474v1`.
- **`Papers/arxiv-2509.07474/StateSpaceAndKalman.lean`** (Section 2 & Appendix A): Time-varying linear state-space operators with deterministic forcing (`LinearStateSpaceOperators`), forced stochastic state and measurement trajectories bridged to `ProbabilityTheory.stateTrajectory` and `ProbabilityTheory.measurementSeq`, two-stage predict–update Kalman recursions (`dkfPredictedState`, `dkfPredictedCov`, `dkfInnovCov`, `dkfGain`, `dkfFilteredState`, `dkfFilteredCov`, `dkfInnovation`), positive semidefiniteness/definiteness, Joseph covariance update (`dkfFilteredCov_succ_eq_joseph`), Woodbury precision identity (`dkfFilteredCov_succ_eq_inv_precision`), and equivalence between the coupled residual formulation (`kalmanStateStepResidual`, `kalmanCovStepResidual`, `kalmanGlobalResidual`) and the two-stage Kalman filter (`kalmanStepResidual_eq_zero_iff`, `kalmanGlobalResidual_eq_zero_iff`).
- **`Papers/arxiv-2509.07474/ResidualJacobians.lean`** (Section 3.1.1 & Appendices B–C): Augmented state-covariance coordinates `y_k = [x_k; \mathrm{vec}(P_k)]` (`dkfAugStateEquiv`), coupled step/global residuals (`dkfAugStepResidual`, `dkfAugGlobalResidual`), Fréchet and vectorized coordinate Jacobians of the Kalman gain and all eight sub-blocks of `A_{k, k}` and `A_{k, k-1}`, and second-order central finite-difference convergence across all residual Jacobian blocks (`tendsto_centralDiffJacobian_coordJacobian`, `centralDiffJacobian_kalmanCovStepResidual_curr`, `tendsto_centralDiffJacobian_kalmanStateStepResidual_prev_cov`, `tendsto_centralDiffJacobian_kalmanCovStepResidual_prev`).
- **`Papers/arxiv-2509.07474/AdjointSweep.lean`** (Sections 3.1.1–3.1.2): Assembled `2 × 2` augmented step Jacobians (`dkfAdjointSubdiagBlock`, `coordJacobian_dkfAugStepResidual_curr`, `coordJacobian_dkfAugStepResidual_prev`), global block lower-bidiagonal residual Jacobian `∂r/∂y` (`coordJacobian_dkfAugGlobalResidual`), and backward-in-time coupled state-covariance adjoint sweep (`dkfAdjointSweep`, `dkfAdjointSystem_eq_iff`, `dkfAdjointSweep_last`, `dkfAdjointSweep_step_state`, `dkfAdjointSweep_step_cov`).
- **`Papers/arxiv-2509.07474/AdjointSensitivity.lean`** (Section 3.1.2): Field-inversion observation mismatch residuals and `ℓ²` / squared-`ℓ²` objectives (`dkfObsResidual`, `dkfFieldInversionSqLoss`, `dkfFieldInversionNormLoss`), global optimality at exact observation recovery, augmented partial gradients (`coordGrad_dkfAugSqLoss`, `coordGrad_dkfAugNormLoss`), and general reduced adjoint sensitivity formulas in column and `1 × n_d` row forms (`coordGrad_dkfReduced_of_adjoint`, `rowGrad_dkfReduced_of_adjoint`, `coordGrad_dkfDesignSqLoss`).
- **`Papers/arxiv-2509.07474/FieldInversionSensitivity.lean`** (Sections 3.1.1–3.1.2 & Appendix B): Concrete end-to-end transition-matrix parameterization `d = [\mathrm{vec}(\hat{F}_1), \dots, \mathrm{vec}(\hat{F}_{n_t})]` (`dkfWithTransition`), total sensitivity of the unrolled Kalman filter assuming only covariance well-posedness (`coordGrad_dkfTransitionFieldInversionSqLoss`, `rowGrad_dkfTransitionFieldInversionSqLoss`, `coordGrad_dkfTransitionFieldInversionNormLoss`), intended-domain `Fin 2` witnesses, and formal counterexamples to the two subscript substitutions in `A_{k, k-1, x, P}` and `A_{k, k-1, P, P}`.
- **`Papers/arxiv-2509.07474/ClosureModel.lean`** (Sections 3.2 & 4.2): Multilayer perceptron closure networks (`closureEval`, `matrixClosureEval`, `diffusivityClosureEval`) parameterized over an arbitrary scalar activation `a : ℝ → ℝ` (with `ContDiff`, `Differentiable`, and `Continuous` regularity and concrete `Real.sigmoid` witnesses), mean Frobenius-norm closure training loss (`closureFrobeniusLoss`), relative Frobenius error (`relFrobeniusError`), diffusivity mean-squared error loss (`diffusivityMSELoss`), and analytical output-layer positivity criteria (`0 < d_θ(v)`).
- **`Papers/arxiv-2509.07474/RocketModel.lean`** (Section 4.1 & Appendix C): Two-dimensional rocket launch state-space operators (`rocketTransitionMatrix`, `rocketControlMatrix`, `rocketGravityForcing`, `rocketThrustSchedule`, `rocketObsMatrix`, `rocketOperators`), closed-form burn-phase and free-fall kinematic trajectories (`rocketBurnPhase_trajectory`, `rocketFreeFallPhase_trajectory`), rocket field-inversion objective (`rocketOptLoss`), scalar-measurement Kalman gain formulas, and exact step-size-independent central finite-difference identities for the affine state-residual Jacobians (`centralDiffJacobian_rocketStateStepResidual_xPrev`, `centralDiffJacobian_rocketStateStepResidual_xCurr`).
- **`Papers/arxiv-2509.07474/AllenCahnModel.lean`** (Section 4.2): Nonlinear diffusivity `d(v) = 0.1 \tanh(v)` (`acDiffusivity`), continuous periodic Allen–Cahn boundary value problem (`IsPeriodicAllenCahnSolution`) and spatially homogeneous equilibria, stripe initial-condition analysis and repair (`paperStripeTemplate`, `intendedSineStripe`, `repairedStripeTemplate`, `acInitialClipped`), conservative finite-volume explicit Euler discretization (`fvFlux`, `fvDiffusionDiv`, `fvEulerStep`) with discrete mass conservation, whitened innovation loss (`whitenedInnovSq`, `whitenedInnovLoss`), and exact affine Jacobian decomposition of the fixed-diffusivity step (`acLinearizedOp`, `coordJacobian_acFixedDiffStep_eq_acLinearizedOp`).
- **`PaperLib/Analysis/Calculus/AdjointSensitivity/MatrixVec.lean`**: Paper-independent Fréchet and column-major vectorized matrix calculus (`matrixCoordJac`, `matrixVecActionJac`, Roth vectorization Jacobian theorem, matrix-inverse Jacobian, row-vector Kronecker contraction `Matrix.rowVecKronecker`) and backward adjoint sweeps for unit-diagonal block lower-bidiagonal linear systems (`adjointSweepBackward`).

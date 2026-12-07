# Active SLAM over Continuous Trajectory and Control: A Covariance-Feedback Approach

Lean 4 formalization of the mathematical formulation, closed-loop affine-quadratic regulator, differentiable field-of-view sensor model, EKF-SLAM innovation-zeroing property, and analytic Riccati Jacobians from Shumon Koga, Arash Asgharivaskasi, and Nikolay Atanasov, *Active SLAM over Continuous Trajectory and Control: A Covariance-Feedback Approach* (`arXiv:2110.07546v1`).

## Source & Attribution

- **Title**: *Active SLAM over Continuous Trajectory and Control: A Covariance-Feedback Approach*
- **Author(s)**: Shumon Koga, Arash Asgharivaskasi, Nikolay Atanasov
- **Copyright**: Copyright © 2021 Shumon Koga, Arash Asgharivaskasi, Nikolay Atanasov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.07546 (`arXiv:2110.07546v1`); arXiv cs.RO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, and theorems in Sections 2–4 and the Appendix of `arXiv:2110.07546v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms. Section IV-F presents numerical simulation experiments in a 100 m × 70 m planar environment, which are empirical evaluations rather than mathematical theorems; the underlying mathematical structures and a concrete intended-domain active SLAM instance are formalized and verified in `RiccatiJacobian.lean`.

## Section-to-Module Mapping

| Paper Section (`root.tex`, `arXiv:2110.07546v1`) | Lean Module | Formalized Content |
|:--- |:--- |:--- |
| Section 2 (``): Problem Statement | [`ProblemSetup.lean`](Papers/arxiv_2110_07546/ProblemSetup.lean) | Linear target and sensor models, sensor information matrix $M(\mathbf{x}) = H(\mathbf{x})^\top V(\mathbf{x})^{-1} H(\mathbf{x})$, covariance Riccati update, half-vectorization $\operatorname{vech}$ / $\operatorname{unvech}$, vectorized Riccati map $\mathbf{g}(\boldsymbol{\sigma}, \mathbf{x})$, closed-loop policy rollout, and $D$-optimality $\log\det(\Sigma_K)$ objective |
| Section 3 (``): Planning Method & Proposition 1 | [`AffineLQR.lean`](Papers/arxiv_2110_07546/AffineLQR.lean) | Coupled linearized error dynamics, augmented block-matrix system $(\mathcal{A}_k, \mathcal{B}_k, \mathcal{D}_k, \mathcal{Q}_k, \mathbf{b}_k)$, backward Riccati/linear/constant recursions $(P_k, \mathbf{d}_k, \delta_k)$, dynamic programming completion of squares, global stochastic optimality of $\tilde{\boldsymbol{\pi}}_k(\mathbf{s}_k) = L_k^* \mathbf{s}_k + \boldsymbol{\varepsilon}_k^*$ (Proposition 1), and reduction to finite-horizon LQR |
| Section 4 (``): Application to Active SLAM (Subsections 4.1–4.6) | [`DifferentialDriveFoV.lean`](Papers/arxiv_2110_07546/DifferentialDriveFoV.lean) | Differential-drive kinematic model and analytic Fréchet Jacobians, $SO(2)$ rotation $R(\theta)$, body-frame coordinates $\mathbf{q}(\mathbf{x}, \mathbf{y}^{(j)})$, signed distance function $d(\mathbf{q}, \mathcal{F})$ (Definition 1), Gaussian CDF $\Phi_\kappa$, differentiable field of view, block-diagonal covariance decoupling, $\operatorname{vecbl}$ trace cost gradient, and EKF-SLAM innovation zeroing outside the field of view |
| Appendix (``): Jacobian Matrix of Riccati Update | [`RiccatiJacobian.lean`](Papers/arxiv_2110_07546/RiccatiJacobian.lean) | Closed-form $2 \times 2$ rational Riccati update $\bar{\mathbf{g}}(\boldsymbol{\sigma}, \mathbf{m})$ and denominator $f(\boldsymbol{\sigma}, \mathbf{m}) > 0$, exact Fréchet Jacobians $\partial \bar{\mathbf{g}}/\partial \boldsymbol{\sigma}$, $\partial \bar{\mathbf{g}}/\partial \mathbf{m}$, $\partial (\mathbf{e}_i^\top \bar{M}^{(j)} \mathbf{e}_l)/\partial \mathbf{x}$, $F_k$, and $G_k$ (Proposition 2), plus a joint intended-domain active SLAM witness |
| Top-level export | [`../arxiv-2110.07546.lean`](Papers/arxiv_2110_07546/) | Re-exports all four modules under `Papers.arxiv_2110_07546` |

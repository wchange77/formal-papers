# Formalization of `arXiv:2401.02300v1` (CRVPINN)

Lean 4 formalization of Marcin Łoś, Tomasz Służalec, Paweł Maczuga, Askold Vilkha, Carlos Uriarte, and Maciej Paszyński, *Collocation-based Robust Variational Physics-Informed Neural Networks (CRVPINN)*, `arXiv:2401.02300v1` (2024).

## Overview

This package formalizes the complete discrete variational framework, finite-difference calculus, well-posedness and robustness theory, Gram-matrix loss identities, analytical PDE model problems, and discrete first-order Stokes formulation and inf–sup stability analysis of `arXiv:2401.02300v1`:

1. **Grid, discrete function spaces, and difference operators** (`Papers.arxiv_2401_02300.Grid`, `main.tex:210–261`, eqs. (1)–(11)):
   - Uniform $(N + 1) \times (N + 1)$ collocation grid `GridPt N` on $[0, 1]^2$ with mesh size $h = 1/N$ (`stepSize N`).
   - Discrete $L^2_h$ space `Dh N` (instantiated on `NumericalAnalysis.DiscreteL2Space`) with inner product `(u, v)_h = h^2 ∑_{p} u(p) v(p)` (`l2Inner`), Kronecker deltas `delta`, and $L^2_h$-orthonormalized deltas `deltaNorm`.
   - Forward and backward discrete gradient operators `nablaXPos`, `nablaYPos`, `nablaXNeg`, `nablaYNeg`, discrete gradient inner product `gradInner`, and homogeneous Dirichlet Hilbert space `D0h N` of dimension $(N - 1)^2$ (`D0h.finrank_eq`).

2. **Discrete finite-difference calculus** (`Papers.arxiv_2401_02300.DiscreteCalculus`, `main.tex:265–383`):
   - **Lemma 1** (Discrete integration by parts): `l2Inner_nablaXPos_d0h` and `l2Inner_nablaYPos_d0h`.
   - **Lemma 2** (Discrete product rule): `nablaXPos_mulDh_d0h` and `nablaYPos_mulDh_d0h`.
   - **Lemma 3** (Discrete norm equivalence): discrete norm equivalence / Poincaré inequality `discreteNormEquivalence` with $c = h / (2\sqrt{2})$ and $C = 1 \le 2$.
   - Discrete 5-point Laplacian `discreteLaplacian` and commutator identities `discreteLaplacian_eq_nablaPos_nablaNeg_interior` and `discreteLaplacian_eq_nablaNeg_nablaPos_interior`.

3. **Discrete convection–diffusion well-posedness and robustness** (`Papers.arxiv_2401_02300.AdvectionDiffusion`, `main.tex:377–516`):
   - Strong and weak discrete convection–diffusion operators `advDiffStrongOp`, `advDiffBilin`, `advDiffRhs`, and discrete Green identity `l2Inner_advDiffStrongOp_eq_advDiffBilin`.
   - **Lemma 4** (Boundedness of $b$): boundedness `discreteBoundedness` with $\mu = 2C\|\beta\|_\infty + \epsilon$.
   - **Lemma 5** (Coercivity of $b$): coercivity `discreteCoercivity` and `isCoercive_advDiffBilin` for $\epsilon > 2C\|\beta\|_\infty$, yielding Lax–Milgram existence and uniqueness `existsUnique_advDiffSolution`.
   - **Theorem 1** (Robustness): Riesz residual representative `resRep` (`existsUnique_resRep`) and two-sided energy error estimate `robustness_estimate`:
     $$\frac{1}{\mu}\|r(u)\|_{\nabla, h} \le \|u - u_{\mathrm{EXACT}}\|_{\nabla, h} \le \frac{1}{\alpha}\|r(u)\|_{\nabla, h}.$$
   - Exact Laplace robustness `laplace_exact_robustness` ($\mu = \alpha = 1$) and sharp Eriksson–Johnson coercivity and robustness bounds (`ej_coercivity_sharp`, `ej_robustness_sharp`).

4. **CRVPINN Gram-matrix loss and model residuals** (`Papers.arxiv_2401_02300.GramMatrixLoss`, `main.tex:518–924`):
   - Robust loss `robustLoss` and matrix identity `robustLoss_eq_dotProduct_inv_gram`:
     $$\mathrm{LOSS}(u) = \|r(u)\|_{\nabla, h}^2 = \mathrm{RES}(u)^T \mathbf{G}^{-1} \mathrm{RES}(u),$$
     where $\mathbf{G} = \text{gramGrad } N$ is the 5-point discrete Dirichlet Laplacian matrix (`gramGrad_posDef`).
   - LU solve identity `loss_of_lu_solve` and variable-diffusion weighted Gram matrix `weightedGradMatrix` (`weightedGradMatrix_posDef`).

5. **Analytical manufactured PDE solutions** (`Papers.arxiv_2401_02300.ModelExamples` and `Papers.arxiv_2401_02300.StokesManufactured`, `main.tex:576–973`):
   - Exact boundary vanishing and PDE identities for Section 3.1 (`sin-sin` Laplace), Section 3.2 (`exp-sin` Laplace), Section 3.3 (Eriksson–Johnson advection–diffusion and shift $u_{\mathrm{shift}}$), Section 3.4 (variable-diffusion Poisson $\nabla \cdot (\epsilon(x_2)\nabla u) = f_4$), Section 3.5 (hyperbolic-tangent jump Poisson $\Delta u = f_5$), and Section 3.6 (manufactured incompressible Stokes solution $(u_1, u_2, p)$).

6. **Discrete first-order Stokes formulation, inf–sup stability, and robust loss** (`Papers.arxiv_2401_02300.StokesFormulation`, `StokesBlocks`, `StokesKernelStability`, `StokesInfSup`, `StokesRobustLoss`, `main.tex:974–1543`):
   - Discrete spaces $D^\sigma_h$, $D_{0,h}^2$, $D^p_h$, $\widetilde{D^p_h}$, Kronecker delta basis `stokesTildeBasis`, first-order operator `stokesOp`, adjoint `stokesAdjointOp`, integration by parts `stokesBilin_eq_adjoint`, and adjoint graph inner product `stokesGraphInner`.
   - Block matrix decompositions of $G$ and $M$ (`stokesGraphGram_eq_fromBlocks3`, `stokesL2Gram_eq_smul_one`) and positive definiteness (`stokesGraphGram_posDef`, `stokesL2Gram_posDef`).
   - Continuity $\mu = 1$ (`stokesBilin_bounded`), exact kernel characterization $\ker B = \ker B^T = \mathrm{span}\{k_0\}$ (`eq_smul_stokesKernelVec_of_forall_stokesBilin_left`, `eq_smul_stokesKernelVec_of_forall_stokesBilin_right`), Schur complement reduction `stokesInnerSup_eq_sqrt_schur`, generalized eigenvalue characterization $\alpha_{V_G} = \sqrt{\lambda_1}$ (`sInf_stokesGenEigSet_eq_sq`, `sInf_stokesVGRayleighSet_eq_sq`), discrete Babuška–Brezzi inf–sup inequality `exists_vg_mul_le_stokesBilin_of_mem_U` (and `exists_u_mul_le_stokesBilin_of_mem_U` with $\alpha_U \le \alpha_{V_G}$, `stokesInfSupU_le_stokesInfSupVG`), full $3 \times 3$ block Stokes robust loss `stokesRobustLoss` (`stokesRobustLoss_eq_dotProduct_inv_fromBlocks3`, `stokesResRep_mem_stokesGraphOrthKer`), two-sided error bound `stokes_robustness_estimate` / `stokes_robustness_estimate_genEig` with $\alpha_{V_G} = \sqrt{\lambda_1}$, and comparison with the reduced-$U$ form `stokesRobustLossU` (`stokesRobustLossU_le_stokesRobustLoss`, `exists_stokesRobustLossU_lt_stokesRobustLoss`).

Note: Empirical neural-network training curves (`ADAM` optimization plots) and hardware timing measurements in Sections 3–4 are experimental benchmarks rather than mathematical theorems; all mathematical definitions, formulations, and estimates in the paper are formalized.

## Module Structure

- `Papers/arxiv_2401_02300/Grid.lean`: collocation grid, `Dh N`, `D0h N`, discrete gradients, and inner products.
- `Papers/arxiv_2401_02300/DiscreteCalculus.lean`: Lemmas 1–3 and discrete Laplacian identities.
- `Papers/arxiv_2401_02300/AdvectionDiffusion.lean`: Lemmas 4–5, Lax–Milgram well-posedness, Theorem 1, and Eriksson–Johnson coercivity.
- `Papers/arxiv_2401_02300/GramMatrixLoss.lean`: Gram-matrix loss formulation, LU solve identities, and model residual checks.
- `Papers/arxiv_2401_02300/ModelExamples.lean`: analytical manufactured solutions and boundary shifts for Sections 3.1–3.5.
- `Papers/arxiv_2401_02300/StokesFormulation.lean`: discrete Stokes spaces, first-order operator, adjoint, and graph inner product.
- `Papers/arxiv_2401_02300/StokesBlocks.lean`: block matrix decompositions and positive definiteness for Stokes Gram matrices.
- `Papers/arxiv_2401_02300/StokesKernelStability.lean`: Stokes continuity ($\mu = 1$), kernel characterization, and Schur complement reduction.
- `Papers/arxiv_2401_02300/StokesInfSup.lean`: generalized eigenvalue characterization on $V_G$ and discrete inf–sup stability on $U$.
- `Papers/arxiv_2401_02300/StokesRobustLoss.lean`: 7-component Stokes residual vector, full $3 \times 3$ block Stokes robust loss (`stokesRobustLoss`) and two-sided error bound (`stokes_robustness_estimate`), plus the reduced-$U$ form (`stokesRobustLossU`) and comparison.
- `Papers/arxiv_2401_02300/StokesManufactured.lean`: analytical manufactured solution for the 2D Stokes problem in Section 3.6.
- `## Formalization Notes`: log of minor typographical, convention, and scaling notes in `arXiv:2401.02300v1` with Lean witnesses and adjusted formulations.

## Formalization Notes

This section records minor typographical, convention, and scaling discrepancies identified in `main.tex` (`arXiv:2401.02300v1`) during formalization, together with the corresponding Lean counterexamples and adjusted formulations in `namespace Papers.arxiv_2401_02300`.

1. **Collocation grid boundary points (`main.tex:211`, eq. (1))**:
   - Eq. (1) writes $\Omega_h := \{[ih, jh] \in (0, 1)^2 : 0 \le i, j \le N\}$, whereas the boundary indices $i \in \{0, N\}$ and $j \in \{0, N\}$ lie on $\partial [0, 1]^2$ rather than in the open square $(0, 1)^2$. Consistent with $D_h \cong \mathbb{R}^{(N+1)^2}$ (eq. (2)) and homogeneous Dirichlet boundary conditions on $\partial\Omega$ (eq. (11)), `GridPt N` indexes all $(N + 1)^2$ collocation points $(ih, jh) \in [0, 1]^2$.

2. **Kronecker delta orthonormalization and Gram matrix $h^{-2}$ scaling (`main.tex:224, 535–542`, eqs. (5) & (39))**:
   - Eq. (5) defines unnormalized Kronecker deltas $\delta_{i,j}$ (`delta`), which are orthogonal in $(\cdot, \cdot)_h$ with $(\delta_{i,j}, \delta_{i,j})_h = h^2 \neq 1$ (`delta_norm_sq_ne_one`) and satisfy $(\delta_{i,j}, \delta_{i,j})_{\nabla, h} = 4$ (`gradInner_deltaInterior_eq_gramGrad`, `gramGrad_delta_ne_hInvSq`). The $4h^{-2}, -h^{-2}$ stencil in eq. (39) holds for the $L^2_h$-orthonormalized basis $\delta^{\mathrm{norm}}_{i,j} = h^{-1}\delta_{i,j}$ (`deltaNorm`, `l2Inner_deltaNorm_deltaNorm`, `gradInner_deltaNormInterior_eq_gramGradNorm`).

3. **Lemma 3 proof-sketch boundary conditions (`main.tex:345–375`, eqs. (20)–(23))**:
   - In the proof sketch of Lemma 3 (Discrete norm equivalence), the translation operator $(\tau_x u)_{i,j} = u_{i+1,j}$ for $i < N$ (eq. (20)) need not vanish at $i = 0$ for $u \in D_{0,h}$ (so $\tau_x$ maps $D_{0,h}$ into $D_h$ rather than $D_{0,h}$), and the auxiliary linear function $\phi_{i,j} = ih$ cannot simultaneously vanish on $\partial\Omega$ and satisfy $\nabla_{x+}\phi = 1$ at $i = N - 1$ (moreover, Lemma 1 pairs $\nabla_{x+}$ with $-\nabla_{x-}$ rather than $-\nabla_{x+}$ in eq. (21)). The statement of Lemma 3 holds as written; in `DiscreteCalculus.lean`, `discreteNormEquivalence` is proved directly via 1D telescoping and Cauchy–Schwarz, establishing the sharper Poincaré constant $C = 1$ (`l2Norm_le_gradNorm`) and hence $C = 2$ (`l2Norm_le_two_mul_gradNorm`).

4. **Residual vector test function notation (`main.tex:522`, prose between eqs. (36) and (37))**:
   - The inline definition between eqs. (36) and (37) prints $\mathrm{RES}(u) = \{b(u, r(u)_{i,j}) - l(r(u)_{i,j})\}$ instead of testing against the basis functions $\delta_{i,j}$, i.e., $b(u, \delta_{i,j}) - l(\delta_{i,j})$ (`resVec`, `resVec_eq_gramGrad_mulVec`).

5. **LU forward/backward substitution order (`main.tex:616–622`, eq. (47), and `main.tex:1645`)**:
   - Given $\mathbf{G} = \mathbf{L}\mathbf{U}$, solving $\mathbf{U} z = \mathrm{RES}_1$ followed by $\mathbf{L} q = z$ yields $\mathbf{U}\mathbf{L} q = \mathrm{RES}_1$ rather than $\mathbf{G} q = \mathrm{RES}_1$ (`lu_reversed_solve_fails_at_N3`). The valid triangular solve order is $\mathbf{L} z = \mathrm{RES}_1$ followed by $\mathbf{U} q = z$ (`loss_of_lu_solve`).

6. **Eriksson–Johnson discrete coercivity constant (`main.tex:805`)**:
   - For $\beta = (1, 0)$ and $\epsilon = 0.1$, substituting the generic Poincaré constant $C = 2$ into $\epsilon - 2C\|\beta\|_\infty$ gives $-3.9 < 0$, while $\alpha = 0.1$ fails on grids with $N \ge 2$ (`ej_coercivity_pointOne_fails`, `ej_coercivity_two_neg`). Using discrete skew-symmetry (`two_mul_l2Inner_nablaXPos_self`), the sharp coercivity constant on $D_{0,h}$ is $\alpha = \epsilon - h/2 = 0.1 - h/2 > 0$ for $N > 5$ (`ej_coercivity_sharp`, `ej_robustness_sharp`).

7. **Variable-diffusion manufactured solution frequency, residual sign, and Gram stencil scaling (`main.tex:820, 831, 839`, eqs. (66), (68), (69))**:
   - Eq. (66) prints $u(x_1, x_2) = \sin(2\pi x_1)\sin(\pi x_2)$ instead of $\sin(\pi x_1)\sin(\pi x_2)$ (`div_diffCoeff4_grad_uEx4Typo_ne_fEx4`, `div_diffCoeff4_grad_uEx4Sharp`).
   - Eq. (68) prints $\mathrm{RES}_4 = \Delta u + f_4$ instead of $\nabla \cdot (\epsilon(x_2)\nabla u) - f_4$ (`res4Printed_uEx4Sharp_ne_zero`, `res4Sharp_uEx4Sharp_eq_zero`).
   - Eq. (69) writes $h(\epsilon \nabla \delta_{i,j}, \delta_{k,l})$ without the second gradient $\nabla_+$ or the $h^2$ weight of $(\cdot, \cdot)_h$ (`weightedGradInner_deltaInterior`, `weightedGradMatrix_h_mul_ne_stencil_diffCoeff4Dh`).

8. **Jump-Poisson residual sign and rounded decimal constants (`main.tex:893, 898`, eqs. (73)–(74))**:
   - Eq. (73) uses decimal approximations (`-10.8566`, `-8.88264`, `282.743`) for $-1.1\pi^2$, $-0.9\pi^2$, $90\pi$, and eq. (74) writes $\mathrm{RES}_5 = \Delta u + f_5$ instead of $\Delta u - f_5$ (`laplacian2D_uEx5`, `res5Printed_uEx5_ne_zero`, `res5Sharp_uEx5_eq_zero`).

9. **Stokes manufactured velocity sign (`main.tex:953`, eq. (76))**:
   - Eq. (76) prints $(x_2^2 + x_2)$ instead of $(x_2^2 - x_2)$ in $u_1(x_1, x_2)$, which violates both $\nabla \cdot \mathbf{u} = 0$ and $u_1(x_1, 1) = 0$ (`div_uStokesTypo_ne_zero`, `div_uStokesSharp_eq_zero`, `uStokesSharp_eq_zero_boundary`, `strongStokes_eq_rhs`).

10. **Discrete Stokes pressure Gram block and kernel characterization (`main.tex:1162, 1350–1356`, prose after eq. (90) and eqs. (96)–(97))**:
    - The inline prose after eq. (90) writes $G_p = K + M$, corresponding to $K_+ + M = K_- + M$ (`stokesGPress_eq`, `stokesGPress_eq_neg`).
    - Eq. (97) writes $\ker \widetilde{A} = \{(0, 0, c) : c \in \mathbb{R}\}$; because pressures in $\widetilde{D^p_h}$ (eq. (96)) vanish on $\Gamma_p$, a nonzero constant function does not belong to $\widetilde{D^p_h}$ (`constDh_not_mem_dpTildeSubmodule`), and the exact 1-dimensional kernel vector $k_0 = (0, 0, \mathbf{1}_{\Omega_h \setminus \Gamma_p})$ satisfies $B k_0 = B^T k_0 = 0$ (`eq_smul_stokesKernelVec_of_forall_stokesBilin_left`, `eq_smul_stokesKernelVec_of_forall_stokesBilin_right`).

11. **Stokes Lagrangian stationarity transpose, Rayleigh denominator, index count, and $V_G \neq U$ (`main.tex:1413, 1428, 1453, 1463`, eqs. (102)–(103), (106))**:
    - Eq. (102) writes $Mu = 2\lambda B^T v$ instead of $2\lambda M u = B^T v$ (`lagrangian_gradient_transpose_iff`, `lagrangian_printed_stationarity_fails`).
    - Eq. (103) writes $(M^{-1} B v)^T M (M^{-1} B^T v)$ instead of $(M^{-1} B^T v)^T M (M^{-1} B^T v)$ (`rayleigh_denominator_typo_fails`).
    - Eq. (106) indexes eigenvalues $0 \le \lambda_0 \le \cdots \le \lambda_N$ as if $\dim(\widetilde{U}) = N + 1$, whereas $\dim(\widetilde{U}) = 4N(N+1) + 2(N-1)^2 + (N^2 - 1) > N + 1$ (`finrank_stokesTilde`, `finrank_stokesTilde_gt_succ`).
    - `main.tex:1463` identifies $V_G = (\ker \widetilde{A})^{\perp_G}$ with $U = (\ker \widetilde{A})^{\perp_M}$, whereas $V_G \neq U$ for all $N \ge 2$ (`stokesUSubmodule_ne_stokesGraphOrthKer`). Restricting the Rayleigh quotient to $V_G$ yields $\alpha_{V_G} = \sqrt{\lambda_1}$ (`sInf_stokesGenEigSet_eq_sq`, `sInf_stokesVGRayleighSet_eq_sq`), and projecting into $U$ gives $\alpha_U \le \alpha_{V_G}$ (`stokesInfSupU_le_stokesInfSupVG`, `exists_u_mul_le_stokesBilin_of_mem_U`).

12. **Stokes robust loss residual sign convention and full $G$ vs. reduced $G_U$ (`main.tex:1503–1542`, eqs. (80)–(83))**:
    - `RES_{6a}`–`RES_{6d}` in `main.tex:1504–1507` write $\nabla_- \mathbf{u} - \boldsymbol{\sigma}$, which is the negation of the $\boldsymbol{\sigma} - \nabla_- \mathbf{u}$ component of $A u$ (`main.tex:1048, 1082`); pairing `stokesResidual7` with sign-flipped stress test components recovers `(Au, v)_h - (f, v)_h` (`stokesRawL2Inner_stokesResidual7_eq`, `stokesResVec_eq_stokesRawL2Inner_stokesResidual7`).
    - Solving the full $3 \times 3$ block Gram system $G r(u) = \mathrm{RES}(u)$ on $\widetilde{U}$ (`stokesRobustLoss`, `stokesRobustLoss_eq_dotProduct_inv_fromBlocks3`) produces a Riesz representative $r(u) \in V_G$ (`stokesResRep_mem_stokesGraphOrthKer`) and directly yields the two-sided bound with $\alpha_{V_G} = \sqrt{\lambda_1}$ (`stokes_robustness_estimate`, `stokes_robustness_estimate_genEig`), whereas restricting to $U \times U$ with $G_U$ defines a distinct, smaller quadratic form `stokesRobustLossU` (`stokesRobustLossU_le_stokesRobustLoss`, `exists_stokesRobustLossU_lt_stokesRobustLoss`) with constant $\alpha_U$ (`stokes_robustness_estimateU`).

## Source & Attribution

- **Title**: *Collocation-based Robust Variational Physics-Informed Neural Networks (CRVPINN)*
- **Author(s)**: Marcin Łoś, Tomasz Służalec, Paweł Maczuga, Askold Vilkha, Carlos Uriarte, Maciej Paszyński
- **Copyright**: Copyright © 2024 Marcin Łoś, Tomasz Służalec, Paweł Maczuga, Askold Vilkha, Carlos Uriarte, Maciej Paszyński (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.02300 (`arXiv:2401.02300v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

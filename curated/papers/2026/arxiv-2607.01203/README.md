# GPU-Parallel Linearization Error Bounds for Real-Time Robust Optimal Control of Nonlinear and Neural Network Dynamics

Lean 4 formalization of the mathematical definitions, error bounds, system-level synthesis (SLS) characterizations, reachable-tube safety certificates, iterative control updates, and benchmark dynamical models from Jeffrey Fang, Keyi Shen, Anutam Srinivasan, and Glen Chou, *GPU-Parallel Linearization Error Bounds for Real-Time Robust Optimal Control of Nonlinear and Neural Network Dynamics* (`arXiv:2607.01203v1`). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`).

## Formalization Notes

During the formalization of `arXiv:2607.01203v1`, three statement and proof discrepancies (along with one minor notational typo) in the source text were identified, verified with compiling Lean counterexamples, and addressed in the formalized theorems.

---

### 1. Lifted Block Dimensions and Factorization in Lemma 1

- **Source location**: Appendix C, Lemma 1 (the lifted LTV dynamics, System Level Constraint, controller gain, and forward-propagation equations).
- **Note**:
  1. The lifted disturbance matrix $\bar{\mathbf{E}} := \mathrm{blk\_diag}(I_{n_x}, \bar{E}_0, \dots, \bar{E}_{n-1})$ has $N + 1$ block rows (indexed $0, \dots, N$, with $n - 1$ written for $N - 1$), whereas the lifted System Level Constraint writes $I_{N n_x}$ and the proof writes $N$-block vectors $[x_0^\top, \dots, x_{n-1}^\top]^\top$ and $[w_0^\top, \dots, w_{n-1}^\top]^\top$ (omitting the initial disturbance $w_{-1} = x_0$ and final state $x_N$).
  2. The controller gain formula in Lemma 1 writes $\mathcal{K} = (\mathbf{\Phi}^u \mathbf{E}^\ddagger)(\mathbf{\Phi}^x \bar{\mathbf{E}}^\ddagger)^{-1}$ with $\mathbf{E}^\ddagger$ in place of $\bar{\mathbf{E}}^\ddagger$, and the forward-propagation relation in the lemma statement writes $\mathbf{\Phi}^x_{j+1,j} = \bar{E}_j$ (which holds for the $(N + 1)$-block lifted system with $\bar{\mathbf{E}} = \mathrm{blk\_diag}(I_{n_x}, \bar{E}_0, \dots, \bar{E}_{N-1})$).
  3. The equivalence between causal state-feedback $u = \mathcal{K} x$ and the lifted System Level Constraint requires $(\mathbf{\Phi}^x, \mathbf{\Phi}^u)$ to factor through $\bar{\mathbf{E}}$ (equivalently, $\mathbf{\Phi}^x \bar{\mathbf{E}}^\ddagger \bar{\mathbf{E}} = \mathbf{\Phi}^x$ and $\mathbf{\Phi}^u \bar{\mathbf{E}}^\ddagger \bar{\mathbf{E}} = \mathbf{\Phi}^u$), which is automatic when $\bar{E}_j$ is square invertible but not when $n_w^{(j)} > n_x$.
- **Counterexample**: `Papers.arxiv_2607_01203.lem_right_invertible_nonfactoring_counterexample` (`Papers/arxiv_2607_01203/RightInvertibleSLS.lean`) constructs a system with $N = 1, n_x = n_u = 1$, right-invertible $\bar{E}_0 = [1\;\;0]$, and block-lower-triangular $(\mathbf{\Phi}^x, \mathbf{\Phi}^u)$ satisfying the SLC where $\mathbf{\Phi}^x w = 0$ while $\mathbf{\Phi}^u w \neq 0$ for a unit disturbance $w$, showing no matrix $\mathcal{K}$ can satisfy $u = \mathcal{K} x$.
- **Amended formalization**: Formalized on the $(N + 1)$-block index `Fin (N + 1)` with explicit causal block-lower-triangularity and factorization through $\bar{\mathbf{E}}$ in `lem_right_invertible_closedLoop_to_slc` and `lem_right_invertible_slc_to_closedLoop` (`Papers/arxiv_2607_01203/RightInvertibleSLS.lean`).

---

### 2. Forward Propagation Formula in Lemma 1

- **Source location**: Appendix C, Lemma 1 (the forward-propagation equations in the lemma statement and proof).
- **Note**: The forward-propagation equations in Lemma 1 state that for $\mathcal{K} = (\mathbf{\Phi}^u \bar{\mathbf{E}}^\ddagger)(\mathbf{\Phi}^x \bar{\mathbf{E}}^\ddagger)^{-1}$, the disturbance gains satisfy the single-block relation $\mathbf{\Phi}^u_{k,j}\bar{E}_j^\ddagger = \mathcal{K}_{k,j}\mathbf{\Phi}^x_{k,j}\bar{E}_j^\ddagger$ and $\mathbf{\Phi}^x_{k+1,j}\bar{E}_j^\ddagger = (A_k + B_k \mathcal{K}_{k,j})\mathbf{\Phi}^x_{k,j}\bar{E}_j^\ddagger$. Because $\mathcal{K}$ is block lower triangular rather than block diagonal, expanding $\mathcal{K}(\mathbf{\Phi}^x \bar{\mathbf{E}}^\ddagger) = \mathbf{\Phi}^u \bar{\mathbf{E}}^\ddagger$ yields a causal convolution over $m \in [j, k]$ rather than a single diagonal product.
- **Counterexample**: `Papers.arxiv_2607_01203.lem_right_invertible_literal_forward_prop_counterexample` (`Papers/arxiv_2607_01203/RightInvertibleSLS.lean`) constructs an explicit causal SLC solution for $N = 4, n_x = n_u = 1, A_k = B_k = \bar{E}_j = 1$ with $\mathcal{K} = (\mathbf{\Phi}^u \bar{\mathbf{E}}^\ddagger)(\mathbf{\Phi}^x \bar{\mathbf{E}}^\ddagger)^{-1}$ for which both $(\mathbf{\Phi}^u \bar{\mathbf{E}}^\ddagger)_{3,1} \neq \mathcal{K}_{3,1}(\mathbf{\Phi}^x \bar{\mathbf{E}}^\ddagger)_{3,1}$ and $(\mathbf{\Phi}^u \bar{\mathbf{E}}^\ddagger)_{3,1} \neq \mathcal{K}_{3,3}(\mathbf{\Phi}^x \bar{\mathbf{E}}^\ddagger)_{3,1}$ (and similarly for $(\mathbf{\Phi}^x \bar{\mathbf{E}}^\ddagger)_{4,1}$).
- **Amended formalization**: `lem_right_invertible_forward_prop_repaired` (`Papers/arxiv_2607_01203/RightInvertibleSLS.lean`) proves the exact causal convolution identity
  $$(\mathbf{\Phi}^u \bar{\mathbf{E}}^\ddagger)_{k,j} = \sum_{m=j}^{k} \mathcal{K}_{k,m} (\mathbf{\Phi}^x \bar{\mathbf{E}}^\ddagger)_{m,j}, \qquad (\mathbf{\Phi}^x \bar{\mathbf{E}}^\ddagger)_{k+1,j} = A_k (\mathbf{\Phi}^x \bar{\mathbf{E}}^\ddagger)_{k,j} + B_k \sum_{m=j}^{k} \mathcal{K}_{k,m} (\mathbf{\Phi}^x \bar{\mathbf{E}}^\ddagger)_{m,j},$$
  and proves that the single-block forward-propagation identity holds when $\mathcal{K}$ is block diagonal.

---

### 3. Terminal Riccati Symbol and Positive-Definiteness Uniqueness in Proposition 1

- **Source location**: Section 5.1 (Proposition 1) and Appendix C (proof of Proposition 1, backward Riccati propagation equation).
- **Note**:
  1. In the backward Riccati propagation equation in Appendix C, the terminal value matrix is written $\mathcal{G}_{N,j} = \mathcal{Q}^x_{N,j}$ instead of $\mathcal{P}_{N,j} = \mathcal{Q}^x_{N,j}$.
  2. Proposition 1 concludes that any optimizer $(\tilde{\mathbf{\Phi}}^x, \tilde{\mathbf{\Phi}}^u)$ of Eq. (33) and any optimizer $(\hat{\mathbf{\Phi}}^x, \hat{\mathbf{\Phi}}^u)$ of Eq. (34) are equal ($\tilde{\mathbf{\Phi}}^x = \hat{\mathbf{\Phi}}^x, \tilde{\mathbf{\Phi}}^u = \hat{\mathbf{\Phi}}^u$). Uniqueness of optimizers requires the standing positive-definiteness assumption $\tilde{Q}, \tilde{Q}_N, \tilde{R} \succ 0$ (Section 5.1 and Appendix E); without positive definiteness, the two problems still share the exact same set of global minimizers, but individual minimizers need not be unique.
- **Counterexample**: `Papers.arxiv_2607_01203.prop_sls_degenerate_nonunique_example` (`Papers/arxiv_2607_01203/SLSOptimizers.lean`) exhibits two distinct causally feasible SLS controllers for $N = 2, n_x = n_u = 1$ with zero cost weights $\mathcal{Q}_{k,j} = 0, \mathcal{Q}_{N,j} = 0$ that both globally minimize Eqs. (33) and (34) while differing in $\mathbf{\Phi}^u_{1,0}$.
- **Amended formalization**: `slsOrigObj_isMin_iff_slsReformObj_isMin` establishes unconditional equivalence of the minimizer sets for general cost matrices, while `prop_sls` and `prop_sls_dual_consistency` (`Papers/arxiv_2607_01203/SLSOptimizers.lean`) prove exact optimizer coincidence $(\tilde{\mathbf{\Phi}}^x, \tilde{\mathbf{\Phi}}^u) = (\hat{\mathbf{\Phi}}^x, \hat{\mathbf{\Phi}}^u)$ under $\tilde{Q}, \tilde{Q}_N, \tilde{R} \succ 0$.

---

### 4. Minor Notational Note in Appendix A

- **Source location**: Appendix A.1 (Satellite dynamics).
- **Note**: In the satellite angular acceleration equation $\dot{\omega} = I_S^{-1}(v - w \times (I_S \omega))$, the symbol $w$ is a typographical variant of the angular velocity state $\omega$ (the state is $x = (q, \omega) \in \mathbb{R}^4 \times \mathbb{R}^3$ and $v \in \mathbb{R}^3$ is the input torque). Formalized in `satelliteVecField` (`Papers/arxiv_2607_01203/DynamicalSystems.lean`) with $\omega \times (I_S \omega)$.

## Source & Attribution

- **Title**: *GPU-Parallel Linearization Error Bounds for Real-Time Robust Optimal Control of Nonlinear and Neural Network Dynamics*
- **Author(s)**: Jeffrey Fang, Keyi Shen, Anutam Srinivasan, Glen Chou
- **Copyright**: Copyright © 2026 Jeffrey Fang, Keyi Shen, Anutam Srinivasan, Glen Chou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.01203 (`arXiv:2607.01203v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content (`arXiv:2607.01203v1`)**:
  - **Section 3 (Preliminaries and Problem Statement)**: multi-dimensional interval boxes, shifted symmetric zonotopes (`c ⊕ G E_d`), row-wise $\ell_1$ dual-norm enclosures, discrete-time nonlinear dynamics with state-dependent disturbance scaling, causal control policy rollouts, exact closed-loop reachable sets $\Omega_k$, and first-order LTV linearization error decomposition $d_k = E_k w_k + r_k^{\mathrm{lin}} + r_k^{\mathrm{dist}}$.
  - **Section 4.1 (Analytic Dynamics — Path-Based Hessian Bound)**: coordinatewise paths and prefix boxes, **Theorem 1** (`taylorRemainderVec_mem_pathHessianBound`), **Corollary 1** (`path_not_looser`, showing $\mathcal{R}_{\ell,\mathrm{path}} \subseteq \mathcal{R}_{\ell,\mathrm{expand}} \subseteq \mathcal{R}_{\ell,\mathrm{classic}}$ for symmetric displacements), a non-symmetric displacement counterexample, and a 2D strict-containment witness.
  - **Sections 4.2–4.3 (Neural Dynamics & Zonotopic Residual Bounds)**: forward IBP and backward CROWN affine relaxations (**Theorem 2**, proved directly from ReLU triangle relaxations in `crown_relu_sound` and `exists_crown_affine_bounds`), **Theorem 3** (`crown_remainder_pointwise`, `crown_remainder_interval`) with exact `sInf`/`sSup` box attainment, interval disturbance mismatch $r_k^{\mathrm{dist}}$, and the zonotopic residual mapping $(\Gamma_c, \Gamma_r)$ (`residualError_mem_zonoMap`, `totalError_mem_combinedZonoMap`).
  - **Section 5.1 & Appendices C, E (Right-Invertible SLS & Equivalent Optimizers)**: Moore–Penrose right inverses $A^\ddagger = A^\top (A A^\top)^{-1}$, block-lower-triangular causality, lifted $(N+1)$-block System Level Constraints, **Lemma 1** (equivalence, repaired causal convolution forward propagation, and counterexamples), time-varying finite-horizon Riccati recursion with cross-terms, Appendix E dual consistency weights $\beta_{k,j}, \tau_{k,j}$, and **Proposition 1** (`prop_sls`, `prop_sls_dual_consistency`).
  - **Sections 5.1–5.2 & Appendices B, D, E (Reachable Tubes, Theorem 4 & GPUSLS-LEO)**: non-zero-centered zonotopic reachable tubes $\bar{\Omega}_k^x, \bar{\Omega}_k^u$, Minkowski sum decompositions, dual-norm interval box overapproximations, linear stagewise and terminal constraint tightenings $h_k, h^f$, surrogate system-level cost $\tilde{H}_0$, linearization-error cost penalty $J_{\mathrm{err}}$, **Theorem 4** (`reachableSet_subset_slsTube`, `thm4_analytic_pbh`, `thm4_neural_crown`), **Algorithm 1** (`gpuslsInnerUpdate_preserves_reachability`), and a concrete nonlinear coupled joint non-vacuity witness (`witness_thm4_nonvacuous`).
  - **Appendix A (Dynamical System Definitions)**: continuous-time vector fields, forward Euler discretizations, disturbance matrices, smoothness proofs, and conservation/decoupling identities for the 7D satellite, 6D planar quadrotor, and $12N$-dimensional coupled 3D quadrotor systems.
- **Empirical evaluations excluded**: GPU runtime timings, JAX/PyTorch implementation benchmarks, and empirical Monte Carlo rollout plots in Sections 1 and 6 are experimental evaluations rather than mathematical claims and are not part of the formalization.

## Module Map

- `Papers/arxiv_2607_01203.lean` — Root export module importing all formalization leaves.
- `Papers/arxiv_2607_01203/Basic.lean` — Interval boxes, zonotopes, dual-norm bounds, nonlinear dynamics, causal rollouts, and linearization residuals (Section 3).
- `Papers/arxiv_2607_01203/AnalyticLEB.lean` — Path-based interval Hessian linearization error bound and containment hierarchy (Section 4.1, Theorem 1 & Corollary 1).
- `Papers/arxiv_2607_01203/NeuralLEB.lean` — CROWN affine relaxations, remainder interval enclosure, and zonotopic residual maps (Sections 4.2–4.3, Theorems 2 & 3).
- `Papers/arxiv_2607_01203/RightInvertibleSLS.lean` — Right-invertible disturbance SLS characterization, controller gain formula, and repaired causal convolution propagation (Section 5.1 & Appendix C, Lemma 1).
- `Papers/arxiv_2607_01203/SLSOptimizers.lean` — Time-varying Riccati recursion, dual consistency weights, and equivalent SLS QP optimizers (Section 5.1 & Appendices C, E, Proposition 1).
- `Papers/arxiv_2607_01203/Reachability.lean` — Non-zero-centered zonotopic reachable tubes, Minkowski sum decompositions, interval box overapproximations, constraint tightenings, and residual zonotope soundness bridges (Section 5.1).
- `Papers/arxiv_2607_01203/ClosedLoopSafety.lean` — Causal nonlinear SLS feedback policy, Theorem 4 closed-loop reachable set overapproximation and safety certificates, GPUSLS-LEO inner iterate safety, and joint non-vacuity witness (Section 5.2 & Appendices B, D, E, Theorem 4 & Algorithm 1).
- `Papers/arxiv_2607_01203/DynamicalSystems.lean` — Satellite (7D), planar quadrotor (6D), and coupled 3D quadrotors ($12N$D) benchmark dynamics, smoothness, and structural invariants (Appendix A).
- `## Formalization Notes` — Statement discrepancies and formalization notes for `arXiv:2607.01203v1`.

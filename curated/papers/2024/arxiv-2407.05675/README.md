# Low-Rank Approximated Kalman Filter Using Oja's Principal Component Flow

Lean 4 formalization of Daiki Tsuzuki and Kentaro Ohki, *Low-rank approximated Kalman filter using Oja's principal component flow for discrete-time linear systems* (`arXiv:2407.05675v1`, `SICE24.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2407_05675`.

## Formalization Notes

The notes below record mathematical inaccuracies identified in Daiki Tsuzuki and Kentaro Ohki, *Low-rank approximated Kalman filter using Oja's principal component flow for discrete-time linear systems* (`arXiv:2407.05675v1`, `SICE24.tex`), together with machine-checked counterexamples and verified repairs in `Papers.arxiv_2407_05675`.

### 1. Omitted $A_d$ Factor on the Measurement-Noise Covariance Term in Eq. `(eq:Vs+1)`

- **Source location**: `SICE24.tex`, Section 3.1, lines 254–265 (unnumbered display for $\tilde{e}_{k+1}$ and Eq. `(eq:Vs+1)`).
- **Statement in source**: Defining the one-step-ahead prediction error $\tilde{e}_k := x[k] - \tilde{x}_{k|k-1}$, the source writes
  $$\tilde{e}_{k+1} = A_d(I_n - U_k \tilde{F}_k C)\tilde{e}_k + G_d w[k] - U_k \tilde{F}_k H v[k]$$
  and deduces the one-step error covariance update
  $$\tilde{V}_{k+1|k} = (A_d - A_d U_k \tilde{F}_k C)\tilde{V}_{k|k-1}(A_d - A_d U_k \tilde{F}_k C)^\top + G_d^2 + U_k \tilde{F}_k M \tilde{F}_k^\top U_k^\top, \qquad M := H H^\top.$$
- **Mathematical issue**: From Steps 3–4 (Eqs. `(eq:LKFxs)`–`(eq:LKFxs+1)`), the filtered update is $\tilde{x}_{k|k} = \tilde{x}_{k|k-1} + U_k \tilde{F}_k (y[k] - C \tilde{x}_{k|k-1})$ and the one-step-ahead prediction is $\tilde{x}_{k+1|k} = A_d \tilde{x}_{k|k}$. Subtracting $\tilde{x}_{k+1|k}$ from $x[k+1] = A_d x[k] + G_d w_d[k]$ with $y[k] = C x[k] + H v_d[k]$ multiplies the innovation term $U_k \tilde{F}_k H v_d[k]$ on the left by $A_d$:
  $$\tilde{e}_{k+1} = A_d(I_n - U_k \tilde{F}_k C)\tilde{e}_k + G_d w_d[k] - A_d U_k \tilde{F}_k H v_d[k].$$
  Consequently, the measurement-noise contribution to $\tilde{V}_{k+1|k} = \mathbb{E}[\tilde{e}_{k+1} \tilde{e}_{k+1}^\top]$ is $(A_d U_k \tilde{F}_k) M (A_d U_k \tilde{F}_k)^\top$ rather than $U_k \tilde{F}_k M \tilde{F}_k^\top U_k^\top$.
- **Counterexample (`Papers/arxiv_2407_05675/LowRankFilter.lean`)**: `exists_errata_eq_Vs_plus_1_counterexample` exhibits a scalar ($1 \times 1$) system satisfying all standing assumptions ($A_d = 2$, $G_d = C = H = U_0 = 1$, $P_0 = 0 \succeq 0$, $R_0 = 1 \succ 0$, $\det(H) = 1 \ne 0$, $U_0^\top U_0 = 1$), for which $\tilde{F}_0 = 1/2$, the true covariance is $\tilde{V}_{1|0} = 2$, and the paper's formula evaluates to $5/4 \ne 2$.
- **Verified repair (`Papers/arxiv_2407_05675/LowRankFilter.lean`)**: `lowRankErrorCovStep` and `lowRankErrorCov` include the factor $A_d$ on both sides of $M$:
  $$\tilde{V}_{k+1|k} = (A_d - A_d U_k \tilde{F}_k C)\tilde{V}_{k|k-1}(A_d - A_d U_k \tilde{F}_k C)^\top + G_d G_d^\top + (A_d U_k \tilde{F}_k) M (A_d U_k \tilde{F}_k)^\top,$$
  proved exact along any second-order white-noise realization in `vecCov_sub_lowRankPredState_eq_lowRankErrorCov`.

### 2. Omitted Sampling Non-Resonance Hypothesis in Lemma 3 (`lem:LKF_observable`)

- **Source location**: `SICE24.tex`, Section 3.2, lines 320–343 (Lemma 3 `lem:LKF_observable` and its proof).
- **Statement in source**: The source asserts unconditionally that for any sampling period $h > 0$ and any $\bar{U} \in \mathcal{U}$, observability of $(C, A)$ implies observability of both $(C, A_d)$ (where $A_d = e^{A h}$) and $(C_{\bar{U}}, A_{\bar{U}})$ (where $C_{\bar{U}} = C \bar{U}$ and $A_{\bar{U}} = \bar{U}^\top A_d \bar{U}$).
- **Mathematical issue**: By the Kalman–Bertram sampling criterion, observability of $(C, A)$ implies observability of $(C, e^{A h})$ if and only if $e^{\lambda_i h} \ne e^{\lambda_j h}$ whenever $\lambda_i \ne \lambda_j$ are distinct eigenvalues of $A$ with non-orthogonal / shared-output eigenspaces. When two distinct eigenvalues of $A$ differ by an integer multiple of $2\pi i / h$, $A_d = e^{A h}$ acquires a repeated eigenvalue with a 2-dimensional eigenspace on which $C$ can vanish, destroying observability of both $(C, A_d)$ and $(C_{\bar{U}}, A_{\bar{U}})$.
- **Counterexample (`Papers/arxiv_2407_05675/LowRankReduction.lean`)**: `exists_errata_lem_LKF_observable_counterexample` constructs the $3 \times 3$ system
  $$A = \begin{pmatrix} 0 & -1 & 0 \\ 1 & 0 & 0 \\ 0 & 0 & -1 \end{pmatrix}, \quad G = I_3, \quad C = \begin{pmatrix} 1 & 0 & 1 \end{pmatrix}, \quad H = I_1, \quad h = 2\pi, \quad r = 2, \quad \bar{U} = \begin{pmatrix} 1 & 0 \\ 0 & 1 \\ 0 & 0 \end{pmatrix},$$
  and proves that $(A, G)$ is controllable, $(C, A)$ is observable, $A$ has a rank-$2$ spectral gap (`ojaSpectralGap A 2`), and $\bar{U} \in \mathcal{U}(A, 2)$, yet $A_d = \mathrm{diag}(1, 1, e^{-2\pi})$ and $A_{\bar{U}} = I_2$ with $C_{\bar{U}} = \begin{pmatrix} 1 & 0 \end{pmatrix}$, so neither $(C, A_d)$ nor $(C_{\bar{U}}, A_{\bar{U}})$ is observable.
- **Verified repairs (`Papers/arxiv_2407_05675/LowRankReduction.lean`)**:
  1. `isObservable_reduced_of_isObservable_discretized`: observability of $(C, A_d)$ unconditionally implies observability of $(C_{\bar{U}}, A_{\bar{U}})$ for every $\bar{U} \in \mathbb{S}(A, r)$.
  2. `isObservable_discretized_and_reduced_of_nonresonant`: if $(C, A)$ is observable and $h > 0$ satisfies the sampling non-resonance condition $e^{\lambda_1 h} = e^{\lambda_2 h} \implies \lambda_1 = \lambda_2$ for all eigenvalues $\lambda_1, \lambda_2 \in \mathbb{C}$ of $A$, then both $(C, A_d)$ and $(C_{\bar{U}}, A_{\bar{U}})$ are observable for every $\bar{U} \in \mathbb{S}(A, r)$.
  3. `exists_pos_forall_isObservable_discretized_and_reduced`: for every observable pair $(C, A)$, there exists $h_0 > 0$ such that both $(C, A_d)$ and $(C_{\bar{U}}, A_{\bar{U}})$ are observable for all $0 < h < h_0$ and every $\bar{U} \in \mathbb{S}(A, r)$.

## Source & Attribution

- **Title**: *Low-rank approximated Kalman filter using Oja's principal component flow for discrete-time linear systems*
- **Author(s)**: Daiki Tsuzuki, Kentaro Ohki
- **Copyright**: Copyright © 2024 Daiki Tsuzuki, Kentaro Ohki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.05675 (`arXiv:2407.05675v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axioms**: Every declaration in `Papers.arxiv_2407_05675` and its supporting `PaperLib` prerequisites is proved using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Scope**: Formalizes all mathematical definitions, equations, lemmas, propositions, and theorems from Sections 2, 3, and 5 of `arXiv:2407.05675v1`, together with an exact concrete 3-state instantiation matching the Section 4 rank-criterion setup (`exists_lowRankKalmanFilter_fin_three_witness`). Monte Carlo trajectory plots (Figures 2–3 in Section 4) are empirical visualizations rather than mathematical theorems.
- **Formalization notes**: Two mathematical discrepancies in `arXiv:2407.05675v1` (an omitted $A_d$ factor on the measurement-noise term in Eq. `(eq:Vs+1)` and an omitted sampling non-resonance hypothesis in Lemma 3 `lem:LKF_observable`) are documented with machine-checked counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2407_05675.lean`](Papers/arxiv_2407_05675/): Root umbrella module re-exporting all submodules below.
- [`Papers/arxiv_2407_05675/KalmanFilter.lean`](Papers/arxiv_2407_05675/KalmanFilter.lean): Section 2.1 continuous-to-discrete system matrices (`discretizedStateMat`, `discretizedNoiseCov`, `discretizedNoiseMat`, `obsNoiseCov`), standard discrete-time Kalman filter recursion (Eqs. `(eq:KFini)`–`(eq:Ps+1)`), second-order error covariance propagation (`vecCov_sub_kalmanPredState_eq_kalmanPredCov`), and Proposition 1 (`prop:KF stability`: unique positive-definite DARE solution, Schur stability, and Riccati convergence).
- [`Papers/arxiv_2407_05675/OjaFlow.lean`](Papers/arxiv_2407_05675/OjaFlow.lean): Section 2.2 Oja differential equation (`ojaVecField`, `IsOjaSol`, Eq. `(eq:DFOja)`), global forward existence/uniqueness, Stiefel manifold invariance, equilibrium set $\mathbb{S}(A, r)$ (`ojaEquilibriumSet`), right $O(r)$-invariance, spectral gap (`ojaSpectralGap`), principal equilibrium set $\mathcal{U}(A, r)$ (`ojaPrincipalSet`), and nonemptiness under a spectral gap.
- [`Papers/arxiv_2407_05675/OjaEigenvalues.lean`](Papers/arxiv_2407_05675/OjaEigenvalues.lean): Proposition 3 (`prop.eigenvalue_preservation`: characteristic polynomial and dominant complex eigenvalue multiset preservation on $\mathcal{U}(A, r)$), unique right-$O(r)$ gauge between principal equilibria, and compactness of $\mathcal{U}(A, r)$.
- [`Papers/arxiv_2407_05675/OjaSpectralDecomp.lean`](Papers/arxiv_2407_05675/OjaSpectralDecomp.lean): Spectral-gap block decomposition, Sylvester intertwiner, exponential quotient decay (`oja_quot_exp_decay_on_Ico`), and local coordinate bounds near $\mathcal{U}(A, r)$.
- [`Papers/arxiv_2407_05675/OjaStability.lean`](Papers/arxiv_2407_05675/OjaStability.lean): Proposition 2 (`prop:Ojaflow_stability`: local exponential/asymptotic set stability of $\mathcal{U}(A, r)$ on $\mathrm{St}(r, n)$ and instability of $\mathbb{S}(A, r) \setminus \mathcal{U}(A, r)$).
- [`Papers/arxiv_2407_05675/ContinuousQRGauge.lean`](Papers/arxiv_2407_05675/ContinuousQRGauge.lean): Section 5 continuous-time reduced QR gauge relation $U'(t) = U(t) W(t)$ with $W'(t) = W(t) S(t)$, $S(t)^\top = -S(t)$ (`qrGauge_isContinuousQRSol`), and non-convergence of $U'(t)$ to any single point of $\mathcal{U}(A, r)$ (`not_tendsto_qrGauge_const_skew`).
- [`Papers/arxiv_2407_05675/LowRankFilter.lean`](Papers/arxiv_2407_05675/LowRankFilter.lean): Section 3.1 reduced system matrices (`reducedStateMat`, `reducedNoiseMat`, `reducedObsMat`), low-rank Kalman filter recursion (Eqs. `(eq:LKFini)`–`(eq:Rs+1)`), Sherman–Morrison–Woodbury inversion (`woodbury_inv_eq`, `woodbury_posDef_of_posDef`), Table 1 per-step flop polynomials (`kfFlops`, `ifFlops`, `lkfFlops`, `lkfFlops_lt_kfFlops_of_lt_threshold`), exact second-order prediction error covariance propagation (`vecCov_sub_lowRankPredState_eq_lowRankErrorCov`), and counterexample to Eq. `(eq:Vs+1)` (`exists_errata_eq_Vs_plus_1_counterexample`).
- [`Papers/arxiv_2407_05675/LowRankReduction.lean`](Papers/arxiv_2407_05675/LowRankReduction.lean): Section 3.2 Lemma 1 (`lem:AU_eUTAU`: $A_{\bar{U}} = \exp(\bar{U}^\top A \bar{U} h)$ and complementary block exponential), Lemma 2 (`lem:AU_eigenvalue`: eigenvalue/eigenvector mapping $\lambda_i \mapsto e^{\lambda_i h}$), and Lemma 3 (`lem:LKF_observable`: resonant-sampling counterexample `exists_errata_lem_LKF_observable_counterexample`, reduction from discrete observability `isObservable_reduced_of_isObservable_discretized`, and non-resonant / small-step repairs `isObservable_discretized_and_reduced_of_nonresonant`, `exists_pos_forall_isObservable_discretized_and_reduced`).
- [`Papers/arxiv_2407_05675/LowRankRiccati.lean`](Papers/arxiv_2407_05675/LowRankRiccati.lean): Section 3.2 Lemma 4 (`lem:reachable`: reachability of $(A_d, G_d)$ and $(A_{\bar{U}}, G_{\bar{U}})$), Proposition 4 (`prop:tildeR_unique`: unique positive-definite steady-state reduced Riccati solution $\tilde{R}_{\bar{U}}$, Schur stability of $A_{\bar{U}}(I_r - \tilde{F} C_{\bar{U}})$, and convergence of $\tilde{R}_{k+1|k}$), and Proposition 5 (`prop:P_uniqueness`: right-$O(r)$ invariance of $\bar{U} \tilde{R}_{\bar{U}} \bar{U}^\top$ and $A_d (I_n - \bar{U} \tilde{F}_{\bar{U}} C)$ across $\mathcal{U}(A, r)$).
- [`Papers/arxiv_2407_05675/Stability.lean`](Papers/arxiv_2407_05675/Stability.lean): Section 3.2 Proposition 6 (`prop:LKF_eigenvalue`: closed-loop characteristic polynomial factorization `charpoly_lowRankClosedLoop_eq_mul_compl` and eigenvalue multiset `roots_charpoly_lowRankClosedLoop_eq`), Theorem 1 (`therem:stabilitycondtion_rank`: minimum-rank stability criterion $r \ge r'$ in `lowRankClosedLoop_isSchurStable_iff`), error-covariance boundedness equivalence (`bddAbove_lowRankErrorCovStep_iterate_iff_isSchurStable`), and concrete 3-state non-vacuity witness (`exists_lowRankKalmanFilter_fin_three_witness`).

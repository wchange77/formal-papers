# Interpretable Gradient Descent for Kalman Gain (Lean 4 Formalization)

## Formalization Notes

Source: M. A. Belabbas and A. Olshevsky, *Interpretable Gradient Descent for Kalman Gain*, `arXiv:2507.14354` (`main.tex`).

### 1. Omitted Positive-Semidefiniteness Hypothesis in Quadratic Form Dominance

- **Source location**: `main.tex`, Section 4, Lemma `\label{lemma:ratio_quadratic}`, lines 443–450.
- **Compiled source statement**:
  > Let $M, N$ be symmetric matrices such that for all $x \in \mathbb{R}^n$, $x^\top N x = 0$ implies $x^\top M x = 0$. Then there exists $\beta < \infty$ such that $x^\top M x \leq \beta x^\top N x$.
- **Note**: The statement assumes only symmetry of $M$ and $N$, omitting the hypothesis that $M$ and $N$ are positive semidefinite ($M \succeq 0$, $N \succeq 0$). Without positive semidefiniteness—even when $N \succeq 0$ and only $M$ is allowed to be indefinite—the claimed inequality fails. Moreover, the proof in the source uses the real matrix square roots $N^{1/2}$ and $N^{\dagger/2}$, which are only real symmetric matrices when $N \succeq 0$.
- **Compiling counterexample**: Proved as `Papers.arxiv_2507_14354.not_forall_ratio_quadratic_without_posSemidef` in `Papers/arxiv_2507_14354/Coercivity.lean`. For $n = 2$, let
  $$M = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, \qquad N = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}.$$
  Both $M$ and $N$ are real symmetric (with $N \succeq 0$). Whenever $x = (x_1, x_2)^\top \in \mathbb{R}^2$ satisfies $x^\top N x = x_1^2 = 0$, we have $x_1 = 0$ and hence $x^\top M x = 2 x_1 x_2 = 0$. Yet for every $\beta \in \mathbb{R}$, choosing $x = (1, (|\beta| + 1)/2)^\top$ gives $x^\top N x = 1$ and $x^\top M x = |\beta| + 1 > \beta = \beta (x^\top N x)$.
- **Amended statement and impact on downstream proofs**: Proved as `Papers.arxiv_2507_14354.exists_quadratic_le_mul_of_posSemidef` in `Papers/arxiv_2507_14354/Coercivity.lean` under the additional hypotheses `M.PosSemidef` and `N.PosSemidef`, yielding a constant $\beta \ge 0$ with $x^\top M x \leq \beta (x^\top N x)$ for all $x \in \mathbb{R}^n$. In Section 4 of the paper (lines 485–487, within the proof of `\label{thm:convergence_main}`), the lemma is applied to the Hessian quadratic form $\frac{1}{2}\langle \Delta L, \nabla^2 J_{\mathrm{innov}}(L_{\mathrm{KF}})[\Delta L]\rangle_F$ at the global minimizer $L_{\mathrm{KF}}$ and the nonnegative quadratic form $\|D_K(\Delta L)\|_F^2$, both of which are positive semidefinite. In the Lean formalization, `bddAbove_lossCrossCovRatio` (`Papers/arxiv_2507_14354/KalmanGain.lean`) establishes finiteness of the ratio constant $c$ unconditionally via the nondegeneracy bound $\mu \|\Delta L\|_F \le \|D_K(\Delta L)\|_F$ (`exists_pos_mul_norm_le_fderiv_crossCov`).

## Source & Attribution

- **Title**: *Interpretable Gradient Descent for Kalman Gain*
- **Author(s)**: M. A. Belabbas, A. Olshevsky
- **Copyright**: Copyright © 2025 M. A. Belabbas, A. Olshevsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.14354 (`arXiv:2507.14354`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification Status

All compiled definitions, intermediate lemmas, counterexamples, and main theorems in `main.tex` (`arXiv:2507.14354`) are formalized in Lean 4 inside `namespace Papers.arxiv_2507_14354` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

Key scope and formalization notes:

- **Statement repair (`## Formalization Notes`)**: Lemma `\label{lemma:ratio_quadratic}` (Section 4) does not hold as stated without positive semidefiniteness of $M$ and $N$. Both a $2 \times 2$ counterexample (`not_forall_ratio_quadratic_without_posSemidef`) and the sharp positive-semidefinite theorem (`exists_quadratic_le_mul_of_posSemidef`) are proved in [`Coercivity.lean`](Papers/arxiv_2507_14354/Coercivity.lean); see [Formalization Notes](#formalization-notes).
- **Continuous-time gradient flow scope**: In accordance with the paper, the convergence theorem is formalized for the continuous-time gradient flow $\dot{L}(t) = -\nabla_L J_{\mathrm{innov}}(L(t))$; discrete-time and stochastic gradient updates are discussed only motivationally in Section 1 and have no numbered claims in the source.
- **Dimension and carrier conventions**: State and observation spaces use finite index types `[Fintype n]`, `[Fintype p]` (with `[Nonempty n]` wherever steady-state matrix covariances or minimum eigenvalues are formed). The formalization reuses shared carriers for discrete Schur stability, Stein operators, observability Gramians, stabilizing DARE solutions, second-order stochastic realizations, Frobenius matrix calculus, and LaSalle's invariance principle from `Mathlib`, `TauCeti`, and `PaperLib`.

## Module Map

| File | Summary |
|:--- |:--- |
| [`../arxiv-2507.14354.lean`](Papers/arxiv_2507_14354/) | Umbrella module re-exporting all submodules of `Papers.arxiv_2507_14354`. |
| [`Defs.lean`](Papers/arxiv_2507_14354/Defs.lean) | Filter dynamics, stabilizing gain sets $\mathcal{S}, \tilde{\mathcal{S}}$, steady-state covariances $P, \tilde{P}, P^-, \Sigma_\delta$, losses $J_{\mathrm{innov}}, J_{\mathrm{pred}}$, Gramians $W_o, X_o$, cross-covariance $K(L)$, positivity lemmas (`rem:Qeta_posdef`), cross-covariance formula (`lem:covlemma_main`), and the predictor bridge $J_{\mathrm{innov}}(L) = J_{\mathrm{pred}}(AL)$. |
| [`StochasticLimits.lean`](Papers/arxiv_2507_14354/StochasticLimits.lean) | Finite-time $L^2(P)$ covariance and cross-covariance recursions and steady-state limits $\lim_{t\to\infty} \mathrm{Cov}(e_t) = P(L)$, $\lim_{t\to\infty}\mathrm{Cov}(\delta_{t+1}) = \Sigma_\delta(L)$, and $\lim_{t\to\infty}\mathrm{Cov}(e_{t+1}, \delta_{t+1}) = K(L)$ for $L \in \mathcal{S}$. |
| [`Gradient.lean`](Papers/arxiv_2507_14354/Gradient.lean) | Openness of $\mathcal{S}, \tilde{\mathcal{S}}$, $C^\infty$ smoothness, Frobenius gradient identity $\nabla_L J_{\mathrm{innov}}(L) = -2 W_o(L) K(L)$ (`lem:gradlemma_main`, `thm:grad1_main`), and second-order Taylor remainder at stationary points with $K(L_\star) = 0$. |
| [`Coercivity.lean`](Papers/arxiv_2507_14354/Coercivity.lean) | Counterexample and sharp PSD repair of `lemma:ratio_quadratic`, predictor lower bounds (`eq:jlowerbound`), coercivity of $J_{\mathrm{pred}}$ and $J_{\mathrm{innov}}$ (`thm:coercivity_J_G`, `Lemma:coercivity`), and compactness of sublevel sets $\mathcal{L}_0$. |
| [`SpuriousExample.lean`](Papers/arxiv_2507_14354/SpuriousExample.lean) | Formalization of the counterexample: observability of $(A, C)$ without observability of $(A, CA)$, spurious stationary points $(l_1, 0)^\top$ failing to converge to $L_{\mathrm{KF}}$, and non-compact sublevel sets. |
| [`KalmanGain.lean`](Papers/arxiv_2507_14354/KalmanGain.lean) | Steady-state Kalman gain $L_{\mathrm{KF}}$ via the dual DARE, orthogonality principle $K(L_{\mathrm{KF}}) = 0$ and uniqueness, global and strict optimality of $L_{\mathrm{KF}}$ via Joseph completion of squares, nondegeneracy of $D_K = dK(L_{\mathrm{KF}})$, $\kappa > 0$, and finiteness of the PL ratio $c$. |
| [`Convergence.lean`](Papers/arxiv_2507_14354/Convergence.lean) | Forward invariance of $\mathcal{L}_0$, global existence and uniqueness of the gradient flow (`eq:grad_flow_main`), LaSalle convergence $L(t) \to L_{\mathrm{KF}}$, geometric rate $e^{-4(\kappa^2/c)t}$ (`thm:convergence_main`), combined existence/uniqueness/convergence, and the non-degenerate $2 \times 2$ witness `nondegenerate_kalman_gradient_witness`. |
| [Formalization Notes](#formalization-notes) | Statement discrepancy note for `\label{lemma:ratio_quadratic}` with counterexample and repair references. |

## Correspondence with Source Paper

| Source item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 2: LTI filter (`eq:state_dyn`–`eq:update_state`), $F(L), \mathcal{S}, \Sigma_\delta(L), J_{\mathrm{innov}}(L)$ | `filterStateEst`, `filterEstError`, `filterInnovation`, `filterEstError_succ`, `filterInnovation_eq`, `closedLoopF`, `stabilizingGains`, `innovCov`, `innovLoss` ([`Defs.lean`](Papers/arxiv_2507_14354/Defs.lean)) |
| Section 2–3: steady-state limits of $\mathrm{Cov}(e_t), \mathrm{Cov}(\delta_{t+1}), \mathrm{Cov}(e_{t+1}, \delta_{t+1})$ | `IsLTINoiseRealization`, `IsSecondOrderRealization.to_isLTINoiseRealization`, `tendsto_vecCov_filterEstError`, `tendsto_vecCov_filterInnovation`, `tendsto_vecCrossCov_filter` ([`StochasticLimits.lean`](Papers/arxiv_2507_14354/StochasticLimits.lean)) |
| Section 3: $e_t, K(L), W_o(L)$ (`eq:Wo_lyap_def`) | `crossCov`, `obsGramian`, `obsGramian_eq`, `posSemidef_obsGramian`, `posDef_obsGramian_of_isObservable_mul` ([`Defs.lean`](Papers/arxiv_2507_14354/Defs.lean)) |
| Theorem `\label{thm:grad1_main}`: $\nabla_L J_{\mathrm{innov}}(L) = -2 W_o(L) K(L)$ | `hasGradientAt_innovLoss`, `gradient_innovLoss_eq` ([`Gradient.lean`](Papers/arxiv_2507_14354/Gradient.lean)) |
| Section 3.1: $Q_\eta(L), P(L), P^-(L), J_{\mathrm{innov}}(L)$ (`eq:eff_noise_def`–`eq:jinnov_def`) | `effectiveNoiseCov`, `steadyStateErrorCov`, `steadyStateErrorCov_eq`, `posDef_steadyStateErrorCov`, `aPrioriErrorCov`, `innovLoss_eq_trace_add` ([`Defs.lean`](Papers/arxiv_2507_14354/Defs.lean)) |
| Lemma `\label{rem:Qeta_posdef}`: $Q_\eta(L) \succ 0$ | `posDef_effectiveNoiseCov` ([`Defs.lean`](Papers/arxiv_2507_14354/Defs.lean)) |
| Lemma `\label{lem:covlemma_main}`: $K(L)$ formula | `crossCov_eq`, `crossCov_eq_aPriori` ([`Defs.lean`](Papers/arxiv_2507_14354/Defs.lean)) |
| Lemma `\label{lem:gradlemma_main}`: gradient formula | `isOpen_stabilizingGains`, `contDiffOn_steadyStateErrorCov`, `contDiffOn_innovLoss`, `hasFDerivAt_steadyStateErrorCov`, `hasFDerivAt_innovLoss`, `hasGradientAt_innovLoss_formula` ([`Gradient.lean`](Papers/arxiv_2507_14354/Gradient.lean)) |
| Section 4: $L_{\mathrm{KF}}$, orthogonality principle, strict optimality, $\mathcal{L}_0, \kappa, c$ | `steadyStateAPrioriCov`, `kalmanGain`, `kalmanGain_mem_stabilizingGains`, `crossCov_kalmanGain_eq_zero`, `eq_kalmanGain_of_crossCov_eq_zero`, `innovLoss_kalmanGain_le`, `innovLoss_kalmanGain_lt`, `sublevelSet`, `minObsGramianEig`, `lossCrossCovRatio`, `minObsGramianEig_pos`, `bddAbove_lossCrossCovRatio`, `innovLoss_sub_le_lossCrossCovRatio_mul` ([`Defs.lean`](Papers/arxiv_2507_14354/Defs.lean), [`KalmanGain.lean`](Papers/arxiv_2507_14354/KalmanGain.lean)) |
| Theorem `\label{thm:convergence_main}` (with Assumptions `assum:obs_main` and `assum:stabilizable_main`) | `sublevelSet_forward_invariant`, `exists_gradFlow`, `eq_of_gradFlow`, `convergence_main`, `existsUnique_gradFlow_convergence` ([`Convergence.lean`](Papers/arxiv_2507_14354/Convergence.lean)) |
| Intended-domain joint satisfiability witness | `witnessA`, `witnessC`, `witnessQw`, `witnessRv`, `witnessL₀`, `nondegenerate_kalman_gradient_witness` ([`Convergence.lean`](Papers/arxiv_2507_14354/Convergence.lean)) |
| Spurious stationary points counterexample | `spuriousA`, `spuriousC`, `spuriousQw`, `spuriousRv`, `spuriousGain`, `isObservable_spuriousA_spuriousC`, `not_isObservable_spuriousA_spuriousCA`, `mem_stabilizingGains_spurious_iff`, `innovLoss_spuriousGain`, `hasGradientAt_innovLoss_spuriousGain`, `hasGradientAt_innovLoss_spuriousGain_zero`, `spurious_stationary_point_not_converge`, `not_isCompact_sublevelSet_spurious` ([`SpuriousExample.lean`](Papers/arxiv_2507_14354/SpuriousExample.lean)) |
| Lemma `\label{Lemma:coercivity}`: coercivity of $J_{\mathrm{innov}}$ and compactness of $\mathcal{L}_0$ | `tendsto_innovLoss_atTop_of_isObservable_mul`, `isCompact_sublevelSet` ([`Coercivity.lean`](Papers/arxiv_2507_14354/Coercivity.lean)) |
| Lemma `\label{lemma:ratio_quadratic}`: quadratic form dominance | `not_forall_ratio_quadratic_without_posSemidef` (counterexample), `exists_quadratic_le_mul_of_posSemidef` (repaired PSD theorem) ([`Coercivity.lean`](Papers/arxiv_2507_14354/Coercivity.lean)) |
| Section 5: predictor filter $\tilde{F}(L), \tilde{P}(L), \tilde{\mathcal{S}}, J_{\mathrm{pred}}(L)$ (`eq:jpred_def`) & bridge | `predClosedLoopF`, `predSteadyStateErrorCov`, `predStabilizingGains`, `predLoss`, `predObsGramian`, `mem_stabilizingGains_iff_mul_mem_predStabilizingGains`, `aPrioriErrorCov_eq_predSteadyStateErrorCov`, `innovLoss_eq_predLoss` ([`Defs.lean`](Papers/arxiv_2507_14354/Defs.lean)) |
| Lemma `\label{thm:coercivity_J_G}`: Expanded Coercivity Lemma (Parts 1 & 2) | `predLoss_ge_minEig_mul_trace_predObsGramian`, `predLoss_ge_minEig_Rv_mul_sum_norm_sq`, `tendsto_predLoss_atTop_of_isObservable`, `tendsto_innovLoss_atTop_of_isObservable_mul` ([`Coercivity.lean`](Papers/arxiv_2507_14354/Coercivity.lean)) |

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2507_14354'
lake exe axioms --module 'Papers.arxiv_2507_14354'
```

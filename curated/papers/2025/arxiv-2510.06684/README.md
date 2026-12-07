# AutoBalance: An Automatic Balancing Framework for Training Physics-Informed Neural Networks

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Kang An, Chenhao Si, Ming Yan, and Shiqian Ma, *"AutoBalance: An Automatic Balancing Framework for Training Physics-Informed Neural Networks"* (`arXiv:2510.06684v1`, `main.tex`).

---

### 1. Statement Discrepancy in Corollary 1.1, Part 1

- **Source location**: `main.tex` (`arXiv:2510.06684v1`), Section 3.2, Corollary 1.1, line 205; compare Appendix A.4, lines 992–998.
- **Lean declarations**: `corollary_condnum_autoAdam_cond_le`, `corollary_condnum_autoAdam_repaired`, `corollary_condnum_autoAdam_of_le`, and `corollary_condnum_printed_counterexample` in [`Papers/arxiv_2510_06684/CurvatureBalance.lean`](Papers/arxiv_2510_06684/CurvatureBalance.lean).

#### Description of the Discrepancy

In Section 3.2 (Corollary 1.1, line 205), assuming the initialization $w^0$ satisfies Bounded Initialization for $L_1(w) = \frac{1}{2} w^\top w$ with constants $C_{1,1}, C_{1,2} > 0$ and for $L_2(w) = \frac{1}{2} w^\top A^\top A w$ with constants $C_{2,1}, C_{2,2} > 0$, the printed statement bounds the one-step $W$-weighted convergence ratio of bias-uncorrected AutoAdam ($\beta_1 = 0, \beta_2 = 1$) by
$$\frac{\frac{C_{1,2}}{C_{1,1}} + \frac{C_{2,2}}{C_{2,1}} - 1}{\frac{C_{1,2}}{C_{1,1}} + \frac{C_{2,2}}{C_{2,1}} + 1}.$$
In Appendix A.4 (`\label{append:coro_proof}`, lines 992–998), the proof analyzes the symmetric preconditioned matrix
$$M_{\mathrm{sym}} = (D_1^0)^{-1} + (D_2^0)^{-1/2} A^\top A (D_2^0)^{-1/2},$$
where $D_1^0 = \mathrm{diag}(|\nabla L_1(w^0)|)$ and $D_2^0 = \mathrm{diag}(|\nabla L_2(w^0)|)$. Using $C_{1,1} I \preceq D_1^0 \preceq C_{1,2} I$ and $C_{2,1} \lambda_{\max}(A^\top A) I \preceq D_2^0 \preceq C_{2,2} \lambda_{\max}(A^\top A) I$ together with $(D_2^0)^{-1/2} A^\top A (D_2^0)^{-1/2} \succeq 0$, the proof establishes
$$\lambda_{\max}(M_{\mathrm{sym}}) \le \frac{1}{C_{1,1}} + \frac{1}{C_{2,1}}, \qquad \lambda_{\min}(M_{\mathrm{sym}}) \ge \frac{1}{C_{1,2}},$$
and concludes (line 998) that
$$\kappa(M_{\mathrm{sym}}) \le \frac{C_{1,2}}{C_{1,1}} + \frac{C_{1,2}}{C_{2,1}},$$
which has $C_{1,2}$ rather than $C_{2,2}$ in the second numerator. Because the lower bound $\lambda_{\min}(M_{\mathrm{sym}}) \ge 1 / C_{1,2}$ is obtained by dropping the positive semidefinite term $(D_2^0)^{-1/2} A^\top A (D_2^0)^{-1/2}$ (which can have a zero or arbitrarily small eigenvalue when $A$ is singular or ill-conditioned), $C_{2,2}$ does not control $\lambda_{\min}(M_{\mathrm{sym}})$, and the printed formula with $C_{2,2} / C_{2,1}$ does not hold in general when $C_{1,2} > C_{2,2}$.

#### Explicit $2 \times 2$ Counterexample

The theorem `corollary_condnum_printed_counterexample` constructs an explicit invertible $2 \times 2$ instance satisfying all standing and local hypotheses of Theorem 1 and Corollary 1.1:
$$A = \frac{1}{101} \begin{pmatrix} 9900 & 2000 \\ -20 & 99 \end{pmatrix}, \qquad w^0 = \begin{pmatrix} -1 \\ 5 \end{pmatrix},$$
with Bounded Initialization constants
$$C_{1,1} = 1, \quad C_{1,2} = 5, \qquad C_{2,1} = \frac{1}{500}, \quad C_{2,2} = \frac{1}{100}.$$
For this instance:
1. $A$ is invertible ($\det A = 100$) and $A^\top A$ is symmetric positive definite with $\lambda_{\max}(A^\top A) = 10000$ (attained along $(99, 20)^\top$).
2. Both initial gradients $\nabla L_1(w^0) = (-1, 5)^\top$ and $\nabla L_2(w^0) = A^\top A w^0 = (9700/101, 2485/101)^\top$ have strictly nonzero coordinates, and Bounded Initialization holds for both $L_1$ and $L_2$:
   $$1 \le |\nabla L_1(w^0)_i| \le 5, \qquad \frac{1}{500} \cdot 10000 = 20 \le |\nabla L_2(w^0)_i| \le 100 = \frac{1}{100} \cdot 10000 \quad (i \in \{0, 1\}).$$
3. The printed combination evaluates to
   $$\frac{C_{1,2}}{C_{1,1}} + \frac{C_{2,2}}{C_{2,1}} = 5 + 5 = 10, \qquad \frac{10 - 1}{10 + 1} = \frac{9}{11}.$$
4. However, $\lambda_{\max}(M_{\mathrm{sym}}) \ge \frac{9801}{97} > 100$ (tested at $(1, 0)^\top$) and $\lambda_{\min}(M_{\mathrm{sym}}) \le \frac{9781398}{28235485} < \frac{1}{2}$ (tested at $\mathrm{diag}(|\nabla L_2(w^0)|)^{1/2} (-20, 99)^\top$), so $\kappa(M_{\mathrm{sym}}) > 200 > 10$.
5. Furthermore, at step $t = 0$, the first coordinate of $w^1(\eta)$ remains $-1$ for every step size $\eta \in \mathbb{R}$, and the squared $W$-weighted norm satisfies
   $$\|w^1(\eta)\|_W^2 = \frac{24850 - 9940\eta + 40198\eta^2}{101} > \left(\frac{9}{11}\right)^2 \frac{24850}{101} = \left(\frac{9}{11}\right)^2 \|w^0\|_W^2$$
   for every $\eta \in \mathbb{R}$ (both at the optimal step size $\eta^*$ of Theorem 1 and globally over all $\eta \in \mathbb{R}$).

#### Sharp Amended Statement and Conditional Validity

1. **Unconditional amended bound (`corollary_condnum_autoAdam_cond_le` and `corollary_condnum_autoAdam_repaired`)**: Following Appendix A.4 (line 998), for any $A \ne 0$ and any Bounded Initialization constants $C_{1,1}, C_{1,2}, C_{2,1}, C_{2,2} > 0$, we have $\kappa(M_{\mathrm{sym}}) \le \frac{C_{1,2}}{C_{1,1}} + \frac{C_{1,2}}{C_{2,1}}$ and linear convergence in both $\lVert\cdot\rVert_W$ and the Euclidean norm with contraction factor
   $$\frac{\frac{C_{1,2}}{C_{1,1}} + \frac{C_{1,2}}{C_{2,1}} - 1}{\frac{C_{1,2}}{C_{1,1}} + \frac{C_{1,2}}{C_{2,1}} + 1}.$$
2. **Conditional validity of the printed formula (`corollary_condnum_autoAdam_of_le`)**: Under the additional assumption $C_{1,2} \le C_{2,2}$, we have $\frac{C_{1,2}}{C_{2,1}} \le \frac{C_{2,2}}{C_{2,1}}$, so the printed bound
   $$\frac{\frac{C_{1,2}}{C_{1,1}} + \frac{C_{2,2}}{C_{2,1}} - 1}{\frac{C_{1,2}}{C_{1,1}} + \frac{C_{2,2}}{C_{2,1}} + 1}$$
   holds.

## Source & Attribution

- **Title**: *AutoBalance: An Automatic Balancing Framework for Training Physics-Informed Neural Networks*
- **Author(s)**: Kang An, Chenhao Si, Ming Yan, Shiqian Ma
- **Copyright**: Copyright © 2025 Kang An, Chenhao Si, Ming Yan, Shiqian Ma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.06684 (`arXiv:2510.06684v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Formalization Scope

This directory contains a Lean 4 formalization of the mathematical definitions, adaptive optimization algorithms, PDE benchmark formulations, evaluation metrics, and convergence theorems in Kang An, Chenhao Si, Ming Yan, and Shiqian Ma, *"AutoBalance: An Automatic Balancing Framework for Training Physics-Informed Neural Networks"* (`arXiv:2510.06684v1`).

- **Axioms and completeness**: Every lemma, proposition, theorem, and corollary in this formalization is proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or external postulates.
- **Scope boundary**: All formal definitions, algorithms, analytical PDE benchmarks, evaluation metrics, and theoretical convergence guarantees from `main.tex` (`arXiv:2510.06684v1`) are formalized. Empirical neural-network training experiments, GPU runtime benchmarks, and visual error heatmaps (Sections 3.3, 4, and Appendices A.2–A.3) are experimental in nature and outside the scope of deductive proof; however, the underlying update-scale invariance property (Section 3.3), all three benchmark PDEs and their exact analytical solutions (Appendix A.2), and the discrete test error metrics (Appendix A.3) are formalized in full.
- **Namespace**: All declarations live inside `namespace Papers.arxiv_2510_06684`.

---

## Module Structure

| Module | Mathematical Content |
|:--- |:--- |
| [`Papers/arxiv_2510_06684.lean`](Papers/arxiv_2510_06684/) | Top-level umbrella module re-exporting all formalization submodules. |
| [`Papers/arxiv_2510_06684/Algorithms.lean`](Papers/arxiv_2510_06684/Algorithms.lean) | Diagonal curvature preconditioners (`absDiag`, `invSqrtAbsDiag`) with symmetry, positive definiteness, invertibility, continuous-functional-calculus square root, and Loewner order bounds; state and rollout definitions for `AutoAdamW` (Algorithm 1), bias-uncorrected `Adam` (Algorithm 2), and bias-uncorrected `AutoAdam` (Algorithm 3); exact `β₁ = 0, β₂ = 1` preconditioned gradient descent reductions; and positive gradient-scale invariance of `AutoAdam` update directions and parameter trajectories. |
| [`Papers/arxiv_2510_06684/PINNBenchmarks.lean`](Papers/arxiv_2510_06684/PINNBenchmarks.lean) | Forward and inverse PINN collocation loss functionals (`pinnResidualLoss`, `pinnBoundaryLoss`, `pinnCompositeLoss`, `pinnDataObservationLoss`, `pinnInverseLoss`), exact equivalences with `NeuralNetwork` loss definitions, `ContDiff ℝ ⊤` smoothness for `Real.tanh`-activated `NeuralNetwork.ANN` realizations, discrete MSE / sum-of-squared-error and $L^\infty$ test metrics (`testSumSquaredError`, `testLInfError`), and exact analytical solutions with PDE, boundary, and zero-loss proofs for the 1D reaction-diffusion system, 2D Helmholtz equation, and 2D Poisson inverse problem. |
| [`Papers/arxiv_2510_06684/CurvatureBalance.lean`](Papers/arxiv_2510_06684/CurvatureBalance.lean) | Composite quadratic loss `L(w) = L₁(w) + L₂(w)` with Fréchet gradients and strict global minimum at `0`; Bounded Initialization (`IsBoundedInitWith`, `IsBoundedInit`); symmetric spectral contraction bounds and optimal spectral step size; Theorem 1 (`theorem_main_result_autoAdam`, `theorem_main_result_adam`, `theorem_main_result`); Corollary 1.1 (`corollary_condnum_autoAdam_repaired`, `corollary_condnum_autoAdam_of_le`, `corollary_condnum_adam`); and an explicit `2 × 2` counterexample (`corollary_condnum_printed_counterexample`) to the unguarded printed formula in Corollary 1.1 Part 1. |

---

## Source-to-Lean Correspondence (`arXiv:2510.06684v1`)

All line numbers below refer to `main.tex` (`arXiv:2510.06684v1`).

| Source Location | Paper Item | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 3.1, Eqs. (`\ref{eq:pde_system}`), (`\ref{eq:pinn_loss}`), (`\ref{eq:loss_components}`) (lines 134–153) | Forward PDE system, composite PINN loss $L(w) = \lambda_F L_{\mathrm{res}}(w) + \lambda_B L_{\mathrm{bc}}(w)$, and smooth neural-network realizations | `pinnResidualLoss`, `pinnBoundaryLoss`, `pinnCompositeLoss`, `pinnCompositeLoss_nonneg`, `pinnCompositeLoss_eq_zero_iff`, `ann_realizeEuclidScalar_tanh_contDiff`, `ann_bias_pinnCompositeLoss_tanh_contDiff` (`PINNBenchmarks.lean`) |
| Section 3.2, Eq. (`\ref{pro:special}`) (lines 166–172) | Quadratic model $L(w) = \frac{1}{2} w^\top w + \frac{1}{2} w^\top A^\top A w$ with unique minimizer $w^* = 0$ | `quadraticObj`, `quadraticGrad`, `hasGradientAt_quadraticObj`, `lossOne`, `lossTwo`, `compositeQuadraticLoss`, `hasGradientAt_lossOne`, `hasGradientAt_lossTwo`, `hasGradientAt_compositeQuadraticLoss`, `compositeQuadraticLoss_eq_zero_iff`, `compositeQuadraticLoss_strict_min` (`CurvatureBalance.lean`) |
| Section 3.2, Definition 1 (`\ref{def:bounded_init}`) (lines 175–181) | Bounded Initialization $C_1 \lambda_{\max}(H) \le \lvert[\nabla f(w^0)]_i\rvert \le C_2 \lambda_{\max}(H)$ | `IsBoundedInitWith`, `IsBoundedInit`, `isBoundedInitWith_iff_loewner`, `IsBoundedInitWith.grad_ofLp_ne_zero` (`CurvatureBalance.lean`) |
| Section 3.2 & Appendix A.4, Theorem 1 (`\ref{thm:main_result}`, `\ref{append:LemmaProof}`) (lines 184–198, 912–975) | Linear convergence of bias-uncorrected `AutoAdam` and `Adam` in weighted norms $\lVert\cdot\rVert_W$, $\lVert\cdot\rVert_{W_{\mathrm{Adam}}}$ and Euclidean norm | `IsWeightedLinearlyConvergent`, `autoAdamWeightMatrix`, `autoAdamSymmPrecond`, `adamWeightMatrix`, `adamSymmPrecond`, `theorem_main_result_autoAdam`, `theorem_main_result_adam`, `theorem_main_result` (`CurvatureBalance.lean`) |
| Section 3.2 & Appendix A.4, Corollary 1.1 (`\ref{cor:condnum}`, `\ref{append:coro_proof}`) (lines 201–211, 978–1014) | Condition-number upper bounds and one-step convergence ratios under Bounded Initialization | `corollary_condnum_autoAdam_cond_le`, `corollary_condnum_autoAdam_repaired`, `corollary_condnum_autoAdam_of_le`, `corollary_condnum_adam_cond_le`, `corollary_condnum_adam`, `corollary_condnum_printed_counterexample` (`CurvatureBalance.lean`) |
| Section 3.3 (`\ref{sec:GradientBalance}`) (lines 236–256) | Update-scale harmonization under task-wise gradient rescaling | `noBiasAutoAdam_direction_task_scale_invariant`, `noBiasAutoAdam_direction_scale_invariant`, `noBiasAutoAdamRollout_zero_one_params_scale_invariant` (`Algorithms.lean`) |
| Appendix A.1, Eqs. (`\ref{eq:pde_inverse}`), (`\ref{eq:pinn_inverse_loss}`), (`\ref{eq:data_loss}`) (lines 426–448) | Inverse-problem PDE system, data loss $L_{\mathrm{data}}$, and composite inverse loss | `pinnDataObservationLoss`, `pinnInverseLoss`, `pinnDataObservationLoss_eq_dataLoss`, `pinnInverseLoss_eq_pinnDataLoss`, `pinnInverseLoss_nonneg`, `pinnInverseLoss_eq_zero_iff` (`PINNBenchmarks.lean`) |
| Appendix A.2 (`\ref{app: Dataset Details}`) (lines 456–470) | 1D reaction-diffusion benchmark on $[-\pi, \pi] \times [0, 1]$ | `reactionDiffusionExact`, `reactionDiffusionSource`, `reactionDiffusionExact_pde`, `reactionDiffusionExact_boundary_pi`, `reactionDiffusionExact_boundary_neg_pi`, `reactionDiffusionExact_initial`, `reactionDiffusionExact_pinnCompositeLoss_eq_zero` (`PINNBenchmarks.lean`) |
| Appendix A.2 (`\ref{app: Dataset Details}`) (lines 472–487) | 2D Helmholtz benchmark on $[-1, 1]^2$ with $a_1 = a_2 = 5, k = 1$ | `helmholtzExact`, `helmholtzSource`, `helmholtzExact_pde`, `helmholtzExact_boundary`, `helmholtzExact_benchmark_five_pde`, `helmholtzExact_benchmark_five_boundary`, `helmholtzExact_pinnCompositeLoss_eq_zero` (`PINNBenchmarks.lean`) |
| Appendix A.2 (`\ref{app: Dataset Details}`) (lines 489–507) | 2D Poisson inverse benchmark on $[0, 1]^2$ | `poissonInverseExactU`, `poissonInverseExactA`, `poissonInverseSourceF`, `poissonInverseExactA_pos`, `poissonInverseExactA_ge_one_fifth`, `poissonInverseExact_pde`, `poissonInverseExactU_boundary`, `poissonInverseExact_pinnInverseLoss_eq_zero` (`PINNBenchmarks.lean`) |
| Appendix A.3, Eqs. (`\ref{L1error}`), (`\ref{Linferror}`) (lines 550–553) | Discrete MSE (sum of squared errors) and $L^\infty$ test metrics | `testSumSquaredError`, `testLInfError`, `testLInfError_eq_maxAbsError`, `testSumSquaredError_eq_card_mul_rootMeanSquareError_sq`, `testLInfError_le_sqrt_testSumSquaredError` (`PINNBenchmarks.lean`) |
| Appendix A.4, Algorithm 1 (`\ref{AutoAdamW}`) (lines 857–876) | `AutoAdamW` for $n$ loss terms | `AutoAdamWState`, `AutoAdamWState.init`, `autoAdamWFirstMomentHat`, `autoAdamWSecondMomentHat`, `autoAdamWDirection`, `autoAdamWStep`, `autoAdamWRollout`, `autoAdamWRollout_sqrt_denom_pos` (`Algorithms.lean`) |
| Appendix A.4, Algorithm 2 (`\ref{alg:AdamWwithnobias}`) (lines 877–890) | `Adam` without bias correction | `NoBiasAdamState`, `NoBiasAdamState.init`, `noBiasAdamStep`, `noBiasAdamRollout`, `noBiasAdamRollout_zero_one_params_succ` (`Algorithms.lean`) |
| Appendix A.4, Algorithm 3 (`\ref{alg:nobiasAutoAdam}`) (lines 892–910) | `AutoAdam` for $n$ loss functions without bias correction | `NoBiasAutoAdamState`, `NoBiasAutoAdamState.init`, `noBiasAutoAdamDirection`, `noBiasAutoAdamStep`, `noBiasAutoAdamRollout`, `noBiasAutoAdamRollout_zero_one_params_succ`, `noBiasAutoAdamRollout_zero_one_params_succ_two` (`Algorithms.lean`) |

---

## Formalization Conventions

- **Routine standing hypotheses**: In Theorem 1 and Corollary 1.1, diagonal preconditioners such as $(D_1^0)^{-1} = \mathrm{diag}(|\nabla L_1(w^0)|)^{-1}$ and $(D_2^0)^{-1} = \mathrm{diag}(|\nabla L_2(w^0)|)^{-1}$ require nonzero initial gradient coordinates so that division by zero does not occur, and Bounded Initialization for $L_2$ requires $A \neq 0$ so that $\lambda_{\max}(A^\top A) > 0$. These standard non-degeneracy conditions are stated explicitly as hypotheses in the Lean theorems, and the ambient dimension $d$ is modeled by any nonempty finite index type `ι` (`[Fintype ι] [Nonempty ι]`).
- **Formalization notes**: In Corollary 1.1 Part 1 (`\label{cor:condnum}`, Section 3.2, line 205 of `main.tex`), the printed convergence ratio uses $\frac{C_{1,2}}{C_{1,1}} + \frac{C_{2,2}}{C_{2,1}}$, whereas the proof in Appendix A.4 (line 998) derives $\kappa \le \frac{C_{1,2}}{C_{1,1}} + \frac{C_{1,2}}{C_{2,1}}$. When $C_{1,2} > C_{2,2}$, the printed formula does not hold in general; see `## Formalization Notes` for the full analysis, the explicit $2 \times 2$ counterexample (`corollary_condnum_printed_counterexample`), and the repaired and conditional theorems (`corollary_condnum_autoAdam_repaired`, `corollary_condnum_autoAdam_of_le`).

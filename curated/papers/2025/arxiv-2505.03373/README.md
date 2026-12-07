# SPAP: Structured Pruning via Alternating Optimization and Penalty Methods (`arXiv:2505.03373v1`)

## Formalization Notes

All citations below refer strictly to the compiled LaTeX source `SPAP.tex` (before `\end{document}`) of Hanyu Hu and Xiaoming Yuan, *"SPAP: Structured Pruning via Alternating Optimization and Penalty Methods"* (`arXiv:2505.03373v1`).

---

### 1. Non-Exactness of Finite-Penalty Reformulation for Positive Optimal Value

- **Source location**: `SPAP.tex`, Section 3.2 (*"A Penalty Method"*), line 261 (following Eq. `(5)`).
- **Compiled source statement**: After defining the quadratic penalty problem
  $$\min_{\bm{W}, \bm{s}} \frac{1}{2} \|\bm{W}\bm{X} - \bm{Y}\|_F^2 + \frac{\rho}{2} \sum_{i=1}^n \bm{s}_i \|\bm{W}[:, i]\|_2^2 \quad \text{s.t. } \bm{1}^\top \bm{s} = \lambda,\; \bm{s} \in [0, 1]^n,$$
  the text states: *"For sufficiently large $\rho$, the penalized model (5) yields the same optimal solutions as the relaxed model (4)."*
- **Note**: When the relaxed problem `(4)` has strictly positive optimal value $v_{\text{rel}} > 0$, quadratic penalty minimization does not yield exact equivalence for any finite $\rho > 0$. Because the penalty term $\frac{\rho}{2} \bm{s}_i \|\bm{W}[:, i]\|_2^2$ is quadratic in $\bm{W}[:, i]$ while the residual gradient with respect to $\bm{W}[:, i]$ is nonzero at a constrained minimizer, shrinking a penalized column to size $\Theta(1/\rho)$ produces a first-order $O(1/\rho)$ decrease in $\frac{1}{2} \|\bm{W}\bm{X} - \bm{Y}\|_F^2$ that strictly exceeds the $O(1/\rho)$ penalty cost.
- **Compiling Lean counterexample**: [`Papers.arxiv_2505_03373.penalty_not_exact_counterexample`](Papers/arxiv_2505_03373/PenaltyConvergence.lean) takes $m = 1$, $n = 2$, $p = 2$, $\lambda = 1$, $X = I_2$, and $Y = \begin{pmatrix} 1 & 1 \end{pmatrix}$. Every relaxed-feasible pair has reconstruction error $\frac{1}{2} \|W X - Y\|_F^2 \ge \frac{1}{2}$, attained at $W_{\text{rel}} = \begin{pmatrix} 0 & 1 \end{pmatrix}$ and $s_{\text{rel}} = (1, 0)$. For **every** finite $\rho > 0$, choosing $W' = \begin{pmatrix} \frac{1}{1+\rho} & 1 \end{pmatrix}$ and $s' = (1, 0)$ yields
  $$P_\rho(W', s') = \frac{\rho}{2(1+\rho)} < \frac{1}{2}.$$
  Consequently, for every finite $\rho > 0$:
  1. No optimal solution of `(4)` is optimal for `(5)`, and
  2. No optimal solution of `(5)` is feasible (hence none is optimal) for `(4)`.
- **Repaired formalization** (`Papers/arxiv_2505_03373/PenaltyConvergence.lean`):
  - **Exactness under zero optimal reconstruction error**: [`penalty_exact_of_zero_relaxed_value`](Papers/arxiv_2505_03373/PenaltyConvergence.lean) proves that whenever $v_{\text{rel}} = 0$, exact equivalence holds for all $\rho > 0$: every relaxed minimizer minimizes `(5)`, and every minimizer of `(5)` is relaxed-optimal with $P_\rho(W_\rho, s_\rho) = 0$.
  - **Explicit $O(1/\rho)$ feasibility, hard-rounding, finite-threshold exact recovery, and value-gap rates**: For general $v_{\text{rel}} \ge 0$ and any $\lambda \le n$, [`penalty_feasibility_violation_bound`](Papers/arxiv_2505_03373/PenaltyConvergence.lean) proves $\|W_\rho \operatorname{diag}(s_\rho)\|_F^2 \le \frac{2 v_{\text{rel}}}{\rho}$, [`penalty_value_gap_bound`](Papers/arxiv_2505_03373/PenaltyConvergence.lean) establishes $0 \le v_{\text{rel}} - P_\rho(W_\rho, s_\rho) \le \frac{K^2 v_{\text{rel}} \|X\|_F^2}{\rho} + \frac{K^2 v_{\text{rel}} \|X\|_F^4}{\rho^2}$ (with $K = n - \lambda + 1$) and bounds the discrete excess of `W_round := NeuralNetwork.gluZeroCols W_ρ (maskOfSubset J)` for every $\lambda$-largest subset $J$ of $s_\rho$, [`exists_penalty_threshold_exact_recovery`](Papers/arxiv_2505_03373/PenaltyConvergence.lean) proves there exists a finite threshold $\rho_0 > 0$ such that for all $\rho \ge \rho_0$, hard-rounding to any $\lambda$-largest subset $J$ of $s_\rho$ and refitting (`pruneZeroColsMin X Y J`, `maskOfSubset J`) recovers an **exact** global optimal solution of both `(3)` and `(4)`, and [`tendsto_penaltyValue_atTop`](Papers/arxiv_2505_03373/PenaltyConvergence.lean) proves $\lim_{\rho \to \infty} v_{\text{pen}}(\rho) = v_{\text{rel}}$.

---

### 2. Algorithm 1 Inner-Loop Indexing, Step Offset, and Top-Complement Selection

- **Source location**: `SPAP.tex`, Section 3.2, Algorithm 1 (*"A penalty method for model (4)"*), lines 330–334.
- **Compiled source statement**:
  ```latex
  \FOR{$l \leftarrow$ 1 to n}
      \IF{$\text{score}\left(\bm{s}_j^{(k)}\right) \leq \mathrm{Top}_{n-\lambda}\left(\text{score}\left(\bm{s}_j^{(k-1)}\right)\right)$}
          \STATE $\bm{s}_l^{(k+\frac12)} \leftarrow$ 1
      \ENDIF
  \ENDFOR
  ```
- **Note**:
  1. **Out-of-scope loop variable**: The loop index is $l$, whereas the condition evaluates $\text{score}(\bm{s}_j^{(k)})$ on an unbound index $j$.
  2. **Undefined step-$0$ reference**: The threshold $\operatorname{Top}_{n-\lambda}(\text{score}(\bm{s}_j^{(k-1)}))$ references iteration $k - 1$, which is undefined at $k = 0$ (since only $\bm{s}^{(0)}, \bm{W}^{(0)}, \rho^{(0)}$ are initialized on line 324).
  3. **Threshold rank convention ($\mathrm{Top}_{n-\lambda}$ vs. $\lambda$ smallest)**: Line 286 states *"The $\lambda$ entries of $\bm{s}$ corresponding to the smallest scores are then set to 1, with the remaining entries set to 0."* Under standard order-statistic notation where $\mathrm{Top}_k(c)$ denotes the $k$-th largest value, the $\lambda$-th smallest score is $\mathrm{Top}_{n-\lambda+1}(c)$; testing $c_l \le \mathrm{Top}_{n-\lambda}(c)$ instead sets the $\lambda + 1$ smallest entries to $1$ (or selects the $n - \lambda$ smallest scores, the complement of the $\lambda$ largest scores), departing from $\sum_l s_l = \lambda$ whenever $2\lambda \neq n$ and increasing the $s$-subproblem objective `(10)`.
- **Compiling Lean witness**: [`Papers.arxiv_2505_03373.penaltyAlg1_top_complement_bug_witness`](Papers/arxiv_2505_03373/PenaltyConvergence.lean) demonstrates on $m = 1$, $n = 4$, $\lambda = 1$, and $W = \begin{pmatrix} 1 & 2 & 3 & 4 \end{pmatrix}$ (column squared norms $c = (1, 4, 9, 16)$) that selecting the smallest-$\lambda$ subset $J_{\text{small}} = \{0\}$ yields $\sum_i s_i = 1$ and $s$-subproblem value $1$, whereas testing $c_l \le \mathrm{Top}_{n-\lambda}(c) = \mathrm{Top}_3(c) = 4$ yields [`sublevelIndices`](Papers/arxiv_2505_03373/PenaltyConvergence.lean) `c 4 = {0, 1}` of cardinality $\lambda + 1 = 2 \neq 1$ (violating `IsRelaxedMask _ 1`) and strictly worse $s$-subproblem value $5 > 1$ (and selecting the $n - \lambda = 3$ smallest entries $\{0, 1, 2\}$ yields cardinality $3 \neq 1$ and value $14 > 1$).
- **Repaired formalization** (`Papers/arxiv_2505_03373/PenaltyMethod.lean`): [`penaltyIterPair`](Papers/arxiv_2505_03373/PenaltyMethod.lean) and [`penaltyIterS`](Papers/arxiv_2505_03373/PenaltyMethod.lean) select a $\lambda$-element subset of smallest step-$k$ scores `spapCompositeScore W^{(k)} X t` (initialized to $0$ outside the subset), which preserves `IsRelaxedMask _ lam` across every step $k$ ([`isRelaxedMask_penaltyIterS`](Papers/arxiv_2505_03373/PenaltyMethod.lean)) and minimizes the linear capped-simplex subproblem ([`isMinOn_penaltyObj_s`](Papers/arxiv_2505_03373/PenaltyMethod.lean)).

---

### 3. Swapped $W_{\text{gate}}^{(k+1)}$ and $W_{\text{up}}^{(k+1)}$ in Hidden-State Update Eq. `(15c)`

- **Source location**: `SPAP.tex`, Section 3.3 (*"Updating the Up and Gate Projections"*), Eq. `(15c)`, line 368.
- **Compiled source statement**:
  $$\bm{Z}^{(k+1)} = \bm{W}_{\text{gate}}^{(k+1)} \bm{X} \odot \sigma\left(\bm{W}_{\text{up}}^{(k+1)} \bm{X}\right),$$
  followed by $\bm{W}_{\text{down}}^{(k+1)} = \bm{Y} (\bm{Z}^{(k+1)})^\top (\bm{Z}^{(k+1)} (\bm{Z}^{(k+1)})^\top)^{-1}$ in Eq. `(15d)`.
- **Note**: In the Swish-GLU forward pass (`SPAP.tex`, lines 206 and 354), the hidden state is $\bm{Z} = \bm{W}_{\text{up}} \bm{X} \odot \sigma(\bm{W}_{\text{gate}} \bm{X})$, applying $\sigma$ to $\bm{W}_{\text{gate}} \bm{X}$ rather than $\bm{W}_{\text{up}} \bm{X}$. Because Hadamard multiplication with $\sigma$ is asymmetric, evaluating Eqs. `(15c)`–`(15d)` with $\bm{W}_{\text{gate}}^{(k+1)}$ and $\bm{W}_{\text{up}}^{(k+1)}$ swapped fails to preserve stationary points or global minima of Eq. `(13)` and can strictly increase the reconstruction loss on every step.
- **Compiling Lean counterexample**: [`Papers.arxiv_2505_03373.alternating_eq13c_swap_counterexample`](Papers/arxiv_2505_03373/AlternatingUpdate.lean) exhibits $m = r = p = 2$ with $X = I_2$, $W_{\text{up}}^{(0)} = I_2$, $W_{\text{gate}}^{(0)} = \operatorname{diag}(1, -1)$, $W_{\text{down}}^{(0)} = I_2$, and $Y = \operatorname{diag}(\sigma(1), \sigma(-1))$. At $\theta_0 = (W_{\text{down}}^{(0)}, W_{\text{up}}^{(0)}, W_{\text{gate}}^{(0)})$:
  1. $f(\theta_0) = 0$, $\theta_0$ is jointly first-order stationary (`IsJointStationary X Y θ₀`), and $Z_0 Z_0^\top = \operatorname{diag}(\sigma(1)^2, \sigma(-1)^2) \succ 0$ is strictly positive definite.
  2. For **every** step size $\eta \in \mathbb{R}$, literal Eqs. `(15c)`–`(15d)` ([`alternatingStepEq13cBuggy`](Papers/arxiv_2505_03373/AlternatingUpdate.lean)) yields an invertible Gram matrix $Z_{\text{swap}} Z_{\text{swap}}^\top = \operatorname{diag}(\sigma(1)^2, \sigma(1)^2)$ yet strictly **increases** $f$ from $0$ to a positive value.
- **Repaired formalization** (`Papers/arxiv_2505_03373/AlternatingUpdate.lean`): Using $Z^{(k+1)} = W_{\text{up}}^{(k+1)} X \odot \sigma(W_{\text{gate}}^{(k+1)} X)$ in [`alternatingStep`](Papers/arxiv_2505_03373/AlternatingUpdate.lean) restores exact quadratic descent on the down-projection update ([`alternatingStep_down_descent`](Papers/arxiv_2505_03373/AlternatingUpdate.lean)), fixed-point invariance at stationary points with positive-definite $Z Z^\top$ ([`alternatingStep_eq_self_of_stationary`](Papers/arxiv_2505_03373/AlternatingUpdate.lean)), converse stationarity from nonzero-step fixed points ([`stationary_of_alternatingStep_eq_self`](Papers/arxiv_2505_03373/AlternatingUpdate.lean)), and strict objective descent for sufficiently small $\eta > 0$ whenever $(\nabla_{W_{\text{up}}} f, \nabla_{W_{\text{gate}}} f) \neq (0, 0)$ ([`alternatingStep_strict_descent_of_nonstationary`](Papers/arxiv_2505_03373/AlternatingUpdate.lean)).

---

### 4. Formalization Notes (Minor Notational Conventions)

- **`SPAP.tex`, Section 3.1, line 204**: The prose writes $\bm{X} \in \mathbb{R}^{n \times p}$ for the input activation matrix immediately before forming $\bm{W}_{\text{up}} \bm{X}$ and $\bm{W}_{\text{gate}} \bm{X}$ with $\bm{W}_{\text{up}}, \bm{W}_{\text{gate}} \in \mathbb{R}^{n \times m}$ and $\bm{W}_{\text{down}} \in \mathbb{R}^{m \times n}$. As confirmed by Section 3.3 (line 349, which writes $\bm{X} \in \mathbb{R}^{m \times p}$ on the matching $m$-dimensional input space) and Figure 1, $\bm{X}$ has shape $m \times p$, and the formalization types `X : Matrix m p ℝ` accordingly.
- **`SPAP.tex`, Section 3.2, lines 283 & 328**: For $\bm{X} \in \mathbb{R}^{n \times p}$ and neuron index $j \in \{1, \dots, n\}$, Eq. `(11)` and Algorithm 1 write $\|\bm{X}[:, j]\|_2$ in the Wanda activation-norm factor $\|\bm{W}[:, j]\|_1 \|\bm{X}[:, j]\|_2$. Because the $j$-th hidden coordinate corresponds to the $j$-th row of $\bm{X} \in \mathbb{R}^{n \times p}$ (`j : n`, `X : Matrix n p ℝ`), the formalization (`wandaScore` in [`PenaltyMethod.lean`](Papers/arxiv_2505_03373/PenaltyMethod.lean)) uses the row Euclidean norm $\|\bm{X}[j, :]\|_2 = \sqrt{\sum_l X_{j,l}^2}$ (`Real.sqrt (Optimization.matrixColNormSq Xᵀ j)`).
- **`SPAP.tex`, Section 3.3, Eq. `(13)`, line 355**: The matrix reconstruction objective writes $\|\bm{W}_{\text{down}}(\bm{W}_{\text{up}}\bm{X} \odot \sigma(\bm{W}_{\text{gate}}\bm{X})) - \bm{Y}\|_2^2$ using $\|\cdot\|_2^2$ for the squared Frobenius norm $\|\cdot\|_F^2$ (matching Eqs. `(3)`, `(4)`, `(5)` and line 372); the formalization (`jointUpdateObj` in [`AlternatingUpdate.lean`](Papers/arxiv_2505_03373/AlternatingUpdate.lean)) uses the squared Frobenius norm `‖swishGluForward Wdown Wup Wgate X - Y‖ ^ 2`.

## Source & Attribution

- **Title**: *SPAP: Structured Pruning via Alternating Optimization and Penalty Methods*
- **Author(s)**: Hanyu Hu, Xiaoming Yuan
- **Copyright**: Copyright © 2025 Hanyu Hu, Xiaoming Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.03373 (`arXiv:2505.03373v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This directory contains a Lean 4 formalization of Hanyu Hu and Xiaoming Yuan, *"SPAP: Structured Pruning via Alternating Optimization and Penalty Methods"* (`arXiv:2505.03373v1`, compiled source `SPAP.tex`).

- **Axiom footprint**: Every definition, theorem, convergence rate, and counterexample is verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms or conjectures.
- **Mathematical coverage**: All mathematical models, optimality theorems, trace/Fréchet gradient derivations, closed-form least-squares updates, iterative algorithms, convergence bounds, and repaired edge cases across **Section 3.1** (structured pruning model & exact continuous relaxation), **Section 3.2 & Algorithm 1** (quadratic penalty method, subproblems, finite-$\rho$ exactness analysis, and $O(1/\rho)$ convergence), **Section 3.3** (joint Swish-GLU alternating minimization & vectorized least-squares equivalence), **Appendix A**, and **Appendix B** are formalized in `Papers/arxiv_2505_03373/`, supported by general reusable matrix-ridge and Swish-GLU infrastructure in `PaperLib/`. Sections 4 and 5 of the preprint consist solely of empirical LLM perplexity/accuracy experiments and ablation tables rather than mathematical claims.
- **Formalization notes**: Three mathematical and algorithmic discrepancies in `arXiv:2505.03373v1` (line 261 finite-$\rho$ exactness when $v_{\text{rel}} > 0$, Algorithm 1 lines 330–334 inner-loop indexing/top-complement bug, and Eq. `(15c)` swapped $W_{\text{gate}}^{(k+1)} / W_{\text{up}}^{(k+1)}$) are documented in `## Formalization Notes` with compiling Lean counterexamples and proved repairs.

---

## Architecture & Module Map

### Reusable Prerequisites (`PaperLib/`)

| Module | Mathematical Content |
|:--- |:--- |
| [`PaperLib/Optimization/Tikhonov/MatrixRidge.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Convex/Tikhonov/MatrixRidge.lean) | Column-weighted matrix ridge objective $J_d(W) = \frac{1}{2}\|WX - Y\|_F^2 + \frac{1}{2}\sum_j d_j \|W[:,j]\|_2^2$, Frobenius gradient $\nabla J_d(W)$, trace annihilation identity $\sum_j d_j \|W[:,j]\|_2^2 = \operatorname{tr}(W^\top W \operatorname{diag}(d))$, and positive-(semi)definiteness and invertibility of $X X^\top + \operatorname{diag}(d)$ and $X X^\top + \operatorname{diag}(d) + \delta I$. |
| [`PaperLib/Optimization/Tikhonov/MatrixRidgeOptimality.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Convex/Tikhonov/MatrixRidgeOptimality.lean) | $C^k$ smoothness, exact Frobenius Fréchet derivative via `frobeniusDualCLM` (bridging `Matrix.frobeniusInnerProductSpace` with `Matrix.module`), quadratic excess identity $J_d(W) - J_d(W^*) = \frac{1}{2}\|(W - W^*)X\|_F^2 + \frac{1}{2}\sum_j d_j \|(W - W^*)[:,j]\|_2^2$, uniqueness of `weightedRidgeSol`, and unconditional global optimality of the Moore–Penrose estimator `weightedRidgePinvSol`. |
| [`PaperLib/NumericalAnalysis/NeuralNetwork/GatedLinearUnit.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/NeuralNetwork/GatedLinearUnit.lean) | Swish-GLU forward pass (`gluForward` and `swishGluForward` on canonical `Matrix.hadamard` `⊙`, `Matrix.map`, and `NeuralNetwork.swish`), rank-one neuron decomposition, and exact forward-pass invariance under column-and-row zeroing (`gluZeroCols`, `gluZeroRows`) and injective submatrix compression (`gluPruneCols`, `gluPruneRows`). |
| [`PaperLib/NumericalAnalysis/NeuralNetwork/GluLeastSquares.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/NeuralNetwork/GluLeastSquares.lean) | Joint $C^k$ smoothness of `swishGluLoss`, exact partial Frobenius Fréchet derivatives (`swishGluGradUp`, `swishGluGradGate`, `swishGluGradDown`), global optimality and quadratic excess for the closed-form/pseudoinverse down-projection (`swishGluDownOpt`, `swishGluDownPinv`), and vectorized Euclidean least-squares equivalence for $W_{\text{up}}$ (`swishGluUpDesign`). |

### Paper Formalization (`Papers/arxiv_2505_03373/`)

| Source Section / Result | Lean File | Key Declarations |
|:--- |:--- |:--- |
| Root export | [`Papers/arxiv_2505_03373.lean`](Papers/arxiv_2505_03373/) | Public re-export of `Relaxation`, `PenaltyMethod`, `PenaltyConvergence`, and `AlternatingUpdate`. |
| Sec. 3.1, Eqs. `(1)`–`(4)`, Theorem 1, Appendix A (Proof of Theorem 1) | [`Relaxation.lean`](Papers/arxiv_2505_03373/Relaxation.lean) | `gluNeuronDecomposition`, `swishGluZeroingInvariance`, `swishGluCompressionInvariance`, `pruneObj`, `IsBinaryMask`, `IsRelaxedMask`, `IsPruneFeasible`, `IsRelaxedFeasible`, `IsPruneOptimal`, `IsRelaxedOptimal`, `card_pruneSupport_ge_of_isRelaxedMask`, `structured_relaxation`, `exists_binary_optimal_of_isRelaxedOptimal`, `isPruneOptimal_iff_isRelaxedOptimal_of_isBinaryMask`, `exists_isPruneOptimal`, `exists_isRelaxedOptimal`, `relaxation_fin_three_witness`. |
| Sec. 3.2, Eqs. `(5)`–`(12)`, Algorithm 1, Appendix B (Derivations of the W-subproblem) | [`PenaltyMethod.lean`](Papers/arxiv_2505_03373/PenaltyMethod.lean) | `penaltyObj`, `penaltyObj_eq_trace`, `penaltyGradW`, `hasFDerivAt_penaltyObj_W`, `penaltyGradW_eq_zero_iff`, `penaltyWOpt`, `penaltyWPinv`, `penaltyWStab`, `isMinOn_penaltyWOpt`, `isMinOn_penaltyWPinv`, `isMinOn_penaltyWStab`, `wandaScore`, `spapCompositeScore`, `isMinOn_linear_cappedSimplex`, `isMinOn_penaltyObj_s`, `softUpdateMask`, `isRelaxedMask_softUpdateMask`, `penaltyIterPair`, `isRelaxedMask_penaltyIterS`, `penaltyIterW_isMinOn`, `penaltyAlgFinalWeight`, `penaltyAlgOutput`. |
| Sec. 3.2 exactness, formalization notes witnesses, & $O(1/\rho)$ convergence | [`PenaltyConvergence.lean`](Papers/arxiv_2505_03373/PenaltyConvergence.lean) | `IsPenaltyOptimal`, `exists_isPenaltyOptimal`, `penalty_not_exact_counterexample`, `sublevelIndices`, `penaltyAlg1_top_complement_bug_witness`, `penalty_exact_of_zero_relaxed_value`, `penalty_feasibility_violation_bound`, `penalty_value_gap_bound`, `exists_penalty_threshold_exact_recovery`, `tendsto_penaltyValue_atTop`. |
| Sec. 3.3, Eqs. `(13)`–`(15)` (Joint Swish-GLU update & alternating minimization) | [`AlternatingUpdate.lean`](Papers/arxiv_2505_03373/AlternatingUpdate.lean) | `jointUpdateObj`, `jointUpdateObj_pruneCols_pruneRows`, `contDiff_jointUpdateObj`, `hasFDerivAt_jointUpdateObj`, `fderiv_jointUpdateObj_eq_zero_iff`, `downSubproblemSol`, `downSubproblemPinv`, `isMinOn_downSubproblemSol`, `isMinOn_downSubproblemPinv`, `jointUpdateObj_sub_downSubproblemPinv`, `jointUpdateUpDesign`, `isMinOn_jointUpdateObj_up_iff_leastSquares`, `GluLayerWeights`, `alternatingStep`, `alternatingSeq`, `alternatingStep_down_descent`, `IsJointStationary`, `alternatingStep_eq_self_of_stationary`, `stationary_of_alternatingStep_eq_self`, `alternatingStep_strict_descent_of_nonstationary`, `alternating_eq13c_swap_counterexample`, `spap_end_to_end_pruning_recovery_witness`. |

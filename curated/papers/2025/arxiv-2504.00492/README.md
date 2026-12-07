# ParallelFlow: Parallelizing Linear Transformers via Flow Discretization

## Formalization Notes

The notes below record four minor typographical discrepancies identified in the compiled LaTeX source of Nicola Muca Cirone and Cristopher Salvi, *"ParallelFlow: Parallelizing Linear Transformers via Flow Discretization"* (`arXiv:2504.00492v1`), together with compiling Lean 4 counterexamples and the amended statements formalized in this repository.

### 1. Figures 1 & 2 (`algorithm_code.tex` line 59; `sig_Delta_code_optimal.tex` line 84): Missing Transpose on `S_0` in Final Contraction

- **Source location (`arXiv:2504.00492v1`)**:
  - `algorithm_code.tex`, line 59 (`chunk_tensorInv_deltaRule`, included in `main.tex` as Figure 1)
  - `sig_Delta_code_optimal.tex`, line 84 (`chunk_sigDeltaRule_optim`, included in `main.tex` as Figure 2)
- **Note**: Both pseudocode listings evaluate `temp = U + einsum(W, S_0, "t i k, k m -> t i m")`, contracting `W` with `S_0` rather than `S_0ᵀ` (`"t i k, m k -> t i m"`). This disagrees with the comment on the immediately preceding line (`# S_1 = S_0 + ( U + (W @ S_0.T)).T @ B`, Figure 1 line 58 and Figure 2 line 83) and with Theorem 3.3 (`\bS_1 = \bS_0 + (\bU + \bW \bS_0^\top)^\top \bB`, `main.tex` line 381). Without transposing `S_0`, the resulting update replaces `S_0` by `S_0ᵀ` inside the flow sum (`untransposed_contraction_eq_flow_sum`).
- **Lean counterexample**: `Papers.arxiv_2504_00492.untransposed_contraction_ne_discreteLowRankState` in `Papers/arxiv_2504_00492/TensorInversion.lean` exhibits an explicit `L = 1, R = 1, d = 2` instance with non-symmetric initial state `S_0 = !![0, 1; 0, 0]` where contracting `W` with `S_0` differs at entry `(1, 0)` from the single-step discrete recurrence `discreteLowRankState`.
- **Amended formalization**: `chunkTensorInvDeltaRule` (`Papers/arxiv_2504_00492/TensorInversion.lean`) and `chunkSigDeltaRuleOptim` (`Papers/arxiv_2504_00492/SignatureDelta.lean`) contract `W` with `S_0ᵀ` and are proved identical to `discreteLowRankState` in `chunkTensorInvDeltaRule_eq_discreteLowRankState` and `chunkSigDeltaRuleOptim_eq_discreteLowRankState`.

### 2. Section 3.3, Equation (507) (`main.tex` line 507): Missing Transpose on Trailing Factor `B` and Implicit Invertibility of `Bᵀ A`

- **Source location (`arXiv:2504.00492v1`)**: `main.tex`, Section 3.3, line 507.
- **Note**: For $\mathbf{A}, \mathbf{B} \in \mathbb{R}^{d \times R}$, equation (507) writes
  $$\exp(\mathbf{A}\mathbf{B}^\top) = Id + \mathbf{A}(\mathbf{B}^\top\mathbf{A})^{-1}(\exp(\mathbf{B}^\top\mathbf{A}) - Id)\mathbf{B},$$
  omitting the transpose on the trailing $d \times R$ factor $\mathbf{B}$ (whereas the preceding line 506 has $\mathbf{B}^\top$ on the right) and implicitly assuming that $\mathbf{B}^\top\mathbf{A} \in \mathbb{R}^{R \times R}$ is invertible. When $R \ne d$, multiplication on the right by $\mathbf{B}$ rather than $\mathbf{B}^\top$ is not dimensionally conformable to produce a $d \times d$ matrix; even when $d = R = 2$ and $\mathbf{B}^\top\mathbf{A}$ is invertible, the untransposed trailing factor fails whenever $\mathbf{B}^\top \ne \mathbf{B}$. Moreover, when $\mathbf{B}^\top\mathbf{A} = 0$, $(\mathbf{B}^\top\mathbf{A})^{-1}$ is singular.
- **Lean counterexample**: `Papers.arxiv_2504_00492.counterexample_eq507_untransposed_and_singular` in `Papers/arxiv_2504_00492/ProductOfExponentials.lean` constructs both a `d = 2, R = 2` invertible witness with $\mathbf{B}^\top \ne \mathbf{B}$ and a `d = 2, R = 1` orthogonal witness with $\mathbf{B}^\top\mathbf{A} = 0$.
- **Amended formalization**: `exp_mul_transpose_eq_tsum` proves the unconditional power-series factorization (line 506) without requiring invertibility, and `exp_mul_transpose_eq_inv` proves $\exp(\mathbf{A}\mathbf{B}^\top) = I + \mathbf{A}(\mathbf{B}^\top\mathbf{A})^{-1}(\exp(\mathbf{B}^\top\mathbf{A}) - I)\mathbf{B}^\top$ under `IsUnit (Bᵀ * A)`.

### 3. Section 3.3, Equations (511)–(512) (`main.tex` lines 511–512): `- 1` Placed Inside the Exponent

- **Source location (`arXiv:2504.00492v1`)**: `main.tex`, Section 3.3, lines 511–512.
- **Note**: For rank-one matrices $\mathbf{a}\mathbf{b}^\top \in \mathbb{R}^{d \times d}$, lines 511–512 write
  $$\exp(\mathbf{a}\mathbf{b}^\top) = Id + \left(\frac{e^{\langle\mathbf{b},\mathbf{a}\rangle - 1}}{\langle\mathbf{b},\mathbf{a}\rangle}\right)\mathbf{a}\mathbf{b}^\top = Id + \left(\frac{e^{\mathrm{tr}(\mathbf{a}\mathbf{b}^\top) - 1}}{\mathrm{tr}(\mathbf{a}\mathbf{b}^\top)}\right)\mathbf{a}\mathbf{b}^\top,$$
  placing $-1$ inside the exponent ($e^{\langle\mathbf{b},\mathbf{a}\rangle - 1}$) rather than subtracting $1$ from the exponential ($e^{\langle\mathbf{b},\mathbf{a}\rangle} - 1$), and assuming $\langle\mathbf{b},\mathbf{a}\rangle = \mathrm{tr}(\mathbf{a}\mathbf{b}^\top) \ne 0$.
- **Lean counterexample**: `Papers.arxiv_2504_00492.counterexample_eq511_exponent_minus_one` in `Papers/arxiv_2504_00492/ProductOfExponentials.lean` evaluates both expressions on $d = 2$, $\mathbf{a} = \mathbf{b} = (1, 0)^\top$, where the source expression yields entry $(0, 0)$ equal to $2$ while $\exp(\mathbf{a}\mathbf{b}^\top)$ has entry $(0, 0)$ equal to $e > 2$.
- **Amended formalization**: `exp_vecMulVec_eq_of_ne_zero` and `exp_vecMulVec_eq_of_trace_ne_zero` prove $\exp(\mathbf{a}\mathbf{b}^\top) = I + \frac{e^{\mathrm{tr}(\mathbf{a}\mathbf{b}^\top)} - 1}{\mathrm{tr}(\mathbf{a}\mathbf{b}^\top)}\mathbf{a}\mathbf{b}^\top$ whenever $\mathrm{tr}(\mathbf{a}\mathbf{b}^\top) \ne 0$, and `exp_vecMulVec_eq_of_eq_zero` proves $\exp(\mathbf{a}\mathbf{b}^\top) = I + \mathbf{a}\mathbf{b}^\top$ when $\langle\mathbf{b},\mathbf{a}\rangle = 0$.

### 4. Section 3.3, Equation (518) (`main.tex` lines 517–519): Level $\omega_{t_i}$ Instead of Increment $\Delta\omega_{t_i}$, Sign `-` Instead of `+`, and `- 1` Inside the Exponent

- **Source location (`arXiv:2504.00492v1`)**: `main.tex`, Section 3.3, lines 517–519.
- **Note**: Equation (518) writes
  $$\mathbb{P}_{t_k,t_m} = \prod_{i=k}^{m-1}\left(Id - \left(\frac{e^{\mathrm{tr}(\boldsymbol{\omega}_{t_i}) - 1}}{\mathrm{tr}(\boldsymbol{\omega}_{t_i})}\right)\boldsymbol{\omega}_{t_i}\right),$$
  which differs from the product of rank-one exponentials $\prod_{i=k}^{m-1} \exp(\Delta\boldsymbol{\omega}_{t_i})$ (equation 492) in three ways: it evaluates at the path level $\boldsymbol{\omega}_{t_i}$ instead of the increment $\Delta\boldsymbol{\omega}_{t_i} = \boldsymbol{\omega}_{t_{i+1}} - \boldsymbol{\omega}_{t_i}$, uses a minus sign instead of a plus sign, and places $-1$ inside the exponent.
- **Lean counterexample**: `Papers.arxiv_2504_00492.counterexample_eq518_level_and_sign` in `Papers/arxiv_2504_00492/ProductOfExponentials.lean` verifies on $d = 2$, $k = 0, m = 1$, and $\boldsymbol{\omega}_{t_0} = \Delta\boldsymbol{\omega}_{t_0} = e_1 e_1^\top$ that the source formula gives $(0, 0)$ entry $0$ whereas $\exp(\Delta\boldsymbol{\omega}_{t_0})$ has $(0, 0)$ entry $e$.
- **Amended formalization**: `ordered_prod_exp_rankOne` in `Papers/arxiv_2504_00492/ProductOfExponentials.lean` proves
  $$\prod_{i=k}^{m-1} \exp(\Delta\boldsymbol{\omega}_{t_i}) = \prod_{i=k}^{m-1} \left(I + \frac{e^{\mathrm{tr}(\Delta\boldsymbol{\omega}_{t_i})} - 1}{\mathrm{tr}(\Delta\boldsymbol{\omega}_{t_i})} \Delta\boldsymbol{\omega}_{t_i}\right)$$
  for rank-one increments $\Delta\boldsymbol{\omega}_{t_i}$ with non-zero trace.

## Source & Attribution

- **Title**: *ParallelFlow: Parallelizing Linear Transformers via Flow Discretization*
- **Author(s)**: Nicola Muca Cirone, Cristopher Salvi
- **Copyright**: Copyright © 2025 Nicola Muca Cirone, Cristopher Salvi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.00492 (`arXiv:2504.00492v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers the theoretical results, algorithmic equivalences, and complexity bounds of `arXiv:2504.00492v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Associative Linear RNNs & DeltaNet)**: Matrix-valued associative linear RNN recurrences $S_{t+1} = S_t \diamond A_t + v_t k_t^\top$, memory readout $o_t = S_t q_t$, equivalence between sequential linear attention and the causal-masked parallel matrix form $O = ((Q K^\top) \odot M) V$, and the rank-one DeltaNet specialization $S_t = S_{t-1} - \beta_t S_{t-1} k_t k_t^\top + \beta_t v_t k_t^\top$.
- **Section 2 & Appendix A.1 (Linear Matrix CDEs)**: Continuous-time controlled differential equations $d\mathbf{S}_t = \mathbf{S}_t \cdot d\omega_t + d\xi_t$, Dyson propagator $\mathbb{P}_{s,t}$, Wronskian series $\mathbb{W}_{s,t}(A) = A \cdot \mathbb{P}_{s,t}$, variation-of-constants representation $\mathbf{S}_t = \mathbf{S}_s \mathbb{P}_{s,t} + \int_s^t \xi'_r \mathbb{P}_{r,t}\,dr$ (Proposition 2.1), and uniqueness.
- **Section 3 (Chunk-Compute-Scan Monoid)**: Associative composition $(P_1, b_1) \star (P_2, b_2) = (P_1 P_2, b_1 P_2 + b_2)$ of subinterval affine flow operators and partition-level fold/prefix-scan identities on $[0, 1]$.
- **Section 3.1, Appendix A.2 & Figure 1 (Low-Rank Delta Rule & Tensor Inversion)**: Continuous-time low-rank flow decomposition into decoupled Volterra integral equations for $\mathbf{W}_{s,t}$ and $\mathbf{U}_{s,t}$ with uniqueness (Proposition 3.2), Euler discretization, tensorized intra-chunk equations (Theorem 3.3), block-triangular tensor inversion (Proposition 3.4), and equivalence of the unit-diagonal forward-substitution algorithm `chunk_tensorInv_deltaRule` (Figure 1) with the discrete low-rank recurrence.
- **Section 3.2, Appendix A.3 & Figure 2 (Signature-Inspired Antidiagonal Solver)**: Two-dimensional Goursat recurrence, partial-sum representation and diagonal correspondence with $\mathbf{W}_{t_k}$ and $\mathbf{U}_{t_k}$ (Theorem 3.5), intra-antidiagonal dependency independence, and equivalence of the rolling-antidiagonal algorithm `chunk_sigDeltaRule_optim` (Figure 2) with `discreteLowRankState` and `chunkTensorInvDeltaRule`.
- **Section 3.3 (Product of Exponentials)**: Piecewise-constant propagator as an ordered product of matrix exponentials $\prod_{i=k}^{m-1} \exp(\Delta\omega_i)$, first-order Euler remainder bound, low-rank matrix exponential formulas $\exp(A B^\top)$ for $A, B \in \mathbb{R}^{d \times R}$, and exact rank-one matrix exponential formulas in terms of $\mathrm{tr}(a b^\top)$.
- **Section 1.2 & Table 1 (Complexity Bounds)**: Formal operation-count and memory-footprint bounds comparing parallel vs. recurrent linear attention and `tensorInv` vs. `sigDelta` across sequential and parallel regimes. (Empirical GPU kernel timing measurements in Section 4 are outside the scope of formal mathematical proof.)

## Module Map

| Source section / statement | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1.1–1.3, Section 3.1 Remark (`deltaNetStep`) | `Papers/arxiv_2504_00492/LinearAttention.lean` | `associativeLinearRnnState`, `parallelLinearAttention_row_eq_readout`, `deltaNetStep_eq_lowRankStep`, `deltaNetState_eq_lowRankState` |
| Section 2.1 (`prop:flow_body`), Appendix A.1, Section 3 (Chunk-Compute-Scan) | `Papers/arxiv_2504_00492/FlowCDE.lean` | `cdePropagator`, `wronskianSeries_eq_mul_cdePropagator`, `cdeFlowSolution`, `hasDerivAt_cdeFlowSolution`, `eqOn_cdeFlowSolution_of_hasDerivAt_Icc`, `ChunkFlowOp`, `chunkFlowPropagator_fold_partition` |
| Section 3.1 (`prop:continuous_AB_flow`), Appendix A.2 | `Papers/arxiv_2504_00492/LowRankFlow.lean` | `lowRankW`, `lowRankU`, `lowRankW_eq_volterra`, `lowRankU_eq_volterra`, `eqOn_lowRankW_of_volterra`, `eqOn_lowRankU_of_volterra`, `continuous_AB_flow`, `continuous_AB_flow_of_volterra` |
| Section 3.1 (`theo:high_rank_delta`, `prop:triangular_inverse`), Appendix A.2, Figure 1 (`algorithm_code.tex`) | `Papers/arxiv_2504_00492/TensorInversion.lean` | `discreteLowRankState_eq_flow_sum`, `triangTensorInv_mul_eq_one`, `mul_triangTensorInv_eq_one`, `highRankDeltaState_eq_tensor_form`, `toChunkTensor_discreteW_eq_inv_mul`, `chunkTensorInvDeltaRule_eq_discreteLowRankState` |
| Section 3.2 (`theo:sig_delta`), Appendix A.3, Figure 2 (`sig_Delta_code_optimal.tex`) | `Papers/arxiv_2504_00492/SignatureDelta.lean` | `sigDeltaGrid`, `sigDeltaGrid_eq_partial_sum`, `sigDeltaGrid_diag_eq_discreteW`, `antidiagSlice_eq_of_prev`, `chunkSigDeltaRuleOptim_eq_discreteLowRankState`, `chunkSigDeltaRuleOptim_eq_chunkTensorInvDeltaRule` |
| Section 3.3 (Product of exponentials, eqs. 492–519) | `Papers/arxiv_2504_00492/ProductOfExponentials.lean` | `cdePropagator_const`, `orderedPropagator_eq_prod_exp`, `norm_exp_sub_one_sub_le`, `exp_mul_transpose_eq_tsum`, `exp_mul_transpose_eq_inv`, `exp_vecMulVec_eq_of_trace_ne_zero`, `ordered_prod_exp_rankOne` |
| Section 1.2, Table 1 (`tab:comparison`), end-to-end unification | `Papers/arxiv_2504_00492/Complexity.lean` | `recurrentFormFlops_le_parallelFormFlops`, `sigDeltaSeqOps_lt_tensorInvSeqOps`, `sigDeltaParSteps_lt_tensorInvParSteps`, `parallelFlow_end_to_end_equivalence`, `joint_nondegenerate_witness` |
| Root entry module | `Papers/arxiv_2504_00492.lean` | Re-exports all seven modules above |

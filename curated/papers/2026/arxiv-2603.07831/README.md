# Transferable Optimization Network for Cross-Domain Image Reconstruction (`arXiv:2603.07831v1`)

Lean 4 formalization of the variational formulation, Huber-smoothed group $(2,1)$-norm regularization, Clarke subdifferential characterization, Modified Efficient Learnable Descent Algorithm (ELDA), U-LDA unrolling correspondence, convergence analysis, and iteration complexity bounds from:

> Yunmei Chen, Chi Ding, and Xiaojing Ye, *Transferable Optimization Network for Cross-Domain Image Reconstruction*, `arXiv:2603.07831v1` (2026), https://arxiv.org/abs/2603.07831.

## Source & Attribution

- **Title**: *Transferable Optimization Network for Cross-Domain Image Reconstruction*
- **Author(s)**: Yunmei Chen, Chi Ding, Xiaojing Ye
- **Copyright**: Copyright © 2026 Yunmei Chen, Chi Ding, Xiaojing Ye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.07831 (`arXiv:2603.07831v1`); arXiv cs.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Overview

This formalization covers all mathematical definitions, standing assumptions, lemmas, and theorems in Sections 3 and 4 of `arXiv:2603.07831v1` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (finite-dimensional and general real/complex Hilbert spaces, `PiLp 2`, `EuclideanSpace ℂ (ZMod N)`, `TauCeti.HasLipschitzGrad`, `VariationalAnalysis.clarkeGradSubdiff`, and `VariationalAnalysis.IsCoercive`):

- **Bi-level and variational formulations (Section 3, Eqs. `(3.1)`–`(3.3)`, Section 4, Eqs. `(4.1)`–`(4.2)`)**: quadratic data fidelity $f(\mathbf{x}; \mathbf{y}) = \frac{1}{2}\|A\mathbf{x} - \mathbf{y}\|^2$, group $(2,1)$-norm regularizer $r(\mathbf{x}) = \sum_{k=1}^{d_1} \|\mathbf{q}_k(\mathbf{x})\|$, lower-level objective $\phi = f + r$, upper-level reconstruction + similarity loss, and Step 1 / Step 2 bi-level feasibility and optimality predicates.
- **Huber smoothing and Clarke subdifferential (Section 4.1–4.2, Eqs. `(4.3)`–`(4.6)`, `(4.12)`, `(4.33)`–`(4.34)`, Definitions `4.1`–`4.2`, Assumption `4.3`, Lemma `4.4`)**: $C^1$-smooth vector Huber regularizer $r_\varepsilon$, active sets $K_0^\varepsilon(\mathbf{x})$ and $K_1^\varepsilon(\mathbf{x})$, sandwich inequalities $r_\varepsilon(\mathbf{x}) \le r(\mathbf{x}) \le r_\varepsilon(\mathbf{x}) + \frac{d_1 \varepsilon}{2}$, $\varepsilon$-monotonicity of $\phi_\varepsilon(\mathbf{x}) + \frac{d_1 \varepsilon}{2}$, exact Clarke generalized gradient characterizations $\partial r(\mathbf{x})$ and $\partial \phi(\mathbf{x})$, and Lipschitz gradient bounds for $\nabla r_\varepsilon$ and $\nabla \phi_\varepsilon$ under both stacked and row-wise Jacobian regularity `(A2)`.
- **Modified ELDA and fixed-$\varepsilon$ analysis (Section 4.1–4.2, Eqs. `(4.7)`–`(4.11)`, Algorithm `1`, Figure `1`, Lemma `4.5`, Eqs. `(4.13)`–`(4.14)`, `(4.23)`–`(4.26)`)**: variational equivalences for the $\mathbf{u}$- and $\mathbf{v}$-subproblems, finite termination and step-size lower bounds for backtracking line search, fixed-$\varepsilon$ gradient convergence $\|\nabla \phi_{\varepsilon_0}(\mathbf{x}_t)\| \to 0$, and $O(\eta^{-2})$ fixed-$\varepsilon$ iteration complexity.
- **Adaptive $\varepsilon$-reduction convergence and complexity (Section 4.2–4.3, Theorem `4.6(1)`–`(3)`, Eqs. `(4.27)`–`(4.28)`, `(4.30)`)**: existence and Clarke stationarity of accumulation points of the reduction-time subsequence $\{\mathbf{x}_{t_l + 1}\}$ when $\varepsilon_{\mathrm{tol}} = 0$, geometric segment-length bounds $t_{l+1} - t_l \le C_1 \gamma^{-3l-2} + C_2 \gamma^{-2l-2}$, total $O(\varepsilon_{\mathrm{tol}}^{-3})$ iteration complexity, $T$-phase U-LDA unrolling equivalence, complex MRI Fourier-mask instantiations, and joint non-vacuity witnesses.
- **Empirical experiments (Section 5, Tables `1`–`5`, Figures `2`–`6`)**: PyTorch/ADAM numerical benchmarks and ablation studies on fastMRI, Stanford2D, ImageNet, and CIFAR-10 report experimental measurements rather than mathematical theorems and are not formalized.
- **Formalization notes**: Three minor Case-1 discrepancies between stated assumptions/formulas and literal proofs in `arXiv:2603.07831v1` are documented in [Formalization Notes](#formalization-notes), with explicit Lean counterexamples, sharp repairs, and verbatim theorems under the exact side conditions where they hold.

## Module Map

| Module | Source Reference | Key Declarations |
| --- | --- | --- |
| [`Papers/arxiv_2603_07831.lean`](Papers/arxiv_2603_07831/) | Root export | Re-exports all seven formalization modules |
| [`Defs.lean`](Papers/arxiv_2603_07831/Defs.lean) | Eqs. `(3.1)`–`(3.3)`, `(4.1)`–`(4.6)`, Defs. `4.1`–`4.2`, Assump. `4.3`, Sec. `4.3` | `dataFidelity`, `groupL21Norm`, `lowerObj`, `bilevelUpperLoss`, `IsBilevelStep1Optimal`, `IsBilevelStep2Optimal`, `unrolledNetwork`, `vectorHuber`, `smoothedReg`, `smoothedObj`, `IsClarkeStationary`, `HasRowwiseLipschitzJac`, `HasStackedLipschitzJac` |
| [`Smoothing.lean`](Papers/arxiv_2603_07831/Smoothing.lean) | Eqs. `(4.12)`, `(4.33)`–`(4.34)`, Lemma `4.4` | `vectorHuberGrad`, `gradSmoothedReg`, `hasLipschitzGrad_smoothedReg_stacked`, `hasLipschitzGrad_smoothedReg_row`, `not_lipschitz_gradSmoothedReg_sqrt_of_row`, `clarkeGradSubdiff_groupL21_eq`, `clarkeGradSubdiff_lowerObj_eq` |
| [`Algorithm.lean`](Papers/arxiv_2603_07831/Algorithm.lean) | Eqs. `(4.7)`–`(4.11)`, Alg. `1`, Fig. `1`, Lemma `4.5`, Eqs. `(4.13)`–`(4.14)` | `eldaUpdateZ`, `eldaUpdateU`, `isMinOn_uSubproblemObj_iff`, `isMinOn_vSubproblemObj_iff`, `vLineSearchCount`, `eldaStep`, `eldaSeq`, `lemma2_lineSearch_bound`, `lemma2_lineSearch_bound_of_ge`, `not_le_lmaxFormula_of_small_step`, `lemma2_grad_tendsto_zero`, `lemma2_min_iter_bound`, `lemma2_min_iter_bound_of_ge`, `not_lemma2_min_iter_bound_of_small_step` |
| [`ReductionCoupling.lean`](Papers/arxiv_2603_07831/ReductionCoupling.lean) | Sec. `4.2`, Eq. `(4.30)` | `continuous_lowerObj_of_hasRowwiseLipschitzJac`, `lemma2_fixedEps_stacked`, `lemma2_fixedEps_row`, `smoothedObj_add_half_antitone`, `reductionTime`, `segmentLength`, `eldaSeq_segment_coupling`, `segment_first_reduction_gen` |
| [`Convergence.lean`](Papers/arxiv_2603_07831/Convergence.lean) | Theorem `4.6(1)`–`(2)`, Eq. `(4.27)` | `thm1_exists_accumulation_point`, `thm1_subseq_clarke_stationary`, `thm1_clarke_accumulation`, `thm1Const1`, `thm1Const1Stacked`, `thm1Const2`, `thm1_segment_bound`, `thm1_segment_bound_stacked`, `thm1_segment_bound_of_isCoercive` |
| [`Complexity.lean`](Papers/arxiv_2603_07831/Complexity.lean) | Theorem `4.6(3)`, Eq. `(4.28)` | `postUpdateStopReductionCount`, `thm1_total_iterations_postUpdate`, `thm1_total_iterations_postUpdate_of_isCoercive`, `thm1_total_iterations_preUpdate`, `not_gamma_pow_le_of_preUpdate_term` |
| [`Witnesses.lean`](Papers/arxiv_2603_07831/Witnesses.lean) | Eq. `(3.1)`, Sec. `4.3`, Joint `(A1)`–`(A3)` | `hasLipschitzGrad_dataFidelity`, `dftCLE`, `maskProj`, `mriForwardOp`, `hasLipschitzGrad_mriDataFidelity`, `isCoercive_dataFidelity_dft`, `unrolledNetwork_eldaStep_eq_eldaSeq`, `witness_joint_nonvacuity`, `bilevel_steps_nonvacuity` |

## Formalization Notes

All discrepancies listed below are minor Case-1 technical issues in `paper.tex` (`arXiv:2603.07831v1`). Each discrepancy is accompanied in Lean 4 by an explicit counterexample showing why the literal statement fails as written, a sharp repair holding without extra assumptions, and a verbatim theorem recovering the paper's exact formula under the natural side condition.

### 1. Assumption `4.3 (A2)` vs. Lemma `4.4` Lipschitz Gradient Constant

- **Location**: `paper.tex:601` (Assumption `4.3 (A2)`) and `paper.tex:609–612` (Lemma `4.4`).
- **Source statement**: Assumption `4.3 (A2)` assumes row-wise Jacobian bounds for each $k \in [d_1]$: $\nabla \mathbf{q}_k$ is $L_{\mathbf{q}}$-Lipschitz continuous and $\|\nabla \mathbf{q}_k(\mathbf{x})\| \le M$ for all $\mathbf{x}$ and $k$. Lemma `4.4` then states that $\nabla r_\varepsilon$ is $(\sqrt{d_1} L_{\mathbf{q}} + M^2 / \varepsilon)$-Lipschitz continuous.
- **Discrepancy**: Under literal row-wise bounds (`HasRowwiseLipschitzJac`), each row contributes $L_{\mathbf{q}} + M^2 / \varepsilon$ to the Lipschitz constant of $\nabla r_\varepsilon(\mathbf{x}) = \sum_{k=1}^{d_1} D\mathbf{q}_k(\mathbf{x})^* \nabla \mathrm{huber}_\varepsilon(\mathbf{q}_k(\mathbf{x}))$, yielding $d_1 L_{\mathbf{q}} + d_1 M^2 / \varepsilon$ rather than $\sqrt{d_1} L_{\mathbf{q}} + M^2 / \varepsilon$. For example, on $H = \mathbb{R}$ with $d_1 = 2$ and $\mathbf{q}(x) = (x, x)$, each row satisfies $L_{\mathbf{q}} = 1/2$ (in fact $0$) and $M = 1$, yet at $\varepsilon = 1$ we have $\nabla r_1(1) - \nabla r_1(0) = 2 > \sqrt{2}(1/2) + 1$.
- **Lean formalization**:
  - Counterexample under row-wise `(A2)`: `Papers.arxiv_2603_07831.not_lipschitz_gradSmoothedReg_sqrt_of_row` ([`Smoothing.lean`](Papers/arxiv_2603_07831/Smoothing.lean)).
  - Sharp repair under row-wise `(A2)`: `Papers.arxiv_2603_07831.hasLipschitzGrad_smoothedReg_row` and `hasLipschitzGrad_smoothedObj_row` with constant $d_1 L_{\mathbf{q}} + d_1 M^2 / \varepsilon$.
  - Verbatim Lemma `4.4` constant under stacked/Frobenius `(A2)` (`HasStackedLipschitzJac`): `Papers.arxiv_2603_07831.hasLipschitzGrad_smoothedReg_stacked` and `hasLipschitzGrad_smoothedObj_stacked` with exact constant $\sqrt{d_1} L_{\mathbf{q}} + M^2 / \varepsilon$.

### 2. Lemma `4.5(1)` Line-Search Bound and Lemma `4.5(3)` Complexity Constant for Small $\bar{\alpha}$

- **Location**: `paper.tex:622–634` (Lemma `4.5(1)`, Eq. `(4.13)`, and Lemma `4.5(3)`, Eq. `(4.14)`) and `paper.tex:680–713` (including Eq. `(4.25)`).
- **Source statement**: Lemma `4.5(1)` claims that for any $\bar{\alpha} > 0$, the number of backtracking line searches $\ell_t \in \mathbb{N}$ satisfies
  $$\ell_t \le \ell_{\max} := \left\lfloor \frac{\log[\bar{\alpha}(L_\varepsilon / 2 + \eta_3 / \varepsilon)]}{\log(1/\rho)} \right\rfloor + 1,$$
  and Lemma `4.5(3)` claims the gradient-to-descent factor
  $$C_\varepsilon = \max\left\{\frac{\varepsilon(L_\varepsilon / 2 + \eta_3 / \varepsilon)^2}{\eta_3 \rho^2},\, \frac{2}{\eta_1^2 \eta_2}\right\}.$$
- **Discrepancy**: When $\bar{\alpha}(L_\varepsilon / 2 + \eta_3 / \varepsilon) < \rho$ (for instance $\bar{\alpha} = 1/10$, $L_\varepsilon = \eta_3 = \varepsilon = 1$, $\rho = 1/2$), we have $\ell_{\max} \le -1 < 0 \le \ell_t$. Moreover, when $\bar{\alpha} < \rho / (L_{\varepsilon_0}/2 + \eta_3/\varepsilon_0)$ (for instance $\bar{\alpha} = 1/1000$, $\eta_1 = \eta_2 = 2$, $\eta_3 = \varepsilon_0 = L_{\varepsilon_0} = 1$, $\rho = 1/2$, $\eta = 1/2$, $x_0 = 1$ on $f(x) = x^2/2$, $q = 0$), the line search terminates at $\ell_t = 0$ with step size $\bar{\alpha}$, giving gradient-to-descent factor $\varepsilon_0 / (\eta_3 \bar{\alpha}^2) = 10^6 > C_\varepsilon = 9$, and at least $37$ iterations are needed (specifically $\tau = 692$, i.e., $693$ iterations, since $(999/1000)^{692} > 1/2 > (999/1000)^{693}$) whereas the literal bound evaluates to $36$.
- **Lean formalization**:
  - Counterexamples: `Papers.arxiv_2603_07831.not_le_lmaxFormula_of_small_step` (Eq. `(4.13)`) and `Papers.arxiv_2603_07831.not_lemma2_min_iter_bound_of_small_step` (Eq. `(4.14)`) in [`Algorithm.lean`](Papers/arxiv_2603_07831/Algorithm.lean).
  - Sharp repairs for all $\bar{\alpha} > 0$: `lemma2_lineSearch_bound` ($\ell_t \le \max(0, \ell_{\max})$), `lemma2_stepsize_lower_bound` ($\min(\bar{\alpha}, \rho/(L_\varepsilon/2 + \eta_3/\varepsilon)) \le \bar{\alpha}\rho^{\ell_t}$), and `lemma2_min_iter_bound` using `repairedConst` $= \max\{\varepsilon/(\eta_3 \bar{\alpha}^2),\, \varepsilon(L_\varepsilon/2 + \eta_3/\varepsilon)^2 / (\eta_3 \rho^2),\, 2/(\eta_1^2 \eta_2)\}$.
  - Verbatim Lemma `4.5(1)` and Lemma `4.5(3)` bounds under $\rho / (L_\varepsilon/2 + \eta_3/\varepsilon) \le \bar{\alpha}$: `lemma2_lineSearch_bound_of_ge` and `lemma2_min_iter_bound_of_ge`.

### 3. Algorithm 1 Line 18 Pre-Update Termination Check vs. Theorem `4.6(3)` Reduction Count

- **Location**: `paper.tex:498–500` (Algorithm `1`, Line `18`) and `paper.tex:752–755`, `919–923` (Theorem `4.6(3)`, Eq. `(4.28)`).
- **Source statement**: After updating $\varepsilon_{t+1} = \gamma \varepsilon_t$ when $\|\nabla \phi_{\varepsilon_t}(\mathbf{x}_{t+1})\| < \sigma \gamma \varepsilon_t$ (Lines 15–17), Line 18 tests `if σ ε_t < ε_tol then Terminate` (using the pre-update value $\varepsilon_t$ rather than $\varepsilon_{t+1}$). Theorem `4.6(3)` states that upon termination after $\hat{\ell}$ reductions, $\hat{\ell}$ satisfies $\gamma^{-(\hat{\ell}-1)} \le \sigma \varepsilon_0 \varepsilon_{\mathrm{tol}}^{-1}$.
- **Discrepancy**: At the $\hat{\ell}$-th reduction step $t = t_{\hat{\ell}-1}$, $\varepsilon_{t+1} = \varepsilon_0 \gamma^{\hat{\ell}}$ first drops below $\varepsilon_{\mathrm{tol}} / \sigma$, while $\sigma \varepsilon_t = \sigma \varepsilon_0 \gamma^{\hat{\ell}-1} \ge \varepsilon_{\mathrm{tol}}$. Thus the pre-update check $\sigma \varepsilon_t < \varepsilon_{\mathrm{tol}}$ does not trigger at iteration $t$; execution continues to iteration $t + 1$, where another $\varepsilon$-reduction can occur before Line 18 checks $\sigma \varepsilon_{t+1} < \varepsilon_{\mathrm{tol}}$, yielding $\ell_{\mathrm{pre}} = \hat{\ell} + 1$ reductions and violating $\gamma^{-(\ell_{\mathrm{pre}}-1)} \le \sigma \varepsilon_0 \varepsilon_{\mathrm{tol}}^{-1}$ by a factor of $\gamma^{-1}$.
- **Lean formalization**:
  - Counterexample under the literal Line 18 pre-update check: `Papers.arxiv_2603_07831.not_gamma_pow_le_of_preUpdate_term` ([`Complexity.lean`](Papers/arxiv_2603_07831/Complexity.lean)).
  - Verbatim Theorem `4.6(3)` under the post-update termination check $\sigma \varepsilon_{t+1} < \varepsilon_{\mathrm{tol}}$ (for $0 < \varepsilon_{\mathrm{tol}} \le \sigma \varepsilon_0$): `thm1_total_iterations_postUpdate` and `thm1_total_iterations_postUpdate_of_isCoercive`.
  - Sharp bound under the literal Line 18 pre-update check $\sigma \varepsilon_t < \varepsilon_{\mathrm{tol}}$: `thm1_total_iterations_preUpdate`, establishing termination at $t_{\mathrm{pre}} = t_{\mathrm{stop}} + 1$ with $\ell_{\mathrm{pre}} \in \{\hat{\ell}, \hat{\ell} + 1\}$ reductions, shifted exponent bound $\gamma^{-(\ell_{\mathrm{pre}}-2)} \le \sigma \varepsilon_0 \varepsilon_{\mathrm{tol}}^{-1}$, and total iteration bound increased by $1$.

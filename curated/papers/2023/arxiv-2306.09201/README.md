# Tensor BM-Decomposition for Compression and Analysis of Video Data

Lean 4 formalization of *Tensor BM-Decomposition for Compression and Analysis of Video Data*
(`arXiv:2306.09201v1`) by Fan Tian, Misha E. Kilmer, Eric Miller, and Abani Patra.

## Formalization Notes

The notes below record four mathematical hypothesis clarifications identified while formalizing
Fan Tian, Misha E. Kilmer, Eric Miller, and Abani Patra, *Tensor BM-Decomposition for Compression
and Analysis of Video Data*, `arXiv:2306.09201v1` (`https://arxiv.org/abs/2306.09201`, submitted
June 15, 2023).

---

### 1. Strict Positivity of Tikhonov Regularization Weights in Supplement Section 1.1 (Appendix A.1)

- **Source location**: `arXiv:2306.09201v1`, Supplementary Material Section 1.1 / Appendix
  A.1 (`rals_convergence.tex`, lines 8 and 33–55, included via `\input{rals_convergence}` at
  `Supplement.tex` line 68 and `\input{Supplement}` at `bmp_paper.tex` line 832; see also
  `bmp_paper.tex` Section 7, lines 489–498, and Section 8, line 538).
- **Statement in the preprint**: For the regularized BMD objective
  $$\Psi(\mathcal{A}, \mathcal{B}, \mathcal{C}) = \|\mathcal{T} - \mathrm{bmp}(\mathcal{A}, \mathcal{B}, \mathcal{C})\|_F^2 + \frac{1}{2}\bigl(\|\mathbf{L}_a(\mathcal{A})\|_F^2 + \|\mathbf{L}_b(\mathcal{B})\|_F^2 + \|\mathbf{L}_c(\mathcal{C})\|_F^2\bigr)$$
  with $\mathbf{L}_a = \bigoplus_{k,i} \mathrm{diag}(\lambda_1, \dots, \lambda_\ell)$,
  $\mathbf{L}_b = \bigoplus_{i,j} \beta \mathbf{I}_\ell$, and
  $\mathbf{L}_c = \bigoplus_{j,k} \gamma \mathbf{I}_\ell$, the unlabelled theorem in
  `rals_convergence.tex` (lines 33–39) asserts that the $\mathbf{a}$-subproblem objective
  $f(\mathbf{a}, \mathbf{b}^k, \mathbf{c}^k) + \frac{1}{2}\|\mathbf{L}_a \mathbf{a}\|_F^2$ is
  $\mu$-strongly convex ($\mu > 0$). In the proof (`rals_convergence.tex`, lines 48–49), the text
  writes that the Hessian $\mathbf{L}_a^\top \mathbf{L}_a$ of the regularization term *"is
  positive-semidefinite, since $\mathbf{L}_a$ is a direct sum of $mn$ diagonal matrices with
  non-negative entries. So there exists a constant $\mu > 0$ such that
  $\frac{\partial^2}{\partial \mathbf{a}^2}\{\frac{1}{2}\|\mathbf{L}_a \mathbf{a}\|_F^2\} \succcurlyeq \mu \mathbf{I}$"*,
  and analogously for $\mathbf{b}$ and $\mathbf{c}$ (line 54). Downstream results — the single-block
  decrease lemma (lines 56–62), Theorem `\label{thm:decrease}` (sufficient decrease and
  square-summable step differences, lines 76–85), the iterate-boundedness remark (lines 99–101),
  Theorem `\label{thm:re_cond}` (relative error bound, lines 103–108), and the global critical-point
  convergence theorem (lines 140–142) — rely on this $\mu > 0$ lower bound.
- **Note**: A diagonal matrix $\mathbf{L}_a$ with merely non-negative diagonal
  entries ($\lambda_t \ge 0$) has a positive-semidefinite square $\mathbf{L}_a^\top \mathbf{L}_a$,
  not necessarily a positive-definite one. Specifically, if $\lambda_1 = 0$ and $\lambda_2 = 1$
  (which satisfies $\lambda_t \ge 0$ for all $t$ as well as Section 7's ordering condition
  $\lambda_1 < \lambda_2$), then $\mathbf{L}_a^\top \mathbf{L}_a$ vanishes on every coordinate
  corresponding to slice $t = 1$. Whenever the fixed factors $(\mathcal{B}^k, \mathcal{C}^k)$ also
  vanish on slice $t = 1$, the subproblem objective is constant along that coordinate subspace, so
  no $\mu > 0$ strong-convexity constant exists and admissible block-minimizing ALS iterates can
  drift to infinity with constant nonzero step size. (Likewise, $\beta > 0$ and $\gamma > 0$ — or
  $\beta \neq 0$ and $\gamma \neq 0$ — are required for
  $\mathbf{L}_b^\top \mathbf{L}_b = \beta^2 \mathbf{I} \succcurlyeq \mu \mathbf{I}$ and
  $\mathbf{L}_c^\top \mathbf{L}_c = \gamma^2 \mathbf{I} \succcurlyeq \mu \mathbf{I}$ with
  $\mu > 0$.)
- **Lean counterexamples**: Verified on concrete $2 \times 2 \times 2$ real tensors with target
  BM-rank $\ell = 2$, nonzero data tensor $\mathcal{T} = \mathrm{ones}(2, 2, 2) \neq 0$,
  $\lambda = (0, 1)$ ($\lambda_t \ge 0$ and $\lambda_1 < \lambda_2$), and $\beta = \gamma = 1 > 0$
  in `Papers/arxiv_2306_09201/RegularizedSubproblems.lean`:
  - `Papers.arxiv_2306_09201.not_exists_isMuStronglyConvex_regSubproblemA_zero_weight`: proves
    that no $\mu \in \mathbb{R}$ satisfies `IsMuStronglyConvex μ (regSubproblemA T lam β γ B₀ C₀)`
    ($\mu > 0$).
  - `Papers.arxiv_2306_09201.exists_diverging_isRegAlsSeq_zero_weight`: exhibits an explicit
    block-minimizing regularized ALS sequence `IsRegAlsSeq T lam β γ ω` satisfying
    $\|\omega^k - \omega^{k+1}\|_2 = 2$ for every $k \in \mathbb{N}$, so
    $\sum_k \|\omega^k - \omega^{k+1}\|_2^2 = \infty$, the range $\{\omega^k\}_{k \in \mathbb{N}}$
    is unbounded, and $\{\omega^k\}_{k \in \mathbb{N}}$ fails to converge.
- **Amended hypothesis and verified Lean theorems**: Making the intended strict positivity of the
  regularization weights explicit — `(∀ t, 0 < lam t)`, `0 < β`, `0 < γ` (which holds in particular
  for the paper's experimental choice $\lambda_1 = 0.01$, $\lambda_t = 1$ for $t \ge 2$, and
  $\beta = \gamma = 1$ in `bmp_paper.tex`, line 538) — ensures
  $\mathbf{L}_a^\top \mathbf{L}_a \succcurlyeq (\min_t \lambda_t^2)\mathbf{I}$ with
  $\min_t \lambda_t^2 > 0$, $\beta^2 > 0$, and $\gamma^2 > 0$. Under this condition,
  `RegularizedSubproblems.lean` and `RegularizedALS.lean` prove:
  - `isMuStronglyConvex_regSubproblemA`, `isMuStronglyConvex_regSubproblemB`, and
    `isMuStronglyConvex_regSubproblemC` ($\mu$-strong convexity of all three subproblems),
  - `regBmdObj_regUpdateA_le_sub`, `regBmdObj_regUpdateB_le_sub`, and
    `regBmdObj_regUpdateC_le_sub` (single-block quadratic decrease),
  - `regAlsIterParam_sufficient_decrease` (full-sweep sufficient decrease and summability of
    $\|\omega^k - \omega^{k+1}\|_2^2$),
  - `regAlsIterParam_isBounded` (boundedness of the iterate sequence),
  - `regAlsIterParam_relative_error` (gradient / limiting-subdifferential relative error bound), and
  - `regAlsIterParam_converges_to_critical_point` (finite trajectory length
    $\sum_k \|\omega^{k+1} - \omega^k\|_2 < \infty$ and global convergence to a critical point
    $\omega^*$ of $\Psi$ from any initial guess $\omega^0$).

---

### 2. Boundedness and Cluster-Point Coercivity for Unregularized BMD-ALS Sequence Convergence

- **Source location**: `arXiv:2306.09201v1`, Section 6.3 (`bmp_paper.tex`, line 468) and
  Supplementary Material Section 1 / Appendix A (`Supplement.tex`, lines 60–65, included via
  `\input{Supplement}` at `bmp_paper.tex` line 832).
- **Statement in the preprint**: Citing Proposition 2.1 and Theorem 3.1 of Yuning Yang, *"On global
  convergence of alternating least squares for tensor approximation"*, *Comput. Optim. Appl.*
  (2022) (`\cite{yang2022global}`), Section 6.3 (`bmp_paper.tex`, line 468) writes: *"By
  Proposition 2.1 in `\cite{yang2022global}`, let $\mathbf{v}^{k}$ denote the $k$-th solution
  vector, i.e. $\mathbf{v}^{k}=(\mathbf{a}^{k}, \mathbf{b}^{k}, \mathbf{c}^{k})$. When the normal
  equation matrix in each of the linear least-squares subproblems (Eq. `\ref{eq:updateB}` -- Eq.
  `\ref{eq:updateA}`) is positive definite, i.e. $\mathbf{H}^{\top}\mathbf{H}\succ 0$ for any
  $\mathbf{H}\in\{\mathbf{H}_{\mathcal{C},\mathcal{B}}, \mathbf{H}_{\mathcal{A},\mathcal{C}},
  \mathbf{H}_{\mathcal{B},\mathcal{A}}\}$, then each least-squares subproblem has a unique solution
  and the sequence $\{\mathbf{v}^k\}_{k\in \mathbb{N}}$ generated by ALS converges to a limit
  point. Moreover, by Theorem 3.1 in `\cite{yang2022global}`, if
  $\{\mathbf{v}^{k}\}_{k\in \mathbb{N}}$ is bounded, then the limit point of the sequence is a
  stationary point of the problem."* Supplementary Material Section 1 / Appendix A
  (`Supplement.tex`, lines 60–65) repeats the same two claims (`"the whole sequence
  $\{\mathbf{v}^k\}$ generated by ALS converges to a limit point"` under $\mathbf{H}^\top\mathbf{H}
  \succ 0$, followed by stationarity of the limit when $\{\mathbf{v}^k\}$ is bounded).
- **Note**: The second sentence — stationarity of a convergent limit — holds
  (and in fact any convergent limit of unregularized BMD-ALS is stationary without requiring extra
  boundedness or rank hypotheses). However, in the first sentence, Proposition 2.1 of Yang (2022)
  establishes monotonic decrease and convergence of the scalar objective values
  $\{f(\mathbf{v}^k)\}_{k \in \mathbb{N}}$, not convergence of the factor sequence
  $\{\mathbf{v}^k\}_{k \in \mathbb{N}}$ itself without boundedness. Because the unregularized BMD
  objective $f(\mathcal{A}, \mathcal{B}, \mathcal{C}) = \|\mathcal{T} - \mathrm{bmp}(\mathcal{A},
  \mathcal{B}, \mathcal{C})\|_F^2$ is invariant under continuous diagonal scaling gauges (Section 7,
  `bmp_paper.tex` lines 474–486) and the set of tensors of BM-rank $\le \ell$ is not closed,
  positive definiteness of all three block normal matrices $\mathbf{H}^\top \mathbf{H} \succ 0$ at
  every finite iteration $k \in \mathbb{N}$ does not prevent the iterates $(\mathcal{A}^k,
  \mathcal{B}^k, \mathcal{C}^k)$ from diverging to infinity toward a border-BM-rank approximation
  (directly motivating the Tikhonov regularization introduced in Section 7). Specifically, for the
  $2 \times 2 \times 2$ tensor $\mathcal{T}$ equal to $0$ at $(0, 0, 0)$ and $(1, 1, 1)$ and $1$ at
  the remaining six entries, every critical point of $f$ at target rank $\ell = 1$ satisfies
  $f \ge 1$, whereas $\inf f = 0$; starting from strictly positive factors with
  $f(\mathcal{A}^0, \mathcal{B}^0, \mathcal{C}^0) = 1 / 2048 < 1$, all three block updates remain
  entrywise positive at every $k$, so all three normal matrices $\mathbf{H}^\top \mathbf{H}$ are
  positive definite at every $k$, yet monotonic decrease forces
  $f(\mathcal{A}^k, \mathcal{B}^k, \mathcal{C}^k) \le 1 / 2048 < 1$, preventing $\{\mathbf{v}^k\}$
  from converging to any limit in Euclidean parameter space. In addition, establishing whole-sequence
  convergence of a bounded trajectory $\{\mathbf{v}^k\}$ via the semialgebraic Kurdyka–Łojasiewicz
  property (Theorem 3.1 of Yang 2022) requires uniform coercivity of the block normal matrices, or
  equivalently positive definiteness at $\omega$-limit cluster points as well as at finite iterates.
- **Lean counterexample**: `Papers.arxiv_2306_09201.not_exists_tendsto_bmdAlsIter_of_forall_posDef`
  in `Papers/arxiv_2306_09201/UnregularizedALS.lean` constructs this nonzero $2 \times 2 \times 2$
  ($\ell = 1$) example and proves that all three block normal matrices are `Matrix.PosDef` at every
  $k \in \mathbb{N}$ while
  `¬ ∃ vStar, Tendsto (fun k ↦ packFactors (bmdAlsIter T A₀ B₀ C₀ k)) atTop (𝓝 vStar)`.
- **Amended hypotheses and verified Lean theorems**: `Papers/arxiv_2306_09201/UnregularizedALS.lean`
  proves:
  - `exists_tendsto_bmdObj_bmdAlsIter` (unconditional convergence of the objective value sequence
    $f(\mathcal{A}^k, \mathcal{B}^k, \mathcal{C}^k)$ to $f^* \ge 0$ for arbitrary data and
    initializations),
  - `fderiv_bmdParamObj_eq_zero_of_tendsto_bmdAlsIter` (with no extra hypotheses, whenever the
    unregularized BMD-ALS iterate sequence converges to a limit `vStar`, `unpackFactors vStar` is a
    global block minimizer in all three blocks and `fderiv ℝ (bmdParamObj T) vStar = 0`), and
  - `bmdAls_summable_and_tendsto_stationary_of_uniform_coercive` and
    `bmdAls_summable_and_tendsto_stationary_of_cluster_posDef` (under bounded iterates together with
    uniform coercivity or positive definiteness at iterates and $\omega$-limit cluster points, the
    trajectory has finite length $\sum_k \|v^{k+1} - v^k\|_2 < \infty$ and converges to a stationary
    point via the semialgebraic Kurdyka–Łojasiewicz inequality).

---

### 3. Column-Space Hypothesis for Exact DMD Mode Expansion in Supplement Section 3 (Appendix C)

- **Source location**: `arXiv:2306.09201v1`, Supplementary Material Section 3 / Appendix C
  (`Supplement.tex`, lines 123–128, Eq. `\label{eq:dmd_mode_matrix}`, numbered `(C.1)`, and lines
  176–187, including Eq. `\label{eq:dmd_bg_sum}`, numbered `(C.7)`).
- **Statement in the preprint**: Defining the DMD mode matrix in Eq. `\label{eq:dmd_mode_matrix}`
  (`Supplement.tex`, lines 125–128, Eq. `(C.1)`) on real snapshot matrices $\mathbf{X}_1,
  \mathbf{X}_2 \in \mathbb{R}^{mn \times (p-1)}$ by
  $\boldsymbol{\Phi} = \mathbf{X}_2 \mathbf{V} \boldsymbol{\Sigma}^{-1} \mathbf{W}$, where
  $\mathbf{X}_1 = \mathbf{U}\boldsymbol{\Sigma}\mathbf{V}^{\top}$ is the $\ell$-term truncated SVD
  of $\mathbf{X}_1$ (`Supplement.tex`, line 123) and
  $\tilde{\mathbf{A}}\mathbf{W} = \mathbf{U}^{\top}\mathbf{X}_2\mathbf{V}\boldsymbol{\Sigma}^{-1}\mathbf{W} = \mathbf{W}\boldsymbol{\Lambda}$,
  lines 176–182 write:
  *"From the eigendecomposition of $\tilde{\mathbf{A}}$, we have
  $\tilde{\mathbf{A}}\mathbf{W}=\mathbf{U}^{\top}\mathbf{X}_{2}\mathbf{V}\boldsymbol{\Sigma}^{-1}\mathbf{W}=\mathbf{W}\boldsymbol{\Lambda}$,
  which then gives
  $\boldsymbol{\Phi} = \mathbf{X}_{2}\mathbf{V}\boldsymbol{\Sigma}^{-1}\mathbf{W}=\mathbf{U}\mathbf{W}\boldsymbol{\Lambda}$.
  Therefore, the DMD modes given in Eq. (`\ref{eq:dmd_mode_matrix}`) can be re-written as
  $\boldsymbol{\Phi}_{i,j} =\sum_{1\leq s\leq\ell}\lambda_{j}\mathbf{U}_{i,s}\mathbf{W}_{s,j}
  \implies\boldsymbol{\Phi}_{:,j} =\sum_{1\leq s\leq\ell}\lambda_{j}\mathbf{U}_{:,s}\mathbf{W}_{s,j}$,"*
  leading to Eq. `\label{eq:dmd_bg_sum}` (`(C.7)`, lines 184–187).
- **Note**: Left-multiplying
  $(\mathbf{U}^{\top}\mathbf{X}_2\mathbf{V}\boldsymbol{\Sigma}^{-1})\mathbf{W} = \mathbf{W}\boldsymbol{\Lambda}$
  by $\mathbf{U}$ yields the projected identity
  $\mathbf{U}\mathbf{U}^{\top}\boldsymbol{\Phi} = \mathbf{U}\mathbf{W}\boldsymbol{\Lambda}$
  (generalized over $\mathbb{C}$ via conjugate transpose $\mathbf{U}^H$ to
  $\mathbf{U}\mathbf{U}^H\boldsymbol{\Phi} = \mathbf{U}\mathbf{W}\boldsymbol{\Lambda}$ in
  `MatrixConnections.lean`). Because $\mathbf{U}\mathbf{U}^{\top}$ ($\mathbf{U}\mathbf{U}^H$) is the
  orthogonal projector onto $\mathrm{range}(\mathbf{U})$ when $\mathbf{U}$ has orthonormal columns,
  the unprojected equality $\boldsymbol{\Phi} = \mathbf{U}\mathbf{W}\boldsymbol{\Lambda}$ holds when
  the columns of $\mathbf{X}_2$ lie in $\mathrm{range}(\mathbf{U})$
  ($\mathbf{U}\mathbf{U}^H\mathbf{X}_2 = \mathbf{X}_2$), whereas if $\mathbf{X}_2$ has a nonzero
  component orthogonal to $\mathrm{range}(\mathbf{U})$,
  $\boldsymbol{\Phi} = \mathbf{X}_2 \mathbf{V}\boldsymbol{\Sigma}^{-1}\mathbf{W}$ retains that
  component and need not lie in $\mathrm{range}(\mathbf{U})$. (The preprint's BMP reformulation of
  the DMD video reconstruction in `Supplement.tex`, lines 130–133 Eq. `\label{eq:DMD_approx}` and
  lines 149–164, depends only on reshaping the columns of $\boldsymbol{\Phi}$ and holds
  unconditionally for every mode matrix $\boldsymbol{\Phi}$.)
- **Lean counterexample**: `Papers.arxiv_2306_09201.exists_dmdModeMatrix_ne_mul_diagonal` in
  `Papers/arxiv_2306_09201/MatrixConnections.lean` exhibits real-entry $2 \times 1$ snapshot data
  ($\ell = 1$, embedded in $\mathbb{C}$ so $\mathbf{U}^H = \mathbf{U}^{\top}$ and
  $\mathbf{V}^H = \mathbf{V}^{\top}$) with orthonormal $\mathbf{U}, \mathbf{V}$
  ($\mathbf{U}^H \mathbf{U} = \mathbf{I}$, $\mathbf{V}^H \mathbf{V} = \mathbf{I}$), invertible
  $\boldsymbol{\Sigma}, \mathbf{W}$, and
  $(\mathbf{U}^H \mathbf{X}_2 \mathbf{V}\boldsymbol{\Sigma}^{-1})\mathbf{W} = \mathbf{W}\boldsymbol{\Lambda}$
  for which `dmdModeMatrix X₂ V SigmaMat W ≠ U * W * Matrix.diagonal lam`.
- **Amended hypothesis and verified Lean theorems**: `Papers/arxiv_2306_09201/MatrixConnections.lean`
  proves `mul_conjTranspose_dmdModeMatrix`
  ($\mathbf{U}\mathbf{U}^H \boldsymbol{\Phi} = \mathbf{U}\mathbf{W}\boldsymbol{\Lambda}$
  unconditionally), `dmdModeMatrix_eq_mul_diagonal`, `dmdModeMatrix_apply_eq_sum`, and
  `dmdModeMatrix_eq_mul_diagonal_of_conjTranspose_mul_self` (exact equality under
  `U * Uᴴ * X₂ = X₂` or `X₂ = U * C`), together with unconditional proofs of
  `dmdReconTensor_eq_bmp` and `dmdBgTensor_add_dmdFgTensor`.

---

### 4. Non-Strict Inequality in the Supplement Section 4.2 (Appendix D.2) SS-SVD Error Hierarchy

- **Source location**: `arXiv:2306.09201v1`, Supplementary Material Section 4.2 / Appendix
  D.2 (`Supplement.tex`, line 259).
- **Statement in the preprint**: Comparing the $k$-step BMD-ALS approximation initialized from
  spatiotemporal slice-based SVD (SS-SVD), the $\ell$-term identity-transform
  ($\mathbf{M} = \mathbf{I}$) $\star_M$ tensor SVD $\mathcal{X}_{\ell}$, and the $\ell$-term
  truncated matrix SVD $\mathbf{X}_{\ell}$ of the unstacked lateral unfolding, line 259 displays:
  $$\|\mathcal{X} - \mathrm{bmp}(\mathcal{A}^{(k)}, \mathcal{B}^{(k)}, \mathcal{C}^{(k)})\|_F < \|\mathcal{X} - \mathcal{X}_{\ell}\|_F \le \|\mathbf{X} - \mathbf{X}_{\ell}\|_F.$$
- **Note**: Because BMD-ALS is monotonically non-increasing from its Phase I
  SS-SVD initialization
  $\mathrm{bmp}(\mathcal{A}^{(0)}, \mathcal{B}^{(0)}, \mathcal{C}^{(0)}) = \mathcal{X}_{\ell}$, the
  first inequality is non-strict ($\le$) in general: even when $\mathcal{X}$ has strictly positive
  SS-SVD truncation error $\|\mathcal{X} - \mathcal{X}_{\ell}\|_F > 0$ and admits a strictly better
  BM-rank-$\ell$ approximation, the SS-SVD starting guess $(\mathcal{A}^{(0)}, \mathcal{B}^{(0)},
  \mathcal{C}^{(0)})$ can lie at a stationary fixed point of BMD-ALS so that equality holds for
  every $k \in \mathbb{N}$.
- **Lean counterexample**: `Papers.arxiv_2306_09201.not_forall_frobNorm3_bmdAlsIter_ssSvdInit_lt`
  in `Papers/arxiv_2306_09201/SurveillancePipeline.lean` constructs a nonzero $2 \times 2 \times 2$
  real tensor $\mathcal{X}$ (both frontal slices equal to $\mathrm{diag}(2, 1)$) satisfying
  `bmRank X = 1`, `maxFrontalRank X = 2`, and `0 < frobNorm3 (X - slicewiseSVDApprox X 1)`
  ($= \sqrt{2} > 0$), yet for every iteration $k \in \mathbb{N}$ of BMD-ALS initialized from
  `ssSvdInit X 1`,
  `frobNorm3 (X - bmp s.1 s.2.1 s.2.2) = frobNorm3 (X - slicewiseSVDApprox X 1)` (hence strict `<`
  fails for all $k \in \mathbb{N}$).
- **Amended statement and strict-separation witness**: `Papers/arxiv_2306_09201/SurveillancePipeline.lean`
  proves both the universally valid non-strict three-level hierarchy
  `frobNorm3_bmdAlsIter_ssSvdInit_le_chain` for all $\mathcal{X}, \ell, k$ and the concrete
  $2 \times 2 \times 2$ ($\ell = 1, k = 1$) strict-chain witness
  `exists_frobNorm3_bmdAlsIter_ssSvdInit_lt_chain`, where both inequalities hold strictly
  simultaneously ($\le \sqrt{3/2} < \sqrt{5} < \sqrt{6} \le \|\mathbf{X} - \mathbf{X}_1\|_F$).

## Source & Attribution

- **Title**: *Tensor BM-Decomposition for Compression and Analysis of Video Data*
- **Author(s)**: Fan Tian, Misha E. Kilmer, Eric Miller, Abani Patra
- **Copyright**: Copyright © 2023 Fan Tian, Misha E. Kilmer, Eric Miller, Abani Patra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.09201 (`arXiv:2306.09201v1`, version `arXiv:2306.09201v1`, submitted June 15, 2023); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2306.09201v1` (`bmp_paper.tex`, `video_surveillance.tex`,
  `generative_model.tex`, `table.tex`, `Supplement.tex`, and `rals_convergence.tex`).
- **Coverage**: All formalizable definitions, algebraic identities, rank bounds, SVD/DMD/CP/t-SVD
  comparisons, generative surveillance video models, unregularized and Tikhonov-regularized
  alternating least-squares (ALS) algorithms, semialgebraic Kurdyka–Łojasiewicz (KL) global
  convergence theorems, nonlinear least-squares Jacobian sparsity and Gauss–Newton /
  Levenberg–Marquardt updates, and fourth-order color-regularized BMD extensions across Sections 2–9
  and Supplement Sections 1–4 are formalized. Empirical runtime measurements and visual benchmark
  evaluations on external video files in Sections 8 and 9.3 are represented mathematically via the
  exact storage-ratio and relative Frobenius error definitions, BMD background/foreground
  separation, and concrete multi-frame synthetic video witnesses.

## Module Overview & Source Mapping

The umbrella module `Papers/arxiv_2306_09201.lean` exports all declarations in
`namespace Papers.arxiv_2306_09201` across nine leaf modules:

| Module | Source sections | Key formalized results |
|:--- |:--- |:--- |
| `BMAlgebra.lean` | Section 2 (`bmp_paper.tex:76–276`) | `Tensor3`, `Tensor4`, lateral/frontal/horizontal slices and tube fibers, `squeeze`/`unsqueeze` equivalences, `vecMat`/`reshapeMat`, `tvec`/`tfold`, `matBlock`/`matOp`, BM-product (`bmp`, `bmOuter`), `bmRank`, cyclic transposes (`transpose3`, `transpose3Sq`) with `bmp` and `bmRank` invariance, and tensor Frobenius norm (`frobNormSq3`, `frobNorm3`). |
| `MatrixConnections.lean` | Sections 3–4 (`bmp_paper.tex:277–326`, `video_surveillance.tex:1–41`), Supplement Sections 3–4 (`Supplement.tex:116–263`) | Matrix unfolding to BMD (`eq_bmp_matrix2bmd`, `bmRank_le_min_rank_lateralUnfold`, strict separation witness `exists_bmRank_one_lt_rank_lateralUnfold`), slicewise matrix factorization to BMD (`eq_bmp_slice2bmd`, `bmRank_le_min_maxSliceRank`), spatiotemporal slice-based SVD (`slicewiseSVDApprox`, squared tail singular-value error `frobNorm3_sub_slicewiseSVDApprox_sq`, Eckart–Young optimality), DMD mode matrix and BMP reformulation (`mul_conjTranspose_dmdModeMatrix`, `dmdModeMatrix_eq_mul_diagonal`, `exists_dmdModeMatrix_ne_mul_diagonal`, `dmdReconTensor_eq_bmp`, `dmdBgTensor_add_dmdFgTensor`), Hadamard compact-SVD CP expansion (`bmOuter_eq_sum_svd_hadamard`, `cpRank_bmp_le_sum_mul_rank`) and CP-to-BM rank bounds (`bmRank_le_min_rank_of_cp`, `bmRank_le_cpRank`), and comparison against truncated SVD of `lateralUnfold` (`frobNorm3_sub_slicewiseSVDApprox_le_lateralUnfold`, `exists_frobNorm3_sub_slicewiseSVDApprox_lt`). |
| `GenerativeModel.lean` | Section 5 (`generative_model.tex:1–241`, Figs. 4–5) | Single-object (`genVideoTensor`, `genRectVideoTensor`), shared-row/shared-column two-object (`genSharedHorizVideoTensor`, `genSharedVertVideoTensor`), and arbitrary-trajectory two-object (`genTwoObjVideoTensor`) surveillance video models; BM-rank upper bounds (`bmRank_genVideoTensor_le_two`, `bmRank_genTwoObjVideoTensor_le_three`); frontal-slice rank bounds (`≤ 2`) for single-pixel row traversal (`rank_frontalMat_genVideoTensor_singleRow_le_two`); and exact BM-rank-`2` `3 × 3 × 3` witness (`singlePixelRowWitness`). |
| `UnregularizedALS.lean` | Section 6 (`bmp_paper.tex:335–472`), Supplement Section 1 (`Supplement.tex:18–67`) | Fiberwise linear least-squares decoupling of `bmdObj`, minimum-norm Moore–Penrose updates (`bmdUpdateB`, `bmdUpdateC`, `bmdUpdateA`), Algorithm 1 (`bmdAlsStep`, `bmdAlsIter`) monotonic cost reduction, semialgebraic KL property of `bmdParamObj`, unconditional stationarity of convergent limits (`fderiv_bmdParamObj_eq_zero_of_tendsto_bmdAlsIter`), global finite-length convergence under bounded iterates and positive-definite normal matrices (`bmdAls_summable_and_tendsto_stationary_of_uniform_coercive`, `bmdAls_summable_and_tendsto_stationary_of_cluster_posDef`), and a `2 × 2 × 2` border-BM-rank-`1` divergence counterexample without boundedness (`not_exists_tendsto_bmdAlsIter_of_forall_posDef`). |
| `NonlinearBMD.lean` | Supplement Section 2 (`Supplement.tex:70–115`) | Vectorized nonlinear BMD residual (`bmdResidualVec`), analytical Fréchet Jacobian (`bmdJacobian`, `hasFDerivAt_bmdResidualVec`), `≤ 3ℓ` row sparsity (`card_bmdJacobian_row_support_le`), scaling-gauge kernel singularity (`exists_ne_zero_bmdJacobian_mulVec_eq_zero`), Gauss–Newton / Levenberg–Marquardt steps (`bmdGnStep`, `bmdLmStep`, `posDef_and_existsUnique_isMinOn_bmdLmStep`), and joint `2 × 2 × 2` non-vacuity witness (`bmd_als_and_lm_nonvacuity_witness`). |
| `RegularizedSubproblems.lean` | Section 7 (`bmp_paper.tex:473–498`), Supplement Section 1.1 (`rals_convergence.tex:1–55`) | Diagonal scaling non-uniqueness (`bmp_diagonal_scaling`, `exists_distinct_factors_same_bmp`), Tikhonov-regularized objective `regBmdObj` and fiberwise decoupling, closed-form updates (`regUpdateB`, `regUpdateC`, `regUpdateA`, `regAlsIterParam`), `μ`-strong convexity under positive weights (`isMuStronglyConvex_regSubproblemA`, `_B`, `_C`), and zero-weight counterexamples (`not_exists_isMuStronglyConvex_regSubproblemA_zero_weight`, `exists_diverging_isRegAlsSeq_zero_weight`). |
| `RegularizedALS.lean` | Supplement Section 1.1 (`rals_convergence.tex:56–145`) | Single-block and full-sweep sufficient decrease (`regAlsIterParam_sufficient_decrease`), coercive iterate boundedness (`regAlsIterParam_isBounded`), subdifferential KL property (`isSubdiffKLFun_regParamObj`), relative error (`regAlsIterParam_relative_error`), global critical-point convergence (`regAlsIterParam_converges_to_critical_point`), and `3 × 3 × 3` benchmark witness (`exists_intended_domain_regAlsIterParam_convergence`). |
| `FourthOrder.lean` | Section 9 (`bmp_paper.tex:687–820`) | Fourth-order BM-product (`bmp4`), `bm4Rank` (`bm4Rank_eq_sup_bmRank`), cyclic `transpose4` and `transpose4Sq` symmetries, `n × 3ℓ` tube-slice least-squares decoupling (`frobNormSq4_sub_bmp4_eq_sum_matBlock4`), fourth-order ALS monotonicity (`frobNormSq4_bmd4AlsIter_antitone`), `2ℓ × 3ℓ` color-channel difference operator `colorDiffMat`, and color-regularized ALS (`colorRegObj_colorRegAlsIter_antitone`). |
| `SurveillancePipeline.lean` | Sections 6.1 & 8 (`bmp_paper.tex:350–353, 502–548`, `table.tex:11–21`), Supplement Section 4.2 (`Supplement.tex:249–263`) | BMD background/foreground decomposition (`bmp_eq_bmdBg_add_bmdFg`, `bmRank_bmdBg_le_one`, `bmRank_bmdFg_le`), storage ratio (`bmdStorageRatio`, `bmdStorageRatio_simulatedVideo`) and relative Frobenius error (`bmdRelativeError`), SS-SVD-initialized BMD-ALS error hierarchy (`frobNorm3_bmdAlsIter_ssSvdInit_le_chain`, `not_forall_frobNorm3_bmdAlsIter_ssSvdInit_lt`, `exists_frobNorm3_bmdAlsIter_ssSvdInit_lt_chain`), and end-to-end regularized `BMD-ALS_{SVD}` convergence on two-object generative surveillance videos (`genTwoObjVideo_regAls_ssSvd_convergence`, `exists_twoObjVideo_regAls_ssSvd_convergence`). |

# SVD method for sparse recovery (`arXiv:2506.11379v1`)

Lean 4 formalization of Long Li and Liang Ding, *"SVD method for sparse recovery"* (`arXiv:2506.11379v1`), on general real Hilbert spaces under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`; zero `sorry`, zero extra axioms, and zero `megatheorem`s).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Long Li and Liang Ding, *"SVD method for sparse recovery"* (`arXiv:2506.11379v1`, `main.tex`). Every discrepancy below is witnessed by a compiling $\ell^2(\mathbb{N}, \mathbb{R})$ (or general Hilbert-space) counterexample in [`Counterexamples.lean`](Papers/arxiv_2506_11379/Counterexamples.lean) satisfying the paper's standing assumptions, alongside the sharp amended theorems proved under **standard Lean axioms**.

### 1. Finite-Rank Operators and Orthogonal-Projection Expansions in Lemma 2.5

- **Compiled source**: `main.tex`, Lemma 2.5 and Eqs. (2.1)–(2.2) (lines 225–239).
- **Note**:
  1. Lemma 2.5 asserts that every compact linear operator $K : X \to Y$ admits an $\mathbb{N}$-indexed ordered sequence of positive singular values $\{\sigma_n\}_{n \in \mathbb{N}}$ with corresponding orthonormal systems $\{v_n\}_{n \in \mathbb{N}}$ and $\{u_n\}_{n \in \mathbb{N}}$. However, a finite-rank compact operator (including $K = 0$ or a rank-$1$ operator) has only finitely many nonzero singular values and cannot admit an $\mathbb{N}$-indexed strictly positive singular system; an infinite-rank hypothesis ($\neg\,\mathrm{HasFiniteRange}\,K$) is required for $\mathbb{N}$-indexing, whereas an arbitrary compact operator admits a countable index type.
  2. Lemma 2.5 writes $x = \sum_{n \in \mathbb{N}} \langle x, v_n \rangle v_n$ for every $x \in X$ and $y = \sum_{n \in \mathbb{N}} \langle y, u_n \rangle u_n$ for every $y \in Y$, even though $\{v_n\}$ only spans $\overline{\mathcal{R}(K^*)} = (\ker K)^\perp$ and $\{u_n\}$ only spans $\overline{\mathcal{R}(K)} = (\ker K^*)^\perp$. When $\ker K \ne \{0\}$ or $\ker K^* \ne \{0\}$, those series actually converge to the orthogonal projections `(ker K)ᗮ.starProjection x` ($P_{(\ker K)^\perp} x$) and `(ker K*)ᗮ.starProjection y` ($P_{(\ker K^*)^\perp} y$).
- **Compiling counterexamples** (`Counterexamples.lean`):
  - `Papers.arxiv_2506_11379.counterexample_lemma2_5_finite_rank`: proves that finite-rank compact operators admit no $\mathbb{N}$-indexed strictly positive singular system.
  - `Papers.arxiv_2506_11379.counterexample_lemma2_5_singular_expansions`: exhibits a compact operator with nontrivial kernels where the singular expansions $\sum_n \langle x, v_n \rangle v_n$ and $\sum_n \langle y, u_n \rangle u_n$ converge to `(ker K)ᗮ.starProjection x` and `(ker K*)ᗮ.starProjection y` rather than $x$ and $y$.
- **Amended theorems**:
  - `PaperLib/Analysis/InnerProductSpace/SingularSystem.lean`: countable `IsCompactOperator.exists_isSingularSystem` (for every compact operator) and `IsCompactOperator.exists_nat_antitone_isSingularSystem` (requiring `¬ (T : E →ₗ[𝕜] F).HasFiniteRange`).
  - `Defs.lean`: `exists_antitone_singularSystem_of_compact` and `singularSystem_expansions_real` (establishing `HasSum` convergence to `(LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ.starProjection x` and `(LinearMap.ker (K.adjoint : Y →ₗ[ℝ] X))ᗮ.starProjection y`, alongside the expansions of $K x$ and $K^* y$).

### 2. Missing Operator Equation Hypothesis $K x = y$ in Lemma 2.6

- **Compiled source**: `main.tex`, Lemma 2.6 (lines 243–249).
- **Note**: Lemma 2.6 states $\langle y, u_n \rangle = \sigma_n \langle x, v_n \rangle$ for all $n \in \mathbb{N}$ and arbitrary $x \in X$, $y \in Y$, omitting the hypothesis $K x = y$. Without $K x = y$, the identity fails whenever $\langle y - K x, u_n \rangle \ne 0$.
- **Compiling counterexample** (`Counterexamples.lean`):
  - `Papers.arxiv_2506_11379.counterexample_lemma2_6`: exhibits $x, y$ violating $\langle y, u_n \rangle = \sigma_n \langle x, v_n \rangle$ when $K x \ne y$.
- **Amended theorem** (`Defs.lean`): `singular_coeff_eq_of_apply_eq`, assuming `K x = y` to conclude `⟪y, u i⟫_ℝ = σ i * ⟪x, v i⟫_ℝ` (see also `ContinuousLinearMap.IsSingularSystem.inner_apply_left_real` in `SingularSystem.lean`).

### 3. Maximal Singular Value, Nonnegativity of $c(\alpha)$, and Injectivity in Theorem 3.1

- **Compiled source**: `main.tex`, Theorem 3.1 and Eq. (3.1) (lines 270–290).
- **Note**:
  1. Filter assumptions (1)–(3) are stated only for strict $0 < \sigma_n < \|K\|$, omitting the maximal singular value(s) $\sigma_n = \|K\|$. Because $q(\alpha, \|K\|)$ is left unconstrained, both $\|\mathcal{R}_\alpha\| \le c(\alpha)$ and convergence $\mathcal{R}_\alpha K x \to x$ can fail at the $\sigma_n = \|K\|$ mode(s).
  2. Condition (2) omits the nonnegativity hypothesis `0 ≤ c α`, which is needed for $\|\mathcal{R}_\alpha\| \le c(\alpha)$ at $K = 0$ (where the active singular-value condition holds vacuously).
  3. Theorem 3.1 concludes that $\mathcal{R}_\alpha$ constitutes a linear regularization strategy (`IsLinearRegularizationStrategy`, i.e.\ $\lim_{\alpha \to 0} \mathcal{R}_\alpha K x = x$ for all $x \in X$) without assuming $\ker K = \{0\}$; in general $\mathcal{R}_\alpha K x \to P_{(\ker K)^\perp} x$, which fails to recover $x \in \ker K \setminus \{0\}$.
- **Compiling counterexample** (`Counterexamples.lean`):
  - `Papers.arxiv_2506_11379.counterexample_theorem3_1`: witnesses the strict $0 < \sigma_n < \|K\|$ gap on `harmonicDiagCLM` (with $\|K\| = 1 = \sigma_0$) via unconstrained $q(\alpha, \|K\|)$, satisfying (1)–(3) on $0 < \sigma_n < \|K\|$ and $\|\mathcal{R}_\alpha\| \le c(\alpha)$ while $\mathcal{R}_\alpha(K e_0) = 0$ and `¬ IsLinearRegularizationStrategy K R` (at $K = 0$, $(0, \|K\|)$ is empty so negative $c(\alpha)$ contradicts $\|\mathcal{R}_\alpha\| \ge 0$; for $\ker K \ne \{0\}$, convergence to $x$ fails on $\ker K \setminus \{0\}$, cf.\ `not_tendsto_self_of_ker_ne_bot`).
- **Amended theorems** (`Defs.lean`):
  - `spectralFilter_regularization_real`: assumes `∀ α > 0, 0 ≤ c α` and all singular values `∀ i`, concluding `‖R_α‖ ≤ c α` and convergence `IsNonlinearRegularizationOnKerOrth K` to `(LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ.starProjection x`.
  - `spectralFilter_isLinearRegularizationStrategy_of_injective`: adds `Function.Injective K` ($\ker K = \{0\}$) to yield a full `IsLinearRegularizationStrategy` with `‖R_α‖ ≤ c α`.

### 4. Non-Unique Minimizers and Missing Injectivity for Necessity in Theorem 3.3

- **Compiled source**: `main.tex`, Theorem 3.3 (lines 317–324) and Remark 3.4 (lines 383–385).
- **Note**: Theorem 3.3 asserts both necessity and sufficiency for global minimizers $x_\alpha^\delta$ of $\Phi_\alpha$ to have the form (3.4) without assuming $\ker K = \{0\}$ (Remark 3.4 adds $\ker K = \{0\}$ only afterward for uniqueness). While Eq. (3.4) always yields a global minimizer, necessity fails whenever $\ker K \ne \{0\}$: adding any nonzero $w \in \ker K$ leaves $K x$ and every right-singular coordinate $\langle x, v_n \rangle$ unchanged, producing another global minimizer outside $(\ker K)^\perp$ that cannot equal Eq. (3.4).
- **Compiling counterexample** (`Counterexamples.lean`):
  - `Papers.arxiv_2506_11379.counterexample_theorem3_3_necessity`: exhibits a compact operator with $\ker K \ne \{0\}$ and a global $\ell^1$ minimizer `xStar` satisfying `IsSparsityMinimizer K v 1 α yδ xStar` yet `xStar ≠ l1SvdOp hS α yδ`.
- **Amended theorems** (`L1Regularization.lean`):
  - `l1SvdOp_isSparsityMinimizer` (sufficiency for any compact $K$), `eq_starProjection_l1SvdOp_of_isSparsityMinimizer` (general necessity: `(LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ.starProjection xStar = l1SvdOp hS α yδ` and matching right-singular coordinates), and `isSparsityMinimizer_l1_iff_of_injective` / `l1SvdOp_strict_min_of_injective` (exact equivalence and strict uniqueness under `Function.Injective K`).

### 5. Data-Dependence of $c(\alpha)$, Nonlinearity, and Kernel Projection in Theorems 3.6 and 3.14

- **Compiled source**: `main.tex`, Definition 3.5 (lines 389–398), Theorem 3.6 (lines 400–509), and Theorem 3.14 (lines 858–935); see also Lemma 2.5 (lines 225–239) and Theorem 3.3 (lines 317–324).
- **Note**:
  1. Both Theorems 3.6 and 3.14 appeal to Definition 3.5 (a family of bounded linear operators) and state $\|\mathcal{R}_\alpha\| \le c(\alpha)$ for a single constant $c(\alpha)$ satisfying $c(\alpha)\sigma_n \ge 1$ (Theorem 3.6) or $c(\alpha)\sigma_n \ge 4/3$ (Theorem 3.14) on modes where $|\sigma_n \langle y^\delta, u_n \rangle| > \alpha/2$ (resp.\ $|\sigma_n^{1/3}\langle y^\delta, u_n \rangle| > \frac{3}{4}\alpha^{2/3}$). Because the active mode condition depends on $y^\delta$, $\mathcal{R}_\alpha$ is nonlinear and no $y^\delta$-independent constant $C$ satisfies $\|\mathcal{R}_\alpha y^\delta\| \le C \|y^\delta\|$ over all $y^\delta \in Y$.
  2. Theorems 3.6 and 3.14 conclude $\lim_{\alpha \to 0^+} \mathcal{R}_\alpha K x = x$ for every $x \in X$ without assuming $\ker K = \{0\}$. In general, $\mathcal{R}_\alpha(K x) \to P_{(\ker K)^\perp} x$, and convergence to $x$ fails for $x \in \ker K \setminus \{0\}$.
- **Compiling counterexamples** (`Counterexamples.lean`):
  - `Papers.arxiv_2506_11379.not_exists_uniform_linear_bound_l1SvdOp` and `Papers.arxiv_2506_11379.not_exists_uniform_linear_bound_lHalfSvdOp`: on `harmonicDiagCLM` ($\sigma_n = (n+1)^{-1}$ on $\ell^2(\mathbb{N}, \mathbb{R})$), for every $\alpha > 0$ no constant $C$ bounds $\|\mathcal{R}_\alpha y^\delta\| \le C \|y^\delta\|$ over all $y^\delta \in \ell^2(\mathbb{N}, \mathbb{R})$.
  - `Papers.arxiv_2506_11379.not_tendsto_self_of_ker_ne_bot`: exhibits an infinite-rank compact diagonal operator $K$ on $\ell^2(\mathbb{N}, \mathbb{R})$ with $e_0 \in \ker K \setminus \{0\}$ where both `l1SvdOp` and `lHalfSvdOp` form nonlinear regularization strategies on $(\ker K)^\perp$ yet fail to converge to $e_0$.
- **Amended theorems**:
  - `L1Regularization.lean`: `norm_l1SvdOp_le_of_active_bound` (with $y^\delta$-dependent `hc`), `norm_l1SvdOp_le_div_alpha` ($c(y^\delta, \alpha) = 2\|y^\delta\|/\alpha$), `isNonlinearRegularizationOnKerOrth_l1SvdOp`, and `isNonlinearRegularizationStrategy_l1SvdOp_of_injective`.
  - `LHalfRegularization.lean`: `norm_lHalfSvdOp_le_of_active_bound`, `norm_lHalfSvdOp_le_div_alpha_sq` ($c(y^\delta, \alpha) = 256\|y^\delta\|^3 / (81\alpha^2)$), `isNonlinearRegularizationOnKerOrth_lHalfSvdOp`, and `isNonlinearRegularizationStrategy_lHalfSvdOp_of_injective`.

### 6. Unsatisfiable Uniform Constants and Missing Source Regularity in Theorem 3.8

- **Compiled source**: `main.tex`, Theorem 3.8 and Eqs. (3.16)–(3.17) (lines 536–568).
- **Note**: Theorem 3.8 asserts the existence of $c_1 \ge \sigma_n / \sqrt{\alpha} > 0$ in (1) and $c_2 \ge \sigma_n^2 / \alpha > 0$ in (2) for all $\alpha > 0$, concluding $\|\mathcal{R}_\alpha K x - x\| \le c_1 \sqrt{\alpha} \|z\|$ for $x = K^* z$ and $\|\mathcal{R}_\alpha K x - x\| \le c_2 \alpha \|z\|$ for $x = K^* K z$. For any singular value $\sigma_{i_0} > 0$, $\sigma_{i_0}/\sqrt{\alpha}$ and $\sigma_{i_0}^2/\alpha$ diverge as $\alpha \to 0^+$, so no $\alpha$-independent $c_1, c_2$ exist. Moreover, even without fixing $c_1, c_2$ via $\sigma_n$, the uniform $O(\sqrt{\alpha})$ rate on $\mathcal{R}(K^*)$ and $O(\alpha)$ rate on $\mathcal{R}(K^* K)$ fail for general $z \in \ell^2$.
- **Compiling counterexamples** (`Counterexamples.lean`):
  - `Papers.arxiv_2506_11379.not_exists_uniform_c1_c2_theorem3_8`: proves $\neg \exists c_1, \forall \alpha > 0, \sigma_{i_0}/\sqrt{\alpha} \le c_1$ and $\neg \exists c_2, \forall \alpha > 0, \sigma_{i_0}^2/\alpha \le c_2$ for every singular system.
  - `Papers.arxiv_2506_11379.counterexample_theorem3_8_l2_source_rates`: on the infinite-rank compact injective operator `slowDecayDiagCLM` ($\sigma_n = (n+1)^{-1/10}$) with $z = \mathrm{slowDecaySource} \in \ell^2(\mathbb{N}, \mathbb{R})$ ($z_n = (n+1)^{-3/5}$), proves neither $\|\mathcal{R}_\alpha K K^* z - K^* z\| \le C\sqrt{\alpha}\|z\|$ nor $\|\mathcal{R}_\alpha K K^* K z - K^* K z\| \le C\alpha\|z\|$ holds uniformly over $\alpha > 0$.
- **Amended theorems** (`L1Regularization.lean`):
  - Fixed-$\alpha$ bounds: `norm_l1SvdOp_adjoint_sub_le_of_sigma_le` (for $\sigma_i \le c_1 \sqrt{\alpha}$) and `norm_l1SvdOp_gram_sub_le_of_sigma_sq_le` (for $\sigma_i^2 \le c_2 \alpha$).
  - Uniform $\alpha \to 0^+$ rates under sharpened source regularity: `norm_l1SvdOp_adjoint_sub_le_l43` ($O(\alpha^{1/3})$ for $x = K^* z$ with $(\langle z, u_i \rangle) \in \ell^{4/3}$), `norm_l1SvdOp_gram_sub_le_l1` ($O(\alpha^{1/2})$ for $x = K^* K z$ with $(\langle z, v_i \rangle) \in \ell^1$), and `norm_l1SvdOp_sparse_sub_le` ($O(\alpha)$ for $s$-sparse $x \in (\ker K)^\perp$).

### 7. Undefined Constants, Parameter Schedules, and Missing Source Regularity in Theorem 3.9

- **Compiled source**: `main.tex`, Theorem 3.9 and Eqs. (3.18)–(3.19) (lines 570–657).
- **Note**:
  1. The constants $d_1, d_2$ appearing in Eqs. (3.18) and (3.19) (lines 579 and 583) are left undefined in the theorem statement. They are assigned only inside the proof: line 637 sets $d_1 := \max\{2|\langle y^\delta, u_n \rangle|, 2|\langle y, u_n \rangle|\}$ over active modes (which depends on $y^\delta, y$), while line 646 assigns the incompatible expression $d_2 := \max\{n / (2\sigma_n \sum_{i=1}^n |\langle z, u_i \rangle|)\}$ over $\{n \mid |\sigma_n^3 \langle z, u_n \rangle| > \alpha/2\}$, which fails to match the bias bounds or stay bounded as $\alpha \to 0^+$.
  2. Theorem 3.9 prints $\alpha(\delta) = c(\delta/E)^{4/3}$ in (1) and $\alpha(\delta) = c\delta/E$ in (2), whereas its proof (line 656) substitutes $\alpha(\delta) = c(\delta/E)^{2/3}$ and $\alpha(\delta) = c(\delta/E)^{1/2}$. With the printed schedule $\alpha(\delta) = c(\delta/E)^{4/3}$, the noise stability term $d_1 \delta / \alpha(\delta)$ diverges to $+\infty$ as $\delta \to 0^+$.
  3. Because the bias estimates rely on the unsharpened Theorem 3.8 bounds, *both* the printed parameter schedules and the proof's parameter schedules fail for general $z \in \ell^2$: in particular, even under $\alpha(\delta) = c(\delta/E)^{2/3}$ the claimed $O(\delta^{1/3} E^{2/3})$ bound fails on $x = K^* z$, and under $\alpha(\delta) = c(\delta/E)^{1/2}$ the $O(\delta^{1/2} E^{1/2})$ bound fails on $x = K^* K z$.
- **Compiling counterexamples** (`Counterexamples.lean`):
  - `Papers.arxiv_2506_11379.tendsto_printed_schedule_noise_term_atTop`: proves $d_1 \delta / (c(\delta/E)^{4/3}) \to +\infty$ as $\delta \to 0^+$.
  - `Papers.arxiv_2506_11379.counterexample_theorem3_9_printed_schedules`: refutes the uniform $O(\delta^{1/3} E^{2/3})$ bound for $\alpha(\delta) = c(\delta/E)^{4/3}$ on $x = K^* z$ and the uniform $O(\delta^{1/2} E^{1/2})$ bound for $\alpha(\delta) = c\delta/E$ on $x = K^* K z$ on `slowDecayDiagCLM` with $z = \mathrm{slowDecaySource}$ and $E = \|z\|$.
  - `Papers.arxiv_2506_11379.counterexample_theorem3_9_proof_schedules`: on `slowDecayDiagCLM` with $z = \mathrm{slowDecaySource}$ and $E = \|z\|$, refutes the proof's schedules as well—proving that the uniform $O(\delta^{1/3} E^{2/3})$ bound fails on $x = K^* z$ under $\alpha(\delta) = c(\delta/E)^{2/3}$ and the uniform $O(\delta^{1/2} E^{1/2})$ bound fails on $x = K^* K z$ under $\alpha(\delta) = c(\delta/E)^{1/2}$.
- **Amended theorems** (`L1Regularization.lean`):
  - Stability bounds: `norm_l1SvdOp_sub_le_of_active` and `norm_l1SvdOp_sub_le_div_alpha` (for $2\max(\|y^\delta\|, \|y\|) \le d_1$).
  - Sharpened reconstruction rates: `l1SvdOp_noisy_rate_adjoint_l43` (achieving $O(\delta^{1/4} E^{3/4})$ under $\alpha(\delta) = c(\delta/E)^{3/4}$ for $x = K^* z$ with $(\langle z, u_i \rangle) \in \ell^{4/3}$), `l1SvdOp_noisy_rate_gram_l1` (achieving $O(\delta^{1/3} E^{2/3})$ under $\alpha(\delta) = c(\delta/E)^{2/3}$ for $x = K^* K z$ with $\sum_i |\langle z, v_i \rangle| \le 2 d_2 E^2$), and `l1SvdOp_noisy_rate_sparse` (achieving $O(\delta^{1/2} E^{1/2})$ under $\alpha(\delta) = c(\delta/E)^{1/2}$ for $s$-sparse $x \in (\ker K)^\perp$).

### 8. Transition-Region Non-Globality and Local Optimality Radius in Theorem 3.13

- **Compiled source**: `main.tex`, Theorem 3.13 and Eq. (3.26) (lines 698–854).
- **Note**:
  1. Theorem 3.13 states that any global minimizer of the $\ell^{1/2}$ functional $\Phi_\alpha$ has the form (3.26) using $\mathcal{H}_{\alpha,n}$ with cutoff $\frac{3}{4}\alpha^{2/3}$. Inside the transition interval $\frac{3}{4}\alpha^{2/3} < |\sigma_n^{1/3}\langle y^\delta, u_n \rangle| < \frac{\sqrt[3]{54}}{4}\alpha^{2/3}$, the nonzero stationary root has strictly larger coordinate objective than $0$; global minimizers instead switch at the jump cutoff $\frac{\sqrt[3]{54}}{4}\alpha^{2/3}$ (`globalHalfCutoff`, matching [XCXZ12]).
  2. Theorem 3.13 states that $x_\alpha^\delta$ is a local minimum on $U(x_\alpha^\delta, \rho)$ for $0 < \rho < \sum_{n \notin \Lambda} \alpha^2 / (4 \sigma_n^2 (y_n^\delta)^2)$ under $\|x_\alpha^\delta\|_{\ell_2} > C$ and $c(\alpha)\sigma_n \ge 1$ with $c(\alpha) = 2\sqrt{2}C^{3/4}$ (in the proof at line 845, $\|x_\alpha^\delta\|_{\ell_2} > C$ is treated as bounding each coordinate $|(x_\alpha^\delta)_n| > C$). In infinite dimensions when $y_n^\delta \ne 0$ for all $n \notin \Lambda$, the upper bound series diverges to $+\infty$, admitting radii (e.g.\ $\rho = 2$) where $x_\alpha^\delta$ is not locally minimal.
- **Compiling counterexample** (`Counterexamples.lean`):
  - `Papers.arxiv_2506_11379.counterexample_theorem3_12_transition_and_local_radius`: on `harmonicDiagCLM` ($\alpha = 1$), constructs $y^\delta \in \ell^2(\mathbb{N}, \mathbb{R})$ with $y_n^\delta \ne 0$ for all $n \in \mathbb{N}$ satisfying $\|x_\alpha^\delta\| > 1/4$ and the active-mode side condition for $C = 1/4$, such that $0 = \mathrm{globalLHalfSvdOp}$ is the global minimizer, $x_\alpha^\delta = \mathrm{lHalfSvdOp} \ne 0$ is a stationary point with $\mathcal{J}_1(0) < \mathcal{J}_1(x_\alpha^\delta)$, the inactive-radius series equals $\top$, and $h = -x_\alpha^\delta$ satisfies $\|h\| < 2$ and $\mathcal{J}_1(x_\alpha^\delta + h) < \mathcal{J}_1(x_\alpha^\delta)$.
- **Amended theorems**:
  - `HalfThresholdingOptimality.lean` & `LHalfRegularization.lean`: `lHalfSvdOp` is always a stationary point (`isLHalfStationaryPoint_lHalfSvdOp`) and strict local minimizer on an explicit positive ball (`exists_pos_radius_localMin_lHalfSvdOp`, `isLocalMin_lHalfSvdOp`, `strict_localMin_lHalfSvdOp_of_injective`); `globalLHalfSvdOp` is always a global minimizer (`globalLHalfSvdOp_isSparsityMinimizer`) and unique away from the jump boundary for injective $K$ (`isSparsityMinimizer_lHalf_iff_of_injective`); and `lHalfSvdOp` agrees with `globalLHalfSvdOp` outside the transition interval (`lHalfSvdOp_isSparsityMinimizer_of_not_transition`, `isSparsityMinimizer_eq_lHalfSvdOp_iff_of_not_transition`).

## Source & Attribution

- **Title**: *SVD method for sparse recovery*
- **Author(s)**: Long Li, Liang Ding
- **Copyright**: Copyright © 2025 Long Li, Liang Ding (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.11379 (`arXiv:2506.11379v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **100%** of the compiled mathematical definitions, lemmas, propositions, theorems, remarks, and finite-rank algorithm formulations in **Sections 2 and 3** of `main.tex` (`arXiv:2506.11379v1`), proved entirely under **standard Lean axioms**:

- **Section 2 (Preliminaries)**: $\ell^p$ sparsity regularization objective and minimizers (Definition 2.1), support and $s$-sparsity (Definition 2.2), compact Hilbert adjoint and self-adjointness (Definition 2.3), Gram singular values (Definition 2.4), existence and expansions of singular systems (Lemma 2.5), singular coordinate identity (Lemma 2.6), and Picard's solvability criterion (Theorem 2.7).
- **Section 3 (General Spectral Filters)**: Linear and nonlinear regularization strategy predicates (Definition 3.5) and Kirsch's spectral filter regularization theorem (Theorem 3.1).
- **Section 3.1 ($\ell^1$-SVD Regularization)**: Soft-thresholding operator (Definition 3.2), non-expansiveness (Lemma 3.7), variational optimality and uniqueness on $(\ker K)^\perp$ / injective $K$ (Theorem 3.3, Remark 3.4), finite-rank Algorithm 1 representation, nonlinear regularization convergence (Theorem 3.6), source-condition convergence rates (Theorem 3.8), and noisy stability and reconstruction rates (Theorem 3.9, including `l1SvdOp_noisy_rate_adjoint_l43`, `l1SvdOp_noisy_rate_gram_l1`, and `l1SvdOp_noisy_rate_sparse`).
- **Section 3.2 ($\ell^{1/2}$-SVD Regularization)**: Half-thresholding operator (Definition 3.11), active-coordinate stationary points (Definition 3.12), stationarity, local optimality, and global optimality away from the variational jump boundary (Theorem 3.13), nonlinear regularization convergence (Theorem 3.14), and finite-rank Algorithm 2 representation.
- **Section 4 (Numerical Experiments)**: Empirical MATLAB R2024a benchmarks (Tables 1–3) and simulated recovery plots (Figures 1–5) for compressive sensing and image deblurring; these report experimental runs rather than mathematical theorems and are not formalized.

Eight mathematical statement discrepancies across Sections 2 and 3 of `arXiv:2506.11379v1` are accompanied by compiling $\ell^2(\mathbb{N}, \mathbb{R})$ counterexamples and sharp amended theorems; see `## Formalization Notes`.

## Module Map

| Module / File | Role |
|:--- |:--- |
| [`PaperLib/Analysis/InnerProductSpace/SingularSystem.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/InnerProductSpace/SingularSystem.lean) | Paper-independent theory of singular systems, Schmidt expansions, compact SVD existence, Picard's solvability criterion, Kirsch spectral filter regularization, and diagonal $\ell^2$ sharpness witnesses |
| [`Papers/arxiv_2506_11379.lean`](Papers/arxiv_2506_11379/) | Root umbrella module re-exporting all paper modules |
| [`Papers/arxiv_2506_11379/Defs.lean`](Papers/arxiv_2506_11379/Defs.lean) | Definitions 2.1–2.4, 3.5, 3.12; Lemmas 2.5–2.6; Theorems 2.7 and 3.1; $\ell^p$ extended-real objective and orthonormal synthesis bridges |
| [`Papers/arxiv_2506_11379/SoftThresholding.lean`](Papers/arxiv_2506_11379/SoftThresholding.lean) | Definition 3.2, singular-value rescaling, Lemma 3.7 ($1$-Lipschitz property), and 1D $\ell^1$ quadratic growth |
| [`Papers/arxiv_2506_11379/L1Regularization.lean`](Papers/arxiv_2506_11379/L1Regularization.lean) | Section 3.1: `l1SvdOp`, Algorithm 1 (`l1SvdOp_fintype`), Theorem 3.3, Remark 3.4, Theorems 3.6, 3.8, and 3.9 (`l1SvdOp_noisy_rate_adjoint_l43`, `l1SvdOp_noisy_rate_gram_l1`, `l1SvdOp_noisy_rate_sparse`) |
| [`Papers/arxiv_2506_11379/HalfThresholding.lean`](Papers/arxiv_2506_11379/HalfThresholding.lean) | Definition 3.11, `globalHalfCutoff`/`globalHalfThreshold`, Cartan cubic root identity, and $\alpha \to 0^+$ asymptotics |
| [`Papers/arxiv_2506_11379/HalfThresholdingOptimality.lean`](Papers/arxiv_2506_11379/HalfThresholdingOptimality.lean) | 1D $\ell^{1/2}$ local and strict local optimality, transition-region suboptimality, and global optimality away from the jump boundary |
| [`Papers/arxiv_2506_11379/LHalfRegularization.lean`](Papers/arxiv_2506_11379/LHalfRegularization.lean) | Section 3.2: `lHalfSvdOp`, `globalLHalfSvdOp`, Algorithm 2 (`lHalfSvdOp_fintype`), Theorems 3.13 and 3.14 |
| [`Papers/arxiv_2506_11379/Counterexamples.lean`](Papers/arxiv_2506_11379/Counterexamples.lean) | Joint non-vacuity witnesses on infinite-rank $\ell^2(\mathbb{N}, \mathbb{R})$ diagonal operators and compiling counterexamples for all eight source statement discrepancies |
| `## Formalization Notes` | Formalization notes on Section 2 and Section 3 statement discrepancies and amended Lean theorems |

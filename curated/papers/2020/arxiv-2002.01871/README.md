# Formalization of `arXiv:2002.01871v1`

Lean 4 formalization of Aliyu Muhammed Awwal, Poom Kumam, and Hassan Mohammad, *Iterative algorithm with structured diagonal Hessian approximation for solving nonlinear least squares problems* (`arXiv:2002.01871v1`).

## Formalization Notes

Formalization notes identified in the compiled LaTeX source `nlspaper1.tex` (`arXiv:2002.01871v1`, which uses `\numberwithin{equation}{section}`) of Aliyu Muhammed Awwal, Poom Kumam, and Hassan Mohammad, *Iterative algorithm with structured diagonal Hessian approximation for solving nonlinear least squares problems* (2020):

### 1. Omitted Minus Sign in Search-Direction Formula (`nlspaper1.tex:351`, Eq. (2.20))

- **Compiled text**: Section 2.2 states earlier (`nlspaper1.tex:311`) that the search direction solves $H_k d_k = -g_k$, and the proof of Lemma 3.1 (`nlspaper1.tex:481`) uses $g_k^T d_k = -g_k^T H_k^{-1} g_k$, but Eq. (2.20) (`nlspaper1.tex:351`) prints
  $$d_k = H_k^{-1} g_k.$$
- **Why the literal formula fails**: Since $H_k = \operatorname{diag}(h_k^1, \dots, h_k^n)$ has entries $h_k^i \in [l, u] \subset (0, \infty)$, $H_k^{-1}$ is symmetric positive definite. Whenever $g_k \neq 0$, $d_k^{\mathrm{lit}} = H_k^{-1} g_k$ satisfies $g_k^T d_k^{\mathrm{lit}} = g_k^T H_k^{-1} g_k \ge \frac{1}{u} \|g_k\|^2 > 0$, making $d_k^{\mathrm{lit}}$ a strict ascent direction and falsifying Lemma 3.1 ($g_k^T d_k \le -m_1 \|g_k\|^2$ with $m_1 > 0$) as well as termination of the Armijo backtracking line search (Step 3).
- **Formal counterexample and repair**: On the overdetermined nonlinear least-squares instance `witnessProblem` ($F(x_0, x_1) = (x_0 - 1, x_1 - 1, x_0^2 + x_1^2 + 1)^T$, $x_0 = (0, 0)^T$, $H_0 = I$, $g_0 = (-1, -1)^T$), `erratum_eq23_literal_ascent` and `erratum_eq23_literal_armijo_fails` (`Papers/arxiv_2002_01871/Examples.lean`) prove $\langle g_0, d_0^{\mathrm{lit}} \rangle = 2 > 0$ and $f(x_0) + \theta \alpha \langle g_0, d_0^{\mathrm{lit}} \rangle < f(x_0 + \alpha d_0^{\mathrm{lit}})$ for all $\alpha > 0$ and $\theta < 1$. `asdhDirection` (`Papers/arxiv_2002_01871/Defs.lean`) uses the amended formula $d_k = -H_k^{-1} g_k$ matching $H_k d_k = -g_k$.

### 2. Lower Summation Index in Average Objective (`nlspaper1.tex:378`, Eq. (2.23))

- **Compiled text**: Remark A(iii) (`nlspaper1.tex:376–379`) and Lemma 3.2 (`nlspaper1.tex:501–503`) define
  $$\psi_k = \frac{1}{k+1} \sum_{i=1}^k f(x_i)$$
  and state that $P_k = \psi_k$ when $\eta_k = 1$ for all $k$, and $f(x_k) \le P_k \le \psi_k$ for all $k \ge 0$.
- **Why the literal formula fails**: Starting the sum at $i = 1$ omits $f(x_0)$. At $k = 0$, the empty sum gives $\psi_0^{\mathrm{lit}} = 0$, whereas $P_0 = f(x_0) > 0$ whenever $F(x_0) \neq 0$ (and for $\eta_k \equiv 1$, the recursion Eq. (2.22) gives $Q_k = k + 1$ and $P_k = \frac{1}{k+1}\sum_{i=0}^k f(x_i)$).
- **Formal counterexample and repair**: On `witnessProblem` at `witnessX₀ = (0, 0)^T` with $\eta_k \equiv 1$, `erratum_eq26_counterexample` (`Papers/arxiv_2002_01871/Examples.lean`) proves $\psi_0^{\mathrm{lit}} = 0 < 3/2 = P_0$. `avgObj` (`Papers/arxiv_2002_01871/Defs.lean`) uses the repaired lower index $i = 0$ ($\psi_k = \frac{1}{k+1}\sum_{i=0}^k f(x_i)$), under which `repaired_avgObj_witness_zero`, `asdhRun_PQ_of_eta_one` (`Method.lean`), and `asdhRun_obj_le_P_le_avgObj` (`Convergence.lean`) hold for all $k \ge 0$.

## Source & Attribution

- **Title**: *Iterative algorithm with structured diagonal Hessian approximation for solving nonlinear least squares problems*
- **Author(s)**: Aliyu Muhammed Awwal, Poom Kumam, Hassan Mohammad
- **Copyright**: Copyright © 2020 Aliyu Muhammed Awwal, Poom Kumam, Hassan Mohammad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2002.01871v1 (`arXiv:2002.01871v1`); arXiv math.OC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Formalizes the nonlinear least-squares objective, structured gradient and Hessian decomposition (Section 1, Eqs. (1.1)–(1.3)), structured secant Taylor approximation, nonnegative diagonal least-squares projection (Lemma 2.1), sign-matching safeguarding rules, spectral clamping, Zhang–Hager nonmonotone Armijo backtracking, and Algorithm 1 (ASDH) (Section 2, Remark A, Eqs. (2.1)–(2.23)), together with the global convergence analysis under Assumptions A1 and A2 (Section 3, Eqs. (3.1)–(3.6), Lemmas 3.1–3.3, and Theorem 3.4). Section 4 reports MATLAB benchmark tables and performance-profile plots rather than mathematical theorems.
- **Formalization notes**: Two minor formula typos in `nlspaper1.tex` (the omitted minus sign in Eq. (2.20) and the lower summation index $i = 1$ in Eq. (2.23)) are documented with compiling counterexamples and repaired in the formalization; see `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2002_01871/Defs.lean`: `NLSProblem`, `nlsObj`, `nlsJacobian`, `matrixTwoNorm`, `nlsGrad`, `nlsSecondHessian`, `nlsHessian`, `yHat`, `yBar`, `nonnegDiagLS`, `safeguardYHat`, `safeguardYBar`, `asdhDiag`, `asdhHessian`, `asdhDirection`, `ASDHParams`, `ASDHState`, `asdhStepSize`, `asdhRun`, `avgObj`, `levelSet`, and `ASDHAssumptions`.
- `Papers/arxiv_2002_01871/Method.lean`: gradient and Hessian calculus (`hasGradientAt_nlsObj`, `gradient_nlsObj`, `fderiv_nlsGrad`), secant Taylor remainder (`isLittleO_nlsSecondHessian_secant`, `isLittleO_nlsHessian_secant`), Lemma 2.1 (`nonnegDiagLS_nonneg`, `nonnegDiagLS_spec`, `nonnegDiagLS_unique`), safeguarding positivity and spectral confinement (`asdhDiag_mem_Icc`, `asdhRun_h_mem_Icc`, `asdhHessian_mulVec_asdhDirection`), backtracking termination (`exists_asdh_backtrack`, `asdhStepSize_armijo`), and Remark A(i)–(iii) (`asdhRun_P_convex_comb_range`, `asdhRun_PQ_of_eta_zero`, `asdhRun_PQ_of_eta_one`).
- `Papers/arxiv_2002_01871/Convergence.lean`: consequences of Assumptions A1 and A2 (`exists_residual_bound_of_assumptions`, `exists_jacobian_bound_of_assumptions`, `exists_grad_bound_of_assumptions`, `exists_grad_lipschitz_of_assumptions`), Lemma 3.1 (`asdhRun_inner_grad_d_le`, `asdhRun_norm_d_le`, `asdhRun_direction_bounds`), Lemma 3.2 (`asdhRun_P_le_avgObj`, `asdhRun_obj_le_P_le_avgObj`), Lemma 3.3 (`asdhRun_P_antitone`, `asdhRun_obj_le_init`, `asdhRun_mem_levelSet`), uniform step-size floor (`exists_asdhRun_stepSize_lower_bound`), and Theorem 3.4 (`asdhRun_liminf_norm_grad_eq_zero`, `asdhRun_tendsto_norm_grad_eq_zero_of_etaMax_lt_one`, `asdh_global_convergence`).
- `Papers/arxiv_2002_01871/Examples.lean`: overdetermined (`m = 3 > n = 2`) nonzero-residual nonlinear least-squares witness jointly inhabiting `ASDHAssumptions` and `ASDHParams` (`witnessProblem`, `witnessAssumptions`, `witnessParams`, `witness_asdh_global_convergence`), compiling counterexamples for the two formalization notes (`erratum_eq23_literal_ascent`, `erratum_eq23_literal_armijo_fails`, `erratum_eq26_counterexample`), and algorithm component benchmarks.

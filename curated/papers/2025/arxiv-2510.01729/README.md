# Formalization of *Improved $\ell_p$ Regression via Iteratively Reweighted Least Squares*

Lean 4 (`v4.36.0`) formalization of Alina Ene, Ta Duy Nguyen, and Adrian Vladu, *Improved $\ell_{p}$ Regression via Iteratively Reweighted Least Squares* (`arXiv:2510.01729v1`).

## Source & Attribution

- **Title**: *Improved $\ell_{p}$ Regression via Iteratively Reweighted Least Squares*
- **Author(s)**: Alina Ene, Ta Duy Nguyen, Adrian Vladu
- **Copyright**: Copyright © 2025 Alina Ene, Ta Duy Nguyen, Adrian Vladu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.01729 (`arXiv:2510.01729v1`); arXiv cs.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All definitions, algorithms (Algorithms 1–4 and Remark 1.2 for $p = \infty$), invariants, complexity bounds, main theorems (Theorem 1.1 and Theorem 1.2), and appendix results (Appendix A electrical energy properties, Appendix B general regression reduction and Schur-complement solve, Appendix C $1 < q < 2$ reduction and primal recovery, Appendix D–E subsolver/residual proofs, Appendix F concave product lower bound, and Appendix G Bregman iterative refinement) from the compiled TeX of `arXiv:2510.01729v1` are formalized on canonical shared carriers (`Convex.lpNorm`, `Matrix.weightedMinNormSolPinv`, `Matrix.weightedMinEnergy`, `Optimization.lpResidual`).
- **Source repairs**: Five literal statement discrepancies identified during formalization (Lemma B.1, Lemma D.3, Lemma D.4, Lemma E.7, and Corollary G.1's $\eta = 1/(4p)$ parameter) are refuted or witnessed by compiling counterexamples and repaired cleanly so all downstream claims hold, and explicit non-degenerate accuracy-range hypotheses ($0 < \epsilon \le (\sqrt{5}-1)/2$ for Theorem 1.1 and $0 < \epsilon \le 1$ for Theorem 1.2 and Remark 1.2) are stated explicitly; see [Formalization Notes](#formalization-notes).
- **Empirical evaluation**: The MATLAB/CVX experimental benchmarks, runtime tables, and figures (`experiment.tex` and Appendix H `additional_experiment.tex`, including the empirical CVX baseline remark at `experiment.tex:44-49`) are empirical evaluation and are not formalized.

## Module Map

### Reusable `PaperLib` Modules

- [`PaperLib/NumericalAnalysis/LinearAlgebra/WeightedEnergy.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/WeightedEnergy.lean): weighted minimum energy `Matrix.weightedMinEnergy`, weight-sensitivity bound `Matrix.weightedMinEnergy_sub_ge`, and rank-1 Schur-complement reduction (`Matrix.appendRow`, `Matrix.schurAugmentedDir`, `Matrix.schurAugmentedDenom`, `Matrix.weightedMinNormSolPinv_appendRow_eq`).
- [`PaperLib/Optimization/FirstOrder/IterativeRefinement.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/IterativeRefinement.lean): abstract Bregman iterative refinement (`Optimization.iterRefinementStep_le`, `Optimization.iterRefinement_seq_eps_le`), $\ell_p$ Bregman divergence sandwich (`Optimization.lpBregmanSandwich`), and residual model sandwich (`Optimization.lpResidual_le_sub`, `Optimization.sub_le_mul_lpResidual`, `Optimization.lpBregman_model_sandwich`).

### Paper Modules (`Papers.arxiv_2510_01729`)

- [`Defs.lean`](Papers/arxiv_2510_01729/Defs.lean): $\ell_p$ / $\ell_\infty$ vector norms (`lpNormVec`, `lpInfNormVec`), regression attainment (`exists_isMinOn_lpNormVec`, `exists_isMinOn_regLpObj`), electrical energy (`energy`, `energyMinimizer`, `energy_sub_ge`), and `init_norm_range`.
- [`Duality.lean`](Papers/arxiv_2510_01729/Duality.lean): primal-dual formulations (`weak_duality_lp`, `strong_duality_lp`, `weak_duality_reg_lp`, `strong_duality_reg_lp`), concave product bound (`prod_lb_formal`), and `log₂`/Bernoulli helpers.
- [`LowPrecisionSubsolverCore.lean`](Papers/arxiv_2510_01729/LowPrecisionSubsolverCore.lean): Algorithm 2 (`runSubsolver`), `subsolver_invariant`, `subsolver_valid_rule`, `lem_resistance_increase_average_counterexample`, `subsolver_case3`, `lem_bound_t_hi_counterexample`, and `subsolver_bound_t_hi`.
- [`LowPrecisionSubsolver.lean`](Papers/arxiv_2510_01729/LowPrecisionSubsolver.lean): low-scale certificate (`subsolver_t_lo_cert`), `subsolver_bound_t_lo`, `subsolverMaxSteps_le`, and `subsolver_guarantee`.
- [`LowPrecisionInf.lean`](Papers/arxiv_2510_01729/LowPrecisionInf.lean): Remark 1.2 ($p = \infty$, $q = 1$) attainment, weak duality, `runSubsolverInf`, exact $O(1/\epsilon^2 + (n^{1/3}/\epsilon)\log(n/\epsilon))$ complexity (`subsolverInfBound`, `subsolverInfMaxSteps_le`, `subsolverInf_guarantee`), `solveLpInf_guarantee`, and `lpInf_fin3_witness`.
- [`LowPrecision.lean`](Papers/arxiv_2510_01729/LowPrecision.lean): Algorithm 1 (`runLowPrecAlg`), `alg_main_low_guarantee`, Theorem 1.1 (`thm_low_precision`), and `lowPrec_fin3_witness`.
- [`ResidualSolverCore.lean`](Papers/arxiv_2510_01729/ResidualSolverCore.lean): Algorithm 4 (`runResidualSolver`), `residual_l2_part`, `residual_small_p`, `residual_invariant`, `lem_high_case1_counterexample`, `residual_high_case1`, and `residual_high_dual_solution`.
- [`ResidualSolver.lean`](Papers/arxiv_2510_01729/ResidualSolver.lean): `residual_bound_t_hi`, `residual_t_lo_cert`, `residual_bound_t_lo`, `residual_high_subsolver`, `residual_large_p`, `residual_solver_guarantee`, and `residual_schur_solve_eq`.
- [`HighPrecisionCore.lean`](Papers/arxiv_2510_01729/HighPrecisionCore.lean): Algorithm 3 (`runHighPrec`), residual bridges, `highPrec_schur_solve_eq`, subsolver step bounds, and Case 1 / Case 2 contraction bounds.
- [`HighPrecision.lean`](Papers/arxiv_2510_01729/HighPrecision.lean): inductive invariant (`high_prec_invariant`), $n=1$ exactness (`highPrec_n_one_optimal`), Theorem 1.2 (`thm_high_precision`, `thm_high_precision_of_two_le`), and `highPrec_fin3_witness`.
- [`Reductions.lean`](Papers/arxiv_2510_01729/Reductions.lean): Appendix B general regression reduction (`general_reg_approx_reduction`, `general_reg_schur_solve`, `appendix_b_degenerate_N_witness`) and Appendix C $1 < q < 2$ duality, affine reduction, exact primal recovery, and residual correction.
- [`IterativeRefinementCor.lean`](Papers/arxiv_2510_01729/IterativeRefinementCor.lean): Appendix G bridges, $\eta = 1/(4p)$ counterexample/disproof (`cor_iter_refinement_eta_quarter_counterexample`, `not_lpBregman_model_sandwich_eta_quarter`), and repaired Corollary (`appendix_g_lp_iterative_refinement_cor`).

## Source Correspondence

| Source Item (`arXiv:2510.01729v1`) | File & Line | Lean Declaration(s) (`Papers.arxiv_2510_01729`) |
| :--- | :--- | :--- |
| Theorem 1.1 (`thm:low-precision`) | `intro.tex:104-112`, `omitted-proofs.tex:228-236` | `thm_low_precision`, `lowPrec_exponent_identities` |
| Remark 1.2 ($p = \infty$) | `intro.tex:114-117` | `subsolverInf_guarantee`, `solveLpInf_guarantee` |
| Theorem 1.2 (`thm:high-precision`) | `intro.tex:148-158`, `omitted-proofs.tex:442-457` | `thm_high_precision`, `thm_high_precision_of_two_le`, `highPrec_schur_solve_eq` |
| Algorithm 1 (`alg:main-low`) | `low-precision.tex:27-61` | `runLowPrecAlg`, `alg_main_low_guarantee` |
| Algorithm 2 (`Alg:low-precision`) | `low-precision.tex:63-105` | `runSubsolver`, `subsolverMaxSteps` |
| Algorithm 3 (`alg:main-algo`) | `high-precision.tex:14-58` | `runHighPrec`, `highPrecStep`, `highPrecLoop` |
| Algorithm 4 (`Alg:regularized-regression-1`) | `high-precision.tex:60-116` | `runResidualSolver`, `residualLoop` |
| Appendix A (Energy & `lem:energy-inc-basic-1`) | `omitted-proofs.tex:2-29` | `energy`, `energyMinimizer`, `energy_eq_energyMinimizer`, `energy_sub_ge` |
| Appendix B (General reduction & Schur) | `omitted-proofs.tex:32-107` | `general_reg_feas_iff`, `general_reg_minVal_eq`, `general_reg_approx_reduction`, `general_reg_schur_solve` |
| Appendix C ($1 < q < 2$ reduction) | `omitted-proofs.tex:109-168` | `smallP_weak_duality`, `smallP_strong_duality`, `smallP_dual_min_eq`, `smallP_affine_reduction_lpMinVal`, `smallP_exact_primal_recovery`, `smallP_residual_correction` |
| Appendix D (`lem:invariant`, `lem:valid-rule`, `lem:resistance-increase-average`) | `omitted-proofs.tex:186-200` | `subsolver_invariant`, `subsolver_valid_rule`, `lem_resistance_increase_average_counterexample`, `subsolver_case3` |
| Appendix D (`lem:bound-t-hi`, `lem:bound-t-lo`, `lem:final-time`, `lem-t-lo-cert`) | `omitted-proofs.tex:213-226, 315-408` | `lem_bound_t_hi_counterexample`, `subsolver_bound_t_hi`, `subsolver_t_lo_cert`, `subsolver_bound_t_lo`, `subsolver_guarantee` |
| Appendix E (`lem:residual-solver-guarantee`, `lem:small-p`, `lem:large-p`, `lem:l2-part`) | `omitted-proofs.tex:415-497` | `residual_solver_guarantee`, `residual_small_p`, `residual_large_p`, `residual_l2_part` |
| Appendix E (`lem:invariant-1`, `lem:high-case1`, `lem:high-dual-solution`) | `omitted-proofs.tex:527-594` | `residual_invariant`, `lem_high_case1_counterexample`, `residual_high_case1`, `residual_high_dual_solution` |
| Appendix E (`lem:bound-t-hi-1`, `lem-t-lo-cert-1`, `lem:bound-t-lo-1`, `lem:high-subsolver`) | `omitted-proofs.tex:608-735` | `residual_bound_t_hi`, `residual_t_lo_cert`, `residual_bound_t_lo`, `residual_high_subsolver` |
| Appendix E (`lem:high-prec-invariant`) | `omitted-proofs.tex:429-438, 738-807` | `high_prec_invariant`, `highPrec_case1_bound`, `highPrec_case2_bound` |
| Appendix F (`lem:prod-lb-formal`) | `omitted-proofs.tex:811-837` | `prod_lb_formal` |
| Appendix G (`lem:general-iterative-refinement`, `lem:lp-div-sandwich`, Corollary) | `omitted-proofs.tex:847-938` | `appendixG_general_iter_refinement`, `appendixG_lp_div_sandwich`, `cor_iter_refinement_eta_quarter_counterexample`, `not_lpBregman_model_sandwich_eta_quarter`, `appendix_g_lp_iterative_refinement_cor` |

## Formalization Notes

This document records statement discrepancies identified in the compiled LaTeX source of Alina Ene, Ta Duy Nguyen, and Adrian Vladu, *Improved $\ell_p$ Regression via Iteratively Reweighted Least Squares* (`arXiv:2510.01729v1`), together with formal counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and the sharp repaired statements formalized in `Papers.arxiv_2510_01729`.

### 1. High-Scale Iteration Bound in Low-Precision Subsolver (Lemma D.4, `omitted-proofs.tex:213-215`)

- **Compiled statement**: Lemma D.4 states $T_{hi} \le \frac{n}{S^q \epsilon^q}$ for $S = n^{\frac{2}{2q+1}} \epsilon^{-\frac{q-1}{2q+1}}$.
- **Discrepancy**: Because each coordinate $r_i$ is initialized at $n^{-1/q}$, scaling a coordinate by at least $S$ increases $r_i^q$ by $(S^q - 1) r_i^q \ge \frac{S^q - 1}{n}$ rather than $\frac{S^q}{n}$. Moreover, the iteration that causes $\|r^{(t)}\|_q$ to exceed $1/\epsilon$ can be a high-scale step, adding $+1$ to the total count of high-scale steps. Consequently, $T_{hi} \le \frac{n}{S^q \epsilon^q}$ fails when $n$ and $S$ are small.
- **Formal counterexample**: `Papers.arxiv_2510_01729.lem_bound_t_hi_counterexample` (`Papers/arxiv_2510_01729/LowPrecisionSubsolverCore.lean`) instantiates $d = n = 2$, $A = I_2$, $p = 2$ ($q = 2$), $\epsilon = 4/5$, $M = 1$, and $b = (\sqrt{49/(25\sqrt{2})}, \sqrt{179/(100\sqrt{2})})$, showing that Algorithm 2 makes $|T_{hi}| = 2$ high-scale updates while $\frac{2}{S^2 \epsilon^2} < 2$.
- **Repaired formalization**: `Papers.arxiv_2510_01729.subsolver_bound_t_hi` proves that for all $1 < S$, the prefix before $\|r\|_q$ exceeds $1/\epsilon$ satisfies $|T'_{hi}| \le \frac{n}{(S^q - 1)\epsilon^q}$ and $|T_{hi}| \le 1 + \frac{n}{(S^q - 1)\epsilon^q}$, preserving the asymptotic $O(\cdot)$ bound of Lemma D.6 (`subsolverMaxSteps_le`).

### 2. Accuracy Range for Case 3 Dual Certificate (Lemma D.3, `low-precision.tex:154`, `omitted-proofs.tex:199, 294-295`)

- **Compiled statement**: Lemma D.3 concludes $\frac{\mathcal{E}(r^{(T)})}{\|r^{(T)}\|_q} \ge \frac{M^2}{(1+\epsilon)^2}$ via the chain $\ge M^2(1 - \epsilon) \ge \frac{M^2}{(1+\epsilon)^2}$ (`omitted-proofs.tex:294-295`) without imposing an upper bound on $\epsilon$.
- **Discrepancy**: For $\epsilon > 0$, the inequality $1 - \epsilon \ge (1 + \epsilon)^{-2}$ holds if and only if $\epsilon \le \frac{\sqrt{5}-1}{2}$ (it fails for larger $\epsilon$, e.g., at $\epsilon = 1$, where $1 - 1 = 0 < 1/4$), and Algorithm 2 (`runSubsolver`) can return a normalized dual vector $\hat{r}$ violating $\mathcal{E}(\hat{r}) \ge \frac{M^2}{(1+\epsilon)^2}$.
- **Formal counterexamples**:
  - `Papers.arxiv_2510_01729.not_one_sub_ge_inv_one_add_sq_at_one` (`Papers/arxiv_2510_01729/LowPrecisionSubsolverCore.lean`) refutes $(1 - 1) \ge (1 + 1)^{-2}$.
  - `Papers.arxiv_2510_01729.lem_resistance_increase_average_counterexample` (`Papers/arxiv_2510_01729/LowPrecisionSubsolverCore.lean`) constructs the feasible instance $d = 1$, $n = 512$, $p = 9$ ($q = 9/8$), $\epsilon = 1$, $M = 1$, $A = [1, 0, \dots, 0]$, $b = [21/10]$, showing that for every budget $\text{maxSteps} \ge 1$, Algorithm 2 (`runSubsolver`) exits returning `.dual rHat` with $\|rHat\|_q = 1$ and $\mathcal{E}(\hat{r}) < \frac{1}{4} = \frac{M^2}{(1+\epsilon)^2}$.
- **Repaired formalization**: `Papers.arxiv_2510_01729.subsolver_case3` establishes the Case 3 dual lower bound under $0 < \epsilon \le \frac{\sqrt{5}-1}{2}$, which propagates directly to `subsolver_guarantee`, `subsolverInf_guarantee`, and `alg_main_low_guarantee`.

### 3. Case 1 Condition in Regularized Residual Solver (Lemma E.7, `omitted-proofs.tex:552-556`)

- **Compiled statement**: Lemma E.7 writes the hypothesis as $\left\Vert \lVert r \rVert_q^{q-1} \cdot \frac{x^2}{r^{q-1}} \right\Vert_\infty \le 2M$ (`omitted-proofs.tex:554`), whereas Algorithm 4 (`high-precision.tex:90`) and the proof (`omitted-proofs.tex:560`) use $2M^2$.
- **Discrepancy**: Without squaring $M$, the conclusion $\|x\|_{2p} \le 2M$ is false for small $M > 0$.
- **Formal counterexample**: `Papers.arxiv_2510_01729.lem_high_case1_counterexample` (`Papers/arxiv_2510_01729/ResidualSolverCore.lean`) constructs $d = n = 1$, $A = [1]$, $b = [\sqrt{1/5}]$, $p = 2$ ($q = 2$), $r = [1]$, $\theta = [1]$ ($\theta_i > 0$), and $M = 1/10$, satisfying all standing hypotheses and the $\le 2M$ condition ($1/5 \le 1/5$) while $\|x\|_4 = \sqrt{1/5} > 2M$.
- **Repaired formalization**: `Papers.arxiv_2510_01729.residual_high_case1` proves $\|x\|_{2p} \le \sqrt{2} M \le 2M$ and $\langle \theta, x^2 \rangle \le \mathcal{OPT}$ under the Algorithm 4 threshold $\le 2M^2$.

### 4. Iterative Refinement Step Parameter $\eta = \frac{1}{4p}$ (Corollary G.1, `omitted-proofs.tex:903-937`)

- **Compiled statement**: Corollary G.1 (`omitted-proofs.tex:903-905, 930-933`) asserts that $h_f(\Delta f) = 2p^2 \langle f^{p-2}, \Delta f^2 \rangle + p^p \|\Delta f\|_p^p$ satisfies $\frac{1}{\eta} h_f(\eta \Delta f) \le \|f + \Delta f\|_p^p - \|f\|_p^p - \langle p f^{p-1}, \Delta f \rangle$ (written with $+ \langle pf^{p-1}, \Delta f \rangle$ at line 931) for $\eta = \frac{1}{4p}$.
- **Discrepancy**: Substituting $\eta = \frac{1}{4p}$ gives $\frac{1}{\eta} h_f(\eta \Delta f) = \frac{p}{2} \langle f^{p-2}, \Delta f^2 \rangle + 4^{1-p} p \|\Delta f\|_p^p$, whose quadratic coefficient $\frac{p}{2}$ exceeds the lower bound $\frac{p}{8}$ from Lemma G.2 (`omitted-proofs.tex:899`).
- **Formal counterexamples**:
  - `Papers.arxiv_2510_01729.cor_iter_refinement_eta_quarter_counterexample` (`Papers/arxiv_2510_01729/IterativeRefinementCor.lean`) shows at $n = 1$, $p = 2$, $f = [1]$, $\Delta f = [1]$, $\eta = 1/(4p) = 1/8$ that $\frac{1}{\eta} h_f(\eta \Delta f) = \frac{3}{2} > 1$.
  - `Papers.arxiv_2510_01729.not_lpBregman_model_sandwich_eta_quarter` gives the full universal negation under all standing hypotheses ($p \ge 2$, $B^\top f = d$, $B^\top \Delta f = 0$) via $B = [1; -1]$, $d = [0]$, $f = \Delta f = [1, 1]$ (`3 > 2`), paired with the non-degenerate witness `Papers.arxiv_2510_01729.appendix_g_eta_quarter_standing_nonvacuous`.
- **Repaired formalization**: Taking $\eta = \frac{1}{16p}$ (`Optimization.lpBregman_model_sandwich` and `Papers.arxiv_2510_01729.appendixG_lp_model_sandwich`) yields $\frac{1}{\eta} h_f(\eta \Delta f) = \frac{p}{8} \langle f^{p-2}, \Delta f^2 \rangle + \frac{p}{16^{p-1}} \|\Delta f\|_p^p \le \frac{p}{8} \langle f^{p-2}, \Delta f^2 \rangle + \frac{1}{2^{p+1}} \|\Delta f\|_p^p$, proving the $O(\kappa p \ln((\|f_0\|_p^p - \|f^*\|_p^p)/\epsilon))$ Corollary G.1 in `Papers.arxiv_2510_01729.appendix_g_lp_iterative_refinement_cor`.

### 5. Rank-Deficiency Repair in General Regression Schur Solve (Lemma B.1, `omitted-proofs.tex:88-104`)

- **Compiled statement**: Lemma B.1 (`omitted-proofs.tex:88-104`) writes the two-solve Schur-complement formula for $\min_{Ax=b}\langle r, (Nx-v)^2\rangle$ using the pseudoinverse $(N^\top R N)^+$ without a full-column-rank hypothesis on $N$.
- **Discrepancy**: When $N$ is rank-deficient, $(N^\top R N)^+$ can annihilate components in $\ker N$, so the resulting vector $x = (N^\top R N)^+(N^\top R v + A^\top y)$ need not satisfy $Ax = b$.
- **Formal witness**: `Papers.arxiv_2510_01729.appendix_b_degenerate_N_witness` (`Papers/arxiv_2510_01729/Reductions.lean`) instantiates $m = n = s = 1$, $N = 0$, $A = [1]$, $b = [1]$, $v = [0]$, and $r = [1]$, showing that `(Nᵀ R N).pinv = 0` yields `xPinv = 0` with `A *ᵥ xPinv ≠ b`.
- **Repaired formalization**: `Papers.arxiv_2510_01729.general_reg_schur_solve` adds the full-column-rank hypothesis `Function.Injective N.mulVec`, ensuring `generalRegHessian N r = Nᵀ * Matrix.diagonal r * N` is positive definite and invertible (`H.pinv = H⁻¹`) and `A *ᵥ xStar = b` holds unconditionally alongside weighted least-squares optimality.

### 6. Explicit Accuracy Ranges and Exact Remark 1.2 Bound (`intro.tex:104-117, 148-158`)

- **Accuracy-range hypotheses**: Theorems 1.1 and 1.2 and Remark 1.2 in `intro.tex:104-117, 148-158` leave the upper bound on $\epsilon > 0$ implicit, even though the literal logarithmic terms $\log(1/\epsilon)$, $\log(n/\epsilon)$, and $\log(n / \epsilon^{p/(p-2)})$ become non-positive at $n = 1$ when $\epsilon \ge 1$. Accordingly, `thm_high_precision` (`Papers/arxiv_2510_01729/HighPrecision.lean`) and `solveLpInf_guarantee` (`Papers/arxiv_2510_01729/LowPrecisionInf.lean`) state $0 < \epsilon \le 1$, while `thm_low_precision` (`Papers/arxiv_2510_01729/LowPrecision.lean`) states $0 < \epsilon \le \frac{\sqrt{5}-1}{2}$ so that $\log(n / \epsilon^{p/(p-2)}) > \frac{1}{3}$ holds even at $n = 1$ without inserting $\max(2, \cdot)$ into the literal bound.
- **Exact Remark 1.2 ($p = \infty$) bound**: `intro.tex:115` gives the $p = \infty$ subproblem complexity $O\!\left(\frac{1}{\epsilon^2} + \frac{n^{1/3}}{\epsilon}\log\!\left(\frac{n}{\epsilon}\right)\right)$ without a $\log(n/\epsilon)$ factor multiplying $\frac{1}{\epsilon^2}$. `LowPrecisionInf.lean` formalizes this exact expression in `subsolverInfBound`, `subsolverInfMaxSteps_le`, `subsolverInf_guarantee`, and `solveLpInf_guarantee` by using $\sqrt{\gamma_t} - 1 \le \frac{5}{2} n^{1/3} \log \gamma_t$ in `loSetInf_card_le_bound` and handling $n = 1$ separately in `hiSetInf_card_le_bound`.

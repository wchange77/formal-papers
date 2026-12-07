# Formalization of *Interior Point Differential Dynamic Programming* (`arXiv:2004.12710v1`)

## Formalization Notes

The notes below record the discrepancies observed while formalizing Sections 2 and 3 of Andrei Pavlov, Iman Shames, and Chris Manzie, *"Interior Point Differential Dynamic Programming"* (`arXiv:2004.12710v1`, `ms.tex`). All theorem references, equation labels, and line numbers refer to `arXiv:2004.12710v1`. Each entry is backed by compiling Lean counterexamples on concrete `OptimalControlProblem` instances and by amended theorems proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. $C^2$ vs. $C^3$ Regularity in Theorems 2 and 3

- **Source location (`arXiv:2004.12710v1`, `ms.tex`)**: Section 2 (lines 179, 189), Theorem 2 proof (`\eqref{taylor}`, lines 449–469), and Theorem 3 proof (`\eqref{inf:taylor}`, lines 626–648).
- **Note**: Section 2 assumes only twice continuous differentiability ($f, c, q, p \in C^2$). While $f, c \in C^2$ suffice for the quadratic Taylor bounds on $f$ (lines 501–504) and on the complementarity/slackness residuals $r_t, r_t^p, r_t^d$, the stage model coefficient $Q_u^t = \ell_u + f_u^T V_x^{t+1}$ (as well as $Q_x^t$ and $V_x^{t+1}$ across multi-stage backward recursion) already involves first derivatives of $q, c, f$, and $p$. Establishing the quadratic Taylor remainder bound $\|h_t(w, w^\star)\| \le H_t \|w - w^\star\|^2$ in `\eqref{taylor}` (line 462) and `\eqref{inf:taylor}` (line 639) therefore requires $Q_u^t$ (and recursively $Q_x^t, V_x^{t+1}$) to have Lipschitz continuous first derivatives, as provided by $C^3$ regularity ($f, c, q, p \in C^3$). Under $C^2$ regularity alone, $h_t(w, w^\star)$ decays only as $o(\|w - w^\star\|)$ rather than $O(\|w - w^\star\|^2)$, and local quadratic convergence can fail.
- **Lean counterexamples (`Papers/arxiv_2004_12710/RegularityCounterexamples.lean`)**:
  - `phiC2` defines $\phi(u) = \frac{2}{5} u^2 \sqrt{|u|} \in C^2(\mathbb{R}) \setminus C^3(\mathbb{R})$, and `problemC2` is the 1-stage problem ($n = m = l = N = 1$) with $f(x, u) = 0$, $c(x, u) = -1$, $p(x) = 0$, and $q(x, u) = \frac{1}{2} u^2 + \phi(u)$.
  - `counterexample_thm2_requires_C3` proves that `problemC2` satisfies `problemC2.IsC2`, `problemC2.SatisfiesAssumption1 0 0 0 0 0` (at $\mu = 0$), `problemC2.IsStrictPrimalDualFeasible wStar`, `problemC2.feasStationarityMap 1 wStar = 0`, and `problemC2.SatisfiesAssumption2Feas 1 wStar` at $w^\star = (0, 0, 1)$, yet arbitrarily close strictly primal-dual feasible iterates $w$ satisfying `problemC2.SatisfiesAssumption2Feas 1 w` with $w^+ = \mathrm{feasForwardPass}(P, 1, w)$ strictly primal-dual feasible violate $\|w^+ - w^\star\| \le M \|w - w^\star\|^2$ for every $M \ge 0, \varepsilon > 0$ (having $\|w^+ - w^\star\| = \Theta(\|w - w^\star\|^{3/2})$).
  - `counterexample_thm3_requires_C3` establishes the corresponding failure for Theorem 3 (`infeasForwardPass`, with `problemC2.SatisfiesAssumption2Infeas 1 w`) at $w^\star = (0, 0, 1, 1)$.
- **Amended statements (`Papers/arxiv_2004_12710/FeasibleConvergence.lean`, `Papers/arxiv_2004_12710/InfeasibleConvergence.lean`)**:
  - Replace `P.IsC2` with `P.IsC3` (`ContDiff ℝ 3` for $f, c, q, p$) in `feasible_local_quadratic_convergence`, `feasible_local_quadratic_convergence_of_strict`, `feasible_local_quadratic_convergence_l2`, `infeasible_local_quadratic_convergence`, `infeasible_local_quadratic_convergence_of_strict`, and `infeasible_local_quadratic_convergence_l2`.

---

### 2. Omission of Assumption 2 ($\hat Q_{uu}^t(w^\star) \succ 0$) in Theorems 2 and 3

- **Source location (`arXiv:2004.12710v1`, `ms.tex`)**: Assumption 2 (, lines 396–398), Theorem 2 (lines 449–458), and Theorem 3 (lines 626–635).
- **Note**: Neither Theorem 2 nor Theorem 3 explicitly restates Assumption 2 at the stationary point $w^\star$ (unlike Lemma 1 and Lemma 2). Without $\hat Q_{uu}^t(w^\star) \succ 0$, the backward-pass operator $P_t(w)$ need not remain uniformly bounded near $w^\star$, even if `SatisfiesAssumption1` holds at the unperturbed KKT point ($\mu = 0$) and $\hat Q_{uu}^t(w) \succ 0$ holds on all iterates $w \neq w^\star$ in a punctured neighborhood.
- **Lean counterexamples (`Papers/arxiv_2004_12710/ErrataCounterexamples.lean`)**:
  - `problemDegenerate` is the smooth ($C^\infty$) 1-stage problem ($n = m = l = N = 1$) with $f(x, u) = 0$, $c(x, u) = u - 1$, $p(x) = 0$, and $q(x, u) = \frac{1}{2} u^2 - \frac{20}{3} u^3 + 5 u^4$.
  - `counterexample_thm2_requires_assumption2` proves that `problemDegenerate` satisfies `IsC3`, Assumption 1 at $(0, 0, 0, 0)$ ($\mu = 0$), strict primal-dual feasibility at $w^\star = (0, \frac{1}{2}, 2)$, and $F(w^\star, 1) = 0$, while `¬ problemDegenerate.SatisfiesAssumption2Feas 1 wStar` ($\hat Q_{uu}^0(w^\star) = 0$); moreover, for every $M \ge 0$ and $\varepsilon > 0$, there exists a strictly primal-dual feasible iterate $w$ with $\|w - w^\star\| \le \varepsilon$, `(problemDegenerate.feasHatQ 1 w 0).hatQuu.PosDef`, and strictly primal-dual feasible $w^+$, satisfying $\|w^+ - w^\star\| > M \|w - w^\star\|^2$ (iterates converge at best linearly, $u^+ - u^\star \ge \frac{1}{4}(u - u^\star)$).
  - `counterexample_thm3_requires_assumption2` establishes the same failure for Infeasible-IPDDP at $w^\star = (0, \frac{1}{2}, 2, \frac{1}{2})$.
- **Amended statements (`Papers/arxiv_2004_12710/FeasibleConvergence.lean`, `Papers/arxiv_2004_12710/InfeasibleConvergence.lean`)**:
  - Include `(has : P.SatisfiesAssumption2Feas μ wStar)` in Theorem 2 (`feasible_local_quadratic_convergence`, `_of_strict`, `_l2`) and `(has : P.SatisfiesAssumption2Infeas μ wStar)` in Theorem 3 (`infeasible_local_quadratic_convergence`, `_of_strict`, `_l2`).

---

### 3. Strict Contraction Inequality at $w = w^\star$ (and Explicit Trajectory Feasibility) in Theorems 2 and 3

- **Source location (`arXiv:2004.12710v1`, `ms.tex`)**: Theorem 2 (`\eqref{thm1:eq}`, lines 450–456, 512) and Theorem 3 (`\eqref{lem1:eq}`, lines 627–634).
- **Note**: Equations `\eqref{thm1:eq}` and `\eqref{lem1:eq}` state the strict inequality $\|w^+ - w^\star\| < \|w - w^\star\|$ for all strictly feasible $w$ in $\|w - w^\star\| \le \varepsilon$ without guarding $w \neq w^\star$. Because $w^\star$ is a fixed point of the forward pass (`feasForwardPass_fixedPoint_of_stationarity`, `infeasForwardPass_fixedPoint_of_stationarity`) and for $\mu > 0$ is itself strictly primal-dual (respectively, strictly dual) feasible (`isStrictPrimalDualFeasible_of_stationarity`, `isStrictDualFeasible_of_stationarity`), evaluating at $w = w^\star$ yields $\|w^+ - w^\star\| = 0$ and $\|w - w^\star\| = 0$, so $0 < 0$ is false. In addition, the standing "direct shooting" convention of Section 3.B (`ms.tex` line 391, $x_{t+1} = f(x_t, u_t)$ with $x_0 = x_0^\star$) must be carried explicitly when formalizing over unconstrained tuples.
- **Lean counterexamples (`Papers/arxiv_2004_12710/ErrataCounterexamples.lean`)**:
  - `counterexample_thm2_boundary_eq` and `counterexample_thm3_boundary_eq` verify on the non-degenerate nonlinear horizon-2 problem `nonlinearHorizon2Problem` (which satisfies `IsC3`, strict feasibility, $F(w^\star, 1) = 0$, and Assumption 2 at $w^\star$) that choosing $w = w^\star$ satisfies all hypotheses of the unguarded strict contraction claim while `¬ (‖wPlus - wStar‖ < ‖w - wStar‖)`.
- **Amended statements (`Papers/arxiv_2004_12710/FeasibleConvergence.lean`, `Papers/arxiv_2004_12710/InfeasibleConvergence.lean`)**:
  - Guard the strict contraction conclusion by `w ≠ wStar → ‖wPlus - wStar‖ < ‖w - wStar‖` (and require `P.IsDynamicallyFeasible w.x w.u` and `w.x 0 = wStar.x 0`, which hold automatically under `IsStrictPrimalDualFeasible` / `IsStrictDualFeasible` in the `_of_strict` corollaries).

---

### Minor Typographical Note (Not a Formalization note)

- **Corollary 1 proof (`ms.tex` line 624)**: The proof text writes "$r_t^d = c(x_t, u_t) + y_t = 0$" where $r_t^p = c(x_t, u_t) + y_t = 0$ is meant (`primalResidual`). The statement of Corollary 1 itself (`ms.tex` lines 620–622) is mathematically valid as written and formalized in `OptimalControlProblem.infeasible_stationary_isPerturbedKKT`.
- **Assumption 1 strict complementarity (`ms.tex` line 214)**: The text writes $c(x_t^\star, u_t^\star) < s_t^\star$. Under primal-dual feasibility ($c \le 0$, $s \ge 0$), $c_i < s_i$ holds if and only if $c_i$ and $s_i$ are not both zero (`hasStrictComplementarity_iff_not_both_zero`), so the literal inequality is equivalent to standard strict complementarity and requires no change to the statement.

## Source & Attribution

- **Title**: *Interior Point Differential Dynamic Programming*
- **Author(s)**: Andrei Pavlov, Iman Shames, Chris Manzie
- **Copyright**: Copyright © 2020 Andrei Pavlov, Iman Shames, Chris Manzie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2004.12710 (`arXiv:2004.12710v1`); arXiv eess.SY (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This Lean 4 formalization covers the mathematical theory in **Sections 2 and 3 (through Theorem 3)** of `arXiv:2004.12710v1` (`ms.tex`, lines 42–672), including:

- **Section 2**: finite-horizon inequality-constrained optimal control problems (`\eqref{CFTOCP}`), Lagrangian and perturbed KKT system (`\eqref{Lagrange}`, `\eqref{KKT}`), and Assumption 1.
- **Section 3 preamble**: Bellman optimality recursion (`\eqref{nested}`) and primal-dual min-max dynamic programming equivalence (`\eqref{pdnested}`).
- **Sections 3.A–3.B**: Feasible-IPDDP backward and forward passes (`\eqref{dQ}`–`\eqref{newiter}`), Schur-complement equivalence (`\ref{rem:alternative}`), Definition 1, Assumption 2, Lemma 1, Theorem 1, and Theorem 2 (, `\eqref{thm1:eq}`).
- **Sections 3.C–3.D**: Primal-Dual Infeasible-IPDDP backward and forward passes (`\eqref{infeas:sys}`–`\eqref{infeas:iter}`), reduced $2 \times 2$ block equivalence, Definition 2, Lemma 2, Corollary 1, and Theorem 3 (`\eqref{lem1:eq}`).

**Verification status**: Every theorem in `Papers.arxiv_2004_12710` is proved with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

**Notes on scope and formalization notes**: Section 4 (, `ms.tex` lines 673–805: MATLAB numerical simulations for inverted pendulum, car parking, and unicycle obstacle avoidance) and Section 5 (, lines 806–822: prose conclusion) contain no mathematical theorems. Theorems 2 and 3 (`feasible_local_quadratic_convergence`, `infeasible_local_quadratic_convergence`, and their strict-iterate and Euclidean $L^2$ corollaries) incorporate the sharp amended hypotheses documented in `## Formalization Notes` ($C^3$ problem regularity `IsC3`, Assumption 2 at $w^\star$, dynamic feasibility of $w$, and the guard $w \neq w^\star$ on strict contraction), with compiling counterexamples on concrete `OptimalControlProblem` instances establishing necessity of each condition.

## Module Overview

| Module | Mathematical Content | Source Reference (`ms.tex`, `arXiv:2004.12710v1`) |
| --- | --- | --- |
| `Papers.arxiv_2004_12710.Defs` | Matrix/vector primitives, horizon recursions, coordinate Fréchet derivatives, `OptimalControlProblem`, `IsC2`/`IsC3`, `FeasTuple`/`InfeasTuple`, `StageQModel`, backward coefficient records | Lines 173–209, 255–385 |
| `Papers.arxiv_2004_12710.Preliminaries` | Perturbed KKT system (`IsPerturbedKKT`, `IsKKT`), Assumption 1 (`SatisfiesAssumption1`), Bellman & primal-dual equivalence (`optimalValue_eq_bellmanValue`, `bellmanValue_succ_eq_primalDual`, `bellmanValue_succ_eq_sInf_primalDual`), Schur helpers, `feasToEuclidean`, `infeasToEuclidean` | Lines 181–250 |
| `Papers.arxiv_2004_12710.Calculus` | Continuity and Fréchet derivatives of coordinate operators, stage Lagrangian derivative formulas, local matrix invertibility, closed-ball Taylor bounds | Supporting calculus for Sections 3.A–3.D |
| `Papers.arxiv_2004_12710.FeasibleIPDDP` | `IsPrimalDualFeasible`, `IsStrictPrimalDualFeasible`, `feasHatQ`, `feasOperator`, `SatisfiesAssumption2Feas`, Schur symmetry, `feasible_backward_continuity` (Lemma 1), `feasible_stationary_isPerturbedKKT` (Theorem 1), fixed-point lemma | Lines 251–447 |
| `Papers.arxiv_2004_12710.LagrangianBridges` | Exact Fréchet derivative bridges linking `lagrangian` to `IsPerturbedKKT` and `lagrangianQuadForm` (`fderiv_lagrangian_eq`, `isPerturbedKKT_iff_fderiv_lagrangian`, `snd_fderiv_lagrangian_eq_lagrangianQuadForm`), and linking `feasQFun` to `stageQModel` (`partialGrad{X,U}_feasQFun_eq`, `partialHess{XX,XU,UU}_feasQFun_eq`) | Lines 193–218, 261–282 |
| `Papers.arxiv_2004_12710.FeasibleConvergence` | `eventually_posDef_of_symm_of_continuousAt`, `feasible_local_quadratic_convergence`, `feasible_local_quadratic_convergence_of_strict`, `feasible_local_quadratic_convergence_l2` (Theorem 2) | Lines 449–513 |
| `Papers.arxiv_2004_12710.InfeasibleIPDDP` | Residuals (`primalResidual`, `dualResidual`, `infeasElimResidual`), `IsDualFeasible`, `IsStrictDualFeasible`, $3 \times 3$ vs. $2 \times 2$ block equivalence, `SatisfiesAssumption2Infeas`, `infeasible_backward_continuity` (Lemma 2), `infeasible_stationary_isPerturbedKKT` (Corollary 1) | Lines 515–625 |
| `Papers.arxiv_2004_12710.InfeasibleConvergence` | `infeasible_local_quadratic_convergence`, `infeasible_local_quadratic_convergence_of_strict`, `infeasible_local_quadratic_convergence_l2` (Theorem 3) | Lines 626–672 |
| `Papers.arxiv_2004_12710.NonVacuity` | Joint intended-domain non-vacuity witnesses (`nonlinearHorizon2Problem`, `nonvacuous_nonlinear_horizon2`, `nonlinearKKTProblem`, `nonvacuous_assumption1`) | Non-vacuity for Sections 2–3 |
| `Papers.arxiv_2004_12710.RegularityCounterexamples` | $C^2 \setminus C^3$ counterexamples (`problemC2`, `counterexample_thm2_requires_C3`, `counterexample_thm3_requires_C3`) | Lines 179, 189, 449–469, 626–648 |
| `Papers.arxiv_2004_12710.ErrataCounterexamples` | Assumption 2 omission (`problemDegenerate`, `counterexample_thm2_requires_assumption2`, `counterexample_thm3_requires_assumption2`) and boundary fixed-point counterexamples (`counterexample_thm2_boundary_eq`, `counterexample_thm3_boundary_eq`) | Lines 396–398, 449–458, 512, 626–635 |
| `Papers.arxiv_2004_12710` | Root module re-exporting all 11 leaf modules | Sections 2–3 (`arXiv:2004.12710v1`) |

## Key Formalized Results

- **Section 2 (`Preliminaries.lean`, `LagrangianBridges.lean`)**:
  - `OptimalControlProblem.IsPerturbedKKT`, `OptimalControlProblem.IsKKT`, `OptimalControlProblem.IsPerturbedKKT.isOCPFeasible`
  - `OptimalControlProblem.fderiv_lagrangian_eq`, `OptimalControlProblem.isPerturbedKKT_iff_fderiv_lagrangian`, `OptimalControlProblem.snd_fderiv_lagrangian_eq_lagrangianQuadForm`
  - `OptimalControlProblem.HasStrictComplementarity`, `hasStrictComplementarity_iff_not_both_zero`, `OptimalControlProblem.IsCriticalDirection`, `OptimalControlProblem.SatisfiesAssumption1`
- **Bellman & Primal-Dual Recursion (`Preliminaries.lean`)**:
  - `OptimalControlProblem.optimalValue_eq_bellmanValue`
  - `OptimalControlProblem.bellmanValue_succ_eq_primalDual`
  - `OptimalControlProblem.bellmanValue_succ_eq_sInf_primalDual`
- **Feasible-IPDDP (`FeasibleIPDDP.lean`, `LagrangianBridges.lean`, `FeasibleConvergence.lean`)**:
  - `OptimalControlProblem.partialGradX_feasQFun_eq`, `partialGradU_feasQFun_eq`, `partialHessXX_feasQFun_eq`, `partialHessXU_feasQFun_eq`, `partialHessUU_feasQFun_eq`
  - `OptimalControlProblem.feasible_backward_continuity` (Lemma 1)
  - `OptimalControlProblem.feasible_stationary_isPerturbedKKT` (Theorem 1)
  - `OptimalControlProblem.feasible_local_quadratic_convergence`, `feasible_local_quadratic_convergence_of_strict`, `feasible_local_quadratic_convergence_l2` (Theorem 2, amended statement)
- **Infeasible-IPDDP (`InfeasibleIPDDP.lean`, `InfeasibleConvergence.lean`)**:
  - `OptimalControlProblem.infeasSystemMatrix_mulVec_iff_reduced` ($3 \times 3$ to $2 \times 2$ block reduction)
  - `OptimalControlProblem.infeasible_backward_continuity` (Lemma 2)
  - `OptimalControlProblem.infeasible_stationary_isPerturbedKKT` (Corollary 1)
  - `OptimalControlProblem.infeasible_local_quadratic_convergence`, `infeasible_local_quadratic_convergence_of_strict`, `infeasible_local_quadratic_convergence_l2` (Theorem 3, amended statement)
- **Non-Vacuity and Counterexamples (`NonVacuity.lean`, `RegularityCounterexamples.lean`, `ErrataCounterexamples.lean`)**:
  - `nonvacuous_nonlinear_horizon2`, `nonvacuous_assumption1`
  - `counterexample_thm2_requires_C3`, `counterexample_thm3_requires_C3`
  - `counterexample_thm2_requires_assumption2`, `counterexample_thm3_requires_assumption2`
  - `counterexample_thm2_boundary_eq`, `counterexample_thm3_boundary_eq`

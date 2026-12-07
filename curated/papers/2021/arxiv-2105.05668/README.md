# Variable stepsize SDIMSIMs for ordinary differential equations (`arXiv:2105.05668`)

Lean 4 formalization of A. Jalilian, A. Abdi, and G. Hojjati, *"Variable stepsize SDIMSIMs for ordinary differential equations"* (`arXiv:2105.05668`, 2021), verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Variable stepsize SDIMSIMs for ordinary differential equations*
- **Author(s)**: A. Jalilian, A. Abdi, G. Hojjati
- **Copyright**: Copyright © 2021 A. Jalilian, A. Abdi, G. Hojjati (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.05668 (`arXiv:2105.05668`); arXiv math.NA (2021-05-12)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theoretical definitions, propositions, theorems, corollaries, and method verifications in `main.tex` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 & Section 2 (Formulation, Stability, Order Conditions, and LTE)**:
  - Second-derivative autonomous ODE field $g(y) = f'(y) f(y)$, constant-stepsize GLMs and SGLMs (`ConstantSGLM`, `\eqref{GLMs}`, `\eqref{SGLMs}`), and variable-stepsize SDIMSIMs on strictly increasing nonuniform grids (`NonuniformGrid`, `VSSDIMSIM`, `\eqref{vs-SGLMs}`, `\eqref{VS.SGLMs}`), including Kronecker-product equivalence.
  - Unconditional zero-stability on $y' = 0$ for rank-one propagation matrices $V(\sigma) = e v(\sigma)^T$ with $v(\sigma)^T e = 1$ (`HasRankOneV`), propagation matrix $M(z; \sigma)$, and stability characteristic polynomial $p(w, z; \sigma) = \det(wI - M(z; \sigma))$.
  - Vandermonde-Taylor matrices $C(\sigma), K, E = \exp(K), T(\sigma), \widehat{T}(\sigma)$, constant-stepsize correspondence at $\sigma = e$, local discretization defects $d_1(x_{n+1}), d_2(x_{n+1})$, order error vectors $C_\mu(\sigma), \widehat{C}_\mu(\sigma)$, preconsistency ($\sum \beta_l = e$, proved both under injective $U(\sigma)$ and directly under the standing rank-one $V(\sigma)$ assumption via `isPreconsistent_iff_sum_beta_eq_one_of_hasRankOneV`), and consistency.
  - Both directions of `Theorem ` (`thm_OC_sufficient_uniform`, `thm_OC_necessary`), stage/output order propagation (`thm_OC_explicit_stage_output_order`, `thm_OC_stage_output_order_of_small_step`), matrix equivalence `Corollary ` (`VSSDIMSIM.cor_OC_Matrix`), and `Theorem ` (`VSSDIMSIM.thm_LTE`).
- **Section 3 (Explicit VS SDIMSIMs of Orders $p = 1, 2, 3, 4$)**:
  - Order $p = 1$ family, classification of all explicit rank-one order-$1$ methods (`vsSdimsimOrderOneParam_eq_of_satisfiesOrderConditions`), unique determination of $\overline{b} = 499/1000$ from $\mathcal{C}_1 = 10^{-3}$ (`vsSdimsimOrderOneParam_lteCoeff_eq_iff`), concrete method (``), and stability function $R(z) = 1 + z + \overline{b}z^2$.
  - Order $p = 2$ six-parameter family and classification theorem (`vsSdimsimOrderTwoParam_eq_of_satisfiesOrderConditions`, ``), degree bounds for $p_1(z;\sigma), p_0(z;\sigma)$, and concrete Runge–Kutta stable method with $p_0(z;\sigma) \equiv 0$, $p(w,z;\sigma) = w(w - \mathrm{tr}(M))$, and $\mathcal{C}_2 = 10^{-3}$.
  - Order $p = 3$ tableau (``), explicitness, rank-one $V$, algebraic satisfaction of `\eqref{OC.Matrix}` for all $\sigma_{n,1}, \sigma_{n,2}, \sigma_{n,1} + \sigma_{n,2} \ne 0$, and $\mathcal{C}_3 = 10^{-3}$.
  - Order $p = 4$ tableau (``), explicitness, rank-one $V$, algebraic satisfaction of `\eqref{OC.Matrix}` across all admissible $\sigma$, principal error constant $\mathcal{C}_4 = 3791/1620000$, plus compiling counterexamples for both literal readings of the missing sign in $b_{11}(\sigma_n)$ (see `## Formalization Notes` below).
- **Section 4 (Numerical Experiment Formulations and Joint Witnesses)**:
  - The rapidly varying stepsize rescaling pattern `rescaledNonuniformGrid`, empirical order estimator `observedOrderOfConvergence`, linear test ODE `\eqref{eq:lin}` with exact analytical solution verification and $g = f'f$, Brusselator ODE `\eqref{eq:bruss}` smoothness, and $2N$-dimensional diffused Brusselator method-of-lines ODE `\eqref{eq:SBRUSS}` smoothness, together with uniform non-vacuity witnesses (`vsSdimsimOrderTwo_explicit_propagation_witness`, `vsSdimsimOrderFour_uniform_LTE_witness`, implicit `implicitOrderOne_smallStep_witness`) and joint domain inhabitation lemmas for the Section 2 theorems.
  - *Out-of-scope numerical experiment artifacts*: floating-point solver trajectories, MATLAB `ode45` reference comparisons, stability-region sketches, and global-error tables (`Tab:eq:lin2`–`Tab:eq:Sbruss2`) are empirical floating-point computations rather than mathematical theorems and are not simulated in floating-point arithmetic.

## Module Map

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2105_05668.lean](Papers/arxiv_2105_05668/) | Root module re-exporting the entire formalization |
| [Defs.lean](Papers/arxiv_2105_05668/Defs.lean) | `secondDerivVectorField`, `ConstantSGLM`, `NonuniformGrid`, `VSSDIMSIM`, `HasRankOneV`, `propagationMatrix`, `stabilityCharPoly` |
| [TaylorMatrices.lean](Papers/arxiv_2105_05668/TaylorMatrices.lean) | Taylor matrices $C, K, E, T, \widehat{T}$, `\eqref{OC.SGLMs}`, `\eqref{OC.Matrix}`, `stageDefect`, `outputDefect` |
| [OrderErrorVecs.lean](Papers/arxiv_2105_05668/OrderErrorVecs.lean) | `stageOrderErrorVec`, `outputOrderErrorVec`, preconsistency/consistency, `cor_OC_Matrix`, `lteCoeff` |
| [TaylorExpansions.lean](Papers/arxiv_2105_05668/TaylorExpansions.lean) | Taylor polynomial decompositions and uniform remainder bounds for $h_n d_1$ and $h_n d_2$ |
| [OrderConditions.lean](Papers/arxiv_2105_05668/OrderConditions.lean) | `thm_OC_sufficient_uniform`, stage/output propagation, `thm_OC_necessary`, `VSSDIMSIM.thm_LTE` |
| [ExplicitMethodsOneTwo.lean](Papers/arxiv_2105_05668/ExplicitMethodsOneTwo.lean) | Order $p = 1$ and $p = 2$ families, classification theorems, RK stability $p_0 \equiv 0$, degree analysis of $p_1$, $\mathcal{C}_1, \mathcal{C}_2$ |
| [ExplicitMethodsThree.lean](Papers/arxiv_2105_05668/ExplicitMethodsThree.lean) | Order $p = 3$ method verification and $\mathcal{C}_3 = 10^{-3}$ |
| [ExplicitMethodsFour.lean](Papers/arxiv_2105_05668/ExplicitMethodsFour.lean) | Order $p = 4$ repaired method, $\mathcal{C}_4 = 3791/1620000$, and $b_{11}$ discrepancy counterexamples |
| [Examples.lean](Papers/arxiv_2105_05668/Examples.lean) | Rescaled grid, Section 4 ODE problems (`\eqref{eq:lin}`, `\eqref{eq:bruss}`, `\eqref{eq:SBRUSS}`), uniform/implicit witnesses, and inhabitation |

## Formalization Notes

- **Missing minus sign in $b_{11}(\sigma_n)$ (``, `main.tex:1134-1137`, `arXiv:2105.05668`)**:
  In the formula for the first-row output coefficient $b_{11}(\sigma_n)$ of the explicit order-$4$ VS SDIMSIM, the compiled TeX prints
  `+\frac94\,\sigma_{n,1}{\sigma_{n,2}}^{2}{\frac{77}{200}}\,\sigma_{n,2}\sigma_{n,3}`,
  omitting the minus sign `-` before `{\frac{77}{200}}\,\sigma_{n,2}\sigma_{n,3}` (compare the matching $-\frac{77}{200}\sigma_{n,2}\sigma_{n,3}$ term in $b_{21}(\sigma_n)$, $b_{31}(\sigma_n)$, and $b_{41}(\sigma_n)$ at `main.tex:1275, 1411, 1545`).
  - *Counterexamples under standard Lean axioms*: At constant stepsize $\sigma = [1, 1, 1]^T$, both literal readings fail `\eqref{OC.Matrix}` (`VSSDIMSIM.SatisfiesOrderConditions 4 1 (fun _ ↦ 1)`) already at order $\mu = 1$, component $i = 0$:
    - `Papers.arxiv_2105_05668.vsSdimsimOrderFourLiteral_not_satisfiesOrderConditions` ([`ExplicitMethodsFour.lean`](Papers/arxiv_2105_05668/ExplicitMethodsFour.lean)): interpreting the missing sign as addition $+\frac{77}{200}\sigma_{n,2}\sigma_{n,3}$ yields residual $1 - 177/100 = -77/100 \ne 0$.
    - `Papers.arxiv_2105_05668.vsSdimsimOrderFourJuxt_not_satisfiesOrderConditions` ([`ExplicitMethodsFour.lean`](Papers/arxiv_2105_05668/ExplicitMethodsFour.lean)): interpreting the juxtaposed tokens as multiplication $\bigl(\frac{9}{4}\sigma_{n,1}\sigma_{n,2}^2\bigr)\bigl(\frac{77}{200}\sigma_{n,2}\sigma_{n,3}\bigr)$ yields residual $1 - 1/800 = 799/800 \ne 0$.
  - *Repair and downstream verification*: Restoring $-\frac{77}{200}\sigma_{n,2}\sigma_{n,3}$ in `vsSdimsimOrderFour` yields full order $p = 4$ and stage order $q = 4$ for every $\sigma = [\sigma_{n,1}, \sigma_{n,2}, \sigma_{n,3}]^T$ with $\sigma_{n,1}, \sigma_{n,2}, \sigma_{n,3}, \sigma_{n,1}+\sigma_{n,2}, \sigma_{n,2}+\sigma_{n,3}, \sigma_{n,1}+\sigma_{n,2}+\sigma_{n,3} \ne 0$ (`Papers.arxiv_2105_05668.vsSdimsimOrderFour_satisfiesOrderConditions`), with constant-stepsize principal error constant $\mathcal{C}_4 = 3791/1620000 \approx 2.34 \times 10^{-3}$ (`Papers.arxiv_2105_05668.vsSdimsimOrderFour_principalErrorConst`).

## Notational and Typesetting Notes

A few purely typographical slips in `main.tex` are handled silently in the Lean statements:

- In Section 2 (`main.tex:305-307`), the displayed zero-stability product contains an extra outer exponent $(\cdots)^n$ and omits the transpose on $v(\sigma_0)$ (`HasRankOneV.orderedProd_eq`, `HasRankOneV.zero_rhs_iter_eq`).
- In `Theorem ` (`main.tex:542, 548`), `main.tex` prints an extra closing parenthesis in $\sigma_{n,1})^{p+1}$ and displays $\widehat{T}_{p+1}$ with $(\rho + 1)$ symbolic entries $\frac{1}{(p+1)!}, 0, \dots, (-1)^{p+1}(\sum_{\nu=1}^{\rho-1}\sigma_{n,\nu})^{p+1}/(p+1)!$ rather than explicitly indexing the row range $0, 1, \dots, \rho$.
- In Subsection 3.4 (`main.tex:933`), the text prints $\mathcal{C}_3 \approx 2 \times 10^{-3}$ when referring to the order-$4$ principal error constant $\mathcal{C}_4 = 3791 / 1620000 \approx 2.34 \times 10^{-3}$ (`vsSdimsimOrderFour_principalErrorConst`).
- In Subsections 3.3 and 3.4, a few polynomial terms omit the step-index $n$ in subscripts (writing $\sigma_1, \sigma_2, \sigma_3$ for $\sigma_{n,1}, \sigma_{n,2}, \sigma_{n,3}$); the formalization uniformly uses `σ 0`, `σ 1`, `σ 2`.

## Verification

Build, lint, and audit under standard Lean axioms:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2105_05668'
```

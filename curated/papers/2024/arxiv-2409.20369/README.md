# Numerical Solutions of Ordinary Differential Equations Using Spline-Integral Operator

Lean 4 formalization of Gustavo H. O. Salgado and João P. R. Romanelli,
*Numerical solutions of ordinary differential equations using Spline-Integral Operator*
(`arXiv:2409.20369v1`, 2024-09-30), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

Notes on mathematical discrepancies identified while formalizing
`manuscript_Spline_integral_operator.tex` (`arXiv:2409.20369v1`,
2024-09-30).

### 1. Fixed-$w$ Hypothesis in Proposition 3.1

- **Source location**: Section 3, Proposition 3.1, lines 389–432 of
  `manuscript_Spline_integral_operator.tex` (`arXiv:2409.20369v1`).
- **Note**: Proposition 3.1 states that if $f(t, y)$, $w$, and $h$ satisfy the hypotheses of
  Theorem 2.2 and $y$ has $m + 1$ continuous derivatives, then
  $|G_h(w) - y(t_0 + h)|$ is $\mathcal{O}(h^{m+1})$. However, Theorem 2.2 allows an arbitrary
  constant $w \in I = [y_0 - b/3, y_0 + b/3]$ independent of $h$. In the proof,
  $$g_w(t_0 + h) - y(t_0 + h) = \frac{\partial f(t_0, y(t_0))}{\partial y}
    \left(m!\, s_m - y^{(m)}(t_0)\right) \frac{h^{m+1}}{(m+1)!} + \mathcal{O}(h^{m+2}),$$
  the parameter $s_m = (w - T_{m-1}(t_0, t_0 + h)) / h^m$ depends on $h$ and blows up like
  $h^{-m}$ (or $h^{1-m}$ when $w = y_0$ and $m \ge 2$) as $h \to 0$. Consequently, for a fixed
  $w \in I$ independent of $h$, the leading term $m!\, s_m h^{m+1}$ has order $h$ (or $h^2$ when
  $w = y_0$ and $m \ge 2$), rather than $\mathcal{O}(h^{m+1})$. (Similarly, the motivating claim
  for Picard iterates $w_{n+1} = G_h(w_n)$, $n > 0$, at line 386 requires $n \ge m$ for
  $\mathcal{O}(h^{m+1})$ and $n \ge m + 1$ for $\mathcal{O}(h^{m+2})$, as proved in
  `iterate_sioOperator_sub_isBigO` in `OrderAnalysis.lean`. Note that Corollary 3.2 at the fixed
  point $\tilde{w}(h)$ is unaffected because $\tilde{w}(h) - y(t_0 + h) = \mathcal{O}(h^m)$
  automatically.)
- **Formal counterexamples**: `Examples.lean` (`exp_ivp_contraction_hypotheses`,
  `sioOperator_exp_m2_one`, `sioOperator_exp_m1_two`, `not_isBigO_sioOperator_fixed_w_m2`,
  `not_isBigO_sioOperator_fixed_w_m1`) proves on the smooth exponential IVP $y' = y$, $y(0) = 1$
  on $\mathcal{R} = [-1, 1] \times [-2, 4]$ (satisfying every contraction hypothesis of Theorem 2.2
  with $I = [0, 2]$) that:
  - for $m = 2$ and fixed $w = y_0 = 1 \in I$, $G_h(1) - e^h = -\frac{1}{3}h^2 + \mathcal{O}(h^3)$
    is not $\mathcal{O}(h^3)$ as $h \to 0$;
  - for $m = 1$ and fixed $w = 2 \in I$, $G_h(2) - e^h = \frac{1}{2}h + \mathcal{O}(h^2)$ is not
    $\mathcal{O}(h^2)$ as $h \to 0$.
- **Formalized statement**: `OrderAnalysis.lean` proves `sioOperator_sub_isBigO` and
  `sioOperator_sub_isBigO_of_coeff_isBigO`, showing $|G_h(w(h)) - y(t_0 + h)| = \mathcal{O}(h^{m+1})$
  under the additional assumption $w(h) - y(t_0 + h) = \mathcal{O}(h^m)$ on $\mathcal{N}_{\neq}(0)$
  (equivalently $s_m(h) = \mathcal{O}(1)$ on $\mathcal{N}_{\neq}(0)$).

### 2. Missing $1/k!$ Factor in Eq. (4) (Remark 2.2)

- **Source location**: Section 2, Eq. (4) (inside Remark 2.2), line 212 of
  `manuscript_Spline_integral_operator.tex` (`arXiv:2409.20369v1`).
- **Note**: The second equality in Eq. (4) omits the factorial denominator
  $1/k!$, writing
  $$T_{m-1}(t_0, t) = \sum_{k=0}^{m-1} \frac{1}{k!}\frac{d^k y(t_0)}{dt^k}(t - t_0)^k
    = y(t_0) + \sum_{k=1}^{m-1} \frac{d^{k-1} f(t_0, y(t_0))}{dt^{k-1}}(t - t_0)^k,$$
  whereas the first expression and Eq. (2) carry $1/k!$. For $m \ge 3$ and
  $y''(t_0) \neq 0$ (e.g., $y' = y, y(0) = 1$ with $m = 3$ at $t = 1$), the second expression gives
  $1 + 1 + 1 = 3 \neq \frac{5}{2} = T_2(0, 1)$.
- **Formal counterexample and repair**: `Examples.lean` (`taylor_m_sub_one_rhs_ne_sioTaylorPoly`)
  exhibits the $y' = y, y(0) = 1, m = 3, t = 1$ discrepancy, and `SplineOperator.lean` defines
  `sioTaylorPoly` with the factor $(k!)^{-1}$ (verified against Mathlib's `taylorWithinEval` in
  `sioTaylorPoly_eq_taylorWithinEval`).

## Source & Attribution

- **Title**: *Numerical solutions of ordinary differential equations using Spline-Integral Operator*
- **Author(s)**: Gustavo H. O. Salgado, João P. R. Romanelli
- **Copyright**: Copyright © 2024 Gustavo H. O. Salgado, João P. R. Romanelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.20369 (`arXiv:2409.20369v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Formalizes the core mathematical theory across Sections 1–5 of `arXiv:2409.20369v1` (source file
  `manuscript_Spline_integral_operator.tex`) in Lean with standard
  axioms.
- **Section 3 correction**: Proposition 3.1 is formalized in its sharp
  amended form requiring $w(h) - y(t_0 + h) = \mathcal{O}(h^m)$ (equivalently
  $s_m(h) = \mathcal{O}(1)$) as $h \to 0$, together with compiling counterexamples to the unguarded
  fixed-$w$ formulation in `Examples.lean` and `## Formalization Notes`.
- **Unformalized numerical experiments**: Numerical stability-region plots in Figures 1–2
  ($m \in \{2, \dots, 7\}$) and multi-step floating-point / order-5 Gauss-quadrature tables in
  Section 5 Tables 1–3 (beyond Example 1's single-step $h = 0.1$ fixed-point computation) are
  outside the scope of this formalization.

## Module Overview

| Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 1–2 | `Papers/arxiv_2409_20369/SplineOperator.lean` | `ivpRectangle`, `IsIVPSolutionOn`, `eq_add_integral_of_isIVPSolutionOn` (Eq. (5)), `sioTaylorPoly`, `sioCoeff`, `sioSpline` (Eqs. (2)–(4)), `exists_step_weight_mem_ivpRectangle` (Proposition 2.1), `sioOperator` (Eq. (7)), `sioOperator_mapsTo_interval`, `contractingWith_sioOperator`, `existsUnique_fixedPoint_sioOperator` (Theorem 2.2), `norm_iterate_sioOperator_sub_fixedPoint_le` |
| Section 3 | `Papers/arxiv_2409_20369/OrderAnalysis.lean` | `sioAuxFun`, `iteratedDeriv_sioSpline_self_lt`, `iteratedDeriv_sioSpline_self_eq`, `iteratedDeriv_sioAuxFun_self_le`, `iteratedDeriv_sioAuxFun_self_succ` (Eq. (8)), `sioOperator_sub_isBigO` / `sioOperator_sub_isBigO_of_coeff_isBigO` (repaired Proposition 3.1), `exists_eventually_fixedPoint_sioOperator`, `sioFixedPoint_sub_isBigO` (Corollary 3.2), `iterate_sioOperator_sub_isBigO` |
| Section 4 (and Eqs. (9), (15)) | `Papers/arxiv_2409_20369/Stability.lean` | `sioComplexTaylorPoly`, `sioComplexLinearSpline`, `sioComplexLinearOperator`, `sioComplexLinearOperator_eq`, `sioStabilityNum`, `sioAmplification`, `sioComplexLinearOperator_fixedPoint_eq`, `sioComplexLinearOperator_ne_self_of_denom_eq_zero`, `sioLinearFixedIterate`, `sioLinearStability_orbit_iff`, `sioLinearStability_iff` (Proposition 4.1), `sioAmplification_one_eq`, `sioLinearStability_one_iff`, `isAStableAmplification_sioAmplification_one`, `sioODEJet`, `sioODEJet_eq_iteratedDeriv`, `sioStepOperator`, `IsSIOImplicitOrbit` (Eq. (9)), `sioInnerIter`, `sioPicardRollout` (Eq. (15)), `existsUnique_fixedPoint_sioStepOperator`, `norm_sioInnerIter_sub_fixedPoint_le` |
| Section 5 & Formalization Notes Witnesses | `Papers/arxiv_2409_20369/Examples.lean` | `not_isBigO_sioOperator_fixed_w_m2`, `not_isBigO_sioOperator_fixed_w_m1`, `taylor_m_sub_one_rhs_ne_sioTaylorPoly`, `exp_ivp_contraction_hypotheses`, `example1Sol_isIVPSolutionOn`, `sioOperator_example1`, `example1_fixedPoint_h01_val`, `example1_joint_nonvacuity`, `example1_sioOperator_sub_isBigO`, `example1_iterate_sioOperator_sub_isBigO`, `example1_stepOperator_and_innerIter`, `linear_re_implicitOrbit_example`, `example2Sol_isIVPSolutionOn`, `sioOperator_example2`, `example2_joint_nonvacuity`, `example3Sol_isIVPSolutionOn`, `example3_joint_nonvacuity` |
| Umbrella | `Papers/arxiv_2409_20369.lean` | Re-exports all four modules |

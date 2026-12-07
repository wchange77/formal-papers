# Formalization of *Sub-ODEs Simplify Taylor Series Algorithms for Ordinary Differential Equations* (`arXiv:2503.21078v1`)

Lean 4 formalization of Nedialko S. Nedialkov and John D. Pryce, *"Sub-ODEs Simplify Taylor Series
Algorithms for Ordinary Differential Equations"*, `arXiv:2503.21078v1`
(https://arxiv.org/abs/2503.21078; DOI: https://doi.org/10.1137/24m1716161; *SIAM Journal on
Scientific Computing*, 2025).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of
Nedialko S. Nedialkov and John D. Pryce, *"Sub-ODEs Simplify Taylor Series Algorithms for Ordinary
Differential Equations"*, `arXiv:2503.21078v1` (`TaylorSeries.tex`,
DOI `https://doi.org/10.1137/24m1716161`), together with the corresponding Lean 4 counterexamples
and amended formulations proved under standard Lean axioms in `namespace Papers.arxiv_2503_21078`.

1. **Section 2.4, Example 3(iii) (`TaylorSeries.tex`, line 817, `arXiv:2503.21078v1`) — Sign swap
   in the general solution of the `(\cos, \sin)` sub-ODE.**
   - *Compiled text*: For the coupled `(\cos, \sin)` sub-ODE from Example 1 (line 608),
     $\mathrm{d}v_1/\mathrm{d}u = -v_2$ and $\mathrm{d}v_2/\mathrm{d}u = v_1$, line 817
     writes the general solution as
     $v(u) = [A \cos u + B \sin u,\; -A \sin u + B \cos u]^T$ and states on line 818 that
     $(A, B) = (1, 0)$ recovers $[\cos u,\; \sin u]^T$.
   - *Discrepancy*: Differentiating $[A \cos u + B \sin u,\; -A \sin u + B \cos u]^T$ gives
     $v_1' = v_2$ and $v_2' = -v_1$, and setting $(A, B) = (1, 0)$ gives $[\cos u,\; -\sin u]^T$.
   - *Counterexample and repair*: Disproved for every $(A, B) \neq (0, 0)$ in
     `Papers.arxiv_2503_21078.not_isSubODEGenerator_printed_csFamily` (`SubODEExamples.lean`), and
     repaired to $[A \cos u - B \sin u,\; A \sin u + B \cos u]^T$ in
     `Papers.arxiv_2503_21078.csSubODEFamily` and
     `Papers.arxiv_2503_21078.isSubODEGenerator_csSubODEFamily`.

2. **Section 3.4, Proof of Theorem 3.5(ii) (`TaylorSeries.tex`, line 1309, `arXiv:2503.21078v1`) —
   Unadjusted offsets of $\Sigma^*$ need not remain feasible for $\bar{\Sigma}$ when $m \ge 2$.**
   - *Compiled text*: After comparing the signature matrices $\Sigma^*$ (obtained by differentiating
     the $m$ algebraic equations $v_a - g_a(u) = 0$) and $\bar{\Sigma}$ (obtained by inserting the
     $m$-component coupled sub-ODE $v_a' - h_a(u, v) u' = 0$) in the displayed signature-matrix
     clips of Section 3.4, line 1309 states: *"A set of valid offsets $(c, d)$ for $\Sigma^*$ is
     also valid for $\bar{\Sigma}$."*
   - *Discrepancy*: While Theorem 3.5(ii) itself holds for every $m \ge 1$, when $m \ge 2$ the
     matrix $\bar{\Sigma}$ contains off-diagonal entries $\bar{\Sigma}_{a, v_b} = 0$ ($a \neq b$)
     where $\Sigma^*_{a, v_b} = -\infty$. Valid normalized offsets (and even canonical offsets) of
     $\Sigma^*$ can satisfy $d_{v_b} - c_a < 0 = \bar{\Sigma}_{a, v_b}$, violating offset
     feasibility for $\bar{\Sigma}$.
   - *Counterexample and repair*: Disproved on an $S$-amenable `Fin 3` $(\cos, \sin)$ DAE ($m = 2$)
     and a companion canonical-offset signature matrix in
     `Papers.arxiv_2503_21078.not_isFeasibleOffsets_insertSubODESig_of_diffMultiSig`
     (`SubODEInsertionExamples.lean`). Repaired via the explicit offset adjustment
     `Papers.arxiv_2503_21078.adjustSubODEOffsets` and
     `Papers.arxiv_2503_21078.isTightOffsets_adjustSubODEOffsets`, proving Theorem 3.5(ii) in full
     generality in `Papers.arxiv_2503_21078.isSAmenableAt_insertSubODEDAE`
     (`SubODEInsertionAmenability.lean`).

3. **Section 4.1, Example 5 (`TaylorSeries.tex`, line 1484, `arXiv:2503.21078v1`) — Entry
   $\Sigma_{1,1}$ in the displayed $3 \times 3$ signature matrix.**
   - *Compiled text*: For the 3-equation system $x' = \hat{x}$, $u = -x$, $\hat{x}' = \hat{x} u'$
     with offsets $c = (0, 1, 0)$ and $d = (1, 1, 1)$, line 1484 prints the first row of $\Sigma$ as
     `[0, -\infty, 0]` rather than `[1, -\infty, 0]`.
   - *Discrepancy*: Because row 1 is $x' - \hat{x} = 0$, the variable $x$ appears at derivative
     order $1$, so $\Sigma_{1,1} = 1$; with $\Sigma_{1,1} = 0$, $\Sigma$ neither bounds the
     derivative orders of the DAE nor admits $(c, d) = ((0, 1, 0), (1, 1, 1))$ as valid offsets
     (its structural value would be $1$ rather than $2$).
   - *Counterexample and repair*: Disproved in
     `Papers.arxiv_2503_21078.not_hasSignatureBound_and_not_isTightOffsets_example42PrintedSig`
     (`CodeListImplicitODE.lean`), and proved for the true signature matrix
     `codeListSig example42CodeList` in `Papers.arxiv_2503_21078.example42CodeList_properties`.

4. **Section 4.1, Corollary 4.2 (`TaylorSeries.tex`, lines 1510–1518, `arXiv:2503.21078v1`) —
   Converse direction for chained sub-ODE occurrences.**
   - *Compiled text*: Corollary 4.2 states that inserting sub-ODEs into an ODE yields an implicit
     ODE (having valid offsets with all $c_i = 0$) *if and only if* the scalar input $u$ to each
     sub-ODE occurrence is one of the state variables.
   - *Discrepancy*: Sufficiency (`"if"`) holds, but necessity (`"only if"`) does not hold when one
     sub-ODE takes the output of an earlier sub-ODE as its input without passing through an ordinary
     algebraic equation. For instance, the sound 4-variable code-list for $x_0' = \exp(\exp(x_0))$
     ($x_1 = t$, $x_2 = \exp(x_0)$ via $x_2' = x_2 x_0'$, $x_3 = \exp(x_2)$ via $x_3' = x_3 x_2'$,
     $x_0' = x_3$) has sub-ODE input $u = x_2$ (not a state variable), yet $c = (0, 0, 0, 0)$ and
     $d = (1, 0, 1, 1)$ are canonical valid offsets with unit Jacobian determinant.
   - *Counterexample and repair*: Disproved in
     `Papers.arxiv_2503_21078.chainedExpCodeList_counterexample` (`CodeListImplicitODE.lean`), and
     repaired to the exact necessary and sufficient condition (every sub-ODE input is either a state
     variable or another sub-ODE variable) in
     `Papers.arxiv_2503_21078.exists_isTightOffsets_zero_codeListSig_iff`.

5. **Section 4.3 (`TaylorSeries.tex`, line 1600, `arXiv:2503.21078v1`) — Omitted radial factor $r$
   in the prose gravitational potential.**
   - *Compiled text*: Line 1600 defines the gravitational potential energy of the planar
     spring-pendulum in polar coordinates $(r, \theta)$ as $V_{\mathrm{grav}} = -m g \cos \theta$.
   - *Discrepancy*: With $V_{\mathrm{grav}} = -m g \cos \theta$, $\partial L / \partial r$ lacks the
     $+m g \cos \theta$ radial gravity component of the radial Euler–Lagrange equation (line 1603)
     and $\partial L / \partial \theta = -m g \sin \theta$ lacks the factor $r$ of
     $-m g r \sin \theta$ in the angular Euler–Lagrange equation (line 1604). The vertical
     coordinate $-r \cos\theta$ gives $V_{\mathrm{grav}} = -m g r \cos \theta$.
   - *Counterexample and repair*: Disproved for $m, g > 0$ at $r \neq 1$ in
     `Papers.arxiv_2503_21078.deriv_r_springPendLagrangianPrinted_ne` and
     `Papers.arxiv_2503_21078.springPendLagrangianPrinted_forces_ne` (`SpringPendulum.lean`), and
     repaired using $V_{\mathrm{grav}} = -m g r \cos \theta$ (`gravPotential`) in
     `Papers.arxiv_2503_21078.eulerLagrange_springPend_radial_iff` and
     `Papers.arxiv_2503_21078.eulerLagrange_springPend_angular_iff`.

6. **Section 5.1, Problem B (`TaylorSeries.tex`, line 1726, `arXiv:2503.21078v1`) — Exponent
   $3/2$ vs. $3$ in the Newtonian gravitational force denominator.**
   - *Compiled text*: Line 1725–1726 writes
     $F_{ij} = G \frac{m_i m_j}{|p_i - p_j|^2} \mathrm{unit}(p_j - p_i)
     = G \frac{m_i m_j (p_j - p_i)}{|p_i - p_j|^{3/2}}$, where $|x|$ is defined on line 1728 as the
     Euclidean length of $x$ and $\mathrm{unit}(x) = x / |x|$.
   - *Discrepancy*: Substituting $\mathrm{unit}(p_j - p_i) = (p_j - p_i) / |p_i - p_j|$ into
     $G m_i m_j \mathrm{unit}(p_j - p_i) / |p_i - p_j|^2$ gives denominator $|p_i - p_j|^3 =
     (|p_i - p_j|^2)^{3/2}$ rather than $|p_i - p_j|^{3/2}$.
   - *Counterexample and repair*: Disproved on `Fin 7` for $G, m_i, m_j > 0$ at any separation
     $|p_i - p_j| \notin \{0, 1\}$ in
     `Papers.arxiv_2503_21078.pleiadesForcePrinted_ne_pleiadesForce_fin7` (`Benchmarks.lean`), and
     repaired in `Papers.arxiv_2503_21078.pleiadesForce_eq_div_cube` and
     `Papers.arxiv_2503_21078.pleiadesForce_eq_div_sq_rpow`.

7. **Section 5.2, Brusselator (`TaylorSeries.tex`, line 1764, `arXiv:2503.21078v1`) — Grid index
   $-2 i$ vs. state value $-2 u_i$ in the discrete diffusion stencil.**
   - *Compiled text*: Line 1764 writes the semidiscrete Brusselator equation for $u_i$ ($1 \le i \le N$)
     as $\dot{u}_i = 1 + u_i^2 v_i - 4 u_i + \alpha (N + 1)^2 (u_{i-1} - 2 i + u_{i+1})$.
   - *Discrepancy*: The finite-difference second derivative requires $(u_{i-1} - 2 u_i + u_{i+1})$,
     matching $(v_{i-1} - 2 v_i + v_{i+1})$ on line 1765; with $-2 i$ in place of $-2 u_i$, the
     homogeneous steady state $(u_i, v_i) = (1, 3)$ fails to vanish for every grid index $i \ge 2$
     when $\alpha > 0$.
   - *Counterexample and repair*: Disproved in
     `Papers.arxiv_2503_21078.brusselatorUPrinted_steadyState_ne_zero` (`Benchmarks.lean`), and
     repaired via $(u_{i-1} - 2 u_i + u_{i+1})$ in `Papers.arxiv_2503_21078.brusselatorU` and
     `Papers.arxiv_2503_21078.brusselator_steadyState_eq_zero`.

## Source & Attribution

- **Title**: *Sub-ODEs Simplify Taylor Series Algorithms for Ordinary Differential Equations*
- **Author(s)**: Nedialko S. Nedialkov, John D. Pryce
- **Copyright**: Copyright © 2025 Nedialko S. Nedialkov, John D. Pryce (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.21078 (`arXiv:2503.21078v1`); DOI: https://doi.org/10.1137/24m1716161; *SIAM Journal on Scientific Computing*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, corollary, mathematical construction, algorithm, and analytical model in the
compiled source (`TaylorSeries.tex` and its `\input` fragments
`listings.tex`, `cl_example2.tex`, `brussode_20_40_100.tex`, `cl_SpringPendNL.tex`, and
`bibliography.tex`, `arXiv:2503.21078v1`) is formalized inside `namespace Papers.arxiv_2503_21078`
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero**
megatheorems and **zero** conjecture or preprint hypotheses.

In Section 5 (*Numerical Results*), empirical work-precision diagrams (`SpringPendNL.eps`,
`pleiades.eps`, `brussode{20,40,100}.eps`) and MATLAB solver runtime tables (Tables 1–2 and
`brussode_20_40_100.tex`) are experimental benchmark outputs rather than mathematical claims; all
analytical formulas and differential systems in Section 5 — Jorba–Zou tolerance-based order
selection, Barrio's linear stability stepsize law, significant correct digits (`SCD`), the 2D
`n`-body / 7-body Pleiades gravitational system, and the `2 N`-variable 1D finite-difference
Brusselator reaction-diffusion system — are formalized in `Benchmarks.lean`. Seven mathematical
discrepancies in `arXiv:2503.21078v1`, together with compiling counterexamples and sharp repaired
statements, are documented in `## Formalization Notes`.

## Shared `PaperLib` Prerequisites

Paper-independent foundations for Pryce's structural analysis of differential-algebraic equations
and automatic Taylor series recurrences live in `PaperLib/NumericalAnalysis/TimeIntegration/`:

- `PaperLib.NumericalAnalysis.TimeIntegration.SignatureMatrix`: `WithBot ℤ` signature matrices,
  finite and highest-value transversals (`transversalVal`, `sigVal`, `IsHighestValTransversal`),
  LP duality for feasible/tight/normalized/canonical offsets (`IsFeasibleOffsets`, `IsTightOffsets`,
  `normalizeOffsets`, `IsCanonicalOffsets`), structural index (`structuralIndex`), row
  differentiation (`diffRowSig`, `diffMultiSig`), and semi-explicit index-1 block DAEs.
- `PaperLib.NumericalAnalysis.TimeIntegration.JetDAE`: infinite jet prolongations (`jetProlong`),
  local and open-set DAE solutions (`IsJetDAESolutionOn`, `IsJetDAESolutionNear`), derivative-order
  and signature bounds (`HasOrderBound`, `HasSignatureBound`), the `n × n` system Jacobian
  (`systemJacobian`), Lemma A.1 (`isTightOffsets_of_det_systemJacobian_ne_zero`), formal total jet
  differentiation (`totalJetDeriv`, `diffRowDAE`, `diffMultiDAE`) and chain rule, Standard Solution
  Scheme stage equations (`sssStageEquation`), and structural amenability (`IsSAmenableWith`,
  `IsSAmenableAt`), together with structural-vs.-differentiation index separation (`daeCancelledJet`).
- `PaperLib.NumericalAnalysis.TimeIntegration.TaylorRecurrence`: normalized Taylor coefficients
  (`taylorCoeff`), Cauchy-product and division recurrences, and the sub-ODE operator recurrence
  (`taylorDdotStep`, `taylorDdot`) with closed-form recurrences for `exp`, `log`, `rpow`, and
  `(cos, sin)`.

## Paper Module Map (`Papers/arxiv_2503_21078/`)

- [`SubODE.lean`](Papers/arxiv_2503_21078/SubODE.lean): Section 2 sub-ODE generators (`IsSubODEGenerator`), indefinite and
  definite sub-ODE operators (`IsIndefiniteSubODE`, `IsDefiniteSubODE`), chain-rule lifting,
  uniqueness on intervals, basepoint invariance iff `γ` solves the base ODE, and `taylorDdot`
  strict-prefix causality.
- [`SubODEExamples.lean`](Papers/arxiv_2503_21078/SubODEExamples.lean): Section 2 exponential, real-power, and coupled
  `(cos, sin)` sub-ODE families (plus Example 3(iii) printed-sign counterexample) and the
  `x' = exp(-x)` index-1 DAE vs. `x' = exp x` implicit-ODE comparison with explicit Taylor table up
  to order 2.
- [`SubexpressionExtraction.lean`](Papers/arxiv_2503_21078/SubexpressionExtraction.lean): Section 3.2 subexpression
  extraction (`extractIntermDAE`, `extractSubexprDAE`), Lemma 3.1 solution bijection, block
  unit-lower-triangular Jacobian elimination, Theorem 3.2 preservation of `S`-amenability, and
  Remark 4 witness where extraction turns a structurally singular DAE into an `S`-amenable DAE.
- [`DAEDifferentiation.lean`](Papers/arxiv_2503_21078/DAEDifferentiation.lean): Section 3.1 explicit-ODE lifting
  (`odeToJetDAE`), Section 3.3 equation differentiation offset operators (`diffRowOffsets`,
  `diffMultiOffsets`), Lemma 3.3, Theorem 3.4, and Appendix A Remark 6 (`sin x + cos x = 0`
  zero-size Jacobian witness).
- [`SubODEInsertion.lean`](Papers/arxiv_2503_21078/SubODEInsertion.lean): Section 3.4 vector sub-ODE insertion
  (`subODEIndicator`, `diffSubODEDAE`, `insertSubODEDAE`), Theorem 3.5(i) forward solution inclusion
  and Lipschitz converse (without monotonicity assumptions on `u(t)`), and entrywise signature
  matrix bounds (`insertSubODESig`).
- [`SubODEInsertionAmenability.lean`](Papers/arxiv_2503_21078/SubODEInsertionAmenability.lean): Section 3.4 combinatorial
  HVT re-routing (`exists_perm_gt_of_offDiag_insertSubODESig`, `sigVal_insertSubODESig`), explicit
  offset adjustment (`adjustSubODEOffsets`), system Jacobian determinant invariance, and
  Theorem 3.5(ii) (`isSAmenableAt_insertSubODEDAE`).
- [`SubODEInsertionExamples.lean`](Papers/arxiv_2503_21078/SubODEInsertionExamples.lean): Section 3.4 `Fin 3` `(cos, sin)`
  counterexample to unadjusted `m ≥ 2` offsets and Example 4 (`cubeInsertDAE`) non-Lipschitz
  sub-ODE branching with delayed trajectory continuum `delayedCubeTraj`.
- [`CodeListDAE.lean`](Papers/arxiv_2503_21078/CodeListDAE.lean): Sections 2.2 and 4.1 sound scalar-assignment ODE
  code-lists (`ODECodeList`, `IsSoundODECodeList`), forward evaluation (`evalCodeList`), base and
  sub-ODE DAEs (`codeListBaseDAE`, `codeListSubDAE`), normalized offsets, unit lower-triangular
  system Jacobian (`det = 1`), and Theorem 4.1 (`codeList_main_theorem`).
- [`CodeListImplicitODE.lean`](Papers/arxiv_2503_21078/CodeListImplicitODE.lean): Section 4.1 Example 5 (`x' = exp(-x)`
  code-list and printed `(0, 0)` signature entry disproof) and Corollary 4.2 (`chainedExpCodeList`
  counterexample and exact implicit-ODE characterization `exists_isTightOffsets_zero_codeListSig_iff`).
- [`CodeListTaylor.lean`](Papers/arxiv_2503_21078/CodeListTaylor.lean): Section 4.2 Algorithms 4.1 (`k = -1`) and 4.2
  (`k ≥ 0`) equivalence between `sssStageEquation` and Taylor coefficient recurrences, plus bridges
  from `codeListSubDAE` to `insertSubODEDAE` and `IsDefiniteSubODE`.
- [`SpringPendulum.lean`](Papers/arxiv_2503_21078/SpringPendulum.lean): Section 4.3 nonlinear stiffening/softening spring
  potential convexity and asymptotics, polar Lagrangian mechanics (`gravPotential` vs. printed
  `gravPotentialPrinted`), Euler–Lagrange equations, 4-state reduction, and unique downward
  equilibrium `r* < r_0`.
- [`SpringPendulumCodeList.lean`](Papers/arxiv_2503_21078/SpringPendulumCodeList.lean): Appendix B (`cl_SpringPendNL.tex`)
  23-variable spring-pendulum code-list DAE bidirectional solution lift (`springPendCodeListDAE_sol_iff`)
  and `23 × 23` unit lower-triangular `S`-amenability (`isSAmenableAt_springPendCodeListDAE`).
- [`Benchmarks.lean`](Papers/arxiv_2503_21078/Benchmarks.lean): Section 5 `odetsOrder`, `barrioStepsize`,
  `significantCorrectDigits`, 2D `n`-body / 7-body Pleiades gravitational system (`finrank = 28`,
  total force conservation, exponent `3/2` vs. `3` disproof), and 1D finite-difference Brusselator
  system (`finrank = 2 N`, steady state `(1, 3)`, and `-2 i` vs. `-2 u_i` disproof).

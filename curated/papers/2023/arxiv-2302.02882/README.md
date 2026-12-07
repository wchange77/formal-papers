# Jacobian-Free Implicit MDRK Methods for Stiff Systems of ODEs (`arXiv:2302.02882v1`)

## Formalization Notes

Adapted from Jeremy Chouchoulis and Jochen Schütz, *"Jacobian-free implicit MDRK methods for stiff systems of ODEs"*, `arXiv:2302.02882v1` (2023), licensed under CC BY 4.0 (see [README.md](README.md) for full source and license attribution).

---

### 1. Proposition 3 (, Section 3.2, `sec_newton_stability.tex`, lines 1221–1282, `arXiv:2302.02882v1`)

### Source statement and proof step

For the simplified two-variable stiff system
\[
  y_1'(t) = y_2, \qquad y_2'(t) = \alpha y_1 + \frac{g(y_1, y_2)}{\varepsilon},
\]
discretized by the implicit Taylor method of order $r = 2$, Proposition 3 states that if $g : \mathbb{R}^2 \to \mathbb{R}$ and all of its partial derivatives are $\mathcal{O}(1)$ and $\varepsilon \ll \Delta t$, then the Newton Jacobian $F'$ satisfies
\[
  \|F'\|_1 = \mathcal{O}\!\left(\frac{\Delta t^2}{\varepsilon^2}\right)
  \qquad\text{and}\qquad
  \mathrm{cond}_1(F') = \mathcal{O}(\varepsilon^{-1}).
\]
In the proof (`sec_newton_stability.tex`, lines 1258–1281, ), the determinant is expanded as
\[
  \det(F') = 1 + \frac{1}{4}\frac{\Delta t^4}{\varepsilon^3} (Dg)\,g + \mathcal{O}(\varepsilon^{-2}),
  \qquad Dg:= \partial_u g\,\partial_{vv} g - \partial_v g\,\partial_{uv} g,
\]
and the bound $\mathrm{cond}_1(F') = \|F'\|_1 \|\mathrm{adj}(F')\|_1 / |\det(F')| = \mathcal{O}(\varepsilon^{-1})$ is obtained by treating $|\det(F')|^{-1}$ as $\mathcal{O}(\varepsilon^3 / \Delta t^4)$.

### Note

The first conclusion $\|F'\|_1 = \mathcal{O}(\Delta t^2 / \varepsilon^2)$ holds unconditionally under boundedness of $g$ and its partial derivatives up to second order. However, the second conclusion $\mathrm{cond}_1(F') = \mathcal{O}(\varepsilon^{-1})$ requires the non-degeneracy hypothesis
\[
  Dg(u, v) \cdot g(u, v) \neq 0
\]
(or a uniform positive lower bound $|Dg(u, v) \cdot g(u, v)| \ge c > 0$ on the regime of interest) so that the $\mathcal{O}(\varepsilon^{-3})$ term in $\det(F')$ does not vanish identically. As the authors observe immediately afterward in Remark 6 (part 2) (`sec_newton_stability.tex`, lines 1285–1293), when $Dg = 0$ (such as for the Pareschi–Russo problem $g(u, v) = \sin u - v$) the $\varepsilon^{-3}$ determinant term drops out, leaving $\det(F') = \mathcal{O}(\varepsilon^{-2})$ and $\mathrm{cond}_1(F') = \mathcal{O}(\varepsilon^{-2})$ even when $g$ and all of its partial derivatives of every order are globally bounded by $1$.

### Compiling counterexample

In `Papers/arxiv_2302_02882/NewtonConditioning.lean` (`namespace Papers.arxiv_2302_02882`), the smooth stiff nonlinearity
\[
  g(u, v) = \sin v \qquad (\text{`counterexampleSinStiff`})
\]
is proved to be globally $C^\infty$ on $\mathbb{R}^2$ (`contDiff_counterexampleSinStiff`) with every Fréchet derivative of arbitrary order $m \in \mathbb{N}$ bounded globally by $1$ (`norm_iteratedFDeriv_counterexampleSinStiff_le` and `counterexampleSinStiff_partials_bounded`). At $\alpha = 0$, $\Delta t = 1$, and $(u, v) = (0, \pi / 6)$:

- `det_taylor2TwoVarJacobian_counterexampleSinStiff` and `isUnit_taylor2TwoVarJacobian_counterexampleSinStiff` prove that $\det(F') = 1 - \frac{\sqrt{3}}{2\varepsilon} + \frac{1}{4\varepsilon^2} > 0$, so $F'$ is invertible for every $\varepsilon > 0$;
- `l1CondNumber_counterexampleSinStiff_lower_bound` and `l1CondNumber_counterexampleSinStiff_isTheta` prove that $\mathrm{cond}_1(F') = \Theta(\varepsilon^{-2})$ as $\varepsilon \to 0^+$;
- `not_l1CondNumber_counterexampleSinStiff_isBigO_inv` proves $\mathrm{cond}_1(F') \neq \mathcal{O}(\varepsilon^{-1})$ as $\varepsilon \to 0^+$;
- `proposition3_counterexample_fderiv` bundles the smooth uniform derivative bounds, invertibility, and $\mathrm{cond}_1(F') \neq \mathcal{O}(\varepsilon^{-1})$ directly on the Fréchet Jacobian matrix of `taylor2TwoVarSystem`.

### Amended statements and non-vacuity

In `Papers/arxiv_2302_02882/NewtonConditioning.lean`:

- **Unconditional norm bound (Part A)**: `maxColL1Norm_taylor2TwoVarJacobian_le_uniform` and `maxColL1Norm_taylor2TwoVarJacobian_isBigO` prove $\|F'\|_1 = \mathcal{O}(\Delta t^2 / \varepsilon^2)$ without any non-degeneracy assumption on $Dg \cdot g$.
- **Amended condition number bounds (Part B)**: `l1CondNumber_taylor2TwoVarJacobian_isBigO` proves $\mathrm{cond}_1(F') = \mathcal{O}(\varepsilon^{-1})$ as $\varepsilon \to 0^+$ for any fixed $\Delta t \neq 0$ and $(u, v)$ satisfying `twoVarDetFactor g u v * g (u, v) ≠ 0`, and `l1CondNumber_taylor2TwoVarJacobian_uniform` proves the corresponding uniform non-asymptotic bound $\mathrm{cond}_1(F') \le C \varepsilon^{-1}$ under $|Dg(u, v) \cdot g(u, v)| \ge c > 0$ and $0 < \Delta t_0 \le \Delta t \le \Delta t_1$.
- **Joint intended-domain witness**: `vdpStiffTerm_prop3_nonvacuity_witness` instantiates the amended Proposition 3 on the van der Pol nonlinearity $g(y_1, y_2) = (1 - y_1^2) y_2 - y_1$ at $(2, 1)$ with $\alpha = 1, \Delta t = 1$, where $g(2, 1) = -5 \neq 0$ and $Dg(2, 1) = -12 \neq 0$.

## Source & Attribution

- **Title**: *Jacobian-free implicit MDRK methods for stiff systems of ODEs*
- **Author(s)**: Jeremy Chouchoulis, Jochen Schütz
- **Copyright**: Copyright © 2023 Jeremy Chouchoulis, Jochen Schütz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.02882 (`arXiv:2302.02882v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, lemmas, propositions, theorems, analytical
examples, remarks, extended Butcher tableaux (Tables 1–11), and schematic Newton linear-system
dimensions (Figure 1) of `arXiv:2302.02882v1` inside `namespace Papers.arxiv_2302_02882`.

- **Statement discrepancy (`## Formalization Notes`)**: In Proposition 3 (`sec_newton_stability.tex`,
  ), the norm bound `‖F'‖₁ = O(Δt² / ε²)` holds
  unconditionally under boundedness of `g` and its partial derivatives up to second order, whereas
  the condition-number bound `cond₁(F') = O(ε⁻¹)` requires the non-degeneracy condition
  `Dg(u, v) · g(u, v) ≠ 0` (`Dg := ∂_u g ∂_{vv} g - ∂_v g ∂_{uv} g`) so that the leading `ε⁻³`
  term in `det(F')` does not vanish. Both the smooth counterexample `g(u, v) = sin v` (for which
  `Dg = 0` and `cond₁(F') = Θ(ε⁻²)`) and the repaired `O(ε⁻¹)` theorems are proved in
  `NewtonConditioning.lean` and documented in [Formalization Notes](#formalization-notes).
- **Numerical experiments**: Floating-point convergence plots and Newton iteration-count tables in
  Sections 3 and 4 are empirical illustrations rather than mathematical theorems; their underlying
  stiff ODE benchmarks (Pareschi–Russo, van der Pol, `ε`-scaled Dahlquist), empirical stiffness-order
  formulas, and analytical conditioning rates are formalized. In Appendix A Table 11
  (`SSP-I2DRK4-5s`), whose entries are published in 15-digit decimal form, exact diagonal/structural
  properties and `< 10⁻¹⁴` fourth-order quadrature residual bounds are proved directly on the
  printed decimal coefficients.

## Module Overview

### Shared `PaperLib` Foundations

- `PaperLib.NumericalAnalysis.FiniteDifference.CenteredStencilOrder`: `(2p + 1)`-point centered
  Fornberg finite-difference weights, reflection parity, odd-moment superconvergence, and Banach-space
  `O(h^ω)` derivative accuracy with `ω = 2p - 2⌊(k - 1)/2⌋`.
- `PaperLib.NumericalAnalysis.TimeIntegration.ExtendedButcherTableau`: `s`-stage `r`-derivative
  extended Butcher tableaux, explicit/diagonally-implicit/explicit-first-stage classes, local
  closed-ball Banach contraction solvability, two-jet perturbation bounds, Kastlunger–Wanner
  stage-order consistency `B(q) + C(q - 1) ⇒ HasConsistencyOrderOn E q`, and `r`-th order explicit
  and implicit single-stage Taylor tableaux.

### Paper Modules (`Papers/arxiv_2302_02882/`)

- `StiffJets.lean` (Section 1 & Section 2.1): autonomous stiff ODEs `Φ(y) = f(y) + ε⁻¹ g(y)`,
  multilinear Jacobian tensor contractions `jacobianTensor` / `tensorBullet`, Faà di Bruno
  expansions for `y^{(2)}, y^{(3)}, y^{(4)}`, general-order equivalence between recursive
  Lie-derivative jets and Faà di Bruno series composition (Remark 1), and sharp `O(ε⁻ᵏ)` stiff jet
  bounds.
- `ButcherTableaux.lean` (Subsection 2.2 & Appendix A Tables 1–11): structural decoupling properties,
  stiff accuracy, and order/consistency theorems for `explicitTaylorTableau`,
  `implicitTaylorTableau`, all six Hermite–Birkhoff schemes (`hbI2DRK4s2` through `hbI4DRK8s2`), and
  Strong-Stability Preserving schemes (`sspI2DRK3s2` and `sspI2DRK4s5`).
- `ApproximateTaylor.lean` (Subsection 2.1): uniform temporal grid, locally centered index stencils
  (Definition 2), Lemma 1 (`centeredStencil_accuracy_at`, `centeredStencil_accuracy_trajStencilVec`),
  recursive approximate Taylor jets `approxTimeDeriv` and denominator-free `scaledApproxTimeDeriv`,
  linear exactness on continuous linear vector fields, and uniform closed-ball `O(|Δt|^{2p+2})` /
  pointwise `O(Δt^{r-k+1})` Banach-space accuracy bounds.
- `ApproximateMDRK.lean` (Subsections 2.1–2.3): AMDRK schemes (Definition 3), closed-ball stage
  existence/uniqueness, Theorem 2 consistency order `min(2p + 1, q)` (`amdrk_hasConsistencyOrderOn_min`),
  Remark 2 optimal half-width `p = ⌊q / 2⌋`, sharpness counterexamples, concrete instantiations across
  all Taylor/HB/SSP schemes, FSMDRK vs. DIMDRK stage equivalence, Newton stopping criteria, and
  Banach-space quadratic convergence of Newton's method.
- `DirectJacobian.lean` (Section 3.1 & Section 3.2 Example 1): Pareschi–Russo stiff system, mean
  `ℓ¹` condition number and empirical stiffness order `EO_ε`, Direct FSMDRK block Jacobians and
  Remark 4 explicit-first-stage reduction, two-variable implicit Taylor `r = 2` residual, analytical
  Newton Jacobian `F'`, and exact determinant expansion with `O(ε⁻²)` subleading remainder.
- `NewtonConditioning.lean` (Section 3.2 Proposition 3 & Remark 6): unconditional `‖F'‖₁ = O(Δt²/ε²)`
  bound, repaired `cond₁(F') = O(ε⁻¹)` bounds under `Dg · g ≠ 0`, smooth counterexample
  `counterexampleSinStiff` (`cond₁(F') = Θ(ε⁻²)`), and Remark 6 Pareschi–Russo (`Dg = 0`,
  `det(F') = O(ε⁻²)`) and van der Pol (`Dg = 2 y₁ (1 - y₁²)`, non-vacuity witness, and well-prepared
  `det(F') = O(ε⁻²)`) identities.
- `DahlquistTest.lean` (Section 4 intro & Subsection 4.1): recursive derivative dependency operators,
  Exact-Jacobian vs. recursive operators, Example 2 (Part 1) Taylor-3 residual, Direct recursive
  chain rule, `ε`-scaled Dahlquist test equation, linear exactness `A-Direct = EJ-Direct`, and
  Lemma 4 (`Θ(ε⁻ᵏ)` jet and Jacobian scaling).
- `DerSolConditioning.lean` (Subsection 4.2): single-stage DerSol residual and root equivalence,
  Example 2 (Part 2) `4 × 4` Taylor-3 DerSol Jacobian, and sharp Dahlquist conditioning separation
  `cond₁(𝓕'_EJ) = Θ(ε⁻¹)` vs. `cond₁(𝓕'_rec) = Θ(ε⁻²)` (`∉ O(ε⁻¹)`).
- `DerSol.lean` (Subsections 4.2–4.3 & Figure 1): denominator-free scaled `A-DerSol` operators and
  `Φ'`-only Fréchet derivative (`fderiv_aDerSolPsi`), multi-stage `FSMDRK-DerSol` and `A-DerSol`
  residuals, exact root equivalences, `((r + 1) M)²` block-Jacobian `ℓ¹` bounds, and Figure 1
  Newton linear-system dimensions (`M`, `s M`, `(r + 1) M`, `(r + 1) s M`).

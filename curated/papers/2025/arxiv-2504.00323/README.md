# Explicit Runge–Kutta–Chebyshev Methods of Second Order with Monotonic Stability Polynomial

Complete Lean 4 formalization of the mathematical construction, stability theory, Butcher tableau realization, and implementation formulas of Boris Faleichik and Andrew Moisa, *Explicit Runge–Kutta–Chebyshev methods of second order with monotonic stability polynomial* (`arXiv:2504.00323v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor typographical and constant discrepancies observed in `Monotonic-RK.tex` (`arXiv:2504.00323v1`) together with how they are handled in the Lean 4 formalization.

### 1. Local Error Estimator Formula (`Monotonic-RK.tex`, Section 4, Eq. (23), lines 361–368)

- **Source text (`arXiv:2504.00323v1`)**: In Section 4, the authors suppose an embedded first-order method with leading local error term
  $$le = \frac{1}{10} h^2 \frac{d^2 y(x_0)}{dx^2}$$
  (Eq. (22), line 363) and then write the practical local error estimator (Eq. (23), line 367) as
  $$err = \frac{1}{10}\bigl(y_0 - y_1 + f(x_0 + h, y_1)\bigr).$$
- **Note**:
  1. **Missing step-size factor `h` multiplying `f(x_0 + h, y_1)`**: By Taylor expansion of a smooth solution $y$ of $y'(x) = f(x, y(x))$ around $x_0$,
     $$y(x_0 + h) = y_0 + h y'(x_0) + \frac{1}{2} h^2 y''(x_0) + O(h^3), \qquad f(x_0 + h, y_1) = y'(x_0) + h y''(x_0) + O(h^2)$$
     for any second-order approximation $y_1 = y(x_0 + h) + O(h^3)$. Without multiplying $f(x_0 + h, y_1)$ by $h$, the term $f(x_0 + h, y_1)$ has units of $y / x$ rather than $y$ and fails to cancel the $O(h)$ term $-h y'(x_0)$ in $y_0 - y_1$.
  2. **Leading numerical prefactor (`1 / 5` vs. `1 / 10`)**: With the factor $h$ restored,
     $$y_0 - y_1 + h f(x_0 + h, y_1) = \left(-h y'(x_0) - \frac{1}{2} h^2 y''(x_0)\right) + h\bigl(y'(x_0) + h y''(x_0)\bigr) + O(h^3) = \frac{1}{2} h^2 y''(x_0) + O(h^3).$$
     Matching the stated leading local error $le = \frac{1}{10} h^2 y''(x_0)$ of line 363 therefore requires multiplying by $\frac{1}{5}$ rather than $\frac{1}{10}$:
     $$\frac{1}{5}\bigl(y_0 - y_1 + h f(x_0 + h, y_1)\bigr) = \frac{1}{10} h^2 y''(x_0) + O(h^3).$$
- **Counterexample to the literal formula**: Take the scalar ODE $y'(x) = 1$ with $x_0 = 0$, $y_0 = 0$, exact solution $y(x) = x$, and exact second-order step $y_1 = h$ (for any $h > 0$). Here $y''(0) = 0$, so the target leading local error $le = \frac{1}{10} h^2 y''(0)$ is $0$, whereas the literal expression evaluates to
  $$\frac{1}{10}\bigl(0 - h + 1\bigr) = \frac{1 - h}{10} \neq 0 \quad \text{for all } h \neq 1,$$
  and fails to vanish as $h \to 0$. By contrast, the dimensionally consistent estimator $\frac{1}{5}(y_0 - y_1 + h f(x_0 + h, y_1))$ evaluates to $\frac{1}{5}(0 - h + h \cdot 1) = 0$.
- **Lean 4 formalization (`Papers/arxiv-2504.00323/Scheme.lean`)**:
  - `Papers.arxiv_2504_00323.monotonicErrorEstimateLiteral` records the literal printed formula `(1 / 10 : ℝ) • (y₀ - y₁ + f (t₀ + h) y₁)`.
  - `Papers.arxiv_2504_00323.monotonicErrorEstimateCorrected` defines `(1 / 5 : ℝ) • (y₀ - y₁ + h • f (t₀ + h) y₁)`, and `Papers.arxiv_2504_00323.monotonicErrorEstimateCorrected_taylor` proves the exact algebraic identity
    $$\frac{1}{5}\bigl(y_0 - y_1 + h f(t_0 + h, y_1)\bigr) = \frac{1}{10} h^2 y''_0 + \frac{1}{5}\bigl(y_{\mathrm{exact}} - y_1 - r_y + h r_f\bigr).$$

## Source & Attribution

- **Title**: *Explicit Runge-Kutta-Chebyshev methods of second order with monotonic stability polynomial*
- **Author(s)**: Boris Faleichik, Andrew Moisa
- **Copyright**: Copyright © 2025 Boris Faleichik, Andrew Moisa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.00323 (`arXiv:2504.00323v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axiom footprint**: Every definition and theorem in `Papers.arxiv_2504_00323` is proved unconditionally from `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or conditional hypotheses.
- **Canonical carriers**: Chebyshev polynomials `Polynomial.Chebyshev.T` and `Polynomial.Chebyshev.U` from `Mathlib` and explicit Runge–Kutta carriers `ButcherTableau`, `ButcherTableau.IsExplicit`, `ButcherTableau.IsNodeConsistent`, `ButcherTableau.IsOrderOne`, `ButcherTableau.IsOrderTwo`, `ButcherTableau.IsStageSolution`, `ButcherTableau.stageOut`, and `ButcherTableau.stabilityFunction` from `PaperLib`.
- **Numerical benchmarks**: Floating-point numerical tables and C solver runtime benchmarks in Section 5 (`Table 1`, `Table 2`, and `Figures 1–3` of `Monotonic-RK.tex`) are empirical computational outputs rather than theorem statements; the exact closed-form three-stage (`s = 3`) symbolic values corresponding to the first row of `Table 1` (`w₀ = 2^{1/3}`, `w₁ = 2^{-2/3}`, `b_2 = 2^{-5/3}`, `ρ_3 = 2^{2/3} + 2^{5/3}`, `γ_3 = 1/12`, `δ_3 = -1/4`, `C_3 = 1/12`) are formally proved.

## Module Overview

- `Papers/arxiv-2504.00323/Parameters.lean`: Exterior positivity and curvature inequalities for Chebyshev polynomials `T_n(w)` (`w > 1`), existence and uniqueness of the shift parameter `w₀ > 1` solving the nonlinear compatibility equation (`Monotonic-RK.tex`, Eq. (12)) for every `s ≥ 3`, damped Chebyshev weights `b_j = (1 + T_j(w₀))⁻¹`, scaling factor `w_1 = (b_{s-1} T'_{s-1}(w₀))⁻¹`, monotonicity interval length `ρ_s = (1 + w₀) / w_1`, antiderivative coefficients `(α_s, γ_s, δ_s)`, and three-term recurrence coefficients `(μ_j, ν_j, \tilde μ_j)`.
- `Papers/arxiv-2504.00323/StageNodes.lean`: Stage abscissas `c_j` defined via the three-term recurrence (`Monotonic-RK.tex`, Eq. (18)), closed-form identity `c_j = w_1 b_j T'_j(w₀)` for all `j : ℕ`, strict monotonicity `0 = c_0 < c_1 < ... < c_{s-1} = 1`, and exact algebraic closed forms for the three-stage (`s = 3`) method.
- `Papers/arxiv-2504.00323/StabilityPolynomial.lean`: Stability polynomial `R_s(X)` and internal stage polynomials `\tilde R_j(X)`, derivative identity `R'_s(X) = \tilde R_{s-1}(X)`, antiderivative formula `R_s(x) = b_{s-1} ∫_{-ρ_s}^x (1 + T_{s-1}(w₀ + w_1 t)) dt`, boundary and order conditions `R_s(-ρ_s) = 0` and `R_s(0) = R'_s(0) = R''_s(0) = 1` (Eq. (3)), strict monotonicity `R'_s(x) ≥ 0` and positivity `R_s(x) > 0` on `(-ρ_s, 0]` (Eq. (2)), three-term polynomial recurrence (Eq. (14)), internal stability bounds `0 ≤ \tilde R_j(x) < 1` on `[-ρ_s, 0)`, and strict bounds `0 < C_s < 1 / 6` for the stability error constant `C_s = (1 - R'''_s(0)) / 6`.
- `Papers/arxiv-2504.00323/Scheme.lean`: Non-autonomous three-term Runge–Kutta–Chebyshev stage recurrence `monotonicRKStages` and step readout `monotonicRKStep` (Eq. (17)), canonical `(s + 1)`-stage `ButcherTableau (s + 1)` realization `monotonicButcherTableau`, proofs of explicitness, node consistency, first- and second-order Butcher conditions, equivalence of autonomous stage/step evaluation with `ButcherTableau.IsStageSolution` and `ButcherTableau.stageOut`, linear test-equation identities `Y_j = \tilde R_j(h λ) y₀` and `y_1 = R_s(h λ) y₀`, complex stability function identity `(monotonicButcherTableau s).stabilityFunction z = (monotonicStabilityPoly s).eval₂ (algebraMap ℝ ℂ) z`, empirical stage-count fit (Eq. (21)), and Taylor consistency of the local error estimator (Eq. (23)).
- `Papers/arxiv-2504.00323.lean`: Root export module re-exporting all four formalization modules.

## Building

```bash
lake build
```

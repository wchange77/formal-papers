# A $\star$-Product Solver with Spectral Accuracy for Non-Autonomous Ordinary Differential Equations (`arXiv:2209.15533v1`)

## Formalization Notes

All references below are to the compiled LaTeX source `text.tex`
(`arXiv:2209.15533v1`, Stefano Pozza and Niel Van Buggenhout, *"A $\star$-product solver with
spectral accuracy for non-autonomous ordinary differential equations"*).

### 1. Section 2 (Equation (3) and Table 1, `text.tex` lines 113 & 126)

* **Source statement**: Line 113 (repeated in Table 1, line 126) prints the $\star$-product of
  $f(t, s)$ and $g(t, s)$ as
  $$f(t, s) \star g(t, s) := \int_{-1}^1 g(t, \tau)\, f(\tau, t)\, \mathrm{d}\tau,$$
  writing $f(\tau, t)$ (with second argument $t$ instead of $s$) and reversing the factor order
  compared to Section 3.4 (line 287), which writes
  $f(t, s) \star g(t, s) = \int_{-1}^1 f(t, \tau)\, g(\tau, s)\, \mathrm{d}\tau$.
* **Discrepancy witness**: For every pair of causal kernels
  $f(t, s) = \tilde{f}(t)\Theta(t - s)$ and $g(t, s) = \tilde{g}(t)\Theta(t - s)$ in
  $C^\infty_\Theta$, the integrand $g(t, \tau) f(\tau, t) = \tilde{g}(t)\tilde{f}(\tau)\Theta(t - \tau)\Theta(\tau - t)$
  vanishes for all $\tau \neq t$, so the literal integral in line 113 is identically zero
  (`Papers.arxiv_2209_15533.printedStarProd_causalKernel_eq_zero`).
* **Formalized statement**: Using the Volterra convolution order from line 287,
  $(f \star g)(t, s) = \int_{-1}^1 f(t, \tau)\, g(\tau, s)\, \mathrm{d}\tau$
  (`Papers.arxiv_2209_15533.starProd`), causal kernels evaluate to
  $\tilde{f}(t)\bigl(\int_s^t \tilde{g}(\tau)\,\mathrm{d}\tau\bigr)\Theta(t - s)$
  (`Papers.arxiv_2209_15533.starProd_causalKernel_eq`), the $\star$-resolvent series
  $u(t, s) = \Theta(t - s) \star R_\star(f)$ solves the bivariate ODE (Equation (2))
  (`Papers.arxiv_2209_15533.hasDerivAt_bivariateODESol`), and the finite-basis Legendre
  expansion maps $f \star g$ to the matrix product $F_M G_M$
  (`Papers.arxiv_2209_15533.integral_bivariateLegendreApprox_mul`).

### 2. Section 3.3, Lemma 3.2 (`text.tex` lines 245–259)

* **Source statement**: For integers $a, b, c \ge 0$ and $s := (a + b + c)/2$, Lemma 3.2 states
  the triple integral $\mathcal{P}_{a, b, c} := \int_{-1}^1 p_a(\rho) p_b(\rho) p_c(\rho)\,\mathrm{d}\rho$
  of orthonormal Legendre polynomials in the non-vanishing case as
  $$\frac{2(2a + 1)(2b + 1)(2c + 1)}{\sqrt{8}(a + b + c)}
    \binom{2(s - a)}{s - a} \binom{2(s - b)}{s - b} \binom{2(s - c)}{s - c} \binom{2s}{s}^{-1}.$$
* **Discrepancy witnesses**: The prefactor omits the square root over $(2a + 1)(2b + 1)(2c + 1)$
  arising from the $L^2([-1, 1])$ normalization $p_m = \sqrt{(2m + 1)/2}\, P_m$, and writes
  $a + b + c$ instead of $a + b + c + 1$ in the denominator of Adams' triple Legendre integral.
  At $(a, b, c) = (0, 0, 0)$ the printed denominator $a + b + c$ vanishes while
  $\mathcal{P}_{0, 0, 0} = 1 / \sqrt{2}$
  (`Papers.arxiv_2209_15533.printedLegendreTripleFormula_zero_zero_zero_ne`); at
  $(a, b, c) = (1, 1, 0)$ (where $a + b + c = 2 > 0$) the printed expression evaluates to
  $9 / (2\sqrt{2})$ while $\mathcal{P}_{1, 1, 0} = 1 / \sqrt{2}$
  (`Papers.arxiv_2209_15533.printedLegendreTripleFormula_one_one_zero_ne`).
* **Formalized statement**: Proved in `PaperLib.Analysis.OrthogonalPolynomials.LegendreTriple`
  (`Polynomial.orthonormalLegendreTriple_eq` and `Polynomial.orthonormalLegendreTriple_eq_ite_abs_sub`),
  with non-vanishing prefactor
  $$\frac{2\sqrt{(2a + 1)(2b + 1)(2c + 1)}}{\sqrt{8}\,(a + b + c + 1)}.$$

### 3. Section 3.3, Theorem 3.3 (Equation (4), `text.tex` lines 265–267)

* **Source statement**: Theorem 3.3 states the basis coefficients $b_{k, \ell}^{(d)}$ of
  $p_d(t)\Theta(t - s)$ uniformly as
  $$b_{k, \ell}^{(d)} = \frac{1}{\sqrt{2\ell + 1}}
    \left[\frac{1}{\sqrt{2\ell + 3}}\mathcal{P}_{d, k, \ell + 1}
      - \frac{1}{\sqrt{2\ell - 1}}\mathcal{P}_{d, k, \ell - 1}\right],$$
  applying the $\ell > 0$ branch of Lemma 3.1 without separating the $\ell = 0$ identity
  $\int_{-1}^\tau p_0(\rho)\,\mathrm{d}\rho = \frac{1}{\sqrt{3}} p_1(\tau) + p_0(\tau)$ from line 170.
* **Discrepancy witness**: At $(d, k, \ell) = (0, 0, 0)$, omitting the $+\mathcal{P}_{d, k, 0}$
  term gives $(1 / \sqrt{3})\mathcal{P}_{0, 0, 1} = 0$, whereas
  $b_{0, 0}^{(0)} = \int_{-1}^1 p_0(\tau)^2 \left(\int_{-1}^\tau p_0(\rho)\,\mathrm{d}\rho\right)\,\mathrm{d}\tau = 1 / \sqrt{2}$
  (`Papers.arxiv_2209_15533.legendreThetaBasisCoeff_zero_zero_zero`,
  `Papers.arxiv_2209_15533.one_div_sqrt_three_mul_triple_zero_zero_one_ne_basisCoeff`).
* **Formalized statement**: Proved for all $0 < \ell$ in
  `Papers.arxiv_2209_15533.legendreThetaBasisCoeff_of_pos` and for $\ell = 0$ as
  $b_{k, 0}^{(d)} = \frac{1}{\sqrt{3}}\mathcal{P}_{d, k, 1} + \mathcal{P}_{d, k, 0}$ in
  `Papers.arxiv_2209_15533.legendreThetaBasisCoeff_zero`.

## Source & Attribution

- **Title**: *A $\star$-product solver with spectral accuracy for non-autonomous ordinary differential equations*
- **Author(s)**: Stefano Pozza, Niel Van Buggenhout
- **Copyright**: Copyright © 2022 Stefano Pozza, Niel Van Buggenhout (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.15533 (`arXiv:2209.15533v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the analytical and matrix-algebraic results of `arXiv:2209.15533v1`
(`text.tex`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Continuous $\star$-algebra and non-autonomous ODEs (Sections 1–2)**:
   - Scalar and matrix non-autonomous initial value problems (`IsScalarODE`, `IsMatrixODE`),
     exact exponential solution `scalarODESol`, existence and uniqueness on `[-1, 1]`, and the NMR
     skew-Hermitian generator `nmrHamiltonianGenerator`.
   - Causal bivariate kernels `C^\infty_\Theta` (`IsCausalKernel`, `causalKernel`), the Volterra
     $\star$-product (`starProd`), reduction to `∫ τ in s..t`, inductive evaluation of iterated
     $\star$-powers (`heavisideStarPow_eq`, `starPow_causalKernel_eq`), the Volterra Neumann
     resolvent `u(t, s) = Θ(t - s) ⋆ R_⋆(f)` (`bivariateODESol_eq_exp`), verification of the
     bivariate ODE (`hasDerivAt_bivariateODESol`), and recovery of the scalar ODE solution at
     `s = -1` (`bivariateODESol_neg_one_eq_scalarODESol`).
2. **Orthonormal Legendre basis and triple-product coefficients (Section 3.1–3.3)**:
   - Shared library module `PaperLib.Analysis.OrthogonalPolynomials.LegendreTriple` proving
     $L^2([-1, 1])$ orthonormality, Sturm–Liouville uniform bounds `|p_n(x)| ≤ √((2n + 1) / 2)`,
     indefinite shift integrals on `[-1, τ]` (Lemma 3.1), and Adams' triple Legendre product
     formula (`Polynomial.orthonormalLegendreTriple_eq`, repairing Lemma 3.2).
   - Univariate and bivariate orthonormal Legendre expansions, uniform tail error bounds,
     Parseval completeness in $L^2([-1, 1])$, exact basis coefficient matrices `B^{(d)}` for
     `p_d(t) Θ(t - s)` for both `ℓ > 0` and `ℓ = 0` (Theorem 3.3), the tridiagonal Heaviside
     matrix `H_M`, and bandwidth bounds for `B^{(d)}`, `H_M`, `F^{(N)}_M`, and `I_M - F^{(N)}_M`.
3. **Finite-basis matrix algebra and ODE approximation (Sections 3.4 & 4)**:
   - Exact correspondence sending matrix multiplication, addition, and `I_M` to the $\star$-product,
     pointwise sum, and truncated reproducing kernel (`integral_bivariateLegendreApprox_mul`),
     discrete $\star$-resolvent `R(F_M) = (I_M - F_M)⁻¹`, and `U^{(N)}_M = H_M (I_M - F^{(N)}_M)⁻¹`.
   - Discrete linear system `(I_M - F^{(N)}_M) y = p(-1)` and output vector `u^{(N)} = H_M y`,
     truncated approximation `û_L(t)`, tridiagonal prefix accuracy propagation (`L = M - K - 1`),
     uniform `[-1, 1]` error bounds, and exact analytical solutions for the cosine and oscillatory
     NMR test ODEs in Section 4.

Numerical Chebfun FFT interpolation complexity and floating-point diagnostic figures in Section 4
are outside the scope of the theorem statements; all theorem-level discrepancies in the compiled
preprint are documented with Lean counterexamples and amended statements in
`## Formalization Notes`.

## Module Map

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 1 & 2 | `Papers/arxiv_2209_15533/StarAlgebra.lean` | `IsScalarODE`, `scalarODESol`, `starProd`, `heavisideStarPow_eq`, `bivariateODESol_eq_exp`, `hasDerivAt_bivariateODESol`, `bivariateODESol_neg_one_eq_scalarODESol` |
| Section 3.1 (Lemma 3.1) & Section 3.3 (Lemma 3.2) | `PaperLib/Analysis/OrthogonalPolynomials/LegendreTriple.lean` | `Polynomial.orthonormalLegendre`, `Polynomial.integral_orthonormalLegendre_zero`, `Polynomial.integral_orthonormalLegendre_of_pos`, `Polynomial.orthonormalLegendreTriple_eq` |
| Sections 3.1–3.3 (Theorem 3.3) | `Papers/arxiv_2209_15533/LegendreDiscretization.lean` | `legendreFourierCoeff`, `norm_sub_truncatedLegendreSeries_le`, `bivariateLegendreCoeff`, `legendreThetaBasisCoeff_of_pos`, `legendreThetaBasisCoeff_zero`, `heavisideLegendreMatrix`, `isBanded_truncatedCoeffMatrix` |
| Section 3.4 (Table 2) | `Papers/arxiv_2209_15533/MatrixStarAlgebra.lean` | `integral_bivariateLegendreApprox_mul`, `matrixStarResolvent`, `integral_bivariateLegendreApprox_one_sub_mul_resolvent`, `approxODEMatrix` |
| Section 4 | `Papers/arxiv_2209_15533/MatrixApproximation.lean` | `resolventSystemVec_spec`, `approxODESolCoeffVec`, `approxODESolSeries`, `heavisideLegendreMatrix_mulVec_eq_on_prefix_sub`, `norm_sub_approxODESolSeries_le`, `isScalarODE_cosFourTestSol`, `isScalarODE_oscillatoryNMRTestSol` |
| Root export | `Papers/arxiv_2209_15533.lean` | Re-exports all modules in `Papers.arxiv_2209_15533` |

# Estimation-Energy Tradeoff for Scalar Gauss-Markov Signals with Kalman Filtering

Formalization in Lean 4 (`v4.36.0`, under standard Lean axioms) of:

- **Authors**: Ioannis Krikidis and Constantinos Psomas
- **Title**: *Estimation-Energy Tradeoff for Scalar Gauss-Markov Signals with Kalman Filtering*
- **Source**: `arXiv:2110.13458v1` (IEEE Wireless Communications Letters, 2021)

## Source & Attribution

- **Title**: *Estimation-Energy Tradeoff for Scalar Gauss-Markov Signals with Kalman Filtering*
- **Author(s)**: Ioannis Krikidis, Constantinos Psomas
- **Copyright**: Copyright © 2021 Ioannis Krikidis, Constantinos Psomas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.13458 (`arXiv:2110.13458v1`); IEEE Wireless Communications Letters, 2021
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable mathematical definition, derivation, proposition, theorem, and appendix
calculation in `arXiv:2110.13458v1` is formalized and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2110_13458`. No
external axioms or conditional conjecture assumptions are used. All probability distributions and
special functions are stated on canonical library carriers (`ProbabilityTheory.expMeasure`,
`TauCeti.Probability.properComplexGaussianMeasure`, `Real.upperIncompleteGamma`, `Real.besselI`,
and the Mellin–Barnes Meijer G-function `Complex.meijerG`). Section III Monte Carlo plots are
empirical simulations; the analytical monotonicity and limiting properties discussed in Section III
are proved directly.

## Module Structure & Section Mapping

| Source Section (`krikidis_WCL2021-1706.tex`) | Lean Module | Mathematical Content |
| :--- | :--- | :--- |
| Section II-A & Section III (``–``, ``) | `Papers/arxiv_2110_13458/StaticChannel.lean` | Scalar complex Gauss-Markov state evolution, power-splitting observation model, complex Kalman filter recursion, linear MMSE optimality, measure-theoretic sequential MSE tracking, steady-state quadratic fixed-point equation, printed-denominator counterexample, asymptotic MMSE convergence (`n → ∞`), and monotonicity in `n`, `ρ`, and `σ_u^2`. |
| Section II-A & Section III (``, ``, ``, ``) | `Papers/arxiv_2110_13458/StaticEnergy.lean` | Stationary state variance, finite-time and asymptotic state second moments, average harvested energy, the `ρ = 0` identity, and monotonicity of harvested energy in `ρ` and `n`. |
| Section II-B & Appendix A (``, ``, Equations (16)–(20), (34)–(35)) | `Papers/arxiv_2110_13458/RayleighFading.lean` | Rayleigh block-fading channel on `ProbabilityTheory.expMeasure`, sequential fading MMSE recursion, exact conditional CDF `F(c, x)`, CDF bound counterexamples and repaired bounds, small-`a` limits, closed-form mean MMSE `Θ(c)` via `Real.upperIncompleteGamma`, layer-cake bridge to Bochner expectation `∫ ω, M_n ω ∂μ`, mean MMSE sandwich bounds, and measure-theoretic Rayleigh harvested energy. |
| Section II-C & Appendix B (``, ``–``, Equations (21)–(29), (36)–(37)) | `Papers/arxiv_2110_13458/HpaLinearization.lean` | General HPA and SSPA AM/AM and AM/PM transfer characteristics, clipping bounds and saturation recovery, Cartesian decomposition `U(x, y)` and `V(x, y)`, exact global partial derivatives on `ℝ² \ {(0, 0)}`, right-half-plane match and negative-`x_0` sign discrepancy for the printed slope formula, non-holomorphicity of `F_HPA` away from the origin, and the coupled EKF recursion. |
| Section II-C (``, ``, Equations (30)–(33)) | `Papers/arxiv_2110_13458/HpaEnergy.lean` | Rician (`Real.besselI 0`) and Rayleigh envelope densities, complex Gaussian polar-coordinate derivation via `TauCeti.Probability.properComplexGaussianMeasure`, exact Rician normalization and second moment (`\eqref{var2}`), change of variables `z = x^(2β)`, Mellin–Barnes Meijer G-function evaluation via `Complex.meijerG` for `β ∈ ℤ⁺`, `β = 1` incomplete Gamma specialization, HPA energy degradation inequalities, and large-`A_sat` recovery limits. |
| Umbrella | `Papers/arxiv_2110_13458.lean` | Re-exports `StaticChannel`, `StaticEnergy`, `RayleighFading`, `HpaLinearization`, and `HpaEnergy`. |

## Formalization Notes

Three minor repairable statement discrepancies in `arXiv:2110.13458v1` (`krikidis_WCL2021-1706.tex`)
were identified during formalization; for each item, both a standard-Lean-axioms counterexample to
the printed form and the sharp repaired theorem (together with all downstream results) are proved:

1. **Section II-A, Equation (10) (``, `krikidis_WCL2021-1706.tex:87-93`,
   `arXiv:2110.13458v1`)**: Rearranging the steady-state MMSE Equation (9) (line 87) gives
   $Q_1 M(\infty)^2 + Q_2 M(\infty) + Q_3 = 0$ with $Q_1 = \rho |h|^2 a^2$,
   $Q_2 = \rho |h|^2 \sigma_u^2 + \sigma_e^2(1 - a^2)$, and $Q_3 = -\sigma_u^2 \sigma_e^2$.
   Equation (10) (line 91) prints the positive root with denominator $2 Q_3$ instead of $2 Q_1$.
   Because $Q_1 > 0$, $Q_2 > 0$, and $Q_3 < 0$ for $\rho > 0$, $|h|^2 > 0$, $a \ne 0$, $|a| < 1$,
   $\sigma_u^2 > 0$, and $\sigma_e^2 > 0$, the printed formula is strictly negative and fails the
   fixed-point equation (`Papers.arxiv_2110_13458.printedAsympMmse_lt_zero`,
   `Papers.arxiv_2110_13458.printedAsympMmse_fig2_counterexample`). The repaired rationalized
   root `Papers.arxiv_2110_13458.asympMmse` agrees with $(-Q_2 + \sqrt{Q_2^2 - 4 Q_1 Q_3}) / (2 Q_1)$
   for $Q_1 \ne 0$ (`Papers.arxiv_2110_13458.asympMmse_eq_div_two_mul_quadQ1`), extends
   continuously to $\rho = 0$ (`Papers.arxiv_2110_13458.asympMmse_zero_rho`), and is the unique
   nonnegative fixed point and limit of $M(n|n)$ (`Papers.arxiv_2110_13458.updMmseStep_fixed_iff_eq_asympMmse`,
   `Papers.arxiv_2110_13458.tendsto_staticMmse_atTop`).

2. **Section II-B, Theorem 1 (``, Equation (16), `krikidis_WCL2021-1706.tex:127-137`)
   and Appendix A (`krikidis_WCL2021-1706.tex:266-279`, `arXiv:2110.13458v1`)**: For $x > 0$, the
   parametric CDF $c \mapsto F(c, x)$ in Equation (17) (``, lines 134–135) is strictly
   decreasing on $(x, \infty)$ because $M(n|n) = \sigma_e^2 / (\sigma_e^2 / c + \rho |h(n)|^2)$ is
   strictly increasing in $c$. Since $\sigma_u^2(1 + a^2) < \sigma_u^2 / (1 - a^2)$ for
   $0 < |a| < 1$ and $\sigma_u^2 > 0$,
   $F(\sigma_u^2 / (1 - a^2), x) < F(\sigma_u^2(1 + a^2), x)$ on $(0, \sigma_u^2 / (1 - a^2))$
   (`Papers.arxiv_2110_13458.fadingCdfBound_one_add_sq_gt_div_one_sub_sq`,
   `Papers.arxiv_2110_13458.fadingCdfBound_fig4a_counterexample`), opposite to the inequality
   direction printed in Equation (16) (line 130; whereas Figure 4 and the mean MMSE inequality in
   Equation (19), line 150, follow the natural stochastic-dominance direction). Furthermore,
   substituting $c_b = \sigma_u^2$ into $c = a^2 c_b + \sigma_u^2 = \sigma_u^2(1 + a^2)$ in
   Appendix A (line 279) requires $M(n-1|n-1) \ge \sigma_u^2$; under
   $|h(0)|^2 \sim \mathrm{Exp}(\lambda)$, the sequential process visits
   $M(1|0) < \sigma_u^2(1 + a^2)$ with strictly positive probability
   (`Papers.arxiv_2110_13458.measureReal_fadingPredMmseSeq_one_lt_one_add_sq_pos`), while the
   unconditional lower prediction bound from $M(n-1|n-1) \ge 0$ is $M(n|n-1) \ge \sigma_u^2$.
   Both the unconditional bounds (`Papers.arxiv_2110_13458.fadingMmseSeq_cdf_bounds`,
   `Papers.arxiv_2110_13458.fadingMmseSeq_mean_bounds`) and the conditional two-step bounds
   under $M(n-1|n-1) \ge \sigma_u^2$ (`Papers.arxiv_2110_13458.fadingMmse_cdf_bounds_two_step`,
   `Papers.arxiv_2110_13458.fadingMmse_mean_bounds_two_step`) are proved.

3. **Appendix B (`krikidis_WCL2021-1706.tex:284-298`, Equations (36)–(37), `arXiv:2110.13458v1`)**:
   - Writing $F_{\mathrm{HPA}}(x + j y) = U(x, y) + j V(x, y)$ (Equation (36), lines 286–289), the
     imaginary part of $f(n)$ in Equation (37) (line 296) uses denominator
     $A_{\mathrm{sat}} \sqrt{1 + y_0^2 / x_0^2}$, dropping the sign of $x_0$. The exact partial
     derivative `Papers.arxiv_2110_13458.ekfSlopeImExact` matches Equation (37) on the open
     right half-plane $x_0 > 0$ (`Papers.arxiv_2110_13458.hasDerivAt_sspaV_eq_ekfSlopeIm`),
     while for $x_0 < 0$ and $y_0 \ne 0$ the printed expression has the opposite sign
     (`Papers.arxiv_2110_13458.deriv_sspaV_ne_ekfSlopeIm_of_neg`,
     `Papers.arxiv_2110_13458.ekfSlopeIm_neg_x_counterexample`). The real part
     `Papers.arxiv_2110_13458.ekfSlopeRe` (Equation (37), line 295) holds globally on
     $\mathbb{R}^2 \setminus \{(0, 0)\}$ (`Papers.arxiv_2110_13458.hasDerivAt_sspaU_eq_ekfSlopeRe`).
   - Appendix B invokes the Cauchy–Riemann equations to write
     $dF_{\mathrm{HPA}}/dz = \partial U/\partial x + j\,\partial V/\partial x$, whereas for
     $A_{\mathrm{sat}} > 0$ and $\beta > 0$ the SSPA map $F_{\mathrm{HPA}}$ is not
     $\mathbb{C}$-differentiable at any $z \ne 0$
     (`Papers.arxiv_2110_13458.not_differentiableAt_sspaTransfer`). The formalization establishes
     both the exact real-axis directional derivative
     (`Papers.arxiv_2110_13458.deriv_sspa_eq_ekfLinearizationSlopeExact`) and the resulting exact
     and printed EKF recursions.

# Coded-Caching using Adaptive Transmission

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of Behrooz Makki and Mohamed-Slim Alouini, *"Coded-Caching using Adaptive Transmission"*, `arXiv:2103.07234v1`. Every discrepancy below is accompanied by a compiling counterexample on `canonicalRayleighNetwork` in [Errata.lean](Papers/arxiv_2103_07234/Errata.lean) satisfying all standing and feasibility assumptions of the preprint.

---

### 1. Joint Network STP vs. Arithmetic Mean of Per-Node Success Probabilities

- **Source location**: Abstract (`main.tex:436`), Section I (`main.tex:482`), and Section III, Equations (5), (7), (13), (15), and (16) (`main.tex:543-546, 555-561, 598-602, 618-625, 638-649`).
- **Note**: The prose defines the network successful transmission probability (STP) as the probability of the event that *both* cache nodes $\mathrm{C}_1$ and $\mathrm{C}_2$ decode their intended packets correctly, namely $\Pr(\mathrm{ST}) = \Pr(E_1 \cap E_2)$, and the simulation curves in Section IV (Figs. 3–5) evaluate the product $\Pr(E_1)\Pr(E_2)$ across the two independent server-to-cache links. However, the displayed formulas in Equations (5), (7), (13), (15), and (16) write the arithmetic average $\frac{1}{2}(\Pr(E_1) + \Pr(E_2))$ instead of $\Pr(E_1)\Pr(E_2)$.
- **Counterexample**: Under Method 4 on the paper's benchmark parameters `paperBenchmark` ($\lambda_1 = 1$, $\lambda_2 = 0.1$, $P = 10$, $R = \tilde{R} = 1$) with the feasible corner rate allocation `(R₁, R₂, R̃₁, R̃₂) = (2, 0, 0, 2)` and power split $\alpha = 1/2$, the individual node decoding probabilities are $p_1 = \exp(-(e^2 - 1)/10) \in (0, 1)$ and $p_2 = \exp(-(e^2 - 1)/100) \in (0, 1)$, so $p_1 p_2 < \frac{1}{2}(p_1 + p_2)$ strictly (`exists_method4JointStp_lt_method4AvgStp` and `exists_method4JointStp_ne_method4AvgStp` in [Errata.lean](Papers/arxiv_2103_07234/Errata.lean)).
- **Formalized statement**: By independence of $(g_1^{\mathrm{LT}}, g_1^{\mathrm{HT}})$ and $(g_2^{\mathrm{LT}}, g_2^{\mathrm{HT}})$, the joint network STP is $\Pr(E_1 \cap E_2) = \Pr(E_1)\Pr(E_2)$ (`probReal_inter_cache1_cache2` in [SystemModel.lean](Papers/arxiv_2103_07234/SystemModel.lean), and `method1JointStp_eq_mul`, `method2JointStp_eq_mul`, `method3JointStp_eq_mul`, and `method4JointStp_eq_mul` in [DecodingMethods.lean](Papers/arxiv_2103_07234/DecodingMethods.lean)).

---

### 2. Non-Independence of Same-Node Decoding Events in Methods 1 and 3

- **Source location**: Section III.A, Equation (7) (`main.tex:555-561`), and Section III.C, Equation (15) (`main.tex:618-625`).
- **Note**: In Method 1 (Equation (7)), node $\mathrm{C}_1$ succeeds if and only if it decodes the interfering sub-packet $\tilde{X}_1$ via MRC (event $A_1$, probability $\eta_1$) and subsequently decodes $X$ after SIC (event $B_1$, probability $\gamma_1$). Equation (7) writes $\Pr(\mathrm{C}_1\text{ succeeds}) = \eta_1 \gamma_1$ (and symmetrically $\eta_2 \gamma_2$ for $\mathrm{C}_2$). Similarly, in Method 3 (Equation (15)), Equation (15) writes $\Pr(\mathrm{C}_1\text{ succeeds}) = \eta_1 \breve{\gamma}_{11} \breve{\gamma}_{12}$. Because all decoding events at node $\mathrm{C}_i$ depend on the *same* pair of channel power gains $(g_i^{\mathrm{LT}}, g_i^{\mathrm{HT}})$ and are coordinatewise non-decreasing in $(g_i^{\mathrm{LT}}, g_i^{\mathrm{HT}})$, they are positively associated rather than independent, so equality fails in general.
- **Counterexamples**:
  - *Method 1*: For $(\lambda_1, \lambda_2, P, R, \tilde{R}) = (1, 1, 1, \frac{1}{2}\log 3, 1)$ and the feasible allocation $(\alpha, R_1, R_2, \tilde{R}_1, \tilde{R}_2) = (\sqrt{2}/2, 0, \log 3, \log(3/2), 2 - \log(3/2))$, $B_1 \subseteq A_1$ holds almost surely on $(0, \infty)^2$, giving $\Pr(A_1 \cap B_1) = \gamma_1 > 0$, whereas $\eta_1 < 1$ because $A_1$ fails on $\{g_1^{\mathrm{LT}} < 1/4, g_1^{\mathrm{HT}} < 1/4\}$; hence $\eta_1 \gamma_1 < \Pr(A_1 \cap B_1)$ and `method1ProductStp < method1JointStp` (`exists_eta1_mul_gamma1_lt_method1Cache1Prob` and `exists_method1ProductStp_lt_method1JointStp` in [Errata.lean](Papers/arxiv_2103_07234/Errata.lean)).
  - *Method 3*: On `paperBenchmark` with $(\alpha, R_1, R_2, \tilde{R}_1, \tilde{R}_2) = (\sqrt{2}/2, \log 2, 2 - \log 2, \log 2, 2 - \log 2)$, the LT decoding events imply the MRC events almost surely while $\eta_1 < 1$, yielding `method3ProductStp < method3JointStp` (`exists_method3ProductStp_lt_method3JointStp` in [Errata.lean](Papers/arxiv_2103_07234/Errata.lean)).
- **Formalized statement**: By Esary–Proschan–Walkup positive association for independent random variables, $\eta_1 \gamma_1 \le \Pr(A_1 \cap B_1)$ and $\eta_1 \breve{\gamma}_{11} \breve{\gamma}_{12} \le \Pr(A_1 \cap C_{11} \cap C_{12})$ hold universally as conservative lower bounds (`eta1_mul_gamma1_le_method1Cache1Prob`, `method1ProductStp_le_method1JointStp`, and `method3ProductStp_le_method3JointStp` in [DecodingMethods.lean](Papers/arxiv_2103_07234/DecodingMethods.lean)).

---

### 3. Printed Final Integral Formula for $\eta_1$

- **Source location**: Section III.A, Equation (8) (`main.tex:565-572`).
- **Note**: In the final integral expression for $\eta_1$,
  $$\eta_1 = e^{-\frac{\lambda_1(e^{\tilde{R}_1}-1)}{P}} + \int_{\frac{\alpha^2 e^{\tilde{R}_1}-1}{\alpha^2 P}}^{\frac{e^{\tilde{R}_1}-1}{P}} e^{\lambda_1\left(y + \frac{e^{\tilde{R}_1}-1-Py}{\alpha^2 P - (1-\alpha^2)P(e^{\tilde{R}_1}-1-Py)}\right)}\,\mathrm{d}y,$$
  four algebraic omissions/transpositions appear relative to the preceding conditional-probability step:
  1. the density factor $\lambda_1$ in front of the exponential integrand is omitted;
  2. the exponent sign is $+\lambda_1(\cdots)$ instead of $-\lambda_1(\cdots)$;
  3. $\alpha^2$ and $1 - \alpha^2$ are swapped in the denominator of the fraction inside the exponent;
  4. the lower integration limit $\frac{\alpha^2 e^{\tilde{R}_1} - 1}{\alpha^2 P}$ is not clamped below at $0$ when $\alpha^2 e^{\tilde{R}_1} < 1$ (since $g_1^{\mathrm{LT}} \ge 0$ almost surely).
- **Counterexample**: At $(\lambda_1, P, \alpha, \tilde{R}_1) = (1, 1, 4/5, 1)$, the denominator in the printed integral stays bounded below by $7/16 > 0$ on the entire interval $[e - 25/16, e - 1]$ of length $9/16$, and the integrand is everywhere at least $e > 2$, so the printed expression (`paperPrintedEq8Rhs`) strictly exceeds $1 \ge \eta_1$ (`exists_eta1_ne_paperPrintedEq8Rhs` in [Errata.lean](Papers/arxiv_2103_07234/Errata.lean)).
- **Formalized statement**: For $\alpha \in (0, 1)$ and $\tilde{R}_1 \ge 0$,
  $$\eta_1 = e^{-\frac{\lambda_1(e^{\tilde{R}_1}-1)}{P}} + \int_{\max\left(0,\, \frac{\alpha^2 e^{\tilde{R}_1}-1}{\alpha^2 P}\right)}^{\frac{e^{\tilde{R}_1}-1}{P}} \lambda_1 e^{-\lambda_1\left(y + \frac{e^{\tilde{R}_1}-1-Py}{(1-\alpha^2)P - \alpha^2 P(e^{\tilde{R}_1}-1-Py)}\right)}\,\mathrm{d}y$$
  (`eta1_eq_integral` in [DecodingMethods.lean](Papers/arxiv_2103_07234/DecodingMethods.lean), with boundary cases `eta1_alpha_zero` and `eta1_alpha_one`).

---

### 4. Unclamped Lower Integration Limits in $\eta_2$ (and $\bar{\gamma}_1, \bar{\gamma}_2$) and Rate-Threshold Substitution in $\gamma_2$

- **Source location**: Section III.A, Equations (9) and (11) (`main.tex:574-577, 586-588`), and Section III.B, Equation (14) (`main.tex:604-608`).
- **Discrepancies**:
  1. *Negative lower integration limits*: In Equation (9), when $(1 - \alpha^2) e^{R_2} < 1$, the lower integration limit $\frac{(1 - \alpha^2) e^{R_2} - 1}{(1 - \alpha^2) P}$ is strictly negative. Because the exponential density $f_{g_2}(y)$ vanishes for $y < 0$, integrating over negative $y$ adds strictly positive spurious mass to $\eta_2$. The same $\max(0, \cdot)$ clamping applies to the lower integration limits of the Jensen upper bounds for $\bar{\gamma}_1$ and $\bar{\gamma}_2$ in Equation (14) when $2(e^R - 1) < \frac{\alpha^2}{1 - \alpha^2}$ or $2(e^{\tilde{R}} - 1) < \frac{1 - \alpha^2}{\alpha^2}$.
  2. *Rate threshold in $\gamma_2$*: Equation (11) states the Jensen upper bound for $\gamma_2$ in terms of $\theta = e^R - 1$ rather than $\tilde{\theta} = e^{\tilde{R}} - 1$, which does not hold when $\tilde{R} < R$.
- **Counterexamples**:
  - At $(\lambda_2, P, \alpha, R_2) = (1, 1, 4/5, 1/2)$, $(1 - \alpha^2)e^{1/2} = \frac{9}{25}\sqrt{e} < 1$, so the unclamped lower limit $L_{\mathrm{raw}} < -1/2 < 0$ contributes a strictly positive integral $\int_{L_{\mathrm{raw}}}^0 (\cdots)\,\mathrm{d}y > 0$, making `paperPrintedEq9Rhs > eta2` (`exists_eta2_ne_paperPrintedEq9Rhs` in [Errata.lean](Papers/arxiv_2103_07234/Errata.lean)).
  - At $(\lambda_2, P, \alpha, R, \tilde{R}) = (1, 1, 1/2, 2, 0)$, $\gamma_2 = 1$ almost surely, whereas evaluating Equation (11) with $\theta_1 = e^2 - 1$ yields a value strictly less than $1$ (`exists_gamma2_gt_eq11_with_theta1` in [Errata.lean](Papers/arxiv_2103_07234/Errata.lean)).
- **Amended statements**: Clamp the lower integration limits at $0$ via $\max(0, \cdot)$ in Equations (9) and (14) (`eta2_eq_integral`, `barGamma1_le_jensen`, `barGamma2_le_jensen`), and replace $\theta$ with $\tilde{\theta} = e^{\tilde{R}} - 1$ in Equation (11) (`gamma2_le_jensen` in [DecodingMethods.lean](Papers/arxiv_2103_07234/DecodingMethods.lean)).

## Source & Attribution

- **Title**: *Coded-Caching using Adaptive Transmission*
- **Author(s)**: Behrooz Makki, Mohamed-Slim Alouini
- **Copyright**: Copyright © 2021 Behrooz Makki, Mohamed-Slim Alouini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.07234 (`arXiv:2103.07234v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope & Overview

This formalization proves the analytical results of Behrooz Makki and Mohamed-Slim Alouini, *"Coded-Caching using Adaptive Transmission"* (`arXiv:2103.07234v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All analytical definitions, probability identities, integral formulas, Jensen upper bounds, optimization formulations, and method dominance theorems from Sections II–IV of the compiled preprint are formalized unconditionally with zero `sorry`s and zero external axioms:

- **System Model (Section II)**: Two-cache wireless coded-caching over independent Rayleigh-fading links (`g₁ᴸᵀ, g₁ᴴᵀ ~ Exp(λ₁)` and `g₂ᴸᵀ, g₂ᴴᵀ ~ Exp(λ₂)`), low-traffic (LT) placement transmissions, high-traffic (HT) superimposed broadcast `S(t) = α X₂(t) + √(1 - α²) X̃₁(t)` with unit-power conservation `α² + (√(1 - α²))² = 1`, successive interference cancellation (SIC) residual extraction, `50%` HT peak backhaul load reduction, nat-partition rate conservation `R₁ + R₂ = 2R` and `R̃₁ + R̃₂ = 2R̃`, and explicit product-measure realization `canonicalRayleighNetwork`.
- **Decoding Methods & Successful Transmission Probabilities (Section III)**:
  - **Method 1 (Joint decoding with MRC and SIC)**: Exact integral formulas for `η₁` and `η₂`, positive-association lower bounds `η₁ γ₁ ≤ Pr(C₁ succeeds)` and `η₂ γ₂ ≤ Pr(C₂ succeeds)`, and Jensen's inequality upper bounds on `γ₁` and `γ₂` via two-variable hypoexponential tail distributions.
  - **Method 2 (Joint decoding treating HT interference as noise)**: Exact product factorization across links, rate-split invariance with respect to `(R₁, R₂, R̃₁, R̃₂)`, and Jensen's inequality upper bounds on `γ̄₁` and `γ̄₂`.
  - **Method 3 (Separate sub-packet decoding with MRC and SIC)**: Closed-form Rayleigh tail probabilities `γ̆₁₁, γ̆₁₂, γ̆₂₁, γ̆₂₂` and three-event positive-association lower bounds.
  - **Method 4 (Separate sub-packet decoding treating HT interference as noise)**: Piecewise closed-form SINR threshold formulas for `γ̂₁₂` (threshold `-log(1 - α²)`) and `γ̂₂₁` (threshold `-2 log α`) and exact independence factorizations.
- **Adaptive Rate/Power Optimization & Dominance Hierarchy (Sections III–IV)**: Supremum formulations over feasible `(α, R₁, R₂, R̃₁, R̃₂)` allocations, universal dominance of Method 1 over Methods 2–4 and Method 2 over Method 4 across all system parameter settings, rate-split invariance of optimal Method 2 performance, comparison against equal rate splitting and uniform power allocation (`α = √2 / 2`), and strict suboptimality of non-adaptive allocation in Method 4 on the benchmark configuration `(λ₁, λ₂, P, R, R̃) = (1, 0.1, 10, 1, 1)`.
- **Numerical Plots**: Section IV's Monte Carlo and genetic-algorithm curves (Figs. 3–5) are represented through exact analytical formulas, Jensen bounds, universal dominance inequalities, and explicit instantiation on `paperBenchmark`.

---

## Module Map

| Module | Source Correspondence | Summary of Contents |
|:--- |:--- |:--- |
| [SystemModel.lean](Papers/arxiv_2103_07234/SystemModel.lean) | Section II (Eqs. (1)–(2), Fig. 2) & Section III (Eqs. (3)–(4), (6)) | `CodedCachingParams`, `paperBenchmark`, `ResourceAllocation`, `IsFeasibleAllocation`, physical signal identities, `RayleighFadingNetwork`, and `canonicalRayleighNetwork`. |
| [ExponentialIntegrals.lean](Papers/arxiv_2103_07234/ExponentialIntegrals.lean) | Section III.A–D probability & Jensen derivations | Two-point log-concavity Jensen inequality and exact exponential, SINR, hypoexponential, and joint exponential–SINR tail integral identities. |
| [DecodingMethods.lean](Papers/arxiv_2103_07234/DecodingMethods.lean) | Section III.A–D (Eqs. (5), (7)–(11), (13)–(16)) | Decoding events, exact probabilities, integral expressions, positive-association bounds, rate-split invariance, and Jensen bounds for Methods 1–4. |
| [OptimizationAndComparisons.lean](Papers/arxiv_2103_07234/OptimizationAndComparisons.lean) | Section III (Eq. (12)) & Section IV (Figs. 3–5) | Adaptive rate/power optimization, global dominance hierarchy across Methods 1–4, Method 2 invariance, and strict suboptimality of non-adaptive allocation in Method 4. |
| [Errata.lean](Papers/arxiv_2103_07234/Errata.lean) | Section III (Eqs. (5), (7)–(9), (11), (15)–(16)) | Compiling Lean 4 counterexamples on `canonicalRayleighNetwork` for all four compiled-source discrepancies. |

---

## Key Theorems

- **Exact Tail & Integral Identities**: `eta1_eq_integral`, `eta2_eq_integral`, `breveGamma11_eq`, `breveGamma12_eq`, `breveGamma21_eq`, `breveGamma22_eq`, `hatGamma12_eq`, `hatGamma21_eq`, `method4JointStp_eq_mul`.
- **Jensen Upper Bounds & Positive Association**: `gamma1_le_jensen`, `gamma2_le_jensen`, `barGamma1_le_jensen`, `barGamma2_le_jensen`, `eta1_mul_gamma1_le_method1Cache1Prob`, `method1ProductStp_le_method1JointStp`, `method3ProductStp_le_method3JointStp`.
- **Method Dominance & Optimization**: `optMethod3JointStp_le_optMethod1JointStp`, `optMethod4JointStp_le_optMethod2JointStp`, `optMethod2JointStp_le_optMethod1JointStp`, `optMethod4JointStp_le_optMethod1JointStp`, `optPowerEqualRateMethod2JointStp_eq_optMethod2JointStp`, `method4JointStp_uniformPowerEqualRateSplit_lt_optMethod4JointStp`.
- **Source Discrepancies**: Detailed in `## Formalization Notes` and proved in [Errata.lean](Papers/arxiv_2103_07234/Errata.lean).

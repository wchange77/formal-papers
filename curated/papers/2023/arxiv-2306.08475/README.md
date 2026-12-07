# It Is Rude to Ask a Sensor Its Age-of-Information: Status Updates Against an Eavesdropping Node

Formalization in Lean 4 of the analytical model and optimization results of Laura Crosara, Nicola Laurenti, and Leonardo Badia (`arXiv:2306.08475v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following minor typographical and numerical discrepancies appear in the compiled LaTeX source (`PaperBalkanCom.tex`, `arXiv:2306.08475v1`) of Crosara, Laurenti, and Badia, *It Is Rude to Ask a Sensor Its Age-of-Information: Status Updates Against an Eavesdropping Node*:

1. **Sign mismatch in the factored rational-power form of the objective function (`PaperBalkanCom.tex:226`)**:
   - **Source statement**: In the third line of `\label{eqn:objfun}`, the ratio $\Delta_{\mathrm{E}}(\rho) / [\Delta_{\mathrm{B}}(\rho)]^{a+1}$ is rewritten as
     $$\frac{(\beta^3\rho^3 - \beta^2\rho^2 + 1)\rho^a(\rho - 1)^{a+1}}{\beta(\beta\rho - 1)(\rho^3 - \rho^2 + 1)^{a+1}}.$$
   - **Note**: On the physical operating domain $\rho \in (0, 1)$ and $\beta \in (0, 1)$, both $\rho - 1 < 0$ and $\beta\rho - 1 < 0$. Replacing $(1 - \rho)^{a+1}$ by $(\rho - 1)^{a+1}$ and $(1 - \beta\rho)$ by $(\beta\rho - 1)$ flips the overall sign whenever $a > 0$ is an odd integer (e.g., $a = 1$) and raises a negative base to a real exponent when $a$ is non-integer.
   - **Formalization & counterexample**: `Papers.arxiv_2306_08475.bergsonObjective_eq_factored` (`Papers/arxiv_2306_08475/Defs.lean`) establishes the sign-consistent identity using $(1 - \rho)^{a+1}$ and $(1 - \beta\rho)$, while `Papers.arxiv_2306_08475.errata_factored_sign_counterexample` (`Papers/arxiv_2306_08475/OptimalLoad.lean`) exhibits the inequality at $(\beta, a, \rho) = (1/2, 1, 1/2)$.

2. **Algebraic factorization discrepancy for $a = 1$ (`PaperBalkanCom.tex:256`)**:
   - **Source statement**: Specializing $g(\rho) = (a + 2)(\rho^4 - 2\rho^3 + \rho^2) - (2a + 1)\rho + a$ (`\label{eqn:g}`, line 240) to $a = 1$ is written as $3(\rho^2 - 2)(\rho^2 + 1) + 1 = 0$ (line 256).
   - **Note**: Substituting $a = 1$ into `\label{eqn:g}` yields $g_1(\rho) = 3(\rho^4 - 2\rho^3 + \rho^2) - 3\rho + 1 = 3\rho^4 - 6\rho^3 + 3\rho^2 - 3\rho + 1$, whereas $3(\rho^2 - 2)(\rho^2 + 1) + 1$ expands to $3\rho^4 - 3\rho^2 - 5$.
   - **Formalization & counterexample**: `Papers.arxiv_2306_08475.asymptoticLimitPoly_one_left` (`Papers/arxiv_2306_08475/SmallEavesdropping.lean`) states the exact polynomial $3\rho^4 - 6\rho^3 + 3\rho^2 - 3\rho + 1$ (whose unique root in $(0, 1)$ lies in $(0.389, 0.390)$ by `asymptoticOptimalLoad_one_bounds`), and `Papers.arxiv_2306_08475.errata_unit_weight_poly_counterexample` (`Papers/arxiv_2306_08475/OptimalLoad.lean`) verifies the mismatch at $\rho = 0$.

3. **Three-decimal rounding of the stationary $M/M/1$ AoI-minimizing load factor (`PaperBalkanCom.tex:276, 283, 301, 314, 317, 355`)**:
   - **Source statement**: Section V states exact identities $\lim_{a \to +\infty} \rho^\star = 0.531$ (line 314) and $\rho^\star = 0.531$ for $\beta = 1$ (lines 317 and 355), where $0.531$ was introduced in Section II (line 115) as the numerical approximation $\rho^\star \approx 0.531$.
   - **Note**: The exact minimizer $\rho_{\mathrm{AoI}}^\star \in (0, 1)$ of $\Delta_1(\rho) = 1 + \rho^{-1} + \rho^2/(1 - \rho)$ is the unique root of $\rho^4 - 2\rho^3 + \rho^2 - 2\rho + 1 = 0$ in $(0, 1)$, satisfying $0.531 < \rho_{\mathrm{AoI}}^\star < 0.532$ ($\rho_{\mathrm{AoI}}^\star \approx 0.53101$). In addition, for $\beta = 0$ the objective $f(\rho)$ is undefined due to division by $\beta$, so the limits in lines 314 and 353 hold on $\beta \in (0, 1]$ and $\beta \in (0, 1)$, respectively.
   - **Formalization & counterexample**: `ProbabilityTheory.mm1NormOptLoad_bounds` (`PaperLib/Probability/Queueing/AgeOfInformation.lean`) establishes $531/1000 < \rho_{\mathrm{AoI}}^\star < 532/1000$, `Papers.arxiv_2306_08475.optimalLoad_one_eq` and `Papers.arxiv_2306_08475.tendsto_optimalLoad_atTop` (`Papers/arxiv_2306_08475/OptimalLoad.lean`) state the exact identities in terms of `ProbabilityTheory.mm1NormOptLoad`, and `Papers.arxiv_2306_08475.errata_opt_load_rounding_counterexample` proves $\rho_{\mathrm{AoI}}^\star \ne 531/1000$.

## Source & Attribution

- **Title**: *It Is Rude to Ask a Sensor Its Age-of-Information: Status Updates Against an Eavesdropping Node*
- **Author(s)**: Laura Crosara, Nicola Laurenti, Leonardo Badia
- **Copyright**: Copyright © 2023 Laura Crosara, Nicola Laurenti, Leonardo Badia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.08475 (`arXiv:2306.08475v1`); arXiv cs.CR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization models the continuous-time status-update channel with normalized service capacity $\mu = 1$, offered load $\rho \in (0, 1)$, independent eavesdropper packet-capture probability $\beta \in (0, 1]$, and Bergson social welfare trade-off weight $a > 0$, taking the stationary FCFS $M/M/1$ average Age of Information formula $\Delta_1(\rho) = 1 + \rho^{-1} + \rho^2 / (1 - \rho)$ of Kaul, Yates, and Gruteser (2012) as its starting point (Sections II and IV of `PaperBalkanCom.tex`). Quantitative curves displayed in Figures 1–4 of Section V are captured via their exact analytical bounds, monotonicity properties, and limiting theorems.

## Module Structure

- **`Papers/arxiv_2306_08475.lean`**: Top-level module re-exporting all formalization components.
- **`Papers/arxiv_2306_08475/Defs.lean`**:
  - Instantaneous Age of Information $\delta(t) = t - \sigma(t)$ (`instantaneousAoI`).
  - Stationary average AoI at Bob (`legitimateAoI`) and Eve (`eavesdropperAoI`), competing utilities (`legitimateUtility`, `eavesdropperUtility`), and the Bergson social welfare objective $f(\beta, a, \rho) = \Delta_{\mathrm{E}}(\beta, \rho) / [\Delta_{\mathrm{B}}(\rho)]^{a+1}$ (`bergsonObjective`).
  - Rational-power factored form (`bergsonObjective_eq_factored`), comparison inequality $\Delta_{\mathrm{E}}(\beta, \rho) \le \beta^{-1}\Delta_{\mathrm{B}}(\rho)$ (`eavesdropperAoI_le_inv_mul_legitimateAoI`), confidentiality gap $\Delta_{\mathrm{B}}(\rho) - \beta\Delta_{\mathrm{E}}(\beta, \rho) \ge 1 - \beta$ (`legitimateAoI_sub_mul_eavesdropperAoI`), and endpoint limits $\lim_{\rho \to 0^+} f(\beta, a, \rho) = 0$ and $\lim_{\rho \to 1^-} f(\beta, a, \rho) = 0$.
- **`Papers/arxiv_2306_08475/SmallEavesdropping.lean`**:
  - Asymptotic quartic polynomial $g_a(\rho) = (a + 2)(\rho^4 - 2\rho^3 + \rho^2) - (2a + 1)\rho + a$ (`asymptoticLimitPoly`) and derivative $g_a'(\rho)$ (`asymptoticLimitPolyDeriv`).
  - Existence and uniqueness of the small-$\beta$ critical load $\tilde{\rho}(a) \in (0, 1)$ (`existsUnique_asymptoticOptimalLoad`, `asymptoticOptimalLoad`), plus the $a = 1$ rational enclosure $389/1000 < \tilde{\rho}(1) < 390/1000$ (`asymptoticOptimalLoad_one_bounds`).
  - Small-capture-probability derivative limit $\lim_{\beta \to 0^+} \beta \frac{\partial f}{\partial \rho}(\beta, a, \rho)$ (`tendsto_mul_deriv_bergsonObjective_zero_right`), convergence $\lim_{\beta \to 0^+} \rho^\star(\beta, a) = \tilde{\rho}(a)$ (`tendsto_asymptoticOptimalLoad_of_isMaxOn`), and $\lim_{a \to 0^+} \tilde{\rho}(a) = 0$ (`tendsto_asymptoticOptimalLoad_zero_right`).
- **`Papers/arxiv_2306_08475/OptimalLoad.lean`**:
  - Existence of an interior maximizer $\rho^\star(\beta, a) \in (0, 1)$ (`exists_optimalLoad`, `optimalLoad`).
  - Upper bound $\rho^\star(\beta, a) \le \rho_{\mathrm{AoI}}^\star$ (`optimalLoad_le_mm1NormOptLoad`, strict for $\beta < 1$ via `optimalLoad_lt_mm1NormOptLoad`) and exact solution $\rho^\star(1, a) = \rho_{\mathrm{AoI}}^\star$ (`optimalLoad_one_eq`).
  - Asymptotic limits $\lim_{a \to +\infty} f(\beta, a, \rho^\star) = 0$, $\lim_{a \to 0^+} f(\beta, a, \rho^\star) = \beta^{-1}$, $\lim_{a \to +\infty} \rho^\star(\beta, a) = \rho_{\mathrm{AoI}}^\star$ (for $\beta \in (0, 1]$), $\lim_{a \to 0^+} \rho^\star(\beta, a) = 0$ (for $\beta \in (0, 1)$), and $\lim_{\beta \to 0^+} \rho^\star(\beta, a) = \tilde{\rho}(a)$.
  - Counterexamples verifying the discrepancies listed in `## Formalization Notes`.
- **`PaperLib/Probability/Queueing/AgeOfInformation.lean`**:
  - Reusable library module defining stationary FCFS $M/M/1$ average AoI (`ProbabilityTheory.mm1AverageAoI`, `ProbabilityTheory.mm1NormAverageAoI`), strict convexity on $(0, 1)$, and the unique normalized optimal load $\rho_{\mathrm{AoI}}^\star \in (531/1000, 532/1000)$ (`ProbabilityTheory.mm1NormOptLoad`).

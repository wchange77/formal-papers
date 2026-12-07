# Outage Performance of Cross-Packet HARQ (`arXiv:2209.12785v1`)

Lean 4 formalization of all mathematical definitions, theorems, and proofs in Jiahui Feng, Zheng Shi, Guanghua Yang, Nikolaos I. Miridakis, Shaodan Ma, and Theodoros A. Tsiftsis, *"Outage Performance of Cross-Packet HARQ"* (`arXiv:2209.12785v1`, source file `shi_WCL2022_0705.tex`).

## Formalization Notes

The notes below record two typographical discrepancies identified in the active compiled LaTeX source of `arXiv:2209.12785v1` (`shi_WCL2022_0705.tex`), together with the amended statements and compiling counterexamples verified in [`Errata.lean`](Papers/arxiv_2209_12785/Errata.lean).

### 1. Subscript Mismatch in the Split Multi-Round Outage Integral (Eq. (16))

- **Source location**: `shi_WCL2022_0705.tex`, Section III-B, Eq. (16).
- **Description**: Immediately preceding Eq. (16), the joint density of the cumulative products $(x_1, \dots, x_K)$ is stated with the $k$-th exponential factor carrying transmit power $P_k$. When separating the outer $x_K$ factor from the product over $k = 1, \dots, K - 1$, Eq. (16) prints lowercase $P_k$ instead of $P_K$ in the outer exponential factor:
  $$P_{out,K} = \prod_{k=1}^K \frac{\sigma^2}{P_k} e^{\frac{\sigma^2}{P_k}} \int_1^{2^{R_1}} \cdots \int_{x_{K-1}}^{2^{R_K^\Sigma}} e^{-\frac{\sigma^2}{P_k}\frac{x_K}{x_{K-1}}} \prod_{k=1}^{K-1} \frac{1}{x_k} e^{-\frac{\sigma^2}{P_k}\frac{x_k}{x_{k-1}}} \, dx_1 \cdots dx_K.$$
  Under unequal transmit powers ($P_1 \neq P_K$), substituting $P_1$ for $P_K$ in the separated outer exponential factor alters the value of the integral.
- **Lean verification**:
  - Amended statement: [`outageProb_eq_integral_orderedSimplex_split`](Papers/arxiv_2209_12785/Errata.lean) (and [`outageProb_eq_integral_orderedSimplex`](Papers/arxiv_2209_12785/GeneralTransmissions.lean)), placing `P (Fin.last m)` ($= P_K$) in the $x_K$ exponential factor.
  - Counterexample: [`eq_out_toxk_rew1_counterexample`](Papers/arxiv_2209_12785/Errata.lean), evaluated on the canonical three-round Rayleigh fading space `canonicalRayleighMeasure 3 ![1, 1, 2] 1` with $P = (1, 1, 2)$, $\sigma^2 = 1$, and $R = (1, 1, 1)$.

### 2. Denominator Offset in the Appendix B Logarithmic Sum (Eq. (23))

- **Source location**: `shi_WCL2022_0705.tex`, Appendix B, Eq. (23).
- **Description**: In the inductive step for $\hbar_{K,k}(x_{k-1}) = \int_{x_{k-1}}^{2^{R_k^\Sigma}} x_k^{-1} \hbar_{K,k+1}(x_k)\,dx_k$, integrating $x_k^{-1} (\ln x_k)^{i - 1}$ for $1 \le i \le K - k$ gives $(\ln x_k)^i / i$. While Theorem 2 (Eq. (19)) records the matching coefficient recurrence $c_{k,i} = -c_{k+1,i-1}/i$, Eq. (23) prints denominator $i + 1$ instead of $i$ in the final sum:
  $$-\sum_{i=1}^{K-k} \frac{c_{k+1,i-1}}{i + 1} (\ln x_{k-1})^i.$$
- **Lean verification**:
  - Amended statement: [`hbar_step_poly_log`](Papers/arxiv_2209_12785/Errata.lean) (and [`hbar_eq_poly_log`](Papers/arxiv_2209_12785/AsymptoticRecursion.lean)), using denominator `(i : ℝ)` in the sum over `1 ≤ i ≤ K - k`.
  - Counterexample: [`eq_h_K_k_x_counterexample`](Papers/arxiv_2209_12785/Errata.lean), evaluated at $K = 3$, $k = 1$, $R = (2, 1, 1)$, and $x_0 = 2 \in (0, 2^{R_1})$.

## Source & Attribution

- **Title**: *Outage Performance of Cross-Packet HARQ*
- **Author(s)**: Jiahui Feng, Zheng Shi, Guanghua Yang, Nikolaos I. Miridakis, Shaodan Ma, Theodoros A. Tsiftsis
- **Copyright**: Copyright © 2022 Jiahui Feng, Zheng Shi, Guanghua Yang, Nikolaos I. Miridakis, Shaodan Ma, Theodoros A. Tsiftsis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.12785 (`arXiv:2209.12785v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Formalized Scope**: All analytical definitions, derivations, theorems, and appendices in `arXiv:2209.12785v1` (`shi_WCL2022_0705.tex`), covering:
  - System model and outage probability formulation for $K$-round cross-packet HARQ (XP-HARQ) over independent Rayleigh block-fading channels (Section II);
  - Exact two-round ($K = 2$) outage probability via Mellin–Barnes contour integrals and generalized upper incomplete Fox's $H$-functions, high-SNR asymptotic expansion (Theorem 1), and full diversity order $d_2 = 2$ (Section III-A and Appendix A);
  - General $K$-round ($K > 2$) closed-form lower bound and generalized Fox's $H$ upper bound, cumulative-product Jacobian transformation, exact simplex integral and $(K - 1)$-fold multi-index power series representations, recursive high-SNR asymptotic integral and polynomial-logarithmic expansion (Theorem 2), and full time diversity order $d_K = K$ (Section III-B and Appendix B), together with canonical Rayleigh product space instantiations (`Benchmarks.lean`) and amended identities/counterexamples for two typographical discrepancies (`Errata.lean` and `## Formalization Notes`).
- **Out of Scope**: Section IV presents Monte Carlo simulations and numerical plots comparing analytical curves against simulated trajectories and is not a formal mathematical theorem; the analytical parameter configurations from Section IV are instantiated and verified in [`Benchmarks.lean`](Papers/arxiv_2209_12785/Benchmarks.lean).
- **Axioms**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

## Section-to-Module Mapping

| Paper Section | Source Equations / Theorems | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section II | Received signal & outage probability Eqs. (1), (2), (9) | [`SystemModel.lean`](Papers/arxiv_2209_12785/SystemModel.lean) | `roundMI`, `accumRate`, `accumMI`, `outageEvent`, `outageProb`, `HasDiversityOrder`, `diversityOrder`, `canonicalRayleighMeasure` |
| Section III-A & Appendix A | Two-round exact & asymptotic analysis Eqs. (3)–(9), Theorem 1 | [`TwoTransmissions.lean`](Papers/arxiv_2209_12785/TwoTransmissions.lean) | `outageProb_two_eq_phiIntegral`, `phiIntegral_eq_mellin`, `phiIntegral_eq_foxH`, `outageProb_two_eq_foxH`, `phiIntegral_isLittleO`, `outageProb_two_isLittleO`, `diversityOrder_outageProb_two`, `diversityOrder_outageProb_two_canonical` |
| Section III-B & Appendix B | Recursive asymptotic integral $\hbar_{K,k}(x_{k-1})$ Theorem 2 (Eq. (19)) | [`AsymptoticRecursion.lean`](Papers/arxiv_2209_12785/AsymptoticRecursion.lean) | `hbar`, `hbarCoeff`, `hbar_eq_poly_log`, `continuousOn_hbar`, `hbar_pos`, `hbar_one_one_pos`, `hbar_two_one_one` |
| Section III-B | General $K$-round bounds, Jacobian, series, high-SNR asymptotics & diversity Eqs. (10)–(18), Eq. (9) | [`GeneralTransmissions.lean`](Papers/arxiv_2209_12785/GeneralTransmissions.lean) | `outageProb_ge_lowerBound`, `outageProb_le_upperBound`, `outageProbUpperBound_eq_foxHY`, `det_xpJacobian`, `hasFDerivAt_invCumProdTransform`, `outageProb_eq_integral_orderedSimplex`, `outageProb_eq_tsum_orderedSimplex`, `integral_orderedSimplex_jacobian_eq_hbar`, `integral_orderedSimplex_init_eq_hbar`, `outageProb_isLittleO`, `diversityOrder_outageProb`, `diversityOrder_outageProb_canonical` |
| Section III-B & Section IV | Reduced series Eq. (17) & canonical Rayleigh benchmarks | [`Benchmarks.lean`](Papers/arxiv_2209_12785/Benchmarks.lean) | `outageProb_eq_tsum_orderedSimplex_init`, `hbar_three_one_one`, `hbar_three_one_one_pos`, `xpHarq_two_round_benchmark`, `xpHarq_two_round_rate_configs`, `xpHarq_three_round_benchmark`, `xpHarq_three_round_rate_configs` |
| Section III-B & Appendix B | Source typographical formalization notes Eqs. (16), (23) | [`Errata.lean`](Papers/arxiv_2209_12785/Errata.lean) | `outageProb_eq_integral_orderedSimplex_split`, `eq_out_toxk_rew1_counterexample`, `hbar_step_poly_log`, `eq_h_K_k_x_counterexample` |
| Umbrella | Root export module | [`../arxiv-2209.12785.lean`](Papers/arxiv_2209_12785/) | Re-exports all six paper modules |

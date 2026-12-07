# Achieving Scalable Capacity in Wireless Mesh Networks (`arXiv:2310.20227v1`)

Lean 4 formalization of the mathematical models, scaling laws, throughput theorems, scalability conditions, and three-tier deployment case study from Lei Lei, Aimin Tang, and Xudong Wang, *Achieving Scalable Capacity in Wireless Mesh Networks* (`arXiv:2310.20227v1`).

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` of Lei Lei, Aimin Tang, and Xudong Wang, *Achieving Scalable Capacity in Wireless Mesh Networks* (`arXiv:2310.20227v1`).

### 1. Tier $l = 1$ Boundary in Theorem 3 (Section IV.C.2)

- **Source location**: `main.tex`, Theorem 3 (lines 653–659), Eq. (32) (lines 879–887), Eq. (34) (lines 900–903), and Section V.B (lines 955–973).
- **Note**: In Eq. (32), the high-SNR beamforming link rate is derived as
  $$R_l^{(L, BF)} = \Theta\!\left(W_1 l^{\psi} \log\!\left(M_1^2 l^{2\upsilon} P_l^0\right)\right)$$
  and then simplified to $\Theta(\upsilon l^{\psi} \log l)$, leading to Theorem 3's expression
  $$R^{(BF)}(n) = \min_{1 \le l \le L} \left\{ \Theta\!\left(\upsilon l^{\psi + 2\upsilon/\alpha_l - k} \log l\right) \right\}.$$
  At $l = 1$, however, $\log 1 = 0$, so $\upsilon \cdot 1^{\psi + 2\upsilon/\alpha_1 - k} \cdot \log 1 = 0$ and the minimum over $1 \le l \le L$ evaluates to $0$ for every parameter tuple $(\psi, \upsilon, \alpha, k)$ with $0 \le \upsilon$ and every $L \ge 1$. Later in Section V.B (line 957), the paper handles $l = 1$ separately via $R_1^{(BF)}(n) = \Theta(W_1 \log M_1^2) = \Theta(1)$ and restricts the $\upsilon l^{\psi + 2\upsilon/\alpha - k} \log l$ comparison to $l = 2, \dots, L$ (line 972).
- **Formalized counterexample & repair**: `counterexample_thm_BF_simplified_formula_at_one` and `counterexample_thm_BF_caseStudy_params` in [`Papers/arxiv_2310_20227/ScalabilityAndCaseStudy.lean`](Papers/arxiv_2310_20227/ScalabilityAndCaseStudy.lean) prove that the $\log l$-simplified expression vanishes identically at $l = 1$ for $0 \le \upsilon$ (including under `IsScalableBF 4 4 3 6`, matching the case study parameters). In [`Papers/arxiv_2310_20227/Beamforming.lean`](Papers/arxiv_2310_20227/Beamforming.lean), we prove both the uniform-bound theorems (`thm_multiTier_beamforming_throughput_exact` and `thm_multiTier_beamforming_throughput_ge_two`) and their end-to-end `=Θ[atTop]` derivations with tier-dependent path-loss exponents $\alpha_l$ and received power thresholds $P_l^0$: `thm_multiTier_beamforming_throughput_exact_of_isTheta` (retaining the un-approximated $\log(M_1^2 l^{2\upsilon} P_l^0)$ factor for $1 \le l \le L$, strictly positive whenever $M_1^2 l^{2\upsilon} P_l^0 > 1$) and `thm_multiTier_beamforming_throughput_ge_two_tier_of_isTheta` (alongside the constant-$(\alpha, P_0)$ Section V.B corollary `thm_multiTier_beamforming_throughput_ge_two_of_isTheta`) over $2 \le l \le L$.

### 2. Minor Algebraic & Numerical Typos in Sections III and V

1. **Cell radius vs. cell area in Eq. (13) (`main.tex`, line 451)**: The compiled equation writes $a_l = \Theta(A_l) = \Theta(l^{k/2})$ where $A_l = l^k$ is the cell area; the intermediate factor is the square root $\sqrt{A_l} = l^{k/2}$ (`tierCellRadius_eq_sqrt_area` in [`MultiTierArchitecture.lean`](Papers/arxiv_2310_20227/MultiTierArchitecture.lean)).
2. **Tier-count equation prose (`main.tex`, line 454)**: The prose before Eq. (14) writes $n_L = n / k^L = \Theta(1)$ instead of $n_L = n / L^k = \Theta(1)$ (from Table I, $n_l = n / l^k$); Eq. (14) itself gives the intended solution $L = \Theta(n^{1/k})$ (`tierCount_isTheta_rpow` in [`MultiTierArchitecture.lean`](Papers/arxiv_2310_20227/MultiTierArchitecture.lean)).
3. **Case study distance ratio (`main.tex`, line 1012)**: With $k = 8$, $d_1 = 50\text{ m}$, $d_2 = 50 \cdot 2^4 = 800\text{ m}$, and $d_3 = 50 \cdot 3^4 = 4050\text{ m} = 4.05\text{ km}$, Eq. (16) gives $d_3 / d_2 = (1 + 1/2)^4 = 1.5^4 = 5.0625$ ($800 \times 1.5^4 = 4050$), whereas the inline prose prints $800 \times 1.4^4$ (`caseStudy_distances` in [`ScalabilityAndCaseStudy.lean`](Papers/arxiv_2310_20227/ScalabilityAndCaseStudy.lean)).
4. **Case study third-tier transmit power (`main.tex`, line 1013 & Table II)**: Under the case study parameters ($\alpha = 3$, $C_3 = 9\text{ dB} \approx 7.943$, $d_3 = 4050\text{ m}$), Eq. (15) with $P_0 = -78\text{ dBm} \approx 1.585 \times 10^{-11}\text{ W}$ yields $P_3 \ge P_0 d_3^3 / C_3 \approx 0.1325\text{ W}$, whereas using $P_0' \approx -48\text{ dBm} = -78\text{ dBW} \approx 1.585 \times 10^{-8}\text{ W}$ yields $P_3 \ge P_0' d_3^3 / C_3 \approx 132.5\text{ W}$ rather than $13\text{ W}$ (an order-of-magnitude arithmetic slip; `caseStudy_minPowers_exact` in [`ScalabilityAndCaseStudy.lean`](Papers/arxiv_2310_20227/ScalabilityAndCaseStudy.lean) separates $P_0$ and $P_0'$).

## Source & Attribution

- **Title**: *Achieving Scalable Capacity in Wireless Mesh Networks*
- **Author(s)**: Lei Lei, Aimin Tang, Xudong Wang
- **Copyright**: Copyright © 2023 Lei Lei, Aimin Tang, Xudong Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.20227 (`arXiv:2310.20227v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms. Every compiled mathematical definition, intermediate derivation, theorem (Theorems 1–3), scalability condition, and numerical parameter check in `main.tex` (`arXiv:2310.20227v1`) is formalized inside `namespace Papers.arxiv_2310_20227`.

## Module Map

| Module | Source Section(s) | Main Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2310_20227/Defs.lean`](Papers/arxiv_2310_20227/Defs.lean) | Sections II.A–B, III.B, IV.A–C, V | Hexagonal cell lattice model, regular and $\epsilon$-perturbed Euclidean placements, power-law attenuation and Shannon link rate, multi-tier scaling definitions, $D$-hop routing probabilities, and scalability predicates. |
| [`Papers/arxiv_2310_20227/SingleTier.lean`](Papers/arxiv_2310_20227/SingleTier.lean) | Section II, Theorem 1 | Ring and ball cell counts, Euclidean distance upper and lower bounds ($d_{r,\max}$ and $d_{r,\min}$), multiplicative Chernoff upper-tail bound on relay load, Short-Hop ($\Theta(W / \sqrt{n})$) and Long-Hop ($\Theta(W / n)$) throughput scaling, and link-sharing vs. interference trade-off. |
| [`Papers/arxiv_2310_20227/MultiTierArchitecture.lean`](Papers/arxiv_2310_20227/MultiTierArchitecture.lean) | Sections III.B, IV.C.1 | Node-sum convergence ($k \ge 2$), tier count $L = \Theta(n^{1/k})$, total bandwidth $\Theta(n^{(\psi+1)/k})$, maximum antenna count $\Theta(n^{\upsilon/k})$, top-tier transmit power $\Omega(n^{\alpha_L/2})$, and recursive flow-traversal probabilities $Q_l$. |
| [`Papers/arxiv_2310_20227/SpatialMultiplexing.lean`](Papers/arxiv_2310_20227/SpatialMultiplexing.lean) | Section IV.C.1, Theorem 2 | Optimal $D$-hop threshold $D_l = (1 + 1/l)^{k/2}$, hop conservation and expected relay load $\Theta(l^k)$, MIMO spatial multiplexing link rate $\Theta(M_1 W_1 l^{\psi+\upsilon})$, and multi-tier throughput $R^{(SM)}(n) = \min_{1 \le l \le L} \Theta(l^{\psi+\upsilon-k})$. |
| [`Papers/arxiv_2310_20227/Beamforming.lean`](Papers/arxiv_2310_20227/Beamforming.lean) | Section IV.C.2, Theorem 3 | Beamforming range gain $M^{2/\alpha}$, reduced relay load $\Theta(l^{k - 2\upsilon/\alpha_l})$, high-SNR logarithmic link rate, and multi-tier beamforming throughput (both exact logarithmic form for $1 \le l \le L$ and $\log l$ asymptotic form for $2 \le l \le L$, including tier-dependent $(\alpha_l, P_l^0)$ end-to-end `=Θ[atTop]` derivations). |
| [`Papers/arxiv_2310_20227/ScalabilityAndCaseStudy.lean`](Papers/arxiv_2310_20227/ScalabilityAndCaseStudy.lean) | Section V, Table II | Necessary and sufficient scalability conditions ($\psi + \upsilon \ge k$ and $\psi + 2\upsilon/\alpha \ge k$), asymptotic resource divergence, $n = 10{,}000$ three-tier case study verification, and $l = 1$ boundary counterexample for Theorem 3's simplified formula. |

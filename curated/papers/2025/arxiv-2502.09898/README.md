# Optimal lower Lipschitz bounds for ReLU layers, saturation, and phase retrieval

Lean 4 formalization of Daniel Freeman and Daniel Haider, *"Optimal lower Lipschitz bounds for ReLU layers, saturation, and phase retrieval"* (`arXiv:2502.09898v1`).

## Formalization Notes

The following two typographical discrepancies appear in the compiled LaTeX source `main.tex` (`arXiv:2502.09898v1`, Daniel Freeman and Daniel Haider, *"Optimal lower Lipschitz bounds for ReLU layers, saturation, and phase retrieval"*):

1. **Omitted minus sign in the definition of $I_\lambda^-(x)$ (Section 3.2, display equation `(26)`, `main.tex:539`)**:
   - **Source statement**: Display equation `(26)` defines the negatively saturated coordinate set as $I_\lambda^-(x) = \{i \in I : \langle x, \phi_i\rangle < \lambda\}$, omitting the minus sign before $\lambda$. The accompanying prose immediately below (`main.tex:541–548`) explicitly treats $i \in I_\lambda^-(x)$ as negatively saturated with $|\langle x, \phi_i\rangle| > \lambda$ and $\sigma_\lambda(\langle x, \phi_i\rangle) = -\lambda$.
   - **Formalization & counterexample**: `satNeg` in `Papers/arxiv_2502_09898/Basic.lean` implements the intended set $\{i \in I : \langle x, \phi_i\rangle < -\lambda\}$. For the one-element orthonormal basis frame on $\mathbb{R}^1$ (`unitFrameOneD`), $\lambda = 1$ (or $\lambda = 1/2$), and $x = 0 \in \mathbb{B}_{\mathbb{R}^1}$, index $0$ satisfies $\langle 0, \phi_0\rangle = 0 < \lambda$ even though $\sigma_\lambda(0) = 0 \neq -\lambda$ (`counterexample_printed_satNeg` and `counterexample_printed_satNeg_one` in `Papers/arxiv_2502_09898/ErrataCounterexamples.lean`).

2. **Omitted square root in the prose upper bound on $\kappa_L$ for $\lambda$-saturation (Section 3.2, `main.tex:532`)**:
   - **Source statement**: The prose sentence on `main.tex:532` states that "the lower Lipschitz bound satisfies $\kappa_L \le A_\lambda$", whereas Corollary 3.6 (`main.tex:632`) and Theorem 1(ii) (equation (6), `main.tex:217`) state the intended inequality $\kappa_L \le \sqrt{A_\lambda}$.
   - **Formalization & counterexample**: The sharp upper bound $\kappa_L \le \sqrt{A_\lambda}$ is proved in `optLowerLipOn_satMeasure_le_sqrt` (`Papers/arxiv_2502_09898/SaturationBounds.lean`). For the one-element frame $\phi_0 = \tfrac{1}{2}e_0$ on $\mathbb{R}^1$ (`halfFrameOneD`) at saturation level $\lambda = 1$, $S_1$ is injective on $\mathbb{B}_{\mathbb{R}^1}$ with $A_1 = \tfrac{1}{4}$ and optimal lower Lipschitz bound $\kappa_L = \tfrac{1}{2} = \sqrt{A_1} > \tfrac{1}{4} = A_1$ (`counterexample_prose_sat_upper_bound` in `Papers/arxiv_2502_09898/ErrataCounterexamples.lean`).

## Source & Attribution

- **Title**: *Optimal lower Lipschitz bounds for ReLU layers, saturation, and phase retrieval*
- **Author(s)**: Daniel Freeman, Daniel Haider
- **Copyright**: Copyright © 2025 Daniel Freeman, Daniel Haider (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.09898 (`arXiv:2502.09898v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, and corollaries in `arXiv:2502.09898v1`—including the unified main theorem (Theorem 1), the frame-theoretic injectivity characterizations in Section 2 (Theorems 2.1, 2.2, 2.3, and the gating injectivity equivalence in Section 2.3), and the lower Lipschitz stability bounds and sharpness constructions in Section 3 (Theorem 3.1, Corollary 3.2, Proposition 3.3, Theorem 3.5, Corollary 3.6, Proposition 3.8, Corollary 3.9, Theorem 3.10, and Corollary 3.11)—are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Three open research questions posed in `arXiv:2502.09898v1` are not theorem claims:
- **Problem 3.4** (Section 3.1): determining the largest constant $K \in [\tfrac{1}{2}, \tfrac{1}{\sqrt{2}}]$ such that $\kappa_L \ge K\sqrt{A_\alpha}$ for every injective ReLU layer.
- **Problem 3.7** (Section 3.2): determining the sharp lower bound function $f(A_\lambda, \lambda)$ for every injective $\lambda$-saturated measurement operator on the unit ball.
- **Section 3.2 closing remark**: extending lower Lipschitz stability estimates to $\mu$-gated measurement operators on the non-convex domain $\mathbb{R}^n \setminus \mathbb{B}_{\mathbb{R}^n}$.

Two minor typographical discrepancies in the source preprint are documented with compiling counterexamples in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2502_09898.lean` | Public root module re-exporting all submodules below. |
| `Papers/arxiv_2502_09898/Basic.lean` | Optimal lower frame bounds (`optLowerFrameBound`, `subfamilyOptLowerFrameBound`), lower and bi-Lipschitz bounds on metric spaces (`IsLowerLipschitzOn`, `IsBiLipschitzOn`, `optLowerLipOn`, `optLowerLip`), ReLU / $\lambda$-saturation / $\mu$-gating activations (`relu`, `sat`, `gate`), nonlinear measurement operators (`nonlinearMeasure`, `reluLayer`, `satMeasure`, `gateMeasure`), and coordinate index sets (`reluActive`, `satActive`, `satPos`, `satNeg`, `satOpp`, `gateActive`, `sameSignSet`, `oppSignSet`). |
| `Papers/arxiv_2502_09898/PhaseSpace.lean` | Quotient space `PhaseRay E` ($E / {\sim}$), quotient metric $d([x]_\sim, [y]_\sim) = \min\{\|x - y\|, \|x + y\|\}$ (`instMetricSpacePhaseRay`), and intensity measurement operator `intensityMeasure` ($\mathcal{M}$). |
| `Papers/arxiv_2502_09898/Injectivity.lean` | Section 2 injectivity characterizations: linear analysis map (`isFrame_iff_injective_analysisMap`), ReLU layers (`reluLayer_injective_iff`, Theorem 2.1), $\lambda$-saturated measurements (`satMeasure_injectiveOn_iff`, Theorem 2.2), $\mu$-gated measurements (`gateMeasure_injectiveOn_iff`, Section 2.3), and phase retrieval (`HasComplementProperty`, `intensityMeasure_injective_tfae`, Theorem 2.3). |
| `Papers/arxiv_2502_09898/ReLUBounds.lean` | Section 3.1 ReLU stability: $A_\alpha(x)$ and $A_\alpha$ (`reluOptLowerBoundAt`, `reluOptLowerBound`), midpoint lemmas (`reluActive_inter_subset_midpoint`, `reluActive_midpoint_subset_union`, `relu_midpoint_coord_bound`), pairwise estimate (`reluLayer_pair_lower_bound`, Theorem 3.1), global bounds $\tfrac{1}{2}\sqrt{A_\alpha} \le \kappa_L \le \sqrt{A_\alpha}$ (`optLowerLip_reluLayer_le_sqrt`, `optLowerLip_reluLayer_bounds`, Corollary 3.2), and the doubled-frame example (`doubledFrame`, `doubledFrame_reluLayer_injective`, `doubledFrame_reluOptLowerBound_eq`, `doubledFrame_optLowerLip_eq`, Proposition 3.3). |
| `Papers/arxiv_2502_09898/SaturationBounds.lean` | Section 3.2 saturation stability: $A_\lambda(x)$, $A_\lambda$, and $A_\lambda^\Delta(x,y)$ (`satOptLowerBoundAt`, `satOptLowerBound`, `satOppOptLowerBound`), pairwise estimate (`satMeasure_pair_lower_bound`, Theorem 3.5), global bounds $\min\{\tfrac{1}{2}\sqrt{A_\lambda}, \lambda\} \le \kappa_L \le \sqrt{A_\lambda}$ (`optLowerLipOn_satMeasure_le_sqrt`, `optLowerLipOn_satMeasure_bounds`, Corollary 3.6), $(n + 1)$-element frames and unit norm tight frames (`optLowerLipOn_satMeasure_succ_dim`, `optLowerLipOn_satMeasure_succ_dim_untf`, Proposition 3.8), and critical-threshold stability (`satMeasure_injectiveOn_iff_biLipschitzOn`, Corollary 3.9). |
| `Papers/arxiv_2502_09898/PhaseRetrievalBounds.lean` | Section 3.3 phase retrieval stability: $\sigma$-strong complement property (`HasStrongComplementProperty`, `optStrongComplementConst`), $A_{|\cdot|}$ (`phaseOptLowerBound`), comparisons $\sigma^2 \le A_{|\cdot|} \le 2\sigma^2$, Theorem 3.10 (`optLowerLip_intensityMeasure_bounds`), Corollary 3.11 (`optLowerLip_intensityMeasure_refined`), Mercedes-Benz and repeated-vector sharpness examples (`mercedesBenzFrameTwoD`, `repeatedUnitFrameOneD`), and unified Theorem 1 (`theorem_one_relu`, `theorem_one_sat`). |
| `Papers/arxiv_2502_09898/ErrataCounterexamples.lean` | Compiling counterexamples on `EuclideanSpace ℝ (Fin 1)` for the two source-paper typographical discrepancies documented in `## Formalization Notes`. |

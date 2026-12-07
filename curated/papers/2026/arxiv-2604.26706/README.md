# A Leakage Bound for Confidence Sets after Black-Box Selection

Formalization in Lean 4 (`v4.36.0`, module system) of:

- **Title**: *A Leakage Bound for Confidence Sets after Black-Box Selection*
- **Author**: Sayantan Banerjee
- **Source**: `paper.tex` (`arXiv:2604.26706v1`, submitted `2026-04-29`, updated `2026-04-30`)
- **Umbrella module**: `Papers.arxiv_2604_26706` (`Papers/arxiv_2604_26706.lean`, namespace `Papers.arxiv_2604_26706`)

## Formalization Notes

Recorded against the compiled LaTeX source `paper.tex` (`arXiv:2604.26706v1`, submitted `2026-04-29`, updated `2026-04-30`, Sayantan Banerjee, *A Leakage Bound for Confidence Sets after Black-Box Selection*).

### Note

#### 1. Conditional Pinsker Inequality (Eq. (3)) and Zero-Leakage Under Independence Without Countably Generated Data Space

- **Source location**: Section 2 (line 115 and Eq. (3), lines 127–133 of `paper.tex`, `arXiv:2604.26706v1`).
- **Note**: In Section 2, line 115 states *"Thus $\Lambda_{\mathrm{TV}}(P) = 0$ when $S^\star$ is independent of $D$,"* and Eq. (3) (lines 127–133) states
  $$\Lambda_{\mathrm{TV}}(P) \le \{I_P(S^\star; D) / 2\}^{1/2}$$
  for any regular conditional law $\mathcal{L}_P(D \mid S^\star)$, before introducing any countability or countably-generated hypothesis on $\mathcal{S}$ or $\mathcal{D}$. (Even under Section 3's later assumption that $\mathcal{S}$ is standard Borel, no countably-generated assumption is stated for $\mathcal{D}$.) Without assuming that $\mathcal{D}$ is countably generated or $\mathcal{S}$ is countable, `HasCondDistrib D Sstar K P` only forces $K(s, B)$ to agree with conditional probabilities up to a $B$-dependent null set, and $S^\star \perp D$ ($I_P(S^\star; D) = 0$) can hold while $\Lambda_{\mathrm{TV}}(K) = 1$.
- **Lean counterexample**: `Papers.arxiv_2604_26706.exists_standardBorel_sel_tvLeakage_gt_sqrt_mutualInfoRV` in `Papers/arxiv_2604_26706/Basic.lean`. Taking $\mathcal{S} = \mathbb{R}$ (standard Borel), $\mathcal{D} = \mathbb{R}$ equipped with the countable-cocountable $\sigma$-algebra (`MeasurableSpace.countableCocountable ℝ`, shown not countably generated via `MeasurableSpace.countablyGenerated_countableCocountable_iff`), $P = N(0,1) \otimes \mu_{\mathrm{cc}}$ where $\mu_{\mathrm{cc}}$ (`MeasureTheory.cocountableMeasure ℝ`) assigns `0` to countable sets and `1` to cocountable sets, and $K(s) = \delta_s$, every measurable set $B \subseteq \mathcal{D}$ is either countable or cocountable so $K(\cdot, B)$ agrees $N(0,1)$-almost everywhere with $\mu_{\mathrm{cc}}(B)$. Thus `HasCondDistrib Prod.snd Prod.fst K P` holds, $S^\star \perp_P D$ and $I_P(S^\star; D) = 0$, while $d_{\mathrm{TV}}(K(s), \mu_{\mathrm{cc}}) = 1$ for every $s \in \mathbb{R}$, giving $\Lambda_{\mathrm{TV}}(K) = 1 > 0 = \{I_P(S^\star; D) / 2\}^{1/2}$.
- **Formalized statement**: Under `MeasurableSpace.CountableOrCountablyGenerated 𝒮 𝒟` (in particular whenever $\mathcal{D}$ is standard Borel or $\mathcal{S}$ is countable), both the independence vanishing identity (`Papers.arxiv_2604_26706.tvLeakageENNReal_eq_zero_of_indepFun` and `Papers.arxiv_2604_26706.tvLeakage_eq_zero_of_indepFun`) and the conditional Pinsker inequality of Eq. (3) (`Papers.arxiv_2604_26706.tvLeakageENNReal_sq_le_half_mutualInfoRV` and `Papers.arxiv_2604_26706.tvLeakage_le_sqrt_half_mutualInfoRV` in `Papers/arxiv_2604_26706/LeakageBound.lean`) hold unconditionally. Moreover, in Section 3, the mutual-information bound of Theorem 1 itself holds unconditionally on arbitrary measurable spaces without `CountableOrCountablyGenerated 𝒮 𝒟` by applying Pinsker's inequality directly to the joint distribution on $\mathcal{S} \times \mathcal{D}$ against the product of its marginals (`Papers.arxiv_2604_26706.selectedNoncoverageProb_le_add_sqrt_mutualInfoRV` and `Papers.arxiv_2604_26706.selectedNoncoverageProb_ennreal_le_add_sqrt_mutualInfoRV`).

#### 2. Left-Tail Term in the Exact Same-Sample Normal-Means Coverage Formula

- **Source location**: Section 5 (lines 397–399 of `paper.tex`, `arXiv:2604.26706v1`).
- **Note**: For $M_p = \max_{1 \le j \le p} \sqrt{n}\,\widehat{\theta}_j$, the source writes: *"The selected interval covers zero exactly when $M_p \le z_{\alpha/2}$, so the coverage is $\Phi(z_{\alpha/2})^p$."* Because $\widehat{\theta}_{S^\star} = n^{-1/2} M_p$, the symmetric confidence interval $[\widehat{\theta}_{S^\star} - z_{\alpha/2} n^{-1/2}, \widehat{\theta}_{S^\star} + z_{\alpha/2} n^{-1/2}]$ covers $\theta_{S^\star} = 0$ if and only if
  $$-z_{\alpha/2} \le M_p \le z_{\alpha/2}.$$
  On the event $\{M_p < -z_{\alpha/2}\}$ (all $p$ sample means lie below $-z_{\alpha/2} n^{-1/2}$), $M_p \le z_{\alpha/2}$ holds yet zero lies strictly above the upper endpoint of the selected interval. Since $\Phi(-z_{\alpha/2})^p > 0$ for all $p \ge 1$ and $z_{\alpha/2} \in \mathbb{R}$, the true coverage probability is strictly smaller than $\Phi(z_{\alpha/2})^p$.
- **Lean counterexample**: `Papers.arxiv_2604_26706.sameSampleCoverage_normalCI_lt_cdf_pow` (for all $n > 0$, $p > 0$, $z \ge 0$) and the concrete parameter instantiation `Papers.arxiv_2604_26706.illustration_sameSample_400_50` ($n = 400$, $p = 50$, $\alpha = 1 / 20$, $z = \Phi^{-1}(1 - \alpha / 2)$) in `Papers/arxiv_2604_26706/ScreeningBounds.lean`.
- **Formalized statement**: For all $n > 0$, $p > 0$, and $z \ge 0$, the exact same-sample coverage is
  $$\Phi(z)^p - \Phi(-z)^p$$
  (`Papers.arxiv_2604_26706.sameSampleCoverage_normalCI_eq`), and the exact selected-target noncoverage is $1 - (\Phi(z)^p - \Phi(-z)^p)$ (`Papers.arxiv_2604_26706.selectedNoncoverageProb_sameSample_eq`). For $p = 50$ and $\alpha = 0.05$, $\Phi(-z_{0.025})^{50} = (0.025)^{50} \approx 7.9 \times 10^{-81}$, so the numerical value $\approx 0.28$ reported in Section 5 matches to high precision while the exact biconditional and closed form require subtracting $\Phi(-z_{\alpha/2})^p$.

## Source & Attribution

- **Title**: *A Leakage Bound for Confidence Sets after Black-Box Selection*
- **Author(s)**: Sayantan Banerjee
- **Copyright**: Copyright © 2026 Sayantan Banerjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.26706 (`arXiv:2604.26706v1`, submitted `2026-04-29`, updated `2026-04-30`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal definitions, theorems, propositions, corollaries, sharpness constructions, and analytical coverage/screening formulas in the compiled paper (`paper.tex`, lines 1–617) are formalized with zero `sorry`s and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Two notes on scope:

1. **Empirical Monte Carlo simulation table (Section 5, Table 1)**: The empirical coverage estimates over 10,000 simulated draws in Table 1 (`0.95`, `0.28`, `0.93`, etc.) are Monte Carlo simulation summaries rather than formal mathematical theorems. The underlying Gaussian matrix data-generating model, exact fixed-target coverage `1 - α`, exact same-sample coverage formula, split-sample guarantee, and Proposition 2 noisy-screening bound are all proved formally.
2. **Statement discrepancies**: Two statements in `arXiv:2604.26706v1` require refinement (Section 2, line 115 and Eq. (3); and Section 5, line 398). Both have compiling counterexamples on genuine carriers and sharp amended theorems documented in `## Formalization Notes`.

## Module Layout

| File | Mathematical Contents |
|:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2604_26706/Basic.lean) | Noncoverage events, `HasFixedNoncoverage`, `selectedNoncoverageProb`, `tvLeakage`, `tvLeakageENNReal`, disintegration identities, joint product-measurability criteria, and the `countableCocountable ℝ` counterexample for Section 2, line 115 and Eq. (3). |
| [`LeakageBound.lean`](Papers/arxiv_2604_26706/LeakageBound.lean) | Measurability of kernel TV distance; Section 2 conditional Pinsker inequality (Eq. (3)); Section 3 Theorem 1 (in `ℝ≥0∞`, `ℝ`, `condDistrib`, and joint-Pinsker MI forms); Section 4 sample-splitting and asymptotic sequence corollaries; and the Proposition 1 three-point sharpness construction (Section 3 and Appendix A). |
| [`InformationBounds.lean`](Papers/arxiv_2604_26706/InformationBounds.lean) | Randomized data processing inequality, additive-noise Markov sufficiency, positive-definiteness and determinant-ratio identities, Gaussian channel mutual-information bound, log-determinant trace bound, Popoviciu bounded-interval covariance trace bound, and deterministic finite-alphabet mutual-information identity (`I_P(φ(D); D) = H_P(φ(D))`). |
| [`ScreeningBounds.lean`](Papers/arxiv_2604_26706/ScreeningBounds.lean) | Proposition 2 (Section 4 and Appendix A) in log-determinant, trace, and interval-bounded forms; Proposition 3 (Appendix B) in entropy and alphabet-size forms with a concrete `Bool` witness; and Section 5 normal-means fixed-target, same-sample, split-sample, and noisy-screening guarantees. |
| [`../arxiv_2604_26706.lean`](Papers/arxiv_2604_26706/) | Top-level umbrella module re-exporting all submodules. |

## Source Correspondence

| Source Section / Statement | Line Range | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Section 2, Eq. (1)–Eq. (2) | 81–126 | `Basic.lean`: `HasFixedNoncoverage`, `selectedNoncoverageProb`, `tvLeakage`, `tvLeakageENNReal`, `selectedNoncoverageProb_eq_lintegral_condDistrib` |
| Section 2, Eq. (3) | 127–136 | `Basic.lean`: `exists_standardBorel_sel_tvLeakage_gt_sqrt_mutualInfoRV`; `LeakageBound.lean`: `tvLeakageENNReal_sq_le_half_mutualInfoRV`, `tvLeakage_le_sqrt_half_mutualInfoRV` |
| Section 3 measurability | 142–153 | `Basic.lean`: `measurableSet_noncoverageProdSet_interval`, `measurableSet_noncoverageProdSet_of_countable` |
| Theorem 1 (Section 3) | 155–209 | `LeakageBound.lean`: `selectedNoncoverageProb_le_add_tvLeakageENNReal`, `selectedNoncoverageProb_le_add_tvLeakage`, `selectedNoncoverageProb_le_add_tvLeakage_condDistrib`, `selectedNoncoverageProb_le_add_sqrt_mutualInfoRV`, `selectedNoncoverageProb_ennreal_le_add_sqrt_mutualInfoRV` |
| Proposition 1 (Section 3 & Appendix A) | 215–260, 423–479 | `LeakageBound.lean`: `sharpnessJointMeasure`, `sharpnessMarginal`, `sharpnessCondKernel`, `sharpness_noncoverage_attains_tvLeakage` |
| Proposition 2 (Section 4 & Appendix A) | 268–315, 482–555 | `InformationBounds.lean` (`mutualInfoRV_add_gaussian_le`, `log_det_one_add_smul_le_card_mul_log`, `trace_covMatrix_le_of_mem_Icc`), `ScreeningBounds.lean` (`selectedNoncoverageProb_noisy_gaussian_le_logDet`, `selectedNoncoverageProb_noisy_gaussian_le_trace`, `selectedNoncoverageProb_noisy_gaussian_le_of_mem_Icc`) |
| Section 4 sample splitting & asymptotics | 316–340 | `LeakageBound.lean`: `selectedNoncoverageProb_le_of_indepFun`, `iSup_selectedNoncoverageProb_le_of_mutualInfoRV_le`, `forall_pos_eventually_iSup_selectedNoncoverageProb_le_add` |
| Section 5 | 342–403 | `ScreeningBounds.lean`: `illustrationMeasure`, `sampleMean`, `normalCI`, `argmaxCoord`, `stdNormQuantile`, `fixedNoncoverage_normalCI`, `hasFixedNoncoverage_normalCI_quantile`, `sameSampleCoverage_normalCI_eq`, `selectedNoncoverageProb_sameSample_eq`, `sameSampleCoverage_normalCI_lt_cdf_pow`, `illustration_sameSample_400_50`, `selectedNoncoverageProb_splitSample_le`, `illustrationNoisyMeasure`, `selectedNoncoverageProb_illustration_noisy_le` |
| Proposition 3 (Appendix B) | 557–615 | `InformationBounds.lean` (`mutualInfoRV_comp_eq_shannonEntropyRVReal`), `ScreeningBounds.lean` (`selectedNoncoverageProb_finite_message_le_entropy`, `selectedNoncoverageProb_finite_message_le_log_card`, `exists_finite_message_bool_witness`) |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2604_26706
```

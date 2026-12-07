# Modeling and Quickest Detection of a Rapidly Approaching Object (`arXiv:2303.02324v1`)

Lean 4 formalization of *Modeling and Quickest Detection of a Rapidly Approaching Object* (`arXiv:2303.02324v1`) by Tim Brucks, Taposh Banerjee, and Rahul Mishra.

All formalized definitions and proofs compile cleanly with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Modeling and Quickest Detection of a Rapidly Approaching Object*
- **Author(s)**: Tim Brucks, Taposh Banerjee, Rahul Mishra
- **Copyright**: Copyright © 2023 Tim Brucks, Taposh Banerjee, Rahul Mishra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.02324 (`arXiv:2303.02324v1`); arXiv eess.SP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Source Notes

- **Verified source version**: `arXiv:2303.02324v1` (`SQA_exploding_qcd.tex`).
- **Formalized mathematical content**: All definitions, structural properties, lemmas, theorems, and analytical examples across Sections 2–6 are proved under standard Lean axioms.
- **Expository and illustrative sections**: Sections 1 and 1.1 (satellite/military motivation and Figures 1–3), Section 4.1 (literature review of Lai 1998, generalized directly by Section 4.2 Theorem 4.1), Figure 4 (numerical simulation plot in Section 6), and Section 7 (conclusions) contain motivational prose, background literature, or empirical plots rather than separate formal claims.
- **Minor typographical remarks in source TeX**:
  - In `SQA_exploding_qcd.tex` line 161, the stochastic-dominance display reuses the symbol `x` for both the lower integration limit and the integration variable; `mlrDominates_implies_tail_le` proves the intended tail inequality `∫ t in Set.Ioi x, f t ∂μ ≤ ∫ t in Set.Ioi x, h t ∂μ`.
  - In `SQA_exploding_qcd.tex` line 220, informal prose writes "smaller" instead of "larger" when introducing threshold control of `E_∞[τ_{ec}]`; the paper's formal Theorem 5.2 (`thm_FAR`) and `arlFalseAlarm_exCusum_mono` prove that `E_∞[τ_{ec}(A)]` is nondecreasing in `A` and at least `exp(A)`.

## Module Map

Root export module: [`Papers/arxiv_2303_02324.lean`](Papers/arxiv_2303_02324/).

| Module | Source section(s) | Key declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2303_02324/Defs.lean) | Sections 2.1–2.3 | `MLRDominates`, `IsExplodingProcess`, `IsExplodingChangePointModel`, `obsFiltration`, `lordenDelay`, `pollakDelay`, `condEssSup`, `lordenWorstCaseDelay`, `pollakWorstCaseDelay`, `arlFalseAlarm`, `pollakWorstCaseDelay_le_lordenWorstCaseDelay` |
| [`Algorithms.lean`](Papers/arxiv_2303_02324/Algorithms.lean) | Sections 3, 4.2, 5.2 | `exCusumStat`, `exCusumStoppingTime`, `exCusumStoppingTime_mono`, `arlFalseAlarm_exCusum_mono`, `isStoppingTime_exCusumStoppingTime`, `exShiryaevRobertsProcess`, `exShiryaevRobertsStoppingTime`, `exShiryaevRobertsStoppingTime_le_exCusumStoppingTime`, `modGenCusumStat`, `modGenCusumStoppingTime`, `exCusumStat_eq_modGenCusumStat`, `exCusumStoppingTime_eq_strict_modGen` |
| [`ChangePointModel.lean`](Papers/arxiv_2303_02324/ChangePointModel.lean) | Section 4.2 | `IsChangePointLikelihoodModel`, `condLowerBoundCond`, `condUpperBoundCond`, `stronglyMeasurable_modGenCusumStat`, `isStoppingTime_modGenCusumStoppingTime`, `isStoppingTime_modGenCusumStrictStoppingTime`, `thm_modifiedconds_part2` |
| [`ChangePointLowerBound.lean`](Papers/arxiv_2303_02324/ChangePointLowerBound.lean) | Section 4.2 (Theorem 4.1(1)) | `thm_modifiedconds_part1` |
| [`ChangePointUpperBound.lean`](Papers/arxiv_2303_02324/ChangePointUpperBound.lean) | Section 4.2 (Theorem 4.1(3)) | `thm_modifiedconds_part3`, `thm_modifiedconds_part3_strict` |
| [`ExplodingStochasticDominance.lean`](Papers/arxiv_2303_02324/ExplodingStochasticDominance.lean) | Sections 2.1, 5.1, 5.3 | `mlrDominates_implies_tail_le`, `mlrDominates_implies_isStochasticallyDominated`, `indepFun_obsFiltration_block`, `measurable_of_obsFiltration`, `map_block_eq_pi`, `thm_simplecondLB`, `lem_stocdom`, `lem_stocdom_continuous`, `thm_simplecondUB` |
| [`ExplodingFalseAlarm.lean`](Papers/arxiv_2303_02324/ExplodingFalseAlarm.lean) | Section 5.2 (Theorem 5.2) | `integrable_and_integral_likelihood_eq_one`, `thm_FAR` |
| [`CantelliSLLN.lean`](Papers/arxiv_2303_02324/CantelliSLLN.lean) | Section 5.4 (Lemma 5.5, Theorem 5.6) | `lem_cantelli`, `thm_KLDiverConv`, `thm_KLDiverConv_of_density` |
| [`ExplodingOptimality.lean`](Papers/arxiv_2303_02324/ExplodingOptimality.lean) | Section 5.5 | `IsExplodingChangePointModel.isChangePointLikelihoodModel`, `thm_exCusum_asymptotic_optimality`, `thm_exCusum_asymptotic_optimality_of_density` |
| [`GaussianExample.lean`](Papers/arxiv_2303_02324/GaussianExample.lean) | Sections 5.6, 6 | `gaussianPDFReal_mlrDominates`, `gaussianPDFReal_log_div`, `continuous_gaussianPDFReal_log_div`, `gaussianPDFReal_densityKLDiv`, `gaussianPDFReal_klDiv_eq`, `gaussianPDFReal_cesaro_klDiv`, `gaussianReal_fourth_central_moment_id`, `gaussianPDFReal_llr_fourth_central_moment_le`, `gaussianInfMeasure`, `gaussianChangePointMeasure`, `isExplodingChangePointModel_gaussian`, `thm_KLDiverConv_gaussian`, `thm_exCusum_asymptotic_optimality_gaussian`, `arctanMeanSeq`, `thm_KLDiverConv_arctan`, `thm_exCusum_asymptotic_optimality_arctan`, `exists_nontrivial_gaussian_exploding_witness` |

## Upstream Mathematical Libraries Reused

- **Monotone likelihood ratio & coupling**: `ProbabilityTheory.HasMonotoneLikelihoodRatio`, `ProbabilityTheory.IsStochasticallyDominated`, `ProbabilityTheory.IsMonotoneCoupling`, and `ProbabilityTheory.exists_isMonotoneCoupling_iff_isStochasticallyDominated_real`.
- **Sequential analysis & martingales**: `ProbabilityTheory.shiryaevRobertsProcess`, `ProbabilityTheory.shiryaevRobertsStoppingTime`, `ProbabilityTheory.ofReal_sub_le_lintegral_shiryaevRobertsStoppingTime`, and `MeasureTheory.Supermartingale.expected_stoppedValue_le`.
- **Kullback–Leibler divergence & Gaussian distributions**: `InformationTheory.densityKLDiv`, `InformationTheory.klDiv`, `InformationTheory.toReal_klDiv_gaussianReal_same_var`, `TauCeti.Probability.integral_sub_pow_four_gaussianReal`, `ProbabilityTheory.gaussianReal`, and `ProbabilityTheory.gaussianPDFReal`.
- **Probability & filtrations**: `MeasureTheory.Filtration`, `MeasureTheory.IsStoppingTime`, `MeasureTheory.stoppedValue`, `MeasureTheory.condExp`, `ProbabilityTheory.iIndepFun`, and `MeasureTheory.Measure.infinitePi`.

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2303_02324'
```

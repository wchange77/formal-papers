# Speeding up Speculative Decoding via Sequential Approximate Verification (`arXiv:2502.04557v1`)

Lean 4 formalization of the mathematical framework, sequential verification algorithms, theorems,
and remarks of **Meiyu Zhong, Noel Teku, and Ravi Tandon**, *"Speeding up Speculative Decoding via
Sequential Approximate Verification"* (`arXiv:2502.04557v1`).

## Source & Attribution

- **Title**: *Speeding up Speculative Decoding via Sequential Approximate Verification*
- **Author(s)**: Meiyu Zhong, Noel Teku, Ravi Tandon
- **Copyright**: Copyright © 2025 Meiyu Zhong, Noel Teku, Ravi Tandon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.04557 (`arXiv:2502.04557v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, sequential verification algorithm, theorem, and remark in
`arXiv:2502.04557v1` (Sections 2–3 and Appendices A.1–A.5, A.7) is formalized on canonical
`Mathlib`, `TauCeti`, and `PaperLib` probability mass function and total-variation carriers
(`PMF`, `PMF.mix`, `MeasureTheory.tvDist`, `ProbabilityTheory.probTvDist`,
`ProbabilityTheory.finTvDist`) and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no external axioms or conditional hypotheses.

Empirical neural-network benchmark evaluations in Section 4 and Appendices A.6, A.8, and A.9
(GPT-Neo, GPT2, and Vicuna experiments on Wiki-Summary, LM1B, and Spec-Bench, ROUGE scores, and
GPT-4 win-tie evaluations) are experimental sections without mathematical theorem claims and are
outside the formalization scope.

## Module Map

- `Papers/arxiv_2502_04557.lean` — Top-level export module.
- `Papers/arxiv_2502_04557/Defs.lean` — Token acceptability (`IsAcceptableToken`, `acceptableSet`,
  `rejectedSet`, `IsRatioThresholdAcceptable`, `idealVerifier`, `thresholdAccepts`), positive
  residual resampling law `residualPMF` (Eq. 1), operational single-step *SPRINTER* and Speculative
  Decoding distributions (`sprinterOutcomePMF`, `sprinterPMF`, `sprinterAcceptanceRate`,
  `speculativeOutcomePMF`, `speculativePMF`, `speculativeAcceptanceRate`), i.i.d. sequential
  run-length law `sprinterTokensPMF`, stopping time `sprinterStoppingTime`, and per-round FLOPs
  models (`sdFlops`, `sprinterFlops`).
- `Papers/arxiv_2502_04557/TokenDistribution.lean` — Proof of Theorem 3.1 / Appendix A.1
  (`sprinterPMF_apply`, `toReal_sprinterPMF_apply`, `sprinterPMF_eq_mix`, `finTvDist_sprinterPMF`,
  `probTvDist_sprinterPMF`, `tvDist_sprinterPMF`), Remark on zero false-positive rate and exact
  Speculative Decoding consistency (`sprinterPMF_zero_fp`, `speculativePMF_eq`), Proof of
  Theorem A.4 (`sprinterAcceptanceRate_eq_one_sub_finTvDist`,
  `sprinterAcceptanceRate_eq_one_sub_probTvDist`), Remarks A.5–A.6 on the quality-vs-acceptance
  tradeoff (`speculativeAcceptanceRate_le_sprinterAcceptanceRate`,
  `speculativeAcceptanceRate_lt_sprinterAcceptanceRate`,
  `sprinterAcceptanceRate_sub_speculativeAcceptanceRate_eq_finTvDist`), and a concrete three-token
  witness (`exists_fin_three_sprinter_tradeoff_witness`).
- `Papers/arxiv_2502_04557/ExpectedTokensAndLatency.lean` — Proof of Theorem 3.3 / Appendix A.2
  (`toReal_sprinterTokensPMF`, `expectedSprinterTokens_eq`, `expectedSprinterTokens_one_tp`,
  `tendsto_expectedSprinterTokens_nhdsWithin_one`), early/delayed rejection probabilities and
  Figure 4 delayed-token bound (`expectedDelayedTokens_eq`, `expectedDelayedTokens_le_one_of_le_half`),
  Proof of Theorem 3.4 / Appendix A.3 (`expectedSprinterStoppingTime_eq`, monotonicity in `η_FP`
  and `η_TP`, Figure 5 bound `expectedSprinterStoppingTime_gap_le_td`), FLOPs savings
  (`sdFlops_sub_sprinterFlops`, `sprinterFlops_lt_sdFlops`), and a joint parameter witness
  (`sprinter_intended_domain_witness`).
- `Papers/arxiv_2502_04557/SequentialAlgorithm.lean` — Prefix-level formalization of Algorithm 1
  and Algorithm 2 (`targetFallbackPMF`, `sprinterThresholdStepPMF`, `sprinterRoundPMF`,
  `mem_support_sprinterRoundPMF`, `sprinterRoundPMF_of_forall_not_accepts`,
  `map_firstToken_sprinterRoundPMF_idealVerifier`).
- `## Formalization Notes` — Formalization notes log (`None.`).

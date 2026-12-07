# Formalization of Rate–Distortion Theory (`arXiv:2610.22404v1`)

## Source & Attribution

- **Title**: *Aligning Information Theory and Formal Verification: A Lean Formalization of Rate-Distortion Theory*
- **Author(s)**: Fubin Yan, Ruxuan Dong, Ruoxuan Shi, Duolei Wang, Kenneth W. Shum
- **Copyright**: Copyright © 2026 Fubin Yan, Ruxuan Dong, Ruoxuan Shi, Duolei Wang, Kenneth W. Shum (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.22404 (`arXiv:2610.22404v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled definitions, concrete examples, analytical properties of
$R_I(D)$, random-coding probability estimates, finite-block and asymptotic converses, strict-rate
($R > R_I(D)$) and boundary-rate ($R = R_I(D)$) direct coding theorems, and the rate-distortion
region characterization in Fubin Yan, Ruxuan Dong, Ruoxuan Shi, Duolei Wang, and Kenneth W. Shum,
*Aligning Information Theory and Formal Verification: A Lean Formalization of Rate–Distortion Theory*
(`arXiv:2610.22404v1`, `CIEIT2026.tex`).

All theorems are proved under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) on canonical shared carriers from `Mathlib`, `TauCeti`, and
`PaperLib.InformationTheory` (including `PMF`, `PMF.pi`, `PMF.uniformFintype`, `PMF.mix`,
`InformationTheory.klDiv`, `InformationTheory.mutualInfo`, `InformationTheory.pmfShannonEntropyReal`,
`InformationTheory.DiscreteChannel`, `InformationTheory.channelMutualInfoNat`,
`InformationTheory.expectedDistortion`, `InformationTheory.rateDistortion`,
`InformationTheory.rateDistortion_attained`, `InformationTheory.convexOn_rateDistortion`,
`InformationTheory.condEntropyRVReal`, and
`InformationTheory.rateDistortion_uniformBool_hammingDistortion`).

### Conventions and Formal Alignment Notes

- **Logarithm bases**: Sections 3–6 of the source use natural logarithms (`Real.log`,
  `Real.negMulLog`, `rateDistortionFunction`), whereas Section 2 defines code rates in base 2
  (`(log_2 M) / n`). Both conventions are formalized: `codeRate`, `isAchievablePointwise`,
  `isAchievable`, `rate_distortion_theorem`, and `rateDistortionRegion` use natural nats, while
  `codeRateBits`, `hasPointwiseBitsRateBound`, `isAchievableBitsPointwise`,
  `rate_distortion_theorem_bits`, and `rateDistortionRegionBits` formalize the exact base-2
  equivalents via `codeRateBits n M hn = codeRate n M hn / Real.log 2`.
- **Bounded distortion**: Single-letter distortion `d : X → Y → NNReal` on finite alphabets
  `[Fintype X] [Fintype Y]` automatically admits a finite uniform bound `distortionBound d`
  (`le_distortionBound`), matching the remark following Theorem 5.1 in `CIEIT2026.tex`.

## Module Structure

- [Papers/arxiv_2610_22404.lean](Papers/arxiv_2610_22404/): root export module.
- [Defs.lean](Papers/arxiv_2610_22404/Defs.lean): finite-alphabet entropy, KL divergence, mutual information, induced joint
  distribution, `rateDistortionFunction`, `dMin` / `dMax`, `(n, M)` codes and sequences,
  achievability predicates (`isAchievablePointwise`, `isAchievable`, `isAchievableFidelity`),
  concrete examples, bridges to `PaperLib.InformationTheory`, and simplex attainment
  `rateDistortionFunction_attained`.
- [RateDistortionProps.lean](Papers/arxiv_2610_22404/RateDistortionProps.lean): extremal threshold bounds (`R_I(D) = ⊤` for
  `D < D_min`, `R_I(D_min) ≤ H(P)`, `R_I(D) = 0` for `D ≥ D_max`), convexity on `[D_min, ∞)`,
  strict decrease on `(D_min, D_max)`, and right continuity `rateDistortionRightContinuousAt_all`.
- [RandomCoding.lean](Papers/arxiv_2610_22404/RandomCoding.lean): `randomCodebookPMF`, `memorylessCodebookPMF`,
  `channelInfoDensityNat`, `memorylessInformationDensity`, `goodBlockPair`, `codebookEncoder`,
  `codebookCode`, i.i.d. Chebyshev good-pair concentration, Markov source-hit bound,
  change-of-measure covering bound, and average miss-probability bound.
- [Converse.lean](Papers/arxiv_2610_22404/Converse.lean): finite-block converse (`R_I(D_n) ≤ (log M) / n`), sequence and
  asymptotic converses with slack, and slack removal via right continuity (`rate_distortion_converse`,
  `rate_distortion_converse_asymptotic`).
- [Achievability.lean](Papers/arxiv_2610_22404/Achievability.lean): deterministic codebook selection, diagonal sequence
  construction, strict-rate (`R > R_I(D)`) and equality-rate (`R = R_I(D)`) direct theorems,
  base-2 direct theorems, and concrete non-vacuity checks.
- [RateDistortionTheorem.lean](Papers/arxiv_2610_22404/RateDistortionTheorem.lean): asymptotic-rate achievability
  corollaries, exact achievable-pair characterizations, combined natural-log and base-2
  rate-distortion theorems (`rate_distortion_theorem`, `rate_distortion_theorem_bits`),
  rate-distortion region characterization (`rateDistortionRegion_eq`, `rateDistortionRegionBits_eq`),
  and closed-form binary Hamming witness (`uniformBool_hamming_rate_distortion_witness`).

## Source-to-Lean Correspondence

| Source item (`CIEIT2026.tex`) | Lean declaration(s) |
|:--- |:--- |
| `(n, M)` code, block distortion, rate (Def. 2.1, Eq. (1), Sec. 5) | `RateDistortionCode`, `vectorDistortion`, `blockDistortion`, `codeRate`, `codeRateBits` |
| MSE & `2 × 3` `abs` matrix examples (Exs. 2.1 & 2.2) | `mseDistortion`, `sum_mseDistortion_eq_dist_sq`, `absDiffMatrix`, `absDiffMatrix_eq` |
| Achievability & rate-distortion region (Def. 2.2, Sec. 5) | `CodeSequence`, `isAchievablePointwise`, `isAchievable`, `rateDistortionRegion`, `rateDistortionRegion_eq` |
| Fidelity criterion remark (Remark 2.1, Sec. 2) | `isAchievableFidelity`, `isAchievableFidelity_imp_isAchievablePointwise` |
| Entropy, KL divergence, mutual info (Sec. 3) | `shannonEntropy`, `jointEntropy`, `klDivergence`, `productPMF`, `mutualInformation` |
| `R_I(D)`, `D_min`, `D_max` & attainment (Defs. 2.3 & 2.4, Sec. 4) | `expectedDistortionSingle`, `inducedJoint`, `rateDistortionFunction`, `dMin`, `dMax`, `rateDistortionFunction_attained` |
| Binary example `D_max = 0.6` (Ex. 2.3, Sec. 2.1) | `exampleBinarySource`, `exampleBinaryDistortion`, `exampleBinarySource_dMax_eq`, `exampleBinarySource_nonvacuous` |
| Strict decrease & convexity of `R_I(D)` (Thms. 2.5 & 2.6, Sec. 2.1) | `strictAntiOn_rateDistortionFunction_Ioo`, `convexOn_toReal_rateDistortionFunction`, `rateDistortionFunction_mix_le` |
| Rate-distortion theorem (Thm. 2.7 & Thm. 5.1, Sec. 2.1 & 5.7) | `rate_distortion_theorem`, `rate_distortion_theorem_bits`, `rate_distortion_achievability`, `rate_distortion_converse` |
| Finite-block & asymptotic converse (Sec. 6.1) | `rateDistortionFunction_expectedDistortion_le_codeRate`, `rateDistortionRightContinuousAt_all`, `rate_distortion_converse_asymptotic` |
| Random-coding bounds & selection (Sec. 6.2) | `exists_nat_one_sub_le_goodBlockPairProbability`, `codebookMissProbability_le_exp_neg_quarter_exp_rateGap_of_conditionalGood`, `exists_nat_forall_exists_testChannelCode_bound`, `exists_diagonalCodeSequence_of_eventually_codes` |
| Equality-rate achievability at `R = R_I(D)` (Sec. 6.3) | `exists_testChannel_strict_rate_with_distortion_slack`, `rate_distortion_zero_rate_achievable_pointwise`, `rate_distortion_achievability_at_boundary`, `rate_distortion_achievability_at_boundary_asymptotic` |

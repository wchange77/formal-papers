# Covert Multi-bit LLM Watermarking: An Information Theory and Coding Approach (`arXiv:2605.16709v2`)

Lean 4 formalization of Sidong Guo, Tyler Kann, Teodora Baluta, and Matthieu R. Bloch,
*"Covert Multi-bit LLM Watermarking: An Information Theory and Coding Approach"*
(`arXiv:2605.16709v2`).

All formalized definitions, lemmas, propositions, theorems, corollaries, and counterexamples are
proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no
axiomatized external theorems or unproven hypothesis parameters. Two statement notes concerning
Corollary 2 (source TeX label `corollary 5.2`) and `appendix.tex:182` are documented with
compiling counterexamples and sharp repairs under `## Formalization Notes` below. Section V of the
paper reports empirical LLM experiments (LLaDA-8B / C4 News BER and total-variation plots in
Figure 2) rather than mathematical theorems and is outside the theorem-proving scope.

## Source & Attribution

- **Title**: *Covert Multi-bit LLM Watermarking: An Information Theory and Coding Approach*
- **Author(s)**: Sidong Guo, Tyler Kann, Teodora Baluta, Matthieu R. Bloch
- **Copyright**: Copyright © 2026 Sidong Guo, Tyler Kann, Teodora Baluta, Matthieu R. Bloch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.16709 (`arXiv:2605.16709v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results & Source Mapping

| Source item (`Twocolumn.tex` / `appendix.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Block-autoregressive LLM law (`Twocolumn.tex:114-118`) | `blockAutoregressivePMF`, `blockAutoregressivePMF_apply` | `Model.lean` |
| Base memoryless law & block codes (`Twocolumn.tex:120-205`, Figure 1) | `stateSeqPMF`, `baseJointPMF`, `WatermarkBlockCode`, `inducedMsgJointPMF`, `inducedCodeJointPMF`, `watermarkAvgError`, `watermarkMaxCovertTV`, `IsAchievableRatePair`, `covertWatermarkCapacity` | `Model.lean` |
| Single-letter optimization (`Twocolumn.tex:210-216`) | `singleLetterJointPMF`, `IsCovertSingleLetter`, `miUX`, `miUS`, `miUXGivenS`, `singleLetterCapacity` | `Model.lean` |
| Soft covering lemma (Lemma 3, `appendix.tex:18-28`) | `softCovering_expected_tvDist_le_exp`, `strong_softCovering_prob_le_exp_exp` (and paper wrappers `softCovering_expected_bound`, `softCovering_strong_bound`) | `PaperLib.InformationTheory.ChannelCapacity.SoftCovering`, `LikelihoodEncoder.lean` |
| Likelihood encoder & expected TV bound (`appendix.tex:5-14, 30-52`) | `likelihoodEncPMF`, `tildeJointPMF`, `idealJointPMF`, `expected_pmfTVDist_tilde_ideal_le_exp` | `LikelihoodEncoder.lean` |
| Joint typicality decoding & expected reliability (`appendix.tex:13, 68-82`) | `typicalityDecoder`, `typicalityErrorEvent`, `detWatermarkCode`, `binAvgPMF`, `tilde_error_prob_tendsto_zero`, `expected_watermarkAvgError_detWatermarkCode_le` | `TypicalityDecoding.lean` |
| Strong soft-covering concentration (`appendix.tex:53-67`) | `condThresholdSet`, `expected_binAvgPMF_tvDist_le_exp`, `prob_binAvgPMF_tvDist_gt_le_exp_exp` | `StrongSoftCovering.lean` |
| Achievability of Theorem 1 & binary witness (`appendix.tex:2-84`) | `isAchievableRatePair_of_isCovertSingleLetter`, `singleLetterCapacity_le_covertWatermarkCapacity`, `exists_bool_achievable_watermark_rate` | `Achievability.lean` |
| Finite-blocklength GP & covertness converse bounds (`appendix.tex:85-149`) | `UTime`, `converse_gp_bound`, `converse_covert_bound` | `ConverseBounds.lean` |
| Time-sharing, Carathéodory reduction & Theorem 1 converse (`appendix.tex:85-149`) | `timeSharedJointPMF`, `exists_covertSingleLetter_of_isAchievableRatePair`, `covertWatermarkCapacity_le_singleLetterCapacity`, `exists_maximizer_singleLetterCapacity` | `Converse.lean` |
| Theorem 1 capacity & rate-key region (`Twocolumn.tex:210-231`) | `covertWatermarkCapacity_eq_singleLetterCapacity`, `isAchievableRatePair_iff_exists_singleLetter`, `covert_watermark_capacity_theorem` | `MainTheorem.lean` |
| Corollary 2 binary-pair token model, binary-Markov converse & `V = 3` witnesses (`Twocolumn.tex:248-268`, `appendix.tex:150-185`) | `TokenPair`, `pairStatePMF`, `pairTokenChannel`, `corollary_5_2_binary_token_singleLetter`, `binary_markov_converse_of_card_le_two`, `singleLetterCapacity_pairToken`, `exists_binary_pair_counterexample_unconstrained_and_condEntropy`, `corollary_5_2_binary_token_operational` | `BinaryCorollary.lean`, `MainTheorem.lean` |
| CMDP formulation, augmented-state update, duality & Algorithm 1 (`Twocolumn.tex:287-356`, Table I, Algorithm 1) | `cmdpTransition`, `cmdpTransition_apply`, `IsFeasibleCMDPPolicy`, `cmdpOptimalValue`, `cmdpLagrangian`, `primalDualUpdate`, `primalDualTrajectory`, `cmdpPrimalDualUpdate_fixedPoint_optimal`, `exists_bool_cmdp_pos_optimalValue_and_saddle_point`, `exists_bool_cmdp_twoBlock_pos_optimalValue_and_saddle_point` | `CMDP.lean` |
| Polar transform, modified SC rule, decoders & OTP masking (`Twocolumn.tex:358-408`) | `polarBaseMatrix`, `polarMatrix`, `polarMatrix_mul_self`, `polarTransform_involutive`, `polarMsgSet`, `scBitCondPMF`, `scSequentialPMF`, `scSequentialPMF_eq_restrictedCondPMF`, `scRule_modified_marginalization`, `scBitArgmaxDecoder`, `mapDecoder_min_error`, `polar_channel_bijection`, `otpMask_uniform_indep`, `polarWatermarkBlockCode`, `exists_polarWatermarkBlockCode_p1_nonempty` | `PolarCode.lean` |

## Module Map

- `Papers/arxiv_2605_16709.lean`: package root re-exporting all formalization modules.
- `Papers/arxiv_2605_16709/Model.lean`: block-autoregressive LLM model, watermarking block codes,
  metrics, operational capacity, and single-letter optimization formulation.
- `Papers/arxiv_2605_16709/LikelihoodEncoder.lean`: likelihood encoder and exponential
  total-variation bounds between induced and ideal codebook distributions.
- `Papers/arxiv_2605_16709/TypicalityDecoding.lean`: joint typicality decoder, deterministic
  bin codebooks, and expected decoding error decay.
- `Papers/arxiv_2605_16709/StrongSoftCovering.lean`: McDiarmid bounded-differences doubly
  exponential concentration for the key-averaged output distribution.
- `Papers/arxiv_2605_16709/Achievability.lean`: Markov derandomization, diagonalization,
  achievability of Theorem 1, and concrete `Bool` witness.
- `Papers/arxiv_2605_16709/ConverseBounds.lean`: finite-blocklength Gelfand–Pinsker and
  total-variation covertness converse inequalities.
- `Papers/arxiv_2605_16709/Converse.lean`: time-sharing, Carathéodory support reduction, simplex
  compactness, joint `(R, R_K)` converse, and capacity attainment.
- `Papers/arxiv_2605_16709/BinaryCorollary.lean`: binary-pair token model, balanced-partition
  achievability, binary-Markov converse, unconstrained capacity `= 1`, and `V = 3` witnesses.
- `Papers/arxiv_2605_16709/CMDP.lean`: multi-block CMDP formulation, Lagrangian duality, and
  primal-dual policy gradient update.
- `Papers/arxiv_2605_16709/PolarCode.lean`: polar transform, modified successive-cancellation
  encoding/decoding, MAP optimality, and one-time-pad masking.
- `Papers/arxiv_2605_16709/MainTheorem.lean`: top-level Theorem 1 capacity & rate-key region
  characterization and operational Corollary 2 assembly.

### Supporting Reusable Infrastructure

- `PaperLib.InformationTheory.Entropy.Continuity`: alphabet-independent conditional Shannon
  entropy total-variation continuity (`abs_condEntropyRVReal_sub_le_tvDist`), mutual-information
  continuity, and Carathéodory support reduction for finite joint PMFs.
- `PaperLib.InformationTheory.Entropy.LetterTypicality`: finite-alphabet strongly/jointly typical
  sequences (`jointLetterTypicalSet`), AEP bounds, and random-codebook joint typicality decay.
- `PaperLib.InformationTheory.ChannelCapacity.SoftCovering`: expected TV soft-covering decay
  (`softCovering_expected_tvDist_le_exp`) and Cuff-style doubly-exponential concentration
  (`strong_softCovering_prob_le_exp_exp`).

## Formalization Notes

- **Intermediate conditional-entropy inequality in Corollary 2 (`appendix.tex:182`, `arXiv:2605.16709v2`)**:
  Under the uniform binary-pair model of Corollary 2 (source TeX label `corollary 5.2`;
  `X ∈ {1, …, V}`, `S` uniform over unordered pairs `{i, j}`, `P_{X|S={i,j}}` uniform on
  `{i, j}`), the intermediate inequality `H_2(U | S) ≤ ⌊V^2/4⌋ / C(V, 2)` displayed at
  `appendix.tex:182` does not hold for `V ≥ 3`: at `V = 3` (`TokenPair 3`), taking `U = Bool`
  independent of `(X, S)` via `q_x = P(U = 1 | X = x) = 1/2` satisfies `IsCovertSingleLetter`
  and the Markov condition `S — X — U` (`I(U; S | X) = 0`), while
  `H_2(U | S) = 1 > 2/3 = ⌊3^2/4⌋ / C(3, 2)`.
  `Papers.arxiv_2605_16709.exists_binary_pair_counterexample_unconstrained_and_condEntropy`
  (`Papers/arxiv_2605_16709/BinaryCorollary.lean`) and
  `Papers.arxiv_2605_16709.exists_binary_pair_operational_errata_witnesses`
  (`Papers/arxiv_2605_16709/MainTheorem.lean`) formalize this `V = 3` counterexample, and
  `binary_markov_converse` / `binary_markov_converse_of_card_le_two` establish the sharp converse
  directly via coordinate-wise Jensen–Shannon convexity of `H_2(U | S) - H_2(U | X)`.
- **Binary-Markov restriction vs. unrestricted Theorem 1 capacity in Corollary 2 (`Twocolumn.tex:245, 248-268`, `appendix.tex:170-185`, `arXiv:2605.16709v2`)**:
  `Twocolumn.tex:245` introduces Corollary 2 (source TeX label `corollary 5.2`) as computing the
  achievable rate under the setting of Theorem 1, while `appendix.tex:170-185` derives the upper
  bound `R ≤ ⌊V^2/4⌋ / C(V, 2)` (limit `1/2` as `V → ∞`) under the additional restrictions
  `|U| = 2` and the Markov chain `S — X — U` (`I(U; S | X) = 0`). Without those restrictions,
  taking `U = X` (`|U| = V`), `p_{U|S}(u | s) = P_{X|S}(u | s)`, and `W(x | u, s) = 1{x = u}`
  satisfies `IsCovertSingleLetter` and attains `I(U; X) - I(U; S) = H_2(X | S) = 1` bit/token for
  every `V ≥ 2`, strictly exceeding `⌊V^2/4⌋ / C(V, 2)` for all `V ≥ 3` (e.g., `1 > 2/3` at
  `V = 3`, proved in `singleLetterCapacity_pairToken`, `covertWatermarkCapacity_pairToken`,
  `binary_pair_rate_lt_covertWatermarkCapacity`, and
  `exists_binary_pair_counterexample_unconstrained_and_condEntropy`). Accordingly,
  `Papers.arxiv_2605_16709.corollary_5_2_binary_token_operational` formalizes operational
  achievability of `⌊V^2/4⌋ / C(V, 2)` (with `R_K = R` and limit `1/2`), the sharp converse
  under `|U| ≤ 2` and `S — X — U`, and the unrestricted Theorem 1 capacity `1`.
- **Finite state and token alphabets in Theorem 1 (`Twocolumn.tex:120-126, 210-231`)**:
  While `Twocolumn.tex` writes the per-position state space abstractly as the probability simplex
  `S_t ∈ Δ^V` over the finite vocabulary `X ∈ [1 : V]`, the discrete information-theoretic proof
  of Theorem 1 (finite-support soft covering, letter typicality, and discrete sums/entropies over
  `S` and `X`) operates on finite alphabets. Accordingly, `Model.lean`, `Achievability.lean`,
  `Converse.lean`, and `MainTheorem.lean` formalize Theorem 1 under the standard finite-alphabet
  assumptions `[Fintype S]` and `[Fintype X]`, which directly cover discrete distributions over
  finitely supported state ensembles such as the uniform binary-pair model of Corollary 2.
- **Alphabet-independent conditional entropy continuity**: In the Appendix B covertness converse
  (`appendix.tex:118-122`), the alphabet size of the context variable `A_i = (X^{i-1}, S^{i-1},
  S_{i+1}^n)` grows exponentially in the blocklength `n`, so applying plain joint-entropy TV
  continuity does not directly yield `o(n)` decay without assuming `σ_n = o(1/n)`. Using the
  alphabet-independent conditional-entropy TV continuity theorem `abs_condEntropyRVReal_sub_le_tvDist`
  (which scales with `log |X|` rather than `log |A_i|`), `ConverseBounds.lean` establishes the
  `o(n)` converse bound cleanly under the stated `σ_n → 0` assumption alone.
- **Time-sharing variable convention**: `appendix.tex:123` writes `S ≜ (S_Q, Q)` alongside
  `U ≜ U_Q`; because the state marginal must match `P_S` (independent of `Q`), `Converse.lean`
  absorbs `Q` into the auxiliary variable `U ≜ (Q, U_Q)` and preserves `(S_Q, X_Q) ~ P_{XS}`.

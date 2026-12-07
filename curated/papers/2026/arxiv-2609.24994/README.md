# Feedback Coding Enables Inference-Time Covert Agentic Communication (`arXiv:2609.24994v1`)

Lean 4 formalization of the mathematical framework, Burnashev Adaptive Posterior Matching (BAM)
feedback-coding protocol, cryptographic security reduction, and multi-turn conversational
composition from `arXiv:2609.24994v1`.

## Source & Attribution

- **Title**: *Feedback Coding Enables Inference-Time Covert Agentic Communication*
- **Author(s)**: Sidong Guo, Sajani Vithana, Atefeh Gilani, Lalitha Sankar, Oliver Kosut, Flavio P. Calmon
- **Copyright**: Copyright © 2026 Sidong Guo, Sajani Vithana, Atefeh Gilani, Lalitha Sankar, Oliver Kosut, Flavio P. Calmon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.24994 (`arXiv:2609.24994v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Computability.PseudorandomFunctionHypothesis` (`PaperLib.Computability.Complexity.PseudorandomFunction`), passed explicitly as a `Prop` hypothesis binder to `Papers.arxiv_2609_24994.exists_bamBlackBoxStegoScheme_isCryptographicallySecure_of_pseudorandomFunctionHypothesis` and to the conditional branch of `Papers.arxiv_2609_24994.exists_bam_security_instantiation`. Asymptotic PRF security statements take explicit `Computability.IsSecurePRF` or `Computability.IsPRFIndistinguishableWith` hypotheses, and random-oracle instantiations (`Papers.arxiv_2609_24994.isCryptographicallySecure_bamBlackBoxStegoScheme_randomOracle`) hold unconditionally under standard Lean axioms.

## Scope

- **Formalized mathematical content**:
  - **Section 3 (System Framework & Threat Model)**: base-2 Kullback–Leibler divergence on `PMF`
    (`pmfKLDivBits`, `pmfKLDivBitsReal`), inference-time LLM channels (`LLMChannel`,
    `cleanNextToken`, `stegoNextToken`, `cleanTranscript`), receiver-black-box steganographic
    schemes (`BlackBoxStegoScheme`), `δ`-reliability and the finite-length reliability function
    (`messageErrorProb`, `IsDeltaReliable`, `reliabilityFunction`), embedding rate
    (`embeddingRate`), passive `σ`-security on average (`IsSigmaSecureOnAverage`,
    `IsPerfectlySecureOnAverage`), per-token optimal-transport total-variation marginal bounds
    (`HasOTMarginalDeviation`), and circuit-grounded adaptive API cryptographic security
    (`APIAdversary`, `stegoDistinguishingAdvantage`, `IsPolyTimeAdversaryFamily`,
    `IsCryptographicallySecure`).
  - **Section 4 & Appendices D.2, E (Feedback Coding & BAM Protocol)**: circular angle embeddings
    on `AddCircle (2 * Real.pi)` and geodesic shift invariance (`dist_decodedSymbolAngle_eq_otCost`),
    zero-padded context windows (`contextWindow`), three-block digest expansion (`expandDigest`,
    `exists_dyadicKeyIndexSampler`), circular optimal-transport couplings (`optimalOTPlan`,
    `otStegoSampler`) and exact key-marginal preservation (`bind_otStegoSampler_eq_base`),
    normalized contaminated mixture-Laplace likelihoods (`mixtureLaplace`,
    `integral_mixtureLaplace_abs_eq_one`), posterior-matching codebook generation
    (`cumulativeBelief`, `pmCodeword`) with continuous and discrete uniformity
    (`sum_mul_pmDitherMass_eq`, `sum_mul_pmCodeword_prob_eq_inv`), Bayesian posterior updates,
    antipodal confirmation symbols and NACK attenuation (`nackAttenuate`), the two-phase
    `BAMProtocol` tracker (`stepBAMTracker`, `runBAMTracker`), exact encoder-decoder
    synchronization (`bamEncoder_tracker_eq_decoder_tracker`), and single-phase / fixed-length
    ablation decoders (`bamOnePhaseDecode`, `bamFixedLengthDecode`).
  - **Section 5 & Appendices A, B (Cryptographic Security Analysis — Theorem 1 & Asymptotic Reduction)**:
    bounded-domain PRF side-information schedules (`BAMPRFDomain`, `bamOracleTranscript`),
    single- and multi-session `BlackBoxStegoScheme` instantiations (`bamSingleSessionScheme`,
    `bamBlackBoxStegoScheme`), nonce-visible Real, Random-Function, and Clean adaptive API games,
    the explicit simulated PRF distinguisher (`bamPRFDistinguisher`) and game-hop identity
    (`bamReal_sub_bamRF_eq_prfAdvantage`), fresh random-oracle evaluation on collision-free session
    nonces and per-token total-variation hybrid bounds (`bamRF_sub_bamClean_le`), finite-security
    Theorem 1 (`bam_security_reduction`, `exists_prfDistinguisher_bam`,
    `stegoDistinguishingAdvantage_bamBlackBoxStegoScheme_le`,
    `bam_security_reduction_otTwoPhaseLLMChannel`), explicit compilation of polynomial-time
    `APIAdversary` families and BAM token-step circuits into `Computability.OracleCircuit`
    distinguishers (`isPolyCircuitDistinguisherFamily_runAPIAdversary`,
    `exists_canonical_distinguisher_bamPRFDistinguisher_nonce`,
    `isPolyCircuitDistinguisherFamily_bamPRFDistinguisher`), and asymptotic cryptographic security
    corollaries (`isNegligible_bamNonceAdvantage`, `isNegligible_bamStegoAdvantage`,
    `isCryptographicallySecure_bamBlackBoxStegoScheme`,
    `isCryptographicallySecure_bamBlackBoxStegoScheme_bitstringPRF`,
    `exists_bamBlackBoxStegoScheme_isCryptographicallySecure_of_pseudorandomFunctionHypothesis`,
    `isCryptographicallySecure_bamBlackBoxStegoScheme_randomOracle`, and the joint concrete
    witness `exists_bam_security_instantiation`).
  - **Section 6, Section 7.2.2 & Appendix F.1 (Covert Agentic Conversation)**: alternating
    two-agent dialogue environments and private-instruction isolation (`DialogueEnvironment`,
    `effectiveTurnInput`), Case I (`n ≤ τ`) and Case II (`n > τ`) adaptive conversational turn
    stopping (`classifyConversationalTurn`, `runBAMTracker_committed_isSome_iff_exists_accept`),
    distortion-free adaptive turn generation (`adaptiveBAMTurn_eq_cleanTranscript`), finite
    `R`-turn and asymptotic multi-turn hybrid security composition
    (`distinguishing_advantage_runMultiTurnDialogue_le_sum`,
    `isNegligible_multiTurnDialogue_advantage`), non-dyadic uniform legal-move source coding
    (`movePayloadBits`), and conversation-level evaluation metrics (`convBitsPerToken`,
    `convMessageErrorRate`, `convDialogueErrorRate`, `convAvgPayloads`, `convTokenEfficiency`).
- **Experimental plots**: Neural language model simulation plots, Sinkhorn runtime measurements,
  Monte Carlo KL curves, and qualitative LLM-judge transcripts in Section 7 and Appendices C, D.1,
  F.2–F.4 are empirical plots and evaluations rather than mathematical theorems; all mathematical
  metric definitions and analytical properties underlying those sections are formalized.

## Formalization Notes

None.

## Module Map

| Module | Source Sections | Description |
| :--- | :--- | :--- |
| `Papers/arxiv-2609.24994/OptimalTransport.lean` | §4.2.2–4.2.3, App. C | Circular angles, geodesic cost shift invariance, context window, 3-block digest expansion, circular OT channel synthesis, and mixture-Laplace likelihood |
| `Papers/arxiv-2609.24994/Defs.lean` | §3.1–3.4, §5.2, App. B | Base-2 KL divergence, `LLMChannel`, `BlackBoxStegoScheme`, reliability, rate, passive `σ`-security, OT marginal TV deviation, and circuit-based adaptive API security |
| `Papers/arxiv-2609.24994/Protocol.lean` | §4.2–4.3, App. D.2, App. E | Posterior matching, continuous/discrete dither uniformity, Bayesian updates, antipodal ACK/NACK confirmation, two-phase `BAMProtocol`, synchronization, and ablation baselines |
| `Papers/arxiv-2609.24994/Security.lean` | §5.1, App. A, App. B | Bounded PRF domain, BAM `BlackBoxStegoScheme` instantiations, Real/RF/Clean games, finite Theorem 1 (`bam_security_reduction`), and exact-OT (`η = 0`) bounds |
| `Papers/arxiv-2609.24994/AdversaryCompilation.lean` | §3.4, §5.2 | Domain/digest `BitCodec` constructions, `CanonicalQueriesAt`, `IsPolyTimeOracleSimulator`, and compilation of `APIAdversary` to `Computability.OracleCircuit` |
| `Papers/arxiv-2609.24994/BAMCircuits.lean` | §5.2, App. B | `IsRealizedByBAMTokenCircuits`, `IsPolyTimeBAMChannel`, `IsPolyTimeNonceCodec`, and explicit `bamNonceSimCirc` oracle simulator circuits |
| `Papers/arxiv-2609.24994/BAMCompilation.lean` | §5.2, App. B | Polynomial-size compilation of `bamNonceOracle`, lifted transcript adversaries, and `bamPRFDistinguisher` |
| `Papers/arxiv-2609.24994/CryptoReduction.lean` | §5.2, App. B | PRF transfer across codecs, `PseudorandomFunctionHypothesis` length resizing, asymptotic BAM security reductions, and joint non-vacuity witness |
| `Papers/arxiv-2609.24994/Conversation.lean` | §6, §7.2.2, App. F.1 | Two-agent dialogue setup, Case I/II adaptive turn stopping, multi-turn hybrid composition security, legal-move source coding, and dialogue evaluation metrics |
| `Papers/arxiv-2609.24994.lean` | All | Top-level umbrella module re-exporting all formalization modules |

Companion general complexity and circuit-security infrastructure added in `PaperLib`:
- `PaperLib/Computability/Complexity/Negligible.lean`: polynomially bounded functions
  (`Computability.IsPolyBounded`), negligible functions (`Computability.IsNegligible`), uniform
  birthday collision probability (`Computability.collisionProbUniform`), and keyed PRF advantage
  with fresh uniform function evaluation (`Computability.prfAdvantage`,
  `Computability.uniformFintype_fun_eval_notMem`).
- `PaperLib/Computability/Complexity/PseudorandomFunction.lean`: multi-output Boolean circuit
  combinators and DNF synthesis (`BooleanCircuit.MultiCircuit.par`, `mux`, `ofFiniteFun`,
  `hasCircuitSize_eval`), faithful bit codecs (`Computability.BitCodec`), probabilistic oracle
  circuits (`Computability.OracleCircuit`), polynomial-size circuit distinguisher families
  (`Computability.IsPolyCircuitDistinguisherFamily`), PRF security notions
  (`Computability.IsPRFIndistinguishableWith`, `Computability.IsPolyCircuitEval`,
  `Computability.IsSecurePRF`), and the asymptotic PRF existence assumption
  (`Computability.PseudorandomFunctionHypothesis`).

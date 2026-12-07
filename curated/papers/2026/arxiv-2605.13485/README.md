# Formalization of `arXiv:2605.13485v1`

Formal Lean 4 (`v4.36.0`, module system) development of **Effective Context in Transformers: An Analysis of Fragmentation and Tokenization** (`arXiv:2605.13485v1`), constructed strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Effective Context in Transformers: An Analysis of Fragmentation and Tokenization*
- **Author(s)**: Amirmehdi Jafari Fesharaki, Mohammadamin Rami, Aslan Tchamkerten
- **Copyright**: Copyright © 2026 Amirmehdi Jafari Fesharaki, Mohammadamin Rami, Aslan Tchamkerten (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.13485 (`arXiv:2605.13485v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- **Standard Lean axioms only**: Every declaration across all nine Lean modules compiles with `0` `sorry`s and relies strictly on `propext`, `Classical.choice`, and `Quot.sound`.
- **Sections covered**: Every theoretical definition, lemma, proposition, theorem, corollary, proof argument, and theoretical TikZ example in Sections 2–4 and Appendices A–B is formalized faithfully:
  - Section 2 (Background): two-sided stationary/ergodic/cyclostationary processes, $k$-th order Markov chains via block conditional independence, base-2 conditional entropies and finite-context predictors, optimal population log-loss (Equation (1)), Gibbs optimality, Markov saturation, and Birkhoff empirical log-loss convergence.
  - Section 3 (Fragmentation) & Appendix A.1: fixed-length injective fragmentation maps (Definition 3.1), cyclostationarity, optimal fragmented loss (Equation (2)), phase randomization (Equation (3)), the Fragmentation Theorem (Theorem 3.1), empirical Birkhoff convergence (Section 3 footnote), Figure 2 (`101` phase ambiguity), and an explicit ergodic `0`-th order Markov witness demonstrating a strict fragmentation gap.
  - Section 4 (Tokenization, worst-case transfer) & Appendices A.2–A.3: prefix-closed vocabularies, left-to-right greedy parser `greedyParse`, Figure 4, canonical two-sided stationary tokenized process `tokenizedLaw` constructed via Kac/Palm periodic-wrap empirical cylinder limits and countable Kolmogorov extension, Palm expectation identity, optimal tokenized loss and compression rate, predictor transfer (Theorem 4.1), and Corollary 4.2.
  - Section 4 (Tokenization, typical span) & Appendix A.4: typical source span (Definition 4.1) and Tokenization Gain (Theorem 4.3).
  - Appendix B (Typical Heavy-Hitting Tokenizers): Assumption 1, Definition B.1, Assumption 2, Definition B.2, Lemmas B.1, B.3, B.4, and B.5, Corollary B.2, Theorem B.6, and a joint non-vacuity witness on a genuine non-i.i.d. 1st-order `δ = 1/3` binary Markov chain.
- **Theorem 4.1 terminal-token boundary counterexample & sharp repairs**: As documented in [Formalization Notes](#formalization-notes), the literal unguarded finite-sequence empirical bound fails when the final emitted token has extension set equal to the entire alphabet (`Papers.arxiv_2605_13485.literal_predictor_transfer_false`, verified alongside `nonvacuous_predictorTransfer_witness` under standard Lean axioms). Both sharp finite-sequence repairs (`predictor_transfer_interior` and `predictor_transfer_of_nonfull_last`) and the full stationary asymptotic transfer identity (`tokPopulationLossReal_transferPredictor_eq`) are proved in full, leaving Corollary 4.2, Theorem 4.3, and Appendix B completely intact.
- **Explicit external assumption (Assumption 2)**: Appendix B relies on the learned-dictionary coverage property cited from Rajaraman et al. (2024), passed explicitly as the hypothesis predicate `Papers.arxiv_2605_13485.TypicalLZWCoverage` rather than as an axiom.
- **Standing non-degeneracy parameters**: Tokenizer window lengths satisfy `1 ≤ w` (explicit in Section 4) and source alphabets satisfy `2 ≤ Fintype.card 𝒴` where division by $\log_2 |\mathcal{Y}|$ or $\log_2(1/\delta)$ occurs (`compressionRate`, Theorem 4.3, Appendix B); unnormalized bounds without `2 ≤ |𝒴|` (`tokenization_gain_unnormalized`) are also provided. Theorem `exists_typicalEffectiveContext` (Theorem B.6) generalizes $\beta \in (0, 1)$ to all $0 < \beta$.
- **Empirical / experimental sections**: Neural-network training experiments, architecture/hyperparameter descriptions, and empirical diagnostic plots (Figures 1, 3, and 5, as well as the experimental appendix plots) report experimental measurements rather than deductive mathematical statements and are out of scope for formalization.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2605_13485/Defs.lean) | Two-sided stationary/ergodic/cyclostationary processes, $k$-th order Markov chains, base-2 entropies, finite-context predictors, optimal loss, Birkhoff empirical convergence |
| [Fragmentation.lean](Papers/arxiv_2605_13485/Fragmentation.lean) | `FragmentationMap`, `fragmentedProcess`, `phaseRandomizedProcess`, `fragmentation_theorem`, Figure 2 example, strict-gap i.i.d. witness |
| [GreedyVocab.lean](Papers/arxiv_2605_13485/GreedyVocab.lean) | `GreedyVocab`, `Token`, `greedyMatchAux`, `greedyParse`, `IsGreedyAdjacent`, `IsValidTokenWindow`, `worstCaseSpan`, Figure 4 example |
| [GreedyTokenizer.lean](Papers/arxiv_2605_13485/GreedyTokenizer.lean) | Kac/Palm projective-limit measure `tokenizedLaw`, stationarity, a.e. greedy adjacency, `palmExpectation_tokenizedLaw`, `optimalTokLoss`, `compressionRate` |
| [PredictorTransferBase.lean](Papers/arxiv_2605_13485/PredictorTransferBase.lean) | `sufWindow`, `seqExtendPMF`, `stopFactor`, `transferPredictorOfSuffix`, `transferPredictor`, sharp repairs `predictor_transfer_interior` and `predictor_transfer_of_nonfull_last` |
| [PredictorTransfer.lean](Papers/arxiv_2605_13485/PredictorTransfer.lean) | Literal Theorem 4.1 disproof (`literal_predictor_transfer_false`), `tokPopulationLossReal_transferPredictor_eq`, Corollary 4.2 (`tok_no_loss`) |
| [TokenizationGain.lean](Papers/arxiv_2605_13485/TokenizationGain.lean) | `IsTypicalSourceSpan`, `typicalContextPredictor`, `tokenization_gain_unnormalized`, `tokenization_gain`, `tokenization_gain_of_isKthOrderMarkov` |
| [TypicalHeavyHittingBase.lean](Papers/arxiv_2605_13485/TypicalHeavyHittingBase.lean) | `HasKthOrderMarkovKernel`, `IsDeltaPositiveKernel`, `wordTransitionProb`, `pMax`, stationary 1st-order `δ = 1/3` binary Markov chain (`boolMarkovKernel`, `boolMarkovLaw`) |
| [TypicalHeavyHitting.lean](Papers/arxiv_2605_13485/TypicalHeavyHitting.lean) | Appendix B coverage/heavy-hitting/span/rate lemmas, `exists_typicalEffectiveContext`, and joint non-vacuity witness |

## Paper-to-Lean Correspondence

| Paper Reference | Lean Declaration(s) in `Papers.arxiv_2605_13485` | Status |
| :--- | :--- | :--- |
| Section 2 ($k$-th order Markov definition) | `IsKthOrderMarkov`, `IsKthOrderMarkov.condExp_indicator_eq` | Verified |
| Section 2 (Cyclostationarity definition) | `IsTwoSidedCyclostationary`, `IsTwoSidedCyclostationary.identDistrib_fin` | Verified |
| Section 2.1 (Population log-loss) & Equation (1) | `ContextPredictor`, `sourceLossENNReal`, `sourceLossReal`, `optimalSourceLoss` | Verified |
| Section 2.1 (Empirical-to-population log-loss) | `empiricalLossENNReal`, `empiricalLossReal`, `tendsto_ae_empiricalSourceLoss` | Verified |
| Section 2.1 (Optimal loss equals conditional entropy) | `optimalSourceLoss_eq_condEntropy2`, `exists_optimal_sourcePredictor` | Verified |
| Section 2.1 (Markov loss saturation) | `optimalSourceLoss_antitone`, `optimalSourceLoss_eq_of_isKthOrderMarkov` | Verified |
| Figure 2 (Motivating fragmentation example) | `motivatingFragMap`, `motivatingExample_context_101`, `motivatingSource_strict_fragmentation_gap` | Verified |
| Definition 3.1 (Fragmentation) | `FragmentationMap`, `FragmentationMap.card_le_pow`, `fragmentedProcess`, `fragmentString` | Verified |
| Section 3 (Fragmented population loss & footnote) & Equation (2) | `fragPopulationLossENNReal`, `fragPopulationLossReal`, `optimalFragLoss`, `tendsto_ae_empiricalFragLoss` | Verified |
| Equation (3) (Appendix A.1, phase-randomized loss) | `phaseRandomizedProcess`, `isTwoSidedStationary_phaseRandomizedProcess`, `optimalFragLoss_eq_mul_condEntropy2` | Verified |
| Theorem 3.1 (Fragmentation) | `contextDeficit`, `phaseAmbiguity`, `fragmentation_theorem`, `exists_strict_fragmentation_gap` | Verified |
| Section 4 (Greedy tokenization & worst-case span) | `GreedyVocab`, `Token`, `greedyParse`, `decodeTokens_greedyParse`, `IsValidTokenWindow`, `worstCaseSpan` | Verified |
| Figure 4 (Greedy tokenization example) | `figGreedyVocab`, `figGreedyParse_eq` | Verified |
| Section 4 (Stationary tokenized process & compression rate $R_{\mathcal{Z}}$) | `tokenizedLaw`, `isTwoSidedStationary_tokenizedCoord`, `ae_isGreedyAdjacent_tokenizedLaw`, `palmExpectation_tokenizedLaw`, `tokPopulationLossReal`, `optimalTokLoss`, `expectedTokenLen`, `compressionRate` | Verified |
| Theorem 4.1 (Predictor transfer) | `literal_predictor_transfer_false` (counterexample), `nonvacuous_predictorTransfer_witness`, `predictor_transfer_interior`, `predictor_transfer_of_nonfull_last`, `tokPopulationLossReal_transferPredictor_eq` | Terminal-token case disproved & repaired ([Formalization Notes](#formalization-notes)) |
| Corollary 4.2 (No-loss transfer) | `tok_no_loss`, `tok_no_loss_of_isKthOrderMarkov` | Verified |
| Definition 4.1 (Typical source span) | `IsTypicalSourceSpan`, `isTypicalSourceSpan_zero_worstCaseSpan` | Verified |
| Theorem 4.3 (Tokenization gain) | `tokenization_gain_unnormalized`, `tokenization_gain`, `tokenization_gain_of_isKthOrderMarkov` | Verified |
| Assumption 1 & Appendix B ($p_{\max}$ lower bound) | `HasKthOrderMarkovKernel`, `IsDeltaPositiveKernel`, `wordTransitionProb`, `pMax`, `pow_le_pMax_of_isDeltaPositive` | Verified |
| Definition B.1 (Typical $M_\beta$-coverage) | `highProbSubstrings`, `nextSourceSymbol`, `HasTypicalMbetaCoverage` | Verified |
| Assumption 2 (Typical LZW coverage) | `TypicalLZWCoverage` | Explicit hypothesis predicate |
| Definition B.2 (Typical heavy-hitting tokenizer) | `IsTypicallyHeavyHitting` | Verified |
| Lemma B.1 | `typicalHeavyHitting_of_typicalMbetaCoverage` | Verified |
| Corollary B.2 | `exists_typicalHeavyHitting_of_typicalLZWCoverage` | Verified |
| Lemma B.3 | `effectiveMinTokenLen`, `longTokens_of_typicalHeavyHitting` | Verified |
| Lemma B.4 | `targetSpan`, `typicalSourceSpan_of_typicalHeavyHitting` | Verified |
| Lemma B.5 | `rateBound_of_typicalHeavyHitting` | Verified |
| Theorem B.6 | `exists_typicalEffectiveContext`, `exists_joint_nonvacuous_effective_context_witness` | Verified |

## Formalization Notes

This section records a local statement discrepancy encountered while formalizing Amirmehdi Jafari Fesharaki, Mohammadamin Rami, and Aslan Tchamkerten, *Effective Context in Transformers: An Analysis of Fragmentation and Tokenization* (`arXiv:2605.13485v1`), together with the corresponding counterexample and sharp repairs verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Terminal-Token Boundary Case in Theorem 4.1

- **Source location**: Section 4 (Theorem 4.1) and Appendix A.2 (Proof of Theorem 4.1).
- **Source statement**: For a fixed tokenizer $\Pi_{\mathcal{Z}}$, window length $w \ge 1$, worst-case source span $w_s := w_s(w)$, and strictly positive predictor $q \in \mathcal{Q}_{w_s}^{\mathcal{Y}}$ ($\forall y, c,\, q(y \mid c) \ge \lambda_q > 0$), there exists a token predictor $\tilde q \in \mathcal{Q}_w^{\mathcal{Z}}$ such that for every finite source string $y_1^n$,
  \[
      \ell(\tilde q; \Pi_{\mathcal{Z}}(y_1^n)) = \ell(q; y_1^n) + O(1).
  \]

#### Discrepancy

In the proof (Appendix A.2), the authors observe correctly that every *interior* emitted token $z_i$ ($i < m$) cannot satisfy $\mathrm{Ext}_{\mathcal{Z}}(z_i) = \mathcal{Y}$, because otherwise the immediately following source symbol would have extended $z_i$ during greedy parsing. Hence $R_i \ge \lambda_q > 0$ for all interior indices $i < m$.

However, the *terminal* token $z_m$ of a finite sequence $y_1^n$ has no following symbol in $y_1^n$, so greedy parsing can emit a terminal token $z_m$ satisfying $\mathrm{Ext}_{\mathcal{Z}}(z_m) = \mathcal{Y}$. In that situation the no-extension factor $R_m = 1 - \sum_{a \in \mathrm{Ext}_{\mathcal{Z}}(z_m)} q(a \mid \cdot)$ vanishes identically, making $-\log_2 R_m = +\infty$ and $\tilde q(z_m \mid z_{m-w}^{m-1}) = 0$. Moreover, this issue is not an artifact of one particular construction of $\tilde q$: no $w$-context token predictor $\tilde q$ can satisfy an $O(1)$ finite-sequence empirical log-loss bound uniformly over all nonempty $y_1^n \in \mathcal{Y}^*$.

#### Verified Counterexample (Standard Lean Axioms)

Consider $\mathcal{Y} = \{\mathsf{false}, \mathsf{true}\}$ (`Bool`), prefix-closed vocabulary $\mathcal{Z} = \{[0], [1], [0,0], [0,1]\}$ (`boolFullTokenVocab`), token window $w = 1$ ($w_s(1) = 1$), and uniform source predictor $q(a \mid c) = 1/2$ ($\lambda_q = 1/2 > 0$). Here $\mathrm{Ext}_{\mathcal{Z}}([0]) = \{0, 1\} = \mathcal{Y}$.

For any $1$-token predictor $\tilde q$ satisfying bounded loss discrepancy $|\ell(\tilde q; \Pi_{\mathcal{Z}}(y)) - \ell(q; y)| \le C$ with finite $\ell(\tilde q; \Pi_{\mathcal{Z}}(y))$ over all nonempty $y \in \mathrm{Bool}^*$, comparing the six repeating cycle families $[0,0]^n$, $[0,1]^n$, $[1]^n$, $[0,0,0,1]^n$, $[0,0,1]^n$, and $[0,1,1]^n$ as $n \to \infty$ forces
\[
    \tilde q([0,0] \mid [0,0]) = \tfrac{1}{4},\quad \tilde q([0,1] \mid [0,1]) = \tfrac{1}{4},\quad \tilde q([1] \mid [1]) = \tfrac{1}{2},
\]
and product relations on off-diagonal transitions whose weighted AM–GM sum forces
\[
    \tilde q([0] \mid [0,0]) = \tilde q([0] \mid [0,1]) = \tilde q([0] \mid [1]) = 0.
\]
Evaluating at $y = [0, 0, 0]$ (whose greedy parse is $[0,0], [0]$) yields $\ell(\tilde q; [[0,0], [0]]) = +\infty$, contradicting bounded finite empirical log-loss.

- **Formalized non-vacuity witness**: `Papers.arxiv_2605_13485.nonvacuous_predictorTransfer_witness` (`Papers/arxiv_2605_13485/PredictorTransfer.lean`), proving that `(boolFullTokenVocab, 1, 1/2, unifBoolPredictor)` satisfies all stated hypotheses of Theorem 4.1.
- **Formalized disproof**: `Papers.arxiv_2605_13485.literal_predictor_transfer_false` (`Papers/arxiv_2605_13485/PredictorTransfer.lean`), verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

#### Sharp Repairs and Downstream Validity

All mathematical applications in the paper remain completely valid under either of two sharp finite-sequence repairs formalized in `Papers/arxiv_2605_13485/PredictorTransferBase.lean`, as well as in the asymptotic stationary regime:

1. **Interior tokenized prefix** (`Papers.arxiv_2605_13485.predictor_transfer_interior`): Omitting the final token via `.dropLast`, the discrepancy $|\ell(\tilde q; \Pi_{\mathcal{Z}}(y_1^n).\mathrm{dropLast}) - \ell(q; y_1^n)|$ is bounded by an explicit constant depending only on $w$, $\max_{z \in \mathcal{Z}} |z|$, and $\lambda_q$ for all $y_1^n \in \mathcal{Y}^*$.
2. **Non-full terminal token** (`Papers.arxiv_2605_13485.predictor_transfer_of_nonfull_last`): Under the guard that $\Pi_{\mathcal{Z}}(y_1^n)$ is empty or its final token satisfies $\mathrm{Ext}_{\mathcal{Z}}(z_m) \neq \mathcal{Y}$, the full empirical log-loss bound $|\ell(\tilde q; \Pi_{\mathcal{Z}}(y_1^n)) - \ell(q; y_1^n)| \le C$ holds cleanly.
3. **Asymptotic / stationary regime**: Under the canonical stationary tokenized law `tokenizedLaw Y μ 𝒵`, consecutive tokens satisfy greedy adjacency almost surely (`Papers.arxiv_2605_13485.ae_isGreedyAdjacent_tokenizedLaw`), so full-extension tokens have measure zero (`extSet 𝒵 (z 0) ≠ Finset.univ` a.e.). Consequently, exact population-loss transfer (`Papers.arxiv_2605_13485.tokPopulationLossReal_transferPredictor_eq`), Corollary 4.2 (`Papers.arxiv_2605_13485.tok_no_loss`), Theorem 4.3 (`Papers.arxiv_2605_13485.tokenization_gain`), and Appendix B (`Papers.arxiv_2605_13485.exists_typicalEffectiveContext`) all hold unconditionally as stated.

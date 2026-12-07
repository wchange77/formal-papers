# Context Compaction Theory (`arXiv:2608.01326`)

Lean 4 (`v4.36.0`) formalization of the mathematical framework and theorems of *"Context Compaction Theory"* by Hayder Tirmazi, Sam Markelon, Allison Bishop, and Michael Mitzenmacher (`arXiv:2608.01326`). All formal mathematical definitions, propositions, corollaries, and theorems in Sections 3, 4, and 5 are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *Context Compaction Theory*
- **Author(s)**: Hayder Tirmazi, Sam Markelon, Allison Bishop, Michael Mitzenmacher
- **Copyright**: Copyright © 2026 Hayder Tirmazi, Sam Markelon, Allison Bishop, Michael Mitzenmacher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.01326 (`arXiv:2608.01326`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2608_01326.Defs` | Bounded-length messages (`BoundedWord`), Context Selection Game (Definition 1), query regimes and regime dominance (Definition 2), Context Generation Game (Definition 3), lossless item encodings (`ItemEncoding`), and `SELECT ⊆ GEN`. |
| `Papers.arxiv_2608_01326.Communication` | Induced one-way communication problem `Π_𝒢` (Definition 4), equivalence of `GEN` and one-way public-coin communication complexity in stochastic and oblivious regimes (Theorem 1), alphabet-to-bit scaling, characterization of `SELECT` as subset-encoding protocols and gap transfer (Corollary 2), and bridge to `Cslib.Communication.Protocol`. |
| `Papers.arxiv_2608_01326.Separation` | Strict separation `SELECT ⊂neq GEN` with `log₂ n`-factor gap for `n = 2^k`, `k ≥ 2` (Theorem 3), Section 5 exact set-disjointness/membership counting lower bound and Bloom-filter error tradeoff, Appendix A analytical curve ordering, and intended-domain non-vacuity witnesses. |
| `Papers.arxiv_2608_01326` | Root export module re-exporting all three submodules. |

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2608_01326`.

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Definition 1 (`def:game`, L479–489): Context Selection Game | `ContextSelectionGame`, `ContextSelectionGame.err`, `ContextSelectionGame.SelectionStrategy`, `ContextSelectionGame.RandSelectionStrategy`, `ContextSelectionGame.toGenerationGame` |
| Definition 2 (`def:regimes`, L497–500) & regime dominance (L502) | `QueryRegime`, `ContextGenerationGame.minGenBudgetStochastic_le_oblivious`, `ContextGenerationGame.minSelectBudgetStochastic_le_oblivious` |
| Definition 3 (`def:gen-game`, L514–519) & `SELECT ⊆ GEN` (L505–523) | `BoundedWord`, `ContextGenerationGame`, `GenAlgorithm`, `RandGenAlgorithm`, `SelectAlgorithm`, `RandSelectAlgorithm`, `ItemEncoding`, `SelectAlgorithm.toGenAlgorithm`, `ContextGenerationGame.minGenBudgetStochastic_le_minSelectBudgetStochastic`, `ContextGenerationGame.minGenBudgetOblivious_le_minSelectBudgetOblivious` |
| Definition 4 (`def:induced-comm`, L578–591) & complexity measures (L593–605) | `OneWayProblem`, `ContextGenerationGame.inducedProblem`, `OneWayProtocol`, `PublicCoinOneWayProtocol`, `OneWayProblem.distributionalComplexity`, `OneWayProblem.complexity`, `OneWayProblem.distributionalComplexity_eq_det`, `minGenBudgetOblivious_bool_le_mul` |
| Theorem 1 (`thm:gen-equiv`, L609–676): Generation ≡ one-way communication (Properties 1 & 2) | `genAlgorithmEquivOneWayProtocol`, `randGenAlgorithmEquivPublicCoin`, `gen_equiv_oneWay_stochastic`, `gen_equiv_oneWay_oblivious`, `gen_equiv_oneWay_regime`, `gen_equiv_oneWay` |
| Corollary 2 (`cor:select-restricted`, L688–731): Selection as restricted communication & gap transfer | `SubsetEncodingProtocol`, `PublicCoinSubsetEncodingProtocol`, `selectAlgorithmEquivSubsetEncoding`, `randSelectAlgorithmEquivPublicCoinSubsetEncoding`, `select_equiv_subsetEncoding_stochastic`, `select_equiv_subsetEncoding_oblivious`, `select_gen_gap_stochastic`, `select_gen_gap_oblivious`, `IndexedSelectAlgorithm`, `IndexedSubsetEncodingProtocol`, `indexedSelectEquivSubsetEncoding`, `randIndexedSelectEquivPublicCoinSubsetEncoding` |
| Theorem 3 (`prop:select-gen-gap`, L735–748): Selection `⊂neq` Generation (`n = 2^k`, `k ≥ 2`) | `finBitEncoding`, `separationGame`, `separationGenAlgorithm`, `minGenBudgetOblivious_separationGame`, `le_budget_of_select_zero_error`, `le_budget_of_randSelect_zero_error`, `le_budget_of_randSelect_stochastic_zero_error`, `minSelectBudgetOblivious_separationGame`, `select_strictly_weaker_than_gen`, `exists_select_gen_gap` |
| Section 5 applications (`main.tex:791–793`) & Appendix A curves (`main.tex:851–858`) | `setDisjointnessGame`, `div_pow_le_choose`, `mul_logb_div_le_logb_choose`, `exact_disjointness_budget_lower_bound`, `bloom_disjointness_false_positive_bound`, `info_lower_bound_lt_bloom_curve` |
| Upstream `CslibFrontier` protocol bridge | `booleanGame`, `OneWayProtocol.toCslibProtocol`, `OneWayProtocol.depth_toCslibProtocol_le`, `OneWayProtocol.run_toCslibProtocol`, `cslib_protocol_ecomplexityFun_le_minGenBudgetOblivious` |
| Intended-domain non-vacuity witnesses | `nonvacuity_contextSelectionGame`, `nonvacuity_separation_k2`, `nonvacuity_stochastic_regime` |

## Upstream Reuse

This formalization builds directly on:

- `Mathlib.InformationTheory.Coding.PrefixFree` (`InformationTheory.IsPrefixFree`, `InformationTheory.IsPrefixFree.isUniquelyDecodable`) and `Mathlib.InformationTheory.Coding.UniquelyDecodable` (`InformationTheory.IsUniquelyDecodable`, `InformationTheory.IsUniquelyDecodable.flatten_injective`) for lossless additive-size item encodings in `SELECT ⊆ GEN`.
- `Mathlib.Probability.ProbabilityMassFunction.Monad` (`PMF`, `PMF.pure`, `PMF.bind`) for discrete joint input distributions and public-coin randomness.
- `CslibFrontier.Foundations.Data.ENat.IInf` (`ENat.iInf_le_natCast_iff`) for `ℕ∞`-valued optimal budgets and communication complexities.
- `CslibFrontier.Computability.Communication.Protocol` (`Cslib.Communication.Protocol`, `Protocol.aliceSend`, `Protocol.bob`, `Protocol.ecomplexityFun`) for the zero-error bridge to two-party interactive communication complexity.

## Scope and Modeling Notes

- **Explicit context dependence of `v_q`:** In Definitions 1, 3, and 4, the informal text writes `v_q : Out → [0, 1]` after the adversary fixes the item universe `X` in stage 1 (and in Theorem 3, `v_q(a) = 1` iff `a = X`). The Lean structures make this dependence explicit via `val : Ctx → Query → Out → ℝ`, with `[0, 1]` bounds carried as structure fields.
- **Additive subset size and `SELECT ⊆ GEN`:** Following Section 3.1 ("we measure the size of an item `x_i` by the size function `s(x_i)`, which accounts for any lossless compression of that item; sizes are additive across the retained set"), `ItemEncoding` models per-item lossless coding by an injective uniquely decodable binary code (`IsUniquelyDecodable`, constructed in particular from any prefix-free code via `ItemEncoding.ofPrefixFree` or fixed-length code via `ItemEncoding.ofFixedLength`), giving an exact budget-preserving embedding `SelectAlgorithm.toGenAlgorithm`.
- **Discrete probability and infeasibility:** Input distributions `μ` and public coins are modeled via `PMF` (covering all discrete distributions over arbitrary types without measurability side-conditions), and minimum budgets live in `ℕ∞` (evaluating to `⊤` when no algorithm attains the target error `ε`, avoiding `Nat.sInf ∅ = 0` artifacts).
- **Appendix A empirical case study:** Appendix A evaluates Anthropic's Claude API context compaction endpoint (Opus 4.8) empirically on 15,000 URLs from the Malicious URLs dataset. Those empirical measurements are experimental benchmarks rather than mathematical theorems; the analytical comparison between the information-theoretic lower bound `(1/2) 2^{-B/N}`, the idealized Bloom-filter curve `(1/2) e^{-(\ln 2)^2 B/N}`, and the random-guess baseline `1/2` is formalized in `info_lower_bound_lt_bloom_curve`.

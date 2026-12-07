# Decentralized Observation of Discrete-Event Systems: At Least One Can Tell

Lean 4 (`v4.36.0`) formalization of Stavros Tripakis and Karen Rudie,
*Decentralized Observation of Discrete-Event Systems: At Least One Can Tell* (`arXiv:2108.04523v1`).

Every definition, lemma, and theorem in `arXiv:2108.04523v1` is
formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *Decentralized Observation of Discrete-Event Systems: At Least One Can Tell*
- **Author(s)**: Stavros Tripakis, Karen Rudie
- **Copyright**: Copyright © 2021 Stavros Tripakis, Karen Rudie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.04523v1 (`arXiv:2108.04523v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_2108_04523/Defs.lean`: natural projections `proj`, `projLang`, `invProjLang`,
  joint observability (`JointlyObservable`, `JOCondition`), `CanTell`, `OCT`, three-valued
  outcomes `ObsOutcome`, `SatisfiesALTOCT`, `ALTOCT`, `canonicalObserver`, `DESOCT`, `LANGOCT`,
  and `FiniteStateObserver` (wrapping `TauCeti.DFAO`).
- `Papers/arxiv_2108_04523/Equivalences.lean`: relational characterization of joint observability
  (Theorem 1), negation of OCT (Lemma 1), `OCT → JO` (Theorem 2), the `(ab)*` vs. `(ab)* b*`
  separation counterexample (Theorem 3), and the equivalences `ALTOCT ↔ OCT` (Theorem 4),
  `DESOCT ↔ OCT` (Lemma 2), and `DESOCT ↔ LANGOCT` (Theorem 5).
- `Papers/arxiv_2108_04523/Automata.lean`: projection `εNFA` (`projENFA`), inverse-projection
  `DFA` (`invProjDFA`), difference `DFA` (`diffDFA`), regularity closure lemmas, the unified
  synchronous-letter / asynchronous-`ε` product transition system with exact state counts
  `p · m^(n + 1)` and `p^(n + 2) · m^(n + 1)`, and Theorem 7 (`exists_finiteStateObservers_of_oct`,
  constructing finite-state local observers via `TauCeti.DFAO.prod` and `TauCeti.DFAO.mapOutput`).
- `Papers/arxiv_2108_04523/Decidability.lean`: verified linear-time worklist DFS reachability in
  `Cslib.Algorithms.Lean.TimeM`, computable indexed decision procedure `decideOCTM` and
  `decidableOCT`, Theorem 6 (`thm_oct_decidable_poly_time` and `oct_decidable_of_regular`), and
  a non-degenerate 2-agent positive witness (`pos_oct_nonvacuity_witness`).
- `Papers/arxiv_2108_04523.lean`: package umbrella re-exporting all modules.

## Formalized Results

All declarations live in `namespace Papers.arxiv_2108_04523`.

| Paper item | Lean declaration(s) |
| :--- | :--- |
| Section 2.1: Projection, inverse projection, regularity closure | `proj`, `projLang`, `invProjLang`, `projENFA`, `accepts_projENFA`, `isRegular_projLang`, `invProjDFA`, `accepts_invProjDFA`, `isRegular_invProjLang` |
| Section 2.2, Definition 1: Joint Observability | `JointlyObservable` |
| Section 2.2, Theorem 1 (Eq. 1): JO iff Condition (1) | `JOCondition`, `jointlyObservable_iff_joCondition` |
| Section 3.1, Definition 2: At Least One Can Tell (OCT) | `CanTell`, `OCT` |
| Section 3.2, Lemma 1: Negation of OCT | `not_oct_iff` |
| Section 3.3, Theorem 2: OCT implies JO | `oct_implies_jo` |
| Section 3.3, Theorem 3: JO does not imply OCT | `TwoSym`, `obsSep`, `sepK`, `sepL`, `sepK_isRegular`, `sepL_isRegular`, `sepK_subset_sepL`, `sepK_jointlyObservable`, `sepK_not_oct`, `jo_not_implies_oct` |
| Section 3.4, Definition 3: Alternative OCT (ALTOCT) | `ObsOutcome`, `SatisfiesALTOCT`, `ALTOCT`, `canonicalObserver` |
| Section 3.4, Theorem 4: ALTOCT iff OCT | `canonicalObserver_satisfiesALTOCT`, `altoct_iff_oct` |
| Section 3.5, Definition 4: DESOCT | `DESOCT` |
| Section 3.5, Lemma 2: DESOCT iff OCT | `desoct_iff_oct` |
| Section 3.5, Definition 5: LANGOCT | `LANGOCT` |
| Section 3.5, Theorem 5: DESOCT iff LANGOCT | `desoct_iff_langoct`, `oct_iff_langoct` |
| Section 4.1, Theorem 6: Decidability and `O(p^(n+2) · m^(n+1))` complexity | `diffDFA`, `ProdState`, `exists_prodReach_accept_iff`, `oct_iff_no_reach`, `card_cond1State`, `card_cond2State`, `reachAcceptM`, `reachAcceptM_correct`, `reachAcceptM_time_le`, `decideOCTM`, `decideOCTM_correct`, `decideOCTM_time_le`, `decidableOCT`, `decideOCTEquivM`, `decideOCTEquivM_spec`, `thm_oct_decidable_poly_time`, `oct_decidable_of_regular` |
| Section 4.2, Theorem 7: Existence of finite-state observers | `FiniteStateObserver`, `FiniteStateObserver.observe`, `mkProductObserver`, `mkProductObserver_observe_eq`, `exists_finiteStateObservers_of_oct` |
| Non-vacuity witness (2-agent decentralized positive instance) | `posPlantDFA`, `posSpecDFA`, `obsPos`, `pos_oct_nonvacuity_witness` |

## Upstream Reuse

- `Mathlib.Computability.Language` (`Language`), `Mathlib.Computability.DFA` (`DFA`, `DFA.compl`,
  `DFA.inter`, `DFA.comap`, `DFA.reindex`, `Language.IsRegular`), and
  `Mathlib.Computability.EpsilonNFA` (`εNFA`, `εNFA.toNFA`, `NFA.toDFA`).
- `Cslib.Computability.Languages.LanguageHom` (`Language.Hom`, `Language.image`,
  `Language.preimage`), `Cslib.Computability.Languages.RegularLanguage`
  (`Cslib.Language.IsRegular.char`, `.mul`, `.kstar`), and `Cslib.Algorithms.Lean.TimeM`
  (`Cslib.Algorithms.Lean.TimeM`).
- `TauCeti.Computability.DFAO` (`TauCeti.DFAO`, `TauCeti.DFAO.prod`, `TauCeti.DFAO.mapOutput`)
  for modeling finite-state decentralized observers with outputs in `{Y, N, U}`.

## Formalization Notes

- **Standing inclusion `K ⊆ L`:** The paper introduces `K ⊆ L` as a standing assumption across
  Definitions 1, 2, 4, and 5. In Lean, `hKL : K ≤ L` is included explicitly in the lemmas and
  theorems where it is mathematically required (`not_oct_iff`, `altoct_iff_oct`, `desoct_iff_oct`,
  `oct_iff_langoct`, `oct_iff_no_reach`, `decideOCTM_correct`, `thm_oct_decidable_poly_time`,
  and `oct_decidable_of_regular`), while results that hold for arbitrary languages `K, L`
  (`jointlyObservable_iff_joCondition`, `oct_implies_jo`, `canonicalObserver_satisfiesALTOCT`,
  `desoct_iff_langoct`, and `exists_finiteStateObservers_of_oct`) are stated without it.
- **Complexity model for Theorem 6:** The running-time bound
  `O(p^(n + 2) · m^(n + 1))` treats the alphabet `α` and number of agents `n` as fixed parameters
  (as noted in Section 4.2) and analyzes product-automaton emptiness via graph
  reachability. In `Decidability.lean`, `reachAcceptM` executes a concrete worklist DFS over
  `Fin N` instrumented in `Cslib.Algorithms.Lean.TimeM ℕ Bool`, charging `N` ticks for visited-table
  initialization, `2` ticks per vertex pop and acceptance test, and `n + 3` ticks per outgoing
  product-automaton transition (accounting for all `n + 2` state-coordinate updates plus the
  visited-table check). Both product automata have exact cardinalities `p · m^(n + 1)` and
  `p^(n + 2) · m^(n + 1)` (`card_cond1State`, `card_cond2State`), yielding the explicit bound
  `octTimeConst n |α| · p^(n + 2) · m^(n + 1)` with `octTimeConst n k = 2 · (3 + (n + 3) · ((n + 1) · k)) + 1`.
- **Finite-state observer output on unobserved strings:** In Theorem 7 (Section 4.2),
  the synchronous product of complete DFAs for `P_i(K)` and
  `P_i(L \ K)` labels every state `(q₁, q₂)` with `Y` (only `q₁` accepting), `N` (only `q₂`
  accepting), or `U` (otherwise). Because `U` is returned whenever neither automaton accepts,
  the constructed `TauCeti.DFAO` observer agrees with the canonical observer function from the proof
  of Theorem 4 on every word `σ ∈ Σ_i*`, including words outside `P_i(L)`.

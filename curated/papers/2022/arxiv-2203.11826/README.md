# Reduction of Register Pushdown Systems with Freshness Property to Pushdown Systems in LTL Model Checking

Lean 4 formalization of *Reduction of Register Pushdown Systems with Freshness Property to Pushdown Systems in LTL Model Checking* by Yoshiaki Takata, Ryoma Senda, and Hiroyuki Seki (`arXiv:2203.11826v1`, DOI `10.1587/transinf.2022EDL8030`).

All definitions, propositions, theorems, complexity bounds, and worked examples of `arXiv:2203.11826v1` — including an unconditional proof of register automaton universality undecidability (Neven, Schwentick, and Vianu 2004, Theorem 5.1) used in Theorem 1 — are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in namespace `Papers.arxiv_2203_11826`.

## Source & Attribution

- **Title**: *Reduction of Register Pushdown Systems with Freshness Property to Pushdown Systems in LTL Model Checking*
- **Author(s)**: Yoshiaki Takata, Ryoma Senda, Hiroyuki Seki
- **Copyright**: Copyright © 2022 Yoshiaki Takata, Ryoma Senda, Hiroyuki Seki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.11826 (`arXiv:2203.11826v1`); DOI: https://doi.org/10.1587/transinf.2022EDL8030
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Definition 9 bisimulation equivalence (`main.tex:1050-1053`, `arXiv:2203.11826v1`)**: The literal unpointed phrasing in Definition 9 ("are *bisimulation equivalent* if there is a bisimulation relation between them", `∃ R, IsRPDSBisimulation M M' R` / `∃ R, IsRABisimulation A A' R`) holds vacuously for all systems via the empty relation `fun _ _ => False` (`Papers.arxiv_2203_11826.exists_isRPDSBisimulation_vacuous`, `Papers.arxiv_2203_11826.exists_isRABisimulation_vacuous`). In the formalization, `Papers.arxiv_2203_11826.RPDSBisimEquiv M M' c₀ c₀'` and `Papers.arxiv_2203_11826.RABisimEquiv A A' c₀ c₀'` are defined as pointed bisimulation equivalence requiring `(c₀, c₀') ∈ R` (matching `Cslib.LTS.Bisimilarity M.toFreshLTS M'.toLTS c₀ c₀'`, Proposition 3, and Proposition 4 in Section 6.3, and using `IsRABisimulationInit` for RA–NFA pairs). Both pointed predicates are proved non-vacuous (`Papers.arxiv_2203_11826.rpdsBisimEquiv_nonvacuous_counterexample`, `Papers.arxiv_2203_11826.raBisimEquiv_nonvacuous_counterexample`), `RABisimEquiv` directly implies language equivalence (`Papers.arxiv_2203_11826.RABisimEquiv.language_iff`), and the Section 6.3 simulation establishes both (`Papers.arxiv_2203_11826.simRPDS_bisimEquiv`, `Papers.arxiv_2203_11826.simRA_bisimEquiv`).
- **Proposition 2 and Definition 9(3) (`main.tex:1038-1066`, `arXiv:2203.11826v1`)**: In Definition 9 (`main.tex:1038-1048`), a bisimulation relation $R \subseteq \mathrm{ID}_{\mathcal{A}} \times \mathrm{ID}_{\mathcal{A}'}$ between a $k$-RA $\mathcal{A} = (Q, I, \xi, \delta)$ and an NFA $\mathcal{A}' = (Q', I', F', \delta')$ is required to satisfy transition matching (1)–(2) and accepting-configuration matching (3), without explicitly requiring initial-state correspondence $c.\mathrm{state} \in I \iff c'.\mathrm{state} \in I'$ on related pairs $(c, c') \in R$. Because $L(\mathcal{A})$ checks membership in $I$ and $L(\mathcal{A}')$ checks membership in $I'$, Proposition 2 ($c \in L(\mathcal{A}) \iff c' \in L(\mathcal{A}')$ for $(c, c') \in R$, `main.tex:1060-1066`) does not hold from Definition 9(1)–(3) alone: `Papers.arxiv_2203_11826.ra_nfa_bisimulation_language_counterexample` constructs a concrete 1-state `1`-RA $\mathcal{A}$ with $I = \{0\}$ and 1-state NFA $\mathcal{A}'$ with $I' = \emptyset$ that satisfy `IsRABisimulation` on a nonempty relation $R$ while disagreeing on language membership. Adding the sharp condition $c.\mathrm{state} \in I \iff c'.\mathrm{state} \in I'$ (`Papers.arxiv_2203_11826.IsRABisimulationInit`) makes Proposition 2 hold unconditionally (`Papers.arxiv_2203_11826.ra_nfa_bisimulation_language_iff`). Moreover, the paper's constructed simulation relation $R$ and NFA $\mathcal{A}'$ (whose initial state set is $I' = I \times \Phi_k$, `main.tex:1418`) automatically satisfy `IsRABisimulationInit` (`Papers.arxiv_2203_11826.simRA_isBisimulationInit`), so Proposition 4 and the main LTL model checking reduction theorem (`Papers.arxiv_2203_11826.freshRPDS_ltlModelChecking_reduction`) hold unconditionally without modification.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2203_11826/LTL.lean` | LTL formulas, semantics over `Cslib.ωSequence (Set At)`, `eventually`, `always`, `size` |
| `Papers/arxiv_2203_11826/PDS.lean` | Pushdown systems, pop-only NFAs, runs, LTL satisfaction, regular valuations |
| `Papers/arxiv_2203_11826/RegEquiv.lean` | Equivalence relations `Φ_k` and `Φ'_k`, `⊙`, `⊙_T`, `∘`, `∘_T`, `φ^=_j`, associativity, `|Φ_k| = B_{2k+1}` |
| `Papers/arxiv_2203_11826/RPDS.lean` | General and fresh `k`-RPDSs and `k`-RAs, proper IDs, bottom preservation |
| `Papers/arxiv_2203_11826/Bisimulation.lean` | `Cslib.LTS.IsBisimulation` instantiation, Def 9 & Prop 2 counterexamples/repairs, Prop 3, LTL preservation |
| `Papers/arxiv_2203_11826/Reduction.lean` | Simulating PDS `P'` and NFA `A'`, functional relation `R`, Prop 4, main reduction (with target regularity), Section 6.4 bounds |
| `Papers/arxiv_2203_11826/HLRA.lean` | Concrete `Primcodable` `FinRAInstance`, `RAUniversalityProblem`, high-level 7-RA compiler |
| `Papers/arxiv_2203_11826/PCPBranches.lean` | PCP-to-RA mismatch gadgets (Branches 1–4) |
| `Papers/arxiv_2203_11826/PCPBranchesMatch.lean` | PCP-to-RA cross-side alignment mismatch gadgets (Branches 5–7) |
| `Papers/arxiv_2203_11826/PCPBranchesTag.lean` | PCP-to-RA domino-index tag mismatch gadgets (Branches 8–9) |
| `Papers/arxiv_2203_11826/PCPSyntaxDFA.lean` | Syntax-validation DFA and bad-syntax 7-RA branch |
| `Papers/arxiv_2203_11826/RAUndecidable.lean` | Primitive recursive reduction from PCP to `RAUniversalityProblem` ([NSV04, Theorem 5.1]) |
| `Papers/arxiv_2203_11826/UndecidableAbstract.lean` | Abstract RPDS/RA construction and `Primcodable` model checking instance encoding for Theorem 1 |
| `Papers/arxiv_2203_11826/Undecidable.lean` | Concrete primitive recursive reduction and Theorem 1 (`not_computablePred_rpdsModelCheck`) |
| `Papers/arxiv_2203_11826/Examples.lean` | Worked Examples 1–4 and non-degenerate instantiations of all headline theorems |

## Paper-to-Lean Mapping

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2203_11826.*`) |
| :--- | :--- |
| Definition 1: PDS (`main.tex:437-467`) | `Command`, `PDSRule`, `PDS`, `PDSConfig`, `PDS.Step`, `PDS.IsRun` |
| Definitions 2–3: NFA & regular sets (`main.tex:473-502`) | `NFARule`, `NFA`, `NFA.basePDS`, `NFA.language`, `PDS.IsRegular` |
| Section 2.3: Equivalence relations `Φ_k`, `Φ'_k` (`main.tex:505-550`) | `Assignment`, `RegSym`, `RegEquivRel`, `RegAssignRel`, `RegEquivRel.existsUnique_satisfies`, `RegEquivRel.lat` |
| Definition 4: `k`-RPDS (`main.tex:555-585`) | `RPDSRule`, `RPDS`, `RPDSConfig`, `RPDS.Step`, `RPDS.IsRun` |
| Example 1 & Figure 1 (`main.tex:587-650`) | `exampleRPDS`, `example1_transition_sequence` |
| Definitions 5–6: `k`-RA & regular sets (`main.tex:652-686`) | `RARule`, `RA`, `RA.baseRPDS`, `RA.language`, `RPDS.IsRegular` |
| Example 2 & Figure 2 (`main.tex:688-734`) | `exampleRA`, `example2_mem_language` |
| Definitions 7–8: LTL & regular valuations (`main.tex:737-793`) | `LTLFormula`, `LTLFormula.satisfies`, `RPDS.SatisfiesLTL`, `RPDS.IsRegularValuation`, `PDS.SatisfiesLTL`, `PDS.IsRegularValuation` |
| Theorem 1: Undecidability for general RPDS (`main.tex:829-877`) | `raUniversality_iff_rpdsModelCheck`, `raUniversality_iff_rpdsModelCheck_inst`, `primrec_raInstToRPDSModelCheck`, `not_computablePred_rpdsModelCheck` |
| Cited [NSV04, Theorem 5.1]: RA universality undecidability (`main.tex:834-839`) | `solvable_iff_not_raUniversality`, `primrec_pcpToRA`, `not_computablePred_raUniversality` |
| Section 5: Freshness property & proper IDs (`main.tex:880-987`) | `FreshRPDSConfig`, `frsp`, `RPDS.FreshStep`, `RPDS.SatisfiesFreshLTL`, `RA.freshLanguage`, `FreshRPDSConfig.IsProper`, `FreshRPDSConfig.IsProper.step`, `FreshRPDSConfig.IsProper.reachable`, `FreshRPDSConfig.isProper_singleton` |
| Definition 9: RPDS–PDS & RA–NFA bisimulations (`main.tex:1022-1053`) | `IsRPDSBisimulation`, `IsRABisimulation`, `IsRABisimulationInit`, `RPDSBisimEquiv`, `RABisimEquiv`, `rpdsBisimEquiv_iff_bisimilarity`, `exists_isRPDSBisimulation_vacuous`, `exists_isRABisimulation_vacuous`, `rpdsBisimEquiv_nonvacuous_counterexample`, `raBisimEquiv_nonvacuous_counterexample` |
| Proposition 2: Bisimulation preserves RA/NFA language (`main.tex:1060-1066`) | `ra_nfa_bisimulation_language_counterexample`, `ra_nfa_bisimulation_language_iff`, `RABisimEquiv.language_iff` |
| Proposition 3: Bisimulation preserves infinite runs & LTL (`main.tex:1068-1104`) | `bisimulation_exists_pds_run`, `bisimulation_exists_rpds_run`, `bisimulation_satisfiesLTL_iff` |
| Section 6.2 & Example 3: Composition of `Φ_k` (`main.tex:1130-1300`) | `RegEquivRel.Composable`, `RegEquivRel.ComposableT`, `RegEquivRel.comp`, `RegEquivRel.compT`, `RegEquivRel.comp_assoc`, `RegEquivRel.compT_assoc`, `RegEquivRel.eqAt`, `RegEquivRel.satisfies_comp`, `RegEquivRel.satisfies_compT_of_fresh`, `RegEquivRel.satisfies_eqAt_of_satisfies`, `example3_composable_relations` |
| Section 6.3 & Proposition 4: Simulating PDS `P'`, NFA `A'`, relation `R` (`main.tex:1302-1490`) | `RPDS.SimRule`, `RPDS.toPDS`, `RA.toNFA`, `RA.toNFA_basePDS_eq`, `StackRel`, `simRel`, `simRelImage`, `simRel_functional`, `simRel_existsUnique`, `stackRel_indexed`, `simRPDS_isBisimulation`, `simRA_isBisimulation`, `simRA_isBisimulationInit`, `simRPDS_bisimEquiv`, `simRA_bisimEquiv`, `simNFA_isRegularValuation`, `freshRPDS_ltlModelChecking_reduction` |
| Example 4 (`main.tex:1492-1561`) | `example4_sim_rules_and_sequence` |
| Section 6.4: Size and Bell-number bounds (`main.tex:1591-1604`) | `card_regEquivRel_eq_bell`, `card_regEquivRel_le_pow`, `card_simPDS_states`, `card_simNFA_states`, `card_simPDS_rules_le`, `prod_card_simNFA_states_le` |

## Upstream Libraries Used

- **`Cslib`**: `Cslib.ωSequence` (`Cslib.Foundations.Data.OmegaSequence.Defs`), `Cslib.LTS`, `Cslib.LTS.Relation.toLTS` (`Cslib.Foundations.Semantics.LTS.Relation`), `Cslib.LTS.IsBisimulation` (`Cslib.Foundations.Semantics.LTS.Bisimulation`), and `Cslib.HasFresh` (`Cslib.Foundations.Data.HasFresh`).
- **`CslibFrontier`**: `Cslib.PostCorrespondence.Domino`, `Solvable`, `tops`, `bottoms`, `solvable_iff_exists_indices`, and `not_computablePred_solvable_bool` (`CslibFrontier.Computability.PostCorrespondence.{Basic,Undecidable}`).
- **`Mathlib`**: `Nat.bell`, `Fintype`, `Primcodable`, `Primrec`, `ComputablePred`, `ManyOneReducible`, `Relation.ReflTransGen`, and `Set.ncard`.

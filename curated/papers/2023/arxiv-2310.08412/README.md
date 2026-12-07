# Non-reducible Modal Transition Systems (`arXiv:2310.08412`)

Lean 4 formalization of Davide Basile, *Non-reducible Modal Transition Systems* (`arXiv:2310.08412`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Non-reducible Modal Transition Systems*
- **Author(s)**: Davide Basile
- **Copyright**: Copyright © 2023 Davide Basile (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.08412 (`arXiv:2310.08412`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Reuse

Every compiled definition, general property, figure example, and counterexample in `arXiv:2310.08412` is formalized under `namespace Papers.arxiv_2310_08412` and exported via `Papers/arxiv_2310_08412.lean`:

- **Upstream `Cslib` carriers reused directly**:
  - `Cslib.LTS` (`Cslib.Foundations.Semantics.LTS.Basic`) models the underlying combined, necessary, and optional transition systems (`MTS.toLTS`, `MTS.mustLTS`, `MTS.optLTS`) as well as pointed LTS implementations (`PointedLTS`).
  - `Cslib.LTS.MTr` defines reachable action sequences `P_S(s)` (`MTS.reachTraces`).
  - `Cslib.LTS.IsSimulation` characterizes modal refinement relations (`isModalRefinementRel_iff_isSimulation`) and supplies composition for transitivity (`IsModalRefinementRel.comp`).
  - `Cslib.LTS.Bisimilarity` and `Cslib.LTS.IsBisimulation` (`Cslib.Foundations.Semantics.LTS.Bisimulation`) define strong bisimilarity (`PointedLTS.StronglyBisimilar`), used to prove that both `⪯ₘ` and `⪯ₙ` coincide with strong bisimilarity on LTSs and to prove the exact bisimilarity characterization of `Impl_n(S)` in Figure 4.
  - `Cslib.LTS.Deterministic` is used to prove `MTS.isNMTS_of_deterministic`.
- **Universe polymorphism**: Core structures (`MTS`, `StandardMTS`, `PointedLTS`, `NMTS`), refinements (`ModalRefines`, `NMTSRefines`), and thorough implementation inclusions (`ModalImplSubset`, `NMTSImplSubset`) are universe-polymorphic across arbitrary state and action types, quantifying implementations over all pointed LTSs in an arbitrary universe.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2310_08412/Defs.lean` | Definitions 1–4 (`MTS`, `StandardMTS`, `PointedLTS`, `ModalRefines`, `MTS.reachTraces`, `MTS.IsNMTS`, `NMTS`, `MTS.IsCMTS`, `NMTSRefines`), soundness of `⪯ₘ`, bisimilarity coincidence on LTSs, and general non-reducible non-determinism theorems |
| `Papers/arxiv_2310_08412/CoherenceExamples.lean` | Figures 1, 2, and 4: incompleteness of `⪯ₘ`, strict inclusion `NMTS ⊂ MTS`, exact characterization `J ∈ Impl_n(S) ↔ J ~ I ∨ J ~ I'` for Figure 2's `S`, and incompleteness of `⪯ₙ` on non-NMTS MTSs |
| `Papers/arxiv_2310_08412/ConsistencyExamples.lean` | Figures 3 and 5: NMTS alone is insufficient for completeness of `⪯ₘ`; Definition 4 alone is insufficient without Definition 3 |
| `Papers/arxiv_2310_08412/NonTransitivityAndCoinToss.lean` | Figures 6, 7, and 8: separation of `⪯ₘ` and `⪯ₙ`, non-transitivity and unsoundness of `⪯ₙ`, coin toss game non-reducible non-determinism, strict inclusion `CMTS ⊂ NMTS`, and joint non-vacuity witness |
| `Papers/arxiv_2310_08412.lean` | Root umbrella re-exporting all submodules |

## Correspondence with `arXiv:2310.08412`

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2310_08412` |
| :--- | :--- |
| Definition 1 (`def:MTS`, L148–L164) | `MTS`, `StandardMTS`, `MTS.equivStandard`, `PointedLTS`, `PointedLTS.toMTS`, `MTS.IsLTS` |
| Definition 2 (`def:modrefinement`, L173–L194) | `IsModalRefinementRel`, `ModalRefines`, `IsModalImpl`, `ModalImplSubset`, `modalRefines_refl`, `ModalRefines.trans`, `modalRefines_sound`, `modalRefines_lts_iff_bisimilar` |
| Figure 1 (`fig:mtsrefinement`, L199–L222) | `fig1S`, `fig1T`, `fig1_not_modalRefines`, `fig1_modalImplSubset`, `modalRefines_not_complete` |
| Figure 2 (`fig:needCoherence`, L228–L268) | `fig2S`, `fig2T`, `fig2S_not_isNMTS`, `fig2T_not_isNMTS`, `fig2_not_modalRefines`, `fig2_modalImplSubset` |
| Definition 3 (`def:NMTS`, L287–L305) | `MTS.reachTraces`, `MTS.IsNMTS`, `NMTS`, `nmts_strict_subset_mts` |
| Figure 3 (`fig:needConsistence`, L313–L380) | `fig3S`, `fig3T`, `fig3I`, `fig3S_isNMTS`, `fig3T_isNMTS`, `fig3_not_modalRefines`, `fig3_not_nmtsRefines`, `fig3_modalImplSubset`, `fig3I_isNMTSImpl_fig3S`, `fig3I_isModalImpl_fig3T`, `fig3I_not_isNMTSImpl_fig3T`, `fig3_not_nmtsImplSubset` |
| Definition 4 (`def:refinement`, L387–L407) | `IsNMTSRefinementRel`, `NMTSRefines`, `IsNMTSImpl`, `NMTSImplSubset`, `NMTSRefines.modalRefines`, `nmtsRefines_refl`, `nmtsRefines_lts_iff_bisimilar` |
| Figure 4 (`fig:ConsistentNotSufficient`, L410–L447) | `fig4I`, `fig4I'`, `fig4I_isNMTSImpl_fig2S`, `fig4I'_isNMTSImpl_fig2S`, `fig4I_isNMTSImpl_fig2T`, `fig4I'_isNMTSImpl_fig2T`, `fig4_nmtsImpl_fig2S_iff`, `fig4_nmtsImplSubset_fig2`, `fig4_not_nmtsRefines_fig2` |
| Figure 5 (`fig:NonCoherentFinal`, L450–L484) | `fig5S`, `fig5T`, `fig5S_not_isNMTS`, `fig5T_isNMTS`, `fig5_not_modalRefines`, `fig5_not_nmtsRefines`, `fig5_not_modalImplSubset`, `fig5_nmtsImplSubset` |
| Figure 6 (`fig:example`, L507–L546) | `fig6S`, `fig6T`, `fig6IT`, `fig6S_isNMTS`, `fig6T_isNMTS`, `fig6_modalRefines_ST`, `fig6_modalRefines_TS`, `fig6_not_nmtsRefines_ST`, `fig6_not_nmtsRefines_TS`, `fig6IT_isNMTSImpl_T`, `fig6IT_isModalImpl_S`, `fig6IT_not_isNMTSImpl_S` |
| Figure 7 (`fig:notransitivity`, L549–L605) | `fig7U`, `fig7T`, `fig7S`, `fig7U_isNMTS`, `fig7T_isNMTS`, `fig7S_isNMTS`, `fig7_nmtsRefines_TU`, `fig7_nmtsRefines_ST`, `fig7_not_nmtsRefines_SU`, `fig7_not_nmtsImplSubset_TU`, `nmtsRefines_not_transitive`, `nmtsRefines_not_sound` |
| Section 4 & Figure 8 (`fig:cointoss`, L614–L698) | `SatisfiesNonReducibleNondeterminism`, `nonReducibleNondeterminism_of_nmtsRefines`, `isNMTSRefinementRel_iff_modal_and_nonReducible`, `discarded_impl_violates_nonReducibleNondeterminism`, `coinTossNMTS`, `coinTossInfImpl`, `coinTossOnePlayImpl`, `coinTossZeroPlayImpl`, `coinTossHeadOnlyImpl`, `coinTossTailOnlyImpl`, `coinTossNMTS_isNMTS`, `coinTossInfImpl_isNMTSImpl`, `coinTossOnePlayImpl_isNMTSImpl`, `coinTossZeroPlayImpl_isNMTSImpl`, `coinTossHeadOnlyImpl_isModalImpl`, `coinTossTailOnlyImpl_isModalImpl`, `coinTossHeadOnlyImpl_not_isNMTSImpl`, `coinTossTailOnlyImpl_not_isNMTSImpl`, `coinToss_nonReducibleNondeterminism` |
| Section 5 (CMTS vs. NMTS, L731–L742) | `MTS.IsCMTS`, `MTS.IsCMTS.isNMTS`, `nmtsNotCMTS`, `cmts_strict_subset_nmts` |
| Joint non-vacuity | `nonVacuity_nmts_refinement` |

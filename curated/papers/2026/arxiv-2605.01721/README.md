# Automated Channel Fault Analysis with Tofu (`arXiv:2605.01721`)

Lean 4 formalization of the formal definitions, automata-theoretic correspondences, channel fault
gadget properties, multi-channel composability, and Turing-machine `PSPACE` upper bounds from
*Automated Channel Fault Analysis with Tofu*.

All definitions and theorems are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry` and zero custom axioms, building directly on
`Mathlib`, `Cslib`, and `CslibFrontier`.

## Source & Attribution

- **Title**: *Automated Channel Fault Analysis with Tofu*
- **Author(s)**: Jacob Ginesin, Max von Hippel, Cristina Nita-Rotaru
- **Copyright**: Copyright © 2026 Jacob Ginesin, Max von Hippel, Cristina Nita-Rotaru (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.01721 (`arXiv:2605.01721`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

Every compiled mathematical definition (10), theorem (7), and remark (1) in
`main.tex` is formalized and proved in `namespace Papers.arxiv_2605_01721`.
Sections 5 (*Case Study: TCP*) and 8.4 (*Case Study: The Alternating Bit Protocol*) present
empirical SPIN/Promela experiments whose Promela implementations reside in an external artifact
repository and contain no formal mathematical claims in `main.tex`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2605_01721/LTL.lean` | LTL syntax (`def:ltl-syntax`), semantics (`def:ltl-sem`), and constructive Vardi–Wolper LTL-to-BA translation (`thm:ltl-ba`) |
| `Papers/arxiv_2605_01721/Process.lean` | Büchi automata (`def:ba`), processes (`def:process`), FIFO channels (`def:channel`), asynchronous composition (`def:composition`), and Process–BA correspondence (`thm:proc-ba`) |
| `Papers/arxiv_2605_01721/Gadgets.lean` | Drop (`def:drop`), replay (`def:replay`), and reorder (`def:reorder`) gadgets, finiteness (`prop:finite`), livelock freedom (`main.tex:1229-1251`), and reorder permutation completeness/soundness (`main.tex:794-798`) |
| `Papers/arxiv_2605_01721/AttackSynthesis.lean` | Daisy gadgets, `Gadget(Q) ⊆ Daisy(Q)`, threat models (`def:threat`), Büchi inclusion reduction (`thm:easp-pspace`), exhaustive lasso checking (`prop:sound-complete`), and multi-channel composability (`prop:composability`) |
| `Papers/arxiv_2605_01721/TokenAutomaton.lean` | Prefix-token LTL encoding, explicit `FinProcess`, single-pass breakpoint automaton, and linear configuration length bounds |
| `Papers/arxiv_2605_01721/TokenLasso.lean` | Exact soundness and completeness of the single-pass token breakpoint lasso characterization |
| `Papers/arxiv_2605_01721/ModelCheckPSPACE.lean` | Turing-machine `Cslib.Complexity.PSPACE` membership of explicit LTL model checking via Savitch's algorithm |
| `Papers/arxiv_2605_01721/LTLSimProcess.lean` | Cyclic bit-stream `FinProcess` (`simProcess`) and polynomial-time LTL formula combinators |
| `Papers/arxiv_2605_01721/LTLModelCheckHardness.lean` | Turing-machine `PSPACE`-hardness of explicit LTL model checking (`ltlModelCheckViolation_pspaceHard`, `ltlModelCheckValid_pspaceHard`) via Cook–Levin tableau reduction |
| `Papers/arxiv_2605_01721/CompModelCheck.lean` | Variable-arity parallel-composition breakpoint automaton, lasso characterization, and linear bit-length bounds |
| `Papers/arxiv_2605_01721/CompModelCheckPSPACE.lean` | Turing-machine `Cslib.Complexity.PSPACE` membership of variable-arity parallel-composition LTL model checking (`CompMCViolation`, `CompMCValid`) |
| `Papers/arxiv_2605_01721/PSPACE.lean` | Polynomial-time Daisy and variable-arity composition reductions proving `Cslib.Complexity.PSPACE` membership and `LTLModelCheckViolation` reducibility of full `RExistsASP` (`def:threat`, `thm:easp-pspace`) |
| `Papers/arxiv_2605_01721/TofuPSPACE.lean` | Variable-arity multi-gadget `TofuModelCheckValid` (`P ∥ G₀ ∥ ⋯ ∥ G_j ⊨ φ`), binary specialization `TofuBinaryModelCheckValid`, and `Cslib.Complexity.PSPACE` upper bounds and `LTLModelCheckValid` reducibility (Remark, `main.tex:469-474, 496-502`) |
| `Papers/arxiv_2605_01721/Witnesses.lean` | Non-degenerate intended-domain joint-hypothesis witnesses across `ThreatModel`, fault gadgets, composability, `RExistsASP`, `TofuBinaryModelCheckValid`, and multi-gadget `TofuModelCheckValid` |

## Paper-to-Lean Mapping

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2605_01721` |
| :--- | :--- |
| Definition `def:ltl-syntax` (L214–233): LTL Syntax | `LTLFormula`, `LTLFormula.or`, `LTLFormula.imp`, `LTLFormula.eventually`, `LTLFormula.always` |
| Definition `def:ltl-sem` (L1138–1161): LTL Semantics | `LTLFormula.Sat`, `LTLFormula.ModelsWord`, `LTLFormula.language` |
| Theorem `thm:ltl-ba` (L1167–1173): LTL–BA Correspondence | `ltlToBuchi`, `card_ltlBuchiState_le`, `language_ltlToBuchi`, `ltlLanguage_isRegular` |
| Definition `def:ba` (L255–275): Büchi Automaton | `BuchiAutomaton` (abbreviation for `Cslib.Automata.NA.Buchi`) |
| Definition `def:process` (L294–306): Process | `Process`, `Process.Run`, `Process.labelTrace`, `Process.Models` |
| Definition `def:channel` (L312–342): Channel Process | `ChannelAction`, `Channel`, `BoundedBuf`, `channelTr`, `channelProcess` |
| Definition `def:composition` (L350–389): Asynchronous Composition | `Process.composeTr`, `Process.compose`, `composeFin` |
| Theorem `thm:proc-ba` (L406–410): Process–BA Correspondence | `Process.toBuchi`, `Process.mem_language_toBuchi_iff`, `Process.toLabelBuchi`, `Process.mem_language_toLabelBuchi_iff`, `buchiToProcess`, `mem_language_iff_buchiToProcess` |
| Definition `def:threat` (L432–443): Threat Model & R-∃ASP | `daisyProcess`, `Process.daisy`, `exists_attacker_iff_daisy`, `ThreatModel`, `ThreatModel.HasAttack`, `RExistsASPInstance.IsThreatModel`, `RExistsASP`, `mem_rExistsASP_iff_hasAttack` |
| Theorem `thm:easp-pspace` (L477–494): R-∃ASP Reduction & PSPACE | `ThreatModel.hasAttack_iff_not_buchi_le`, `rExistsASPCleanValid_mem_PSPACE`, `rExistsASPNontrivial_mem_PSPACE`, `rExistsASPDaisy_polyTimeReducible_ltlModelCheck`, `rExistsASPDaisy_mem_PSPACE`, `rExistsASP_mem_PSPACE`, `rExistsASP_polyTimeReducible_ltlModelCheck` |
| Remark (L469–474, L496–502): `Gadget(Q) ⊆ Daisy(Q)` & Tofu MC in PSPACE | `channelAttackerDaisy`, `dropGadget_subset_channelAttackerDaisy`, `replayGadget_subset_channelAttackerDaisy`, `reorderGadget_subset_channelAttackerDaisy`, `dropGadget_subset_daisy`, `replayGadget_subset_daisy`, `reorderGadget_subset_daisy`, `TofuModelCheckValid`, `tofuModelCheck_polyTimeReducible_compMC`, `tofuModelCheck_mem_PSPACE`, `tofuModelCheck_polyTimeReducible_ltlModelCheck`, `TofuBinaryModelCheckValid`, `tofuModelCheck_singleton_iff_binary` |
| Definition `def:drop` (L533–577): Drop Gadget `D_ℓ(c)` | `DropState`, `dropTr`, `dropGadget` |
| Definition `def:replay` (L591–683): Replay Gadget `R_ℓ(c)` | `IsEraseOne`, `ReplayState`, `replayTr`, `replayGadget` |
| Definition `def:reorder` (L707–781): Reorder Gadget `O_ℓ(c)` | `ReorderState`, `reorderTr`, `reorderGadget` |
| Reorder Permutation Property (L794–798) | `reorderGadget_replay_perm_reachable`, `reorderGadget_replay_sound` |
| Theorem `prop:finite` (L810–822): Finiteness | `gadgets_finite`, `card_dropState`, `card_replayState`, `card_reorderState` |
| Theorem `prop:sound-complete` (L831–844): Soundness & Completeness | `buchi_nonempty_iff_lasso`, `decideModelCheck_eq_true_iff`, `exists_counterexample_of_decideModelCheck_false`, `tofu_drop_sound_and_complete`, `tofu_replay_sound_and_complete`, `tofu_reorder_sound_and_complete` |
| Appendix Theorem (L1229–1251): Livelock Freedom | `dropGadget_no_nonEnd_livelock`, `replayGadget_no_nonEnd_livelock`, `reorderGadget_no_nonEnd_livelock`, `dropGadget_gf_done_iff`, `replayGadget_gf_done_iff`, `reorderGadget_gf_done_iff`, `dropGadget_eventually_const`, `replayGadget_eventually_const`, `reorderGadget_eventually_const` |
| Theorem `prop:composability` (L1253–1267): Multi-Channel Composability | `GadgetKind`, `mkChannelGadget`, `gadgets_compose_no_sync`, `tofu_composability_sound_and_complete` |

## Formalization Notes

- **Action-trace inclusion `Gadget(Q) ⊆ Daisy(Q)` (Remark, `main.tex:496–502`)**: In `main.tex`, `channelProcess c` has inputs `Send(c)` and outputs `Recv(c) ∪ Peek(c)`, whereas the fault gadgets `D_ℓ(c)`, `R_ℓ(c)`, and `O_ℓ(c)` act on the channel-attacker side (`Recv(c)`/`Peek(c)`/`Send(c)` polarity relative to `P`, plus the gadget-internal `skip(c)` action; see `gadget_channelProcess_polarity_mismatch` and `*_skip_not_in_channelProcess_daisy`). We formalize both direct, unmapped action-trace inclusion into the fixed-interface `channelAttackerDaisy c` process (`dropGadget_subset_channelAttackerDaisy`, `replayGadget_subset_channelAttackerDaisy`, `reorderGadget_subset_channelAttackerDaisy`, with composition soundness `models_compose_*_of_channelAttackerDaisy`) and trace inclusion into `(channelProcess c).daisy` modulo `hideChannelSkip` erasure of `skip(c)` to silent `τ` (`dropGadget_subset_daisy`, `replayGadget_subset_daisy`, `reorderGadget_subset_daisy`).
- **Full `RExistsASP` threat-model obligations (`def:threat`, `thm:easp-pspace`, `main.tex:432–453, 477–494`)**: `RExistsASP` enforces all semantic conditions of `def:threat`—structural well-formedness, clean-system correctness (`P ∥ Q₀ ∥ ⋯ ∥ Qₘ ⊨ φ`), non-triviality (`HasInfiniteRun`), and Daisy attackability (`P ∥ Daisy(Q₀) ∥ ⋯ ∥ Daisy(Qₘ) ⊭ φ`)—with unconditional equivalence `mem_rExistsASP_iff_hasAttack` and unconditional `PSPACE` membership `rExistsASP_mem_PSPACE` proved via polynomial-time reductions to `CompMCValid`, `CompMCViolation`, and `LTLModelCheckValid` (`rExistsASPCleanValid_mem_PSPACE`, `rExistsASPNontrivial_mem_PSPACE`, `rExistsASPDaisy_mem_PSPACE`).
- **Variable-arity multi-gadget Tofu model checking (Remark, `main.tex:469–474, 496–502`)**: `TofuMCInstance` and `TofuModelCheckValid` formalize variable-arity multi-gadget composition `P ∥ G₀ ∥ ⋯ ∥ G_j ⊨ φ`, proved in `PSPACE` via `CompMCValid` (`tofuModelCheck_mem_PSPACE`), while preserving the binary `(P, G, φ)` specialization `TofuBinaryModelCheckValid` (`tofuBinaryModelCheck_mem_PSPACE`) and exact singleton equivalence `tofuModelCheck_singleton_iff_binary`.

## Upstream Libraries Reused

- **Cslib**: `Cslib.Automata.NA.Buchi`, `Cslib.Automata.ωAcceptor`, `Cslib.ωLanguage.IsRegular`, `Cslib.LTS`, `Cslib.ωSequence`.
- **CslibFrontier**: `Cslib.Complexity.PSPACE`, `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.inter_mem_PSPACE`, `Cslib.Complexity.setOf_exists_mem_PSPACE`, `Cslib.Reachability.exists_polyBounded_space_savitch`, `Turing.MultiTapeTM.ComputableInPolyTime`, `Turing.MultiTapeTM.Decoder`, and `enc_structure`.
- **Mathlib**: finite sets and cardinalities (`Fintype`, `Finset`), lists and permutations (`List.Perm`), filters (`Filter.Frequently`), and reflexive-transitive closures (`Relation.ReflTransGen`, `Relation.TransGen`).

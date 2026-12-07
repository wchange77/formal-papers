# Accelerating Protocol Synthesis and Detecting Unrealizability with Interpretation Reduction

Lean 4 (`v4.36.0`) formalization of Derek Egolf and Stavros Tripakis, *"Accelerating Protocol Synthesis and Detecting Unrealizability with Interpretation Reduction"* (`arXiv:2501.14585v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Accelerating Protocol Synthesis and Detecting Unrealizability with Interpretation Reduction*
- **Author(s)**: Derek Egolf, Stavros Tripakis
- **Copyright**: Copyright © 2025 Derek Egolf, Stavros Tripakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.14585 (`arXiv:2501.14585v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axioms

This formalization proves all 15 theoretical definitions, lemmas, corollaries, and theorems from Sections 2–6 and Appendix A of `arXiv:2501.14585v1` (`main.tex`), built on upstream `Cslib` labelled transition systems (`Cslib.LTS`, `Cslib.LTS.Execution`, `Cslib.LTS.OmegaExecution`) and ω-languages (`Cslib.ωSequence`, `Cslib.ωLanguage`) together with Mathlib's `Part` and finite-set APIs. Section 7 (empirical runtime benchmarks and plots for `PolySemist` vs. `Scythe`) is experimental evaluation and outside the scope of formal proof. Two minor statement discrepancies in the literal text of Section 4 (`main.tex:678-679`) and Appendix A (`main.tex:1443-1452`) are documented with compiling counterexamples and exact repairs under `## Formalization Notes` below.

## Module Structure

- `Papers/arxiv_2501_14585/Grammar.lean` — Sorted compositional expression grammars (`Expr`, `Production`, `ExprGrammar`), interpretation equivalence (`InterpEquiv`), subsumption modulo interpretation equivalence (`SubsetModInterp`), annotated non-terminal caches (`AnnotatedCache`, `Valid`, `IsSaturated`, `extend`), and Corollary 1 (`cor:mod-interp-equiv`).
- `Papers/arxiv_2501_14585/Protocol.lean` — Symbolic TLA⁺ protocols (`Protocol`, `Protocol.toLTS` via `Cslib.LTS`), finite action-annotated runs (`FiniteRun`), lassos (`Lasso`, `Lasso.omegaStates`, `Lasso.omegaActions`), strong/weak fairness over `Cslib.LTS.OmegaExecution` and its equivalence to unfair cycles (`Protocol.isFairOmegaRun_lasso_iff_isUnfairCycle`), temporal properties (`ProtocolProperty` on `Cslib.ωLanguage`), protocol sketches (`ProtocolSketch`, `Completion`), and the four counterexample classes (`Counterexample`, `Protocol.IsCounterexample.not_satisfies`).
- `Papers/arxiv_2501_14585/Pruning.lean` — Pruning constraints (`PruningConstraint`, `Satisfies`, `interps`), parametric gadgets (`chiMove`, `chiDisable`, `chiEnable`), generalization constructors (`piSafe`, `piDead`, `piLive`, `piStut`, `piStutAlt`, `generalize`), exactness (`IsUnderPruning`, `IsOverPruning`, `IsExactPruning`), Lemmas 1–5, Theorems 1–2, and Lemma 8 (Appendix A).
- `Papers/arxiv_2501_14585/Synthesis.lean` — Reduced search space `U = ⟨G, 𝒜, V, Π⟩` (`SearchSpace`, `prune`, `abstract`), bottom-up enumerator (`pickStep`, `pick`), verifier interface (`Verifier`), CEGIS synthesis algorithm (`synthStep`, `synth`), Problem 1 (`IsSynthesisSolution`), Lemmas 6–7, and Theorems 3–5.
- `Papers/arxiv_2501_14585/Witnesses.lean` — Non-degenerate intended-domain realizable and unrealizable synthesis witnesses (`synth_realizable_witness`, `synth_unrealizable_witness`) on infinite syntactic grammars with finite interpretation quotients, plus compiling counterexamples for the two statement repairs (`not_piLiveLiteral_exact`, `not_piStutAltLiteral_exact`).

## Theorem Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2501_14585.*`) | Notes |
| :--- | :--- | :--- |
| Problem 1 (`problem:instance`, L461–466) | `IsSynthesisSolution`, `synth_solves_synthesis_problem` | Solved under Theorem 5's finiteness conditions |
| Lemma 1 (`lem:pruning-safe`, L703–709) | `satisfies_piSafe_iff`, `piSafe_isExact` | Exact safety pruning |
| Lemma 2 (`lem:pruning-dead`, L715–721) | `satisfies_piDead_iff`, `piDead_isExact` | Exact deadlock pruning |
| Lemma 3 (`lem:pruning-live`, L727–733) | `satisfies_piLive_iff`, `piLive_isExact` | Exact with loop-action exclusion repair (see Formalization Notes) |
| Lemma 4 (`lem:pruning-stut`, L739–746) | `pruning_stut` | Sound stuttering pruning (non-exact) |
| Theorem 1 (`thm:pruning-forward`, L752–759) | `generalize_forward` | Forward pruning soundness |
| Theorem 2 (`thm:pruning-backward`, L771–780) | `generalize_backward` | Backward pruning soundness (preserves solutions) |
| Lemma 5 (`lem:interp-equiv`, L958–962) | `PruningConstraint.satisfies_iff_of_interpEquiv` | Invariance of `Π` under `≡_𝒜` |
| Corollary 1 (`cor:mod-interp-equiv`, L1004–1008) | `AnnotatedCache.exists_interpEquiv_mem_inter_of_mem_sdiff` | Derived from `language_subsetModInterp` (`L(G) ⊆_𝒜 L(V)`) |
| Lemma 6 (`lem:reduction-complete`, L1010–1016) | `reduction_complete`, `reduction_complete_singleHole` | Multi-hole and single-hole forms |
| Lemma 7 (`lem:pick-complete`, L1027–1031) | `pick_complete` | Completeness of `Pick(U) = ⊥` |
| Theorem 3 (`thm:soundness`, L1045–1049) | `synth_sound` | Soundness of `Synth(S, Φ) = e` |
| Theorem 4 (`thm:completeness`, L1059–1063) | `synth_complete` | Completeness of `Synth(S, Φ) = ⊥` |
| Theorem 5 (`thm:termination`, L1073–1079) | `synth_terminates` | Well-founded lexicographic termination proof |
| Lemma 8 (Appendix A, `lem:pruning-stut-alt`, L1479–1485) | `satisfies_piStutAlt_iff`, `piStutAlt_isExact` | Exact with can-enable deadlock repair (see Formalization Notes) |

## Formalization Notes

1. **Loop-action exclusion in `Acts_strong^(s)` and `Acts_weak` (Lemma 3 / `lem:pruning-live`, `main.tex:672-679`, `arXiv:2501.14585v1`)**:
   In `main.tex:564-568`, a loop is defined to be a strongly (resp. weakly) fair cycle if there exists a strongly (resp. weakly) fair action *that is not taken in the loop* and is enabled at some (resp. all) states in the loop. In `main.tex:677-679`, however, the prose omits defining `Acts_weak` explicitly and defines `Acts_strong^(s)` as "the set of strongly fair, disabled, can-enable actions in `S` at state `s`", omitting the condition that the action is not taken in the loop. Under that literal reading (`Papers.arxiv_2501_14585.piLiveLiteral`), enabling a strongly fair action `A` at a cycle state `s₁` where `A` was disabled—when `A` is already taken at another state `s₀` of the loop—satisfies `piLiveLiteral` without destroying the liveness counterexample, making `piLiveLiteral` under-pruning and refuting exactness (`Papers.arxiv_2501_14585.not_piLiveLiteral_exact`, proved under standard Lean axioms on the 2-state, 2-action sketch `liveCexSketch`). Requiring actions in both `weakLoopActs` and `strongLoopActsAt` (alongside the strongly fair, disabled in `e`, and can-enable conditions) not to be taken in the loop (`a ∉ L.loopActions`, matching `main.tex:564-568`) restores exactness (`satisfies_piLive_iff`, `piLive_isExact`).

2. **Can-enable restriction in `χ_deadlocked` (Lemma 8, Appendix A / `lem:pruning-stut-alt`, `main.tex:1443-1452`, `arXiv:2501.14585v1`)**:
   In Appendix A (`main.tex:1443-1444` and `1452`), `χ_deadlocked` is written as `⋀_{A ∈ Acts} ⋁_{h ∈ pre(A)} h(s_k) ≠ True` where `Acts` is the set of all actions. Whenever the sketch contains an action `A₂` that is already disabled at `s_k` by a fixed (non-hole) pre-condition and has no pre-holes (or all its pre-holes evaluate to `True` at `s_k`), the inner disjunction for `A₂` evaluates to `False`, so `χ_deadlocked` cannot detect that `s_k` has become a deadlock state in a completion `e₂` that disables all remaining actions. Under that literal formula (`Papers.arxiv_2501_14585.piStutAltLiteral`), `e₂` violates `piStutAltLiteral` even though `r` is no longer a stuttering counterexample of `e₂`, making `piStutAltLiteral` over-pruning and refuting exactness (`Papers.arxiv_2501_14585.not_piStutAltLiteral_exact`, proved under standard Lean axioms on the 2-state, 2-action sketch `stutAltCexSketch`). Restricting the outer conjunction of `chiDeadlocked` to can-enable actions at `s_k` (`canEnableActs S s_k`, the exact De Morgan dual of `χ_enable(Acts_dead, {s_k})`) restores exactness (`satisfies_piStutAlt_iff`, `piStutAlt_isExact`).

3. **Standing modeling conventions and Theorem 5 hypotheses (`main.tex:312, 368-369, 380-477, 1073-1088`)**:
   - Action post-conditions are formalized as deterministic per-variable update clauses (`fixed` or `hole`), matching Section 2 (`main.tex:380-385`, `438-443`) and Appendix A (`main.tex:1454-1459`).
   - Theorem 5 (`synth_terminates`) makes explicit the standing sketch-finiteness assumptions (`[Fintype Act]`, `[Fintype Var]`, `[Fintype S.PreHole]` from `main.tex:312, 368-369, 414-421`), the explicit model-checker interface `(ver : Verifier S Φ)` (`main.tex:172-177, 484-485, 518-521`), the finite-state-domain assumption stated in the paper's proof (`main.tex:1081`: "We synthesize protocol instances with finite domain state variables, so the size of `𝒜` is bounded") as `[Finite S.State]`, and `HasFiniteQuotients` requiring `(G.reachableAnnotated 𝒜).Finite` across all reachable annotated non-terminals (needed for bottom-up `Pick` cache saturation to terminate; for grammars with finitely many non-terminals, this coincides with finitely many equivalence classes modulo `≡_𝒜` per non-terminal).
   - `main.tex` references Figure 3 in Section 3 for procedural pseudocode of `Synth`, `Pick`, `Prune`, and `Abstract` (not included in the staged source); the formalization implements the exact CEGIS loop, bottom-up annotated non-terminal saturation, pruning update, and interpretation-vector extension described across Sections 3–5 (`main.tex:511-536`, `878-969`).

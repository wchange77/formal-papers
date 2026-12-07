# Environment-Sensitive Lexicographic Disambiguation for Contextual Parsing

Lean 4 formalization of Alejandro Luis Vaz Mayato, *"Environment-Sensitive Lexicographic Disambiguation for Contextual Parsing"* (`arXiv:2607.07728`). All definitions, theorems, complexity bounds, case-study walkthroughs, parametric nested-ambiguity bounds, and formalization-note witnesses are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

## Source & Attribution

- **Title:** *Environment-Sensitive Lexicographic Disambiguation for Contextual Parsing*
- **Author(s):** Alejandro Luis Vaz Mayato
- **Copyright:** Copyright © 2026 Alejandro Luis Vaz Mayato (retained under CC BY 4.0).
- **Source:** https://arxiv.org/abs/2607.07728 (`arXiv:2607.07728`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** This Lean 4 formalization is an AI-generated mathematical adaptation of the source preprint (statements and proofs translated and formalized in Lean 4); no endorsement by the original author is implied.

## Module Structure

All declarations reside in `namespace Papers.arxiv_2607_07728` and are re-exported by `Papers/arxiv_2607_07728.lean`.

| Module | Paper Sections | Key Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2607_07728/Model.lean` | §2.1–§2.3, §3.2, §4.2 | `SPPF`, acyclicity (`WellFormed` via `Cslib` `Relation.Acyclic` & `CslibFrontier` topological ranks), `HasAmbiguityBound`, `HasDerivLengthBound`, `ambiguityDensity` (`1 ≤ δ ≤ k`), `GrammarCompatible` (over Mathlib `ContextFreeGrammar`), `DisambiguationSpec`, `IsWellBehavedChooser`, strict total order & `List.Lex` lifting. |
| `Papers/arxiv_2607_07728/Algorithm.lean` | §3.1–§3.2, §4.1, §4.3–§4.4 | Tournament fold & initial-winner independence (`tournamentFold_perm_invariant`), lexicographic elimination `Z`, Theorem 4.1 (`solveCandidates_eq_some_of_isLexMax`, `solve_at_node_isLexMax`), fuel-based build `U` and run `R`, termination on well-formed SPPFs (`buildFuel_terminates_of_wellFormed`, `runFuel_terminates_of_wellFormed`), determinism across valid enumerations (`build_enum_independent`, `run_enum_independent`), reachable self-loop divergence, and unreachable-cycle termination witness. |
| `Papers/arxiv_2607_07728/Memoization.lean` | §3.2, §4.5, §2.2 (`t ≤ n`) | `MemoCache`, `Cslib.Algorithms.Lean.TimeM`-instrumented exploratory memoization (`memoExploreM`), per-node cached cost `≤ 4 |H| r + 1` (`memoSolveM_cached_time_le`), full amortized bound `≤ 12(r+1) ∑ |H|` under `ExploreContextInvariant` (`memoRunM_sound_and_time_le`), unconditional cache-flushing repair (`memoRunFlushM_sound`), and single-visit definitive traversal (`definitiveVisits_nodup_of_positiveSpans`). |
| `Papers/arxiv_2607_07728/Complexity.lean` | §4.5–§4.6 | `Cslib.CostIsBigO` asymptotic time bounds `O(|H| r)` (`perNodeSolve_costIsBigO`), `O(δ n r)` (`totalSolver_costIsBigO_density`), `O(k n r)` (`totalSolver_costIsBigO_bounded`), `O(n)` (`totalSolver_costIsBigO_linear`), §4.6 memory bound `O(n + k C + k r)` (`peakActiveMemory_le`, `peakActiveMemory_costIsBigO`), and compiling counterexamples to context-blind `BP`-keyed caching (`exploreBuild_depends_on_context`, `global_bp_cache_diverges_across_mutation`). |
| `Papers/arxiv_2607_07728/CaseStudy.lean` | §6.1–§6.2, §6.4, App. A | All 24 Appendix A non-terminals (`DSLNonterminal`), 24 EBNF terminal token classes (`DSLToken`), core CFG (`dslCoreGrammar`, `maxRuleLength = 8`), `DSLContext`, recursive AST `DSLNode`, well-behaved chooser `dslSpec` (`dslSpec_wellBehaved`, `dslSpec_call_wins_iff_declared`), and enumeration-independent proofs for `x(x + 1)` (`xMul_resolves_to_implicit_mul`), `f(x) := x; f(0)` (`declThenCall_resolves_to_call`), and `f(0); f(x) := x` (`callThenDecl_resolves_to_implicit_mul`). |
| `Papers/arxiv_2607_07728/NestedAmbiguity.lean` | §6.3, §5.2 | Exact acyclic SPPF parse-tree counter (`parseTreeCount`), parametric nested ambiguity `f(f(...(0)...))` (`nestedCallSPPF m`: size `4m + 2`, `k = 2`, `2^m` parse trees via `nestedCallSPPF_parseTreeCount`, exact disambiguation via `nestedCallSPPF_run_exact`, `O(m)` memoized time via `nestedCallSPPF_explore_costIsBigO`), and joint non-vacuity witness (`main_theorems_nonvacuous`). |

## Upstream Reuse

The formalization builds directly on upstream declarations from `Mathlib`, `Cslib`, and `CslibFrontier`:

- `Mathlib.Computability.ContextFreeGrammar` (`ContextFreeGrammar`, `ContextFreeRule`, `Symbol`)
- `Mathlib.Data.List.Lex` (`List.Lex`, strict total order preservation)
- `Cslib.Foundations.Relation.Defs` (`Relation.Acyclic`)
- `CslibFrontier.Foundations.Relation.Acyclic` (`Relation.Acyclic.exists_rank`, `Relation.acyclic_iff_exists_rank`)
- `Cslib.Algorithms.Lean.TimeM` (`Cslib.Algorithms.Lean.TimeM`)
- `CslibFrontier.Foundations.Analysis.Asymptotics.CostBound` (`Cslib.CostIsBigO`, `Cslib.CostIsBigO.of_le_add_mul`)

## Formalization Notes

1. **Exploratory memoization across context mutations (`main.tex:234`, §4.5, `arXiv:2607.07728`):**
   The preprint writes that because exploratory builds do not embed context-dependent state directly into nodes, *"the result of an exploratory build depends solely on the structure of $H$ and may be safely memoized."* However, when $H$ is ambiguous (or reaches an ambiguous descendant), an exploratory build $U(H, C, \mathrm{false})$ invokes $Z(H, C)$ and hence the context-dependent chooser $E(\cdot, \cdot, C)$, so the selected derivation—and therefore the built exploratory node—can vary with $C$. We formalize this on the well-formed 8-node SPPF `Papers.arxiv_2607_07728.cacheCexSPPF` (`k = 2`, `r = 3`, well-behaved chooser `cacheCexSpec` for all contexts):
   - `Papers.arxiv_2607_07728.exploreBuild_depends_on_context` proves `exploreBuild ... .ambig false ≠ exploreBuild ... .ambig true`.
   - `Papers.arxiv_2607_07728.global_bp_cache_diverges_across_mutation` proves that a global backpointer-only cache (`memoRunM`) hits the stale cached exploratory result after a left-to-right context mutation and diverges from unmemoized `run`.
   - **Sharp repairs:** (i) within any fixed context `c`, `Papers.arxiv_2607_07728.memoExploreM_sound_and_time_le` establishes exact soundness and amortized $O(\delta n r)$ time; (ii) across a full run, `Papers.arxiv_2607_07728.memoRunM_sound_and_time_le` establishes exact soundness and $O(\delta n r)$ time under `Papers.arxiv_2607_07728.ExploreContextInvariant`; and (iii) for arbitrary host contexts without invariance assumptions, `Papers.arxiv_2607_07728.memoRunFlushM_sound` establishes unconditional soundness when the exploratory cache is flushed upon context mutation.

2. **Termination biconditional with unreachable cycles (`main.tex:219`, §4.3, `arXiv:2607.07728`):**
   The preprint states that *"termination is guaranteed if and only if $B$ is a well-formed SPPF."* The sufficiency direction holds unconditionally (`Papers.arxiv_2607_07728.buildFuel_terminates_of_wellFormed`, `Papers.arxiv_2607_07728.runFuel_terminates_of_wellFormed`), and a reachable self-loop diverges for all fuel values (`Papers.arxiv_2607_07728.buildFuel_selfLoop_diverges`). For a fixed start backpointer, however, the literal converse fails when $B$ contains a cycle unreachable from `B.start`: `Papers.arxiv_2607_07728.runFuel_terminates_despite_unreachable_cycle` proves that `unreachableCycleSPPF` is not well-formed yet `runFuel` terminates in 1 step. The exact biconditional characterizes acyclicity of the subgraph reachable from `B.start` (or universal termination from every node $H \in B$).

3. **Empirical measurements and Appendix A token count (`main.tex:395, 485-526, 578-615`):**
   Section 6.4 reports empirical Rust benchmark runtimes on a MacBook Air M4; these hardware measurements are non-mathematical evaluation data outside theorem scope (while the theoretical $O(\delta n r)$ and $O(n)$ bounds they illustrate are proved in `Complexity.lean` and `NestedAmbiguity.lean`). In Appendix A, the printed EBNF contains 24 non-terminals (`Papers.arxiv_2607_07728.dslNonterminals_card`) and 24 distinct terminal token classes (`Papers.arxiv_2607_07728.dslTokens_card`), whereas the prose at `main.tex:395` mentions 25 lexer token types.

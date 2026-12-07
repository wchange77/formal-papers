# Causal Past Logic for Runtime Verification of Distributed LLM Agent Workflows

Lean 4 (`v4.36.0`) formalization of Benedikt Bollig, *Causal Past Logic for Runtime Verification of Distributed LLM Agent Workflows* (`arXiv:2605.20923`).

## Source & Attribution

- **Title**: *Causal Past Logic for Runtime Verification of Distributed LLM Agent Workflows*
- **Author(s)**: Benedikt Bollig
- **Copyright**: Copyright © 2026 Benedikt Bollig (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.20923 (`arXiv:2605.20923`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formal mathematical definitions, algorithms, lemmas, and theorems in `main.tex` of `arXiv:2605.20923`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`:

- **Section 3 (Message Sequence Charts)**: Definition 1 (`MSC`), acyclicity implying the causal partial order (`causalPartialOrder`), previous-local (`lastLocal`) and latest-visible (`lastVisible`) navigation, 1-based lifeline indexing (`localIndex`, `nthEvent`), causal-past decompositions for non-receive and receive events, and existence of linear extensions (`exists_linearExtension`).
- **Section 4 (Causal Past Logic)**: Definition 2 (`VarTerm`, `Atom`, `Formula`), derived modalities (`pastAt`, `past`, `seen`), subformula and monitored-variable closures (`sub`, `crossVars`, `localVars`), Definition 3 (`evalTerm`, `evalAtom`, `MSC.Satisfies`), the past-time `Since` recurrence (`satisfies_since_iff`), and exact semantic characterizations of `P_A`, `P`, and `Seen_A`.
- **Section 5 (Online Monitoring)**: Definition 4 (`MonitorState`, reusing `Cslib.Distributed.VectorClock`), Algorithm 1 (`mergeMessage`, `preparePreEval`, `finishEvent`, `onEvent`, `stepEvent`, `runMonitor`), Algorithm 2 (`evalFormula`), Definition 5 (`CoherentPreEval`), Lemma 1 (`local_evaluation`), Lemma 2 (`monitor_invariants`), and Theorem 1 (`monitor_correctness`, `monitor_correctness_at_event`, `monitor_correctness_val`).
- **Section 2 (Distributed Code Review Example)**: Formalization of the 3-lifeline, 7-event MSC from Figure 2 (`reviewMSC`), its send-time linear extension (`reviewLinearExt`) where the late failure send precedes the merge choice event, denotational and online-monitor verification of the merge guard at `cdec` (`true`) and `tfrecv` (`false`), and joint non-vacuity witnesses (`coherentPreEval_nonvacuous`, `monitor_correctness_nonvacuous`).

The prototype Python workflow snippet in Section 5 (`lst:impl`, `main.tex:1023-1051`) is an implementation illustration rather than a formal mathematical claim.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2605_20923.lean](Papers/arxiv_2605_20923/) | Public re-export umbrella for `Papers.arxiv_2605_20923` |
| [MSC.lean](Papers/arxiv_2605_20923/MSC.lean) | Definition 1 (`EventKind`, `MSC`), local and causal partial orders, `lastLocal`, `lastVisible`, `nthEvent`, causal-past decomposition, linear extensions |
| [CPLSyntax.lean](Papers/arxiv_2605_20923/CPLSyntax.lean) | Definition 2 (`VarTerm`, `Atom`, `Formula`), derived modalities (`pastAt`, `past`, `seen`), `sub`, `crossVars`, `localVars` |
| [CPLSemantics.lean](Papers/arxiv_2605_20923/CPLSemantics.lean) | Definition 3 (`MSC.evalTerm`, `evalAtom`, `MSC.Satisfies`), `Since` recurrence, semantics of derived modalities |
| [MonitorState.lean](Papers/arxiv_2605_20923/MonitorState.lean) | Definition 4 (`MonitorState`, `MonitorMessage`, `DistributedState`), Algorithms 1 and 2 (`evalFormula`, `onEvent`, `stepEvent`, `runMonitor`), `EffectConsistent`, `evalAtStep`, `evalAtEvent` |
| [LocalEval.lean](Papers/arxiv_2605_20923/LocalEval.lean) | Definition 5 (`CoherentPreEval`) and Lemma 1 (`local_evaluation`) |
| [EventUpdate.lean](Papers/arxiv_2605_20923/EventUpdate.lean) | `StableStateInvariant`, `PrefixInvariant`, `coherentPreEval_at_step`, Lemma 2 (`monitor_invariants`), and Theorem 1 (`monitor_correctness`, `monitor_correctness_at_event`, `monitor_correctness_val`) |
| [CodeReviewExample.lean](Papers/arxiv_2605_20923/CodeReviewExample.lean) | Section 2 Figure 2 concurrent code review MSC, send-time linear extension, guard verdicts, and joint non-vacuity witnesses |

## Correspondence with `arXiv:2605.20923`

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2605_20923.*`) |
| :--- | :--- |
| Figure 2 (`fig:review-trace`, `L322-369`) | `reviewMSC`, `reviewLinearExt`, `reviewGuard_holds_at_cdec`, `reviewGuard_fails_at_tfrecv`, `reviewMonitor_eval_cdec`, `reviewMonitor_eval_tfrecv` |
| Definition 1 (`L425-474`) | `EventKind`, `MSC` |
| Causal partial order (`L481-484`) | `MSC.causalLe`, `MSC.causalLt`, `MSC.causalPartialOrder` |
| Definition 2 (`def:cpl-syntax`, `L501-518`) | `VarTerm`, `Atom`, `Formula` |
| Navigation (`L535-546`) | `MSC.lastLocal`, `MSC.lastVisible`, `MSC.lastLocal_max_unique`, `MSC.lastVisible_max_unique` |
| Definition 3 (`def:cpl-semantics`, `L578-602`) | `MSC.evalTerm`, `evalAtom`, `MSC.Satisfies` |
| Derived modalities (`L610-641`) | `Formula.pastAt`, `Formula.past`, `Formula.seen`, `MSC.satisfies_pastAt_iff`, `MSC.satisfies_past_iff`, `MSC.satisfies_seen_iff` |
| Definition 4 (`def:monitor-state`, `L670-690`) | `MonitorState`, `MonitorMessage`, `DistributedState` |
| Algorithm 1 (`alg:event-update`, `L704-743`) | `mergeMessage`, `preparePreEval`, `finishEvent`, `onEvent`, `stepEvent`, `runMonitor` |
| Algorithm 2 (`alg:formula-eval`, `L753-772`) | `runtimeEvalTerm`, `evalFormula` |
| Definition 5 (`def:coherent-pre-evaluation`, `L774-818`) | `CoherentPreEval`, `coherentPreEval_at_step` |
| Lemma 1 (`lem:local-evaluation`, `L820-875`) | `local_evaluation` |
| Lemma 2 (`lem:monitor-invariants`, `L877-987`) | `StableStateInvariant`, `prefix_invariant`, `monitor_invariants` |
| Theorem 1 (Monitor correctness, `L995-1021`) | `monitor_correctness`, `monitor_correctness_at_event`, `monitor_correctness_val` |
| Linear extension existence (`L697, 996`) | `MSC.IsLinearExtension`, `MSC.exists_linearExtension` |

## Upstream Reuse

- **CslibFrontier**: `Cslib.Distributed.VectorClock` (`CslibFrontier.Computability.Distributed.VectorClock.Clocks`) for per-lifeline vector clocks `L → ℕ` with coordinatewise `⊔` (`max`).
- **Mathlib**: `Relation.ReflTransGen` / `Relation.TransGen` (`Mathlib.Logic.Relation`), immediate-successor covering `CovBy` (`Mathlib.Order.Cover`), and finite sets/types (`Mathlib.Data.Finset.*`, `Mathlib.Data.Fintype.*`).

## Formalization Notes

- **Store-update coupling (`EffectConsistent`)**: Algorithm 1 (`main.tex:727`) updates the local store via `σ_A ← effect(e, σ_A)` and Lemma 2 (`main.tex:927-928`) uses that the updated local store induces `val(e)`. The formalization explicitly models `effect` in `onEvent`/`stepEvent` under `EffectConsistent M initStore effect` (which holds for genuine stateful updates, as verified in `reviewEffect_consistent`), and also provides the direct MSC-valuation corollary `monitor_correctness_val` with `effect := fun e _ ↦ M.val e` requiring no store-compatibility assumption.
- **Derived modalities in primitive CPL syntax**: Following `main.tex:663-665`, derived shorthands (`P_A`, `P`, `Seen_A`) are unfolded into the seven primitive constructors of Definition 2 using `φ ∨ ¬φ` (or `α₀ ∨ ¬α₀` on a variable-free 0-ary atom for `Seen_A`) so that `Formula` matches Definition 2 and Algorithm 2 constructor-for-constructor.

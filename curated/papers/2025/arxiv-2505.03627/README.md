# Revisiting Lower Bounds for Two-Step Consensus (`arXiv:2505.03627`)

Complete Lean 4 (`v4.36.0`) formalization of Fedor Ryabinin, Alexey Gotsman, and Pierre Sutra,
*"Revisiting Lower Bounds for Two-Step Consensus"* (`arXiv:2505.03627`, PODC '25).

All definitions, lemmas, protocols, lower bounds, upper bounds, and separation witnesses in
`main.tex` are formalized and verified under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorems.

## Source & Attribution

- **Title**: *Revisiting Lower Bounds for Two-Step Consensus*
- **Author(s)**: Fedor Ryabinin, Alexey Gotsman, Pierre Sutra
- **Copyright**: Original paper copyright (c) 2025 the author(s)
- **Source**: https://arxiv.org/abs/2505.03627 (`arXiv:2505.03627`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All declarations live in `namespace Papers.arxiv_2505_03627` and are exported through
`Papers/arxiv_2505_03627.lean`.

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Def. 1 (`f`-resilient protocol, `main.tex:240-242`) | `TaskProtocol.IsFResilient`, `ObjectProtocol.IsFResilient` | `Model.lean` |
| Def. 2 (`E`-faulty synchronous run, `main.tex:248-258`) | `TaskRun.IsEFaultySync`, `ObjectRun.IsEFaultySync` | `Model.lean` |
| Def. 3 (two-step run for `p`, `main.tex:261-263`) | `TaskRun.IsTwoStepFor`, `ObjectRun.IsTwoStepFor` | `Model.lean` |
| Def. 4 (`def:fast-task`, `e`-two-step task, `main.tex:264-274`) | `TaskProtocol.IsETwoStep` | `Model.lean` |
| Def. 5 (`def:ets-obj`, `e`-two-step object, `main.tex:538-547`) | `ObjectProtocol.IsETwoStep`, `ObjectProtocol.IsETwoStepItem1` | `Model.lean` |
| DLS resilience bound (`n ≥ 2f + 1`, `main.tex:183, 558, 661`) | `task_resilient_card_ge`, `object_resilient_card_ge` | `TaskDLS.lean`, `ObjectDLS.lean` |
| Lemma 2 (`lem:init`, `main.tex:565-568`) | `eFaultySync_start_of_agree_compl` | `TaskDLS.lean` |
| Lemma 3 (`prop:zero`, `main.tex:570-577`) | `task_lower_exists_zero_twoStep` | `TaskLowerBound.lean` |
| Theorem 1, "only if" (`lower:task`, `main.tex:280-283, 554-655`) | `task_lower_bound` | `TaskLowerBound.lean` |
| Theorem 2, "only if" (`lower:object`, `main.tex:284-287, 548, 657-720`) | `object_lower_bound`, `object_lower_bound_item1` | `ObjectLowerBound.lean` |
| Fig. 1 & §C.1 unified protocol (`fig:alg`, `main.tex:294-438, 725-767`) | `fastTaskProtocol`, `fastObjectProtocol`, `FastLocalState`, `FastMsg` | `Protocol.lean` |
| Internal `Ω` leader election (`main.tex:380, 463-467`) | `fastTask_omega_isEventuallyLeader`, `fastObject_omega_isEventuallyLeader` | `ProtocolOmega.lean` |
| Lemma 1 (`lem:fast-path-rec`, `main.tex:485-505`) | `fastTask_fastPath_recovery` | `ProtocolFastRecovery.lean` |
| Lemma 5 (`lem:fast-path-rec-obj`, `main.tex:822-843`) | `fastObject_fastPath_recovery` | `ProtocolFastRecovery.lean` |
| Lemma 4 (`lem:slow-path`, `main.tex:772-820`) | `fastTask_slowPath_lock`, `fastObject_slowPath_lock` | `ProtocolSafety.lean` |
| Task Validity & Agreement (`main.tex:231-235, 769-820`) | `fastTask_validity`, `fastTask_agreement` | `ProtocolSafety.lean` |
| Object Linearizability (`main.tex:205-208, 845-857`) | `fastObject_linearizable` | `ProtocolLinearizability.lean` |
| Task & Object Termination (`main.tex:235, 463-467`) | `fastTask_termination`, `fastObject_termination` | `ProtocolTermination.lean` |
| Theorem 1, "if" (`lower:task`, `main.tex:280-283, 304-510`) | `fastTask_isFResilient`, `fastTask_isETwoStep`, `task_upper_bound` | `ProtocolTwoStepTask.lean` |
| Theorem 2, "if" (`lower:object`, `main.tex:284-287, 304-510`) | `fastObject_isFResilient`, `fastObject_isETwoStep`, `object_upper_bound` | `ProtocolTwoStep.lean` |
| **Theorem 1** (`lower:task`, `main.tex:280-283`) | `task_implementable_iff` | `Main.lean` |
| **Theorem 2** (`lower:object`, `main.tex:284-287`) | `object_implementable_iff`, `object_implementable_iff_item1` | `Main.lean` |
| Strict task-vs-object separation at `(n, f, e) = (5, 2, 2)` | `separation_5_2_2` | `Main.lean` |
| Concrete non-degenerate protocol witnesses | `witness_task_6_2_2`, `witness_object_8_3_3` | `Main.lean` |

## Upstream `Cslib` & `CslibFrontier` Reuse

The formalization directly reuses upstream distributed-systems definitions from `Cslib` and
helpers from `CslibFrontier` rather than duplicating them:

- `Cslib.Distributed.ConcurrentObjects.IsLinearizable`, `History`, `Event`, `SeqSpec`,
  `SeqSpec.ofMachine`, `History.procSubhistory`, `History.complete`, `History.objSubhistory`
  (used in `Model.lean` for the consensus object specification and in `ProtocolLinearizability.lean`
  for `fastObject_linearizable`).
- `Cslib.Distributed.FailureDetectors.FailurePattern`, `FailurePattern.ofSucc`, `LeaderHistory`,
  `IsEventuallyLeader` (used in `Model.lean` for run failure patterns and in `ProtocolOmega.lean`
  for the internal leader election theorems `fastTask_omega_isEventuallyLeader` and
  `fastObject_omega_isEventuallyLeader`).
- `CslibFrontier` list-filter position lemmas (`List.nthFilterPos_lt_length`,
  `List.nthFilterPos_append_right`) used in `ProtocolLinearizability.lean`.

## Module Structure

| Module | Role |
| :--- | :--- |
| `Model.lean` | Partially synchronous task and object execution models, Definitions 1–5, `Cslib` linearizability and failure-pattern bridges |
| `TaskReplay.lean` | Indistinguishability, replay, and run-extension primitives for consensus tasks |
| `TaskDLS.lean` | Lemma 2 (`lem:init`) and DLS `n ≥ 2f + 1` bound for consensus tasks |
| `TaskExtract.lean` | Round-1/round-2 extraction lemmas for task lower-bound splicing |
| `TaskSplicing.lean` | Multi-run splicing contradiction for consensus tasks |
| `TaskLowerBound.lean` | Lemma 3 (`prop:zero`) and Theorem 1 "only if" (`task_lower_bound`) |
| `ObjectReplay.lean` | Indistinguishability and replay primitives for consensus objects |
| `ObjectDLS.lean` | DLS `n ≥ 2f + 1` bound for consensus objects |
| `ObjectExtract.lean` | Round-1/round-2 extraction lemmas for object lower-bound splicing |
| `ObjectSplicingRounds.lean` | Round-by-round hybrid execution construction for object splicing |
| `ObjectSplicing.lean` | Splicing contradiction for consensus objects |
| `ObjectLowerBound.lean` | Theorem 2 "only if" using only Def. 5 item 1 (`object_lower_bound_item1`, `object_lower_bound`) |
| `Protocol.lean` | Unified Figure 1 + §C.1 protocol (`fastTaskProtocol`, `fastObjectProtocol`) with internal heartbeats |
| `ProtocolInvDefs.lean` | Unified trace semantics and 19-field inductive safety invariant `StateInv` |
| `ProtocolInvTick.lean` | Preservation of `StateInv` across `tick` and `propose` transitions |
| `ProtocolInvRecvA.lean` | Preservation of `StateInv` across `propose`, `oneA`, `oneB`, and `twoA` message deliveries |
| `ProtocolInv.lean` | Preservation of `StateInv` across `twoB`, `decide`, `heartbeat`, and `wakeup` deliveries, plus `TaskRun`/`ObjectRun` embeddings |
| `ProtocolFastRecovery.lean` | Lemmas 1 and 5 (`fastTask_fastPath_recovery`, `fastObject_fastPath_recovery`) and fast-decision uniqueness |
| `ProtocolSafety.lean` | Lemma 4 (`fastTask_slowPath_lock`, `fastObject_slowPath_lock`), task validity, and task agreement |
| `ProtocolLinearizability.lean` | Linearizability (`fastObject_linearizable`) against `Cslib.Distributed.ConcurrentObjects.IsLinearizable` |
| `ProtocolOmega.lean` | Unified `LiveRun` abstraction and internal timestamped-heartbeat `Ω` (`IsEventuallyLeader`) |
| `ProtocolTerminationInv.lean` | Decide-relay, ballot-boundedness, `Sent2AInv`, and quorum-trigger liveness invariants |
| `ProtocolTerminationCore.lean` | Core post-GST leader-round slow-path termination theorem (`liveRun_termination`) |
| `ProtocolTermination.lean` | Task and object termination (`fastTask_termination`, `fastObject_termination`) |
| `ProtocolTwoStepTask.lean` | Explicit `E`-faulty synchronous task runs, `fastTask_isETwoStep`, `fastTask_isFResilient`, `task_upper_bound` |
| `ProtocolTwoStep.lean` | Explicit `E`-faulty synchronous object runs, `fastObject_isETwoStep`, `fastObject_isFResilient`, `object_upper_bound` |
| `Main.lean` | Combined Theorems 1 & 2 (`task_implementable_iff`, `object_implementable_iff`, `object_implementable_iff_item1`), `separation_5_2_2`, and witnesses |
| `Papers/arxiv_2505_03627.lean` | Top-level umbrella re-exporting all submodules |

## Modeling & Implementation Notes

- **Value ordering in Theorems 1 & 2**: Figure 1 compares proposals via a total order (`≤`) in the
  task fast path and recovery tie-breaker (`main.tex:314, 407, 452, 480`). `fastTaskProtocol` and
  `fastObjectProtocol` take `[LinearOrder V]` directly, while the existential characterizations
  `task_implementable_iff` and `object_implementable_iff` require only `[Nontrivial V]` (obtaining a
  total order on any value domain via `WellOrderingRel` and `linearOrderOfSTO`).
- **Process count hypothesis**: The paper states a standing assumption `n ≥ 3` (`main.tex:225`).
  Our lower-bound and equivalence theorems weaken this to `2 ≤ Fintype.card P` (needed because at
  `n = 1, f = 1`, all processes may crash and consensus becomes vacuous).
- **Internal `Ω` and slow-path wakeup**: To make Figure 1 completely self-contained in the
  partially synchronous message-passing model (`main.tex:225-228, 380, 463-467`), `Protocol.lean`
  implements `Ω` internally via timestamped heartbeats with adaptive timeout windows
  `timeout(t) = 2Δ + ⌊t / (2Δ)⌋` (proved to satisfy `Cslib`'s `IsEventuallyLeader` in
  `ProtocolOmega.lean`), and includes a `wakeup(v)` broadcast on object `propose(v)` so that
  non-proposing correct processes learn a proposed value `knownVal` before leading a slow ballot
  and never violate object validity.
- **Immediate return on late `propose(v)`**: In `fastObjectProtocol`, if a process has already
  learned a decision `decided = some w` before calling `propose(v)`, `fastOnPropose` returns `w`
  immediately, ensuring wait-free termination for arbitrary late invocations.
- **Concurrent ballot-0 fast decisions**: In Lemma 4 (`main.tex:798`), the formal proof tracks the
  exact trace prefix up to a ballot-0 fast decision and shows by strong induction over ballots
  that every slow-ballot `2A` and every ballot-0 fast decision carries the same unique value.

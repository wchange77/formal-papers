# Concurrent Double-Ended Priority Queues (`arXiv:2508.13399`)

Lean 4 (`v4.36.0`) formalization of Panagiota Fatourou, Eric Ruppert, and Ioannis Xiradakis,
*Concurrent Double-Ended Priority Queues* (`arXiv:2508.13399`), built on Mathlib and
`Cslib.Distributed.ConcurrentObjects`. Every theorem, lemma, observation, claim, invariant,
progress property, complexity bound, and counterexample in the paper is proved without `sorry`
under standard Lean axioms.

## Source & Attribution

- **Title**: *Concurrent Double-Ended Priority Queues*
- **Author(s)**: Panagiota Fatourou, Eric Ruppert, Ioannis Xiradakis
- **Copyright**: Copyright © 2025 Panagiota Fatourou, Eric Ruppert, Ioannis Xiradakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.13399 (`arXiv:2508.13399`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Overview

All declarations live in `namespace Papers.arxiv_2508_13399` and are re-exported by
`Papers/arxiv_2508_13399.lean`. Upstream concurrent-object foundations (`Event`, `History`,
`OpCall`, `OpId`, `SeqSpec`, `SeqSpec.ofMachine`, `IsLinearizable`, `History.prec`,
`History.WellFormed`, `isLinearizable_iff_forall_obj`, `ProgressSystem`, `IsLockFree`,
`IsWaitFree`) are imported directly from `Cslib.Distributed.ConcurrentObjects`.

| Module | Contents |
| :--- | :--- |
| `Spec.lean` | Sequential DEPQ (`depqSeqSpec`) and single-ended PQ (`pqSeqSpec`) specifications, ordering helpers (`End`, `before`, `beforeLe`), and linearization-point bridge (`isLinearizable_of_linPoints`). |
| `GenericDefs.lean` | Operational semantics of Algorithm 1 (`generic-alg`, `GenericStep`, `GenericExec`) parameterized by `withDelete` and `dualConsumer`, plus history well-formedness and dual-consumer/item invariants. |
| `GenericLinearizability.lean` | Explicit linearization-point schedule (`emitAt`, `linearization`) for Algorithm 1 and structural ordering lemmas. |
| `GenericObservations.lean` | Observation 1 (`observation_assigned`), Observation 2 (`observation_real_time`), and real-time order preservation (`prec_implies_linKeyLt`). |
| `GenericLinearizabilityProof.lean` | Claim 1 (`claim_inserted`), Claim 2 (`claim_removed`), Lemma 1 (`lemma_right_responses`), and **Theorem 1** (`genericDEPQ_isLinearizable`). |
| `ProgressComplexity.lean` | Herlihy–Wing locality (`genericObj_isLinearizable_iff`), multi-consumer non-linearizability counterexample (`genericDEPQ_multiConsumer_not_linearizable`), and progress results (`genericDEPQ_insert_waitFree`, `genericDEPQ_isLockFree`, `genericDEPQ_not_isWaitFree`). |
| `ComplexityBounds.lean` | Section 3.2 space bounds: unconditional `MinPQ` bound (`genericDEPQ_minPQ_size_bound`), sharp repaired `MaxPQ` bound under `NoLateMaxInsert` (`genericDEPQ_maxPQ_size_bound_of_no_overtake`), and unbounded `MaxPQ` counterexample (`genericDEPQ_maxPQ_unbounded_counterexample`). |
| `AmortizedBounds.lean` | Section 3.2 amortized bounds: `genericDEPQ_failed_tas_le_succ_tas`, `genericDEPQ_failed_tas_le_extracts`, and `genericDEPQ_amortized_pq_ops`. |
| `Combining.lean` | Section 4 two-combiner CC-Synch wrapper (`DualConsumerSystem`, `CombiningExec`), general linearizability preservation (`combining_preserves_linearizability`), and combined Algorithm 1 linearizability (`combinedGenericDEPQ_isLinearizable`). |
| `ListDefs.lean` | Section 5 Algorithm 3 (`list-code`) operational model (`ListNode`, `ListPhase`, `ListState`, `ListStep`, `ListExec`, `IsListChain`, `DistinctInsertedKeys`, `listDualSystem`, `CombinedDistinctKeys`). |
| `ListInvariantsDefs.lean` | Inductive configuration invariant definitions (`ValidPred`, `EndListInvWith`, `EndListInv`, `InsPhaseInv`, `ListStateInv`) and core preservation lemmas for `L:ins0-cas` and `L:mark`. |
| `ListInvariants.lean` | Inductive invariant reachability (`listStateInv_at`), Invariant 1 (`invariant_head_deleted`), Invariant 2 (`invariant_big_inv`), Lemma 3 (`lemma_unmarked_reachable`), and Lemma 2 (`lemma_pred_curr`). |
| `ListLinearizability.lean` | Simulation from Algorithm 3 to Algorithm 1 (`listDEPQ_dual_isLinearizable`) and **Theorem 2** (`listDEPQ_isLinearizable`). |
| `ListExamples.lean` | Concrete Figure 1 twist example (`figure1_twist_example`) and intended-domain joint non-vacuity witnesses (`listDEPQ_combined_nonvacuous_witness`, `genericDEPQ_nonvacuous_witness`). |

## Paper-to-Lean Result Map

| Source result (`main.tex`) | Lean declaration (`Papers.arxiv_2508_13399.*`) | Notes |
| :--- | :--- | :--- |
| Section 3, Herlihy–Wing locality (`main.tex:375–379`) | `genericObj_isLinearizable_iff` | Directly applies `Cslib.Distributed.ConcurrentObjects.isLinearizable_iff_forall_obj`. |
| Observation 1 (`\label{assigned}`, `main.tex:484–492`) | `GenericExec.observation_assigned` | Every completed operation is assigned a unique linearization point; incomplete operations get at most one. |
| Observation 2 (`\label{real-time}`, `main.tex:494–505`) | `GenericExec.observation_real_time` | Every linearization point lies strictly between the operation's invocation and response. |
| Claim 1 (`\label{inserted}`, `main.tex:523–543`) | `GenericExec.claim_inserted` | Any item inserted in the sequential prefix before `op` was inserted into `MinPQ` before `op`'s step. |
| Claim 2 (`main.tex:545–595`) | `GenericExec.claim_removed` | Any item extracted in the sequential prefix before `op` was removed from `PQ(e)` or already reserved. |
| Lemma 1 (`\label{right-responses}`, `main.tex:507–521`) | `GenericExec.lemma_right_responses` | The linearization schedule is a valid sequential DEPQ execution matching all responses. |
| **Theorem 1** (`main.tex:599–602`) | `genericDEPQ_isLinearizable` | Algorithm 1 (with or without optional deletions, arbitrary `wd : Bool`) is a linearizable dual-consumer DEPQ. |
| Multi-consumer counterexample (`main.tex:605–616`) | `genericDEPQ_multiConsumer_not_linearizable` | Without the dual-consumer restriction, Algorithm 1 admits a non-linearizable 3-process execution. |
| Section 3.2 `Insert` wait-freedom (`main.tex:625–627`) | `genericDEPQ_insert_waitFree` | Wait-free `Insert` whenever underlying `MinPQ`/`MaxPQ` operations are wait-free. |
| Section 3.2 lock-freedom (`main.tex:628–630`) | `genericDEPQ_isLockFree` | Lock-freedom (`ProgressSystem.IsLockFree`) of Algorithm 1. |
| Section 3.2 non-wait-freedom (`main.tex:630–638`) | `genericDEPQ_not_isWaitFree` | Starvation execution showing `ExtractMin` is not wait-free (`¬ IsWaitFree`). |
| Section 3.2 `MinPQ` space bound (`main.tex:657–658`) | `genericDEPQ_minPQ_size_bound` | Unconditional bound `|MinPQ| ≤ n + c` for `withDelete = true`. |
| Section 3.2 `MaxPQ` space bound (`main.tex:657–658`) | `genericDEPQ_maxPQ_unbounded_counterexample`, `genericDEPQ_maxPQ_size_bound_of_no_overtake` | Counterexample for unrestricted Algorithm 1 and sharp repair `|MaxPQ| ≤ n + 1` under `NoLateMaxInsert` (see Formalization Notes). |
| Section 3.2 amortized bounds (`main.tex:659–666`) | `genericDEPQ_failed_tas_le_extracts`, `genericDEPQ_amortized_pq_ops` | Failed `TestAndSet` count ≤ extractions; total PQ operations `≤ 2·|Insert| + 3·|Extract|`. |
| Section 4 combining wrapper (`main.tex:677–726`) | `CombiningExec.combiningExec_dualConsumer`, `CombiningExec.combining_preserves_linearizability`, `combinedGenericDEPQ_isLinearizable` | Two-combiner CC-Synch wrapper enforces dual-consumer access and preserves linearizability for any `DualConsumerSystem`. |
| Figure 1 twist example (`\label{twist}`, `main.tex:969–992`) | `figure1_twist_example` | Reachable configuration with `L_min` keys `[1, 2, 3, 4, 5]` and `L_max` keys `[5, 3, 4, 2, 1]`, yet linearizable. |
| Invariant 1 (`\label{head-deleted}`, `main.tex:1008–1017`) | `invariant_head_deleted` | `Head[e]` and `LastDeleted[e]` always point to logically deleted nodes. |
| Lemma 2 (`\label{pred-curr}`, `main.tex:1022–1051`) | `lemma_pred_curr` | All four claims for `(pr, cr)` upon exiting `SL-Insert`'s `while` loop at the last preceding read of `curr`. |
| Invariant 2 (`\label{big-inv}`, `main.tex:1067–1136`) | `invariant_big_inv` | All five structural invariants on `L_e = del ++ act`, sorting, `LastDeleted[e]`, and `SL-Extract`'s `last` pointer. |
| Lemma 3 (`\label{unmarked-reachable}`, `main.tex:1138–1146`) | `lemma_unmarked_reachable` | Any node inserted into `L_e` no longer reachable from `Head[e]` has a marked `next[e]` field. |
| **Theorem 2** (`main.tex:1192–1194`) | `listDEPQ_dual_isLinearizable`, `listDEPQ_isLinearizable` | Algorithm 3 combined with the Section 4 CC-Synch wrapper is a linearizable multi-consumer DEPQ (under distinct inserted keys). |

## Formalization Notes

- **Section 3.2 `MaxPQ` space bound (`main.tex:657–658`, `arXiv:2508.13399`)**:
  Section 3.2 states that when optional lines `mindel`/`maxdel` (`withDelete = true`) are included
  in Algorithm 1 (`generic-alg`), the number of elements stored in `MinPQ` and `MaxPQ` is
  `O(n + c)`, where `n` is the number of elements currently in the DEPQ and `c` is the number of
  concurrently active operations. While the bound for `MinPQ` holds unconditionally
  (`Papers.arxiv_2508_13399.genericDEPQ_minPQ_size_bound`, proving `|MinPQ| ≤ n + c`), the
  symmetric `O(n + c)` bound does not hold as stated for `MaxPQ` in Algorithm 1: because `Insert`
  inserts into `MinPQ` before `MaxPQ` (lines `minins` and `maxins`), an `Insert(x)` can pause
  between `MinPQ.Insert(x)` and `MaxPQ.Insert(x)` while an `ExtractMin` removes `x` from `MinPQ`,
  reserves `x`, and executes `MaxPQ.Delete(x)` before `x` is present in `MaxPQ` (a no-op); when the
  paused `Insert(x)` subsequently executes `MaxPQ.Insert(x)`, `x` remains in `MaxPQ` with no
  remaining `ExtractMin` responsible for deleting it. Repeating this pattern with two processes
  (`c ≤ 2`) and `n ≤ 1` leaves arbitrarily many stale items in `MaxPQ`, as established unconditionally
  under standard Lean axioms by `Papers.arxiv_2508_13399.genericDEPQ_maxPQ_unbounded_counterexample`
  (producing a valid 2-process dual-consumer `withDelete = true` execution `maxPQLeakExec K` with
  `n ≤ 1` throughout, `c ≤ 2` throughout, and `|MaxPQ| = K` at the final state for every `K : ℕ`). Under the sharp non-overtaking condition
  `NoLateMaxInsert` (requiring that no item still present in `MaxPQ` was inserted into `MaxPQ` after
  an `ExtractMin` already attempted `MaxPQ.Delete` on it), `MaxPQ` satisfies the tight bound
  `|MaxPQ| ≤ n + 1` (`Papers.arxiv_2508_13399.genericDEPQ_maxPQ_size_bound_of_no_overtake`), and
  joint non-vacuity of `NoLateMaxInsert` alongside Theorem 1 and the amortized bounds is witnessed
  by `Papers.arxiv_2508_13399.genericDEPQ_nonvacuous_witness`.

# Concurrent Robin Hood Hashing (`arXiv:1809.04339`)

Lean 4 formalization of the algorithms, safety (Robin Hood invariant and linearizability), progress guarantees, and concurrency counterexamples in *Concurrent Robin Hood Hashing* (OPODIS 2018).

## Source & Attribution

- **Title**: *Concurrent Robin Hood Hashing*
- **Author(s)**: Robert Kelly, Barak A. Pearlmutter, Phil Maguire
- **Copyright**: Copyright (c) 2018 Robert Kelly, Barak A. Pearlmutter, and Phil Maguire
- **Source**: https://arxiv.org/abs/1809.04339v2 (`arXiv:1809.04339v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Carriers

All concurrent specifications and progress definitions are formalized directly on canonical upstream types from `CslibFrontier.Computability.Distributed.ConcurrentObjects`:

- `Cslib.Distributed.ConcurrentObjects.Event`, `History`, `OpCall`, `OpId`, `SeqSpec`, `SeqSpec.ofMachine`, `IsLinearizable`, `IsSequentiallyConsistent` (Herlihy–Wing linearizability and sequential consistency).
- `Cslib.Distributed.ConcurrentObjects.ProgressSystem`, `StepLabel`, `ProgressSystem.IsObstructionFree`, `ProgressSystem.IsLockFree`, `ProgressSystem.IsWaitFree`.

The sequential set specification `Papers.arxiv_1809_04339.setSeqSpec` instantiates `SeqSpec.ofMachine` over `Finset K`, and the fine-grained concurrent `K-CAS` Robin Hood implementation `Papers.arxiv_1809_04339.robinHoodSystem` instantiates `ProgressSystem P` for arbitrary universe-polymorphic process, key, and timestamp-shard types `P K S : Type u`, arbitrary table capacity `n : ℕ`, arbitrary hash function `hash : K → Fin n`, and arbitrary timestamp sharding map `shard : Fin n → S`.

## Module Structure

| Module | Contents |
|---|---|
| `Papers/arxiv_1809_04339.lean` | Root re-export module for `Papers.arxiv_1809_04339`. |
| `Papers/arxiv_1809_04339/Sequential.lean` | Set specification (`setSeqSpec`), cyclic distance-from-expected-bucket (`dfb`), Robin Hood invariant (`RHInv`), early search culling, and verified sequential `seqContains`, `seqAdd`, and `seqRemove` (Section 2.2, Figs. 1–4). |
| `Papers/arxiv_1809_04339/Defs.lean` | Atomic `K-CAS` descriptors (`KCasDesc`), deduplicated first-read sharded timestamps (`recordShardTs`, `buildTsOps`), fine-grained phases (`RobinHoodPhase`), and `robinHoodSystem` (Sections 3.2–3.3, Figs. 6–9). |
| `Papers/arxiv_1809_04339/TraceEngine.lean` | Generic trace-order linearization engine (`LinCall`, `orderedCalls`, `EvalSet`) and the Timestamp Stability Lemma (`table_eq_of_ts_eq`). |
| `Papers/arxiv_1809_04339/TraceInvariant.lean` | Inductive execution invariant (`TraceInv`, `PhaseValid`, `ProcMatch`) and step-preservation lemmas for invocations, local steps, linearizing steps, and response steps. |
| `Papers/arxiv_1809_04339/Linearizability.lean` | Preservation of `RHInv`, full linearizability (`robinHood_isLinearizable`), sequential consistency (`robinHood_isSequentiallyConsistent`), and a concrete multi-thread reachability example (`robinHood_nonvacuity_witness`; Section 3.4). |
| `Papers/arxiv_1809_04339/Progress.lean` | Per-operation solo termination (`Contains`, `Remove`, `Add`), obstruction-freedom (`robinHood_isObstructionFree`), and lock-freedom (`robinHood_isLockFree`; Section 3.5). |
| `Papers/arxiv_1809_04339/ProgressLimits.lean` | Full-table solo divergence of `Add` (`robinHood_add_full_diverges`, Section 4.3), coarse-shard starvation (`robinHood_not_isWaitFree`, Section 3.5), and blocking `K-CAS` parameterization (`blockingKCasRobinHood_not_isObstructionFree`, Section 3.5). |
| `Papers/arxiv_1809_04339/Counterexamples.lean` | Figure 5 concurrency race (`naiveRobinHood_not_linearizable`, Section 3.2) and the literal Figure 8 `Add` counterexample (`literalAdd_breaks_rhInv`, `literalAdd_not_linearizable`, `literalAdd_repaired_sound`, Section 3.3). |

## Main Results

All declarations live in `namespace Papers.arxiv_1809_04339`.

| Paper Section / Figure (`main.tex`) | Mathematical Claim | Lean Declaration |
|---|---|---|
| §2.2, Figs. 1–4 (`main.tex:307-342`) | Early Robin Hood search culling soundness | `RHInv.not_mem_of_cull` |
| §2.2, Fig. 3 (`main.tex:326-333`) | Sequential `Contains` exact specification under `RHInv` | `seqContains_eq_true_iff` |
| §2.2, Fig. 1 (`main.tex:317-325`) | Sequential `Add` preserves `RHInv` and inserts `key` | `seqAdd_spec`, `seqAdd_rhInv`, `seqAdd_tableKeys` |
| §2.2, Fig. 4 (`main.tex:335-342`) | Sequential backward-shift `Remove` preserves `RHInv` and erases `key` | `backwardShift_spec`, `seqRemove_spec`, `seqRemove_rhInv`, `seqRemove_tableKeys` |
| §3.2, Fig. 5 (`main.tex:356-363`) | Timestamp-free concurrent `Contains` + `Remove` backward-shift race violates linearizability | `naiveRobinHood_not_linearizable` |
| §3.2–3.3, Figs. 6–9 (`main.tex:365-496`) | Timestamp stability: unchanged shard timestamp implies unchanged bucket | `table_eq_of_ts_eq` |
| §3.4 (`main.tex:497-499`) | Every reachable configuration preserves `RHInv` | `robinHood_rhInv_of_reachable` |
| §3.4 (`main.tex:497-499`) | Linearizability of concurrent `K-CAS` Robin Hood hashing w.r.t. `setSeqSpec` | `robinHood_isLinearizable` |
| §3.4 (`main.tex:497-499`) | Sequential consistency of concurrent `K-CAS` Robin Hood hashing | `robinHood_isSequentiallyConsistent` |
| §3.4 | Non-degenerate 3-thread, 4-bucket, 2-shard reachability witness | `robinHood_nonvacuity_witness` |
| §3.5 (`main.tex:502`) | Unconditional solo termination of `Contains` and `Remove` (under `RHInv`); conditional solo termination of `Add` | `robinHood_contains_solo_terminates`, `robinHood_remove_solo_terminates`, `robinHood_add_solo_terminates` |
| §3.5 (`main.tex:502`) | Obstruction-freedom for arbitrary process types `P` when `Fintype.card K < n` | `robinHood_isObstructionFree` |
| §3.5 (`main.tex:502`) | Lock-freedom for finite process sets `[Finite P]` when `Fintype.card K < n` | `robinHood_isLockFree` |
| §3.5 (`main.tex:502`) | Starvation under coarse sharded timestamps (`IsObstructionFree ∧ IsLockFree ∧ ¬ IsWaitFree`) | `robinHood_not_isWaitFree` |
| §3.5 (`main.tex:502`) | Blocking `K-CAS` makes the hash table blocking (`¬ IsObstructionFree`) | `blockingKCasRobinHood_not_isObstructionFree` |
| §4.3 (`main.tex:577`) | Fixed-capacity full table causes solo divergence of `Add` on absent key | `robinHood_add_full_diverges` |

## Formalization Notes

1. **Timestamp validation of unswapped visited buckets in Figure 8 (`fig:Add`, `main.tex:414-446`, `arXiv:1809.04339v2`)**:
   In the pseudocode printed in Figure 8 (`main.tex:414-446`), `Add` calls `read_timestamp(i)` on each probed bucket, but only adds bucket `i` and a timestamp increment to its `K-CAS` descriptor when a Robin Hood swap occurs (`distance < active_dist`, lines 433–436). Non-swapped visited buckets (`cur_key ≠ Nil`, `cur_key ≠ key`, `distance ≥ active_dist`) are neither added to the descriptor nor timestamp-validated, and the terminal `Nil → active_key` write (lines 425–427) does not increment a shard timestamp. Under the paper's standing assumptions (atomic `K-CAS` and even unsharded 1-to-1 timestamps on `n = 2` buckets with `hash 0 = hash 1 = 0`), a concurrent `Remove 0` can vacate bucket `0` after `Add 1` has passed it without swapping; `Add 1` then commits bucket `1` from `Nil` to `1`, leaving `[none, some 1]` and violating both the Robin Hood invariant (`Papers.arxiv_1809_04339.literalAdd_breaks_rhInv`) and linearizability once a subsequent `Contains 1` reads `none` at bucket `0` and returns `false` (`Papers.arxiv_1809_04339.literalAdd_not_linearizable`).

   **Repair**: In `Papers.arxiv_1809_04339.robinHoodSystem` (`Defs.lean`), `Add` records the first-read timestamp of every visited shard (`recordShardTs`), includes every visited shard in `KCasDesc.tsOps` (validating that unchanged visited buckets were not modified concurrently), and increments the timestamps of all modified shards including the terminal `Nil` slot. On the identical `n = 2` setup and for all `n > 0`, this repaired algorithm unconditionally preserves `RHInv` and satisfies `IsLinearizable` (`Papers.arxiv_1809_04339.literalAdd_repaired_sound`, `Papers.arxiv_1809_04339.robinHood_isLinearizable`).

2. **Explicit formalization of `shuffle_items` (`fig:Remove`, `main.tex:376, 470, 495`)**:
   The paper omits the body of `shuffle_items` and timestamp deduplication for brevity (`main.tex:376, 495`). In `Defs.lean`, `removeShuffleReadTs` and `removeShuffleLoad` explicitly formalize the backward-shift loop, deduplicating first-read shard timestamps (`recordShardTs`), read-validating the stopping bucket (`none` or `dfb = 0`), and incrementing every modified shard's timestamp in `removeKCas`.

3. **Linearization points for all exit paths (`main.tex:498`)**:
   Section 3.4 states the linearization points for `Add` (at successful `K-CAS`), `Remove` returning `true` (at successful `K-CAS`), and `Contains` / `Remove` returning `false` (at the last `read_timestamp` of the probe loop). The formal proof in `Linearizability.lean` handles all six exit paths uniformly, linearizing `Contains → true` and `Add → false` at the `K_CAS_load` step that observes `cur_key = key`.

4. **Progress classification and fixed capacity (`main.tex:502, 577`)**:
   Section 3.5 classifies `Contains`, `Add`, and `Remove` as obstruction-free under lock-free `K-CAS` while noting that coarse timestamps permit individual threads to starve, and Section 4.3 notes that resizing is left for future work. We formalize both the paper's exact obstruction-freedom claim (`robinHood_isObstructionFree`, holding for arbitrary process types `P` when `Fintype.card K < n`) and the stronger lock-freedom theorem for finite thread sets (`robinHood_isLockFree`), together with concrete witnesses for coarse-shard starvation (`robinHood_not_isWaitFree`), blocking `K-CAS` (`blockingKCasRobinHood_not_isObstructionFree`), and fixed-capacity full-table divergence of `Add` (`robinHood_add_full_diverges`).

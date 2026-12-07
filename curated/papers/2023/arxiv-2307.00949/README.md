# Greedy Minimum-Energy Scheduling (`arXiv:2307.00949`)

Lean 4 (`v4.36.0`) formalization of Gunther Bidlingmaier, *Greedy Minimum-Energy Scheduling* (`arXiv:2307.00949`), proving the feasibility, `(2 * OPT + P)` approximation guarantee, and `O(n f log d)` running-time analysis of the Parallel Left-to-Right (`PLTR`) algorithm for multi-processor minimum-energy scheduling, unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Greedy Minimum-Energy Scheduling*
- **Author(s)**: Gunther Bidlingmaier
- **Copyright**: Copyright © 2023 Gunther Bidlingmaier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.00949 (`arXiv:2307.00949`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Used

- **`Mathlib`**: finite sets, big operators, real arithmetic, order embeddings, and integer logarithms (`Mathlib.Data.Nat.Log`).
- **`Cslib` & `CslibFrontier`**: canonical directed max-flow network carrier `Cslib.Algorithms.Lean.MaxFlow.Network`, `Network.Flow`, `Network.Flow.IsMaxFlow`, `Network.IsCut`, `Network.cutCapacity`, and max-flow/min-cut duality `Network.exists_maxFlow_eq_minCut` via `CslibFrontier.Algorithms.Lean.MaxFlow.Basic`, reused directly in both `FlowFeasibility.lean` and `CompressedFlow.lean`.

## Module Structure

All declarations live under `namespace Papers.arxiv_2307_00949`:

| Module | Summary |
| :--- | :--- |
| `Defs.lean` | Scheduling instances, schedules, processor power/cost model, stair property, busy/idle intervals, volume notions (`vol`, `fv`, `uv`, `pv`), density, deficiency, excess, and engagements. |
| `StairAndCost.lean` | Cost decomposition/monotonicity, `stairSort`, `Schedule.toStairSchedule`, `Instance.optCost`, and `lemma_stair_property_opt`. |
| `FlowFeasibility.lean` | Feasibility flow network (`schedFlowNetwork`) on `Cslib.Algorithms.Lean.MaxFlow.Network`, proving `lemma_flow_feasibility`, `lemma_cut`, and `lemma_feasibility`. |
| `Algorithm.lean` | `PLTR` algorithm (`ProcBounds`, `keepIdle`, `keepBusy`, `pltrProcLoop`, `pltrBoundsDown`, `pltrBounds`, `pltrSchedule`) and `theorem_feasibility`. |
| `CriticalSets.lean` | Tight sets (`IsTightSet`), `lemma_critical`, `CriticalSetFamily`, `exists_critical_set_family`, `crit`, and `critInterval`. |
| `Structure.lean` | Valleys (`IsValley`, `IsValleyOf`, `IsChildValley`, `childValleys`), sections (`IsSection`, `leftValley`, `rightValley`), `valleyJobs`, and `lemma_valley`. |
| `RealignmentDefs.lean` | Augmented pattern (`augPattern`, `lemma_augmented`), realignment state (`RealignState`, `closeSlot`, `closeValley`, `finishProc`), and invariants (`Invariant1`, `Invariant2`, `Invariant3`, `RealignInv`). |
| `RealignmentStep.lean` | Preservation of `RealignInv` under `closeValley` and `finishProc`. |
| `Realignment.lean` | Realignment algorithm (`fill`, `realignDown`, `realign`, `realPattern`), reachable-step predicate `IsRealignStep`, `lemma_invariant`, `lemma_s_real`, `lemma_phi_prop`, and `lemma_engagements`. |
| `Counterexamples.lean` | Concrete standard-Lean-axiom witnesses for the two minor boundary omissions noted below (`counterexample_invariant_crit_one` and `counterexample_literal_alg_real_phi_prop`). |
| `Approximation.lean` | `lemma_constellation`, `lemma_intersection`, `theorem_approximation`, and unconditional non-vacuity witness `nonvacuity_witness`. |
| `CompressedFlow.lean` | Homogeneous interval compression (`boundChangePoints`, `splitPoints`, `intervalCount`), `CompressedVertex`, `compressedFlowNetwork` on `Cslib.Algorithms.Lean.MaxFlow.Network`, and McNaughton wrap-around extraction (`compressedFlowNetwork_feasible_iff`). |
| `RunningTime.lean` | Plateaus (`IsPlateau`), `busyIntervals_card_le_jobs` (`≤ n` busy intervals), `pltrTotalCalls_le` (`≤ 3 * n` calls), `card_compressedVertex_query_le` (`≤ 5 * n + 6` nodes), binary search (`binSearchMax`, `binSearchQueries`), and `theorem_running_time`. |

## Paper-to-Lean Correspondence

Every compiled definition, algorithm, lemma, and theorem in `main.tex` (`arXiv:2307.00949`) is formalized:

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2307_00949` |
| :--- | :--- |
| Definition (`def:stair_property`, L216–219) | `HasStairProperty` (`Defs.lean`) |
| Lemma (`lemma:stair_property_opt`, L221–223) | `lemma_stair_property_opt` (`StairAndCost.lean`) |
| Algorithm (`alg:pltr`, L235–261) | `keepIdle`, `keepBusy`, `pltrProcLoop`, `pltrBoundsDown`, `pltrBounds`, `pltrSchedule` (`Algorithm.lean`) |
| Lemma (`lemma:flow_feasibility`, L284–286) | `schedFlowNetwork`, `lemma_flow_feasibility` (`FlowFeasibility.lean`) |
| Theorem (`theorem:feasibility`, L289–291) | `theorem_feasibility` (`Algorithm.lean`) |
| Definition (volume types, L299–312) | `Schedule.volJob`, `Schedule.volJobs`, `Schedule.vol`, `Instance.fvJob`, `Instance.fvJobs`, `Instance.fv`, `Schedule.uvJob`, `Schedule.uvJobs`, `Schedule.uv`, `Instance.pvJob`, `Instance.pv` (`Defs.lean`) |
| Definition (density, deficiency, excess, L320–333) | `Instance.density`, `Instance.peakDensity`, `Instance.deficiency`, `Instance.excess` (`Defs.lean`) |
| Lemma (`lemma:cut`, L344–347) | `lemma_cut` (`FlowFeasibility.lean`) |
| Lemma (`lemma:feasibility`, L349–351) | `lemma_feasibility` (`FlowFeasibility.lean`) |
| Definition (engagement, L353–356) | `IsEngagement` (`Defs.lean`) |
| Lemma (`lemma:critical`, L357–366) | `IsTightSet`, `lemma_critical` (`CriticalSets.lean`) |
| Lemma (critical set existence, L387–402) | `CriticalSetFamily`, `exists_critical_set_family` (`CriticalSets.lean`) |
| Definition (criticality, L416–423) | `CriticalSetFamily.crit`, `CriticalSetFamily.critInterval` (`CriticalSets.lean`) |
| Definition (valleys, L425–437) | `CriticalSetFamily.IsValley`, `CriticalSetFamily.IsValleyOf`, `CriticalSetFamily.IsChildValley`, `CriticalSetFamily.childValleys` (`Structure.lean`) |
| Definition (sections, L438–442) | `CriticalSetFamily.IsSection`, `CriticalSetFamily.leftValley`, `CriticalSetFamily.rightValley` (`Structure.lean`) |
| Lemma (`lemma:valley`, L445–448) | `valleyJobs`, `lemma_valley` (`Structure.lean`) |
| Lemma (`lemma:augmented`, L496–498) | `augPattern`, `lemma_augmented` (`RealignmentDefs.lean`) |
| Algorithm (`alg:real`, L519–559) | `fill`, `realignDown`, `realign`, `realPattern` (`Realignment.lean`); literal variant `literalFill`, `literalRealign` (`Counterexamples.lean`) |
| Lemma (`lemma:invariant`, L562–582) | `Invariant1`, `Invariant2`, `Invariant3`, `RealignInv`, `realignInv_init`, `closeValley_preserves_inv`, `finishProc_preserves_inv`, `IsRealignStep`, `isRealignStep_init`, `isRealignStep_realign`, `lemma_invariant` (`RealignmentDefs.lean`, `RealignmentStep.lean`, `Realignment.lean`) |
| Lemma (`lemma:s_real`, L584–586) | `lemma_s_real` (`Realignment.lean`) |
| Lemma (`lemma:phi_prop`, L588–590) | `lemma_phi_prop` (`Realignment.lean`) |
| Lemma (`lemma:engagements`, L608–610) | `lemma_engagements` (`Realignment.lean`) |
| Lemma (`lemma:constellation`, L634–638) | `lemma_constellation` (`Approximation.lean`) |
| Lemma (`lemma:intersection`, L666–668) | `lemma_intersection` (`Approximation.lean`) |
| Theorem (`theorem:approximation`, L688–690) | `theorem_approximation` (`Approximation.lean`) |
| Theorem (`theorem:running_time`, L715–717) | `compressedFlowNetwork_feasible_iff` (`CompressedFlow.lean`), `busyIntervals_card_le_jobs`, `pltrTotalCalls_le`, `card_compressedVertex_query_le`, `binSearchMax_eq_keepIdleEnd`, `binSearchMax_eq_keepBusyEnd`, `theorem_running_time` (`RunningTime.lean`) |

## Formalization Notes

During formalization of `arXiv:2307.00949` (`main.tex`), two minor boundary omissions were identified in the intermediate realignment section (`Section 5`). Both are repairable without changing any headline theorem (`theorem:feasibility`, `theorem:approximation`, or `theorem:running_time`); each is accompanied by a compiling witness under standard Lean axioms in `Counterexamples.lean` and its repaired version is used to prove all downstream results:

1. **Precondition `crit(V) ≥ 2` in `lemma:invariant` (`main.tex:573`, `arXiv:2307.00949`)**:
   - The statement of Invariants 2 and 3 in `lemma:invariant` (`main.tex:562–582`) quantifies over an arbitrary valley `V` without explicitly stating `crit(V) ≥ 2`, whereas the proof in the appendix explicitly invokes `crit(V) ≥ 2` (using `crit(V) - 1 ≥ 1` at `main.tex:859, 868`).
   - When `crit(V) = 1`, Invariant 2 fails already at the initial state `S_aug` on a 1-processor, 2-slot instance with a single unit job over `[0, 1]`. This is formally witnessed under standard Lean axioms by `Papers.arxiv_2307_00949.counterexample_invariant_crit_one` on `Papers.arxiv_2307_00949.critOneInstance` (with feasibility proved by `critOneInstance_feasible`).
   - **Repair**: `Invariant1`, `Invariant2`, `Invariant3`, and `lemma_invariant` include the explicit hypothesis `2 ≤ C.critInterval V`, matching the proof's intended domain and sufficing for all downstream lemmas (`lemma_s_real`, `lemma_phi_prop`, `lemma_engagements`, `lemma_constellation`, `lemma_intersection`, and `theorem_approximation`).

2. **Boundary components of `V \ C_{crit(V)}` in `alg:real` (`main.tex:543` vs. `lemma:phi_prop` at `main.tex:588`, `arXiv:2307.00949`)**:
   - In `alg:real` (`main.tex:543`), the recursive loop inside `fill(V, k)` iterates over valleys `V'` of `C_{crit(V)}` strictly contained in `V` (`IsValleyOf`, `main.tex:425–437`). Because valleys of a critical set `C_c` are defined as intervals lying strictly between two consecutive maximal intervals of `C_c`, a maximal subinterval of `V \ C_{crit(V)}` that abuts the left or right boundary of `V` is not visited by literal internal-valley recursion. As a result, a busy interval inside such a boundary component with density strictly below `k - 1` can remain unclosed, violating `lemma:phi_prop` (`main.tex:588`).
   - This is formally witnessed under standard Lean axioms by `Papers.arxiv_2307_00949.counterexample_literal_alg_real_phi_prop` on the feasible 3-processor, 7-slot, 7-job instance `Papers.arxiv_2307_00949.literalFillInstance` (`literalFillInstance_feasible`), running the literal internal-valley recursion `literalFill` / `literalRealign`.
   - **Repair**: `Papers.arxiv_2307_00949.fill` and `realign` recurse over all unclosed maximal subintervals of `V \ C_{crit(V)}` (`CriticalSetFamily.childValleys`, `Structure.lean`), which includes both internal valleys of `C_{crit(V)}` and boundary components of `V \ C_{crit(V)}`. With this repair, `lemma_invariant`, `lemma_s_real`, `lemma_phi_prop`, `lemma_engagements`, `lemma_constellation`, `lemma_intersection`, and `theorem_approximation` all hold unconditionally.

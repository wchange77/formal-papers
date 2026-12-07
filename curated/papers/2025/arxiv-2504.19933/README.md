# Automated Decision-Making for Dynamic Task Assignment at Scale (`arXiv:2504.19933v1`)

Lean 4 formalization of the mathematical model, graph observation encoding, actor-critic MDP
formulation, baseline assignment heuristics, and episode reward–cycle-time theory of
**Riccardo Lo Bianco, Willem van Jaarsveld, Jeroen Middelhuis, Luca Begnardi, and Remco Dijkman**,
*Automated decision-making for dynamic task assignment at scale* (`arXiv:2504.19933v1`).

## Formalization Notes

Source version audited: `arXiv:2504.19933v1` (Riccardo Lo Bianco, Willem van Jaarsveld, Jeroen
Middelhuis, Luca Begnardi, and Remco Dijkman, *Automated decision-making for dynamic task
assignment at scale*).

### 1. Theorem 1 (`04_method.tex:168-177`, Eq. (4))

#### Compiled statement

In `04_method.tex:168-177`, Theorem 1 considers a DTAP with finite
horizon $\tau_{\text{max}} > 0$ and lets $t_{\text{max}}$ denote the sequence number of the last
decision taken before $\tau_{\text{max}}$. With decision-step reward $r_t$ from Definition 4.3
(`04_method.tex:157-166`, Eq. (3)) and discount factor $\gamma = 1$, display
equation (4) (`04_method.tex:174`) states
$$R_{t_{\text{max}}} = \sum_{t=0}^{t_{\text{max}}} r_t = - C_{\text{max}} W,$$
where $C_{\text{max}} = |C^{a}_{\tau_{\text{max}}}| + |C^{b}_{\tau_{\text{max}}}| +
|C^{c}_{\tau_{\text{max}}}|$ is the total number of cases that entered the system and $W$ is the
average cycle time of cases (with active and busy queues truncated at episode end $\tau_{\text{max}}$
as specified in `04_method.tex:141, 220-223`).

#### Boundary analysis & formalization notes

1. **Post-$t_{\text{max}}$ horizon interval $[\theta_{t_{\text{max}}}, \tau_{\text{max}}]$**:
   By Definition 4.3 (`04_method.tex:158-165`), each reward $r_t$ integrates the negated case count
   $-(|C^a_\tau| + |C^b_\tau|)$ over transitions up to the timestamp $\theta_t$ of decision step
   $t$ (from $0$ to $\theta_0$ for $t = 0$, and from $\theta_{t-1}$ to $\theta_t$ for $t \ge 1$).
   Consequently, $\sum_{t=0}^{t_{\text{max}}} r_t$ integrates $-(|C^a_\tau| + |C^b_\tau|)$ over
   $[0, \theta_{t_{\text{max}}}]$. Whenever the final decision $t_{\text{max}}$ occurs strictly
   before $\tau_{\text{max}}$ ($\theta_{t_{\text{max}}} < \tau_{\text{max}}$) and at least one
   busy or active case remains in the system during $(\theta_{t_{\text{max}}}, \tau_{\text{max}}]$
   (including the case just assigned at decision $t_{\text{max}}$), the sojourn time accumulated on
   $[\theta_{t_{\text{max}}}, \tau_{\text{max}}]$ enters $-C_{\text{max}} W$ without triggering a
   subsequent assignment decision $t > t_{\text{max}}$.

   - **Counterexample under all standing assumptions**: In
     `Papers/arxiv_2504_19933/Episodes.lean`, `Papers.arxiv_2504_19933.counterexampleEpisode`
     constructs a valid trace on `loanProcessDTAP` ($\tau_{\text{max}} = 10$, initially empty
     queues, active resource pool matching the calendar, immediate decisions whenever an assignment
     is feasible, two feasible alternatives at each decision, and completion durations equal to the
     mean $\mu_{(l,1)} = 3$): a single case ($C_{\text{max}} = 1$) arrives at $\tau = 1$, undergoes
     decisions $t = 0$ at $\tau = 1$ ($r_0 = 0$) and $t_{\text{max}} = 1$ at $\tau = 4 < 10$
     ($r_1 = -3$), and completes at $\tau = 7$, giving $W = 6$. Theorem
     `Papers.arxiv_2504_19933.counterexampleEpisode_episodeDecisionReturn_one_ne` verifies
     $$R_{t_{\text{max}}} = -3 \neq -6 = - C_{\text{max}} W.$$

   - **Adjusted formulation and exact criterion**: Defining
     `DTAPTrace.terminalHorizonReward` as the same formula from Definition 4.3 (Eq. (3)) evaluated on
     the trailing post-$t_{\text{max}}$ transition segment $[\theta_{t_{\text{max}}}, \tau]$,
     `DTAPTrace.episodeDecisionReturn_one_add_terminalHorizonReward` proves unconditionally for
     every valid DTAP trace that
     $$R_{t_{\text{max}}} + r_{\text{term}} = - C_{\text{max}} W,$$
     `DTAPTrace.episodeDecisionReturn_one_eq_neg_mul_avgCycleTime_iff` proves that the unadjusted
     equality $R_{t_{\text{max}}} = - C_{\text{max}} W$ holds if and only if
     $r_{\text{term}} = 0$ (in particular when $\theta_{t_{\text{max}}} = \tau_{\text{max}}$,
     `DTAPTrace.episodeDecisionReturn_one_eq_of_lastDecision_at_horizon`), and
     `DTAPTrace.fullEpisodeReturn_le_iff_avgCycleTime_ge` proves that maximizing the full
     undiscounted return $R_{t_{\text{max}}} + r_{\text{term}}$ is equivalent to minimizing $W$
     across traces with equal $C_{\text{max}} > 0$.

2. **Prose wording on `04_method.tex:171`**:
   The prose sentence preceding Eq. (4) (`04_method.tex:174`) writes *"equal to the (negative) product
   between the total number of cases that entered the system, $C_{\text{max}} = \dots$, and the
   total simulation time and the average cycle time of cases $W$"*, whereas display equation (4)
   (`04_method.tex:174`) and the proof derivation (`04_method.tex:220-235`)
   involve the two-factor product $-C_{\text{max}} W$ (matching the case-hour units of $r_t$). The
   formalization follows display equation (4) and `04_method.tex:220-235`.

### 2. Stochastic Transition Laws and Calendar Consistency (`03_problem_description.tex:38-108`)

In `03_problem_description.tex:38-108`, case arrivals follow an exponential interarrival law
$\text{Exp}(\lambda)$, completion durations follow the folded Gaussian $|X|$ with
$X \sim \mathcal{N}(\mu_{(l,m)}, \sigma_{(l,m)}^2)$, and active resources are adjusted hourly via
calendar $P$ and sampling weights $V$.

- `Problem.lean` formalizes the exponential interarrival probability measure
  `DTAPInstance.interarrivalMeasure` ($\text{Exp}(\lambda)$, with
  `interarrivalMeasure_Ioi_zero` showing $(0, \infty)$ has probability $1$), the folded-Gaussian
  completion-time measure `DTAPInstance.completionMeasure`, the hourly calendar lookup
  `DTAPInstance.calendarSlot` / `DTAPInstance.calendarTarget` / `DTAPInstance.IsHourlyTime`, and
  the conditional resource sampling distribution `DTAPInstance.condResourceWorkPMF`.
- `Transitions.lean` provides both the deterministic support-level relation `DTAPTransition`
  (extended to episode traces by `DTAPPath` in `Trace.lean`, together with `advanceToHorizon` to
  model advancing simulation time to the finite horizon $\tau_{\text{max}}$) and the refinement
  `IsStochasticTransition` enforcing strictly positive interarrival and completion increments,
  `(c.activity, m) ∈ P.resourcePairs`, `DTAPInstance.IsHourlyTime`,
  `DTAPState.IsCalendarConsistentSchedule`, and `DTAPState.IsScheduleConsistentRetain` (together
  with soundness `IsStochasticTransition.toDTAPTransition`, witness
  `exists_loanProcessDTAP_stochasticTransitions`, and trace lifting
  `DTAPTrace.exists_of_stochasticTransition`).

### 3. Infinite-Horizon MDP Bellman Equations for `0 ≤ γ ≤ 1` (`04_method.tex:29, 109-120`)

In `04_method.tex:29`, the discount factor satisfies $\gamma \in [0, 1]$, and Section 4.3 writes
the infinite-horizon Bellman equations (1)–(2) for $Q^\pi(o, a)$ and $V^\pi(o)$.

- For finite observation and action spaces with $\gamma < 1$, `Agent.lean` connects `valueFunction`
  and `actionValueFunction` directly to `ProbabilityTheory.randPolicyValue`,
  `ProbabilityTheory.bellmanActionVal`, and `ProbabilityTheory.policyValue`.
- For general countable spaces and arbitrary $0 \le \gamma \le 1$, `Agent.lean` proves
  `ObservationMDP.actionValueFunction_eq_reward_add_discount_tsum` and
  `ObservationMDP.valueFunction_eq_tsum_actionValueFunction` under the Fubini–Tonelli convergence
  hypothesis `ObservationMDP.HasSummableReturn` (which holds unconditionally on finite spaces with
  $\gamma < 1$ via `ObservationMDP.hasSummableReturn_of_finite`, and at $\gamma = 1$ for
  absorbing episodic MDPs as witnessed by `exists_gamma_one_bellman_witness`). Theorem
  `counterexample_unbounded_gamma_one_bellman_ne` shows that without a convergence or episodic
  absorption condition at $\gamma = 1$ (e.g. a single-state loop with constant reward $R = -1$),
  the return series diverges and violates the unguarded Bellman identity ($0 \neq -1$).

### 4. Additional Boundary Guards and Figure Notes (`04_method.tex:67, 91, 164`)

- **Activity-ratio simplex guard (`04_method.tex:91`)**: Definition 4.2 writes
  $\sum_{q \in Q_t} f(q) = 1$, which requires $C^a_\tau \neq 0$ (since $0/0 = 0$ in totalized real
  division). `Observation.lean` guards this explicitly via `s.activeCases ≠ 0`
  (`sum_activityFeature_eq_one`) and `s.HasFeasibleAssignment P` (`isProbDist_activityFeature`).
- **Definition 4.3 upper summation bound (`04_method.tex:164`)**: Eq. (3) writes the upper index as
  $|T_t \setminus \{\tau_n\}|$ over $n + 1$ timestamps $\tau_0, \dots, \tau_n$; `RewardSegment.lean`
  indexes `Fin numIntervals` ($0 \le i < n = |T_t \setminus \{\tau_n\}|$) so $\tau_{i+1}$ stays
  in bounds (`TransitionSegment.card_erase_endTime_timeMultiset`).
- **Per-activity vs. global FIFO (`04_method.tex:68`, `06_results.tex:3`)**: `Policy.lean`
  distinguishes the per-activity FIFO tie-breaking rule `IsFIFOCaseSelection` (`04_method.tex:68`)
  from the global cross-activity Section 6.1 **FIFO** assignment heuristic
  `IsFIFOBaselineAssignment` (`06_results.tex:3`), with `fig4InitialState_fifo_vs_spt_witness`
  separating global FIFO, per-activity FIFO, and SPT on `fig4InitialState`.
- **Figure 5 label for `(β, c)`**: In Figure 5 (`04_method.tex`), node `(β, c)` is drawn with
  feature `1`, whereas `04_method.tex:67` and Figure 4 specify mean completion
  time `2` (used in `fig4DTAP` in `Policy.lean`).

## Source & Attribution

- **Title**: *Automated decision-making for dynamic task assignment at scale*
- **Author(s)**: Riccardo Lo Bianco, Willem van Jaarsveld, Jeroen Middelhuis, Luca Begnardi, Remco Dijkman
- **Copyright**: Copyright © 2025 Riccardo Lo Bianco, Willem van Jaarsveld, Jeroen Middelhuis, Luca Begnardi, Remco Dijkman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.19933 (`arXiv:2504.19933v1`); arXiv cs.AI (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- **Namespace**: Every declaration across all ten modules under `Papers/arxiv_2504_19933/`
  resides inside `namespace Papers.arxiv_2504_19933`.
- **Mathematical scope**: Covers all six numbered definitions (Definitions 3.1, 3.2, 3.3, 4.1, 4.2,
  and 4.3 / Eq. (3)), the exponential interarrival and folded-Gaussian completion measures, hourly
  calendar consistency (`P`, `V`), the MDP state- and action-value equations (Equations (1)–(2))
  including countable spaces with `0 ≤ γ ≤ 1`, the masked actor policy and critic readout
  architectures, the Section 6.1 baseline heuristics (`Random`, global `FIFO`, `SPT`) alongside
  per-activity FIFO tie-breaking, the worked graph-observation diagrams (Figures 4, 5, and 7), and
  Theorem 1 (Eq. (4)) together with its post-`t_max` horizon-boundary analysis (documented in
  `## Formalization Notes`).
- **Empirical boundary**: Sections 5–6 report process-mining parameter extraction on five event-log
  datasets (`BPI2012`, `BPI2017`, `MICRO`, `CONS`, `PROD`) and empirical neural-network training /
  simulation tables (`Tables 2–5`); those empirical benchmarks make no mathematical theorem claims
  beyond the formalized problem, observation, policy, heuristic, and reward structures.

## Module Map

| Module | Paper Sections | Key Formalized Objects & Theorems |
|:--- |:--- |:--- |
| `Papers/arxiv_2504_19933/Problem.lean` | Sections 3.1–3.2 (`03_problem_description.tex`) | `DTAPInstance` (Definition 3.1), exponential `interarrivalMeasure` (`interarrivalMeasure_Ioi_zero`), folded-Gaussian `completionMeasure` (`completionMeasure_Ioi_zero`), `calendarSlot` / `calendarTarget` / `IsHourlyTime`, `resourceWorkPMF` / `condResourceWorkPMF`, `DTAPCase`, `DTAPAssignment`, `DTAPState` (Definition 3.2), `WellFormed`, feasibility predicates, `loanProcessDTAP` |
| `Papers/arxiv_2504_19933/Transitions.lean` | Section 3.3 (`03_problem_description.tex`) | Six state transition operators (`caseArrival` through `completeCase`), inductive `DTAPTransition` (Definition 3.3), `IsCalendarConsistentSchedule`, `IsScheduleConsistentRetain`, stochastic-law refinement `IsStochasticTransition` (`toDTAPTransition`, `exists_loanProcessDTAP_stochasticTransitions`), `systemCaseCount` step laws, `DTAPState.WellFormed` preservation |
| `Papers/arxiv_2504_19933/Observation.lean` | Section 4.2 (`04_method.tex:53-100`) | `bipartiteObsGraph` and `isBipartite_bipartiteObsGraph` (Figure 4), typed node bijections (`ResourceNode`, `ActivityNode`, `AssignmentNode`), node features and simplex theorem `sum_activityFeature_eq_one`, `observationDigraph`, `DTAPObservation` (Definition 4.2), incoming-arc characterization and unfeasible-node isolation |
| `Papers/arxiv_2504_19933/Agent.lean` | Sections 4.1, 4.3 (`04_method.tex:16-52, 107-120`) | `ObservationMDP` (Definition 4.1), `forceFirstAction`, trajectory expectations `valueFunction` (`V^π`, Eq. (2)) and `actionValueFunction` (`Q^π`, Eq. (1)), countable `0 ≤ γ ≤ 1` Bellman equations (`actionValueFunction_eq_reward_add_discount_tsum`, `valueFunction_eq_tsum_actionValueFunction`), `counterexample_unbounded_gamma_one_bellman_ne`, and finite-space `γ < 1` fixed-point identifications |
| `Papers/arxiv_2504_19933/Policy.lean` | Sections 4.2, 4.3, 6.1 (`04_method.tex:67-79, 104-134`, `06_results.tex:1-4`) | `maskedPolicyProb`, `maskedPolicyPMF`, `randomPolicyPMF`, `maskedStationaryPolicy`, `criticValueReadout`, `IsFIFOCaseSelection` (per-activity), `IsFIFOBaselineAssignment` (global Section 6.1 baseline), `IsSPTAssignment`, `fig4InitialState_fifo_vs_spt_witness`, worked example `fig4DTAP` (Figures 4–5), concrete `fig4ObservationMDP` |
| `Papers/arxiv_2504_19933/RewardSegment.lean` | Section 4.4 (`04_method.tex:141-166`) | `TransitionSegment`, `TransitionSegment.decisionReward` (Definition 4.3 / Eq. (3)), `stepCaseCount` and `intervalIntegral` area equivalence `decisionReward_eq_neg_intervalIntegral_stepCaseCount` (Figure 7) |
| `Papers/arxiv_2504_19933/Trace.lean` | Section 4.4 (`04_method.tex:135-177, 207-237`) | `CompletedCase`, `DTAPPath`, `DTAPTrace` (`exists_of_transition`, `advanceToHorizon`), cycle-time and return accumulators, public step constructors, and path-inductive area identities |
| `Papers/arxiv_2504_19933/TraceAPI.lean` | Section 4.4 | O(1) `@[simp, grind =]` cross-module evaluation API for all eight `DTAPTrace` step constructors |
| `Papers/arxiv_2504_19933/Reward.lean` | Section 4.4 (`04_method.tex:168-237`) | Sojourn-area invariance `cumulativeArea_eq_totalCycleTime`, sharp Theorem 1 decomposition `episodeDecisionReturn_one_add_terminalHorizonReward` (Theorem 1 / Eq. (4)), criterion `episodeDecisionReturn_one_eq_neg_mul_avgCycleTime_iff` and `episodeDecisionReturn_one_eq_of_lastDecision_at_horizon`, optimization equivalence `fullEpisodeReturn_le_iff_avgCycleTime_ge` |
| `Papers/arxiv_2504_19933/Episodes.lean` | Section 4.4 (`04_method.tex:168-237`) | Concrete `loanProcessDTAP` execution traces (`counterexampleEpisode`, `atHorizonEpisode`, `truncatedMultiCaseEpisode`) and horizon-boundary theorem `counterexampleEpisode_episodeDecisionReturn_one_ne` |

## Canonical Shared Carriers Reused

- `Multiset` (`Mathlib.Data.Multiset.AddSub`) for active, busy, and completed case queues
  `C^a_τ`, `C^b_τ`, `C^c_τ` and transition timestamp / count multisets `T_t`, `C_t`.
- `PMF` and `ProbabilityTheory.IsProbDist` (`Mathlib.Probability.ProbabilityMassFunction.Constructions`,
  `PaperLib.Probability.ProbabilityMassFunction.Basic`) for activity routing `f_trans`,
  resource-weight sampling `V`, MDP transition kernels, activity-ratio simplex features, and masked
  softmax policies.
- `ProbabilityTheory.gaussianReal` (`Mathlib.Probability.Distributions.Gaussian.Real`) for the
  folded-Gaussian completion-time distribution `|X|` with `X ~ N(μ_{(l,m)}, σ_{(l,m)}²)` (following
  the second sentence of Definition 3.1, where `σ_{(l,m)} > 0` denotes the Gaussian
  standard deviation).
- `SimpleGraph` (`Mathlib.Combinatorics.SimpleGraph.Bipartite`) and `Digraph`
  (`PaperLib.Combinatorics.Digraph.Basic`) for the bipartite and heterogeneous assignment-graph
  observations.
- `ProbabilityTheory.MDP` (`PaperLib.Probability.Decision.MarkovDecisionProcess.Basic`,
  `PaperLib.Probability.Decision.MarkovDecisionProcess.HistoryPolicy`) for infinite-horizon
  trajectory measures, discounted returns, and Bellman fixed points.
- `AffineMap` (`Mathlib.LinearAlgebra.AffineSpace.AffineMap`) for the linear/affine critic readout.
- `intervalIntegral` (`Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic`) for the piecewise
  step-function sojourn area under `|C^a_τ| + |C^b_τ|`.

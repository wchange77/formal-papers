# Formal Verification of Neural Certificates Done Dynamically (`arXiv:2507.11987`)

Lean 4 formalization of the mathematical definitions, theorems, and online verification algorithms in *Formal Verification of Neural Certificates Done Dynamically* by Thomas A. Henzinger, Konstantin Kueffner, and Emily Yu (`arXiv:2507.11987`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Formal Verification of Neural Certificates Done Dynamically*
- **Author(s)**: Thomas A. Henzinger, Konstantin Kueffner, Emily Yu
- **Copyright**: Copyright © 2025 Thomas A. Henzinger, Konstantin Kueffner, Emily Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.11987 (`arXiv:2507.11987`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modules

All formalizable mathematical definitions, lemmas, theorems, algorithms, and remarks in Sections 2–4 of `main.tex` are formalized inside `namespace Papers.arxiv_2507_11987` and re-exported by `Papers/arxiv_2507_11987.lean`:

- [`ControlBarrier.lean`](Papers/arxiv_2507_11987/ControlBarrier.lean): Continuous-time control-affine systems (`ControlAffineSystem`, `closedLoop`, Eq. `eq:system`), closed-loop ODE trajectories via Mathlib's `IsIntegralCurveOn`, class-$\mathcal{K}$ functions (`IsClassK`), Definition 1 (`IsControlBarrierFunction`, `def:barrier`), and unconditional continuous-time forward-invariance (`cbf_forward_invariant_of_linear_bound`).
- [`ReLUNetwork.lean`](Papers/arxiv_2507_11987/ReLUNetwork.lean): ReLU feed-forward networks built on `TauCeti.Neuromanifold.MLPSpec` and `TauCeti.Neuromanifold.reluActivation`, neuron activation patterns and 1-bit Hamming adjacency built on `PaperLib`'s `SimpleGraph.indexedHypercubeGraph`, masked weights and biases (`maskedWeight`, `maskedBias`, `effectiveWeight`, `effectiveBias`), piecewise-affine linearization (`realize_eq_effective_of_mem_closedCube`), convex polyhedral cubes and finite partition (`convex_closedCube`, `pairwise_disjoint_partitionCube`, `iUnion_partitionCube_eq_univ`), continuity (`continuous_reluBarrier`), Definition 2 (`IsReLUControlBarrierFunction`, `def:relu`), local per-cube verification (`IsLocalReLUCBFOnCube`), and right-directional derivative soundness (`reluBarrier_hasDerivWithinAt_of_strict_boundary`).
- [`MonitoringFramework.lean`](Papers/arxiv_2507_11987/MonitoringFramework.lean): Uniform $c/L$-grid covering example (`hypercubeGrid_cover`, `card_hypercubeGrid`, `traceGrid_cover`, `card_traceGrid_le`), continuous traces and $\varepsilon$-discretization (`traceSegment`, `discretizeGrid`, `observedTrace`), abstraction/verifier/monitor soundness (`IsSoundAbstraction`, `IsSoundVerifier`, `IsSoundMonitor`), Lemma 1 (`local_verification_sound`) and sharpness (`local_verification_unsound_without_downwardClosed`), Algorithm 1 (`schematicInitLiteral`, `schematicInitVerified`, `schematicNext`, `schematicRun`, `timedMonitorVerdict`), Theorem 1 (`schematicMonitor_inductive_sound`, `theorem_monitor_timed_sound`, `theorem_monitor_sound`), counterexamples for literal unverified initialization (`literal_alg1_unsound_counterexample`, `literal_alg1_unsound_zero_latency`), timing-bound sharpness (`repaired_alg1_unsound_without_timing_bound`), and Remark 1 (`activeThreads_ncard_le`, `parallel_monitor_timed_sound`).
- [`OnlineVerification.lean`](Papers/arxiv_2507_11987/OnlineVerification.lean): Algorithm 3 (`constructCone`, `constructCone_unsafe_spec`, `constructCone_none_spec`, `constructCone_none_no_unsafe_reachable`), intermediate-value existence and bisection convergence (`exists_barrier_zero_on_segment`, `exists_relu_boundary_cube_on_segment`, `binarySearch_invariant`, `binarySearch_converges_to_zero`), Algorithm 4 (`bfsExpand`, `verifyCubesOnBoundary`, `verifyCubesOnBoundary_verified_sound`, `verifyCubesOnBoundary_failsafe_witness`, `verifyCubesOnBoundary_complete_on_initCone`), Algorithm 2 (`reluMonitorInit`, `reluMonitorNext`, `reluMonitorNext_sticky_false`, `reluMonitorNext_safe_of_no_unsafe`, `reluMonitorNext_failsafe_witness`), and concrete 2D intended-domain non-vacuity witnesses (`witness_2d_control_barrier`, `witness_2d_relu_cbf`, `witness_monitor_sound_joint`).

Section 5 (`main.tex:708-799`) reports empirical satellite-rendezvous timings and plots (Tables 1–2, Figures 3–4) rather than formal mathematical claims, and is outside the scope of theorem proving.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2507_11987` |
| :--- | :--- |
| Eq. `eq:system` (`main.tex:152-155`) | `ControlAffineSystem`, `ControlAffineSystem.closedLoop`, `ControlAffineSystem.IsClosedLoopTrajectory` |
| Definition 1 `def:barrier` (`main.tex:161-170`) | `IsClassK`, `forwardInvariantSet`, `IsControlBarrierFunction`, `cbf_forward_invariant_of_linear_bound` |
| ReLU masked weights & biases (`main.tex:174-214`) | `reluMLPSpec`, `preActivation`, `maskedWeight`, `maskedBias`, `effectiveWeight`, `effectiveBias`, `realize_eq_effective_of_mem_closedCube` |
| Definition 2 `def:relu` (`main.tex:216-227`) | `ReLUCBFBoundaryCondAt`, `IsReLUControlBarrierFunction`, `IsLocalReLUCBFOnCube`, `reluBarrier_hasDerivWithinAt_of_strict_boundary` |
| Example (`main.tex:240-242`) | `hypercubeGrid`, `card_hypercubeGrid`, `hypercubeGrid_cover`, `traceGrid`, `card_traceGrid_le`, `traceGrid_cover` |
| Problem & Eqs. `eq:sound`, `eq:orac`, `eq:veri` (`main.tex:247-280`) | `traceSegment`, `discretizeGrid`, `observedTrace`, `IsSoundAbstraction`, `IsSoundVerifier`, `IsSoundMonitor` |
| Lemma 1 `lemma:local` (`main.tex:293-303`) | `local_verification_sound`, `local_verification_unsound_without_downwardClosed` |
| Theorem 1 (`main.tex:313-330`) | `schematicMonitor_inductive_sound`, `theorem_monitor_timed_sound`, `theorem_monitor_sound`, `literal_alg1_unsound_counterexample`, `literal_alg1_unsound_zero_latency`, `repaired_alg1_unsound_without_timing_bound` |
| Algorithm 1 `alg:monitor-abstract` (`main.tex:340-360`) | `MonitorState`, `schematicInitLiteral`, `schematicInitVerified`, `schematicNext`, `schematicRun`, `timedMonitorVerdict` |
| Remark (`main.tex:362-364`) | `parallelInitVerified`, `timedParallelMonitorVerdict`, `activeThreads`, `activeThreads_ncard_le`, `parallel_monitor_timed_sound` |
| Algorithm 2 `alg:monitor-main` (`main.tex:541-568`) | `ReLUMonitorState`, `reluMonitorInit`, `reluMonitorNext`, `reluMonitorNext_sticky_false`, `reluMonitorNext_safe_of_no_unsafe`, `reluMonitorNext_failsafe_witness` |
| Algorithm 3 `alg:expand` (`main.tex:569-586`) | `ConeResult`, `iterExpand`, `constructCone`, `constructCone_unsafe_spec`, `constructCone_none_spec`, `constructCone_none_no_unsafe_reachable` |
| Algorithm 4 `alg:verify` & `BinarySearch` (`main.tex:588-634`) | `binarySearch`, `binarySearch_invariant`, `binarySearch_converges_to_zero`, `exists_relu_boundary_cube_on_segment`, `VerifyResult`, `bfsExpand`, `verifyCubesOnBoundary`, `verifyCubesOnBoundary_verified_sound`, `verifyCubesOnBoundary_failsafe_witness`, `verifyCubesOnBoundary_complete_on_initCone` |

## Formalization Notes

1. **Initial-interval verification in Algorithm 1 and Theorem 1 (`main.tex:313-330, 334, 345-358`, `arXiv:2507.11987`)**:
   In Algorithm 1 (`alg:monitor-abstract`, `main.tex:345-347`) and the accompanying implementation prose (`main.tex:334`), `Init` sets $v_0 \gets 1$ unconditionally without verifying the initial $[0, \varepsilon + h)$ horizon, whereas the proof of Theorem 1 (`main.tex:323`) explicitly states: *"We assume we have already verified the first $\varepsilon + h$ time interval"*. Without this initial verification, literal Algorithm 1 is not sound even under all standing hypotheses: `Papers.arxiv_2507_11987.literal_alg1_unsound_counterexample` constructs a 1D control-affine system, $C^1$ barrier function, pointwise certificate condition, exact sound abstraction, exact sound verifier, and latency $\tau \equiv \varepsilon / 2 < \varepsilon$ for which literal Algorithm 1 returns `true` while $\varphi$ fails on $[0, t + h)$, and `Papers.arxiv_2507_11987.literal_alg1_unsound_zero_latency` exhibits the same failure even at zero latency ($\tau \equiv 0$) for all $t \ge 0$. Repairing `Init` to `Papers.arxiv_2507_11987.schematicInitVerified` (setting $v_0 \gets \mathbf{V}(\mathbf{A}([], \varepsilon + h))$ as assumed at `main.tex:323`) makes both timed real-time soundness (`theorem_monitor_timed_sound`) and discrete-trace soundness (`theorem_monitor_sound`) hold unconditionally, with `repaired_alg1_unsound_without_timing_bound` confirming that the $\tau < \varepsilon$ execution-time hypothesis is sharp.

2. **Closure properties of abstract certificate conditions (`main.tex:237, 262, 292-303, 313-330`, `arXiv:2507.11987`)**:
   Although `main.tex:237` introduces $\varphi(\mathcal{F}, B, \mathcal{Y}) \in \{0, 1\}$ as a general set-indexed Boolean map, `main.tex:262, 292` characterize it as checking a condition for every state in $\mathcal{Y}$. Without monotonicity under subsets, Lemma 1 (`lemma:local`) fails for arbitrary set-indexed Boolean maps (`Papers.arxiv_2507_11987.local_verification_unsound_without_downwardClosed`). In Lean we state Lemma 1 under the exact minimal assumption `IsDownwardClosed φ` (`local_verification_sound`) and Theorem 1 / Remark 1 under `IsDownwardClosed φ` and `IsUnionClosed φ`, and prove that every pointwise state condition (including `cbfCertificateCondition`) satisfies both properties.

# Accelerating Heterogeneous Agent Collaboration in Dynamic Edge Networks

Lean 4 formalization of the mathematical system model, two-stage decoupled collaboration framework
(PRADA), conditional bandwidth allocation, threshold scheduling theorems, and boundary regime
analysis of `arXiv:2607.18244v1`.

## Formalization Notes

The notes below record statement and derivation boundary notes identified while formalizing
`arXiv:2607.18244v1` (Tianji He, Yulin Shao, and Fen Hou, *"Accelerating Heterogeneous Agent
Collaboration in Dynamic Edge Networks"*), together with their physical-domain counterexample
witnesses in `Papers/arxiv-2607.18244/Counterexamples.lean` and amended formulations in
`Papers/arxiv-2607.18244/Stage2Policy.lean`.

### 1. Theorem 2, Case 3 — Abundant Server Capacity under Priced Bandwidth (`Main.tex:622-630, 1040-1060`)

- **Source location**: Theorem 2 (Item 3, `Main.tex:622-630`) and
  Appendix B, Case III (Eq. (45), `Main.tex:1040-1060`), in
  `arXiv:2607.18244v1`.
- **Note**:
  1. When server parallel concurrency suffices for all screened candidates
     ($|\mathcal{O}_t| \le M - |\mathcal{M}_t|$), Item 3 states that the optimal Stage-2 action
     $\alpha_{i,t}^* \in \{0, 1, 2\}$ maximizing the Stage-2 Lagrangian (Eq. (29))
     and the constrained Stage-2 objective (Eq. (28)) is the binary rule
     $\alpha_{i,t}^* = 2$ if $w_{i,t} \ge 0$ and $\alpha_{i,t}^* = 0$ otherwise. In Appendix B
     (`Main.tex:1041-1046`), the derivation restricts candidates to $\{0, 2\}$ without comparing
     against queue placement $\alpha_{i,t} = 1$. However, in both Eq. (28)
     and Eq. (29), queue placement $\alpha_{i,t} = 1$ does not consume
     slot-$t$ immediate-admission bandwidth $B$ and therefore does not pay the slot-$t$ bandwidth
     multiplier charge $\mu B_{i,t}$. At $\lambda_s = 0$, the per-request Lagrangian values satisfy
     $J_i(2) - J_i(1) = \overline{w}_{i,t} = \beta\,\mathrm{TQ}_{i,t} - \mu B_{i,t}$ and
     $J_i(1) - J_i(0) = w_{i,t} - \overline{w}_{i,t}$. Whenever uplink bandwidth is tight so that
     $\overline{w}_{i,t} < 0$ and $w_{i,t} > \overline{w}_{i,t}$, action $\alpha_{i,t} = 1$ yields a
     strictly larger Lagrangian value than $\alpha_{i,t}^* \in \{0, 2\}$; similarly, on a
     two-candidate abundant-capacity instance with tight bandwidth $B$, every feasible schedule
     restricted to $\{0, 2\}$ achieves a strictly smaller constrained primal objective than an
     admissible schedule placing one candidate in the queue.
  2. In addition, Appendix B (`Main.tex:1047-1051`) infers $\lambda_s = 0$ directly from
     complementary slackness $\lambda_s(\sum_{i \in \mathcal{O}_t} \mathbb{I}(\alpha_{i,t}=2) - M + |\mathcal{M}_t|) = 0$
     under $|\mathcal{O}_t| \le M - |\mathcal{M}_t|$. At equality
     $|\mathcal{O}_t| = M - |\mathcal{M}_t|$, if all candidates select $\alpha_{i,t} = 2$, the
     slack factor vanishes and complementary slackness holds for arbitrary $\lambda_s > 0$; strict
     inequality $|\mathcal{O}_t| < M - |\mathcal{M}_t|$ is required for complementary slackness
     alone to force $\lambda_s = 0$ (whereas for $|\mathcal{O}_t| \le M - |\mathcal{M}_t|$, one may
     set $\lambda_s = 0$ directly because the concurrency constraint is automatically satisfied by
     every action profile).
- **Lean counterexamples** (`Papers/arxiv-2607.18244/Counterexamples.lean`, satisfying all standing
  positivity and SNR feasibility assumptions):
  - `Papers.arxiv_2607_18244.errata_case3_lagrangian_suboptimal` and
    `Papers.arxiv_2607_18244.errata_case3_lagrangian_suboptimal_neg_w` (strict Lagrangian
    domination by $\alpha = 1$ for both $w \ge 0 > \overline{w}$ and $\overline{w} < w < 0$).
  - `Papers.arxiv_2607_18244.errata_case3_primal_suboptimal` (two-candidate abundant-capacity
    instance where every feasible $\{0, 2\}$-schedule has primal value $\le 2$ while `![2, 1]` is
    feasible with primal value $29/10 > 2$).
  - `Papers.arxiv_2607_18244.errata_case3_boundary_slackness_nonzero` (equality-boundary witness
    with $|\mathcal{O}_t| = M - |\mathcal{M}_t| = 1$ satisfying complementary slackness at
    $\lambda_s = 1 \ne 0$).
- **Amended statements** (`Papers/arxiv-2607.18244/Stage2Policy.lean`):
  - `Papers.arxiv_2607_18244.thm_stage2_abundant_complementary_slackness_eq_zero`: forces
    $\lambda_s = 0$ from complementary slackness under strict inequality
    $|\mathcal{O}_t| < M - |\mathcal{M}_t|$.
  - `Papers.arxiv_2607_18244.thm_stage2_abundant_nonqueuing_optimal`: proves Item 3's rule is
    optimal at $\lambda_s = 0$ over non-queuing actions $\alpha \in \{0, 2\}$.
  - `Papers.arxiv_2607_18244.thm_stage2_abundant_repaired_optimal` and
    `Papers.arxiv_2607_18244.thm_stage2_abundant_uncontested_primal_optimal`: prove Item 3's rule
    is optimal over all $\{0, 1, 2\}$ at $\lambda_s = 0$ whenever $\overline{w}_{i,t} \ge 0$ (in
    particular when bandwidth is also non-binding with $\mu = 0$ and $\beta, \mathrm{TQ}_{i,t} \ge 0$),
    while Case 1 evaluated at $\lambda_s = 0$ characterizes all $\overline{w}_{i,t} \in \mathbb{R}$.

### 2. Theorem 2, Cases 1–2 — Full-Occupancy Boundary Separation and Primal Sufficiency (`Main.tex:598-620, 958-1038`)

- **Source location**: Theorem 2 header and Items 1–2 (`Main.tex:598-620`) and
  Appendix B, Cases I–II (`Main.tex:958-1038`), in `arXiv:2607.18244v1`.
- **Note**:
  1. Item 1 specifies the condition $|\mathcal{O}_t| > M - |\mathcal{M}_t|$ while Item 2 specifies
     $|\mathcal{M}_t| = M$. Whenever the server is fully occupied ($|\mathcal{M}_t| = M$) and
     $\mathcal{O}_t$ is nonempty ($i \in \mathcal{O}_t$), both $|\mathcal{O}_t| \ge 1 > 0 = M - |\mathcal{M}_t|$
     and $|\mathcal{M}_t| = M$ hold simultaneously. In that boundary regime, Item 1 admits
     $\alpha_{i,t}^* = 2$ whenever $\min(\overline{w}_{i,t}, w_{i,t}) \ge \lambda_s$, violating the
     primal concurrency constraint $\sum_{j \in \mathcal{O}_t} \mathbb{I}(\alpha_{j,t}=2) \le M - |\mathcal{M}_t| = 0$,
     whereas Item 2 restricts feasible actions to $\{0, 1\}$. Competitive immediate admission
     therefore requires positive available server concurrency $|\mathcal{M}_t| < M$ (i.e.,
     $0 < M - |\mathcal{M}_t| < |\mathcal{O}_t|$).
  2. The Theorem 2 preamble (`Main.tex:600`) states that maximizing the Lagrangian directly
     maximizes the original constrained mixed-integer objective (Eq. (28)).
     Because $\alpha_{i,t} \in \{0, 1, 2\}$ is discrete, maximizing the relaxed Lagrangian for
     arbitrary $(\lambda_s, \mu) \ge 0$ does not by itself enforce primal feasibility or
     complementary slackness; moreover, under exact ties between identical candidates competing for
     a smaller number of free server slots, no dual pair $(\lambda_s, \mu)$ makes the symmetric
     threshold rule simultaneously primal-feasible and primal-optimal without tie-breaking on the
     threshold boundary.
- **Lean counterexamples** (`Papers/arxiv-2607.18244/Counterexamples.lean`):
  - `Papers.arxiv_2607_18244.errata_case1_case2_guard_overlap` (simultaneous satisfaction of
    $|\mathcal{M}_t| = M = 1$ and $|\mathcal{O}_t| > M - |\mathcal{M}_t|$ where Item 1 outputs
    primal-infeasible $\alpha^* = 2$).
  - `Papers.arxiv_2607_18244.errata_competitive_tie_no_threshold_multiplier` (symmetric
    two-candidate competitive instance with $M = 1$ where an asymmetric feasible schedule achieves
    utility $16$, while for every $(\lambda_s, \mu)$ the uniform Item 1 rule is either infeasible
    or achieves at most $14$).
- **Amended statements** (`Papers/arxiv-2607.18244/Stage2Policy.lean`):
  - `Papers.arxiv_2607_18244.IsStage2Feasible.card_lt_of_exists_two` and
    `Papers.arxiv_2607_18244.thm_stage2_fully_occupied_primal_optimal`: separate positive
    available capacity $|\mathcal{M}_t| < M$ from full occupancy $|\mathcal{M}_t| = M$ and prove
    global primal optimality of Item 2 over all primal-feasible schedules when $|\mathcal{M}_t| = M$.
  - `Papers.arxiv_2607_18244.thm_stage2_lagrangian_sufficiency` and
    `Papers.arxiv_2607_18244.thm_stage2_joint_threshold_bandwidth_optimal`: prove that whenever a
    joint schedule produced by `competitiveThresholdAction` and `optimalBandwidth` is primal-feasible
    and satisfies complementary slackness for $\lambda_s \ge 0, \mu > 0$, it is a global maximizer
    of the constrained Stage-2 mixed-integer nonlinear program (Eq. (28)).

## Source & Attribution

- **Title**: *Accelerating Heterogeneous Agent Collaboration in Dynamic Edge Networks*
- **Author(s)**: Tianji He, Yulin Shao, Fen Hou
- **Copyright**: Copyright © 2026 Tianji He, Yulin Shao, Fen Hou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.18244 (`arXiv:2607.18244v1`); arXiv cs.NI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, structural identities, propositions, theorems, and analytical remarks
in Sections II–IV and Appendices A–B of `arXiv:2607.18244v1` are formalized inside
`namespace Papers.arxiv_2607_18244` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero external axiom dependencies:

- **Sections II & III (`SystemModel.lean`)**: Discrete-slot Poisson user arrivals via
  `ProbabilityTheory.poissonMeasure` (`IsPoissonSlotArrival`), autoregressive chain-of-thought
  token context growth (`stepContext`, `contextTokenLen`, `contextBits`), active/candidate/admitted
  task set accounting, Shannon uplink rate (`shannonRate`, linked to
  `InformationTheory.complexAWGNCapacityBits`) and context upload delay (`commDelay`), Transformer
  prefill, per-token decode, and multi-token incremental step FLOPs (`prefillFlops`,
  `decodeTokenFlops`, `stepFlops`, `layeredStepFlops`, and exact token-sum identity
  `sum_decodeTokenFlops_eq_layeredStepFlops`, noting that Eq. (9) writes the per-layer sum),
  hardware execution latency (`compDelay`), stepwise/trajectory latency, and the scalar
  quality-latency objective (`systemUtility`).
- **Section IV-A, Section IV-B.5 & Appendix A (`Stage1Screening.lean`)**: Stage-1 decentralized
  edge screening and two-stage action composition (`twoStageAction`), offline PRM-supervised coarse
  trajectory return and telescoping per-step reward identity
  (`coarseTrajectoryReturn_eq_sum_coarseStepReward`), three-step PPO temporal-difference advantage
  decomposition (`threeStepAdvantage_eq_sum_tdError`), Proposition 1 proving optimality
  preservation of Stage-1 local decisions in both deterministic and stochastic channel/queue
  expectation settings (`prop_stage1_local_optimality`, `prop_stage1_expected_local_optimality`),
  and the binary policy advantage identity (`q_diff_eq_binaryPolicyAdvantage_div`) stated on
  `PMF (Fin 2)`.
- **Section IV-B.1–4 (`Stage2Bandwidth.lean`)**: Stage-2 modified immediate rewards and
  action-value functions (`stage2ModifiedReward`, `stage2ModifiedQ`), constrained server scheduling
  formulation (`IsStage2Feasible`, `stage2PrimalObj`), Stage-2 Lagrangian and per-request separable
  decomposition (`stage2Lagrangian_eq_sum_requestLagrangian`), closed-form conditional optimal
  bandwidth allocation (`optimalBandwidth`) verified via both calculus stationarity
  (`hasDerivAt_immediateAdmissionObj`, `deriv_immediateAdmissionObj_eq_zero_iff`) and strict global
  maximization on `(0, ∞)` (`isMaxOn_immediateAdmissionObj_optimalBandwidth`,
  `immediateAdmissionObj_lt_of_ne_optimalBandwidth`), parameter monotonicities, and effective
  offloading gains (`offloadGainW`, `queueGainWBar`, `zeroPriceGainW0`).
- **Section IV-B.4 & Appendix B (`Stage2Policy.lean`, `Counterexamples.lean`)**: Theorem 2
  threshold scheduling policies across competitive admission
  (`thm_stage2_competitive_lagrangian_max`, `thm_stage2_competitive_unique`), full server occupancy
  and Remark 2 zero-price offloading (`thm_stage2_fully_occupied_primal_optimal`,
  `fullyOccupiedThresholdAction_zero_price_eq`), and abundant server capacity
  (`thm_stage2_abundant_nonqueuing_optimal`, `thm_stage2_abundant_repaired_optimal`,
  `thm_stage2_abundant_uncontested_primal_optimal`), together with Everett Lagrangian sufficiency
  and joint `(α, B)` primal optimality (`thm_stage2_lagrangian_sufficiency`,
  `thm_stage2_joint_threshold_bandwidth_optimal`), a four-user dynamic edge network witness
  realizing all Stage-1 and Stage-2 regimes (`exists_end_to_end_prada_schedule`), and boundary
  counterexample witnesses documented in `## Formalization Notes`.

**Out of scope**: Section V (`Main.tex:673-909`) reports empirical simulation benchmarks on
`gsm8k`, `gaokao2023en`, and `mmlu_stem` using trained neural networks (`Qwen2.5-Math-1.5B/7B` and
`Skywork-o1-Open-PRM`) and contains no mathematical theorems or proofs.

## Section-to-Module Mapping

| Source section (`Main.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section II (`sec:system_model`, L120–234) | `Papers/arxiv-2607.18244/SystemModel.lean` | `IsPoissonSlotArrival`, `stepContext`, `contextBits`, `activeUsers`, `shannonRate`, `commDelay` |
| Section III (`sec:globle_formulation`, L235–405) | `Papers/arxiv-2607.18244/SystemModel.lean` | `IsGlobalActionFeasible`, `stepLatency`, `trajectoryLatency`, `systemUtility`, `prefillFlops`, `decodeTokenFlops`, `stepFlops`, `layeredStepFlops`, `compDelay` |
| Section IV-A & Appendix A (`thm:1`, L411–478, L925–948) | `Papers/arxiv-2607.18244/Stage1Screening.lean` | `twoStageAction`, `coarseTrajectoryReturn_eq_sum_coarseStepReward`, `threeStepAdvantage_eq_sum_tdError`, `prop_stage1_local_optimality`, `prop_stage1_expected_local_optimality` |
| Section IV-B.1–3 (`sec:secondary_decision`, L479–586) | `Papers/arxiv-2607.18244/Stage2Bandwidth.lean` | `stage2ModifiedReward`, `stage2ModifiedQ`, `IsStage2Feasible`, `stage2Lagrangian_eq_sum_requestLagrangian`, `optimalBandwidth`, `isMaxOn_immediateAdmissionObj_optimalBandwidth` |
| Section IV-B.4–5 & Appendix B (`thm:stage2_policy`, L587–672, L949–1063) | `Papers/arxiv-2607.18244/Stage2Policy.lean` | `thm_stage2_competitive_lagrangian_max`, `thm_stage2_fully_occupied_primal_optimal`, `fullyOccupiedThresholdAction_zero_price_eq`, `thm_stage2_abundant_repaired_optimal`, `thm_stage2_joint_threshold_bandwidth_optimal`, `q_diff_eq_binaryPolicyAdvantage_div` (in `Stage1Screening.lean`) |
| Theorem 2 boundary analysis (`## Formalization Notes`) | `Papers/arxiv-2607.18244/Counterexamples.lean` | `errata_case3_lagrangian_suboptimal`, `errata_case3_primal_suboptimal`, `errata_case3_boundary_slackness_nonzero`, `errata_case1_case2_guard_overlap`, `errata_competitive_tie_no_threshold_multiplier` |

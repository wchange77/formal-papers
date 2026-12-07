# Consensus and Flocking with Transmission and Reaction Delays

Lean 4 formalization of **Elisa Continelli, Jan Haskovec, and Cristina Pignotti**, *Consensus and flocking with transmission and reaction delays*, [`arXiv:2604.18848v1`](https://arxiv.org/abs/2604.18848) (submitted `2026-04-20`; DOI [`10.1016/j.nonrwa.2026.104776`](https://doi.org/10.1016/j.nonrwa.2026.104776); compiled LaTeX source `TransReactDelay_April_20_2026.tex`).

## Source & Attribution

- **Title**: *Consensus and flocking with transmission and reaction delays*
- **Author(s)**: Elisa Continelli, Jan Haskovec, Cristina Pignotti
- **Copyright**: Copyright © 2026 Elisa Continelli, Jan Haskovec, Cristina Pignotti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.18848 (`arXiv:2604.18848v1`); DOI: https://doi.org/10.1016/j.nonrwa.2026.104776
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All results are formalized in `namespace Papers.arxiv_2604_18848` with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Three formalization notes apply to the scope:

1. **Appendix A distributed-delay Halanay inequality (Lemma A.1, repaired)**: As literally stated (Lemma A.1, (A.1)--(A.2) in `arXiv:2604.18848v1`), Lemma A.1 assumes that $u : [0, +\infty) \to \mathbb{R}$ is nonnegative, continuous, and differentiable almost everywhere on $(2\tau, +\infty)$ satisfying $\frac{\mathrm{d}}{\mathrm{d}t}u(t) \le \frac{\alpha}{\tau}\int_{t-\tau}^t u(s-\tau)\,\mathrm{d}s + \gamma u(t-\tau) - \eta u(t)$ for almost all $t > 2\tau$ (with $\tau > 0$, $\alpha, \gamma, \eta > 0$, $\alpha + \gamma < \eta$), without assuming local absolute continuity on compact subintervals of $[2\tau, +\infty)$. Continuity and almost-everywhere differentiability alone do not preclude singular continuous growth (such as a scaled Cantor staircase function with zero almost-everywhere derivative), so the integral and Dini-derivative comparison argument used in the proof requires local absolute continuity. Using `TauCeti.cantorFunction` on $(2, 2 + 1/100]$ with $\tau = 1$, $\alpha = 1/4$, $\gamma = 1/4$, and $\eta = 1$, `Papers.arxiv_2604_18848.halanay_without_AC_counterexample` and `Papers.arxiv_2604_18848.not_literal_prop_Halanay` construct an explicit continuous, strictly positive function $u$ satisfying (A.1) almost everywhere on $(2, \infty)$ yet violating (A.2) at $t = 3$, refuting the universally quantified literal statement under standard Lean axioms. Adding local absolute continuity on $[2\tau, \infty)$ (`ODE.IsLocallyACOnIci u (2 * τ)`) yields the repaired finite-horizon and global inequalities (`Papers.arxiv_2604_18848.halanay_distributed_Icc` and `Papers.arxiv_2604_18848.halanay_distributed`). Because delayed interaction solutions yield locally Lipschitz (hence locally absolutely continuous) Lyapunov--Krasovskii functionals (`IsDelayedInteractionSol.locallyAC_lkFunctional`), every downstream consensus and flocking theorem (including Theorems 1.1 and 1.2) holds in full.
2. **Domain guard $0 < \sigma$ for $K = \lceil 2\tau/\sigma \rceil$**: Where Theorems 1.1 and 1.2 and Lemmas 3.7, 4.2, and 4.5 form $K = \lceil 2\tau/\sigma \rceil$ with $K\sigma \ge 2\tau$, the Lean statements require $0 < \sigma$ (where the source writes $0 \le \sigma$) to exclude division by zero. Global well-posedness (`WellPosedness.lean`) is proved by the method of steps for $0 < \sigma \le \tau$ (`exists_firstOrderDelaySol`, `eqOn_firstOrderDelaySol`, `exists_secondOrderDelaySol`, `eqOn_secondOrderDelaySol`) and also bridged to `ODE.IsGlobalRetardedSol` (`isFirstOrderDelaySol_of_isGlobalRetardedSol`, `exists_firstOrderDelaySol_const`, `eqOn_firstOrderDelaySol_const`) covering $0 \le \sigma \le \tau$.
3. **Figure 1 (`hopf_m.png`)**: Figure 1 plots numerical level curves of purely imaginary characteristic roots $\lambda = \omega i$ ($\omega \in (0, 2]$) alongside the stability boundary $\min\{\tau, \sigma\} \le 1/2$ and the Hopf point $\sigma = \tau = \pi/4$. The analytical content—real/imaginary system, frequency quantization, cosine/sine identities, frequency range $\omega \in (0, 2]$, explicit $(k_1, k_2)$-branch parameterization, nonexistence of purely imaginary roots and full root-half-plane stability $\mathrm{Re}(\lambda) < 0$ for $\min\{\tau, \sigma\} \le 1/2$, `ODE.IsDelayIndepStable` / `ODE.IsDelayAsympStable` corollaries, exponential mode decay, and the Hopf point $\sigma = \tau = \pi/4$, $\lambda = 2i$—is proved formally in [`ToyModel.lean`](Papers/arxiv_2604_18848/ToyModel.lean).

## Shared Upstream Carriers

The formalization reuses canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- `PaperLib.Dynamics.Consensus.Basic`: `Dynamics.configDiam`, `Dynamics.windowDiam`, `Dynamics.ConvergesToConsensus`, and exponential convergence criteria (`Dynamics.convergesToConsensus_of_le_mul_exp`).
- `PaperLib.Analysis.DelayDifferential.Basic`: local absolute continuity on `[a, ∞)` (`ODE.IsLocallyACOnIci`).
- `PaperLib.Analysis.ODE.RetardedEquation`: history segments (`ODE.historySegment`), supremum norms (`ODE.historySupNorm`), history-Lipschitz fields (`ODE.IsRetardedLipschitz`), and global retarded solutions (`ODE.IsGlobalRetardedSol`).
- `PaperLib.Analysis.ODE.DelayStability`: retarded characteristic quasi-polynomials (`ODE.delayCharQuasipoly`, `ODE.delayCharMatrix`), stability predicates (`ODE.IsDelayAsympStable`, `ODE.IsDelayIndepStable`), and the homotopy root-stability criterion (`ODE.forall_re_neg_of_homotopy_no_imag_roots`).
- `PaperLib.Analysis.SpecialFunctions.LambertW`: principal Lambert-$W$ branch (`Real.lambertW`) and order equivalences.
- `TauCeti.Analysis.SpecialFunctions.CantorFunction`: the Cantor singular function (`TauCeti.cantorFunction`), used in the Appendix A counterexample.

## Module Map

| File | Module | Contents |
| :--- | :--- | :--- |
| [`../arxiv_2604_18848.lean`](Papers/arxiv_2604_18848/) | `Papers.arxiv_2604_18848` | Root module exporting all submodules |
| [`Defs.lean`](Papers/arxiv_2604_18848/Defs.lean) | `Papers.arxiv_2604_18848.Defs` | Influence functions, `nonincRearrangement`, `commRate`, `IsFirstOrderDelaySol`, `IsSecondOrderDelaySol`, `IsDelayedInteractionSol`, `IsFlocking`, `ZSeq`, `calZSeq`, `calWSeq`, `lkFunctional` |
| [`WellPosedness.lean`](Papers/arxiv_2604_18848/WellPosedness.lean) | `Papers.arxiv_2604_18848.WellPosedness` | Method-of-steps global existence and uniqueness (`exists_firstOrderDelaySol`, `eqOn_firstOrderDelaySol`, `exists_secondOrderDelaySol`, `eqOn_secondOrderDelaySol`), RFDE bridge (`firstOrderDelayField`, `isFirstOrderDelaySol_of_isGlobalRetardedSol`, `exists_firstOrderDelaySol_const`, `eqOn_firstOrderDelaySol_const`), and Cucker--Smale power-law weight (`isInfluenceFn_one_add_rpow_neg`) |
| [`Halanay.lean`](Papers/arxiv_2604_18848/Halanay.lean) | `Papers.arxiv_2604_18848.Halanay` | Characteristic rate `distHalanayRate`, repaired Halanay inequalities (`halanay_distributed_Icc`, `halanay_distributed`), `halanay_without_AC_counterexample`, and `not_literal_prop_Halanay` |
| [`ToyModel.lean`](Papers/arxiv_2604_18848/ToyModel.lean) | `Papers.arxiv_2604_18848.ToyModel` | Two-agent model reduction (`twoAgent_diff_hasDerivAt`, `firstOrderDelaySol_two_const_diff_hasDerivAt`), `toyCharQuasipoly`, imaginary-axis analysis, Hopf branches (`toyCharQuasipoly_hopf_branch`), stability for $\min\{\tau, \sigma\} \le 1/2$, Hopf point $\sigma = \tau = \pi/4$, and Lambert-$W$ threshold & bounds |
| [`DelayedRegularity.lean`](Papers/arxiv_2604_18848/DelayedRegularity.lean) | `Papers.arxiv_2604_18848.DelayedRegularity` | Local Lipschitz and local AC regularity of trajectories, `configDiam`, and `lkFunctional`; Lemma 3.1 (`maxDzNorm_le_of_delayedInteractionSol`, `maxDerivNorm_le_of_delayedInteractionSol`) |
| [`Auxiliary.lean`](Papers/arxiv_2604_18848/Auxiliary.lean) | `Papers.arxiv_2604_18848.Auxiliary` | Lemma 3.2 (`ae_deriv_configDiam_le`), Corollary 3.3 (`ae_deriv_configDiam_le_simplified`), Lemma 3.4 (`ae_deriv_lkFunctional_le`) |
| [`BlockOscillation.lean`](Papers/arxiv_2604_18848/BlockOscillation.lean) | `Papers.arxiv_2604_18848.BlockOscillation` | Lemma 3.5 (`norm_sub_delayed_le`), `blockOsc`, Lemma 3.6 (`blockOsc_recurrence`), Binet & polynomial formulas (`ZSeq_closed_form`, `ZPoly_eval`), Lemma 3.7 (`lkFunctional_le_calZSeq`) |
| [`Consensus.lean`](Papers/arxiv_2604_18848/Consensus.lean) | `Papers.arxiv_2604_18848.Consensus` | Theorem 1.1 (`consensus_of_firstOrderDelaySol`), nonmonotone & linear Lambert-$W$ variants, small-delay satisfiability, and `consensus_nonvacuity` |
| [`FlockingLemmas.lean`](Papers/arxiv_2604_18848/FlockingLemmas.lean) | `Papers.arxiv_2604_18848.FlockingLemmas` | Section 4 velocity and position estimates (Lemmas 4.1--4.5) and Section 4.1 no-escape barrier (`flocking_no_escape`) |
| [`Flocking.lean`](Papers/arxiv_2604_18848/Flocking.lean) | `Papers.arxiv_2604_18848.Flocking` | Theorem 1.2 (`flocking_of_secondOrderDelaySol`), nonmonotone & power-law variants, and `flocking_nonvacuity` |

## Source Correspondence

| Source item (`TransReactDelay_April_20_2026.tex`) | Lean declaration(s) (`Papers.arxiv_2604_18848.*`) |
| :--- | :--- |
| (1.1)--(1.4), Definition 1.1 | `IsInfluenceFn`, `commRate`, `IsFirstOrderDelaySol`, `Dynamics.ConvergesToConsensus` |
| Section 1 well-posedness (line 182) | `exists_firstOrderDelaySol`, `eqOn_firstOrderDelaySol`, `firstOrderDelayField`, `isFirstOrderDelaySol_of_isGlobalRetardedSol`, `exists_firstOrderDelaySol_const`, `eqOn_firstOrderDelaySol_const` |
| (1.7), (1.10), (1.19) | `ZSeq`, `calZSeq`, `calWSeq` |
| **Theorem 1.1** ((1.8)--(1.9)) | `consensus_of_firstOrderDelaySol` (with `consensus_nonvacuity`) |
| Section 1 nonincreasing rearrangement (lines 166--169) | `nonincRearrangement`, `isInfluenceFn_nonincRearrangement`, `consensus_of_nonmonotone_influenceFn`, `flocking_of_nonmonotone_influenceFn` |
| Section 1 Lambert-$W$ & small-delay remarks (lines 226--246) | `tau_lt_half_log_two_of_cond_beta`, `linear_consensus_lambertW_iff`, `half_one_sub_lambertW_mem_Ioo`, `lambertW_threshold_bounds`, `consensus_linear_of_lambertW`, `exists_consensus_params_of_influenceFn` |
| (1.11)--(1.14), Definition 1.2, (1.15) | `IsSecondOrderDelaySol`, `IsFlocking`, `exists_secondOrderDelaySol`, `eqOn_secondOrderDelaySol` |
| **Theorem 1.2** ((1.17)--(1.18)) | `flocking_of_secondOrderDelaySol` (with `flocking_nonvacuity`) |
| Section 1 power-law influence remark (lines 331--334) | `isInfluenceFn_one_add_rpow_neg`, `exists_flocking_rate_of_pow_influenceFn` |
| Section 2 ((2.1)--(2.8), Figure 1) | `twoAgent_diff_hasDerivAt`, `firstOrderDelaySol_two_const_diff_hasDerivAt`, `toyCharQuasipoly`, `hasDerivAt_exp_toy_iff`, `toyCharQuasipoly_purelyImag_iff`, `toyCharQuasipoly_purelyImag_factor_iff`, `toyCharQuasipoly_purelyImag_sin_eq`, `toyCharQuasipoly_purelyImag_cos_sub_eq`, `abs_le_two_of_toyCharQuasipoly_purelyImag`, `exists_nonzero_two_mul_sin_eq_iff`, `toyCharQuasipoly_purelyImag_mem_Ioc`, `toyCharQuasipoly_hopf_branch`, `toyCharQuasipoly_purelyImag_ne_zero_of_min_le_half`, `toyCharQuasipoly_re_neg_of_min_le_half`, `isDelayIndepStable_zero_reaction`, `isDelayAsympStable_diag_of_le_half`, `tendsto_exp_mode_zero_of_min_le_half`, `toyCharQuasipoly_hopf_point`, `not_isDelayAsympStable_diag_pi_div_four` |
| **Lemma 3.1** ((3.1)) | `maxDzNorm_le_of_delayedInteractionSol`, `maxDerivNorm_le_of_delayedInteractionSol` |
| **Lemma 3.2** ((3.4)) | `ae_deriv_configDiam_le` |
| **Corollary 3.3** ((3.9)) | `ae_deriv_configDiam_le_simplified` |
| **Lemma 3.4** ((3.12)) | `ae_deriv_lkFunctional_le` |
| **Lemma 3.5** ((3.13)) | `norm_sub_delayed_le` |
| **Lemma 3.6** ((3.15)--(3.16)) & Binet/polynomial formulas | `blockOsc`, `blockOsc_recurrence`, `ZSeq_eq_rec`, `ZSeq_closed_form`, `ZPoly_eval`, `calWSeq_eq_sigma_sum`, `blockOsc_le_ZSeq_mul` |
| **Lemma 3.7** ((3.21)) | `lkFunctional_le_calZSeq` |
| **Lemma 4.1** ((4.2)) | `ae_deriv_lkFunctional_vel_le` |
| **Lemma 4.2** ((4.3)) | `lkFunctional_vel_le_calZSeq` |
| **Lemma 4.3** ((4.4)) | `norm_vel_sub_delayed_le` |
| **Lemma 4.4** ((4.5)) | `norm_pos_sub_delayed_le` |
| **Lemma 4.5** ((4.8)) | `norm_pos_sub_delayed_at_two_tau_le` |
| Section 4.1 no-escape barrier | `flocking_no_escape` |
| **Appendix A** (Lemma A.1, (A.1)--(A.3), Remark A.2) | `distHalanayCharFun`, `distHalanayRate`, `existsUnique_distHalanayCharFun_eq`, `le_distHalanayRate_of_charFun_le`, `halanay_distributed_Icc`, `halanay_distributed`, `halanay_without_AC_counterexample`, `not_literal_prop_Halanay` |

## Verification

Verified on the compiled target `Papers.arxiv_2604_18848` with:

- `lake build`
- `lake exe runLinter --no-build` (including `auditAxioms`: all declarations depend solely on standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`)
- `lake env .lake/build/bin/module-system Papers.arxiv_2604_18848`

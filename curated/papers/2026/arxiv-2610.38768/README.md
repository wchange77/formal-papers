# Structured Pruning of Feedback Delay Networks (`arXiv:2610.38768v1`)

## Source & Attribution

- **Title**: *Structured Pruning of Feedback Delay Networks*
- **Author(s)**: Facundo Franchino, Karolina Prawda
- **Copyright**: Copyright © 2026 Facundo Franchino, Karolina Prawda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.38768 (`arXiv:2610.38768v1`); arXiv eess.AS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical definitions, constructions, theorems, lemmas, corollaries, and algorithmic convergence results in *Structured Pruning of Feedback Delay Networks* (`arXiv:2610.38768v1`). Every declaration is scoped inside `namespace Papers.arxiv_2610_38768` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2610_38768.StagedOrthogonal` | Sections III.A, V | Gather-and-block layer operators `\Phi_\ell = B_\ell P_\ell`, staged orthogonal products `S`, **Theorem 1** (`stagedMatrix_mem_orthogonalGroup`), `2 \times 2` Givens rotations `R(\theta)`, constant-geometry routing schedules, **Lemma 1** (`structuralSupport_card`), Python/kernel product conjugation, and arithmetic/storage counts. |
| `Papers.arxiv_2610_38768.CayleyCoordinates` | Section III.C | Skew-symmetric `b(b-1)/2` coordinate space, imaginary-eigenvalue criterion and invertibility of `I + K`, Cayley transform `C(K) = (I + K)^{-1}(I - K)` and local chart `W(K) = C(K) W_0`, `O(b)`/`SO(b)` preservation, exact chart bijection (`cayleyChartEquiv`), and non-globality at eigenvalue `-1`. |
| `Papers.arxiv_2610_38768.FDNTransfer` | Sections II.A, IV, V | FDN transfer function `H(z) = c^\top [D_m(z) - A\Gamma]^{-1} b + d`, unit-circle and exterior resolvent invertibility, perturbation resolvent identity (`fdnResolvent_sub_eq`, `fdnFreqResponse_sub_eq`), discrete log-spectral distance (`logSpectralDistance`) metric properties, and channel-relabelling invariance (`fdnTransfer_permConj`). |
| `Papers.arxiv_2610_38768.ModalEchoMetrics` | Section VI.C | Modal impulse-response decomposition `h(n)`, partial-fraction Z-transform equivalence, modal excitation spread `\sigma_\rho`, and Abel–Huang normalized echo density and mixing time `t_{\mathrm{mix}}`. |
| `Papers.arxiv_2610_38768.ConditionalProcrustes` | Sections III.B, IV | Frobenius-to-trace identity, layer and block environment matrices `G_\ell`, **Theorem 2** (`trace_mul_le_exactBlockUpdate`, `trace_mul_le_exactBlockUpdate_unconstrained`), **Corollary 1** (`trace_mul_givensRotation_le_pairwiseAtan2Angle`), and **Algorithm 1** forward-backward sweep monotonicity and convergence (`tendsto_trace_iterate_forwardBackwardSweep`). |
| `Papers.arxiv_2610_38768.FDNVerification` | Sections II.A, II.B, VII | Delay-line state-space realization (`IsCausalFDNTrajectory`, `hasSum_fdnDelayLine_zpow`), bipartite sparsity mask (`Fig. 3`), connectivity comparisons (`Fig. 4`), non-nestedness of fixed-permutation staged families across depths (`Section VII`), and non-degenerate FDN witnesses. |

## Formalized Results

| Source Reference | Lean Declaration(s) |
|:--- |:--- |
| Section II.A, Eq. (1) (`\label{eq:fdn_transfer}`), Eq. (2) (`\label{eq:orthogonal}`) | `fdnTransfer`, `fdnFreqResponse`, `mem_orthogonalGroup_iff_transpose_mul_self`, `isUnit_fdnSystemMatrix_of_norm_eq_one`, `isUnit_fdnSystemMatrix_exp`, `isUnit_fdnSystemMatrix_of_one_lt_norm` |
| Section II.A, Fig. 2 (`\label{fig:fdn_diagram}`) | `totalDelayOrder`, `IsCausalFDNTrajectory`, `hasSum_fdnDelayLine_zpow` |
| Section II.B, Fig. 3 (`\label{fig:sparsity_graph}`) & Fig. 4 (`\label{fig:coupling}`) | `sparsityGraph4_zero_entries`, `disconnectedPairs_zero_cross_block`, `adjacentChain_zero_of_lt_dist`, `constGeom8_structuralSpread` |
| Section III.A, Eq. (3)–(4) (`\label{eq:gather_layer}`, `\label{eq:staged_apply}`), **Theorem 1** | `stageLayerMatrix`, `stageLayerApply`, `stagedMatrix`, `stagedApply`, `stagedMatrix_mem_orthogonalGroup` |
| Section III.A, Eq. (5) (`\label{eq:rotation}`), **Lemma 1** | `givensRotation`, `givensRotation_mem_specialOrthogonalGroup`, `constGeomGather`, `structuralSupport`, `structuralSupport_card`, `pairwise_storage_reduction`, `radix4_storage_reduction` |
| Section III.B, Eq. (6)–(7) (`\label{eq:frob_trace}`, `\label{eq:environment}`), **Theorem 2** (`\label{eq:procrustes}`) | `frobeniusNormSq_sub_eq_of_mem_orthogonalGroup`, `layerEnvMatrix`, `blockEnvMatrix`, `trace_transpose_mul_stagedMatrix_eq_sum_block`, `exactBlockUpdate`, `exactBlockUpdateUnconstrained`, `trace_mul_le_exactBlockUpdate`, `trace_mul_le_exactBlockUpdate_unconstrained` |
| Section III.B, **Corollary 1** (`\label{eq:atan2}`) | `pairwiseAtan2Angle`, `trace_mul_givensRotation_eq_sqrt`, `trace_mul_givensRotation_le_pairwiseAtan2Angle` |
| Section III.C, Eq. (8) (`\label{eq:cayley}`) | `skewSymmCoordEquiv`, `card_upperTriIndex`, `isUnit_one_add_skewSymm`, `cayleyTransform`, `cayleyChart`, `cayleyChartEquiv`, `cayleyChart_not_surjective_of_two_le` |
| Section IV, **Algorithm 1** (`\label{alg:projection}`), Eq. (9)–(10) (`\label{eq:response_difference}`, `\label{eq:lsd}`) | `forwardBackwardSweepFixedDet`, `trace_transpose_mul_stagedMatrix_le_forwardBackwardSweepFixedDet`, `tendsto_trace_iterate_forwardBackwardSweep`, `fdnResolvent_sub_eq`, `fdnFreqResponse_sub_eq`, `logSpectralDistance`, `logSpectralDistance_triangle` |
| Section V (`\label{sec:implementation}`) | `pythonLayerMatrix`, `pythonStagedMatrix`, `stagedMatrix_constPerm_eq_conj_pythonStagedMatrix`, `fdnTransfer_permConj`, `fdnTransfer_permConj_symm`, `fdnFreqResponse_permConj` |
| Section VI.C, Eq. (11)–(12) (`\label{eq:modal_decomposition}`, `\label{eq:modal_spread}`) | `modalImpulseResponse`, `hasSum_modalImpulseResponse_zpow`, `modalExcitationDb`, `modalExcitationSpread`, `windowEchoDensity`, `normalizedEchoDensity`, `echoMixingTime`, `echoMixingTime_eq_some_iff` |
| Section VII (`\label{sec:discussion}`) | `not_nested_staged_families_fin_four` |

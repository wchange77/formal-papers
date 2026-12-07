# Hierarchical Reinforcement Learning for Neural Network Compression (HiReLC): Pruning and Quantization

Lean 4 formalization of the mathematical definitions, compression operators, hierarchical MDP
decoding and reward structures, and theoretical derivations of **`arXiv:2606.26002v1`**.

## Source & Attribution

- **Title**: *Hierarchical Reinforcement Learning for Neural Network Compression (HiReLC): Pruning and Quantization*
- **Author(s)**: Kamar Hibatallah Baghdadi, Kawther Guoual Belhamidi, Sara Belhadj, Aissa Boulmerka, Nadir Farhi
- **Copyright**: Copyright © 2026 Kamar Hibatallah Baghdadi, Kawther Guoual Belhamidi, Sara Belhadj, Aissa Boulmerka, Nadir Farhi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.26002 (`arXiv:2606.26002v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2606_26002` and are verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external
megatheorems or conjecture hypotheses.

- **Formalized mathematical content**: Section 3 problem formulation, multi-objective criterion
  and constraints, configuration-space scaling, two-tier MDP observation/action spaces and
  decoders, empirical Fisher sensitivity normalization, ensemble consensus voting and online
  softmax weight updates, structured $\ell_2$-norm channel pruning, mixed-precision quantization
  operators and rounding-error bounds, cold-start logit-MSE and replay-buffer surrogate MSE
  losses, Algorithm 1 active-learning checkpoint tracking, and all proofs and theoretical
  derivations in Appendix A (Subsections A.1, A.2 Proposition 1 and calibration remark, and
  Subsection A.3 compression-ratio bounds and target feasibility), together with a concrete
  12-block, 48-kernel DeiT-Small joint witness.
- **Empirical evaluations**: Sections 4–6 report empirical neural network training runs,
  post-compression fine-tuning accuracies, and ablation plots on CIFAR-10/100, Tiny ImageNet,
  and ImageNet-1K subsets, which are experimental measurements rather than mathematical theorems.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2606_26002/Defs.lean` | `BlockArchitecture`, `KernelAssignment`, `NetworkAssignment`, `BlockBudget`, parameter-weighted retained-size fractions (`kernelRetainedFraction`, `blockRetainedFraction`, `globalRetainedFraction`, `blockTargetMean`), `compressionRatio`, `modelSizeReduction`, `multiObjectiveValue`, `MeetsCompressionConstraints`, `empiricalFisher`, `blockSensitivityScore`, `decodeBitwidth`, `decodeKeepRatio`, `decodeKernelAction`, `decodeKernelActionWithBudget`, `consensusCoord`, `softmaxAgentWeight`, `logitMSE`, `encodeKernelFeatures`, `surrogateLoss` |
| `Papers/arxiv_2606_26002/MDPDefs.lean` | `hlaTierTarget`, `adjustHLATier`, `buildBlockBudget`, `llaObservation`, `hlaInitialObservation`, `hlaPostObservation`, `accuracyReward`, `compressionReward`, `budgetReward`, `stabilityReward`, `sensitivityPenalty`, `llaReward`, `hlaBalanceReward`, `hlaSensitivityReward`, `hlaGlobalReward`, `hlaDynamicReward`, `hlaReward`, `discountedReturn`, `hlaMeanNumerical`, `hlaModeStrategy`, `rolloutAccuracyReward` |
| `Papers/arxiv_2606_26002/CompressionPrimitives.lean` | `card_joint_assignment_space`, structured pruning (`descendingRank`, `pruningMask`, `ncard_retained_channels`, `pruningMask_dominates`, `applyChannelMask_pruningMask_idem`), symmetric and sign-magnitude quantization error bounds (`abs_quantizeTensorSymmetric_sub_le`, `abs_quantizeChannelSignMag_sub_le`), `compressKernel`, `compressNetwork`, voting and softmax theorems, and Appendix A.3 theorems (`globalRetainedFraction_eq_double_sum`, `compressionRatio_mem_Icc`, `compressionRatio_mem_experiment_range`, `compressionRatio_ge_iff_globalRetainedFraction_le`, `exists_decoded_compressionRatio_ge_iff`) |
| `Papers/arxiv_2606_26002/RewardsAndSensitivity.lean` | Appendix A.1 reward component bounds and monotonicity (`accuracyReward_mem_Icc`, `antitone_accuracyReward`, `compressionReward_mem_Ico`, `budgetReward_mem_Ioc`, `stabilityReward_eq_zero_iff`, `llaReward_le_scale_bound`, `llaPenalty_lt_scale_bound`), Fisher normalization (`blockSensitivityScore_mem_Icc`), Appendix A.2 Proposition 1 (`sensitivityPenalty_mem_Ico`, `sensitivityPenalty_mono_joint`, `proposition_sensitivityPenalty_fisher_and_block`, `hasDerivAt_sensitivityPenalty_sens`, `hasDerivAt_sensitivityPenalty_comp`, `isLUB_sensitivityPenalty`, `sensitivityPenalty_remark`), HLA tier/reward properties, and 12-block DeiT-Small witness (`exists_deitSmall_joint_hirelc_instance`) |
| `Papers/arxiv_2606_26002.lean` | Top-level umbrella module re-exporting all four leaf modules |

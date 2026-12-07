# GeLoRA: Geometric Adaptive Ranks For Efficient LoRA Fine-tuning

Lean 4 formalization of *GeLoRA: Geometric Adaptive Ranks For Efficient LoRA Fine-tuning* by Abdessalam Ed-dib, Zhanibek Datbayev, and Amine Mohamed Aboussalah (`arXiv:2412.09250v1`).

## Source & Attribution

- **Title**: *GeLoRA: Geometric Adaptive Ranks For Efficient LoRA Fine-tuning*
- **Author(s)**: Abdessalam Ed-dib, Zhanibek Datbayev, Amine Mohamed Aboussalah
- **Copyright**: Copyright © 2024 Abdessalam Ed-dib, Zhanibek Datbayev, Amine Mohamed Aboussalah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.09250 (`arXiv:2412.09250v1`); arXiv cs.LG / math.GT / stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical definitions, examples, propositions, theorems, and corollaries in Sections 3.2–3.3, Section 3.6.1, and Appendices A–B of `arXiv:2412.09250v1` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with Conjecture 3.1 formalized explicitly as a named `Prop` hypothesis (`TransformerRankBoundDynamicsConjecture`) accompanied by conditional monotonicity, inhabitation, and independence results. Empirical fine-tuning evaluations on GLUE, SQuAD, Airoboros, and MT-Bench together with hyperparameter tables in Sections 3.4–3.6 and Appendices C–E are outside the theorem scope.

## Module Structure

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2412_09250/FisherDimensionality.lean` | Section 3.2, Figure 1, Appendix B.2.1 | Autoregressive log-likelihood objective, Definition 3.1 (`localDimensionality`), Theorem 3.1 (`intrinsicDim_le_localDimensionality`), Cramér–Rao small-eigenvalue inverse-variance bound on `InformationTheory.fisherMatrix` (`fisherMatrix_cramerRao_eigenvalue_variance_bound`), and Figure 1 quadratic loss landscape and $2 \times 2$ spectral benchmarks. |
| `Papers/arxiv_2412_09250/IntrinsicDimension.lean` | Section 3.3, Figure 3, Appendix A.1 | Definition A.1 (`HasLocalSmoothChart`, `intrinsicDim`), equivalence with `Manifold.IsEmbeddedSubmanifold` dimension via Sard's theorem (`intrinsicDim_eq_of_isEmbeddedSubmanifold`), Example A.1 (`helixMap`, `isEmbeddedSubmanifold_helixSet`, `intrinsicDim_helixSet_eq_one`), TwoNN Pareto PDF/CDF (`twoNNParetoPDF_eq`, `twoNNParetoCDF_eq`), and log-log least-squares slope recovery (`twoNN_log_log_identity`, `twoNNLeastSquaresEst_exact`). |
| `Papers/arxiv_2412_09250/TransformerRankBound.lean` | Section 3.2, Appendices B.2.2–B.2.3 & B.3 | Theorem 3.2 (`rank_bound_transformer_block`, `rank_bound_transformer_block_submanifold`) proved via Morse–Sard, Corollary 3.2.1 (`param_bound_transformer_block`, `param_bound_transformer_block_submanifold`, `finrank_map_fderiv_submanifoldTangentSubspace_le_add`), Conjecture 3.1 (`blockOutputSet`, `TransformerRankBoundDynamicsConjecture`), and a sharp block-rank witness. |
| `Papers/arxiv_2412_09250/AdaptiveRanks.lean` | Section 3.3, Section 3.6.1, Appendix A.2, Appendix B.1 | Definitions A.2 and A.3 (`singleHeadAttention`, `multiHeadAttention`) on `Finset.softmax` with exact bridges to `NeuralNetwork.AttentionHead`, `NeuralNetwork.MultiHeadAttention`, and `NeuralNetwork.TransformerEncoderLayer`, LoRA low-rank update bound (`rank_loraUpdate_le`), GeLoRA unit-offset and general offset-`o` rank and scaling allocation (`geloraLayerRank`, `geloraLayerRankOffset`, `rank_geloraAttentionUpdates_le`, `rank_geloraOffsetAttentionUpdates_le`, `geloraScaling_div_rank`, `geloraTotalRank_eq_of_monotone`), and the Corollary 3.2.1 → `geloraMinRank` parameter-bound bridge (`geloraMinRank_le_param_dim_of_submanifold`). |
| `Papers/arxiv_2412_09250/GeLoRABridge.lean` | Sections 3.2–3.3 | Canonical sequence-to-Euclidean equivalence (`seqEuclideanEquiv`), Euclidean GeLoRA parameter packing (`geloraAttentionParamDim`, `geloraPackAttentionParams`), joint $C^\infty$ smoothness of `geloraAttentionBlockMap` and `geloraEncoderBlockMap`, instantiations of Theorem 3.2 and Corollary 3.2.1 on concrete GeLoRA `MultiHeadAttention` and `TransformerEncoderLayer` blocks (`rank_bound_geloraAttentionBlock_submanifold`, `param_bound_geloraAttentionBlock_submanifold`, `rank_bound_geloraEncoderBlock_submanifold`, `param_bound_geloraEncoderBlock_submanifold`), and non-degenerate sharp witnesses (`exists_sharp_geloraAttentionBlock_bounds`, `exists_nondegenerate_geloraEncoderBlock_bounds`). |
| `Papers/arxiv_2412_09250.lean` | Umbrella | Publicly re-exports all formalization modules under `namespace Papers.arxiv_2412_09250`. |

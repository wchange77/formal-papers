# Formalization of `arXiv:2207.03384v1`: Efficient Pruning for Machine Learning Under Homomorphic Encryption

## Source & Attribution

- **Title**: *Efficient Pruning for Machine Learning Under Homomorphic Encryption*
- **Author(s)**: Ehud Aharoni, Moran Baruch, Pradip Bose, Alper Buyuktosunoglu, Nir Drucker, Subhankar Pal, Tomer Pelleg, Kanthi Sarpatwar, Hayim Shaul, Omri Soceanu, Roman Vaculin
- **Copyright**: Copyright © 2022 Ehud Aharoni, Moran Baruch, Pradip Bose, Alper Buyuktosunoglu, Nir Drucker, Subhankar Pal, Tomer Pelleg, Kanthi Sarpatwar, Hayim Shaul, Omri Soceanu, Roman Vaculin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.03384 (`arXiv:2207.03384v1`); DOI: https://doi.org/10.1007/978-3-031-51482-1_11
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the mathematical definitions, algebraic structures, algorithms, and theoretical claims of *HE-PEx: Efficient Machine Learning under Homomorphic Encryption using Pruning, Permutation and Expansion* (`arXiv:2207.03384v1`, Aharoni et al., 2022) in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

Because `arXiv:2207.03384v1` is an applied cryptography and machine learning systems paper with no numbered theorem environments, every formal mathematical claim stated in the compiled text (`main.tex`) is formalized directly—covering SIMD homomorphic encryption and rotate-and-sum, tile-tensor packing and HeLayers zero-flag sparse arithmetic, single- and multi-layer fully connected network permutations and functional/MSE equivalence, tandem odd/even alternating passes, Hamming-distance clustering bounds, the `Expand` and `Prune^pack` (`P2T`, `P4`/`P4E`) operators, neuron-pruning permutation optimality, and the `p^{mn}` uniform random pruning zero-tile law. Empirical GPU/CPU benchmark measurements on MNIST (Sections 5–6) are outside the scope of formal proof.

## Module Structure & Source Correspondence

| Module | Source sections (`main.tex`) | Key definitions and theorems |
| :--- | :--- | :--- |
| `Papers.arxiv_2207_03384.Defs` | §1 (`L225`), §3.3 (`L324-339`), §4.1 (`L418-488`), §5 (`L578-605`) | `ceilDiv`, `totalTiles`, `tileCapacity`, `tileAt`, `unpackTiles_tileAt`, `IsZeroTile`, `tileNnz`, `zeroTileCount_add_activeTileCount`, `zeroTileCount_transpose`, `applyMask`, `supportMask`, `FCNetwork`, `evalLayer`, `evalNet`, `squareAct`, `mseLoss_comp_perm` |
| `Papers.arxiv_2207_03384.HomomorphicTiles` | §3.1 (`L291-309`), §5 (`L621-628`), §6.4 (`L717-724`), §7 (`L865-866`) | `SimdHEScheme`, `SimdHEScheme.ExactCorrect`, `SimdHEScheme.ApproxCorrect`, `ExactCorrect.dec_evalPoly`, `ExactCorrect.dec_rotateAndSum_pow_two`, `cyclicShiftSimdHE_exactCorrect`, `boundedNoiseSimdHE_approxCorrect`, `tileAt_mul`, `SparseTile`, `sparseToDense_sparseBlockedTileMul`, `allocatedTileCount_sparsePack`, `sparseMatMulOpCount_denseRight` |
| `Papers.arxiv_2207_03384.Permutation` | §4.2 (`L504-528`), Fig. 4–6 (`L402-409`, `L489-502`), §5 (`L601`) | `card_matrixPermutations`, `permuteMatrix`, `evalLayer_permuteMatrix`, `matrixNnz_permuteMatrix`, `permuteNet`, `evalNet_permuteNet`, `evalNet_permuteNet_hidden`, `mseLoss_permuteNet`, `tandem_fromCols_rowPermute`, `permuteNet_odd_even_eq`, `strict_zeroTile_ascent_steps_le`, `hammingDist_rowSupport_colPermute`, `activeTilesInRowBlock_le_centroid_add_hammingDist` |
| `Papers.arxiv_2207_03384.PruningAndExpansion` | §4.1 (`L418-488`), §6.1 (`L659-677`), §6.2 (`L691-693`) | `expandMask`, `isZeroMaskTile_expandMask_iff`, `zeroMaskTileCount_expandMask`, `expandMask_dichotomy`, `expandMask_greatest_same_zeroTiles`, `sInf_loss_expandMask_le`, `prunePackMask`, `zeroMaskTileCount_prunePackMask_eq`, `p4e_zeroMaskTileCount_ge_p3e`, `tileMinAbs_le_tileAvgAbs`, `tileAvgAbs_le_tileMaxAbs`, `expandMask_eq_self_of_isTileAligned`, `neuronPrune_permute_zeroTileCount_ge`, `neuronPrune_permute_boundary_only_partial`, `multiLayer_neuronPrune_permute_zeroTileCount_ge` |
| `Papers.arxiv_2207_03384.RandomPruning` | §6.1 (`L651-653`), §6.2 (`L686-687`) | `prob_allZeroTile_eq_pow`, `probReal_allZeroTile_eq_pow`, `zeroTileProb_anti`, `zeroTileProb_strictAnti`, `probReal_isZeroTile_matrix_eq_pow`, `expected_zeroTileCount_eq`, `expected_zeroTileFraction_eq_pow`, `probReal_isZeroTile_fixedPerm_eq`, `bernoulliMatrixMeasure`, `bernoulliMatrix_expected_zeroTileFraction` |
| `Papers.arxiv_2207_03384.Witnesses` | Fig. 3 (`L397`), §3.1, §4.1, §5, §6.1–6.2 | `fig3_network_benchmark`, `autoencoder_witness`, `simdHE_exact_and_approx_witness`, `p4e_vs_p3e_strict_witness`, `p2t_tileAligned_and_metrics_witness`, `randomPruning_bernoulli_witness` |

## Upstream Libraries Reused

- `Mathlib.LinearAlgebra.Matrix.Permutation` (`Equiv.Perm.permMatrix`, `Matrix.permMatrix_mulVec`, `Matrix.vecMul_permMatrix`, `Matrix.transpose_permMatrix`, `Matrix.permMatrix_mul`)
- `Mathlib.Data.Matrix.ColumnRowPartitioned` (`Matrix.fromCols`)
- `Mathlib.InformationTheory.Hamming` (`hammingDist`, `hammingDist_eq_zero`)
- `Mathlib.Probability.Independence.Basic` (`ProbabilityTheory.iIndepFun`, `ProbabilityTheory.iIndepFun.meas_iInter`, `ProbabilityTheory.iIndepFun_pi`)
- `Mathlib.Probability.Distributions.Bernoulli` (`ProbabilityTheory.bernoulliMeasure`)
- `Mathlib.MeasureTheory.Constructions.Pi` & `Mathlib.MeasureTheory.Integral.Bochner.Basic` (`MeasureTheory.Measure.pi`, `MeasureTheory.integral_finsetSum`)
- `Mathlib.Algebra.Polynomial.Eval.Defs` (`Polynomial.eval`, `Polynomial.eval_eq_sum_range`)

## Formalization Notes

- **Targeted manuscript revision (`arXiv:2207.03384v1`)**: This formalization targets the single-file `arXiv:2207.03384v1` preprint (`main.tex`, 2022), in which single-layer row clustering uses plain Hamming distance (`main.tex:517`) and evaluation is restricted to fully connected networks with convolutional layers explicitly left to future work (`main.tex:850-856`).
- **Multi-layer permutation convention (`main.tex:523-524`)**: Each weight matrix `net.weights k` of `FCNetwork` is indexed as `(output neurons) × (input neurons)` (`Fin (dims (k + 1)) × Fin (dims k)`), matching the paper's statement that shuffling neurons in layer `B` permutes the rows of `W_{AB}` and the rows of `W_{BC}ᵀ` in tandem (`tandem_fromCols_rowPermute`).
- **SIMD HE compositionality (`main.tex:297-309`)**: Section 3.1 writes homomorphic correctness equations for fresh encryptions `Enc(M)` and `Enc(M')`, while Section 2 and Section 3.2 apply `Add`, `Mul`, and `Rot` across multi-layer encrypted circuits. `SimdHEScheme.ExactCorrect` states homomorphic correctness on arbitrary ciphertexts, deriving the paper's fresh-ciphertext equations (`ExactCorrect.dec_add_enc`, `dec_mul_enc`, `dec_rot_enc`) as direct corollaries and supporting multi-step polynomial evaluation and rotate-and-sum.
- **Boundary tiling and zero-padding (`main.tex:225, 324-339`)**: When tile dimensions `(t₁, t₂)` do not evenly divide `(M, N)`, out-of-bounds slots in `tileAt` are zero-padded. Both `unpackTiles_tileAt` and the blocked multiplication identity `tileAt_mul` (together with `sparseToDense_sparseBlockedTileMul`) hold unconditionally for arbitrary `(M, K, N)` and positive tile sizes.
- **Uniform random pruning (`main.tex:651-653, 686-687`)**: The `p^{mn}` probability law is proved for arbitrary mutually independent entry distributions with marginal zero-probability `p`, and instantiated unconditionally on the concrete product Bernoulli space `bernoulliMatrixMeasure`. Fixed-permutation distributional invariance (`probReal_isZeroTile_fixedPerm_eq`) formalizes the invariance under any data-independent permutation noted in `main.tex:687`.
- **Figure 3 caption rounding (`main.tex:397`)**: The caption of Figure 3 states `7/22 = 35%` (whereas `7/22 ≈ 31.8%`). Our concrete `fig3_network_benchmark` matches the exact rational dimensions and counts (`[6, 4, 8, 4]` neurons, `88` weights, `22` tiles of size `2 × 2`, `54/88` zero weights, `2/22` initial zero tiles, and `12/22 > 7/22` zero tiles after permutation).

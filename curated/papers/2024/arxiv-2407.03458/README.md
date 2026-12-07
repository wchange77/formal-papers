# Formalization of *Analysis of Iterative Deblurring: No Explicit Noise*

Lean 4 formalization of Sinethemba Neliswa Mamba and Pawel Danielewicz, *Analysis of Iterative Deblurring: No Explicit Noise*, `arXiv:2407.03458` (revision dated 2025-11-04). All formal statements and proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero extra axioms.

## Formalization Notes

Formal audit notes for Sinethemba Neliswa Mamba and Pawel Danielewicz, *Analysis of Iterative Deblurring: No Explicit Noise*, `arXiv:2407.03458` (revision dated `2025-11-04`, `a_draft.tex`).

### 1. Positive Definiteness of the Normal-Equation Matrix $M = T^\top T$ (`a_draft.tex:195`)

- **Source statement**: In Section 2 (`a_draft.tex:195`), following the normal equations $M \mathbf{f} = \mathbf{y}$ with $M = T^\top T$ and $\mathbf{y} = T^\top \mathbf{g}$ (Eq. (4)), the text states that *"the matrix $M$ is positive definite"*.
- **Correction**: In general, $M = T^\top T$ is positive semidefinite and is positive definite if and only if $\ker T = \{0\}$ (equivalently, all singular values $\sigma_\alpha$ of $T$ are strictly positive). For the 3-bin kernel `threeBinMatrix n` with $n \ge 3$, strict diagonal dominance forces $\ker T_3 = \{0\}$ and $M$ is positive definite. For the 5-bin kernel `fiveBinMatrix 12` studied throughout Sections 2–4, $\dim \ker T_5 = 3$ (spanned by `altVec 12`, `fiveBinQuadCosVec`, and `fiveBinQuadSinVec`), so $M = T_5^\top T_5$ has a 3-dimensional null space and is positive semidefinite rather than positive definite.
- **Formalization**:
  - Criterion: `Papers.arxiv_2407_03458.posDef_normalEqMatrix_iff_ker_eq_bot` (`Papers/arxiv_2407_03458/NormalEqAndSVD.lean`)
  - Positive witness ($n \ge 3$): `Papers.arxiv_2407_03458.posDef_normalEqMatrix_threeBinMatrix` (`Papers/arxiv_2407_03458/NormalEqAndSVD.lean`)
  - Disproof for `fiveBinMatrix 12`: `Papers.arxiv_2407_03458.not_posDef_normalEqMatrix_fiveBinMatrix_twelve` (`Papers/arxiv_2407_03458/NormalEqAndSVD.lean`)

### 2. One-Dimensional Discrete Total-Variation Divergence Normalization and Subscript Shorthand (`a_draft.tex:343–348`, Eq. (12))

- **Source statement**: Eq. (12) writes
  $$I_i^{(k)} = \frac{1}{1 - \Lambda \operatorname{div}\!\left(\frac{\nabla f_i^{(k)}}{|\nabla f_i^{(k)}|}\right)} = \begin{cases} \frac{1}{1 - \Lambda}, & \text{if } f_i^{(k)} < f_{[(i-1)\bmod n], [(i+1)\bmod n]}, \\ \frac{1}{1 + \Lambda}, & \text{if } f_i^{(k)} > f_{[(i-1)\bmod n], [(i+1)\bmod n]}, \\ 1, & \text{otherwise.} \end{cases}$$
- **Correction**: On a 1D periodic grid, the unscaled discrete divergence $\operatorname{div}(\operatorname{sgn}(\nabla f))_i = \operatorname{sgn}(f_{i+1} - f_i) - \operatorname{sgn}(f_i - f_{i-1})$ evaluates to $+2$ at a strict local minimum ($f_i < f_{i-1}$ and $f_i < f_{i+1}$), $-2$ at a strict local maximum ($f_i > f_{i-1}$ and $f_i > f_{i+1}$), and $0$ at monotone or flat points. Thus the piecewise right-hand side absorbs the factor of $2$ into $\Lambda$ (i.e., uses $\Lambda_{\mathrm{eff}} = 2\Lambda$), and the subscript shorthand $f_{[(i-1)\bmod n], [(i+1)\bmod n]}$ denotes simultaneous strict inequality against both cyclic neighbors.
- **Formalization**: `Papers.arxiv_2407_03458.tvRegFactor`, `Papers.arxiv_2407_03458.tvRegFactor_altVec_seesaw_suppression`, and the explicit inequality witness `Papers.arxiv_2407_03458.tvRegFactor_ne_unscaled_curvature_at_min` (`Papers/arxiv_2407_03458/DeblurringMethods.lean`).

### 3. Operational-Space Dimension $m = 8$ vs $\operatorname{rank}(T_5) = 9$ (`a_draft.tex:459`)

- **Source statement**: In Subsection 3.3 (`a_draft.tex:459`), when comparing truncated SVD on the 12-bin 5-pixel blurring matrix `fiveBinMatrix 12` against Landweber (whose operational space is the full row space of $T_5$), the text writes: *"The location and strength of negative intensities in the restored image are similar for $m = 8$ (identical to LW within precision) and $m = 6$"*.
- **Correction**: As established in Section 2 (`a_draft.tex:216`), `fiveBinMatrix 12` has nullity $\dim \ker T_5 = 3$ (modes $\alpha \in \{9, 10, 11\}$ in decreasing singular-value order) and $\operatorname{rank}(T_5) = 12 - 3 = 9$. Consequently, the full row space of $T_5$ corresponds to $m = 9$ (all 9 strictly positive singular values, including both degenerate $k = 5$ modes $\sigma_7 = \sigma_8 = (2\sqrt{3} - 3)/8 \approx 0.0580$), whereas $m = 8$ excludes the $\alpha = 8$ sine mode; for the symmetric $\delta$-distribution centered at pixel `5`, the $\alpha = 8$ sine projection happens to vanish ($g_8 = 0$), which is why $m = 8$ and $m = 9$ agree on that specific input despite $\operatorname{rank}(T_5) = 9$.
- **Formalization**:
  - Exact rank and nullity: `Papers.arxiv_2407_03458.fiveBinMatrix_twelve_rank` and `Papers.arxiv_2407_03458.finrank_ker_fiveBinMatrix_twelve` (`Papers/arxiv_2407_03458/NormalEqAndSVD.lean`)
  - Equivalence of `m = rank T` truncated SVD with the pseudoinverse / Landweber limit: `Papers.arxiv_2407_03458.svdDeblurVec_eq_pinv_of_rank` (`Papers/arxiv_2407_03458/DeblurringMethods.lean`) and `Papers.arxiv_2407_03458.fourPixelRamp12_exact_LW_and_SVD` (`Papers/arxiv_2407_03458/BenchmarkTests.lean`).

## Source & Attribution

- **Title**: *Analysis of Iterative Deblurring: No Explicit Noise*
- **Authors**: Sinethemba Neliswa Mamba, Pawel Danielewicz
- **Source**: `arXiv:2407.03458` (revision dated `2025-11-04`, `a_draft.tex`), <https://arxiv.org/abs/2407.03458>
- **Copyright**: Copyright (c) 2025 the author(s)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties as set forth in Section 5 of the license.
- **Adaptation notice**: This Lean 4 formalization is an AI-generated adapted work translating and formalizing the mathematical definitions, propositions, and proofs of the source paper into Lean 4. No endorsement by the original authors is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2407_03458` and are re-exported by `Papers/arxiv_2407_03458.lean`:

1. **`Papers/arxiv_2407_03458/BlurringModels.lean`** (Section 2):
   - Forward blurring conservation laws (`isProbConserving`, `sum_mulVec_of_isProbConserving`) and `[0, 1]` grayscale interval preservation (`grayscale_mem_Icc_of_mulVec`).
   - Three-bin (`threeBinMatrix`, Eq. (2)) and five-bin (`fiveBinMatrix`, Eq. (3)) cyclic point-spread matrices, entrywise nonnegativity, symmetry, cyclic bandwidth bounds (`1` and `2`), column-stochasticity for all `n ≥ 3` and `n ≥ 5`, and `12`-bin delta-spike responses (`threeBinMatrix_twelve_mulVec_pixelSpike_five`, `fiveBinMatrix_twelve_mulVec_pixelSpike_five`, Figs. 1(a) and 2(a)).
   - Difference-kernel cyclic shift (`cyclicShiftVec`) and reflection (`cyclicReflectVec`) symmetries, the eigenspace degeneracy dichotomy (`finrank_eigenspace_ge_two_of_ne`: `dim ≥ 2` whenever an eigenvector is not mapped to `±v` by all shifts and reflections), constant eigenvector `1` (`mulVec_constVec_one_of_isProbConserving`), and alternating eigenvector `altVec` (`cyclicShiftVec_one_altVec`, `threeBinMatrix_twelve_mulVec_altVec`).

2. **`Papers/arxiv_2407_03458/NormalEqAndSVD.lean`** (Section 2):
   - Normal-equation Gram matrix `normalEqMatrix T = Tᵀ * T` (Eq. (4)), spectral outer-product decomposition (`normalEqMatrix_eq_sum_vecMulVec`, Eq. (6)), and singular-vector mode expansions (`eq_sum_dotProduct_col_V`, `mulVec_eq_sum_singular_modes`, `dotProduct_col_U_mulVec_eq_mul_dotProduct_col_V`, Eq. (7)).
   - Positive-definiteness criterion `posDef_normalEqMatrix_iff_ker_eq_bot` (`(Tᵀ * T).PosDef ↔ ker T = ⊥`), positive witness `posDef_normalEqMatrix_threeBinMatrix` (`n ≥ 3`), and counterexample `not_posDef_normalEqMatrix_fiveBinMatrix_twelve` (`a_draft.tex:195`).
   - Exact Fourier modes (`centeredCosMode`, `centeredSinMode`, `fiveBinFourierEigenvalue`, `fiveBinMatrix_mulVec_centeredModes`), `3`-dimensional kernel basis (`altVec 12`, `fiveBinQuadCosVec`, `fiveBinQuadSinVec`), and full ordered orthogonal SVD `fiveBinTwelveFullSVD` of `fiveBinMatrix 12` (`isFullSVD_fiveBinTwelveFullSVD`, `fiveBinMatrix_twelve_rank` proving `rank = 9`, `finrank_ker_fiveBinMatrix_twelve` proving `dim ker = 3`, and `singularValues_fiveBinMatrix_twelve`, Figs. 2(b) and 3).

3. **`Papers/arxiv_2407_03458/DeblurringMethods.lean`** (Section 3):
   - Classical Richardson–Lucy (Eqs. (9), (10)): `rlAmp_eq_sum_of_isProbConserving`, `rlIter_nonneg_and_sum_eq`, `rlIter_zero_pinning`, and `rlIter_grayscale_mem_Icc_of_unique_consistent`.
   - 1D total-variation regularized Richardson–Lucy (Eqs. (11), (12)): `tvRegFactor`, `regRLStep`, `regRLIter`, `regRLIter_zero_param` (`Λ = 0` reduction), `regRLIter_nonneg`, `regRLIter_pos`, and `tvRegFactor_altVec_seesaw_suppression`.
   - Landweber (Eqs. (13), (14)) and Tikhonov-damped Landweber (Eq. (15), `a_draft.tex:408`): `lwStep_eq_self_iff_normalEq`, `lwIter_nullspace_persistence`, `lwIter_tendsto_pinv_of_orthogonal`, and `dampedLWIter_nullspace_suppression_and_min`.
   - Truncated SVD (Eqs. (17)–(22)): `svdTruncatedMatrix`, `svdTruncatedVector`, `svdDeblurVec`, `dotProduct_col_V_svdDeblurVec`, `isLeastSquaresSol_svdTruncatedMatrix`, `svdDeblurVec_eq_svdDeblurVec_truncated`, and `svdDeblurVec_eq_pinv_of_rank`.
   - Amplification-factor sensitivity (`a_draft.tex:496–498`): `rlAmp_mode_deriv_proportional_to_sigma` and `rlAmp_mode_deriv_eq_zero_of_ker`.

4. **`Papers/arxiv_2407_03458/BenchmarkTests.lean`** (Section 3 & Subsection 3.5):
   - Kernel span decomposition `ker_fiveBinMatrix_twelve_eq_span` and nonnegative-fiber uniqueness `unique_nonneg_of_fiveBinMatrix_twelve_mulVec_eq`.
   - `12`-bin $\delta$-distribution test (Table 1 and Fig. 4): global RL convergence `rlIter_tendsto_pixelSpike_five`, closed-form pseudoinverse `deltaLW12` (`pinv_mulVec_fiveBin_pixelSpike_five`, proving negative entries `-1 / 4` at bins `1` and `9`), and closed-form `m = 6` truncated SVD `deltaSVD6` (`svdDeblurVec_six_fiveBin_pixelSpike_five`, proving negative entries `(1 - √3) / 12` at bins `0, 10` and `-1 / 6` at bins `1, 9`).
   - `4`-pixel ramp test (Table 2 and Fig. 5): `fourPixelRamp12`, blurred profile `fiveBinMatrix_twelve_mulVec_fourPixelRamp12`, orthogonality to `ker (fiveBinMatrix 12)` (`fourPixelRamp12_mem_orthogonal_ker`), exact RL/LW/pseudoinverse/`m = 9` SVD restoration (`rlIter_tendsto_fourPixelRamp12`, `fourPixelRamp12_exact_LW_and_SVD`), and contrast with the odd `3`-pixel ramp (`threePixelRamp12_negative_pinv`, `a_draft.tex:472`).

5. **`Papers/arxiv_2407_03458/ContrastAndScaling.lean`** (Sections 4 & 5):
   - RMSE functional `imageRMSE` (`a_draft.tex:512`, Table 3) and exact blurred RMSE `imageRMSE_fiveBin_blurred_lowContrastSpike` (`√(23 / 6144) ≈ 0.061184`, matching Table 3 Fig. 7 row `g`).
   - Low-contrast interior non-uniqueness `lowContrastSpike12_interior_nonuniqueness` and reflection-symmetry invariance `rlIter_cyclicReflectVec_eq_self` (Subsection 4.1, Fig. 7).
   - Null-space initialization persistence `rlIter_init_nullspace_persistence` and `lowContrastSpike12_init_altVec_persistence` (Subsection 4.2, Fig. 9, `a_draft.tex:609`).
   - Regularization tradeoff breaking spurious alternating fixed points (`regRLStep_breaks_alt_fixed_point`) while attenuating sharp peaks (`regRLStep_biases_peak_target`, Subsection 4.3, `a_draft.tex:648–654`).
   - `48`-pixel `13`-bin cubed blurring matrix `(fiveBinMatrix 48) ^ 3` (`fiveBinMatrix_cube_isCyclicBanded_six`, `fiveBinMatrix_cube_mulVec_centeredModes`, Subsection 4.4, Fig. 10).
   - Continuous azimuthal Fourier SVD (`azimuthalFourierKernel`, `azimuthalTransferOp`, `azimuthalTransferOp_cos`, `azimuthalTransferOp_sin`, Eq. (24)) and mirror-reflection equivariance (`azimuthalTransferOp_mirror_equivariant`, Section 5).

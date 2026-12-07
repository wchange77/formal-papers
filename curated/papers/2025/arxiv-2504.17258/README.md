# Group Downsampling with Equivariant Anti-aliasing (`arXiv:2504.17258v1`)

Lean 4 formalization of Md Ashiqur Rahman and Raymond A. Yeh, *Group Downsampling with Equivariant
Anti-aliasing* (`arXiv:2504.17258v1`).

## Formalization Notes

### Statement Notes and Discrepancies (`arXiv:2504.17258v1`)

All notes below pertain strictly to compiled source text in `arXiv:2504.17258v1`
(*Group Downsampling with Equivariant Anti-aliasing* by Md Ashiqur Rahman and Raymond A. Yeh)
and are backed by machine-checked standard-Lean-axioms theorems inside
`namespace Papers.arxiv_2504_17258`.

1. **Generator selection order in Algorithm 3 (`figs/general_subsampling_alg.tex:17` vs. `src/method.tex:161`)**:
   - *Source discrepancy*: Section 4.1 (`src/method.tex:161`) specifies that for each descending
     prime factor `R_i`, the algorithm selects the compliant generator with the **maximum** order,
     consistent with the intuition of retaining as many generators as possible (`src/method.tex:136`).
     However, line 17 of Algorithm 3 (`figs/general_subsampling_alg.tex:17`) tests `O[j] < O[index]`, which selects a compliant
     generator of **minimum** order instead.
   - *Formal witness and resolution*: Both variants are formalized in
     `Papers/arxiv_2504_17258/CayleySubsampling.lean` as `generalSubsampleMax` and
     `generalSubsampleMin`, and both satisfy proper-subgroup soundness
     (`generalSubsampleMax_some_subgroup_lt` and `generalSubsampleMin_some_subgroup_lt`). On
     `DihedralGroup 4` (`D_8`) with generator list `[sr 0, r 1]` and subsampling factor `R = 2`,
     `Papers.arxiv_2504_17258.dihedral4_generalSubsampleMax_vs_Min` (`GroupExamples.lean`)
     proves that `generalSubsampleMax` produces the subgroup `D_4` (`order 4` generator `r 1`),
     whereas `generalSubsampleMin` produces the cyclic rotation subgroup `C_4` (`order 2` generator
     `sr 0`), and `Hmax ≠ Hmin`.

2. **Real cyclic Fourier basis normalization and Nyquist scaling on `N ≡ 0 (mod 4)` (`src/method.tex:281-286`)**:
   - *Source discrepancy (basis normalization)*: `src/method.tex:281` writes the real Fourier cosine
     and sine modes on `C_N` as `(1/√N) cos(2πkn/N)` and `(1/√N) sin(2πkn/N)` for
     `1 ≤ k ≤ ⌊(N - 1)/2⌋`. For a real orthonormal basis on `C_N`, these pairs require the
     coefficient `√(2/N)` rather than `1/√N` (while only the constant mode and, when `N` is even,
     the Nyquist cosine mode `(1/√N) cos(πn)` carry `1/√N`). On `C_4`,
     `Papers.arxiv_2504_17258.cyclicRealUnnormCos_norm_sq` and
     `Papers.arxiv_2504_17258.cyclicRealUnnormCos_norm_sq_ne_one` (`CyclicBandlimited.lean`)
     prove that the squared `ℓ²`-norm of `(1/√4) cos(2πn/4)` equals `1/2 ≠ 1`.
   - *Source discrepancy (Nyquist scaling in `ℳ`)*: With orthonormal real Fourier columns
     (`cyclicRealInvFft`), `src/method.tex:284-286` states uniformly for every even `N` that the
     spectral transfer matrix is `ℳ = √2 [I_{N/2}; 0_{N/2}]`. This holds for the unitary complex DFT
     for every `M ≥ 1` (`isPerfectSubsamplingMap_cyclicLowpassMap`,
     `cyclic_bandlimited_perfect_reconstruction`) and for the real Fourier basis when `N ≡ 2 (mod 4)`
     (proved for `N = 6` in `isPerfectSubsamplingMap_cyclicLowpassMap_real_6` and
     `cyclicRealInvFft_6_reconstruction`), where `N/2` is odd and no Nyquist mode appears in
     `C_{N/2}`. When `N ≡ 0 (mod 4)`, however, the last column of `ℱ_{C_{N/2},ℝ}⁻¹` is the Nyquist
     mode normalized by `1/√(N/2)`, whereas column `N/2 - 1` of `ℱ_{C_N,ℝ}⁻¹` is normalized by
     `√(2/N)` on the even coset (already matching `1/√(N/2)` with factor `1`, not `√2`). On
     `N = 4`, `Papers.arxiv_2504_17258.cyclicRealFour_naive_M_ne` proves
     `ℱ_{C_2,ℝ}⁻¹ ≠ 𝒮 * (ℱ_{C_4,ℝ}⁻¹ * (√2 [I_2; 0_2]))`, and
     `Papers.arxiv_2504_17258.cyclicRealFourRepairedMap` (with `√2` at `(0, 0)` and `1` at
     `(1, 1)`) repairs Eq. (9), recovering both `fourierBandProj_cyclicRealFourRepairedMap` and
     `cyclicRealInvFft_4_repaired_reconstruction`.

3. **Peter–Weyl inverse Fourier adjoint factor in the proof of Claim 2 (`src/supp.tex:289` vs. `src/prelim.tex:54,59` and `src/supp.tex:100,104`)**:
   - *Source discrepancy*: Under the paper's stated normalization
     `f̂(φ_i^{mn}) = (1/|G|) ∑_{g ∈ G} √(d_{φ_i}) f(g) conj(φ_i^{mn}(g))` (`src/prelim.tex:54`,
     `src/supp.tex:100`) and `f(g) = ∑ f̂(φ_i^{mn}) √(d_{φ_i}) φ_i^{mn}(g)` (`src/prelim.tex:59`,
     `src/supp.tex:104`), the columns of `ℱ_G⁻¹` satisfy `(ℱ_G⁻¹)ᴴ = |G| • ℱ_G`
     (`conjTranspose_invFourierMatrix` in `FourierSampling.lean`) rather than `(ℱ_G⁻¹)ᴴ = ℱ_G` as
     invoked at `src/supp.tex:289`. On `G = Multiplicative (ZMod 2)`,
     `Papers.arxiv_2504_17258.invFourierMatrix_conjTranspose_ne_fourierMatrix_zmod2`
     (`CyclicBandlimited.lean`) proves `(invFourierMatrix G)ᴴ ≠ fourierMatrix G`.
   - *Resolution*: Because the scaling scalar `c = |G| ≠ 0` cancels in
     `((c • (Mᴴ * M))⁻¹ * (c • Mᴴ))`, Claim 2's theorem statement and proof step remain valid
     under the stated normalization. `FourierSampling.lean` proves the general matrix lemmas
     (`signalBandProj_eq_conj_fourierBandProj`, `mul_signalBandProj_mul_of_conjTranspose`,
     `perfect_reconstruction_of_mem_eigenspace`) for any `c ≠ 0` satisfying `FG_invᴴ = c • FG`,
     and derives `subgroup_sampling_theorem` directly with `c = |G|`.

## Source & Attribution

- **Title**: *Group Downsampling with Equivariant Anti-aliasing*
- **Author(s)**: Md Ashiqur Rahman, Raymond A. Yeh
- **Copyright**: Copyright © 2025 Md Ashiqur Rahman, Raymond A. Yeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.17258 (`arXiv:2504.17258v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean declarations live inside `namespace Papers.arxiv_2504_17258` and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
extra axioms. All mathematical definitions, lemmas, claims, algorithms, concrete examples, and
equational constructions in Sections 3–4 and Appendices A.1 and A.3–A.5 of `arXiv:2504.17258v1`
are formalized; three minor statement/normalization discrepancies found during formalization are
documented with concrete counterexample witnesses and repairs in `## Formalization Notes`.

Empirical CNN training runs, SLSQP numerical optimizations, and plotted benchmark metrics
(`src/exp.tex`, Appendices A.2 and A.6–A.7) are outside the scope of theorem proving, although the
underlying mathematical objects (`antiAliasingObjective`, `liftingConv`, `groupConv`,
`fiberAntiAlias`, and `equivarianceError`) are formalized and proved equivariant or nonnegative.

## Module Map

- **`Papers/arxiv_2504_17258.lean`**: Umbrella module re-exporting all formalization leaves.
- **`Papers/arxiv_2504_17258/CayleySubsampling.lean`**:
  - Generating sets, minimal generating sets, and non-redundant powers (`IsGeneratingSet`,
    `IsMinimalGeneratingSet`, `IsNonRedundantPower`; `src/prelim.tex:37`).
  - Cayley digraph arc modification and BFS reachability (`subsampledCayleyDigraph`,
    `subsampledCayleyDigraph_eq_arcMod`, `uniformSubsampleSet`, `cayleyBfsReachable`,
    `mem_cayleyBfsReachable_iff`; Algorithm 1, `figs/alg_fig.tex`).
  - Lemma 1 (`mem_uniformSubsampleSet_iff_mem_submonoid`, `src/method.tex:81-85`), Lemma 2
    (`inv_mem_uniformSubsampleSet_of_mem_subsampledGenSet`, `src/method.tex:95-97`), and Claim 1
    (`uniformSubsampleSubgroup_lt_top`, `uniformSubsampleSubgroup_lt_closure`,
    `src/method.tex:111-113`, `src/supp.tex:196-276`).
  - Algorithm 2 (`checkCompliance`, `checkCompliance_eq_true_iff`,
    `uniformSubsampleSubgroup_lt_top_of_checkCompliance`; `figs/compilance_check.tex`) and
    Algorithm 3 (`factorizeDesc`, `generalSubsampleMax`, `generalSubsampleMin`,
    `generalSubsampleMax_some_subgroup_lt`; `figs/general_subsampling_alg.tex`, `src/method.tex:161`).
  - Cyclic compliance/non-compliance witnesses (`exists_cyclic_subsampling_witnesses`).
- **`Papers/arxiv_2504_17258/FourierSampling.lean`**:
  - Left regular representation `regularRep` (`src/method.tex:16`), Peter–Weyl Fourier matrices
    `invFourierMatrix` and `fourierMatrix` (`src/prelim.tex:53-60`, `src/supp.tex:99-105`),
    inversion and cardinality identities (`fourierMatrix_mul_invFourierMatrix`,
    `invFourierMatrix_mul_fourierMatrix`, `card_irrepIndex_eq_card`), and Fourier-domain regular
    representation block equivariance (`fourierBlock_regularRep`, `src/supp.tex:109`).
  - Subgroup restriction matrix `subsamplingMatrix`, spectral transfer maps
    `IsPerfectSubsamplingMap` (`exists_isPerfectSubsamplingMap`), bandlimited basis and
    interpolation matrices (`bandlimitedBasis`, `interpMatrix`), and orthogonal projectors
    `fourierBandProj` and `signalBandProj`.
  - Claim 2 / Subgroup Sampling Theorem in general matrix form (`signalBandProj_eq_conj_fourierBandProj`,
    `perfect_reconstruction_of_signalBandProj`, `perfect_reconstruction_of_mem_eigenspace`) and
    group-level specializations (`subgroup_sampling_theorem`, `subgroup_sampling_theorem_real`,
    `subgroup_sampling_theorem_real_re`; `src/method.tex:249-253`, `src/supp.tex:278-308`).
- **`Papers/arxiv_2504_17258/GroupExamples.lean`**:
  - Sequence subsampling `seqSubsample` (`src/prelim.tex:10-15`) and the period-4 cyclic group
    example (`cyclic4_subsample_eq`, `cyclic4_subsample_card`, `cyclic4_subsample_matches_seqSubsample`;
    `src/method.tex:51-76`, `images/cyclic{1,2,3}_test.pdf`).
  - Order-8 dihedral group `DihedralGroup 4` (`D_8`) subsampling along `sr 0` (`C_4`) and `r 1`
    (`D_4`) (`dihedral4_gen_minimal`, `dihedral4_subsample_sr_summary`,
    `dihedral4_subsample_r_summary`, `claim1_nonvacuous_dihedral4`; `src/method.tex:137-153`,
    `images/D8_C4_test.pdf`, `images/D8_D4_test.pdf`, `src/supp.tex:329-338`, `figs/claim1_exp.pdf`).
  - Naive factor-2 subsampling counterexample on `DihedralGroup 3` (`D_6`)
    (`dihedral3_naive_subset_not_subgroup`; `src/supp.tex:136-148`).
  - Order-comparison divergence witness between Algorithm 3 text (`generalSubsampleMax`) and
    pseudocode (`generalSubsampleMin`) (`dihedral4_generalSubsampleMax_vs_Min`).
- **`Papers/arxiv_2504_17258/CyclicBandlimited.lean`**:
  - Complex unitary cyclic DFT (`cyclicDftMatrix`, `cyclicInvDftMatrix`,
    `cyclicDftMatrix_mul_inv`, `cyclicInvDftMatrix_mul`), low-pass spectral map
    `cyclicLowpassMap`, bandlimited projector `fourierBandProj_cyclicLowpassMap`, and perfect
    reconstruction `cyclic_bandlimited_perfect_reconstruction` (`exp:bandlimitedness`,
    `src/method.tex:279-313`).
  - Orthonormal real Fourier bases (`cyclicRealInvFft`, `cyclicRealInvFft_{2,3,4,6}_orth`),
    `N = 6` real reconstruction (`cyclicRealInvFft_6_reconstruction`), formalization note witnesses on `C_4`
    (`cyclicRealUnnormCos_norm_sq_ne_one`, `cyclicRealFour_naive_M_ne`), repaired map
    `cyclicRealFourRepairedMap`, Peter–Weyl adjoint separation on `C_2`
    (`invFourierMatrix_conjTranspose_ne_fourierMatrix_zmod2`), and a non-constant bandlimited
    witness on `C_4` (`exists_nonvacuous_subgroup_sampling_witness`).
- **`Papers/arxiv_2504_17258/EquivariantAntiAliasing.lean`**:
  - Signal-domain vs. spectral equivariance (`IsMatrixEquivariant`, `regularMatrix`,
    `fourierRegularMatrix`, `isMatrixEquivariant_signalBandProj_iff_fourierBandProj`; Eq. (12),
    `src/method.tex:357-362`).
  - Row-major vectorization `vecRow`, Kronecker conjugation `tensorConjRep`, Reynolds operator
    identification with `Representation.averageMap` on `Representation.linHom`
    (`reynoldsLinearOp`, `reynoldsTensorMatrix`, `isMatrixEquivariant_iff_reynoldsTensorMatrix_mulVec`,
    `equivarianceObjective_eq_zero_iff`; `src/method.tex:371-384`, `src/supp.tex:118-134`).
  - Cayley graph Laplacian smoothness (`cayleySimpleGraph`, `cayleyLaplacian`,
    `cayleyLaplacian_quadratic_nonneg`, `conjTranspose_mul_cayleyLaplacian_mul_diag_eq`,
    `smoothSelectionObjective`, `antiAliasingObjective`, `exists_feasible_antiAliasingMap`,
    `equivarianceObjective_fourierBandProj_top_eq_zero`; `src/method.tex:347-354,387-399`).
  - Semidirect product lifting convolution `liftingConv`, group convolution `groupConv`, fiberwise
    anti-aliasing `fiberAntiAlias` (`liftingConv_equivariant`, `groupConv_equivariant`,
    `fiberAntiAlias_semidirect_equivariant`; `src/supp.tex:357-425`), and empirical equivariance
    error (`equivarianceError`, `equivarianceError_eq_zero_iff`; `src/exp.tex:45-47`).

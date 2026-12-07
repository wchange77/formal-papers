# Approximation Theory for 1-Lipschitz ResNets

Lean 4 formalization of Davide Murari, Takashi Furuya, and Carola-Bibiane Schönlieb, *Approximation theory for 1-Lipschitz ResNets* (`arXiv:2505.12003v2`, 2025).

## Source & Attribution

- **Title**: *Approximation theory for 1-Lipschitz ResNets*
- **Author(s)**: Davide Murari, Takashi Furuya, Carola-Bibiane Schönlieb
- **Copyright**: Copyright © 2025 Davide Murari, Takashi Furuya, Carola-Bibiane Schönlieb (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.12003 (`arXiv:2505.12003v2`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Scope**: Formalizes all definitions, lemmas, propositions, and theorems across Sections 2–5 and Appendices A–E of `arXiv:2505.12003v2`.
- **Axioms**: Every theorem and lemma is proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Namespace**: All declarations live inside `namespace Papers.arxiv_2505_12003` and are re-exported by `Papers/arxiv_2505_12003.lean`.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2505_12003`) |
| --- | --- | --- |
| Section 2, Definition 2.1 (1-Lipschitz classes & universal approximation) | `Papers/arxiv_2505_12003/Basic.lean` | `lipschitzUnitSet`, `lipschitzUnitVecSet`, `HasUniversalApprox`, `hasUniversalApprox_iff_sSup_lt` |
| Section 2, Definitions 2.2–2.3 & Theorem 2.1 (Stone–Weierstrass for 1-Lipschitz lattices) | `Papers/arxiv_2505_12003/Basic.lean` | `IsFunctionLattice`, `SeparatesPairs1Lip`, `restricted_stone_weierstrass` |
| Section 2, Proposition 2.1 & Lemma 2.1 (Negative-gradient-flow residual steps $\mathcal{E}_{h,\sigma}$) | `Papers/arxiv_2505_12003/Basic.lean` | `gradFlowStep`, `gradFlowLayerSet`, `lipschitzWith_gradFlowStep`, `gradFlowLayerSet_subset_lipschitzWith`, `mem_gradFlowLayerSet_id`, `mem_gradFlowLayerSet_of_isHermitian` |
| Section 3, Unbounded-width 1-Lipschitz ResNets $\mathcal{G}_{d,\sigma}(\mathcal{X},\mathbb{R})$ | `Papers/arxiv_2505_12003/UnboundedWidth.lean` | `affineLift`, `composeLayers`, `lipschitzWith_composeLayers`, `padLayers`, `evalUnboundedResNet`, `unboundedResNetSet` |
| Section 3.1 & Appendix A.1, Lemmas 3.1–3.3 & Theorem 3.1 (Lattice universal approximation) | `Papers/arxiv_2505_12003/UnboundedWidth.lean` | `unboundedResNetSet_separatesPairs`, `blockDiagMatrix`, `l2_opNorm_blockDiag_le`, `unboundedResNetSet_parallel_pair`, `unboundedResNetSet_isFunctionLattice`, `unboundedResNetSet_universalApprox` |
| Section 3.2, Lemma 3.4, Proposition 3.1 & Theorem 3.2 (Piecewise affine 1-Lipschitz realization) | `Papers/arxiv_2505_12003/PiecewiseAffine.lean` | `IsPiecewiseAffine`, `exists_max_min_affine_repr`, `coordMax_mem_unboundedResNetSet`, `coordMin_mem_unboundedResNetSet`, `mem_unboundedResNetSet_of_isPiecewiseAffine` |
| Section 3.2 & Appendix A.2, Lemma 3.5 & Lemma A.3 (Density of piecewise affine 1-Lipschitz functions) | `Papers/arxiv_2505_12003/PiecewiseAffine.lean` | `piecewiseAffine1LipSet`, `piecewiseAffine1Lip_universalApprox`, `piecewiseAffine1Lip_universalApprox_of_simplexCover`, `unboundedResNetSet_universalApprox_via_pwl` |
| Section 4 & Appendix B, Lemmas B.1–B.2 & Lemmas 4.1–4.2 (Block-constrained fixed-width ResNets $\widetilde{\mathcal{G}}_{d,\sigma,h_0+3}$) | `Papers/arxiv_2505_12003/FixedWidth.lean` | `BlockLinearConstrained`, `BlockAffineConstrained`, `BlockLiftLinearConstrained`, `BlockLiftAffineConstrained`, `BlockLip1MapSet`, `blockAffine_maps_blockLip1`, `l1Proj_lipschitzWith_of_blockLip1`, `extendedGradFlowLayerSet`, `extendedGradFlowLayerSet_subset`, `fixedWidthResNetSet`, `fixedWidthResNetSet_lipschitzWith` |
| Section 4 & Appendix C, Proposition 4.1, Theorem 4.2 & Theorem 4.1 (Fixed-width universal approximation at width $d+3$) | `Papers/arxiv_2505_12003/FixedWidthApprox.lean` | `maxAffine_mem_fixedWidthResNetSet`, `minAffine_mem_fixedWidthResNetSet`, `mem_fixedWidthResNetSet_of_isPiecewiseAffine`, `fixedWidthResNetSet_universalApprox` |
| Section 5 & Appendix D, Eqs. (D.2) & (D.5) ($\mathrm{GroupSort}(\cdot; g)$ activation and 1-Lipschitz/residual properties) | `Papers/arxiv_2505_12003/GroupSort.lean` | `sortDescVec`, `groupSort`, `lipschitzWith_groupSort`, `groupSort2_three_eq`, `groupSort3_eq_comp_gradFlowStep` |
| Section 5 & Appendix D, Lemmas D.1–D.2 ($\overline{\mathcal{E}}_{h_0,k,\sigma}$ and $\overline{\mathcal{G}}_{d,\sigma,h_0+k}$) | `Papers/arxiv_2505_12003/Extensions.lean` | `groupSortGradFlowLayerSet`, `groupSortFixedWidthResNetSet`, `groupSortFixedWidthResNetSet_lipschitzWith`, `groupSortFixedWidthResNetSet_universalApprox` |
| Section 5 & Appendix E, Lemma 5.1 & Lemma E.1 (Multivalued 1-Lipschitz ResNets $\mathcal{G}_{c,d,\sigma}(\mathcal{X},\mathbb{R}^c)$) | `Papers/arxiv_2505_12003/Extensions.lean` | `matrixTwoInfNorm`, `multivaluedResNetSet`, `multivaluedResNetSet_universalApprox` |
| Concrete intended-domain witnesses ($[0,1]^2 \subset \mathbb{R}^2$) | `Papers/arxiv_2505_12003/Extensions.lean` | `unitSquare2`, `targetMax2`, `isCompact_unitSquare2`, `targetMax2_mem_lipschitzUnitSet`, `targetMax2_mem_fixedWidthResNetSet`, `targetMax2_mem_groupSortFixedWidthResNetSet` |

## Formalization Notes

The Lean 4 formalization follows the mathematical statements of `arXiv:2505.12003v2` closely while making several standard implicit conventions explicit for type-theoretic clarity:

- **Non-empty index conventions (Propositions 3.1 and 4.1)**: In the manuscript, $\mathbb{N}$ denotes positive integers where non-empty maxima/minima are taken. In Lean (`ℕ` includes `0`), `coordMax_mem_unboundedResNetSet`, `coordMin_mem_unboundedResNetSet`, `maxAffine_mem_fixedWidthResNetSet`, and `minAffine_mem_fixedWidthResNetSet` parameterize the index sizes as `d + 1` and `n + 1` so that coordinate and affine-piece finsets are non-empty, and are stated over arbitrary subsets `X` (generalizing $\mathbb{R}^{d+1}$ and $\mathbb{R}^d$).
- **Fixed-width parameterizations (Lemma 4.2 / C.2 and Lemmas D.1–D.2)**: The width bound $h \ge 3$ in Lemma 4.2 (`fixedWidthResNetSet_lipschitzWith`) is parameterized as $h = h_0 + 3$ with `h₀ : ℕ`. Likewise, Lemma D.1 (`groupSortFixedWidthResNetSet_lipschitzWith`) is universally quantified over `h₀, k : ℕ` ($h = h_0 + k$), covering every $k$-slice of the paper's union, and Lemma D.2 (`groupSortFixedWidthResNetSet_universalApprox`) proves universal approximation on the $k = 3, h_0 = d$ slice ($h = d + 3$), which implies the union statement.
- **Output dimension positivity (Lemma 5.1 / E.1)**: `multivaluedResNetSet_universalApprox` includes the explicit hypothesis `0 < c`, which is implicit in the paper's constraint $\|P\|_{2,\infty} = \max_{1 \le i \le c} \|e_i^\top P\|_2 = 1$ over a non-empty set of rows.
- **Zero-weight step-size formulation (Proposition 2.1)**: In `lipschitzWith_gradFlowStep`, the step-size bound $0 \le \tau \le 2 / \|W\|_2^2$ is written as `0 ≤ τ` and `τ * ‖W‖ ^ 2 ≤ 2`, avoiding division by zero when $W = 0$.
- **Lemma 3.4 and Section 3.2 Remark**: `exists_max_min_affine_repr` in `PiecewiseAffine.lean` combines the max-min affine representation of Lemma 3.4 with the immediately following Section 3.2 Remark, assuming `LipschitzWith 1 f` to derive the slope bound `‖a i j‖ ≤ 1` directly for Theorems 3.2 and 4.2.
- **Appendix A.2 gluing lemma (Lemma 3.5 / A.3)**: `piecewiseAffine1Lip_universalApprox` proves the universal approximation property of piecewise affine 1-Lipschitz functions for arbitrary compact sets $\mathcal{X} \subset \mathbb{R}^d$ via the Restricted Stone–Weierstrass theorem, while `piecewiseAffine1Lip_universalApprox_of_simplexCover` additionally formalizes the Appendix A.2 closed-cell gluing argument for compact convex domains covered by convex cells/simplices.
- **Mild domain generalizations**: Theorem 2.1 (`restricted_stone_weierstrass`) is proved for an arbitrary `[MetricSpace X]`, and Theorem 3.1 (`unboundedResNetSet_universalApprox`, `unboundedResNetSet_universalApprox_via_pwl`) holds for all `d : ℕ` and all compact sets $\mathcal{X} \subset \mathbb{R}^d$, including the degenerate case $|\mathcal{X}| \le 1$.

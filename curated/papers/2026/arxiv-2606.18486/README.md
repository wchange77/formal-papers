# Rendering Separoid Information: Rate--Distortion Reconstruction of Convex Apartness Scenes

Lean 4 formalization of the mathematical definitions, propositions, and information-theoretic and
convex-geometric results in *Rendering Separoid Information: Rate--Distortion Reconstruction of
Convex Apartness Scenes* (`arXiv:2606.18486v1`).

## Formalization Notes

Formalization notes for Faruk Alpay and Baris Basaran, *Rendering Separoid Information:
Rate--Distortion Reconstruction of Convex Apartness Scenes* (`arXiv:2606.18486v1`).

None.

## Source & Attribution

- **Title**: *Rendering Separoid Information: Rate--Distortion Reconstruction of Convex Apartness Scenes*
- **Author(s)**: Faruk Alpay, Baris Basaran
- **Copyright**: Copyright © 2026 Faruk Alpay, Baris Basaran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.18486 (`arXiv:2606.18486v1`); arXiv cs.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2606_18486` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical content (Sections 3–9)**:
  - Combinatorics of disjoint non-empty site pairs (`3 ^ n + 1 - 2 ^ (n + 1)` ordered and
    `(3 ^ n + 1 - 2 ^ (n + 1)) / 2` unordered pairs, plus Table 1 sizes for `n ∈ {5, 6, 7}`),
    finite separoids (`ApartnessTable`), convex-hull apartness realization (`sceneApartnessTable`),
    maximal separations, minimal Radon partitions, antichain properties, and **Proposition 1**
    (`prop:skeleton`: the certificate skeleton uniquely determines the full apartness table).
  - Consequence cones (`Down(A, B)`, `Up(A, B)`), exact consequence weights
    `w_M = (2^|A| - 1)(2^|B| - 1)` and `w_P = 3^(n - |A| - |B|)`, Hamming distortion `d_H`,
    certificate-aware distortion `d_sep`, identity of indiscernibles (`d_sep(Σ₁, Σ₂) = 0 ↔ Σ₁ = Σ₂`),
    and the consequence-dominance bound `d_H(Σ₁, Σ₂) ≤ d_sep(Σ₁, Σ₂)`.
  - Polytope scenes on `ConvexBody`, support functions, group support functions, signed separation
    margins `s_{A,B}(u) = -h_A(u) - h_B(-u)`, orthographic shadows, soundness (zero false
    separations), hyperplane-separation completeness, and barycentric Radon witness equivalence.
  - Log-sum-exp soft max margin `Δ_{A,B}(τ)`, sandwich inequalities and `τ → 0⁺` convergence to
    `max_ℓ s_{A,B}(u_ℓ)`, softmax direction distribution and directional entropy bounds,
    geometric rate `R(V)`, separation and certificate losses, viewpoint robustness `R_view(V)`,
    graphics regularity `G(V)`, and the combined objective `J`.
  - Variational mutual-information lower bound, normalized information score `IS ∈ [0, 1]`,
    pipeline data-processing inequality `I(Σ; Σ̂) ≤ I(Σ; Y) ≤ I(Σ; V) ≤ H(Σ)`, binary Fano
    error floor, monotonicity and submodularity of viewpoint coverage with the `(1 - 1/e)` greedy
    approximation guarantee, and planar `S¹` witnessing-arc covering via `⌈1 / γ⌉` equispaced views.
- **Outside formalization scope**: empirical neural-network decoder training, Adam optimization
  trajectories, and synthetic rendering experiments reported in Section 9.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2606_18486/Separoid.lean` | Section 3 (`sec:source`) | `disjointPairs`, `card_disjointPairs`, `unorderedDisjointPairs`, `table_one_sizes`, `ApartnessTable`, `sceneApartnessTable`, `maximalSeparations`, `minimalRadonPartitions`, `bit_eq_true_iff_exists_maximalSeparation`, `bit_eq_false_iff_exists_minimalRadon`, `eq_of_skeleton_eq`, `exists_planar_radon_scene_with_skeleton` |
| `Papers/arxiv_2606_18486/Distortion.lean` | Section 5 (`sec:distortion`) | `downSet`, `upSet`, `downWeight`, `upWeight`, `card_downSet`, `card_upSet`, `hammingDistortion`, `certificateDistortion`, `certificateDistortion_eq_zero_iff`, `hammingDistortion_le_certificateDistortion` |
| `Papers/arxiv_2606_18486/SupportChannel.lean` | Sections 4, 7, 8 | `PolytopeScene`, `siteBody`, `siteSupport`, `siteSupport_eq_sup'`, `mem_siteBody_iff_forall_inner_le`, `groupSupport`, `signedMargin`, `orthographicShadow`, `disjoint_convexHull_of_signedMargin_pos`, `exists_unit_signedMargin_pos_of_disjoint`, `not_disjoint_convexHull_iff_exists_barycentric_witness` |
| `Papers/arxiv_2606_18486/RateDistortionObjective.lean` | Sections 6 & 7 | `softMaxMargin`, `finset_sup'_le_softMaxMargin`, `softMaxMargin_le_finset_sup'_add`, `tendsto_softMaxMargin_zero`, `directionDistribution`, `directionalEntropy`, `coordinateRate`, `geometryRate`, `separationLoss`, `certificateLoss`, `viewpointRobustness`, `graphicsRegularity`, `fullObjective` |
| `Papers/arxiv_2606_18486/ChannelAndViewpoints.lean` | Sections 4, 8, 9 | `variational_mutualInfoRV_le`, `normalizedInfoScore`, `pipeline_data_processing`, `binary_apartness_bit_fano`, `viewCoverage`, `isSubmodular_viewCoverageCount`, `greedy_viewCoverage_approx`, `equispaced_views_cover_arcs`, `equispaced_planarDirs_cover_arcs` |
| `Papers/arxiv_2606_18486.lean` | Umbrella | Re-exports all five leaf modules above |

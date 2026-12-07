# Computing Enclosing Depth (`arXiv:2402.12371v1`)

Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Bernd Gärtner, Fatime Rasiti, and Patrick Schnider, *"Computing Enclosing Depth"* (`arXiv:2402.12371v1`).

## Source & Attribution

- **Title**: *Computing Enclosing Depth*
- **Author(s)**: Bernd Gärtner, Fatime Rasiti, Patrick Schnider
- **Copyright**: Copyright © 2024 Bernd Gärtner, Fatime Rasiti, Patrick Schnider (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.12371v1 (`arXiv:2402.12371v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Layout

All declarations live in `namespace Papers.arxiv_2402_12371` and are re-exported by `Papers/arxiv_2402_12371.lean`. The formalization covers all 15 numbered definitions, lemmas, and theorems in `main.tex` (with verified counterexamples and sharp repairs for three statement discrepancies in Section 3; see `## Formalization Notes` below). Both algorithms are formalized in `Cslib.Algorithms.Lean.TimeM ℕ ℕ`, reusing `Cslib.Query.mergeSort` and `Cslib.Query.lowerBoundQ` (`CslibFrontier.Algorithms.Lean.Query.BinarySearch`) for exact correctness and verified asymptotic runtimes ($O(n \log n)$ in $\mathbb{R}^2$ and $O(n^{d^2})$ in constant dimension $d$).

- `Papers/arxiv_2402_12371/Defs.lean`: Depth measures, `k`-enclosing families, enclosing depth `enclosingDepth`, `ClosedHalfspace`, `HalfspacesInGeneralPosition`, `BoundaryContainsPoints`, and affine general position via `PaperLib.Topology.Dimension.GeneralPosition` (`EuclideanSpace.InGeneralPosition`) and `PaperLib.Geometry.Euclidean.CrescentConfiguration` (`EuclideanSpace.InAffineGeneralPosition`).
- `Papers/arxiv_2402_12371/PlanarGeometry.lean`: Central projection onto the unit circle (Lemma 1), 2D signed-area orientation criteria, polar angles, and counter-clockwise angular distance.
- `Papers/arxiv_2402_12371/PlanarIntervals.lean`: Cyclic intervals `[s_a, s_b]` (Lemma 2), opposite neighbors `s^(r)` and `s^(ℓ)`, and extremal enclosing intervals (Lemma 3).
- `Papers/arxiv_2402_12371/PlanarAlgorithm.lean`: Planar $O(n \log n)$ algorithm `planarEnclosingDepthAlg` (Theorem 4).
- `Papers/arxiv_2402_12371/HigherDimHalfspaces.lean`: Dual-cone characterization of `⋂_i H_i = {q}`, Lemma 7, counterexamples to the literal statements of Lemmas 5, 8, and 9, and sharp repairs of Lemmas 8 and 9.
- `Papers/arxiv_2402_12371/HigherDimSeparation.lean`: Convex-hull stability of enclosing families and sharp repair of Lemma 5.
- `Papers/arxiv_2402_12371/HigherDimRotation.lean`: Unconditional cyclic-invariant proof of Lemma 10, Lemma 11, and Lemma 6.
- `Papers/arxiv_2402_12371/HigherDimAlgorithm.lean`: Candidate halfspace family `ℋ` and general-dimensional $O(n^{d^2})$ algorithm `higherDimEnclosingDepthAlg` (Theorem 12).
- `Papers/arxiv_2402_12371/Witnesses.lean`: Concrete non-degenerate joint-hypothesis witnesses in $\mathbb{R}^2$ (6 points, `enclosingDepth = 2`) and $\mathbb{R}^3$ (4 points, `enclosingDepth = 1`).

## Theorem Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2402_12371` | Status |
| :--- | :--- | :--- |
| Definition 1 (Depth measure, L79–81) | `DepthMeasure`, `enclosingDepthMeasure` | Faithful |
| Definition 2 (`k`-enclosing, L92–99) | `Encloses`, `KEncloses`, `SetKEncloses`, `exists_kEncloses_iff_exists_setKEncloses` | Faithful |
| Definition 3 (Enclosing depth, L101–103) | `enclosingDepth`, `le_enclosingDepth_iff`, `enclosingDepth_eq_iff` | Faithful |
| Lemma 1 (`lem:circle`, L121–127) | `centralProject`, `mem_convexHull_triple_iff_centralProject`, `lem_circle`, `enclosingDepth_centralProject` | Faithful |
| Lemma 2 (`lem:intervals`, L143–149) | `cyclicIdxSet`, `cyclicInterval`, `origin_mem_convexHull_of_endpoint_intervals` | Faithful |
| Lemma 3 (`lem:nbs`, L160–169) | `oppRight`, `oppLeft`, `encloses_opposite_neighbors` | Faithful |
| Theorem 4 (Planar $O(n \log n)$ algorithm, L179–191) | `planarEnclosingDepthAlg`, `planarEnclosingDepthAlg_correct`, `planarEnclosingDepthAlg_time`, `planarEnclosingDepthAlg_time_le_mul_log` | Faithful |
| Lemma 5 (`lem:halfspaces`, L197–201) | `lem_halfspaces_counterexample`, `exists_separating_halfspaces` | Clarified & repaired (see notes) |
| Lemma 6 (`lem:halfspaces_strong`, L206–210) | `encloses_iff_exists_boundary_halfspaces` | Faithful |
| Lemma 7 (`lem:union_vs_intersection`, L217–219) | `iUnion_halfspaces_eq_univ_iff_iInter_eq_singleton` | Faithful |
| Lemma 8 (`lem:reformulation`, L223–232) | `lem_reformulation_counterexample`, `halfspaces_reformulation` | Clarified & repaired (see notes) |
| Lemma 9 (`lem:trivial_intersection`, L236–242) | `lem_trivial_intersection_counterexample`, `iInter_halfspaces_eq_singleton_of_simplex` | Clarified & repaired (see notes) |
| Lemma 10 (`lem:rotation`, L246–254) | `exists_rotated_halfspaces` | Faithful |
| Lemma 11 (`lem:simplex_enclosing`, L258–264) | `encloses_of_iInter_halfspaces_eq_singleton` | Faithful |
| Theorem 12 (Higher-dim $O(n^{d^2})$ algorithm, L266–275) | `candidateHalfspaces`, `higherDimEnclosingDepthAlg`, `higherDimEnclosingDepthAlg_correct`, `higherDimEnclosingDepthAlg_time`, `higherDimEnclosingDepthAlg_time_le_pow_sq` | Faithful |

## Formalization Notes

During formalization of `arXiv:2402.12371v1` (`main.tex`), we identified three statement discrepancies in Section 3 where an implicit hypothesis was omitted from the stated lemma, as well as several minor notational clarifications. For each of the three discrepancies, we commit a compiling counterexample theorem under standard Lean axioms together with the sharp repaired theorem, and all downstream results (Lemma 10, Lemma 11, Lemma 6, and Theorem 12) hold unconditionally as stated.

1. **Lemma 5 (`lem:halfspaces`, `main.tex:197-201`, `arXiv:2402.12371v1`) — strict subset `S₁, …, S_{d+1} ⊂ S` vs. partition `S = ⋃_i S_i`:**
   The stated lemma takes `S₁, …, S_{d+1} ⊂ S ⊂ ℝ^d` enclosing `q` and concludes `H⁻_i ∩ S = S_i` for every `i` together with `H⁻_1 ∪ … ∪ H⁻_{d+1} = ℝ^d`. Whenever `S` strictly contains `⋃_i S_i`, any point `p ∈ S \ ⋃_i S_i` must lie in some `H⁻_i` (as their union is all of `ℝ^d`), contradicting `H⁻_i ∩ S = S_i`.
   - **Counterexample:** `Papers.arxiv_2402_12371.lem_halfspaces_counterexample` (`d = 2`, `q = (0, 0)`, `S₁ = {(1, 0)}`, `S₂ = {(-1, 2)}`, `S₃ = {(-1, -2)}`, `S = S₁ ∪ S₂ ∪ S₃ ∪ {(2, 3)}`).
   - **Sharp repair:** `Papers.arxiv_2402_12371.exists_separating_halfspaces` restricts `S` to `⋃_i S_i` (matching Lemma 8 at `main.tex:224`) for nonempty `S_i`, yielding strictly separating halfspaces in general position with `H⁻_i ∩ (⋃_j S_j) = S_i` and `⋃_i H⁻_i = ℝ^d`.

2. **Lemma 8 (`lem:reformulation`, `main.tex:223-232`, `arXiv:2402.12371v1`) — boundary points shared by `H⁻_i` and `H⁺_i = closure (H⁻_i)ᶜ`:**
   Because `H⁺_i` is the closure of the complement of `H⁻_i`, both closed halfspaces contain the shared bounding hyperplane `∂ H⁻_i = ∂ H⁺_i`. Consequently, a point of `S` lying on `∂ H⁻_i` belongs to both `H⁻_i` and `H⁺_i`, breaking the literal equivalence between `∀ i, H⁻_i ∩ S = S_i` and `∀ i, (⋂_{j ≠ i} H⁺_j) ∩ S = S_i` (and pairwise disjointness of `S_i` is also needed in the forward direction).
   - **Counterexample:** `Papers.arxiv_2402_12371.lem_reformulation_counterexample` (`d = 2`, `q = (0, 0)`, `H⁻_1 = {x ≤ 0}`, `H⁻_2 = {y ≤ 0}`, `H⁻_3 = {x + y ≥ 0}`, `S₁ = {(-2, 1)}`, `S₂ = {(1, -2)}`, `S₃ = {(0, 1)}`, where `S₁, S₂, S₃` are pairwise disjoint nonempty singletons with `S ∪ {q}` in general position: the RHS holds, while `(0, 1) ∈ H⁻_1 ∩ S \ S₁` violates the LHS).
   - **Sharp repair:** `Papers.arxiv_2402_12371.halfspaces_reformulation` adds pairwise disjointness of `S_i` and `∀ i, ∀ x ∈ S, x ∉ (H i).boundary` (which holds automatically for the strictly separating halfspaces constructed in `exists_separating_halfspaces`).

3. **Lemma 9 (`lem:trivial_intersection`, `main.tex:236-242`, `arXiv:2402.12371v1`) — missing halfspace general position hypothesis:**
   The stated lemma assumes `s₁, …, s_{d+1}, q` are in general position with `q ∈ conv{s₁, …, s_{d+1}}` and closed halfspaces `H⁺_1, …, H⁺_{d+1}` through `q` satisfying `(⋂_{j ≠ i} H⁺_j) ∩ S = {s_i}`, and claims in its proof (`main.tex:241`) that the `H⁺_i` must automatically be in general position, concluding `⋂_i H⁺_i = {q}`. In fact, two halfspaces can share the same bounding hyperplane (opposite sides of a line through `q` and `s₁`), causing `⋂_i H⁺_i` to contain a ray beyond `{q}`.
   - **Counterexample:** `Papers.arxiv_2402_12371.lem_trivial_intersection_counterexample` (`d = 2`, `q = (0, 0)`, `s₁ = (1, 0)`, `s₂ = (-1, 2)`, `s₃ = (-1, -2)`, `H⁺_1 = {-2x - y ≥ 0}`, `H⁺_2 = {y ≤ 0}`, `H⁺_3 = {y ≥ 0}`, where `(-1, 0) ∈ ⋂_i H⁺_i ≠ {q}`).
   - **Sharp repair:** `Papers.arxiv_2402_12371.iInter_halfspaces_eq_singleton_of_simplex` adds `HalfspacesInGeneralPosition H`. Moreover, `exists_rotated_halfspaces` (Lemma 10 / `lem:rotation`) is proved unconditionally without relying on an arbitrary rotation order (an arbitrary step-by-step rotation in `main.tex:253` can align two bounding hyperplanes, whereas maintaining a cyclic positive-edge invariant `⟪H_i.normal, s_{i+1} - q⟫ > 0` guarantees `⋂_i H⁺_i = {q}` at every step).

4. **Standing conventions & minor source typos:**
   - As standard in computational geometry, "$S \cup \{q\}$ is in general position" is formalized with explicit `q ∉ S` and `InGeneralPositionSet (insert q S)` (every subset of size `≤ d + 1` is affinely independent, matching `EuclideanSpace.InGeneralPosition` in `PaperLib`), and enclosing families `S₁, …, S_{d+1}` in Section 3 are taken nonempty (`∀ i, (P i).Nonempty`) to exclude vacuous `0`-enclosing families.
   - Minor index typos in `main.tex` (`\bigcap_{j \neq i} H^{+}_i` at L248, L253, L259, L263 for `\bigcap_{j \neq i} H^{+}_j`; `H^+_j` at L209 for `H'_j`; `a \in [s_i, s_{i+k}]` at L181 for the 8 endpoint triangles; and boundary handling for `enclosingDepth = 0` / `3 * (k + 1) ≤ n` in the planar binary search) are resolved cleanly according to the intended mathematical definitions.
   - Algorithm runtimes are formalized in the real-RAM unit-cost operation model via `Cslib.Algorithms.Lean.TimeM ℕ ℕ` (counting comparisons, binary-search probes, orientation checks, and halfspace evaluations).

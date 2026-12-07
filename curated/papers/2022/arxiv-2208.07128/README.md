# Tetrahedralization of a Hexahedral Mesh

Lean 4 formalization of Aman Timalsina and Matthew G. Knepley, *Tetrahedralization of a
Hexahedral Mesh* (`arXiv:2208.07128v1`), verified entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

Statement discrepancies and formalization notes relative to the compiled preprint
`main.tex` (`arXiv:2208.07128v1`):

### 1. Section 3.1.5: Six Predetermined Cuts and Isolated-Cut Characterization

- **Source locations**: Section 3.1.5 (`main.tex`, lines 412–413) and Section 3.3 intro (`main.tex`, line 433).
- **Preprint statements**:
  1. Line 412 states: *"In this case, any two opposite cuts with the same orientation imply that prism decomposition works."*
  2. Lines 413 and 433 state that if any exterior face cut is isolated (shares no endpoint with any other face cut), the cube cannot be triangulated without Steiner points, and conversely degenerate cubes occur only when one or more cuts are isolated.
- **Note**: Both claims are false in general on the 64 total face-cut configurations `CubeCutConfig`:
  1. **Same-orientation opposite pair does not prevent degeneracy** (`12 / 64` counterexamples): `sameOppDegenerateExample` (`PredeterminedCuts.lean`) sets axis `0` to `(R, R)`, axis `1` to `(R, F)`, and axis `2` to `(F, R)`. Here `HasSameOppOrientation sameOppDegenerateExample 0` holds, yet axes `1` and `2` have differently oriented opposite cuts selecting opposite vertex parities (`false` vs `true`), so `IsCubeDegenerate sameOppDegenerateExample` holds and both `IsEmpty (CubePrismDecomposition sameOppDegenerateExample)` (`sameOppDegenerateExample_isEmpty_prism`) and `IsEmpty (CubeTetDecomposition sameOppDegenerateExample)` (`sameOppDegenerateExample_isEmpty_tet`) hold. Moreover, `sameOppDegenerateExample` has **zero** isolated exterior cuts (`sameOppDegenerateExample_no_isolated`).
  2. **An isolated exterior cut does not force non-triangulability** (`12 / 64` counterexamples): `isolatedCutDecomposableExample` (`PredeterminedCuts.lean`) sets axis `0` to `(R, R)`, axis `1` to `(R, F)`, and axis `2` to `(R, F)`. The cut on `(0, true)` is isolated (`IsIsolatedCubeCut isolatedCutDecomposableExample (0, true)`), yet axes `1` and `2` select the **same** vertex parity (`false`), so `Nonempty (CubePrismDecomposition isolatedCutDecomposableExample)` holds (`isolatedCutDecomposableExample_nonempty_prism`).
- **Counterexample and formalization**:
  - `sameOppDegenerateExample`, `sameOppDegenerateExample_hasSameOpp`, `sameOppDegenerateExample_isEmpty_prism`, `sameOppDegenerateExample_isEmpty_tet`, `sameOppDegenerateExample_no_isolated`, `card_hasSameOpp_and_isCubeDegenerate` (`= 12`), and `card_isCubeDegenerate_and_no_isolated` (`= 12`).
  - `isolatedCutDecomposableExample`, `isolatedCutDecomposableExample_isIsolated`, `isolatedCutDecomposableExample_nonempty_prism`, and `card_isolated_and_isPrismDecomposable` (`= 12`).
  - Adjusted formulations: `nonempty_cubePrismDecomposition_iff` (`CubePrismSplitting.lean`), `nonempty_cubeTetDecomposition_iff` (`PredeterminedCuts.lean`), `disjoint_fourCuts_iff_cutParity_ne` (`PredeterminedCuts.lean`), and `exists_isIsolatedCubeCut_iff_isCubeDegenerate_of_all_diffOpp` (`PredeterminedCuts.lean`, proving that isolated-cut existence coincides with degeneracy once all three opposite pairs have different orientations).

### 2. Section 3.3.1, Observation 3.1: Missing Same-Orientation Hypothesis

- **Source location**: Section 3.3.1, Observation 3.1 (`main.tex`, lines 438–440).
- **Preprint statement**: *"Changing the orientations of a pair of opposite face cuts still yields a valid tetrahedral decomposition into six tetrahedra."*
- **Note**: The formal statement omits the hypothesis (used explicitly in the proof at line 442: *"invariance under flipping opposite pairs with the same orientation"*) that the flipped opposite pair initially has the **same** orientation (`HasSameOppOrientation c i`). In addition, when a cube has a 5-tetrahedron decomposition (`uniformCutConfig p`), flipping any opposite pair produces a degenerate configuration (`IsCubeDegenerate`).
- **Counterexample and formalization**:
  - `diffOppFlipCounterexample` (`NeighborFlipping.lean`): axis `0` is `(R, R)` while axes `1` and `2` are `(R, F)`. It admits a 6-tetrahedron prism decomposition (`nonempty_cubePrismDecomposition_diffOppFlipCounterexample`) and has differently oriented cuts on axis `1` (`hasDiffOppOrientation_diffOppFlipCounterexample_one`), yet flipping axis `1` yields `IsCubeDegenerate (flipOppositePair 1 diffOppFlipCounterexample)` and `IsEmpty (CubePrismDecomposition (flipOppositePair 1 diffOppFlipCounterexample))`.
  - `isCubeDegenerate_flipOppositePair_uniformCutConfig` and `isEmpty_cubePrismDecomposition_flipOppositePair_uniformCutConfig` (`NeighborFlipping.lean`).
  - Adjusted formulation: `nonempty_cubePrismDecomposition_flipOppositePair_of_same` and `nonempty_cubePrismDecomposition_flipOppositePair_iff_of_same` (`NeighborFlipping.lean`), assuming `HasSameOppOrientation c i`.

### 3. Section 3.4, Algorithm 1 (`Hex-to-Tet`), Lines 495–499: Incomplete 5-Tetrahedron Branch Condition at $N \in \{5, 6\}$

- **Source location**: Section 3.4, Algorithm 1 (`main.tex`, lines 495–499).
- **Preprint statement**: Checks `"$N \ge 4$ with two pairs of opposite face cuts with different orientation"` and `"the two pairs meet at the same vertices"`, then completes uncut faces so they meet predetermined cuts to produce a 5-tetrahedron decomposition.
- **Note**: This condition is exact for $N = 4$ (`canCompleteToFiveTet_iff_of_numCuts_eq_four`), but for $N = 5$ (and $N = 6$) two opposite pairs with different orientations can meet at shared vertices (parity `false`) while the 5th (or 6th) predetermined face cut selects the opposite vertex parity (`true`), making **every** completion fail to admit a 5-tetrahedron decomposition (while $N = 5$ still admits a 6-tetrahedron prism decomposition).
- **Counterexample and formalization**:
  - `partialFiveCutMismatchExample` (`PredeterminedCuts.lean`) and `alg1FiveCutMismatch_erratum` (`MeshCounterexamples.lean`): `numCuts = 5`, axes `0` and `1` are diff-opp pairs meeting at parity `false`, `(2, false)` is `.falling` (parity `true`), yet `∀ c, partialFiveCutMismatchExample.ExtendsTo c → IsEmpty (CubeFiveTetDecomposition c)`, while `completeSameOpp partialFiveCutMismatchExample` admits a 6-tetrahedron `CubePrismDecomposition`.
  - Adjusted formulation: `CanCompleteToFiveTet p` (`MeshAlgorithm.lean`) checks that all predetermined cuts of `p` share a uniform vertex parity `q : Bool`, alongside `algFiveTetCompletion` and `hasUniformCutParity_algFiveTetCompletion` (`MeshAlgorithm.lean`).

### 4. Section 3.4, Algorithm 2 (`Prism-Decomposition`), Lines 516–518: Nonexistence of Completely Uncut Opposite Pairs

- **Source location**: Section 3.4, Algorithm 2 (`main.tex`, lines 516–518).
- **Preprint statement**: *"If there does not exist a pair of opposite cuts with same orientation, cut one of the uncut pairs in this manner."*
- **Note**: When $N = 4$ (Section 3.1.4, Figure 7) or $N = 5$, a non-degenerate cube can have zero predetermined same-orientation opposite pairs and simultaneously zero completely uncut opposite pairs (each remaining axis has one cut face and one uncut face).
- **Counterexample and formalization**:
  - `partialFourCutOneDiffExample` (`PredeterminedCuts.lean`) and `alg2NoUncutPair_erratum` (`MeshCounterexamples.lean`): `numCuts = 4`, `(0, false) = .rising`, `(0, true) = .falling`, `(1, false) = .rising`, `(2, false) = .rising`, `(1, true) = none`, `(2, true) = none`. Both `¬∃ i, p.HasPredeterminedSameOpp i` and `¬∃ i, p (i, false) = none ∧ p (i, true) = none` hold.
  - Adjusted formulation: `algPrismDecomposition` / `completeSameOpp` (`PredeterminedCuts.lean`, `MeshAlgorithm.lean`) mirrors each cut face onto its uncut opposite face and proves `isPrismDecomposable_algPrismDecomposition_of_not_fiveTet`.

### 5. Section 3.4, Algorithm 3 (`Degenerate-Case`), Lines 531–538: Single-Face Flip vs Opposite-Pair Flip and $N = 6$ Majority-Axis Selection

- **Source location**: Section 3.4, Algorithm 3 (`main.tex`, lines 531–538).
- **Preprint statement**: Finds a cut `C` forming a same-orientation pair in neighbor `H'` with opposite face `C'` bordering an unmarked `H''`, then states *"Flip the orientation of the cut `C'`"*.
- **Discrepancies**:
  1. **Flipping `C'` without flipping `C`**: Flipping only `C'` on `H'` (leaving `C` unchanged) fails both to repair the degeneracy on `H` and can turn the already-triangulated neighbor `H'` into a degenerate cube. Both `C` and `C'` on `H'` (the shared face with `H` and its opposite face in `H'`) must be flipped together (`flipOppositePair`) so `H'` remains prism-decomposable by Observation 3.1 while flipping `C` on `H`.
  2. **$N = 6$ majority-axis flip**: When $H$ has all 6 faces predetermined with all 3 axes diff-opp (two of parity `p` and one of parity `!p`), flipping a face on one of the two majority-parity axes still leaves $H$ in `IsCubeDegenerate`; only the minority-parity axis resolves degeneracy.
  3. **Respecting initial predetermined cuts**: Guarding flips against faces predetermined in the initial input `p₀` (noted in prose at line 449) ensures `runHexToTet` preserves 100% of user-predetermined face cuts.
- **Counterexample and formalization**:
  - `alg3SingleFlipCounterexample` and `alg3SingleFlipCounterexample_erratum` (`MeshCounterexamples.lean`).
  - `allDiffDegenerateExample` (`NeighborFlipping.lean`) and `alg3AllDiffMajorityFlip_erratum` (`MeshCounterexamples.lean`).
  - Adjusted formulation: `IsValidDegenerateFlip`, `findValidFlipFace`, `applyNeighborFlipState`, `wellFormed_hexToTetStep`, `extendsInitial_hexToTetStep`, and `runHexToTet_isConforming` (`MeshAlgorithm.lean`).

### 6. Section 3.4, Algorithm 3 (`Degenerate-Case`), Line 541: *"six new interior edges"* Typo for Eight Interior Steiner Edges

- **Source location**: Section 3.4, Algorithm 3 (`main.tex`, line 541).
- **Preprint statement**: *"Link each vertex of $H$ with $P$ using six new interior edges"*.
- **Note**: A hexahedron $H$ has **8** vertices (`card_cubeVertex = 8`), and Section 3.3.2 (`main.tex`, line 467) correctly states *"All eight original vertices are connected to the Steiner point"* (matching Figure 12), yielding **8** new interior edges connecting `none` to each `some v : SteinerVertex` (26 total edges in `steinerAllowedEdges c`: 12 cube edges + 6 exterior face cuts + 8 interior cone edges) and 12 tetrahedra.
- **Lean verification**: `steinerInteriorEdges` and `card_steinerInteriorEdges` (`= 8`, `MeshCounterexamples.lean`), alongside `card_cubeVertex` (`= 8`, `CubeDefs.lean`) and `canonicalSteinerDecomposition` (`SteinerDecomposition.lean`).

## Source & Attribution

- **Title**: *Tetrahedralization of a Hexahedral Mesh*
- **Author(s)**: Aman Timalsina, Matthew G. Knepley
- **Copyright**: Copyright © 2022 Aman Timalsina, Matthew G. Knepley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.07128 (`arXiv:2208.07128v1`); arXiv cs.CG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The formalization covers all mathematical definitions, geometric simplicial-complex realizations,
observations, counterexamples, and mesh algorithms of `arXiv:2208.07128v1` in Euclidean 3-space
(`Euclid3 := EuclideanSpace ℝ (Fin 3)` and `Geometry.SimplicialComplex ℝ Euclid3`), affine
transports (`toAffineSimplicialComplex`), and unstructured face-glued hexahedral meshes
(`HexMesh`), using only standard Lean axioms:

- **Triangular Prism Decomposition (Section 2.1.1)**: Summit-vertex proof of Observation 2.1 for
  arbitrary vertex-preserving decompositions `PrismTetDecomposition`
  (`prismCutsMeetAtVertex_of_decomposition`), exact $K_4$-free impossibility for `RRR`/`FFF`
  (`isEmpty_prismTetDecomposition_of_isDegenerate`), 3-tetrahedron realizations for all 6 valid
  configurations (`PrismThreeTetDecomposition`, `canonicalPrismDecomposition`,
  `card_canonicalPrismTets_valid_image` = 6), and affine prism transport
  (`PrismTetDecomposition.toAffineSimplicialComplex`).
- **Cube Prism Splitting & 6-Tetrahedron Decomposition (Section 3.1)**: Affine splitting of the
  unit cube into two congruent prisms across a diagonal plane, gluing two compatible
  `PrismTetDecomposition`s into a `CubePrismDecomposition`, and the exact characterization
  `nonempty_cubePrismDecomposition_iff` (`44` of `64` total face-cut configurations).
- **Five-Tetrahedron Decomposition (Section 3.2)**: Characterization via uniform vertex cut parity
  `HasUniformCutParity` (`2` of `64` configurations) and explicit Euclidean simplicial-complex
  realization (`canonicalFiveTetDecomposition`, `nonempty_cubeFiveTetDecomposition_iff`).
- **Twelve-Tetrahedron Steiner Decomposition (Section 3.3.2)**: Uniform barycentric proof that
  coning the interior Steiner vertex $P = (1/2, 1/2, 1/2)$ over all 12 boundary triangles yields a
  valid 12-tetrahedron `Geometry.SimplicialComplex ℝ Euclid3` for all 64 exterior face-cut
  configurations (`canonicalSteinerDecomposition`), plus affine transport to arbitrary
  parallelepipeds (`CubeSteinerDecomposition.toAffineSimplicialComplex`).
- **Predetermined Face Cuts & General Impossibility (Sections 3.1.1–3.1.5)**: Exact `44 + 2 + 18`
  trichotomy on `CubeCutConfig`, proof that **no** vertex-preserving decomposition
  `CubeTetDecomposition` exists at all for any of the 18 `IsCubeDegenerate` configurations
  (`isEmpty_cubeTetDecomposition_of_isCubeDegenerate`), full $N \in \{0, \dots, 6\}$ predetermined
  cut analysis (`completeSameOpp`, `exists_prismDecomposition_of_numCuts_le_three`,
  `exists_tetDecomposition_iff_not_isPartialCubeDegenerate`), and Section 3.1.5 isolated-cut
  counterexamples and adjusted formulations.
- **Neighbor Flipping, Euclidean Grid Assembly, & Five-Cube Cross (Section 3.3.1)**: Sharp repaired
  Observation 3.1 (`nonempty_cubePrismDecomposition_flipOppositePair_of_same`), single-face flip
  resolution (`exists_flipSingleFace_isPrismDecomposable`), global Euclidean
  `Geometry.SimplicialComplex ℝ Euclid3` assembly on translated unit-cube grid meshes
  (`gridMeshSimplicialComplex`), and the 5-cube cross counterexample (`fiveCubeCrossCells`, `36`
  tetrahedra).
- **Dihedral Face Gluings & Generalized Unstructured `HexMesh` (Section 3.4)**: Square-face
  edge-preserving bijection theory `CubeFaceEdgeEquiv` ($D_4$ symmetries inducing unique
  orientation-reversal flag `invertOrient` and matching cuts and boundary triangles across arbitrary
  glued faces), unstructured face-glued carrier `HexMesh` supporting arbitrary face pairings and
  orientation reversals (`gridHexMesh`, `torusFourMesh`, and twisted 2-cell Möbius loop
  `mobiusTwoMesh`), and conformity-preserving cut propagation (`propagateCuts`) and neighbor flips
  (`flipNeighborPred`).
- **Main Mesh Algorithms & Counterexamples (Section 3.4)**: Both 4-cube periodic torus
  counterexamples (`torusDegenerateConfig` and `torusGreedyState_forces_steiner`), Möbius wraparound
  5-tet flip resolution (`mobiusTwoMesh_run_fiveTets`), repaired Algorithms 1–3 (`hexToTetStep`,
  `algPrismDecomposition`, `IsValidDegenerateFlip`, `runHexToTet`), termination, initial-cut
  preservation (`runHexToTet_extends_initial`), global face conformity (`runHexToTet_isConforming`),
  per-element `{5, 6, 12}`-tetrahedron simplicial complexes, global Euclidean grid realization
  (`gridRunHexToTetSimplicialComplex`), and Steiner-free lexicographic marching-tetrahedra
  optimality (`runHexToTet_gridLexOrder_marchingTet`).

All combinatorial and Euclidean element realizations are formalized on reference unit prisms and
unit cubes $[0, 1]^3$ and transported via `simplicialComplexMapAffine` (`Euclid3 ≃ᵃ[ℝ] Euclid3`)
to arbitrary non-degenerate affine prisms and parallelepiped hexahedra `A '' unitCubeSet`, while
mesh-level gluing and cut propagation are formalized on arbitrary face-glued `HexMesh` complexes
(rather than curved or non-affine trilinear hexahedra). Six statement discrepancies found in the
preprint text and pseudocode are documented with compiling counterexamples and amended theorems in
`## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2208_07128.lean` | Root umbrella exporting all formalization modules |
| `Papers/arxiv_2208_07128/Defs.lean` | `Euclid3`, affine simplicial transport, cut orientation, prism carriers |
| `Papers/arxiv_2208_07128/CubeDefs.lean` | Cube geometry/parity/cuts, partial configs, cube decomposition carriers |
| `Papers/arxiv_2208_07128/PrismDecomposition.lean` | Section 2.1.1 prism characterization and 3-tet realization |
| `Papers/arxiv_2208_07128/CubePrismSplitting.lean` | Section 3.1 cube-to-prism splitting and 44/64 theorem |
| `Papers/arxiv_2208_07128/FiveTetDecomposition.lean` | Section 3.2 5-tet decomposition and 2/64 theorem |
| `Papers/arxiv_2208_07128/SteinerDecomposition.lean` | Section 3.3.2 12-tet Steiner decomposition for all 64 configs |
| `Papers/arxiv_2208_07128/PredeterminedCuts.lean` | Sections 3.1.1–3.1.5 predetermined cuts and general impossibility |
| `Papers/arxiv_2208_07128/NeighborFlipping.lean` | Section 3.3.1 Observation 3.1 and single-face flip resolution |
| `Papers/arxiv_2208_07128/GridMesh.lean` | Integer-grid unit cells and global Euclidean simplicial assembly |
| `Papers/arxiv_2208_07128/FiveCubeCross.lean` | Figure 11 five-cube Euclidean cross 36-tet counterexample |
| `Papers/arxiv_2208_07128/MeshDefs.lean` | `D_4` square-face gluings, unstructured `HexMesh`, and `HexMeshState` |
| `Papers/arxiv_2208_07128/MeshAlgorithm.lean` | Section 3.4 sharp Algorithms 1–3, conformity, and grid optimality |
| `Papers/arxiv_2208_07128/MeshCounterexamples.lean` | Torus traps, twisted `mobiusTwoMesh`, and Algorithm 1–3 formalization notes |
| `## Formalization Notes` | Compiled-source discrepancies, counterexamples, and adjusted formulations |

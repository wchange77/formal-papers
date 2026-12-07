# Huygens Synchronization of Three Aligned Clocks (`arXiv:2405.06585`)

Formalization in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) of:

- **Authors**: Jorge Buescu, Emma D'Aniello, Henrique M. Oliveira
- **Title**: *Huygens Synchronization of Three Aligned Clocks*
- **Publication**: *Nonlinear Dynamics* **113** (2025), 5457–5470 (`doi:10.1007/s11071-024-10524-y`)
- **Source**: `arXiv:2405.06585` (`BuescuDanielloOliveiraSubimission.tex` and `NOTICE`)

## Formalization Notes

Source file: `BuescuDanielloOliveiraSubimission.tex` (Jorge Buescu,
Emma D'Aniello, and Henrique M. Oliveira, *Huygens Synchronization of Three Aligned Clocks*,
*Nonlinear Dynamics* **113** (2025), 5457–5470, `arXiv:2405.06585`; staged manuscript without
separate version suffix in `NOTICE`).

Throughout Sections 2.1–5, the paper imposes the standing coupling-parameter assumption
$0 < a < \frac{1}{6}$.

---

### Note 1: Section 5 Basin Assembly ($\Xi = S_{10} \cup L$ vs $S_{10}^+ \cup L \cup L'$) and Symmetry Action Around $(\pi, \pi)$

1. **Source location and verbatim quote (`BuescuDanielloOliveiraSubimission.tex`, Section 5, lines 1439–1446)**:
   > Denoting by $L = \left\{ (x,y) : y = x, x \in \left] 0, \pi \right] \right\}$ the top left edge of $S_{01}$, the proof of Theorem 9 shows that $L$ is also in this basin of attraction. Applying now the symmetries (9), (10), (11) to $\Xi = S_{10} \cup L$, we obtain all the rotations by $\frac{\pi}{2} k$, $k = 0, 1, 2, 3$ of $\Xi$ around $(\pi, \pi)$ where the dynamics is equivalent to the dynamics in $\Xi$. The union of these four sets is the basin of attraction of $(\pi, \pi)$, giving the main result of this paper.

2. **Mathematical explanation**:
   - **Subset restriction inside $S_{10}$ (and $S_{01}$ typo for $S_{10}$)**: Since $L \subseteq S_{10}$, the set $\Xi = S_{10} \cup L = S_{10}$ includes both the separatrix $\eta = \overline{\gamma^L \cup \gamma^R}$ and the lower region $S_{10}^-$, whose orbits converge to $(\pi, -\pi) \neq (\pi, \pi)$ (`squareSetMinus_subset_stableSet`). Thus only the upper part $\mathrm{int}(S_{10}^+) \cup L \cup L'$ (including the top-right half-open edge $L' = \{(x, 2\pi - x) : x \in [\pi, 2\pi)\}$) lies in the basin $A$ of $(\pi, \pi)$. Moreover, applying the raw vertical translation $T_{01}$ from (9) directly to $S_{10}^+$ yields the upper half of $S_{21}$ (converging to $(\pi, 3\pi)$), whereas the part of $A$ in $S_{21}$ is $T_{01}(S_{10}^-) = (T_{11}\Sigma)(S_{10}^+)$.
   - **Symmetry group around $(\pi, \pi)$ vs $\frac{\pi}{2}$-rotations**: The four-square tiling $S_{10}, S_{11}, S_{21}, S_{20}$ arranges the four squares at $0, \pi/2, \pi, 3\pi/2$ around $(\pi, \pi)$, and the dynamical symmetries preserving both $F$ and $(\pi, \pi)$ form the Klein four-group $\{\mathrm{id}, \Psi^+, T_{11}\Sigma, T_{11}\Psi^-\}$ (identity, reflection across $y = x$, $\pi$-rotation around $(\pi, \pi)$, and reflection across $x + y = 2\pi$), obtained by composing (9)–(11) with the internal $\pi$-rotation $T_{10}\Sigma$. By contrast, the literal counterclockwise $\frac{\pi}{2}$-rotation $R_{\pi/2}(x, y) = (2\pi - y, x)$ around $(\pi, \pi)$ does **not** commute with $F$ for any $a \neq 0$: at $(\pi/2, 0)$ one has
     $$F(R_{\pi/2}(\pi/2, 0)) = (2\pi + a,\, \pi/2 + 2a) \neq (2\pi - a,\, \pi/2 + 2a) = R_{\pi/2}(F(\pi/2, 0)).$$
   - Furthermore, the four-element group $\{\mathrm{id}, \Psi^+, T_{11}\Sigma, T_{11}\Psi^-\}$ leaves the union of diagonals $y = x$ and $x + y = 2\pi$ invariant without mapping $L$ onto $L'$, so the missing edge $L'$ (and $\Psi^+(L')$) must be included in the fundamental quadrant $\mathrm{int}(S_{10}^+) \cup L \cup L'$ before applying the four symmetries.

3. **Compiling Lean counterexamples (`Papers/arxiv_2405_06585/GlobalBasin.lean`)**:
   - `Papers.arxiv_2405_06585.not_subset_stableSet_pi_pi_squareSet`: proves for all $0 < a < \frac{1}{6}$ that $(\pi, -\pi / 2) \in S_{10}$ yet $(\pi, -\pi / 2) \notin W^s(\pi, \pi)$.
   - `Papers.arxiv_2405_06585.disjoint_transSymm_zero_one_squareSetPlus_basinA`: proves for all $0 < a < \frac{1}{6}$ that $T_{01}(S_{10}^+)$ is disjoint from $A = W^s(\pi, \pi)$.
   - `Papers.arxiv_2405_06585.quarterTurnPiPi_not_comm_stepMap`: proves for every $a \neq 0$ (in particular all $0 < a < \frac{1}{6}$) that $F(R_{\pi/2}(\pi/2, 0)) \neq R_{\pi/2}(F(\pi/2, 0))$.

4. **Amended Lean theorems (`Papers/arxiv_2405_06585/GlobalBasin.lean`)**:
   - `Papers.arxiv_2405_06585.basinA_inter_squareSet`: $A \cap S_{10} = S_{10}^+ \cup L \cup L'$ (`squareSetPlus a ha0 ha1 ∪ diagEdgeL ∪ diagEdgeR'`).
   - `Papers.arxiv_2405_06585.basinA_eq_four_quadrants`: exact reconstruction of $A$ as the union of $A \cap S_{10}$ and its images under `reflPlusSymm` ($\Psi^+$), `rotPiAroundPiPi` ($T_{11}\Sigma$), and `reflAntiDiagPiPi` ($T_{11}\Psi^-$).
   - `Papers.arxiv_2405_06585.basinA_eq_stableSet`: exact identity $A = W^s(\pi, \pi)$ for all $0 < a < \frac{1}{6}$.

## Source & Attribution

- **Title**: *Huygens Synchronization of Three Aligned Clocks*
- **Author(s)**: Jorge Buescu, Emma D'Aniello, Henrique M. Oliveira
- **Copyright**: Copyright © 2024 Jorge Buescu, Emma D'Aniello, Henrique M. Oliveira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.06585 (`arXiv:2405.06585`); DOI: https://doi.org/10.1007/s11071-024-10524-y; Nonlinear Dyn 113, 5457-5470 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and global
phase-portrait results for the discrete planar dynamical system in Sections 1–5 under the standing
parameter assumption $0 < a < \frac{1}{6}$. In accordance with Section 2 of the paper, the discrete
planar difference equation $F(x, y) = (x + 2a \sin x + a \sin y,\, y + a \sin x + 2a \sin y)$
obtained by removing the direct outer-oscillator coupling term from the all-to-all triangle map
$\Omega$ is taken as the starting point (the reduction from continuous-time limit-cycle ODEs to
$\Omega$ is cited from prior work in Section 2).

Local stable and unstable invariant curves at the saddle $P_2 = (\pi, 0)$ are constructed
without external axioms using `Dynamics.exists_localStableGraph_at` and
`Dynamics.exists_localUnstableGraph_at` from `PaperLib.Dynamics.Hyperbolic.LocalInvariantManifold`.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2405_06585.Basic` | Maps $\Omega, F, f, \varphi$, Jacobian, global analytic diffeomorphism, fixed points $P_0..P_3$, eigenvalues/eigenvectors, nullclines |
| `Papers.arxiv_2405_06585.Symmetries` | Invariant lines $\Gamma_k^+, \Gamma_l^-$, invariant squares $S_{lk}$, equivariance, symmetries $T_{lk}, \Sigma, \Psi^\pm$, internal $\pi$-rotation |
| `Papers.arxiv_2405_06585.Squares` | Sub-squares $s_1..s_4$, edges $l_1..l_4$, positivity of $\varphi$ on $s_1$, convergence in $s_2, s_3$, backward invariance of $s_1$, cone monotonicity |
| `Papers.arxiv_2405_06585.OrbitCurves` | Interval compactification `compactifyIcc` and flow-conjugate piecewise curve gluing `piecewiseOrbitCurve` |
| `Papers.arxiv_2405_06585.Heteroclinics` | Forward stable sets `stableSet` and left stable heteroclinic embedding `curveL` from $(0,0)$ to $(\pi,0)$ |
| `Papers.arxiv_2405_06585.UnstableHeteroclinics` | Backward unstable sets `unstableSet`, unstable heteroclinic embeddings `curveU` and `curveD`, and `int(s₂)` / `int(s₃)` basins |
| `Papers.arxiv_2405_06585.Separatrix` | Right stable heteroclinic `curveR`, $1$-Lipschitz separatrix graph `sepCurveEta`, splits $S_{10}^\pm$ and $s_1^\pm$, finite-time exit from $s_1^\pm$ |
| `Papers.arxiv_2405_06585.GlobalBasin` | Simply connected open bounded basin $A$, strong invariance, boundary sink/repeller/saddle dynamics, $\mathbb{R}^2$ tiling, global synchronization, Section 5 notes |
| `Papers.arxiv_2405_06585` | Root umbrella module re-exporting all formalization modules |

## Source-to-Lean Correspondence

| Paper Reference (`BuescuDanielloOliveiraSubimission.tex`) | Lean Declaration(s) | Notes |
|:--- |:--- |:--- |
| Section 1 ((1)), Section 2 ((2), (3), (4), (5)) | `triangleMap`, `fMap`, `phiMap`, `stepMap`, `triangleMap_eq_stepMap_add`, `stepMap_eq_add_smul`, `uCoord`, `vCoord` | `Basic.lean` |
| Section 2.1 (`lines 307–335`): Jacobian & analytic diffeomorphism | `jacobianMatrix`, `jacobianCLM`, `hasStrictFDerivAt_stepMap`, `analyticOnNhd_stepMap`, `det_jacobianMatrix_pos`, `bijective_stepMap`, `stepHomeomorph`, `jacobianCLE`, `analyticOnNhd_stepHomeomorph_symm` | Global contraction inverse via Banach fixed point for `0 < a < 1 / 6` |
| Section 2.1 (`lines 337–388`, (6), (7)): fixed points & eigenvalues | `fixedPtP0`–`fixedPtP3`, `isFixedPt_stepMap_iff`, `charpoly_jacobianMatrix_P0`–`P3`, `vsVec`, `vuVec`, `p2SplitEquiv`, `jacobianCLM_P2_eq_conj`, `p0_eigenvalues_gt_one`, `p2_eigenvalues_hyperbolic`, `p3_eigenvalues_contractive` | Complete classification of all fixed points for `a ≠ 0` |
| Section 2.1 (`lines 414–431`): nullclines | `verticalNullcline`, `horizontalNullcline`, `mem_nullclines_inter_iff_isFixedPt` | `Basic.lean` |
| Section 3, Lemma 1 (`lines 462–480`) | `linePlus`, `lineMinus`, `stepMap_image_linePlus`, `stepMap_image_lineMinus`, `stepMap_preimage_linePlus`, `stepMap_preimage_lineMinus` | `Symmetries.lean` |
| Section 3, Proposition 2 (`lines 503–517`): invariant squares $S_{lk}$ | `squareSet`, `mapsTo_stepMap_squareSet`, `stepMap_image_squareSet`, `stepMap_image_interior_squareSet` | `Symmetries.lean` |
| Section 3, Proposition 3 (`lines 544–574`): equivariance | `equivariant_image_eq`, `equivariant_iterate_nat`, `equivariant_iterate_int`, `equivariant_tendsto_iterate` | `Symmetries.lean` |
| Section 3, Propositions 4–6 (`lines 650–850`) | `transSymm`, `rotPiSymm`, `reflPlusSymm`, `reflMinusSymm`, `stepMap_transSymm`, `stepMap_rotPiSymm`, `stepMap_reflPlusSymm`, `stepMap_reflMinusSymm` | `Symmetries.lean` |
| Section 3 ((8), (9)–(11)) & Proposition 8 (`lines 870–955`) | `squareSet_two_one`, `squareSet_one_one`, `squareSet_two_zero`, `centerRotSymm`, `centerRotSymm_image_squareSet`, `squareSet_two_one_eq_rotPiAroundPiPi`, `squareSet_two_zero_eq_reflAntiDiagPiPi` | `Symmetries.lean` |
| Section 4 (`lines 1037–1123`): $s_1..s_4$, $l_1..l_4$, positivity on $s_1$, no-exit, cones | `smallSquare1`–`smallSquare4`, `edgeL1`–`edgeL4`, `stepMap_image_edgeL1_subset`, `stepMap_image_edgeL2_subset`, `phiMap_pos_on_smallSquare1`, `stepMap_image_smallSquare1_inter_smallSquare4`, `mapsTo_stepHomeomorph_symm_smallSquare1`, `stepMap_uv_strictMono_on_topHalf` | `Squares.lean` |
| Section 4, Theorem 9 (`lines 990–993`, `1145–1188`, (13)) | `curveLReal`, `curveL`, `isEmbedding_curveL`, `mem_smallSquare1_inter_stableSet_iff`, `curveRReal`, `curveR`, `isEmbedding_curveR`, `mem_smallSquare4_inter_stableSet_iff`, `separatrixEta`, `squareSetPlus`, `squareSetMinus`, `stepMap_image_squareSetPlus`, `stepMap_image_squareSetMinus` | `Heteroclinics.lean`, `Separatrix.lean` |
| Section 4, Theorem 10 (`lines 996–999`, `1360–1377`) & Remark 11 (`lines 1379–1384`) | `phiMap_snd_pos_on_interior_smallSquare2`, `curveUReal`, `curveU`, `isEmbedding_curveU`, `mem_smallSquare2_inter_unstableSet_iff`, `curveD`, `isEmbedding_curveD`, `tendsto_stepMap_iterate_smallSquare2` | `UnstableHeteroclinics.lean`, `Squares.lean` |
| Section 4, Corollary 12 (`lines 1386–1396`) | `mapsTo_stepHomeomorph_symm_interior_smallSquare1`, `smallSquare1Plus_eventually_mem_interior_smallSquare2`, `smallSquare1Minus_eventually_mem_interior_smallSquare3` | `Squares.lean`, `Separatrix.lean` |
| Section 4, Corollary 13 (`lines 1399–1409`) | `interior_smallSquare2_subset_stableSet`, `interior_smallSquare3_subset_stableSet`, `fixedPtP3_local_attractor` | `UnstableHeteroclinics.lean`, `GlobalBasin.lean` |
| Section 2.1 (`lines 398–413`) & Section 5 (`lines 1432–1460`): global basin $A$, boundary dynamics, tiling, global synchronization | `basinA`, `isOpen_basinA`, `isBounded_basinA`, `isSimplyConnected_basinA`, `frontier_basinA_eq`, `stepMap_image_frontier_basinA`, `stepMap_image_basinA`, `basinA_eq_stableSet`, `repellers_mem_frontier_basinA`, `saddles_mem_frontier_basinA`, `fixedPtP0_local_repeller`, `saddle_witnesses_in_closure_basinA`, `iUnion_transSymm_closure_basinA`, `pairwise_disjoint_interior_tile`, `global_synchronization_compl_grid` | See `## Formalization Notes` for Section 5 assembly & symmetry notes |

# Graph Matching Based on Similarities in Structure and Attributes (`arXiv:2409.20212`)

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, algebraic identities, spectral
convergence theory, degeneracy analyses, and analytical isomorphic-matching accuracy theorems of
Raphaël Candelier, *Graph matching based on similarities in structure and attributes*
(`arXiv:2409.20212`).

## Source & Attribution

- **Title**: *Graph matching based on similarities in structure and attributes*
- **Author(s)**: Raphaël Candelier
- **Copyright**: Copyright © 2024 Raphaël Candelier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.20212 (`arXiv:2409.20212`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

The source paper contains no formal theorem environments; its mathematical content consists of
definitions, matrix-algebraic equivalences, convergence claims, degeneracy analyses, and closed-form
isomorphic-matching accuracy formulas stated in prose across Sections 2.2–2.3, 3.1–3.6, 4.1–4.3, and
S1.2 (`main.tex`). All analytical definitions and mathematical claims
in the compiled source are formalized here. Empirical experiments, numerical benchmarks, and
curve-fitting studies (QAPLIB runtime/accuracy evaluations in Section 4.3, synthetic
Erdős–Rényi/Barabási–Albert degradation curves and empirical fits `eq:p_star`/`eq:gamma_delta_v` in
Section 4.2, and timing benchmarks in Sections 4.4 and S1.1) are experimental evaluations rather
than mathematical theorems and lie outside theorem-proving scope. Commented-out LaTeX blocks
(`main.tex:150-178`) are excluded per compiled-source scope.

The formalization directly reuses Mathlib's canonical carriers and theories:
`Digraph`, `SimpleGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.boxProd`, `SimpleGraph.pathGraph`,
`SimpleGraph.dist`, `SimpleGraph.degree`, `SimpleGraph.Iso`, `Sym2`, `Matrix`, `Matrix.trace`,
`Matrix.hadamard`, `Matrix.PosSemidef`, `Matrix.IsHermitian.eigenvectorBasis`, `EuclideanSpace`,
`Equiv.Perm`, `Subgroup`, and `MulAction.orbitRel.Quotient` (Burnside's lemma
`MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`).

## Module Structure

- `Papers/arxiv_2409_20212.lean`: top-level umbrella re-exporting all eight submodules.
- `Papers/arxiv_2409_20212/Defs.lean`: undirected graphs with optional self-loops
  (`UndirectedGraph`), directed graph combinatorics on Mathlib's `Digraph`, matching matrices,
  structural quality `q_S`, linear assignment problem (LAP) scores, and attribute matrices.
- `Papers/arxiv_2409_20212/StructuralQuality.lean`: discrepancy matrix entries in `{-1, 0, 1}`,
  `q_S ∈ [0, 1]` bounds, isomorphism characterization `q_S = 1`, exact Koopmans–Beckmann QAP
  equivalence, the `P_4` score-matrix degeneracy example (`fig:ex_undet_0`), and non-vacuity
  witnesses.
- `Papers/arxiv_2409_20212/AttributeMatrices.lean`: bounds, monotonicity, `ρ → 0⁺` (Kronecker
  delta) and `ρ → +∞` (`1`) limits, and Hadamard-product preservation for categorical and
  measurable attribute matrices (`eq:nm_attr_matrix_noerror`–`eq:attributes_prod`).
- `Papers/arxiv_2409_20212/UndirectedGASM.lean`: entrywise and matrix undirected GASM iterations,
  incidence-matrix algebra, complement-switching optimality (`eq:def_incidence`), positive
  normalization invariance, isolated-vertex zeroing and restoration (`eq:isolated_vertices`),
  exact `4 d_A d_B` regular-graph growth (`eq:normalization`), graph-distance propagation
  `((R Rᵀ)^t)_{u,v} > 0 ↔ dist(u,v) ≤ t`, and automorphism equivariance.
- `Papers/arxiv_2409_20212/DirectedGASM.lean`: source/terminus algebra (`Λ = S Tᵀ`, `R = S ∨ T`),
  complement-switching optimality (`eq:def_ST`), entrywise-to-matrix equivalence, four-term
  expansion, self-loop double-counting contrast, positive normalization invariance, isolated-vertex
  restoration, and exact `4 d_A d_B` regular-digraph growth.
- `Papers/arxiv_2409_20212/Convergence.lean`: unconditional Frobenius-normalized spectral
  convergence of vertex and edge iterates for undirected and directed GASM (with or without
  complement switching and under arbitrary positive step normalizations) via positive semidefinite
  Gram factorization `M = B Bᵀ`.
- `Papers/arxiv_2409_20212/IsomorphicAccuracy.lean`: injective matching count
  `n_A! / (n_A - n_B)!`, general Burnside/orbit-counting upper bound `γ ≤ |AutOrbits G| / |V|`,
  vertex-transitive universality `γ = 1 / |V|`, and closed-form formulas for balanced binary trees
  (`eq:gamma_th_BT`), star-branched graphs (`eq:gamma_th_SB`), and circular ladders
  (`eq:gamma_th_CL`).
- `Papers/arxiv_2409_20212/IndeterminacyExamples.lean`: exact five-vertex branched digraph
  degeneracy (`fig:ex_undet_1`), attribute propagation (`fig:ex_undet_2`), incompatible-attribute
  preservation (`fig:ex_undet_3`), noise-induced symmetry-breaking recurrence, and unconditional
  non-vacuity witnesses for GASM spectral convergence.

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2409_20212` | Summary |
| :--- | :--- | :--- |
| §2.2 (`main.tex:96`) | `card_injective_matchings` | Number of injective matchings `V_B ↪ V_A` is `n_A! / (n_A - n_B)!` |
| §2.2 (`main.tex:100`) | `avgIsomorphicAccuracy_le_orbits_div_card`, `avgIsomorphicAccuracy_eq_inv_card_of_vertexTransitive` | Orbit-counting accuracy upper bound `|AutOrbits G| / |V|`; vertex-transitive universality `1 / |V|` |
| §2.3 (`eq:qs_Z`, `eq:strucural_quality`, `main.tex:119-133`) | `discrepancyMatrix_entry_mem`, `directedStructuralQuality_mem_Icc`, `directedStructuralQuality_eq_one_iff`, `undirected_sum_adjMatrix_eq`, `undirectedStructuralQuality_mem_Icc`, `undirectedStructuralQuality_eq_one_iff` | Discrepancy entries in `{-1, 0, 1}`, `q_S ∈ [0, 1]`, and `q_S = 1 ↔ Λ_A M = M Λ_B` (with self-loop denominator `2(m_A + m_B) - μ_A - μ_B`) |
| §2.3 (`fig:ex_undet_0`, `main.tex:135-146`) | `path4_lap_degeneracy` | Self-matching of `P_4`: 4 optimal LAP matchings at `2(a + c)` (2 with `q_S = 1`, 2 with `q_S = 1 / 3`) |
| §2.3 & §4.3 (`main.tex:128, 511`) | `directedStructuralQuality_equiv_eq_qap`, `undirectedStructuralQuality_equiv_eq_qap` | Exact Koopmans–Beckmann QAP equivalence `q_S(M_e) = 2 tr(Λ_A M_e Λ_Bᵀ M_eᵀ) / denom` |
| §3.1 (`eq:nm_attr_matrix_noerror`–`eq:attributes_prod`, `main.tex:197-226`) | `categoricalAttrMatrixNoError_mem_Icc`, `categoricalAttrMatrix_mem_Icc`, `categoricalAttrMatrix_mono_rho`, `categoricalAttrMatrix_tendsto_zero`, `categoricalAttrMatrix_tendsto_atTop`, `measurableAttrMatrix_mem_Ioc`, `measurableAttrMatrix_mono_rho`, `measurableAttrMatrix_anti_dist`, `measurableAttrMatrix_tendsto_zero`, `measurableAttrMatrix_tendsto_atTop`, `hadamardProd_mem_Icc` | Bounds, monotonicity, `ρ → 0⁺` / `ρ → +∞` limits, and Hadamard product preservation for attribute matrices |
| §3.3 (`eq:ug_init_dvlp`–`eq:ug_update_mat_X`, `main.tex:248-294`) | `incidenceMatrix_col_sum_nonloop`, `incidenceMatrix_col_sum_selfLoop`, `incidenceMatrix_mul_transpose_diag`, `incidenceMatrix_mul_transpose_offDiag`, `undirected_compl_switch_iff`, `ugInitScore_eq_ugInitMatrix`, `ugScoreX_eq_smul_ugMatrixX`, `ugMatrixX_eq_pow`, `ugScoreX_isOptimalLAP_iff`, `ugMatrixX_aut_invariant` | Undirected incidence algebra, complement-switching optimality, entrywise-to-matrix equivalence, positive normalization invariance, and automorphism equivariance |
| §3.4 (`eq:dg_init_dvlp`–`eq:dg_update_mat_X`, `main.tex:306-347`) | `sourceMatrix_mul_terminusMatrix_transpose`, `incidence_eq_max_source_terminus`, `directed_compl_switch_iff`, `dgInitScore_eq_dgInitMatrix`, `dgScoreX_eq_smul_dgMatrixX`, `dgMatrixX_succ_eq_expand`, `dgStepX_selfLoop_double_count`, `dgScoreX_isOptimalLAP_iff` | Directed `S`/`T` algebra (`Λ = S Tᵀ`, `R = S ∨ T`), complement threshold, entrywise-to-matrix equivalence, four-term expansion, self-loop double-counting contrast, and normalization invariance |
| §3.5 (`main.tex:352`, `eq:convergence`, `main.tex:358-361`) | `posSemidef_pow_mulVec_normalized_tendsto`, `ugScoreX_normalized_tendsto`, `ugComplMatrixX_normalized_tendsto`, `ugMatrixY_normalized_tendsto`, `dgScoreX_normalized_tendsto`, `dgComplMatrixX_normalized_tendsto`, `dgMatrixY_normalized_tendsto`, `incidenceGram_pow_pos_iff_dist_le` | Unconditional Frobenius-normalized spectral convergence of undirected and directed GASM vertex and edge scores (via `M = B Bᵀ ≥ 0`) and exact walk-distance propagation |
| §3.6 (`eq:isolated_vertices`, `main.tex:369-373`) | `ugScoreX_isolated_eq_zero`, `ugFinalScore_isOptimalLAP_iff`, `dgScoreX_isolated_eq_zero`, `dgFinalScore_isOptimalLAP_iff` | Isolated vertices have score `0` across iterations; post-iteration restoration preserves positive scaling invariance |
| §4.1.1 (`fig:ex_undet_1`, `main.tex:391-412`) | `branchedDigraph_noiseless_degeneracy`, `branchedDigraph_branch_gap_recurrence`, `branchedDigraph_noise_symmetry_breaking` | Noiseless `X_2` LAP score `48` with 4 solutions (2 at `q_S = 1`, 2 at `q_S = 1/2`, avg accuracy `3/5`); exact branch-gap recurrence `(δ₁₂', δ₃₄') = (2 δ₁₂ + δ₃₄, δ₁₂ + δ₃₄)` |
| §4.1.2 (`fig:ex_undet_2`, `main.tex:415-432`) | `branchedDigraph_attribute_propagation` | Single-vertex attribute on vertex `1` propagates to leaves (`X_2(3,3) = X_2(4,4) = 3` vs `X_2(3,4) = X_2(4,3) = 1`), strictly lifting degeneracy |
| §4.1.3 (`fig:ex_undet_3`, `main.tex:435-454`) | `branchedDigraph_incompatible_attribute` | Single incompatible vertex attribute lowers `X_1` symmetrically (`δ₁₂ = δ₃₄ = 0`) and preserves structural preference (`X_2` LAP score `38` on branch-preserving matchings) |
| §4.2 (`eq:gamma_th_BT`, `main.tex:468-473`) | `balancedBinaryTree_max_avgIsomorphicAccuracy` | Exact maximal average accuracy `γ_BT(h) = (h + 1) / (2^(h + 1) - 1)` |
| §4.2 (`eq:gamma_th_SB`, `main.tex:477-484`) | `starBranchedGraph_max_avgIsomorphicAccuracy`, `starBranchedGraph_one_one_eq_half` | Exact maximal average accuracy `γ_SB(k, β) = (β + 1) / (k * β + 1)` for `k ≥ 2` (or `β = 0`), plus `k = 1, β = 1` edge-case theorem |
| §4.2 (`eq:gamma_th_CL`, `main.tex:486-493`) | `circularLadder_avgIsomorphicAccuracy_eq` | Universal exact average accuracy `γ_CL(c) = 1 / (2 * c)` for every `c ≥ 1` and every algorithm `Φ` |
| §S1.2 (`eq:normalization_1`, `eq:normalization`, `main.tex:685-703`) | `ugMatrixX_sum_regular`, `dgMatrixX_sum_regular`, `approxNormFactor`, `approxNormFactorMax` | Exact regular-graph grand-sum growth factor `4 d_A d_B` per GASM iteration |

## Formalization Notes

1. **Domain of the star-branched accuracy formula (Eq. (27), `main.tex:480`, `arXiv:2409.20212`):**
   Section 4.2 states $\gamma_{\mathrm{SB}} = (\beta + 1)/(k\beta + 1)$ for a star-branched graph
   with $k$ branches of length $\beta$. This formula holds whenever $k \ge 2$ (or trivially when
   $\beta = 0$), which covers all genuine multi-branched stars (`starBranchedGraph_max_avgIsomorphicAccuracy`).
   In the degenerate single-branch case $k = 1$ with $\beta \ge 1$, the graph $S_{1,\beta}$ is a
   path $P_{\beta+1}$, which acquires an additional end-to-end reversal involution exchanging the
   center with the leaf and reducing the orbit count. In particular, for $k = 1, \beta = 1$
   ($S_{1,1} \cong K_2$), the graph is vertex-transitive and every unlabeled matching algorithm
   attains exact average accuracy $1/2$ rather than $(1 + 1)/(1 \cdot 1 + 1) = 1$, formally proved
   in `Papers.arxiv_2409_20212.starBranchedGraph_one_one_eq_half`.

2. **Zero-based iteration indexing:**
   The paper indexes vertex score matrices starting at $k = 1$ ($X_1$ for initialization, $X_2$ for
   the first update). To avoid natural-number subtraction truncation, the Lean definitions
   (`ugScoreX`, `ugMatrixX`, `dgScoreX`, `dgMatrixX`) are indexed by `t : ℕ`, where `t` corresponds
   to paper iteration $k = t + 1$ (`t = 0` is $X_1$ and `t = 1` is $X_2$).

3. **All-pairs propagation radius vs. stopping heuristic (Eq. (24), `main.tex:358-361`):**
   We formalize the exact undirected walk-distance propagation theorem
   `incidenceGram_pow_pos_iff_dist_le`: $((R R^\top)^t)_{u,v} > 0 \iff \operatorname{dist}(u,v) \le t$.
   Full all-pairs propagation across both graphs therefore occurs at $t \ge \max(\Delta_A, \Delta_B)$,
   whereas the paper's practical stopping rule $\tilde{k} = \min(\Delta_A, \Delta_B)$
   is a heuristic criterion rather than an exact all-pairs reachability threshold.

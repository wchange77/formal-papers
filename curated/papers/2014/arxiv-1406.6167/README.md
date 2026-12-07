# Receding Horizon Control Based Consensus Scheme in General Linear Multi-Agent Systems (`arXiv:1406.6167v1`)

Formalization in Lean 4 of Huiping Li and Weisheng Yan, *Receding Horizon Control Based Consensus
Scheme in General Linear Multi-agent Systems* (`arXiv:1406.6167v1`, submitted `2014-06-24`),
verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero extra or custom axioms.

## Formalization Notes

Notes and formal counterexamples accompanying the Lean 4 formalization of Huiping Li and Weisheng
Yan, *Receding Horizon Control Based Consensus Scheme in General Linear Multi-agent Systems*
(`arXiv:1406.6167v1`, submitted `2014-06-24`,
`Consensus_RHC_one_column.tex`).
Every counterexample below satisfies all standing assumptions of the paper (controllable `(A, B)`,
positive definite `Q, QN, R`, `0 < N`, loopless digraph with positive out-degrees) and is proved
in [`Errata.lean`](Papers/arxiv_1406_6167/Errata.lean), [`ErrataSufficient.lean`](Papers/arxiv_1406_6167/ErrataSufficient.lean), or
[`Examples.lean`](Papers/arxiv_1406_6167/Examples.lean) under standard Lean axioms.

### Summary of Statement Discrepancies

1. **Positive out-degree guard in graph normalization (Section 3 eq. (12) and Section 4.1
   Lemma 2)**: Dividing by `|\mathcal{N}_i|` (`R_i / |\mathcal{N}_i| = R`
   and `\tilde{\mathcal{A}} = \mathrm{diag}(1/|\mathcal{N}_1|, \dots, 1/|\mathcal{N}_M|) \mathcal{A}`)
   presupposes that every agent has at least one neighbor (`0 < G.outDegree i`). For example, a
   directed out-star `0 → 1, 0 → 2` (or reverse rooted spanning tree) has sink vertices of
   out-degree `0`. The formalization states `hdeg : ∀ i, 0 < G.outDegree i` explicitly wherever
   normalized matrices or decoupled `R_i = d_i • R` weights appear.

2. **Remark 1 neighbor-dispersion constant (Section 3)**: Remark 1 rewrites
   `\sum_{j \in \mathcal{N}_i} a_{ij} \lVert \hat{x}_i - x_j \rVert_{Q_i}^2` as
   `|\mathcal{N}_i| \lVert \hat{x}_i - \mathrm{ave}(x_{-i}) \rVert_{Q_i}^2`, omitting the additive
   neighbor-dispersion sum `\sum_{j \in \mathcal{N}_i} a_{ij} \lVert x_j - \mathrm{ave}(x_{-i}) \rVert_{Q_i}^2`.
   Because that extra sum does not depend on the predicted trajectory `\hat{x}_i` or control
   sequence `\hat{U}_i`, Problem 1 has the same optimal solutions; `sum_adj_quad_sub_eq_neighborAvg`
   in [`RHC.lean`](Papers/arxiv_1406_6167/RHC.lean) states the exact algebraic identity.

3. **Theorem 2: feedback gain sign convention** (`erratum_thm2_gain_sign_counterexample`):
   Theorem 2 writes the closed-loop mode matrix as `A - B K_i + (\lambda_i - 1) B G_i` while
   defining `K_i` and `G_i` with leading minus signs. Because Theorem 1 gives
   `u_i = \sum_j a_{ij} (K_i^{\mathrm{neg}} x_i + G_i^{\mathrm{neg}} x_j)` where
   `K_i^{\mathrm{neg}} = -K_i^{\mathrm{pos}}` and `G_i^{\mathrm{neg}} = -G_i^{\mathrm{pos}}`, the
   actual error mode block is `A - B K_i^{\mathrm{pos}} + (\lambda_i - 1) B G_i^{\mathrm{pos}}`.
   On the 2-cycle with `(A, B, Q, QN, R, N) = (2, 1, 1, 1, 1, 1)`, consensus holds (`μ = 2` mode is
   `1 / 2`), whereas inserting the signed gains produces eigenvalue `7 / 2` outside the unit disc.

4. **Theorem 2: uniform stage/terminal weights across agents**
   (`erratum_thm2_nonuniform_weights_counterexample`): If `(Q_i, Q_{iN})` varies with agent `i`, the
   closed-loop state matrix does not take a single Kronecker form `I_M ⊗ (A - B K) - \Gamma ⊗ (B G)`.
   On the 2-cycle with `(A, B, R, N) = (2, 1, 1, 1)`, `Q_0 = Q_1 = 1`, `QN_0 = 1`, `QN_1 = 2`,
   both individual mode matrices at `μ = 2` are Schur stable (`1 / 2` and `0`), yet the coupled
   trajectory from `x_0 = (1, 1)` maintains `x_0(k) - x_1(k) ≥ 1 / 6` for all `k ≥ 1`.

5. **Theorem 2: spanning-tree necessity when `1 ∉ \mathrm{spec}(A)`**
   (`erratum_thm2_necessity_counterexample`): The reduced consensus error matrix has both the nonzero
   eigenvalues `μ` of `\tilde{\mathcal{L}}` (giving `A - B K + (\mu - 1) B G`) and, whenever `\tilde{\mathcal{L}}`
   lacks a simple zero eigenvalue, an extra zero eigenvalue `μ = 0` giving `A - B K - B G`.
   Thus consensus holds universally iff (`G` has a spanning tree or `A - B K - B G` is Schur
   stable) and all nonzero-eigenvalue modes are Schur stable (`thm_iff_repaired`). On two disjoint
   2-cycles (`Fin 4`) with `(A, B, Q, QN, R, N) = (1/2, 1, 1, 1, 1, 1)`, there is no spanning tree
   yet `A - B K - B G = 3 / 4` and `A - B K + (2 - 1) B G = -1 / 4`, so consensus is achieved.
   When `1 ∈ spectrum ℝ A`, `thm_iff_necessary_of_one_mem_spectrum` proves that `1` remains an
   eigenvalue of `A - B K - B G`, restoring literal spanning-tree necessity.

6. **Lemma 3: strict vs. nonstrict Riccati monotonicity**
   (`erratum_lemma3_strict_posDef_counterexample`): Under `Q_N - P(N - 1) ≻ 0`, backward iterates
   satisfy `P(s₁) - P(s₂) ⪰ 0` for `s₁ ≤ s₂` (`posSemidef_riccatiIter_sub_of_le`) and LQR
   closed-loop Schur stability (`isSchurStable_lqrClosedLoop_of_riccatiIter_sub`) unconditionally,
   but strict definiteness `P(N - 1) - P(N - 2) ≻ 0` requires nonsingularity of `A`
   (`posDef_riccatiIter_sub_succ_of_isUnit`). When `(A, B, Q, QN, R, N) = (0, 1, 1, 2, 1, 3)`,
   `Q_N - P(2) = 1 ≻ 0`, yet `P(2) = P(1) = P(0) = 1`.

7. **Lemma 4: boundary `‖μ - 1‖ = 1` and `P(1) - P(0)` definiteness**
   (`erratum_lemma4_counterexample`, `exists_boundary_lemma_special_G_i_witness`): In the Hermitian
   LQR identity `lemma_special_G_i_identity`, the residual relative to the right-hand side of
   eq. (18) is `lbar • (P₁ - P₀) + ‖μ‖² • Kᴴ R K`. Even for controllable invertible `A` and `Q_N - P(1) ≻ 0`,
   strict positive definiteness fails on the boundary `‖μ - 1‖ = 1` (e.g. `μ = 2`, where `lbar = 0`
   and `Kᴴ R K` is rank-1 singular for 2D single-input plants). The amended lemmas establish
   `.PosSemidef` on `‖μ - 1‖ ≤ 1` and `.PosDef` on `‖μ - 1‖ < 1` (`lemma_special_G_i_posSemidef`,
   `lemma_special_G_i_posDef`, `lemma_special_G_i_posDef_of_isUnit`).

8. **Lemma 5: missing `l = 0` summand, nonsymmetry, and spectral
   radius vs. `L²` operator norm** (`erratum_lemma5_norm_counterexample`):
   - The `Δ(n)` recurrence has `-Q` as its `l = 0` inhomogeneous term, so summing from `l = 1`
     instead of `l = 0` underestimates `‖Δ(1)‖`: for 1D `(1, 1, 1, 2, 1, 2)`, `Q_N - P(1) ≻ 0`
     and `ρ(M₁) = 3 / 8`, yet `(3/8) * ‖Q_N‖ = 3 / 4 < 5 / 3 = ‖Δ(1)‖`.
   - For general matrices, `Δ(1)` need not be symmetric and a step matrix spectral radius `ρ(M(s))`
     does not bound `‖M(s)‖`: for controllable 2D `(!![0, 0; 1, 0], !![1; 0], 1, diag(4, 2), 1, 2)`,
     `Q_N - P(1) = 1 ≻ 0` and `spec(M₀) = {0}`, yet `Δ(1)` is nonsymmetric and `‖Δ(1)‖ > 1`.
   - Amended bounds `rhcDelta_euclid_bound` and `norm_rhcDelta_le_repaired` sum over
     `l ∈ Finset.range s` (`0 ≤ l < s`) using `L²` operator-norm bounds on each step matrix.

9. **Theorem 3 (eq. (17)): matrix vs. scalar norm terms and missing
   `l = 0` summand** (`erratum_thm3_counterexample`): Equation (17) mixes the matrix `Q` with scalar
   norm quantities `\Xi_i` and `‖I + B S⁻¹ Bᵀ‖_{W}` where `W` also omits `l = 0` and uses the
   spectral radius `\bar{\rho}`. On the 2-cycle with controllable 2D `(A, B)` and `Q = 10000 • 1`,
   `QN = diag(200000, 100000)`, `R = 1`, `N = 3`, `Q_N - P(2) ≻ 0` and both the literal
   matrix-quadratic and operator-norm versions of eq. (17) hold at `μ = 2`, yet the closed-loop mode
   at `μ = 2` has a real eigenvalue `< -1` and consensus fails. Repaired consensus criteria are proved
   in `col_sufficient_LTI_direct_consensus`, `col_sufficient_LTI_norm_consensus`,
   `sufficient_matrix_LTI_repaired`, and `col_sufficient_LTI_norm_repaired`.

10. **Corollary 1 (eqs. (21)–(25)): 1D auxiliary bound and `θ_i`
    threshold** (`erratum_cor1_counterexample`): The literal statement omits `l = 0` in eq. (22), drops
    the factor `b^2 / (r + b^2 p₁)` on the left-hand side, writes `a_{ci}^2` outside `(1 - a_i)^2`
    in `θ_i`, flips the sign of `(1 - \lambda_i) b^2 \delta_i(1)` in the proof, and lacks guards
    for `\mu = 1` and `b = 0`. On the 2-cycle with `(a, b, q, qN, r, N) = (-2, 2, 1, 2, 1, 1)`,
    `p(0) = 17/9 < 2 = qN` and `2 < 7 = \theta(2)` hold, yet the mode at `μ = 2` is `-10 / 9`
    and consensus fails. Repaired 1D criteria are proved in `cor_consensus_1D_repaired`,
    `cor_consensus_1D_quadratic_repaired`, and `cor_consensus_1D_theta_repaired`.

11. **Section 5.2: normalized Laplacian eigenvalues and eq. (17) matrix
    check** (`threeAgentBenchmark_normLaplacian_charpoly`,
    `threeAgentBenchmark_normLaplacian_spectrum_mem_iff`,
    `example52_repaired_thm3_fails_at_three_halves`, `example52_achievesConsensus`):
    - Section 5.2 states that the normalized Laplacian `\tilde{\mathcal{L}}` of the 3-agent digraph
      has eigenvalues `0` and `1.5 ± j 0.5`; its exact characteristic polynomial is
      `X (X - 3 / 2)^2`, so its nonzero complex eigenvalue is the repeated real root `3 / 2` and
      `3 / 2 + I / 2` is not in the spectrum.
    - At `μ = 3 / 2`, the repaired matrix-Stein test `Q - Zᵀ Z - ‖μ - 1‖² Δ₁ᵀ Π Δ₁ ≻ 0` of
      `sufficient_matrix_LTI_repaired` fails (`example52_repaired_thm3_fails_at_three_halves`),
      whereas the direct condition `col_sufficient_LTI_direct_consensus` verifies asymptotic
      consensus (`example52_achievesConsensus`).

## Source & Attribution

- **Title**: *Receding Horizon Control Based Consensus Scheme in General Linear Multi-agent Systems*
- **Author(s)**: Huiping Li, Weisheng Yan
- **Copyright**: Copyright © 2014 Huiping Li, Weisheng Yan (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1406.6167 (`arXiv:1406.6167v1`); arXiv math.OC (2014); source snapshot `Consensus_RHC_one_column.tex` (submitted `2014-06-24`).
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Conventions

- **Axioms**: Every theorem in `Papers.arxiv_1406_6167` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Standing out-degree hypothesis**: Whenever the paper divides by an agent's neighbor count (`1 / |N_i|` in the row-normalized adjacency/Laplacian matrices `tilde{A}`, `Gamma`, or `R_i / |N_i| = R`), the formalization explicitly assumes `hdeg : ∀ i, 0 < G.outDegree i`. Note that in `Digraph V` (`G.Adj i j` meaning agent `i` receives state information from `j`), `|N_i|` corresponds to `G.outDegree i`, and containing a spanning tree directed from a root agent to all agents along information-flow arcs corresponds to `G.reverse.IsQuasiStronglyConnected`.
- **Amended statements & counterexamples**: Where literal statements in `Consensus_RHC_one_column.tex` omit sign conventions, boundary/uniformity hypotheses, or the `l = 0` summand, amended versions are proved in full and explicit counterexamples on genuine carriers satisfying all standing paper assumptions are proved in [`Errata.lean`](Papers/arxiv_1406_6167/Errata.lean) and [`ErrataSufficient.lean`](Papers/arxiv_1406_6167/ErrataSufficient.lean), and documented in `## Formalization Notes`.

## Module Overview

- [`Graph.lean`](Papers/arxiv_1406_6167/Graph.lean): Adjacency, Laplacian, row-normalized adjacency/Laplacian matrices, spanning-tree spectral characterization via Tutte's directed matrix-tree theorem, unit-disc eigenvalue containment, consensus definition, and benchmark digraphs.
- [`RHC.lean`](Papers/arxiv_1406_6167/RHC.lean): Local finite-horizon RHC objective, neighbor-average identity, coupled and decoupled Riccati/auxiliary recurrences, dynamic-programming completion of squares, global optimality, and closed-loop feedback law.
- [`Consensus.lean`](Papers/arxiv_1406_6167/Consensus.lean): Closed-loop multi-agent dynamics, reduced Laplacian similarity transform, Kronecker complex Schur triangularization, and the repaired necessary and sufficient consensus criteria.
- [`SufficientConditions.lean`](Papers/arxiv_1406_6167/SufficientConditions.lean): Complex Hermitian LQR Lyapunov identity and strict/semidefinite positivity, Euclidean operator-norm auxiliary bounds, and mode-level general LTI and 1D criteria.
- [`Sufficient.lean`](Papers/arxiv_1406_6167/Sufficient.lean): Backward Riccati monotonicity, closed-loop LQR Schur stability, repaired matrix-Loewner Stein and `L²`-norm multi-agent consensus criteria, and lifted 1D consensus corollaries.
- [`Examples.lean`](Papers/arxiv_1406_6167/Examples.lean): Row-stochastic Gershgorin disc theorem and formal verification of the Section 5.1 (5-agent 1D, `N = 3`) and Section 5.2 (3-agent 2D, `N = 10`) numerical studies.
- [`Errata.lean`](Papers/arxiv_1406_6167/Errata.lean): Six formal counterexample theorems covering Sections 4.1–4.2 (Theorem 2 and Lemmas 3–5).
- [`ErrataSufficient.lean`](Papers/arxiv_1406_6167/ErrataSufficient.lean): Formal counterexample theorems covering Section 4.2 Theorem 3 and Section 4.3 Corollary 1.

## Source Correspondence

| Source Reference (`Consensus_RHC_one_column.tex`) | Lean Declaration(s) | Notes |
|:--- |:--- |:--- |
| Section 2 (`adjMatrix`, `laplacianMatrix`) | `adjMatrix`, `laplacianMatrix`, `toDirectedMultigraph` | Built on `Digraph` and `Matrix.outLaplacian` |
| Section 2, Lemma 1 | `isRoot_zero_charpoly_laplacianMatrix`, `lem_spanning_tree`, `laplacianMatrix_mulVec_eq_zero_iff_const` | Spanning tree iff `0` is a simple eigenvalue |
| Section 2, Definition 1 | `AchievesConsensus`, `achievesConsensus_iff`, `achievesConsensus_iff_norm` | Asymptotic state agreement in `V → n → ℝ` / `EuclideanSpace` |
| Section 3, Problem 1 (eq. (2)) | `rhcCost`, `rhcCost_zero`, `rhcCost_succ_shift` | Local finite-horizon quadratic objective |
| Section 3, Remark 1 | `neighborAvg`, `sum_adj_quad_sub_eq_neighborAvg` | Includes constant neighbor-dispersion sum |
| Section 3, Theorem 1 (eqs. (3)–(5)) | `rhcP`, `rhcDelta`, `rhcGainK`, `rhcGainG`, `rhcOptTraj`, `rhcOptControl`, `rhcCost_eq_completion_of_squares`, `rhcCost_rhcOptControl_le`, `rhcCost_eq_opt_iff`, `rhcFeedbackLaw` | Optimal trajectory, global optimality, uniqueness, feedback law |
| Section 3, eqs. (12)–(14) | `rhcP_smul_eq_riccatiIter`, `rhcDelta_smul_eq`, `rhcGainK_smul_eq`, `rhcGainG_smul_eq`, `rhcFeedbackLaw_smul_eq`, `rhcFeedbackLaw_smul_eq_neighborAvg` | Decoupled RDE and gains under `R_i = d_i • R` |
| Section 4.1, Lemma 2 | `normAdjMatrix`, `normLaplacianMatrix`, `sum_normAdjMatrix_eq_one`, `normLaplacianMatrix_rootMultiplicity_zero_eq_one_iff`, `lemma_new_graph` | Row-stochasticity and spanning-tree characterization |
| Section 4.1, Theorem 2 (eq. (15)) | `rhcGainKPos`, `rhcGainGPos`, `reducedLaplacian`, `consensusErrorMatrix`, `thm_iff_repaired`, `thm_iff_sufficient`, `thm_iff_necessary_of_one_mem_spectrum` | Repaired gain signs, uniform weights, and `λ = 0` mode |
| Section 4.2, Lemma 3 | `posSemidef_riccatiIter_sub_of_le`, `posDef_riccatiIter_sub_succ_of_isUnit`, `isSchurStable_lqrClosedLoop_of_riccatiIter_sub` | Nonincreasing Riccati iterates and LQR Schur stability |
| Section 4.2, Lemma 4 (eq. (18)) | `hermitian_lyap_lqr_sub_eq`, `lemma_special_G_i_posSemidef`, `lemma_special_G_i_posDef`, `lemma_special_G_i_identity`, `lemma_special_G_i_posDef_of_isUnit` | Closed-unit-disc vs. open-unit-disc definiteness |
| Section 4.2, Lemma 5 | `rhcDelta_euclid_bound`, `rhcDeltaStepMatrix`, `norm_rhcDelta_le_repaired` | `L²` operator-norm bound with `0 ≤ l < s` |
| Section 4.2, Theorem 3 (eqs. (16)–(17)) | `col_sufficient_LTI_direct`, `col_sufficient_LTI_norm`, `col_sufficient_LTI_direct_consensus`, `col_sufficient_LTI_norm_consensus`, `sufficient_matrix_LTI_repaired`, `col_sufficient_LTI_norm_repaired` | Repaired direct quadratic, matrix-Stein, and operator-norm forms |
| Section 4.3, Corollary 1 (eqs. (20)–(25)) | `riccati1D`, `delta1D`, `theta1D`, `cor_consensus_1D`, `cor_consensus_1D_repaired`, `cor_consensus_1D_quadratic_repaired`, `cor_consensus_1D_theta_repaired` | Repaired 1D modulus, quadratic, and `theta1D` threshold forms |
| Section 5.1 (5-agent 1D study, `N = 3`) | `example51Digraph`, `example51_controllable`, `example51_riccati_gap`, `example51_achievesConsensus` | Verified via `cor_consensus_1D_repaired` and Gershgorin disc bound |
| Section 5.2 (3-agent 2D study, `N = 10`) | `threeAgentBenchmarkDigraph`, `example52_controllable`, `example52_riccati_gap`, `threeAgentBenchmark_normLaplacian_charpoly`, `example52_repaired_thm3_fails_at_three_halves`, `example52_achievesConsensus` | Verified via `col_sufficient_LTI_direct_consensus` |

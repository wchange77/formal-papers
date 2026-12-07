# Formalization of `arXiv:2111.08471v1`

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all definitions, lemmas, theorems, and examples from Jin Zhang, Lu Liu, Haibo Ji, and Xinghu Wang, *Optimal Output Consensus of Heterogeneous Linear Multi-Agent Systems Over Weight-Unbalanced Directed Networks*. All theoretical results (Lemmas 1–6, Theorems 1–2, and all problem-equivalence and auxiliary lemmas) hold cleanly under the paper's standing Assumptions 1–3 (and detectability for Theorem 2); Section V numerical examples have five concrete arithmetic/structural discrepancies documented in `## Formalization Notes` and proved in [Examples.lean](Papers/arxiv_2111_08471/Examples.lean).

## Formalization Notes

Every theoretical lemma and theorem in `arXiv:2111.08471v1` (Lemmas 1–6, Theorems 1–2, and all equilibrium/equivalence claims) holds cleanly as stated under Assumptions 1–3 (plus detectability in Theorem 2). Five numerical/algebraic discrepancies appear in the illustrative examples of Section V (`arXiv.tex`); each is accompanied by a compiling formal disproof and an exact verified repair in [Examples.lean](Papers/arxiv_2111_08471/Examples.lean) inside `namespace Papers.arxiv_2111_08471`.

### 1. Example 1 RLC Input Matrix `B_i` Entry `(3, 2)` (`arXiv.tex:565, 578-582`, eq. `(32)`)

- **Compiled statement**: Equation `(32)` writes `B_i(3, 2) = 1 / L_i` while simultaneously giving the KVL inductor equation `x_{i1} = x_{i2} + L_i ẋ_{i3} + R_{i2}(x_{i3} - u_{i2})` (also consistent with `Fig_RLC` in `RLC.pdf`).
- **Note**: Solving the KVL equation for `ẋ_{i3}` yields `(R_{i2} / L_i) u_{i2}` rather than `(1 / L_i) u_{i2}`, so `B_i(3, 2) = R_{i2} / L_i` whenever `R_{i2} ≠ 1` (e.g. agents 2, 3, 4 in Table 1).
- **Formalization**:
  - Equivalence between KCL/KVL and `rlcA i *ᵥ x + rlcB_kvl i *ᵥ u`: `rlc_kvl_matches_dynamics`, `rlc_kvl_iff_dynamics`.
  - Disproof at agent 2 (`i = 1`, `R_{2,2} = 2`, `L_2 = 2`, `x = 0`, `u = ![0, 1]`): `rlcB_printed_fails_kvl`.

### 2. Example 1 Global Optimal Output `y*` (`arXiv.tex:617-620, 636, 689`)

- **Compiled statement**: With `f_1(y) = 0.2y^2 - 2y + 1`, `f_2(y) = 0.4y^2 + y + 2`, `f_3(y) = 0.6y^2 - 3y - 1`, `f_4(y) = 0.8y^2 + y + 1`, the text states `y* = 1.5`.
- **Note**: The global objective is `∑ f_i(y) = 2 y^2 - 3 y + 3`, whose unique minimizer is `y* = 3 / 4 = 0.75 ≠ 1.5` (noting `f'(y) = 4y - 3`, whereas `1.5` would correspond to `2y - 3 = 0`).
- **Formalization**:
  - Exact minimizer and disproof of `y* = 1.5`: `ex1Cost_assump`, `ex1_yStar_eq`, `ex1_yStar_ne_printed`.

### 3. Example 1 Regulator Triplets `(Υ_i, Φ_i, Ψ_i)` (`arXiv.tex:637-645`)

- **Compiled statement**: Section V lists specific matrices `(Υ_i, Φ_i, Ψ_i)` for `i = 1, 2, 3, 4` as solutions to `(5)` for Example 1.
- **Note**: All four printed triplets fail `B_i Υ_i = Ψ_i` (already in the `(1, 1)` entry: e.g. for agent 1, `(B_1 Υ_1)_{1,1} = (1/2)·8 + 1·(-1) = 3 ≠ 1 = (Ψ_1)_{1,1}`), under both `rlcB_kvl` and `rlcB_printed`. Assumption 3 still holds for both systems, and explicit valid triplets for `ex1Sys_kvl` exist: `Υ_i = [R_{i1}(C_{i1} + C_{i2}), -C_{i2}]ᵀ`, `Φ_i = [-1, C_{i2} R_{i2} / L_i]ᵀ`, `Ψ_i = [1, 1, -C_{i2} R_{i2} / L_i]ᵀ`.
- **Formalization**:
  - Disproof for all 4 agents under both matrices: `ex1_printed_triplets_fail`.
  - Assumption 3 and exact valid triplets: `ex1Sys_kvl_assumpRegulator`, `ex1Sys_printed_assumpRegulator`, `ex1_valid_triplets`.

### 4. Example 1 State-Feedback Gain `K_1` (`arXiv.tex:646-652`)

- **Compiled statement**: The printed gain `K_1 = [[1, 2, -2], [-1, 0, 1]]` (`i = 0`) is stated to make `A_1 - B_1 K_1` Hurwitz stable.
- **Note**: With `R_{12} = 1`, `rlcB_kvl 0 = rlcB_printed 0`, and `A_1 - B_1 K_1` has characteristic polynomial `λ^3 + (2/3)λ^2 + (1/2)λ + 1/2`. Its Routh–Hurwitz minor product satisfies `(-trace) · a_2 - det(-M) = (2/3)(1/2) - 1/2 = -1/6 < 0`, so two eigenvalues have positive real part (printed gains `K_2, K_3, K_4` are Hurwitz). Replacing `K_1` by `ex1K1_valid = [[1, 0, 0], [0, -2, 2]]` restores Hurwitz stability for all four agents.
- **Formalization**:
  - Cubic Routh–Hurwitz disproof for `K_1` and verification of `K_2, K_3, K_4`: `ex1_printed_K1_not_hurwitz`, `ex1_printed_K_tail_hurwitz`.
  - Verified stabilizing replacement and admissible parameters: `ex1K_valid_hurwitz`, `ex1_stateFeedbackParams`.

### 5. Example 2 Cost Functions (`arXiv.tex:695-702`)

- **Compiled statement**: Example 2 gives `f_1(y) = sin(0.2y - π/2)`, `f_2(y) = 0.2 cos(ln(y^2 + 4) - 0.2)`, `f_3(y) = 0.1(y + 0.3)^2 + 0.2(y - 2)^2`, `f_4(y) = 0.4 y^2 ln(5 + y^2)`, `f_5(y) = 0.2 y^2 (ln(y^2 + 1) + 1)`, and `f_6(y) = 0.3 y^2 / √(y^2 + 5)`, stating that Assumption 1 holds.
- **Note**: Only `f_3` satisfies Assumption 1 globally on `ℝ`:
  - `f_1`, `f_2`, and `f_6` are nonconvex on `ℝ` (hence fail global strong convexity for any `m_i ≥ 0`).
  - `f_4` and `f_5` have unbounded `f_i''(y) ∼ c ln|y|` as `|y| → ∞`, so their gradients are not globally Lipschitz on `ℝ` for any `M_i`.
  - Replacing `{f_1, f_2, f_4, f_5, f_6}` by strongly convex `C^{1,1}` quadratics preserving `f_3` yields a valid `AssumpCost` family with exact minimizer `y* = 37 / 200` (near `y = 0`, `f_1, f_4, f_5, f_6` are locally strongly convex with `f_i''(0) > 0`, whereas `f_2` is strictly locally concave with a strict local maximum at `y = 0`, since `f_2'(0) = 0` and `f_2''(0) = -0.1 sin(ln 4 - 0.2) < 0`; all printed digraph, matrix-triplet, `K_i`, and `H_i` data in Example 2 verify without discrepancy).
- **Formalization**:
  - Positive check of `f_3` and full Example 2 system/controllers: `ex2Cost3_valid`, `ex2Graph_assump`, `ex2_leftEigenvector`, `ex2_printed_triplet_valid`, `ex2K_hurwitz`, `ex2H_hurwitz`, `ex2Sys_assumpRegulator`, `ex2Sys_detectable`, `ex2OutputFeedbackParams`.
  - Global counterexamples on `ℝ`: `ex2Cost1_not_convex`, `ex2Cost1_not_strongConvex`, `ex2Cost2_not_convex`, `ex2Cost2_not_strongConvex`, `ex2Cost6_not_convex`, `ex2Cost6_not_strongConvex`, `ex2Cost4_not_lipschitzGrad`, `ex2Cost5_not_lipschitzGrad`, `ex2Cost_printed_fails_assump`.
  - Amended Assumption 1 quadratic objective: `ex2Cost_repaired`, `ex2Cost_repaired_assump`, `ex2_repaired_yStar_eq`.

## Source & Attribution

- **Title**: *Optimal Output Consensus of Heterogeneous Linear Multi-Agent Systems Over Weight-Unbalanced Directed Networks*
- **Author(s)**: Jin Zhang, Lu Liu, Haibo Ji, Xinghu Wang
- **Copyright**: Copyright © 2021 Jin Zhang, Lu Liu, Haibo Ji, Xinghu Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.08471 (`arXiv:2111.08471v1`); DOI: https://doi.org/10.1109/TCYB.2022.3191938; arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `arXiv:2111.08471v1` (`arXiv.tex`), published as DOI `10.1109/TCYB.2022.3191938`.
- **Simulation plots**: Closed-form and Lyapunov-based exponential convergence and algebraic verifications for Section V are formalized; numerical ODE trajectory plots in Figs. 3, 5, and 6 are outside theorem-proving scope.

## Module Map

All declarations live in `namespace Papers.arxiv_2111_08471` and are re-exported by [Papers/arxiv_2111_08471.lean](Papers/arxiv_2111_08471/).

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2111_08471/Defs.lean) | Problem `(3)`–`(4)`, Assumptions 1–3, Regulator `(5)`, Closed-loop `(2)+(6)`, `(2)+(29)` | `HeteroMAS`, `AssumpCost`, `AssumpGraph`, `AssumpRegulator`, `IsRegulatorTriplet`, `StateFeedbackParams`, `OutputFeedbackParams`, `IsStateFeedbackSol`, `IsOutputFeedbackSol` |
| [DigraphLaplacian.lean](Papers/arxiv_2111_08471/DigraphLaplacian.lean) | Section II-A, Lemma 1 (`graph theory lemma`), Section III-A spectral gap | `leftEigenvector`, `symWeightedLaplacian`, `spectralGap`, `spectralGap_pos`, `tendsto_exp_neg_outLaplacian` |
| [ConverseLyapunov.lean](Papers/arxiv_2111_08471/ConverseLyapunov.lean) | Section II-D finite-horizon converse-Lyapunov functional | `converseLyap`, `converseLyap_bounds`, `converseLyap_traj_deriv`, `converseLyap_continuousOn` |
| [MatrixAndPerturbed.lean](Papers/arxiv_2111_08471/MatrixAndPerturbed.lean) | Section II-C–D, Lemmas 2–4, ISS comparison helpers | `lemma2_trace_vec`, `lemma2_trace_outer`, `lemma3_vec_triple`, `lemma4_perturbed_exp_stable`, `iss_norm_sq_exp_decay_tail` |
| [ProblemAndEquilibrium.lean](Papers/arxiv_2111_08471/ProblemAndEquilibrium.lean) | Problem equivalence `(3) ↔ (4)`, Lemma 5, Lemma 6 | `yStar`, `isMinOn_liftCost_consensusSet_iff_eq_yStar`, `lemma5_regulator_triplets`, `lemma6_equilibrium_optimality` |
| [EstimatorLyapunov.lean](Papers/arxiv_2111_08471/EstimatorLyapunov.lean) | Closed-form estimator `(6d)`/`(29)`, invariant `rᵀ v = 0`, Hurwitz Lyapunov bounds | `z_sol_eq_exp_neg_outLaplacian`, `inv_exp_neg_outLaplacian_diag_sub_inv_r_exp_converges`, `sum_leftEigenvector_smul_v_eq_zero`, `exists_posDef_lyapunov_neg_one` |
| [LyapunovEnergy.lean](Papers/arxiv_2111_08471/LyapunovEnergy.lean) | Shared energies `V₁`, `V₂`, derivative bounds, ISS closure | `V1_lyap`, `V2_lyap`, `V1_lyap_deriv_bound`, `pert_iss_exp_decay` |
| [StateFeedback.lean](Papers/arxiv_2111_08471/StateFeedback.lean) | Section III-A Steps 1–3 and Theorem 1 | `nominal_stateFeedback_exp_stable`, `exists_stateFeedbackSol`, `stateFeedback_exp_converges_of_gains`, `theorem1_state_feedback` |
| [OutputFeedback.lean](Papers/arxiv_2111_08471/OutputFeedback.lean) | Section III-B and Appendix proof of Theorem 2 | `IsOutputNominalEquilibrium`, `output_equilibrium_coincides`, `nominal_outputFeedback_exp_stable`, `exists_outputFeedbackSol`, `theorem2_output_feedback` |
| [Examples.lean](Papers/arxiv_2111_08471/Examples.lean) | Section V Examples 1–2 (`RLC.pdf`, `Fig_topology1`, `Fig_topology`) | `rlc_kvl_iff_dynamics`, `ex1Graph_assump`, `ex1_yStar_eq`, `ex1_valid_triplets`, `ex1K_valid_hurwitz`, `ex2Graph_assump`, `ex2_printed_triplet_valid`, `ex2Cost_repaired_assump`, `ex2OutputFeedbackParams` |

## Main Results

- **Digraph spectral & semigroup theory** (`lemma 1` / `graph theory lemma`): Under `AssumpGraph A`, `A.outLaplacian` admits a unique normalized positive left zero-eigenvector `r` (`leftEigenvector A`), the symmetrized matrix `(R L + Lᵀ R) / 2` has simple zero eigenvalue and strictly positive spectral gap `spectralGap A r` (`spectralGap_pos`), and `exp(-t L)` has strictly positive entries and converges exponentially to `1_N rᵀ` (`tendsto_exp_neg_outLaplacian`).
- **Kronecker identities & converse Lyapunov** (`lemma 2`, `lemma 3`, `lemma 4`): Proven over arbitrary finite index types (`lemma2_trace_vec`, `lemma2_trace_outer`, `lemma3_vec_triple`) and general real Hilbert spaces via `converseLyap` (`lemma4_perturbed_exp_stable`).
- **Optimization equivalence & regulator solvability** (`lemma_matrix equations`, `Lemma equilibrium point`): `yStar` uniquely minimizes `liftCost` over `consensusSet A q`, Assumption 3 yields regulator triplets `(Υ_i, Φ_i, Ψ_i)` (`lemma5_regulator_triplets`), and any nominal equilibrium with `∑ i, r_i v̄_i = 0` achieves `C_i x̄_i = y*` (`lemma6_equilibrium_optimality`).
- **Distributed state-feedback consensus** (`Theorem 1`): `theorem1_state_feedback` proves the existence of gains `γ₁, γ₂ > 0`, global closed-loop solutions on `[0, ∞)` from all `(x₀, ρ₀)` (`exists_stateFeedbackSol`), and exponential convergence `‖Y(t) - 1_N ⊗ y*‖ ≤ K exp(-α t)` under `AssumpCost`, `AssumpGraph`, and `AssumpRegulator`.
- **Observer-based output-feedback consensus** (`theorem 2`): `theorem2_output_feedback` extends Theorem 1 with detectability to obtain admissible `OutputFeedbackParams`, global solutions on `[0, ∞)` from all `(x₀, x̂₀, ρ₀)` (`exists_outputFeedbackSol`), and joint exponential convergence of both `Y(t) → 1_N ⊗ y*` and `x(t) - x̂(t) → 0`.
- **Illustrative examples & formalization notes**: All five numerical/structural discrepancies in Section V (Examples 1 and 2 of `arXiv:2111.08471v1`) are proved by explicit counterexamples alongside exact verified repairs in `Examples.lean` and cataloged in `## Formalization Notes`.

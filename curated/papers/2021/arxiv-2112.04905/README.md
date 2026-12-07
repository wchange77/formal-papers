# i-SpaSP: Structured Neural Pruning via Sparse Signal Recovery

Formalization in Lean 4 of **i-SpaSP: Structured Neural Pruning via Sparse Signal Recovery**
(`arXiv:2112.04905v1`, `i-SpaSP_l4dc2022.tex`) by Cameron R. Wolfe
and Anastasios Kyrillidis.

## Formalization Notes

All notes below refer to the compiled source `i-SpaSP_l4dc2022.tex`
(`arXiv:2112.04905v1`: Cameron R. Wolfe and Anastasios Kyrillidis, *i-SpaSP: Structured Neural
Pruning via Sparse Signal Recovery*). All counterexamples and amended theorems are formalized
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2112_04905`.

### Summary of Statement and Proof Discrepancies

1. **Appendix B.2 intermediate inequality in the proof of Lemma 1**
   - **Location**: `i-SpaSP_l4dc2022.tex:990-999` (Appendix B.2).
   - **Note**: Step `(ii)` of the intermediate bound in Appendix B.2 asserts
     `‖μ(H) - b_s‖_2 ≤ 2 ‖μ(H) - b‖_2 = 2 ‖μ(H) - μ(H)|_{\Omega^\star}‖_2`, invoking the
     inequality `‖b - b_s‖_2 ≤ ‖b - μ(H)‖_2` on the grounds that `b_s` is the best $s$-sparse
     approximation to `b = μ(H)|_{\Omega^\star}`. However, `μ(H)` need not be $s$-sparse, so
     this intermediate comparison fails in general.
   - **Counterexample**: `Papers.arxiv_2112_04905.prune_full_ds_counterexample`
     (`Papers/arxiv_2112_04905/TwoLayerConvergence.lean`) exhibits a 3-neuron orthonormal-column
     two-layer ReLU instance (`W^{(1)} = I_3`, `H = [1, 1, 0]^⊤`, `s = 1`, `\mathcal{S} = ∅`)
     for which `\Omega^\star = {0, 1}` gives `2 ‖μ(H) - μ(H)|_{\Omega^\star}‖_2 = 0`, while
     `|\mathcal{S}'| ≤ 1` forces `‖μ(H) - μ(H)|_{\mathcal{S}'}‖_2 = 1 > 0`.
   - **Resolution**: Lemma 1 itself holds unconditionally with the exact
     stated constants (`(0.444)^t` and `14 + 7 / √s`). In
     `Papers.arxiv_2112_04905.iSpaSP_one_step_hidden_res_bound`,
     `Papers.arxiv_2112_04905.iSpaSP_hidden_res_bound_sharp`, and
     `Papers.arxiv_2112_04905.iSpaSP_hidden_res_bound`, the best $s$-sparse approximation `b_s`
     is instead compared against the genuinely $s$-sparse vector `μ(Z)|_{\Omega^\star}`, yielding
     the one-step noise coefficient `8/3 + √2 ≈ 4.081` on `‖μ(E)‖_2` (which unrolls to
     `(24 + 9√2)/7 ≈ 5.247 ≤ 14`).

2. **Quantifier convention in Lemma 3**
   - **Location**: `i-SpaSP_l4dc2022.tex:388-392` (Section 5) and lines `1094-1109` (Appendix B.4).
   - **Note**: The literal statement of Lemma 3 in Section 5 reads: *"Assume `H` is
     $p$-row-compressible with magnitude `R`, where `H = Z + E` for $s$-row-sparse `Z` and
     arbitrary `E`. Then `‖μ(E)‖_1 ≤ R s^{1 - 1/p} / (1/p - 1)`."* Taken literally as a universal
     statement over all $s$-row-sparse decompositions `H = Z + E`, the bound is false because
     `Z = 0`, `E = H` is always a valid $s$-row-sparse decomposition.
   - **Counterexample**: `Papers.arxiv_2112_04905.noise_bound_universal_counterexample` and
     `Papers.arxiv_2112_04905.not_noise_bound_universal`
     (`Papers/arxiv_2112_04905/CompressibleBounds.lean`) construct a `(1/2)`-row-compressible
     `2 × 1` ReLU hidden layer `H = [2, 1/2]^⊤` (`R = 2`, `s = 1`) with `Z = 0`, `E = H`, where
     `‖μ(E)‖_1 = 5/2 > 2 = R s^{1 - 1/p} / (1/p - 1)`.
   - **Formalization**: As used in Appendix B.4 (`i-SpaSP_l4dc2022.tex:1095-1108`), the intended theorem
     asserts the existence of an optimal $s$-row-sparse decomposition `H = Z + E` (namely
     `Z = H_{\mathcal{D}, :}` supported on the top-$s$ rows `\mathcal{D}` of `μ(H)`). This is
     proved constructively in `Papers.arxiv_2112_04905.bestSparseRowDecomp_noise_bound` and
     `Papers.arxiv_2112_04905.exists_rowSparse_decomp_noise_bound`, which suffices for
     Theorem 4 (`Papers.arxiv_2112_04905.iSpaSP_final_bound_of_t`, `iSpaSP_final_bound`).

3. **ReLU triangle step `(ii)` in Appendix B.5**
   - **Location**: `i-SpaSP_l4dc2022.tex:1148-1152` (Appendix B.5).
   - **Note**: Step `(ii)` writes `‖μ(σ(U) - σ(U'))‖_1 ≤ ‖μ(σ(U - U'))‖_1`, reversing
     the valid subadditivity direction (`σ(a) - σ(b) ≤ σ(a - b)` fails when `a < b`).
   - **Counterexamples**: `Papers.arxiv_2112_04905.relu_colSum_sub_not_le_relu_sub` (using
     `1 × 1` matrices `U = [0]`, `U' = [1]`) and
     `Papers.arxiv_2112_04905.relu_colSum_sub_not_le_relu_sub_network` (using an explicit
     pruned ReLU layer `U = W H = 0`, `U' = W_{:, S} H_{S, :} = 1` in
     `Papers/arxiv_2112_04905/MultiLayerNetwork.lean`) both prove
     `‖μ(σ(U - U'))‖_1 = 0 < 1 = ‖μ(σ(U) - σ(U'))‖_1`.
   - **Formalization**: Because ReLU is $1$-Lipschitz (`|σ(a) - σ(b)| ≤ |a - b|`), the combined bound
     across steps `(ii)–(iii)` holds directly without passing `σ` inside the difference:
     `‖μ(σ(A) - σ(B))‖_1 ≤ ‖vec(σ(A) - σ(B))‖_1 ≤ ‖vec(A - B)‖_1`
     (`Papers.arxiv_2112_04905.vecL1Norm_colSum_reluMatrix_sub_le`).

4. **Multi-layer indexing, error propagation, and weight-product order in Theorem 5 and Equation (3)**
   - **Location**: `i-SpaSP_l4dc2022.tex:415-436` (Section 5) and `1115-1174` (Appendix B.5).
   - **Discrepancies**:
     1. Section 5 (`i-SpaSP_l4dc2022.tex:416-418`) starts hidden indices at `H^{(1)} = σ(W^{(0)} X)`
        and writes `H^{(\ell)} = σ(W^{(\ell)} H^{(\ell - 1)})`, while Appendix B.5
        (`i-SpaSP_l4dc2022.tex:1116-1121`) uses `L` hidden layers `H^{(0)}, ..., H^{(L - 1)}`
        with `H^{(0)} = σ(W^{(0)} X)`, `H^{(\ell)} = σ(W^{(\ell)} H^{(\ell - 1)})` for
        `1 ≤ \ell < L` (matching `U^{(\ell)} = W^{(\ell)} H^{(\ell - 1)}`), and linear output
        `H^{(L)} = W^{(L)} H^{(L - 1)}`.
     2. Appendix B.5 (`i-SpaSP_l4dc2022.tex:1126, 1151`) defines `V_t^{(\ell)}` using dense
        previous-layer activations `H^{(\ell - 1)}` instead of pruned activations
        `\tilde{H}^{(\ell - 1)}`, omitting the `W^{(\ell)} Δ^{(\ell - 1)}` propagation term
        (which adds `1` to `√d (14 + 7 / √s)` at each step and contributes a `(15/14)^{L - 1}`
        constant factor).
     3. Equation (3) (`i-SpaSP_l4dc2022.tex:423, 1167, 1172`) writes the
        weight-norm product for layer `i` as the prefix `\prod_{j=1}^{L-i} ‖vec(W^{(j)})‖_1`
        rather than the forward causal suffix `\prod_{j=i+1}^{L-1} ‖vec(W^{(j)})‖_1`.
   - **Resolution**: Using Appendix B.5's consistent `0`-indexed hidden layers `0 ≤ k < L`,
     `Papers.arxiv_2112_04905.multiLayer_causal_bound` establishes the exact forward-propagation
     bound with causal suffix product `multiLayerErrorSumCausal` (and prefactor
     `2 (15/14)^{L-1} R_{max}`). Moreover, because each hidden weight matrix `W^{(j+1)}` obeys the
     RIP hypothesis (`‖vec(W^{(j+1)})‖_1 ≥ √(9/10)`),
     `Papers.arxiv_2112_04905.multiLayerErrorSumCausal_le_written` and
     `Papers.arxiv_2112_04905.multiLayer_written_bound` prove that Equation (3) with
     the written prefix product `multiLayerErrorSumWritten` also holds up to the depth-dependent
     constant `2 (15/14)^{L-1} (10/9)^L R_{max}` (independent of `s`, `d`, `X`, and the weight
     matrices).

## Source & Attribution

- **Title**: *i-SpaSP: Structured Neural Pruning via Sparse Signal Recovery*
- **Author(s)**: Cameron R. Wolfe, Anastasios Kyrillidis
- **Copyright**: Copyright © 2021 Cameron R. Wolfe, Anastasios Kyrillidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.04905 (`arXiv:2112.04905v1`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, construction, lemma, and theorem in `arXiv:2112.04905v1`
(Sections 2, 4, 5 and Appendix B) is formalized with zero `sorry`s and proved **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`). All declarations in `Papers/arxiv_2112_04905/`
are scoped inside `namespace Papers.arxiv_2112_04905`.

- Sections 1 (Introduction), 3 (Related Work), 6 (Experimental evaluations on synthetic matrices,
  MNIST, ResNet34, MobileNetV2, and mBERT/XNLI), 7 (Conclusion), and Appendix A (Experimental
  Details) are prose/empirical benchmark sections containing no mathematical theorems to prove,
  while the theoretical decay rates for synthetic experiments (`Theorem 4`) are formalized in full.
- Four minor statement and intermediate-proof discrepancies in the source preprint (in
  Appendix B.2, Section 5 Lemma 3, Appendix B.5, and Theorem 5 / Equation (3)) are
  documented, refuted by formal counterexamples under standard Lean axioms, and repaired in
  [Formalization Notes](#formalization-notes).
- Theorem 4 in the preprint suppresses the leading constant `14 ‖W^{(1)}‖_F R` inside
  `\mathcal{O}(\cdot)`; the Lean formalization retains the exact explicit prefactor
  `(14 * ‖W1‖ * R)` in finite-`s` bounds and keeps `‖W1 s‖` explicit on the right-hand side of
  `Asymptotics.IsBigO` theorems along `Filter.atTop`.

## Reusable Background Module

Paper-independent compressed-sensing and sparse approximation theory used by this paper (following
Needell and Tropp, *CoSaMP*, 2009) was formalized in:

- [`PaperLib/Statistics/HighDimensional/CompressibleRecovery.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/HighDimensional/CompressibleRecovery.lean)
  (`PaperLib.Statistics.HighDimensional.CompressibleRecovery`): $\ell_2$ optimality of
  `Matrix.bestSparseApprox` (`Matrix.vecL2Norm_sub_bestSparseApprox_le_sparse`), restricted Gram
  bounds and Needell–Tropp's shelling energy inequality
  (`Matrix.IsRestrictedIsometry.vecL2Norm_mulVec_le_shelling`), RIP column norm bounds
  (`Matrix.IsRestrictedIsometry.col_vecL2NormSq_bounds`), `Matrix.IsPowerLawCompressible` via
  `TauCeti.decreasingRearrangement`, and the sharp $\ell_1$ tail approximation bound
  (`Matrix.vecL1Norm_sub_bestSparseApprox_le_of_isPowerLawCompressible`).

## Module Map

- [`../arxiv-2112.04905.lean`](Papers/arxiv_2112_04905/): Root umbrella module exporting all four
  paper modules.
- [`Defs.lean`](Papers/arxiv_2112_04905/Defs.lean): Preliminaries (`matrixColSum`, `matrixVec`, `matrixVecL1Norm`,
  `rowSupport`, `IsRowSparse`, `rowSubmatrix`, `colSubmatrix`, `rowMask`, `IsRowCompressible`),
  Lemma 6 (`matrixColSum_mul`, `matrixColSum_add`), two-layer ReLU architecture (`reluMatrix`,
  `twoLayerHidden`, `twoLayerNet`, `prunedLayerOutput`), Frobenius pruning objective and exact
  Fréchet gradient (`pruningObjective`, `hasFDerivAt_pruningObjective`, `autodiff_importance_eq`),
  Algorithm 1 (`iSpaSPStep`, `iSpaSPActiveSet`, `iSpaSPResidual`, `iSpaSPPrunedWeights`), and
  Assumption 1 (`SatisfiesRIPAssumption`).
- [`TwoLayerConvergence.lean`](Papers/arxiv_2112_04905/TwoLayerConvergence.lean): Appendix B.2 intermediate-step
  counterexample (`prune_full_ds_counterexample`), sharp one-step and unrolled $(2/9)^t$ hidden
  error contraction (`iSpaSP_one_step_hidden_res_bound`, `iSpaSP_hidden_res_bound_sharp`),
  Lemma 1 (`iSpaSP_hidden_res_bound`), Frobenius column-sum multiplication lemma
  (`frobenius_norm_mul_le_frobenius_mul_vecL2Norm_colSum`), and Theorem 2 (`iSpaSP_vfrob_bound`).
- [`CompressibleBounds.lean`](Papers/arxiv_2112_04905/CompressibleBounds.lean): constructive Lemma 3
  (`bestSparseRowDecomp`, `bestSparseRowDecomp_noise_bound`,
  `exists_rowSparse_decomp_noise_bound`), universal-quantifier formalization note counterexamples
  (`noise_bound_universal_counterexample`, `not_noise_bound_universal`), Theorem 4
  (`iSpaSP_final_bound_of_t`, `iSpaSP_final_bound`, `iSpaSP_final_bound_poly_rate`,
  `iSpaSP_final_bound_rate_three_quarters`, `iSpaSP_final_bound_rate_one_half`,
  `iSpaSP_final_bound_rate_one_quarter`, `iSpaSP_final_bound_isBigO`,
  `iSpaSP_final_bound_poly_isBigO`), and joint intended-domain non-vacuity
  (`exists_twoLayer_nondegenerate_compressible_instance`, `exists_twoLayer_pruning_family_instance`).
- [`MultiLayerNetwork.lean`](Papers/arxiv_2112_04905/MultiLayerNetwork.lean): multi-layer ReLU forward pass and greedy
  layer-by-layer i-SpaSP pruning (`multiLayerDenseHidden`, `multiLayerDenseOutput`,
  `multiLayerPrunedHidden`, `multiLayerPrunedOutput`, `multiLayerResidual`,
  `multiLayerResidual_one`), Appendix B.5 ReLU counterexamples (`relu_colSum_sub_not_le_relu_sub`,
  `relu_colSum_sub_not_le_relu_sub_network`) and $1$-Lipschitz repair
  (`matrixVecL1Norm_reluMatrix_sub_le`, `vecL1Norm_colSum_reluMatrix_sub_le`), Theorem 5
  (`multiLayer_causal_bound`, `multiLayerErrorSumCausal_le_written`, `multiLayer_written_bound`,
  `multiLayer_p_quarter_decay`), and concrete depth-2 witness
  (`exists_multiLayer_nondegenerate_instance`).

## Correspondence Summary

| Paper Item (`i-SpaSP_l4dc2022.tex`) | Lean Declaration (`Papers.arxiv_2112_04905.*`) | Notes |
|:--- |:--- |:--- |
| Section 2, Equation (1) | `matrixColSum`, `IsRowSparse`, `IsRowCompressible`, `twoLayerHidden`, `twoLayerNet` | Uses `Matrix`, `Matrix.IsPowerLawCompressible`, `NeuralNetwork.relu` |
| Appendix B.1, Lemma 6 | `matrixColSum_mul`, `matrixColSum_add` | Exact column-sum identities |
| Section 4, Equation (2), Algorithm 2 | `pruningObjective`, `hasFDerivAt_pruningObjective`, `autodiff_importance_eq` | Exact Fréchet derivative wrt `H` |
| Section 4, Algorithm 1 | `iSpaSPStep`, `iSpaSPActiveSet`, `iSpaSPResidual`, `iSpaSPPrunedWeights` | Cardinality `≤ s` proved in `card_iSpaSPActiveSet_le` |
| Section 5, Assumption 1 | `SatisfiesRIPAssumption` | `δ_{4s} ≤ 0.1` via `Matrix.IsRestrictedIsometry` |
| Appendix B.2 (Lemma 1 intermediate bound) | `prune_full_ds_counterexample` | Counterexample to intermediate step; see `## Formalization Notes` |
| Section 5, Lemma 1 | `iSpaSP_hidden_res_bound` (`_sharp`) | Repaired proof via `μ(Z)|_{\Omega^\star}`; holds with exact stated constants |
| Section 5, Theorem 2 | `iSpaSP_vfrob_bound`, `iSpaSP_vfrob_bound_of_nonneg` | Uses `frobenius_norm_mul_le_frobenius_mul_vecL2Norm_colSum` |
| Section 5, Lemma 3 | `exists_rowSparse_decomp_noise_bound`, `bestSparseRowDecomp_noise_bound` | Existential repair (`not_noise_bound_universal` refutes universal reading) |
| Section 5, Theorem 4 | `iSpaSP_final_bound`, `_poly_rate`, `_isBigO`, `exists_twoLayer_nondegenerate_compressible_instance`, `exists_twoLayer_pruning_family_instance` | Includes `p ∈ {3/4, 1/2, 1/4}` decay rates and growing-width non-vacuity |
| Appendix B.5, step `(ii)` | `relu_colSum_sub_not_le_relu_sub`, `vecL1Norm_colSum_reluMatrix_sub_le` | Counterexample and $1$-Lipschitz repair; see `## Formalization Notes` |
| Section 5, Theorem 5, Equation (3) | `multiLayer_causal_bound`, `multiLayer_written_bound`, `multiLayer_p_quarter_decay`, `exists_multiLayer_nondegenerate_instance` | Both causal and written product bounds proved; see `## Formalization Notes` |

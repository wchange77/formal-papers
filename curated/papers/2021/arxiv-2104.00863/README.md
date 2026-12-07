# PolyDNN: Polynomial Representation of NN for Communication-less SMPC Inference

Lean 4 formalization of the mathematical constructions, polynomial representations,
communication-less secure multi-party computation (SMPC) protocols, and homomorphic evaluation
results in Philip Derbeko and Shlomi Dolev, *"PolyDNN: Polynomial Representation of NN for
Communication-less SMPC Inference"* (`arXiv:2104.00863`).

All formal theorems are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorems. Empirical Fashion-MNIST
benchmark experiments (Section 8, `main.tex:377-406`) and qualitative cryptocurrency remarks
(Section 9, `main.tex:432`) are non-theorem prose outside the formalization scope.

## Source & Attribution

- **Title**: *PolyDNN: Polynomial Representation of NN for Communication-less SMPC Inference*
- **Author(s)**: Philip Derbeko, Shlomi Dolev
- **Copyright**: Copyright © 2021 Philip Derbeko, Shlomi Dolev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.00863 (`arXiv:2104.00863`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

This formalization builds directly on canonical carriers and theorems from `Mathlib`, `TauCeti`,
`Cslib`, and `CslibFrontier`:

- **`Mathlib`**: `MvPolynomial`, `Polynomial`, `Real.sigmoid` (`Mathlib.Analysis.SpecialFunctions.Sigmoid`),
  `Real.tanh`, Weierstrass approximation (`exists_polynomial_near_of_continuousOn` in
  `Mathlib.Topology.ContinuousMap.Weierstrass`), and `Polynomial.card_roots'`.
- **`TauCeti`**: `TauCeti.Neuromanifold.MLPSpec`, `MLPSpec.polynomialRealize`,
  `TauCeti.Neuromanifold.ConvolutionSpec`, `ConvolutionSpec.realize_eq_mlp`,
  `ConvolutionSpec.polynomialRealization_polynomialRealize`, `TauCeti.Neuromanifold.reluActivation`,
  and `TauCeti.Neuromanifold.tanhActivation`.
- **`Cslib`**: `Cslib.Crypto.Protocols.SecretSharing.Shamir` (`Params`, `share`, `reconstruct`,
  `authorized`) and `Cslib.Circuits.Boolean` (`Circuit`, `Program`, `Boolean.signature`,
  `Boolean.interpretation`).
- **`CslibFrontier`**:
  - `CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Additive` (`additiveShare`,
    `additiveReconstruct`, `additiveAccessStructure`),
  - `CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Shamir` (`shamirAccessStructure`),
  - `CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Privacy` (`AccessScheme`,
    `mutualInfo`, `jointSecretView`),
  - `CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear` (`reconstruct_sum`,
    `reconstruct_smul`, `reconstruct_share_eq_secret`, `mulTailCoeffs`,
    `eval_sharingPolynomial_mul`),
  - `CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Product`
    (`uniformOfFintype_map_restrict_share_pi`),
  - `CslibFrontier.Crypto.Protocols.MPC.Basic` (`Protocol`, `Schedule`, `Steps`, `PartyView`,
    `noOracleSpec`, `noOracleWorld`),
  - `CslibFrontier.Crypto.Protocols.MPC.BGW` (`bgwDegreeReductionProtocol`,
    `reconstruct_output_bgwDegreeReductionProtocol_eq_mul`),
  - `CslibFrontier.Languages.Probabilistic.Sharing` (`sum_completeShares`,
    `uniformOfFintype_map_restrict_completeShares`),
  - `CslibFrontier.Crypto.Computational.Homomorphic.Basic` (`Cslib.Crypto.Homomorphic.Scheme`,
    `Scheme.Correct`, `Scheme.FreshInputs`).

## Modules & Source Correspondence

All declarations live inside `namespace Papers.arxiv_2104_00863` and are re-exported by
`Papers/arxiv_2104_00863.lean`.

### 1. `Papers/arxiv_2104_00863/SingleNode.lean` (Section 3, `main.tex:100-182`)

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Weighted sum (`main.tex:112, 117-119`) | `neuronWeightedSum`, `neuronWeightedSumPoly`, `eval_neuronWeightedSumPoly`, `totalDegree_neuronWeightedSumPoly_le`, `totalDegree_neuronWeightedSumPoly_eq_one` | Exact degree-`1` polynomial representation of `S = ∑ w_i X_i - b`. |
| Common activations (`main.tex:121-130`) | `relu`, `relu_eq_tauCeti`, `leakyRelu`, `leakyReluStd`, `sigmoid_eq_div`, `tanh_eq_exp_ratio`, `tanh_eq_tauCeti`, `softmax`, `softmax_pos`, `sum_softmax_eq_one`, `softmax_add_const`, `exists_poly_approx_{relu,leakyRelu,sigmoid,tanh}` | Canonical activation formulas and Weierstrass uniform polynomial approximation on compact intervals. |
| Convolution layer (`main.tex:136-137`) | `convPatch2D`, `convPatch2DPoly`, `eval_convPatch2DPoly`, `totalDegree_convPatch2DPoly_le`, `convolutionSpec_polynomialRealize` | Degree-`≤ 1` 2D patch polynomial and upstream `TauCeti` multi-layer convolutional polynomial recall. |
| Mean & `L^d` max pooling (`eq:general approximation`, `main.tex:142-150`) | `scaledMeanPool`, `scaledMeanPoolPoly`, `lpPool`, `lpPool_one`, `tendsto_lpPool_max`, `lpPool_not_tendsto_max_of_neg` | `d = 1` reduces to scaled mean pooling; converges to `max` for nonnegative inputs; negative-input witness. |
| Quadratic max formula (`eq:quadratix approximation`, `main.tex:153-156`) | `quadMaxApprox`, `quadMaxApprox_eq`, `quadMaxApprox_eq_max_iff`, `quadMaxApprox_counterexample`, `maxQuadraticExact`, `maxQuadraticExact_eq_max` | Exact formula `m'(x, y) = max x y + \|x - y\| / 2`, counterexample at `(1, 0)`, and repaired exact identity. |
| Chained `max` (`main.tex:169-172`) | `chainMax`, `chainMax_eq_sup'` | Right-nested binary `max` equals `k`-ary maximum. |

### 2. `Papers/arxiv_2104_00863/MultiLayer.lean` (Section 4, `main.tex:183-297` & Section 7 edge count, `main.tex:362-363`)

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Nested multi-layer polynomials (`eq:general nested poly`, `main.tex:218-231`) | `PolyNet`, `PolyNet.evalPrefix`, `PolyNet.eval`, `PolyNet.polyPrefix`, `PolyNet.polyRealize`, `PolyNet.eval_polyPrefix`, `PolyNet.eval_polyRealize` | Exact equivalence between nested layer-by-layer evaluation and single expanded multivariate polynomial evaluation. |
| `TauCeti` MLP & CNN bridges (`main.tex:136-137, 248-257`) | `PolyNet.ofMLPSpec`, `PolyNet.evalPrefix_ofMLPSpec`, `PolyNet.eval_polyRealize_ofMLPSpec`, `PolyNet.convolutionSpec_embed_dense` | Direct bridges to `TauCeti.Neuromanifold.MLPSpec` and `ConvolutionSpec`. |
| Degree bounds (`main.tex:233, 266-270`) | `PolyNet.totalDegree_polyPrefix_le`, `PolyNet.totalDegree_polyRealize_le_pow`, `PolyNet.totalDegree_polyRealize_sharp` | Expanded polynomial has total degree `≤ d^L`, with sharp attainment `(X 0)^(d^L)`. |
| 2-hidden-layer example (`eq:network polynomial`, `main.tex:203-246`) | `exampleTwoHiddenNet`, `exampleTwoHiddenNet_eval_eq_expanded`, `exampleTwoHiddenNet_hidden2_totalDegree_le` | Exact Equation (6) expansion and `d^2` hidden-layer degree bound. |
| Multi-layer polynomial approximation (`main.tex:185-187, 347`) | `ContNet`, `exists_polyNet_approx_contNet` | Any continuous multi-layer real DNN is uniformly approximated within `ε` on `[-R, R]^n` by a single multivariate polynomial. |
| Non-dense / sparse zero-weight embedding (`main.tex:248-257`) | `PolyNet.maskWeights`, `PolyNet.evalPrefixSparse`, `PolyNet.evalPrefix_maskWeights_eq_sparse` | Zeroing pseudo-connection weights realizes any sparse connectivity mask as a dense network. |
| Nesting complexity & dense edge count (Section 4.1, `main.tex:246, 259-270, 362-363`) | `nestedEvalCount`, `expandedTreeEvalCount`, `nestedEvalCount_le_expandedTreeEvalCount`, `nestedEvalCount_lt_expandedTreeEvalCount`, `exampleTwoHiddenNet_evalCounts`, `connectionCount`, `connectionCount_le_quadratic` | Nesting eliminates redundant sub-evaluations (`5 < 7` on Figure 4); dense connections are `≤ L * W^2`. |
| Architecture hiding with pseudo-units (Section 4.2, `main.tex:272-296`) | `PolyNet.widthWithPseudo`, `PolyNet.insertPseudoUnits`, `PolyNet.polyRealize_insertPseudoUnits`, `PolyNet.eval_insertPseudoUnits`, `zero_input_weights_insufficient` | Inserting pseudo-units at arbitrary positions with zeroed outgoing weights preserves exact inference and polynomial; zeroing input weights fails for activations with `f(0) ≠ 0`. |

### 3. `Papers/arxiv_2104_00863/CommLessMPC.lean` (Sections 5–6, `main.tex:301-358` & Section 1 remark, `main.tex:37`)

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Bounded-degree monomial indexing | `BoundedExp`, `monomialEval`, `polyOfCoeffs`, `coeffsOfPoly`, `eval_polyOfCoeffs`, `polyOfCoeffs_coeffsOfPoly` | Computable finite monomial indexing and lossless polynomial conversion for degree `≤ D`. |
| Clear-text additive MPC (`main.tex:40, 323-330, 351-357`) | `sharePolyAdditive`, `sum_eval_sharePolyAdditive`, `eval_sharePolyAdditive_two`, `polyNet_additive_correct`, `additiveClearTextProtocol`, `additiveClearTextProtocol_output_sum`, `additiveShareCoeffs_viewDist_eq_uniform`, `additivePolyAccessScheme`, `additivePolyAccessScheme_mutualInfo_eq_zero` | `0`-round (`sc = []`) additive polynomial & PolyDNN evaluation (`p(x) = p₁(x) + p₂(x)` and general `m + 1` parties) with uniform coalition views and zero mutual information for proper coalitions. |
| Clear-text Shamir MPC (`main.tex:86, 312-320, 327, 351-357`) | `sharePolyShamir`, `reconstruct_eval_sharePolyShamir`, `polyNet_shamir_correct`, `shamirClearTextProtocol`, `shamirClearTextProtocol_reconstruct`, `shamirShareCoeffs_viewDist_eq_uniform`, `shamirPolyAccessScheme`, `shamirPolyAccessScheme_mutualInfo_eq_zero` | `0`-round (`sc = []`) `k`-party threshold-`t` Shamir evaluation for any authorized coalition `\|S\| ≥ t + 1`, with uniform views and zero mutual information for coalitions of size `≤ t`. |
| Secret-shared inputs via pre-shared monomial powers (`main.tex:333-341, 351-354`) | `secretInputLocalEval`, `secretInputLocalEval_eq_eval_sharingPolynomial`, `reconstruct_secretInputLocalEval`, `polyNet_secretInput_correct`, `secretInputProtocol`, `secretInput_server_view_uniform`, `secretInput_output_privacy`, `bgw_interactive_mul_recall` | `0`-round (`sc = []`) inner-product evaluation when both model coefficients and monomial powers are degree-`t` Shamir-shared across `k > 2t` servers, with server privacy for coalitions `≤ t` and output privacy via degree-`2t` zero masking; BGW interactive multiplication recalled for comparison. |
| Query-limit model extraction (`main.tex:37`) | `univariate_eq_of_eval_eq_on_finset`, `mvPolynomial_eq_of_eval_eq_on_grid` | `d + 1` queries (univariate) or a `(d + 1)^n` grid (multivariate) uniquely determine the polynomial over an integral domain. |

### 4. `Papers/arxiv_2104_00863/Homomorphic.lean` (Section 7, `main.tex:359-373` & Non-Vacuity Witnesses)

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Homomorphic nested polynomial evaluation (`main.tex:361-365`) | `PolyNet.mapHom`, `dec_evalPrefix_polyNet`, `dec_eval_polyNet`, `dec_eval_polyRealize` | Exact ring-homomorphic decryption commutes with nested and expanded PolyDNN evaluation. |
| Encrypted zero weights (`main.tex:363`) | `dec_eval_encrypted_zero_weights` | Encrypted zero weights outside a mask realize the exact sparse subnetwork upon decryption. |
| Encrypted-bit blind multiplexer (`main.tex:368-370`) | `blindMux`, `dec_blindMux_one`, `dec_blindMux_zero`, `boolMuxProgram`, `boolMuxCircuit`, `boolMuxCircuit_eval`, `fhe_blindMux_correct` | Both arithmetic (`b * r₁ + (1 - b) * r₂`) and `Cslib.Crypto.Homomorphic.Scheme` Boolean-circuit blind selection between polynomial and direct FHE evaluation. |
| Intended-domain non-vacuity witnesses | `witness_shamir_polyDNN_zmod7`, `witness_homomorphic_polyDNN_crt`, `witness_contNet_relu_sigmoid` | Concrete witnesses over `ZMod 7` (`5` servers, `t = 2`), `ZMod 35 →+* ZMod 7`, and a 2-layer real ReLU/Sigmoid network. |

## Formalization Notes

1. **Equation (2) (`\label{eq:quadratix approximation}`, `main.tex:154`, `arXiv:2104.00863`)**:
   The paper writes $m'(x, y) = \frac{x + y}{2} + ((x - y)^2)^{1/2}$ as a practical variation of
   $\max(x, y)$. Because the factor $\frac{1}{2}$ is omitted on $((x - y)^2)^{1/2} = |x - y|$,
   the literal formula satisfies $m'(x, y) = \max(x, y) + \frac{|x - y|}{2}$
   (`Papers.arxiv_2104_00863.quadMaxApprox_eq`), coinciding with $\max(x, y)$ if and only if
   $x = y$ (`Papers.arxiv_2104_00863.quadMaxApprox_eq_max_iff`); for instance,
   $m'(1, 0) = \frac{3}{2} \neq 1 = \max(1, 0)$
   (`Papers.arxiv_2104_00863.quadMaxApprox_counterexample`). Restoring the factor $\frac{1}{2}$
   on the radical term gives `maxQuadraticExact x y = (x + y) / 2 + √((x - y)^2) / 2`, which equals
   $\max(x, y)$ identically (`Papers.arxiv_2104_00863.maxQuadraticExact_eq_max`).
2. **Nonnegativity hypothesis in Equation (1) (`\label{eq:general approximation}`, `main.tex:147`, `arXiv:2104.00863`)**:
   Equation (1) states $\max(x_1, \ldots, x_n) = \lim_{d \to \infty} (\sum_i x_i^d)^{1/d}$ without
   an explicit sign restriction. This limit holds for all nonempty nonnegative vectors
   $x_i \ge 0$ (`Papers.arxiv_2104_00863.tendsto_lpPool_max`, the standard post-ReLU pooling
   regime), whereas negative entries can prevent convergence to the maximum: for $x = (0, -2)$,
   $\max(x_1, x_2) = 0$ while $(\sum_i x_i^d)^{1/d} = 2$ for every positive even $d$
   (`Papers.arxiv_2104_00863.lpPool_not_tendsto_max_of_neg`).
3. **Bias sign convention (`main.tex:112, 117`)**:
   Section 3 defines a neuron's weighted sum as $S = \sum_{i=1}^n w_i X_i - b$. `PolyNet` and
   `ContNet` follow this subtraction convention directly, while `PolyNet.ofMLPSpec` bridges cleanly
   to `TauCeti.Neuromanifold.MLPSpec` (which adds the bias) by negating the bias coordinates.
4. **Empirical experiments (`\label{sec:experiments}`, `main.tex:377-406`)**:
   Section 8 evaluates pre-trained networks on Fashion-MNIST across approximation degrees; those
   experimental plots are not mathematical theorems and are omitted from the Lean modules.

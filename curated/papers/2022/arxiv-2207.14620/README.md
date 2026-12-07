# Computational Complexity Reduction of Deep Neural Networks (`arXiv:2207.14620`)

Lean 4 formalization of Mee Seong Im and Venkat R. Dasari, *Computational complexity reduction of
deep neural networks* (`arXiv:2207.14620`; *Mathematica Militaris* 25 (2022), no. 1, 1–10),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Computational complexity reduction of deep neural networks*
- **Author(s)**: Mee Seong Im, Venkat R. Dasari
- **Copyright**: Copyright © 2022 Mee Seong Im, Venkat R. Dasari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.14620 (`arXiv:2207.14620`); Mathematica Militaris, 25 (2022), no. 1, 1-10
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Organization

The source manuscript (`arXiv:2207.14620`, compiled from `model-reduction.tex` and inline TikZ
figures `fig1_01.tex`–`fig1_09.tex`) gives an analytical formulation of multilayer feedforward and
recurrent neural networks, derives the squared-error backpropagation chain-rule formulas and
dataset-averaged gradient descent structure, and proposes hard-thresholded modified ReLU and
threshold-reduced nonlinear layer activations to increase sparsity and reduce forward and backward
computational complexity while preserving output accuracy. Every formalizable mathematical
definition, equation, derivative identity, parameter-count statement, sparsity monotonicity claim,
and complexity-reduction property is formalized under standard Lean axioms; qualitative empirical
sparsity-percentage remarks in Section 8 (which report no specific dataset or trained weights) are
captured through their exact threshold-monotonicity, strict sparsity-gain, active-multiplication
reduction, and uniform accuracy-preservation theorems, together with an explicit non-degenerate
3-layer (`[4, 3, 2]`) joint witness.

Reusable textbook foundations live in `PaperLib`:

- `PaperLib.NumericalAnalysis.NeuralNetwork.Feedforward`: multilayer feedforward architectures
  `PaperLib.NeuralNetwork.FeedforwardNet`, weight/bias/parameter counts and free-module dimension,
  flattening linear equivalence via `TauCeti.Neuromanifold.denseParameterEquiv`, prefix/suffix
  evaluation via `TauCeti.Neuromanifold.dense` and `TauCeti.Neuromanifold.activation`, compatibility
  with `TauCeti.Neuromanifold.MLPSpec`, and logistic-sigmoid range bounds via `Real.sigmoid`.
- `PaperLib.NumericalAnalysis.NeuralNetwork.FeedforwardBackpropagation`: arbitrary-depth
  reverse-mode backpropagation for `FeedforwardNet` (Fréchet and partial derivatives with respect
  to activations, weights, biases, and flattened parameter vectors) and squared-error
  backpropagation identities.
- `PaperLib.NumericalAnalysis.NeuralNetwork.ThresholdPruning`: standard `ThresholdPruning.relu`
  (bridged to `TauCeti.Neuromanifold.reluActivation`), `ThresholdPruning.hardThresholdActivation`,
  `ThresholdPruning.thresholdReLU`, vector sparsity counts and ratios, active-edge matrix-vector
  complexity bounds, multilayer threshold-pruned networks, gradient vanishing on strictly pruned
  neurons, and uniform Lipschitz accuracy bounds for pruned multilayer ReLU networks.

Paper-specific definitions, theorems, and concrete examples live under
`namespace Papers.arxiv_2207_14620` and are re-exported by `Papers/arxiv_2207_14620.lean`:

- `Papers/arxiv_2207_14620/ArchitectureAndBackprop.lean`: Sections 2.2, 4, 5, 6, and 7 (including
  Equations (1)–(6), integration with `Cslib.MachineLearning.empiricalRisk` and
  `Cslib.MachineLearning.squaredLoss`, mini-batch gradient averaging, steepest-descent sensitivity,
  and the 10-output digit-`8` classification example).
- `Papers/arxiv_2207_14620/ComplexityReduction.lean`: Sections 1 and 8 (including Equations (7)–(8),
  modified-ReLU and reduced-logistic sparsity and complexity-reduction theorems, uniform accuracy
  and cost preservation, and the 3-layer `[4, 3, 2]` joint non-vacuity witness).

## Source Correspondence

In 0-based Lean indexing, a `k`-layer network has layer widths `n : Fin (k + 1) → ℕ` and transition
parameters `(θ ℓ).1 : Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ` (weights `W^{(ℓ)}`) and
`(θ ℓ).2 : Fin (n ℓ.succ) → ℝ` (biases `b^{(ℓ)}` entering layer `ℓ + 1`, matching
`model-reduction.tex:445-454, 555`).

| Source item (`model-reduction.tex`) | Lean declaration(s) in `Papers.arxiv_2207_14620` |
| :--- | :--- |
| §§2.2, 4 (`:317, 386, 394`, `fig1_02`–`fig1_04`): recurrent feedback, stacking, vanishing gradients | `recurrentStep`, `recurrentTrajectory`, `stackedRecurrentTrajectory`, `recurrentTrajectory_fderiv_norm_le`, `tendsto_recurrentTrajectory_fderiv_norm_zero` |
| §5, Eq. (1) (`:412-415`, `fig1_06`): single-neuron weighted sum | `weightedSum`, `weightedSum_eq_sum` |
| §5 (`:424-431`): logistic curve `σ : ℝ → (0, 1)` and threshold-shifted neuron | `logisticCurve`, `logisticCurve_formula_and_range`, `logisticThresholdNeuron`, `logisticThresholdNeuron_mem_Ioo_and_gt_half_iff` |
| §5, Eq. (2) (`:442-546`, `fig1_07`): matrix-vector logistic layer and multilayer network | `vectorLogistic`, `logisticLayer`, `logisticLayer_coord_eq`, `logisticNetwork`, `logisticNetwork_layer_and_mlp_bridge` |
| §5 (`:529-539`): weight count `wt`, bias count `biases`, and parameter dimension | `networkWeightCount`, `networkBiasCount`, `network_parameter_count_and_finrank`, `literal_activation_sums_lt_parameter_counts`, `parameter_count_discrepancy_nonvacuity` |
| §6 (`:553`) & Eq. (3) (`:558-573`): output squared cost and final-layer weight derivative | `single_neuron_cost_eq_two_mul_cslib_squaredLoss`, `change_cost_weight_output` |
| §6, Eq. (4) (`:577-583`, `fig1_09`): multi-path previous-layer activation derivative | `change_cost_prev_activation` |
| §6, Eq. (5) (`:590-598`): output-layer bias derivative | `change_cost_bias_output` |
| §6, Eq. (6) (`:600-611`) & §7 (`:704`): layer-`l` cost derivative and recursive backpropagation | `change_cost_weight_general`, `recursive_backpropagation_output_cost` |
| §§6–7 (`:613-632, 645, 706-712`): empirical dataset gradient and mini-batch averaging | `datasetCost`, `datasetCostGrad`, `datasetCost_derivatives_and_gradient`, `miniBatch`, `miniBatch_average_cost_and_gradient` |
| §7 (`:660-700`, `fig1_08`): steepest descent, brightness proportionality, activation increase, digit-`8` example | `datasetCost_steepest_descent_and_scaling`, `weight_gradient_proportional_to_activation`, `three_ways_to_increase_activation`, `digitEight_nudge_comparison` |
| §8 (`:722-740`), Eq. (7): standard ReLU, modified ReLU, sparsity gain, negligible-sum bound | `reluFn`, `reluFn_piecewise_and_tauCeti_bridge`, `modifiedReLU`, `modifiedReLU_characterization`, `modifiedReLU_sparsity_and_negligible_sum` |
| §§1, 8 (`:290, 741-785`), Eq. (8): reduced nonlinear/logistic layers, active-multiply reduction, accuracy preservation, joint witness | `reducedNonlinearLayer`, `reducedLogisticLayer`, `reducedLogisticLayer_properties`, `multilayer_complexity_reduction`, `modifiedReLU_multilayer_accuracy_preservation`, `multilayer_complexity_reduction_joint_witness` |

## Formalization Notes

- **Parameter-count expressions in Section 5 (`model-reduction.tex:530-538`, `arXiv:2207.14620`)**:
  The displayed formulas for the number of weights and biases in Figure 5.2 (`fig1_07`) are printed
  as `wt = a_{n_0}^{(0)} a_{n_1}^{(1)} + ⋯ + a_{n_{k-1}}^{(k-1)} a_{n_k}^{(k)}` and
  `biases = ∑_{i=1}^k a_{n_i}^{(i)}`, using the final-neuron activation symbols `a_{n_i}^{(i)}`
  rather than the layer neuron counts `n_i`. Because logistic activations take values strictly in
  `(0, 1)`, `Papers.arxiv_2207_14620.literal_activation_sums_lt_parameter_counts` (instantiated
  unconditionally on a `[4, 3, 2]` network in
  `Papers.arxiv_2207_14620.parameter_count_discrepancy_nonvacuity`) verifies under standard Lean
  axioms that the literally printed activation sums are strictly smaller than the true integer
  counts whenever `k ≥ 1`, all layer widths are positive, and `a_{n_0}^{(0)} ∈ (0, 1)`. The intended
  width-based counts `wt = ∑_{i=0}^{k-1} n_i n_{i+1}` and `biases = ∑_{i=1}^k n_i` and the resulting
  parameter-space cardinality and real dimension `Module.finrank ℝ = wt + biases` are proved in
  `Papers.arxiv_2207_14620.network_parameter_count_and_finrank`.

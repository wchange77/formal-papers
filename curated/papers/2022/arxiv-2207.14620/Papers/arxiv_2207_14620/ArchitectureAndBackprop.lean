module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mee Seong Im, Venkat R. Dasari,
   "Computational complexity reduction of deep neural networks", arXiv:2207.14620,
   https://arxiv.org/abs/2207.14620. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.MachineLearning.LossMinimization.Basic
public import CslibFrontier.MachineLearning.LossMinimization.Squared
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.NumericalAnalysis.NeuralNetwork.FeedforwardBackpropagation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Neural Network Structures, Backpropagation, and Gradient Descent (`arXiv:2207.14620`, §§2–7)

This module formalizes the mathematical definitions, identities, derivative formulas, and
parameter-count statements in Sections 2, 4, 5, 6, and 7 of Mee Seong Im and Venkat R. Dasari,
*Computational complexity reduction of deep neural networks* (`arXiv:2207.14620`, compiled from
`model-reduction.tex` and Figures `fig1_01`–`fig1_09`):

* **Recurrent architectures, stacking, and vanishing gradients** (`model-reduction.tex:314-327`,
  `model-reduction.tex:381-399`, `fig1_02`, `fig1_04`): additive-feedback recurrent transitions
  `h_{t+1} = φ(h_t + x_t)`, stacked two-level recurrent dynamics, and exponential Jacobian norm
  decay `‖D_{h₀} h_T‖ ≤ γ ^ T → 0` for contractive step derivative norm `0 ≤ γ < 1`.
* **Feedforward layer structure and logistic activation** (`model-reduction.tex:402-546`,
  , ,
  `fig1_06`, `fig1_07`): single-neuron weighted sums, the logistic curve
  `σ(x) = 1 / (1 + exp (-x))` (`Real.sigmoid`) mapping `ℝ` onto `(0, 1)`, threshold-shifted
  neurons `σ(∑ w_i a_i - b)`, matrix-vector layer steps `a^{(1)} = σ̃(W^{(0)} a^{(0)} + b^{(0)})`,
  multilayer logistic networks bridged to `TauCeti.Neuromanifold.MLPSpec`, exact weight and bias
  counts `wt = ∑ n_ℓ n_{ℓ+1}` and `biases = ∑ n_{ℓ+1}` with parameter-space dimension
  `Module.finrank ℝ = wt + biases`, and a formalization-note counterexample demonstrating that the
  printed activation-value sums in `model-reduction.tex:530-538` are strictly smaller than the
  integer weight and bias counts on every positive-width logistic network.
* **Backpropagation, empirical-risk averaging, mini-batches, and steepest descent**
  (`model-reduction.tex:549-713`, ,
  , ,
  , `fig1_08`, `fig1_09`): output-layer and layer-`ℓ`
  squared-error partial derivatives and chain-rule factorizations, arbitrary-depth recursive
  backpropagation, dataset-averaged empirical-risk derivatives and gradients via
  `Cslib.MachineLearning.empiricalRisk`, exact mini-batch gradient decomposition, steepest-descent
  optimality, positive-step magnitude ordering invariance, three-way activation monotonicity,
  preceding-activation magnitude proportionality, and the 10-output digit-`8` classification
  example of Section 7.
-/

public section

namespace Papers.arxiv_2207_14620

open Filter Matrix PaperLib PaperLib.NeuralNetwork Topology
open PaperLib.NeuralNetwork.FeedforwardNet
  (squaredErrorCost squaredErrorCost_eq_sum deriv_squaredErrorCost_coord)
open scoped BigOperators

/-! ### Sections 2.2 and 4: Recurrent networks, stacking, and vanishing gradients -/

section Recurrent

/-- Single recurrent layer transition feeding the previous layer output `h` summed with the next
input `x` back into the same layer map `φ` (`model-reduction.tex:317`, `fig1_02`, `fig1_03`). -/
def recurrentStep {E : Type*} [Add E] (φ : E → E) (h x : E) : E :=
  φ (h + x)

/-- Unrolled recurrent state sequence `h_0 = h₀`, `h_{t+1} = φ(h_t + x_t)` treating recurrent
feedback as discrete passage through time (`model-reduction.tex:317-326`, `fig1_02`). -/
def recurrentTrajectory {E : Type*} [Add E] (φ : E → E) (h₀ : E) (x : ℕ → E) : ℕ → E
  | 0 => h₀
  | t + 1 => recurrentStep φ (recurrentTrajectory φ h₀ x t) (x t)

@[simp]
theorem recurrentTrajectory_zero {E : Type*} [Add E] (φ : E → E) (h₀ : E) (x : ℕ → E) :
    recurrentTrajectory φ h₀ x 0 = h₀ := (rfl)

@[simp]
theorem recurrentTrajectory_succ {E : Type*} [Add E] (φ : E → E) (h₀ : E) (x : ℕ → E) (t : ℕ) :
    recurrentTrajectory φ h₀ x (t + 1) = φ (recurrentTrajectory φ h₀ x t + x t) := (rfl)

/-- Two-level stacked recurrent network feeding the output sequence of the lower recurrent layer
`φ₁` as the input stream to the upper recurrent layer `φ₂` (`model-reduction.tex:394`, `fig1_04`).
-/
def stackedRecurrentTrajectory {E : Type*} [Add E] (φ₁ φ₂ : E → E) (h₀₁ h₀₂ : E) (x : ℕ → E) :
    ℕ → E :=
  recurrentTrajectory φ₂ h₀₂ (fun t ↦ recurrentTrajectory φ₁ h₀₁ x (t + 1))

/-- Differentiability and operator-norm chain-rule bound `‖D_{h₀} h_T‖ ≤ γ ^ T` for a `T`-step
unrolled recurrent network whose transition map `φ` has Fréchet derivative norm at most `γ`
(`model-reduction.tex:386`). -/
theorem recurrentTrajectory_fderiv_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → E} {γ : ℝ} (hγ : 0 ≤ γ) (hdiff : Differentiable ℝ φ)
    (hbound : ∀ z : E, ‖fderiv ℝ φ z‖ ≤ γ) (x : ℕ → E) (h₀ : E) (T : ℕ) :
    DifferentiableAt ℝ (fun h ↦ recurrentTrajectory φ h x T) h₀ ∧
      ‖fderiv ℝ (fun h ↦ recurrentTrajectory φ h x T) h₀‖ ≤ γ ^ T := by
  induction T with
  | zero =>
    refine ⟨differentiableAt_id, ?_⟩
    rw [pow_zero]
    have hid : fderiv ℝ (fun h : E ↦ h) h₀ = ContinuousLinearMap.id ℝ E :=
      (hasFDerivAt_id h₀).fderiv
    change ‖fderiv ℝ (fun h : E ↦ h) h₀‖ ≤ 1
    rw [hid]
    exact ContinuousLinearMap.norm_id_le
  | succ t ih =>
    rcases ih with ⟨hdt, hnt⟩
    have hadd : HasFDerivAt (fun h ↦ recurrentTrajectory φ h x t + x t)
        (fderiv ℝ (fun h ↦ recurrentTrajectory φ h x t) h₀) h₀ :=
      hdt.hasFDerivAt.add_const (x t)
    have hφ : HasFDerivAt φ (fderiv ℝ φ (recurrentTrajectory φ h₀ x t + x t))
        (recurrentTrajectory φ h₀ x t + x t) :=
      (hdiff _).hasFDerivAt
    have hcomp : HasFDerivAt (fun h ↦ recurrentTrajectory φ h x (t + 1))
        ((fderiv ℝ φ (recurrentTrajectory φ h₀ x t + x t)).comp
          (fderiv ℝ (fun h ↦ recurrentTrajectory φ h x t) h₀)) h₀ :=
      hφ.comp h₀ hadd
    refine ⟨hcomp.differentiableAt, ?_⟩
    rw [hcomp.fderiv, pow_succ']
    calc
      ‖(fderiv ℝ φ (recurrentTrajectory φ h₀ x t + x t)).comp
          (fderiv ℝ (fun h ↦ recurrentTrajectory φ h x t) h₀)‖
        ≤ ‖fderiv ℝ φ (recurrentTrajectory φ h₀ x t + x t)‖ *
            ‖fderiv ℝ (fun h ↦ recurrentTrajectory φ h x t) h₀‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ γ * γ ^ t :=
          mul_le_mul (hbound _) hnt (norm_nonneg _) hγ

/-- Exponential vanishing of initial-state gradients through time `T → ∞` when `0 ≤ γ < 1`
(`model-reduction.tex:386`). -/
theorem tendsto_recurrentTrajectory_fderiv_norm_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → E} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hdiff : Differentiable ℝ φ) (hbound : ∀ z : E, ‖fderiv ℝ φ z‖ ≤ γ) (x : ℕ → E) (h₀ : E) :
    Tendsto (fun T : ℕ ↦ ‖fderiv ℝ (fun h ↦ recurrentTrajectory φ h x T) h₀‖) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun T ↦ (recurrentTrajectory_fderiv_norm_le hγ₀ hdiff hbound x h₀ T).2)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁)

end Recurrent

/-! ### Section 5: Feedforward neural network structure, logistic activation, and parameters -/

section Structure

/-- Single-neuron weighted sum `∑_{i=1}^n w_i a_i` of input activations `a` against edge weights
`w` (`model-reduction.tex:412-415`, Eq. (1), , `fig1_06`). -/
def weightedSum {n : ℕ} (w a : Fin n → ℝ) : ℝ :=
  w ⬝ᵥ a

/-- Explicit summation identity for Eq. (1). -/
theorem weightedSum_eq_sum {n : ℕ} (w a : Fin n → ℝ) :
    weightedSum w a = ∑ i : Fin n, w i * a i := (rfl)

/-- Logistic activation curve `σ(x) = 1 / (1 + exp (-x))`, recalled directly from Mathlib's
canonical `Real.sigmoid` (`model-reduction.tex:424-428`). -/
noncomputable abbrev logisticCurve : ℝ → ℝ :=
  Real.sigmoid

/-- Exact formula `σ(x) = 1 / (1 + exp (-x))` and exact image `Set.range σ = (0, 1)`
(`model-reduction.tex:424-428`). -/
theorem logisticCurve_formula_and_range :
    (∀ x : ℝ, logisticCurve x = 1 / (1 + Real.exp (-x))) ∧
      Set.range logisticCurve = Set.Ioo (0 : ℝ) 1 :=
  ⟨fun x ↦ by rw [logisticCurve, Real.sigmoid_def, one_div], Real.range_sigmoid⟩

/-- Threshold-subtracted single logistic neuron `σ(∑_{i=1}^n w_i a_i - b)` activating above `1/2`
precisely when the weighted sum exceeds the bias threshold `b` (`model-reduction.tex:429-431`). -/
noncomputable def logisticThresholdNeuron {n : ℕ} (w a : Fin n → ℝ) (b : ℝ) : ℝ :=
  logisticCurve (weightedSum w a - b)

/-- Threshold-crossing characterization for `logisticThresholdNeuron`: its value lies strictly in
`(0, 1)` and exceeds `1 / 2` if and only if `b < ∑_{i=1}^n w_i a_i` (`model-reduction.tex:429-431`).
-/
theorem logisticThresholdNeuron_mem_Ioo_and_gt_half_iff {n : ℕ} (w a : Fin n → ℝ) (b : ℝ) :
    logisticThresholdNeuron w a b ∈ Set.Ioo (0 : ℝ) 1 ∧
      ((1 : ℝ) / 2 < logisticThresholdNeuron w a b ↔ b < weightedSum w a) := by
  refine ⟨⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩, ?_⟩
  have hhalf : ((1 : ℝ) / 2) = Real.sigmoid 0 := by
    rw [Real.sigmoid_zero, one_div]
  rw [hhalf, logisticThresholdNeuron, logisticCurve, Real.sigmoid_lt_iff, sub_pos]

/-- Coordinatewise logistic map `σ̃ : ℝ^n → ℝ^n`, applying `Real.sigmoid` to every coordinate via
`TauCeti.Neuromanifold.activation` (`model-reduction.tex:496-509`). -/
noncomputable def vectorLogistic {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ :=
  TauCeti.Neuromanifold.activation Real.sigmoid () v

/-- Single dense logistic layer `a^{(1)} = σ̃(W^{(0)} a^{(0)} + b^{(0)})`
(`model-reduction.tex:442-495`, Eq. (2), ). -/
noncomputable def logisticLayer {n₁ n₀ : ℕ} (W : Matrix (Fin n₁) (Fin n₀) ℝ) (b : Fin n₁ → ℝ)
    (a : Fin n₀ → ℝ) : Fin n₁ → ℝ :=
  vectorLogistic (W *ᵥ a + b)

/-- Equivalence between the coordinatewise system Eq. (2) and the compact matrix representation
`a^{(1)} = σ̃(W^{(0)} a^{(0)} + b^{(0)})` (`model-reduction.tex:442-527`). -/
theorem logisticLayer_coord_eq {n₁ n₀ : ℕ} (W : Matrix (Fin n₁) (Fin n₀) ℝ) (b : Fin n₁ → ℝ)
    (a : Fin n₀ → ℝ) (j : Fin n₁) :
    logisticLayer W b a j = logisticCurve (∑ u : Fin n₀, W j u * a u + b j) := by
  simp only [logisticLayer, vectorLogistic, logisticCurve, TauCeti.Neuromanifold.activation_apply,
    Pi.add_apply, mulVec, dotProduct]

/-- General `k`-layer logistic feedforward neural network with layer widths `n_0, n_1, …, n_k`
(`model-reduction.tex:440-546`, `fig1_07`). -/
@[expose]
noncomputable def logisticNetwork {k : ℕ} (n : Fin (k + 1) → ℕ) : FeedforwardNet ℝ k :=
  FeedforwardNet.uniform n Real.sigmoid

@[simp]
theorem logisticNetwork_width {k : ℕ} (n : Fin (k + 1) → ℕ) :
    (logisticNetwork n).width = n := rfl

@[simp]
theorem logisticNetwork_activation {k : ℕ} (n : Fin (k + 1) → ℕ) (ℓ : Fin k) :
    (logisticNetwork n).activation ℓ = Real.sigmoid := rfl

/-- Every layer transition of `logisticNetwork n` applies `logisticLayer` and outputs values in
`(0, 1)`, and in positive depth its output applies `vectorLogistic` to
`TauCeti.Neuromanifold.MLPSpec.realize` (`model-reduction.tex:495, 545`, `fig1_07`). -/
theorem logisticNetwork_layer_and_mlp_bridge {k : ℕ} (n : Fin (k + 2) → ℕ)
    (θ : (logisticNetwork n).Parameters) (a₀ : Fin (n 0) → ℝ) :
    (∀ ℓ : Fin (k + 1),
      (logisticNetwork n).evalLayer θ a₀ ℓ.succ =
        logisticLayer (θ ℓ).1 (θ ℓ).2 ((logisticNetwork n).evalLayer θ a₀ ℓ.castSucc)) ∧
    (∀ (ℓ : Fin (k + 1)) (j : Fin (n ℓ.succ)),
      (logisticNetwork n).evalLayer θ a₀ ℓ.succ j ∈ Set.Ioo (0 : ℝ) 1) ∧
    (logisticNetwork n).eval θ a₀ =
      vectorLogistic ((logisticNetwork n).toMLPSpec.realize θ a₀) := by
  refine ⟨fun ℓ ↦ ?_, fun ℓ j ↦ ?_, ?_⟩
  · let A := logisticNetwork n
    exact (A.evalLayer_succ_eq_stepLayer θ a₀ ℓ).trans
      (A.stepLayer_eq_activation_mulVec_add θ ℓ _)
  · exact FeedforwardNet.uniform_sigmoid_evalLayer_succ_mem_Ioo n θ a₀ ℓ j
  · exact (logisticNetwork n).eval_eq_activation_toMLPSpec_realize θ a₀

/-- Exact count of connection weights `wt = ∑_{i=0}^{k-1} n_i n_{i+1}` in a `k`-layer network with
widths `n_0, …, n_k` (repaired form of `model-reduction.tex:530-539`, `fig1_07`). -/
def networkWeightCount {k : ℕ} (n : Fin (k + 1) → ℕ) : ℕ :=
  ∑ i : Fin k, n i.castSucc * n i.succ

/-- Summation formula for `networkWeightCount`. -/
theorem networkWeightCount_eq_sum {k : ℕ} (n : Fin (k + 1) → ℕ) :
    networkWeightCount n = ∑ i : Fin k, n i.castSucc * n i.succ := (rfl)

/-- Agreement between `FeedforwardNet.weightCount` and `networkWeightCount`. -/
theorem weightCount_eq_networkWeightCount {k : ℕ} (A : FeedforwardNet ℝ k) :
    A.weightCount = networkWeightCount A.width :=
  A.weightCount_eq_sum

/-- Exact count of neuron biases `biases = ∑_{i=1}^k n_i` in a `k`-layer network with widths
`n_0, …, n_k` (repaired form of `model-reduction.tex:530-539`, `fig1_07`). -/
def networkBiasCount {k : ℕ} (n : Fin (k + 1) → ℕ) : ℕ :=
  ∑ i : Fin k, n i.succ

/-- Summation formula for `networkBiasCount`. -/
theorem networkBiasCount_eq_sum {k : ℕ} (n : Fin (k + 1) → ℕ) :
    networkBiasCount n = ∑ i : Fin k, n i.succ := (rfl)

/-- Exact parameter-count and vector-space dimension theorem for any `k`-layer feedforward network
`A` of width profile `n`: it has `networkWeightCount n` scalar weights, `networkBiasCount n` scalar
biases, and real parameter-space dimension `networkWeightCount n + networkBiasCount n`
(`model-reduction.tex:529-539`, `model-reduction.tex:658`). -/
theorem network_parameter_count_and_finrank {k : ℕ} (A : FeedforwardNet ℝ k) :
    Fintype.card A.WeightIndex = networkWeightCount A.width ∧
      Fintype.card A.BiasIndex = networkBiasCount A.width ∧
      Fintype.card A.ParameterIndex =
        networkWeightCount A.width + networkBiasCount A.width ∧
      Module.finrank ℝ A.Parameters =
        networkWeightCount A.width + networkBiasCount A.width :=
  ⟨A.card_weightIndex.trans A.weightCount_eq_sum,
    A.card_biasIndex.trans A.biasCount_eq_sum,
    A.card_parameterIndex.trans
      (by rw [A.paramCount_eq_add, A.weightCount_eq_sum, A.biasCount_eq_sum,
        networkWeightCount_eq_sum, networkBiasCount_eq_sum]),
    A.finrank_parameters.trans
      (by rw [A.paramCount_eq_add, A.weightCount_eq_sum, A.biasCount_eq_sum,
        networkWeightCount_eq_sum, networkBiasCount_eq_sum])⟩

/-- Formalization-note discrepancy theorem (`model-reduction.tex:530-538`): on every positive-depth
logistic network (`k + 1 ≥ 1`) with positive layer widths `n_i ≥ 1` and input activation
`a_{n_0}^{(0)} ∈ (0, 1)`, the literally printed activation-value expressions
`∑_{i=0}^k a_{n_i}^{(i)} a_{n_{i+1}}^{(i+1)}` and `∑_{i=1}^{k+1} a_{n_i}^{(i)}` are strictly
smaller than (and hence unequal to) the actual weight count `networkWeightCount n` and bias count
`networkBiasCount n`. -/
theorem literal_activation_sums_lt_parameter_counts {k : ℕ} (n : Fin (k + 2) → ℕ)
    (hn : ∀ i : Fin (k + 2), 0 < n i) (θ : (logisticNetwork n).Parameters)
    (a₀ : Fin (n 0) → ℝ) (ha₀ : a₀ ⟨n 0 - 1, Nat.sub_lt (hn 0) zero_lt_one⟩ ∈ Set.Ioo (0 : ℝ) 1) :
    let lastAct : Fin (k + 2) → ℝ := fun i ↦
      (logisticNetwork n).evalLayer θ a₀ i ⟨n i - 1, Nat.sub_lt (hn i) zero_lt_one⟩
    (∑ i : Fin (k + 1), lastAct i.castSucc * lastAct i.succ) < (networkWeightCount n : ℝ) ∧
      (∑ i : Fin (k + 1), lastAct i.succ) < (networkBiasCount n : ℝ) := by
  intro lastAct
  have hIoo : ∀ i : Fin (k + 2), lastAct i ∈ Set.Ioo (0 : ℝ) 1 := by
    refine Fin.cases ?_ (fun ℓ ↦ ?_)
    · change (logisticNetwork n).evalLayer θ a₀ 0 _ ∈ Set.Ioo (0 : ℝ) 1
      rw [(logisticNetwork n).evalLayer_zero θ a₀]
      exact ha₀
    · exact FeedforwardNet.uniform_sigmoid_evalLayer_succ_mem_Ioo n θ a₀ ℓ _
  constructor
  · rw [networkWeightCount, Nat.cast_sum]
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
    have hprod_lt : lastAct i.castSucc * lastAct i.succ < 1 := by
      have h1 := hIoo i.castSucc
      have h2 := hIoo i.succ
      nlinarith [h1.1, h1.2, h2.1, h2.2]
    have hone_le : (1 : ℝ) ≤ (n i.castSucc * n i.succ : ℕ) := by
      exact_mod_cast Nat.mul_pos (hn i.castSucc) (hn i.succ)
    exact hprod_lt.trans_le hone_le
  · rw [networkBiasCount, Nat.cast_sum]
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
    have hone_le : (1 : ℝ) ≤ (n i.succ : ℕ) := by exact_mod_cast hn i.succ
    exact (hIoo i.succ).2.trans_le hone_le

/-- Unconditional concrete non-vacuity witness for `network_parameter_count_and_finrank` and
`literal_activation_sums_lt_parameter_counts` on a 3-layer network with widths `[4, 3, 2]`
(`18` weights, `5` biases, `23` total parameters). -/
theorem parameter_count_discrepancy_nonvacuity :
    let n : Fin 3 → ℕ := ![4, 3, 2]
    networkWeightCount n = 18 ∧ networkBiasCount n = 5 ∧
      Module.finrank ℝ (logisticNetwork n).Parameters = 23 ∧
      ∃ (θ : (logisticNetwork n).Parameters) (a₀ : Fin 4 → ℝ),
        (∀ i : Fin 3, 0 < n i) ∧
        a₀ ⟨3, by omega⟩ ∈ Set.Ioo (0 : ℝ) 1 ∧
        (let lastAct : Fin 3 → ℝ := fun i ↦
          (logisticNetwork n).evalLayer θ a₀ i
            ⟨n i - 1, by fin_cases i <;> simp [n]⟩
        (∑ i : Fin 2, lastAct i.castSucc * lastAct i.succ) < (networkWeightCount n : ℝ) ∧
          (∑ i : Fin 2, lastAct i.succ) < (networkBiasCount n : ℝ)) := by
  intro n
  have hwt : networkWeightCount n = 18 := by
    simp [networkWeightCount, n, Fin.sum_univ_two]
  have hbi : networkBiasCount n = 5 := by
    simp [networkBiasCount, n, Fin.sum_univ_two]
  have hpos : ∀ i : Fin 3, 0 < n i := by
    intro i
    fin_cases i <;> simp [n]
  refine ⟨hwt, hbi, ?_, 0, fun _ ↦ (1 : ℝ) / 2, hpos, by norm_num, ?_⟩
  · rw [(network_parameter_count_and_finrank (logisticNetwork n)).2.2.2]
    change networkWeightCount n + networkBiasCount n = 23
    omega
  · exact literal_activation_sums_lt_parameter_counts n hpos 0 (fun _ ↦ (1 : ℝ) / 2) (by norm_num)

end Structure

/-! ### Section 6: Backpropagation derivative identities and empirical gradient averaging -/

section Backpropagation

/-- Relation between the paper's squared-error output cost `C_k = ∑_j (a_j - y_j)^2`
(`model-reduction.tex:553`) and `Cslib.MachineLearning.squaredLoss` on a single linear neuron:
`(w ⬝ᵥ a - y) ^ 2 = 2 * Cslib.MachineLearning.squaredLoss w a y`. -/
theorem single_neuron_cost_eq_two_mul_cslib_squaredLoss {n : ℕ}
    (w a : EuclideanSpace ℝ (Fin n)) (y : ℝ) :
    squaredErrorCost (fun _ : Fin 1 ↦ ∑ i : Fin n, w i * a i) (fun _ ↦ y) =
      2 * Cslib.MachineLearning.squaredLoss w a y := by
  rw [Cslib.MachineLearning.squaredLoss_def, squaredErrorCost_eq_sum, Fin.sum_univ_one,
    PiLp.inner_apply]
  have hsum : (∑ i : Fin n, w i * a i) = ∑ i : Fin n, a i * w i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  simp only [RCLike.inner_apply, conj_trivial, hsum]
  ring

/-- Equation (3) (`model-reduction.tex:558-573`, ): partial
derivative of the output-layer squared cost `C_{k+1}` with respect to a final-layer weight
`w_{j,u}^{(k)}`, proving both the three-factor chain-rule factorization and the closed form
`a_u^{(k)} * σ_{k+1}'(z_j^{(k+1)}) * (2 * (a_j^{(k+1)} - y_j^{(k+1)}))`. -/
theorem change_cost_weight_output {k : ℕ} (A : FeedforwardNet ℝ (k + 1)) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (y : Fin (A.width (Fin.last (k + 1))) → ℝ)
    (j : Fin (A.width (Fin.last (k + 1)))) (u : Fin (A.width (Fin.last k).castSucc))
    (hσ : DifferentiableAt ℝ (A.activation (Fin.last k))
      (A.preActivation θ a₀ (Fin.last k) j)) :
    let ℓ := Fin.last k
    let z := A.preActivation θ a₀ ℓ
    let aOut := A.eval θ a₀
    deriv (fun t ↦ A.outputCost (A.updateWeight θ ℓ j u t) a₀ y) ((θ ℓ).1 j u) =
        deriv (fun t ↦ A.preActivation (A.updateWeight θ ℓ j u t) a₀ ℓ j) ((θ ℓ).1 j u) *
          deriv (A.activation ℓ) (z j) *
          deriv (fun s ↦ squaredErrorCost (Function.update aOut j s) y) (aOut j) ∧
      deriv (fun t ↦ A.outputCost (A.updateWeight θ ℓ j u t) a₀ y) ((θ ℓ).1 j u) =
        A.evalLayer θ a₀ ℓ.castSucc u * deriv (A.activation ℓ) (z j) *
          (2 * (aOut j - y j)) := by
  intro ℓ z aOut
  have hmain : deriv (fun t ↦ A.outputCost (A.updateWeight θ ℓ j u t) a₀ y) ((θ ℓ).1 j u) =
      A.evalLayer θ a₀ ℓ.castSucc u * deriv (A.activation ℓ) (z j) * (2 * (aOut j - y j)) := by
    have hcost : ∀ t, A.layerCost (A.updateWeight θ ℓ j u t) a₀ ℓ.succ y =
        A.outputCost (A.updateWeight θ ℓ j u t) a₀ y := fun t ↦ by
      simp only [ℓ, Fin.succ_last, FeedforwardNet.layerCost_last]
    have haOut : A.evalLayer θ a₀ ℓ.succ j = aOut j := by
      simp only [ℓ, aOut, Fin.succ_last, FeedforwardNet.eval_eq_evalLayer_last]
    have hd := (A.hasDerivAt_layerCost_weight θ a₀ ℓ y j u hσ).deriv
    simp only [hcost, haOut] at hd
    exact hd
  refine ⟨?_, hmain⟩
  rw [hmain, (A.hasDerivAt_preActivation_weight θ a₀ ℓ j u).deriv,
    deriv_squaredErrorCost_coord aOut y j]

/-- Equation (4) (`model-reduction.tex:577-583`, , `fig1_09`):
multi-path partial derivative of the output squared cost `C_{k+1}` with respect to an activation
`a_u^{(k)}` in the preceding layer, proving both the summed chain-rule identity and the closed form.
-/
theorem change_cost_prev_activation {k : ℕ} (A : FeedforwardNet ℝ (k + 1)) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (y : Fin (A.width (Fin.last (k + 1))) → ℝ)
    (u : Fin (A.width (Fin.last k).castSucc))
    (hσ : ∀ j : Fin (A.width (Fin.last (k + 1))),
      DifferentiableAt ℝ (A.activation (Fin.last k))
        (A.preActivation θ a₀ (Fin.last k) j)) :
    let ℓ := Fin.last k
    let aPrev := A.evalLayer θ a₀ ℓ.castSucc
    let z := A.preActivation θ a₀ ℓ
    let aOut := A.eval θ a₀
    deriv (fun t ↦ squaredErrorCost (A.stepLayer θ ℓ (Function.update aPrev u t)) y) (aPrev u) =
        ∑ j : Fin (A.width (Fin.last (k + 1))),
          deriv (fun t ↦ TauCeti.Neuromanifold.dense (θ ℓ) (Function.update aPrev u t) j)
              (aPrev u) *
            deriv (A.activation ℓ) (z j) *
            deriv (fun s ↦ squaredErrorCost (Function.update aOut j s) y) (aOut j) ∧
      deriv (fun t ↦ squaredErrorCost (A.stepLayer θ ℓ (Function.update aPrev u t)) y) (aPrev u) =
        ∑ j : Fin (A.width (Fin.last (k + 1))),
          (θ ℓ).1 j u * deriv (A.activation ℓ) (z j) * (2 * (aOut j - y j)) := by
  intro ℓ aPrev z aOut
  have hmain :
      deriv (fun t ↦ squaredErrorCost (A.stepLayer θ ℓ (Function.update aPrev u t)) y) (aPrev u) =
        ∑ j : Fin (A.width (Fin.last (k + 1))),
          (θ ℓ).1 j u * deriv (A.activation ℓ) (z j) * (2 * (aOut j - y j)) := by
    have haOut : ∀ j, A.evalLayer θ a₀ ℓ.succ j = aOut j := fun j ↦ by
      simp only [ℓ, aOut, Fin.succ_last, FeedforwardNet.eval_eq_evalLayer_last]
    have hd := (A.hasDerivAt_layerCost_prev_activation θ a₀ ℓ y u hσ).deriv
    simp only [haOut] at hd
    exact hd
  refine ⟨?_, hmain⟩
  rw [hmain]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(FeedforwardNet.hasDerivAt_dense_coord (θ ℓ).1 (θ ℓ).2 aPrev j u).deriv,
    deriv_squaredErrorCost_coord aOut y j]

/-- Equation (5) (`model-reduction.tex:590-598`, ): partial
derivative of the output squared cost `C_{k+1}` with respect to output-layer bias `b_j^{(k)}`,
proving the chain-rule factorization and `σ_{k+1}'(z_j^{(k+1)}) * 2(a_j^{(k+1)} - y_j^{(k+1)})`. -/
theorem change_cost_bias_output {k : ℕ} (A : FeedforwardNet ℝ (k + 1)) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (y : Fin (A.width (Fin.last (k + 1))) → ℝ)
    (j : Fin (A.width (Fin.last (k + 1))))
    (hσ : DifferentiableAt ℝ (A.activation (Fin.last k))
      (A.preActivation θ a₀ (Fin.last k) j)) :
    let ℓ := Fin.last k
    let z := A.preActivation θ a₀ ℓ
    let aOut := A.eval θ a₀
    deriv (fun t ↦ A.outputCost (A.updateBias θ ℓ j t) a₀ y) ((θ ℓ).2 j) =
        deriv (fun t ↦ A.preActivation (A.updateBias θ ℓ j t) a₀ ℓ j) ((θ ℓ).2 j) *
          deriv (A.activation ℓ) (z j) *
          deriv (fun s ↦ squaredErrorCost (Function.update aOut j s) y) (aOut j) ∧
      deriv (fun t ↦ A.outputCost (A.updateBias θ ℓ j t) a₀ y) ((θ ℓ).2 j) =
        deriv (A.activation ℓ) (z j) * (2 * (aOut j - y j)) := by
  intro ℓ z aOut
  have hmain : deriv (fun t ↦ A.outputCost (A.updateBias θ ℓ j t) a₀ y) ((θ ℓ).2 j) =
      deriv (A.activation ℓ) (z j) * (2 * (aOut j - y j)) := by
    have hcost : ∀ t, A.layerCost (A.updateBias θ ℓ j t) a₀ ℓ.succ y =
        A.outputCost (A.updateBias θ ℓ j t) a₀ y := fun t ↦ by
      simp only [ℓ, Fin.succ_last, FeedforwardNet.layerCost_last]
    have haOut : A.evalLayer θ a₀ ℓ.succ j = aOut j := by
      simp only [ℓ, aOut, Fin.succ_last, FeedforwardNet.eval_eq_evalLayer_last]
    have hd := (A.hasDerivAt_layerCost_bias θ a₀ ℓ y j hσ).deriv
    simp only [hcost, haOut] at hd
    exact hd
  refine ⟨?_, hmain⟩
  rw [hmain, (A.hasDerivAt_preActivation_bias θ a₀ ℓ j).deriv,
    deriv_squaredErrorCost_coord aOut y j, one_mul]

/-- Equation (6) (`model-reduction.tex:600-611`, ): for
every layer `1 ≤ l ≤ k` (indexed by `ℓ : Fin k` with `l = ℓ + 1`), the partial derivative of the
layer-`l` squared cost `C_l` with respect to weight `w_{j,u}^{(l-1)}` satisfies both the three-term
chain rule and `a_u^{(l-1)} * σ_l'(z_j^{(l)}) * (2 * (a_j^{(l)} - y_j^{(l)}))`. -/
theorem change_cost_weight_general {k : ℕ} (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (ℓ : Fin k) (y : Fin (A.width ℓ.succ) → ℝ)
    (j : Fin (A.width ℓ.succ)) (u : Fin (A.width ℓ.castSucc))
    (hσ : DifferentiableAt ℝ (A.activation ℓ) (A.preActivation θ a₀ ℓ j)) :
    let z := A.preActivation θ a₀ ℓ
    let aCur := A.evalLayer θ a₀ ℓ.succ
    deriv (fun t ↦ A.layerCost (A.updateWeight θ ℓ j u t) a₀ ℓ.succ y) ((θ ℓ).1 j u) =
        deriv (fun t ↦ A.preActivation (A.updateWeight θ ℓ j u t) a₀ ℓ j) ((θ ℓ).1 j u) *
          deriv (A.activation ℓ) (z j) *
          deriv (fun s ↦ squaredErrorCost (Function.update aCur j s) y) (aCur j) ∧
      deriv (fun t ↦ A.layerCost (A.updateWeight θ ℓ j u t) a₀ ℓ.succ y) ((θ ℓ).1 j u) =
        A.evalLayer θ a₀ ℓ.castSucc u * deriv (A.activation ℓ) (z j) *
          (2 * (aCur j - y j)) := by
  intro z aCur
  have hmain := (A.hasDerivAt_layerCost_weight θ a₀ ℓ y j u hσ).deriv
  refine ⟨?_, hmain⟩
  rw [hmain, (A.hasDerivAt_preActivation_weight θ a₀ ℓ j u).deriv,
    deriv_squaredErrorCost_coord aCur y j]

/-- Arbitrary-depth recursive backpropagation of the output cost `C_k` with respect to every hidden
or output weight `w_{j,u}^{(ℓ)}`, bias `b_j^{(ℓ)}`, and layer activation `a_u^{(m)}`
(`model-reduction.tex:600-632`, `model-reduction.tex:704`). -/
theorem recursive_backpropagation_output_cost {k : ℕ} (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (y : Fin (A.width (Fin.last k)) → ℝ)
    (hdiff : A.DifferentiableAlong θ a₀) :
    (∀ (ℓ : Fin k) (j : Fin (A.width ℓ.succ)) (u : Fin (A.width ℓ.castSucc)),
      deriv (fun t ↦ A.outputCost (A.updateWeight θ ℓ j u t) a₀ y) ((θ ℓ).1 j u) =
        A.evalLayer θ a₀ ℓ.castSucc u * A.outputCostError θ a₀ y ℓ j) ∧
    (∀ (ℓ : Fin k) (j : Fin (A.width ℓ.succ)),
      deriv (fun t ↦ A.outputCost (A.updateBias θ ℓ j t) a₀ y) ((θ ℓ).2 j) =
        A.outputCostError θ a₀ y ℓ j) ∧
    (∀ (ℓ : Fin k) (u : Fin (A.width ℓ.castSucc)),
      deriv (fun t ↦ squaredErrorCost
          (A.evalFrom θ ℓ.castSucc (Function.update (A.evalLayer θ a₀ ℓ.castSucc) u t)) y)
          (A.evalLayer θ a₀ ℓ.castSucc u) =
        ∑ j : Fin (A.width ℓ.succ), (θ ℓ).1 j u * A.outputCostError θ a₀ y ℓ j) := by
  refine ⟨fun ℓ j u ↦ (A.hasDerivAt_outputCost_weight θ a₀ y hdiff ℓ j u).deriv,
    fun ℓ j ↦ (A.hasDerivAt_outputCost_bias θ a₀ y hdiff ℓ j).deriv,
    fun ℓ u ↦ ?_⟩
  rw [(A.hasDerivAt_outputCost_activation θ a₀ y hdiff ℓ.castSucc u).deriv,
    FeedforwardNet.activationSensitivity_castSucc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [A.outputCostError_eq_backpropError]

/-- Labeled training example pairing an input vector `x ∈ ℝ^{n_0}` with a desired output
`y ∈ ℝ^{n_k}` (`model-reduction.tex:553, 613-619`). -/
abbrev TrainingExample {k : ℕ} (A : FeedforwardNet ℝ k) : Type :=
  (Fin (A.width 0) → ℝ) × (Fin (A.width (Fin.last k)) → ℝ)

/-- Per-example squared-error loss `C^{(v)}(θ)` of network `A` on training example `z = (x, y)`. -/
def exampleLoss {k : ℕ} (A : FeedforwardNet ℝ k) (θ : A.Parameters) (z : TrainingExample A) : ℝ :=
  A.outputCost θ z.1 z.2

/-- Full empirical dataset cost `C(θ) = (1 / N) ∑_{v=1}^N C^{(v)}(θ)`, defined directly via the
canonical `Cslib.MachineLearning.empiricalRisk` (`model-reduction.tex:613-620, 706-707`). -/
noncomputable def datasetCost {k N : ℕ} (A : FeedforwardNet ℝ k)
    (S : Fin N → TrainingExample A) (θ : A.Parameters) : ℝ :=
  Cslib.MachineLearning.empiricalRisk (exampleLoss A) S θ

/-- Flattened dataset gradient vector `∇C(θ) = (1 / N) ∑_{v=1}^N ∇C^{(v)}(θ)` over all weights and
biases `A.ParameterIndex` (`model-reduction.tex:621-632, 706-707`). -/
noncomputable def datasetCostGrad {k N : ℕ} (A : FeedforwardNet ℝ k)
    (S : Fin N → TrainingExample A) (θ : A.Parameters) : A.ParameterIndex → ℝ :=
  fun idx ↦ (1 / (N : ℝ)) * ∑ v : Fin N, A.outputCostGrad θ (S v).1 (S v).2 idx

/-- Empirical dataset derivative and gradient averaging (`model-reduction.tex:614-632, 706-707`):
every weight derivative `∂C/∂w_{j,u}^{(ℓ)}` and bias derivative `∂C/∂b_j^{(ℓ)}` equals the average
`(1 / N) ∑_{v=1}^N ∂C^{(v)}/∂(·)` across training examples, `datasetCostGrad` represents the joint
Fréchet derivative `∇C`, and the negative gradient `-∇C` is the sample average of `-∇C^{(v)}`. -/
theorem datasetCost_derivatives_and_gradient {k N : ℕ} (A : FeedforwardNet ℝ k)
    (S : Fin N → TrainingExample A) (θ : A.Parameters)
    (hdiff : ∀ v : Fin N, A.DifferentiableAlong θ (S v).1) :
    (∀ (ℓ : Fin k) (j : Fin (A.width ℓ.succ)) (u : Fin (A.width ℓ.castSucc)),
      deriv (fun t ↦ datasetCost A S (A.updateWeight θ ℓ j u t)) ((θ ℓ).1 j u) =
        (1 / (N : ℝ)) *
          ∑ v : Fin N,
            deriv (fun t ↦ A.outputCost (A.updateWeight θ ℓ j u t) (S v).1 (S v).2)
              ((θ ℓ).1 j u)) ∧
    (∀ (ℓ : Fin k) (j : Fin (A.width ℓ.succ)),
      deriv (fun t ↦ datasetCost A S (A.updateBias θ ℓ j t)) ((θ ℓ).2 j) =
        (1 / (N : ℝ)) *
          ∑ v : Fin N,
            deriv (fun t ↦ A.outputCost (A.updateBias θ ℓ j t) (S v).1 (S v).2)
              ((θ ℓ).2 j)) ∧
    HasFDerivAt (fun p ↦ datasetCost A S (A.parameterEquiv.symm p))
      (∑ idx : A.ParameterIndex,
        datasetCostGrad A S θ idx •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A.ParameterIndex ↦ ℝ) idx)
      (A.parameterEquiv θ) ∧
    (-datasetCostGrad A S θ =
      fun idx ↦ (1 / (N : ℝ)) * ∑ v : Fin N, -A.outputCostGrad θ (S v).1 (S v).2 idx) := by
  refine ⟨fun ℓ j u ↦ ?_, fun ℓ j ↦ ?_, ?_, ?_⟩
  · have hsum : HasDerivAt
        (fun t ↦ (∑ v : Fin N, A.outputCost (A.updateWeight θ ℓ j u t) (S v).1 (S v).2) / N)
        ((∑ v : Fin N,
          deriv (fun t ↦ A.outputCost (A.updateWeight θ ℓ j u t) (S v).1 (S v).2)
            ((θ ℓ).1 j u)) / N)
        ((θ ℓ).1 j u) := by
      refine (HasDerivAt.fun_sum fun v _ ↦ ?_).div_const (N : ℝ)
      have hv := A.hasDerivAt_outputCost_weight θ (S v).1 (S v).2 (hdiff v) ℓ j u
      rwa [← hv.deriv] at hv
    have hfn : (fun t ↦ datasetCost A S (A.updateWeight θ ℓ j u t)) =
        fun t ↦ (∑ v : Fin N, A.outputCost (A.updateWeight θ ℓ j u t) (S v).1 (S v).2) / N :=
      funext fun t ↦ Cslib.MachineLearning.empiricalRisk_eq_sum_div (exampleLoss A) S _
    rw [hfn, hsum.deriv, div_eq_inv_mul, one_div]
  · have hsum : HasDerivAt
        (fun t ↦ (∑ v : Fin N, A.outputCost (A.updateBias θ ℓ j t) (S v).1 (S v).2) / N)
        ((∑ v : Fin N,
          deriv (fun t ↦ A.outputCost (A.updateBias θ ℓ j t) (S v).1 (S v).2)
            ((θ ℓ).2 j)) / N)
        ((θ ℓ).2 j) := by
      refine (HasDerivAt.fun_sum fun v _ ↦ ?_).div_const (N : ℝ)
      have hv := A.hasDerivAt_outputCost_bias θ (S v).1 (S v).2 (hdiff v) ℓ j
      rwa [← hv.deriv] at hv
    have hfn : (fun t ↦ datasetCost A S (A.updateBias θ ℓ j t)) =
        fun t ↦ (∑ v : Fin N, A.outputCost (A.updateBias θ ℓ j t) (S v).1 (S v).2) / N :=
      funext fun t ↦ Cslib.MachineLearning.empiricalRisk_eq_sum_div (exampleLoss A) S _
    rw [hfn, hsum.deriv, div_eq_inv_mul, one_div]
  · have hfn : (fun p ↦ datasetCost A S (A.parameterEquiv.symm p)) =
        fun p ↦ (1 / (N : ℝ)) *
          ∑ v : Fin N, A.outputCost (A.parameterEquiv.symm p) (S v).1 (S v).2 := by
      funext p
      rw [datasetCost, Cslib.MachineLearning.empiricalRisk_eq_sum_div, div_eq_inv_mul, one_div]
      rfl
    rw [hfn]
    have hf := (HasFDerivAt.fun_sum fun v (_ : v ∈ Finset.univ) ↦
      A.hasFDerivAt_outputCost_parameterVec θ (S v).1 (S v).2 (hdiff v)).const_mul (1 / (N : ℝ))
    convert hf using 1
    ext Δ
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, datasetCostGrad]
    calc
      ∑ idx : A.ParameterIndex,
          (1 / (N : ℝ)) * (∑ v : Fin N, A.outputCostGrad θ (S v).1 (S v).2 idx) * Δ idx
        = (1 / (N : ℝ)) * ∑ idx : A.ParameterIndex, ∑ v : Fin N,
            A.outputCostGrad θ (S v).1 (S v).2 idx * Δ idx := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun idx _ ↦ by rw [mul_assoc, Finset.sum_mul]
      _ = (1 / (N : ℝ)) * ∑ v : Fin N, ∑ idx : A.ParameterIndex,
            A.outputCostGrad θ (S v).1 (S v).2 idx * Δ idx := by
          rw [Finset.sum_comm]
  · funext idx
    simp only [Pi.neg_apply, datasetCostGrad, Finset.sum_neg_distrib, mul_neg]

/-- The `b`-th mini-batch of size `M` extracted from a dataset of `B * M` training examples
(`model-reduction.tex:645, 710-712`). -/
def miniBatch {Z : Type*} {B M : ℕ} (S : Fin (B * M) → Z) (b : Fin B) : Fin M → Z :=
  fun i ↦ S (finProdFinEquiv (b, i))

/-- Mini-batch decomposition of empirical cost and backpropagation gradient
(`model-reduction.tex:645, 710-712`): partitioning `B * M` training examples into `B` mini-batches
of size `M`, the average over all mini-batches of both `datasetCost` and `datasetCostGrad` equals
the exact full-dataset cost and gradient. -/
theorem miniBatch_average_cost_and_gradient {k B M : ℕ}
    (A : FeedforwardNet ℝ k) (S : Fin (B * M) → TrainingExample A) (θ : A.Parameters) :
    (1 / (B : ℝ)) * (∑ b : Fin B, datasetCost A (miniBatch S b) θ) = datasetCost A S θ ∧
      (fun idx ↦ (1 / (B : ℝ)) * ∑ b : Fin B, datasetCostGrad A (miniBatch S b) θ idx) =
        datasetCostGrad A S θ := by
  have hfold : ∀ f : TrainingExample A → ℝ,
      (1 / (B : ℝ)) * (∑ b : Fin B, (1 / (M : ℝ)) * ∑ i : Fin M, f (miniBatch S b i)) =
        (1 / ((B * M : ℕ) : ℝ)) * ∑ v : Fin (B * M), f (S v) := by
    intro f
    rw [← Finset.mul_sum, ← mul_assoc, one_div, one_div, one_div, Nat.cast_mul,
      _root_.mul_inv_rev, mul_comm (M : ℝ)⁻¹ (B : ℝ)⁻¹]
    congr 1
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv finProdFinEquiv _ (fun v ↦ f (S v)) fun _ ↦ rfl
  refine ⟨?_, funext fun idx ↦ hfold fun z ↦ A.outputCostGrad θ z.1 z.2 idx⟩
  have hcost := hfold (exampleLoss A θ)
  have hlhs : ∀ b : Fin B, datasetCost A (miniBatch S b) θ =
      (1 / (M : ℝ)) * ∑ i : Fin M, exampleLoss A θ (miniBatch S b i) := fun b ↦ by
    rw [datasetCost, Cslib.MachineLearning.empiricalRisk_eq_sum_div, div_eq_inv_mul, one_div]
  have hrhs : datasetCost A S θ =
      (1 / ((B * M : ℕ) : ℝ)) * ∑ v : Fin (B * M), exampleLoss A θ (S v) := by
    rw [datasetCost, Cslib.MachineLearning.empiricalRisk_eq_sum_div, div_eq_inv_mul, one_div]
  simpa only [hlhs, hrhs] using hcost

end Backpropagation

/-! ### Section 7: Gradient descent sensitivity and the 10-output digit-`8` example -/

section OptimizationSensitivity

private theorem neg_norm_le_inner_of_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g d : E) (hd : ‖d‖ = 1) :
    -‖g‖ ≤ inner ℝ g d := by
  have h := abs_real_inner_le_norm g d
  rw [hd, mul_one] at h
  exact (abs_le.mp h).1

private theorem inner_neg_inv_norm_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : E} (hg : g ≠ 0) :
    ‖-(‖g‖⁻¹ • g)‖ = 1 ∧ inner ℝ g (-(‖g‖⁻¹ • g)) = -‖g‖ := by
  have hnorm : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  constructor
  · rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm]
  · rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hnorm, one_mul]

private theorem eventually_lt_sub_smul_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {df : E →L[ℝ] ℝ} {x g : E}
    (hf : HasFDerivAt f df x) (hg_rep : ∀ v, df v = inner ℝ g v) (hg : g ≠ 0) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, f (x - η • g) < f x := by
  have hline : HasDerivAt (fun η : ℝ ↦ x - η • g) (-g) 0 := by
    have hsmul : HasDerivAt (fun η : ℝ ↦ η • g) g 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const g
    simpa only [zero_sub] using hsmul.const_sub x
  have hcomp : HasDerivAt (fun η : ℝ ↦ f (x - η • g)) (-‖g‖ ^ 2) 0 := by
    have h0 : HasFDerivAt f df (x - (0 : ℝ) • g) := by
      simpa only [zero_smul, sub_zero] using hf
    have hc := h0.comp_hasDerivAt 0 hline
    simpa only [Function.comp_def, hg_rep, inner_neg_right, real_inner_self_eq_norm_sq] using hc
  have hpos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
    (nhdsWithin_mono 0 (fun η (hη : η ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hη))
  have hev : ∀ᶠ η : ℝ in 𝓝[>] 0, slope (fun η : ℝ ↦ f (x - η • g)) 0 η < 0 :=
    hslope.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hev, self_mem_nhdsWithin] with η hlt (hη : 0 < η)
  rw [slope_def_field, zero_smul, sub_zero, sub_zero] at hlt
  have hsub : f (x - η • g) - f x < 0 := by
    have := mul_lt_mul_of_pos_right hlt hη
    rwa [div_mul_cancel₀ _ (ne_of_gt hη), zero_mul] at this
  linarith

private theorem abs_neg_smul_le_iff {ι : Type*} (g : ι → ℝ) {η : ℝ} (hη : 0 < η) (p q : ι) :
    |(-(η • g)) p| ≤ |(-(η • g)) q| ↔ |g p| ≤ |g q| := by
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, abs_neg, abs_mul, abs_of_pos hη]
  exact mul_le_mul_iff_right₀ hη

/-- Steepest-descent optimality and relative-importance preservation for the empirical dataset cost
(`model-reduction.tex:660-671`, `fig1_08`): on Euclidean parameter space, when `∇C(θ) ≠ 0`, the
normalized negative gradient minimizes the directional derivative over all unit steps, small steps
`-η ∇C(θ)` strictly decrease the dataset cost, and scaling by `η > 0` preserves all pairwise
component magnitude orderings. -/
theorem datasetCost_steepest_descent_and_scaling {k N : ℕ} (A : FeedforwardNet ℝ k)
    (S : Fin N → TrainingExample A) (θ : A.Parameters)
    (hdiff : ∀ v : Fin N, A.DifferentiableAlong θ (S v).1) :
    let gE : EuclideanSpace ℝ A.ParameterIndex :=
      WithLp.toLp 2 (datasetCostGrad A S θ)
    let pE : EuclideanSpace ℝ A.ParameterIndex :=
      WithLp.toLp 2 (A.parameterEquiv θ)
    let fE : EuclideanSpace ℝ A.ParameterIndex → ℝ :=
      fun q ↦ datasetCost A S (A.parameterEquiv.symm (WithLp.ofLp q))
    (∀ d : EuclideanSpace ℝ A.ParameterIndex, ‖d‖ = 1 → -‖gE‖ ≤ inner ℝ gE d) ∧
    (gE ≠ 0 → ‖-(‖gE‖⁻¹ • gE)‖ = 1 ∧ inner ℝ gE (-(‖gE‖⁻¹ • gE)) = -‖gE‖) ∧
    (gE ≠ 0 → ∀ᶠ η : ℝ in 𝓝[>] 0, fE (pE - η • gE) < fE pE) ∧
    (∀ {η : ℝ}, 0 < η → ∀ p q : A.ParameterIndex,
      |(-(η • datasetCostGrad A S θ)) p| ≤ |(-(η • datasetCostGrad A S θ)) q| ↔
        |datasetCostGrad A S θ p| ≤ |datasetCostGrad A S θ q|) := by
  intro gE pE fE
  refine ⟨fun d hd ↦ neg_norm_le_inner_of_norm_eq_one gE d hd,
    fun hg ↦ inner_neg_inv_norm_smul hg, fun hg ↦ ?_,
    fun hη p q ↦ abs_neg_smul_le_iff (datasetCostGrad A S θ) hη p q⟩
  have hfP := (datasetCost_derivatives_and_gradient A S θ hdiff).2.2.1
  have hofLp : HasFDerivAt (WithLp.ofLp : EuclideanSpace ℝ A.ParameterIndex → A.ParameterIndex → ℝ)
      (WithLp.linearEquiv 2 ℝ (A.ParameterIndex → ℝ)).toContinuousLinearMap pE :=
    (WithLp.linearEquiv 2 ℝ (A.ParameterIndex → ℝ)).toContinuousLinearMap.hasFDerivAt
  have hfE := hfP.comp pE hofLp
  refine eventually_lt_sub_smul_of_hasFDerivAt hfE (fun v ↦ ?_) hg
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, gE]
  refine Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _

/-- Preceding-layer brightness proportionality (`model-reduction.tex:694`):
`|∂C_k / ∂w_{j,u}^{(ℓ)}| = |a_u^{(ℓ)}| * |∂C_k / ∂b_j^{(ℓ)}|`, so whenever `∂C_k / ∂b_j^{(ℓ)} ≠ 0`,
a brighter preceding neuron `|a_u^{(ℓ)}| < |a_v^{(ℓ)}|` has strictly larger weight-gradient
magnitude. -/
theorem weight_gradient_proportional_to_activation {k : ℕ} (A : FeedforwardNet ℝ k)
    (θ : A.Parameters) (a₀ : Fin (A.width 0) → ℝ) (y : Fin (A.width (Fin.last k)) → ℝ)
    (hdiff : A.DifferentiableAlong θ a₀) (ℓ : Fin k) (j : Fin (A.width ℓ.succ)) :
    (∀ u : Fin (A.width ℓ.castSucc),
      |deriv (fun t ↦ A.outputCost (A.updateWeight θ ℓ j u t) a₀ y) ((θ ℓ).1 j u)| =
        |A.evalLayer θ a₀ ℓ.castSucc u| *
          |deriv (fun t ↦ A.outputCost (A.updateBias θ ℓ j t) a₀ y) ((θ ℓ).2 j)|) ∧
    (deriv (fun t ↦ A.outputCost (A.updateBias θ ℓ j t) a₀ y) ((θ ℓ).2 j) ≠ 0 →
      ∀ u v : Fin (A.width ℓ.castSucc),
        |A.evalLayer θ a₀ ℓ.castSucc u| < |A.evalLayer θ a₀ ℓ.castSucc v| →
        |deriv (fun t ↦ A.outputCost (A.updateWeight θ ℓ j u t) a₀ y) ((θ ℓ).1 j u)| <
          |deriv (fun t ↦ A.outputCost (A.updateWeight θ ℓ j v t) a₀ y) ((θ ℓ).1 j v)|) := by
  have hrec := recursive_backpropagation_output_cost A θ a₀ y hdiff
  have hmag : ∀ u : Fin (A.width ℓ.castSucc),
      |deriv (fun t ↦ A.outputCost (A.updateWeight θ ℓ j u t) a₀ y) ((θ ℓ).1 j u)| =
        |A.evalLayer θ a₀ ℓ.castSucc u| *
          |deriv (fun t ↦ A.outputCost (A.updateBias θ ℓ j t) a₀ y) ((θ ℓ).2 j)| := by
    intro u
    rw [hrec.1 ℓ j u, hrec.2.1 ℓ j, abs_mul]
  refine ⟨hmag, fun hne u v hlt ↦ ?_⟩
  rw [hmag u, hmag v]
  exact mul_lt_mul_of_pos_right hlt (abs_pos.mpr hne)

/-- Three mechanisms to strictly increase a neuron's activation `σ(∑_u w_u a_u + b)` for any
strictly increasing activation `σ` (in particular `logisticCurve`, `model-reduction.tex:692-699`):
(1) increasing the bias, (2) increasing a weight on a positive preceding activation, or
(3) brightening positively-weighted preceding neurons and dimming negatively-weighted ones with at
least one strict adjustment. -/
theorem three_ways_to_increase_activation {n : ℕ} {σ : ℝ → ℝ} (hσ : StrictMono σ)
    (w a : Fin n → ℝ) (b : ℝ) :
    (∀ b' : ℝ, b < b' → σ (w ⬝ᵥ a + b) < σ (w ⬝ᵥ a + b')) ∧
    (∀ (u : Fin n) (w' : ℝ), 0 < a u → w u < w' →
      σ (w ⬝ᵥ a + b) < σ (Function.update w u w' ⬝ᵥ a + b)) ∧
    (∀ a' : Fin n → ℝ,
      (∀ u, 0 < w u → a u ≤ a' u) →
      (∀ u, w u < 0 → a' u ≤ a u) →
      (∃ u, w u ≠ 0 ∧ ((0 < w u ∧ a u < a' u) ∨ (w u < 0 ∧ a' u < a u))) →
      σ (w ⬝ᵥ a + b) < σ (w ⬝ᵥ a' + b)) := by
  refine ⟨fun b' hb ↦ hσ (add_lt_add_right hb _), fun u w' hau hw ↦ hσ (add_lt_add_left ?_ b),
    fun a' hpos hneg hex ↦ hσ (add_lt_add_left ?_ b)⟩
  · refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨u, Finset.mem_univ u, ?_⟩
    · by_cases hi : i = u
      · subst hi
        rw [Function.update_self]
        exact (mul_lt_mul_of_pos_right hw hau).le
      · rw [Function.update_of_ne hi]
    · rw [Function.update_self]
      exact mul_lt_mul_of_pos_right hw hau
  · rcases hex with ⟨u₀, _, hstrict⟩
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨u₀, Finset.mem_univ u₀, ?_⟩
    · rcases lt_trichotomy (w i) 0 with hlt | hzero | hgt
      · exact mul_le_mul_of_nonpos_left (hneg i hlt) hlt.le
      · simp only [hzero, zero_mul, le_refl]
      · exact mul_le_mul_of_nonneg_left (hpos i hgt) hgt.le
    · rcases hstrict with ⟨hgt, hlt⟩ | ⟨hneg', hlt⟩
      · exact mul_lt_mul_of_pos_left hlt hgt
      · exact mul_lt_mul_of_neg_left hlt hneg'

/-- Untrained 10-output digit-classification activation vector from `model-reduction.tex:678-690`,
where coordinate `j : Fin 10` represents digit `j` (`a_{j+1}^{(k)}` in 1-based notation). -/
noncomputable def digitEightExampleOutput : Fin 10 → ℝ :=
  ![0.4, 0.7, 0.2, 0.1, 0.0, 0.4, 1.0, 0.1, 0.0, 0.3]

/-- One-hot target vector for digit `8` (1-based index `9`, `Fin 10` index `8`) in
`model-reduction.tex:690`: `1` at index `8` and `0` at all other digits `0, …, 7, 9`. -/
def digitEightTarget : Fin 10 → ℝ :=
  Pi.single ⟨8, by omega⟩ 1

/-- In the 10-output digit-`8` classification example (`model-reduction.tex:678-691`), the cost
derivative with respect to the digit-`8` activation (`Fin` index `8`, `a_9^{(k)} = 0.0`) is `-2`
(driving an upward nudge toward `1`), the cost derivative with respect to the digit-`3` activation
(`Fin` index `3`, `a_4^{(k)} = 0.1`) is `+0.2` (driving a smaller downward nudge toward `0`), and
the digit-`8` nudge has strictly greater magnitude (`2 > 0.2`). -/
theorem digitEight_nudge_comparison :
    let d8 := deriv (fun s ↦ squaredErrorCost
      (Function.update digitEightExampleOutput ⟨8, by omega⟩ s) digitEightTarget)
      (digitEightExampleOutput ⟨8, by omega⟩)
    let d3 := deriv (fun s ↦ squaredErrorCost
      (Function.update digitEightExampleOutput ⟨3, by omega⟩ s) digitEightTarget)
      (digitEightExampleOutput ⟨3, by omega⟩)
    d8 = -2 ∧ d3 = (1 : ℝ) / 5 ∧ |d3| < |d8| := by
  intro d8 d3
  have hd8 : d8 = -2 := by
    simp only [d8, deriv_squaredErrorCost_coord, digitEightExampleOutput, digitEightTarget,
      Pi.single_eq_same]
    norm_num
  have hd3 : d3 = (1 : ℝ) / 5 := by
    have hne : (⟨3, by omega⟩ : Fin 10) ≠ ⟨8, by omega⟩ := by decide
    simp only [d3, deriv_squaredErrorCost_coord, digitEightExampleOutput, digitEightTarget,
      Pi.single_eq_of_ne hne]
    norm_num
  refine ⟨hd8, hd3, ?_⟩
  rw [hd8, hd3]
  norm_num

end OptimizationSensitivity

end Papers.arxiv_2207_14620

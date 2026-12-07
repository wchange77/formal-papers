module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janavi Bhalala and B. Veena S. N. Rao,
   "Neural solver for sixth-order ordinary differential equations", arXiv:2509.11541 (v1),
   https://arxiv.org/abs/2509.11541. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2509_11541.Defs

import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Feedforward Solver Architecture, Symmetry Obstruction, Glorot Initializers, and Activations

This module establishes the architectural, probabilistic, and calculus properties of the
feedforward neural network (`FFNN`) framework in Sections 2, 2.1, and 3 of `arXiv:2509.11541v1`:

1. **Structural invariants, `ℝ^{49}` surjectivity, hidden-layer expansion, and `C^∞` smoothness**:
   dimension, depth, hidden-width, positive-dimension, and parameter-count (`49`) invariants for
   `IsSolverArchitecture`, `IsSingleHiddenFFNN`, and `IsTwoHiddenFFNN`; surjectivity of
   `solverFFNNOfParams` onto all `[1, 16, 1]` networks; explicit hidden-neuron sum expansions
   matching Eqs. (6)–(7); arbitrary-order smoothness (`ContDiff ℝ k`, including `k = 6` and joint
   smoothness in `(θ, x)`); and a concrete non-constant `[1, 16, 1]` witness
   `nontrivialSolverFFNN`.
2. **Identical-weight symmetry obstruction**: forward hidden-neuron collapse of a single-hidden
   network with identical hidden rows and biases to an effective width-`1` network, exact partial
   derivatives of a differentiable objective with respect to hidden weights and biases, equality
   of partial derivatives across symmetric hidden nodes, and invariance of identical hidden rows
   and biases under a gradient-descent parameter update.
3. **Glorot normal and Glorot uniform initializers**: probability measures `glorotNormalMeasure`
   and `glorotUniformMeasure` on `ℝ`, proof that both are genuine probability measures with zero
   mean and identical second moment / variance `2 / (inNodes + outNodes)` when
   `0 < inNodes + outNodes`, and exact specializations (`2 / 17`, `√(2 / 17)`, `√(6 / 17)`) for
   the `[1, 16, 1]` solver layers `(1, 16)` and `(16, 1)`.
4. **Squashing activations, Sigmoid, Tanh, and Softmax calculus**: bounded monotone squashing
   functions `IsSquashingOn` (satisfied by `Real.sigmoid` on `[0, 1]` and `Real.tanh` on
   `[-1, 1]`, and refuted for the linear output activation `id`), Sigmoid formula and derivative
   Eqs. (2)–(3), Tanh smoothness and derivative `1 - tanh(x)^2`, and finite-dimensional Softmax
   `softmaxVec` together with its simplex properties, shift invariance, coordinate Jacobian
   formula `softmaxJacobianEntry` matching Eqs. (4)–(5), and row/column sum vanishing.

## Main declarations

- **Architecture invariants, surjectivity, and smoothness**:
  `Papers.arxiv_2509_11541.IsTwoHiddenFFNN.inDim_eq`,
  `Papers.arxiv_2509_11541.IsTwoHiddenFFNN.outDim_eq`,
  `Papers.arxiv_2509_11541.IsTwoHiddenFFNN.length_eq`,
  `Papers.arxiv_2509_11541.IsTwoHiddenFFNN.paramCount_eq`,
  `Papers.arxiv_2509_11541.IsSingleHiddenFFNN.inDim_eq`,
  `Papers.arxiv_2509_11541.IsSingleHiddenFFNN.outDim_eq`,
  `Papers.arxiv_2509_11541.IsSingleHiddenFFNN.length_eq`,
  `Papers.arxiv_2509_11541.IsSingleHiddenFFNN.paramCount_eq`,
  `Papers.arxiv_2509_11541.IsSolverArchitecture.inDim_eq`,
  `Papers.arxiv_2509_11541.IsSolverArchitecture.outDim_eq`,
  `Papers.arxiv_2509_11541.IsSolverArchitecture.length_eq`,
  `Papers.arxiv_2509_11541.IsSolverArchitecture.hiddenLength_eq`,
  `Papers.arxiv_2509_11541.IsSolverArchitecture.hiddenDim_eq`,
  `Papers.arxiv_2509_11541.IsSolverArchitecture.paramCount_eq`,
  `Papers.arxiv_2509_11541.IsSolverArchitecture.hasPosDims`,
  `Papers.arxiv_2509_11541.exists_solverFFNNOfParams_eq`,
  `Papers.arxiv_2509_11541.isSolverArchitecture_iff_exists_params`,
  `Papers.arxiv_2509_11541.exists_evalParamSolverFFNN_eq`,
  `Papers.arxiv_2509_11541.realize_singleHiddenFFNN_apply`,
  `Papers.arxiv_2509_11541.realize_singleHiddenFFNN_apply_of_bias_eq_zero`,
  `Papers.arxiv_2509_11541.evalParamSolverFFNN_eq_sum`,
  `Papers.arxiv_2509_11541.contDiff_evalSolverFFNN`,
  `Papers.arxiv_2509_11541.contDiff_six_evalSolverFFNN`,
  `Papers.arxiv_2509_11541.contDiff_evalParamSolverFFNN`,
  `Papers.arxiv_2509_11541.contDiff_six_evalParamSolverFFNN`,
  `Papers.arxiv_2509_11541.contDiff_uncurry_evalParamSolverFFNN`,
  `Papers.arxiv_2509_11541.nontrivialSolverFFNN`,
  `Papers.arxiv_2509_11541.isSolverArchitecture_nontrivialSolverFFNN`,
  `Papers.arxiv_2509_11541.evalSolverFFNN_nontrivialSolverFFNN_zero_ne_one`.
- **Identical-weight symmetry obstruction**:
  `Papers.arxiv_2509_11541.multidimAct_eval_eq_of_identical_rows`,
  `Papers.arxiv_2509_11541.realize_singleHiddenFFNN_eq_width_one_of_identical_rows`,
  `Papers.arxiv_2509_11541.updateWeightEntry`,
  `Papers.arxiv_2509_11541.hasDerivAt_loss_updateWeight`,
  `Papers.arxiv_2509_11541.hasDerivAt_loss_updateBias`,
  `Papers.arxiv_2509_11541.partialDeriv_weight_eq_of_identical_rows`,
  `Papers.arxiv_2509_11541.partialDeriv_bias_eq_of_identical_rows`,
  `Papers.arxiv_2509_11541.gdUpdate_preserves_identical_rows_and_biases`.
- **Glorot normal and Glorot uniform initializers**:
  `Papers.arxiv_2509_11541.glorotNormalStd`,
  `Papers.arxiv_2509_11541.glorotNormalVar`,
  `Papers.arxiv_2509_11541.glorotNormalMeasure`,
  `Papers.arxiv_2509_11541.glorotUniformBound`,
  `Papers.arxiv_2509_11541.glorotUniformMeasure`,
  `Papers.arxiv_2509_11541.isProbabilityMeasure_glorotNormalMeasure`,
  `Papers.arxiv_2509_11541.isProbabilityMeasure_glorotUniformMeasure`,
  `Papers.arxiv_2509_11541.integral_id_glorotNormalMeasure`,
  `Papers.arxiv_2509_11541.integral_id_glorotUniformMeasure`,
  `Papers.arxiv_2509_11541.integral_sq_glorotNormalMeasure`,
  `Papers.arxiv_2509_11541.integral_sq_glorotUniformMeasure`,
  `Papers.arxiv_2509_11541.glorot_solver_layer_parameters`.
- **Squashing, Sigmoid, Tanh, and Softmax activations**:
  `Papers.arxiv_2509_11541.IsSquashingOn`,
  `Papers.arxiv_2509_11541.not_isSquashingOn_id`,
  `Papers.arxiv_2509_11541.sigmoid_eq_one_div`,
  `Papers.arxiv_2509_11541.isSquashingOn_sigmoid`,
  `Papers.arxiv_2509_11541.strictMono_sigmoid_and_range`,
  `Papers.arxiv_2509_11541.contDiff_top_sigmoid`,
  `Papers.arxiv_2509_11541.hasDerivAt_sigmoid_eq`,
  `Papers.arxiv_2509_11541.deriv_sigmoid_apply`,
  `Papers.arxiv_2509_11541.isSquashingOn_tanh`,
  `Papers.arxiv_2509_11541.strictMono_tanh_and_mem_Ioo`,
  `Papers.arxiv_2509_11541.contDiff_top_tanh`,
  `Papers.arxiv_2509_11541.hasDerivAt_tanh_eq_one_sub_sq`,
  `Papers.arxiv_2509_11541.deriv_tanh_eq_one_sub_sq`,
  `Papers.arxiv_2509_11541.softmaxVec`,
  `Papers.arxiv_2509_11541.softmaxJacobianEntry`,
  `Papers.arxiv_2509_11541.softmaxVec_eq_exp_div`,
  `Papers.arxiv_2509_11541.softmaxVec_pos`,
  `Papers.arxiv_2509_11541.softmaxVec_mem_Icc`,
  `Papers.arxiv_2509_11541.sum_softmaxVec`,
  `Papers.arxiv_2509_11541.softmaxVec_add_const`,
  `Papers.arxiv_2509_11541.hasDerivAt_softmaxVec_update`,
  `Papers.arxiv_2509_11541.hasDerivAt_softmaxVec_update_self`,
  `Papers.arxiv_2509_11541.hasDerivAt_softmaxVec_update_of_ne`,
  `Papers.arxiv_2509_11541.sum_softmaxJacobianEntry_right`,
  `Papers.arxiv_2509_11541.sum_softmaxJacobianEntry_left`.

## Source correspondence

From `draft-HO-ODE.tex`:

- Section 2 (Neural network architecture), lines 178–189: `IsTwoHiddenFFNN.*`,
  `IsSingleHiddenFFNN.*`, `multidimAct_eval_eq_of_identical_rows`,
  `realize_singleHiddenFFNN_eq_width_one_of_identical_rows`,
  `partialDeriv_weight_eq_of_identical_rows`, `partialDeriv_bias_eq_of_identical_rows`,
  `gdUpdate_preserves_identical_rows_and_biases`.
- Section 2, line 200 and Section 3, line 320: `glorotNormalStd`, `glorotNormalVar`,
  `glorotNormalMeasure`, `glorotUniformBound`, `glorotUniformMeasure`,
  `isProbabilityMeasure_glorotNormalMeasure`, `isProbabilityMeasure_glorotUniformMeasure`,
  `integral_id_glorotNormalMeasure`, `integral_id_glorotUniformMeasure`,
  `integral_sq_glorotNormalMeasure`, `integral_sq_glorotUniformMeasure`,
  `glorot_solver_layer_parameters`.
- Section 2.1, lines 206–225: `IsSquashingOn`, `not_isSquashingOn_id`, `sigmoid_eq_one_div`,
  `isSquashingOn_sigmoid`, `strictMono_sigmoid_and_range`, `contDiff_top_sigmoid`,
  `hasDerivAt_sigmoid_eq`, `deriv_sigmoid_apply`, `isSquashingOn_tanh`,
  `strictMono_tanh_and_mem_Ioo`, `contDiff_top_tanh`, `hasDerivAt_tanh_eq_one_sub_sq`,
  `deriv_tanh_eq_one_sub_sq`, `softmaxVec`, `softmaxJacobianEntry`, `softmaxVec_eq_exp_div`,
  `hasDerivAt_softmaxVec_update`, `sum_softmaxJacobianEntry_right`,
  `sum_softmaxJacobianEntry_left`.
- Section 2.1, Eqs. (6)–(7), lines 226–234 and Section 3, lines 316–319:
  `IsSolverArchitecture.*`, `exists_solverFFNNOfParams_eq`, `realize_singleHiddenFFNN_apply`,
  `realize_singleHiddenFFNN_apply_of_bias_eq_zero`, `contDiff_evalSolverFFNN`,
  `contDiff_evalParamSolverFFNN`, `contDiff_uncurry_evalParamSolverFFNN`, `nontrivialSolverFFNN`.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace Papers.arxiv_2509_11541

/-! ### 1. Structural Invariants, `ℝ^{49}` Surjectivity, Eqs. (6)–(7), and Smoothness -/

section ArchitectureInvariants

/-- Every network satisfying `IsTwoHiddenFFNN n h₁ h₂ m` has input dimension `n`. -/
theorem IsTwoHiddenFFNN.inDim_eq {n h₁ h₂ m : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsTwoHiddenFFNN n h₁ h₂ m Φ) : Φ.inDim = n := by
  let Φ₀ := twoHiddenFFNN (⟨0, 0⟩ : NeuralNetwork.AffineLayer n h₁)
    (⟨0, 0⟩ : NeuralNetwork.AffineLayer h₁ h₂) (⟨0, 0⟩ : NeuralNetwork.AffineLayer h₂ m)
  exact NeuralNetwork.ANN.inDim_eq_of_dims_eq (Φ₂ := Φ₀) (isTwoHiddenFFNN_iff.mp h)

/-- Every network satisfying `IsTwoHiddenFFNN n h₁ h₂ m` has output dimension `m`. -/
theorem IsTwoHiddenFFNN.outDim_eq {n h₁ h₂ m : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsTwoHiddenFFNN n h₁ h₂ m Φ) : Φ.outDim = m := by
  let Φ₀ := twoHiddenFFNN (⟨0, 0⟩ : NeuralNetwork.AffineLayer n h₁)
    (⟨0, 0⟩ : NeuralNetwork.AffineLayer h₁ h₂) (⟨0, 0⟩ : NeuralNetwork.AffineLayer h₂ m)
  exact NeuralNetwork.ANN.outDim_eq_of_dims_eq (Φ₂ := Φ₀) (isTwoHiddenFFNN_iff.mp h)

/-- Every network satisfying `IsTwoHiddenFFNN n h₁ h₂ m` has affine depth `3` and `2` hidden
layers. -/
theorem IsTwoHiddenFFNN.length_eq {n h₁ h₂ m : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsTwoHiddenFFNN n h₁ h₂ m Φ) : Φ.length = 3 ∧ Φ.hiddenLength = 2 := by
  let Φ₀ := twoHiddenFFNN (⟨0, 0⟩ : NeuralNetwork.AffineLayer n h₁)
    (⟨0, 0⟩ : NeuralNetwork.AffineLayer h₁ h₂) (⟨0, 0⟩ : NeuralNetwork.AffineLayer h₂ m)
  have hlen : Φ.length = 3 :=
    NeuralNetwork.ANN.length_eq_of_dims_eq (Φ₂ := Φ₀) (isTwoHiddenFFNN_iff.mp h)
  exact ⟨hlen, by rw [NeuralNetwork.ANN.hiddenLength_def, hlen]⟩

/-- Every network satisfying `IsTwoHiddenFFNN n h₁ h₂ m` has parameter count
`h₁ * (n + 1) + h₂ * (h₁ + 1) + m * (h₂ + 1)`. -/
theorem IsTwoHiddenFFNN.paramCount_eq {n h₁ h₂ m : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsTwoHiddenFFNN n h₁ h₂ m Φ) :
    Φ.paramCount = h₁ * (n + 1) + h₂ * (h₁ + 1) + m * (h₂ + 1) := by
  let Φ₀ := twoHiddenFFNN (⟨0, 0⟩ : NeuralNetwork.AffineLayer n h₁)
    (⟨0, 0⟩ : NeuralNetwork.AffineLayer h₁ h₂) (⟨0, 0⟩ : NeuralNetwork.AffineLayer h₂ m)
  rw [NeuralNetwork.ANN.paramCount_eq_of_dims_eq (Φ₂ := Φ₀) (isTwoHiddenFFNN_iff.mp h)]
  exact paramCount_twoHiddenFFNN _ _ _

/-- Every network satisfying `IsSingleHiddenFFNN n h m` has input dimension `n`. -/
theorem IsSingleHiddenFFNN.inDim_eq {n h m : ℕ} {Φ : NeuralNetwork.ANN}
    (hΦ : IsSingleHiddenFFNN n h m Φ) : Φ.inDim = n := by
  let Φ₀ := singleHiddenFFNN (⟨0, 0⟩ : NeuralNetwork.AffineLayer n h)
    (⟨0, 0⟩ : NeuralNetwork.AffineLayer h m)
  exact NeuralNetwork.ANN.inDim_eq_of_dims_eq (Φ₂ := Φ₀) (isSingleHiddenFFNN_iff.mp hΦ)

/-- Every network satisfying `IsSingleHiddenFFNN n h m` has output dimension `m`. -/
theorem IsSingleHiddenFFNN.outDim_eq {n h m : ℕ} {Φ : NeuralNetwork.ANN}
    (hΦ : IsSingleHiddenFFNN n h m Φ) : Φ.outDim = m := by
  let Φ₀ := singleHiddenFFNN (⟨0, 0⟩ : NeuralNetwork.AffineLayer n h)
    (⟨0, 0⟩ : NeuralNetwork.AffineLayer h m)
  exact NeuralNetwork.ANN.outDim_eq_of_dims_eq (Φ₂ := Φ₀) (isSingleHiddenFFNN_iff.mp hΦ)

/-- Every network satisfying `IsSingleHiddenFFNN n h m` has affine depth `2`. -/
theorem IsSingleHiddenFFNN.length_eq {n h m : ℕ} {Φ : NeuralNetwork.ANN}
    (hΦ : IsSingleHiddenFFNN n h m Φ) : Φ.length = 2 := by
  let Φ₀ := singleHiddenFFNN (⟨0, 0⟩ : NeuralNetwork.AffineLayer n h)
    (⟨0, 0⟩ : NeuralNetwork.AffineLayer h m)
  exact NeuralNetwork.ANN.length_eq_of_dims_eq (Φ₂ := Φ₀) (isSingleHiddenFFNN_iff.mp hΦ)

/-- Every network satisfying `IsSingleHiddenFFNN n h m` has parameter count
`h * (n + 1) + m * (h + 1)`. -/
theorem IsSingleHiddenFFNN.paramCount_eq {n h m : ℕ} {Φ : NeuralNetwork.ANN}
    (hΦ : IsSingleHiddenFFNN n h m Φ) :
    Φ.paramCount = h * (n + 1) + m * (h + 1) := by
  let Φ₀ := singleHiddenFFNN (⟨0, 0⟩ : NeuralNetwork.AffineLayer n h)
    (⟨0, 0⟩ : NeuralNetwork.AffineLayer h m)
  exact NeuralNetwork.ANN.paramCount_eq_of_dims_eq (Φ₂ := Φ₀) (isSingleHiddenFFNN_iff.mp hΦ)

/-- Every `[1, 16, 1]` solver network has input dimension `1`. -/
theorem IsSolverArchitecture.inDim_eq {Φ : NeuralNetwork.ANN}
    (h : IsSolverArchitecture Φ) : Φ.inDim = 1 :=
  (isSolverArchitecture_iff_isSingleHiddenFFNN.mp h).inDim_eq

/-- Every `[1, 16, 1]` solver network has output dimension `1`. -/
theorem IsSolverArchitecture.outDim_eq {Φ : NeuralNetwork.ANN}
    (h : IsSolverArchitecture Φ) : Φ.outDim = 1 :=
  (isSolverArchitecture_iff_isSingleHiddenFFNN.mp h).outDim_eq

/-- Every `[1, 16, 1]` solver network has affine depth `2`. -/
theorem IsSolverArchitecture.length_eq {Φ : NeuralNetwork.ANN}
    (h : IsSolverArchitecture Φ) : Φ.length = 2 :=
  (isSolverArchitecture_iff_isSingleHiddenFFNN.mp h).length_eq

/-- Every `[1, 16, 1]` solver network has `1` hidden layer. -/
theorem IsSolverArchitecture.hiddenLength_eq {Φ : NeuralNetwork.ANN}
    (h : IsSolverArchitecture Φ) : Φ.hiddenLength = 1 := by
  rw [NeuralNetwork.ANN.hiddenLength_def, h.length_eq]

/-- Every `[1, 16, 1]` solver network has hidden-width list `[16]`. -/
theorem IsSolverArchitecture.hiddenDim_eq {Φ : NeuralNetwork.ANN}
    (h : IsSolverArchitecture Φ) : Φ.hiddenDim = [16] := by
  rw [NeuralNetwork.ANN.hiddenDim_def, isSolverArchitecture_iff.mp h]
  rfl

/-- Every `[1, 16, 1]` solver network has `49` learnable scalar parameters. -/
theorem IsSolverArchitecture.paramCount_eq {Φ : NeuralNetwork.ANN}
    (h : IsSolverArchitecture Φ) : Φ.paramCount = 49 :=
  (isSolverArchitecture_iff_isSingleHiddenFFNN.mp h).paramCount_eq

/-- Every `[1, 16, 1]` solver network has strictly positive layer dimensions (`HasPosDims`). -/
theorem IsSolverArchitecture.hasPosDims {Φ : NeuralNetwork.ANN}
    (h : IsSolverArchitecture Φ) : Φ.HasPosDims := by
  rw [NeuralNetwork.ANN.hasPosDims_def, isSolverArchitecture_iff.mp h]
  simp

/-- Surjectivity of `solverFFNNOfParams`: every `Φ : NeuralNetwork.ANN` satisfying
`IsSolverArchitecture Φ` is equal to `solverFFNNOfParams θ` for some `θ : Fin 49 → ℝ`. -/
theorem exists_solverFFNNOfParams_eq {Φ : NeuralNetwork.ANN}
    (h : IsSolverArchitecture Φ) : ∃ θ : Fin 49 → ℝ, solverFFNNOfParams θ = Φ := by
  have hin : Φ.inDim = 1 := h.inDim_eq
  have hout : Φ.outDim = 1 := h.outDim_eq
  have hdims : Φ.dims = [1, 16, 1] := isSolverArchitecture_iff.mp h
  rcases Φ with ⟨m, n, c⟩
  dsimp only at hin hout
  subst hin; subst hout
  have hc_dims : c.dims = zeroSolverFFNN.chain.dims := by
    rw [← NeuralNetwork.ANN.dims_mk 1 1 c, hdims, ← dims_zeroSolverFFNN]
    rfl
  obtain ⟨θ, hθ⟩ := zeroSolverFFNN.chain.exists_ofParams_eq_of_dims_eq c hc_dims
  exact ⟨θ, (solverFFNNOfParams_def θ).trans (congrArg (NeuralNetwork.ANN.mk 1 1) hθ)⟩

/-- Characterization of `IsSolverArchitecture` as the exact range of `solverFFNNOfParams`. -/
theorem isSolverArchitecture_iff_exists_params {Φ : NeuralNetwork.ANN} :
    IsSolverArchitecture Φ ↔ ∃ θ : Fin 49 → ℝ, solverFFNNOfParams θ = Φ :=
  ⟨exists_solverFFNNOfParams_eq, fun ⟨θ, hθ⟩ ↦ hθ ▸ isSolverArchitecture_solverFFNNOfParams θ⟩

/-- Every scalar realization `evalSolverFFNN Φ hin hout` of a `[1, 16, 1]` solver network is
represented as `evalParamSolverFFNN θ` for some parameter vector `θ : Fin 49 → ℝ`. -/
theorem exists_evalParamSolverFFNN_eq {Φ : NeuralNetwork.ANN}
    (h : IsSolverArchitecture Φ) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) :
    ∃ θ : Fin 49 → ℝ, evalSolverFFNN Φ hin hout = evalParamSolverFFNN θ := by
  obtain ⟨θ, rfl⟩ := exists_solverFFNNOfParams_eq h
  have hin' : hin = rfl := Subsingleton.elim _ _
  have hout' : hout = rfl := Subsingleton.elim _ _
  subst hin'; subst hout'
  exact ⟨θ, (evalParamSolverFFNN_def θ).symm⟩

/-- Explicit hidden-neuron sum expansion for `singleHiddenFFNN L₁ L₂` with hidden activation `σ`
and affine biases `L₁.bias`, `L₂.bias`. -/
theorem realize_singleHiddenFFNN_apply {n h m : ℕ}
    (L₁ : NeuralNetwork.AffineLayer n h) (L₂ : NeuralNetwork.AffineLayer h m)
    (σ : ℝ → ℝ) (x : Fin n → ℝ) (j : Fin m) :
    (singleHiddenFFNN L₁ L₂).realize σ x j =
      (∑ i : Fin h, L₂.weight j i *
        σ ((∑ k : Fin n, L₁.weight i k * x k) + L₁.bias i)) + L₂.bias j := by
  simp only [realize_singleHiddenFFNN, NeuralNetwork.AffineLayer.eval_apply,
    Matrix.mulVec, dotProduct, NeuralNetwork.multidimAct_apply]

/-- Zero-bias hidden-neuron expansion for `singleHiddenFFNN L₁ L₂`: when `L₁.bias = 0` and
`L₂.bias = 0`, output `j` equals `∑ i, L₂.weight j i * σ (∑ k, L₁.weight i k * x k)`. -/
theorem realize_singleHiddenFFNN_apply_of_bias_eq_zero {n h m : ℕ}
    (L₁ : NeuralNetwork.AffineLayer n h) (L₂ : NeuralNetwork.AffineLayer h m)
    (hb₁ : L₁.bias = 0) (hb₂ : L₂.bias = 0)
    (σ : ℝ → ℝ) (x : Fin n → ℝ) (j : Fin m) :
    (singleHiddenFFNN L₁ L₂).realize σ x j =
      ∑ i : Fin h, L₂.weight j i * σ (∑ k : Fin n, L₁.weight i k * x k) := by
  simp [realize_singleHiddenFFNN_apply, hb₁, hb₂]

/-- Explicit 16-neuron `Real.tanh` expansion of `evalParamSolverFFNN θ x` in terms of the flat
coordinate entries of `θ : Fin 49 → ℝ`. -/
theorem evalParamSolverFFNN_eq_sum (θ : Fin 49 → ℝ) (x : ℝ) :
    evalParamSolverFFNN θ x =
      (∑ i : Fin 16, θ (Fin.natAdd 32 (finProdFinEquiv ((0 : Fin 1), i.castSucc))) *
        Real.tanh (θ (Fin.castAdd 17 (finProdFinEquiv (i, (0 : Fin 1).castSucc))) * x +
          θ (Fin.castAdd 17 (finProdFinEquiv (i, Fin.last 1))))) +
      θ (Fin.natAdd 32 (finProdFinEquiv ((0 : Fin 1), Fin.last 16))) := by
  rw [evalParamSolverFFNN_eq_realize]
  simp [Matrix.mulVec, dotProduct]

/-- Every `Real.tanh`-activated scalar solver realization `evalSolverFFNN Φ hin hout` is
`ContDiff ℝ k` on `ℝ` for every regularity order `k : WithTop ℕ∞`. -/
theorem contDiff_evalSolverFFNN (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) {k : WithTop ℕ∞} :
    ContDiff ℝ k (evalSolverFFNN Φ hin hout) := by
  rw [evalSolverFFNN_def]
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
    ((Φ.contDiff_realizeAt NeuralNetwork.contDiff_tanh hin hout).comp
      (contDiff_pi.mpr fun _ ↦ contDiff_id))

/-- In particular, `evalSolverFFNN Φ hin hout` is `C^6` on `ℝ`, so its sixth-order jet `jet6` is
classical everywhere. -/
theorem contDiff_six_evalSolverFFNN (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) :
    ContDiff ℝ 6 (evalSolverFFNN Φ hin hout) :=
  contDiff_evalSolverFFNN Φ hin hout

/-- Every parameterized `[1, 16, 1]` solver realization `evalParamSolverFFNN θ` is `ContDiff ℝ k`
for all `k : WithTop ℕ∞`. -/
theorem contDiff_evalParamSolverFFNN (θ : Fin 49 → ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (evalParamSolverFFNN θ) := by
  rw [evalParamSolverFFNN_def]
  exact contDiff_evalSolverFFNN (solverFFNNOfParams θ) rfl rfl

/-- Every parameterized `[1, 16, 1]` solver realization `evalParamSolverFFNN θ` is `C^6` on `ℝ`. -/
theorem contDiff_six_evalParamSolverFFNN (θ : Fin 49 → ℝ) :
    ContDiff ℝ 6 (evalParamSolverFFNN θ) :=
  contDiff_evalParamSolverFFNN θ

/-- Joint `C^∞` smoothness of `(θ, x) ↦ evalParamSolverFFNN θ x` on `(Fin 49 → ℝ) × ℝ` for every
regularity order `k : WithTop ℕ∞`. -/
theorem contDiff_uncurry_evalParamSolverFFNN {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : (Fin 49 → ℝ) × ℝ ↦ evalParamSolverFFNN p.1 p.2) := by
  have heq : (fun p : (Fin 49 → ℝ) × ℝ ↦ evalParamSolverFFNN p.1 p.2) =
      fun p : (Fin 49 → ℝ) × ℝ ↦
        (∑ i : Fin 16,
          p.1 (Fin.natAdd 32 (finProdFinEquiv ((0 : Fin 1), i.castSucc))) *
            Real.tanh (p.1 (Fin.castAdd 17 (finProdFinEquiv (i, (0 : Fin 1).castSucc))) * p.2 +
              p.1 (Fin.castAdd 17 (finProdFinEquiv (i, Fin.last 1))))) +
        p.1 (Fin.natAdd 32 (finProdFinEquiv ((0 : Fin 1), Fin.last 16))) :=
    funext fun p ↦ evalParamSolverFFNN_eq_sum p.1 p.2
  rw [heq]
  have hcoord : ∀ idx : Fin 49, ContDiff ℝ k (fun p : (Fin 49 → ℝ) × ℝ ↦ p.1 idx) :=
    fun idx ↦ (contDiff_apply ℝ (fun _ : Fin 49 ↦ ℝ) idx).comp contDiff_fst
  refine (ContDiff.sum fun i _ ↦ (hcoord _).mul ?_).add (hcoord _)
  exact Real.contDiff_tanh.comp (((hcoord _).mul contDiff_snd).add (hcoord _))

/-- Concrete non-constant `[1, 16, 1]` solver network with unit weights and zero biases. -/
def nontrivialSolverFFNN : NeuralNetwork.ANN :=
  singleHiddenFFNN
    (⟨Matrix.of fun _ _ ↦ (1 : ℝ), 0⟩ : NeuralNetwork.AffineLayer 1 16)
    (⟨Matrix.of fun _ _ ↦ (1 : ℝ), 0⟩ : NeuralNetwork.AffineLayer 16 1)

lemma nontrivialSolverFFNN_def :
    nontrivialSolverFFNN =
      singleHiddenFFNN
        (⟨Matrix.of fun _ _ ↦ (1 : ℝ), 0⟩ : NeuralNetwork.AffineLayer 1 16)
        (⟨Matrix.of fun _ _ ↦ (1 : ℝ), 0⟩ : NeuralNetwork.AffineLayer 16 1) := rfl

/-- `nontrivialSolverFFNN` belongs to the `[1, 16, 1]` solver architecture class. -/
theorem isSolverArchitecture_nontrivialSolverFFNN :
    IsSolverArchitecture nontrivialSolverFFNN := rfl

/-- Evaluating `nontrivialSolverFFNN` at `x` yields `16 * Real.tanh x`. -/
theorem evalSolverFFNN_nontrivialSolverFFNN (x : ℝ) :
    evalSolverFFNN nontrivialSolverFFNN rfl rfl x = 16 * Real.tanh x := by
  have heq : evalSolverFFNN nontrivialSolverFFNN rfl rfl x =
      (⟨Matrix.of fun _ _ ↦ (1 : ℝ), 0⟩ : NeuralNetwork.AffineLayer 16 1).eval
        (NeuralNetwork.multidimAct Real.tanh
          ((⟨Matrix.of fun _ _ ↦ (1 : ℝ), 0⟩ : NeuralNetwork.AffineLayer 1 16).eval
            (fun _ ↦ x))) 0 :=
    evalSolverFFNN_singleHiddenFFNN _ _ x
  rw [heq]
  simp [Matrix.mulVec, dotProduct, Finset.sum_const, nsmul_eq_mul]

/-- Intended-domain non-constancy check: `nontrivialSolverFFNN` takes distinct values at the
boundary endpoints `x = 0` and `x = 1`. -/
theorem evalSolverFFNN_nontrivialSolverFFNN_zero_ne_one :
    evalSolverFFNN nontrivialSolverFFNN rfl rfl 0 ≠
      evalSolverFFNN nontrivialSolverFFNN rfl rfl 1 := by
  rw [evalSolverFFNN_nontrivialSolverFFNN, evalSolverFFNN_nontrivialSolverFFNN,
    Real.tanh_zero, mul_zero]
  have hpos : 0 < Real.tanh 1 := by
    simpa only [Real.tanh_zero] using Real.tanh_strictMono zero_lt_one
  linarith

end ArchitectureInvariants

/-! ### 2. Identical-Weight Symmetry Obstruction -/

section SymmetryObstruction

private lemma eval_eq_of_row_bias_eq {n h : ℕ} (L₁ : NeuralNetwork.AffineLayer n h)
    {i₁ i₂ : Fin h} (hW : ∀ j : Fin n, L₁.weight i₁ j = L₁.weight i₂ j)
    (hb : L₁.bias i₁ = L₁.bias i₂) (x : Fin n → ℝ) :
    L₁.eval x i₁ = L₁.eval x i₂ := by
  simp only [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, hb]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hW j]

/-- Forward hidden-neuron symmetry: if hidden layer `L₁` has identical weight rows and identical
biases across all hidden neurons, then for every activation `σ`, input `x`, and hidden nodes
`i₁, i₂`, the activated hidden outputs at `i₁` and `i₂` coincide. -/
theorem multidimAct_eval_eq_of_identical_rows {n h : ℕ} (L₁ : NeuralNetwork.AffineLayer n h)
    (hW : ∀ i₁ i₂ : Fin h, ∀ j : Fin n, L₁.weight i₁ j = L₁.weight i₂ j)
    (hb : ∀ i₁ i₂ : Fin h, L₁.bias i₁ = L₁.bias i₂)
    (σ : ℝ → ℝ) (x : Fin n → ℝ) (i₁ i₂ : Fin h) :
    NeuralNetwork.multidimAct σ (L₁.eval x) i₁ =
      NeuralNetwork.multidimAct σ (L₁.eval x) i₂ := by
  simp only [NeuralNetwork.multidimAct_apply]
  rw [eval_eq_of_row_bias_eq L₁ (hW i₁ i₂) (hb i₁ i₂) x]

/-- Effective width-`1` collapse: if `0 < h` and hidden layer `L₁ : AffineLayer n h` has identical
weight rows and identical biases across all `h` hidden neurons, then `(singleHiddenFFNN L₁ L₂)`
computes the exact same function on `ℝ^n` as a width-`1` single-hidden-layer network. -/
theorem realize_singleHiddenFFNN_eq_width_one_of_identical_rows {n h m : ℕ}
    (hh : 0 < h) (L₁ : NeuralNetwork.AffineLayer n h) (L₂ : NeuralNetwork.AffineLayer h m)
    (hW : ∀ i₁ i₂ : Fin h, ∀ j : Fin n, L₁.weight i₁ j = L₁.weight i₂ j)
    (hb : ∀ i₁ i₂ : Fin h, L₁.bias i₁ = L₁.bias i₂) (σ : ℝ → ℝ) :
    let i₀ : Fin h := ⟨0, hh⟩
    let L₁' : NeuralNetwork.AffineLayer n 1 :=
      ⟨Matrix.of fun _ j ↦ L₁.weight i₀ j, fun _ ↦ L₁.bias i₀⟩
    let L₂' : NeuralNetwork.AffineLayer 1 m :=
      ⟨Matrix.of fun r _ ↦ ∑ i : Fin h, L₂.weight r i, L₂.bias⟩
    ∀ x : Fin n → ℝ,
      (singleHiddenFFNN L₁ L₂).realize σ x = (singleHiddenFFNN L₁' L₂').realize σ x := by
  intro i₀ L₁' L₂' x
  simp only [realize_singleHiddenFFNN]
  ext r
  simp only [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
    NeuralNetwork.multidimAct_apply]
  congr 1
  have hact : ∀ i : Fin h,
      σ ((∑ k : Fin n, L₁.weight i k * x k) + L₁.bias i) =
        σ ((∑ k : Fin n, L₁.weight i₀ k * x k) + L₁.bias i₀) := fun i ↦ by
    congr 1
    rw [hb i i₀]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hW i i₀ k]
  simp only [L₁', L₂', Matrix.of_apply, Fin.sum_univ_one, hact, ← Finset.sum_mul]

/-- Replace entry `(i, k)` of a weight matrix `W : Matrix (Fin h) (Fin n) ℝ` by `t`, leaving all
other entries unchanged. -/
def updateWeightEntry {n h : ℕ} (W : Matrix (Fin h) (Fin n) ℝ)
    (i : Fin h) (k : Fin n) (t : ℝ) : Matrix (Fin h) (Fin n) ℝ :=
  Matrix.of fun u j ↦ if u = i ∧ j = k then t else W u j

lemma updateWeightEntry_def {n h : ℕ} (W : Matrix (Fin h) (Fin n) ℝ)
    (i : Fin h) (k : Fin n) (t : ℝ) :
    updateWeightEntry W i k t = Matrix.of fun u j ↦ if u = i ∧ j = k then t else W u j := rfl

@[simp, grind =]
lemma updateWeightEntry_apply {n h : ℕ} (W : Matrix (Fin h) (Fin n) ℝ)
    (i : Fin h) (k : Fin n) (t : ℝ) (u : Fin h) (j : Fin n) :
    updateWeightEntry W i k t u j = if u = i ∧ j = k then t else W u j := rfl

@[simp, grind =]
lemma updateWeightEntry_self {n h : ℕ} (W : Matrix (Fin h) (Fin n) ℝ)
    (i : Fin h) (k : Fin n) :
    updateWeightEntry W i k (W i k) = W := by
  ext u j
  by_cases hu : u = i <;> by_cases hj : j = k <;> simp [hu, hj]

/-- Exact partial derivative of
`t ↦ ψ ((singleHiddenFFNN ⟨updateWeightEntry L₁.weight i k t, L₁.bias⟩ L₂).realize σ x)` with
respect to hidden weight entry `L₁.weight i k` for any differentiable activation `σ` and
differentiable objective `ψ : (Fin m → ℝ) → ℝ`. -/
theorem hasDerivAt_loss_updateWeight {n h m : ℕ}
    (L₁ : NeuralNetwork.AffineLayer n h) (L₂ : NeuralNetwork.AffineLayer h m)
    {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {ψ : (Fin m → ℝ) → ℝ} (hψ : Differentiable ℝ ψ)
    (x : Fin n → ℝ) (i : Fin h) (k : Fin n) :
    HasDerivAt
      (fun t ↦ ψ ((singleHiddenFFNN
        ⟨updateWeightEntry L₁.weight i k t, L₁.bias⟩ L₂).realize σ x))
      (fderiv ℝ ψ ((singleHiddenFFNN L₁ L₂).realize σ x)
        (fun r ↦ L₂.weight r i * (deriv σ (L₁.eval x i) * x k)))
      (L₁.weight i k) := by
  let g : ℝ → Fin m → ℝ := fun t ↦
    (singleHiddenFFNN ⟨updateWeightEntry L₁.weight i k t, L₁.bias⟩ L₂).realize σ x
  have hg_at : g (L₁.weight i k) = (singleHiddenFFNN L₁ L₂).realize σ x := by
    simp only [g, realize_singleHiddenFFNN, updateWeightEntry_self]
  have hg_deriv : HasDerivAt g
      (fun r ↦ L₂.weight r i * (deriv σ (L₁.eval x i) * x k)) (L₁.weight i k) := by
    refine hasDerivAt_pi.mpr fun r ↦ ?_
    have hcoord : (fun t ↦ g t r) = fun t ↦
        (∑ u : Fin h, L₂.weight r u * σ ((∑ j : Fin n,
          updateWeightEntry L₁.weight i k t u j * x j) + L₁.bias u)) + L₂.bias r :=
      funext fun t ↦ realize_singleHiddenFFNN_apply _ L₂ σ x r
    rw [hcoord]
    have hsum : HasDerivAt
        (fun t ↦ ∑ u : Fin h, L₂.weight r u * σ ((∑ j : Fin n,
          updateWeightEntry L₁.weight i k t u j * x j) + L₁.bias u))
        (∑ u ∈ (Finset.univ : Finset (Fin h)),
          if u = i then L₂.weight r i * (deriv σ (L₁.eval x i) * x k) else 0)
        (L₁.weight i k) := by
      refine HasDerivAt.fun_sum fun u _ ↦ ?_
      by_cases hui : u = i
      · subst hui
        simp only [↓reduceIte, updateWeightEntry_apply, true_and]
        have hlin : HasDerivAt
            (fun t ↦ (∑ j : Fin n, (if j = k then t else L₁.weight u j) * x j) + L₁.bias u)
            (x k) (L₁.weight u k) := by
          have hs : HasDerivAt
              (fun t ↦ ∑ j : Fin n, (if j = k then t else L₁.weight u j) * x j)
              (∑ j ∈ (Finset.univ : Finset (Fin n)), if j = k then x k else 0)
              (L₁.weight u k) := by
            refine HasDerivAt.fun_sum fun j _ ↦ ?_
            by_cases hjk : j = k
            · subst hjk
              simp only [↓reduceIte]
              simpa using (hasDerivAt_id (L₁.weight u j)).mul_const (x j)
            · simp only [ite_eq_right_iff.mpr fun h ↦ (hjk h).elim]
              exact hasDerivAt_const _ _
          simpa using hs.add_const (L₁.bias u)
        have heval_u :
            (∑ j : Fin n, (if j = k then L₁.weight u k else L₁.weight u j) * x j) +
              L₁.bias u = L₁.eval x u := by
          simp only [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j = k <;> simp [hj]
        have hσu : HasDerivAt σ (deriv σ (L₁.eval x u))
            ((∑ j : Fin n, (if j = k then L₁.weight u k else L₁.weight u j) * x j) +
              L₁.bias u) := by
          rw [heval_u]
          exact (hσ (L₁.eval x u)).hasDerivAt
        exact (hσu.comp (L₁.weight u k) hlin).const_mul (L₂.weight r u)
      · simp only [updateWeightEntry_apply, hui, false_and, ↓reduceIte]
        exact hasDerivAt_const _ _
    simpa using hsum.add_const (L₂.bias r)
  have hψ_at : HasFDerivAt ψ (fderiv ℝ ψ ((singleHiddenFFNN L₁ L₂).realize σ x))
      (g (L₁.weight i k)) :=
    hg_at.symm ▸ (hψ ((singleHiddenFFNN L₁ L₂).realize σ x)).hasFDerivAt
  exact hψ_at.comp_hasDerivAt (L₁.weight i k) hg_deriv

/-- Exact partial derivative of `t ↦ ψ ((singleHiddenFFNN ⟨W, update b i t⟩ L₂).realize σ x)`
with respect to hidden bias entry `b i` for any differentiable activation `σ` and differentiable
objective `ψ : (Fin m → ℝ) → ℝ`. -/
theorem hasDerivAt_loss_updateBias {n h m : ℕ}
    (L₁ : NeuralNetwork.AffineLayer n h) (L₂ : NeuralNetwork.AffineLayer h m)
    {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {ψ : (Fin m → ℝ) → ℝ} (hψ : Differentiable ℝ ψ)
    (x : Fin n → ℝ) (i : Fin h) :
    HasDerivAt
      (fun t ↦ ψ ((singleHiddenFFNN ⟨L₁.weight, Function.update L₁.bias i t⟩ L₂).realize σ x))
      (fderiv ℝ ψ ((singleHiddenFFNN L₁ L₂).realize σ x)
        (fun r ↦ L₂.weight r i * deriv σ (L₁.eval x i)))
      (L₁.bias i) := by
  let g : ℝ → Fin m → ℝ := fun t ↦
    (singleHiddenFFNN ⟨L₁.weight, Function.update L₁.bias i t⟩ L₂).realize σ x
  have hg_at : g (L₁.bias i) = (singleHiddenFFNN L₁ L₂).realize σ x := by
    simp only [g, realize_singleHiddenFFNN, Function.update_eq_self]
  have hg_deriv : HasDerivAt g
      (fun r ↦ L₂.weight r i * deriv σ (L₁.eval x i)) (L₁.bias i) := by
    refine hasDerivAt_pi.mpr fun r ↦ ?_
    have hcoord : (fun t ↦ g t r) = fun t ↦
        (∑ u : Fin h, L₂.weight r u * σ ((∑ j : Fin n, L₁.weight u j * x j) +
          Function.update L₁.bias i t u)) + L₂.bias r :=
      funext fun t ↦ realize_singleHiddenFFNN_apply _ L₂ σ x r
    rw [hcoord]
    have hsum : HasDerivAt
        (fun t ↦ ∑ u : Fin h, L₂.weight r u * σ ((∑ j : Fin n, L₁.weight u j * x j) +
          Function.update L₁.bias i t u))
        (∑ u ∈ (Finset.univ : Finset (Fin h)),
          if u = i then L₂.weight r i * deriv σ (L₁.eval x i) else 0)
        (L₁.bias i) := by
      refine HasDerivAt.fun_sum fun u _ ↦ ?_
      by_cases hui : u = i
      · subst hui
        simp only [Function.update_self, ↓reduceIte]
        have hlin : HasDerivAt
            (fun t ↦ (∑ j : Fin n, L₁.weight u j * x j) + t) 1 (L₁.bias u) := by
          simpa using (hasDerivAt_id (L₁.bias u)).const_add (∑ j : Fin n, L₁.weight u j * x j)
        have hσu : HasDerivAt σ (deriv σ (L₁.eval x u))
            ((∑ j : Fin n, L₁.weight u j * x j) + L₁.bias u) :=
          (hσ (L₁.eval x u)).hasDerivAt
        have hcomp : HasDerivAt
            (fun t ↦ σ ((∑ j : Fin n, L₁.weight u j * x j) + t))
            (deriv σ (L₁.eval x u) * 1) (L₁.bias u) :=
          hσu.comp (L₁.bias u) hlin
        rw [mul_one] at hcomp
        exact hcomp.const_mul (L₂.weight r u)
      · simp only [Function.update_of_ne hui, ite_eq_right_iff.mpr fun h ↦ (hui h).elim]
        exact hasDerivAt_const _ _
    simpa using hsum.add_const (L₂.bias r)
  have hψ_at : HasFDerivAt ψ (fderiv ℝ ψ ((singleHiddenFFNN L₁ L₂).realize σ x))
      (g (L₁.bias i)) :=
    hg_at.symm ▸ (hψ ((singleHiddenFFNN L₁ L₂).realize σ x)).hasFDerivAt
  exact hψ_at.comp_hasDerivAt (L₁.bias i) hg_deriv

/-- Gradient symmetry with respect to hidden weights: if hidden nodes `i₁, i₂` share identical
incoming weights (`∀ j, L₁.weight i₁ j = L₁.weight i₂ j`), identical biases
(`L₁.bias i₁ = L₁.bias i₂`), and identical outgoing column weights
(`∀ r, L₂.weight r i₁ = L₂.weight r i₂`), then for every differentiable `σ`, differentiable `ψ`,
input `x`, and input coordinate `k`, both weight partial-derivative paths are differentiable and
have equal derivatives at `L₁.weight i₁ k` and `L₁.weight i₂ k`. -/
theorem partialDeriv_weight_eq_of_identical_rows {n h m : ℕ}
    (L₁ : NeuralNetwork.AffineLayer n h) (L₂ : NeuralNetwork.AffineLayer h m)
    {i₁ i₂ : Fin h} (hW : ∀ j : Fin n, L₁.weight i₁ j = L₁.weight i₂ j)
    (hb : L₁.bias i₁ = L₁.bias i₂) (hV : ∀ r : Fin m, L₂.weight r i₁ = L₂.weight r i₂)
    {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {ψ : (Fin m → ℝ) → ℝ} (hψ : Differentiable ℝ ψ)
    (x : Fin n → ℝ) (k : Fin n) :
    let φ := fun (i : Fin h) (t : ℝ) ↦ ψ ((singleHiddenFFNN
      ⟨updateWeightEntry L₁.weight i k t, L₁.bias⟩ L₂).realize σ x)
    DifferentiableAt ℝ (φ i₁) (L₁.weight i₁ k) ∧
      DifferentiableAt ℝ (φ i₂) (L₁.weight i₂ k) ∧
      deriv (φ i₁) (L₁.weight i₁ k) = deriv (φ i₂) (L₁.weight i₂ k) := by
  intro φ
  have hd₁ := hasDerivAt_loss_updateWeight L₁ L₂ hσ hψ x i₁ k
  have hd₂ := hasDerivAt_loss_updateWeight L₁ L₂ hσ hψ x i₂ k
  refine ⟨hd₁.differentiableAt, hd₂.differentiableAt, ?_⟩
  rw [hd₁.deriv, hd₂.deriv]
  congr 1
  ext r
  rw [hV r, eval_eq_of_row_bias_eq L₁ hW hb x]

/-- Gradient symmetry with respect to hidden biases: under the same symmetry hypotheses at hidden
nodes `i₁, i₂`, both bias partial-derivative paths are differentiable and have equal derivatives at
`L₁.bias i₁` and `L₁.bias i₂`. -/
theorem partialDeriv_bias_eq_of_identical_rows {n h m : ℕ}
    (L₁ : NeuralNetwork.AffineLayer n h) (L₂ : NeuralNetwork.AffineLayer h m)
    {i₁ i₂ : Fin h} (hW : ∀ j : Fin n, L₁.weight i₁ j = L₁.weight i₂ j)
    (hb : L₁.bias i₁ = L₁.bias i₂) (hV : ∀ r : Fin m, L₂.weight r i₁ = L₂.weight r i₂)
    {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {ψ : (Fin m → ℝ) → ℝ} (hψ : Differentiable ℝ ψ)
    (x : Fin n → ℝ) :
    let φb := fun (i : Fin h) (t : ℝ) ↦
      ψ ((singleHiddenFFNN ⟨L₁.weight, Function.update L₁.bias i t⟩ L₂).realize σ x)
    DifferentiableAt ℝ (φb i₁) (L₁.bias i₁) ∧
      DifferentiableAt ℝ (φb i₂) (L₁.bias i₂) ∧
      deriv (φb i₁) (L₁.bias i₁) = deriv (φb i₂) (L₁.bias i₂) := by
  intro φb
  have hd₁ := hasDerivAt_loss_updateBias L₁ L₂ hσ hψ x i₁
  have hd₂ := hasDerivAt_loss_updateBias L₁ L₂ hσ hψ x i₂
  refine ⟨hd₁.differentiableAt, hd₂.differentiableAt, ?_⟩
  rw [hd₁.deriv, hd₂.deriv]
  congr 1
  ext r
  rw [hV r, eval_eq_of_row_bias_eq L₁ hW hb x]

/-- Step invariance of identical hidden weights and biases under gradient descent: if all hidden
rows, hidden biases, and outgoing columns coincide, one gradient-descent step with learning rate
`η` preserves identical hidden weight rows and identical hidden biases. -/
theorem gdUpdate_preserves_identical_rows_and_biases {n h m : ℕ}
    (L₁ : NeuralNetwork.AffineLayer n h) (L₂ : NeuralNetwork.AffineLayer h m)
    (hW : ∀ i₁ i₂ : Fin h, ∀ j : Fin n, L₁.weight i₁ j = L₁.weight i₂ j)
    (hb : ∀ i₁ i₂ : Fin h, L₁.bias i₁ = L₁.bias i₂)
    (hV : ∀ i₁ i₂ : Fin h, ∀ r : Fin m, L₂.weight r i₁ = L₂.weight r i₂)
    {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {ψ : (Fin m → ℝ) → ℝ} (hψ : Differentiable ℝ ψ)
    (x : Fin n → ℝ) (η : ℝ) (i₁ i₂ : Fin h) :
    (∀ k : Fin n,
      L₁.weight i₁ k -
          η * deriv (fun t ↦ ψ ((singleHiddenFFNN
            ⟨updateWeightEntry L₁.weight i₁ k t, L₁.bias⟩ L₂).realize σ x)) (L₁.weight i₁ k) =
        L₁.weight i₂ k -
          η * deriv (fun t ↦ ψ ((singleHiddenFFNN
            ⟨updateWeightEntry L₁.weight i₂ k t, L₁.bias⟩ L₂).realize σ x)) (L₁.weight i₂ k)) ∧
      L₁.bias i₁ -
          η * deriv (fun t ↦ ψ ((singleHiddenFFNN
            ⟨L₁.weight, Function.update L₁.bias i₁ t⟩ L₂).realize σ x)) (L₁.bias i₁) =
        L₁.bias i₂ -
          η * deriv (fun t ↦ ψ ((singleHiddenFFNN
            ⟨L₁.weight, Function.update L₁.bias i₂ t⟩ L₂).realize σ x)) (L₁.bias i₂) := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hgk := (partialDeriv_weight_eq_of_identical_rows L₁ L₂
      (hW i₁ i₂) (hb i₁ i₂) (hV i₁ i₂) hσ hψ x k).2.2
    congr 1
    · exact hW i₁ i₂ k
    · exact congrArg (η * ·) hgk
  · have hgb := (partialDeriv_bias_eq_of_identical_rows L₁ L₂
      (hW i₁ i₂) (hb i₁ i₂) (hV i₁ i₂) hσ hψ x).2.2
    congr 1
    · exact hb i₁ i₂
    · exact congrArg (η * ·) hgb

end SymmetryObstruction

/-! ### 3. Glorot Normal and Glorot Uniform Initializers -/

section GlorotInitializers

/-- Glorot (Xavier) normal standard deviation `√(2 / (inNodes + outNodes))`. -/
noncomputable def glorotNormalStd (inNodes outNodes : ℕ) : ℝ :=
  √(2 / ((inNodes : ℝ) + (outNodes : ℝ)))

lemma glorotNormalStd_def (inNodes outNodes : ℕ) :
    glorotNormalStd inNodes outNodes = √(2 / ((inNodes : ℝ) + (outNodes : ℝ))) := rfl

/-- Glorot (Xavier) variance `2 / (inNodes + outNodes)` as a nonnegative real `ℝ≥0`. -/
noncomputable def glorotNormalVar (inNodes outNodes : ℕ) : ℝ≥0 :=
  2 / ((inNodes : ℝ≥0) + (outNodes : ℝ≥0))

lemma glorotNormalVar_def (inNodes outNodes : ℕ) :
    glorotNormalVar inNodes outNodes = 2 / ((inNodes : ℝ≥0) + (outNodes : ℝ≥0)) := rfl

@[simp, grind =]
lemma coe_glorotNormalVar (inNodes outNodes : ℕ) :
    (glorotNormalVar inNodes outNodes : ℝ) = 2 / ((inNodes : ℝ) + (outNodes : ℝ)) := by
  simp [glorotNormalVar_def]

/-- Squaring `glorotNormalStd` recovers `(glorotNormalVar inNodes outNodes : ℝ)`. -/
@[simp, grind =]
theorem sq_glorotNormalStd (inNodes outNodes : ℕ) :
    glorotNormalStd inNodes outNodes ^ 2 = (glorotNormalVar inNodes outNodes : ℝ) := by
  rw [glorotNormalStd_def, coe_glorotNormalVar, Real.sq_sqrt (by positivity)]

/-- Glorot normal probability measure `N(0, 2 / (inNodes + outNodes))` on `ℝ`. -/
noncomputable def glorotNormalMeasure (inNodes outNodes : ℕ) : MeasureTheory.Measure ℝ :=
  ProbabilityTheory.gaussianReal 0 (glorotNormalVar inNodes outNodes)

lemma glorotNormalMeasure_def (inNodes outNodes : ℕ) :
    glorotNormalMeasure inNodes outNodes =
      ProbabilityTheory.gaussianReal 0 (glorotNormalVar inNodes outNodes) := rfl

/-- Half-width `√(6 / (inNodes + outNodes))` of the symmetric Glorot uniform interval. -/
noncomputable def glorotUniformBound (inNodes outNodes : ℕ) : ℝ :=
  √(6 / ((inNodes : ℝ) + (outNodes : ℝ)))

lemma glorotUniformBound_def (inNodes outNodes : ℕ) :
    glorotUniformBound inNodes outNodes = √(6 / ((inNodes : ℝ) + (outNodes : ℝ))) := rfl

/-- Squaring `glorotUniformBound` yields `6 / (inNodes + outNodes)`. -/
@[simp, grind =]
theorem sq_glorotUniformBound (inNodes outNodes : ℕ) :
    glorotUniformBound inNodes outNodes ^ 2 = 6 / ((inNodes : ℝ) + (outNodes : ℝ)) := by
  rw [glorotUniformBound_def, Real.sq_sqrt (by positivity)]

/-- Glorot uniform probability measure on `[-r, r]` where `r = glorotUniformBound inNodes outNodes`,
defined via `ProbabilityTheory.cond MeasureTheory.volume (Set.Icc (-r) r)`. -/
noncomputable def glorotUniformMeasure (inNodes outNodes : ℕ) : MeasureTheory.Measure ℝ :=
  ProbabilityTheory.cond MeasureTheory.volume
    (Set.Icc (-glorotUniformBound inNodes outNodes) (glorotUniformBound inNodes outNodes))

lemma glorotUniformMeasure_def (inNodes outNodes : ℕ) :
    glorotUniformMeasure inNodes outNodes =
      ProbabilityTheory.cond MeasureTheory.volume
        (Set.Icc (-glorotUniformBound inNodes outNodes) (glorotUniformBound inNodes outNodes)) :=
  rfl

/-- Compatibility with `MeasureTheory.pdf.IsUniform`: the identity map on `ℝ` has uniform law on
`[-r, r]` under `glorotUniformMeasure inNodes outNodes`. -/
theorem isUniform_id_glorotUniformMeasure (inNodes outNodes : ℕ) :
    MeasureTheory.pdf.IsUniform (id : ℝ → ℝ)
      (Set.Icc (-glorotUniformBound inNodes outNodes) (glorotUniformBound inNodes outNodes))
      (glorotUniformMeasure inNodes outNodes) MeasureTheory.volume :=
  MeasureTheory.pdf.IsUniform.cond

private lemma glorotUniformBound_pos {inNodes outNodes : ℕ} (h : 0 < inNodes + outNodes) :
    0 < glorotUniformBound inNodes outNodes := by
  have hsum : (0 : ℝ) < (inNodes : ℝ) + (outNodes : ℝ) := by exact_mod_cast h
  rw [glorotUniformBound_def]
  exact Real.sqrt_pos.mpr (by positivity)

private lemma glorotUniformMeasure_eq_tauCetiUniform (inNodes outNodes : ℕ) :
    glorotUniformMeasure inNodes outNodes =
      TauCeti.Probability.uniformMeasure
        (-glorotUniformBound inNodes outNodes) (glorotUniformBound inNodes outNodes) := by
  rw [glorotUniformMeasure_def, TauCeti.Probability.uniformMeasure_eq_smul,
    ProbabilityTheory.cond, Real.volume_Icc, MeasureTheory.restrict_Ioc_eq_restrict_Icc]

/-- Every `glorotNormalMeasure inNodes outNodes` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_glorotNormalMeasure (inNodes outNodes : ℕ) :
    MeasureTheory.IsProbabilityMeasure (glorotNormalMeasure inNodes outNodes) := by
  rw [glorotNormalMeasure_def]
  infer_instance

/-- Typeclass instance registering `glorotNormalMeasure inNodes outNodes` as a probability
measure on `ℝ`. -/
instance instIsProbabilityMeasureGlorotNormal (inNodes outNodes : ℕ) :
    MeasureTheory.IsProbabilityMeasure (glorotNormalMeasure inNodes outNodes) :=
  isProbabilityMeasure_glorotNormalMeasure inNodes outNodes

/-- Whenever `0 < inNodes + outNodes`, `glorotUniformMeasure inNodes outNodes` is a probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_glorotUniformMeasure {inNodes outNodes : ℕ}
    (h : 0 < inNodes + outNodes) :
    MeasureTheory.IsProbabilityMeasure (glorotUniformMeasure inNodes outNodes) := by
  have hr : 0 < glorotUniformBound inNodes outNodes := glorotUniformBound_pos h
  rw [glorotUniformMeasure_eq_tauCetiUniform]
  exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)

/-- First and second moments `w ↦ w` and `w ↦ w ^ 2` are integrable under `glorotNormalMeasure`. -/
theorem integrable_moments_glorotNormalMeasure (inNodes outNodes : ℕ) :
    MeasureTheory.Integrable (fun w : ℝ ↦ w) (glorotNormalMeasure inNodes outNodes) ∧
      MeasureTheory.Integrable (fun w : ℝ ↦ w ^ 2) (glorotNormalMeasure inNodes outNodes) := by
  rw [glorotNormalMeasure_def]
  refine ⟨?_, ?_⟩
  · exact (ProbabilityTheory.memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl
  · exact (ProbabilityTheory.memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable_sq

/-- First and second moments `w ↦ w` and `w ↦ w ^ 2` are integrable under
`glorotUniformMeasure`. -/
theorem integrable_moments_glorotUniformMeasure (inNodes outNodes : ℕ) :
    MeasureTheory.Integrable (fun w : ℝ ↦ w) (glorotUniformMeasure inNodes outNodes) ∧
      MeasureTheory.Integrable (fun w : ℝ ↦ w ^ 2) (glorotUniformMeasure inNodes outNodes) := by
  rw [glorotUniformMeasure_eq_tauCetiUniform]
  have h1 : MeasureTheory.MemLp id 1
      (TauCeti.Probability.uniformMeasure
        (-glorotUniformBound inNodes outNodes) (glorotUniformBound inNodes outNodes)) :=
    ProbabilityTheory.memLp_of_mem_interior_integrableExpSet
      (by simp [TauCeti.Probability.integrableExpSet_id_uniformMeasure]) 1
  have h2 : MeasureTheory.MemLp id 2
      (TauCeti.Probability.uniformMeasure
        (-glorotUniformBound inNodes outNodes) (glorotUniformBound inNodes outNodes)) :=
    ProbabilityTheory.memLp_of_mem_interior_integrableExpSet
      (by simp [TauCeti.Probability.integrableExpSet_id_uniformMeasure]) 2
  exact ⟨h1.integrable le_rfl, h2.integrable_sq⟩

/-- Zero-mean property of the Glorot normal initializer: `∫ w, w ∂glorotNormalMeasure = 0`. -/
@[simp, grind =]
theorem integral_id_glorotNormalMeasure (inNodes outNodes : ℕ) :
    ∫ w, w ∂glorotNormalMeasure inNodes outNodes = 0 := by
  rw [glorotNormalMeasure_def, ProbabilityTheory.integral_id_gaussianReal]

/-- Zero-mean property of the Glorot uniform initializer for `0 < inNodes + outNodes`:
`∫ w, w ∂glorotUniformMeasure = 0`. -/
theorem integral_id_glorotUniformMeasure {inNodes outNodes : ℕ}
    (h : 0 < inNodes + outNodes) :
    ∫ w, w ∂glorotUniformMeasure inNodes outNodes = 0 := by
  have hr : 0 < glorotUniformBound inNodes outNodes := glorotUniformBound_pos h
  rw [glorotUniformMeasure_eq_tauCetiUniform,
    TauCeti.Probability.integral_id_uniformMeasure (by linarith)]
  ring

/-- Second-moment / variance identity for the Glorot normal initializer:
`∫ w, w ^ 2 ∂glorotNormalMeasure inNodes outNodes = 2 / (inNodes + outNodes)`. -/
@[simp, grind =]
theorem integral_sq_glorotNormalMeasure (inNodes outNodes : ℕ) :
    ∫ w, w ^ 2 ∂glorotNormalMeasure inNodes outNodes =
      2 / ((inNodes : ℝ) + (outNodes : ℝ)) := by
  rw [glorotNormalMeasure_def, TauCeti.Probability.integral_sq_gaussianReal,
    coe_glorotNormalVar]
  ring

/-- Second-moment / variance identity for the Glorot uniform initializer when
`0 < inNodes + outNodes`: `∫ w, w ^ 2 ∂glorotUniformMeasure inNodes outNodes =
2 / (inNodes + outNodes)`, matching `glorotNormalMeasure`. -/
theorem integral_sq_glorotUniformMeasure {inNodes outNodes : ℕ}
    (h : 0 < inNodes + outNodes) :
    ∫ w, w ^ 2 ∂glorotUniformMeasure inNodes outNodes =
      2 / ((inNodes : ℝ) + (outNodes : ℝ)) := by
  set r := glorotUniformBound inNodes outNodes
  have hr : 0 < r := glorotUniformBound_pos h
  rw [glorotUniformMeasure_eq_tauCetiUniform,
    TauCeti.Probability.integral_uniformMeasure (by linarith : -r ≤ r) (fun w : ℝ ↦ w ^ 2)]
  simp only [integral_pow, smul_eq_mul]
  have hcalc :
      (r - -r)⁻¹ * ((r ^ (2 + 1) - (-r) ^ (2 + 1)) / (((2 : ℕ) : ℝ) + 1)) = r ^ 2 / 3 := by
    push_cast
    field_simp [show r - -r ≠ 0 by linarith]
    ring
  rw [hcalc, sq_glorotUniformBound]
  ring

/-- Exact Glorot initializer parameters and second moments for both layers `(1, 16)` and `(16, 1)`
of the Section 3 `[1, 16, 1]` solver architecture (`variance = 2 / 17`, `std = √(2 / 17)`,
`uniformBound = √(6 / 17)`). -/
theorem glorot_solver_layer_parameters :
    (glorotNormalVar 1 16 : ℝ) = 2 / 17 ∧
      (glorotNormalVar 16 1 : ℝ) = 2 / 17 ∧
      glorotNormalStd 1 16 = √(2 / 17) ∧
      glorotNormalStd 16 1 = √(2 / 17) ∧
      glorotUniformBound 1 16 = √(6 / 17) ∧
      glorotUniformBound 16 1 = √(6 / 17) ∧
      ∫ w, w ^ 2 ∂glorotNormalMeasure 1 16 = 2 / 17 ∧
      ∫ w, w ^ 2 ∂glorotNormalMeasure 16 1 = 2 / 17 ∧
      ∫ w, w ^ 2 ∂glorotUniformMeasure 1 16 = 2 / 17 ∧
      ∫ w, w ^ 2 ∂glorotUniformMeasure 16 1 = 2 / 17 := by
  have h1 : 0 < 1 + 16 := by omega
  have h2 : 0 < 16 + 1 := by omega
  rw [integral_sq_glorotUniformMeasure h1, integral_sq_glorotUniformMeasure h2,
    integral_sq_glorotNormalMeasure, integral_sq_glorotNormalMeasure,
    coe_glorotNormalVar, coe_glorotNormalVar,
    glorotNormalStd_def, glorotNormalStd_def,
    glorotUniformBound_def, glorotUniformBound_def]
  norm_num

end GlorotInitializers

/-! ### 4. Squashing Activations, Sigmoid Eqs. (2)–(3), Tanh, and Softmax Eqs. (4)–(5) -/

section Activations

/-- `IsSquashingOn a b σ` states that `σ : ℝ → ℝ` is monotone (non-decreasing) and maps all of
`ℝ` into the bounded closed interval `[a, b]`. -/
def IsSquashingOn (a b : ℝ) (σ : ℝ → ℝ) : Prop :=
  Monotone σ ∧ ∀ x : ℝ, σ x ∈ Set.Icc a b

lemma isSquashingOn_def (a b : ℝ) (σ : ℝ → ℝ) :
    IsSquashingOn a b σ = (Monotone σ ∧ ∀ x : ℝ, σ x ∈ Set.Icc a b) := rfl

@[simp, grind =]
lemma isSquashingOn_iff {a b : ℝ} {σ : ℝ → ℝ} :
    IsSquashingOn a b σ ↔ Monotone σ ∧ ∀ x : ℝ, σ x ∈ Set.Icc a b := Iff.rfl

/-- The linear output activation `id : ℝ → ℝ` has unbounded range and therefore is not a squashing
function on `[a, b]` for any `a, b : ℝ`. -/
theorem not_isSquashingOn_id (a b : ℝ) : ¬ IsSquashingOn a b id := by
  intro h
  have hle : b + 1 ≤ b := (h.2 (b + 1)).2
  linarith

/-- Sigmoid defining formula `σ_s(x) = 1 / (1 + exp(-x))`. -/
theorem sigmoid_eq_one_div (x : ℝ) :
    Real.sigmoid x = 1 / (1 + Real.exp (-x)) := by
  rw [Real.sigmoid_def, one_div]

/-- `Real.sigmoid` is a squashing activation mapping `ℝ` into `[0, 1]`. -/
theorem isSquashingOn_sigmoid : IsSquashingOn 0 1 Real.sigmoid :=
  ⟨Real.sigmoid_monotone, fun x ↦ ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩⟩

/-- Strict monotonicity and exact open-interval range `Set.Ioo 0 1 ⊆ Set.Icc 0 1` of
`Real.sigmoid`. -/
theorem strictMono_sigmoid_and_range :
    StrictMono Real.sigmoid ∧
      Set.range Real.sigmoid = Set.Ioo 0 1 ∧
      Set.range Real.sigmoid ⊆ Set.Icc 0 1 := by
  refine ⟨Real.sigmoid_strictMono, Real.range_sigmoid, ?_⟩
  rw [Real.range_sigmoid]
  exact Set.Ioo_subset_Icc_self

/-- Smoothness (`ContDiff ℝ ⊤`) of `Real.sigmoid`. -/
theorem contDiff_top_sigmoid : ContDiff ℝ ⊤ Real.sigmoid :=
  contDiff_sigmoid.of_le le_top

/-- Derivative formula `HasDerivAt Real.sigmoid (Real.sigmoid x * (1 - Real.sigmoid x)) x`. -/
theorem hasDerivAt_sigmoid_eq (x : ℝ) :
    HasDerivAt Real.sigmoid (Real.sigmoid x * (1 - Real.sigmoid x)) x :=
  Real.hasDerivAt_sigmoid x

/-- Pointwise `deriv` formula `σ_s'(x) = σ_s(x) (1 - σ_s(x))` for `Real.sigmoid`. -/
@[simp, grind =]
theorem deriv_sigmoid_apply (x : ℝ) :
    deriv Real.sigmoid x = Real.sigmoid x * (1 - Real.sigmoid x) :=
  (Real.hasDerivAt_sigmoid x).deriv

/-- `Real.tanh` is a squashing activation mapping `ℝ` into `[-1, 1]`. -/
theorem isSquashingOn_tanh : IsSquashingOn (-1) 1 Real.tanh :=
  ⟨Real.tanh_strictMono.monotone,
    fun x ↦ ⟨(Real.neg_one_lt_tanh x).le, (Real.tanh_lt_one x).le⟩⟩

/-- Strict monotonicity of `Real.tanh` and strict range confinement `Real.tanh x ∈ (-1, 1)`. -/
theorem strictMono_tanh_and_mem_Ioo :
    StrictMono Real.tanh ∧ ∀ x : ℝ, Real.tanh x ∈ Set.Ioo (-1) 1 :=
  ⟨Real.tanh_strictMono, fun x ↦ ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩⟩

/-- Smoothness (`ContDiff ℝ ⊤`) of `Real.tanh`. -/
theorem contDiff_top_tanh : ContDiff ℝ ⊤ Real.tanh :=
  Real.contDiff_tanh

/-- Derivative formula `HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x`. -/
theorem hasDerivAt_tanh_eq_one_sub_sq (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  rw [Real.one_sub_tanh_sq]
  exact Real.hasDerivAt_tanh x

/-- Pointwise derivative identity `deriv Real.tanh x = 1 - Real.tanh x ^ 2`. -/
theorem deriv_tanh_eq_one_sub_sq (x : ℝ) :
    deriv Real.tanh x = 1 - Real.tanh x ^ 2 :=
  (hasDerivAt_tanh_eq_one_sub_sq x).deriv

/-- Finite-dimensional Softmax vector map `ℝ^N → ℝ^N` defined via `Finset.univ.softmax`. -/
noncomputable def softmaxVec {N : ℕ} (x : Fin N → ℝ) : Fin N → ℝ :=
  Finset.univ.softmax x

lemma softmaxVec_def {N : ℕ} (x : Fin N → ℝ) :
    softmaxVec x = Finset.univ.softmax x := rfl

/-- Coordinatewise Softmax formula `σ_t(x)_i = exp(x_i) / ∑_j exp(x_j)`. -/
@[grind =]
theorem softmaxVec_eq_exp_div {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    softmaxVec x i = Real.exp (x i) / ∑ j : Fin N, Real.exp (x j) :=
  Finset.univ.softmax_apply x i

/-- When `N ≠ 0`, every coordinate `softmaxVec x i` is strictly positive. -/
theorem softmaxVec_pos {N : ℕ} [NeZero N] (x : Fin N → ℝ) (i : Fin N) :
    0 < softmaxVec x i :=
  Finset.univ.softmax_pos Finset.univ_nonempty x i

/-- Every coordinate `softmaxVec x i` lies in `[0, 1]`. -/
theorem softmaxVec_mem_Icc {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    softmaxVec x i ∈ Set.Icc 0 1 :=
  ⟨Finset.univ.softmax_nonneg x i, Finset.univ.softmax_le_one x (Finset.mem_univ i)⟩

/-- When `N ≠ 0`, the coordinates of `softmaxVec x` sum to `1`. -/
@[simp]
theorem sum_softmaxVec {N : ℕ} [NeZero N] (x : Fin N → ℝ) :
    ∑ i : Fin N, softmaxVec x i = 1 :=
  Finset.univ.sum_softmax Finset.univ_nonempty x

/-- When `N ≠ 0`, `softmaxVec x` is a probability simplex weight on `Finset.univ`. -/
theorem isSimplexWeightOn_softmaxVec {N : ℕ} [NeZero N] (x : Fin N → ℝ) :
    Finset.univ.IsSimplexWeightOn (softmaxVec x) :=
  Finset.univ.isSimplexWeightOn_softmax Finset.univ_nonempty x

/-- Additive constant shift invariance of `softmaxVec`. -/
@[simp]
theorem softmaxVec_add_const {N : ℕ} (x : Fin N → ℝ) (c : ℝ) :
    softmaxVec (fun i ↦ x i + c) = softmaxVec x :=
  Finset.univ.softmax_add_const x c

/-- `(i, j)` Jacobian entry of `softmaxVec` at `x`: `s_i (1 - s_i)` on the diagonal `i = j` and
`-s_i s_j` off the diagonal `i ≠ j`. -/
noncomputable def softmaxJacobianEntry {N : ℕ} (x : Fin N → ℝ) (i j : Fin N) : ℝ :=
  if i = j then softmaxVec x i * (1 - softmaxVec x i) else -softmaxVec x i * softmaxVec x j

lemma softmaxJacobianEntry_def {N : ℕ} (x : Fin N → ℝ) (i j : Fin N) :
    softmaxJacobianEntry x i j =
      if i = j then softmaxVec x i * (1 - softmaxVec x i)
      else -softmaxVec x i * softmaxVec x j := rfl

@[simp, grind =]
lemma softmaxJacobianEntry_diag {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    softmaxJacobianEntry x i i = softmaxVec x i * (1 - softmaxVec x i) := by
  simp [softmaxJacobianEntry_def]

@[grind =]
lemma softmaxJacobianEntry_offDiag {N : ℕ} (x : Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) :
    softmaxJacobianEntry x i j = -softmaxVec x i * softmaxVec x j := by
  simp [softmaxJacobianEntry_def, hij]

/-- Symmetry of the Softmax Jacobian matrix: `softmaxJacobianEntry x i j =
softmaxJacobianEntry x j i`. -/
theorem softmaxJacobianEntry_symm {N : ℕ} (x : Fin N → ℝ) (i j : Fin N) :
    softmaxJacobianEntry x i j = softmaxJacobianEntry x j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [softmaxJacobianEntry_offDiag x hij, softmaxJacobianEntry_offDiag x (Ne.symm hij)]
    ring

private lemma softmaxJacobianEntry_eq_kronecker {N : ℕ} (x : Fin N → ℝ) (i j : Fin N) :
    softmaxJacobianEntry x i j =
      softmaxVec x i * ((if i = j then 1 else 0) - softmaxVec x j) := by
  by_cases hij : i = j
  · subst hij
    simp [softmaxJacobianEntry_diag]
  · rw [softmaxJacobianEntry_offDiag x hij, ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
    ring

private lemma hasDerivAt_exp_update {N : ℕ} (x : Fin N → ℝ) (k j : Fin N) :
    HasDerivAt (fun t ↦ Real.exp (Function.update x j t k))
      ((if k = j then 1 else 0) * Real.exp (x k)) (x j) := by
  by_cases hkj : k = j
  · subst hkj
    simpa only [Function.update_self, ↓reduceIte, one_mul] using Real.hasDerivAt_exp (x k)
  · simp only [Function.update_of_ne hkj, ite_eq_right_iff.mpr fun h ↦ (hkj h).elim, zero_mul]
    exact hasDerivAt_const _ _

/-- Coordinate partial derivative of Softmax: `t ↦ softmaxVec (Function.update x j t) i` has
derivative `softmaxJacobianEntry x i j` at `t = x j`. -/
theorem hasDerivAt_softmaxVec_update {N : ℕ} (x : Fin N → ℝ) (i j : Fin N) :
    HasDerivAt (fun t ↦ softmaxVec (Function.update x j t) i)
      (softmaxJacobianEntry x i j) (x j) := by
  have heq : (fun t ↦ softmaxVec (Function.update x j t) i) =
      fun t ↦ Real.exp (Function.update x j t i) /
        ∑ k : Fin N, Real.exp (Function.update x j t k) :=
    funext fun t ↦ softmaxVec_eq_exp_div (Function.update x j t) i
  rw [heq, softmaxJacobianEntry_eq_kronecker]
  have hnum := hasDerivAt_exp_update x i j
  have hden : HasDerivAt (fun t ↦ ∑ k : Fin N, Real.exp (Function.update x j t k))
      (∑ k : Fin N, (if k = j then 1 else 0) * Real.exp (x k)) (x j) :=
    HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_exp_update x k j
  have hden_val : (∑ k : Fin N, Real.exp (Function.update x j (x j) k)) =
      ∑ k : Fin N, Real.exp (x k) := by
    simp only [Function.update_eq_self]
  have hden_ne : (∑ k : Fin N, Real.exp (Function.update x j (x j) k)) ≠ 0 := by
    rw [hden_val]
    exact (Finset.univ.sum_exp_pos ⟨i, Finset.mem_univ i⟩ x).ne'
  have hdiv := hnum.div hden hden_ne
  have hsum_j : (∑ k : Fin N, (if k = j then 1 else 0) * Real.exp (x k)) = Real.exp (x j) := by
    simp [ite_mul]
  rw [hden_val, hsum_j] at hdiv
  simp only [Function.update_eq_self] at hdiv
  convert hdiv using 1
  rw [softmaxVec_eq_exp_div x i, softmaxVec_eq_exp_div x j]
  set S := ∑ k : Fin N, Real.exp (x k)
  have hS : S ≠ 0 := (Finset.univ.sum_exp_pos ⟨i, Finset.mem_univ i⟩ x).ne'
  field_simp [hS]

/-- Diagonal Softmax partial derivative (`i = j`):
`∂(softmaxVec x i)/∂(x i) = softmaxVec x i * (1 - softmaxVec x i)`. -/
theorem hasDerivAt_softmaxVec_update_self {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    HasDerivAt (fun t ↦ softmaxVec (Function.update x i t) i)
      (softmaxVec x i * (1 - softmaxVec x i)) (x i) := by
  simpa only [softmaxJacobianEntry_diag] using hasDerivAt_softmaxVec_update x i i

/-- Off-diagonal Softmax partial derivative (`i ≠ j`):
`∂(softmaxVec x i)/∂(x j) = -softmaxVec x i * softmaxVec x j`. -/
theorem hasDerivAt_softmaxVec_update_of_ne {N : ℕ} (x : Fin N → ℝ) {i j : Fin N}
    (hij : i ≠ j) :
    HasDerivAt (fun t ↦ softmaxVec (Function.update x j t) i)
      (-softmaxVec x i * softmaxVec x j) (x j) := by
  simpa only [softmaxJacobianEntry_offDiag x hij] using hasDerivAt_softmaxVec_update x i j

/-- Each row of the Softmax Jacobian sums to `0` (`∑ j, softmaxJacobianEntry x i j = 0`),
reflecting constant-shift invariance of `softmaxVec`. -/
@[simp]
theorem sum_softmaxJacobianEntry_right {N : ℕ} [NeZero N] (x : Fin N → ℝ) (i : Fin N) :
    ∑ j : Fin N, softmaxJacobianEntry x i j = 0 := by
  simp_rw [softmaxJacobianEntry_eq_kronecker, mul_sub, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_softmaxVec, mul_one]
  rw [Finset.sum_ite_eq]
  simp

/-- Each column of the Softmax Jacobian sums to `0` (`∑ i, softmaxJacobianEntry x i j = 0`),
reflecting preservation of the unit-sum constraint `∑ i, softmaxVec x i = 1`. -/
@[simp]
theorem sum_softmaxJacobianEntry_left {N : ℕ} [NeZero N] (x : Fin N → ℝ) (j : Fin N) :
    ∑ i : Fin N, softmaxJacobianEntry x i j = 0 := by
  simp_rw [softmaxJacobianEntry_symm x _ j]
  exact sum_softmaxJacobianEntry_right x j

end Activations

end Papers.arxiv_2509_11541

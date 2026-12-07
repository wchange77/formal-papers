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

public import PaperLib.NumericalAnalysis.NeuralNetwork.ThresholdPruning
public import Papers.arxiv_2207_14620.ArchitectureAndBackprop

/-!
# Modified ReLU Pruning and Neural Network Complexity Reduction (`arXiv:2207.14620`, §§1, 8)

This module formalizes Section 8 (and the `(100 - ε)%` accuracy-preservation objective of Section 1)
of Mee Seong Im and Venkat R. Dasari, *Computational complexity reduction of deep neural networks*
(`arXiv:2207.14620`, compiled from `model-reduction.tex:290, 715-786`):

* **Standard ReLU and modified ReLU** (`model-reduction.tex:720-740`, Eq. (7),
  ): piecewise specifications of standard ReLU (`max 0 x`, bridged to
  `TauCeti.Neuromanifold.reluActivation`) and modified ReLU `f_ε(x) = 0` for `x ≤ ε`, `x` for
  `x > ε` (`ε > 0`), idempotence, monotonicity, sharp uniform approximation error `ε`, local
  derivatives and jump discontinuity at `ε`, sparsity increase over standard ReLU, active-support
  summation, and bounded perturbation from pruning sums of negligible activations.
* **Threshold-reduced nonlinear deep neural networks** (`model-reduction.tex:741-786`, Eq. (8),
  ): neuronwise threshold-reduced layer and
  multilayer forward pass `a_j^{(ℓ)} = 0` if `x_j^{(ℓ)} ≤ ε_j^{(ℓ)}`, else `σ(x_j^{(ℓ)})` for
  nonnegative thresholds `ε_j^{(ℓ)} ≥ 0`, logistic-sigmoid specialization mapping into `[0, 1)` and
  strictly increasing sparsity above the zero-sparsity unreduced logistic layer, threshold
  monotonicity of sparsity, exact active scalar-multiplication reduction below the dense weight
  count `networkWeightCount`, vanishing backward weight gradients on strictly pruned neurons,
  uniform output and squared-cost accuracy preservation across arbitrary depth, and an
  unconditional non-degenerate multilayer witness on a 3-layer network with widths `[4, 3, 2]`.
-/

public section

namespace Papers.arxiv_2207_14620

open Matrix PaperLib PaperLib.NeuralNetwork PaperLib.NeuralNetwork.ThresholdPruning
open PaperLib.NeuralNetwork.FeedforwardNet (squaredErrorCost squaredErrorCost_eq_sum)
open scoped BigOperators

/-! ### Section 8.1: Standard ReLU and modified ReLU (Eq. (7)) -/

/-- Standard rectified linear unit `f(x) = 0` if `x ≤ 0`, `x` if `x > 0`
(`model-reduction.tex:722-728`), recalled from `PaperLib.NeuralNetwork.ThresholdPruning.relu`. -/
abbrev reluFn : ℝ → ℝ :=
  PaperLib.NeuralNetwork.ThresholdPruning.relu

/-- Piecewise characterization of standard ReLU and compatibility with
`TauCeti.Neuromanifold.reluActivation` (`model-reduction.tex:722-728`). -/
theorem reluFn_piecewise_and_tauCeti_bridge :
    (∀ x : ℝ, x ≤ 0 → reluFn x = 0) ∧
    (∀ x : ℝ, 0 < x → reluFn x = x) ∧
    (∀ {n : ℕ} (v : Fin n → ℝ) (i : Fin n),
      TauCeti.Neuromanifold.reluActivation () v i = reluFn (v i)) :=
  ⟨fun _ hx ↦ relu_of_le hx, fun _ hx ↦ relu_of_gt hx, fun v i ↦ by
    rw [← activation_relu_eq_reluActivation, TauCeti.Neuromanifold.activation_apply]⟩

/-- Modified ReLU activation `f_ε(x) = 0` if `x ≤ ε`, `x` if `x > ε`
(`model-reduction.tex:730-738`, Eq. (7), ). -/
noncomputable abbrev modifiedReLU : ℝ → ℝ → ℝ :=
  PaperLib.NeuralNetwork.ThresholdPruning.thresholdReLU

/-- Complete analytic characterization of modified ReLU Eq. (7) (,
`model-reduction.tex:730-738`) for `ε > 0`: exact piecewise definition, recovery of `reluFn` as
`ε = 0`, monotonicity, idempotence, sharp uniform deviation bound `0 ≤ reluFn x - f_ε(x) ≤ ε`
attained at `x = ε`, local derivatives off `ε`, and jump discontinuity at `ε`. -/
theorem modifiedReLU_characterization {ε : ℝ} (hε : 0 < ε) :
    (∀ x : ℝ, x ≤ ε → modifiedReLU ε x = 0) ∧
    (∀ x : ℝ, ε < x → modifiedReLU ε x = x) ∧
    (∀ x : ℝ, modifiedReLU 0 x = reluFn x) ∧
    Monotone (modifiedReLU ε) ∧
    (∀ x : ℝ, modifiedReLU ε (modifiedReLU ε x) = modifiedReLU ε x) ∧
    (∀ x : ℝ, 0 ≤ reluFn x - modifiedReLU ε x ∧ reluFn x - modifiedReLU ε x ≤ ε) ∧
    reluFn ε - modifiedReLU ε ε = ε ∧
    (∀ x : ℝ, x < ε → HasDerivAt (modifiedReLU ε) 0 x) ∧
    (∀ x : ℝ, ε < x → HasDerivAt (modifiedReLU ε) 1 x) ∧
    ¬ ContinuousAt (modifiedReLU ε) ε :=
  ⟨fun _ hx ↦ thresholdReLU_of_le hx,
    fun _ hx ↦ thresholdReLU_of_gt hx,
    thresholdReLU_zero,
    monotone_thresholdReLU hε.le,
    thresholdReLU_idem hε.le,
    relu_sub_thresholdReLU_bounds hε.le,
    relu_sub_thresholdReLU_self hε.le,
    fun _ hx ↦ hasDerivAt_thresholdReLU_of_lt hx,
    fun _ hx ↦ hasDerivAt_thresholdReLU_of_gt hx,
    not_continuousAt_thresholdReLU hε⟩

/-- Modified ReLU increases activation sparsity (`model-reduction.tex:739`): for `0 < ε₁ ≤ ε₂`,
applying `modifiedReLU` monotonically increases `zeroCount` and `sparsityRatio` over standard ReLU
and across thresholds, strictly increasing sparsity over ReLU whenever some pre-activation lies in
`(0, ε₁]`, while keeping downstream weighted-sum perturbation bounded by `ε₁ * ∑_i |w_i|`. -/
theorem modifiedReLU_sparsity_and_negligible_sum {n : ℕ} {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁)
    (h₁₂ : ε₁ ≤ ε₂) (z w : Fin n → ℝ) :
    let aRelu : Fin n → ℝ := fun i ↦ reluFn (z i)
    let aMod₁ : Fin n → ℝ := fun i ↦ modifiedReLU ε₁ (z i)
    let aMod₂ : Fin n → ℝ := fun i ↦ modifiedReLU ε₂ (z i)
    zeroCount aRelu ≤ zeroCount aMod₁ ∧
      zeroCount aMod₁ ≤ zeroCount aMod₂ ∧
      sparsityRatio aRelu ≤ sparsityRatio aMod₁ ∧
      sparsityRatio aMod₁ ≤ sparsityRatio aMod₂ ∧
      ((∃ i : Fin n, 0 < z i ∧ z i ≤ ε₁) → sparsityRatio aRelu < sparsityRatio aMod₁) ∧
      w ⬝ᵥ aMod₁ = ∑ i ∈ activeSupport aMod₁, w i * aMod₁ i ∧
      |w ⬝ᵥ aRelu - w ⬝ᵥ aMod₁| ≤ ε₁ * ∑ i : Fin n, |w i| := by
  intro aRelu aMod₁ aMod₂
  have h01 : zeroCount aRelu ≤ zeroCount aMod₁ := by
    refine zeroCount_mono_of_imp fun i hi ↦ ?_
    have hz0 : z i ≤ 0 := by
      by_contra hnot
      have hgt : 0 < z i := lt_of_not_ge hnot
      exact hgt.ne' (by simpa only [aRelu, reluFn, relu_of_gt hgt] using hi)
    exact thresholdReLU_of_le (hz0.trans hε₁.le)
  have h12 : zeroCount aMod₁ ≤ zeroCount aMod₂ := by
    refine zeroCount_mono_of_imp fun i hi ↦ ?_
    exact (thresholdReLU_eq_zero_iff (hε₁.le.trans h₁₂)).mpr
      (((thresholdReLU_eq_zero_iff hε₁.le).mp hi).trans h₁₂)
  refine ⟨h01, h12, sparsityRatio_le_of_zeroCount_le h01, sparsityRatio_le_of_zeroCount_le h12,
    fun hex ↦ sparsityRatio_lt_of_zeroCount_lt ?_, dotProduct_eq_sum_activeSupport w aMod₁, ?_⟩
  · refine zeroCount_lt_of_imp_of_exists (fun i hi ↦ ?_) ?_
    · have hz0 : z i ≤ 0 := by
        by_contra hnot
        have hgt : 0 < z i := lt_of_not_ge hnot
        exact hgt.ne' (by simpa only [aRelu, reluFn, relu_of_gt hgt] using hi)
      exact thresholdReLU_of_le (hz0.trans hε₁.le)
    · rcases hex with ⟨i, hpos, hle⟩
      exact ⟨i, by simp only [aRelu, reluFn, relu_of_gt hpos]; exact hpos.ne',
        thresholdReLU_of_le hle⟩
  · calc
      |w ⬝ᵥ aRelu - w ⬝ᵥ aMod₁|
        ≤ ∑ i : Fin n, |w i| * ε₁ :=
          abs_dotProduct_relu_sub_thresholdReLU_le w z (fun _ ↦ ε₁) fun _ ↦ hε₁.le
      _ = ε₁ * ∑ i : Fin n, |w i| := by rw [← Finset.sum_mul, mul_comm]

/-! ### Section 8.2: Threshold-reduced nonlinear neural networks (Eq. (8)) -/

/-- Threshold-reduced nonlinear layer from Eq. (8)
(`model-reduction.tex:742-785`, ):
given `x_j^{(1)} = ∑_{u=1}^{n_0} w_{j,u}^{(0)} a_u^{(0)} + b_j^{(0)}` and `ε_j^{(1)} ≥ 0`,
outputs `0` when `x_j^{(1)} ≤ ε_j^{(1)}` and `σ(x_j^{(1)})` when `x_j^{(1)} > ε_j^{(1)}`. -/
noncomputable abbrev reducedNonlinearLayer {n₁ n₀ : ℕ} (σ : ℝ → ℝ)
    (W : Matrix (Fin n₁) (Fin n₀) ℝ) (b ε : Fin n₁ → ℝ) (a : Fin n₀ → ℝ) : Fin n₁ → ℝ :=
  thresholdLayer σ W b ε a

/-- Threshold-reduced logistic layer applying Eq. (8) to the logistic curve `σ = Real.sigmoid`
from Eq. (2) (`model-reduction.tex:741-785`). -/
noncomputable def reducedLogisticLayer {n₁ n₀ : ℕ} (W : Matrix (Fin n₁) (Fin n₀) ℝ)
    (b ε : Fin n₁ → ℝ) (a : Fin n₀ → ℝ) : Fin n₁ → ℝ :=
  reducedNonlinearLayer logisticCurve W b ε a

/-- Exact piecewise specification, `[0, 1)` range, and strict sparsity gain of the threshold-reduced
logistic layer Eq. (8) (,
`model-reduction.tex:742-785`): unlike the unreduced logistic layer Eq. (2) (whose sparsity is
identically `0`), `reducedLogisticLayer` produces values in `[0, 1)`, vanishes precisely where
`x_j^{(1)} ≤ ε_j^{(1)}`, has strictly positive sparsity whenever any pre-activation is at most its
threshold, and increases sparsity monotonically in `ε`. -/
theorem reducedLogisticLayer_properties {n₁ n₀ : ℕ} (W : Matrix (Fin n₁) (Fin n₀) ℝ)
    (b ε : Fin n₁ → ℝ) (hε : ∀ j, 0 ≤ ε j) (a : Fin n₀ → ℝ) :
    let x : Fin n₁ → ℝ := fun j ↦ ∑ u : Fin n₀, W j u * a u + b j
    let aOrig := logisticLayer W b a
    let aRed := reducedLogisticLayer W b ε a
    (∀ j : Fin n₁, x j ≤ ε j → aRed j = 0) ∧
    (∀ j : Fin n₁, ε j < x j → aRed j = logisticCurve (x j)) ∧
    (∀ j : Fin n₁, aRed j ∈ Set.Ico (0 : ℝ) 1) ∧
    (∀ j : Fin n₁, aRed j = 0 ↔ x j ≤ ε j) ∧
    (∀ j : Fin n₁, |aOrig j - aRed j| ≤ logisticCurve (ε j)) ∧
    sparsityRatio aOrig = 0 ∧
    sparsityRatio (fun j ↦ reluFn (x j)) ≤ sparsityRatio aRed ∧
    ((∃ j : Fin n₁, x j ≤ ε j) → 0 < sparsityRatio aRed) ∧
    (∀ ε' : Fin n₁ → ℝ, (∀ j, ε j ≤ ε' j) →
      sparsityRatio aRed ≤ sparsityRatio (reducedLogisticLayer W b ε' a)) := by
  intro x aOrig aRed
  have hdense : ∀ j : Fin n₁, TauCeti.Neuromanifold.dense (W, b) a j = x j :=
    fun j ↦ TauCeti.Neuromanifold.dense_apply_apply W b a j
  have haRed : ∀ j : Fin n₁, aRed j = hardThresholdActivation Real.sigmoid (ε j) (x j) := by
    intro j
    change thresholdLayer logisticCurve W b ε a j = _
    rw [thresholdLayer_coord, hdense j]
  have haOrig : ∀ j : Fin n₁, aOrig j = Real.sigmoid (x j) :=
    logisticLayer_coord_eq W b a
  refine ⟨fun j hj ↦ (haRed j).trans (hardThresholdActivation_of_le Real.sigmoid hj),
    fun j hj ↦ (haRed j).trans (hardThresholdActivation_of_gt Real.sigmoid hj),
    fun j ↦ (haRed j).symm ▸ hardThresholdActivation_sigmoid_mem_Ico (ε j) (x j),
    fun j ↦ (haRed j) ▸ hardThresholdActivation_sigmoid_eq_zero_iff (ε j) (x j),
    fun j ↦ ?_, ?_, sparsityRatio_le_of_zeroCount_le (zeroCount_mono_of_imp fun j hj ↦ ?_),
    fun hex ↦ ?_,
    fun ε' hε' ↦ sparsityRatio_thresholdLayer_mono logisticCurve W b hε' a⟩
  · rw [haOrig j, haRed j]
    exact abs_sub_hardThresholdActivation_le Real.sigmoid_monotone
      (fun z _ ↦ (Real.sigmoid_pos z).le) (x j)
  · rw [funext haOrig, sparsityRatio_sigmoid]
  · have hx0 : x j ≤ 0 := by
      by_contra hnot
      have hgt : 0 < x j := lt_of_not_ge hnot
      exact hgt.ne' (by simpa only [reluFn, relu_of_gt hgt] using hj)
    exact (haRed j).trans (hardThresholdActivation_of_le Real.sigmoid (hx0.trans (hε j)))
  · have hpos : 0 < zeroCount aRed := by
      refine zeroCount_thresholdLayer_sigmoid_pos W b ε a ?_
      rcases hex with ⟨j, hj⟩
      exact ⟨j, (hdense j).trans_le hj⟩
    have hzc0 : zeroCount aOrig = 0 := by rw [funext haOrig, zeroCount_sigmoid]
    have hsp0 : sparsityRatio aOrig = 0 := by rw [funext haOrig, sparsityRatio_sigmoid]
    have h0 : sparsityRatio aOrig < sparsityRatio aRed :=
      sparsityRatio_lt_of_zeroCount_lt (hzc0.symm ▸ hpos)
    rwa [hsp0] at h0

/-- Multilayer inference and training complexity reduction under threshold pruning Eq. (8)
(`model-reduction.tex:739-786`): for any `k`-layer feedforward network `A` with nonnegative
thresholds `ε_j^{(ℓ+1)} ≥ 0`, every layer's matrix-vector product skips all pruned activations and
zero weights, the total active multiplication count satisfies
`activeMulCount + ∑_ℓ zeroCount(a_red^{(ℓ)}) * n_{ℓ+1} ≤ networkWeightCount A.width` (with strict
reduction whenever any neuron with positive downstream width or any weight is pruned), and every
weight entering a strictly pruned neuron `x_j^{(ℓ+1)} < ε_j^{(ℓ+1)}` has zero cost gradient. -/
theorem multilayer_complexity_reduction {k : ℕ} (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (ε : A.Thresholds) (hε : ∀ ℓ j, 0 ≤ ε ℓ j) (a₀ : Fin (A.width 0) → ℝ)
    (y : Fin (A.width (Fin.last k)) → ℝ) :
    (∀ (ℓ : Fin k) (j : Fin (A.width ℓ.succ)),
      A.preActivationThreshold θ ε a₀ ℓ j ≤ 0 → A.evalThresholdLayer θ ε a₀ ℓ.succ j = 0) ∧
    (∀ (ℓ : Fin k) (j : Fin (A.width ℓ.succ)),
      A.preActivationThreshold θ ε a₀ ℓ j =
        (∑ u ∈ activeSupport (A.evalThresholdLayer θ ε a₀ ℓ.castSucc) with (θ ℓ).1 j u ≠ 0,
          (θ ℓ).1 j u * A.evalThresholdLayer θ ε a₀ ℓ.castSucc u) + (θ ℓ).2 j) ∧
    A.activeMulCount θ ε a₀ +
        ∑ ℓ : Fin k, zeroCount (A.evalThresholdLayer θ ε a₀ ℓ.castSucc) * A.width ℓ.succ ≤
      networkWeightCount A.width ∧
    ((∃ (ℓ : Fin k) (u : Fin (A.width ℓ.castSucc)),
        A.evalThresholdLayer θ ε a₀ ℓ.castSucc u = 0 ∧ 0 < A.width ℓ.succ) →
      A.activeMulCount θ ε a₀ < networkWeightCount A.width) ∧
    ((∃ (ℓ : Fin k) (j : Fin (A.width ℓ.succ)) (u : Fin (A.width ℓ.castSucc)),
        (θ ℓ).1 j u = 0) →
      A.activeMulCount θ ε a₀ < networkWeightCount A.width) ∧
    (∀ (ℓ : Fin k) (j : Fin (A.width ℓ.succ)) (u : Fin (A.width ℓ.castSucc)),
      A.preActivationThreshold θ ε a₀ ℓ j < ε ℓ j →
      deriv (fun t ↦ squaredErrorCost (A.evalThreshold (A.updateWeight θ ℓ j u t) ε a₀) y)
        ((θ ℓ).1 j u) = 0) := by
  refine ⟨fun ℓ j hle ↦ (A.evalThresholdLayer_succ_coord θ ε a₀ ℓ j).trans
      (hardThresholdActivation_of_le (A.activation ℓ) (hle.trans (hε ℓ j))),
    fun ℓ j ↦ ?_,
    weightCount_eq_networkWeightCount A ▸ A.activeMulCount_add_pruned_le_weightCount θ ε a₀,
    fun ⟨ℓ, u, hu, hw⟩ ↦ weightCount_eq_networkWeightCount A ▸
      A.activeMulCount_lt_weightCount_of_pruned_activation θ ε a₀ hu hw,
    fun ⟨ℓ, j, u, hw⟩ ↦ weightCount_eq_networkWeightCount A ▸
      A.activeMulCount_lt_weightCount_of_zero_weight θ ε a₀ hw,
    fun ℓ j u hlt ↦
      (A.hasDerivAt_evalThreshold_weight_zero_of_lt θ ε a₀
        (fun a ↦ squaredErrorCost a y) u hlt).deriv⟩
  simp only [FeedforwardNet.preActivationThreshold_eq_dense, TauCeti.Neuromanifold.dense_apply,
    Pi.add_apply, mulVec_eq_sum_active]

/-- Multilayer accuracy and squared-cost preservation for modified-ReLU networks
(`model-reduction.tex:290, 730-740`): for any depth-`k` ReLU network with widths `n`, parameters
`θ`, target `y`, input `a₀`, and tolerance `δ > 0` (e.g. `δ = 0.02`), there exists a positive
threshold ceiling `ε₀ > 0` such that every nonnegative threshold profile `0 ≤ ε ℓ j ≤ ε₀` preserves
every output activation uniformly (across all inputs) within `δ` and keeps the squared-error cost
shift `|C_red - C_orig| ≤ δ`. -/
theorem modifiedReLU_multilayer_accuracy_preservation {k : ℕ} (n : Fin (k + 1) → ℕ)
    (θ : (FeedforwardNet.uniform n reluFn).Parameters) (a₀ : Fin (n 0) → ℝ)
    (y : Fin (n (Fin.last k)) → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let A := FeedforwardNet.uniform n reluFn
    ∃ ε₀ > 0, ∀ ε : A.Thresholds,
      (∀ ℓ j, 0 ≤ ε ℓ j ∧ ε ℓ j ≤ ε₀) →
      (∀ (x₀ : Fin (n 0) → ℝ) (j : Fin (n (Fin.last k))),
        |A.evalThreshold θ ε x₀ j - A.eval θ x₀ j| ≤ δ) ∧
      |squaredErrorCost (A.evalThreshold θ ε a₀) y - A.outputCost θ a₀ y| ≤ δ := by
  intro A
  set M : ℝ := ∑ j : Fin (n (Fin.last k)), (2 * |A.eval θ a₀ j - y j| + 1)
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ by positivity
  set η : ℝ := min δ (min 1 (δ / (M + 1)))
  have hη : 0 < η := lt_min hδ (lt_min zero_lt_one (div_pos hδ (by linarith)))
  rcases FeedforwardNet.exists_pos_threshold_uniform_relu_approx n θ hη with ⟨ε₀, hε₀, happrox⟩
  refine ⟨ε₀, hε₀, fun ε hε ↦ ⟨fun x₀ j ↦ (happrox ε hε x₀ j).trans (min_le_left _ _), ?_⟩⟩
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hηM : η ≤ δ / (M + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have h1 : squaredErrorCost (A.evalThreshold θ ε a₀) y =
      ∑ j : Fin (n (Fin.last k)), (A.evalThreshold θ ε a₀ j - y j) ^ 2 :=
    squaredErrorCost_eq_sum (A.evalThreshold θ ε a₀) y
  have h2 : A.outputCost θ a₀ y = ∑ j : Fin (n (Fin.last k)), (A.eval θ a₀ j - y j) ^ 2 :=
    (A.outputCost_eq_squaredErrorCost θ a₀ y).trans (squaredErrorCost_eq_sum (A.eval θ a₀) y)
  have hdiff : squaredErrorCost (A.evalThreshold θ ε a₀) y - A.outputCost θ a₀ y =
      ∑ j : Fin (n (Fin.last k)),
        ((A.evalThreshold θ ε a₀ j - y j) ^ 2 - (A.eval θ a₀ j - y j) ^ 2) :=
    (congr_arg₂ Sub.sub h1 h2).trans (Finset.sum_sub_distrib ..).symm
  calc
    |squaredErrorCost (A.evalThreshold θ ε a₀) y - A.outputCost θ a₀ y|
      = |∑ j : Fin (n (Fin.last k)),
          ((A.evalThreshold θ ε a₀ j - y j) ^ 2 - (A.eval θ a₀ j - y j) ^ 2)| :=
        congr_arg abs hdiff
    _ ≤ ∑ j : Fin (n (Fin.last k)),
          |(A.evalThreshold θ ε a₀ j - y j) ^ 2 - (A.eval θ a₀ j - y j) ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (n (Fin.last k)), η * (2 * |A.eval θ a₀ j - y j| + 1) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        set d := A.evalThreshold θ ε a₀ j - A.eval θ a₀ j
        set e := A.eval θ a₀ j - y j
        have hd : |d| ≤ η := happrox ε hε a₀ j
        have hd1 : |d| ≤ 1 := hd.trans hη1
        have hident : (A.evalThreshold θ ε a₀ j - y j) ^ 2 - (A.eval θ a₀ j - y j) ^ 2 =
            d * (2 * e + d) := by
          simp only [d, e]
          ring
        rw [hident, abs_mul]
        have h2 : |2 * e + d| ≤ 2 * |e| + 1 := by
          have := abs_add_le (2 * e) d
          rw [abs_mul, abs_of_pos (zero_lt_two' ℝ)] at this
          linarith [hd1]
        calc
          |d| * |2 * e + d| ≤ η * |2 * e + d| :=
            mul_le_mul_of_nonneg_right hd (abs_nonneg _)
          _ ≤ η * (2 * |e| + 1) := mul_le_mul_of_nonneg_left h2 hη.le
    _ = η * M := (Finset.mul_sum ..).symm
    _ ≤ (δ / (M + 1)) * (M + 1) :=
        mul_le_mul hηM (by linarith) hM (div_pos hδ (by linarith)).le
    _ = δ := div_mul_cancel₀ δ (by linarith)

/-! ### Joint intended-domain non-vacuity witness on a 3-layer network (`[4, 3, 2]`) -/

/-- Unconditional joint non-vacuity theorem on a concrete 3-layer network of depth `k = 2` with
widths `[4, 3, 2]` (`18` dense weights, `5` biases, `23` parameters), explicit non-uniform weights
and biases, positive pruning thresholds `ε = 1/4 > 0`, nonzero input `a₀ ∈ ℝ^4`, and target
`y ∈ ℝ^2`, simultaneously demonstrating:
1. Strict hidden-layer sparsity increase for both the threshold-reduced logistic network Eq. (8)
   (`sparsityRatio = 0` to `2/3`) and the modified-ReLU network Eq. (7) (`sparsityRatio = 1/3` to
   `2/3`), while keeping a strictly positive surviving neuron (non-trivial output);
2. Strict reduction in total active forward multiplications (`activeMulCount = 14 < 18` for both
   reduced networks);
3. Strictly nonzero backpropagation gradient on the unreduced logistic network paired with exact
   vanishing gradient on a strictly pruned hidden neuron in the reduced network. -/
theorem multilayer_complexity_reduction_joint_witness :
    let ALog := logisticNetwork ![4, 3, 2]
    let ARelu := FeedforwardNet.uniform ![4, 3, 2] reluFn
    ∃ (θ : ALog.Parameters) (ε : ALog.Thresholds) (a₀ : Fin 4 → ℝ) (y : Fin 2 → ℝ),
      (∀ ℓ j, 0 < ε ℓ j) ∧
      networkWeightCount ![4, 3, 2] = 18 ∧
      -- Hidden-layer sparsity strictly increases under both Eq. (8) logistic and Eq. (7) ReLU
      sparsityRatio (ALog.evalLayer θ a₀ 1) = 0 ∧
      0 < sparsityRatio (ALog.evalThresholdLayer θ ε a₀ 1) ∧
      sparsityRatio (ARelu.evalLayer θ a₀ 1) <
        sparsityRatio (ARelu.evalThresholdLayer θ ε a₀ 1) ∧
      -- Surviving output activations remain strictly positive (non-degenerate forward pass)
      0 < ALog.evalThreshold θ ε a₀ ⟨0, by decide⟩ ∧
      0 < ARelu.evalThreshold θ ε a₀ ⟨0, by decide⟩ ∧
      -- Strict computational complexity reduction in active multiplications
      ALog.activeMulCount θ ε a₀ < networkWeightCount ![4, 3, 2] ∧
      ARelu.activeMulCount θ ε a₀ < networkWeightCount ![4, 3, 2] ∧
      -- Nonzero unreduced backpropagation derivative vs. zero pruned-neuron derivative
      deriv (fun t ↦ ALog.outputCost (ALog.updateWeight θ 1 ⟨0, by decide⟩ ⟨0, by decide⟩ t) a₀ y)
        ((θ 1).1 ⟨0, by decide⟩ ⟨0, by decide⟩) ≠ 0 ∧
      deriv (fun t ↦ squaredErrorCost
        (ALog.evalThreshold (ALog.updateWeight θ 0 ⟨1, by decide⟩ ⟨0, by decide⟩ t) ε a₀) y)
        ((θ 0).1 ⟨1, by decide⟩ ⟨0, by decide⟩) = 0 := by
  intro ALog ARelu
  -- Layer 0 weights: 3 × 4 all-ones matrix; biases: [1, -39/10, -5].
  -- On input a₀ = [1, 1, 1, 1], hidden pre-activations are [5, 1/10, -1].
  -- With uniform positive threshold ε = 1/4:
  --   j = 0: pre-activation 5 > 1/4 (active in all networks),
  --   j = 1: pre-activation 1/10 ∈ (0, 1/4] (active in unpruned ReLU & sigmoid, pruned at 1/4),
  --   j = 2: pre-activation -1 < 0 < 1/4 (zero in ReLU, active in sigmoid, pruned at 1/4).
  let W₀ : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun _ _ ↦ 1
  let b₀ : Fin 3 → ℝ := ![1, -(39 : ℝ) / 10, -5]
  let W₁ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun _ _ ↦ 1
  let b₁ : Fin 2 → ℝ := ![1, -2]
  let θ : ALog.Parameters :=
    Fin.cases (W₀, b₀) (fun i ↦ Fin.cases (W₁, b₁) (fun j ↦ Fin.elim0 j) i)
  let θR : ARelu.Parameters := θ
  let ε : ALog.Thresholds := fun _ _ ↦ (1 : ℝ) / 4
  let εR : ARelu.Thresholds := ε
  let a₀ : Fin 4 → ℝ := fun _ ↦ 1
  let y : Fin 2 → ℝ := fun _ ↦ 0
  have hwt : networkWeightCount ![4, 3, 2] = 18 := by
    simp [networkWeightCount_eq_sum, Fin.sum_univ_two]
  have hlog_pre0 : ALog.preActivationThreshold θ ε a₀ 0 =
      TauCeti.Neuromanifold.dense (W₀, b₀) a₀ :=
    (ALog.preActivationThreshold_eq_dense θ ε a₀ 0).trans
      (congr_arg (TauCeti.Neuromanifold.dense (W₀, b₀)) (ALog.evalThresholdLayer_zero θ ε a₀))
  have hrelu_pre0 : ARelu.preActivationThreshold θR εR a₀ 0 =
      TauCeti.Neuromanifold.dense (W₀, b₀) a₀ :=
    (ARelu.preActivationThreshold_eq_dense θR εR a₀ 0).trans
      (congr_arg (TauCeti.Neuromanifold.dense (W₀, b₀)) (ARelu.evalThresholdLayer_zero θR εR a₀))
  have hdense0 : TauCeti.Neuromanifold.dense (W₀, b₀) a₀ 0 = 5 := by
    simp [TauCeti.Neuromanifold.dense_apply_apply, W₀, b₀, a₀]
    norm_num
  have hdense1 : TauCeti.Neuromanifold.dense (W₀, b₀) a₀ 1 = (1 : ℝ) / 10 := by
    simp [TauCeti.Neuromanifold.dense_apply_apply, W₀, b₀, a₀]
    norm_num
  have hdense2 : TauCeti.Neuromanifold.dense (W₀, b₀) a₀ 2 = -1 := by
    simp [TauCeti.Neuromanifold.dense_apply_apply, W₀, b₀, a₀]
    norm_num
  have hlog_step : ∀ j : Fin 3, ALog.evalThresholdLayer θ ε a₀ (Fin.succ 0) j =
      hardThresholdActivation Real.sigmoid ((1 : ℝ) / 4)
        (TauCeti.Neuromanifold.dense (W₀, b₀) a₀ j) := by
    intro j
    refine (ALog.evalThresholdLayer_succ_coord θ ε a₀ 0 j).trans ?_
    rw [logisticNetwork_activation, hlog_pre0]
  have hrelu_step : ∀ j : Fin 3, ARelu.evalThresholdLayer θR εR a₀ (Fin.succ 0) j =
      hardThresholdActivation relu ((1 : ℝ) / 4)
        (TauCeti.Neuromanifold.dense (W₀, b₀) a₀ j) := by
    intro j
    refine (ARelu.evalThresholdLayer_succ_coord θR εR a₀ 0 j).trans ?_
    rw [FeedforwardNet.uniform_activation, hrelu_pre0]
  have hlog_h0 : ALog.evalThresholdLayer θ ε a₀ (Fin.succ 0) (0 : Fin 3) = Real.sigmoid 5 := by
    rw [hlog_step 0, hdense0]
    exact hardThresholdActivation_of_gt Real.sigmoid (by norm_num)
  have hlog_h1_zero : ALog.evalThresholdLayer θ ε a₀ (Fin.succ 0) (1 : Fin 3) = 0 := by
    rw [hlog_step 1, hdense1]
    exact hardThresholdActivation_of_le Real.sigmoid (by norm_num)
  have hlog_h2_zero : ALog.evalThresholdLayer θ ε a₀ (Fin.succ 0) (2 : Fin 3) = 0 := by
    rw [hlog_step 2, hdense2]
    exact hardThresholdActivation_of_le Real.sigmoid (by norm_num)
  have hrelu_h0 : ARelu.evalThresholdLayer θR εR a₀ (Fin.succ 0) (0 : Fin 3) = 5 := by
    rw [hrelu_step 0, hdense0, hardThresholdActivation_of_gt relu (by norm_num),
      relu_of_gt (by norm_num)]
  have hrelu_h1_zero : ARelu.evalThresholdLayer θR εR a₀ (Fin.succ 0) (1 : Fin 3) = 0 := by
    rw [hrelu_step 1, hdense1]
    exact hardThresholdActivation_of_le relu (by norm_num)
  have hrelu_h2_zero : ARelu.evalThresholdLayer θR εR a₀ (Fin.succ 0) (2 : Fin 3) = 0 := by
    rw [hrelu_step 2, hdense2]
    exact hardThresholdActivation_of_le relu (by norm_num)
  have heqLogU : ALog.evalLayer θ a₀ (Fin.succ 0) =
      fun j : Fin 3 ↦ Real.sigmoid (ALog.preActivation θ a₀ 0 j) :=
    funext fun j ↦ (ALog.evalLayer_succ_coord θ a₀ 0 j).trans (by rw [logisticNetwork_activation])
  refine ⟨θ, ε, a₀, y, fun _ _ ↦ by norm_num, hwt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Unreduced logistic hidden-layer sparsity is 0.
    exact heqLogU.symm ▸ sparsityRatio_sigmoid (ALog.preActivation θ a₀ 0)
  · -- Reduced logistic hidden-layer sparsity is strictly positive.
    have heqRed : ALog.evalThresholdLayer θ ε a₀ (Fin.succ 0) =
        thresholdLayer Real.sigmoid W₀ b₀ (fun _ ↦ (1 : ℝ) / 4) a₀ :=
      funext fun j ↦ (hlog_step j).trans
        (thresholdLayer_coord Real.sigmoid W₀ b₀ (fun _ ↦ (1 : ℝ) / 4) a₀ j).symm
    have hzcPos : 0 < zeroCount (ALog.evalThresholdLayer θ ε a₀ (Fin.succ 0)) := by
      rw [heqRed]
      exact zeroCount_thresholdLayer_sigmoid_pos W₀ b₀ (fun _ ↦ (1 : ℝ) / 4) a₀
        ⟨1, by rw [hdense1]; norm_num⟩
    have hzc0 : zeroCount (ALog.evalLayer θ a₀ (Fin.succ 0)) = 0 :=
      (congr_arg zeroCount heqLogU).trans (zeroCount_sigmoid (ALog.preActivation θ a₀ 0))
    have hsp0 : sparsityRatio (ALog.evalLayer θ a₀ (Fin.succ 0)) = 0 :=
      (congr_arg sparsityRatio heqLogU).trans (sparsityRatio_sigmoid (ALog.preActivation θ a₀ 0))
    have hzcLt : zeroCount (ALog.evalLayer θ a₀ (Fin.succ 0)) <
        zeroCount (ALog.evalThresholdLayer θ ε a₀ (Fin.succ 0)) := by omega
    exact hsp0.symm.trans_lt (sparsityRatio_lt_of_zeroCount_lt hzcLt)
  · -- Modified ReLU strictly increases hidden-layer sparsity over standard ReLU.
    change sparsityRatio (ARelu.evalLayer θR a₀ (Fin.succ 0)) <
      sparsityRatio (ARelu.evalThresholdLayer θR εR a₀ (Fin.succ 0))
    refine sparsityRatio_lt_of_zeroCount_lt ?_
    have hpreU : ARelu.preActivation θR a₀ 0 = TauCeti.Neuromanifold.dense (W₀, b₀) a₀ :=
      (ARelu.preActivation_eq_dense θR a₀ 0).trans
        (congr_arg (TauCeti.Neuromanifold.dense (W₀, b₀)) (ARelu.evalLayer_zero θR a₀))
    have heqU : ARelu.evalLayer θR a₀ (Fin.succ 0) =
        fun j : Fin 3 ↦ relu (TauCeti.Neuromanifold.dense (W₀, b₀) a₀ j) :=
      funext fun j ↦ (ARelu.evalLayer_succ_coord θR a₀ 0 j).trans
        (by rw [FeedforwardNet.uniform_activation, hpreU])
    have heqR : ARelu.evalThresholdLayer θR εR a₀ (Fin.succ 0) =
        fun j : Fin 3 ↦ thresholdReLU ((1 : ℝ) / 4)
          (TauCeti.Neuromanifold.dense (W₀, b₀) a₀ j) :=
      funext fun j ↦ (hrelu_step j).trans
        (congr_fun (thresholdReLU_eq_hardThresholdActivation_relu
          (by norm_num : (0 : ℝ) ≤ 1 / 4)).symm _)
    rw [heqU, heqR]
    exact zeroCount_relu_lt_thresholdReLU_layer W₀ b₀ (fun _ ↦ (1 : ℝ) / 4) a₀
      (fun _ ↦ by norm_num) ⟨1, by rw [hdense1]; norm_num, by rw [hdense1]; norm_num⟩
  · -- Reduced logistic output neuron 0 is strictly positive.
    let o0 : Fin (ALog.width (Fin.succ 1)) := ⟨0, by decide⟩
    let hL : Fin 3 → ℝ := ALog.evalThresholdLayer θ ε a₀ (Fin.succ 0)
    have hpre_out : ALog.preActivationThreshold θ ε a₀ 1 o0 = Real.sigmoid 5 + 1 := by
      refine (congr_fun (ALog.preActivationThreshold_eq_dense θ ε a₀ 1) o0).trans ?_
      refine (TauCeti.Neuromanifold.dense_apply_apply W₁ b₁ hL 0).trans ?_
      rw [Fin.sum_univ_three]
      have h0 : hL 0 = Real.sigmoid 5 := hlog_h0
      have h1 : hL 1 = 0 := hlog_h1_zero
      have h2 : hL 2 = 0 := hlog_h2_zero
      simp [h0, h1, h2, W₁, b₁]
    have hgt : ε 1 o0 < ALog.preActivationThreshold θ ε a₀ 1 o0 := by
      rw [hpre_out]
      change (1 : ℝ) / 4 < Real.sigmoid 5 + 1
      linarith [Real.sigmoid_pos 5]
    have hout : ALog.evalThreshold θ ε a₀ ⟨0, by decide⟩ =
        Real.sigmoid (ALog.preActivationThreshold θ ε a₀ 1 o0) := by
      refine (congr_fun (ALog.evalThreshold_eq_evalThresholdLayer_last θ ε a₀) o0).trans ?_
      refine (ALog.evalThresholdLayer_succ_coord θ ε a₀ 1 o0).trans ?_
      rw [logisticNetwork_activation, hardThresholdActivation_of_gt _ hgt]
    rw [hout]
    exact Real.sigmoid_pos _
  · -- Reduced ReLU output neuron 0 is strictly positive (`= 6`).
    let o0 : Fin (ARelu.width (Fin.succ 1)) := ⟨0, by decide⟩
    let hR : Fin 3 → ℝ := ARelu.evalThresholdLayer θR εR a₀ (Fin.succ 0)
    have hpre_out : ARelu.preActivationThreshold θR εR a₀ 1 o0 = 6 := by
      refine (congr_fun (ARelu.preActivationThreshold_eq_dense θR εR a₀ 1) o0).trans ?_
      refine (TauCeti.Neuromanifold.dense_apply_apply W₁ b₁ hR 0).trans ?_
      rw [Fin.sum_univ_three]
      have h0 : hR 0 = 5 := hrelu_h0
      have h1 : hR 1 = 0 := hrelu_h1_zero
      have h2 : hR 2 = 0 := hrelu_h2_zero
      simp [h0, h1, h2, W₁, b₁]
      norm_num
    have hgt : εR 1 o0 < ARelu.preActivationThreshold θR εR a₀ 1 o0 := by
      rw [hpre_out]; change (1 : ℝ) / 4 < 6; norm_num
    have hout : ARelu.evalThreshold θR εR a₀ ⟨0, by decide⟩ = 6 := by
      refine (congr_fun (ARelu.evalThreshold_eq_evalThresholdLayer_last θR εR a₀) o0).trans ?_
      refine (ARelu.evalThresholdLayer_succ_coord θR εR a₀ 1 o0).trans ?_
      rw [FeedforwardNet.uniform_activation, hardThresholdActivation_of_gt _ hgt, hpre_out, reluFn,
        relu_of_gt (by norm_num : (0 : ℝ) < 6)]
    exact hout.symm ▸ (by norm_num : (0 : ℝ) < 6)
  · -- Strict reduction in active multiplications for the reduced logistic network.
    have hlt := ALog.activeMulCount_lt_weightCount_of_pruned_activation θ ε a₀
      (ℓ := 1) (u := ⟨1, by decide⟩) hlog_h1_zero (by decide)
    exact (weightCount_eq_networkWeightCount ALog) ▸ hlt
  · -- Strict reduction in active multiplications for the modified-ReLU network.
    have hlt := ARelu.activeMulCount_lt_weightCount_of_pruned_activation θR εR a₀
      (ℓ := 1) (u := ⟨1, by decide⟩) hrelu_h1_zero (by decide)
    exact (weightCount_eq_networkWeightCount ARelu) ▸ hlt
  · -- Unreduced logistic output-layer weight gradient is strictly positive (hence nonzero).
    let o0 : Fin 2 := ⟨0, by decide⟩
    let u0 : Fin 3 := ⟨0, by decide⟩
    have hd : deriv
        (fun t ↦ ALog.outputCost (ALog.updateWeight θ 1 ⟨0, by decide⟩ ⟨0, by decide⟩ t) a₀ y)
        ((θ 1).1 ⟨0, by decide⟩ ⟨0, by decide⟩) =
        ALog.evalLayer θ a₀ (Fin.last 1).castSucc u0 *
          (ALog.eval θ a₀ o0 * (1 - ALog.eval θ a₀ o0)) *
          (2 * (ALog.eval θ a₀ o0 - y o0)) :=
      FeedforwardNet.deriv_outputCost_last_weight_uniform_sigmoid ![4, 3, 2] θ a₀ y o0 u0
    have ha_prev : 0 < ALog.evalLayer θ a₀ (Fin.last 1).castSucc u0 :=
      (FeedforwardNet.uniform_sigmoid_evalLayer_succ_mem_Ioo ![4, 3, 2] θ a₀ 0 u0).1
    have ha_out :=
      FeedforwardNet.uniform_sigmoid_evalLayer_succ_mem_Ioo ![4, 3, 2] θ a₀ (Fin.last 1) o0
    have hev : ALog.eval θ a₀ o0 = ALog.evalLayer θ a₀ (Fin.last 1).succ o0 :=
      congr_fun (ALog.eval_eq_evalLayer_last θ a₀) o0
    have hpos1 : 0 < ALog.eval θ a₀ o0 := hev.symm ▸ ha_out.1
    have hpos2 : 0 < 1 - ALog.eval θ a₀ o0 := sub_pos.mpr (hev.symm ▸ ha_out.2)
    have hpos3 : 0 < 2 * (ALog.eval θ a₀ o0 - y o0) := by
      have hy0 : y o0 = 0 := rfl
      linarith [hy0]
    have hprod : 0 < ALog.evalLayer θ a₀ (Fin.last 1).castSucc u0 *
        (ALog.eval θ a₀ o0 * (1 - ALog.eval θ a₀ o0)) *
        (2 * (ALog.eval θ a₀ o0 - y o0)) :=
      mul_pos (mul_pos ha_prev (mul_pos hpos1 hpos2)) hpos3
    exact fun h0 ↦ hprod.ne' (hd.symm.trans h0)
  · -- Pruned hidden neuron (ℓ = 0, j = 1) has pre-activation 1/10 < 1/4, so derivative is 0.
    let j1 : Fin (ALog.width (Fin.succ 0)) := ⟨1, by decide⟩
    let i0 : Fin (ALog.width (Fin.castSucc 0)) := ⟨0, by decide⟩
    have hlt : ALog.preActivationThreshold θ ε a₀ 0 j1 < ε 0 j1 := by
      rw [hlog_pre0]
      exact hdense1.trans_lt (by norm_num : (1 : ℝ) / 10 < (1 : ℝ) / 4)
    exact (ALog.hasDerivAt_evalThreshold_weight_zero_of_lt θ ε a₀
      (fun a ↦ squaredErrorCost a y) i0 hlt).deriv

end Papers.arxiv_2207_14620

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhijian Li, Jack Xin, "Channel Pruning In
   Quantization-aware Training: An Adaptive Projection-gradient Descent-shrinkage-splitting
   Method", arXiv:2204.04375 (v1), https://arxiv.org/abs/2204.04375. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Sigma

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FinCases

/-!
# CNN Layer-Channel Sparsity and Adaptive Training Schedules

Formalization under standard Lean axioms of the convolutional neural network (CNN)
layer-channel weight architecture, channel and weight sparsity measures, and adaptive training
parameter schedules from Li and Xin, *Channel Pruning In Quantization-aware Training: An Adaptive
Projection-gradient Descent-shrinkage-splitting Method* (`arXiv:2204.04375v1`).

## Main declarations

- **Layered-channel CNN weight spaces and norms**:
  `Papers.arxiv_2204_04375.ChannelWeights`, `Papers.arxiv_2204_04375.ConvLayerWeights`,
  `Papers.arxiv_2204_04375.ConvNetWeights`, `Papers.arxiv_2204_04375.convNetFlatEquiv`,
  `Papers.arxiv_2204_04375.norm_convNetFlatEquiv`,
  `Papers.arxiv_2204_04375.inner_convNetFlatEquiv`,
  `Papers.arxiv_2204_04375.layerL1Norm`, `Papers.arxiv_2204_04375.netL1Norm`,
  `Papers.arxiv_2204_04375.groupLassoNorm`,
  `Papers.arxiv_2204_04375.groupLassoNorm_le_netL1Norm`.
- **Channel and weight sparsity measures**:
  `Papers.arxiv_2204_04375.zeroChannelCount`, `Papers.arxiv_2204_04375.totalChannelCount`,
  `Papers.arxiv_2204_04375.zeroWeightCount`, `Papers.arxiv_2204_04375.totalWeightCount`,
  `Papers.arxiv_2204_04375.channelSparsity`, `Papers.arxiv_2204_04375.weightSparsity`,
  `Papers.arxiv_2204_04375.zeroChannelCount_le_total`,
  `Papers.arxiv_2204_04375.zeroWeightCount_le_total`,
  `Papers.arxiv_2204_04375.channelSparsity_nonneg`,
  `Papers.arxiv_2204_04375.channelSparsity_le_one`,
  `Papers.arxiv_2204_04375.weightSparsity_nonneg`,
  `Papers.arxiv_2204_04375.weightSparsity_le_one`,
  `Papers.arxiv_2204_04375.card_κ_le_zeroWeightCount_of_zeroChannel`,
  `Papers.arxiv_2204_04375.mul_zeroChannelCount_le_zeroWeightCount`,
  `Papers.arxiv_2204_04375.channelSparsity_le_weightSparsity_of_uniform`,
  `Papers.arxiv_2204_04375.exists_weightSparse_zero_channelSparsity`.
- **ResNet56 45th-layer instantiation**:
  `Papers.arxiv_2204_04375.ResNet56Layer45`,
  `Papers.arxiv_2204_04375.card_resnet56Layer45_channel`,
  `Papers.arxiv_2204_04375.totalWeights_resnet56Layer45`,
  `Papers.arxiv_2204_04375.resnet56Layer45_channelSparsity_le_weightSparsity`.
- **Adaptive training parameter schedules**:
  `Papers.arxiv_2204_04375.lrFactor`, `Papers.arxiv_2204_04375.lrSchedule`,
  `Papers.arxiv_2204_04375.defaultLrSchedule`, `Papers.arxiv_2204_04375.penaltyFactor`,
  `Papers.arxiv_2204_04375.penaltySchedule`, `Papers.arxiv_2204_04375.betaFactor`,
  `Papers.arxiv_2204_04375.betaSchedule`, `Papers.arxiv_2204_04375.lrFactor_milestones`,
  `Papers.arxiv_2204_04375.penaltyFactor_milestones`,
  `Papers.arxiv_2204_04375.betaFactor_milestones`,
  `Papers.arxiv_2204_04375.lrSchedule_succ`,
  `Papers.arxiv_2204_04375.penaltySchedule_succ`,
  `Papers.arxiv_2204_04375.betaSchedule_succ`,
  `Papers.arxiv_2204_04375.lrSchedule_milestone_transitions`,
  `Papers.arxiv_2204_04375.penaltySchedule_milestone_transitions`,
  `Papers.arxiv_2204_04375.betaSchedule_milestone_transitions`,
  `Papers.arxiv_2204_04375.antitone_lrSchedule`,
  `Papers.arxiv_2204_04375.antitone_penaltySchedule`,
  `Papers.arxiv_2204_04375.antitone_betaSchedule`,
  `Papers.arxiv_2204_04375.penaltyFactor_lt_lrFactor_of_mem_Ico`,
  `Papers.arxiv_2204_04375.betaFactor_le_penaltyFactor`,
  `Papers.arxiv_2204_04375.betaFactor_le_lrFactor_of_ge`.

## Source correspondence

Anchored to `Template.tex`:
- Section 1 (line 72), Section 2 (line 148), Section 4 (, line 212), and
  Section 5: CNN layered-channel weight spaces, flattening isometry, $\ell_1$ and
  Group Lasso norms, channel vs. weight sparsity bounds and separation witness, and the ResNet56
  45th-layer instantiation.
- Section 4 (, lines 191–208) and Section 6 (line 352): piecewise-constant
  adaptive schedules for the learning rate $\gamma^t$, penalty parameters $\lambda_1^t$,
  $\lambda_2^t$, and splitting parameter $\beta^t$, step transitions, monotonicity, positivity,
  and earlier-rescaling comparison theorems.
-/

@[expose] public section

namespace Papers.arxiv_2204_04375

open scoped InnerProductSpace

/-! ### CNN Layer-Channel Weight Spaces and Norms -/

/-- Real Euclidean weight vector space for a single convolutional channel indexed by `κ`. -/
abbrev ChannelWeights (κ : Type*) := EuclideanSpace ℝ κ

/-- Layer weight space over channel index type `I`, equipped with the $\ell_2$ product norm. -/
abbrev ConvLayerWeights (I : Type*) (κ : I → Type*) :=
  PiLp 2 (fun i : I ↦ ChannelWeights (κ i))

/-- Convolutional neural network weight space across `L` layers with $\ell_2$ product norm. -/
abbrev ConvNetWeights (L : ℕ) (I : Fin L → Type*)
    (κ : (l : Fin L) → I l → Type*) :=
  PiLp 2 (fun l : Fin L ↦ ConvLayerWeights (I l) (κ l))

/-- Isometric linear equivalence flattening a layered CNN weight tensor into a single Euclidean
space over dependent sigma indices `(l, i, j)`. -/
def convNetFlatEquiv (L : ℕ) (I : Fin L → Type*)
    [∀ l, Fintype (I l)] (κ : (l : Fin L) → I l → Type*) [∀ l i, Fintype (κ l i)] :
    ConvNetWeights L I κ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Σ l : Fin L, Σ i : I l, κ l i) where
  toFun w := WithLp.toLp 2 (fun p : (Σ l : Fin L, Σ i : I l, κ l i) ↦ w p.1 p.2.1 p.2.2)
  invFun x := WithLp.toLp 2 fun l : Fin L ↦
    WithLp.toLp 2 fun i : I l ↦
      WithLp.toLp 2 fun j : κ l i ↦ x ⟨l, i, j⟩
  left_inv w := by
    ext l i j
    rfl
  right_inv x := by
    ext ⟨l, i, j⟩
    rfl
  map_add' w₁ w₂ := by
    ext ⟨l, i, j⟩
    rfl
  map_smul' c w := by
    ext ⟨l, i, j⟩
    rfl
  norm_map' w := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Fintype.sum_sigma]
    rfl

@[simp]
theorem convNetFlatEquiv_apply {L : ℕ} {I : Fin L → Type*}
    [∀ l, Fintype (I l)] {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) (p : Σ l : Fin L, Σ i : I l, κ l i) :
    convNetFlatEquiv L I κ w p = w p.1 p.2.1 p.2.2 :=
  rfl

@[simp]
theorem convNetFlatEquiv_symm_apply {L : ℕ} {I : Fin L → Type*}
    [∀ l, Fintype (I l)] {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (x : EuclideanSpace ℝ (Σ l : Fin L, Σ i : I l, κ l i))
    (l : Fin L) (i : I l) (j : κ l i) :
    (convNetFlatEquiv L I κ).symm x l i j = x ⟨l, i, j⟩ :=
  rfl

/-- Flattening a layered CNN weight tensor preserves the Euclidean $\ell_2$ norm. -/
theorem norm_convNetFlatEquiv {L : ℕ} {I : Fin L → Type*}
    [∀ l, Fintype (I l)] {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) :
    ‖convNetFlatEquiv L I κ w‖ = ‖w‖ :=
  (convNetFlatEquiv L I κ).norm_map w

/-- Flattening a layered CNN weight tensor preserves the inner product. -/
theorem inner_convNetFlatEquiv {L : ℕ} {I : Fin L → Type*}
    [∀ l, Fintype (I l)] {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w₁ w₂ : ConvNetWeights L I κ) :
    ⟪convNetFlatEquiv L I κ w₁, convNetFlatEquiv L I κ w₂⟫_ℝ = ⟪w₁, w₂⟫_ℝ :=
  (convNetFlatEquiv L I κ).inner_map_map w₁ w₂

/-- Entrywise $\ell_1$ norm of a single convolutional layer's weights. -/
def layerL1Norm {I : Type*} [Fintype I] {κ : I → Type*} [∀ i, Fintype (κ i)]
    (v : ConvLayerWeights I κ) : ℝ :=
  ∑ i : I, ∑ j : κ i, |v i j|

/-- Entrywise $\ell_1$ norm of a layered CNN weight tensor across all layers and channels. -/
def netL1Norm {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) : ℝ :=
  ∑ l : Fin L, layerL1Norm (w l)

theorem layerL1Norm_def {I : Type*} [Fintype I] {κ : I → Type*} [∀ i, Fintype (κ i)]
    (v : ConvLayerWeights I κ) :
    layerL1Norm v = ∑ i : I, ∑ j : κ i, |v i j| :=
  rfl

theorem netL1Norm_def {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) :
    netL1Norm w = ∑ l : Fin L, layerL1Norm (w l) :=
  rfl

theorem netL1Norm_eq_sum {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) :
    netL1Norm w = ∑ l : Fin L, ∑ i : I l, ∑ j : κ l i, |w l i j| :=
  rfl

theorem netL1Norm_eq_flat {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) :
    netL1Norm w = ∑ p : (Σ l : Fin L, Σ i : I l, κ l i), |(convNetFlatEquiv L I κ w) p| := by
  simp only [netL1Norm_eq_sum, Fintype.sum_sigma, convNetFlatEquiv_apply]

theorem layerL1Norm_nonneg {I : Type*} [Fintype I] {κ : I → Type*} [∀ i, Fintype (κ i)]
    (v : ConvLayerWeights I κ) :
    0 ≤ layerL1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem netL1Norm_nonneg {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) :
    0 ≤ netL1Norm w :=
  Finset.sum_nonneg fun _ _ ↦ layerL1Norm_nonneg _

@[simp]
theorem layerL1Norm_zero {I : Type*} [Fintype I] {κ : I → Type*} [∀ i, Fintype (κ i)] :
    layerL1Norm (0 : ConvLayerWeights I κ) = 0 := by
  simp [layerL1Norm]

@[simp]
theorem netL1Norm_zero {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)] :
    netL1Norm (0 : ConvNetWeights L I κ) = 0 := by
  simp [netL1Norm]

theorem layerL1Norm_eq_zero_iff {I : Type*} [Fintype I] {κ : I → Type*} [∀ i, Fintype (κ i)]
    (v : ConvLayerWeights I κ) :
    layerL1Norm v = 0 ↔ v = 0 := by
  rw [layerL1Norm_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  constructor
  · intro hv
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp
      (hv i (Finset.mem_univ i))
    exact abs_eq_zero.mp (hi j (Finset.mem_univ j))
  · rintro rfl
    simp

theorem netL1Norm_eq_zero_iff {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) :
    netL1Norm w = 0 ↔ w = 0 := by
  rw [netL1Norm_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ layerL1Norm_nonneg _)]
  constructor
  · intro hw
    ext l i j
    have hl := (layerL1Norm_eq_zero_iff (w l)).mp (hw l (Finset.mem_univ l))
    simp [hl]
  · rintro rfl
    simp

/-- Group Lasso penalty summing the channel-wise $\ell_2$ norms across all layers and channels. -/
noncomputable def groupLassoNorm {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) : ℝ :=
  ∑ l : Fin L, ∑ i : I l, ‖w l i‖

theorem groupLassoNorm_nonneg {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) :
    0 ≤ groupLassoNorm w :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

@[simp]
theorem groupLassoNorm_zero {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)] :
    groupLassoNorm (0 : ConvNetWeights L I κ) = 0 := by
  simp [groupLassoNorm]

theorem groupLassoNorm_eq_zero_iff {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) :
    groupLassoNorm w = 0 ↔ w = 0 := by
  rw [groupLassoNorm, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  constructor
  · intro hw
    ext l i j
    have hl := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)).mp
      (hw l (Finset.mem_univ l))
    have hi := norm_eq_zero.mp (hl i (Finset.mem_univ i))
    simp [hi]
  · rintro rfl
    simp

/-- Each channel's Euclidean $\ell_2$ norm is bounded by its entrywise $\ell_1$ norm, so the
network Group Lasso penalty is bounded above by the entrywise $\ell_1$ norm. -/
theorem groupLassoNorm_le_netL1Norm {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) :
    groupLassoNorm w ≤ netL1Norm w := by
  refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa only [sq_abs] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun j : κ l i ↦ |w l i j|) (fun _ _ ↦ abs_nonneg _)

/-! ### Channel Sparsity and Weight Sparsity -/

/-- Total number of identically zero channels across all layers of `w`. -/
noncomputable def zeroChannelCount {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) : ℕ :=
  ∑ l : Fin L, (Finset.univ.filter fun i : I l ↦ w l i = 0).card

/-- Total number of channels across all layers of the network architecture. -/
def totalChannelCount (L : ℕ) (I : Fin L → Type*) [∀ l, Fintype (I l)] : ℕ :=
  ∑ l : Fin L, Fintype.card (I l)

/-- Total number of zero scalar weights across all layers and channels of `w`. -/
noncomputable def zeroWeightCount {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) : ℕ :=
  ∑ l : Fin L, ∑ i : I l, (Finset.univ.filter fun j : κ l i ↦ w l i j = 0).card

/-- Total number of scalar weights across all layers and channels of the architecture. -/
def totalWeightCount (L : ℕ) (I : Fin L → Type*) [∀ l, Fintype (I l)]
    (κ : (l : Fin L) → I l → Type*) [∀ l i, Fintype (κ l i)] : ℕ :=
  ∑ l : Fin L, ∑ i : I l, Fintype.card (κ l i)

/-- Fraction of identically zero channels in `w` (evaluating to `0` if there are no channels). -/
noncomputable def channelSparsity {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) : ℝ :=
  (zeroChannelCount w : ℝ) / (totalChannelCount L I : ℝ)

/-- Fraction of zero scalar weights in `w` (evaluating to `0` if there are no weights). -/
noncomputable def weightSparsity {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) : ℝ :=
  (zeroWeightCount w : ℝ) / (totalWeightCount L I κ : ℝ)

theorem zeroChannelCount_le_total {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) :
    zeroChannelCount w ≤ totalChannelCount L I :=
  Finset.sum_le_sum fun _ _ ↦ Finset.card_filter_le _ _

theorem zeroWeightCount_le_total {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) :
    zeroWeightCount w ≤ totalWeightCount L I κ :=
  Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.card_filter_le _ _

theorem channelSparsity_nonneg {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) :
    0 ≤ channelSparsity w :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem channelSparsity_le_one {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) :
    channelSparsity w ≤ 1 := by
  by_cases h0 : totalChannelCount L I = 0
  · simp [channelSparsity, h0]
  · exact div_le_one_of_le₀ (Nat.cast_le.mpr (zeroChannelCount_le_total w)) (Nat.cast_nonneg _)

theorem weightSparsity_nonneg {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) :
    0 ≤ weightSparsity w :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem weightSparsity_le_one {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) :
    weightSparsity w ≤ 1 := by
  by_cases h0 : totalWeightCount L I κ = 0
  · simp [weightSparsity, h0]
  · exact div_le_one_of_le₀ (Nat.cast_le.mpr (zeroWeightCount_le_total w)) (Nat.cast_nonneg _)

theorem channelSparsity_eq_zero_of_total_eq_zero {L : ℕ} {I : Fin L → Type*}
    [∀ l, Fintype (I l)] {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) (h : totalChannelCount L I = 0) :
    channelSparsity w = 0 := by
  simp [channelSparsity, h]

theorem weightSparsity_eq_zero_of_total_eq_zero {L : ℕ} {I : Fin L → Type*}
    [∀ l, Fintype (I l)] {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) (h : totalWeightCount L I κ = 0) :
    weightSparsity w = 0 := by
  simp [weightSparsity, h]

theorem channelSparsity_mul_total {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) (hI : 0 < totalChannelCount L I) :
    channelSparsity w * (totalChannelCount L I : ℝ) = (zeroChannelCount w : ℝ) :=
  div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hI.ne')

theorem weightSparsity_mul_total {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) (hκ : 0 < totalWeightCount L I κ) :
    weightSparsity w * (totalWeightCount L I κ : ℝ) = (zeroWeightCount w : ℝ) :=
  div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hκ.ne')

theorem channelSparsity_pos_of_pos {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) (h0 : 0 < zeroChannelCount w) :
    0 < channelSparsity w :=
  div_pos (Nat.cast_pos.mpr h0)
    (Nat.cast_pos.mpr (lt_of_lt_of_le h0 (zeroChannelCount_le_total w)))

theorem weightSparsity_pos_of_pos {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) (h0 : 0 < zeroWeightCount w) :
    0 < weightSparsity w :=
  div_pos (Nat.cast_pos.mpr h0)
    (Nat.cast_pos.mpr (lt_of_lt_of_le h0 (zeroWeightCount_le_total w)))

theorem channelSparsity_lt_one_of_lt {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) (h : zeroChannelCount w < totalChannelCount L I) :
    channelSparsity w < 1 :=
  (div_lt_one (Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) h))).mpr (Nat.cast_lt.mpr h)

theorem weightSparsity_lt_one_of_lt {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) (h : zeroWeightCount w < totalWeightCount L I κ) :
    weightSparsity w < 1 :=
  (div_lt_one (Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) h))).mpr (Nat.cast_lt.mpr h)

private theorem filter_eq_univ_of_channel_eq_zero {L : ℕ} {I : Fin L → Type*}
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) {l : Fin L} {i : I l} (hw : w l i = 0) :
    (Finset.univ.filter fun j : κ l i ↦ w l i j = 0) = Finset.univ := by
  ext j
  simp [hw]

/-- Every identically zero channel contributes all `Fintype.card (κ l i)` of its entries to
the total zero-weight count. -/
theorem card_κ_le_zeroWeightCount_of_zeroChannel {L : ℕ} {I : Fin L → Type*}
    [∀ l, Fintype (I l)] {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) {l : Fin L} {i : I l} (hw : w l i = 0) :
    Fintype.card (κ l i) ≤ zeroWeightCount w := by
  let g : (l' : Fin L) → I l' → ℕ :=
    fun l' i' ↦ (Finset.univ.filter fun j : κ l' i' ↦ w l' i' j = 0).card
  have hcard : Fintype.card (κ l i) = g l i := by
    simp [g, filter_eq_univ_of_channel_eq_zero w hw]
  calc
    Fintype.card (κ l i) = g l i := hcard
    _ ≤ ∑ i' : I l, g l i' :=
        Finset.single_le_sum (f := g l) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ ≤ ∑ l' : Fin L, ∑ i' : I l', g l' i' :=
        Finset.single_le_sum (f := fun l' ↦ ∑ i' : I l', g l' i')
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)

/-- If every channel has at least `d` scalar weights, then `d * zeroChannelCount w` lower-bounds
the total zero-weight count. -/
theorem mul_zeroChannelCount_le_zeroWeightCount {L : ℕ} {I : Fin L → Type*}
    [∀ l, Fintype (I l)] {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) (d : ℕ) (hd : ∀ l i, d ≤ Fintype.card (κ l i)) :
    d * zeroChannelCount w ≤ zeroWeightCount w := by
  rw [zeroChannelCount, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  set s := Finset.univ.filter fun i : I l ↦ w l i = 0
  calc
    d * s.card = ∑ _i ∈ s, d := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ s, Fintype.card (κ l i) := Finset.sum_le_sum fun i _ ↦ hd l i
    _ = ∑ i ∈ s, (Finset.univ.filter fun j : κ l i ↦ w l i j = 0).card := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hwi : w l i = 0 := (Finset.mem_filter.mp hi).2
        rw [filter_eq_univ_of_channel_eq_zero w hwi, Finset.card_univ]
    _ ≤ ∑ i : I l, (Finset.univ.filter fun j : κ l i ↦ w l i j = 0).card :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

theorem totalWeightCount_eq_mul_totalChannelCount_of_uniform {L : ℕ}
    (I : Fin L → Type*) [∀ l, Fintype (I l)]
    (κ : (l : Fin L) → I l → Type*) [∀ l i, Fintype (κ l i)]
    (d : ℕ) (hd : ∀ l i, Fintype.card (κ l i) = d) :
    totalWeightCount L I κ = d * totalChannelCount L I := by
  simp only [totalWeightCount, totalChannelCount, hd, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Finset.mul_sum, mul_comm]

/-- For a uniform-width architecture whose channels have positive dimension `d > 0`, channel
sparsity never exceeds weight sparsity. -/
theorem channelSparsity_le_weightSparsity_of_uniform {L : ℕ} {I : Fin L → Type*}
    [∀ l, Fintype (I l)] {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) {d : ℕ} (hd_pos : 0 < d)
    (hd : ∀ l i, Fintype.card (κ l i) = d) :
    channelSparsity w ≤ weightSparsity w := by
  by_cases hI : totalChannelCount L I = 0
  · simp [channelSparsity, hI, weightSparsity_nonneg]
  · have hI_pos : 0 < totalChannelCount L I := Nat.pos_of_ne_zero hI
    have htot : totalWeightCount L I κ = d * totalChannelCount L I :=
      totalWeightCount_eq_mul_totalChannelCount_of_uniform I κ d hd
    have hmul : d * zeroChannelCount w ≤ zeroWeightCount w :=
      mul_zeroChannelCount_le_zeroWeightCount w d fun l i ↦ (hd l i).ge
    rw [channelSparsity, weightSparsity, htot, Nat.cast_mul]
    have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    have hI_real : (0 : ℝ) < totalChannelCount L I := Nat.cast_pos.mpr hI_pos
    rw [div_le_div_iff₀ hI_real (mul_pos hd_real hI_real)]
    have hmul_real : (d : ℝ) * (zeroChannelCount w : ℝ) ≤ (zeroWeightCount w : ℝ) := by
      exact_mod_cast hmul
    nlinarith

/-- Separation between unstructured weight sparsity and structured channel sparsity: on a
single-layer network with 2 channels of 4 weights each, placing one nonzero entry in every channel
yields `weightSparsity = 3 / 4` with `zeroChannelCount = 0` and `channelSparsity = 0`, whereas
zeroing one entire channel yields `channelSparsity = 1 / 2` and `weightSparsity = 1 / 2`. -/
theorem exists_weightSparse_zero_channelSparsity :
    ∃ w₁ w₂ : ConvNetWeights 1 (fun _ : Fin 1 ↦ Fin 2) (fun _ _ ↦ Fin 4),
      weightSparsity w₁ = 3 / 4 ∧
      zeroChannelCount w₁ = 0 ∧
      channelSparsity w₁ = 0 ∧
      zeroChannelCount w₂ = 1 ∧
      channelSparsity w₂ = 1 / 2 ∧
      weightSparsity w₂ = 1 / 2 := by
  let cSparse : ChannelWeights (Fin 4) := !₂[1, 0, 0, 0]
  let cDense : ChannelWeights (Fin 4) := !₂[1, 1, 1, 1]
  have hcSparse_ne : cSparse ≠ 0 := by
    intro h
    have h0 := congr_arg (fun v : ChannelWeights (Fin 4) ↦ v 0) h
    norm_num [cSparse] at h0
  have hcDense_ne : cDense ≠ 0 := by
    intro h
    have h0 := congr_arg (fun v : ChannelWeights (Fin 4) ↦ v 0) h
    norm_num [cDense] at h0
  let w₁ : ConvNetWeights 1 (fun _ : Fin 1 ↦ Fin 2) (fun _ _ ↦ Fin 4) :=
    WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ cSparse
  let w₂ : ConvNetWeights 1 (fun _ : Fin 1 ↦ Fin 2) (fun _ _ ↦ Fin 4) :=
    WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun i ↦ if i = 0 then 0 else cDense
  have htotC : totalChannelCount 1 (fun _ : Fin 1 ↦ Fin 2) = 2 := by
    simp [totalChannelCount]
  have htotW : totalWeightCount 1 (fun _ : Fin 1 ↦ Fin 2) (fun _ _ ↦ Fin 4) = 8 := by
    simp [totalWeightCount]
  have hzc1 : zeroChannelCount w₁ = 0 := by
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ w₁ 0 i = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _
      exact hcSparse_ne
    simp [zeroChannelCount, hfilt]
  have hzw1 : zeroWeightCount w₁ = 6 := by
    have hfilt : ∀ i : Fin 2,
        (Finset.univ.filter fun j : Fin 4 ↦ w₁ 0 i j = 0) = {1, 2, 3} := by
      intro i
      ext j
      fin_cases j <;> simp [w₁, cSparse]
    simp [zeroWeightCount, hfilt]
  have hzc2 : zeroChannelCount w₂ = 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ w₂ 0 i = 0) = {0} := by
      ext i
      fin_cases i
      · simp [w₂]
      · simp [w₂, hcDense_ne]
    simp [zeroChannelCount, hfilt]
  have hzw2 : zeroWeightCount w₂ = 4 := by
    have hfilt0 : (Finset.univ.filter fun j : Fin 4 ↦ w₂ 0 0 j = 0) = Finset.univ := by
      ext j
      simp [w₂]
    have hfilt1 : (Finset.univ.filter fun j : Fin 4 ↦ w₂ 0 1 j = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _
      fin_cases j <;> norm_num [w₂, cDense]
    simp [zeroWeightCount, Fin.sum_univ_two, hfilt0, hfilt1]
  refine ⟨w₁, w₂, ?_, hzc1, ?_, hzc2, ?_, ?_⟩
  · simp [weightSparsity, hzw1, htotW]
    norm_num
  · simp [channelSparsity, hzc1]
  · simp [channelSparsity, hzc2, htotC]
  · simp [weightSparsity, hzw2, htotW]
    norm_num

/-! ### Concrete ResNet56 45th-Layer Instantiation -/

/-- The 45th convolutional layer of ResNet56, with 64 output channels of shape `64 × 3 × 3`. -/
abbrev ResNet56Layer45 := ConvLayerWeights (Fin 64) (fun _ ↦ Fin 64 × Fin 3 × Fin 3)

theorem card_resnet56Layer45_channel : Fintype.card (Fin 64 × Fin 3 × Fin 3) = 576 := by
  simp

theorem totalWeights_resnet56Layer45 :
    (∑ _i : Fin 64, Fintype.card (Fin 64 × Fin 3 × Fin 3)) = 36864 := by
  simp

/-- On a ResNet56 45th-layer block, each pruned channel eliminates 576 scalar weights and
channel sparsity never exceeds weight sparsity. -/
theorem resnet56Layer45_channelSparsity_le_weightSparsity
    (w : ConvNetWeights 1 (fun _ : Fin 1 ↦ Fin 64) (fun _ _ ↦ Fin 64 × Fin 3 × Fin 3)) :
    576 * zeroChannelCount w ≤ zeroWeightCount w ∧ channelSparsity w ≤ weightSparsity w := by
  have hd : ∀ (_l : Fin 1) (_i : Fin 64), Fintype.card (Fin 64 × Fin 3 × Fin 3) = 576 :=
    fun _ _ ↦ card_resnet56Layer45_channel
  refine ⟨mul_zeroChannelCount_le_zeroWeightCount w 576 fun l i ↦ (hd l i).ge, ?_⟩
  exact channelSparsity_le_weightSparsity_of_uniform w (Nat.zero_lt_succ 575) hd

/-! ### Adaptive Training Parameter Schedules -/

/-- Piecewise-constant learning-rate decay factor multiplying by `0.1` at epochs 80, 120, 160. -/
noncomputable def lrFactor (t : ℕ) : ℝ :=
  (if 80 ≤ t then 1 / 10 else 1) *
    (if 120 ≤ t then 1 / 10 else 1) *
    (if 160 ≤ t then 1 / 10 else 1)

/-- Learning-rate schedule $\gamma^t = \gamma_0 \cdot \mathrm{lrFactor}(t)$ at epoch `t`. -/
noncomputable def lrSchedule (γ₀ : ℝ) (t : ℕ) : ℝ := γ₀ * lrFactor t

/-- Standard learning-rate schedule with initial value $\gamma_0 = 0.1$. -/
noncomputable def defaultLrSchedule (t : ℕ) : ℝ := lrSchedule (1 / 10) t

/-- Piecewise-constant penalty decay factor for $\lambda_1^t, \lambda_2^t$, multiplying by
`0.5, 0.2, 0.5, 0.5` at epochs 35, 70, 110, 150 respectively. -/
noncomputable def penaltyFactor (t : ℕ) : ℝ :=
  (if 35 ≤ t then 1 / 2 else 1) *
    (if 70 ≤ t then 1 / 5 else 1) *
    (if 110 ≤ t then 1 / 2 else 1) *
    (if 150 ≤ t then 1 / 2 else 1)

/-- Adaptive penalty schedule $\lambda^t = \lambda_0 \cdot \mathrm{penaltyFactor}(t)$ at
epoch `t`. -/
noncomputable def penaltySchedule (lam₀ : ℝ) (t : ℕ) : ℝ := lam₀ * penaltyFactor t

/-- Piecewise-constant splitting-parameter decay factor for $\beta^t$, multiplying by
`0.5, 0.2, 0.1, 0.1` at epochs 35, 70, 110, 150 respectively. -/
noncomputable def betaFactor (t : ℕ) : ℝ :=
  (if 35 ≤ t then 1 / 2 else 1) *
    (if 70 ≤ t then 1 / 5 else 1) *
    (if 110 ≤ t then 1 / 10 else 1) *
    (if 150 ≤ t then 1 / 10 else 1)

/-- Adaptive splitting schedule $\beta^t = \beta_0 \cdot \mathrm{betaFactor}(t)$ at epoch `t`. -/
noncomputable def betaSchedule (β₀ : ℝ) (t : ℕ) : ℝ := β₀ * betaFactor t

@[simp]
theorem lrSchedule_apply (γ₀ : ℝ) (t : ℕ) : lrSchedule γ₀ t = γ₀ * lrFactor t :=
  rfl

@[simp]
theorem defaultLrSchedule_apply (t : ℕ) :
    defaultLrSchedule t = (1 / 10 : ℝ) * lrFactor t :=
  rfl

@[simp]
theorem penaltySchedule_apply (lam₀ : ℝ) (t : ℕ) :
    penaltySchedule lam₀ t = lam₀ * penaltyFactor t :=
  rfl

@[simp]
theorem betaSchedule_apply (β₀ : ℝ) (t : ℕ) : betaSchedule β₀ t = β₀ * betaFactor t :=
  rfl

private theorem ite_ge_pos {m : ℕ} {c : ℝ} (hc : 0 < c) (t : ℕ) :
    0 < (if m ≤ t then c else (1 : ℝ)) := by
  split_ifs
  · exact hc
  · exact zero_lt_one

private theorem ite_ge_nonneg {m : ℕ} {c : ℝ} (hc : 0 ≤ c) (t : ℕ) :
    0 ≤ (if m ≤ t then c else (1 : ℝ)) := by
  split_ifs
  · exact hc
  · exact zero_le_one

private theorem ite_ge_antitone {m : ℕ} {c : ℝ} (hc : c ≤ 1) :
    Antitone (fun t : ℕ ↦ if m ≤ t then c else (1 : ℝ)) := by
  intro a b hab
  dsimp only
  split_ifs with hb ha ha
  · exact le_rfl
  · exact hc
  · exact absurd (le_trans ha hab) hb
  · exact le_rfl

private theorem antitone_mul_nonneg {f g : ℕ → ℝ} (hf : Antitone f) (hg : Antitone g)
    (hf0 : ∀ t, 0 ≤ f t) (hg0 : ∀ t, 0 ≤ g t) :
    Antitone (fun t ↦ f t * g t) :=
  fun _ _ hab ↦ mul_le_mul (hf hab) (hg hab) (hg0 _) (hf0 _)

private theorem antitone_four_ite {m₁ m₂ m₃ m₄ : ℕ} {c₁ c₂ c₃ c₄ : ℝ}
    (hc₁0 : 0 ≤ c₁) (hc₁1 : c₁ ≤ 1) (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ ≤ 1)
    (hc₃0 : 0 ≤ c₃) (hc₃1 : c₃ ≤ 1) (hc₄0 : 0 ≤ c₄) (hc₄1 : c₄ ≤ 1) :
    Antitone (fun t : ℕ ↦
      (if m₁ ≤ t then c₁ else 1) * (if m₂ ≤ t then c₂ else 1) *
        (if m₃ ≤ t then c₃ else 1) * (if m₄ ≤ t then c₄ else 1)) := by
  have h12 := antitone_mul_nonneg
    (ite_ge_antitone (m := m₁) hc₁1) (ite_ge_antitone (m := m₂) hc₂1)
    (ite_ge_nonneg hc₁0) (ite_ge_nonneg hc₂0)
  have h123 := antitone_mul_nonneg h12 (ite_ge_antitone (m := m₃) hc₃1)
    (fun t ↦ mul_nonneg (ite_ge_nonneg hc₁0 t) (ite_ge_nonneg hc₂0 t))
    (ite_ge_nonneg hc₃0)
  exact antitone_mul_nonneg h123 (ite_ge_antitone (m := m₄) hc₄1)
    (fun t ↦ mul_nonneg (mul_nonneg (ite_ge_nonneg hc₁0 t) (ite_ge_nonneg hc₂0 t))
      (ite_ge_nonneg hc₃0 t))
    (ite_ge_nonneg hc₄0)

private theorem ite_ge_succ (m : ℕ) (c : ℝ) (t : ℕ) :
    (if m ≤ t + 1 then c else (1 : ℝ)) =
      (if t + 1 = m then c else 1) * (if m ≤ t then c else 1) := by
  split_ifs <;> first | (exfalso; omega) | ring

/-! #### Piecewise Evaluation and Milestone Values -/

theorem lrFactor_of_lt_80 {t : ℕ} (ht : t < 80) : lrFactor t = 1 := by
  rw [lrFactor]
  split_ifs <;> first | omega | norm_num

theorem lrFactor_of_mem_Ico_80_120 {t : ℕ} (h1 : 80 ≤ t) (h2 : t < 120) :
    lrFactor t = 1 / 10 := by
  rw [lrFactor]
  split_ifs <;> first | omega | norm_num

theorem lrFactor_of_mem_Ico_120_160 {t : ℕ} (h1 : 120 ≤ t) (h2 : t < 160) :
    lrFactor t = 1 / 100 := by
  rw [lrFactor]
  split_ifs <;> first | omega | norm_num

theorem lrFactor_of_160_le {t : ℕ} (ht : 160 ≤ t) : lrFactor t = 1 / 1000 := by
  rw [lrFactor]
  split_ifs <;> first | omega | norm_num

theorem penaltyFactor_of_lt_35 {t : ℕ} (ht : t < 35) : penaltyFactor t = 1 := by
  rw [penaltyFactor]
  split_ifs <;> first | omega | norm_num

theorem penaltyFactor_of_mem_Ico_35_70 {t : ℕ} (h1 : 35 ≤ t) (h2 : t < 70) :
    penaltyFactor t = 1 / 2 := by
  rw [penaltyFactor]
  split_ifs <;> first | omega | norm_num

theorem penaltyFactor_of_mem_Ico_70_110 {t : ℕ} (h1 : 70 ≤ t) (h2 : t < 110) :
    penaltyFactor t = 1 / 10 := by
  rw [penaltyFactor]
  split_ifs <;> first | omega | norm_num

theorem penaltyFactor_of_mem_Ico_110_150 {t : ℕ} (h1 : 110 ≤ t) (h2 : t < 150) :
    penaltyFactor t = 1 / 20 := by
  rw [penaltyFactor]
  split_ifs <;> first | omega | norm_num

theorem penaltyFactor_of_150_le {t : ℕ} (ht : 150 ≤ t) : penaltyFactor t = 1 / 40 := by
  rw [penaltyFactor]
  split_ifs <;> first | omega | norm_num

theorem betaFactor_of_lt_35 {t : ℕ} (ht : t < 35) : betaFactor t = 1 := by
  rw [betaFactor]
  split_ifs <;> first | omega | norm_num

theorem betaFactor_of_mem_Ico_35_70 {t : ℕ} (h1 : 35 ≤ t) (h2 : t < 70) :
    betaFactor t = 1 / 2 := by
  rw [betaFactor]
  split_ifs <;> first | omega | norm_num

theorem betaFactor_of_mem_Ico_70_110 {t : ℕ} (h1 : 70 ≤ t) (h2 : t < 110) :
    betaFactor t = 1 / 10 := by
  rw [betaFactor]
  split_ifs <;> first | omega | norm_num

theorem betaFactor_of_mem_Ico_110_150 {t : ℕ} (h1 : 110 ≤ t) (h2 : t < 150) :
    betaFactor t = 1 / 100 := by
  rw [betaFactor]
  split_ifs <;> first | omega | norm_num

theorem betaFactor_of_150_le {t : ℕ} (ht : 150 ≤ t) : betaFactor t = 1 / 1000 := by
  rw [betaFactor]
  split_ifs <;> first | omega | norm_num

theorem lrFactor_milestones :
    lrFactor 1 = 1 ∧
    lrFactor 79 = 1 ∧
    lrFactor 80 = 1 / 10 ∧
    lrFactor 120 = 1 / 100 ∧
    lrFactor 160 = 1 / 1000 ∧
    lrFactor 200 = 1 / 1000 := by
  refine ⟨lrFactor_of_lt_80 (by decide), lrFactor_of_lt_80 (by decide),
    lrFactor_of_mem_Ico_80_120 (by decide) (by decide),
    lrFactor_of_mem_Ico_120_160 (by decide) (by decide),
    lrFactor_of_160_le (by decide), lrFactor_of_160_le (by decide)⟩

theorem defaultLrSchedule_milestones :
    defaultLrSchedule 1 = 1 / 10 ∧
    defaultLrSchedule 79 = 1 / 10 ∧
    defaultLrSchedule 80 = 1 / 100 ∧
    defaultLrSchedule 120 = 1 / 1000 ∧
    defaultLrSchedule 160 = 1 / 10000 ∧
    defaultLrSchedule 200 = 1 / 10000 := by
  rcases lrFactor_milestones with ⟨h1, h79, h80, h120, h160, h200⟩
  simp only [defaultLrSchedule_apply, h1, h79, h80, h120, h160, h200]
  norm_num

theorem penaltyFactor_milestones :
    penaltyFactor 1 = 1 ∧
    penaltyFactor 34 = 1 ∧
    penaltyFactor 35 = 1 / 2 ∧
    penaltyFactor 70 = 1 / 10 ∧
    penaltyFactor 110 = 1 / 20 ∧
    penaltyFactor 150 = 1 / 40 ∧
    penaltyFactor 200 = 1 / 40 := by
  refine ⟨penaltyFactor_of_lt_35 (by decide), penaltyFactor_of_lt_35 (by decide),
    penaltyFactor_of_mem_Ico_35_70 (by decide) (by decide),
    penaltyFactor_of_mem_Ico_70_110 (by decide) (by decide),
    penaltyFactor_of_mem_Ico_110_150 (by decide) (by decide),
    penaltyFactor_of_150_le (by decide), penaltyFactor_of_150_le (by decide)⟩

theorem betaFactor_milestones :
    betaFactor 1 = 1 ∧
    betaFactor 34 = 1 ∧
    betaFactor 35 = 1 / 2 ∧
    betaFactor 70 = 1 / 10 ∧
    betaFactor 110 = 1 / 100 ∧
    betaFactor 150 = 1 / 1000 ∧
    betaFactor 200 = 1 / 1000 := by
  refine ⟨betaFactor_of_lt_35 (by decide), betaFactor_of_lt_35 (by decide),
    betaFactor_of_mem_Ico_35_70 (by decide) (by decide),
    betaFactor_of_mem_Ico_70_110 (by decide) (by decide),
    betaFactor_of_mem_Ico_110_150 (by decide) (by decide),
    betaFactor_of_150_le (by decide), betaFactor_of_150_le (by decide)⟩

/-! #### Epoch Step-Transition Recurrences -/

theorem lrFactor_succ (t : ℕ) :
    lrFactor (t + 1) =
      (if t + 1 = 80 then 1 / 10 else 1) *
      (if t + 1 = 120 then 1 / 10 else 1) *
      (if t + 1 = 160 then 1 / 10 else 1) * lrFactor t := by
  rw [lrFactor, lrFactor, ite_ge_succ 80, ite_ge_succ 120, ite_ge_succ 160]
  ring

theorem penaltyFactor_succ (t : ℕ) :
    penaltyFactor (t + 1) =
      (if t + 1 = 35 then 1 / 2 else 1) *
      (if t + 1 = 70 then 1 / 5 else 1) *
      (if t + 1 = 110 then 1 / 2 else 1) *
      (if t + 1 = 150 then 1 / 2 else 1) * penaltyFactor t := by
  rw [penaltyFactor, penaltyFactor, ite_ge_succ 35, ite_ge_succ 70,
    ite_ge_succ 110, ite_ge_succ 150]
  ring

theorem betaFactor_succ (t : ℕ) :
    betaFactor (t + 1) =
      (if t + 1 = 35 then 1 / 2 else 1) *
      (if t + 1 = 70 then 1 / 5 else 1) *
      (if t + 1 = 110 then 1 / 10 else 1) *
      (if t + 1 = 150 then 1 / 10 else 1) * betaFactor t := by
  rw [betaFactor, betaFactor, ite_ge_succ 35, ite_ge_succ 70,
    ite_ge_succ 110, ite_ge_succ 150]
  ring

theorem lrSchedule_succ (γ₀ : ℝ) (t : ℕ) :
    lrSchedule γ₀ (t + 1) =
      (if t + 1 = 80 then 1 / 10 else 1) *
      (if t + 1 = 120 then 1 / 10 else 1) *
      (if t + 1 = 160 then 1 / 10 else 1) * lrSchedule γ₀ t := by
  simp only [lrSchedule_apply, lrFactor_succ]
  ring

theorem penaltySchedule_succ (lam₀ : ℝ) (t : ℕ) :
    penaltySchedule lam₀ (t + 1) =
      (if t + 1 = 35 then 1 / 2 else 1) *
      (if t + 1 = 70 then 1 / 5 else 1) *
      (if t + 1 = 110 then 1 / 2 else 1) *
      (if t + 1 = 150 then 1 / 2 else 1) * penaltySchedule lam₀ t := by
  simp only [penaltySchedule_apply, penaltyFactor_succ]
  ring

theorem betaSchedule_succ (β₀ : ℝ) (t : ℕ) :
    betaSchedule β₀ (t + 1) =
      (if t + 1 = 35 then 1 / 2 else 1) *
      (if t + 1 = 70 then 1 / 5 else 1) *
      (if t + 1 = 110 then 1 / 10 else 1) *
      (if t + 1 = 150 then 1 / 10 else 1) * betaSchedule β₀ t := by
  simp only [betaSchedule_apply, betaFactor_succ]
  ring

theorem lrSchedule_succ_of_ne (γ₀ : ℝ) {t : ℕ}
    (h80 : t + 1 ≠ 80) (h120 : t + 1 ≠ 120) (h160 : t + 1 ≠ 160) :
    lrSchedule γ₀ (t + 1) = lrSchedule γ₀ t := by
  rw [lrSchedule_succ]
  split_ifs <;> first | (exfalso; contradiction) | ring

theorem penaltySchedule_succ_of_ne (lam₀ : ℝ) {t : ℕ}
    (h35 : t + 1 ≠ 35) (h70 : t + 1 ≠ 70) (h110 : t + 1 ≠ 110) (h150 : t + 1 ≠ 150) :
    penaltySchedule lam₀ (t + 1) = penaltySchedule lam₀ t := by
  rw [penaltySchedule_succ]
  split_ifs <;> first | (exfalso; contradiction) | ring

theorem betaSchedule_succ_of_ne (β₀ : ℝ) {t : ℕ}
    (h35 : t + 1 ≠ 35) (h70 : t + 1 ≠ 70) (h110 : t + 1 ≠ 110) (h150 : t + 1 ≠ 150) :
    betaSchedule β₀ (t + 1) = betaSchedule β₀ t := by
  rw [betaSchedule_succ]
  split_ifs <;> first | (exfalso; contradiction) | ring

theorem lrSchedule_milestone_transitions (γ₀ : ℝ) :
    lrSchedule γ₀ 80 = (1 / 10) * lrSchedule γ₀ 79 ∧
    lrSchedule γ₀ 120 = (1 / 10) * lrSchedule γ₀ 119 ∧
    lrSchedule γ₀ 160 = (1 / 10) * lrSchedule γ₀ 159 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using lrSchedule_succ γ₀ 79
  · simpa using lrSchedule_succ γ₀ 119
  · simpa using lrSchedule_succ γ₀ 159

theorem penaltySchedule_milestone_transitions (lam₀ : ℝ) :
    penaltySchedule lam₀ 35 = (1 / 2) * penaltySchedule lam₀ 34 ∧
    penaltySchedule lam₀ 70 = (1 / 5) * penaltySchedule lam₀ 69 ∧
    penaltySchedule lam₀ 110 = (1 / 2) * penaltySchedule lam₀ 109 ∧
    penaltySchedule lam₀ 150 = (1 / 2) * penaltySchedule lam₀ 149 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using penaltySchedule_succ lam₀ 34
  · simpa using penaltySchedule_succ lam₀ 69
  · simpa using penaltySchedule_succ lam₀ 109
  · simpa using penaltySchedule_succ lam₀ 149

theorem betaSchedule_milestone_transitions (β₀ : ℝ) :
    betaSchedule β₀ 35 = (1 / 2) * betaSchedule β₀ 34 ∧
    betaSchedule β₀ 70 = (1 / 5) * betaSchedule β₀ 69 ∧
    betaSchedule β₀ 110 = (1 / 10) * betaSchedule β₀ 109 ∧
    betaSchedule β₀ 150 = (1 / 10) * betaSchedule β₀ 149 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using betaSchedule_succ β₀ 34
  · simpa using betaSchedule_succ β₀ 69
  · simpa using betaSchedule_succ β₀ 109
  · simpa using betaSchedule_succ β₀ 149

/-! #### Positivity and Monotonicity -/

theorem lrFactor_pos (t : ℕ) : 0 < lrFactor t :=
  mul_pos (mul_pos (ite_ge_pos (by norm_num) t) (ite_ge_pos (by norm_num) t))
    (ite_ge_pos (by norm_num) t)

theorem penaltyFactor_pos (t : ℕ) : 0 < penaltyFactor t :=
  mul_pos
    (mul_pos (mul_pos (ite_ge_pos (by norm_num) t) (ite_ge_pos (by norm_num) t))
      (ite_ge_pos (by norm_num) t))
    (ite_ge_pos (by norm_num) t)

theorem betaFactor_pos (t : ℕ) : 0 < betaFactor t :=
  mul_pos
    (mul_pos (mul_pos (ite_ge_pos (by norm_num) t) (ite_ge_pos (by norm_num) t))
      (ite_ge_pos (by norm_num) t))
    (ite_ge_pos (by norm_num) t)

theorem lrSchedule_pos {γ₀ : ℝ} (hγ : 0 < γ₀) (t : ℕ) : 0 < lrSchedule γ₀ t :=
  mul_pos hγ (lrFactor_pos t)

theorem defaultLrSchedule_pos (t : ℕ) : 0 < defaultLrSchedule t :=
  lrSchedule_pos (by norm_num) t

theorem penaltySchedule_pos {lam₀ : ℝ} (hlam : 0 < lam₀) (t : ℕ) :
    0 < penaltySchedule lam₀ t :=
  mul_pos hlam (penaltyFactor_pos t)

theorem betaSchedule_pos {β₀ : ℝ} (hβ : 0 < β₀) (t : ℕ) : 0 < betaSchedule β₀ t :=
  mul_pos hβ (betaFactor_pos t)

theorem antitone_lrFactor : Antitone lrFactor := by
  have h12 := antitone_mul_nonneg
    (ite_ge_antitone (m := 80) (c := (1 / 10 : ℝ)) (by norm_num))
    (ite_ge_antitone (m := 120) (c := (1 / 10 : ℝ)) (by norm_num))
    (ite_ge_nonneg (by norm_num)) (ite_ge_nonneg (by norm_num))
  exact antitone_mul_nonneg h12
    (ite_ge_antitone (m := 160) (c := (1 / 10 : ℝ)) (by norm_num))
    (fun t ↦ mul_nonneg (ite_ge_nonneg (by norm_num) t) (ite_ge_nonneg (by norm_num) t))
    (ite_ge_nonneg (by norm_num))

theorem antitone_penaltyFactor : Antitone penaltyFactor :=
  antitone_four_ite (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem antitone_betaFactor : Antitone betaFactor :=
  antitone_four_ite (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem antitone_lrSchedule {γ₀ : ℝ} (hγ : 0 ≤ γ₀) : Antitone (lrSchedule γ₀) :=
  antitone_lrFactor.const_mul hγ

theorem antitone_defaultLrSchedule : Antitone defaultLrSchedule :=
  antitone_lrSchedule (by norm_num)

theorem antitone_penaltySchedule {lam₀ : ℝ} (hlam : 0 ≤ lam₀) :
    Antitone (penaltySchedule lam₀) :=
  antitone_penaltyFactor.const_mul hlam

theorem antitone_betaSchedule {β₀ : ℝ} (hβ : 0 ≤ β₀) : Antitone (betaSchedule β₀) :=
  antitone_betaFactor.const_mul hβ

/-! #### Earlier-Rescaling Comparisons -/

/-- From epoch 35 onward, `penaltyFactor t ≤ 1 / 2`. -/
theorem penaltyFactor_le_half_of_ge {t : ℕ} (ht : 35 ≤ t) : penaltyFactor t ≤ 1 / 2 := by
  have h35 : penaltyFactor 35 = 1 / 2 := penaltyFactor_milestones.2.2.1
  rw [← h35]
  exact antitone_penaltyFactor ht

/-- During epochs `35 ≤ t < 80`, the penalty parameters have already decayed by at least `1 / 2`
while the learning rate factor remains `1`, so `penaltyFactor t < lrFactor t`. -/
theorem penaltyFactor_lt_lrFactor_of_mem_Ico {t : ℕ} (h1 : 35 ≤ t) (h2 : t < 80) :
    penaltyFactor t < lrFactor t := by
  have hp : penaltyFactor t ≤ 1 / 2 := penaltyFactor_le_half_of_ge h1
  have hl : lrFactor t = 1 := lrFactor_of_lt_80 h2
  linarith

/-- At every epoch `t`, the splitting decay factor `betaFactor t` is at most `penaltyFactor t`. -/
theorem betaFactor_le_penaltyFactor (t : ℕ) : betaFactor t ≤ penaltyFactor t := by
  rw [betaFactor, penaltyFactor]
  have h3 : (if 110 ≤ t then (1 / 10 : ℝ) else 1) ≤ (if 110 ≤ t then 1 / 2 else 1) := by
    split_ifs <;> norm_num
  have h4 : (if 150 ≤ t then (1 / 10 : ℝ) else 1) ≤ (if 150 ≤ t then 1 / 2 else 1) := by
    split_ifs <;> norm_num
  have h12 : (0 : ℝ) ≤ (if 35 ≤ t then 1 / 2 else 1) * (if 70 ≤ t then 1 / 5 else 1) :=
    mul_nonneg (ite_ge_nonneg (by norm_num) t) (ite_ge_nonneg (by norm_num) t)
  have h123 :
      (if 35 ≤ t then (1 / 2 : ℝ) else 1) * (if 70 ≤ t then 1 / 5 else 1) *
        (if 110 ≤ t then 1 / 10 else 1) ≤
      (if 35 ≤ t then 1 / 2 else 1) * (if 70 ≤ t then 1 / 5 else 1) *
        (if 110 ≤ t then 1 / 2 else 1) :=
    mul_le_mul_of_nonneg_left h3 h12
  have h123_nn :
      (0 : ℝ) ≤ (if 35 ≤ t then (1 / 2 : ℝ) else 1) * (if 70 ≤ t then 1 / 5 else 1) *
        (if 110 ≤ t then 1 / 10 else 1) :=
    mul_nonneg h12 (ite_ge_nonneg (by norm_num) t)
  exact mul_le_mul h123 h4 (ite_ge_nonneg (by norm_num) t) (le_trans h123_nn h123)

/-- From epoch 35 onward, `betaFactor t ≤ lrFactor t`. -/
theorem betaFactor_le_lrFactor_of_ge {t : ℕ} (ht : 35 ≤ t) : betaFactor t ≤ lrFactor t := by
  rcases lt_or_ge t 70 with h70 | h70
  · rw [betaFactor_of_mem_Ico_35_70 ht h70, lrFactor_of_lt_80 (by omega)]
    norm_num
  · rcases lt_or_ge t 80 with h80 | h80
    · rw [betaFactor_of_mem_Ico_70_110 h70 (by omega), lrFactor_of_lt_80 h80]
      norm_num
    · rcases lt_or_ge t 110 with h110 | h110
      · rw [betaFactor_of_mem_Ico_70_110 h70 h110, lrFactor_of_mem_Ico_80_120 h80 (by omega)]
      · rcases lt_or_ge t 120 with h120 | h120
        · rw [betaFactor_of_mem_Ico_110_150 h110 (by omega),
            lrFactor_of_mem_Ico_80_120 h80 h120]
          norm_num
        · rcases lt_or_ge t 150 with h150 | h150
          · rw [betaFactor_of_mem_Ico_110_150 h110 h150,
              lrFactor_of_mem_Ico_120_160 h120 (by omega)]
          · rcases lt_or_ge t 160 with h160 | h160
            · rw [betaFactor_of_150_le h150, lrFactor_of_mem_Ico_120_160 h120 h160]
              norm_num
            · rw [betaFactor_of_150_le h150, lrFactor_of_160_le h160]

/-- At every epoch `t`, `betaFactor t ≤ lrFactor t`. -/
theorem betaFactor_le_lrFactor (t : ℕ) : betaFactor t ≤ lrFactor t := by
  rcases lt_or_ge t 35 with h35 | h35
  · rw [betaFactor_of_lt_35 h35, lrFactor_of_lt_80 (by omega)]
  · exact betaFactor_le_lrFactor_of_ge h35

/-- From epoch 120 onward, `lrFactor t < penaltyFactor t`, illustrating why scaling penalties by
the learning rate decays faster late in training than the standalone penalty schedule. -/
theorem lrFactor_lt_penaltyFactor_of_120_le {t : ℕ} (ht : 120 ≤ t) :
    lrFactor t < penaltyFactor t := by
  have hl : lrFactor t ≤ 1 / 100 := by
    rw [← lrFactor_milestones.2.2.2.1]
    exact antitone_lrFactor ht
  have hp : (1 / 40 : ℝ) ≤ penaltyFactor t := by
    rcases lt_or_ge t 150 with h150 | h150
    · rw [penaltyFactor_of_mem_Ico_110_150 (by omega) h150]
      norm_num
    · rw [penaltyFactor_of_150_le h150]
  linarith

theorem penaltySchedule_lt_lrSchedule_of_mem_Ico {c : ℝ} (hc : 0 < c) {t : ℕ}
    (h1 : 35 ≤ t) (h2 : t < 80) :
    penaltySchedule c t < lrSchedule c t :=
  mul_lt_mul_of_pos_left (penaltyFactor_lt_lrFactor_of_mem_Ico h1 h2) hc

theorem betaSchedule_le_penaltySchedule {c : ℝ} (hc : 0 ≤ c) (t : ℕ) :
    betaSchedule c t ≤ penaltySchedule c t :=
  mul_le_mul_of_nonneg_left (betaFactor_le_penaltyFactor t) hc

theorem betaSchedule_le_lrSchedule_of_ge {c : ℝ} (hc : 0 ≤ c) {t : ℕ} (ht : 35 ≤ t) :
    betaSchedule c t ≤ lrSchedule c t :=
  mul_le_mul_of_nonneg_left (betaFactor_le_lrFactor_of_ge ht) hc

end Papers.arxiv_2204_04375

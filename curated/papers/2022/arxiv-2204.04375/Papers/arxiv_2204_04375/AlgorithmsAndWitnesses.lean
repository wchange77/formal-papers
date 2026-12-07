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

public import Papers.arxiv_2204_04375.QuantizationAndSplitting
public import Papers.arxiv_2204_04375.AdaptiveSchedule
public import Papers.arxiv_2204_04375.ComplementaryTL1

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# APGDSM, APGDSSM, and CTL1-Stabilized Quantized Channel Pruning

This module formalizes the integrated quantized channel-pruning optimization objectives,
splitting contraction bounds, iterative training algorithms, and concrete convolutional neural
network witnesses from Zhijian Li and Jack Xin, *"Channel Pruning In Quantization-aware Training:
An Adaptive Projection-gradient Descent-shrinkage-splitting Method"* (`arXiv:2204.04375v1`), in
standard Lean axioms:

1. **Network quantization subspace, joint objective, and splitting contraction**:
   network-level signed $m$-bit quantization cone `netQuantizedSubspace` and nearest-point
   projection `netProjQ`, joint Group Lasso + $\ell_1$ quantized pruning objective
   `apgdssmObjective` and `IsApgdssmMinimizer`, element-wise network shrinkage `netShrinkage` with
   proximal optimality and deadzone characterization, and the relaxed splitting update
   `netSplittingStep` with exact quadratic gradient and residual contraction bounds.
2. **APGDSM and APGDSSM algorithms**:
   single-epoch update `algorithm1Step`, adaptive 200-epoch trajectory `algorithm1Iter`, and
   quantized output `runAlgorithm1`, proving quantization-subspace membership of the output,
   equivalence of APGDSM and zero-splitting APGDSSM, and shrinkage reduction at stationary points.
3. **CTL1-stabilized augmented objective and algorithm**:
   augmented objective `apgdssmCtl1Objective` and `IsApgdssmCtl1Minimizer`, single-epoch update
   `algorithm2Step` with learning-rate-scaled penalties, 200-epoch trajectory `algorithm2Iter`,
   and quantized output `runAlgorithm2`.
4. **Intended-domain concrete CNN witnesses**:
   explicit 2-layer, 2-channel-per-layer, 2-weight-per-channel 4-bit quantized CNN witnesses
   demonstrating quantization feasibility of `runAlgorithm1` and `runAlgorithm2`, strict
   layer-collapse prevention under `apgdssmCtl1Objective`, and global optimality witnesses for
   `IsApgdssmMinimizer` and `IsApgdssmCtl1Minimizer`.

## Main declarations

- `Papers.arxiv_2204_04375.netQuantizedSubspace`,
  `Papers.arxiv_2204_04375.mem_netQuantizedSubspace_iff`,
  `Papers.arxiv_2204_04375.zero_mem_netQuantizedSubspace`,
  `Papers.arxiv_2204_04375.smul_mem_netQuantizedSubspace`,
  `Papers.arxiv_2204_04375.netProjQ`, `Papers.arxiv_2204_04375.netProjQ_mem`,
  `Papers.arxiv_2204_04375.norm_sub_netProjQ_le`,
  `Papers.arxiv_2204_04375.netProjQ_eq_self`.
- `Papers.arxiv_2204_04375.apgdssmObjective`,
  `Papers.arxiv_2204_04375.IsApgdssmMinimizer`,
  `Papers.arxiv_2204_04375.netShrinkage`,
  `Papers.arxiv_2204_04375.mem_proximalMinSet_netL1_iff`,
  `Papers.arxiv_2204_04375.netShrinkage_coord_eq_zero_iff`,
  `Papers.arxiv_2204_04375.norm_netShrinkage_le`,
  `Papers.arxiv_2204_04375.netSplittingStep`,
  `Papers.arxiv_2204_04375.hasGradientAt_netSplittingPenalty`,
  `Papers.arxiv_2204_04375.norm_netSplittingStep_sub`,
  `Papers.arxiv_2204_04375.norm_netSplittingStep_sub_le`,
  `Papers.arxiv_2204_04375.norm_netSplittingStep_sub_lt`.
- `Papers.arxiv_2204_04375.algorithm1Step`, `Papers.arxiv_2204_04375.algorithm1Iter`,
  `Papers.arxiv_2204_04375.runAlgorithm1`,
  `Papers.arxiv_2204_04375.runAlgorithm1_mem_quantized`,
  `Papers.arxiv_2204_04375.algorithm1Step_false_eq_true_zero_beta`,
  `Papers.arxiv_2204_04375.algorithm1Step_zero_grad_zero_beta`.
- `Papers.arxiv_2204_04375.apgdssmCtl1Objective`,
  `Papers.arxiv_2204_04375.IsApgdssmCtl1Minimizer`,
  `Papers.arxiv_2204_04375.algorithm2Step`, `Papers.arxiv_2204_04375.algorithm2Iter`,
  `Papers.arxiv_2204_04375.runAlgorithm2`,
  `Papers.arxiv_2204_04375.runAlgorithm2_mem_quantized`.
- `Papers.arxiv_2204_04375.exists_apgdssm_intended_domain_witness`,
  `Papers.arxiv_2204_04375.exists_isApgdssmMinimizer_witness`,
  `Papers.arxiv_2204_04375.exists_isApgdssmCtl1Minimizer_witness`.

## Source correspondence

Anchored to `Template.tex` (`arXiv:2204.04375v1`):
- Section 3 (`\ref{eq:obj1}`, , lines 158–190) and Section 4
  (, lines 191–208): `netQuantizedSubspace`, `netProjQ`, `apgdssmObjective`,
  `IsApgdssmMinimizer`, `netShrinkage`, `netSplittingStep`, `algorithm1Step`, `algorithm1Iter`,
  `runAlgorithm1`, and their optimality, contraction, and specialization theorems.
- Section 6 (, lines 290–314 and 352): `apgdssmCtl1Objective`,
  `IsApgdssmCtl1Minimizer`, `algorithm2Step`, `algorithm2Iter`, `runAlgorithm2`,
  `runAlgorithm2_mem_quantized`, and concrete intended-domain CNN witnesses.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace Papers.arxiv_2204_04375

/-! ### 1. Network Quantization Subspace, Joint Objective, and Splitting Contraction -/

section NetworkSplitting

/-- Network-level signed $m$-bit quantization subspace on `ConvNetWeights L I κ`, defined via
the flattening isometry `convNetFlatEquiv`. -/
noncomputable def netQuantizedSubspace (m L : ℕ) (I : Fin L → Type*) [∀ l, Fintype (I l)]
    (κ : (l : Fin L) → I l → Type*) [∀ l i, Fintype (κ l i)] :
    Set (ConvNetWeights L I κ) :=
  { u | convNetFlatEquiv L I κ u ∈ quantizedSubspace m (Σ l : Fin L, Σ i : I l, κ l i) }

/-- Membership characterization for `netQuantizedSubspace`. -/
@[simp, grind =]
lemma mem_netQuantizedSubspace_iff (m L : ℕ) (I : Fin L → Type*) [∀ l, Fintype (I l)]
    (κ : (l : Fin L) → I l → Type*) [∀ l i, Fintype (κ l i)]
    (u : ConvNetWeights L I κ) :
    u ∈ netQuantizedSubspace m L I κ ↔
      convNetFlatEquiv L I κ u ∈ quantizedSubspace m (Σ l : Fin L, Σ i : I l, κ l i) :=
  Iff.rfl

/-- The zero network weight tensor belongs to `netQuantizedSubspace m L I κ`. -/
theorem zero_mem_netQuantizedSubspace (m L : ℕ) (I : Fin L → Type*) [∀ l, Fintype (I l)]
    (κ : (l : Fin L) → I l → Type*) [∀ l i, Fintype (κ l i)] :
    (0 : ConvNetWeights L I κ) ∈ netQuantizedSubspace m L I κ := by
  rw [mem_netQuantizedSubspace_iff, map_zero]
  exact zero_mem_quantizedSubspace m (Σ l : Fin L, Σ i : I l, κ l i)

/-- `netQuantizedSubspace m L I κ` is closed under real scalar multiplication. -/
theorem smul_mem_netQuantizedSubspace {m L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (c : ℝ) {u : ConvNetWeights L I κ} (hu : u ∈ netQuantizedSubspace m L I κ) :
    c • u ∈ netQuantizedSubspace m L I κ := by
  rw [mem_netQuantizedSubspace_iff, map_smul]
  exact smul_mem_quantizedSubspace c ((mem_netQuantizedSubspace_iff m L I κ u).mp hu)

/-- Euclidean nearest-point projection onto `netQuantizedSubspace m L I κ`. -/
noncomputable def netProjQ (m L : ℕ) (I : Fin L → Type*) [∀ l, Fintype (I l)]
    (κ : (l : Fin L) → I l → Type*) [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) : ConvNetWeights L I κ :=
  (convNetFlatEquiv L I κ).symm
    (projQ m (Σ l : Fin L, Σ i : I l, κ l i) (convNetFlatEquiv L I κ w))

/-- Definitional formula for `netProjQ`. -/
lemma netProjQ_def (m L : ℕ) (I : Fin L → Type*) [∀ l, Fintype (I l)]
    (κ : (l : Fin L) → I l → Type*) [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) :
    netProjQ m L I κ w =
      (convNetFlatEquiv L I κ).symm
        (projQ m (Σ l : Fin L, Σ i : I l, κ l i) (convNetFlatEquiv L I κ w)) :=
  rfl

/-- The projection `netProjQ m L I κ w` always lies in `netQuantizedSubspace m L I κ`. -/
theorem netProjQ_mem (m L : ℕ) (I : Fin L → Type*) [∀ l, Fintype (I l)]
    (κ : (l : Fin L) → I l → Type*) [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) :
    netProjQ m L I κ w ∈ netQuantizedSubspace m L I κ := by
  rw [mem_netQuantizedSubspace_iff, netProjQ_def, LinearIsometryEquiv.apply_symm_apply]
  exact projQ_mem m (convNetFlatEquiv L I κ w)

/-- Nearest-point optimality of `netProjQ m L I κ w` over `netQuantizedSubspace m L I κ`. -/
theorem norm_sub_netProjQ_le {m L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) {v : ConvNetWeights L I κ}
    (hv : v ∈ netQuantizedSubspace m L I κ) :
    ‖w - netProjQ m L I κ w‖ ≤ ‖w - v‖ := by
  rw [← norm_convNetFlatEquiv (w - netProjQ m L I κ w), ← norm_convNetFlatEquiv (w - v),
    map_sub, map_sub, netProjQ_def, LinearIsometryEquiv.apply_symm_apply]
  exact norm_sub_projQ_le m (convNetFlatEquiv L I κ w)
    ((mem_netQuantizedSubspace_iff m L I κ v).mp hv)

/-- Fixed-point property: `netProjQ m L I κ` acts as the identity on `netQuantizedSubspace`. -/
theorem netProjQ_eq_self {m L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    {u : ConvNetWeights L I κ} (hu : u ∈ netQuantizedSubspace m L I κ) :
    netProjQ m L I κ u = u := by
  rw [netProjQ_def, projQ_eq_self m ((mem_netQuantizedSubspace_iff m L I κ u).mp hu),
    LinearIsometryEquiv.symm_apply_apply]

/-- Idempotence of `netProjQ m L I κ`. -/
@[simp, grind =]
theorem netProjQ_idempotent (m L : ℕ) (I : Fin L → Type*) [∀ l, Fintype (I l)]
    (κ : (l : Fin L) → I l → Type*) [∀ l i, Fintype (κ l i)]
    (w : ConvNetWeights L I κ) :
    netProjQ m L I κ (netProjQ m L I κ w) = netProjQ m L I κ w :=
  netProjQ_eq_self (netProjQ_mem m L I κ w)

/-- Joint quantized channel-pruning objective combining loss, Group Lasso, and $\ell_1$ norms:
`l u + lam2 * groupLassoPenalty u + lam1 * netL1Norm u`. -/
noncomputable def apgdssmObjective {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (l : ConvNetWeights L I κ → ℝ) (lam1 lam2 : ℝ) (u : ConvNetWeights L I κ) : ℝ :=
  l u + lam2 * groupLassoPenalty u + lam1 * netL1Norm u

/-- Definitional formula for `apgdssmObjective`. -/
lemma apgdssmObjective_def {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (l : ConvNetWeights L I κ → ℝ) (lam1 lam2 : ℝ) (u : ConvNetWeights L I κ) :
    apgdssmObjective l lam1 lam2 u =
      l u + lam2 * groupLassoPenalty u + lam1 * netL1Norm u :=
  rfl

/-- Constrained minimizer predicate for `apgdssmObjective` over `netQuantizedSubspace m L I κ`. -/
def IsApgdssmMinimizer (m : ℕ) {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (l : ConvNetWeights L I κ → ℝ) (lam1 lam2 : ℝ) (u : ConvNetWeights L I κ) : Prop :=
  u ∈ netQuantizedSubspace m L I κ ∧
    IsMinOn (apgdssmObjective l lam1 lam2) (netQuantizedSubspace m L I κ) u

/-- Equivalence characterization for `IsApgdssmMinimizer`. -/
lemma isApgdssmMinimizer_iff (m : ℕ) {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (l : ConvNetWeights L I κ → ℝ) (lam1 lam2 : ℝ) (u : ConvNetWeights L I κ) :
    IsApgdssmMinimizer m l lam1 lam2 u ↔
      u ∈ netQuantizedSubspace m L I κ ∧
        IsMinOn (apgdssmObjective l lam1 lam2) (netQuantizedSubspace m L I κ) u :=
  Iff.rfl

/-- Element-wise soft-thresholding shrinkage operator on `ConvNetWeights L I κ`. -/
noncomputable def netShrinkage {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (lam : ℝ) (w : ConvNetWeights L I κ) : ConvNetWeights L I κ :=
  (convNetFlatEquiv L I κ).symm (vecShrinkage lam (convNetFlatEquiv L I κ w))

/-- Definitional formula for `netShrinkage`. -/
lemma netShrinkage_def {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (lam : ℝ) (w : ConvNetWeights L I κ) :
    netShrinkage lam w =
      (convNetFlatEquiv L I κ).symm (vecShrinkage lam (convNetFlatEquiv L I κ w)) :=
  rfl

/-- Coordinate evaluation of `netShrinkage`. -/
@[simp, grind =]
lemma netShrinkage_apply {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (lam : ℝ) (w : ConvNetWeights L I κ) (l : Fin L) (i : I l) (j : κ l i) :
    (netShrinkage lam w) l i j = shrinkage lam (w l i j) :=
  rfl

/-- Unique proximal minimizer characterization for `z ↦ lam * netL1Norm z` when `0 ≤ lam`. -/
theorem mem_proximalMinSet_netL1_iff {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    {lam : ℝ} (hlam : 0 ≤ lam) (w u : ConvNetWeights L I κ) :
    u ∈ proximalMinSet (fun z : ConvNetWeights L I κ ↦ lam * netL1Norm z) w ↔
      u = netShrinkage lam w := by
  let e := convNetFlatEquiv L I κ
  have hobj : ∀ z : ConvNetWeights L I κ,
      lam * netL1Norm z + (1 / 2) * ‖z - w‖ ^ 2 =
        lam * (∑ p, |(e z) p|) + (1 / 2) * ‖e z - e w‖ ^ 2 := by
    intro z
    rw [netL1Norm_eq_flat z, ← norm_convNetFlatEquiv (z - w), map_sub]
  rw [mem_proximalMinSet_iff, isMinOn_univ_iff]
  have hiff :
      (∀ z : ConvNetWeights L I κ,
        lam * netL1Norm u + (1 / 2) * ‖u - w‖ ^ 2 ≤
          lam * netL1Norm z + (1 / 2) * ‖z - w‖ ^ 2) ↔
      e u ∈ proximalMinSet
        (fun y : EuclideanSpace ℝ (Σ l : Fin L, Σ i : I l, κ l i) ↦ lam * ∑ p, |y p|)
        (e w) := by
    rw [mem_proximalMinSet_iff, isMinOn_univ_iff]
    simp only [hobj]
    constructor
    · intro h y
      simpa [e] using h (e.symm y)
    · intro h z
      exact h (e z)
  rw [hiff, mem_proximalMinSet_l1_iff hlam (e w) (e u)]
  exact e.eq_symm_apply.symm

/-- Coordinatewise deadzone sparsity of `netShrinkage`: for `0 ≤ lam`,
`(netShrinkage lam w) l i j = 0` if and only if `|w l i j| ≤ lam`. -/
theorem netShrinkage_coord_eq_zero_iff {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    {lam : ℝ} (hlam : 0 ≤ lam) (w : ConvNetWeights L I κ)
    (l : Fin L) (i : I l) (j : κ l i) :
    (netShrinkage lam w) l i j = 0 ↔ |w l i j| ≤ lam := by
  have h := vecShrinkage_apply_eq_zero_iff hlam (convNetFlatEquiv L I κ w) ⟨l, i, j⟩
  simpa [netShrinkage_def] using h

/-- Euclidean norm shrinkage bound: `‖netShrinkage lam w‖ ≤ ‖w‖` for `0 ≤ lam`. -/
theorem norm_netShrinkage_le {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    {lam : ℝ} (hlam : 0 ≤ lam) (w : ConvNetWeights L I κ) :
    ‖netShrinkage lam w‖ ≤ ‖w‖ := by
  rw [netShrinkage_def, LinearIsometryEquiv.norm_map, ← norm_convNetFlatEquiv w]
  exact norm_vecShrinkage_le hlam (convNetFlatEquiv L I κ w)

/-- Relaxed variable-splitting step on `ConvNetWeights L I κ`:
`w - (γ * β) • (w - u)`. -/
def netSplittingStep {L : ℕ} {I : Fin L → Type*} {κ : (l : Fin L) → I l → Type*}
    (γ β : ℝ) (w u : ConvNetWeights L I κ) : ConvNetWeights L I κ :=
  Optimization.splittingStep (γ * β) w u

/-- Definitional equality for `netSplittingStep`. -/
lemma netSplittingStep_def {L : ℕ} {I : Fin L → Type*} {κ : (l : Fin L) → I l → Type*}
    (γ β : ℝ) (w u : ConvNetWeights L I κ) :
    netSplittingStep γ β w u = Optimization.splittingStep (γ * β) w u :=
  rfl

/-- Exact Fréchet gradient of the quadratic splitting penalty `w' ↦ (β / 2) * ‖w' - u‖ ^ 2`
at `w` is `β • (w - u)`. -/
theorem hasGradientAt_netSplittingPenalty {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (β : ℝ) (w u : ConvNetWeights L I κ) :
    HasGradientAt (fun w' ↦ (β / 2) * ‖w' - u‖ ^ 2) (β • (w - u)) w := by
  have h := Optimization.hasGradientAt_rvsmLagrangian_fst
    (r := fun _ : ConvNetWeights L I κ ↦ (0 : ℝ)) (hasGradientAt_const w (0 : ℝ)) 0 β u
  convert h using 1
  · funext w'
    rw [Optimization.rvsmLagrangian_def, zero_mul, add_zero, zero_add, norm_sub_rev w' u]
  · rw [zero_add]

/-- Exact residual norm identity for `netSplittingStep`:
`‖netSplittingStep γ β w u - u‖ = |1 - γ * β| * ‖w - u‖`. -/
theorem norm_netSplittingStep_sub {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (γ β : ℝ) (w u : ConvNetWeights L I κ) :
    ‖netSplittingStep γ β w u - u‖ = |1 - γ * β| * ‖w - u‖ :=
  Optimization.norm_splittingStep_sub (γ * β) w u

/-- Non-expansiveness of `netSplittingStep` when `0 ≤ γ * β` and `γ * β ≤ 2`. -/
theorem norm_netSplittingStep_sub_le {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    {γ β : ℝ} (h0 : 0 ≤ γ * β) (h2 : γ * β ≤ 2) (w u : ConvNetWeights L I κ) :
    ‖netSplittingStep γ β w u - u‖ ≤ ‖w - u‖ :=
  Optimization.norm_splittingStep_sub_le h0 h2 w u

/-- Strict contraction of `netSplittingStep` when `0 < γ * β`, `γ * β < 2`, and `w ≠ u`. -/
theorem norm_netSplittingStep_sub_lt {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    {γ β : ℝ} (h0 : 0 < γ * β) (h2 : γ * β < 2) {w u : ConvNetWeights L I κ} (hwu : w ≠ u) :
    ‖netSplittingStep γ β w u - u‖ < ‖w - u‖ :=
  Optimization.norm_splittingStep_sub_lt h0 h2 hwu

end NetworkSplitting

/-! ### 2. APGDSM and APGDSSM Algorithms -/

section Algorithm1

/-- One epoch of APGDSM (`splitting = false`) or APGDSSM (`splitting = true`) on float weights
`w`, projecting `u = netProjQ m L I κ w`, taking a gradient step along `gradf lam2 u`, applying
optional splitting toward `u`, and applying coordinatewise shrinkage `netShrinkage lam1`. -/
noncomputable def algorithm1Step (splitting : Bool) (m : ℕ) {L : ℕ} {I : Fin L → Type*}
    [∀ l, Fintype (I l)] {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (gradf : ℝ → ConvNetWeights L I κ → ConvNetWeights L I κ)
    (α γ β lam1 lam2 : ℝ) (w : ConvNetWeights L I κ) :
    ConvNetWeights L I κ × ConvNetWeights L I κ :=
  let u := netProjQ m L I κ w
  let w1 := w - α • gradf lam2 u
  let w2 := if splitting then netSplittingStep γ β w1 u else w1
  (netShrinkage lam1 w2, u)

/-- Definitional formula for `algorithm1Step`. -/
lemma algorithm1Step_def (splitting : Bool) (m : ℕ) {L : ℕ} {I : Fin L → Type*}
    [∀ l, Fintype (I l)] {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (gradf : ℝ → ConvNetWeights L I κ → ConvNetWeights L I κ)
    (α γ β lam1 lam2 : ℝ) (w : ConvNetWeights L I κ) :
    algorithm1Step splitting m gradf α γ β lam1 lam2 w =
      let u := netProjQ m L I κ w
      let w1 := w - α • gradf lam2 u
      let w2 := if splitting then netSplittingStep γ β w1 u else w1
      (netShrinkage lam1 w2, u) :=
  rfl

/-- Adaptive 200-epoch float-weight trajectory of APGDSM / APGDSSM starting from `w₀`. -/
noncomputable def algorithm1Iter (splitting : Bool) (m : ℕ) {L : ℕ} {I : Fin L → Type*}
    [∀ l, Fintype (I l)] {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (gradf : ℝ → ConvNetWeights L I κ → ConvNetWeights L I κ)
    (α γ₀ β₀ lam1₀ lam2₀ : ℝ) (w₀ : ConvNetWeights L I κ) : ℕ → ConvNetWeights L I κ
  | 0 => w₀
  | t + 1 =>
    (algorithm1Step splitting m gradf α (lrSchedule γ₀ (t + 1)) (betaSchedule β₀ (t + 1))
      (penaltySchedule lam1₀ (t + 1)) (penaltySchedule lam2₀ (t + 1))
      (algorithm1Iter splitting m gradf α γ₀ β₀ lam1₀ lam2₀ w₀ t)).1

/-- Final quantized weights produced after 200 epochs of APGDSM or APGDSSM. -/
noncomputable def runAlgorithm1 (splitting : Bool) (m : ℕ) {L : ℕ} {I : Fin L → Type*}
    [∀ l, Fintype (I l)] {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (gradf : ℝ → ConvNetWeights L I κ → ConvNetWeights L I κ)
    (α γ₀ β₀ lam1₀ lam2₀ : ℝ) (w₀ : ConvNetWeights L I κ) : ConvNetWeights L I κ :=
  netProjQ m L I κ (algorithm1Iter splitting m gradf α γ₀ β₀ lam1₀ lam2₀ w₀ 200)

/-- The output of `runAlgorithm1` always belongs to `netQuantizedSubspace m L I κ`. -/
theorem runAlgorithm1_mem_quantized (splitting : Bool) (m : ℕ) {L : ℕ} {I : Fin L → Type*}
    [∀ l, Fintype (I l)] {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (gradf : ℝ → ConvNetWeights L I κ → ConvNetWeights L I κ)
    (α γ₀ β₀ lam1₀ lam2₀ : ℝ) (w₀ : ConvNetWeights L I κ) :
    runAlgorithm1 splitting m gradf α γ₀ β₀ lam1₀ lam2₀ w₀ ∈
      netQuantizedSubspace m L I κ :=
  netProjQ_mem m L I κ _

/-- When the splitting parameter `β` is `0`, APGDSM (`splitting = false`) and APGDSSM
(`splitting = true`) perform the exact same update step. -/
theorem algorithm1Step_false_eq_true_zero_beta (m : ℕ) {L : ℕ} {I : Fin L → Type*}
    [∀ l, Fintype (I l)] {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (gradf : ℝ → ConvNetWeights L I κ → ConvNetWeights L I κ)
    (α γ lam1 lam2 : ℝ) (w : ConvNetWeights L I κ) :
    algorithm1Step false m gradf α γ 0 lam1 lam2 w =
      algorithm1Step true m gradf α γ 0 lam1 lam2 w := by
  simp [algorithm1Step_def, netSplittingStep_def]

/-- When the gradient `gradf lam2 (netProjQ m L I κ w)` vanishes, the float-weight update of
APGDSM reduces to pure shrinkage `netShrinkage lam1 w`. -/
theorem algorithm1Step_zero_grad_zero_beta (m : ℕ) {L : ℕ} {I : Fin L → Type*}
    [∀ l, Fintype (I l)] {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (gradf : ℝ → ConvNetWeights L I κ → ConvNetWeights L I κ)
    (α γ β lam1 lam2 : ℝ) (w : ConvNetWeights L I κ)
    (hgrad : gradf lam2 (netProjQ m L I κ w) = 0) :
    (algorithm1Step false m gradf α γ β lam1 lam2 w).1 = netShrinkage lam1 w := by
  simp [algorithm1Step_def, hgrad]

end Algorithm1

/-! ### 3. CTL1-Stabilized Augmented Objective and Algorithm 2 -/

section Algorithm2

/-- Augmented quantized channel-pruning objective with Complementary Transformed-$\ell_1$
($\mathrm{CTL}_1$) layer-collapse prevention penalty:
`f u + lam2 * groupLassoPenalty u + lam3 * ctl1Net a u + lam1 * netL1Norm u`. -/
noncomputable def apgdssmCtl1Objective {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (f : ConvNetWeights L I κ → ℝ) (lam1 lam2 lam3 a : ℝ)
    (u : ConvNetWeights L I κ) : ℝ :=
  f u + lam2 * groupLassoPenalty u + lam3 * ctl1Net a u + lam1 * netL1Norm u

/-- Definitional formula for `apgdssmCtl1Objective`. -/
lemma apgdssmCtl1Objective_def {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (f : ConvNetWeights L I κ → ℝ) (lam1 lam2 lam3 a : ℝ)
    (u : ConvNetWeights L I κ) :
    apgdssmCtl1Objective f lam1 lam2 lam3 a u =
      f u + lam2 * groupLassoPenalty u + lam3 * ctl1Net a u + lam1 * netL1Norm u :=
  rfl

/-- Constrained minimizer predicate for `apgdssmCtl1Objective` over
`netQuantizedSubspace m L I κ`. -/
def IsApgdssmCtl1Minimizer (m : ℕ) {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (f : ConvNetWeights L I κ → ℝ) (lam1 lam2 lam3 a : ℝ)
    (u : ConvNetWeights L I κ) : Prop :=
  u ∈ netQuantizedSubspace m L I κ ∧
    IsMinOn (apgdssmCtl1Objective f lam1 lam2 lam3 a) (netQuantizedSubspace m L I κ) u

/-- Equivalence characterization for `IsApgdssmCtl1Minimizer`. -/
lemma isApgdssmCtl1Minimizer_iff (m : ℕ) {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (f : ConvNetWeights L I κ → ℝ) (lam1 lam2 lam3 a : ℝ)
    (u : ConvNetWeights L I κ) :
    IsApgdssmCtl1Minimizer m f lam1 lam2 lam3 a u ↔
      u ∈ netQuantizedSubspace m L I κ ∧
        IsMinOn (apgdssmCtl1Objective f lam1 lam2 lam3 a) (netQuantizedSubspace m L I κ) u :=
  Iff.rfl

/-- One epoch of $\mathrm{CTL}_1$-stabilized APGDSSM on float weights `w`, scaling the
regularization and splitting hyperparameters by the current learning rate `γ`. -/
noncomputable def algorithm2Step (m : ℕ) {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (gradf : ℝ → ℝ → ConvNetWeights L I κ → ConvNetWeights L I κ)
    (γ β lam1 lam2 a : ℝ) (w : ConvNetWeights L I κ) :
    ConvNetWeights L I κ × ConvNetWeights L I κ :=
  let u := netProjQ m L I κ w
  let w1 := w - γ • gradf (γ * lam2) (γ * a) u
  let w2 := netSplittingStep γ β w1 u
  (netShrinkage (γ * lam1) w2, u)

/-- Definitional formula for `algorithm2Step`. -/
lemma algorithm2Step_def (m : ℕ) {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (gradf : ℝ → ℝ → ConvNetWeights L I κ → ConvNetWeights L I κ)
    (γ β lam1 lam2 a : ℝ) (w : ConvNetWeights L I κ) :
    algorithm2Step m gradf γ β lam1 lam2 a w =
      let u := netProjQ m L I κ w
      let w1 := w - γ • gradf (γ * lam2) (γ * a) u
      let w2 := netSplittingStep γ β w1 u
      (netShrinkage (γ * lam1) w2, u) :=
  rfl

/-- Adaptive 200-epoch float-weight trajectory of $\mathrm{CTL}_1$-stabilized APGDSSM starting
from `w₀` with learning rate schedule `lrSchedule γ₀`. -/
noncomputable def algorithm2Iter (m : ℕ) {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (gradf : ℝ → ℝ → ConvNetWeights L I κ → ConvNetWeights L I κ)
    (γ₀ β lam1 lam2 a : ℝ) (w₀ : ConvNetWeights L I κ) : ℕ → ConvNetWeights L I κ
  | 0 => w₀
  | t + 1 =>
    (algorithm2Step m gradf (lrSchedule γ₀ (t + 1)) β lam1 lam2 a
      (algorithm2Iter m gradf γ₀ β lam1 lam2 a w₀ t)).1

/-- Final quantized weights produced after 200 epochs of $\mathrm{CTL}_1$-stabilized APGDSSM. -/
noncomputable def runAlgorithm2 (m : ℕ) {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (gradf : ℝ → ℝ → ConvNetWeights L I κ → ConvNetWeights L I κ)
    (γ₀ β lam1 lam2 a : ℝ) (w₀ : ConvNetWeights L I κ) : ConvNetWeights L I κ :=
  netProjQ m L I κ (algorithm2Iter m gradf γ₀ β lam1 lam2 a w₀ 200)

/-- The output of `runAlgorithm2` always belongs to `netQuantizedSubspace m L I κ`. -/
theorem runAlgorithm2_mem_quantized (m : ℕ) {L : ℕ} {I : Fin L → Type*} [∀ l, Fintype (I l)]
    {κ : (l : Fin L) → I l → Type*} [∀ l i, Fintype (κ l i)]
    (gradf : ℝ → ℝ → ConvNetWeights L I κ → ConvNetWeights L I κ)
    (γ₀ β lam1 lam2 a : ℝ) (w₀ : ConvNetWeights L I κ) :
    runAlgorithm2 m gradf γ₀ β lam1 lam2 a w₀ ∈ netQuantizedSubspace m L I κ :=
  netProjQ_mem m L I κ _

end Algorithm2

/-! ### 4. Intended-Domain Concrete Non-Vacuity & Benchmark Witnesses -/

section Witnesses

private noncomputable def witnessChanOne : ChannelWeights (Fin 2) :=
  WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)

private noncomputable def witnessChanFloat : ChannelWeights (Fin 2) :=
  WithLp.toLp 2 (![1, 1 / 100] : Fin 2 → ℝ)

private noncomputable def witnessChanSmall : ChannelWeights (Fin 2) :=
  WithLp.toLp 2 (![1 / 100, 0] : Fin 2 → ℝ)

private noncomputable def witnessLayerPruned : ConvLayerWeights (Fin 2) (fun _ ↦ Fin 2) :=
  WithLp.toLp 2 (![witnessChanOne, 0] : Fin 2 → ChannelWeights (Fin 2))

private noncomputable def witnessLayerFull : ConvLayerWeights (Fin 2) (fun _ ↦ Fin 2) :=
  WithLp.toLp 2 (![witnessChanOne, witnessChanOne] : Fin 2 → ChannelWeights (Fin 2))

private noncomputable def witnessLayerFloat : ConvLayerWeights (Fin 2) (fun _ ↦ Fin 2) :=
  WithLp.toLp 2 (![witnessChanFloat, witnessChanSmall] : Fin 2 → ChannelWeights (Fin 2))

private noncomputable def witnessNetFloat :
    ConvNetWeights 2 (fun _ : Fin 2 ↦ Fin 2) (fun _ _ ↦ Fin 2) :=
  WithLp.toLp 2 (![witnessLayerFloat, witnessLayerFloat] :
    Fin 2 → ConvLayerWeights (Fin 2) (fun _ ↦ Fin 2))

private noncomputable def witnessNetActive :
    ConvNetWeights 2 (fun _ : Fin 2 ↦ Fin 2) (fun _ _ ↦ Fin 2) :=
  WithLp.toLp 2 (![witnessLayerPruned, witnessLayerPruned] :
    Fin 2 → ConvLayerWeights (Fin 2) (fun _ ↦ Fin 2))

private noncomputable def witnessNetCollapsed :
    ConvNetWeights 2 (fun _ : Fin 2 ↦ Fin 2) (fun _ _ ↦ Fin 2) :=
  WithLp.toLp 2 (![0, witnessLayerFull] :
    Fin 2 → ConvLayerWeights (Fin 2) (fun _ ↦ Fin 2))

private lemma witnessChanOne_norm : ‖witnessChanOne‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [witnessChanOne]

private lemma witnessChanOne_ne_zero : witnessChanOne ≠ 0 := by
  intro h
  have h1 : ‖witnessChanOne‖ = 1 := witnessChanOne_norm
  rw [h, norm_zero] at h1
  norm_num at h1

private lemma witnessNetActive_mem_quantized :
    witnessNetActive ∈ netQuantizedSubspace 4 2 (fun _ : Fin 2 ↦ Fin 2) (fun _ _ ↦ Fin 2) := by
  rw [mem_netQuantizedSubspace_iff, mem_quantizedSubspace_iff]
  refine ⟨1, convNetFlatEquiv 2 (fun _ : Fin 2 ↦ Fin 2) (fun _ _ ↦ Fin 2) witnessNetActive,
    ?_, (one_smul ℝ _).symm⟩
  rw [Optimization.mem_signedBitCodewords_iff]
  rintro ⟨l, i, j⟩
  fin_cases l <;> fin_cases i <;> fin_cases j
  · refine ⟨1, by norm_num, ?_⟩
    simp [witnessNetActive, witnessLayerPruned, witnessChanOne]
  · refine ⟨0, by norm_num, ?_⟩
    simp [witnessNetActive, witnessLayerPruned, witnessChanOne]
  · refine ⟨0, by norm_num, ?_⟩
    simp [witnessNetActive, witnessLayerPruned]
  · refine ⟨0, by norm_num, ?_⟩
    simp [witnessNetActive, witnessLayerPruned]
  · refine ⟨1, by norm_num, ?_⟩
    simp [witnessNetActive, witnessLayerPruned, witnessChanOne]
  · refine ⟨0, by norm_num, ?_⟩
    simp [witnessNetActive, witnessLayerPruned, witnessChanOne]
  · refine ⟨0, by norm_num, ?_⟩
    simp [witnessNetActive, witnessLayerPruned]
  · refine ⟨0, by norm_num, ?_⟩
    simp [witnessNetActive, witnessLayerPruned]

private lemma witnessNetCollapsed_mem_quantized :
    witnessNetCollapsed ∈
      netQuantizedSubspace 4 2 (fun _ : Fin 2 ↦ Fin 2) (fun _ _ ↦ Fin 2) := by
  rw [mem_netQuantizedSubspace_iff, mem_quantizedSubspace_iff]
  refine ⟨1, convNetFlatEquiv 2 (fun _ : Fin 2 ↦ Fin 2) (fun _ _ ↦ Fin 2) witnessNetCollapsed,
    ?_, (one_smul ℝ _).symm⟩
  rw [Optimization.mem_signedBitCodewords_iff]
  rintro ⟨l, i, j⟩
  fin_cases l <;> fin_cases i <;> fin_cases j
  · refine ⟨0, by norm_num, ?_⟩
    simp [witnessNetCollapsed]
  · refine ⟨0, by norm_num, ?_⟩
    simp [witnessNetCollapsed]
  · refine ⟨0, by norm_num, ?_⟩
    simp [witnessNetCollapsed]
  · refine ⟨0, by norm_num, ?_⟩
    simp [witnessNetCollapsed]
  · refine ⟨1, by norm_num, ?_⟩
    simp [witnessNetCollapsed, witnessLayerFull, witnessChanOne]
  · refine ⟨0, by norm_num, ?_⟩
    simp [witnessNetCollapsed, witnessLayerFull, witnessChanOne]
  · refine ⟨1, by norm_num, ?_⟩
    simp [witnessNetCollapsed, witnessLayerFull, witnessChanOne]
  · refine ⟨0, by norm_num, ?_⟩
    simp [witnessNetCollapsed, witnessLayerFull, witnessChanOne]

private lemma witnessNetActive_ne_zero : witnessNetActive ≠ 0 := by
  intro h
  have h0 := congr_arg (fun v : ConvNetWeights 2 (fun _ : Fin 2 ↦ Fin 2) (fun _ _ ↦ Fin 2) ↦
    v 0) h
  exact witnessChanOne_ne_zero
    (congr_arg (fun v : ConvLayerWeights (Fin 2) (fun _ ↦ Fin 2) ↦ v 0) h0)

private lemma witnessNetActive_zeroChannelCount :
    zeroChannelCount witnessNetActive = 2 := by
  have hfilt0 :
      (Finset.univ.filter fun i : Fin 2 ↦ (witnessNetActive 0) i = 0) = {1} := by
    ext i
    rw [Finset.mem_filter, Finset.mem_singleton]
    fin_cases i
    · simp [witnessNetActive, witnessLayerPruned, witnessChanOne_ne_zero]
    · simp [witnessNetActive, witnessLayerPruned]
  have hfilt1 :
      (Finset.univ.filter fun i : Fin 2 ↦ (witnessNetActive 1) i = 0) = {1} := by
    ext i
    rw [Finset.mem_filter, Finset.mem_singleton]
    fin_cases i
    · simp [witnessNetActive, witnessLayerPruned, witnessChanOne_ne_zero]
    · simp [witnessNetActive, witnessLayerPruned]
  change (∑ l : Fin 2, (Finset.univ.filter fun i : Fin 2 ↦ witnessNetActive l i = 0).card) = 2
  rw [Fin.sum_univ_two, hfilt0, hfilt1, Finset.card_singleton]

private lemma witnessNetActive_groupLassoPenalty :
    groupLassoPenalty witnessNetActive = 2 := by
  rw [groupLassoPenalty_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [witnessNetActive, witnessLayerPruned, witnessChanOne_norm]
  norm_num

private lemma witnessNetActive_netL1Norm :
    netL1Norm witnessNetActive = 2 := by
  rw [netL1Norm_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [witnessNetActive, witnessLayerPruned, witnessChanOne]
  norm_num

/-- Concrete 2-layer, 2-channel-per-layer, 2-weight-per-channel 4-bit quantized CNN witness
establishing valid quantization bit-width, quantization-subspace feasibility of `runAlgorithm1` and
`runAlgorithm2`, and strict layer-collapse prevention under `apgdssmCtl1Objective`. -/
theorem exists_apgdssm_intended_domain_witness :
    ∃ w₀ uActive uCollapsed :
        ConvNetWeights 2 (fun _ : Fin 2 ↦ Fin 2) (fun _ _ ↦ Fin 2),
      2 ≤ 4 ∧
      uActive ∈ netQuantizedSubspace 4 2 (fun _ : Fin 2 ↦ Fin 2) (fun _ _ ↦ Fin 2) ∧
      uCollapsed ∈ netQuantizedSubspace 4 2 (fun _ : Fin 2 ↦ Fin 2) (fun _ _ ↦ Fin 2) ∧
      (∃ l : Fin 2, uCollapsed l = 0) ∧
      (∀ l : Fin 2, uActive l ≠ 0) ∧
      zeroChannelCount uActive = 2 ∧
      runAlgorithm1 true 4 (fun _ u ↦ u - uActive)
        (1 / 10) (1 / 10) (1 / 1000) (4 / 100) (5 / 1000000) w₀ ∈
        netQuantizedSubspace 4 2 (fun _ : Fin 2 ↦ Fin 2) (fun _ _ ↦ Fin 2) ∧
      runAlgorithm2 4 (fun _ _ u ↦ u - uActive)
        (1 / 10) (1 / 1000) (4 / 100) (5 / 1000000) (1 / 100) w₀ ∈
        netQuantizedSubspace 4 2 (fun _ : Fin 2 ↦ Fin 2) (fun _ _ ↦ Fin 2) ∧
      apgdssmCtl1Objective (fun _ ↦ 0) (4 / 100) (5 / 1000000) 1 (1 / 100) uActive <
        apgdssmCtl1Objective (fun _ ↦ 0) (4 / 100) (5 / 1000000) 1 (1 / 100) uCollapsed := by
  refine ⟨witnessNetFloat, witnessNetActive, witnessNetCollapsed, by decide,
    witnessNetActive_mem_quantized, witnessNetCollapsed_mem_quantized, ⟨0, rfl⟩, ?_,
    witnessNetActive_zeroChannelCount,
    runAlgorithm1_mem_quantized _ _ _ _ _ _ _ _ _,
    runAlgorithm2_mem_quantized _ _ _ _ _ _ _ _, ?_⟩
  · intro l hl
    fin_cases l <;>
    · have h0 := congr_arg (fun v : ConvLayerWeights (Fin 2) (fun _ ↦ Fin 2) ↦ v 0) hl
      exact witnessChanOne_ne_zero h0
  · have hlayerPruned_l1 : layerL1Norm witnessLayerPruned = 1 := by
      rw [layerL1Norm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [witnessLayerPruned, witnessChanOne]
    have hctl_act : ctl1Net (1 / 100) witnessNetActive = 2 / 101 := by
      rw [ctl1Net_eq_sum_div (by norm_num), Fin.sum_univ_two]
      simp only [witnessNetActive, Matrix.cons_val_zero, Matrix.cons_val_one, hlayerPruned_l1]
      norm_num
    have hgl_col : 0 ≤ groupLassoPenalty witnessNetCollapsed :=
      groupLassoPenalty_nonneg witnessNetCollapsed
    have hl1_col : 0 ≤ netL1Norm witnessNetCollapsed :=
      netL1Norm_nonneg witnessNetCollapsed
    have hctl_col : 1 ≤ ctl1Net (1 / 100) witnessNetCollapsed :=
      one_le_ctl1Net_of_exists_zeroLayer (by norm_num) witnessNetCollapsed ⟨0, rfl⟩
    simp only [apgdssmCtl1Objective_def]
    rw [witnessNetActive_groupLassoPenalty, witnessNetActive_netL1Norm, hctl_act]
    linarith

private lemma real_quad_abs_min_at_one {c : ℝ} (hc : 1 ≤ c) (x : ℝ) :
    (1 / 2) * (1 - c) ^ 2 + (c - 1) * 1 ≤ (1 / 2) * (x - c) ^ 2 + (c - 1) * |x| := by
  have h1 : (c - 1) * x ≤ (c - 1) * |x| :=
    mul_le_mul_of_nonneg_left (le_abs_self x) (by linarith)
  have hsq : (1 / 2) * (1 - c) ^ 2 + (c - 1) * 1 ≤ (1 / 2) * (x - c) ^ 2 + (c - 1) * x := by
    nlinarith [sq_nonneg (x - 1)]
  linarith

private lemma abs_coord0_le_norm (v : ChannelWeights (Fin 2)) : |v 0| ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, sq_abs]
  nlinarith [sq_nonneg (v 1)]

private lemma norm_sub_smul_witnessNetActive_sq (c : ℝ)
    (u : ConvNetWeights 2 (fun _ : Fin 2 ↦ Fin 2) (fun _ _ ↦ Fin 2)) :
    ‖u - c • witnessNetActive‖ ^ 2 =
      ((u 0 0 0 - c) ^ 2 + (u 0 0 1) ^ 2 + (u 0 1 0) ^ 2 + (u 0 1 1) ^ 2) +
      ((u 1 0 0 - c) ^ 2 + (u 1 0 1) ^ 2 + (u 1 1 0) ^ 2 + (u 1 1 1) ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
    WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    witnessNetActive, witnessLayerPruned, witnessChanOne]
  norm_num
  ring

/-- Non-degenerate quantized channel-pruned minimizer witness for `IsApgdssmMinimizer`. -/
theorem exists_isApgdssmMinimizer_witness :
    ∃ u target : ConvNetWeights 2 (fun _ : Fin 2 ↦ Fin 2) (fun _ _ ↦ Fin 2),
      u ≠ 0 ∧
      zeroChannelCount u = 2 ∧
      IsApgdssmMinimizer 4 (fun z ↦ (1 / 2) * ‖z - target‖ ^ 2) (1 / 2) (1 / 2) u := by
  refine ⟨witnessNetActive, (2 : ℝ) • witnessNetActive, witnessNetActive_ne_zero,
    witnessNetActive_zeroChannelCount, witnessNetActive_mem_quantized, ?_⟩
  rw [isMinOn_iff]
  intro z _
  have hact_q : ‖witnessNetActive - (2 : ℝ) • witnessNetActive‖ ^ 2 = 2 := by
    rw [norm_sub_smul_witnessNetActive_sq 2 witnessNetActive]
    simp [witnessNetActive, witnessLayerPruned, witnessChanOne]
    norm_num
  simp only [apgdssmObjective_def]
  rw [hact_q, witnessNetActive_groupLassoPenalty, witnessNetActive_netL1Norm,
    norm_sub_smul_witnessNetActive_sq 2 z, groupLassoPenalty_eq_sum, netL1Norm_eq_sum]
  simp only [Fin.sum_univ_two]
  have h00 : |z 0 0 0| ≤ ‖z 0 0‖ := abs_coord0_le_norm (z 0 0)
  have h10 : |z 1 0 0| ≤ ‖z 1 0‖ := abs_coord0_le_norm (z 1 0)
  have hq0 := real_quad_abs_min_at_one (c := 2) (by norm_num) (z 0 0 0)
  have hq1 := real_quad_abs_min_at_one (c := 2) (by norm_num) (z 1 0 0)
  linarith [norm_nonneg (z 0 1), norm_nonneg (z 1 1),
    abs_nonneg (z 0 0 1), abs_nonneg (z 0 1 0), abs_nonneg (z 0 1 1),
    abs_nonneg (z 1 0 1), abs_nonneg (z 1 1 0), abs_nonneg (z 1 1 1),
    sq_nonneg (z 0 0 1), sq_nonneg (z 0 1 0), sq_nonneg (z 0 1 1),
    sq_nonneg (z 1 0 1), sq_nonneg (z 1 1 0), sq_nonneg (z 1 1 1)]

private lemma ctl1_one_linear_lb {s : ℝ} (hs : 0 ≤ s) :
    3 / 4 - (1 / 4) * s ≤ ctl1Scalar 1 s := by
  have hden : (1 : ℝ) + |s| ≠ 0 := by positivity
  rw [ctl1Scalar_eq_div hden, abs_of_nonneg hs]
  have hpos : (0 : ℝ) < 1 + s := by linarith
  rw [le_div_iff₀ hpos]
  nlinarith [sq_nonneg (s - 1)]

/-- Non-degenerate quantized channel-pruned minimizer witness for `IsApgdssmCtl1Minimizer`. -/
theorem exists_isApgdssmCtl1Minimizer_witness :
    ∃ u target : ConvNetWeights 2 (fun _ : Fin 2 ↦ Fin 2) (fun _ _ ↦ Fin 2),
      u ≠ 0 ∧
      zeroChannelCount u = 2 ∧
      IsApgdssmCtl1Minimizer 4 (fun z ↦ (1 / 2) * ‖z - target‖ ^ 2)
        (1 / 2) (1 / 2) 1 1 u := by
  refine ⟨witnessNetActive, (7 / 4 : ℝ) • witnessNetActive, witnessNetActive_ne_zero,
    witnessNetActive_zeroChannelCount, witnessNetActive_mem_quantized, ?_⟩
  rw [isMinOn_iff]
  intro z _
  have hact_q : ‖witnessNetActive - (7 / 4 : ℝ) • witnessNetActive‖ ^ 2 = 9 / 8 := by
    rw [norm_sub_smul_witnessNetActive_sq (7 / 4) witnessNetActive]
    simp [witnessNetActive, witnessLayerPruned, witnessChanOne]
    norm_num
  have hact_ctl : ctl1Net 1 witnessNetActive = 1 := by
    rw [ctl1Net_eq_sum_div (by norm_num), Fin.sum_univ_two]
    have hl0 : layerL1Norm (witnessNetActive 0) = 1 := by
      rw [layerL1Norm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [witnessNetActive, witnessLayerPruned, witnessChanOne]
    have hl1 : layerL1Norm (witnessNetActive 1) = 1 := by
      rw [layerL1Norm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [witnessNetActive, witnessLayerPruned, witnessChanOne]
    rw [hl0, hl1]
    norm_num
  simp only [apgdssmCtl1Objective_def]
  rw [hact_q, witnessNetActive_groupLassoPenalty, witnessNetActive_netL1Norm, hact_ctl,
    norm_sub_smul_witnessNetActive_sq (7 / 4) z, groupLassoPenalty_eq_sum, ctl1Net_def,
    netL1Norm_def]
  simp only [Fin.sum_univ_two, layerL1Norm_def]
  have h00 : |z 0 0 0| ≤ ‖z 0 0‖ := abs_coord0_le_norm (z 0 0)
  have h10 : |z 1 0 0| ≤ ‖z 1 0‖ := abs_coord0_le_norm (z 1 0)
  have hq0 := real_quad_abs_min_at_one (c := 7 / 4) (by norm_num) (z 0 0 0)
  have hq1 := real_quad_abs_min_at_one (c := 7 / 4) (by norm_num) (z 1 0 0)
  have hs0 : 0 ≤ (|z 0 0 0| + |z 0 0 1|) + (|z 0 1 0| + |z 0 1 1|) := by positivity
  have hs1 : 0 ≤ (|z 1 0 0| + |z 1 0 1|) + (|z 1 1 0| + |z 1 1 1|) := by positivity
  have hc0 := ctl1_one_linear_lb hs0
  have hc1 := ctl1_one_linear_lb hs1
  linarith [norm_nonneg (z 0 1), norm_nonneg (z 1 1),
    abs_nonneg (z 0 0 1), abs_nonneg (z 0 1 0), abs_nonneg (z 0 1 1),
    abs_nonneg (z 1 0 1), abs_nonneg (z 1 1 0), abs_nonneg (z 1 1 1),
    sq_nonneg (z 0 0 1), sq_nonneg (z 0 1 0), sq_nonneg (z 0 1 1),
    sq_nonneg (z 1 0 1), sq_nonneg (z 1 1 0), sq_nonneg (z 1 1 1)]

end Witnesses

end Papers.arxiv_2204_04375

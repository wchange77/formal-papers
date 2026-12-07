module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Lang, Tomas Sauer, "Feature-Adaptive
   Interactive Thresholding of Large 3D Volumes", arXiv:2210.06961 (v1),
   https://arxiv.org/abs/2210.06961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06961.Proximal

import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Naive Forward–Backward–Backward Splitting and Section 3.1.3 Optimality Equivalences

This module formalizes the outer proximal-gradient step, the Section 3.1.3 optimality
equivalences (`FAITH_arXiv.tex`, lines 505–536), and the naive forward–backward–backward (FBB)
splitting iteration of Lang and Sauer, *Feature-Adaptive Interactive Thresholding of Large 3D
Volumes* (`arXiv:2210.06961v1`), building on `Papers.arxiv_2210_06961.Proximal`:

1. **Outer proximal-gradient step and Section 3.1.3 optimality equivalences**:
   * `faithStepSize`, `faithStepSize_pos`, `faithStepSize_fin2_one`: constant step size
     `δ = L⁻¹ = (EigMax(FFᵀ FF) + λ(1 - μ))⁻¹` (`δ = 2/3` when `FF = I₂, λ = 1, μ = 1/2`).
   * `faithOuterStep`, `faithOuterStep_eq_proxGradStep`, `faithOuterIter`, `faithOuterIter_zero`,
     `faithOuterIter_succ`, `faithOuterIter_mem_polytope`: outer proximal-gradient operator
     identified with `TauCeti.proxGradStep`, iterates `β^{(k)}`, and polytope feasibility.
   * `faithOuterStep_fixedPt_iff_eq_faithMinimizer`,
     `neg_smoothGrad_mem_subdifferential_iff_eq_faithMinimizer`,
     `faithOuterStep_fixedPt_tfae`: five-way optimality `List.TFAE` linking subdifferential
     stationarity, fixed-point equation, `TauCeti.gradMapping = 0`, global `faithExtendedObj`
     minimality, and `β = faithMinimizer`.
2. **Naive forward–backward–backward iteration (lines 490–532)**:
   * `naiveFBBStep`, `naiveFBBIter`, `naiveFBBIter_zero`, `naiveFBBIter_succ`: the splitting
     iteration `β^{(k+1)} = 𝒫_𝒞(S_{δ λ μ}(β^{(k)} - δ ∇f(β^{(k)})))`.
   * `norm_sub_step_smoothGrad_le`, `norm_naiveFBBStep_sub_le`,
     `existsUnique_fixedPt_naiveFBBStep`, `naiveFBBIter_converges`: strict Banach contraction
     with rate `1 - δ λ (1 - μ) ∈ [0, 1)` and linear convergence from any `β₀ ∈ ℝ^d` to a
     unique fixed point `β_FBB`.
   * `subdifferential_l1Reg_add_polytopeIndicator_eq`, `naiveFBB_fixedPt_tfae_of_proxCommute`,
     `naiveFBBFixedPt_eq_faithMinimizer_of_proxCommute`: Moreau–Rockafellar subdifferential
     decomposition `∂(g + ι_𝒞) = ∂g + ∂ι_𝒞`, the Section 3.1.3 optimality chain under
     , and convergence of `naiveFBBIter` to `faithMinimizer`.
3. **Suboptimality counterexample (lines 505–507)**:
   * `exists_naiveFBBFixedPt_ne_faithMinimizer`: explicit 2D instance where `naiveFBBIter`
     converges to a unique fixed point `β_FBB = (1/5, -2/5)^T ≠ 0 = β*` with strictly larger
     objective `50 < 1007/20`.

## Main declarations

* `Papers.arxiv_2210_06961.faithStepSize`, `Papers.arxiv_2210_06961.faithStepSize_pos`,
  `Papers.arxiv_2210_06961.faithStepSize_fin2_one`: constant step size `δ = L⁻¹`.
* `Papers.arxiv_2210_06961.faithOuterStep`,
  `Papers.arxiv_2210_06961.faithOuterStep_eq_proxGradStep`,
  `Papers.arxiv_2210_06961.faithOuterStep_fixedPt_iff_eq_faithMinimizer`,
  `Papers.arxiv_2210_06961.neg_smoothGrad_mem_subdifferential_iff_eq_faithMinimizer`,
  `Papers.arxiv_2210_06961.faithOuterStep_fixedPt_tfae`: outer proximal-gradient step and
  optimality `List.TFAE`.
* `Papers.arxiv_2210_06961.faithOuterIter`, `Papers.arxiv_2210_06961.faithOuterIter_zero`,
  `Papers.arxiv_2210_06961.faithOuterIter_succ`,
  `Papers.arxiv_2210_06961.faithOuterIter_mem_polytope`: exact outer iterates and feasibility.
* `Papers.arxiv_2210_06961.naiveFBBStep`, `Papers.arxiv_2210_06961.naiveFBBIter`,
  `Papers.arxiv_2210_06961.naiveFBBIter_zero`, `Papers.arxiv_2210_06961.naiveFBBIter_succ`,
  `Papers.arxiv_2210_06961.norm_sub_step_smoothGrad_le`,
  `Papers.arxiv_2210_06961.norm_naiveFBBStep_sub_le`,
  `Papers.arxiv_2210_06961.existsUnique_fixedPt_naiveFBBStep`,
  `Papers.arxiv_2210_06961.naiveFBBIter_converges`: contraction and convergence of naive FBB.
* `Papers.arxiv_2210_06961.subdifferential_l1Reg_add_polytopeIndicator_eq`,
  `Papers.arxiv_2210_06961.naiveFBB_fixedPt_tfae_of_proxCommute`,
  `Papers.arxiv_2210_06961.naiveFBBFixedPt_eq_faithMinimizer_of_proxCommute`,
  `Papers.arxiv_2210_06961.exists_naiveFBBFixedPt_ne_faithMinimizer`: conditional optimality
  under  and unconditional suboptimality counterexample.

## Source correspondence

Read against `FAITH_arXiv.tex` (`arXiv:2210.06961v1`):

* Section 3.1.3 (lines 485–536): `naiveFBBStep`, `naiveFBBIter`, `norm_sub_step_smoothGrad_le`,
  `norm_naiveFBBStep_sub_le`, `existsUnique_fixedPt_naiveFBBStep`, `naiveFBBIter_converges`,
  `exists_naiveFBBFixedPt_ne_faithMinimizer`, `faithOuterStep_eq_proxGradStep`,
  `faithOuterStep_fixedPt_iff_eq_faithMinimizer`,
  `neg_smoothGrad_mem_subdifferential_iff_eq_faithMinimizer`, `faithOuterStep_fixedPt_tfae`,
  `naiveFBB_fixedPt_tfae_of_proxCommute`, `naiveFBBFixedPt_eq_faithMinimizer_of_proxCommute`,
  `faithStepSize_fin2_one`.
*  (lines 573–585): `faithStepSize`, `faithOuterStep`,
  `faithOuterIter`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Set Topology
open PaperLib
open scoped Matrix NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2210_06961

/-! ### Outer Proximal-Gradient Solver and Section 3.1.3 Optimality Equivalences -/

/-- Constant step size `δ = L⁻¹ = (EigMax(FFᵀ FF) + λ(1 - μ))⁻¹` in Algorithm 1 (line 573). -/
noncomputable def faithStepSize {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ) (lam mu : ℝ) : ℝ :=
  (smoothLipschitz FF lam mu)⁻¹

/-- `faithStepSize FF lam mu > 0` when `λ > 0` and `μ < 1`. -/
theorem faithStepSize_pos {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : mu < 1) :
    0 < faithStepSize FF lam mu :=
  inv_pos.mpr (smoothLipschitz_pos FF hlam hmu)

/-- For `FF = I₂`, `λ = 1`, and `μ = 1/2`, the constant step size equals `δ = L⁻¹ = 2/3`
(`FAITH_arXiv.tex`, line 536). -/
theorem faithStepSize_fin2_one :
    faithStepSize (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (1 / 2) = 2 / 3 := by
  rw [faithStepSize, smoothLipschitz_fin2_one]
  norm_num

/-- Nonnegativity of the contraction factor `1 - δ λ (1 - μ)` for `λ > 0` and `μ < 1`. -/
private theorem faithContractionRate_nonneg {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : mu < 1) :
    0 ≤ 1 - faithStepSize FF lam mu * (lam * (1 - mu)) := by
  have hδ_pos : 0 < faithStepSize FF lam mu := faithStepSize_pos FF hlam hmu
  have hL_ge : lam * (1 - mu) ≤ smoothLipschitz FF lam mu := by
    rw [smoothLipschitz_def]
    linarith [maxEigenvalueGram_nonneg FF]
  have hmul : faithStepSize FF lam mu * (lam * (1 - mu)) ≤
      faithStepSize FF lam mu * smoothLipschitz FF lam mu :=
    mul_le_mul_of_nonneg_left hL_ge hδ_pos.le
  rw [faithStepSize, inv_mul_cancel₀ (smoothLipschitz_pos FF hlam hmu).ne'] at hmul
  exact sub_nonneg.mpr hmul

/-- Strict upper bound `1 - δ λ (1 - μ) < 1` for `λ > 0` and `μ < 1`. -/
private theorem faithContractionRate_lt_one {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : mu < 1) :
    1 - faithStepSize FF lam mu * (lam * (1 - mu)) < 1 := by
  have hpos : 0 < faithStepSize FF lam mu * (lam * (1 - mu)) :=
    mul_pos (faithStepSize_pos FF hlam hmu) (mul_pos hlam (sub_pos.mpr hmu))
  linarith

/-- Exact outer proximal-gradient step `β ↦ jointProx 𝒞 (δ λ μ) (β - δ ∇f(β))` of
Algorithm 1 (lines 577–585). -/
noncomputable def faithOuterStep {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
    (β : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let δ := faithStepSize FF lam mu
  have hτ : 0 ≤ δ * (lam * mu) :=
    mul_nonneg (faithStepSize_pos FF hlam hmu1).le (mul_nonneg hlam.le hmu0)
  jointProx (constraintPolytope FF θ_g W)
    (nonempty_constraintPolytope FF hθ hW)
    (isClosed_constraintPolytope FF θ_g W)
    (convex_constraintPolytope FF θ_g W)
    hτ (β - δ • smoothGrad FF Θ lam mu β)

/-- Identification of `faithOuterStep` with `TauCeti.proxGradStep` applied to `smoothGrad` and
`l1Reg + polytopeIndicator` with step size `δ = faithStepSize FF lam mu`. -/
theorem faithOuterStep_eq_proxGradStep {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
    (β : EuclideanSpace ℝ (Fin d)) :
    faithOuterStep FF Θ hlam hmu0 hmu1 hθ hW β =
      TauCeti.proxGradStep (smoothGrad FF Θ lam mu)
        (fun z => ((l1Reg lam mu z : ℝ) : EReal) +
          polytopeIndicator (constraintPolytope FF θ_g W) z)
        ⟨faithStepSize FF lam mu, (faithStepSize_pos FF hlam hmu1).le⟩ β := by
  have hpg := TauCeti.proxGradStep_def (smoothGrad FF Θ lam mu)
    (fun z => ((l1Reg lam mu z : ℝ) : EReal) +
      polytopeIndicator (constraintPolytope FF θ_g W) z)
    ⟨faithStepSize FF lam mu, (faithStepSize_pos FF hlam hmu1).le⟩ β
  exact (proximalMap_l1Reg_add_polytopeIndicator_eq_jointProx
    (nonempty_constraintPolytope FF hθ hW)
    (isClosed_constraintPolytope FF θ_g W)
    (convex_constraintPolytope FF θ_g W)
    hlam.le hmu0 (faithStepSize_pos FF hlam hmu1)
    (β - faithStepSize FF lam mu • smoothGrad FF Θ lam mu β)).symm.trans hpg.symm

/-- Fixed-point optimality equivalence (Section 3.1.3, lines 518–521): `β` is a fixed point of
`faithOuterStep` if and only if `β = faithMinimizer`. -/
theorem faithOuterStep_fixedPt_iff_eq_faithMinimizer {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
    (β : EuclideanSpace ℝ (Fin d)) :
    faithOuterStep FF Θ hlam hmu0 hmu1 hθ hW β = β ↔
      β = faithMinimizer FF Θ hlam hmu0 hmu1 hθ hW := by
  rw [faithOuterStep_eq_proxGradStep]
  have hγ : (0 : ℝ≥0) < ⟨faithStepSize FF lam mu, (faithStepSize_pos FF hlam hmu1).le⟩ :=
    Subtype.mk_lt_mk.mpr (faithStepSize_pos FF hlam hmu1)
  rw [TauCeti.proxGradStep_eq_self_iff_forall_erealCompositeObj_le
    (isProper_l1Reg_add_polytopeIndicator (nonempty_constraintPolytope FF hθ hW) lam mu)
    (lowerSemicontinuous_l1Reg_add_polytopeIndicator (isClosed_constraintPolytope FF θ_g W) lam mu)
    (convex_epigraph_l1Reg_add_polytopeIndicator
      (convex_constraintPolytope FF θ_g W) hlam.le hmu0)
    hγ (convexOn_smoothObj FF Θ hlam.le hmu1.le) (hasFDerivAt_smoothObj FF Θ lam mu) β]
  have huniq := existsUnique_minimizer_faithExtendedObj FF Θ hlam hmu0 hmu1 hθ hW
  constructor
  · intro hmin
    have h1 : β = huniq.choose := huniq.choose_spec.2 β hmin
    have h2 : faithMinimizer FF Θ hlam hmu0 hmu1 hθ hW = huniq.choose :=
      huniq.choose_spec.2 _ (faithMinimizer_isMinOn_extendedObj FF Θ hlam hmu0 hmu1 hθ hW)
    exact h1.trans h2.symm
  · rintro rfl
    exact faithMinimizer_isMinOn_extendedObj FF Θ hlam hmu0 hmu1 hθ hW

/-- Subdifferential optimality equivalence (Section 3.1.3, lines 516–521):
`-∇f(β) ∈ ∂(g + ι_𝒞)(β)` if and only if `β = faithMinimizer`. -/
theorem neg_smoothGrad_mem_subdifferential_iff_eq_faithMinimizer {M d : ℕ}
    (FF : Matrix (Fin M) (Fin d) ℝ) (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
    (β : EuclideanSpace ℝ (Fin d)) :
    -smoothGrad FF Θ lam mu β ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun z => ((l1Reg lam mu z : ℝ) : EReal) +
            polytopeIndicator (constraintPolytope FF θ_g W) z) β ↔
      β = faithMinimizer FF Θ hlam hmu0 hmu1 hθ hW := by
  have hγ : (0 : ℝ≥0) < ⟨faithStepSize FF lam mu, (faithStepSize_pos FF hlam hmu1).le⟩ :=
    Subtype.mk_lt_mk.mpr (faithStepSize_pos FF hlam hmu1)
  rw [← TauCeti.proxGradStep_eq_self_iff_neg_mem_subdifferential (smoothGrad FF Θ lam mu)
    (isProper_l1Reg_add_polytopeIndicator (nonempty_constraintPolytope FF hθ hW) lam mu)
    (lowerSemicontinuous_l1Reg_add_polytopeIndicator (isClosed_constraintPolytope FF θ_g W) lam mu)
    (convex_epigraph_l1Reg_add_polytopeIndicator
      (convex_constraintPolytope FF θ_g W) hlam.le hmu0)
    hγ β, ← faithOuterStep_eq_proxGradStep]
  exact faithOuterStep_fixedPt_iff_eq_faithMinimizer FF Θ hlam hmu0 hmu1 hθ hW β

/-- Five-way Section 3.1.3 optimality equivalence (`List.TFAE`) linking subdifferential inclusion
`-∇f(β) ∈ ∂(g + ι_𝒞)(β)`, fixed point of `faithOuterStep`, vanishing of `TauCeti.gradMapping`,
global minimality of `faithExtendedObj`, and `β = faithMinimizer`. -/
theorem faithOuterStep_fixedPt_tfae {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
    (β : EuclideanSpace ℝ (Fin d)) :
    List.TFAE [
      -smoothGrad FF Θ lam mu β ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun z => ((l1Reg lam mu z : ℝ) : EReal) +
            polytopeIndicator (constraintPolytope FF θ_g W) z) β,
      faithOuterStep FF Θ hlam hmu0 hmu1 hθ hW β = β,
      TauCeti.gradMapping (smoothGrad FF Θ lam mu)
        (fun z => ((l1Reg lam mu z : ℝ) : EReal) +
          polytopeIndicator (constraintPolytope FF θ_g W) z)
        ⟨faithStepSize FF lam mu, (faithStepSize_pos FF hlam hmu1).le⟩ β = 0,
      ∀ z : EuclideanSpace ℝ (Fin d),
        faithExtendedObj FF Θ lam mu θ_g W β ≤ faithExtendedObj FF Θ lam mu θ_g W z,
      β = faithMinimizer FF Θ hlam hmu0 hmu1 hθ hW] := by
  have hγ : (0 : ℝ≥0) < ⟨faithStepSize FF lam mu, (faithStepSize_pos FF hlam hmu1).le⟩ :=
    Subtype.mk_lt_mk.mpr (faithStepSize_pos FF hlam hmu1)
  have htfae := TauCeti.proxGradStep_fixedPoint_tfae
    (isProper_l1Reg_add_polytopeIndicator (nonempty_constraintPolytope FF hθ hW) lam mu)
    (lowerSemicontinuous_l1Reg_add_polytopeIndicator (isClosed_constraintPolytope FF θ_g W) lam mu)
    (convex_epigraph_l1Reg_add_polytopeIndicator
      (convex_constraintPolytope FF θ_g W) hlam.le hmu0)
    hγ (convexOn_smoothObj FF Θ hlam.le hmu1.le) (hasFDerivAt_smoothObj FF Θ lam mu) β
  tfae_have 2 ↔ 3 := by
    rw [faithOuterStep_eq_proxGradStep]
    exact htfae.out 1 2
  tfae_have 2 ↔ 1 := by
    rw [faithOuterStep_eq_proxGradStep]
    exact htfae.out 1 3
  tfae_have 2 ↔ 4 := by
    rw [faithOuterStep_eq_proxGradStep]
    simpa only [faithExtendedObj_def] using htfae.out 1 4
  tfae_have 2 ↔ 5 :=
    faithOuterStep_fixedPt_iff_eq_faithMinimizer FF Θ hlam hmu0 hmu1 hθ hW β
  tfae_finish

/-- Sequence of outer weight vectors `β^{(k)}` generated by Algorithm 1 starting from
`β^{(0)} = 0` (line 574). -/
noncomputable def faithOuterIter {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | k + 1 => faithOuterStep FF Θ hlam hmu0 hmu1 hθ hW
      (faithOuterIter FF Θ hlam hmu0 hmu1 hθ hW k)

/-- At `k = 0`, `faithOuterIter` equals `0`. -/
@[simp]
theorem faithOuterIter_zero {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) :
    faithOuterIter FF Θ hlam hmu0 hmu1 hθ hW 0 = 0 := rfl

/-- Step recurrence for `faithOuterIter`. -/
@[simp]
theorem faithOuterIter_succ {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) (k : ℕ) :
    faithOuterIter FF Θ hlam hmu0 hmu1 hθ hW (k + 1) =
      faithOuterStep FF Θ hlam hmu0 hmu1 hθ hW
        (faithOuterIter FF Θ hlam hmu0 hmu1 hθ hW k) := rfl

/-- Every iterate `β^{(k)}` produced by Algorithm 1 belongs to the feasible polytope `𝒞`. -/
theorem faithOuterIter_mem_polytope {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) (k : ℕ) :
    faithOuterIter FF Θ hlam hmu0 hmu1 hθ hW k ∈ constraintPolytope FF θ_g W := by
  cases k with
  | zero => exact zero_mem_constraintPolytope FF hθ hW
  | succ k =>
    exact jointProx_mem (nonempty_constraintPolytope FF hθ hW)
      (isClosed_constraintPolytope FF θ_g W) (convex_constraintPolytope FF θ_g W)
      (mul_nonneg (faithStepSize_pos FF hlam hmu1).le (mul_nonneg hlam.le hmu0)) _

/-! ### Naive Forward-Backward-Backward Iteration (Section 3.1.3) -/

/-- Naive forward-backward-backward step
`β ↦ 𝒫_𝒞(S_{δ λ μ}(β - δ ∇f(β)))` (`FAITH_arXiv.tex`, lines 495–503). -/
noncomputable def naiveFBBStep {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (_hlam : 0 < lam) (_hmu0 : 0 ≤ mu) (_hmu1 : mu < 1) (_hθ : 0 ≤ θ_g) (_hW : θ_g ≤ W)
    (β : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Optimization.convexProj (constraintPolytope FF θ_g W)
    (softThresholdVec (faithStepSize FF lam mu * (lam * mu))
      (β - faithStepSize FF lam mu • smoothGrad FF Θ lam mu β))

/-- Sequence of iterates `β^{(k)}` generated by the naive forward-backward-backward scheme
starting from an arbitrary initial point `β₀ : EuclideanSpace ℝ (Fin d)` (lines 493–503). -/
noncomputable def naiveFBBIter {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
    (β₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => β₀
  | k + 1 => naiveFBBStep FF Θ hlam hmu0 hmu1 hθ hW
      (naiveFBBIter FF Θ hlam hmu0 hmu1 hθ hW β₀ k)

/-- At `k = 0`, `naiveFBBIter` equals `β₀`. -/
@[simp]
theorem naiveFBBIter_zero {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
    (β₀ : EuclideanSpace ℝ (Fin d)) :
    naiveFBBIter FF Θ hlam hmu0 hmu1 hθ hW β₀ 0 = β₀ := rfl

/-- Step recurrence for `naiveFBBIter`. -/
@[simp]
theorem naiveFBBIter_succ {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
    (β₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    naiveFBBIter FF Θ hlam hmu0 hmu1 hθ hW β₀ (k + 1) =
      naiveFBBStep FF Θ hlam hmu0 hmu1 hθ hW
        (naiveFBBIter FF Θ hlam hmu0 hmu1 hθ hW β₀ k) := rfl

/-- Contraction of the forward gradient step `x ↦ x - δ ∇f(x)` with modulus
`1 - δ λ (1 - μ)` when `δ = (EigMax(FFᵀ FF) + λ(1 - μ))⁻¹`. -/
theorem norm_sub_step_smoothGrad_le {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu : ℝ} (hlam : 0 < lam) (hmu : mu < 1)
    (x y : EuclideanSpace ℝ (Fin d)) :
    let δ := faithStepSize FF lam mu
    ‖(x - δ • smoothGrad FF Θ lam mu x) - (y - δ • smoothGrad FF Θ lam mu y)‖ ≤
      (1 - δ * (lam * (1 - mu))) * ‖x - y‖ := by
  intro δ
  set σ := lam * (1 - mu)
  set v := x - y
  have hδ_pos : 0 < δ := faithStepSize_pos FF hlam hmu
  have hq0 : 0 ≤ 1 - δ * σ := faithContractionRate_nonneg FF hlam hmu
  have hgrad_diff : smoothGrad FF Θ lam mu x - smoothGrad FF Θ lam mu y =
      matVecMul (FFᵀ * FF) v + σ • v := by
    simp only [smoothGrad_def, v, σ]
    rw [matVecMul_mul, matVecMul_sub, matVecMul_sub, matVecMul_sub, matVecMul_sub, smul_sub]
    abel
  have hstep_diff : (x - δ • smoothGrad FF Θ lam mu x) - (y - δ • smoothGrad FF Θ lam mu y) =
      v - δ • (matVecMul (FFᵀ * FF) v + σ • v) := by
    rw [← hgrad_diff]
    simp only [v]
    rw [smul_sub]
    abel
  rw [hstep_diff]
  by_cases hd : 0 < d
  · set hH := isHermitian_gram FF
    set b := hH.eigenvectorBasis
    have hv_expand : v = ∑ j : Fin d, ⟪b j, v⟫ • b j := by
      simpa [b.repr_apply_apply] using (b.sum_repr v).symm
    have hGv : matVecMul (FFᵀ * FF) v =
        ∑ j : Fin d, (hH.eigenvalues j * ⟪b j, v⟫) • b j := by
      conv_lhs => rw [hv_expand]
      have hlin : ∀ s : Finset (Fin d),
          matVecMul (FFᵀ * FF) (∑ j ∈ s, ⟪b j, v⟫ • b j) =
            ∑ j ∈ s, ⟪b j, v⟫ • matVecMul (FFᵀ * FF) (b j) := fun s =>
        s.induction_on (by simp) fun a s ha ih => by
          rw [Finset.sum_insert ha, Finset.sum_insert ha, matVecMul_add, matVecMul_smul, ih]
      rw [hlin]
      refine Finset.sum_congr rfl fun j _ => ?_
      have heig : matVecMul (FFᵀ * FF) (b j) = (hH.eigenvalues j) • b j := by
        ext i
        rw [matVecMul_def]
        simpa using congr_fun (hH.mulVec_eigenvectorBasis j) i
      rw [heig, smul_smul, mul_comm]
    have hw_expand : v - δ • (matVecMul (FFᵀ * FF) v + σ • v) =
        ∑ j : Fin d, ((1 - δ * (hH.eigenvalues j + σ)) * ⟪b j, v⟫) • b j := by
      have hterm1 : δ • matVecMul (FFᵀ * FF) v =
          ∑ j : Fin d, (δ * hH.eigenvalues j * ⟪b j, v⟫) • b j := by
        rw [hGv, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, mul_assoc]
      have hterm2 : (δ * σ) • v = ∑ j : Fin d, (δ * σ * ⟪b j, v⟫) • b j := by
        conv_lhs => rw [hv_expand]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, mul_assoc]
      calc
        v - δ • (matVecMul (FFᵀ * FF) v + σ • v)
            = v - (δ • matVecMul (FFᵀ * FF) v + (δ * σ) • v) := by
              rw [smul_add, smul_smul]
        _ = (∑ j : Fin d, ⟪b j, v⟫ • b j) -
              ((∑ j : Fin d, (δ * hH.eigenvalues j * ⟪b j, v⟫) • b j) +
                ∑ j : Fin d, (δ * σ * ⟪b j, v⟫) • b j) := by
              conv_lhs => arg 1; rw [hv_expand]
              rw [hterm1, hterm2]
        _ = ∑ j : Fin d, ((1 - δ * (hH.eigenvalues j + σ)) * ⟪b j, v⟫) • b j := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← add_smul, ← sub_smul]
              congr 1
              ring
    have hnorm_w : ‖v - δ • (matVecMul (FFᵀ * FF) v + σ • v)‖ ^ 2 =
        ∑ j : Fin d, ((1 - δ * (hH.eigenvalues j + σ)) * ⟪b j, v⟫) ^ 2 := by
      rw [← b.repr.norm_map _, hw_expand, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]
      simp [b.repr_self, Pi.single_apply, Real.norm_eq_abs, mul_pow, sq_abs]
    have hnorm_v : ‖v‖ ^ 2 = ∑ j : Fin d, ⟪b j, v⟫ ^ 2 := by
      rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    have hsq_le : ‖v - δ • (matVecMul (FFᵀ * FF) v + σ • v)‖ ^ 2 ≤
        ((1 - δ * σ) * ‖v‖) ^ 2 := by
      rw [hnorm_w, mul_pow, hnorm_v, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have heig_nonneg : 0 ≤ hH.eigenvalues j := eigenvalue_gram_nonneg FF j
      have heig_le : hH.eigenvalues j ≤ maxEigenvalueGram FF :=
        eigenvalue_le_maxEigenvalueGram FF j
      have hδL : δ * (maxEigenvalueGram FF + σ) = 1 := by
        dsimp only [δ, faithStepSize, σ]
        rw [← smoothLipschitz_def]
        exact inv_mul_cancel₀ (smoothLipschitz_pos FF hlam hmu).ne'
      have hcoeff0 : 0 ≤ 1 - δ * (hH.eigenvalues j + σ) := by
        have hmul : δ * (hH.eigenvalues j + σ) ≤ δ * (maxEigenvalueGram FF + σ) :=
          mul_le_mul_of_nonneg_left (add_le_add_left heig_le σ) hδ_pos.le
        linarith
      have hcoeff1 : 1 - δ * (hH.eigenvalues j + σ) ≤ 1 - δ * σ := by
        have hmul : δ * σ ≤ δ * (hH.eigenvalues j + σ) :=
          mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
        linarith
      have hcoeff_sq : (1 - δ * (hH.eigenvalues j + σ)) ^ 2 ≤ (1 - δ * σ) ^ 2 := by
        nlinarith
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hcoeff_sq (sq_nonneg _)
    nlinarith [norm_nonneg (v - δ • (matVecMul (FFᵀ * FF) v + σ • v)),
      mul_nonneg hq0 (norm_nonneg v)]
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    have hv0 : v = 0 := Subsingleton.elim v 0
    simp [hv0]

/-- Strict Banach contraction property of `naiveFBBStep` with factor
`1 - δ λ (1 - μ) ∈ [0, 1)`. -/
theorem norm_naiveFBBStep_sub_le {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
    (x y : EuclideanSpace ℝ (Fin d)) :
    let δ := faithStepSize FF lam mu
    ‖naiveFBBStep FF Θ hlam hmu0 hmu1 hθ hW x -
        naiveFBBStep FF Θ hlam hmu0 hmu1 hθ hW y‖ ≤
      (1 - δ * (lam * (1 - mu))) * ‖x - y‖ := by
  intro δ
  dsimp only [naiveFBBStep]
  have hτ : 0 ≤ δ * (lam * mu) :=
    mul_nonneg (faithStepSize_pos FF hlam hmu1).le (mul_nonneg hlam.le hmu0)
  calc
    ‖Optimization.convexProj (constraintPolytope FF θ_g W)
          (softThresholdVec (δ * (lam * mu)) (x - δ • smoothGrad FF Θ lam mu x)) -
        Optimization.convexProj (constraintPolytope FF θ_g W)
          (softThresholdVec (δ * (lam * mu)) (y - δ • smoothGrad FF Θ lam mu y))‖
        ≤ ‖softThresholdVec (δ * (lam * mu)) (x - δ • smoothGrad FF Θ lam mu x) -
            softThresholdVec (δ * (lam * mu)) (y - δ • smoothGrad FF Θ lam mu y)‖ :=
          norm_convexProj_sub_le (nonempty_constraintPolytope FF hθ hW)
            (isClosed_constraintPolytope FF θ_g W) (convex_constraintPolytope FF θ_g W) _ _
    _ ≤ ‖(x - δ • smoothGrad FF Θ lam mu x) - (y - δ • smoothGrad FF Θ lam mu y)‖ :=
          EuclideanSpace.norm_softThreshold_sub_le hτ _ _
    _ ≤ (1 - δ * (lam * (1 - mu))) * ‖x - y‖ :=
          norm_sub_step_smoothGrad_le FF Θ hlam hmu1 x y

/-- Existence and uniqueness of a fixed point `β_FBB` of `naiveFBBStep` via the Banach
contraction mapping principle (`FAITH_arXiv.tex`, line 505). -/
theorem existsUnique_fixedPt_naiveFBBStep {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) :
    ∃! βFBB : EuclideanSpace ℝ (Fin d),
      naiveFBBStep FF Θ hlam hmu0 hmu1 hθ hW βFBB = βFBB := by
  let K : ℝ≥0 := ⟨1 - faithStepSize FF lam mu * (lam * (1 - mu)),
    faithContractionRate_nonneg FF hlam hmu1⟩
  have hK : K < 1 := Subtype.mk_lt_mk.mpr (faithContractionRate_lt_one FF hlam hmu1)
  have hLip : LipschitzWith K (naiveFBBStep FF Θ hlam hmu0 hmu1 hθ hW) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm]
      change ‖naiveFBBStep FF Θ hlam hmu0 hmu1 hθ hW x -
          naiveFBBStep FF Θ hlam hmu0 hmu1 hθ hW y‖ ≤
        (1 - faithStepSize FF lam mu * (lam * (1 - mu))) * ‖x - y‖
      exact norm_naiveFBBStep_sub_le FF Θ hlam hmu0 hmu1 hθ hW x y
  have hc : ContractingWith K (naiveFBBStep FF Θ hlam hmu0 hmu1 hθ hW) := ⟨hK, hLip⟩
  exact ⟨hc.fixedPoint, hc.fixedPoint_isFixedPt, fun y hy => hc.fixedPoint_unique hy⟩

/-- Linear convergence of `naiveFBBIter` from any initial vector `β₀ ∈ ℝ^d` to the unique fixed
point `β_FBB` of `naiveFBBStep` (`FAITH_arXiv.tex`, lines 505–507). -/
theorem naiveFBBIter_converges {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
    (β₀ : EuclideanSpace ℝ (Fin d)) :
    let δ := faithStepSize FF lam mu
    let σ := lam * (1 - mu)
    ∃! βFBB : EuclideanSpace ℝ (Fin d),
      naiveFBBStep FF Θ hlam hmu0 hmu1 hθ hW βFBB = βFBB ∧
      (∀ k : ℕ,
        ‖naiveFBBIter FF Θ hlam hmu0 hmu1 hθ hW β₀ k - βFBB‖ ≤
          (1 - δ * σ) ^ k * ‖β₀ - βFBB‖) ∧
      Tendsto (naiveFBBIter FF Θ hlam hmu0 hmu1 hθ hW β₀) atTop (𝓝 βFBB) := by
  intro δ σ
  obtain ⟨βFBB, hfix, huniq⟩ :=
    existsUnique_fixedPt_naiveFBBStep FF Θ hlam hmu0 hmu1 hθ hW
  have hq0 : 0 ≤ 1 - δ * σ := faithContractionRate_nonneg FF hlam hmu1
  have hq1 : 1 - δ * σ < 1 := faithContractionRate_lt_one FF hlam hmu1
  have hrate : ∀ k : ℕ,
      ‖naiveFBBIter FF Θ hlam hmu0 hmu1 hθ hW β₀ k - βFBB‖ ≤
        (1 - δ * σ) ^ k * ‖β₀ - βFBB‖ := by
    intro k
    induction k with
    | zero => simp [naiveFBBIter_zero]
    | succ k ih =>
      rw [naiveFBBIter_succ]
      calc
        ‖naiveFBBStep FF Θ hlam hmu0 hmu1 hθ hW
              (naiveFBBIter FF Θ hlam hmu0 hmu1 hθ hW β₀ k) - βFBB‖
            = ‖naiveFBBStep FF Θ hlam hmu0 hmu1 hθ hW
                  (naiveFBBIter FF Θ hlam hmu0 hmu1 hθ hW β₀ k) -
                naiveFBBStep FF Θ hlam hmu0 hmu1 hθ hW βFBB‖ := by rw [hfix]
        _ ≤ (1 - δ * σ) * ‖naiveFBBIter FF Θ hlam hmu0 hmu1 hθ hW β₀ k - βFBB‖ :=
          norm_naiveFBBStep_sub_le FF Θ hlam hmu0 hmu1 hθ hW _ βFBB
        _ ≤ (1 - δ * σ) * ((1 - δ * σ) ^ k * ‖β₀ - βFBB‖) :=
          mul_le_mul_of_nonneg_left ih hq0
        _ = (1 - δ * σ) ^ (k + 1) * ‖β₀ - βFBB‖ := by ring
  have htend : Tendsto (naiveFBBIter FF Θ hlam hmu0 hmu1 hθ hW β₀) atTop (𝓝 βFBB) := by
    have hgeom : Tendsto (fun k : ℕ => (1 - δ * σ) ^ k * ‖β₀ - βFBB‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ‖β₀ - βFBB‖
    have hnorm0 : Tendsto
        (fun k : ℕ => ‖naiveFBBIter FF Θ hlam hmu0 hmu1 hθ hW β₀ k - βFBB‖)
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
        (fun _ => norm_nonneg _) hrate
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm0
  exact ⟨βFBB, ⟨hfix, hrate, htend⟩, fun y ⟨hy_fix, _⟩ => huniq y hy_fix⟩

/-- Moreau–Rockafellar subdifferential sum rule for `g + ι_𝒞`:
`∂(l1Reg + polytopeIndicator)(β) = ∂l1Reg(β) + ∂polytopeIndicator(β)`. -/
theorem subdifferential_l1Reg_add_polytopeIndicator_eq {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    {lam mu θ_g W : ℝ} (hlam : 0 ≤ lam) (hmu0 : 0 ≤ mu) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
    (β : EuclideanSpace ℝ (Fin d)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z => ((l1Reg lam mu z : ℝ) : EReal) +
          polytopeIndicator (constraintPolytope FF θ_g W) z) β =
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun z => ((l1Reg lam mu z : ℝ) : EReal)) β +
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
          (polytopeIndicator (constraintPolytope FF θ_g W)) β := by
  let gE : EuclideanSpace ℝ (Fin d) → EReal := fun z => ((l1Reg lam mu z : ℝ) : EReal)
  let indE : EuclideanSpace ℝ (Fin d) → EReal :=
    polytopeIndicator (constraintPolytope FF θ_g W)
  have hg_cont : Continuous (l1Reg (d := d) lam mu) := by
    change Continuous fun z : EuclideanSpace ℝ (Fin d) =>
      (lam * mu) * ∑ i : Fin d, |z i|
    fun_prop
  have hqual : ∃ x₀ : EuclideanSpace ℝ (Fin d),
      indE x₀ ≠ ⊤ ∧ gE x₀ ≠ ⊤ ∧ ∃ M₀ : ℝ, ∀ᶠ w in 𝓝 x₀, gE w ≤ (M₀ : EReal) := by
    refine ⟨0, ?_, EReal.coe_ne_top _, l1Reg lam mu (0 : EuclideanSpace ℝ (Fin d)) + 1, ?_⟩
    · simp [indE, zero_mem_constraintPolytope FF hθ hW]
    · have hnhds : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin d)),
          l1Reg lam mu w < l1Reg lam mu (0 : EuclideanSpace ℝ (Fin d)) + 1 :=
        hg_cont.continuousAt.eventually (isOpen_Iio.mem_nhds (lt_add_one _))
      exact hnhds.mono fun w hw => EReal.coe_le_coe_iff.2 hw.le
  have hsum := TauCeti.subdifferential_innerₗ_add_eq
    (convex_epigraph_polytopeIndicator (convex_constraintPolytope FF θ_g W))
    (convex_epigraph_l1Reg_ereal hlam hmu0)
    (polytopeIndicator_ne_bot _) (fun z => EReal.coe_ne_bot _) hqual β
  have hfn : indE + gE = fun z => gE z + indE z := funext fun z => add_comm _ _
  have hset : TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) indE β +
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) gE β =
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) gE β +
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) indE β := by
    ext v
    simp only [Set.mem_add]
    exact ⟨fun ⟨a, ha, b, hb, h⟩ => ⟨b, hb, a, ha, by rw [add_comm, h]⟩,
      fun ⟨a, ha, b, hb, h⟩ => ⟨b, hb, a, ha, by rw [add_comm, h]⟩⟩
  rw [← hfn, hsum, hset]

/-- Conditional Section 3.1.3 optimality equivalences (`FAITH_arXiv.tex`, lines 515–530):
whenever `prox_{δ(g + ι_𝒞)} = prox_{δ ι_𝒞} ∘ prox_{δ g}`, the
following are equivalent for every `β : EuclideanSpace ℝ (Fin d)`:
1. `0 ∈ ∇f(β) + ∂g(β) + ∂ι_𝒞(β)`
2. `β = prox_{δ ι_𝒞 + δ g}(β - δ ∇f(β))`
3. `β = (prox_{δ ι_𝒞} ∘ prox_{δ g})(β - δ ∇f(β))`
4. `β = 𝒫_𝒞(S_{δ λ μ}(β - δ ∇f(β)))` (`naiveFBBStep ... β = β`)
5. `faithOuterStep ... β = β`
6. `β = faithMinimizer`. -/
theorem naiveFBB_fixedPt_tfae_of_proxCommute {M d : ℕ}
    (FF : Matrix (Fin M) (Fin d) ℝ) (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
    (hcomm : ∀ x : EuclideanSpace ℝ (Fin d),
      jointProx (constraintPolytope FF θ_g W)
        (nonempty_constraintPolytope FF hθ hW)
        (isClosed_constraintPolytope FF θ_g W)
        (convex_constraintPolytope FF θ_g W)
        (mul_nonneg (faithStepSize_pos FF hlam hmu1).le (mul_nonneg hlam.le hmu0)) x =
      Optimization.convexProj (constraintPolytope FF θ_g W)
        (softThresholdVec (faithStepSize FF lam mu * (lam * mu)) x))
    (β : EuclideanSpace ℝ (Fin d)) :
    let δ : ℝ≥0 := ⟨faithStepSize FF lam mu, (faithStepSize_pos FF hlam hmu1).le⟩
    List.TFAE [
      0 ∈ ({smoothGrad FF Θ lam mu β} : Set (EuclideanSpace ℝ (Fin d))) +
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
            (fun z => ((l1Reg lam mu z : ℝ) : EReal)) β +
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
            (polytopeIndicator (constraintPolytope FF θ_g W)) β),
      β = TauCeti.proximalMap
        (fun z => ((l1Reg lam mu z : ℝ) : EReal) +
          polytopeIndicator (constraintPolytope FF θ_g W) z)
        δ (β - (δ : ℝ) • smoothGrad FF Θ lam mu β),
      β = TauCeti.proximalMap (polytopeIndicator (constraintPolytope FF θ_g W)) δ
        (TauCeti.proximalMap (fun z => ((l1Reg lam mu z : ℝ) : EReal)) δ
          (β - (δ : ℝ) • smoothGrad FF Θ lam mu β)),
      naiveFBBStep FF Θ hlam hmu0 hmu1 hθ hW β = β,
      faithOuterStep FF Θ hlam hmu0 hmu1 hθ hW β = β,
      β = faithMinimizer FF Θ hlam hmu0 hmu1 hθ hW] := by
  intro δ
  have hδ : 0 < δ := Subtype.mk_lt_mk.mpr (faithStepSize_pos FF hlam hmu1)
  have hne := nonempty_constraintPolytope FF hθ hW
  have hcl := isClosed_constraintPolytope FF θ_g W
  have hconv := convex_constraintPolytope FF θ_g W
  have h_sum_sub :
      (0 ∈ ({smoothGrad FF Θ lam mu β} : Set (EuclideanSpace ℝ (Fin d))) +
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
            (fun z => ((l1Reg lam mu z : ℝ) : EReal)) β +
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
            (polytopeIndicator (constraintPolytope FF θ_g W)) β)) ↔
      (-smoothGrad FF Θ lam mu β ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun z => ((l1Reg lam mu z : ℝ) : EReal) +
            polytopeIndicator (constraintPolytope FF θ_g W) z) β) := by
    rw [subdifferential_l1Reg_add_polytopeIndicator_eq FF hlam.le hmu0 hθ hW β]
    simp only [Set.mem_add, Set.mem_singleton_iff, exists_eq_left]
    refine ⟨fun ⟨v, hv, h0⟩ => ?_, fun hv => ⟨-smoothGrad FF Θ lam mu β, hv, add_neg_cancel _⟩⟩
    have hv_eq : v = -smoothGrad FF Θ lam mu β := by
      rw [← zero_sub (smoothGrad FF Θ lam mu β), ← h0]
      abel
    rwa [hv_eq] at hv
  have h25 :
      (β = TauCeti.proximalMap
        (fun z => ((l1Reg lam mu z : ℝ) : EReal) +
          polytopeIndicator (constraintPolytope FF θ_g W) z)
        δ (β - (δ : ℝ) • smoothGrad FF Θ lam mu β)) ↔
      (faithOuterStep FF Θ hlam hmu0 hmu1 hθ hW β = β) := by
    have hpg := TauCeti.proxGradStep_def (smoothGrad FF Θ lam mu)
      (fun z => ((l1Reg lam mu z : ℝ) : EReal) +
        polytopeIndicator (constraintPolytope FF θ_g W) z) δ β
    rw [faithOuterStep_eq_proxGradStep]
    change _ ↔ TauCeti.proxGradStep _ _ δ β = β
    rw [hpg, eq_comm]
  have h34 :
      (β = TauCeti.proximalMap (polytopeIndicator (constraintPolytope FF θ_g W)) δ
        (TauCeti.proximalMap (fun z => ((l1Reg lam mu z : ℝ) : EReal)) δ
          (β - (δ : ℝ) • smoothGrad FF Θ lam mu β))) ↔
      (naiveFBBStep FF Θ hlam hmu0 hmu1 hθ hW β = β) := by
    rw [proximalMap_polytopeIndicator_eq_convexProj hne hcl hconv hδ,
      proximalMap_l1Reg_eq_softThresholdVec hlam.le hmu0 hδ]
    dsimp only [naiveFBBStep]
    exact eq_comm
  have h45 : (naiveFBBStep FF Θ hlam hmu0 hmu1 hθ hW β = β) ↔
      (faithOuterStep FF Θ hlam hmu0 hmu1 hθ hW β = β) := by
    have hstep : naiveFBBStep FF Θ hlam hmu0 hmu1 hθ hW β =
        faithOuterStep FF Θ hlam hmu0 hmu1 hθ hW β :=
      (hcomm (β - faithStepSize FF lam mu • smoothGrad FF Θ lam mu β)).symm
    rw [hstep]
  tfae_have 1 ↔ 5 := h_sum_sub.trans
    ((faithOuterStep_fixedPt_tfae FF Θ hlam hmu0 hmu1 hθ hW β).out 1 2)
  tfae_have 2 ↔ 5 := h25
  tfae_have 3 ↔ 4 := h34
  tfae_have 4 ↔ 5 := h45
  tfae_have 5 ↔ 6 := faithOuterStep_fixedPt_iff_eq_faithMinimizer FF Θ hlam hmu0 hmu1 hθ hW β
  tfae_finish

/-- Conditional optimality of the naive forward-backward-backward scheme (Section 3.1.3,
lines 509–532): whenever `prox_{δ(g + ι_𝒞)} = prox_{δ ι_𝒞} ∘ prox_{δ g}`, `naiveFBBStep =
faithOuterStep`, the unique fixed point of
`naiveFBBStep` equals `faithMinimizer`, and `naiveFBBIter` converges to `faithMinimizer` from
every starting point `β₀`. -/
theorem naiveFBBFixedPt_eq_faithMinimizer_of_proxCommute {M d : ℕ}
    (FF : Matrix (Fin M) (Fin d) ℝ) (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
    (hcomm : ∀ x : EuclideanSpace ℝ (Fin d),
      jointProx (constraintPolytope FF θ_g W)
        (nonempty_constraintPolytope FF hθ hW)
        (isClosed_constraintPolytope FF θ_g W)
        (convex_constraintPolytope FF θ_g W)
        (mul_nonneg (faithStepSize_pos FF hlam hmu1).le (mul_nonneg hlam.le hmu0)) x =
      Optimization.convexProj (constraintPolytope FF θ_g W)
        (softThresholdVec (faithStepSize FF lam mu * (lam * mu)) x)) :
    naiveFBBStep FF Θ hlam hmu0 hmu1 hθ hW = faithOuterStep FF Θ hlam hmu0 hmu1 hθ hW ∧
      (∀ βFBB : EuclideanSpace ℝ (Fin d),
        naiveFBBStep FF Θ hlam hmu0 hmu1 hθ hW βFBB = βFBB →
          βFBB = faithMinimizer FF Θ hlam hmu0 hmu1 hθ hW) ∧
      (∀ β₀ : EuclideanSpace ℝ (Fin d),
        Tendsto (naiveFBBIter FF Θ hlam hmu0 hmu1 hθ hW β₀) atTop
          (𝓝 (faithMinimizer FF Θ hlam hmu0 hmu1 hθ hW))) := by
  have hstep : naiveFBBStep FF Θ hlam hmu0 hmu1 hθ hW =
      faithOuterStep FF Θ hlam hmu0 hmu1 hθ hW := by
    funext β
    exact (hcomm (β - faithStepSize FF lam mu • smoothGrad FF Θ lam mu β)).symm
  have hfp : ∀ βFBB : EuclideanSpace ℝ (Fin d),
      naiveFBBStep FF Θ hlam hmu0 hmu1 hθ hW βFBB = βFBB →
        βFBB = faithMinimizer FF Θ hlam hmu0 hmu1 hθ hW := by
    intro βFBB hfix
    rw [hstep] at hfix
    exact (faithOuterStep_fixedPt_iff_eq_faithMinimizer FF Θ hlam hmu0 hmu1 hθ hW βFBB).mp hfix
  refine ⟨hstep, hfp, fun β₀ => ?_⟩
  obtain ⟨βFBB, ⟨hfix, _, htend⟩, _⟩ :=
    naiveFBBIter_converges FF Θ hlam hmu0 hmu1 hθ hW β₀
  rwa [hfp βFBB hfix] at htend

/-! ### Suboptimality Counterexample for Naive Forward-Backward-Backward (Lines 505–507) -/

/-- Concrete 2D counterexample (`FAITH_arXiv.tex`, lines 505–507): for `FF = [-2, -1]`,
`Θ = [-10]`, `λ = 1`, `μ = 1/2`, `θ_g = 0`, `W = 100`, the naive forward-backward-backward
iteration converges from `0` to `β_FBB = (1/5, -2/5)^T`, whereas the unique global minimizer is
`β* = 0` with strictly lower objective `50 < 1007/20`. -/
theorem exists_naiveFBBFixedPt_ne_faithMinimizer :
    ∃ (M d : ℕ) (FF : Matrix (Fin M) (Fin d) ℝ) (Θ : EuclideanSpace ℝ (Fin M))
      (lam mu θ_g W : ℝ),
      0 < M ∧ 0 < d ∧ Nontrivial (EuclideanSpace ℝ (Fin d)) ∧
      ∃ (hlam : 0 < lam) (hmu0 : 0 < mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
        (βFBB : EuclideanSpace ℝ (Fin d)),
        naiveFBBStep FF Θ hlam hmu0.le hmu1 hθ hW βFBB = βFBB ∧
        βFBB ≠ faithMinimizer FF Θ hlam hmu0.le hmu1 hθ hW ∧
        faithCompositeObj FF Θ lam mu (faithMinimizer FF Θ hlam hmu0.le hmu1 hθ hW) <
          faithCompositeObj FF Θ lam mu βFBB ∧
        Tendsto (naiveFBBIter FF Θ hlam hmu0.le hmu1 hθ hW 0) atTop (𝓝 βFBB) := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, -1]
  let FF : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![-2, -1]]
  let Θ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-10]
  have hlam : (0 : ℝ) < 1 := by norm_num
  have hmu0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hmu1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hθ : (0 : ℝ) ≤ 0 := by norm_num
  have hW : (0 : ℝ) ≤ 100 := by norm_num
  let βFBB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 5, -2 / 5]
  have hFF_row : FF = Matrix.of fun (_ : Fin 1) (i : Fin 2) => u i := by
    ext j i
    fin_cases j
    fin_cases i <;> rfl
  have hmax : maxEigenvalueGram FF = 5 := by
    rw [hFF_row, maxEigenvalueGram_row_eq u, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [u]
    norm_num
  have hδ : faithStepSize FF 1 (1 / 2) = 2 / 11 := by
    rw [faithStepSize, smoothLipschitz_def, hmax]
    norm_num
  have hmin_eq : faithMinimizer FF Θ hlam hmu0.le hmu1 hθ hW = 0 := by
    symm
    refine faithMinimizer_unique FF Θ hlam hmu0.le hmu1 hθ hW
      (zero_mem_constraintPolytope FF hθ hW) fun β hβ => ?_
    have hβ0 : 0 ≤ matVecMul FF β 0 := by
      have h := (mem_constraintPolytope_iff.mp hβ) 0
      linarith
    have hobj0 : faithCompositeObj FF Θ 1 (1 / 2) 0 = 50 := by
      rw [faithCompositeObj_def, smoothObj_def, l1Reg_def, EuclideanSpace.norm_sq_eq]
      simp [Θ]
      norm_num
    have hsq_ge : (100 : ℝ) ≤ ‖matVecMul FF β - Θ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Θ, Matrix.cons_val_zero]
      nlinarith
    have hquad_nonneg : 0 ≤ (1 * (1 - 1 / 2) / 2) * ‖β‖ ^ 2 := by positivity
    have hl1_nonneg : 0 ≤ l1Reg 1 (1 / 2) β := l1Reg_nonneg hlam.le hmu0.le β
    rw [hobj0, faithCompositeObj_def, smoothObj_def]
    linarith
  have hfix : naiveFBBStep FF Θ hlam hmu0.le hmu1 hθ hW βFBB = βFBB := by
    dsimp only [naiveFBBStep]
    rw [hδ]
    have hmulFF : matVecMul FF βFBB = 0 := by
      ext j
      fin_cases j
      simp only [matVecMul_apply, Fin.sum_univ_two, PiLp.zero_apply, FF, βFBB,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hgrad0 : smoothGrad FF Θ 1 (1 / 2) βFBB 0 = -199 / 10 := by
      simp only [smoothGrad_def, hmulFF, zero_sub, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, matVecMul_apply, Fin.sum_univ_one, Matrix.transpose_apply,
        PiLp.neg_apply, FF, Θ, βFBB, Matrix.of_apply, Matrix.cons_val_zero]
      norm_num
    have hgrad1 : smoothGrad FF Θ 1 (1 / 2) βFBB 1 = -51 / 5 := by
      simp only [smoothGrad_def, hmulFF, zero_sub, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, matVecMul_apply, Fin.sum_univ_one, Matrix.transpose_apply,
        PiLp.neg_apply, FF, Θ, βFBB, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hs0 : softThresholdVec ((2 / 11 : ℝ) * (1 * (1 / 2)))
        (βFBB - (2 / 11 : ℝ) • smoothGrad FF Θ 1 (1 / 2) βFBB) 0 = 41 / 11 := by
      rw [softThresholdVec_apply, EuclideanSpace.softThreshold_apply,
        Real.softThreshold_of_ge (by norm_num)]
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad0]
        simp only [βFBB, Matrix.cons_val_zero]
        norm_num
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad0]
        simp only [βFBB, Matrix.cons_val_zero]
        norm_num
    have hs1 : softThresholdVec ((2 / 11 : ℝ) * (1 * (1 / 2)))
        (βFBB - (2 / 11 : ℝ) • smoothGrad FF Θ 1 (1 / 2) βFBB) 1 = 15 / 11 := by
      rw [softThresholdVec_apply, EuclideanSpace.softThreshold_apply,
        Real.softThreshold_of_ge (by norm_num)]
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad1]
        simp only [βFBB, Matrix.cons_val_one]
        norm_num
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad1]
        simp only [βFBB, Matrix.cons_val_one]
        norm_num
    symm
    rw [Optimization.eq_convexProj_iff_inner_le_zero
      (nonempty_constraintPolytope FF hθ hW)
      (isClosed_constraintPolytope FF 0 100)
      (convex_constraintPolytope FF 0 100)]
    refine ⟨?_, fun y hy => ?_⟩
    · rw [mem_constraintPolytope_iff]
      intro j
      fin_cases j
      rw [hmulFF]
      simp [hW]
    · have hy0 : 2 * y 0 + y 1 ≤ 0 := by
        have h := (mem_constraintPolytope_iff.mp hy) 0
        simp only [matVecMul_apply, Fin.sum_univ_two, FF, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] at h
        linarith
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, hs0, hs1, RCLike.inner_apply, conj_trivial]
      simp only [βFBB, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
  have hne : βFBB ≠ faithMinimizer FF Θ hlam hmu0.le hmu1 hθ hW := by
    rw [hmin_eq]
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simp [βFBB] at h0
  have hlt : faithCompositeObj FF Θ 1 (1 / 2) (faithMinimizer FF Θ hlam hmu0.le hmu1 hθ hW) <
      faithCompositeObj FF Θ 1 (1 / 2) βFBB := by
    have hmulFF : matVecMul FF βFBB = 0 := by
      ext j
      fin_cases j
      simp only [matVecMul_apply, Fin.sum_univ_two, PiLp.zero_apply, FF, βFBB,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hobj0 : faithCompositeObj FF Θ 1 (1 / 2) 0 = 50 := by
      rw [faithCompositeObj_def, smoothObj_def, l1Reg_def, EuclideanSpace.norm_sq_eq]
      simp [Θ]
      norm_num
    have hobj_fbb : faithCompositeObj FF Θ 1 (1 / 2) βFBB = 1007 / 20 := by
      rw [faithCompositeObj_def, smoothObj_def, l1Reg_def, hmulFF,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [zero_sub, Real.norm_eq_abs, sq_abs, Θ, βFBB,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hmin_eq, hobj0, hobj_fbb]
    norm_num
  have htend : Tendsto (naiveFBBIter FF Θ hlam hmu0.le hmu1 hθ hW 0) atTop (𝓝 βFBB) := by
    obtain ⟨β', ⟨hβ'_fix, _, hβ'_tend⟩, _⟩ :=
      naiveFBBIter_converges FF Θ hlam hmu0.le hmu1 hθ hW 0
    obtain ⟨_, _, huniq⟩ := existsUnique_fixedPt_naiveFBBStep FF Θ hlam hmu0.le hmu1 hθ hW
    have h_eq : βFBB = β' := (huniq βFBB hfix).trans (huniq β' hβ'_fix).symm
    rwa [← h_eq] at hβ'_tend
  exact ⟨1, 2, FF, Θ, 1, 1 / 2, 0, 100, by norm_num, by norm_num, inferInstance,
    hlam, hmu0, hmu1, hθ, hW, βFBB, hfix, hne, hlt, htend⟩

end Papers.arxiv_2210_06961

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Evangelista, Elena Morotti, Elena
   Loli Piccolomini, James Nagy, "Ambiguity in solving imaging inverse problems with deep
   learning based operators", arXiv:2305.19774 (v1), https://arxiv.org/abs/2305.19774. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19774.StabilityBounds

/-!
# Stability vs. Accuracy Trade-Off Theorem

This module proves Theorem 2.1 of `arXiv:2305.19774v1`
(`reconstructors.tex`, lines 88–94) and its connected-domain, convex-domain, singular-value,
positive-accuracy, and `η = 0` sharpness variants:

* Constructive two-point bounds (`stability_vs_accuracy_tradeoff_of_mem`, `_ereal_of_mem`) and
  existential (`stability_vs_accuracy_tradeoff`).
* Connected-domain (`exists_perturbation_of_isConnected`,
  `stability_vs_accuracy_tradeoff_of_isConnected`), connected-component
  (`stability_vs_accuracy_tradeoff_of_connectedComponent`), and convex-domain
  (`exists_perturbation_of_convex`, `stability_vs_accuracy_tradeoff_of_convex`).
* Intrinsic singular-value ill-conditioning bounds (`stability_vs_accuracy_singularValue`,
  `stability_vs_accuracy_smallestNonzeroSingularValue`).
* Positive-accuracy unconditioned bounds (`stability_vs_accuracy_tradeoff_of_pos_accuracy`,
  `_ereal_of_pos_accuracy`) and sharpness counterexample at `η = 0`
  (`exists_not_stability_vs_accuracy_tradeoff_of_eta_zero`).

## Main declarations

* `Papers.arxiv_2305_19774.stability_vs_accuracy_tradeoff_of_mem`,
  `Papers.arxiv_2305_19774.stability_vs_accuracy_tradeoff`,
  `Papers.arxiv_2305_19774.stability_vs_accuracy_tradeoff_of_isConnected`,
  `Papers.arxiv_2305_19774.stability_vs_accuracy_tradeoff_of_connectedComponent`,
  `Papers.arxiv_2305_19774.stability_vs_accuracy_tradeoff_of_convex`,
  `Papers.arxiv_2305_19774.stability_vs_accuracy_singularValue`,
  `Papers.arxiv_2305_19774.stability_vs_accuracy_smallestNonzeroSingularValue`,
  `Papers.arxiv_2305_19774.stability_vs_accuracy_tradeoff_of_pos_accuracy`,
  `Papers.arxiv_2305_19774.exists_not_stability_vs_accuracy_tradeoff_of_eta_zero`.

## Source correspondence

* `reconstructors.tex`: Theorem 2.1
  (`\label{lemma:stab_vs_acc_tradeoff}`, lines 88–94).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2305_19774

/-! ### Stability vs. accuracy trade-off -/

section TradeOffTheorems

variable {n : ℕ}

/-- **Constructive Stability vs. Accuracy Trade-Off (`EReal`, unconditional):**
without any `BddAbove` hypothesis, for any `η⁻¹`-accurate reconstructor `ψ` and any
`x_gt, x_tilde ∈ X` with `0 < ‖K x_tilde - K x_gt‖ ≤ δ`, `e_tilde = K x_tilde - K x_gt` satisfies
`((‖K† e_tilde‖ - 2η) / ‖e_tilde‖ : EReal) ≤ stabilityConstantEReal X K ψ η δ`. -/
theorem stability_vs_accuracy_tradeoff_ereal_of_mem
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {η δ : ℝ}
    (hacc : IsAccurateReconstructor X K ψ η)
    {x_gt x_tilde : EuclideanSpace ℝ (Fin n)} (hx_gt : x_gt ∈ X) (hx_tilde : x_tilde ∈ X)
    (he_pos : 0 < ‖K x_tilde - K x_gt‖) (he_le : ‖K x_tilde - K x_gt‖ ≤ δ) :
    let e_tilde := K x_tilde - K x_gt
    (((‖K.moorePenroseInverse e_tilde‖ - 2 * η) / ‖e_tilde‖ : ℝ) : EReal) ≤
      stabilityConstantEReal X K ψ η δ := by
  intro e_tilde
  have hKe : e_tilde = K (x_tilde - x_gt) := (map_sub K x_tilde x_gt).symm
  have hMP_bound : ‖K.moorePenroseInverse e_tilde‖ ≤ ‖x_tilde - x_gt‖ := by
    rw [hKe]
    exact norm_moorePenroseInverse_apply_le K (x_tilde - x_gt)
  have hobs : noisyObservation K x_gt e_tilde = K x_tilde := by
    rw [noisyObservation_def, add_sub_cancel]
  have herr_tilde : ‖ψ (K x_tilde) - x_tilde‖ ≤ η := by
    simpa [reconstructingError_def] using hacc.error_le x_tilde hx_tilde
  have htri : ‖x_tilde - x_gt‖ ≤
      ‖ψ (K x_tilde) - x_gt‖ + ‖ψ (K x_tilde) - x_tilde‖ := by
    have hsplit : x_tilde - x_gt = (ψ (K x_tilde) - x_gt) - (ψ (K x_tilde) - x_tilde) := by abel
    calc ‖x_tilde - x_gt‖
        = ‖(ψ (K x_tilde) - x_gt) - (ψ (K x_tilde) - x_tilde)‖ := by rw [hsplit]
      _ ≤ ‖ψ (K x_tilde) - x_gt‖ + ‖ψ (K x_tilde) - x_tilde‖ := norm_sub_le _ _
  have herr_gt :
      ‖x_tilde - x_gt‖ - η ≤ reconstructingError ψ x_gt (noisyObservation K x_gt e_tilde) := by
    rw [reconstructingError_def, hobs]
    linarith
  have hreal : (‖K.moorePenroseInverse e_tilde‖ - 2 * η) / ‖e_tilde‖ ≤
      (reconstructingError ψ x_gt (noisyObservation K x_gt e_tilde) - η) / ‖e_tilde‖ :=
    div_le_div_of_nonneg_right (by linarith) he_pos.le
  exact le_trans (EReal.coe_le_coe_iff.mpr hreal)
    (div_le_stabilityConstantEReal hx_gt he_pos he_le)

/-- **Constructive Stability vs. Accuracy Trade-Off:**
for any `η⁻¹`-accurate reconstructor `ψ : ℝ^n → ℝ^n` with bounded stability ratios on `Y^δ`, and
any `x_gt, x_tilde ∈ X` whose forward-model difference `e_tilde = K x_tilde - K x_gt` satisfies
`0 < ‖e_tilde‖ ≤ δ`:
`(‖K† e_tilde‖ - 2η) / ‖e_tilde‖ ≤ (‖x_tilde - x_gt‖ - 2η) / ‖e_tilde‖`
`≤ (E_ψ(x_gt, K x_gt + e_tilde) - η) / ‖e_tilde‖ ≤ C^δ_ψ`. -/
theorem stability_vs_accuracy_tradeoff_of_mem
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {η δ : ℝ}
    (hacc : IsAccurateReconstructor X K ψ η)
    (hbdd : BddAbove (stabilityRatioSet X K ψ η δ))
    {x_gt x_tilde : EuclideanSpace ℝ (Fin n)} (hx_gt : x_gt ∈ X) (hx_tilde : x_tilde ∈ X)
    (he_pos : 0 < ‖K x_tilde - K x_gt‖) (he_le : ‖K x_tilde - K x_gt‖ ≤ δ) :
    let e_tilde := K x_tilde - K x_gt
    (‖K.moorePenroseInverse e_tilde‖ - 2 * η) / ‖e_tilde‖ ≤
        (‖x_tilde - x_gt‖ - 2 * η) / ‖e_tilde‖ ∧
      (‖x_tilde - x_gt‖ - 2 * η) / ‖e_tilde‖ ≤
        (reconstructingError ψ x_gt (noisyObservation K x_gt e_tilde) - η) / ‖e_tilde‖ ∧
      (reconstructingError ψ x_gt (noisyObservation K x_gt e_tilde) - η) / ‖e_tilde‖ ≤
        stabilityConstant X K ψ η δ := by
  intro e_tilde
  have hKe : e_tilde = K (x_tilde - x_gt) := (map_sub K x_tilde x_gt).symm
  have hMP_bound : ‖K.moorePenroseInverse e_tilde‖ ≤ ‖x_tilde - x_gt‖ := by
    rw [hKe]
    exact norm_moorePenroseInverse_apply_le K (x_tilde - x_gt)
  have hobs : noisyObservation K x_gt e_tilde = K x_tilde := by
    rw [noisyObservation_def, add_sub_cancel]
  have herr_tilde : ‖ψ (K x_tilde) - x_tilde‖ ≤ η := by
    simpa [reconstructingError_def] using hacc.error_le x_tilde hx_tilde
  have htri : ‖x_tilde - x_gt‖ ≤
      ‖ψ (K x_tilde) - x_gt‖ + ‖ψ (K x_tilde) - x_tilde‖ := by
    have hsplit : x_tilde - x_gt = (ψ (K x_tilde) - x_gt) - (ψ (K x_tilde) - x_tilde) := by abel
    calc ‖x_tilde - x_gt‖
        = ‖(ψ (K x_tilde) - x_gt) - (ψ (K x_tilde) - x_tilde)‖ := by rw [hsplit]
      _ ≤ ‖ψ (K x_tilde) - x_gt‖ + ‖ψ (K x_tilde) - x_tilde‖ := norm_sub_le _ _
  have herr_gt :
      ‖x_tilde - x_gt‖ - η ≤ reconstructingError ψ x_gt (noisyObservation K x_gt e_tilde) := by
    rw [reconstructingError_def, hobs]
    linarith
  refine ⟨?_, ?_, div_le_stabilityConstant hbdd hx_gt he_pos he_le⟩
  · exact div_le_div_of_nonneg_right (by linarith) he_pos.le
  · exact div_le_div_of_nonneg_right (by linarith) he_pos.le

/-- **Stability vs. Accuracy Trade-Off:**
let `ψ : ℝ^n → ℝ^n` be an `η⁻¹`-accurate reconstructor with bounded stability ratios on `Y^δ`.
For any `x_gt ∈ X` and any `δ > 0`, if `X` contains a ground-truth image `x_tilde ∈ X` whose blurred
difference `K x_tilde - K x_gt` satisfies `0 < ‖K x_tilde - K x_gt‖ ≤ δ`, then there exists
`e_tilde = K x_tilde - K x_gt ∈ Rg(K)` with `0 < ‖e_tilde‖ ≤ δ` such that
`C^δ_ψ ≥ (E_ψ(x_gt, K x_gt + e_tilde) - η) / ‖e_tilde‖ ≥ (‖K† e_tilde‖ - 2η) / ‖e_tilde‖`. -/
theorem stability_vs_accuracy_tradeoff
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {η δ : ℝ}
    (hacc : IsAccurateReconstructor X K ψ η)
    (hbdd : BddAbove (stabilityRatioSet X K ψ η δ))
    {x_gt : EuclideanSpace ℝ (Fin n)} (hx_gt : x_gt ∈ X)
    (hpert : ∃ x_tilde ∈ X, 0 < ‖K x_tilde - K x_gt‖ ∧ ‖K x_tilde - K x_gt‖ ≤ δ) :
    ∃ e_tilde : EuclideanSpace ℝ (Fin n),
      e_tilde ∈ LinearMap.range K ∧
      0 < ‖e_tilde‖ ∧ ‖e_tilde‖ ≤ δ ∧
      (‖K.moorePenroseInverse e_tilde‖ - 2 * η) / ‖e_tilde‖ ≤
        (reconstructingError ψ x_gt (noisyObservation K x_gt e_tilde) - η) / ‖e_tilde‖ ∧
      (‖K.moorePenroseInverse e_tilde‖ - 2 * η) / ‖e_tilde‖ ≤
        stabilityConstant X K ψ η δ := by
  rcases hpert with ⟨x_tilde, hx_tilde, he_pos, he_le⟩
  have htrade := stability_vs_accuracy_tradeoff_of_mem hacc hbdd hx_gt hx_tilde he_pos he_le
  refine ⟨K x_tilde - K x_gt, ⟨x_tilde - x_gt, map_sub K x_tilde x_gt⟩, he_pos, he_le, ?_, ?_⟩
  · exact le_trans htrade.1 htrade.2.1
  · exact le_trans htrade.1 (le_trans htrade.2.1 htrade.2.2)

/-- On any connected ground-truth image domain `X ⊆ ℝ^n` (`introduction.tex`, line 14), if
`x_gt ∈ X` and there exists `x₁ ∈ X` with `K x₁ ≠ K x_gt`, then for every `δ > 0` there exists
`x_tilde ∈ X` with `0 < ‖K x_tilde - K x_gt‖ ≤ δ`. -/
theorem exists_perturbation_of_isConnected
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_conn : IsConnected X)
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {x_gt x₁ : EuclideanSpace ℝ (Fin n)} (hx_gt : x_gt ∈ X) (hx₁ : x₁ ∈ X)
    (hne : K x₁ ≠ K x_gt) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x_tilde ∈ X, 0 < ‖K x_tilde - K x_gt‖ ∧ ‖K x_tilde - K x_gt‖ ≤ δ := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖K x - K x_gt‖
  have hf_cont : Continuous f :=
    ((K.continuous_of_finiteDimensional).sub continuous_const).norm
  have hpre : IsPreconnected (f '' X) := hX_conn.isPreconnected.image f hf_cont.continuousOn
  have h0 : (0 : ℝ) ∈ f '' X := ⟨x_gt, hx_gt, by simp [f]⟩
  have hf₁_pos : 0 < f x₁ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hf₁ : f x₁ ∈ f '' X := ⟨x₁, hx₁, rfl⟩
  let r : ℝ := min δ (f x₁) / 2
  have hr_pos : 0 < r := half_pos (lt_min hδ hf₁_pos)
  have hr_le_δ : r ≤ δ := by
    calc r = min δ (f x₁) / 2 := rfl
      _ ≤ δ / 2 := by linarith [min_le_left δ (f x₁)]
      _ ≤ δ := by linarith
  have hr_le_f₁ : r ≤ f x₁ := by
    calc r = min δ (f x₁) / 2 := rfl
      _ ≤ f x₁ / 2 := by linarith [min_le_right δ (f x₁)]
      _ ≤ f x₁ := by linarith
  have hr_mem : r ∈ f '' X := hpre.Icc_subset h0 hf₁ ⟨hr_pos.le, hr_le_f₁⟩
  rcases hr_mem with ⟨x_tilde, hx_tilde, hfx⟩
  refine ⟨x_tilde, hx_tilde, ?_, ?_⟩
  · change 0 < f x_tilde
    rw [hfx]
    exact hr_pos
  · change f x_tilde ≤ δ
    rw [hfx]
    exact hr_le_δ

/-- **Stability vs. Accuracy Trade-Off on Connected Image Domains:**
for any `η⁻¹`-accurate reconstructor `ψ` with bounded stability ratios on `Y^δ`, any `x_gt ∈ X`,
and any `δ > 0`, if `X` is connected and contains a point `x₁ ∈ X` with `K x₁ ≠ K x_gt`, then there
exists `e_tilde ∈ Rg(K)` with `0 < ‖e_tilde‖ ≤ δ` such that
`C^δ_ψ ≥ (‖K† e_tilde‖ - 2η) / ‖e_tilde‖`. -/
theorem stability_vs_accuracy_tradeoff_of_isConnected
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_conn : IsConnected X)
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {η δ : ℝ}
    (hacc : IsAccurateReconstructor X K ψ η)
    (hbdd : BddAbove (stabilityRatioSet X K ψ η δ))
    {x_gt x₁ : EuclideanSpace ℝ (Fin n)} (hx_gt : x_gt ∈ X) (hx₁ : x₁ ∈ X)
    (hne : K x₁ ≠ K x_gt) (hδ : 0 < δ) :
    ∃ e_tilde : EuclideanSpace ℝ (Fin n),
      e_tilde ∈ LinearMap.range K ∧
      0 < ‖e_tilde‖ ∧ ‖e_tilde‖ ≤ δ ∧
      (‖K.moorePenroseInverse e_tilde‖ - 2 * η) / ‖e_tilde‖ ≤
        stabilityConstant X K ψ η δ := by
  obtain ⟨e_tilde, hrange, hpos, hle, _, hC⟩ :=
    stability_vs_accuracy_tradeoff hacc hbdd hx_gt
      (exists_perturbation_of_isConnected hX_conn K hx_gt hx₁ hne hδ)
  exact ⟨e_tilde, hrange, hpos, hle, hC⟩

/-- **Stability vs. Accuracy Trade-Off on a Connected Component of `X`** (supporting
locally connected, possibly disconnected ground-truth image domains `X`).
If `x₁` lies in `connectedComponentIn X x_gt` and `K x₁ ≠ K x_gt`, then for every `δ > 0` there
exists `e_tilde ∈ Rg(K)` with `0 < ‖e_tilde‖ ≤ δ` satisfying the trade-off bound. -/
theorem stability_vs_accuracy_tradeoff_of_connectedComponent
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {η δ : ℝ}
    (hacc : IsAccurateReconstructor X K ψ η)
    (hbdd : BddAbove (stabilityRatioSet X K ψ η δ))
    {x_gt x₁ : EuclideanSpace ℝ (Fin n)} (hx_gt : x_gt ∈ X)
    (hx₁ : x₁ ∈ connectedComponentIn X x_gt) (hne : K x₁ ≠ K x_gt) (hδ : 0 < δ) :
    ∃ e_tilde : EuclideanSpace ℝ (Fin n),
      e_tilde ∈ LinearMap.range K ∧
      0 < ‖e_tilde‖ ∧ ‖e_tilde‖ ≤ δ ∧
      (‖K.moorePenroseInverse e_tilde‖ - 2 * η) / ‖e_tilde‖ ≤
        stabilityConstant X K ψ η δ := by
  have hcomp_conn : IsConnected (connectedComponentIn X x_gt) :=
    ⟨⟨x_gt, mem_connectedComponentIn hx_gt⟩, isPreconnected_connectedComponentIn⟩
  have hcomp_sub : connectedComponentIn X x_gt ⊆ X := connectedComponentIn_subset X x_gt
  have hpert_comp := exists_perturbation_of_isConnected hcomp_conn K
    (mem_connectedComponentIn hx_gt) hx₁ hne hδ
  obtain ⟨x_tilde, hx_tilde, hpos, hle⟩ := hpert_comp
  exact stability_vs_accuracy_tradeoff hacc hbdd hx_gt ⟨x_tilde, hcomp_sub hx_tilde, hpos, hle⟩
    |> fun ⟨e, hr, hp, hl, _, hC⟩ ↦ ⟨e, hr, hp, hl, hC⟩

/-- On any convex ground-truth image domain `X ⊆ ℝ^n` (such as `[0, 1]^n`), if `x_gt ∈ X` and
there exists `x₁ ∈ X` with `K x₁ ≠ K x_gt`, then for every `δ > 0` there exists `x_tilde ∈ X` with
`0 < ‖K x_tilde - K x_gt‖ ≤ δ`. -/
theorem exists_perturbation_of_convex
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_conv : Convex ℝ X)
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {x_gt x₁ : EuclideanSpace ℝ (Fin n)} (hx_gt : x_gt ∈ X) (hx₁ : x₁ ∈ X)
    (hne : K x₁ ≠ K x_gt) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x_tilde ∈ X, 0 < ‖K x_tilde - K x_gt‖ ∧ ‖K x_tilde - K x_gt‖ ≤ δ :=
  exists_perturbation_of_isConnected (hX_conv.isConnected ⟨x_gt, hx_gt⟩) K hx_gt hx₁ hne hδ

/-- **Stability vs. Accuracy Trade-Off on Convex Image Domains** (e.g. `X = [0, 1]^n`). -/
theorem stability_vs_accuracy_tradeoff_of_convex
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_conv : Convex ℝ X)
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {η δ : ℝ}
    (hacc : IsAccurateReconstructor X K ψ η)
    (hbdd : BddAbove (stabilityRatioSet X K ψ η δ))
    {x_gt x₁ : EuclideanSpace ℝ (Fin n)} (hx_gt : x_gt ∈ X) (hx₁ : x₁ ∈ X)
    (hne : K x₁ ≠ K x_gt) (hδ : 0 < δ) :
    ∃ e_tilde : EuclideanSpace ℝ (Fin n),
      e_tilde ∈ LinearMap.range K ∧
      0 < ‖e_tilde‖ ∧ ‖e_tilde‖ ≤ δ ∧
      (‖K.moorePenroseInverse e_tilde‖ - 2 * η) / ‖e_tilde‖ ≤
        stabilityConstant X K ψ η δ :=
  stability_vs_accuracy_tradeoff_of_isConnected (hX_conv.isConnected ⟨x_gt, hx_gt⟩) hacc hbdd
    hx_gt hx₁ hne hδ

/-- **Singular-Value Ill-Conditioning Bound:**
if `v ∈ (LinearMap.ker K)ᗮ` is a unit vector with `‖K v‖ = σ > 0` such that
`x_tilde = x_gt + (δ / σ) • v ∈ X`, then `C^δ_ψ ≥ 1 / σ - 2η / δ`. -/
theorem stability_vs_accuracy_singularValue
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {η δ σ : ℝ}
    (hacc : IsAccurateReconstructor X K ψ η)
    (hbdd : BddAbove (stabilityRatioSet X K ψ η δ))
    {x_gt v : EuclideanSpace ℝ (Fin n)} (hx_gt : x_gt ∈ X)
    (hv_orth : v ∈ (LinearMap.ker K)ᗮ) (hv_norm : ‖v‖ = 1)
    (hσ_pos : 0 < σ) (hKv : ‖K v‖ = σ) (hδ_pos : 0 < δ)
    (hx_tilde : x_gt + (δ / σ) • v ∈ X) :
    1 / σ - 2 * η / δ ≤ stabilityConstant X K ψ η δ := by
  let x_tilde := x_gt + (δ / σ) • v
  have hdiff : x_tilde - x_gt = (δ / σ) • v := add_sub_cancel_left x_gt ((δ / σ) • v)
  have hKdiff : K x_tilde - K x_gt = (δ / σ) • K v := by
    rw [← map_sub, hdiff, map_smul]
  have hnorm_e : ‖K x_tilde - K x_gt‖ = δ := by
    rw [hKdiff, norm_smul, Real.norm_of_nonneg (div_nonneg hδ_pos.le hσ_pos.le), hKv,
      div_mul_cancel₀ δ hσ_pos.ne']
  have he_pos : 0 < ‖K x_tilde - K x_gt‖ := hnorm_e.symm ▸ hδ_pos
  have he_le : ‖K x_tilde - K x_gt‖ ≤ δ := hnorm_e.le
  have htrade := stability_vs_accuracy_tradeoff_of_mem hacc hbdd hx_gt hx_tilde he_pos he_le
  have hMP_eq : ‖K.moorePenroseInverse (K x_tilde - K x_gt)‖ = δ / σ := by
    rw [← map_sub, norm_moorePenroseInverse_apply_eq_of_mem_orthogonal_ker K
      (hdiff ▸ Submodule.smul_mem _ (δ / σ) hv_orth), hdiff, norm_smul,
      Real.norm_of_nonneg (div_nonneg hδ_pos.le hσ_pos.le), hv_norm, mul_one]
  have hchain : (‖K.moorePenroseInverse (K x_tilde - K x_gt)‖ - 2 * η) / ‖K x_tilde - K x_gt‖ ≤
      stabilityConstant X K ψ η δ :=
    le_trans htrade.1 (le_trans htrade.2.1 htrade.2.2)
  rw [hMP_eq, hnorm_e] at hchain
  have halg : (δ / σ - 2 * η) / δ = 1 / σ - 2 * η / δ := by
    have hδ_ne : δ ≠ 0 := hδ_pos.ne'
    have hσ_ne : σ ≠ 0 := hσ_pos.ne'
    field_simp [hδ_ne, hσ_ne]
  rwa [halg] at hchain

/-- **Smallest Nonzero Singular Value Ill-Conditioning Bound:**
whenever `K ≠ 0` and `X` contains a ball around `x_gt` of radius `δ / σ_min` (where
`σ_min = K.toContinuousLinearMap.smallestNonzeroSingularValue > 0`),
`C^δ_ψ ≥ 1 / σ_min - 2η / δ`. -/
theorem stability_vs_accuracy_smallestNonzeroSingularValue
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)} (hK : K ≠ 0)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {η δ : ℝ}
    (hacc : IsAccurateReconstructor X K ψ η)
    (hbdd : BddAbove (stabilityRatioSet X K ψ η δ))
    {x_gt : EuclideanSpace ℝ (Fin n)} (hx_gt : x_gt ∈ X) (hδ_pos : 0 < δ)
    (hball : Metric.closedBall x_gt (δ / K.toContinuousLinearMap.smallestNonzeroSingularValue) ⊆
      X) :
    1 / K.toContinuousLinearMap.smallestNonzeroSingularValue - 2 * η / δ ≤
      stabilityConstant X K ψ η δ := by
  have hKclm : K.toContinuousLinearMap ≠ 0 := by
    intro h
    apply hK
    ext v i
    exact congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i)
      (congrFun (congrArg DFunLike.coe h) v)
  have hσ_pos : 0 < K.toContinuousLinearMap.smallestNonzeroSingularValue :=
    (K.toContinuousLinearMap.smallestNonzeroSingularValue_pos_iff).mpr hKclm
  obtain ⟨v, hv_orth, hv_norm, hKv⟩ :=
    K.toContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hKclm
  have hx_tilde : x_gt + (δ / K.toContinuousLinearMap.smallestNonzeroSingularValue) • v ∈ X := by
    refine hball ?_
    rw [Metric.mem_closedBall, dist_self_add_left, norm_smul,
      Real.norm_of_nonneg (div_nonneg hδ_pos.le hσ_pos.le), hv_norm, mul_one]
  exact stability_vs_accuracy_singularValue hacc hbdd hx_gt hv_orth hv_norm hσ_pos hKv hδ_pos
    hx_tilde

/-- **Positive-Accuracy Unconditioned Trade-Off (`EReal`):**
under the standing assumptions `0 < n`, `0 < η`, `0 < δ`, and `x_gt ∈ X`, there exists a
perturbation `e_tilde` with `0 < ‖e_tilde‖ ≤ δ` satisfying
`((‖K† e_tilde‖ - 2η) / ‖e_tilde‖ : EReal) ≤ stabilityConstantEReal X K ψ η δ`. (Note: without
connecting `e_tilde` to a second domain point `x_tilde ∈ X` as in
`stability_vs_accuracy_tradeoff_of_isConnected`, taking `‖e_tilde‖` sufficiently small makes the
left-hand side arbitrarily negative when `η > 0`.) -/
theorem stability_vs_accuracy_tradeoff_ereal_of_pos_accuracy (hn : 0 < n)
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) {x_gt : EuclideanSpace ℝ (Fin n)} (hx_gt : x_gt ∈ X) :
    ∃ e_tilde : EuclideanSpace ℝ (Fin n),
      0 < ‖e_tilde‖ ∧ ‖e_tilde‖ ≤ δ ∧
      (((‖K.moorePenroseInverse e_tilde‖ - 2 * η) / ‖e_tilde‖ : ℝ) : EReal) ≤
        stabilityConstantEReal X K ψ η δ := by
  let u₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀, PiLp.norm_single]
  let e₀ : EuclideanSpace ℝ (Fin n) := δ • u₀
  have he₀_norm : ‖e₀‖ = δ := by
    rw [norm_smul, Real.norm_of_nonneg hδ.le, hu₀_norm, mul_one]
  let r₀ : ℝ := (reconstructingError ψ x_gt (noisyObservation K x_gt e₀) - η) / ‖e₀‖
  have hr₀_le : (r₀ : EReal) ≤ stabilityConstantEReal X K ψ η δ :=
    div_le_stabilityConstantEReal hx_gt (he₀_norm.symm ▸ hδ) he₀_norm.le
  let M : ℝ := ‖K.moorePenroseInverse.toContinuousLinearMap‖
  let ε : ℝ := min δ (η / (|M - r₀| + 1))
  have hden_pos : 0 < |M - r₀| + 1 := by positivity
  have hε_pos : 0 < ε := lt_min hδ (div_pos hη hden_pos)
  have hε_le_δ : ε ≤ δ := min_le_left _ _
  let e_tilde : EuclideanSpace ℝ (Fin n) := ε • u₀
  have he_norm : ‖e_tilde‖ = ε := by
    rw [norm_smul, Real.norm_of_nonneg hε_pos.le, hu₀_norm, mul_one]
  have hMP_le : ‖K.moorePenroseInverse e_tilde‖ ≤ M * ε := by
    simpa [M, he_norm] using K.moorePenroseInverse.toContinuousLinearMap.le_opNorm e_tilde
  have hmr : (M - r₀) * ε ≤ η := by
    calc (M - r₀) * ε
        ≤ |M - r₀| * ε := mul_le_mul_of_nonneg_right (le_abs_self _) hε_pos.le
      _ ≤ |M - r₀| * (η / (|M - r₀| + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)
      _ = η * (|M - r₀| / (|M - r₀| + 1)) := by ring
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one hden_pos).mpr (by linarith)) hη.le
      _ = η := mul_one η
  have hbound : (‖K.moorePenroseInverse e_tilde‖ - 2 * η) / ‖e_tilde‖ ≤ r₀ := by
    rw [he_norm, div_le_iff₀ hε_pos]
    linarith
  exact ⟨e_tilde, he_norm.symm ▸ hε_pos, he_norm.symm ▸ hε_le_δ,
    le_trans (EReal.coe_le_coe_iff.mpr hbound) hr₀_le⟩

/-- **Positive-Accuracy Unconditioned Trade-Off (`ℝ`):**
under `0 < n`, `0 < η`, `0 < δ`, `x_gt ∈ X`, and `BddAbove`, there exists `0 < ‖e_tilde‖ ≤ δ`
with `(‖K† e_tilde‖ - 2η) / ‖e_tilde‖ ≤ stabilityConstant X K ψ η δ`. -/
theorem stability_vs_accuracy_tradeoff_of_pos_accuracy (hn : 0 < n)
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {η δ : ℝ}
    (hbdd : BddAbove (stabilityRatioSet X K ψ η δ))
    (hη : 0 < η) (hδ : 0 < δ) {x_gt : EuclideanSpace ℝ (Fin n)} (hx_gt : x_gt ∈ X) :
    ∃ e_tilde : EuclideanSpace ℝ (Fin n),
      0 < ‖e_tilde‖ ∧ ‖e_tilde‖ ≤ δ ∧
      (‖K.moorePenroseInverse e_tilde‖ - 2 * η) / ‖e_tilde‖ ≤
        stabilityConstant X K ψ η δ := by
  obtain ⟨e_tilde, he_pos, he_le, hle⟩ :=
    stability_vs_accuracy_tradeoff_ereal_of_pos_accuracy (K := K) (ψ := ψ) hn hη hδ hx_gt
  have hne : (stabilityRatioSet X K ψ η δ).Nonempty :=
    stabilityRatioSet_nonempty_of_pos hn ⟨x_gt, hx_gt⟩ K ψ η hδ
  rw [stabilityConstantEReal_eq_coe hne hbdd, EReal.coe_le_coe_iff] at hle
  exact ⟨e_tilde, he_pos, he_le, hle⟩

/-- **Sharpness at `η = 0` for the un-connected trade-off statement.**
When `η = 0` (exact inversion on a singleton domain `X = {0}` with `K = id` and `ψ = 0`),
`C^δ_ψ = 0`, while for every nonzero perturbation `0 < ‖e_tilde‖ ≤ δ`,
`(‖K† e_tilde‖ - 2 · 0) / ‖e_tilde‖ = 1 > 0 = C^δ_ψ`. Thus `0 < η` (or a two-point domain condition
as in `stability_vs_accuracy_tradeoff_of_mem`) is strictly necessary for the unconditioned
statement. -/
theorem exists_not_stability_vs_accuracy_tradeoff_of_eta_zero :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1)))
      (K : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
      (ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (δ : ℝ),
      IsAccurateReconstructor X K ψ 0 ∧
      BddAbove (stabilityRatioSet X K ψ 0 δ) ∧
      0 < δ ∧
      stabilityConstant X K ψ 0 δ = 0 ∧
      ∀ e_tilde : EuclideanSpace ℝ (Fin 1), 0 < ‖e_tilde‖ → ‖e_tilde‖ ≤ δ →
        stabilityConstant X K ψ 0 δ <
          (‖K.moorePenroseInverse e_tilde‖ - 2 * 0) / ‖e_tilde‖ := by
  let X : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let K : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) := LinearMap.id
  let ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have hη : accuracyMeasure X K ψ = 0 := by
    rw [accuracyMeasure_def]
    have himg : ((fun x_gt ↦ reconstructingError ψ x_gt (K x_gt)) '' X) = {0} := by
      ext r
      simp [X, ψ, reconstructingError_def]
    rw [himg, csSup_singleton]
  have hacc : IsAccurateReconstructor X K ψ 0 := by
    rw [← hη]
    exact isAccurateReconstructor_of_isCompact isCompact_singleton K continuous_const
  have hbdd : BddAbove (stabilityRatioSet X K ψ 0 1) := by
    refine bddAbove_stabilityRatioSet_of_local_lipschitz (L := 0) hacc.error_le ?_
    intro x _ e _
    simp [ψ]
  have hC : stabilityConstant X K ψ 0 1 = 0 := by
    rw [stabilityConstant_def]
    apply le_antisymm
    · exact csSup_le (stabilityRatioSet_nonempty_of_pos Nat.zero_lt_one ⟨0, rfl⟩ K ψ 0 zero_lt_one)
        fun r hr ↦ by
          rw [mem_stabilityRatioSet_iff] at hr
          rcases hr with ⟨x, hx, e, _, _, rfl⟩
          rcases hx with rfl
          simp [ψ, reconstructingError_def, noisyObservation_def]
    · have hdiv := div_le_stabilityConstant hbdd (x_gt := 0) (Set.mem_singleton 0)
        (e := EuclideanSpace.single 0 1) (by simp [PiLp.norm_single])
        (by simp [PiLp.norm_single])
      have hdiv0 : (reconstructingError ψ 0
          (noisyObservation K 0 (EuclideanSpace.single 0 1)) - 0) /
          ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))‖ = 0 := by
        simp [ψ, reconstructingError_def, noisyObservation_def]
      rw [hdiv0, stabilityConstant_def] at hdiv
      exact hdiv
  have hMP_id : K.moorePenroseInverse = LinearMap.id := by
    ext v i
    have hleast : K.toContinuousLinearMap.IsLeastSquaresSol (K v) v := by
      rw [ContinuousLinearMap.isLeastSquaresSol_iff]
      intro z
      change ‖v - v‖ ≤ ‖z - v‖
      simp
    have hv :=
      K.toContinuousLinearMap.eq_moorePenroseInverse_of_isLeastSquaresSol_of_mem_ker_orthogonal
        hleast (by simp [K, LinearMap.ker_id])
    change (K.moorePenroseInverse v) i = v i
    exact congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z i) hv.symm
  refine ⟨X, K, ψ, 1, hacc, hbdd, zero_lt_one, hC, fun e_tilde he_pos _ ↦ ?_⟩
  rw [hC, hMP_id, LinearMap.id_apply, mul_zero, sub_zero, div_self he_pos.ne']
  exact zero_lt_one

end TradeOffTheorems

end Papers.arxiv_2305_19774

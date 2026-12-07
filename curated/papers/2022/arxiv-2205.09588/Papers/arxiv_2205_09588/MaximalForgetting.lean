module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itay Evron, Edward Moroshko, Rachel Ward,
   Nati Srebro, Daniel Soudry, "How catastrophic can catastrophic forgetting be in linear
   regression?", arXiv:2205.09588 (v1), https://arxiv.org/abs/2205.09588. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09588.ForgettingDynamics
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Maximal Forgetting and Worst-Case Lower Bounds

This module formalizes Section 4.2 (`sec:maximal_forgetting`, `04b_maximal_forgetting.tex`) and
Appendix B.2 (`app:maximal_forgetting`, `92_sec4.tex`) of `arXiv:2205.09588v1` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). We construct an explicit collection of
rank-`(d - 1)` regression tasks in `EuclideanSpace ℝ (Fin d)` (`d ≥ 2`) whose null directions sweep
a quarter-circle from `e₀` to `e₁`, prove the trigonometric lower bound via
`forgetting_ge_of_rank_eq_dim_sub_one`, establish the explicit `O(1 / ε²)` witness
`exists_identity_forgetting_gt_one_sub`, derive the uniform `1 - worstCaseForgetting = O(1 / √k)`
rate (`thm:worst_case`), and prove the `d ≤ 1` sharpness boundary showing that `d ≥ 2` is necessary.

## Main declarations

* `Papers.arxiv_2205_09588.planeUnitVec`: unit vector `cos α • e₀ + sin α • e₁` in `ℝ^d`.
* `Papers.arxiv_2205_09588.adversarialCollection`: explicit `k₁ + k₂`-task collection of rank
  `d - 1` tasks sweeping `[0, θ]` and `(θ, π / 2]`.
* `Papers.arxiv_2205_09588.forgetting_adversarialCollection_ge`: trigonometric lower bound for the
  identity ordering on `adversarialCollection`.
* `Papers.arxiv_2205_09588.exists_identity_forgetting_gt_one_sub`: explicit `k ≤ ⌈73 / ε²⌉ + 2`
  task collection with forgetting exceeding `1 - ε` for every `ε ∈ (0, 1)`.
* `Papers.arxiv_2205_09588.one_sub_worstCaseForgetting_identity_isBigO`,
  `Papers.arxiv_2205_09588.tendsto_worstCaseForgetting_identity_one`: uniform asymptotic bound
  `1 - sup_{S ∈ 𝒮_k} F_{id, S}(k) = O(1 / √k)` and limit `1` (`thm:worst_case`).
* `Papers.arxiv_2205_09588.worstCaseForgetting_identity_eq_zero_of_dim_le_one`: sharpness lemma
  for `d ≤ 1`.

## Source correspondence

* `04b_maximal_forgetting.tex`: `thm:worst_case` (lines 78–99).
* `92_sec4.tex`: construction and proof of `thm:worst_case`
  (lines 429–688).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_09588

open Asymptotics Filter Topology
open scoped Real InnerProductSpace

/-! ### Two-dimensional planar unit vectors -/

section PlanarUnitVectors

/-- Unit vector `cos α • e₀ + sin α • e₁` in `EuclideanSpace ℝ (Fin d)` for `2 ≤ d`. -/
noncomputable def planeUnitVec (d : ℕ) (hd : 2 ≤ d) (α : ℝ) : EuclideanSpace ℝ (Fin d) :=
  Real.cos α • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
    Real.sin α • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)

theorem planeUnitVec_def (d : ℕ) (hd : 2 ≤ d) (α : ℝ) :
    planeUnitVec d hd α =
      Real.cos α • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
        Real.sin α • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) := by
  rfl

@[simp]
theorem planeUnitVec_zero (d : ℕ) (hd : 2 ≤ d) :
    planeUnitVec d hd 0 = EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) := by
  simp [planeUnitVec]

@[simp]
theorem planeUnitVec_pi_div_two (d : ℕ) (hd : 2 ≤ d) :
    planeUnitVec d hd (Real.pi / 2) = EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) := by
  simp [planeUnitVec]

/-- Inner product of two planar unit vectors equals `cos (α - β)`. -/
theorem inner_planeUnitVec_eq_cos (d : ℕ) (hd : 2 ≤ d) (α β : ℝ) :
    ⟪planeUnitVec d hd α, planeUnitVec d hd β⟫_ℝ = Real.cos (α - β) := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  have horth : Orthonormal ℝ (fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single
  have h00 : ⟪e₀, e₀⟫_ℝ = 1 := by
    have hnorm : ‖e₀‖ = 1 := horth.1 ⟨0, by omega⟩
    rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by
    have hnorm : ‖e₁‖ = 1 := horth.1 ⟨1, by omega⟩
    rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := horth.2 (by simp [Fin.ext_iff])
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := horth.2 (by simp [Fin.ext_iff])
  change ⟪Real.cos α • e₀ + Real.sin α • e₁, Real.cos β • e₀ + Real.sin β • e₁⟫_ℝ = _
  rw [inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    h00, h11, h01, h10, Real.cos_sub]
  ring

/-- Every `planeUnitVec` has unit Euclidean norm. -/
@[simp]
theorem norm_planeUnitVec_eq_one (d : ℕ) (hd : 2 ≤ d) (α : ℝ) :
    ‖planeUnitVec d hd α‖ = 1 := by
  have hsq : ‖planeUnitVec d hd α‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_planeUnitVec_eq_cos, sub_self, Real.cos_zero]
  nlinarith [norm_nonneg (planeUnitVec d hd α)]

end PlanarUnitVectors

/-! ### Adversarial rank-`(d - 1)` task collection and trigonometric lower bound -/

section AdversarialConstruction

/-- Angle schedule for the adversarial `k₁ + k₂`-task collection: `k₁` uniform angles in
`[0, θ]` followed by `k₂` uniform angles in `(θ, π / 2]`. -/
noncomputable def adversarialAngle (k₁ k₂ : ℕ) (θ : ℝ) (m : Fin (k₁ + k₂)) : ℝ :=
  if (m : ℕ) < k₁ then
    ((m : ℕ) : ℝ) * θ / ((k₁ : ℝ) - 1)
  else
    θ + (((m : ℕ) - k₁ + 1 : ℕ) : ℝ) * (Real.pi / 2 - θ) / (k₂ : ℝ)

theorem adversarialAngle_def (k₁ k₂ : ℕ) (θ : ℝ) (m : Fin (k₁ + k₂)) :
    adversarialAngle k₁ k₂ θ m =
      if (m : ℕ) < k₁ then
        ((m : ℕ) : ℝ) * θ / ((k₁ : ℝ) - 1)
      else
        θ + (((m : ℕ) - k₁ + 1 : ℕ) : ℝ) * (Real.pi / 2 - θ) / (k₂ : ℝ) := by
  rfl

theorem adversarialAngle_of_lt {k₁ k₂ : ℕ} (θ : ℝ) {m : Fin (k₁ + k₂)} (hm : (m : ℕ) < k₁) :
    adversarialAngle k₁ k₂ θ m = ((m : ℕ) : ℝ) * θ / ((k₁ : ℝ) - 1) := by
  simp [adversarialAngle, hm]

theorem adversarialAngle_of_ge {k₁ k₂ : ℕ} (θ : ℝ) {m : Fin (k₁ + k₂)} (hm : k₁ ≤ (m : ℕ)) :
    adversarialAngle k₁ k₂ θ m =
      θ + (((m : ℕ) - k₁ + 1 : ℕ) : ℝ) * (Real.pi / 2 - θ) / (k₂ : ℝ) := by
  simp [adversarialAngle, not_lt.mpr hm]

theorem adversarialAngle_zero {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (θ : ℝ) :
    adversarialAngle k₁ k₂ θ ⟨0, by omega⟩ = 0 := by
  rw [adversarialAngle_of_lt θ (by dsimp; omega)]
  simp

theorem adversarialAngle_last {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂) (θ : ℝ) :
    adversarialAngle k₁ k₂ θ ⟨k₁ + k₂ - 1, by omega⟩ = Real.pi / 2 := by
  rw [adversarialAngle_of_ge θ (by dsimp; omega)]
  have hsub : k₁ + k₂ - 1 - k₁ + 1 = k₂ := by omega
  have hk₂_ne : (k₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp
  rw [hsub]
  field_simp [hk₂_ne]
  ring

/-- Explicit adversarial collection of `k₁ + k₂` rank-`(d - 1)` regression tasks whose null spaces
`ℝ ∙ planeUnitVec d hd (adversarialAngle k₁ k₂ θ m)` huddle near `e₀` and end at `e₁`. -/
noncomputable def adversarialCollection (d : ℕ) (hd : 2 ≤ d) (k₁ k₂ : ℕ) (θ : ℝ) :
    Fin (k₁ + k₂) → RegressionTask d :=
  fun m ↦
    regressionTask_of_submodule
      (ℝ ∙ planeUnitVec d hd (adversarialAngle k₁ k₂ θ m))
      (planeUnitVec d hd 0)

theorem adversarialCollection_def (d : ℕ) (hd : 2 ≤ d) (k₁ k₂ : ℕ) (θ : ℝ) :
    adversarialCollection d hd k₁ k₂ θ =
      fun m ↦
        regressionTask_of_submodule
          (ℝ ∙ planeUnitVec d hd (adversarialAngle k₁ k₂ θ m))
          (planeUnitVec d hd 0) := by
  rfl

@[simp]
theorem adversarialCollection_apply (d : ℕ) (hd : 2 ≤ d) (k₁ k₂ : ℕ) (θ : ℝ)
    (m : Fin (k₁ + k₂)) :
    adversarialCollection d hd k₁ k₂ θ m =
      regressionTask_of_submodule
        (ℝ ∙ planeUnitVec d hd (adversarialAngle k₁ k₂ θ m))
        (planeUnitVec d hd 0) := by
  rfl

/-- Every `adversarialCollection` belongs to the admissible task set `𝒮_{k₁ + k₂}`. -/
theorem adversarialCollection_mem_taskCollectionSet (d : ℕ) (hd : 2 ≤ d) (k₁ k₂ : ℕ) (θ : ℝ) :
    adversarialCollection d hd k₁ k₂ θ ∈ taskCollectionSet (k₁ + k₂) d := by
  refine regressionTask_of_submodule_mem_taskCollectionSet _ ?_
  rw [norm_planeUnitVec_eq_one]

/-- Every task in `adversarialCollection` has rank `d - 1`. -/
theorem adversarialCollection_rank (d : ℕ) (hd : 2 ≤ d) (k₁ k₂ : ℕ) (θ : ℝ)
    (m : Fin (k₁ + k₂)) :
    (adversarialCollection d hd k₁ k₂ θ m).rank = d - 1 := by
  rw [adversarialCollection_apply, regressionTask_of_submodule_rank]
  have hne : planeUnitVec d hd (adversarialAngle k₁ k₂ θ m) ≠ 0 := by
    intro h0
    have hn := norm_planeUnitVec_eq_one d hd (adversarialAngle k₁ k₂ θ m)
    rw [h0, norm_zero] at hn
    norm_num at hn
  rw [finrank_span_singleton hne]

/-- Every singular value of every task in `adversarialCollection` is `1` or `0`. -/
theorem adversarialCollection_singularValues (d : ℕ) (hd : 2 ≤ d) (k₁ k₂ : ℕ) (θ : ℝ)
    (m : Fin (k₁ + k₂)) (i : ℕ) :
    (adversarialCollection d hd k₁ k₂ θ m).opMap.toLinearMap.singularValues i = 1 ∨
      (adversarialCollection d hd k₁ k₂ θ m).opMap.toLinearMap.singularValues i = 0 :=
  regressionTask_of_submodule_singularValues _ _ i

/-- For `2 ≤ d`, the `(d - 2)`-th singular value of each task in `adversarialCollection` is `1`. -/
theorem adversarialCollection_singularValue_dim_sub_two (d : ℕ) (hd : 2 ≤ d) (k₁ k₂ : ℕ) (θ : ℝ)
    (m : Fin (k₁ + k₂)) :
    (adversarialCollection d hd k₁ k₂ θ m).opMap.toLinearMap.singularValues (d - 2) = 1 := by
  have hne0 :
      (adversarialCollection d hd k₁ k₂ θ m).opMap.toLinearMap.singularValues (d - 2) ≠ 0 := by
    intro h0
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← (adversarialCollection d hd k₁ k₂ θ m).rank_eq_finrank_range_opMap,
      adversarialCollection_rank] at h0
    omega
  exact (adversarialCollection_singularValues d hd k₁ k₂ θ m (d - 2)).resolve_right hne0

private theorem adversarialAngle_sub_succ_lt {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (θ : ℝ)
    {i : ℕ} (hi : i < k₁ - 1) :
    adversarialAngle k₁ k₂ θ ⟨i, by omega⟩ - adversarialAngle k₁ k₂ θ ⟨i + 1, by omega⟩ =
      -(θ / ((k₁ : ℝ) - 1)) := by
  rw [adversarialAngle_of_lt θ (by dsimp; omega), adversarialAngle_of_lt θ (by dsimp; omega)]
  dsimp
  push_cast
  ring

private theorem adversarialAngle_sub_succ_ge {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (θ : ℝ)
    {j : ℕ} (hj : j < k₂) :
    adversarialAngle k₁ k₂ θ ⟨k₁ - 1 + j, by omega⟩ -
        adversarialAngle k₁ k₂ θ ⟨k₁ - 1 + j + 1, by omega⟩ =
      -((Real.pi / 2 - θ) / (k₂ : ℝ)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rw [adversarialAngle_of_lt θ (by dsimp; omega), adversarialAngle_of_ge θ (by dsimp; omega)]
    have hk₁_ne : (k₁ : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁
      linarith
    have hsub : k₁ - 1 + 0 + 1 - k₁ + 1 = 1 := by omega
    dsimp
    rw [hsub]
    have hcast : ((k₁ - 1 : ℕ) : ℝ) = (k₁ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast, mul_comm ((k₁ : ℝ) - 1) θ, mul_div_cancel_right₀ θ hk₁_ne]
    push_cast
    ring
  · rw [adversarialAngle_of_ge θ (by dsimp; omega), adversarialAngle_of_ge θ (by dsimp; omega)]
    have hsub₁ : k₁ - 1 + j - k₁ + 1 = j := by omega
    have hsub₂ : k₁ - 1 + j + 1 - k₁ + 1 = j + 1 := by omega
    dsimp
    rw [hsub₁, hsub₂]
    push_cast
    ring

private theorem finset_univ_inf'_eq_one {α : Type*} [Fintype α]
    (H : (Finset.univ : Finset α).Nonempty) {f : α → ℝ} (hf : ∀ x, f x = 1) :
    Finset.univ.inf' H f = 1 := by
  refine le_antisymm ?_ ?_
  · have hmem : H.choose ∈ (Finset.univ : Finset α) := Finset.mem_univ _
    exact (Finset.inf'_le (f := f) hmem).trans (hf H.choose).le
  · exact (Finset.le_inf'_iff H _).mpr fun x _ ↦ (hf x).ge

/-- Trigonometric lower bound on identity-order forgetting for `adversarialCollection`
(`92_sec4.tex:558–608`). -/
theorem forgetting_adversarialCollection_ge (d : ℕ) (hd : 2 ≤ d) {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁)
    (hk₂ : 1 ≤ k₂) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ Real.pi / 2) :
    ((k₁ : ℝ) - 1) / ((k₁ : ℝ) + (k₂ : ℝ)) * Real.cos θ ^ 2 *
        Real.cos (θ / ((k₁ : ℝ) - 1)) ^ (2 * (k₁ - 1)) *
        Real.cos ((Real.pi / 2 - θ) / (k₂ : ℝ)) ^ (2 * k₂) ≤
      forgetting (identityOrdering (k₁ + k₂) (by omega))
        (adversarialCollection d hd k₁ k₂ θ) (k₁ + k₂) := by
  let k := k₁ + k₂
  have hk_pos : 0 < k := by omega
  let τ : ℕ → Fin k := identityOrdering k hk_pos
  let S : Fin k → RegressionTask d := adversarialCollection d hd k₁ k₂ θ
  let v : Fin k → EuclideanSpace ℝ (Fin d) :=
    fun m ↦ planeUnitVec d hd (adversarialAngle k₁ k₂ θ m)
  let w_star : EuclideanSpace ℝ (Fin d) := planeUnitVec d hd 0
  have hlb := forgetting_ge_of_rank_eq_dim_sub_one hd hk_pos τ
    (S := S) (fun m ↦ adversarialCollection_rank d hd k₁ k₂ θ m)
    (v := v) (fun m ↦ norm_planeUnitVec_eq_one d hd _)
    (fun m ↦ by
      dsimp only [S, v]
      rw [adversarialCollection_apply, regressionTask_of_submodule_nullSpace]
      exact Submodule.mem_span_singleton_self _)
    (w_star := w_star)
    (fun m ↦ by
      dsimp only [S, w_star]
      exact regressionTask_of_submodule_opMap_self
        (ℝ ∙ planeUnitVec d hd (adversarialAngle k₁ k₂ θ m)) (planeUnitVec d hd 0))
    (k := k) hk_pos
  have hsmin :
      (Finset.univ.inf' ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
        fun m : Fin k ↦ (S m).opMap.toLinearMap.singularValues (d - 2) ^ 2) = 1 :=
    finset_univ_inf'_eq_one _ fun m ↦ by
      dsimp only [S]
      rw [adversarialCollection_singularValue_dim_sub_two]
      norm_num
  have hinit : ⟪v (τ 0), w_star⟫_ℝ ^ 2 = 1 := by
    have hτ0 : τ 0 = ⟨0, hk_pos⟩ := identityOrdering_of_lt hk_pos hk_pos
    dsimp [v, w_star]
    rw [hτ0, adversarialAngle_zero (by omega), inner_planeUnitVec_eq_cos, sub_self,
      Real.cos_zero, one_pow]
  have hprod :
      ∏ i ∈ Finset.range (k - 1), ⟪v (τ i), v (τ (i + 1))⟫_ℝ ^ 2 =
        Real.cos (θ / ((k₁ : ℝ) - 1)) ^ (2 * (k₁ - 1)) *
          Real.cos ((Real.pi / 2 - θ) / (k₂ : ℝ)) ^ (2 * k₂) := by
    have hk_sub : k - 1 = (k₁ - 1) + k₂ := by omega
    rw [hk_sub, Finset.prod_range_add]
    congr 1
    · have hterm : ∀ i ∈ Finset.range (k₁ - 1),
          ⟪v (τ i), v (τ (i + 1))⟫_ℝ ^ 2 = Real.cos (θ / ((k₁ : ℝ) - 1)) ^ 2 := by
        intro i hi
        rw [Finset.mem_range] at hi
        dsimp [τ, v]
        rw [identityOrdering_of_lt hk_pos (by omega), identityOrdering_of_lt hk_pos (by omega),
          inner_planeUnitVec_eq_cos, adversarialAngle_sub_succ_lt hk₁ θ hi, Real.cos_neg]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]
    · have hterm : ∀ j ∈ Finset.range k₂,
          ⟪v (τ (k₁ - 1 + j)), v (τ (k₁ - 1 + j + 1))⟫_ℝ ^ 2 =
            Real.cos ((Real.pi / 2 - θ) / (k₂ : ℝ)) ^ 2 := by
        intro j hj
        rw [Finset.mem_range] at hj
        dsimp [τ, v]
        rw [identityOrdering_of_lt hk_pos (by omega), identityOrdering_of_lt hk_pos (by omega),
          inner_planeUnitVec_eq_cos, adversarialAngle_sub_succ_ge hk₁ θ hj, Real.cos_neg]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]
  have hsum :
      ((k₁ : ℝ) - 1) * Real.cos θ ^ 2 ≤
        ∑ j ∈ Finset.range (k - 1), (1 - ⟪v (τ j), v (τ (k - 1))⟫_ℝ ^ 2) := by
    have hnonneg : ∀ j ∈ Finset.range (k - 1), 0 ≤ 1 - ⟪v (τ j), v (τ (k - 1))⟫_ℝ ^ 2 := by
      intro j _
      dsimp [v]
      rw [inner_planeUnitVec_eq_cos]
      linarith [Real.cos_sq_le_one (adversarialAngle k₁ k₂ θ (τ j) -
        adversarialAngle k₁ k₂ θ (τ (k - 1)))]
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega : k₁ - 1 ≤ k - 1)) (fun j hj _ ↦ hnonneg j hj)
    have hterm : ∀ j ∈ Finset.range (k₁ - 1),
        Real.cos θ ^ 2 ≤ 1 - ⟪v (τ j), v (τ (k - 1))⟫_ℝ ^ 2 := by
      intro j hj
      rw [Finset.mem_range] at hj
      dsimp [τ, v]
      rw [identityOrdering_of_lt hk_pos (by omega), identityOrdering_of_lt hk_pos (by omega),
        inner_planeUnitVec_eq_cos, adversarialAngle_last hk₂ θ, Real.cos_sub_pi_div_two]
      have hsin_sq : 1 - Real.sin (adversarialAngle k₁ k₂ θ ⟨j, by omega⟩) ^ 2 =
          Real.cos (adversarialAngle k₁ k₂ θ ⟨j, by omega⟩) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (adversarialAngle k₁ k₂ θ ⟨j, by omega⟩)]
      rw [hsin_sq, adversarialAngle_of_lt θ (by dsimp; omega)]
      dsimp
      have hα₀ : 0 ≤ (j : ℝ) * θ / ((k₁ : ℝ) - 1) := by
        have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁
          linarith
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg j) hθ₀) hk₁_pos.le
      have hαθ : (j : ℝ) * θ / ((k₁ : ℝ) - 1) ≤ θ := by
        have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁
          linarith
        have hj_le : (j : ℝ) ≤ (k₁ : ℝ) - 1 := by
          have hj1 : (j : ℝ) ≤ ((k₁ - 1 : ℕ) : ℝ) := by exact_mod_cast hj.le
          rwa [Nat.cast_sub (by omega), Nat.cast_one] at hj1
        rw [div_le_iff₀ hk₁_pos, mul_comm θ]
        exact mul_le_mul_of_nonneg_right hj_le hθ₀
      have hcos_le : Real.cos θ ≤ Real.cos ((j : ℝ) * θ / ((k₁ : ℝ) - 1)) :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨hα₀, hαθ.trans (hθ₁.trans (by linarith [Real.pi_pos]))⟩
          ⟨hθ₀, hθ₁.trans (by linarith [Real.pi_pos])⟩ hαθ
      have hcosθ_nn : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ₁⟩
      exact pow_le_pow_left₀ hcosθ_nn hcos_le 2
    have hconst :
        ((k₁ : ℝ) - 1) * Real.cos θ ^ 2 = ∑ _ ∈ Finset.range (k₁ - 1), Real.cos θ ^ 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub (by omega),
        Nat.cast_one]
    exact (hconst.le.trans (Finset.sum_le_sum hterm)).trans hsub
  rw [hsmin, hinit, hprod, one_mul, one_mul] at hlb
  have hpref_nn : 0 ≤ (k : ℝ)⁻¹ *
      (Real.cos (θ / ((k₁ : ℝ) - 1)) ^ (2 * (k₁ - 1)) *
        Real.cos ((Real.pi / 2 - θ) / (k₂ : ℝ)) ^ (2 * k₂)) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))
      (mul_nonneg (Even.pow_nonneg (even_two_mul _) _) (Even.pow_nonneg (even_two_mul _) _))
  have hmul :
      (k : ℝ)⁻¹ *
          (Real.cos (θ / ((k₁ : ℝ) - 1)) ^ (2 * (k₁ - 1)) *
            Real.cos ((Real.pi / 2 - θ) / (k₂ : ℝ)) ^ (2 * k₂)) *
          (((k₁ : ℝ) - 1) * Real.cos θ ^ 2) ≤
        forgetting τ S k := by
    refine le_trans ?_ hlb
    exact mul_le_mul_of_nonneg_left hsum hpref_nn
  have heq :
      ((k₁ : ℝ) - 1) / ((k₁ : ℝ) + (k₂ : ℝ)) * Real.cos θ ^ 2 *
          Real.cos (θ / ((k₁ : ℝ) - 1)) ^ (2 * (k₁ - 1)) *
          Real.cos ((Real.pi / 2 - θ) / (k₂ : ℝ)) ^ (2 * k₂) =
        (k : ℝ)⁻¹ *
          (Real.cos (θ / ((k₁ : ℝ) - 1)) ^ (2 * (k₁ - 1)) *
            Real.cos ((Real.pi / 2 - θ) / (k₂ : ℝ)) ^ (2 * k₂)) *
          (((k₁ : ℝ) - 1) * Real.cos θ ^ 2) := by
    dsimp [k]
    push_cast
    ring
  simpa [heq] using hmul

end AdversarialConstruction

/-! ### Explicit `O(1 / ε²)` witness and uniform `O(1 / √k)` asymptotic rate (`thm:worst_case`) -/

section WorstCaseAsymptotics

/-- Bernoulli-cosine inequality: if `x² ≤ 1`, then `1 - n * x² ≤ (cos x) ^ (2 * n)`. -/
private theorem one_sub_mul_sq_le_cos_pow_two_mul {x : ℝ} (hx : x ^ 2 ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ^ 2 ≤ Real.cos x ^ (2 * n) := by
  have hcos : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have hnn : 0 ≤ 1 - x ^ 2 / 2 := by linarith
  have hpow : (1 - x ^ 2 / 2) ^ (2 * n) ≤ Real.cos x ^ (2 * n) :=
    pow_le_pow_left₀ hnn hcos (2 * n)
  have hbern := one_add_mul_le_pow (a := -(x ^ 2 / 2)) (by linarith) (2 * n)
  have hlin : 1 - (n : ℝ) * x ^ 2 = 1 + ((2 * n : ℕ) : ℝ) * -(x ^ 2 / 2) := by
    push_cast
    ring
  rw [hlin]
  refine hbern.trans ?_
  simpa [sub_eq_add_neg] using hpow

private theorem one_sub_mul_one_sub_ge {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1 - (x + y) ≤ (1 - x) * (1 - y) := by
  nlinarith

/-- Explicit `ε`-witness (`92_sec4.tex:522–685`): for every `d ≥ 2` and `ε ∈ (0, 1)`, there exists
an admissible task collection of `k ≤ ⌈73 / ε²⌉ + 2` tasks whose identity-order forgetting exceeds
`1 - ε`. -/
theorem exists_identity_forgetting_gt_one_sub {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (k : ℕ) (hk : 0 < k), k ≤ Nat.ceil (73 / ε ^ 2) + 2 ∧
      ∃ S ∈ taskCollectionSet k d,
        1 - ε < forgetting (identityOrdering k hk) S k := by
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε0
  let m₀ : ℝ := (72 - 12 * ε) / ε ^ 2
  have hm₀_gt : 60 < m₀ := by
    dsimp [m₀]
    rw [lt_div_iff₀ hε2]
    nlinarith [sq_nonneg (1 - ε)]
  let k₁ : ℕ := Nat.ceil m₀ + 1
  let k₂ : ℕ := Nat.ceil (12 / ε)
  have hk₁_ge : 2 ≤ k₁ := by
    have : 1 ≤ Nat.ceil m₀ := Nat.one_le_ceil_iff.mpr (by linarith)
    omega
  have hk₂_ge : 1 ≤ k₂ := Nat.one_le_ceil_iff.mpr (by positivity)
  have hm₁_ge : m₀ ≤ (k₁ : ℝ) - 1 := by
    have hceil : m₀ ≤ (Nat.ceil m₀ : ℝ) := Nat.le_ceil m₀
    dsimp [k₁]
    push_cast
    linarith
  have hk₂_ge_real : 12 / ε ≤ (k₂ : ℝ) := Nat.le_ceil (12 / ε)
  have hk₂_lt_real : (k₂ : ℝ) < 12 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  let θ : ℝ := Real.sqrt (ε / 6)
  have hθ₀ : 0 ≤ θ := Real.sqrt_nonneg _
  have hθsq : θ ^ 2 = ε / 6 := Real.sq_sqrt (by positivity)
  have hθ_lt_one : θ < 1 := by
    have h1 : θ ^ 2 < 1 ^ 2 := by rw [hθsq]; linarith
    nlinarith [hθ₀]
  have hθ₁ : θ ≤ Real.pi / 2 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    linarith
  have hF₁ : 1 - ε / 3 ≤ Real.cos (θ / ((k₁ : ℝ) - 1)) ^ (2 * (k₁ - 1)) := by
    have hm₁_pos : 0 < (k₁ : ℝ) - 1 := by linarith
    have hxsq : (θ / ((k₁ : ℝ) - 1)) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (sq_pos_of_pos hm₁_pos)]
      have hm₁_ge_one : 1 ≤ (k₁ : ℝ) - 1 := by linarith
      nlinarith [sq_nonneg ((k₁ : ℝ) - 1), hθsq]
    have hbern := one_sub_mul_sq_le_cos_pow_two_mul hxsq (k₁ - 1)
    have hcast : (((k₁ - 1 : ℕ) : ℝ)) = (k₁ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast] at hbern
    have hterm_eq : ((k₁ : ℝ) - 1) * (θ / ((k₁ : ℝ) - 1)) ^ 2 = θ ^ 2 / ((k₁ : ℝ) - 1) := by
      field_simp [hm₁_pos.ne']
    rw [hterm_eq, hθsq] at hbern
    have hle : (ε / 6) / ((k₁ : ℝ) - 1) ≤ ε / 3 := by
      have hm₁_ge1 : (1 : ℝ) ≤ (k₁ : ℝ) - 1 := by linarith
      calc (ε / 6) / ((k₁ : ℝ) - 1) ≤ (ε / 6) / 1 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hm₁_ge1
        _ ≤ ε / 3 := by linarith
    linarith
  have hF₂ : 1 - ε / 3 ≤ Real.cos ((Real.pi / 2 - θ) / (k₂ : ℝ)) ^ (2 * k₂) := by
    have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := by positivity
    have hnum_nn : 0 ≤ Real.pi / 2 - θ := by linarith
    have hnum_lt : Real.pi / 2 - θ ≤ 2 := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      linarith
    have hx_le : (Real.pi / 2 - θ) / (k₂ : ℝ) ≤ 2 / (k₂ : ℝ) :=
      div_le_div_of_nonneg_right hnum_lt hk₂_pos.le
    have hxsq_le : ((Real.pi / 2 - θ) / (k₂ : ℝ)) ^ 2 ≤ (2 / (k₂ : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hnum_nn hk₂_pos.le) hx_le 2
    have hxsq1 : ((Real.pi / 2 - θ) / (k₂ : ℝ)) ^ 2 ≤ 1 := by
      refine hxsq_le.trans ?_
      rw [div_pow, div_le_one (sq_pos_of_pos hk₂_pos)]
      have hk₂_ge2 : (2 : ℝ) ≤ (k₂ : ℝ) := by
        have : (12 : ℝ) ≤ (k₂ : ℝ) := by
          have : 12 < 12 / ε := by rw [lt_div_iff₀ hε0]; nlinarith
          linarith
        linarith
      nlinarith
    have hbern := one_sub_mul_sq_le_cos_pow_two_mul hxsq1 k₂
    have hbound : (k₂ : ℝ) * ((Real.pi / 2 - θ) / (k₂ : ℝ)) ^ 2 ≤ ε / 3 := by
      calc (k₂ : ℝ) * ((Real.pi / 2 - θ) / (k₂ : ℝ)) ^ 2
          ≤ (k₂ : ℝ) * (2 / (k₂ : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hxsq_le hk₂_pos.le
        _ = 4 / (k₂ : ℝ) := by field_simp [hk₂_pos.ne']; ring
        _ ≤ 4 / (12 / ε) := by
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hk₂_ge_real
        _ = ε / 3 := by field_simp [hε0.ne']; ring
    linarith
  have hF₃ : 1 - ε / 3 ≤ ((k₁ : ℝ) - 1) / ((k₁ : ℝ) + (k₂ : ℝ)) * Real.cos θ ^ 2 := by
    have hm₁_pos : 0 < (k₁ : ℝ) - 1 := by linarith
    have hk_pos_r : 0 < (k₁ : ℝ) + (k₂ : ℝ) := by positivity
    have hcos_sq : 1 - ε / 6 ≤ Real.cos θ ^ 2 := by
      have h := one_sub_mul_sq_le_cos_pow_two_mul (by rw [hθsq]; linarith) 1
      simpa [hθsq] using h
    have hfrac1 :
        ((k₁ : ℝ) - 1) / ((k₁ : ℝ) + (k₂ : ℝ)) ≥
          m₀ / (m₀ + 12 / ε + 2) := by
      have hden1 : (k₁ : ℝ) + (k₂ : ℝ) ≤ ((k₁ : ℝ) - 1) + 12 / ε + 2 := by linarith
      have hstep1 :
          ((k₁ : ℝ) - 1) / (((k₁ : ℝ) - 1) + 12 / ε + 2) ≤
            ((k₁ : ℝ) - 1) / ((k₁ : ℝ) + (k₂ : ℝ)) :=
        div_le_div_of_nonneg_left hm₁_pos.le hk_pos_r hden1
      have hden2 : 0 < m₀ + 12 / ε + 2 := by positivity
      have hden3 : 0 < ((k₁ : ℝ) - 1) + 12 / ε + 2 := by positivity
      have hstep2 :
          m₀ / (m₀ + 12 / ε + 2) ≤
            ((k₁ : ℝ) - 1) / (((k₁ : ℝ) - 1) + 12 / ε + 2) := by
        rw [div_le_div_iff₀ hden2 hden3]
        nlinarith [show (0 : ℝ) < 12 / ε + 2 by positivity]
      exact hstep2.trans hstep1
    have hfrac2 : m₀ / (m₀ + 12 / ε + 2) = (72 - 12 * ε) / (72 + 2 * ε ^ 2) := by
      have hden2 : 0 < m₀ + 12 / ε + 2 := by positivity
      have hden3 : 0 < 72 + 2 * ε ^ 2 := by positivity
      rw [div_eq_div_iff hden2.ne' hden3.ne']
      dsimp [m₀]
      field_simp [hε0.ne']
      ring
    have hfrac3 :
        1 - ε / 3 ≤ (72 - 12 * ε) / (72 + 2 * ε ^ 2) * (1 - ε / 6) := by
      have hden : 0 < 72 + 2 * ε ^ 2 := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ hden]
      nlinarith [pow_pos hε0 3]
    have hcos_nn : 0 ≤ 1 - ε / 6 := by linarith
    refine hfrac3.trans ?_
    exact mul_le_mul (hfrac2 ▸ hfrac1) hcos_sq hcos_nn (div_nonneg hm₁_pos.le hk_pos_r.le)
  have h13_nn : 0 ≤ 1 - ε / 3 := by linarith
  have hcube_gt : 1 - ε < (1 - ε / 3) ^ 3 := by
    have hdiff : (1 - ε / 3) ^ 3 - (1 - ε) = ε ^ 2 * (9 - ε) / 27 := by ring
    have hpos : 0 < ε ^ 2 * (9 - ε) / 27 := by nlinarith
    linarith
  have hk_bound : k₁ + k₂ ≤ Nat.ceil (73 / ε ^ 2) + 2 := by
    have hk_lt_real : ((k₁ + k₂ : ℕ) : ℝ) < ((Nat.ceil (73 / ε ^ 2) + 2 : ℕ) : ℝ) := by
      have hk₁_lt : (Nat.ceil m₀ : ℝ) < m₀ + 1 := Nat.ceil_lt_add_one (by linarith)
      have hk₁_lt_real : (k₁ : ℝ) < m₀ + 2 := by
        dsimp [k₁]
        push_cast
        linarith
      have h73 : 73 / ε ^ 2 ≤ (Nat.ceil (73 / ε ^ 2) : ℝ) := Nat.le_ceil (73 / ε ^ 2)
      have hinv_gt : 1 < 1 / ε ^ 2 := by rw [one_lt_div hε2]; nlinarith
      have hsum_id : m₀ + 12 / ε = 72 / ε ^ 2 := by
        dsimp [m₀]
        field_simp [hε0.ne']
        ring
      have h73_split : 73 / ε ^ 2 = 72 / ε ^ 2 + 1 / ε ^ 2 := by ring
      push_cast
      linarith
    exact le_of_lt (by exact_mod_cast hk_lt_real)
  refine ⟨k₁ + k₂, by omega, hk_bound, adversarialCollection d hd k₁ k₂ θ,
    adversarialCollection_mem_taskCollectionSet d hd k₁ k₂ θ, ?_⟩
  have hlb := forgetting_adversarialCollection_ge d hd hk₁_ge hk₂_ge hθ₀ hθ₁
  have hprod_ge :
      (1 - ε / 3) ^ 3 ≤
        ((k₁ : ℝ) - 1) / ((k₁ : ℝ) + (k₂ : ℝ)) * Real.cos θ ^ 2 *
          Real.cos (θ / ((k₁ : ℝ) - 1)) ^ (2 * (k₁ - 1)) *
          Real.cos ((Real.pi / 2 - θ) / (k₂ : ℝ)) ^ (2 * k₂) := by
    have h12 : (1 - ε / 3) ^ 2 ≤
        Real.cos (θ / ((k₁ : ℝ) - 1)) ^ (2 * (k₁ - 1)) *
          Real.cos ((Real.pi / 2 - θ) / (k₂ : ℝ)) ^ (2 * k₂) := by
      rw [sq]
      exact mul_le_mul hF₁ hF₂ h13_nn (h13_nn.trans hF₁)
    have h123 : (1 - ε / 3) ^ 3 ≤
        (((k₁ : ℝ) - 1) / ((k₁ : ℝ) + (k₂ : ℝ)) * Real.cos θ ^ 2) *
          (Real.cos (θ / ((k₁ : ℝ) - 1)) ^ (2 * (k₁ - 1)) *
            Real.cos ((Real.pi / 2 - θ) / (k₂ : ℝ)) ^ (2 * k₂)) := by
      rw [pow_succ']
      exact mul_le_mul hF₃ h12 (sq_nonneg _) (h13_nn.trans hF₃)
    refine h123.trans_eq (by ring)
  exact lt_of_lt_of_le (hcube_gt.trans_le hprod_ge) hlb

private theorem forgetting_congr_lt {T₁ T₂ d : ℕ} (τ₁ : ℕ → Fin T₁) (τ₂ : ℕ → Fin T₂)
    (S₁ : Fin T₁ → RegressionTask d) (S₂ : Fin T₂ → RegressionTask d) (k : ℕ)
    (hstep : ∀ t < k, S₁ (τ₁ t) = S₂ (τ₂ t)) :
    forgetting τ₁ S₁ k = forgetting τ₂ S₂ k := by
  have hiter : ∀ t ≤ k, iterate τ₁ S₁ t = iterate τ₂ S₂ t := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [iterate_succ, iterate_succ, hstep t (by omega), ih (by omega)]
  rw [forgetting_def, forgetting_def, hiter k le_rfl]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.mem_range] at ht
  rw [hstep t ht]

/-- For every `d ≥ 2` and every `k ≥ 25`, there exists `S ∈ taskCollectionSet k d` with
`forgetting (identityOrdering k _) S k ≥ 1 - 8 / √k`. -/
theorem exists_identity_forgetting_ge_one_sub_div_sqrt {d : ℕ} (hd : 2 ≤ d)
    {k : ℕ} (hk : 25 ≤ k) :
    ∃ S ∈ taskCollectionSet k d,
      1 - 8 / Real.sqrt k ≤ forgetting (identityOrdering k (by omega)) S k := by
  let s : ℝ := Real.sqrt k
  have hs5 : 5 ≤ s := by
    have : (5 : ℝ) ^ 2 ≤ (k : ℝ) := by norm_num; exact_mod_cast hk
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr this
  have hs0 : 0 < s := by linarith
  have hss : s ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
  let k₂ : ℕ := Nat.ceil s
  have hk₂_ge : 1 ≤ k₂ := Nat.one_le_ceil_iff.mpr hs0
  have hk₂_ge_s : s ≤ (k₂ : ℝ) := Nat.le_ceil s
  have hk₂_lt_s : (k₂ : ℝ) < s + 1 := Nat.ceil_lt_add_one hs0.le
  have hk₂_add_two_le : (k₂ : ℝ) + 2 ≤ (k : ℝ) / 2 := by
    have h1 : (k₂ : ℝ) + 2 < s + 3 := by linarith
    have h2 : s + 3 ≤ (8 / 5 : ℝ) * s := by linarith
    have h3 : (8 / 5 : ℝ) * s ≤ s ^ 2 / 2 := by nlinarith
    linarith [hss]
  have hk₂_le : k₂ + 2 ≤ k := by
    have : (k₂ : ℝ) + 2 ≤ (k : ℝ) := by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
    exact_mod_cast this
  let k₁ : ℕ := k - k₂
  have hk₁_ge : 2 ≤ k₁ := by omega
  have hsum : k₁ + k₂ = k := Nat.sub_add_cancel (by omega)
  let θ : ℝ := Real.sqrt s⁻¹
  have hθ₀ : 0 ≤ θ := Real.sqrt_nonneg _
  have hθsq : θ ^ 2 = s⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hs0.le)
  have hθ_lt_one : θ ≤ 1 := by
    have hs1 : (1 : ℝ) ≤ s := by linarith
    have : θ ^ 2 ≤ 1 := by rw [hθsq]; exact inv_le_one_of_one_le₀ hs1
    nlinarith [hθ₀]
  have hθ₁ : θ ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hF₁ : 1 - 1 / s ≤ Real.cos (θ / ((k₁ : ℝ) - 1)) ^ (2 * (k₁ - 1)) := by
    have hm₁_ge1 : (1 : ℝ) ≤ (k₁ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁_ge
      linarith
    have hxsq : (θ / ((k₁ : ℝ) - 1)) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]
      nlinarith [sq_nonneg ((k₁ : ℝ) - 1), hθsq, inv_le_one_of_one_le₀ (by linarith : 1 ≤ s)]
    have hbern := one_sub_mul_sq_le_cos_pow_two_mul hxsq (k₁ - 1)
    have hcast : (((k₁ - 1 : ℕ) : ℝ)) = (k₁ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast] at hbern
    have hterm_eq : ((k₁ : ℝ) - 1) * (θ / ((k₁ : ℝ) - 1)) ^ 2 = θ ^ 2 / ((k₁ : ℝ) - 1) := by
      field_simp [show (k₁ : ℝ) - 1 ≠ 0 by linarith]
    rw [hterm_eq, hθsq, inv_eq_one_div] at hbern
    have hle : (1 / s) / ((k₁ : ℝ) - 1) ≤ 1 / s := div_le_self (by positivity) hm₁_ge1
    linarith
  have hF₂ : 1 - 4 / s ≤ Real.cos ((Real.pi / 2 - θ) / (k₂ : ℝ)) ^ (2 * k₂) := by
    have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := by positivity
    have hnum_nn : 0 ≤ Real.pi / 2 - θ := by linarith
    have hnum_lt : Real.pi / 2 - θ ≤ 2 := by linarith [Real.pi_lt_four]
    have hx_le : (Real.pi / 2 - θ) / (k₂ : ℝ) ≤ 2 / (k₂ : ℝ) :=
      div_le_div_of_nonneg_right hnum_lt hk₂_pos.le
    have hxsq_le : ((Real.pi / 2 - θ) / (k₂ : ℝ)) ^ 2 ≤ (2 / (k₂ : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hnum_nn hk₂_pos.le) hx_le 2
    have hxsq1 : ((Real.pi / 2 - θ) / (k₂ : ℝ)) ^ 2 ≤ 1 := by
      refine hxsq_le.trans ?_
      rw [div_pow, div_le_one (sq_pos_of_pos hk₂_pos)]
      nlinarith
    have hbern := one_sub_mul_sq_le_cos_pow_two_mul hxsq1 k₂
    have hbound : (k₂ : ℝ) * ((Real.pi / 2 - θ) / (k₂ : ℝ)) ^ 2 ≤ 4 / s := by
      calc (k₂ : ℝ) * ((Real.pi / 2 - θ) / (k₂ : ℝ)) ^ 2
          ≤ (k₂ : ℝ) * (2 / (k₂ : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hxsq_le hk₂_pos.le
        _ = 4 / (k₂ : ℝ) := by field_simp [hk₂_pos.ne']; ring
        _ ≤ 4 / s := div_le_div_of_nonneg_left (by norm_num) hs0 hk₂_ge_s
    linarith
  have hfrac : 1 - 2 / s ≤ ((k₁ : ℝ) - 1) / ((k₁ : ℝ) + (k₂ : ℝ)) := by
    have hk_eq : (k₁ : ℝ) + (k₂ : ℝ) = (k : ℝ) := by exact_mod_cast hsum
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    rw [hk_eq]
    have hsub_eq : ((k₁ : ℝ) - 1) / (k : ℝ) = 1 - ((k₂ : ℝ) + 1) / (k : ℝ) := by
      field_simp [hk_pos.ne']
      linarith
    rw [hsub_eq]
    have hbound : ((k₂ : ℝ) + 1) / (k : ℝ) ≤ 2 / s := by
      have h1 : (k₂ : ℝ) + 1 ≤ 2 * s := by linarith
      rw [div_le_div_iff₀ hk_pos hs0, ← hss]
      nlinarith
    linarith
  have hcos_sq : 1 - 1 / s ≤ Real.cos θ ^ 2 := by
    have hs1 : (1 : ℝ) ≤ s := by linarith
    have h := one_sub_mul_sq_le_cos_pow_two_mul (by rw [hθsq]; exact inv_le_one_of_one_le₀ hs1) 1
    rw [Nat.cast_one, one_mul, mul_one, hθsq, inv_eq_one_div] at h
    exact h
  have h1_nn : 0 ≤ 1 - 1 / s := by
    have : 1 / s ≤ 1 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs5
    linarith
  have h2_nn : 0 ≤ 1 - 2 / s := by
    have : 2 / s ≤ 2 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs5
    linarith
  have h4_nn : 0 ≤ 1 - 4 / s := by
    have : 4 / s ≤ 4 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs5
    linarith
  have h5_nn : 0 ≤ 1 - 5 / s := by
    have : 5 / s ≤ 1 := (div_le_one hs0).mpr hs5
    linarith
  have h3_nn : 0 ≤ 1 - 3 / s := by
    have : 3 / s ≤ 3 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs5
    linarith
  have hF₁₂ : 1 - 5 / s ≤
      Real.cos (θ / ((k₁ : ℝ) - 1)) ^ (2 * (k₁ - 1)) *
        Real.cos ((Real.pi / 2 - θ) / (k₂ : ℝ)) ^ (2 * k₂) := by
    have hmul := mul_le_mul hF₁ hF₂ h4_nn (h1_nn.trans hF₁)
    have hlin : 1 - 5 / s ≤ (1 - 1 / s) * (1 - 4 / s) := by
      have hge :=
        one_sub_mul_one_sub_ge (show 0 ≤ 1 / s by positivity) (show 0 ≤ 4 / s by positivity)
      have h5 : 1 - (1 / s + 4 / s) = 1 - 5 / s := by ring
      exact h5 ▸ hge
    exact hlin.trans hmul
  have hF₃ : 1 - 3 / s ≤ ((k₁ : ℝ) - 1) / ((k₁ : ℝ) + (k₂ : ℝ)) * Real.cos θ ^ 2 := by
    have hmul := mul_le_mul hfrac hcos_sq h1_nn (h2_nn.trans hfrac)
    have hlin : 1 - 3 / s ≤ (1 - 2 / s) * (1 - 1 / s) := by
      have hge :=
        one_sub_mul_one_sub_ge (show 0 ≤ 2 / s by positivity) (show 0 ≤ 1 / s by positivity)
      have h3 : 1 - (2 / s + 1 / s) = 1 - 3 / s := by ring
      exact h3 ▸ hge
    exact hlin.trans hmul
  have hF_all : 1 - 8 / s ≤
      ((k₁ : ℝ) - 1) / ((k₁ : ℝ) + (k₂ : ℝ)) * Real.cos θ ^ 2 *
        Real.cos (θ / ((k₁ : ℝ) - 1)) ^ (2 * (k₁ - 1)) *
        Real.cos ((Real.pi / 2 - θ) / (k₂ : ℝ)) ^ (2 * k₂) := by
    have hmul := mul_le_mul hF₃ hF₁₂ h5_nn (h3_nn.trans hF₃)
    have hlin : 1 - 8 / s ≤ (1 - 3 / s) * (1 - 5 / s) := by
      have hge :=
        one_sub_mul_one_sub_ge (show 0 ≤ 3 / s by positivity) (show 0 ≤ 5 / s by positivity)
      have h8 : 1 - (3 / s + 5 / s) = 1 - 8 / s := by ring
      exact h8 ▸ hge
    exact (hlin.trans hmul).trans_eq (by ring)
  let S₀ := adversarialCollection d hd k₁ k₂ θ
  let S : Fin k → RegressionTask d := fun m ↦ S₀ ⟨m.1, by omega⟩
  have hS_mem : S ∈ taskCollectionSet k d := by
    have hmem0 := adversarialCollection_mem_taskCollectionSet d hd k₁ k₂ θ
    rw [mem_taskCollectionSet_iff, isAdmissibleCollection_iff, hasBoundedData_iff,
      isJointlyRealizable_iff] at hmem0 ⊢
    rcases hmem0 with ⟨hB, w_star, hw1, hw⟩
    exact ⟨fun m ↦ hB ⟨m.1, by omega⟩, ⟨w_star, hw1, fun m ↦ hw ⟨m.1, by omega⟩⟩⟩
  have hfor_eq :
      forgetting (identityOrdering (k₁ + k₂) (by omega)) S₀ (k₁ + k₂) =
        forgetting (identityOrdering k (by omega)) S k := by
    have hlhs :
        forgetting (identityOrdering (k₁ + k₂) (by omega)) S₀ (k₁ + k₂) =
          forgetting (identityOrdering (k₁ + k₂) (by omega)) S₀ k :=
      congrArg (forgetting (identityOrdering (k₁ + k₂) (by omega)) S₀) hsum
    rw [hlhs]
    refine forgetting_congr_lt _ _ _ _ k fun t ht ↦ ?_
    rw [identityOrdering_of_lt (by omega) (by omega), identityOrdering_of_lt (by omega) ht]
  refine ⟨S, hS_mem, ?_⟩
  rw [← hfor_eq]
  exact hF_all.trans (forgetting_adversarialCollection_ge d hd hk₁_ge hk₂_ge hθ₀ hθ₁)

/-- Explicit uniform upper bound `1 - worstCaseForgetting d (identityOrdering k _) k ≤ 8 / √k`
for all `d ≥ 2` and `k ≥ 25`. -/
theorem one_sub_worstCaseForgetting_identity_le {d : ℕ} (hd : 2 ≤ d)
    {k : ℕ} (hk : 25 ≤ k) :
    1 - worstCaseForgetting d (identityOrdering k (by omega)) k ≤ 8 / Real.sqrt k := by
  rcases exists_identity_forgetting_ge_one_sub_div_sqrt hd hk with ⟨S, hS, hge⟩
  have hsup :
      forgetting (identityOrdering k (by omega)) S k ≤
        worstCaseForgetting d (identityOrdering k (by omega)) k := by
    rw [worstCaseForgetting_def]
    exact le_csSup (bddAbove_forgetting_image d (identityOrdering k (by omega)) k) ⟨S, hS, rfl⟩
  linarith

/-- Eventual upper bound `1 - worstCaseForgetting d (identityOrdering k _) k ≤ 8 / √k` along
`atTop`. -/
theorem eventually_one_sub_worstCaseForgetting_identity_le {d : ℕ} (hd : 2 ≤ d) :
    ∀ᶠ k in atTop, ∀ hk : 0 < k,
      1 - worstCaseForgetting d (identityOrdering k hk) k ≤ 8 / Real.sqrt k := by
  refine eventually_atTop.mpr ⟨25, fun k hk hkpos ↦ ?_⟩
  exact one_sub_worstCaseForgetting_identity_le hd hk

/-- Eventual strict lower bound showing worst-case identity-order forgetting exceeds `1 / 2`. -/
theorem eventually_worstCaseForgetting_identity_gt_one_half {d : ℕ} (hd : 2 ≤ d) :
    ∀ᶠ k in atTop, ∀ hk : 0 < k,
      (1 / 2 : ℝ) < worstCaseForgetting d (identityOrdering k hk) k := by
  refine eventually_atTop.mpr ⟨257, fun k hk hkpos ↦ ?_⟩
  have hle := one_sub_worstCaseForgetting_identity_le hd (by omega : 25 ≤ k)
  have hsqrt : (16 : ℝ) < Real.sqrt k := by
    have hk_gt : (16 : ℝ) ^ 2 < (k : ℝ) := by norm_num; exact_mod_cast hk
    exact (Real.lt_sqrt (by norm_num)).mpr hk_gt
  have h8 : 8 / Real.sqrt k < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

/-- Theorem `thm:worst_case` (`04b_maximal_forgetting.tex:78–99`): under the identity ordering
over `T = k` tasks, `1 - sup_{S ∈ 𝒮_k} F_{τ, S}(k) = O(1 / √k)`. -/
theorem one_sub_worstCaseForgetting_identity_isBigO {d : ℕ} (hd : 2 ≤ d) :
    (fun k : ℕ ↦
        if hk : 0 < k then 1 - worstCaseForgetting d (identityOrdering k hk) k else 0) =O[atTop]
      (fun k : ℕ ↦ (Real.sqrt k)⁻¹) := by
  refine Asymptotics.IsBigO.of_bound 8 ?_
  refine eventually_atTop.mpr ⟨25, fun k hk ↦ ?_⟩
  have hkpos : 0 < k := by omega
  simp only [hkpos, ↓reduceDIte]
  have hnn : 0 ≤ 1 - worstCaseForgetting d (identityOrdering k hkpos) k :=
    sub_nonneg.mpr (worstCaseForgetting_le_one d (identityOrdering k hkpos) k)
  have hinv_nn : 0 ≤ (Real.sqrt k)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hinv_nn, ← div_eq_mul_inv]
  exact one_sub_worstCaseForgetting_identity_le hd hk

/-- Worst-case forgetting under the `T = k` identity ordering converges to `1` as `k → ∞`. -/
theorem tendsto_worstCaseForgetting_identity_one {d : ℕ} (hd : 2 ≤ d) :
    Tendsto
      (fun k : ℕ ↦ if hk : 0 < k then worstCaseForgetting d (identityOrdering k hk) k else 0)
      atTop (𝓝 1) := by
  have hinv : Tendsto (fun k : ℕ ↦ (Real.sqrt k)⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hsub :
      Tendsto
        (fun k : ℕ ↦
          if hk : 0 < k then 1 - worstCaseForgetting d (identityOrdering k hk) k else 0)
        atTop (𝓝 0) :=
    (one_sub_worstCaseForgetting_identity_isBigO hd).trans_tendsto hinv
  have h1sub :
      Tendsto
        (fun k : ℕ ↦
          1 - (if hk : 0 < k then 1 - worstCaseForgetting d (identityOrdering k hk) k else 0))
        atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hsub
  refine h1sub.congr' ?_
  refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
  have hkpos : 0 < k := by omega
  simp only [hkpos, ↓reduceDIte]
  ring

/-- Forgetting under the `T = k` identity ordering is catastrophic: worst-case forgetting does not
converge to `0`. -/
theorem not_tendsto_worstCaseForgetting_identity_zero {d : ℕ} (hd : 2 ≤ d) :
    ¬ Tendsto
      (fun k : ℕ ↦ if hk : 0 < k then worstCaseForgetting d (identityOrdering k hk) k else 0)
      atTop (𝓝 0) := by
  intro h0
  have hEq := tendsto_nhds_unique (tendsto_worstCaseForgetting_identity_one hd) h0
  norm_num at hEq

end WorstCaseAsymptotics

/-! ### Sharpness boundary `d ≤ 1` -/

section DimensionSharpness

/-- When `d ≤ 1`, forgetting vanishes identically for every realizable task collection and every
ordering. -/
theorem forgetting_eq_zero_of_dim_le_one {T d : ℕ} (hd : d ≤ 1) (τ : ℕ → Fin T)
    {S : Fin T → RegressionTask d} (hS : IsRealizable S) (k : ℕ) :
    forgetting τ S k = 0 := by
  rw [isRealizable_iff] at hS
  rcases hS with ⟨w_star, hw⟩
  rw [forgetting_eq_sum_opMap_iterNullProj τ hw k]
  have hsum : ∑ t ∈ Finset.range k, ‖(S (τ t)).opMap (iterNullProj τ S k w_star)‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [Finset.mem_range] at ht
    by_cases hop : (S (τ t)).opMap = 0
    · simp [hop]
    · have hrank_ge : 1 ≤ (S (τ t)).rank := by
        rw [RegressionTask.rank_eq_finrank_range_opMap]
        by_contra hlt
        have hfin0 : Module.finrank ℝ (S (τ t)).opMap.range = 0 := by omega
        have hbot : (S (τ t)).opMap.range = ⊥ :=
          (Submodule.finrank_eq_zero.mp hfin0)
        exact hop (ContinuousLinearMap.ext fun x ↦ by
          have : (S (τ t)).opMap x ∈ (⊥ : Submodule ℝ _) := hbot ▸ ⟨x, rfl⟩
          simpa using this)
      have hnull_fin : Module.finrank ℝ (S (τ t)).nullSpace = 0 := by
        have hadd := (S (τ t)).rank_add_finrank_nullSpace
        omega
      have hnull_bot : (S (τ t)).nullSpace = ⊥ := Submodule.finrank_eq_zero.mp hnull_fin
      have hproj_zero : (S (τ t)).nullProj = 0 := by
        rw [RegressionTask.nullProj_eq_starProjection, hnull_bot]
        exact ContinuousLinearMap.ext fun x ↦ by simp
      have hk_split : k = t + 1 + (k - (t + 1)) := by omega
      have hiter_zero : iterNullProj τ S k w_star = 0 := by
        rw [iterNullProj_def, hk_split, prefixProd_add, ContinuousLinearMap.comp_apply,
          prefixProd_succ, ContinuousLinearMap.comp_apply, hproj_zero,
          zero_apply, map_zero]
      rw [hiter_zero, map_zero, norm_zero, sq, mul_zero]
  rw [hsum, mul_zero]

/-- Sharpness of `2 ≤ d`: when `d ≤ 1`, worst-case forgetting vanishes for every ordering `τ` and
every `k`. -/
theorem worstCaseForgetting_eq_zero_of_dim_le_one {T d : ℕ} (hd : d ≤ 1)
    (τ : ℕ → Fin T) (k : ℕ) :
    worstCaseForgetting d τ k = 0 := by
  rw [worstCaseForgetting_def]
  have hconst :
      (fun S ↦ forgetting τ S k) '' taskCollectionSet T d = {0} := by
    ext r
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨S, hS, rfl⟩
      rw [mem_taskCollectionSet_iff, isAdmissibleCollection_iff] at hS
      exact forgetting_eq_zero_of_dim_le_one hd τ hS.2.isRealizable k
    · rintro rfl
      obtain ⟨S, hS⟩ := nonempty_taskCollectionSet T d
      have hS' := hS
      rw [mem_taskCollectionSet_iff, isAdmissibleCollection_iff] at hS'
      exact ⟨S, hS, forgetting_eq_zero_of_dim_le_one hd τ hS'.2.isRealizable k⟩
  rw [hconst, csSup_singleton]

/-- Sharpness of `2 ≤ d` specifically for `identityOrdering`: when `d ≤ 1`,
`worstCaseForgetting d (identityOrdering k hk) k = 0` for all `k ≥ 1`. -/
theorem worstCaseForgetting_identity_eq_zero_of_dim_le_one {d : ℕ} (hd : d ≤ 1)
    (k : ℕ) (hk : 0 < k) :
    worstCaseForgetting d (identityOrdering k hk) k = 0 :=
  worstCaseForgetting_eq_zero_of_dim_le_one hd (identityOrdering k hk) k

end DimensionSharpness

end Papers.arxiv_2205_09588

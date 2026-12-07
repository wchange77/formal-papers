module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liza Babaoglu, Shuangyi Chen, Ashish
   Khisti, "Multi-Bitwidth Quantization for LLMs Using Additive Codebooks", arXiv:2606.12876
   (v2), https://arxiv.org/abs/2606.12876v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Exact-Rate Euclidean Ball Covering

Elementary geometric ball covering for operational `K`-stage Gaussian successive refinement in
*Multi-Bitwidth Quantization for LLMs Using Additive Codebooks* (`arXiv:2606.12876v2`), proved
under standard Lean axioms without Gamma asymptotics.

## Main results

- `Papers.arxiv_2606_12876.eventually_exists_ball_covering_euclidean`
- `Papers.arxiv_2606_12876.eventually_exists_ball_covering_pi`
- `Papers.arxiv_2606_12876.eventually_exists_sq_ball_covering_pi`
-/

public section

namespace Papers.arxiv_2606_12876

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Part 1: Exact-Rate Euclidean Ball Covering -/

private lemma norm_single_zero (m : ℕ) :
    ‖EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (ι := Fin (m + 1)) (𝕜 := ℝ)).1 0

private lemma exists_linearIsometryEquiv_single_zero (m : ℕ)
    (u : EuclideanSpace ℝ (Fin (m + 1))) (hu : ‖u‖ = 1) :
    ∃ U : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)),
      U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = u := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let e₀ : E := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := norm_single_zero m
  by_cases h : u = e₀
  · exact ⟨LinearIsometryEquiv.refl ℝ E, h.symm⟩
  · let w : E := u - e₀
    have hw_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    let L : E →ₗ[ℝ] E :=
      { toFun := fun v ↦ v - (2 * ⟪w, v⟫ / ‖w‖ ^ 2) • w
        map_add' := fun x y ↦ by simp only [inner_add_right, mul_add, add_div, add_smul]; abel
        map_smul' := fun c x ↦ by
          simp only [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]; congr 2; ring }
    have hL_inner : ∀ v : E, ⟪w, L v⟫ = -⟪w, v⟫ := fun v ↦ by
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
      field_simp [hw_ne]; ring
    have hL_inv : Function.Involutive L := fun v ↦ by
      change L v - (2 * ⟪w, L v⟫ / ‖w‖ ^ 2) • w = v
      rw [hL_inner]
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, mul_neg, neg_div, neg_smul, sub_neg_eq_add,
        sub_add_cancel]
    have hL_norm : ∀ v : E, ‖L v‖ = ‖v‖ := fun v ↦ by
      have hsq : ‖L v‖ ^ 2 = ‖v‖ ^ 2 := by
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_comm v w]
        field_simp [hw_ne]; ring
      nlinarith [norm_nonneg (L v), norm_nonneg v]
    refine ⟨{ toLinearEquiv := LinearEquiv.ofInvolutive L hL_inv, norm_map' := hL_norm }, ?_⟩
    change e₀ - (2 * ⟪w, e₀⟫ / ‖w‖ ^ 2) • w = u
    have hcoeff : 2 * ⟪w, e₀⟫ / ‖w‖ ^ 2 = -1 := by
      rw [div_eq_iff (pow_ne_zero 2 hw_ne)]
      have h1 : ‖w‖ ^ 2 = 2 - 2 * ⟪u, e₀⟫ := by
        rw [show w = u - e₀ from rfl, norm_sub_sq_real, hu, he₀]; ring
      have h2 : ⟪w, e₀⟫ = ⟪u, e₀⟫ - 1 := by
        rw [show w = u - e₀ from rfl, inner_sub_left, real_inner_self_eq_norm_sq, he₀]; ring
      linarith
    rw [hcoeff]; simp [w]

private def stdCyl (m : ℕ) (η s : ℝ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {z | |z 0| ≤ η ∧ ∑ j : Fin m, (z j.succ) ^ 2 ≤ s ^ 2}

private lemma norm_sq_euclidean_succ {m : ℕ} (v : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + ∑ j : Fin m, (v j.succ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp only [Real.norm_eq_abs, sq_abs]

private lemma volume_stdCyl (m : ℕ) {η s : ℝ} (hs : 0 ≤ s) :
    volume (stdCyl m η s) =
      ENNReal.ofReal (2 * η) *
        (ENNReal.ofReal (s ^ m) *
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)) := by
  let Φ : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin m) :=
    (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans <|
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).trans <|
        MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
          (MeasurableEquiv.toLp 2 (Fin m → ℝ))
  have hΦ : MeasurePreserving Φ volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).trans <|
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).trans <|
        (MeasurePreserving.id volume).prod
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm
  have hpre : stdCyl m η s =
      Φ ⁻¹' (Set.Icc (-η) η ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) s) := by
    ext z
    simp only [stdCyl, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_Icc,
      Metric.mem_closedBall, dist_zero_right]
    change |z 0| ≤ η ∧ ∑ j : Fin m, (z j.succ) ^ 2 ≤ s ^ 2 ↔
      (-η ≤ z 0 ∧ z 0 ≤ η) ∧ ‖(Φ z).2‖ ≤ s
    rw [abs_le]
    refine and_congr Iff.rfl ?_
    have hnorm : ‖(Φ z).2‖ ^ 2 = ∑ j : Fin m, (z j.succ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by
        change ‖z j.succ‖ ^ 2 = (z j.succ) ^ 2; rw [Real.norm_eq_abs, sq_abs]
    exact ⟨fun hsum ↦ by nlinarith [norm_nonneg (Φ z).2],
      fun hle ↦ hnorm ▸ pow_le_pow_left₀ (norm_nonneg _) hle 2⟩
  rw [hpre, hΦ.measure_preimage_emb Φ.measurableEmbedding, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc,
    Measure.addHaar_closedBall' volume (0 : EuclideanSpace ℝ (Fin m)) hs,
    finrank_euclideanSpace_fin]
  congr 2; ring

private lemma volume_unitBall_succ_le (m : ℕ) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ≤
      ENNReal.ofReal 2 * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) := by
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ⊆ stdCyl m 1 1 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hsq : (z 0) ^ 2 + ∑ j : Fin m, (z j.succ) ^ 2 ≤ 1 := by
      rw [← norm_sq_euclidean_succ]; nlinarith [norm_nonneg z]
    have hsum_nn : 0 ≤ ∑ j : Fin m, (z j.succ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, by nlinarith [sq_nonneg (z 0)]⟩
  exact (measure_mono hsub).trans (by rw [volume_stdCyl m zero_le_one]; simp)

private lemma cyl_real_bounds {R₁ R₂' ρ α η s r t u : ℝ}
    (hR₁ : 0 < R₁) (hρsq : ρ ^ 2 = R₁ ^ 2 - R₂' ^ 2) (hα : α = ρ ^ 2 / R₁ ^ 2)
    (hη0 : 0 ≤ η) (hηR₁ : η ≤ R₁) (hssq : s ^ 2 = ρ ^ 2 * R₂' ^ 2 / R₁ ^ 2 - 3 * R₁ * η)
    (hr0 : 0 ≤ r) (hrR₁ : r ≤ R₁) (ht : |t| ≤ η) (hu : u ≤ s ^ 2) :
    (α * r + t) ^ 2 + u ≤ ρ ^ 2 ∧ ((α - 1) * r + t) ^ 2 + u ≤ R₂' ^ 2 := by
  have hR₁2 : R₁ ^ 2 ≠ 0 := pow_ne_zero 2 hR₁.ne'
  have hα_nn : 0 ≤ α := by rw [hα]; positivity
  have h1α_eq : 1 - α = R₂' ^ 2 / R₁ ^ 2 := by rw [hα, hρsq]; field_simp [hR₁2]; ring
  have h1α_nn : 0 ≤ 1 - α := by rw [h1α_eq]; positivity
  have hpyth₁ : (α * R₁) ^ 2 + ρ ^ 2 * R₂' ^ 2 / R₁ ^ 2 = ρ ^ 2 := by
    rw [hα]; field_simp [hR₁2]; nlinarith [hρsq]
  have hpyth₂ : ((1 - α) * R₁) ^ 2 + ρ ^ 2 * R₂' ^ 2 / R₁ ^ 2 = R₂' ^ 2 := by
    rw [h1α_eq]; field_simp [hR₁2]; nlinarith [hρsq]
  have hsq1 : (α * r + t) ^ 2 ≤ (α * R₁ + η) ^ 2 :=
    sq_abs (α * r + t) ▸ pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans <| by
      rw [abs_of_nonneg (mul_nonneg hα_nn hr0)]
      exact add_le_add (mul_le_mul_of_nonneg_left hrR₁ hα_nn) ht) 2
  have hsq2 : ((α - 1) * r + t) ^ 2 ≤ ((1 - α) * R₁ + η) ^ 2 :=
    sq_abs ((α - 1) * r + t) ▸ pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans <| by
      rw [abs_mul, abs_of_nonpos (by linarith : α - 1 ≤ 0), neg_sub, abs_of_nonneg hr0]
      exact add_le_add (mul_le_mul_of_nonneg_left hrR₁ h1α_nn) ht) 2
  have hlin1 : 2 * α * R₁ * η + η ^ 2 ≤ 3 * R₁ * η := by
    nlinarith [mul_nonneg hα_nn hη0, mul_nonneg h1α_nn hη0]
  have hlin2 : 2 * (1 - α) * R₁ * η + η ^ 2 ≤ 3 * R₁ * η := by
    nlinarith [mul_nonneg hα_nn hη0, mul_nonneg h1α_nn hη0]
  exact ⟨by linarith, by linarith⟩

private lemma cyl_subset_lens {m : ℕ} {R₁ R₂' ρ α η s : ℝ}
    (hR₁ : 0 < R₁) (hρ : 0 < ρ) (hR₂' : 0 < R₂')
    (hρsq : ρ ^ 2 = R₁ ^ 2 - R₂' ^ 2) (hα : α = ρ ^ 2 / R₁ ^ 2)
    (hη0 : 0 ≤ η) (hηR₁ : η ≤ R₁)
    (hssq : s ^ 2 = ρ ^ 2 * R₂' ^ 2 / R₁ ^ 2 - 3 * R₁ * η)
    (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : ‖x‖ ≤ R₁) :
    ∃ U : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)),
      (fun z ↦ α • x + U z) '' stdCyl m η s ⊆
        Metric.closedBall 0 ρ ∩ Metric.closedBall x R₂' := by
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  obtain ⟨u, hu_norm, hu_eq⟩ :
      ∃ u : EuclideanSpace ℝ (Fin (m + 1)), ‖u‖ = 1 ∧ x = ‖x‖ • u := by
    by_cases hx0 : x = 0
    · exact ⟨e₀, norm_single_zero m, by simp [hx0]⟩
    · exact ⟨‖x‖⁻¹ • x,
        by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)],
        by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_smul]⟩
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_single_zero m u hu_norm
  refine ⟨U, ?_⟩
  rintro y ⟨z, ⟨hz0, hzsum⟩, rfl⟩
  have hnorm_shift : ∀ c : ℝ,
      ‖U (c • e₀ + z)‖ ^ 2 = (c + z 0) ^ 2 + ∑ j : Fin m, (z j.succ) ^ 2 := fun c ↦ by
    rw [U.norm_map, norm_add_sq_real, norm_smul, Real.norm_eq_abs, norm_single_zero, mul_one,
      sq_abs, inner_smul_left, starRingEnd_apply, star_trivial,
      EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul,
      norm_sq_euclidean_succ z]
    ring
  have hy_eq : α • x + U z = U ((α * ‖x‖) • e₀ + z) := by
    rw [map_add, map_smul, hU, mul_smul, ← hu_eq]
  have hyx_eq : (α • x + U z) - x = U (((α - 1) * ‖x‖) • e₀ + z) := by
    rw [map_add, map_smul, hU, mul_smul, ← hu_eq, sub_smul, one_smul]; abel
  obtain ⟨hb1, hb2⟩ :=
    cyl_real_bounds hR₁ hρsq hα hη0 hηR₁ hssq (norm_nonneg x) hx hz0 hzsum
  have hy_sq : ‖α • x + U z‖ ^ 2 ≤ ρ ^ 2 := by rw [hy_eq, hnorm_shift]; exact hb1
  have hyx_sq : ‖(α • x + U z) - x‖ ^ 2 ≤ R₂' ^ 2 := by rw [hyx_eq, hnorm_shift]; exact hb2
  exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg (α • x + U z)],
    by rw [Metric.mem_closedBall, dist_eq_norm]; nlinarith [norm_nonneg ((α • x + U z) - x)]⟩

private lemma uniform_ball_measure_ge {m : ℕ} {R₁ R₂' ρ α η s : ℝ}
    (hR₁ : 0 < R₁) (hρ : 0 < ρ) (hR₂' : 0 < R₂')
    (hρsq : ρ ^ 2 = R₁ ^ 2 - R₂' ^ 2) (hα : α = ρ ^ 2 / R₁ ^ 2)
    (hη : 0 < η) (hηR₁ : η ≤ R₁)
    (hs : 0 < s) (hssq : s ^ 2 = ρ ^ 2 * R₂' ^ 2 / R₁ ^ 2 - 3 * R₁ * η) :
    let E := EuclideanSpace ℝ (Fin (m + 1))
    let μ_ball : Measure E :=
      (volume (Metric.closedBall (0 : E) ρ))⁻¹ • volume.restrict (Metric.closedBall (0 : E) ρ)
    IsProbabilityMeasure μ_ball ∧
      ∀ x : E, ‖x‖ ≤ R₁ →
        ENNReal.ofReal ((η / ρ) * (s / ρ) ^ m) ≤ μ_ball (Metric.closedBall x R₂') := by
  intro E μ_ball
  have hvol_pos : 0 < volume (Metric.closedBall (0 : E) ρ) :=
    lt_of_lt_of_le (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hρ⟩)
      (measure_mono Metric.ball_subset_closedBall)
  have hvol_lt : volume (Metric.closedBall (0 : E) ρ) < ⊤ :=
    (isCompact_closedBall (0 : E) ρ).measure_lt_top
  refine ⟨⟨by simp only [μ_ball, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
              exact ENNReal.inv_mul_cancel hvol_pos.ne' hvol_lt.ne⟩, fun x hx ↦ ?_⟩
  obtain ⟨U, hU⟩ := cyl_subset_lens hR₁ hρ hR₂' hρsq hα hη.le hηR₁ hssq x hx
  let f : E ≃ᵐ E := U.toMeasurableEquiv.trans (MeasurableEquiv.addLeft (α • x))
  have hf : MeasurePreserving f volume volume :=
    (LinearIsometryEquiv.measurePreserving U).trans (measurePreserving_add_left volume (α • x))
  have hvol_img : volume ((fun z ↦ α • x + U z) '' stdCyl m η s) = volume (stdCyl m η s) := by
    have hfun : (fun z ↦ α • x + U z) = ⇑f := rfl
    rw [hfun, f.image_eq_preimage_symm, hf.symm.measure_preimage_emb f.symm.measurableEmbedding]
  have hvol_ball : volume (Metric.closedBall (0 : E) ρ) =
      ENNReal.ofReal (ρ ^ (m + 1)) * volume (Metric.closedBall (0 : E) 1) := by
    rw [Measure.addHaar_closedBall' volume (0 : E) hρ.le, finrank_euclideanSpace_fin]
  have hprod :
      ENNReal.ofReal ((η / ρ) * (s / ρ) ^ m) * volume (Metric.closedBall (0 : E) ρ) ≤
        volume (Metric.closedBall x R₂' ∩ Metric.closedBall (0 : E) ρ) := by
    have halg : (η / ρ) * (s / ρ) ^ m * ρ ^ (m + 1) = η * s ^ m := by
      rw [div_pow, pow_succ]; field_simp [hρ.ne', pow_ne_zero m hρ.ne']
    calc ENNReal.ofReal ((η / ρ) * (s / ρ) ^ m) * volume (Metric.closedBall (0 : E) ρ)
        = ENNReal.ofReal (η * s ^ m) * volume (Metric.closedBall (0 : E) 1) := by
          rw [hvol_ball, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), halg]
      _ ≤ ENNReal.ofReal (η * s ^ m) *
            (ENNReal.ofReal 2 * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)) :=
          mul_le_mul_of_nonneg_left (volume_unitBall_succ_le m) zero_le
      _ = volume (stdCyl m η s) := by
          rw [volume_stdCyl m hs.le, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
      _ ≤ volume (Metric.closedBall (0 : E) ρ ∩ Metric.closedBall x R₂') :=
          hvol_img ▸ measure_mono hU
      _ = volume (Metric.closedBall x R₂' ∩ Metric.closedBall (0 : E) ρ) := by rw [Set.inter_comm]
  calc ENNReal.ofReal ((η / ρ) * (s / ρ) ^ m)
      = (volume (Metric.closedBall (0 : E) ρ))⁻¹ *
          (ENNReal.ofReal ((η / ρ) * (s / ρ) ^ m) * volume (Metric.closedBall (0 : E) ρ)) := by
        rw [mul_left_comm, ENNReal.inv_mul_cancel hvol_pos.ne' hvol_lt.ne, mul_one]
    _ ≤ μ_ball (Metric.closedBall x R₂') := by
        simpa only [μ_ball, smul_apply, smul_eq_mul,
          Measure.restrict_apply Metric.isClosed_closedBall.measurableSet] using
          mul_le_mul_of_nonneg_left hprod zero_le

private lemma exists_gamma_net (m : ℕ) {R₁ γ : ℝ} (hR₁ : 0 < R₁) (hγ : 0 < γ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin (m + 1))),
      (S.card : ℝ) ≤ ((2 * R₁ + γ) / γ) ^ (m + 1) ∧
      (∀ x ∈ S, ‖x‖ ≤ R₁) ∧
      (∀ y : EuclideanSpace ℝ (Fin (m + 1)), ‖y‖ ≤ R₁ → ∃ x ∈ S, ‖y - x‖ ≤ γ) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hpack : ∀ S : Finset E, (∀ x ∈ S, ‖x‖ ≤ R₁) →
      (S : Set E).Pairwise (fun x y ↦ γ < ‖x - y‖) →
      (S.card : ℝ) ≤ ((2 * R₁ + γ) / γ) ^ (m + 1) := by
    intro S hS hsep
    have hdisj : (S : Set E).PairwiseDisjoint (fun x ↦ Metric.ball x (γ / 2)) := by
      intro x hx y hy hxy
      rw [Function.onFun, Set.disjoint_left]
      intro z hzx hzy
      rw [Metric.mem_ball, dist_eq_norm] at hzx hzy
      linarith [hsep hx hy hxy,
        show ‖x - y‖ ≤ ‖z - x‖ + ‖z - y‖ by simpa [norm_sub_rev] using norm_add_le (x - z) (z - y)]
    have hsub : (⋃ x ∈ S, Metric.ball x (γ / 2)) ⊆ Metric.ball (0 : E) (R₁ + γ / 2) := by
      intro z hz
      simp only [Set.mem_iUnion] at hz
      rcases hz with ⟨x, hx, hzx⟩
      rw [Metric.mem_ball, dist_eq_norm] at hzx
      rw [Metric.mem_ball, dist_zero_right]
      linarith [hS x hx, show ‖z‖ ≤ ‖z - x‖ + ‖x‖ by simpa using norm_add_le (z - x) x]
    have hmeas_le :
        ∑ x ∈ S, volume (Metric.ball x (γ / 2)) ≤ volume (Metric.ball (0 : E) (R₁ + γ / 2)) := by
      rw [← measure_biUnion_finset hdisj (fun _ _ ↦ Metric.isOpen_ball.measurableSet)]
      exact measure_mono hsub
    have hvol1_pos : 0 < volume (Metric.ball (0 : E) 1) :=
      Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
    have hvol1_lt : volume (Metric.ball (0 : E) 1) < ⊤ :=
      lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
        (isCompact_closedBall (0 : E) 1).measure_lt_top
    have hlhs : ∑ x ∈ S, volume (Metric.ball x (γ / 2)) =
        volume (Metric.ball (0 : E) 1) * ENNReal.ofReal ((S.card : ℝ) * (γ / 2) ^ (m + 1)) := by
      rw [Finset.sum_congr rfl fun x _ ↦ by
            rw [Measure.addHaar_ball volume x (by positivity), finrank_euclideanSpace_fin],
        Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, mul_comm]
    have hrhs : volume (Metric.ball (0 : E) (R₁ + γ / 2)) =
        volume (Metric.ball (0 : E) 1) * ENNReal.ofReal ((R₁ + γ / 2) ^ (m + 1)) := by
      rw [Measure.addHaar_ball volume (0 : E) (by positivity), finrank_euclideanSpace_fin,
        mul_comm]
    rw [hlhs, hrhs] at hmeas_le
    have hreal : (S.card : ℝ) * (γ / 2) ^ (m + 1) ≤ (R₁ + γ / 2) ^ (m + 1) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
        ((ENNReal.mul_le_mul_iff_right hvol1_pos.ne' hvol1_lt.ne).mp hmeas_le)
    rw [← show (R₁ + γ / 2) / (γ / 2) = (2 * R₁ + γ) / γ by field_simp [hγ.ne'], div_pow]
    exact (le_div_iff₀ (by positivity)).mpr hreal
  let Nmax : ℕ := Nat.floor (((2 * R₁ + γ) / γ) ^ (m + 1))
  let Valid : ℕ → Prop := fun k ↦
    ∃ S : Finset E, (∀ x ∈ S, ‖x‖ ≤ R₁) ∧
      (S : Set E).Pairwise (fun x y ↦ γ < ‖x - y‖) ∧ S.card = k
  classical
  let Ks : Finset ℕ := (Finset.range (Nmax + 1)).filter Valid
  have h0 : 0 ∈ Ks :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), ⟨∅, by simp, by simp, rfl⟩⟩
  let kmax : ℕ := Ks.max' ⟨0, h0⟩
  obtain ⟨S, hS, hsep, hcard⟩ := (Finset.mem_filter.mp (Finset.max'_mem Ks ⟨0, h0⟩)).2
  refine ⟨S, hpack S hS hsep, hS, fun y hy ↦ ?_⟩
  by_contra hno
  push Not at hno
  have hy_not_mem : y ∉ S := fun hyS ↦ by
    have := hno y hyS; simp only [sub_self, norm_zero] at this; linarith
  have hS' : ∀ x ∈ insert y S, ‖x‖ ≤ R₁ := fun x hx ↦
    (Finset.mem_insert.mp hx).elim (· ▸ hy) (hS x)
  have hsep' : (↑(insert y S) : Set E).Pairwise (fun a b ↦ γ < ‖a - b‖) := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Set.mem_insert_iff] at ha hb
    rcases ha with rfl | haS <;> rcases hb with rfl | hbS
    · exact absurd rfl hab
    · exact hno b hbS
    · rw [norm_sub_rev]; exact hno a haS
    · exact hsep haS hbS hab
  have hcard' : (insert y S).card = kmax + 1 := by
    rw [Finset.card_insert_of_notMem hy_not_mem, hcard]
  have hmem' : kmax + 1 ∈ Ks := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hcard' ▸ hpack _ hS' hsep'))),
      ⟨insert y S, hS', hsep', hcard'⟩⟩
  have hle_max := Finset.le_max' Ks (kmax + 1) hmem'
  omega

private lemma eventually_pow_mul_exp_neg_lt_one {B c a : ℝ}
    (hB : 1 < B) (hc : 0 < c) (ha : 1 < a) :
    ∀ᶠ n : ℕ in Filter.atTop, B ^ n * Real.exp (-c * a ^ n) < 1 := by
  have hlogB : 0 < Real.log B := Real.log_pos hB
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt 1 ha).eventually
    (gt_mem_nhds (div_pos hc hlogB))] with n hn
  have hpow : 0 < a ^ n := pow_pos (by linarith) n
  have hlt : (n : ℝ) * Real.log B < c * a ^ n := by
    simp only [pow_one] at hn
    have h1 := mul_lt_mul_of_pos_right ((div_lt_iff₀ hpow).mp hn) hlogB
    linarith [show (c / Real.log B) * a ^ n * Real.log B = c * a ^ n by field_simp [hlogB.ne']]
  rw [show B ^ n = Real.exp ((n : ℝ) * Real.log B) by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm],
    ← Real.exp_add, Real.exp_lt_one_iff]
  linarith

private lemma prob_method_covering {m M : ℕ} {R₁ R₂ R₂' γ p : ℝ}
    (hR₁ : 0 ≤ R₁) (hp : 0 < p) (hsum : γ + R₂' = R₂)
    {μ_ball : Measure (EuclideanSpace ℝ (Fin (m + 1)))} [IsProbabilityMeasure μ_ball]
    (hball_ge : ∀ x : EuclideanSpace ℝ (Fin (m + 1)), ‖x‖ ≤ R₁ →
      ENNReal.ofReal p ≤ μ_ball (Metric.closedBall x R₂'))
    {S : Finset (EuclideanSpace ℝ (Fin (m + 1)))}
    (hS_in : ∀ x ∈ S, ‖x‖ ≤ R₁)
    (hS_cover : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), ‖y‖ ≤ R₁ → ∃ x ∈ S, ‖y - x‖ ≤ γ)
    (hlt_real : (S.card : ℝ) * Real.exp (-(M : ℝ) * p) < 1) :
    ∃ C : Fin M → EuclideanSpace ℝ (Fin (m + 1)),
      ∀ y : EuclideanSpace ℝ (Fin (m + 1)), ‖y‖ ≤ R₁ → ∃ k : Fin M, ‖y - C k‖ ≤ R₂ := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hp_le1 : p ≤ 1 :=
    ENNReal.ofReal_le_one.mp (le_trans (hball_ge 0 (by simpa)) prob_le_one)
  let P : Measure (Fin M → E) := Measure.pi (fun _ : Fin M ↦ μ_ball)
  let bad : E → Set (Fin M → E) :=
    fun x ↦ Set.pi Set.univ (fun _ : Fin M ↦ (Metric.closedBall x R₂')ᶜ)
  have hbad_le : ∀ x ∈ S, P (bad x) ≤ ENNReal.ofReal (Real.exp (-(M : ℝ) * p)) := by
    intro x hx
    have hcomp : μ_ball (Metric.closedBall x R₂')ᶜ ≤ ENNReal.ofReal (1 - p) := by
      rw [prob_compl_eq_one_sub Metric.isClosed_closedBall.measurableSet,
        ENNReal.ofReal_sub _ hp.le, ENNReal.ofReal_one]
      exact tsub_le_tsub_left (hball_ge x (hS_in x hx)) 1
    have h1p_exp : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    calc P (bad x) = (μ_ball (Metric.closedBall x R₂')ᶜ) ^ M := by simp [P, bad, Measure.pi_pi]
      _ ≤ (ENNReal.ofReal (1 - p)) ^ M := pow_le_pow_left' hcomp M
      _ = ENNReal.ofReal ((1 - p) ^ M) := (ENNReal.ofReal_pow (by linarith) M).symm
      _ ≤ ENNReal.ofReal ((Real.exp (-p)) ^ M) :=
          ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) h1p_exp M)
      _ = ENNReal.ofReal (Real.exp (-(M : ℝ) * p)) := by rw [← Real.exp_nat_mul]; congr 2; ring
  have hunion_lt : P (⋃ x ∈ S, bad x) < 1 :=
    calc P (⋃ x ∈ S, bad x)
        ≤ ∑ x ∈ S, P (bad x) := measure_biUnion_finset_le S bad
      _ ≤ ∑ _x ∈ S, ENNReal.ofReal (Real.exp (-(M : ℝ) * p)) := Finset.sum_le_sum hbad_le
      _ = ENNReal.ofReal ((S.card : ℝ) * Real.exp (-(M : ℝ) * p)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ < ENNReal.ofReal 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hlt_real
      _ = 1 := ENNReal.ofReal_one
  obtain ⟨C, hC⟩ : ∃ C : Fin M → E, C ∉ ⋃ x ∈ S, bad x := by
    by_contra hall; push Not at hall
    rw [Set.eq_univ_iff_forall.mpr hall, measure_univ] at hunion_lt; exact lt_irrefl 1 hunion_lt
  refine ⟨C, fun y hy ↦ ?_⟩
  obtain ⟨x, hxS, hxy⟩ := hS_cover y hy
  have hCnot : C ∉ bad x := fun hCx ↦ hC (Set.mem_biUnion hxS hCx)
  simp only [bad, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_compl_iff,
    Metric.mem_closedBall, not_forall, not_not] at hCnot
  obtain ⟨k, hk⟩ := hCnot
  rw [dist_eq_norm, norm_sub_rev] at hk
  have htri : ‖y - C k‖ ≤ ‖y - x‖ + ‖x - C k‖ := by simpa using norm_add_le (y - x) (x - C k)
  exact ⟨k, by linarith⟩

/-- Unscaled exact-rate Euclidean ball covering on `EuclideanSpace ℝ (Fin n)`:
for any radii `0 < R₂ < R₁` and rate slack `ε > 0`, for all sufficiently large `n`, the closed
ball of radius `R₁` is covered by `M ≤ 2^(n * (log₂(R₁ / R₂) + ε))` closed balls of radius `R₂`.
-/
theorem eventually_exists_ball_covering_euclidean {R₁ R₂ ε : ℝ} (hR₂ : 0 < R₂) (hR : R₂ < R₁)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ (M : ℕ) (C : Fin M → EuclideanSpace ℝ (Fin n)),
        1 ≤ M ∧
        (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (Real.logb 2 (R₁ / R₂) + ε)) ∧
        ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ R₁ → ∃ m : Fin M, ‖x - C m‖ ≤ R₂ := by
  have hR₁ : 0 < R₁ := lt_trans hR₂ hR
  let R₂' : ℝ := R₂ * (2 : ℝ) ^ (-(ε / 8))
  have hR₂'_pos : 0 < R₂' := mul_pos hR₂ (Real.rpow_pos_of_pos (by norm_num) _)
  have hR₂'_lt_R₂ : R₂' < R₂ := by
    nlinarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (by linarith : -(ε / 8) < 0)]
  let γ : ℝ := R₂ - R₂'
  have hγ : 0 < γ := sub_pos.mpr hR₂'_lt_R₂
  let ρ : ℝ := Real.sqrt (R₁ ^ 2 - R₂' ^ 2)
  have hρsq_pos : 0 < R₁ ^ 2 - R₂' ^ 2 := by nlinarith
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hρsq_pos
  have hρsq : ρ ^ 2 = R₁ ^ 2 - R₂' ^ 2 := Real.sq_sqrt hρsq_pos.le
  let s₀Sq : ℝ := ρ ^ 2 * R₂' ^ 2 / R₁ ^ 2
  have hs₀Sq : 0 < s₀Sq := by positivity
  let c_gap : ℝ := 1 - (2 : ℝ) ^ (-(ε / 2))
  have hc_gap : 0 < c_gap :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  let η : ℝ := min R₁ (s₀Sq * c_gap / (6 * R₁))
  have hη : 0 < η := lt_min hR₁ (by positivity)
  let sSq : ℝ := s₀Sq - 3 * R₁ * η
  have hsSq_ge : s₀Sq * (2 : ℝ) ^ (-(ε / 2)) < sSq := by
    have hmul := mul_le_mul_of_nonneg_left (min_le_right R₁ (s₀Sq * c_gap / (6 * R₁)))
      (by positivity : 0 ≤ 3 * R₁)
    have h1 : 3 * R₁ * (s₀Sq * c_gap / (6 * R₁)) = s₀Sq * c_gap / 2 := by
      field_simp [hR₁.ne']; ring
    have h2 : s₀Sq * (1 - c_gap) = s₀Sq * (2 : ℝ) ^ (-(ε / 2)) := by simp [c_gap]
    nlinarith
  have hsSq_pos : 0 < sSq :=
    lt_trans (mul_pos hs₀Sq (Real.rpow_pos_of_pos (by norm_num) _)) hsSq_ge
  let s : ℝ := Real.sqrt sSq
  have hs : 0 < s := Real.sqrt_pos.mpr hsSq_pos
  let r : ℝ := Real.logb 2 (R₁ / R₂)
  have hr_pos : 0 < r := Real.logb_pos (by norm_num) ((one_lt_div hR₂).mpr hR)
  have hs_div_ρ : (2 : ℝ) ^ (-(r + 3 * ε / 8)) ≤ s / ρ := by
    have hsq_le : ((R₂' / R₁) * (2 : ℝ) ^ (-(ε / 4))) ^ 2 ≤ (s / ρ) ^ 2 := by
      rw [mul_pow, div_pow, div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _),
        ← Real.rpow_mul (by norm_num), Real.sq_sqrt hsSq_pos.le, le_div_iff₀ (pow_pos hρ 2),
        show -(ε / 4) * (2 : ℕ) = -(ε / 2) by push_cast; ring]
      linarith [show (R₂' ^ 2 / R₁ ^ 2) * (2 : ℝ) ^ (-(ε / 2)) * ρ ^ 2 =
        s₀Sq * (2 : ℝ) ^ (-(ε / 2)) by simp only [s₀Sq]; ring]
    have h1 : (R₂' / R₁) * (2 : ℝ) ^ (-(ε / 4)) ≤ s / ρ := by
      nlinarith [div_nonneg hs.le hρ.le, mul_nonneg (div_nonneg hR₂'_pos.le hR₁.le)
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(ε / 4)))]
    have hlog : (2 : ℝ) ^ (-r) = R₂ / R₁ := by
      rw [Real.rpow_neg (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (div_pos hR₁ hR₂), inv_div]
    have h2 : (R₂' / R₁) * (2 : ℝ) ^ (-(ε / 4)) = (2 : ℝ) ^ (-(r + 3 * ε / 8)) := by
      rw [show (R₂' / R₁) * (2 : ℝ) ^ (-(ε / 4)) =
          (2 : ℝ) ^ (-r) * ((2 : ℝ) ^ (-(ε / 8)) * (2 : ℝ) ^ (-(ε / 4))) by
            rw [hlog]; simp only [R₂']; ring,
        ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; ring
    linarith
  let B : ℝ := (2 * R₁ + γ) / γ; let c : ℝ := η / (2 * ρ); let a : ℝ := (2 : ℝ) ^ (5 * ε / 8)
  have hev_exp := eventually_pow_mul_exp_neg_lt_one ((one_lt_div hγ).mpr (by linarith) : 1 < B)
    (by positivity : 0 < c) (Real.one_lt_rpow (by norm_num) (by linarith) : 1 < a)
  have hev_n2 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ (n : ℝ) * (r + ε) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (r + ε))
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    linarith [(div_lt_iff₀ (by positivity : 0 < r + ε)).mp
      (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))]
  filter_upwards [hev_exp, Filter.eventually_ge_atTop 1, hev_n2] with n hexp hn1 hn2
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  let X : ℝ := (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (r + ε))
  let M : ℕ := Nat.floor X
  have hX_ge2 : 2 ≤ X :=
    (Real.rpow_one 2).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hn2)
  have hM_pos : 1 ≤ M := Nat.le_floor (by norm_num; linarith)
  let p : ℝ := (η / ρ) * (s / ρ) ^ m
  have hp_lower : (η / ρ) * (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * (r + 3 * ε / 8))) ≤ p := by
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hη.le hρ.le)
    calc (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * (r + 3 * ε / 8)))
        ≤ (2 : ℝ) ^ (-((m : ℝ) * (r + 3 * ε / 8))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            have : 0 < r + 3 * ε / 8 := by positivity
            push_cast; nlinarith)
      _ = ((2 : ℝ) ^ (-(r + 3 * ε / 8))) ^ m := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ ≤ (s / ρ) ^ m := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hs_div_ρ m
  have hMp_ge : c * a ^ (m + 1) ≤ (M : ℝ) * p := by
    have hmul := mul_le_mul (by linarith [Nat.lt_floor_add_one X] : X / 2 ≤ (M : ℝ))
      hp_lower (by positivity) (by positivity)
    have hsimp : (X / 2) * ((η / ρ) * (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * (r + 3 * ε / 8)))) =
        c * a ^ (m + 1) := by
      rw [show a ^ (m + 1) = (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (5 * ε / 8)) by
            simp only [a]; rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
            congr 1; ring]
      simp only [c, X]
      rw [show (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (r + ε)) / 2 *
          (η / ρ * (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * (r + 3 * ε / 8)))) =
        η / (2 * ρ) * ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (r + ε)) *
          (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * (r + 3 * ε / 8)))) by ring,
        ← Real.rpow_add (by norm_num)]
      congr 2; ring
    linarith
  obtain ⟨hprob, hball_ge⟩ := uniform_ball_measure_ge (m := m) hR₁ hρ hR₂'_pos hρsq rfl hη
    (min_le_left _ _) hs (Real.sq_sqrt hsSq_pos.le)
  have : IsProbabilityMeasure
      ((volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ))⁻¹ •
        volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ)) := hprob
  obtain ⟨S, hS_card, hS_in, hS_cover⟩ := exists_gamma_net m hR₁ hγ
  obtain ⟨C, hC⟩ := prob_method_covering hR₁.le (by positivity : 0 < p) (sub_add_cancel R₂ R₂')
    hball_ge hS_in hS_cover ((mul_le_mul hS_card
      (Real.exp_le_exp.mpr (by linarith : -(M : ℝ) * p ≤ -c * a ^ (m + 1)))
      (Real.exp_pos _).le (by positivity)).trans_lt hexp)
  exact ⟨M, C, hM_pos, Nat.floor_le (by linarith), hC⟩

/-- Exact-rate Euclidean ball covering in `Fin n → ℝ` at blocklength-scaled radii `√n * R₁`
and `√n * R₂`. -/
theorem eventually_exists_ball_covering_pi {R₁ R₂ ε : ℝ} (hR₂ : 0 < R₂) (hR : R₂ < R₁)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ (M : ℕ) (C : Fin M → (Fin n → ℝ)),
        1 ≤ M ∧
        (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (Real.logb 2 (R₁ / R₂) + ε)) ∧
        ∀ x : Fin n → ℝ, ∑ t : Fin n, (x t) ^ 2 ≤ (n : ℝ) * R₁ ^ 2 →
          ∃ m : Fin M, ∑ t : Fin n, (x t - C m t) ^ 2 ≤ (n : ℝ) * R₂ ^ 2 := by
  have hR₁ : 0 < R₁ := lt_trans hR₂ hR
  filter_upwards [eventually_exists_ball_covering_euclidean hR₂ hR hε,
    Filter.eventually_ge_atTop 1] with n ⟨M, Ceuc, hM1, hMle, hcov⟩ hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  refine ⟨M, fun m t ↦ Real.sqrt (n : ℝ) * Ceuc m t, hM1, hMle, fun x hx ↦ ?_⟩
  let xeuc : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun t : Fin n ↦ (Real.sqrt (n : ℝ))⁻¹ * x t)
  have hxeuc_norm : ‖xeuc‖ ≤ R₁ := by
    have hsq : ‖xeuc‖ ^ 2 ≤ R₁ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, show ∑ t : Fin n, ‖xeuc t‖ ^ 2 =
        (n : ℝ)⁻¹ * ∑ t : Fin n, (x t) ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by
          simp only [xeuc, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, hsqn]]
      exact (mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hn_pos.le)).trans_eq
        (by field_simp [hn_pos.ne'])
    nlinarith [norm_nonneg xeuc, hR₁.le]
  obtain ⟨m, hm⟩ := hcov xeuc hxeuc_norm
  refine ⟨m, ?_⟩
  rw [show ∑ t : Fin n, (x t - Real.sqrt (n : ℝ) * Ceuc m t) ^ 2 =
      (n : ℝ) * ‖xeuc - Ceuc m‖ ^ 2 by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [PiLp.sub_apply, xeuc, Real.norm_eq_abs, sq_abs]
    rw [show x t - Real.sqrt (n : ℝ) * Ceuc m t =
        Real.sqrt (n : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * x t - Ceuc m t) by
      field_simp [hsqn_pos.ne'], mul_pow, hsqn]]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hm 2) hn_pos.le

/-- Squared-radius form of the exact-rate Euclidean ball covering theorem in `Fin n → ℝ`. -/
theorem eventually_exists_sq_ball_covering_pi {D₁ D₂ ε : ℝ} (hD₂ : 0 < D₂) (hD : D₂ < D₁)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ (M : ℕ) (C : Fin M → (Fin n → ℝ)),
        1 ≤ M ∧
        (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * ((2 : ℝ)⁻¹ * Real.logb 2 (D₁ / D₂) + ε)) ∧
        ∀ x : Fin n → ℝ, ∑ t : Fin n, (x t) ^ 2 ≤ (n : ℝ) * D₁ →
          ∃ m : Fin M, ∑ t : Fin n, (x t - C m t) ^ 2 ≤ (n : ℝ) * D₂ := by
  have hD₁ : 0 < D₁ := lt_trans hD₂ hD
  have hlog : Real.logb 2 (Real.sqrt D₁ / Real.sqrt D₂) = (2 : ℝ)⁻¹ * Real.logb 2 (D₁ / D₂) := by
    rw [← Real.sqrt_div hD₁.le, Real.sqrt_eq_rpow,
      Real.logb_rpow_eq_mul_logb_of_pos (div_pos hD₁ hD₂)]; ring
  filter_upwards [eventually_exists_ball_covering_pi (Real.sqrt_pos.mpr hD₂)
    (Real.sqrt_lt_sqrt hD₂.le hD) hε] with n ⟨M, C, hM1, hMle, hcov⟩
  refine ⟨M, C, hM1, hlog ▸ hMle, fun x hx ↦ ?_⟩
  obtain ⟨m, hm⟩ := hcov x (by rwa [Real.sq_sqrt hD₁.le])
  exact ⟨m, by rwa [Real.sq_sqrt hD₂.le] at hm⟩

end Papers.arxiv_2606_12876

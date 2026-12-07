module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Freeman, Daniel Haider, "Optimal
   lower Lipschitz bounds for ReLU layers, saturation, and phase retrieval", arXiv:2502.09898
   (v1), https://arxiv.org/abs/2502.09898. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09898.PhaseSpace

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Injectivity Characterizations for Nonlinear Measurement Operators

Formalizes Section 2 of `arXiv:2502.09898v1` ("Optimal lower Lipschitz bounds for ReLU layers,
saturation, and phase retrieval" by Daniel Freeman and Daniel Haider): the equivalence between
the frame property and injectivity of the linear analysis operator, and the unified injectivity
characterizations for ReLU neural network layers, $\lambda$-saturated measurements on the closed
unit ball, $\mu$-gated measurements outside the closed unit ball, and real phase retrieval via
the complement property and sign-partition subfamilies.

## Main declarations

* Linear measurements and frames: `isFrame_iff_injective_analysisMap`.
* ReLU layers: `reluLayer_injective_iff`.
* Saturated measurements: `satMeasure_injectiveOn_iff`.
* Gated measurements: `gateMeasure_injectiveOn_iff`.
* Phase retrieval: `HasComplementProperty`, `hasComplementProperty_def`,
  `hasComplementProperty_iff`, `intensityMeasure_injective_tfae`,
  `intensityMeasure_injective_iff_complement`, `intensityMeasure_injective_iff_signSets`.

## Source correspondence

From `main.tex` (`arXiv:2502.09898v1`):
* Section 2.1: `isFrame_iff_injective_analysisMap`.
* Section 2.2, Theorem 2.1: `reluLayer_injective_iff`.
* Section 2.2, Theorem 2.2: `satMeasure_injectiveOn_iff`.
* Section 2.3: `gateMeasure_injectiveOn_iff`.
* Section 2.4, Theorem 2.3: `HasComplementProperty`,
  `intensityMeasure_injective_tfae`, `intensityMeasure_injective_iff_complement`,
  `intensityMeasure_injective_iff_signSets`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2502_09898

/-! ### Section 2.1: Frames and Linear Measurements -/

section LinearMeasurements

/-- In a finite-dimensional real inner product space, a finite family `Φ : I → E` is a frame if
and only if its linear analysis operator `TauCeti.analysisMap ℝ Φ` is injective. -/
theorem isFrame_iff_injective_analysisMap
    {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] (Φ : I → E) :
    FiniteFrame.IsFrame ℝ Φ ↔ Function.Injective (TauCeti.analysisMap ℝ Φ) := by
  rw [FiniteFrame.isFrame_iff_span_range_eq_top, ← Submodule.orthogonal_eq_bot_iff,
    Submodule.eq_bot_iff]
  have hinj_iff :
      Function.Injective (TauCeti.analysisMap ℝ Φ) ↔
        ∀ x : E, TauCeti.analysisMap ℝ Φ x = 0 → x = 0 := by
    refine ⟨fun hinj x hx ↦ hinj (hx.trans (map_zero _).symm), fun h0 x y hxy ↦ ?_⟩
    rw [← sub_eq_zero]
    apply h0
    rw [map_sub, hxy, sub_self]
  rw [hinj_iff]
  refine ⟨fun horth x hx ↦ horth x ?_, fun hinj x hx ↦ hinj x ?_⟩
  · rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
    rcases hy with ⟨i, rfl⟩
    have hi := congr_arg (fun w : EuclideanSpace ℝ I ↦ w i) hx
    simpa [TauCeti.analysisMap_apply] using hi
  · ext i
    rw [TauCeti.analysisMap_apply, PiLp.zero_apply]
    exact (Submodule.mem_orthogonal _ x).mp hx (Φ i) (Submodule.subset_span ⟨i, rfl⟩)

private lemma eq_zero_of_isFrame_subfamily
    {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Φ : I → E} {J : Finset I}
    (hJ : FiniteFrame.IsFrame ℝ (subfamily Φ J)) {w : E}
    (hw : ∀ i ∈ J, ⟪w, Φ i⟫_ℝ = 0) :
    w = 0 := by
  have hinj := (isFrame_iff_injective_analysisMap (subfamily Φ J)).mp hJ
  apply hinj
  rw [map_zero]
  ext j
  rw [TauCeti.analysisMap_apply, PiLp.zero_apply, subfamily_apply, real_inner_comm]
  exact hw j.1 j.2

private lemma exists_ne_zero_orthogonal_of_not_isFrame_subfamily
    {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Φ : I → E} {J : Finset I}
    (hJ : ¬ FiniteFrame.IsFrame ℝ (subfamily Φ J)) :
    ∃ v : E, v ≠ 0 ∧ ∀ i ∈ J, ⟪v, Φ i⟫_ℝ = 0 := by
  have hninj : ¬ Function.Injective (TauCeti.analysisMap ℝ (subfamily Φ J)) := by
    rwa [← isFrame_iff_injective_analysisMap]
  have hex : ∃ v : E, TauCeti.analysisMap ℝ (subfamily Φ J) v = 0 ∧ v ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hninj
    intro x y hxy
    rw [← sub_eq_zero]
    by_contra hsub
    have h0 : TauCeti.analysisMap ℝ (subfamily Φ J) (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    exact hsub (hall (x - y) h0)
  obtain ⟨v, hv0, hvne⟩ := hex
  refine ⟨v, hvne, fun i hi ↦ ?_⟩
  have hj := congr_arg (fun w : EuclideanSpace ℝ J ↦ w ⟨i, hi⟩) hv0
  rw [TauCeti.analysisMap_apply, PiLp.zero_apply, subfamily_apply, real_inner_comm] at hj
  exact hj

end LinearMeasurements

/-! ### Section 2.2: Injectivity of ReLU Layers -/

section ReLUInjectivity

/-- Theorem 2.1: given a frame `Φ : I → E` and a bias vector `α : I → ℝ`,
the ReLU layer `reluLayer Φ α` is injective if and only if for every `x : E`, the activated
subfamily `(Φ i)_{i ∈ reluActive Φ α x}` is a frame for `E`. -/
theorem reluLayer_injective_iff
    {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] {Φ : I → E}
    (_hΦ : FiniteFrame.IsFrame ℝ Φ) (α : I → ℝ) :
    Function.Injective (reluLayer Φ α) ↔
      ∀ x : E, FiniteFrame.IsFrame ℝ (subfamily Φ (reluActive Φ α x)) := by
  classical
  refine ⟨fun hinj ↦ ?_, fun hframe x y heq ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    obtain ⟨x₀, hx₀⟩ := hnot
    obtain ⟨v, hv, hv_orth⟩ := exists_ne_zero_orthogonal_of_not_isFrame_subfamily hx₀
    let S : Finset I := (reluActive Φ α x₀)ᶜ
    let δ : I → ℝ := fun i ↦ (α i - ⟪x₀, Φ i⟫_ℝ) / (|⟪v, Φ i⟫_ℝ| + 1)
    let ε : ℝ := (insert 1 (S.image δ)).min' (Finset.insert_nonempty _ _)
    have hε_pos : 0 < ε := by
      rw [Finset.lt_min'_iff]
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hrS
      · exact zero_lt_one
      · obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hrS
        have hi_lt : ⟪x₀, Φ i⟫_ℝ < α i := by
          simpa [S] using hiS
        exact div_pos (sub_pos.mpr hi_lt) (by positivity)
    have heq_layer : reluLayer Φ α (x₀ + ε • v) = reluLayer Φ α x₀ := by
      ext i
      simp only [reluLayer_apply]
      by_cases hi : i ∈ reluActive Φ α x₀
      · rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hv_orth i hi, mul_zero,
          add_zero]
      · have hiS : i ∈ S := Finset.mem_compl.mpr hi
        have hi_lt : ⟪x₀, Φ i⟫_ℝ < α i := not_le.mp (by simpa using hi)
        have hε_le : ε ≤ δ i :=
          Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hiS))
        have hden_pos : 0 < |⟪v, Φ i⟫_ℝ| + 1 := by positivity
        have hbound : ε * (|⟪v, Φ i⟫_ℝ| + 1) ≤ α i - ⟪x₀, Φ i⟫_ℝ :=
          (le_div_iff₀ hden_pos).mp hε_le
        have habs : ⟪v, Φ i⟫_ℝ ≤ |⟪v, Φ i⟫_ℝ| := le_abs_self _
        have hlt_eps : ⟪x₀ + ε • v, Φ i⟫_ℝ < α i := by
          rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
          nlinarith
        rw [relu_of_nonpos (sub_nonpos.mpr hlt_eps.le), relu_of_nonpos (sub_nonpos.mpr hi_lt.le)]
    have hxeq : x₀ + ε • v = x₀ := hinj heq_layer
    have hv0 : ε • v = 0 := by simpa using hxeq
    rcases smul_eq_zero.mp hv0 with hε0 | hv0'
    · exact hε_pos.ne' hε0
    · exact hv hv0'
  · let z : E := (1 / 2 : ℝ) • (x + y)
    have hsub : reluActive Φ α z ⊆ reluActive Φ α x ∩ reluActive Φ α y := by
      intro i hi
      rw [mem_reluActive_iff] at hi
      have hsum : 2 * α i ≤ ⟪x, Φ i⟫_ℝ + ⟪y, Φ i⟫_ℝ := by
        have hz : ⟪z, Φ i⟫_ℝ = (1 / 2 : ℝ) * (⟪x, Φ i⟫_ℝ + ⟪y, Φ i⟫_ℝ) := by
          dsimp [z]
          rw [inner_smul_left, inner_add_left, RCLike.conj_to_real]
        linarith
      have hcoord : relu (⟪x, Φ i⟫_ℝ - α i) = relu (⟪y, Φ i⟫_ℝ - α i) := by
        simpa [reluLayer_apply] using congr_arg (fun w : EuclideanSpace ℝ I ↦ w i) heq
      have hix : α i ≤ ⟪x, Φ i⟫_ℝ := by
        by_contra hlt
        push Not at hlt
        have hrx : relu (⟪x, Φ i⟫_ℝ - α i) = 0 := relu_of_nonpos (sub_nonpos.mpr hlt.le)
        rw [hrx, relu_def, eq_comm, max_eq_left_iff, sub_nonpos] at hcoord
        linarith
      have hiy : α i ≤ ⟪y, Φ i⟫_ℝ := by
        by_contra hlt
        push Not at hlt
        have hry : relu (⟪y, Φ i⟫_ℝ - α i) = 0 := relu_of_nonpos (sub_nonpos.mpr hlt.le)
        rw [hry, relu_def, max_eq_left_iff, sub_nonpos] at hcoord
        linarith
      exact Finset.mem_inter.mpr ⟨mem_reluActive_iff.mpr hix, mem_reluActive_iff.mpr hiy⟩
    have horth : ∀ i ∈ reluActive Φ α z, ⟪x - y, Φ i⟫_ℝ = 0 := by
      intro i hi
      obtain ⟨hix, hiy⟩ := Finset.mem_inter.mp (hsub hi)
      rw [mem_reluActive_iff] at hix hiy
      have hcoord : relu (⟪x, Φ i⟫_ℝ - α i) = relu (⟪y, Φ i⟫_ℝ - α i) := by
        simpa [reluLayer_apply] using congr_arg (fun w : EuclideanSpace ℝ I ↦ w i) heq
      rw [relu_of_nonneg (sub_nonneg.mpr hix), relu_of_nonneg (sub_nonneg.mpr hiy)] at hcoord
      rw [inner_sub_left]
      linarith
    exact sub_eq_zero.mp (eq_zero_of_isFrame_subfamily (hframe z) horth)

end ReLUInjectivity

/-! ### Section 2.2: Injectivity of Saturated Measurements -/

section SaturationInjectivity

private lemma closedBall_one_smul_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ v : E} (hx₀ : x₀ ∈ Metric.closedBall (0 : E) 1) {ε : ℝ} (hε : 0 < ε) :
    ((1 + ε * ‖v‖)⁻¹ • x₀ ∈ Metric.closedBall (0 : E) 1) ∧
      ((1 + ε * ‖v‖)⁻¹ • (x₀ + ε • v) ∈ Metric.closedBall (0 : E) 1) := by
  simp only [Metric.mem_closedBall, dist_zero_right] at hx₀ ⊢
  have hden : 0 < 1 + ε * ‖v‖ := by positivity
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hden.le)]
    calc (1 + ε * ‖v‖)⁻¹ * ‖x₀‖
        ≤ (1 + ε * ‖v‖)⁻¹ * 1 := mul_le_mul_of_nonneg_left hx₀ (inv_nonneg.mpr hden.le)
      _ ≤ 1 := by
          rw [mul_one, inv_le_one_iff₀]
          exact Or.inr (by linarith [mul_nonneg hε.le (norm_nonneg v)])
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hden.le)]
    have htri : ‖x₀ + ε • v‖ ≤ 1 + ε * ‖v‖ := by
      calc ‖x₀ + ε • v‖ ≤ ‖x₀‖ + ‖ε • v‖ := norm_add_le _ _
        _ = ‖x₀‖ + ε * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hε.le]
        _ ≤ 1 + ε * ‖v‖ := by linarith
    calc (1 + ε * ‖v‖)⁻¹ * ‖x₀ + ε • v‖
        ≤ (1 + ε * ‖v‖)⁻¹ * (1 + ε * ‖v‖) :=
          mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hden.le)
      _ = 1 := inv_mul_cancel₀ hden.ne'

private lemma abs_le_of_sat_eq_of_sum_le
    {lam a b : ℝ} (hlam : 0 < lam) (hsat : sat lam a = sat lam b)
    (hsum1 : -2 * lam ≤ a + b) (hsum2 : a + b ≤ 2 * lam) :
    |a| ≤ lam := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hsa : sat lam a = -lam := sat_of_le_neg hlam.le hlt.le
    rw [hsa, eq_comm] at hsat
    have hble : b ≤ -lam := by
      by_contra hbgt
      push Not at hbgt
      rcases le_total b lam with hble1 | hbgt1
      · rw [sat_of_abs_le (abs_le.mpr ⟨hbgt.le, hble1⟩)] at hsat
        linarith
      · rw [sat_of_le hlam.le hbgt1] at hsat
        linarith
    linarith
  · by_contra hgt
    push Not at hgt
    have hsa : sat lam a = lam := sat_of_le hlam.le hgt.le
    rw [hsa, eq_comm] at hsat
    have hbge : lam ≤ b := by
      by_contra hblt
      push Not at hblt
      rcases le_total (-lam) b with hbge1 | hblt1
      · rw [sat_of_abs_le (abs_le.mpr ⟨hbge1, hblt.le⟩)] at hsat
        linarith
      · rw [sat_of_le_neg hlam.le hblt1] at hsat
        linarith
    linarith

/-- Theorem 2.2: given a frame `Φ : I → E` and a saturation level
`lam > 0`, the saturated measurement operator `satMeasure Φ lam` is injective on the closed unit
ball `Metric.closedBall (0 : E) 1` if and only if for every `x ∈ Metric.closedBall (0 : E) 1`, the
unsaturated subfamily `(Φ i)_{i ∈ satActive Φ lam x}` is a frame for `E`. -/
theorem satMeasure_injectiveOn_iff
    {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] {Φ : I → E}
    (_hΦ : FiniteFrame.IsFrame ℝ Φ) {lam : ℝ} (hlam : 0 < lam) :
    Set.InjOn (satMeasure Φ lam) (Metric.closedBall (0 : E) 1) ↔
      ∀ x ∈ Metric.closedBall (0 : E) 1,
        FiniteFrame.IsFrame ℝ (subfamily Φ (satActive Φ lam x)) := by
  classical
  refine ⟨fun hinj ↦ ?_, fun hframe x hx y hy heq ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    obtain ⟨x₀, hx₀_ball, hx₀_not⟩ := hnot
    obtain ⟨v, hv, hv_orth⟩ := exists_ne_zero_orthogonal_of_not_isFrame_subfamily hx₀_not
    let S : Finset I := (satActive Φ lam x₀)ᶜ
    let δ : I → ℝ := fun i ↦
      (|⟪x₀, Φ i⟫_ℝ| - lam) / (lam * ‖v‖ + |⟪v, Φ i⟫_ℝ| + 1)
    let ε : ℝ := (insert 1 (S.image δ)).min' (Finset.insert_nonempty _ _)
    have hε_pos : 0 < ε := by
      rw [Finset.lt_min'_iff]
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hrS
      · exact zero_lt_one
      · obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hrS
        have hi_gt : lam < |⟪x₀, Φ i⟫_ℝ| := not_le.mp (by simpa [S] using hiS)
        exact div_pos (sub_pos.mpr hi_gt) (by positivity)
    let c : ℝ := (1 + ε * ‖v‖)⁻¹
    let xε : E := c • x₀
    let yε : E := c • (x₀ + ε • v)
    obtain ⟨hxε_ball, hyε_ball⟩ := closedBall_one_smul_mem hx₀_ball hε_pos
    have hden_pos : 0 < 1 + ε * ‖v‖ := by positivity
    have hc_pos : 0 < c := inv_pos.mpr hden_pos
    have heq_sat : satMeasure Φ lam xε = satMeasure Φ lam yε := by
      ext i
      simp only [satMeasure_apply]
      by_cases hi : i ∈ satActive Φ lam x₀
      · have hinner : ⟪yε, Φ i⟫_ℝ = ⟪xε, Φ i⟫_ℝ := by
          simp [xε, yε, inner_smul_left, inner_add_left, hv_orth i hi]
        rw [hinner]
      · have hiS : i ∈ S := Finset.mem_compl.mpr hi
        have hi_gt : lam < |⟪x₀, Φ i⟫_ℝ| := not_le.mp (by simpa using hi)
        have hε_le : ε ≤ δ i :=
          Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hiS))
        have hδ_den : 0 < lam * ‖v‖ + |⟪v, Φ i⟫_ℝ| + 1 := by positivity
        have hbound : ε * (lam * ‖v‖ + |⟪v, Φ i⟫_ℝ| + 1) ≤ |⟪x₀, Φ i⟫_ℝ| - lam :=
          (le_div_iff₀ hδ_den).mp hε_le
        have hinner_x : ⟪xε, Φ i⟫_ℝ = c * ⟪x₀, Φ i⟫_ℝ := by
          dsimp [xε]
          rw [inner_smul_left, RCLike.conj_to_real]
        have hinner_y : ⟪yε, Φ i⟫_ℝ = c * (⟪x₀, Φ i⟫_ℝ + ε * ⟪v, Φ i⟫_ℝ) := by
          dsimp [yε]
          rw [inner_smul_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
            RCLike.conj_to_real]
        rcases lt_abs.mp hi_gt with hpos | hneg
        · have habs_x : |⟪x₀, Φ i⟫_ℝ| = ⟪x₀, Φ i⟫_ℝ := abs_of_pos (hlam.trans hpos)
          rw [habs_x] at hbound
          have hx_ge : lam ≤ ⟪xε, Φ i⟫_ℝ := by
            rw [hinner_x, inv_mul_eq_div, le_div_iff₀ hden_pos]
            nlinarith [abs_nonneg ⟪v, Φ i⟫_ℝ]
          have hy_ge : lam ≤ ⟪yε, Φ i⟫_ℝ := by
            rw [hinner_y, inv_mul_eq_div, le_div_iff₀ hden_pos]
            have hv_ge : -|⟪v, Φ i⟫_ℝ| ≤ ⟪v, Φ i⟫_ℝ := neg_abs_le _
            nlinarith
          rw [sat_of_le hlam.le hx_ge, sat_of_le hlam.le hy_ge]
        · have habs_x : |⟪x₀, Φ i⟫_ℝ| = -⟪x₀, Φ i⟫_ℝ := abs_of_neg (by linarith)
          rw [habs_x] at hbound
          have hx_le : ⟪xε, Φ i⟫_ℝ ≤ -lam := by
            rw [hinner_x, inv_mul_eq_div, div_le_iff₀ hden_pos]
            nlinarith [abs_nonneg ⟪v, Φ i⟫_ℝ]
          have hy_le : ⟪yε, Φ i⟫_ℝ ≤ -lam := by
            rw [hinner_y, inv_mul_eq_div, div_le_iff₀ hden_pos]
            have hv_le : ⟪v, Φ i⟫_ℝ ≤ |⟪v, Φ i⟫_ℝ| := le_abs_self _
            nlinarith
          rw [sat_of_le_neg hlam.le hx_le, sat_of_le_neg hlam.le hy_le]
    have hxyε : xε = yε := hinj hxε_ball hyε_ball heq_sat
    have hsmul : c • (ε • v) = 0 := by
      have h1 : c • x₀ + c • (ε • v) = c • x₀ := by
        rw [← smul_add]
        exact hxyε.symm
      simpa using h1
    rcases smul_eq_zero.mp hsmul with hc0 | hεv0
    · exact hc_pos.ne' hc0
    · rcases smul_eq_zero.mp hεv0 with hε0 | hv0
      · exact hε_pos.ne' hε0
      · exact hv hv0
  · let z : E := (1 / 2 : ℝ) • (x + y)
    have hz_ball : z ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx hy ⊢
      calc ‖z‖ = (1 / 2 : ℝ) * ‖x + y‖ := by
            dsimp [z]
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        _ ≤ (1 / 2 : ℝ) * (‖x‖ + ‖y‖) := by gcongr; exact norm_add_le x y
        _ ≤ 1 := by linarith
    have hsub : satActive Φ lam z ⊆ satActive Φ lam x ∩ satActive Φ lam y := by
      intro i hi
      rw [mem_satActive_iff, abs_le] at hi
      have hz_inner : ⟪z, Φ i⟫_ℝ = (1 / 2 : ℝ) * (⟪x, Φ i⟫_ℝ + ⟪y, Φ i⟫_ℝ) := by
        dsimp [z]
        rw [inner_smul_left, inner_add_left, RCLike.conj_to_real]
      have hsum1 : -2 * lam ≤ ⟪x, Φ i⟫_ℝ + ⟪y, Φ i⟫_ℝ := by linarith [hi.1]
      have hsum2 : ⟪x, Φ i⟫_ℝ + ⟪y, Φ i⟫_ℝ ≤ 2 * lam := by linarith [hi.2]
      have hcoord : sat lam ⟪x, Φ i⟫_ℝ = sat lam ⟪y, Φ i⟫_ℝ := by
        simpa [satMeasure_apply] using congr_arg (fun w : EuclideanSpace ℝ I ↦ w i) heq
      have hix := abs_le_of_sat_eq_of_sum_le hlam hcoord hsum1 hsum2
      have hiy := abs_le_of_sat_eq_of_sum_le hlam hcoord.symm
        (by linarith) (by linarith)
      exact Finset.mem_inter.mpr ⟨mem_satActive_iff.mpr hix, mem_satActive_iff.mpr hiy⟩
    have horth : ∀ i ∈ satActive Φ lam z, ⟪x - y, Φ i⟫_ℝ = 0 := by
      intro i hi
      obtain ⟨hix, hiy⟩ := Finset.mem_inter.mp (hsub hi)
      rw [mem_satActive_iff] at hix hiy
      have hcoord : sat lam ⟪x, Φ i⟫_ℝ = sat lam ⟪y, Φ i⟫_ℝ := by
        simpa [satMeasure_apply] using congr_arg (fun w : EuclideanSpace ℝ I ↦ w i) heq
      rw [sat_of_abs_le hix, sat_of_abs_le hiy] at hcoord
      rw [inner_sub_left, hcoord, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_isFrame_subfamily (hframe z hz_ball) horth)

end SaturationInjectivity

/-! ### Section 2.3: Injectivity of Gated Measurements -/

section GatingInjectivity

/-- Section 2.3: given a frame `Φ : I → E` and a gating threshold `mu > 0`, the gated measurement
operator `gateMeasure Φ mu` is injective on `(Metric.closedBall (0 : E) 1)ᶜ` if and only if for
every `x ∈ (Metric.closedBall (0 : E) 1)ᶜ`, the gated subfamily `(Φ i)_{i ∈ gateActive Φ mu x}`
is a frame for `E`. -/
theorem gateMeasure_injectiveOn_iff
    {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] {Φ : I → E}
    (_hΦ : FiniteFrame.IsFrame ℝ Φ) {mu : ℝ} (hmu : 0 < mu) :
    Set.InjOn (gateMeasure Φ mu) (Metric.closedBall (0 : E) 1)ᶜ ↔
      ∀ x ∈ (Metric.closedBall (0 : E) 1)ᶜ,
        FiniteFrame.IsFrame ℝ (subfamily Φ (gateActive Φ mu x)) := by
  classical
  refine ⟨fun hinj ↦ ?_, fun hframe x hx y _ heq ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    obtain ⟨x₀, hx₀_out, hx₀_not⟩ := hnot
    have hx₀_norm : 1 < ‖x₀‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx₀_out
    obtain ⟨v, hv, hv_orth⟩ := exists_ne_zero_orthogonal_of_not_isFrame_subfamily hx₀_not
    let S : Finset I := (gateActive Φ mu x₀)ᶜ
    let δ₀ : ℝ := (‖x₀‖ - 1) / (‖v‖ + 1)
    let δ : I → ℝ := fun i ↦ (mu - |⟪x₀, Φ i⟫_ℝ|) / (|⟪v, Φ i⟫_ℝ| + 1)
    let ε : ℝ := (insert δ₀ (S.image δ)).min' (Finset.insert_nonempty _ _)
    have hε_pos : 0 < ε := by
      rw [Finset.lt_min'_iff]
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hrS
      · exact div_pos (sub_pos.mpr hx₀_norm) (by positivity)
      · obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hrS
        have hi_lt : |⟪x₀, Φ i⟫_ℝ| < mu := not_le.mp (by simpa [S] using hiS)
        exact div_pos (sub_pos.mpr hi_lt) (by positivity)
    have hxε_out : x₀ + ε • v ∈ (Metric.closedBall (0 : E) 1)ᶜ := by
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
      have hε_le₀ : ε ≤ δ₀ := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
      have hbound₀ : ε * (‖v‖ + 1) ≤ ‖x₀‖ - 1 :=
        (le_div_iff₀ (by positivity)).mp hε_le₀
      have htri : ‖x₀‖ ≤ ‖x₀ + ε • v‖ + ε * ‖v‖ := by
        calc ‖x₀‖ = ‖(x₀ + ε • v) - ε • v‖ := by simp
          _ ≤ ‖x₀ + ε • v‖ + ‖ε • v‖ := norm_sub_le _ _
          _ = ‖x₀ + ε • v‖ + ε * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
      nlinarith
    have heq_gate : gateMeasure Φ mu (x₀ + ε • v) = gateMeasure Φ mu x₀ := by
      ext i
      simp only [gateMeasure_apply]
      by_cases hi : i ∈ gateActive Φ mu x₀
      · rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hv_orth i hi, mul_zero,
          add_zero]
      · have hiS : i ∈ S := Finset.mem_compl.mpr hi
        have hi_lt : |⟪x₀, Φ i⟫_ℝ| < mu := not_le.mp (by simpa using hi)
        have hε_le : ε ≤ δ i :=
          Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hiS))
        have hbound : ε * (|⟪v, Φ i⟫_ℝ| + 1) ≤ mu - |⟪x₀, Φ i⟫_ℝ| :=
          (le_div_iff₀ (by positivity)).mp hε_le
        have hlt_eps : |⟪x₀ + ε • v, Φ i⟫_ℝ| < mu := by
          rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
          calc |⟪x₀, Φ i⟫_ℝ + ε * ⟪v, Φ i⟫_ℝ|
              ≤ |⟪x₀, Φ i⟫_ℝ| + |ε * ⟪v, Φ i⟫_ℝ| := abs_add_le _ _
            _ = |⟪x₀, Φ i⟫_ℝ| + ε * |⟪v, Φ i⟫_ℝ| := by
                rw [abs_mul, abs_of_pos hε_pos]
            _ < mu := by nlinarith
        rw [gate_of_abs_lt hlt_eps, gate_of_abs_lt hi_lt]
    have hxeq : x₀ + ε • v = x₀ := hinj hxε_out hx₀_out heq_gate
    have hv0 : ε • v = 0 := by simpa using hxeq
    rcases smul_eq_zero.mp hv0 with hε0 | hv0'
    · exact hε_pos.ne' hε0
    · exact hv hv0'
  · have horth : ∀ i ∈ gateActive Φ mu x, ⟪x - y, Φ i⟫_ℝ = 0 := by
      intro i hi
      rw [mem_gateActive_iff] at hi
      have hcoord : gate mu ⟪x, Φ i⟫_ℝ = gate mu ⟪y, Φ i⟫_ℝ := by
        simpa [gateMeasure_apply] using congr_arg (fun w : EuclideanSpace ℝ I ↦ w i) heq
      rw [gate_of_le_abs hi] at hcoord
      have hiy : mu ≤ |⟪y, Φ i⟫_ℝ| := by
        by_contra hlt
        push Not at hlt
        rw [gate_of_abs_lt hlt] at hcoord
        have habs0 : |⟪x, Φ i⟫_ℝ| = 0 := by simp [hcoord]
        linarith
      rw [gate_of_le_abs hiy] at hcoord
      rw [inner_sub_left, hcoord, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_isFrame_subfamily (hframe x hx) horth)

end GatingInjectivity

/-! ### Section 2.4: Injectivity of Phase Retrieval -/

section PhaseRetrievalInjectivity

/-- A finite family `Φ : I → E` satisfies the complement property if for every `J : Finset I`,
either `(Φ i)_{i ∈ J}` or `(Φ i)_{i ∈ Jᶜ}` is a frame for `E`. -/
@[expose] def HasComplementProperty
    {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]
    (Φ : I → E) : Prop :=
  by classical exact ∀ J : Finset I,
    FiniteFrame.IsFrame ℝ (subfamily Φ J) ∨ FiniteFrame.IsFrame ℝ (subfamily Φ Jᶜ)

/-- Definitional equation for `HasComplementProperty`. -/
theorem hasComplementProperty_def
    {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]
    (Φ : I → E) :
    HasComplementProperty Φ =
      by classical exact ∀ J : Finset I,
        FiniteFrame.IsFrame ℝ (subfamily Φ J) ∨ FiniteFrame.IsFrame ℝ (subfamily Φ Jᶜ) := rfl

/-- Characterization of `HasComplementProperty`. -/
@[simp]
theorem hasComplementProperty_iff
    {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I] {Φ : I → E} :
    HasComplementProperty Φ ↔
      by classical exact ∀ J : Finset I,
        FiniteFrame.IsFrame ℝ (subfamily Φ J) ∨ FiniteFrame.IsFrame ℝ (subfamily Φ Jᶜ) := Iff.rfl

private lemma eq_of_abs_eq_of_zero_le_mul {a b : ℝ} (habs : |a| = |b|) (hmul : 0 ≤ a * b) :
    a = b := by
  rcases abs_eq_abs.mp habs with h | rfl
  · exact h
  · have hb2 : b ^ 2 ≤ 0 := by nlinarith
    have hb0 : b = 0 := sq_eq_zero_iff.mp (le_antisymm hb2 (sq_nonneg b))
    simp [hb0]

private lemma eq_neg_of_abs_eq_of_mul_le_zero {a b : ℝ} (habs : |a| = |b|) (hmul : a * b ≤ 0) :
    a = -b := by
  rcases abs_eq_abs.mp habs with rfl | h
  · have ha2 : a ^ 2 ≤ 0 := by nlinarith
    have ha0 : a = 0 := sq_eq_zero_iff.mp (le_antisymm ha2 (sq_nonneg a))
    simp [ha0]
  · exact h

/-- Theorem 2.3: for a frame `Φ : I → E`, the following are equivalent:
1. the intensity measurement operator `intensityMeasure Φ` is injective on `PhaseRay E`;
2. `Φ` satisfies `HasComplementProperty`;
3. for all `x, y : E`, either `(Φ i)_{i ∈ sameSignSet Φ x y}` or `(Φ i)_{i ∈ oppSignSet Φ x y}`
   is a frame for `E`. -/
theorem intensityMeasure_injective_tfae
    {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [Fintype I] {Φ : I → E}
    (_hΦ : FiniteFrame.IsFrame ℝ Φ) :
    List.TFAE [
      Function.Injective (intensityMeasure Φ),
      HasComplementProperty Φ,
      ∀ x y : E,
        FiniteFrame.IsFrame ℝ (subfamily Φ (sameSignSet Φ x y)) ∨
          FiniteFrame.IsFrame ℝ (subfamily Φ (oppSignSet Φ x y))
    ] := by
  classical
  tfae_have 1 → 2 := fun hinj ↦ by
    by_contra hnot
    rw [hasComplementProperty_iff, not_forall] at hnot
    obtain ⟨J, hJ⟩ := hnot
    push Not at hJ
    obtain ⟨u, hu, hu_orth⟩ := exists_ne_zero_orthogonal_of_not_isFrame_subfamily hJ.1
    obtain ⟨v, hv, hv_orth⟩ := exists_ne_zero_orthogonal_of_not_isFrame_subfamily hJ.2
    have heq_int :
        intensityMeasure Φ (toPhaseRay (u + v)) = intensityMeasure Φ (toPhaseRay (u - v)) := by
      ext i
      simp only [intensityMeasure_toPhaseRay_apply, inner_add_left, inner_sub_left]
      by_cases hi : i ∈ J
      · rw [hu_orth i hi, zero_add, zero_sub, abs_neg]
      · have hiJc : i ∈ Jᶜ := Finset.mem_compl.mpr hi
        rw [hv_orth i hiJc, add_zero, sub_zero]
    have hray : toPhaseRay (u + v) = toPhaseRay (u - v) := hinj heq_int
    rcases toPhaseRay_eq_iff.mp hray with hplus | hminus
    · have hv2 : v + v = 0 := by
        have h1 : u + (v + v) = u := by
          calc u + (v + v) = (u + v) + v := (add_assoc _ _ _).symm
            _ = (u - v) + v := by rw [hplus]
            _ = u := sub_add_cancel u v
        simpa using h1
      have hv2' : (2 : ℝ) • v = 0 := by
        rw [two_smul]
        exact hv2
      rcases smul_eq_zero.mp hv2' with h2 | hv0
      · norm_num at h2
      · exact hv hv0
    · have hu2 : u + u = 0 := by
        have h1 : (u + u) + v = v := by
          calc (u + u) + v = (u + v) + u := by abel
            _ = -(u - v) + u := by rw [hminus]
            _ = v := by abel
        simpa using h1
      have hu2' : (2 : ℝ) • u = 0 := by
        rw [two_smul]
        exact hu2
      rcases smul_eq_zero.mp hu2' with h2 | hu0
      · norm_num at h2
      · exact hu hu0
  tfae_have 2 → 3 := fun hcomp x y ↦ by
    rcases hcomp (sameSignSet Φ x y) with hplus | hcompl
    · exact Or.inl hplus
    · refine Or.inr ?_
      have hsub : (sameSignSet Φ x y)ᶜ ⊆ oppSignSet Φ x y := by
        intro i hi
        rw [Finset.mem_compl, mem_sameSignSet_iff, not_le] at hi
        exact mem_oppSignSet_iff.mpr hi.le
      rw [← pos_subfamilyOptLowerFrameBound_iff_isFrame] at hcompl ⊢
      exact hcompl.trans_le (subfamilyOptLowerFrameBound_mono Φ hsub)
  tfae_have 3 → 1 := fun hsign p q heq ↦ by
    refine Quotient.inductionOn₂ p q (fun x y heq' ↦ ?_) heq
    change intensityMeasure Φ (toPhaseRay x) = intensityMeasure Φ (toPhaseRay y) at heq'
    rcases hsign x y with hplus | hminus
    · have horth : ∀ i ∈ sameSignSet Φ x y, ⟪x - y, Φ i⟫_ℝ = 0 := by
        intro i hi
        rw [mem_sameSignSet_iff] at hi
        have habs : |⟪x, Φ i⟫_ℝ| = |⟪y, Φ i⟫_ℝ| := by
          simpa [intensityMeasure_toPhaseRay_apply] using
            congr_arg (fun w : EuclideanSpace ℝ I ↦ w i) heq'
        rw [inner_sub_left, eq_of_abs_eq_of_zero_le_mul habs hi, sub_self]
      have hxy : x = y := sub_eq_zero.mp (eq_zero_of_isFrame_subfamily hplus horth)
      exact toPhaseRay_eq_iff.mpr (Or.inl hxy)
    · have horth : ∀ i ∈ oppSignSet Φ x y, ⟪x + y, Φ i⟫_ℝ = 0 := by
        intro i hi
        rw [mem_oppSignSet_iff] at hi
        have habs : |⟪x, Φ i⟫_ℝ| = |⟪y, Φ i⟫_ℝ| := by
          simpa [intensityMeasure_toPhaseRay_apply] using
            congr_arg (fun w : EuclideanSpace ℝ I ↦ w i) heq'
        rw [inner_add_left, eq_neg_of_abs_eq_of_mul_le_zero habs hi, neg_add_cancel]
      have hxy : x = -y := add_eq_zero_iff_eq_neg.mp (eq_zero_of_isFrame_subfamily hminus horth)
      exact toPhaseRay_eq_iff.mpr (Or.inr hxy)
  tfae_finish

/-- Injectivity of `intensityMeasure Φ` is equivalent to `HasComplementProperty Φ`. -/
theorem intensityMeasure_injective_iff_complement
    {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [Fintype I] {Φ : I → E}
    (hΦ : FiniteFrame.IsFrame ℝ Φ) :
    Function.Injective (intensityMeasure Φ) ↔ HasComplementProperty Φ :=
  (intensityMeasure_injective_tfae hΦ).out 1 2

/-- Injectivity of `intensityMeasure Φ` is equivalent to the sign-partition frame condition. -/
theorem intensityMeasure_injective_iff_signSets
    {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [Fintype I] {Φ : I → E}
    (hΦ : FiniteFrame.IsFrame ℝ Φ) :
    Function.Injective (intensityMeasure Φ) ↔
      ∀ x y : E,
        FiniteFrame.IsFrame ℝ (subfamily Φ (sameSignSet Φ x y)) ∨
          FiniteFrame.IsFrame ℝ (subfamily Φ (oppSignSet Φ x y)) :=
  (intensityMeasure_injective_tfae hΦ).out 1 3

end PhaseRetrievalInjectivity

end Papers.arxiv_2502_09898

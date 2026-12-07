module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaohan Li, Yunpeng Shi, Gilad Lerman,
   "Cycle-Sync: Robust Global Camera Pose Estimation through Enhanced Cycle-Consistent
   Synchronization", arXiv:2511.02329 (v1), https://arxiv.org/abs/2511.02329. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02329.Defs

import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# AAB Spherical Cone Inconsistency and Angular Corruption

This module establishes the basic properties of ground-truth angular corruption
`angularCorruption`, the AAB positive spherical cone `aabConeSet`, and the 3-cycle inconsistency
`aabInconsistency`, including the positive-combination chordal upper bound and the closed-form
projection/boundary formula (`aabInconsistency_eq_closedForm`) from `arXiv:2511.02329v1`.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2511_02329

/-! ### 1. Ground-Truth Angular Corruption -/

/-- Ground-truth angular corruption is always nonnegative. -/
theorem angularCorruption_nonneg (γ γStar : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ angularCorruption γ γStar := by
  rw [angularCorruption_def]
  exact div_nonneg (InnerProductGeometry.angle_nonneg γ γStar) Real.pi_pos.le

/-- Ground-truth angular corruption is at most `1`. -/
theorem angularCorruption_le_one (γ γStar : EuclideanSpace ℝ (Fin 3)) :
    angularCorruption γ γStar ≤ 1 := by
  rw [angularCorruption_def]
  exact div_le_one_of_le₀ (InnerProductGeometry.angle_le_pi γ γStar) Real.pi_pos.le

/-- Any unit direction vector has zero angular corruption with itself. -/
@[simp, grind =]
theorem angularCorruption_self {γ : EuclideanSpace ℝ (Fin 3)} (hγ : ‖γ‖ = 1) :
    angularCorruption γ γ = 0 := by
  have hne : γ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hγ; norm_num at hγ
  rw [angularCorruption_def, InnerProductGeometry.angle_self hne, zero_div]

/-- Simultaneous negation preserves ground-truth angular corruption. -/
theorem angularCorruption_neg_neg (γ γStar : EuclideanSpace ℝ (Fin 3)) :
    angularCorruption (-γ) (-γStar) = angularCorruption γ γStar := by
  rw [angularCorruption_def, angularCorruption_def, InnerProductGeometry.angle_neg_neg]

/-- For unit vectors `γ` and `γStar`, `angularCorruption γ γStar = 0` if and only if
`γ = γStar`. -/
theorem angularCorruption_eq_zero_iff {γ γStar : EuclideanSpace ℝ (Fin 3)}
    (hγ : ‖γ‖ = 1) (hγStar : ‖γStar‖ = 1) :
    angularCorruption γ γStar = 0 ↔ γ = γStar := by
  have hγ_ne : γ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hγ; norm_num at hγ
  rw [angularCorruption_def, div_eq_zero_iff, or_iff_left Real.pi_ne_zero,
    InnerProductGeometry.angle_eq_zero_iff]
  constructor
  · rintro ⟨_, r, hr, rfl⟩
    have hr1 : r = 1 := by
      have hnorm : |r| * ‖γ‖ = 1 := by simpa [norm_smul, Real.norm_eq_abs] using hγStar
      rw [hγ, mul_one, abs_of_pos hr] at hnorm
      exact hnorm
    rw [hr1, one_smul]
  · rintro rfl
    exact ⟨hγ_ne, 1, zero_lt_one, (one_smul ℝ γ).symm⟩

/-- Exact chordal-distance identity for unit vectors in terms of `angularCorruption`:
`‖γ - γStar‖ = 2 * Real.sin (Real.pi * angularCorruption γ γStar / 2)`. -/
theorem norm_sub_eq_two_mul_sin_pi_div_two_mul {γ γStar : EuclideanSpace ℝ (Fin 3)}
    (hγ : ‖γ‖ = 1) (hγStar : ‖γStar‖ = 1) :
    ‖γ - γStar‖ = 2 * Real.sin (Real.pi * angularCorruption γ γStar / 2) := by
  rw [InnerProductGeometry.norm_sub_eq_two_mul_sin_half_angle hγ hγStar, angularCorruption_def,
    mul_div_cancel₀ _ Real.pi_ne_zero]

/-- Chordal-distance upper bound for unit vectors in terms of `angularCorruption`:
`‖γ - γStar‖ ≤ Real.pi * angularCorruption γ γStar`. -/
theorem norm_sub_le_pi_mul_angularCorruption {γ γStar : EuclideanSpace ℝ (Fin 3)}
    (hγ : ‖γ‖ = 1) (hγStar : ‖γStar‖ = 1) :
    ‖γ - γStar‖ ≤ Real.pi * angularCorruption γ γStar := by
  rw [angularCorruption_def, mul_div_cancel₀ _ Real.pi_ne_zero]
  exact InnerProductGeometry.norm_sub_le_angle hγ hγStar

/-! ### 2. AAB Positive Cone and Cycle Inconsistency -/

/-- Definitional unfolding of `aabConeSet`. -/
theorem aabConeSet_def (γjk γki : EuclideanSpace ℝ (Fin 3)) :
    aabConeSet γjk γki =
      {γ | ‖γ‖ = 1 ∧ ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a • γ + b • γjk + c • γki = 0} := by
  ext γ
  exact mem_aabConeSet_iff

/-- Positive linear combination characterization of `aabConeSet`: `γ ∈ aabConeSet γjk γki` if
and only if `‖γ‖ = 1` and `γ = u • (-γki) + v • (-γjk)` for some `u, v > 0`. -/
theorem mem_aabConeSet_iff_pos_comb {γ γjk γki : EuclideanSpace ℝ (Fin 3)} :
    γ ∈ aabConeSet γjk γki ↔
      ‖γ‖ = 1 ∧ ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ γ = u • (-γki) + v • (-γjk) := by
  rw [mem_aabConeSet_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨a, b, c, ha, hb, hc, hsum⟩
    refine ⟨c / a, b / a, div_pos hc ha, div_pos hb ha, ?_⟩
    have ha_ne : a ≠ 0 := ha.ne'
    apply smul_right_injective (EuclideanSpace ℝ (Fin 3)) ha_ne
    have hsum' : a • γ + (b • γjk + c • γki) = 0 := by rw [← add_assoc]; exact hsum
    calc a • γ = -(b • γjk + c • γki) := eq_neg_of_add_eq_zero_left hsum'
      _ = a • ((c / a) • (-γki) + (b / a) • (-γjk)) := by
        simp only [smul_add, smul_smul, mul_div_cancel₀ _ ha_ne, smul_neg]
        module
  · rintro ⟨u, v, hu, hv, rfl⟩
    refine ⟨1, v, u, zero_lt_one, hv, hu, ?_⟩
    simp only [one_smul, smul_neg]
    module

/-- If `γik` and `γkj` are unit vectors with `γik + γkj ≠ 0`, then
`aabConeSet (-γkj) (-γik)` is nonempty. -/
theorem aabConeSet_nonempty_of_add_ne_zero {γik γkj : EuclideanSpace ℝ (Fin 3)} :
    ‖γik‖ = 1 → ‖γkj‖ = 1 → γik + γkj ≠ 0 → (aabConeSet (-γkj) (-γik)).Nonempty := by
  intro _ _ hne
  let w : EuclideanSpace ℝ (Fin 3) := γik + γkj
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hne
  refine ⟨‖w‖⁻¹ • w, mem_aabConeSet_iff_pos_comb.mpr ⟨?_, ‖w‖⁻¹, ‖w‖⁻¹, inv_pos.mpr hw_pos,
    inv_pos.mpr hw_pos, ?_⟩⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
  · simp only [neg_neg, w, smul_add]

/-- AAB cycle inconsistency is always nonnegative. -/
theorem aabInconsistency_nonneg (γij γjk γki : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ aabInconsistency γij γjk γki := by
  rw [aabInconsistency_def]
  refine Real.sInf_nonneg fun x hx ↦ ?_
  rcases hx with ⟨γ, _, rfl⟩
  exact div_nonneg (InnerProductGeometry.angle_nonneg γij γ) Real.pi_pos.le

/-- When `aabConeSet γjk γki` is nonempty, `aabInconsistency γij γjk γki` is at most `1`. -/
theorem aabInconsistency_le_one {γij γjk γki : EuclideanSpace ℝ (Fin 3)}
    (hne : (aabConeSet γjk γki).Nonempty) :
    aabInconsistency γij γjk γki ≤ 1 := by
  rcases hne with ⟨γ, hγ⟩
  rw [aabInconsistency_def]
  have hle : sInf ((fun γ ↦ InnerProductGeometry.angle γij γ / Real.pi) '' aabConeSet γjk γki) ≤
      InnerProductGeometry.angle γij γ / Real.pi := by
    refine csInf_le ⟨0, fun x hx ↦ ?_⟩ ⟨γ, hγ, rfl⟩
    rcases hx with ⟨γ', _, rfl⟩
    exact div_nonneg (InnerProductGeometry.angle_nonneg γij γ') Real.pi_pos.le
  exact hle.trans (div_le_one_of_le₀ (InnerProductGeometry.angle_le_pi γij γ) Real.pi_pos.le)

/-- Upper bound on `aabInconsistency` by the normalized angle to any element of `aabConeSet`. -/
theorem aabInconsistency_le_of_mem {γ γij γjk γki : EuclideanSpace ℝ (Fin 3)}
    (hγ : γ ∈ aabConeSet γjk γki) :
    aabInconsistency γij γjk γki ≤ InnerProductGeometry.angle γij γ / Real.pi := by
  rw [aabInconsistency_def]
  refine csInf_le ⟨0, fun x hx ↦ ?_⟩ ⟨γ, hγ, rfl⟩
  rcases hx with ⟨γ', _, rfl⟩
  exact div_nonneg (InnerProductGeometry.angle_nonneg γij γ') Real.pi_pos.le

/-- If `γij` already belongs to `aabConeSet γjk γki`, then `aabInconsistency γij γjk γki = 0`. -/
theorem aabInconsistency_eq_zero_of_mem {γij γjk γki : EuclideanSpace ℝ (Fin 3)}
    (hγij : γij ∈ aabConeSet γjk γki) :
    aabInconsistency γij γjk γki = 0 := by
  have hnorm : ‖γij‖ = 1 := (mem_aabConeSet_iff.mp hγij).1
  have hne : γij ≠ 0 := fun h ↦ by rw [h, norm_zero] at hnorm; norm_num at hnorm
  have hle : aabInconsistency γij γjk γki ≤ 0 := by
    simpa [InnerProductGeometry.angle_self hne] using
      aabInconsistency_le_of_mem (γij := γij) hγij
  exact le_antisymm hle (aabInconsistency_nonneg γij γjk γki)

/-- Upper bound on `aabInconsistency γij (-γkj) (-γik)` by the chordal distance from `γij` to any
strictly positive linear combination `c₁ • γik + c₂ • γkj`. -/
theorem aabInconsistency_le_norm_sub_of_pos_comb
    {γij γik γkj : EuclideanSpace ℝ (Fin 3)}
    (hγij : ‖γij‖ = 1) (hγik : ‖γik‖ = 1) (hγkj : ‖γkj‖ = 1) (hne : γik + γkj ≠ 0)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    aabInconsistency γij (-γkj) (-γik) ≤ ‖γij - (c₁ • γik + c₂ • γkj)‖ := by
  let w : EuclideanSpace ℝ (Fin 3) := c₁ • γik + c₂ • γkj
  change aabInconsistency γij (-γkj) (-γik) ≤ ‖γij - w‖
  by_cases hw0 : w = 0
  · rw [hw0, sub_zero, hγij]
    exact aabInconsistency_le_one (aabConeSet_nonempty_of_add_ne_zero hγik hγkj hne)
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let wHat : EuclideanSpace ℝ (Fin 3) := ‖w‖⁻¹ • w
    have hwHat_norm : ‖wHat‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
        inv_mul_cancel₀ hw_pos.ne']
    have hwHat_mem : wHat ∈ aabConeSet (-γkj) (-γik) := by
      refine mem_aabConeSet_iff_pos_comb.mpr ⟨hwHat_norm, ‖w‖⁻¹ * c₁, ‖w‖⁻¹ * c₂,
        mul_pos (inv_pos.mpr hw_pos) hc₁, mul_pos (inv_pos.mpr hw_pos) hc₂, ?_⟩
      simp only [neg_neg, wHat, w, smul_add, smul_smul]
    have hcone : aabInconsistency γij (-γkj) (-γik) ≤
        InnerProductGeometry.angle γij wHat / Real.pi :=
      aabInconsistency_le_of_mem hwHat_mem
    have hjordan : InnerProductGeometry.angle γij wHat / Real.pi ≤ (1 / 2) * ‖γij - wHat‖ := by
      have hθ0 : 0 ≤ InnerProductGeometry.angle γij wHat / 2 :=
        div_nonneg (InnerProductGeometry.angle_nonneg γij wHat) zero_le_two
      have hθπ : InnerProductGeometry.angle γij wHat / 2 ≤ Real.pi / 2 :=
        div_le_div_of_nonneg_right (InnerProductGeometry.angle_le_pi γij wHat) zero_le_two
      have hsin := Real.mul_le_sin hθ0 hθπ
      have hchord := InnerProductGeometry.norm_sub_eq_two_mul_sin_half_angle hγij hwHat_norm
      have hmul : (2 / Real.pi) * (InnerProductGeometry.angle γij wHat / 2) =
          InnerProductGeometry.angle γij wHat / Real.pi := by
        field_simp
      linarith
    have htri : ‖γij - wHat‖ ≤ 2 * ‖γij - w‖ := by
      have hdiff : ‖w - wHat‖ ≤ ‖γij - w‖ := by
        have hw_sub : w - wHat = (1 - ‖w‖⁻¹) • w := by
          dsimp [wHat]
          module
        rw [hw_sub, norm_smul, Real.norm_eq_abs]
        have habs : |1 - ‖w‖⁻¹| * ‖w‖ = |‖w‖ - ‖γij‖| := by
          rw [← abs_of_pos hw_pos, ← abs_mul, abs_of_pos hw_pos, hγij]
          congr 1
          field_simp
        rw [habs, norm_sub_rev γij w]
        exact abs_norm_sub_norm_le w γij
      calc ‖γij - wHat‖ = ‖(γij - w) + (w - wHat)‖ := by congr 1; abel
        _ ≤ ‖γij - w‖ + ‖w - wHat‖ := norm_add_le _ _
        _ ≤ ‖γij - w‖ + ‖γij - w‖ := by gcongr
        _ = 2 * ‖γij - w‖ := by ring
    linarith

private lemma angle_le_of_cos_le {θ₁ θ₂ : ℝ}
    (h10 : 0 ≤ θ₁) (h1π : θ₁ ≤ Real.pi) (h20 : 0 ≤ θ₂) (h2π : θ₂ ≤ Real.pi)
    (hcos : Real.cos θ₂ ≤ Real.cos θ₁) : θ₁ ≤ θ₂ := by
  by_contra hlt
  push Not at hlt
  have hlt' : Real.cos θ₁ < Real.cos θ₂ :=
    Real.strictAntiOn_cos ⟨h20, h2π⟩ ⟨h10, h1π⟩ hlt
  linarith

private lemma aabInconsistency_le_angle_div_pi_left
    {γij γik γkj : EuclideanSpace ℝ (Fin 3)}
    (hγij : ‖γij‖ = 1) (hγik : ‖γik‖ = 1) (hγkj : ‖γkj‖ = 1) (hne : γik + γkj ≠ 0) :
    aabInconsistency γij (-γkj) (-γik) ≤ InnerProductGeometry.angle γij γik / Real.pi := by
  let path : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ (1 - t) • γik + t • γkj
  let unitPath : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ ‖path t‖⁻¹ • path t
  let f : ℝ → ℝ :=
    fun t ↦ Real.arccos (⟪γij, unitPath t⟫ / (‖γij‖ * ‖unitPath t‖)) / Real.pi
  have hpath_cont : Continuous path := by fun_prop
  have hnorm_ne : ‖path 0‖ ≠ 0 := by simp [path, hγik]
  have hunit_cont : ContinuousAt unitPath 0 :=
    (hpath_cont.continuousAt.norm.inv₀ hnorm_ne).smul hpath_cont.continuousAt
  have hunit0 : unitPath 0 = γik := by simp [unitPath, path, hγik]
  have hdenom_ne : ‖γij‖ * ‖unitPath 0‖ ≠ 0 := by simp [hunit0, hγij, hγik]
  have hf_cont : ContinuousAt f 0 :=
    (((continuousAt_const.inner hunit_cont).div
      (continuousAt_const.mul hunit_cont.norm) hdenom_ne).arccos).div_const Real.pi
  have hf0 : f 0 = InnerProductGeometry.angle γij γik / Real.pi := by
    simp only [f, hunit0]
    rfl
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf_cont ε hε
  let t : ℝ := min (1 / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ_pos)
  have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht_lt_one
  have hpath_ne : path t ≠ 0 := by
    intro h0
    have hsmul : (1 - t) • γik = (-t) • γkj := by
      calc (1 - t) • γik = path t - t • γkj := by dsimp [path]; module
        _ = 0 - t • γkj := by rw [h0]
        _ = (-t) • γkj := by module
    have hnorm_eq : |1 - t| * ‖γik‖ = |-t| * ‖γkj‖ := by
      simpa [norm_smul, Real.norm_eq_abs] using congrArg norm hsmul
    have ht_eq : 1 - t = t := by
      simpa [abs_of_pos h1mt_pos, abs_neg, abs_of_pos ht_pos, hγik, hγkj] using hnorm_eq
    have hsum0 : γik + γkj = 0 := by
      have h2 : (1 - t) • (γik + γkj) = 0 := by
        calc (1 - t) • (γik + γkj) = (1 - t) • γik + (1 - t) • γkj := smul_add _ _ _
          _ = (1 - t) • γik + t • γkj := by rw [ht_eq]
          _ = 0 := h0
      exact (smul_eq_zero.mp h2).resolve_left h1mt_pos.ne'
    exact hne hsum0
  have hpath_norm_pos : 0 < ‖path t‖ := norm_pos_iff.mpr hpath_ne
  have hmem : unitPath t ∈ aabConeSet (-γkj) (-γik) := by
    refine mem_aabConeSet_iff_pos_comb.mpr ⟨?_, ‖path t‖⁻¹ * (1 - t), ‖path t‖⁻¹ * t,
      mul_pos (inv_pos.mpr hpath_norm_pos) h1mt_pos,
      mul_pos (inv_pos.mpr hpath_norm_pos) ht_pos, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpath_norm_pos),
        inv_mul_cancel₀ hpath_norm_pos.ne']
    · simp only [neg_neg, unitPath, path, smul_add, smul_smul]
  have hle_ft : aabInconsistency γij (-γkj) (-γik) ≤ f t :=
    aabInconsistency_le_of_mem (γij := γij) hmem
  have hdist_lt : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hft_lt : f t < InnerProductGeometry.angle γij γik / Real.pi + ε := by
    have habs : |f t - f 0| < ε := by simpa [Real.dist_eq] using hδ hdist_lt
    linarith [(abs_lt.mp habs).2, hf0]
  exact hle_ft.trans_lt hft_lt

private lemma cone_coord_sub_pos {u v z : ℝ} (hu : 0 < u) (hv : 0 < v) (hz2 : 0 < 1 - z ^ 2)
    (hw_sq : u ^ 2 + 2 * u * v * z + v ^ 2 = 1) : 0 < u * z + v - z := by
  rcases le_or_gt 0 z with hz0 | hz0
  · have hu_lt : u < 1 := by
      by_contra hu1
      push Not at hu1
      have h1le : 1 ≤ u ^ 2 := by nlinarith only [hu1]
      have huvz : 0 ≤ 2 * u * v * z := by positivity
      have hv2 : 0 < v ^ 2 := sq_pos_of_pos hv
      linarith
    have hsq : (u * z + v) ^ 2 - z ^ 2 = (1 - u ^ 2) * (1 - z ^ 2) := by
      calc (u * z + v) ^ 2 - z ^ 2
          = (u ^ 2 + 2 * u * v * z + v ^ 2) - z ^ 2 - u ^ 2 * (1 - z ^ 2) := by ring
        _ = 1 - z ^ 2 - u ^ 2 * (1 - z ^ 2) := by rw [hw_sq]
        _ = (1 - u ^ 2) * (1 - z ^ 2) := by ring
    have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith only [hu, hu_lt]
    have hpos_diff : 0 < (u * z + v) ^ 2 - z ^ 2 := by
      rw [hsq]; exact mul_pos h1mu2 hz2
    have huzv_pos : 0 < u * z + v := by positivity
    nlinarith only [hpos_diff, huzv_pos, hz0]
  · rcases le_or_gt u 1 with hu1 | hu1
    · have hmul : 0 ≤ (1 - u) * (-z) := mul_nonneg (by linarith) (by linarith)
      linarith
    · have hsq : (u * z + v) ^ 2 = 1 - u ^ 2 * (1 - z ^ 2) := by
        calc (u * z + v) ^ 2 = (u ^ 2 + 2 * u * v * z + v ^ 2) - u ^ 2 * (1 - z ^ 2) := by ring
          _ = 1 - u ^ 2 * (1 - z ^ 2) := by rw [hw_sq]
      have h1lt : 1 < u ^ 2 := by nlinarith only [hu1]
      have hmul : 1 - z ^ 2 < u ^ 2 * (1 - z ^ 2) := by nlinarith only [h1lt, hz2]
      have hlt : (u * z + v) ^ 2 < (-z) ^ 2 := by linarith
      nlinarith only [hlt, hz0]

/-- **Closed-form AAB cycle-inconsistency formula**: for unit vectors `γij, γik, γkj` with
`|⟪γik, γkj⟫| < 1`, `aabInconsistency γij (-γkj) (-γik)` equals the normalized geodesic
distance to the orthogonal projection onto `span {γik, γkj}` when both projection coordinates
`a, b` are strictly positive, and otherwise equals the normalized minimum angle to the two
boundary rays `γik` and `γkj`. -/
theorem aabInconsistency_eq_closedForm
    {γij γik γkj : EuclideanSpace ℝ (Fin 3)}
    (hγij : ‖γij‖ = 1) (hγik : ‖γik‖ = 1) (hγkj : ‖γkj‖ = 1)
    (hinner : |⟪γik, γkj⟫| < 1) :
    let z := ⟪γik, γkj⟫
    let a := (⟪γij, γik⟫ - z * ⟪γij, γkj⟫) / (1 - z ^ 2)
    let b := (⟪γij, γkj⟫ - z * ⟪γij, γik⟫) / (1 - z ^ 2)
    aabInconsistency γij (-γkj) (-γik) =
      if 0 < a ∧ 0 < b then
        Real.arcsin (|⟪γij, γik.cross γkj⟫| /
          Real.sin (InnerProductGeometry.angle γik γkj)) / Real.pi
      else
        min (InnerProductGeometry.angle γij γik)
          (InnerProductGeometry.angle γij γkj) / Real.pi := by
  dsimp only
  set z : ℝ := ⟪γik, γkj⟫
  set x : ℝ := ⟪γij, γik⟫
  set y : ℝ := ⟪γij, γkj⟫
  set a : ℝ := (x - z * y) / (1 - z ^ 2)
  set b : ℝ := (y - z * x) / (1 - z ^ 2)
  have hz2 : 0 < 1 - z ^ 2 := by
    have habs : z ^ 2 < 1 := by nlinarith only [abs_lt.mp hinner]
    linarith
  have hne : γik + γkj ≠ 0 := by
    intro h0
    have hkj_eq : γkj = -γik := eq_neg_of_add_eq_zero_right h0
    have hz_eq : z = -1 := by
      change ⟪γik, γkj⟫ = -1
      rw [hkj_eq, inner_neg_right, real_inner_self_eq_norm_sq, hγik]
      ring
    rw [hz_eq, abs_neg, abs_one] at hinner
    exact lt_irrefl 1 hinner
  let p : EuclideanSpace ℝ (Fin 3) := a • γik + b • γkj
  have hp_ik : ⟪p, γik⟫ = x := by
    dsimp [p]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hγik, real_inner_comm γik γkj]
    change a * 1 ^ 2 + b * z = x
    dsimp [a, b]
    field_simp [hz2.ne']
    ring
  have hp_kj : ⟪p, γkj⟫ = y := by
    dsimp [p]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hγkj]
    change a * z + b * 1 ^ 2 = y
    dsimp [a, b]
    field_simp [hz2.ne']
    ring
  have hinner_comb : ∀ u v : ℝ, ⟪γij, u • γik + v • γkj⟫ = ⟪p, u • γik + v • γkj⟫ := by
    intro u v
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, hp_ik, hp_kj]
  have hp_norm_sq : ‖p‖ ^ 2 = (x ^ 2 - 2 * x * y * z + y ^ 2) / (1 - z ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rhs; dsimp [p]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hp_ik, hp_kj]
    dsimp [a, b]
    field_simp [hz2.ne']
    ring
  have hgram : ⟪γij, γik.cross γkj⟫ ^ 2 =
      1 + 2 * z * y * x - z ^ 2 - y ^ 2 - x ^ 2 := by
    have htp := EuclideanSpace.tripleProd_sq_of_norm_one hγij hγik hγkj
    rw [EuclideanSpace.tripleProd_def, real_inner_comm γij γkj] at htp
    exact htp
  have hsin_sq_ik_kj : Real.sin (InnerProductGeometry.angle γik γkj) ^ 2 = 1 - z ^ 2 := by
    have hcos : Real.cos (InnerProductGeometry.angle γik γkj) = z :=
      (InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hγik hγkj).symm
    have hcs := Real.sin_sq_add_cos_sq (InnerProductGeometry.angle γik γkj)
    rw [hcos] at hcs
    linarith
  have hsin_ik_kj_pos : 0 < Real.sin (InnerProductGeometry.angle γik γkj) := by
    have hnn := InnerProductGeometry.sin_angle_nonneg γik γkj
    nlinarith only [hsin_sq_ik_kj, hz2, hnn]
  split_ifs with hab
  · obtain ⟨ha_pos, hb_pos⟩ := hab
    have hp_ne : p ≠ 0 := by
      intro hp0
      have hx0 : x = 0 := by rw [← hp_ik, hp0, inner_zero_left]
      have hy0 : y = 0 := by rw [← hp_kj, hp0, inner_zero_left]
      have ha0 : a = 0 := by dsimp [a]; rw [hx0, hy0]; ring
      linarith
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
    let pHat : EuclideanSpace ℝ (Fin 3) := ‖p‖⁻¹ • p
    have hpHat_norm : ‖pHat‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp_pos),
        inv_mul_cancel₀ hp_pos.ne']
    have hpHat_mem : pHat ∈ aabConeSet (-γkj) (-γik) := by
      refine mem_aabConeSet_iff_pos_comb.mpr ⟨hpHat_norm, ‖p‖⁻¹ * a, ‖p‖⁻¹ * b,
        mul_pos (inv_pos.mpr hp_pos) ha_pos, mul_pos (inv_pos.mpr hp_pos) hb_pos, ?_⟩
      simp only [neg_neg, pHat, p, smul_add, smul_smul]
    set θ : ℝ := InnerProductGeometry.angle γij pHat
    have hcos_θ : Real.cos θ = ‖p‖ := by
      rw [← InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hγij hpHat_norm]
      dsimp [pHat]
      rw [real_inner_smul_right, hinner_comb a b, real_inner_self_eq_norm_sq]
      field_simp [hp_pos.ne']
    have hθ_ge : -(Real.pi / 2) ≤ θ := by
      linarith [InnerProductGeometry.angle_nonneg γij pHat, Real.pi_pos]
    have hθ_le : θ ≤ Real.pi / 2 := by
      by_contra hlt
      push Not at hlt
      have hneg : Real.cos θ < 0 := by
        have hlt' : Real.cos θ < Real.cos (Real.pi / 2) :=
          Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
            ⟨InnerProductGeometry.angle_nonneg γij pHat,
              InnerProductGeometry.angle_le_pi γij pHat⟩ hlt
        rwa [Real.cos_pi_div_two] at hlt'
      linarith [hp_pos, hcos_θ]
    have hsin_θ : Real.sin θ =
        |⟪γij, γik.cross γkj⟫| / Real.sin (InnerProductGeometry.angle γik γkj) := by
      have hsq1 : Real.sin θ ^ 2 = 1 - ‖p‖ ^ 2 := by
        have hcs := Real.sin_sq_add_cos_sq θ
        rw [hcos_θ] at hcs
        linarith
      have hsq2 : 1 - ‖p‖ ^ 2 =
          (|⟪γij, γik.cross γkj⟫| / Real.sin (InnerProductGeometry.angle γik γkj)) ^ 2 := by
        rw [hp_norm_sq, div_pow, sq_abs, hsin_sq_ik_kj, hgram]
        field_simp [hz2.ne']
        ring
      have hnn1 := InnerProductGeometry.sin_angle_nonneg γij pHat
      have hnn2 : 0 ≤ |⟪γij, γik.cross γkj⟫| /
          Real.sin (InnerProductGeometry.angle γik γkj) := by
        positivity
      nlinarith only [hsq1, hsq2, hnn1, hnn2]
    have hθ_eq : θ = Real.arcsin (|⟪γij, γik.cross γkj⟫| /
        Real.sin (InnerProductGeometry.angle γik γkj)) := by
      rw [← hsin_θ, Real.arcsin_sin hθ_ge hθ_le]
    rw [← hθ_eq]
    refine le_antisymm (aabInconsistency_le_of_mem hpHat_mem) ?_
    rw [aabInconsistency_def]
    refine le_csInf ⟨θ / Real.pi, pHat, hpHat_mem, rfl⟩ ?_
    rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨hγ_norm, u, v, _, _, rfl⟩ := mem_aabConeSet_iff_pos_comb.mp hγ
    simp only [neg_neg] at hγ_norm ⊢
    have hcos_le : Real.cos (InnerProductGeometry.angle γij (u • γik + v • γkj)) ≤ Real.cos θ := by
      rw [← InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hγij hγ_norm,
        hinner_comb u v, hcos_θ]
      calc ⟪p, u • γik + v • γkj⟫ ≤ ‖p‖ * ‖u • γik + v • γkj‖ := real_inner_le_norm _ _
        _ = ‖p‖ := by rw [hγ_norm, mul_one]
    have hθ_le_ang : θ ≤ InnerProductGeometry.angle γij (u • γik + v • γkj) :=
      angle_le_of_cos_le (InnerProductGeometry.angle_nonneg γij pHat)
        (InnerProductGeometry.angle_le_pi γij pHat)
        (InnerProductGeometry.angle_nonneg γij _)
        (InnerProductGeometry.angle_le_pi γij _) hcos_le
    exact div_le_div_of_nonneg_right hθ_le_ang Real.pi_pos.le
  · refine le_antisymm ?_ ?_
    · rcases le_total (InnerProductGeometry.angle γij γik)
          (InnerProductGeometry.angle γij γkj) with hmin | hmin
      · rw [min_eq_left hmin]
        exact aabInconsistency_le_angle_div_pi_left hγij hγik hγkj hne
      · rw [min_eq_right hmin]
        have hcone_comm : aabConeSet (-γik) (-γkj) = aabConeSet (-γkj) (-γik) := by
          ext γ
          simp only [mem_aabConeSet_iff_pos_comb, neg_neg]
          exact and_congr_right fun _ ↦
            ⟨fun ⟨u, v, hu, hv, h⟩ ↦ ⟨v, u, hv, hu, by rw [h, add_comm]⟩,
              fun ⟨u, v, hu, hv, h⟩ ↦ ⟨v, u, hv, hu, by rw [h, add_comm]⟩⟩
        rw [aabInconsistency_def, ← hcone_comm, ← aabInconsistency_def]
        exact aabInconsistency_le_angle_div_pi_left hγij hγkj hγik (by rw [add_comm]; exact hne)
    · rw [aabInconsistency_def]
      refine le_csInf ?_ ?_
      · obtain ⟨γ₀, hγ₀⟩ := aabConeSet_nonempty_of_add_ne_zero hγik hγkj hne
        exact ⟨InnerProductGeometry.angle γij γ₀ / Real.pi, γ₀, hγ₀, rfl⟩
      · rintro _ ⟨γ, hγ, rfl⟩
        obtain ⟨hγ_norm, u, v, hu, hv, rfl⟩ := mem_aabConeSet_iff_pos_comb.mp hγ
        simp only [neg_neg] at hγ_norm ⊢
        set w := u • γik + v • γkj
        have hw_sq : u ^ 2 + 2 * u * v * z + v ^ 2 = 1 := by
          have h1 : ‖w‖ ^ 2 = 1 := by rw [hγ_norm, one_pow]
          rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
            real_inner_smul_right, hγik, hγkj, mul_one, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
          change u ^ 2 + 2 * (u * (v * z)) + v ^ 2 = 1 at h1
          linarith
        have huv1 : 0 < u + v - 1 := by
          have hsq : (u + v) ^ 2 = 1 + 2 * u * v * (1 - z) := by linarith
          have hz_lt : z < 1 := (abs_lt.mp hinner).2
          have h1mz : 0 < 1 - z := sub_pos.mpr hz_lt
          have huv_pos : 0 < u * v := mul_pos hu hv
          have hgt : 1 < (u + v) ^ 2 := by nlinarith only [hsq, h1mz, huv_pos]
          nlinarith only [hgt, hu, hv]
        have h1mvuz : 0 < 1 - v - u * z := by
          have hsq : (u * z + v) ^ 2 = 1 - u ^ 2 * (1 - z ^ 2) := by
            calc (u * z + v) ^ 2 = (u ^ 2 + 2 * u * v * z + v ^ 2) - u ^ 2 * (1 - z ^ 2) := by ring
              _ = 1 - u ^ 2 * (1 - z ^ 2) := by rw [hw_sq]
          have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
          have hlt : (u * z + v) ^ 2 < 1 := by nlinarith only [hsq, hu2, hz2]
          nlinarith only [hlt]
        have h1muvz : 0 < 1 - u - v * z := by
          have hsq : (v * z + u) ^ 2 = 1 - v ^ 2 * (1 - z ^ 2) := by
            calc (v * z + u) ^ 2 = (u ^ 2 + 2 * u * v * z + v ^ 2) - v ^ 2 * (1 - z ^ 2) := by ring
              _ = 1 - v ^ 2 * (1 - z ^ 2) := by rw [hw_sq]
          have hv2 : 0 < v ^ 2 := sq_pos_of_pos hv
          have hlt : (v * z + u) ^ 2 < 1 := by nlinarith only [hsq, hv2, hz2]
          nlinarith only [hlt]
        have huzvmz : 0 < u * z + v - z := cone_coord_sub_pos hu hv hz2 hw_sq
        have hvzumz : 0 < v * z + u - z :=
          cone_coord_sub_pos hv hu hz2 (by linarith [hw_sq])
        have hw_inner : ⟪γij, w⟫ = u * x + v * y := by
          dsimp [w]
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        have hle_max : ⟪γij, w⟫ ≤ x ∨ ⟪γij, w⟫ ≤ y := by
          by_contra hnot
          push Not at hnot
          obtain ⟨hx_lt, hy_lt⟩ := hnot
          have ha_num : 0 < (u + v - 1) * (x - z * y) := by
            have hid : (u + v - 1) * (x - z * y) =
                (1 - v - u * z) * (⟪γij, w⟫ - x) + (u * z + v - z) * (⟪γij, w⟫ - y) := by
              rw [hw_inner]; ring
            rw [hid]
            positivity
          have hb_num : 0 < (u + v - 1) * (y - z * x) := by
            have hid : (u + v - 1) * (y - z * x) =
                (v * z + u - z) * (⟪γij, w⟫ - x) + (1 - u - v * z) * (⟪γij, w⟫ - y) := by
              rw [hw_inner]; ring
            rw [hid]
            positivity
          have ha_pos : 0 < a := by
            have hx_zy : 0 < x - z * y := by nlinarith only [ha_num, huv1]
            exact div_pos hx_zy hz2
          have hb_pos : 0 < b := by
            have hy_zx : 0 < y - z * x := by nlinarith only [hb_num, huv1]
            exact div_pos hy_zx hz2
          exact hab ⟨ha_pos, hb_pos⟩
        rcases hle_max with hlex | hley
        · refine (div_le_div_of_nonneg_right (min_le_left _ _) Real.pi_pos.le).trans
            (div_le_div_of_nonneg_right ?_ Real.pi_pos.le)
          refine angle_le_of_cos_le (InnerProductGeometry.angle_nonneg γij γik)
            (InnerProductGeometry.angle_le_pi γij γik)
            (InnerProductGeometry.angle_nonneg γij w)
            (InnerProductGeometry.angle_le_pi γij w) ?_
          rw [← InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hγij hγik,
            ← InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hγij hγ_norm]
          exact hlex
        · refine (div_le_div_of_nonneg_right (min_le_right _ _) Real.pi_pos.le).trans
            (div_le_div_of_nonneg_right ?_ Real.pi_pos.le)
          refine angle_le_of_cos_le (InnerProductGeometry.angle_nonneg γij γkj)
            (InnerProductGeometry.angle_le_pi γij γkj)
            (InnerProductGeometry.angle_nonneg γij w)
            (InnerProductGeometry.angle_le_pi γij w) ?_
          rw [← InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hγij hγkj,
            ← InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hγij hγ_norm]
          exact hley

end Papers.arxiv_2511_02329

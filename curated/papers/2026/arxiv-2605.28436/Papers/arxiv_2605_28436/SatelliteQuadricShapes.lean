module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mireille Boutin, Gregor Kemper,
   "Localization from Pseudoranges: Quadrics and Duality", arXiv:2605.28436,
   https://arxiv.org/abs/2605.28436. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28436.QuadricShape
public import Mathlib.Data.Set.Card

/-!
# Satellite Quadric Classification Without Multiplicity

This module formalizes the unmultiplicity-restricted classification of `satQuadricPrime`
(including one-sheeted hyperboloids, right circular cones, and right circular cylinders) and the
four-satellite eight-case family of examples from Mireille Boutin and Gregor Kemper,
"Localization from Pseudoranges: Quadrics and Duality" (`arXiv:2605.28436`), under standard Lean
axioms.

## Main declarations

* `oneSheetHyperboloid`, `rightCircularCone`, `rightCircularCylinder`: canonical quadric shapes
  inside an affine subspace arising when `(gpsSqSolSet s t).Nontrivial` is not assumed.
* `satQuadricPrime_eq_oneSheetHyperboloid`, `satQuadricPrime_eq_rightCircularCone`,
  `satQuadricPrime_eq_rightCircularCylinder`, `satQuadricPrime_classification`: complete shape
  classification of `satQuadricPrime` without assuming at least two squared solutions.
* `exQuadricsS`, `exQuadricsT1`–`exQuadricsT8`, `table2_row1`–`table2_row8`: complete verification
  of the eight pseudorange regimes for the four-satellite spatial configuration.

## Source correspondence

* Section 4b, `\label{taSat}`: `oneSheetHyperboloid`, `rightCircularCone`,
  `rightCircularCylinder`, `satQuadricPrime_classification`, `exQuadricsS`, `exQuadricsT1`–
  `exQuadricsT8`, `table2_row1`–`table2_row8`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_28436

noncomputable section

open Matrix Submodule

/-! ## Additional quadric-of-revolution shapes for Section 4b -/

section ExtraQuadrics

variable {n : ℕ}

/-- The one-sheeted hyperboloid of revolution with center `c`, unit axis vector `u₀`, orthogonal
transverse subspace `W`, axial semiconjugate axis `a`, and transverse radius `b`. -/
@[expose] def oneSheetHyperboloid (c u₀ : Eucl n) (W : Submodule ℝ (Eucl n)) (a b : ℝ) :
    Set (Eucl n) :=
  {x : Eucl n | ∃ ξ : ℝ, ∃ w ∈ W, x = c + ξ • u₀ + w ∧ ‖w‖ ^ 2 / b ^ 2 - ξ ^ 2 / a ^ 2 = 1}

theorem oneSheetHyperboloid_def (c u₀ : Eucl n) (W : Submodule ℝ (Eucl n)) (a b : ℝ) :
    oneSheetHyperboloid c u₀ W a b = {x : Eucl n | ∃ ξ : ℝ, ∃ w ∈ W,
      x = c + ξ • u₀ + w ∧ ‖w‖ ^ 2 / b ^ 2 - ξ ^ 2 / a ^ 2 = 1} := rfl

@[simp, grind =]
theorem mem_oneSheetHyperboloid_iff {c u₀ x : Eucl n} {W : Submodule ℝ (Eucl n)} {a b : ℝ} :
    x ∈ oneSheetHyperboloid c u₀ W a b ↔
      ∃ ξ : ℝ, ∃ w ∈ W, x = c + ξ • u₀ + w ∧ ‖w‖ ^ 2 / b ^ 2 - ξ ^ 2 / a ^ 2 = 1 := Iff.rfl

/-- The right circular cone with vertex `c`, unit axis vector `u₀`, orthogonal transverse subspace
`W`, axial scale `a`, and transverse slope scale `b`. -/
@[expose] def rightCircularCone (c u₀ : Eucl n) (W : Submodule ℝ (Eucl n)) (a b : ℝ) :
    Set (Eucl n) :=
  {x : Eucl n | ∃ ξ : ℝ, ∃ w ∈ W, x = c + ξ • u₀ + w ∧ ‖w‖ ^ 2 / b ^ 2 = ξ ^ 2 / a ^ 2}

theorem rightCircularCone_def (c u₀ : Eucl n) (W : Submodule ℝ (Eucl n)) (a b : ℝ) :
    rightCircularCone c u₀ W a b = {x : Eucl n | ∃ ξ : ℝ, ∃ w ∈ W,
      x = c + ξ • u₀ + w ∧ ‖w‖ ^ 2 / b ^ 2 = ξ ^ 2 / a ^ 2} := rfl

@[simp, grind =]
theorem mem_rightCircularCone_iff {c u₀ x : Eucl n} {W : Submodule ℝ (Eucl n)} {a b : ℝ} :
    x ∈ rightCircularCone c u₀ W a b ↔
      ∃ ξ : ℝ, ∃ w ∈ W, x = c + ξ • u₀ + w ∧ ‖w‖ ^ 2 / b ^ 2 = ξ ^ 2 / a ^ 2 := Iff.rfl

/-- The right circular cylinder with basepoint `c`, unit axis vector `u₀`, orthogonal transverse
subspace `W`, and radius `r`. -/
@[expose] def rightCircularCylinder (c u₀ : Eucl n) (W : Submodule ℝ (Eucl n)) (r : ℝ) :
    Set (Eucl n) :=
  {x : Eucl n | ∃ ξ : ℝ, ∃ w ∈ W, x = c + ξ • u₀ + w ∧ ‖w‖ = r}

theorem rightCircularCylinder_def (c u₀ : Eucl n) (W : Submodule ℝ (Eucl n)) (r : ℝ) :
    rightCircularCylinder c u₀ W r =
      {x : Eucl n | ∃ ξ : ℝ, ∃ w ∈ W, x = c + ξ • u₀ + w ∧ ‖w‖ = r} := rfl

@[simp, grind =]
theorem mem_rightCircularCylinder_iff {c u₀ x : Eucl n} {W : Submodule ℝ (Eucl n)} {r : ℝ} :
    x ∈ rightCircularCylinder c u₀ W r ↔
      ∃ ξ : ℝ, ∃ w ∈ W, x = c + ξ • u₀ + w ∧ ‖w‖ = r := Iff.rfl

private theorem quadric_eq_oneSheetHyperboloid (c u₀ : Eucl n) (W : Submodule ℝ (Eucl n))
    {c₁ ρ' : ℝ} (hc₁ : 0 < c₁) (hρ' : 0 < ρ') :
    {x : Eucl n | ∃ ξ : ℝ, ∃ w ∈ W, x = c + ξ • u₀ + w ∧ ‖w‖ ^ 2 - c₁ * ξ ^ 2 = ρ'} =
      oneSheetHyperboloid c u₀ W (Real.sqrt (ρ' / c₁)) (Real.sqrt ρ') := by
  ext x; simp only [Set.mem_ofPred_eq, mem_oneSheetHyperboloid_iff]
  refine exists_congr fun ξ ↦ exists_congr fun w ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [Real.sq_sqrt (div_pos hρ' hc₁).le, Real.sq_sqrt hρ'.le]
  refine ⟨fun h ↦ by field_simp [hρ'.ne', hc₁.ne']; linarith, fun h ↦ ?_⟩
  have h1 : ‖w‖ ^ 2 / ρ' - ξ ^ 2 / (ρ' / c₁) = (‖w‖ ^ 2 - c₁ * ξ ^ 2) / ρ' := by
    field_simp [hρ'.ne', hc₁.ne']
  linarith [(div_eq_one_iff_eq hρ'.ne').mp (h1 ▸ h)]

private theorem quadric_eq_rightCircularCone (c u₀ : Eucl n) (W : Submodule ℝ (Eucl n))
    {c₁ : ℝ} (hc₁ : 0 < c₁) :
    {x : Eucl n | ∃ ξ : ℝ, ∃ w ∈ W, x = c + ξ • u₀ + w ∧ ‖w‖ ^ 2 - c₁ * ξ ^ 2 = 0} =
      rightCircularCone c u₀ W 1 (Real.sqrt c₁) := by
  ext x; simp only [Set.mem_ofPred_eq, mem_rightCircularCone_iff]
  refine exists_congr fun ξ ↦ exists_congr fun w ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [one_pow, div_one, Real.sq_sqrt hc₁.le]
  exact ⟨fun h ↦ (div_eq_iff hc₁.ne').mpr (by linarith),
    fun h ↦ by linarith [(div_eq_iff hc₁.ne').mp h]⟩

private theorem quadric_eq_rightCircularCylinder (c u₀ : Eucl n) (W : Submodule ℝ (Eucl n))
    {rsq : ℝ} (hrsq : 0 ≤ rsq) :
    {x : Eucl n | ∃ ξ : ℝ, ∃ w ∈ W, x = c + ξ • u₀ + w ∧ ‖w‖ ^ 2 = rsq} =
      rightCircularCylinder c u₀ W (Real.sqrt rsq) := by
  ext x; simp only [Set.mem_ofPred_eq, mem_rightCircularCylinder_iff]
  refine exists_congr fun ξ ↦ exists_congr fun w ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h ↦ by rw [← Real.sqrt_sq (norm_nonneg w), h], fun h ↦ by rw [h, Real.sq_sqrt hrsq]⟩

end ExtraQuadrics

/-! ## General Section 4b classification of `satQuadricPrime` -/

section SatQuadricPrimeClassification

variable {n m : ℕ} {s : Fin m → Eucl n} {t : Fin m → ℝ}

private theorem gpsEcc_sq_sub_one_pos' (he : 1 < gpsEcc s t) : 0 < gpsEcc s t ^ 2 - 1 := by
  have : 0 ≤ gpsEcc s t := norm_nonneg _; nlinarith
private theorem one_sub_gpsEcc_sq_pos' (he : gpsEcc s t < 1) : 0 < 1 - gpsEcc s t ^ 2 := by
  have : 0 ≤ gpsEcc s t := norm_nonneg _; nlinarith
private theorem gpsEcc_sq_sub_one_ne_zero' (he : gpsEcc s t ≠ 1) : gpsEcc s t ^ 2 - 1 ≠ 0 :=
  (lt_or_gt_of_ne he).elim (fun h ↦ (sub_neg.mpr (by linarith [one_sub_gpsEcc_sq_pos' h])).ne)
    fun h ↦ (gpsEcc_sq_sub_one_pos' h).ne'

private theorem tildeH_eq_alg_normalForm_of_mem' (he : gpsEcc s t ≠ 1) (z₀ : ℝ) {w' : Eucl n}
    (hw' : w' ∈ satTransSubspace s t) :
    tildeH s t (gpsV s t + z₀ • gpsU s t + w') =
      ‖w'‖ ^ 2 - gpsEcc s t ^ 2 * (gpsEcc s t ^ 2 - 1) * (z₀ + gpsMu s t) ^ 2 + gpsRho s t := by
  rw [tildeH_gpsV_add_smul_gpsU_add_mem z₀ hw', gpsMu_def, gpsRho_def]
  field_simp [gpsEcc_sq_sub_one_ne_zero' he]; ring

private theorem tildeH_eq_paraboloidForm_of_mem' (he : gpsEcc s t = 1)
    (hδ : inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t ≠ 0) (z₀ : ℝ) {w' : Eucl n}
    (hw' : w' ∈ satTransSubspace s t) :
    tildeH s t (gpsV s t + z₀ • gpsU s t + w') =
      ‖w'‖ ^ 2 - 2 * (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) * (z₀ - gpsLambda2 s t) := by
  rw [tildeH_gpsV_add_smul_gpsU_add_mem z₀ hw', he, gpsLambda2_def, gpsLambda1_def]
  field_simp [hδ]; ring

private theorem satQuadricPrime_eq_axis_of_iff (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (hu : gpsU s t ≠ 0) (he : gpsEcc s t ≠ 1) {P : ℝ → ℝ → Prop}
    (hiff : ∀ ξ r : ℝ, (gpsEcc s t ^ 2 - 1) * ξ ^ 2 - r ^ 2 = gpsRho s t ↔ P ξ r) :
    satQuadricPrime s t = {x : Eucl n | ∃ ξ : ℝ, ∃ w ∈ satTransSubspace s t,
      x = gpsCenter s t + ξ • gpsUnitAxis s t + w ∧ P ξ ‖w‖} := by
  have he0 : gpsEcc s t ≠ 0 := by rw [gpsEcc_def]; exact norm_ne_zero_iff.mpr hu
  ext s'; rw [satQuadricPrime_eq]; change (s' ∈ satAffSubspace s ∧ tildeH s t s' = 0) ↔ _
  rw [mem_satAffSubspace_iff_exists_satTrans (t := t) hm hs]; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨z₀, w', hw', rfl⟩, hh⟩; rw [tildeH_eq_alg_normalForm_of_mem' he z₀ hw'] at hh
    refine ⟨gpsEcc s t * (z₀ + gpsMu s t), w', hw', ?_, (hiff _ _).mp ?_⟩
    · rw [gpsCenter_def, gpsUnitAxis_def, smul_smul,
        show gpsEcc s t * (z₀ + gpsMu s t) * (gpsEcc s t)⁻¹ = z₀ + gpsMu s t by field_simp [he0]]
      module
    · have hsq : (gpsEcc s t ^ 2 - 1) * (gpsEcc s t * (z₀ + gpsMu s t)) ^ 2 =
          gpsEcc s t ^ 2 * (gpsEcc s t ^ 2 - 1) * (z₀ + gpsMu s t) ^ 2 := by ring
      linarith
  · rintro ⟨ξ, w', hw', hs', hP⟩; have hquad := (hiff ξ ‖w'‖).mpr hP
    have hs'' : s' = gpsV s t + (ξ / gpsEcc s t - gpsMu s t) • gpsU s t + w' := by
      rw [hs', gpsCenter_def, gpsUnitAxis_def, smul_smul]; module
    refine ⟨⟨ξ / gpsEcc s t - gpsMu s t, w', hw', hs''⟩, ?_⟩
    rw [hs'', tildeH_eq_alg_normalForm_of_mem' he _ hw', sub_add_cancel]
    have hsq : gpsEcc s t ^ 2 * (gpsEcc s t ^ 2 - 1) * (ξ / gpsEcc s t) ^ 2 =
        (gpsEcc s t ^ 2 - 1) * ξ ^ 2 := by field_simp [he0]
    linarith

/-- When `1 < gpsEcc s t` and `gpsRho s t < 0`, `satQuadricPrime s t` is a one-sheeted hyperboloid
of revolution. -/
theorem satQuadricPrime_eq_oneSheetHyperboloid (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (he : 1 < gpsEcc s t) (hρ : gpsRho s t < 0) :
    satQuadricPrime s t = oneSheetHyperboloid (gpsCenter s t) (gpsUnitAxis s t)
      (satTransSubspace s t) (Real.sqrt (-gpsRho s t / (gpsEcc s t ^ 2 - 1)))
      (Real.sqrt (-gpsRho s t)) := by
  have hu : gpsU s t ≠ 0 := norm_pos_iff.mp (by rw [← gpsEcc_def]; exact lt_trans zero_lt_one he)
  rw [satQuadricPrime_eq_axis_of_iff hm hs hu (ne_of_gt he)
      (fun ξ r ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ :
        ∀ ξ r, _ ↔ r ^ 2 - (gpsEcc s t ^ 2 - 1) * ξ ^ 2 = -gpsRho s t),
    quadric_eq_oneSheetHyperboloid _ _ _ (gpsEcc_sq_sub_one_pos' he) (neg_pos.mpr hρ)]

/-- When `1 < gpsEcc s t` and `gpsRho s t = 0`, `satQuadricPrime s t` is a right circular cone. -/
theorem satQuadricPrime_eq_rightCircularCone (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (he : 1 < gpsEcc s t) (hρ : gpsRho s t = 0) :
    satQuadricPrime s t = rightCircularCone (gpsCenter s t) (gpsUnitAxis s t)
      (satTransSubspace s t) 1 (Real.sqrt (gpsEcc s t ^ 2 - 1)) := by
  have hu : gpsU s t ≠ 0 := norm_pos_iff.mp (by rw [← gpsEcc_def]; exact lt_trans zero_lt_one he)
  rw [satQuadricPrime_eq_axis_of_iff hm hs hu (ne_of_gt he)
      (fun ξ r ↦ ⟨fun h ↦ by rw [hρ] at h; linarith, fun h ↦ by rw [hρ]; linarith⟩ :
        ∀ ξ r, _ ↔ r ^ 2 - (gpsEcc s t ^ 2 - 1) * ξ ^ 2 = 0),
    quadric_eq_rightCircularCone _ _ _ (gpsEcc_sq_sub_one_pos' he)]

/-- When `1 < gpsEcc s t` and `0 < gpsRho s t`, `satQuadricPrime s t` is a two-sheeted hyperboloid
of revolution. -/
theorem satQuadricPrime_eq_twoSheetHyperboloid (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (he : 1 < gpsEcc s t) (hρ : 0 < gpsRho s t) :
    satQuadricPrime s t = twoSheetHyperboloid (gpsCenter s t) (gpsUnitAxis s t)
      (satTransSubspace s t) (satMajorSemiaxis s t) (quadMinorSemiaxis s t) := by
  have hu : gpsU s t ≠ 0 := norm_pos_iff.mp (by rw [← gpsEcc_def]; exact lt_trans zero_lt_one he)
  rw [satQuadricPrime_eq_axis_of_iff hm hs hu (ne_of_gt he) (fun _ _ ↦ Iff.rfl),
    quadric_eq_twoSheetHyperboloid _ _ _ (gpsEcc_sq_sub_one_pos' he) hρ,
    ← satMajorSemiaxis_def, quadMinorSemiaxis_def, abs_of_pos hρ]

/-- When `gpsEcc s t < 1` and not all pseudoranges are equal, `satQuadricPrime s t` is a prolate
spheroid. -/
theorem satQuadricPrime_eq_prolateSpheroid (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (he : gpsEcc s t < 1) :
    satQuadricPrime s t = prolateSpheroid (gpsCenter s t) (gpsUnitAxis s t) (satTransSubspace s t)
      (satMajorSemiaxis s t) (quadMinorSemiaxis s t) := by
  have hne1 := ne_of_lt he; have hρ := gpsRho_neg_of_gpsEcc_lt_one hm hs ht he
  have h1e2 := one_sub_gpsEcc_sq_pos' he
  rw [satQuadricPrime_eq_axis_of_iff hm hs (gpsU_ne_zero_of_exists_ne hm hs ht) hne1
      (fun ξ r ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ :
        ∀ ξ r, _ ↔ r ^ 2 + (1 - gpsEcc s t ^ 2) * ξ ^ 2 = -gpsRho s t),
    quadric_eq_prolateSpheroid _ _ _ h1e2 (neg_pos.mpr hρ), satMajorSemiaxis_def,
    quadMinorSemiaxis_def, abs_of_neg hρ,
    show -gpsRho s t / (1 - gpsEcc s t ^ 2) = gpsRho s t / (gpsEcc s t ^ 2 - 1) by
      field_simp [gpsEcc_sq_sub_one_ne_zero' hne1, h1e2.ne']; ring]

/-- When `gpsEcc s t = 1` and `⟨gpsU s t, gpsV s t⟩ ≠ gpsAlpha s t`, `satQuadricPrime s t` is a
paraboloid of revolution. -/
theorem satQuadricPrime_eq_paraboloidRev (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (he : gpsEcc s t = 1) (hδ : inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t ≠ 0) :
    satQuadricPrime s t = paraboloidRev (gpsV s t + gpsLambda2 s t • gpsU s t) (satOpeningDir s t)
      (satTransSubspace s t) (satSemilatusRectum s t) := by
  set δ := inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t
  have heq : satQuadricPrime s t = {x : Eucl n | ∃ y₀ : ℝ, ∃ w' ∈ satTransSubspace s t,
      x = (gpsV s t + gpsLambda2 s t • gpsU s t) + y₀ • gpsU s t + w' ∧
        ‖w'‖ ^ 2 + 2 * (-δ) * y₀ = 0} := by
    ext s'; rw [satQuadricPrime_eq]; change (s' ∈ satAffSubspace s ∧ tildeH s t s' = 0) ↔ _
    rw [mem_satAffSubspace_iff_exists_satTrans (t := t) hm hs]; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨z₀, w', hw', rfl⟩, hh⟩; rw [tildeH_eq_paraboloidForm_of_mem' he hδ z₀ hw'] at hh
      exact ⟨z₀ - gpsLambda2 s t, w', hw', by rw [sub_smul]; module, by linarith⟩
    · rintro ⟨y₀, w', hw', hs', hpar⟩
      have hs'' : s' = gpsV s t + (y₀ + gpsLambda2 s t) • gpsU s t + w' := by
        rw [hs', add_smul]; module
      refine ⟨⟨y₀ + gpsLambda2 s t, w', hw', hs''⟩, ?_⟩
      rw [hs'', tildeH_eq_paraboloidForm_of_mem' he hδ _ hw', add_sub_cancel_right]; linarith
  rw [heq, quadric_eq_paraboloidRev _ _ _ (neg_ne_zero.mpr hδ), satOpeningDir_def,
    satSemilatusRectum_def, ite_eq_left he, abs_neg]
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  · rw [ite_eq_left (neg_pos.mpr hneg), ite_eq_right (not_lt.mpr hneg.le)]
  · rw [ite_eq_right (not_lt.mpr (neg_lt_zero.mpr hpos).le), ite_eq_left hpos]

/-- When `gpsEcc s t = 1` and `⟨gpsU s t, gpsV s t⟩ = gpsAlpha s t`, `gpsBeta s t ≤ ‖gpsV s t‖²`. -/
theorem gpsBeta_le_norm_gpsV_sq_of_gpsEcc_eq_one (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (he : gpsEcc s t = 1) (hα : inner ℝ (gpsU s t) (gpsV s t) = gpsAlpha s t) :
    gpsBeta s t ≤ ‖gpsV s t‖ ^ 2 := by
  have h0 : tildeH s t (s ⟨0, hm⟩) = 0 :=
    (satQuadricPrime_eq s t ▸ sat_mem_satQuadricPrime hm hs ⟨0, hm⟩).2
  obtain ⟨z₀, w', hw', hs0⟩ :=
    (mem_satAffSubspace_iff_exists_satTrans (t := t) hm hs).mp (sat_mem_satAffSubspace s ⟨0, hm⟩)
  rw [hs0, tildeH_gpsV_add_smul_gpsU_add_mem z₀ hw', he, hα] at h0; linarith [sq_nonneg ‖w'‖]

/-- When `gpsEcc s t = 1` and `⟨gpsU s t, gpsV s t⟩ = gpsAlpha s t`, `satQuadricPrime s t` is a
right circular cylinder of radius `√(‖gpsV s t‖² - gpsBeta s t)`. -/
theorem satQuadricPrime_eq_rightCircularCylinder (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (he : gpsEcc s t = 1) (hα : inner ℝ (gpsU s t) (gpsV s t) = gpsAlpha s t) :
    satQuadricPrime s t = rightCircularCylinder (gpsV s t) (gpsUnitAxis s t)
      (satTransSubspace s t) (Real.sqrt (‖gpsV s t‖ ^ 2 - gpsBeta s t)) := by
  have hu_eq : gpsUnitAxis s t = gpsU s t := by rw [gpsUnitAxis_def, he, inv_one, one_smul]
  have hnonneg : 0 ≤ ‖gpsV s t‖ ^ 2 - gpsBeta s t :=
    sub_nonneg.mpr (gpsBeta_le_norm_gpsV_sq_of_gpsEcc_eq_one hm hs he hα)
  have heq : satQuadricPrime s t = {x : Eucl n | ∃ ξ : ℝ, ∃ w' ∈ satTransSubspace s t,
      x = gpsV s t + ξ • gpsUnitAxis s t + w' ∧ ‖w'‖ ^ 2 = ‖gpsV s t‖ ^ 2 - gpsBeta s t} := by
    ext s'; rw [satQuadricPrime_eq]; change (s' ∈ satAffSubspace s ∧ tildeH s t s' = 0) ↔ _
    rw [mem_satAffSubspace_iff_exists_satTrans (t := t) hm hs, hu_eq]; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨z₀, w', hw', rfl⟩, hh⟩
      rw [tildeH_gpsV_add_smul_gpsU_add_mem z₀ hw', he, hα] at hh
      exact ⟨z₀, w', hw', rfl, by linarith⟩
    · rintro ⟨z₀, w', hw', rfl, hnorm⟩
      refine ⟨⟨z₀, w', hw', rfl⟩, ?_⟩
      rw [tildeH_gpsV_add_smul_gpsU_add_mem z₀ hw', he, hα]; linarith
  rw [heq, quadric_eq_rightCircularCylinder _ _ _ hnonneg]

/-- When `gpsU s t = 0`, `satQuadricPrime s t` is an affine sphere inside `satAffSubspace s`. -/
theorem satQuadricPrime_eq_affineSphere_of_gpsU_eq_zero (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (hu : gpsU s t = 0) :
    satQuadricPrime s t = affineSphere (satAffSubspace s) (gpsV s t) (eqTimeRadius s t) := by
  ext s'; rw [satQuadricPrime_eq, mem_affineSphere_iff]
  exact and_congr_right fun _ ↦ tildeH_eq_zero_iff_of_gpsU_eq_zero hm hs hu s'

/-- Complete shape classification of `satQuadricPrime s t` when `m > 0`, `s` is affinely
independent, and not all pseudoranges are equal (without assuming `(gpsSqSolSet s t).Nontrivial`).
-/
theorem satQuadricPrime_classification (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) :
    (1 < gpsEcc s t → 0 < gpsRho s t →
      satQuadricPrime s t = twoSheetHyperboloid (gpsCenter s t) (gpsUnitAxis s t)
        (satTransSubspace s t) (satMajorSemiaxis s t) (quadMinorSemiaxis s t) ∧
        0 < satMajorSemiaxis s t ∧ 0 < quadMinorSemiaxis s t) ∧
    (1 < gpsEcc s t → gpsRho s t < 0 →
      satQuadricPrime s t = oneSheetHyperboloid (gpsCenter s t) (gpsUnitAxis s t)
        (satTransSubspace s t) (Real.sqrt (-gpsRho s t / (gpsEcc s t ^ 2 - 1)))
        (Real.sqrt (-gpsRho s t)) ∧
        0 < Real.sqrt (-gpsRho s t / (gpsEcc s t ^ 2 - 1)) ∧ 0 < Real.sqrt (-gpsRho s t)) ∧
    (1 < gpsEcc s t → gpsRho s t = 0 →
      satQuadricPrime s t = rightCircularCone (gpsCenter s t) (gpsUnitAxis s t)
        (satTransSubspace s t) 1 (Real.sqrt (gpsEcc s t ^ 2 - 1)) ∧
        0 < Real.sqrt (gpsEcc s t ^ 2 - 1)) ∧
    (gpsEcc s t < 1 →
      satQuadricPrime s t = prolateSpheroid (gpsCenter s t) (gpsUnitAxis s t)
        (satTransSubspace s t) (satMajorSemiaxis s t) (quadMinorSemiaxis s t) ∧
        0 < quadMinorSemiaxis s t ∧ quadMinorSemiaxis s t < satMajorSemiaxis s t) ∧
    (gpsEcc s t = 1 → inner ℝ (gpsU s t) (gpsV s t) ≠ gpsAlpha s t →
      satQuadricPrime s t = paraboloidRev (gpsV s t + gpsLambda2 s t • gpsU s t)
        (satOpeningDir s t) (satTransSubspace s t) (satSemilatusRectum s t) ∧
        0 < satSemilatusRectum s t) ∧
    (gpsEcc s t = 1 → inner ℝ (gpsU s t) (gpsV s t) = gpsAlpha s t →
      gpsBeta s t ≤ ‖gpsV s t‖ ^ 2 ∧
      satQuadricPrime s t = rightCircularCylinder (gpsV s t) (gpsUnitAxis s t)
        (satTransSubspace s t) (Real.sqrt (‖gpsV s t‖ ^ 2 - gpsBeta s t))) := by
  refine ⟨fun he hρ ↦ ⟨satQuadricPrime_eq_twoSheetHyperboloid hm hs he hρ,
      Real.sqrt_pos.mpr (div_pos hρ (gpsEcc_sq_sub_one_pos' he)),
      by rw [quadMinorSemiaxis_def, abs_of_pos hρ]; exact Real.sqrt_pos.mpr hρ⟩,
    fun he hρ ↦ ⟨satQuadricPrime_eq_oneSheetHyperboloid hm hs he hρ,
      Real.sqrt_pos.mpr (div_pos (neg_pos.mpr hρ) (gpsEcc_sq_sub_one_pos' he)),
      Real.sqrt_pos.mpr (neg_pos.mpr hρ)⟩,
    fun he hρ ↦ ⟨satQuadricPrime_eq_rightCircularCone hm hs he hρ,
      Real.sqrt_pos.mpr (gpsEcc_sq_sub_one_pos' he)⟩,
    fun he ↦ ?_, fun he hα ↦ ?_,
    fun he hα ↦ ⟨gpsBeta_le_norm_gpsV_sq_of_gpsEcc_eq_one hm hs he hα,
      satQuadricPrime_eq_rightCircularCylinder hm hs he hα⟩⟩
  · have hρ := gpsRho_neg_of_gpsEcc_lt_one hm hs ht he
    exact ⟨satQuadricPrime_eq_prolateSpheroid hm hs ht he,
      by rw [quadMinorSemiaxis_def, abs_of_neg hρ]; exact Real.sqrt_pos.mpr (neg_pos.mpr hρ),
      quadMinorSemiaxis_lt_satMajorSemiaxis hm hs ht he⟩
  · have hδ : inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t ≠ 0 := sub_ne_zero.mpr hα
    exact ⟨satQuadricPrime_eq_paraboloidRev hm hs he hδ,
      by rw [satSemilatusRectum_def, ite_eq_left he]; exact abs_pos.mpr hδ⟩

end SatQuadricPrimeClassification

/-! ## Four-satellite family of quadric shapes -/

section ExampleQuadrics

/-- Four affinely independent satellite positions `(-1,0,0)`, `(1,0,0)`, `(0,1,0)`, and `(3,0,4)`
in `Eucl 3`. -/
@[expose] def exQuadricsS : Fin 4 → Eucl 3 :=
  ![WithLp.toLp 2 ![-1, 0, 0], WithLp.toLp 2 ![1, 0, 0],
    WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![3, 0, 4]]

@[simp] theorem exQuadricsS_zero : exQuadricsS 0 = WithLp.toLp 2 ![-1, 0, 0] := rfl
@[simp] theorem exQuadricsS_one : exQuadricsS 1 = WithLp.toLp 2 ![1, 0, 0] := rfl
@[simp] theorem exQuadricsS_two : exQuadricsS 2 = WithLp.toLp 2 ![0, 1, 0] := rfl
@[simp] theorem exQuadricsS_three : exQuadricsS 3 = WithLp.toLp 2 ![3, 0, 4] := rfl

/-- In `exQuadricsS`, the satellite difference subspace spans all of `Eucl 3`. -/
theorem satDirSubspace_exQuadricsS : satDirSubspace exQuadricsS = ⊤ := by
  rw [satDirSubspace_eq_span_sub exQuadricsS (by decide : 0 < 4), eq_top_iff]
  have he₀ : WithLp.toLp 2 ![1, 0, 0] ∈
      Submodule.span ℝ (Set.range fun i : Fin 4 ↦ exQuadricsS i - exQuadricsS 0) := by
    rw [show WithLp.toLp 2 ![1, 0, 0] = (2 : ℝ)⁻¹ • (exQuadricsS 1 - exQuadricsS 0) by
      ext j; fin_cases j <;> simp; ring]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  have he₁ : WithLp.toLp 2 ![0, 1, 0] ∈
      Submodule.span ℝ (Set.range fun i : Fin 4 ↦ exQuadricsS i - exQuadricsS 0) := by
    rw [show WithLp.toLp 2 ![0, 1, 0] =
      (exQuadricsS 2 - exQuadricsS 0) - WithLp.toLp 2 ![1, 0, 0] by ext j; fin_cases j <;> simp]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨2, rfl⟩) he₀
  have he₂ : WithLp.toLp 2 ![0, 0, 1] ∈
      Submodule.span ℝ (Set.range fun i : Fin 4 ↦ exQuadricsS i - exQuadricsS 0) := by
    rw [show WithLp.toLp 2 ![0, 0, 1] = (4 : ℝ)⁻¹ • ((exQuadricsS 3 - exQuadricsS 0) -
      (4 : ℝ) • WithLp.toLp 2 ![1, 0, 0]) by ext j; fin_cases j <;> simp; ring]
    exact Submodule.smul_mem _ _
      (Submodule.sub_mem _ (Submodule.subset_span ⟨3, rfl⟩) (Submodule.smul_mem _ _ he₀))
  intro x _
  rw [show x = x 0 • WithLp.toLp 2 ![1, 0, 0] + x 1 • WithLp.toLp 2 ![0, 1, 0] +
    x 2 • WithLp.toLp 2 ![0, 0, 1] by ext j; fin_cases j <;> simp]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ he₀)
    (Submodule.smul_mem _ _ he₁)) (Submodule.smul_mem _ _ he₂)

/-- The four satellites in `exQuadricsS` are affinely independent. -/
theorem affineIndependent_exQuadricsS : AffineIndependent ℝ exQuadricsS := by
  rw [← finrank_satDirSubspace_eq_iff_affineIndependent exQuadricsS (by decide : 0 < 4),
    satDirSubspace_exQuadricsS, finrank_top, finrank_euclideanSpace_fin]

/-- The affine span of `exQuadricsS` is all of `Eucl 3`. -/
theorem satAffSubspace_exQuadricsS : satAffSubspace exQuadricsS = ⊤ := by
  rw [eq_top_iff]; intro x _
  rw [mem_satAffSubspace_iff_sub_mem (0 : Fin 4), satDirSubspace_exQuadricsS]
  exact Submodule.mem_top

private theorem satDirSubspace_exQuadricsS_orth : (satDirSubspace exQuadricsS)ᗮ = ⊥ := by
  rw [satDirSubspace_exQuadricsS, Submodule.top_orthogonal_eq_bot]

private theorem exQuadrics_gpsParams (τ : ℝ) :
    gpsV exQuadricsS ![0, 0, 0, τ] = WithLp.toLp 2 ![0, 0, 3 - τ ^ 2 / 8] ∧
    gpsBeta exQuadricsS ![0, 0, 0, τ] = -1 ∧
    gpsU exQuadricsS ![0, 0, 0, τ] = WithLp.toLp 2 ![0, 0, τ / 4] ∧
    gpsAlpha exQuadricsS ![0, 0, 0, τ] = 0 := by
  have hb : (gpsB exQuadricsS).mulVec (vecPair (WithLp.toLp 2 ![0, 0, 3 - τ ^ 2 / 8]) (-1)) =
      fun i ↦ ‖exQuadricsS i‖ ^ 2 - (![0, 0, 0, τ] : Fin 4 → ℝ) i ^ 2 := by
    ext i; rw [gpsB_mulVec_vecPair]
    fin_cases i <;> simp [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; ring
  have ha : (gpsA exQuadricsS ![0, 0, 0, τ]).mulVec
      (vecTriple 1 (WithLp.toLp 2 ![0, 0, τ / 4]) (2 * 0)) = 0 := by
    ext i; rw [gpsA_mulVec_vecTriple, mul_one, mul_zero, sub_zero]
    fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_three]
  have hmem_aff : WithLp.toLp 2 ![0, 0, 3 - τ ^ 2 / 8] ∈ satAffSubspace exQuadricsS := by
    rw [satAffSubspace_exQuadricsS]; exact AffineSubspace.mem_top ℝ (Eucl 3) _
  have hmem_dir : WithLp.toLp 2 ![0, 0, τ / 4] ∈ satDirSubspace exQuadricsS := by
    rw [satDirSubspace_exQuadricsS]; exact Submodule.mem_top
  exact ⟨(gpsV_eq_of_spec (by decide : 0 < 4) affineIndependent_exQuadricsS hb hmem_aff).symm,
    (gpsBeta_eq_of_spec (by decide : 0 < 4) affineIndependent_exQuadricsS hb hmem_aff).symm,
    (gpsU_eq_of_spec (by decide : 0 < 4) affineIndependent_exQuadricsS ha hmem_dir).symm,
    (gpsAlpha_eq_of_spec (by decide : 0 < 4) affineIndependent_exQuadricsS ha hmem_dir).symm⟩

/-- Eccentricity `|τ| / 4` of the one-parameter pseudorange family `![0, 0, 0, τ]` on
`exQuadricsS`. -/
theorem gpsEcc_exQuadrics_param (τ : ℝ) : gpsEcc exQuadricsS ![0, 0, 0, τ] = |τ| / 4 := by
  rw [gpsEcc_def, (exQuadrics_gpsParams τ).2.2.1, PiLp.norm_eq_of_L2]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, zero_add]
  rw [Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]

private theorem gpsG0_exQuadrics_param (τ b : ℝ) : gpsG0 exQuadricsS ![0, 0, 0, τ] b =
    (τ ^ 2 / 16 - 1) * b ^ 2 + (τ * (24 - τ ^ 2) / 16) * b + (3 - τ ^ 2 / 8) ^ 2 + 1 := by
  obtain ⟨hv, hβ, hu, hα⟩ := exQuadrics_gpsParams τ; rw [gpsG0_def, hu, hv, hα, hβ]
  simp [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Fin.sum_univ_three]; ring

private theorem gpsRho_exQuadrics_param (τ : ℝ) : gpsRho exQuadricsS ![0, 0, 0, τ] =
    (τ * (24 - τ ^ 2) / 32) ^ 2 / (τ ^ 2 / 16 - 1) - (3 - τ ^ 2 / 8) ^ 2 - 1 := by
  obtain ⟨hv, hβ, hu, hα⟩ := exQuadrics_gpsParams τ
  rw [gpsRho_def, gpsEcc_exQuadrics_param, hu, hv, hα, hβ]
  simp [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, div_pow, sq_abs]; ring

private theorem mem_gpsSqSolSet_exQuadrics_param_iff (τ b : ℝ) (x : Eucl 3) :
    (b, x) ∈ gpsSqSolSet exQuadricsS ![0, 0, 0, τ] ↔
      x = WithLp.toLp 2 ![0, 0, 3 - τ ^ 2 / 8 + (τ / 4) * b] ∧
        gpsG0 exQuadricsS ![0, 0, 0, τ] b = 0 := by
  obtain ⟨hv, hβ, hu, hα⟩ := exQuadrics_gpsParams τ
  rw [mem_gpsSqSolSet_iff_orth (by decide : 0 < 4) affineIndependent_exQuadricsS]
  simp only [satDirSubspace_exQuadricsS_orth, Submodule.mem_bot, exists_eq_left, add_zero,
    norm_zero, zero_pow two_ne_zero, gpsG0_def]; rw [hv, hu, hα, hβ]
  rw [show WithLp.toLp 2 ![0, 0, 3 - τ ^ 2 / 8] + b • WithLp.toLp 2 ![0, 0, τ / 4] =
      WithLp.toLp 2 ![0, 0, 3 - τ ^ 2 / 8 + (τ / 4) * b] by ext j; fin_cases j <;> simp; ring]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private theorem gpsSolSet_exQuadrics_param_eq (τ : ℝ) :
    gpsSolSet exQuadricsS ![0, 0, 0, τ] =
      {p ∈ gpsSqSolSet exQuadricsS ![0, 0, 0, τ] | p.1 ≤ 0 ∧ p.1 ≤ τ} := by
  ext ⟨b, x⟩; rw [mem_gpsSolSet_iff, mem_gpsIneqSet_iff]; simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ ⟨h 0, h 3⟩,
    fun ⟨h0, h3⟩ i ↦ by fin_cases i <;> simp [h0, h3]⟩

private theorem exQuadrics_param_quad_pair {τ a r₀ d : ℝ} (ha : a ≠ 0) (hd : 0 < d)
    (hfact : ∀ b : ℝ, gpsG0 exQuadricsS ![0, 0, 0, τ] b = a * ((b - r₀) ^ 2 - d)) :
    gpsSqSolSet exQuadricsS ![0, 0, 0, τ] =
      {(r₀ + Real.sqrt d, WithLp.toLp 2 ![0, 0, 3 - τ ^ 2 / 8 + (τ / 4) * (r₀ + Real.sqrt d)]),
       (r₀ - Real.sqrt d,
         WithLp.toLp 2 ![0, 0, 3 - τ ^ 2 / 8 + (τ / 4) * (r₀ - Real.sqrt d)])} ∧
    (gpsSqSolSet exQuadricsS ![0, 0, 0, τ]).ncard = 2 := by
  have hr : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hg0 : ∀ b : ℝ, gpsG0 exQuadricsS ![0, 0, 0, τ] b = 0 ↔
      b = r₀ + Real.sqrt d ∨ b = r₀ - Real.sqrt d := fun b ↦ by
    rw [hfact b, mul_eq_zero, or_iff_right ha, sub_eq_zero]; nth_rw 1 [← Real.sq_sqrt hd.le]
    rw [sq_eq_sq_iff_eq_or_eq_neg]
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
  have hsq : gpsSqSolSet exQuadricsS ![0, 0, 0, τ] =
      {(r₀ + Real.sqrt d, WithLp.toLp 2 ![0, 0, 3 - τ ^ 2 / 8 + (τ / 4) * (r₀ + Real.sqrt d)]),
       (r₀ - Real.sqrt d,
         WithLp.toLp 2 ![0, 0, 3 - τ ^ 2 / 8 + (τ / 4) * (r₀ - Real.sqrt d)])} := by
    ext ⟨b, x⟩; rw [mem_gpsSqSolSet_exQuadrics_param_iff, hg0]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    exact ⟨fun ⟨hx, h⟩ ↦ h.elim (fun r ↦ Or.inl ⟨r, by rw [hx, r]⟩)
        (fun r ↦ Or.inr ⟨r, by rw [hx, r]⟩),
      fun h ↦ h.elim (fun ⟨rfl, r2⟩ ↦ ⟨r2, Or.inl rfl⟩) (fun ⟨rfl, r2⟩ ↦ ⟨r2, Or.inr rfl⟩)⟩
  exact ⟨hsq, by
    rw [hsq]; exact Set.ncard_pair fun h ↦ by
      have hfst : r₀ + Real.sqrt d = r₀ - Real.sqrt d := congrArg Prod.fst h; linarith⟩

private theorem exQuadrics_param_singleton {τ b₀ : ℝ}
    (hg0 : ∀ b : ℝ, gpsG0 exQuadricsS ![0, 0, 0, τ] b = 0 ↔ b = b₀) (h₀ : b₀ ≤ 0 ∧ b₀ ≤ τ) :
    (gpsSqSolSet exQuadricsS ![0, 0, 0, τ]).ncard = 1 ∧
    (gpsSolSet exQuadricsS ![0, 0, 0, τ]).ncard = 1 := by
  have hsq : gpsSqSolSet exQuadricsS ![0, 0, 0, τ] =
      {(b₀, WithLp.toLp 2 ![0, 0, 3 - τ ^ 2 / 8 + (τ / 4) * b₀])} := by
    ext ⟨b, x⟩; rw [mem_gpsSqSolSet_exQuadrics_param_iff, hg0]
    simp only [Set.mem_singleton_iff, Prod.mk.injEq]
    exact ⟨fun ⟨hx, hb⟩ ↦ ⟨hb, by rw [hx, hb]⟩, fun ⟨rfl, hx⟩ ↦ ⟨hx, rfl⟩⟩
  have hsol : gpsSolSet exQuadricsS ![0, 0, 0, τ] =
      {(b₀, WithLp.toLp 2 ![0, 0, 3 - τ ^ 2 / 8 + (τ / 4) * b₀])} := by
    rw [gpsSolSet_exQuadrics_param_eq, hsq]; ext ⟨b, x⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    exact ⟨And.left, fun ⟨rfl, r2⟩ ↦ ⟨⟨rfl, r2⟩, h₀⟩⟩
  exact ⟨by rw [hsq, Set.ncard_singleton], by rw [hsol, Set.ncard_singleton]⟩

private theorem exQuadrics_pair_sol_singleton {τ b₁ b₂ : ℝ}
    (hsq : gpsSqSolSet exQuadricsS ![0, 0, 0, τ] =
      {(b₁, WithLp.toLp 2 ![0, 0, 3 - τ ^ 2 / 8 + (τ / 4) * b₁]),
       (b₂, WithLp.toLp 2 ![0, 0, 3 - τ ^ 2 / 8 + (τ / 4) * b₂])})
    (h₁ : ¬ (b₁ ≤ 0 ∧ b₁ ≤ τ)) (h₂ : b₂ ≤ 0 ∧ b₂ ≤ τ) :
    (gpsSolSet exQuadricsS ![0, 0, 0, τ]).ncard = 1 := by
  have hsol : gpsSolSet exQuadricsS ![0, 0, 0, τ] =
      {(b₂, WithLp.toLp 2 ![0, 0, 3 - τ ^ 2 / 8 + (τ / 4) * b₂])} := by
    rw [gpsSolSet_exQuadrics_param_eq, hsq]; ext ⟨b, x⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    exact ⟨fun ⟨h, hb⟩ ↦ h.elim (fun ⟨hb1, _⟩ ↦ absurd (hb1 ▸ hb) h₁) id,
      fun ⟨rfl, r2⟩ ↦ ⟨Or.inr ⟨rfl, r2⟩, h₂⟩⟩
  rw [hsol, Set.ncard_singleton]

/-- Pseudoranges `(0, √2, √2/2, 4√2)` on `exQuadricsS` (right circular cylinder case). -/
@[expose] def exQuadricsT1 : Fin 4 → ℝ := ![0, Real.sqrt 2, Real.sqrt 2 / 2, 4 * Real.sqrt 2]
/-- Pseudoranges `(0, 0, 0, 0)` on `exQuadricsS` (sphere case). -/
@[expose] def exQuadricsT2 : Fin 4 → ℝ := ![0, 0, 0, 0]
/-- Pseudoranges `(0, 0, 0, 2)` on `exQuadricsS` (prolate spheroid case). -/
@[expose] def exQuadricsT3 : Fin 4 → ℝ := ![0, 0, 0, 2]
/-- Pseudoranges `(0, 0, 0, 4)` on `exQuadricsS` (paraboloid of revolution case). -/
@[expose] def exQuadricsT4 : Fin 4 → ℝ := ![0, 0, 0, 4]
/-- Pseudoranges `(0, 0, 0, 13/3)` on `exQuadricsS` (solvable two-sheeted hyperboloid case). -/
@[expose] def exQuadricsT5 : Fin 4 → ℝ := ![0, 0, 0, 13 / 3]
/-- Pseudoranges `(0, 0, 0, 2√5)` on `exQuadricsS` (right circular cone case). -/
@[expose] def exQuadricsT6 : Fin 4 → ℝ := ![0, 0, 0, 2 * Real.sqrt 5]
/-- Pseudoranges `(0, 0, 0, 5)` on `exQuadricsS` (one-sheeted hyperboloid case). -/
@[expose] def exQuadricsT7 : Fin 4 → ℝ := ![0, 0, 0, 5]
/-- Pseudoranges `(0, 0, 0, 6)` on `exQuadricsS` (unsolvable two-sheeted hyperboloid case). -/
@[expose] def exQuadricsT8 : Fin 4 → ℝ := ![0, 0, 0, 6]

theorem exQuadricsT1_def :
    exQuadricsT1 = ![0, Real.sqrt 2, Real.sqrt 2 / 2, 4 * Real.sqrt 2] := rfl
theorem exQuadricsT2_def : exQuadricsT2 = ![0, 0, 0, 0] := rfl
theorem exQuadricsT3_def : exQuadricsT3 = ![0, 0, 0, 2] := rfl
theorem exQuadricsT4_def : exQuadricsT4 = ![0, 0, 0, 4] := rfl
theorem exQuadricsT5_def : exQuadricsT5 = ![0, 0, 0, 13 / 3] := rfl
theorem exQuadricsT6_def : exQuadricsT6 = ![0, 0, 0, 2 * Real.sqrt 5] := rfl
theorem exQuadricsT7_def : exQuadricsT7 = ![0, 0, 0, 5] := rfl
theorem exQuadricsT8_def : exQuadricsT8 = ![0, 0, 0, 6] := rfl

/-- For `t = (0, √2, √2/2, 4√2)` on `exQuadricsS`, `satQuadricPrime` is a right circular
cylinder of positive radius `3 / 4`, and both `gpsSqSolSet` and `gpsSolSet` are empty. -/
theorem table2_row1 :
    satQuadricPrime exQuadricsS exQuadricsT1 = rightCircularCylinder
      (gpsV exQuadricsS exQuadricsT1) (gpsUnitAxis exQuadricsS exQuadricsT1)
      (satTransSubspace exQuadricsS exQuadricsT1) (3 / 4) ∧
    (0 : ℝ) < 3 / 4 ∧
    gpsSqSolSet exQuadricsS exQuadricsT1 = ∅ ∧ (gpsSqSolSet exQuadricsS exQuadricsT1).ncard = 0 ∧
    gpsSolSet exQuadricsS exQuadricsT1 = ∅ ∧ (gpsSolSet exQuadricsS exQuadricsT1).ncard = 0 := by
  have hb : (gpsB exQuadricsS).mulVec (vecPair (WithLp.toLp 2 ![-1 / 2, 1 / 4, -1 / 2]) 0) =
      fun i ↦ ‖exQuadricsS i‖ ^ 2 - exQuadricsT1 i ^ 2 := by
    ext i; rw [gpsB_mulVec_vecPair]
    fin_cases i <;> simp [exQuadricsT1, PiLp.inner_apply, PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_three, div_pow, mul_pow] <;> norm_num
  have ha : (gpsA exQuadricsS exQuadricsT1).mulVec
      (vecTriple 1 (WithLp.toLp 2 ![Real.sqrt 2 / 2, 0, Real.sqrt 2 / 2])
        (2 * (-Real.sqrt 2 / 2))) = 0 := by
    ext i; rw [gpsA_mulVec_vecTriple, mul_one]
    fin_cases i <;> (simp [exQuadricsT1, PiLp.inner_apply, Fin.sum_univ_three]; ring)
  have haff : WithLp.toLp 2 ![-1 / 2, 1 / 4, -1 / 2] ∈ satAffSubspace exQuadricsS := by
    rw [satAffSubspace_exQuadricsS]; exact AffineSubspace.mem_top ℝ (Eucl 3) _
  have hdir : WithLp.toLp 2 ![Real.sqrt 2 / 2, 0, Real.sqrt 2 / 2] ∈
      satDirSubspace exQuadricsS := by rw [satDirSubspace_exQuadricsS]; exact Submodule.mem_top
  have hv := (gpsV_eq_of_spec (by decide : 0 < 4) affineIndependent_exQuadricsS hb haff).symm
  have hβ := (gpsBeta_eq_of_spec (by decide : 0 < 4) affineIndependent_exQuadricsS hb haff).symm
  have hu := (gpsU_eq_of_spec (by decide : 0 < 4) affineIndependent_exQuadricsS ha hdir).symm
  have hα :=
    (gpsAlpha_eq_of_spec (by decide : 0 < 4) affineIndependent_exQuadricsS ha hdir).symm
  have he : gpsEcc exQuadricsS exQuadricsT1 = 1 := by
    rw [gpsEcc_def, hu, PiLp.norm_eq_of_L2]; simp [Fin.sum_univ_three, div_pow]; norm_num
  have hinner : inner ℝ (gpsU exQuadricsS exQuadricsT1) (gpsV exQuadricsS exQuadricsT1) =
      gpsAlpha exQuadricsS exQuadricsT1 := by
    rw [hu, hv, hα]; simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  have hnormv : ‖gpsV exQuadricsS exQuadricsT1‖ ^ 2 - gpsBeta exQuadricsS exQuadricsT1 =
      9 / 16 := by rw [hv, hβ, PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_three]; norm_num
  have hcyl := satQuadricPrime_eq_rightCircularCylinder (by decide : 0 < 4)
    affineIndependent_exQuadricsS he hinner
  rw [hnormv, show Real.sqrt (9 / 16) = 3 / 4 by
    rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hcyl
  have hsq : gpsSqSolSet exQuadricsS exQuadricsT1 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; rintro ⟨b, x⟩ hp
    obtain ⟨y, hy, _, hg⟩ :=
      (mem_gpsSqSolSet_iff_orth (by decide : 0 < 4) affineIndependent_exQuadricsS).mp hp
    rw [satDirSubspace_exQuadricsS_orth, Submodule.mem_bot] at hy
    rw [hy, norm_zero, zero_pow two_ne_zero, zero_add, show ‖gpsU _ _‖ = 1 by rwa [← gpsEcc_def],
      hinner] at hg; linarith
  have hsol : gpsSolSet exQuadricsS exQuadricsT1 = ∅ := by
    rw [gpsSolSet_eq_gpsSqSolSet_inter, hsq, Set.empty_inter]
  exact ⟨hcyl, by norm_num, hsq, by simp [hsq], hsol, by simp [hsol]⟩

/-- For `t = (0, 0, 0, 0)` on `exQuadricsS`, `satQuadricPrime` is an affine sphere in `⊤` of
positive radius `√10`, `gpsSqSolSet` has `2` solutions, and `gpsSolSet` has `1` solution. -/
theorem table2_row2 :
    satQuadricPrime exQuadricsS exQuadricsT2 =
      affineSphere ⊤ (WithLp.toLp 2 ![0, 0, 3]) (Real.sqrt 10) ∧
    (0 : ℝ) < Real.sqrt 10 ∧ (gpsSqSolSet exQuadricsS exQuadricsT2).ncard = 2 ∧
    (gpsSolSet exQuadricsS exQuadricsT2).ncard = 1 := by
  have hu : gpsU exQuadricsS exQuadricsT2 = 0 := by
    rw [exQuadricsT2_def, (exQuadrics_gpsParams 0).2.2.1]; ext j; fin_cases j <;> simp
  have hv : gpsV exQuadricsS exQuadricsT2 = WithLp.toLp 2 ![0, 0, 3] := by
    rw [exQuadricsT2_def, (exQuadrics_gpsParams 0).1]; ext j; fin_cases j <;> simp
  have hrad : eqTimeRadius exQuadricsS exQuadricsT2 = Real.sqrt 10 := by
    rw [eqTimeRadius_def, eqTimeRadiusSq_def, hv, exQuadricsT2_def,
      (exQuadrics_gpsParams 0).2.1, (exQuadrics_gpsParams 0).2.2.2, PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_three]; norm_num
  have hsph := satQuadricPrime_eq_affineSphere_of_gpsU_eq_zero (by decide : 0 < 4)
    affineIndependent_exQuadricsS hu
  rw [satAffSubspace_exQuadricsS, hv, hrad] at hsph
  have hs10 : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨hsq, hncard⟩ := exQuadrics_param_quad_pair (τ := 0) (a := -1) (r₀ := 0) (d := 10)
    (by norm_num) (by norm_num) fun b ↦ by rw [gpsG0_exQuadrics_param]; ring
  rw [exQuadricsT2_def]
  exact ⟨exQuadricsT2_def ▸ hsph, hs10, hncard,
    exQuadrics_pair_sol_singleton hsq (fun h ↦ by linarith [h.1]) ⟨by linarith, by linarith⟩⟩

/-- For `t = (0, 0, 0, 2)` on `exQuadricsS`, `satQuadricPrime` is a prolate spheroid with
`0 < quadMinorSemiaxis < satMajorSemiaxis`, `gpsSqSolSet` has `2` solutions, and `gpsSolSet` has
`1` solution. -/
theorem table2_row3 :
    satQuadricPrime exQuadricsS exQuadricsT3 = prolateSpheroid (gpsCenter exQuadricsS exQuadricsT3)
      (gpsUnitAxis exQuadricsS exQuadricsT3) (satTransSubspace exQuadricsS exQuadricsT3)
      (satMajorSemiaxis exQuadricsS exQuadricsT3) (quadMinorSemiaxis exQuadricsS exQuadricsT3) ∧
    0 < quadMinorSemiaxis exQuadricsS exQuadricsT3 ∧
    quadMinorSemiaxis exQuadricsS exQuadricsT3 < satMajorSemiaxis exQuadricsS exQuadricsT3 ∧
    (gpsSqSolSet exQuadricsS exQuadricsT3).ncard = 2 ∧
    (gpsSolSet exQuadricsS exQuadricsT3).ncard = 1 := by
  have ht : ∃ i j : Fin 4, exQuadricsT3 i ≠ exQuadricsT3 j := ⟨0, 3, by simp [exQuadricsT3]⟩
  have he : gpsEcc exQuadricsS exQuadricsT3 < 1 := by
    rw [exQuadricsT3_def, gpsEcc_exQuadrics_param]; norm_num
  obtain ⟨hsat, hb_pos, hlt⟩ :=
    (satQuadricPrime_classification (by decide : 0 < 4) affineIndependent_exQuadricsS ht).2.2.2.1
      he
  have hr : 0 < Real.sqrt (112 / 9) := Real.sqrt_pos.mpr (by norm_num)
  have h5_lt_r : 5 / 3 < Real.sqrt (112 / 9) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  obtain ⟨hsq, hncard⟩ := exQuadrics_param_quad_pair (τ := 2) (a := -(3 / 4)) (r₀ := 5 / 3)
    (d := 112 / 9) (by norm_num) (by norm_num) fun b ↦ by rw [gpsG0_exQuadrics_param]; ring
  exact ⟨hsat, hb_pos, hlt, by rw [exQuadricsT3_def]; exact hncard, by
    rw [exQuadricsT3_def]; exact exQuadrics_pair_sol_singleton hsq
      (fun h ↦ by linarith [h.1]) ⟨by linarith, by linarith⟩⟩

/-- For `t = (0, 0, 0, 4)` on `exQuadricsS`, `satQuadricPrime` is a paraboloid of revolution with
positive semilatus rectum `1`, `gpsSqSolSet` has `1` solution, and `gpsSolSet` has `1` solution. -/
theorem table2_row4 :
    satQuadricPrime exQuadricsS exQuadricsT4 = paraboloidRev
      (gpsV exQuadricsS exQuadricsT4 + gpsLambda2 exQuadricsS exQuadricsT4 •
        gpsU exQuadricsS exQuadricsT4)
      (satOpeningDir exQuadricsS exQuadricsT4) (satTransSubspace exQuadricsS exQuadricsT4)
      (satSemilatusRectum exQuadricsS exQuadricsT4) ∧
    0 < satSemilatusRectum exQuadricsS exQuadricsT4 ∧
    (gpsSqSolSet exQuadricsS exQuadricsT4).ncard = 1 ∧
    (gpsSolSet exQuadricsS exQuadricsT4).ncard = 1 := by
  have ht : ∃ i j : Fin 4, exQuadricsT4 i ≠ exQuadricsT4 j := ⟨0, 3, by simp [exQuadricsT4]⟩
  have he : gpsEcc exQuadricsS exQuadricsT4 = 1 := by
    rw [exQuadricsT4_def, gpsEcc_exQuadrics_param]; norm_num
  have hα : inner ℝ (gpsU exQuadricsS exQuadricsT4) (gpsV exQuadricsS exQuadricsT4) ≠
      gpsAlpha exQuadricsS exQuadricsT4 := by
    obtain ⟨hv, _, hu, hα0⟩ := exQuadrics_gpsParams 4
    rw [exQuadricsT4_def, hu, hv, hα0]; simp [PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  obtain ⟨hsat, hp_pos⟩ :=
    (satQuadricPrime_classification (by decide : 0 < 4) affineIndependent_exQuadricsS
      ht).2.2.2.2.1 he hα
  obtain ⟨h1, h2⟩ := exQuadrics_param_singleton (τ := 4) (b₀ := -1) (fun b ↦ by
    rw [gpsG0_exQuadrics_param]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
    ⟨by norm_num, by norm_num⟩
  exact ⟨hsat, hp_pos, by rw [exQuadricsT4_def]; exact h1, by rw [exQuadricsT4_def]; exact h2⟩

/-- For `t = (0, 0, 0, 13/3)` on `exQuadricsS`, `satQuadricPrime` is a two-sheeted hyperboloid
of revolution with positive semiaxes, `gpsSqSolSet` has `2` solutions, and `gpsSolSet` has `2`
solutions. -/
theorem table2_row5 :
    satQuadricPrime exQuadricsS exQuadricsT5 = twoSheetHyperboloid
      (gpsCenter exQuadricsS exQuadricsT5) (gpsUnitAxis exQuadricsS exQuadricsT5)
      (satTransSubspace exQuadricsS exQuadricsT5)
      (satMajorSemiaxis exQuadricsS exQuadricsT5) (quadMinorSemiaxis exQuadricsS exQuadricsT5) ∧
    0 < satMajorSemiaxis exQuadricsS exQuadricsT5 ∧ 0 < quadMinorSemiaxis exQuadricsS exQuadricsT5 ∧
    (gpsSqSolSet exQuadricsS exQuadricsT5).ncard = 2 ∧
    (gpsSolSet exQuadricsS exQuadricsT5).ncard = 2 := by
  have ht : ∃ i j : Fin 4, exQuadricsT5 i ≠ exQuadricsT5 j := ⟨0, 3, by norm_num [exQuadricsT5]⟩
  have he : 1 < gpsEcc exQuadricsS exQuadricsT5 := by
    rw [exQuadricsT5_def, gpsEcc_exQuadrics_param]; norm_num
  have hρ : 0 < gpsRho exQuadricsS exQuadricsT5 := by
    rw [exQuadricsT5_def, gpsRho_exQuadrics_param]; norm_num
  obtain ⟨hsat, ha_pos, hb_pos⟩ :=
    (satQuadricPrime_classification (by decide : 0 < 4) affineIndependent_exQuadricsS ht).1 he hρ
  have hr : 0 < Real.sqrt (5236 / 625) := Real.sqrt_pos.mpr (by norm_num)
  have hr_lt : Real.sqrt (5236 / 625) < 611 / 150 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 611 / 150)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  obtain ⟨hsq, hncard⟩ := exQuadrics_param_quad_pair (τ := 13 / 3) (a := 25 / 144)
    (r₀ := -(611 / 150)) (d := 5236 / 625) (by norm_num) (by norm_num) fun b ↦ by
      rw [gpsG0_exQuadrics_param]; ring
  have hsol : gpsSolSet exQuadricsS exQuadricsT5 = gpsSqSolSet exQuadricsS exQuadricsT5 := by
    rw [exQuadricsT5_def, gpsSolSet_exQuadrics_param_eq, hsq]
    ext ⟨b, x⟩; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq]
    exact ⟨And.left, fun h ↦ ⟨h, by rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      exact ⟨by linarith, by linarith⟩⟩⟩
  exact ⟨hsat, ha_pos, hb_pos, by rw [exQuadricsT5_def]; exact hncard,
    by rw [hsol, exQuadricsT5_def]; exact hncard⟩

/-- For `t = (0, 0, 0, 2√5)` on `exQuadricsS`, `satQuadricPrime` is a right circular cone,
`gpsSqSolSet` has `1` solution, and `gpsSolSet` has `1` solution. -/
theorem table2_row6 :
    satQuadricPrime exQuadricsS exQuadricsT6 = rightCircularCone
      (gpsCenter exQuadricsS exQuadricsT6) (gpsUnitAxis exQuadricsS exQuadricsT6)
      (satTransSubspace exQuadricsS exQuadricsT6) 1
      (Real.sqrt (gpsEcc exQuadricsS exQuadricsT6 ^ 2 - 1)) ∧
    0 < Real.sqrt (gpsEcc exQuadricsS exQuadricsT6 ^ 2 - 1) ∧
    (gpsSqSolSet exQuadricsS exQuadricsT6).ncard = 1 ∧
    (gpsSolSet exQuadricsS exQuadricsT6).ncard = 1 := by
  have ht : ∃ i j : Fin 4, exQuadricsT6 i ≠ exQuadricsT6 j :=
    ⟨0, 3, fun h ↦ by simp [exQuadricsT6] at h⟩
  have he : 1 < gpsEcc exQuadricsS exQuadricsT6 := by
    rw [exQuadricsT6_def, gpsEcc_exQuadrics_param,
      abs_of_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)),
      one_lt_div (by norm_num : (0 : ℝ) < 4), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4),
      show (2 * Real.sqrt 5 : ℝ) = Real.sqrt 20 by
        rw [show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq5 : (2 * Real.sqrt 5) ^ 2 = 20 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hρ : gpsRho exQuadricsS exQuadricsT6 = 0 := by
    rw [exQuadricsT6_def, gpsRho_exQuadrics_param, hsq5]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  obtain ⟨hsat, hb_pos⟩ :=
    (satQuadricPrime_classification (by decide : 0 < 4) affineIndependent_exQuadricsS ht).2.2.1
      he hρ
  have h5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  obtain ⟨h1, h2⟩ := exQuadrics_param_singleton (τ := 2 * Real.sqrt 5) (b₀ := -Real.sqrt 5)
    (fun b ↦ by
      rw [gpsG0_exQuadrics_param]
      have hfact : ((2 * Real.sqrt 5) ^ 2 / 16 - 1) * b ^ 2 +
          (2 * Real.sqrt 5 * (24 - (2 * Real.sqrt 5) ^ 2) / 16) * b +
          (3 - (2 * Real.sqrt 5) ^ 2 / 8) ^ 2 + 1 = (1 / 4) * (b + Real.sqrt 5) ^ 2 := by
        rw [hsq5]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
      rw [hfact, mul_eq_zero, or_iff_right (by norm_num), sq_eq_zero_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩) ⟨by linarith, by linarith⟩
  exact ⟨hsat, hb_pos, by rw [exQuadricsT6_def]; exact h1, by rw [exQuadricsT6_def]; exact h2⟩

/-- For `t = (0, 0, 0, 5)` on `exQuadricsS`, `satQuadricPrime` is a one-sheeted hyperboloid of
revolution with positive semiaxes, and both `gpsSqSolSet` and `gpsSolSet` are empty. -/
theorem table2_row7 :
    satQuadricPrime exQuadricsS exQuadricsT7 = oneSheetHyperboloid
      (gpsCenter exQuadricsS exQuadricsT7) (gpsUnitAxis exQuadricsS exQuadricsT7)
      (satTransSubspace exQuadricsS exQuadricsT7)
      (Real.sqrt (-gpsRho exQuadricsS exQuadricsT7 / (gpsEcc exQuadricsS exQuadricsT7 ^ 2 - 1)))
      (Real.sqrt (-gpsRho exQuadricsS exQuadricsT7)) ∧
    0 < Real.sqrt (-gpsRho exQuadricsS exQuadricsT7 / (gpsEcc exQuadricsS exQuadricsT7 ^ 2 - 1)) ∧
    0 < Real.sqrt (-gpsRho exQuadricsS exQuadricsT7) ∧
    gpsSqSolSet exQuadricsS exQuadricsT7 = ∅ ∧ (gpsSqSolSet exQuadricsS exQuadricsT7).ncard = 0 ∧
    gpsSolSet exQuadricsS exQuadricsT7 = ∅ ∧ (gpsSolSet exQuadricsS exQuadricsT7).ncard = 0 := by
  have ht : ∃ i j : Fin 4, exQuadricsT7 i ≠ exQuadricsT7 j := ⟨0, 3, by norm_num [exQuadricsT7]⟩
  have he : 1 < gpsEcc exQuadricsS exQuadricsT7 := by
    rw [exQuadricsT7_def, gpsEcc_exQuadrics_param]; norm_num
  have hρ : gpsRho exQuadricsS exQuadricsT7 < 0 := by
    rw [exQuadricsT7_def, gpsRho_exQuadrics_param]; norm_num
  obtain ⟨hsat, ha_pos, hb_pos⟩ :=
    (satQuadricPrime_classification (by decide : 0 < 4) affineIndependent_exQuadricsS ht).2.1
      he hρ
  have hsq : gpsSqSolSet exQuadricsS exQuadricsT7 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; rintro ⟨b, x⟩ hp
    rw [exQuadricsT7_def, mem_gpsSqSolSet_exQuadrics_param_iff, gpsG0_exQuadrics_param] at hp
    have hid : (5 ^ 2 / 16 - 1 : ℝ) * b ^ 2 + (5 * (24 - 5 ^ 2) / 16) * b +
        (3 - 5 ^ 2 / 8) ^ 2 + 1 = (9 / 16) * (b - 5 / 18) ^ 2 + 35 / 36 := by ring
    linarith [hp.2, hid, sq_nonneg (b - 5 / 18)]
  have hsol : gpsSolSet exQuadricsS exQuadricsT7 = ∅ := by
    rw [gpsSolSet_eq_gpsSqSolSet_inter, hsq, Set.empty_inter]
  exact ⟨hsat, ha_pos, hb_pos, hsq, by simp [hsq], hsol, by simp [hsol]⟩

/-- For `t = (0, 0, 0, 6)` on `exQuadricsS`, `satQuadricPrime` is a two-sheeted hyperboloid of
revolution with positive semiaxes, `gpsSqSolSet` has `2` solutions, and `gpsSolSet` is empty. -/
theorem table2_row8 :
    satQuadricPrime exQuadricsS exQuadricsT8 = twoSheetHyperboloid
      (gpsCenter exQuadricsS exQuadricsT8) (gpsUnitAxis exQuadricsS exQuadricsT8)
      (satTransSubspace exQuadricsS exQuadricsT8)
      (satMajorSemiaxis exQuadricsS exQuadricsT8) (quadMinorSemiaxis exQuadricsS exQuadricsT8) ∧
    0 < satMajorSemiaxis exQuadricsS exQuadricsT8 ∧ 0 < quadMinorSemiaxis exQuadricsS exQuadricsT8 ∧
    (gpsSqSolSet exQuadricsS exQuadricsT8).ncard = 2 ∧
    gpsSolSet exQuadricsS exQuadricsT8 = ∅ ∧ (gpsSolSet exQuadricsS exQuadricsT8).ncard = 0 := by
  have ht : ∃ i j : Fin 4, exQuadricsT8 i ≠ exQuadricsT8 j := ⟨0, 3, by norm_num [exQuadricsT8]⟩
  have he : 1 < gpsEcc exQuadricsS exQuadricsT8 := by
    rw [exQuadricsT8_def, gpsEcc_exQuadrics_param]; norm_num
  have hρ : 0 < gpsRho exQuadricsS exQuadricsT8 := by
    rw [exQuadricsT8_def, gpsRho_exQuadrics_param]; norm_num
  obtain ⟨hsat, ha_pos, hb_pos⟩ :=
    (satQuadricPrime_classification (by decide : 0 < 4) affineIndependent_exQuadricsS ht).1 he hρ
  obtain ⟨hsq, hncard⟩ := exQuadrics_param_quad_pair (τ := 6) (a := 5 / 4) (r₀ := 9 / 5)
    (d := 16 / 25) (by norm_num) (by norm_num) fun b ↦ by rw [gpsG0_exQuadrics_param]; ring
  have hr16 : Real.sqrt (16 / 25) = 4 / 5 := by
    rw [show (16 / 25 : ℝ) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsol : gpsSolSet exQuadricsS exQuadricsT8 = ∅ := by
    rw [exQuadricsT8_def, gpsSolSet_exQuadrics_param_eq, hsq, hr16,
      Set.eq_empty_iff_forall_notMem]
    rintro ⟨b, x⟩ ⟨⟨rfl, _⟩ | ⟨rfl, _⟩, hb, _⟩ <;> norm_num at hb
  exact ⟨hsat, ha_pos, hb_pos, by rw [exQuadricsT8_def]; exact hncard, hsol, by simp [hsol]⟩

end ExampleQuadrics

end

end Papers.arxiv_2605_28436

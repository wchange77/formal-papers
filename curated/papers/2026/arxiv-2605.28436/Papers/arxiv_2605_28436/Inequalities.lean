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

public import Papers.arxiv_2605_28436.SatelliteQuadricShapes

/-!
# The Global Positioning Inequalities

This module formalizes Section 5 (the global positioning inequalities, half-space sheets, and
extreme-satellite examples `m = 2` and `m = n + 1`) of Mireille Boutin and Gregor Kemper,
"Localization from Pseudoranges: Quadrics and Duality" (`arXiv:2605.28436`), under standard Lean
axioms.

## Main declarations

* `satSheetPos`, `satSheetNeg`, `solSheetPos`, `solSheetNeg`: half-space sheets of `satQuadric`
  and `solQuadric`, together with bridges to `twoSheetHyperboloidPos` and `twoSheetHyperboloidNeg`.
* `gpsIneq_partA`, `gpsIneq_partB`, `gpsIneq_partC`, `gpsIneq_theorem`: the global positioning
  inequalities relating `‖s' - x‖ = t' - b`, `b ≤ t'`, sheets, and paraboloid opening direction.
* `exM2_of_one_lt_gpsEcc`, `exM2_of_gpsEcc_lt_one`, `exMn1_of_one_lt_gpsEcc`,
  `exMn1_of_gpsEcc_lt_one`, `nonvacuity_3D_threeSatellites`: extreme cases `m = 2`, `m = n + 1`,
  and joint 3D intended-domain non-vacuity witnesses for `e < 1`, `e = 1`, and `e > 1`.

## Source correspondence

* `\label{sIneq}`, `\label{tIneqC}`:
  `satSheetPos`, `satSheetNeg`, `solSheetPos`, `solSheetNeg`, `gpsIneq_partA`, `gpsIneq_partB`,
  `gpsIneq_partC`, `gpsIneq_theorem`.
* `\label{exM2}`, `\label{exMn1}`: `exM2_satQuadric_and_solAffSubspace`,
  `exM2_of_one_lt_gpsEcc`, `exM2_of_gpsEcc_lt_one`, `exMn1_gpsEcc_ne_one`,
  `exMn1_of_one_lt_gpsEcc`, `exMn1_of_gpsEcc_lt_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_28436

noncomputable section

open Matrix Submodule

/-! ## Half-space sheets of `satQuadric` and `solQuadric` -/

section Sheets

variable {n m : ℕ}

/-- The positive half-space sheet of `satQuadric s t`. -/
@[expose] def satSheetPos (s : Fin m → Eucl n) (t : Fin m → ℝ) : Set (Eucl n) :=
  {p ∈ satQuadric s t | 0 ≤ inner ℝ (gpsU s t) (p - gpsCenter s t)}
/-- The negative half-space sheet of `satQuadric s t`. -/
@[expose] def satSheetNeg (s : Fin m → Eucl n) (t : Fin m → ℝ) : Set (Eucl n) :=
  {p ∈ satQuadric s t | inner ℝ (gpsU s t) (p - gpsCenter s t) ≤ 0}
/-- The positive half-space sheet of `solQuadric s t`. -/
@[expose] def solSheetPos (s : Fin m → Eucl n) (t : Fin m → ℝ) : Set (Eucl n) :=
  {p ∈ solQuadric s t | 0 ≤ inner ℝ (gpsU s t) (p - gpsCenter s t)}
/-- The negative half-space sheet of `solQuadric s t`. -/
@[expose] def solSheetNeg (s : Fin m → Eucl n) (t : Fin m → ℝ) : Set (Eucl n) :=
  {p ∈ solQuadric s t | inner ℝ (gpsU s t) (p - gpsCenter s t) ≤ 0}

theorem satSheetPos_def (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    satSheetPos s t = {p ∈ satQuadric s t | 0 ≤ inner ℝ (gpsU s t) (p - gpsCenter s t)} := rfl
theorem satSheetNeg_def (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    satSheetNeg s t = {p ∈ satQuadric s t | inner ℝ (gpsU s t) (p - gpsCenter s t) ≤ 0} := rfl
theorem solSheetPos_def (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    solSheetPos s t = {p ∈ solQuadric s t | 0 ≤ inner ℝ (gpsU s t) (p - gpsCenter s t)} := rfl
theorem solSheetNeg_def (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    solSheetNeg s t = {p ∈ solQuadric s t | inner ℝ (gpsU s t) (p - gpsCenter s t) ≤ 0} := rfl

@[simp, grind =] theorem mem_satSheetPos_iff {s : Fin m → Eucl n} {t : Fin m → ℝ} {p : Eucl n} :
    p ∈ satSheetPos s t ↔ p ∈ satQuadric s t ∧ 0 ≤ inner ℝ (gpsU s t) (p - gpsCenter s t) :=
  Iff.rfl
@[simp, grind =] theorem mem_satSheetNeg_iff {s : Fin m → Eucl n} {t : Fin m → ℝ} {p : Eucl n} :
    p ∈ satSheetNeg s t ↔ p ∈ satQuadric s t ∧ inner ℝ (gpsU s t) (p - gpsCenter s t) ≤ 0 :=
  Iff.rfl
@[simp, grind =] theorem mem_solSheetPos_iff {s : Fin m → Eucl n} {t : Fin m → ℝ} {p : Eucl n} :
    p ∈ solSheetPos s t ↔ p ∈ solQuadric s t ∧ 0 ≤ inner ℝ (gpsU s t) (p - gpsCenter s t) :=
  Iff.rfl
@[simp, grind =] theorem mem_solSheetNeg_iff {s : Fin m → Eucl n} {t : Fin m → ℝ} {p : Eucl n} :
    p ∈ solSheetNeg s t ↔ p ∈ solQuadric s t ∧ inner ℝ (gpsU s t) (p - gpsCenter s t) ≤ 0 :=
  Iff.rfl

private theorem nonneg_inner_gpsU_iff_gpsUnitAxis {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hu : gpsU s t ≠ 0) (v : Eucl n) :
    0 ≤ inner ℝ (gpsU s t) v ↔ 0 ≤ inner ℝ (gpsUnitAxis s t) v := by
  have he_pos : 0 < gpsEcc s t := by rw [gpsEcc_def]; exact norm_pos_iff.mpr hu
  rw [← gpsEcc_smul_gpsUnitAxis hu, real_inner_smul_left]; exact mul_nonneg_iff_of_pos_left he_pos

private theorem inner_gpsU_le_zero_iff_gpsUnitAxis {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hu : gpsU s t ≠ 0) (v : Eucl n) :
    inner ℝ (gpsU s t) v ≤ 0 ↔ inner ℝ (gpsUnitAxis s t) v ≤ 0 := by
  have he_pos : 0 < gpsEcc s t := by rw [gpsEcc_def]; exact norm_pos_iff.mpr hu
  rw [← gpsEcc_smul_gpsUnitAxis hu, real_inner_smul_left]
  exact ⟨fun h ↦ by by_contra hlt; push Not at hlt; linarith [mul_pos he_pos hlt],
    fun h ↦ mul_nonpos_of_nonneg_of_nonpos he_pos.le h⟩

private theorem inner_gpsU_smul_gpsUnitAxis {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hu : gpsU s t ≠ 0) (c : ℝ) : inner ℝ (gpsU s t) (c • gpsUnitAxis s t) = gpsEcc s t * c := by
  rw [← gpsEcc_smul_gpsUnitAxis hu, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_gpsUnitAxis hu]; ring

/-- When `1 < gpsEcc s t`, `satSheetPos s t` coincides with `twoSheetHyperboloidPos`. -/
theorem satSheetPos_eq_twoSheetHyperboloidPos {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hX : (gpsSqSolSet s t).Nontrivial)
    (he : 1 < gpsEcc s t) :
    satSheetPos s t = twoSheetHyperboloidPos (gpsCenter s t) (gpsUnitAxis s t)
      (satTransSubspace s t) (satMajorSemiaxis s t) (quadMinorSemiaxis s t) := by
  have hu : gpsU s t ≠ 0 := norm_pos_iff.mp (by rw [← gpsEcc_def]; exact lt_trans zero_lt_one he)
  ext p; rw [mem_satSheetPos_iff, mem_twoSheetHyperboloidPos_iff,
    satQuadric_eq_twoSheetHyperboloid hm hs hX he, nonneg_inner_gpsU_iff_gpsUnitAxis hu]

/-- When `1 < gpsEcc s t`, `satSheetNeg s t` coincides with `twoSheetHyperboloidNeg`. -/
theorem satSheetNeg_eq_twoSheetHyperboloidNeg {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hX : (gpsSqSolSet s t).Nontrivial)
    (he : 1 < gpsEcc s t) :
    satSheetNeg s t = twoSheetHyperboloidNeg (gpsCenter s t) (gpsUnitAxis s t)
      (satTransSubspace s t) (satMajorSemiaxis s t) (quadMinorSemiaxis s t) := by
  have hu : gpsU s t ≠ 0 := norm_pos_iff.mp (by rw [← gpsEcc_def]; exact lt_trans zero_lt_one he)
  ext p; rw [mem_satSheetNeg_iff, mem_twoSheetHyperboloidNeg_iff,
    satQuadric_eq_twoSheetHyperboloid hm hs hX he, inner_gpsU_le_zero_iff_gpsUnitAxis hu]

/-- When `gpsEcc s t < 1`, `solSheetNeg s t` coincides with `twoSheetHyperboloidNeg`. -/
theorem solSheetNeg_eq_twoSheetHyperboloidNeg {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (ht : ∃ i j : Fin m, t i ≠ t j)
    (he : gpsEcc s t < 1) :
    solSheetNeg s t = twoSheetHyperboloidNeg (gpsCenter s t) (gpsUnitAxis s t)
      (satDirSubspace s)ᗮ (solMajorSemiaxis s t) (quadMinorSemiaxis s t) := by
  have hu := gpsU_ne_zero_of_exists_ne hm hs ht
  ext p; rw [mem_solSheetNeg_iff, mem_twoSheetHyperboloidNeg_iff,
    solQuadric_eq_twoSheetHyperboloid hm hs ht he, inner_gpsU_le_zero_iff_gpsUnitAxis hu]

/-- When `gpsEcc s t < 1`, `solSheetPos s t` coincides with `twoSheetHyperboloidPos`. -/
theorem solSheetPos_eq_twoSheetHyperboloidPos {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (ht : ∃ i j : Fin m, t i ≠ t j)
    (he : gpsEcc s t < 1) :
    solSheetPos s t = twoSheetHyperboloidPos (gpsCenter s t) (gpsUnitAxis s t)
      (satDirSubspace s)ᗮ (solMajorSemiaxis s t) (quadMinorSemiaxis s t) := by
  have hu := gpsU_ne_zero_of_exists_ne hm hs ht
  ext p; rw [mem_solSheetPos_iff, mem_twoSheetHyperboloidPos_iff,
    solQuadric_eq_twoSheetHyperboloid hm hs ht he, nonneg_inner_gpsU_iff_gpsUnitAxis hu]

theorem satSheetPos_union_neg (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    satSheetPos s t ∪ satSheetNeg s t = satQuadric s t := by
  ext p; simp only [Set.mem_union, mem_satSheetPos_iff, mem_satSheetNeg_iff]
  exact ⟨fun h ↦ h.elim And.left And.left,
    fun hp ↦ (le_total 0 (inner ℝ (gpsU s t) (p - gpsCenter s t))).imp (⟨hp, ·⟩) (⟨hp, ·⟩)⟩

theorem solSheetPos_union_neg (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    solSheetPos s t ∪ solSheetNeg s t = solQuadric s t := by
  ext p; simp only [Set.mem_union, mem_solSheetPos_iff, mem_solSheetNeg_iff]
  exact ⟨fun h ↦ h.elim And.left And.left,
    fun hp ↦ (le_total 0 (inner ℝ (gpsU s t) (p - gpsCenter s t))).imp (⟨hp, ·⟩) (⟨hp, ·⟩)⟩

theorem disjoint_satSheetPos_neg {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (ht : ∃ i j : Fin m, t i ≠ t j)
    (hX : (gpsSqSolSet s t).Nontrivial) (he : 1 < gpsEcc s t) :
    Disjoint (satSheetPos s t) (satSheetNeg s t) := by
  rw [satSheetPos_eq_twoSheetHyperboloidPos hm hs hX he,
    satSheetNeg_eq_twoSheetHyperboloidNeg hm hs hX he]
  exact disjoint_twoSheetHyperboloidPos_neg (norm_gpsUnitAxis (gpsU_ne_zero_of_exists_ne hm hs ht))
    (gpsUnitAxis_mem_satTransSubspace_orthogonal s t)
    (satMajorSemiaxis_pos hm hs ht hX (ne_of_gt he))

theorem disjoint_solSheetPos_neg {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (ht : ∃ i j : Fin m, t i ≠ t j)
    (hX : (gpsSqSolSet s t).Nontrivial) (he : gpsEcc s t < 1) :
    Disjoint (solSheetPos s t) (solSheetNeg s t) := by
  rw [solSheetPos_eq_twoSheetHyperboloidPos hm hs ht he,
    solSheetNeg_eq_twoSheetHyperboloidNeg hm hs ht he]
  exact disjoint_twoSheetHyperboloidPos_neg (norm_gpsUnitAxis (gpsU_ne_zero_of_exists_ne hm hs ht))
    (by rw [Submodule.orthogonal_orthogonal]; exact gpsUnitAxis_mem_satDirSubspace hm hs)
    (solMajorSemiaxis_pos hm hs ht hX (ne_of_lt he))

end Sheets

/-! ## The global positioning inequalities -/

section GlobalPositioningInequalities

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

private theorem norm_sub_eq_sub_iff_le_of_mem_satLocus {p q : ℝ × Eucl n}
    (hp : p ∈ gpsSqSolSet s t) (hq : q ∈ satLocus s t) : ‖q.2 - p.2‖ = q.1 - p.1 ↔ p.1 ≤ q.1 :=
  ⟨fun h ↦ by linarith [norm_nonneg (q.2 - p.2)], fun hle ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), mem_satLocus_iff.mp hq p hp,
      Real.sqrt_sq (sub_nonneg.mpr hle)]⟩

private theorem gpsSqSolSet_coords (hm : 0 < m) (hs : AffineIndependent ℝ s)
    {p : ℝ × Eucl n} (hp : p ∈ gpsSqSolSet s t) :
    ∃ y ∈ (satDirSubspace s)ᗮ, ‖y‖ ^ 2 + gpsG0 s t p.1 = 0 ∧
      inner ℝ (gpsU s t) (p.2 - gpsCenter s t) = gpsEcc s t ^ 2 * (p.1 + gpsMu s t) := by
  obtain ⟨y, hy_mem, hx_eq, hg_eq⟩ := (mem_gpsSqSolSet_iff_orth hm hs).mp hp
  refine ⟨y, hy_mem, by rw [gpsG0_def]; linarith [hg_eq], ?_⟩
  rw [show p.2 - gpsCenter s t = (p.1 + gpsMu s t) • gpsU s t + y by
    rw [hx_eq, gpsCenter_def]; module, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, inner_gpsU_eq_zero_of_mem_orthogonal hm hs hy_mem, gpsEcc_def]
  ring

private theorem satLocus_coords_ne_one (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (hX : (gpsSqSolSet s t).Nontrivial) (he : gpsEcc s t ≠ 1) {q : ℝ × Eucl n}
    (hq : q ∈ satLocus s t) :
    ∃ z₀ : ℝ, ∃ w' ∈ satTransSubspace s t,
      ‖w'‖ ^ 2 - gpsEcc s t ^ 2 * (gpsEcc s t ^ 2 - 1) * (z₀ + gpsMu s t) ^ 2 +
        gpsRho s t = 0 ∧
      q.1 = -gpsMu s t + gpsEcc s t ^ 2 * (z₀ + gpsMu s t) ∧
      inner ℝ (gpsU s t) (q.2 - gpsCenter s t) = gpsEcc s t ^ 2 * (z₀ + gpsMu s t) := by
  have hq' := (satLocus_eq_satLocusQuad_of_nontrivial hm hs hX) ▸ hq
  rw [mem_satLocusQuad_iff] at hq'; obtain ⟨hs', hq1_eq, hh⟩ := hq'
  obtain ⟨z₀, w', hw', hq2_eq⟩ := (mem_satAffSubspace_iff_exists_satTrans (t := t) hm hs).mp hs'
  refine ⟨z₀, w', hw', by rwa [hq2_eq, tildeH_eq_alg_normalForm_of_mem' he z₀ hw'] at hh, ?_, ?_⟩
  · have hv : inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t =
        (gpsEcc s t ^ 2 - 1) * gpsMu s t := by
      rw [gpsMu_def]; field_simp [gpsEcc_sq_sub_one_ne_zero' he]
    have hq2 : inner ℝ (gpsU s t) q.2 = inner ℝ (gpsU s t) (gpsV s t) + gpsEcc s t ^ 2 * z₀ := by
      rw [hq2_eq, inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, inner_gpsU_eq_zero_of_mem_satTrans hw', gpsEcc_def]; ring
    linarith [hq1_eq, hq2, hv]
  · rw [show q.2 - gpsCenter s t = (z₀ + gpsMu s t) • gpsU s t + w' by
      rw [hq2_eq, gpsCenter_def]; module, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, inner_gpsU_eq_zero_of_mem_satTrans hw', gpsEcc_def]; ring

private theorem gpsIneq_partA_coords (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (hX : (gpsSqSolSet s t).Nontrivial) (he : 1 < gpsEcc s t)
    {p q : ℝ × Eucl n} (hp : p ∈ gpsSqSolSet s t) (hq : q ∈ satLocus s t) :
    (‖q.2 - p.2‖ = q.1 - p.1 ↔ p.1 ≤ q.1) ∧ (p.1 ≤ q.1 ↔ q.2 ∈ satSheetPos s t) := by
  refine ⟨norm_sub_eq_sub_iff_le_of_mem_satLocus hp hq, ?_⟩
  have hne1 := ne_of_gt he; have he_pos : 0 < gpsEcc s t := lt_trans zero_lt_one he
  have he2 := gpsEcc_sq_sub_one_pos' he; have hρ := gpsRho_pos_of_one_lt_gpsEcc hm hs hX he
  set a_sat : ℝ := satMajorSemiaxis s t
  have ha_pos : 0 < a_sat := Real.sqrt_pos.mpr (div_pos hρ he2)
  have ha_sq : a_sat ^ 2 = gpsRho s t / (gpsEcc s t ^ 2 - 1) := by
    dsimp [a_sat]; rw [satMajorSemiaxis_def, Real.sq_sqrt (div_pos hρ he2).le]
  obtain ⟨y, _, hg0, _⟩ := gpsSqSolSet_coords hm hs hp; rw [gpsG0_eq_alg_normalForm hne1] at hg0
  have hb_abs : |p.1 + gpsMu s t| ≤ a_sat := by
    rw [← Real.sqrt_sq ha_pos.le, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by rw [ha_sq, le_div_iff₀ he2]; nlinarith [sq_nonneg ‖y‖])
  have ⟨hb_lo, hb_hi⟩ := abs_le.mp hb_abs
  obtain ⟨z₀, w', _, hh_norm, ht'_eq, hinner_diff⟩ := satLocus_coords_ne_one hm hs hX hne1 hq
  have hz_abs : a_sat ≤ gpsEcc s t * |z₀ + gpsMu s t| := by
    have h := Real.sqrt_le_sqrt (show a_sat ^ 2 ≤ (gpsEcc s t * (z₀ + gpsMu s t)) ^ 2 by
      rw [ha_sq, div_le_iff₀ he2]; nlinarith [sq_nonneg ‖w'‖])
    rwa [Real.sqrt_sq ha_pos.le, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos he_pos] at h
  have h_a_lt_ea : a_sat < gpsEcc s t * a_sat := by nlinarith
  rw [mem_satSheetPos_iff, hinner_diff]
  refine ⟨fun hle ↦ ⟨⟨q.1, hq⟩, by
    by_contra hneg; push Not at hneg
    have hz_neg : z₀ + gpsMu s t < 0 := by nlinarith [sq_pos_of_pos he_pos]
    rw [abs_of_neg hz_neg] at hz_abs; rw [ht'_eq] at hle; nlinarith⟩, fun ⟨_, hpos⟩ ↦ by
    have hz_nonneg : 0 ≤ z₀ + gpsMu s t :=
      (mul_nonneg_iff_of_pos_left (sq_pos_of_pos he_pos)).mp hpos
    rw [abs_of_nonneg hz_nonneg] at hz_abs; rw [ht'_eq]; nlinarith⟩

private theorem gpsIneq_partB_coords (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial) (he : gpsEcc s t < 1)
    {p q : ℝ × Eucl n} (hp : p ∈ gpsSqSolSet s t) (hq : q ∈ satLocus s t) :
    (‖q.2 - p.2‖ = q.1 - p.1 ↔ p.1 ≤ q.1) ∧ (p.1 ≤ q.1 ↔ p.2 ∈ solSheetNeg s t) := by
  refine ⟨norm_sub_eq_sub_iff_le_of_mem_satLocus hp hq, ?_⟩
  have hne1 := ne_of_lt he; have he_pos := gpsEcc_pos_of_exists_ne hm hs ht
  have h1e2 := one_sub_gpsEcc_sq_pos' he; have hρ := gpsRho_neg_of_gpsEcc_lt_one hm hs ht he
  set a_sat : ℝ := satMajorSemiaxis s t
  have ha_pos : 0 < a_sat := Real.sqrt_pos.mpr (div_pos_of_neg_of_neg hρ (by linarith))
  have ha_sq : a_sat ^ 2 = (-gpsRho s t) / (1 - gpsEcc s t ^ 2) := by
    dsimp [a_sat]
    rw [satMajorSemiaxis_def, Real.sq_sqrt (div_pos_of_neg_of_neg hρ (by linarith)).le]
    field_simp [gpsEcc_sq_sub_one_ne_zero' hne1, h1e2.ne']; ring
  obtain ⟨y, _, hg0, hinner_diff⟩ := gpsSqSolSet_coords hm hs hp
  rw [gpsG0_eq_alg_normalForm hne1] at hg0
  have hb_abs : a_sat ≤ |p.1 + gpsMu s t| := by
    rw [← Real.sqrt_sq ha_pos.le, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by rw [ha_sq, div_le_iff₀ h1e2]; nlinarith [sq_nonneg ‖y‖])
  obtain ⟨z₀, w', _, hh_norm, ht'_eq, _⟩ := satLocus_coords_ne_one hm hs hX hne1 hq
  have hz_abs : |gpsEcc s t * (z₀ + gpsMu s t)| ≤ a_sat := by
    have h := Real.sqrt_le_sqrt (show (gpsEcc s t * (z₀ + gpsMu s t)) ^ 2 ≤ a_sat ^ 2 by
      rw [ha_sq, le_div_iff₀ h1e2]; nlinarith [sq_nonneg ‖w'‖])
    rwa [Real.sqrt_sq ha_pos.le, Real.sqrt_sq_eq_abs] at h
  have ht'_lo : -gpsMu s t - gpsEcc s t * a_sat ≤ q.1 := by
    rw [ht'_eq]; nlinarith [(abs_le.mp hz_abs).1]
  have ht'_hi : q.1 ≤ -gpsMu s t + gpsEcc s t * a_sat := by
    rw [ht'_eq]; nlinarith [(abs_le.mp hz_abs).2]
  have h_ea_lt_a : gpsEcc s t * a_sat < a_sat := by nlinarith
  rw [mem_solSheetNeg_iff, hinner_diff]
  refine ⟨fun hle ↦ ⟨⟨p.1, hp⟩, by
    by_contra hpos; push Not at hpos
    have hb_pos : 0 < p.1 + gpsMu s t := (mul_pos_iff_of_pos_left (sq_pos_of_pos he_pos)).mp hpos
    rw [abs_of_pos hb_pos] at hb_abs; linarith⟩, fun ⟨_, hnonpos⟩ ↦ by
    have hb_nonpos : p.1 + gpsMu s t ≤ 0 := by
      by_contra hlt; push Not at hlt; linarith [mul_pos (sq_pos_of_pos he_pos) hlt]
    rw [abs_of_nonpos hb_nonpos] at hb_abs; linarith⟩

private theorem gpsIneq_partC_coords (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (hX : (gpsSqSolSet s t).Nontrivial) (he : gpsEcc s t = 1)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖)
    {p q : ℝ × Eucl n} (hp : p ∈ gpsSqSolSet s t) (hq : q ∈ satLocus s t) :
    (‖q.2 - p.2‖ = q.1 - p.1 ↔ p.1 ≤ q.1) ∧
      (p.1 ≤ q.1 ↔ gpsAlpha s t < inner ℝ (gpsU s t) (gpsV s t)) := by
  refine ⟨norm_sub_eq_sub_iff_le_of_mem_satLocus hp hq, ?_⟩
  set δ : ℝ := inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t
  have hδ : δ ≠ 0 := inner_gpsU_gpsV_sub_gpsAlpha_ne_zero_of_gpsEcc_eq_one hm hs hX he hnc
  obtain ⟨y, _, hg0, _⟩ := gpsSqSolSet_coords hm hs hp
  rw [← gpsG_zero (k := 0), gpsG_eq_paraboloidForm he hδ] at hg0
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at hg0
  have hq' := (satLocus_eq_satLocusQuad_of_nontrivial hm hs hX) ▸ hq
  rw [mem_satLocusQuad_iff] at hq'; obtain ⟨hs', hq1_eq, hh⟩ := hq'
  obtain ⟨z₀, w', hw', hq2_eq⟩ := (mem_satAffSubspace_iff_exists_satTrans (t := t) hm hs).mp hs'
  have hh_par : ‖w'‖ ^ 2 - 2 * δ * (z₀ - gpsLambda2 s t) = 0 := by
    rwa [hq2_eq, tildeH_eq_paraboloidForm_of_mem' he hδ z₀ hw'] at hh
  have ht'_eq : q.1 = δ + z₀ := by
    have h_inner_q : inner ℝ (gpsU s t) q.2 = inner ℝ (gpsU s t) (gpsV s t) + z₀ := by
      rw [hq2_eq, inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, inner_gpsU_eq_zero_of_mem_satTrans hw', ← gpsEcc_def, he]; ring
    linarith [hq1_eq, h_inner_q]
  have hkey : 2 * δ * (q.1 - p.1) = δ ^ 2 + ‖w'‖ ^ 2 + ‖y‖ ^ 2 := by
    calc 2 * δ * (q.1 - p.1)
        = 2 * δ * (δ / 2 + (z₀ - gpsLambda2 s t) - (p.1 - gpsLambda1 s t)) := by
            rw [ht'_eq, gpsLambda2_def]; ring
      _ = δ ^ 2 + 2 * δ * (z₀ - gpsLambda2 s t) - 2 * δ * (p.1 - gpsLambda1 s t) := by ring
      _ = δ ^ 2 + ‖w'‖ ^ 2 + ‖y‖ ^ 2 := by linarith [hh_par, hg0]
  have hpos_rhs : 0 < δ ^ 2 + ‖w'‖ ^ 2 + ‖y‖ ^ 2 := by
    linarith [sq_pos_of_ne_zero hδ, sq_nonneg ‖w'‖, sq_nonneg ‖y‖]
  refine ⟨fun hle ↦ by
    rw [← sub_pos]; change 0 < δ; by_contra hneg
    have hδ_neg : δ < 0 := lt_of_le_of_ne (not_lt.mp hneg) hδ
    linarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : 2 * δ ≤ 0) (sub_nonneg.mpr hle)],
    fun hα ↦ by
      have hδ_pos : 0 < δ := sub_pos.mpr hα
      linarith [pos_of_mul_pos_right (by linarith : 0 < 2 * δ * (q.1 - p.1)) (by linarith)]⟩

/-- Global positioning inequalities for `1 < gpsEcc s t`: for `(b, x) ∈ gpsSqSolSet s t` and
`(t', s') ∈ satLocus s t`, `‖s' - x‖ = t' - b ↔ b ≤ t' ↔ s' ∈ satSheetPos s t`. -/
theorem gpsIneq_partA (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (hX : (gpsSqSolSet s t).Nontrivial) (he : 1 < gpsEcc s t) :
    (∀ p ∈ gpsSqSolSet s t, ∀ q ∈ satLocus s t,
      (‖q.2 - p.2‖ = q.1 - p.1 ↔ p.1 ≤ q.1) ∧ (p.1 ≤ q.1 ↔ q.2 ∈ satSheetPos s t)) ∧
    ((gpsSolSet s t).Nonempty ↔ ∀ i : Fin m, s i ∈ satSheetPos s t) ∧
    ((∀ i : Fin m, s i ∈ satSheetPos s t) → gpsSolSet s t = gpsSqSolSet s t) ∧
    (¬ (∀ i : Fin m, s i ∈ satSheetPos s t) → gpsSolSet s t = ∅) := by
  have hmain : ∀ p ∈ gpsSqSolSet s t, ∀ q ∈ satLocus s t,
      (‖q.2 - p.2‖ = q.1 - p.1 ↔ p.1 ≤ q.1) ∧ (p.1 ≤ q.1 ↔ q.2 ∈ satSheetPos s t) :=
    fun p hp q hq ↦ gpsIneq_partA_coords hm hs hX he hp hq
  have hsol_eq : (∀ i : Fin m, s i ∈ satSheetPos s t) → gpsSolSet s t = gpsSqSolSet s t := by
    intro hall; ext p; rw [mem_gpsSolSet_iff]
    exact ⟨And.left, fun hp ↦ ⟨hp, fun i ↦ ((hmain p hp (t i, s i) (sat_mem_satLocus i)).2).mpr
      (hall i)⟩⟩
  have hnonempty : (gpsSolSet s t).Nonempty ↔ ∀ i : Fin m, s i ∈ satSheetPos s t :=
    ⟨fun ⟨p, hp⟩ i ↦ ((hmain p (mem_gpsSolSet_iff.mp hp).1 (t i, s i)
        (sat_mem_satLocus i)).2).mp ((mem_gpsSolSet_iff.mp hp).2 i),
      fun hall ↦ by rw [hsol_eq hall]; exact hX.nonempty⟩
  exact ⟨hmain, hnonempty, hsol_eq, fun hnot ↦ Set.eq_empty_iff_forall_notMem.mpr
    fun p hp ↦ hnot (hnonempty.mp ⟨p, hp⟩)⟩

/-- Global positioning inequalities for `gpsEcc s t < 1`: for `(b, x) ∈ gpsSqSolSet s t` and
`(t', s') ∈ satLocus s t`, `‖s' - x‖ = t' - b ↔ b ≤ t' ↔ x ∈ solSheetNeg s t`. -/
theorem gpsIneq_partB (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (he : gpsEcc s t < 1) :
    (∀ p ∈ gpsSqSolSet s t, ∀ q ∈ satLocus s t,
      (‖q.2 - p.2‖ = q.1 - p.1 ↔ p.1 ≤ q.1) ∧ (p.1 ≤ q.1 ↔ p.2 ∈ solSheetNeg s t)) ∧
    gpsSolSet s t = {p ∈ gpsSqSolSet s t | p.2 ∈ solSheetNeg s t} ∧
    Prod.snd '' gpsSolSet s t = solSheetNeg s t ∧ (gpsSolSet s t).Nonempty := by
  have hmain : ∀ p ∈ gpsSqSolSet s t, ∀ q ∈ satLocus s t,
      (‖q.2 - p.2‖ = q.1 - p.1 ↔ p.1 ≤ q.1) ∧ (p.1 ≤ q.1 ↔ p.2 ∈ solSheetNeg s t) :=
    fun p hp q hq ↦ gpsIneq_partB_coords hm hs ht hX he hp hq
  have hsol_eq : gpsSolSet s t = {p ∈ gpsSqSolSet s t | p.2 ∈ solSheetNeg s t} := by
    ext p; rw [mem_gpsSolSet_iff]; simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun hp ↦ ⟨fun hle ↦ ?_, fun hneg i ↦ ?_⟩
    · exact ((hmain p hp (t ⟨0, hm⟩, s ⟨0, hm⟩) (sat_mem_satLocus ⟨0, hm⟩)).2).mp (hle ⟨0, hm⟩)
    · exact ((hmain p hp (t i, s i) (sat_mem_satLocus i)).2).mpr hneg
  have himg : Prod.snd '' gpsSolSet s t = solSheetNeg s t := by
    rw [hsol_eq]; ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, exists_and_right, exists_eq_right,
      mem_solSheetNeg_iff, mem_solQuadric_iff]
    exact ⟨fun ⟨⟨b, hsq⟩, _, hneg⟩ ↦ ⟨⟨b, hsq⟩, hneg⟩,
      fun ⟨⟨b, hsq⟩, hneg⟩ ↦ ⟨⟨b, hsq⟩, ⟨b, hsq⟩, hneg⟩⟩
  have hnonempty : (gpsSolSet s t).Nonempty := by
    have hu := gpsU_ne_zero_of_exists_ne hm hs ht
    have ha := solMajorSemiaxis_pos hm hs ht hX (ne_of_lt he)
    let x₀ : Eucl n := gpsCenter s t - solMajorSemiaxis s t • gpsUnitAxis s t
    have hx₀_neg : x₀ ∈ solSheetNeg s t := by
      refine ⟨solQuadric_eq_twoSheetHyperboloid hm hs ht he ▸
        neg_vertex_mem_twoSheetHyperboloid _ ha.ne', ?_⟩
      rw [show x₀ - gpsCenter s t = (-solMajorSemiaxis s t) • gpsUnitAxis s t by
          dsimp [x₀]; module, inner_gpsU_smul_gpsUnitAxis hu]
      nlinarith [gpsEcc_pos_of_exists_ne hm hs ht]
    rw [← himg] at hx₀_neg; obtain ⟨p, hp, _⟩ := hx₀_neg; exact ⟨p, hp⟩
  exact ⟨hmain, hsol_eq, himg, hnonempty⟩

/-- Global positioning inequalities for `gpsEcc s t = 1`: for `(b, x) ∈ gpsSqSolSet s t` and
`(t', s') ∈ satLocus s t`, `‖s' - x‖ = t' - b ↔ b ≤ t' ↔ gpsAlpha s t < ⟨gpsU s t, gpsV s t⟩`,
and the latter inequality holds iff `satOpeningDir s t = gpsU s t`. -/
theorem gpsIneq_partC (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖)
    (he : gpsEcc s t = 1) :
    (∀ p ∈ gpsSqSolSet s t, ∀ q ∈ satLocus s t,
      (‖q.2 - p.2‖ = q.1 - p.1 ↔ p.1 ≤ q.1) ∧
        (p.1 ≤ q.1 ↔ gpsAlpha s t < inner ℝ (gpsU s t) (gpsV s t))) ∧
    ((gpsSolSet s t).Nonempty ↔ gpsAlpha s t < inner ℝ (gpsU s t) (gpsV s t)) ∧
    (gpsAlpha s t < inner ℝ (gpsU s t) (gpsV s t) → gpsSolSet s t = gpsSqSolSet s t) ∧
    (¬ gpsAlpha s t < inner ℝ (gpsU s t) (gpsV s t) → gpsSolSet s t = ∅) ∧
    (gpsAlpha s t < inner ℝ (gpsU s t) (gpsV s t) ↔ satOpeningDir s t = gpsU s t) := by
  have hu := gpsU_ne_zero_of_exists_ne hm hs ht
  have hmain : ∀ p ∈ gpsSqSolSet s t, ∀ q ∈ satLocus s t,
      (‖q.2 - p.2‖ = q.1 - p.1 ↔ p.1 ≤ q.1) ∧
        (p.1 ≤ q.1 ↔ gpsAlpha s t < inner ℝ (gpsU s t) (gpsV s t)) :=
    fun p hp q hq ↦ gpsIneq_partC_coords hm hs hX he hnc hp hq
  have hsol_eq : gpsAlpha s t < inner ℝ (gpsU s t) (gpsV s t) →
      gpsSolSet s t = gpsSqSolSet s t := by
    intro hα; ext p; rw [mem_gpsSolSet_iff]
    exact ⟨And.left, fun hp ↦ ⟨hp, fun i ↦ ((hmain p hp (t i, s i) (sat_mem_satLocus i)).2).mpr
      hα⟩⟩
  have hnonempty : (gpsSolSet s t).Nonempty ↔ gpsAlpha s t < inner ℝ (gpsU s t) (gpsV s t) :=
    ⟨fun ⟨p, hp⟩ ↦ ((hmain p (mem_gpsSolSet_iff.mp hp).1 (t ⟨0, hm⟩, s ⟨0, hm⟩)
        (sat_mem_satLocus ⟨0, hm⟩)).2).mp ((mem_gpsSolSet_iff.mp hp).2 ⟨0, hm⟩),
      fun hα ↦ by rw [hsol_eq hα]; exact hX.nonempty⟩
  have hopen : gpsAlpha s t < inner ℝ (gpsU s t) (gpsV s t) ↔ satOpeningDir s t = gpsU s t := by
    rw [satOpeningDir_def]; split_ifs with hpos
    · exact ⟨fun _ ↦ rfl, fun _ ↦ sub_pos.mp hpos⟩
    · refine ⟨fun hα ↦ absurd (sub_pos.mpr hα) hpos, fun heq ↦ ?_⟩
      have hu2 : (2 : ℝ) • gpsU s t = 0 := by
        rw [two_smul]; nth_rw 1 [← heq]; exact neg_add_cancel _
      exact absurd ((smul_eq_zero.mp hu2).resolve_left two_ne_zero) hu
  exact ⟨hmain, hnonempty, hsol_eq,
    fun hnot ↦ Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ hnot (hnonempty.mp ⟨p, hp⟩), hopen⟩

/-- Geometric opening-direction characterization: for every `s' ∈ satQuadric s t` when
`gpsEcc s t = 1`, `s'` lies in the nonnegative half-space of `satOpeningDir s t` relative to the
paraboloid vertex `gpsV s t + gpsLambda2 s t • gpsU s t`. -/
theorem inner_satOpeningDir_nonneg_of_mem_satQuadric (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖)
    (he : gpsEcc s t = 1) {s' : Eucl n} (hs' : s' ∈ satQuadric s t) :
    0 ≤ inner ℝ (satOpeningDir s t) (s' - (gpsV s t + gpsLambda2 s t • gpsU s t)) := by
  rw [satQuadric_eq_paraboloidRev hm hs hX he hnc, mem_paraboloidRev_iff] at hs'
  obtain ⟨ξ, w, hw, hs'eq, hpar⟩ := hs'
  have hu_norm : ‖satOpeningDir s t‖ = 1 := by
    rw [satOpeningDir_def]; split_ifs <;> simp [← gpsEcc_def, he]
  have hw_orth : inner ℝ (satOpeningDir s t) w = 0 := by
    rw [satOpeningDir_def]; split_ifs
    · exact inner_gpsU_eq_zero_of_mem_satTrans hw
    · rw [inner_neg_left, inner_gpsU_eq_zero_of_mem_satTrans hw, neg_zero]
  have hinner : inner ℝ (satOpeningDir s t) (s' - (gpsV s t + gpsLambda2 s t • gpsU s t)) = ξ := by
    rw [show s' - (gpsV s t + gpsLambda2 s t • gpsU s t) = ξ • satOpeningDir s t + w by
        rw [hs'eq]; module, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu_norm, hw_orth]; ring
  have hp_pos : 0 < satSemilatusRectum s t := satSemilatusRectum_pos hm hs ht hX hnc
  rw [hinner]; nlinarith [sq_nonneg ‖w‖]

/-- Global positioning inequalities combining the three eccentricity regimes `1 < e`, `e < 1`,
and `e = 1`. -/
theorem gpsIneq_theorem (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) :
    (1 < gpsEcc s t →
      (∀ p ∈ gpsSqSolSet s t, ∀ q ∈ satLocus s t,
        (‖q.2 - p.2‖ = q.1 - p.1 ↔ p.1 ≤ q.1) ∧ (p.1 ≤ q.1 ↔ q.2 ∈ satSheetPos s t)) ∧
      ((gpsSolSet s t).Nonempty ↔ ∀ i : Fin m, s i ∈ satSheetPos s t) ∧
      ((∀ i : Fin m, s i ∈ satSheetPos s t) → gpsSolSet s t = gpsSqSolSet s t)) ∧
    (gpsEcc s t < 1 →
      (∀ p ∈ gpsSqSolSet s t, ∀ q ∈ satLocus s t,
        (‖q.2 - p.2‖ = q.1 - p.1 ↔ p.1 ≤ q.1) ∧ (p.1 ≤ q.1 ↔ p.2 ∈ solSheetNeg s t)) ∧
      gpsSolSet s t = {p ∈ gpsSqSolSet s t | p.2 ∈ solSheetNeg s t} ∧
      Prod.snd '' gpsSolSet s t = solSheetNeg s t ∧ (gpsSolSet s t).Nonempty) ∧
    (gpsEcc s t = 1 →
      (∀ p ∈ gpsSqSolSet s t, ∀ q ∈ satLocus s t,
        (‖q.2 - p.2‖ = q.1 - p.1 ↔ p.1 ≤ q.1) ∧
          (p.1 ≤ q.1 ↔ gpsAlpha s t < inner ℝ (gpsU s t) (gpsV s t))) ∧
      ((gpsSolSet s t).Nonempty ↔ gpsAlpha s t < inner ℝ (gpsU s t) (gpsV s t)) ∧
      (gpsAlpha s t < inner ℝ (gpsU s t) (gpsV s t) → gpsSolSet s t = gpsSqSolSet s t) ∧
      (gpsAlpha s t < inner ℝ (gpsU s t) (gpsV s t) ↔ satOpeningDir s t = gpsU s t)) :=
  ⟨fun h ↦ let g := gpsIneq_partA hm hs hX h; ⟨g.1, g.2.1, g.2.2.1⟩,
   fun h ↦ gpsIneq_partB hm hs ht hX h,
   fun h ↦ let g := gpsIneq_partC hm hs ht hX hnc h; ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.2⟩⟩

end GlobalPositioningInequalities

/-! ## Examples 5.2 and 5.3 -/

section ExtremeExamples

variable {n m : ℕ}

private theorem exM2_hnc {s : Fin 2 → Eucl n} {t : Fin 2 → ℝ} (hs_ne : s 0 ≠ s 1)
    (he_ne : gpsEcc s t ≠ 1) :
    2 < 2 ∨ ∀ h2 : 2 = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖ := by
  right; intro _ heq; apply he_ne
  rw [gpsEcc_def, norm_gpsU_fin2 ((affineIndependent_fin2_iff s).mpr hs_ne) t]
  exact (div_eq_one_iff_eq (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs_ne))).mpr heq

private theorem affineSubspace_eq_top_of_finrank_eq {A : AffineSubspace ℝ (Eucl n)}
    (hne : (A : Set (Eucl n)).Nonempty) (hdim : Module.finrank ℝ A.direction = n) : A = ⊤ := by
  have hdir : A.direction = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hdim, finrank_euclideanSpace_fin])
  obtain ⟨p, hp⟩ := hne; ext x; simp only [AffineSubspace.mem_top, iff_true]
  simpa [vadd_eq_add, sub_add_cancel] using AffineSubspace.vadd_mem_of_mem_direction
    (show x - p ∈ A.direction by rw [hdir]; exact Submodule.mem_top) hp

/-- Two-satellite setup: for two distinct satellites `s 0 ≠ s 1` with `t 0 ≠ t 1` and
`gpsEcc s t ≠ 1`, `satQuadric s t = {s 0, s 1}`, `solAffSubspace s t = ⊤`, and
`solFoci s t = {s 0, s 1}`. -/
theorem exM2_satQuadric_and_solAffSubspace {s : Fin 2 → Eucl n} {t : Fin 2 → ℝ}
    (hs_ne : s 0 ≠ s 1) (ht_ne : t 0 ≠ t 1) (he_ne : gpsEcc s t ≠ 1) :
    satQuadric s t = {s 0, s 1} ∧ solAffSubspace s t = ⊤ ∧ solFoci s t = {s 0, s 1} := by
  have hm : (0 : ℕ) < 2 := by decide
  have hs := (affineIndependent_fin2_iff s).mpr hs_ne
  have ht : ∃ i j : Fin 2, t i ≠ t j := ⟨0, 1, ht_ne⟩
  have hX := gpsSqSolSet_nontrivial_of_fin2 hs t; have hnc := exM2_hnc hs_ne he_ne
  have hrange : Set.range s = {s 0, s 1} := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> [left; right] <;> exact hi.symm,
      fun h ↦ h.elim (fun h0 ↦ ⟨0, h0.symm⟩) (fun h1 ↦ ⟨1, h1.symm⟩)⟩
  have hsat := (satQuadric_eq_range_of_card_eq_two hm hs ht hX hnc rfl).trans hrange
  refine ⟨hsat, affineSubspace_eq_top_of_finrank_eq
      ⟨gpsV s t, AffineSubspace.self_mem_mk' _ _⟩ ?_, ?_⟩
  · have hfin := finrank_solAffSubspace (s := s) (t := t) hm hs ht
    have h1n : 1 ≤ n := by have hcard := card_le_add_one_of_affineIndependent hs; omega
    omega
  · rw [solFoci_eq_satVertices hm hs ht,
      ← satQuadric_eq_vertices_of_card_eq_two hm hs ht hX hnc rfl, hsat]

/-- Two satellites with `1 < gpsEcc s t`: `solQuadric` is a prolate spheroid in `Eucl n` with
eccentricity `(gpsEcc s t)⁻¹` and foci `{s 0, s 1}`; one of `s 0, s 1` lies in `satSheetPos s t`
and the other in `satSheetNeg s t`, and `gpsSolSet s t = ∅`. -/
theorem exM2_of_one_lt_gpsEcc {s : Fin 2 → Eucl n} {t : Fin 2 → ℝ}
    (hs_ne : s 0 ≠ s 1) (ht_ne : t 0 ≠ t 1) (he : 1 < gpsEcc s t) :
    solQuadric s t = prolateSpheroid (gpsCenter s t) (gpsUnitAxis s t) (satDirSubspace s)ᗮ
      (solMajorSemiaxis s t) (quadMinorSemiaxis s t) ∧
    spheroidEcc (solMajorSemiaxis s t) (quadMinorSemiaxis s t) = (gpsEcc s t)⁻¹ ∧
    solAffSubspace s t = ⊤ ∧ solFoci s t = {s 0, s 1} ∧
    ((s 0 ∈ satSheetPos s t ∧ s 1 ∈ satSheetNeg s t) ∨
      (s 1 ∈ satSheetPos s t ∧ s 0 ∈ satSheetNeg s t)) ∧
    ¬ (∀ i : Fin 2, s i ∈ satSheetPos s t) ∧ gpsSolSet s t = ∅ := by
  have hm : (0 : ℕ) < 2 := by decide
  have hs := (affineIndependent_fin2_iff s).mpr hs_ne
  have ht : ∃ i j : Fin 2, t i ≠ t j := ⟨0, 1, ht_ne⟩
  have hX := gpsSqSolSet_nontrivial_of_fin2 hs t; have hnc := exM2_hnc hs_ne (ne_of_gt he)
  have hu := gpsU_ne_zero_of_exists_ne hm hs ht
  obtain ⟨hsat_range, htop, hfoci⟩ := exM2_satQuadric_and_solAffSubspace hs_ne ht_ne (ne_of_gt he)
  have ha_pos := satMajorSemiaxis_pos hm hs ht hX (ne_of_gt he)
  have he_pos : 0 < gpsEcc s t := lt_trans zero_lt_one he
  set c := gpsCenter s t; set u₀ := gpsUnitAxis s t; set a := satMajorSemiaxis s t
  have hvert : ({c + a • u₀, c - a • u₀} : Set (Eucl n)) = {s 0, s 1} := by
    rw [← satVertices_eq_pm_majorSemiaxis (ne_of_gt he),
      ← satQuadric_eq_vertices_of_card_eq_two hm hs ht hX hnc rfl, hsat_range]
  have hin_pos : inner ℝ (gpsU s t) (c + a • u₀ - c) = gpsEcc s t * a := by
    rw [add_sub_cancel_left, inner_gpsU_smul_gpsUnitAxis hu]
  have hin_neg : inner ℝ (gpsU s t) (c - a • u₀ - c) = -(gpsEcc s t * a) := by
    rw [show c - a • u₀ - c = (-a) • u₀ by module, inner_gpsU_smul_gpsUnitAxis hu]; ring
  have hpos_mem : c + a • u₀ ∈ satSheetPos s t :=
    ⟨satQuadric_eq_vertices_of_card_eq_two hm hs ht hX hnc rfl ▸
      (satVertices_eq_pm_majorSemiaxis (ne_of_gt he) ▸ Set.mem_insert _ _),
      by rw [hin_pos]; positivity⟩
  have hneg_mem : c - a • u₀ ∈ satSheetNeg s t :=
    ⟨satQuadric_eq_vertices_of_card_eq_two hm hs ht hX hnc rfl ▸
      (satVertices_eq_pm_majorSemiaxis (ne_of_gt he) ▸ Set.mem_insert_of_mem _ rfl),
      by rw [hin_neg]; nlinarith⟩
  have hneg_notPos : c - a • u₀ ∉ satSheetPos s t :=
    fun hm' ↦ by linarith [hm'.2, hin_neg, mul_pos he_pos ha_pos]
  have hs0 : s 0 ∈ ({c + a • u₀, c - a • u₀} : Set (Eucl n)) := hvert ▸ Set.mem_insert _ _
  have hs1 : s 1 ∈ ({c + a • u₀, c - a • u₀} : Set (Eucl n)) :=
    hvert ▸ Set.mem_insert_of_mem _ rfl
  have hsplit : (s 0 ∈ satSheetPos s t ∧ s 1 ∈ satSheetNeg s t) ∨
      (s 1 ∈ satSheetPos s t ∧ s 0 ∈ satSheetNeg s t) := by
    rcases hs0 with h0 | h0 <;> rcases hs1 with h1 | h1
    · exact absurd (h0.trans h1.symm) hs_ne
    · exact Or.inl ⟨h0 ▸ hpos_mem, h1 ▸ hneg_mem⟩
    · exact Or.inr ⟨h1 ▸ hpos_mem, h0 ▸ hneg_mem⟩
    · exact absurd (h0.trans h1.symm) hs_ne
  have hnotall : ¬ (∀ i : Fin 2, s i ∈ satSheetPos s t) := fun hall ↦ by
    rcases hs0 with h0 | h0 <;> [rcases hs1 with h1 | h1; skip]
    · exact hs_ne (h0.trans h1.symm)
    · exact hneg_notPos (h1 ▸ hall 1)
    · exact hneg_notPos (h0 ▸ hall 0)
  exact ⟨solQuadric_eq_prolateSpheroid hm hs hX he, spheroidEcc_sol_eq hm hs hX he, htop, hfoci,
    hsplit, hnotall, (gpsIneq_partA hm hs hX he).2.2.2 hnotall⟩

/-- Two satellites with `gpsEcc s t < 1`: `solQuadric` is a two-sheeted hyperboloid of revolution
in `Eucl n` with eccentricity `(gpsEcc s t)⁻¹` and foci `{s 0, s 1}`, and `Prod.snd '' gpsSolSet`
equals the negative sheet `solSheetNeg s t`. -/
theorem exM2_of_gpsEcc_lt_one {s : Fin 2 → Eucl n} {t : Fin 2 → ℝ}
    (hs_ne : s 0 ≠ s 1) (ht_ne : t 0 ≠ t 1) (he : gpsEcc s t < 1) :
    solQuadric s t = twoSheetHyperboloid (gpsCenter s t) (gpsUnitAxis s t) (satDirSubspace s)ᗮ
      (solMajorSemiaxis s t) (quadMinorSemiaxis s t) ∧
    hyperboloidEcc (solMajorSemiaxis s t) (quadMinorSemiaxis s t) = (gpsEcc s t)⁻¹ ∧
    solAffSubspace s t = ⊤ ∧ solFoci s t = {s 0, s 1} ∧
    Prod.snd '' gpsSolSet s t = solSheetNeg s t ∧
    solSheetNeg s t = twoSheetHyperboloidNeg (gpsCenter s t) (gpsUnitAxis s t) (satDirSubspace s)ᗮ
      (solMajorSemiaxis s t) (quadMinorSemiaxis s t) ∧ (gpsSolSet s t).Nonempty := by
  have hm : (0 : ℕ) < 2 := by decide
  have hs := (affineIndependent_fin2_iff s).mpr hs_ne
  have ht : ∃ i j : Fin 2, t i ≠ t j := ⟨0, 1, ht_ne⟩
  have hX := gpsSqSolSet_nontrivial_of_fin2 hs t
  have hineq := gpsIneq_partB hm hs ht hX he
  obtain ⟨_, htop, hfoci⟩ := exM2_satQuadric_and_solAffSubspace hs_ne ht_ne (ne_of_lt he)
  exact ⟨solQuadric_eq_twoSheetHyperboloid hm hs ht he, hyperboloidEcc_sol_eq hm hs ht he,
    htop, hfoci, hineq.2.2.1, solSheetNeg_eq_twoSheetHyperboloidNeg hm hs ht he, hineq.2.2.2⟩

/-- In the maximal-satellite case `m = n + 1`, the eccentricity satisfies `gpsEcc s t ≠ 1`. -/
theorem exMn1_gpsEcc_ne_one {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hmn : m = n + 1) (hs : AffineIndependent ℝ s) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) : gpsEcc s t ≠ 1 :=
  fun he ↦ by have h3 := three_le_and_le_of_gpsEcc_eq_one (by omega : 0 < m) hs hX he hnc; omega

/-- In the maximal-satellite case `m = n + 1`, the affine span of the satellites is `⊤`. -/
theorem exMn1_satAffSubspace_eq_top {s : Fin m → Eucl n}
    (hmn : m = n + 1) (hs : AffineIndependent ℝ s) : satAffSubspace s = ⊤ := by
  have hm : 0 < m := by omega
  refine affineSubspace_eq_top_of_finrank_eq ⟨s ⟨0, hm⟩, sat_mem_satAffSubspace s ⟨0, hm⟩⟩ ?_
  rw [finrank_satAffSubspace hm hs, hmn]; omega

/-- In the maximal-satellite case `m = n + 1`, `gpsSqSolSet s t` consists of two distinct pairs
`(-μ ± satMajorSemiaxis, c ± solMajorSemiaxis • u₀)`. -/
theorem exMn1_gpsSqSolSet_eq_pair {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hmn : m = n + 1) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) :
    gpsSqSolSet s t =
      {(-gpsMu s t + satMajorSemiaxis s t,
          gpsCenter s t + solMajorSemiaxis s t • gpsUnitAxis s t),
       (-gpsMu s t - satMajorSemiaxis s t,
          gpsCenter s t - solMajorSemiaxis s t • gpsUnitAxis s t)} := by
  have hm : 0 < m := by omega
  have he := exMn1_gpsEcc_ne_one hmn hs hX hnc; have hu := gpsU_ne_zero_of_exists_ne hm hs ht
  have hbot : (satDirSubspace s)ᗮ = ⊥ := Submodule.finrank_eq_zero.mp (by
    rw [finrank_satDirSubspace_orthogonal hm hs, hmn]; omega)
  have hsq_pos : satMajorSemiaxis s t ^ 2 = gpsRho s t / (gpsEcc s t ^ 2 - 1) := by
    rw [satMajorSemiaxis_def, Real.sq_sqrt (gpsRho_div_gpsEcc_sq_sub_one_pos hm hs ht hX he).le]
  have he2_ne : gpsEcc s t ^ 2 - 1 ≠ 0 := gpsEcc_sq_sub_one_ne_zero' he
  ext ⟨b, x⟩; rw [mem_gpsSqSolSet_iff_orth hm hs]
  simp only [hbot, Submodule.mem_bot, exists_eq_left, add_zero, norm_zero, zero_pow two_ne_zero,
    Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  have hg0 : 0 + (‖gpsU s t‖ ^ 2 - 1) * b ^ 2 +
      2 * (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) * b + ‖gpsV s t‖ ^ 2 - gpsBeta s t = 0 ↔
      b = -gpsMu s t + satMajorSemiaxis s t ∨ b = -gpsMu s t - satMajorSemiaxis s t := by
    rw [show 0 + (‖gpsU s t‖ ^ 2 - 1) * b ^ 2 + 2 * (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t)
        * b + ‖gpsV s t‖ ^ 2 - gpsBeta s t = gpsG0 s t b by rw [gpsG0_def, zero_add],
      gpsG0_eq_alg_normalForm he, sub_eq_zero,
      show ((gpsEcc s t ^ 2 - 1) * (b + gpsMu s t) ^ 2 = gpsRho s t) ↔
          (b + gpsMu s t) ^ 2 = satMajorSemiaxis s t ^ 2 by
        rw [hsq_pos, eq_div_iff he2_ne]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      sq_eq_sq_iff_eq_or_eq_neg]
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
  have hx_pos : gpsV s t + (-gpsMu s t + satMajorSemiaxis s t) • gpsU s t =
      gpsCenter s t + solMajorSemiaxis s t • gpsUnitAxis s t := by
    rw [gpsCenter_def, solMajorSemiaxis_def, ← satMajorSemiaxis_def, mul_smul, smul_comm,
      gpsEcc_smul_gpsUnitAxis hu]; module
  have hx_neg : gpsV s t + (-gpsMu s t - satMajorSemiaxis s t) • gpsU s t =
      gpsCenter s t - solMajorSemiaxis s t • gpsUnitAxis s t := by
    rw [gpsCenter_def, solMajorSemiaxis_def, ← satMajorSemiaxis_def, mul_smul, smul_comm,
      gpsEcc_smul_gpsUnitAxis hu]; module
  constructor
  · rintro ⟨hx, hg⟩; rcases hg0.mp hg with rfl | rfl
    · exact Or.inl ⟨rfl, hx.trans hx_pos⟩
    · exact Or.inr ⟨rfl, hx.trans hx_neg⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨hx_pos.symm, hg0.mpr (Or.inl rfl)⟩
    · exact ⟨hx_neg.symm, hg0.mpr (Or.inr rfl)⟩

/-- In the maximal-satellite case `m = n + 1`, `solQuadric s t` equals `solVertices s t` (two
distinct points) and `satFoci s t = solQuadric s t`. -/
theorem exMn1_solQuadric_ncard {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hmn : m = n + 1) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) :
    solQuadric s t = solVertices s t ∧ (solQuadric s t).ncard = 2 ∧
    satFoci s t = solQuadric s t := by
  have hm : 0 < m := by omega
  have he := exMn1_gpsEcc_ne_one hmn hs hX hnc; have hu := gpsU_ne_zero_of_exists_ne hm hs ht
  have ha_pos := solMajorSemiaxis_pos hm hs ht hX he
  have hsol := solQuadric_eq_vertices_of_card_eq_add_one hm hs ht hX hnc hmn
  have hne : gpsCenter s t + solMajorSemiaxis s t • gpsUnitAxis s t ≠
      gpsCenter s t - solMajorSemiaxis s t • gpsUnitAxis s t := fun h ↦ by
    have hnorm : ‖(2 * solMajorSemiaxis s t) • gpsUnitAxis s t‖ = 0 := by
      rw [show (2 * solMajorSemiaxis s t) • gpsUnitAxis s t =
        (gpsCenter s t + solMajorSemiaxis s t • gpsUnitAxis s t) -
        (gpsCenter s t - solMajorSemiaxis s t • gpsUnitAxis s t) by module, h, sub_self, norm_zero]
    rw [norm_smul, norm_gpsUnitAxis hu, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
      at hnorm; linarith
  exact ⟨hsol, by rw [hsol, solVertices_eq_pm_majorSemiaxis he hu, Set.ncard_pair hne],
    by rw [satFoci_eq_solVertices hm hs ht, hsol]⟩

/-- When `m = n + 1` and `1 < gpsEcc s t`, `satQuadric` is a two-sheeted hyperboloid of revolution
in `Eucl n`, and `gpsSolSet` is nonempty (and equals `gpsSqSolSet`, with `ncard = 2`) iff every
satellite lies on `satSheetPos`. -/
theorem exMn1_of_one_lt_gpsEcc {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hmn : m = n + 1) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖)
    (he : 1 < gpsEcc s t) :
    satQuadric s t = twoSheetHyperboloid (gpsCenter s t) (gpsUnitAxis s t) (satTransSubspace s t)
      (satMajorSemiaxis s t) (quadMinorSemiaxis s t) ∧
    satAffSubspace s = ⊤ ∧ satFoci s t = solQuadric s t ∧
    ((gpsSolSet s t).Nonempty ↔ ∀ i : Fin m, s i ∈ satSheetPos s t) ∧
    ((∀ i : Fin m, s i ∈ satSheetPos s t) →
      gpsSolSet s t = gpsSqSolSet s t ∧ (gpsSolSet s t).ncard = 2) := by
  have hm : 0 < m := by omega
  have hineq := gpsIneq_partA hm hs hX he
  have hpair := exMn1_gpsSqSolSet_eq_pair hmn hs ht hX hnc
  have hne : (-gpsMu s t + satMajorSemiaxis s t,
        gpsCenter s t + solMajorSemiaxis s t • gpsUnitAxis s t) ≠
      (-gpsMu s t - satMajorSemiaxis s t,
        gpsCenter s t - solMajorSemiaxis s t • gpsUnitAxis s t) :=
    fun h ↦ by linarith [congrArg Prod.fst h, satMajorSemiaxis_pos hm hs ht hX (ne_of_gt he)]
  refine ⟨satQuadric_eq_twoSheetHyperboloid hm hs hX he, exMn1_satAffSubspace_eq_top hmn hs,
    (exMn1_solQuadric_ncard hmn hs ht hX hnc).2.2, hineq.2.1, fun hall ↦ ?_⟩
  have hsol := hineq.2.2.1 hall; exact ⟨hsol, by rw [hsol, hpair, Set.ncard_pair hne]⟩

private theorem nontrivial_of_ncard_eq_two {α : Type*} {S : Set α} (h : S.ncard = 2) :
    S.Nontrivial := by
  by_contra hnt; rw [Set.not_nontrivial_iff] at hnt
  rcases hnt.eq_empty_or_singleton with rfl | ⟨a, rfl⟩ <;> simp at h

/-- Witness with `m = n + 1 = 4` and `1 < gpsEcc` (`exQuadricsT5`) where all satellites lie on
`satSheetPos` and `gpsSolSet` has two solutions. -/
theorem exQuadrics_row5_all_mem_satSheetPos :
    1 < gpsEcc exQuadricsS exQuadricsT5 ∧
    (∀ i : Fin 4, exQuadricsS i ∈ satSheetPos exQuadricsS exQuadricsT5) ∧
    (gpsSolSet exQuadricsS exQuadricsT5).ncard = 2 := by
  have he : 1 < gpsEcc exQuadricsS exQuadricsT5 := by
    rw [exQuadricsT5_def, gpsEcc_exQuadrics_param]; norm_num
  have hr5 := table2_row5; have hX := nontrivial_of_ncard_eq_two hr5.2.2.2.1
  have hne : (gpsSolSet exQuadricsS exQuadricsT5).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hc := hr5.2.2.2.2; rw [hemp, Set.ncard_empty] at hc; omega
  exact ⟨he, ((gpsIneq_partA (by decide : 0 < 4) affineIndependent_exQuadricsS hX he).2.1).mp hne,
    hr5.2.2.2.2⟩

/-- Witness with `m = n + 1 = 4` and `1 < gpsEcc` (`exQuadricsT8`) where not all satellites lie on
`satSheetPos` and `gpsSolSet` is empty. -/
theorem exQuadrics_row8_not_all_mem_satSheetPos :
    1 < gpsEcc exQuadricsS exQuadricsT8 ∧
    ¬ (∀ i : Fin 4, exQuadricsS i ∈ satSheetPos exQuadricsS exQuadricsT8) ∧
    gpsSolSet exQuadricsS exQuadricsT8 = ∅ := by
  have he : 1 < gpsEcc exQuadricsS exQuadricsT8 := by
    rw [exQuadricsT8_def, gpsEcc_exQuadrics_param]; norm_num
  have hr8 := table2_row8; have hX := nontrivial_of_ncard_eq_two hr8.2.2.2.1
  have hall : ¬ (∀ i : Fin 4, exQuadricsS i ∈ satSheetPos exQuadricsS exQuadricsT8) := fun h ↦ by
    have hne := ((gpsIneq_partA (by decide : 0 < 4) affineIndependent_exQuadricsS hX he).2.1).mpr h
    rw [hr8.2.2.2.2.1] at hne; exact Set.not_nonempty_empty hne
  exact ⟨he, hall, hr8.2.2.2.2.1⟩

/-- When `m = n + 1` and `gpsEcc s t < 1`, `satQuadric` is a prolate spheroid in `Eucl n`,
`gpsSolSet` has a unique solution, `solSheetNeg` and `solSheetPos` are distinct singletons, and
`gpsU s t` points from the true solution to the extraneous one. -/
theorem exMn1_of_gpsEcc_lt_one {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hmn : m = n + 1) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖)
    (he : gpsEcc s t < 1) :
    satQuadric s t = prolateSpheroid (gpsCenter s t) (gpsUnitAxis s t) (satTransSubspace s t)
      (satMajorSemiaxis s t) (quadMinorSemiaxis s t) ∧
    satAffSubspace s = ⊤ ∧ satFoci s t = solQuadric s t ∧
    (∃! p, p ∈ gpsSolSet s t) ∧ (gpsSolSet s t).ncard = 1 ∧
    solSheetNeg s t = {gpsCenter s t - solMajorSemiaxis s t • gpsUnitAxis s t} ∧
    solSheetPos s t = {gpsCenter s t + solMajorSemiaxis s t • gpsUnitAxis s t} ∧
    gpsCenter s t - solMajorSemiaxis s t • gpsUnitAxis s t ≠
      gpsCenter s t + solMajorSemiaxis s t • gpsUnitAxis s t ∧
    0 < inner ℝ (gpsU s t)
      ((gpsCenter s t + solMajorSemiaxis s t • gpsUnitAxis s t) -
       (gpsCenter s t - solMajorSemiaxis s t • gpsUnitAxis s t)) := by
  have hm : 0 < m := by omega
  have hu := gpsU_ne_zero_of_exists_ne hm hs ht; have he_pos := gpsEcc_pos_of_exists_ne hm hs ht
  have ha_pos := solMajorSemiaxis_pos hm hs ht hX (ne_of_lt he)
  have hineq := gpsIneq_partB hm hs ht hX he
  have hpair := exMn1_gpsSqSolSet_eq_pair hmn hs ht hX hnc
  set xPos := gpsCenter s t + solMajorSemiaxis s t • gpsUnitAxis s t
  set xNeg := gpsCenter s t - solMajorSemiaxis s t • gpsUnitAxis s t
  have hsolq : solQuadric s t = {xPos, xNeg} := by
    rw [(exMn1_solQuadric_ncard hmn hs ht hX hnc).1,
      solVertices_eq_pm_majorSemiaxis (ne_of_lt he) hu]
  have hx_in_pos : inner ℝ (gpsU s t) (xPos - gpsCenter s t) =
      gpsEcc s t * solMajorSemiaxis s t := by
    rw [show xPos - gpsCenter s t = solMajorSemiaxis s t • gpsUnitAxis s t by dsimp [xPos]; module,
      inner_gpsU_smul_gpsUnitAxis hu]
  have hx_in_neg : inner ℝ (gpsU s t) (xNeg - gpsCenter s t) =
      -(gpsEcc s t * solMajorSemiaxis s t) := by
    rw [show xNeg - gpsCenter s t = (-solMajorSemiaxis s t) • gpsUnitAxis s t by
        dsimp [xNeg]; module, inner_gpsU_smul_gpsUnitAxis hu]; ring
  have hpos_not_neg : xPos ∉ solSheetNeg s t :=
    fun h ↦ by linarith [h.2, hx_in_pos, mul_pos he_pos ha_pos]
  have hneg_not_pos : xNeg ∉ solSheetPos s t :=
    fun h ↦ by linarith [h.2, hx_in_neg, mul_pos he_pos ha_pos]
  have hsol_neg : solSheetNeg s t = {xNeg} := by
    ext x; rw [mem_solSheetNeg_iff, hsolq]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, h⟩ ↦ hx.elim
        (fun h1 ↦ absurd ⟨hsolq ▸ Set.mem_insert _ _, h1 ▸ h⟩ hpos_not_neg) id,
      fun h ↦ ⟨Or.inr h, by rw [h, hx_in_neg]; linarith [mul_pos he_pos ha_pos]⟩⟩
  have hsol_pos : solSheetPos s t = {xPos} := by
    ext x; rw [mem_solSheetPos_iff, hsolq]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, h⟩ ↦ hx.elim id
        (fun h2 ↦ absurd ⟨hsolq ▸ Set.mem_insert_of_mem _ rfl, h2 ▸ h⟩ hneg_not_pos),
      fun h ↦ ⟨Or.inl h, by rw [h, hx_in_pos]; linarith [mul_pos he_pos ha_pos]⟩⟩
  have hsol_sing : gpsSolSet s t = {(-gpsMu s t - satMajorSemiaxis s t, xNeg)} := by
    rw [hineq.2.1, hpair]; ext ⟨b, x⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    exact ⟨fun ⟨h, hx⟩ ↦ h.elim (fun ⟨_, h1⟩ ↦ absurd (h1 ▸ hx) hpos_not_neg) id,
      fun ⟨rfl, rfl⟩ ↦ ⟨Or.inr ⟨rfl, rfl⟩, hsol_neg ▸ Set.mem_singleton _⟩⟩
  have hx_ne : xNeg ≠ xPos := fun h ↦ hpos_not_neg (h ▸ (hsol_neg ▸ Set.mem_singleton _))
  have hdir_pos : 0 < inner ℝ (gpsU s t) (xPos - xNeg) := by
    rw [show xPos - xNeg = (2 * solMajorSemiaxis s t) • gpsUnitAxis s t by
        dsimp [xPos, xNeg]; module, inner_gpsU_smul_gpsUnitAxis hu]
    nlinarith [mul_pos he_pos ha_pos]
  exact ⟨satQuadric_eq_prolateSpheroid hm hs ht hX he, exMn1_satAffSubspace_eq_top hmn hs,
    (exMn1_solQuadric_ncard hmn hs ht hX hnc).2.2,
    ⟨(-gpsMu s t - satMajorSemiaxis s t, xNeg), hsol_sing ▸ Set.mem_singleton _,
      fun p hp ↦ by rw [hsol_sing] at hp; exact hp⟩,
    by rw [hsol_sing, Set.ncard_singleton], hsol_neg, hsol_pos, hx_ne, hdir_pos⟩

end ExtremeExamples

/-! ## Joint intended-domain non-vacuity witnesses (`n = 3, m = 3`) -/

section NonVacuityWitnesses3D

/-- Three coplanar satellites `(-1,0,0)`, `(1,0,0)`, `(0,1,0)` in `Eucl 3` for joint 3D
non-vacuity witnesses (`n = 3`, `m = 3`). -/
@[expose] def witness3D_S : Fin 3 → Eucl 3 :=
  ![WithLp.toLp 2 ![-1, 0, 0], WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0]]
/-- Pseudoranges `(0, 0, 1/2)` yielding `e = 1/2 < 1` on `witness3D_S`. -/
@[expose] def witness3D_T_lt : Fin 3 → ℝ := ![0, 0, 1 / 2]
/-- Pseudoranges `(0, 0, -1)` yielding `e = 1` and `gpsAlpha < ⟨gpsU, gpsV⟩` on `witness3D_S`. -/
@[expose] def witness3D_T_eq : Fin 3 → ℝ := ![0, 0, -1]
/-- Pseudoranges `(0, 0, -6/5)` yielding `e = 6/5 > 1` and nonempty `gpsSolSet` on `witness3D_S`. -/
@[expose] def witness3D_T_gt : Fin 3 → ℝ := ![0, 0, -6 / 5]

theorem witness3D_S_def : witness3D_S =
    ![WithLp.toLp 2 ![-1, 0, 0], WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0]] := rfl
theorem witness3D_T_lt_def : witness3D_T_lt = ![0, 0, 1 / 2] := rfl
theorem witness3D_T_eq_def : witness3D_T_eq = ![0, 0, -1] := rfl
theorem witness3D_T_gt_def : witness3D_T_gt = ![0, 0, -6 / 5] := rfl

private theorem affineIndependent_witness3D_S : AffineIndependent ℝ witness3D_S := by
  rw [affineIndependent_iff]; intro S w hwsum hwcomb i hi
  let w' : Fin 3 → ℝ := fun k ↦ if k ∈ S then w k else 0
  have hsum : ∑ k : Fin 3, w' k = 0 := by
    simpa [w', Finset.sum_ite_mem, Finset.univ_inter] using hwsum
  have hcomb : ∑ k : Fin 3, w' k • witness3D_S k = 0 := by
    simpa [w', Finset.sum_ite_mem, Finset.univ_inter] using hwcomb
  rw [Fin.sum_univ_three] at hsum hcomb
  have hc0 : -w' 0 + w' 1 = 0 := by
    have h := congrArg (fun x : Eucl 3 ↦ x 0) hcomb
    simp only [witness3D_S, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, PiLp.zero_apply] at h; linarith
  have hc1 : w' 2 = 0 := by
    have h := congrArg (fun x : Eucl 3 ↦ x 1) hcomb
    simpa [witness3D_S, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h
  have hmem : ∀ k ∈ S, w' k = w k := fun k hk ↦ by simp [w', hk]
  rw [← hmem i hi]; fin_cases i <;> dsimp <;> [linarith; linarith; exact hc1]

private theorem mem_satDirSubspace_witness3D_S_iff {x : Eucl 3} :
    x ∈ satDirSubspace witness3D_S ↔ x 2 = 0 := by
  rw [satDirSubspace_eq_span_sub witness3D_S (by decide : 0 < 3)]; constructor
  · intro hx; induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; fin_cases i <;> simp [witness3D_S]
    | zero => simp | add _ _ _ _ h1 h2 => simp [h1, h2] | smul _ _ _ h1 => simp [h1]
  · intro hx2
    rw [show x = ((x 0 - x 1) / 2) • (witness3D_S 1 - witness3D_S 0) +
        x 1 • (witness3D_S 2 - witness3D_S 0) by
      ext j; fin_cases j <;> simp [witness3D_S, hx2]; ring]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))

private theorem witness3D_gpsParams (τ : ℝ) :
    gpsU witness3D_S ![0, 0, τ] = WithLp.toLp 2 ![0, τ, 0] ∧
    gpsAlpha witness3D_S ![0, 0, τ] = 0 ∧
    gpsV witness3D_S ![0, 0, τ] = WithLp.toLp 2 ![0, -(τ ^ 2 / 2), 0] ∧
    gpsEcc witness3D_S ![0, 0, τ] = |τ| := by
  have ha : (gpsA witness3D_S ![0, 0, τ]).mulVec
      (vecTriple 1 (WithLp.toLp 2 ![0, τ, 0]) (2 * 0)) = 0 := by
    ext i; rw [gpsA_mulVec_vecTriple, mul_one, mul_zero, sub_zero]
    fin_cases i <;> simp [witness3D_S, PiLp.inner_apply, Fin.sum_univ_three]
  have hb : (gpsB witness3D_S).mulVec (vecPair (WithLp.toLp 2 ![0, -(τ ^ 2 / 2), 0]) (-1)) =
      fun i ↦ ‖witness3D_S i‖ ^ 2 - (![0, 0, τ] : Fin 3 → ℝ) i ^ 2 := by
    ext i; rw [gpsB_mulVec_vecPair]
    fin_cases i <;> simp [witness3D_S, PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    ring
  have hdir : WithLp.toLp 2 ![0, τ, 0] ∈ satDirSubspace witness3D_S :=
    mem_satDirSubspace_witness3D_S_iff.mpr rfl
  have haff : WithLp.toLp 2 ![0, -(τ ^ 2 / 2), 0] ∈ satAffSubspace witness3D_S := by
    rw [mem_satAffSubspace_iff_sub_mem (0 : Fin 3), mem_satDirSubspace_witness3D_S_iff]
    simp [witness3D_S]
  have hu := (gpsU_eq_of_spec (by decide : 0 < 3) affineIndependent_witness3D_S ha hdir).symm
  refine ⟨hu, (gpsAlpha_eq_of_spec (by decide : 0 < 3) affineIndependent_witness3D_S ha hdir).symm,
    (gpsV_eq_of_spec (by decide : 0 < 3) affineIndependent_witness3D_S hb haff).symm, ?_⟩
  rw [gpsEcc_def, hu, PiLp.norm_eq_of_L2]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, zero_add, add_zero]
  exact Real.sqrt_sq_eq_abs τ

private theorem witness3D_sq_mem (τ b y z : ℝ) (h0 : 1 + y ^ 2 + z ^ 2 = b ^ 2)
    (h2 : y ^ 2 - 2 * y + 1 + z ^ 2 = (τ - b) ^ 2) :
    (b, WithLp.toLp 2 ![0, y, z]) ∈ gpsSqSolSet witness3D_S ![0, 0, τ] := by
  rw [mem_gpsSqSolSet_iff]; intro i; fin_cases i <;>
    (simp [witness3D_S, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; linarith)

/-- Joint 3D non-vacuity (`n = 3`, `m = 3`): the standing hypotheses of the quadric duality and
global positioning inequality theorems are jointly inhabited on genuine three-satellite
configurations in `Eucl 3` for all three eccentricity regimes `gpsEcc < 1`, `gpsEcc = 1` (with
`gpsAlpha < ⟨gpsU, gpsV⟩`), and `1 < gpsEcc` (with nonempty `gpsSolSet`). -/
theorem nonvacuity_3D_threeSatellites :
    (0 < (3 : ℕ) ∧ AffineIndependent ℝ witness3D_S ∧
      (∃ i j : Fin 3, witness3D_T_lt i ≠ witness3D_T_lt j) ∧
      (gpsSqSolSet witness3D_S witness3D_T_lt).Nontrivial ∧
      gpsEcc witness3D_S witness3D_T_lt < 1) ∧
    (0 < (3 : ℕ) ∧ AffineIndependent ℝ witness3D_S ∧
      (∃ i j : Fin 3, witness3D_T_eq i ≠ witness3D_T_eq j) ∧
      (gpsSqSolSet witness3D_S witness3D_T_eq).Nontrivial ∧
      gpsEcc witness3D_S witness3D_T_eq = 1 ∧ gpsAlpha witness3D_S witness3D_T_eq <
        inner ℝ (gpsU witness3D_S witness3D_T_eq) (gpsV witness3D_S witness3D_T_eq)) ∧
    (0 < (3 : ℕ) ∧ AffineIndependent ℝ witness3D_S ∧
      (∃ i j : Fin 3, witness3D_T_gt i ≠ witness3D_T_gt j) ∧
      (gpsSqSolSet witness3D_S witness3D_T_gt).Nontrivial ∧
      1 < gpsEcc witness3D_S witness3D_T_gt ∧ (gpsSolSet witness3D_S witness3D_T_gt).Nonempty) := by
  have hs := affineIndependent_witness3D_S
  let z : ℝ := Real.sqrt (143 / 64)
  have hz_pos : 0 < z := Real.sqrt_pos.mpr (by norm_num)
  have hz_sq : z ^ 2 = 143 / 64 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨by decide, hs, ⟨0, 2, by norm_num [witness3D_T_lt]⟩,
      ⟨(2, WithLp.toLp 2 ![0, 7 / 8, z]), witness3D_sq_mem _ _ _ _ (by linarith) (by linarith),
        (2, WithLp.toLp 2 ![0, 7 / 8, -z]), witness3D_sq_mem _ _ _ _ (by linarith) (by linarith),
        fun h ↦ by have h2 := congrArg (fun p : ℝ × Eucl 3 ↦ p.2 2) h; simp at h2; linarith⟩,
      by rw [witness3D_T_lt_def, (witness3D_gpsParams (1 / 2)).2.2.2]; norm_num⟩,
    ⟨by decide, hs, ⟨0, 2, by norm_num [witness3D_T_eq]⟩,
      ⟨(-5 / 4, WithLp.toLp 2 ![0, 3 / 4, 0]),
          witness3D_sq_mem _ _ _ _ (by norm_num) (by norm_num),
        (-9 / 4, WithLp.toLp 2 ![0, 7 / 4, 1]),
          witness3D_sq_mem _ _ _ _ (by norm_num) (by norm_num),
        fun h ↦ by have hf := congrArg Prod.fst h; norm_num at hf⟩,
      by rw [witness3D_T_eq_def, (witness3D_gpsParams (-1)).2.2.2]; norm_num,
      by obtain ⟨hu, hα, hv, _⟩ := witness3D_gpsParams (-1)
         rw [witness3D_T_eq_def, hα, hu, hv]; simp [PiLp.inner_apply, Fin.sum_univ_three]⟩,
    ⟨by decide, hs, ⟨0, 2, by norm_num [witness3D_T_gt]⟩,
      ⟨(-13 / 5, WithLp.toLp 2 ![0, 12 / 5, 0]),
          witness3D_sq_mem _ _ _ _ (by norm_num) (by norm_num),
        (-73 / 55, WithLp.toLp 2 ![0, 48 / 55, 0]),
          witness3D_sq_mem _ _ _ _ (by norm_num) (by norm_num),
        fun h ↦ by have hf := congrArg Prod.fst h; norm_num at hf⟩,
      by rw [witness3D_T_gt_def, (witness3D_gpsParams (-6 / 5)).2.2.2]; norm_num,
      ⟨(-13 / 5, WithLp.toLp 2 ![0, 12 / 5, 0]), by
        rw [mem_gpsSolSet_iff]; refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;>
          simp [witness3D_S, witness3D_T_gt, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] <;>
          norm_num⟩⟩⟩

end NonVacuityWitnesses3D

end

end Papers.arxiv_2605_28436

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

public import Papers.arxiv_2605_28436.QuadricNormalForms

/-!
# Shapes and Duality of the Solution and Satellite Quadrics

Formalization of the Section 4a geometric invariants, quadric identifications, classification,
focus–vertex duality, and perpendicular intersection theorems from Mireille Boutin and Gregor
Kemper, "Localization from Pseudoranges: Quadrics and Duality" (`arXiv:2605.28436`), under
standard Lean axioms.

## Main declarations

* `solAffSubspace`, `gpsSymmAxis`, `solMajorSemiaxis`, `satMajorSemiaxis`, `quadMinorSemiaxis`,
  `solSemilatusRectum`, `satSemilatusRectum`, `solOpeningDir`, `satOpeningDir`, `solVertices`,
  `satVertices`, `solFoci`, `satFoci`: geometric invariants of `solQuadric` and `satQuadric`.
* `solQuadric_eq_prolateSpheroid`, `satQuadric_eq_twoSheetHyperboloid`,
  `solQuadric_eq_twoSheetHyperboloid`, `satQuadric_eq_prolateSpheroid`,
  `solQuadric_eq_paraboloidRev`, `satQuadric_eq_paraboloidRev`: canonical quadric identifications.
* `solQuadric_eq_param`, `solQuadric_eq_param_normalForm`, `satQuadric_eq_param`,
  `satQuadric_eq_param_normalForm`, `affineSpan_solQuadric_eq`, `affineSpan_satQuadric_eq`,
  `arePerpAffineSubspaces_sol_sat`, `affineSpan_solQuadric_inter_affineSpan_satQuadric`,
  `solQuadric_classification`, `satQuadric_classification`,
  `solQuadric_eq_vertices_of_card_eq_add_one`, `satQuadric_eq_vertices_of_card_eq_two`,
  `isAxisOfSymmetry_solQuadric`, `isAxisOfSymmetry_satQuadric`, `satFoci_eq_solVertices`,
  `solFoci_eq_satVertices`, `solQuadric_inter_satAffSubspace_eq_solVertices`,
  `curveTangentSet_solQuadric_of_mem_inter`, `tangentConeAt_solQuadric_of_mem_inter`: parametric,
  affine-span, classification, duality, and perpendicular-intersection theorems.

## Source correspondence

* `\label{taQuadrics}`: geometric invariants and quadric identifications.
* `\label{tSolSat}` (`\label{tSolSatA}`–`\label{tSolSatE}`): parametric normal forms,
  perpendicular affine spans, shape classification, focus–vertex duality, and perpendicular
  intersection at vertices.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_28436

noncomputable section

open Matrix Submodule

/-! ## Geometric invariants and quadric identifications -/

section QuadricIdentifications
variable {n m k l : ℕ}

/-- Affine subspace `v + (ℝ • u ⊔ Uᗮ)` spanned by `solQuadric` in the non-degenerate case. -/
@[expose] def solAffSubspace (s : Fin m → Eucl n) (t : Fin m → ℝ) : AffineSubspace ℝ (Eucl n) :=
  AffineSubspace.mk' (gpsV s t) (Submodule.span ℝ {gpsU s t} ⊔ (satDirSubspace s)ᗮ)
/-- Common axis of rotational symmetry `v + ℝ • u` of `solQuadric` and `satQuadric`. -/
@[expose] def gpsSymmAxis (s : Fin m → Eucl n) (t : Fin m → ℝ) : AffineSubspace ℝ (Eucl n) :=
  AffineSubspace.mk' (gpsV s t) (Submodule.span ℝ {gpsU s t})
/-- Semi-major (or semi-transverse) axis `e √(ρ / (e² - 1))` of `solQuadric` when `e ≠ 1`. -/
@[expose] def solMajorSemiaxis (s : Fin m → Eucl n) (t : Fin m → ℝ) : ℝ :=
  gpsEcc s t * Real.sqrt (gpsRho s t / (gpsEcc s t ^ 2 - 1))
/-- Semi-major (or semi-transverse) axis `√(ρ / (e² - 1))` of `satQuadric` when `e ≠ 1`. -/
@[expose] def satMajorSemiaxis (s : Fin m → Eucl n) (t : Fin m → ℝ) : ℝ :=
  Real.sqrt (gpsRho s t / (gpsEcc s t ^ 2 - 1))
/-- Common semi-minor (or semi-conjugate) axis `√|ρ|` of `solQuadric` and `satQuadric`. -/
@[expose] def quadMinorSemiaxis (s : Fin m → Eucl n) (t : Fin m → ℝ) : ℝ := Real.sqrt |gpsRho s t|
/-- Semi-latus rectum of `solQuadric`. -/
@[expose] def solSemilatusRectum (s : Fin m → Eucl n) (t : Fin m → ℝ) : ℝ :=
  if gpsEcc s t = 1 then |inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t|
  else (gpsEcc s t)⁻¹ * Real.sqrt (gpsRho s t * (gpsEcc s t ^ 2 - 1))
/-- Semi-latus rectum of `satQuadric`. -/
@[expose] def satSemilatusRectum (s : Fin m → Eucl n) (t : Fin m → ℝ) : ℝ :=
  if gpsEcc s t = 1 then |inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t|
  else Real.sqrt (gpsRho s t * (gpsEcc s t ^ 2 - 1))
/-- Opening direction vector of `solQuadric` in the paraboloid case `e = 1`. -/
@[expose] def solOpeningDir (s : Fin m → Eucl n) (t : Fin m → ℝ) : Eucl n :=
  if 0 < inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t then -gpsU s t else gpsU s t
/-- Opening direction vector of `satQuadric` in the paraboloid case `e = 1`. -/
@[expose] def satOpeningDir (s : Fin m → Eucl n) (t : Fin m → ℝ) : Eucl n :=
  if 0 < inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t then gpsU s t else -gpsU s t
/-- Set of axial vertices of `solQuadric`. -/
@[expose] def solVertices (s : Fin m → Eucl n) (t : Fin m → ℝ) : Set (Eucl n) :=
  if gpsEcc s t = 1 then {gpsV s t + gpsLambda1 s t • gpsU s t}
  else {gpsCenter s t + Real.sqrt (gpsRho s t / (gpsEcc s t ^ 2 - 1)) • gpsU s t,
        gpsCenter s t - Real.sqrt (gpsRho s t / (gpsEcc s t ^ 2 - 1)) • gpsU s t}
/-- Set of axial vertices of `satQuadric`. -/
@[expose] def satVertices (s : Fin m → Eucl n) (t : Fin m → ℝ) : Set (Eucl n) :=
  if gpsEcc s t = 1 then {gpsV s t + gpsLambda2 s t • gpsU s t}
  else {gpsCenter s t + ((gpsEcc s t)⁻¹ * Real.sqrt (gpsRho s t / (gpsEcc s t ^ 2 - 1))) • gpsU s t,
        gpsCenter s t - ((gpsEcc s t)⁻¹ * Real.sqrt (gpsRho s t / (gpsEcc s t ^ 2 - 1))) • gpsU s t}
/-- Set of foci of `solQuadric`. -/
@[expose] def solFoci (s : Fin m → Eucl n) (t : Fin m → ℝ) : Set (Eucl n) :=
  if gpsEcc s t = 1 then
    {gpsV s t + gpsLambda1 s t • gpsU s t + (solSemilatusRectum s t / 2) • solOpeningDir s t}
  else {gpsCenter s t + (solMajorSemiaxis s t * (gpsEcc s t)⁻¹) • gpsUnitAxis s t,
        gpsCenter s t - (solMajorSemiaxis s t * (gpsEcc s t)⁻¹) • gpsUnitAxis s t}
/-- Set of foci of `satQuadric`. -/
@[expose] def satFoci (s : Fin m → Eucl n) (t : Fin m → ℝ) : Set (Eucl n) :=
  if gpsEcc s t = 1 then
    {gpsV s t + gpsLambda2 s t • gpsU s t + (satSemilatusRectum s t / 2) • satOpeningDir s t}
  else {gpsCenter s t + (satMajorSemiaxis s t * gpsEcc s t) • gpsUnitAxis s t,
        gpsCenter s t - (satMajorSemiaxis s t * gpsEcc s t) • gpsUnitAxis s t}

theorem solAffSubspace_def (s : Fin m → Eucl n) (t : Fin m → ℝ) : solAffSubspace s t =
    AffineSubspace.mk' (gpsV s t) (Submodule.span ℝ {gpsU s t} ⊔ (satDirSubspace s)ᗮ) := rfl
theorem gpsSymmAxis_def (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    gpsSymmAxis s t = AffineSubspace.mk' (gpsV s t) (Submodule.span ℝ {gpsU s t}) := rfl
theorem solMajorSemiaxis_def (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    solMajorSemiaxis s t = gpsEcc s t * Real.sqrt (gpsRho s t / (gpsEcc s t ^ 2 - 1)) := rfl
theorem satMajorSemiaxis_def (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    satMajorSemiaxis s t = Real.sqrt (gpsRho s t / (gpsEcc s t ^ 2 - 1)) := rfl
theorem quadMinorSemiaxis_def (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    quadMinorSemiaxis s t = Real.sqrt |gpsRho s t| := rfl
theorem solSemilatusRectum_def (s : Fin m → Eucl n) (t : Fin m → ℝ) : solSemilatusRectum s t =
    if gpsEcc s t = 1 then |inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t|
    else (gpsEcc s t)⁻¹ * Real.sqrt (gpsRho s t * (gpsEcc s t ^ 2 - 1)) := rfl
theorem satSemilatusRectum_def (s : Fin m → Eucl n) (t : Fin m → ℝ) : satSemilatusRectum s t =
    if gpsEcc s t = 1 then |inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t|
    else Real.sqrt (gpsRho s t * (gpsEcc s t ^ 2 - 1)) := rfl
theorem solOpeningDir_def (s : Fin m → Eucl n) (t : Fin m → ℝ) : solOpeningDir s t =
    if 0 < inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t then -gpsU s t else gpsU s t := rfl
theorem satOpeningDir_def (s : Fin m → Eucl n) (t : Fin m → ℝ) : satOpeningDir s t =
    if 0 < inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t then gpsU s t else -gpsU s t := rfl
theorem solVertices_def (s : Fin m → Eucl n) (t : Fin m → ℝ) : solVertices s t =
    if gpsEcc s t = 1 then {gpsV s t + gpsLambda1 s t • gpsU s t}
    else {gpsCenter s t + Real.sqrt (gpsRho s t / (gpsEcc s t ^ 2 - 1)) • gpsU s t,
          gpsCenter s t - Real.sqrt (gpsRho s t / (gpsEcc s t ^ 2 - 1)) • gpsU s t} := rfl
theorem satVertices_def (s : Fin m → Eucl n) (t : Fin m → ℝ) : satVertices s t =
    if gpsEcc s t = 1 then {gpsV s t + gpsLambda2 s t • gpsU s t}
    else
      {gpsCenter s t + ((gpsEcc s t)⁻¹ * Real.sqrt (gpsRho s t / (gpsEcc s t ^ 2 - 1))) • gpsU s t,
       gpsCenter s t -
         ((gpsEcc s t)⁻¹ * Real.sqrt (gpsRho s t / (gpsEcc s t ^ 2 - 1))) • gpsU s t} := rfl
theorem solFoci_def (s : Fin m → Eucl n) (t : Fin m → ℝ) : solFoci s t = if gpsEcc s t = 1 then
      {gpsV s t + gpsLambda1 s t • gpsU s t + (solSemilatusRectum s t / 2) • solOpeningDir s t}
    else {gpsCenter s t + (solMajorSemiaxis s t * (gpsEcc s t)⁻¹) • gpsUnitAxis s t,
          gpsCenter s t - (solMajorSemiaxis s t * (gpsEcc s t)⁻¹) • gpsUnitAxis s t} := rfl
theorem satFoci_def (s : Fin m → Eucl n) (t : Fin m → ℝ) : satFoci s t = if gpsEcc s t = 1 then
      {gpsV s t + gpsLambda2 s t • gpsU s t + (satSemilatusRectum s t / 2) • satOpeningDir s t}
    else {gpsCenter s t + (satMajorSemiaxis s t * gpsEcc s t) • gpsUnitAxis s t,
          gpsCenter s t - (satMajorSemiaxis s t * gpsEcc s t) • gpsUnitAxis s t} := rfl

private theorem mk'_add_mem_direction (v : Eucl n) {d : Eucl n} {D : Submodule ℝ (Eucl n)}
    (hd : d ∈ D) : AffineSubspace.mk' (v + d) D = AffineSubspace.mk' v D := by
  ext x; rw [AffineSubspace.mem_mk', AffineSubspace.mem_mk', vsub_eq_sub, vsub_eq_sub]
  exact ⟨fun hx ↦ (show x - v = (x - (v + d)) + d by abel) ▸ D.add_mem hx hd,
    fun hx ↦ (show x - (v + d) = (x - v) - d by abel) ▸ D.sub_mem hx hd⟩

/-- Basis description of `solAffSubspace s t` via `gpsU s t` and an orthonormal basis of
`(satDirSubspace s)ᗮ`. -/
theorem solAffSubspace_eq_mk'_span_insert (s : Fin m → Eucl n) (t : Fin m → ℝ)
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) : solAffSubspace s t =
      AffineSubspace.mk' (gpsV s t)
        (Submodule.span ℝ (insert (gpsU s t) (Set.range fun j : Fin k ↦ (w j : Eucl n)))) := by
  rw [solAffSubspace_def, sup_span_gpsU_orthogonal_eq s t w]

/-- Basepoint expression `satAffSubspace s = gpsV s t +ᵥ satDirSubspace s`. -/
theorem satAffSubspace_eq_mk'_gpsV {s : Fin m → Eucl n} (t : Fin m → ℝ)
    (hm : 0 < m) (hs : AffineIndependent ℝ s) :
    satAffSubspace s = AffineSubspace.mk' (gpsV s t) (satDirSubspace s) := by
  ext x; change x ∈ satAffSubspace s ↔ x ∈ AffineSubspace.mk' (gpsV s t) (satDirSubspace s)
  rw [AffineSubspace.mem_mk', vsub_eq_sub, mem_satAffSubspace_iff_sub_mem ⟨0, hm⟩]
  have hv0 := (mem_satAffSubspace_iff_sub_mem ⟨0, hm⟩).mp (gpsV_mem_satAffSubspace (t := t) hm hs)
  exact ⟨fun hx ↦ by simpa [sub_sub_sub_cancel_right] using (satDirSubspace s).sub_mem hx hv0,
    fun hx ↦ by simpa [sub_add_sub_cancel] using (satDirSubspace s).add_mem hx hv0⟩

/-- Basis description of `satAffSubspace s` via `gpsU s t` and an orthonormal basis of
`satTransSubspace s t`. -/
theorem satAffSubspace_eq_mk'_span_insert {s : Fin m → Eucl n} (t : Fin m → ℝ)
    (w' : OrthonormalBasis (Fin l) ℝ ↥(satTransSubspace s t))
    (hm : 0 < m) (hs : AffineIndependent ℝ s) : satAffSubspace s = AffineSubspace.mk' (gpsV s t)
      (Submodule.span ℝ (insert (gpsU s t) (Set.range fun i : Fin l ↦ (w' i : Eucl n)))) := by
  rw [satAffSubspace_eq_mk'_gpsV t hm hs, span_insert_gpsU_satTrans_eq_satDirSubspace w' hm hs]

section
variable {s : Fin m → Eucl n} {t : Fin m → ℝ}

private theorem gpsU_mem_orth_orth (hm : 0 < m) (hs : AffineIndependent ℝ s) :
    gpsU s t ∈ ((satDirSubspace s)ᗮ)ᗮ := by
  rw [Submodule.orthogonal_orthogonal]; exact gpsU_mem_satDirSubspace hm hs
private theorem gpsUnitAxis_mem_orth_orth (hm : 0 < m) (hs : AffineIndependent ℝ s) :
    gpsUnitAxis s t ∈ ((satDirSubspace s)ᗮ)ᗮ :=
  ((satDirSubspace s)ᗮ)ᗮ.smul_mem _ (gpsU_mem_orth_orth hm hs)
private theorem norm_solOpeningDir (he : gpsEcc s t = 1) : ‖solOpeningDir s t‖ = 1 := by
  rw [solOpeningDir_def]; split_ifs <;> simp [← gpsEcc_def, he]
private theorem norm_satOpeningDir (he : gpsEcc s t = 1) : ‖satOpeningDir s t‖ = 1 := by
  rw [satOpeningDir_def]; split_ifs <;> simp [← gpsEcc_def, he]
private theorem solOpeningDir_mem_orth_orth (hm : 0 < m) (hs : AffineIndependent ℝ s) :
    solOpeningDir s t ∈ ((satDirSubspace s)ᗮ)ᗮ := by
  rw [solOpeningDir_def]; split_ifs
  exacts [((satDirSubspace s)ᗮ)ᗮ.neg_mem (gpsU_mem_orth_orth hm hs), gpsU_mem_orth_orth hm hs]
private theorem satOpeningDir_mem_satTrans_orth (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    satOpeningDir s t ∈ (satTransSubspace s t)ᗮ := by
  rw [satOpeningDir_def]; split_ifs
  exacts [gpsU_mem_satTransSubspace_orthogonal s t,
    (satTransSubspace s t)ᗮ.neg_mem (gpsU_mem_satTransSubspace_orthogonal s t)]
private theorem span_neg_singleton (u : Eucl n) : Submodule.span ℝ {-u} = Submodule.span ℝ {u} := by
  ext x; simp only [Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨-c, by rw [← hc]; module⟩, fun ⟨c, hc⟩ ↦ ⟨-c, by rw [← hc]; module⟩⟩
private theorem span_solOpeningDir (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    Submodule.span ℝ {solOpeningDir s t} = Submodule.span ℝ {gpsU s t} := by
  rw [solOpeningDir_def]; split_ifs; exacts [span_neg_singleton _, rfl]
private theorem span_satOpeningDir (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    Submodule.span ℝ {satOpeningDir s t} = Submodule.span ℝ {gpsU s t} := by
  rw [satOpeningDir_def]; split_ifs; exacts [rfl, span_neg_singleton _]

/-- Strict positivity of `solMajorSemiaxis s t` when `gpsEcc s t ≠ 1` and `gpsSqSolSet s t` is
nontrivial. -/
theorem solMajorSemiaxis_pos (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial) (he : gpsEcc s t ≠ 1) :
    0 < solMajorSemiaxis s t := mul_pos (gpsEcc_pos_of_exists_ne hm hs ht)
  (Real.sqrt_pos.mpr (gpsRho_div_gpsEcc_sq_sub_one_pos hm hs ht hX he))

/-- Strict positivity of `satMajorSemiaxis s t` when `gpsEcc s t ≠ 1` and `gpsSqSolSet s t` is
nontrivial. -/
theorem satMajorSemiaxis_pos (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial) (he : gpsEcc s t ≠ 1) :
    0 < satMajorSemiaxis s t := Real.sqrt_pos.mpr (gpsRho_div_gpsEcc_sq_sub_one_pos hm hs ht hX he)

/-- Strict positivity of the common minor semiaxis `quadMinorSemiaxis s t` when `gpsEcc s t ≠ 1`
and `gpsSqSolSet s t` is nontrivial. -/
theorem quadMinorSemiaxis_pos (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial) (he : gpsEcc s t ≠ 1) :
    0 < quadMinorSemiaxis s t := by
  rw [quadMinorSemiaxis_def, Real.sqrt_pos, abs_pos]; intro h0
  have hsg := sign_gpsEcc_sq_sub_one_eq_sign_gpsRho hm hs ht hX he
  rw [h0, Real.sign_zero, Real.sign_eq_zero_iff] at hsg; exact gpsEcc_sq_sub_one_ne_zero he hsg

/-- Strict prolateness `quadMinorSemiaxis s t < solMajorSemiaxis s t` in the `1 < gpsEcc s t`
regime. -/
theorem quadMinorSemiaxis_lt_solMajorSemiaxis (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (hX : (gpsSqSolSet s t).Nontrivial) (he : 1 < gpsEcc s t) :
    quadMinorSemiaxis s t < solMajorSemiaxis s t := by
  have hρ := gpsRho_pos_of_one_lt_gpsEcc hm hs hX he; have he2 := gpsEcc_sq_sub_one_pos he
  rw [quadMinorSemiaxis_def, solMajorSemiaxis_def, abs_of_pos hρ,
    show gpsEcc s t * Real.sqrt (gpsRho s t / (gpsEcc s t ^ 2 - 1)) =
      Real.sqrt (gpsEcc s t ^ 2 * (gpsRho s t / (gpsEcc s t ^ 2 - 1))) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (lt_trans zero_lt_one he).le]]
  exact Real.sqrt_lt_sqrt hρ.le (by rw [mul_div_assoc', lt_div_iff₀ he2]; nlinarith)

/-- Strict prolateness `quadMinorSemiaxis s t < satMajorSemiaxis s t` in the `gpsEcc s t < 1`
regime. -/
theorem quadMinorSemiaxis_lt_satMajorSemiaxis (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (he : gpsEcc s t < 1) :
    quadMinorSemiaxis s t < satMajorSemiaxis s t := by
  have hρ := gpsRho_neg_of_gpsEcc_lt_one hm hs ht he; have h1e2 := one_sub_gpsEcc_sq_pos he
  rw [quadMinorSemiaxis_def, satMajorSemiaxis_def, abs_of_neg hρ,
    show gpsRho s t / (gpsEcc s t ^ 2 - 1) = (-gpsRho s t) / (1 - gpsEcc s t ^ 2) by
      field_simp [gpsEcc_sq_sub_one_ne_zero (ne_of_lt he), h1e2.ne']; ring]
  refine Real.sqrt_lt_sqrt (neg_pos.mpr hρ).le ?_
  rw [lt_div_iff₀ h1e2]; nlinarith [sq_pos_of_pos (gpsEcc_pos_of_exists_ne hm hs ht)]

/-- Strict positivity of `solSemilatusRectum s t` in the non-collinear nontrivial regime. -/
theorem solSemilatusRectum_pos (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) : 0 < solSemilatusRectum s t := by
  rw [solSemilatusRectum_def]; split_ifs with he
  · exact abs_pos.mpr (inner_gpsU_gpsV_sub_gpsAlpha_ne_zero_of_gpsEcc_eq_one hm hs hX he hnc)
  · exact mul_pos (inv_pos.mpr (gpsEcc_pos_of_exists_ne hm hs ht))
      (Real.sqrt_pos.mpr (gpsRho_mul_gpsEcc_sq_sub_one_pos hm hs ht hX he))

/-- Strict positivity of `satSemilatusRectum s t` in the non-collinear nontrivial regime. -/
theorem satSemilatusRectum_pos (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) : 0 < satSemilatusRectum s t := by
  rw [satSemilatusRectum_def]; split_ifs with he
  · exact abs_pos.mpr (inner_gpsU_gpsV_sub_gpsAlpha_ne_zero_of_gpsEcc_eq_one hm hs hX he hnc)
  · exact Real.sqrt_pos.mpr (gpsRho_mul_gpsEcc_sq_sub_one_pos hm hs ht hX he)

/-- Expression of `solVertices s t` as `gpsCenter s t ± solMajorSemiaxis s t • gpsUnitAxis s t`
when `gpsEcc s t ≠ 1` and `gpsU s t ≠ 0`. -/
theorem solVertices_eq_pm_majorSemiaxis (he : gpsEcc s t ≠ 1) (hu : gpsU s t ≠ 0) :
    solVertices s t = {gpsCenter s t + solMajorSemiaxis s t • gpsUnitAxis s t,
      gpsCenter s t - solMajorSemiaxis s t • gpsUnitAxis s t} := by
  rw [solVertices_def, ite_eq_right he, show Real.sqrt (gpsRho s t / (gpsEcc s t ^ 2 - 1)) •
    gpsU s t = solMajorSemiaxis s t • gpsUnitAxis s t by
    rw [solMajorSemiaxis_def, mul_smul, smul_comm, gpsEcc_smul_gpsUnitAxis hu]]

/-- Expression of `satVertices s t` as `gpsCenter s t ± satMajorSemiaxis s t • gpsUnitAxis s t`
when `gpsEcc s t ≠ 1`. -/
theorem satVertices_eq_pm_majorSemiaxis (he : gpsEcc s t ≠ 1) : satVertices s t =
    {gpsCenter s t + satMajorSemiaxis s t • gpsUnitAxis s t,
     gpsCenter s t - satMajorSemiaxis s t • gpsUnitAxis s t} := by
  rw [satVertices_def, ite_eq_right he, show ((gpsEcc s t)⁻¹ *
    Real.sqrt (gpsRho s t / (gpsEcc s t ^ 2 - 1))) • gpsU s t =
    satMajorSemiaxis s t • gpsUnitAxis s t by
    rw [satMajorSemiaxis_def, mul_comm, mul_smul, gpsUnitAxis_def]]

private theorem set_flip_sub (c u : Eucl n) (W : Submodule ℝ (Eucl n)) (a ρ : ℝ) :
    {x : Eucl n | ∃ ξ : ℝ, ∃ w ∈ W, x = c + ξ • u + w ∧ ‖w‖ ^ 2 + a * ξ ^ 2 = ρ} =
      {x : Eucl n | ∃ ξ : ℝ, ∃ w ∈ W, x = c + ξ • u + w ∧ (-a) * ξ ^ 2 - ‖w‖ ^ 2 = -ρ} := by
  ext x; refine exists_congr fun ξ ↦ exists_congr fun w ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
private theorem set_sub_flip (c u : Eucl n) (W : Submodule ℝ (Eucl n)) (a ρ : ℝ) :
    {x : Eucl n | ∃ ξ : ℝ, ∃ w ∈ W, x = c + ξ • u + w ∧ a * ξ ^ 2 - ‖w‖ ^ 2 = ρ} =
      {x : Eucl n | ∃ ξ : ℝ, ∃ w ∈ W, x = c + ξ • u + w ∧ ‖w‖ ^ 2 + (-a) * ξ ^ 2 = -ρ} := by
  ext x; refine exists_congr fun ξ ↦ exists_congr fun w ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private theorem solQuadric_eq_axis_decomp (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (hu : gpsU s t ≠ 0) (he : gpsEcc s t ≠ 1) :
    solQuadric s t = {x : Eucl n | ∃ ξ : ℝ, ∃ w ∈ (satDirSubspace s)ᗮ,
      x = gpsCenter s t + ξ • gpsUnitAxis s t + w ∧
        ‖w‖ ^ 2 + ((gpsEcc s t ^ 2 - 1) / gpsEcc s t ^ 2) * ξ ^ 2 = gpsRho s t} := by
  have he0 : gpsEcc s t ≠ 0 := by rw [gpsEcc_def]; exact norm_ne_zero_iff.mpr hu
  ext x; rw [mem_solQuadric_iff, gpsSqSolSet_eq_orth hm hs]; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, y, hy, hx, hg⟩
    refine ⟨gpsEcc s t * (b + gpsMu s t), y, hy, ?_, ?_⟩
    · rw [hx, gpsCenter_def, gpsUnitAxis_def, smul_smul,
        show gpsEcc s t * (b + gpsMu s t) * (gpsEcc s t)⁻¹ = b + gpsMu s t by field_simp [he0]]
      module
    · have hg0 : ‖y‖ ^ 2 + gpsG0 s t b = 0 := by rw [gpsG0_def]; linarith [hg]
      rw [gpsG0_eq_alg_normalForm he] at hg0
      have hsq : ((gpsEcc s t ^ 2 - 1) / gpsEcc s t ^ 2) * (gpsEcc s t * (b + gpsMu s t)) ^ 2 =
          (gpsEcc s t ^ 2 - 1) * (b + gpsMu s t) ^ 2 := by field_simp [he0]
      linarith
  · rintro ⟨ξ, y, hy, hx, hquad⟩
    refine ⟨ξ / gpsEcc s t - gpsMu s t, y, hy,
      by rw [hx, gpsCenter_def, gpsUnitAxis_def, smul_smul]; module, ?_⟩
    have hg0 := gpsG0_eq_alg_normalForm (s := s) (t := t) he (ξ / gpsEcc s t - gpsMu s t)
    rw [sub_add_cancel, gpsG0_def, show (gpsEcc s t ^ 2 - 1) * (ξ / gpsEcc s t) ^ 2 =
      ((gpsEcc s t ^ 2 - 1) / gpsEcc s t ^ 2) * ξ ^ 2 by field_simp [he0]] at hg0; linarith

private theorem satQuadric_eq_axis_decomp (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (hX : (gpsSqSolSet s t).Nontrivial) (hu : gpsU s t ≠ 0) (he : gpsEcc s t ≠ 1) :
    satQuadric s t = {x : Eucl n | ∃ ξ : ℝ, ∃ w ∈ satTransSubspace s t,
      x = gpsCenter s t + ξ • gpsUnitAxis s t + w ∧
        (gpsEcc s t ^ 2 - 1) * ξ ^ 2 - ‖w‖ ^ 2 = gpsRho s t} := by
  have he0 : gpsEcc s t ≠ 0 := by rw [gpsEcc_def]; exact norm_ne_zero_iff.mpr hu
  ext s'; rw [satQuadric_eq_of_nontrivial hm hs hX]
  change (s' ∈ satAffSubspace s ∧ tildeH s t s' = 0) ↔ _
  rw [mem_satAffSubspace_iff_exists_satTrans (t := t) hm hs]; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨z₀, w', hw', rfl⟩, hh⟩; rw [tildeH_eq_alg_normalForm_of_mem he z₀ hw'] at hh
    refine ⟨gpsEcc s t * (z₀ + gpsMu s t), w', hw', ?_, ?_⟩
    · rw [gpsCenter_def, gpsUnitAxis_def, smul_smul,
        show gpsEcc s t * (z₀ + gpsMu s t) * (gpsEcc s t)⁻¹ = z₀ + gpsMu s t by field_simp [he0]]
      module
    · have hsq : (gpsEcc s t ^ 2 - 1) * (gpsEcc s t * (z₀ + gpsMu s t)) ^ 2 =
          gpsEcc s t ^ 2 * (gpsEcc s t ^ 2 - 1) * (z₀ + gpsMu s t) ^ 2 := by ring
      linarith
  · rintro ⟨ξ, w', hw', hs', hquad⟩
    have hs'' : s' = gpsV s t + (ξ / gpsEcc s t - gpsMu s t) • gpsU s t + w' := by
      rw [hs', gpsCenter_def, gpsUnitAxis_def, smul_smul]; module
    refine ⟨⟨ξ / gpsEcc s t - gpsMu s t, w', hw', hs''⟩, ?_⟩
    rw [hs'', tildeH_eq_alg_normalForm_of_mem he _ hw', sub_add_cancel]
    have hsq : gpsEcc s t ^ 2 * (gpsEcc s t ^ 2 - 1) * (ξ / gpsEcc s t) ^ 2 =
        (gpsEcc s t ^ 2 - 1) * ξ ^ 2 := by field_simp [he0]
    linarith

/-- When `1 < gpsEcc s t` and `gpsSqSolSet s t` is nontrivial, `solQuadric s t` is a prolate
spheroid centered at `gpsCenter s t` along `gpsUnitAxis s t` with transverse subspace
`(satDirSubspace s)ᗮ` and semiaxes `(solMajorSemiaxis s t, quadMinorSemiaxis s t)`. -/
theorem solQuadric_eq_prolateSpheroid (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (hX : (gpsSqSolSet s t).Nontrivial) (he : 1 < gpsEcc s t) :
    solQuadric s t = prolateSpheroid (gpsCenter s t) (gpsUnitAxis s t) (satDirSubspace s)ᗮ
      (solMajorSemiaxis s t) (quadMinorSemiaxis s t) := by
  have he_pos := lt_trans zero_lt_one he
  have hu : gpsU s t ≠ 0 := norm_pos_iff.mp (by rw [← gpsEcc_def]; exact he_pos)
  have hρ := gpsRho_pos_of_one_lt_gpsEcc hm hs hX he
  rw [solQuadric_eq_axis_decomp hm hs hu (ne_of_gt he), quadric_eq_prolateSpheroid _ _ _
      (div_pos (gpsEcc_sq_sub_one_pos he) (sq_pos_of_pos he_pos)) hρ,
    solMajorSemiaxis_def, quadMinorSemiaxis_def, abs_of_pos hρ,
    show gpsRho s t / ((gpsEcc s t ^ 2 - 1) / gpsEcc s t ^ 2) =
      gpsEcc s t ^ 2 * (gpsRho s t / (gpsEcc s t ^ 2 - 1)) by
      field_simp [he_pos.ne', (gpsEcc_sq_sub_one_pos he).ne'],
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq he_pos.le]

/-- When `1 < gpsEcc s t` and `gpsSqSolSet s t` is nontrivial, `satQuadric s t` is a two-sheeted
hyperboloid of revolution centered at `gpsCenter s t` along `gpsUnitAxis s t` with transverse
subspace `satTransSubspace s t` and semiaxes `(satMajorSemiaxis s t, quadMinorSemiaxis s t)`. -/
theorem satQuadric_eq_twoSheetHyperboloid (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (hX : (gpsSqSolSet s t).Nontrivial) (he : 1 < gpsEcc s t) :
    satQuadric s t = twoSheetHyperboloid (gpsCenter s t) (gpsUnitAxis s t)
      (satTransSubspace s t) (satMajorSemiaxis s t) (quadMinorSemiaxis s t) := by
  have hu : gpsU s t ≠ 0 := norm_pos_iff.mp (by rw [← gpsEcc_def]; exact lt_trans zero_lt_one he)
  have hρ := gpsRho_pos_of_one_lt_gpsEcc hm hs hX he
  rw [satQuadric_eq_axis_decomp hm hs hX hu (ne_of_gt he),
    quadric_eq_twoSheetHyperboloid _ _ _ (gpsEcc_sq_sub_one_pos he) hρ,
    ← satMajorSemiaxis_def, quadMinorSemiaxis_def, abs_of_pos hρ]

/-- When `gpsEcc s t < 1` and pseudoranges are not all equal, `solQuadric s t` is a two-sheeted
hyperboloid of revolution centered at `gpsCenter s t` along `gpsUnitAxis s t` with transverse
subspace `(satDirSubspace s)ᗮ` and semiaxes `(solMajorSemiaxis s t, quadMinorSemiaxis s t)`. -/
theorem solQuadric_eq_twoSheetHyperboloid (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (he : gpsEcc s t < 1) :
    solQuadric s t = twoSheetHyperboloid (gpsCenter s t) (gpsUnitAxis s t) (satDirSubspace s)ᗮ
      (solMajorSemiaxis s t) (quadMinorSemiaxis s t) := by
  have he_pos := gpsEcc_pos_of_exists_ne hm hs ht
  have hne1 := ne_of_lt he; have hρ := gpsRho_neg_of_gpsEcc_lt_one hm hs ht he
  rw [solQuadric_eq_axis_decomp hm hs (gpsU_ne_zero_of_exists_ne hm hs ht) hne1, set_flip_sub,
    show -((gpsEcc s t ^ 2 - 1) / gpsEcc s t ^ 2) = (1 - gpsEcc s t ^ 2) / gpsEcc s t ^ 2 by ring,
    quadric_eq_twoSheetHyperboloid _ _ _ (div_pos (one_sub_gpsEcc_sq_pos he)
      (sq_pos_of_pos he_pos)) (neg_pos.mpr hρ),
    solMajorSemiaxis_def, quadMinorSemiaxis_def, abs_of_neg hρ,
    show -gpsRho s t / ((1 - gpsEcc s t ^ 2) / gpsEcc s t ^ 2) =
      gpsEcc s t ^ 2 * (gpsRho s t / (gpsEcc s t ^ 2 - 1)) by
      field_simp [he_pos.ne', gpsEcc_sq_sub_one_ne_zero hne1,
        (one_sub_gpsEcc_sq_pos he).ne']; ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq he_pos.le]

/-- When `gpsEcc s t < 1`, pseudoranges are not all equal, and `gpsSqSolSet s t` is nontrivial,
`satQuadric s t` is a prolate spheroid centered at `gpsCenter s t` along `gpsUnitAxis s t` with
transverse subspace `satTransSubspace s t` and semiaxes
`(satMajorSemiaxis s t, quadMinorSemiaxis s t)`. -/
theorem satQuadric_eq_prolateSpheroid (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial) (he : gpsEcc s t < 1) :
    satQuadric s t = prolateSpheroid (gpsCenter s t) (gpsUnitAxis s t) (satTransSubspace s t)
      (satMajorSemiaxis s t) (quadMinorSemiaxis s t) := by
  have hne1 := ne_of_lt he; have hρ := gpsRho_neg_of_gpsEcc_lt_one hm hs ht he
  rw [satQuadric_eq_axis_decomp hm hs hX (gpsU_ne_zero_of_exists_ne hm hs ht) hne1, set_sub_flip,
    show -(gpsEcc s t ^ 2 - 1) = 1 - gpsEcc s t ^ 2 by ring,
    quadric_eq_prolateSpheroid _ _ _ (one_sub_gpsEcc_sq_pos he) (neg_pos.mpr hρ),
    satMajorSemiaxis_def, quadMinorSemiaxis_def, abs_of_neg hρ,
    show -gpsRho s t / (1 - gpsEcc s t ^ 2) = gpsRho s t / (gpsEcc s t ^ 2 - 1) by
      field_simp [gpsEcc_sq_sub_one_ne_zero hne1, (one_sub_gpsEcc_sq_pos he).ne']; ring]

/-- In the non-collinear unit-eccentricity regime (`gpsEcc s t = 1`, `gpsSqSolSet s t` nontrivial),
`solQuadric s t` is a paraboloid of revolution with vertex `gpsV s t + gpsLambda1 s t • gpsU s t`,
opening direction `solOpeningDir s t`, transverse subspace `(satDirSubspace s)ᗮ`, and semilatus
rectum `solSemilatusRectum s t`. -/
theorem solQuadric_eq_paraboloidRev (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (hX : (gpsSqSolSet s t).Nontrivial) (he : gpsEcc s t = 1) (hnc : 2 < m ∨ ∀ h2 : m = 2,
      |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
        ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) :
    solQuadric s t = paraboloidRev (gpsV s t + gpsLambda1 s t • gpsU s t) (solOpeningDir s t)
      (satDirSubspace s)ᗮ (solSemilatusRectum s t) := by
  have hδ := inner_gpsU_gpsV_sub_gpsAlpha_ne_zero_of_gpsEcc_eq_one hm hs hX he hnc
  set δ := inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t
  have heq : solQuadric s t = {x : Eucl n | ∃ y₀ : ℝ, ∃ w ∈ (satDirSubspace s)ᗮ,
      x = (gpsV s t + gpsLambda1 s t • gpsU s t) + y₀ • gpsU s t + w ∧
        ‖w‖ ^ 2 + 2 * δ * y₀ = 0} := by
    ext x; rw [mem_solQuadric_iff, gpsSqSolSet_eq_orth hm hs]; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨b, y, hy, hx, hg⟩
      refine ⟨b - gpsLambda1 s t, y, hy, by rw [hx, sub_smul]; module, ?_⟩
      have hg0 : ‖y‖ ^ 2 + gpsG0 s t b = 0 := by rw [gpsG0_def]; linarith [hg]
      rw [← gpsG_zero (k := 0), gpsG_eq_paraboloidForm he hδ] at hg0; simpa [δ] using hg0
    · rintro ⟨y₀, y, hy, hx, hpar⟩
      refine ⟨y₀ + gpsLambda1 s t, y, hy, by rw [hx, add_smul]; module, ?_⟩
      have hg0 := gpsG_eq_paraboloidForm (k := 0) he hδ (y₀ + gpsLambda1 s t) 0
      rw [gpsG_zero, gpsG0_def] at hg0
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, add_sub_cancel_right] at hg0
      linarith [hg0, hpar]
  rw [heq, quadric_eq_paraboloidRev _ _ _ hδ, solOpeningDir_def, solSemilatusRectum_def,
    ite_eq_left he]

/-- In the non-collinear unit-eccentricity regime (`gpsEcc s t = 1`, `gpsSqSolSet s t` nontrivial),
`satQuadric s t` is a paraboloid of revolution with vertex `gpsV s t + gpsLambda2 s t • gpsU s t`,
opening direction `satOpeningDir s t`, transverse subspace `satTransSubspace s t`, and semilatus
rectum `satSemilatusRectum s t`. -/
theorem satQuadric_eq_paraboloidRev (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (hX : (gpsSqSolSet s t).Nontrivial) (he : gpsEcc s t = 1) (hnc : 2 < m ∨ ∀ h2 : m = 2,
      |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
        ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) :
    satQuadric s t = paraboloidRev (gpsV s t + gpsLambda2 s t • gpsU s t) (satOpeningDir s t)
      (satTransSubspace s t) (satSemilatusRectum s t) := by
  have hδ := inner_gpsU_gpsV_sub_gpsAlpha_ne_zero_of_gpsEcc_eq_one hm hs hX he hnc
  set δ := inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t
  have heq : satQuadric s t = {x : Eucl n | ∃ y₀ : ℝ, ∃ w' ∈ satTransSubspace s t,
      x = (gpsV s t + gpsLambda2 s t • gpsU s t) + y₀ • gpsU s t + w' ∧
        ‖w'‖ ^ 2 + 2 * (-δ) * y₀ = 0} := by
    ext s'; rw [satQuadric_eq_of_nontrivial hm hs hX]
    change (s' ∈ satAffSubspace s ∧ tildeH s t s' = 0) ↔ _
    rw [mem_satAffSubspace_iff_exists_satTrans (t := t) hm hs]; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨z₀, w', hw', rfl⟩, hh⟩; rw [tildeH_eq_paraboloidForm_of_mem he hδ z₀ hw'] at hh
      refine ⟨z₀ - gpsLambda2 s t, w', hw', by rw [sub_smul]; module, by linarith⟩
    · rintro ⟨y₀, w', hw', hs', hpar⟩
      have hs'' : s' = gpsV s t + (y₀ + gpsLambda2 s t) • gpsU s t + w' := by
        rw [hs', add_smul]; module
      refine ⟨⟨y₀ + gpsLambda2 s t, w', hw', hs''⟩, ?_⟩
      rw [hs'', tildeH_eq_paraboloidForm_of_mem he hδ _ hw', add_sub_cancel_right]; linarith
  rw [heq, quadric_eq_paraboloidRev _ _ _ (neg_ne_zero.mpr hδ), satOpeningDir_def,
    satSemilatusRectum_def, ite_eq_left he, abs_neg]
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  · rw [ite_eq_left (neg_pos.mpr hneg), ite_eq_right (not_lt.mpr hneg.le)]
  · rw [ite_eq_right (not_lt.mpr (neg_lt_zero.mpr hpos).le), ite_eq_left hpos]

private theorem sat_ratio_sq_pos (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (hX : (gpsSqSolSet s t).Nontrivial) (he : 1 < gpsEcc s t) :
    (quadMinorSemiaxis s t / satMajorSemiaxis s t) ^ 2 = gpsEcc s t ^ 2 - 1 := by
  have hρ := gpsRho_pos_of_one_lt_gpsEcc hm hs hX he
  rw [quadMinorSemiaxis_def, satMajorSemiaxis_def, abs_of_pos hρ, div_pow,
    Real.sq_sqrt hρ.le, Real.sq_sqrt (div_pos hρ (gpsEcc_sq_sub_one_pos he)).le,
    div_div_eq_mul_div, mul_div_cancel_left₀ _ hρ.ne']
private theorem sat_ratio_sq_neg (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (he : gpsEcc s t < 1) :
    (quadMinorSemiaxis s t / satMajorSemiaxis s t) ^ 2 = 1 - gpsEcc s t ^ 2 := by
  have hρ := gpsRho_neg_of_gpsEcc_lt_one hm hs ht he
  have he2 := gpsEcc_sq_sub_one_ne_zero (ne_of_lt he); have h1e2 := one_sub_gpsEcc_sq_pos he
  have hdiv : 0 ≤ gpsRho s t / (gpsEcc s t ^ 2 - 1) := by
    rw [show gpsRho s t / (gpsEcc s t ^ 2 - 1) = (-gpsRho s t) / (1 - gpsEcc s t ^ 2) by
      field_simp [he2, h1e2.ne']; ring]; exact (div_pos (neg_pos.mpr hρ) h1e2).le
  rw [quadMinorSemiaxis_def, satMajorSemiaxis_def, abs_of_neg hρ, div_pow,
    Real.sq_sqrt (neg_pos.mpr hρ).le, Real.sq_sqrt hdiv]; field_simp [hρ.ne, he2]; ring

/-- When `1 < gpsEcc s t`, the eccentricity of the prolate spheroid `solQuadric s t` equals
`(gpsEcc s t)⁻¹`. -/
theorem spheroidEcc_sol_eq (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (hX : (gpsSqSolSet s t).Nontrivial) (he : 1 < gpsEcc s t) :
    spheroidEcc (solMajorSemiaxis s t) (quadMinorSemiaxis s t) = (gpsEcc s t)⁻¹ := by
  have he_pos := lt_trans zero_lt_one he
  rw [spheroidEcc_def, show quadMinorSemiaxis s t / solMajorSemiaxis s t =
    (quadMinorSemiaxis s t / satMajorSemiaxis s t) / gpsEcc s t by
      rw [solMajorSemiaxis_def, satMajorSemiaxis_def]; ring,
    div_pow, sat_ratio_sq_pos hm hs hX he, show 1 - (gpsEcc s t ^ 2 - 1) / gpsEcc s t ^ 2 =
      ((gpsEcc s t)⁻¹) ^ 2 by field_simp [he_pos.ne']; ring,
    Real.sqrt_sq (inv_nonneg.mpr he_pos.le)]

/-- When `1 < gpsEcc s t`, the eccentricity of the two-sheeted hyperboloid `satQuadric s t` equals
`gpsEcc s t`. -/
theorem hyperboloidEcc_sat_eq (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (hX : (gpsSqSolSet s t).Nontrivial) (he : 1 < gpsEcc s t) :
    hyperboloidEcc (satMajorSemiaxis s t) (quadMinorSemiaxis s t) = gpsEcc s t := by
  have h0 : 0 ≤ gpsEcc s t := norm_nonneg _
  rw [hyperboloidEcc_def, sat_ratio_sq_pos hm hs hX he,
    show 1 + (gpsEcc s t ^ 2 - 1) = gpsEcc s t ^ 2 by ring, Real.sqrt_sq h0]

/-- When `gpsEcc s t < 1`, the eccentricity of the two-sheeted hyperboloid `solQuadric s t` equals
`(gpsEcc s t)⁻¹`. -/
theorem hyperboloidEcc_sol_eq (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (he : gpsEcc s t < 1) :
    hyperboloidEcc (solMajorSemiaxis s t) (quadMinorSemiaxis s t) = (gpsEcc s t)⁻¹ := by
  have he_pos := gpsEcc_pos_of_exists_ne hm hs ht
  rw [hyperboloidEcc_def, show quadMinorSemiaxis s t / solMajorSemiaxis s t =
    (quadMinorSemiaxis s t / satMajorSemiaxis s t) / gpsEcc s t by
      rw [solMajorSemiaxis_def, satMajorSemiaxis_def]; ring,
    div_pow, sat_ratio_sq_neg hm hs ht he, show 1 + (1 - gpsEcc s t ^ 2) / gpsEcc s t ^ 2 =
      ((gpsEcc s t)⁻¹) ^ 2 by field_simp [he_pos.ne']; ring,
    Real.sqrt_sq (inv_nonneg.mpr he_pos.le)]

/-- When `gpsEcc s t < 1`, the eccentricity of the prolate spheroid `satQuadric s t` equals
`gpsEcc s t`. -/
theorem spheroidEcc_sat_eq (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (he : gpsEcc s t < 1) :
    spheroidEcc (satMajorSemiaxis s t) (quadMinorSemiaxis s t) = gpsEcc s t := by
  have h0 : 0 ≤ gpsEcc s t := norm_nonneg _
  rw [spheroidEcc_def, sat_ratio_sq_neg hm hs ht he,
    show 1 - (1 - gpsEcc s t ^ 2) = gpsEcc s t ^ 2 by ring, Real.sqrt_sq h0]

private theorem abs_gpsRho_eq_mul_sqrt (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial) (he : gpsEcc s t ≠ 1) :
    |gpsRho s t| = Real.sqrt (gpsRho s t / (gpsEcc s t ^ 2 - 1)) *
      Real.sqrt (gpsRho s t * (gpsEcc s t ^ 2 - 1)) := by
  rw [← Real.sqrt_mul (gpsRho_div_gpsEcc_sq_sub_one_pos hm hs ht hX he).le,
    show gpsRho s t / (gpsEcc s t ^ 2 - 1) * (gpsRho s t * (gpsEcc s t ^ 2 - 1)) =
      gpsRho s t ^ 2 by field_simp [gpsEcc_sq_sub_one_ne_zero he], Real.sqrt_sq_eq_abs]

/-- Relation `b² / a = solSemilatusRectum s t` for the semiaxes of `solQuadric s t` when
`gpsEcc s t ≠ 1`. -/
theorem solMinorSq_div_solMajor (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial) (he : gpsEcc s t ≠ 1) :
    quadMinorSemiaxis s t ^ 2 / solMajorSemiaxis s t = solSemilatusRectum s t := by
  have he_pos := gpsEcc_pos_of_exists_ne hm hs ht
  have hsq_pos := Real.sqrt_pos.mpr (gpsRho_div_gpsEcc_sq_sub_one_pos hm hs ht hX he)
  rw [quadMinorSemiaxis_def, solMajorSemiaxis_def, solSemilatusRectum_def, ite_eq_right he,
    Real.sq_sqrt (abs_nonneg _), abs_gpsRho_eq_mul_sqrt hm hs ht hX he]
  field_simp [he_pos.ne', hsq_pos.ne']

/-- Relation `b² / a = satSemilatusRectum s t` for the semiaxes of `satQuadric s t` when
`gpsEcc s t ≠ 1`. -/
theorem satMinorSq_div_satMajor (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial) (he : gpsEcc s t ≠ 1) :
    quadMinorSemiaxis s t ^ 2 / satMajorSemiaxis s t = satSemilatusRectum s t := by
  have hsq_pos := Real.sqrt_pos.mpr (gpsRho_div_gpsEcc_sq_sub_one_pos hm hs ht hX he)
  rw [quadMinorSemiaxis_def, satMajorSemiaxis_def, satSemilatusRectum_def, ite_eq_right he,
    Real.sq_sqrt (abs_nonneg _), abs_gpsRho_eq_mul_sqrt hm hs ht hX he]; field_simp [hsq_pos.ne']

end

end QuadricIdentifications

/-! ## Main duality and classification results -/

section QuadricDualityClassification
variable {n m k l : ℕ} {s : Fin m → Eucl n} {t : Fin m → ℝ}

/-- Coordinate parameterization of `solQuadric s t` via `gpsG s t` and any orthonormal basis of
`(satDirSubspace s)ᗮ`. -/
theorem solQuadric_eq_param (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ)
    (hm : 0 < m) (hs : AffineIndependent ℝ s) : solQuadric s t =
      {x : Eucl n | ∃ y₀ : ℝ, ∃ y : Fin k → ℝ,
        x = gpsV s t + y₀ • gpsU s t + ∑ j : Fin k, y j • (w j : Eucl n) ∧ gpsG s t y₀ y = 0} := by
  ext x; rw [mem_solQuadric_iff, gpsSqSolSet_eq_of_orthonormalBasis w hm hs]; rfl

/-- Coordinate parameterization of `solQuadric s t` with respect to the canonical orthonormal basis
`gpsCanonicalOrthBasis hm hs` of `(satDirSubspace s)ᗮ`. -/
theorem solQuadric_eq_param_canonical (hm : 0 < m) (hs : AffineIndependent ℝ s) :
    solQuadric s t = {x : Eucl n | ∃ y₀ : ℝ, ∃ y : Fin (n + 1 - m) → ℝ,
      x = gpsV s t + y₀ • gpsU s t + ∑ j : Fin (n + 1 - m), y j •
        ((gpsCanonicalOrthBasis hm hs j : ↥(satDirSubspace s)ᗮ) : Eucl n) ∧
        gpsG s t y₀ y = 0} := solQuadric_eq_param (gpsCanonicalOrthBasis hm hs) hm hs

/-- Normal-form coordinate parameterization of `solQuadric s t` splitting on `gpsEcc s t = 1` vs
`gpsEcc s t ≠ 1`. -/
theorem solQuadric_eq_param_normalForm (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ)
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) :
    solQuadric s t = {x : Eucl n | ∃ y₀ : ℝ, ∃ y : Fin k → ℝ,
      x = gpsV s t + y₀ • gpsU s t + ∑ j : Fin k, y j • (w j : Eucl n) ∧
        if gpsEcc s t = 1 then (∑ j : Fin k, y j ^ 2) +
          2 * (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) * (y₀ - gpsLambda1 s t) = 0
        else (∑ j : Fin k, y j ^ 2) + Real.sign (gpsEcc s t ^ 2 - 1) *
          (Real.sqrt |gpsEcc s t ^ 2 - 1| * (y₀ + gpsMu s t)) ^ 2 - gpsRho s t = 0} := by
  rw [solQuadric_eq_param w hm hs]; ext x; simp only [Set.mem_ofPred_eq]
  refine exists_congr fun y₀ ↦ exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  split_ifs with he
  · rw [gpsG_eq_paraboloidForm he
      (inner_gpsU_gpsV_sub_gpsAlpha_ne_zero_of_gpsEcc_eq_one hm hs hX he hnc)]
  · rw [gpsG_eq_normalForm he]

/-- Coordinate parameterization of `satQuadric s t` via `gpsH s t` and any orthonormal basis of
`satTransSubspace s t`. -/
theorem satQuadric_eq_param (w' : OrthonormalBasis (Fin l) ℝ ↥(satTransSubspace s t))
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hX : (gpsSqSolSet s t).Nontrivial) :
    satQuadric s t = {x : Eucl n | ∃ z₀ : ℝ, ∃ z : Fin l → ℝ, x = gpsV s t + z₀ • gpsU s t +
      ∑ i : Fin l, z i • (w' i : Eucl n) ∧ gpsH s t z₀ z = 0} := by
  ext s'; rw [satQuadric_eq_of_nontrivial hm hs hX]
  change (s' ∈ satAffSubspace s ∧ tildeH s t s' = 0) ↔ _
  rw [mem_satAffSubspace_iff_exists_satTransBasis (t := t) w' hm hs]; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨z₀, z, rfl⟩, hh⟩
    exact ⟨z₀, z, rfl, by rwa [← tildeH_gpsV_add_smul_gpsU_add_sum w' z₀ z]⟩
  · rintro ⟨z₀, z, rfl, hh⟩
    exact ⟨⟨z₀, z, rfl⟩, by rw [tildeH_gpsV_add_smul_gpsU_add_sum w' z₀ z, hh]⟩

/-- Coordinate parameterization of `satQuadric s t` with respect to the canonical orthonormal basis
`satCanonicalTransBasis hm hs ht` of `satTransSubspace s t`. -/
theorem satQuadric_eq_param_canonical (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial) :
    satQuadric s t = {x : Eucl n | ∃ z₀ : ℝ, ∃ z : Fin (m - 2) → ℝ, x = gpsV s t + z₀ • gpsU s t +
      ∑ i : Fin (m - 2), z i • ((satCanonicalTransBasis hm hs ht i : ↥(satTransSubspace s t)) :
        Eucl n) ∧ gpsH s t z₀ z = 0} :=
  satQuadric_eq_param (satCanonicalTransBasis hm hs ht) hm hs hX

/-- Normal-form coordinate parameterization of `satQuadric s t` splitting on `gpsEcc s t = 1` vs
`gpsEcc s t ≠ 1`. -/
theorem satQuadric_eq_param_normalForm (w' : OrthonormalBasis (Fin l) ℝ ↥(satTransSubspace s t))
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) :
    satQuadric s t = {x : Eucl n | ∃ z₀ : ℝ, ∃ z : Fin l → ℝ,
      x = gpsV s t + z₀ • gpsU s t + ∑ i : Fin l, z i • (w' i : Eucl n) ∧
        if gpsEcc s t = 1 then (∑ i : Fin l, z i ^ 2) -
          2 * (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) * (z₀ - gpsLambda2 s t) = 0
        else (∑ i : Fin l, z i ^ 2) - Real.sign (gpsEcc s t ^ 2 - 1) *
          (gpsEcc s t * Real.sqrt |gpsEcc s t ^ 2 - 1| * (z₀ + gpsMu s t)) ^ 2 +
          gpsRho s t = 0} := by
  rw [satQuadric_eq_param w' hm hs hX]; ext x; simp only [Set.mem_ofPred_eq]
  refine exists_congr fun z₀ ↦ exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
  split_ifs with he
  · rw [gpsH_eq_paraboloidForm he
      (inner_gpsU_gpsV_sub_gpsAlpha_ne_zero_of_gpsEcc_eq_one hm hs hX he hnc)]
  · rw [gpsH_eq_normalForm he]

private theorem mk'_sup_shift (r : ℝ) {d : Eucl n} (D : Submodule ℝ (Eucl n))
    (hd : Submodule.span ℝ {d} = Submodule.span ℝ {gpsU s t}) :
    AffineSubspace.mk' (gpsV s t) (Submodule.span ℝ {gpsU s t} ⊔ D) =
      AffineSubspace.mk' (gpsV s t + r • gpsU s t) (Submodule.span ℝ {d} ⊔ D) := by
  rw [← hd]; refine (mk'_add_mem_direction (gpsV s t) (Submodule.mem_sup_left ?_)).symm
  rw [hd]; exact Submodule.smul_mem _ r (Submodule.subset_span rfl)
private theorem solAffSubspace_eq_mk'_shift (r : ℝ) {d : Eucl n}
    (hd : Submodule.span ℝ {d} = Submodule.span ℝ {gpsU s t}) : solAffSubspace s t =
      AffineSubspace.mk' (gpsV s t + r • gpsU s t) (Submodule.span ℝ {d} ⊔ (satDirSubspace s)ᗮ) :=
  (solAffSubspace_def s t).trans (mk'_sup_shift r _ hd)
private theorem satAffSubspace_eq_mk'_shift (hm : 0 < m) (hs : AffineIndependent ℝ s) (r : ℝ)
    {d : Eucl n} (hd : Submodule.span ℝ {d} = Submodule.span ℝ {gpsU s t}) : satAffSubspace s =
      AffineSubspace.mk' (gpsV s t + r • gpsU s t)
        (Submodule.span ℝ {d} ⊔ satTransSubspace s t) := by
  rw [satAffSubspace_eq_mk'_gpsV t hm hs, satDirSubspace_eq_span_gpsU_sup_satTransSubspace hm hs]
  exact mk'_sup_shift r _ hd
private theorem gpsSymmAxis_eq_mk'_shift (r : ℝ) {d : Eucl n}
    (hd : Submodule.span ℝ {d} = Submodule.span ℝ {gpsU s t}) :
    gpsSymmAxis s t = AffineSubspace.mk' (gpsV s t + r • gpsU s t) (Submodule.span ℝ {d}) := by
  simpa using (gpsSymmAxis_def s t).trans (by
    simpa [sup_bot_eq] using mk'_sup_shift (s := s) (t := t) r ⊥ hd)
private theorem mk'_center_eq_shift (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    gpsCenter s t = gpsV s t + (-gpsMu s t) • gpsU s t := by rw [gpsCenter_def]; module
private theorem nontrivial_orth_of_ecc_eq_one (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (hX : (gpsSqSolSet s t).Nontrivial) (he : gpsEcc s t = 1) (hnc : 2 < m ∨ ∀ h2 : m = 2,
      |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
        ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) : Nontrivial ↥(satDirSubspace s)ᗮ :=
  Module.finrank_pos_iff.mp (by
    rw [finrank_satDirSubspace_orthogonal hm hs]
    have := (three_le_and_le_of_gpsEcc_eq_one hm hs hX he hnc).2; omega)
private theorem nontrivial_trans_of_ecc_eq_one (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial) (he : gpsEcc s t = 1)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) : Nontrivial ↥(satTransSubspace s t) :=
  Module.finrank_pos_iff.mp (by
    rw [finrank_satTransSubspace hm hs ht]
    have := (three_le_and_le_of_gpsEcc_eq_one hm hs hX he hnc).1; omega)

/-- The affine hull of `solQuadric s t` equals `solAffSubspace s t` in the non-collinear
nontrivial regime with non-constant pseudoranges. -/
theorem affineSpan_solQuadric_eq (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) :
    affineSpan ℝ (solQuadric s t) = solAffSubspace s t := by
  have hu := gpsU_ne_zero_of_exists_ne hm hs ht
  rcases lt_trichotomy (gpsEcc s t) 1 with hlt | he | hgt
  · rw [solQuadric_eq_twoSheetHyperboloid hm hs ht hlt,
      affineSpan_twoSheetHyperboloid (solMajorSemiaxis_pos hm hs ht hX (ne_of_lt hlt))
        (quadMinorSemiaxis_pos hm hs ht hX (ne_of_lt hlt)), mk'_center_eq_shift]
    exact (solAffSubspace_eq_mk'_shift (-gpsMu s t) (span_gpsUnitAxis_eq_span_gpsU hu)).symm
  · rw [solQuadric_eq_paraboloidRev hm hs hX he hnc, affineSpan_paraboloidRev
      (solSemilatusRectum_pos hm hs ht hX hnc).ne' (nontrivial_orth_of_ecc_eq_one hm hs hX he hnc)]
    exact (solAffSubspace_eq_mk'_shift (gpsLambda1 s t) (span_solOpeningDir s t)).symm
  · rw [solQuadric_eq_prolateSpheroid hm hs hX hgt,
      affineSpan_prolateSpheroid (solMajorSemiaxis_pos hm hs ht hX (ne_of_gt hgt))
        (quadMinorSemiaxis_pos hm hs ht hX (ne_of_gt hgt)), mk'_center_eq_shift]
    exact (solAffSubspace_eq_mk'_shift (-gpsMu s t) (span_gpsUnitAxis_eq_span_gpsU hu)).symm

/-- The affine hull of `satQuadric s t` equals `satAffSubspace s` in the non-collinear nontrivial
regime with non-constant pseudoranges. -/
theorem affineSpan_satQuadric_eq (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) :
    affineSpan ℝ (satQuadric s t) = satAffSubspace s := by
  have hu := gpsU_ne_zero_of_exists_ne hm hs ht
  rcases lt_trichotomy (gpsEcc s t) 1 with hlt | he | hgt
  · rw [satQuadric_eq_prolateSpheroid hm hs ht hX hlt,
      affineSpan_prolateSpheroid (satMajorSemiaxis_pos hm hs ht hX (ne_of_lt hlt))
        (quadMinorSemiaxis_pos hm hs ht hX (ne_of_lt hlt)), mk'_center_eq_shift]
    exact (satAffSubspace_eq_mk'_shift hm hs (-gpsMu s t) (span_gpsUnitAxis_eq_span_gpsU hu)).symm
  · rw [satQuadric_eq_paraboloidRev hm hs hX he hnc, affineSpan_paraboloidRev
      (satSemilatusRectum_pos hm hs ht hX hnc).ne'
      (nontrivial_trans_of_ecc_eq_one hm hs ht hX he hnc)]
    exact (satAffSubspace_eq_mk'_shift hm hs (gpsLambda2 s t) (span_satOpeningDir s t)).symm
  · rw [satQuadric_eq_twoSheetHyperboloid hm hs hX hgt,
      affineSpan_twoSheetHyperboloid (satMajorSemiaxis_pos hm hs ht hX (ne_of_gt hgt))
        (quadMinorSemiaxis_pos hm hs ht hX (ne_of_gt hgt)), mk'_center_eq_shift]
    exact (satAffSubspace_eq_mk'_shift hm hs (-gpsMu s t) (span_gpsUnitAxis_eq_span_gpsU hu)).symm

/-- The direction of `solAffSubspace s t` has dimension `n + 2 - m`. -/
theorem finrank_solAffSubspace (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) :
    Module.finrank ℝ (solAffSubspace s t).direction = n + 2 - m := by
  have hu := gpsU_ne_zero_of_exists_ne hm hs ht
  have hle : Submodule.span ℝ {gpsU s t} ≤ satDirSubspace s :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (gpsU_mem_satDirSubspace hm hs))
  have hinf : Submodule.span ℝ {gpsU s t} ⊓ (satDirSubspace s)ᗮ = ⊥ := eq_bot_iff.mpr
    fun x ⟨hx₁, hx₂⟩ ↦
      (Submodule.disjoint_def.mp (satDirSubspace s).orthogonal_disjoint) x (hle hx₁) hx₂
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℝ {gpsU s t}) (satDirSubspace s)ᗮ
  rw [solAffSubspace_def, AffineSubspace.direction_mk']
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hu,
    finrank_satDirSubspace_orthogonal hm hs] at hsum
  have hcard := card_le_add_one_of_affineIndependent hs; omega

/-- The direction of `satAffSubspace s` has dimension `m - 1`. -/
theorem finrank_satAffSubspace (hm : 0 < m) (hs : AffineIndependent ℝ s) :
    Module.finrank ℝ (satAffSubspace s).direction = m - 1 := by
  rw [satAffSubspace_direction, (finrank_satDirSubspace_eq_iff_affineIndependent s hm).mpr hs]

/-- The affine hull of `solQuadric s t` has dimension `n + 2 - m`. -/
theorem finrank_affineSpan_solQuadric (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) :
    Module.finrank ℝ (affineSpan ℝ (solQuadric s t)).direction = n + 2 - m := by
  rw [affineSpan_solQuadric_eq hm hs ht hX hnc, finrank_solAffSubspace hm hs ht]

/-- The affine hull of `satQuadric s t` has dimension `m - 1`. -/
theorem finrank_affineSpan_satQuadric (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) :
    Module.finrank ℝ (affineSpan ℝ (satQuadric s t)).direction = m - 1 := by
  rw [affineSpan_satQuadric_eq hm hs ht hX hnc, finrank_satAffSubspace hm hs]

/-- `solAffSubspace s t` and `satAffSubspace s` are perpendicular affine subspaces. -/
theorem arePerpAffineSubspaces_solAffSubspace_satAffSubspace (t : Fin m → ℝ)
    (hm : 0 < m) (hs : AffineIndependent ℝ s) :
    ArePerpAffineSubspaces (solAffSubspace s t) (satAffSubspace s) := by
  rw [solAffSubspace_def, satAffSubspace_eq_mk'_gpsV t hm hs]
  exact arePerpAffineSubspaces_mk'_sup_orthogonal (gpsV s t) (gpsU s t) (satDirSubspace s)
    (gpsU_mem_satDirSubspace hm hs)

/-- The affine hulls of `solQuadric s t` and `satQuadric s t` are perpendicular affine subspaces. -/
theorem arePerpAffineSubspaces_sol_sat (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) :
    ArePerpAffineSubspaces (affineSpan ℝ (solQuadric s t)) (affineSpan ℝ (satQuadric s t)) := by
  rw [affineSpan_solQuadric_eq hm hs ht hX hnc, affineSpan_satQuadric_eq hm hs ht hX hnc]
  exact arePerpAffineSubspaces_solAffSubspace_satAffSubspace t hm hs

/-- The intersection of `solAffSubspace s t` and `satAffSubspace s` equals the symmetry axis
`gpsSymmAxis s t`. -/
theorem solAffSubspace_inter_satAffSubspace (t : Fin m → ℝ)
    (hm : 0 < m) (hs : AffineIndependent ℝ s) :
    (solAffSubspace s t : Set (Eucl n)) ∩ (satAffSubspace s : Set (Eucl n)) =
      (gpsSymmAxis s t : Set (Eucl n)) := by
  rw [solAffSubspace_def, satAffSubspace_eq_mk'_gpsV t hm hs, gpsSymmAxis_def]
  exact inter_mk'_sup_orthogonal_eq (gpsV s t) (gpsU s t) (satDirSubspace s)
    (gpsU_mem_satDirSubspace hm hs)

/-- The affine hulls of `solQuadric s t` and `satQuadric s t` intersect along `gpsSymmAxis s t`. -/
theorem affineSpan_solQuadric_inter_affineSpan_satQuadric (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) :
    (affineSpan ℝ (solQuadric s t) : Set (Eucl n)) ∩
        (affineSpan ℝ (satQuadric s t) : Set (Eucl n)) = (gpsSymmAxis s t : Set (Eucl n)) := by
  rw [affineSpan_solQuadric_eq hm hs ht hX hnc, affineSpan_satQuadric_eq hm hs ht hX hnc]
  exact solAffSubspace_inter_satAffSubspace t hm hs

/-- Complete geometric classification of `solQuadric s t` across the three eccentricity regimes
`1 < gpsEcc s t` (prolate spheroid), `gpsEcc s t < 1` (two-sheeted hyperboloid of revolution), and
`gpsEcc s t = 1` (paraboloid of revolution with `3 ≤ m ≤ n`), together with its eccentricity and
semilatus rectum formulas. -/
theorem solQuadric_classification (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) :
    (1 < gpsEcc s t → solQuadric s t = prolateSpheroid (gpsCenter s t) (gpsUnitAxis s t)
      (satDirSubspace s)ᗮ (solMajorSemiaxis s t) (quadMinorSemiaxis s t) ∧
      quadMinorSemiaxis s t < solMajorSemiaxis s t ∧
      spheroidEcc (solMajorSemiaxis s t) (quadMinorSemiaxis s t) = (gpsEcc s t)⁻¹ ∧
      quadMinorSemiaxis s t ^ 2 / solMajorSemiaxis s t = solSemilatusRectum s t) ∧
    (gpsEcc s t < 1 → solQuadric s t = twoSheetHyperboloid (gpsCenter s t) (gpsUnitAxis s t)
      (satDirSubspace s)ᗮ (solMajorSemiaxis s t) (quadMinorSemiaxis s t) ∧
      hyperboloidEcc (solMajorSemiaxis s t) (quadMinorSemiaxis s t) = (gpsEcc s t)⁻¹ ∧
      quadMinorSemiaxis s t ^ 2 / solMajorSemiaxis s t = solSemilatusRectum s t) ∧
    (gpsEcc s t = 1 → solQuadric s t = paraboloidRev (gpsV s t + gpsLambda1 s t • gpsU s t)
      (solOpeningDir s t) (satDirSubspace s)ᗮ (solSemilatusRectum s t) ∧ 3 ≤ m ∧ m ≤ n) :=
  ⟨fun h ↦ ⟨solQuadric_eq_prolateSpheroid hm hs hX h,
      quadMinorSemiaxis_lt_solMajorSemiaxis hm hs hX h, spheroidEcc_sol_eq hm hs hX h,
      solMinorSq_div_solMajor hm hs ht hX (ne_of_gt h)⟩,
   fun h ↦ ⟨solQuadric_eq_twoSheetHyperboloid hm hs ht h, hyperboloidEcc_sol_eq hm hs ht h,
      solMinorSq_div_solMajor hm hs ht hX (ne_of_lt h)⟩,
   fun h ↦ ⟨solQuadric_eq_paraboloidRev hm hs hX h hnc,
      three_le_and_le_of_gpsEcc_eq_one hm hs hX h hnc⟩⟩

/-- Complete geometric classification of `satQuadric s t` across the three eccentricity regimes
`1 < gpsEcc s t` (two-sheeted hyperboloid of revolution), `gpsEcc s t < 1` (prolate spheroid), and
`gpsEcc s t = 1` (paraboloid of revolution with `3 ≤ m ≤ n`), together with its eccentricity and
semilatus rectum formulas. -/
theorem satQuadric_classification (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) :
    (1 < gpsEcc s t → satQuadric s t = twoSheetHyperboloid (gpsCenter s t) (gpsUnitAxis s t)
      (satTransSubspace s t) (satMajorSemiaxis s t) (quadMinorSemiaxis s t) ∧
      hyperboloidEcc (satMajorSemiaxis s t) (quadMinorSemiaxis s t) = gpsEcc s t ∧
      quadMinorSemiaxis s t ^ 2 / satMajorSemiaxis s t = satSemilatusRectum s t) ∧
    (gpsEcc s t < 1 → satQuadric s t = prolateSpheroid (gpsCenter s t) (gpsUnitAxis s t)
      (satTransSubspace s t) (satMajorSemiaxis s t) (quadMinorSemiaxis s t) ∧
      quadMinorSemiaxis s t < satMajorSemiaxis s t ∧
      spheroidEcc (satMajorSemiaxis s t) (quadMinorSemiaxis s t) = gpsEcc s t ∧
      quadMinorSemiaxis s t ^ 2 / satMajorSemiaxis s t = satSemilatusRectum s t) ∧
    (gpsEcc s t = 1 → satQuadric s t = paraboloidRev (gpsV s t + gpsLambda2 s t • gpsU s t)
      (satOpeningDir s t) (satTransSubspace s t) (satSemilatusRectum s t) ∧ 3 ≤ m ∧ m ≤ n) :=
  ⟨fun h ↦ ⟨satQuadric_eq_twoSheetHyperboloid hm hs hX h, hyperboloidEcc_sat_eq hm hs hX h,
      satMinorSq_div_satMajor hm hs ht hX (ne_of_gt h)⟩,
   fun h ↦ ⟨satQuadric_eq_prolateSpheroid hm hs ht hX h,
      quadMinorSemiaxis_lt_satMajorSemiaxis hm hs ht h, spheroidEcc_sat_eq hm hs ht h,
      satMinorSq_div_satMajor hm hs ht hX (ne_of_lt h)⟩,
   fun h ↦ ⟨satQuadric_eq_paraboloidRev hm hs hX h hnc,
      three_le_and_le_of_gpsEcc_eq_one hm hs hX h hnc⟩⟩

/-- When `m = n + 1` (codimension `k = 0`), `solQuadric s t` collapses to its pair of vertices
`solVertices s t`. -/
theorem solQuadric_eq_vertices_of_card_eq_add_one (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) (hmn : m = n + 1) :
    solQuadric s t = solVertices s t := by
  have hu := gpsU_ne_zero_of_exists_ne hm hs ht
  have hbot : (satDirSubspace s)ᗮ = ⊥ := Submodule.finrank_eq_zero.mp (by
    rw [finrank_satDirSubspace_orthogonal hm hs, hmn]; omega)
  rcases lt_trichotomy (gpsEcc s t) 1 with hlt | he | hgt
  · rw [solQuadric_eq_twoSheetHyperboloid hm hs ht hlt, hbot,
      twoSheetHyperboloid_eq_pair_of_bot (solMajorSemiaxis_pos hm hs ht hX (ne_of_lt hlt)).ne',
      solVertices_eq_pm_majorSemiaxis (ne_of_lt hlt) hu]
  · exact absurd (three_le_and_le_of_gpsEcc_eq_one hm hs hX he hnc).2 (by omega)
  · rw [solQuadric_eq_prolateSpheroid hm hs hX hgt, hbot,
      prolateSpheroid_eq_pair_of_bot (solMajorSemiaxis_pos hm hs ht hX (ne_of_gt hgt)).ne',
      solVertices_eq_pm_majorSemiaxis (ne_of_gt hgt) hu]

/-- When `m = 2`, `satQuadric s t` collapses to its pair of vertices `satVertices s t`. -/
theorem satQuadric_eq_vertices_of_card_eq_two (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) (hm2 : m = 2) :
    satQuadric s t = satVertices s t := by
  have hbot : satTransSubspace s t = ⊥ := Submodule.finrank_eq_zero.mp (by
    rw [finrank_satTransSubspace hm hs ht, hm2])
  rcases lt_trichotomy (gpsEcc s t) 1 with hlt | he | hgt
  · rw [satQuadric_eq_prolateSpheroid hm hs ht hX hlt, hbot,
      prolateSpheroid_eq_pair_of_bot (satMajorSemiaxis_pos hm hs ht hX (ne_of_lt hlt)).ne',
      satVertices_eq_pm_majorSemiaxis (ne_of_lt hlt)]
  · exact absurd (three_le_and_le_of_gpsEcc_eq_one hm hs hX he hnc).1 (by omega)
  · rw [satQuadric_eq_twoSheetHyperboloid hm hs hX hgt, hbot,
      twoSheetHyperboloid_eq_pair_of_bot (satMajorSemiaxis_pos hm hs ht hX (ne_of_gt hgt)).ne',
      satVertices_eq_pm_majorSemiaxis (ne_of_gt hgt)]

/-- When `m = 2`, `satQuadric s t` consists precisely of the two satellite positions `Set.range s`.
-/
theorem satQuadric_eq_range_of_card_eq_two (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) (hm2 : m = 2) :
    satQuadric s t = Set.range s := by
  subst hm2
  have hne : gpsEcc s t ≠ 1 := fun he ↦
    absurd (three_le_and_le_of_gpsEcc_eq_one hm hs hX he hnc).1 (by omega)
  have hsat := satQuadric_eq_vertices_of_card_eq_two hm hs ht hX hnc rfl
  rw [satVertices_eq_pm_majorSemiaxis hne] at hsat
  have hs0 : s 0 ∈ satQuadric s t := sat_mem_satQuadric 0
  have hs1 : s 1 ∈ satQuadric s t := sat_mem_satQuadric 1
  have hs_ne : s 0 ≠ s 1 := fun h ↦ absurd (hs.injective h) (by decide)
  rw [hsat] at hs0 hs1
  have hpair : ({gpsCenter s t + satMajorSemiaxis s t • gpsUnitAxis s t,
      gpsCenter s t - satMajorSemiaxis s t • gpsUnitAxis s t} : Set (Eucl n)) = {s 0, s 1} := by
    rcases hs0 with h0a | h0b <;> rcases hs1 with h1a | h1b
    · exact absurd (h0a.trans h1a.symm) hs_ne
    · rw [← h0a, ← h1b]
    · rw [← h0b, ← h1a, Set.pair_comm]
    · exact absurd (h0b.trans h1b.symm) hs_ne
  rw [hsat, hpair]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨0, h0.symm⟩) (fun h1 ↦ ⟨1, h1.symm⟩),
    fun ⟨i, hi⟩ ↦ by fin_cases i <;> [exact Or.inl hi.symm; exact Or.inr hi.symm]⟩

/-- The line `gpsSymmAxis s t` is an axis of rotational symmetry of `solQuadric s t`. -/
theorem isAxisOfSymmetry_solQuadric (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) :
    IsAxisOfSymmetry (gpsSymmAxis s t) (solQuadric s t) := by
  have hu := gpsU_ne_zero_of_exists_ne hm hs ht
  rcases lt_trichotomy (gpsEcc s t) 1 with hlt | he | hgt
  · rw [solQuadric_eq_twoSheetHyperboloid hm hs ht hlt, gpsSymmAxis_eq_mk'_shift (-gpsMu s t)
        (span_gpsUnitAxis_eq_span_gpsU hu), ← mk'_center_eq_shift]
    exact isAxisOfSymmetry_twoSheetHyperboloid (norm_gpsUnitAxis hu)
      (gpsUnitAxis_mem_orth_orth hm hs) (solMajorSemiaxis_pos hm hs ht hX (ne_of_lt hlt))
      (quadMinorSemiaxis_pos hm hs ht hX (ne_of_lt hlt))
  · rw [solQuadric_eq_paraboloidRev hm hs hX he hnc,
      gpsSymmAxis_eq_mk'_shift (gpsLambda1 s t) (span_solOpeningDir s t)]
    exact isAxisOfSymmetry_paraboloidRev (norm_solOpeningDir he) (solOpeningDir_mem_orth_orth hm hs)
      (solSemilatusRectum_pos hm hs ht hX hnc).ne' (nontrivial_orth_of_ecc_eq_one hm hs hX he hnc)
  · rw [solQuadric_eq_prolateSpheroid hm hs hX hgt, gpsSymmAxis_eq_mk'_shift (-gpsMu s t)
        (span_gpsUnitAxis_eq_span_gpsU hu), ← mk'_center_eq_shift]
    exact isAxisOfSymmetry_prolateSpheroid (norm_gpsUnitAxis hu) (gpsUnitAxis_mem_orth_orth hm hs)
      (solMajorSemiaxis_pos hm hs ht hX (ne_of_gt hgt))
      (quadMinorSemiaxis_pos hm hs ht hX (ne_of_gt hgt))

/-- The line `gpsSymmAxis s t` is an axis of rotational symmetry of `satQuadric s t`. -/
theorem isAxisOfSymmetry_satQuadric (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) :
    IsAxisOfSymmetry (gpsSymmAxis s t) (satQuadric s t) := by
  have hu := gpsU_ne_zero_of_exists_ne hm hs ht
  rcases lt_trichotomy (gpsEcc s t) 1 with hlt | he | hgt
  · rw [satQuadric_eq_prolateSpheroid hm hs ht hX hlt, gpsSymmAxis_eq_mk'_shift (-gpsMu s t)
        (span_gpsUnitAxis_eq_span_gpsU hu), ← mk'_center_eq_shift]
    exact isAxisOfSymmetry_prolateSpheroid (norm_gpsUnitAxis hu)
      (gpsUnitAxis_mem_satTransSubspace_orthogonal s t)
      (satMajorSemiaxis_pos hm hs ht hX (ne_of_lt hlt))
      (quadMinorSemiaxis_pos hm hs ht hX (ne_of_lt hlt))
  · rw [satQuadric_eq_paraboloidRev hm hs hX he hnc,
      gpsSymmAxis_eq_mk'_shift (gpsLambda2 s t) (span_satOpeningDir s t)]
    exact isAxisOfSymmetry_paraboloidRev (norm_satOpeningDir he)
      (satOpeningDir_mem_satTrans_orth s t) (satSemilatusRectum_pos hm hs ht hX hnc).ne'
      (nontrivial_trans_of_ecc_eq_one hm hs ht hX he hnc)
  · rw [satQuadric_eq_twoSheetHyperboloid hm hs hX hgt, gpsSymmAxis_eq_mk'_shift (-gpsMu s t)
        (span_gpsUnitAxis_eq_span_gpsU hu), ← mk'_center_eq_shift]
    exact isAxisOfSymmetry_twoSheetHyperboloid (norm_gpsUnitAxis hu)
      (gpsUnitAxis_mem_satTransSubspace_orthogonal s t)
      (satMajorSemiaxis_pos hm hs ht hX (ne_of_gt hgt))
      (quadMinorSemiaxis_pos hm hs ht hX (ne_of_gt hgt))

/-- `solQuadric s t` meets the common symmetry axis `gpsSymmAxis s t` precisely at
`solVertices s t`. -/
theorem solQuadric_inter_gpsSymmAxis (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) :
    solQuadric s t ∩ (gpsSymmAxis s t : Set (Eucl n)) = solVertices s t := by
  have hu := gpsU_ne_zero_of_exists_ne hm hs ht
  rcases lt_trichotomy (gpsEcc s t) 1 with hlt | he | hgt
  · rw [solQuadric_eq_twoSheetHyperboloid hm hs ht hlt, gpsSymmAxis_eq_mk'_shift (-gpsMu s t)
        (span_gpsUnitAxis_eq_span_gpsU hu), ← mk'_center_eq_shift, twoSheetHyperboloid_inter_axis
        (norm_gpsUnitAxis hu) (gpsUnitAxis_mem_orth_orth hm hs)
        (solMajorSemiaxis_pos hm hs ht hX (ne_of_lt hlt)).ne',
      solVertices_eq_pm_majorSemiaxis (ne_of_lt hlt) hu]
  · rw [solQuadric_eq_paraboloidRev hm hs hX he hnc,
      gpsSymmAxis_eq_mk'_shift (gpsLambda1 s t) (span_solOpeningDir s t),
      paraboloidRev_inter_axis (norm_solOpeningDir he) (solOpeningDir_mem_orth_orth hm hs)
        (solSemilatusRectum_pos hm hs ht hX hnc).ne', solVertices_def, ite_eq_left he]
  · rw [solQuadric_eq_prolateSpheroid hm hs hX hgt, gpsSymmAxis_eq_mk'_shift (-gpsMu s t)
        (span_gpsUnitAxis_eq_span_gpsU hu), ← mk'_center_eq_shift, prolateSpheroid_inter_axis
        (norm_gpsUnitAxis hu) (gpsUnitAxis_mem_orth_orth hm hs)
        (solMajorSemiaxis_pos hm hs ht hX (ne_of_gt hgt)).ne',
      solVertices_eq_pm_majorSemiaxis (ne_of_gt hgt) hu]

/-- `satQuadric s t` meets the common symmetry axis `gpsSymmAxis s t` precisely at
`satVertices s t`. -/
theorem satQuadric_inter_gpsSymmAxis (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) :
    satQuadric s t ∩ (gpsSymmAxis s t : Set (Eucl n)) = satVertices s t := by
  have hu := gpsU_ne_zero_of_exists_ne hm hs ht
  rcases lt_trichotomy (gpsEcc s t) 1 with hlt | he | hgt
  · rw [satQuadric_eq_prolateSpheroid hm hs ht hX hlt, gpsSymmAxis_eq_mk'_shift (-gpsMu s t)
        (span_gpsUnitAxis_eq_span_gpsU hu), ← mk'_center_eq_shift, prolateSpheroid_inter_axis
        (norm_gpsUnitAxis hu) (gpsUnitAxis_mem_satTransSubspace_orthogonal s t)
        (satMajorSemiaxis_pos hm hs ht hX (ne_of_lt hlt)).ne',
      satVertices_eq_pm_majorSemiaxis (ne_of_lt hlt)]
  · rw [satQuadric_eq_paraboloidRev hm hs hX he hnc,
      gpsSymmAxis_eq_mk'_shift (gpsLambda2 s t) (span_satOpeningDir s t),
      paraboloidRev_inter_axis (norm_satOpeningDir he) (satOpeningDir_mem_satTrans_orth s t)
        (satSemilatusRectum_pos hm hs ht hX hnc).ne', satVertices_def, ite_eq_left he]
  · rw [satQuadric_eq_twoSheetHyperboloid hm hs hX hgt, gpsSymmAxis_eq_mk'_shift (-gpsMu s t)
        (span_gpsUnitAxis_eq_span_gpsU hu), ← mk'_center_eq_shift, twoSheetHyperboloid_inter_axis
        (norm_gpsUnitAxis hu) (gpsUnitAxis_mem_satTransSubspace_orthogonal s t)
        (satMajorSemiaxis_pos hm hs ht hX (ne_of_gt hgt)).ne',
      satVertices_eq_pm_majorSemiaxis (ne_of_gt hgt)]

/-- Focus–vertex duality: the foci of `satQuadric s t` coincide with the vertices of
`solQuadric s t`. -/
theorem satFoci_eq_solVertices (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) : satFoci s t = solVertices s t := by
  have he0 := gpsEcc_ne_zero_of_exists_ne hm hs ht
  rw [satFoci_def, solVertices_def]; split_ifs with he
  · rw [satSemilatusRectum_def, ite_eq_left he, satOpeningDir_def, gpsLambda2_def]
    set δ := inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t
    rcases lt_trichotomy δ 0 with hneg | h0 | hpos
    · rw [ite_eq_right (not_lt.mpr hneg.le), abs_of_neg hneg, smul_neg, ← sub_eq_add_neg,
        add_sub_assoc, ← sub_smul, show gpsLambda1 s t - δ / 2 - -δ / 2 = gpsLambda1 s t by ring]
    · simp [h0]
    · rw [ite_eq_left hpos, abs_of_pos hpos, add_assoc, ← add_smul,
        show gpsLambda1 s t - δ / 2 + δ / 2 = gpsLambda1 s t by ring]
  · rw [satMajorSemiaxis_def, gpsUnitAxis_def, smul_smul,
      show Real.sqrt (gpsRho s t / (gpsEcc s t ^ 2 - 1)) * gpsEcc s t * (gpsEcc s t)⁻¹ =
        Real.sqrt (gpsRho s t / (gpsEcc s t ^ 2 - 1)) by
        rw [mul_assoc, mul_inv_cancel₀ he0, mul_one]]

/-- Focus–vertex duality: the foci of `solQuadric s t` coincide with the vertices of
`satQuadric s t`. -/
theorem solFoci_eq_satVertices (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) : solFoci s t = satVertices s t := by
  have he0 := gpsEcc_ne_zero_of_exists_ne hm hs ht
  rw [solFoci_def, satVertices_def]; split_ifs with he
  · rw [solSemilatusRectum_def, ite_eq_left he, solOpeningDir_def, gpsLambda2_def]
    set δ := inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t
    rcases lt_trichotomy δ 0 with hneg | h0 | hpos
    · rw [ite_eq_right (not_lt.mpr hneg.le), abs_of_neg hneg, add_assoc, ← add_smul,
        show gpsLambda1 s t + -δ / 2 = gpsLambda1 s t - δ / 2 by ring]
    · simp [h0]
    · rw [ite_eq_left hpos, abs_of_pos hpos, smul_neg, ← sub_eq_add_neg, add_sub_assoc, ← sub_smul]
  · rw [solMajorSemiaxis_def, gpsUnitAxis_def, smul_smul,
      show gpsEcc s t * Real.sqrt (gpsRho s t / (gpsEcc s t ^ 2 - 1)) * (gpsEcc s t)⁻¹ *
        (gpsEcc s t)⁻¹ = (gpsEcc s t)⁻¹ * Real.sqrt (gpsRho s t / (gpsEcc s t ^ 2 - 1)) by
        field_simp [he0]]

/-- Every focus of `satQuadric s t` lies on `solQuadric s t`. -/
theorem satFoci_subset_solQuadric (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) : satFoci s t ⊆ solQuadric s t := by
  rw [satFoci_eq_solVertices hm hs ht, ← solQuadric_inter_gpsSymmAxis hm hs ht hX hnc]
  exact Set.inter_subset_left

/-- Every focus of `solQuadric s t` lies on `satQuadric s t`. -/
theorem solFoci_subset_satQuadric (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) : solFoci s t ⊆ satQuadric s t := by
  rw [solFoci_eq_satVertices hm hs ht, ← satQuadric_inter_gpsSymmAxis hm hs ht hX hnc]
  exact Set.inter_subset_left

/-- Reciprocity of the solution and satellite quadric eccentricities: `(gpsEcc s t)⁻¹ * gpsEcc s t =
1`. -/
theorem solEcc_mul_satEcc_eq_one (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) : (gpsEcc s t)⁻¹ * gpsEcc s t = 1 :=
  inv_mul_cancel₀ (gpsEcc_ne_zero_of_exists_ne hm hs ht)

/-- `solQuadric s t` intersects the affine hull `satAffSubspace s` of the satellites precisely at
`solVertices s t`. -/
theorem solQuadric_inter_satAffSubspace_eq_solVertices (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) :
    solQuadric s t ∩ (satAffSubspace s : Set (Eucl n)) = solVertices s t := by
  have hsub : solQuadric s t ⊆ (solAffSubspace s t : Set (Eucl n)) := by
    rw [← affineSpan_solQuadric_eq hm hs ht hX hnc]; exact subset_affineSpan ℝ _
  rw [← solQuadric_inter_gpsSymmAxis hm hs ht hX hnc, ← solAffSubspace_inter_satAffSubspace t hm hs]
  ext x; exact ⟨fun ⟨hx, hsat⟩ ↦ ⟨hx, hsub hx, hsat⟩, fun ⟨hx, _, hsat⟩ ↦ ⟨hx, hsat⟩⟩

/-- Perpendicular intersection (smooth-curve tangent space): at every point where `solQuadric s t`
meets `satAffSubspace s`, its smooth-curve tangent set equals `(satDirSubspace s)ᗮ`. -/
theorem curveTangentSet_solQuadric_of_mem_inter (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖)
    {x : Eucl n} (hx : x ∈ solQuadric s t ∩ (satAffSubspace s : Set (Eucl n))) :
    curveTangentSet (solQuadric s t) x = ((satDirSubspace s)ᗮ : Set (Eucl n)) := by
  rw [solQuadric_inter_satAffSubspace_eq_solVertices hm hs ht hX hnc] at hx
  have hu := gpsU_ne_zero_of_exists_ne hm hs ht
  rcases lt_trichotomy (gpsEcc s t) 1 with hlt | he | hgt
  · have hne1 := ne_of_lt hlt
    rw [solVertices_eq_pm_majorSemiaxis hne1 hu] at hx
    rw [solQuadric_eq_twoSheetHyperboloid hm hs ht hlt]
    rcases hx with rfl | rfl
    · simpa using curveTangentSet_twoSheetHyperboloid_vertex (norm_gpsUnitAxis hu)
        (gpsUnitAxis_mem_orth_orth hm hs) (solMajorSemiaxis_pos hm hs ht hX hne1).ne'
        (quadMinorSemiaxis_pos hm hs ht hX hne1).ne' (sgn := 1) (by norm_num)
    · simpa [sub_eq_add_neg] using curveTangentSet_twoSheetHyperboloid_vertex
        (norm_gpsUnitAxis hu) (gpsUnitAxis_mem_orth_orth hm hs)
        (solMajorSemiaxis_pos hm hs ht hX hne1).ne'
        (quadMinorSemiaxis_pos hm hs ht hX hne1).ne' (sgn := -1) (by norm_num)
  · rw [solVertices_def, ite_eq_left he] at hx; obtain rfl := hx
    rw [solQuadric_eq_paraboloidRev hm hs hX he hnc]
    exact curveTangentSet_paraboloidRev_vertex (norm_solOpeningDir he)
      (solOpeningDir_mem_orth_orth hm hs) (solSemilatusRectum_pos hm hs ht hX hnc).ne'
  · have hne1 := ne_of_gt hgt
    rw [solVertices_eq_pm_majorSemiaxis hne1 hu] at hx
    rw [solQuadric_eq_prolateSpheroid hm hs hX hgt]
    rcases hx with rfl | rfl
    · simpa using curveTangentSet_prolateSpheroid_vertex (norm_gpsUnitAxis hu)
        (gpsUnitAxis_mem_orth_orth hm hs) (solMajorSemiaxis_pos hm hs ht hX hne1).ne'
        (quadMinorSemiaxis_pos hm hs ht hX hne1).ne' (sgn := 1) (by norm_num)
    · simpa [sub_eq_add_neg] using curveTangentSet_prolateSpheroid_vertex
        (norm_gpsUnitAxis hu) (gpsUnitAxis_mem_orth_orth hm hs)
        (solMajorSemiaxis_pos hm hs ht hX hne1).ne'
        (quadMinorSemiaxis_pos hm hs ht hX hne1).ne' (sgn := -1) (by norm_num)

/-- Perpendicular intersection (tangent cone): at every point where `solQuadric s t` meets
`satAffSubspace s`, its `tangentConeAt` equals `(satDirSubspace s)ᗮ`. -/
theorem tangentConeAt_solQuadric_of_mem_inter (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖)
    {x : Eucl n} (hx : x ∈ solQuadric s t ∩ (satAffSubspace s : Set (Eucl n))) :
    tangentConeAt ℝ (solQuadric s t) x = ((satDirSubspace s)ᗮ : Set (Eucl n)) := by
  rw [solQuadric_inter_satAffSubspace_eq_solVertices hm hs ht hX hnc] at hx
  have hu := gpsU_ne_zero_of_exists_ne hm hs ht
  rcases lt_trichotomy (gpsEcc s t) 1 with hlt | he | hgt
  · have hne1 := ne_of_lt hlt
    rw [solVertices_eq_pm_majorSemiaxis hne1 hu] at hx
    rw [solQuadric_eq_twoSheetHyperboloid hm hs ht hlt]
    rcases hx with rfl | rfl
    · simpa using tangentConeAt_twoSheetHyperboloid_vertex_eq (norm_gpsUnitAxis hu)
        (gpsUnitAxis_mem_orth_orth hm hs) (solMajorSemiaxis_pos hm hs ht hX hne1).ne'
        (quadMinorSemiaxis_pos hm hs ht hX hne1).ne' (sgn := 1) (by norm_num)
    · simpa [sub_eq_add_neg] using tangentConeAt_twoSheetHyperboloid_vertex_eq
        (norm_gpsUnitAxis hu) (gpsUnitAxis_mem_orth_orth hm hs)
        (solMajorSemiaxis_pos hm hs ht hX hne1).ne'
        (quadMinorSemiaxis_pos hm hs ht hX hne1).ne' (sgn := -1) (by norm_num)
  · rw [solVertices_def, ite_eq_left he] at hx; obtain rfl := hx
    rw [solQuadric_eq_paraboloidRev hm hs hX he hnc]
    exact tangentConeAt_paraboloidRev_vertex_eq (norm_solOpeningDir he)
      (solOpeningDir_mem_orth_orth hm hs) (solSemilatusRectum_pos hm hs ht hX hnc).ne'
  · have hne1 := ne_of_gt hgt
    rw [solVertices_eq_pm_majorSemiaxis hne1 hu] at hx
    rw [solQuadric_eq_prolateSpheroid hm hs hX hgt]
    rcases hx with rfl | rfl
    · simpa using tangentConeAt_prolateSpheroid_vertex_eq (norm_gpsUnitAxis hu)
        (gpsUnitAxis_mem_orth_orth hm hs) (solMajorSemiaxis_pos hm hs ht hX hne1).ne'
        (quadMinorSemiaxis_pos hm hs ht hX hne1).ne' (sgn := 1) (by norm_num)
    · simpa [sub_eq_add_neg] using tangentConeAt_prolateSpheroid_vertex_eq
        (norm_gpsUnitAxis hu) (gpsUnitAxis_mem_orth_orth hm hs)
        (solMajorSemiaxis_pos hm hs ht hX hne1).ne'
        (quadMinorSemiaxis_pos hm hs ht hX hne1).ne' (sgn := -1) (by norm_num)

end QuadricDualityClassification

end

end Papers.arxiv_2605_28436

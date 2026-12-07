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

public import Papers.arxiv_2605_28436.GeneralDuality
public import Papers.arxiv_2605_28436.Inequalities

import Mathlib.Tactic.FinCases

/-!
# Geometric Localization Applications: Indoor Vacuum Robot and Ocean Raft

This module formalizes Section 8 of Mireille Boutin and Gregor Kemper,
"Localization from Pseudoranges: Quadrics and Duality" (`arXiv:2605.28436`), under standard Lean
axioms.

## Main declarations

* `floorPlane`, `ceilingPlane`, `existsUnique_circumcircle_ceiling`,
  `vacuum_centered_equal_pseudoranges`, `vacuum_rect_fourth_redundant`,
  `vacuum_off_circle_fourth_two_points`, `vacuum_noncentered_sol_plane`,
  `vacuum_parabola_unique`, `vacuum_hyperbola_two_and_unique`, `vacuum_ellipse_trichotomy`,
  `exTangentS`, `exTangentT`, `exTangent_unique_ground_with_hyperbola_sat`: indoor vacuum robot
  localization analysis.
* `ocean_equal_t`, `ocean_distinct_t_perp`, `oceanMse`, `oceanMseLiteral`, `boatsS`, `boatsT`,
  `boatsPlaneS`, `boatsPlaneT`, `boats_perpendicular_and_nontrivial`,
  `boatsPlane_not_perpendicular`: ocean raft perpendicularity and conditioning contrast.

## Source correspondence

* `\label{sec:examples_applications}`, `\label{sec:vacuum_robot}`: `floorPlane`,
  `ceilingPlane`, `existsUnique_circumcircle_ceiling`, `vacuum_centered_equal_pseudoranges`,
  `vacuum_rect_fourth_redundant`, `vacuum_off_circle_fourth_two_points`,
  `vacuum_parabola_unique`, `vacuum_hyperbola_two_and_unique`, `vacuum_ellipse_trichotomy`,
  `exTangent_unique_ground_with_hyperbola_sat`.
* `\label{sec:life_boat}`, `\label{tab:error_ocean}`: `ocean_equal_t`,
  `ocean_distinct_t_perp`, `oceanMse`, `oceanMseLiteral`, `boats_perpendicular_and_nontrivial`,
  `boatsPlane_not_perpendicular`.

## Formalization Notes

* In `\label{sec:vacuum_robot}` (`arXiv:2605.28436`), the prose states that intersecting the
  solution ellipse (`e > 1`, `Sat` a hyperbola) with the floor plane always gives two
  solutions and that ground localization is non-unique whenever `Sat` is a hyperbola. When
  the floor plane is tangent to the ellipse at a co-vertex (`h^2 = gpsRho`), both the
  intersection and the ground localization solution are unique (witnessed by `exTangentS`,
  `exTangentT`; see `vacuum_ellipse_trichotomy` and `exTangent_unique_ground_with_hyperbola_sat`).
-/

public section

namespace Papers.arxiv_2605_28436

noncomputable section

open Matrix Submodule

/-! ## Applications: Vacuum robot and ocean raft -/

section VacuumRobot

/-- Standard vertical unit vector `e₃ = (0, 0, 1)` in `Eucl 3`. -/
@[expose] def e3 : Eucl 3 := WithLp.toLp 2 ![0, 0, 1]
/-- The floor plane `{x : Eucl 3 | x 2 = 0}`. -/
@[expose] def floorPlane : AffineSubspace ℝ (Eucl 3) :=
  AffineSubspace.mk' 0 (Submodule.span ℝ {e3})ᗮ
/-- The ceiling plane `{x : Eucl 3 | x 2 = h}` at height `h`. -/
@[expose] def ceilingPlane (h : ℝ) : AffineSubspace ℝ (Eucl 3) :=
  AffineSubspace.mk' (h • e3) (Submodule.span ℝ {e3})ᗮ
@[simp] theorem e3_apply (j : Fin 3) : e3 j = ![0, 0, 1] j := rfl
theorem norm_e3 : ‖e3‖ = 1 := by simp [PiLp.norm_eq_of_L2, Fin.sum_univ_three]
theorem floorPlane_eq_ceilingPlane_zero : floorPlane = ceilingPlane 0 := by
  simp [floorPlane, ceilingPlane]

@[simp] theorem mem_ceilingPlane_iff {h : ℝ} {x : Eucl 3} : x ∈ ceilingPlane h ↔ x 2 = h := by
  rw [ceilingPlane, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_orthogonal]
  refine ⟨fun hm ↦ ?_, fun hx2 u hu ↦ ?_⟩
  · have h0 := hm e3 (Submodule.subset_span rfl)
    simp [PiLp.inner_apply, Fin.sum_univ_three] at h0; linarith
  · rw [Submodule.mem_span_singleton] at hu; obtain ⟨c, rfl⟩ := hu
    simp [PiLp.inner_apply, Fin.sum_univ_three, hx2]

@[simp] theorem mem_floorPlane_iff {x : Eucl 3} : x ∈ floorPlane ↔ x 2 = 0 := by
  rw [floorPlane_eq_ceilingPlane_zero, mem_ceilingPlane_iff]

theorem satDirSubspace_eq_orth_e3 {s : Fin 3 → Eucl 3} {h : ℝ}
    (hs : AffineIndependent ℝ s) (hceil : ∀ i : Fin 3, s i ∈ ceilingPlane h) :
    satDirSubspace s = (Submodule.span ℝ {e3})ᗮ := by
  have hle : satDirSubspace s ≤ (Submodule.span ℝ {e3})ᗮ := by
    rw [satDirSubspace_eq_span_sub s (by decide : 0 < 3), Submodule.span_le]
    rintro _ ⟨i, rfl⟩; rw [SetLike.mem_coe, Submodule.mem_orthogonal]; intro u hu
    rw [Submodule.mem_span_singleton] at hu; obtain ⟨c, rfl⟩ := hu
    simp [PiLp.inner_apply, Fin.sum_univ_three, mem_ceilingPlane_iff.mp (hceil i),
      mem_ceilingPlane_iff.mp (hceil 0)]
  have hfin := (finrank_satDirSubspace_eq_iff_affineIndependent s (by decide : 0 < 3)).mpr hs
  have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {e3})
  have hsp : Module.finrank ℝ (Submodule.span ℝ {e3}) = 1 :=
    finrank_span_singleton (fun h0 ↦ by simpa using congrArg (fun x : Eucl 3 ↦ x 2) h0)
  have hdim : Module.finrank ℝ (Eucl 3) = 3 := by simp
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

theorem satAffSubspace_eq_ceilingPlane {s : Fin 3 → Eucl 3} {h : ℝ}
    (hs : AffineIndependent ℝ s) (hceil : ∀ i : Fin 3, s i ∈ ceilingPlane h) :
    satAffSubspace s = ceilingPlane h := by
  ext x; rw [mem_satAffSubspace_iff_sub_mem (0 : Fin 3), satDirSubspace_eq_orth_e3 hs hceil,
    mem_ceilingPlane_iff, Submodule.mem_orthogonal]
  have h0 : (s 0) 2 = h := mem_ceilingPlane_iff.mp (hceil 0)
  refine ⟨fun hx ↦ ?_, fun hx2 u hu ↦ ?_⟩
  · have h0' := hx e3 (Submodule.subset_span rfl)
    simp [PiLp.inner_apply, Fin.sum_univ_three, h0] at h0'; linarith
  · rw [Submodule.mem_span_singleton] at hu; obtain ⟨c, rfl⟩ := hu
    simp [PiLp.inner_apply, Fin.sum_univ_three, hx2, h0]

theorem orth_satDirSubspace_eq_span_e3 {s : Fin 3 → Eucl 3} {h : ℝ}
    (hs : AffineIndependent ℝ s) (hceil : ∀ i : Fin 3, s i ∈ ceilingPlane h) :
    (satDirSubspace s)ᗮ = Submodule.span ℝ {e3} := by
  rw [satDirSubspace_eq_orth_e3 hs hceil, Submodule.orthogonal_orthogonal]

/-- Any three non-collinear emitters on `ceilingPlane h` determine a unique circumcircle in
the ceiling plane with center `gpsV s (fun _ ↦ 0)` and radius `eqTimeRadius s (fun _ ↦ 0)`. -/
theorem existsUnique_circumcircle_ceiling {s : Fin 3 → Eucl 3} {h : ℝ}
    (hs : AffineIndependent ℝ s) (hceil : ∀ i : Fin 3, s i ∈ ceilingPlane h) :
    ∃! p : Eucl 3 × ℝ, p.1 ∈ ceilingPlane h ∧ 0 < p.2 ∧ ∀ i : Fin 3, ‖s i - p.1‖ = p.2 := by
  let t0 : Fin 3 → ℝ := fun _ ↦ 0; let c₀ := gpsV s t0; let R := eqTimeRadius s t0
  have hU0 : gpsU s t0 = 0 := (gpsU_eq_zero_iff (by decide : 0 < 3) hs).mpr (fun _ _ ↦ rfl)
  have hc_ceil : c₀ ∈ ceilingPlane h := by
    rw [← satAffSubspace_eq_ceilingPlane hs hceil]
    exact gpsV_mem_satAffSubspace (by decide : 0 < 3) hs
  have hs_circ : ∀ i : Fin 3, ‖s i - c₀‖ = R :=
    fun i ↦ norm_sat_sub_gpsV_of_gpsU_eq_zero (by decide : 0 < 3) hs hU0 i
  refine ⟨(c₀, R), ⟨hc_ceil, (eqTimeRadius_pos_iff (by decide : 0 < 3) hs hU0).mpr (by decide),
    hs_circ⟩, ?_⟩
  rintro ⟨c', R'⟩ ⟨hc'_ceil, _, hcirc'⟩; dsimp only at hc'_ceil hcirc'
  have hB : (gpsB s).mulVec (vecPair c' (‖c'‖ ^ 2 - R' ^ 2)) = fun i ↦ ‖s i‖ ^ 2 - t0 i ^ 2 := by
    ext i; rw [gpsB_mulVec_vecPair]
    have hsq := congrArg (· ^ 2) (hcirc' i); rw [norm_sub_sq_real] at hsq; dsimp [t0]; linarith
  have hc_eq : c' = c₀ := gpsV_eq_of_spec (by decide : 0 < 3) hs hB
    (by rw [satAffSubspace_eq_ceilingPlane hs hceil]; exact hc'_ceil)
  subst hc_eq; ext <;> simp [← hcirc' 0, hs_circ 0]

private theorem gpsV_coord2_eq {s : Fin 3 → Eucl 3} {t : Fin 3 → ℝ} {h : ℝ}
    (hs : AffineIndependent ℝ s) (hceil : ∀ i : Fin 3, s i ∈ ceilingPlane h) :
    (gpsV s t) 2 = h := by
  have hv := gpsV_mem_satAffSubspace (t := t) (by decide : 0 < 3) hs
  rwa [satAffSubspace_eq_ceilingPlane hs hceil, mem_ceilingPlane_iff] at hv

private theorem gpsU_coord2_eq_zero {s : Fin 3 → Eucl 3} {t : Fin 3 → ℝ} {h : ℝ}
    (hs : AffineIndependent ℝ s) (hceil : ∀ i : Fin 3, s i ∈ ceilingPlane h) :
    (gpsU s t) 2 = 0 := by
  have hu := gpsU_mem_satDirSubspace (t := t) (by decide : 0 < 3) hs
  rw [satDirSubspace_eq_orth_e3 hs hceil, Submodule.mem_orthogonal] at hu
  simpa [PiLp.inner_apply, Fin.sum_univ_three] using hu e3 (Submodule.subset_span rfl)

private theorem norm_sub_add_e3_sq {w v : Eucl 3} {h : ℝ} (hw : w 2 = h) (hv : v 2 = h)
    (z : ℝ) : ‖w - (v + z • e3)‖ ^ 2 = ‖w - v‖ ^ 2 + z ^ 2 := by
  have horth : inner ℝ (w - v) e3 = 0 := by simp [PiLp.inner_apply, Fin.sum_univ_three, hw, hv]
  rw [show w - (v + z • e3) = (w - v) - z • e3 by module, norm_sub_sq_real, inner_smul_right,
    horth, mul_zero, mul_zero, sub_zero, norm_smul, norm_e3, mul_one, Real.norm_eq_abs, sq_abs]

/-- Centered equal-pseudorange vacuum robot case: `solQuadric s t` is the vertical line
through `gpsV s t`, intersecting `floorPlane` in `gpsV s t - h • e₃`, and `gpsSolSet s t` is
the corresponding vertical ray graph. -/
theorem vacuum_centered_equal_pseudoranges {s : Fin 3 → Eucl 3} {t : Fin 3 → ℝ} {h : ℝ}
    (hs : AffineIndependent ℝ s) (hceil : ∀ i : Fin 3, s i ∈ ceilingPlane h)
    (ht : ∀ i j : Fin 3, t i = t j) :
    let v := gpsV s t; let R := eqTimeRadius s t
    solQuadric s t = (AffineSubspace.mk' v (Submodule.span ℝ {e3}) : Set (Eucl 3)) ∧
      solQuadric s t ∩ (floorPlane : Set (Eucl 3)) = {v - h • e3} ∧
      (∀ z : ℝ, (t 0 - Real.sqrt (R ^ 2 + z ^ 2), v + z • e3) ∈ gpsSolSet s t) ∧
      (∀ p ∈ gpsSolSet s t, ∃ z : ℝ, p = (t 0 - Real.sqrt (R ^ 2 + z ^ 2), v + z • e3)) := by
  intro v R
  have hsol : solQuadric s t = (AffineSubspace.mk' v (Submodule.span ℝ {e3}) : Set (Eucl 3)) := by
    have hline := (solQuadric_of_rank_gpsA_of_all_eq
      (rank_gpsA_eq_of_affineIndependent t hs) (by decide : 2 ≤ 3) ht).1
    rwa [orth_satDirSubspace_eq_span_e3 hs hceil] at hline
  have hv2 : v 2 = h := gpsV_coord2_eq hs hceil
  have hinter : solQuadric s t ∩ (floorPlane : Set (Eucl 3)) = {v - h • e3} := by
    rw [hsol]; ext x; simp only [Set.mem_inter_iff, SetLike.mem_coe, AffineSubspace.mem_mk',
      vsub_eq_sub, Submodule.mem_span_singleton, mem_floorPlane_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h' ↦ h' ▸ ⟨⟨-h, by module⟩, by simp [hv2]⟩⟩
    rintro ⟨⟨z, hz⟩, hx2⟩; have hx : x = v + z • e3 := eq_add_of_sub_eq' hz.symm
    have hz_eq : z = -h := by
      have := congrArg (fun y : Eucl 3 ↦ y 2) hx; simp [hv2, hx2] at this; linarith
    rw [hx, hz_eq, neg_smul, sub_eq_add_neg]
  have hU0 : gpsU s t = 0 := (gpsU_eq_zero_iff (by decide : 0 < 3) hs).mpr ht
  have hnorm_sq : ∀ z : ℝ, ∀ i : Fin 3, ‖s i - (v + z • e3)‖ ^ 2 = R ^ 2 + z ^ 2 := fun z i ↦ by
    rw [norm_sub_add_e3_sq (mem_ceilingPlane_iff.mp (hceil i)) hv2 z,
      norm_sat_sub_gpsV_of_gpsU_eq_zero (by decide : 0 < 3) hs hU0 i]
  refine ⟨hsol, hinter, fun z ↦ ?_, fun ⟨b, x⟩ hp ↦ ?_⟩
  · rw [mem_gpsSolSet_iff_forall]; intro i
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq z i, ht i 0]; ring
  · have hx_sol : x ∈ solQuadric s t := mem_solQuadric_iff.mpr ⟨b, (mem_gpsSolSet_iff.mp hp).1⟩
    rw [hsol, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
      Submodule.mem_span_singleton] at hx_sol
    obtain ⟨z, hz⟩ := hx_sol; have hx : x = v + z • e3 := eq_add_of_sub_eq' hz.symm
    refine ⟨z, Prod.ext ?_ hx⟩
    have h0 := (mem_gpsSolSet_iff_forall.mp hp) 0; dsimp only at h0; rw [hx] at h0
    have hsq : (t 0 - b) ^ 2 = R ^ 2 + z ^ 2 := by rw [← h0, hnorm_sq z 0]
    have hsub : t 0 - b = Real.sqrt (R ^ 2 + z ^ 2) := by
      rw [← hsq, Real.sqrt_sq (sub_nonneg.mpr ((mem_gpsSolSet_iff.mp hp).2 0))]
    linarith

/-- Adding a fourth emitter `s₃` on the ceiling circumcircle with `t₃ = t 0` is redundant. -/
theorem vacuum_rect_fourth_redundant {s : Fin 3 → Eucl 3} {t : Fin 3 → ℝ} {h : ℝ}
    (hs : AffineIndependent ℝ s) (hceil : ∀ i : Fin 3, s i ∈ ceilingPlane h)
    (ht : ∀ i j : Fin 3, t i = t j) {s₃ : Eucl 3}
    (hs₃_ceil : s₃ ∈ ceilingPlane h) (hs₃_circ : ‖s₃ - gpsV s t‖ = eqTimeRadius s t) :
    gpsSqSolSet (Fin.snoc s s₃) (Fin.snoc t (t 0)) = gpsSqSolSet s t := by
  have hU0 : gpsU s t = 0 := (gpsU_eq_zero_iff (by decide : 0 < 3) hs).mpr ht
  have hv2 : (gpsV s t) 2 = h := gpsV_coord2_eq hs hceil
  rw [gpsSqSolSet_snoc]; refine Set.Subset.antisymm (fun _ hp ↦ hp.1) fun p hp ↦ ⟨hp, ?_⟩
  have hx_mem : p.2 ∈ solQuadric s t := mem_solQuadric_iff.mpr ⟨p.1, hp⟩
  rw [(vacuum_centered_equal_pseudoranges hs hceil ht).1, SetLike.mem_coe,
    AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton] at hx_mem
  obtain ⟨z, hz⟩ := hx_mem; have hx : p.2 = gpsV s t + z • e3 := eq_add_of_sub_eq' hz.symm
  rw [hx, norm_sub_add_e3_sq (mem_ceilingPlane_iff.mp hs₃_ceil) hv2 z, hs₃_circ,
    ← norm_sat_sub_gpsV_of_gpsU_eq_zero (by decide : 0 < 3) hs hU0 0,
    ← norm_sub_add_e3_sq (mem_ceilingPlane_iff.mp (hceil 0)) hv2 z, ← hx]
  exact (mem_gpsSqSolSet_iff.mp hp) 0

/-- Adding a fourth emitter `s₃` off the ceiling circumcircle with a consistent floor solution
`x₀ = gpsV s t - h • e₃` reduces `gpsSqSolSet` to two mirror points `(b₀, x₀)` and
`(b₀, gpsV s t + h • e₃)` (distinct when `h ≠ 0`). -/
theorem vacuum_off_circle_fourth_two_points {s : Fin 3 → Eucl 3} {t : Fin 3 → ℝ} {h : ℝ}
    (hs : AffineIndependent ℝ s) (hceil : ∀ i : Fin 3, s i ∈ ceilingPlane h)
    (ht : ∀ i j : Fin 3, t i = t j) {s₃ : Eucl 3} (hs₃_ceil : s₃ ∈ ceilingPlane h)
    (hs₃_off : ‖s₃ - gpsV s t‖ ≠ eqTimeRadius s t) {b₀ t₃ : ℝ}
    (hx₀ : (b₀, gpsV s t - h • e3) ∈ gpsSolSet (Fin.snoc s s₃) (Fin.snoc t t₃)) :
    gpsSqSolSet (Fin.snoc s s₃) (Fin.snoc t t₃) =
        {(b₀, gpsV s t - h • e3), (b₀, gpsV s t + h • e3)} ∧
      (h ≠ 0 → gpsV s t - h • e3 ≠ gpsV s t + h • e3) := by
  let v := gpsV s t; let R := eqTimeRadius s t; let x₀ := v - h • e3
  have hv2 : v 2 = h := gpsV_coord2_eq hs hceil
  have hU0 : gpsU s t = 0 := (gpsU_eq_zero_iff (by decide : 0 < 3) hs).mpr ht
  have hnorm0 : ‖s 0 - v‖ = R := norm_sat_sub_gpsV_of_gpsU_eq_zero (by decide : 0 < 3) hs hU0 0
  have hx₀_sq := (mem_gpsSolSet_iff.mp hx₀).1
  have h0_eq : R ^ 2 + h ^ 2 = (t 0 - b₀) ^ 2 := by
    have h0 := (mem_gpsSqSolSet_iff.mp hx₀_sq) 0
    have hz := norm_sub_add_e3_sq (mem_ceilingPlane_iff.mp (hceil 0)) hv2 (-h)
    rw [show v + (-h) • e3 = x₀ by dsimp [x₀]; module, hnorm0, neg_sq] at hz
    have h0' : ‖s 0 - x₀‖ ^ 2 = (t 0 - b₀) ^ 2 := by simpa [x₀] using h0
    linarith
  have h3_eq : ‖s₃ - v‖ ^ 2 + h ^ 2 = (t₃ - b₀) ^ 2 := by
    have h3 := (mem_gpsSqSolSet_iff.mp hx₀_sq) (Fin.last 3); simp only [Fin.snoc_last] at h3
    have hz := norm_sub_add_e3_sq (mem_ceilingPlane_iff.mp hs₃_ceil) hv2 (-h)
    rw [show v + (-h) • e3 = x₀ by dsimp [x₀]; module, neg_sq] at hz; linarith
  have ht_ne : t₃ ≠ t 0 := fun heq ↦ hs₃_off <| by
    have hsq : ‖s₃ - v‖ ^ 2 = R ^ 2 := by rw [heq] at h3_eq; linarith
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (hnorm0 ▸ norm_nonneg _)]
  refine ⟨?_, fun hh0 heq ↦ ?_⟩
  · ext ⟨b, x⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro hp
      have hp0 : (b, x) ∈ gpsSqSolSet s t := fun i ↦ by
        simpa using (mem_gpsSqSolSet_iff.mp hp) i.castSucc
      have hx_sol : x ∈ solQuadric s t := mem_solQuadric_iff.mpr ⟨b, hp0⟩
      rw [(vacuum_centered_equal_pseudoranges hs hceil ht).1, SetLike.mem_coe,
        AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton] at hx_sol
      obtain ⟨z, hz⟩ := hx_sol; have hx_eq : x = v + z • e3 := eq_add_of_sub_eq' hz.symm
      have hb0 : R ^ 2 + z ^ 2 = (t 0 - b) ^ 2 := by
        have h0 := (mem_gpsSqSolSet_iff.mp hp0) 0
        have hz0 := norm_sub_add_e3_sq (mem_ceilingPlane_iff.mp (hceil 0)) hv2 z
        rw [← hx_eq, hnorm0] at hz0; dsimp only at h0; linarith
      have hb3 : ‖s₃ - v‖ ^ 2 + z ^ 2 = (t₃ - b) ^ 2 := by
        have h3 := (mem_gpsSqSolSet_iff.mp hp) (Fin.last 3); simp only [Fin.snoc_last] at h3
        have hz3 := norm_sub_add_e3_sq (mem_ceilingPlane_iff.mp hs₃_ceil) hv2 z
        rw [← hx_eq] at hz3; linarith
      have hb_eq : b = b₀ := by
        have h2 := (mul_eq_zero.mp (by linarith : (t₃ - t 0) * (2 * b - 2 * b₀) = 0)).resolve_left
          (sub_ne_zero.mpr ht_ne)
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hb_eq] at hb0; linarith : z ^ 2 = h ^ 2) with
        rfl | rfl
      · exact Or.inr ⟨hb_eq, by rw [hx_eq]⟩
      · exact Or.inl ⟨hb_eq, by change x = v - h • e3; rw [hx_eq]; module⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); · exact hx₀_sq
      intro i; induction i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        rw [norm_sub_add_e3_sq (mem_ceilingPlane_iff.mp hs₃_ceil) hv2 h]; exact h3_eq
      | cast j =>
        simp only [Fin.snoc_castSucc, ht j 0]
        rw [norm_sub_add_e3_sq (mem_ceilingPlane_iff.mp (hceil j)) hv2 h,
          norm_sat_sub_gpsV_of_gpsU_eq_zero (by decide : 0 < 3) hs hU0 j]; exact h0_eq
  · have h2 : (v - h • e3) 2 = (v + h • e3) 2 := congrArg (fun y : Eucl 3 ↦ y 2) heq
    simp at h2; exact hh0 (by linarith)

/-- In the non-centered vacuum robot case, `solQuadric s t` lies in a vertical 2D plane
containing `gpsV s t`, `gpsU s t`, and `e₃`. -/
theorem vacuum_noncentered_sol_plane {s : Fin 3 → Eucl 3} {t : Fin 3 → ℝ} {h : ℝ}
    (hs : AffineIndependent ℝ s) (hceil : ∀ i : Fin 3, s i ∈ ceilingPlane h) :
    solQuadric s t ⊆ (AffineSubspace.mk' (gpsV s t)
      (Submodule.span ℝ {gpsU s t} ⊔ Submodule.span ℝ {e3}) : Set (Eucl 3)) := by
  rw [← orth_satDirSubspace_eq_span_e3 hs hceil]
  exact solQuadric_subset_vadd_sup (by decide : 0 < 3) hs

private theorem vacuum_solQuadric_inter_floor_iff {s : Fin 3 → Eucl 3} {t : Fin 3 → ℝ} {h : ℝ}
    (hs : AffineIndependent ℝ s) (hceil : ∀ i : Fin 3, s i ∈ ceilingPlane h) {x : Eucl 3} :
    x ∈ solQuadric s t ∩ (floorPlane : Set (Eucl 3)) ↔
      ∃ b : ℝ, x = gpsV s t + b • gpsU s t - h • e3 ∧ h ^ 2 + gpsG0 s t b = 0 := by
  have hv2 : (gpsV s t) 2 = h := gpsV_coord2_eq hs hceil
  have hu2 : (gpsU s t) 2 = 0 := gpsU_coord2_eq_zero hs hceil
  constructor
  · rintro ⟨⟨b, hb⟩, hx_floor⟩
    obtain ⟨y, hy_mem, hx_eq, hg⟩ := (mem_gpsSqSolSet_iff_orth (by decide : 0 < 3) hs).mp hb
    rw [orth_satDirSubspace_eq_span_e3 hs hceil, Submodule.mem_span_singleton] at hy_mem
    obtain ⟨z, rfl⟩ := hy_mem; dsimp only at hx_eq hg
    have hx2 : x 2 = h + z := by
      have := congrArg (fun u : Eucl 3 ↦ u 2) hx_eq; simpa [hv2, hu2] using this
    have hz_eq : z = -h := by linarith [mem_floorPlane_iff.mp hx_floor]
    refine ⟨b, by rw [hx_eq, hz_eq, neg_smul]; module, ?_⟩
    have hy_sq : ‖z • e3‖ ^ 2 = h ^ 2 := by
      rw [norm_smul, norm_e3, mul_one, Real.norm_eq_abs, sq_abs, hz_eq, neg_sq]
    rw [gpsG0_def]; linarith
  · rintro ⟨b, rfl, hg0⟩
    refine ⟨⟨b, (mem_gpsSqSolSet_iff_orth (by decide : 0 < 3) hs).mpr
      ⟨(-h) • e3, ?_, by dsimp only; module, ?_⟩⟩, ?_⟩
    · rw [orth_satDirSubspace_eq_span_e3 hs hceil]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · dsimp only; rw [norm_smul, norm_e3, mul_one, Real.norm_eq_abs, sq_abs, neg_sq]
      rw [gpsG0_def] at hg0; linarith
    · change gpsV s t + b • gpsU s t - h • e3 ∈ floorPlane
      rw [mem_floorPlane_iff]; simp [hv2, hu2]

private theorem vacuum_ncard_eq_one_of_subsingleton {α : Type*} {S : Set α}
    (hne : S.Nonempty) (hss : S.Subsingleton) : S.ncard = 1 := by
  obtain ⟨x, hx⟩ := hne
  rw [Set.Subset.antisymm (fun y hy ↦ hss hy hx) (Set.singleton_subset_iff.mpr hx),
    Set.ncard_singleton]

private theorem vacuum_image_root_pair {s : Fin 3 → Eucl 3} {t : Fin 3 → ℝ} {h : ℝ}
    (hs : AffineIndependent ℝ s) (hceil : ∀ i : Fin 3, s i ∈ ceilingPlane h)
    (ht : ∃ i j : Fin 3, t i ≠ t j) {b₁ b₂ : ℝ} (hne : b₁ ≠ b₂)
    (hroots : ∀ b : ℝ, h ^ 2 + gpsG0 s t b = 0 ↔ b = b₁ ∨ b = b₂) :
    (solQuadric s t ∩ (floorPlane : Set (Eucl 3))).ncard = 2 := by
  let f : ℝ → Eucl 3 := fun b ↦ gpsV s t + b • gpsU s t - h • e3
  have hu : gpsU s t ≠ 0 := gpsU_ne_zero_of_exists_ne (by decide : 0 < 3) hs ht
  have hf_ne : f b₁ ≠ f b₂ := fun heq ↦ by
    have h0 : (b₁ - b₂) • gpsU s t = 0 := by
      have := sub_eq_zero.mpr heq
      rwa [show f b₁ - f b₂ = (b₁ - b₂) • gpsU s t by dsimp [f]; module] at this
    exact (smul_eq_zero.mp h0).elim (fun hb ↦ hne (sub_eq_zero.mp hb)) hu
  have hS : solQuadric s t ∩ (floorPlane : Set (Eucl 3)) = {f b₁, f b₂} := by
    ext x; rw [vacuum_solQuadric_inter_floor_iff hs hceil]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, f]
    constructor
    · rintro ⟨b, rfl, hb⟩
      exact (hroots b).mp hb |>.elim (fun e ↦ Or.inl (by rw [e])) (fun e ↦ Or.inr (by rw [e]))
    · rintro (rfl | rfl)
      exacts [⟨b₁, rfl, (hroots b₁).mpr (Or.inl rfl)⟩, ⟨b₂, rfl, (hroots b₂).mpr (Or.inr rfl)⟩]
  rw [hS, Set.ncard_pair hf_ne]

private theorem vacuum_image_root_unique {s : Fin 3 → Eucl 3} {t : Fin 3 → ℝ} {h : ℝ}
    (hs : AffineIndependent ℝ s) (hceil : ∀ i : Fin 3, s i ∈ ceilingPlane h) (b₀ : ℝ)
    (hroots : ∀ b : ℝ, h ^ 2 + gpsG0 s t b = 0 ↔ b = b₀) :
    (solQuadric s t ∩ (floorPlane : Set (Eucl 3))).ncard = 1 ∧
      ((∃ p ∈ gpsSolSet s t, p.2 ∈ floorPlane) →
        (Prod.snd '' gpsSolSet s t ∩ (floorPlane : Set (Eucl 3))).ncard = 1) := by
  have hss : (solQuadric s t ∩ (floorPlane : Set (Eucl 3))).Subsingleton := by
    intro x₁ hx₁ x₂ hx₂
    obtain ⟨b₁, rfl, hb₁⟩ := (vacuum_solQuadric_inter_floor_iff hs hceil).mp hx₁
    obtain ⟨b₂, rfl, hb₂⟩ := (vacuum_solQuadric_inter_floor_iff hs hceil).mp hx₂
    rw [(hroots b₁).mp hb₁, (hroots b₂).mp hb₂]
  have hne : (solQuadric s t ∩ (floorPlane : Set (Eucl 3))).Nonempty :=
    ⟨gpsV s t + b₀ • gpsU s t - h • e3,
      (vacuum_solQuadric_inter_floor_iff hs hceil).mpr ⟨b₀, rfl, (hroots b₀).mpr rfl⟩⟩
  refine ⟨vacuum_ncard_eq_one_of_subsingleton hne hss, fun ⟨p, hp, hpf⟩ ↦
    vacuum_ncard_eq_one_of_subsingleton ⟨p.2, ⟨p, hp, rfl⟩, hpf⟩ (hss.anti fun x ↦ ?_)⟩
  rintro ⟨⟨⟨b, x⟩, hp', rfl⟩, hxf⟩
  exact ⟨mem_solQuadric_iff.mpr ⟨b, (mem_gpsSolSet_iff.mp hp').1⟩, hxf⟩

private theorem gpsG0_eq_roots_iff {m n : ℕ} {s : Fin m → Eucl n} {t : Fin m → ℝ} {h r₀ : ℝ}
    (hne : gpsEcc s t ≠ 1) (hr₀ : r₀ ^ 2 = (h ^ 2 - gpsRho s t) / (1 - gpsEcc s t ^ 2)) :
    ∀ b : ℝ, h ^ 2 + gpsG0 s t b = 0 ↔ b = -gpsMu s t + r₀ ∨ b = -gpsMu s t - r₀ := fun b ↦ by
  have h1e2 : 1 - gpsEcc s t ^ 2 ≠ 0 := fun hz ↦ hne (by
    have hnn : 0 ≤ gpsEcc s t := norm_nonneg _
    nlinarith [sq_eq_one_iff.mp (by linarith : gpsEcc s t ^ 2 = 1)])
  rw [gpsG0_eq_alg_normalForm hne]
  have hiff : (b + gpsMu s t) ^ 2 = r₀ ^ 2 ↔ b = -gpsMu s t + r₀ ∨ b = -gpsMu s t - r₀ := by
    rw [sq_eq_sq_iff_eq_or_eq_neg]
    exact ⟨fun h1 ↦ h1.elim (fun e ↦ Or.inl (by linarith)) (fun e ↦ Or.inr (by linarith)),
      fun h1 ↦ h1.elim (fun e ↦ Or.inl (by linarith)) (fun e ↦ Or.inr (by linarith))⟩
  rw [← hiff, hr₀, eq_div_iff h1e2]; exact ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩

/-- When `gpsEcc s t = 1` (`solQuadric s t` is a parabola), intersecting `solQuadric s t` with
`floorPlane` gives a unique point, and ground localization via `gpsSolSet s t` is unique. -/
theorem vacuum_parabola_unique {s : Fin 3 → Eucl 3} {t : Fin 3 → ℝ} {h : ℝ}
    (hs : AffineIndependent ℝ s) (hceil : ∀ i : Fin 3, s i ∈ ceilingPlane h)
    (hX : (gpsSqSolSet s t).Nontrivial) (he : gpsEcc s t = 1) :
    (solQuadric s t ∩ (floorPlane : Set (Eucl 3))).ncard = 1 ∧
      ((∃ p ∈ gpsSolSet s t, p.2 ∈ floorPlane) →
        (Prod.snd '' gpsSolSet s t ∩ (floorPlane : Set (Eucl 3))).ncard = 1) := by
  have hδ : inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t ≠ 0 :=
    inner_gpsU_gpsV_sub_gpsAlpha_ne_zero_of_gpsEcc_eq_one (by decide : 0 < 3) hs hX he
      (Or.inl (by decide))
  refine vacuum_image_root_unique hs hceil
    (gpsLambda1 s t - h ^ 2 / (2 * (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t))) fun b ↦ ?_
  have hnormU : ‖gpsU s t‖ ^ 2 = 1 := by rw [← gpsEcc_def, he, one_pow]
  rw [gpsG0_def, hnormU, gpsLambda1_def]
  exact ⟨fun hb ↦ by field_simp [hδ]; linarith, fun hb ↦ by field_simp [hδ] at hb; linarith⟩

/-- When `gpsEcc s t < 1` (`solQuadric s t` is a two-sheeted hyperbola and `satQuadric s t` is
an ellipse), intersecting `solQuadric s t` with `floorPlane` gives two distinct points, whereas
ground localization via `gpsSolSet s t` is unique whenever a floor solution exists. -/
theorem vacuum_hyperbola_two_and_unique {s : Fin 3 → Eucl 3} {t : Fin 3 → ℝ} {h : ℝ}
    (hs : AffineIndependent ℝ s) (hceil : ∀ i : Fin 3, s i ∈ ceilingPlane h)
    (ht : ∃ i j : Fin 3, t i ≠ t j) (he : gpsEcc s t < 1) :
    (solQuadric s t ∩ (floorPlane : Set (Eucl 3))).ncard = 2 ∧
      ((∃ p ∈ gpsSolSet s t, p.2 ∈ floorPlane) →
        (Prod.snd '' gpsSolSet s t ∩ (floorPlane : Set (Eucl 3))).ncard = 1) := by
  have hρ : gpsRho s t < 0 := gpsRho_neg_of_gpsEcc_lt_one (by decide : 0 < 3) hs ht he
  have h1e2 : 0 < 1 - gpsEcc s t ^ 2 := by have : 0 ≤ gpsEcc s t := norm_nonneg _; nlinarith
  let r₀ := Real.sqrt ((h ^ 2 - gpsRho s t) / (1 - gpsEcc s t ^ 2))
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (div_pos (by nlinarith [sq_nonneg h]) h1e2)
  have hr₀_sq : r₀ ^ 2 = (h ^ 2 - gpsRho s t) / (1 - gpsEcc s t ^ 2) :=
    Real.sq_sqrt (div_nonneg (by nlinarith [sq_nonneg h]) h1e2.le)
  have hroots := gpsG0_eq_roots_iff he.ne hr₀_sq
  refine ⟨vacuum_image_root_pair hs hceil ht (by linarith) hroots, fun ⟨p₀, hp₀, hp₀f⟩ ↦ ?_⟩
  have hneg_add_mu : ∀ p ∈ gpsSolSet s t, p.1 + gpsMu s t < 0 := by
    rintro ⟨b, x⟩ hp
    obtain ⟨y, hy_mem, hx_eq, hg⟩ :=
      (mem_gpsSqSolSet_iff_orth (by decide : 0 < 3) hs).mp (mem_gpsSolSet_iff.mp hp).1
    dsimp only at hx_eq hg
    have hg0 : ‖y‖ ^ 2 + gpsG0 s t b = 0 := by rw [gpsG0_def]; linarith
    rw [gpsG0_eq_alg_normalForm he.ne] at hg0
    have hne0 : b + gpsMu s t ≠ 0 := fun hz ↦ by
      rw [hz, zero_pow two_ne_zero, mul_zero, zero_sub] at hg0; nlinarith [sq_nonneg ‖y‖]
    have h0_eq : ‖s 0 - x‖ = t 0 - b := (mem_gpsSolSet_iff_forall.mp hp) 0
    have hAu : inner ℝ (s 0) (gpsU s t) = t 0 + gpsAlpha s t := by
      linarith [inner_sat_gpsU_sub_gpsAlpha (t := t) (by decide : 0 < 3) hs 0]
    have hyu : inner ℝ y (gpsU s t) = 0 := by
      rw [real_inner_comm]; exact inner_orth_eq_zero_of_mem_orthogonal
        ((Submodule.orthogonal_orthogonal (satDirSubspace s)).symm ▸
          gpsU_mem_satDirSubspace (by decide : 0 < 3) hs) hy_mem
    have hcomm : inner ℝ (gpsV s t) (gpsU s t) = inner ℝ (gpsU s t) (gpsV s t) :=
      real_inner_comm _ _
    have he2 : gpsEcc s t ^ 2 - 1 ≠ 0 := by linarith
    have hinner : inner ℝ (s 0 - x) (gpsU s t) =
        (t 0 - b) - (gpsEcc s t ^ 2 - 1) * (b + gpsMu s t) := by
      rw [hx_eq, show s 0 - (gpsV s t + b • gpsU s t + y) =
          s 0 - gpsV s t - b • gpsU s t - y by module, inner_sub_left, inner_sub_left,
        inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ← gpsEcc_def, hyu,
        sub_zero, hAu, hcomm, gpsMu_def]
      field_simp [he2]; ring
    have hcs := real_inner_le_norm (s 0 - x) (gpsU s t)
    rw [hinner, h0_eq, ← gpsEcc_def] at hcs
    have hnonpos := nonpos_of_mul_nonpos_right
      (by nlinarith : (1 - gpsEcc s t) * ((t 0 - b) + (1 + gpsEcc s t) * (b + gpsMu s t)) ≤ 0)
      (sub_pos.mpr he)
    have hpos2 : 0 < 1 + gpsEcc s t := by have : 0 ≤ gpsEcc s t := norm_nonneg _; linarith
    have hle0 : 0 ≤ t 0 - b := h0_eq ▸ norm_nonneg _
    exact lt_of_le_of_ne (nonpos_of_mul_nonpos_right (by linarith) hpos2) hne0
  have hu : gpsU s t ≠ 0 := gpsU_ne_zero_of_exists_ne (by decide : 0 < 3) hs ht
  have hb_unique : ∀ (b b' : ℝ) (x : Eucl 3), (b, x) ∈ gpsSolSet s t →
      x = gpsV s t + b' • gpsU s t - h • e3 → b = b' := fun b b' x hp hx_eq ↦ by
    obtain ⟨y, hy, hx', _⟩ :=
      (mem_gpsSqSolSet_iff_orth (by decide : 0 < 3) hs).mp (mem_gpsSolSet_iff.mp hp).1
    dsimp only at hx'
    have hdiff : (b - b') • gpsU s t = -(y + h • e3) := by
      calc (b - b') • gpsU s t = (gpsV s t + b • gpsU s t + y) -
            (gpsV s t + b' • gpsU s t - h • e3) - (y + h • e3) := by module
        _ = -(y + h • e3) := by rw [← hx', ← hx_eq, sub_self, zero_sub]
    have hyu : inner ℝ (gpsU s t) y = 0 := inner_orth_eq_zero_of_mem_orthogonal
      ((Submodule.orthogonal_orthogonal (satDirSubspace s)).symm ▸
        gpsU_mem_satDirSubspace (by decide : 0 < 3) hs) hy
    have he3u : inner ℝ (gpsU s t) e3 = 0 := by
      have := gpsU_mem_satDirSubspace (t := t) (by decide : 0 < 3) hs
      rw [satDirSubspace_eq_orth_e3 hs hceil, Submodule.mem_orthogonal] at this
      rw [real_inner_comm]; exact this e3 (Submodule.subset_span rfl)
    have hsq_zero : (b - b') * ‖gpsU s t‖ ^ 2 = 0 := by
      have := congrArg (inner ℝ (gpsU s t)) hdiff
      rw [inner_smul_right, real_inner_self_eq_norm_sq, inner_neg_right, inner_add_right,
        inner_smul_right, hyu, he3u, mul_zero, add_zero, neg_zero] at this; exact this
    exact (mul_eq_zero.mp hsq_zero).elim sub_eq_zero.mp
      fun hu0 ↦ absurd (norm_eq_zero.mp (sq_eq_zero_iff.mp hu0)) hu
  have hss : (Prod.snd '' gpsSolSet s t ∩ (floorPlane : Set (Eucl 3))).Subsingleton := by
    rintro x₁ ⟨⟨⟨b₁, x₁⟩, hp₁, rfl⟩, hx₁f⟩ x₂ ⟨⟨⟨b₂, x₂⟩, hp₂, rfl⟩, hx₂f⟩
    obtain ⟨b₁', hx₁_eq, hb₁'⟩ := (vacuum_solQuadric_inter_floor_iff hs hceil).mp
      ⟨mem_solQuadric_iff.mpr ⟨b₁, (mem_gpsSolSet_iff.mp hp₁).1⟩, hx₁f⟩
    obtain ⟨b₂', hx₂_eq, hb₂'⟩ := (vacuum_solQuadric_inter_floor_iff hs hceil).mp
      ⟨mem_solQuadric_iff.mpr ⟨b₂, (mem_gpsSolSet_iff.mp hp₂).1⟩, hx₂f⟩
    have h1 := hb_unique b₁ b₁' x₁ hp₁ hx₁_eq; have h2 := hb_unique b₂ b₂' x₂ hp₂ hx₂_eq
    have hlt1 := hneg_add_mu (b₁, x₁) hp₁; have hlt2 := hneg_add_mu (b₂, x₂) hp₂
    rw [hx₁_eq, hx₂_eq, ((hroots b₁').mp hb₁').resolve_left (by linarith),
      ((hroots b₂').mp hb₂').resolve_left (by linarith)]
  exact vacuum_ncard_eq_one_of_subsingleton ⟨p₀.2, ⟨p₀, hp₀, rfl⟩, hp₀f⟩ hss

/-- Sharp trichotomy for `1 < gpsEcc s t` (`solQuadric s t` is an ellipse and `satQuadric s t`
is a hyperbola): intersecting `solQuadric s t` with `floorPlane` yields `2`, `1`, or `0` points
according to `h ^ 2 < gpsRho s t`, `h ^ 2 = gpsRho s t`, or `gpsRho s t < h ^ 2`. When
`h ^ 2 < gpsRho s t` and a floor solution of `gpsSolSet s t` exists, all three emitters lie on
`satSheetPos s t` and `Prod.snd '' gpsSolSet s t ∩ floorPlane` also has cardinality `2`; when
`h ^ 2 = gpsRho s t`, ground localization is unique. -/
theorem vacuum_ellipse_trichotomy {s : Fin 3 → Eucl 3} {t : Fin 3 → ℝ} {h : ℝ}
    (hs : AffineIndependent ℝ s) (hceil : ∀ i : Fin 3, s i ∈ ceilingPlane h)
    (ht : ∃ i j : Fin 3, t i ≠ t j) (he : 1 < gpsEcc s t) :
    (h ^ 2 < gpsRho s t → (solQuadric s t ∩ (floorPlane : Set (Eucl 3))).ncard = 2 ∧
      ((∃ p ∈ gpsSolSet s t, p.2 ∈ floorPlane) →
        (∀ i : Fin 3, s i ∈ satSheetPos s t) ∧
        (Prod.snd '' gpsSolSet s t ∩ (floorPlane : Set (Eucl 3))).ncard = 2)) ∧
      (h ^ 2 = gpsRho s t → (solQuadric s t ∩ (floorPlane : Set (Eucl 3))).ncard = 1 ∧
        ((∃ p ∈ gpsSolSet s t, p.2 ∈ floorPlane) →
          (Prod.snd '' gpsSolSet s t ∩ (floorPlane : Set (Eucl 3))).ncard = 1)) ∧
      (gpsRho s t < h ^ 2 → solQuadric s t ∩ (floorPlane : Set (Eucl 3)) = ∅) := by
  have he2 : 0 < gpsEcc s t ^ 2 - 1 := by have : 0 ≤ gpsEcc s t := norm_nonneg _; nlinarith
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · let r₀ := Real.sqrt ((gpsRho s t - h ^ 2) / (gpsEcc s t ^ 2 - 1))
    have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (div_pos (by linarith) he2)
    have hr₀_sq : r₀ ^ 2 = (h ^ 2 - gpsRho s t) / (1 - gpsEcc s t ^ 2) := by
      rw [Real.sq_sqrt (div_nonneg (by linarith) he2.le),
        show (gpsRho s t - h ^ 2) / (gpsEcc s t ^ 2 - 1) =
          (h ^ 2 - gpsRho s t) / (1 - gpsEcc s t ^ 2) by
          have : 1 - gpsEcc s t ^ 2 ≠ 0 := by linarith
          field_simp [he2.ne', this]; ring]
    have hnc2 : (solQuadric s t ∩ (floorPlane : Set (Eucl 3))).ncard = 2 :=
      vacuum_image_root_pair hs hceil ht (by linarith) (gpsG0_eq_roots_iff he.ne' hr₀_sq)
    refine ⟨hnc2, fun ⟨p₀, hp₀, _⟩ ↦ ?_⟩
    have hX : (gpsSqSolSet s t).Nontrivial := by
      have hnt : (solQuadric s t ∩ (floorPlane : Set (Eucl 3))).Nontrivial := by
        by_contra hnot; rw [Set.not_nontrivial_iff] at hnot
        rcases hnot.eq_empty_or_singleton with h0 | ⟨x, hx⟩
        · simp [h0] at hnc2
        · simp [hx] at hnc2
      obtain ⟨x₁, hx₁, x₂, hx₂, hxne⟩ := hnt
      obtain ⟨b₁, hb₁⟩ := mem_solQuadric_iff.mp hx₁.1
      obtain ⟨b₂, hb₂⟩ := mem_solQuadric_iff.mp hx₂.1
      exact ⟨(b₁, x₁), hb₁, (b₂, x₂), hb₂, fun heq ↦ hxne (congrArg Prod.snd heq)⟩
    obtain ⟨_, hnonempty, hsol_eq, _⟩ := gpsIneq_partA (by decide : 0 < 3) hs hX he
    have hall : ∀ i : Fin 3, s i ∈ satSheetPos s t := hnonempty.mp ⟨p₀, hp₀⟩
    have heq_img : Prod.snd '' gpsSolSet s t = solQuadric s t := by
      ext x; simp [hsol_eq hall, mem_solQuadric_iff]
    exact ⟨hall, by rw [heq_img, hnc2]⟩
  · refine vacuum_image_root_unique hs hceil (-gpsMu s t) fun b ↦ ?_
    rw [gpsG0_eq_alg_normalForm he.ne', heq]
    exact ⟨fun hb ↦ by linarith [sq_eq_zero_iff.mp (by nlinarith : (b + gpsMu s t) ^ 2 = 0)],
      fun hb ↦ by rw [hb]; ring⟩
  · rw [Set.eq_empty_iff_forall_notMem]; intro x hx
    obtain ⟨b, _, hb⟩ := (vacuum_solQuadric_inter_floor_iff hs hceil).mp hx
    rw [gpsG0_eq_alg_normalForm he.ne'] at hb; nlinarith [sq_nonneg (b + gpsMu s t)]

/-- Concrete integer witness on `ceilingPlane 9` where `satQuadric` is a hyperbola (`e = 5/4 > 1`)
yet `solQuadric ∩ floorPlane` and `Prod.snd '' gpsSolSet ∩ floorPlane` are both singletons. -/
@[expose] def exTangentS : Fin 3 → Eucl 3 :=
  ![WithLp.toLp 2 ![12, 0, 9], WithLp.toLp 2 ![20, 12, 9], WithLp.toLp 2 ![20, -12, 9]]
/-- Pseudoranges for the tangent-ellipse witness: `(15, 25, 25)` from true robot position `0`. -/
@[expose] def exTangentT : Fin 3 → ℝ := ![15, 25, 25]
@[simp] theorem exTangentS_zero : exTangentS 0 = WithLp.toLp 2 ![12, 0, 9] := rfl
@[simp] theorem exTangentS_one : exTangentS 1 = WithLp.toLp 2 ![20, 12, 9] := rfl
@[simp] theorem exTangentS_two : exTangentS 2 = WithLp.toLp 2 ![20, -12, 9] := rfl
@[simp] theorem exTangentT_zero : exTangentT 0 = 15 := rfl
@[simp] theorem exTangentT_one : exTangentT 1 = 25 := rfl
@[simp] theorem exTangentT_two : exTangentT 2 = 25 := rfl

/-- The three ceiling emitters `exTangentS` are affinely independent. -/
theorem affineIndependent_exTangentS : AffineIndependent ℝ exTangentS :=
  affineIndependent_fin3_of_det_ne_zero 0 1 (by simp; norm_num)

/-- Tangency counterexample on `ceilingPlane 9`: all three emitters `exTangentS` lie on
`ceilingPlane 9`, `1 < gpsEcc exTangentS exTangentT` so `satQuadric exTangentS exTangentT` is a
two-sheeted hyperbola, `9 ^ 2 = gpsRho exTangentS exTangentT` (floor tangency), and both
`solQuadric exTangentS exTangentT ∩ floorPlane` and
`Prod.snd '' gpsSolSet exTangentS exTangentT ∩ floorPlane` have cardinality `1`. -/
theorem exTangent_unique_ground_with_hyperbola_sat :
    (∀ i : Fin 3, exTangentS i ∈ ceilingPlane 9) ∧
      1 < gpsEcc exTangentS exTangentT ∧
      satQuadric exTangentS exTangentT =
        twoSheetHyperboloid (gpsCenter exTangentS exTangentT) (gpsUnitAxis exTangentS exTangentT)
          (satTransSubspace exTangentS exTangentT) (satMajorSemiaxis exTangentS exTangentT)
          (quadMinorSemiaxis exTangentS exTangentT) ∧
      (9 : ℝ) ^ 2 = gpsRho exTangentS exTangentT ∧
      (solQuadric exTangentS exTangentT ∩ (floorPlane : Set (Eucl 3))).ncard = 1 ∧
      (Prod.snd '' gpsSolSet exTangentS exTangentT ∩ (floorPlane : Set (Eucl 3))).ncard = 1 := by
  have hceil : ∀ i : Fin 3, exTangentS i ∈ ceilingPlane 9 := fun i ↦ by
    rw [mem_ceilingPlane_iff]; fin_cases i <;> rfl
  have hB : (gpsB exTangentS).mulVec (vecPair (WithLp.toLp 2 ![0, 0, 9]) 162) =
      fun i ↦ ‖exTangentS i‖ ^ 2 - exTangentT i ^ 2 := by
    ext i; rw [gpsB_mulVec_vecPair]
    fin_cases i <;> simp [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  have hA : (gpsA exTangentS exTangentT).mulVec
      (vecTriple 1 (WithLp.toLp 2 ![5 / 4, 0, 0]) (2 * 0)) = 0 := by
    ext i; rw [gpsA_mulVec_vecTriple, mul_one, mul_zero, sub_zero]
    fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  have hv_mem : WithLp.toLp 2 ![0, 0, 9] ∈ satAffSubspace exTangentS := by
    rw [satAffSubspace_eq_ceilingPlane affineIndependent_exTangentS hceil, mem_ceilingPlane_iff]
    rfl
  have hu_mem : WithLp.toLp 2 ![5 / 4, 0, 0] ∈ satDirSubspace exTangentS := by
    rw [satDirSubspace_eq_orth_e3 affineIndependent_exTangentS hceil, Submodule.mem_orthogonal]
    intro u hu; rw [Submodule.mem_span_singleton] at hu; obtain ⟨c, rfl⟩ := hu
    simp [PiLp.inner_apply, Fin.sum_univ_three]
  have hv := (gpsV_eq_of_spec (by decide : 0 < 3) affineIndependent_exTangentS hB hv_mem).symm
  have hβ := (gpsBeta_eq_of_spec (by decide : 0 < 3) affineIndependent_exTangentS hB hv_mem).symm
  have hu := (gpsU_eq_of_spec (by decide : 0 < 3) affineIndependent_exTangentS hA hu_mem).symm
  have hα := (gpsAlpha_eq_of_spec (by decide : 0 < 3) affineIndependent_exTangentS hA hu_mem).symm
  have hecc : gpsEcc exTangentS exTangentT = 5 / 4 := by
    rw [gpsEcc_def, hu, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_three]; simp
  have hrho : gpsRho exTangentS exTangentT = 81 := by
    rw [gpsRho_def, hecc, hu, hv, hα, hβ]
    simp [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; norm_num
  have hp0 : ((0 : ℝ), (0 : Eucl 3)) ∈ gpsSolSet exTangentS exTangentT := by
    rw [mem_gpsSolSet_iff_forall]; intro i
    rw [← sq_eq_sq₀ (norm_nonneg _) (by fin_cases i <;> simp),
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; fin_cases i <;> simp <;> norm_num
  have hp1 : ((12 : ℝ), WithLp.toLp 2 ![15, 0, 9]) ∈ gpsSqSolSet exTangentS exTangentT := by
    rw [mem_gpsSqSolSet_iff]; intro i
    fin_cases i <;> simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] <;> norm_num
  have hX : (gpsSqSolSet exTangentS exTangentT).Nontrivial :=
    ⟨_, (mem_gpsSolSet_iff.mp hp0).1, _, hp1, fun h ↦ by
      have := congrArg Prod.fst h; dsimp at this; linarith⟩
  have hgt : 1 < gpsEcc exTangentS exTangentT := by rw [hecc]; norm_num
  have htri := (vacuum_ellipse_trichotomy affineIndependent_exTangentS hceil
    ⟨0, 1, by simp⟩ hgt).2.1 (by rw [hrho]; norm_num)
  exact ⟨hceil, hgt,
    satQuadric_eq_twoSheetHyperboloid (by decide : 0 < 3) affineIndependent_exTangentS hX hgt,
    by rw [hrho]; norm_num, htri.1, htri.2 ⟨_, hp0, by rw [mem_floorPlane_iff]; rfl⟩⟩

end VacuumRobot

section OceanRaft

/-- Equal-pseudorange ocean raft case: when three non-collinear receivers lie on `floorPlane`
and all pseudoranges are equal, `solQuadric s t` is the vertical line through `gpsV s t`,
intersecting `floorPlane` perpendicularly at `gpsV s t`. -/
theorem ocean_equal_t {s : Fin 3 → Eucl 3} {t : Fin 3 → ℝ}
    (hs : AffineIndependent ℝ s) (hsurf : ∀ i : Fin 3, s i ∈ floorPlane)
    (ht : ∀ i j : Fin 3, t i = t j) :
    solQuadric s t = (AffineSubspace.mk' (gpsV s t) (Submodule.span ℝ {e3}) : Set (Eucl 3)) ∧
      solQuadric s t ∩ (floorPlane : Set (Eucl 3)) = {gpsV s t} ∧
      (∀ v ∈ Submodule.span ℝ {e3}, ∀ w ∈ floorPlane.direction, inner ℝ v w = 0) := by
  have hvac := vacuum_centered_equal_pseudoranges hs
    (fun i ↦ floorPlane_eq_ceilingPlane_zero ▸ hsurf i) ht
  refine ⟨hvac.1, by simpa using hvac.2.1, fun v hv w hw ↦ ?_⟩
  rw [floorPlane, AffineSubspace.direction_mk'] at hw
  exact (Submodule.mem_orthogonal _ _).mp hw v hv

/-- Distinct-pseudorange ocean raft case: when three non-collinear receivers lie on `floorPlane`
and pseudoranges are not all equal, `solQuadric s t` meets `floorPlane` precisely at
`solVertices s t`, and every tangent space / tangent cone there equals `span {e3}`
(perpendicular to `floorPlane`). -/
theorem ocean_distinct_t_perp {s : Fin 3 → Eucl 3} {t : Fin 3 → ℝ}
    (hs : AffineIndependent ℝ s) (hsurf : ∀ i : Fin 3, s i ∈ floorPlane)
    (ht : ∃ i j : Fin 3, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial) :
    solQuadric s t ∩ (floorPlane : Set (Eucl 3)) = solVertices s t ∧
      ∀ x ∈ solQuadric s t ∩ (floorPlane : Set (Eucl 3)),
        curveTangentSet (solQuadric s t) x = (Submodule.span ℝ {e3} : Set (Eucl 3)) ∧
        tangentConeAt ℝ (solQuadric s t) x = (Submodule.span ℝ {e3} : Set (Eucl 3)) ∧
        (∀ v ∈ tangentConeAt ℝ (solQuadric s t) x,
          ∀ w ∈ floorPlane.direction, inner ℝ v w = 0) := by
  have hceil : ∀ i : Fin 3, s i ∈ ceilingPlane 0 := fun i ↦
    floorPlane_eq_ceilingPlane_zero ▸ hsurf i
  have hsat : satAffSubspace s = floorPlane := by
    rw [satAffSubspace_eq_ceilingPlane hs hceil, ← floorPlane_eq_ceilingPlane_zero]
  have horth : (satDirSubspace s)ᗮ = Submodule.span ℝ {e3} :=
    orth_satDirSubspace_eq_span_e3 hs hceil
  have hinter : solQuadric s t ∩ (floorPlane : Set (Eucl 3)) = solVertices s t := by
    rw [← hsat]; exact solQuadric_inter_satAffSubspace_eq_solVertices (by decide : 0 < 3) hs ht hX
      (Or.inl (by decide))
  refine ⟨hinter, fun x hx ↦ ?_⟩
  have hx' : x ∈ solQuadric s t ∩ (satAffSubspace s : Set (Eucl 3)) := by rwa [hsat]
  have hct := curveTangentSet_solQuadric_of_mem_inter (by decide : 0 < 3) hs ht hX
    (Or.inl (by decide)) hx'
  have htc := tangentConeAt_solQuadric_of_mem_inter (by decide : 0 < 3) hs ht hX
    (Or.inl (by decide)) hx'
  rw [horth] at hct htc; refine ⟨hct, htc, fun v hv w hw ↦ ?_⟩
  rw [htc] at hv; rw [floorPlane, AffineSubspace.direction_mk'] at hw
  exact (Submodule.mem_orthogonal _ _).mp hw v hv

/-- Reconstructed time-of-arrival MSE `∑ (‖s i - p‖ - b_p - t i)^2` with clock-bias estimate
`b_p = (1 / 3) ∑ (‖s i - p‖ - t i)`. -/
@[expose] def oceanMse (s : Fin 3 → Eucl 3) (t : Fin 3 → ℝ) (p : Eucl 3) : ℝ :=
  let bp : ℝ := (1 / 3 : ℝ) * ∑ i : Fin 3, (‖s i - p‖ - t i)
  ∑ i : Fin 3, ((‖s i - p‖ - bp) - t i) ^ 2

/-- Alternative MSE formula using positive sign on the bias term (`t_{i,p} = ‖s i - p‖ + b_p`). -/
@[expose] def oceanMseLiteral (s : Fin 3 → Eucl 3) (t : Fin 3 → ℝ) (p : Eucl 3) : ℝ :=
  let bp : ℝ := (1 / 3 : ℝ) * ∑ i : Fin 3, (‖s i - p‖ - t i)
  ∑ i : Fin 3, ((‖s i - p‖ + bp) - t i) ^ 2

/-- Zero-noise MSE vanishing: at any zero-bias solution `((0 : ℝ), x) ∈ gpsSolSet s t`,
`oceanMse s t x = 0`. -/
theorem oceanMse_eq_zero_of_mem_gpsSolSet {s : Fin 3 → Eucl 3} {t : Fin 3 → ℝ} {x : Eucl 3}
    (hx : ((0 : ℝ), x) ∈ gpsSolSet s t) : oceanMse s t x = 0 := by
  have h0 : ∀ i : Fin 3, ‖s i - x‖ - t i = 0 := fun i ↦ by
    have := (mem_gpsSolSet_iff_forall.mp hx) i; dsimp only at this; linarith
  simp [oceanMse, h0]

/-- Zero-noise MSE vanishing for the positive-bias formula: at any zero-bias solution
`((0 : ℝ), x) ∈ gpsSolSet s t`, `oceanMseLiteral s t x = 0`. -/
theorem oceanMseLiteral_eq_zero_of_mem_gpsSolSet {s : Fin 3 → Eucl 3} {t : Fin 3 → ℝ} {x : Eucl 3}
    (hx : ((0 : ℝ), x) ∈ gpsSolSet s t) : oceanMseLiteral s t x = 0 := by
  have h0 : ∀ i : Fin 3, ‖s i - x‖ - t i = 0 := fun i ↦ by
    have := (mem_gpsSolSet_iff_forall.mp hx) i; dsimp only at this; linarith
  simp [oceanMseLiteral, h0]

/-- Three boat positions `(0,0,0)`, `(1,1,0)`, `(0,1,0)` in the ocean plane. -/
@[expose] def boatsS : Fin 3 → Eucl 3 :=
  ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 1, 0], WithLp.toLp 2 ![0, 1, 0]]
/-- Raft position `(3/4, 5, 0)` on the ocean plane. -/
@[expose] def raftPos : Eucl 3 := WithLp.toLp 2 ![3 / 4, 5, 0]
/-- Exact zero-bias times-of-arrival `‖boatsS i - raftPos‖` for the three boats. -/
@[expose] def boatsT : Fin 3 → ℝ := fun i ↦ ‖boatsS i - raftPos‖
/-- Two boats and one airplane configuration `(0,0,0)`, `(1,1,0)`, `(0,1,10)`. -/
@[expose] def boatsPlaneS : Fin 3 → Eucl 3 :=
  ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 1, 0], WithLp.toLp 2 ![0, 1, 10]]
/-- Exact zero-bias times-of-arrival `‖boatsPlaneS i - raftPos‖` for the boats-and-plane setup. -/
@[expose] def boatsPlaneT : Fin 3 → ℝ := fun i ↦ ‖boatsPlaneS i - raftPos‖

/-- The three boat positions `boatsS` are affinely independent. -/
theorem affineIndependent_boatsS : AffineIndependent ℝ boatsS :=
  affineIndependent_fin3_of_det_ne_zero 0 1 (by simp [boatsS])
/-- The two boats and one aircraft `boatsPlaneS` are affinely independent. -/
theorem affineIndependent_boatsPlaneS : AffineIndependent ℝ boatsPlaneS :=
  affineIndependent_fin3_of_det_ne_zero 0 1 (by simp [boatsPlaneS])

private theorem boatsT_sq (i : Fin 3) :
    boatsT i ^ 2 = match i with | 0 => 409 / 16 | 1 => 257 / 16 | 2 => 265 / 16 := by
  fin_cases i <;>
    (simp only [boatsT, boatsS, raftPos, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; norm_num)

/-- In the three-boat ocean experiment, `solQuadric boatsS boatsT` meets `floorPlane`
perpendicularly at every intersection point (including `raftPos`), and `oceanMse` vanishes at
`raftPos`. -/
theorem boats_perpendicular_and_nontrivial :
    AffineIndependent ℝ boatsS ∧ (∀ i : Fin 3, boatsS i ∈ floorPlane) ∧
      ((0 : ℝ), raftPos) ∈ gpsSolSet boatsS boatsT ∧
      (gpsSqSolSet boatsS boatsT).Nontrivial ∧
      (∀ x ∈ solQuadric boatsS boatsT ∩ (floorPlane : Set (Eucl 3)),
        tangentConeAt ℝ (solQuadric boatsS boatsT) x = (Submodule.span ℝ {e3} : Set (Eucl 3))) ∧
      oceanMse boatsS boatsT raftPos = 0 := by
  have hsurf : ∀ i : Fin 3, boatsS i ∈ floorPlane := fun i ↦ by
    rw [mem_floorPlane_iff]; fin_cases i <;> rfl
  have hp0 : ((0 : ℝ), raftPos) ∈ gpsSolSet boatsS boatsT := by
    rw [mem_gpsSolSet_iff_forall]; intro i; simp [boatsT]
  have ht : ∃ i j : Fin 3, boatsT i ≠ boatsT j := ⟨0, 1, fun h ↦ by
    have hsq := congrArg (· ^ 2) h; rw [boatsT_sq 0, boatsT_sq 1] at hsq; norm_num at hsq⟩
  have hX : (gpsSqSolSet boatsS boatsT).Nontrivial := by
    have hceil : ∀ i : Fin 3, boatsS i ∈ ceilingPlane 0 := fun i ↦
      floorPlane_eq_ceilingPlane_zero ▸ hsurf i
    have hv2 : (gpsV boatsS boatsT) 2 = 0 := gpsV_coord2_eq affineIndependent_boatsS hceil
    have hG0 : gpsG0 boatsS boatsT 0 = 0 := by
      obtain ⟨y, hy_mem, hx_eq, hg⟩ :=
        (mem_gpsSqSolSet_iff_orth (by decide : 0 < 3) affineIndependent_boatsS).mp
          (mem_gpsSolSet_iff.mp hp0).1
      rw [orth_satDirSubspace_eq_span_e3 affineIndependent_boatsS hceil,
        Submodule.mem_span_singleton] at hy_mem
      obtain ⟨z, rfl⟩ := hy_mem; dsimp only at hx_eq hg
      have hz0 : z = 0 := by
        have := congrArg (fun w : Eucl 3 ↦ w 2) hx_eq; have hr2 : raftPos 2 = 0 := rfl
        simp [hv2, hr2] at this; linarith
      rw [hz0, zero_smul, norm_zero, zero_pow two_ne_zero] at hg; rw [gpsG0_def]; linarith
    have he_lt : gpsEcc boatsS boatsT < 1 := by
      let u' : Eucl 3 := WithLp.toLp 2 ![boatsT 1 - boatsT 2, boatsT 2 - boatsT 0, 0]
      have hA : (gpsA boatsS boatsT).mulVec (vecTriple 1 u' (2 * (-boatsT 0))) = 0 := by
        ext i; rw [gpsA_mulVec_vecTriple, mul_one]
        fin_cases i <;> simp [u', boatsS, PiLp.inner_apply, Fin.sum_univ_three] <;> ring
      have hu_mem : u' ∈ satDirSubspace boatsS := by
        rw [satDirSubspace_eq_orth_e3 affineIndependent_boatsS hceil, Submodule.mem_orthogonal]
        intro w hw; rw [Submodule.mem_span_singleton] at hw; obtain ⟨c, rfl⟩ := hw
        simp [u', PiLp.inner_apply, Fin.sum_univ_three]
      have hu_eq := (gpsU_eq_of_spec (by decide : 0 < 3) affineIndependent_boatsS hA hu_mem).symm
      have hnn0 : 0 ≤ boatsT 0 := norm_nonneg _; have hnn1 : 0 ≤ boatsT 1 := norm_nonneg _
      have hnn2 : 0 ≤ boatsT 2 := norm_nonneg _
      have ht0_lb : (505 / 100 : ℝ) < boatsT 0 := by nlinarith [boatsT_sq 0]
      have ht1_lb : (4 : ℝ) < boatsT 1 := by nlinarith [boatsT_sq 1]
      have ht2_lb : (405 / 100 : ℝ) < boatsT 2 := by nlinarith [boatsT_sq 2]
      have hd12 : |boatsT 1 - boatsT 2| < 1 / 16 := by
        have hsq : boatsT 2 ^ 2 - boatsT 1 ^ 2 = 1 / 2 := by rw [boatsT_sq 2, boatsT_sq 1]; norm_num
        rw [abs_sub_comm, abs_of_pos (by nlinarith : 0 < boatsT 2 - boatsT 1)]; nlinarith
      have hd20 : |boatsT 2 - boatsT 0| < 90 / 91 := by
        have hsq : boatsT 0 ^ 2 - boatsT 2 ^ 2 = 9 := by rw [boatsT_sq 0, boatsT_sq 2]; norm_num
        rw [abs_sub_comm, abs_of_pos (by nlinarith : 0 < boatsT 0 - boatsT 2)]; nlinarith
      have hnorm_sq : ‖gpsU boatsS boatsT‖ ^ 2 < 1 := by
        rw [hu_eq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        simp only [u', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
        have h1 : (boatsT 1 - boatsT 2) ^ 2 < (1 / 16) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (boatsT 1 - boatsT 2)]
        have h2 : (boatsT 2 - boatsT 0) ^ 2 < (90 / 91) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (boatsT 2 - boatsT 0)]
        norm_num at h1 h2 ⊢; linarith
      rw [gpsEcc_def]; nlinarith [norm_nonneg (gpsU boatsS boatsT)]
    have hsum_neg : gpsG0 boatsS boatsT 1 + gpsG0 boatsS boatsT (-1) < 0 := by
      have h1 := gpsG0_def boatsS boatsT 1; have hm1 := gpsG0_def boatsS boatsT (-1)
      have h0 := gpsG0_def boatsS boatsT 0; rw [hG0] at h0
      have hnn : 0 ≤ gpsEcc boatsS boatsT := norm_nonneg _
      have he2 : ‖gpsU boatsS boatsT‖ ^ 2 < 1 := by rw [← gpsEcc_def]; nlinarith
      linarith
    obtain ⟨b₁, hb₁⟩ : ∃ b : ℝ, gpsG0 boatsS boatsT b < 0 :=
      if h1 : gpsG0 boatsS boatsT 1 < 0 then ⟨1, h1⟩ else ⟨-1, by linarith⟩
    let y₁ := Real.sqrt (-gpsG0 boatsS boatsT b₁) • e3
    have hp₁ : (b₁, gpsV boatsS boatsT + b₁ • gpsU boatsS boatsT + y₁) ∈
        gpsSqSolSet boatsS boatsT := by
      rw [mem_gpsSqSolSet_iff_orth (by decide : 0 < 3) affineIndependent_boatsS]
      refine ⟨y₁, ?_, rfl, ?_⟩
      · rw [orth_satDirSubspace_eq_span_e3 affineIndependent_boatsS hceil]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · rw [show y₁ = _ from rfl, norm_smul, norm_e3, mul_one, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (by linarith), gpsG0_def]; ring
    refine ⟨_, (mem_gpsSolSet_iff.mp hp0).1, _, hp₁, fun heq ↦ ?_⟩
    have hf := congrArg Prod.fst heq; dsimp only at hf; rw [← hf, hG0] at hb₁; exact lt_irrefl _ hb₁
  exact ⟨affineIndependent_boatsS, hsurf, hp0, hX,
    fun x hx ↦ ((ocean_distinct_t_perp affineIndependent_boatsS hsurf ht hX).2 x hx).2.1,
    oceanMse_eq_zero_of_mem_gpsSolSet hp0⟩

/-- In the two-boats-and-one-airplane experiment, `e₃` does not lie in
`(solAffSubspace boatsPlaneS boatsPlaneT).direction` (nor in `(satDirSubspace boatsPlaneS)ᗮ`),
so `e₃ ∉ tangentConeAt ℝ (solQuadric boatsPlaneS boatsPlaneT) raftPos`, the tangent cone at
`raftPos` is not `span {e₃}`, and `solAffSubspace boatsPlaneS boatsPlaneT` is not perpendicular
to `floorPlane`. -/
theorem boatsPlane_not_perpendicular :
    AffineIndependent ℝ boatsPlaneS ∧ boatsPlaneS 2 ∉ floorPlane ∧
      ((0 : ℝ), raftPos) ∈ gpsSolSet boatsPlaneS boatsPlaneT ∧
      (gpsSqSolSet boatsPlaneS boatsPlaneT).Nontrivial ∧
      e3 ∉ (satDirSubspace boatsPlaneS)ᗮ ∧
      e3 ∉ (solAffSubspace boatsPlaneS boatsPlaneT).direction ∧
      e3 ∉ tangentConeAt ℝ (solQuadric boatsPlaneS boatsPlaneT) raftPos ∧
      tangentConeAt ℝ (solQuadric boatsPlaneS boatsPlaneT) raftPos ≠
        (Submodule.span ℝ {e3} : Set (Eucl 3)) ∧
      ¬ ArePerpAffineSubspaces (solAffSubspace boatsPlaneS boatsPlaneT) floorPlane ∧
      oceanMse boatsPlaneS boatsPlaneT raftPos = 0 := by
  have hp0 : ((0 : ℝ), raftPos) ∈ gpsSolSet boatsPlaneS boatsPlaneT := by
    rw [mem_gpsSolSet_iff_forall]; intro i; simp [boatsPlaneT]
  have hnot_floor : boatsPlaneS 2 ∉ floorPlane := by
    rw [mem_floorPlane_iff]; simp [boatsPlaneS]
  have he3_not : e3 ∉ (satDirSubspace boatsPlaneS)ᗮ := fun hmem ↦ by
    have h0 := (Submodule.mem_orthogonal _ _).mp hmem _ (sat_sub_mem_satDirSubspace boatsPlaneS 2 0)
    simp [boatsPlaneS, PiLp.inner_apply, Fin.sum_univ_three] at h0
  have hperp_n : WithLp.toLp 2 ![10, -10, 1] ∈ (satDirSubspace boatsPlaneS)ᗮ := by
    rw [satDirSubspace_eq_span_sub boatsPlaneS (by decide : 0 < 3), Submodule.mem_orthogonal]
    intro w hw; induction hw using Submodule.span_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h
                 fin_cases i <;> simp [boatsPlaneS, PiLp.inner_apply, Fin.sum_univ_three]
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul _ _ _ h1 => rw [inner_smul_left, h1, mul_zero]
  have hT01 : boatsPlaneT 1 ≠ boatsPlaneT 0 := fun h ↦ by
    have hsq := congrArg (· ^ 2) h
    have h0 : boatsPlaneT 0 ^ 2 = 409 / 16 := by
      simp only [boatsPlaneT, boatsPlaneS, raftPos, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      norm_num
    have h1 : boatsPlaneT 1 ^ 2 = 257 / 16 := by
      simp only [boatsPlaneT, boatsPlaneS, raftPos, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      norm_num
    linarith
  have he3_not_solDir : e3 ∉ (solAffSubspace boatsPlaneS boatsPlaneT).direction := fun hmem ↦ by
    rw [solAffSubspace_def, AffineSubspace.direction_mk', Submodule.mem_sup] at hmem
    obtain ⟨v₁, hv₁, w, hw, hsum⟩ := hmem
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
    have hd_mem : boatsPlaneS 1 - boatsPlaneS 0 ∈ satDirSubspace boatsPlaneS :=
      sat_sub_mem_satDirSubspace boatsPlaneS 1 0
    have hinner_e3 : inner ℝ (boatsPlaneS 1 - boatsPlaneS 0) e3 = 0 := by
      simp [boatsPlaneS, e3, PiLp.inner_apply, Fin.sum_univ_three]
    have hinner_w : inner ℝ (boatsPlaneS 1 - boatsPlaneS 0) w = 0 :=
      (Submodule.mem_orthogonal _ _).mp hw _ hd_mem
    have hinner_u : inner ℝ (boatsPlaneS 1 - boatsPlaneS 0)
        (gpsU boatsPlaneS boatsPlaneT) = boatsPlaneT 1 - boatsPlaneT 0 := by
      rw [inner_sub_left]
      have h1 := inner_sat_gpsU_sub_gpsAlpha (t := boatsPlaneT) (by decide : 0 < 3)
        affineIndependent_boatsPlaneS 1
      have h0 := inner_sat_gpsU_sub_gpsAlpha (t := boatsPlaneT) (by decide : 0 < 3)
        affineIndependent_boatsPlaneS 0
      linarith
    have hprod : a * (boatsPlaneT 1 - boatsPlaneT 0) = 0 := by
      have := congrArg (inner ℝ (boatsPlaneS 1 - boatsPlaneS 0)) hsum
      rw [inner_add_right, inner_smul_right, hinner_u, hinner_w, add_zero, hinner_e3] at this
      exact this
    have ha0 : a = 0 := (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hT01)
    rw [ha0, zero_smul, zero_add] at hsum
    exact he3_not (hsum ▸ hw)
  have hsub_sol : solQuadric boatsPlaneS boatsPlaneT ⊆
      (solAffSubspace boatsPlaneS boatsPlaneT : Set (Eucl 3)) := by
    rw [solAffSubspace_def]
    exact solQuadric_subset_vadd_sup (by decide : 0 < 3) affineIndependent_boatsPlaneS
  have hraft_sol : raftPos ∈ solQuadric boatsPlaneS boatsPlaneT :=
    mem_solQuadric_iff.mpr ⟨0, (mem_gpsSolSet_iff.mp hp0).1⟩
  have he3_not_tc : e3 ∉ tangentConeAt ℝ (solQuadric boatsPlaneS boatsPlaneT) raftPos :=
    fun hmem ↦ he3_not_solDir (tangentConeAt_subset_direction_of_subset_affineSubspace
      hsub_sol (hsub_sol hraft_sol) hmem)
  have htc_ne : tangentConeAt ℝ (solQuadric boatsPlaneS boatsPlaneT) raftPos ≠
      (Submodule.span ℝ {e3} : Set (Eucl 3)) := fun h ↦
    he3_not_tc (h ▸ Submodule.subset_span rfl)
  have hnot_perp :
      ¬ ArePerpAffineSubspaces (solAffSubspace boatsPlaneS boatsPlaneT) floorPlane := by
    intro hperp
    set D₁ := (solAffSubspace boatsPlaneS boatsPlaneT).direction
    set D₂ := floorPlane.direction
    have hD₁ : D₁ = Submodule.span ℝ {gpsU boatsPlaneS boatsPlaneT} ⊔
        (satDirSubspace boatsPlaneS)ᗮ := by
      dsimp only [D₁]; rw [solAffSubspace_def, AffineSubspace.direction_mk']
    have hD₂ : D₂ = (Submodule.span ℝ {e3})ᗮ := by
      dsimp only [D₂]; rw [floorPlane, AffineSubspace.direction_mk']
    have hperp_D₁ : WithLp.toLp 2 ![10, -10, 1] ∈ D₁ := by
      rw [hD₁]; exact Submodule.mem_sup_right hperp_n
    have hperp_not_D₂ : WithLp.toLp 2 ![10, -10, 1] ∉ D₂ := fun hmem ↦ by
      rw [hD₂, Submodule.mem_orthogonal] at hmem
      have h0 := hmem e3 (Submodule.subset_span rfl)
      simp [e3, PiLp.inner_apply, Fin.sum_univ_three] at h0
    have hsup := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
      (inf_le_left : D₁ ⊓ D₂ ≤ D₁)
    obtain ⟨v₁, hv₁, v₂, hv₂, hv_eq⟩ := Submodule.mem_sup.mp (hsup.symm ▸ hperp_D₁)
    have hv₂_ne : v₂ ≠ 0 := fun hv0 ↦
      hperp_not_D₂ (by rw [← hv_eq, hv0, add_zero]; exact hv₁.2)
    have hv₂_orth : v₂ ∈ D₂ᗮ := hperp.2 ⟨hv₂.2, hv₂.1⟩
    rw [hD₂, Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at hv₂_orth
    obtain ⟨c, hc⟩ := hv₂_orth
    have hc0 : c ≠ 0 := fun h0 ↦ hv₂_ne (by rw [← hc, h0, zero_smul])
    exact he3_not_solDir (by
      have : c⁻¹ • v₂ ∈ D₁ := D₁.smul_mem c⁻¹ hv₂.2
      rwa [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul] at this)
  have hX : (gpsSqSolSet boatsPlaneS boatsPlaneT).Nontrivial := by
    obtain ⟨y, hy_mem, hx_eq, hg⟩ :=
      (mem_gpsSqSolSet_iff_orth (by decide : 0 < 3) affineIndependent_boatsPlaneS).mp
        (mem_gpsSolSet_iff.mp hp0).1
    dsimp only at hx_eq hg
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0, zero_smul, add_zero, add_zero] at hx_eq
      have hr_mem : raftPos ∈ satAffSubspace boatsPlaneS := by
        rw [hx_eq]; exact gpsV_mem_satAffSubspace (by decide : 0 < 3) affineIndependent_boatsPlaneS
      rw [mem_satAffSubspace_iff_sub_mem (0 : Fin 3),
        satDirSubspace_eq_span_sub boatsPlaneS (by decide : 0 < 3)] at hr_mem
      have hperp := hperp_n
      rw [satDirSubspace_eq_span_sub boatsPlaneS (by decide : 0 < 3)] at hperp
      have horth_n := (Submodule.mem_orthogonal _ _).mp hperp _ hr_mem
      simp [raftPos, boatsPlaneS, PiLp.inner_apply, Fin.sum_univ_three] at horth_n
      norm_num at horth_n
    let p₂ := ((0 : ℝ), gpsV boatsPlaneS boatsPlaneT + (0 : ℝ) • gpsU boatsPlaneS boatsPlaneT - y)
    have hp₂ : p₂ ∈ gpsSqSolSet boatsPlaneS boatsPlaneT := by
      rw [mem_gpsSqSolSet_iff_orth (by decide : 0 < 3) affineIndependent_boatsPlaneS]
      refine ⟨-y, (satDirSubspace boatsPlaneS).orthogonal.neg_mem hy_mem, by dsimp [p₂]; module, ?_⟩
      dsimp only [p₂]; simpa using hg
    refine ⟨_, (mem_gpsSolSet_iff.mp hp0).1, p₂, hp₂, fun heq ↦ ?_⟩
    have hx_eq2 := congrArg Prod.snd heq; dsimp [p₂] at hx_eq2
    have h2y : (2 : ℝ) • y = 0 := by
      calc (2 : ℝ) • y = (gpsV boatsPlaneS boatsPlaneT + (0 : ℝ) • gpsU boatsPlaneS boatsPlaneT + y)
            - (gpsV boatsPlaneS boatsPlaneT + (0 : ℝ) • gpsU boatsPlaneS boatsPlaneT - y) := by
              module
        _ = 0 := by rw [← hx_eq, hx_eq2, sub_self]
    exact hy0 ((smul_eq_zero.mp h2y).resolve_left (by norm_num))
  exact ⟨affineIndependent_boatsPlaneS, hnot_floor, hp0, hX, he3_not, he3_not_solDir,
    he3_not_tc, htc_ne, hnot_perp, oceanMse_eq_zero_of_mem_gpsSolSet hp0⟩

end OceanRaft

end

end Papers.arxiv_2605_28436

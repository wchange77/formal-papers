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

public import Papers.arxiv_2605_28436.Preliminaries
public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Quadrics of Revolution, Spheres, and Perpendicular Affine Subspaces

This module develops the Euclidean geometry of perpendicular affine subspaces, spheres inside
affine subspaces, canonical quadrics of revolution (prolate spheroids, two-sheeted hyperboloids
of revolution, and paraboloids of revolution), symmetry axes, and smooth curve tangent spaces
in `Eucl n` under standard Lean axioms.

## Main declarations

* `ArePerpAffineSubspaces`: symmetric perpendicularity of affine subspaces in `Eucl n` with
  nonempty intersection, covering both orthogonal complements meeting at a point and higher-
  dimensional affine subspaces meeting along a shared line.
* `affineSphere`: the sphere of given center and radius inside an affine subspace, with
  two-point characterizations in dimension `1` and affine span recovery.
* `prolateSpheroid`, `spheroidEcc`, `twoSheetHyperboloid`, `twoSheetHyperboloidPos`,
  `twoSheetHyperboloidNeg`, `hyperboloidEcc`, `paraboloidRev`: canonical quadrics of revolution
  inside an affine subspace, with vertices, bifocal and focus-directrix characterizations,
  affine spans, and quadratic equation bridges.
* `axisReflect`, `IsAxisOfSymmetry`: axial reflection and rotational symmetry around an affine
  line inside the affine span of a set.
* `curveTangentSet`: the set of velocity vectors at `t = 0` of differentiable curves remaining in
  a set, shown to agree with `tangentConeAt` and equal the transverse subspace `W` at every
  vertex of a prolate spheroid, two-sheeted hyperboloid, or paraboloid of revolution.

## Source correspondence

* `\label{taQuadrics}`, `\label{tSolSatE}`: `prolateSpheroid`, `spheroidEcc`, `twoSheetHyperboloid`,
  `hyperboloidEcc`, `paraboloidRev`, `ArePerpAffineSubspaces`, `IsAxisOfSymmetry`,
  `curveTangentSet`, and their bifocal, focus-directrix, affine-span, and vertex-tangent APIs.
* `\label{tSolSat2}`: `ArePerpAffineSubspaces`, `affineSphere`,
  `exists_pair_eq_affineSphere_of_finrank_eq_one`, `affineSpan_affineSphere_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_28436

noncomputable section

open Filter Set Submodule
open scoped Topology

/-! ## Perpendicular affine subspaces -/

section PerpAffineSubspaces

variable {n : ℕ}

/-- Two affine subspaces `A₁` and `A₂` in `Eucl n` are perpendicular if their intersection is
nonempty and the orthogonal complement of `A₁.direction ⊓ A₂.direction` inside `A₁.direction` is
orthogonal to `A₂.direction`. -/
def ArePerpAffineSubspaces (A₁ A₂ : AffineSubspace ℝ (Eucl n)) : Prop :=
  ((A₁ : Set (Eucl n)) ∩ (A₂ : Set (Eucl n))).Nonempty ∧
    A₁.direction ⊓ (A₁.direction ⊓ A₂.direction)ᗮ ≤ A₂.directionᗮ

theorem arePerpAffineSubspaces_def (A₁ A₂ : AffineSubspace ℝ (Eucl n)) :
    ArePerpAffineSubspaces A₁ A₂ =
      (((A₁ : Set (Eucl n)) ∩ (A₂ : Set (Eucl n))).Nonempty ∧
        A₁.direction ⊓ (A₁.direction ⊓ A₂.direction)ᗮ ≤ A₂.directionᗮ) := rfl

@[simp, grind =]
theorem arePerpAffineSubspaces_iff {A₁ A₂ : AffineSubspace ℝ (Eucl n)} :
    ArePerpAffineSubspaces A₁ A₂ ↔
      ((A₁ : Set (Eucl n)) ∩ (A₂ : Set (Eucl n))).Nonempty ∧
        A₁.direction ⊓ (A₁.direction ⊓ A₂.direction)ᗮ ≤ A₂.directionᗮ := Iff.rfl

theorem ArePerpAffineSubspaces.symm {A₁ A₂ : AffineSubspace ℝ (Eucl n)}
    (h : ArePerpAffineSubspaces A₁ A₂) : ArePerpAffineSubspaces A₂ A₁ := by
  refine ⟨by rw [Set.inter_comm]; exact h.1, fun x hx y hy ↦ ?_⟩
  have hsup := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
    (inf_le_left : A₁.direction ⊓ A₂.direction ≤ A₁.direction)
  rcases Submodule.mem_sup.mp (hsup.symm ▸ hy) with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
  have h1 := Submodule.inner_right_of_mem_orthogonal
    (inf_comm A₁.direction A₂.direction ▸ hy₁) hx.2
  have h2 : inner ℝ y₂ x = 0 := by
    rw [real_inner_comm]; exact Submodule.inner_right_of_mem_orthogonal hx.1 (h.2 ⟨hy₂.2, hy₂.1⟩)
  rw [inner_add_left, h1, h2, add_zero]

theorem arePerpAffineSubspaces_comm (A₁ A₂ : AffineSubspace ℝ (Eucl n)) :
    ArePerpAffineSubspaces A₁ A₂ ↔ ArePerpAffineSubspaces A₂ A₁ :=
  ⟨ArePerpAffineSubspaces.symm, ArePerpAffineSubspaces.symm⟩

theorem arePerpAffineSubspaces_of_direction_le_orthogonal {A₁ A₂ : AffineSubspace ℝ (Eucl n)}
    (hinter : ((A₁ : Set (Eucl n)) ∩ (A₂ : Set (Eucl n))).Nonempty)
    (horth : ∀ v₁ ∈ A₁.direction, ∀ v₂ ∈ A₂.direction, inner ℝ v₁ v₂ = 0) :
    ArePerpAffineSubspaces A₁ A₂ :=
  ⟨hinter, fun v₁ hv₁ v₂ hv₂ ↦ by rw [real_inner_comm]; exact horth v₁ hv₁.1 v₂ hv₂⟩

theorem inner_eq_zero_of_arePerpAffineSubspaces_of_inf_eq_bot {A₁ A₂ : AffineSubspace ℝ (Eucl n)}
    (h : ArePerpAffineSubspaces A₁ A₂) (hinf : A₁.direction ⊓ A₂.direction = ⊥)
    {v₁ v₂ : Eucl n} (hv₁ : v₁ ∈ A₁.direction) (hv₂ : v₂ ∈ A₂.direction) :
    inner ℝ v₁ v₂ = 0 := by
  rw [real_inner_comm]
  exact h.2 ⟨hv₁, by rw [hinf, Submodule.bot_orthogonal_eq_top]; exact Submodule.mem_top⟩ v₂ hv₂

theorem arePerpAffineSubspaces_mk'_orthogonal (v : Eucl n) (U : Submodule ℝ (Eucl n)) :
    ArePerpAffineSubspaces (AffineSubspace.mk' v U) (AffineSubspace.mk' v Uᗮ) := by
  refine ⟨⟨v, AffineSubspace.self_mem_mk' v U, AffineSubspace.self_mem_mk' v Uᗮ⟩, ?_⟩
  simp [AffineSubspace.direction_mk', U.orthogonal_disjoint.eq_bot, Submodule.bot_orthogonal_eq_top]

theorem inter_mk'_orthogonal_eq_singleton (v : Eucl n) (U : Submodule ℝ (Eucl n)) :
    (AffineSubspace.mk' v U : Set (Eucl n)) ∩ AffineSubspace.mk' v Uᗮ = {v} := by
  ext x; simp only [Set.mem_inter_iff, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨hxU, hxO⟩ ↦ sub_eq_zero.mp ((Submodule.disjoint_def.mp U.orthogonal_disjoint)
    (x - v) hxU hxO), fun h ↦ h ▸ by simp⟩

theorem arePerpAffineSubspaces_mk'_sup_orthogonal (v u : Eucl n) (U : Submodule ℝ (Eucl n))
    (hu : u ∈ U) :
    ArePerpAffineSubspaces (AffineSubspace.mk' v (Submodule.span ℝ {u} ⊔ Uᗮ))
      (AffineSubspace.mk' v U) := by
  refine ⟨⟨v, AffineSubspace.self_mem_mk' v _, AffineSubspace.self_mem_mk' v U⟩, ?_⟩
  simp only [AffineSubspace.direction_mk']
  intro x ⟨hx_sup, hx_orth⟩
  rcases Submodule.mem_sup.mp hx_sup with ⟨y, hy, z, hz, rfl⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
  by_cases hu0 : u = 0
  · subst hu0; simpa using hz
  · have hzero := hx_orth u ⟨Submodule.mem_sup_left (Submodule.subset_span rfl), hu⟩
    rw [inner_add_right, inner_smul_right, Submodule.inner_right_of_mem_orthogonal hu hz,
      add_zero, real_inner_self_eq_norm_sq] at hzero
    have hr0 := (mul_eq_zero.mp hzero).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0))
    simpa [hr0] using hz

theorem inter_mk'_sup_orthogonal_eq (v u : Eucl n) (U : Submodule ℝ (Eucl n)) (hu : u ∈ U) :
    (AffineSubspace.mk' v (Submodule.span ℝ {u} ⊔ Uᗮ) : Set (Eucl n)) ∩ AffineSubspace.mk' v U =
      AffineSubspace.mk' v (Submodule.span ℝ {u}) := by
  ext x; simp only [Set.mem_inter_iff, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
  constructor
  · rintro ⟨hx_sup, hxU⟩
    rcases Submodule.mem_sup.mp hx_sup with ⟨y, hy, z, hz, hyz⟩
    have hzU := (show z = (x - v) - y by rw [← hyz]; abel) ▸
      U.sub_mem hxU ((Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu)) hy)
    rw [← hyz, (Submodule.disjoint_def.mp U.orthogonal_disjoint) z hzU hz, add_zero]; exact hy
  · intro hx
    exact ⟨Submodule.mem_sup_left hx, (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu)) hx⟩

theorem finrank_span_singleton_sup_orthogonal {u : Eucl n} {U : Submodule ℝ (Eucl n)}
    (hu_ne : u ≠ 0) (hu : u ∈ U) :
    Module.finrank ℝ ↥(Submodule.span ℝ {u} ⊔ Uᗮ) = 1 + Module.finrank ℝ ↥Uᗮ := by
  have hinf : Submodule.span ℝ {u} ⊓ Uᗮ = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨hx₁, hx₂⟩
    exact (Submodule.disjoint_def.mp U.orthogonal_disjoint) x
      ((Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu)) hx₁) hx₂
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {u}) Uᗮ
  rwa [hinf, finrank_bot, add_zero, finrank_span_singleton hu_ne] at hadd

end PerpAffineSubspaces

/-! ## Spheres in affine subspaces -/

section AffineSpheres

variable {n : ℕ}

/-- The sphere of center `c` and radius `r` inside an affine subspace `A` of `Eucl n`. -/
def affineSphere (A : AffineSubspace ℝ (Eucl n)) (c : Eucl n) (r : ℝ) : Set (Eucl n) :=
  (A : Set (Eucl n)) ∩ Metric.sphere c r

theorem affineSphere_def (A : AffineSubspace ℝ (Eucl n)) (c : Eucl n) (r : ℝ) :
    affineSphere A c r = (A : Set (Eucl n)) ∩ Metric.sphere c r := rfl

@[simp, grind =]
theorem mem_affineSphere_iff {A : AffineSubspace ℝ (Eucl n)} {c x : Eucl n} {r : ℝ} :
    x ∈ affineSphere A c r ↔ x ∈ A ∧ ‖x - c‖ = r := by simp [affineSphere]

theorem affineSphere_mk'_eq (c : Eucl n) (D : Submodule ℝ (Eucl n)) (r : ℝ) :
    affineSphere (AffineSubspace.mk' c D) c r = {x : Eucl n | x - c ∈ D ∧ ‖x - c‖ = r} := by
  ext x; simp [AffineSubspace.mem_mk', vsub_eq_sub]

theorem affineSphere_zero_radius {A : AffineSubspace ℝ (Eucl n)} {c : Eucl n} (hc : c ∈ A) :
    affineSphere A c 0 = {c} := by
  ext x; simp only [mem_affineSphere_iff, norm_eq_zero, sub_eq_zero, Set.mem_singleton_iff]
  exact ⟨And.right, fun h ↦ ⟨h ▸ hc, h⟩⟩

theorem affineSphere_neg_radius {A : AffineSubspace ℝ (Eucl n)} {c : Eucl n} {r : ℝ}
    (hr : r < 0) : affineSphere A c r = ∅ := by
  ext x; simp only [mem_affineSphere_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _; linarith [norm_nonneg (x - c)]

private theorem add_smul_mem_affineSphere {A : AffineSubspace ℝ (Eucl n)} {c w : Eucl n} {r s : ℝ}
    (hc : c ∈ A) (hw_mem : w ∈ A.direction) (hw_norm : ‖w‖ = 1) (hs : |s| = r) :
    c + s • w ∈ affineSphere A c r := by
  rw [mem_affineSphere_iff]; refine ⟨?_, by simp [norm_smul, hw_norm, hs]⟩
  have h := AffineSubspace.vadd_mem_of_mem_direction (A.direction.smul_mem s hw_mem) hc
  rwa [vadd_eq_add, add_comm] at h

private theorem unit_dir_of_finrank_pos {D : Submodule ℝ (Eucl n)}
    (hpos : 0 < Module.finrank ℝ ↥D) : ∃ w ∈ D, ‖w‖ = 1 := by
  have hnt : Nontrivial ↥D := Module.finrank_pos_iff.mp hpos
  obtain ⟨⟨v, hv⟩, hv_ne⟩ := exists_ne (0 : ↥D)
  exact ⟨‖v‖⁻¹ • v, D.smul_mem _ hv,
    by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr fun h ↦ hv_ne (Subtype.ext h))]⟩

private theorem add_smul_ne_sub_smul {c w : Eucl n} {r : ℝ} (hr : 0 < r) (hw : ‖w‖ = 1) :
    c + r • w ≠ c - r • w := by
  intro heq
  have hnorm : ‖(2 * r) • w‖ = 0 := by
    rw [show (2 * r) • w = (c + r • w) - (c - r • w) by module, heq, sub_self, norm_zero]
  rw [norm_smul, Real.norm_eq_abs, hw, mul_one, abs_of_pos (by linarith)] at hnorm; linarith

theorem affineSphere_eq_pair_of_unit {A : AffineSubspace ℝ (Eucl n)} {c w : Eucl n} {r : ℝ}
    (hc : c ∈ A) (hr : 0 < r) (hdim : Module.finrank ℝ A.direction = 1)
    (hw_mem : w ∈ A.direction) (hw_norm : ‖w‖ = 1) :
    affineSphere A c r = {c + r • w, c - r • w} := by
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hspan_eq : Submodule.span ℝ {w} = A.direction := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem))
    (by rw [finrank_span_singleton hw_ne, hdim])
  ext x; simp only [mem_affineSphere_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxA, hnorm⟩
    have hdir : x - c ∈ Submodule.span ℝ {w} := by
      rw [hspan_eq]; simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hxA hc
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hdir
    rcases (abs_eq hr.le).mp (by simpa [← ht, norm_smul, hw_norm] using hnorm) with rfl | rfl
    · left; rw [← eq_add_of_sub_eq' ht.symm]
    · right; rw [sub_eq_add_neg, ← neg_smul, ← eq_add_of_sub_eq' ht.symm]
  · rintro (rfl | rfl)
    · exact (mem_affineSphere_iff.mp
        (add_smul_mem_affineSphere hc hw_mem hw_norm (abs_of_pos hr)))
    · simpa [sub_eq_add_neg, neg_smul] using mem_affineSphere_iff.mp
        (add_smul_mem_affineSphere hc hw_mem hw_norm (s := -r) (by simp [abs_of_pos hr]))

theorem exists_pair_eq_affineSphere_of_finrank_eq_one {A : AffineSubspace ℝ (Eucl n)} {c : Eucl n}
    {r : ℝ} (hc : c ∈ A) (hr : 0 < r) (hdim : Module.finrank ℝ A.direction = 1) :
    ∃ p q : Eucl n, p ≠ q ∧ affineSphere A c r = {p, q} := by
  have hpos : 0 < Module.finrank ℝ ↥A.direction := by omega
  obtain ⟨w, hw_mem, hw_norm⟩ := unit_dir_of_finrank_pos hpos
  exact ⟨c + r • w, c - r • w, add_smul_ne_sub_smul hr hw_norm,
    affineSphere_eq_pair_of_unit hc hr hdim hw_mem hw_norm⟩

theorem nontrivial_affineSphere {A : AffineSubspace ℝ (Eucl n)} {c : Eucl n} {r : ℝ}
    (hc : c ∈ A) (hr : 0 < r) (hdim : 0 < Module.finrank ℝ A.direction) :
    (affineSphere A c r).Nontrivial := by
  obtain ⟨w, hw_mem, hw_norm⟩ := unit_dir_of_finrank_pos hdim
  exact ⟨c + r • w, add_smul_mem_affineSphere hc hw_mem hw_norm (abs_of_pos hr), c - r • w,
    by simpa [sub_eq_add_neg, neg_smul] using
      add_smul_mem_affineSphere hc hw_mem hw_norm (s := -r) (by simp [abs_of_pos hr]),
    add_smul_ne_sub_smul hr hw_norm⟩

theorem affineSpan_affineSphere_eq {A : AffineSubspace ℝ (Eucl n)} {c : Eucl n} {r : ℝ}
    (hc : c ∈ A) (hr : 0 < r) (hdim : 0 < Module.finrank ℝ A.direction) :
    affineSpan ℝ (affineSphere A c r) = A := by
  refine le_antisymm (affineSpan_le.mpr fun x hx ↦ (mem_affineSphere_iff.mp hx).1) ?_
  obtain ⟨w, hw_mem, hw_norm⟩ := unit_dir_of_finrank_pos hdim
  have hp := add_smul_mem_affineSphere hc hw_mem hw_norm (abs_of_pos hr)
  have hq : c - r • w ∈ affineSphere A c r := by
    simpa [sub_eq_add_neg, neg_smul] using
      add_smul_mem_affineSphere hc hw_mem hw_norm (s := -r) (by simp [abs_of_pos hr])
  have hc_span : c ∈ affineSpan ℝ (affineSphere A c r) := by
    have hmem := AffineMap.lineMap_mem (1 / 2 : ℝ)
      (subset_affineSpan ℝ _ hp) (subset_affineSpan ℝ _ hq)
    rwa [AffineMap.lineMap_apply_module,
      show (1 - 1 / 2 : ℝ) • (c + r • w) + (1 / 2 : ℝ) • (c - r • w) = c by module] at hmem
  intro x hxA
  by_cases hxc : x = c
  · exact hxc ▸ hc_span
  · let d := x - c
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr hxc
    have hd_mem : d ∈ A.direction := by
      simpa [d, vsub_eq_sub] using AffineSubspace.vsub_mem_direction hxA hc
    let d₀ : Eucl n := (r / ‖d‖) • d
    have hcd₀ : c + d₀ ∈ affineSphere A c r := by
      rw [mem_affineSphere_iff]; refine ⟨?_, ?_⟩
      · have h := AffineSubspace.vadd_mem_of_mem_direction
          (A.direction.smul_mem (r / ‖d‖) hd_mem) hc
        rwa [vadd_eq_add, add_comm] at h
      · dsimp only [d₀]
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hr (norm_pos_iff.mpr hd_ne)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd_ne)]
    have hd₀_dir : d₀ ∈ (affineSpan ℝ (affineSphere A c r)).direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ hcd₀) hc_span
    have hd_dir : d ∈ (affineSpan ℝ (affineSphere A c r)).direction := by
      have h1 : (‖d‖ / r) * (r / ‖d‖) = 1 := by
        field_simp [hr.ne', norm_ne_zero_iff.mpr hd_ne]
      have hdeq : d = (‖d‖ / r) • d₀ := by dsimp only [d₀]; rw [smul_smul, h1, one_smul]
      exact hdeq ▸ (affineSpan ℝ (affineSphere A c r)).direction.smul_mem _ hd₀_dir
    have h := AffineSubspace.vadd_mem_of_mem_direction hd_dir hc_span
    simpa [d, vadd_eq_add, add_comm] using h

end AffineSpheres

/-! ## Orthogonal axis-transverse decomposition and quadric helpers -/

section AxisDecomp

variable {n : ℕ}

theorem inner_orth_eq_zero_of_mem_orthogonal {u₀ w : Eucl n} {W : Submodule ℝ (Eucl n)}
    (hW : u₀ ∈ Wᗮ) (hw : w ∈ W) : inner ℝ u₀ w = 0 := by
  rw [real_inner_comm]; exact Submodule.inner_right_of_mem_orthogonal hw hW

theorem norm_sq_smul_add_of_mem_orthogonal {u₀ w : Eucl n} {W : Submodule ℝ (Eucl n)}
    (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) (ξ : ℝ) (hw : w ∈ W) :
    ‖ξ • u₀ + w‖ ^ 2 = ξ ^ 2 + ‖w‖ ^ 2 := by
  have huw : inner ℝ (ξ • u₀) w = 0 := by
    rw [inner_smul_left, inner_orth_eq_zero_of_mem_orthogonal hW hw, mul_zero]
  rw [norm_add_sq_real, huw, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu₀]; ring

theorem mem_mk'_sup_iff_sub_inner_mem {c₀ u₀ x : Eucl n} {W : Submodule ℝ (Eucl n)}
    (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) :
    x ∈ AffineSubspace.mk' c₀ (Submodule.span ℝ {u₀} ⊔ W) ↔
      x - c₀ - inner ℝ u₀ (x - c₀) • u₀ ∈ W := by
  rw [AffineSubspace.mem_mk', vsub_eq_sub]; constructor
  · intro hx
    rcases Submodule.mem_sup.mp hx with ⟨y, hy, w, hw, hyw⟩
    obtain ⟨ξ, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hinner : inner ℝ u₀ (x - c₀) = ξ := by
      rw [← hyw, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu₀,
        inner_orth_eq_zero_of_mem_orthogonal hW hw]; ring
    rw [hinner, ← hyw]; simpa [add_sub_cancel_left] using hw
  · intro hw
    rw [show x - c₀ = inner ℝ u₀ (x - c₀) • u₀ + (x - c₀ - inner ℝ u₀ (x - c₀) • u₀) by module]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩))
      (Submodule.mem_sup_right hw)

theorem existsUnique_decomp_mem_mk'_sup {c₀ u₀ x : Eucl n} {W : Submodule ℝ (Eucl n)}
    (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ)
    (hx : x ∈ AffineSubspace.mk' c₀ (Submodule.span ℝ {u₀} ⊔ W)) :
    ∃! p : ℝ × ↥W, x = c₀ + p.1 • u₀ + (p.2 : Eucl n) := by
  refine ⟨(inner ℝ u₀ (x - c₀), ⟨_, (mem_mk'_sup_iff_sub_inner_mem hu₀ hW).mp hx⟩),
    by dsimp; module, ?_⟩
  rintro ⟨ξ, ⟨w, hw⟩⟩ heq
  have hdiff : x - c₀ = ξ • u₀ + w := by rw [heq]; module
  have hξ : ξ = inner ℝ u₀ (x - c₀) := by
    rw [hdiff, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu₀,
      inner_orth_eq_zero_of_mem_orthogonal hW hw]; ring
  have hw_eq : w = x - c₀ - inner ℝ u₀ (x - c₀) • u₀ := by rw [← hξ, hdiff]; module
  exact Prod.ext hξ (Subtype.ext hw_eq)

private theorem dist_sq_axis_shift {c u₀ x : Eucl n} {W : Submodule ℝ (Eucl n)}
    (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ)
    (hx : x ∈ AffineSubspace.mk' c (Submodule.span ℝ {u₀} ⊔ W)) (s : ℝ) :
    ‖x - (c + s • u₀)‖ ^ 2 =
      (inner ℝ u₀ (x - c) - s) ^ 2 + ‖(x - c) - inner ℝ u₀ (x - c) • u₀‖ ^ 2 := by
  have hw := (mem_mk'_sup_iff_sub_inner_mem hu₀ hW).mp hx
  rw [show x - (c + s • u₀) =
    (inner ℝ u₀ (x - c) - s) • u₀ + (x - c - inner ℝ u₀ (x - c) • u₀) by module]
  exact norm_sq_smul_add_of_mem_orthogonal hu₀ hW _ hw

private def axisQuadric (c u₀ : Eucl n) (W : Submodule ℝ (Eucl n)) (P : ℝ → ℝ → Prop) :
    Set (Eucl n) :=
  {x : Eucl n | ∃ ξ : ℝ, ∃ w ∈ W, x = c + ξ • u₀ + w ∧ P ξ ‖w‖}

private theorem axisQuadric_subset_affineSubspace (c u₀ : Eucl n) (W : Submodule ℝ (Eucl n))
    (P : ℝ → ℝ → Prop) :
    axisQuadric c u₀ W P ⊆ AffineSubspace.mk' c (Submodule.span ℝ {u₀} ⊔ W) := by
  rintro x ⟨ξ, w, hw, rfl, -⟩
  rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
    show c + ξ • u₀ + w - c = ξ • u₀ + w by module]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨ξ, rfl⟩))
    (Submodule.mem_sup_right hw)

private theorem mem_axisQuadric_iff_inner {c u₀ x : Eucl n} {W : Submodule ℝ (Eucl n)}
    {P : ℝ → ℝ → Prop} (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) :
    x ∈ axisQuadric c u₀ W P ↔
      x ∈ AffineSubspace.mk' c (Submodule.span ℝ {u₀} ⊔ W) ∧
        P (inner ℝ u₀ (x - c)) ‖(x - c) - inner ℝ u₀ (x - c) • u₀‖ := by
  constructor
  · rintro ⟨ξ, w, hw, rfl, hP⟩
    refine ⟨axisQuadric_subset_affineSubspace c u₀ W P ⟨ξ, w, hw, rfl, hP⟩, ?_⟩
    have hinner : inner ℝ u₀ (c + ξ • u₀ + w - c) = ξ := by
      rw [show c + ξ • u₀ + w - c = ξ • u₀ + w by module, inner_add_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hu₀, inner_orth_eq_zero_of_mem_orthogonal hW hw]; ring
    rw [hinner, show c + ξ • u₀ + w - c - ξ • u₀ = w by module]; exact hP
  · rintro ⟨hx, hP⟩
    exact ⟨inner ℝ u₀ (x - c), _, (mem_mk'_sup_iff_sub_inner_mem hu₀ hW).mp hx, by module, hP⟩

private theorem axisQuadric_inter_axis {c u₀ : Eucl n} {W : Submodule ℝ (Eucl n)}
    {P : ℝ → ℝ → Prop} (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) :
    axisQuadric c u₀ W P ∩ (AffineSubspace.mk' c (Submodule.span ℝ {u₀}) : Set (Eucl n)) =
      {x : Eucl n | ∃ ξ : ℝ, x = c + ξ • u₀ ∧ P ξ 0} := by
  ext x; simp only [Set.mem_inter_iff, axisQuadric, Set.mem_ofPred_eq, SetLike.mem_coe,
    AffineSubspace.mem_mk', vsub_eq_sub]
  constructor
  · rintro ⟨⟨ξ, w, hw, rfl, hP⟩, haxis⟩
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp haxis
    have hwt : w = (t - ξ) • u₀ := by
      rw [sub_smul, ← (show ξ • u₀ + w = t • u₀ by rw [ht]; module)]; module
    have hw0 : w = 0 := by
      have hnorm := congrArg (inner ℝ u₀) hwt
      rw [inner_orth_eq_zero_of_mem_orthogonal hW hw, inner_smul_right, real_inner_self_eq_norm_sq,
        hu₀, one_pow, mul_one] at hnorm
      rw [hwt, ← hnorm, zero_smul]
    exact ⟨ξ, by rw [hw0, add_zero], by simpa [hw0] using hP⟩
  · rintro ⟨ξ, rfl, hP⟩
    exact ⟨⟨ξ, 0, W.zero_mem, by simp, by simpa using hP⟩,
      Submodule.mem_span_singleton.mpr ⟨ξ, by module⟩⟩

private theorem centralQuadric_inter_axis {c u₀ : Eucl n} {W : Submodule ℝ (Eucl n)}
    {a b ε : ℝ} (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) (ha : a ≠ 0) :
    axisQuadric c u₀ W (fun ξ r ↦ ξ ^ 2 / a ^ 2 + ε * (r ^ 2 / b ^ 2) = 1) ∩
        (AffineSubspace.mk' c (Submodule.span ℝ {u₀}) : Set (Eucl n)) =
      {c + a • u₀, c - a • u₀} := by
  rw [axisQuadric_inter_axis hu₀ hW]; ext x
  simp only [Set.mem_ofPred_eq, zero_pow two_ne_zero, zero_div, mul_zero, add_zero,
    div_eq_one_iff_eq (pow_ne_zero 2 ha), sq_eq_sq_iff_eq_or_eq_neg, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨_, h, hq⟩ ↦ hq.elim (fun h1 ↦ Or.inl (by rw [h, h1]))
      (fun h1 ↦ Or.inr (by rw [h, h1]; module)),
    fun h ↦ h.elim (fun h1 ↦ ⟨a, h1, Or.inl rfl⟩) (fun h1 ↦ ⟨-a, by rw [h1]; module, Or.inr rfl⟩)⟩

private theorem centralQuadric_eq_pair_of_bot {c u₀ : Eucl n} {a b ε : ℝ} (ha : a ≠ 0) :
    axisQuadric c u₀ (⊥ : Submodule ℝ (Eucl n))
        (fun ξ r ↦ ξ ^ 2 / a ^ 2 + ε * (r ^ 2 / b ^ 2) = 1) =
      {c + a • u₀, c - a • u₀} := by
  ext x; simp only [axisQuadric, Set.mem_ofPred_eq, Submodule.mem_bot, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨ξ, w, rfl, rfl, heq⟩
    simp only [norm_zero, zero_pow two_ne_zero, zero_div, mul_zero, add_zero,
      div_eq_one_iff_eq (pow_ne_zero 2 ha), sq_eq_sq_iff_eq_or_eq_neg] at heq
    rcases heq with rfl | rfl <;> [left; right] <;> module
  · rintro (rfl | rfl)
    · exact ⟨a, 0, rfl, by simp, by simp [div_self (pow_ne_zero 2 ha)]⟩
    · exact ⟨-a, 0, rfl, by module, by simp [div_self (pow_ne_zero 2 ha)]⟩

private theorem affineSpan_axisQuadric {c u₀ : Eucl n} {W : Submodule ℝ (Eucl n)}
    {S : Set (Eucl n)} (hSA : S ⊆ AffineSubspace.mk' c (Submodule.span ℝ {u₀} ⊔ W))
    (hc : c ∈ affineSpan ℝ S) (hu₀ : u₀ ∈ (affineSpan ℝ S).direction)
    (hW_dir : ∀ w ∈ W, w ≠ 0 → w ∈ (affineSpan ℝ S).direction) :
    affineSpan ℝ S = AffineSubspace.mk' c (Submodule.span ℝ {u₀} ⊔ W) := by
  refine le_antisymm (affineSpan_le.mpr hSA) fun x hx ↦ ?_
  have hsup : Submodule.span ℝ {u₀} ⊔ W ≤ (affineSpan ℝ S).direction := sup_le
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu₀))
    fun w hw ↦ if hw0 : w = 0 then hw0 ▸ Submodule.zero_mem _ else hW_dir w hw hw0
  rw [AffineSubspace.mem_mk', vsub_eq_sub] at hx
  simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction (hsup hx) hc

private theorem mem_dir_of_symm_pair {c u₀ w : Eucl n} {S : Set (Eucl n)} {ξ r : ℝ}
    (hr : 0 < r) (hw0 : w ≠ 0) (hx₁ : c + ξ • u₀ + (r / ‖w‖) • w ∈ S)
    (hx₂ : c + ξ • u₀ - (r / ‖w‖) • w ∈ S) : w ∈ (affineSpan ℝ S).direction := by
  have hsub :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hx₁) (subset_affineSpan ℝ _ hx₂)
  rw [vsub_eq_sub, show (c + ξ • u₀ + (r / ‖w‖) • w) - (c + ξ • u₀ - (r / ‖w‖) • w) =
    (2 * (r / ‖w‖)) • w by module] at hsub
  have h1 : (‖w‖ / (2 * r)) * (2 * (r / ‖w‖)) = 1 := by
    field_simp [hr.ne', norm_ne_zero_iff.mpr hw0]
  have hsmul := (affineSpan ℝ S).direction.smul_mem (‖w‖ / (2 * r)) hsub
  rwa [smul_smul, h1, one_smul] at hsmul

private theorem centralQuadric_center_and_axis_mem {c u₀ : Eucl n} {S : Set (Eucl n)} {a : ℝ}
    (ha : 0 < a) (hp : c + a • u₀ ∈ S) (hq : c - a • u₀ ∈ S) :
    c ∈ affineSpan ℝ S ∧ u₀ ∈ (affineSpan ℝ S).direction := by
  have hmem :=
    AffineMap.lineMap_mem (1 / 2 : ℝ) (subset_affineSpan ℝ _ hp) (subset_affineSpan ℝ _ hq)
  rw [AffineMap.lineMap_apply_module,
    show (1 - 1 / 2 : ℝ) • (c + a • u₀) + (1 / 2 : ℝ) • (c - a • u₀) = c by module] at hmem
  refine ⟨hmem, ?_⟩
  have ha_dir : a • u₀ ∈ (affineSpan ℝ S).direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hp) hmem
  simpa [smul_smul, inv_mul_cancel₀ ha.ne'] using (affineSpan ℝ S).direction.smul_mem a⁻¹ ha_dir

private theorem centralQuadric_focus_directrix_iff {c u₀ x : Eucl n} {W : Submodule ℝ (Eucl n)}
    {a b ε sgnε : ℝ} (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) (ha : 0 < a) (hb : 0 < b)
    (hε_pos : 0 < ε) (hsgnε : sgnε ^ 2 = 1) (hε_sq : ε ^ 2 = 1 - sgnε * (b / a) ^ 2)
    (hx : x ∈ AffineSubspace.mk' c (Submodule.span ℝ {u₀} ⊔ W)) :
    (inner ℝ u₀ (x - c)) ^ 2 / a ^ 2 +
        sgnε * (‖(x - c) - inner ℝ u₀ (x - c) • u₀‖ ^ 2 / b ^ 2) = 1 ↔
      ‖x - (c + (a * ε) • u₀)‖ = ε * |inner ℝ u₀ (x - c) - a / ε| := by
  set ξ := inner ℝ u₀ (x - c); set w := x - c - ξ • u₀
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hε_pos.le (abs_nonneg _)),
    dist_sq_axis_shift hu₀ hW hx (a * ε), mul_pow, sq_abs,
    show ε ^ 2 * (ξ - a / ε) ^ 2 = (ε * ξ - a) ^ 2 by field_simp [hε_pos.ne']]
  have hε' : a ^ 2 * ε ^ 2 = a ^ 2 - sgnε * b ^ 2 := by rw [hε_sq]; field_simp [ha.ne']
  have halg : (ξ - a * ε) ^ 2 + ‖w‖ ^ 2 - (ε * ξ - a) ^ 2 =
      sgnε * b ^ 2 * (ξ ^ 2 / a ^ 2 + sgnε * (‖w‖ ^ 2 / b ^ 2) - 1) := by
    have hmul : sgnε * b ^ 2 * (ξ ^ 2 / a ^ 2 + sgnε * (‖w‖ ^ 2 / b ^ 2) - 1) =
        sgnε * (b ^ 2 / a ^ 2) * ξ ^ 2 + sgnε ^ 2 * ‖w‖ ^ 2 - sgnε * b ^ 2 := by
      field_simp [ha.ne', hb.ne']
    rw [hmul, hsgnε, one_mul]; field_simp [ha.ne']; nlinarith [hε']
  constructor <;> intro h
  · linarith [show (ξ - a * ε) ^ 2 + ‖w‖ ^ 2 - (ε * ξ - a) ^ 2 = 0 by rw [halg, h]; ring]
  · have h0 : sgnε * b ^ 2 * (ξ ^ 2 / a ^ 2 + sgnε * (‖w‖ ^ 2 / b ^ 2) - 1) = 0 := by
      rw [← halg]; linarith
    have hsgn_ne : sgnε ≠ 0 := by
      intro h0'; rw [h0', zero_pow two_ne_zero] at hsgnε; norm_num at hsgnε
    linarith [(mul_eq_zero.mp h0).resolve_left (mul_ne_zero hsgn_ne (pow_ne_zero 2 hb.ne'))]

private theorem quadric_eq_centralQuadric (c u₀ : Eucl n) (W : Submodule ℝ (Eucl n))
    {c₁ ρ ε : ℝ} (hc₁ : 0 < c₁) (hρ : 0 < ρ) :
    {x : Eucl n | ∃ ξ : ℝ, ∃ w ∈ W, x = c + ξ • u₀ + w ∧ ε * ‖w‖ ^ 2 + c₁ * ξ ^ 2 = ρ} =
      axisQuadric c u₀ W (fun ξ r ↦
        ξ ^ 2 / (Real.sqrt (ρ / c₁)) ^ 2 + ε * (r ^ 2 / (Real.sqrt ρ) ^ 2) = 1) := by
  ext x; simp only [Set.mem_ofPred_eq, axisQuadric]
  refine exists_congr fun ξ ↦ exists_congr fun w ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  rw [Real.sq_sqrt (div_pos hρ hc₁).le, Real.sq_sqrt hρ.le]
  constructor <;> intro h
  · field_simp [hρ.ne', hc₁.ne']; linarith
  · have h' : (c₁ * ξ ^ 2 + ε * ‖w‖ ^ 2) / ρ = 1 := by
      have : ξ ^ 2 / (ρ / c₁) + ε * (‖w‖ ^ 2 / ρ) = (c₁ * ξ ^ 2 + ε * ‖w‖ ^ 2) / ρ := by
        field_simp [hρ.ne', hc₁.ne']
      linarith
    linarith [(div_eq_one_iff_eq hρ.ne').mp h']

end AxisDecomp

/-! ## Prolate spheroids -/

section ProlateSpheroid

variable {n : ℕ}

/-- The prolate spheroid (ellipse when `finrank ℝ W = 1`, two points when `W = ⊥`) with center
`c`, unit axis vector `u₀`, orthogonal transverse subspace `W`, major semiaxis `a`, and minor
semiaxis `b`. -/
def prolateSpheroid (c u₀ : Eucl n) (W : Submodule ℝ (Eucl n)) (a b : ℝ) : Set (Eucl n) :=
  {x : Eucl n | ∃ ξ : ℝ, ∃ w ∈ W, x = c + ξ • u₀ + w ∧ ξ ^ 2 / a ^ 2 + ‖w‖ ^ 2 / b ^ 2 = 1}

/-- The eccentricity `√(1 - (b / a) ^ 2)` of a prolate spheroid. -/
def spheroidEcc (a b : ℝ) : ℝ := Real.sqrt (1 - (b / a) ^ 2)

theorem prolateSpheroid_def (c u₀ : Eucl n) (W : Submodule ℝ (Eucl n)) (a b : ℝ) :
    prolateSpheroid c u₀ W a b = {x : Eucl n | ∃ ξ : ℝ, ∃ w ∈ W,
      x = c + ξ • u₀ + w ∧ ξ ^ 2 / a ^ 2 + ‖w‖ ^ 2 / b ^ 2 = 1} := rfl

theorem spheroidEcc_def (a b : ℝ) : spheroidEcc a b = Real.sqrt (1 - (b / a) ^ 2) := rfl

@[simp, grind =]
theorem mem_prolateSpheroid_iff {c u₀ x : Eucl n} {W : Submodule ℝ (Eucl n)} {a b : ℝ} :
    x ∈ prolateSpheroid c u₀ W a b ↔
      ∃ ξ : ℝ, ∃ w ∈ W, x = c + ξ • u₀ + w ∧ ξ ^ 2 / a ^ 2 + ‖w‖ ^ 2 / b ^ 2 = 1 := Iff.rfl

private theorem prolateSpheroid_eq_axisQuadric (c u₀ : Eucl n) (W : Submodule ℝ (Eucl n))
    (a b : ℝ) : prolateSpheroid c u₀ W a b =
      axisQuadric c u₀ W (fun ξ r ↦ ξ ^ 2 / a ^ 2 + 1 * (r ^ 2 / b ^ 2) = 1) := by
  simp only [prolateSpheroid_def, axisQuadric, one_mul]

theorem prolateSpheroid_subset_affineSubspace (c u₀ : Eucl n) (W : Submodule ℝ (Eucl n))
    (a b : ℝ) : prolateSpheroid c u₀ W a b ⊆ AffineSubspace.mk' c (Submodule.span ℝ {u₀} ⊔ W) := by
  rw [prolateSpheroid_eq_axisQuadric]; exact axisQuadric_subset_affineSubspace c u₀ W _

theorem mem_prolateSpheroid_iff_inner {c u₀ x : Eucl n} {W : Submodule ℝ (Eucl n)} {a b : ℝ}
    (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) :
    x ∈ prolateSpheroid c u₀ W a b ↔ x ∈ AffineSubspace.mk' c (Submodule.span ℝ {u₀} ⊔ W) ∧
      (inner ℝ u₀ (x - c)) ^ 2 / a ^ 2 +
        ‖(x - c) - inner ℝ u₀ (x - c) • u₀‖ ^ 2 / b ^ 2 = 1 := by
  rw [prolateSpheroid_eq_axisQuadric]; simpa only [one_mul] using mem_axisQuadric_iff_inner hu₀ hW

theorem spheroidEcc_pos {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) : 0 < spheroidEcc a b := by
  rw [spheroidEcc_def, Real.sqrt_pos, sub_pos]
  nlinarith [div_nonneg hb (by linarith : 0 ≤ a), (div_lt_one (by linarith : 0 < a)).mpr hba]

theorem spheroidEcc_lt_one {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) : spheroidEcc a b < 1 := by
  rw [spheroidEcc_def, Real.sqrt_lt' zero_lt_one, one_pow]
  linarith [sq_pos_of_pos (div_pos hb (by linarith) : 0 < b / a)]

theorem a_mul_spheroidEcc {a b : ℝ} (ha : 0 < a) :
    a * spheroidEcc a b = Real.sqrt (a ^ 2 - b ^ 2) := by
  calc a * spheroidEcc a b = Real.sqrt (a ^ 2) * Real.sqrt (1 - (b / a) ^ 2) := by
        rw [spheroidEcc_def, Real.sqrt_sq ha.le]
    _ = Real.sqrt (a ^ 2 * (1 - (b / a) ^ 2)) := (Real.sqrt_mul (sq_nonneg a) _).symm
    _ = Real.sqrt (a ^ 2 - b ^ 2) := by congr 1; field_simp [ha.ne']

theorem vertex_mem_prolateSpheroid_of_sq_eq_one {c u₀ : Eucl n} (W : Submodule ℝ (Eucl n))
    {a b sgn : ℝ} (ha : a ≠ 0) (hsgn : sgn ^ 2 = 1) :
    c + (sgn * a) • u₀ ∈ prolateSpheroid c u₀ W a b :=
  ⟨sgn * a, 0, W.zero_mem, by simp, by rw [norm_zero, zero_pow two_ne_zero, zero_div, add_zero,
    mul_pow, hsgn, one_mul, div_self (pow_ne_zero 2 ha)]⟩

theorem pos_vertex_mem_prolateSpheroid {c u₀ : Eucl n} (W : Submodule ℝ (Eucl n)) {a b : ℝ}
    (ha : a ≠ 0) : c + a • u₀ ∈ prolateSpheroid c u₀ W a b := by
  simpa using vertex_mem_prolateSpheroid_of_sq_eq_one W ha (one_pow 2)

theorem neg_vertex_mem_prolateSpheroid {c u₀ : Eucl n} (W : Submodule ℝ (Eucl n)) {a b : ℝ}
    (ha : a ≠ 0) : c - a • u₀ ∈ prolateSpheroid c u₀ W a b := by
  simpa [sub_eq_add_neg, neg_smul] using
    vertex_mem_prolateSpheroid_of_sq_eq_one W (b := b) ha (sgn := -1) (by ring)

theorem prolateSpheroid_inter_axis {c u₀ : Eucl n} {W : Submodule ℝ (Eucl n)} {a b : ℝ}
    (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) (ha : a ≠ 0) :
    prolateSpheroid c u₀ W a b ∩ (AffineSubspace.mk' c (Submodule.span ℝ {u₀}) : Set (Eucl n)) =
      {c + a • u₀, c - a • u₀} := by
  rw [prolateSpheroid_eq_axisQuadric]; exact centralQuadric_inter_axis hu₀ hW ha

theorem prolateSpheroid_eq_pair_of_bot {c u₀ : Eucl n} {a b : ℝ} (ha : a ≠ 0) :
    prolateSpheroid c u₀ (⊥ : Submodule ℝ (Eucl n)) a b = {c + a • u₀, c - a • u₀} := by
  rw [prolateSpheroid_eq_axisQuadric]; exact centralQuadric_eq_pair_of_bot ha

/-- Bifocal characterization of a prolate spheroid: for `x` in `c + ℝ u₀ + W`, `x` lies on the
prolate spheroid iff `‖x - f₊‖ + ‖x - f₋‖ = 2 * a`. -/
theorem mem_prolateSpheroid_iff_dist_add_dist {c u₀ x : Eucl n} {W : Submodule ℝ (Eucl n)}
    {a b : ℝ} (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) (hb : 0 < b) (hba : b ≤ a)
    (hx : x ∈ AffineSubspace.mk' c (Submodule.span ℝ {u₀} ⊔ W)) :
    x ∈ prolateSpheroid c u₀ W a b ↔
      ‖x - (c + (a * spheroidEcc a b) • u₀)‖ +
        ‖x - (c - (a * spheroidEcc a b) • u₀)‖ = 2 * a := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  let f := a * spheroidEcc a b
  have hf_eq : f = Real.sqrt (a ^ 2 - b ^ 2) := a_mul_spheroidEcc ha
  have hf_sq : f ^ 2 = a ^ 2 - b ^ 2 := by rw [hf_eq, Real.sq_sqrt (by nlinarith)]
  have hf_le : f ≤ a := by nlinarith [sq_nonneg b]
  rw [mem_prolateSpheroid_iff_inner hu₀ hW]; simp only [hx, true_and]
  set ξ := inner ℝ u₀ (x - c); set w := x - c - ξ • u₀
  have hr₁_sq : ‖x - (c + f • u₀)‖ ^ 2 = (ξ - f) ^ 2 + ‖w‖ ^ 2 :=
    dist_sq_axis_shift hu₀ hW hx f
  have hr₂_sq : ‖x - (c - f • u₀)‖ ^ 2 = (ξ + f) ^ 2 + ‖w‖ ^ 2 := by
    have h := dist_sq_axis_shift hu₀ hW hx (-f)
    rwa [show c + (-f) • u₀ = c - f • u₀ by module, sub_neg_eq_add] at h
  set r₁ := ‖x - (c + f • u₀)‖; set r₂ := ‖x - (c - f • u₀)‖
  constructor
  · intro heq
    have hw_sq : ‖w‖ ^ 2 = b ^ 2 * (1 - ξ ^ 2 / a ^ 2) := by
      have : ‖w‖ ^ 2 / b ^ 2 = 1 - ξ ^ 2 / a ^ 2 := by linarith
      rw [← this]; field_simp [hb.ne']
    have hξ_le : |ξ| ≤ a := by
      have h1 : ξ ^ 2 / a ^ 2 ≤ 1 := by linarith [div_nonneg (sq_nonneg ‖w‖) (sq_nonneg b)]
      simpa [abs_of_pos ha] using sq_le_sq.mp ((div_le_one (sq_pos_of_pos ha)).mp h1)
    have hfa_abs : |f * ξ| ≤ a ^ 2 := by
      rw [abs_mul, abs_of_nonneg (hf_eq ▸ Real.sqrt_nonneg _), sq]
      exact mul_le_mul hf_le hξ_le (abs_nonneg _) ha.le
    have hsign₁ : 0 ≤ a - f / a * ξ := by
      rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ ha]; linarith [(abs_le.mp hfa_abs).2]
    have hsign₂ : 0 ≤ a + f / a * ξ := by
      have : -(a : ℝ) ≤ f / a * ξ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ha]; linarith [(abs_le.mp hfa_abs).1]
      linarith
    have hr₁ : r₁ = a - f / a * ξ := (sq_eq_sq₀ (norm_nonneg _) hsign₁).mp (by
      rw [hr₁_sq, hw_sq]; field_simp [ha.ne']; nlinarith [hf_sq])
    have hr₂ : r₂ = a + f / a * ξ := (sq_eq_sq₀ (norm_nonneg _) hsign₂).mp (by
      rw [hr₂_sq, hw_sq]; field_simp [ha.ne']; nlinarith [hf_sq])
    linarith
  · intro hsum
    have hdiff_sq : (r₂ - r₁) * (r₂ + r₁) = 4 * f * ξ := by linarith [hr₂_sq, hr₁_sq]
    have hdiff : r₂ - r₁ = 2 * (f / a * ξ) := by
      rw [show r₂ + r₁ = 2 * a by linarith] at hdiff_sq; field_simp [ha.ne']; linarith
    have hsq₁ : (ξ - f) ^ 2 + ‖w‖ ^ 2 = (a - f / a * ξ) ^ 2 := by
      rw [← hr₁_sq, show r₁ = a - f / a * ξ by linarith]
    have key : b ^ 2 * ξ ^ 2 + a ^ 2 * ‖w‖ ^ 2 = a ^ 2 * b ^ 2 := by
      have h1 : a ^ 2 * ((ξ - f) ^ 2 + ‖w‖ ^ 2) = (a ^ 2 - f * ξ) ^ 2 := by
        rw [hsq₁]; field_simp [ha.ne']
      nlinarith [hf_sq]
    field_simp [ha.ne', hb.ne']; linarith

/-- Focus-directrix characterization of a prolate spheroid for `0 < b < a`. -/
theorem mem_prolateSpheroid_iff_focus_directrix {c u₀ x : Eucl n} {W : Submodule ℝ (Eucl n)}
    {a b : ℝ} (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) (hb : 0 < b) (hba : b < a)
    (hx : x ∈ AffineSubspace.mk' c (Submodule.span ℝ {u₀} ⊔ W)) :
    x ∈ prolateSpheroid c u₀ W a b ↔
      ‖x - (c + (a * spheroidEcc a b) • u₀)‖ =
        spheroidEcc a b * |inner ℝ u₀ (x - c) - a / spheroidEcc a b| := by
  have ha : 0 < a := lt_trans hb hba
  have hε_sq : (spheroidEcc a b) ^ 2 = 1 - 1 * (b / a) ^ 2 := by
    rw [spheroidEcc_def, one_mul, Real.sq_sqrt]
    nlinarith [div_nonneg hb.le ha.le, (div_lt_one ha).mpr hba]
  rw [mem_prolateSpheroid_iff_inner hu₀ hW]; simp only [hx, true_and]
  simpa only [one_mul] using centralQuadric_focus_directrix_iff hu₀ hW ha hb
    (spheroidEcc_pos hb.le hba) (one_pow 2) hε_sq hx

theorem affineSpan_prolateSpheroid {c u₀ : Eucl n} {W : Submodule ℝ (Eucl n)} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    affineSpan ℝ (prolateSpheroid c u₀ W a b) =
      AffineSubspace.mk' c (Submodule.span ℝ {u₀} ⊔ W) := by
  obtain ⟨hc_span, hu₀_dir⟩ := centralQuadric_center_and_axis_mem ha
    (pos_vertex_mem_prolateSpheroid (c := c) (u₀ := u₀) W (b := b) ha.ne')
    (neg_vertex_mem_prolateSpheroid W ha.ne')
  refine affineSpan_axisQuadric (prolateSpheroid_subset_affineSubspace c u₀ W a b)
    hc_span hu₀_dir fun w hw hw0 ↦ ?_
  have hw₀_norm : ‖(b / ‖w‖) • w‖ = b := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hb (norm_pos_iff.mpr hw0)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw0)]
  have hp : c + (0 : ℝ) • u₀ + (b / ‖w‖) • w ∈ prolateSpheroid c u₀ W a b :=
    ⟨0, (b / ‖w‖) • w, W.smul_mem (b / ‖w‖) hw, rfl,
      by simp [hw₀_norm, div_self (pow_ne_zero 2 hb.ne')]⟩
  have hq : c + (0 : ℝ) • u₀ - (b / ‖w‖) • w ∈ prolateSpheroid c u₀ W a b :=
    ⟨0, -((b / ‖w‖) • w), W.neg_mem (W.smul_mem (b / ‖w‖) hw), by module,
      by rw [norm_neg, hw₀_norm, div_self (pow_ne_zero 2 hb.ne'), zero_pow two_ne_zero,
        zero_div, zero_add]⟩
  exact mem_dir_of_symm_pair hb hw0 hp hq

theorem quadric_eq_prolateSpheroid (c u₀ : Eucl n) (W : Submodule ℝ (Eucl n)) {c₁ ρ : ℝ}
    (hc₁ : 0 < c₁) (hρ : 0 < ρ) :
    {x : Eucl n | ∃ ξ : ℝ, ∃ w ∈ W, x = c + ξ • u₀ + w ∧ ‖w‖ ^ 2 + c₁ * ξ ^ 2 = ρ} =
      prolateSpheroid c u₀ W (Real.sqrt (ρ / c₁)) (Real.sqrt ρ) := by
  rw [prolateSpheroid_eq_axisQuadric]
  simpa only [one_mul] using quadric_eq_centralQuadric c u₀ W hc₁ hρ (ε := 1)

end ProlateSpheroid

/-! ## Two-sheeted hyperboloids of revolution -/

section TwoSheetHyperboloid

variable {n : ℕ}

/-- The two-sheeted hyperboloid of revolution (hyperbola when `finrank ℝ W = 1`, two points when
`W = ⊥`) with center `c`, unit axis vector `u₀`, orthogonal transverse subspace `W`, major
semiaxis `a`, and minor semiaxis `b`. -/
def twoSheetHyperboloid (c u₀ : Eucl n) (W : Submodule ℝ (Eucl n)) (a b : ℝ) : Set (Eucl n) :=
  {x : Eucl n | ∃ ξ : ℝ, ∃ w ∈ W, x = c + ξ • u₀ + w ∧ ξ ^ 2 / a ^ 2 - ‖w‖ ^ 2 / b ^ 2 = 1}

/-- The positive sheet (`⟨u₀, x - c⟩ ≥ 0`) of a two-sheeted hyperboloid. -/
def twoSheetHyperboloidPos (c u₀ : Eucl n) (W : Submodule ℝ (Eucl n)) (a b : ℝ) :
    Set (Eucl n) :=
  {x ∈ twoSheetHyperboloid c u₀ W a b | 0 ≤ inner ℝ u₀ (x - c)}

/-- The negative sheet (`⟨u₀, x - c⟩ ≤ 0`) of a two-sheeted hyperboloid. -/
def twoSheetHyperboloidNeg (c u₀ : Eucl n) (W : Submodule ℝ (Eucl n)) (a b : ℝ) : Set (Eucl n) :=
  {x ∈ twoSheetHyperboloid c u₀ W a b | inner ℝ u₀ (x - c) ≤ 0}

/-- The eccentricity `√(1 + (b / a) ^ 2)` of a two-sheeted hyperboloid of revolution. -/
def hyperboloidEcc (a b : ℝ) : ℝ := Real.sqrt (1 + (b / a) ^ 2)

theorem twoSheetHyperboloid_def (c u₀ : Eucl n) (W : Submodule ℝ (Eucl n)) (a b : ℝ) :
    twoSheetHyperboloid c u₀ W a b =
      {x : Eucl n | ∃ ξ : ℝ, ∃ w ∈ W, x = c + ξ • u₀ + w ∧ ξ ^ 2 / a ^ 2 - ‖w‖ ^ 2 / b ^ 2 = 1} :=
  rfl

theorem hyperboloidEcc_def (a b : ℝ) : hyperboloidEcc a b = Real.sqrt (1 + (b / a) ^ 2) := rfl

@[simp, grind =]
theorem mem_twoSheetHyperboloid_iff {c u₀ x : Eucl n} {W : Submodule ℝ (Eucl n)} {a b : ℝ} :
    x ∈ twoSheetHyperboloid c u₀ W a b ↔
      ∃ ξ : ℝ, ∃ w ∈ W, x = c + ξ • u₀ + w ∧ ξ ^ 2 / a ^ 2 - ‖w‖ ^ 2 / b ^ 2 = 1 := Iff.rfl

@[simp, grind =]
theorem mem_twoSheetHyperboloidPos_iff {c u₀ x : Eucl n} {W : Submodule ℝ (Eucl n)} {a b : ℝ} :
    x ∈ twoSheetHyperboloidPos c u₀ W a b ↔
      x ∈ twoSheetHyperboloid c u₀ W a b ∧ 0 ≤ inner ℝ u₀ (x - c) := Iff.rfl

@[simp, grind =]
theorem mem_twoSheetHyperboloidNeg_iff {c u₀ x : Eucl n} {W : Submodule ℝ (Eucl n)} {a b : ℝ} :
    x ∈ twoSheetHyperboloidNeg c u₀ W a b ↔
      x ∈ twoSheetHyperboloid c u₀ W a b ∧ inner ℝ u₀ (x - c) ≤ 0 := Iff.rfl

private theorem twoSheetHyperboloid_eq_axisQuadric (c u₀ : Eucl n) (W : Submodule ℝ (Eucl n))
    (a b : ℝ) :
    twoSheetHyperboloid c u₀ W a b =
      axisQuadric c u₀ W (fun ξ r ↦ ξ ^ 2 / a ^ 2 + (-1) * (r ^ 2 / b ^ 2) = 1) := by
  simp only [twoSheetHyperboloid_def, axisQuadric, neg_one_mul, ← sub_eq_add_neg]

theorem twoSheetHyperboloid_subset_affineSubspace (c u₀ : Eucl n) (W : Submodule ℝ (Eucl n))
    (a b : ℝ) :
    twoSheetHyperboloid c u₀ W a b ⊆ AffineSubspace.mk' c (Submodule.span ℝ {u₀} ⊔ W) := by
  rw [twoSheetHyperboloid_eq_axisQuadric]; exact axisQuadric_subset_affineSubspace c u₀ W _

theorem mem_twoSheetHyperboloid_iff_inner {c u₀ x : Eucl n} {W : Submodule ℝ (Eucl n)} {a b : ℝ}
    (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) :
    x ∈ twoSheetHyperboloid c u₀ W a b ↔
      x ∈ AffineSubspace.mk' c (Submodule.span ℝ {u₀} ⊔ W) ∧
        (inner ℝ u₀ (x - c)) ^ 2 / a ^ 2 -
          ‖(x - c) - inner ℝ u₀ (x - c) • u₀‖ ^ 2 / b ^ 2 = 1 := by
  rw [twoSheetHyperboloid_eq_axisQuadric]
  simpa only [neg_one_mul, ← sub_eq_add_neg] using mem_axisQuadric_iff_inner hu₀ hW

theorem one_lt_hyperboloidEcc {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : 1 < hyperboloidEcc a b := by
  rw [hyperboloidEcc_def, Real.lt_sqrt zero_le_one, one_pow, lt_add_iff_pos_right]
  exact sq_pos_of_ne_zero (div_ne_zero hb ha)

theorem a_mul_hyperboloidEcc {a b : ℝ} (ha : 0 < a) :
    a * hyperboloidEcc a b = Real.sqrt (a ^ 2 + b ^ 2) := by
  calc a * hyperboloidEcc a b = Real.sqrt (a ^ 2) * Real.sqrt (1 + (b / a) ^ 2) := by
        rw [hyperboloidEcc_def, Real.sqrt_sq ha.le]
    _ = Real.sqrt (a ^ 2 * (1 + (b / a) ^ 2)) := (Real.sqrt_mul (sq_nonneg a) _).symm
    _ = Real.sqrt (a ^ 2 + b ^ 2) := by congr 1; field_simp [ha.ne']

theorem vertex_mem_twoSheetHyperboloid_of_sq_eq_one {c u₀ : Eucl n} (W : Submodule ℝ (Eucl n))
    {a b sgn : ℝ} (ha : a ≠ 0) (hsgn : sgn ^ 2 = 1) :
    c + (sgn * a) • u₀ ∈ twoSheetHyperboloid c u₀ W a b :=
  ⟨sgn * a, 0, W.zero_mem, by simp, by rw [norm_zero, zero_pow two_ne_zero, zero_div, sub_zero,
    mul_pow, hsgn, one_mul, div_self (pow_ne_zero 2 ha)]⟩

theorem pos_vertex_mem_twoSheetHyperboloid {c u₀ : Eucl n} (W : Submodule ℝ (Eucl n)) {a b : ℝ}
    (ha : a ≠ 0) : c + a • u₀ ∈ twoSheetHyperboloid c u₀ W a b := by
  simpa using vertex_mem_twoSheetHyperboloid_of_sq_eq_one W ha (one_pow 2)

theorem neg_vertex_mem_twoSheetHyperboloid {c u₀ : Eucl n} (W : Submodule ℝ (Eucl n)) {a b : ℝ}
    (ha : a ≠ 0) : c - a • u₀ ∈ twoSheetHyperboloid c u₀ W a b := by
  simpa [sub_eq_add_neg, neg_smul] using
    vertex_mem_twoSheetHyperboloid_of_sq_eq_one W (b := b) ha (sgn := -1) (by ring)

theorem twoSheetHyperboloid_inter_axis {c u₀ : Eucl n} {W : Submodule ℝ (Eucl n)} {a b : ℝ}
    (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) (ha : a ≠ 0) :
    twoSheetHyperboloid c u₀ W a b ∩ (AffineSubspace.mk' c (Submodule.span ℝ {u₀}) : Set (Eucl n)) =
      {c + a • u₀, c - a • u₀} := by
  rw [twoSheetHyperboloid_eq_axisQuadric]; exact centralQuadric_inter_axis hu₀ hW ha

theorem twoSheetHyperboloid_eq_pair_of_bot {c u₀ : Eucl n} {a b : ℝ} (ha : a ≠ 0) :
    twoSheetHyperboloid c u₀ (⊥ : Submodule ℝ (Eucl n)) a b = {c + a • u₀, c - a • u₀} := by
  rw [twoSheetHyperboloid_eq_axisQuadric]; exact centralQuadric_eq_pair_of_bot ha

theorem twoSheetHyperboloidPos_union_neg (c u₀ : Eucl n) (W : Submodule ℝ (Eucl n)) (a b : ℝ) :
    twoSheetHyperboloidPos c u₀ W a b ∪ twoSheetHyperboloidNeg c u₀ W a b =
      twoSheetHyperboloid c u₀ W a b := by
  ext x; simp only [Set.mem_union, mem_twoSheetHyperboloidPos_iff, mem_twoSheetHyperboloidNeg_iff]
  exact ⟨fun h ↦ h.elim And.left And.left,
    fun hx ↦ (le_total 0 (inner ℝ u₀ (x - c))).imp (⟨hx, ·⟩) (⟨hx, ·⟩)⟩

theorem a_le_inner_of_mem_twoSheetHyperboloidPos {c u₀ x : Eucl n} {W : Submodule ℝ (Eucl n)}
    {a b : ℝ} (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) (ha : 0 < a)
    (hx : x ∈ twoSheetHyperboloidPos c u₀ W a b) : a ≤ inner ℝ u₀ (x - c) := by
  have heq := ((mem_twoSheetHyperboloid_iff_inner hu₀ hW).mp hx.1).2
  have hge1 : 1 ≤ (inner ℝ u₀ (x - c)) ^ 2 / a ^ 2 := by
    linarith [div_nonneg (sq_nonneg ‖x - c - inner ℝ u₀ (x - c) • u₀‖) (sq_nonneg b)]
  nlinarith [(one_le_div (sq_pos_of_pos ha)).mp hge1, hx.2]

theorem inner_le_neg_a_of_mem_twoSheetHyperboloidNeg {c u₀ x : Eucl n} {W : Submodule ℝ (Eucl n)}
    {a b : ℝ} (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) (ha : 0 < a)
    (hx : x ∈ twoSheetHyperboloidNeg c u₀ W a b) : inner ℝ u₀ (x - c) ≤ -a := by
  have heq := ((mem_twoSheetHyperboloid_iff_inner hu₀ hW).mp hx.1).2
  have hge1 : 1 ≤ (inner ℝ u₀ (x - c)) ^ 2 / a ^ 2 := by
    linarith [div_nonneg (sq_nonneg ‖x - c - inner ℝ u₀ (x - c) • u₀‖) (sq_nonneg b)]
  nlinarith [(one_le_div (sq_pos_of_pos ha)).mp hge1, hx.2]

theorem disjoint_twoSheetHyperboloidPos_neg {c u₀ : Eucl n} {W : Submodule ℝ (Eucl n)} {a b : ℝ}
    (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) (ha : 0 < a) :
    Disjoint (twoSheetHyperboloidPos c u₀ W a b) (twoSheetHyperboloidNeg c u₀ W a b) := by
  rw [Set.disjoint_left]; intro x hxP hxN
  linarith [a_le_inner_of_mem_twoSheetHyperboloidPos hu₀ hW ha hxP,
    inner_le_neg_a_of_mem_twoSheetHyperboloidNeg hu₀ hW ha hxN]

/-- Bifocal characterization of a two-sheeted hyperboloid of revolution: for `x` in
`c + ℝ u₀ + W`, `x` lies on the hyperboloid iff `|‖x - f₊‖ - ‖x - f₋‖| = 2 * a`. -/
theorem mem_twoSheetHyperboloid_iff_abs_dist_sub_dist {c u₀ x : Eucl n}
    {W : Submodule ℝ (Eucl n)} {a b : ℝ} (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) (ha : 0 < a)
    (hb : 0 < b) (hx : x ∈ AffineSubspace.mk' c (Submodule.span ℝ {u₀} ⊔ W)) :
    x ∈ twoSheetHyperboloid c u₀ W a b ↔
      |‖x - (c + (a * hyperboloidEcc a b) • u₀)‖ -
        ‖x - (c - (a * hyperboloidEcc a b) • u₀)‖| = 2 * a := by
  let f := a * hyperboloidEcc a b
  have hf_eq : f = Real.sqrt (a ^ 2 + b ^ 2) := a_mul_hyperboloidEcc ha
  have hf_sq : f ^ 2 = a ^ 2 + b ^ 2 := by rw [hf_eq, Real.sq_sqrt (by positivity)]
  have hf_gt : a < f := by rw [hf_eq, Real.lt_sqrt ha.le]; linarith [sq_pos_of_pos hb]
  rw [mem_twoSheetHyperboloid_iff_inner hu₀ hW]; simp only [hx, true_and]
  set ξ := inner ℝ u₀ (x - c); set w := x - c - ξ • u₀
  have hr₁_sq : ‖x - (c + f • u₀)‖ ^ 2 = (ξ - f) ^ 2 + ‖w‖ ^ 2 :=
    dist_sq_axis_shift hu₀ hW hx f
  have hr₂_sq : ‖x - (c - f • u₀)‖ ^ 2 = (ξ + f) ^ 2 + ‖w‖ ^ 2 := by
    have h := dist_sq_axis_shift hu₀ hW hx (-f)
    rwa [show c + (-f) • u₀ = c - f • u₀ by module, sub_neg_eq_add] at h
  set r₁ := ‖x - (c + f • u₀)‖; set r₂ := ‖x - (c - f • u₀)‖
  constructor
  · intro heq
    have hw_sq : ‖w‖ ^ 2 = b ^ 2 * (ξ ^ 2 / a ^ 2 - 1) := by
      have : ‖w‖ ^ 2 / b ^ 2 = ξ ^ 2 / a ^ 2 - 1 := by linarith
      rw [← this]; field_simp [hb.ne']
    have hsq₁ : r₁ ^ 2 = (f / a * ξ - a) ^ 2 := by
      rw [hr₁_sq, hw_sq]; field_simp [ha.ne']; nlinarith [hf_sq]
    have hsq₂ : r₂ ^ 2 = (f / a * ξ + a) ^ 2 := by
      rw [hr₂_sq, hw_sq]; field_simp [ha.ne']; nlinarith [hf_sq]
    have hge_a : a ≤ |ξ| := by
      have h1 : 1 ≤ ξ ^ 2 / a ^ 2 := by linarith [div_nonneg (sq_nonneg ‖w‖) (sq_nonneg b)]
      simpa [abs_of_pos ha] using sq_le_sq.mp ((one_le_div (sq_pos_of_pos ha)).mp h1)
    rcases le_or_gt 0 ξ with hξ | hξ
    · have hξa : a ≤ ξ := by rwa [abs_of_nonneg hξ] at hge_a
      have h1 : 0 ≤ f / a * ξ - a := by
        have hfa := mul_le_mul_of_nonneg_left hξa (div_nonneg (le_trans ha.le hf_gt.le) ha.le)
        rw [div_mul_cancel₀ _ ha.ne'] at hfa; linarith
      have h2 : 0 ≤ f / a * ξ + a := by
        linarith [mul_nonneg (div_nonneg (le_trans ha.le hf_gt.le) ha.le) hξ]
      have hr₁ : r₁ = f / a * ξ - a := (sq_eq_sq₀ (norm_nonneg _) h1).mp hsq₁
      have hr₂ : r₂ = f / a * ξ + a := (sq_eq_sq₀ (norm_nonneg _) h2).mp hsq₂
      rw [hr₁, hr₂, show f / a * ξ - a - (f / a * ξ + a) = -(2 * a) by ring, abs_neg,
        abs_of_pos (by linarith)]
    · have hξa : ξ ≤ -a := by rw [abs_of_neg hξ] at hge_a; linarith
      have h1 : 0 ≤ a - f / a * ξ := by
        linarith [mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg (le_trans ha.le hf_gt.le) ha.le) hξ.le]
      have h2 : 0 ≤ -(f / a * ξ + a) := by
        have hfa := mul_le_mul_of_nonneg_left hξa (div_nonneg (le_trans ha.le hf_gt.le) ha.le)
        rw [show f / a * (-a) = -f by field_simp [ha.ne']] at hfa; linarith
      have hr₁ : r₁ = a - f / a * ξ := (sq_eq_sq₀ (norm_nonneg _) h1).mp (by rw [hsq₁]; ring)
      have hr₂ : r₂ = -(f / a * ξ + a) := (sq_eq_sq₀ (norm_nonneg _) h2).mp (by rw [hsq₂]; ring)
      rw [hr₁, hr₂, show (a - f / a * ξ) - -(f / a * ξ + a) = 2 * a by ring,
        abs_of_pos (by linarith)]
  · intro habs
    have hdiff_sq : (r₂ - r₁) * (r₂ + r₁) = 4 * f * ξ := by linarith [hr₂_sq, hr₁_sq]
    have hsq₁ : r₁ ^ 2 = (f / a * ξ - a) ^ 2 := by
      rcases (abs_eq (by linarith : 0 ≤ 2 * a)).mp habs with hpos | hneg
      · have hsum : r₂ + r₁ = -(2 * (f / a * ξ)) := by
          rw [show r₂ - r₁ = -(2 * a) by linarith] at hdiff_sq
          field_simp [ha.ne']; linarith
        rw [show r₁ = a - f / a * ξ by linarith]; ring
      · have hsum : r₂ + r₁ = 2 * (f / a * ξ) := by
          rw [show r₂ - r₁ = 2 * a by linarith] at hdiff_sq
          field_simp [ha.ne']; linarith
        rw [show r₁ = f / a * ξ - a by linarith]
    have key : b ^ 2 * ξ ^ 2 - a ^ 2 * ‖w‖ ^ 2 = a ^ 2 * b ^ 2 := by
      have h1 : a ^ 2 * ((ξ - f) ^ 2 + ‖w‖ ^ 2) = (f * ξ - a ^ 2) ^ 2 := by
        rw [← hr₁_sq, hsq₁]; field_simp [ha.ne']
      nlinarith [hf_sq]
    field_simp [ha.ne', hb.ne']; linarith

/-- Focus-directrix characterization of a two-sheeted hyperboloid of revolution. -/
theorem mem_twoSheetHyperboloid_iff_focus_directrix {c u₀ x : Eucl n}
    {W : Submodule ℝ (Eucl n)} {a b : ℝ} (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) (ha : 0 < a)
    (hb : 0 < b) (hx : x ∈ AffineSubspace.mk' c (Submodule.span ℝ {u₀} ⊔ W)) :
    x ∈ twoSheetHyperboloid c u₀ W a b ↔
      ‖x - (c + (a * hyperboloidEcc a b) • u₀)‖ =
        hyperboloidEcc a b * |inner ℝ u₀ (x - c) - a / hyperboloidEcc a b| := by
  have hε_pos : 0 < hyperboloidEcc a b :=
    lt_trans zero_lt_one (one_lt_hyperboloidEcc ha.ne' hb.ne')
  have hε_sq : (hyperboloidEcc a b) ^ 2 = 1 - (-1) * (b / a) ^ 2 := by
    rw [hyperboloidEcc_def, Real.sq_sqrt (by positivity)]; ring
  rw [mem_twoSheetHyperboloid_iff_inner hu₀ hW]; simp only [hx, true_and]
  simpa only [neg_one_mul, ← sub_eq_add_neg] using centralQuadric_focus_directrix_iff hu₀ hW ha hb
    hε_pos (by ring) hε_sq hx

theorem affineSpan_twoSheetHyperboloid {c u₀ : Eucl n} {W : Submodule ℝ (Eucl n)} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    affineSpan ℝ (twoSheetHyperboloid c u₀ W a b) =
      AffineSubspace.mk' c (Submodule.span ℝ {u₀} ⊔ W) := by
  obtain ⟨hc_span, hu₀_dir⟩ := centralQuadric_center_and_axis_mem ha
    (pos_vertex_mem_twoSheetHyperboloid (c := c) (u₀ := u₀) W (b := b) ha.ne')
    (neg_vertex_mem_twoSheetHyperboloid W ha.ne')
  refine affineSpan_axisQuadric (twoSheetHyperboloid_subset_affineSubspace c u₀ W a b)
    hc_span hu₀_dir fun w hw hw0 ↦ ?_
  have hw₀_norm : ‖(b / ‖w‖) • w‖ = b := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hb (norm_pos_iff.mpr hw0)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw0)]
  have hsq2 : (a * Real.sqrt 2) ^ 2 / a ^ 2 - ‖(b / ‖w‖) • w‖ ^ 2 / b ^ 2 = 1 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two, hw₀_norm, div_self (pow_ne_zero 2 hb.ne')]
    field_simp [ha.ne']; ring
  exact mem_dir_of_symm_pair hb hw0
    ⟨a * Real.sqrt 2, (b / ‖w‖) • w, W.smul_mem (b / ‖w‖) hw, rfl, hsq2⟩
    ⟨a * Real.sqrt 2, -((b / ‖w‖) • w), W.neg_mem (W.smul_mem (b / ‖w‖) hw), by module,
      by rw [norm_neg]; exact hsq2⟩

theorem quadric_eq_twoSheetHyperboloid (c u₀ : Eucl n) (W : Submodule ℝ (Eucl n)) {c₁ ρ : ℝ}
    (hc₁ : 0 < c₁) (hρ : 0 < ρ) :
    {x : Eucl n | ∃ ξ : ℝ, ∃ w ∈ W, x = c + ξ • u₀ + w ∧ c₁ * ξ ^ 2 - ‖w‖ ^ 2 = ρ} =
      twoSheetHyperboloid c u₀ W (Real.sqrt (ρ / c₁)) (Real.sqrt ρ) := by
  rw [twoSheetHyperboloid_eq_axisQuadric]
  simpa only [neg_one_mul, ← sub_eq_add_neg, add_comm (-‖_‖ ^ 2) _] using
    quadric_eq_centralQuadric c u₀ W hc₁ hρ (ε := -1)

end TwoSheetHyperboloid

/-! ## Paraboloids of revolution -/

section ParaboloidRev

variable {n : ℕ}

/-- The paraboloid of revolution (parabola when `finrank ℝ W = 1`, singleton `{v₀}` when `W = ⊥`)
with vertex `v₀`, unit opening-direction vector `u₀`, orthogonal transverse subspace `W`, and
semilatus rectum `p`. -/
def paraboloidRev (v₀ u₀ : Eucl n) (W : Submodule ℝ (Eucl n)) (p : ℝ) : Set (Eucl n) :=
  {x : Eucl n | ∃ ξ : ℝ, ∃ w ∈ W, x = v₀ + ξ • u₀ + w ∧ ‖w‖ ^ 2 = 2 * p * ξ}

theorem paraboloidRev_def (v₀ u₀ : Eucl n) (W : Submodule ℝ (Eucl n)) (p : ℝ) :
    paraboloidRev v₀ u₀ W p = {x : Eucl n | ∃ ξ : ℝ, ∃ w ∈ W,
      x = v₀ + ξ • u₀ + w ∧ ‖w‖ ^ 2 = 2 * p * ξ} := rfl

@[simp, grind =]
theorem mem_paraboloidRev_iff {v₀ u₀ x : Eucl n} {W : Submodule ℝ (Eucl n)} {p : ℝ} :
    x ∈ paraboloidRev v₀ u₀ W p ↔
      ∃ ξ : ℝ, ∃ w ∈ W, x = v₀ + ξ • u₀ + w ∧ ‖w‖ ^ 2 = 2 * p * ξ := Iff.rfl

private theorem paraboloidRev_eq_axisQuadric (v₀ u₀ : Eucl n) (W : Submodule ℝ (Eucl n)) (p : ℝ) :
    paraboloidRev v₀ u₀ W p = axisQuadric v₀ u₀ W (fun ξ r ↦ r ^ 2 = 2 * p * ξ) := rfl

theorem paraboloidRev_subset_affineSubspace (v₀ u₀ : Eucl n) (W : Submodule ℝ (Eucl n))
    (p : ℝ) : paraboloidRev v₀ u₀ W p ⊆ AffineSubspace.mk' v₀ (Submodule.span ℝ {u₀} ⊔ W) := by
  rw [paraboloidRev_eq_axisQuadric]; exact axisQuadric_subset_affineSubspace v₀ u₀ W _

theorem mem_paraboloidRev_iff_inner {v₀ u₀ x : Eucl n} {W : Submodule ℝ (Eucl n)} {p : ℝ}
    (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) :
    x ∈ paraboloidRev v₀ u₀ W p ↔ x ∈ AffineSubspace.mk' v₀ (Submodule.span ℝ {u₀} ⊔ W) ∧
      ‖(x - v₀) - inner ℝ u₀ (x - v₀) • u₀‖ ^ 2 = 2 * p * inner ℝ u₀ (x - v₀) := by
  rw [paraboloidRev_eq_axisQuadric]; exact mem_axisQuadric_iff_inner hu₀ hW

theorem vertex_mem_paraboloidRev (v₀ u₀ : Eucl n) (W : Submodule ℝ (Eucl n)) (p : ℝ) :
    v₀ ∈ paraboloidRev v₀ u₀ W p := ⟨0, 0, W.zero_mem, by simp, by simp⟩

theorem paraboloidRev_inter_axis {v₀ u₀ : Eucl n} {W : Submodule ℝ (Eucl n)} {p : ℝ}
    (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) (hp : p ≠ 0) :
    paraboloidRev v₀ u₀ W p ∩ (AffineSubspace.mk' v₀ (Submodule.span ℝ {u₀}) : Set (Eucl n)) =
      {v₀} := by
  rw [paraboloidRev_eq_axisQuadric, axisQuadric_inter_axis hu₀ hW]; ext x
  simp only [Set.mem_ofPred_eq, zero_pow two_ne_zero, Set.mem_singleton_iff]
  exact ⟨fun ⟨ξ, h, hξ⟩ ↦ by
      rw [h, (mul_eq_zero.mp hξ.symm).resolve_left (mul_ne_zero two_ne_zero hp), zero_smul,
        add_zero],
    fun h ↦ ⟨0, by rw [h]; simp, by simp⟩⟩

theorem paraboloidRev_eq_singleton_of_bot {v₀ u₀ : Eucl n} {p : ℝ} (hp : p ≠ 0) :
    paraboloidRev v₀ u₀ (⊥ : Submodule ℝ (Eucl n)) p = {v₀} := by
  ext x; simp only [mem_paraboloidRev_iff, Submodule.mem_bot, Set.mem_singleton_iff]
  exact ⟨fun ⟨ξ, w, hw, hx, heq⟩ ↦ by
      simp only [hw, norm_zero, zero_pow two_ne_zero] at heq
      rw [hx, hw, (mul_eq_zero.mp heq.symm).resolve_left (mul_ne_zero two_ne_zero hp),
        zero_smul, add_zero, add_zero],
    fun h ↦ ⟨0, 0, rfl, by rw [h]; simp, by simp⟩⟩

/-- Focus-directrix characterization of a paraboloid of revolution: for `x` in `v₀ + ℝ u₀ + W`,
`x` lies on the paraboloid iff `‖x - (v₀ + (p / 2) • u₀)‖ = |⟨u₀, x - v₀⟩ + p / 2|`. -/
theorem mem_paraboloidRev_iff_focus_directrix {v₀ u₀ x : Eucl n} {W : Submodule ℝ (Eucl n)}
    {p : ℝ} (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ)
    (hx : x ∈ AffineSubspace.mk' v₀ (Submodule.span ℝ {u₀} ⊔ W)) :
    x ∈ paraboloidRev v₀ u₀ W p ↔
      ‖x - (v₀ + (p / 2) • u₀)‖ = |inner ℝ u₀ (x - v₀) + p / 2| := by
  rw [mem_paraboloidRev_iff_inner hu₀ hW]; simp only [hx, true_and]
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), dist_sq_axis_shift hu₀ hW hx (p / 2), sq_abs]
  constructor <;> intro h <;> linarith

theorem affineSpan_paraboloidRev {v₀ u₀ : Eucl n} {W : Submodule ℝ (Eucl n)} {p : ℝ}
    (hp : p ≠ 0) (hW_nontriv : Nontrivial W) :
    affineSpan ℝ (paraboloidRev v₀ u₀ W p) =
      AffineSubspace.mk' v₀ (Submodule.span ℝ {u₀} ⊔ W) := by
  have hv₀ := subset_affineSpan ℝ _ (vertex_mem_paraboloidRev v₀ u₀ W p)
  obtain ⟨⟨w₁, hw₁⟩, hw₁_ne⟩ := exists_ne (0 : ↥W)
  have hw₁0 : w₁ ≠ 0 := fun h ↦ hw₁_ne (Subtype.ext h)
  have hunit_sq : ∀ {w : Eucl n}, w ≠ 0 → ‖(1 / ‖w‖) • w‖ ^ 2 = 2 * p * (1 / (2 * p)) := by
    intro w hw0
    rw [norm_smul, Real.norm_eq_abs, one_div, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0), one_pow]; field_simp [hp]
  have hx₁ : v₀ + (1 / (2 * p)) • u₀ + (1 / ‖w₁‖) • w₁ ∈ paraboloidRev v₀ u₀ W p :=
    ⟨1 / (2 * p), (1 / ‖w₁‖) • w₁, W.smul_mem (1 / ‖w₁‖) hw₁, rfl, hunit_sq hw₁0⟩
  have hx₂ : v₀ + (1 / (2 * p)) • u₀ - (1 / ‖w₁‖) • w₁ ∈ paraboloidRev v₀ u₀ W p :=
    ⟨1 / (2 * p), -((1 / ‖w₁‖) • w₁), W.neg_mem (W.smul_mem (1 / ‖w₁‖) hw₁), by module,
      by rw [norm_neg]; exact hunit_sq hw₁0⟩
  have hmid : v₀ + (1 / (2 * p)) • u₀ ∈ affineSpan ℝ (paraboloidRev v₀ u₀ W p) := by
    have hmem := AffineMap.lineMap_mem (1 / 2 : ℝ)
      (subset_affineSpan ℝ _ hx₁) (subset_affineSpan ℝ _ hx₂)
    rwa [AffineMap.lineMap_apply_module, show (1 - 1 / 2 : ℝ) •
      (v₀ + (1 / (2 * p)) • u₀ + (1 / ‖w₁‖) • w₁) + (1 / 2 : ℝ) •
      (v₀ + (1 / (2 * p)) • u₀ - (1 / ‖w₁‖) • w₁) = v₀ + (1 / (2 * p)) • u₀ by module] at hmem
  have hu₀_dir : u₀ ∈ (affineSpan ℝ (paraboloidRev v₀ u₀ W p)).direction := by
    have hd : (1 / (2 * p)) • u₀ ∈ (affineSpan ℝ (paraboloidRev v₀ u₀ W p)).direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hmid hv₀
    have hsmul := (affineSpan ℝ (paraboloidRev v₀ u₀ W p)).direction.smul_mem (2 * p) hd
    rwa [smul_smul, mul_one_div_cancel (mul_ne_zero two_ne_zero hp), one_smul] at hsmul
  refine affineSpan_axisQuadric (paraboloidRev_subset_affineSubspace v₀ u₀ W p)
    hv₀ hu₀_dir fun w hw hw0 ↦ mem_dir_of_symm_pair one_pos hw0
      ⟨1 / (2 * p), (1 / ‖w‖) • w, W.smul_mem (1 / ‖w‖) hw, rfl, hunit_sq hw0⟩
      ⟨1 / (2 * p), -((1 / ‖w‖) • w), W.neg_mem (W.smul_mem (1 / ‖w‖) hw), by module,
        by rw [norm_neg]; exact hunit_sq hw0⟩

theorem quadric_eq_paraboloidRev (v₀ u : Eucl n) (W : Submodule ℝ (Eucl n)) {δ : ℝ} (hδ : δ ≠ 0) :
    {x : Eucl n | ∃ y₀ : ℝ, ∃ w ∈ W, x = v₀ + y₀ • u + w ∧ ‖w‖ ^ 2 + 2 * δ * y₀ = 0} =
      paraboloidRev v₀ (if 0 < δ then -u else u) W |δ| := by
  ext x; simp only [Set.mem_ofPred_eq, mem_paraboloidRev_iff]
  split_ifs with hpos
  · exact ⟨fun ⟨y₀, w, hw, h, heq⟩ ↦
        ⟨-y₀, w, hw, by rw [h, smul_neg, neg_smul, neg_neg], by rw [abs_of_pos hpos]; linarith⟩,
      fun ⟨ξ, w, hw, h, heq⟩ ↦
        ⟨-ξ, w, hw, by rw [h, smul_neg, neg_smul], by rw [abs_of_pos hpos] at heq; linarith⟩⟩
  · have hneg : δ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hδ
    exact ⟨fun ⟨y₀, w, hw, h, heq⟩ ↦ ⟨y₀, w, hw, h, by rw [abs_of_neg hneg]; linarith⟩,
      fun ⟨ξ, w, hw, h, heq⟩ ↦ ⟨ξ, w, hw, h, by rw [abs_of_neg hneg] at heq; linarith⟩⟩

end ParaboloidRev

/-! ## Symmetry axes and axial reflections -/

section SymmetryAxis

variable {n : ℕ}

/-- Reflection across the affine line through `c₀` in direction `u₀`. -/
def axisReflect (c₀ u₀ x : Eucl n) : Eucl n :=
  c₀ + (2 * inner ℝ u₀ (x - c₀) / ‖u₀‖ ^ 2) • u₀ - (x - c₀)

theorem axisReflect_def (c₀ u₀ x : Eucl n) :
    axisReflect c₀ u₀ x = c₀ + (2 * inner ℝ u₀ (x - c₀) / ‖u₀‖ ^ 2) • u₀ - (x - c₀) := rfl

theorem axisReflect_involutive {c₀ u₀ : Eucl n} (hu₀ : u₀ ≠ 0) (x : Eucl n) :
    axisReflect c₀ u₀ (axisReflect c₀ u₀ x) = x := by
  have hnorm : ‖u₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu₀)
  simp only [axisReflect_def]
  rw [show c₀ + (2 * inner ℝ u₀ (x - c₀) / ‖u₀‖ ^ 2) • u₀ - (x - c₀) - c₀ =
    (2 * inner ℝ u₀ (x - c₀) / ‖u₀‖ ^ 2) • u₀ - (x - c₀) by module,
    inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    show 2 * (2 * inner ℝ u₀ (x - c₀) / ‖u₀‖ ^ 2 * ‖u₀‖ ^ 2 - inner ℝ u₀ (x - c₀)) / ‖u₀‖ ^ 2 =
      2 * inner ℝ u₀ (x - c₀) / ‖u₀‖ ^ 2 by field_simp [hnorm]; ring]
  module

theorem axisReflect_isometry {c₀ u₀ : Eucl n} (x y : Eucl n) :
    ‖axisReflect c₀ u₀ x - axisReflect c₀ u₀ y‖ = ‖x - y‖ := by
  by_cases hu₀ : u₀ = 0
  · subst hu₀
    rw [show axisReflect c₀ 0 x - axisReflect c₀ 0 y = -(x - y) by simp [axisReflect_def],
      norm_neg]
  · have hnorm : ‖u₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu₀)
    have hdiff : axisReflect c₀ u₀ x - axisReflect c₀ u₀ y =
        (2 * inner ℝ u₀ (x - y) / ‖u₀‖ ^ 2) • u₀ - (x - y) := by
      have h1 : inner ℝ u₀ (x - c₀) - inner ℝ u₀ (y - c₀) = inner ℝ u₀ (x - y) := by
        rw [← inner_sub_right]; congr 1; abel
      have h2 : 2 * inner ℝ u₀ (x - c₀) / ‖u₀‖ ^ 2 - 2 * inner ℝ u₀ (y - c₀) / ‖u₀‖ ^ 2 =
          2 * inner ℝ u₀ (x - y) / ‖u₀‖ ^ 2 := by rw [← h1]; ring
      calc axisReflect c₀ u₀ x - axisReflect c₀ u₀ y
          = (2 * inner ℝ u₀ (x - c₀) / ‖u₀‖ ^ 2 - 2 * inner ℝ u₀ (y - c₀) / ‖u₀‖ ^ 2) • u₀ -
              (x - y) := by simp only [axisReflect_def]; module
        _ = (2 * inner ℝ u₀ (x - y) / ‖u₀‖ ^ 2) • u₀ - (x - y) := by rw [h2]
    rw [hdiff, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
    field_simp [hnorm]; ring

/-- An affine line `L` is an axis of symmetry of a set `S ⊆ Eucl n` inside its affine span if
`L` is `1`-dimensional, `L ≤ affineSpan ℝ S`, and `S` is invariant under every orthogonal
transformation around any basepoint `c₀ ∈ L` that fixes `L.direction` pointwise and preserves
`(affineSpan ℝ S).direction`. -/
def IsAxisOfSymmetry (L : AffineSubspace ℝ (Eucl n)) (S : Set (Eucl n)) : Prop :=
  Module.finrank ℝ L.direction = 1 ∧ L ≤ affineSpan ℝ S ∧
    ∀ (c₀ : Eucl n), c₀ ∈ L → ∀ (T : Eucl n ≃ₗᵢ[ℝ] Eucl n),
      (∀ d ∈ L.direction, T d = d) →
      (∀ v ∈ (affineSpan ℝ S).direction, T v ∈ (affineSpan ℝ S).direction) →
      ∀ x ∈ S, c₀ + T (x - c₀) ∈ S

theorem isAxisOfSymmetry_def (L : AffineSubspace ℝ (Eucl n)) (S : Set (Eucl n)) :
    IsAxisOfSymmetry L S =
      (Module.finrank ℝ L.direction = 1 ∧ L ≤ affineSpan ℝ S ∧
        ∀ (c₀ : Eucl n), c₀ ∈ L → ∀ (T : Eucl n ≃ₗᵢ[ℝ] Eucl n),
          (∀ d ∈ L.direction, T d = d) →
          (∀ v ∈ (affineSpan ℝ S).direction, T v ∈ (affineSpan ℝ S).direction) →
          ∀ x ∈ S, c₀ + T (x - c₀) ∈ S) := rfl

@[simp, grind =]
theorem isAxisOfSymmetry_iff {L : AffineSubspace ℝ (Eucl n)} {S : Set (Eucl n)} :
    IsAxisOfSymmetry L S ↔
      Module.finrank ℝ L.direction = 1 ∧ L ≤ affineSpan ℝ S ∧
        ∀ (c₀ : Eucl n), c₀ ∈ L → ∀ (T : Eucl n ≃ₗᵢ[ℝ] Eucl n),
          (∀ d ∈ L.direction, T d = d) →
          (∀ v ∈ (affineSpan ℝ S).direction, T v ∈ (affineSpan ℝ S).direction) →
          ∀ x ∈ S, c₀ + T (x - c₀) ∈ S := Iff.rfl

private theorem isAxisOfSymmetry_axisQuadric {c u₀ : Eucl n} {W : Submodule ℝ (Eucl n)}
    {P : ℝ → ℝ → Prop} (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ)
    (hspan : affineSpan ℝ (axisQuadric c u₀ W P) =
      AffineSubspace.mk' c (Submodule.span ℝ {u₀} ⊔ W)) :
    IsAxisOfSymmetry (AffineSubspace.mk' c (Submodule.span ℝ {u₀}))
      (axisQuadric c u₀ W P) := by
  have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  refine ⟨by rw [AffineSubspace.direction_mk', finrank_span_singleton hu₀_ne], ?_, ?_⟩
  · rw [hspan]; intro x hx; rw [AffineSubspace.mem_mk'] at hx ⊢; exact Submodule.mem_sup_left hx
  · intro c₀ hc₀ T hTfix hTdir x hx
    rw [AffineSubspace.mem_mk', vsub_eq_sub] at hc₀
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hc₀
    have hc₀_eq : c₀ = c + t • u₀ := by rw [ht]; module
    have hTu₀ : T u₀ = u₀ := hTfix u₀
      (by rw [AffineSubspace.direction_mk']; exact Submodule.subset_span (Set.mem_singleton u₀))
    have hdir : (affineSpan ℝ (axisQuadric c u₀ W P)).direction = Submodule.span ℝ {u₀} ⊔ W := by
      rw [hspan, AffineSubspace.direction_mk']
    rcases hx with ⟨ξ, w, hw, hxeq, hP⟩
    have hTw_sup : T w ∈ Submodule.span ℝ {u₀} ⊔ W :=
      hdir ▸ hTdir w (hdir.symm ▸ Submodule.mem_sup_right hw)
    have hTw_orth : inner ℝ u₀ (T w) = 0 := by
      rw [← hTu₀, T.inner_map_map]; exact inner_orth_eq_zero_of_mem_orthogonal hW hw
    have hTw : T w ∈ W := by
      simpa [hTw_orth] using (mem_mk'_sup_iff_sub_inner_mem hu₀ hW (c₀ := 0) (x := T w)).mp
        (by simpa [AffineSubspace.mem_mk', vsub_eq_sub] using hTw_sup)
    have heq : c₀ + T (x - c₀) = c + ξ • u₀ + T w := by
      rw [hc₀_eq, hxeq, show c + ξ • u₀ + w - (c + t • u₀) = (ξ - t) • u₀ + w by module,
        map_add, map_smul, hTu₀]; module
    exact heq ▸ ⟨ξ, T w, hTw, rfl, by simpa [T.norm_map] using hP⟩

private theorem axisReflect_mem_axisQuadric_iff {c u₀ x : Eucl n} {W : Submodule ℝ (Eucl n)}
    {P : ℝ → ℝ → Prop} (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) :
    axisReflect c u₀ x ∈ axisQuadric c u₀ W P ↔ x ∈ axisQuadric c u₀ W P := by
  have hax : ∀ y : Eucl n,
      y ∈ axisQuadric c u₀ W P → axisReflect c u₀ y ∈ axisQuadric c u₀ W P := by
    rintro y ⟨ξ, w, hw, rfl, hP⟩
    have hinner : inner ℝ u₀ (c + ξ • u₀ + w - c) = ξ := by
      rw [show c + ξ • u₀ + w - c = ξ • u₀ + w by module, inner_add_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hu₀, inner_orth_eq_zero_of_mem_orthogonal hW hw]; ring
    have href : axisReflect c u₀ (c + ξ • u₀ + w) = c + ξ • u₀ + (-w) := by
      simp only [axisReflect_def, hinner, hu₀, one_pow, div_one]; module
    exact href ▸ ⟨ξ, -w, W.neg_mem hw, rfl, by simpa [norm_neg] using hP⟩
  exact ⟨fun h ↦ axisReflect_involutive (norm_ne_zero_iff.mp (by linarith)) x ▸ hax _ h, hax x⟩

theorem isAxisOfSymmetry_prolateSpheroid {c u₀ : Eucl n} {W : Submodule ℝ (Eucl n)} {a b : ℝ}
    (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) (ha : 0 < a) (hb : 0 < b) :
    IsAxisOfSymmetry (AffineSubspace.mk' c (Submodule.span ℝ {u₀}))
      (prolateSpheroid c u₀ W a b) := by
  rw [prolateSpheroid_eq_axisQuadric]
  exact isAxisOfSymmetry_axisQuadric hu₀ hW
    (by rw [← prolateSpheroid_eq_axisQuadric]; exact affineSpan_prolateSpheroid ha hb)

theorem isAxisOfSymmetry_twoSheetHyperboloid {c u₀ : Eucl n} {W : Submodule ℝ (Eucl n)}
    {a b : ℝ} (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) (ha : 0 < a) (hb : 0 < b) :
    IsAxisOfSymmetry (AffineSubspace.mk' c (Submodule.span ℝ {u₀}))
      (twoSheetHyperboloid c u₀ W a b) := by
  rw [twoSheetHyperboloid_eq_axisQuadric]
  exact isAxisOfSymmetry_axisQuadric hu₀ hW
    (by rw [← twoSheetHyperboloid_eq_axisQuadric]; exact affineSpan_twoSheetHyperboloid ha hb)

theorem isAxisOfSymmetry_paraboloidRev {v₀ u₀ : Eucl n} {W : Submodule ℝ (Eucl n)} {p : ℝ}
    (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) (hp : p ≠ 0) (hW_nontriv : Nontrivial W) :
    IsAxisOfSymmetry (AffineSubspace.mk' v₀ (Submodule.span ℝ {u₀}))
      (paraboloidRev v₀ u₀ W p) := by
  rw [paraboloidRev_eq_axisQuadric]
  exact isAxisOfSymmetry_axisQuadric hu₀ hW
    (by rw [← paraboloidRev_eq_axisQuadric]; exact affineSpan_paraboloidRev hp hW_nontriv)

theorem axisReflect_mem_prolateSpheroid_iff {c u₀ x : Eucl n} {W : Submodule ℝ (Eucl n)}
    {a b : ℝ} (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) :
    axisReflect c u₀ x ∈ prolateSpheroid c u₀ W a b ↔ x ∈ prolateSpheroid c u₀ W a b := by
  rw [prolateSpheroid_eq_axisQuadric]; exact axisReflect_mem_axisQuadric_iff hu₀ hW

theorem axisReflect_mem_twoSheetHyperboloid_iff {c u₀ x : Eucl n} {W : Submodule ℝ (Eucl n)}
    {a b : ℝ} (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) :
    axisReflect c u₀ x ∈ twoSheetHyperboloid c u₀ W a b ↔
      x ∈ twoSheetHyperboloid c u₀ W a b := by
  rw [twoSheetHyperboloid_eq_axisQuadric]; exact axisReflect_mem_axisQuadric_iff hu₀ hW

theorem axisReflect_mem_paraboloidRev_iff {v₀ u₀ x : Eucl n} {W : Submodule ℝ (Eucl n)} {p : ℝ}
    (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) :
    axisReflect v₀ u₀ x ∈ paraboloidRev v₀ u₀ W p ↔ x ∈ paraboloidRev v₀ u₀ W p := by
  rw [paraboloidRev_eq_axisQuadric]; exact axisReflect_mem_axisQuadric_iff hu₀ hW

end SymmetryAxis

/-! ## Curve tangent spaces and tangent cones at vertices -/

section TangentSpaces

variable {n : ℕ}

/-- The set of velocity vectors `γ'(0)` of differentiable curves `γ : ℝ → Eucl n` passing through
`x` at `t = 0` and remaining in `S` on a neighborhood of `0`. -/
def curveTangentSet (S : Set (Eucl n)) (x : Eucl n) : Set (Eucl n) :=
  {v : Eucl n | ∃ γ : ℝ → Eucl n, γ 0 = x ∧ (∀ᶠ t in 𝓝 0, γ t ∈ S) ∧ HasDerivAt γ v 0}

theorem curveTangentSet_def (S : Set (Eucl n)) (x : Eucl n) :
    curveTangentSet S x =
      {v : Eucl n | ∃ γ : ℝ → Eucl n, γ 0 = x ∧ (∀ᶠ t in 𝓝 0, γ t ∈ S) ∧ HasDerivAt γ v 0} := rfl

@[simp, grind =]
theorem mem_curveTangentSet_iff {S : Set (Eucl n)} {x v : Eucl n} :
    v ∈ curveTangentSet S x ↔
      ∃ γ : ℝ → Eucl n, γ 0 = x ∧ (∀ᶠ t in 𝓝 0, γ t ∈ S) ∧ HasDerivAt γ v 0 := Iff.rfl

theorem zero_mem_curveTangentSet {S : Set (Eucl n)} {x : Eucl n} (hx : x ∈ S) :
    0 ∈ curveTangentSet S x :=
  ⟨fun _ ↦ x, rfl, Eventually.of_forall fun _ ↦ hx, hasDerivAt_const 0 x⟩

theorem curveTangentSet_subset_tangentConeAt (S : Set (Eucl n)) (x : Eucl n) :
    curveTangentSet S x ⊆ tangentConeAt ℝ S x := by
  rintro v ⟨γ, hγ0, hγS, hderiv⟩
  have hd₀ : Tendsto (fun t : ℝ ↦ γ t - x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 := hderiv.continuousAt.tendsto.sub (tendsto_const_nhds (x := x))
    rw [hγ0, sub_self] at h0; exact h0.mono_left nhdsWithin_le_nhds
  have hds : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + (γ t - x) ∈ S := by
    filter_upwards [hγS.filter_mono nhdsWithin_le_nhds] with t ht
    simpa [add_sub_cancel] using ht
  have hcd : Tendsto (fun t : ℝ ↦ t⁻¹ • (γ t - x)) (𝓝[>] (0 : ℝ)) (𝓝 v) := by
    have hslope : Tendsto (fun t ↦ slope γ 0 t) (𝓝[≠] (0 : ℝ)) (𝓝 v) :=
      hasDerivAt_iff_tendsto_slope.mp hderiv
    simp only [slope_def_module, sub_zero, hγ0] at hslope
    exact hslope.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  exact mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ)) (fun t ↦ t⁻¹) (fun t ↦ γ t - x) hd₀ hds hcd

theorem tangentConeAt_subset_direction_of_subset_affineSubspace {S : Set (Eucl n)}
    {A : AffineSubspace ℝ (Eucl n)} {x : Eucl n} (hSA : S ⊆ A) (hxA : x ∈ A) :
    tangentConeAt ℝ S x ⊆ (A.direction : Set (Eucl n)) := by
  intro v hv
  rcases exists_fun_of_mem_tangentConeAt hv with ⟨α, l, hl, cs, ds, _, hds, hcd⟩
  refine A.direction.isClosed_of_finiteDimensional.mem_of_tendsto hcd ?_
  filter_upwards [hds] with i hi
  exact A.direction.smul_mem (cs i)
    (by simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (hSA hi) hxA)

theorem curveTangentSet_subset_direction_of_subset_affineSubspace {S : Set (Eucl n)}
    {A : AffineSubspace ℝ (Eucl n)} {x : Eucl n} (hSA : S ⊆ A) (hxA : x ∈ A) :
    curveTangentSet S x ⊆ (A.direction : Set (Eucl n)) :=
  (curveTangentSet_subset_tangentConeAt S x).trans
    (tangentConeAt_subset_direction_of_subset_affineSubspace hSA hxA)

private theorem hasDerivAt_quad_curve_aux {c₀ : ℝ} :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + c₀ * t ^ 2)) 0 0 := by
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hf : HasDerivAt (fun t : ℝ ↦ 1 + c₀ * t ^ 2) 0 0 := by
    simpa using HasDerivAt.const_add 1 (HasDerivAt.const_mul c₀ hp)
  simpa using HasDerivAt.sqrt hf (by norm_num)

private theorem tendsto_tangent_quad_pieces {α : Type*} {l : Filter α} (u₀ v : Eucl n)
    {cs : α → ℝ} {ds : α → Eucl n} (hd₀ : Tendsto ds l (𝓝 0))
    (hcd : Tendsto (fun i ↦ cs i • ds i) l (𝓝 v)) :
    Tendsto (fun i ↦ cs i * inner ℝ u₀ (ds i)) l (𝓝 (inner ℝ u₀ v)) ∧
      Tendsto (fun i ↦ cs i * (inner ℝ u₀ (ds i)) ^ 2) l (𝓝 0) ∧
      Tendsto (fun i ↦ cs i * ‖ds i - inner ℝ u₀ (ds i) • u₀‖ ^ 2) l (𝓝 0) := by
  let δ : α → ℝ := fun i ↦ inner ℝ u₀ (ds i); let w : α → Eucl n := fun i ↦ ds i - δ i • u₀
  have hδ₀ : Tendsto δ l (𝓝 0) := by
    have hc : Tendsto (fun x : Eucl n ↦ inner ℝ u₀ x) (𝓝 0) (𝓝 0) := by
      simpa [inner_zero_right] using
        ((continuous_const.inner continuous_id).continuousAt (x := (0 : Eucl n))).tendsto
    exact hc.comp hd₀
  have hcsδ : Tendsto (fun i ↦ cs i * δ i) l (𝓝 (inner ℝ u₀ v)) := by
    have hc : Tendsto (fun x : Eucl n ↦ inner ℝ u₀ x) (𝓝 v) (𝓝 (inner ℝ u₀ v)) :=
      ((continuous_const.inner continuous_id).continuousAt (x := v)).tendsto
    exact (hc.comp hcd).congr fun i ↦ by simp [δ, real_inner_smul_right]
  have hcsw : Tendsto (fun i ↦ cs i • w i) l (𝓝 (v - inner ℝ u₀ v • u₀)) :=
    (hcd.sub (hcsδ.smul_const u₀)).congr fun i ↦ by simp [w, smul_sub, smul_smul]
  refine ⟨hcsδ, by simpa [mul_zero, sq, mul_assoc] using hcsδ.mul hδ₀, ?_⟩
  have hw₀ : Tendsto w l (𝓝 0) := by simpa [w] using hd₀.sub (hδ₀.smul_const u₀)
  have hin : Tendsto (fun i ↦ inner ℝ (cs i • w i) (w i)) l (𝓝 0) := by
    simpa [inner_zero_right] using hcsw.inner hw₀
  exact hin.congr fun i ↦ by
    dsimp only [w, δ]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]

private theorem inner_eq_zero_of_tangentCone_vertex_quad {c₀ u₀ x₀ : Eucl n}
    {W : Submodule ℝ (Eucl n)} {S : Set (Eucl n)} (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ)
    (hSA : S ⊆ AffineSubspace.mk' c₀ (Submodule.span ℝ {u₀} ⊔ W))
    (hx₀ : x₀ ∈ AffineSubspace.mk' c₀ (Submodule.span ℝ {u₀} ⊔ W))
    (hlim : ∀ {α : Type} (l : Filter α), l.NeBot → ∀ (cs : α → ℝ) (ds : α → Eucl n),
      Tendsto ds l (𝓝 0) → (∀ᶠ i in l, x₀ + ds i ∈ S) →
      ∀ v : Eucl n, Tendsto (fun i ↦ cs i • ds i) l (𝓝 v) → inner ℝ u₀ v = 0) :
    tangentConeAt ℝ S x₀ ⊆ (W : Set (Eucl n)) := by
  intro v hv
  have hv_dir : v ∈ Submodule.span ℝ {u₀} ⊔ W := by
    simpa using tangentConeAt_subset_direction_of_subset_affineSubspace hSA hx₀ hv
  rcases exists_fun_of_mem_tangentConeAt hv with ⟨α, l, hl, cs, ds, hd₀, hds, hcd⟩
  simpa [hlim l hl cs ds hd₀ hds v hcd] using
    (mem_mk'_sup_iff_sub_inner_mem hu₀ hW (c₀ := 0) (x := v)).mp
      (by simpa [AffineSubspace.mem_mk', vsub_eq_sub] using hv_dir)

private theorem tangentConeAt_centralQuadric_vertex {c u₀ : Eucl n} {W : Submodule ℝ (Eucl n)}
    {a b sgn ε : ℝ} (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) (ha : a ≠ 0) (hsgn : sgn ^ 2 = 1) :
    tangentConeAt ℝ (axisQuadric c u₀ W (fun ξ r ↦ ξ ^ 2 / a ^ 2 + ε * (r ^ 2 / b ^ 2) = 1))
        (c + (sgn * a) • u₀) ⊆ (W : Set (Eucl n)) := by
  let x₀ := c + (sgn * a) • u₀
  have hx₀ : x₀ ∈ AffineSubspace.mk' c (Submodule.span ℝ {u₀} ⊔ W) := by
    rw [AffineSubspace.mem_mk', vsub_eq_sub, show x₀ - c = (sgn * a) • u₀ by simp [x₀]]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨sgn * a, rfl⟩)
  refine inner_eq_zero_of_tangentCone_vertex_quad hu₀ hW
    (axisQuadric_subset_affineSubspace c u₀ W _) hx₀ fun l _ cs ds hd₀ hds v hcd ↦ ?_
  let δ : _ → ℝ := fun i ↦ inner ℝ u₀ (ds i); let w : _ → Eucl n := fun i ↦ ds i - δ i • u₀
  obtain ⟨hcsδ, h1, h2⟩ := tendsto_tangent_quad_pieces u₀ v hd₀ hcd
  have hrhs : Tendsto (fun i ↦ -(sgn * a / 2) *
      ((cs i * (δ i) ^ 2) / a ^ 2 + ε * ((cs i * ‖w i‖ ^ 2) / b ^ 2))) l (𝓝 0) := by
    simpa using ((h1.div_const (a ^ 2)).add ((h2.div_const (b ^ 2)).const_mul ε)).const_mul
      (-(sgn * a / 2))
  have heq_ev : ∀ᶠ i in l, cs i * δ i = -(sgn * a / 2) *
      ((cs i * (δ i) ^ 2) / a ^ 2 + ε * ((cs i * ‖w i‖ ^ 2) / b ^ 2)) := by
    filter_upwards [hds] with i hi
    have hmem := ((mem_axisQuadric_iff_inner hu₀ hW).mp hi).2
    have hinner : inner ℝ u₀ (x₀ + ds i - c) = sgn * a + δ i := by
      rw [show x₀ + ds i - c = (sgn * a) • u₀ + ds i by simp only [x₀]; module,
        inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu₀]
      simp [δ]
    have hw_eq : x₀ + ds i - c - (sgn * a + δ i) • u₀ = w i := by simp only [x₀, w]; module
    rw [hinner, hw_eq] at hmem
    have ha2 : (sgn * a + δ i) ^ 2 / a ^ 2 = 1 + 2 * sgn * δ i / a + (δ i) ^ 2 / a ^ 2 := by
      calc (sgn * a + δ i) ^ 2 / a ^ 2 =
            (sgn ^ 2 * a ^ 2 + 2 * sgn * a * δ i + (δ i) ^ 2) / a ^ 2 := by ring
        _ = (1 * a ^ 2 + 2 * sgn * a * δ i + (δ i) ^ 2) / a ^ 2 := by rw [hsgn]
        _ = 1 + 2 * sgn * δ i / a + (δ i) ^ 2 / a ^ 2 := by field_simp [ha]
    rw [ha2] at hmem
    have h1' : 2 * sgn * δ i / a = -((δ i) ^ 2 / a ^ 2 + ε * (‖w i‖ ^ 2 / b ^ 2)) := by linarith
    have hδ_eq : δ i = -(sgn * a / 2) * ((δ i) ^ 2 / a ^ 2 + ε * (‖w i‖ ^ 2 / b ^ 2)) := by
      have hs : (sgn * a / 2) * (2 * sgn * δ i / a) = δ i := by
        calc (sgn * a / 2) * (2 * sgn * δ i / a) = sgn ^ 2 * (a / a) * δ i := by ring
          _ = δ i := by rw [hsgn, div_self ha]; ring
      calc δ i = (sgn * a / 2) * (2 * sgn * δ i / a) := hs.symm
        _ = -(sgn * a / 2) * ((δ i) ^ 2 / a ^ 2 + ε * (‖w i‖ ^ 2 / b ^ 2)) := by rw [h1']; ring
    conv_lhs => rw [hδ_eq]
    ring
  exact tendsto_nhds_unique hcsδ (hrhs.congr' (EventuallyEq.symm heq_ev))

private theorem curveTangentSet_centralQuadric_vertex {c u₀ : Eucl n} {W : Submodule ℝ (Eucl n)}
    {a b sgn ε : ℝ} (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hsgn : sgn ^ 2 = 1) :
    curveTangentSet (axisQuadric c u₀ W (fun ξ r ↦ ξ ^ 2 / a ^ 2 + ε * (r ^ 2 / b ^ 2) = 1))
        (c + (sgn * a) • u₀) = (W : Set (Eucl n)) := by
  refine Subset.antisymm ((curveTangentSet_subset_tangentConeAt _ _).trans
    (tangentConeAt_centralQuadric_vertex hu₀ hW ha hsgn)) fun w₀ hw₀ ↦ ?_
  let c₀ : ℝ := -(ε * (‖w₀‖ / b) ^ 2); let f : ℝ → ℝ := fun t ↦ 1 + c₀ * t ^ 2
  let γ : ℝ → Eucl n := fun t ↦ c + (sgn * a * Real.sqrt (f t)) • u₀ + t • w₀
  refine ⟨γ, by simp [γ, f], ?_, ?_⟩
  · have hcont : ContinuousAt f 0 :=
      (continuous_const.add (continuous_const.mul (continuous_pow 2))).continuousAt
    filter_upwards [hcont.eventually (lt_mem_nhds (by simp [f] : (0 : ℝ) < f 0))] with t ht
    refine ⟨sgn * a * Real.sqrt (f t), t • w₀, W.smul_mem t hw₀, rfl, ?_⟩
    dsimp only; rw [mul_pow, mul_pow, hsgn, one_mul, Real.sq_sqrt ht.le, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [f, c₀]; field_simp [ha, hb]; ring
  · have hsqrt := hasDerivAt_quad_curve_aux (c₀ := c₀)
    have h1 := HasDerivAt.const_add c
      (HasDerivAt.smul_const (HasDerivAt.const_mul (sgn * a) hsqrt) u₀)
    have h2 := HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) w₀
    convert HasDerivAt.fun_add h1 h2 using 1 <;> simp [γ, f]

theorem tangentConeAt_prolateSpheroid_vertex {c u₀ : Eucl n} {W : Submodule ℝ (Eucl n)}
    {a b sgn : ℝ} (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) (ha : a ≠ 0) (hsgn : sgn ^ 2 = 1) :
    tangentConeAt ℝ (prolateSpheroid c u₀ W a b) (c + (sgn * a) • u₀) ⊆ (W : Set (Eucl n)) := by
  rw [prolateSpheroid_eq_axisQuadric]; exact tangentConeAt_centralQuadric_vertex hu₀ hW ha hsgn

theorem curveTangentSet_prolateSpheroid_vertex {c u₀ : Eucl n} {W : Submodule ℝ (Eucl n)}
    {a b sgn : ℝ} (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) (ha : a ≠ 0) (hb : b ≠ 0) (hsgn : sgn ^ 2 = 1) :
    curveTangentSet (prolateSpheroid c u₀ W a b) (c + (sgn * a) • u₀) = (W : Set (Eucl n)) := by
  rw [prolateSpheroid_eq_axisQuadric]; exact curveTangentSet_centralQuadric_vertex hu₀ hW ha hb hsgn

theorem tangentConeAt_prolateSpheroid_vertex_eq {c u₀ : Eucl n} {W : Submodule ℝ (Eucl n)}
    {a b sgn : ℝ} (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) (ha : a ≠ 0) (hb : b ≠ 0) (hsgn : sgn ^ 2 = 1) :
    tangentConeAt ℝ (prolateSpheroid c u₀ W a b) (c + (sgn * a) • u₀) = (W : Set (Eucl n)) :=
  Subset.antisymm (tangentConeAt_prolateSpheroid_vertex hu₀ hW ha hsgn)
    (curveTangentSet_prolateSpheroid_vertex hu₀ hW ha hb hsgn ▸
      curveTangentSet_subset_tangentConeAt _ _)

theorem tangentConeAt_twoSheetHyperboloid_vertex {c u₀ : Eucl n} {W : Submodule ℝ (Eucl n)}
    {a b sgn : ℝ} (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) (ha : a ≠ 0) (hsgn : sgn ^ 2 = 1) :
    tangentConeAt ℝ (twoSheetHyperboloid c u₀ W a b) (c + (sgn * a) • u₀) ⊆ (W : Set (Eucl n)) := by
  rw [twoSheetHyperboloid_eq_axisQuadric]
  exact tangentConeAt_centralQuadric_vertex hu₀ hW ha hsgn

theorem curveTangentSet_twoSheetHyperboloid_vertex {c u₀ : Eucl n} {W : Submodule ℝ (Eucl n)}
    {a b sgn : ℝ} (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) (ha : a ≠ 0) (hb : b ≠ 0) (hsgn : sgn ^ 2 = 1) :
    curveTangentSet (twoSheetHyperboloid c u₀ W a b) (c + (sgn * a) • u₀) =
      (W : Set (Eucl n)) := by
  rw [twoSheetHyperboloid_eq_axisQuadric]
  exact curveTangentSet_centralQuadric_vertex hu₀ hW ha hb hsgn

theorem tangentConeAt_twoSheetHyperboloid_vertex_eq {c u₀ : Eucl n} {W : Submodule ℝ (Eucl n)}
    {a b sgn : ℝ} (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) (ha : a ≠ 0) (hb : b ≠ 0) (hsgn : sgn ^ 2 = 1) :
    tangentConeAt ℝ (twoSheetHyperboloid c u₀ W a b) (c + (sgn * a) • u₀) =
      (W : Set (Eucl n)) :=
  Subset.antisymm (tangentConeAt_twoSheetHyperboloid_vertex hu₀ hW ha hsgn)
    (curveTangentSet_twoSheetHyperboloid_vertex hu₀ hW ha hb hsgn ▸
      curveTangentSet_subset_tangentConeAt _ _)

theorem tangentConeAt_paraboloidRev_vertex {v₀ u₀ : Eucl n} {W : Submodule ℝ (Eucl n)} {p : ℝ}
    (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) (hp : p ≠ 0) :
    tangentConeAt ℝ (paraboloidRev v₀ u₀ W p) v₀ ⊆ (W : Set (Eucl n)) := by
  refine inner_eq_zero_of_tangentCone_vertex_quad hu₀ hW
    (paraboloidRev_subset_affineSubspace v₀ u₀ W p)
    (AffineSubspace.self_mem_mk' v₀ _) fun l _ cs ds hd₀ hds v hcd ↦ ?_
  let δ : _ → ℝ := fun i ↦ inner ℝ u₀ (ds i); let w : _ → Eucl n := fun i ↦ ds i - δ i • u₀
  obtain ⟨hcsδ, _, h2⟩ := tendsto_tangent_quad_pieces u₀ v hd₀ hcd
  have hrhs : Tendsto (fun i ↦ (cs i * ‖w i‖ ^ 2) / (2 * p)) l (𝓝 0) := by
    simpa using h2.div_const (2 * p)
  have heq_ev : ∀ᶠ i in l, cs i * δ i = (cs i * ‖w i‖ ^ 2) / (2 * p) := by
    filter_upwards [hds] with i hi
    have hmem := ((mem_paraboloidRev_iff_inner hu₀ hW).mp hi).2
    have hinner : inner ℝ u₀ (v₀ + ds i - v₀) = δ i := by simp [δ]
    have hw_eq : v₀ + ds i - v₀ - δ i • u₀ = w i := by simp only [w]; module
    rw [hinner, hw_eq] at hmem
    have hδ_eq : δ i = ‖w i‖ ^ 2 / (2 * p) := by
      have h2p : 2 * p ≠ 0 := mul_ne_zero two_ne_zero hp
      field_simp [h2p]; linarith
    rw [hδ_eq]; ring
  exact tendsto_nhds_unique hcsδ (hrhs.congr' (EventuallyEq.symm heq_ev))

theorem curveTangentSet_paraboloidRev_vertex {v₀ u₀ : Eucl n} {W : Submodule ℝ (Eucl n)} {p : ℝ}
    (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) (hp : p ≠ 0) :
    curveTangentSet (paraboloidRev v₀ u₀ W p) v₀ = (W : Set (Eucl n)) := by
  refine Subset.antisymm ((curveTangentSet_subset_tangentConeAt _ _).trans
    (tangentConeAt_paraboloidRev_vertex hu₀ hW hp)) fun w₀ hw₀ ↦ ?_
  let γ : ℝ → Eucl n := fun t ↦ v₀ + (t ^ 2 * ‖w₀‖ ^ 2 / (2 * p)) • u₀ + t • w₀
  refine ⟨γ, by simp [γ], Eventually.of_forall fun t ↦ ?_, ?_⟩
  · refine ⟨t ^ 2 * ‖w₀‖ ^ 2 / (2 * p), t • w₀, W.smul_mem t hw₀, rfl, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; field_simp [hp]
  · have hp2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
    have hp0 := HasDerivAt.div_const (HasDerivAt.mul_const hp2 (‖w₀‖ ^ 2)) (2 * p)
    have h1 := HasDerivAt.const_add v₀ (HasDerivAt.smul_const hp0 u₀)
    have h2 := HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) w₀
    convert HasDerivAt.fun_add h1 h2 using 1 <;> simp [γ]

theorem tangentConeAt_paraboloidRev_vertex_eq {v₀ u₀ : Eucl n} {W : Submodule ℝ (Eucl n)} {p : ℝ}
    (hu₀ : ‖u₀‖ = 1) (hW : u₀ ∈ Wᗮ) (hp : p ≠ 0) :
    tangentConeAt ℝ (paraboloidRev v₀ u₀ W p) v₀ = (W : Set (Eucl n)) :=
  Subset.antisymm (tangentConeAt_paraboloidRev_vertex hu₀ hW hp)
    (curveTangentSet_paraboloidRev_vertex hu₀ hW hp ▸ curveTangentSet_subset_tangentConeAt _ _)

end TangentSpaces

end

end Papers.arxiv_2605_28436

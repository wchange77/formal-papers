module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ao Xiao, Fangfang Zhou, and Qiteng Guo, "Time-Efficient Active Bearing-Only Localization with
Reception and Coverage Guarantees", arXiv:2610.07893v1, https://arxiv.org/abs/2610.07893.
Original paper copyright (c) 2026 Ao Xiao, Fangfang Zhou, and Qiteng Guo, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by or
affiliation with the original authors is implied. See README.md. -/

public import PaperLib.Geometry.Metric.Hadamard
public import Mathlib.Geometry.Euclidean.Circumcenter
public import TauCeti.Analysis.Convex.Polyhedron.Extreme

import PaperLib.Geometry.Convex.Jung
import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import PaperLib.Geometry.Euclidean.Barycentric
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Geometry.Euclidean.Angle.Sphere

/-!
# Planar Half-Plane Polyhedra, Minimum Enclosing Circles, and Certified Stopping

This module formalizes the planar convex-geometric and metric foundations for bearing-consistent
uncertainty regions and terminal approach certification in `EuclideanSpace ℝ (Fin 2)` from
`arXiv:2610.07893v1` (Section II-B and Section II-C):

1. **Planar half-plane polyhedra, vertex representation, and diameter**:
   closedness and bounded compactness of planar polyhedra `TauCeti.polyhedron f c`, finiteness of
   extreme vertices for finite constraint families via injectivity of `TauCeti.activeSet`,
   characterization of extreme vertices as unique intersections of linearly independent active
   boundary lines, Minkowski–Carathéodory convex-hull reconstruction from extreme vertices, and
   attainment of `Metric.diam` at pairs of vertices.
2. **Minimum enclosing circles and Chrystal–Welzl three-point support**:
   the planar minimum enclosing center `BearingLocalization.enclosingCenter`, real and extended
   enclosing radii `BearingLocalization.enclosingRadius` and
   `BearingLocalization.extEnclosingRadius`, convex-hull and polyhedral extreme-vertex invariance,
   and the Chrystal–Welzl trichotomy showing that the minimum enclosing circle of any nonempty
   finite planar point set is uniquely determined by a singleton, a pair diameter circle, or a
   noncollinear triangle circumcircle.
3. **Diameter necessity, acute-triangle counterexamples, and stopping certificates**:
   necessity of `Metric.diam Ω ≤ 2 * ρ` for coverage by a radius-`ρ` disk, coincidence of the
   minimum enclosing circle of an acute planar triangle with its circumcircle, the Law of Sines
   formula `D / (2 * sin γ)` and strict inequality `D / 2 < enclosingRadius`, explicit equilateral
   triangles of diameter `2 * ρ` not covered by any radius-`ρ` disk for every `ρ > 0`, and the
   terminal stopping certificate `enclosingRadius Ω ≤ ρ - δ`.

## Main declarations

- `BearingLocalization.isClosed_polyhedron_plane`,
  `BearingLocalization.isCompact_polyhedron_plane`,
  `BearingLocalization.finite_extremePoints_polyhedron`,
  `BearingLocalization.exists_linearIndependent_active_pair_of_mem_extremePoints`,
  `BearingLocalization.convexHull_extremePoints_polyhedron`,
  `BearingLocalization.extremePoints_polyhedron_nonempty`,
  `BearingLocalization.convexHull_toFinset_extremePoints_polyhedron`
- `BearingLocalization.diam_convexHull_finset`,
  `BearingLocalization.diam_polyhedron_eq_sup_extremePoints`
- `BearingLocalization.enclosingCenter`, `BearingLocalization.enclosingRadius`,
  `BearingLocalization.extEnclosingRadius`,
  `BearingLocalization.enclosingRadius_convexHull`,
  `BearingLocalization.enclosingCenter_convexHull`,
  `BearingLocalization.enclosingRadius_polyhedron_eq_extremePoints`,
  `BearingLocalization.enclosingCenter_polyhedron_eq_extremePoints`,
  `BearingLocalization.enclosingCircle_finset_trichotomy`
- `BearingLocalization.diam_le_two_mul_of_subset_closedBall`,
  `BearingLocalization.circumcenter_mem_convexHull_of_acute_triangle`,
  `BearingLocalization.enclosingCenter_acute_triangle`,
  `BearingLocalization.enclosingRadius_acute_triangle`,
  `BearingLocalization.enclosingRadius_acute_triangle_eq_div_two_sin`,
  `BearingLocalization.half_dist_lt_enclosingRadius_acute_triangle`,
  `BearingLocalization.exists_acute_triangle_diam_eq_two_mul_not_covered`
- `BearingLocalization.norm_sub_enclosingCenter_le_of_stop`,
  `BearingLocalization.norm_sub_enclosingCenter_le_rho`

## Source correspondence

Source preprint: `arXiv:2610.07893v1` (`main.tex`).

- Section II-B (lines 66–71, ):
  `BearingLocalization.isClosed_polyhedron_plane`,
  `BearingLocalization.isCompact_polyhedron_plane`,
  `BearingLocalization.finite_extremePoints_polyhedron`,
  `BearingLocalization.exists_linearIndependent_active_pair_of_mem_extremePoints`,
  `BearingLocalization.convexHull_extremePoints_polyhedron`,
  `BearingLocalization.extremePoints_polyhedron_nonempty`,
  `BearingLocalization.convexHull_toFinset_extremePoints_polyhedron`,
  `BearingLocalization.diam_convexHull_finset`,
  `BearingLocalization.diam_polyhedron_eq_sup_extremePoints`.
- Section II-C (lines 80–89, ):
  `BearingLocalization.enclosingCenter`, `BearingLocalization.enclosingCenter_def`,
  `BearingLocalization.enclosingRadius`, `BearingLocalization.enclosingRadius_def`,
  `BearingLocalization.extEnclosingRadius`, `BearingLocalization.extEnclosingRadius_def`,
  `BearingLocalization.extEnclosingRadius_empty`,
  `BearingLocalization.extEnclosingRadius_singleton`,
  `BearingLocalization.extEnclosingRadius_of_unbounded`,
  `BearingLocalization.extEnclosingRadius_of_nonempty_isBounded`,
  `BearingLocalization.enclosingRadius_eq_circumradius`,
  `BearingLocalization.enclosingRadius_nonneg`,
  `BearingLocalization.enclosingCenter_singleton`,
  `BearingLocalization.enclosingRadius_singleton`,
  `BearingLocalization.subset_closedBall_enclosingCenter`,
  `BearingLocalization.norm_sub_enclosingCenter_le`,
  `BearingLocalization.enclosingRadius_le_of_subset_closedBall`,
  `BearingLocalization.eq_enclosingCenter_of_subset_closedBall`,
  `BearingLocalization.enclosingRadius_convexHull`,
  `BearingLocalization.enclosingCenter_convexHull`,
  `BearingLocalization.enclosingRadius_polyhedron_eq_extremePoints`,
  `BearingLocalization.enclosingCenter_polyhedron_eq_extremePoints`,
  `BearingLocalization.enclosingCircle_finset_trichotomy`.
- Section II-C (lines 90–102, , ):
  `BearingLocalization.diam_le_two_mul_of_subset_closedBall`,
  `BearingLocalization.circumcenter_mem_convexHull_of_acute_triangle`,
  `BearingLocalization.enclosingCenter_acute_triangle`,
  `BearingLocalization.enclosingRadius_acute_triangle`,
  `BearingLocalization.enclosingRadius_acute_triangle_eq_div_two_sin`,
  `BearingLocalization.half_dist_lt_enclosingRadius_acute_triangle`,
  `BearingLocalization.exists_acute_triangle_diam_eq_two_mul_not_covered`,
  `BearingLocalization.norm_sub_enclosingCenter_le_of_stop`,
  `BearingLocalization.norm_sub_enclosingCenter_le_rho`.

## Formalization Notes

None.
-/

public section

open Set
open scoped ENNReal RealInnerProductSpace

namespace BearingLocalization

/-! ### 1. Planar Half-Plane Polyhedra, Extreme Vertices, and Diameter -/

section Polyhedron

/-- Every half-plane intersection `TauCeti.polyhedron f c` in `EuclideanSpace ℝ (Fin 2)` is
topologically closed. -/
theorem isClosed_polyhedron_plane {ι : Type*}
    (f : ι → Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))) (c : ι → ℝ) :
    IsClosed (TauCeti.polyhedron f c) := by
  have h_eq : TauCeti.polyhedron f c = ⋂ j, {x : EuclideanSpace ℝ (Fin 2) | c j ≤ f j x} := by
    ext x
    simp
  rw [h_eq]
  exact isClosed_iInter fun j ↦ isClosed_le continuous_const (f j).continuous_of_finiteDimensional

/-- Every bounded half-plane polyhedron `TauCeti.polyhedron f c` in `EuclideanSpace ℝ (Fin 2)` is
compact. -/
theorem isCompact_polyhedron_plane {ι : Type*}
    {f : ι → Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))} {c : ι → ℝ}
    (hbdd : Bornology.IsBounded (TauCeti.polyhedron f c)) :
    IsCompact (TauCeti.polyhedron f c) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_polyhedron_plane f c) hbdd

/-- A planar polyhedron `TauCeti.polyhedron f c` defined by finitely many half-planes has only
finitely many extreme points, since the active-constraint map `TauCeti.activeSet f c` is injective
on the extreme points. -/
theorem finite_extremePoints_polyhedron {ι : Type*} [Finite ι]
    (f : ι → Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))) (c : ι → ℝ) :
    ((TauCeti.polyhedron f c).extremePoints ℝ).Finite := by
  refine Set.Finite.of_injOn (f := TauCeti.activeSet f c) (fun _ _ ↦ mem_univ _) ?_ finite_univ
  intro x hx y hy hact
  obtain ⟨-, hx_ker⟩ := TauCeti.mem_extremePoints_polyhedron_iff.mp hx
  refine sub_eq_zero.mp (hx_ker (x - y) fun j hj ↦ ?_)
  have hjx : f j x = c j := TauCeti.mem_activeSet.mp hj
  have hjy : f j y = c j := TauCeti.mem_activeSet.mp (hact ▸ hj)
  rw [map_sub, hjx, hjy, sub_self]

private lemma eq_basis_combo_fin_two (u : EuclideanSpace ℝ (Fin 2)) :
    u = u 0 • !₂[(1 : ℝ), 0] + u 1 • !₂[(0 : ℝ), 1] := by
  ext i
  fin_cases i <;> simp

/-- Every extreme point `x` of a finite half-plane polyhedron `TauCeti.polyhedron f c` in
`EuclideanSpace ℝ (Fin 2)` is the unique intersection point of two linearly independent active
boundary lines `f j₁ y = c j₁` and `f j₂ y = c j₂`. -/
theorem exists_linearIndependent_active_pair_of_mem_extremePoints {ι : Type*} [Finite ι]
    {f : ι → Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))} {c : ι → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (TauCeti.polyhedron f c).extremePoints ℝ) :
    ∃ j₁ ∈ TauCeti.activeSet f c x, ∃ j₂ ∈ TauCeti.activeSet f c x,
      LinearIndependent ℝ ![f j₁, f j₂] ∧
      ∀ y, f j₁ y = c j₁ → f j₂ y = c j₂ → y = x := by
  obtain ⟨-, hker⟩ := TauCeti.mem_extremePoints_polyhedron_iff.mp hx
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [e₀] at h0
  have hex₁ : ∃ j₁ ∈ TauCeti.activeSet f c x, f j₁ ≠ 0 := by
    by_contra! hzero
    exact he₀_ne (hker e₀ fun j hj ↦ by simp [hzero j hj])
  obtain ⟨j₁, hj₁, hfj₁_ne⟩ := hex₁
  let w : EuclideanSpace ℝ (Fin 2) := f j₁ e₁ • e₀ - f j₁ e₀ • e₁
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hfj₁_ne
    ext z
    have h0 : f j₁ e₁ = 0 := by
      simpa [w, e₀, e₁] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hw0
    have h1 : f j₁ e₀ = 0 := by
      simpa [w, e₀, e₁] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hw0
    rw [eq_basis_combo_fin_two z, map_add, map_smul, map_smul, h1, h0]
    simp
  have hfj₁_w : f j₁ w = 0 := by
    simp only [w, map_sub, map_smul, smul_eq_mul]
    ring
  have hex₂ : ∃ j₂ ∈ TauCeti.activeSet f c x, f j₂ w ≠ 0 := by
    by_contra! hw_all
    exact hw_ne (hker w hw_all)
  obtain ⟨j₂, hj₂, hfj₂_w⟩ := hex₂
  refine ⟨j₁, hj₁, j₂, hj₂, ?_, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro a b hab
    have eval_w := LinearMap.congr_fun hab w
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
      hfj₁_w, mul_zero, zero_add] at eval_w
    have hb0 : b = 0 := (mul_eq_zero.mp eval_w).resolve_right hfj₂_w
    subst hb0
    simp only [zero_smul, add_zero, smul_eq_zero] at hab
    exact ⟨hab.resolve_right hfj₁_ne, rfl⟩
  · intro y hy₁ hy₂
    have hx₁ : f j₁ x = c j₁ := TauCeti.mem_activeSet.mp hj₁
    have hx₂ : f j₂ x = c j₂ := TauCeti.mem_activeSet.mp hj₂
    set u := y - x
    have hu₁ : u 0 * f j₁ e₀ + u 1 * f j₁ e₁ = 0 := by
      have hsub : f j₁ u = 0 := by simp [u, map_sub, hy₁, hx₁]
      rwa [eq_basis_combo_fin_two u, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hsub
    have hu₂ : u 0 * f j₂ e₀ + u 1 * f j₂ e₁ = 0 := by
      have hsub : f j₂ u = 0 := by simp [u, map_sub, hy₂, hx₂]
      rwa [eq_basis_combo_fin_two u, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hsub
    have hdet : f j₁ e₁ * f j₂ e₀ - f j₁ e₀ * f j₂ e₁ ≠ 0 := by
      simpa only [w, map_sub, map_smul, smul_eq_mul] using hfj₂_w
    have hu0 : u 0 = 0 := by
      have hmul : u 0 * (f j₁ e₁ * f j₂ e₀ - f j₁ e₀ * f j₂ e₁) = 0 := by
        linear_combination f j₁ e₁ * hu₂ - f j₂ e₁ * hu₁
      exact (mul_eq_zero.mp hmul).resolve_right hdet
    have hu1 : u 1 = 0 := by
      have hmul : u 1 * (f j₁ e₁ * f j₂ e₀ - f j₁ e₀ * f j₂ e₁) = 0 := by
        linear_combination f j₂ e₀ * hu₁ - f j₁ e₀ * hu₂
      exact (mul_eq_zero.mp hmul).resolve_right hdet
    have hu_zero : u = 0 := by
      rw [eq_basis_combo_fin_two u, hu0, hu1, zero_smul, zero_smul, add_zero]
    exact sub_eq_zero.mp hu_zero

/-- Every bounded half-plane polyhedron `TauCeti.polyhedron f c` in `EuclideanSpace ℝ (Fin 2)`
coincides with the convex hull of its extreme points. -/
theorem convexHull_extremePoints_polyhedron {ι : Type*}
    {f : ι → Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))} {c : ι → ℝ}
    (hbdd : Bornology.IsBounded (TauCeti.polyhedron f c)) :
    convexHull ℝ ((TauCeti.polyhedron f c).extremePoints ℝ) = TauCeti.polyhedron f c :=
  (isCompact_polyhedron_plane hbdd).convexHull_extremePoints TauCeti.convex_polyhedron

/-- Every nonempty bounded half-plane polyhedron `TauCeti.polyhedron f c` in
`EuclideanSpace ℝ (Fin 2)` has at least one extreme point. -/
theorem extremePoints_polyhedron_nonempty {ι : Type*}
    {f : ι → Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))} {c : ι → ℝ}
    (hne : (TauCeti.polyhedron f c).Nonempty)
    (hbdd : Bornology.IsBounded (TauCeti.polyhedron f c)) :
    ((TauCeti.polyhedron f c).extremePoints ℝ).Nonempty := by
  rw [← convexHull_nonempty_iff (𝕜 := ℝ), convexHull_extremePoints_polyhedron hbdd]
  exact hne

/-- For a bounded finite half-plane polyhedron `TauCeti.polyhedron f c` in
`EuclideanSpace ℝ (Fin 2)`, the convex hull of its finite vertex set
`(finite_extremePoints_polyhedron f c).toFinset` equals `TauCeti.polyhedron f c`. -/
theorem convexHull_toFinset_extremePoints_polyhedron {ι : Type*} [Finite ι]
    {f : ι → Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))} {c : ι → ℝ}
    (hbdd : Bornology.IsBounded (TauCeti.polyhedron f c)) :
    convexHull ℝ ((finite_extremePoints_polyhedron f c).toFinset :
      Set (EuclideanSpace ℝ (Fin 2))) = TauCeti.polyhedron f c := by
  rw [Set.Finite.coe_toFinset, convexHull_extremePoints_polyhedron hbdd]

/-- For any nonempty finite planar point set `V`, the diameter of `convexHull ℝ V` equals the
maximum pairwise Euclidean norm `‖p - q‖` over `p, q ∈ V`. -/
theorem diam_convexHull_finset {V : Finset (EuclideanSpace ℝ (Fin 2))} (hV : V.Nonempty) :
    Metric.diam (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2)))) =
      V.sup' hV fun p ↦ V.sup' hV fun q ↦ ‖p - q‖ := by
  set M := V.sup' hV fun p ↦ V.sup' hV fun q ↦ ‖p - q‖
  have ⟨p₀, hp₀⟩ := hV
  have hM_nonneg : 0 ≤ M := by
    have h1 : ‖p₀ - p₀‖ ≤ V.sup' hV fun q ↦ ‖p₀ - q‖ :=
      Finset.le_sup' (fun q ↦ ‖p₀ - q‖) hp₀
    have h2 : (V.sup' hV fun q ↦ ‖p₀ - q‖) ≤ M :=
      Finset.le_sup' (fun p ↦ V.sup' hV fun q ↦ ‖p - q‖) hp₀
    simpa using h1.trans h2
  have hpair_le : ∀ x ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ y ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))), dist x y ≤ M := by
    intro x hx
    have hx_vert : (V : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.closedBall x M := by
      intro q hq
      have hV_sub_q : (V : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.closedBall q M := by
        intro p hp
        rw [Metric.mem_closedBall, dist_eq_norm]
        have h1 : ‖p - q‖ ≤ V.sup' hV fun q' ↦ ‖p - q'‖ :=
          Finset.le_sup' (fun q' ↦ ‖p - q'‖) hq
        exact h1.trans (Finset.le_sup' (fun p' ↦ V.sup' hV fun q' ↦ ‖p' - q'‖) hp)
      have hx_in_q : x ∈ Metric.closedBall q M :=
        convexHull_min hV_sub_q (convex_closedBall q M) hx
      exact Metric.mem_closedBall'.mpr (Metric.mem_closedBall.mp hx_in_q)
    intro y hy
    have hy_in_x : y ∈ Metric.closedBall x M :=
      convexHull_min hx_vert (convex_closedBall x M) hy
    exact Metric.mem_closedBall'.mp hy_in_x
  refine le_antisymm (Metric.diam_le_of_forall_dist_le hM_nonneg hpair_le) ?_
  have hp₀_conv : p₀ ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ hp₀
  have hbdd_conv : Bornology.IsBounded (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2)))) :=
    Metric.isBounded_closedBall.subset fun y hy ↦
      Metric.mem_closedBall'.mpr (hpair_le p₀ hp₀_conv y hy)
  refine Finset.sup'_le hV _ fun p hp ↦ Finset.sup'_le hV _ fun q hq ↦ ?_
  rw [← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem hbdd_conv (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hq)

/-- The diameter of a nonempty bounded finite half-plane polyhedron `TauCeti.polyhedron f c` in
`EuclideanSpace ℝ (Fin 2)` equals the maximum pairwise distance `‖p - q‖` over its finite set of
extreme vertices. -/
theorem diam_polyhedron_eq_sup_extremePoints {ι : Type*} [Finite ι]
    {f : ι → Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))} {c : ι → ℝ}
    (hne : (TauCeti.polyhedron f c).Nonempty)
    (hbdd : Bornology.IsBounded (TauCeti.polyhedron f c)) :
    Metric.diam (TauCeti.polyhedron f c) =
      (finite_extremePoints_polyhedron f c).toFinset.sup'
        ((Set.Finite.toFinset_nonempty _).mpr (extremePoints_polyhedron_nonempty hne hbdd))
        fun p ↦ (finite_extremePoints_polyhedron f c).toFinset.sup'
          ((Set.Finite.toFinset_nonempty _).mpr (extremePoints_polyhedron_nonempty hne hbdd))
          fun q ↦ ‖p - q‖ := by
  have hV : (finite_extremePoints_polyhedron f c).toFinset.Nonempty :=
    (Set.Finite.toFinset_nonempty _).mpr (extremePoints_polyhedron_nonempty hne hbdd)
  simpa only [convexHull_toFinset_extremePoints_polyhedron hbdd] using diam_convexHull_finset hV

end Polyhedron

/-! ### 2. Minimum Enclosing Circle, Convex-Hull Invariance, and Chrystal–Welzl Support -/

section EnclosingCircle

private lemma isBounded_convexHull_plane {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded Ω) : Bornology.IsBounded (convexHull ℝ Ω) := by
  obtain ⟨r, hr⟩ := hbdd.subset_closedBall 0
  exact Metric.isBounded_closedBall.subset (convexHull_min hr (convex_closedBall 0 r))

/-- The unique center `C` of the minimum enclosing circle of a nonempty bounded planar set `Ω`,
defined via the Bruhat–Tits circumcenter `Metric.circumcenter`. -/
noncomputable def enclosingCenter (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) : EuclideanSpace ℝ (Fin 2) :=
  Metric.circumcenter hne hbdd

/-- Definitional equality for `BearingLocalization.enclosingCenter`. -/
theorem enclosingCenter_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) :
    enclosingCenter Ω hne hbdd = Metric.circumcenter hne hbdd := by
  rfl

/-- The real radius of the minimum enclosing circle of a planar set `Ω`, equal to
`Metric.circumradius Ω (Metric.circumcenter h.1 h.2)` when `Ω` is nonempty and bounded, and `0`
otherwise. -/
noncomputable def enclosingRadius (Ω : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  @dite ℝ (Ω.Nonempty ∧ Bornology.IsBounded Ω) (Classical.propDecidable _)
    (fun h ↦ Metric.circumradius Ω (Metric.circumcenter h.1 h.2)) (fun _ ↦ 0)

/-- Definitional equality for `BearingLocalization.enclosingRadius`. -/
theorem enclosingRadius_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    enclosingRadius Ω =
      @dite ℝ (Ω.Nonempty ∧ Bornology.IsBounded Ω) (Classical.propDecidable _)
        (fun h ↦ Metric.circumradius Ω (Metric.circumcenter h.1 h.2)) (fun _ ↦ 0) := by
  rfl

/-- The extended minimum enclosing radius in `ℝ≥0∞`, taking value `0` on the empty set,
`ENNReal.ofReal (enclosingRadius Ω)` on nonempty bounded sets, and `⊤` on unbounded sets. -/
noncomputable def extEnclosingRadius (Ω : Set (EuclideanSpace ℝ (Fin 2))) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (Ω = ∅) (Classical.propDecidable _) 0
    (@ite ℝ≥0∞ (Bornology.IsBounded Ω) (Classical.propDecidable _)
      (ENNReal.ofReal (enclosingRadius Ω)) ⊤)

/-- Definitional equality for `BearingLocalization.extEnclosingRadius`. -/
theorem extEnclosingRadius_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    extEnclosingRadius Ω =
      @ite ℝ≥0∞ (Ω = ∅) (Classical.propDecidable _) 0
        (@ite ℝ≥0∞ (Bornology.IsBounded Ω) (Classical.propDecidable _)
          (ENNReal.ofReal (enclosingRadius Ω)) ⊤) := by
  rfl

/-- For a nonempty bounded planar set `Ω`, `enclosingRadius Ω` equals the circumradius of `Ω`
about `enclosingCenter Ω hne hbdd`. -/
theorem enclosingRadius_eq_circumradius {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) :
    enclosingRadius Ω = Metric.circumradius Ω (enclosingCenter Ω hne hbdd) := by
  rw [enclosingRadius_def, enclosingCenter_def, dite_eq_left ⟨hne, hbdd⟩]

/-- The real minimum enclosing radius `enclosingRadius Ω` is nonnegative for every planar set
`Ω`. -/
theorem enclosingRadius_nonneg (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ enclosingRadius Ω := by
  by_cases h : Ω.Nonempty ∧ Bornology.IsBounded Ω
  · rw [enclosingRadius_def, dite_eq_left h]
    exact Metric.circumradius_nonneg _ _
  · rw [enclosingRadius_def, dite_eq_right h]

/-- The minimum enclosing center of a singleton `{p}` is `p`. -/
@[simp, grind =]
theorem enclosingCenter_singleton (p : EuclideanSpace ℝ (Fin 2))
    (hne : ({p} : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hbdd : Bornology.IsBounded ({p} : Set (EuclideanSpace ℝ (Fin 2)))) :
    enclosingCenter {p} hne hbdd = p := by
  refine (Metric.eq_circumcenter_of_isCircumcenter hne hbdd ?_).symm
  rw [Metric.isCircumcenter_iff]
  intro x
  rw [Metric.circumradius_singleton, dist_self]
  exact Metric.circumradius_nonneg {p} x

/-- The minimum enclosing radius of a singleton `{p}` is `0`. -/
@[simp, grind =]
theorem enclosingRadius_singleton (p : EuclideanSpace ℝ (Fin 2)) :
    enclosingRadius {p} = 0 := by
  rw [enclosingRadius_eq_circumradius (singleton_nonempty p) Bornology.isBounded_singleton,
    enclosingCenter_singleton, Metric.circumradius_singleton, dist_self]

/-- The extended enclosing radius of the empty set is `0`. -/
@[simp, grind =]
theorem extEnclosingRadius_empty :
    extEnclosingRadius (∅ : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
  rw [extEnclosingRadius_def, ite_eq_left rfl]

/-- The extended enclosing radius of a singleton `{p}` is `0`. -/
@[simp, grind =]
theorem extEnclosingRadius_singleton (p : EuclideanSpace ℝ (Fin 2)) :
    extEnclosingRadius {p} = 0 := by
  rw [extEnclosingRadius_def, ite_eq_right (singleton_ne_empty p),
    ite_eq_left Bornology.isBounded_singleton, enclosingRadius_singleton, ENNReal.ofReal_zero]

/-- Every unbounded planar set `Ω` has extended enclosing radius `⊤`. -/
theorem extEnclosingRadius_of_unbounded {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hne : Ω.Nonempty) (hunbdd : ¬ Bornology.IsBounded Ω) :
    extEnclosingRadius Ω = ⊤ := by
  rw [extEnclosingRadius_def, ite_eq_right hne.ne_empty, ite_eq_right hunbdd]

/-- For every nonempty bounded planar set `Ω`, `extEnclosingRadius Ω` coerces `enclosingRadius Ω`
into `ℝ≥0∞`. -/
theorem extEnclosingRadius_of_nonempty_isBounded {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) :
    extEnclosingRadius Ω = ENNReal.ofReal (enclosingRadius Ω) := by
  rw [extEnclosingRadius_def, ite_eq_right hne.ne_empty, ite_eq_left hbdd]

/-- Every nonempty bounded planar set `Ω` is contained in the closed ball centered at
`enclosingCenter Ω hne hbdd` of radius `enclosingRadius Ω`. -/
theorem subset_closedBall_enclosingCenter {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) :
    Ω ⊆ Metric.closedBall (enclosingCenter Ω hne hbdd) (enclosingRadius Ω) := by
  intro P hP
  rw [Metric.mem_closedBall, dist_comm, enclosingRadius_eq_circumradius hne hbdd]
  exact Metric.dist_le_circumradius hbdd hP _

/-- Every point `P ∈ Ω` of a bounded planar set lies within distance `enclosingRadius Ω` of
`enclosingCenter Ω hne hbdd`. -/
theorem norm_sub_enclosingCenter_le {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) {P : EuclideanSpace ℝ (Fin 2)}
    (hP : P ∈ Ω) :
    ‖P - enclosingCenter Ω hne hbdd‖ ≤ enclosingRadius Ω := by
  rw [← dist_eq_norm]
  exact Metric.mem_closedBall.mp (subset_closedBall_enclosingCenter hne hbdd hP)

/-- Optimality of `enclosingRadius`: if a nonempty planar set `Ω` is contained in
`Metric.closedBall C r`, then `enclosingRadius Ω ≤ r`. -/
theorem enclosingRadius_le_of_subset_closedBall {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hne : Ω.Nonempty) {C : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hsub : Ω ⊆ Metric.closedBall C r) :
    enclosingRadius Ω ≤ r := by
  have hbdd : Bornology.IsBounded Ω := Metric.isBounded_closedBall.subset hsub
  rw [enclosingRadius_eq_circumradius hne hbdd, enclosingCenter_def]
  refine (Metric.isCircumcenter_iff.mp (Metric.isCircumcenter_circumcenter hne hbdd) C).trans ?_
  exact Metric.circumradius_le hne fun P hP ↦ Metric.mem_closedBall'.mp (hsub hP)

/-- Uniqueness of `enclosingCenter`: if a nonempty bounded planar set `Ω` is enclosed by the
closed ball of radius `enclosingRadius Ω` centered at `C`, then `C = enclosingCenter Ω hne hbdd`. -/
theorem eq_enclosingCenter_of_subset_closedBall {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) {C : EuclideanSpace ℝ (Fin 2)}
    (hsub : Ω ⊆ Metric.closedBall C (enclosingRadius Ω)) :
    C = enclosingCenter Ω hne hbdd := by
  refine Metric.eq_circumcenter_of_isCircumcenter hne hbdd ?_
  rw [Metric.isCircumcenter_iff]
  intro x
  have hC_le : Metric.circumradius Ω C ≤ enclosingRadius Ω :=
    Metric.circumradius_le hne fun P hP ↦ Metric.mem_closedBall'.mp (hsub hP)
  rw [enclosingRadius_eq_circumradius hne hbdd, enclosingCenter_def] at hC_le
  exact hC_le.trans (Metric.isCircumcenter_iff.mp (Metric.isCircumcenter_circumcenter hne hbdd) x)

/-- Taking the convex hull preserves `enclosingCenter` for every nonempty bounded planar set `Ω`. -/
theorem enclosingCenter_convexHull {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    {hne' : (convexHull ℝ Ω).Nonempty} {hbdd' : Bornology.IsBounded (convexHull ℝ Ω)} :
    enclosingCenter (convexHull ℝ Ω) hne' hbdd' = enclosingCenter Ω hne hbdd := by
  refine (Metric.eq_circumcenter_of_isCircumcenter hne' hbdd' ?_).symm
  exact (Metric.isCircumcenter_convexHull_iff hbdd).mpr
    (Metric.isCircumcenter_circumcenter hne hbdd)

/-- Taking the convex hull preserves `enclosingRadius` for every planar set `Ω`. -/
@[simp, grind =]
theorem enclosingRadius_convexHull (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    enclosingRadius (convexHull ℝ Ω) = enclosingRadius Ω := by
  by_cases h : Ω.Nonempty ∧ Bornology.IsBounded Ω
  · obtain ⟨hne, hbdd⟩ := h
    have hne' : (convexHull ℝ Ω).Nonempty := hne.convexHull
    have hbdd' : Bornology.IsBounded (convexHull ℝ Ω) := isBounded_convexHull_plane hbdd
    rw [enclosingRadius_eq_circumradius hne' hbdd', enclosingRadius_eq_circumradius hne hbdd,
      enclosingCenter_convexHull hne hbdd, Metric.circumradius_convexHull hbdd]
  · have h' : ¬ ((convexHull ℝ Ω).Nonempty ∧ Bornology.IsBounded (convexHull ℝ Ω)) := by
      rintro ⟨hne', hbdd'⟩
      exact h ⟨convexHull_nonempty_iff.mp hne', hbdd'.subset (subset_convexHull ℝ Ω)⟩
    rw [enclosingRadius_def, enclosingRadius_def, dite_eq_right h', dite_eq_right h]

/-- For a bounded planar half-plane polyhedron `TauCeti.polyhedron f c`, its minimum enclosing
radius equals the minimum enclosing radius of its extreme points. -/
theorem enclosingRadius_polyhedron_eq_extremePoints {ι : Type*}
    {f : ι → Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))} {c : ι → ℝ}
    (hbdd : Bornology.IsBounded (TauCeti.polyhedron f c)) :
    enclosingRadius (TauCeti.polyhedron f c) =
      enclosingRadius ((TauCeti.polyhedron f c).extremePoints ℝ) := by
  nth_rw 1 [← convexHull_extremePoints_polyhedron hbdd]
  rw [enclosingRadius_convexHull]

/-- For a nonempty bounded planar half-plane polyhedron `TauCeti.polyhedron f c`, its minimum
enclosing center equals the minimum enclosing center of its extreme points. -/
theorem enclosingCenter_polyhedron_eq_extremePoints {ι : Type*}
    {f : ι → Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))} {c : ι → ℝ}
    (hne : (TauCeti.polyhedron f c).Nonempty)
    (hbdd : Bornology.IsBounded (TauCeti.polyhedron f c)) :
    enclosingCenter (TauCeti.polyhedron f c) hne hbdd =
      enclosingCenter ((TauCeti.polyhedron f c).extremePoints ℝ)
        (extremePoints_polyhedron_nonempty hne hbdd) (hbdd.subset extremePoints_subset) := by
  have heq := convexHull_extremePoints_polyhedron hbdd
  have hne_ext := extremePoints_polyhedron_nonempty hne hbdd
  have hbdd_ext : Bornology.IsBounded ((TauCeti.polyhedron f c).extremePoints ℝ) :=
    hbdd.subset extremePoints_subset
  have hne_conv : (convexHull ℝ ((TauCeti.polyhedron f c).extremePoints ℝ)).Nonempty :=
    hne_ext.convexHull
  have hbdd_conv : Bornology.IsBounded (convexHull ℝ ((TauCeti.polyhedron f c).extremePoints ℝ)) :=
    isBounded_convexHull_plane hbdd_ext
  have hcongr : enclosingCenter (TauCeti.polyhedron f c) hne hbdd =
      enclosingCenter (convexHull ℝ ((TauCeti.polyhedron f c).extremePoints ℝ))
        hne_conv hbdd_conv := by
    congr 1
    exact heq.symm
  exact hcongr.trans (enclosingCenter_convexHull hne_ext hbdd_ext)

/-- **Chrystal–Welzl Three-Point Support Theorem**: for any nonempty finite planar set `V`, the
minimum enclosing circle of `V` is either (1) a zero-radius circle at the unique vertex of a
singleton `V = {p}`, (2) the diameter circle of two distinct vertices `p, q ∈ V` enclosing `V`, or
(3) the circumcircle of an affinely independent triangle of three vertices in `V` enclosing `V`. -/
theorem enclosingCircle_finset_trichotomy {V : Finset (EuclideanSpace ℝ (Fin 2))}
    (hV : V.Nonempty) :
    let hne : (V : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := V.coe_nonempty.mpr hV
    let hbdd : Bornology.IsBounded (V : Set (EuclideanSpace ℝ (Fin 2))) := V.finite_toSet.isBounded
    (∃ p ∈ V, V = {p} ∧
      enclosingCenter (V : Set (EuclideanSpace ℝ (Fin 2))) hne hbdd = p ∧
      enclosingRadius (V : Set (EuclideanSpace ℝ (Fin 2))) = 0) ∨
    (∃ p ∈ V, ∃ q ∈ V, p ≠ q ∧
      enclosingCenter (V : Set (EuclideanSpace ℝ (Fin 2))) hne hbdd = midpoint ℝ p q ∧
      enclosingRadius (V : Set (EuclideanSpace ℝ (Fin 2))) = dist p q / 2 ∧
      (V : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        Metric.closedBall (midpoint ℝ p q) (dist p q / 2)) ∨
    (∃ Δ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      (∀ i, Δ.points i ∈ V) ∧
      enclosingCenter (V : Set (EuclideanSpace ℝ (Fin 2))) hne hbdd = Δ.circumcenter ∧
      enclosingRadius (V : Set (EuclideanSpace ℝ (Fin 2))) = Δ.circumradius ∧
      (V : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        Metric.closedBall Δ.circumcenter Δ.circumradius) := by
  classical
  intro hne hbdd
  let A : Set (EuclideanSpace ℝ (Fin 2)) := (V : Set (EuclideanSpace ℝ (Fin 2)))
  have hcomp : IsCompact A := V.finite_toSet.isCompact
  set c := enclosingCenter A hne hbdd
  set R := enclosingRadius A
  have hR_eq : R = Metric.circumradius A c := enclosingRadius_eq_circumradius hne hbdd
  have hsub_all : A ⊆ Metric.closedBall c R := subset_closedBall_enclosingCenter hne hbdd
  have hc_mem : c ∈ convexHull ℝ (Metric.circumcenterContactSet A c) :=
    (Metric.isCircumcenter_iff_mem_convexHull_circumcenterContactSet hne hcomp).mp
      (Metric.isCircumcenter_circumcenter hne hbdd)
  rw [convexHull_eq_union] at hc_mem
  simp only [mem_iUnion, exists_prop] at hc_mem
  obtain ⟨S, hS_sub, hS_aff, hc_S⟩ := hc_mem
  have hS_ne : S.Nonempty :=
    Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨c, hc_S⟩)
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
  have hS_le : S.card ≤ 3 := by
    have hcard := hS_aff.card_le_finrank_succ
    rw [Fintype.card_coe] at hcard
    have hdim : Module.finrank ℝ
        (vectorSpan ℝ (Set.range ((↑) : S → EuclideanSpace ℝ (Fin 2)))) ≤ 2 :=
      (Submodule.finrank_le _).trans_eq (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
    omega
  have hcard_cases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hcard_cases with h1 | h2 | h3
  · left
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
    have hp_contact : p ∈ Metric.circumcenterContactSet A c := hS_sub (Finset.mem_singleton_self p)
    have hpV : p ∈ V := hp_contact.1
    have hc_eq : c = p := by simpa using hc_S
    have hR_zero : R = 0 := by
      rw [hR_eq, ← hp_contact.2, hc_eq, dist_self]
    have hV_eq : V = {p} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hpV, fun q hq ↦ ?_⟩
      have hq_ball : q ∈ Metric.closedBall p 0 := by
        simpa [hc_eq, hR_zero] using hsub_all hq
      simpa using hq_ball
    exact ⟨p, hpV, hV_eq, hc_eq, hR_zero⟩
  · right; left
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp h2
    have hp_c : p ∈ Metric.circumcenterContactSet A c := hS_sub (Finset.mem_insert_self p {q})
    have hq_c : q ∈ Metric.circumcenterContactSet A c :=
      hS_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
    have hc_seg : c ∈ segment ℝ p q := by
      simpa [Finset.coe_insert, Finset.coe_singleton, convexHull_pair] using hc_S
    obtain ⟨a, b, ha, hb, hab, hab_eq⟩ := hc_seg
    have hcp : dist c p = b * dist p q := by
      have hsub : c - p = b • (q - p) := by
        calc c - p = (a • p + b • q) - (a + b) • p := by rw [hab_eq, hab, one_smul]
          _ = b • (q - p) := by module
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hb, ← dist_eq_norm, dist_comm]
    have hcq : dist c q = a * dist p q := by
      have hsub : c - q = a • (p - q) := by
        calc c - q = (a • p + b • q) - (a + b) • q := by rw [hab_eq, hab, one_smul]
          _ = a • (p - q) := by module
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ha, ← dist_eq_norm]
    have hd_pos : 0 < dist p q := dist_pos.mpr hpq
    have hdist_eq : dist c p = dist c q := hp_c.2.trans hq_c.2.symm
    have hab_same : a = b := mul_right_cancel₀ hd_pos.ne' (hcq.symm.trans (hdist_eq.symm.trans hcp))
    have ha_half : a = 1 / 2 := by linarith
    have hb_half : b = 1 / 2 := by linarith
    have hc_mid : c = midpoint ℝ p q := by
      rw [← hab_eq, ha_half, hb_half, midpoint_eq_smul_add, invOf_eq_inv]
      norm_num [smul_add]
    have hR_half : R = dist p q / 2 := by
      rw [hR_eq, ← hp_c.2, hcp, hb_half]
      ring
    refine ⟨p, hp_c.1, q, hq_c.1, hpq, hc_mid, hR_half, ?_⟩
    simpa only [hc_mid, hR_half] using hsub_all
  · right; right
    let e : Fin 3 ≃ S := (Fintype.equivFinOfCardEq (by simp [h3])).symm
    let Δ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ⟨fun i ↦ (e i : EuclideanSpace ℝ (Fin 2)), hS_aff.comp_embedding e.toEmbedding⟩
    have hrange : Set.range Δ.points = (S : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext x
      simp only [Δ, mem_range, Finset.mem_coe]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
    have hc_aff : c ∈ affineSpan ℝ (Set.range Δ.points) := by
      rw [hrange]
      exact convexHull_subset_affineSpan (S : Set (EuclideanSpace ℝ (Fin 2))) hc_S
    have hdist_i : ∀ i : Fin 3, dist (Δ.points i) c = R := by
      intro i
      rw [dist_comm, hR_eq]
      exact (hS_sub (e i).2).2
    have hc_circ : c = Δ.circumcenter := Δ.eq_circumcenter_of_dist_eq hc_aff hdist_i
    have hR_circ : R = Δ.circumradius := Δ.eq_circumradius_of_dist_eq hc_aff hdist_i
    refine ⟨Δ, fun i ↦ (hS_sub (e i).2).1, hc_circ, hR_circ, ?_⟩
    simpa only [hc_circ, hR_circ] using hsub_all

end EnclosingCircle

/-! ### 3. Diameter Necessity, Acute-Triangle Circumcircles, and Certified Stopping -/

section AcuteAndStopping

/-- Necessary diameter condition for disk coverage: if `Ω ⊆ Metric.closedBall C ρ` with `0 ≤ ρ`,
then `Metric.diam Ω ≤ 2 * ρ`. -/
theorem diam_le_two_mul_of_subset_closedBall {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {C : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ}
    (hsub : Ω ⊆ Metric.closedBall C ρ) (hρ : 0 ≤ ρ) :
    Metric.diam Ω ≤ 2 * ρ := by
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
  have hxC : dist x C ≤ ρ := Metric.mem_closedBall.mp (hsub hx)
  have hyC : dist y C ≤ ρ := Metric.mem_closedBall.mp (hsub hy)
  linarith [dist_triangle_right x y C]

private lemma inner_vsub_pos_of_angle_lt_pi_div_two
    {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)} (h₁₂ : p₁ ≠ p₂) (h₃₂ : p₃ ≠ p₂)
    (hangle : EuclideanGeometry.angle p₁ p₂ p₃ < Real.pi / 2) :
    0 < ⟪p₁ -ᵥ p₂, p₃ -ᵥ p₂⟫ := by
  have hcos_pos : 0 < Real.cos (EuclideanGeometry.angle p₁ p₂ p₃) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, hangle⟩
    linarith [EuclideanGeometry.angle_nonneg p₁ p₂ p₃, Real.pi_pos]
  have hn₁ : 0 < ‖p₁ -ᵥ p₂‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr h₁₂)
  have hn₃ : 0 < ‖p₃ -ᵥ p₂‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr h₃₂)
  rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm]
  exact mul_pos hcos_pos (mul_pos hn₁ hn₃)

/-- For an acute planar triangle `Δ` (all three interior angles strictly less than `π / 2`), its
circumcenter lies in `convexHull ℝ (Set.range Δ.points)`. -/
theorem circumcenter_mem_convexHull_of_acute_triangle
    {Δ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hacute : ∀ i₁ i₂ i₃ : Fin 3, i₁ ≠ i₂ → i₃ ≠ i₂ → i₁ ≠ i₃ →
      EuclideanGeometry.angle (Δ.points i₁) (Δ.points i₂) (Δ.points i₃) < Real.pi / 2) :
    Δ.circumcenter ∈ convexHull ℝ (Set.range Δ.points) := by
  set A := Δ.points 0
  set B := Δ.points 1
  set C := Δ.points 2
  have hp : ![A, B, C] = Δ.points := by
    ext i
    fin_cases i <;> rfl
  have hSA : 0 < EuclideanGeometry.innerFactorA A B C := by
    rw [EuclideanGeometry.innerFactorA_apply]
    exact inner_vsub_pos_of_angle_lt_pi_div_two
      (Δ.independent.injective.ne (by decide : (1 : Fin 3) ≠ 0))
      (Δ.independent.injective.ne (by decide : (2 : Fin 3) ≠ 0))
      (hacute 1 0 2 (by decide) (by decide) (by decide))
  have hSB : 0 < EuclideanGeometry.innerFactorB A B C := by
    rw [EuclideanGeometry.innerFactorB_apply]
    exact inner_vsub_pos_of_angle_lt_pi_div_two
      (Δ.independent.injective.ne (by decide : (2 : Fin 3) ≠ 1))
      (Δ.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1))
      (hacute 2 1 0 (by decide) (by decide) (by decide))
  have hSC : 0 < EuclideanGeometry.innerFactorC A B C := by
    rw [EuclideanGeometry.innerFactorC_apply]
    exact inner_vsub_pos_of_angle_lt_pi_div_two
      (Δ.independent.injective.ne (by decide : (0 : Fin 3) ≠ 2))
      (Δ.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2))
      (hacute 0 2 1 (by decide) (by decide) (by decide))
  set u := ‖B -ᵥ C‖ ^ 2 * EuclideanGeometry.innerFactorA A B C
  set v := ‖C -ᵥ A‖ ^ 2 * EuclideanGeometry.innerFactorB A B C
  set w := ‖A -ᵥ B‖ ^ 2 * EuclideanGeometry.innerFactorC A B C
  have hu : 0 ≤ u := mul_nonneg (sq_nonneg _) hSA.le
  have hv : 0 ≤ v := mul_nonneg (sq_nonneg _) hSB.le
  have hw : 0 ≤ w := mul_nonneg (sq_nonneg _) hSC.le
  have hsum_pos : 0 < u + v + w :=
    EuclideanGeometry.circumcenter_weight_sum_pos (EuclideanGeometry.triangle_affineIndependent Δ)
  have hsum_one : ∑ i : Fin 3, EuclideanGeometry.baryWeights u v w i = 1 :=
    EuclideanGeometry.sum_baryWeights hsum_pos.ne'
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      0 ≤ EuclideanGeometry.baryWeights u v w i := by
    intro i _
    fin_cases i
    · rw [Fin.zero_eta, EuclideanGeometry.baryWeights_zero]
      positivity
    · rw [Fin.mk_one, EuclideanGeometry.baryWeights_one]
      positivity
    · simp only [Fin.reduceFinMk, EuclideanGeometry.baryWeights_two]
      positivity
  rw [← EuclideanGeometry.baryCircumcenter_eq_circumcenter Δ,
    EuclideanGeometry.baryCircumcenter_def, EuclideanGeometry.baryPoint_def, hp]
  exact affineCombination_mem_convexHull hw_nn hsum_one

private lemma isCircumcenter_range_of_acute_triangle
    {Δ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hacute : ∀ i₁ i₂ i₃ : Fin 3, i₁ ≠ i₂ → i₃ ≠ i₂ → i₁ ≠ i₃ →
      EuclideanGeometry.angle (Δ.points i₁) (Δ.points i₂) (Δ.points i₃) < Real.pi / 2) :
    Metric.IsCircumcenter (Set.range Δ.points) Δ.circumcenter ∧
      Metric.circumradius (Set.range Δ.points) Δ.circumcenter = Δ.circumradius := by
  let S := Set.range Δ.points
  have hS_ne : S.Nonempty := range_nonempty Δ.points
  have hS_comp : IsCompact S := isCompact_range continuous_of_discreteTopology
  have hrad : Metric.circumradius S Δ.circumcenter = Δ.circumradius := by
    refine le_antisymm ?_ ?_
    · refine Metric.circumradius_le hS_ne ?_
      rintro _ ⟨i, rfl⟩
      exact (Δ.dist_circumcenter_eq_circumradius' i).le
    · have h0 := Metric.dist_le_circumradius hS_comp.isBounded (mem_range_self 0) Δ.circumcenter
      rwa [Δ.dist_circumcenter_eq_circumradius' 0] at h0
  have hsub_contact : S ⊆ Metric.circumcenterContactSet S Δ.circumcenter := by
    rintro _ ⟨i, rfl⟩
    exact ⟨mem_range_self i, (Δ.dist_circumcenter_eq_circumradius' i).trans hrad.symm⟩
  have hmem_contact : Δ.circumcenter ∈
      convexHull ℝ (Metric.circumcenterContactSet S Δ.circumcenter) :=
    convexHull_mono hsub_contact (circumcenter_mem_convexHull_of_acute_triangle hacute)
  exact ⟨(Metric.isCircumcenter_iff_mem_convexHull_circumcenterContactSet hS_ne hS_comp).mpr
    hmem_contact, hrad⟩

/-- For an acute planar triangle `Δ`, the minimum enclosing center of
`convexHull ℝ (Set.range Δ.points)` equals `Δ.circumcenter`. -/
theorem enclosingCenter_acute_triangle
    {Δ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hacute : ∀ i₁ i₂ i₃ : Fin 3, i₁ ≠ i₂ → i₃ ≠ i₂ → i₁ ≠ i₃ →
      EuclideanGeometry.angle (Δ.points i₁) (Δ.points i₂) (Δ.points i₃) < Real.pi / 2)
    (hne : (convexHull ℝ (Set.range Δ.points)).Nonempty)
    (hbdd : Bornology.IsBounded (convexHull ℝ (Set.range Δ.points))) :
    enclosingCenter (convexHull ℝ (Set.range Δ.points)) hne hbdd = Δ.circumcenter := by
  have hS_ne : (Set.range Δ.points).Nonempty := range_nonempty Δ.points
  have hS_bdd : Bornology.IsBounded (Set.range Δ.points) :=
    (isCompact_range continuous_of_discreteTopology).isBounded
  rw [enclosingCenter_convexHull hS_ne hS_bdd, enclosingCenter_def]
  exact (Metric.eq_circumcenter_of_isCircumcenter hS_ne hS_bdd
    (isCircumcenter_range_of_acute_triangle hacute).1).symm

/-- For an acute planar triangle `Δ`, the minimum enclosing radius of
`convexHull ℝ (Set.range Δ.points)` equals `Δ.circumradius`. -/
theorem enclosingRadius_acute_triangle
    {Δ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hacute : ∀ i₁ i₂ i₃ : Fin 3, i₁ ≠ i₂ → i₃ ≠ i₂ → i₁ ≠ i₃ →
      EuclideanGeometry.angle (Δ.points i₁) (Δ.points i₂) (Δ.points i₃) < Real.pi / 2) :
    enclosingRadius (convexHull ℝ (Set.range Δ.points)) = Δ.circumradius := by
  have hS_ne : (Set.range Δ.points).Nonempty := range_nonempty Δ.points
  have hS_bdd : Bornology.IsBounded (Set.range Δ.points) :=
    (isCompact_range continuous_of_discreteTopology).isBounded
  obtain ⟨hc, hrad⟩ := isCircumcenter_range_of_acute_triangle hacute
  have hc_eq : enclosingCenter (Set.range Δ.points) hS_ne hS_bdd = Δ.circumcenter :=
    (Metric.eq_circumcenter_of_isCircumcenter hS_ne hS_bdd hc).symm
  rw [enclosingRadius_convexHull, enclosingRadius_eq_circumradius hS_ne hS_bdd, hc_eq, hrad]

/-- Law of Sines for the minimum enclosing radius of an acute planar triangle `Δ`: for any three
distinct vertex indices `i₁, i₂, i₃`, the enclosing radius equals
`dist (Δ.points i₁) (Δ.points i₃) / (2 * sin (∠ (Δ.points i₁) (Δ.points i₂) (Δ.points i₃)))`. -/
theorem enclosingRadius_acute_triangle_eq_div_two_sin
    {Δ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hacute : ∀ i₁ i₂ i₃ : Fin 3, i₁ ≠ i₂ → i₃ ≠ i₂ → i₁ ≠ i₃ →
      EuclideanGeometry.angle (Δ.points i₁) (Δ.points i₂) (Δ.points i₃) < Real.pi / 2)
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₃₂ : i₃ ≠ i₂) (h₁₃ : i₁ ≠ i₃) :
    enclosingRadius (convexHull ℝ (Set.range Δ.points)) =
      dist (Δ.points i₁) (Δ.points i₃) /
        (2 * Real.sin (EuclideanGeometry.angle (Δ.points i₁) (Δ.points i₂) (Δ.points i₃))) := by
  rw [enclosingRadius_acute_triangle hacute,
    ← Δ.dist_div_sin_angle_div_two_eq_circumradius h₁₂ h₁₃ h₃₂.symm, div_div, mul_comm]

/-- In an acute planar triangle `Δ`, half the length of any side is strictly smaller than the
minimum enclosing radius of `convexHull ℝ (Set.range Δ.points)`. -/
theorem half_dist_lt_enclosingRadius_acute_triangle
    {Δ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hacute : ∀ i₁ i₂ i₃ : Fin 3, i₁ ≠ i₂ → i₃ ≠ i₂ → i₁ ≠ i₃ →
      EuclideanGeometry.angle (Δ.points i₁) (Δ.points i₂) (Δ.points i₃) < Real.pi / 2)
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₃₂ : i₃ ≠ i₂) (h₁₃ : i₁ ≠ i₃) :
    dist (Δ.points i₁) (Δ.points i₃) / 2 <
      enclosingRadius (convexHull ℝ (Set.range Δ.points)) := by
  set γ := EuclideanGeometry.angle (Δ.points i₁) (Δ.points i₂) (Δ.points i₃)
  have hγ_lt : γ < Real.pi / 2 := hacute i₁ i₂ i₃ h₁₂ h₃₂ h₁₃
  have hγ_nn : 0 ≤ γ := EuclideanGeometry.angle_nonneg _ _ _
  have hsin_nn : 0 ≤ Real.sin γ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hγ_nn (by linarith [Real.pi_pos])
  have hsin_ne : Real.sin γ ≠ 0 := by
    intro h0
    have hlaw := Δ.dist_div_sin_angle_div_two_eq_circumradius h₁₂ h₁₃ h₃₂.symm
    change dist (Δ.points i₁) (Δ.points i₃) / Real.sin γ / 2 = Δ.circumradius at hlaw
    rw [h0, div_zero, zero_div] at hlaw
    exact Δ.circumradius_pos.ne hlaw
  have hsin_pos : 0 < Real.sin γ := lt_of_le_of_ne hsin_nn hsin_ne.symm
  have hsin_lt_one : Real.sin γ < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl hγ_lt
  have hd_pos : 0 < dist (Δ.points i₁) (Δ.points i₃) :=
    dist_pos.mpr (Δ.independent.injective.ne h₁₃)
  rw [enclosingRadius_acute_triangle_eq_div_two_sin hacute h₁₂ h₃₂ h₁₃]
  exact div_lt_div_of_pos_left hd_pos (by positivity) (by linarith)

/-- Insufficiency of the diameter bound `Metric.diam T ≤ 2 * ρ` for disk coverage: for every
`ρ > 0`, there exists a nondegenerate acute planar triangle `Δ` whose convex hull `T` has diameter
`2 * ρ`, satisfies `ρ < enclosingRadius T`, and cannot be covered by any closed disk of radius
`ρ`. -/
theorem exists_acute_triangle_diam_eq_two_mul_not_covered {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Δ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      (∀ i₁ i₂ i₃ : Fin 3, i₁ ≠ i₂ → i₃ ≠ i₂ → i₁ ≠ i₃ →
        EuclideanGeometry.angle (Δ.points i₁) (Δ.points i₂) (Δ.points i₃) < Real.pi / 2) ∧
      Metric.diam (convexHull ℝ (Set.range Δ.points)) = 2 * ρ ∧
      ρ < enclosingRadius (convexHull ℝ (Set.range Δ.points)) ∧
      ∀ C : EuclideanSpace ℝ (Fin 2),
        ¬ (convexHull ℝ (Set.range Δ.points) ⊆ Metric.closedBall C ρ) := by
  classical
  let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[2 * ρ, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := !₂[ρ, ρ * Real.sqrt 3]
  let pts : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![p₀, p₁, p₂]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have haff : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ pts 0, Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : g ⟨1, by decide⟩ • (p₁ - p₀) + g ⟨2, by decide⟩ • (p₂ - p₀) = 0 := by
      have h_univ : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by
        ext ⟨x, hx⟩
        fin_cases x <;> simp at hx ⊢
      rw [h_univ, Finset.sum_pair (by decide)] at hg
      exact hg
    have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hsum
    simp only [p₀, p₁, p₂, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero, smul_eq_mul, mul_zero, zero_add] at hc1
    have hg2 : g ⟨2, by decide⟩ = 0 :=
      (mul_eq_zero.mp hc1).resolve_right (mul_pos hρ hsqrt3_pos).ne'
    have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsum
    simp only [p₀, p₁, p₂, hg2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
      Matrix.cons_val_zero, sub_zero, smul_eq_mul, zero_mul, add_zero] at hc0
    have hg1 : g ⟨1, by decide⟩ = 0 := (mul_eq_zero.mp hc0).resolve_right (by positivity)
    rcases i with ⟨idx, hidx⟩
    fin_cases idx
    · exact (hidx rfl).elim
    · exact hg1
    · exact hg2
  let Δ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨pts, haff⟩
  have hdist_pair : ∀ {i j : Fin 3}, i ≠ j → dist (Δ.points i) (Δ.points j) = 2 * ρ := by
    have hd01 : dist p₀ p₁ = 2 * ρ := by
      have hsq : dist p₀ p₁ ^ 2 = (2 * ρ) ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [p₀, p₁, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs]
        ring
      nlinarith [dist_nonneg (x := p₀) (y := p₁)]
    have hd02 : dist p₀ p₂ = 2 * ρ := by
      have hsq : dist p₀ p₂ ^ 2 = (2 * ρ) ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [p₀, p₂, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs]
        calc (0 - ρ) ^ 2 + (0 - ρ * Real.sqrt 3) ^ 2
            = ρ ^ 2 + ρ ^ 2 * Real.sqrt 3 ^ 2 := by ring
          _ = (2 * ρ) ^ 2 := by rw [hsqrt3_sq]; ring
      nlinarith [dist_nonneg (x := p₀) (y := p₂)]
    have hd12 : dist p₁ p₂ = 2 * ρ := by
      have hsq : dist p₁ p₂ ^ 2 = (2 * ρ) ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [p₁, p₂, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs]
        calc (2 * ρ - ρ) ^ 2 + (0 - ρ * Real.sqrt 3) ^ 2
            = ρ ^ 2 + ρ ^ 2 * Real.sqrt 3 ^ 2 := by ring
          _ = (2 * ρ) ^ 2 := by rw [hsqrt3_sq]; ring
      nlinarith [dist_nonneg (x := p₁) (y := p₂)]
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hd01
    · exact hd02
    · exact dist_comm p₁ p₀ ▸ hd01
    · exact (hij rfl).elim
    · exact hd12
    · exact dist_comm p₂ p₀ ▸ hd02
    · exact dist_comm p₂ p₁ ▸ hd12
    · exact (hij rfl).elim
  have hacute : ∀ i₁ i₂ i₃ : Fin 3, i₁ ≠ i₂ → i₃ ≠ i₂ → i₁ ≠ i₃ →
      EuclideanGeometry.angle (Δ.points i₁) (Δ.points i₂) (Δ.points i₃) < Real.pi / 2 := by
    intro i₁ i₂ i₃ h₁₂ h₃₂ h₁₃
    set θ := EuclideanGeometry.angle (Δ.points i₁) (Δ.points i₂) (Δ.points i₃)
    have hlaw :=
      EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
        (Δ.points i₁) (Δ.points i₂) (Δ.points i₃)
    rw [hdist_pair h₁₃, hdist_pair h₁₂, hdist_pair h₃₂] at hlaw
    have hcos_pos : 0 < Real.cos θ := by
      have hmul : 8 * ρ ^ 2 * Real.cos θ = 4 * ρ ^ 2 := by
        change _ * Real.cos (EuclideanGeometry.angle (Δ.points i₁) (Δ.points i₂) (Δ.points i₃)) = _
        linarith
      have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
      nlinarith
    by_contra! hge
    have hcos_nonpos : Real.cos θ ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge
        ((EuclideanGeometry.angle_le_pi _ _ _).trans (by linarith [Real.pi_pos]))
    linarith
  have hdiam : Metric.diam (convexHull ℝ (Set.range Δ.points)) = 2 * ρ := by
    let V : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image Δ.points
    have hV_coe : (V : Set (EuclideanSpace ℝ (Fin 2))) = Set.range Δ.points := by
      simp [V]
    have hV_ne : V.Nonempty := ⟨Δ.points 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
    rw [← hV_coe, diam_convexHull_finset hV_ne]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hV_ne _ fun p hp ↦ Finset.sup'_le hV_ne _ fun q hq ↦ ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
      rw [← dist_eq_norm]
      by_cases hij : i = j
      · subst hij; simp [hρ.le]
      · exact (hdist_pair hij).le
    · have h0_mem : Δ.points 0 ∈ V := Finset.mem_image_of_mem _ (Finset.mem_univ 0)
      have h1_mem : Δ.points 1 ∈ V := Finset.mem_image_of_mem _ (Finset.mem_univ 1)
      have h1 : ‖Δ.points 0 - Δ.points 1‖ ≤ V.sup' hV_ne fun q ↦ ‖Δ.points 0 - q‖ :=
        Finset.le_sup' (fun q ↦ ‖Δ.points 0 - q‖) h1_mem
      have h2 : (V.sup' hV_ne fun q ↦ ‖Δ.points 0 - q‖) ≤
          V.sup' hV_ne fun p ↦ V.sup' hV_ne fun q ↦ ‖p - q‖ :=
        Finset.le_sup' (fun p ↦ V.sup' hV_ne fun q ↦ ‖p - q‖) h0_mem
      have h01_norm : ‖Δ.points 0 - Δ.points 1‖ = 2 * ρ := by
        rw [← dist_eq_norm]
        exact hdist_pair (by decide : (0 : Fin 3) ≠ 1)
      linarith
  have hlt_rad : ρ < enclosingRadius (convexHull ℝ (Set.range Δ.points)) := by
    have hlt := half_dist_lt_enclosingRadius_acute_triangle hacute
      (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
    rw [hdist_pair (by decide : (0 : Fin 3) ≠ 2)] at hlt
    linarith
  refine ⟨Δ, hacute, hdiam, hlt_rad, fun C hsub ↦ ?_⟩
  have hT_ne : (convexHull ℝ (Set.range Δ.points)).Nonempty :=
    ⟨Δ.points 0, subset_convexHull ℝ _ (mem_range_self 0)⟩
  exact (not_le_of_gt hlt_rad) (enclosingRadius_le_of_subset_closedBall hT_ne hsub)

/-- Terminal stopping certificate: if the true source `G` lies in a bounded uncertainty set `Ω` and
the stopping condition `enclosingRadius Ω ≤ ρ - δ` holds, then the distance from `G` to
`enclosingCenter Ω ⟨G, hG⟩ hbdd` is bounded by `enclosingRadius Ω` and hence by `ρ - δ`. -/
theorem norm_sub_enclosingCenter_le_of_stop {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {G : EuclideanSpace ℝ (Fin 2)} {ρ δ : ℝ}
    (hG : G ∈ Ω) (hbdd : Bornology.IsBounded Ω) (hstop : enclosingRadius Ω ≤ ρ - δ) :
    ‖G - enclosingCenter Ω ⟨G, hG⟩ hbdd‖ ≤ enclosingRadius Ω ∧
      ‖G - enclosingCenter Ω ⟨G, hG⟩ hbdd‖ ≤ ρ - δ := by
  have hle := norm_sub_enclosingCenter_le ⟨G, hG⟩ hbdd hG
  exact ⟨hle, hle.trans hstop⟩

/-- Terminal service guarantee: if `G ∈ Ω`, `Ω` is bounded, `enclosingRadius Ω ≤ ρ - δ`, and the
safety margin satisfies `0 ≤ δ`, then `‖G - enclosingCenter Ω ⟨G, hG⟩ hbdd‖ ≤ ρ`. -/
theorem norm_sub_enclosingCenter_le_rho {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {G : EuclideanSpace ℝ (Fin 2)} {ρ δ : ℝ}
    (hG : G ∈ Ω) (hbdd : Bornology.IsBounded Ω) (hstop : enclosingRadius Ω ≤ ρ - δ)
    (hδ : 0 ≤ δ) :
    ‖G - enclosingCenter Ω ⟨G, hG⟩ hbdd‖ ≤ ρ := by
  linarith [(norm_sub_enclosingCenter_le_of_stop hG hbdd hstop).2]

end AcuteAndStopping

end BearingLocalization

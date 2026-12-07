module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ao Xiao, Fangfang Zhou, and Qiteng Guo, "Time-Efficient Active Bearing-Only Localization with
Reception and Coverage Guarantees", arXiv:2610.07893v1, https://arxiv.org/abs/2610.07893.
Original paper copyright (c) 2026 Ao Xiao, Fangfang Zhou, and Qiteng Guo, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by or
affiliation with the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_07893.Defs
public import Papers.arxiv_2610_07893.EnclosingCircle

import PaperLib.Geometry.Convex.MinkowskiCaratheodory

/-!
# Wedge-Intersection Regions, Planning Polygons, Heuristic Continuation, and Serpentine Fallback

This module formalizes the multi-reading geometric structures, bounded planning polygons,
continuation candidate generation and heuristic ranking, and outward-rounded padded serpentine
square lattice fallback from Ao Xiao, Fangfang Zhou, and Qiteng Guo, *Time-Efficient Active
Bearing-Only Localization with Reception and Coverage Guarantees* (`arXiv:2610.07893v1`,
Section II-B and Section IV-C):

1. **Retained bearing-wedge intersection $\Omega_n$**: `BearingLocalization.wedgeIntersection`,
   presentation as an intersection of $2|\mathcal{I}_n|$ half-planes
   (`BearingLocalization.exists_polyhedron_eq_wedgeIntersection`), finite extreme-vertex
   characterization, pairwise-vertex diameter, and extreme-vertex
   invariance of `enclosingRadius` and `enclosingCenter`.
2. **Outer-tangent disk approximations and bounded planning polygon $\widehat{\mathcal{F}}_n$**:
   `BearingLocalization.outerDiskPolygon` with $\sqrt{2}$-radial boundedness when $4 \mid N$
   (including the $0.25^\circ$-spaced $1440$-gon), `BearingLocalization.initialPlanningPolygon`
   and `BearingLocalization.clippedPlanningPolygon`, finite polyhedron presentation, true-source
   containment, and convex extension of vertex-level disk coverage
   (`BearingLocalization.subset_closedBall_of_extremePoints_subset`).
3. **Continuation offsets, representative sources, and heuristic score $J(q)$**:
   six lateral offsets (`BearingLocalization.continuationOffsets`, ),
   extreme longitudinal vertices and three representative sources
   (`BearingLocalization.minLocalCoordSVertex`, `BearingLocalization.maxLocalCoordSVertex`,
   `BearingLocalization.representativeSources`), hypothetical noiseless bearings and worst-case
   radius $\widetilde{r}(q)$ (`BearingLocalization.hypotheticalNoiselessBearing`,
   `BearingLocalization.worstCaseHypRadius`), estimated travel time $\ell(q)$
   (`BearingLocalization.estTravelTime`), and the two-regime continuation score $J(q)$
   (`BearingLocalization.heuristicScoreReal`, `BearingLocalization.heuristicScore`,
   ).
4. **Outward-rounded padded serpentine square lattice fallback**:
   bounding-rectangle extrema (`BearingLocalization.rectMinX`, `BearingLocalization.rectMaxX`,
   `BearingLocalization.rectMinY`, `BearingLocalization.rectMaxY`), padded integer index bounds
   (`BearingLocalization.latticeMinI`, `BearingLocalization.latticeMaxI`,
   `BearingLocalization.latticeMinJ`, `BearingLocalization.latticeMaxJ`), serpentine row-by-row
   lattice (`BearingLocalization.serpentineLattice`), and the nearest-lattice-point approximation
   `‖G - p‖ ≤ h * √2 / 2` (`BearingLocalization.exists_mem_serpentineLattice_norm_sub_le`).

## Main declarations

- `BearingLocalization.wedgeIntersection`,
  `BearingLocalization.exists_polyhedron_eq_wedgeIntersection`,
  `BearingLocalization.finite_extremePoints_wedgeIntersection`,
  `BearingLocalization.extremePoints_wedgeIntersection_nonempty`,
  `BearingLocalization.convexHull_extremePoints_wedgeIntersection`,
  `BearingLocalization.diam_wedgeIntersection_eq_sup_extremePoints`,
  `BearingLocalization.enclosingRadius_wedgeIntersection_eq_extremePoints`,
  `BearingLocalization.enclosingCenter_wedgeIntersection_eq_extremePoints`
- `BearingLocalization.outerDiskPolygon`,
  `BearingLocalization.closedBall_subset_outerDiskPolygon`,
  `BearingLocalization.outerDiskPolygon_subset_closedBall_of_dvd`,
  `BearingLocalization.isBounded_outerDiskPolygon`,
  `BearingLocalization.initialPlanningPolygon`,
  `BearingLocalization.clippedPlanningPolygon`,
  `BearingLocalization.exists_polyhedron_eq_clippedPlanningPolygon`,
  `BearingLocalization.finite_extremePoints_clippedPlanningPolygon`,
  `BearingLocalization.convexHull_extremePoints_clippedPlanningPolygon`,
  `BearingLocalization.enclosingCenter_clippedPlanningPolygon_eq_extremePoints`,
  `BearingLocalization.mem_initialPlanningPolygon_of_source`,
  `BearingLocalization.mem_clippedPlanningPolygon_of_source`,
  `BearingLocalization.subset_closedBall_of_extremePoints_subset`,
  `BearingLocalization.isUsable_observe_of_extremePoints_le`
- `BearingLocalization.continuationOffsets`,
  `BearingLocalization.minLocalCoordSVertex`, `BearingLocalization.maxLocalCoordSVertex`,
  `BearingLocalization.representativeSources`,
  `BearingLocalization.hypotheticalNoiselessBearing`, `BearingLocalization.worstCaseHypRadius`,
  `BearingLocalization.le_worstCaseHypRadius_of_mem`,
  `BearingLocalization.estTravelTime`, `BearingLocalization.heuristicScoreReal`,
  `BearingLocalization.heuristicScore`, `BearingLocalization.heuristicScore_of_lt_top`,
  `BearingLocalization.heuristicScore_of_worstCaseHypRadius_le`,
  `BearingLocalization.heuristicScore_of_gt_of_lt_top`
- `BearingLocalization.rectMinX`, `BearingLocalization.rectMaxX`,
  `BearingLocalization.rectMinY`, `BearingLocalization.rectMaxY`,
  `BearingLocalization.latticeMinI`, `BearingLocalization.latticeMaxI`,
  `BearingLocalization.latticeMinJ`, `BearingLocalization.latticeMaxJ`,
  `BearingLocalization.serpentineLattice`, `BearingLocalization.serpentineLattice_ne_nil`,
  `BearingLocalization.pt2_mem_serpentineLattice`, `BearingLocalization.nearestLatticePoint_spec`,
  `BearingLocalization.exists_mem_serpentineLattice_norm_sub_le`,
  `BearingLocalization.exists_mem_serpentineLattice_observe_closeRange`

## Source correspondence

Source preprint: `arXiv:2610.07893v1` (`main.tex`).

- Section II-B (`lines 65–71`, ): `BearingLocalization.wedgeIntersection`,
  `BearingLocalization.exists_polyhedron_eq_wedgeIntersection`,
  `BearingLocalization.finite_extremePoints_wedgeIntersection`,
  `BearingLocalization.extremePoints_wedgeIntersection_nonempty`,
  `BearingLocalization.convexHull_extremePoints_wedgeIntersection`,
  `BearingLocalization.diam_wedgeIntersection_eq_sup_extremePoints`,
  `BearingLocalization.enclosingRadius_wedgeIntersection_eq_extremePoints`,
  `BearingLocalization.enclosingCenter_wedgeIntersection_eq_extremePoints`.
- Section IV-C (`lines 213–222`): `BearingLocalization.outerDiskPolygon`,
  `BearingLocalization.closedBall_subset_outerDiskPolygon`,
  `BearingLocalization.outerDiskPolygon_subset_closedBall_of_dvd`,
  `BearingLocalization.isBounded_outerDiskPolygon`, `BearingLocalization.initialPlanningPolygon`,
  `BearingLocalization.clippedPlanningPolygon`,
  `BearingLocalization.exists_polyhedron_eq_clippedPlanningPolygon`,
  `BearingLocalization.finite_extremePoints_clippedPlanningPolygon`,
  `BearingLocalization.convexHull_extremePoints_clippedPlanningPolygon`,
  `BearingLocalization.enclosingCenter_clippedPlanningPolygon_eq_extremePoints`,
  `BearingLocalization.mem_initialPlanningPolygon_of_source`,
  `BearingLocalization.mem_clippedPlanningPolygon_of_source`,
  `BearingLocalization.subset_closedBall_of_extremePoints_subset`,
  `BearingLocalization.isUsable_observe_of_extremePoints_le`.
- Section IV-C (`lines 216–231`, , ):
  `BearingLocalization.continuationOffsets`, `BearingLocalization.minLocalCoordSVertex`,
  `BearingLocalization.maxLocalCoordSVertex`, `BearingLocalization.representativeSources`,
  `BearingLocalization.hypotheticalNoiselessBearing`, `BearingLocalization.worstCaseHypRadius`,
  `BearingLocalization.le_worstCaseHypRadius_of_mem`,
  `BearingLocalization.estTravelTime`, `BearingLocalization.heuristicScoreReal`,
  `BearingLocalization.heuristicScore`, `BearingLocalization.heuristicScore_of_lt_top`,
  `BearingLocalization.heuristicScore_of_worstCaseHypRadius_le`,
  `BearingLocalization.heuristicScore_of_gt_of_lt_top`.
- Section IV-C and Section IV-D (`lines 233, 240`): `BearingLocalization.rectMinX`,
  `BearingLocalization.rectMaxX`, `BearingLocalization.rectMinY`, `BearingLocalization.rectMaxY`,
  `BearingLocalization.latticeMinI`, `BearingLocalization.latticeMaxI`,
  `BearingLocalization.latticeMinJ`, `BearingLocalization.latticeMaxJ`,
  `BearingLocalization.serpentineLattice`, `BearingLocalization.serpentineLattice_ne_nil`,
  `BearingLocalization.pt2_mem_serpentineLattice`, `BearingLocalization.nearestLatticePoint_spec`,
  `BearingLocalization.exists_mem_serpentineLattice_norm_sub_le`,
  `BearingLocalization.exists_mem_serpentineLattice_observe_closeRange`.

## Formalization Notes

None.
-/

public section

open Set
open scoped ENNReal RealInnerProductSpace

namespace BearingLocalization

/-! ### Private Half-Plane Polyhedron Helpers -/

private noncomputable def dualOfVec (v : EuclideanSpace ℝ (Fin 2)) :
    Module.Dual ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun x := ⟪x, v⟫
  map_add' x y := inner_add_left x y v
  map_smul' r x := by simp [real_inner_smul_left]

@[simp]
private lemma dualOfVec_apply (v x : EuclideanSpace ℝ (Fin 2)) :
    dualOfVec v x = ⟪x, v⟫ := rfl

private lemma polyhedron_inter {ι₁ ι₂ : Type*}
    (f₁ : ι₁ → Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))) (c₁ : ι₁ → ℝ)
    (f₂ : ι₂ → Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))) (c₂ : ι₂ → ℝ) :
    TauCeti.polyhedron f₁ c₁ ∩ TauCeti.polyhedron f₂ c₂ =
      TauCeti.polyhedron (Sum.elim f₁ f₂) (Sum.elim c₁ c₂) := by
  ext x
  simp [TauCeti.mem_polyhedron, Sum.forall]

private noncomputable def wedgeNormalTwo (θ α : ℝ) (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if b then Real.tan α • unitDir θ - unitNormal θ
  else Real.tan α • unitDir θ + unitNormal θ

private noncomputable def wedgeNormalThree (θ α : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => unitDir θ
  | 1 => Real.tan α • unitDir θ - unitNormal θ
  | 2 => Real.tan α • unitDir θ + unitNormal θ

private lemma inner_wedgeSub_le_iff {A P : EuclideanSpace ℝ (Fin 2)} {θ α : ℝ} :
    ⟪A, Real.tan α • unitDir θ - unitNormal θ⟫ ≤ ⟪P, Real.tan α • unitDir θ - unitNormal θ⟫ ↔
      localCoordT A θ P ≤ localCoordS A θ P * Real.tan α := by
  have hexp : ⟪P, Real.tan α • unitDir θ - unitNormal θ⟫ -
      ⟪A, Real.tan α • unitDir θ - unitNormal θ⟫ =
      localCoordS A θ P * Real.tan α - localCoordT A θ P := by
    rw [← inner_sub_left, inner_sub_right, real_inner_smul_right, ← localCoordS_def,
      ← localCoordT_def]
    ring
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma inner_wedgeAdd_le_iff {A P : EuclideanSpace ℝ (Fin 2)} {θ α : ℝ} :
    ⟪A, Real.tan α • unitDir θ + unitNormal θ⟫ ≤ ⟪P, Real.tan α • unitDir θ + unitNormal θ⟫ ↔
      -localCoordT A θ P ≤ localCoordS A θ P * Real.tan α := by
  have hexp : ⟪P, Real.tan α • unitDir θ + unitNormal θ⟫ -
      ⟪A, Real.tan α • unitDir θ + unitNormal θ⟫ =
      localCoordS A θ P * Real.tan α + localCoordT A θ P := by
    rw [← inner_sub_left, inner_add_right, real_inner_smul_right, ← localCoordS_def,
      ← localCoordT_def]
    ring
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma mem_bearingWedge_iff_wedgeNormalTwo {A P : EuclideanSpace ℝ (Fin 2)} {θ α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) :
    P ∈ bearingWedge A θ α ↔
      ∀ b : Bool, ⟪A, wedgeNormalTwo θ α b⟫ ≤ dualOfVec (wedgeNormalTwo θ α b) P := by
  rw [bearingWedge_eq_inter_halfPlanes hα₀ hα₁, mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq,
    Bool.forall_bool]
  simp only [dualOfVec_apply, wedgeNormalTwo, ↓reduceIte, Bool.false_eq_true,
    inner_wedgeSub_le_iff, inner_wedgeAdd_le_iff, and_comm]

private lemma mem_bearingWedge_iff_wedgeNormalThree {A P : EuclideanSpace ℝ (Fin 2)} {θ α : ℝ} :
    P ∈ bearingWedge A θ α ↔
      ∀ k : Fin 3, ⟪A, wedgeNormalThree θ α k⟫ ≤ dualOfVec (wedgeNormalThree θ α k) P := by
  rw [mem_bearingWedge_iff, abs_le']
  have h0 : ⟪A, unitDir θ⟫ ≤ ⟪P, unitDir θ⟫ ↔ 0 ≤ localCoordS A θ P := by
    have hexp : ⟪P, unitDir θ⟫ - ⟪A, unitDir θ⟫ = localCoordS A θ P := by
      rw [← inner_sub_left, localCoordS_def]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  constructor
  · rintro ⟨h0', h1', h2'⟩ k
    fin_cases k
    · exact h0.mpr h0'
    · exact inner_wedgeSub_le_iff.mpr h1'
    · exact inner_wedgeAdd_le_iff.mpr h2'
  · intro hk
    exact ⟨h0.mp (hk 0), inner_wedgeSub_le_iff.mp (hk 1), inner_wedgeAdd_le_iff.mp (hk 2)⟩

/-! ### 1. Retained Bearing-Wedge Intersection $\Omega_n$ -/

/-- Intersection $\Omega_n = \bigcap_{(A_i, \theta_i) \in \mathrm{readings}} W_i$ of planar
bearing wedges over a list of retained normal sensor readings `(A_i, θ_i)` with angular error
bound `α`. -/
noncomputable def wedgeIntersection (α : ℝ)
    (readings : List (EuclideanSpace ℝ (Fin 2) × ℝ)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋂ p ∈ readings, bearingWedge p.1 p.2 α

/-- Unfolding equation for `wedgeIntersection`. -/
theorem wedgeIntersection_def (α : ℝ) (readings : List (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    wedgeIntersection α readings = ⋂ p ∈ readings, bearingWedge p.1 p.2 α := by rfl

/-- Membership characterization for `wedgeIntersection`. -/
@[simp, grind =]
theorem mem_wedgeIntersection_iff {α : ℝ} {readings : List (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {P : EuclideanSpace ℝ (Fin 2)} :
    P ∈ wedgeIntersection α readings ↔ ∀ p ∈ readings, P ∈ bearingWedge p.1 p.2 α := by
  rw [wedgeIntersection_def, mem_iInter₂]

/-- The wedge intersection over an empty list of readings is the whole plane `Set.univ`. -/
theorem wedgeIntersection_nil (α : ℝ) : wedgeIntersection α [] = Set.univ := by
  ext P; simp

/-- Prepending a reading `(A, θ)` intersects `wedgeIntersection` with `bearingWedge A θ α`. -/
theorem wedgeIntersection_cons (α : ℝ) (p : EuclideanSpace ℝ (Fin 2) × ℝ)
    (readings : List (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    wedgeIntersection α (p :: readings) =
      bearingWedge p.1 p.2 α ∩ wedgeIntersection α readings := by
  ext P; simp

/-- Appending two reading lists intersects their respective `wedgeIntersection` sets. -/
theorem wedgeIntersection_append (α : ℝ) (r₁ r₂ : List (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    wedgeIntersection α (r₁ ++ r₂) = wedgeIntersection α r₁ ∩ wedgeIntersection α r₂ := by
  ext P
  simp only [mem_wedgeIntersection_iff, List.mem_append, mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun p hp ↦ h p (.inl hp), fun p hp ↦ h p (.inr hp)⟩,
    fun ⟨h₁, h₂⟩ p hp ↦ hp.elim (h₁ p) (h₂ p)⟩

/-- The bearing-wedge intersection `wedgeIntersection α readings` is closed in `ℝ²`. -/
theorem isClosed_wedgeIntersection (α : ℝ) (readings : List (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    IsClosed (wedgeIntersection α readings) := by
  rw [wedgeIntersection_def]
  exact isClosed_iInter fun (p : EuclideanSpace ℝ (Fin 2) × ℝ) ↦
    isClosed_iInter fun _ ↦ isClosed_bearingWedge p.1 p.2 α

/-- The bearing-wedge intersection `wedgeIntersection α readings` is convex in `ℝ²`. -/
theorem convex_wedgeIntersection (α : ℝ) (readings : List (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    Convex ℝ (wedgeIntersection α readings) := by
  rw [wedgeIntersection_def]
  exact convex_iInter₂ fun (p : EuclideanSpace ℝ (Fin 2) × ℝ) _ ↦
    convex_bearingWedge p.1 p.2 α

private lemma exists_polyhedron_eq_wedgeIntersection_any (α : ℝ)
    (readings : List (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    ∃ (f : Fin readings.length × Fin 3 → Module.Dual ℝ (EuclideanSpace ℝ (Fin 2)))
      (c : Fin readings.length × Fin 3 → ℝ),
      wedgeIntersection α readings = TauCeti.polyhedron f c := by
  refine ⟨fun j ↦ dualOfVec (wedgeNormalThree (readings[j.1]).2 α j.2),
    fun j ↦ ⟪(readings[j.1]).1, wedgeNormalThree (readings[j.1]).2 α j.2⟫, ?_⟩
  ext P
  rw [mem_wedgeIntersection_iff, TauCeti.mem_polyhedron]
  refine ⟨fun h j ↦ (mem_bearingWedge_iff_wedgeNormalThree.mp
      (h readings[j.1] (List.getElem_mem j.1.isLt))) j.2, fun h p hp ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  exact mem_bearingWedge_iff_wedgeNormalThree.mpr fun k ↦ h (⟨i, hi⟩, k)

/-- For `0 < α < π / 2`, the retained bearing-wedge intersection `wedgeIntersection α readings`
equals a half-plane polyhedron `TauCeti.polyhedron f c` indexed by `Fin readings.length × Bool`
(comprising `2 * readings.length` half-planes). -/
theorem exists_polyhedron_eq_wedgeIntersection {α : ℝ}
    (readings : List (EuclideanSpace ℝ (Fin 2) × ℝ)) (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) :
    ∃ (f : Fin readings.length × Bool → Module.Dual ℝ (EuclideanSpace ℝ (Fin 2)))
      (c : Fin readings.length × Bool → ℝ),
      wedgeIntersection α readings = TauCeti.polyhedron f c := by
  refine ⟨fun j ↦ dualOfVec (wedgeNormalTwo (readings[j.1]).2 α j.2),
    fun j ↦ ⟪(readings[j.1]).1, wedgeNormalTwo (readings[j.1]).2 α j.2⟫, ?_⟩
  ext P
  rw [mem_wedgeIntersection_iff, TauCeti.mem_polyhedron]
  refine ⟨fun h j ↦ ((mem_bearingWedge_iff_wedgeNormalTwo hα₀ hα₁).mp
      (h readings[j.1] (List.getElem_mem j.1.isLt))) j.2, fun h p hp ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  exact (mem_bearingWedge_iff_wedgeNormalTwo hα₀ hα₁).mpr fun b ↦ h (⟨i, hi⟩, b)

/-- The bearing-wedge intersection `wedgeIntersection α readings` has only finitely many extreme
points. -/
theorem finite_extremePoints_wedgeIntersection (α : ℝ)
    (readings : List (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    ((wedgeIntersection α readings).extremePoints ℝ).Finite := by
  obtain ⟨f, c, hfc⟩ := exists_polyhedron_eq_wedgeIntersection_any α readings
  exact hfc ▸ finite_extremePoints_polyhedron f c

/-- Every nonempty bounded bearing-wedge intersection `wedgeIntersection α readings` has at least
one extreme vertex. -/
theorem extremePoints_wedgeIntersection_nonempty {α : ℝ}
    {readings : List (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hne : (wedgeIntersection α readings).Nonempty)
    (hbdd : Bornology.IsBounded (wedgeIntersection α readings)) :
    ((wedgeIntersection α readings).extremePoints ℝ).Nonempty := by
  obtain ⟨f, c, hfc⟩ := exists_polyhedron_eq_wedgeIntersection_any α readings
  rw [hfc] at hne hbdd ⊢
  exact extremePoints_polyhedron_nonempty hne hbdd

/-- Every bounded bearing-wedge intersection `wedgeIntersection α readings` equals the convex hull
of its extreme vertices. -/
theorem convexHull_extremePoints_wedgeIntersection {α : ℝ}
    {readings : List (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hbdd : Bornology.IsBounded (wedgeIntersection α readings)) :
    convexHull ℝ ((wedgeIntersection α readings).extremePoints ℝ) =
      wedgeIntersection α readings := by
  obtain ⟨f, c, hfc⟩ := exists_polyhedron_eq_wedgeIntersection_any α readings
  rw [hfc] at hbdd ⊢
  exact convexHull_extremePoints_polyhedron hbdd

/-- Diameter formula for a nonempty bounded bearing-wedge intersection: `Metric.diam` equals the
maximum pairwise Euclidean norm `‖p - q‖` over its finite set of extreme vertices. -/
theorem diam_wedgeIntersection_eq_sup_extremePoints {α : ℝ}
    {readings : List (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hne : (wedgeIntersection α readings).Nonempty)
    (hbdd : Bornology.IsBounded (wedgeIntersection α readings)) :
    Metric.diam (wedgeIntersection α readings) =
      (finite_extremePoints_wedgeIntersection α readings).toFinset.sup'
        ((Set.Finite.toFinset_nonempty _).mpr
          (extremePoints_wedgeIntersection_nonempty hne hbdd))
        fun p ↦ (finite_extremePoints_wedgeIntersection α readings).toFinset.sup'
          ((Set.Finite.toFinset_nonempty _).mpr
            (extremePoints_wedgeIntersection_nonempty hne hbdd))
          fun q ↦ ‖p - q‖ := by
  have hV : (finite_extremePoints_wedgeIntersection α readings).toFinset.Nonempty :=
    (Set.Finite.toFinset_nonempty _).mpr (extremePoints_wedgeIntersection_nonempty hne hbdd)
  have hconv : convexHull ℝ
      ((finite_extremePoints_wedgeIntersection α readings).toFinset :
        Set (EuclideanSpace ℝ (Fin 2))) = wedgeIntersection α readings := by
    rw [Set.Finite.coe_toFinset, convexHull_extremePoints_wedgeIntersection hbdd]
  simpa only [hconv] using diam_convexHull_finset hV

/-- For a bounded bearing-wedge intersection `wedgeIntersection α readings`, its minimum enclosing
radius equals the minimum enclosing radius of its extreme vertices. -/
theorem enclosingRadius_wedgeIntersection_eq_extremePoints {α : ℝ}
    {readings : List (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hbdd : Bornology.IsBounded (wedgeIntersection α readings)) :
    enclosingRadius (wedgeIntersection α readings) =
      enclosingRadius ((wedgeIntersection α readings).extremePoints ℝ) := by
  obtain ⟨f, c, hfc⟩ := exists_polyhedron_eq_wedgeIntersection_any α readings
  rw [hfc] at hbdd ⊢
  exact enclosingRadius_polyhedron_eq_extremePoints hbdd

/-- For a nonempty bounded bearing-wedge intersection `wedgeIntersection α readings`, its minimum
enclosing center equals the minimum enclosing center of its extreme vertices. -/
theorem enclosingCenter_wedgeIntersection_eq_extremePoints {α : ℝ}
    {readings : List (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hne : (wedgeIntersection α readings).Nonempty)
    (hbdd : Bornology.IsBounded (wedgeIntersection α readings)) :
    enclosingCenter (wedgeIntersection α readings) hne hbdd =
      enclosingCenter ((wedgeIntersection α readings).extremePoints ℝ)
        (extremePoints_wedgeIntersection_nonempty hne hbdd)
        (hbdd.subset extremePoints_subset) := by
  have heq := convexHull_extremePoints_wedgeIntersection hbdd
  have hne_ext := extremePoints_wedgeIntersection_nonempty hne hbdd
  have hbdd_ext : Bornology.IsBounded ((wedgeIntersection α readings).extremePoints ℝ) :=
    hbdd.subset extremePoints_subset
  have hne_conv : (convexHull ℝ ((wedgeIntersection α readings).extremePoints ℝ)).Nonempty := by
    rwa [heq]
  have hbdd_conv :
      Bornology.IsBounded (convexHull ℝ ((wedgeIntersection α readings).extremePoints ℝ)) := by
    rwa [heq]
  have hcongr : enclosingCenter (wedgeIntersection α readings) hne hbdd =
      enclosingCenter (convexHull ℝ ((wedgeIntersection α readings).extremePoints ℝ))
        hne_conv hbdd_conv := by
    congr 1; exact heq.symm
  exact hcongr.trans (enclosingCenter_convexHull hne_ext hbdd_ext)

/-! ### 2. Outer-Tangent Disk Polygon and Bounded Planning Polygon $\widehat{\mathcal{F}}_n$ -/

/-- Outer-tangent regular `N`-gon approximation of the closed disk `Metric.closedBall C r`, cut out
by `N` uniformly spaced outward unit normals `unitDir (2 * π * k / N)`. -/
noncomputable def outerDiskPolygon (C : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (N : ℕ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋂ k : Fin N, {P | ⟪P - C, unitDir (2 * Real.pi * (k : ℝ) / (N : ℝ))⟫ ≤ r}

/-- Unfolding equation for `outerDiskPolygon`. -/
theorem outerDiskPolygon_def (C : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (N : ℕ) :
    outerDiskPolygon C r N =
      ⋂ k : Fin N, {P | ⟪P - C, unitDir (2 * Real.pi * (k : ℝ) / (N : ℝ))⟫ ≤ r} := by rfl

/-- Membership characterization for `outerDiskPolygon`. -/
@[simp, grind =]
theorem mem_outerDiskPolygon_iff {C : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {N : ℕ}
    {P : EuclideanSpace ℝ (Fin 2)} :
    P ∈ outerDiskPolygon C r N ↔
      ∀ k : Fin N, ⟪P - C, unitDir (2 * Real.pi * (k : ℝ) / (N : ℝ))⟫ ≤ r := by
  rw [outerDiskPolygon_def, mem_iInter]; rfl

private lemma exists_polyhedron_eq_outerDiskPolygon (C : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (N : ℕ) :
    ∃ (f : Fin N → Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))) (c : Fin N → ℝ),
      outerDiskPolygon C r N = TauCeti.polyhedron f c := by
  refine ⟨fun k ↦ dualOfVec (-unitDir (2 * Real.pi * (k : ℝ) / (N : ℝ))),
    fun k ↦ -r - ⟪C, unitDir (2 * Real.pi * (k : ℝ) / (N : ℝ))⟫, ?_⟩
  ext P
  rw [mem_outerDiskPolygon_iff, TauCeti.mem_polyhedron]
  refine forall_congr' fun k ↦ ?_
  rw [dualOfVec_apply, inner_neg_right]
  have hsub : ⟪P - C, unitDir (2 * Real.pi * (k : ℝ) / (N : ℝ))⟫ =
      ⟪P, unitDir (2 * Real.pi * (k : ℝ) / (N : ℝ))⟫ -
        ⟪C, unitDir (2 * Real.pi * (k : ℝ) / (N : ℝ))⟫ := inner_sub_left P C _
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The outer-tangent disk polygon `outerDiskPolygon C r N` is closed in `ℝ²`. -/
theorem isClosed_outerDiskPolygon (C : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (N : ℕ) :
    IsClosed (outerDiskPolygon C r N) := by
  obtain ⟨f, c, hfc⟩ := exists_polyhedron_eq_outerDiskPolygon C r N
  exact hfc ▸ isClosed_polyhedron_plane f c

/-- The outer-tangent disk polygon `outerDiskPolygon C r N` is convex in `ℝ²`. -/
theorem convex_outerDiskPolygon (C : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (N : ℕ) :
    Convex ℝ (outerDiskPolygon C r N) := by
  obtain ⟨f, c, hfc⟩ := exists_polyhedron_eq_outerDiskPolygon C r N
  exact hfc ▸ TauCeti.convex_polyhedron

/-- Every closed ball `Metric.closedBall C r` is contained in its outer-tangent polygon
`outerDiskPolygon C r N` for every `N : ℕ`. -/
theorem closedBall_subset_outerDiskPolygon (C : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (N : ℕ) :
    Metric.closedBall C r ⊆ outerDiskPolygon C r N := by
  intro P hP
  rw [Metric.mem_closedBall, dist_eq_norm] at hP
  rw [mem_outerDiskPolygon_iff]
  intro k
  calc ⟪P - C, unitDir (2 * Real.pi * (k : ℝ) / (N : ℝ))⟫
      ≤ ‖P - C‖ * ‖unitDir (2 * Real.pi * (k : ℝ) / (N : ℝ))‖ := real_inner_le_norm _ _
    _ = ‖P - C‖ := by rw [norm_unitDir, mul_one]
    _ ≤ r := hP

private lemma axis_bounds_of_mem_outerDiskPolygon {C P : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {N : ℕ} (hN0 : N ≠ 0) (hdvd : 4 ∣ N) (hP : P ∈ outerDiskPolygon C r N) :
    P 0 - C 0 ≤ r ∧ -(P 0 - C 0) ≤ r ∧ P 1 - C 1 ≤ r ∧ -(P 1 - C 1) ≤ r := by
  obtain ⟨m, rfl⟩ := hdvd
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mem_outerDiskPolygon_iff] at hP
  have hk0 := hP ⟨0, by omega⟩
  have hk1 := hP ⟨m, by omega⟩
  have hk2 := hP ⟨2 * m, by omega⟩
  have hk3 := hP ⟨3 * m, by omega⟩
  have hang0 : 2 * Real.pi * ((0 : ℕ) : ℝ) / ((4 * m : ℕ) : ℝ) = 0 := by simp
  have hang1 : 2 * Real.pi * (m : ℝ) / ((4 * m : ℕ) : ℝ) = Real.pi / 2 := by
    push_cast; field_simp [hm_ne]; ring
  have hang2 : 2 * Real.pi * ((2 * m : ℕ) : ℝ) / ((4 * m : ℕ) : ℝ) = Real.pi := by
    push_cast; field_simp [hm_ne]; ring
  have hang3 : 2 * Real.pi * ((3 * m : ℕ) : ℝ) / ((4 * m : ℕ) : ℝ) =
      Real.pi + Real.pi / 2 := by
    push_cast; field_simp [hm_ne]; ring
  simp only [hang0, unitDir_def, Real.cos_zero, Real.sin_zero] at hk0
  simp only [hang1, unitDir_def, Real.cos_pi_div_two, Real.sin_pi_div_two] at hk1
  simp only [hang2, unitDir_def, Real.cos_pi, Real.sin_pi] at hk2
  simp only [hang3, unitDir_def, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    Real.sin_pi, Real.cos_pi, neg_zero] at hk3
  rw [eq_pt2 (P - C), inner_pt2] at hk0 hk1 hk2 hk3
  simp only [PiLp.sub_apply] at hk0 hk1 hk2 hk3
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- When `N ≠ 0`, `4 ∣ N`, and `0 ≤ r`, the outer-tangent polygon `outerDiskPolygon C r N` contains
the four cardinal axis-aligned half-planes and is therefore enclosed by
`Metric.closedBall C (r * √2)`. -/
theorem outerDiskPolygon_subset_closedBall_of_dvd {C : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {N : ℕ}
    (hN0 : N ≠ 0) (hdvd : 4 ∣ N) (hr : 0 ≤ r) :
    outerDiskPolygon C r N ⊆ Metric.closedBall C (r * Real.sqrt 2) := by
  intro P hP
  obtain ⟨hx1, hx2, hy1, hy2⟩ := axis_bounds_of_mem_outerDiskPolygon hN0 hdvd hP
  have hx_sq : (P 0 - C 0) ^ 2 ≤ r ^ 2 := by nlinarith
  have hy_sq : (P 1 - C 1) ^ 2 ≤ r ^ 2 := by nlinarith
  have hnorm_sq : ‖P - C‖ ^ 2 ≤ (r * Real.sqrt 2) ^ 2 := by
    have hpt : ‖P - C‖ ^ 2 = (P 0 - C 0) ^ 2 + (P 1 - C 1) ^ 2 := by
      conv_lhs => rw [eq_pt2 (P - C)]
      simpa using norm_pt2_sq (P 0 - C 0) (P 1 - C 1)
    have hr2 : (r * Real.sqrt 2) ^ 2 = 2 * r ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
    linarith
  have hr_sqrt_nn : 0 ≤ r * Real.sqrt 2 := mul_nonneg hr (Real.sqrt_nonneg 2)
  rw [Metric.mem_closedBall, dist_eq_norm]
  nlinarith [norm_nonneg (P - C)]

/-- Whenever `N ≠ 0` and `4 ∣ N`, `outerDiskPolygon C r N` is metrically bounded for every
`r : ℝ` (being empty when `r < 0` and contained in `Metric.closedBall C (r * √2)` when `0 ≤ r`). -/
theorem isBounded_outerDiskPolygon (C : EuclideanSpace ℝ (Fin 2)) (r : ℝ) {N : ℕ}
    (hN0 : N ≠ 0) (hdvd : 4 ∣ N) :
    Bornology.IsBounded (outerDiskPolygon C r N) := by
  rcases le_or_gt 0 r with hr | hr
  · exact Metric.isBounded_closedBall.subset (outerDiskPolygon_subset_closedBall_of_dvd hN0 hdvd hr)
  · convert Bornology.isBounded_empty
    rw [eq_empty_iff_forall_notMem]
    intro P hP
    obtain ⟨hx1, hx2, -, -⟩ := axis_bounds_of_mem_outerDiskPolygon hN0 hdvd hP
    linarith

private lemma exists_polyhedron_eq_closeRangeHalfPlane (rNear : ℝ)
    (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ α : ℝ) :
    ∃ (f : Unit → Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))) (c : Unit → ℝ),
      {P | rNear * Real.cos α ≤ localCoordS A₁ θ₁ P} = TauCeti.polyhedron f c := by
  refine ⟨fun _ ↦ dualOfVec (unitDir θ₁), fun _ ↦ rNear * Real.cos α + ⟪A₁, unitDir θ₁⟫, ?_⟩
  ext P
  simp only [mem_ofPred_eq, TauCeti.mem_polyhedron, Unique.forall_iff, dualOfVec_apply,
    localCoordS_def, inner_sub_left]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Initial bounded planning polygon $\widehat{\mathcal{F}}_1$ formed by intersecting the first
bearing wedge `bearingWedge A₁ θ₁ α`, $0.25^\circ$-spaced ($N = 1440$) outer-tangent polygons of
the source domain $\mathbb{B}(0, a)$ and first reception disk $\mathbb{B}(A_1, R_{\max})$, and the
relaxed close-range half-plane $s_1(P) \ge r_{\mathrm{near}} \cos \alpha$. -/
noncomputable def initialPlanningPolygon (a rNear : ℝ) (A₁ : EuclideanSpace ℝ (Fin 2))
    (θ₁ α RMax : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  bearingWedge A₁ θ₁ α ∩ outerDiskPolygon 0 a 1440 ∩
    outerDiskPolygon A₁ RMax 1440 ∩ {P | rNear * Real.cos α ≤ localCoordS A₁ θ₁ P}

/-- Unfolding equation for `initialPlanningPolygon`. -/
theorem initialPlanningPolygon_def (a rNear : ℝ) (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ α RMax : ℝ) :
    initialPlanningPolygon a rNear A₁ θ₁ α RMax =
      bearingWedge A₁ θ₁ α ∩ outerDiskPolygon 0 a 1440 ∩
        outerDiskPolygon A₁ RMax 1440 ∩ {P | rNear * Real.cos α ≤ localCoordS A₁ θ₁ P} := by rfl

/-- Membership characterization for `initialPlanningPolygon`. -/
@[simp, grind =]
theorem mem_initialPlanningPolygon_iff {a rNear : ℝ} {A₁ : EuclideanSpace ℝ (Fin 2)}
    {θ₁ α RMax : ℝ} {P : EuclideanSpace ℝ (Fin 2)} :
    P ∈ initialPlanningPolygon a rNear A₁ θ₁ α RMax ↔
      P ∈ bearingWedge A₁ θ₁ α ∧ P ∈ outerDiskPolygon 0 a 1440 ∧
        P ∈ outerDiskPolygon A₁ RMax 1440 ∧ rNear * Real.cos α ≤ localCoordS A₁ θ₁ P := by
  rw [initialPlanningPolygon_def]
  simp only [mem_inter_iff, mem_ofPred_eq, and_assoc]

/-- Clipped planning polygon $\widehat{\mathcal{F}}_n$ obtained by intersecting
`initialPlanningPolygon` with all subsequent normal bearing wedges `extraReadings`. -/
noncomputable def clippedPlanningPolygon (a rNear : ℝ) (A₁ : EuclideanSpace ℝ (Fin 2))
    (θ₁ α RMax : ℝ) (extraReadings : List (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  initialPlanningPolygon a rNear A₁ θ₁ α RMax ∩ wedgeIntersection α extraReadings

/-- Unfolding equation for `clippedPlanningPolygon`. -/
theorem clippedPlanningPolygon_def (a rNear : ℝ) (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ α RMax : ℝ)
    (extraReadings : List (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings =
      initialPlanningPolygon a rNear A₁ θ₁ α RMax ∩ wedgeIntersection α extraReadings := by rfl

/-- Membership characterization for `clippedPlanningPolygon`. -/
@[simp, grind =]
theorem mem_clippedPlanningPolygon_iff {a rNear : ℝ} {A₁ : EuclideanSpace ℝ (Fin 2)}
    {θ₁ α RMax : ℝ} {extraReadings : List (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {P : EuclideanSpace ℝ (Fin 2)} :
    P ∈ clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings ↔
      P ∈ initialPlanningPolygon a rNear A₁ θ₁ α RMax ∧ P ∈ wedgeIntersection α extraReadings := by
  rw [clippedPlanningPolygon_def, mem_inter_iff]

/-- With no additional readings, `clippedPlanningPolygon` equals `initialPlanningPolygon`. -/
theorem clippedPlanningPolygon_nil (a rNear : ℝ) (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ α RMax : ℝ) :
    clippedPlanningPolygon a rNear A₁ θ₁ α RMax [] =
      initialPlanningPolygon a rNear A₁ θ₁ α RMax := by
  rw [clippedPlanningPolygon_def, wedgeIntersection_nil, inter_univ]

/-- Prepending a reading `(A, θ)` clips `clippedPlanningPolygon` by `bearingWedge A θ α`. -/
theorem clippedPlanningPolygon_cons (a rNear : ℝ) (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ α RMax : ℝ)
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) (extraReadings : List (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    clippedPlanningPolygon a rNear A₁ θ₁ α RMax (p :: extraReadings) =
      clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings ∩ bearingWedge p.1 p.2 α := by
  rw [clippedPlanningPolygon_def, clippedPlanningPolygon_def, wedgeIntersection_cons,
    ← inter_assoc, inter_right_comm]

/-- The initial planning polygon `initialPlanningPolygon` is closed in `ℝ²`. -/
theorem isClosed_initialPlanningPolygon (a rNear : ℝ) (A₁ : EuclideanSpace ℝ (Fin 2))
    (θ₁ α RMax : ℝ) :
    IsClosed (initialPlanningPolygon a rNear A₁ θ₁ α RMax) := by
  rw [initialPlanningPolygon_def]
  exact (((isClosed_bearingWedge A₁ θ₁ α).inter (isClosed_outerDiskPolygon 0 a 1440)).inter
    (isClosed_outerDiskPolygon A₁ RMax 1440)).inter
    (isClosed_le continuous_const (continuous_localCoordS A₁ θ₁))

/-- The clipped planning polygon `clippedPlanningPolygon` is closed in `ℝ²`. -/
theorem isClosed_clippedPlanningPolygon (a rNear : ℝ) (A₁ : EuclideanSpace ℝ (Fin 2))
    (θ₁ α RMax : ℝ) (extraReadings : List (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    IsClosed (clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings) := by
  rw [clippedPlanningPolygon_def]
  exact (isClosed_initialPlanningPolygon a rNear A₁ θ₁ α RMax).inter
    (isClosed_wedgeIntersection α extraReadings)

/-- The initial planning polygon `initialPlanningPolygon` is convex in `ℝ²`. -/
theorem convex_initialPlanningPolygon (a rNear : ℝ) (A₁ : EuclideanSpace ℝ (Fin 2))
    (θ₁ α RMax : ℝ) :
    Convex ℝ (initialPlanningPolygon a rNear A₁ θ₁ α RMax) := by
  obtain ⟨f, c, hfc⟩ := exists_polyhedron_eq_closeRangeHalfPlane rNear A₁ θ₁ α
  rw [initialPlanningPolygon_def, hfc]
  exact (((convex_bearingWedge A₁ θ₁ α).inter (convex_outerDiskPolygon 0 a 1440)).inter
    (convex_outerDiskPolygon A₁ RMax 1440)).inter TauCeti.convex_polyhedron

/-- The clipped planning polygon `clippedPlanningPolygon` is convex in `ℝ²`. -/
theorem convex_clippedPlanningPolygon (a rNear : ℝ) (A₁ : EuclideanSpace ℝ (Fin 2))
    (θ₁ α RMax : ℝ) (extraReadings : List (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    Convex ℝ (clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings) := by
  rw [clippedPlanningPolygon_def]
  exact (convex_initialPlanningPolygon a rNear A₁ θ₁ α RMax).inter
    (convex_wedgeIntersection α extraReadings)

/-- The initial planning polygon `initialPlanningPolygon` is metrically bounded for all real
parameters. -/
theorem isBounded_initialPlanningPolygon (a rNear : ℝ) (A₁ : EuclideanSpace ℝ (Fin 2))
    (θ₁ α RMax : ℝ) :
    Bornology.IsBounded (initialPlanningPolygon a rNear A₁ θ₁ α RMax) := by
  refine (isBounded_outerDiskPolygon (N := 1440) 0 a (by norm_num) (by norm_num)).subset ?_
  exact fun _ hP ↦ (mem_initialPlanningPolygon_iff.mp hP).2.1

/-- The clipped planning polygon `clippedPlanningPolygon` is metrically bounded for all real
parameters and reading lists. -/
theorem isBounded_clippedPlanningPolygon (a rNear : ℝ) (A₁ : EuclideanSpace ℝ (Fin 2))
    (θ₁ α RMax : ℝ) (extraReadings : List (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    Bornology.IsBounded (clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings) := by
  rw [clippedPlanningPolygon_def]
  exact (isBounded_initialPlanningPolygon a rNear A₁ θ₁ α RMax).subset inter_subset_left

private lemma exists_polyhedron_eq_clippedPlanningPolygon_any (a rNear : ℝ)
    (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ α RMax : ℝ)
    (extraReadings : List (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    ∃ (f : (((Fin 3 ⊕ Fin 1440) ⊕ Fin 1440) ⊕ Unit) ⊕ (Fin extraReadings.length × Fin 3) →
        Module.Dual ℝ (EuclideanSpace ℝ (Fin 2)))
      (c : (((Fin 3 ⊕ Fin 1440) ⊕ Fin 1440) ⊕ Unit) ⊕ (Fin extraReadings.length × Fin 3) → ℝ),
      clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings = TauCeti.polyhedron f c := by
  have hw1 : ∃ (f : Fin 3 → Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))) (c : Fin 3 → ℝ),
      bearingWedge A₁ θ₁ α = TauCeti.polyhedron f c :=
    ⟨fun k ↦ dualOfVec (wedgeNormalThree θ₁ α k), fun k ↦ ⟪A₁, wedgeNormalThree θ₁ α k⟫,
      Set.ext fun _ ↦ mem_bearingWedge_iff_wedgeNormalThree.trans TauCeti.mem_polyhedron.symm⟩
  obtain ⟨f₁, c₁, hf₁⟩ := hw1
  obtain ⟨f₂, c₂, hf₂⟩ := exists_polyhedron_eq_outerDiskPolygon 0 a 1440
  obtain ⟨f₃, c₃, hf₃⟩ := exists_polyhedron_eq_outerDiskPolygon A₁ RMax 1440
  obtain ⟨f₄, c₄, hf₄⟩ := exists_polyhedron_eq_closeRangeHalfPlane rNear A₁ θ₁ α
  obtain ⟨f₅, c₅, hf₅⟩ := exists_polyhedron_eq_wedgeIntersection_any α extraReadings
  refine ⟨Sum.elim (Sum.elim (Sum.elim (Sum.elim f₁ f₂) f₃) f₄) f₅,
    Sum.elim (Sum.elim (Sum.elim (Sum.elim c₁ c₂) c₃) c₄) c₅, ?_⟩
  rw [clippedPlanningPolygon_def, initialPlanningPolygon_def, hf₁, hf₂, hf₃, hf₄, hf₅,
    polyhedron_inter, polyhedron_inter, polyhedron_inter, polyhedron_inter]

/-- For `0 < α < π / 2`, the clipped planning polygon `clippedPlanningPolygon` equals a finite
half-plane polyhedron `TauCeti.polyhedron f c` over the finite sum index type combining the two
first-wedge half-planes, two $1440$-gons, relaxed close-range half-plane, and
`2 * extraReadings.length` additional wedge half-planes. -/
theorem exists_polyhedron_eq_clippedPlanningPolygon {a rNear : ℝ}
    {A₁ : EuclideanSpace ℝ (Fin 2)} {θ₁ α RMax : ℝ}
    (extraReadings : List (EuclideanSpace ℝ (Fin 2) × ℝ)) (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) :
    ∃ (f : (((Bool ⊕ Fin 1440) ⊕ Fin 1440) ⊕ Unit) ⊕ (Fin extraReadings.length × Bool) →
        Module.Dual ℝ (EuclideanSpace ℝ (Fin 2)))
      (c : (((Bool ⊕ Fin 1440) ⊕ Fin 1440) ⊕ Unit) ⊕ (Fin extraReadings.length × Bool) → ℝ),
      clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings = TauCeti.polyhedron f c := by
  have hw1 : ∃ (f : Bool → Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))) (c : Bool → ℝ),
      bearingWedge A₁ θ₁ α = TauCeti.polyhedron f c :=
    ⟨fun b ↦ dualOfVec (wedgeNormalTwo θ₁ α b), fun b ↦ ⟪A₁, wedgeNormalTwo θ₁ α b⟫,
      Set.ext fun _ ↦
        (mem_bearingWedge_iff_wedgeNormalTwo hα₀ hα₁).trans TauCeti.mem_polyhedron.symm⟩
  obtain ⟨f₁, c₁, hf₁⟩ := hw1
  obtain ⟨f₂, c₂, hf₂⟩ := exists_polyhedron_eq_outerDiskPolygon 0 a 1440
  obtain ⟨f₃, c₃, hf₃⟩ := exists_polyhedron_eq_outerDiskPolygon A₁ RMax 1440
  obtain ⟨f₄, c₄, hf₄⟩ := exists_polyhedron_eq_closeRangeHalfPlane rNear A₁ θ₁ α
  obtain ⟨f₅, c₅, hf₅⟩ := exists_polyhedron_eq_wedgeIntersection extraReadings hα₀ hα₁
  refine ⟨Sum.elim (Sum.elim (Sum.elim (Sum.elim f₁ f₂) f₃) f₄) f₅,
    Sum.elim (Sum.elim (Sum.elim (Sum.elim c₁ c₂) c₃) c₄) c₅, ?_⟩
  rw [clippedPlanningPolygon_def, initialPlanningPolygon_def, hf₁, hf₂, hf₃, hf₄, hf₅,
    polyhedron_inter, polyhedron_inter, polyhedron_inter, polyhedron_inter]

/-- The clipped planning polygon `clippedPlanningPolygon` has finitely many extreme vertices. -/
theorem finite_extremePoints_clippedPlanningPolygon (a rNear : ℝ) (A₁ : EuclideanSpace ℝ (Fin 2))
    (θ₁ α RMax : ℝ) (extraReadings : List (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    ((clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings).extremePoints ℝ).Finite := by
  obtain ⟨f, c, hfc⟩ :=
    exists_polyhedron_eq_clippedPlanningPolygon_any a rNear A₁ θ₁ α RMax extraReadings
  exact hfc ▸ finite_extremePoints_polyhedron f c

/-- The clipped planning polygon `clippedPlanningPolygon` coincides with the convex hull of its
extreme vertices. -/
theorem convexHull_extremePoints_clippedPlanningPolygon (a rNear : ℝ)
    (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ α RMax : ℝ)
    (extraReadings : List (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    convexHull ℝ ((clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings).extremePoints ℝ) =
      clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings :=
  (Metric.isCompact_of_isClosed_isBounded
    (isClosed_clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings)
    (isBounded_clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings)).convexHull_extremePoints
    (convex_clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings)

/-- Every nonempty clipped planning polygon `clippedPlanningPolygon` has at least one extreme
vertex. -/
theorem extremePoints_clippedPlanningPolygon_nonempty {a rNear : ℝ}
    {A₁ : EuclideanSpace ℝ (Fin 2)} {θ₁ α RMax : ℝ}
    {extraReadings : List (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hne : (clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings).Nonempty) :
    ((clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings).extremePoints ℝ).Nonempty := by
  rwa [← convexHull_nonempty_iff (𝕜 := ℝ), convexHull_extremePoints_clippedPlanningPolygon]

/-- For every nonempty `clippedPlanningPolygon`, its minimum enclosing center equals the minimum
enclosing center of its extreme vertices. -/
theorem enclosingCenter_clippedPlanningPolygon_eq_extremePoints {a rNear : ℝ}
    {A₁ : EuclideanSpace ℝ (Fin 2)} {θ₁ α RMax : ℝ}
    {extraReadings : List (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hne : (clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings).Nonempty)
    (hbdd : Bornology.IsBounded
      (clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings)) :
    enclosingCenter (clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings) hne hbdd =
      enclosingCenter
        ((clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings).extremePoints ℝ)
        (extremePoints_clippedPlanningPolygon_nonempty hne)
        (hbdd.subset extremePoints_subset) := by
  have heq := convexHull_extremePoints_clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings
  have hne_ext := extremePoints_clippedPlanningPolygon_nonempty hne
  have hbdd_ext : Bornology.IsBounded
      ((clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings).extremePoints ℝ) :=
    hbdd.subset extremePoints_subset
  have hne_conv : (convexHull ℝ
      ((clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings).extremePoints ℝ)).Nonempty := by
    rwa [heq]
  have hbdd_conv : Bornology.IsBounded (convexHull ℝ
      ((clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings).extremePoints ℝ)) := by
    rwa [heq]
  have hcongr :
      enclosingCenter (clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings) hne hbdd =
        enclosingCenter (convexHull ℝ
          ((clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings).extremePoints ℝ))
          hne_conv hbdd_conv := by
    congr 1; exact heq.symm
  exact hcongr.trans (enclosingCenter_convexHull hne_ext hbdd_ext)

/-- Every source `G` in `sourceDomain a` consistent with a normal first bearing reading at `A₁`
(`G ∈ bearingWedge A₁ θ₁ α` and `0 ≤ rNear < ‖G - A₁‖ ≤ RMax` with `0 < α < π / 2`) belongs to
`initialPlanningPolygon a rNear A₁ θ₁ α RMax`. -/
theorem mem_initialPlanningPolygon_of_source {a rNear : ℝ} {A₁ G : EuclideanSpace ℝ (Fin 2)}
    {θ₁ α RMax : ℝ} (hG_dom : G ∈ sourceDomain a) (hG_wedge : G ∈ bearingWedge A₁ θ₁ α)
    (hr₀ : 0 ≤ rNear) (hr : rNear < ‖G - A₁‖) (hRMax : ‖G - A₁‖ ≤ RMax)
    (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) :
    G ∈ initialPlanningPolygon a rNear A₁ θ₁ α RMax := by
  rw [mem_initialPlanningPolygon_iff]
  refine ⟨hG_wedge, closedBall_subset_outerDiskPolygon 0 a 1440 (sourceDomain_def a ▸ hG_dom),
    closedBall_subset_outerDiskPolygon A₁ RMax 1440 (Metric.mem_closedBall.mpr (by
      rwa [dist_eq_norm])),
    (localCoordS_gt_mul_cos_of_mem_bearingWedge hG_wedge hr₀ hr hα₀ hα₁).le⟩

/-- Clipping `initialPlanningPolygon` by additional normal bearing wedges `extraReadings` preserves
membership of the true source `G` whenever `G` belongs to each added bearing wedge. -/
theorem mem_clippedPlanningPolygon_of_source {a rNear : ℝ} {A₁ G : EuclideanSpace ℝ (Fin 2)}
    {θ₁ α RMax : ℝ} {extraReadings : List (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hG_init : G ∈ initialPlanningPolygon a rNear A₁ θ₁ α RMax)
    (hG_extra : ∀ p ∈ extraReadings, G ∈ bearingWedge p.1 p.2 α) :
    G ∈ clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings :=
  mem_clippedPlanningPolygon_iff.mpr ⟨hG_init, mem_wedgeIntersection_iff.mpr hG_extra⟩

/-- Convex extension of vertex-level disk coverage: if every extreme point of a compact convex
planar set `P` lies within `Metric.closedBall q RMin`, then all of `P` lies within
`Metric.closedBall q RMin`. -/
theorem subset_closedBall_of_extremePoints_subset {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hcomp : IsCompact P) (hconv : Convex ℝ P) {q : EuclideanSpace ℝ (Fin 2)} {RMin : ℝ}
    (hsub : P.extremePoints ℝ ⊆ Metric.closedBall q RMin) :
    P ⊆ Metric.closedBall q RMin := by
  rw [← hcomp.convexHull_extremePoints hconv]
  exact convexHull_min hsub (convex_closedBall q RMin)

/-- Reception guarantee from planning-polygon vertex admissibility: if every extreme vertex of
`clippedPlanningPolygon` lies within `RMin` of candidate `q`, `G` belongs to
`clippedPlanningPolygon`, and `RMin ≤ R`, then `observe rNear R G q ε` returns usable feedback. -/
theorem isUsable_observe_of_extremePoints_le {a rNear RMin R : ℝ}
    {A₁ G q : EuclideanSpace ℝ (Fin 2)} {θ₁ α RMax ε : ℝ}
    {extraReadings : List (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hverts : (clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings).extremePoints ℝ ⊆
      Metric.closedBall q RMin)
    (hG : G ∈ clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings) (hR : RMin ≤ R) :
    (observe rNear R G q ε).isUsable := by
  have hcomp := Metric.isCompact_of_isClosed_isBounded
    (isClosed_clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings)
    (isBounded_clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings)
  have hall := subset_closedBall_of_extremePoints_subset hcomp
    (convex_clippedPlanningPolygon a rNear A₁ θ₁ α RMax extraReadings) hverts hG
  rw [Metric.mem_closedBall, dist_eq_norm] at hall
  exact isUsable_observe_iff.mpr ((hall.trans hR).trans (le_max_right rNear R))

/-! ### 3. Continuation Candidate Generation and Heuristic Score $J(q)$ -/

/-- Six lateral continuation candidates `center ± b • unitNormal θ₁` for `b ∈ {40, 80, 160}`
around the planning-polygon enclosing center `center`. -/
noncomputable def continuationOffsets (center : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ) :
    List (EuclideanSpace ℝ (Fin 2)) :=
  [center + (40 : ℝ) • unitNormal θ₁, center - (40 : ℝ) • unitNormal θ₁,
    center + (80 : ℝ) • unitNormal θ₁, center - (80 : ℝ) • unitNormal θ₁,
    center + (160 : ℝ) • unitNormal θ₁, center - (160 : ℝ) • unitNormal θ₁]

/-- Unfolding equation for `continuationOffsets`. -/
theorem continuationOffsets_def (center : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ) :
    continuationOffsets center θ₁ =
      [center + (40 : ℝ) • unitNormal θ₁, center - (40 : ℝ) • unitNormal θ₁,
        center + (80 : ℝ) • unitNormal θ₁, center - (80 : ℝ) • unitNormal θ₁,
        center + (160 : ℝ) • unitNormal θ₁, center - (160 : ℝ) • unitNormal θ₁] := by rfl

/-- `continuationOffsets` generates exactly `6` candidate points. -/
@[simp, grind =]
theorem length_continuationOffsets (center : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ) :
    (continuationOffsets center θ₁).length = 6 := by rfl

/-- Chosen vertex of a nonempty finite set `V` minimizing the first-bearing longitudinal coordinate
`localCoordS A₁ θ₁`. -/
noncomputable def minLocalCoordSVertex (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ)
    (V : Finset (EuclideanSpace ℝ (Fin 2))) (hV : V.Nonempty) : EuclideanSpace ℝ (Fin 2) :=
  (V.exists_min_image (localCoordS A₁ θ₁) hV).choose

/-- `minLocalCoordSVertex` belongs to `V`. -/
theorem minLocalCoordSVertex_mem (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ)
    {V : Finset (EuclideanSpace ℝ (Fin 2))} (hV : V.Nonempty) :
    minLocalCoordSVertex A₁ θ₁ V hV ∈ V := by
  exact (V.exists_min_image (localCoordS A₁ θ₁) hV).choose_spec.1

/-- `minLocalCoordSVertex` attains the minimum of `localCoordS A₁ θ₁` over `V`. -/
theorem localCoordS_minLocalCoordSVertex_le (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ)
    {V : Finset (EuclideanSpace ℝ (Fin 2))} (hV : V.Nonempty)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ V) :
    localCoordS A₁ θ₁ (minLocalCoordSVertex A₁ θ₁ V hV) ≤ localCoordS A₁ θ₁ v := by
  exact (V.exists_min_image (localCoordS A₁ θ₁) hV).choose_spec.2 v hv

/-- Chosen vertex of a nonempty finite set `V` maximizing the first-bearing longitudinal coordinate
`localCoordS A₁ θ₁`. -/
noncomputable def maxLocalCoordSVertex (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ)
    (V : Finset (EuclideanSpace ℝ (Fin 2))) (hV : V.Nonempty) : EuclideanSpace ℝ (Fin 2) :=
  (V.exists_max_image (localCoordS A₁ θ₁) hV).choose

/-- `maxLocalCoordSVertex` belongs to `V`. -/
theorem maxLocalCoordSVertex_mem (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ)
    {V : Finset (EuclideanSpace ℝ (Fin 2))} (hV : V.Nonempty) :
    maxLocalCoordSVertex A₁ θ₁ V hV ∈ V := by
  exact (V.exists_max_image (localCoordS A₁ θ₁) hV).choose_spec.1

/-- `maxLocalCoordSVertex` attains the maximum of `localCoordS A₁ θ₁` over `V`. -/
theorem le_localCoordS_maxLocalCoordSVertex (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ)
    {V : Finset (EuclideanSpace ℝ (Fin 2))} (hV : V.Nonempty)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ V) :
    localCoordS A₁ θ₁ v ≤ localCoordS A₁ θ₁ (maxLocalCoordSVertex A₁ θ₁ V hV) := by
  exact (V.exists_max_image (localCoordS A₁ θ₁) hV).choose_spec.2 v hv

/-- Three representative sources used to rank continuation candidates: the planning-polygon
enclosing center `center` together with its midpoints with the minimum- and maximum-`localCoordS`
vertices of `V` when `V` is nonempty (and `[center]` when `V = ∅`). -/
noncomputable def representativeSources (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ)
    (center : EuclideanSpace ℝ (Fin 2)) (V : Finset (EuclideanSpace ℝ (Fin 2))) :
    List (EuclideanSpace ℝ (Fin 2)) :=
  @dite (List (EuclideanSpace ℝ (Fin 2))) V.Nonempty (Classical.propDecidable _)
    (fun hV ↦
      [center, midpoint ℝ center (minLocalCoordSVertex A₁ θ₁ V hV),
        midpoint ℝ center (maxLocalCoordSVertex A₁ θ₁ V hV)])
    (fun _ ↦ [center])

/-- Unfolding equation for `representativeSources`. -/
theorem representativeSources_def (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ)
    (center : EuclideanSpace ℝ (Fin 2)) (V : Finset (EuclideanSpace ℝ (Fin 2))) :
    representativeSources A₁ θ₁ center V =
      @dite (List (EuclideanSpace ℝ (Fin 2))) V.Nonempty (Classical.propDecidable _)
        (fun hV ↦
          [center, midpoint ℝ center (minLocalCoordSVertex A₁ θ₁ V hV),
            midpoint ℝ center (maxLocalCoordSVertex A₁ θ₁ V hV)])
        (fun _ ↦ [center]) := by rfl

/-- On an empty vertex set `∅`, `representativeSources` returns `[center]`. -/
@[simp, grind =]
theorem representativeSources_empty (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ)
    (center : EuclideanSpace ℝ (Fin 2)) :
    representativeSources A₁ θ₁ center ∅ = [center] := by
  rw [representativeSources_def, dite_eq_right Finset.not_nonempty_empty]

/-- For a nonempty vertex set `V`, `representativeSources` consists of `center` and its midpoints
with `minLocalCoordSVertex` and `maxLocalCoordSVertex`. -/
theorem representativeSources_of_nonempty (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ)
    (center : EuclideanSpace ℝ (Fin 2)) {V : Finset (EuclideanSpace ℝ (Fin 2))}
    (hV : V.Nonempty) :
    representativeSources A₁ θ₁ center V =
      [center, midpoint ℝ center (minLocalCoordSVertex A₁ θ₁ V hV),
        midpoint ℝ center (maxLocalCoordSVertex A₁ θ₁ V hV)] := by
  rw [representativeSources_def, dite_eq_left hV]

/-- For a nonempty vertex set `V`, `representativeSources` has length `3`. -/
theorem length_representativeSources_of_nonempty (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ)
    (center : EuclideanSpace ℝ (Fin 2)) {V : Finset (EuclideanSpace ℝ (Fin 2))}
    (hV : V.Nonempty) :
    (representativeSources A₁ θ₁ center V).length = 3 := by
  rw [representativeSources_of_nonempty A₁ θ₁ center hV]; rfl

/-- If `center` and every vertex of `V` belong to a convex set `K`, then every representative
source in `representativeSources A₁ θ₁ center V` belongs to `K`. -/
theorem mem_of_mem_representativeSources {A₁ center Grep : EuclideanSpace ℝ (Fin 2)}
    {θ₁ : ℝ} {V : Finset (EuclideanSpace ℝ (Fin 2))} {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex ℝ K) (hc : center ∈ K) (hV_sub : (V : Set (EuclideanSpace ℝ (Fin 2))) ⊆ K)
    (hmem : Grep ∈ representativeSources A₁ θ₁ center V) :
    Grep ∈ K := by
  by_cases hV : V.Nonempty
  · rw [representativeSources_of_nonempty A₁ θ₁ center hV] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact hc
    · exact hK.midpoint_mem hc (hV_sub (minLocalCoordSVertex_mem A₁ θ₁ hV))
    · exact hK.midpoint_mem hc (hV_sub (maxLocalCoordSVertex_mem A₁ θ₁ hV))
  · rw [representativeSources_def, dite_eq_right hV] at hmem
    exact List.mem_singleton.mp hmem ▸ hc

/-- Hypothetical noiseless bearing angle `atan2(Grep_y - q_y, Grep_x - q_x)` from candidate
observation position `q` toward representative source `Grep`. -/
noncomputable def hypotheticalNoiselessBearing (Grep q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  atan2 (Grep 1 - q 1) (Grep 0 - q 0)

/-- Unfolding equation for `hypotheticalNoiselessBearing`. -/
theorem hypotheticalNoiselessBearing_def (Grep q : EuclideanSpace ℝ (Fin 2)) :
    hypotheticalNoiselessBearing Grep q = atan2 (Grep 1 - q 1) (Grep 0 - q 0) := by rfl

/-- For `0 < α < π / 2`, every representative source `Grep` lies inside its own hypothetical
noiseless bearing wedge at `q`. -/
theorem mem_bearingWedge_hypotheticalNoiselessBearing (Grep q : EuclideanSpace ℝ (Fin 2))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) :
    Grep ∈ bearingWedge q (hypotheticalNoiselessBearing Grep q) α := by
  by_cases hGq : Grep = q
  · exact hGq ▸ self_mem_bearingWedge _ _ _
  · rw [mem_bearingWedge_iff_isConsistentBearing hGq hα₀ hα₁, isConsistentBearing_def,
      hypotheticalNoiselessBearing_def]
    exact ⟨0, ⟨by linarith, by linarith⟩, by simp⟩

/-- Worst-case hypothetical extended enclosing radius $\widetilde{r}(q) \in [0, \infty]$ across
representative sources `reps` when appending each hypothetical noiseless bearing at `q` to
`readings`. -/
noncomputable def worstCaseHypRadius (α : ℝ) (readings : List (EuclideanSpace ℝ (Fin 2) × ℝ))
    (reps : List (EuclideanSpace ℝ (Fin 2))) (q : EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  (reps.map fun Grep ↦
    extEnclosingRadius
      (wedgeIntersection α ((q, hypotheticalNoiselessBearing Grep q) :: readings))).foldr max 0

/-- Unfolding equation for `worstCaseHypRadius`. -/
theorem worstCaseHypRadius_def (α : ℝ) (readings : List (EuclideanSpace ℝ (Fin 2) × ℝ))
    (reps : List (EuclideanSpace ℝ (Fin 2))) (q : EuclideanSpace ℝ (Fin 2)) :
    worstCaseHypRadius α readings reps q =
      (reps.map fun Grep ↦
        extEnclosingRadius
          (wedgeIntersection α ((q, hypotheticalNoiselessBearing Grep q) :: readings))).foldr
        max 0 := by rfl

/-- Over an empty representative-source list, `worstCaseHypRadius` is `0`. -/
@[simp, grind =]
theorem worstCaseHypRadius_nil (α : ℝ) (readings : List (EuclideanSpace ℝ (Fin 2) × ℝ))
    (q : EuclideanSpace ℝ (Fin 2)) :
    worstCaseHypRadius α readings [] q = 0 := by rfl

/-- Prepending a representative source `Grep` takes `max` with its hypothetical extended enclosing
radius. -/
@[simp, grind =]
theorem worstCaseHypRadius_cons (α : ℝ) (readings : List (EuclideanSpace ℝ (Fin 2) × ℝ))
    (Grep : EuclideanSpace ℝ (Fin 2)) (reps : List (EuclideanSpace ℝ (Fin 2)))
    (q : EuclideanSpace ℝ (Fin 2)) :
    worstCaseHypRadius α readings (Grep :: reps) q =
      max (extEnclosingRadius
        (wedgeIntersection α ((q, hypotheticalNoiselessBearing Grep q) :: readings)))
        (worstCaseHypRadius α readings reps q) := by rfl

private lemma foldr_max_zero_le_iff {l : List ℝ≥0∞} {B : ℝ≥0∞} :
    l.foldr max 0 ≤ B ↔ ∀ x ∈ l, x ≤ B := by
  induction l with
  | nil => simp
  | cons a as ih => simp [max_le_iff, ih]

/-- `worstCaseHypRadius` is bounded by `B` if and only if every representative source in `reps`
yields hypothetical extended enclosing radius at most `B`. -/
theorem worstCaseHypRadius_le_iff {α : ℝ} {readings : List (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {reps : List (EuclideanSpace ℝ (Fin 2))} {q : EuclideanSpace ℝ (Fin 2)} {B : ℝ≥0∞} :
    worstCaseHypRadius α readings reps q ≤ B ↔
      ∀ Grep ∈ reps,
        extEnclosingRadius
          (wedgeIntersection α ((q, hypotheticalNoiselessBearing Grep q) :: readings)) ≤ B := by
  rw [worstCaseHypRadius_def, foldr_max_zero_le_iff]; simp

/-- Every representative source `Grep ∈ reps` has hypothetical extended enclosing radius bounded
above by `worstCaseHypRadius α readings reps q`. -/
theorem le_worstCaseHypRadius_of_mem {α : ℝ} {readings : List (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {reps : List (EuclideanSpace ℝ (Fin 2))} {Grep q : EuclideanSpace ℝ (Fin 2)}
    (hmem : Grep ∈ reps) :
    extEnclosingRadius
      (wedgeIntersection α ((q, hypotheticalNoiselessBearing Grep q) :: readings)) ≤
      worstCaseHypRadius α readings reps q :=
  worstCaseHypRadius_le_iff.mp le_rfl Grep hmem

/-- Estimated travel time $\ell(q) = (\|A_n - q\| + \|q - \widehat{C}_n\|) / v_{\mathrm{m}}$ from
current sensor position `An` through candidate `q` to planning center `center` at speed `vM`. -/
noncomputable def estTravelTime (vM : ℝ) (An center q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (‖An - q‖ + ‖q - center‖) / vM

/-- Unfolding equation for `estTravelTime`. -/
theorem estTravelTime_def (vM : ℝ) (An center q : EuclideanSpace ℝ (Fin 2)) :
    estTravelTime vM An center q = (‖An - q‖ + ‖q - center‖) / vM := by rfl

/-- For nonnegative motion speed `0 ≤ vM`, `estTravelTime` is nonnegative. -/
theorem estTravelTime_nonneg {vM : ℝ} (hvM : 0 ≤ vM) (An center q : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ estTravelTime vM An center q := by
  rw [estTravelTime_def]
  exact div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hvM

/-- Real-valued continuation heuristic score for finite hypothetical enclosing radius
`rTil = (worstCaseHypRadius α readings reps q).toReal`: equal to `estTravelTime` when
`rTil ≤ ρ - δ`, and `10 ^ 6 + rTil + 10 ^ (-4 : ℤ) * estTravelTime` otherwise. -/
noncomputable def heuristicScoreReal (ρ δ vM α : ℝ)
    (readings : List (EuclideanSpace ℝ (Fin 2) × ℝ)) (reps : List (EuclideanSpace ℝ (Fin 2)))
    (An center q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let rTil := (worstCaseHypRadius α readings reps q).toReal
  let ell := estTravelTime vM An center q
  if rTil ≤ ρ - δ then ell else (10 : ℝ) ^ 6 + rTil + (10 : ℝ) ^ (-4 : ℤ) * ell

/-- Unfolding equation for `heuristicScoreReal`. -/
theorem heuristicScoreReal_def (ρ δ vM α : ℝ) (readings : List (EuclideanSpace ℝ (Fin 2) × ℝ))
    (reps : List (EuclideanSpace ℝ (Fin 2))) (An center q : EuclideanSpace ℝ (Fin 2)) :
    heuristicScoreReal ρ δ vM α readings reps An center q =
      let rTil := (worstCaseHypRadius α readings reps q).toReal
      let ell := estTravelTime vM An center q
      if rTil ≤ ρ - δ then ell else (10 : ℝ) ^ 6 + rTil + (10 : ℝ) ^ (-4 : ℤ) * ell := by rfl

/-- Extended continuation heuristic score $J(q) \in \mathbb{R} \cup \{\top\}$ (`WithTop ℝ`),
assigning `⊤` when `worstCaseHypRadius = ⊤` (an unbounded hypothetical intersection) and embedding
`heuristicScoreReal` when `worstCaseHypRadius < ⊤`, so every candidate with finite hypothetical
radius strictly outranks any unbounded candidate. -/
noncomputable def heuristicScore (ρ δ vM α : ℝ) (readings : List (EuclideanSpace ℝ (Fin 2) × ℝ))
    (reps : List (EuclideanSpace ℝ (Fin 2))) (An center q : EuclideanSpace ℝ (Fin 2)) : WithTop ℝ :=
  if worstCaseHypRadius α readings reps q = ⊤ then ⊤
  else (heuristicScoreReal ρ δ vM α readings reps An center q : WithTop ℝ)

/-- Unfolding equation for `heuristicScore`. -/
theorem heuristicScore_def (ρ δ vM α : ℝ) (readings : List (EuclideanSpace ℝ (Fin 2) × ℝ))
    (reps : List (EuclideanSpace ℝ (Fin 2))) (An center q : EuclideanSpace ℝ (Fin 2)) :
    heuristicScore ρ δ vM α readings reps An center q =
      if worstCaseHypRadius α readings reps q = ⊤ then ⊤
      else (heuristicScoreReal ρ δ vM α readings reps An center q : WithTop ℝ) := by rfl

/-- `heuristicScore` equals `⊤` if and only if `worstCaseHypRadius` is `⊤`. -/
@[simp, grind =]
theorem heuristicScore_eq_top_iff {ρ δ vM α : ℝ} {readings : List (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {reps : List (EuclideanSpace ℝ (Fin 2))} {An center q : EuclideanSpace ℝ (Fin 2)} :
    heuristicScore ρ δ vM α readings reps An center q = ⊤ ↔
      worstCaseHypRadius α readings reps q = ⊤ := by
  rw [heuristicScore_def]
  split_ifs with h <;> simp [h]

/-- Whenever `worstCaseHypRadius α readings reps q < ⊤`, `heuristicScore` reduces to the exact
two-branch real score `if r̃ ≤ ρ - δ then ℓ(q) else 10^6 + r̃ + 10^(-4) * ℓ(q)`. -/
theorem heuristicScore_of_lt_top {ρ δ vM α : ℝ} {readings : List (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {reps : List (EuclideanSpace ℝ (Fin 2))} {An center q : EuclideanSpace ℝ (Fin 2)}
    (hfin : worstCaseHypRadius α readings reps q < ⊤) :
    heuristicScore ρ δ vM α readings reps An center q =
      ((if (worstCaseHypRadius α readings reps q).toReal ≤ ρ - δ then
          estTravelTime vM An center q
        else
          (10 : ℝ) ^ 6 + (worstCaseHypRadius α readings reps q).toReal +
            (10 : ℝ) ^ (-4 : ℤ) * estTravelTime vM An center q : ℝ) : WithTop ℝ) := by
  rw [heuristicScore_def, ite_eq_right hfin.ne, heuristicScoreReal_def]

/-- When `0 ≤ ρ - δ` and `worstCaseHypRadius ≤ ENNReal.ofReal (ρ - δ)`, `heuristicScore` equals
the coerced travel time `estTravelTime vM An center q`. -/
theorem heuristicScore_of_worstCaseHypRadius_le {ρ δ vM α : ℝ}
    {readings : List (EuclideanSpace ℝ (Fin 2) × ℝ)} {reps : List (EuclideanSpace ℝ (Fin 2))}
    {An center q : EuclideanSpace ℝ (Fin 2)} (hmargin : 0 ≤ ρ - δ)
    (hle : worstCaseHypRadius α readings reps q ≤ ENNReal.ofReal (ρ - δ)) :
    heuristicScore ρ δ vM α readings reps An center q =
      (estTravelTime vM An center q : WithTop ℝ) := by
  have hfin : worstCaseHypRadius α readings reps q < ⊤ := hle.trans_lt ENNReal.ofReal_lt_top
  have htoReal : (worstCaseHypRadius α readings reps q).toReal ≤ ρ - δ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hmargin)
  rw [heuristicScore_of_lt_top hfin, ite_eq_left htoReal]

/-- When `worstCaseHypRadius < ⊤` and `ρ - δ < (worstCaseHypRadius α readings reps q).toReal`,
`heuristicScore` evaluates to the penalized continuation score
`10 ^ 6 + r̃ + 10 ^ (-4 : ℤ) * estTravelTime`. -/
theorem heuristicScore_of_gt_of_lt_top {ρ δ vM α : ℝ}
    {readings : List (EuclideanSpace ℝ (Fin 2) × ℝ)} {reps : List (EuclideanSpace ℝ (Fin 2))}
    {An center q : EuclideanSpace ℝ (Fin 2)}
    (hfin : worstCaseHypRadius α readings reps q < ⊤)
    (hgt : ρ - δ < (worstCaseHypRadius α readings reps q).toReal) :
    heuristicScore ρ δ vM α readings reps An center q =
      (((10 : ℝ) ^ 6 + (worstCaseHypRadius α readings reps q).toReal +
        (10 : ℝ) ^ (-4 : ℤ) * estTravelTime vM An center q : ℝ) : WithTop ℝ) := by
  rw [heuristicScore_of_lt_top hfin, ite_eq_right (not_le.mpr hgt)]

/-- Every candidate `q₁` with finite `worstCaseHypRadius` has strictly smaller `heuristicScore`
than any candidate `q₂` with `worstCaseHypRadius = ⊤`. -/
theorem heuristicScore_lt_of_lt_top_of_eq_top {ρ δ vM α : ℝ}
    {readings : List (EuclideanSpace ℝ (Fin 2) × ℝ)} {reps : List (EuclideanSpace ℝ (Fin 2))}
    {An center q₁ q₂ : EuclideanSpace ℝ (Fin 2)}
    (hfin : worstCaseHypRadius α readings reps q₁ < ⊤)
    (htop : worstCaseHypRadius α readings reps q₂ = ⊤) :
    heuristicScore ρ δ vM α readings reps An center q₁ <
      heuristicScore ρ δ vM α readings reps An center q₂ := by
  rw [heuristicScore_def, ite_eq_right hfin.ne, heuristicScore_def, ite_eq_left htop]
  exact WithTop.coe_lt_top _

/-! ### 4. Outward-Rounded Padded Serpentine Square Lattice Fallback -/

/-- Infimum of the first coordinate `p 0` over `p ∈ P`. -/
noncomputable def rectMinX (P : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sInf ((fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) '' P)

/-- Supremum of the first coordinate `p 0` over `p ∈ P`. -/
noncomputable def rectMaxX (P : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sSup ((fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) '' P)

/-- Infimum of the second coordinate `p 1` over `p ∈ P`. -/
noncomputable def rectMinY (P : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sInf ((fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) '' P)

/-- Supremum of the second coordinate `p 1` over `p ∈ P`. -/
noncomputable def rectMaxY (P : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sSup ((fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) '' P)

/-- Unfolding equation for `rectMinX`. -/
theorem rectMinX_def (P : Set (EuclideanSpace ℝ (Fin 2))) :
    rectMinX P = sInf ((fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) '' P) := by rfl

/-- Unfolding equation for `rectMaxX`. -/
theorem rectMaxX_def (P : Set (EuclideanSpace ℝ (Fin 2))) :
    rectMaxX P = sSup ((fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) '' P) := by rfl

/-- Unfolding equation for `rectMinY`. -/
theorem rectMinY_def (P : Set (EuclideanSpace ℝ (Fin 2))) :
    rectMinY P = sInf ((fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) '' P) := by rfl

/-- Unfolding equation for `rectMaxY`. -/
theorem rectMaxY_def (P : Set (EuclideanSpace ℝ (Fin 2))) :
    rectMaxY P = sSup ((fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) '' P) := by rfl

private lemma bddBelow_coord_image {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded P) (idx : Fin 2) :
    BddBelow ((fun p : EuclideanSpace ℝ (Fin 2) ↦ p idx) '' P) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  refine ⟨-R, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have hnorm : ‖p‖ ≤ R := by simpa using Metric.mem_closedBall.mp (hR hp)
  have hcoord : |p idx| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p idx
  linarith [neg_abs_le (p idx)]

private lemma bddAbove_coord_image {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded P) (idx : Fin 2) :
    BddAbove ((fun p : EuclideanSpace ℝ (Fin 2) ↦ p idx) '' P) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  refine ⟨R, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have hnorm : ‖p‖ ≤ R := by simpa using Metric.mem_closedBall.mp (hR hp)
  have hcoord : |p idx| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p idx
  linarith [le_abs_self (p idx)]

/-- For any `G ∈ P` in a bounded planar set `P`, `G 0` lies in `[rectMinX P, rectMaxX P]` and
`G 1` lies in `[rectMinY P, rectMaxY P]`. -/
theorem mem_rectBounds_of_mem {P : Set (EuclideanSpace ℝ (Fin 2))}
    {G : EuclideanSpace ℝ (Fin 2)} (hG : G ∈ P) (hbdd : Bornology.IsBounded P) :
    rectMinX P ≤ G 0 ∧ G 0 ≤ rectMaxX P ∧ rectMinY P ≤ G 1 ∧ G 1 ≤ rectMaxY P :=
  ⟨csInf_le (bddBelow_coord_image hbdd 0) ⟨G, hG, rfl⟩,
    le_csSup (bddAbove_coord_image hbdd 0) ⟨G, hG, rfl⟩,
    csInf_le (bddBelow_coord_image hbdd 1) ⟨G, hG, rfl⟩,
    le_csSup (bddAbove_coord_image hbdd 1) ⟨G, hG, rfl⟩⟩

/-- Outward-rounded, one-spacing-padded lower horizontal lattice index `⌊rectMinX P / h⌋ - 1`. -/
noncomputable def latticeMinI (P : Set (EuclideanSpace ℝ (Fin 2))) (h : ℝ) : ℤ :=
  ⌊rectMinX P / h⌋ - 1

/-- Outward-rounded, one-spacing-padded upper horizontal lattice index `⌈rectMaxX P / h⌉ + 1`. -/
noncomputable def latticeMaxI (P : Set (EuclideanSpace ℝ (Fin 2))) (h : ℝ) : ℤ :=
  ⌈rectMaxX P / h⌉ + 1

/-- Outward-rounded, one-spacing-padded lower vertical lattice index `⌊rectMinY P / h⌋ - 1`. -/
noncomputable def latticeMinJ (P : Set (EuclideanSpace ℝ (Fin 2))) (h : ℝ) : ℤ :=
  ⌊rectMinY P / h⌋ - 1

/-- Outward-rounded, one-spacing-padded upper vertical lattice index `⌈rectMaxY P / h⌉ + 1`. -/
noncomputable def latticeMaxJ (P : Set (EuclideanSpace ℝ (Fin 2))) (h : ℝ) : ℤ :=
  ⌈rectMaxY P / h⌉ + 1

/-- Unfolding equation for `latticeMinI`. -/
theorem latticeMinI_def (P : Set (EuclideanSpace ℝ (Fin 2))) (h : ℝ) :
    latticeMinI P h = ⌊rectMinX P / h⌋ - 1 := by rfl

/-- Unfolding equation for `latticeMaxI`. -/
theorem latticeMaxI_def (P : Set (EuclideanSpace ℝ (Fin 2))) (h : ℝ) :
    latticeMaxI P h = ⌈rectMaxX P / h⌉ + 1 := by rfl

/-- Unfolding equation for `latticeMinJ`. -/
theorem latticeMinJ_def (P : Set (EuclideanSpace ℝ (Fin 2))) (h : ℝ) :
    latticeMinJ P h = ⌊rectMinY P / h⌋ - 1 := by rfl

/-- Unfolding equation for `latticeMaxJ`. -/
theorem latticeMaxJ_def (P : Set (EuclideanSpace ℝ (Fin 2))) (h : ℝ) :
    latticeMaxJ P h = ⌈rectMaxY P / h⌉ + 1 := by rfl

/-- Serpentine square lattice of spacing `h` over the outward-rounded, one-spacing-padded bounding
rectangle of `P`, scanning row `k` (`j = jMin + k`, `0 ≤ k ≤ (jMax - jMin).toNat`) upward from
`iMin` to `iMax` when `k % 2 = 0` and downward from `iMax` to `iMin` when `k % 2 = 1`. -/
noncomputable def serpentineLattice (P : Set (EuclideanSpace ℝ (Fin 2))) (h : ℝ) :
    List (EuclideanSpace ℝ (Fin 2)) :=
  let iMin := latticeMinI P h
  let iMax := latticeMaxI P h
  let jMin := latticeMinJ P h
  let jMax := latticeMaxJ P h
  let iAsc := (List.range ((iMax - iMin).toNat + 1)).map fun m : ℕ ↦ iMin + (m : ℤ)
  (List.range ((jMax - jMin).toNat + 1)).flatMap fun k : ℕ ↦
    let j : ℤ := jMin + (k : ℤ)
    let row := if k % 2 = 0 then iAsc else iAsc.reverse
    row.map fun i : ℤ ↦ pt2 ((i : ℝ) * h) ((j : ℝ) * h)

/-- Unfolding equation for `serpentineLattice`. -/
theorem serpentineLattice_def (P : Set (EuclideanSpace ℝ (Fin 2))) (h : ℝ) :
    serpentineLattice P h =
      let iMin := latticeMinI P h
      let iMax := latticeMaxI P h
      let jMin := latticeMinJ P h
      let jMax := latticeMaxJ P h
      let iAsc := (List.range ((iMax - iMin).toNat + 1)).map fun m : ℕ ↦ iMin + (m : ℤ)
      (List.range ((jMax - jMin).toNat + 1)).flatMap fun k : ℕ ↦
        let j : ℤ := jMin + (k : ℤ)
        let row := if k % 2 = 0 then iAsc else iAsc.reverse
        row.map fun i : ℤ ↦ pt2 ((i : ℝ) * h) ((j : ℝ) * h) := by rfl

/-- The serpentine fallback lattice `serpentineLattice P h` is always nonempty. -/
theorem serpentineLattice_ne_nil (P : Set (EuclideanSpace ℝ (Fin 2))) (h : ℝ) :
    serpentineLattice P h ≠ [] := by
  intro hnil
  have hmem : pt2 ((latticeMinI P h : ℝ) * h) ((latticeMinJ P h : ℝ) * h) ∈
      serpentineLattice P h := by
    rw [serpentineLattice_def, List.mem_flatMap]
    refine ⟨0, List.mem_range.mpr (Nat.succ_pos _), ?_⟩
    simp only [Nat.cast_zero, add_zero, Nat.zero_mod, ↓reduceIte, List.mem_map, List.mem_range]
    exact ⟨(latticeMinI P h : ℤ), ⟨0, Nat.succ_pos _, by simp⟩, rfl⟩
  rw [hnil] at hmem
  exact List.not_mem_nil hmem

/-- Every integer lattice point `pt2 (i * h) (j * h)` within the padded index bounds
`latticeMinI P h ≤ i ≤ latticeMaxI P h` and `latticeMinJ P h ≤ j ≤ latticeMaxJ P h` appears in
`serpentineLattice P h`. -/
theorem pt2_mem_serpentineLattice {P : Set (EuclideanSpace ℝ (Fin 2))} {h : ℝ} {i j : ℤ}
    (hi₁ : latticeMinI P h ≤ i) (hi₂ : i ≤ latticeMaxI P h)
    (hj₁ : latticeMinJ P h ≤ j) (hj₂ : j ≤ latticeMaxJ P h) :
    pt2 ((i : ℝ) * h) ((j : ℝ) * h) ∈ serpentineLattice P h := by
  rw [serpentineLattice_def, List.mem_flatMap]
  let k : ℕ := (j - latticeMinJ P h).toNat
  have hk_lt : k < (latticeMaxJ P h - latticeMinJ P h).toNat + 1 := by omega
  have hj_eq : latticeMinJ P h + (k : ℤ) = j := by omega
  let m : ℕ := (i - latticeMinI P h).toNat
  have hm_lt : m < (latticeMaxI P h - latticeMinI P h).toNat + 1 := by omega
  have hi_eq : latticeMinI P h + (m : ℤ) = i := by omega
  have hi_asc : i ∈ (List.range ((latticeMaxI P h - latticeMinI P h).toNat + 1)).map
      (fun n : ℕ ↦ latticeMinI P h + (n : ℤ)) :=
    List.mem_map.mpr ⟨m, List.mem_range.mpr hm_lt, hi_eq⟩
  refine ⟨k, List.mem_range.mpr hk_lt, ?_⟩
  simp only [hj_eq, List.mem_map]
  refine ⟨i, ?_, rfl⟩
  split_ifs
  · exact hi_asc
  · exact List.mem_reverse.mpr hi_asc

private lemma nearest_index_bounds_and_dist {lo hi coord h : ℝ}
    (hlo : lo ≤ coord) (hhi : coord ≤ hi) (hh : 0 < h) :
    ⌊lo / h⌋ - 1 ≤ ⌊coord / h + 1 / 2⌋ ∧ ⌊coord / h + 1 / 2⌋ ≤ ⌈hi / h⌉ + 1 ∧
      |coord - (⌊coord / h + 1 / 2⌋ : ℝ) * h| ≤ h / 2 := by
  set idx := ⌊coord / h + 1 / 2⌋
  have hdiv_lo : lo / h ≤ coord / h + 1 / 2 :=
    by linarith [div_le_div_of_nonneg_right hlo hh.le]
  have hidx_lo : ⌊lo / h⌋ - 1 ≤ idx := by have := Int.floor_mono hdiv_lo; omega
  have hdiv_hi : coord / h + 1 / 2 ≤ ((⌈hi / h⌉ + 1 : ℤ) : ℝ) := by
    have h1 : coord / h ≤ hi / h := div_le_div_of_nonneg_right hhi hh.le
    have h2 : hi / h ≤ (⌈hi / h⌉ : ℝ) := Int.le_ceil (hi / h)
    push_cast; linarith
  have hidx_hi : idx ≤ ⌈hi / h⌉ + 1 := by
    simpa only [Int.floor_intCast] using Int.floor_mono hdiv_hi
  have hfl_le : (idx : ℝ) ≤ coord / h + 1 / 2 := Int.floor_le (coord / h + 1 / 2)
  have hlt_fl : coord / h + 1 / 2 < (idx : ℝ) + 1 := Int.lt_floor_add_one (coord / h + 1 / 2)
  have habs_div : |coord / h - (idx : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hmul : |coord - (idx : ℝ) * h| = |coord / h - (idx : ℝ)| * h := by
    have hrewrite : coord - (idx : ℝ) * h = (coord / h - (idx : ℝ)) * h := by field_simp [hh.ne']
    rw [hrewrite, abs_mul, abs_of_pos hh]
  refine ⟨hidx_lo, hidx_hi, ?_⟩
  rw [hmul]
  linarith [mul_le_mul_of_nonneg_right habs_div hh.le]

/-- For every point `G ∈ P` of a bounded planar set `P` and every positive spacing `0 < h`, the
rounded integer indices `i* = ⌊G 0 / h + 1 / 2⌋` and `j* = ⌊G 1 / h + 1 / 2⌋` lie within the
padded lattice bounds, belong to `serpentineLattice P h`, and approximate `G` within Euclidean
distance `h * √2 / 2`. -/
theorem nearestLatticePoint_spec {P : Set (EuclideanSpace ℝ (Fin 2))}
    {G : EuclideanSpace ℝ (Fin 2)} {h : ℝ}
    (hG : G ∈ P) (hbdd : Bornology.IsBounded P) (hh : 0 < h) :
    let iStar : ℤ := ⌊G 0 / h + 1 / 2⌋
    let jStar : ℤ := ⌊G 1 / h + 1 / 2⌋
    latticeMinI P h ≤ iStar ∧ iStar ≤ latticeMaxI P h ∧
      latticeMinJ P h ≤ jStar ∧ jStar ≤ latticeMaxJ P h ∧
      pt2 ((iStar : ℝ) * h) ((jStar : ℝ) * h) ∈ serpentineLattice P h ∧
      ‖G - pt2 ((iStar : ℝ) * h) ((jStar : ℝ) * h)‖ ≤ h * Real.sqrt 2 / 2 := by
  intro iStar jStar
  obtain ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩ := mem_rectBounds_of_mem hG hbdd
  obtain ⟨hi₁, hi₂, hdx⟩ := nearest_index_bounds_and_dist hx_lo hx_hi hh
  obtain ⟨hj₁, hj₂, hdy⟩ := nearest_index_bounds_and_dist hy_lo hy_hi hh
  have hmem := pt2_mem_serpentineLattice hi₁ hi₂ hj₁ hj₂
  have hx_sq : (G 0 - (iStar : ℝ) * h) ^ 2 ≤ (h / 2) ^ 2 := by
    have h1 := abs_le.mp hdx; nlinarith
  have hy_sq : (G 1 - (jStar : ℝ) * h) ^ 2 ≤ (h / 2) ^ 2 := by
    have h1 := abs_le.mp hdy; nlinarith
  have hnorm_sq :
      ‖G - pt2 ((iStar : ℝ) * h) ((jStar : ℝ) * h)‖ ^ 2 ≤ (h * Real.sqrt 2 / 2) ^ 2 := by
    have hpt : ‖G - pt2 ((iStar : ℝ) * h) ((jStar : ℝ) * h)‖ ^ 2 =
        (G 0 - (iStar : ℝ) * h) ^ 2 + (G 1 - (jStar : ℝ) * h) ^ 2 := by
      conv_lhs => rw [eq_pt2 G, pt2_sub, norm_pt2_sq]
    have hrhs : (h * Real.sqrt 2 / 2) ^ 2 = (h / 2) ^ 2 + (h / 2) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    linarith
  have hrhs_nn : 0 ≤ h * Real.sqrt 2 / 2 := by positivity
  refine ⟨hi₁, hi₂, hj₁, hj₂, hmem, ?_⟩
  nlinarith [norm_nonneg (G - pt2 ((iStar : ℝ) * h) ((jStar : ℝ) * h))]

/-- Fallback lattice approximation guarantee: for every point `G ∈ P` of a bounded planar set `P`
and every positive spacing `0 < h`, `serpentineLattice P h` is nonempty and contains a lattice
point `p` satisfying `‖G - p‖ ≤ h * √2 / 2`. -/
theorem exists_mem_serpentineLattice_norm_sub_le {P : Set (EuclideanSpace ℝ (Fin 2))}
    {G : EuclideanSpace ℝ (Fin 2)} {h : ℝ}
    (hG : G ∈ P) (hbdd : Bornology.IsBounded P) (hh : 0 < h) :
    serpentineLattice P h ≠ [] ∧
      ∃ p ∈ serpentineLattice P h, ‖G - p‖ ≤ h * Real.sqrt 2 / 2 := by
  obtain ⟨-, -, -, -, hmem, hdist⟩ := nearestLatticePoint_spec hG hbdd hh
  exact ⟨serpentineLattice_ne_nil P h, _, hmem, hdist⟩

/-- Close-range fallback detection guarantee: if `G ∈ P`, `P` is bounded, `0 < h`, and
`h * √2 / 2 ≤ rNear`, then `serpentineLattice P h` contains a lattice point `p` within `rNear` of
`G` at which `observe rNear R G p ε = .closeRange` for every `R` and `ε`. -/
theorem exists_mem_serpentineLattice_observe_closeRange {P : Set (EuclideanSpace ℝ (Fin 2))}
    {G : EuclideanSpace ℝ (Fin 2)} {h rNear : ℝ}
    (hG : G ∈ P) (hbdd : Bornology.IsBounded P) (hh : 0 < h)
    (hstep : h * Real.sqrt 2 / 2 ≤ rNear) :
    ∃ p ∈ serpentineLattice P h,
      ‖G - p‖ ≤ rNear ∧ ∀ R ε : ℝ, observe rNear R G p ε = .closeRange := by
  obtain ⟨-, p, hp_mem, hp_dist⟩ := exists_mem_serpentineLattice_norm_sub_le hG hbdd hh
  have hle : ‖G - p‖ ≤ rNear := hp_dist.trans hstep
  exact ⟨p, hp_mem, hle, fun R ε ↦ observe_eq_closeRange_iff.mpr hle⟩

end BearingLocalization

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Gorski, Xin Liang, Hanqi Guo, Bei
   Wang, "FeatureZ: A General Framework for Feature-Preserving Compression via Pointwise Bounds
   and Star Classification", arXiv:2610.12371 (v1), https://arxiv.org/abs/2610.12371. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.KuhnTriangulation.Grid
public import PaperLib.AlgebraicTopology.SimplicialComplex.KuhnTriangulation.Pseudomanifold
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Connected.PathConnected
public import TauCeti.AlgebraicTopology.SimplicialComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LocallyPathConnected

import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Basic

/-!
# Piecewise-Linear Scalar Fields, Stars, Links, and Sublevel Connectivity

Formalizes piecewise-linear (PL) scalar fields on simplicial complexes, stars, upper/lower links,
sublevel connectivity, 14-neighbor 3D Kuhn tetrahedral mesh link encodings, and column-major
Simulation of Simplicity (SOS) tie-breaking from Sections 2.1, 2.2, and A.2 of Gorski, Liang, Guo,
and Wang (`arXiv:2610.12371v1`).

## Main declarations

- `Papers.arxiv_2610_12371.plExtension`: linear interpolation of vertex scalar values over the
  geometric realization `AbstractSimplicialComplex.Realization K`.
- `Papers.arxiv_2610_12371.plExtension_vertex`,
  `Papers.arxiv_2610_12371.continuous_plExtension`,
  `Papers.arxiv_2610_12371.simplexSegment`,
  `Papers.arxiv_2610_12371.plExtension_simplexSegment`,
  `Papers.arxiv_2610_12371.exists_mem_simplex_plExtension_eq_iff`,
  `Papers.arxiv_2610_12371.abs_plExtension_sub_le_iff`: continuity, affine interpolation on
  simplices, isocontour–simplex intersection characterization, and $L^\infty$ norm equivalence.
- `Papers.arxiv_2610_12371.closedStarVertices`,
  `Papers.arxiv_2610_12371.linkVertices`, `Papers.arxiv_2610_12371.upperLink`,
  `Papers.arxiv_2610_12371.lowerLink`: star vertices, link vertices, and upper/lower link
  simplicial subcomplexes.
- `Papers.arxiv_2610_12371.sublevelSet`, `Papers.arxiv_2610_12371.strictSublevelSet`,
  `Papers.arxiv_2610_12371.EdgePathIn`,
  `Papers.arxiv_2610_12371.connectedComponent_strictSublevel_iff_edgePath`,
  `Papers.arxiv_2610_12371.connectedComponent_sublevel_iff_edgePath`: topological–combinatorial
  equivalence between path/connected components of sublevel sets and simplicial edge paths.
- `Papers.arxiv_2610_12371.GridPoint3D`, `Papers.arxiv_2610_12371.kuhnOffset14`,
  `Papers.arxiv_2610_12371.structuredGrid3D`,
  `Papers.arxiv_2610_12371.kuhnGridEmbed`,
  `Papers.arxiv_2610_12371.dualLinkMasks_determines_links`,
  `Papers.arxiv_2610_12371.singleLinkMask_boundary_collision`,
  `Papers.arxiv_2610_12371.sosLt`: 3D structured Kuhn mesh, embedding of `kuhnComplex 3 N`,
  14-neighbor interior/boundary link bitmask characterization, and column-major SOS order.
-/

@[expose] public section

open AbstractSimplicialComplex Set

namespace Papers.arxiv_2610_12371

section PiecewiseLinearField

variable {V : Type*} (K : AbstractSimplicialComplex V)

/-- Piecewise-linear extension `f : |K| → ℝ` of vertex scalar values `f : V → ℝ` over the
geometric realization of an abstract simplicial complex `K`. -/
noncomputable def plExtension (f : V → ℝ) (x : Realization K) : ℝ :=
  x.1.sum fun v w ↦ w * f v

/-- Definitional equation for `plExtension`. -/
theorem plExtension_def (f : V → ℝ) (x : Realization K) :
    plExtension K f x = x.1.sum fun v w ↦ w * f v :=
  rfl

/-- At every vertex `v`, `plExtension K f` evaluates to `f v`. -/
@[simp]
theorem plExtension_vertex (f : V → ℝ) (v : V) :
    plExtension K f (vertex K v) = f v := by
  simp [plExtension]

/-- Negating vertex values negates the piecewise-linear extension. -/
@[simp]
theorem plExtension_neg (f : V → ℝ) (x : Realization K) :
    plExtension K (fun v ↦ -f v) x = -plExtension K f x := by
  simp [plExtension, Finsupp.sum, Finset.sum_neg_distrib]

/-- Subtracting vertex scalar fields subtracts their piecewise-linear extensions. -/
theorem plExtension_sub (f f' : V → ℝ) (x : Realization K) :
    plExtension K (fun v ↦ f' v - f v) x = plExtension K f' x - plExtension K f x := by
  simp only [plExtension, Finsupp.sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  ring

/-- The piecewise-linear extension `plExtension K f` is continuous on the weak realization
`Realization K`. -/
theorem continuous_plExtension (f : V → ℝ) : Continuous (plExtension K f) := by
  classical
  rw [continuous_iff_faceInclusion]
  intro σ
  have hcoe : Continuous (fun y : StandardSimplex σ.1 ↦ (y.1 : V → ℝ)) :=
    continuous_induced_dom
  have hcont : ∀ s : Finset V,
      Continuous (fun y : StandardSimplex σ.1 ↦ ∑ v ∈ s, (y.1 : V → ℝ) v * f v) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | @insert v s hv ih =>
      have hstep : Continuous (fun y : StandardSimplex σ.1 ↦ (y.1 : V → ℝ) v * f v +
          ∑ w ∈ s, (y.1 : V → ℝ) w * f w) :=
        (((continuous_apply v).comp hcoe).mul continuous_const).add ih
      exact hstep.congr fun y ↦ (Finset.sum_insert (f := fun w ↦ (y.1 : V → ℝ) w * f w) hv).symm
  refine (hcont σ.1).congr fun y ↦ ?_
  simp only [Function.comp_apply, plExtension, faceInclusion_val, Finsupp.sum]
  have hzero : ∀ v ∈ σ.1, v ∉ y.1.support → (y.1 : V → ℝ) v * f v = 0 := fun v _ hv ↦ by
    rw [Finsupp.notMem_support_iff.mp hv, zero_mul]
  exact (Finset.sum_subset (StandardSimplex.support_subset y) hzero).symm

/-- Straight-line segment in `Realization K` joining two points whose barycentric supports lie in
a common simplex `σ ∈ K`. -/
noncomputable def simplexSegment {σ : Finset V} (hσ : σ ∈ K)
    (x y : Realization K) (hx : x.1.support ⊆ σ) (hy : y.1.support ⊆ σ)
    (t : unitInterval) : Realization K := by
  classical
  let τ : Finset (V →₀ ℝ) := σ.image fun v ↦ Finsupp.single v (1 : ℝ)
  have hx' : x.1 ∈ convexHull ℝ (τ : Set (V →₀ ℝ)) := by
    rw [Finset.coe_image]
    exact mem_standardSimplex_iff.mpr ⟨Realization.nonneg K x, Realization.sum_eq_one K x, hx⟩
  have hy' : y.1 ∈ convexHull ℝ (τ : Set (V →₀ ℝ)) := by
    rw [Finset.coe_image]
    exact mem_standardSimplex_iff.mpr ⟨Realization.nonneg K y, Realization.sum_eq_one K y, hy⟩
  have hseg : AffineMap.lineMap x.1 y.1 (t : ℝ) ∈ convexHull ℝ (τ : Set (V →₀ ℝ)) :=
    (convex_convexHull ℝ (τ : Set (V →₀ ℝ))).lineMap_mem hx' hy' t.2
  exact ⟨AffineMap.lineMap x.1 y.1 (t : ℝ), mem_realization_iff.mpr ⟨σ, hσ, hseg⟩⟩

/-- Coordinate formula for `simplexSegment`. -/
@[simp]
theorem simplexSegment_val {σ : Finset V} (hσ : σ ∈ K)
    (x y : Realization K) (hx : x.1.support ⊆ σ) (hy : y.1.support ⊆ σ)
    (t : unitInterval) :
    (simplexSegment K hσ x y hx hy t : V →₀ ℝ) = AffineMap.lineMap x.1 y.1 (t : ℝ) :=
  rfl

/-- At `t = 0`, `simplexSegment` starts at `x`. -/
@[simp]
theorem simplexSegment_zero {σ : Finset V} (hσ : σ ∈ K)
    (x y : Realization K) (hx : x.1.support ⊆ σ) (hy : y.1.support ⊆ σ) :
    simplexSegment K hσ x y hx hy 0 = x :=
  Subtype.ext (by simp)

/-- At `t = 1`, `simplexSegment` ends at `y`. -/
@[simp]
theorem simplexSegment_one {σ : Finset V} (hσ : σ ∈ K)
    (x y : Realization K) (hx : x.1.support ⊆ σ) (hy : y.1.support ⊆ σ) :
    simplexSegment K hσ x y hx hy 1 = y :=
  Subtype.ext (by simp)

/-- Every `simplexSegment` is continuous in `t : unitInterval`. -/
theorem continuous_simplexSegment {σ : Finset V} (hσ : σ ∈ K)
    (x y : Realization K) (hx : x.1.support ⊆ σ) (hy : y.1.support ⊆ σ) :
    Continuous (simplexSegment K hσ x y hx hy) := by
  classical
  let τ : Finset (V →₀ ℝ) := σ.image fun v ↦ Finsupp.single v (1 : ℝ)
  let g : unitInterval → StandardSimplex σ := fun t ↦
    ⟨AffineMap.lineMap x.1 y.1 (t : ℝ),
      (convex_convexHull ℝ (τ : Set (V →₀ ℝ))).lineMap_mem
        (by rw [Finset.coe_image]
            exact mem_standardSimplex_iff.mpr
              ⟨Realization.nonneg K x, Realization.sum_eq_one K x, hx⟩)
        (by rw [Finset.coe_image]
            exact mem_standardSimplex_iff.mpr
              ⟨Realization.nonneg K y, Realization.sum_eq_one K y, hy⟩)
        t.2⟩
  have hg : Continuous g := by
    rw [continuous_induced_rng]
    refine continuous_pi fun v ↦ ?_
    simp only [Function.comp_apply, g, AffineMap.lineMap_apply_module, Finsupp.coe_add,
      Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have heq : simplexSegment K hσ x y hx hy = faceInclusion K ⟨σ, hσ⟩ ∘ g :=
    funext fun t ↦ Subtype.ext (faceInclusion_val K ⟨σ, hσ⟩ (g t)).symm
  rw [heq]
  exact (continuous_faceInclusion K ⟨σ, hσ⟩).comp hg

/-- `plExtension K f` interpolates linearly along any `simplexSegment`. -/
theorem plExtension_simplexSegment (f : V → ℝ) {σ : Finset V} (hσ : σ ∈ K)
    (x y : Realization K) (hx : x.1.support ⊆ σ) (hy : y.1.support ⊆ σ)
    (t : unitInterval) :
    plExtension K f (simplexSegment K hσ x y hx hy t) =
      (1 - (t : ℝ)) * plExtension K f x + (t : ℝ) * plExtension K f y := by
  classical
  have hsupp : (simplexSegment K hσ x y hx hy t).1.support ⊆ σ := by
    intro v hv
    simp only [simplexSegment_val, AffineMap.lineMap_apply_module, Finsupp.mem_support_iff,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ne_eq] at hv
    by_cases hvx : v ∈ x.1.support
    · exact hx hvx
    · by_cases hvy : v ∈ y.1.support
      · exact hy hvy
      · simp [Finsupp.notMem_support_iff.mp hvx, Finsupp.notMem_support_iff.mp hvy] at hv
  have hzero_seg : ∀ v ∈ σ, v ∉ (simplexSegment K hσ x y hx hy t).1.support →
      (simplexSegment K hσ x y hx hy t).1 v * f v = 0 := fun v _ hv ↦ by
    rw [Finsupp.notMem_support_iff.mp hv, zero_mul]
  have hzero_x : ∀ v ∈ σ, v ∉ x.1.support → x.1 v * f v = 0 := fun v _ hv ↦ by
    rw [Finsupp.notMem_support_iff.mp hv, zero_mul]
  have hzero_y : ∀ v ∈ σ, v ∉ y.1.support → y.1 v * f v = 0 := fun v _ hv ↦ by
    rw [Finsupp.notMem_support_iff.mp hv, zero_mul]
  have hsum_seg : plExtension K f (simplexSegment K hσ x y hx hy t) =
      ∑ v ∈ σ, (simplexSegment K hσ x y hx hy t).1 v * f v :=
    Finset.sum_subset hsupp hzero_seg
  have hsum_x : plExtension K f x = ∑ v ∈ σ, x.1 v * f v :=
    Finset.sum_subset hx hzero_x
  have hsum_y : plExtension K f y = ∑ v ∈ σ, y.1 v * f v :=
    Finset.sum_subset hy hzero_y
  rw [hsum_seg, hsum_x, hsum_y, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [simplexSegment_val, AffineMap.lineMap_apply_module, Finsupp.coe_add,
    Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- If all vertices in the carrier of `x` satisfy `f v ≤ c`, then `plExtension K f x ≤ c`. -/
theorem plExtension_le_of_forall_le {f : V → ℝ} {x : Realization K} {c : ℝ}
    (h : ∀ v ∈ x.1.support, f v ≤ c) : plExtension K f x ≤ c := by
  rw [plExtension_def, Finsupp.sum]
  calc
    ∑ v ∈ x.1.support, x.1 v * f v
      ≤ ∑ v ∈ x.1.support, x.1 v * c :=
        Finset.sum_le_sum fun v hv ↦
          mul_le_mul_of_nonneg_left (h v hv) (Realization.nonneg K x v)
    _ = (∑ v ∈ x.1.support, x.1 v) * c := (Finset.sum_mul _ _ _).symm
    _ = c := by
        have hs : ∑ v ∈ x.1.support, x.1 v = 1 := Realization.sum_eq_one K x
        rw [hs, one_mul]

/-- If all vertices in the carrier of `x` satisfy `f v < c`, then `plExtension K f x < c`. -/
theorem plExtension_lt_of_forall_lt {f : V → ℝ} {x : Realization K} {c : ℝ}
    (h : ∀ v ∈ x.1.support, f v < c) : plExtension K f x < c := by
  have hne : x.1.support.Nonempty := (K.isRelLowerSet_faces (support_mem K x)).1
  rw [plExtension_def, Finsupp.sum]
  calc
    ∑ v ∈ x.1.support, x.1 v * f v
      < ∑ v ∈ x.1.support, x.1 v * c :=
        Finset.sum_lt_sum_of_nonempty hne fun v hv ↦
          mul_lt_mul_of_pos_left (h v hv) (Realization.pos_of_mem_support K x hv)
    _ = (∑ v ∈ x.1.support, x.1 v) * c := (Finset.sum_mul _ _ _).symm
    _ = c := by
        have hs : ∑ v ∈ x.1.support, x.1 v = 1 := Realization.sum_eq_one K x
        rw [hs, one_mul]

/-- If all vertices in the carrier of `x` satisfy `c ≤ f v`, then `c ≤ plExtension K f x`. -/
theorem le_plExtension_of_forall_le {f : V → ℝ} {x : Realization K} {c : ℝ}
    (h : ∀ v ∈ x.1.support, c ≤ f v) : c ≤ plExtension K f x := by
  have hneg := plExtension_le_of_forall_le K (f := fun v ↦ -f v) (x := x) (c := -c)
    fun v hv ↦ neg_le_neg (h v hv)
  simp only [plExtension_neg] at hneg
  linarith

/-- If all vertices in the carrier of `x` satisfy `c < f v`, then `c < plExtension K f x`. -/
theorem lt_plExtension_of_forall_lt {f : V → ℝ} {x : Realization K} {c : ℝ}
    (h : ∀ v ∈ x.1.support, c < f v) : c < plExtension K f x := by
  have hneg := plExtension_lt_of_forall_lt K (f := fun v ↦ -f v) (x := x) (c := -c)
    fun v hv ↦ neg_lt_neg (h v hv)
  simp only [plExtension_neg] at hneg
  linarith

/-- Every point with `plExtension K f x ≤ c` has at least one carrier vertex `v` with `f v ≤ c`. -/
theorem exists_vertex_le_of_plExtension_le {f : V → ℝ} {x : Realization K} {c : ℝ}
    (hx : plExtension K f x ≤ c) : ∃ v ∈ x.1.support, f v ≤ c := by
  by_contra hnot
  push Not at hnot
  exact absurd hx (not_le_of_gt (lt_plExtension_of_forall_lt K hnot))

/-- Every point with `plExtension K f x < c` has at least one carrier vertex `v` with `f v < c`. -/
theorem exists_vertex_lt_of_plExtension_lt {f : V → ℝ} {x : Realization K} {c : ℝ}
    (hx : plExtension K f x < c) : ∃ v ∈ x.1.support, f v < c := by
  by_contra hnot
  push Not at hnot
  exact absurd hx (not_lt_of_ge (le_plExtension_of_forall_le K hnot))

/-- Every point with `c ≤ plExtension K f x` has at least one carrier vertex `v` with `c ≤ f v`. -/
theorem exists_vertex_ge_of_le_plExtension {f : V → ℝ} {x : Realization K} {c : ℝ}
    (hx : c ≤ plExtension K f x) : ∃ v ∈ x.1.support, c ≤ f v := by
  by_contra hnot
  push Not at hnot
  exact absurd hx (not_le_of_gt (plExtension_lt_of_forall_lt K hnot))

/-- Every point with `c < plExtension K f x` has at least one carrier vertex `v` with `c < f v`. -/
theorem exists_vertex_gt_of_lt_plExtension {f : V → ℝ} {x : Realization K} {c : ℝ}
    (hx : c < plExtension K f x) : ∃ v ∈ x.1.support, c < f v := by
  by_contra hnot
  push Not at hnot
  exact absurd hx (not_lt_of_ge (plExtension_le_of_forall_le K hnot))

/-- An isocontour at level `c` intersects a simplex `σ ∈ K` if and only if `σ` has a vertex
with `f v ≤ c` and a vertex with `c ≤ f w`. -/
theorem exists_mem_simplex_plExtension_eq_iff (f : V → ℝ) {σ : Finset V} (hσ : σ ∈ K) (c : ℝ) :
    (∃ x : Realization K, x.1.support ⊆ σ ∧ plExtension K f x = c) ↔
      (∃ v ∈ σ, f v ≤ c) ∧ (∃ w ∈ σ, c ≤ f w) := by
  classical
  constructor
  · rintro ⟨x, hxσ, hxc⟩
    obtain ⟨v, hv, hvc⟩ := exists_vertex_le_of_plExtension_le K hxc.le
    obtain ⟨w, hw, hwc⟩ := exists_vertex_ge_of_le_plExtension K hxc.ge
    exact ⟨⟨v, hxσ hv, hvc⟩, ⟨w, hxσ hw, hwc⟩⟩
  · rintro ⟨⟨v, hv, hvc⟩, ⟨w, hw, hwc⟩⟩
    have hvsupp : (vertex K v).1.support ⊆ σ := by simp [hv]
    have hwsupp : (vertex K w).1.support ⊆ σ := by simp [hw]
    let seg := simplexSegment K hσ (vertex K v) (vertex K w) hvsupp hwsupp
    let clamp : ℝ → unitInterval := fun s ↦
      ⟨max 0 (min s 1), ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩⟩
    have hcont : Continuous (fun s : ℝ ↦ plExtension K f (seg (clamp s))) :=
      (continuous_plExtension K f).comp
        ((continuous_simplexSegment K hσ _ _ hvsupp hwsupp).comp
          (Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _))
    have h0 : plExtension K f (seg (clamp 0)) ≤ c := by
      have hclamp0 : clamp 0 = 0 := Subtype.ext (by simp [clamp])
      simpa [seg, hclamp0] using hvc
    have h1 : c ≤ plExtension K f (seg (clamp 1)) := by
      have hclamp1 : clamp 1 = 1 := Subtype.ext (by simp [clamp])
      simpa [seg, hclamp1] using hwc
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc (zero_le_one' ℝ) hcont.continuousOn ⟨h0, h1⟩
    refine ⟨seg (clamp s), ?_, hs⟩
    intro z hz
    simp only [seg, simplexSegment_val, AffineMap.lineMap_apply_module, Finsupp.mem_support_iff,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ne_eq] at hz
    by_cases hzv : z = v
    · exact hzv ▸ hv
    · by_cases hzw : z = w
      · exact hzw ▸ hw
      · simp [Finsupp.single_eq_of_ne hzv, Finsupp.single_eq_of_ne hzw] at hz

/-- The uniform (`L^∞`) distance between two PL scalar fields on `Realization K` equals the
maximum vertexwise error. -/
theorem abs_plExtension_sub_le_iff (f f' : V → ℝ) (ξ : ℝ) :
    (∀ x : Realization K, |plExtension K f' x - plExtension K f x| ≤ ξ) ↔
      (∀ v : V, |f' v - f v| ≤ ξ) := by
  constructor
  · intro h v
    simpa using h (vertex K v)
  · intro h x
    rw [← plExtension_sub, plExtension_def, Finsupp.sum]
    calc
      |∑ v ∈ x.1.support, x.1 v * (f' v - f v)|
        ≤ ∑ v ∈ x.1.support, |x.1 v * (f' v - f v)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ v ∈ x.1.support, x.1 v * |f' v - f v| := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (Realization.nonneg K x v)]
      _ ≤ ∑ v ∈ x.1.support, x.1 v * ξ :=
          Finset.sum_le_sum fun v _ ↦
            mul_le_mul_of_nonneg_left (h v) (Realization.nonneg K x v)
      _ = (∑ v ∈ x.1.support, x.1 v) * ξ := (Finset.sum_mul _ _ _).symm
      _ = ξ := by
          have hs : ∑ v ∈ x.1.support, x.1 v = 1 := Realization.sum_eq_one K x
          rw [hs, one_mul]

end PiecewiseLinearField

section StarsAndLinks

/-- Finite set of vertices belonging to the closed star of `v` in `K`. -/
noncomputable def closedStarVertices {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w ↦ ({v, w} : Finset V) ∈ K

/-- Membership in `closedStarVertices`. -/
@[simp, grind =]
theorem mem_closedStarVertices_iff {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] {v w : V} :
    w ∈ closedStarVertices K v ↔ ({v, w} : Finset V) ∈ K := by
  classical
  simp [closedStarVertices]

/-- Every vertex belongs to its own closed star. -/
theorem self_mem_closedStarVertices {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (v : V) :
    v ∈ closedStarVertices K v := by
  rw [mem_closedStarVertices_iff, Finset.pair_eq_singleton]
  exact K.singleton_mem v

/-- Adjacency in `closedStarVertices` is symmetric. -/
theorem closedStarVertices_symm {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] {v w : V} :
    w ∈ closedStarVertices K v ↔ v ∈ closedStarVertices K w := by
  simp only [mem_closedStarVertices_iff, Finset.pair_comm v w]

/-- Finite set of neighbors of `v` in its link `Lk(v)`. -/
noncomputable def linkVertices {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (v : V) : Finset V :=
  (closedStarVertices K v).erase v

/-- Membership in `linkVertices`. -/
@[simp, grind =]
theorem mem_linkVertices_iff {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] {v w : V} :
    w ∈ linkVertices K v ↔ w ≠ v ∧ ({v, w} : Finset V) ∈ K := by
  simp [linkVertices]

/-- Every link vertex belongs to the closed star. -/
theorem linkVertices_subset_closedStarVertices {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (v : V) :
    linkVertices K v ⊆ closedStarVertices K v :=
  Finset.erase_subset v _

/-- Symmetry of link membership. -/
theorem linkVertices_symm {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] {v w : V} :
    w ∈ linkVertices K v ↔ v ∈ linkVertices K w := by
  simp only [mem_linkVertices_iff, ne_comm, Finset.pair_comm v w]

/-- Upper link `Lk^+(v)` of a vertex `v` under scalar field `f`: faces `σ ∈ Lk(v)` whose
vertices all satisfy `f v < f w`. -/
def upperLink {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] (f : V → ℝ) (v : V) : PreAbstractSimplicialComplex V where
  faces := {σ | σ ∈ PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v} ∧
    ∀ w ∈ σ, f v < f w}
  isRelLowerSet_faces := by
    rintro σ ⟨hσ, hgt⟩
    refine ⟨((PreAbstractSimplicialComplex.link _ _).isRelLowerSet_faces hσ).1,
      fun {τ} hτσ hτne ↦ ⟨?_, fun w hw ↦ hgt w (hτσ hw)⟩⟩
    exact ((PreAbstractSimplicialComplex.link _ _).isRelLowerSet_faces hσ).2 hτσ hτne

/-- Lower link `Lk^-(v)` of a vertex `v` under scalar field `f`: faces `σ ∈ Lk(v)` whose
vertices all satisfy `f w < f v`. -/
def lowerLink {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] (f : V → ℝ) (v : V) : PreAbstractSimplicialComplex V where
  faces := {σ | σ ∈ PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v} ∧
    ∀ w ∈ σ, f w < f v}
  isRelLowerSet_faces := by
    rintro σ ⟨hσ, hlt⟩
    refine ⟨((PreAbstractSimplicialComplex.link _ _).isRelLowerSet_faces hσ).1,
      fun {τ} hτσ hτne ↦ ⟨?_, fun w hw ↦ hlt w (hτσ hw)⟩⟩
    exact ((PreAbstractSimplicialComplex.link _ _).isRelLowerSet_faces hσ).2 hτσ hτne

/-- Membership in `upperLink`. -/
@[simp, grind =]
theorem mem_upperLink_iff {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] {f : V → ℝ} {v : V} {σ : Finset V} :
    σ ∈ upperLink K f v ↔
      σ ∈ PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v} ∧
        ∀ w ∈ σ, f v < f w :=
  Iff.rfl

/-- Membership in `lowerLink`. -/
@[simp, grind =]
theorem mem_lowerLink_iff {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] {f : V → ℝ} {v : V} {σ : Finset V} :
    σ ∈ lowerLink K f v ↔
      σ ∈ PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v} ∧
        ∀ w ∈ σ, f w < f v :=
  Iff.rfl

/-- If `f` and `f'` agree on all strict inequality comparisons between `v` and its link neighbors,
their upper links at `v` coincide identically. -/
theorem upperLink_eq_of_lt_iff {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] {f f' : V → ℝ} {v : V}
    (hlt : ∀ w ∈ linkVertices K v, f v < f w ↔ f' v < f' w) :
    upperLink K f v = upperLink K f' v := by
  refine SetLike.ext fun σ ↦ ?_
  simp only [mem_upperLink_iff, PreAbstractSimplicialComplex.mem_link,
    mem_toPreAbstractSimplicialComplex, Finset.disjoint_singleton_right]
  refine and_congr_right fun ⟨hσK, hvσ, hσvK⟩ ↦ ?_
  refine forall₂_congr fun w hw ↦
    hlt w ((mem_linkVertices_iff K).mpr ⟨fun h ↦ hvσ (h ▸ hw), ?_⟩)
  exact (K.isRelLowerSet_faces hσvK).2
    (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_right σ (Finset.mem_singleton_self v),
       Finset.singleton_subset_iff.mpr (Finset.mem_union_left {v} hw)⟩)
    (Finset.insert_nonempty _ _)

/-- If `f` and `f'` agree on all strict inequality comparisons between `v` and its link neighbors,
and both are injective on `closedStarVertices K v`, their lower links at `v` coincide. -/
theorem lowerLink_eq_of_lt_iff {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] {f f' : V → ℝ} {v : V}
    (hinj : Set.InjOn f (closedStarVertices K v))
    (hinj' : Set.InjOn f' (closedStarVertices K v))
    (hlt : ∀ w ∈ linkVertices K v, f v < f w ↔ f' v < f' w) :
    lowerLink K f v = lowerLink K f' v := by
  refine SetLike.ext fun σ ↦ ?_
  simp only [mem_lowerLink_iff, PreAbstractSimplicialComplex.mem_link,
    mem_toPreAbstractSimplicialComplex, Finset.disjoint_singleton_right]
  refine and_congr_right fun ⟨hσK, hvσ, hσvK⟩ ↦ forall₂_congr fun w hw ↦ ?_
  have hw_ne : w ≠ v := fun h ↦ hvσ (h ▸ hw)
  have hw_face : ({v, w} : Finset V) ∈ K :=
    (K.isRelLowerSet_faces hσvK).2
      (Finset.insert_subset_iff.mpr
        ⟨Finset.mem_union_right σ (Finset.mem_singleton_self v),
         Finset.singleton_subset_iff.mpr (Finset.mem_union_left {v} hw)⟩)
      (Finset.insert_nonempty _ _)
  have hw_link : w ∈ linkVertices K v := (mem_linkVertices_iff K).mpr ⟨hw_ne, hw_face⟩
  have hw_star : w ∈ closedStarVertices K v := linkVertices_subset_closedStarVertices K v hw_link
  have hv_star : v ∈ closedStarVertices K v := self_mem_closedStarVertices K v
  have hne_f : f w ≠ f v := fun h ↦ hw_ne (hinj hw_star hv_star h)
  have hne_f' : f' w ≠ f' v := fun h ↦ hw_ne (hinj' hw_star hv_star h)
  have hiff := hlt w hw_link
  constructor
  · intro hwfv
    exact lt_of_le_of_ne (not_lt.mp (hiff.not.mp (not_lt.mpr hwfv.le))) hne_f'
  · intro hwfv'
    exact lt_of_le_of_ne (not_lt.mp (hiff.not.mpr (not_lt.mpr hwfv'.le))) hne_f

end StarsAndLinks

section SublevelConnectivity

/-- Closed sublevel set `f⁻¹(-∞, t]` in the geometric realization `Realization K`. -/
def sublevelSet {V : Type*} (K : AbstractSimplicialComplex V) (f : V → ℝ) (t : ℝ) :
    Set (Realization K) :=
  {x | plExtension K f x ≤ t}

/-- Open (strict) sublevel set `f⁻¹(-∞, t)` in the geometric realization `Realization K`. -/
def strictSublevelSet {V : Type*} (K : AbstractSimplicialComplex V) (f : V → ℝ) (t : ℝ) :
    Set (Realization K) :=
  {x | plExtension K f x < t}

/-- Membership in `sublevelSet`. -/
@[simp, grind =]
theorem mem_sublevelSet_iff {V : Type*} (K : AbstractSimplicialComplex V)
    {f : V → ℝ} {t : ℝ} {x : Realization K} :
    x ∈ sublevelSet K f t ↔ plExtension K f x ≤ t :=
  Iff.rfl

/-- Membership in `strictSublevelSet`. -/
@[simp, grind =]
theorem mem_strictSublevelSet_iff {V : Type*} (K : AbstractSimplicialComplex V)
    {f : V → ℝ} {t : ℝ} {x : Realization K} :
    x ∈ strictSublevelSet K f t ↔ plExtension K f x < t :=
  Iff.rfl

/-- Every strict sublevel set `strictSublevelSet K f t` is open in `Realization K`. -/
theorem isOpen_strictSublevelSet {V : Type*} (K : AbstractSimplicialComplex V)
    (f : V → ℝ) (t : ℝ) :
    IsOpen (strictSublevelSet K f t) :=
  isOpen_lt (continuous_plExtension K f) continuous_const

/-- Every closed sublevel set `sublevelSet K f t` is closed in `Realization K`. -/
theorem isClosed_sublevelSet {V : Type*} (K : AbstractSimplicialComplex V)
    (f : V → ℝ) (t : ℝ) :
    IsClosed (sublevelSet K f t) :=
  isClosed_le (continuous_plExtension K f) continuous_const

private lemma eq_of_vertex_mem_openStarRealization {V : Type*} (K : AbstractSimplicialComplex V)
    {u v : V} (h : vertex K u ∈ K.openStarRealization v) : u = v := by
  rw [mem_openStarRealization, vertex_val] at h
  by_contra hne
  simp [Finsupp.single_eq_of_ne (Ne.symm hne)] at h

private lemma pair_mem_of_openStarRealization_inter_nonempty {V : Type*}
    (K : AbstractSimplicialComplex V) [DecidableEq V] {u v : V}
    (h : (K.openStarRealization u ∩ K.openStarRealization v).Nonempty) :
    ({u, v} : Finset V) ∈ K := by
  obtain ⟨x, hxu, hxv⟩ := h
  rw [mem_openStarRealization_iff_mem_support] at hxu hxv
  exact (K.isRelLowerSet_faces (support_mem K x)).2
    (Finset.insert_subset_iff.mpr ⟨hxu, Finset.singleton_subset_iff.mpr hxv⟩)
    (Finset.insert_nonempty u {v})

/-- Combinatorial edge-path connectivity in `K` restricted to vertices satisfying predicate `P`. -/
def EdgePathIn {V : Type*} (K : AbstractSimplicialComplex V) [DecidableEq V]
    (P : V → Prop) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b ↦ P a ∧ P b ∧ ({a, b} : Finset V) ∈ K) u v

/-- Reflexivity of `EdgePathIn`. -/
theorem EdgePathIn.refl {V : Type*} (K : AbstractSimplicialComplex V) [DecidableEq V]
    (P : V → Prop) (u : V) : EdgePathIn K P u u :=
  Relation.ReflTransGen.refl

/-- Symmetry of `EdgePathIn`. -/
theorem EdgePathIn.symm {V : Type*} {K : AbstractSimplicialComplex V} [DecidableEq V]
    {P : V → Prop} {u v : V} (h : EdgePathIn K P u v) :
    EdgePathIn K P v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single ⟨hbc.2.1, hbc.1, Finset.pair_comm b c ▸ hbc.2.2⟩) ih

/-- Transitivity of `EdgePathIn`. -/
theorem EdgePathIn.trans {V : Type*} {K : AbstractSimplicialComplex V} [DecidableEq V]
    {P : V → Prop} {u v w : V}
    (h1 : EdgePathIn K P u v) (h2 : EdgePathIn K P v w) : EdgePathIn K P u w :=
  Relation.ReflTransGen.trans h1 h2

/-- Single-edge step in `EdgePathIn`. -/
theorem EdgePathIn.single {V : Type*} (K : AbstractSimplicialComplex V) [DecidableEq V]
    {P : V → Prop} {u v : V}
    (hu : P u) (hv : P v) (huv : ({u, v} : Finset V) ∈ K) : EdgePathIn K P u v :=
  Relation.ReflTransGen.single ⟨hu, hv, huv⟩

/-- An edge path with `f w < t` induces a continuous path in `strictSublevelSet K f t`. -/
theorem joinedIn_strictSublevel_of_edgePath {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] {f : V → ℝ} {t : ℝ} {u v : V}
    (hu : f u < t) (hpath : EdgePathIn K (fun w ↦ f w < t) u v) :
    JoinedIn (strictSublevelSet K f t) (vertex K u) (vertex K v) := by
  induction hpath with
  | refl => exact JoinedIn.refl (by simpa using hu)
  | @tail a b _ hab ih =>
    refine ih.trans ?_
    have habK : ({a, b} : Finset V) ∈ K := hab.2.2
    have ha_supp : (vertex K a).1.support ⊆ ({a, b} : Finset V) := by simp
    have hb_supp : (vertex K b).1.support ⊆ ({a, b} : Finset V) := by simp
    refine ⟨{ toFun := simplexSegment K habK (vertex K a) (vertex K b) ha_supp hb_supp
              continuous_toFun :=
                continuous_simplexSegment K habK (vertex K a) (vertex K b) ha_supp hb_supp
              source' := simplexSegment_zero K habK _ _ ha_supp hb_supp
              target' := simplexSegment_one K habK _ _ ha_supp hb_supp }, fun s ↦ ?_⟩
    dsimp
    rw [mem_strictSublevelSet_iff, plExtension_simplexSegment, plExtension_vertex,
      plExtension_vertex]
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    rcases eq_or_lt_of_le hs0 with hs0_eq | hs0_pos
    · rw [← hs0_eq]
      simpa using hab.1
    · have h1 : (1 - (s : ℝ)) * f a ≤ (1 - (s : ℝ)) * t :=
        mul_le_mul_of_nonneg_left hab.1.le (sub_nonneg.mpr hs1)
      have h2 : (s : ℝ) * f b < (s : ℝ) * t :=
        mul_lt_mul_of_pos_left hab.2.1 hs0_pos
      linarith

/-- An edge path with `f w ≤ t` induces a continuous path in `sublevelSet K f t`. -/
theorem joinedIn_sublevel_of_edgePath {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] {f : V → ℝ} {t : ℝ} {u v : V}
    (hu : f u ≤ t) (hpath : EdgePathIn K (fun w ↦ f w ≤ t) u v) :
    JoinedIn (sublevelSet K f t) (vertex K u) (vertex K v) := by
  induction hpath with
  | refl => exact JoinedIn.refl (by simpa using hu)
  | @tail a b _ hab ih =>
    refine ih.trans ?_
    have habK : ({a, b} : Finset V) ∈ K := hab.2.2
    have ha_supp : (vertex K a).1.support ⊆ ({a, b} : Finset V) := by simp
    have hb_supp : (vertex K b).1.support ⊆ ({a, b} : Finset V) := by simp
    refine ⟨{ toFun := simplexSegment K habK (vertex K a) (vertex K b) ha_supp hb_supp
              continuous_toFun :=
                continuous_simplexSegment K habK (vertex K a) (vertex K b) ha_supp hb_supp
              source' := simplexSegment_zero K habK _ _ ha_supp hb_supp
              target' := simplexSegment_one K habK _ _ ha_supp hb_supp }, fun s ↦ ?_⟩
    dsimp
    rw [mem_sublevelSet_iff, plExtension_simplexSegment, plExtension_vertex, plExtension_vertex]
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    nlinarith [hab.1, hab.2.1]

private lemma exists_edgePath_of_path_cover {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] {P : V → Prop} {u v : V}
    (γ : Path (vertex K u) (vertex K v))
    (hcov : ∀ s : unitInterval, ∃ w : V, P w ∧ γ s ∈ K.openStarRealization w) :
    EdgePathIn K P u v := by
  classical
  let W := {w : V // P w}
  let U : W → Set unitInterval := fun w ↦ γ ⁻¹' K.openStarRealization w.1
  have hopen : ∀ w : W, IsOpen (U w) := fun w ↦
    (isOpen_openStarRealization K w.1).preimage γ.continuous
  have huniv : (Set.univ : Set unitInterval) ⊆ ⋃ w : W, U w := by
    intro s _
    obtain ⟨w, hPw, hsw⟩ := hcov s
    exact Set.mem_iUnion.mpr ⟨⟨w, hPw⟩, hsw⟩
  obtain ⟨t, ht0, hmono, ⟨N, hN⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hopen huniv
  choose w hw using hsub
  have hw_first : (w 0).1 = u := by
    have hmem : t 0 ∈ U (w 0) := hw 0 ⟨le_rfl, hmono (Nat.zero_le 1)⟩
    simp only [U, Set.mem_preimage, ht0, γ.source] at hmem
    exact (eq_of_vertex_mem_openStarRealization K hmem).symm
  have hw_last : (w N).1 = v := by
    have htN1 : t (N + 1) = 1 := hN (N + 1) (Nat.le_succ N)
    have hmem : t (N + 1) ∈ U (w N) := hw N ⟨hmono (Nat.le_succ N), le_rfl⟩
    simp only [U, Set.mem_preimage, htN1, γ.target] at hmem
    exact (eq_of_vertex_mem_openStarRealization K hmem).symm
  have hchain : ∀ k : ℕ, EdgePathIn K P u (w k).1 := by
    intro k
    induction k with
    | zero =>
      rw [hw_first]
      exact EdgePathIn.refl K P u
    | succ k ih =>
      refine ih.trans (EdgePathIn.single K (w k).2 (w (k + 1)).2 ?_)
      exact pair_mem_of_openStarRealization_inter_nonempty K
        ⟨γ (t (k + 1)),
          hw k ⟨hmono (Nat.le_succ k), le_rfl⟩,
          hw (k + 1) ⟨le_rfl, hmono (Nat.le_succ (k + 1))⟩⟩
  rw [← hw_last]
  exact hchain N

/-- Any continuous path in `strictSublevelSet K f t` between two vertices yields a simplicial
edge path staying strictly below `t`. -/
theorem edgePath_of_joinedIn_strictSublevel {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] {f : V → ℝ} {t : ℝ} {u v : V}
    (h : JoinedIn (strictSublevelSet K f t) (vertex K u) (vertex K v)) :
    EdgePathIn K (fun w ↦ f w < t) u v := by
  obtain ⟨γ, hγ⟩ := h
  refine exists_edgePath_of_path_cover K γ fun s ↦ ?_
  obtain ⟨w, hwsupp, hwt⟩ := exists_vertex_lt_of_plExtension_lt K (hγ s)
  exact ⟨w, hwt, (mem_openStarRealization_iff_mem_support K).mpr hwsupp⟩

/-- Any continuous path in `sublevelSet K f t` between two vertices yields a simplicial
edge path staying at or below `t`. -/
theorem edgePath_of_joinedIn_sublevel {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] {f : V → ℝ} {t : ℝ} {u v : V}
    (h : JoinedIn (sublevelSet K f t) (vertex K u) (vertex K v)) :
    EdgePathIn K (fun w ↦ f w ≤ t) u v := by
  obtain ⟨γ, hγ⟩ := h
  refine exists_edgePath_of_path_cover K γ fun s ↦ ?_
  obtain ⟨w, hwsupp, hwt⟩ := exists_vertex_le_of_plExtension_le K (hγ s)
  exact ⟨w, hwt, (mem_openStarRealization_iff_mem_support K).mpr hwsupp⟩

/-- In the open sublevel set `strictSublevelSet K f t`, path connectivity between vertices
coincides with connected-component equality in the subspace topology. -/
theorem connectedComponent_strictSublevel_iff_joinedIn {V : Type*} (K : AbstractSimplicialComplex V)
    {f : V → ℝ} {t : ℝ} {u v : V} (hu : f u < t) (hv : f v < t) :
    connectedComponent (⟨vertex K u, by simpa using hu⟩ : strictSublevelSet K f t) =
      connectedComponent ⟨vertex K v, by simpa using hv⟩ ↔
      JoinedIn (strictSublevelSet K f t) (vertex K u) (vertex K v) := by
  have hopen : IsOpen (strictSublevelSet K f t) := isOpen_strictSublevelSet K f t
  have : LocallyPathConnectedSpace (strictSublevelSet K f t) :=
    hopen.locallyPathConnectedSpace
  rw [connectedComponent_eq_iff_joined, ← joinedIn_iff_joined]

/-- Two vertices below `t` lie in the same connected component of `strictSublevelSet K f t`
if and only if they are connected by a simplicial edge path staying strictly below `t`. -/
theorem connectedComponent_strictSublevel_iff_edgePath {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] {f : V → ℝ} {t : ℝ} {u v : V} (hu : f u < t) (hv : f v < t) :
    connectedComponent (⟨vertex K u, by simpa using hu⟩ : strictSublevelSet K f t) =
      connectedComponent ⟨vertex K v, by simpa using hv⟩ ↔
      EdgePathIn K (fun w ↦ f w < t) u v := by
  rw [connectedComponent_strictSublevel_iff_joinedIn K hu hv]
  exact ⟨edgePath_of_joinedIn_strictSublevel K, joinedIn_strictSublevel_of_edgePath K hu⟩

private lemma isOpen_iff_faceInclusion {ι : Type*} {K : AbstractSimplicialComplex ι}
    {s : Set (Realization K)} :
    IsOpen s ↔ ∀ σ : TauCeti.SetLike.Face K, IsOpen (faceInclusion K σ ⁻¹' s) :=
  ⟨fun hs σ ↦ isClosed_compl_iff.mp ((isClosed_iff_faceInclusion.mp hs.isClosed_compl) σ),
   fun h ↦ isClosed_compl_iff.mp
     ((isClosed_iff_faceInclusion (s := sᶜ)).mpr fun σ ↦ (h σ).isClosed_compl)⟩

/-- Every closed sublevel set `sublevelSet K f t` of a PL field is locally path-connected. -/
instance instLocallyPathConnectedSpaceSublevelSet {V : Type*} (K : AbstractSimplicialComplex V)
    (f : V → ℝ) (t : ℝ) :
    LocallyPathConnectedSpace (sublevelSet K f t) := by
  classical
  refine locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mpr fun x u hu hxu ↦ ?_
  rw [isOpen_induced_iff] at hu
  obtain ⟨V₀, hV₀open, rfl⟩ := hu
  let B : Set (Realization K) :=
    {y | ∃ h : x.1.1.support ⊆ y.1.support,
      ∀ s : unitInterval, simplexSegment K (support_mem K y) x.1 y h Finset.Subset.rfl s ∈ V₀}
  have hxB : x.1 ∈ B := ⟨Finset.Subset.rfl, fun s ↦ by
    have hseg : simplexSegment K (support_mem K x.1) x.1 x.1
        Finset.Subset.rfl Finset.Subset.rfl s = x.1 :=
      Subtype.ext (by simp)
    rw [hseg]
    exact hxu⟩
  have hBopen : IsOpen B := by
    rw [isOpen_iff_faceInclusion]
    intro σ
    rw [isOpen_iff_mem_nhds]
    intro z₀ hz₀
    let z : Realization K := faceInclusion K σ z₀
    obtain ⟨hz_supp, hz_seg⟩ := hz₀
    have hx_supp : x.1.1.support ⊆ σ.1 :=
      hz_supp.trans (by simpa [z] using StandardSimplex.support_subset z₀)
    have hx_mem :
        x.1.1 ∈ convexHull ℝ (σ.1.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (V →₀ ℝ)) := by
      rw [Finset.coe_image]
      exact mem_standardSimplex_iff.mpr
        ⟨Realization.nonneg K x.1, Realization.sum_eq_one K x.1, hx_supp⟩
    let x₀ : StandardSimplex σ.1 := ⟨x.1.1, hx_mem⟩
    let φ : unitInterval × StandardSimplex σ.1 → StandardSimplex σ.1 :=
      fun p ↦ StandardSimplex.lineMap x₀ p.2 p.1
    have hφ_cont : Continuous φ := by
      rw [continuous_induced_rng]
      refine continuous_pi fun v ↦ ?_
      simp only [Function.comp_apply, φ, StandardSimplex.coe_lineMap,
        AffineMap.lineMap_apply_module, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      have hcoe : Continuous (fun y : StandardSimplex σ.1 ↦ (y.1 : V → ℝ)) :=
        continuous_induced_dom
      have hv1 : Continuous (fun p : unitInterval × StandardSimplex σ.1 ↦ (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hv2 : Continuous (fun p : unitInterval × StandardSimplex σ.1 ↦ (p.2.1 : V → ℝ) v) :=
        (continuous_apply v).comp (hcoe.comp continuous_snd)
      exact ((continuous_const.sub hv1).mul continuous_const).add (hv1.mul hv2)
    let pre : Set (unitInterval × StandardSimplex σ.1) := (faceInclusion K σ ∘ φ) ⁻¹' V₀
    have hpre_open : IsOpen pre := hV₀open.preimage ((continuous_faceInclusion K σ).comp hφ_cont)
    have hpre_sub : (Set.univ : Set unitInterval) ×ˢ ({z₀} : Set (StandardSimplex σ.1)) ⊆ pre := by
      rintro ⟨s, y₀⟩ ⟨_, hy₀⟩
      rw [Set.mem_singleton_iff] at hy₀
      rcases hy₀ with rfl
      have hseg_eq : faceInclusion K σ (φ (s, y₀)) =
          simplexSegment K (support_mem K z) x.1 z hz_supp Finset.Subset.rfl s := by
        apply Subtype.ext
        rw [faceInclusion_val]
        simp only [φ, StandardSimplex.coe_lineMap, simplexSegment_val]
        rw [show (z : V →₀ ℝ) = y₀.1 from faceInclusion_val K σ y₀]
      rw [Set.mem_preimage, Function.comp_apply, hseg_eq]
      exact hz_seg s
    obtain ⟨U₁, W₁, _, hW₁open, hU₁univ, hz₀W₁, hUW₁⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hpre_open hpre_sub
    let W₂ : Set (StandardSimplex σ.1) := {y₀ | ∀ v ∈ x.1.1.support, 0 < y₀.1 v}
    have hW₂open : IsOpen W₂ := by
      have hcoe : Continuous (fun y : StandardSimplex σ.1 ↦ (y.1 : V → ℝ)) :=
        continuous_induced_dom
      have hW₂gen : ∀ S : Finset V,
          IsOpen {y₀ : StandardSimplex σ.1 | ∀ v ∈ S, 0 < (y₀.1 : V → ℝ) v} := by
        intro S
        induction S using Finset.induction with
        | empty => simp [isOpen_univ]
        | @insert v S _ ih =>
          have heq : {y₀ : StandardSimplex σ.1 | ∀ w ∈ insert v S, 0 < (y₀.1 : V → ℝ) w} =
              {y₀ : StandardSimplex σ.1 | 0 < (y₀.1 : V → ℝ) v} ∩
                {y₀ : StandardSimplex σ.1 | ∀ w ∈ S, 0 < (y₀.1 : V → ℝ) w} := by
            ext y₀
            simp
          rw [heq]
          have hv_open : IsOpen {y₀ : StandardSimplex σ.1 | 0 < (y₀.1 : V → ℝ) v} :=
            isOpen_lt continuous_const ((continuous_apply v).comp hcoe)
          exact hv_open.inter ih
      exact hW₂gen x.1.1.support
    have hz₀W₂ : z₀ ∈ W₂ := fun v hv ↦ by
      have hvz : v ∈ z.1.support := hz_supp hv
      simpa [z] using Realization.pos_of_mem_support K z hvz
    refine mem_nhds_iff.mpr ⟨W₁ ∩ W₂, fun y₀ ⟨hy₀1, hy₀2⟩ ↦ ?_, hW₁open.inter hW₂open,
      hz₀W₁ rfl, hz₀W₂⟩
    have hy_supp : x.1.1.support ⊆ (faceInclusion K σ y₀).1.support := fun v hv ↦
      Finsupp.mem_support_iff.mpr (by simpa using (hy₀2 v hv).ne')
    refine ⟨hy_supp, fun s ↦ ?_⟩
    have hseg_eq : simplexSegment K (support_mem K (faceInclusion K σ y₀)) x.1
        (faceInclusion K σ y₀) hy_supp Finset.Subset.rfl s = faceInclusion K σ (φ (s, y₀)) := by
      apply Subtype.ext
      have h1 : (simplexSegment K (support_mem K (faceInclusion K σ y₀)) x.1
          (faceInclusion K σ y₀) hy_supp Finset.Subset.rfl s : V →₀ ℝ) =
          AffineMap.lineMap x.1.1 y₀.1 (s : ℝ) := by
        rw [simplexSegment_val, faceInclusion_val]
      have h2 : (faceInclusion K σ (φ (s, y₀)) : V →₀ ℝ) =
          AffineMap.lineMap x.1.1 y₀.1 (s : ℝ) := by
        rw [faceInclusion_val]
        simp [φ, x₀]
      exact h1.trans h2.symm
    rw [hseg_eq]
    exact hUW₁ (Set.mk_mem_prod (hU₁univ (Set.mem_univ s)) hy₀1)
  refine mem_nhds_iff.mpr ⟨Subtype.val ⁻¹' B, fun y hy ↦ ?_,
    hBopen.preimage continuous_subtype_val, hxB⟩
  obtain ⟨hy_supp, hy_seg⟩ := hy
  let hσ := support_mem K y.1
  let seg := simplexSegment K hσ x.1 y.1 hy_supp Finset.Subset.rfl
  have hseg_mem : ∀ s : unitInterval, seg s ∈ sublevelSet K f t := fun s ↦ by
    dsimp [seg]
    rw [mem_sublevelSet_iff, plExtension_simplexSegment]
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have hxle : plExtension K f x.1 ≤ t := x.2
    have hyle : plExtension K f y.1 ≤ t := y.2
    nlinarith
  exact ⟨{ toFun := fun s ↦ ⟨seg s, hseg_mem s⟩
           continuous_toFun := Continuous.subtype_mk
             (continuous_simplexSegment K hσ _ _ hy_supp Finset.Subset.rfl) _
           source' := Subtype.ext (simplexSegment_zero K hσ _ _ hy_supp Finset.Subset.rfl)
           target' := Subtype.ext (simplexSegment_one K hσ _ _ hy_supp Finset.Subset.rfl) },
         fun s ↦ hy_seg s⟩

/-- Two vertices at or below `t` lie in the same connected component of `sublevelSet K f t`
if and only if they are connected by a simplicial edge path staying at or below `t`. -/
theorem connectedComponent_sublevel_iff_edgePath {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] {f : V → ℝ} {t : ℝ} {u v : V} (hu : f u ≤ t) (hv : f v ≤ t) :
    connectedComponent (⟨vertex K u, by simpa using hu⟩ : sublevelSet K f t) =
      connectedComponent ⟨vertex K v, by simpa using hv⟩ ↔
      EdgePathIn K (fun w ↦ f w ≤ t) u v := by
  rw [connectedComponent_eq_iff_joined, ← joinedIn_iff_joined]
  exact ⟨edgePath_of_joinedIn_sublevel K, joinedIn_sublevel_of_edgePath K hu⟩

/-- Every point `x ∈ strictSublevelSet K f t` is joined in `strictSublevelSet K f t` by a
straight simplex segment to a carrier vertex `v` with `f v < t`. -/
theorem exists_vertex_joinedIn_strictSublevel {V : Type*} (K : AbstractSimplicialComplex V)
    {f : V → ℝ} {t : ℝ} {x : Realization K}
    (hx : x ∈ strictSublevelSet K f t) :
    ∃ v ∈ x.1.support, f v < t ∧
      JoinedIn (strictSublevelSet K f t) x (vertex K v) := by
  classical
  obtain ⟨v, hv, hvt⟩ := exists_vertex_lt_of_plExtension_lt K hx
  have hσ : x.1.support ∈ K := support_mem K x
  have hvsupp : (vertex K v).1.support ⊆ x.1.support := by simp [hv]
  refine ⟨v, hv, hvt, ⟨{
    toFun := simplexSegment K hσ x (vertex K v) Finset.Subset.rfl hvsupp
    continuous_toFun :=
      continuous_simplexSegment K hσ x (vertex K v) Finset.Subset.rfl hvsupp
    source' := simplexSegment_zero K hσ _ _ Finset.Subset.rfl hvsupp
    target' := simplexSegment_one K hσ _ _ Finset.Subset.rfl hvsupp
  }, fun s ↦ ?_⟩⟩
  dsimp
  rw [mem_strictSublevelSet_iff, plExtension_simplexSegment, plExtension_vertex]
  have hs0 : 0 ≤ (s : ℝ) := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  have hxlt : plExtension K f x < t := hx
  rcases eq_or_lt_of_le hs0 with hs0_eq | hs0_pos
  · rw [← hs0_eq]
    simpa using hxlt
  · have h1 : (1 - (s : ℝ)) * plExtension K f x ≤ (1 - (s : ℝ)) * t :=
      mul_le_mul_of_nonneg_left hxlt.le (sub_nonneg.mpr hs1)
    have h2 : (s : ℝ) * f v < (s : ℝ) * t := mul_lt_mul_of_pos_left hvt hs0_pos
    linarith

/-- Every point `x ∈ sublevelSet K f t` is joined in `sublevelSet K f t` by a straight simplex
segment to a carrier vertex `v` with `f v ≤ t`. -/
theorem exists_vertex_joinedIn_sublevel {V : Type*} (K : AbstractSimplicialComplex V)
    {f : V → ℝ} {t : ℝ} {x : Realization K}
    (hx : x ∈ sublevelSet K f t) :
    ∃ v ∈ x.1.support, f v ≤ t ∧
      JoinedIn (sublevelSet K f t) x (vertex K v) := by
  classical
  obtain ⟨v, hv, hvt⟩ := exists_vertex_le_of_plExtension_le K hx
  have hσ : x.1.support ∈ K := support_mem K x
  have hvsupp : (vertex K v).1.support ⊆ x.1.support := by simp [hv]
  refine ⟨v, hv, hvt, ⟨{
    toFun := simplexSegment K hσ x (vertex K v) Finset.Subset.rfl hvsupp
    continuous_toFun :=
      continuous_simplexSegment K hσ x (vertex K v) Finset.Subset.rfl hvsupp
    source' := simplexSegment_zero K hσ _ _ Finset.Subset.rfl hvsupp
    target' := simplexSegment_one K hσ _ _ Finset.Subset.rfl hvsupp
  }, fun s ↦ ?_⟩⟩
  dsimp
  rw [mem_sublevelSet_iff, plExtension_simplexSegment, plExtension_vertex]
  have hs0 : 0 ≤ (s : ℝ) := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  have hxle : plExtension K f x ≤ t := hx
  nlinarith

end SublevelConnectivity

section Kuhn3DAndSOS

/-- Vertices of a structured 3D grid of dimensions `(nx + 1) × (ny + 1) × (nz + 1)`. -/
abbrev GridPoint3D (nx ny nz : ℕ) : Type :=
  Fin (nx + 1) × Fin (ny + 1) × Fin (nz + 1)

/-- The 14 nonzero Kuhn link offsets in `({0, 1}³ \ {0}) ∪ ({0, -1}³ \ {0})` for 3D structured
tetrahedral meshes (6 axial, 6 face-diagonal, and 2 body-diagonal neighbors). -/
def kuhnOffset14 : Fin 14 → ℤ × ℤ × ℤ
  | ⟨0, _⟩ => (1, 0, 0)
  | ⟨1, _⟩ => (0, 1, 0)
  | ⟨2, _⟩ => (0, 0, 1)
  | ⟨3, _⟩ => (1, 1, 0)
  | ⟨4, _⟩ => (1, 0, 1)
  | ⟨5, _⟩ => (0, 1, 1)
  | ⟨6, _⟩ => (1, 1, 1)
  | ⟨7, _⟩ => (-1, 0, 0)
  | ⟨8, _⟩ => (0, -1, 0)
  | ⟨9, _⟩ => (0, 0, -1)
  | ⟨10, _⟩ => (-1, -1, 0)
  | ⟨11, _⟩ => (-1, 0, -1)
  | ⟨12, _⟩ => (0, -1, -1)
  | ⟨13, _⟩ => (-1, -1, -1)

/-- The 14 Kuhn link offsets are pairwise distinct. -/
theorem kuhnOffset14_injective : Function.Injective kuhnOffset14 := by
  decide

/-- Equivalence between `kuhnOffset14` and the 14 nonzero same-sign unit offsets in `ℤ³`. -/
theorem mem_range_kuhnOffset14_iff (δ : ℤ × ℤ × ℤ) :
    δ ∈ Set.range kuhnOffset14 ↔
      δ ≠ (0, 0, 0) ∧
        ((δ.1 ∈ ({0, 1} : Set ℤ) ∧ δ.2.1 ∈ ({0, 1} : Set ℤ) ∧ δ.2.2 ∈ ({0, 1} : Set ℤ)) ∨
         (δ.1 ∈ ({0, -1} : Set ℤ) ∧ δ.2.1 ∈ ({0, -1} : Set ℤ) ∧ δ.2.2 ∈ ({0, -1} : Set ℤ))) := by
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> decide
  · rintro ⟨hne, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
    · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
      all_goals
        rcases δ with ⟨a, b, c⟩
        simp only at h1 h2 h3 hne
        subst h1 h2 h3
        first
        | exact absurd rfl hne
        | exact ⟨⟨0, by omega⟩, rfl⟩
        | exact ⟨⟨1, by omega⟩, rfl⟩
        | exact ⟨⟨2, by omega⟩, rfl⟩
        | exact ⟨⟨3, by omega⟩, rfl⟩
        | exact ⟨⟨4, by omega⟩, rfl⟩
        | exact ⟨⟨5, by omega⟩, rfl⟩
        | exact ⟨⟨6, by omega⟩, rfl⟩
    · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
      all_goals
        rcases δ with ⟨a, b, c⟩
        simp only at h1 h2 h3 hne
        subst h1 h2 h3
        first
        | exact absurd rfl hne
        | exact ⟨⟨7, by omega⟩, rfl⟩
        | exact ⟨⟨8, by omega⟩, rfl⟩
        | exact ⟨⟨9, by omega⟩, rfl⟩
        | exact ⟨⟨10, by omega⟩, rfl⟩
        | exact ⟨⟨11, by omega⟩, rfl⟩
        | exact ⟨⟨12, by omega⟩, rfl⟩
        | exact ⟨⟨13, by omega⟩, rfl⟩

/-- Integer coordinate triple of a `GridPoint3D`. -/
def gridPoint3DCoords {nx ny nz : ℕ} (p : GridPoint3D nx ny nz) : ℤ × ℤ × ℤ :=
  ((p.1 : ℤ), (p.2.1 : ℤ), (p.2.2 : ℤ))

/-- `gridPoint3DCoords` is injective. -/
theorem gridPoint3DCoords_injective (nx ny nz : ℕ) :
    Function.Injective (gridPoint3DCoords (nx := nx) (ny := ny) (nz := nz)) := by
  rintro ⟨x1, y1, z1⟩ ⟨x2, y2, z2⟩ h
  simp only [gridPoint3DCoords, Prod.mk.injEq, Nat.cast_inj, Fin.val_inj] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

/-- Difference vector `q - p` in `ℤ³` between two 3D grid vertices. -/
def gridPoint3DDiff {nx ny nz : ℕ} (p q : GridPoint3D nx ny nz) : ℤ × ℤ × ℤ :=
  ((q.1 : ℤ) - p.1, (q.2.1 : ℤ) - p.2.1, (q.2.2 : ℤ) - p.2.2)

/-- Structured 3D Freudenthal–Kuhn tetrahedral simplicial complex on `GridPoint3D nx ny nz`:
a nonempty finset `σ` is a face iff all vertices in `σ` lie within one unit voxel and are
componentwise comparable (`gridPoint3DDiff p q` has coordinates in `{0, 1}` or in `{0, -1}`). -/
def structuredGrid3D (nx ny nz : ℕ) : AbstractSimplicialComplex (GridPoint3D nx ny nz) where
  faces := {σ | σ.Nonempty ∧ ∀ p ∈ σ, ∀ q ∈ σ,
    ((q.1 : ℤ) - p.1 ∈ ({0, 1} : Set ℤ) ∧
     (q.2.1 : ℤ) - p.2.1 ∈ ({0, 1} : Set ℤ) ∧
     (q.2.2 : ℤ) - p.2.2 ∈ ({0, 1} : Set ℤ)) ∨
    ((q.1 : ℤ) - p.1 ∈ ({0, -1} : Set ℤ) ∧
     (q.2.1 : ℤ) - p.2.1 ∈ ({0, -1} : Set ℤ) ∧
     (q.2.2 : ℤ) - p.2.2 ∈ ({0, -1} : Set ℤ))}
  isRelLowerSet_faces := by
    rintro σ ⟨hne, hcmp⟩
    refine ⟨hne, fun {τ} hτσ hτne ↦ ⟨hτne, fun p hp q hq ↦ hcmp p (hτσ hp) q (hτσ hq)⟩⟩
  singleton_mem v := ⟨⟨v, Finset.mem_singleton_self v⟩, fun p hp q hq ↦ by
    rw [Finset.mem_singleton] at hp hq
    subst hp hq
    exact Or.inl ⟨by simp, by simp, by simp⟩⟩

/-- In the 3D structured Freudenthal–Kuhn mesh, every neighbor `q ∈ linkVertices` has difference
`gridPoint3DDiff p q` in `Set.range kuhnOffset14`. -/
theorem gridPoint3DDiff_mem_range_kuhnOffset14 {nx ny nz : ℕ} {p q : GridPoint3D nx ny nz}
    (hq : q ∈ linkVertices (structuredGrid3D nx ny nz) p) :
    gridPoint3DDiff p q ∈ Set.range kuhnOffset14 := by
  rw [mem_linkVertices_iff] at hq
  rcases hq with ⟨hqp, hpqK⟩
  have hdiff_ne : gridPoint3DDiff p q ≠ (0, 0, 0) := by
    intro heq
    apply hqp
    apply gridPoint3DCoords_injective
    simp only [gridPoint3DDiff, Prod.mk.injEq] at heq
    simp only [gridPoint3DCoords, Prod.mk.injEq]
    omega
  exact (mem_range_kuhnOffset14_iff _).mpr ⟨hdiff_ne, hpqK.2 p (by simp) q (by simp)⟩

/-- Every vertex in `structuredGrid3D nx ny nz` has at most 14 distinct neighbors in its link. -/
theorem card_linkVertices_structuredGrid3D_le (nx ny nz : ℕ) (p : GridPoint3D nx ny nz) :
    (linkVertices (structuredGrid3D nx ny nz) p).card ≤ 14 := by
  classical
  have hinj : Set.InjOn (gridPoint3DDiff p) (linkVertices (structuredGrid3D nx ny nz) p) := by
    intro q₁ _ q₂ _ heq
    apply gridPoint3DCoords_injective
    simp only [gridPoint3DDiff, Prod.mk.injEq] at heq
    simp only [gridPoint3DCoords, Prod.mk.injEq]
    omega
  have himg : (linkVertices (structuredGrid3D nx ny nz) p).image (gridPoint3DDiff p) ⊆
      Finset.univ.image kuhnOffset14 := by
    intro δ hδ
    rw [Finset.mem_image] at hδ ⊢
    obtain ⟨q, hq, rfl⟩ := hδ
    obtain ⟨i, hi⟩ := gridPoint3DDiff_mem_range_kuhnOffset14 hq
    exact ⟨i, Finset.mem_univ i, hi⟩
  calc
    (linkVertices (structuredGrid3D nx ny nz) p).card
      = ((linkVertices (structuredGrid3D nx ny nz) p).image (gridPoint3DDiff p)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ.image kuhnOffset14).card := Finset.card_le_card himg
    _ ≤ (Finset.univ : Finset (Fin 14)).card := Finset.card_image_le
    _ = 14 := Finset.card_fin 14

/-- Single 14-bit neighbor predicate at `p`: true at slot `i : Fin 14` iff the neighbor at
`p + kuhnOffset14 i` exists in the grid and lies in `Lk^+(p)`. -/
noncomputable def singleLinkMask {nx ny nz : ℕ} (f : GridPoint3D nx ny nz → ℝ)
    (p : GridPoint3D nx ny nz) (i : Fin 14) : Bool :=
  let δ := kuhnOffset14 i
  decide (∃ q : GridPoint3D nx ny nz, gridPoint3DDiff p q = δ ∧ f p < f q)

/-- Dual 14-bit upper/lower link neighbor predicates `(m_+, m_-)` from Appendix B: `m_+ i` is true
iff the neighbor at `p + kuhnOffset14 i` exists and lies in `Lk^+(p)`, and `m_- i` is true iff it
exists and lies in `Lk^-(p)`. -/
noncomputable def dualLinkMasks {nx ny nz : ℕ} (f : GridPoint3D nx ny nz → ℝ)
    (p : GridPoint3D nx ny nz) : (Fin 14 → Bool) × (Fin 14 → Bool) :=
  (fun i ↦ decide (∃ q : GridPoint3D nx ny nz, gridPoint3DDiff p q = kuhnOffset14 i ∧ f p < f q),
   fun i ↦ decide (∃ q : GridPoint3D nx ny nz, gridPoint3DDiff p q = kuhnOffset14 i ∧ f q < f p))

/-- Dual 14-bit link masks `(m_+, m_-)` uniquely determine both `upperLink` and `lowerLink` at
every vertex `p` (both interior and boundary) of `structuredGrid3D nx ny nz`. -/
theorem dualLinkMasks_determines_links {nx ny nz : ℕ}
    (f f' : GridPoint3D nx ny nz → ℝ) (p : GridPoint3D nx ny nz)
    (hmask : dualLinkMasks f p = dualLinkMasks f' p) :
    upperLink (structuredGrid3D nx ny nz) f p = upperLink (structuredGrid3D nx ny nz) f' p ∧
      lowerLink (structuredGrid3D nx ny nz) f p = lowerLink (structuredGrid3D nx ny nz) f' p := by
  have hpos : ∀ q ∈ linkVertices (structuredGrid3D nx ny nz) p, f p < f q ↔ f' p < f' q := by
    intro q hq
    obtain ⟨i, hi⟩ := gridPoint3DDiff_mem_range_kuhnOffset14 hq
    have hi' : gridPoint3DDiff p q = kuhnOffset14 i := hi.symm
    have h1 := congrFun (congrArg Prod.fst hmask) i
    simp only [dualLinkMasks, decide_eq_decide] at h1
    constructor
    · intro hfpq
      obtain ⟨q', hq'diff, hfq'⟩ := h1.mp ⟨q, hi', hfpq⟩
      have hqq' : q' = q := gridPoint3DCoords_injective _ _ _ (by
        have := hq'diff.trans hi'.symm
        simp only [gridPoint3DDiff, Prod.mk.injEq] at this
        simp only [gridPoint3DCoords, Prod.mk.injEq]
        omega)
      exact hqq' ▸ hfq'
    · intro hfpq'
      obtain ⟨q', hq'diff, hfq'⟩ := h1.mpr ⟨q, hi', hfpq'⟩
      have hqq' : q' = q := gridPoint3DCoords_injective _ _ _ (by
        have := hq'diff.trans hi'.symm
        simp only [gridPoint3DDiff, Prod.mk.injEq] at this
        simp only [gridPoint3DCoords, Prod.mk.injEq]
        omega)
      exact hqq' ▸ hfq'
  have hneg : ∀ q ∈ linkVertices (structuredGrid3D nx ny nz) p, f q < f p ↔ f' q < f' p := by
    intro q hq
    obtain ⟨i, hi⟩ := gridPoint3DDiff_mem_range_kuhnOffset14 hq
    have hi' : gridPoint3DDiff p q = kuhnOffset14 i := hi.symm
    have h2 := congrFun (congrArg Prod.snd hmask) i
    simp only [dualLinkMasks, decide_eq_decide] at h2
    constructor
    · intro hqfp
      obtain ⟨q', hq'diff, hfq'⟩ := h2.mp ⟨q, hi', hqfp⟩
      have hqq' : q' = q := gridPoint3DCoords_injective _ _ _ (by
        have := hq'diff.trans hi'.symm
        simp only [gridPoint3DDiff, Prod.mk.injEq] at this
        simp only [gridPoint3DCoords, Prod.mk.injEq]
        omega)
      exact hqq' ▸ hfq'
    · intro hqfp'
      obtain ⟨q', hq'diff, hfq'⟩ := h2.mpr ⟨q, hi', hqfp'⟩
      have hqq' : q' = q := gridPoint3DCoords_injective _ _ _ (by
        have := hq'diff.trans hi'.symm
        simp only [gridPoint3DDiff, Prod.mk.injEq] at this
        simp only [gridPoint3DCoords, Prod.mk.injEq]
        omega)
      exact hqq' ▸ hfq'
  refine ⟨upperLink_eq_of_lt_iff (structuredGrid3D nx ny nz) hpos, ?_⟩
  refine SetLike.ext fun σ ↦ ?_
  simp only [mem_lowerLink_iff, PreAbstractSimplicialComplex.mem_link,
    mem_toPreAbstractSimplicialComplex, Finset.disjoint_singleton_right]
  refine and_congr_right fun ⟨hσK, hpσ, hσpK⟩ ↦ forall₂_congr fun q hq ↦ hneg q ?_
  refine (mem_linkVertices_iff (structuredGrid3D nx ny nz)).mpr ⟨fun h ↦ hpσ (h ▸ hq), ?_⟩
  exact ((structuredGrid3D nx ny nz).isRelLowerSet_faces hσpK).2
    (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_right σ (Finset.mem_singleton_self p),
       Finset.singleton_subset_iff.mpr (Finset.mem_union_left {p} hq)⟩)
    (Finset.insert_nonempty _ _)

private lemma singleLinkMask_nonpos_eq_false {nx ny nz : ℕ} {f : GridPoint3D nx ny nz → ℝ}
    (hf : ∀ q, f q ≤ f (0, 0, 0)) (i : Fin 14) :
    singleLinkMask f (0, 0, 0) i = false := by
  simp only [singleLinkMask, decide_eq_false_iff_not, not_exists, not_and]
  intro q _ hlt
  exact not_lt_of_ge (hf q) hlt

/-- On a boundary vertex `(0, 0, 0)` of `structuredGrid3D 1 1 1`, the single 14-bit mask
`singleLinkMask` fails to distinguish an absent neighbor `(-1, 0, 0)` from an upper neighbor,
whereas `dualLinkMasks` distinguishes the two fields (`appendix-critical-point-extraction.tex`). -/
theorem singleLinkMask_boundary_collision :
    let p : GridPoint3D 1 1 1 := (0, 0, 0)
    let f₁ : GridPoint3D 1 1 1 → ℝ := fun q ↦
      (q.1 : ℝ) + 2 * (q.2.1 : ℝ) + 4 * (q.2.2 : ℝ)
    let f₂ : GridPoint3D 1 1 1 → ℝ := fun q ↦
      if q = p then 10 else (q.1 : ℝ) + 2 * (q.2.1 : ℝ) + 4 * (q.2.2 : ℝ)
    singleLinkMask f₁ p ≠ singleLinkMask f₂ p ∧
      singleLinkMask (fun _ : GridPoint3D 1 1 1 ↦ (0 : ℝ)) p =
        singleLinkMask
          (fun q : GridPoint3D 1 1 1 ↦ -((q.1 : ℝ) + (q.2.1 : ℝ) + (q.2.2 : ℝ))) p := by
  refine ⟨?_, ?_⟩
  · intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp [singleLinkMask, kuhnOffset14, gridPoint3DDiff] at h0
  · ext i
    have hneg : ∀ q : GridPoint3D 1 1 1,
        -((q.1 : ℝ) + (q.2.1 : ℝ) + (q.2.2 : ℝ)) ≤
          -((((0, 0, 0) : GridPoint3D 1 1 1).1 : ℝ) +
            (((0, 0, 0) : GridPoint3D 1 1 1).2.1 : ℝ) +
            (((0, 0, 0) : GridPoint3D 1 1 1).2.2 : ℝ)) := by
      intro q
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, add_zero, neg_zero]
      exact neg_nonpos.mpr
        (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    exact (singleLinkMask_nonpos_eq_false (nx := 1) (ny := 1) (nz := 1) (fun _ ↦ le_rfl) i).trans
      (singleLinkMask_nonpos_eq_false (nx := 1) (ny := 1) (nz := 1) hneg i).symm

/-- Canonical simplex-preserving embedding from `CumulativeGridPoint 3 N` (the vertices of
`PaperLib`'s `PreAbstractSimplicialComplex.kuhnComplex 3 N`) into `GridPoint3D N N N`. -/
def kuhnGridEmbed (N : ℕ) (z : CumulativeGridPoint 3 N) : GridPoint3D N N N :=
  (⟨(z.1 0).natAbs, by have := z.2.2 0; omega⟩,
   ⟨(z.1 1).natAbs, by have := z.2.2 1; omega⟩,
   ⟨(z.1 2).natAbs, by have := z.2.2 2; omega⟩)

/-- `kuhnGridEmbed N` is injective on `CumulativeGridPoint 3 N`. -/
theorem kuhnGridEmbed_injective (N : ℕ) : Function.Injective (kuhnGridEmbed N) := by
  intro z₁ z₂ h
  simp only [kuhnGridEmbed, Prod.mk.injEq, Fin.ext_iff] at h
  ext r
  have hz1 : ((z₁.1 r).natAbs : ℤ) = z₁.1 r := Int.ofNat_natAbs_of_nonneg (z₁.2.2 r).1
  have hz2 : ((z₂.1 r).natAbs : ℤ) = z₂.1 r := Int.ofNat_natAbs_of_nonneg (z₂.2.2 r).1
  fin_cases r
  · exact hz1.symm.trans ((congrArg Nat.cast h.1).trans hz2)
  · exact hz1.symm.trans ((congrArg Nat.cast h.2.1).trans hz2)
  · exact hz1.symm.trans ((congrArg Nat.cast h.2.2).trans hz2)

private def gridPoint3DCoord {nx ny nz : ℕ} (pt : GridPoint3D nx ny nz) : Fin 3 → ℤ
  | ⟨0, _⟩ => (pt.1 : ℤ)
  | ⟨1, _⟩ => (pt.2.1 : ℤ)
  | ⟨2, _⟩ => (pt.2.2 : ℤ)

private lemma gridPoint3DCoord_kuhnGridEmbed {N : ℕ} (z : CumulativeGridPoint 3 N) (r : Fin 3) :
    gridPoint3DCoord (kuhnGridEmbed N z) r = z.1 r := by
  fin_cases r
  · exact Int.ofNat_natAbs_of_nonneg (z.2.2 0).1
  · exact Int.ofNat_natAbs_of_nonneg (z.2.2 1).1
  · exact Int.ofNat_natAbs_of_nonneg (z.2.2 2).1

/-- Every face of `PaperLib`'s `PreAbstractSimplicialComplex.kuhnComplex 3 N` maps under
`kuhnGridEmbed N` to a face of `structuredGrid3D N N N`. -/
theorem mem_structuredGrid3D_image_kuhnGridEmbed {N : ℕ} {σ : Finset (CumulativeGridPoint 3 N)}
    (hσ : σ ∈ PreAbstractSimplicialComplex.kuhnComplex 3 N) :
    σ.image (kuhnGridEmbed N) ∈ structuredGrid3D N N N := by
  classical
  obtain ⟨hne, b, π, hgrid, hsub⟩ := PreAbstractSimplicialComplex.mem_kuhnComplex_iff.mp hσ
  refine ⟨hne.image _, fun p hp q hq ↦ ?_⟩
  rw [Finset.mem_image] at hp hq
  obtain ⟨z₁, hz₁, rfl⟩ := hp
  obtain ⟨z₂, hz₂, rfl⟩ := hq
  obtain ⟨k₁, rfl⟩ := mem_gridKuhnSimplexFinset_iff.mp (hsub hz₁)
  obtain ⟨k₂, rfl⟩ := mem_gridKuhnSimplexFinset_iff.mp (hsub hz₂)
  have hcoord : ∀ (k : Fin 4) (r : Fin 3),
      gridPoint3DCoord (kuhnGridEmbed N (gridKuhnVertex hgrid k)) r =
        b r + if (π.symm r : ℕ) < (k : ℕ) then 1 else 0 := fun k r ↦ by
    rw [gridPoint3DCoord_kuhnGridEmbed, coe_gridKuhnVertex, kuhnVertex_apply]
  have h0_1 : ((kuhnGridEmbed N (gridKuhnVertex hgrid k₁)).1 : ℤ) =
      b 0 + if (π.symm 0 : ℕ) < (k₁ : ℕ) then 1 else 0 := hcoord k₁ 0
  have h1_1 : ((kuhnGridEmbed N (gridKuhnVertex hgrid k₁)).2.1 : ℤ) =
      b 1 + if (π.symm 1 : ℕ) < (k₁ : ℕ) then 1 else 0 := hcoord k₁ 1
  have h2_1 : ((kuhnGridEmbed N (gridKuhnVertex hgrid k₁)).2.2 : ℤ) =
      b 2 + if (π.symm 2 : ℕ) < (k₁ : ℕ) then 1 else 0 := hcoord k₁ 2
  have h0_2 : ((kuhnGridEmbed N (gridKuhnVertex hgrid k₂)).1 : ℤ) =
      b 0 + if (π.symm 0 : ℕ) < (k₂ : ℕ) then 1 else 0 := hcoord k₂ 0
  have h1_2 : ((kuhnGridEmbed N (gridKuhnVertex hgrid k₂)).2.1 : ℤ) =
      b 1 + if (π.symm 1 : ℕ) < (k₂ : ℕ) then 1 else 0 := hcoord k₂ 1
  have h2_2 : ((kuhnGridEmbed N (gridKuhnVertex hgrid k₂)).2.2 : ℤ) =
      b 2 + if (π.symm 2 : ℕ) < (k₂ : ℕ) then 1 else 0 := hcoord k₂ 2
  rw [h0_1, h1_1, h2_1, h0_2, h1_2, h2_2]
  rcases le_total (k₁ : ℕ) (k₂ : ℕ) with hk | hk
  · refine Or.inl ⟨?_, ?_, ?_⟩ <;>
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        split_ifs <;> omega
  · refine Or.inr ⟨?_, ?_, ?_⟩ <;>
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        split_ifs <;> omega

/-- Equivalence between `CumulativeGridPoint 3 1` (the vertices of `kuhnComplex 3 1`) and the
monotone-coordinate unit tetrahedron `{p : GridPoint3D 1 1 1 // p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2}`. -/
def kuhnSimplex3SubcomplexEquiv :
    CumulativeGridPoint 3 1 ≃
      {p : GridPoint3D 1 1 1 // p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2} where
  toFun z := ⟨kuhnGridEmbed 1 z,
    ⟨by have := z.2.1 (by omega : (0 : Fin 3) ≤ 1); have := z.2.2 0; have := z.2.2 1
        simp only [kuhnGridEmbed, Fin.le_def]; omega,
     by have := z.2.1 (by omega : (1 : Fin 3) ≤ 2); have := z.2.2 1; have := z.2.2 2
        simp only [kuhnGridEmbed, Fin.le_def]; omega⟩⟩
  invFun p :=
    ⟨fun r ↦ match r with
      | ⟨0, _⟩ => (p.1.1 : ℤ)
      | ⟨1, _⟩ => (p.1.2.1 : ℤ)
      | ⟨2, _⟩ => (p.1.2.2 : ℤ),
     ⟨by intro a b hab
         have h01 : (p.1.1 : ℕ) ≤ p.1.2.1 := p.2.1
         have h12 : (p.1.2.1 : ℕ) ≤ p.1.2.2 := p.2.2
         fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> omega,
      by intro r
         fin_cases r <;> simp <;> omega⟩⟩
  left_inv z := by
    ext r
    have h0 := z.2.2 0
    have h1 := z.2.2 1
    have h2 := z.2.2 2
    fin_cases r <;> simp [kuhnGridEmbed] <;> omega
  right_inv p := by
    rcases p with ⟨⟨x, y, z⟩, hxy, hyz⟩
    ext <;> simp [kuhnGridEmbed]

/-- Column-major (Fortran-order) Simulation of Simplicity (SOS) tie-breaking strict order on
3D grid vertices (`sec-background.tex` lines 6–7): `x < y` iff `f x < f y`, or `f x = f y` and
`x` precedes `y` in column-major order `(z, y, x)`. -/
def sosLt {nx ny nz : ℕ} (f : GridPoint3D nx ny nz → ℝ)
    (p q : GridPoint3D nx ny nz) : Prop :=
  f p < f q ∨ (f p = f q ∧
    (p.2.2 < q.2.2 ∨ (p.2.2 = q.2.2 ∧ (p.2.1 < q.2.1 ∨ (p.2.1 = q.2.1 ∧ p.1 < q.1)))))

/-- Definitional characterization of column-major SOS order `sosLt`. -/
theorem sosLt_iff {nx ny nz : ℕ} (f : GridPoint3D nx ny nz → ℝ) (p q : GridPoint3D nx ny nz) :
    sosLt f p q ↔ f p < f q ∨ (f p = f q ∧
      (p.2.2 < q.2.2 ∨ (p.2.2 = q.2.2 ∧ (p.2.1 < q.2.1 ∨ (p.2.1 = q.2.1 ∧ p.1 < q.1))))) :=
  Iff.rfl

/-- Column-major SOS order refines strict scalar inequality `f p < f q`. -/
theorem sosLt_of_lt {nx ny nz : ℕ} {f : GridPoint3D nx ny nz → ℝ}
    {p q : GridPoint3D nx ny nz} (h : f p < f q) : sosLt f p q :=
  Or.inl h

/-- Column-major SOS order is a strict total order (`IsStrictTotalOrder`) for any scalar
field `f`. -/
instance instIsStrictTotalOrderSosLt {nx ny nz : ℕ} (f : GridPoint3D nx ny nz → ℝ) :
    IsStrictTotalOrder (GridPoint3D nx ny nz) (sosLt f) where
  irrefl p h := by
    rcases h with h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩ <;> exact lt_irrefl _ h
  trans p q r hpq hqr := by
    rcases hpq with hpq | ⟨hpq_eq, hpq⟩ <;> rcases hqr with hqr | ⟨hqr_eq, hqr⟩
    · exact Or.inl (lt_trans hpq hqr)
    · exact Or.inl (hqr_eq ▸ hpq)
    · exact Or.inl (hpq_eq ▸ hqr)
    · refine Or.inr ⟨hpq_eq.trans hqr_eq, ?_⟩
      rcases hpq with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩ <;> rcases hqr with h1' | ⟨e1', h2' | ⟨e2', h3'⟩⟩
      · exact Or.inl (lt_trans h1 h1')
      · exact Or.inl (e1' ▸ h1)
      · exact Or.inl (e1' ▸ h1)
      · exact Or.inl (e1 ▸ h1')
      · exact Or.inr ⟨e1.trans e1', Or.inl (lt_trans h2 h2')⟩
      · exact Or.inr ⟨e1.trans e1', Or.inl (e2' ▸ h2)⟩
      · exact Or.inl (e1 ▸ h1')
      · exact Or.inr ⟨e1.trans e1', Or.inl (e2 ▸ h2')⟩
      · exact Or.inr ⟨e1.trans e1', Or.inr ⟨e2.trans e2', lt_trans h3 h3'⟩⟩
  trichotomous p q hpq hqp := by
    rcases lt_trichotomy (f p) (f q) with h | h | h
    · exact absurd (Or.inl h) hpq
    · rcases lt_trichotomy p.2.2 q.2.2 with hz | hz | hz
      · exact absurd (Or.inr ⟨h, Or.inl hz⟩) hpq
      · rcases lt_trichotomy p.2.1 q.2.1 with hy | hy | hy
        · exact absurd (Or.inr ⟨h, Or.inr ⟨hz, Or.inl hy⟩⟩) hpq
        · rcases lt_trichotomy p.1 q.1 with hx | hx | hx
          · exact absurd (Or.inr ⟨h, Or.inr ⟨hz, Or.inr ⟨hy, hx⟩⟩⟩) hpq
          · exact Prod.ext hx (Prod.ext hy hz)
          · exact absurd (Or.inr ⟨h.symm, Or.inr ⟨hz.symm, Or.inr ⟨hy.symm, hx⟩⟩⟩) hqp
        · exact absurd (Or.inr ⟨h.symm, Or.inr ⟨hz.symm, Or.inl hy⟩⟩) hqp
      · exact absurd (Or.inr ⟨h.symm, Or.inl hz⟩) hqp
    · exact absurd (Or.inl h) hqp

end Kuhn3DAndSOS

end Papers.arxiv_2610_12371

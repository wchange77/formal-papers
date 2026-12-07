module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Minh Hang Nguyen, Ami
   Paz, "A Simple Lower Bound for Set Agreement in Dynamic Networks", arXiv:2501.07036,
   https://arxiv.org/abs/2501.07036. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simplicial Subdivisions of a `d`-Simplex and Facet Incidence

This module formalizes finite simplicial subdivisions (triangulations) of a `d`-simplex,
Sperner colorings (`main.tex:548-558`), the facet-incidence theorem (`1` incident `d`-simplex on
the boundary of `Δ^d`, `2` in the interior), and boundary-facet restriction to `x 0 = 0`, serving
as the geometric foundation for the parity proof of general Sperner's lemma in `Sperner.lean`.

## Main definitions

* `Papers.arxiv_2501_07036.SimplicialSubdivision`: a finite triangulation `S = {σ₁, ..., σ_m}`
  of a `d`-simplex `Δ^d = conv{v₀, ..., v_d}` (`main.tex:550-555`).
* `Papers.arxiv_2501_07036.SimplicialSubdivision.vertices`: the vertex set `V(S)`
  (`main.tex:555`).
* `Papers.arxiv_2501_07036.SimplicialSubdivision.toSimplicialComplex`: the induced
  `Geometry.SimplicialComplex ℝ E`.
* `Papers.arxiv_2501_07036.IsSpernerColoring`: the Sperner coloring condition on `V(S)`
  (`main.tex:556-558`).
* `Papers.arxiv_2501_07036.stdSimplexVert`: vertices of the standard `d`-simplex in
  `Fin (d + 1) → ℝ`.
* `Papers.arxiv_2501_07036.restrictFacetZero`: restriction of a subdivision of `Δ^{d'+1}` to
  the boundary facet `x 0 = 0`.

## Main results

* `Papers.arxiv_2501_07036.card_simplices_containing_facet`: every `(d - 1)`-face of a
  simplicial subdivision of `Δ^d` lies in exactly `1` `d`-simplex if it lies in a boundary facet
  of `Δ^d`, and in exactly `2` `d`-simplices otherwise.
-/

public section

namespace Papers.arxiv_2501_07036

open Set

/-- A finite simplicial subdivision (triangulation) of a `d`-simplex spanned by
`v : Fin (d + 1) → E` (`main.tex:550-555`). Each element of `simplices` is the `(d + 1)`-element
vertex set of a `d`-simplex; their convex hulls cover `convexHull ℝ (Set.range v)` and intersect
pairwise in common faces. -/
@[ext]
structure SimplicialSubdivision {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (v : Fin (d + 1) → E) where
  /-- The finite collection of vertex sets of `d`-simplices in the subdivision. -/
  simplices : Finset (Finset E)
  /-- Each simplex has `d + 1` vertices. -/
  card_eq : ∀ σ ∈ simplices, σ.card = d + 1
  /-- The vertices of each simplex are affinely independent. -/
  indep : ∀ σ ∈ simplices, AffineIndependent ℝ ((↑) : σ → E)
  /-- The simplices cover the `d`-simplex `convexHull ℝ (Set.range v)`. -/
  cover : (⋃ σ ∈ simplices, convexHull ℝ (σ : Set E)) = convexHull ℝ (Set.range v)
  /-- Any two simplices intersect in the convex hull of their common vertices. -/
  inter_eq : ∀ σ ∈ simplices, ∀ τ ∈ simplices,
    convexHull ℝ (σ : Set E) ∩ convexHull ℝ (τ : Set E) =
      convexHull ℝ ((σ : Set E) ∩ (τ : Set E))

namespace SimplicialSubdivision

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ} {v : Fin (d + 1) → E}

/-- The vertex set `V(S)` of a simplicial subdivision (`main.tex:555`). -/
def vertices (S : SimplicialSubdivision v) : Set E :=
  ⋃ σ ∈ S.simplices, (σ : Set E)

/-- Membership in `S.vertices`. -/
theorem mem_vertices_iff (S : SimplicialSubdivision v) {u : E} :
    u ∈ S.vertices ↔ ∃ σ ∈ S.simplices, u ∈ σ := by
  simp [vertices]

/-- Every vertex of a simplicial subdivision lies in `convexHull ℝ (Set.range v)`. -/
theorem vertices_subset_convexHull (S : SimplicialSubdivision v) :
    S.vertices ⊆ convexHull ℝ (Set.range v) := by
  intro u hu
  rw [← S.cover]
  obtain ⟨σ, hσ, huσ⟩ := S.mem_vertices_iff.mp hu
  exact mem_biUnion hσ (subset_convexHull ℝ (σ : Set E) huσ)

private theorem convexHull_inter_eq_of_affineIndependent {σ s t : Finset E}
    (hσ : AffineIndependent ℝ ((↑) : σ → E)) (hs : s ⊆ σ) (ht : t ⊆ σ) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
      convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
  classical
  rintro x ⟨hxs, hxt⟩
  rw [Finset.convexHull_eq] at hxs hxt
  obtain ⟨w₁, hw₁_nonneg, hw₁_sum, hw₁_eq⟩ := hxs
  obtain ⟨w₂, hw₂_nonneg, hw₂_sum, hw₂_eq⟩ := hxt
  let f₁ : E → ℝ := fun y ↦ if y ∈ s then w₁ y else 0
  let f₂ : E → ℝ := fun y ↦ if y ∈ t then w₂ y else 0
  have hf₁_sum : ∑ y ∈ σ, f₁ y = 1 := by
    rw [← Finset.sum_filter]
    have hfilt : σ.filter (· ∈ s) = s :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hs)
    simpa [f₁, hfilt] using hw₁_sum
  have hf₂_sum : ∑ y ∈ σ, f₂ y = 1 := by
    rw [← Finset.sum_filter]
    have hfilt : σ.filter (· ∈ t) = t :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr ht)
    simpa [f₂, hfilt] using hw₂_sum
  have hf₁_eq : ∑ y ∈ σ, f₁ y • y = x := by
    calc ∑ y ∈ σ, f₁ y • y
        = ∑ y ∈ σ, if y ∈ s then w₁ y • y else 0 :=
          Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ s <;> simp [f₁, hy]
      _ = ∑ y ∈ σ.filter (· ∈ s), w₁ y • y := (Finset.sum_filter _ _).symm
      _ = ∑ y ∈ s, w₁ y • y := by
          rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hs]
      _ = x := by
          simpa [Finset.centerMass_eq_of_sum_1 s (z := id) hw₁_sum] using hw₁_eq
  have hf₂_eq : ∑ y ∈ σ, f₂ y • y = x := by
    calc ∑ y ∈ σ, f₂ y • y
        = ∑ y ∈ σ, if y ∈ t then w₂ y • y else 0 :=
          Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ t <;> simp [f₂, hy]
      _ = ∑ y ∈ σ.filter (· ∈ t), w₂ y • y := (Finset.sum_filter _ _).symm
      _ = ∑ y ∈ t, w₂ y • y := by
          rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr ht]
      _ = x := by
          simpa [Finset.centerMass_eq_of_sum_1 t (z := id) hw₂_sum] using hw₂_eq
  have heq : ∀ y ∈ σ, f₁ y = f₂ y :=
    hσ.eq_of_sum_eq_sum_subtype (hf₁_sum.trans hf₂_sum.symm) (hf₁_eq.trans hf₂_eq.symm)
  have hzero : ∀ y ∈ σ, y ∉ s ∩ t → f₁ y = 0 := by
    intro y hy hnot
    by_cases hys : y ∈ s
    · have hyt : y ∉ t := fun hyt ↦ hnot (Finset.mem_inter.mpr ⟨hys, hyt⟩)
      rw [heq y hy]
      simp [f₂, hyt]
    · simp [f₁, hys]
  have hsum_inter : ∑ y ∈ s ∩ t, f₁ y = 1 := by
    rw [Finset.sum_subset (Finset.inter_subset_left.trans hs) hzero]
    exact hf₁_sum
  have hx_inter : ∑ y ∈ s ∩ t, f₁ y • y = x := by
    rw [Finset.sum_subset (Finset.inter_subset_left.trans hs)
      (fun y hy hnot ↦ by rw [hzero y hy hnot, zero_smul])]
    exact hf₁_eq
  rw [← Finset.coe_inter, Finset.convexHull_eq]
  refine ⟨f₁, fun y hy ↦ by
    have hys : y ∈ s := (Finset.mem_inter.mp hy).1
    simpa [f₁, hys] using hw₁_nonneg y hys, hsum_inter, ?_⟩
  simpa [Finset.centerMass_eq_of_sum_1 (s ∩ t) (z := id) hsum_inter] using hx_inter

/-- The geometric simplicial complex generated by the downward closure of `S.simplices`. -/
def toSimplicialComplex (S : SimplicialSubdivision v) : Geometry.SimplicialComplex ℝ E where
  faces := { s : Finset E | s.Nonempty ∧ ∃ σ ∈ S.simplices, s ⊆ σ }
  isRelLowerSet_faces := by
    rintro s ⟨hsne, σ, hσ, hsσ⟩
    exact ⟨hsne, fun t hts ht ↦ ⟨ht, σ, hσ, hts.trans hsσ⟩⟩
  indep := by
    rintro s ⟨-, σ, hσ, hsσ⟩
    have hcomp : ((↑) : s → E) = ((↑) : σ → E) ∘ Set.inclusion hsσ := rfl
    rw [hcomp]
    exact (S.indep σ hσ).comp_embedding ⟨Set.inclusion hsσ, Set.inclusion_injective hsσ⟩
  inter_subset_convexHull := by
    classical
    rintro s t ⟨-, σ, hσ, hsσ⟩ ⟨-, τ, hτ, htτ⟩ x ⟨hxs, hxt⟩
    have hxστ : x ∈ convexHull ℝ ((σ ∩ τ : Finset E) : Set E) := by
      rw [Finset.coe_inter, ← S.inter_eq σ hσ τ hτ]
      exact ⟨convexHull_mono hsσ hxs, convexHull_mono htτ hxt⟩
    have hxs' : x ∈ convexHull ℝ ((s ∩ (σ ∩ τ) : Finset E) : Set E) := by
      rw [Finset.coe_inter]
      exact convexHull_inter_eq_of_affineIndependent (S.indep σ hσ) hsσ Finset.inter_subset_left
        ⟨hxs, hxστ⟩
    have hxt' : x ∈ convexHull ℝ ((t ∩ (σ ∩ τ) : Finset E) : Set E) := by
      rw [Finset.coe_inter]
      exact convexHull_inter_eq_of_affineIndependent (S.indep τ hτ) htτ Finset.inter_subset_right
        ⟨hxt, hxστ⟩
    have hind : AffineIndependent ℝ ((↑) : (σ ∩ τ : Finset E) → E) := by
      have hcomp : ((↑) : (σ ∩ τ : Finset E) → E) =
          ((↑) : σ → E) ∘ Set.inclusion (Finset.inter_subset_left : σ ∩ τ ⊆ σ) := rfl
      rw [hcomp]
      exact (S.indep σ hσ).comp_embedding
        ⟨Set.inclusion Finset.inter_subset_left, Set.inclusion_injective _⟩
    have hxst : x ∈ convexHull ℝ (((s ∩ (σ ∩ τ)) ∩ (t ∩ (σ ∩ τ)) : Finset E) : Set E) := by
      rw [Finset.coe_inter]
      exact convexHull_inter_eq_of_affineIndependent hind Finset.inter_subset_right
        Finset.inter_subset_right ⟨hxs', hxt'⟩
    have hsub : (((s ∩ (σ ∩ τ)) ∩ (t ∩ (σ ∩ τ)) : Finset E) : Set E) ⊆
        (s : Set E) ∩ (t : Set E) := by
      intro y hy
      simp only [Finset.coe_inter, mem_inter_iff, Finset.mem_coe] at hy ⊢
      exact ⟨hy.1.1, hy.2.1⟩
    exact convexHull_mono hsub hxst

/-- The space of `S.toSimplicialComplex` is `convexHull ℝ (Set.range v)`. -/
theorem space_toSimplicialComplex (S : SimplicialSubdivision v) :
    S.toSimplicialComplex.space = convexHull ℝ (Set.range v) := by
  rw [← S.cover]
  ext x
  simp only [Geometry.SimplicialComplex.mem_space_iff, toSimplicialComplex, mem_ofPred_eq,
    mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, ⟨-, σ, hσ, hsσ⟩, hxs⟩
    exact ⟨σ, hσ, convexHull_mono hsσ hxs⟩
  · rintro ⟨σ, hσ, hxσ⟩
    have hne : σ.Nonempty := Finset.card_pos.mp (by rw [S.card_eq σ hσ]; omega)
    exact ⟨σ, ⟨hne, σ, hσ, Finset.Subset.refl σ⟩, hxσ⟩

/-- The vertices of `S.toSimplicialComplex` coincide with `S.vertices`. -/
theorem vertices_toSimplicialComplex (S : SimplicialSubdivision v) :
    S.toSimplicialComplex.vertices = S.vertices := by
  ext u
  simp only [Geometry.SimplicialComplex.mem_vertices, toSimplicialComplex, mem_ofPred_eq,
    Finset.singleton_nonempty, true_and, Finset.singleton_subset_iff, mem_vertices_iff]

end SimplicialSubdivision

/-- A Sperner coloring of a simplicial subdivision `S` of the `d`-simplex spanned by `v`
(`main.tex:556-558`): for every subset `I ⊆ Fin (d + 1)`, every vertex `u ∈ V(S)` lying in the
face `conv {v i | i ∈ I}` receives a color in `I`. -/
def IsSpernerColoring {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (v : Fin (d + 1) → E) (S : SimplicialSubdivision v) (c : E → Fin (d + 1)) : Prop :=
  ∀ I : Set (Fin (d + 1)), ∀ u ∈ S.vertices, u ∈ convexHull ℝ (v '' I) → c u ∈ I

/-- Characterization of `IsSpernerColoring`. -/
theorem isSpernerColoring_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    {v : Fin (d + 1) → E} {S : SimplicialSubdivision v} {c : E → Fin (d + 1)} :
    IsSpernerColoring v S c ↔
      ∀ I : Set (Fin (d + 1)), ∀ u ∈ S.vertices, u ∈ convexHull ℝ (v '' I) → c u ∈ I :=
  Iff.rfl

/-- Vertices of the standard `d`-simplex in `Fin (d + 1) → ℝ`. -/
def stdSimplexVert (d : ℕ) (i : Fin (d + 1)) : Fin (d + 1) → ℝ :=
  Pi.single i (1 : ℝ)

/-- Coordinate formula for `stdSimplexVert`. -/
theorem stdSimplexVert_apply (d : ℕ) (i j : Fin (d + 1)) :
    stdSimplexVert d i j = if j = i then 1 else 0 := by
  simp [stdSimplexVert, Pi.single_apply]

/-- Characterization of the standard `d`-simplex `conv (range (stdSimplexVert d))`. -/
theorem mem_convexHull_stdSimplexVert_iff {d : ℕ} {x : Fin (d + 1) → ℝ} :
    x ∈ convexHull ℝ (Set.range (stdSimplexVert d)) ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := by
  constructor
  · intro hx
    have hrange : Set.range (stdSimplexVert d) =
        (Finset.univ.image (stdSimplexVert d) : Set (Fin (d + 1) → ℝ)) := by simp
    rw [hrange, Finset.convexHull_eq] at hx
    obtain ⟨w, hw0, hwsum, hweq⟩ := hx
    rw [Finset.centerMass_eq_of_sum_1 _ (z := id) hwsum] at hweq
    have hinj : Function.Injective (stdSimplexVert d) := by
      intro i j hij
      have h := congrFun hij i
      by_contra hne
      simp [stdSimplexVert, Pi.single_eq_of_ne hne] at h
    have hsum_eq : ∑ i : Fin (d + 1), w (stdSimplexVert d i) • stdSimplexVert d i = x := by
      have := Finset.sum_image (f := fun y ↦ w y • y) (g := stdSimplexVert d) (s := Finset.univ)
        (fun a _ b _ h ↦ hinj h)
      exact this.symm.trans hweq
    have hwi : ∀ i, x i = w (stdSimplexVert d i) := by
      intro i
      rw [← hsum_eq]
      simp [stdSimplexVert, Pi.single_apply]
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [hwi i]
      exact hw0 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · simp_rw [hwi]
      have := Finset.sum_image (f := w) (g := stdSimplexVert d) (s := Finset.univ)
        (fun a _ b _ h ↦ hinj h)
      exact this.symm.trans hwsum
  · rintro ⟨hx0, hxsum⟩
    have hx_eq : ∑ i : Fin (d + 1), x i • stdSimplexVert d i = x := by
      funext j
      simp [stdSimplexVert, Pi.single_apply]
    rw [← hx_eq]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hx0 i) hxsum
      (fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩)

/-- Characterization of a face `conv (stdSimplexVert d '' I)` of the standard `d`-simplex. -/
theorem mem_convexHull_stdSimplexVert_image_iff {d : ℕ} {I : Set (Fin (d + 1))}
    {x : Fin (d + 1) → ℝ} :
    x ∈ convexHull ℝ (stdSimplexVert d '' I) ↔
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∀ i, i ∉ I → x i = 0 := by
  classical
  constructor
  · intro hx
    have hsub : convexHull ℝ (stdSimplexVert d '' I) ⊆
        convexHull ℝ (Set.range (stdSimplexVert d)) :=
      convexHull_mono (image_subset_range _ _)
    obtain ⟨hx0, hxsum⟩ := mem_convexHull_stdSimplexVert_iff.mp (hsub hx)
    refine ⟨hx0, hxsum, fun i hi ↦ ?_⟩
    have hconv : Convex ℝ {y : Fin (d + 1) → ℝ | y i = 0} := by
      intro a ha b hb s t _ _ _
      simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
      rw [ha, hb, mul_zero, mul_zero, add_zero]
    have hmem : x ∈ {y : Fin (d + 1) → ℝ | y i = 0} := by
      refine convexHull_min ?_ hconv hx
      rintro _ ⟨j, hjI, rfl⟩
      have hji : i ≠ j := fun h ↦ hi (h ▸ hjI)
      simp [stdSimplexVert, Pi.single_eq_of_ne hji]
    exact hmem
  · rintro ⟨hx0, hxsum, hzero⟩
    let S : Finset (Fin (d + 1)) := Finset.univ.filter (fun i ↦ i ∈ I)
    have hSsum : ∑ i ∈ S, x i = 1 := by
      rw [← hxsum]
      refine Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
      exact hzero i hiS
    have hSeq : ∑ i ∈ S, x i • stdSimplexVert d i = x := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdSimplexVert]
      by_cases hj : j ∈ S
      · rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [Pi.single_eq_of_ne (Ne.symm hij)]
        · intro h
          exact False.elim (h hj)
      · have hjI : j ∉ I := by simpa [S] using hj
        rw [hzero j hjI]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hij : j ≠ i := fun h ↦ hj (h ▸ hi)
        simp [Pi.single_eq_of_ne hij]
    rw [← hSeq]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hx0 i) hSsum fun i hi ↦
      subset_convexHull ℝ _ ⟨i, by simpa [S] using hi, rfl⟩

/-- Any affinely independent finset in the unit-sum hyperplane `{x | ∑ i, x i = 1}` is linearly
independent. -/
theorem linearIndependent_of_affineIndependent_sum_one {N : ℕ}
    {s : Finset (Fin N → ℝ)}
    (hsum : ∀ w ∈ s, ∑ i, w i = 1)
    (hind : AffineIndependent ℝ ((↑) : s → Fin N → ℝ)) :
    LinearIndependent ℝ ((↑) : s → Fin N → ℝ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg x
  have hsum_g : ∑ y : s, g y = 0 := by
    have h0 : ∑ i : Fin N, (∑ y : s, g y • y.1) i = 0 := by
      rw [hg]
      simp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
    rw [Finset.sum_comm] at h0
    have h1 : ∑ y : s, ∑ i : Fin N, g y * y.1 i = ∑ y : s, g y := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.mul_sum, hsum y.1 y.2, mul_one]
    exact h1.symm.trans h0
  have hg_sub : ∑ y ∈ s, (if hy : y ∈ s then g ⟨y, hy⟩ else 0) = 0 := by
    rw [← Finset.sum_attach s (fun y ↦ if hy : y ∈ s then g ⟨y, hy⟩ else 0)]
    simpa using hsum_g
  have hg_vec : ∑ y ∈ s, (if hy : y ∈ s then g ⟨y, hy⟩ else 0) • y = 0 := by
    rw [← Finset.sum_attach s (fun y ↦ (if hy : y ∈ s then g ⟨y, hy⟩ else 0) • y)]
    simpa using hg
  have := hind.eq_zero_of_sum_eq_zero_subtype hg_sub hg_vec x.1 x.2
  simpa [x.2] using this

private theorem exists_linearMap_ker_ge {N : ℕ} (W : Submodule ℝ (Fin N → ℝ))
    (hlt : Module.finrank ℝ W < N) :
    ∃ ℓ : (Fin N → ℝ) →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧ W ≤ LinearMap.ker ℓ := by
  have htop : W ≠ ⊤ := by
    intro h
    rw [h, finrank_top, Module.finrank_fin_fun] at hlt
    exact lt_irrefl N hlt
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  have hW'_ne : W' ≠ ⊥ := by
    intro h
    apply htop
    simpa [h] using hcompl.sup_eq_top
  obtain ⟨w', hw'_mem, hw'_ne⟩ : ∃ w' ∈ W', w' ≠ 0 := by
    by_contra h
    push Not at h
    apply hW'_ne
    exact (Submodule.eq_bot_iff W').mpr h
  let b := Module.Basis.ofVectorSpace ℝ W'
  have hb_ne : ∃ i, b.coord i ⟨w', hw'_mem⟩ ≠ 0 := by
    by_contra h
    push Not at h
    apply hw'_ne
    have hzero : (⟨w', hw'_mem⟩ : W') = 0 := b.ext_elem fun i ↦ by
      simpa using h i
    exact congrArg Subtype.val hzero
  obtain ⟨i₀, hi₀⟩ := hb_ne
  let ℓ : (Fin N → ℝ) →ₗ[ℝ] ℝ := (b.coord i₀).comp (W'.projectionOnto W hcompl.symm)
  refine ⟨ℓ, ?_, ?_⟩
  · intro h0
    apply hi₀
    have h1 := LinearMap.congr_fun h0 w'
    have hproj : W'.projectionOnto W hcompl.symm w' = ⟨w', hw'_mem⟩ :=
      Submodule.projectionOnto_apply_left hcompl.symm ⟨w', hw'_mem⟩
    simpa [ℓ, hproj] using h1
  · intro w hw
    have hproj : W'.projectionOnto W hcompl.symm w = 0 :=
      Submodule.projectionOnto_apply_right hcompl.symm ⟨w, hw⟩
    simp [ℓ, LinearMap.mem_ker, hproj]

private theorem ker_eq_of_finrank_eq_pred {N : ℕ} {W : Submodule ℝ (Fin N → ℝ)}
    (hdim : Module.finrank ℝ W + 1 = N)
    {ℓ : (Fin N → ℝ) →ₗ[ℝ] ℝ} (hℓ : ℓ ≠ 0) (hW : W ≤ LinearMap.ker ℓ) :
    LinearMap.ker ℓ = W := by
  have hrange : Module.finrank ℝ (LinearMap.range ℓ) = 1 := by
    have hle : Module.finrank ℝ (LinearMap.range ℓ) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range ℓ)
    have hpos : 0 < Module.finrank ℝ (LinearMap.range ℓ) := by
      by_contra h0
      have hbot : LinearMap.range ℓ = ⊥ :=
        Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
      apply hℓ
      apply LinearMap.ext
      intro x
      have hx : ℓ x ∈ LinearMap.range ℓ := ⟨x, rfl⟩
      rw [hbot, Submodule.mem_bot] at hx
      exact hx
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker ℓ
  rw [Module.finrank_fin_fun, hrange] at hrn
  exact (Submodule.eq_of_le_of_finrank_eq hW (by omega)).symm

private theorem exists_facet_functional {d' : ℕ}
    (S : SimplicialSubdivision (stdSimplexVert (d' + 1)))
    {σ τ : Finset (Fin (d' + 2) → ℝ)} (hσ : σ ∈ S.simplices)
    (hτσ : τ ⊆ σ) (hcard : τ.card = d' + 1) :
    ∃ ℓ : (Fin (d' + 2) → ℝ) →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧
      LinearMap.ker ℓ = Submodule.span ℝ (τ : Set (Fin (d' + 2) → ℝ)) := by
  have hτ_sum : ∀ w ∈ τ, ∑ i, w i = 1 := fun w hw ↦
    (mem_convexHull_stdSimplexVert_iff.mp
      (S.vertices_subset_convexHull (S.mem_vertices_iff.mpr ⟨σ, hσ, hτσ hw⟩))).2
  have hτ_ind : AffineIndependent ℝ ((↑) : τ → Fin (d' + 2) → ℝ) := by
    have hcomp : ((↑) : τ → Fin (d' + 2) → ℝ) = ((↑) : σ → Fin (d' + 2) → ℝ) ∘ Set.inclusion hτσ :=
      rfl
    rw [hcomp]
    exact (S.indep σ hσ).comp_embedding ⟨Set.inclusion hτσ, Set.inclusion_injective hτσ⟩
  have hlin : LinearIndependent ℝ ((↑) : τ → Fin (d' + 2) → ℝ) :=
    linearIndependent_of_affineIndependent_sum_one hτ_sum hτ_ind
  have hdim : Module.finrank ℝ (Submodule.span ℝ (τ : Set (Fin (d' + 2) → ℝ))) = d' + 1 := by
    have hrange : (τ : Set (Fin (d' + 2) → ℝ)) = Set.range ((↑) : τ → Fin (d' + 2) → ℝ) := by simp
    rw [hrange, finrank_span_eq_card hlin, Fintype.card_coe, hcard]
  obtain ⟨ℓ, hℓ, hW⟩ :=
    exists_linearMap_ker_ge (W := Submodule.span ℝ (τ : Set (Fin (d' + 2) → ℝ))) (by omega)
  exact ⟨ℓ, hℓ, ker_eq_of_finrank_eq_pred (W := Submodule.span ℝ (τ : Set (Fin (d' + 2) → ℝ)))
    (by omega) hℓ hW⟩

private theorem facet_functional_ne_zero {d' : ℕ}
    (S : SimplicialSubdivision (stdSimplexVert (d' + 1)))
    {σ τ : Finset (Fin (d' + 2) → ℝ)} (hσ : σ ∈ S.simplices)
    (hτσ : τ ⊆ σ) {u : Fin (d' + 2) → ℝ} (huσ : u ∈ σ) (huτ : u ∉ τ)
    {ℓ : (Fin (d' + 2) → ℝ) →ₗ[ℝ] ℝ}
    (hker : LinearMap.ker ℓ = Submodule.span ℝ (τ : Set (Fin (d' + 2) → ℝ))) :
    ℓ u ≠ 0 := by
  intro h0
  have hu_span : u ∈ Submodule.span ℝ (τ : Set (Fin (d' + 2) → ℝ)) := by
    rw [← hker]
    exact h0
  have hσ_sum : ∀ w ∈ σ, ∑ i, w i = 1 := fun w hw ↦
    (mem_convexHull_stdSimplexVert_iff.mp
      (S.vertices_subset_convexHull (S.mem_vertices_iff.mpr ⟨σ, hσ, hw⟩))).2
  have hlin := linearIndependent_of_affineIndependent_sum_one hσ_sum (S.indep σ hσ)
  rw [Submodule.mem_span_set] at hu_span
  obtain ⟨c, hcsupp, hcsum⟩ := hu_span
  let g : σ → ℝ := fun y ↦ (if y.1 = u then -1 else 0) + c y.1
  have hg_zero : ∑ y : σ, g y • y.1 = 0 := by
    have h1 : ∑ y : σ, (if y.1 = u then (-1 : ℝ) else 0) • y.1 = -u := by
      rw [Finset.sum_eq_single ⟨u, huσ⟩]
      · simp
      · intro y _ hy
        have hne : y.1 ≠ u := fun h ↦ hy (Subtype.ext h)
        simp [hne]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    have h2 : ∑ y : σ, c y.1 • y.1 = u := by
      rw [← hcsum, Finsupp.sum]
      have hsub : c.support ⊆ σ := fun y hy ↦ hτσ (hcsupp hy)
      rw [Finset.sum_coe_sort σ (fun y ↦ c y • y)]
      exact (Finset.sum_subset hsub (fun y _ hy ↦ by
        simp [Finsupp.notMem_support_iff.mp hy])).symm
    simp only [g, add_smul, Finset.sum_add_distrib, h1, h2, neg_add_cancel]
  have hgu : g ⟨u, huσ⟩ = 0 := Fintype.linearIndependent_iff.mp hlin g hg_zero ⟨u, huσ⟩
  have hcu : c u = 0 := by
    by_contra hne
    exact huτ (hcsupp (Finsupp.mem_support_iff.mpr hne))
  simp [g, hcu] at hgu

private theorem unique_simplex_on_pos_side {d' : ℕ}
    (S : SimplicialSubdivision (stdSimplexVert (d' + 1)))
    {τ : Finset (Fin (d' + 2) → ℝ)} (hcard : τ.card = d' + 1)
    {ℓ : (Fin (d' + 2) → ℝ) →ₗ[ℝ] ℝ}
    (hker : LinearMap.ker ℓ = Submodule.span ℝ (τ : Set (Fin (d' + 2) → ℝ)))
    {σ₁ σ₂ : Finset (Fin (d' + 2) → ℝ)}
    (hσ₁ : σ₁ ∈ S.simplices) (hσ₂ : σ₂ ∈ S.simplices)
    {u₁ u₂ : Fin (d' + 2) → ℝ}
    (h1 : σ₁ = insert u₁ τ) (hu₁ : u₁ ∉ τ) (hℓ₁ : 0 < ℓ u₁)
    (h2 : σ₂ = insert u₂ τ) (hℓ₂ : 0 < ℓ u₂) :
    σ₁ = σ₂ := by
  classical
  by_contra hne
  have hu₁_not_σ₂ : u₁ ∉ σ₂ := by
    intro hmem
    have hsub : σ₁ ⊆ σ₂ := by
      rw [h1]
      exact Finset.insert_subset hmem (h2 ▸ Finset.subset_insert _ _)
    exact hne (Finset.eq_of_subset_of_card_le hsub
      (by rw [S.card_eq σ₁ hσ₁, S.card_eq σ₂ hσ₂]))
  have hinter : σ₁ ∩ σ₂ = τ := by
    ext y
    simp only [Finset.mem_inter, h1, h2, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hy, h2'⟩
      · exact False.elim (hu₁_not_σ₂ (by rw [h2, Finset.mem_insert]; exact h2'))
      · exact hy
    · intro hy
      exact ⟨Or.inr hy, Or.inr hy⟩
  set c : ℝ := ℓ u₂ / ℓ u₁
  have hc_pos : 0 < c := div_pos hℓ₂ hℓ₁
  have hmem_ker : u₂ - c • u₁ ∈ Submodule.span ℝ (τ : Set (Fin (d' + 2) → ℝ)) := by
    rw [← hker, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
    simp only [c]
    field_simp
    ring
  rw [Submodule.mem_span_set] at hmem_ker
  obtain ⟨a, hasupp, hasum⟩ := hmem_ker
  have hu₂_eq : u₂ = c • u₁ + ∑ w ∈ τ, a w • w := by
    have hsum_τ : a.sum (fun w r ↦ r • w) = ∑ w ∈ τ, a w • w := by
      rw [Finsupp.sum]
      exact Finset.sum_subset (fun w hw ↦ hasupp hw) (fun w _ hw ↦ by
        simp [Finsupp.notMem_support_iff.mp hw])
    rw [hsum_τ] at hasum
    exact eq_add_of_sub_eq' hasum.symm
  have hsum_a : c + ∑ w ∈ τ, a w = 1 := by
    have hsum_u₁ : ∑ i, u₁ i = 1 :=
      (mem_convexHull_stdSimplexVert_iff.mp
        (S.vertices_subset_convexHull
          (S.mem_vertices_iff.mpr ⟨σ₁, hσ₁, h1 ▸ Finset.mem_insert_self _ _⟩))).2
    have hsum_u₂ : ∑ i, u₂ i = 1 :=
      (mem_convexHull_stdSimplexVert_iff.mp
        (S.vertices_subset_convexHull
          (S.mem_vertices_iff.mpr ⟨σ₂, hσ₂, h2 ▸ Finset.mem_insert_self _ _⟩))).2
    have hsum_τ : ∀ w ∈ τ, ∑ i, w i = 1 := fun w hw ↦
      (mem_convexHull_stdSimplexVert_iff.mp
        (S.vertices_subset_convexHull
          (S.mem_vertices_iff.mpr ⟨σ₁, hσ₁, h1 ▸ Finset.mem_insert_of_mem hw⟩))).2
    have hcoord := congrArg (fun f : Fin (d' + 2) → ℝ ↦ ∑ i, f i) hu₂_eq
    simp only [hsum_u₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum_u₁, mul_one, Finset.sum_apply] at hcoord
    rw [Finset.sum_comm] at hcoord
    have hswap : ∑ w ∈ τ, ∑ i : Fin (d' + 2), a w * w i = ∑ w ∈ τ, a w := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [← Finset.mul_sum, hsum_τ w hw, mul_one]
    rw [hswap] at hcoord
    exact hcoord.symm
  let dR : ℝ := (d' + 1 : ℝ)
  have hdR_ge : 1 ≤ dR := by simp [dR]
  have hdR_pos : 0 < dR := by positivity
  let M : ℝ := 1 + c + ∑ w ∈ τ, |a w|
  have hM_ge : 1 ≤ M := by
    have hnn : 0 ≤ ∑ w ∈ τ, |a w| := Finset.sum_nonneg fun w _ ↦ abs_nonneg _
    linarith
  have hM_pos : 0 < M := by linarith
  let ε : ℝ := (2 * dR * M)⁻¹
  have hε_pos : 0 < ε := by positivity
  have hε_lt_half : ε ≤ (2 : ℝ)⁻¹ := by
    have hden : 2 ≤ 2 * dR * M := by nlinarith
    exact inv_anti₀ (by positivity) hden
  let p : Fin (d' + 2) → ℝ := dR⁻¹ • ∑ w ∈ τ, w
  let x : Fin (d' + 2) → ℝ := (1 - ε) • p + ε • u₂
  have hp_mem : p ∈ convexHull ℝ (τ : Set (Fin (d' + 2) → ℝ)) := by
    have hsum1 : ∑ _w ∈ τ, dR⁻¹ = 1 := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      have hcast : ((d' + 1 : ℕ) : ℝ) = dR := by simp [dR]
      rw [hcast, mul_inv_cancel₀ hdR_pos.ne']
    have hp_eq : ∑ w ∈ τ, dR⁻¹ • w = p := (Finset.smul_sum).symm
    rw [← hp_eq]
    exact (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ by positivity) hsum1
      (fun w hw ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr hw))
  have hx_σ₂ : x ∈ convexHull ℝ (σ₂ : Set (Fin (d' + 2) → ℝ)) := by
    have hp₂ : p ∈ convexHull ℝ (σ₂ : Set (Fin (d' + 2) → ℝ)) :=
      convexHull_mono (by rw [h2]; exact Finset.subset_insert u₂ τ) hp_mem
    have hu₂_mem : u₂ ∈ convexHull ℝ (σ₂ : Set (Fin (d' + 2) → ℝ)) :=
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (h2 ▸ Finset.mem_insert_self u₂ τ))
    exact (convex_convexHull ℝ _) hp₂ hu₂_mem (by linarith) hε_pos.le (by ring)
  have hx_σ₁ : x ∈ convexHull ℝ (σ₁ : Set (Fin (d' + 2) → ℝ)) := by
    let wt : (Fin (d' + 2) → ℝ) → ℝ :=
      fun y ↦ if y = u₁ then ε * c else (1 - ε) * dR⁻¹ + ε * a y
    have hwt0 : ∀ y ∈ σ₁, 0 ≤ wt y := by
      intro y hy
      simp only [wt]
      split_ifs with hyu
      · positivity
      · have hyτ : y ∈ τ := by
          rw [h1, Finset.mem_insert] at hy
          exact hy.resolve_left hyu
        have habs : |a y| ≤ M := by
          have h1' : |a y| ≤ ∑ w ∈ τ, |a w| :=
            Finset.single_le_sum (fun w _ ↦ abs_nonneg (a w)) hyτ
          linarith
        have hεa : ε * |a y| ≤ (2 * dR)⁻¹ := by
          calc ε * |a y| ≤ ε * M := mul_le_mul_of_nonneg_left habs hε_pos.le
            _ = (2 * dR)⁻¹ := by
              simp only [ε]
              field_simp
        have hneg : -((2 * dR)⁻¹) ≤ ε * a y := by
          have := neg_abs_le (a y)
          nlinarith [hεa, mul_le_mul_of_nonneg_left this hε_pos.le]
        have hpos1 : (2 * dR)⁻¹ ≤ (1 - ε) * dR⁻¹ := by
          have : (2 : ℝ)⁻¹ ≤ 1 - ε := by linarith
          have hmul := mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hdR_pos.le)
          simpa [mul_inv, mul_comm] using hmul
        linarith
    have hwt_sum : ∑ y ∈ σ₁, wt y = 1 := by
      rw [h1, Finset.sum_insert hu₁]
      have hwt_u₁ : wt u₁ = ε * c := by simp [wt]
      have hwt_τ : ∑ w ∈ τ, wt w = ∑ w ∈ τ, ((1 - ε) * dR⁻¹ + ε * a w) := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hne' : w ≠ u₁ := fun h ↦ hu₁ (h ▸ hw)
        simp [wt, hne']
      rw [hwt_u₁, hwt_τ, Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul,
        ← Finset.mul_sum]
      have hcast : ((d' + 1 : ℕ) : ℝ) = dR := by simp [dR]
      rw [hcast]
      have hmul_inv : dR * ((1 - ε) * dR⁻¹) = 1 - ε := by field_simp
      rw [hmul_inv]
      nlinarith [hsum_a]
    have hx_sum : ∑ y ∈ σ₁, wt y • y = x := by
      rw [h1, Finset.sum_insert hu₁]
      have hwt_u₁ : wt u₁ = ε * c := by simp [wt]
      have hwt_τ : ∑ w ∈ τ, wt w • w = ∑ w ∈ τ, (((1 - ε) * dR⁻¹) • w + (ε * a w) • w) := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hne' : w ≠ u₁ := fun h ↦ hu₁ (h ▸ hw)
        simp [wt, hne', add_smul]
      rw [hwt_u₁, hwt_τ, Finset.sum_add_distrib, ← Finset.smul_sum]
      have hsum_a_vec : ∑ w ∈ τ, (ε * a w) • w = ε • ∑ w ∈ τ, a w • w := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ by rw [mul_smul]
      rw [hsum_a_vec]
      simp only [x, p, hu₂_eq, smul_add, smul_smul]
      abel
    rw [← hx_sum]
    exact (convex_convexHull ℝ _).sum_mem hwt0 hwt_sum
      (fun y hy ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr hy))
  have hx_τ : x ∈ convexHull ℝ (τ : Set (Fin (d' + 2) → ℝ)) := by
    have := S.inter_eq σ₁ hσ₁ σ₂ hσ₂
    rw [← Finset.coe_inter, hinter] at this
    exact this ▸ ⟨hx_σ₁, hx_σ₂⟩
  have hℓx_zero : ℓ x = 0 := by
    rw [← LinearMap.mem_ker, hker]
    exact convexHull_min Submodule.subset_span (Submodule.span ℝ _).convex hx_τ
  have hℓp_zero : ℓ p = 0 := by
    rw [← LinearMap.mem_ker, hker]
    exact convexHull_min Submodule.subset_span (Submodule.span ℝ _).convex hp_mem
  have hℓx_pos : 0 < ℓ x := by
    simp only [x, map_add, map_smul, smul_eq_mul, hℓp_zero, mul_zero, zero_add]
    exact mul_pos hε_pos hℓ₂
  linarith

/-- A `(d - 1)`-face `τ` of a simplicial subdivision `S` of `Δ^d` belongs to `1` `d`-simplex of `S`
if `τ` lies in a boundary facet `{x | x i = 0}` of `Δ^d`, and to `2` `d`-simplices otherwise. -/
theorem card_simplices_containing_facet {d' : ℕ}
    (S : SimplicialSubdivision (stdSimplexVert (d' + 1)))
    {σ₀ τ : Finset (Fin (d' + 2) → ℝ)} (hσ₀ : σ₀ ∈ S.simplices)
    (hτσ₀ : τ ⊆ σ₀) (hcard : τ.card = d' + 1) :
    (S.simplices.filter (fun σ ↦ τ ⊆ σ)).card =
      if (∃ i : Fin (d' + 2), ∀ w ∈ τ, w i = 0) then 1 else 2 := by
  classical
  obtain ⟨ℓ, hℓ_ne, hker⟩ := exists_facet_functional S hσ₀ hτσ₀ hcard
  have hex_extra : ∀ σ ∈ S.simplices, τ ⊆ σ → ∃ u, σ = insert u τ ∧ u ∉ τ := by
    intro σ hσ hτσ
    have hdiff : (σ \ τ).card = 1 := by
      rw [Finset.card_sdiff_of_subset hτσ, S.card_eq σ hσ, hcard]
      omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hdiff
    have hu_mem : u ∈ σ \ τ := hu ▸ Finset.mem_singleton_self u
    rw [Finset.mem_sdiff] at hu_mem
    refine ⟨u, ?_, hu_mem.2⟩
    ext y
    simp only [Finset.mem_insert]
    constructor
    · intro hy
      by_cases hyτ : y ∈ τ
      · exact Or.inr hyτ
      · have : y ∈ σ \ τ := Finset.mem_sdiff.mpr ⟨hy, hyτ⟩
        rw [hu, Finset.mem_singleton] at this
        exact Or.inl this
    · rintro (rfl | hy)
      · exact hu_mem.1
      · exact hτσ hy
  obtain ⟨u₀, hσ₀_eq, hu₀τ⟩ := hex_extra σ₀ hσ₀ hτσ₀
  have hℓu₀_ne : ℓ u₀ ≠ 0 :=
    facet_functional_ne_zero S hσ₀ hτσ₀ (hσ₀_eq ▸ Finset.mem_insert_self _ _) hu₀τ hker
  wlog hℓu₀_pos : 0 < ℓ u₀ generalizing ℓ
  · have hneg_pos : 0 < (-ℓ) u₀ := by
      simp only [LinearMap.neg_apply]
      have : ℓ u₀ < 0 := lt_of_le_of_ne (not_lt.mp hℓu₀_pos) hℓu₀_ne
      linarith
    have hneg_ne : -ℓ ≠ 0 := neg_ne_zero.mpr hℓ_ne
    have hneg_ker : LinearMap.ker (-ℓ) = Submodule.span ℝ (τ : Set (Fin (d' + 2) → ℝ)) := by
      rw [← hker]
      ext x
      simp [LinearMap.mem_ker]
    exact this (-ℓ) hneg_ne hneg_ker (neg_ne_zero.mpr hℓu₀_ne) hneg_pos
  split_ifs with hbdry
  · obtain ⟨i₀, hi₀⟩ := hbdry
    have hker_proj : LinearMap.ker ℓ = LinearMap.ker (LinearMap.proj (R := ℝ) i₀) := by
      have hle : Submodule.span ℝ (τ : Set (Fin (d' + 2) → ℝ)) ≤
          LinearMap.ker (LinearMap.proj (R := ℝ) i₀) :=
        Submodule.span_le.mpr fun w hw ↦ hi₀ w hw
      have hproj_ne : (LinearMap.proj (R := ℝ) i₀ : (Fin (d' + 2) → ℝ) →ₗ[ℝ] ℝ) ≠ 0 := by
        intro h0
        have := LinearMap.congr_fun h0 (Pi.single i₀ (1 : ℝ))
        simp at this
      have hdim_τ : Module.finrank ℝ (Submodule.span ℝ (τ : Set (Fin (d' + 2) → ℝ))) + 1 =
          d' + 2 := by
        have hτ_sum : ∀ w ∈ τ, ∑ i, w i = 1 := fun w hw ↦
          (mem_convexHull_stdSimplexVert_iff.mp
            (S.vertices_subset_convexHull (S.mem_vertices_iff.mpr ⟨σ₀, hσ₀, hτσ₀ hw⟩))).2
        have hτ_ind : AffineIndependent ℝ ((↑) : τ → Fin (d' + 2) → ℝ) := by
          have hcomp : ((↑) : τ → Fin (d' + 2) → ℝ) =
              ((↑) : σ₀ → Fin (d' + 2) → ℝ) ∘ Set.inclusion hτσ₀ := rfl
          rw [hcomp]
          exact (S.indep σ₀ hσ₀).comp_embedding ⟨Set.inclusion hτσ₀, Set.inclusion_injective hτσ₀⟩
        have hlin := linearIndependent_of_affineIndependent_sum_one hτ_sum hτ_ind
        have hrange : (τ : Set (Fin (d' + 2) → ℝ)) = Set.range ((↑) : τ → Fin (d' + 2) → ℝ) := by
          simp
        rw [hrange, finrank_span_eq_card hlin, Fintype.card_coe, hcard]
      rw [hker, (ker_eq_of_finrank_eq_pred hdim_τ hproj_ne hle).symm]
    have hu₀_i₀_pos : 0 < u₀ i₀ := by
      have hu₀_nn : 0 ≤ u₀ i₀ :=
        (mem_convexHull_stdSimplexVert_iff.mp (S.vertices_subset_convexHull
          (S.mem_vertices_iff.mpr ⟨σ₀, hσ₀, hσ₀_eq ▸ Finset.mem_insert_self _ _⟩))).1 i₀
      have hu₀_ne : u₀ i₀ ≠ 0 := by
        intro h0
        have : u₀ ∈ LinearMap.ker ℓ := hker_proj.symm ▸ h0
        exact hℓu₀_pos.ne' this
      exact lt_of_le_of_ne hu₀_nn (Ne.symm hu₀_ne)
    have hℓ_formula : ∀ x : Fin (d' + 2) → ℝ, ℓ x = (ℓ u₀ / u₀ i₀) * x i₀ := by
      intro x
      have hdiff : x - (x i₀ / u₀ i₀) • u₀ ∈ LinearMap.ker (LinearMap.proj (R := ℝ) i₀) := by
        simp only [LinearMap.mem_ker, map_sub, map_smul, LinearMap.proj_apply, smul_eq_mul]
        field_simp
        ring
      have hker' : ℓ (x - (x i₀ / u₀ i₀) • u₀) = 0 := by
        rw [← LinearMap.mem_ker, hker_proj]
        exact hdiff
      simp only [map_sub, map_smul, smul_eq_mul] at hker'
      have : ℓ x = (x i₀ / u₀ i₀) * ℓ u₀ := sub_eq_zero.mp hker'
      rw [this]
      ring
    have hfilt_eq : S.simplices.filter (fun σ ↦ τ ⊆ σ) = {σ₀} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hσ, hτσ⟩
        obtain ⟨u, hσ_eq, huτ⟩ := hex_extra σ hσ hτσ
        have hℓu_ne : ℓ u ≠ 0 :=
          facet_functional_ne_zero S hσ hτσ (hσ_eq ▸ Finset.mem_insert_self _ _) huτ hker
        have hu_nn : 0 ≤ u i₀ :=
          (mem_convexHull_stdSimplexVert_iff.mp (S.vertices_subset_convexHull
            (S.mem_vertices_iff.mpr ⟨σ, hσ, hσ_eq ▸ Finset.mem_insert_self _ _⟩))).1 i₀
        have hℓu_nn : 0 ≤ ℓ u := by
          rw [hℓ_formula u]
          exact mul_nonneg (div_nonneg hℓu₀_pos.le hu₀_i₀_pos.le) hu_nn
        have hℓu_pos : 0 < ℓ u := lt_of_le_of_ne hℓu_nn (Ne.symm hℓu_ne)
        exact (unique_simplex_on_pos_side S hcard hker hσ₀ hσ hσ₀_eq hu₀τ hℓu₀_pos
          hσ_eq hℓu_pos).symm
      · rintro rfl
        exact ⟨hσ₀, hτσ₀⟩
    rw [hfilt_eq, Finset.card_singleton]
  · push Not at hbdry
    let dR : ℝ := (d' + 1 : ℝ)
    have hdR_pos : 0 < dR := by positivity
    let p : Fin (d' + 2) → ℝ := dR⁻¹ • ∑ w ∈ τ, w
    have hp_pos : ∀ i : Fin (d' + 2), 0 < p i := by
      intro i
      obtain ⟨w₀, hw₀, hw₀_ne⟩ := hbdry i
      have hw_nn : ∀ w ∈ τ, 0 ≤ w i := fun w hw ↦
        (mem_convexHull_stdSimplexVert_iff.mp (S.vertices_subset_convexHull
          (S.mem_vertices_iff.mpr ⟨σ₀, hσ₀, hτσ₀ hw⟩))).1 i
      have hw₀_pos : 0 < w₀ i := lt_of_le_of_ne (hw_nn w₀ hw₀) (Ne.symm hw₀_ne)
      have hsum_pos : 0 < ∑ w ∈ τ, w i :=
        lt_of_lt_of_le hw₀_pos (Finset.single_le_sum hw_nn hw₀)
      simp only [p, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      exact mul_pos (inv_pos.mpr hdR_pos) hsum_pos
    have hp_sum : ∑ i, p i = 1 := by
      have hτ_sum : ∀ w ∈ τ, ∑ i, w i = 1 := fun w hw ↦
        (mem_convexHull_stdSimplexVert_iff.mp (S.vertices_subset_convexHull
          (S.mem_vertices_iff.mpr ⟨σ₀, hσ₀, hτσ₀ hw⟩))).2
      simp only [p, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∑ w ∈ τ, ∑ i : Fin (d' + 2), w i = dR := by
        rw [Finset.sum_congr rfl fun w hw ↦ hτ_sum w hw, Finset.sum_const, hcard, nsmul_eq_mul,
          mul_one]
        simp [dR]
      rw [this, inv_mul_cancel₀ hdR_pos.ne']
    have hℓp : ℓ p = 0 := by
      rw [← LinearMap.mem_ker, hker]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun w hw ↦ Submodule.subset_span hw)
    let z : Fin (d' + 2) → ℝ := p - u₀
    have hz_sum : ∑ i, z i = 0 := by
      have hu₀_sum : ∑ i, u₀ i = 1 :=
        (mem_convexHull_stdSimplexVert_iff.mp (S.vertices_subset_convexHull
          (S.mem_vertices_iff.mpr ⟨σ₀, hσ₀, hσ₀_eq ▸ Finset.mem_insert_self _ _⟩))).2
      simp [z, Finset.sum_sub_distrib, hp_sum, hu₀_sum]
    have hℓz : ℓ z < 0 := by
      simp only [z, map_sub, hℓp, zero_sub]
      linarith
    let pmin : ℝ := Finset.univ.inf' Finset.univ_nonempty p
    have hpmin_pos : 0 < pmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hp_pos i
    let znorm : ℝ := 1 + ∑ i : Fin (d' + 2), |z i|
    have hznorm_pos : 0 < znorm := by
      have : 0 ≤ ∑ i : Fin (d' + 2), |z i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
      linarith
    let δ₀ : ℝ := pmin / znorm
    have hδ₀_pos : 0 < δ₀ := div_pos hpmin_pos hznorm_pos
    let xSeq : ℕ → Fin (d' + 2) → ℝ := fun k ↦ p + (δ₀ / (k + 1 : ℝ)) • z
    have hxSeq_mem : ∀ k : ℕ, xSeq k ∈ convexHull ℝ (Set.range (stdSimplexVert (d' + 1))) := by
      intro k
      rw [mem_convexHull_stdSimplexVert_iff]
      refine ⟨fun i ↦ ?_, ?_⟩
      · simp only [xSeq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hpi : pmin ≤ p i := Finset.inf'_le p (Finset.mem_univ i)
        have hzi : |z i| ≤ znorm := by
          have := Finset.single_le_sum (fun j _ ↦ abs_nonneg (z j)) (Finset.mem_univ i)
          linarith
        have htk : δ₀ / (k + 1 : ℝ) ≤ δ₀ := div_le_self hδ₀_pos.le (by linarith)
        have htk_nn : 0 ≤ δ₀ / (k + 1 : ℝ) := by positivity
        have hprod : (δ₀ / (k + 1 : ℝ)) * |z i| ≤ pmin := by
          calc (δ₀ / (k + 1 : ℝ)) * |z i| ≤ δ₀ * znorm :=
                mul_le_mul htk hzi (abs_nonneg _) hδ₀_pos.le
            _ = pmin := div_mul_cancel₀ pmin hznorm_pos.ne'
        have hneg := neg_abs_le (z i)
        nlinarith [mul_le_mul_of_nonneg_left hneg htk_nn]
      · simp only [xSeq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hp_sum, hz_sum, mul_zero, add_zero]
    have hex_σ : ∀ k : ℕ,
        ∃ σ : S.simplices, xSeq k ∈ convexHull ℝ (σ.1 : Set (Fin (d' + 2) → ℝ)) := by
      intro k
      have hk := hxSeq_mem k
      rw [← S.cover] at hk
      obtain ⟨σ, hσ, hxσ⟩ := Set.mem_iUnion₂.mp hk
      exact ⟨⟨σ, hσ⟩, hxσ⟩
    choose fσ hfσ using hex_σ
    obtain ⟨⟨σ₁, hσ₁⟩, hinf⟩ := Finite.exists_infinite_fiber fσ
    have hinfSet : (fσ ⁻¹' {⟨σ₁, hσ₁⟩}).Infinite := Set.infinite_coe_iff.mp hinf
    have hp_σ₁ : p ∈ convexHull ℝ (σ₁ : Set (Fin (d' + 2) → ℝ)) := by
      have hclosed : IsClosed (convexHull ℝ (σ₁ : Set (Fin (d' + 2) → ℝ))) :=
        (σ₁.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
      have hlim : Filter.Tendsto xSeq Filter.atTop (nhds p) := by
        have hzero : Filter.Tendsto (fun k : ℕ ↦ δ₀ / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
        simpa [xSeq] using tendsto_const_nhds.add (hzero.smul_const z)
      have hfreq : ∃ᶠ k in Filter.atTop, xSeq k ∈ convexHull ℝ (σ₁ : Set (Fin (d' + 2) → ℝ)) := by
        rw [Filter.frequently_atTop]
        intro K
        obtain ⟨k, hk_mem, hk_ge⟩ := hinfSet.exists_gt K
        exact ⟨k, hk_ge.le, by
          simpa [Set.mem_preimage, Set.mem_singleton_iff.mp hk_mem] using hfσ k⟩
      exact hclosed.mem_of_frequently_of_tendsto hfreq hlim
    have hτσ₁ : τ ⊆ σ₁ := by
      have hp_σ₀ : p ∈ convexHull ℝ (σ₀ : Set (Fin (d' + 2) → ℝ)) := by
        have hp_τ : p ∈ convexHull ℝ (τ : Set (Fin (d' + 2) → ℝ)) := by
          have hsum1 : ∑ _w ∈ τ, dR⁻¹ = 1 := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
            have hcast : ((d' + 1 : ℕ) : ℝ) = dR := by simp [dR]
            rw [hcast, mul_inv_cancel₀ hdR_pos.ne']
          rw [show p = ∑ w ∈ τ, dR⁻¹ • w from Finset.smul_sum]
          exact (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ by positivity) hsum1
            (fun w hw ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr hw))
        exact convexHull_mono hτσ₀ hp_τ
      have hp_inter : p ∈ convexHull ℝ ((σ₀ ∩ σ₁ : Finset _) : Set (Fin (d' + 2) → ℝ)) := by
        rw [Finset.coe_inter, ← S.inter_eq σ₀ hσ₀ σ₁ hσ₁]
        exact ⟨hp_σ₀, hp_σ₁⟩
      rw [Finset.convexHull_eq] at hp_inter
      obtain ⟨w, -, hwsum, hweq⟩ := hp_inter
      let f₁ : (Fin (d' + 2) → ℝ) → ℝ := fun y ↦ if y ∈ τ then dR⁻¹ else 0
      let f₂ : (Fin (d' + 2) → ℝ) → ℝ := fun y ↦ if y ∈ σ₀ ∩ σ₁ then w y else 0
      have hf₁_sum : ∑ y ∈ σ₀, f₁ y = 1 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hτσ₀,
          Finset.sum_const, hcard, nsmul_eq_mul]
        have hcast : ((d' + 1 : ℕ) : ℝ) = dR := by simp [dR]
        rw [hcast, mul_inv_cancel₀ hdR_pos.ne']
      have hf₂_sum : ∑ y ∈ σ₀, f₂ y = 1 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr Finset.inter_subset_left]
        exact hwsum
      have hf₁_eq : ∑ y ∈ σ₀, f₁ y • y = p := by
        calc ∑ y ∈ σ₀, f₁ y • y
            = ∑ y ∈ σ₀, if y ∈ τ then dR⁻¹ • y else 0 :=
              Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ τ <;> simp [f₁, hy]
          _ = ∑ y ∈ τ, dR⁻¹ • y := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hτσ₀]
          _ = p := (Finset.smul_sum).symm
      have hf₂_eq : ∑ y ∈ σ₀, f₂ y • y = p := by
        calc ∑ y ∈ σ₀, f₂ y • y
            = ∑ y ∈ σ₀, if y ∈ σ₀ ∩ σ₁ then w y • y else 0 :=
              Finset.sum_congr rfl fun y _ ↦ by
                by_cases hy : y ∈ σ₀ ∩ σ₁
                · simp only [f₂, hy, ↓reduceIte]
                · simp only [f₂, hy, ↓reduceIte, zero_smul]
          _ = ∑ y ∈ σ₀ ∩ σ₁, w y • y := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr Finset.inter_subset_left]
          _ = p := by
              simpa [Finset.centerMass_eq_of_sum_1 _ (z := id) hwsum] using hweq
      have hagree := (S.indep σ₀ hσ₀).eq_of_sum_eq_sum_subtype
        (hf₁_sum.trans hf₂_sum.symm) (hf₁_eq.trans hf₂_eq.symm)
      intro y hyτ
      have hy_eq := hagree y (hτσ₀ hyτ)
      by_contra hnot
      have hnot_inter : y ∉ σ₀ ∩ σ₁ := fun h ↦ hnot (Finset.mem_inter.mp h).2
      simp only [f₁, f₂, hyτ, hnot_inter, ↓reduceIte] at hy_eq
      exact (inv_pos.mpr hdR_pos).ne' hy_eq
    obtain ⟨u₁, hσ₁_eq, hu₁τ⟩ := hex_extra σ₁ hσ₁ hτσ₁
    have hℓu₁_neg : ℓ u₁ < 0 := by
      obtain ⟨k, hk⟩ := hinfSet.nonempty
      have hxk : xSeq k ∈ convexHull ℝ (σ₁ : Set (Fin (d' + 2) → ℝ)) := by
        simpa [Set.mem_preimage, Set.mem_singleton_iff.mp hk] using hfσ k
      rw [Finset.convexHull_eq] at hxk
      obtain ⟨w, hw0, hwsum, hweq⟩ := hxk
      have hweq' : ∑ y ∈ σ₁, w y • y = xSeq k := by
        simpa [Finset.centerMass_eq_of_sum_1 _ (z := id) hwsum] using hweq
      have hℓxk : ℓ (xSeq k) = w u₁ * ℓ u₁ := by
        rw [← hweq', map_sum, hσ₁_eq, Finset.sum_insert hu₁τ]
        have hzero_τ : ∑ y ∈ τ, ℓ (w y • y) = 0 := by
          refine Finset.sum_eq_zero fun y hy ↦ ?_
          have hℓy : ℓ y = 0 := by
            rw [← LinearMap.mem_ker, hker]
            exact Submodule.subset_span hy
          rw [map_smul, hℓy, smul_zero]
        rw [hzero_τ, add_zero, map_smul, smul_eq_mul]
      have hℓxk_neg : ℓ (xSeq k) < 0 := by
        simp only [xSeq, map_add, map_smul, smul_eq_mul, hℓp, zero_add]
        exact mul_neg_of_pos_of_neg (by positivity) hℓz
      have hwu₁_nn : 0 ≤ w u₁ := hw0 u₁ (hσ₁_eq ▸ Finset.mem_insert_self _ _)
      nlinarith
    have hσ₀_ne_σ₁ : σ₀ ≠ σ₁ := by
      intro hEq
      have hu₁_in : u₁ ∈ σ₀ := hEq ▸ (hσ₁_eq ▸ Finset.mem_insert_self _ _)
      rw [hσ₀_eq, Finset.mem_insert] at hu₁_in
      rcases hu₁_in with rfl | hmem
      · linarith
      · exact hu₁τ hmem
    have hfilt_eq : S.simplices.filter (fun σ ↦ τ ⊆ σ) = {σ₀, σ₁} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hσ, hτσ⟩
        obtain ⟨u, hσ_eq, huτ⟩ := hex_extra σ hσ hτσ
        have hℓu_ne : ℓ u ≠ 0 :=
          facet_functional_ne_zero S hσ hτσ (hσ_eq ▸ Finset.mem_insert_self _ _) huτ hker
        rcases lt_or_gt_of_ne hℓu_ne with hneg | hpos
        · refine Or.inr ?_
          have hker_neg : LinearMap.ker (-ℓ) = Submodule.span ℝ (τ : Set (Fin (d' + 2) → ℝ)) := by
            rw [← hker]; ext y; simp [LinearMap.mem_ker]
          exact (unique_simplex_on_pos_side S hcard hker_neg hσ₁ hσ hσ₁_eq hu₁τ
            (by simpa using hℓu₁_neg) hσ_eq (by simpa using hneg)).symm
        · exact Or.inl (unique_simplex_on_pos_side S hcard hker hσ₀ hσ hσ₀_eq hu₀τ hℓu₀_pos
            hσ_eq hpos).symm
      · rintro (rfl | rfl)
        · exact ⟨hσ₀, hτσ₀⟩
        · exact ⟨hσ₁, hτσ₁⟩
    rw [hfilt_eq, Finset.card_pair hσ₀_ne_σ₁]

private theorem exists_forall_linearMap_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} (s : Finset ι) (L : ι → V →ₗ[ℝ] ℝ) (hL : ∀ i ∈ s, L i ≠ 0) :
    ∃ v : V, ∀ i ∈ s, L i v ≠ 0 := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert a s ha ih =>
    obtain ⟨v, hv⟩ := ih (fun i hi ↦ hL i (Finset.mem_insert_of_mem hi))
    obtain ⟨w, hw⟩ : ∃ w : V, L a w ≠ 0 := by
      by_contra h
      push Not at h
      exact hL a (Finset.mem_insert_self _ _) (LinearMap.ext h)
    let bad : Finset ℝ := (insert a s).image fun i ↦ if L i w = 0 then 0 else -(L i v) / L i w
    let t : ℝ := if h : bad.Nonempty then bad.max' h + 1 else 1
    have ht_not : t ∉ bad := by
      intro ht
      have hne : bad.Nonempty := ⟨t, ht⟩
      have hle : t ≤ bad.max' hne := Finset.le_max' bad t ht
      simp only [t, hne, ↓reduceDIte] at hle
      linarith
    refine ⟨v + t • w, fun i hi ↦ ?_⟩
    rw [map_add, map_smul, smul_eq_mul]
    by_cases hLiw : L i w = 0
    · rw [hLiw, mul_zero, add_zero]
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact False.elim (hw hLiw)
      · exact hv i his
    · intro hzero
      apply ht_not
      refine Finset.mem_image.mpr ⟨i, hi, ?_⟩
      simp only [hLiw, ↓reduceIte]
      have h1 : t * L i w = -(L i v) := by linarith
      exact ((eq_div_iff hLiw).mpr h1).symm

/-- Prepending `0 : ℝ` to a vector in `Fin (d' + 1) → ℝ`. -/
def consZero {d' : ℕ} (y : Fin (d' + 1) → ℝ) : Fin (d' + 2) → ℝ :=
  Fin.cons (0 : ℝ) y

/-- The `0`-th coordinate of `consZero y` is `0`. -/
@[simp]
theorem consZero_zero {d' : ℕ} (y : Fin (d' + 1) → ℝ) : consZero y 0 = 0 := by
  simp [consZero]

/-- The `i.succ`-th coordinate of `consZero y` is `y i`. -/
@[simp]
theorem consZero_succ {d' : ℕ} (y : Fin (d' + 1) → ℝ) (i : Fin (d' + 1)) :
    consZero y i.succ = y i := by
  simp [consZero]

/-- `Fin.tail` is a left inverse to `consZero`. -/
@[simp]
theorem tail_consZero {d' : ℕ} (y : Fin (d' + 1) → ℝ) : Fin.tail (consZero y) = y := by
  simp [consZero]

/-- `consZero (Fin.tail w) = w` whenever `w 0 = 0`. -/
theorem consZero_tail {d' : ℕ} {w : Fin (d' + 2) → ℝ} (h0 : w 0 = 0) :
    consZero (Fin.tail w) = w := by
  funext i
  refine Fin.cases ?_ (fun _ ↦ rfl) i
  exact h0.symm

/-- `consZero` is injective. -/
theorem consZero_injective {d' : ℕ} : Function.Injective (consZero (d' := d')) := by
  intro a b h
  funext i
  simpa [consZero] using congrFun h i.succ

/-- Restricting a `SimplicialSubdivision` of `Δ^{d'+1}` to the boundary facet `x 0 = 0` yields a
`SimplicialSubdivision` of `Δ^{d'}`. -/
noncomputable def restrictFacetZero {d' : ℕ}
    (S : SimplicialSubdivision (stdSimplexVert (d' + 1))) :
    SimplicialSubdivision (stdSimplexVert d') := by
  classical
  let proj (σ : Finset (Fin (d' + 2) → ℝ)) : Finset (Fin (d' + 1) → ℝ) :=
    (σ.filter fun w ↦ w 0 = 0).image Fin.tail
  let bSimps : Finset (Finset (Fin (d' + 1) → ℝ)) :=
    (S.simplices.image proj).filter fun τ' ↦ τ'.card = d' + 1
  have hproj_cons : ∀ σ, (proj σ).image consZero = σ.filter (fun w ↦ w 0 = 0) := by
    intro σ
    ext w
    simp only [proj, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨y, ⟨w', ⟨hw'σ, hw'0⟩, rfl⟩, rfl⟩
      have heq : consZero (Fin.tail w') = w' := by
        funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [consZero, hw'0]
        · rfl
      rw [heq]
      exact ⟨hw'σ, hw'0⟩
    · rintro ⟨hwσ, hw0⟩
      refine ⟨Fin.tail w, ⟨w, ⟨hwσ, hw0⟩, rfl⟩, ?_⟩
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [consZero, hw0]
      · rfl
  let Lcons : (Fin (d' + 1) → ℝ) →ₗ[ℝ] (Fin (d' + 2) → ℝ) :=
    { toFun := consZero
      map_add' := fun a b ↦ by
        funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [consZero]
      map_smul' := fun r a ↦ by
        funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [consZero] }
  let Ltail : (Fin (d' + 2) → ℝ) →ₗ[ℝ] (Fin (d' + 1) → ℝ) :=
    { toFun := Fin.tail
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcons_hull : ∀ (s : Finset (Fin (d' + 1) → ℝ)) (y : Fin (d' + 1) → ℝ),
      y ∈ convexHull ℝ (s : Set (Fin (d' + 1) → ℝ)) ↔
        consZero y ∈ convexHull ℝ ((s.image consZero : Finset _) : Set (Fin (d' + 2) → ℝ)) := by
    intro s y
    constructor
    · intro hy
      have h1 : Lcons.toAffineMap y ∈ Lcons.toAffineMap '' convexHull ℝ (s : Set _) := ⟨y, hy, rfl⟩
      rw [Lcons.toAffineMap.image_convexHull] at h1
      simpa [Lcons, Finset.coe_image] using h1
    · intro hy
      have h1 : Ltail.toAffineMap (consZero y) ∈
          Ltail.toAffineMap '' convexHull ℝ ((s.image consZero : Finset _) : Set _) := ⟨_, hy, rfl⟩
      rw [Ltail.toAffineMap.image_convexHull] at h1
      have himg : Ltail.toAffineMap '' ((s.image consZero : Finset _) : Set _) = (s : Set _) := by
        ext z
        simp only [mem_image, Finset.mem_coe, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          have : Ltail.toAffineMap (consZero w) = w := by funext i; rfl
          rwa [this]
        · intro hz
          exact ⟨consZero z, ⟨z, hz, rfl⟩, by funext i; rfl⟩
      have hy_eq : Ltail.toAffineMap (consZero y) = y := by funext i; rfl
      rw [himg, hy_eq] at h1
      exact h1
  refine
    { simplices := bSimps
      card_eq := fun τ' hτ' ↦ (Finset.mem_filter.mp hτ').2
      indep := by
        intro τ' hτ'
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hτ').1
        have hsub : (proj σ).image consZero ⊆ σ := hproj_cons σ ▸ Finset.filter_subset _ σ
        have hind_img : AffineIndependent ℝ ((↑) : (proj σ).image consZero → Fin (d' + 2) → ℝ) := by
          have hcomp : ((↑) : (proj σ).image consZero → Fin (d' + 2) → ℝ) =
              ((↑) : σ → Fin (d' + 2) → ℝ) ∘ Set.inclusion hsub := rfl
          rw [hcomp]
          exact (S.indep σ hσ).comp_embedding ⟨Set.inclusion hsub, Set.inclusion_injective hsub⟩
        rw [affineIndependent_iff_of_fintype]
        intro w hw_sum hw_wvs y
        let f : proj σ ↪ (proj σ).image consZero :=
          ⟨fun z ↦ ⟨consZero z.1, Finset.mem_image_of_mem _ z.2⟩,
            fun a b h ↦ Subtype.ext (consZero_injective (congrArg Subtype.val h))⟩
        have hind' : AffineIndependent ℝ (fun z : proj σ ↦ consZero z.1) :=
          hind_img.comp_embedding f
        have hlin_sum : ∑ z : proj σ, w z • z.1 = 0 := by
          have h := Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ
            w ((↑) : proj σ → Fin (d' + 1) → ℝ) hw_sum (0 : Fin (d' + 1) → ℝ)
          rw [Finset.weightedVSubOfPoint_apply] at h
          simpa [vsub_eq_sub, sub_zero] using h.symm.trans hw_wvs
        have hcons_sum : ∑ z : proj σ, w z • consZero z.1 = 0 := by
          have := congrArg Lcons hlin_sum
          rw [map_zero, map_sum] at this
          simpa [map_smul, Lcons] using this
        have hwvs' : Finset.univ.weightedVSub (fun z : proj σ ↦ consZero z.1) w = 0 := by
          have h := Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ
            w (fun z : proj σ ↦ consZero z.1) hw_sum (0 : Fin (d' + 2) → ℝ)
          rw [Finset.weightedVSubOfPoint_apply] at h
          rw [h]
          simpa [vsub_eq_sub, sub_zero] using hcons_sum
        exact ((affineIndependent_iff_of_fintype ℝ _).mp hind') w hw_sum hwvs' y
      cover := by
        apply Subset.antisymm
        · intro y hy
          obtain ⟨τ', hτ', hyτ'⟩ := Set.mem_iUnion₂.mp hy
          obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hτ').1
          have hsub : (proj σ).image consZero ⊆ σ := hproj_cons σ ▸ Finset.filter_subset _ σ
          have hcons_mem : consZero y ∈ convexHull ℝ (σ : Set _) :=
            convexHull_mono hsub ((hcons_hull (proj σ) y).mp hyτ')
          have hstd := mem_convexHull_stdSimplexVert_iff.mp (S.cover ▸ mem_biUnion hσ hcons_mem)
          rw [mem_convexHull_stdSimplexVert_iff]
          refine ⟨fun i ↦ by simpa [consZero] using hstd.1 i.succ, ?_⟩
          have := hstd.2
          rw [Fin.sum_univ_succ] at this
          simpa [consZero] using this
        · let U : Set (Fin (d' + 1) → ℝ) := ⋃ τ' ∈ bSimps, convexHull ℝ (τ' : Set _)
          have hU_closed : IsClosed U :=
            isClosed_biUnion_finset fun τ' _ ↦
              (τ'.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
          let small : Finset (Finset (Fin (d' + 1) → ℝ)) :=
            (S.simplices.image proj).filter fun s ↦ s.Nonempty ∧ s.card ≤ d'
          let sumMap : (Fin (d' + 1) → ℝ) →ₗ[ℝ] ℝ :=
            { toFun := fun v ↦ ∑ i : Fin (d' + 1), v i
              map_add' := fun a b ↦ by simp [Finset.sum_add_distrib]
              map_smul' := fun r a ↦ by simp [Finset.mul_sum] }
          let H0 : Submodule ℝ (Fin (d' + 1) → ℝ) := LinearMap.ker sumMap
          have hex_func : ∀ s ∈ small, ∃ ℓ : (Fin (d' + 1) → ℝ) →ₗ[ℝ] ℝ,
              Submodule.span ℝ (s : Set (Fin (d' + 1) → ℝ)) ≤ LinearMap.ker ℓ ∧
              ℓ.comp H0.subtype ≠ 0 := by
            intro s hs
            obtain ⟨hs_img, hs_ne, hs_card⟩ := Finset.mem_filter.mp hs
            obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hs_img
            have hdim : Module.finrank ℝ
                (Submodule.span ℝ ((proj σ : Set (Fin (d' + 1) → ℝ)))) < d' + 1 := by
              calc Module.finrank ℝ (Submodule.span ℝ (proj σ : Set (Fin (d' + 1) → ℝ)))
                  ≤ (proj σ).card := by
                    have h := finrank_span_le_card (R := ℝ) (proj σ : Set (Fin (d' + 1) → ℝ))
                    simpa using h
                _ < d' + 1 := by omega
            obtain ⟨ℓ, hℓ_ne, hℓ_sub⟩ := exists_linearMap_ker_ge _ hdim
            refine ⟨ℓ, hℓ_sub, ?_⟩
            intro hcomp0
            obtain ⟨w₀, hw₀⟩ := hs_ne
            have hw₀_sum : ∑ i : Fin (d' + 1), w₀ i = 1 := by
              have hw₀_mem : consZero w₀ ∈ σ := by
                have := hproj_cons σ ▸ Finset.mem_image_of_mem consZero hw₀
                exact (Finset.mem_filter.mp this).1
              have hstd := (mem_convexHull_stdSimplexVert_iff.mp
                (S.vertices_subset_convexHull (S.mem_vertices_iff.mpr ⟨σ, hσ, hw₀_mem⟩))).2
              rw [Fin.sum_univ_succ] at hstd
              simpa [consZero] using hstd
            have hℓw₀ : ℓ w₀ = 0 := hℓ_sub (Submodule.subset_span hw₀)
            apply hℓ_ne
            refine LinearMap.ext fun x ↦ ?_
            have hdiff : x - (∑ i, x i) • w₀ ∈ H0 := by
              simp only [H0, sumMap, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk,
                Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
                hw₀_sum, mul_one, sub_self]
            have h0 : ℓ (x - (∑ i, x i) • w₀) = 0 := by
              have := LinearMap.congr_fun hcomp0 ⟨_, hdiff⟩
              simpa using this
            simp only [map_sub, map_smul, hℓw₀, smul_zero, sub_zero] at h0
            exact h0
          choose func hfunc_ker hfunc_ne using hex_func
          let L : small → H0 →ₗ[ℝ] ℝ := fun s ↦ (func s.1 s.2).comp H0.subtype
          obtain ⟨v0, hv0⟩ := exists_forall_linearMap_ne_zero Finset.univ L
            (fun s _ ↦ hfunc_ne s.1 s.2)
          have hU_int : ∀ y : Fin (d' + 1) → ℝ, (∀ i, 0 < y i) → ∑ i, y i = 1 → y ∈ U := by
            intro y hy_pos hy_sum
            let ymin : ℝ := Finset.univ.inf' Finset.univ_nonempty y
            have hymin_pos : 0 < ymin :=
              (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hy_pos i
            let vnorm : ℝ := 1 + ∑ i : Fin (d' + 1), |v0.1 i|
            have hvnorm_pos : 0 < vnorm := by
              have : 0 ≤ ∑ i : Fin (d' + 1), |v0.1 i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
              linarith
            let δ : ℝ := ymin / vnorm
            have hδ_pos : 0 < δ := div_pos hymin_pos hvnorm_pos
            let badRoots : Finset ℝ :=
              small.attach.image fun s ↦ -(func s.1 s.2 y) / (func s.1 s.2 v0.1)
            have hex_good : ∀ k : ℕ, ∃ t : ℝ, 0 < t ∧ t < δ / (k + 1 : ℝ) ∧ t ∉ badRoots := by
              intro k
              have hbound_pos : 0 < δ / (k + 1 : ℝ) := by positivity
              let seq : ℕ → ℝ := fun m ↦ (δ / (k + 1 : ℝ)) / (m + 2 : ℝ)
              have hseq_inj : Function.Injective seq := by
                intro a b hab
                have hdiv : (a : ℝ) + 2 = (b : ℝ) + 2 := by
                  have h1 := div_eq_div_iff (show (a : ℝ) + 2 ≠ 0 by positivity)
                    (show (b : ℝ) + 2 ≠ 0 by positivity) |>.mp hab
                  have h2 := mul_left_cancel₀ hbound_pos.ne' h1
                  exact h2.symm
                exact Nat.cast_injective (R := ℝ) (by linarith)
              obtain ⟨_, ⟨m, rfl⟩, hm_not⟩ :=
                (Set.infinite_range_of_injective hseq_inj).exists_notMem_finset badRoots
              refine ⟨seq m, by positivity, ?_, hm_not⟩
              exact div_lt_self hbound_pos (by linarith)
            choose tSeq ht_pos ht_lt ht_not using hex_good
            have ht_mem_U : ∀ k : ℕ, y + tSeq k • v0.1 ∈ U := by
              intro k
              let yk := y + tSeq k • v0.1
              have hyk_std : yk ∈ convexHull ℝ (Set.range (stdSimplexVert d')) := by
                rw [mem_convexHull_stdSimplexVert_iff]
                refine ⟨fun i ↦ ?_, ?_⟩
                · simp only [yk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                  have hyi : ymin ≤ y i := Finset.inf'_le y (Finset.mem_univ i)
                  have hvi : |v0.1 i| ≤ vnorm := by
                    have := Finset.single_le_sum (fun j _ ↦ abs_nonneg (v0.1 j)) (Finset.mem_univ i)
                    linarith
                  have htk_le : tSeq k ≤ δ :=
                    (ht_lt k).le.trans (div_le_self hδ_pos.le (by linarith))
                  have hprod : tSeq k * |v0.1 i| ≤ ymin := by
                    calc tSeq k * |v0.1 i| ≤ δ * vnorm :=
                          mul_le_mul htk_le hvi (abs_nonneg _) hδ_pos.le
                      _ = ymin := div_mul_cancel₀ ymin hvnorm_pos.ne'
                  have hneg := neg_abs_le (v0.1 i)
                  nlinarith [mul_le_mul_of_nonneg_left hneg (ht_pos k).le]
                · have hv0_sum : ∑ i : Fin (d' + 1), v0.1 i = 0 := v0.2
                  simp [yk, Finset.sum_add_distrib, ← Finset.mul_sum, hy_sum, hv0_sum]
              have hcons_std :
                  consZero yk ∈ convexHull ℝ (Set.range (stdSimplexVert (d' + 1))) := by
                rw [mem_convexHull_stdSimplexVert_iff]
                obtain ⟨h0, hs⟩ := mem_convexHull_stdSimplexVert_iff.mp hyk_std
                refine ⟨fun i ↦ Fin.cases le_rfl (fun j ↦ h0 j) i, ?_⟩
                rw [Fin.sum_univ_succ]
                simpa [consZero] using hs
              rw [← S.cover] at hcons_std
              obtain ⟨σ, hσ, hmemσ⟩ := Set.mem_iUnion₂.mp hcons_std
              have hmem_filt : consZero yk ∈
                  convexHull ℝ ((σ.filter fun w ↦ w 0 = 0 : Finset _) : Set _) := by
                rw [Finset.convexHull_eq] at hmemσ ⊢
                obtain ⟨w, hw0, hwsum, hweq⟩ := hmemσ
                have hweq' : ∑ z ∈ σ, w z • z = consZero yk := by
                  simpa [Finset.centerMass_eq_of_sum_1 _ (z := id) hwsum] using hweq
                have hzero_pos : ∀ z ∈ σ, z 0 ≠ 0 → w z = 0 := by
                  intro z hz hz0
                  have hz_nn : 0 ≤ z 0 :=
                    (mem_convexHull_stdSimplexVert_iff.mp (S.vertices_subset_convexHull
                      (S.mem_vertices_iff.mpr ⟨σ, hσ, hz⟩))).1 0
                  have hz_pos : 0 < z 0 := lt_of_le_of_ne hz_nn (Ne.symm hz0)
                  have h0coord := congrFun hweq' 0
                  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, consZero,
                    Fin.cons_zero] at h0coord
                  have hnn : ∀ u ∈ σ, 0 ≤ w u * u 0 := fun u hu ↦
                    mul_nonneg (hw0 u hu)
                      ((mem_convexHull_stdSimplexVert_iff.mp (S.vertices_subset_convexHull
                        (S.mem_vertices_iff.mpr ⟨σ, hσ, hu⟩))).1 0)
                  have hprod0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0coord z hz
                  exact (mul_eq_zero.mp hprod0).resolve_right hz_pos.ne'
                have hfsum : ∑ z ∈ σ.filter (fun z ↦ z 0 = 0), w z = 1 := by
                  rw [← hwsum]
                  exact Finset.sum_subset (Finset.filter_subset _ _) fun z hz hnot ↦
                    hzero_pos z hz (by simpa [hz] using hnot)
                refine ⟨w, fun z hz ↦ hw0 z (Finset.filter_subset _ _ hz), hfsum, ?_⟩
                have hfeq : ∑ z ∈ σ.filter (fun z ↦ z 0 = 0), w z • z = consZero yk := by
                  rw [← hweq']
                  exact Finset.sum_subset (Finset.filter_subset _ _) fun z hz hnot ↦ by
                    rw [hzero_pos z hz (by simpa [hz] using hnot), zero_smul]
                simpa [Finset.centerMass_eq_of_sum_1 _ (z := id) hfsum] using hfeq
              have hyk_proj : yk ∈ convexHull ℝ (proj σ : Set _) := by
                rw [hcons_hull, hproj_cons]
                exact hmem_filt
              have hne_proj : (proj σ).Nonempty := by
                by_contra hempty
                rw [Finset.not_nonempty_iff_eq_empty] at hempty
                simp [hempty] at hyk_proj
              have hcard_le : (proj σ).card ≤ d' + 1 := by
                have hsub : (proj σ).image consZero ⊆ σ := hproj_cons σ ▸ Finset.filter_subset _ σ
                have hind_img : AffineIndependent ℝ
                    ((↑) : (proj σ).image consZero → Fin (d' + 2) → ℝ) := by
                  have hcomp : ((↑) : (proj σ).image consZero → Fin (d' + 2) → ℝ) =
                      ((↑) : σ → Fin (d' + 2) → ℝ) ∘ Set.inclusion hsub := rfl
                  rw [hcomp]
                  exact (S.indep σ hσ).comp_embedding
                    ⟨Set.inclusion hsub, Set.inclusion_injective hsub⟩
                have hsum_img : ∀ w ∈ (proj σ).image consZero, ∑ i, w i = 1 := fun w hw ↦
                  (mem_convexHull_stdSimplexVert_iff.mp (S.vertices_subset_convexHull
                    (S.mem_vertices_iff.mpr ⟨σ, hσ, hsub hw⟩))).2
                have hlin := linearIndependent_of_affineIndependent_sum_one hsum_img hind_img
                let p0 : (Fin (d' + 2) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (0 : Fin (d' + 2))
                have hsub_ker : Submodule.span ℝ
                    (((proj σ).image consZero : Finset (Fin (d' + 2) → ℝ)) :
                      Set (Fin (d' + 2) → ℝ)) ≤ LinearMap.ker p0 := by
                  refine Submodule.span_le.mpr ?_
                  intro w hw
                  obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
                  simp [p0, consZero]
                have hker_dim : Module.finrank ℝ (LinearMap.ker p0) = d' + 1 := by
                  have hrn := LinearMap.finrank_range_add_finrank_ker p0
                  have hrange : Module.finrank ℝ (LinearMap.range p0) = 1 := by
                    have hsurj : LinearMap.range p0 = ⊤ :=
                      LinearMap.range_eq_top.mpr fun r ↦ ⟨Pi.single 0 r, by simp [p0]⟩
                    rw [hsurj, finrank_top, Module.finrank_self]
                  rw [Module.finrank_fin_fun, hrange] at hrn
                  omega
                have hspan_card : Module.finrank ℝ
                    (Submodule.span ℝ
                      (((proj σ).image consZero : Finset (Fin (d' + 2) → ℝ)) :
                        Set (Fin (d' + 2) → ℝ))) =
                    (proj σ).card := by
                  have hrange :
                      (((proj σ).image consZero : Finset (Fin (d' + 2) → ℝ)) :
                        Set (Fin (d' + 2) → ℝ)) =
                      Set.range ((↑) : (proj σ).image consZero → Fin (d' + 2) → ℝ) := by
                    ext x; simp
                  rw [hrange, finrank_span_eq_card hlin, Fintype.card_coe,
                    Finset.card_image_of_injective _ consZero_injective]
                have hle := Submodule.finrank_mono hsub_ker
                omega
              have hcard_not_le : ¬ (proj σ).card ≤ d' := by
                intro hle
                have hsm : proj σ ∈ small := Finset.mem_filter.mpr
                  ⟨Finset.mem_image_of_mem proj hσ, hne_proj, hle⟩
                have hyk_span : yk ∈ Submodule.span ℝ (proj σ : Set _) :=
                  convexHull_min Submodule.subset_span (Submodule.span ℝ _).convex hyk_proj
                have hzero : func (proj σ) hsm yk = 0 := hfunc_ker (proj σ) hsm hyk_span
                simp only [yk, map_add, map_smul, smul_eq_mul] at hzero
                have hne_v : func (proj σ) hsm v0.1 ≠ 0 := by
                  simpa [L] using hv0 ⟨proj σ, hsm⟩ (Finset.mem_univ _)
                apply ht_not k
                refine Finset.mem_image.mpr ⟨⟨proj σ, hsm⟩, Finset.mem_attach _ _, ?_⟩
                have h1 : tSeq k * func (proj σ) hsm v0.1 = -(func (proj σ) hsm y) := by linarith
                exact ((eq_div_iff hne_v).mpr h1).symm
              have hcard_eq : (proj σ).card = d' + 1 := by omega
              have hmem_bSimps : proj σ ∈ bSimps :=
                Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem proj hσ, hcard_eq⟩
              exact mem_biUnion hmem_bSimps hyk_proj
            have hlim : Filter.Tendsto (fun k : ℕ ↦ y + tSeq k • v0.1) Filter.atTop (nhds y) := by
              have ht_lim : Filter.Tendsto tSeq Filter.atTop (nhds 0) := by
                refine squeeze_zero (fun k ↦ (ht_pos k).le) (fun k ↦ (ht_lt k).le) ?_
                exact tendsto_const_nhds.div_atTop
                  (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
              simpa using tendsto_const_nhds.add (ht_lim.smul_const v0.1)
            exact hU_closed.mem_of_tendsto hlim (Filter.Eventually.of_forall ht_mem_U)
          intro y hy
          obtain ⟨hy0, hysum⟩ := mem_convexHull_stdSimplexVert_iff.mp hy
          let bary : Fin (d' + 1) → ℝ := fun _ ↦ (d' + 1 : ℝ)⁻¹
          have hbary_pos : ∀ i, 0 < bary i := fun _ ↦ by positivity
          have hbary_sum : ∑ i, bary i = 1 := by
            simp [bary, mul_inv_cancel₀ (show (d' + 1 : ℝ) ≠ 0 by positivity)]
          let ySeq : ℕ → Fin (d' + 1) → ℝ :=
            fun k ↦ (1 - ((k : ℝ) + 2)⁻¹) • y + ((k : ℝ) + 2)⁻¹ • bary
          have hySeq_U : ∀ k : ℕ, ySeq k ∈ U := by
            intro k
            have ht_pos : 0 < ((k : ℝ) + 2)⁻¹ := by positivity
            have ht_lt1 : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
            refine hU_int (ySeq k) (fun i ↦ ?_) ?_
            · simp only [ySeq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              have h1 : 0 ≤ (1 - ((k : ℝ) + 2)⁻¹) * y i := mul_nonneg (by linarith) (hy0 i)
              have h2 : 0 < ((k : ℝ) + 2)⁻¹ * bary i := mul_pos ht_pos (hbary_pos i)
              linarith
            · simp only [ySeq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
                ← Finset.mul_sum, hysum, hbary_sum, mul_one]
              ring
          have hlim : Filter.Tendsto ySeq Filter.atTop (nhds y) := by
            have hzero : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
              tendsto_inv_atTop_zero.comp
                (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
            have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) - ((k : ℝ) + 2)⁻¹) Filter.atTop
                (nhds ((1 : ℝ) - 0)) := tendsto_const_nhds.sub hzero
            simpa [ySeq] using (h1.smul_const y).add (hzero.smul_const bary)
          exact hU_closed.mem_of_tendsto hlim (Filter.Eventually.of_forall hySeq_U)
      inter_eq := by
        intro τ₁' hτ₁' τ₂' hτ₂'
        obtain ⟨σ₁, hσ₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hτ₁').1
        obtain ⟨σ₂, hσ₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hτ₂').1
        apply Subset.antisymm
        · rintro y ⟨hy₁, hy₂⟩
          have h1 : consZero y ∈ convexHull ℝ (((proj σ₁).image consZero : Finset _) : Set _) :=
            (hcons_hull _ _).mp hy₁
          have h2 : consZero y ∈ convexHull ℝ (((proj σ₂).image consZero : Finset _) : Set _) :=
            (hcons_hull _ _).mp hy₂
          have hf₁ : (proj σ₁).image consZero ∈ S.toSimplicialComplex.faces := by
            refine ⟨?_, σ₁, hσ₁, hproj_cons σ₁ ▸ Finset.filter_subset _ σ₁⟩
            rw [Finset.image_nonempty]
            exact Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hτ₁').2]; omega)
          have hf₂ : (proj σ₂).image consZero ∈ S.toSimplicialComplex.faces := by
            refine ⟨?_, σ₂, hσ₂, hproj_cons σ₂ ▸ Finset.filter_subset _ σ₂⟩
            rw [Finset.image_nonempty]
            exact Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hτ₂').2]; omega)
          have hinter := S.toSimplicialComplex.inter_subset_convexHull hf₁ hf₂ ⟨h1, h2⟩
          have himg_inter :
              (((proj σ₁).image consZero : Finset (Fin (d' + 2) → ℝ)) :
                Set (Fin (d' + 2) → ℝ)) ∩
                (((proj σ₂).image consZero : Finset (Fin (d' + 2) → ℝ)) :
                  Set (Fin (d' + 2) → ℝ)) =
              (((proj σ₁ ∩ proj σ₂).image consZero : Finset (Fin (d' + 2) → ℝ)) :
                Set (Fin (d' + 2) → ℝ)) := by
            rw [← Finset.coe_inter, Finset.image_inter _ _ consZero_injective]
          rw [himg_inter] at hinter
          rw [← Finset.coe_inter]
          exact (hcons_hull (proj σ₁ ∩ proj σ₂) y).mpr hinter
        · refine subset_inter ?_ ?_
          · exact convexHull_mono (fun y hy ↦ hy.1)
          · exact convexHull_mono (fun y hy ↦ hy.2) }

/-- Characterization of the simplices of `restrictFacetZero S`. -/
theorem mem_restrictFacetZero_simplices {d' : ℕ}
    (S : SimplicialSubdivision (stdSimplexVert (d' + 1)))
    {τ' : Finset (Fin (d' + 1) → ℝ)} :
    τ' ∈ (restrictFacetZero S).simplices ↔
      (∃ σ ∈ S.simplices, (σ.filter fun w ↦ w 0 = 0).image Fin.tail = τ') ∧
        τ'.card = d' + 1 := by
  classical
  simp [restrictFacetZero]

end Papers.arxiv_2501_07036

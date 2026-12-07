module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Baris Basaran, "Rendering
   Separoid Information: Rate-Distortion Reconstruction of Convex Apartness Scenes",
   arXiv:2606.18486 (v1), https://arxiv.org/abs/2606.18486v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18486.Separoid
public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Combination
public import TauCeti.Analysis.Convex.Caratheodory

/-!
# Directional Support Channel, Orthographic Shadows, and Radon Witnesses

Formalizes Sections 4, 7, and 8 (`sec:channel`, `sec:objective`, `sec:viewpoint`) of *Rendering
Separoid Information: Rate--Distortion Reconstruction of Convex Apartness Scenes*
(`arXiv:2606.18486v1`):

1. **Polytope scenes and site bodies (`PolytopeScene`, `siteBody`)**: each site `e : E` carries a
   finite vertex family `j ↦ V e j` in `ℝ^d`, whose convex hull is bundled as a `ConvexBody` on
   `PaperLib.Geometry.Convex.SupportFunction`.
2. **Site and group support functions (`siteSupport`, `groupSupport`) and signed margin
   (`signedMargin`)**: exact vertex-maximum formula `h_e(u) = max_j ⟪v_{e,j}, u⟫`, half-space
   intersection characterization `x ∈ C_e(V) ↔ ∀ u, ⟪x, u⟫ ≤ h_e(u)`, and signed separation margin
   `s_{A,B}(u) = -h_A(u) - h_B(-u)`.
3. **Orthographic shadows (`orthographicShadow`, `groupShadow`)**: closed projection intervals
   `[-h_e(-u), h_e(u)]` along direction `u`, with disjointness implied by positive signed margin.
4. **Soundness and completeness of directional separation**:
   `disjoint_convexHull_of_signedMargin_pos` (positive margin certifies disjoint convex hulls)
   and `exists_unit_signedMargin_pos_of_disjoint` (disjoint convex hulls admit a unit
   separating direction with strictly positive margin via Hahn--Banach separation).
5. **Barycentric Radon witness equivalence
   (`not_disjoint_convexHull_iff_exists_barycentric_witness`)**:
   non-disjointness of grouped convex hulls holds if and only if there exist joint barycentric
   weights `α : A → J → ℝ` and `β : B → J → ℝ` witnessing a common point in both hulls.

## Main declarations

* `Papers.arxiv_2606_18486.PolytopeScene`, `Papers.arxiv_2606_18486.siteBody`,
  `Papers.arxiv_2606_18486.polytopeApartnessTable`.
* `Papers.arxiv_2606_18486.siteSupport`, `Papers.arxiv_2606_18486.siteSupport_eq_sup'`,
  `Papers.arxiv_2606_18486.mem_siteBody_iff_forall_inner_le`.
* `Papers.arxiv_2606_18486.groupSupport`, `Papers.arxiv_2606_18486.signedMargin`,
  `Papers.arxiv_2606_18486.signedMargin_swap_neg`.
* `Papers.arxiv_2606_18486.orthographicShadow`, `Papers.arxiv_2606_18486.groupShadow`.
* `Papers.arxiv_2606_18486.disjoint_convexHull_of_signedMargin_pos`,
  `Papers.arxiv_2606_18486.exists_unit_signedMargin_pos_of_disjoint`.
* `Papers.arxiv_2606_18486.not_disjoint_convexHull_iff_exists_barycentric_witness`.

## Source correspondence

* `main.tex` (`arXiv:2606.18486v1`), Sections 4, 7, and 8,
  Equation `\label{eq:margin}`, and the Radon witness characterization in `\label{sec:objective}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18486

section PolytopeBodies

/-- A polytope scene assigning a finite family of vertices `j ↦ V e j` in Euclidean space to
each site `e`. -/
abbrev PolytopeScene (E J : Type*) (d : ℕ) :=
  E → J → EuclideanSpace ℝ (Fin d)

/-- The convex polytope `conv {V e j | j ∈ J}` associated to site `e` in a polytope scene `V`,
bundled as a compact convex body. -/
@[expose] noncomputable def siteBody {E J : Type*} {d : ℕ} (V : PolytopeScene E J d)
    [Fintype J] [Nonempty J] (e : E) : ConvexBody (EuclideanSpace ℝ (Fin d)) where
  carrier := convexHull ℝ (Set.range (V e))
  convex' := convex_convexHull ℝ (Set.range (V e))
  isCompact' := IsCompact.convexHull (Set.finite_range (V e)).isCompact
  nonempty' := (Set.range_nonempty (V e)).convexHull

/-- Definitional unfolding of the underlying carrier set of `siteBody V e`. -/
theorem coe_siteBody {E J : Type*} {d : ℕ} (V : PolytopeScene E J d)
    [Fintype J] [Nonempty J] (e : E) :
    (siteBody V e : Set (EuclideanSpace ℝ (Fin d))) = convexHull ℝ (Set.range (V e)) :=
  rfl

/-- Every generating vertex `V e j` belongs to `siteBody V e`. -/
theorem vertex_mem_siteBody {E J : Type*} {d : ℕ} (V : PolytopeScene E J d)
    [Fintype J] [Nonempty J] (e : E) (j : J) :
    V e j ∈ siteBody V e :=
  subset_convexHull ℝ (Set.range (V e)) (Set.mem_range_self j)

/-- The apartness table induced by a polytope scene `V`. -/
noncomputable def polytopeApartnessTable {E J : Type*} {d : ℕ} [Fintype E] [DecidableEq E]
    [Fintype J] [Nonempty J] (V : PolytopeScene E J d) : ApartnessTable E :=
  sceneApartnessTable fun e ↦ (siteBody V e : Set (EuclideanSpace ℝ (Fin d)))

end PolytopeBodies

section SupportAndMargin

/-- The directional support function `h_e(u) = sup {⟪x, u⟫ | x ∈ siteBody V e}` of site `e`
along direction `u`. -/
@[expose] noncomputable def siteSupport {E J : Type*} {d : ℕ} (V : PolytopeScene E J d)
    [Fintype J] [Nonempty J] (e : E) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (siteBody V e).innerSupportFun u

/-- Definitional unfolding of `siteSupport`. -/
theorem siteSupport_def {E J : Type*} {d : ℕ} (V : PolytopeScene E J d)
    [Fintype J] [Nonempty J] (e : E) (u : EuclideanSpace ℝ (Fin d)) :
    siteSupport V e u = (siteBody V e).innerSupportFun u :=
  rfl

/-- For a polytope site `e`, the directional support function `siteSupport V e u` equals the
maximum inner product `max_j ⟪V e j, u⟫` over its vertices. -/
theorem siteSupport_eq_sup' {E J : Type*} {d : ℕ} (V : PolytopeScene E J d)
    [Fintype J] [Nonempty J] (e : E) (u : EuclideanSpace ℝ (Fin d)) :
    siteSupport V e u = Finset.univ.sup' Finset.univ_nonempty fun j ↦ inner ℝ (V e j) u := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ inner ℝ (V e j) u
  refine le_antisymm ?_ ?_
  · rw [siteSupport_def, ConvexBody.innerSupportFun_le_iff]
    have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin d) | inner ℝ x u ≤ M} := by
      intro x hx y hy a b ha hb hab
      change inner ℝ (a • x + b • y) u ≤ M
      rw [inner_add_left, inner_smul_left, inner_smul_left]
      simp only [conj_trivial]
      calc
        a * inner ℝ x u + b * inner ℝ y u ≤ a * M + b * M :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
        _ = (a + b) * M := by ring
        _ = M := by rw [hab, one_mul]
    have hsub : Set.range (V e) ⊆ {x : EuclideanSpace ℝ (Fin d) | inner ℝ x u ≤ M} := by
      rintro _ ⟨j, rfl⟩
      exact Finset.le_sup' (fun k ↦ inner ℝ (V e k) u) (Finset.mem_univ j)
    exact fun x hx ↦ convexHull_min hsub hconv hx
  · rw [Finset.sup'_le_iff]
    intro j _
    exact (siteBody V e).inner_le_innerSupportFun u (vertex_mem_siteBody V e j)

/-- Half-space intersection characterization of a site polytope: `x ∈ siteBody V e` if and only
if `⟪x, u⟫ ≤ siteSupport V e u` for every direction `u`. -/
theorem mem_siteBody_iff_forall_inner_le {E J : Type*} {d : ℕ} (V : PolytopeScene E J d)
    [Fintype J] [Nonempty J] (e : E) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ siteBody V e ↔ ∀ u : EuclideanSpace ℝ (Fin d), inner ℝ x u ≤ siteSupport V e u := by
  constructor
  · intro hx u
    exact (siteBody V e).inner_le_innerSupportFun u hx
  · intro hle
    let Kx : ConvexBody (EuclideanSpace ℝ (Fin d)) :=
      { carrier := {x}
        convex' := convex_singleton x
        isCompact' := isCompact_singleton
        nonempty' := Set.singleton_nonempty x }
    have hbody : Kx ≤ siteBody V e := by
      rw [ConvexBody.le_iff_forall_supportFun_le]
      intro f
      let u := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f
      have hf : f = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u := by
        simp [u]
      have hKx : Kx.supportFun f = inner ℝ x u := by
        rw [ConvexBody.supportFun_def]
        have himg : f '' (Kx : Set (EuclideanSpace ℝ (Fin d))) = {inner ℝ x u} := by
          ext r
          simp [Kx, hf, InnerProductSpace.toDual_apply_apply, real_inner_comm]
        rw [himg, csSup_singleton]
      rw [hKx, hf, ← ConvexBody.innerSupportFun_eq_supportFun_toDual]
      exact hle u
    exact hbody (Set.mem_singleton x)

/-- Group support function `h_A(u) = max_{a ∈ A} h_a(u)` of a non-empty site group `A` along
direction `u`. -/
noncomputable def groupSupport {E J : Type*} {d : ℕ} (V : PolytopeScene E J d)
    [Fintype J] [Nonempty J] (A : Finset E) (hA : A.Nonempty)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  A.sup' hA fun a ↦ siteSupport V a u

/-- Signed separation margin `s_{A,B}(u) = -h_A(u) - h_B(-u)` between non-empty site groups `A`
and `B` along direction `u`. -/
noncomputable def signedMargin {E J : Type*} {d : ℕ} (V : PolytopeScene E J d)
    [Fintype J] [Nonempty J] {A B : Finset E} (hA : A.Nonempty) (hB : B.Nonempty)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -groupSupport V A hA u - groupSupport V B hB (-u)

/-- Swapping the two groups and negating the direction leaves the signed margin invariant. -/
theorem signedMargin_swap_neg {E J : Type*} {d : ℕ} (V : PolytopeScene E J d)
    [Fintype J] [Nonempty J] {A B : Finset E} (hA : A.Nonempty) (hB : B.Nonempty)
    (u : EuclideanSpace ℝ (Fin d)) :
    signedMargin V hB hA (-u) = signedMargin V hA hB u := by
  simp only [signedMargin, neg_neg]
  ring

end SupportAndMargin

section OrthographicShadows

/-- The orthographic shadow `[-h_e(-u), h_e(u)]` of site `e` along direction `u`. -/
noncomputable def orthographicShadow {E J : Type*} {d : ℕ} (V : PolytopeScene E J d)
    [Fintype J] [Nonempty J] (e : E) (u : EuclideanSpace ℝ (Fin d)) : Set ℝ :=
  Set.Icc (-siteSupport V e (-u)) (siteSupport V e u)

/-- The group orthographic shadow `[-h_A(-u), h_A(u)]` of a non-empty site group `A` along
direction `u`. -/
noncomputable def groupShadow {E J : Type*} {d : ℕ} (V : PolytopeScene E J d)
    [Fintype J] [Nonempty J] (A : Finset E) (hA : A.Nonempty)
    (u : EuclideanSpace ℝ (Fin d)) : Set ℝ :=
  Set.Icc (-groupSupport V A hA (-u)) (groupSupport V A hA u)

/-- For every point `x ∈ siteBody V e`, its inner product `⟪x, u⟫` lies in the orthographic
shadow of site `e` along `u`. -/
theorem inner_mem_orthographicShadow {E J : Type*} {d : ℕ} (V : PolytopeScene E J d)
    [Fintype J] [Nonempty J] {e : E} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ siteBody V e)
    (u : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x u ∈ orthographicShadow V e u := by
  refine ⟨?_, (siteBody V e).inner_le_innerSupportFun u hx⟩
  have hneg : inner ℝ x (-u) ≤ siteSupport V e (-u) :=
    (siteBody V e).inner_le_innerSupportFun (-u) hx
  rw [inner_neg_right] at hneg
  linarith

/-- Positive signed margin `0 < signedMargin V hA hB u` implies that the group orthographic
shadows of `A` and `B` along `u` are disjoint. -/
theorem disjoint_groupShadow_of_signedMargin_pos {E J : Type*} {d : ℕ}
    (V : PolytopeScene E J d) [Fintype J] [Nonempty J] {A B : Finset E}
    (hA : A.Nonempty) (hB : B.Nonempty) {u : EuclideanSpace ℝ (Fin d)}
    (hs : 0 < signedMargin V hA hB u) :
    Disjoint (groupShadow V A hA u) (groupShadow V B hB u) := by
  rw [Set.disjoint_left]
  intro t htA htB
  have hlt : groupSupport V A hA u < -groupSupport V B hB (-u) := by
    dsimp [signedMargin] at hs
    linarith
  linarith [htA.2, htB.1]

end OrthographicShadows

section SeparationSoundnessAndCompleteness

private lemma convexHull_biUnion_siteBody_le_of_groupSupport_le {E J : Type*} {d : ℕ}
    (V : PolytopeScene E J d) [Fintype J] [Nonempty J] {A : Finset E} (hA : A.Nonempty)
    (u : EuclideanSpace ℝ (Fin d)) :
    ∀ x ∈ convexHull ℝ (⋃ a ∈ A, (siteBody V a : Set (EuclideanSpace ℝ (Fin d)))),
      inner ℝ x u ≤ groupSupport V A hA u := by
  let M := groupSupport V A hA u
  have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin d) | inner ℝ x u ≤ M} := by
    intro x hx y hy a b ha hb hab
    change inner ℝ (a • x + b • y) u ≤ M
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    calc
      a * inner ℝ x u + b * inner ℝ y u ≤ a * M + b * M :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = (a + b) * M := by ring
      _ = M := by rw [hab, one_mul]
  have hsub : (⋃ a ∈ A, (siteBody V a : Set (EuclideanSpace ℝ (Fin d)))) ⊆
      {x : EuclideanSpace ℝ (Fin d) | inner ℝ x u ≤ M} := by
    intro x hx
    simp only [Set.mem_iUnion, exists_prop] at hx
    rcases hx with ⟨a, ha, hxa⟩
    exact ((siteBody V a).inner_le_innerSupportFun u hxa).trans
      (Finset.le_sup' (fun e ↦ siteSupport V e u) ha)
  exact fun x hx ↦ convexHull_min hsub hconv hx

/-- **Directional separation soundness**: if `0 < signedMargin V hA hB u`, then the convex hulls
of the grouped site polytopes `A` and `B` are disjoint. -/
theorem disjoint_convexHull_of_signedMargin_pos {E J : Type*} {d : ℕ}
    (V : PolytopeScene E J d) [Fintype J] [Nonempty J] {A B : Finset E}
    (hA : A.Nonempty) (hB : B.Nonempty) {u : EuclideanSpace ℝ (Fin d)}
    (hs : 0 < signedMargin V hA hB u) :
    Disjoint
      (convexHull ℝ (⋃ a ∈ A, (siteBody V a : Set (EuclideanSpace ℝ (Fin d)))))
      (convexHull ℝ (⋃ b ∈ B, (siteBody V b : Set (EuclideanSpace ℝ (Fin d))))) := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  have hleA := convexHull_biUnion_siteBody_le_of_groupSupport_le V hA u x hxA
  have hleB := convexHull_biUnion_siteBody_le_of_groupSupport_le V hB (-u) x hxB
  rw [inner_neg_right] at hleB
  dsimp [signedMargin] at hs
  linarith

/-- **Directional separation completeness**: if the convex hulls of the grouped site polytopes
`A` and `B` are disjoint, then there exists a unit direction `u` with strictly positive signed
separation margin `0 < signedMargin V hA hB u`. -/
theorem exists_unit_signedMargin_pos_of_disjoint {E J : Type*} {d : ℕ}
    (V : PolytopeScene E J d) [Fintype J] [Nonempty J] {A B : Finset E}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hdisj : Disjoint
      (convexHull ℝ (⋃ a ∈ A, (siteBody V a : Set (EuclideanSpace ℝ (Fin d)))))
      (convexHull ℝ (⋃ b ∈ B, (siteBody V b : Set (EuclideanSpace ℝ (Fin d)))))) :
    ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧ 0 < signedMargin V hA hB u := by
  let UA : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ a ∈ A, (siteBody V a : Set (EuclideanSpace ℝ (Fin d)))
  let UB : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ b ∈ B, (siteBody V b : Set (EuclideanSpace ℝ (Fin d)))
  have hUA_cpt : IsCompact UA := A.isCompact_biUnion fun a _ ↦ (siteBody V a).isCompact
  have hUB_cpt : IsCompact UB := B.isCompact_biUnion fun b _ ↦ (siteBody V b).isCompact
  obtain ⟨f, c₁, c₂, hfA, hc, hfB⟩ :=
    geometric_hahn_banach_compact_closed (convex_convexHull ℝ UA) hUA_cpt.convexHull
      (convex_convexHull ℝ UB) hUB_cpt.convexHull.isClosed hdisj
  obtain ⟨a₀, ha₀⟩ := show A.Nonempty from hA
  obtain ⟨b₀, hb₀⟩ := show B.Nonempty from hB
  obtain ⟨x₀, hx₀⟩ := (siteBody V a₀).nonempty
  obtain ⟨y₀, hy₀⟩ := (siteBody V b₀).nonempty
  have hx₀_mem : x₀ ∈ convexHull ℝ UA :=
    subset_convexHull ℝ UA (Set.mem_biUnion ha₀ hx₀)
  have hy₀_mem : y₀ ∈ convexHull ℝ UB :=
    subset_convexHull ℝ UB (Set.mem_biUnion hb₀ hy₀)
  let w : EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f
  have hf_eq : ∀ z : EuclideanSpace ℝ (Fin d), f z = inner ℝ z w := by
    intro z
    have h1 : f z = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) w) z := by
      simp [w]
    rw [h1, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hfx₀ := hfA x₀ hx₀_mem
    have hfy₀ := hfB y₀ hy₀_mem
    rw [hf_eq, hw0, inner_zero_right] at hfx₀ hfy₀
    linarith
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let u : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_norm_pos),
      inv_mul_cancel₀ hw_norm_pos.ne']
  have hinner_u : ∀ z : EuclideanSpace ℝ (Fin d), inner ℝ z u = ‖w‖⁻¹ * f z := by
    intro z
    rw [hf_eq, inner_smul_right, mul_comm]
  refine ⟨u, hu_norm, ?_⟩
  have hltA : groupSupport V A hA u < ‖w‖⁻¹ * c₁ := by
    dsimp only [groupSupport]
    rw [Finset.sup'_lt_iff]
    intro a ha
    obtain ⟨x, hx, hxu⟩ := (siteBody V a).exists_mem_inner_eq_innerSupportFun u
    have hx_mem : x ∈ convexHull ℝ UA := subset_convexHull ℝ UA (Set.mem_biUnion ha hx)
    rw [← siteSupport_def] at hxu
    rw [← hxu, hinner_u]
    exact mul_lt_mul_of_pos_left (hfA x hx_mem) (inv_pos.mpr hw_norm_pos)
  have hltB : groupSupport V B hB (-u) < -(‖w‖⁻¹ * c₂) := by
    dsimp only [groupSupport]
    rw [Finset.sup'_lt_iff]
    intro b hb
    obtain ⟨y, hy, hyu⟩ := (siteBody V b).exists_mem_inner_eq_innerSupportFun (-u)
    have hy_mem : y ∈ convexHull ℝ UB := subset_convexHull ℝ UB (Set.mem_biUnion hb hy)
    rw [← siteSupport_def] at hyu
    rw [← hyu, inner_neg_right, hinner_u]
    have hmul : ‖w‖⁻¹ * c₂ < ‖w‖⁻¹ * f y :=
      mul_lt_mul_of_pos_left (hfB y hy_mem) (inv_pos.mpr hw_norm_pos)
    linarith
  dsimp [signedMargin]
  have hdiff : 0 < ‖w‖⁻¹ * (c₂ - c₁) :=
    mul_pos (inv_pos.mpr hw_norm_pos) (sub_pos.mpr hc)
  linarith

end SeparationSoundnessAndCompleteness

section BarycentricRadonWitness

private lemma mem_convexHull_range_fintype_iff {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (f : ι → E) (x : E) :
    x ∈ convexHull ℝ (Set.range f) ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∑ i, w i • f i = x) := by
  classical
  constructor
  · intro hx
    let S : Set E :=
      {y | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∑ i, w i • f i = y)}
    have hsub : Set.range f ⊆ S := by
      rintro _ ⟨i₀, rfl⟩
      refine ⟨fun i ↦ if i = i₀ then 1 else 0, ?_, ?_, ?_⟩
      · intro i
        dsimp only
        split_ifs <;> norm_num
      · simp
      · simp
    have hconv : Convex ℝ S := by
      rintro x₁ ⟨w₁, hw₁0, hw₁1, rfl⟩ x₂ ⟨w₂, hw₂0, hw₂1, rfl⟩ a b ha hb hab
      refine ⟨fun i ↦ a * w₁ i + b * w₂ i, ?_, ?_, ?_⟩
      · intro i
        exact add_nonneg (mul_nonneg ha (hw₁0 i)) (mul_nonneg hb (hw₂0 i))
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁1, hw₂1, mul_one]
        exact hab
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    exact convexHull_min hsub hconv hx
  · rintro ⟨w, hw0, hw1, rfl⟩
    exact mem_convexHull_of_exists_fintype w f hw0 hw1 (fun i ↦ Set.mem_range_self i) rfl

private lemma convexHull_biUnion_siteBody_eq_range {E J : Type*} {d : ℕ}
    (V : PolytopeScene E J d) [Fintype J] [Nonempty J] (A : Finset E) :
    convexHull ℝ (⋃ a ∈ A, (siteBody V a : Set (EuclideanSpace ℝ (Fin d)))) =
      convexHull ℝ (Set.range fun p : A × J ↦ V p.1.1 p.2) := by
  have hunion_range :
      (⋃ a ∈ A, Set.range (V a)) = Set.range fun p : A × J ↦ V p.1.1 p.2 := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, exists_prop, Prod.exists]
    constructor
    · rintro ⟨a, ha, j, rfl⟩
      exact ⟨⟨a, ha⟩, j, rfl⟩
    · rintro ⟨⟨a, ha⟩, j, rfl⟩
      exact ⟨a, ha, j, rfl⟩
  rw [← hunion_range]
  refine le_antisymm ?_ ?_
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro x hx
    simp only [Set.mem_iUnion, exists_prop, coe_siteBody] at hx
    rcases hx with ⟨a, ha, hxa⟩
    refine convexHull_mono (fun y hy ↦ ?_) hxa
    exact Set.mem_biUnion ha hy
  · refine convexHull_mono ?_
    intro x hx
    simp only [Set.mem_iUnion, exists_prop] at hx ⊢
    rcases hx with ⟨a, ha, hxa⟩
    exact ⟨a, ha, subset_convexHull ℝ _ hxa⟩

private lemma mem_convexHull_biUnion_siteBody_iff {E J : Type*} {d : ℕ}
    (V : PolytopeScene E J d) [Fintype J] [Nonempty J] (A : Finset E)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ convexHull ℝ (⋃ a ∈ A, (siteBody V a : Set (EuclideanSpace ℝ (Fin d)))) ↔
      ∃ α : A → J → ℝ,
        (∀ a j, 0 ≤ α a j) ∧ (∑ a : A, ∑ j : J, α a j = 1) ∧
        (∑ a : A, ∑ j : J, α a j • V a.1 j = x) := by
  rw [convexHull_biUnion_siteBody_eq_range, mem_convexHull_range_fintype_iff]
  constructor
  · rintro ⟨w, hw0, hw1, hwx⟩
    refine ⟨fun a j ↦ w (a, j), fun a j ↦ hw0 (a, j), ?_, ?_⟩
    · dsimp only
      rwa [← Fintype.sum_prod_type]
    · dsimp only
      rw [← Fintype.sum_prod_type (f := fun p : A × J ↦ w p • V p.1.1 p.2)]
      exact hwx
  · rintro ⟨α, hα0, hα1, hαx⟩
    refine ⟨fun p ↦ α p.1 p.2, fun p ↦ hα0 p.1 p.2, ?_, ?_⟩
    · rwa [Fintype.sum_prod_type]
    · rwa [Fintype.sum_prod_type]

/-- **Barycentric Radon witness equivalence**: the convex hulls of the grouped site polytopes
`A` and `B` fail to be disjoint if and only if there exist non-negative barycentric weights
`α : A → J → ℝ` and `β : B → J → ℝ` summing to `1` whose convex combinations coincide. -/
theorem not_disjoint_convexHull_iff_exists_barycentric_witness {E J : Type*} {d : ℕ}
    (V : PolytopeScene E J d) [Fintype J] [Nonempty J] {A B : Finset E}
    (_hA : A.Nonempty) (_hB : B.Nonempty) :
    ¬ Disjoint
      (convexHull ℝ (⋃ a ∈ A, (siteBody V a : Set (EuclideanSpace ℝ (Fin d)))))
      (convexHull ℝ (⋃ b ∈ B, (siteBody V b : Set (EuclideanSpace ℝ (Fin d))))) ↔
    ∃ (α : A → J → ℝ) (β : B → J → ℝ),
      (∀ a j, 0 ≤ α a j) ∧ (∀ b j, 0 ≤ β b j) ∧
      (∑ a : A, ∑ j : J, α a j = 1) ∧ (∑ b : B, ∑ j : J, β b j = 1) ∧
      (∑ a : A, ∑ j : J, α a j • V a.1 j = ∑ b : B, ∑ j : J, β b j • V b.1 j) := by
  rw [Set.not_disjoint_iff]
  constructor
  · rintro ⟨x, hxA, hxB⟩
    obtain ⟨α, hα0, hα1, hαx⟩ := (mem_convexHull_biUnion_siteBody_iff V A x).mp hxA
    obtain ⟨β, hβ0, hβ1, hβx⟩ := (mem_convexHull_biUnion_siteBody_iff V B x).mp hxB
    exact ⟨α, β, hα0, hβ0, hα1, hβ1, hαx.trans hβx.symm⟩
  · rintro ⟨α, β, hα0, hβ0, hα1, hβ1, heq⟩
    refine ⟨∑ a : A, ∑ j : J, α a j • V a.1 j, ?_, ?_⟩
    · exact (mem_convexHull_biUnion_siteBody_iff V A _).mpr ⟨α, hα0, hα1, rfl⟩
    · exact (mem_convexHull_biUnion_siteBody_iff V B _).mpr ⟨β, hβ0, hβ1, heq.symm⟩

end BarycentricRadonWitness

end Papers.arxiv_2606_18486

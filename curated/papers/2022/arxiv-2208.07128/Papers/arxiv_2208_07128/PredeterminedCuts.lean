module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aman Timalsina, Matthew G. Knepley,
   "Tetrahedralization of a Hexahedral Mesh", arXiv:2208.07128 (v1),
   https://arxiv.org/abs/2208.07128. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07128.CubeDefs
public import Papers.arxiv_2208_07128.CubePrismSplitting
public import Papers.arxiv_2208_07128.Defs
public import Papers.arxiv_2208_07128.FiveTetDecomposition
public import Papers.arxiv_2208_07128.SteinerDecomposition

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Predetermined Face Cuts, General Impossibility, and Isolated-Cut Errata

This module formalizes Sections 3.1.1–3.1.5 and 3.2 of Timalsina and Knepley, *Tetrahedralization
of a Hexahedral Mesh* (`arXiv:2208.07128v1`), under standard Lean axioms:

1. **64-Configuration 3-Way Trichotomy (`cubeCutConfig_trichotomy`)**:
   - Every `c : CubeCutConfig` lies in exactly one of `IsPrismDecomposable c` (44 configs),
     `HasUniformCutParity c false ∨ HasUniformCutParity c true` (2 configs), or
     `IsCubeDegenerate c` (18 configs).
2. **General Vertex-Preserving Impossibility (`isEmpty_cubeTetDecomposition_of_isCubeDegenerate`)**:
   - Every space diagonal contains `steinerCenter`, so any `CubeTetDecomposition` uses at most one
     interior space diagonal; hence every `IsCubeDegenerate c` admits no vertex-preserving
     tetrahedralization, giving `Nonempty (CubeTetDecomposition c) ↔ ¬IsCubeDegenerate c` and
     the canonical non-Steiner selector `canonicalVertexPreservingResult`.
3. **Marching Tetrahedra and Predetermined Cuts (Sections 3.1.1–3.1.4)**:
   - `IsMarchingTetConfig`, `completeSameOpp`, and `IsPartialCubeDegenerate` classify partial
     configurations across $0 \le N \le 6$ predetermined cuts, yielding the up-to-three-cut prism
     guarantee, the master $N \le 5$ prism equivalence, the general $0 \le N \le 6$ equivalence,
     the 5-tet extension characterization (`completeUniformParity`), and $N \in \{4, 5\}$ examples.
4. **Section 3.1.5 Isolated Exterior Cut Errata and Sharp Repairs**:
   - `sameOppDegenerateExample` and `isolatedCutDecomposableExample` refute both the claim that
     any same-orientation opposite pair suffices for prism decomposition and the isolated-cut
     characterization in general, while proving the sharp equivalence under
     `∀ i : Fin 3, HasDiffOppOrientation c i`.

## Source correspondence
- Sections 3.1.1–3.1.5 and 3.2, Figures 5–9, and Algorithm 2 (`Prism-Decomposition`).
-/

public section

namespace Papers.arxiv_2208_07128

open Finset Set

/-! ### 1. 64-Configuration 3-Way Trichotomy (44 + 2 + 18 = 64) -/

/-- A prism-decomposable cube cut configuration cannot have uniform cut parity. -/
theorem not_hasUniformCutParity_of_isPrismDecomposable {c : CubeCutConfig} {p : Bool}
    (hc : IsPrismDecomposable c) : ¬HasUniformCutParity c p := by
  intro hp
  rw [isPrismDecomposable_iff] at hc
  rcases hc.1 with ⟨i, hi⟩
  exact ((hasUniformCutParity_iff_all_diff c p).mp hp i).1 hi

/-- A prism-decomposable cube cut configuration is not degenerate. -/
theorem not_isCubeDegenerate_of_isPrismDecomposable {c : CubeCutConfig}
    (hc : IsPrismDecomposable c) : ¬IsCubeDegenerate c :=
  ((isPrismDecomposable_iff c).mp hc).2

/-- A cube cut configuration with uniform cut parity is not degenerate. -/
theorem not_isCubeDegenerate_of_hasUniformCutParity {c : CubeCutConfig} {p : Bool}
    (hp : HasUniformCutParity c p) : ¬IsCubeDegenerate c := by
  intro hdeg
  rw [isCubeDegenerate_iff] at hdeg
  rcases hdeg with ⟨i, j, _, _, _, hne⟩
  rw [hasUniformCutParity_iff] at hp
  exact hne ((hp (i, false)).trans (hp (j, false)).symm)

/-- A cube cut configuration with uniform cut parity is not prism-decomposable. -/
theorem not_isPrismDecomposable_of_hasUniformCutParity {c : CubeCutConfig} {p : Bool}
    (hp : HasUniformCutParity c p) : ¬IsPrismDecomposable c :=
  fun hc ↦ not_hasUniformCutParity_of_isPrismDecomposable hc hp

/-- Three-way partition of the 64 cube face-cut configurations into prism-decomposable (44),
uniform cut parity (2), and prism-degenerate (18). -/
theorem cubeCutConfig_trichotomy (c : CubeCutConfig) :
    IsPrismDecomposable c ∨
      (HasUniformCutParity c false ∨ HasUniformCutParity c true) ∨
      IsCubeDegenerate c := by
  by_cases hdeg : IsCubeDegenerate c
  · exact Or.inr (Or.inr hdeg)
  · by_cases hsame : ∃ i : Fin 3, HasSameOppOrientation c i
    · exact Or.inl ((isPrismDecomposable_iff c).mpr ⟨hsame, hdeg⟩)
    · have hdiff : ∀ i : Fin 3, HasDiffOppOrientation c i := fun i hi ↦ hsame ⟨i, hi⟩
      have hpar : ∀ i : Fin 3,
          cubeFaceCutParity (i, false) (c (i, false)) =
            cubeFaceCutParity (0, false) (c (0, false)) := by
        intro i
        by_contra hne
        exact hdeg ((isCubeDegenerate_iff c).mpr
          ⟨i, 0, fun h ↦ hne (by subst h; rfl), hdiff i, hdiff 0, hne⟩)
      have hu : HasUniformCutParity c (cubeFaceCutParity (0, false) (c (0, false))) :=
        (hasUniformCutParity_iff_all_diff c _).mpr fun i ↦ ⟨hdiff i, hpar i⟩
      cases hq : cubeFaceCutParity (0, false) (c (0, false)) with
      | false => exact Or.inr (Or.inl (Or.inl (hq ▸ hu)))
      | true => exact Or.inr (Or.inl (Or.inr (hq ▸ hu)))

/-! ### 2. General Vertex-Preserving Impossibility -/

/-- The cube center `steinerCenter = (1/2, 1/2, 1/2)` lies in the convex hull of every main
space diagonal `{v, fun i ↦ !v i}`. -/
theorem steinerCenter_mem_convexHull_spaceDiag (v : CubeVertex) :
    steinerCenter ∈ convexHull ℝ (cubeEmbed '' ({v, fun i ↦ !v i} : Set CubeVertex)) := by
  let u : CubeVertex := fun i ↦ !v i
  have hv : cubeEmbed v ∈ convexHull ℝ (cubeEmbed '' ({v, u} : Set CubeVertex)) :=
    subset_convexHull ℝ _ ⟨v, by simp, rfl⟩
  have hu : cubeEmbed u ∈ convexHull ℝ (cubeEmbed '' ({v, u} : Set CubeVertex)) :=
    subset_convexHull ℝ _ ⟨u, by simp, rfl⟩
  have hb : ∀ b : Bool,
      (if b = true then (2⁻¹ : ℝ) else 0) + (if b = false then 2⁻¹ else 0) = 2⁻¹ := by
    intro b; cases b <;> norm_num
  have hmid : (1 / 2 : ℝ) • cubeEmbed v + (1 / 2 : ℝ) • cubeEmbed u = steinerCenter := by
    apply PiLp.ext
    intro i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cubeEmbed_apply,
      steinerCenter_apply, u]
    fin_cases i <;> simp [hb]
  rw [← hmid]
  exact convex_convexHull ℝ _ hv hu (by norm_num) (by norm_num) (by norm_num)

private theorem disjoint_cubeSpaceDiagonals_aux :
    ∀ u v : CubeVertex,
      ({u, fun i ↦ !u i} : Finset CubeVertex) ≠ {v, fun i ↦ !v i} →
        ({u, fun i ↦ !u i} : Finset CubeVertex) ∩ {v, fun i ↦ !v i} = ∅ := by decide

private theorem cubeHammingDist_eq_three_iff :
    ∀ u v : CubeVertex, cubeHammingDist u v = 3 ↔ v = fun i ↦ !u i := by decide

private theorem cubeHammingDist_le_three :
    ∀ u v : CubeVertex, cubeHammingDist u v ≤ 3 := by decide

private theorem exists_cubeFaceVertices_of_cubeHammingDist_le_two :
    ∀ u v : CubeVertex, cubeHammingDist u v ≤ 2 →
      ∃ f : CubeFace, u ∈ cubeFaceVertices f ∧ v ∈ cubeFaceVertices f := by decide

private theorem cubeHammingDist_eq_one_of_mem_cubeOrigEdges :
    ∀ u v : CubeVertex, u ≠ v → ({u, v} : Finset CubeVertex) ∈ cubeOrigEdges →
      cubeHammingDist u v = 1 := by decide

private theorem exists_unique_spaceDiag_of_cubeTetDecomposition {c : CubeCutConfig}
    (D : CubeTetDecomposition c) :
    ∃ d₀ : CubeVertex, ∀ T ∈ D.tets, ∀ d ∈ cubeSpaceDiagonals, d ⊆ T →
      d = {d₀, fun i ↦ !d₀ i} := by
  have huniq : ∀ T₁ ∈ D.tets, ∀ T₂ ∈ D.tets,
      ∀ d₁ ∈ cubeSpaceDiagonals, ∀ d₂ ∈ cubeSpaceDiagonals,
        d₁ ⊆ T₁ → d₂ ⊆ T₂ → d₁ = d₂ := by
    intro T₁ hT₁ T₂ hT₂ d₁ hd₁ d₂ hd₂ hd₁T hd₂T
    by_contra hne
    rcases Finset.mem_image.mp hd₁ with ⟨v₁, _, rfl⟩
    rcases Finset.mem_image.mp hd₂ with ⟨v₂, _, rfl⟩
    have hinter := disjoint_cubeSpaceDiagonals_aux v₁ v₂ hne
    have hm₁ : steinerCenter ∈ convexHull ℝ
        (cubeEmbed '' (({v₁, fun i ↦ !v₁ i} : Finset CubeVertex) : Set CubeVertex)) := by
      simpa only [Finset.coe_insert, Finset.coe_singleton] using
        steinerCenter_mem_convexHull_spaceDiag v₁
    have hm₂ : steinerCenter ∈ convexHull ℝ
        (cubeEmbed '' (({v₂, fun i ↦ !v₂ i} : Finset CubeVertex) : Set CubeVertex)) := by
      simpa only [Finset.coe_insert, Finset.coe_singleton] using
        steinerCenter_mem_convexHull_spaceDiag v₂
    have hmem := D.inter_convexHull T₁ hT₁ T₂ hT₂ _ hd₁T _ hd₂T ⟨hm₁, hm₂⟩
    rw [hinter, Finset.coe_empty, Set.image_empty, convexHull_empty] at hmem
    exact hmem
  by_cases h : ∃ T ∈ D.tets, ∃ d ∈ cubeSpaceDiagonals, d ⊆ T
  · rcases h with ⟨T₀, hT₀, d, hd, hdT₀⟩
    rcases Finset.mem_image.mp hd with ⟨v₀, _, rfl⟩
    exact ⟨v₀, fun T hT d' hd' hd'T ↦ huniq T hT T₀ hT₀ d' hd' _ hd hd'T hdT₀⟩
  · exact ⟨fun _ ↦ false, fun T hT d hd hdT ↦ False.elim (h ⟨T, hT, d, hd, hdT⟩)⟩

private theorem not_affineIndependent_cubeFaceVertices (f : CubeFace) :
    ¬AffineIndependent ℝ
      ((↑) : ↥((cubeFaceVertices f).image cubeEmbed : Set Euclid3) → Euclid3) := by
  intro hindep
  have hindepV :
      AffineIndependent ℝ (fun v : ↥(cubeFaceVertices f : Set CubeVertex) ↦ cubeEmbed v.1) := by
    let e : ↥(cubeFaceVertices f : Set CubeVertex) ≃
        ↥((cubeFaceVertices f).image cubeEmbed : Set Euclid3) :=
      Equiv.ofBijective
        (fun v ↦ ⟨cubeEmbed v.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ v.2)⟩)
        ⟨fun _ _ h ↦ Subtype.ext (cubeEmbed_injective (Subtype.mk.inj h)), fun ⟨_, hy⟩ ↦
          let ⟨v, hv, hvy⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
          ⟨⟨v, hv⟩, Subtype.ext hvy⟩⟩
    exact hindep.comp_embedding e.toEmbedding
  rw [affineIndependent_iff_of_fintype] at hindepV
  let w' : CubeVertex → ℝ := fun v ↦ if cubeVertexParity v then 1 else -1
  let w : ↥(cubeFaceVertices f : Set CubeVertex) → ℝ := fun v ↦ w' v.1
  have hsum_aux : ∀ f' : CubeFace,
      (∑ v ∈ cubeFaceVertices f', if cubeVertexParity v then (1 : ℤ) else -1) = 0 ∧
      (∀ k : Fin 3, (∑ v ∈ cubeFaceVertices f',
        (if cubeVertexParity v then (1 : ℤ) else -1) * (if v k then 1 else 0)) = 0) := by
    decide
  have hw_sum : ∑ v : ↥(cubeFaceVertices f : Set CubeVertex), w v = 0 := by
    have h0 := congrArg (Int.cast (R := ℝ)) (hsum_aux f).1
    push_cast at h0
    exact (Finset.sum_subtype (cubeFaceVertices f) (fun _ ↦ Finset.mem_coe.symm) w').symm.trans h0
  have hw_comb : Finset.univ.weightedVSub
      (fun v : ↥(cubeFaceVertices f : Set CubeVertex) ↦ cubeEmbed v.1) w = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw_sum (0 : Euclid3),
      Finset.weightedVSubOfPoint_apply]
    simp only [vsub_eq_sub, sub_zero]
    apply PiLp.ext
    intro k
    rw [euclid3_sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    have hk := congrArg (Int.cast (R := ℝ)) ((hsum_aux f).2 k)
    push_cast at hk
    refine (Finset.sum_subtype (cubeFaceVertices f) (fun _ ↦ Finset.mem_coe.symm)
      (fun v ↦ w' v * cubeEmbed v k)).symm.trans ?_
    refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans hk
    dsimp only [w']; rw [cubeEmbed_apply]
  rcases Finset.card_pos.mp (by rw [card_cubeFaceVertices f]; omega) with ⟨v₀, hv₀⟩
  have hzero := hindepV w hw_sum hw_comb ⟨v₀, hv₀⟩
  dsimp [w, w'] at hzero
  split_ifs at hzero <;> norm_num at hzero

private theorem not_subset_cubeFaceVertices_of_cubeTetDecomposition {c : CubeCutConfig}
    (D : CubeTetDecomposition c) {T : Finset CubeVertex} (hT : T ∈ D.tets) (f : CubeFace) :
    ¬(T ⊆ cubeFaceVertices f) := by
  intro hsub
  have hEq : T = cubeFaceVertices f :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_cubeFaceVertices, D.card_eq_four T hT])
  exact not_affineIndependent_cubeFaceVertices f (hEq ▸ D.affineIndependent T hT)

private def tetEdgeAllowed (c : CubeCutConfig) (d₀ u v : CubeVertex) : Prop :=
  cubeHammingDist u v = 1 ∨
    (∃ f : CubeFace, u ∈ cubeFaceCut f (c f) ∧ v ∈ cubeFaceCut f (c f)) ∨
    ({u, v} : Finset CubeVertex) = {d₀, fun i ↦ !d₀ i}

private instance instDecidableTetEdgeAllowed (c : CubeCutConfig) (d₀ u v : CubeVertex) :
    Decidable (tetEdgeAllowed c d₀ u v) :=
  inferInstanceAs
    (Decidable (cubeHammingDist u v = 1 ∨
      (∃ f : CubeFace, u ∈ cubeFaceCut f (c f) ∧ v ∈ cubeFaceCut f (c f)) ∨
      ({u, v} : Finset CubeVertex) = {d₀, fun i ↦ !d₀ i}))

private theorem edges_allowed_with_spaceDiag {c : CubeCutConfig} (D : CubeTetDecomposition c) :
    ∃ d₀ : CubeVertex, ∀ T ∈ D.tets, ∀ u ∈ T, ∀ v ∈ T, u ≠ v →
      tetEdgeAllowed c d₀ u v := by
  rcases exists_unique_spaceDiag_of_cubeTetDecomposition D with ⟨d₀, hd₀⟩
  refine ⟨d₀, fun T hT u hu v hv huv ↦ ?_⟩
  by_cases h3 : cubeHammingDist u v = 3
  · right; right
    have hv_eq : v = fun i ↦ !u i := (cubeHammingDist_eq_three_iff u v).mp h3
    have hdiag : ({u, v} : Finset CubeVertex) ∈ cubeSpaceDiagonals :=
      Finset.mem_image.mpr ⟨u, Finset.mem_univ u, by rw [hv_eq]⟩
    have hsub : ({u, v} : Finset CubeVertex) ⊆ T := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    exact hd₀ T hT {u, v} hdiag hsub
  · have hle2 : cubeHammingDist u v ≤ 2 := by have := cubeHammingDist_le_three u v; omega
    rcases exists_cubeFaceVertices_of_cubeHammingDist_le_two u v hle2 with ⟨f, huf, hvf⟩
    have hsubT : ({u, v} : Finset CubeVertex) ⊆ T := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hsubF : ({u, v} : Finset CubeVertex) ⊆ cubeFaceVertices f := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    rcases D.boundary_edges_conform T hT f {u, v} hsubT hsubF (Finset.card_pair huv) with
      horig | hcut
    · exact Or.inl (cubeHammingDist_eq_one_of_mem_cubeOrigEdges u v huv horig)
    · right; left
      exact ⟨f, hcut ▸ Finset.mem_insert_self u {v},
        hcut ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩

private def mkV (a b c : Bool) : CubeVertex := fun i ↦ if i = 0 then a else if i = 1 then b else c

private theorem cubeVertex_cases (v : CubeVertex) :
    v = mkV false false false ∨ v = mkV true true false ∨
    v = mkV true false true ∨ v = mkV false true true ∨
    v = mkV true false false ∨ v = mkV false true false ∨
    v = mkV false false true ∨ v = mkV true true true := by revert v; decide

private theorem degenerate_blocks_all_tetDecomps (d₀ : CubeVertex) :
    ∀ c : CubeCutConfig, IsCubeDegenerate c →
      ∃ f : CubeFace, ∃ w ∈ cubeFaceVertices f \ cubeFaceCut f (c f),
        ∀ v : CubeVertex, v ∉ cubeFaceVertices f →
          ∃ u ∈ insert w (cubeFaceCut f (c f)), ¬tetEdgeAllowed c d₀ v u := by
  rcases cubeVertex_cases d₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem card_cubeFaceTriangle_aux :
    ∀ f : CubeFace, ∀ o : CutOrientation, ∀ w ∈ cubeFaceVertices f \ cubeFaceCut f o,
      (insert w (cubeFaceCut f o)).card = 3 := by decide

/-- No vertex-preserving tetrahedral decomposition `CubeTetDecomposition c` exists for any of
the 18 degenerate configurations `IsCubeDegenerate c`, even with arbitrary numbers of tetrahedra
and an interior space diagonal. -/
theorem isEmpty_cubeTetDecomposition_of_isCubeDegenerate {c : CubeCutConfig}
    (hc : IsCubeDegenerate c) : IsEmpty (CubeTetDecomposition c) := by
  refine ⟨fun D ↦ ?_⟩
  rcases edges_allowed_with_spaceDiag D with ⟨d₀, hedges⟩
  rcases degenerate_blocks_all_tetDecomps d₀ c hc with ⟨f, w, hw, hfail⟩
  let B := insert w (cubeFaceCut f (c f))
  have hB_mem : B ∈ cubeBoundaryTriangles c :=
    Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, Finset.mem_image_of_mem _ hw⟩
  rcases D.boundary_covered B hB_mem with ⟨T, hT, hBT⟩
  have hdiff : (T \ B).card = 1 := by
    rw [Finset.card_sdiff_of_subset hBT, D.card_eq_four T hT,
      card_cubeFaceTriangle_aux f (c f) w hw]
  rcases Finset.card_eq_one.mp hdiff with ⟨v, hv_eq⟩
  rcases Finset.mem_sdiff.mp (hv_eq ▸ Finset.mem_singleton_self v) with ⟨hvT, hvB⟩
  have hv_notFace : v ∉ cubeFaceVertices f := by
    intro hvf
    apply not_subset_cubeFaceVertices_of_cubeTetDecomposition D hT f
    intro z hz
    by_cases hzB : z ∈ B
    · rcases Finset.mem_insert.mp hzB with rfl | hzcut
      · exact (Finset.mem_sdiff.mp hw).1
      · exact cubeFaceCut_subset_faceVertices f (c f) hzcut
    · have hzs : z ∈ T \ B := Finset.mem_sdiff.mpr ⟨hz, hzB⟩
      rw [hv_eq, Finset.mem_singleton] at hzs
      exact hzs ▸ hvf
  rcases hfail v hv_notFace with ⟨u, huB, hnot_allow⟩
  exact hnot_allow (hedges T hT v hvT u (hBT huB) (fun heq ↦ hvB (heq ▸ huB)))

/-- A cube face-cut configuration admits a vertex-preserving tetrahedral decomposition if and
only if it is not degenerate. -/
theorem nonempty_cubeTetDecomposition_iff (c : CubeCutConfig) :
    Nonempty (CubeTetDecomposition c) ↔ ¬IsCubeDegenerate c := by
  constructor
  · rintro ⟨D⟩ hc; exact (isEmpty_cubeTetDecomposition_of_isCubeDegenerate hc).false D
  · intro hndeg
    rcases cubeCutConfig_trichotomy c with hp | (huf | hut) | hd
    · exact ⟨(canonicalCubePrismDecomposition hp).toCubeTetDecomposition⟩
    · exact ⟨(canonicalFiveTetDecomposition huf).toCubeTetDecomposition⟩
    · exact ⟨(canonicalFiveTetDecomposition hut).toCubeTetDecomposition⟩
    · exact False.elim (hndeg hd)

/-- A cube face-cut configuration admits a vertex-preserving tetrahedral decomposition if and
only if it is prism-decomposable (6 tetrahedra) or has uniform cut parity (5 tetrahedra). -/
theorem nonempty_cubeTetDecomposition_iff_prism_or_five (c : CubeCutConfig) :
    Nonempty (CubeTetDecomposition c) ↔
      IsPrismDecomposable c ∨ HasUniformCutParity c false ∨ HasUniformCutParity c true := by
  rw [nonempty_cubeTetDecomposition_iff]
  constructor
  · intro hndeg
    rcases cubeCutConfig_trichotomy c with hp | hu | hd
    · exact Or.inl hp
    · exact Or.inr hu
    · exact False.elim (hndeg hd)
  · rintro (hp | huf | hut)
    · exact not_isCubeDegenerate_of_isPrismDecomposable hp
    · exact not_isCubeDegenerate_of_hasUniformCutParity huf
    · exact not_isCubeDegenerate_of_hasUniformCutParity hut

/-- Canonical non-Steiner hexahedral element triangulation for any non-degenerate configuration
`c`, returning a 5-tetrahedron decomposition under uniform cut parity and a 6-tetrahedron prism
decomposition otherwise. -/
noncomputable def canonicalVertexPreservingResult {c : CubeCutConfig}
    (hc : ¬IsCubeDegenerate c) : HexElementResult c :=
  if hf : HasUniformCutParity c false then
    .five (canonicalFiveTetDecomposition hf)
  else if ht : HasUniformCutParity c true then
    .five (canonicalFiveTetDecomposition ht)
  else
    .prism (canonicalCubePrismDecomposition (by
      rcases cubeCutConfig_trichotomy c with hp | (huf | hut) | hd
      · exact hp
      · exact absurd huf hf
      · exact absurd hut ht
      · exact absurd hd hc))

theorem canonicalVertexPreservingResult_method_five {c : CubeCutConfig} {p : Bool}
    (hc : ¬IsCubeDegenerate c) (hp : HasUniformCutParity c p) :
    (canonicalVertexPreservingResult hc).method = .fiveTets := by
  dsimp only [canonicalVertexPreservingResult]
  split_ifs with hf ht
  · simp
  · simp
  · cases p
    · exact absurd hp hf
    · exact absurd hp ht

theorem canonicalVertexPreservingResult_method_prism {c : CubeCutConfig}
    (hc : ¬IsCubeDegenerate c) (hp : IsPrismDecomposable c) :
    (canonicalVertexPreservingResult hc).method = .sixTetsPrism := by
  dsimp only [canonicalVertexPreservingResult]
  split_ifs with hf ht
  · exact absurd hf (not_hasUniformCutParity_of_isPrismDecomposable hp)
  · exact absurd ht (not_hasUniformCutParity_of_isPrismDecomposable hp)
  · simp

theorem canonicalVertexPreservingResult_simplicialComplex_space {c : CubeCutConfig}
    (hc : ¬IsCubeDegenerate c) :
    (canonicalVertexPreservingResult hc).toSimplicialComplex.space = unitCubeSet :=
  (canonicalVertexPreservingResult hc).toSimplicialComplex_space

theorem canonicalVertexPreservingResult_toAffineSimplicialComplex_space {c : CubeCutConfig}
    (hc : ¬IsCubeDegenerate c) (A : Euclid3 ≃ᵃ[ℝ] Euclid3) :
    ((canonicalVertexPreservingResult hc).toAffineSimplicialComplex A).space = A '' unitCubeSet :=
  (canonicalVertexPreservingResult hc).toAffineSimplicialComplex_space A

/-! ### 3. Marching Tetrahedra and Sections 3.1.1–3.1.4 -/

/-- A cube face-cut configuration is a marching-tetrahedra configuration if all three pairs of
opposite faces share the same cut orientation (8 of the 64 configurations). -/
def IsMarchingTetConfig (c : CubeCutConfig) : Prop :=
  ∀ i : Fin 3, HasSameOppOrientation c i

instance instDecidableIsMarchingTetConfig (c : CubeCutConfig) :
    Decidable (IsMarchingTetConfig c) :=
  inferInstanceAs (Decidable (∀ i : Fin 3, HasSameOppOrientation c i))

@[simp]
theorem isMarchingTetConfig_iff (c : CubeCutConfig) :
    IsMarchingTetConfig c ↔ ∀ i : Fin 3, HasSameOppOrientation c i := Iff.rfl

/-- Exactly 8 of the 64 cube face-cut configurations are marching-tetrahedra configurations. -/
theorem card_isMarchingTetConfigs :
    (Finset.univ.filter (fun c : CubeCutConfig ↦ IsMarchingTetConfig c)).card = 8 := by decide

/-- Every marching-tetrahedra configuration is prism-decomposable. -/
theorem isPrismDecomposable_of_isMarchingTetConfig {c : CubeCutConfig}
    (hm : IsMarchingTetConfig c) : IsPrismDecomposable c := by
  rw [isPrismDecomposable_iff]
  refine ⟨⟨0, hm 0⟩, fun hdeg ↦ ?_⟩
  rw [isCubeDegenerate_iff] at hdeg
  rcases hdeg with ⟨i, _, _, hdiff, _, _⟩
  exact hdiff (hm i)

/-- Canonical 6-tetrahedron decomposition for any marching-tetrahedra configuration. -/
theorem nonempty_cubePrismDecomposition_of_isMarchingTetConfig {c : CubeCutConfig}
    (hm : IsMarchingTetConfig c) : Nonempty (CubePrismDecomposition c) :=
  (nonempty_cubePrismDecomposition_iff c).mpr (isPrismDecomposable_of_isMarchingTetConfig hm)

/-- Complete a partial configuration `p : PartialCubeCutConfig` to a total `CubeCutConfig` by
matching every uncut face to its opposite face when predetermined, and defaulting uncut opposite
pairs to `.rising`. -/
def completeSameOpp (p : PartialCubeCutConfig) : CubeCutConfig :=
  fun f ↦
    match p f, p (oppCubeFace f) with
    | some o, _ => o
    | none, some o => o
    | none, none => .rising

theorem completeSameOpp_def (p : PartialCubeCutConfig) :
    completeSameOpp p = fun f ↦
      match p f, p (oppCubeFace f) with
      | some o, _ => o
      | none, some o => o
      | none, none => .rising := by rfl

@[simp]
theorem completeSameOpp_apply (p : PartialCubeCutConfig) (f : CubeFace) :
    completeSameOpp p f =
      match p f, p (oppCubeFace f) with
      | some o, _ => o
      | none, some o => o
      | none, none => .rising := by rfl

theorem extendsTo_completeSameOpp (p : PartialCubeCutConfig) :
    p.ExtendsTo (completeSameOpp p) := by
  intro f o hpf
  simp [completeSameOpp_apply, hpf]

private theorem oppCubeFace_eq (i : Fin 3) (b : Bool) : oppCubeFace (i, b) = (i, !b) := rfl

private theorem hasPredeterminedDiffOpp_iff_local (p : PartialCubeCutConfig) (i : Fin 3) :
    p.HasPredeterminedDiffOpp i ↔
      ∃ o₁ o₂ : CutOrientation, o₁ ≠ o₂ ∧ p (i, false) = some o₁ ∧ p (i, true) = some o₂ :=
  Iff.rfl

theorem hasSameOppOrientation_completeSameOpp_of_not_both {p : PartialCubeCutConfig} {i : Fin 3}
    (h : p (i, false) = none ∨ p (i, true) = none) :
    HasSameOppOrientation (completeSameOpp p) i := by
  rw [hasSameOppOrientation_iff, completeSameOpp_apply, completeSameOpp_apply]
  simp only [oppCubeFace_eq, Bool.not_false, Bool.not_true]
  cases h0 : p (i, false) <;> cases h1 : p (i, true) <;> simp_all

theorem hasDiffOppOrientation_completeSameOpp_iff (p : PartialCubeCutConfig) (i : Fin 3) :
    HasDiffOppOrientation (completeSameOpp p) i ↔ p.HasPredeterminedDiffOpp i := by
  rw [hasDiffOppOrientation_iff, completeSameOpp_apply, completeSameOpp_apply,
    hasPredeterminedDiffOpp_iff_local]
  simp only [oppCubeFace_eq, Bool.not_false, Bool.not_true]
  cases h0 : p (i, false) <;> cases h1 : p (i, true) <;> simp

/-- A partial cut configuration `p` is degenerate if two distinct axes both have predetermined
opposite cuts of different orientations selecting opposite vertex parities. -/
def IsPartialCubeDegenerate (p : PartialCubeCutConfig) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧
    ∃ oi₀ oi₁ oj₀ oj₁ : CutOrientation,
      oi₀ ≠ oi₁ ∧ oj₀ ≠ oj₁ ∧
      p (i, false) = some oi₀ ∧ p (i, true) = some oi₁ ∧
      p (j, false) = some oj₀ ∧ p (j, true) = some oj₁ ∧
      cubeFaceCutParity (i, false) oi₀ ≠ cubeFaceCutParity (j, false) oj₀

instance instDecidableIsPartialCubeDegenerate (p : PartialCubeCutConfig) :
    Decidable (IsPartialCubeDegenerate p) :=
  inferInstanceAs
    (Decidable (∃ i j : Fin 3, i ≠ j ∧
      ∃ oi₀ oi₁ oj₀ oj₁ : CutOrientation,
        oi₀ ≠ oi₁ ∧ oj₀ ≠ oj₁ ∧
        p (i, false) = some oi₀ ∧ p (i, true) = some oi₁ ∧
        p (j, false) = some oj₀ ∧ p (j, true) = some oj₁ ∧
        cubeFaceCutParity (i, false) oi₀ ≠ cubeFaceCutParity (j, false) oj₀))

@[simp]
theorem isPartialCubeDegenerate_iff (p : PartialCubeCutConfig) :
    IsPartialCubeDegenerate p ↔
      ∃ i j : Fin 3, i ≠ j ∧
        ∃ oi₀ oi₁ oj₀ oj₁ : CutOrientation,
          oi₀ ≠ oi₁ ∧ oj₀ ≠ oj₁ ∧
          p (i, false) = some oi₀ ∧ p (i, true) = some oi₁ ∧
          p (j, false) = some oj₀ ∧ p (j, true) = some oj₁ ∧
          cubeFaceCutParity (i, false) oi₀ ≠ cubeFaceCutParity (j, false) oj₀ := Iff.rfl

theorem isCubeDegenerate_of_extendsTo {p : PartialCubeCutConfig} {c : CubeCutConfig}
    (hext : p.ExtendsTo c) (hdeg : IsPartialCubeDegenerate p) : IsCubeDegenerate c := by
  rcases hdeg with ⟨i, j, hij, oi₀, oi₁, oj₀, oj₁, hni, hnj, hi0, hi1, hj0, hj1, hpar⟩
  rw [isCubeDegenerate_iff]
  refine ⟨i, j, hij, ?_, ?_, ?_⟩
  · rw [hasDiffOppOrientation_iff, hext _ _ hi0, hext _ _ hi1]; exact hni
  · rw [hasDiffOppOrientation_iff, hext _ _ hj0, hext _ _ hj1]; exact hnj
  · rw [hext _ _ hi0, hext _ _ hj0]; exact hpar

theorem isCubeDegenerate_completeSameOpp_iff (p : PartialCubeCutConfig) :
    IsCubeDegenerate (completeSameOpp p) ↔ IsPartialCubeDegenerate p := by
  constructor
  · intro hdeg
    rw [isCubeDegenerate_iff] at hdeg
    rcases hdeg with ⟨i, j, hij, hdi, hdj, hpar⟩
    rw [hasDiffOppOrientation_completeSameOpp_iff] at hdi hdj
    rcases hdi with ⟨oi₀, oi₁, hni, hi0, hi1⟩
    rcases hdj with ⟨oj₀, oj₁, hnj, hj0, hj1⟩
    refine ⟨i, j, hij, oi₀, oi₁, oj₀, oj₁, hni, hnj, hi0, hi1, hj0, hj1, ?_⟩
    rw [extendsTo_completeSameOpp p _ _ hi0, extendsTo_completeSameOpp p _ _ hj0] at hpar
    exact hpar
  · exact isCubeDegenerate_of_extendsTo (extendsTo_completeSameOpp p)

private def axisCutCount (p : PartialCubeCutConfig) (i : Fin 3) : ℕ :=
  (if (p (i, false)).isSome then 1 else 0) + (if (p (i, true)).isSome then 1 else 0)

private theorem axisCutCount_le_two (p : PartialCubeCutConfig) (i : Fin 3) :
    axisCutCount p i ≤ 2 := by
  dsimp [axisCutCount]; split_ifs <;> omega

private theorem axisCutCount_eq_two_iff (p : PartialCubeCutConfig) (i : Fin 3) :
    axisCutCount p i = 2 ↔ (i, false) ∈ p.cutFaces ∧ (i, true) ∈ p.cutFaces := by
  simp only [axisCutCount, PartialCubeCutConfig.mem_cutFaces]
  split_ifs with h0 h1 <;> simp_all

private theorem axisCutCount_lt_two_iff (p : PartialCubeCutConfig) (i : Fin 3) :
    axisCutCount p i < 2 ↔ p (i, false) = none ∨ p (i, true) = none := by
  dsimp [axisCutCount]; cases p (i, false) <;> cases p (i, true) <;> simp

private theorem numCuts_eq_card_filter (p : PartialCubeCutConfig) :
    p.numCuts = (Finset.univ.filter (fun f : CubeFace ↦ (p f).isSome)).card := by
  have hcf : p.cutFaces = Finset.univ.filter (fun f : CubeFace ↦ (p f).isSome) := by
    ext f; simp
  have hnc : p.numCuts = p.cutFaces.card := rfl
  rw [hnc, hcf]

private theorem numCuts_eq_sum_axisCutCount (p : PartialCubeCutConfig) :
    p.numCuts = axisCutCount p 0 + axisCutCount p 1 + axisCutCount p 2 := by
  rw [numCuts_eq_card_filter, Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [axisCutCount, Fintype.sum_bool]
  ring

private theorem axisCutCount_eq_two_of_some {p : PartialCubeCutConfig} {i : Fin 3}
    {o₀ o₁ : CutOrientation} (h0 : p (i, false) = some o₀) (h1 : p (i, true) = some o₁) :
    axisCutCount p i = 2 := by
  simp [axisCutCount, h0, h1]

theorem numCuts_ge_four_of_isPartialCubeDegenerate {p : PartialCubeCutConfig}
    (hdeg : IsPartialCubeDegenerate p) : 4 ≤ p.numCuts := by
  rcases hdeg with ⟨i, j, hij, oi₀, oi₁, oj₀, oj₁, _, _, hi0, hi1, hj0, hj1, _⟩
  have hci := axisCutCount_eq_two_of_some hi0 hi1
  have hcj := axisCutCount_eq_two_of_some hj0 hj1
  rw [numCuts_eq_sum_axisCutCount]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (dsimp at hci hcj; omega)

private theorem not_both_cut_of_hasPredetermined_of_numCuts_le_three {p : PartialCubeCutConfig}
    {i j : Fin 3} (h3 : p.numCuts ≤ 3) (hij : i ≠ j)
    (hi : (i, false) ∈ p.cutFaces ∧ (i, true) ∈ p.cutFaces) :
    p (j, false) = none ∨ p (j, true) = none := by
  have hci : axisCutCount p i = 2 := (axisCutCount_eq_two_iff p i).mpr hi
  rw [numCuts_eq_sum_axisCutCount] at h3
  rw [← axisCutCount_lt_two_iff]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (dsimp at hci ⊢; omega)

/-- **Section 3.1.1 (0 or 1 predetermined cut)**: any partial configuration with at most 1 cut
extends to a marching-tetrahedra configuration (`IsMarchingTetConfig`). -/
theorem exists_marchingTet_of_numCuts_le_one {p : PartialCubeCutConfig} (h : p.numCuts ≤ 1) :
    ∃ c : CubeCutConfig, p.ExtendsTo c ∧ IsMarchingTetConfig c := by
  refine ⟨completeSameOpp p, extendsTo_completeSameOpp p, fun i ↦ ?_⟩
  apply hasSameOppOrientation_completeSameOpp_of_not_both
  rw [← axisCutCount_lt_two_iff]
  rw [numCuts_eq_sum_axisCutCount] at h
  fin_cases i <;> (dsimp; omega)

/-- **Section 3.1.2 / 3.1.3 (no opposite predetermined cuts)**: whenever no axis has both
opposite faces cut, `completeSameOpp p` is a marching-tetrahedra configuration. -/
theorem exists_marchingTet_of_no_oppPair {p : PartialCubeCutConfig}
    (h : ∀ i : Fin 3, p (i, false) = none ∨ p (i, true) = none) :
    ∃ c : CubeCutConfig, p.ExtendsTo c ∧ IsMarchingTetConfig c :=
  ⟨completeSameOpp p, extendsTo_completeSameOpp p,
    fun i ↦ hasSameOppOrientation_completeSameOpp_of_not_both (h i)⟩

private theorem exists_marchingTet_of_numCuts_le_three_of_sameOpp {p : PartialCubeCutConfig}
    (h3 : p.numCuts ≤ 3) (hsame : ∃ i : Fin 3, p.HasPredeterminedSameOpp i) :
    ∃ c : CubeCutConfig, p.ExtendsTo c ∧ IsMarchingTetConfig c := by
  rcases hsame with ⟨i, o, h0, h1⟩
  refine ⟨completeSameOpp p, extendsTo_completeSameOpp p, fun j ↦ ?_⟩
  by_cases hij : j = i
  · subst hij; exact p.hasSameOppOrientation_of_extendsTo (extendsTo_completeSameOpp p) ⟨o, h0, h1⟩
  · exact hasSameOppOrientation_completeSameOpp_of_not_both
      (not_both_cut_of_hasPredetermined_of_numCuts_le_three h3 (Ne.symm hij)
        ⟨PartialCubeCutConfig.mem_cutFaces.mpr (by simp [h0]),
         PartialCubeCutConfig.mem_cutFaces.mpr (by simp [h1])⟩)

/-- **Section 3.1.2 (2 cuts, same-orientation opposite pair)**: extends to marching tetrahedra. -/
theorem exists_marchingTet_of_numCuts_eq_two_of_sameOpp {p : PartialCubeCutConfig}
    (h2 : p.numCuts = 2) (hsame : ∃ i : Fin 3, p.HasPredeterminedSameOpp i) :
    ∃ c : CubeCutConfig, p.ExtendsTo c ∧ IsMarchingTetConfig c :=
  exists_marchingTet_of_numCuts_le_three_of_sameOpp (by omega) hsame

/-- **Section 3.1.3 (3 cuts, same-orientation opposite pair)**: extends to marching tetrahedra. -/
theorem exists_marchingTet_of_numCuts_eq_three_of_sameOpp {p : PartialCubeCutConfig}
    (h3 : p.numCuts = 3) (hsame : ∃ i : Fin 3, p.HasPredeterminedSameOpp i) :
    ∃ c : CubeCutConfig, p.ExtendsTo c ∧ IsMarchingTetConfig c :=
  exists_marchingTet_of_numCuts_le_three_of_sameOpp (by omega) hsame

private theorem exists_not_both_cut_of_numCuts_le_five {p : PartialCubeCutConfig}
    (h5 : p.numCuts ≤ 5) :
    ∃ i : Fin 3, p (i, false) = none ∨ p (i, true) = none := by
  rw [numCuts_eq_sum_axisCutCount] at h5
  by_cases h0 : axisCutCount p 0 < 2
  · exact ⟨0, (axisCutCount_lt_two_iff p 0).mp h0⟩
  · by_cases h1 : axisCutCount p 1 < 2
    · exact ⟨1, (axisCutCount_lt_two_iff p 1).mp h1⟩
    · exact ⟨2, (axisCutCount_lt_two_iff p 2).mp (by omega)⟩

/-- **Up-to-three predetermined cuts guarantee (Section 3.1)**: every partial configuration with
at most 3 predetermined cuts extends to a 6-tetrahedron prism decomposition. -/
theorem exists_prismDecomposition_of_numCuts_le_three {p : PartialCubeCutConfig}
    (h3 : p.numCuts ≤ 3) :
    ∃ c : CubeCutConfig, p.ExtendsTo c ∧ Nonempty (CubePrismDecomposition c) := by
  have hndeg : ¬IsCubeDegenerate (completeSameOpp p) := by
    rw [isCubeDegenerate_completeSameOpp_iff]
    intro hdeg
    have h4 := numCuts_ge_four_of_isPartialCubeDegenerate hdeg
    omega
  rcases exists_not_both_cut_of_numCuts_le_five (p := p) (by omega) with ⟨i, hi⟩
  exact ⟨completeSameOpp p, extendsTo_completeSameOpp p,
    (nonempty_cubePrismDecomposition_iff _).mpr ((isPrismDecomposable_iff _).mpr
      ⟨⟨i, hasSameOppOrientation_completeSameOpp_of_not_both hi⟩, hndeg⟩)⟩

/-- **Section 3.1.2 (2 cuts, different-orientation opposite pair, Fig. `two`)**: no marching-tet
extension exists, yet `p` extends to a 6-tetrahedron prism decomposition. -/
theorem exists_prismDecomposition_of_numCuts_eq_two_of_diffOpp {p : PartialCubeCutConfig}
    (h2 : p.numCuts = 2) (hdiff : ∃ i : Fin 3, p.HasPredeterminedDiffOpp i) :
    (¬∃ c : CubeCutConfig, p.ExtendsTo c ∧ IsMarchingTetConfig c) ∧
      ∃ c : CubeCutConfig, p.ExtendsTo c ∧ Nonempty (CubePrismDecomposition c) := by
  refine ⟨?_, exists_prismDecomposition_of_numCuts_le_three (by omega)⟩
  rintro ⟨c, hext, hmt⟩
  rcases hdiff with ⟨i, hdi⟩
  exact p.hasDiffOppOrientation_of_extendsTo hext hdi (hmt i)

/-- **Section 3.1.3 (3 cuts, different-orientation opposite pair, Fig. `three`)**: no marching-tet
extension exists, yet `p` extends to a 6-tetrahedron prism decomposition. -/
theorem exists_prismDecomposition_of_numCuts_eq_three_of_diffOpp {p : PartialCubeCutConfig}
    (h3 : p.numCuts = 3) (hdiff : ∃ i : Fin 3, p.HasPredeterminedDiffOpp i) :
    (¬∃ c : CubeCutConfig, p.ExtendsTo c ∧ IsMarchingTetConfig c) ∧
      ∃ c : CubeCutConfig, p.ExtendsTo c ∧ Nonempty (CubePrismDecomposition c) := by
  refine ⟨?_, exists_prismDecomposition_of_numCuts_le_three (by omega)⟩
  rintro ⟨c, hext, hmt⟩
  rcases hdiff with ⟨i, hdi⟩
  exact p.hasDiffOppOrientation_of_extendsTo hext hdi (hmt i)

/-- Pigeonhole principle for $N \ge 4$: at least one axis has both opposite faces cut. -/
theorem exists_oppPair_of_four_le_numCuts {p : PartialCubeCutConfig} (h4 : 4 ≤ p.numCuts) :
    ∃ i : Fin 3, (i, false) ∈ p.cutFaces ∧ (i, true) ∈ p.cutFaces := by
  rw [numCuts_eq_sum_axisCutCount] at h4
  have hc0 := axisCutCount_le_two p 0
  have hc1 := axisCutCount_le_two p 1
  have hc2 := axisCutCount_le_two p 2
  by_cases h0 : axisCutCount p 0 = 2
  · exact ⟨0, (axisCutCount_eq_two_iff p 0).mp h0⟩
  · by_cases h1 : axisCutCount p 1 = 2
    · exact ⟨1, (axisCutCount_eq_two_iff p 1).mp h1⟩
    · exact ⟨2, (axisCutCount_eq_two_iff p 2).mp (by omega)⟩

/-- Pigeonhole principle for $N \ge 5$: at least two distinct axes have both opposite faces cut. -/
theorem exists_two_oppPairs_of_five_le_numCuts {p : PartialCubeCutConfig} (h5 : 5 ≤ p.numCuts) :
    ∃ i j : Fin 3, i ≠ j ∧
      (i, false) ∈ p.cutFaces ∧ (i, true) ∈ p.cutFaces ∧
      (j, false) ∈ p.cutFaces ∧ (j, true) ∈ p.cutFaces := by
  rw [numCuts_eq_sum_axisCutCount] at h5
  have hc0 := axisCutCount_le_two p 0
  have hc1 := axisCutCount_le_two p 1
  have hc2 := axisCutCount_le_two p 2
  by_cases h0 : axisCutCount p 0 = 2
  · by_cases h1 : axisCutCount p 1 = 2
    · obtain ⟨a, b⟩ := (axisCutCount_eq_two_iff p 0).mp h0
      obtain ⟨c, d⟩ := (axisCutCount_eq_two_iff p 1).mp h1
      exact ⟨0, 1, by decide, a, b, c, d⟩
    · obtain ⟨a, b⟩ := (axisCutCount_eq_two_iff p 0).mp h0
      obtain ⟨c, d⟩ := (axisCutCount_eq_two_iff p 2).mp (by omega)
      exact ⟨0, 2, by decide, a, b, c, d⟩
  · obtain ⟨a, b⟩ := (axisCutCount_eq_two_iff p 1).mp (by omega)
    obtain ⟨c, d⟩ := (axisCutCount_eq_two_iff p 2).mp (by omega)
    exact ⟨1, 2, by decide, a, b, c, d⟩

/-- **Master $N \le 5$ prism-decomposition equivalence (Sections 3.1.1–3.1.4)**: a partial
configuration with at most 5 predetermined cuts extends to a 6-tetrahedron prism decomposition
if and only if it is not partially degenerate. -/
theorem exists_prismDecomposition_iff_of_numCuts_le_five {p : PartialCubeCutConfig}
    (h5 : p.numCuts ≤ 5) :
    (∃ c : CubeCutConfig, p.ExtendsTo c ∧ Nonempty (CubePrismDecomposition c)) ↔
      ¬IsPartialCubeDegenerate p := by
  constructor
  · rintro ⟨c, hext, ⟨D⟩⟩ hdeg
    exact ((isPrismDecomposable_iff c).mp (isPrismDecomposable_of_cubePrismDecomposition D)).2
      (isCubeDegenerate_of_extendsTo hext hdeg)
  · intro hndeg
    rcases exists_not_both_cut_of_numCuts_le_five h5 with ⟨i, hi⟩
    have hc_ndeg : ¬IsCubeDegenerate (completeSameOpp p) :=
      (isCubeDegenerate_completeSameOpp_iff p).not.mpr hndeg
    exact ⟨completeSameOpp p, extendsTo_completeSameOpp p,
      (nonempty_cubePrismDecomposition_iff _).mpr ((isPrismDecomposable_iff _).mpr
        ⟨⟨i, hasSameOppOrientation_completeSameOpp_of_not_both hi⟩, hc_ndeg⟩)⟩

/-- **Section 3.1.4 (at least one same-orientation opposite pair, $N \le 5$)**: extends to a
6-tetrahedron prism decomposition. -/
theorem exists_prismDecomposition_of_sameOpp_of_numCuts_le_five {p : PartialCubeCutConfig}
    (h5 : p.numCuts ≤ 5) (hsame : ∃ k : Fin 3, p.HasPredeterminedSameOpp k) :
    ∃ c : CubeCutConfig, p.ExtendsTo c ∧ Nonempty (CubePrismDecomposition c) := by
  refine (exists_prismDecomposition_iff_of_numCuts_le_five h5).mpr ?_
  rintro ⟨i, j, hij, oi₀, oi₁, oj₀, oj₁, hni, hnj, hi0, hi1, hj0, hj1, _⟩
  rcases hsame with ⟨k, o, hk0, hk1⟩
  have hki : k ≠ i := fun h ↦ by
    subst h; rw [hk0] at hi0; rw [hk1] at hi1; cases hi0; cases hi1; exact hni rfl
  have hkj : k ≠ j := fun h ↦ by
    subst h; rw [hk0] at hj0; rw [hk1] at hj1; cases hj0; cases hj1; exact hnj rfl
  have hci := axisCutCount_eq_two_of_some hi0 hi1
  have hcj := axisCutCount_eq_two_of_some hj0 hj1
  have hck := axisCutCount_eq_two_of_some hk0 hk1
  rw [numCuts_eq_sum_axisCutCount] at h5
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | exact absurd rfl hij
    | exact absurd rfl hki
    | exact absurd rfl hkj
    | (dsimp at hci hcj hck; omega)

/-- **Section 3.1.4 (at most one different-orientation opposite pair, Fig. `one-different`)**:
extends to a 6-tetrahedron prism decomposition. -/
theorem exists_prismDecomposition_of_unique_diffOpp_of_numCuts_le_five
    {p : PartialCubeCutConfig} (h5 : p.numCuts ≤ 5)
    (huniq : ∀ i j : Fin 3, i ≠ j →
      ¬(p.HasPredeterminedDiffOpp i ∧ p.HasPredeterminedDiffOpp j)) :
    ∃ c : CubeCutConfig, p.ExtendsTo c ∧ Nonempty (CubePrismDecomposition c) := by
  refine (exists_prismDecomposition_iff_of_numCuts_le_five h5).mpr ?_
  rintro ⟨i, j, hij, oi₀, oi₁, oj₀, oj₁, hni, hnj, hi0, hi1, hj0, hj1, _⟩
  exact huniq i j hij ⟨⟨oi₀, oi₁, hni, hi0, hi1⟩, ⟨oj₀, oj₁, hnj, hj0, hj1⟩⟩

/-- **Master $0 \le N \le 6$ vertex-preserving equivalence**: any partial configuration `p`
extends to a vertex-preserving tetrahedral decomposition (`CubeTetDecomposition`) if and only
if `¬IsPartialCubeDegenerate p`. -/
theorem exists_tetDecomposition_iff_not_isPartialCubeDegenerate (p : PartialCubeCutConfig) :
    (∃ c : CubeCutConfig, p.ExtendsTo c ∧ Nonempty (CubeTetDecomposition c)) ↔
      ¬IsPartialCubeDegenerate p := by
  constructor
  · rintro ⟨c, hext, hne⟩ hdeg
    exact ((nonempty_cubeTetDecomposition_iff c).mp hne) (isCubeDegenerate_of_extendsTo hext hdeg)
  · intro hndeg
    exact ⟨completeSameOpp p, extendsTo_completeSameOpp p,
      (nonempty_cubeTetDecomposition_iff _).mpr
        ((isCubeDegenerate_completeSameOpp_iff p).not.mpr hndeg)⟩

/-- Complete a partial configuration `p` to a total `CubeCutConfig` by filling uncut faces with
cuts of vertex parity `q`. -/
def completeUniformParity (q : Bool) (p : PartialCubeCutConfig) : CubeCutConfig :=
  fun f ↦ match p f with
    | some o => o
    | none => uniformCutConfig q f

theorem completeUniformParity_def (q : Bool) (p : PartialCubeCutConfig) :
    completeUniformParity q p = fun f ↦ match p f with
      | some o => o
      | none => uniformCutConfig q f := by rfl

@[simp]
theorem completeUniformParity_apply (q : Bool) (p : PartialCubeCutConfig) (f : CubeFace) :
    completeUniformParity q p f = match p f with
      | some o => o
      | none => uniformCutConfig q f := by rfl

theorem extendsTo_completeUniformParity (q : Bool) (p : PartialCubeCutConfig) :
    p.ExtendsTo (completeUniformParity q p) := by
  intro f o hpf; simp [completeUniformParity_apply, hpf]

/-- Exact characterization of when a partial configuration `p` extends to a 5-tetrahedron
decomposition: all predetermined cuts of `p` must select the same vertex parity `q`. -/
theorem exists_fiveTetDecomposition_iff (p : PartialCubeCutConfig) :
    (∃ c : CubeCutConfig, p.ExtendsTo c ∧ Nonempty (CubeFiveTetDecomposition c)) ↔
      ∃ q : Bool, ∀ f : CubeFace, ∀ o : CutOrientation,
        p f = some o → cubeFaceCutParity f o = q := by
  constructor
  · rintro ⟨c, hext, hne⟩
    rcases (nonempty_cubeFiveTetDecomposition_iff c).mp hne with huf | hut
    · refine ⟨false, fun f o hpf ↦ ?_⟩
      rw [← hext f o hpf]; exact (hasUniformCutParity_iff c false).mp huf f
    · refine ⟨true, fun f o hpf ↦ ?_⟩
      rw [← hext f o hpf]; exact (hasUniformCutParity_iff c true).mp hut f
  · rintro ⟨q, hq⟩
    refine ⟨completeUniformParity q p, extendsTo_completeUniformParity q p,
      (nonempty_cubeFiveTetDecomposition_iff _).mpr ?_⟩
    have hu : HasUniformCutParity (completeUniformParity q p) q := by
      rw [hasUniformCutParity_iff]
      intro f; rw [completeUniformParity_apply]
      cases hpf : p f with
      | none => exact (hasUniformCutParity_iff _ q).mp (hasUniformCutParity_uniformCutConfig q) f
      | some o => exact hq f o hpf
    cases q <;> [exact Or.inl hu; exact Or.inr hu]

/-- For $N = 4$ predetermined cuts consisting of two non-degenerate opposite pairs with different
orientations (Fig. `four-cuts`), all 4 cuts share a common vertex parity and `p` extends to a
5-tetrahedron decomposition. -/
theorem exists_fiveTetDecomposition_of_four_cuts_meeting_diffOpp {p : PartialCubeCutConfig}
    (h4 : p.numCuts = 4) {i j : Fin 3} (hij : i ≠ j)
    (hi : p.HasPredeterminedDiffOpp i) (hj : p.HasPredeterminedDiffOpp j)
    (hndeg : ¬IsPartialCubeDegenerate p) :
    ∃ c : CubeCutConfig, p.ExtendsTo c ∧ Nonempty (CubeFiveTetDecomposition c) := by
  rcases hi with ⟨oi₀, oi₁, hni, hi0, hi1⟩
  rcases hj with ⟨oj₀, oj₁, hnj, hj0, hj1⟩
  have hci := axisCutCount_eq_two_of_some hi0 hi1
  have hcj := axisCutCount_eq_two_of_some hj0 hj1
  have hk_none : ∀ k : Fin 3, k ≠ i → k ≠ j → p (k, false) = none ∧ p (k, true) = none := by
    intro k hki hkj
    have hck : axisCutCount p k = 0 := by
      rw [numCuts_eq_sum_axisCutCount] at h4
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        first
        | exact absurd rfl hij | exact absurd rfl hki | exact absurd rfl hkj
        | (dsimp at hci hcj ⊢; omega)
    dsimp [axisCutCount] at hck
    cases h0 : p (k, false) <;> cases h1 : p (k, true) <;>
      simp only [h0, h1, Option.isSome_none, Option.isSome_some, ↓reduceIte] at hck
    · exact ⟨rfl, rfl⟩
    all_goals omega
  have hpar_eq : cubeFaceCutParity (i, false) oi₀ = cubeFaceCutParity (j, false) oj₀ := by
    by_contra hne
    exact hndeg ⟨i, j, hij, oi₀, oi₁, oj₀, oj₁, hni, hnj, hi0, hi1, hj0, hj1, hne⟩
  rw [exists_fiveTetDecomposition_iff]
  refine ⟨cubeFaceCutParity (i, false) oi₀, fun f o hpf ↦ ?_⟩
  rcases f with ⟨k, b⟩
  by_cases hki : k = i
  · subst hki; cases b
    · have ho : o = oi₀ := Option.some.inj (hpf.symm.trans hi0)
      subst ho; rfl
    · have ho : o = oi₁ := Option.some.inj (hpf.symm.trans hi1)
      subst ho; exact ((opp_diff_orientation_iff_cutParity_eq k oi₀ o).mp hni).symm
  · by_cases hkj : k = j
    · subst hkj; cases b
      · have ho : o = oj₀ := Option.some.inj (hpf.symm.trans hj0)
        subst ho; exact hpar_eq.symm
      · have ho : o = oj₁ := Option.some.inj (hpf.symm.trans hj1)
        subst ho
        exact (((opp_diff_orientation_iff_cutParity_eq k oj₀ o).mp hnj).symm).trans hpar_eq.symm
    · rcases hk_none k hki hkj with ⟨hn0, hn1⟩
      cases b
      · rw [hn0] at hpf; cases hpf
      · rw [hn1] at hpf; cases hpf

/-- Explicit $N = 5$ partial configuration with two diff-opp pairs meeting at parity `false` and
a 5th cut of parity `true`: no extension admits a 5-tet decomposition, yet `completeSameOpp`
gives a valid 6-tet prism decomposition. -/
def partialFiveCutMismatchExample : PartialCubeCutConfig := fun f ↦ match f with
  | (0, false) | (1, false) => some .rising
  | (0, true) | (1, true) | (2, false) => some .falling
  | (2, true) => none

theorem partialFiveCutMismatchExample_def :
    partialFiveCutMismatchExample = fun f ↦ match f with
      | (0, false) | (1, false) => some .rising
      | (0, true) | (1, true) | (2, false) => some .falling
      | (2, true) => none := by rfl

@[simp]
theorem partialFiveCutMismatchExample_apply (f : CubeFace) :
    partialFiveCutMismatchExample f = match f with
      | (0, false) | (1, false) => some .rising
      | (0, true) | (1, true) | (2, false) => some .falling
      | (2, true) => none := by rfl

theorem partialFiveCutMismatchExample_numCuts :
    partialFiveCutMismatchExample.numCuts = 5 := by
  rw [numCuts_eq_sum_axisCutCount]; decide

theorem partialFiveCutMismatchExample_isEmpty_fiveTet {c : CubeCutConfig}
    (hext : partialFiveCutMismatchExample.ExtendsTo c) :
    IsEmpty (CubeFiveTetDecomposition c) := by
  refine ⟨fun D ↦ ?_⟩
  rcases hasUniformCutParity_of_fiveTetDecomposition D with huf | hut
  · have h2 := (hasUniformCutParity_iff c false).mp huf (2, false)
    rw [hext (2, false) .falling rfl] at h2; cases h2
  · have h0 := (hasUniformCutParity_iff c true).mp hut (0, false)
    rw [hext (0, false) .rising rfl] at h0; cases h0

theorem partialFiveCutMismatchExample_nonempty_prism :
    partialFiveCutMismatchExample.ExtendsTo (completeSameOpp partialFiveCutMismatchExample) ∧
      Nonempty (CubePrismDecomposition (completeSameOpp partialFiveCutMismatchExample)) := by
  have hndeg : ¬IsPartialCubeDegenerate partialFiveCutMismatchExample := by
    rintro ⟨i, j, hij, oi₀, oi₁, oj₀, oj₁, _, _, hi0, hi1, hj0, hj1, hpar⟩
    fin_cases i <;> fin_cases j <;>
      simp only [partialFiveCutMismatchExample_apply] at hi0 hi1 hj0 hj1
    · exact absurd rfl hij
    · cases hi0; cases hj0; exact absurd rfl hpar
    · cases hj1
    · cases hi0; cases hj0; exact absurd rfl hpar
    · exact absurd rfl hij
    · cases hj1
    · cases hi1
    · cases hi1
    · exact absurd rfl hij
  refine ⟨extendsTo_completeSameOpp _,
    (nonempty_cubePrismDecomposition_iff _).mpr ((isPrismDecomposable_iff _).mpr
      ⟨⟨2, hasSameOppOrientation_completeSameOpp_of_not_both (Or.inr rfl)⟩,
        (isCubeDegenerate_completeSameOpp_iff _).not.mpr hndeg⟩)⟩

/-- Explicit $N = 4$ partial configuration (`fig:one-different`) refuting Algorithm 2 line 517's
assumption that an uncut opposite pair exists when no predetermined same-opp pair exists. -/
def partialFourCutOneDiffExample : PartialCubeCutConfig := fun f ↦ match f with
  | (0, false) | (1, false) | (2, false) => some .rising
  | (0, true) => some .falling
  | (1, true) | (2, true) => none

theorem partialFourCutOneDiffExample_def :
    partialFourCutOneDiffExample = fun f ↦ match f with
      | (0, false) | (1, false) | (2, false) => some .rising
      | (0, true) => some .falling
      | (1, true) | (2, true) => none := by rfl

@[simp]
theorem partialFourCutOneDiffExample_apply (f : CubeFace) :
    partialFourCutOneDiffExample f = match f with
      | (0, false) | (1, false) | (2, false) => some .rising
      | (0, true) => some .falling
      | (1, true) | (2, true) => none := by rfl

theorem partialFourCutOneDiffExample_numCuts :
    partialFourCutOneDiffExample.numCuts = 4 := by
  rw [numCuts_eq_sum_axisCutCount]; decide

theorem partialFourCutOneDiffExample_not_sameOpp :
    ¬∃ i : Fin 3, partialFourCutOneDiffExample.HasPredeterminedSameOpp i := by
  rintro ⟨i, o, h0, h1⟩
  fin_cases i <;> simp only [partialFourCutOneDiffExample_apply] at h0 h1
  · cases (h0.trans h1.symm)
  · cases h1
  · cases h1

theorem partialFourCutOneDiffExample_not_uncutPair :
    ¬∃ i : Fin 3,
      partialFourCutOneDiffExample (i, false) = none ∧
      partialFourCutOneDiffExample (i, true) = none := by
  rintro ⟨i, h0, h1⟩
  fin_cases i <;> simp only [partialFourCutOneDiffExample_apply] at h0 <;> cases h0

theorem partialFourCutOneDiffExample_completeSameOpp_prism :
    IsPrismDecomposable (completeSameOpp partialFourCutOneDiffExample) ∧
      Nonempty (CubePrismDecomposition (completeSameOpp partialFourCutOneDiffExample)) := by
  have hp : IsPrismDecomposable (completeSameOpp partialFourCutOneDiffExample) := by
    rw [isPrismDecomposable_iff]
    refine ⟨⟨1, hasSameOppOrientation_completeSameOpp_of_not_both (Or.inr rfl)⟩, ?_⟩
    rw [isCubeDegenerate_completeSameOpp_iff]
    rintro ⟨i, j, hij, oi₀, oi₁, oj₀, oj₁, _, _, hi0, hi1, hj0, hj1, _⟩
    fin_cases i
    · fin_cases j
      · exact absurd rfl hij
      · simp only [partialFourCutOneDiffExample_apply] at hj1; cases hj1
      · simp only [partialFourCutOneDiffExample_apply] at hj1; cases hj1
    · simp only [partialFourCutOneDiffExample_apply] at hi1; cases hi1
    · simp only [partialFourCutOneDiffExample_apply] at hi1; cases hi1
  exact ⟨hp, (nonempty_cubePrismDecomposition_iff _).mpr hp⟩

/-! ### 4. Section 3.1.5 (`numCuts = 6`) and Isolated-Cut Errata + Sharp Repairs -/

/-- Exterior face cut `f` of `c : CubeCutConfig` is isolated if its two endpoints are disjoint
from the exterior face cuts on all other five faces of the cube. -/
def IsIsolatedCubeCut (c : CubeCutConfig) (f : CubeFace) : Prop :=
  ∀ g : CubeFace, g ≠ f → Disjoint (cubeFaceCut f (c f)) (cubeFaceCut g (c g))

instance instDecidableIsIsolatedCubeCut (c : CubeCutConfig) (f : CubeFace) :
    Decidable (IsIsolatedCubeCut c f) :=
  inferInstanceAs
    (Decidable (∀ g : CubeFace, g ≠ f → Disjoint (cubeFaceCut f (c f)) (cubeFaceCut g (c g))))

@[simp]
theorem isIsolatedCubeCut_iff (c : CubeCutConfig) (f : CubeFace) :
    IsIsolatedCubeCut c f ↔
      ∀ g : CubeFace, g ≠ f → Disjoint (cubeFaceCut f (c f)) (cubeFaceCut g (c g)) := Iff.rfl

/-- Errata 1A / 1B counterexample: axis 0 has the same orientation on both faces, yet axes 1 and
2 have different orientations selecting opposite parities, making the configuration degenerate
with zero isolated exterior cuts. -/
def sameOppDegenerateExample : CubeCutConfig := fun f ↦ match f with
  | (0, false) | (0, true) | (1, false) | (2, true) => .rising
  | (1, true) | (2, false) => .falling

theorem sameOppDegenerateExample_def :
    sameOppDegenerateExample = fun f ↦ match f with
      | (0, false) | (0, true) | (1, false) | (2, true) => .rising
      | (1, true) | (2, false) => .falling := by rfl

@[simp]
theorem sameOppDegenerateExample_apply (f : CubeFace) :
    sameOppDegenerateExample f = match f with
      | (0, false) | (0, true) | (1, false) | (2, true) => .rising
      | (1, true) | (2, false) => .falling := by rfl

theorem sameOppDegenerateExample_hasSameOpp :
    HasSameOppOrientation sameOppDegenerateExample 0 := by
  rw [hasSameOppOrientation_iff, sameOppDegenerateExample_apply, sameOppDegenerateExample_apply]

theorem sameOppDegenerateExample_isCubeDegenerate :
    IsCubeDegenerate sameOppDegenerateExample := by decide

theorem sameOppDegenerateExample_isEmpty_prism :
    IsEmpty (CubePrismDecomposition sameOppDegenerateExample) :=
  ⟨fun D ↦ ((isPrismDecomposable_iff _).mp
    (isPrismDecomposable_of_cubePrismDecomposition D)).2
      sameOppDegenerateExample_isCubeDegenerate⟩

theorem sameOppDegenerateExample_isEmpty_tet :
    IsEmpty (CubeTetDecomposition sameOppDegenerateExample) :=
  isEmpty_cubeTetDecomposition_of_isCubeDegenerate sameOppDegenerateExample_isCubeDegenerate

theorem sameOppDegenerateExample_no_isolated :
    ∀ f : CubeFace, ¬IsIsolatedCubeCut sameOppDegenerateExample f := by decide

/-- Exactly 12 of the 64 configurations have a same-orientation opposite pair yet are degenerate. -/
theorem card_hasSameOpp_and_isCubeDegenerate :
    (Finset.univ.filter (fun c : CubeCutConfig ↦
      (∃ i : Fin 3, HasSameOppOrientation c i) ∧ IsCubeDegenerate c)).card = 12 := by decide

/-- Exactly 12 of the 64 configurations are degenerate with zero isolated exterior cuts. -/
theorem card_isCubeDegenerate_and_no_isolated :
    (Finset.univ.filter (fun c : CubeCutConfig ↦
      IsCubeDegenerate c ∧ ∀ f : CubeFace, ¬IsIsolatedCubeCut c f)).card = 12 := by decide

/-- Errata 1B counterexample: face `(0, true)` has an isolated exterior cut, yet the
configuration is prism-decomposable into 6 tetrahedra. -/
def isolatedCutDecomposableExample : CubeCutConfig := fun f ↦ match f with
  | (0, false) | (0, true) | (1, false) | (2, false) => .rising
  | (1, true) | (2, true) => .falling

theorem isolatedCutDecomposableExample_def :
    isolatedCutDecomposableExample = fun f ↦ match f with
      | (0, false) | (0, true) | (1, false) | (2, false) => .rising
      | (1, true) | (2, true) => .falling := by rfl

@[simp]
theorem isolatedCutDecomposableExample_apply (f : CubeFace) :
    isolatedCutDecomposableExample f = match f with
      | (0, false) | (0, true) | (1, false) | (2, false) => .rising
      | (1, true) | (2, true) => .falling := by rfl

theorem isolatedCutDecomposableExample_isIsolated :
    IsIsolatedCubeCut isolatedCutDecomposableExample (0, true) := by decide

theorem isolatedCutDecomposableExample_isPrismDecomposable :
    IsPrismDecomposable isolatedCutDecomposableExample := by decide

theorem isolatedCutDecomposableExample_nonempty_prism :
    Nonempty (CubePrismDecomposition isolatedCutDecomposableExample) :=
  (nonempty_cubePrismDecomposition_iff _).mpr isolatedCutDecomposableExample_isPrismDecomposable

/-- Exactly 12 of the 64 configurations possess an isolated exterior cut yet remain
prism-decomposable. -/
theorem card_isolated_and_isPrismDecomposable :
    (Finset.univ.filter (fun c : CubeCutConfig ↦
      (∃ f : CubeFace, IsIsolatedCubeCut c f) ∧ IsPrismDecomposable c)).card = 12 := by decide

private theorem disjoint_oppCubeFaceCut (i : Fin 3) (o₁ o₂ : CutOrientation) :
    Disjoint (cubeFaceCut (i, false) o₁) (cubeFaceCut (i, true) o₂) := by
  rw [Finset.disjoint_left]
  intro v hv0 hv1
  exact Bool.false_ne_true ((mem_cubeFaceCut.mp hv0).1.symm.trans (mem_cubeFaceCut.mp hv1).1)

/-- Sharp parity-disjointness lemma: on two distinct axes `i ≠ j` with differently oriented
opposite cuts, the four cuts on `(i, false), (i, true), (j, false), (j, true)` are pairwise
vertex-disjoint if and only if the two pairs select opposite vertex parities. -/
theorem disjoint_fourCuts_iff_cutParity_ne {c : CubeCutConfig} {i j : Fin 3} (hij : i ≠ j)
    (hi : HasDiffOppOrientation c i) (hj : HasDiffOppOrientation c j) :
    (∀ f ∈ ({(i, false), (i, true), (j, false), (j, true)} : Finset CubeFace),
      ∀ g ∈ ({(i, false), (i, true), (j, false), (j, true)} : Finset CubeFace),
        f ≠ g → Disjoint (cubeFaceCut f (c f)) (cubeFaceCut g (c g))) ↔
      cubeFaceCutParity (i, false) (c (i, false)) ≠
        cubeFaceCutParity (j, false) (c (j, false)) := by
  have hpi : ∀ b : Bool,
      cubeFaceCutParity (i, b) (c (i, b)) = cubeFaceCutParity (i, false) (c (i, false)) := by
    intro b; cases b
    · rfl
    · exact ((opp_diff_orientation_iff_cutParity_eq i (c (i, false)) (c (i, true))).mp hi).symm
  have hpj : ∀ b : Bool,
      cubeFaceCutParity (j, b) (c (j, b)) = cubeFaceCutParity (j, false) (c (j, false)) := by
    intro b; cases b
    · rfl
    · exact ((opp_diff_orientation_iff_cutParity_eq j (c (j, false)) (c (j, true))).mp hj).symm
  constructor
  · intro hdisj hpar
    have hne : ((i, false) : CubeFace) ≠ (j, false) := fun h ↦ hij (congrArg Prod.fst h)
    have hdisj00 := hdisj (i, false) (by simp) (j, false) (by simp) hne
    have hinter := (adj_cubeFaceCut_inter_nonempty_iff hij (c (i, false)) (c (j, false))).mpr hpar
    exact (Finset.not_disjoint_iff_nonempty_inter.mpr hinter) hdisj00
  · intro hne f hf g hg hfg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf hg
    have hax : ∀ x, x = (i, false) ∨ x = (i, true) ∨ x = (j, false) ∨ x = (j, true) →
        cubeFaceCutParity x (c x) =
          if x.1 = i then cubeFaceCutParity (i, false) (c (i, false))
          else cubeFaceCutParity (j, false) (c (j, false)) := by
      rintro x (rfl | rfl | rfl | rfl)
      · simp
      · simp [hpi true]
      · simp [hij.symm]
      · simp [hij.symm, hpj true]
    by_cases haxis : f.1 = g.1
    · rcases f with ⟨fa, fb⟩; rcases g with ⟨ga, gb⟩
      dsimp at haxis; subst haxis
      cases fb <;> cases gb
      · exact absurd rfl hfg
      · exact disjoint_oppCubeFaceCut fa _ _
      · exact (disjoint_oppCubeFaceCut fa _ _).symm
      · exact absurd rfl hfg
    · refine Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp
        (mt (adj_cubeFaceCut_inter_nonempty_iff haxis (c f) (c g)).mp ?_))
      rw [hax f hf, hax g hg]
      have hne1 : f.1 = i ∧ g.1 = j ∨ f.1 = j ∧ g.1 = i := by
        rcases hf with rfl | rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl haxis | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
      rcases hne1 with ⟨hfi, hgj⟩ | ⟨hfj, hgi⟩
      · simp only [hfi, hgj, hij.symm, ↓reduceIte]; exact hne
      · simp only [hfj, hgi, hij.symm, ↓reduceIte]; exact hne.symm

/-- Sharp Section 3.1.5 repair: when all three opposite face pairs have different orientations,
existence of an isolated exterior cut is equivalent to `IsCubeDegenerate c`. -/
theorem exists_isIsolatedCubeCut_iff_isCubeDegenerate_of_all_diffOpp {c : CubeCutConfig}
    (hdiff : ∀ i : Fin 3, HasDiffOppOrientation c i) :
    (∃ f : CubeFace, IsIsolatedCubeCut c f) ↔ IsCubeDegenerate c := by
  have hall : ∀ c' : CubeCutConfig, (∀ i : Fin 3, HasDiffOppOrientation c' i) →
      ((∃ f : CubeFace, IsIsolatedCubeCut c' f) ↔ IsCubeDegenerate c') := by decide
  exact hall c hdiff

end Papers.arxiv_2208_07128

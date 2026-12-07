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
public import Papers.arxiv_2208_07128.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Five-Tetrahedron Cube Decomposition and Uniform Cut Parity

This module formalizes the 5-tetrahedron decomposition of the unit cube from Section 3.2 of
Timalsina and Knepley, *Tetrahedralization of a Hexahedral Mesh* (`arXiv:2208.07128v1`), under
standard Lean axioms:

1. **Uniform Cut Parity Predicate (`HasUniformCutParity`)**:
   - `HasUniformCutParity c p` asserts that all 6 exterior face cuts of `c : CubeCutConfig`
     select vertices of parity `p`, equivalently that all three opposite face pairs have different
     orientations and share parity `p` (`hasUniformCutParity_iff_all_diff`), satisfied by 2 of the
     64 configurations (`card_uniformCutParityConfigs`).
2. **Canonical Five-Tetrahedra Family (`canonicalFiveTets`)**:
   - Consists of `parityCubeVertices p` and `cubeCornerTet v` for `v ∈ parityCubeVertices (!p)`.
   - Every tetrahedron has 4 vertices, uses only `cubeOrigEdges ∪ cubeConfigCuts c`, conforms on
     every face, and covers all 12 boundary triangles.
3. **Geometric Simplicial Complex Realization in `Euclid3`**:
   - Explicit barycentric coordinates prove `affineIndependent_canonicalFiveTets`,
     `inter_convexHull_canonicalFiveTets`, and `union_convexHull_canonicalFiveTets` for
     `p = false`, and reflection along `euclidFlip0 : Euclid3 ≃ᵃ[ℝ] Euclid3` transports them to
     `p = true`.
4. **Canonical Constructor and Characterization (`nonempty_cubeFiveTetDecomposition_iff`)**:
   - Builds `canonicalFiveTetDecomposition` under `HasUniformCutParity c p` and proves the
     converse `hasUniformCutParity_of_fiveTetDecomposition`.

## Source correspondence
- Section 3.2 and Figure 9.
-/

public section

namespace Papers.arxiv_2208_07128

open Finset Set

/-! ### 1. Uniform Cut Parity Predicate (`HasUniformCutParity`) -/

/-- All 6 exterior face cuts of `c : CubeCutConfig` select vertices of the same parity `p`. -/
def HasUniformCutParity (c : CubeCutConfig) (p : Bool) : Prop :=
  ∀ f : CubeFace, cubeFaceCutParity f (c f) = p

instance instDecidableHasUniformCutParity (c : CubeCutConfig) (p : Bool) :
    Decidable (HasUniformCutParity c p) :=
  inferInstanceAs (Decidable (∀ f : CubeFace, cubeFaceCutParity f (c f) = p))

@[simp]
theorem hasUniformCutParity_iff (c : CubeCutConfig) (p : Bool) :
    HasUniformCutParity c p ↔ ∀ f : CubeFace, cubeFaceCutParity f (c f) = p := Iff.rfl

/-- `HasUniformCutParity c p` holds iff all three opposite face pairs have different cut
orientations and the `(i, false)` cuts select parity `p`. -/
theorem hasUniformCutParity_iff_all_diff (c : CubeCutConfig) (p : Bool) :
    HasUniformCutParity c p ↔
      ∀ i : Fin 3,
        HasDiffOppOrientation c i ∧ cubeFaceCutParity (i, false) (c (i, false)) = p := by
  rw [hasUniformCutParity_iff, Prod.forall]
  refine ⟨fun h i ↦ ⟨?_, h i false⟩, fun h i b ↦ ?_⟩
  · rw [hasDiffOppOrientation_iff, opp_diff_orientation_iff_cutParity_eq, h i false, h i true]
  · rcases h i with ⟨hdiff, h0⟩
    rw [hasDiffOppOrientation_iff, opp_diff_orientation_iff_cutParity_eq] at hdiff
    cases b <;> [exact h0; exact hdiff.symm.trans h0]

/-- The unique cube face-cut configuration whose 6 face cuts all select parity `p`. -/
def uniformCutConfig (p : Bool) : CubeCutConfig :=
  fun f ↦ if f.2 = p then .rising else .falling

theorem uniformCutConfig_def (p : Bool) :
    uniformCutConfig p = fun f ↦ if f.2 = p then .rising else .falling := by
  rfl

@[simp]
theorem uniformCutConfig_apply (p : Bool) (f : CubeFace) :
    uniformCutConfig p f = if f.2 = p then .rising else .falling := by
  simp [uniformCutConfig]

theorem hasUniformCutParity_uniformCutConfig (p : Bool) :
    HasUniformCutParity (uniformCutConfig p) p := by
  rw [hasUniformCutParity_iff]; intro f; rw [uniformCutConfig_apply]
  split_ifs with h
  · simp [h]
  · simp only [cubeFaceCutParity_falling]; cases p <;> cases hfb : f.2 <;> simp_all

theorem hasUniformCutParity_iff_eq_uniformCutConfig (c : CubeCutConfig) (p : Bool) :
    HasUniformCutParity c p ↔ c = uniformCutConfig p := by
  constructor
  · intro h; rw [hasUniformCutParity_iff] at h; ext f; rw [uniformCutConfig_apply]
    have hf := h f
    cases hcf : c f with
    | rising => simp only [hcf, cubeFaceCutParity_rising] at hf; simp [hf]
    | falling =>
      simp only [hcf, cubeFaceCutParity_falling] at hf
      cases p <;> cases hfb : f.2 <;> simp_all
  · rintro rfl; exact hasUniformCutParity_uniformCutConfig p

theorem uniformCutConfig_false_ne_true : uniformCutConfig false ≠ uniformCutConfig true := by
  intro h; have h0 := congr_fun h (0, false); simp only [uniformCutConfig_apply] at h0; cases h0

theorem hasUniformCutParity_unique {c : CubeCutConfig} {p₁ p₂ : Bool}
    (h₁ : HasUniformCutParity c p₁) (h₂ : HasUniformCutParity c p₂) : p₁ = p₂ := by
  rw [hasUniformCutParity_iff] at h₁ h₂; exact (h₁ (0, false)).symm.trans (h₂ (0, false))

/-- Exactly 2 of the 64 cube face-cut configurations have uniform cut parity (`false` or
`true`). -/
theorem card_uniformCutParityConfigs :
    (Finset.univ.filter
      (fun c : CubeCutConfig ↦ HasUniformCutParity c false ∨ HasUniformCutParity c true)).card =
      2 := by
  have hset :
      Finset.univ.filter
        (fun c : CubeCutConfig ↦ HasUniformCutParity c false ∨ HasUniformCutParity c true) =
        {uniformCutConfig false, uniformCutConfig true} := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, hasUniformCutParity_iff_eq_uniformCutConfig]
  rw [hset, Finset.card_pair uniformCutConfig_false_ne_true]

/-! ### 2. Canonical Five-Tetrahedra Family (`cubeCornerTet`, `canonicalFiveTets`) -/

/-- The corner tetrahedron at `v`, spanned by `v` and its 3 Hamming-distance-1 neighbors. -/
def cubeCornerTet (v : CubeVertex) : Finset CubeVertex :=
  insert v (Finset.univ.filter (fun u ↦ cubeHammingDist v u = 1))

theorem cubeCornerTet_def (v : CubeVertex) :
    cubeCornerTet v = insert v (Finset.univ.filter (fun u ↦ cubeHammingDist v u = 1)) := by
  simp [cubeCornerTet]

@[simp]
theorem mem_cubeCornerTet {v u : CubeVertex} :
    u ∈ cubeCornerTet v ↔ u = v ∨ cubeHammingDist v u = 1 := by
  rw [cubeCornerTet_def]
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem card_cubeCornerTet_aux : ∀ v : CubeVertex, (cubeCornerTet v).card = 4 := by decide

@[simp]
theorem card_cubeCornerTet (v : CubeVertex) : (cubeCornerTet v).card = 4 :=
  card_cubeCornerTet_aux v

/-- The canonical 5-tetrahedron family of parity `p`: `parityCubeVertices p` and the 4 corner
tetrahedra `cubeCornerTet v` for `v ∈ parityCubeVertices (!p)`. -/
def canonicalFiveTets (p : Bool) : Finset (Finset CubeVertex) :=
  insert (parityCubeVertices p) ((parityCubeVertices (!p)).image cubeCornerTet)

theorem canonicalFiveTets_def (p : Bool) :
    canonicalFiveTets p =
      insert (parityCubeVertices p) ((parityCubeVertices (!p)).image cubeCornerTet) := by
  simp [canonicalFiveTets]

@[simp]
theorem mem_canonicalFiveTets {p : Bool} {T : Finset CubeVertex} :
    T ∈ canonicalFiveTets p ↔
      T = parityCubeVertices p ∨ ∃ v ∈ parityCubeVertices (!p), cubeCornerTet v = T := by
  rw [canonicalFiveTets_def]; simp only [Finset.mem_insert, Finset.mem_image]

private theorem card_canonicalFiveTets_aux : ∀ p : Bool, (canonicalFiveTets p).card = 5 := by
  decide

@[simp]
theorem card_canonicalFiveTets (p : Bool) : (canonicalFiveTets p).card = 5 :=
  card_canonicalFiveTets_aux p

theorem card_eq_four_of_mem_canonicalFiveTets {p : Bool} {T : Finset CubeVertex}
    (hT : T ∈ canonicalFiveTets p) : T.card = 4 := by
  rw [mem_canonicalFiveTets] at hT
  rcases hT with rfl | ⟨v, _, rfl⟩
  · exact card_parityCubeVertices p
  · exact card_cubeCornerTet v

private theorem parityCubeVertices_edges_allowed :
    ∀ p : Bool, ∀ u ∈ parityCubeVertices p, ∀ w ∈ parityCubeVertices p, u ≠ w →
      ({u, w} : Finset CubeVertex) ∈ cubeOrigEdges ∪ cubeConfigCuts (uniformCutConfig p) := by
  decide

private theorem cornerTet_edges_allowed :
    ∀ p : Bool, ∀ v ∈ parityCubeVertices (!p),
      ∀ u ∈ cubeCornerTet v, ∀ w ∈ cubeCornerTet v, u ≠ w →
        ({u, w} : Finset CubeVertex) ∈ cubeOrigEdges ∪ cubeConfigCuts (uniformCutConfig p) := by
  decide

theorem edges_allowed_canonicalFiveTets {c : CubeCutConfig} {p : Bool}
    (hp : HasUniformCutParity c p) :
    ∀ T ∈ canonicalFiveTets p, ∀ e ⊆ T, e.card = 2 → e ∈ cubeOrigEdges ∪ cubeConfigCuts c := by
  rw [hasUniformCutParity_iff_eq_uniformCutConfig] at hp; subst hp
  intro T hT e heSub heCard
  rcases Finset.card_eq_two.mp heCard with ⟨u, w, huw, rfl⟩
  have hu : u ∈ T := heSub (by simp)
  have hw : w ∈ T := heSub (by simp)
  rw [mem_canonicalFiveTets] at hT
  rcases hT with rfl | ⟨v, hv, rfl⟩
  · exact parityCubeVertices_edges_allowed p u hu w hw huw
  · exact cornerTet_edges_allowed p v hv u hu w hw huw

private theorem boundary_triangle_subset_cornerTet :
    ∀ p : Bool, ∀ f : CubeFace, ∀ w ∈ cubeFaceVertices f \ cubeFaceCut f (uniformCutConfig p f),
      w ∈ parityCubeVertices (!p) ∧
        insert w (cubeFaceCut f (uniformCutConfig p f)) ⊆ cubeCornerTet w := by
  decide

theorem boundary_covered_canonicalFiveTets {c : CubeCutConfig} {p : Bool}
    (hp : HasUniformCutParity c p) :
    ∀ B ∈ cubeBoundaryTriangles c, ∃ T ∈ canonicalFiveTets p, B ⊆ T := by
  rw [hasUniformCutParity_iff_eq_uniformCutConfig] at hp; subst hp
  intro B hB
  rcases Finset.mem_biUnion.mp hB with ⟨f, _, hBf⟩
  rcases Finset.mem_image.mp hBf with ⟨w, hw, rfl⟩
  rcases boundary_triangle_subset_cornerTet p f w hw with ⟨hw_par, hw_sub⟩
  exact ⟨cubeCornerTet w, mem_canonicalFiveTets.mpr (Or.inr ⟨w, hw_par, rfl⟩), hw_sub⟩

private theorem cubeFaceCut_subset_faceVertices_eq :
    ∀ f f' : CubeFace, ∀ o : CutOrientation, cubeFaceCut f' o ⊆ cubeFaceVertices f → f' = f := by
  decide

theorem boundary_edges_conform_canonicalFiveTets {c : CubeCutConfig} {p : Bool}
    (hp : HasUniformCutParity c p) :
    ∀ T ∈ canonicalFiveTets p, ∀ f : CubeFace, ∀ e ⊆ T, e ⊆ cubeFaceVertices f → e.card = 2 →
      e ∈ cubeOrigEdges ∨ e = cubeFaceCut f (c f) := by
  intro T hT f e heT hef heCard
  have hmem := edges_allowed_canonicalFiveTets hp T hT e heT heCard
  rw [Finset.mem_union] at hmem
  rcases hmem with horig | hcut
  · exact Or.inl horig
  · rcases Finset.mem_image.mp hcut with ⟨f', _, rfl⟩
    rw [cubeFaceCut_subset_faceVertices_eq f f' (c f') hef]; exact Or.inr rfl

/-! ### 3. Geometric Simplicial Complex Realization in `Euclid3` -/

private def mkV (a b c : Bool) : CubeVertex := fun i ↦ if i = 0 then a else if i = 1 then b else c
private theorem mkV_zero (a b c : Bool) : mkV a b c 0 = a := rfl
private theorem mkV_one (a b c : Bool) : mkV a b c 1 = b := rfl
private theorem mkV_two (a b c : Bool) : mkV a b c 2 = c := rfl

private abbrev v000 : CubeVertex := mkV false false false
private abbrev v110 : CubeVertex := mkV true true false
private abbrev v101 : CubeVertex := mkV true false true
private abbrev v011 : CubeVertex := mkV false true true
private abbrev v100 : CubeVertex := mkV true false false
private abbrev v010 : CubeVertex := mkV false true false
private abbrev v001 : CubeVertex := mkV false false true
private abbrev v111 : CubeVertex := mkV true true true

private theorem cubeVertex_cases (v : CubeVertex) :
    v = v000 ∨ v = v110 ∨ v = v101 ∨ v = v011 ∨
    v = v100 ∨ v = v010 ∨ v = v001 ∨ v = v111 := by revert v; decide

private theorem fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
private theorem fin5_eq (k : Fin 5) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by revert k; decide

private theorem sum_cubeVertex (f : CubeVertex → ℝ) :
    ∑ u : CubeVertex, f u =
      f v000 + f v110 + f v101 + f v011 + f v100 + f v010 + f v001 + f v111 := by
  have huniv :
      (Finset.univ : Finset CubeVertex) =
        {v000, v110, v101, v011, v100, v010, v001, v111} := by decide
  rw [huniv]; repeat (rw [Finset.sum_insert (by decide)])
  rw [Finset.sum_singleton]; ring

private theorem sum_cubeEmbed_coords_eq (w : CubeVertex → ℝ) (x : Euclid3)
    (heval : ∑ u : CubeVertex, w u • cubeEmbed u = x) :
    w v110 + w v101 + w v100 + w v111 = x 0 ∧
    w v110 + w v011 + w v010 + w v111 = x 1 ∧
    w v101 + w v011 + w v001 + w v111 = x 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (fun p : Euclid3 ↦ p 0) heval
    rw [euclid3_sum_apply, sum_cubeVertex] at h
    simp only [PiLp.smul_apply, smul_eq_mul, cubeEmbed_apply, mkV_zero] at h
    norm_num at h; linarith
  · have h := congrArg (fun p : Euclid3 ↦ p 1) heval
    rw [euclid3_sum_apply, sum_cubeVertex] at h
    simp only [PiLp.smul_apply, smul_eq_mul, cubeEmbed_apply, mkV_one] at h
    norm_num at h; linarith
  · have h := congrArg (fun p : Euclid3 ↦ p 2) heval
    rw [euclid3_sum_apply, sum_cubeVertex] at h
    simp only [PiLp.smul_apply, smul_eq_mul, cubeEmbed_apply, mkV_two] at h
    norm_num at h; linarith

private def fiveTetFalseAt (k : Fin 5) : Finset CubeVertex :=
  match k with
  | 0 => parityCubeVertices false | 1 => cubeCornerTet v100
  | 2 => cubeCornerTet v010 | 3 => cubeCornerTet v001 | 4 => cubeCornerTet v111

private theorem parityCubeVertices_true_eq :
    parityCubeVertices true = {v100, v010, v001, v111} := by decide

private theorem mem_canonicalFiveTets_false_iff {T : Finset CubeVertex} :
    T ∈ canonicalFiveTets false ↔ ∃ k : Fin 5, T = fiveTetFalseAt k := by
  rw [mem_canonicalFiveTets, Bool.not_false, parityCubeVertices_true_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
  · rintro ⟨k, rfl⟩; rcases fin5_eq k with rfl | rfl | rfl | rfl | rfl <;> simp [fiveTetFalseAt]

private noncomputable def fiveTetFalseBary (k : Fin 5) (x : Euclid3) (v : CubeVertex) : ℝ :=
  match k with
  | 0 => match v 0, v 1, v 2 with
    | false, false, false => (2 - x 0 - x 1 - x 2) / 2
    | true, true, false => (x 0 + x 1 - x 2) / 2
    | true, false, true => (x 0 - x 1 + x 2) / 2
    | false, true, true => (-x 0 + x 1 + x 2) / 2 | _, _, _ => 0
  | 1 => match v 0, v 1, v 2 with
    | true, false, false => x 0 - x 1 - x 2 | false, false, false => 1 - x 0
    | true, true, false => x 1 | true, false, true => x 2 | _, _, _ => 0
  | 2 => match v 0, v 1, v 2 with
    | false, true, false => x 1 - x 0 - x 2 | false, false, false => 1 - x 1
    | true, true, false => x 0 | false, true, true => x 2 | _, _, _ => 0
  | 3 => match v 0, v 1, v 2 with
    | false, false, true => x 2 - x 0 - x 1 | false, false, false => 1 - x 2
    | true, false, true => x 0 | false, true, true => x 1 | _, _, _ => 0
  | 4 => match v 0, v 1, v 2 with
    | true, true, true => x 0 + x 1 + x 2 - 2 | false, true, true => 1 - x 0
    | true, false, true => 1 - x 1 | true, true, false => 1 - x 2 | _, _, _ => 0

private theorem fiveTetFalseBary_eq_zero_of_notMem (k : Fin 5) (x : Euclid3)
    {v : CubeVertex} (hv : v ∉ fiveTetFalseAt k) : fiveTetFalseBary k x v = 0 := by
  rcases fin5_eq k with rfl | rfl | rfl | rfl | rfl <;>
    rcases cubeVertex_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | (simp only [fiveTetFalseBary, mkV_zero, mkV_one, mkV_two]; done)
    | exact False.elim (hv (by decide))

private theorem sum_fiveTetFalseBary (k : Fin 5) (x : Euclid3) :
    ∑ v : CubeVertex, fiveTetFalseBary k x v = 1 := by
  rcases fin5_eq k with rfl | rfl | rfl | rfl | rfl <;>
    (rw [sum_cubeVertex]; simp only [fiveTetFalseBary, mkV_zero, mkV_one, mkV_two]; ring)

private theorem eval_fiveTetFalseBary (k : Fin 5) (x : Euclid3) :
    ∑ v : CubeVertex, fiveTetFalseBary k x v • cubeEmbed v = x := by
  rcases fin5_eq k with rfl | rfl | rfl | rfl | rfl <;> apply euclid3_ext <;>
    (rw [euclid3_sum_apply, sum_cubeVertex]
     simp only [PiLp.smul_apply, smul_eq_mul, cubeEmbed_apply, fiveTetFalseBary,
       mkV_zero, mkV_one, mkV_two, Bool.false_eq_true, ↓reduceIte]
     ring)

private theorem unique_weights_fiveTetFalseAt (k : Fin 5)
    {w : CubeVertex → ℝ} (hsupp : ∀ v ∉ fiveTetFalseAt k, w v = 0)
    (x : Euclid3) (hsum : ∑ u : CubeVertex, w u = 1)
    (heval : ∑ u : CubeVertex, w u • cubeEmbed u = x) :
    ∀ v : CubeVertex, w v = fiveTetFalseBary k x v := by
  rcases sum_cubeEmbed_coords_eq w x heval with ⟨hc0, hc1, hc2⟩
  rw [sum_cubeVertex] at hsum; intro v
  rcases fin5_eq k with rfl | rfl | rfl | rfl | rfl <;>
    (try have ha : w v100 = 0 := hsupp v100 (by decide)) <;>
    (try have hb : w v010 = 0 := hsupp v010 (by decide)) <;>
    (try have hc : w v001 = 0 := hsupp v001 (by decide)) <;>
    (try have hd : w v111 = 0 := hsupp v111 (by decide)) <;>
    (try have he : w v000 = 0 := hsupp v000 (by decide)) <;>
    (try have hf : w v110 = 0 := hsupp v110 (by decide)) <;>
    (try have hg : w v101 = 0 := hsupp v101 (by decide)) <;>
    (try have hh : w v011 = 0 := hsupp v011 (by decide)) <;>
    rcases cubeVertex_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [fiveTetFalseBary, mkV_zero, mkV_one, mkV_two]; linarith)

private def fiveTetFalseBounds (k : Fin 5) (x : Euclid3) : Prop :=
  match k with
  | 0 => x 0 ≤ x 1 + x 2 ∧ x 1 ≤ x 0 + x 2 ∧ x 2 ≤ x 0 + x 1 ∧ x 0 + x 1 + x 2 ≤ 2
  | 1 => x 1 + x 2 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2
  | 2 => x 0 + x 2 ≤ x 1 ∧ x 1 ≤ 1 ∧ 0 ≤ x 0 ∧ 0 ≤ x 2
  | 3 => x 0 + x 1 ≤ x 2 ∧ x 2 ≤ 1 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1
  | 4 => 2 ≤ x 0 + x 1 + x 2 ∧ x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ x 2 ≤ 1

private theorem fiveTetFalseBary_nonneg_iff (k : Fin 5) (x : Euclid3) :
    (∀ v : CubeVertex, 0 ≤ fiveTetFalseBary k x v) ↔ fiveTetFalseBounds k x := by
  rcases fin5_eq k with rfl | rfl | rfl | rfl | rfl <;> constructor
  all_goals
    first
    | (intro h
       have h0 := h v000; have h1 := h v110; have h2 := h v101; have h3 := h v011
       have h4 := h v100; have h5 := h v010; have h6 := h v001; have h7 := h v111
       simp only [fiveTetFalseBary, mkV_zero, mkV_one, mkV_two] at h0 h1 h2 h3 h4 h5 h6 h7
       exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
    | (rintro ⟨a, b, c, d⟩ v
       rcases cubeVertex_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
         (simp only [fiveTetFalseBary, mkV_zero, mkV_one, mkV_two]; linarith))

private theorem fiveTetFalseBary_eq_of_nonneg (k₁ k₂ : Fin 5) (x : Euclid3)
    (h₁ : ∀ v : CubeVertex, 0 ≤ fiveTetFalseBary k₁ x v)
    (h₂ : ∀ v : CubeVertex, 0 ≤ fiveTetFalseBary k₂ x v) :
    ∀ v : CubeVertex, fiveTetFalseBary k₁ x v = fiveTetFalseBary k₂ x v := by
  rw [fiveTetFalseBary_nonneg_iff] at h₁ h₂
  rcases fin5_eq k₁ with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_eq k₂ with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact fun _ ↦ rfl
    | (apply unique_weights_fiveTetFalseAt _ _ x (sum_fiveTetFalseBary _ x)
        (eval_fiveTetFalseBary _ x)
       intro v hv
       rcases cubeVertex_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
       first
       | exact False.elim (hv (by decide))
       | exact fiveTetFalseBary_eq_zero_of_notMem _ x (by decide)
       | (dsimp [fiveTetFalseBounds] at h₁ h₂
          simp only [fiveTetFalseBary, mkV_zero, mkV_one, mkV_two]; linarith))

private theorem affineIndependent_of_unique_bary {T : Finset CubeVertex}
    {bary : Euclid3 → CubeVertex → ℝ} (hsupp : ∀ v ∉ T, bary 0 v = 0)
    (hsum : ∑ v : CubeVertex, bary 0 v = 1) (heval : ∑ v : CubeVertex, bary 0 v • cubeEmbed v = 0)
    (hunique : ∀ w : CubeVertex → ℝ, (∀ v ∉ T, w v = 0) →
      ∀ x : Euclid3, ∑ u : CubeVertex, w u = 1 → ∑ u : CubeVertex, w u • cubeEmbed u = x →
        ∀ v : CubeVertex, w v = bary x v) :
    AffineIndependent ℝ ((↑) : ↥(T.image cubeEmbed : Set Euclid3) → Euclid3) := by
  have hindepT : AffineIndependent ℝ (fun v : ↥(T : Set CubeVertex) ↦ cubeEmbed v.1) := by
    rw [affineIndependent_iff_of_fintype]
    intro w' hw' hcomb ⟨v, hv⟩
    let w : CubeVertex → ℝ := fun u ↦ if hu : u ∈ T then w' ⟨u, hu⟩ else 0
    have hsuppW : ∀ u ∉ T, w u = 0 := fun u hu ↦ by simp [w, hu]
    have hsum0 : ∑ u : CubeVertex, w u = 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ T) (fun u _ hu ↦ hsuppW u hu),
        Finset.sum_subtype T (fun _ ↦ Finset.mem_coe) w]
      exact (Finset.sum_congr rfl fun ⟨u, hu⟩ _ ↦ by simp [w, Finset.mem_coe.mp hu]).trans hw'
    have heval0 : ∑ u : CubeVertex, w u • cubeEmbed u = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw' (0 : Euclid3),
        Finset.weightedVSubOfPoint_apply] at hcomb
      simp only [vsub_eq_sub, sub_zero] at hcomb
      rw [← Finset.sum_subset (Finset.subset_univ T) (fun u _ hu ↦ by simp [hsuppW u hu]),
        Finset.sum_subtype T (fun _ ↦ Finset.mem_coe) (fun u ↦ w u • cubeEmbed u)]
      exact (Finset.sum_congr rfl fun ⟨u, hu⟩ _ ↦ by simp [w, Finset.mem_coe.mp hu]).trans hcomb
    have hEq := hunique (fun u ↦ w u + bary 0 u)
      (fun u hu ↦ by simp [hsuppW u hu, hsupp u hu]) 0
      (by simp [Finset.sum_add_distrib, hsum0, hsum])
      (by simp [add_smul, Finset.sum_add_distrib, heval0, heval]) v
    have hwv : w v = 0 := by change w v + bary 0 v = bary 0 v at hEq; linarith
    exact (by simpa [w] using hwv : ∀ h : v ∈ T, w' ⟨v, h⟩ = 0) (Finset.mem_coe.mp hv)
  let e : ↥(T : Set CubeVertex) ≃ ↥(T.image cubeEmbed : Set Euclid3) :=
    Equiv.ofBijective
      (fun v ↦ ⟨cubeEmbed v.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ v.2)⟩)
      ⟨fun _ _ h ↦ Subtype.ext (cubeEmbed_injective (Subtype.mk.inj h)), fun ⟨y, hy⟩ ↦
        let ⟨v, hv, hvy⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        ⟨⟨v, hv⟩, Subtype.ext hvy⟩⟩
  have hcomp : ((↑) : ↥(T.image cubeEmbed : Set Euclid3) → Euclid3) =
      (fun v : ↥(T : Set CubeVertex) ↦ cubeEmbed v.1) ∘ e.symm.toEmbedding :=
    funext fun y ↦ (congr_arg Subtype.val (e.apply_symm_apply y)).symm
  rw [hcomp]; exact hindepT.comp_embedding e.symm.toEmbedding

private theorem mem_convexHull_cubeEmbed_iff {s : Finset CubeVertex} {x : Euclid3} :
    x ∈ convexHull ℝ (cubeEmbed '' (s : Set CubeVertex)) ↔
      ∃ w : CubeVertex → ℝ, (∀ v ∉ s, w v = 0) ∧ (∀ v, 0 ≤ w v) ∧
        ∑ v : CubeVertex, w v = 1 ∧ ∑ v : CubeVertex, w v • cubeEmbed v = x := by
  classical
  rw [← Finset.coe_image, Finset.mem_convexHull']
  constructor
  · rintro ⟨w', hw'0, hw'1, hw'x⟩
    let w : CubeVertex → ℝ := fun v ↦ if v ∈ s then w' (cubeEmbed v) else 0
    have hsupp : ∀ v ∉ s, w v = 0 := fun v hv ↦ by simp [w, hv]
    refine ⟨w, hsupp, fun v ↦ ?_, ?_, ?_⟩
    · by_cases hv : v ∈ s
      · simp only [w, hv, ↓reduceIte]; exact hw'0 _ (Finset.mem_image_of_mem _ hv)
      · simp [w, hv]
    · rw [← Finset.sum_subset (Finset.subset_univ s) (fun v _ hv ↦ hsupp v hv)]
      rw [Finset.sum_image (fun _ _ _ _ h ↦ cubeEmbed_injective h)] at hw'1
      exact (Finset.sum_congr rfl fun v hv ↦ by simp [w, hv]).trans hw'1
    · rw [← Finset.sum_subset (Finset.subset_univ s) (fun v _ hv ↦ by simp [hsupp v hv])]
      rw [Finset.sum_image (fun _ _ _ _ h ↦ cubeEmbed_injective h)] at hw'x
      exact (Finset.sum_congr rfl fun v hv ↦ by simp [w, hv]).trans hw'x
  · rintro ⟨w, hsupp, hw0, hw1, hwx⟩
    let liftW : Euclid3 → ℝ := fun y ↦ ∑ v : CubeVertex, if cubeEmbed v = y then w v else 0
    have hlift (u : CubeVertex) : liftW (cubeEmbed u) = w u := by
      simp [liftW, cubeEmbed_injective.eq_iff]
    refine ⟨liftW, fun y hy ↦ ?_, ?_, ?_⟩
    · rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩; rw [hlift]; exact hw0 v
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ cubeEmbed_injective h)]
      simp only [hlift]
      rw [Finset.sum_subset (Finset.subset_univ s) (fun v _ hv ↦ hsupp v hv), hw1]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ cubeEmbed_injective h)]
      simp only [hlift]
      rw [Finset.sum_subset (Finset.subset_univ s) (fun v _ hv ↦ by simp [hsupp v hv]), hwx]

private theorem mem_convexHull_fiveTetFalseAt_subface_iff (k : Fin 5)
    {s : Finset CubeVertex} (hs : s ⊆ fiveTetFalseAt k) (x : Euclid3) :
    x ∈ convexHull ℝ (cubeEmbed '' (s : Set CubeVertex)) ↔
      (∀ v : CubeVertex, 0 ≤ fiveTetFalseBary k x v) ∧ (∀ v ∉ s, fiveTetFalseBary k x v = 0) := by
  rw [mem_convexHull_cubeEmbed_iff]
  constructor
  · rintro ⟨w, hwsupp, hw0, hw1, hwx⟩
    have hwbary := unique_weights_fiveTetFalseAt k
      (fun v hv ↦ hwsupp v (fun hvs ↦ hv (hs hvs))) x hw1 hwx
    exact ⟨fun v ↦ hwbary v ▸ hw0 v, fun v hv ↦ (hwbary v).symm.trans (hwsupp v hv)⟩
  · rintro ⟨hnonneg, hzero_s⟩
    exact ⟨fiveTetFalseBary k x, hzero_s, hnonneg,
      sum_fiveTetFalseBary k x, eval_fiveTetFalseBary k x⟩

private theorem affineIndependent_canonicalFiveTets_false :
    ∀ T ∈ canonicalFiveTets false,
      AffineIndependent ℝ ((↑) : ↥(T.image cubeEmbed : Set Euclid3) → Euclid3) := by
  intro T hT; rcases mem_canonicalFiveTets_false_iff.mp hT with ⟨k, rfl⟩
  exact affineIndependent_of_unique_bary (fun _ hv ↦ fiveTetFalseBary_eq_zero_of_notMem k 0 hv)
    (sum_fiveTetFalseBary k 0) (eval_fiveTetFalseBary k 0)
    (fun _ hw ↦ unique_weights_fiveTetFalseAt k hw)

private theorem inter_convexHull_canonicalFiveTets_false :
    ∀ T₁ ∈ canonicalFiveTets false, ∀ T₂ ∈ canonicalFiveTets false, ∀ s ⊆ T₁, ∀ t ⊆ T₂,
      convexHull ℝ (cubeEmbed '' (s : Set CubeVertex)) ∩
        convexHull ℝ (cubeEmbed '' (t : Set CubeVertex)) ⊆
        convexHull ℝ (cubeEmbed '' ((s ∩ t : Finset CubeVertex) : Set CubeVertex)) := by
  intro T₁ hT₁ T₂ hT₂ s hs t ht x ⟨hxs, hxt⟩
  rcases mem_canonicalFiveTets_false_iff.mp hT₁ with ⟨k₁, rfl⟩
  rcases mem_canonicalFiveTets_false_iff.mp hT₂ with ⟨k₂, rfl⟩
  rw [mem_convexHull_fiveTetFalseAt_subface_iff k₁ hs] at hxs
  rw [mem_convexHull_fiveTetFalseAt_subface_iff k₂ ht] at hxt
  rw [mem_convexHull_fiveTetFalseAt_subface_iff k₁ (Finset.inter_subset_left.trans hs)]
  have heq := fiveTetFalseBary_eq_of_nonneg k₁ k₂ x hxs.1 hxt.1
  refine ⟨hxs.1, fun v hv ↦ ?_⟩
  rcases not_and_or.mp (Finset.mem_inter.not.mp hv) with hvs | hvt
  · exact hxs.2 v hvs
  · rw [heq v]; exact hxt.2 v hvt

private theorem union_convexHull_canonicalFiveTets_false :
    (⋃ T ∈ canonicalFiveTets false, convexHull ℝ (cubeEmbed '' (T : Set CubeVertex))) =
      unitCubeSet := by
  apply Set.Subset.antisymm
  · refine Set.iUnion₂_subset fun T _ ↦ convexHull_min ?_ convex_unitCubeSet
    rintro _ ⟨v, _, rfl⟩; exact cubeEmbed_mem_unitCubeSet v
  · intro x hx; rw [mem_unitCubeSet] at hx
    rcases hx 0 with ⟨hx0_0, hx0_1⟩; rcases hx 1 with ⟨hx1_0, hx1_1⟩
    rcases hx 2 with ⟨hx2_0, hx2_1⟩
    have mem_tet (k : Fin 5) (hb : fiveTetFalseBounds k x) :
        x ∈ convexHull ℝ (cubeEmbed '' (fiveTetFalseAt k : Set CubeVertex)) :=
      (mem_convexHull_fiveTetFalseAt_subface_iff k Finset.Subset.rfl x).mpr
        ⟨(fiveTetFalseBary_nonneg_iff k x).mpr hb,
          fun _ hv ↦ fiveTetFalseBary_eq_zero_of_notMem k x hv⟩
    have hex :
        ∃ k : Fin 5, x ∈ convexHull ℝ (cubeEmbed '' (fiveTetFalseAt k : Set CubeVertex)) := by
      by_cases h1 : x 1 + x 2 ≤ x 0
      · exact ⟨1, mem_tet 1 ⟨h1, hx0_1, hx1_0, hx2_0⟩⟩
      · by_cases h2 : x 0 + x 2 ≤ x 1
        · exact ⟨2, mem_tet 2 ⟨h2, hx1_1, hx0_0, hx2_0⟩⟩
        · by_cases h3 : x 0 + x 1 ≤ x 2
          · exact ⟨3, mem_tet 3 ⟨h3, hx2_1, hx0_0, hx1_0⟩⟩
          · by_cases h4 : 2 ≤ x 0 + x 1 + x 2
            · exact ⟨4, mem_tet 4 ⟨h4, hx0_1, hx1_1, hx2_1⟩⟩
            · exact ⟨0, mem_tet 0 ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
    rcases hex with ⟨k, hxk⟩
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fiveTetFalseAt k, mem_canonicalFiveTets_false_iff.mpr ⟨k, rfl⟩, hxk⟩

private def cubeFlip0 (v : CubeVertex) : CubeVertex := fun i ↦ if i = 0 then !v 0 else v i

private theorem cubeFlip0_involutive : Function.Involutive cubeFlip0 := by
  intro v; revert v; decide

private theorem cubeFlip0_injective : Function.Injective cubeFlip0 :=
  cubeFlip0_involutive.injective

private theorem image_cubeFlip0_invol (s : Finset CubeVertex) :
    (s.image cubeFlip0).image cubeFlip0 = s := by
  ext v; simp only [Finset.mem_image]
  exact ⟨by rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩; rwa [cubeFlip0_involutive],
    fun hv ↦ ⟨cubeFlip0 v, ⟨v, hv, rfl⟩, cubeFlip0_involutive v⟩⟩

private theorem canonicalFiveTets_true_eq_image :
    canonicalFiveTets true = (canonicalFiveTets false).image (Finset.image cubeFlip0) := by decide

private def linearFlip0 : Euclid3 ≃ₗ[ℝ] Euclid3 where
  toFun x := ofFnEuclid3 fun i ↦ if i = 0 then -x 0 else x i
  invFun x := ofFnEuclid3 fun i ↦ if i = 0 then -x 0 else x i
  left_inv x := by
    apply PiLp.ext; intro i
    rcases fin3_eq i with rfl | rfl | rfl <;> simp
  right_inv x := by
    apply PiLp.ext; intro i
    rcases fin3_eq i with rfl | rfl | rfl <;> simp
  map_add' x y := by
    apply PiLp.ext; intro i
    rcases fin3_eq i with rfl | rfl | rfl <;> simp [PiLp.add_apply, add_comm]
  map_smul' a x := by
    apply PiLp.ext; intro i
    rcases fin3_eq i with rfl | rfl | rfl <;> simp [PiLp.smul_apply]

private def euclidFlip0 : Euclid3 ≃ᵃ[ℝ] Euclid3 where
  toFun x := ofFnEuclid3 fun i ↦ if i = 0 then 1 - x 0 else x i
  invFun x := ofFnEuclid3 fun i ↦ if i = 0 then 1 - x 0 else x i
  left_inv x := by
    apply PiLp.ext; intro i
    rcases fin3_eq i with rfl | rfl | rfl <;> simp
  right_inv x := by
    apply PiLp.ext; intro i
    rcases fin3_eq i with rfl | rfl | rfl <;> simp
  linear := linearFlip0
  map_vadd' p v := by
    apply PiLp.ext; intro i
    rcases fin3_eq i with rfl | rfl | rfl <;>
      simp [linearFlip0, PiLp.add_apply, vadd_eq_add]; ring

private theorem euclidFlip0_apply (x : Euclid3) (i : Fin 3) :
    euclidFlip0 x i = if i = 0 then 1 - x 0 else x i := by
  simp [euclidFlip0]

private theorem euclidFlip0_cubeEmbed (v : CubeVertex) :
    euclidFlip0 (cubeEmbed v) = cubeEmbed (cubeFlip0 v) := by
  apply PiLp.ext
  intro i
  rcases fin3_eq i with rfl | rfl | rfl
  · rw [euclidFlip0_apply, cubeEmbed_apply, cubeEmbed_apply, cubeFlip0]; cases v 0 <;> norm_num
  · simp [euclidFlip0_apply, cubeFlip0]
  · simp [euclidFlip0_apply, cubeFlip0]

private theorem euclidFlip0_image_cubeEmbed (s : Finset CubeVertex) :
    cubeEmbed '' ((s.image cubeFlip0 : Finset CubeVertex) : Set CubeVertex) =
      euclidFlip0.toAffineMap '' (cubeEmbed '' (s : Set CubeVertex)) := by
  ext y; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, AffineEquiv.coe_toAffineMap]
  constructor
  · rintro ⟨v, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨cubeEmbed u, ⟨u, hu, rfl⟩, euclidFlip0_cubeEmbed u⟩
  · rintro ⟨z, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨cubeFlip0 u, ⟨u, hu, rfl⟩, (euclidFlip0_cubeEmbed u).symm⟩

private theorem euclidFlip0_image_unitCubeSet : euclidFlip0 '' unitCubeSet = unitCubeSet := by
  have hmem (x : Euclid3) : x ∈ unitCubeSet → euclidFlip0 x ∈ unitCubeSet := fun hx ↦
    mem_unitCubeSet.mpr fun i ↦ by
      rw [mem_unitCubeSet] at hx; rcases fin3_eq i with rfl | rfl | rfl
      · rw [euclidFlip0_apply]; simp only [↓reduceIte]; rcases hx 0 with ⟨h0, h1⟩
        exact ⟨by linarith, by linarith⟩
      · simpa [euclidFlip0_apply] using hx 1
      · simpa [euclidFlip0_apply] using hx 2
  ext x
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact hmem y hy,
    fun hx ↦ ⟨euclidFlip0 x, hmem x hx, euclidFlip0.right_inv x⟩⟩

/-- All 5 tetrahedra in `canonicalFiveTets p` have affinely independent vertices in
$\mathbb{R}^3$. -/
theorem affineIndependent_canonicalFiveTets (p : Bool) :
    ∀ T ∈ canonicalFiveTets p,
      AffineIndependent ℝ ((↑) : ↥(T.image cubeEmbed : Set Euclid3) → Euclid3) := by
  cases p
  · exact affineIndependent_canonicalFiveTets_false
  · intro T hT; rw [canonicalFiveTets_true_eq_image, Finset.mem_image] at hT
    rcases hT with ⟨T₀, hT₀, rfl⟩
    have himg : ((T₀.image cubeFlip0).image cubeEmbed : Set Euclid3) =
        euclidFlip0 '' (T₀.image cubeEmbed : Set Euclid3) := by
      simpa only [Finset.coe_image, AffineEquiv.coe_toAffineMap] using
        euclidFlip0_image_cubeEmbed T₀
    rw [himg, euclidFlip0.affineIndependent_set_of_eq_iff]
    exact affineIndependent_canonicalFiveTets_false T₀ hT₀

/-- Any two subfaces of tetrahedra in `canonicalFiveTets p` intersect in the convex hull of
their common vertices. -/
theorem inter_convexHull_canonicalFiveTets (p : Bool) :
    ∀ T₁ ∈ canonicalFiveTets p, ∀ T₂ ∈ canonicalFiveTets p, ∀ s ⊆ T₁, ∀ t ⊆ T₂,
      convexHull ℝ (cubeEmbed '' (s : Set CubeVertex)) ∩
        convexHull ℝ (cubeEmbed '' (t : Set CubeVertex)) ⊆
        convexHull ℝ (cubeEmbed '' ((s ∩ t : Finset CubeVertex) : Set CubeVertex)) := by
  cases p
  · exact inter_convexHull_canonicalFiveTets_false
  · intro T₁ hT₁ T₂ hT₂ s hs t ht x ⟨hxs, hxt⟩
    rw [canonicalFiveTets_true_eq_image, Finset.mem_image] at hT₁ hT₂
    rcases hT₁ with ⟨T₁₀, hT₁₀, rfl⟩; rcases hT₂ with ⟨T₂₀, hT₂₀, rfl⟩
    let s₀ := s.image cubeFlip0; let t₀ := t.image cubeFlip0
    have hs₀_img : s₀.image cubeFlip0 = s := image_cubeFlip0_invol s
    have ht₀_img : t₀.image cubeFlip0 = t := image_cubeFlip0_invol t
    have hsub_lift {A B : Finset CubeVertex} (h : A ⊆ B.image cubeFlip0) :
        A.image cubeFlip0 ⊆ B := by
      intro v hv; rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
      rcases Finset.mem_image.mp (h hw) with ⟨u, hu, rfl⟩
      simpa only [cubeFlip0_involutive u] using hu
    rw [← hs₀_img, euclidFlip0_image_cubeEmbed, ← euclidFlip0.toAffineMap.image_convexHull] at hxs
    rw [← ht₀_img, euclidFlip0_image_cubeEmbed, ← euclidFlip0.toAffineMap.image_convexHull] at hxt
    rcases hxs with ⟨y₁, hy₁, hy₁_eq⟩; rcases hxt with ⟨y₂, hy₂, hy₂_eq⟩
    obtain rfl : y₁ = y₂ := euclidFlip0.injective (hy₁_eq.trans hy₂_eq.symm)
    have hy_inter := inter_convexHull_canonicalFiveTets_false T₁₀ hT₁₀ T₂₀ hT₂₀
      s₀ (hsub_lift hs) t₀ (hsub_lift ht) ⟨hy₁, hy₂⟩
    have hst_img : (s₀ ∩ t₀).image cubeFlip0 = s ∩ t := by
      rw [Finset.image_inter _ _ cubeFlip0_injective, hs₀_img, ht₀_img]
    rw [← hst_img, euclidFlip0_image_cubeEmbed, ← euclidFlip0.toAffineMap.image_convexHull]
    exact ⟨y₁, hy_inter, hy₁_eq⟩

/-- The union of the convex hulls of the 5 tetrahedra in `canonicalFiveTets p` equals
`unitCubeSet`. -/
theorem union_convexHull_canonicalFiveTets (p : Bool) :
    (⋃ T ∈ canonicalFiveTets p, convexHull ℝ (cubeEmbed '' (T : Set CubeVertex))) =
      unitCubeSet := by
  cases p
  · exact union_convexHull_canonicalFiveTets_false
  · rw [canonicalFiveTets_true_eq_image]
    have hunion :
        (⋃ T ∈ (canonicalFiveTets false).image (Finset.image cubeFlip0),
          convexHull ℝ (cubeEmbed '' (T : Set CubeVertex))) =
          euclidFlip0 '' (⋃ T₀ ∈ canonicalFiveTets false,
            convexHull ℝ (cubeEmbed '' (T₀ : Set CubeVertex))) := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_image, exists_prop, exists_exists_and_eq_and,
        Set.mem_image]
      constructor
      · rintro ⟨T₀, hT₀, hx⟩
        rw [euclidFlip0_image_cubeEmbed, ← euclidFlip0.toAffineMap.image_convexHull] at hx
        rcases hx with ⟨y, hy, rfl⟩; exact ⟨y, ⟨T₀, hT₀, hy⟩, rfl⟩
      · rintro ⟨y, ⟨T₀, hT₀, hy⟩, rfl⟩
        refine ⟨T₀, hT₀, ?_⟩
        rw [euclidFlip0_image_cubeEmbed, ← euclidFlip0.toAffineMap.image_convexHull]
        exact ⟨y, hy, rfl⟩
    rw [hunion, union_convexHull_canonicalFiveTets_false, euclidFlip0_image_unitCubeSet]

/-! ### 4. Canonical Constructor & Necessary-and-Sufficient Equivalence -/

/-- Canonical 5-tetrahedron decomposition of the unit cube for any cut configuration `c` with
uniform cut parity `p`. -/
noncomputable def canonicalFiveTetDecomposition {c : CubeCutConfig} {p : Bool}
    (hp : HasUniformCutParity c p) : CubeFiveTetDecomposition c where
  tets := canonicalFiveTets p
  card_eq_four := by exact fun _ hT ↦ card_eq_four_of_mem_canonicalFiveTets hT
  boundary_edges_conform := by exact boundary_edges_conform_canonicalFiveTets hp
  boundary_covered := by exact boundary_covered_canonicalFiveTets hp
  affineIndependent := by exact affineIndependent_canonicalFiveTets p
  inter_convexHull := by exact inter_convexHull_canonicalFiveTets p
  union_convexHull := by exact union_convexHull_canonicalFiveTets p
  card_tets := by exact card_canonicalFiveTets p
  edges_allowed := by exact edges_allowed_canonicalFiveTets hp

@[simp]
theorem canonicalFiveTetDecomposition_tets {c : CubeCutConfig} {p : Bool}
    (hp : HasUniformCutParity c p) :
    (canonicalFiveTetDecomposition hp).tets = canonicalFiveTets p := by
  simp [canonicalFiveTetDecomposition]

theorem canonicalFiveTetDecomposition_simplicialComplex_space {c : CubeCutConfig} {p : Bool}
    (hp : HasUniformCutParity c p) :
    (canonicalFiveTetDecomposition hp).toSimplicialComplex.space = unitCubeSet :=
  (canonicalFiveTetDecomposition hp).toSimplicialComplex_space

theorem canonicalFiveTetDecomposition_toAffineSimplicialComplex_space {c : CubeCutConfig}
    {p : Bool} (hp : HasUniformCutParity c p) (A : Euclid3 ≃ᵃ[ℝ] Euclid3) :
    ((canonicalFiveTetDecomposition hp).toCubeTetDecomposition.toAffineSimplicialComplex
      A).space = A '' unitCubeSet :=
  (canonicalFiveTetDecomposition hp).toCubeTetDecomposition.toAffineSimplicialComplex_space A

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
        ⟨fun _ _ h ↦ Subtype.ext (cubeEmbed_injective (Subtype.mk.inj h)), fun ⟨y, hy⟩ ↦
          let ⟨v, hv, hvy⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
          ⟨⟨v, hv⟩, Subtype.ext hvy⟩⟩
    exact hindep.comp_embedding e.toEmbedding
  rw [affineIndependent_iff_of_fintype] at hindepV
  let w' : CubeVertex → ℝ := fun v ↦ if cubeVertexParity v then 1 else -1
  let w : ↥(cubeFaceVertices f : Set CubeVertex) → ℝ := fun v ↦ w' v.1
  have hsum_aux : ∀ f' : CubeFace,
      (∑ v ∈ cubeFaceVertices f', if cubeVertexParity v then (1 : ℤ) else -1) = 0 ∧
      (∀ k : Fin 3, (∑ v ∈ cubeFaceVertices f',
        (if cubeVertexParity v then (1 : ℤ) else -1) * (if v k then 1 else 0)) = 0) := by decide
  have hw_sum : ∑ v : ↥(cubeFaceVertices f : Set CubeVertex), w v = 0 := by
    have h0 := congrArg (Int.cast (R := ℝ)) (hsum_aux f).1; push_cast at h0
    exact (Finset.sum_subtype (cubeFaceVertices f) (fun _ ↦ Finset.mem_coe.symm) w').symm.trans h0
  have hw_comb : Finset.univ.weightedVSub
      (fun v : ↥(cubeFaceVertices f : Set CubeVertex) ↦ cubeEmbed v.1) w = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw_sum (0 : Euclid3),
      Finset.weightedVSubOfPoint_apply]
    simp only [vsub_eq_sub, sub_zero]; apply PiLp.ext; intro k
    rw [euclid3_sum_apply]; simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    have hk := congrArg (Int.cast (R := ℝ)) ((hsum_aux f).2 k); push_cast at hk
    refine (Finset.sum_subtype (cubeFaceVertices f) (fun _ ↦ Finset.mem_coe.symm)
      (fun v ↦ w' v * cubeEmbed v k)).symm.trans ?_
    refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans hk
    dsimp [w']; rw [cubeEmbed_apply]
  rcases Finset.card_pos.mp (by rw [card_cubeFaceVertices f]; omega) with ⟨v₀, hv₀⟩
  have hzero := hindepV w hw_sum hw_comb ⟨v₀, hv₀⟩
  dsimp [w, w'] at hzero; split_ifs at hzero <;> norm_num at hzero

private theorem not_subset_cubeFaceVertices_of_affineIndependent {T : Finset CubeVertex}
    (hcard : T.card = 4)
    (hindep : AffineIndependent ℝ ((↑) : ↥(T.image cubeEmbed : Set Euclid3) → Euclid3)) :
    ¬∃ f : CubeFace, T ⊆ cubeFaceVertices f := by
  rintro ⟨f, hf⟩
  have hEq : T = cubeFaceVertices f :=
    Finset.eq_of_subset_of_card_le hf (by rw [card_cubeFaceVertices, hcard])
  rw [hEq] at hindep; exact not_affineIndependent_cubeFaceVertices f hindep

private theorem cubeHammingDist_symm_aux :
    ∀ u v : CubeVertex, cubeHammingDist u v = cubeHammingDist v u := by
  decide

private theorem cubeHammingDist_eq_two_of_parity_eq :
    ∀ u v : CubeVertex, u ≠ v → cubeVertexParity u = cubeVertexParity v →
      cubeHammingDist u v = 2 := by
  decide

private theorem cubeHammingDist_eq_one_of_le_two_of_parity_ne :
    ∀ v u : CubeVertex, cubeVertexParity v ≠ cubeVertexParity u → cubeHammingDist v u ≤ 2 →
      cubeHammingDist v u = 1 := by
  decide

private theorem two_even_vertices_face_antipode :
    ∀ a b : CubeVertex, cubeVertexParity a = false → cubeVertexParity b = false → a ≠ b →
      ∃ f : CubeFace, a ∈ cubeFaceVertices f ∧ b ∈ cubeFaceVertices f ∧
        ∀ w : CubeVertex, cubeVertexParity w = true → w ∉ cubeFaceVertices f →
          ¬(cubeHammingDist a w ≤ 2 ∧ cubeHammingDist b w ≤ 2) := by
  decide

private theorem eq_cubeCornerTet_of_split {T S : Finset CubeVertex} {v : CubeVertex}
    (hvT : v ∈ T) (hST : ∀ u ∈ S, u ∈ T) (hScard : S.card = 3) (hUnion : S ∪ {v} = T)
    (hP : ∀ u ∈ S, cubeVertexParity u ≠ cubeVertexParity v)
    (hdist : ∀ u ∈ T, ∀ w ∈ T, u ≠ w → cubeHammingDist u w ≤ 2) :
    T = cubeCornerTet v := by
  have hsub : S ⊆ (cubeCornerTet v).erase v := fun u hu ↦ by
    have huv : v ≠ u := fun h ↦ hP u hu (h ▸ rfl)
    have hd := cubeHammingDist_eq_one_of_le_two_of_parity_ne v u (hP u hu).symm
      (hdist v hvT u (hST u hu) huv)
    exact Finset.mem_erase.mpr ⟨huv.symm, mem_cubeCornerTet.mpr (Or.inr hd)⟩
  have hcardC : ((cubeCornerTet v).erase v).card = 3 := by
    rw [Finset.card_erase_of_mem (mem_cubeCornerTet.mpr (Or.inl rfl)), card_cubeCornerTet]
  have hEq : S = (cubeCornerTet v).erase v := Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [← hUnion, hEq, Finset.union_singleton,
    Finset.insert_erase (mem_cubeCornerTet.mpr (Or.inl rfl))]

private theorem candidate_of_no_antipodes_no_face {T : Finset CubeVertex} (hcard : T.card = 4)
    (hdist : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → cubeHammingDist u v ≤ 2)
    (hnoface : ¬∃ f : CubeFace, T ⊆ cubeFaceVertices f) :
    T = parityCubeVertices false ∨ T = parityCubeVertices true ∨
      ∃ v : CubeVertex, T = cubeCornerTet v := by
  let T₀ := T.filter (fun v ↦ cubeVertexParity v = false)
  let T₁ := T.filter (fun v ↦ cubeVertexParity v = true)
  have hpart : T₀ ∪ T₁ = T := by
    ext v; simp only [T₀, T₁, Finset.mem_union, Finset.mem_filter]
    cases cubeVertexParity v <;> simp
  have hdisj : Disjoint T₀ T₁ := Finset.disjoint_left.mpr fun v hv0 hv1 ↦ by
    simp only [T₀, T₁, Finset.mem_filter] at hv0 hv1
    exact absurd (hv0.2.symm.trans hv1.2) Bool.false_ne_true
  have hsum : T₀.card + T₁.card = 4 := by rw [← Finset.card_union_of_disjoint hdisj, hpart, hcard]
  have hsub0 : T₀ ⊆ parityCubeVertices false := fun v hv ↦
    mem_parityCubeVertices.mpr (Finset.mem_filter.mp hv).2
  have hsub1 : T₁ ⊆ parityCubeVertices true := fun v hv ↦
    mem_parityCubeVertices.mpr (Finset.mem_filter.mp hv).2
  by_cases h04 : T₀.card = 4
  · have hEq : T₀ = parityCubeVertices false :=
      Finset.eq_of_subset_of_card_le hsub0 (by rw [card_parityCubeVertices, h04])
    have h10 : T₁ = ∅ := Finset.card_eq_zero.mp (by omega)
    exact Or.inl (by rw [← hpart, h10, Finset.union_empty, hEq])
  · by_cases h00 : T₀.card = 0
    · have hEq : T₁ = parityCubeVertices true :=
        Finset.eq_of_subset_of_card_le hsub1 (by rw [card_parityCubeVertices]; omega)
      exact Or.inr (Or.inl (by rw [← hpart, Finset.card_eq_zero.mp h00, Finset.empty_union, hEq]))
    · by_cases h03 : T₀.card = 3
      · rcases Finset.card_eq_one.mp (by omega : T₁.card = 1) with ⟨v, hvEq⟩
        have hv1 := Finset.mem_filter.mp (hvEq ▸ Finset.mem_singleton_self v)
        refine Or.inr (Or.inr ⟨v, eq_cubeCornerTet_of_split (S := T₀) hv1.1
          (fun u hu ↦ (Finset.mem_filter.mp hu).1) h03 (by rw [← hvEq, hpart])
          (fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2, hv1.2]) hdist⟩)
      · by_cases h01 : T₀.card = 1
        · rcases Finset.card_eq_one.mp h01 with ⟨v, hvEq⟩
          have hv0 := Finset.mem_filter.mp (hvEq ▸ Finset.mem_singleton_self v)
          have h13 : T₁.card = 3 := by omega
          refine Or.inr (Or.inr ⟨v, eq_cubeCornerTet_of_split (S := T₁) hv0.1
            (fun u hu ↦ (Finset.mem_filter.mp hu).1) h13
            (by rw [Finset.union_comm, ← hvEq, hpart])
            (fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2, hv0.2]) hdist⟩)
        · rcases Finset.card_eq_two.mp (by omega : T₀.card = 2) with ⟨a, b, hab, hT0_eq⟩
          have ha := Finset.mem_filter.mp (hT0_eq ▸ by simp : a ∈ T₀)
          have hb := Finset.mem_filter.mp (hT0_eq ▸ by simp : b ∈ T₀)
          rcases two_even_vertices_face_antipode a b ha.2 hb.2 hab with ⟨f, haf, hbf, hanti⟩
          exfalso; apply hnoface; refine ⟨f, fun w hw ↦ ?_⟩
          rw [← hpart, Finset.mem_union] at hw
          rcases hw with hw0 | hw1
          · rw [hT0_eq, Finset.mem_insert, Finset.mem_singleton] at hw0
            rcases hw0 with rfl | rfl <;> assumption
          · have hw' := Finset.mem_filter.mp hw1
            have haw : a ≠ w := fun h ↦ by subst h; simp_all
            have hbw : b ≠ w := fun h ↦ by subst h; simp_all
            by_contra hnf
            exact hanti w hw'.2 hnf ⟨hdist a ha.1 w hw'.1 haw, hdist b hb.1 w hw'.1 hbw⟩

private theorem hasUniformCutParity_of_parityCubeVertices_edges :
    ∀ c : CubeCutConfig, ∀ p : Bool,
      (∀ u ∈ parityCubeVertices p, ∀ v ∈ parityCubeVertices p, u ≠ v →
        ({u, v} : Finset CubeVertex) ∈ cubeOrigEdges ∪ cubeConfigCuts c) →
      HasUniformCutParity c p := by
  decide

private theorem card_valid_cornerTets_lt_five :
    ∀ c : CubeCutConfig, ¬HasUniformCutParity c false → ¬HasUniformCutParity c true →
      (Finset.univ.filter (fun v : CubeVertex ↦
        ∀ u ∈ cubeCornerTet v, ∀ w ∈ cubeCornerTet v, u ≠ w →
          ({u, w} : Finset CubeVertex) ∈ cubeOrigEdges ∪ cubeConfigCuts c)).card < 5 := by
  decide

/-- Any configuration `c : CubeCutConfig` admitting a 5-tetrahedron decomposition must have
uniform cut parity (`HasUniformCutParity c false` or `HasUniformCutParity c true`). -/
theorem hasUniformCutParity_of_fiveTetDecomposition {c : CubeCutConfig}
    (D : CubeFiveTetDecomposition c) :
    HasUniformCutParity c false ∨ HasUniformCutParity c true := by
  by_contra hnot; rw [not_or] at hnot; rcases hnot with ⟨hf, ht⟩
  let validV := Finset.univ.filter (fun v : CubeVertex ↦
    ∀ u ∈ cubeCornerTet v, ∀ w ∈ cubeCornerTet v, u ≠ w →
      ({u, w} : Finset CubeVertex) ∈ cubeOrigEdges ∪ cubeConfigCuts c)
  have hsub : D.tets ⊆ validV.image cubeCornerTet := by
    intro T hT
    have hcard := D.card_eq_four T hT
    have hnoface :=
      not_subset_cubeFaceVertices_of_affineIndependent hcard (D.affineIndependent T hT)
    have hpair_mem : ∀ u ∈ T, ∀ v ∈ T, u ≠ v →
        ({u, v} : Finset CubeVertex) ∈ cubeOrigEdges ∪ cubeConfigCuts c := fun u hu v hv huv ↦
      D.edges_allowed T hT {u, v} (fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption)
        (Finset.card_pair huv)
    have hdist : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → cubeHammingDist u v ≤ 2 := fun u hu v hv huv ↦ by
      have hmem := hpair_mem u hu v hv huv; rw [Finset.mem_union] at hmem
      rcases hmem with horig | hcut
      · rcases Finset.mem_biUnion.mp horig with ⟨a, _, ha⟩
        rcases Finset.mem_image.mp ha with ⟨b, hb, hab⟩
        have hd : cubeHammingDist a b = 1 := (Finset.mem_filter.mp hb).2
        have hpa : u ∈ ({a, b} : Finset CubeVertex) := by rw [hab]; simp
        have hpb : v ∈ ({a, b} : Finset CubeVertex) := by rw [hab]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpa hpb
        rcases hpa with rfl | rfl <;> rcases hpb with rfl | rfl
        · exact absurd rfl huv
        · omega
        · rw [cubeHammingDist_symm_aux]; omega
        · exact absurd rfl huv
      · rcases Finset.mem_image.mp hcut with ⟨f, _, hfeq⟩
        have huP := (mem_cubeFaceCut.mp (by rw [hfeq]; simp : u ∈ cubeFaceCut f (c f))).2
        have hvP := (mem_cubeFaceCut.mp (by rw [hfeq]; simp : v ∈ cubeFaceCut f (c f))).2
        rw [cubeHammingDist_eq_two_of_parity_eq u v huv (huP.trans hvP.symm)]
    rcases candidate_of_no_antipodes_no_face hcard hdist hnoface with rfl | rfl | ⟨v, rfl⟩
    · exact False.elim (hf (hasUniformCutParity_of_parityCubeVertices_edges c false hpair_mem))
    · exact False.elim (ht (hasUniformCutParity_of_parityCubeVertices_edges c true hpair_mem))
    · exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpair_mem⟩, rfl⟩
  have hle : D.tets.card ≤ (validV.image cubeCornerTet).card := Finset.card_le_card hsub
  have hle2 : (validV.image cubeCornerTet).card ≤ validV.card := Finset.card_image_le
  have hlt : validV.card < 5 := card_valid_cornerTets_lt_five c hf ht
  have h5 := D.card_tets; omega

/-- A 5-tetrahedron decomposition of the unit cube conforming to face-cut configuration `c` exists
if and only if `c` has uniform cut parity (`false` or `true`). -/
theorem nonempty_cubeFiveTetDecomposition_iff (c : CubeCutConfig) :
    Nonempty (CubeFiveTetDecomposition c) ↔
      HasUniformCutParity c false ∨ HasUniformCutParity c true :=
  ⟨fun ⟨D⟩ ↦ hasUniformCutParity_of_fiveTetDecomposition D,
   fun h ↦ h.elim (fun hf ↦ ⟨canonicalFiveTetDecomposition hf⟩)
     (fun ht ↦ ⟨canonicalFiveTetDecomposition ht⟩)⟩

end Papers.arxiv_2208_07128

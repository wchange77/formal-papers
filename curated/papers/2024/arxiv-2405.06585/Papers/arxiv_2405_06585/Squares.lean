module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Buescu, Emma D'Aniello, Henrique M.
   Oliveira, "Huygens Synchronization of Three Aligned Clocks", arXiv:2405.06585,
   https://arxiv.org/abs/2405.06585, DOI: https://doi.org/10.1007/s11071-024-10524-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06585.Symmetries

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Huygens Synchronization of Three Aligned Clocks: Four Sub-Squares and Cone Monotonicity

Formalization of Section 4 (*The study of the dynamics restricted to $S_{10}$*) of
*Huygens Synchronization of Three Aligned Clocks* (`arXiv:2405.06585`,
`BuescuDanielloOliveiraSubimission.tex`, lines 1036–1410):

1. **Four sub-squares and edges**: `smallSquare1`–`smallSquare4`, `edgeL1`–`edgeL4`, `(uCoord,
   vCoord)` and interior characterizations, closedness, compactness, convexity,
   `closure (interior _) = _`, tiling of `squareSet 1 0`, `centerRotSymm` actions, pairwise
   intersections, and images of `edgeL1`–`edgeL4`.
2. **Positivity and zeros of `phiMap` on `smallSquare1`**: `phiMap_nonneg_on_smallSquare1`,
   `phiMap_pos_on_smallSquare1`, `phiMap_eq_zero_iff_on_smallSquare1`, and
   `phiMap_pos_on_interior_smallSquare1`.
3. **Forward invariance and convergence on `smallSquare2` / `smallSquare3`**: monotonicity of
   `(uCoord, vCoord)`, forward invariance of `smallSquare2`, `smallSquare3`, and interiors, and
   orbit convergence to `(π, π)` and `(π, -π)`.
4. **No diagonal exit and backward dynamics on `smallSquare1`**:
   `stepMap_image_smallSquare1_inter_smallSquare4`,
   `stepMap_image_smallSquare4_inter_smallSquare1`, backward invariance of `smallSquare1` and
   `interior smallSquare1`, `(uCoord, vCoord)` monotonicity, and backward convergence to `(0, 0)`.
5. **Cone monotonicity on `smallSquare1 ∪ smallSquare2`**: horizontal/vertical cone equivalences,
   monotonicity and strict monotonicity of `stepMap a` in `(uCoord, vCoord)` on
   `smallSquare1 ∪ smallSquare2`, backward horizontal cone preservation on `smallSquare1`, and
   forward vertical cone preservation on `smallSquare2`.

## Main declarations

- `Papers.arxiv_2405_06585.smallSquare1`–`smallSquare4`, `edgeL1`–`edgeL4`,
  `squareSet_one_zero_eq_union_smallSquares`, `stepMap_image_edgeL1_subset`,
  `stepMap_image_edgeL2_subset`
- `Papers.arxiv_2405_06585.phiMap_pos_on_smallSquare1`,
  `phiMap_eq_zero_iff_on_smallSquare1`, `phiMap_pos_on_interior_smallSquare1`
- `Papers.arxiv_2405_06585.mapsTo_stepMap_smallSquare2`,
  `tendsto_stepMap_iterate_smallSquare2`, `mapsTo_stepMap_smallSquare3`,
  `tendsto_stepMap_iterate_smallSquare3`
- `Papers.arxiv_2405_06585.stepMap_image_smallSquare1_inter_smallSquare4`,
  `mapsTo_stepHomeomorph_symm_smallSquare1`, `tendsto_stepHomeomorph_symm_iterate_smallSquare1`
- `Papers.arxiv_2405_06585.sub_snd_lt_sub_fst_iff_uv`, `sub_fst_lt_sub_snd_iff_uv`,
  `abs_sub_fst_le_abs_sub_snd_iff_uv`, `stepMap_uv_mono_on_topHalf`,
  `stepHomeomorph_symm_preserves_strictHorizOrder_on_smallSquare1`,
  `stepMap_preserves_strictVertOrder_on_smallSquare2`

## Source correspondence

`BuescuDanielloOliveiraSubimission.tex` (Section 4):
Lines 1037–1107 (`smallSquare1`–`smallSquare4`, `edgeL1`–`edgeL4`), lines 1114–1120
(`phiMap_pos_on_smallSquare1`), lines 1360–1409 (sub-square convergence and cone monotonicity).
-/

@[expose] public section

namespace Papers.arxiv_2405_06585

open scoped Topology

section SmallSquaresAndEdges

private noncomputable def uvCLE : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun z := (uCoord z, vCoord z)
  invFun w := ((w.1 - w.2) / 2, (w.1 + w.2) / 2)
  map_add' _ _ := Prod.ext (by simp [uCoord_def]; ring) (by simp [vCoord_def]; ring)
  map_smul' _ _ := Prod.ext (by simp [uCoord_def]; ring) (by simp [vCoord_def]; ring)
  left_inv z := Prod.ext (by simp [uCoord_def, vCoord_def]; ring)
    (by simp [uCoord_def, vCoord_def]; ring)
  right_inv w := Prod.ext (by simp [uCoord_def]; ring) (by simp [vCoord_def]; ring)
  continuous_toFun := by simp only [uCoord_def, vCoord_def]; fun_prop
  continuous_invFun := by fun_prop

private lemma uvBox_eq_preimage {s : Set (ℝ × ℝ)} {u₁ u₂ v₁ v₂ : ℝ}
    (h : ∀ z, z ∈ s ↔ u₁ ≤ uCoord z ∧ uCoord z ≤ u₂ ∧ v₁ ≤ vCoord z ∧ vCoord z ≤ v₂) :
    s = uvCLE.toHomeomorph ⁻¹' (Set.Icc u₁ u₂ ×ˢ Set.Icc v₁ v₂) := by
  ext z; rw [h]; change _ ↔ uCoord z ∈ Set.Icc u₁ u₂ ∧ vCoord z ∈ Set.Icc v₁ v₂
  simp only [Set.mem_Icc, and_assoc]

private lemma mem_interior_uvBox {s : Set (ℝ × ℝ)} {u₁ u₂ v₁ v₂ : ℝ}
    (h : s = uvCLE.toHomeomorph ⁻¹' (Set.Icc u₁ u₂ ×ˢ Set.Icc v₁ v₂)) (z : ℝ × ℝ) :
    z ∈ interior s ↔ u₁ < uCoord z ∧ uCoord z < u₂ ∧ v₁ < vCoord z ∧ vCoord z < v₂ := by
  rw [h, ← uvCLE.toHomeomorph.preimage_interior, interior_prod_eq, interior_Icc, interior_Icc]
  change uCoord z ∈ Set.Ioo u₁ u₂ ∧ vCoord z ∈ Set.Ioo v₁ v₂ ↔ _; simp only [Set.mem_Ioo, and_assoc]

private lemma isClosed_uvBox {s : Set (ℝ × ℝ)} {u₁ u₂ v₁ v₂ : ℝ}
    (h : s = uvCLE.toHomeomorph ⁻¹' (Set.Icc u₁ u₂ ×ˢ Set.Icc v₁ v₂)) : IsClosed s := by
  rw [h]; exact (isClosed_Icc.prod isClosed_Icc).preimage uvCLE.toHomeomorph.continuous

private lemma isCompact_uvBox {s : Set (ℝ × ℝ)} {u₁ u₂ v₁ v₂ : ℝ}
    (h : s = uvCLE.toHomeomorph ⁻¹' (Set.Icc u₁ u₂ ×ˢ Set.Icc v₁ v₂)) : IsCompact s := by
  rw [h, uvCLE.toHomeomorph.isCompact_preimage]; exact isCompact_Icc.prod isCompact_Icc

private lemma convex_uvBox {s : Set (ℝ × ℝ)} {u₁ u₂ v₁ v₂ : ℝ}
    (h : s = uvCLE.toHomeomorph ⁻¹' (Set.Icc u₁ u₂ ×ˢ Set.Icc v₁ v₂)) : Convex ℝ s := by
  have hlin : s = uvCLE.toLinearMap ⁻¹' (Set.Icc u₁ u₂ ×ˢ Set.Icc v₁ v₂) := h
  rw [hlin]; exact ((convex_Icc u₁ u₂).prod (convex_Icc v₁ v₂)).linear_preimage uvCLE.toLinearMap

private lemma closure_interior_uvBox {s : Set (ℝ × ℝ)} {u₁ u₂ v₁ v₂ : ℝ} (hu : u₁ < u₂)
    (hv : v₁ < v₂) (h : s = uvCLE.toHomeomorph ⁻¹' (Set.Icc u₁ u₂ ×ˢ Set.Icc v₁ v₂)) :
    closure (interior s) = s := by
  rw [h, ← uvCLE.toHomeomorph.preimage_interior, ← uvCLE.toHomeomorph.preimage_closure,
    interior_prod_eq, interior_Icc, interior_Icc, closure_prod_eq, closure_Ioo hu.ne,
    closure_Ioo hv.ne]

private lemma eq_pi_zero_of_uv {z : ℝ × ℝ} (hu : uCoord z = Real.pi)
    (hv : vCoord z = -Real.pi) : z = (Real.pi, 0) := by
  rw [uCoord_def] at hu; rw [vCoord_def] at hv; exact Prod.ext (by linarith) (by linarith)

/-- Lower-left sub-square $s_1 \subset S_{10}$. -/
noncomputable def smallSquare1 : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | z.1 - Real.pi ≤ z.2 ∧ z.2 ≤ z.1 ∧ -z.1 ≤ z.2 ∧ z.2 ≤ -z.1 + Real.pi}

/-- Definitional equation for `smallSquare1`. -/
lemma smallSquare1_def : smallSquare1 =
    {z : ℝ × ℝ | z.1 - Real.pi ≤ z.2 ∧ z.2 ≤ z.1 ∧ -z.1 ≤ z.2 ∧ z.2 ≤ -z.1 + Real.pi} := rfl

/-- Membership characterization for `smallSquare1`. -/
@[simp, grind =] lemma mem_smallSquare1_iff (z : ℝ × ℝ) : z ∈ smallSquare1 ↔
    z.1 - Real.pi ≤ z.2 ∧ z.2 ≤ z.1 ∧ -z.1 ≤ z.2 ∧ z.2 ≤ -z.1 + Real.pi := Iff.rfl

/-- Membership characterization for `smallSquare1` in `(uCoord, vCoord)` coordinates. -/
theorem mem_smallSquare1_iff_uv (z : ℝ × ℝ) : z ∈ smallSquare1 ↔
    0 ≤ uCoord z ∧ uCoord z ≤ Real.pi ∧ -Real.pi ≤ vCoord z ∧ vCoord z ≤ 0 := by
  rw [mem_smallSquare1_iff, uCoord_def, vCoord_def]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

private lemma smallSquare1_eq_preimage :
    smallSquare1 = uvCLE.toHomeomorph ⁻¹' (Set.Icc 0 Real.pi ×ˢ Set.Icc (-Real.pi) 0) :=
  uvBox_eq_preimage mem_smallSquare1_iff_uv

/-- Interior membership characterization for `smallSquare1` in `(uCoord, vCoord)` coordinates. -/
theorem mem_interior_smallSquare1_iff_uv (z : ℝ × ℝ) : z ∈ interior smallSquare1 ↔
    0 < uCoord z ∧ uCoord z < Real.pi ∧ -Real.pi < vCoord z ∧ vCoord z < 0 :=
  mem_interior_uvBox smallSquare1_eq_preimage z

/-- `smallSquare1` is closed in `ℝ × ℝ`. -/
theorem isClosed_smallSquare1 : IsClosed smallSquare1 := isClosed_uvBox smallSquare1_eq_preimage

/-- `smallSquare1` is compact in `ℝ × ℝ`. -/
theorem isCompact_smallSquare1 : IsCompact smallSquare1 := isCompact_uvBox smallSquare1_eq_preimage

/-- `smallSquare1` is convex in `ℝ × ℝ`. -/
theorem convex_smallSquare1 : Convex ℝ smallSquare1 := convex_uvBox smallSquare1_eq_preimage

/-- `smallSquare1` equals the closure of its interior. -/
theorem closure_interior_smallSquare1 : closure (interior smallSquare1) = smallSquare1 :=
  closure_interior_uvBox Real.pi_pos (neg_lt_zero.mpr Real.pi_pos) smallSquare1_eq_preimage

/-- Upper sub-square $s_2 \subset S_{10}$. -/
noncomputable def smallSquare2 : Set (ℝ × ℝ) := {z : ℝ × ℝ |
    z.1 - Real.pi ≤ z.2 ∧ z.2 ≤ z.1 ∧ -z.1 + Real.pi ≤ z.2 ∧ z.2 ≤ -z.1 + 2 * Real.pi}

/-- Definitional equation for `smallSquare2`. -/
lemma smallSquare2_def : smallSquare2 = {z : ℝ × ℝ |
    z.1 - Real.pi ≤ z.2 ∧ z.2 ≤ z.1 ∧ -z.1 + Real.pi ≤ z.2 ∧ z.2 ≤ -z.1 + 2 * Real.pi} := rfl

/-- Membership characterization for `smallSquare2`. -/
@[simp, grind =] lemma mem_smallSquare2_iff (z : ℝ × ℝ) : z ∈ smallSquare2 ↔
    z.1 - Real.pi ≤ z.2 ∧ z.2 ≤ z.1 ∧ -z.1 + Real.pi ≤ z.2 ∧ z.2 ≤ -z.1 + 2 * Real.pi := Iff.rfl

/-- Membership characterization for `smallSquare2` in `(uCoord, vCoord)` coordinates. -/
theorem mem_smallSquare2_iff_uv (z : ℝ × ℝ) : z ∈ smallSquare2 ↔
    Real.pi ≤ uCoord z ∧ uCoord z ≤ 2 * Real.pi ∧ -Real.pi ≤ vCoord z ∧ vCoord z ≤ 0 := by
  rw [mem_smallSquare2_iff, uCoord_def, vCoord_def]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

private lemma smallSquare2_eq_preimage : smallSquare2 = uvCLE.toHomeomorph ⁻¹'
    (Set.Icc Real.pi (2 * Real.pi) ×ˢ Set.Icc (-Real.pi) 0) :=
  uvBox_eq_preimage mem_smallSquare2_iff_uv

/-- Interior membership characterization for `smallSquare2` in `(uCoord, vCoord)` coordinates. -/
theorem mem_interior_smallSquare2_iff_uv (z : ℝ × ℝ) : z ∈ interior smallSquare2 ↔
    Real.pi < uCoord z ∧ uCoord z < 2 * Real.pi ∧ -Real.pi < vCoord z ∧ vCoord z < 0 :=
  mem_interior_uvBox smallSquare2_eq_preimage z

/-- `smallSquare2` is closed in `ℝ × ℝ`. -/
theorem isClosed_smallSquare2 : IsClosed smallSquare2 := isClosed_uvBox smallSquare2_eq_preimage

/-- `smallSquare2` is compact in `ℝ × ℝ`. -/
theorem isCompact_smallSquare2 : IsCompact smallSquare2 := isCompact_uvBox smallSquare2_eq_preimage

/-- `smallSquare2` is convex in `ℝ × ℝ`. -/
theorem convex_smallSquare2 : Convex ℝ smallSquare2 := convex_uvBox smallSquare2_eq_preimage

/-- `smallSquare2` equals the closure of its interior. -/
theorem closure_interior_smallSquare2 : closure (interior smallSquare2) = smallSquare2 :=
  closure_interior_uvBox (by linarith [Real.pi_pos]) (neg_lt_zero.mpr Real.pi_pos)
    smallSquare2_eq_preimage

/-- Lower sub-square $s_3 \subset S_{10}$. -/
noncomputable def smallSquare3 : Set (ℝ × ℝ) := {z : ℝ × ℝ |
    z.1 - 2 * Real.pi ≤ z.2 ∧ z.2 ≤ z.1 - Real.pi ∧ -z.1 ≤ z.2 ∧ z.2 ≤ -z.1 + Real.pi}

/-- Definitional equation for `smallSquare3`. -/
lemma smallSquare3_def : smallSquare3 = {z : ℝ × ℝ |
    z.1 - 2 * Real.pi ≤ z.2 ∧ z.2 ≤ z.1 - Real.pi ∧ -z.1 ≤ z.2 ∧ z.2 ≤ -z.1 + Real.pi} := rfl

/-- Membership characterization for `smallSquare3`. -/
@[simp, grind =] lemma mem_smallSquare3_iff (z : ℝ × ℝ) : z ∈ smallSquare3 ↔
    z.1 - 2 * Real.pi ≤ z.2 ∧ z.2 ≤ z.1 - Real.pi ∧ -z.1 ≤ z.2 ∧ z.2 ≤ -z.1 + Real.pi := Iff.rfl

/-- Membership characterization for `smallSquare3` in `(uCoord, vCoord)` coordinates. -/
theorem mem_smallSquare3_iff_uv (z : ℝ × ℝ) : z ∈ smallSquare3 ↔
    0 ≤ uCoord z ∧ uCoord z ≤ Real.pi ∧ -2 * Real.pi ≤ vCoord z ∧ vCoord z ≤ -Real.pi := by
  rw [mem_smallSquare3_iff, uCoord_def, vCoord_def]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

private lemma smallSquare3_eq_preimage : smallSquare3 = uvCLE.toHomeomorph ⁻¹'
    (Set.Icc 0 Real.pi ×ˢ Set.Icc (-2 * Real.pi) (-Real.pi)) :=
  uvBox_eq_preimage mem_smallSquare3_iff_uv

/-- Interior membership characterization for `smallSquare3` in `(uCoord, vCoord)` coordinates. -/
theorem mem_interior_smallSquare3_iff_uv (z : ℝ × ℝ) : z ∈ interior smallSquare3 ↔
    0 < uCoord z ∧ uCoord z < Real.pi ∧ -2 * Real.pi < vCoord z ∧ vCoord z < -Real.pi :=
  mem_interior_uvBox smallSquare3_eq_preimage z

/-- `smallSquare3` is closed in `ℝ × ℝ`. -/
theorem isClosed_smallSquare3 : IsClosed smallSquare3 := isClosed_uvBox smallSquare3_eq_preimage

/-- `smallSquare3` is compact in `ℝ × ℝ`. -/
theorem isCompact_smallSquare3 : IsCompact smallSquare3 := isCompact_uvBox smallSquare3_eq_preimage

/-- `smallSquare3` is convex in `ℝ × ℝ`. -/
theorem convex_smallSquare3 : Convex ℝ smallSquare3 := convex_uvBox smallSquare3_eq_preimage

/-- `smallSquare3` equals the closure of its interior. -/
theorem closure_interior_smallSquare3 : closure (interior smallSquare3) = smallSquare3 :=
  closure_interior_uvBox Real.pi_pos (by linarith [Real.pi_pos]) smallSquare3_eq_preimage

/-- Upper-right sub-square $s_4 \subset S_{10}$. -/
noncomputable def smallSquare4 : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | z.1 - 2 * Real.pi ≤ z.2 ∧ z.2 ≤ z.1 - Real.pi ∧
    -z.1 + Real.pi ≤ z.2 ∧ z.2 ≤ -z.1 + 2 * Real.pi}

/-- Definitional equation for `smallSquare4`. -/
lemma smallSquare4_def : smallSquare4 = {z : ℝ × ℝ | z.1 - 2 * Real.pi ≤ z.2 ∧
    z.2 ≤ z.1 - Real.pi ∧ -z.1 + Real.pi ≤ z.2 ∧ z.2 ≤ -z.1 + 2 * Real.pi} := rfl

/-- Membership characterization for `smallSquare4`. -/
@[simp, grind =] lemma mem_smallSquare4_iff (z : ℝ × ℝ) : z ∈ smallSquare4 ↔
    z.1 - 2 * Real.pi ≤ z.2 ∧ z.2 ≤ z.1 - Real.pi ∧
      -z.1 + Real.pi ≤ z.2 ∧ z.2 ≤ -z.1 + 2 * Real.pi := Iff.rfl

/-- Membership characterization for `smallSquare4` in `(uCoord, vCoord)` coordinates. -/
theorem mem_smallSquare4_iff_uv (z : ℝ × ℝ) : z ∈ smallSquare4 ↔ Real.pi ≤ uCoord z ∧
    uCoord z ≤ 2 * Real.pi ∧ -2 * Real.pi ≤ vCoord z ∧ vCoord z ≤ -Real.pi := by
  rw [mem_smallSquare4_iff, uCoord_def, vCoord_def]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

private lemma smallSquare4_eq_preimage : smallSquare4 = uvCLE.toHomeomorph ⁻¹'
    (Set.Icc Real.pi (2 * Real.pi) ×ˢ Set.Icc (-2 * Real.pi) (-Real.pi)) :=
  uvBox_eq_preimage mem_smallSquare4_iff_uv

/-- Interior membership characterization for `smallSquare4` in `(uCoord, vCoord)` coordinates. -/
theorem mem_interior_smallSquare4_iff_uv (z : ℝ × ℝ) : z ∈ interior smallSquare4 ↔
    Real.pi < uCoord z ∧ uCoord z < 2 * Real.pi ∧
      -2 * Real.pi < vCoord z ∧ vCoord z < -Real.pi :=
  mem_interior_uvBox smallSquare4_eq_preimage z

/-- `smallSquare4` is closed in `ℝ × ℝ`. -/
theorem isClosed_smallSquare4 : IsClosed smallSquare4 := isClosed_uvBox smallSquare4_eq_preimage

/-- `smallSquare4` is compact in `ℝ × ℝ`. -/
theorem isCompact_smallSquare4 : IsCompact smallSquare4 := isCompact_uvBox smallSquare4_eq_preimage

/-- `smallSquare4` is convex in `ℝ × ℝ`. -/
theorem convex_smallSquare4 : Convex ℝ smallSquare4 := convex_uvBox smallSquare4_eq_preimage

/-- `smallSquare4` equals the closure of its interior. -/
theorem closure_interior_smallSquare4 : closure (interior smallSquare4) = smallSquare4 :=
  closure_interior_uvBox (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    smallSquare4_eq_preimage

/-- Partition of `squareSet 1 0` into the four sub-squares `s₁`, `s₂`, `s₃`, `s₄`. -/
theorem squareSet_one_zero_eq_union_smallSquares :
    squareSet 1 0 = smallSquare1 ∪ smallSquare2 ∪ smallSquare3 ∪ smallSquare4 := by
  ext z
  simp only [Set.mem_union, mem_squareSet_iff_uv, mem_smallSquare1_iff_uv,
    mem_smallSquare2_iff_uv, mem_smallSquare3_iff_uv, mem_smallSquare4_iff_uv,
    Int.cast_one, Int.cast_zero]
  constructor
  · intro ⟨hu0, hu2, hv2, hv0⟩
    rcases le_total (uCoord z) Real.pi with hu | hu <;>
      rcases le_total (vCoord z) (-Real.pi) with hv | hv
    · exact Or.inl (Or.inr ⟨by linarith, hu, by linarith, hv⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨by linarith, hu, hv, by linarith⟩))
    · exact Or.inr ⟨hu, by linarith, by linarith, hv⟩
    · exact Or.inl (Or.inl (Or.inr ⟨hu, by linarith, hv, by linarith⟩))
  · rintro (((h | h) | h) | h) <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Inclusion `smallSquare1 ⊆ squareSet 1 0`. -/
theorem smallSquare1_subset_squareSet : smallSquare1 ⊆ squareSet 1 0 := fun _ hz ↦ by
  rw [squareSet_one_zero_eq_union_smallSquares]; exact Or.inl (Or.inl (Or.inl hz))

/-- Inclusion `smallSquare2 ⊆ squareSet 1 0`. -/
theorem smallSquare2_subset_squareSet : smallSquare2 ⊆ squareSet 1 0 := fun _ hz ↦ by
  rw [squareSet_one_zero_eq_union_smallSquares]; exact Or.inl (Or.inl (Or.inr hz))

/-- Inclusion `smallSquare3 ⊆ squareSet 1 0`. -/
theorem smallSquare3_subset_squareSet : smallSquare3 ⊆ squareSet 1 0 := fun _ hz ↦ by
  rw [squareSet_one_zero_eq_union_smallSquares]; exact Or.inl (Or.inr hz)

/-- Inclusion `smallSquare4 ⊆ squareSet 1 0`. -/
theorem smallSquare4_subset_squareSet : smallSquare4 ⊆ squareSet 1 0 := fun _ hz ↦ by
  rw [squareSet_one_zero_eq_union_smallSquares]; exact Or.inr hz

/-- Internal $\pi$-rotation `centerRotSymm` maps `smallSquare1` onto `smallSquare4`. -/
theorem centerRotSymm_image_smallSquare1 : centerRotSymm '' smallSquare1 = smallSquare4 := by
  rw [centerRotSymm.image_eq_preimage_symm]; ext z
  simp only [Set.mem_preimage, centerRotSymm_symm_apply, mem_smallSquare1_iff_uv,
    mem_smallSquare4_iff_uv, uCoord_def, vCoord_def]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Internal $\pi$-rotation `centerRotSymm` maps `smallSquare2` onto `smallSquare3`. -/
theorem centerRotSymm_image_smallSquare2 : centerRotSymm '' smallSquare2 = smallSquare3 := by
  rw [centerRotSymm.image_eq_preimage_symm]; ext z
  simp only [Set.mem_preimage, centerRotSymm_symm_apply, mem_smallSquare2_iff_uv,
    mem_smallSquare3_iff_uv, uCoord_def, vCoord_def]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

private lemma centerRotSymm_comp_self :
    (centerRotSymm ∘ centerRotSymm : (ℝ × ℝ) → (ℝ × ℝ)) = id :=
  funext fun z ↦ Prod.ext (by simp) (by simp)

/-- Internal $\pi$-rotation `centerRotSymm` maps `smallSquare3` onto `smallSquare2`. -/
theorem centerRotSymm_image_smallSquare3 : centerRotSymm '' smallSquare3 = smallSquare2 := by
  rw [← centerRotSymm_image_smallSquare2, ← Set.image_comp, centerRotSymm_comp_self, Set.image_id]

/-- Internal $\pi$-rotation `centerRotSymm` maps `smallSquare4` onto `smallSquare1`. -/
theorem centerRotSymm_image_smallSquare4 : centerRotSymm '' smallSquare4 = smallSquare1 := by
  rw [← centerRotSymm_image_smallSquare1, ← Set.image_comp, centerRotSymm_comp_self, Set.image_id]

/-- Internal $\pi$-rotation `centerRotSymm` maps `interior smallSquare2` onto
`interior smallSquare3`. -/
theorem centerRotSymm_image_interior_smallSquare2 :
    centerRotSymm '' interior smallSquare2 = interior smallSquare3 := by
  rw [centerRotSymm.image_interior, centerRotSymm_image_smallSquare2]

/-- Intersection of `smallSquare1` and `smallSquare2` along the shared closed upper-right edge. -/
theorem smallSquare1_inter_smallSquare2 : smallSquare1 ∩ smallSquare2 =
    {z : ℝ × ℝ | z.1 ∈ Set.Icc (Real.pi / 2) Real.pi ∧ z.2 = Real.pi - z.1} := by
  ext z; simp only [Set.mem_inter_iff, mem_smallSquare1_iff_uv, mem_smallSquare2_iff_uv,
    Set.mem_Icc, uCoord_def, vCoord_def]
  change _ ↔ (Real.pi / 2 ≤ z.1 ∧ z.1 ≤ Real.pi) ∧ z.2 = Real.pi - z.1
  exact ⟨fun ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
      ⟨by linarith, by linarith, by linarith, by linarith⟩⟩⟩

/-- Intersection of `smallSquare1` and `smallSquare3` along the shared closed lower-right edge. -/
theorem smallSquare1_inter_smallSquare3 : smallSquare1 ∩ smallSquare3 =
    {z : ℝ × ℝ | z.1 ∈ Set.Icc (Real.pi / 2) Real.pi ∧ z.2 = z.1 - Real.pi} := by
  ext z; simp only [Set.mem_inter_iff, mem_smallSquare1_iff_uv, mem_smallSquare3_iff_uv,
    Set.mem_Icc, uCoord_def, vCoord_def]
  change _ ↔ (Real.pi / 2 ≤ z.1 ∧ z.1 ≤ Real.pi) ∧ z.2 = z.1 - Real.pi
  exact ⟨fun ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
      ⟨by linarith, by linarith, by linarith, by linarith⟩⟩⟩

/-- Intersection of `smallSquare1` and `smallSquare4` is the singleton `{(Real.pi, 0)}`. -/
theorem smallSquare1_inter_smallSquare4 : smallSquare1 ∩ smallSquare4 = {(Real.pi, 0)} := by
  ext z; simp only [Set.mem_inter_iff, mem_smallSquare1_iff_uv, mem_smallSquare4_iff_uv,
    Set.mem_singleton_iff, uCoord_def, vCoord_def]
  exact ⟨fun ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩⟩ ↦ Prod.ext (by linarith) (by linarith),
    fun hz ↦ by subst hz; constructor <;> refine ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos], by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩

/-- Intersection of `smallSquare2` and `smallSquare3` is the singleton `{(Real.pi, 0)}`. -/
theorem smallSquare2_inter_smallSquare3 : smallSquare2 ∩ smallSquare3 = {(Real.pi, 0)} := by
  ext z; simp only [Set.mem_inter_iff, mem_smallSquare2_iff_uv, mem_smallSquare3_iff_uv,
    Set.mem_singleton_iff, uCoord_def, vCoord_def]
  exact ⟨fun ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩⟩ ↦ Prod.ext (by linarith) (by linarith),
    fun hz ↦ by subst hz; constructor <;> refine ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos], by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩

/-- Open upper-right edge $l_1$ of `smallSquare1`. -/
noncomputable def edgeL1 : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | z.1 ∈ Set.Ioo (Real.pi / 2) Real.pi ∧ z.2 = Real.pi - z.1}

/-- Definitional equation for `edgeL1`. -/
lemma edgeL1_def : edgeL1 =
    {z : ℝ × ℝ | z.1 ∈ Set.Ioo (Real.pi / 2) Real.pi ∧ z.2 = Real.pi - z.1} := rfl

/-- Membership characterization for `edgeL1`. -/
@[simp, grind =] lemma mem_edgeL1_iff (z : ℝ × ℝ) :
    z ∈ edgeL1 ↔ z.1 ∈ Set.Ioo (Real.pi / 2) Real.pi ∧ z.2 = Real.pi - z.1 := Iff.rfl

/-- Open lower-right edge $l_2$ of `smallSquare1`. -/
noncomputable def edgeL2 : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | z.1 ∈ Set.Ioo (Real.pi / 2) Real.pi ∧ z.2 = z.1 - Real.pi}

/-- Definitional equation for `edgeL2`. -/
lemma edgeL2_def : edgeL2 =
    {z : ℝ × ℝ | z.1 ∈ Set.Ioo (Real.pi / 2) Real.pi ∧ z.2 = z.1 - Real.pi} := rfl

/-- Membership characterization for `edgeL2`. -/
@[simp, grind =] lemma mem_edgeL2_iff (z : ℝ × ℝ) :
    z ∈ edgeL2 ↔ z.1 ∈ Set.Ioo (Real.pi / 2) Real.pi ∧ z.2 = z.1 - Real.pi := Iff.rfl

/-- Open upper-left edge $l_3$ of `smallSquare1`. -/
noncomputable def edgeL3 : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | z.1 ∈ Set.Ioo 0 (Real.pi / 2) ∧ z.2 = z.1}

/-- Definitional equation for `edgeL3`. -/
lemma edgeL3_def : edgeL3 = {z : ℝ × ℝ | z.1 ∈ Set.Ioo 0 (Real.pi / 2) ∧ z.2 = z.1} := rfl

/-- Membership characterization for `edgeL3`. -/
@[simp, grind =] lemma mem_edgeL3_iff (z : ℝ × ℝ) :
    z ∈ edgeL3 ↔ z.1 ∈ Set.Ioo 0 (Real.pi / 2) ∧ z.2 = z.1 := Iff.rfl

/-- Open lower-left edge $l_4$ of `smallSquare1`. -/
noncomputable def edgeL4 : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | z.1 ∈ Set.Ioo 0 (Real.pi / 2) ∧ z.2 = -z.1}

/-- Definitional equation for `edgeL4`. -/
lemma edgeL4_def : edgeL4 = {z : ℝ × ℝ | z.1 ∈ Set.Ioo 0 (Real.pi / 2) ∧ z.2 = -z.1} := rfl

/-- Membership characterization for `edgeL4`. -/
@[simp, grind =] lemma mem_edgeL4_iff (z : ℝ × ℝ) :
    z ∈ edgeL4 ↔ z.1 ∈ Set.Ioo 0 (Real.pi / 2) ∧ z.2 = -z.1 := Iff.rfl

/-- Inclusion `edgeL1 ⊆ smallSquare1`. -/
theorem edgeL1_subset_smallSquare1 : edgeL1 ⊆ smallSquare1 := fun _ hz ↦ by
  rw [mem_edgeL1_iff, Set.mem_Ioo] at hz; rw [mem_smallSquare1_iff]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Inclusion `edgeL2 ⊆ smallSquare1`. -/
theorem edgeL2_subset_smallSquare1 : edgeL2 ⊆ smallSquare1 := fun _ hz ↦ by
  rw [mem_edgeL2_iff, Set.mem_Ioo] at hz; rw [mem_smallSquare1_iff]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Inclusion `edgeL3 ⊆ smallSquare1`. -/
theorem edgeL3_subset_smallSquare1 : edgeL3 ⊆ smallSquare1 := fun _ hz ↦ by
  rw [mem_edgeL3_iff, Set.mem_Ioo] at hz; rw [mem_smallSquare1_iff]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Inclusion `edgeL4 ⊆ smallSquare1`. -/
theorem edgeL4_subset_smallSquare1 : edgeL4 ⊆ smallSquare1 := fun _ hz ↦ by
  rw [mem_edgeL4_iff, Set.mem_Ioo] at hz; rw [mem_smallSquare1_iff]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Explicit coordinate formula for `stepMap a` on `edgeL1`. -/
theorem stepMap_edgeL1_apply (a x : ℝ) :
    stepMap a (x, Real.pi - x) = (x + 3 * a * Real.sin x, Real.pi - x + 3 * a * Real.sin x) := by
  refine Prod.ext ?_ ?_ <;> (simp only [stepMap_apply, fMap_def, Real.sin_pi_sub]; ring)

/-- Explicit coordinate formula for `stepMap a` on `edgeL2`. -/
theorem stepMap_edgeL2_apply (a x : ℝ) :
    stepMap a (x, x - Real.pi) = (x + a * Real.sin x, x - Real.pi - a * Real.sin x) := by
  refine Prod.ext ?_ ?_ <;> (simp only [stepMap_apply, fMap_def, Real.sin_sub_pi]; ring)

private lemma stepMap_on_edgeL1 {a : ℝ} {z : ℝ × ℝ} (hz : z ∈ edgeL1) :
    stepMap a z = (z.1 + 3 * a * Real.sin z.1, Real.pi - z.1 + 3 * a * Real.sin z.1) := by
  rw [mem_edgeL1_iff] at hz
  rw [show z = (z.1, Real.pi - z.1) from Prod.ext rfl hz.2, stepMap_edgeL1_apply]

private lemma stepMap_on_edgeL2 {a : ℝ} {z : ℝ × ℝ} (hz : z ∈ edgeL2) :
    stepMap a z = (z.1 + a * Real.sin z.1, z.1 - Real.pi - a * Real.sin z.1) := by
  rw [mem_edgeL2_iff] at hz
  rw [show z = (z.1, z.1 - Real.pi) from Prod.ext rfl hz.2, stepMap_edgeL2_apply]

/-- On `edgeL1`, `stepMap a` moves strictly right and strictly upward for `0 < a`. -/
theorem stepMap_edgeL1_lt {a : ℝ} (ha0 : 0 < a) {z : ℝ × ℝ} (hz : z ∈ edgeL1) :
    z.1 < (stepMap a z).1 ∧ z.2 < (stepMap a z).2 := by
  rw [stepMap_on_edgeL1 hz]; rw [mem_edgeL1_iff, Set.mem_Ioo] at hz
  have hsin : 0 < Real.sin z.1 :=
    Real.sin_pos_of_pos_of_lt_pi (lt_trans (half_pos Real.pi_pos) hz.1.1) hz.1.2
  exact ⟨by nlinarith, by nlinarith⟩

/-- For `0 < a < 1 / 6`, `stepMap a` maps `edgeL1` into `interior smallSquare2`. -/
theorem stepMap_image_edgeL1_subset {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    stepMap a '' edgeL1 ⊆ interior smallSquare2 := by
  rintro w ⟨z, hz, rfl⟩
  rw [stepMap_on_edgeL1 hz, mem_interior_smallSquare2_iff_uv, uCoord_apply, vCoord_apply]
  rw [mem_edgeL1_iff, Set.mem_Ioo] at hz
  have hsin_pos : 0 < Real.sin z.1 :=
    Real.sin_pos_of_pos_of_lt_pi (lt_trans (half_pos Real.pi_pos) hz.1.1) hz.1.2
  have hsin_le : Real.sin z.1 ≤ 1 := Real.sin_le_one z.1
  have hbound : 6 * a * Real.sin z.1 < Real.pi := by nlinarith [Real.two_le_pi]
  exact ⟨by nlinarith, by linarith, by linarith, by linarith⟩

/-- On `edgeL2`, `stepMap a` moves strictly right and strictly downward for `0 < a`. -/
theorem stepMap_edgeL2_lt {a : ℝ} (ha0 : 0 < a) {z : ℝ × ℝ} (hz : z ∈ edgeL2) :
    z.1 < (stepMap a z).1 ∧ (stepMap a z).2 < z.2 := by
  rw [stepMap_on_edgeL2 hz]; rw [mem_edgeL2_iff, Set.mem_Ioo] at hz
  have hsin : 0 < Real.sin z.1 :=
    Real.sin_pos_of_pos_of_lt_pi (lt_trans (half_pos Real.pi_pos) hz.1.1) hz.1.2
  exact ⟨by nlinarith, by nlinarith⟩

/-- For `0 < a < 1 / 6`, `stepMap a` maps `edgeL2` into `interior smallSquare3`. -/
theorem stepMap_image_edgeL2_subset {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    stepMap a '' edgeL2 ⊆ interior smallSquare3 := by
  rintro w ⟨z, hz, rfl⟩
  rw [stepMap_on_edgeL2 hz, mem_interior_smallSquare3_iff_uv, uCoord_apply, vCoord_apply]
  rw [mem_edgeL2_iff, Set.mem_Ioo] at hz
  have hsin_pos : 0 < Real.sin z.1 :=
    Real.sin_pos_of_pos_of_lt_pi (lt_trans (half_pos Real.pi_pos) hz.1.1) hz.1.2
  have hsin_le : Real.sin z.1 ≤ 1 := Real.sin_le_one z.1
  have hbound : 2 * a * Real.sin z.1 < Real.pi := by nlinarith [Real.two_le_pi]
  exact ⟨by linarith, by linarith, by linarith, by nlinarith⟩

/-- Inclusion `edgeL3 ⊆ linePlus 0`. -/
theorem edgeL3_subset_linePlus : edgeL3 ⊆ linePlus 0 := fun _ hz ↦ by
  rw [mem_edgeL3_iff] at hz; rw [mem_linePlus_iff]; simp [hz.2]

/-- Inclusion `edgeL4 ⊆ lineMinus 0`. -/
theorem edgeL4_subset_lineMinus : edgeL4 ⊆ lineMinus 0 := fun _ hz ↦ by
  rw [mem_edgeL4_iff] at hz; rw [mem_lineMinus_iff]; simp [hz.2]

end SmallSquaresAndEdges

section PhiMapPositivity

private lemma phiMap_eq_two_mul_sin_half_cos_half_add_sin (z : ℝ × ℝ) :
    phiMap z.1 z.2 = 2 * Real.sin (uCoord z / 2) * Real.cos (vCoord z / 2) + Real.sin z.1 := by
  rw [phiMap_def, show 2 * Real.sin z.1 + Real.sin z.2 = (Real.sin z.1 + Real.sin z.2) +
      Real.sin z.1 by ring, Real.sin_add_sin, uCoord_def, vCoord_def]
  have hcos : Real.cos ((z.1 - z.2) / 2) = Real.cos ((z.2 - z.1) / 2) := by
    rw [← Real.cos_neg]; congr 1; ring
  rw [hcos]

private lemma sin_half_cos_half_nonneg_on_smallSquare1 {z : ℝ × ℝ} (hz : z ∈ smallSquare1) :
    0 ≤ Real.sin (uCoord z / 2) ∧ 0 ≤ Real.cos (vCoord z / 2) := by
  rw [mem_smallSquare1_iff_uv] at hz
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]),
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])⟩

private lemma fst_bounds_on_smallSquare1 {z : ℝ × ℝ} (hz : z ∈ smallSquare1) :
    0 ≤ z.1 ∧ z.1 ≤ Real.pi := by
  rw [mem_smallSquare1_iff] at hz; exact ⟨by linarith, by linarith⟩

/-- Nonnegativity of `phiMap z.1 z.2` throughout `smallSquare1`. -/
theorem phiMap_nonneg_on_smallSquare1 {z : ℝ × ℝ} (hz : z ∈ smallSquare1) : 0 ≤ phiMap z.1 z.2 := by
  rw [phiMap_eq_two_mul_sin_half_cos_half_add_sin]
  obtain ⟨hsinu, hcosv⟩ := sin_half_cos_half_nonneg_on_smallSquare1 hz
  obtain ⟨hx0, hxpi⟩ := fst_bounds_on_smallSquare1 hz
  have hsinx : 0 ≤ Real.sin z.1 := Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxpi
  positivity

/-- Strict positivity of `phiMap z.1 z.2` on `smallSquare1 \ {(0, 0), (Real.pi, 0)}`. -/
theorem phiMap_pos_on_smallSquare1 {z : ℝ × ℝ} (hz : z ∈ smallSquare1) (h0 : z ≠ (0, 0))
    (hpi : z ≠ (Real.pi, 0)) : 0 < phiMap z.1 z.2 := by
  rw [phiMap_eq_two_mul_sin_half_cos_half_add_sin]
  obtain ⟨hsinu, hcosv⟩ := sin_half_cos_half_nonneg_on_smallSquare1 hz
  obtain ⟨hx0, hxpi⟩ := fst_bounds_on_smallSquare1 hz
  have hz' := hz; rw [mem_smallSquare1_iff] at hz'
  have hx0_lt : 0 < z.1 := lt_of_le_of_ne hx0 fun h ↦ h0 (Prod.ext h.symm (by linarith))
  have hxpi_lt : z.1 < Real.pi := lt_of_le_of_ne hxpi fun h ↦ hpi (Prod.ext h (by linarith))
  have hsinx : 0 < Real.sin z.1 := Real.sin_pos_of_pos_of_lt_pi hx0_lt hxpi_lt
  linarith [mul_nonneg (mul_nonneg zero_le_two hsinu) hcosv]

/-- Exact characterization of the zeros of `phiMap` on `smallSquare1`. -/
theorem phiMap_eq_zero_iff_on_smallSquare1 {z : ℝ × ℝ} (hz : z ∈ smallSquare1) :
    phiMap z.1 z.2 = 0 ↔ z = (0, 0) ∨ z = (Real.pi, 0) := by
  constructor
  · intro hzero; by_contra hne; push Not at hne
    exact (phiMap_pos_on_smallSquare1 hz hne.1 hne.2).ne' hzero
  · rintro (rfl | rfl) <;> simp [phiMap_def]

/-- Strict positivity of `phiMap z.1 z.2` on `interior smallSquare1`. -/
theorem phiMap_pos_on_interior_smallSquare1 {z : ℝ × ℝ} (hz : z ∈ interior smallSquare1) :
    0 < phiMap z.1 z.2 := by
  have hmem : z ∈ smallSquare1 := interior_subset hz
  rw [mem_interior_smallSquare1_iff_uv] at hz
  refine phiMap_pos_on_smallSquare1 hmem ?_ ?_
  · intro h; subst h; simp at hz
  · intro h; subst h; simp [vCoord_apply] at hz

end PhiMapPositivity

section ForwardDynamicsSmallSquare2And3

private lemma isFixedPt_stepMap_pi_zero (a : ℝ) : stepMap a (Real.pi, 0) = (Real.pi, 0) := by
  have h := isFixedPt_stepMap_fixedPtP2 a 0 0
  change stepMap a (fixedPtP2 0 0) = fixedPtP2 0 0 at h
  rwa [fixedPtP2_def, Int.cast_zero, mul_zero, zero_mul, add_zero] at h

private lemma centerRotSymm_pi_zero : centerRotSymm (Real.pi, 0) = (Real.pi, 0) :=
  Prod.ext (by simp; ring) (by simp)

private lemma isFixedPt_stepMap_mem_uvBox {a : ℝ} (ha : a ≠ 0) {z : ℝ × ℝ} {u₁ u₂ v₁ v₂ : ℤ}
    (hu1 : (u₁ : ℝ) * Real.pi ≤ uCoord z) (hu2 : uCoord z ≤ (u₂ : ℝ) * Real.pi)
    (hv1 : (v₁ : ℝ) * Real.pi ≤ vCoord z) (hv2 : vCoord z ≤ (v₂ : ℝ) * Real.pi)
    (hfix : Function.IsFixedPt (stepMap a) z) :
    ∃ m n : ℤ, z = ((m : ℝ) * Real.pi, (n : ℝ) * Real.pi) ∧
      u₁ ≤ m + n ∧ m + n ≤ u₂ ∧ v₁ ≤ n - m ∧ n - m ≤ v₂ := by
  change stepMap a z = z at hfix
  have h1 : 2 * Real.sin z.1 + Real.sin z.2 = 0 := by
    have := congr_arg Prod.fst hfix; simp only [stepMap_fst, fMap_def] at this
    exact (mul_eq_zero.mp (by linarith)).resolve_left ha
  have h2 : Real.sin z.1 + 2 * Real.sin z.2 = 0 := by
    have := congr_arg Prod.snd hfix; simp only [stepMap_snd, fMap_def] at this
    exact (mul_eq_zero.mp (by linarith)).resolve_left ha
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp (by linarith : Real.sin z.1 = 0)
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp (by linarith : Real.sin z.2 = 0)
  rw [uCoord_def, ← hm, ← hn] at hu1 hu2; rw [vCoord_def, ← hm, ← hn] at hv1 hv2
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨m, n, Prod.ext hm.symm hn.symm, ?_, ?_, ?_, ?_⟩
  · rw [← Int.cast_le (R := ℝ), Int.cast_add]; exact (mul_le_mul_iff_left₀ hpi).mp (by linarith)
  · rw [← Int.cast_le (R := ℝ), Int.cast_add]; exact (mul_le_mul_iff_left₀ hpi).mp (by linarith)
  · rw [← Int.cast_le (R := ℝ), Int.cast_sub]; exact (mul_le_mul_iff_left₀ hpi).mp (by linarith)
  · rw [← Int.cast_le (R := ℝ), Int.cast_sub]; exact (mul_le_mul_iff_left₀ hpi).mp (by linarith)

private lemma tendsto_uv_iterate_isFixedPt {f : (ℝ × ℝ) → (ℝ × ℝ)} (hf_cont : Continuous f)
    {S : Set (ℝ × ℝ)} (hS_closed : IsClosed S) {z : ℝ × ℝ} (hmem : ∀ n : ℕ, f^[n] z ∈ S)
    {u' v' : ℝ}
    (hu : Filter.Tendsto (fun n : ℕ ↦ uCoord (f^[n] z)) Filter.atTop (𝓝 u'))
    (hv : Filter.Tendsto (fun n : ℕ ↦ vCoord (f^[n] z)) Filter.atTop (𝓝 v')) :
    ∃ zStar ∈ S, Filter.Tendsto (fun n : ℕ ↦ f^[n] z) Filter.atTop (𝓝 zStar) ∧
      Function.IsFixedPt f zStar ∧ uCoord zStar = u' ∧ vCoord zStar = v' := by
  let zStar : ℝ × ℝ := ((u' - v') / 2, (u' + v') / 2)
  have ht : Filter.Tendsto (fun n : ℕ ↦ f^[n] z) Filter.atTop (𝓝 zStar) :=
    (((hu.sub hv).div_const 2).congr fun n ↦ (fst_eq_uCoord_sub_vCoord (f^[n] z)).symm).prodMk_nhds
      (((hu.add hv).div_const 2).congr fun n ↦ (snd_eq_uCoord_add_vCoord (f^[n] z)).symm)
  have hshift : Filter.Tendsto (fun n : ℕ ↦ f (f^[n] z)) Filter.atTop (𝓝 zStar) :=
    ((Filter.tendsto_add_atTop_iff_nat 1).mpr ht).congr fun n ↦ Function.iterate_succ_apply' f n z
  refine ⟨zStar, hS_closed.mem_of_tendsto ht (Filter.Eventually.of_forall hmem), ht,
    tendsto_nhds_unique (hf_cont.continuousAt.tendsto.comp ht) hshift, ?_, ?_⟩
  · simp [zStar, uCoord_apply]; ring
  · simp [zStar, vCoord_apply]; ring

/-- Monotonicity of `uCoord` under `stepMap a` on `smallSquare2` for `0 ≤ a`. -/
theorem uCoord_le_uCoord_stepMap_on_smallSquare2 {a : ℝ} (ha0 : 0 ≤ a) {z : ℝ × ℝ}
    (hz : z ∈ smallSquare2) : uCoord z ≤ uCoord (stepMap a z) := by
  rw [mem_smallSquare2_iff_uv] at hz; rw [uCoord_stepMap_half, le_add_iff_nonneg_right]
  have hsin : 0 ≤ Real.sin (uCoord z / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith)
  have hcos : 0 ≤ Real.cos (vCoord z / 2) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
  positivity

/-- Monotonicity of `vCoord` under `stepMap a` on `smallSquare2` for `0 ≤ a`. -/
theorem vCoord_le_vCoord_stepMap_on_smallSquare2 {a : ℝ} (ha0 : 0 ≤ a) {z : ℝ × ℝ}
    (hz : z ∈ smallSquare2) : vCoord z ≤ vCoord (stepMap a z) := by
  rw [mem_smallSquare2_iff_uv] at hz; rw [vCoord_stepMap_half, le_add_iff_nonneg_right, mul_assoc]
  have hcos : Real.cos (uCoord z / 2) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
  have hsin : Real.sin (vCoord z / 2) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [Real.pi_pos])
  exact mul_nonneg (by positivity) (mul_nonneg_of_nonpos_of_nonpos hcos hsin)

/-- Forward invariance (`Set.MapsTo`) of `smallSquare2` under `stepMap a` for `0 ≤ a < 1 / 6`. -/
theorem mapsTo_stepMap_smallSquare2 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 6) :
    Set.MapsTo (stepMap a) smallSquare2 smallSquare2 := by
  intro z hz
  have hsq : stepMap a z ∈ squareSet 1 0 :=
    (stepMap_mem_squareSet_iff ha0 ha1 1 0 z).mpr (smallSquare2_subset_squareSet hz)
  rw [mem_squareSet_iff_uv] at hsq; have hu := (mem_smallSquare2_iff_uv z).mp hz
  rw [mem_smallSquare2_iff_uv]
  exact ⟨hu.1.trans (uCoord_le_uCoord_stepMap_on_smallSquare2 ha0 hz), by simpa using hsq.2.1,
    hu.2.2.1.trans (vCoord_le_vCoord_stepMap_on_smallSquare2 ha0 hz), by simpa using hsq.2.2.2⟩

/-- Forward invariance of `interior smallSquare2` under `stepMap a` for `0 ≤ a < 1 / 6`. -/
theorem mapsTo_stepMap_interior_smallSquare2 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 6) :
    Set.MapsTo (stepMap a) (interior smallSquare2) (interior smallSquare2) := by
  intro z hz; have hz_mem : z ∈ smallSquare2 := interior_subset hz
  rw [mem_interior_smallSquare2_iff_uv] at hz ⊢
  have hu_lt : uCoord (stepMap a z) < 2 * Real.pi := by
    simpa using (uCoord_stepMap_lt_iff ha0 ha1 1 z).mpr (by simpa using hz.2.1)
  have hv_lt : vCoord (stepMap a z) < 0 := by
    simpa using (vCoord_stepMap_lt_iff ha0 ha1 0 z).mpr (by simpa using hz.2.2.2)
  exact ⟨lt_of_lt_of_le hz.1 (uCoord_le_uCoord_stepMap_on_smallSquare2 ha0 hz_mem), hu_lt,
    lt_of_lt_of_le hz.2.2.1 (vCoord_le_vCoord_stepMap_on_smallSquare2 ha0 hz_mem), hv_lt⟩

/-- The only fixed points of `stepMap a` (`a ≠ 0`) inside `smallSquare2` are `(Real.pi, 0)` and
`(Real.pi, Real.pi)`. -/
theorem isFixedPt_stepMap_mem_smallSquare2 {a : ℝ} (ha : a ≠ 0) {z : ℝ × ℝ}
    (hz : z ∈ smallSquare2) (hfix : Function.IsFixedPt (stepMap a) z) :
    z = (Real.pi, 0) ∨ z = (Real.pi, Real.pi) := by
  rw [mem_smallSquare2_iff_uv] at hz
  obtain ⟨m, n, hz_eq, h1, h2, h3, h4⟩ := isFixedPt_stepMap_mem_uvBox ha
    (u₁ := 1) (u₂ := 2) (v₁ := -1) (v₂ := 0) (by simpa using hz.1) (by simpa using hz.2.1)
    (by simpa using hz.2.2.1) (by simpa using hz.2.2.2) hfix
  have hmn : (m = 1 ∧ n = 0) ∨ (m = 1 ∧ n = 1) := by omega
  rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hz_eq]

/-- Every orbit starting in `smallSquare2 \ {(Real.pi, 0)}` converges to `(Real.pi, Real.pi)`
under iteration of `stepMap a` for `0 < a < 1 / 6`. -/
theorem tendsto_stepMap_iterate_smallSquare2 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {z : ℝ × ℝ} (hz : z ∈ smallSquare2) (hne : z ≠ (Real.pi, 0)) :
    Filter.Tendsto (fun n : ℕ ↦ (stepMap a)^[n] z) Filter.atTop (𝓝 (Real.pi, Real.pi)) := by
  have hmem : ∀ n : ℕ, (stepMap a)^[n] z ∈ smallSquare2 := fun n ↦
    (mapsTo_stepMap_smallSquare2 ha0.le ha1).iterate n hz
  have hu_mono : Monotone (fun n : ℕ ↦ uCoord ((stepMap a)^[n] z)) :=
    monotone_nat_of_le_succ fun n ↦ Function.iterate_succ_apply' (stepMap a) n z ▸
      uCoord_le_uCoord_stepMap_on_smallSquare2 ha0.le (hmem n)
  have hv_mono : Monotone (fun n : ℕ ↦ vCoord ((stepMap a)^[n] z)) :=
    monotone_nat_of_le_succ fun n ↦ Function.iterate_succ_apply' (stepMap a) n z ▸
      vCoord_le_vCoord_stepMap_on_smallSquare2 ha0.le (hmem n)
  have hu_bdd : BddAbove (Set.range fun n : ℕ ↦ uCoord ((stepMap a)^[n] z)) :=
    ⟨2 * Real.pi, Set.forall_mem_range.mpr fun n ↦ ((mem_smallSquare2_iff_uv _).mp (hmem n)).2.1⟩
  have hv_bdd : BddAbove (Set.range fun n : ℕ ↦ vCoord ((stepMap a)^[n] z)) :=
    ⟨0, Set.forall_mem_range.mpr fun n ↦ ((mem_smallSquare2_iff_uv _).mp (hmem n)).2.2.2⟩
  have hf_cont : Continuous (stepMap a) := (stepHomeomorph a ha0 ha1).continuous
  obtain ⟨zStar, hzStar_mem, ht, hfix, huStar, hvStar⟩ := tendsto_uv_iterate_isFixedPt hf_cont
    isClosed_smallSquare2 hmem (tendsto_atTop_ciSup hu_mono hu_bdd)
    (tendsto_atTop_ciSup hv_mono hv_bdd)
  have hz_not_pi0 : zStar ≠ (Real.pi, 0) := by
    intro hpi0
    have hle_u : uCoord z ≤ uCoord zStar := by simpa [huStar] using le_ciSup hu_bdd 0
    have hle_v : vCoord z ≤ vCoord zStar := by simpa [hvStar] using le_ciSup hv_bdd 0
    have hzu := (mem_smallSquare2_iff_uv z).mp hz
    simp only [hpi0, uCoord_apply, vCoord_apply, add_zero, zero_sub] at hle_u hle_v
    exact hne (eq_pi_zero_of_uv (le_antisymm hle_u hzu.1) (le_antisymm hle_v hzu.2.2.1))
  rwa [← (isFixedPt_stepMap_mem_smallSquare2 ha0.ne' hzStar_mem hfix).resolve_left hz_not_pi0]

/-- Forward invariance (`Set.MapsTo`) of `smallSquare3` under `stepMap a` for `0 ≤ a < 1 / 6`. -/
theorem mapsTo_stepMap_smallSquare3 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 6) :
    Set.MapsTo (stepMap a) smallSquare3 smallSquare3 := by
  intro z hz; rw [← centerRotSymm_image_smallSquare2] at hz ⊢
  rcases hz with ⟨w, hw, rfl⟩
  exact ⟨stepMap a w, mapsTo_stepMap_smallSquare2 ha0 ha1 hw, (stepMap_centerRotSymm a w).symm⟩

/-- Forward invariance of `interior smallSquare3` under `stepMap a` for `0 ≤ a < 1 / 6`. -/
theorem mapsTo_stepMap_interior_smallSquare3 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 6) :
    Set.MapsTo (stepMap a) (interior smallSquare3) (interior smallSquare3) := by
  intro z hz; rw [← centerRotSymm_image_interior_smallSquare2] at hz ⊢
  rcases hz with ⟨w, hw, rfl⟩
  exact ⟨stepMap a w, mapsTo_stepMap_interior_smallSquare2 ha0 ha1 hw,
    (stepMap_centerRotSymm a w).symm⟩

/-- Every orbit starting in `smallSquare3 \ {(Real.pi, 0)}` converges to `(Real.pi, -Real.pi)`
under iteration of `stepMap a` for `0 < a < 1 / 6`. -/
theorem tendsto_stepMap_iterate_smallSquare3 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {z : ℝ × ℝ} (hz : z ∈ smallSquare3) (hne : z ≠ (Real.pi, 0)) :
    Filter.Tendsto (fun n : ℕ ↦ (stepMap a)^[n] z) Filter.atTop (𝓝 (Real.pi, -Real.pi)) := by
  have hz2 : centerRotSymm z ∈ smallSquare2 := by
    rw [← centerRotSymm_image_smallSquare3]; exact ⟨z, hz, rfl⟩
  have hzz : centerRotSymm (centerRotSymm z) = z := Prod.ext (by simp) (by simp)
  have hne2 : centerRotSymm z ≠ (Real.pi, 0) := by
    intro h; apply hne; have hrot := congr_arg centerRotSymm h
    rwa [hzz, centerRotSymm_pi_zero] at hrot
  have ht := equivariant_tendsto_iterate (stepMap_centerRotSymm a)
    (tendsto_stepMap_iterate_smallSquare2 ha0 ha1 hz2 hne2)
  have hlim : centerRotSymm (Real.pi, Real.pi) = (Real.pi, -Real.pi) :=
    Prod.ext (by simp; ring) (by simp)
  rwa [hzz, hlim] at ht

end ForwardDynamicsSmallSquare2And3

section BackwardDynamicsSmallSquare1

private lemma sin_half_cos_half_shift (z : ℝ × ℝ) :
    Real.sin (uCoord z / 2) = Real.cos ((Real.pi - uCoord z) / 2) ∧
      Real.cos (vCoord z / 2) = Real.sin ((vCoord z + Real.pi) / 2) ∧
      Real.cos (uCoord z / 2) = Real.sin ((Real.pi - uCoord z) / 2) ∧
      Real.sin (vCoord z / 2) = -Real.cos ((vCoord z + Real.pi) / 2) := by
  have hu : uCoord z / 2 = Real.pi / 2 - (Real.pi - uCoord z) / 2 := by ring
  have hv : vCoord z / 2 = (vCoord z + Real.pi) / 2 - Real.pi / 2 := by ring
  rw [hu, hv, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, Real.cos_sub_pi_div_two,
    Real.sin_sub_pi_div_two]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- No-diagonal-exit lemma: `stepMap a '' smallSquare1 ∩ smallSquare4 = {(Real.pi, 0)}` for
`0 < a < 1 / 6`. -/
theorem stepMap_image_smallSquare1_inter_smallSquare4 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    stepMap a '' smallSquare1 ∩ smallSquare4 = {(Real.pi, 0)} := by
  ext w; constructor
  · rintro ⟨⟨z, hz1, rfl⟩, hz4⟩
    have hz1' := (mem_smallSquare1_iff_uv z).mp hz1
    have hz4' := (mem_smallSquare4_iff_uv (stepMap a z)).mp hz4
    set p : ℝ := Real.pi - uCoord z; set q : ℝ := vCoord z + Real.pi
    have hp0 : 0 ≤ p := by dsimp [p]; linarith
    have hq0 : 0 ≤ q := by dsimp [q]; linarith
    obtain ⟨hsu, hcv, hcu, hsv⟩ := sin_half_cos_half_shift z
    have hu_eq : uCoord (stepMap a z) - Real.pi =
        -p + 6 * a * Real.cos (p / 2) * Real.sin (q / 2) := by
      rw [uCoord_stepMap_half, hsu, hcv]; dsimp [p, q]; ring
    have hv_eq : vCoord (stepMap a z) + Real.pi =
        q - 2 * a * Real.sin (p / 2) * Real.cos (q / 2) := by
      rw [vCoord_stepMap_half, hcu, hsv]; dsimp [p, q]; ring
    have hsp0 : 0 ≤ Real.sin (p / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by dsimp [p]; linarith [Real.pi_pos])
    have hcq0 : 0 ≤ Real.cos (q / 2) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by dsimp [q]; linarith [Real.pi_pos]) (by dsimp [q]; linarith [Real.pi_pos])
    have hcp0 : 0 ≤ Real.cos (p / 2) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by dsimp [p]; linarith [Real.pi_pos]) (by dsimp [p]; linarith [Real.pi_pos])
    have hsq0 : 0 ≤ Real.sin (q / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by dsimp [q]; linarith [Real.pi_pos])
    have hp_le_3aq : p ≤ 3 * a * q := by
      have h1 : 0 ≤ -p + 6 * a * Real.cos (p / 2) * Real.sin (q / 2) := by rw [← hu_eq]; linarith
      have h2 : 6 * a * Real.cos (p / 2) * Real.sin (q / 2) ≤ 6 * a * 1 * (q / 2) := by
        gcongr
        · exact Real.cos_le_one _
        · exact Real.sin_le (by linarith)
      linarith
    have hq_nonpos : (1 - 3 * a ^ 2) * q ≤ 0 := by
      have h1 : q - 2 * a * Real.sin (p / 2) * Real.cos (q / 2) ≤ 0 := by rw [← hv_eq]; linarith
      have h2 : 2 * a * Real.sin (p / 2) * Real.cos (q / 2) ≤ 2 * a * (p / 2) * 1 := by
        gcongr
        · exact Real.sin_le (by linarith)
        · exact Real.cos_le_one _
      nlinarith
    have hq_eq : q = 0 := by
      by_contra hq_ne
      exact absurd
        (mul_pos (by nlinarith) (lt_of_le_of_ne hq0 (Ne.symm hq_ne))) (not_lt_of_ge hq_nonpos)
    have hp_eq : p = 0 := le_antisymm (by nlinarith) hp0
    have hz_eq : z = (Real.pi, 0) := eq_pi_zero_of_uv (by dsimp [p] at hp_eq; linarith)
      (by dsimp [q] at hq_eq; linarith)
    rw [Set.mem_singleton_iff, hz_eq, isFixedPt_stepMap_pi_zero a]
  · intro hw; rw [Set.mem_singleton_iff] at hw; subst hw
    refine ⟨⟨(Real.pi, 0), ?_, isFixedPt_stepMap_pi_zero a⟩, ?_⟩ <;>
      · simp [mem_smallSquare1_iff, mem_smallSquare4_iff]; linarith [Real.pi_pos]

/-- Symmetric no-diagonal-exit lemma: `stepMap a '' smallSquare4 ∩ smallSquare1 = {(Real.pi, 0)}`
for `0 < a < 1 / 6`. -/
theorem stepMap_image_smallSquare4_inter_smallSquare1 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    stepMap a '' smallSquare4 ∩ smallSquare1 = {(Real.pi, 0)} := by
  have h1 : stepMap a '' smallSquare4 ∩ smallSquare1 =
      centerRotSymm '' (stepMap a '' smallSquare1 ∩ smallSquare4) := by
    rw [Set.image_inter centerRotSymm.injective, centerRotSymm_image_smallSquare4,
      ← Set.image_comp, show centerRotSymm ∘ stepMap a = stepMap a ∘ centerRotSymm from
        funext fun z ↦ (stepMap_centerRotSymm a z).symm,
      Set.image_comp, centerRotSymm_image_smallSquare1]
  rw [h1, stepMap_image_smallSquare1_inter_smallSquare4 ha0 ha1, Set.image_singleton,
    centerRotSymm_pi_zero]

private lemma vCoord_stepMap_le_on_smallSquare3 {a : ℝ} (ha0 : 0 ≤ a) {z : ℝ × ℝ}
    (hz : z ∈ smallSquare3) : vCoord (stepMap a z) ≤ vCoord z := by
  rw [mem_smallSquare3_iff_uv] at hz; rw [vCoord_stepMap_half, add_le_iff_nonpos_right, mul_assoc]
  have hcos : 0 ≤ Real.cos (uCoord z / 2) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
  have hsin : Real.sin (vCoord z / 2) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [Real.pi_pos]) (by linarith)
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos hcos hsin)

private lemma cos_half_eq_zero_iff_eq_pi {t : ℝ} (h0 : 0 ≤ t) (hpi : t ≤ Real.pi)
    (hcos : Real.cos (t / 2) = 0) : t = Real.pi := by
  have h := Real.injOn_cos (x₁ := t / 2) (x₂ := Real.pi / 2) ⟨by linarith, by linarith⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by rw [hcos, Real.cos_pi_div_two])
  linarith

/-- Backward invariance (`Set.MapsTo`) of `smallSquare1` under `(stepHomeomorph a ha0 ha1).symm`
for `0 < a < 1 / 6`. -/
theorem mapsTo_stepHomeomorph_symm_smallSquare1 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Set.MapsTo (stepHomeomorph a ha0 ha1).symm smallSquare1 smallSquare1 := by
  intro z hz; set w := (stepHomeomorph a ha0 ha1).symm z
  have hw_step : stepMap a w = z := stepMap_stepHomeomorph_symm a ha0 ha1 z
  have hw_sq : w ∈ squareSet 1 0 := (stepMap_mem_squareSet_iff ha0.le ha1 1 0 w).mp
    (by rw [hw_step]; exact smallSquare1_subset_squareSet hz)
  rw [squareSet_one_zero_eq_union_smallSquares] at hw_sq
  rcases hw_sq with ((hw1 | hw2) | hw3) | hw4
  · exact hw1
  · have hu_w := (mem_smallSquare2_iff_uv w).mp hw2; have hu_z := (mem_smallSquare1_iff_uv z).mp hz
    have hu_le : uCoord w ≤ uCoord z := by
      rw [← hw_step]; exact uCoord_le_uCoord_stepMap_on_smallSquare2 ha0.le hw2
    have hu_eq : uCoord w = Real.pi := le_antisymm (by linarith) hu_w.1
    have hu_step_eq : uCoord (stepMap a w) = Real.pi := by rw [hw_step]; linarith
    rw [uCoord_stepMap_half, hu_eq, Real.sin_pi_div_two, mul_one] at hu_step_eq
    have hcos : Real.cos (vCoord w / 2) = 0 :=
      (mul_eq_zero.mp (by linarith : a * Real.cos (vCoord w / 2) = 0)).resolve_left ha0.ne'
    have hv_eq : vCoord w = -Real.pi := by
      have ht := cos_half_eq_zero_iff_eq_pi (t := -vCoord w) (by linarith) (by linarith)
        (by simpa [neg_div, Real.cos_neg] using hcos)
      linarith
    rw [eq_pi_zero_of_uv hu_eq hv_eq]; simp [mem_smallSquare1_iff]; linarith [Real.pi_pos]
  · have hv_w := (mem_smallSquare3_iff_uv w).mp hw3; have hv_z := (mem_smallSquare1_iff_uv z).mp hz
    have hv_le : vCoord z ≤ vCoord w := by
      rw [← hw_step]; exact vCoord_stepMap_le_on_smallSquare3 ha0.le hw3
    have hv_eq : vCoord w = -Real.pi := le_antisymm hv_w.2.2.2 (by linarith)
    have hv_step_eq : vCoord (stepMap a w) = -Real.pi := by rw [hw_step]; linarith
    rw [vCoord_stepMap_half, hv_eq, neg_div, Real.sin_neg, Real.sin_pi_div_two] at hv_step_eq
    have hcos : Real.cos (uCoord w / 2) = 0 :=
      (mul_eq_zero.mp (by linarith : a * Real.cos (uCoord w / 2) = 0)).resolve_left ha0.ne'
    rw [eq_pi_zero_of_uv (cos_half_eq_zero_iff_eq_pi hv_w.1 hv_w.2.1 hcos) hv_eq]
    simp [mem_smallSquare1_iff]; linarith [Real.pi_pos]
  · have hz_inter : z ∈ stepMap a '' smallSquare4 ∩ smallSquare1 := ⟨⟨w, hw4, hw_step⟩, hz⟩
    rw [stepMap_image_smallSquare4_inter_smallSquare1 ha0 ha1, Set.mem_singleton_iff] at hz_inter
    have hweq : stepHomeomorph a ha0 ha1 w = stepHomeomorph a ha0 ha1 (Real.pi, 0) := by
      simp only [stepHomeomorph_apply, hw_step, hz_inter, isFixedPt_stepMap_pi_zero a]
    rw [(stepHomeomorph a ha0 ha1).injective hweq]
    simp [mem_smallSquare1_iff]; linarith [Real.pi_pos]

/-- Backward invariance of `interior smallSquare1` under `(stepHomeomorph a ha0 ha1).symm` for
`0 < a < 1 / 6`. -/
theorem mapsTo_stepHomeomorph_symm_interior_smallSquare1 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Set.MapsTo (stepHomeomorph a ha0 ha1).symm (interior smallSquare1) (interior smallSquare1) := by
  intro z hz; set w := (stepHomeomorph a ha0 ha1).symm z
  have hw_step : stepMap a w = z := stepMap_stepHomeomorph_symm a ha0 ha1 z
  have hw_uv := (mem_smallSquare1_iff_uv w).mp
    (mapsTo_stepHomeomorph_symm_smallSquare1 ha0 ha1 (interior_subset hz))
  have hz_uv := (mem_interior_smallSquare1_iff_uv z).mp hz
  rw [mem_interior_smallSquare1_iff_uv]
  refine ⟨lt_of_le_of_ne hw_uv.1 fun h ↦ ?_, lt_of_le_of_ne hw_uv.2.1 fun h ↦ ?_,
    lt_of_le_of_ne hw_uv.2.2.1 fun h ↦ ?_, lt_of_le_of_ne hw_uv.2.2.2 fun h ↦ ?_⟩
  · have hz0 : uCoord z = 0 := by rw [← hw_step, uCoord_stepMap_half, ← h]; simp
    linarith [hz_uv.1]
  · have hcos : 0 ≤ Real.cos (vCoord w / 2) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
    have hzpi : Real.pi ≤ uCoord z := by
      rw [← hw_step, uCoord_stepMap_half, h, Real.sin_pi_div_two]; nlinarith
    linarith [hz_uv.2.1]
  · have hcos : 0 ≤ Real.cos (uCoord w / 2) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
    have hzpi : vCoord z ≤ -Real.pi := by
      rw [← hw_step, vCoord_stepMap_half, ← h, neg_div, Real.sin_neg, Real.sin_pi_div_two]
      nlinarith
    linarith [hz_uv.2.2.1]
  · have hz0 : vCoord z = 0 := by rw [← hw_step, vCoord_stepMap_half, h]; simp
    linarith [hz_uv.2.2.2]

/-- On `smallSquare1`, `uCoord ((stepHomeomorph a ha0 ha1).symm z) ≤ uCoord z`. -/
theorem uCoord_stepHomeomorph_symm_le_on_smallSquare1 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {z : ℝ × ℝ} (hz : z ∈ smallSquare1) :
    uCoord ((stepHomeomorph a ha0 ha1).symm z) ≤ uCoord z := by
  set w := (stepHomeomorph a ha0 ha1).symm z
  obtain ⟨hsinu, hcosv⟩ := sin_half_cos_half_nonneg_on_smallSquare1
    (mapsTo_stepHomeomorph_symm_smallSquare1 ha0 ha1 hz)
  have hw : stepMap a w = z := stepMap_stepHomeomorph_symm a ha0 ha1 z
  conv_rhs => rw [← hw]
  rw [uCoord_stepMap_half, le_add_iff_nonneg_right]
  positivity

/-- On `smallSquare1`, `vCoord z ≤ vCoord ((stepHomeomorph a ha0 ha1).symm z)`. -/
theorem vCoord_le_vCoord_stepHomeomorph_symm_on_smallSquare1 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {z : ℝ × ℝ} (hz : z ∈ smallSquare1) :
    vCoord z ≤ vCoord ((stepHomeomorph a ha0 ha1).symm z) := by
  set w := (stepHomeomorph a ha0 ha1).symm z
  have hw_uv := (mem_smallSquare1_iff_uv w).mp (mapsTo_stepHomeomorph_symm_smallSquare1 ha0 ha1 hz)
  have hcosu : 0 ≤ Real.cos (uCoord w / 2) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
  have hsinv : Real.sin (vCoord w / 2) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [Real.pi_pos])
  rw [← stepMap_stepHomeomorph_symm a ha0 ha1 z, vCoord_stepMap_half, add_le_iff_nonpos_right,
    mul_assoc]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos hcosu hsinv)

/-- The only fixed points of `stepMap a` (`a ≠ 0`) inside `smallSquare1` are `(0, 0)` and
`(Real.pi, 0)`. -/
theorem isFixedPt_stepMap_mem_smallSquare1 {a : ℝ} (ha : a ≠ 0) {z : ℝ × ℝ}
    (hz : z ∈ smallSquare1) (hfix : Function.IsFixedPt (stepMap a) z) :
    z = (0, 0) ∨ z = (Real.pi, 0) := by
  rw [mem_smallSquare1_iff_uv] at hz
  obtain ⟨m, n, hz_eq, h1, h2, h3, h4⟩ := isFixedPt_stepMap_mem_uvBox ha
    (u₁ := 0) (u₂ := 1) (v₁ := -1) (v₂ := 0) (by simpa using hz.1) (by simpa using hz.2.1)
    (by simpa using hz.2.2.1) (by simpa using hz.2.2.2) hfix
  have hmn : (m = 0 ∧ n = 0) ∨ (m = 1 ∧ n = 0) := by omega
  rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hz_eq]

/-- Every backward orbit starting in `smallSquare1 \ {(Real.pi, 0)}` converges to `(0, 0)` under
iteration of `(stepHomeomorph a ha0 ha1).symm` for `0 < a < 1 / 6`. -/
theorem tendsto_stepHomeomorph_symm_iterate_smallSquare1 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {z : ℝ × ℝ} (hz : z ∈ smallSquare1) (hne : z ≠ (Real.pi, 0)) :
    Filter.Tendsto (fun n : ℕ ↦ (stepHomeomorph a ha0 ha1).symm^[n] z) Filter.atTop
      (𝓝 (0, 0)) := by
  let g : (ℝ × ℝ) → (ℝ × ℝ) := (stepHomeomorph a ha0 ha1).symm
  have hmem : ∀ n : ℕ, g^[n] z ∈ smallSquare1 := fun n ↦
    (mapsTo_stepHomeomorph_symm_smallSquare1 ha0 ha1).iterate n hz
  have hu_anti : Antitone (fun n : ℕ ↦ uCoord (g^[n] z)) :=
    antitone_nat_of_succ_le fun n ↦ Function.iterate_succ_apply' g n z ▸
      uCoord_stepHomeomorph_symm_le_on_smallSquare1 ha0 ha1 (hmem n)
  have hv_mono : Monotone (fun n : ℕ ↦ vCoord (g^[n] z)) :=
    monotone_nat_of_le_succ fun n ↦ Function.iterate_succ_apply' g n z ▸
      vCoord_le_vCoord_stepHomeomorph_symm_on_smallSquare1 ha0 ha1 (hmem n)
  have hu_bdd : BddBelow (Set.range fun n : ℕ ↦ uCoord (g^[n] z)) :=
    ⟨0, Set.forall_mem_range.mpr fun n ↦ ((mem_smallSquare1_iff_uv _).mp (hmem n)).1⟩
  have hv_bdd : BddAbove (Set.range fun n : ℕ ↦ vCoord (g^[n] z)) :=
    ⟨0, Set.forall_mem_range.mpr fun n ↦ ((mem_smallSquare1_iff_uv _).mp (hmem n)).2.2.2⟩
  have hg_cont : Continuous g := (stepHomeomorph a ha0 ha1).continuous_invFun
  obtain ⟨zStar, hzStar_mem, ht, hfix_g, huStar, hvStar⟩ := tendsto_uv_iterate_isFixedPt hg_cont
    isClosed_smallSquare1 hmem (tendsto_atTop_ciInf hu_anti hu_bdd)
    (tendsto_atTop_ciSup hv_mono hv_bdd)
  have hfix : Function.IsFixedPt (stepMap a) zStar := by
    change stepMap a zStar = zStar
    conv_lhs => rw [← show (stepHomeomorph a ha0 ha1).symm zStar = zStar from hfix_g]
    exact stepMap_stepHomeomorph_symm a ha0 ha1 zStar
  have hz_not_pi0 : zStar ≠ (Real.pi, 0) := by
    intro hpi0
    have hle_u : uCoord zStar ≤ uCoord z := by simpa [huStar] using ciInf_le hu_bdd 0
    have hle_v : vCoord z ≤ vCoord zStar := by simpa [hvStar] using le_ciSup hv_bdd 0
    have hzu := (mem_smallSquare1_iff_uv z).mp hz
    simp only [hpi0, uCoord_apply, vCoord_apply, add_zero, zero_sub] at hle_u hle_v
    exact hne (eq_pi_zero_of_uv (le_antisymm hzu.2.1 hle_u) (le_antisymm hle_v hzu.2.2.1))
  rwa [← (isFixedPt_stepMap_mem_smallSquare1 ha0.ne' hzStar_mem hfix).resolve_right hz_not_pi0]

end BackwardDynamicsSmallSquare1

section ConeMonotonicity

/-- Equivalence between the strict horizontal cone order and `(uCoord, vCoord)` order. -/
theorem sub_snd_lt_sub_fst_iff_uv (z₁ z₂ : ℝ × ℝ) :
    z₁.1 < z₂.1 ∧ |z₁.2 - z₂.2| < z₂.1 - z₁.1 ↔
      uCoord z₁ < uCoord z₂ ∧ vCoord z₂ < vCoord z₁ := by
  rw [abs_lt, uCoord_def, uCoord_def, vCoord_def, vCoord_def]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- Equivalence between the strict vertical cone order and `(uCoord, vCoord)` order. -/
theorem sub_fst_lt_sub_snd_iff_uv (z₁ z₂ : ℝ × ℝ) :
    z₁.2 < z₂.2 ∧ |z₁.1 - z₂.1| < z₂.2 - z₁.2 ↔
      uCoord z₁ < uCoord z₂ ∧ vCoord z₁ < vCoord z₂ := by
  rw [abs_lt, uCoord_def, uCoord_def, vCoord_def, vCoord_def]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- Characterization of the closed vertical cone `|z₁.1 - z₂.1| ≤ |z₁.2 - z₂.2|` as comparability
in the `(uCoord, vCoord)` partial order. -/
theorem abs_sub_fst_le_abs_sub_snd_iff_uv (z₁ z₂ : ℝ × ℝ) :
    |z₁.1 - z₂.1| ≤ |z₁.2 - z₂.2| ↔
      (uCoord z₁ ≤ uCoord z₂ ∧ vCoord z₁ ≤ vCoord z₂) ∨
        (uCoord z₂ ≤ uCoord z₁ ∧ vCoord z₂ ≤ vCoord z₁) := by
  rw [uCoord_def, uCoord_def, vCoord_def, vCoord_def]
  rcases le_total z₁.2 z₂.2 with hy | hy
  · rw [abs_of_nonpos (sub_nonpos.mpr hy), neg_sub, abs_le]
    exact ⟨fun ⟨h1, h2⟩ ↦ Or.inl ⟨by linarith, by linarith⟩,
      fun h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hy), abs_le]
    exact ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨by linarith, by linarith⟩,
      fun h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩⟩

private lemma uv_bounds_on_topHalf {z : ℝ × ℝ} (hz : z ∈ smallSquare1 ∪ smallSquare2) :
    0 ≤ uCoord z ∧ uCoord z ≤ 2 * Real.pi ∧ -Real.pi ≤ vCoord z ∧ vCoord z ≤ 0 := by
  rcases hz with h1 | h2
  · rw [mem_smallSquare1_iff_uv] at h1
    exact ⟨h1.1, by linarith [Real.pi_pos], h1.2.2.1, h1.2.2.2⟩
  · rw [mem_smallSquare2_iff_uv] at h2
    exact ⟨by linarith [Real.pi_pos], h2.2.1, h2.2.2.1, h2.2.2.2⟩

private lemma uCoord_stepMap_mono_aux {a : ℝ} (ha0 : 0 ≤ a) {z₁ z₂ : ℝ × ℝ}
    (hz₂ : z₂ ∈ smallSquare1 ∪ smallSquare2) (hvt : -Real.pi ≤ vCoord z₁)
    (hu : uCoord z₁ ≤ uCoord z₂) (hv : vCoord z₁ ≤ vCoord z₂) :
    (1 - 3 * a) * (uCoord z₂ - uCoord z₁) ≤ uCoord (stepMap a z₂) - uCoord (stepMap a z₁) := by
  have hu₂ := uv_bounds_on_topHalf hz₂
  have hsplit : uCoord (stepMap a z₂) - uCoord (stepMap a z₁) = (uCoord z₂ - uCoord z₁) +
      6 * a * (Real.sin (uCoord z₂ / 2) - Real.sin (uCoord z₁ / 2)) * Real.cos (vCoord z₁ / 2) +
      6 * a * Real.sin (uCoord z₂ / 2) * (Real.cos (vCoord z₂ / 2) - Real.cos (vCoord z₁ / 2)) := by
    rw [uCoord_stepMap_half, uCoord_stepMap_half]; ring
  have hlip : |Real.sin (uCoord z₂ / 2) - Real.sin (uCoord z₁ / 2)| ≤
      (uCoord z₂ - uCoord z₁) / 2 := (Real.abs_sin_sub_sin_le _ _).trans_eq <| by
    rw [show uCoord z₂ / 2 - uCoord z₁ / 2 = (uCoord z₂ - uCoord z₁) / 2 by ring,
      abs_of_nonneg (by linarith)]
  have habs : |6 * a * (Real.sin (uCoord z₂ / 2) - Real.sin (uCoord z₁ / 2)) *
      Real.cos (vCoord z₁ / 2)| ≤ 3 * a * (uCoord z₂ - uCoord z₁) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg ha0]
    calc 6 * a * |Real.sin (uCoord z₂ / 2) - Real.sin (uCoord z₁ / 2)| * |Real.cos (vCoord z₁ / 2)|
        ≤ 6 * a * ((uCoord z₂ - uCoord z₁) / 2) * 1 := by gcongr; exact Real.abs_cos_le_one _
      _ = 3 * a * (uCoord z₂ - uCoord z₁) := by ring
  have hsinu₂ : 0 ≤ Real.sin (uCoord z₂ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hcosv : Real.cos (vCoord z₁ / 2) ≤ Real.cos (vCoord z₂ / 2) := by
    rw [← Real.cos_neg (vCoord z₁ / 2), ← Real.cos_neg (vCoord z₂ / 2)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
  have hterm2 : 0 ≤ 6 * a * Real.sin (uCoord z₂ / 2) *
      (Real.cos (vCoord z₂ / 2) - Real.cos (vCoord z₁ / 2)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hcosv)
  linarith [neg_le_of_abs_le habs]

private lemma vCoord_stepMap_mono_aux {a : ℝ} (ha0 : 0 ≤ a) {z₁ z₂ : ℝ × ℝ}
    (hz₁ : z₁ ∈ smallSquare1 ∪ smallSquare2) (hz₂ : z₂ ∈ smallSquare1 ∪ smallSquare2)
    (hu : uCoord z₁ ≤ uCoord z₂) (hv : vCoord z₁ ≤ vCoord z₂) :
    (1 - a) * (vCoord z₂ - vCoord z₁) ≤ vCoord (stepMap a z₂) - vCoord (stepMap a z₁) := by
  have hu₁ := uv_bounds_on_topHalf hz₁; have hu₂ := uv_bounds_on_topHalf hz₂
  have hsplit : vCoord (stepMap a z₂) - vCoord (stepMap a z₁) = (vCoord z₂ - vCoord z₁) +
      2 * a * Real.cos (uCoord z₁ / 2) * (Real.sin (vCoord z₂ / 2) - Real.sin (vCoord z₁ / 2)) +
      2 * a * (Real.cos (uCoord z₂ / 2) - Real.cos (uCoord z₁ / 2)) * Real.sin (vCoord z₂ / 2) := by
    rw [vCoord_stepMap_half, vCoord_stepMap_half]; ring
  have hlip : |Real.sin (vCoord z₂ / 2) - Real.sin (vCoord z₁ / 2)| ≤
      (vCoord z₂ - vCoord z₁) / 2 := (Real.abs_sin_sub_sin_le _ _).trans_eq <| by
    rw [show vCoord z₂ / 2 - vCoord z₁ / 2 = (vCoord z₂ - vCoord z₁) / 2 by ring,
      abs_of_nonneg (by linarith)]
  have habs : |2 * a * Real.cos (uCoord z₁ / 2) *
      (Real.sin (vCoord z₂ / 2) - Real.sin (vCoord z₁ / 2))| ≤ a * (vCoord z₂ - vCoord z₁) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg ha0]
    calc 2 * a * |Real.cos (uCoord z₁ / 2)| * |Real.sin (vCoord z₂ / 2) - Real.sin (vCoord z₁ / 2)|
        ≤ 2 * a * 1 * ((vCoord z₂ - vCoord z₁) / 2) := by gcongr; exact Real.abs_cos_le_one _
      _ = a * (vCoord z₂ - vCoord z₁) := by ring
  have hcosu : Real.cos (uCoord z₂ / 2) ≤ Real.cos (uCoord z₁ / 2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hu₁.1]) (by linarith [hu₂.2.1]) (by linarith)
  have hsinv₂ : Real.sin (vCoord z₂ / 2) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hu₂.2.2.2]) (by linarith [hu₂.2.2.1])
  have hterm2 : 0 ≤ 2 * a * (Real.cos (uCoord z₂ / 2) - Real.cos (uCoord z₁ / 2)) *
      Real.sin (vCoord z₂ / 2) := by
    rw [mul_assoc]
    exact mul_nonneg (by positivity) (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hcosu) hsinv₂)
  linarith [neg_le_of_abs_le habs]

/-- Cone monotonicity of `stepMap a` in `(uCoord, vCoord)` on `smallSquare1 ∪ smallSquare2` for
`0 ≤ a < 1 / 6`. -/
theorem stepMap_uv_mono_on_topHalf {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 6) {z₁ z₂ : ℝ × ℝ}
    (hz₁ : z₁ ∈ smallSquare1 ∪ smallSquare2) (hz₂ : z₂ ∈ smallSquare1 ∪ smallSquare2)
    (hu : uCoord z₁ ≤ uCoord z₂) (hv : vCoord z₁ ≤ vCoord z₂) :
    uCoord (stepMap a z₁) ≤ uCoord (stepMap a z₂) ∧
      vCoord (stepMap a z₁) ≤ vCoord (stepMap a z₂) := by
  have h1 := uv_bounds_on_topHalf hz₁
  have hU := uCoord_stepMap_mono_aux ha0 hz₂ h1.2.2.1 hu hv
  have hV := vCoord_stepMap_mono_aux ha0 hz₁ hz₂ hu hv
  have h13a : 0 ≤ (1 - 3 * a) * (uCoord z₂ - uCoord z₁) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr hu)
  have h1a : 0 ≤ (1 - a) * (vCoord z₂ - vCoord z₁) := mul_nonneg (by linarith) (sub_nonneg.mpr hv)
  exact ⟨by linarith, by linarith⟩

/-- Strict cone monotonicity of `stepMap a` in `(uCoord, vCoord)` on `smallSquare1 ∪ smallSquare2`
for `0 ≤ a < 1 / 6`. -/
theorem stepMap_uv_strictMono_on_topHalf {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 6) {z₁ z₂ : ℝ × ℝ}
    (hz₁ : z₁ ∈ smallSquare1 ∪ smallSquare2) (hz₂ : z₂ ∈ smallSquare1 ∪ smallSquare2)
    (hu : uCoord z₁ < uCoord z₂) (hv : vCoord z₁ < vCoord z₂) :
    uCoord (stepMap a z₁) < uCoord (stepMap a z₂) ∧
      vCoord (stepMap a z₁) < vCoord (stepMap a z₂) := by
  have h1 := uv_bounds_on_topHalf hz₁
  have hU := uCoord_stepMap_mono_aux ha0 hz₂ h1.2.2.1 hu.le hv.le
  have hV := vCoord_stepMap_mono_aux ha0 hz₁ hz₂ hu.le hv.le
  have h13a : 0 < (1 - 3 * a) * (uCoord z₂ - uCoord z₁) := mul_pos (by linarith) (sub_pos.mpr hu)
  have h1a : 0 < (1 - a) * (vCoord z₂ - vCoord z₁) := mul_pos (by linarith) (sub_pos.mpr hv)
  exact ⟨by linarith, by linarith⟩

private lemma stepMap_fst_lt_of_horizCone {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {w₁ w₂ : ℝ × ℝ} (hx : w₂.1 < w₁.1) (hcone : |w₂.2 - w₁.2| < w₁.1 - w₂.1) :
    (stepMap a w₂).1 < (stepMap a w₁).1 := by
  have hsin1 : |Real.sin w₁.1 - Real.sin w₂.1| ≤ w₁.1 - w₂.1 :=
    (Real.abs_sin_sub_sin_le w₁.1 w₂.1).trans_eq (abs_of_pos (sub_pos.mpr hx))
  have hsin2 : |Real.sin w₁.2 - Real.sin w₂.2| ≤ w₁.1 - w₂.1 :=
    (Real.abs_sin_sub_sin_le w₁.2 w₂.2).trans (by rw [abs_sub_comm]; exact hcone.le)
  have hdiff : (stepMap a w₁).1 - (stepMap a w₂).1 = (w₁.1 - w₂.1) +
      2 * a * (Real.sin w₁.1 - Real.sin w₂.1) + a * (Real.sin w₁.2 - Real.sin w₂.2) := by
    simp only [stepMap_fst, fMap_def]; ring
  have habs : |2 * a * (Real.sin w₁.1 - Real.sin w₂.1) + a * (Real.sin w₁.2 - Real.sin w₂.2)| ≤
      3 * a * (w₁.1 - w₂.1) := by
    calc |2 * a * (Real.sin w₁.1 - Real.sin w₂.1) + a * (Real.sin w₁.2 - Real.sin w₂.2)|
        ≤ |2 * a * (Real.sin w₁.1 - Real.sin w₂.1)| + |a * (Real.sin w₁.2 - Real.sin w₂.2)| :=
          abs_add_le _ _
      _ = 2 * a * |Real.sin w₁.1 - Real.sin w₂.1| + a * |Real.sin w₁.2 - Real.sin w₂.2| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos ha0]
      _ ≤ 2 * a * (w₁.1 - w₂.1) + a * (w₁.1 - w₂.1) := by gcongr
      _ = 3 * a * (w₁.1 - w₂.1) := by ring
  have hpos : 0 < (1 - 3 * a) * (w₁.1 - w₂.1) := mul_pos (by linarith) (sub_pos.mpr hx)
  linarith [neg_le_of_abs_le habs]

/-- Backward preservation of the strict horizontal cone order on `smallSquare1` under
`(stepHomeomorph a ha0 ha1).symm` for `0 < a < 1 / 6`. -/
theorem stepHomeomorph_symm_preserves_strictHorizOrder_on_smallSquare1 {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1 / 6) {z₁ z₂ : ℝ × ℝ} (hz₁ : z₁ ∈ smallSquare1) (hz₂ : z₂ ∈ smallSquare1)
    (hx : z₁.1 < z₂.1) (hcone : |z₁.2 - z₂.2| < z₂.1 - z₁.1) :
    (stepHomeomorph a ha0 ha1).symm z₁ ∈ smallSquare1 ∧
      (stepHomeomorph a ha0 ha1).symm z₂ ∈ smallSquare1 ∧
      ((stepHomeomorph a ha0 ha1).symm z₁).1 < ((stepHomeomorph a ha0 ha1).symm z₂).1 ∧
      |((stepHomeomorph a ha0 ha1).symm z₁).2 - ((stepHomeomorph a ha0 ha1).symm z₂).2| <
        ((stepHomeomorph a ha0 ha1).symm z₂).1 - ((stepHomeomorph a ha0 ha1).symm z₁).1 := by
  set w₁ := (stepHomeomorph a ha0 ha1).symm z₁; set w₂ := (stepHomeomorph a ha0 ha1).symm z₂
  have hw₁ : w₁ ∈ smallSquare1 := mapsTo_stepHomeomorph_symm_smallSquare1 ha0 ha1 hz₁
  have hw₂ : w₂ ∈ smallSquare1 := mapsTo_stepHomeomorph_symm_smallSquare1 ha0 ha1 hz₂
  have hstep1 : stepMap a w₁ = z₁ := stepMap_stepHomeomorph_symm a ha0 ha1 z₁
  have hstep2 : stepMap a w₂ = z₂ := stepMap_stepHomeomorph_symm a ha0 ha1 z₂
  have huv := (sub_snd_lt_sub_fst_iff_uv z₁ z₂).mp ⟨hx, hcone⟩
  have hnot_cone : ¬ |w₁.1 - w₂.1| ≤ |w₁.2 - w₂.2| := by
    rw [abs_sub_fst_le_abs_sub_snd_iff_uv]
    rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · have hmono := (stepMap_uv_mono_on_topHalf ha0.le ha1 (Or.inl hw₁) (Or.inl hw₂) hu hv).2
      rw [hstep1, hstep2] at hmono; exact absurd hmono (not_le_of_gt huv.2)
    · have hmono := (stepMap_uv_mono_on_topHalf ha0.le ha1 (Or.inl hw₂) (Or.inl hw₁) hu hv).1
      rw [hstep1, hstep2] at hmono; exact absurd hmono (not_le_of_gt huv.1)
  have hlt_abs : |w₁.2 - w₂.2| < |w₁.1 - w₂.1| := lt_of_not_ge hnot_cone
  have hw_lt : w₁.1 < w₂.1 := by
    rcases lt_trichotomy w₁.1 w₂.1 with h | h | h
    · exact h
    · exfalso; rw [h, sub_self, abs_zero] at hlt_abs
      exact absurd hlt_abs (not_lt_of_ge (abs_nonneg _))
    · exfalso
      have hcone' : |w₂.2 - w₁.2| < w₁.1 - w₂.1 := by
        rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr h)] at hlt_abs
      have hfst := stepMap_fst_lt_of_horizCone ha0 ha1 h hcone'
      rw [hstep1, hstep2] at hfst; exact absurd hfst (not_lt_of_gt hx)
  refine ⟨hw₁, hw₂, hw_lt, ?_⟩
  rwa [abs_of_neg (sub_neg.mpr hw_lt), neg_sub] at hlt_abs

/-- Forward preservation of the strict vertical cone order on `smallSquare2` under `stepMap a` for
`0 ≤ a < 1 / 6`. -/
theorem stepMap_preserves_strictVertOrder_on_smallSquare2 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 6)
    {z₁ z₂ : ℝ × ℝ} (hz₁ : z₁ ∈ smallSquare2) (hz₂ : z₂ ∈ smallSquare2)
    (hy : z₁.2 < z₂.2) (hcone : |z₁.1 - z₂.1| < z₂.2 - z₁.2) :
    (stepMap a z₁).2 < (stepMap a z₂).2 ∧
      |(stepMap a z₁).1 - (stepMap a z₂).1| < (stepMap a z₂).2 - (stepMap a z₁).2 := by
  rw [sub_fst_lt_sub_snd_iff_uv]
  obtain ⟨hu, hv⟩ := (sub_fst_lt_sub_snd_iff_uv z₁ z₂).mp ⟨hy, hcone⟩
  exact stepMap_uv_strictMono_on_topHalf ha0 ha1 (Or.inr hz₁) (Or.inr hz₂) hu hv

end ConeMonotonicity

end Papers.arxiv_2405_06585

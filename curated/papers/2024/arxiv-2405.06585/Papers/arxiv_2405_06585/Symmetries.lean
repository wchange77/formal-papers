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

public import Papers.arxiv_2405_06585.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Huygens Synchronization of Three Aligned Clocks: Invariance and Symmetry

Formalization of Section 3 (*Invariance and symmetry*) of *Huygens Synchronization of Three Aligned
Clocks* (`arXiv:2405.06585`, lines 442–962): invariant diagonal/anti-diagonal lines, half-angle
step formulas, invariant tilted squares, general equivariance, explicit planar symmetries, and
square tiling/internal-symmetry relations.

## Main declarations

- Invariant lines: `linePlus`, `lineMinus`, `mem_linePlus_iff_vCoord`, `mem_lineMinus_iff_uCoord`,
  `stepMap_image_linePlus`, `stepMap_image_lineMinus`, `stepMap_preimage_linePlus`,
  `stepMap_preimage_lineMinus`
- Squares: `uCoord_stepMap_half`, `vCoord_stepMap_half`, `squareSet`, `mem_squareSet_iff_uv`,
  `mem_interior_squareSet_iff_uv`, `isClosed_squareSet`, `isCompact_squareSet`, `convex_squareSet`,
  `mapsTo_stepMap_squareSet`, `stepMap_image_squareSet`, `stepMap_preimage_squareSet`,
  `stepMap_image_interior_squareSet`
- General equivariance: `equivariant_image_eq`, `equivariant_iterate_nat`,
  `equivariant_iterate_int`, `equivariant_tendsto_iterate`
- Symmetries & square relations: `transSymm`, `rotPiSymm`, `reflPlusSymm`, `reflMinusSymm`,
  `centerRotSymm`, `rotPiAroundPiPi`, `reflAntiDiagPiPi`, `squareSet_two_one`,
  `squareSet_one_one`, `squareSet_two_zero`, `centerRotSymm_image_squareSet`,
  `squareSet_two_one_eq_rotPiAroundPiPi`, `squareSet_two_zero_eq_reflAntiDiagPiPi`

## Source correspondence

`BuescuDanielloOliveiraSubimission.tex` (Section 3):
- Lines 462–480 (`\label{lemma_1}`): `linePlus`, `lineMinus`, `stepMap_image_linePlus`,
  `stepMap_image_lineMinus`, `stepMap_preimage_linePlus`, `stepMap_preimage_lineMinus`.
- Lines 503–517 (square invariance): `uCoord_stepMap_half`, `vCoord_stepMap_half`, `squareSet`,
  `mem_squareSet_iff_uv`, `mem_interior_squareSet_iff_uv`, `isClosed_squareSet`,
  `isCompact_squareSet`, `convex_squareSet`, `mapsTo_stepMap_squareSet`, `stepMap_image_squareSet`,
  `stepMap_preimage_squareSet`, `stepMap_image_interior_squareSet`.
- Lines 544–574 (`\label{prop_invariance}`): `equivariant_image_eq`, `equivariant_iterate_nat`,
  `equivariant_iterate_int`, `equivariant_tendsto_iterate`.
- Lines 650–955 (`\label{prop_translations}`, `\label{Prop: S1Rot}`,
  `\label{prop_internal_symmetry}`, `\eqref{S10}`, `\eqref{eq: sym1}`–`\eqref{eq: sym4}`):
  `transSymm`, `rotPiSymm`, `reflPlusSymm`, `reflMinusSymm`, `centerRotSymm`, `rotPiAroundPiPi`,
  `reflAntiDiagPiPi`, and the `squareSet` tiling and internal symmetry relations.
-/

@[expose] public section

namespace Papers.arxiv_2405_06585

section InvariantLines

/-- Diagonal invariant line $\Gamma_k^+ = \{(x, y) : y = x + 2k\pi\}$. -/
noncomputable def linePlus (k : ℤ) : Set (ℝ × ℝ) := {z | z.2 = z.1 + 2 * (k : ℝ) * Real.pi}

/-- Definitional equation for `linePlus`. -/
lemma linePlus_def (k : ℤ) :
    linePlus k = {z : ℝ × ℝ | z.2 = z.1 + 2 * (k : ℝ) * Real.pi} := rfl

/-- Membership characterization for `linePlus`. -/
@[simp, grind =] lemma mem_linePlus_iff (k : ℤ) (z : ℝ × ℝ) :
    z ∈ linePlus k ↔ z.2 = z.1 + 2 * (k : ℝ) * Real.pi := Iff.rfl

/-- Characterization of `linePlus k` in terms of `vCoord`. -/
theorem mem_linePlus_iff_vCoord (k : ℤ) (z : ℝ × ℝ) :
    z ∈ linePlus k ↔ vCoord z = 2 * (k : ℝ) * Real.pi := by
  rw [mem_linePlus_iff, vCoord_def]
  constructor <;> intro h <;> linarith

/-- Anti-diagonal invariant line $\Gamma_l^- = \{(x, y) : y = -x + 2l\pi\}$. -/
noncomputable def lineMinus (l : ℤ) : Set (ℝ × ℝ) := {z | z.2 = -z.1 + 2 * (l : ℝ) * Real.pi}

/-- Definitional equation for `lineMinus`. -/
lemma lineMinus_def (l : ℤ) :
    lineMinus l = {z : ℝ × ℝ | z.2 = -z.1 + 2 * (l : ℝ) * Real.pi} := rfl

/-- Membership characterization for `lineMinus`. -/
@[simp, grind =] lemma mem_lineMinus_iff (l : ℤ) (z : ℝ × ℝ) :
    z ∈ lineMinus l ↔ z.2 = -z.1 + 2 * (l : ℝ) * Real.pi := Iff.rfl

/-- Characterization of `lineMinus l` in terms of `uCoord`. -/
theorem mem_lineMinus_iff_uCoord (l : ℤ) (z : ℝ × ℝ) :
    z ∈ lineMinus l ↔ uCoord z = 2 * (l : ℝ) * Real.pi := by
  rw [mem_lineMinus_iff, uCoord_def]
  constructor <;> intro h <;> linarith

private lemma sin_add_two_mul_int_mul_pi (x : ℝ) (m : ℤ) :
    Real.sin (x + 2 * (m : ℝ) * Real.pi) = Real.sin x := by
  rw [show x + 2 * (m : ℝ) * Real.pi = x + (m : ℝ) * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi]

private lemma sin_neg_add_two_mul_int_mul_pi (x : ℝ) (m : ℤ) :
    Real.sin (-x + 2 * (m : ℝ) * Real.pi) = -Real.sin x := by
  rw [sin_add_two_mul_int_mul_pi, Real.sin_neg]

private lemma surjective_add_mul_sin (c : ℝ) :
    Function.Surjective (fun x : ℝ ↦ x + c * Real.sin x) := by
  intro y
  let f : ℝ → ℝ := fun x ↦ x + c * Real.sin x
  let x₁ : ℝ := y - |c| - 1
  let x₂ : ℝ := y + |c| + 1
  have hle : x₁ ≤ x₂ := by have := abs_nonneg c; dsimp [x₁, x₂]; linarith
  have hcont : ContinuousOn f (Set.Icc x₁ x₂) := by fun_prop
  have hbound : ∀ x, |c * Real.sin x| ≤ |c| := fun x ↦ by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg c) (Real.abs_sin_le_one x)
  have hy₁ : f x₁ ≤ y := by
    have := (le_abs_self (c * Real.sin x₁)).trans (hbound x₁); dsimp [f, x₁]; linarith
  have hy₂ : y ≤ f x₂ := by
    have := neg_le_of_abs_le (hbound x₂); dsimp [f, x₂]; linarith
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hle hcont ⟨hy₁, hy₂⟩
  exact ⟨x, hx⟩

private lemma stepMap_preimage_eq_of_image_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {s : Set (ℝ × ℝ)} (hs : stepMap a '' s = s) : stepMap a ⁻¹' s = s := by
  ext z
  refine ⟨fun hz ↦ ?_, fun hz ↦ by change stepMap a z ∈ s; rw [← hs]; exact ⟨z, hz, rfl⟩⟩
  have hmem : stepMap a z ∈ stepMap a '' s := by rw [hs]; exact hz
  obtain ⟨w, hw, hzw⟩ := hmem
  have hweq : stepHomeomorph a ha0 ha1 w = stepHomeomorph a ha0 ha1 z := by
    simpa [stepHomeomorph_apply] using hzw
  rwa [← (stepHomeomorph a ha0 ha1).injective hweq]

/-- Strong invariance of `linePlus k` under `stepMap a` for every `a : ℝ`. -/
theorem stepMap_image_linePlus (a : ℝ) (k : ℤ) : stepMap a '' linePlus k = linePlus k := by
  ext ⟨y₁, y₂⟩
  simp only [Set.mem_image, mem_linePlus_iff]
  constructor
  · rintro ⟨⟨x₁, x₂⟩, hx, hstep⟩
    have hx' : x₂ = x₁ + 2 * (k : ℝ) * Real.pi := hx
    have hsin : Real.sin x₂ = Real.sin x₁ := by rw [hx', sin_add_two_mul_int_mul_pi]
    have h1 : y₁ = x₁ + 2 * a * Real.sin x₁ + a * Real.sin x₂ := by
      simpa [stepMap_apply, fMap_def] using (congr_arg Prod.fst hstep).symm
    have h2 : y₂ = x₂ + 2 * a * Real.sin x₂ + a * Real.sin x₁ := by
      simpa [stepMap_apply, fMap_def] using (congr_arg Prod.snd hstep).symm
    rw [h1, h2, hsin, hx']; ring
  · intro hy
    obtain ⟨x₁, hx₁⟩ := surjective_add_mul_sin (3 * a) y₁
    refine ⟨(x₁, x₁ + 2 * (k : ℝ) * Real.pi), by ring, Prod.ext ?_ ?_⟩ <;>
      · simp only [stepMap_apply, fMap_def, sin_add_two_mul_int_mul_pi]; linarith

/-- Strong invariance of `lineMinus l` under `stepMap a` for every `a : ℝ`. -/
theorem stepMap_image_lineMinus (a : ℝ) (l : ℤ) : stepMap a '' lineMinus l = lineMinus l := by
  ext ⟨y₁, y₂⟩
  simp only [Set.mem_image, mem_lineMinus_iff]
  constructor
  · rintro ⟨⟨x₁, x₂⟩, hx, hstep⟩
    have hx' : x₂ = -x₁ + 2 * (l : ℝ) * Real.pi := hx
    have hsin : Real.sin x₂ = -Real.sin x₁ := by rw [hx', sin_neg_add_two_mul_int_mul_pi]
    have h1 : y₁ = x₁ + 2 * a * Real.sin x₁ + a * Real.sin x₂ := by
      simpa [stepMap_apply, fMap_def] using (congr_arg Prod.fst hstep).symm
    have h2 : y₂ = x₂ + 2 * a * Real.sin x₂ + a * Real.sin x₁ := by
      simpa [stepMap_apply, fMap_def] using (congr_arg Prod.snd hstep).symm
    rw [h1, h2, hsin, hx']; ring
  · intro hy
    obtain ⟨x₁, hx₁⟩ := surjective_add_mul_sin a y₁
    refine ⟨(x₁, -x₁ + 2 * (l : ℝ) * Real.pi), by ring, Prod.ext ?_ ?_⟩ <;>
      · simp only [stepMap_apply, fMap_def, sin_neg_add_two_mul_int_mul_pi]; linarith

/-- Preimage invariance of `linePlus k` under `stepMap a` for `0 < a < 1 / 6`. -/
theorem stepMap_preimage_linePlus {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (k : ℤ) :
    stepMap a ⁻¹' linePlus k = linePlus k :=
  stepMap_preimage_eq_of_image_eq ha0 ha1 (stepMap_image_linePlus a k)

/-- Preimage invariance of `lineMinus l` under `stepMap a` for `0 < a < 1 / 6`. -/
theorem stepMap_preimage_lineMinus {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (l : ℤ) :
    stepMap a ⁻¹' lineMinus l = lineMinus l :=
  stepMap_preimage_eq_of_image_eq ha0 ha1 (stepMap_image_lineMinus a l)

end InvariantLines

section HalfAngleAndSquares

/-- Half-angle formula for `uCoord (stepMap a z)`. -/
theorem uCoord_stepMap_half (a : ℝ) (z : ℝ × ℝ) :
    uCoord (stepMap a z) =
      uCoord z + 6 * a * Real.sin (uCoord z / 2) * Real.cos (vCoord z / 2) := by
  rw [uCoord_stepMap, Real.sin_add_sin, uCoord_def, vCoord_def]
  have hcos : Real.cos ((z.1 - z.2) / 2) = Real.cos ((z.2 - z.1) / 2) := by
    rw [← Real.cos_neg]; congr 1; ring
  rw [hcos]; ring

/-- Half-angle formula for `vCoord (stepMap a z)`. -/
theorem vCoord_stepMap_half (a : ℝ) (z : ℝ × ℝ) :
    vCoord (stepMap a z) =
      vCoord z + 2 * a * Real.cos (uCoord z / 2) * Real.sin (vCoord z / 2) := by
  rw [vCoord_stepMap, Real.sin_sub_sin, uCoord_def, vCoord_def]
  rw [show (z.2 + z.1) / 2 = (z.1 + z.2) / 2 by ring]; ring

/-- Invariant tilted square $S_{lk}$ bounded by $\Gamma_{l-1}^-, \Gamma_l^-, \Gamma_{k-1}^+,
\Gamma_k^+$. -/
noncomputable def squareSet (l k : ℤ) : Set (ℝ × ℝ) :=
  {z | -z.1 + 2 * ((l : ℝ) - 1) * Real.pi ≤ z.2 ∧ z.2 ≤ -z.1 + 2 * (l : ℝ) * Real.pi ∧
       z.1 + 2 * ((k : ℝ) - 1) * Real.pi ≤ z.2 ∧ z.2 ≤ z.1 + 2 * (k : ℝ) * Real.pi}

/-- Definitional equation for `squareSet`. -/
lemma squareSet_def (l k : ℤ) :
    squareSet l k =
      {z : ℝ × ℝ |
        -z.1 + 2 * ((l : ℝ) - 1) * Real.pi ≤ z.2 ∧ z.2 ≤ -z.1 + 2 * (l : ℝ) * Real.pi ∧
        z.1 + 2 * ((k : ℝ) - 1) * Real.pi ≤ z.2 ∧ z.2 ≤ z.1 + 2 * (k : ℝ) * Real.pi} := rfl

/-- Membership characterization for `squareSet`. -/
@[simp, grind =] lemma mem_squareSet_iff (l k : ℤ) (z : ℝ × ℝ) :
    z ∈ squareSet l k ↔
      -z.1 + 2 * ((l : ℝ) - 1) * Real.pi ≤ z.2 ∧ z.2 ≤ -z.1 + 2 * (l : ℝ) * Real.pi ∧
      z.1 + 2 * ((k : ℝ) - 1) * Real.pi ≤ z.2 ∧ z.2 ≤ z.1 + 2 * (k : ℝ) * Real.pi := Iff.rfl

/-- Membership characterization for `squareSet l k` in `(uCoord, vCoord)` coordinates. -/
theorem mem_squareSet_iff_uv (l k : ℤ) (z : ℝ × ℝ) :
    z ∈ squareSet l k ↔
      2 * ((l : ℝ) - 1) * Real.pi ≤ uCoord z ∧ uCoord z ≤ 2 * (l : ℝ) * Real.pi ∧
      2 * ((k : ℝ) - 1) * Real.pi ≤ vCoord z ∧ vCoord z ≤ 2 * (k : ℝ) * Real.pi := by
  rw [mem_squareSet_iff, uCoord_def, vCoord_def]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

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

private lemma squareSet_eq_preimage_uv (l k : ℤ) :
    squareSet l k =
      uvCLE.toHomeomorph ⁻¹' (Set.Icc (2 * ((l : ℝ) - 1) * Real.pi) (2 * (l : ℝ) * Real.pi) ×ˢ
        Set.Icc (2 * ((k : ℝ) - 1) * Real.pi) (2 * (k : ℝ) * Real.pi)) := by
  ext z
  rw [mem_squareSet_iff_uv]
  change _ ↔ uCoord z ∈ Set.Icc _ _ ∧ vCoord z ∈ Set.Icc _ _
  simp only [Set.mem_Icc, and_assoc]

/-- Interior membership characterization for `squareSet l k` in `(uCoord, vCoord)` coordinates. -/
theorem mem_interior_squareSet_iff_uv (l k : ℤ) (z : ℝ × ℝ) :
    z ∈ interior (squareSet l k) ↔
      2 * ((l : ℝ) - 1) * Real.pi < uCoord z ∧ uCoord z < 2 * (l : ℝ) * Real.pi ∧
      2 * ((k : ℝ) - 1) * Real.pi < vCoord z ∧ vCoord z < 2 * (k : ℝ) * Real.pi := by
  rw [squareSet_eq_preimage_uv, ← uvCLE.toHomeomorph.preimage_interior, interior_prod_eq,
    interior_Icc, interior_Icc]
  change uCoord z ∈ Set.Ioo _ _ ∧ vCoord z ∈ Set.Ioo _ _ ↔ _
  simp only [Set.mem_Ioo, and_assoc]

/-- Every `squareSet l k` is closed in `ℝ × ℝ`. -/
theorem isClosed_squareSet (l k : ℤ) : IsClosed (squareSet l k) := by
  rw [squareSet_eq_preimage_uv]
  exact (isClosed_Icc.prod isClosed_Icc).preimage uvCLE.toHomeomorph.continuous

/-- Every `squareSet l k` is compact in `ℝ × ℝ`. -/
theorem isCompact_squareSet (l k : ℤ) : IsCompact (squareSet l k) := by
  rw [squareSet_eq_preimage_uv, uvCLE.toHomeomorph.isCompact_preimage]
  exact isCompact_Icc.prod isCompact_Icc

/-- Every `squareSet l k` is convex in `ℝ × ℝ`. -/
theorem convex_squareSet (l k : ℤ) : Convex ℝ (squareSet l k) := by
  have hpre : squareSet l k =
      uvCLE.toLinearMap ⁻¹' (Set.Icc (2 * ((l : ℝ) - 1) * Real.pi) (2 * (l : ℝ) * Real.pi) ×ˢ
        Set.Icc (2 * ((k : ℝ) - 1) * Real.pi) (2 * (k : ℝ) * Real.pi)) :=
    squareSet_eq_preimage_uv l k
  rw [hpre]
  exact ((convex_Icc _ _).prod (convex_Icc _ _)).linear_preimage uvCLE.toLinearMap

private lemma strict_contraction_preserves_lt {r c x x' : ℝ} (hr1 : r < 1)
    (h : |x' - x| ≤ r * |x - c|) : x' < c ↔ x < c := by
  have hlt : ∀ {y y' : ℝ}, |y' - y| ≤ r * |y - c| → y < c → y' < c := by
    intro y y' hy hyc
    have hpos : 0 < c - y := by linarith
    have habs : |y - c| = c - y := by rw [abs_of_neg (sub_neg.mpr hyc)]; ring
    have hmul : r * (c - y) < c - y := (mul_lt_iff_lt_one_left hpos).mpr hr1
    have hle : y' - y ≤ r * (c - y) := (le_abs_self _).trans (habs ▸ hy)
    linarith
  have hgt : ∀ {y y' : ℝ}, |y' - y| ≤ r * |y - c| → c < y → c < y' := by
    intro y y' hy hcy
    have hpos : 0 < y - c := by linarith
    have habs : |y - c| = y - c := abs_of_pos hpos
    have hmul : r * (y - c) < y - c := (mul_lt_iff_lt_one_left hpos).mpr hr1
    have hle : y - y' ≤ r * (y - c) :=
      (le_abs_self _).trans (by rw [abs_sub_comm]; exact habs ▸ hy)
    linarith
  constructor
  · intro hx'
    rcases lt_trichotomy x c with hxc | hxc | hcx
    · exact hxc
    · exfalso
      have h0 : |x' - x| ≤ 0 := by simpa [hxc] using h
      have hxeq : x' = x := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _)))
      linarith
    · exfalso; exact lt_asymm hx' (hgt h hcx)
  · exact hlt h

private lemma abs_sin_half_le_abs_sub_two_mul_int_mul_pi (w : ℝ) (m : ℤ) :
    |Real.sin (w / 2)| ≤ |w - 2 * (m : ℝ) * Real.pi| / 2 := by
  have hsplit : w / 2 = (w - 2 * (m : ℝ) * Real.pi) / 2 + (m : ℝ) * Real.pi := by ring
  rw [hsplit, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  calc |Real.sin ((w - 2 * (m : ℝ) * Real.pi) / 2)|
      ≤ |(w - 2 * (m : ℝ) * Real.pi) / 2| := Real.abs_sin_le_abs
    _ = |w - 2 * (m : ℝ) * Real.pi| / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma uCoord_stepMap_abs_sub_le {a : ℝ} (ha0 : 0 ≤ a) (m : ℤ) (z : ℝ × ℝ) :
    |uCoord (stepMap a z) - uCoord z| ≤ (3 * a) * |uCoord z - 2 * (m : ℝ) * Real.pi| := by
  rw [uCoord_stepMap_half, add_sub_cancel_left, abs_mul, abs_mul, abs_mul]
  have ha6 : |6| * |a| = 6 * a := by rw [← abs_mul, abs_of_nonneg (by positivity)]
  have hsin := abs_sin_half_le_abs_sub_two_mul_int_mul_pi (uCoord z) m
  have hcos : |Real.cos (vCoord z / 2)| ≤ 1 := Real.abs_cos_le_one _
  calc |6| * |a| * |Real.sin (uCoord z / 2)| * |Real.cos (vCoord z / 2)|
      ≤ (6 * a) * (|uCoord z - 2 * (m : ℝ) * Real.pi| / 2) * 1 := by rw [ha6]; gcongr
    _ = (3 * a) * |uCoord z - 2 * (m : ℝ) * Real.pi| := by ring

private lemma vCoord_stepMap_abs_sub_le {a : ℝ} (ha0 : 0 ≤ a) (m : ℤ) (z : ℝ × ℝ) :
    |vCoord (stepMap a z) - vCoord z| ≤ a * |vCoord z - 2 * (m : ℝ) * Real.pi| := by
  rw [vCoord_stepMap_half, add_sub_cancel_left, abs_mul, abs_mul, abs_mul]
  have ha2 : |2| * |a| = 2 * a := by rw [← abs_mul, abs_of_nonneg (by positivity)]
  have hcos : |Real.cos (uCoord z / 2)| ≤ 1 := Real.abs_cos_le_one _
  have hsin := abs_sin_half_le_abs_sub_two_mul_int_mul_pi (vCoord z) m
  calc |2| * |a| * |Real.cos (uCoord z / 2)| * |Real.sin (vCoord z / 2)|
      ≤ (2 * a) * 1 * (|vCoord z - 2 * (m : ℝ) * Real.pi| / 2) := by rw [ha2]; gcongr
    _ = a * |vCoord z - 2 * (m : ℝ) * Real.pi| := by ring

/-- For `0 ≤ a < 1 / 6`, `stepMap a` preserves the half-plane `uCoord z < 2mπ`. -/
theorem uCoord_stepMap_lt_iff {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 6) (m : ℤ) (z : ℝ × ℝ) :
    uCoord (stepMap a z) < 2 * (m : ℝ) * Real.pi ↔ uCoord z < 2 * (m : ℝ) * Real.pi :=
  strict_contraction_preserves_lt (by linarith) (uCoord_stepMap_abs_sub_le ha0 m z)

/-- For `0 ≤ a < 1 / 6`, `stepMap a` preserves the half-plane `2mπ < uCoord z`. -/
theorem uCoord_stepMap_gt_iff {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 6) (m : ℤ) (z : ℝ × ℝ) :
    2 * (m : ℝ) * Real.pi < uCoord (stepMap a z) ↔ 2 * (m : ℝ) * Real.pi < uCoord z := by
  have h : |-uCoord (stepMap a z) - -uCoord z| ≤
      (3 * a) * |-uCoord z - -(2 * (m : ℝ) * Real.pi)| := by
    rw [neg_sub_neg, neg_sub_neg, abs_sub_comm, abs_sub_comm (2 * (m : ℝ) * Real.pi)]
    exact uCoord_stepMap_abs_sub_le ha0 m z
  simpa [neg_lt_neg_iff] using strict_contraction_preserves_lt (by linarith) h

/-- For `0 ≤ a < 1 / 6`, `stepMap a` preserves the half-plane `vCoord z < 2mπ`. -/
theorem vCoord_stepMap_lt_iff {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 6) (m : ℤ) (z : ℝ × ℝ) :
    vCoord (stepMap a z) < 2 * (m : ℝ) * Real.pi ↔ vCoord z < 2 * (m : ℝ) * Real.pi :=
  strict_contraction_preserves_lt (by linarith) (vCoord_stepMap_abs_sub_le ha0 m z)

/-- For `0 ≤ a < 1 / 6`, `stepMap a` preserves the half-plane `2mπ < vCoord z`. -/
theorem vCoord_stepMap_gt_iff {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 6) (m : ℤ) (z : ℝ × ℝ) :
    2 * (m : ℝ) * Real.pi < vCoord (stepMap a z) ↔ 2 * (m : ℝ) * Real.pi < vCoord z := by
  have h : |-vCoord (stepMap a z) - -vCoord z| ≤
      a * |-vCoord z - -(2 * (m : ℝ) * Real.pi)| := by
    rw [neg_sub_neg, neg_sub_neg, abs_sub_comm, abs_sub_comm (2 * (m : ℝ) * Real.pi)]
    exact vCoord_stepMap_abs_sub_le ha0 m z
  simpa [neg_lt_neg_iff] using strict_contraction_preserves_lt (by linarith) h

/-- Membership in `squareSet l k` is preserved iff by `stepMap a` for `0 ≤ a < 1 / 6`. -/
theorem stepMap_mem_squareSet_iff {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 6) (l k : ℤ)
    (z : ℝ × ℝ) : stepMap a z ∈ squareSet l k ↔ z ∈ squareSet l k := by
  rw [mem_squareSet_iff_uv, mem_squareSet_iff_uv]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · rw [← not_lt, ← not_lt]
    simpa [Int.cast_sub, Int.cast_one] using not_congr (uCoord_stepMap_lt_iff ha0 ha1 (l - 1) z)
  · rw [← not_lt, ← not_lt]; exact not_congr (uCoord_stepMap_gt_iff ha0 ha1 l z)
  · rw [← not_lt, ← not_lt]
    simpa [Int.cast_sub, Int.cast_one] using not_congr (vCoord_stepMap_lt_iff ha0 ha1 (k - 1) z)
  · rw [← not_lt, ← not_lt]; exact not_congr (vCoord_stepMap_gt_iff ha0 ha1 k z)

/-- Forward invariance (`Set.MapsTo`) of `squareSet l k` under `stepMap a` for `0 < a < 1 / 6`. -/
theorem mapsTo_stepMap_squareSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (l k : ℤ) :
    Set.MapsTo (stepMap a) (squareSet l k) (squareSet l k) :=
  fun _ hz ↦ (stepMap_mem_squareSet_iff ha0.le ha1 l k _).mpr hz

/-- Preimage invariance of `squareSet l k` under `stepMap a` for `0 < a < 1 / 6`. -/
theorem stepMap_preimage_squareSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (l k : ℤ) :
    stepMap a ⁻¹' squareSet l k = squareSet l k :=
  Set.ext fun z ↦ stepMap_mem_squareSet_iff ha0.le ha1 l k z

/-- Strong invariance of `squareSet l k` under `stepMap a` for `0 < a < 1 / 6`. -/
theorem stepMap_image_squareSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (l k : ℤ) :
    stepMap a '' squareSet l k = squareSet l k := by
  calc
    stepMap a '' squareSet l k = stepMap a '' (stepMap a ⁻¹' squareSet l k) := by
      rw [stepMap_preimage_squareSet ha0 ha1 l k]
    _ = squareSet l k :=
      Set.image_preimage_eq (squareSet l k) (bijective_stepMap ha0 ha1).surjective

/-- Strong invariance of `interior (squareSet l k)` under `stepMap a` for `0 < a < 1 / 6`. -/
theorem stepMap_image_interior_squareSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (l k : ℤ) :
    stepMap a '' interior (squareSet l k) = interior (squareSet l k) := by
  have hfn : ⇑(stepHomeomorph a ha0 ha1) = stepMap a := funext (stepHomeomorph_apply a ha0 ha1)
  rw [← hfn, (stepHomeomorph a ha0 ha1).image_interior, hfn, stepMap_image_squareSet ha0 ha1 l k]

end HalfAngleAndSquares

section Equivariance

open scoped Topology

/-- Equivariance preserves strong set invariance: if `F ∘ Φ = Φ ∘ F` and `F '' S = S`, then
`F '' (Φ '' S) = Φ '' S`. -/
theorem equivariant_image_eq {α : Type*} {F Φ : α → α} {S : Set α}
    (hcomm : ∀ z, F (Φ z) = Φ (F z)) (hinv : F '' S = S) : F '' (Φ '' S) = Φ '' S := by
  rw [← Set.image_comp, show F ∘ Φ = Φ ∘ F from funext hcomm, Set.image_comp, hinv]

/-- Equivariance commutes with natural-number iterates: `F^[n] (Φ z) = Φ (F^[n] z)`. -/
theorem equivariant_iterate_nat {α : Type*} {F Φ : α → α}
    (hcomm : ∀ z, F (Φ z) = Φ (F z)) (n : ℕ) (z : α) : F^[n] (Φ z) = Φ (F^[n] z) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ', Function.comp_apply, ih, hcomm]

/-- Equivariance commutes with integer iterates of a permutation `F : Equiv.Perm α`. -/
theorem equivariant_iterate_int {α : Type*} {F : Equiv.Perm α} {Φ : α → α}
    (hcomm : ∀ z, F (Φ z) = Φ (F z)) (n : ℤ) (z : α) : (F ^ n) (Φ z) = Φ ((F ^ n) z) := by
  have hinv : ∀ w, (F⁻¹) (Φ w) = Φ ((F⁻¹) w) := fun w ↦ by
    symm
    calc
      Φ (F⁻¹ w) = F⁻¹ (F (Φ (F⁻¹ w))) := by rw [Equiv.Perm.inv_def, F.symm_apply_apply]
      _ = F⁻¹ (Φ (F (F⁻¹ w))) := by rw [hcomm]
      _ = F⁻¹ (Φ w) := by rw [Equiv.Perm.inv_def, F.apply_symm_apply]
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
    exact equivariant_iterate_nat hcomm n z
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, ← Equiv.Perm.iterate_eq_pow]
    exact equivariant_iterate_nat hinv (n + 1) z

/-- Equivariance under a homeomorphism `Φ : α ≃ₜ α` transfers orbit limits as `n → ∞`. -/
theorem equivariant_tendsto_iterate {α : Type*} [TopologicalSpace α] {f : α → α} {Φ : α ≃ₜ α}
    (hcomm : ∀ z, f (Φ z) = Φ (f z)) {z z₀ : α}
    (ht : Filter.Tendsto (fun n : ℕ ↦ f^[n] z) Filter.atTop (𝓝 z₀)) :
    Filter.Tendsto (fun n : ℕ ↦ f^[n] (Φ z)) Filter.atTop (𝓝 (Φ z₀)) :=
  (Φ.continuous.continuousAt.tendsto.comp ht).congr fun n ↦
    (equivariant_iterate_nat hcomm n z).symm

end Equivariance

section SymmetriesAndSquareRelations

private lemma stepHomeomorph_symm_comm {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    {Φ : (ℝ × ℝ) → (ℝ × ℝ)} (hcomm : ∀ z, stepMap a (Φ z) = Φ (stepMap a z)) (z : ℝ × ℝ) :
    (stepHomeomorph a ha0 ha1).symm (Φ z) = Φ ((stepHomeomorph a ha0 ha1).symm z) := by
  apply (stepHomeomorph a ha0 ha1).injective
  rw [Homeomorph.apply_symm_apply, stepHomeomorph_apply, hcomm, stepMap_stepHomeomorph_symm]

private lemma convex_image_of_affine {f : (ℝ × ℝ) → (ℝ × ℝ)}
    (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (c : ℝ × ℝ) (hf : ∀ z, f z = L z + c)
    {s : Set (ℝ × ℝ)} (hs : Convex ℝ s) : Convex ℝ (f '' s) := by
  let A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
    { toFun := f
      linear := L
      map_vadd' := fun p v ↦ by simp [hf, vadd_eq_add, map_add]; abel }
  exact hs.affine_image A

/-- `2π`-periodicity translation symmetry $T_{lk}(x, y) = (2l\pi + x, 2k\pi + y)$. -/
noncomputable def transSymm (l k : ℤ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := (2 * (l : ℝ) * Real.pi + z.1, 2 * (k : ℝ) * Real.pi + z.2)
  invFun z := (z.1 - 2 * (l : ℝ) * Real.pi, z.2 - 2 * (k : ℝ) * Real.pi)
  left_inv z := Prod.ext (by ring) (by ring)
  right_inv z := Prod.ext (by ring) (by ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Definitional equation for `transSymm`. -/
lemma transSymm_def (l k : ℤ) (z : ℝ × ℝ) :
    transSymm l k z = (2 * (l : ℝ) * Real.pi + z.1, 2 * (k : ℝ) * Real.pi + z.2) := rfl

/-- Evaluation of `transSymm l k` on `z`. -/
@[simp, grind =] lemma transSymm_apply (l k : ℤ) (z : ℝ × ℝ) :
    transSymm l k z = (2 * (l : ℝ) * Real.pi + z.1, 2 * (k : ℝ) * Real.pi + z.2) := rfl

/-- Evaluation of `(transSymm l k).symm` on `z`. -/
@[simp, grind =] lemma transSymm_symm_apply (l k : ℤ) (z : ℝ × ℝ) :
    (transSymm l k).symm z = (z.1 - 2 * (l : ℝ) * Real.pi, z.2 - 2 * (k : ℝ) * Real.pi) := rfl

/-- Inverse of `transSymm l k` is `transSymm (-l) (-k)`. -/
lemma transSymm_symm (l k : ℤ) : (transSymm l k).symm = transSymm (-l) (-k) := by
  ext z <;> simp <;> ring

/-- Origin rotation by $\pi$: $\Sigma(x, y) = (-x, -y)$. -/
def rotPiSymm : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := (-z.1, -z.2)
  invFun z := (-z.1, -z.2)
  left_inv z := Prod.ext (neg_neg _) (neg_neg _)
  right_inv z := Prod.ext (neg_neg _) (neg_neg _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Definitional equation for `rotPiSymm`. -/
lemma rotPiSymm_def (z : ℝ × ℝ) : rotPiSymm z = (-z.1, -z.2) := rfl

/-- Evaluation of `rotPiSymm` on `z`. -/
@[simp, grind =] lemma rotPiSymm_apply (z : ℝ × ℝ) : rotPiSymm z = (-z.1, -z.2) := rfl

/-- Evaluation of `rotPiSymm.symm` on `z`. -/
@[simp, grind =] lemma rotPiSymm_symm_apply (z : ℝ × ℝ) : rotPiSymm.symm z = (-z.1, -z.2) := rfl

/-- `rotPiSymm` is linear over `ℝ`. -/
theorem isLinearMap_rotPiSymm : IsLinearMap ℝ (rotPiSymm : (ℝ × ℝ) → (ℝ × ℝ)) where
  map_add _ _ := Prod.ext (by simp; ring) (by simp; ring)
  map_smul _ _ := Prod.ext (by simp) (by simp)

/-- Diagonal reflection over $y = x$: $\Psi^+(x, y) = (y, x)$. -/
def reflPlusSymm : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := (z.2, z.1)
  invFun z := (z.2, z.1)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Definitional equation for `reflPlusSymm`. -/
lemma reflPlusSymm_def (z : ℝ × ℝ) : reflPlusSymm z = (z.2, z.1) := rfl

/-- Evaluation of `reflPlusSymm` on `z`. -/
@[simp, grind =] lemma reflPlusSymm_apply (z : ℝ × ℝ) : reflPlusSymm z = (z.2, z.1) := rfl

/-- Evaluation of `reflPlusSymm.symm` on `z`. -/
@[simp, grind =] lemma reflPlusSymm_symm_apply (z : ℝ × ℝ) : reflPlusSymm.symm z = (z.2, z.1) := rfl

/-- `reflPlusSymm` is linear over `ℝ`. -/
theorem isLinearMap_reflPlusSymm : IsLinearMap ℝ (reflPlusSymm : (ℝ × ℝ) → (ℝ × ℝ)) where
  map_add _ _ := rfl
  map_smul _ _ := Prod.ext rfl rfl

/-- Anti-diagonal reflection over $y = -x$: $\Psi^-(x, y) = (-y, -x)$. -/
def reflMinusSymm : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := (-z.2, -z.1)
  invFun z := (-z.2, -z.1)
  left_inv z := Prod.ext (neg_neg _) (neg_neg _)
  right_inv z := Prod.ext (neg_neg _) (neg_neg _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Definitional equation for `reflMinusSymm`. -/
lemma reflMinusSymm_def (z : ℝ × ℝ) : reflMinusSymm z = (-z.2, -z.1) := rfl

/-- Evaluation of `reflMinusSymm` on `z`. -/
@[simp, grind =] lemma reflMinusSymm_apply (z : ℝ × ℝ) : reflMinusSymm z = (-z.2, -z.1) := rfl

/-- Evaluation of `reflMinusSymm.symm` on `z`. -/
@[simp, grind =] lemma reflMinusSymm_symm_apply (z : ℝ × ℝ) :
    reflMinusSymm.symm z = (-z.2, -z.1) := rfl

/-- `reflMinusSymm` is linear over `ℝ`. -/
theorem isLinearMap_reflMinusSymm : IsLinearMap ℝ (reflMinusSymm : (ℝ × ℝ) → (ℝ × ℝ)) where
  map_add _ _ := Prod.ext (by simp; ring) (by simp; ring)
  map_smul _ _ := Prod.ext (by simp) (by simp)

/-- Internal $\pi$-rotation around the centroid $(\pi, 0)$ of $S_{10}$:
$T_{10} \circ \Sigma(x, y) = (2\pi - x, -y)$. -/
noncomputable def centerRotSymm : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := (2 * Real.pi - z.1, -z.2)
  invFun z := (2 * Real.pi - z.1, -z.2)
  left_inv z := Prod.ext (by ring) (neg_neg _)
  right_inv z := Prod.ext (by ring) (neg_neg _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Definitional equation for `centerRotSymm`. -/
lemma centerRotSymm_def (z : ℝ × ℝ) : centerRotSymm z = (2 * Real.pi - z.1, -z.2) := rfl

/-- Evaluation of `centerRotSymm` on `z`. -/
@[simp, grind =] lemma centerRotSymm_apply (z : ℝ × ℝ) :
    centerRotSymm z = (2 * Real.pi - z.1, -z.2) := rfl

/-- Evaluation of `centerRotSymm.symm` on `z`. -/
@[simp, grind =] lemma centerRotSymm_symm_apply (z : ℝ × ℝ) :
    centerRotSymm.symm z = (2 * Real.pi - z.1, -z.2) := rfl

/-- Decomposition `centerRotSymm = transSymm 1 0 ∘ rotPiSymm`. -/
theorem centerRotSymm_eq_transSymm_rotPiSymm (z : ℝ × ℝ) :
    centerRotSymm z = transSymm 1 0 (rotPiSymm z) := by ext <;> simp [sub_eq_add_neg]

/-- Rotation by $\pi$ around $(\pi, \pi)$: $(x, y) \mapsto (2\pi - x, 2\pi - y)$. -/
noncomputable def rotPiAroundPiPi : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := (2 * Real.pi - z.1, 2 * Real.pi - z.2)
  invFun z := (2 * Real.pi - z.1, 2 * Real.pi - z.2)
  left_inv z := Prod.ext (by ring) (by ring)
  right_inv z := Prod.ext (by ring) (by ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Definitional equation for `rotPiAroundPiPi`. -/
lemma rotPiAroundPiPi_def (z : ℝ × ℝ) :
    rotPiAroundPiPi z = (2 * Real.pi - z.1, 2 * Real.pi - z.2) := rfl

/-- Evaluation of `rotPiAroundPiPi` on `z`. -/
@[simp, grind =] lemma rotPiAroundPiPi_apply (z : ℝ × ℝ) :
    rotPiAroundPiPi z = (2 * Real.pi - z.1, 2 * Real.pi - z.2) := rfl

/-- Evaluation of `rotPiAroundPiPi.symm` on `z`. -/
@[simp, grind =] lemma rotPiAroundPiPi_symm_apply (z : ℝ × ℝ) :
    rotPiAroundPiPi.symm z = (2 * Real.pi - z.1, 2 * Real.pi - z.2) := rfl

/-- Decomposition `rotPiAroundPiPi = transSymm 1 1 ∘ rotPiSymm`. -/
theorem rotPiAroundPiPi_eq_transSymm_rotPiSymm (z : ℝ × ℝ) :
    rotPiAroundPiPi z = transSymm 1 1 (rotPiSymm z) := by ext <;> simp [sub_eq_add_neg]

/-- Reflection across the anti-diagonal $x + y = 2\pi$ through $(\pi, \pi)$:
$(x, y) \mapsto (2\pi - y, 2\pi - x)$. -/
noncomputable def reflAntiDiagPiPi : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := (2 * Real.pi - z.2, 2 * Real.pi - z.1)
  invFun z := (2 * Real.pi - z.2, 2 * Real.pi - z.1)
  left_inv z := Prod.ext (by ring) (by ring)
  right_inv z := Prod.ext (by ring) (by ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Definitional equation for `reflAntiDiagPiPi`. -/
lemma reflAntiDiagPiPi_def (z : ℝ × ℝ) :
    reflAntiDiagPiPi z = (2 * Real.pi - z.2, 2 * Real.pi - z.1) := rfl

/-- Evaluation of `reflAntiDiagPiPi` on `z`. -/
@[simp, grind =] lemma reflAntiDiagPiPi_apply (z : ℝ × ℝ) :
    reflAntiDiagPiPi z = (2 * Real.pi - z.2, 2 * Real.pi - z.1) := rfl

/-- Evaluation of `reflAntiDiagPiPi.symm` on `z`. -/
@[simp, grind =] lemma reflAntiDiagPiPi_symm_apply (z : ℝ × ℝ) :
    reflAntiDiagPiPi.symm z = (2 * Real.pi - z.2, 2 * Real.pi - z.1) := rfl

/-- Decomposition `reflAntiDiagPiPi = transSymm 1 1 ∘ reflMinusSymm`. -/
theorem reflAntiDiagPiPi_eq_transSymm_reflMinusSymm (z : ℝ × ℝ) :
    reflAntiDiagPiPi z = transSymm 1 1 (reflMinusSymm z) := by ext <;> simp [sub_eq_add_neg]

/-- Convexity preservation under `transSymm l k`. -/
theorem convex_image_transSymm (l k : ℤ) {s : Set (ℝ × ℝ)} (hs : Convex ℝ s) :
    Convex ℝ (transSymm l k '' s) :=
  convex_image_of_affine LinearMap.id (2 * (l : ℝ) * Real.pi, 2 * (k : ℝ) * Real.pi)
    (fun z ↦ Prod.ext (by simp; ring) (by simp; ring)) hs

/-- Convexity preservation under `centerRotSymm`. -/
theorem convex_image_centerRotSymm {s : Set (ℝ × ℝ)} (hs : Convex ℝ s) :
    Convex ℝ (centerRotSymm '' s) :=
  convex_image_of_affine isLinearMap_rotPiSymm.mk' (2 * Real.pi, 0)
    (fun z ↦ Prod.ext (by simp; ring) (by simp)) hs

/-- Convexity preservation under `rotPiAroundPiPi`. -/
theorem convex_image_rotPiAroundPiPi {s : Set (ℝ × ℝ)} (hs : Convex ℝ s) :
    Convex ℝ (rotPiAroundPiPi '' s) :=
  convex_image_of_affine isLinearMap_rotPiSymm.mk' (2 * Real.pi, 2 * Real.pi)
    (fun z ↦ Prod.ext (by simp; ring) (by simp; ring)) hs

/-- Convexity preservation under `reflAntiDiagPiPi`. -/
theorem convex_image_reflAntiDiagPiPi {s : Set (ℝ × ℝ)} (hs : Convex ℝ s) :
    Convex ℝ (reflAntiDiagPiPi '' s) :=
  convex_image_of_affine isLinearMap_reflMinusSymm.mk' (2 * Real.pi, 2 * Real.pi)
    (fun z ↦ Prod.ext (by simp; ring) (by simp; ring)) hs

/-- Equivariance of `stepMap a` under `transSymm l k`. -/
theorem stepMap_transSymm (a : ℝ) (l k : ℤ) (z : ℝ × ℝ) :
    stepMap a (transSymm l k z) = transSymm l k (stepMap a z) := by
  refine Prod.ext ?_ ?_ <;>
    · simp only [transSymm_apply, stepMap_fst, stepMap_snd, fMap_def]
      rw [add_comm (2 * (l : ℝ) * Real.pi), add_comm (2 * (k : ℝ) * Real.pi),
        sin_add_two_mul_int_mul_pi, sin_add_two_mul_int_mul_pi]
      ring

/-- Equivariance of `stepMap a` under `rotPiSymm`. -/
theorem stepMap_rotPiSymm (a : ℝ) (z : ℝ × ℝ) :
    stepMap a (rotPiSymm z) = rotPiSymm (stepMap a z) := by
  refine Prod.ext ?_ ?_ <;>
    (simp only [rotPiSymm_apply, stepMap_fst, stepMap_snd, fMap_def, Real.sin_neg]; ring)

/-- Equivariance of `stepMap a` under `reflPlusSymm`. -/
theorem stepMap_reflPlusSymm (a : ℝ) (z : ℝ × ℝ) :
    stepMap a (reflPlusSymm z) = reflPlusSymm (stepMap a z) := Prod.ext rfl rfl

/-- Equivariance of `stepMap a` under `reflMinusSymm`. -/
theorem stepMap_reflMinusSymm (a : ℝ) (z : ℝ × ℝ) :
    stepMap a (reflMinusSymm z) = reflMinusSymm (stepMap a z) := by
  refine Prod.ext ?_ ?_ <;>
    (simp only [reflMinusSymm_apply, stepMap_fst, stepMap_snd, fMap_def, Real.sin_neg]; ring)

/-- Equivariance of `stepMap a` under `centerRotSymm`. -/
theorem stepMap_centerRotSymm (a : ℝ) (z : ℝ × ℝ) :
    stepMap a (centerRotSymm z) = centerRotSymm (stepMap a z) := by
  rw [centerRotSymm_eq_transSymm_rotPiSymm, stepMap_transSymm, stepMap_rotPiSymm]
  exact (centerRotSymm_eq_transSymm_rotPiSymm _).symm

/-- Equivariance of `stepMap a` under `rotPiAroundPiPi`. -/
theorem stepMap_rotPiAroundPiPi (a : ℝ) (z : ℝ × ℝ) :
    stepMap a (rotPiAroundPiPi z) = rotPiAroundPiPi (stepMap a z) := by
  rw [rotPiAroundPiPi_eq_transSymm_rotPiSymm, stepMap_transSymm, stepMap_rotPiSymm]
  exact (rotPiAroundPiPi_eq_transSymm_rotPiSymm _).symm

/-- Equivariance of `stepMap a` under `reflAntiDiagPiPi`. -/
theorem stepMap_reflAntiDiagPiPi (a : ℝ) (z : ℝ × ℝ) :
    stepMap a (reflAntiDiagPiPi z) = reflAntiDiagPiPi (stepMap a z) := by
  rw [reflAntiDiagPiPi_eq_transSymm_reflMinusSymm, stepMap_transSymm, stepMap_reflMinusSymm]
  exact (reflAntiDiagPiPi_eq_transSymm_reflMinusSymm _).symm

/-- Equivariance of `(stepHomeomorph a ha0 ha1).symm` under `transSymm l k`. -/
theorem stepHomeomorph_symm_transSymm {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (l k : ℤ)
    (z : ℝ × ℝ) : (stepHomeomorph a ha0 ha1).symm (transSymm l k z) =
      transSymm l k ((stepHomeomorph a ha0 ha1).symm z) :=
  stepHomeomorph_symm_comm ha0 ha1 (stepMap_transSymm a l k) z

/-- Equivariance of `(stepHomeomorph a ha0 ha1).symm` under `rotPiSymm`. -/
theorem stepHomeomorph_symm_rotPiSymm {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (z : ℝ × ℝ) :
    (stepHomeomorph a ha0 ha1).symm (rotPiSymm z) = rotPiSymm ((stepHomeomorph a ha0 ha1).symm z) :=
  stepHomeomorph_symm_comm ha0 ha1 (stepMap_rotPiSymm a) z

/-- Equivariance of `(stepHomeomorph a ha0 ha1).symm` under `reflPlusSymm`. -/
theorem stepHomeomorph_symm_reflPlusSymm {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (z : ℝ × ℝ) :
    (stepHomeomorph a ha0 ha1).symm (reflPlusSymm z) =
      reflPlusSymm ((stepHomeomorph a ha0 ha1).symm z) :=
  stepHomeomorph_symm_comm ha0 ha1 (stepMap_reflPlusSymm a) z

/-- Equivariance of `(stepHomeomorph a ha0 ha1).symm` under `reflMinusSymm`. -/
theorem stepHomeomorph_symm_reflMinusSymm {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (z : ℝ × ℝ) :
    (stepHomeomorph a ha0 ha1).symm (reflMinusSymm z) =
      reflMinusSymm ((stepHomeomorph a ha0 ha1).symm z) :=
  stepHomeomorph_symm_comm ha0 ha1 (stepMap_reflMinusSymm a) z

/-- Equivariance of `(stepHomeomorph a ha0 ha1).symm` under `centerRotSymm`. -/
theorem stepHomeomorph_symm_centerRotSymm {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (z : ℝ × ℝ) :
    (stepHomeomorph a ha0 ha1).symm (centerRotSymm z) =
      centerRotSymm ((stepHomeomorph a ha0 ha1).symm z) :=
  stepHomeomorph_symm_comm ha0 ha1 (stepMap_centerRotSymm a) z

/-- Equivariance of `(stepHomeomorph a ha0 ha1).symm` under `rotPiAroundPiPi`. -/
theorem stepHomeomorph_symm_rotPiAroundPiPi {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (z : ℝ × ℝ) :
    (stepHomeomorph a ha0 ha1).symm (rotPiAroundPiPi z) =
      rotPiAroundPiPi ((stepHomeomorph a ha0 ha1).symm z) :=
  stepHomeomorph_symm_comm ha0 ha1 (stepMap_rotPiAroundPiPi a) z

/-- Equivariance of `(stepHomeomorph a ha0 ha1).symm` under `reflAntiDiagPiPi`. -/
theorem stepHomeomorph_symm_reflAntiDiagPiPi {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) (z : ℝ × ℝ) :
    (stepHomeomorph a ha0 ha1).symm (reflAntiDiagPiPi z) =
      reflAntiDiagPiPi ((stepHomeomorph a ha0 ha1).symm z) :=
  stepHomeomorph_symm_comm ha0 ha1 (stepMap_reflAntiDiagPiPi a) z

/-- General action of `transSymm` on `squareSet`. -/
theorem transSymm_image_squareSet (l k l' k' : ℤ) :
    transSymm l' k' '' squareSet l k = squareSet (l + l' + k') (k + k' - l') := by
  rw [(transSymm l' k').image_eq_preimage_symm]
  ext z
  simp only [Set.mem_preimage, transSymm_symm_apply, mem_squareSet_iff_uv, uCoord_def, vCoord_def,
    Int.cast_add, Int.cast_sub]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Relation $S_{21} = T_{01}(S_{10})$. -/
theorem squareSet_two_one : squareSet 2 1 = transSymm 0 1 '' squareSet 1 0 := by
  simpa using (transSymm_image_squareSet 1 0 0 1).symm

/-- Relation $S_{11} = \Psi^+(S_{10})$. -/
theorem squareSet_one_one : squareSet 1 1 = reflPlusSymm '' squareSet 1 0 := by
  rw [reflPlusSymm.image_eq_preimage_symm]
  ext z
  simp only [Set.mem_preimage, reflPlusSymm_symm_apply, mem_squareSet_iff_uv, uCoord_def,
    vCoord_def, Int.cast_zero, Int.cast_one]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Relation $S_{20} = T_{10}(\Psi^+(S_{10}))$. -/
theorem squareSet_two_zero :
    squareSet 2 0 = transSymm 1 0 '' (reflPlusSymm '' squareSet 1 0) := by
  rw [← squareSet_one_one]
  simpa using (transSymm_image_squareSet 1 1 1 0).symm

/-- Internal $\pi$-rotational symmetry $S_{10} = T_{10}\Sigma(S_{10})$ around $(\pi, 0)$. -/
theorem centerRotSymm_image_squareSet : squareSet 1 0 = centerRotSymm '' squareSet 1 0 := by
  rw [centerRotSymm.image_eq_preimage_symm]
  ext z
  simp only [Set.mem_preimage, centerRotSymm_symm_apply, mem_squareSet_iff_uv, uCoord_def,
    vCoord_def, Int.cast_zero, Int.cast_one]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Relation $S_{21} = \mathrm{rot}_{(\pi,\pi)}(S_{10})$ fixing $(\pi, \pi)$. -/
theorem squareSet_two_one_eq_rotPiAroundPiPi :
    squareSet 2 1 = rotPiAroundPiPi '' squareSet 1 0 := by
  rw [squareSet_two_one]
  nth_rw 1 [centerRotSymm_image_squareSet]
  rw [← Set.image_comp]
  congr 1; ext z <;> simp [sub_eq_add_neg]

/-- Relation $S_{20} = \mathrm{refl}_{x+y=2\pi}(S_{10})$ fixing $(\pi, \pi)$. -/
theorem squareSet_two_zero_eq_reflAntiDiagPiPi :
    squareSet 2 0 = reflAntiDiagPiPi '' squareSet 1 0 := by
  rw [squareSet_two_zero]
  nth_rw 1 [centerRotSymm_image_squareSet]
  rw [← Set.image_comp, ← Set.image_comp]
  congr 1; ext z <;> simp [sub_eq_add_neg]

end SymmetriesAndSquareRelations

end Papers.arxiv_2405_06585

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mireille Boutin, Gregor Kemper, "Path
   Tracking using Echoes in an Unknown Environment: the Issue of Symmetries and How to Break
   Them", arXiv:2403.00698, https://arxiv.org/abs/2403.00698. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Papers.arxiv_2403_00698.SymmetryBreaking

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Symmetry-Breaking Corollaries, Planar Counterexamples, and Non-Vacuity Witnesses

This module formalizes Remark `rSymmetries` (parts (a) and (b), including equation `eqRotRef`,
the two-dimensional counterexample lines, and the regular `k`-gon reflection arrangement) of
Mireille Boutin and Gregor Kemper, *Path Tracking using Echoes in an Unknown Environment: the
Issue of Symmetries and How to Break Them* (`arXiv:2403.00698`), together with concrete
intended-domain non-vacuity witnesses for `symmetries_three_dim` and `symmetries_two_dim`.

## Main declarations

* `isometry_eq_id_on_affineSpan_reflections`: Remark `rSymmetries`(a) — for a finite arrangement
  whose normal lines span a subspace of dimension at least `3`, generically any Euclidean
  isometry permuting the reflection points fixes every reflection point and restricts to the
  identity on their affine span.
* `planarRot_two_mul_comp_hyperplaneRefl`: equation `eqRotRef` — for any line `H` through the
  origin in `ℝ^2` and any angle `φ`, `rot_{2φ} ∘ ref_H = ref_{rot_φ(H)}`.
* `two_dim_origin_lines_isometry_counterexample`: Remark `rSymmetries`(b) — rotating lines
  through the origin in `ℝ^2` by an angle not a multiple of `π` yields distinct lines whose
  reflections of every `v ∈ ℝ^2` have identical pairwise distances.
* `regular_polygon_reflection_arrangement`: Remark `rSymmetries`(b) — `k ≥ 3` equiangular lines
  through the origin in `ℝ^2` reflect every `v` to a regular `k`-gon invariant under
  `rot_{2π/k}`, showing no nonzero polynomial can break all symmetries without the dimension
  or non-concurrency hypothesis.
* `normalHyperplane`, `witness_symmetries_three_dim`, `witness_symmetries_two_dim`: concrete
  non-degenerate arrangements in `ℝ^3` and `ℝ^2` inhabiting all hypotheses of
  `symmetries_three_dim` and `symmetries_two_dim` together with non-roots of the resulting
  polynomials.

## Source correspondence

* `\label{rSymmetries}`, `\label{rSymmetriesB}` → `isometry_eq_id_on_affineSpan_reflections`.
* `\label{eqRotRef}` → `planarRot_two_mul_comp_hyperplaneRefl`.
* `\label{rSymmetriesC}` → `two_dim_origin_lines_isometry_counterexample`,
  `regular_polygon_reflection_arrangement`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2403_00698

open scoped Affine InnerProductSpace

public section

/-! ### Part (a): Triviality of symmetries on the affine span of reflections -/

/-- Any Euclidean affine isometry fixing a set `W` fixes every point in `affineSpan ℝ W`. -/
private lemma affineIsometryEquiv_eq_self_of_mem_affineSpan {n : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hfix : ∀ w ∈ W, φ w = w) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ affineSpan ℝ W) : φ x = x := by
  by_cases hne : W.Nonempty
  · rcases hne with ⟨w₀, hw₀⟩
    have hle : vectorSpan ℝ W ≤
        LinearMap.eqLocus φ.linearIsometryEquiv.toLinearMap LinearMap.id := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      change φ.linearIsometryEquiv (w₁ -ᵥ w₂) = w₁ -ᵥ w₂
      rw [φ.map_vsub, hfix w₁ hw₁, hfix w₂ hw₂]
    have hv : x -ᵥ w₀ ∈ vectorSpan ℝ W := by
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hx (subset_affineSpan ℝ W hw₀)
    have hlin : φ.linearIsometryEquiv (x -ᵥ w₀) = x -ᵥ w₀ := hle hv
    calc φ x = φ ((x -ᵥ w₀) +ᵥ w₀) := by rw [vsub_vadd]
      _ = φ.linearIsometryEquiv (x -ᵥ w₀) +ᵥ φ w₀ := φ.map_vadd w₀ (x -ᵥ w₀)
      _ = (x -ᵥ w₀) +ᵥ w₀ := by rw [hlin, hfix w₀ hw₀]
      _ = x := vsub_vadd x w₀
  · have hbot : x ∈ (⊥ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) := by
      simpa [Set.not_nonempty_iff_eq_empty.mp hne] using hx
    exact False.elim hbot

/-- For a finite hyperplane arrangement `ℋ` in `ℝ^n` whose normal lines span a subspace of
dimension at least `3`, there is a nonzero polynomial `f` such that whenever `f(v) ≠ 0`, every
Euclidean affine isometry mapping the reflection set `W = {ref_H(v) | H ∈ ℋ}` into itself fixes
every point of `W` and restricts to the identity on `affineSpan ℝ W`. -/
theorem isometry_eq_id_on_affineSpan_reflections {n : ℕ}
    (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))))
    (hℋ : ∀ H ∈ ℋ, IsAffineHyperplane H)
    (hdim : 3 ≤ Module.finrank ℝ ↥(⨆ H ∈ ℋ, H.directionᗮ)) :
    ∃ f : MvPolynomial (Fin n) ℝ, f ≠ 0 ∧
      ∀ v : EuclideanSpace ℝ (Fin n), MvPolynomial.eval v.ofLp f ≠ 0 →
        let W : Set (EuclideanSpace ℝ (Fin n)) :=
          (fun H ↦ hyperplaneRefl H v) '' (ℋ : Set _)
        ∀ φ : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n),
          (∀ w ∈ W, φ w ∈ W) →
          (∀ w ∈ W, φ w = w) ∧ ∀ x ∈ affineSpan ℝ W, φ x = x := by
  classical
  obtain ⟨f, hf_ne, hf⟩ := symmetries_three_dim ℋ hℋ
  refine ⟨f, hf_ne, ?_⟩
  intro v hfv W φ hperm
  obtain ⟨h3d, _⟩ := hf v hfv
  let e : ℋ ≃ Fin ℋ.card := ℋ.equivFin
  let H : Fin ℋ.card → AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) := fun i ↦ (e.symm i).1
  have hH_mem : ∀ i, H i ∈ ℋ := fun i ↦ (e.symm i).2
  have hsup_eq : (⨆ i, (H i).directionᗮ) = ⨆ L ∈ ℋ, L.directionᗮ := by
    apply le_antisymm
    · exact iSup_le fun i ↦ le_iSup₂_of_le (H i) (hH_mem i) le_rfl
    · refine iSup₂_le fun L hL ↦ ?_
      have hHi : H (e ⟨L, hL⟩) = L := by simp [H]
      rw [← hHi]
      exact le_iSup (fun i ↦ (H i).directionᗮ) (e ⟨L, hL⟩)
  have hdim' : 3 ≤ Module.finrank ℝ ↥(⨆ i, (H i).directionᗮ) := by
    rwa [hsup_eq]
  have hex : ∀ i, ∃ L ∈ ℋ, hyperplaneRefl L v = φ (hyperplaneRefl (H i) v) := by
    intro i
    have hw : hyperplaneRefl (H i) v ∈ W := ⟨H i, hH_mem i, rfl⟩
    exact hperm _ hw
  choose H' hH'_mem hH'_eq using hex
  have hdist : ∀ i j : Fin ℋ.card, i < j →
      ‖hyperplaneRefl (H i) v - hyperplaneRefl (H j) v‖ =
        ‖hyperplaneRefl (H' i) v - hyperplaneRefl (H' j) v‖ := by
    intro i j _
    rw [hH'_eq i, hH'_eq j, ← dist_eq_norm, ← dist_eq_norm, φ.dist_map]
  have hfixed_idx := h3d H H' hH_mem hH'_mem hdim' hdist
  have hfix : ∀ w ∈ W, φ w = w := by
    rintro w ⟨L, hL, rfl⟩
    dsimp only
    have hHi : H (e ⟨L, hL⟩) = L := by simp [H]
    rw [← hHi, ← hH'_eq (e ⟨L, hL⟩), (hfixed_idx (e ⟨L, hL⟩)).2]
  exact ⟨hfix, fun x hx ↦ affineIsometryEquiv_eq_self_of_mem_affineSpan hfix hx⟩

/-! ### Conjugation of hyperplane reflections and the planar identity `rot_{2φ} ∘ ref_H` -/

/-- The image of an affine hyperplane under a Euclidean affine isometry is an affine
hyperplane. -/
theorem IsAffineHyperplane.map_affineIsometryEquiv {n : ℕ}
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (hH : IsAffineHyperplane H)
    (ψ : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsAffineHyperplane (H.map ψ.toAffineMap) := by
  rw [isAffineHyperplane_iff]
  refine ⟨?_, ?_⟩
  · rcases (isAffineHyperplane_iff H).mp hH |>.1 with ⟨p, hp⟩
    exact ⟨ψ p, ⟨p, hp, rfl⟩⟩
  · rw [AffineSubspace.map_direction]
    have hfin : Module.finrank ℝ
        (H.direction.map ψ.linearIsometryEquiv.toLinearEquiv.toLinearMap) =
        Module.finrank ℝ H.direction :=
      LinearEquiv.finrank_map_eq ψ.linearIsometryEquiv.toLinearEquiv H.direction
    change Module.finrank ℝ
      (H.direction.map ψ.linearIsometryEquiv.toLinearEquiv.toLinearMap) + 1 = n
    rw [hfin]
    exact hH.finrank_direction

/-- Conjugating `hyperplaneRefl H` by a Euclidean affine isometry `ψ` yields reflection across
the image hyperplane `H.map ψ.toAffineMap`. -/
theorem hyperplaneRefl_map_affineIsometryEquiv {n : ℕ}
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (hH : IsAffineHyperplane H)
    (ψ : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    hyperplaneRefl (H.map ψ.toAffineMap) v = ψ (hyperplaneRefl H (ψ.symm v)) := by
  obtain ⟨u, hu, hspan, _⟩ := hH.exists_unitNormal
  rcases (isAffineHyperplane_iff H).mp hH |>.1 with ⟨p, hp⟩
  have hu_mem : u ∈ H.directionᗮ := hspan ▸ Submodule.subset_span (Set.mem_singleton u)
  have hH' : IsAffineHyperplane (H.map ψ.toAffineMap) := hH.map_affineIsometryEquiv ψ
  have hu'_norm : ‖ψ.linearIsometryEquiv u‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, hu]
  have hu'_mem : ψ.linearIsometryEquiv u ∈ (H.map ψ.toAffineMap).directionᗮ := by
    rw [AffineSubspace.map_direction, Submodule.mem_orthogonal]
    rintro _ ⟨w, hw, rfl⟩
    change ⟪ψ.linearIsometryEquiv w, ψ.linearIsometryEquiv u⟫_ℝ = 0
    rw [LinearIsometryEquiv.inner_map_map]
    rw [Submodule.mem_orthogonal] at hu_mem
    exact hu_mem w hw
  have hp' : ψ p ∈ H.map ψ.toAffineMap := ⟨p, hp, rfl⟩
  rw [hyperplaneRefl_formula hH' hu'_norm hu'_mem hp' v,
    hyperplaneRefl_formula hH hu hu_mem hp (ψ.symm v)]
  have hsub : ψ.symm v - (2 * ⟪u, ψ.symm v - p⟫_ℝ) • u =
      (-(2 * ⟪u, ψ.symm v - p⟫_ℝ) • u) +ᵥ ψ.symm v := by
    rw [vadd_eq_add, neg_smul]; abel
  rw [hsub, ψ.map_vadd, ψ.apply_symm_apply, map_smul, vadd_eq_add]
  have hinner : ⟪ψ.linearIsometryEquiv u, v - ψ p⟫_ℝ = ⟪u, ψ.symm v - p⟫_ℝ := by
    have hdiff : v - ψ p = ψ.linearIsometryEquiv (ψ.symm v - p) := by
      rw [← vsub_eq_sub, ← vsub_eq_sub, ψ.map_vsub, ψ.apply_symm_apply]
    rw [hdiff, LinearIsometryEquiv.inner_map_map]
  rw [hinner, neg_smul]
  abel

/-- Reflection across a line through the origin in `ℝ^2` anticommutes with quarter-turn
rotation `rot90`. -/
private lemma hyperplaneRefl_rot90_eq_neg_rot90
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hH : IsAffineHyperplane H) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ H)
    (v : EuclideanSpace ℝ (Fin 2)) :
    hyperplaneRefl H (EuclideanGeometry.rot90 v) =
      -EuclideanGeometry.rot90 (hyperplaneRefl H v) := by
  obtain ⟨u, hu, hspan, _⟩ := hH.exists_unitNormal
  have hu_mem : u ∈ H.directionᗮ := hspan ▸ Submodule.subset_span (Set.mem_singleton u)
  rw [hyperplaneRefl_formula hH hu hu_mem h0 (EuclideanGeometry.rot90 v),
    hyperplaneRefl_formula hH hu hu_mem h0 v, sub_zero, sub_zero,
    EuclideanGeometry.rot90_sub, EuclideanGeometry.rot90_smul]
  have hdecomp := EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one hu
    (EuclideanGeometry.rot90 v)
  have hinner_rot : ⟪EuclideanGeometry.rot90 v, EuclideanGeometry.rot90 u⟫_ℝ = ⟪u, v⟫_ℝ := by
    rw [← EuclideanGeometry.rot90LI_apply v, ← EuclideanGeometry.rot90LI_apply u,
      LinearIsometryEquiv.inner_map_map, real_inner_comm]
  rw [hinner_rot, real_inner_comm u (EuclideanGeometry.rot90 v)] at hdecomp
  have htwo : (2 : ℝ) • EuclideanGeometry.rot90 v =
      (2 * ⟪u, EuclideanGeometry.rot90 v⟫_ℝ) • u +
        (2 * ⟪u, v⟫_ℝ) • EuclideanGeometry.rot90 u := by
    conv_lhs => rw [hdecomp]
    rw [smul_add, smul_smul, smul_smul]
  have hdiff : EuclideanGeometry.rot90 v - (2 * ⟪u, EuclideanGeometry.rot90 v⟫_ℝ) • u -
      -(EuclideanGeometry.rot90 v - (2 * ⟪u, v⟫_ℝ) • EuclideanGeometry.rot90 u) = 0 := by
    calc EuclideanGeometry.rot90 v - (2 * ⟪u, EuclideanGeometry.rot90 v⟫_ℝ) • u -
          -(EuclideanGeometry.rot90 v - (2 * ⟪u, v⟫_ℝ) • EuclideanGeometry.rot90 u)
        = (2 : ℝ) • EuclideanGeometry.rot90 v -
          ((2 * ⟪u, EuclideanGeometry.rot90 v⟫_ℝ) • u +
            (2 * ⟪u, v⟫_ℝ) • EuclideanGeometry.rot90 u) := by
          rw [two_smul]; abel
      _ = 0 := by rw [htwo, sub_self]
  exact sub_eq_zero.mp hdiff

/-- Reflection across a line through the origin in `ℝ^2` conjugates rotation by `φ` to
rotation by `-φ`. -/
private lemma hyperplaneRefl_planarRot_hyperplaneRefl
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hH : IsAffineHyperplane H) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ H)
    (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    hyperplaneRefl H (EuclideanGeometry.planarRot φ (hyperplaneRefl H v)) =
      EuclideanGeometry.planarRot (-φ) v := by
  obtain ⟨u, hu, hspan, _⟩ := hH.exists_unitNormal
  have hu_mem : u ∈ H.directionᗮ := hspan ▸ Submodule.subset_span (Set.mem_singleton u)
  have href_add : ∀ x y, hyperplaneRefl H (x + y) = hyperplaneRefl H x + hyperplaneRefl H y := by
    intro x y
    rw [hyperplaneRefl_formula hH hu hu_mem h0 (x + y),
      hyperplaneRefl_formula hH hu hu_mem h0 x,
      hyperplaneRefl_formula hH hu hu_mem h0 y, sub_zero, sub_zero, sub_zero,
      inner_add_right, mul_add, add_smul]
    abel
  have href_smul : ∀ (a : ℝ) x, hyperplaneRefl H (a • x) = a • hyperplaneRefl H x := by
    intro a x
    rw [hyperplaneRefl_formula hH hu hu_mem h0 (a • x),
      hyperplaneRefl_formula hH hu hu_mem h0 x, sub_zero, sub_zero,
      inner_smul_right, smul_sub, smul_smul]
    ring_nf
  rw [EuclideanGeometry.planarRot_apply φ (hyperplaneRefl H v), href_add, href_smul, href_smul,
    hyperplaneRefl_involutive hH v, hyperplaneRefl_rot90_eq_neg_rot90 hH h0,
    hyperplaneRefl_involutive hH v, smul_neg, EuclideanGeometry.planarRot_apply (-φ) v,
    Real.cos_neg, Real.sin_neg, neg_smul]

/-- For any line `H` through the origin in `ℝ^2`, any angle `φ`, and any `v ∈ ℝ^2`,
`rot_{2φ}(ref_H(v)) = ref_{rot_φ(H)}(v)`. -/
theorem planarRot_two_mul_comp_hyperplaneRefl
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hH : IsAffineHyperplane H) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ H)
    (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.planarRot (2 * φ) (hyperplaneRefl H v) =
      hyperplaneRefl
        (H.map (EuclideanGeometry.planarRot φ).toAffineIsometryEquiv.toAffineMap) v := by
  calc EuclideanGeometry.planarRot (2 * φ) (hyperplaneRefl H v)
      = EuclideanGeometry.planarRot (φ + φ) (hyperplaneRefl H v) := by rw [two_mul]
    _ = EuclideanGeometry.planarRot φ
          (EuclideanGeometry.planarRot φ (hyperplaneRefl H v)) :=
        EuclideanGeometry.planarRot_add φ φ _
    _ = EuclideanGeometry.planarRot φ
          (hyperplaneRefl H (hyperplaneRefl H
            (EuclideanGeometry.planarRot φ (hyperplaneRefl H v)))) := by
        rw [hyperplaneRefl_involutive hH]
    _ = EuclideanGeometry.planarRot φ
          (hyperplaneRefl H (EuclideanGeometry.planarRot (-φ) v)) := by
        rw [hyperplaneRefl_planarRot_hyperplaneRefl hH h0]
    _ = (EuclideanGeometry.planarRot φ).toAffineIsometryEquiv
          (hyperplaneRefl H
            ((EuclideanGeometry.planarRot φ).toAffineIsometryEquiv.symm v)) := by
        rw [EuclideanGeometry.planarRot_neg]
        rfl
    _ = hyperplaneRefl
          (H.map (EuclideanGeometry.planarRot φ).toAffineIsometryEquiv.toAffineMap) v :=
        (hyperplaneRefl_map_affineIsometryEquiv hH
          (EuclideanGeometry.planarRot φ).toAffineIsometryEquiv v).symm

/-! ### Part (b): 2D counterexample lines and regular `k`-gon reflection arrangement -/

/-- A planar rotation by `2φ` has no nonzero fixed points when `φ` is not a multiple of `π`. -/
private lemma planarRot_two_mul_ne_self_of_ne_zero {φ : ℝ}
    (hφ : ∀ k : ℤ, φ ≠ k * Real.pi) {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    EuclideanGeometry.planarRot (2 * φ) w ≠ w := by
  intro hfix
  have hinner : ⟪EuclideanGeometry.planarRot (2 * φ) w, w⟫_ℝ = ⟪w, w⟫_ℝ := by
    rw [hfix]
  rw [EuclideanGeometry.planarRot_apply, inner_add_left, inner_smul_left, inner_smul_left,
    EuclideanGeometry.inner_rot90_self, mul_zero, add_zero, conj_trivial] at hinner
  have hw_sq : ⟪w, w⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hcos : Real.cos (2 * φ) = 1 := by
    have : (Real.cos (2 * φ) - 1) * ⟪w, w⟫_ℝ = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hw_sq)
  have hsin_sq : Real.sin φ ^ 2 = 0 := by
    have h2 := Real.cos_two_mul' φ
    have h1 := Real.sin_sq_add_cos_sq φ
    linarith
  have hsin : Real.sin φ = 0 := sq_eq_zero_iff.mp hsin_sq
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  exact hφ k hk.symm

/-- A line through the origin in `ℝ^2` is preserved by `planarRot φ` if and only if `φ` is an
integer multiple of `π`. -/
private lemma map_planarRot_eq_self_iff
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hH : IsAffineHyperplane H) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ H) (φ : ℝ) :
    H.map (EuclideanGeometry.planarRot φ).toAffineIsometryEquiv.toAffineMap = H ↔
      ∃ k : ℤ, φ = k * Real.pi := by
  obtain ⟨u, hu, hspan, hmem⟩ := hH.exists_unitNormal
  constructor
  · intro hmap
    have hrot_u_mem : EuclideanGeometry.rot90 u ∈ H := by
      rw [hmem 0 h0, sub_zero, EuclideanGeometry.inner_self_rot90]
    have hrot_img : EuclideanGeometry.planarRot φ (EuclideanGeometry.rot90 u) ∈ H := by
      rw [← hmap]
      exact ⟨EuclideanGeometry.rot90 u, hrot_u_mem, rfl⟩
    have horth : ⟪u, EuclideanGeometry.planarRot φ (EuclideanGeometry.rot90 u)⟫_ℝ = 0 := by
      simpa using (hmem 0 h0 _).mp hrot_img
    rw [EuclideanGeometry.planarRot_apply, EuclideanGeometry.rot90_rot90, inner_add_right,
      inner_smul_right, inner_smul_right, EuclideanGeometry.inner_self_rot90, mul_zero, zero_add,
      inner_neg_right, real_inner_self_eq_norm_sq, hu] at horth
    have hsin : Real.sin φ = 0 := by linarith
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, rfl⟩
    have hsin : Real.sin (k * Real.pi) = 0 := Real.sin_int_mul_pi k
    apply (hH.map_affineIsometryEquiv
      (EuclideanGeometry.planarRot (k * Real.pi)).toAffineIsometryEquiv).eq_of_le hH
    rintro _ ⟨x, hx, rfl⟩
    change EuclideanGeometry.planarRot (k * Real.pi) x ∈ H
    rw [EuclideanGeometry.planarRot_apply, hsin, zero_smul, add_zero, hmem 0 h0, sub_zero,
      inner_smul_right]
    have hx0 : ⟪u, x⟫_ℝ = 0 := by simpa using (hmem 0 h0 x).mp hx
    rw [hx0, mul_zero]

/-- Reflection across a hyperplane through the origin preserves the norm of every vector. -/
private lemma norm_hyperplaneRefl_of_zero_mem {n : ℕ}
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hH : IsAffineHyperplane H) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ H)
    (v : EuclideanSpace ℝ (Fin n)) : ‖hyperplaneRefl H v‖ = ‖v‖ := by
  have : Nonempty H := hH.nonempty
  have hfix0 : hyperplaneRefl H 0 = 0 := (hyperplaneRefl_eq_self_iff hH 0).mpr h0
  rw [← sub_zero (hyperplaneRefl H v), ← hfix0, ← dist_eq_norm,
    hyperplaneRefl_eq_reflection, hyperplaneRefl_eq_reflection,
    AffineIsometryEquiv.dist_map, dist_eq_norm, sub_zero]

/-- Every nonzero multivariate polynomial over `ℝ` has a non-root in `ℝ^n`. -/
private lemma exists_eval_ne_zero {n : ℕ} {f : MvPolynomial (Fin n) ℝ} (hf : f ≠ 0) :
    ∃ v : EuclideanSpace ℝ (Fin n), MvPolynomial.eval v.ofLp f ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hf
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  exact hall (WithLp.toLp 2 x)

/-- Every nonzero polynomial in `2` variables over `ℝ` has a nonzero non-root in `ℝ^2`. -/
private lemma exists_ne_zero_and_eval_ne_zero {f : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0) :
    ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ MvPolynomial.eval v.ofLp f ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hf
  have hinf : (({0} : Set ℝ)ᶜ).Infinite := by
    rw [Set.compl_eq_univ_sdiff]
    exact Set.infinite_univ.sdiff (Set.finite_singleton 0)
  apply MvPolynomial.funext_set (fun _ ↦ ({0} : Set ℝ)ᶜ) (fun _ ↦ hinf)
  intro x hx
  rw [map_zero]
  have hx0 : x 0 ≠ 0 := hx 0 trivial
  have hv_ne : WithLp.toLp 2 x ≠ (0 : EuclideanSpace ℝ (Fin 2)) := by
    intro h0
    exact hx0 (by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0)
  exact hall (WithLp.toLp 2 x) hv_ne

/-- Two-dimensional counterexample to three-dimensional symmetry breaking: rotating any family
of lines through the origin in `ℝ^2` by an angle `φ` not a multiple of `π` produces distinct
lines through the origin whose reflections of every `v ∈ ℝ^2` have identical pairwise distances,
while moving every reflection point whenever `v ≠ 0`. -/
theorem two_dim_origin_lines_isometry_counterexample {m : ℕ}
    (H : Fin m → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (hH : ∀ i, IsAffineHyperplane (H i) ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ H i)
    {φ : ℝ} (hφ : ∀ k : ℤ, φ ≠ k * Real.pi) :
    let H' : Fin m → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
      fun i ↦
        (H i).map (EuclideanGeometry.planarRot φ).toAffineIsometryEquiv.toAffineMap
    (∀ i, IsAffineHyperplane (H' i) ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ H' i) ∧
    (∀ i, H i ≠ H' i) ∧
    (∀ v : EuclideanSpace ℝ (Fin 2), ∀ i j : Fin m,
      ‖hyperplaneRefl (H i) v - hyperplaneRefl (H j) v‖ =
        ‖hyperplaneRefl (H' i) v - hyperplaneRefl (H' j) v‖) ∧
    (∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
      ∀ i, hyperplaneRefl (H i) v ≠ hyperplaneRefl (H' i) v) := by
  intro H'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(hH i).1.map_affineIsometryEquiv _, ?_⟩
    exact ⟨0, (hH i).2, map_zero (EuclideanGeometry.planarRot φ)⟩
  · intro i heq
    obtain ⟨k, hk⟩ := (map_planarRot_eq_self_iff (hH i).1 (hH i).2 φ).mp heq.symm
    exact hφ k hk
  · intro v i j
    rw [← planarRot_two_mul_comp_hyperplaneRefl (hH i).1 (hH i).2 φ v,
      ← planarRot_two_mul_comp_hyperplaneRefl (hH j).1 (hH j).2 φ v,
      ← map_sub, LinearIsometryEquiv.norm_map]
  · intro v hv i heq
    rw [← planarRot_two_mul_comp_hyperplaneRefl (hH i).1 (hH i).2 φ v] at heq
    have hw_ne : hyperplaneRefl (H i) v ≠ 0 := by
      intro h0
      have hnorm := norm_hyperplaneRefl_of_zero_mem (hH i).1 (hH i).2 v
      rw [h0, norm_zero] at hnorm
      exact hv (norm_eq_zero.mp hnorm.symm)
    exact planarRot_two_mul_ne_self_of_ne_zero hφ hw_ne heq.symm

/-- Regular `k`-gon reflection arrangement (`k ≥ 3`): rotating a line `H₀` through the origin in
`ℝ^2` by multiples of `π / k` produces `k` distinct lines through the origin whose reflections
of every `v ∈ ℝ^2` are cyclically permuted by `rot_{2π/k}` (and move every reflection point
when `v ≠ 0`). Consequently, no nonzero polynomial `f ∈ ℝ[x₁, x₂]` can break all symmetries of
the reflection points on `{v | f(v) ≠ 0}`. -/
theorem regular_polygon_reflection_arrangement {k : ℕ} (hk : 3 ≤ k)
    {H₀ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hH₀ : IsAffineHyperplane H₀) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ H₀) :
    let H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
      fun i ↦
        H₀.map (EuclideanGeometry.planarRot
          ((i.val : ℝ) * (Real.pi / k))).toAffineIsometryEquiv.toAffineMap
    let rot : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanGeometry.planarRot (2 * (Real.pi / k))).toAffineIsometryEquiv
    (∀ i, IsAffineHyperplane (H i) ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ H i) ∧
    Function.Injective H ∧
    (∀ (v : EuclideanSpace ℝ (Fin 2)) (i : Fin k),
      hyperplaneRefl (H ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) v =
        rot (hyperplaneRefl (H i) v)) ∧
    ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
      (ℋ : Set _) = Set.range H ∧ ℋ.card = k ∧
      (∀ v : EuclideanSpace ℝ (Fin 2),
        let W : Set (EuclideanSpace ℝ (Fin 2)) :=
          (fun L ↦ hyperplaneRefl L v) '' (ℋ : Set _)
        rot '' W = W ∧ (v ≠ 0 → ∀ w ∈ W, rot w ≠ w)) ∧
      (∀ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 →
        ∃ v : EuclideanSpace ℝ (Fin 2),
          MvPolynomial.eval v.ofLp f ≠ 0 ∧
          let W : Set (EuclideanSpace ℝ (Fin 2)) :=
            (fun L ↦ hyperplaneRefl L v) '' (ℋ : Set _)
          rot '' W = W ∧ ∀ w ∈ W, rot w ≠ w) := by
  classical
  intro H rot
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hH_prop : ∀ i, IsAffineHyperplane (H i) ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ H i := by
    intro i
    exact ⟨hH₀.map_affineIsometryEquiv _,
      ⟨0, h0, map_zero (EuclideanGeometry.planarRot _)⟩⟩
  have hmap_comp : ∀ α β : ℝ,
      (H₀.map (EuclideanGeometry.planarRot α).toAffineIsometryEquiv.toAffineMap).map
        (EuclideanGeometry.planarRot β).toAffineIsometryEquiv.toAffineMap =
        H₀.map (EuclideanGeometry.planarRot (β + α)).toAffineIsometryEquiv.toAffineMap := by
    intro α β
    rw [AffineSubspace.map_map]
    congr 1
    apply AffineMap.ext
    intro x
    exact (EuclideanGeometry.planarRot_add β α x).symm
  have hH_inj : Function.Injective H := by
    intro i j hij
    have hrot_eq :
        H₀.map (EuclideanGeometry.planarRot
          (((i.val : ℝ) - (j.val : ℝ)) * (Real.pi / k))).toAffineIsometryEquiv.toAffineMap =
          H₀ := by
      have hsub_add : -((j.val : ℝ) * (Real.pi / k)) + (i.val : ℝ) * (Real.pi / k) =
          ((i.val : ℝ) - (j.val : ℝ)) * (Real.pi / k) := by ring
      rw [← hsub_add, ← hmap_comp]
      change (H i).map
        (EuclideanGeometry.planarRot
          (-((j.val : ℝ) * (Real.pi / k)))).toAffineIsometryEquiv.toAffineMap = H₀
      rw [hij, hmap_comp, neg_add_cancel, EuclideanGeometry.planarRot_zero]
      ext x
      simp
    obtain ⟨m, hm⟩ := (map_planarRot_eq_self_iff hH₀ h0 _).mp hrot_eq
    have hmk : (i.val : ℝ) - (j.val : ℝ) = (m : ℝ) * (k : ℝ) := by
      have h1 : ((i.val : ℝ) - (j.val : ℝ)) / (k : ℝ) = (m : ℝ) := by
        apply mul_right_cancel₀ hpi_ne
        calc ((i.val : ℝ) - (j.val : ℝ)) / (k : ℝ) * Real.pi
            = ((i.val : ℝ) - (j.val : ℝ)) * (Real.pi / (k : ℝ)) := by ring
          _ = (m : ℝ) * Real.pi := hm
      exact (div_eq_iff (ne_of_gt hk_pos)).mp h1
    have hi_lt : (i.val : ℝ) < (k : ℝ) := by exact_mod_cast i.isLt
    have hj_lt : (j.val : ℝ) < (k : ℝ) := by exact_mod_cast j.isLt
    have hm_lt : (m : ℝ) < 1 := by nlinarith
    have hm_gt : (-1 : ℝ) < (m : ℝ) := by nlinarith
    have hm_zero : m = 0 := by
      have h1 : m < 1 := by exact_mod_cast hm_lt
      have h2 : -1 < m := by exact_mod_cast hm_gt
      omega
    have hij_real : (i.val : ℝ) = (j.val : ℝ) := by
      rw [hm_zero, Int.cast_zero, zero_mul] at hmk
      linarith
    exact Fin.ext (by exact_mod_cast hij_real)
  have hstep_line : ∀ i : Fin k,
      (H i).map (EuclideanGeometry.planarRot (Real.pi / k)).toAffineIsometryEquiv.toAffineMap =
        H ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
    intro i
    rw [hmap_comp]
    by_cases hlt : i.val + 1 < k
    · have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt hlt
      have hangle : Real.pi / k + (i.val : ℝ) * (Real.pi / k) =
          (((i.val + 1) % k : ℕ) : ℝ) * (Real.pi / k) := by
        rw [hmod, Nat.cast_add, Nat.cast_one]; ring
      rw [hangle]
    · have heq : i.val + 1 = k := by omega
      have hmod : (i.val + 1) % k = 0 := by rw [heq, Nat.mod_self]
      have hangle : Real.pi / (k : ℝ) + (i.val : ℝ) * (Real.pi / (k : ℝ)) = Real.pi := by
        have hk_cast : (i.val : ℝ) + 1 = (k : ℝ) := by exact_mod_cast heq
        calc Real.pi / (k : ℝ) + (i.val : ℝ) * (Real.pi / (k : ℝ))
            = ((i.val : ℝ) + 1) * (Real.pi / (k : ℝ)) := by ring
          _ = (k : ℝ) * (Real.pi / (k : ℝ)) := by rw [hk_cast]
          _ = Real.pi := mul_div_cancel₀ Real.pi (ne_of_gt hk_pos)
      have h0_eq : H ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = H₀ := by
        change H₀.map (EuclideanGeometry.planarRot
          ((((i.val + 1) % k : ℕ) : ℝ) * (Real.pi / (k : ℝ)))).toAffineIsometryEquiv.toAffineMap =
            H₀
        rw [hmod, Nat.cast_zero, zero_mul, EuclideanGeometry.planarRot_zero]
        ext x
        simp
      rw [hangle, h0_eq]
      exact (map_planarRot_eq_self_iff hH₀ h0 _).mpr ⟨1, by simp⟩
  have hstep_refl : ∀ (v : EuclideanSpace ℝ (Fin 2)) (i : Fin k),
      hyperplaneRefl (H ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) v =
        rot (hyperplaneRefl (H i) v) := by
    intro v i
    rw [← hstep_line i]
    exact (planarRot_two_mul_comp_hyperplaneRefl (hH_prop i).1 (hH_prop i).2
      (Real.pi / k) v).symm
  have hφ_not_mul : ∀ m : ℤ, Real.pi / (k : ℝ) ≠ (m : ℝ) * Real.pi := by
    intro m hm
    have h1 : (1 : ℝ) / (k : ℝ) = (m : ℝ) := by
      apply mul_right_cancel₀ hpi_ne
      calc (1 : ℝ) / (k : ℝ) * Real.pi = Real.pi / (k : ℝ) := by ring
        _ = (m : ℝ) * Real.pi := hm
    have hmk : (1 : ℝ) = (m : ℝ) * (k : ℝ) := by
      field_simp [ne_of_gt hk_pos] at h1
      linarith
    have hm_gt : (0 : ℝ) < (m : ℝ) := by nlinarith
    have hm_lt : (m : ℝ) < 1 := by
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have h1' : (0 : ℤ) < m := by exact_mod_cast hm_gt
    have h2' : m < (1 : ℤ) := by exact_mod_cast hm_lt
    omega
  let ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := Finset.univ.image H
  have hW_prop : ∀ v : EuclideanSpace ℝ (Fin 2),
      let W : Set (EuclideanSpace ℝ (Fin 2)) :=
        (fun L ↦ hyperplaneRefl L v) '' (ℋ : Set _)
      rot '' W = W ∧ (v ≠ 0 → ∀ w ∈ W, rot w ≠ w) := by
    intro v W
    have hW_sym : rot '' W = W := by
      ext y
      constructor
      · rintro ⟨w, ⟨L, hL, rfl⟩, rfl⟩
        simp only [ℋ, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hL
        obtain ⟨i, rfl⟩ := hL
        refine ⟨H ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩, ?_, hstep_refl v i⟩
        simp [ℋ]
      · rintro ⟨L, hL, rfl⟩
        simp only [ℋ, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hL
        obtain ⟨j, rfl⟩ := hL
        let i : Fin k := ⟨(j.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
        have hsucc : (i.val + 1) % k = j.val := by
          dsimp only [i]
          rw [Nat.mod_add_mod]
          have hadd : j.val + k - 1 + 1 = j.val + k := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        have hHi : H ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = H j :=
          congrArg H (Fin.ext hsucc)
        refine ⟨hyperplaneRefl (H i) v, ⟨H i, by simp [ℋ], rfl⟩, ?_⟩
        rw [← hstep_refl v i, hHi]
    refine ⟨hW_sym, fun hv w hw ↦ ?_⟩
    rcases hw with ⟨L, hL, rfl⟩
    simp only [ℋ, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hL
    obtain ⟨i, rfl⟩ := hL
    have hw_ne : hyperplaneRefl (H i) v ≠ 0 := by
      intro h0_eq
      have hnorm := norm_hyperplaneRefl_of_zero_mem (hH_prop i).1 (hH_prop i).2 v
      rw [h0_eq, norm_zero] at hnorm
      exact hv (norm_eq_zero.mp hnorm.symm)
    exact planarRot_two_mul_ne_self_of_ne_zero hφ_not_mul hw_ne
  refine ⟨hH_prop, hH_inj, hstep_refl, ℋ, ?_, ?_, hW_prop, ?_⟩
  · simp [ℋ, Set.range]
  · rw [Finset.card_image_of_injective _ hH_inj, Finset.card_fin]
  · intro f hf
    obtain ⟨v, hv_ne, hfv⟩ := exists_ne_zero_and_eval_ne_zero hf
    exact ⟨v, hfv, (hW_prop v).1, (hW_prop v).2 hv_ne⟩

/-! ### Concrete hyperplanes and intended-domain non-vacuity witnesses -/

/-- The affine subspace `{x | ⟪u, x⟫_ℝ = c}` in `EuclideanSpace ℝ (Fin n)`. When `u ≠ 0`, this
is an affine hyperplane with normal line `ℝ ∙ u`. -/
def normalHyperplane {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | ⟪u, x⟫_ℝ = c}
  smul_vsub_vadd_mem' s p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add] at *
    rw [inner_add_right, inner_smul_right, inner_sub_right, hp₁, hp₂, hp₃]
    ring

/-- Unapplied defining equation for `normalHyperplane` membership. -/
theorem normalHyperplane_coe_def {n : ℕ} :
    (fun (u : EuclideanSpace ℝ (Fin n)) (c : ℝ) ↦
      (normalHyperplane u c : Set (EuclideanSpace ℝ (Fin n)))) =
      fun u c ↦ {x | ⟪u, x⟫_ℝ = c} := by rfl

/-- Membership characterization for `normalHyperplane`. -/
@[simp, grind =]
theorem mem_normalHyperplane_iff {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ normalHyperplane u c ↔ ⟪u, x⟫_ℝ = c := Iff.rfl

/-- For any nonzero vector `u`, the orthogonal complement of `(normalHyperplane u c).direction`
is `Submodule.span ℝ {u}`. -/
theorem orthogonal_direction_normalHyperplane {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) (c : ℝ) :
    (normalHyperplane u c).directionᗮ = Submodule.span ℝ {u} := by
  have hnorm_sq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hp : (c / ‖u‖ ^ 2) • u ∈ normalHyperplane u c := by
    rw [mem_normalHyperplane_iff, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ c hnorm_sq]
  have hdir : (normalHyperplane u c).direction = (Submodule.span ℝ {u})ᗮ := by
    ext w
    rw [← AffineSubspace.vadd_mem_iff_mem_direction w hp, vadd_eq_add,
      mem_normalHyperplane_iff, inner_add_right, (mem_normalHyperplane_iff u c _).mp hp,
      Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
    constructor <;> intro h <;> linarith
  rw [hdir, Submodule.orthogonal_orthogonal]

/-- For any nonzero vector `u`, `normalHyperplane u c` is an affine hyperplane. -/
theorem isAffineHyperplane_normalHyperplane {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) (c : ℝ) :
    IsAffineHyperplane (normalHyperplane u c) := by
  rw [isAffineHyperplane_iff]
  have hnorm_sq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  refine ⟨⟨(c / ‖u‖ ^ 2) • u, ?_⟩, ?_⟩
  · change (c / ‖u‖ ^ 2) • u ∈ normalHyperplane u c
    rw [mem_normalHyperplane_iff, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ c hnorm_sq]
  · have horth : Module.finrank ℝ (normalHyperplane u c).directionᗮ = 1 := by
      rw [orthogonal_direction_normalHyperplane hu c, finrank_span_singleton hu]
    have hsum := Submodule.finrank_add_finrank_orthogonal (normalHyperplane u c).direction
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
      simp [finrank_euclideanSpace]
    omega

/-- Intended-domain non-vacuity witness for `symmetries_three_dim` and
`isometry_eq_id_on_affineSpan_reflections`: the four planes `x₀ = 0`, `x₁ = 0`, `x₂ = 0`,
`x₀ = 1` in `ℝ^3` are distinct affine hyperplanes whose normals span `ℝ^3`, and there exists a
point `v ∈ ℝ^3` outside the zero locus of the symmetry-breaking polynomial `f`. -/
theorem witness_symmetries_three_dim :
    ∃ (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))))
      (H : Fin 4 → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
      (f : MvPolynomial (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)),
      (∀ L ∈ ℋ, IsAffineHyperplane L) ∧
      (∀ i, H i ∈ ℋ) ∧
      Function.Injective H ∧
      3 ≤ Module.finrank ℝ ↥(⨆ i, (H i).directionᗮ) ∧
      f ≠ 0 ∧ MvPolynomial.eval v.ofLp f ≠ 0 ∧
      (∀ H' : Fin 4 → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
        (∀ i, H' i ∈ ℋ) →
        (∀ i j : Fin 4, i < j →
          ‖hyperplaneRefl (H i) v - hyperplaneRefl (H j) v‖ =
            ‖hyperplaneRefl (H' i) v - hyperplaneRefl (H' j) v‖) →
        ∀ i, H i = H' i ∧ hyperplaneRefl (H i) v = hyperplaneRefl (H' i) v) := by
  classical
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun k ↦ EuclideanSpace.single k 1
  have he_ne : ∀ k : Fin 3, e k ≠ 0 := fun k h0 ↦ by
    have h1 : (e k) k = 0 := by rw [h0]; rfl
    simp [e] at h1
  let H : Fin 4 → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
    ![normalHyperplane (e 0) 0, normalHyperplane (e 1) 0,
      normalHyperplane (e 2) 0, normalHyperplane (e 0) 1]
  have hH_plane : ∀ i : Fin 4, IsAffineHyperplane (H i) := by
    intro i
    fin_cases i <;> exact isAffineHyperplane_normalHyperplane (he_ne _) _
  have hH_inj : Function.Injective H := by
    intro i j hij
    have hmem : ∀ x, x ∈ H i ↔ x ∈ H j := fun x ↦ by rw [hij]
    fin_cases i <;> fin_cases j <;> try rfl
    · have := (hmem (e 1)).mp (by simp [H, e, EuclideanSpace.inner_single_left])
      simp [H, e] at this
    · have := (hmem (e 2)).mp (by simp [H, e, EuclideanSpace.inner_single_left])
      simp [H, e] at this
    · have := (hmem 0).mp (by simp [H]); simp [H] at this
    · have := (hmem (e 0)).mp (by simp [H, e, EuclideanSpace.inner_single_left])
      simp [H, e] at this
    · have := (hmem (e 2)).mp (by simp [H, e, EuclideanSpace.inner_single_left])
      simp [H, e] at this
    · have := (hmem 0).mp (by simp [H]); simp [H] at this
    · have := (hmem (e 0)).mp (by simp [H, e, EuclideanSpace.inner_single_left])
      simp [H, e] at this
    · have := (hmem (e 1)).mp (by simp [H, e, EuclideanSpace.inner_single_left])
      simp [H, e] at this
    · have := (hmem 0).mp (by simp [H]); simp [H] at this
    · have := (hmem 0).mpr (by simp [H]); simp [H] at this
    · have := (hmem 0).mpr (by simp [H]); simp [H] at this
    · have := (hmem 0).mpr (by simp [H]); simp [H] at this
  have hsup_top : (⨆ i : Fin 4, (H i).directionᗮ) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = x 0 • e 0 + x 1 • e 1 + x 2 • e 2 := by
      ext k; fin_cases k <;> simp [e]
    have he_mem : ∀ k : Fin 3, e k ∈ ⨆ i : Fin 4, (H i).directionᗮ := fun k ↦ by
      refine Submodule.mem_iSup_of_mem ⟨k.val, by omega⟩ ?_
      have hHk : H ⟨k.val, by omega⟩ = normalHyperplane (e k) 0 := by fin_cases k <;> rfl
      rw [hHk, orthogonal_direction_normalHyperplane (he_ne k)]
      exact Submodule.subset_span (Set.mem_singleton _)
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (he_mem 0))
        (Submodule.smul_mem _ _ (he_mem 1)))
      (Submodule.smul_mem _ _ (he_mem 2))
  have hdim : 3 ≤ Module.finrank ℝ ↥(⨆ i : Fin 4, (H i).directionᗮ) := by
    rw [hsup_top, finrank_top]
    simp [finrank_euclideanSpace]
  let ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) := Finset.univ.image H
  have hℋ : ∀ L ∈ ℋ, IsAffineHyperplane L := by
    intro L hL
    rcases Finset.mem_image.mp hL with ⟨i, _, rfl⟩
    exact hH_plane i
  obtain ⟨f, hf_ne, hf⟩ := symmetries_three_dim ℋ hℋ
  obtain ⟨v, hfv⟩ := exists_eval_ne_zero hf_ne
  refine ⟨ℋ, H, f, v, hℋ, fun i ↦ Finset.mem_image_of_mem H (Finset.mem_univ i),
    hH_inj, hdim, hf_ne, hfv, fun H' hH'_mem hdist ↦ ?_⟩
  exact (hf v hfv).1 H H' (fun i ↦ Finset.mem_image_of_mem H (Finset.mem_univ i))
    hH'_mem hdim hdist

/-- Intended-domain non-vacuity witness for `symmetries_two_dim`: the three triangle lines
`x₀ = 0`, `x₁ = 0`, and `x₀ + x₁ = 1` in `ℝ^2` are pairwise distinct affine hyperplanes
satisfying `NoThreeMeetCodimTwo` whose normals span `ℝ^2`, and there exists a point `v ∈ ℝ^2`
outside the zero locus of the symmetry-breaking polynomial `f`. -/
theorem witness_symmetries_two_dim :
    ∃ (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
      (H : Fin 3 → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
      (f : MvPolynomial (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      (∀ L ∈ ℋ, IsAffineHyperplane L) ∧
      NoThreeMeetCodimTwo ℋ ∧
      (∀ i, H i ∈ ℋ) ∧
      2 ≤ Module.finrank ℝ ↥(⨆ i, (H i).directionᗮ) ∧
      3 ≤ (Set.range H).ncard ∧
      f ≠ 0 ∧ MvPolynomial.eval v.ofLp f ≠ 0 ∧
      (∀ H' : Fin 3 → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
        (∀ i, H' i ∈ ℋ) →
        (∀ i j : Fin 3, i < j →
          ‖hyperplaneRefl (H i) v - hyperplaneRefl (H j) v‖ =
            ‖hyperplaneRefl (H' i) v - hyperplaneRefl (H' j) v‖) →
        ∀ i, H i = H' i ∧ hyperplaneRefl (H i) v = hyperplaneRefl (H' i) v) := by
  classical
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ EuclideanSpace.single k 1
  have he_ne : ∀ k : Fin 2, e k ≠ 0 := fun k h0 ↦ by
    have h1 : (e k) k = 0 := by rw [h0]; rfl
    simp [e] at h1
  have he01_ne : e 0 + e 1 ≠ 0 := fun h0 ↦ by
    have h1 : (e 0 + e 1) 0 = 0 := by rw [h0]; rfl
    simp [e] at h1
  let H : Fin 3 → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ![normalHyperplane (e 0) 0, normalHyperplane (e 1) 0,
      normalHyperplane (e 0 + e 1) 1]
  have hH_plane : ∀ i : Fin 3, IsAffineHyperplane (H i) := by
    intro i
    fin_cases i
    · exact isAffineHyperplane_normalHyperplane (he_ne 0) 0
    · exact isAffineHyperplane_normalHyperplane (he_ne 1) 0
    · exact isAffineHyperplane_normalHyperplane he01_ne 1
  have hH_inj : Function.Injective H := by
    intro i j hij
    have hmem : ∀ x, x ∈ H i ↔ x ∈ H j := fun x ↦ by rw [hij]
    fin_cases i <;> fin_cases j <;> try rfl
    · have := (hmem (e 1)).mp (by simp [H, e, EuclideanSpace.inner_single_left])
      simp [H, e] at this
    · have := (hmem 0).mp (by simp [H]); simp [H] at this
    · have := (hmem (e 0)).mp (by simp [H, e, EuclideanSpace.inner_single_left])
      simp [H, e] at this
    · have := (hmem 0).mp (by simp [H]); simp [H] at this
    · have := (hmem 0).mpr (by simp [H]); simp [H] at this
    · have := (hmem 0).mpr (by simp [H]); simp [H] at this
  let ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := Finset.univ.image H
  have hℋ : ∀ L ∈ ℋ, IsAffineHyperplane L := by
    intro L hL
    rcases Finset.mem_image.mp hL with ⟨i, _, rfl⟩
    exact hH_plane i
  have hno3 : NoThreeMeetCodimTwo ℋ := by
    rw [noThreeMeetCodimTwo_iff]
    intro L₁ h₁ L₂ h₂ L₃ h₃ h12 h13 h23 ⟨x, ⟨hx₁, hx₂⟩, hx₃⟩ _
    rcases Finset.mem_image.mp h₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨i₂, _, rfl⟩
    rcases Finset.mem_image.mp h₃ with ⟨i₃, _, rfl⟩
    have hi12 : i₁ ≠ i₂ := fun h ↦ h12 (congrArg H h)
    have hi13 : i₁ ≠ i₃ := fun h ↦ h13 (congrArg H h)
    have hi23 : i₂ ≠ i₃ := fun h ↦ h23 (congrArg H h)
    have he_inner : ∀ k : Fin 2, ⟪e k, x⟫_ℝ = x k := fun k ↦ by
      simp [e, EuclideanSpace.inner_single_left]
    have hcontra : x ∈ H 0 → x ∈ H 1 → x ∈ H 2 → False := by
      intro h0x h1x h2x
      have hx0 : x 0 = 0 := by simpa [H, he_inner] using h0x
      have hx1 : x 1 = 0 := by simpa [H, he_inner] using h1x
      have hx01 : x 0 + x 1 = 1 := by simpa [H, inner_add_left, he_inner] using h2x
      linarith
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;>
      first | contradiction | exact hcontra (by assumption) (by assumption) (by assumption)
  have hsup_top : (⨆ i : Fin 3, (H i).directionᗮ) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = x 0 • e 0 + x 1 • e 1 := by
      ext k; fin_cases k <;> simp [e]
    have he_mem : ∀ k : Fin 2, e k ∈ ⨆ i : Fin 3, (H i).directionᗮ := fun k ↦ by
      refine Submodule.mem_iSup_of_mem ⟨k.val, by omega⟩ ?_
      have hHk : H ⟨k.val, by omega⟩ = normalHyperplane (e k) 0 := by fin_cases k <;> rfl
      rw [hHk, orthogonal_direction_normalHyperplane (he_ne k)]
      exact Submodule.subset_span (Set.mem_singleton _)
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (he_mem 0)) (Submodule.smul_mem _ _ (he_mem 1))
  have hdim : 2 ≤ Module.finrank ℝ ↥(⨆ i : Fin 3, (H i).directionᗮ) := by
    rw [hsup_top, finrank_top]
    simp [finrank_euclideanSpace]
  have hcard : 3 ≤ (Set.range H).ncard := by
    rw [Set.ncard_range_of_injective hH_inj, Nat.card_fin]
  obtain ⟨f, hf_ne, hf⟩ := symmetries_two_dim ℋ hℋ hno3
  obtain ⟨v, hfv⟩ := exists_eval_ne_zero hf_ne
  refine ⟨ℋ, H, f, v, hℋ, hno3, fun i ↦ Finset.mem_image_of_mem H (Finset.mem_univ i),
    hdim, hcard, hf_ne, hfv, fun H' hH'_mem hdist ↦ ?_⟩
  exact (hf v hfv).1 H H' (fun i ↦ Finset.mem_image_of_mem H (Finset.mem_univ i))
    hH'_mem hdim hcard hdist

end

end Papers.arxiv_2403_00698

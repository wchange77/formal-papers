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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.Finset.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Symmetry Breaking via Hyperplane Reflections

This module formalizes Section 3 (*Breaking symmetries*) of Mireille Boutin and Gregor Kemper,
*Path Tracking using Echoes in an Unknown Environment: the Issue of Symmetries and How to Break
Them* (`arXiv:2403.00698`), together with the three-dimensional source-rigidity bridge to the
non-coplanar sound-source rigidity hypothesis of localization.

## Main declarations

* `IsAffineHyperplane`, `hyperplaneRefl`, `NoThreeMeetCodimTwo`, `SourceDistanceRigidity`:
  core geometric predicates and reflection map on `EuclideanSpace ℝ (Fin n)`.
* `symmetries_lemma_a`, `symmetries_lemma_b`, `symmetries_lemma_c`: reflection-distance
  identities characterizing when pairwise reflection distances coincide everywhere on `ℝ^n`.
* `symmetries_three_dim`: generic symmetry breaking for hyperplane tuples whose normal lines
  span a subspace of dimension at least `3`, together with strict separation of `‖ref_H(v) - v‖`
  from all other reflection distances.
* `symmetries_two_dim`: generic symmetry breaking under `NoThreeMeetCodimTwo ℋ` for tuples
  whose normal lines span a subspace of dimension at least `2` with at least `3` distinct
  hyperplanes.
* `symmetries_three_dim_implies_source_rigidity`: in dimension `3`, generic `v` makes the set
  of sound sources `insert v {ref_H(v) | H ∈ ℋ}` satisfy `SourceDistanceRigidity`.

## Source correspondence

* `\label{lSymmetriesA}`, `\label{lSymmetriesB}`, `\label{lSymmetriesC}` →
  `symmetries_lemma_a`, `symmetries_lemma_b`, `symmetries_lemma_c`.
* `\label{tSymmetries3D}` (including `\label{eqIneq3}`) → `symmetries_three_dim`.
* `\label{tSymmetries2D}` (including `\label{eqIneq2}`) → `symmetries_two_dim`.
* `\label{tLocateB}` bridge from `\label{tSymmetries3D}` →
  `symmetries_three_dim_implies_source_rigidity`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2403_00698

open scoped Affine InnerProductSpace

public section

/-! ### Affine hyperplanes in `EuclideanSpace ℝ (Fin n)` -/

/-- An affine subspace `H` of `EuclideanSpace ℝ (Fin n)` is an affine hyperplane if it is
nonempty and its direction has codimension `1`. -/
def IsAffineHyperplane {n : ℕ}
    (H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  (H : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
    Module.finrank ℝ H.direction + 1 = n

/-- Unapplied defining equation for `IsAffineHyperplane`. -/
theorem isAffineHyperplane_def {n : ℕ} :
    @IsAffineHyperplane n =
      fun (H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) ↦
        (H : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
          Module.finrank ℝ H.direction + 1 = n := by rfl

/-- Characterization of `IsAffineHyperplane` in terms of nonemptiness and codimension `1`. -/
@[simp, grind =]
theorem isAffineHyperplane_iff {n : ℕ}
    (H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) :
    IsAffineHyperplane H ↔
      (H : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
        Module.finrank ℝ H.direction + 1 = n := by rfl

/-- An affine hyperplane is nonempty as a subtype. -/
theorem IsAffineHyperplane.nonempty {n : ℕ}
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hH : IsAffineHyperplane H) : Nonempty H :=
  hH.1.to_subtype

/-- The direction of an affine hyperplane in `ℝ^n` has `finrank + 1 = n`. -/
theorem IsAffineHyperplane.finrank_direction {n : ℕ}
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hH : IsAffineHyperplane H) : Module.finrank ℝ H.direction + 1 = n :=
  hH.2

/-- The orthogonal complement of an affine hyperplane's direction is one-dimensional. -/
theorem IsAffineHyperplane.finrank_orthogonal {n : ℕ}
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hH : IsAffineHyperplane H) : Module.finrank ℝ H.directionᗮ = 1 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal H.direction
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    simp [finrank_euclideanSpace]
  have := hH.2
  omega

/-- An affine hyperplane contained in another affine hyperplane is equal to it. -/
theorem IsAffineHyperplane.eq_of_le {n : ℕ}
    {H₁ H₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsAffineHyperplane H₁) (h₂ : IsAffineHyperplane H₂)
    (hle : H₁ ≤ H₂) : H₁ = H₂ := by
  have hdir_eq : H₁.direction = H₂.direction := by
    apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
    have := h₁.2
    have := h₂.2
    omega
  rcases h₁.1 with ⟨p, hp₁⟩
  ext x
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp₁,
    ← AffineSubspace.vsub_right_mem_direction_iff_mem (hle hp₁), hdir_eq]

/-- Every affine hyperplane admits a unit normal vector `u` spanning `H.directionᗮ` and cutting
out `H` via `⟪u, v - p⟫_ℝ = 0` for any basepoint `p ∈ H`. -/
theorem IsAffineHyperplane.exists_unitNormal {n : ℕ}
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hH : IsAffineHyperplane H) :
    ∃ u : EuclideanSpace ℝ (Fin n),
      ‖u‖ = 1 ∧ Submodule.span ℝ {u} = H.directionᗮ ∧
      ∀ p ∈ H, ∀ v, v ∈ H ↔ ⟪u, v - p⟫_ℝ = 0 := by
  have horth : Module.finrank ℝ H.directionᗮ = 1 := hH.finrank_orthogonal
  obtain ⟨w, hw_ne⟩ :=
    Module.finrank_pos_iff_exists_ne_zero.mp (by rw [horth]; exact Nat.one_pos)
  have hw_val_ne : (w : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h0 ↦ hw_ne (Subtype.ext h0)
  have hnorm_ne : ‖(w : EuclideanSpace ℝ (Fin n))‖ ≠ 0 := norm_ne_zero_iff.mpr hw_val_ne
  set u : EuclideanSpace ℝ (Fin n) :=
    ‖(w : EuclideanSpace ℝ (Fin n))‖⁻¹ • (w : EuclideanSpace ℝ (Fin n))
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_ne]
  have hu_mem : u ∈ H.directionᗮ := H.directionᗮ.smul_mem _ w.2
  have hu_ne : u ≠ 0 := smul_ne_zero (inv_ne_zero hnorm_ne) hw_val_ne
  have hspan : Submodule.span ℝ {u} = H.directionᗮ := by
    apply Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem))
    rw [finrank_span_singleton hu_ne, horth]
  refine ⟨u, hu_norm, hspan, fun p hp v ↦ ?_⟩
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp, vsub_eq_sub,
    ← H.direction.orthogonal_orthogonal, ← hspan,
    Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]

/-- Two affine hyperplanes are parallel if and only if they have the same direction. -/
theorem IsAffineHyperplane.parallel_iff_direction_eq {n : ℕ}
    {H₁ H₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsAffineHyperplane H₁) (h₂ : IsAffineHyperplane H₂) :
    H₁ ∥ H₂ ↔ H₁.direction = H₂.direction := by
  have hne₁ : H₁ ≠ ⊥ := fun h ↦ by rcases h₁.1 with ⟨p, hp⟩; rw [h] at hp; exact hp
  have hne₂ : H₂ ≠ ⊥ := fun h ↦ by rcases h₂.1 with ⟨p, hp⟩; rw [h] at hp; exact hp
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
  simp [hne₁, hne₂]

/-- Two affine hyperplanes are parallel if and only if their normal lines coincide. -/
theorem IsAffineHyperplane.parallel_iff_orthogonal_eq {n : ℕ}
    {H₁ H₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsAffineHyperplane H₁) (h₂ : IsAffineHyperplane H₂) :
    H₁ ∥ H₂ ↔ H₁.directionᗮ = H₂.directionᗮ := by
  rw [h₁.parallel_iff_direction_eq h₂]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  rw [← H₁.direction.orthogonal_orthogonal, ← H₂.direction.orthogonal_orthogonal, h]

/-- Two non-parallel affine hyperplanes in `ℝ^n` have nonempty intersection of codimension `2`. -/
theorem IsAffineHyperplane.inter_codim_two_of_not_parallel {n : ℕ}
    {H₁ H₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsAffineHyperplane H₁) (h₂ : IsAffineHyperplane H₂)
    (hnp : ¬ H₁ ∥ H₂) :
    ((H₁ ⊓ H₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
      Module.finrank ℝ (H₁ ⊓ H₂).direction + 2 = n := by
  have hdir_ne : H₁.direction ≠ H₂.direction :=
    mt (h₁.parallel_iff_direction_eq h₂).mpr hnp
  have hlt : H₁.direction < H₁.direction ⊔ H₂.direction := by
    refine lt_of_le_of_ne le_sup_left fun heq ↦ hdir_ne (symm ?_)
    apply Submodule.eq_of_le_of_finrank_eq (heq ▸ le_sup_right)
    have := h₁.2
    have := h₂.2
    omega
  have hdim_space : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    simp [finrank_euclideanSpace]
  have hfin_lt := Submodule.finrank_lt_finrank_of_lt hlt
  have hsup_le : Module.finrank ℝ ↥(H₁.direction ⊔ H₂.direction) ≤ n := by
    simpa [hdim_space] using Submodule.finrank_le (H₁.direction ⊔ H₂.direction)
  have hsup_fin : Module.finrank ℝ ↥(H₁.direction ⊔ H₂.direction) = n := by
    have := h₁.2
    omega
  have hsup_top : H₁.direction ⊔ H₂.direction = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hsup_fin.trans hdim_space.symm)
  rcases h₁.1 with ⟨p₁, hp₁⟩
  rcases h₂.1 with ⟨p₂, hp₂⟩
  have hmem_sup : p₂ - p₁ ∈ H₁.direction ⊔ H₂.direction := by rw [hsup_top]; trivial
  obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ := Submodule.mem_sup.mp hmem_sup
  have hq₁ : p₁ + w₁ ∈ H₁ := by
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp₁, vsub_eq_sub, add_sub_cancel_left]
    exact hw₁
  have hq₂ : p₁ + w₁ ∈ H₂ := by
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp₂, vsub_eq_sub]
    have heq : p₁ + w₁ - p₂ = -w₂ := by
      calc p₁ + w₁ - p₂ = w₁ - (p₂ - p₁) := by abel
        _ = w₁ - (w₁ + w₂) := by rw [← hsum]
        _ = -w₂ := by abel
    rw [heq]
    exact H₂.direction.neg_mem hw₂
  refine ⟨⟨p₁ + w₁, hq₁, hq₂⟩, ?_⟩
  rw [AffineSubspace.direction_inf_of_mem hq₁ hq₂]
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq H₁.direction H₂.direction
  have := h₁.2
  have := h₂.2
  omega

/-! ### Reflections across affine hyperplanes -/

/-- Reflection of `v` across the affine subspace `H`, defaulting to `v` when `H` is empty.
On nonempty affine subspaces this coincides with `EuclideanGeometry.reflection H v`. -/
noncomputable def hyperplaneRefl {n : ℕ}
    (H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  @dite _ (Nonempty H) (Classical.propDecidable _)
    (fun _ ↦ EuclideanGeometry.reflection H v) (fun _ ↦ v)

/-- Unapplied defining equation for `hyperplaneRefl`. -/
theorem hyperplaneRefl_def {n : ℕ} :
    @hyperplaneRefl n =
      fun (H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)) ↦
        @dite _ (Nonempty H) (Classical.propDecidable _)
          (fun _ ↦ EuclideanGeometry.reflection H v) (fun _ ↦ v) := by rfl

/-- On any nonempty affine subspace, `hyperplaneRefl` equals `EuclideanGeometry.reflection`. -/
@[simp, grind =]
theorem hyperplaneRefl_eq_reflection {n : ℕ}
    (H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [hH : Nonempty H]
    (v : EuclideanSpace ℝ (Fin n)) :
    hyperplaneRefl H v = EuclideanGeometry.reflection H v := by
  simp [hyperplaneRefl, hH]

/-- A point is fixed by `hyperplaneRefl H` if and only if it belongs to `H`. -/
theorem hyperplaneRefl_eq_self_iff {n : ℕ}
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hH : IsAffineHyperplane H) (v : EuclideanSpace ℝ (Fin n)) :
    hyperplaneRefl H v = v ↔ v ∈ H := by
  have : Nonempty H := hH.nonempty
  rw [hyperplaneRefl_eq_reflection, EuclideanGeometry.reflection_eq_self_iff]

/-- Reflection across an affine hyperplane is an involution. -/
theorem hyperplaneRefl_involutive {n : ℕ}
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hH : IsAffineHyperplane H) (v : EuclideanSpace ℝ (Fin n)) :
    hyperplaneRefl H (hyperplaneRefl H v) = v := by
  have : Nonempty H := hH.nonempty
  simp

/-- Explicit formula for `hyperplaneRefl H v` in terms of a unit normal `u ∈ H.directionᗮ` and a
basepoint `p ∈ H`. -/
theorem hyperplaneRefl_formula {n : ℕ}
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hH : IsAffineHyperplane H) {u p : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hu_mem : u ∈ H.directionᗮ) (hp : p ∈ H)
    (v : EuclideanSpace ℝ (Fin n)) :
    hyperplaneRefl H v = v - (2 * ⟪u, v - p⟫_ℝ) • u := by
  have : Nonempty H := hH.nonempty
  rw [hyperplaneRefl_eq_reflection, EuclideanGeometry.reflection_apply_of_mem H v hp]
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  have hspan : Submodule.span ℝ {u} = H.directionᗮ := by
    apply Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem))
    rw [finrank_span_singleton hu_ne, hH.finrank_orthogonal]
  set w : EuclideanSpace ℝ (Fin n) := v - p
  have hpar : w - ⟪u, w⟫_ℝ • u ∈ H.direction := by
    rw [← H.direction.orthogonal_orthogonal, ← hspan,
      Submodule.mem_orthogonal_singleton_iff_inner_right,
      inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]
    simp
  have hperp : ⟪u, w⟫_ℝ • u ∈ H.directionᗮ := H.directionᗮ.smul_mem _ hu_mem
  have hrefl_w : H.direction.reflection w = w - (2 * ⟪u, w⟫_ℝ) • u := by
    have hdecomp : w = (w - ⟪u, w⟫_ℝ • u) + ⟪u, w⟫_ℝ • u := by abel
    conv_lhs => rw [hdecomp]
    rw [map_add, Submodule.reflection_mem_subspace_eq_self hpar,
      Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hperp, mul_smul, two_smul]
    abel
  rw [vsub_eq_sub, vadd_eq_add, hrefl_w]
  dsimp only [w]
  abel

/-- The displacement `hyperplaneRefl H v - v` is orthogonal to `H.direction`. -/
theorem hyperplaneRefl_sub_mem_orthogonal {n : ℕ}
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hH : IsAffineHyperplane H) (v : EuclideanSpace ℝ (Fin n)) :
    hyperplaneRefl H v - v ∈ H.directionᗮ := by
  obtain ⟨u, hu, hspan, _⟩ := hH.exists_unitNormal
  rcases hH.1 with ⟨p, hp⟩
  have hu_mem : u ∈ H.directionᗮ := hspan ▸ Submodule.subset_span (Set.mem_singleton u)
  rw [hyperplaneRefl_formula hH hu hu_mem hp v]
  have heq : v - (2 * ⟪u, v - p⟫_ℝ) • u - v = -(2 * ⟪u, v - p⟫_ℝ) • u := by
    rw [neg_smul]; abel
  rw [heq]
  exact H.directionᗮ.smul_mem _ hu_mem

/-- Two affine hyperplanes sending a point `v` to the same point `w ≠ v` must be equal, as both
coincide with the perpendicular bisector of `v` and `w`. -/
theorem eq_of_hyperplaneRefl_eq_of_ne {n : ℕ}
    {H₁ H₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsAffineHyperplane H₁) (h₂ : IsAffineHyperplane H₂)
    {v : EuclideanSpace ℝ (Fin n)}
    (heq : hyperplaneRefl H₁ v = hyperplaneRefl H₂ v)
    (hne : hyperplaneRefl H₁ v ≠ v) : H₁ = H₂ := by
  have : Nonempty H₁ := h₁.nonempty
  have : Nonempty H₂ := h₂.nonempty
  set w : EuclideanSpace ℝ (Fin n) := hyperplaneRefl H₁ v
  have hw₁ : EuclideanGeometry.reflection H₁ v = w := by simp [w]
  have hw₂ : EuclideanGeometry.reflection H₂ v = w := by
    rw [← hyperplaneRefl_eq_reflection H₂ v, ← heq]
  have hle₁ : H₁ ≤ AffineSubspace.perpBisector v w :=
    hw₁ ▸ EuclideanGeometry.le_perpBisector_self_reflection H₁ v
  have hle₂ : H₂ ≤ AffineSubspace.perpBisector v w :=
    hw₂ ▸ EuclideanGeometry.le_perpBisector_self_reflection H₂ v
  have hpb : IsAffineHyperplane (AffineSubspace.perpBisector v w) := by
    refine ⟨AffineSubspace.perpBisector_nonempty, ?_⟩
    rw [AffineSubspace.direction_perpBisector]
    have hspan_one : Module.finrank ℝ (ℝ ∙ (w -ᵥ v)) = 1 :=
      finrank_span_singleton (vsub_ne_zero.mpr hne)
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (w -ᵥ v))
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
      simp [finrank_euclideanSpace]
    omega
  exact (h₁.eq_of_le hpb hle₁).trans (h₂.eq_of_le hpb hle₂).symm

/-- Polynomial expressing the inner product `⟪u, v - p⟫_ℝ` in the coordinates of `v`. -/
private noncomputable def innerPoly {n : ℕ}
    (u p : EuclideanSpace ℝ (Fin n)) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, MvPolynomial.C (u i) * (MvPolynomial.X i - MvPolynomial.C (p i))

private lemma eval_innerPoly {n : ℕ}
    (u p v : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval v.ofLp (innerPoly u p) = ⟪u, v - p⟫_ℝ := by
  simp only [innerPoly, map_sum, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
  ring

/-- Polynomial expressing the `k`-th coordinate of `v - (2 * ⟪u, v - p⟫_ℝ) • u`. -/
private noncomputable def reflCoordPoly {n : ℕ}
    (u p : EuclideanSpace ℝ (Fin n)) (k : Fin n) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.X k - MvPolynomial.C (2 * u k) * innerPoly u p

private lemma eval_reflCoordPoly {n : ℕ}
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hH : IsAffineHyperplane H) {u p : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hu_mem : u ∈ H.directionᗮ) (hp : p ∈ H)
    (k : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval v.ofLp (reflCoordPoly u p k) = (hyperplaneRefl H v) k := by
  rw [reflCoordPoly, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
    eval_innerPoly, hyperplaneRefl_formula hH hu hu_mem hp v]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  change v k - 2 * u k * ⟪u, v - p⟫_ℝ = v k - 2 * ⟪u, v - p⟫_ℝ * u k
  ring

/-- The squared distance `‖hyperplaneRefl H₁ v - hyperplaneRefl H₂ v‖^2` is a polynomial
function of the coordinates of `v`. -/
theorem exists_mvPolynomial_sqDist_hyperplaneRefl {n : ℕ}
    {H₁ H₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsAffineHyperplane H₁) (h₂ : IsAffineHyperplane H₂) :
    ∃ p : MvPolynomial (Fin n) ℝ, ∀ v : EuclideanSpace ℝ (Fin n),
      MvPolynomial.eval v.ofLp p = ‖hyperplaneRefl H₁ v - hyperplaneRefl H₂ v‖ ^ 2 := by
  obtain ⟨u₁, hu₁, hspan₁, _⟩ := h₁.exists_unitNormal
  obtain ⟨u₂, hu₂, hspan₂, _⟩ := h₂.exists_unitNormal
  rcases h₁.1 with ⟨p₁, hp₁⟩
  rcases h₂.1 with ⟨p₂, hp₂⟩
  have hu₁_mem : u₁ ∈ H₁.directionᗮ := hspan₁ ▸ Submodule.subset_span (Set.mem_singleton u₁)
  have hu₂_mem : u₂ ∈ H₂.directionᗮ := hspan₂ ▸ Submodule.subset_span (Set.mem_singleton u₂)
  refine ⟨∑ k : Fin n, (reflCoordPoly u₁ p₁ k - reflCoordPoly u₂ p₂ k) ^ 2, fun v ↦ ?_⟩
  rw [map_sum, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_pow, map_sub, eval_reflCoordPoly h₁ hu₁ hu₁_mem hp₁,
    eval_reflCoordPoly h₂ hu₂ hu₂_mem hp₂, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

/-- The squared distance `‖hyperplaneRefl H v - v‖^2` is a polynomial function of the
coordinates of `v`. -/
theorem exists_mvPolynomial_sqDist_hyperplaneRefl_self {n : ℕ}
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hH : IsAffineHyperplane H) :
    ∃ p : MvPolynomial (Fin n) ℝ, ∀ v : EuclideanSpace ℝ (Fin n),
      MvPolynomial.eval v.ofLp p = ‖hyperplaneRefl H v - v‖ ^ 2 := by
  obtain ⟨u, hu, hspan, _⟩ := hH.exists_unitNormal
  rcases hH.1 with ⟨q, hq⟩
  have hu_mem : u ∈ H.directionᗮ := hspan ▸ Submodule.subset_span (Set.mem_singleton u)
  refine ⟨∑ k : Fin n, (reflCoordPoly u q k - MvPolynomial.X k) ^ 2, fun v ↦ ?_⟩
  rw [map_sum, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_pow, map_sub, eval_reflCoordPoly hH hu hu_mem hq, MvPolynomial.eval_X,
    PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

/-! ### Codimension-2 non-concurrency and source distance rigidity -/

/-- No three distinct hyperplanes in `ℋ` meet in an affine subspace of codimension `2`. -/
def NoThreeMeetCodimTwo {n : ℕ}
    (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))) : Prop :=
  ∀ H₁ ∈ ℋ, ∀ H₂ ∈ ℋ, ∀ H₃ ∈ ℋ,
    H₁ ≠ H₂ → H₁ ≠ H₃ → H₂ ≠ H₃ →
    ((H₁ ⊓ H₂ ⊓ H₃ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))).Nonempty →
    Module.finrank ℝ (H₁ ⊓ H₂ ⊓ H₃).direction + 2 ≠ n

/-- Unapplied defining equation for `NoThreeMeetCodimTwo`. -/
theorem noThreeMeetCodimTwo_def {n : ℕ} :
    @NoThreeMeetCodimTwo n =
      fun (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))) ↦
        ∀ H₁ ∈ ℋ, ∀ H₂ ∈ ℋ, ∀ H₃ ∈ ℋ,
          H₁ ≠ H₂ → H₁ ≠ H₃ → H₂ ≠ H₃ →
          ((H₁ ⊓ H₂ ⊓ H₃ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) :
            Set (EuclideanSpace ℝ (Fin n))).Nonempty →
          Module.finrank ℝ (H₁ ⊓ H₂ ⊓ H₃).direction + 2 ≠ n := by rfl

/-- Characterization of `NoThreeMeetCodimTwo`. -/
@[simp, grind =]
theorem noThreeMeetCodimTwo_iff {n : ℕ}
    (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))) :
    NoThreeMeetCodimTwo ℋ ↔
      ∀ H₁ ∈ ℋ, ∀ H₂ ∈ ℋ, ∀ H₃ ∈ ℋ,
        H₁ ≠ H₂ → H₁ ≠ H₃ → H₂ ≠ H₃ →
        ((H₁ ⊓ H₂ ⊓ H₃ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))).Nonempty →
        Module.finrank ℝ (H₁ ⊓ H₂ ⊓ H₃).direction + 2 ≠ n := by rfl

/-- Distance rigidity for a set of sound sources `S ⊆ ℝ^3`: every non-coplanar quadruple in `S`
is uniquely determined by its six pairwise Euclidean distances. -/
def SourceDistanceRigidity (S : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ s s' : Fin 4 → EuclideanSpace ℝ (Fin 3),
    (∀ i, s i ∈ S) → (∀ i, s' i ∈ S) →
    affineSpan ℝ (Set.range s) = ⊤ →
    (∀ i j : Fin 4, i < j → ‖s i - s j‖ = ‖s' i - s' j‖) →
    ∀ i, s i = s' i

/-- Unapplied defining equation for `SourceDistanceRigidity`. -/
theorem sourceDistanceRigidity_def :
    SourceDistanceRigidity = fun S ↦
      ∀ s s' : Fin 4 → EuclideanSpace ℝ (Fin 3),
        (∀ i, s i ∈ S) → (∀ i, s' i ∈ S) →
        affineSpan ℝ (Set.range s) = ⊤ →
        (∀ i j : Fin 4, i < j → ‖s i - s j‖ = ‖s' i - s' j‖) →
        ∀ i, s i = s' i := by rfl

/-- Characterization of `SourceDistanceRigidity`. -/
@[simp, grind =]
theorem sourceDistanceRigidity_iff (S : Set (EuclideanSpace ℝ (Fin 3))) :
    SourceDistanceRigidity S ↔
      ∀ s s' : Fin 4 → EuclideanSpace ℝ (Fin 3),
        (∀ i, s i ∈ S) → (∀ i, s' i ∈ S) →
        affineSpan ℝ (Set.range s) = ⊤ →
        (∀ i j : Fin 4, i < j → ‖s i - s j‖ = ‖s' i - s' j‖) →
        ∀ i, s i = s' i := by rfl

/-! ### Reflection-distance rigidity lemma -/

/-- Part (b) of the symmetry-breaking lemma: if `‖ref_{H₁}(v) - ref_{H₂}(v)‖` agrees with
`‖ref_{H'₁}(v) - ref_{H'₂}(v)‖` for all `v ∈ ℝ^n`, then either `H₁ ⊓ H₂ = H'₁ ⊓ H'₂` or
`H₁ = H₂ ∧ H'₁ = H'₂`. -/
theorem symmetries_lemma_b {n : ℕ}
    {H₁ H₂ H'₁ H'₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsAffineHyperplane H₁) (h₂ : IsAffineHyperplane H₂)
    (h'₁ : IsAffineHyperplane H'₁) (h'₂ : IsAffineHyperplane H'₂)
    (heq : ∀ v : EuclideanSpace ℝ (Fin n),
      ‖hyperplaneRefl H₁ v - hyperplaneRefl H₂ v‖ =
        ‖hyperplaneRefl H'₁ v - hyperplaneRefl H'₂ v‖) :
    H₁ ⊓ H₂ = H'₁ ⊓ H'₂ ∨ (H₁ = H₂ ∧ H'₁ = H'₂) := by
  have hle_of_ne :
      ∀ {A₁ A₂ B₁ B₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))},
        IsAffineHyperplane A₁ → IsAffineHyperplane A₂ →
        IsAffineHyperplane B₁ → IsAffineHyperplane B₂ →
        (∀ v, ‖hyperplaneRefl A₁ v - hyperplaneRefl A₂ v‖ =
          ‖hyperplaneRefl B₁ v - hyperplaneRefl B₂ v‖) →
        B₁ ≠ B₂ → A₁ ⊓ A₂ ≤ B₁ ⊓ B₂ := by
    intro A₁ A₂ B₁ B₂ hA₁ hA₂ hB₁ hB₂ hAB hBne v hv
    have hv₁ := (hyperplaneRefl_eq_self_iff hA₁ v).mpr hv.1
    have hv₂ := (hyperplaneRefl_eq_self_iff hA₂ v).mpr hv.2
    have hBeq : hyperplaneRefl B₁ v = hyperplaneRefl B₂ v :=
      sub_eq_zero.mp (norm_eq_zero.mp (by rw [← hAB v, hv₁, hv₂, sub_self, norm_zero]))
    by_cases hfix : hyperplaneRefl B₁ v = v
    · exact ⟨(hyperplaneRefl_eq_self_iff hB₁ v).mp hfix,
        (hyperplaneRefl_eq_self_iff hB₂ v).mp (hBeq.symm.trans hfix)⟩
    · exact False.elim (hBne (eq_of_hyperplaneRefl_eq_of_ne hB₁ hB₂ hBeq hfix))
  have hEq_of_eq :
      ∀ {A₁ A₂ B₁ B₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))},
        IsAffineHyperplane B₁ → IsAffineHyperplane B₂ →
        (∀ v, ‖hyperplaneRefl A₁ v - hyperplaneRefl A₂ v‖ =
          ‖hyperplaneRefl B₁ v - hyperplaneRefl B₂ v‖) →
        A₁ = A₂ → B₁ = B₂ := by
    intro A₁ A₂ B₁ B₂ hB₁ hB₂ hAB hAeq
    subst hAeq
    refine hB₁.eq_of_le hB₂ fun v hv₁ ↦ ?_
    have hBeq : hyperplaneRefl B₁ v = hyperplaneRefl B₂ v :=
      sub_eq_zero.mp (norm_eq_zero.mp (by rw [← hAB v, sub_self, norm_zero]))
    exact (hyperplaneRefl_eq_self_iff hB₂ v).mp
      (hBeq.symm.trans ((hyperplaneRefl_eq_self_iff hB₁ v).mpr hv₁))
  by_cases h12 : H₁ = H₂
  · exact Or.inr ⟨h12, hEq_of_eq h'₁ h'₂ heq h12⟩
  · have h'12 : H'₁ ≠ H'₂ := fun h ↦ h12 (hEq_of_eq h₁ h₂ (fun v ↦ (heq v).symm) h)
    exact Or.inl (le_antisymm
      (hle_of_ne h₁ h₂ h'₁ h'₂ heq h'12)
      (hle_of_ne h'₁ h'₂ h₁ h₂ (fun v ↦ (heq v).symm) h12))

/-- Part (c) of the symmetry-breaking lemma: under `NoThreeMeetCodimTwo ℋ`, identically equal
pairwise reflection distances force either `{H₁, H₂} = {H'₁, H'₂}` or both pairs to be
parallel. -/
theorem symmetries_lemma_c {n : ℕ}
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))}
    (hℋ : ∀ H ∈ ℋ, IsAffineHyperplane H) (hno3 : NoThreeMeetCodimTwo ℋ)
    {H₁ H₂ H'₁ H'₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (h₁ : H₁ ∈ ℋ) (h₂ : H₂ ∈ ℋ) (h'₁ : H'₁ ∈ ℋ) (h'₂ : H'₂ ∈ ℋ)
    (heq : ∀ v : EuclideanSpace ℝ (Fin n),
      ‖hyperplaneRefl H₁ v - hyperplaneRefl H₂ v‖ =
        ‖hyperplaneRefl H'₁ v - hyperplaneRefl H'₂ v‖) :
    ({H₁, H₂} : Set _) = {H'₁, H'₂} ∨ (H₁ ∥ H₂ ∧ H'₁ ∥ H'₂) := by
  have hH₁ := hℋ H₁ h₁
  have hH₂ := hℋ H₂ h₂
  have hH'₁ := hℋ H'₁ h'₁
  have hH'₂ := hℋ H'₂ h'₂
  by_cases hpar : H₁ ∥ H₂
  · refine Or.inr ⟨hpar, ?_⟩
    by_contra hnp'
    have h'ne : H'₁ ≠ H'₂ := fun h ↦ hnp' (h ▸ AffineSubspace.Parallel.refl H'₁)
    obtain ⟨⟨p, hp⟩, hdim'⟩ := hH'₁.inter_codim_two_of_not_parallel hH'₂ hnp'
    have hinter : H₁ ⊓ H₂ = H'₁ ⊓ H'₂ :=
      (symmetries_lemma_b hH₁ hH₂ hH'₁ hH'₂ heq).resolve_right (fun h ↦ h'ne h.2)
    rw [← hinter] at hp
    have hdir_eq : H₁.direction = H₂.direction := (hH₁.parallel_iff_direction_eq hH₂).mp hpar
    have h12 : H₁ = H₂ := by
      ext x
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp.1,
        ← AffineSubspace.vsub_right_mem_direction_iff_mem hp.2, hdir_eq]
    rw [← hinter, h12, inf_idem] at hdim'
    have := hH₂.2
    omega
  · left
    have h12 : H₁ ≠ H₂ := fun h ↦ hpar (h ▸ AffineSubspace.Parallel.refl H₁)
    obtain ⟨hne, hdim⟩ := hH₁.inter_codim_two_of_not_parallel hH₂ hpar
    have hinter : H₁ ⊓ H₂ = H'₁ ⊓ H'₂ :=
      (symmetries_lemma_b hH₁ hH₂ hH'₁ hH'₂ heq).resolve_right (fun h ↦ h12 h.1)
    have hmem_pair : ∀ {K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))},
        K ∈ ℋ → H₁ ⊓ H₂ ≤ K → K = H₁ ∨ K = H₂ := by
      intro K hK hle
      by_contra hnot
      push Not at hnot
      have hinf_eq : H₁ ⊓ H₂ ⊓ K = H₁ ⊓ H₂ := inf_eq_left.mpr hle
      exact hno3 H₁ h₁ H₂ h₂ K hK h12 hnot.1.symm hnot.2.symm
        (by rw [hinf_eq]; exact hne) (by rw [hinf_eq]; exact hdim)
    have h'₁_mem := hmem_pair h'₁ (hinter ▸ inf_le_left)
    have h'₂_mem := hmem_pair h'₂ (hinter ▸ inf_le_right)
    have h'12 : H'₁ ≠ H'₂ := by
      intro h
      rw [h, inf_idem] at hinter
      rw [hinter] at hdim
      have := hH'₂.2
      omega
    rcases h'₁_mem with rfl | rfl <;> rcases h'₂_mem with rfl | rfl
    · exact False.elim (h'12 rfl)
    · rfl
    · exact Set.pair_comm _ _
    · exact False.elim (h'12 rfl)

/-- Part (a) of the symmetry-breaking lemma: for any three affine hyperplanes `H₁, H₂, H₃`, the
distance functions `‖ref_{H₁}(v) - ref_{H₃}(v)‖` and `‖ref_{H₂}(v) - v‖` cannot coincide for
every `v ∈ ℝ^n`. -/
theorem symmetries_lemma_a {n : ℕ}
    {H₁ H₂ H₃ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsAffineHyperplane H₁) (h₂ : IsAffineHyperplane H₂)
    (h₃ : IsAffineHyperplane H₃) :
    ∃ v : EuclideanSpace ℝ (Fin n),
      ‖hyperplaneRefl H₁ v - hyperplaneRefl H₃ v‖ ≠ ‖hyperplaneRefl H₂ v - v‖ := by
  by_contra hall
  push Not at hall
  have h13 : H₁ ≠ H₃ := by
    intro h13
    have hne_top : H₂ ≠ ⊤ := by
      intro htop
      have hdim_dir : Module.finrank ℝ H₂.direction = n := by
        rw [htop, AffineSubspace.direction_top]
        simp [finrank_euclideanSpace]
      have := h₂.2
      omega
    have hex : ∃ v : EuclideanSpace ℝ (Fin n), v ∉ H₂ := by
      by_contra h
      push Not at h
      exact hne_top (by ext x; simp [h x])
    rcases hex with ⟨v', hv'⟩
    have hrefl_ne : hyperplaneRefl H₂ v' ≠ v' :=
      mt (hyperplaneRefl_eq_self_iff h₂ v').mp hv'
    have hzero : ‖hyperplaneRefl H₂ v' - v'‖ = 0 := by
      rw [← hall v', h13, sub_self, norm_zero]
    exact hrefl_ne (sub_eq_zero.mp (norm_eq_zero.mp hzero))
  have hle : H₂ ≤ H₁ ⊓ H₃ := by
    intro v hv₂
    have hfix₂ := (hyperplaneRefl_eq_self_iff h₂ v).mpr hv₂
    have h13_eq : hyperplaneRefl H₁ v = hyperplaneRefl H₃ v :=
      sub_eq_zero.mp (norm_eq_zero.mp (by rw [hall v, hfix₂, sub_self, norm_zero]))
    by_cases hfix₁ : hyperplaneRefl H₁ v = v
    · exact ⟨(hyperplaneRefl_eq_self_iff h₁ v).mp hfix₁,
        (hyperplaneRefl_eq_self_iff h₃ v).mp (h13_eq.symm.trans hfix₁)⟩
    · exact False.elim (h13 (eq_of_hyperplaneRefl_eq_of_ne h₁ h₃ h13_eq hfix₁))
  exact h13 ((h₂.eq_of_le h₁ (hle.trans inf_le_left)).symm.trans
    (h₂.eq_of_le h₃ (hle.trans inf_le_right)))

/-! ### Auxiliary lemmas for the polynomial constructions -/

/-- Dimension bound for the join of two submodules of `EuclideanSpace ℝ (Fin n)`. -/
private lemma finrank_sup_le_add {n : ℕ}
    (A B : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Module.finrank ℝ ↥(A ⊔ B) ≤ Module.finrank ℝ A + Module.finrank ℝ B := by
  have := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

/-- Finite product of nonzero polynomials avoids every factor's zero locus simultaneously. -/
private lemma exists_prod_poly {n : ℕ} {α : Type*} (s : Finset α)
    (P : α → EuclideanSpace ℝ (Fin n) → ℝ)
    (hP : ∀ x ∈ s, ∃ p : MvPolynomial (Fin n) ℝ, p ≠ 0 ∧
      ∀ v : EuclideanSpace ℝ (Fin n), MvPolynomial.eval v.ofLp p = P x v) :
    ∃ f : MvPolynomial (Fin n) ℝ, f ≠ 0 ∧
      ∀ v : EuclideanSpace ℝ (Fin n), MvPolynomial.eval v.ofLp f ≠ 0 →
        ∀ x ∈ s, P x v ≠ 0 := by
  classical
  let poly : α → MvPolynomial (Fin n) ℝ := fun x ↦
    if hx : x ∈ s then (hP x hx).choose else 1
  refine ⟨∏ x ∈ s, poly x, ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro x hx
    simp only [poly, hx, ↓reduceDIte]
    exact (hP x hx).choose_spec.1
  · intro v hfv x hx
    rw [map_prod, Finset.prod_ne_zero_iff] at hfv
    have hne := hfv x hx
    simp only [poly, hx, ↓reduceDIte] at hne
    rwa [(hP x hx).choose_spec.2 v] at hne

/-- Part 1 polynomial shared by `symmetries_three_dim` and `symmetries_two_dim`: avoids all loci
where `‖ref_{H₁}(v) - v‖ = ‖ref_{H₂}(v) - v‖` (`H₁ ≠ H₂`) or
`‖ref_{H₂}(v) - v‖ = ‖ref_{H₁}(v) - ref_{H₃}(v)‖`. -/
private lemma exists_poly_part1 {n : ℕ}
    (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))))
    (hℋ : ∀ H ∈ ℋ, IsAffineHyperplane H) :
    ∃ f : MvPolynomial (Fin n) ℝ, f ≠ 0 ∧
      ∀ v : EuclideanSpace ℝ (Fin n), MvPolynomial.eval v.ofLp f ≠ 0 →
        ∀ H₁ ∈ ℋ, ∀ H₂ ∈ ℋ, ∀ H₃ ∈ ℋ,
          (H₁ ≠ H₂ → ‖hyperplaneRefl H₁ v - v‖ ≠ ‖hyperplaneRefl H₂ v - v‖) ∧
          ‖hyperplaneRefl H₂ v - v‖ ≠ ‖hyperplaneRefl H₁ v - hyperplaneRefl H₃ v‖ := by
  classical
  obtain ⟨f₁, hf₁_ne, hf₁⟩ := exists_prod_poly (ℋ ×ˢ (ℋ ×ˢ ℋ))
    (fun t v ↦ ‖hyperplaneRefl t.1 v - hyperplaneRefl t.2.2 v‖ ^ 2 -
      ‖hyperplaneRefl t.2.1 v - v‖ ^ 2)
    (by
      intro ⟨H₁, H₂, H₃⟩ ht
      simp only [Finset.mem_product] at ht
      obtain ⟨h₁, h₂, h₃⟩ := ht
      obtain ⟨p₁, hp₁⟩ := exists_mvPolynomial_sqDist_hyperplaneRefl (hℋ H₁ h₁) (hℋ H₃ h₃)
      obtain ⟨p₂, hp₂⟩ := exists_mvPolynomial_sqDist_hyperplaneRefl_self (hℋ H₂ h₂)
      refine ⟨p₁ - p₂, ?_, fun v ↦ by rw [map_sub, hp₁, hp₂]⟩
      intro h0
      obtain ⟨v, hv⟩ := symmetries_lemma_a (hℋ H₁ h₁) (hℋ H₂ h₂) (hℋ H₃ h₃)
      have hev : MvPolynomial.eval v.ofLp (p₁ - p₂) = 0 := by rw [h0, map_zero]
      rw [map_sub, hp₁, hp₂, sub_eq_zero] at hev
      exact hv ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hev))
  obtain ⟨f₂, hf₂_ne, hf₂⟩ := exists_prod_poly ((ℋ ×ˢ ℋ).filter (fun p ↦ p.1 ≠ p.2))
    (fun t v ↦ ‖hyperplaneRefl t.1 v - v‖ ^ 2 - ‖hyperplaneRefl t.2 v - v‖ ^ 2)
    (by
      intro ⟨H₁, H₂⟩ ht
      simp only [Finset.mem_filter, Finset.mem_product] at ht
      obtain ⟨⟨h₁, h₂⟩, hne⟩ := ht
      obtain ⟨p₁, hp₁⟩ := exists_mvPolynomial_sqDist_hyperplaneRefl_self (hℋ H₁ h₁)
      obtain ⟨p₂, hp₂⟩ := exists_mvPolynomial_sqDist_hyperplaneRefl_self (hℋ H₂ h₂)
      refine ⟨p₁ - p₂, ?_, fun v ↦ by rw [map_sub, hp₁, hp₂]⟩
      intro h0
      have hnotle : ¬ H₁ ≤ H₂ := fun hle ↦ hne ((hℋ H₁ h₁).eq_of_le (hℋ H₂ h₂) hle)
      have hex : ∃ v ∈ H₁, v ∉ H₂ := by
        by_contra h; push Not at h; exact hnotle h
      rcases hex with ⟨v, hv₁, hv₂⟩
      have hev : MvPolynomial.eval v.ofLp (p₁ - p₂) = 0 := by rw [h0, map_zero]
      rw [map_sub, hp₁, hp₂, sub_eq_zero] at hev
      have hfix₁ := (hyperplaneRefl_eq_self_iff (hℋ H₁ h₁) v).mpr hv₁
      have hne₂ := mt (hyperplaneRefl_eq_self_iff (hℋ H₂ h₂) v).mp hv₂
      rw [hfix₁, sub_self, norm_zero, zero_pow two_ne_zero] at hev
      have hnorm₂ : ‖hyperplaneRefl H₂ v - v‖ = 0 := by
        nlinarith [norm_nonneg (hyperplaneRefl H₂ v - v)]
      exact hne₂ (sub_eq_zero.mp (norm_eq_zero.mp hnorm₂)))
  refine ⟨f₁ * f₂, mul_ne_zero hf₁_ne hf₂_ne, fun v hfv H₁ h₁ H₂ h₂ H₃ h₃ ↦ ?_⟩
  rw [map_mul] at hfv
  refine ⟨fun h12 heq ↦ ?_, fun heq ↦ ?_⟩
  · exact hf₂ v (right_ne_zero_of_mul hfv) (H₁, H₂) (by simp [h₁, h₂, h12])
      (by rw [heq, sub_self])
  · exact hf₁ v (left_ne_zero_of_mul hfv) (H₁, H₂, H₃) (by simp [h₁, h₂, h₃])
      (by rw [heq, sub_self])

/-- If three affine hyperplanes have linearly independent normals (their normal lines span a
subspace of dimension `3`), then `H₁` is the affine span of `(H₁ ⊓ H₂) ∪ (H₁ ⊓ H₃)`. -/
private lemma affineSpan_inter_union_eq_of_finrank_three {n : ℕ}
    {H₁ H₂ H₃ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsAffineHyperplane H₁) (h₂ : IsAffineHyperplane H₂)
    (h₃ : IsAffineHyperplane H₃)
    (hdim3 : Module.finrank ℝ ↥(H₁.directionᗮ ⊔ H₂.directionᗮ ⊔ H₃.directionᗮ) = 3) :
    affineSpan ℝ (((H₁ ⊓ H₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) : Set _) ∪
      ((H₁ ⊓ H₃ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) : Set _)) = H₁ := by
  have horth₁ := h₁.finrank_orthogonal
  have horth₂ := h₂.finrank_orthogonal
  have horth₃ := h₃.finrank_orthogonal
  have hnp₁₂ : ¬ H₁ ∥ H₂ := fun hpar ↦ by
    have heq := (h₁.parallel_iff_orthogonal_eq h₂).mp hpar
    have := finrank_sup_le_add H₂.directionᗮ H₃.directionᗮ
    rw [heq, sup_idem] at hdim3
    omega
  have hnp₁₃ : ¬ H₁ ∥ H₃ := fun hpar ↦ by
    have heq := (h₁.parallel_iff_orthogonal_eq h₃).mp hpar
    have hcomm : H₁.directionᗮ ⊔ H₂.directionᗮ ⊔ H₃.directionᗮ =
        H₁.directionᗮ ⊔ H₃.directionᗮ ⊔ H₂.directionᗮ := by ac_rfl
    have := finrank_sup_le_add H₃.directionᗮ H₂.directionᗮ
    rw [hcomm, heq, sup_idem] at hdim3
    omega
  obtain ⟨⟨p₁₂, hp₁₂⟩, hdim₁₂⟩ := h₁.inter_codim_two_of_not_parallel h₂ hnp₁₂
  obtain ⟨⟨p₁₃, hp₁₃⟩, hdim₁₃⟩ := h₁.inter_codim_two_of_not_parallel h₃ hnp₁₃
  have hdir₁₂ : (H₁ ⊓ H₂).direction = H₁.direction ⊓ H₂.direction :=
    AffineSubspace.direction_inf_of_mem_inf hp₁₂
  have hdir₁₃ : (H₁ ⊓ H₃).direction = H₁.direction ⊓ H₃.direction :=
    AffineSubspace.direction_inf_of_mem_inf hp₁₃
  have hdir_ne : (H₁ ⊓ H₂).direction ≠ (H₁ ⊓ H₃).direction := by
    intro hdeq
    have hdim_space : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
      simp [finrank_euclideanSpace]
    have horth_inf : ∀ {A B : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))},
        IsAffineHyperplane A → IsAffineHyperplane B → ¬ A ∥ B →
        Module.finrank ℝ ↥(A.direction ⊓ B.direction) + 2 = n →
        A.directionᗮ ⊔ B.directionᗮ = (A.direction ⊓ B.direction)ᗮ := by
      intro A B hA hB hnpAB hinf_dim
      have hle : A.directionᗮ ⊔ B.directionᗮ ≤ (A.direction ⊓ B.direction)ᗮ :=
        sup_le (Submodule.orthogonal_le inf_le_left) (Submodule.orthogonal_le inf_le_right)
      have hAB_ne : A.directionᗮ ≠ B.directionᗮ :=
        mt (hA.parallel_iff_orthogonal_eq hB).mpr hnpAB
      have hlt : A.directionᗮ < A.directionᗮ ⊔ B.directionᗮ :=
        lt_of_le_of_ne le_sup_left fun heq ↦ hAB_ne (symm <|
          Submodule.eq_of_le_of_finrank_eq (heq ▸ le_sup_right)
            (hB.finrank_orthogonal.trans hA.finrank_orthogonal.symm))
      have hfin_lt := Submodule.finrank_lt_finrank_of_lt hlt
      have hfin_le := finrank_sup_le_add A.directionᗮ B.directionᗮ
      have hsum := Submodule.finrank_add_finrank_orthogonal (A.direction ⊓ B.direction)
      apply Submodule.eq_of_le_of_finrank_eq hle
      have := hA.finrank_orthogonal
      have := hB.finrank_orthogonal
      omega
    have h12_orth := horth_inf h₁ h₂ hnp₁₂ (hdir₁₂ ▸ hdim₁₂)
    have h13_orth := horth_inf h₁ h₃ hnp₁₃ (hdir₁₃ ▸ hdim₁₃)
    have hsup_eq : H₁.directionᗮ ⊔ H₂.directionᗮ = H₁.directionᗮ ⊔ H₃.directionᗮ := by
      rw [h12_orth, h13_orth, ← hdir₁₂, ← hdir₁₃, hdeq]
    have hcollapse : H₁.directionᗮ ⊔ H₂.directionᗮ ⊔ H₃.directionᗮ =
        H₁.directionᗮ ⊔ H₂.directionᗮ := by
      calc H₁.directionᗮ ⊔ H₂.directionᗮ ⊔ H₃.directionᗮ
          = (H₁.directionᗮ ⊔ H₂.directionᗮ) ⊔ (H₁.directionᗮ ⊔ H₃.directionᗮ) := by ac_rfl
        _ = (H₁.directionᗮ ⊔ H₂.directionᗮ) ⊔ (H₁.directionᗮ ⊔ H₂.directionᗮ) := by rw [hsup_eq]
        _ = H₁.directionᗮ ⊔ H₂.directionᗮ := sup_idem _
    have := finrank_sup_le_add H₁.directionᗮ H₂.directionᗮ
    rw [hcollapse] at hdim3
    omega
  set S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
    affineSpan ℝ (((H₁ ⊓ H₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) : Set _) ∪
      ((H₁ ⊓ H₃ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) : Set _))
  have hS_le : S ≤ H₁ := affineSpan_le.mpr fun _ hx ↦ hx.elim And.left And.left
  have h12_le_S : H₁ ⊓ H₂ ≤ S := fun _ hx ↦ subset_affineSpan ℝ _ (Or.inl hx)
  have h13_le_S : H₁ ⊓ H₃ ≤ S := fun _ hx ↦ subset_affineSpan ℝ _ (Or.inr hx)
  have hlt_dir : (H₁ ⊓ H₂).direction < S.direction := by
    refine lt_of_lt_of_le ?_
      (sup_le (AffineSubspace.direction_le h12_le_S) (AffineSubspace.direction_le h13_le_S))
    refine lt_of_le_of_ne le_sup_left fun heq ↦ hdir_ne (symm ?_)
    exact Submodule.eq_of_le_of_finrank_eq (heq ▸ le_sup_right) (by omega)
  have hS_dir_le : S.direction ≤ H₁.direction := AffineSubspace.direction_le hS_le
  have hS_dir_eq : S.direction = H₁.direction := by
    apply Submodule.eq_of_le_of_finrank_eq hS_dir_le
    have := Submodule.finrank_lt_finrank_of_lt hlt_dir
    have := Submodule.finrank_mono hS_dir_le
    have := h₁.2
    omega
  ext x
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (h12_le_S hp₁₂),
    ← AffineSubspace.vsub_right_mem_direction_iff_mem hp₁₂.1, hS_dir_eq]

/-- Three hyperplanes with linearly independent normals are uniquely determined by their
identical pairwise reflection-distance functions. -/
private lemma triple_eq_of_forall_dist_eq {n : ℕ}
    {H₁ H₂ H₃ H'₁ H'₂ H'₃ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsAffineHyperplane H₁) (h₂ : IsAffineHyperplane H₂) (h₃ : IsAffineHyperplane H₃)
    (h'₁ : IsAffineHyperplane H'₁) (h'₂ : IsAffineHyperplane H'₂) (h'₃ : IsAffineHyperplane H'₃)
    (hdim3 : Module.finrank ℝ ↥(H₁.directionᗮ ⊔ H₂.directionᗮ ⊔ H₃.directionᗮ) = 3)
    (heq12 : ∀ v, ‖hyperplaneRefl H₁ v - hyperplaneRefl H₂ v‖ =
      ‖hyperplaneRefl H'₁ v - hyperplaneRefl H'₂ v‖)
    (heq13 : ∀ v, ‖hyperplaneRefl H₁ v - hyperplaneRefl H₃ v‖ =
      ‖hyperplaneRefl H'₁ v - hyperplaneRefl H'₃ v‖)
    (heq23 : ∀ v, ‖hyperplaneRefl H₂ v - hyperplaneRefl H₃ v‖ =
      ‖hyperplaneRefl H'₂ v - hyperplaneRefl H'₃ v‖) :
    H₁ = H'₁ ∧ H₂ = H'₂ ∧ H₃ = H'₃ := by
  have h12 : H₁ ≠ H₂ := fun h ↦ by
    rw [h, sup_idem] at hdim3
    have := finrank_sup_le_add H₂.directionᗮ H₃.directionᗮ
    have := h₂.finrank_orthogonal
    have := h₃.finrank_orthogonal
    omega
  have h13 : H₁ ≠ H₃ := fun h ↦ by
    have hcomm : H₁.directionᗮ ⊔ H₂.directionᗮ ⊔ H₃.directionᗮ =
        H₁.directionᗮ ⊔ H₃.directionᗮ ⊔ H₂.directionᗮ := by ac_rfl
    rw [hcomm, h, sup_idem] at hdim3
    have := finrank_sup_le_add H₃.directionᗮ H₂.directionᗮ
    have := h₂.finrank_orthogonal
    have := h₃.finrank_orthogonal
    omega
  have h23 : H₂ ≠ H₃ := fun h ↦ by
    rw [h, sup_assoc, sup_idem] at hdim3
    have := finrank_sup_le_add H₁.directionᗮ H₃.directionᗮ
    have := h₁.finrank_orthogonal
    have := h₃.finrank_orthogonal
    omega
  have hinter12 : H₁ ⊓ H₂ = H'₁ ⊓ H'₂ :=
    (symmetries_lemma_b h₁ h₂ h'₁ h'₂ heq12).resolve_right (fun h ↦ h12 h.1)
  have hinter13 : H₁ ⊓ H₃ = H'₁ ⊓ H'₃ :=
    (symmetries_lemma_b h₁ h₃ h'₁ h'₃ heq13).resolve_right (fun h ↦ h13 h.1)
  have hinter23 : H₂ ⊓ H₃ = H'₂ ⊓ H'₃ :=
    (symmetries_lemma_b h₂ h₃ h'₂ h'₃ heq23).resolve_right (fun h ↦ h23 h.1)
  have hone : ∀ {A B C A' B' C' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))},
      IsAffineHyperplane A → IsAffineHyperplane B → IsAffineHyperplane C →
      IsAffineHyperplane A' →
      Module.finrank ℝ ↥(A.directionᗮ ⊔ B.directionᗮ ⊔ C.directionᗮ) = 3 →
      A ⊓ B = A' ⊓ B' → A ⊓ C = A' ⊓ C' → A = A' := by
    intro A B C A' B' C' hA hB hC hA' hd hAB hAC
    apply hA.eq_of_le hA'
    rw [← affineSpan_inter_union_eq_of_finrank_three hA hB hC hd, hAB, hAC]
    exact affineSpan_le.mpr fun _ hx ↦ hx.elim And.left And.left
  refine ⟨hone h₁ h₂ h₃ h'₁ hdim3 hinter12 hinter13,
    hone h₂ h₁ h₃ h'₂ ?_ (by rw [inf_comm, hinter12, inf_comm]) hinter23,
    hone h₃ h₁ h₂ h'₃ ?_ (by rw [inf_comm, hinter13, inf_comm])
      (by rw [inf_comm, hinter23, inf_comm])⟩
  · have : H₂.directionᗮ ⊔ H₁.directionᗮ ⊔ H₃.directionᗮ =
        H₁.directionᗮ ⊔ H₂.directionᗮ ⊔ H₃.directionᗮ := by ac_rfl
    rw [this, hdim3]
  · have : H₃.directionᗮ ⊔ H₁.directionᗮ ⊔ H₂.directionᗮ =
        H₁.directionᗮ ⊔ H₂.directionᗮ ⊔ H₃.directionᗮ := by ac_rfl
    rw [this, hdim3]

/-- Symmetrize a distance-equality hypothesis indexed by `i < j`. -/
private lemma dist_eq_of_lt {m n : ℕ}
    {w w' : Fin m → EuclideanSpace ℝ (Fin n)}
    (hdist : ∀ i j : Fin m, i < j → ‖w i - w j‖ = ‖w' i - w' j‖)
    (i j : Fin m) : ‖w i - w j‖ = ‖w' i - w' j‖ := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hdist i j hij
  · simp
  · rw [norm_sub_rev (w i), norm_sub_rev (w' i)]
    exact hdist j i hji

/-! ### Main symmetry-breaking theorems -/

/-- Three-and-higher-dimensional symmetry breaking: for any finite hyperplane arrangement `ℋ` in
`ℝ^n`, there exists a nonzero polynomial `f` such that whenever `f(v) ≠ 0`, any tuple of
hyperplanes in `ℋ` whose normal lines span a subspace of dimension `≥ 3` is uniquely determined
by the pairwise distances among its reflections of `v`, and all distances `‖ref_H(v) - v‖` are
distinct from each other and from all pairwise reflection distances. -/
theorem symmetries_three_dim {n : ℕ}
    (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))))
    (hℋ : ∀ H ∈ ℋ, IsAffineHyperplane H) :
    ∃ f : MvPolynomial (Fin n) ℝ, f ≠ 0 ∧
      ∀ v : EuclideanSpace ℝ (Fin n), MvPolynomial.eval v.ofLp f ≠ 0 →
        (∀ {m : ℕ} (H H' : Fin m → AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))),
          (∀ i, H i ∈ ℋ) → (∀ i, H' i ∈ ℋ) →
          3 ≤ Module.finrank ℝ ↥(⨆ i, (H i).directionᗮ) →
          (∀ i j : Fin m, i < j →
            ‖hyperplaneRefl (H i) v - hyperplaneRefl (H j) v‖ =
              ‖hyperplaneRefl (H' i) v - hyperplaneRefl (H' j) v‖) →
          ∀ i, H i = H' i ∧ hyperplaneRefl (H i) v = hyperplaneRefl (H' i) v) ∧
        (∀ H₁ ∈ ℋ, ∀ H₂ ∈ ℋ, ∀ H₃ ∈ ℋ,
          (H₁ ≠ H₂ → ‖hyperplaneRefl H₁ v - v‖ ≠ ‖hyperplaneRefl H₂ v - v‖) ∧
          ‖hyperplaneRefl H₂ v - v‖ ≠ ‖hyperplaneRefl H₁ v - hyperplaneRefl H₃ v‖) := by
  classical
  obtain ⟨f₁, hf₁_ne, hf₁⟩ := exists_poly_part1 ℋ hℋ
  let ℋ3 := ℋ ×ˢ (ℋ ×ˢ ℋ)
  let pairs := Finset.filter
    (fun t : (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) ×
        AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) ×
        AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) ×
      (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) ×
        AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) ×
        AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) ↦
      Module.finrank ℝ ↥(t.1.1.directionᗮ ⊔ t.1.2.1.directionᗮ ⊔ t.1.2.2.directionᗮ) = 3 ∧
        t.1 ≠ t.2)
    (ℋ3 ×ˢ ℋ3)
  obtain ⟨f₂, hf₂_ne, hf₂⟩ := exists_prod_poly pairs
    (fun t v ↦
      (‖hyperplaneRefl t.1.1 v - hyperplaneRefl t.1.2.1 v‖ ^ 2 -
        ‖hyperplaneRefl t.2.1 v - hyperplaneRefl t.2.2.1 v‖ ^ 2) ^ 2 +
      (‖hyperplaneRefl t.1.1 v - hyperplaneRefl t.1.2.2 v‖ ^ 2 -
        ‖hyperplaneRefl t.2.1 v - hyperplaneRefl t.2.2.2 v‖ ^ 2) ^ 2 +
      (‖hyperplaneRefl t.1.2.1 v - hyperplaneRefl t.1.2.2 v‖ ^ 2 -
        ‖hyperplaneRefl t.2.2.1 v - hyperplaneRefl t.2.2.2 v‖ ^ 2) ^ 2)
    (by
      intro ⟨⟨H₁, H₂, H₃⟩, ⟨H'₁, H'₂, H'₃⟩⟩ ht
      simp only [pairs, ℋ3, Finset.mem_filter, Finset.mem_product] at ht
      obtain ⟨⟨⟨h₁, h₂, h₃⟩, ⟨h'₁, h'₂, h'₃⟩⟩, hdim3, hne⟩ := ht
      obtain ⟨p12, hp12⟩ := exists_mvPolynomial_sqDist_hyperplaneRefl (hℋ H₁ h₁) (hℋ H₂ h₂)
      obtain ⟨p'12, hp'12⟩ := exists_mvPolynomial_sqDist_hyperplaneRefl (hℋ H'₁ h'₁) (hℋ H'₂ h'₂)
      obtain ⟨p13, hp13⟩ := exists_mvPolynomial_sqDist_hyperplaneRefl (hℋ H₁ h₁) (hℋ H₃ h₃)
      obtain ⟨p'13, hp'13⟩ := exists_mvPolynomial_sqDist_hyperplaneRefl (hℋ H'₁ h'₁) (hℋ H'₃ h'₃)
      obtain ⟨p23, hp23⟩ := exists_mvPolynomial_sqDist_hyperplaneRefl (hℋ H₂ h₂) (hℋ H₃ h₃)
      obtain ⟨p'23, hp'23⟩ := exists_mvPolynomial_sqDist_hyperplaneRefl (hℋ H'₂ h'₂) (hℋ H'₃ h'₃)
      refine ⟨(p12 - p'12) ^ 2 + (p13 - p'13) ^ 2 + (p23 - p'23) ^ 2, ?_, fun v ↦ by
        simp [hp12, hp'12, hp13, hp'13, hp23, hp'23]⟩
      intro h0
      have hsum_sq : ∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 :=
        fun a b c h ↦ ⟨by nlinarith, by nlinarith, by nlinarith⟩
      have hsq_eq : ∀ v : EuclideanSpace ℝ (Fin n),
          ‖hyperplaneRefl H₁ v - hyperplaneRefl H₂ v‖ =
            ‖hyperplaneRefl H'₁ v - hyperplaneRefl H'₂ v‖ ∧
          ‖hyperplaneRefl H₁ v - hyperplaneRefl H₃ v‖ =
            ‖hyperplaneRefl H'₁ v - hyperplaneRefl H'₃ v‖ ∧
          ‖hyperplaneRefl H₂ v - hyperplaneRefl H₃ v‖ =
            ‖hyperplaneRefl H'₂ v - hyperplaneRefl H'₃ v‖ := by
        intro v
        have hev : MvPolynomial.eval v.ofLp
            ((p12 - p'12) ^ 2 + (p13 - p'13) ^ 2 + (p23 - p'23) ^ 2) = 0 := by
          rw [h0, map_zero]
        simp only [map_add, map_pow, map_sub, hp12, hp'12, hp13, hp'13, hp23, hp'23] at hev
        obtain ⟨ha, hb, hc⟩ := hsum_sq _ _ _ hev
        exact ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_eq_zero.mp ha),
          (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_eq_zero.mp hb),
          (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_eq_zero.mp hc)⟩
      obtain ⟨e1, e2, e3⟩ := triple_eq_of_forall_dist_eq
        (hℋ H₁ h₁) (hℋ H₂ h₂) (hℋ H₃ h₃) (hℋ H'₁ h'₁) (hℋ H'₂ h'₂) (hℋ H'₃ h'₃)
        hdim3 (fun v ↦ (hsq_eq v).1) (fun v ↦ (hsq_eq v).2.1) (fun v ↦ (hsq_eq v).2.2)
      exact hne (by simp [e1, e2, e3]))
  refine ⟨f₁ * f₂, mul_ne_zero hf₁_ne hf₂_ne, fun v hfv ↦ ?_⟩
  rw [map_mul] at hfv
  refine ⟨?_, hf₁ v (left_ne_zero_of_mul hfv)⟩
  intro m H H' hH_mem hH'_mem hdim_sup hdist i
  have hnot_all_le : ∀ (K : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
      Module.finrank ℝ K < 3 → ∃ a : Fin m, ¬ (H a).directionᗮ ≤ K := by
    intro K hK
    by_contra hall
    push Not at hall
    have := Submodule.finrank_mono (iSup_le hall)
    omega
  have hi_one := (hℋ (H i) (hH_mem i)).finrank_orthogonal
  obtain ⟨j, hj⟩ := hnot_all_le (H i).directionᗮ (by omega)
  have hij_two : Module.finrank ℝ ↥((H i).directionᗮ ⊔ (H j).directionᗮ) = 2 := by
    have hlt : (H i).directionᗮ < (H i).directionᗮ ⊔ (H j).directionᗮ :=
      lt_of_le_of_ne le_sup_left (fun h ↦ hj (h ▸ le_sup_right))
    have := Submodule.finrank_lt_finrank_of_lt hlt
    have := finrank_sup_le_add (H i).directionᗮ (H j).directionᗮ
    have := (hℋ (H j) (hH_mem j)).finrank_orthogonal
    omega
  obtain ⟨k, hk⟩ := hnot_all_le ((H i).directionᗮ ⊔ (H j).directionᗮ) (by omega)
  have hijk_three :
      Module.finrank ℝ ↥((H i).directionᗮ ⊔ (H j).directionᗮ ⊔ (H k).directionᗮ) = 3 := by
    have hlt : (H i).directionᗮ ⊔ (H j).directionᗮ <
        (H i).directionᗮ ⊔ (H j).directionᗮ ⊔ (H k).directionᗮ :=
      lt_of_le_of_ne le_sup_left (fun h ↦ hk (h ▸ le_sup_right))
    have := Submodule.finrank_lt_finrank_of_lt hlt
    have := finrank_sup_le_add ((H i).directionᗮ ⊔ (H j).directionᗮ) (H k).directionᗮ
    have := (hℋ (H k) (hH_mem k)).finrank_orthogonal
    omega
  have hall_dist := dist_eq_of_lt hdist
  have hHi : H i = H' i := by
    by_contra hne_i
    have ht_ne : (H i, H j, H k) ≠ (H' i, H' j, H' k) := fun h ↦ hne_i (congrArg Prod.fst h)
    have ht_mem : ((H i, H j, H k), (H' i, H' j, H' k)) ∈ pairs := by
      simp [pairs, ℋ3, hH_mem, hH'_mem, hijk_three, ht_ne]
    exact hf₂ v (right_ne_zero_of_mul hfv) _ ht_mem
      (by simp [hall_dist i j, hall_dist i k, hall_dist j k])
  exact ⟨hHi, by rw [hHi]⟩

/-- Two-and-higher-dimensional symmetry breaking: under `NoThreeMeetCodimTwo ℋ`, there exists a
nonzero polynomial `f` such that whenever `f(v) ≠ 0`, any tuple of hyperplanes in `ℋ` whose
normal lines span a subspace of dimension `≥ 2` and which contains at least `3` distinct
hyperplanes is uniquely determined by the pairwise distances among its reflections of `v`, and
all distances `‖ref_H(v) - v‖` satisfy the uniqueness inequalities. -/
theorem symmetries_two_dim {n : ℕ}
    (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))))
    (hℋ : ∀ H ∈ ℋ, IsAffineHyperplane H)
    (hno3 : NoThreeMeetCodimTwo ℋ) :
    ∃ f : MvPolynomial (Fin n) ℝ, f ≠ 0 ∧
      ∀ v : EuclideanSpace ℝ (Fin n), MvPolynomial.eval v.ofLp f ≠ 0 →
        (∀ {m : ℕ} (H H' : Fin m → AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))),
          (∀ i, H i ∈ ℋ) → (∀ i, H' i ∈ ℋ) →
          2 ≤ Module.finrank ℝ ↥(⨆ i, (H i).directionᗮ) →
          3 ≤ (Set.range H).ncard →
          (∀ i j : Fin m, i < j →
            ‖hyperplaneRefl (H i) v - hyperplaneRefl (H j) v‖ =
              ‖hyperplaneRefl (H' i) v - hyperplaneRefl (H' j) v‖) →
          ∀ i, H i = H' i ∧ hyperplaneRefl (H i) v = hyperplaneRefl (H' i) v) ∧
        (∀ H₁ ∈ ℋ, ∀ H₂ ∈ ℋ, ∀ H₃ ∈ ℋ,
          (H₁ ≠ H₂ → ‖hyperplaneRefl H₁ v - v‖ ≠ ‖hyperplaneRefl H₂ v - v‖) ∧
          ‖hyperplaneRefl H₂ v - v‖ ≠ ‖hyperplaneRefl H₁ v - hyperplaneRefl H₃ v‖) := by
  classical
  obtain ⟨f₁, hf₁_ne, hf₁⟩ := exists_poly_part1 ℋ hℋ
  let ℋ2 := ℋ ×ˢ ℋ
  let pairs := (ℋ2 ×ˢ ℋ2).filter fun t ↦
    ¬ t.1.1 ∥ t.1.2 ∧ ({t.1.1, t.1.2} : Set _) ≠ {t.2.1, t.2.2}
  obtain ⟨f₂, hf₂_ne, hf₂⟩ := exists_prod_poly pairs
    (fun t v ↦ ‖hyperplaneRefl t.1.1 v - hyperplaneRefl t.1.2 v‖ ^ 2 -
      ‖hyperplaneRefl t.2.1 v - hyperplaneRefl t.2.2 v‖ ^ 2)
    (by
      intro ⟨⟨H₁, H₂⟩, ⟨H'₁, H'₂⟩⟩ ht
      simp only [pairs, ℋ2, Finset.mem_filter, Finset.mem_product] at ht
      obtain ⟨⟨⟨h₁, h₂⟩, ⟨h'₁, h'₂⟩⟩, hnp, hset_ne⟩ := ht
      obtain ⟨p, hp⟩ := exists_mvPolynomial_sqDist_hyperplaneRefl (hℋ H₁ h₁) (hℋ H₂ h₂)
      obtain ⟨p', hp'⟩ := exists_mvPolynomial_sqDist_hyperplaneRefl (hℋ H'₁ h'₁) (hℋ H'₂ h'₂)
      refine ⟨p - p', ?_, fun v ↦ by rw [map_sub, hp, hp']⟩
      intro h0
      have hall : ∀ v : EuclideanSpace ℝ (Fin n),
          ‖hyperplaneRefl H₁ v - hyperplaneRefl H₂ v‖ =
            ‖hyperplaneRefl H'₁ v - hyperplaneRefl H'₂ v‖ := fun v ↦ by
        have hev : MvPolynomial.eval v.ofLp (p - p') = 0 := by rw [h0, map_zero]
        rw [map_sub, hp, hp', sub_eq_zero] at hev
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hev
      rcases symmetries_lemma_c hℋ hno3 h₁ h₂ h'₁ h'₂ hall with h | ⟨h, _⟩
      · exact hset_ne h
      · exact hnp h)
  refine ⟨f₁ * f₂, mul_ne_zero hf₁_ne hf₂_ne, fun v hfv ↦ ?_⟩
  rw [map_mul] at hfv
  refine ⟨?_, hf₁ v (left_ne_zero_of_mul hfv)⟩
  intro m H H' hH_mem hH'_mem hdim_sup hcard hdist i
  have hall_dist := dist_eq_of_lt hdist
  have hpair_eq : ∀ a b : Fin m, ¬ H a ∥ H b → ({H a, H b} : Set _) = {H' a, H' b} := by
    intro a b hnp
    by_contra hset_ne
    have ht_mem : ((H a, H b), (H' a, H' b)) ∈ pairs := by
      simp [pairs, ℋ2, hH_mem, hH'_mem, hnp, hset_ne]
    exact hf₂ v (right_ne_zero_of_mul hfv) _ ht_mem (by rw [hall_dist a b, sub_self])
  have hex_j : ∃ j : Fin m, ¬ H i ∥ H j := by
    by_contra hall
    push Not at hall
    have hsup_le : (⨆ a, (H a).directionᗮ) ≤ (H i).directionᗮ := iSup_le fun a ↦
      (((hℋ (H i) (hH_mem i)).parallel_iff_orthogonal_eq
        (hℋ (H a) (hH_mem a))).mp (hall a)).symm.le
    have := Submodule.finrank_mono hsup_le
    have := (hℋ (H i) (hH_mem i)).finrank_orthogonal
    omega
  obtain ⟨j, hnp_ij⟩ := hex_j
  have hij_ne : H i ≠ H j := fun h ↦ hnp_ij (h ▸ AffineSubspace.Parallel.refl (H i))
  have hset_ij : ({H i, H j} : Set _) = {H' i, H' j} := hpair_eq i j hnp_ij
  have hex_k : ∃ k : Fin m, H k ≠ H i ∧ H k ≠ H j := by
    by_contra hall
    push Not at hall
    have hsub : Set.range H ⊆ ({H i, H j} : Set _) := by
      rintro _ ⟨k, rfl⟩
      by_cases hki : H k = H i
      · exact Or.inl hki
      · exact Or.inr (hall k hki)
    have hle_card := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hpair_card : ({H i, H j} : Set _).ncard ≤ 2 := by
      calc ({H i, H j} : Set _).ncard
          ≤ ({H j} : Set _).ncard + 1 := Set.ncard_insert_le (H i) {H j}
        _ = 2 := by simp
    omega
  obtain ⟨k, hki, hkj⟩ := hex_k
  have hHi : H i = H' i := by
    by_cases hnp_ik : ¬ H i ∥ H k
    · have hset_ik : ({H i, H k} : Set _) = {H' i, H' k} := hpair_eq i k hnp_ik
      have h1 : H' i ∈ ({H i, H j} : Set _) := by rw [hset_ij]; simp
      have h2 : H' i ∈ ({H i, H k} : Set _) := by rw [hset_ik]; simp
      rcases h1 with h | h
      · exact h.symm
      · rcases h2 with h' | h'
        · exact h'.symm
        · exact False.elim (hkj (h'.symm.trans h))
    · push Not at hnp_ik
      have hnp_jk : ¬ H j ∥ H k := fun hjk ↦ hnp_ij (hnp_ik.trans hjk.symm)
      have hset_jk : ({H j, H k} : Set _) = {H' j, H' k} := hpair_eq j k hnp_jk
      have h1 : H' j ∈ ({H i, H j} : Set _) := by rw [hset_ij]; simp
      have h2 : H' j ∈ ({H j, H k} : Set _) := by rw [hset_jk]; simp
      have hHj : H' j = H j := by
        rcases h1 with h | h
        · rcases h2 with h' | h'
          · exact h'
          · exact False.elim (hki (h'.symm.trans h))
        · exact h
      have hi_mem : H i ∈ ({H' i, H' j} : Set _) := by rw [← hset_ij]; simp
      rcases hi_mem with h | h
      · exact h
      · exact False.elim (hij_ne (h.trans hHj))
  exact ⟨hHi, by rw [hHi]⟩

/-! ### Three-dimensional source-rigidity bridge (`tLocate(b)`) -/

/-- Four points in `ℝ^3` whose affine span is `⊤` are pairwise distinct. -/
private lemma injective_of_affineSpan_eq_top_fin4
    {s : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hspan : affineSpan ℝ (Set.range s) = ⊤) : Function.Injective s := by
  intro i j hij
  by_contra hne
  let u : Finset (Fin 4) := (Finset.univ.erase i).erase j
  let img : Set (EuclideanSpace ℝ (Fin 3)) := (fun k ↦ s k - s j) '' (u : Set (Fin 4))
  have hu_card : u.card = 2 := by
    have hi_mem : i ∈ (Finset.univ : Finset (Fin 4)) := Finset.mem_univ i
    have hj_mem : j ∈ (Finset.univ : Finset (Fin 4)).erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem hi_mem]
    decide
  have hvspan_le : vectorSpan ℝ (Set.range s) ≤ Submodule.span ℝ img := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ⟨ka, rfl⟩, b, ⟨kb, rfl⟩, rfl⟩
    have hmem_sub : ∀ k : Fin 4, s k - s j ∈ Submodule.span ℝ img := by
      intro k
      by_cases hki : k = i
      · rw [hki, hij, sub_self]; exact Submodule.zero_mem _
      · by_cases hkj : k = j
        · rw [hkj, sub_self]; exact Submodule.zero_mem _
        · exact Submodule.subset_span ⟨k, by simp [u, hki, hkj], rfl⟩
    change s ka -ᵥ s kb ∈ Submodule.span ℝ img
    have hrew : s ka -ᵥ s kb = (s ka - s j) - (s kb - s j) := by rw [vsub_eq_sub]; abel
    rw [hrew]
    exact Submodule.sub_mem _ (hmem_sub ka) (hmem_sub kb)
  have hfin : img.Finite := u.finite_toSet.image _
  have hcard : img.ncard ≤ 2 := by
    calc img.ncard ≤ (u : Set (Fin 4)).ncard := Set.ncard_image_le u.finite_toSet
      _ = u.card := Set.ncard_coe_finset u
      _ = 2 := hu_card
  have h1 : Module.finrank ℝ (vectorSpan ℝ (Set.range s)) ≤
      Module.finrank ℝ (Submodule.span ℝ img) := Submodule.finrank_mono hvspan_le
  have h2 : Module.finrank ℝ (Submodule.span ℝ img) ≤ img.ncard :=
    finrank_span_le_ncard img hfin
  have hfin_top : Module.finrank ℝ (vectorSpan ℝ (Set.range s)) = 3 := by
    rw [← direction_affineSpan, hspan, AffineSubspace.direction_top]
    simp [finrank_euclideanSpace]
  omega

/-- In `ℝ^3`, for any finite hyperplane arrangement `ℋ`, there exists a nonzero polynomial `f`
such that whenever `f(v) ≠ 0`, the sound-source set `insert v {ref_H(v) | H ∈ ℋ}` satisfies
`SourceDistanceRigidity`. -/
theorem symmetries_three_dim_implies_source_rigidity
    (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))))
    (hℋ : ∀ H ∈ ℋ, IsAffineHyperplane H) :
    ∃ f : MvPolynomial (Fin 3) ℝ, f ≠ 0 ∧
      ∀ v : EuclideanSpace ℝ (Fin 3), MvPolynomial.eval v.ofLp f ≠ 0 →
        SourceDistanceRigidity (insert v ((fun H ↦ hyperplaneRefl H v) '' (ℋ : Set _))) := by
  classical
  obtain ⟨f, hf_ne, hf⟩ := symmetries_three_dim ℋ hℋ
  refine ⟨f, hf_ne, fun v hfv s s' hs hs' hspan hdist ↦ ?_⟩
  obtain ⟨h3d, hineq⟩ := hf v hfv
  have hall_dist := dist_eq_of_lt hdist
  have hs_inj : Function.Injective s := injective_of_affineSpan_eq_top_fin4 hspan
  have hs'_inj : Function.Injective s' := fun i j hij ↦ hs_inj <|
    sub_eq_zero.mp (norm_eq_zero.mp (by rw [hall_dist i j, hij, sub_self, norm_zero]))
  have hrefl_of_ne : ∀ {x : EuclideanSpace ℝ (Fin 3)},
      x ∈ insert v ((fun H ↦ hyperplaneRefl H v) '' (ℋ : Set _)) →
      x ≠ v → ∃ H ∈ ℋ, hyperplaneRefl H v = x := by
    rintro x (rfl | ⟨H, hH, rfl⟩) hne
    · exact False.elim (hne rfl)
    · exact ⟨H, hH, rfl⟩
  by_cases hv_mem : ∃ i₀ : Fin 4, s i₀ = v
  · obtain ⟨i₀, hi₀⟩ := hv_mem
    have hs'_i₀ : s' i₀ = v := by
      by_contra hne_i₀
      obtain ⟨H'₀, hH'₀, href'₀⟩ := hrefl_of_ne (hs' i₀) hne_i₀
      have hex_j : ∃ j : Fin 4, j ≠ i₀ ∧ s' j ≠ v := by
        by_contra hall
        push Not at hall
        have hex2 : ∃ j₁ j₂ : Fin 4, j₁ ≠ i₀ ∧ j₂ ≠ i₀ ∧ j₁ ≠ j₂ := by
          fin_cases i₀
          · exact ⟨1, 2, by decide, by decide, by decide⟩
          · exact ⟨0, 2, by decide, by decide, by decide⟩
          · exact ⟨0, 1, by decide, by decide, by decide⟩
          · exact ⟨0, 1, by decide, by decide, by decide⟩
        obtain ⟨j₁, j₂, hj₁, hj₂, hj12⟩ := hex2
        exact hj12 (hs'_inj ((hall j₁ hj₁).trans (hall j₂ hj₂).symm))
      obtain ⟨j, hj_ne, hs'j_ne⟩ := hex_j
      have hsj_ne : s j ≠ v := fun h ↦ hj_ne (hs_inj (h.trans hi₀.symm))
      obtain ⟨Hj, hHj, href_j⟩ := hrefl_of_ne (hs j) hsj_ne
      obtain ⟨H'j, hH'j, href'_j⟩ := hrefl_of_ne (hs' j) hs'j_ne
      have heq_d : ‖hyperplaneRefl Hj v - v‖ =
          ‖hyperplaneRefl H'j v - hyperplaneRefl H'₀ v‖ := by
        rw [href_j, href'_j, href'₀, ← hi₀]
        exact hall_dist j i₀
      exact (hineq H'j hH'j Hj hHj H'₀ hH'₀).2 heq_d
    intro i
    by_cases hi : i = i₀
    · rw [hi, hi₀, hs'_i₀]
    · have hsi_ne : s i ≠ v := fun h ↦ hi (hs_inj (h.trans hi₀.symm))
      have hs'i_ne : s' i ≠ v := fun h ↦ hi (hs'_inj (h.trans hs'_i₀.symm))
      obtain ⟨Hi, hHi, href_i⟩ := hrefl_of_ne (hs i) hsi_ne
      obtain ⟨H'i, hH'i, href'_i⟩ := hrefl_of_ne (hs' i) hs'i_ne
      have heq_d : ‖hyperplaneRefl Hi v - v‖ = ‖hyperplaneRefl H'i v - v‖ :=
        calc ‖hyperplaneRefl Hi v - v‖ = ‖s i - s i₀‖ := by rw [href_i, hi₀]
          _ = ‖s' i - s' i₀‖ := hall_dist i i₀
          _ = ‖hyperplaneRefl H'i v - v‖ := by rw [href'_i, hs'_i₀]
      have hH_eq : Hi = H'i := by
        by_contra hne_H
        exact (hineq Hi hHi H'i hH'i Hi hHi).1 hne_H heq_d
      rw [← href_i, ← href'_i, hH_eq]
  · push Not at hv_mem
    choose H hH_mem hH_eq using fun i ↦ hrefl_of_ne (hs i) (hv_mem i)
    have hv'_not : ∀ i : Fin 4, s' i ≠ v := by
      intro i hi
      obtain ⟨j, hj⟩ : ∃ j : Fin 4, j ≠ i := by
        fin_cases i
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      have hs'j_ne : s' j ≠ v := fun h ↦ hj (hs'_inj (h.trans hi.symm))
      obtain ⟨H'j, hH'j, href'_j⟩ := hrefl_of_ne (hs' j) hs'j_ne
      have heq_d : ‖hyperplaneRefl H'j v - v‖ =
          ‖hyperplaneRefl (H j) v - hyperplaneRefl (H i) v‖ := by
        rw [href'_j, hH_eq j, hH_eq i, ← hi]
        exact (hall_dist j i).symm
      exact (hineq (H j) (hH_mem j) H'j hH'j (H i) (hH_mem i)).2 heq_d
    choose H' hH'_mem hH'_eq using fun i ↦ hrefl_of_ne (hs' i) (hv'_not i)
    have hdim3 : 3 ≤ Module.finrank ℝ ↥(⨆ i : Fin 4, (H i).directionᗮ) := by
      have hvspan_le : vectorSpan ℝ (Set.range s) ≤ ⨆ i : Fin 4, (H i).directionᗮ := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩
        have hi_mem : s i - v ∈ ⨆ k : Fin 4, (H k).directionᗮ := by
          rw [← hH_eq i]
          exact Submodule.mem_iSup_of_mem i
            (hyperplaneRefl_sub_mem_orthogonal (hℋ (H i) (hH_mem i)) v)
        have hj_mem : s j - v ∈ ⨆ k : Fin 4, (H k).directionᗮ := by
          rw [← hH_eq j]
          exact Submodule.mem_iSup_of_mem j
            (hyperplaneRefl_sub_mem_orthogonal (hℋ (H j) (hH_mem j)) v)
        change s i -ᵥ s j ∈ ⨆ k : Fin 4, (H k).directionᗮ
        have hrew : s i -ᵥ s j = (s i - v) - (s j - v) := by rw [vsub_eq_sub]; abel
        rw [hrew]
        exact Submodule.sub_mem _ hi_mem hj_mem
      have hfin_top : Module.finrank ℝ (vectorSpan ℝ (Set.range s)) = 3 := by
        rw [← direction_affineSpan, hspan, AffineSubspace.direction_top]
        simp [finrank_euclideanSpace]
      have hle := Submodule.finrank_mono hvspan_le
      omega
    have hdist_H : ∀ i j : Fin 4, i < j →
        ‖hyperplaneRefl (H i) v - hyperplaneRefl (H j) v‖ =
          ‖hyperplaneRefl (H' i) v - hyperplaneRefl (H' j) v‖ := by
      intro i j hij
      rw [hH_eq i, hH_eq j, hH'_eq i, hH'_eq j]
      exact hdist i j hij
    intro i
    rw [← hH_eq i, ← hH'_eq i]
    exact (h3d H H' hH_mem hH'_mem hdim3 hdist_H i).2

end

end Papers.arxiv_2403_00698

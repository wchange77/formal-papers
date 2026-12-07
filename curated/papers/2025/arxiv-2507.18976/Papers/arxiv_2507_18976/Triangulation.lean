module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Costanza Conti, Sergio López-Ureña,
   Dionisio F. Yáñez, "Weighted least squares subdivision schemes for noisy data on triangular
   meshes", arXiv:2507.18976, https://arxiv.org/abs/2507.18976. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Papers.arxiv_2507_18976.WLS

import Mathlib.Analysis.Convex.Combination

/-!
# Midpoint-Refined Planar Triangulations and L-Ball Subdivision Rules

This module formalizes finite planar triangulations, iterative midpoint (1-to-4) mesh refinement,
the $L$-ball weighted least squares subdivision scheme, well-definedness, $0$-homogeneity,
weighted-average simplification, affine polynomial reproduction, and concrete weight functions
from Conti, López-Ureña, and Yáñez, *Weighted least squares subdivision schemes for noisy data on
triangular meshes* (`arXiv:2507.18976`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_18976.FiniteTriangulation`, `FiniteTriangulation.vertices`,
  `FiniteTriangulation.meshDiam`: finite planar triangulations with non-empty face sets,
  affinely independent triangles, proper convex-hull intersection, vertex finset, and mesh diameter.
* `Papers.arxiv_2507_18976.cornerSubtriangle`, `centerSubtriangle`, `refineFace`,
  `refineMesh`, `iterRefine`: coordinate-free $1$-to-$4$ midpoint refinement of triangular meshes,
  diameter halving (`meshDiam_refineMesh`, `meshDiam_iterRefine`), dyadic barycentric containment
  (`exists_face_barycentric_of_mem_iterRefine`, `iterRefine_vertices_subset_convexHull`), and
  concrete benchmarks (`unitRightTriangulation`, `unitSquareTriangulation`).
* `Papers.arxiv_2507_18976.lBallStencil`, `lBallWeight`, `lBallAlpha`, `subdivStep`,
  `subdivIter`: the $L$-ball stencil, distance-normalized weights, closed-form subdivision weights,
  and level-wise subdivision operators.
* `Papers.arxiv_2507_18976.muCoeff_shifted_eq_unshifted`, `muCoeff_shifted_eq_sum_lt_det`,
  `three_noncollinear_in_lBallStencil_of_diam_lt`, `wlsDenom_lBallStencil_pos`,
  `sum_lBallAlpha_eq_one`: unshifted $3 \times 3$ determinant representation, existence of a
  non-collinear triple inside every $L$-ball whenever `T.meshDiam < L`, positivity of the
  normal-equation denominator, and partition of unity.
* `Papers.arxiv_2507_18976.scaleTriangulation`, `lBallAlpha_scale_invariant`,
  `subdivStep_scale_invariant`, `sum_weighted_diff_eq_zero_iff`,
  `lBallAlpha_eq_div_sum_of_weighted_avg`: $0$-homogeneity under uniform mesh and radius scaling,
  and reduction to normalized weights at weighted-average vertices.
* `Papers.arxiv_2507_18976.subdivStep_affine_reproduction`,
  `subdivIter_affine_reproduction`: stepwise and iterated reproduction of degree-$1$ polynomials.
* `Papers.arxiv_2507_18976.weightConst`, `weightHat`, `weightGauss`: constant, hat, and
  Gaussian weight functions on $[0, 1)$.

## Source correspondence

* Section 2:
  `FiniteTriangulation`, `refineMesh`, `iterRefine`, `subdivStep`, `subdivIter`.
* Section 3.2:
  `lBallStencil`, `lBallAlpha`, `muCoeff_shifted_eq_unshifted`, `muCoeff_shifted_eq_sum_lt_det`.
* Section 3.3:
  `lBallWeight`, `three_noncollinear_in_lBallStencil_of_diam_lt`, `wlsDenom_lBallStencil_pos`,
  `scaleTriangulation`, `lBallAlpha_scale_invariant`, `subdivStep_scale_invariant`,
  `sum_weighted_diff_eq_zero_iff`, `lBallAlpha_eq_div_sum_of_weighted_avg`,
  `weightConst`, `weightHat`, `weightGauss`.
* Section 4.3:
  `subdivStep_affine_reproduction`, `subdivIter_affine_reproduction`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_18976

open scoped BigOperators

/-! ### Private midpoint, determinant, and barycentric helpers -/

private lemma midpoint_eq_half_add (a b : R2) :
    midpoint ℝ a b = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b := by
  ext i
  simp only [midpoint, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, invOf_eq_inv]
  ring

private lemma dist_midpoint_midpoint_same_left (v u₁ u₂ : R2) :
    dist (midpoint ℝ v u₁) (midpoint ℝ v u₂) = (1 / 2 : ℝ) * dist u₁ u₂ := by
  have hsub : midpoint ℝ v u₁ - midpoint ℝ v u₂ = (1 / 2 : ℝ) • (u₁ - u₂) := by
    rw [midpoint_eq_half_add v u₁, midpoint_eq_half_add v u₂]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]

private lemma dist_left_midpoint_eq (u v : R2) :
    dist u (midpoint ℝ u v) = (1 / 2 : ℝ) * dist u v := by
  have h := dist_midpoint_midpoint_same_left u u v
  rwa [midpoint_self] at h

private lemma det3Pts_swap_left (a b c : R2) : det3Pts b a c = -det3Pts a b c := by
  simp only [det3Pts_eq]; ring

private lemma det3Pts_sum_cyclic (a b c x : R2) :
    det3Pts x b c + det3Pts x c a + det3Pts x a b = det3Pts a b c := by
  simp only [det3Pts_eq]; ring

private noncomputable def bary (a b c x : R2) : ℝ :=
  det3Pts x b c / det3Pts a b c

private lemma bary_swap_right (a b c x : R2) : bary a c b x = bary a b c x := by
  simp only [bary, det3Pts_swap_right x c b, det3Pts_swap_right a c b, neg_div_neg_eq]

private lemma bary_self {a b c : R2} (hdet : det3Pts a b c ≠ 0) :
    bary a b c a = 1 ∧ bary a b c b = 0 ∧ bary a b c c = 0 := by
  simp [bary, hdet]

private lemma bary_midpoint (a b c p q : R2) :
    bary a b c (midpoint ℝ p q) = (bary a b c p + bary a b c q) / 2 := by
  simp only [bary, midpoint_eq_half_add]
  have hnum : det3Pts ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) b c =
      (det3Pts p b c + det3Pts q b c) / 2 := by
    simp only [det3Pts_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hnum]; ring

private lemma bary_sum_eq_one {a b c : R2} (hdet : det3Pts a b c ≠ 0) (x : R2) :
    bary a b c x + bary b c a x + bary c a b x = 1 := by
  have h1 : det3Pts b c a = det3Pts a b c := (det3Pts_cycle a b c).symm
  have h2 : det3Pts c a b = det3Pts a b c := det3Pts_cycle c a b
  simp only [bary, h1, h2]
  rw [← add_div, ← add_div, det3Pts_sum_cyclic, div_self hdet]

private lemma bary_comb_eq {a b c : R2} (hdet : det3Pts a b c ≠ 0) (x : R2) :
    bary a b c x • a + bary b c a x • b + bary c a b x • c = x := by
  have h1 : det3Pts b c a = det3Pts a b c := (det3Pts_cycle a b c).symm
  have h2 : det3Pts c a b = det3Pts a b c := det3Pts_cycle c a b
  ext k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, bary, h1, h2]
  field_simp [hdet]
  fin_cases k <;> simp [det3Pts_eq] <;> ring

private lemma bary_comb_coeff {a b c : R2} (hdet : det3Pts a b c ≠ 0) {l₀ l₁ l₂ : ℝ}
    (hsum : l₀ + l₁ + l₂ = 1) : bary a b c (l₀ • a + l₁ • b + l₂ • c) = l₀ := by
  have h0 : det3Pts (l₀ • a + l₁ • b + l₂ • c) b c = l₀ * det3Pts a b c := by
    have hl : l₀ = 1 - l₁ - l₂ := by linarith
    rw [hl]; simp only [det3Pts_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  simp only [bary, h0, mul_div_cancel_right₀ _ hdet]

private lemma bary_affine_sum (a b c : R2) {s : Finset R2} {w : R2 → ℝ}
    (hw1 : ∑ p ∈ s, w p = 1) :
    bary a b c (∑ p ∈ s, w p • p) = ∑ p ∈ s, w p * bary a b c p := by
  have hlin : ∀ x : R2, det3Pts x b c =
      (b 0 * c 1 - b 1 * c 0) + (b 1 - c 1) * x 0 + (c 0 - b 0) * x 1 := fun x ↦ by
    simp only [det3Pts_eq]; ring
  have hdet_sum : det3Pts (∑ p ∈ s, w p • p) b c = ∑ p ∈ s, w p * det3Pts p b c := by
    rw [hlin]
    have h0 : (∑ p ∈ s, w p • p) 0 = ∑ p ∈ s, w p * p 0 := by simp
    have h1 : (∑ p ∈ s, w p • p) 1 = ∑ p ∈ s, w p * p 1 := by simp
    rw [h0, h1]
    calc
      b 0 * c 1 - b 1 * c 0 + (b 1 - c 1) * ∑ p ∈ s, w p * p 0 +
          (c 0 - b 0) * ∑ p ∈ s, w p * p 1
        = ∑ p ∈ s, (w p * (b 0 * c 1 - b 1 * c 0) +
            w p * ((b 1 - c 1) * p 0) + w p * ((c 0 - b 0) * p 1)) := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul, Finset.mul_sum,
            mul_left_comm]
      _ = ∑ p ∈ s, w p * det3Pts p b c := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [hlin]; ring
  simp only [bary, hdet_sum, Finset.sum_div, mul_div_assoc']

private lemma bary_ge_of_mem_convexHull (a b c : R2) {s : Finset R2} {r : ℝ}
    (hr : ∀ p ∈ s, r ≤ bary a b c p) {x : R2} (hx : x ∈ convexHull ℝ (s : Set R2)) :
    r ≤ bary a b c x := by
  obtain ⟨w, hw0, hw1, rfl⟩ := (Finset.mem_convexHull').mp hx
  rw [bary_affine_sum a b c hw1]
  have hr_eq : r = ∑ p ∈ s, w p * r := by rw [← Finset.sum_mul, hw1, one_mul]
  rw [hr_eq]; exact Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (hr p hp) (hw0 p hp)

private lemma bary_le_of_mem_convexHull (a b c : R2) {s : Finset R2} {r : ℝ}
    (hr : ∀ p ∈ s, bary a b c p ≤ r) {x : R2} (hx : x ∈ convexHull ℝ (s : Set R2)) :
    bary a b c x ≤ r := by
  obtain ⟨w, hw0, hw1, rfl⟩ := (Finset.mem_convexHull').mp hx
  rw [bary_affine_sum a b c hw1]
  have hr_eq : r = ∑ p ∈ s, w p * r := by rw [← Finset.sum_mul, hw1, one_mul]
  rw [hr_eq]; exact Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (hr p hp) (hw0 p hp)

private lemma distinct_of_det3Pts_ne_zero {a b c : R2} (hdet : det3Pts a b c ≠ 0) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; exact hdet (det3Pts_self_left a c)
  · rintro rfl; exact hdet (det3Pts_self_mid a b)
  · rintro rfl; exact hdet (det3Pts_self_right a b)

private lemma affineIndependent_triple_of_det3Pts_ne_zero {a b c : R2}
    (hdet : det3Pts a b c ≠ 0) :
    AffineIndependent ℝ (fun v : ({a, b, c} : Finset R2) ↦ (v : R2)) := by
  classical
  have haff : AffineIndependent ℝ ![a, b, c] :=
    (affineIndependent_iff_det3Pts_ne_zero a b c).mpr hdet
  let f : ({a, b, c} : Finset R2) → Fin 3 := fun v ↦
    if (v : R2) = a then 0 else if (v : R2) = b then 1 else 2
  have hf_val : ∀ v : ({a, b, c} : Finset R2), ![a, b, c] (f v) = (v : R2) := by
    rintro ⟨v, hv⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    dsimp [f]; obtain ⟨hab, hac, hbc⟩ := distinct_of_det3Pts_ne_zero hdet
    rcases hv with rfl | rfl | rfl <;> simp [hab.symm, hac.symm, hbc.symm]
  have hf_inj : Function.Injective f := fun v₁ v₂ h ↦
    Subtype.ext (by rw [← hf_val v₁, ← hf_val v₂, h])
  simpa [Function.comp_def, hf_val] using haff.comp_embedding ⟨f, hf_inj⟩

private lemma det3Pts_ne_zero_of_affineIndependent_triple {t : Finset R2}
    (hind : AffineIndependent ℝ (fun v : t ↦ (v : R2))) {a b c : R2}
    (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    det3Pts a b c ≠ 0 := by
  let f : Fin 3 → t := ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩]
  have hf_inj : Function.Injective f := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp [f, hab, hab.symm, hac, hac.symm, hbc, hbc.symm] at h ⊢
  have hcomp : AffineIndependent ℝ (fun i : Fin 3 ↦ (f i : R2)) :=
    hind.comp_embedding ⟨f, hf_inj⟩
  have hvec : (fun i : Fin 3 ↦ (f i : R2)) = ![a, b, c] := by ext i; fin_cases i <;> rfl
  rw [hvec] at hcomp
  exact det3Pts_ne_zero_of_affineIndependent hcomp

private lemma finset_card_three_third {t : Finset R2} (hcard : t.card = 3)
    {a b : R2} (ha : a ∈ t) (hb : b ∈ t) (hab : a ≠ b) :
    ∃ c ∈ t, c ≠ a ∧ c ≠ b ∧ t = {a, b, c} := by
  classical
  have hsub : ({a, b} : Finset R2) ⊆ t := by simp [Finset.insert_subset_iff, ha, hb]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset hsub, hcard, Finset.card_pair hab])
  have hcm : c ∈ t \ {a, b} := hc ▸ Finset.mem_singleton_self c
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hcm
  refine ⟨c, hcm.1, hcm.2.1, hcm.2.2, ?_⟩
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hv ↦ ?_, by rintro (rfl | rfl | rfl) <;> [exact ha; exact hb; exact hcm.1]⟩
  by_cases h1 : v = a; · exact Or.inl h1
  by_cases h2 : v = b; · exact Or.inr (Or.inl h2)
  have hvs : v ∈ t \ {a, b} := Finset.mem_sdiff.mpr ⟨hv, by simp [h1, h2]⟩
  rw [hc, Finset.mem_singleton] at hvs; exact Or.inr (Or.inr hvs)

private lemma finset_card_three_exists {t : Finset R2} (hcard : t.card = 3) :
    ∃ a b c : R2, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ t = {a, b, c} := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by rw [hcard]; omega)
  obtain ⟨c, _, hca, hcb, ht⟩ := finset_card_three_third hcard ha hb hab
  exact ⟨a, b, c, hab, hca.symm, hcb.symm, ht⟩

private lemma finset_card_three_complete {t : Finset R2} (hcard : t.card = 3) {a : R2}
    (ha : a ∈ t) : ∃ b c : R2, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ t = {a, b, c} := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by rw [hcard]; omega)
  have hb_ex : ∃ b ∈ t, a ≠ b :=
    if hax : a = x then ⟨y, hy, hax ▸ hxy⟩ else ⟨x, hx, hax⟩
  obtain ⟨b, hb, hab⟩ := hb_ex
  obtain ⟨c, _, hca, hcb, ht⟩ := finset_card_three_third hcard ha hb hab
  exact ⟨b, c, hab, hca.symm, hcb.symm, ht⟩

private lemma bary_nonneg_of_mem_convexHull {a b c x : R2} (hdet : det3Pts a b c ≠ 0)
    (hx : x ∈ convexHull ℝ (({a, b, c} : Finset R2) : Set R2)) :
    0 ≤ bary a b c x ∧ 0 ≤ bary b c a x ∧ 0 ≤ bary c a b x := by
  have hdet1 : det3Pts b c a ≠ 0 := by rw [← det3Pts_cycle a b c]; exact hdet
  have hdet2 : det3Pts c a b ≠ 0 := by rw [det3Pts_cycle c a b]; exact hdet
  refine ⟨bary_ge_of_mem_convexHull a b c ?_ hx,
    bary_ge_of_mem_convexHull b c a ?_ hx, bary_ge_of_mem_convexHull c a b ?_ hx⟩ <;>
  · intro p hp
    rcases (by simpa using hp : p = a ∨ p = b ∨ p = c) with rfl | rfl | rfl <;>
      simp [(bary_self hdet).1, (bary_self hdet).2.1, (bary_self hdet).2.2,
        (bary_self hdet1).1, (bary_self hdet1).2.1, (bary_self hdet1).2.2,
        (bary_self hdet2).1, (bary_self hdet2).2.1, (bary_self hdet2).2.2]

private lemma finset_triple_swap (a b c : R2) : ({a, b, c} : Finset R2) = {b, a, c} := by
  ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset_triple_cycle (a b c : R2) : ({a, b, c} : Finset R2) = {c, a, b} := by
  ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-! ### Section 1: Finite Planar Triangulations and Midpoint Refinement -/

/-- A finite geometric triangulation of a region in $\mathbb{R}^2$: a nonempty finite set of
$3$-vertex faces whose vertices are affinely independent and whose closed triangles meet along
the convex hull of their shared vertices. -/
@[ext]
structure FiniteTriangulation where
  /-- The nonempty finite collection of triangular faces, each given as a `Finset R2`. -/
  faces : Finset (Finset R2)
  /-- There is at least one triangular face. -/
  nonempty_faces : faces.Nonempty
  /-- Every face has exactly three vertices. -/
  card_eq_three : ∀ t ∈ faces, t.card = 3
  /-- The three vertices of every face are affinely independent. -/
  affineIndependent : ∀ t ∈ faces, AffineIndependent ℝ (fun v : t ↦ (v : R2))
  /-- Two faces intersect along the convex hull of their shared vertices. -/
  inter_convexHull : ∀ t₁ ∈ faces, ∀ t₂ ∈ faces,
    convexHull ℝ (t₁ : Set R2) ∩ convexHull ℝ (t₂ : Set R2) =
      convexHull ℝ ((t₁ ∩ t₂ : Finset R2) : Set R2)

/-- The finite set of all vertices appearing in faces of `T`. -/
noncomputable def FiniteTriangulation.vertices (T : FiniteTriangulation) : Finset R2 :=
  T.faces.biUnion id

/-- Definitional unfolding of `FiniteTriangulation.vertices`. -/
theorem FiniteTriangulation.vertices_def (T : FiniteTriangulation) :
    T.vertices = T.faces.biUnion id := rfl

/-- A point belongs to `T.vertices` iff it belongs to some face of `T`. -/
@[simp]
theorem FiniteTriangulation.mem_vertices_iff (T : FiniteTriangulation) (v : R2) :
    v ∈ T.vertices ↔ ∃ t ∈ T.faces, v ∈ t := by
  simp [FiniteTriangulation.vertices]

/-- Nonemptiness of the set of within-face vertex pairs of `T`. -/
theorem FiniteTriangulation.facePairs_nonempty (T : FiniteTriangulation) :
    (T.faces.biUnion fun t ↦ t ×ˢ t).Nonempty := by
  obtain ⟨t, ht⟩ := T.nonempty_faces
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [T.card_eq_three t ht]; omega)
  exact ⟨(u, u), Finset.mem_biUnion.mpr ⟨t, ht, Finset.mk_mem_product hu hu⟩⟩

/-- The mesh diameter of `T`: the maximum Euclidean distance between vertices belonging to a
common face of `T`. -/
noncomputable def FiniteTriangulation.meshDiam (T : FiniteTriangulation) : ℝ :=
  (T.faces.biUnion fun t ↦ t ×ˢ t).sup' T.facePairs_nonempty (fun p ↦ dist p.1 p.2)

/-- Definitional unfolding of `FiniteTriangulation.meshDiam`. -/
theorem FiniteTriangulation.meshDiam_def (T : FiniteTriangulation) :
    T.meshDiam = (T.faces.biUnion fun t ↦ t ×ˢ t).sup' T.facePairs_nonempty
      (fun p ↦ dist p.1 p.2) := rfl

/-- Upper-bound characterization of `FiniteTriangulation.meshDiam`. -/
theorem FiniteTriangulation.meshDiam_le_iff (T : FiniteTriangulation) {r : ℝ} :
    T.meshDiam ≤ r ↔ ∀ t ∈ T.faces, ∀ u ∈ t, ∀ v ∈ t, dist u v ≤ r := by
  simp only [meshDiam_def, Finset.sup'_le_iff, Finset.mem_biUnion, Finset.mem_product]
  exact ⟨fun h t ht u hu v hv ↦ h (u, v) ⟨t, ht, hu, hv⟩,
    fun h ⟨_, _⟩ ⟨t, ht, hu, hv⟩ ↦ h t ht _ hu _ hv⟩

/-- The distance between any two vertices of a common face is at most `T.meshDiam`. -/
theorem FiniteTriangulation.dist_le_meshDiam_of_mem (T : FiniteTriangulation)
    {t : Finset R2} (ht : t ∈ T.faces) {u v : R2} (hu : u ∈ t) (hv : v ∈ t) :
    dist u v ≤ T.meshDiam :=
  (T.meshDiam_le_iff.mp le_rfl) t ht u hu v hv

/-- Every `FiniteTriangulation` has strictly positive mesh diameter. -/
theorem FiniteTriangulation.meshDiam_pos (T : FiniteTriangulation) : 0 < T.meshDiam := by
  obtain ⟨t, ht⟩ := T.nonempty_faces
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by rw [T.card_eq_three t ht]; omega)
  exact lt_of_lt_of_le (dist_pos.mpr huv) (T.dist_le_meshDiam_of_mem ht hu hv)

/-- The corner subtriangle of a face `t` at vertex `v`, formed by `v` and the midpoints of the
edges incident to `v`. -/
noncomputable def cornerSubtriangle (t : Finset R2) (v : R2) : Finset R2 :=
  insert v ((t.erase v).image (fun u ↦ midpoint ℝ v u))

/-- Definitional unfolding of `cornerSubtriangle`. -/
theorem cornerSubtriangle_def (t : Finset R2) (v : R2) :
    cornerSubtriangle t v = insert v ((t.erase v).image (fun u ↦ midpoint ℝ v u)) := rfl

/-- The central subtriangle of a face `t`, formed by the midpoints of all pairs of distinct
vertices in `t`. -/
noncomputable def centerSubtriangle (t : Finset R2) : Finset R2 :=
  t.offDiag.image (fun p ↦ midpoint ℝ p.1 p.2)

/-- Definitional unfolding of `centerSubtriangle`. -/
theorem centerSubtriangle_def (t : Finset R2) :
    centerSubtriangle t = t.offDiag.image (fun p ↦ midpoint ℝ p.1 p.2) := rfl

/-- The four-triangle midpoint refinement of a triangular face `t`. -/
noncomputable def refineFace (t : Finset R2) : Finset (Finset R2) :=
  (t.image (cornerSubtriangle t)) ∪ {centerSubtriangle t}

/-- Definitional unfolding of `refineFace`. -/
theorem refineFace_def (t : Finset R2) :
    refineFace t = (t.image (cornerSubtriangle t)) ∪ {centerSubtriangle t} := rfl

private lemma cornerSubtriangle_triple {a b c : R2} (hab : a ≠ b) (hac : a ≠ c) :
    cornerSubtriangle {a, b, c} a = {a, midpoint ℝ a b, midpoint ℝ a c} := by
  classical
  have herase : ({a, b, c} : Finset R2).erase a = {b, c} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, h⟩ ↦ h.elim (fun h1 ↦ absurd h1 hx) id,
      fun h ↦ h.elim (fun h1 ↦ ⟨h1 ▸ hab.symm, Or.inr (Or.inl h1)⟩)
        (fun h2 ↦ ⟨h2 ▸ hac.symm, Or.inr (Or.inr h2)⟩)⟩
  simp only [cornerSubtriangle_def, herase, Finset.image_insert, Finset.image_singleton]

private lemma centerSubtriangle_triple {a b c : R2} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    centerSubtriangle {a, b, c} = {midpoint ℝ a b, midpoint ℝ a c, midpoint ℝ b c} := by
  classical
  ext x
  simp only [centerSubtriangle_def, Finset.mem_image, Finset.mem_offDiag, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨p, q⟩, ⟨hp, hq, hpq⟩, rfl⟩
    dsimp only at hp hq hpq
    rcases hp with hpa | hpb | hpc <;> rcases hq with hqa | hqb | hqc
    · exact absurd (hpa.trans hqa.symm) hpq
    · rw [hpa, hqb]; exact Or.inl rfl
    · rw [hpa, hqc]; exact Or.inr (Or.inl rfl)
    · rw [hpb, hqa, midpoint_comm]; exact Or.inl rfl
    · exact absurd (hpb.trans hqb.symm) hpq
    · rw [hpb, hqc]; exact Or.inr (Or.inr rfl)
    · rw [hpc, hqa, midpoint_comm]; exact Or.inr (Or.inl rfl)
    · rw [hpc, hqb, midpoint_comm]; exact Or.inr (Or.inr rfl)
    · exact absurd (hpc.trans hqc.symm) hpq
  · rintro (rfl | rfl | rfl)
    · exact ⟨(a, b), ⟨Or.inl rfl, Or.inr (Or.inl rfl), hab⟩, rfl⟩
    · exact ⟨(a, c), ⟨Or.inl rfl, Or.inr (Or.inr rfl), hac⟩, rfl⟩
    · exact ⟨(b, c), ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hbc⟩, rfl⟩

private lemma card_three_of_det3Pts_ne_zero {a b c : R2} (hdet : det3Pts a b c ≠ 0) :
    ({a, b, c} : Finset R2).card = 3 := by
  classical
  obtain ⟨h1, h2, h3⟩ := distinct_of_det3Pts_ne_zero hdet
  rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]

private lemma det3Pts_cornerSubtriangle {a b c : R2} :
    det3Pts a (midpoint ℝ a b) (midpoint ℝ a c) = (1 / 4 : ℝ) * det3Pts a b c := by
  simp only [det3Pts_eq, midpoint_eq_half_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma det3Pts_centerSubtriangle {a b c : R2} :
    det3Pts (midpoint ℝ a b) (midpoint ℝ a c) (midpoint ℝ b c) = -(1 / 4 : ℝ) * det3Pts a b c := by
  simp only [det3Pts_eq, midpoint_eq_half_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma cornerSubtriangle_card_and_indep {t : Finset R2} (hcard : t.card = 3)
    (hind : AffineIndependent ℝ (fun v : t ↦ (v : R2))) {v : R2} (hv : v ∈ t) :
    (cornerSubtriangle t v).card = 3 ∧
      AffineIndependent ℝ (fun p : cornerSubtriangle t v ↦ (p : R2)) := by
  obtain ⟨b, c, hvb, hvc, hbc, rfl⟩ := finset_card_three_complete hcard hv
  have hdet : det3Pts v b c ≠ 0 :=
    det3Pts_ne_zero_of_affineIndependent_triple hind (by simp) (by simp) (by simp) hvb hvc hbc
  have hdet_sub : det3Pts v (midpoint ℝ v b) (midpoint ℝ v c) ≠ 0 := by
    rw [det3Pts_cornerSubtriangle]; exact mul_ne_zero (by norm_num) hdet
  rw [cornerSubtriangle_triple hvb hvc]
  exact ⟨card_three_of_det3Pts_ne_zero hdet_sub,
    affineIndependent_triple_of_det3Pts_ne_zero hdet_sub⟩

private lemma centerSubtriangle_card_and_indep {t : Finset R2} (hcard : t.card = 3)
    (hind : AffineIndependent ℝ (fun v : t ↦ (v : R2))) :
    (centerSubtriangle t).card = 3 ∧
      AffineIndependent ℝ (fun p : centerSubtriangle t ↦ (p : R2)) := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := finset_card_three_exists hcard
  have hdet : det3Pts a b c ≠ 0 :=
    det3Pts_ne_zero_of_affineIndependent_triple hind (by simp) (by simp) (by simp) hab hac hbc
  have hdet_sub : det3Pts (midpoint ℝ a b) (midpoint ℝ a c) (midpoint ℝ b c) ≠ 0 := by
    rw [det3Pts_centerSubtriangle]; exact mul_ne_zero (by norm_num) hdet
  rw [centerSubtriangle_triple hab hac hbc]
  exact ⟨card_three_of_det3Pts_ne_zero hdet_sub,
    affineIndependent_triple_of_det3Pts_ne_zero hdet_sub⟩

private lemma bary_corner_ge {t : Finset R2} (hind : AffineIndependent ℝ (fun v : t ↦ (v : R2)))
    {a b c x : R2} (ht : t = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hx : x ∈ convexHull ℝ (cornerSubtriangle t a : Set R2)) :
    1 / 2 ≤ bary a b c x ∧ 0 ≤ bary b c a x ∧ 0 ≤ bary c a b x := by
  subst ht
  have hdet : det3Pts a b c ≠ 0 :=
    det3Pts_ne_zero_of_affineIndependent_triple hind (by simp) (by simp) (by simp) hab hac hbc
  have hdet1 : det3Pts b c a ≠ 0 := by rw [← det3Pts_cycle a b c]; exact hdet
  have hdet2 : det3Pts c a b ≠ 0 := by rw [det3Pts_cycle c a b]; exact hdet
  rw [cornerSubtriangle_triple hab hac] at hx
  refine ⟨bary_ge_of_mem_convexHull a b c ?_ hx,
    bary_ge_of_mem_convexHull b c a ?_ hx, bary_ge_of_mem_convexHull c a b ?_ hx⟩ <;>
  · intro p hp
    rcases (by simpa using hp : p = a ∨ p = midpoint ℝ a b ∨ p = midpoint ℝ a c) with
      rfl | rfl | rfl <;>
      simp only [bary_midpoint, (bary_self hdet).1, (bary_self hdet).2.1, (bary_self hdet).2.2,
        (bary_self hdet1).1, (bary_self hdet1).2.1, (bary_self hdet1).2.2,
        (bary_self hdet2).1, (bary_self hdet2).2.1, (bary_self hdet2).2.2] <;> norm_num

private lemma bary_center_le {t : Finset R2} (hind : AffineIndependent ℝ (fun v : t ↦ (v : R2)))
    {a b c x : R2} (ht : t = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hx : x ∈ convexHull ℝ (centerSubtriangle t : Set R2)) :
    bary a b c x ≤ 1 / 2 ∧ 0 ≤ bary a b c x := by
  subst ht
  have hdet : det3Pts a b c ≠ 0 :=
    det3Pts_ne_zero_of_affineIndependent_triple hind (by simp) (by simp) (by simp) hab hac hbc
  rw [centerSubtriangle_triple hab hac hbc] at hx
  refine ⟨bary_le_of_mem_convexHull a b c ?_ hx, bary_ge_of_mem_convexHull a b c ?_ hx⟩ <;>
  · intro p hp
    rcases (by simpa using hp :
      p = midpoint ℝ a b ∨ p = midpoint ℝ a c ∨ p = midpoint ℝ b c) with rfl | rfl | rfl <;>
      simp only [bary_midpoint, (bary_self hdet).1, (bary_self hdet).2.1,
        (bary_self hdet).2.2] <;> norm_num

private lemma mem_refineFace_subset_convexHull {t s : Finset R2} (hs : s ∈ refineFace t) :
    (s : Set R2) ⊆ convexHull ℝ (t : Set R2) := by
  intro p hp
  simp only [refineFace_def, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hs
  rcases hs with ⟨v, hv, rfl⟩ | rfl
  · simp only [Finset.mem_coe, cornerSubtriangle_def, Finset.mem_insert, Finset.mem_image,
      Finset.mem_erase] at hp
    rcases hp with rfl | ⟨u, ⟨_, hu⟩, rfl⟩
    · exact subset_convexHull ℝ _ hv
    · rw [midpoint_eq_half_add]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hv) (subset_convexHull ℝ _ hu)
        (by norm_num) (by norm_num) (by norm_num)
  · simp only [Finset.mem_coe, centerSubtriangle_def, Finset.mem_image, Finset.mem_offDiag] at hp
    rcases hp with ⟨⟨u, w⟩, ⟨hu, hw, _⟩, rfl⟩
    rw [midpoint_eq_half_add]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hu) (subset_convexHull ℝ _ hw)
      (by norm_num) (by norm_num) (by norm_num)

private lemma midpoint_mem_cornerSubtriangle {t : Finset R2} {u v : R2}
    (hv : v ∈ t) (huv : u ≠ v) : midpoint ℝ u v ∈ cornerSubtriangle t u := by
  rw [cornerSubtriangle_def]
  exact Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨huv.symm, hv⟩, rfl⟩)

private lemma midpoint_mem_centerSubtriangle {t : Finset R2} {u v : R2}
    (hu : u ∈ t) (hv : v ∈ t) (huv : u ≠ v) : midpoint ℝ u v ∈ centerSubtriangle t := by
  rw [centerSubtriangle_def]
  exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩, rfl⟩

private lemma refineFace_inter_same_face {t : Finset R2} (hcard : t.card = 3)
    (hind : AffineIndependent ℝ (fun v : t ↦ (v : R2))) {s₁ s₂ : Finset R2}
    (hs₁ : s₁ ∈ refineFace t) (hs₂ : s₂ ∈ refineFace t) {x : R2}
    (hx₁ : x ∈ convexHull ℝ (s₁ : Set R2)) (hx₂ : x ∈ convexHull ℝ (s₂ : Set R2)) :
    x ∈ convexHull ℝ ((s₁ ∩ s₂ : Finset R2) : Set R2) := by
  classical
  by_cases heq : s₁ = s₂
  · subst heq; simpa using hx₁
  have hcorner_center : ∀ {u : R2} {s : Finset R2}, u ∈ t → s = cornerSubtriangle t u →
      x ∈ convexHull ℝ (s : Set R2) → x ∈ convexHull ℝ (centerSubtriangle t : Set R2) →
      x ∈ convexHull ℝ ((s ∩ centerSubtriangle t : Finset R2) : Set R2) := by
    intro u s hu hs hxs hxcenter
    subst hs
    obtain ⟨v, w, huv, huw, hvw, rfl⟩ := finset_card_three_complete hcard hu
    have hdet : det3Pts u v w ≠ 0 :=
      det3Pts_ne_zero_of_affineIndependent_triple hind (by simp) (by simp) (by simp) huv huw hvw
    have hb1 := bary_corner_ge hind rfl huv huw hvw hxs
    have hb2 := bary_center_le hind rfl huv huw hvw hxcenter
    have hbu : bary u v w x = 1 / 2 := le_antisymm hb2.1 hb1.1
    have hsum_half : bary v w u x + bary w u v x = 1 / 2 := by linarith [bary_sum_eq_one hdet x]
    have hsum_vw : 2 * bary v w u x + 2 * bary w u v x = 1 := by linarith
    have hcomb : (2 * bary v w u x) • midpoint ℝ u v + (2 * bary w u v x) • midpoint ℝ u w = x := by
      have hc := bary_comb_eq hdet x
      rw [hbu] at hc
      calc
        _ = (bary v w u x + bary w u v x) • u + bary v w u x • v + bary w u v x • w := by
          rw [midpoint_eq_half_add u v, midpoint_eq_half_add u w]; module
        _ = x := by rw [hsum_half]; exact hc
    rw [← hcomb]
    refine (convex_convexHull ℝ _) (subset_convexHull ℝ _ ?_) (subset_convexHull ℝ _ ?_)
      (by linarith [hb1.2.1]) (by linarith [hb1.2.2]) hsum_vw
    · exact Finset.mem_coe.mpr (Finset.mem_inter.mpr
        ⟨midpoint_mem_cornerSubtriangle (by simp) huv,
         midpoint_mem_centerSubtriangle (by simp) (by simp) huv⟩)
    · exact Finset.mem_coe.mpr (Finset.mem_inter.mpr
        ⟨midpoint_mem_cornerSubtriangle (by simp) huw,
         midpoint_mem_centerSubtriangle (by simp) (by simp) huw⟩)
  simp only [refineFace_def, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hs₁ hs₂
  rcases hs₁ with ⟨u, hu, rfl⟩ | rfl
  · rcases hs₂ with ⟨v, hv, rfl⟩ | rfl
    · have huv : u ≠ v := fun h ↦ heq (h ▸ rfl)
      obtain ⟨w, _, hwu, hwv, rfl⟩ := finset_card_three_third hcard hu hv huv
      have hdet : det3Pts u v w ≠ 0 := det3Pts_ne_zero_of_affineIndependent_triple hind
        (by simp) (by simp) (by simp) huv hwu.symm hwv.symm
      have hb1 := bary_corner_ge hind rfl huv hwu.symm hwv.symm hx₁
      have hb2 := bary_corner_ge hind (finset_triple_swap u v w) huv.symm hwv.symm hwu.symm hx₂
      have hb2_v : bary v u w x = bary v w u x := bary_swap_right v w u x
      have hb_u : bary u v w x = 1 / 2 := by linarith [bary_sum_eq_one hdet x, hb1.1, hb2.1, hb2_v]
      have hb_v : bary v w u x = 1 / 2 := by linarith [bary_sum_eq_one hdet x, hb1.1, hb2.1, hb2_v]
      have hb_w : bary w u v x = 0 := by linarith [bary_sum_eq_one hdet x]
      have hxeq : x = midpoint ℝ u v := by
        have hc := bary_comb_eq hdet x
        rw [hb_u, hb_v, hb_w, zero_smul, add_zero, ← midpoint_eq_half_add] at hc; exact hc.symm
      rw [hxeq]
      refine subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨?_, ?_⟩))
      · exact midpoint_mem_cornerSubtriangle (by simp) huv
      · rw [midpoint_comm]; exact midpoint_mem_cornerSubtriangle (by simp) huv.symm
    · exact hcorner_center hu rfl hx₁ hx₂
  · rcases hs₂ with ⟨u, hu, rfl⟩ | rfl
    · rw [Finset.inter_comm]; exact hcorner_center hu rfl hx₂ hx₁
    · exact absurd rfl heq

private lemma vertex_mem_of_mem_convexHull_refineFace {t s : Finset R2} (hcard : t.card = 3)
    (hind : AffineIndependent ℝ (fun v : t ↦ (v : R2))) (hs : s ∈ refineFace t)
    {u : R2} (hu : u ∈ t) (hx : u ∈ convexHull ℝ (s : Set R2)) : u ∈ s := by
  obtain ⟨v, w, huv, huw, hvw, rfl⟩ := finset_card_three_complete hcard hu
  have hdet : det3Pts u v w ≠ 0 :=
    det3Pts_ne_zero_of_affineIndependent_triple hind (by simp) (by simp) (by simp) huv huw hvw
  have hdet' : det3Pts v u w ≠ 0 := by rw [det3Pts_swap_left]; exact neg_ne_zero.mpr hdet
  have hdet'' : det3Pts w u v ≠ 0 := by rw [det3Pts_cycle w u v]; exact hdet
  simp only [refineFace_def, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hs
  rcases hs with ⟨p, hp, rfl⟩ | rfl
  · rcases (by simpa using hp : p = u ∨ p = v ∨ p = w) with hpu | hpv | hpw
    · rw [hpu, cornerSubtriangle_def]; exact Finset.mem_insert_self _ _
    · rw [hpv] at hx
      linarith [(bary_self hdet').2.1,
        (bary_corner_ge hind (finset_triple_swap u v w) huv.symm hvw huw hx).1]
    · rw [hpw] at hx
      linarith [(bary_self hdet'').2.1,
        (bary_corner_ge hind (finset_triple_cycle u v w) huw.symm hvw.symm huv hx).1]
  · linarith [(bary_self hdet).1, (bary_center_le hind rfl huv huw hvw hx).1]

private lemma edge_mem_convexHull_refineFace {t s : Finset R2} (hcard : t.card = 3)
    (hind : AffineIndependent ℝ (fun v : t ↦ (v : R2))) (hs : s ∈ refineFace t)
    {u v : R2} (hu : u ∈ t) (hv : v ∈ t) (huv : u ≠ v) {a b : ℝ} (hab : a + b = 1)
    (hx : a • u + b • v ∈ convexHull ℝ (s : Set R2)) :
    (a = 1 / 2 → midpoint ℝ u v ∈ s) ∧
      (1 / 2 < a → u ∈ s ∧ midpoint ℝ u v ∈ s) ∧
      (1 / 2 < b → v ∈ s ∧ midpoint ℝ u v ∈ s) := by
  obtain ⟨w, _, hwu, hwv, rfl⟩ := finset_card_three_third hcard hu hv huv
  have hdet : det3Pts u v w ≠ 0 := det3Pts_ne_zero_of_affineIndependent_triple hind
    (by simp) (by simp) (by simp) huv hwu.symm hwv.symm
  have hdet' : det3Pts v u w ≠ 0 := by rw [det3Pts_swap_left]; exact neg_ne_zero.mpr hdet
  have hdet'' : det3Pts w u v ≠ 0 := by rw [det3Pts_cycle w u v]; exact hdet
  have hba : bary u v w (a • u + b • v) = a := by
    have h0 : a • u + b • v + (0 : ℝ) • w = a • u + b • v := by simp
    rw [← h0]; exact bary_comb_coeff hdet (by linarith)
  have hbb : bary v u w (a • u + b • v) = b := by
    have h0 : b • v + a • u + (0 : ℝ) • w = a • u + b • v := by module
    rw [← h0]; exact bary_comb_coeff hdet' (by linarith)
  have hbw : bary w u v (a • u + b • v) = 0 := by
    have h0 : (0 : ℝ) • w + a • u + b • v = a • u + b • v := by simp
    rw [← h0]; exact bary_comb_coeff hdet'' (by linarith)
  simp only [refineFace_def, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hs
  rcases hs with ⟨p, hp, rfl⟩ | rfl
  · rcases (by simpa using hp : p = u ∨ p = v ∨ p = w) with hpu | hpv | hpw
    · rw [hpu]
      have hge := (bary_corner_ge hind rfl huv hwu.symm hwv.symm (hpu ▸ hx)).1
      refine ⟨fun _ ↦ midpoint_mem_cornerSubtriangle (by simp) huv,
        fun _ ↦ ⟨by rw [cornerSubtriangle_def]; exact Finset.mem_insert_self _ _,
          midpoint_mem_cornerSubtriangle (by simp) huv⟩,
        fun hgt ↦ absurd (by linarith : a < 1 / 2) (not_lt.mpr (hba ▸ hge))⟩
    · rw [hpv]
      have hge := (bary_corner_ge hind (finset_triple_swap u v w)
        huv.symm hwv.symm hwu.symm (hpv ▸ hx)).1
      refine ⟨fun _ ↦ by
          rw [midpoint_comm]; exact midpoint_mem_cornerSubtriangle (by simp) huv.symm,
        fun hgt ↦ absurd (by linarith : b < 1 / 2) (not_lt.mpr (hbb ▸ hge)),
        fun _ ↦ ⟨by rw [cornerSubtriangle_def]; exact Finset.mem_insert_self _ _,
          by rw [midpoint_comm]; exact midpoint_mem_cornerSubtriangle (by simp) huv.symm⟩⟩
    · rw [hpw]
      have hge := (bary_corner_ge hind (finset_triple_cycle u v w) hwu hwv huv (hpw ▸ hx)).1
      linarith [hbw, hge]
  · have ha_le := (bary_center_le hind rfl huv hwu.symm hwv.symm hx).1
    have hb_le := (bary_center_le hind (finset_triple_swap u v w) huv.symm hwv.symm hwu.symm hx).1
    refine ⟨fun _ ↦ midpoint_mem_centerSubtriangle (by simp) (by simp) huv,
      fun hgt ↦ absurd hgt (not_lt.mpr (hba ▸ ha_le)),
      fun hgt ↦ absurd hgt (not_lt.mpr (hbb ▸ hb_le))⟩

private lemma refineFace_inter_diff_face {T : FiniteTriangulation} {t₁ t₂ s₁ s₂ : Finset R2}
    (ht₁ : t₁ ∈ T.faces) (ht₂ : t₂ ∈ T.faces) (hteq : t₁ ≠ t₂)
    (hst₁ : s₁ ∈ refineFace t₁) (hst₂ : s₂ ∈ refineFace t₂) {x : R2}
    (hx₁ : x ∈ convexHull ℝ (s₁ : Set R2)) (hx₂ : x ∈ convexHull ℝ (s₂ : Set R2)) :
    x ∈ convexHull ℝ ((s₁ ∩ s₂ : Finset R2) : Set R2) := by
  classical
  have hxt₁ : x ∈ convexHull ℝ (t₁ : Set R2) :=
    (convex_convexHull ℝ _).convexHull_subset_iff.mpr (mem_refineFace_subset_convexHull hst₁) hx₁
  have hxt₂ : x ∈ convexHull ℝ (t₂ : Set R2) :=
    (convex_convexHull ℝ _).convexHull_subset_iff.mpr (mem_refineFace_subset_convexHull hst₂) hx₂
  have hxinter : x ∈ convexHull ℝ ((t₁ ∩ t₂ : Finset R2) : Set R2) := by
    rw [← T.inter_convexHull t₁ ht₁ t₂ ht₂]; exact ⟨hxt₁, hxt₂⟩
  have hlt : (t₁ ∩ t₂).card < 3 := by
    have hle : (t₁ ∩ t₂).card ≤ t₁.card := Finset.card_le_card Finset.inter_subset_left
    rw [T.card_eq_three t₁ ht₁] at hle
    refine lt_of_le_of_ne hle fun h3 ↦ hteq ?_
    exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [h3, T.card_eq_three t₁ ht₁])).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by rw [h3, T.card_eq_three t₂ ht₂]))
  have hpos : 0 < (t₁ ∩ t₂).card := by
    by_contra h0
    have hem : t₁ ∩ t₂ = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hem, Finset.coe_empty, convexHull_empty] at hxinter; exact hxinter
  interval_cases hcard : (t₁ ∩ t₂).card
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
    rw [hu, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxinter
    have hu₁ : u ∈ t₁ := Finset.mem_of_mem_inter_left (hu ▸ Finset.mem_singleton_self u)
    have hu₂ : u ∈ t₂ := Finset.mem_of_mem_inter_right (hu ▸ Finset.mem_singleton_self u)
    rw [hxinter] at hx₁ hx₂ ⊢
    exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_inter.mpr
      ⟨vertex_mem_of_mem_convexHull_refineFace (T.card_eq_three t₁ ht₁)
        (T.affineIndependent t₁ ht₁) hst₁ hu₁ hx₁,
       vertex_mem_of_mem_convexHull_refineFace (T.card_eq_three t₂ ht₂)
        (T.affineIndependent t₂ ht₂) hst₂ hu₂ hx₂⟩))
  · obtain ⟨u, v, huv, hp⟩ := Finset.card_eq_two.mp hcard
    rw [hp] at hxinter
    obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.mp hxinter
    have hu₁ : u ∈ t₁ := Finset.mem_of_mem_inter_left (hp ▸ Finset.mem_insert_self _ _)
    have hv₁ : v ∈ t₁ :=
      Finset.mem_of_mem_inter_left (hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hu₂ : u ∈ t₂ := Finset.mem_of_mem_inter_right (hp ▸ Finset.mem_insert_self _ _)
    have hv₂ : v ∈ t₂ :=
      Finset.mem_of_mem_inter_right (hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have ha : 0 ≤ w u := hw0 u (by simp)
    have hb : 0 ≤ w v := hw0 v (by simp)
    have hab : w u + w v = 1 := by simpa [Finset.sum_pair huv] using hw1
    have hxab : w u • u + w v • v = x := by simpa [Finset.sum_pair huv] using hwx
    rw [← hxab] at hx₁ hx₂ ⊢
    have hres₁ := edge_mem_convexHull_refineFace (T.card_eq_three t₁ ht₁)
      (T.affineIndependent t₁ ht₁) hst₁ hu₁ hv₁ huv hab hx₁
    have hres₂ := edge_mem_convexHull_refineFace (T.card_eq_three t₂ ht₂)
      (T.affineIndependent t₂ ht₂) hst₂ hu₂ hv₂ huv hab hx₂
    have hside : ∀ (p q : R2) {α β : ℝ}, p ∈ s₁ → p ∈ s₂ →
        midpoint ℝ p q ∈ s₁ → midpoint ℝ p q ∈ s₂ →
        α + β = 1 → 0 ≤ α → 1 / 2 < β →
        α • q + β • p ∈ convexHull ℝ ((s₁ ∩ s₂ : Finset R2) : Set R2) := by
      intro p q α β hp₁ hp₂ hm₁ hm₂ hab' hα hβ
      have hl : 2 * β - 1 + α = β := by linarith
      have hcomb : (2 * β - 1) • p + (2 * α) • midpoint ℝ p q = α • q + β • p := by
        rw [midpoint_eq_half_add]; calc
          _ = α • q + (2 * β - 1 + α) • p := by module
          _ = α • q + β • p := by rw [hl]
      rw [← hcomb]
      exact (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hp₁, hp₂⟩)))
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hm₁, hm₂⟩)))
        (by linarith) (by linarith) (by linarith)
    rcases lt_trichotomy (w u) (1 / 2) with _ | heq' | hgt
    · have hgtb : 1 / 2 < w v := by linarith
      have hm₁ : midpoint ℝ v u ∈ s₁ := by rw [midpoint_comm]; exact (hres₁.2.2 hgtb).2
      have hm₂ : midpoint ℝ v u ∈ s₂ := by rw [midpoint_comm]; exact (hres₂.2.2 hgtb).2
      exact hside v u (hres₁.2.2 hgtb).1 (hres₂.2.2 hgtb).1 hm₁ hm₂ hab ha hgtb
    · have hwb : w v = 1 / 2 := by linarith
      rw [heq', hwb, ← midpoint_eq_half_add]
      exact subset_convexHull ℝ _ (Finset.mem_coe.mpr
        (Finset.mem_inter.mpr ⟨hres₁.1 heq', hres₂.1 heq'⟩))
    · rw [add_comm (w u • u)]
      exact hside u v (hres₁.2.1 hgt).1 (hres₂.2.1 hgt).1 (hres₁.2.1 hgt).2 (hres₂.2.1 hgt).2
        (add_comm (w u) (w v) ▸ hab) hb hgt

private lemma refineFace_card_and_indep {t s : Finset R2} (hcard : t.card = 3)
    (hind : AffineIndependent ℝ (fun v : t ↦ (v : R2))) (hs : s ∈ refineFace t) :
    s.card = 3 ∧ AffineIndependent ℝ (fun p : s ↦ (p : R2)) := by
  simp only [refineFace_def, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hs
  rcases hs with ⟨v, hv, rfl⟩ | rfl
  · exact cornerSubtriangle_card_and_indep hcard hind hv
  · exact centerSubtriangle_card_and_indep hcard hind

/-- One step of $1$-to-$4$ midpoint refinement of a `FiniteTriangulation`. -/
noncomputable def refineMesh (T : FiniteTriangulation) : FiniteTriangulation where
  faces := T.faces.biUnion refineFace
  nonempty_faces := by
    obtain ⟨t, ht⟩ := T.nonempty_faces
    exact ⟨centerSubtriangle t, Finset.mem_biUnion.mpr
      ⟨t, ht, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩⟩
  card_eq_three := by
    intro s hs; obtain ⟨t, ht, hst⟩ := Finset.mem_biUnion.mp hs
    exact (refineFace_card_and_indep (T.card_eq_three t ht) (T.affineIndependent t ht) hst).1
  affineIndependent := by
    intro s hs; obtain ⟨t, ht, hst⟩ := Finset.mem_biUnion.mp hs
    exact (refineFace_card_and_indep (T.card_eq_three t ht) (T.affineIndependent t ht) hst).2
  inter_convexHull := by
    classical
    intro s₁ hs₁ s₂ hs₂
    refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono Finset.inter_subset_left)
      (convexHull_mono Finset.inter_subset_right))
    intro x ⟨hx₁, hx₂⟩
    obtain ⟨t₁, ht₁, hst₁⟩ := Finset.mem_biUnion.mp hs₁
    obtain ⟨t₂, ht₂, hst₂⟩ := Finset.mem_biUnion.mp hs₂
    by_cases hteq : t₁ = t₂
    · subst hteq; exact refineFace_inter_same_face (T.card_eq_three t₁ ht₁)
        (T.affineIndependent t₁ ht₁) hst₁ hst₂ hx₁ hx₂
    · exact refineFace_inter_diff_face ht₁ ht₂ hteq hst₁ hst₂ hx₁ hx₂

/-- The faces of `refineMesh T` are the union of `refineFace t` over `t ∈ T.faces`. -/
@[simp]
theorem refineMesh_faces (T : FiniteTriangulation) :
    (refineMesh T).faces = T.faces.biUnion refineFace := rfl

/-- Membership characterization for faces of `refineMesh T`. -/
theorem mem_refineMesh_faces_iff (T : FiniteTriangulation) (s : Finset R2) :
    s ∈ (refineMesh T).faces ↔ ∃ t ∈ T.faces, s ∈ refineFace t := by
  simp [refineMesh_faces]

/-- Iterated midpoint refinement `iterRefine T k` after `k` steps. -/
noncomputable def iterRefine (T : FiniteTriangulation) : ℕ → FiniteTriangulation
  | 0 => T
  | k + 1 => refineMesh (iterRefine T k)

/-- Zero-step midpoint refinement returns `T`. -/
@[simp]
theorem iterRefine_zero (T : FiniteTriangulation) : iterRefine T 0 = T := rfl

/-- One-step recurrence for `iterRefine`. -/
@[simp]
theorem iterRefine_succ (T : FiniteTriangulation) (k : ℕ) :
    iterRefine T (k + 1) = refineMesh (iterRefine T k) := rfl

/-- Every vertex of `T` remains a vertex of `refineMesh T`. -/
theorem vertices_subset_refineMesh (T : FiniteTriangulation) :
    T.vertices ⊆ (refineMesh T).vertices := by
  intro v hv
  obtain ⟨t, ht, hvt⟩ := (T.mem_vertices_iff v).mp hv
  refine ((refineMesh T).mem_vertices_iff v).mpr ⟨cornerSubtriangle t v, ?_, ?_⟩
  · exact (mem_refineMesh_faces_iff T _).mpr
      ⟨t, ht, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hvt)⟩
  · rw [cornerSubtriangle_def]; exact Finset.mem_insert_self _ _

/-- Every vertex of `iterRefine T k` remains a vertex of `iterRefine T (k + 1)`. -/
theorem vertices_subset_iterRefine_succ (T : FiniteTriangulation) (k : ℕ) :
    (iterRefine T k).vertices ⊆ (iterRefine T (k + 1)).vertices :=
  vertices_subset_refineMesh (iterRefine T k)

private lemma mem_cornerSubtriangle_exists_midpoint {t : Finset R2} {v p : R2}
    (hv : v ∈ t) (hp : p ∈ cornerSubtriangle t v) : ∃ u ∈ t, p = midpoint ℝ v u := by
  rw [cornerSubtriangle_def, Finset.mem_insert, Finset.mem_image] at hp
  rcases hp with hpf | ⟨u, hu, hpf⟩
  · exact ⟨v, hv, hpf ▸ (midpoint_self ℝ v).symm⟩
  · exact ⟨u, (Finset.mem_erase.mp hu).2, hpf.symm⟩

private lemma two_pair_inter_nonempty_of_card_three {t : Finset R2} (hcard : t.card = 3)
    {a₁ b₁ a₂ b₂ : R2} (ha₁ : a₁ ∈ t) (hb₁ : b₁ ∈ t) (h₁ : a₁ ≠ b₁)
    (ha₂ : a₂ ∈ t) (hb₂ : b₂ ∈ t) (h₂ : a₂ ≠ b₂) :
    ∃ c ∈ t, (c = a₁ ∨ c = b₁) ∧ (c = a₂ ∨ c = b₂) := by
  classical
  have hs₁ : ({a₁, b₁} : Finset R2) ⊆ t := by simp [Finset.insert_subset_iff, ha₁, hb₁]
  have hs₂ : ({a₂, b₂} : Finset R2) ⊆ t := by simp [Finset.insert_subset_iff, ha₂, hb₂]
  have hne : (({a₁, b₁} : Finset R2) ∩ {a₂, b₂}).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have := Finset.card_union_add_card_inter ({a₁, b₁} : Finset R2) {a₂, b₂}
    rw [hem, Finset.card_empty, add_zero, Finset.card_pair h₁, Finset.card_pair h₂] at this
    have hle := Finset.card_le_card (Finset.union_subset hs₁ hs₂); omega
  obtain ⟨c, hc⟩ := hne; obtain ⟨hc1, hc2⟩ := Finset.mem_inter.mp hc
  exact ⟨c, hs₁ hc1, by simpa using hc1, by simpa using hc2⟩

private lemma dist_midpoint_le_half_sum (u p q : R2) :
    dist u (midpoint ℝ p q) ≤ (1 / 2 : ℝ) * dist u p + (1 / 2 : ℝ) * dist u q := by
  have hsub : u - midpoint ℝ p q = (1 / 2 : ℝ) • (u - p) + (1 / 2 : ℝ) • (u - q) := by
    rw [midpoint_eq_half_add]; ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  calc
    dist u (midpoint ℝ p q) = ‖u - midpoint ℝ p q‖ := dist_eq_norm u _
    _ = ‖(1 / 2 : ℝ) • (u - p) + (1 / 2 : ℝ) • (u - q)‖ := by rw [hsub]
    _ ≤ ‖(1 / 2 : ℝ) • (u - p)‖ + ‖(1 / 2 : ℝ) • (u - q)‖ := norm_add_le _ _
    _ = (1 / 2 : ℝ) * dist u p + (1 / 2 : ℝ) * dist u q := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num), dist_eq_norm, dist_eq_norm]

/-- One step of midpoint refinement halves the mesh diameter. -/
theorem meshDiam_refineMesh (T : FiniteTriangulation) :
    (refineMesh T).meshDiam = (1 / 2 : ℝ) * T.meshDiam := by
  refine le_antisymm ?_ ?_
  · rw [FiniteTriangulation.meshDiam_le_iff]
    intro s hs p hp q hq
    obtain ⟨t, ht, hst⟩ := (mem_refineMesh_faces_iff T s).mp hs
    simp only [refineFace_def, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hst
    rcases hst with ⟨v, hv, rfl⟩ | rfl
    · obtain ⟨u₁, hu₁, rfl⟩ := mem_cornerSubtriangle_exists_midpoint hv hp
      obtain ⟨u₂, hu₂, rfl⟩ := mem_cornerSubtriangle_exists_midpoint hv hq
      rw [dist_midpoint_midpoint_same_left]
      exact mul_le_mul_of_nonneg_left (T.dist_le_meshDiam_of_mem ht hu₁ hu₂) (by norm_num)
    · rw [centerSubtriangle_def, Finset.mem_image] at hp hq
      obtain ⟨⟨a₁, b₁⟩, h1, rfl⟩ := hp; obtain ⟨⟨a₂, b₂⟩, h2, rfl⟩ := hq
      rw [Finset.mem_offDiag] at h1 h2
      obtain ⟨c, _, hc₁, hc₂⟩ := two_pair_inter_nonempty_of_card_three (T.card_eq_three t ht)
        h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2
      obtain ⟨d₁, hd₁, hmid₁⟩ : ∃ d₁ ∈ t, midpoint ℝ a₁ b₁ = midpoint ℝ c d₁ :=
        hc₁.elim (fun h ↦ ⟨b₁, h1.2.1, h ▸ rfl⟩) (fun h ↦ ⟨a₁, h1.1, h ▸ midpoint_comm _ _⟩)
      obtain ⟨d₂, hd₂, hmid₂⟩ : ∃ d₂ ∈ t, midpoint ℝ a₂ b₂ = midpoint ℝ c d₂ :=
        hc₂.elim (fun h ↦ ⟨b₂, h2.2.1, h ▸ rfl⟩) (fun h ↦ ⟨a₂, h2.1, h ▸ midpoint_comm _ _⟩)
      rw [hmid₁, hmid₂, dist_midpoint_midpoint_same_left]
      exact mul_le_mul_of_nonneg_left (T.dist_le_meshDiam_of_mem ht hd₁ hd₂) (by norm_num)
  · have hle : T.meshDiam ≤ 2 * (refineMesh T).meshDiam := by
      rw [FiniteTriangulation.meshDiam_le_iff]
      intro t ht u hu v hv
      have hs : cornerSubtriangle t u ∈ (refineMesh T).faces :=
        (mem_refineMesh_faces_iff T _).mpr
          ⟨t, ht, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)⟩
      have hu_s : u ∈ cornerSubtriangle t u := by
        rw [cornerSubtriangle_def]; exact Finset.mem_insert_self _ _
      have hm_s : midpoint ℝ u v ∈ cornerSubtriangle t u :=
        if huv : u = v then huv ▸ (midpoint_self ℝ u).symm ▸ hu_s
        else midpoint_mem_cornerSubtriangle hv huv
      have hd := (refineMesh T).dist_le_meshDiam_of_mem hs hu_s hm_s
      rw [dist_left_midpoint_eq] at hd; linarith
    linarith

/-- After `k` midpoint refinements, the mesh diameter scales by `(2⁻¹) ^ k`. -/
theorem meshDiam_iterRefine (T : FiniteTriangulation) (k : ℕ) :
    (iterRefine T k).meshDiam = (2⁻¹ : ℝ) ^ k * T.meshDiam := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterRefine_succ, meshDiam_refineMesh, ih]; norm_num [pow_succ]; ring

private lemma mem_refineFace_decomp {s' s : Finset R2} (hss' : s' ∈ refineFace s) {v : R2}
    (hv : v ∈ s') : v ∈ s ∨ ∃ p ∈ s, ∃ q ∈ s, v = midpoint ℝ p q := by
  simp only [refineFace_def, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hss'
  rcases hss' with ⟨p, hp, hsp⟩ | hsc
  · rw [← hsp, cornerSubtriangle_def, Finset.mem_insert, Finset.mem_image] at hv
    rcases hv with hvp | ⟨q, hq, hvq⟩
    · exact Or.inl (hvp ▸ hp)
    · exact Or.inr ⟨p, hp, q, (Finset.mem_erase.mp hq).2, hvq.symm⟩
  · rw [hsc, centerSubtriangle_def, Finset.mem_image] at hv
    obtain ⟨⟨p, q⟩, hpq, hvpq⟩ := hv; rw [Finset.mem_offDiag] at hpq
    exact Or.inr ⟨p, hpq.1, q, hpq.2.1, hvpq.symm⟩

private lemma iterRefine_face_barycentric (T : FiniteTriangulation) (k : ℕ) :
    ∀ s ∈ (iterRefine T k).faces, ∃ t ∈ T.faces, ∀ v ∈ s,
      ∃ n : R2 → ℕ, ∑ u ∈ t, n u = 2 ^ k ∧ v = ∑ u ∈ t, ((n u : ℝ) / (2 : ℝ) ^ k) • u := by
  classical
  induction k with
  | zero =>
    intro s hs; refine ⟨s, hs, fun v hv ↦ ⟨fun u ↦ if u = v then 1 else 0, ?_, ?_⟩⟩ <;>
      simp [Finset.sum_ite_eq', hv]
  | succ k ih =>
    intro s' hs'
    obtain ⟨s, hs, hss'⟩ := (mem_refineMesh_faces_iff (iterRefine T k) s').mp hs'
    obtain ⟨t, ht, hface⟩ := ih s hs
    refine ⟨t, ht, fun v hv ↦ ?_⟩
    rcases mem_refineFace_decomp hss' hv with hvs | ⟨p, hp, q, hq, hvmid⟩
    · obtain ⟨nv, hnv_sum, hnv_val⟩ := hface v hvs
      refine ⟨fun u ↦ 2 * nv u, by rw [← Finset.mul_sum, hnv_sum, pow_succ'], ?_⟩
      conv_lhs => rw [hnv_val]
      refine Finset.sum_congr rfl fun u _ ↦ ?_; congr 1; push_cast; rw [pow_succ']; ring
    · obtain ⟨np, hnp_sum, hnp_val⟩ := hface p hp
      obtain ⟨nq, hnq_sum, hnq_val⟩ := hface q hq
      refine ⟨fun u ↦ np u + nq u,
        by rw [Finset.sum_add_distrib, hnp_sum, hnq_sum, ← two_mul, ← pow_succ'], ?_⟩
      rw [hvmid, midpoint_eq_half_add, hnp_val, hnq_val, Finset.smul_sum, Finset.smul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [smul_smul, smul_smul, ← add_smul]; congr 1; push_cast; rw [pow_succ']; ring

/-- Every vertex of `iterRefine T k` is a dyadic barycentric combination (with denominator `2 ^ k`)
of the vertices of a single face `t ∈ T.faces`, and lies in `convexHull ℝ (t : Set R2)`. -/
theorem exists_face_barycentric_of_mem_iterRefine (T : FiniteTriangulation) (k : ℕ) {v : R2}
    (hv : v ∈ (iterRefine T k).vertices) :
    ∃ t ∈ T.faces, ∃ n : R2 → ℕ,
      ∑ u ∈ t, n u = 2 ^ k ∧
      v = ∑ u ∈ t, ((n u : ℝ) / (2 : ℝ) ^ k) • u ∧
      v ∈ convexHull ℝ (t : Set R2) := by
  obtain ⟨s, hs, hvs⟩ := ((iterRefine T k).mem_vertices_iff v).mp hv
  obtain ⟨t, ht, hface⟩ := iterRefine_face_barycentric T k s hs
  obtain ⟨n, hnsum, hnval⟩ := hface v hvs
  refine ⟨t, ht, n, hnsum, hnval, ?_⟩
  rw [hnval]; refine (Finset.mem_convexHull').mpr ⟨fun u ↦ (n u : ℝ) / (2 : ℝ) ^ k, ?_, ?_, rfl⟩
  · intro u _; positivity
  · rw [← Finset.sum_div]
    have hsumR : (∑ u ∈ t, (n u : ℝ)) = (2 : ℝ) ^ k := by exact_mod_cast hnsum
    rw [hsumR, div_self (pow_ne_zero k (by norm_num))]

/-- All vertices of every iterated midpoint refinement remain in the convex hull of `T.vertices`. -/
theorem iterRefine_vertices_subset_convexHull (T : FiniteTriangulation) (k : ℕ) :
    ((iterRefine T k).vertices : Set R2) ⊆ convexHull ℝ (T.vertices : Set R2) := by
  intro v hv
  obtain ⟨t, ht, _, _, _, hv_hull⟩ := exists_face_barycentric_of_mem_iterRefine T k hv
  exact convexHull_mono (fun u hu ↦ Finset.mem_coe.mpr ((T.mem_vertices_iff u).mpr ⟨t, ht, hu⟩))
    hv_hull

/-- Every vertex of `iterRefine T (k + 1)` lies within distance `(iterRefine T k).meshDiam` of all
three vertices of some face `t ∈ (iterRefine T k).faces`. -/
theorem exists_face_close_of_mem_iterRefine_succ (T : FiniteTriangulation) (k : ℕ) {vHat : R2}
    (hv : vHat ∈ (iterRefine T (k + 1)).vertices) :
    ∃ t ∈ (iterRefine T k).faces, ∀ u ∈ t, dist u vHat ≤ (iterRefine T k).meshDiam := by
  obtain ⟨s, hs, hvs⟩ := ((iterRefine T (k + 1)).mem_vertices_iff vHat).mp hv
  rw [iterRefine_succ, mem_refineMesh_faces_iff] at hs
  obtain ⟨t, ht, hst⟩ := hs
  refine ⟨t, ht, fun u hu ↦ ?_⟩
  rcases mem_refineFace_decomp hst hvs with hvt | ⟨p, hp, q, hq, rfl⟩
  · exact (iterRefine T k).dist_le_meshDiam_of_mem ht hu hvt
  · calc
      dist u (midpoint ℝ p q) ≤ (1 / 2 : ℝ) * dist u p + (1 / 2 : ℝ) * dist u q :=
        dist_midpoint_le_half_sum u p q
      _ ≤ (1 / 2 : ℝ) * (iterRefine T k).meshDiam + (1 / 2 : ℝ) * (iterRefine T k).meshDiam := by
        gcongr <;> exact (iterRefine T k).dist_le_meshDiam_of_mem ht hu ‹_›
      _ = (iterRefine T k).meshDiam := by ring

/-- The unit right triangle `{mkR2 0 0, mkR2 1 0, mkR2 0 1}` as a `FiniteTriangulation`. -/
noncomputable def unitRightTriangulation : FiniteTriangulation where
  faces := {({mkR2 0 0, mkR2 1 0, mkR2 0 1} : Finset R2)}
  nonempty_faces := Finset.singleton_nonempty _
  card_eq_three := by
    intro t ht; rw [Finset.mem_singleton] at ht; subst ht
    exact card_three_of_det3Pts_ne_zero (by rw [det3Pts_eq]; simp)
  affineIndependent := by
    intro t ht; rw [Finset.mem_singleton] at ht; subst ht
    exact affineIndependent_triple_of_det3Pts_ne_zero (by rw [det3Pts_eq]; simp)
  inter_convexHull := by
    intro t₁ ht₁ t₂ ht₂; rw [Finset.mem_singleton] at ht₁ ht₂; subst ht₁ ht₂; simp

/-- The two-triangle triangulation of the unit square `[0, 1]^2` split along the diagonal
`(0, 0)-(1, 1)`. -/
noncomputable def unitSquareTriangulation : FiniteTriangulation where
  faces := {({mkR2 0 0, mkR2 1 0, mkR2 1 1} : Finset R2),
    ({mkR2 0 0, mkR2 0 1, mkR2 1 1} : Finset R2)}
  nonempty_faces := Finset.insert_nonempty _ _
  card_eq_three := by
    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> exact card_three_of_det3Pts_ne_zero (by rw [det3Pts_eq]; simp)
  affineIndependent := by
    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;>
      exact affineIndependent_triple_of_det3Pts_ne_zero (by rw [det3Pts_eq]; simp)
  inter_convexHull := by
    classical
    let t₁ : Finset R2 := {mkR2 0 0, mkR2 1 0, mkR2 1 1}
    let t₂ : Finset R2 := {mkR2 0 0, mkR2 0 1, mkR2 1 1}
    have hdet₁ : det3Pts (mkR2 0 0) (mkR2 1 0) (mkR2 1 1) ≠ 0 := by rw [det3Pts_eq]; simp
    have hdet₂ : det3Pts (mkR2 0 0) (mkR2 0 1) (mkR2 1 1) ≠ 0 := by rw [det3Pts_eq]; simp
    have h12 : convexHull ℝ (t₁ : Set R2) ∩ convexHull ℝ (t₂ : Set R2) =
        convexHull ℝ ((t₁ ∩ t₂ : Finset R2) : Set R2) := by
      refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono Finset.inter_subset_left)
        (convexHull_mono Finset.inter_subset_right))
      intro p ⟨hp1, hp2⟩
      have hb1 := bary_nonneg_of_mem_convexHull hdet₁ hp1
      have hb2 := bary_nonneg_of_mem_convexHull hdet₂ hp2
      have h10 : p 1 ≤ p 0 := by
        have h := hb1.2.1; simp only [bary, det3Pts_eq, mkR2_apply_zero, mkR2_apply_one] at h
        norm_num at h; linarith
      have h01 : p 0 ≤ p 1 := by
        have h := hb2.2.1; simp only [bary, det3Pts_eq, mkR2_apply_zero, mkR2_apply_one] at h
        norm_num at h; linarith
      have hp0_ge : 0 ≤ p 0 := by
        have h := hb2.2.2; simp only [bary, det3Pts_eq, mkR2_apply_zero, mkR2_apply_one] at h
        norm_num at h; linarith
      have hp0_le : p 0 ≤ 1 := by
        have h := hb1.1; simp only [bary, det3Pts_eq, mkR2_apply_zero, mkR2_apply_one] at h
        norm_num at h; linarith
      have hpeq : (1 - p 0) • mkR2 0 0 + p 0 • mkR2 1 1 = p := by
        ext i; fin_cases i <;> [simp; (simp; linarith)]
      rw [← hpeq]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp [t₁, t₂]))
        (subset_convexHull ℝ _ (by simp [t₁, t₂])) (by linarith) hp0_ge (by linarith)
    intro s₁ hs₁ s₂ hs₂; simp only [Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
    · simp
    · exact h12
    · rw [Set.inter_comm, Finset.inter_comm]; exact h12
    · simp

/-! ### Section 2: L-Ball Subdivision Scheme -/

/-- The $L$-ball stencil around `vHat` at refinement level `k` in vertex set `V`. -/
noncomputable def lBallStencil (V : Finset R2) (L : ℝ) (k : ℕ) (vHat : R2) : Finset R2 :=
  V.filter (fun v ↦ dist v vHat < (2⁻¹ : ℝ) ^ k * L)

/-- Definitional unfolding of `lBallStencil`. -/
theorem lBallStencil_def (V : Finset R2) (L : ℝ) (k : ℕ) (vHat : R2) :
    lBallStencil V L k vHat = V.filter (fun v ↦ dist v vHat < (2⁻¹ : ℝ) ^ k * L) := rfl

/-- Membership characterization of `lBallStencil`. -/
@[simp]
theorem mem_lBallStencil_iff (V : Finset R2) (L : ℝ) (k : ℕ) (vHat v : R2) :
    v ∈ lBallStencil V L k vHat ↔ v ∈ V ∧ dist v vHat < (2⁻¹ : ℝ) ^ k * L := by
  simp [lBallStencil]

/-- Normalized distance weight associated with weight function `W`, bandwidth `L`, level `k`,
evaluation point `vHat`, and stencil point `v`. -/
noncomputable def lBallWeight (W : ℝ → ℝ) (L : ℝ) (k : ℕ) (vHat v : R2) : ℝ :=
  W (dist v vHat / ((2⁻¹ : ℝ) ^ k * L))

/-- Definitional unfolding of `lBallWeight`. -/
theorem lBallWeight_def (W : ℝ → ℝ) (L : ℝ) (k : ℕ) (vHat v : R2) :
    lBallWeight W L k vHat v = W (dist v vHat / ((2⁻¹ : ℝ) ^ k * L)) := rfl

/-- If `0 < L` and `v ∈ lBallStencil V L k vHat`, then the normalized argument of `W` lies in
`Set.Ico 0 1`, so `0 < lBallWeight W L k vHat v` whenever `W` is positive on `Set.Ico 0 1`. -/
theorem lBallWeight_pos_of_mem_lBallStencil {V : Finset R2} {W : ℝ → ℝ} {L : ℝ} {k : ℕ}
    {vHat v : R2} (hL : 0 < L) (hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t)
    (hv : v ∈ lBallStencil V L k vHat) : 0 < lBallWeight W L k vHat v := by
  rw [lBallWeight_def]
  have hr : 0 < (2⁻¹ : ℝ) ^ k * L := mul_pos (pow_pos (by norm_num) k) hL
  have hlt := ((mem_lBallStencil_iff V L k vHat v).mp hv).2
  exact hW _ ⟨div_nonneg dist_nonneg hr.le, (div_lt_one hr).mpr hlt⟩

/-- The $L$-ball weighted least squares subdivision weight `α` for vertex `v` in `lBallStencil`. -/
noncomputable def lBallAlpha (V : Finset R2) (W : ℝ → ℝ) (L : ℝ) (k : ℕ) (vHat v : R2) : ℝ :=
  wlsAlpha (lBallStencil V L k vHat) (fun u ↦ u - vHat) (lBallWeight W L k vHat) v

/-- Definitional unfolding of `lBallAlpha`. -/
theorem lBallAlpha_def (V : Finset R2) (W : ℝ → ℝ) (L : ℝ) (k : ℕ) (vHat v : R2) :
    lBallAlpha V W L k vHat v =
      wlsAlpha (lBallStencil V L k vHat) (fun u ↦ u - vHat) (lBallWeight W L k vHat) v := rfl

/-- One step of the $L$-ball weighted least squares subdivision operator at level `k`. -/
noncomputable def subdivStep (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ) (k : ℕ)
    (z : R2 → ℝ) (vHat : R2) : ℝ :=
  ∑ v ∈ lBallStencil (iterRefine T k).vertices L k vHat,
    lBallAlpha (iterRefine T k).vertices W L k vHat v * z v

/-- Definitional unfolding of `subdivStep`. -/
theorem subdivStep_def (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ) (k : ℕ)
    (z : R2 → ℝ) (vHat : R2) :
    subdivStep T W L k z vHat =
      ∑ v ∈ lBallStencil (iterRefine T k).vertices L k vHat,
        lBallAlpha (iterRefine T k).vertices W L k vHat v * z v := rfl

/-- `subdivStep` equals `wlsEval` on the $L$-ball stencil around `vHat`. -/
theorem subdivStep_eq_wlsEval (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ) (k : ℕ)
    (z : R2 → ℝ) (vHat : R2) :
    subdivStep T W L k z vHat =
      wlsEval (lBallStencil (iterRefine T k).vertices L k vHat) id (lBallWeight W L k vHat)
        z vHat := by
  rw [subdivStep_def, wlsEval_def]; simp only [lBallAlpha_def, id_eq]

/-- Iterated application of the $L$-ball subdivision scheme starting from data `z` on `T`. -/
noncomputable def subdivIter (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ) :
    ℕ → (R2 → ℝ) → (R2 → ℝ)
  | 0, z => z
  | k + 1, z => subdivStep T W L k (subdivIter T W L k z)

/-- Zero steps of `subdivIter` leave the data unchanged. -/
@[simp]
theorem subdivIter_zero (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ) (z : R2 → ℝ) :
    subdivIter T W L 0 z = z := rfl

/-- One-step recurrence for `subdivIter`. -/
@[simp]
theorem subdivIter_succ (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ) (k : ℕ) (z : R2 → ℝ) :
    subdivIter T W L (k + 1) z = subdivStep T W L k (subdivIter T W L k z) := rfl

/-- Simplified unshifted $3 \times 3$ determinant formula for `muCoeff` on shifted points
`u - vHat`. -/
theorem muCoeff_shifted_eq_unshifted (s : Finset R2) (w : R2 → ℝ) (vHat i : R2) :
    muCoeff s (fun u ↦ u - vHat) w i =
      (1 / 2 : ℝ) * ∑ j₁ ∈ s, ∑ j₂ ∈ s,
        w j₁ * w j₂ * det3Pts vHat j₁ j₂ * det3Pts i j₁ j₂ := by
  rw [muCoeff_eq_half_sum]; simp only [det2Pts_sub_eq, det3Pts_sub_eq]

/-- Ordered-pair simplified determinant formula for `muCoeff` on shifted points `v u - vHat`. -/
theorem muCoeff_shifted_eq_sum_lt_det {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (v : ι → R2) (w : ι → ℝ) (vHat : R2) (i : ι) :
    muCoeff s (fun u ↦ v u - vHat) w i =
      ∑ j₁ ∈ s, ∑ j₂ ∈ s with j₁ < j₂,
        w j₁ * w j₂ * det3Pts vHat (v j₁) (v j₂) * det3Pts (v i) (v j₁) (v j₂) := by
  rw [muCoeff_eq_sum_lt_det]; simp only [det2Pts_sub_eq, det3Pts_sub_eq]

/-- Whenever `T.meshDiam < L`, every $L$-ball around `vHat ∈ (iterRefine T (k + 1)).vertices`
contains three non-collinear vertices of `(iterRefine T k).vertices`. -/
theorem three_noncollinear_in_lBallStencil_of_diam_lt {T : FiniteTriangulation} {L : ℝ}
    (hL : T.meshDiam < L) (k : ℕ) {vHat : R2} (hv : vHat ∈ (iterRefine T (k + 1)).vertices) :
    ∃ a ∈ lBallStencil (iterRefine T k).vertices L k vHat,
      ∃ b ∈ lBallStencil (iterRefine T k).vertices L k vHat,
      ∃ c ∈ lBallStencil (iterRefine T k).vertices L k vHat, det3Pts a b c ≠ 0 := by
  obtain ⟨t, ht, hclose⟩ := exists_face_close_of_mem_iterRefine_succ T k hv
  obtain ⟨a, b, c, hab, hac, hbc, hteq⟩ :=
    finset_card_three_exists ((iterRefine T k).card_eq_three t ht)
  have ha_t : a ∈ t := by rw [hteq]; simp
  have hb_t : b ∈ t := by rw [hteq]; simp
  have hc_t : c ∈ t := by rw [hteq]; simp
  have hdet : det3Pts a b c ≠ 0 :=
    det3Pts_ne_zero_of_affineIndependent_triple ((iterRefine T k).affineIndependent t ht)
      ha_t hb_t hc_t hab hac hbc
  have hdiam_lt : (iterRefine T k).meshDiam < (2⁻¹ : ℝ) ^ k * L := by
    rw [meshDiam_iterRefine]; exact mul_lt_mul_of_pos_left hL (pow_pos (by norm_num) k)
  have hmem : ∀ u ∈ t, u ∈ lBallStencil (iterRefine T k).vertices L k vHat := fun u hu ↦
    (mem_lBallStencil_iff _ L k vHat u).mpr
      ⟨((iterRefine T k).mem_vertices_iff u).mpr ⟨t, ht, hu⟩, lt_of_le_of_lt (hclose u hu) hdiam_lt⟩
  exact ⟨a, hmem a ha_t, b, hmem b hb_t, c, hmem c hc_t, hdet⟩

/-- Whenever `T.meshDiam < L` and `W` is positive on `[0, 1)`, the shifted denominator `wlsDenom`
on `lBallStencil (iterRefine T k).vertices L k vHat` is strictly positive. -/
theorem wlsDenom_lBallStencil_pos {T : FiniteTriangulation} {W : ℝ → ℝ} {L : ℝ}
    (hL : T.meshDiam < L) (hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t) (k : ℕ) {vHat : R2}
    (hv : vHat ∈ (iterRefine T (k + 1)).vertices) :
    0 < wlsDenom (lBallStencil (iterRefine T k).vertices L k vHat) (fun u ↦ u - vHat)
      (lBallWeight W L k vHat) := by
  have hL_pos : 0 < L := lt_trans T.meshDiam_pos hL
  refine wlsDenom_shift_pos_of_noncollinear vHat ?_ ?_
  · intro u hu; exact lBallWeight_pos_of_mem_lBallStencil hL_pos hW hu
  · exact three_noncollinear_in_lBallStencil_of_diam_lt hL k hv

/-- Partition of unity: whenever `T.meshDiam < L` and `W` is positive on `[0, 1)`, the
subdivision weights `lBallAlpha` sum to `1`. -/
theorem sum_lBallAlpha_eq_one {T : FiniteTriangulation} {W : ℝ → ℝ} {L : ℝ}
    (hL : T.meshDiam < L) (hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t) (k : ℕ) {vHat : R2}
    (hv : vHat ∈ (iterRefine T (k + 1)).vertices) :
    ∑ v ∈ lBallStencil (iterRefine T k).vertices L k vHat,
      lBallAlpha (iterRefine T k).vertices W L k vHat v = 1 := by
  simp only [lBallAlpha_def]
  exact sum_wlsAlpha_eq_one (wlsDenom_lBallStencil_pos hL hW k hv).ne'

/-- Uniformly scale every vertex of a `FiniteTriangulation` by a positive factor `h > 0`. -/
noncomputable def scaleTriangulation (h : ℝ) (hh : 0 < h) (T : FiniteTriangulation) :
    FiniteTriangulation where
  faces := T.faces.image (fun t ↦ t.image (fun v ↦ h • v))
  nonempty_faces := T.nonempty_faces.image _
  card_eq_three := by
    classical
    intro s hs; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    rw [Finset.card_image_of_injective _ (smul_right_injective R2 hh.ne'), T.card_eq_three t ht]
  affineIndependent := by
    intro s hs; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨a, b, c, hab, hac, hbc, hteq⟩ := finset_card_three_exists (T.card_eq_three t ht)
    have hdet : det3Pts a b c ≠ 0 := det3Pts_ne_zero_of_affineIndependent_triple
      (T.affineIndependent t ht)
      (by rw [hteq]; simp) (by rw [hteq]; simp) (by rw [hteq]; simp) hab hac hbc
    have hdet_sc : det3Pts (h • a) (h • b) (h • c) ≠ 0 := by
      rw [det3Pts_smul]; exact mul_ne_zero (pow_ne_zero 2 hh.ne') hdet
    have himg : t.image (fun v ↦ h • v) = {h • a, h • b, h • c} := by
      rw [hteq]; simp [Finset.image_insert, Finset.image_singleton]
    rw [himg]; exact affineIndependent_triple_of_det3Pts_ne_zero hdet_sc
  inter_convexHull := by
    classical
    intro s₁ hs₁ s₂ hs₂
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hs₁
    obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hs₂
    let f : R2 →ₗ[ℝ] R2 := LinearMap.lsmul ℝ R2 h
    have hf_inj : Function.Injective f := smul_right_injective R2 hh.ne'
    have himg_hull : ∀ t : Finset R2,
        convexHull ℝ ((t.image (fun v ↦ h • v) : Finset R2) : Set R2) =
          f '' convexHull ℝ (t : Set R2) := fun t ↦ by
      rw [Finset.coe_image]; exact (LinearMap.image_convexHull f (t : Set R2)).symm
    have himg_inter : (t₁ ∩ t₂).image (fun v ↦ h • v) =
        t₁.image (fun v ↦ h • v) ∩ t₂.image (fun v ↦ h • v) :=
      Finset.image_inter t₁ t₂ (smul_right_injective R2 hh.ne')
    rw [himg_hull t₁, himg_hull t₂, ← Set.image_inter hf_inj,
      T.inter_convexHull t₁ ht₁ t₂ ht₂, ← himg_inter, himg_hull (t₁ ∩ t₂)]

/-- Faces of `scaleTriangulation h hh T` are scaled images of faces of `T`. -/
@[simp]
theorem scaleTriangulation_faces (h : ℝ) (hh : 0 < h) (T : FiniteTriangulation) :
    (scaleTriangulation h hh T).faces = T.faces.image (fun t ↦ t.image (fun v ↦ h • v)) := rfl

/-- Vertices of `scaleTriangulation h hh T` are scaled images of vertices of `T`. -/
@[simp]
theorem vertices_scaleTriangulation (h : ℝ) (hh : 0 < h) (T : FiniteTriangulation) :
    (scaleTriangulation h hh T).vertices = T.vertices.image (fun v ↦ h • v) := by
  ext u
  simp only [FiniteTriangulation.mem_vertices_iff, scaleTriangulation_faces, Finset.mem_image]
  constructor
  · rintro ⟨s, ⟨t, ht, rfl⟩, hu⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu; exact ⟨v, ⟨t, ht, hv⟩, rfl⟩
  · rintro ⟨v, ⟨t, ht, hv⟩, rfl⟩
    exact ⟨t.image (fun p ↦ h • p), ⟨t, ht, rfl⟩, Finset.mem_image_of_mem _ hv⟩

/-- Scaling a triangulation by `h > 0` scales its mesh diameter by `h`. -/
theorem meshDiam_scaleTriangulation (h : ℝ) (hh : 0 < h) (T : FiniteTriangulation) :
    (scaleTriangulation h hh T).meshDiam = h * T.meshDiam := by
  refine le_antisymm ?_ ?_
  · rw [FiniteTriangulation.meshDiam_le_iff]
    intro s hs p hp q hq
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (scaleTriangulation_faces h hh T ▸ hs)
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    rw [dist_smul₀, Real.norm_of_nonneg hh.le]
    exact mul_le_mul_of_nonneg_left (T.dist_le_meshDiam_of_mem ht hu hv) hh.le
  · have hle : T.meshDiam ≤ h⁻¹ * (scaleTriangulation h hh T).meshDiam := by
      rw [FiniteTriangulation.meshDiam_le_iff]; intro t ht u hu v hv
      have hd := (scaleTriangulation h hh T).dist_le_meshDiam_of_mem
        (Finset.mem_image_of_mem _ ht) (Finset.mem_image_of_mem _ hu)
        (Finset.mem_image_of_mem _ hv)
      rw [dist_smul₀, Real.norm_of_nonneg hh.le] at hd
      calc dist u v = h⁻¹ * (h * dist u v) := by field_simp [hh.ne']
        _ ≤ h⁻¹ * (scaleTriangulation h hh T).meshDiam :=
          mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hh.le)
    calc h * T.meshDiam ≤ h * (h⁻¹ * (scaleTriangulation h hh T).meshDiam) :=
        mul_le_mul_of_nonneg_left hle hh.le
      _ = (scaleTriangulation h hh T).meshDiam := by field_simp [hh.ne']

private lemma cornerSubtriangle_image_smul (h : ℝ) (hh : h ≠ 0) (t : Finset R2) (v : R2) :
    cornerSubtriangle (t.image (fun p ↦ h • p)) (h • v) =
      (cornerSubtriangle t v).image (fun p ↦ h • p) := by
  classical
  have hinj : Function.Injective (fun p : R2 ↦ h • p) := smul_right_injective R2 hh
  have hmid : ∀ u : R2, midpoint ℝ (h • v) (h • u) = h • midpoint ℝ v u := fun u ↦ by
    rw [midpoint_eq_half_add, midpoint_eq_half_add, smul_add, smul_comm h, smul_comm h]
  rw [cornerSubtriangle_def, cornerSubtriangle_def, Finset.image_insert, ← Finset.image_erase hinj,
    Finset.image_image, Finset.image_image]
  congr 1; exact Finset.image_congr fun u _ ↦ hmid u

private lemma centerSubtriangle_image_smul (h : ℝ) (hh : h ≠ 0) (t : Finset R2) :
    centerSubtriangle (t.image (fun p ↦ h • p)) =
      (centerSubtriangle t).image (fun p ↦ h • p) := by
  classical
  have hinj : Function.Injective (fun p : R2 ↦ h • p) := smul_right_injective R2 hh
  have hmid : ∀ u w : R2, midpoint ℝ (h • u) (h • w) = h • midpoint ℝ u w := fun u w ↦ by
    rw [midpoint_eq_half_add, midpoint_eq_half_add, smul_add, smul_comm h, smul_comm h]
  ext p; simp only [centerSubtriangle_def, Finset.mem_image, Finset.mem_offDiag]
  constructor
  · rintro ⟨⟨u', w'⟩, ⟨⟨u, hu, hhu⟩, ⟨w, hw, hhw⟩, hne⟩, rfl⟩
    refine ⟨midpoint ℝ u w, ⟨(u, w), ⟨hu, hw, fun h0 ↦ hne ?_⟩, rfl⟩, ?_⟩
    · dsimp at h0 hhu hhw ⊢; rw [← hhu, ← hhw, h0]
    · dsimp at hhu hhw; rw [← hhu, ← hhw, hmid]
  · rintro ⟨_, ⟨⟨u, w⟩, ⟨hu, hw, hne⟩, rfl⟩, rfl⟩
    exact ⟨(h • u, h • w), ⟨⟨u, hu, rfl⟩, ⟨w, hw, rfl⟩, fun h0 ↦ hne (hinj h0)⟩, hmid u w⟩

private lemma refineFace_image_smul (h : ℝ) (hh : h ≠ 0) (t : Finset R2) :
    refineFace (t.image (fun p ↦ h • p)) =
      (refineFace t).image (Finset.image (fun p ↦ h • p)) := by
  rw [refineFace_def, refineFace_def, Finset.image_union, Finset.image_image, Finset.image_image,
    Finset.image_singleton, centerSubtriangle_image_smul h hh t]
  congr 1; exact Finset.image_congr fun v _ ↦ by
    simp only [Function.comp_apply]; exact cornerSubtriangle_image_smul h hh t v

/-- Iterated midpoint refinement commutes with uniform positive scaling. -/
theorem iterRefine_scaleTriangulation (h : ℝ) (hh : 0 < h) (T : FiniteTriangulation) (k : ℕ) :
    iterRefine (scaleTriangulation h hh T) k = scaleTriangulation h hh (iterRefine T k) := by
  have hrefine : ∀ S : FiniteTriangulation,
      refineMesh (scaleTriangulation h hh S) = scaleTriangulation h hh (refineMesh S) := by
    intro S; ext1
    change (S.faces.image (Finset.image (fun p ↦ h • p))).biUnion refineFace =
      (S.faces.biUnion refineFace).image (Finset.image (fun p ↦ h • p))
    rw [Finset.image_biUnion, Finset.biUnion_image]
    exact Finset.biUnion_congr rfl fun t _ ↦ refineFace_image_smul h hh.ne' t
  induction k with
  | zero => rfl
  | succ k ih => rw [iterRefine_succ, ih, iterRefine_succ, hrefine]

/-- Uniform scaling of vertices and bandwidth `L` transforms `lBallStencil` by the same scaling. -/
theorem lBallStencil_scale (V : Finset R2) (L : ℝ) (k : ℕ) (vHat : R2) {h : ℝ} (hh : 0 < h) :
    lBallStencil (V.image (fun v ↦ h • v)) (h * L) k (h • vHat) =
      (lBallStencil V L k vHat).image (fun v ↦ h • v) := by
  ext u; simp only [mem_lBallStencil_iff, Finset.mem_image]
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, hdist⟩
    rw [dist_smul₀, Real.norm_of_nonneg hh.le] at hdist
    exact ⟨v, ⟨hv, (mul_lt_mul_iff_right₀ hh).mp (by linarith)⟩, rfl⟩
  · rintro ⟨v, ⟨hv, hdist⟩, rfl⟩
    refine ⟨⟨v, hv, rfl⟩, ?_⟩; rw [dist_smul₀, Real.norm_of_nonneg hh.le]
    have hmul : h * dist v vHat < h * ((2⁻¹ : ℝ) ^ k * L) := (mul_lt_mul_iff_right₀ hh).mpr hdist
    linarith

/-- `lBallWeight` is invariant under simultaneous positive scaling of `L`, `vHat`, and `v`. -/
theorem lBallWeight_scale (W : ℝ → ℝ) (L : ℝ) (k : ℕ) (vHat v : R2) {h : ℝ} (hh : 0 < h) :
    lBallWeight W (h * L) k (h • vHat) (h • v) = lBallWeight W L k vHat v := by
  simp only [lBallWeight_def, dist_smul₀, Real.norm_of_nonneg hh.le]
  rw [show (2⁻¹ : ℝ) ^ k * (h * L) = h * ((2⁻¹ : ℝ) ^ k * L) by ring, mul_div_mul_left _ _ hh.ne']

private lemma normalMatrix_image {ι ι' : Type*} [DecidableEq ι'] (s : Finset ι) (f : ι → ι')
    (hf : Function.Injective f) (v : ι' → R2) (w : ι' → ℝ) :
    normalMatrix (s.image f) v w = normalMatrix s (v ∘ f) (w ∘ f) := by
  simp only [normalMatrix_def, Function.comp_apply, Finset.sum_image (fun _ _ _ _ hab ↦ hf hab)]

private lemma muCoeff_image {ι ι' : Type*} [DecidableEq ι'] (s : Finset ι) (f : ι → ι')
    (hf : Function.Injective f) (v : ι' → R2) (w : ι' → ℝ) (j : ι) :
    muCoeff (s.image f) v w (f j) = muCoeff s (v ∘ f) (w ∘ f) j := by
  simp only [muCoeff_def, normalMatrix_image s f hf v w, Function.comp_apply]

private lemma wlsDenom_image {ι ι' : Type*} [DecidableEq ι'] (s : Finset ι) (f : ι → ι')
    (hf : Function.Injective f) (v : ι' → R2) (w : ι' → ℝ) :
    wlsDenom (s.image f) v w = wlsDenom s (v ∘ f) (w ∘ f) := by
  simp only [wlsDenom_def, Finset.sum_image (fun _ _ _ _ hab ↦ hf hab)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [muCoeff_image s f hf v w j]; rfl

private lemma wlsAlpha_image {ι ι' : Type*} [DecidableEq ι'] (s : Finset ι) (f : ι → ι')
    (hf : Function.Injective f) (v : ι' → R2) (w : ι' → ℝ) (j : ι) :
    wlsAlpha (s.image f) v w (f j) = wlsAlpha s (v ∘ f) (w ∘ f) j := by
  simp only [wlsAlpha_def, muCoeff_image s f hf v w j, wlsDenom_image s f hf v w]; rfl

/-- `0`-homogeneity of the $L$-ball weights `lBallAlpha` under uniform positive scaling of the
vertex set, bandwidth `L`, evaluation center `vHat`, and stencil point `v`. -/
theorem lBallAlpha_scale_invariant (V : Finset R2) (W : ℝ → ℝ) (L : ℝ) (k : ℕ)
    (vHat v : R2) {h : ℝ} (hh : 0 < h) :
    lBallAlpha (V.image (fun u ↦ h • u)) W (h * L) k (h • vHat) (h • v) =
      lBallAlpha V W L k vHat v := by
  rw [lBallAlpha_def, lBallStencil_scale V L k vHat hh,
    wlsAlpha_image _ (fun u : R2 ↦ h • u) (smul_right_injective R2 hh.ne')]
  have hcomp_v : ((fun u : R2 ↦ u - h • vHat) ∘ (fun u : R2 ↦ h • u)) =
      fun u ↦ h • (u - vHat) := by ext u i; simp [smul_sub]
  have hcomp_w : (lBallWeight W (h * L) k (h • vHat) ∘ fun u : R2 ↦ h • u) =
      lBallWeight W L k vHat := by ext u; exact lBallWeight_scale W L k vHat u hh
  rw [hcomp_v, hcomp_w, wlsAlpha_homog_scale _ _ _ hh.ne', ← lBallAlpha_def]

/-- `0`-homogeneity of `subdivStep` under simultaneous positive scaling of the mesh and `L`. -/
theorem subdivStep_scale_invariant (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ) (k : ℕ)
    (z : R2 → ℝ) (vHat : R2) {h : ℝ} (hh : 0 < h) :
    subdivStep (scaleTriangulation h hh T) W (h * L) k z (h • vHat) =
      subdivStep T W L k (fun u ↦ z (h • u)) vHat := by
  rw [subdivStep_def, subdivStep_def, iterRefine_scaleTriangulation, vertices_scaleTriangulation,
    lBallStencil_scale _ L k vHat hh,
    Finset.sum_image (fun _ _ _ _ hab ↦ smul_right_injective R2 hh.ne' hab)]
  exact Finset.sum_congr rfl fun v _ ↦ by
    rw [lBallAlpha_scale_invariant (iterRefine T k).vertices W L k vHat v hh]

/-- `0`-homogeneity of `subdivIter` under simultaneous positive scaling of the mesh and `L`. -/
theorem subdivIter_scale_invariant (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ) (k : ℕ)
    (z : R2 → ℝ) (vHat : R2) {h : ℝ} (hh : 0 < h) :
    subdivIter (scaleTriangulation h hh T) W (h * L) k z (h • vHat) =
      subdivIter T W L k (fun u ↦ z (h • u)) vHat := by
  induction k generalizing vHat with
  | zero => rfl
  | succ k ih =>
    rw [subdivIter_succ, subdivIter_succ, subdivStep_scale_invariant]; congr 1; ext u; exact ih u

/-- Equivalence between vanishing weighted first moment around `vHat` and `vHat` being the
weighted average of the stencil vertices. -/
theorem sum_weighted_diff_eq_zero_iff {ι : Type*} (s : Finset ι) (v : ι → R2)
    (w : ι → ℝ) (vHat : R2) (hsum : ∑ i ∈ s, w i ≠ 0) :
    (∑ i ∈ s, w i • (v i - vHat)) = 0 ↔ vHat = (∑ i ∈ s, w i)⁻¹ • ∑ i ∈ s, w i • v i := by
  have hsplit : (∑ i ∈ s, w i • (v i - vHat)) = (∑ i ∈ s, w i • v i) - (∑ i ∈ s, w i) • vHat := by
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
  rw [hsplit, sub_eq_zero, eq_comm]; constructor
  · intro heq; calc
      vHat = (∑ i ∈ s, w i)⁻¹ • ((∑ i ∈ s, w i) • vHat) := by
        rw [smul_smul, inv_mul_cancel₀ hsum, one_smul]
      _ = (∑ i ∈ s, w i)⁻¹ • ∑ i ∈ s, w i • v i := by rw [heq]
  · intro heq; conv_lhs => rw [heq]
    rw [smul_smul, mul_inv_cancel₀ hsum, one_smul]

private lemma sum_weighted_diff_eq_zero_iff_coords (s : Finset R2) (w : R2 → ℝ) (vHat : R2) :
    (∑ i ∈ s, w i • (i - vHat)) = 0 ↔
      (∑ i ∈ s, w i * (i - vHat) 0 = 0 ∧ ∑ i ∈ s, w i * (i - vHat) 1 = 0) := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun p : R2 ↦ p 0) h,
      by simpa using congrArg (fun p : R2 ↦ p 1) h⟩
  · rintro ⟨h0, h1⟩; ext k; fin_cases k <;> simpa using ‹_›

/-- When the weighted first moment around `vHat` vanishes and `wlsDenom ≠ 0`, `lBallAlpha` reduces
to the normalized weight `lBallWeight / ∑ lBallWeight`. -/
theorem lBallAlpha_eq_div_sum_of_weighted_diff_zero (V : Finset R2) (W : ℝ → ℝ) (L : ℝ) (k : ℕ)
    (vHat : R2)
    (hdiff : ∑ i ∈ lBallStencil V L k vHat, lBallWeight W L k vHat i • (i - vHat) = 0)
    (hden : wlsDenom (lBallStencil V L k vHat) (fun u ↦ u - vHat) (lBallWeight W L k vHat) ≠ 0)
    (i : R2) :
    lBallAlpha V W L k vHat i =
      lBallWeight W L k vHat i / ∑ j ∈ lBallStencil V L k vHat, lBallWeight W L k vHat j := by
  obtain ⟨hx, hy⟩ := (sum_weighted_diff_eq_zero_iff_coords _ _ _).mp hdiff
  rw [lBallAlpha_def]; exact wlsAlpha_eq_div_sum_of_firstMoment_zero hx hy hden i

/-- When `vHat` equals the weighted average of the vertices in its $L$-ball and `wlsDenom ≠ 0`,
`lBallAlpha` simplifies to `lBallWeight / ∑ lBallWeight`. -/
theorem lBallAlpha_eq_div_sum_of_weighted_avg (V : Finset R2) (W : ℝ → ℝ) (L : ℝ) (k : ℕ)
    (vHat : R2) (hsum : ∑ j ∈ lBallStencil V L k vHat, lBallWeight W L k vHat j ≠ 0)
    (havg : vHat = (∑ j ∈ lBallStencil V L k vHat, lBallWeight W L k vHat j)⁻¹ •
      ∑ j ∈ lBallStencil V L k vHat, lBallWeight W L k vHat j • j)
    (hden : wlsDenom (lBallStencil V L k vHat) (fun u ↦ u - vHat) (lBallWeight W L k vHat) ≠ 0)
    (i : R2) :
    lBallAlpha V W L k vHat i =
      lBallWeight W L k vHat i / ∑ j ∈ lBallStencil V L k vHat, lBallWeight W L k vHat j :=
  lBallAlpha_eq_div_sum_of_weighted_diff_zero V W L k vHat
    ((sum_weighted_diff_eq_zero_iff (lBallStencil V L k vHat) id
      (lBallWeight W L k vHat) vHat hsum).mpr havg) hden i

/-! ### Section 3: Polynomial Reproduction and Concrete Weight Functions -/

/-- Stepwise reproduction of degree-$1$ polynomials: if `z` agrees with `affinePolyEval p` on
`(iterRefine T k).vertices`, `T.meshDiam < L`, and `W` is positive on `[0, 1)`, then
`subdivStep T W L k z vHat = affinePolyEval p vHat` for every vertex `vHat` of
`iterRefine T (k + 1)`. -/
theorem subdivStep_affine_reproduction {T : FiniteTriangulation} {W : ℝ → ℝ} {L : ℝ}
    (hL : T.meshDiam < L) (hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t)
    (p : Fin 3 → ℝ) (k : ℕ) {z : R2 → ℝ}
    (hz : ∀ v ∈ (iterRefine T k).vertices, z v = affinePolyEval p v)
    {vHat : R2} (hv : vHat ∈ (iterRefine T (k + 1)).vertices) :
    subdivStep T W L k z vHat = affinePolyEval p vHat := by
  have hL_pos : 0 < L := lt_trans T.meshDiam_pos hL
  rw [subdivStep_eq_wlsEval]
  refine wlsEval_affine_reproduction
    (fun v hvs ↦ (lBallWeight_pos_of_mem_lBallStencil hL_pos hW hvs).le) ?_ p
    (fun v hvs ↦ hz v ((mem_lBallStencil_iff _ L k vHat v).mp hvs).1) vHat
  exact (det_normalMatrix_pos_of_noncollinear
    (fun v hvs ↦ lBallWeight_pos_of_mem_lBallStencil hL_pos hW hvs)
    (three_noncollinear_in_lBallStencil_of_diam_lt hL k hv)).ne'

/-- Iterated reproduction of degree-$1$ polynomials: for any `k` and any vertex `v` of
`iterRefine T k`, `subdivIter T W L k (affinePolyEval p) v = affinePolyEval p v`. -/
theorem subdivIter_affine_reproduction {T : FiniteTriangulation} {W : ℝ → ℝ} {L : ℝ}
    (hL : T.meshDiam < L) (hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t)
    (p : Fin 3 → ℝ) (k : ℕ) {v : R2} (hv : v ∈ (iterRefine T k).vertices) :
    subdivIter T W L k (affinePolyEval p) v = affinePolyEval p v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [subdivIter_succ]
    exact subdivStep_affine_reproduction hL hW p k (fun _ hu ↦ ih hu) hv

/-- The constant weight function `W(t) = 1` (unweighted least squares). -/
def weightConst : ℝ → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `weightConst`. -/
theorem weightConst_def (t : ℝ) : weightConst t = 1 := rfl

/-- `weightConst` is strictly positive on `[0, 1)`. -/
theorem weightConst_pos_on_Ico : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < weightConst t :=
  fun _ _ ↦ by rw [weightConst_def]; norm_num

/-- `weightConst` is bounded above by `1` on `[0, 1)`. -/
theorem weightConst_le_one_on_Ico : ∀ t ∈ Set.Ico (0 : ℝ) 1, weightConst t ≤ 1 :=
  fun _ _ ↦ by rw [weightConst_def]

/-- The hat weight function `W(t) = 1 - t`. -/
def weightHat (t : ℝ) : ℝ := 1 - t

/-- Definitional unfolding of `weightHat`. -/
theorem weightHat_def (t : ℝ) : weightHat t = 1 - t := rfl

/-- `weightHat` is strictly positive on `[0, 1)`. -/
theorem weightHat_pos_on_Ico : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < weightHat t :=
  fun _ ht ↦ by rw [weightHat_def]; linarith [ht.2]

/-- `weightHat` is bounded above by `1` on `[0, 1)`. -/
theorem weightHat_le_one_on_Ico : ∀ t ∈ Set.Ico (0 : ℝ) 1, weightHat t ≤ 1 :=
  fun _ ht ↦ by rw [weightHat_def]; linarith [ht.1]

/-- The Gaussian weight function `W(t) = exp (-(2.5 * t) ^ 2 / 2)`. -/
noncomputable def weightGauss (t : ℝ) : ℝ := Real.exp (-(2.5 * t) ^ 2 / 2)

/-- Definitional unfolding of `weightGauss`. -/
theorem weightGauss_def (t : ℝ) : weightGauss t = Real.exp (-(2.5 * t) ^ 2 / 2) := rfl

/-- `weightGauss` is strictly positive on `[0, 1)`. -/
theorem weightGauss_pos_on_Ico : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < weightGauss t :=
  fun _ _ ↦ Real.exp_pos _

/-- `weightGauss` is bounded above by `1` on `[0, 1)`. -/
theorem weightGauss_le_one_on_Ico : ∀ t ∈ Set.Ico (0 : ℝ) 1, weightGauss t ≤ 1 := fun t _ ↦ by
  rw [weightGauss_def, Real.exp_le_one_iff]; have hsq : 0 ≤ (2.5 * t) ^ 2 := sq_nonneg _; linarith

end Papers.arxiv_2507_18976

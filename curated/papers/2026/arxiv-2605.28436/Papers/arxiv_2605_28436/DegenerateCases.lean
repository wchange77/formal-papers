module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mireille Boutin, Gregor Kemper,
   "Localization from Pseudoranges: Quadrics and Duality", arXiv:2605.28436,
   https://arxiv.org/abs/2605.28436. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28436.Preliminaries

/-!
# Degenerate Cases of the Solution Quadric

This module formalizes Section 2b of Mireille Boutin and Gregor Kemper,
"Localization from Pseudoranges: Quadrics and Duality" (`arXiv:2605.28436`), under standard Lean
axioms.

## Main declarations

* `solQuadric_subset_vadd_sup`, `solQuadric_subset_vadd_span_insert`: affine containment of
  `solQuadric` in `v + ⟨u, w_1, ..., w_k⟩_lin`.
* `gpsU_eq_zero_iff`, `eqTimeRadiusSq`, `eqTimeRadius`, `norm_sat_sub_gpsV_of_gpsU_eq_zero`,
  `eqTimeRadius_eq_zero_iff`, `eqTimeRadius_pos_iff`, `gpsSqSolSet_of_gpsU_eq_zero`,
  `solQuadric_of_gpsU_eq_zero`, `gpsSolSet_of_gpsU_eq_zero`: complete analysis of the equal
  pseudorange case (`gpsU s t = 0`), including the `m = n + 1` and `m = 1` boundary cases and
  comparison with the unsquared global positioning equations.
* `affineIndependent_fin2_iff`, `gpsU_fin2`, `norm_gpsU_fin2`, `mem_gpsSqSolSet_fin2_add`,
  `mem_gpsSqSolSet_fin2_sub`, `gpsSqSolSet_nontrivial_of_fin2`: formulas for `gpsU` and two
  explicit distinct solutions in the two-satellite case (`m = 2`).
* `gpsG0`, `forall_gpsG_zero_eq_zero_iff`, `gpsSqSolSet_of_forall_gpsG0_eq_zero`,
  `solQuadric_of_forall_gpsG0_eq_zero`, `mem_dual_gpsSqSolSet_iff_of_forall_gpsG0_eq_zero`,
  `collinear_dual_gpsSqSolSet_of_forall_gpsG0_eq_zero`: characterization of the idiosyncratic
  degenerate case where `g(b, 0) = 0` for all `b`, showing `solQuadric` is a line and all
  corresponding satellite positions are collinear.

## Source correspondence

* Section 2b affine containment: `solQuadric_subset_vadd_sup`,
  `solQuadric_subset_vadd_span_insert`.
* `\label{exSphere1}`, `\label{eqSolSphere}`:
  `gpsU_eq_zero_iff`, `norm_sat_sub_gpsV_sq_of_gpsU_eq_zero`, `eqTimeRadius_pos_iff`,
  `gpsG_of_gpsU_eq_zero`, `gpsSqSolSet_of_gpsU_eq_zero`, `solQuadric_of_gpsU_eq_zero`,
  `solQuadric_of_gpsU_eq_zero_of_card_eq_add_one`, `solQuadric_of_card_eq_one`,
  `gpsSolSet_of_gpsU_eq_zero`, `notMem_gpsSolSet_add_sqrt_of_gpsU_eq_zero_of_gt_one_or_ne_zero`.
* `\label{lM2}`: `gpsU_fin2`, `norm_gpsU_fin2`, `mem_gpsSqSolSet_fin2_add`,
  `mem_gpsSqSolSet_fin2_sub`.
* `\label{pCollinear}`: `forall_gpsG_zero_eq_zero_iff`, `gpsSqSolSet_of_forall_gpsG0_eq_zero`,
  `solQuadric_of_forall_gpsG0_eq_zero`, `mem_dual_gpsSqSolSet_iff_of_forall_gpsG0_eq_zero`,
  `collinear_dual_gpsSqSolSet_of_forall_gpsG0_eq_zero`,
  `sat_eq_gpsV_add_smul_gpsU_of_forall_gpsG0_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_28436

noncomputable section

open Submodule

/-! ## Affine containment of `solQuadric` -/

section AffineContainment
variable {n m k : ℕ}

/-- An orthonormal basis of a submodule `S ≤ Eucl n` spans `S` in `Eucl n`. -/
theorem span_orthonormalBasis_eq (S : Submodule ℝ (Eucl n))
    (w : OrthonormalBasis (Fin k) ℝ ↥S) :
    Submodule.span ℝ (Set.range fun j : Fin k ↦ (w j : Eucl n)) = S := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦ ?_
  · rintro _ ⟨j, rfl⟩; exact (w j).2
  · have hsum : (⟨x, hx⟩ : ↥S) = ∑ j : Fin k, inner ℝ (w j) (⟨x, hx⟩ : ↥S) • w j :=
      (w.sum_repr' ⟨x, hx⟩).symm
    have hx_eq : x = ∑ j : Fin k, inner ℝ (w j) (⟨x, hx⟩ : ↥S) • (w j : Eucl n) := by
      simpa using congrArg Subtype.val hsum
    rw [hx_eq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Rewriting `span {gpsU s t} ⊔ (satDirSubspace s)ᗮ` as the span of `gpsU s t` together with an
orthonormal basis of `(satDirSubspace s)ᗮ`. -/
theorem sup_span_gpsU_orthogonal_eq (s : Fin m → Eucl n) (t : Fin m → ℝ)
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) :
    Submodule.span ℝ {gpsU s t} ⊔ (satDirSubspace s)ᗮ =
      Submodule.span ℝ (insert (gpsU s t) (Set.range fun j : Fin k ↦ (w j : Eucl n))) := by
  conv_lhs => rw [← span_orthonormalBasis_eq (satDirSubspace s)ᗮ w]
  rw [← Submodule.span_union, Set.singleton_union]

/-- Every point of `solQuadric s t` lies in the affine subspace
`gpsV s t +ᵥ (span {gpsU s t} ⊔ (satDirSubspace s)ᗮ)`. -/
theorem solQuadric_subset_vadd_sup {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) :
    solQuadric s t ⊆
      (AffineSubspace.mk' (gpsV s t) (Submodule.span ℝ {gpsU s t} ⊔ (satDirSubspace s)ᗮ) :
        Set (Eucl n)) := by
  intro x hx
  obtain ⟨b, hb⟩ := mem_solQuadric_iff.mp hx
  obtain ⟨y, hy, hxeq, _⟩ := (mem_gpsSqSolSet_iff_orth hm hs).mp hb
  dsimp only at hxeq
  change x ∈ AffineSubspace.mk' (gpsV s t) (Submodule.span ℝ {gpsU s t} ⊔ (satDirSubspace s)ᗮ)
  rw [AffineSubspace.mem_mk', vsub_eq_sub, show x - gpsV s t = b • gpsU s t + y by rw [hxeq]; abel]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.smul_mem _ b (Submodule.subset_span rfl)))
    (Submodule.mem_sup_right hy)

/-- Basis form of the affine containment of `solQuadric s t` inside
`gpsV s t +ᵥ span {gpsU s t, w 0, ..., w (k - 1)}`. -/
theorem solQuadric_subset_vadd_span_insert {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m)
    (hs : AffineIndependent ℝ s) :
    solQuadric s t ⊆
      (AffineSubspace.mk' (gpsV s t)
        (Submodule.span ℝ (insert (gpsU s t) (Set.range fun j : Fin k ↦ (w j : Eucl n)))) :
        Set (Eucl n)) := by
  rw [← sup_span_gpsU_orthogonal_eq s t w]
  exact solQuadric_subset_vadd_sup hm hs

end AffineContainment

/-! ## Equal pseudoranges (`gpsU s t = 0`) -/

section EqualPseudoranges
variable {n m k : ℕ}

/-- `gpsU s t = 0` if and only if all pseudoranges `t i` are equal. -/
theorem gpsU_eq_zero_iff {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) :
    gpsU s t = 0 ↔ ∀ i j : Fin m, t i = t j := by
  constructor
  · intro hu i j
    have hi := inner_sat_gpsU_sub_gpsAlpha (t := t) hm hs i
    have hj := inner_sat_gpsU_sub_gpsAlpha (t := t) hm hs j
    rw [hu, inner_zero_right, zero_sub] at hi hj
    linarith
  · intro ht
    have hA : (gpsA s t).mulVec (vecTriple 1 (0 : Eucl n) (2 * (-t ⟨0, hm⟩))) = 0 := by
      ext i
      simp only [gpsA_mulVec_vecTriple, mul_one, inner_zero_right, mul_zero, add_zero,
        Pi.zero_apply]
      linarith [ht i ⟨0, hm⟩]
    exact (gpsU_eq_of_spec hm hs hA (Submodule.zero_mem _)).symm

/-- When `gpsU s t = 0`, the constant `gpsAlpha s t` equals `-t i` for every satellite `i`. -/
theorem gpsAlpha_eq_neg_of_gpsU_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) (i : Fin m) :
    gpsAlpha s t = -t i := by
  have hi := inner_sat_gpsU_sub_gpsAlpha (t := t) hm hs i
  rw [hu, inner_zero_right, zero_sub] at hi
  linarith

/-- When there is only one satellite (`m = 1`), `gpsU s t = 0` automatically. -/
theorem gpsU_eq_zero_of_card_eq_one {s : Fin m → Eucl n} {t : Fin m → ℝ} (hm : m = 1) :
    gpsU s t = 0 := by
  subst hm
  refine (gpsU_eq_zero_iff Nat.one_pos (affineIndependent_of_subsingleton ℝ s)).mpr fun i j ↦
    congrArg t (Subsingleton.elim i j)

/-- Squared sphere radius `r^2 = ‖v‖^2 - β + α^2` in the equal-pseudorange case `u = 0`. -/
@[expose] def eqTimeRadiusSq (s : Fin m → Eucl n) (t : Fin m → ℝ) : ℝ :=
  ‖gpsV s t‖ ^ 2 - gpsBeta s t + gpsAlpha s t ^ 2

/-- Sphere radius `r = √(‖v‖^2 - β + α^2)` in the equal-pseudorange case `u = 0`. -/
@[expose] def eqTimeRadius (s : Fin m → Eucl n) (t : Fin m → ℝ) : ℝ :=
  Real.sqrt (eqTimeRadiusSq s t)

theorem eqTimeRadiusSq_def (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    eqTimeRadiusSq s t = ‖gpsV s t‖ ^ 2 - gpsBeta s t + gpsAlpha s t ^ 2 := rfl
theorem eqTimeRadius_def (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    eqTimeRadius s t = Real.sqrt (eqTimeRadiusSq s t) := rfl

/-- When `gpsU s t = 0`, all satellites satisfy `‖s i - gpsV s t‖ ^ 2 = eqTimeRadiusSq s t`. -/
theorem norm_sat_sub_gpsV_sq_of_gpsU_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) (i : Fin m) :
    ‖s i - gpsV s t‖ ^ 2 = eqTimeRadiusSq s t := by
  have hB := two_inner_sat_gpsV_sub_gpsBeta (t := t) hm hs i
  have hα := gpsAlpha_eq_neg_of_gpsU_eq_zero hm hs hu i
  rw [norm_sub_sq_real, eqTimeRadiusSq_def, hα]; linarith

/-- When `gpsU s t = 0`, `eqTimeRadiusSq s t ≥ 0`. -/
theorem eqTimeRadiusSq_nonneg_of_gpsU_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) :
    0 ≤ eqTimeRadiusSq s t := by
  rw [← norm_sat_sub_gpsV_sq_of_gpsU_eq_zero hm hs hu ⟨0, hm⟩]; exact sq_nonneg _

/-- When `gpsU s t = 0`, `eqTimeRadius s t ^ 2 = eqTimeRadiusSq s t`. -/
theorem eqTimeRadius_sq_of_gpsU_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) :
    eqTimeRadius s t ^ 2 = eqTimeRadiusSq s t := by
  rw [eqTimeRadius_def, Real.sq_sqrt (eqTimeRadiusSq_nonneg_of_gpsU_eq_zero hm hs hu)]

/-- When `gpsU s t = 0`, all satellites lie on the sphere centered at `gpsV s t` of radius
`eqTimeRadius s t`. -/
theorem norm_sat_sub_gpsV_of_gpsU_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) (i : Fin m) :
    ‖s i - gpsV s t‖ = eqTimeRadius s t := by
  rw [eqTimeRadius_def, ← norm_sat_sub_gpsV_sq_of_gpsU_eq_zero hm hs hu i,
    Real.sqrt_sq (norm_nonneg _)]

/-- When `m = 1`, `gpsV s t` coincides with the single satellite position `s i`. -/
theorem gpsV_eq_sat_of_card_eq_one {s : Fin m → Eucl n} {t : Fin m → ℝ} (hm : m = 1)
    (i : Fin m) : gpsV s t = s i := by
  subst hm
  have hv := gpsV_mem_satAffSubspace (t := t) Nat.one_pos (affineIndependent_of_subsingleton ℝ s)
  have hrange : Set.range s = {s i} := by
    ext y
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ congrArg s (Subsingleton.elim j i), fun hy ↦ ⟨i, hy.symm⟩⟩
  rw [satAffSubspace_def, hrange, AffineSubspace.affineSpan_singleton] at hv
  simpa using hv

/-- When `gpsU s t = 0`, the sphere radius `eqTimeRadius s t` vanishes if and only if `m = 1`. -/
theorem eqTimeRadius_eq_zero_iff {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) :
    eqTimeRadius s t = 0 ↔ m = 1 := by
  constructor
  · intro hr
    by_contra hne
    have h1lt : 1 < m := by omega
    let i₀ : Fin m := ⟨0, hm⟩
    let i₁ : Fin m := ⟨1, h1lt⟩
    have hne_idx : i₀ ≠ i₁ := by simp [Fin.ext_iff, i₀, i₁]
    have h0 : ‖s i₀ - gpsV s t‖ = 0 := by
      rw [norm_sat_sub_gpsV_of_gpsU_eq_zero hm hs hu i₀, hr]
    have h1 : ‖s i₁ - gpsV s t‖ = 0 := by
      rw [norm_sat_sub_gpsV_of_gpsU_eq_zero hm hs hu i₁, hr]
    rw [norm_eq_zero, sub_eq_zero] at h0 h1
    exact hne_idx (hs.injective (h0.trans h1.symm))
  · intro hm1
    have h0 : 0 < m := hm
    rw [← norm_sat_sub_gpsV_of_gpsU_eq_zero hm hs hu ⟨0, h0⟩,
      gpsV_eq_sat_of_card_eq_one hm1 ⟨0, h0⟩, sub_self, norm_zero]

/-- When `gpsU s t = 0`, the sphere radius `eqTimeRadius s t` is strictly positive if and only if
`1 < m`. -/
theorem eqTimeRadius_pos_iff {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) :
    0 < eqTimeRadius s t ↔ 1 < m := by
  rw [eqTimeRadius_def, Real.sqrt_pos]
  have hnonneg := eqTimeRadiusSq_nonneg_of_gpsU_eq_zero hm hs hu
  have hzero : eqTimeRadiusSq s t = 0 ↔ m = 1 := by
    rw [← eqTimeRadius_sq_of_gpsU_eq_zero hm hs hu, sq_eq_zero_iff,
      eqTimeRadius_eq_zero_iff hm hs hu]
  constructor
  · intro hpos
    have hne : m ≠ 1 := fun hm1 ↦ ne_of_gt hpos (hzero.mpr hm1)
    omega
  · intro h1lt
    exact lt_of_le_of_ne hnonneg (fun h0 ↦ absurd (hzero.mp h0.symm) (by omega))

/-- Specialization of the quadratic polynomial `gpsG` when `gpsU s t = 0`. -/
theorem gpsG_of_gpsU_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hu : gpsU s t = 0) (b : ℝ) (y : Fin k → ℝ) :
    gpsG s t b y = (∑ j : Fin k, y j ^ 2) - (b + gpsAlpha s t) ^ 2 + eqTimeRadiusSq s t := by
  rw [gpsG_def, eqTimeRadiusSq_def, hu, norm_zero, inner_zero_left]
  ring

/-- Basis form of the squared solution set when `gpsU s t = 0`. -/
theorem gpsSqSolSet_of_gpsU_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m)
    (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) :
    gpsSqSolSet s t =
      {p : ℝ × Eucl n | ∃ y : Fin k → ℝ,
        p.2 = gpsV s t + ∑ j : Fin k, y j • (w j : Eucl n) ∧
          (p.1 = -gpsAlpha s t + Real.sqrt (eqTimeRadiusSq s t + ∑ j : Fin k, y j ^ 2) ∨
           p.1 = -gpsAlpha s t - Real.sqrt (eqTimeRadiusSq s t + ∑ j : Fin k, y j ^ 2))} := by
  rw [gpsSqSolSet_eq_of_orthonormalBasis w hm hs]
  ext ⟨b, x⟩
  simp only [Set.mem_ofPred_eq, hu, smul_zero, add_zero, gpsG_of_gpsU_eq_zero hu]
  refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  have hnonneg : 0 ≤ eqTimeRadiusSq s t + ∑ j : Fin k, y j ^ 2 :=
    add_nonneg (eqTimeRadiusSq_nonneg_of_gpsU_eq_zero hm hs hu)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let R := Real.sqrt (eqTimeRadiusSq s t + ∑ j : Fin k, y j ^ 2)
  have hsq : (b + gpsAlpha s t) ^ 2 = R ^ 2 ↔
      (∑ j : Fin k, y j ^ 2) - (b + gpsAlpha s t) ^ 2 + eqTimeRadiusSq s t = 0 := by
    rw [Real.sq_sqrt hnonneg]; constructor <;> intro h <;> linarith
  rw [← hsq, sq_eq_sq_iff_eq_or_eq_neg]
  change (b + gpsAlpha s t = R ∨ b + gpsAlpha s t = -R) ↔
    (b = -gpsAlpha s t + R ∨ b = -gpsAlpha s t - R)
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith

/-- Basis-free form of the squared solution set when `gpsU s t = 0`. -/
theorem gpsSqSolSet_orth_of_gpsU_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) :
    gpsSqSolSet s t =
      {p : ℝ × Eucl n | ∃ y ∈ (satDirSubspace s)ᗮ,
        p.2 = gpsV s t + y ∧
          (p.1 = -gpsAlpha s t + Real.sqrt (eqTimeRadiusSq s t + ‖y‖ ^ 2) ∨
           p.1 = -gpsAlpha s t - Real.sqrt (eqTimeRadiusSq s t + ‖y‖ ^ 2))} := by
  rw [gpsSqSolSet_eq_orth hm hs]
  ext ⟨b, x⟩
  simp only [Set.mem_ofPred_eq, hu, norm_zero, smul_zero, add_zero, inner_zero_left]
  refine exists_congr fun y ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hnonneg : 0 ≤ eqTimeRadiusSq s t + ‖y‖ ^ 2 :=
    add_nonneg (eqTimeRadiusSq_nonneg_of_gpsU_eq_zero hm hs hu) (sq_nonneg _)
  let R := Real.sqrt (eqTimeRadiusSq s t + ‖y‖ ^ 2)
  have hsq : (b + gpsAlpha s t) ^ 2 = R ^ 2 ↔
      ‖y‖ ^ 2 + ((0 : ℝ) ^ 2 - 1) * b ^ 2 + 2 * (0 - gpsAlpha s t) * b +
        ‖gpsV s t‖ ^ 2 - gpsBeta s t = 0 := by
    rw [Real.sq_sqrt hnonneg, eqTimeRadiusSq_def]; constructor <;> intro h <;> linarith
  rw [← hsq, sq_eq_sq_iff_eq_or_eq_neg]
  change (b + gpsAlpha s t = R ∨ b + gpsAlpha s t = -R) ↔
    (b = -gpsAlpha s t + R ∨ b = -gpsAlpha s t - R)
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith

/-- When `gpsU s t = 0`, the quadric of solutions equals the affine subspace
`gpsV s t +ᵥ (satDirSubspace s)ᗮ`. -/
theorem solQuadric_of_gpsU_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) :
    solQuadric s t = (AffineSubspace.mk' (gpsV s t) (satDirSubspace s)ᗮ : Set (Eucl n)) := by
  ext x
  rw [mem_solQuadric_iff, gpsSqSolSet_orth_of_gpsU_eq_zero hm hs hu]
  change (∃ b, _) ↔ x ∈ AffineSubspace.mk' (gpsV s t) (satDirSubspace s)ᗮ
  rw [AffineSubspace.mem_mk', vsub_eq_sub]
  constructor
  · rintro ⟨b, y, hy, hx, _⟩
    dsimp only at hx
    rwa [show x - gpsV s t = y by rw [hx]; abel]
  · intro hx
    refine ⟨-gpsAlpha s t + Real.sqrt (eqTimeRadiusSq s t + ‖x - gpsV s t‖ ^ 2),
      x - gpsV s t, hx, ?_, Or.inl rfl⟩
    abel

/-- Explicit translation form `gpsV s t + (satDirSubspace s)ᗮ` of `solQuadric s t` when
`gpsU s t = 0`. -/
theorem solQuadric_eq_vadd_orthogonal_of_gpsU_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) :
    solQuadric s t = {x : Eucl n | ∃ y ∈ (satDirSubspace s)ᗮ, x = gpsV s t + y} := by
  rw [solQuadric_of_gpsU_eq_zero hm hs hu]
  ext x
  change x ∈ AffineSubspace.mk' (gpsV s t) (satDirSubspace s)ᗮ ↔ _
  rw [AffineSubspace.mem_mk', vsub_eq_sub]
  exact ⟨fun hx ↦ ⟨x - gpsV s t, hx, by abel⟩,
    fun ⟨y, hy, hx⟩ ↦ by rwa [show x - gpsV s t = y by rw [hx]; abel]⟩

/-- Affine span of `solQuadric s t` when `gpsU s t = 0`. -/
theorem affineSpan_solQuadric_of_gpsU_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) :
    affineSpan ℝ (solQuadric s t) = AffineSubspace.mk' (gpsV s t) (satDirSubspace s)ᗮ := by
  rw [solQuadric_of_gpsU_eq_zero hm hs hu, AffineSubspace.affineSpan_coe]

/-- When `gpsU s t = 0`, `solQuadric s t` is an affine subspace of dimension `n + 1 - m`. -/
theorem finrank_direction_affineSpan_solQuadric_of_gpsU_eq_zero {s : Fin m → Eucl n}
    {t : Fin m → ℝ} (hm : 0 < m) (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) :
    Module.finrank ℝ (affineSpan ℝ (solQuadric s t)).direction = n + 1 - m := by
  rw [affineSpan_solQuadric_of_gpsU_eq_zero hm hs hu, AffineSubspace.direction_mk',
    finrank_satDirSubspace_orthogonal hm hs]

/-- Boundary case `m = n + 1` (`k = 0`) with `gpsU s t = 0`: `solQuadric s t` is `{gpsV s t}`. -/
theorem solQuadric_of_gpsU_eq_zero_of_card_eq_add_one {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : m = n + 1) (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) :
    solQuadric s t = {gpsV s t} := by
  have hm0 : 0 < m := by omega
  have hbot : (satDirSubspace s)ᗮ = ⊥ := Submodule.finrank_eq_zero.mp (by
    rw [finrank_satDirSubspace_orthogonal hm0 hs, hm]; omega)
  rw [solQuadric_of_gpsU_eq_zero hm0 hs hu, hbot]
  ext x
  change x ∈ AffineSubspace.mk' (gpsV s t) ⊥ ↔ x = gpsV s t
  rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_bot, sub_eq_zero]

/-- Boundary case `m = n + 1` (`k = 0`) with `gpsU s t = 0`: `gpsSqSolSet s t` consists of the
two points `(-α ± r, v)`. -/
theorem gpsSqSolSet_of_gpsU_eq_zero_of_card_eq_add_one {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : m = n + 1) (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) :
    gpsSqSolSet s t =
      {(-gpsAlpha s t + eqTimeRadius s t, gpsV s t),
       (-gpsAlpha s t - eqTimeRadius s t, gpsV s t)} := by
  have hm0 : 0 < m := by omega
  have hbot : (satDirSubspace s)ᗮ = ⊥ := Submodule.finrank_eq_zero.mp (by
    rw [finrank_satDirSubspace_orthogonal hm0 hs, hm]; omega)
  rw [gpsSqSolSet_orth_of_gpsU_eq_zero hm0 hs hu, hbot]
  ext ⟨b, x⟩
  simp only [Set.mem_ofPred_eq, Submodule.mem_bot, exists_eq_left, add_zero, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ← eqTimeRadius_def,
    Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  tauto

/-- Boundary case `m = 1`: `solQuadric s t` is the whole space `Eucl n`. -/
theorem solQuadric_of_card_eq_one {s : Fin m → Eucl n} {t : Fin m → ℝ} (hm : m = 1) :
    solQuadric s t = Set.univ := by
  subst hm
  have hs : AffineIndependent ℝ s := affineIndependent_of_subsingleton ℝ s
  have hu : gpsU s t = 0 := gpsU_eq_zero_of_card_eq_one rfl
  have hU : satDirSubspace s = ⊥ := Submodule.finrank_eq_zero.mp (by
    rw [(finrank_satDirSubspace_eq_iff_affineIndependent s Nat.one_pos).mpr hs])
  rw [solQuadric_of_gpsU_eq_zero Nat.one_pos hs hu, hU, Submodule.bot_orthogonal_eq_top]
  ext x
  change x ∈ AffineSubspace.mk' (gpsV s t) ⊤ ↔ x ∈ Set.univ
  simp

private theorem sqrt_eqTimeRadiusSq_add_sum_pos {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) {y : Fin k → ℝ}
    (h : 1 < m ∨ y ≠ 0) :
    0 < Real.sqrt (eqTimeRadiusSq s t + ∑ j : Fin k, y j ^ 2) := by
  rw [Real.sqrt_pos]
  rcases h with h1lt | hy
  · have hr : 0 < eqTimeRadiusSq s t := by
      rw [← eqTimeRadius_sq_of_gpsU_eq_zero hm hs hu]
      exact sq_pos_of_pos ((eqTimeRadius_pos_iff hm hs hu).mpr h1lt)
    exact add_pos_of_pos_of_nonneg hr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · obtain ⟨j₀, hj₀⟩ : ∃ j : Fin k, y j ≠ 0 := Function.ne_iff.mp hy
    have hsum : 0 < ∑ j : Fin k, y j ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ j₀))
    exact add_pos_of_nonneg_of_pos (eqTimeRadiusSq_nonneg_of_gpsU_eq_zero hm hs hu) hsum

private theorem sqrt_eqTimeRadiusSq_add_norm_sq_pos {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) {y : Eucl n}
    (h : 1 < m ∨ y ≠ 0) :
    0 < Real.sqrt (eqTimeRadiusSq s t + ‖y‖ ^ 2) := by
  rw [Real.sqrt_pos]
  rcases h with h1lt | hy
  · have hr : 0 < eqTimeRadiusSq s t := by
      rw [← eqTimeRadius_sq_of_gpsU_eq_zero hm hs hu]
      exact sq_pos_of_pos ((eqTimeRadius_pos_iff hm hs hu).mpr h1lt)
    exact add_pos_of_pos_of_nonneg hr (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (eqTimeRadiusSq_nonneg_of_gpsU_eq_zero hm hs hu)
      (sq_pos_of_pos (norm_pos_iff.mpr hy))

/-- When `gpsU s t = 0`, the `- √(...)` branch always satisfies the unsquared GPS equations. -/
theorem mem_gpsSolSet_sub_sqrt_of_gpsU_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m)
    (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) (y : Fin k → ℝ) :
    (-gpsAlpha s t - Real.sqrt (eqTimeRadiusSq s t + ∑ j : Fin k, y j ^ 2),
      gpsV s t + ∑ j : Fin k, y j • (w j : Eucl n)) ∈ gpsSolSet s t := by
  rw [mem_gpsSolSet_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [gpsSqSolSet_of_gpsU_eq_zero w hm hs hu]; exact ⟨y, rfl, Or.inr rfl⟩
  · dsimp only; rw [gpsAlpha_eq_neg_of_gpsU_eq_zero hm hs hu i, neg_neg]
    exact sub_le_self _ (Real.sqrt_nonneg _)

/-- Basis-free form of `mem_gpsSolSet_sub_sqrt_of_gpsU_eq_zero`. -/
theorem mem_gpsSolSet_sub_sqrt_orth_of_gpsU_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) {y : Eucl n}
    (hy : y ∈ (satDirSubspace s)ᗮ) :
    (-gpsAlpha s t - Real.sqrt (eqTimeRadiusSq s t + ‖y‖ ^ 2), gpsV s t + y) ∈
      gpsSolSet s t := by
  rw [mem_gpsSolSet_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [gpsSqSolSet_orth_of_gpsU_eq_zero hm hs hu]; exact ⟨y, hy, rfl, Or.inr rfl⟩
  · dsimp only; rw [gpsAlpha_eq_neg_of_gpsU_eq_zero hm hs hu i, neg_neg]
    exact sub_le_self _ (Real.sqrt_nonneg _)

/-- When `gpsU s t = 0` and the square root is strictly positive, the `+ √(...)` branch does not
satisfy the unsquared GPS equations. -/
theorem notMem_gpsSolSet_add_sqrt_of_gpsU_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m)
    (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) {y : Fin k → ℝ}
    (hr : 0 < Real.sqrt (eqTimeRadiusSq s t + ∑ j : Fin k, y j ^ 2)) :
    (-gpsAlpha s t + Real.sqrt (eqTimeRadiusSq s t + ∑ j : Fin k, y j ^ 2),
      gpsV s t + ∑ j : Fin k, y j • (w j : Eucl n)) ∉ gpsSolSet s t := by
  intro hmem
  have hineq := ((mem_gpsSolSet_iff.mp hmem).2) ⟨0, hm⟩
  dsimp only at hineq
  rw [gpsAlpha_eq_neg_of_gpsU_eq_zero hm hs hu ⟨0, hm⟩, neg_neg] at hineq
  linarith

/-- Whenever `1 < m` or `y ≠ 0`, the `+ √(...)` branch does not lie in `gpsSolSet s t`. Note that
when `m = 1` and `y = 0`, the two branches coincide (`+ 0 = - 0`). -/
theorem notMem_gpsSolSet_add_sqrt_of_gpsU_eq_zero_of_gt_one_or_ne_zero {s : Fin m → Eucl n}
    {t : Fin m → ℝ} (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m)
    (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) {y : Fin k → ℝ}
    (h : 1 < m ∨ y ≠ 0) :
    (-gpsAlpha s t + Real.sqrt (eqTimeRadiusSq s t + ∑ j : Fin k, y j ^ 2),
      gpsV s t + ∑ j : Fin k, y j • (w j : Eucl n)) ∉ gpsSolSet s t :=
  notMem_gpsSolSet_add_sqrt_of_gpsU_eq_zero w hm hs hu
    (sqrt_eqTimeRadiusSq_add_sum_pos hm hs hu h)

/-- Basis-free non-membership of the `+ √(...)` branch in `gpsSolSet s t` whenever
`1 < m ∨ y ≠ 0`. -/
theorem notMem_gpsSolSet_add_sqrt_orth_of_gpsU_eq_zero_of_gt_one_or_ne_zero {s : Fin m → Eucl n}
    {t : Fin m → ℝ} (hm : 0 < m) (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0)
    {y : Eucl n} (h : 1 < m ∨ y ≠ 0) :
    (-gpsAlpha s t + Real.sqrt (eqTimeRadiusSq s t + ‖y‖ ^ 2), gpsV s t + y) ∉
      gpsSolSet s t := by
  intro hmem
  have hineq := ((mem_gpsSolSet_iff.mp hmem).2) ⟨0, hm⟩
  dsimp only at hineq
  rw [gpsAlpha_eq_neg_of_gpsU_eq_zero hm hs hu ⟨0, hm⟩, neg_neg] at hineq
  have hr := sqrt_eqTimeRadiusSq_add_norm_sq_pos hm hs hu h
  linarith

/-- Exact description of `gpsSolSet s t` when `gpsU s t = 0` (holding unconditionally for all
`m ≥ 1`). -/
theorem gpsSolSet_of_gpsU_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m)
    (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) :
    gpsSolSet s t =
      {p : ℝ × Eucl n | ∃ y : Fin k → ℝ,
        p.2 = gpsV s t + ∑ j : Fin k, y j • (w j : Eucl n) ∧
          p.1 = -gpsAlpha s t - Real.sqrt (eqTimeRadiusSq s t + ∑ j : Fin k, y j ^ 2)} := by
  ext ⟨b, x⟩
  constructor
  · intro hmem
    obtain ⟨hsq, hineq⟩ := mem_gpsSolSet_iff.mp hmem
    rw [gpsSqSolSet_of_gpsU_eq_zero w hm hs hu] at hsq
    obtain ⟨y, hx, hb | hb⟩ := hsq
    · have hle : b ≤ -gpsAlpha s t := by
        simpa [gpsAlpha_eq_neg_of_gpsU_eq_zero hm hs hu ⟨0, hm⟩] using hineq ⟨0, hm⟩
      have hr0 : Real.sqrt (eqTimeRadiusSq s t + ∑ j : Fin k, y j ^ 2) = 0 :=
        le_antisymm (by linarith) (Real.sqrt_nonneg _)
      exact ⟨y, hx, by linarith⟩
    · exact ⟨y, hx, hb⟩
  · rintro ⟨y, hx, hb⟩
    rw [show (b, x) = (-gpsAlpha s t - Real.sqrt (eqTimeRadiusSq s t + ∑ j : Fin k, y j ^ 2),
      gpsV s t + ∑ j : Fin k, y j • (w j : Eucl n)) from Prod.ext hb hx]
    exact mem_gpsSolSet_sub_sqrt_of_gpsU_eq_zero w hm hs hu y

/-- Basis-free description of `gpsSolSet s t` when `gpsU s t = 0`. -/
theorem gpsSolSet_orth_of_gpsU_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) :
    gpsSolSet s t =
      {p : ℝ × Eucl n | ∃ y ∈ (satDirSubspace s)ᗮ,
        p.2 = gpsV s t + y ∧
          p.1 = -gpsAlpha s t - Real.sqrt (eqTimeRadiusSq s t + ‖y‖ ^ 2)} := by
  ext ⟨b, x⟩
  constructor
  · intro hmem
    obtain ⟨hsq, hineq⟩ := mem_gpsSolSet_iff.mp hmem
    rw [gpsSqSolSet_orth_of_gpsU_eq_zero hm hs hu] at hsq
    obtain ⟨y, hy, hx, hb | hb⟩ := hsq
    · have hle : b ≤ -gpsAlpha s t := by
        simpa [gpsAlpha_eq_neg_of_gpsU_eq_zero hm hs hu ⟨0, hm⟩] using hineq ⟨0, hm⟩
      have hr0 : Real.sqrt (eqTimeRadiusSq s t + ‖y‖ ^ 2) = 0 :=
        le_antisymm (by linarith) (Real.sqrt_nonneg _)
      exact ⟨y, hy, hx, by linarith⟩
    · exact ⟨y, hy, hx, hb⟩
  · rintro ⟨y, hy, hx, hb⟩
    rw [show (b, x) = (-gpsAlpha s t - Real.sqrt (eqTimeRadiusSq s t + ‖y‖ ^ 2),
      gpsV s t + y) from Prod.ext hb hx]
    exact mem_gpsSolSet_sub_sqrt_orth_of_gpsU_eq_zero hm hs hu hy

end EqualPseudoranges

/-! ## Two satellites in view (`m = 2`) -/

section TwoSatellites
variable {n m : ℕ}

/-- Two points `s 0, s 1 : Eucl n` are affinely independent if and only if they are distinct. -/
theorem affineIndependent_fin2_iff (s : Fin 2 → Eucl n) :
    AffineIndependent ℝ s ↔ s 0 ≠ s 1 := by
  refine ⟨fun hs h ↦ Fin.zero_ne_one (hs.injective h), fun hne ↦ ?_⟩
  convert affineIndependent_of_ne ℝ hne
  ext i j
  fin_cases i <;> rfl

/-- For two satellites, `satDirSubspace s` is the line spanned by `s 0 - s 1`. -/
theorem satDirSubspace_fin2 (s : Fin 2 → Eucl n) :
    satDirSubspace s = Submodule.span ℝ {s 0 - s 1} := by
  rw [satDirSubspace_eq_span_sub s (by decide : 0 < 2)]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
    · simp
    · change s 1 - s 0 ∈ Submodule.span ℝ {s 0 - s 1}
      rw [show s 1 - s 0 = -(s 0 - s 1) by abel]
      exact Submodule.neg_mem _ (Submodule.subset_span rfl)
  · rintro _ rfl
    rw [show s 0 - s 1 = -(s 1 - s 0) by abel]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨1, rfl⟩)

/-- Explicit formula for `gpsU s t` when `m = 2` and `s 0 ≠ s 1`. -/
theorem gpsU_fin2 {s : Fin 2 → Eucl n} (hs : AffineIndependent ℝ s) (t : Fin 2 → ℝ) :
    gpsU s t = ((t 0 - t 1) / ‖s 0 - s 1‖ ^ 2) • (s 0 - s 1) := by
  have hm : (0 : ℕ) < 2 := by decide
  have hu_mem : gpsU s t ∈ Submodule.span ℝ {s 0 - s 1} :=
    satDirSubspace_fin2 s ▸ gpsU_mem_satDirSubspace hm hs
  obtain ⟨δ, hδ⟩ := Submodule.mem_span_singleton.mp hu_mem
  have h0 := inner_sat_gpsU_sub_gpsAlpha (t := t) hm hs 0
  have h1 := inner_sat_gpsU_sub_gpsAlpha (t := t) hm hs 1
  have hdiff : inner ℝ (s 0 - s 1) (gpsU s t) = t 0 - t 1 := by rw [inner_sub_left]; linarith
  have hinner : inner ℝ (s 0 - s 1) (gpsU s t) = δ * ‖s 0 - s 1‖ ^ 2 := by
    rw [← hδ, inner_smul_right, real_inner_self_eq_norm_sq, mul_comm]
  have hd_ne : ‖s 0 - s 1‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((affineIndependent_fin2_iff s).mp hs))
  have hδ_eq : δ = (t 0 - t 1) / ‖s 0 - s 1‖ ^ 2 := by field_simp [hd_ne]; linarith [hdiff, hinner]
  rw [← hδ, hδ_eq]

/-- Formula for `‖gpsU s t‖` when `m = 2` and `s 0 ≠ s 1`. -/
theorem norm_gpsU_fin2 {s : Fin 2 → Eucl n} (hs : AffineIndependent ℝ s) (t : Fin 2 → ℝ) :
    ‖gpsU s t‖ = |t 0 - t 1| / ‖s 0 - s 1‖ := by
  have hd_pos : 0 < ‖s 0 - s 1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr ((affineIndependent_fin2_iff s).mp hs))
  rw [gpsU_fin2 hs t, norm_smul, Real.norm_eq_abs, abs_div, abs_sq, sq]
  field_simp [ne_of_gt hd_pos]

private theorem mem_gpsSqSolSet_fin2_aux {s : Fin 2 → Eucl n} (hs : AffineIndependent ℝ s)
    (t : Fin 2 → ℝ) {ε : ℝ} (hε : ε ^ 2 = 1) :
    ((t 0 + t 1 + ε * ‖s 0 - s 1‖) / 2,
      (2 : ℝ)⁻¹ • (s 0 + s 1 + (ε * ‖s 0 - s 1‖) • gpsU s t)) ∈ gpsSqSolSet s t := by
  rw [mem_gpsSqSolSet_iff]
  intro i
  set d := ‖s 0 - s 1‖
  have hd_ne : d ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((affineIndependent_fin2_iff s).mp hs))
  have hdu : (ε * d) • gpsU s t = (ε * (t 0 - t 1) / d) • (s 0 - s 1) := by
    rw [gpsU_fin2 hs t, smul_smul]; congr 1; dsimp only [d]; field_simp [hd_ne]
  rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
  · have hdiff : s 0 - (2 : ℝ)⁻¹ • (s 0 + s 1 + (ε * d) • gpsU s t) =
        ((1 - ε * (t 0 - t 1) / d) / 2) • (s 0 - s 1) := by
      rw [hdu]; ext j; simp; ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hcalc : ((1 - ε * (t 0 - t 1) / d) / 2) ^ 2 * d ^ 2 =
        ((d - ε * (t 0 - t 1)) / 2) ^ 2 := by field_simp [hd_ne]
    have hrhs : (t 0 - (t 0 + t 1 + ε * d) / 2) ^ 2 = (((t 0 - t 1) - ε * d) / 2) ^ 2 := by ring
    have hsub : ((d - ε * (t 0 - t 1)) / 2) ^ 2 - (((t 0 - t 1) - ε * d) / 2) ^ 2 =
        (1 - ε ^ 2) * (d ^ 2 - (t 0 - t 1) ^ 2) / 4 := by ring
    rw [hε, sub_self, zero_mul, zero_div] at hsub
    rw [hcalc, hrhs]; linarith
  · have hdiff : s 1 - (2 : ℝ)⁻¹ • (s 0 + s 1 + (ε * d) • gpsU s t) =
        ((-1 - ε * (t 0 - t 1) / d) / 2) • (s 0 - s 1) := by
      rw [hdu]; ext j; simp; ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hcalc : ((-1 - ε * (t 0 - t 1) / d) / 2) ^ 2 * d ^ 2 =
        ((d + ε * (t 0 - t 1)) / 2) ^ 2 := by field_simp [hd_ne]; ring
    have hrhs : (t 1 - (t 0 + t 1 + ε * d) / 2) ^ 2 = ((-(t 0 - t 1) - ε * d) / 2) ^ 2 := by ring
    have hsub : ((d + ε * (t 0 - t 1)) / 2) ^ 2 - ((-(t 0 - t 1) - ε * d) / 2) ^ 2 =
        (1 - ε ^ 2) * (d ^ 2 - (t 0 - t 1) ^ 2) / 4 := by ring
    rw [hε, sub_self, zero_mul, zero_div] at hsub
    rw [hcalc, hrhs]; linarith

/-- First explicit solution of `gpsSqSolSet s t` for two distinct satellites (`m = 2`). -/
theorem mem_gpsSqSolSet_fin2_add {s : Fin 2 → Eucl n} (hs : AffineIndependent ℝ s)
    (t : Fin 2 → ℝ) :
    ((t 0 + t 1 + ‖s 0 - s 1‖) / 2,
      (2 : ℝ)⁻¹ • (s 0 + s 1 + ‖s 0 - s 1‖ • gpsU s t)) ∈ gpsSqSolSet s t := by
  simpa using mem_gpsSqSolSet_fin2_aux hs t (ε := 1) (by norm_num)

/-- Second explicit solution of `gpsSqSolSet s t` for two distinct satellites (`m = 2`). -/
theorem mem_gpsSqSolSet_fin2_sub {s : Fin 2 → Eucl n} (hs : AffineIndependent ℝ s)
    (t : Fin 2 → ℝ) :
    ((t 0 + t 1 - ‖s 0 - s 1‖) / 2,
      (2 : ℝ)⁻¹ • (s 0 + s 1 - ‖s 0 - s 1‖ • gpsU s t)) ∈ gpsSqSolSet s t := by
  simpa [sub_eq_add_neg, neg_smul] using mem_gpsSqSolSet_fin2_aux hs t (ε := -1) (by norm_num)

/-- The two explicit `m = 2` solutions are distinct whenever `s 0 ≠ s 1`. -/
theorem fin2_sol_add_ne_sub {s : Fin 2 → Eucl n} (hs : AffineIndependent ℝ s) (t : Fin 2 → ℝ) :
    ((t 0 + t 1 + ‖s 0 - s 1‖) / 2,
      (2 : ℝ)⁻¹ • (s 0 + s 1 + ‖s 0 - s 1‖ • gpsU s t)) ≠
    ((t 0 + t 1 - ‖s 0 - s 1‖) / 2,
      (2 : ℝ)⁻¹ • (s 0 + s 1 - ‖s 0 - s 1‖ • gpsU s t)) := by
  intro h; have hfst := congrArg Prod.fst h
  have hd_pos : 0 < ‖s 0 - s 1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr ((affineIndependent_fin2_iff s).mp hs))
  linarith

/-- Any two distinct satellites yield at least two solutions in `gpsSqSolSet s t`. -/
theorem gpsSqSolSet_nontrivial_of_fin2 {s : Fin 2 → Eucl n} (hs : AffineIndependent ℝ s)
    (t : Fin 2 → ℝ) : (gpsSqSolSet s t).Nontrivial :=
  ⟨_, mem_gpsSqSolSet_fin2_add hs t, _, mem_gpsSqSolSet_fin2_sub hs t, fin2_sol_add_ne_sub hs t⟩

/-- General `m = 2` form of `gpsSqSolSet_nontrivial_of_fin2`. -/
theorem gpsSqSolSet_nontrivial_of_card_eq_two {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : m = 2) (hs : AffineIndependent ℝ s) : (gpsSqSolSet s t).Nontrivial := by
  subst hm; exact gpsSqSolSet_nontrivial_of_fin2 hs t

end TwoSatellites

/-! ## Idiosyncratic degenerate case (`g(b, 0) = 0` for all `b`) -/

section CollinearDegenerateCase
variable {n m k : ℕ}

/-- The univariate polynomial `g(b, 0)` obtained by setting `y = 0` in `gpsG s t b y`. -/
@[expose] def gpsG0 (s : Fin m → Eucl n) (t : Fin m → ℝ) (b : ℝ) : ℝ :=
  (‖gpsU s t‖ ^ 2 - 1) * b ^ 2 +
    2 * (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) * b + ‖gpsV s t‖ ^ 2 - gpsBeta s t

theorem gpsG0_def (s : Fin m → Eucl n) (t : Fin m → ℝ) (b : ℝ) :
    gpsG0 s t b = (‖gpsU s t‖ ^ 2 - 1) * b ^ 2 +
      2 * (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) * b +
      ‖gpsV s t‖ ^ 2 - gpsBeta s t := rfl

@[simp] theorem gpsG_zero (s : Fin m → Eucl n) (t : Fin m → ℝ) (b : ℝ) :
    gpsG s t b (0 : Fin k → ℝ) = gpsG0 s t b := by simp [gpsG_def, gpsG0_def]

/-- `g(b, 0) = 0` for all `b` if and only if the quadratic, linear, and constant coefficients of
`gpsG0` all vanish. -/
theorem forall_gpsG0_eq_zero_iff_coeffs (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    (∀ b : ℝ, gpsG0 s t b = 0) ↔
      ‖gpsU s t‖ = 1 ∧ inner ℝ (gpsU s t) (gpsV s t) = gpsAlpha s t ∧
        ‖gpsV s t‖ ^ 2 = gpsBeta s t := by
  constructor
  · intro hg
    have h0 := hg 0; have h1 := hg 1; have hm1 := hg (-1)
    simp only [gpsG0_def] at h0 h1 hm1
    have hβ : ‖gpsV s t‖ ^ 2 = gpsBeta s t := by linarith
    have hα : inner ℝ (gpsU s t) (gpsV s t) = gpsAlpha s t := by linarith
    have hu2 : ‖gpsU s t‖ ^ 2 = 1 := by linarith
    exact ⟨by nlinarith [norm_nonneg (gpsU s t)], hα, hβ⟩
  · rintro ⟨hu, hα, hβ⟩ b; rw [gpsG0_def, hu, hα, hβ]; ring

/-- If `gpsG0 s t b = 0` for all `b`, then `‖gpsU s t‖ = 1`. -/
theorem norm_gpsU_eq_one_of_forall_gpsG0_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hg : ∀ b : ℝ, gpsG0 s t b = 0) : ‖gpsU s t‖ = 1 :=
  ((forall_gpsG0_eq_zero_iff_coeffs s t).mp hg).1

/-- If `gpsG0 s t b = 0` for all `b`, then `⟨gpsU s t, gpsV s t⟩ = gpsAlpha s t`. -/
theorem inner_gpsU_gpsV_eq_gpsAlpha_of_forall_gpsG0_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hg : ∀ b : ℝ, gpsG0 s t b = 0) : inner ℝ (gpsU s t) (gpsV s t) = gpsAlpha s t :=
  ((forall_gpsG0_eq_zero_iff_coeffs s t).mp hg).2.1

/-- If `gpsG0 s t b = 0` for all `b`, then `‖gpsV s t‖ ^ 2 = gpsBeta s t`. -/
theorem norm_gpsV_sq_eq_gpsBeta_of_forall_gpsG0_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hg : ∀ b : ℝ, gpsG0 s t b = 0) : ‖gpsV s t‖ ^ 2 = gpsBeta s t :=
  ((forall_gpsG0_eq_zero_iff_coeffs s t).mp hg).2.2

/-- Characterization of `gpsSqSolSet s t` when `gpsG0 s t b = 0` for all `b`. -/
theorem gpsSqSolSet_of_forall_gpsG0_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hg : ∀ b : ℝ, gpsG0 s t b = 0) :
    gpsSqSolSet s t = {p : ℝ × Eucl n | p.2 = gpsV s t + p.1 • gpsU s t} := by
  obtain ⟨hu, hα, hβ⟩ := (forall_gpsG0_eq_zero_iff_coeffs s t).mp hg
  rw [gpsSqSolSet_eq_orth hm hs]; ext ⟨b, x⟩
  simp only [Set.mem_ofPred_eq, hu, hα, hβ]
  constructor
  · rintro ⟨y, _, hx, hy⟩
    have hy0 : y = 0 := norm_eq_zero.mp (by nlinarith)
    rw [hx, hy0, add_zero]
  · intro hx; exact ⟨0, Submodule.zero_mem _, by rw [hx, add_zero], by simp⟩

/-- Basis-free `gpsG` wrapper for `gpsSqSolSet_of_forall_gpsG0_eq_zero`. -/
theorem gpsSqSolSet_of_forall_gpsG_zero_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (hg : ∀ b : ℝ, gpsG s t b (0 : Fin k → ℝ) = 0) :
    gpsSqSolSet s t = {p : ℝ × Eucl n | p.2 = gpsV s t + p.1 • gpsU s t} :=
  gpsSqSolSet_of_forall_gpsG0_eq_zero hm hs (fun b ↦ by simpa using hg b)

/-- Parametric line form of `solQuadric s t` when `gpsG0 s t b = 0` for all `b`. -/
theorem solQuadric_of_forall_gpsG0_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hg : ∀ b : ℝ, gpsG0 s t b = 0) :
    solQuadric s t = {x : Eucl n | ∃ b : ℝ, x = gpsV s t + b • gpsU s t} := by
  ext x; rw [mem_solQuadric_iff, gpsSqSolSet_of_forall_gpsG0_eq_zero hm hs hg]; rfl

/-- `gpsG` wrapper for `solQuadric_of_forall_gpsG0_eq_zero`. -/
theorem solQuadric_of_forall_gpsG_zero_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (hg : ∀ b : ℝ, gpsG s t b (0 : Fin k → ℝ) = 0) :
    solQuadric s t = {x : Eucl n | ∃ b : ℝ, x = gpsV s t + b • gpsU s t} :=
  solQuadric_of_forall_gpsG0_eq_zero hm hs (fun b ↦ by simpa using hg b)

/-- Affine subspace form `gpsV s t +ᵥ span {gpsU s t}` of `solQuadric s t` when `gpsG0 s t b = 0`
for all `b`. -/
theorem solQuadric_eq_mk'_span_gpsU_of_forall_gpsG0_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hg : ∀ b : ℝ, gpsG0 s t b = 0) :
    solQuadric s t =
      (AffineSubspace.mk' (gpsV s t) (Submodule.span ℝ {gpsU s t}) : Set (Eucl n)) := by
  rw [solQuadric_of_forall_gpsG0_eq_zero hm hs hg]; ext x
  change (∃ b : ℝ, x = gpsV s t + b • gpsU s t) ↔
    x ∈ AffineSubspace.mk' (gpsV s t) (Submodule.span ℝ {gpsU s t})
  rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  exact ⟨fun ⟨b, hx⟩ ↦ ⟨b, by rw [hx]; abel⟩, fun ⟨b, hx⟩ ↦ ⟨b, eq_add_of_sub_eq' hx.symm⟩⟩

/-- Dual characterization of pairs `(t', s')` compatible with all solutions in `gpsSqSolSet s t`
when `gpsG0 s t b = 0` for all `b`. -/
theorem mem_dual_gpsSqSolSet_iff_of_forall_gpsG0_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hg : ∀ b : ℝ, gpsG0 s t b = 0)
    (t' : ℝ) (s' : Eucl n) :
    (∀ p ∈ gpsSqSolSet s t, ‖s' - p.2‖ ^ 2 - (t' - p.1) ^ 2 = 0) ↔
      s' = gpsV s t + t' • gpsU s t := by
  have hu := norm_gpsU_eq_one_of_forall_gpsG0_eq_zero hg
  rw [gpsSqSolSet_of_forall_gpsG0_eq_zero hm hs hg]
  constructor
  · intro h
    have hfor : ∀ b : ℝ,
        ‖(s' - gpsV s t) - b • gpsU s t‖ ^ 2 - (t' - b) ^ 2 = 0 := fun b ↦ by
      simpa [sub_sub] using h (b, gpsV s t + b • gpsU s t) rfl
    have hexp : ∀ b : ℝ,
        ‖s' - gpsV s t‖ ^ 2 - t' ^ 2 +
          2 * (t' - inner ℝ (gpsU s t) (s' - gpsV s t)) * b = 0 := fun b ↦ by
      have hb := hfor b
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu,
        inner_smul_right, real_inner_comm (gpsU s t) (s' - gpsV s t)] at hb
      linarith
    have h0 := hexp 0
    have h1 := hexp 1
    have hnorm : ‖s' - gpsV s t‖ ^ 2 = t' ^ 2 := by linarith
    have ht' : inner ℝ (gpsU s t) (s' - gpsV s t) = t' := by linarith
    let w : Eucl n := s' - gpsV s t - inner ℝ (gpsU s t) (s' - gpsV s t) • gpsU s t
    have hw_orth : inner ℝ w (gpsU s t) = 0 := by
      dsimp [w]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu,
        real_inner_comm (gpsU s t) (s' - gpsV s t)]
      ring
    have hdecomp : s' - gpsV s t = w + inner ℝ (gpsU s t) (s' - gpsV s t) • gpsU s t := by
      dsimp [w]; abel
    have hw_sq : ‖w‖ ^ 2 = 0 := by
      have hpyth : ‖s' - gpsV s t‖ ^ 2 =
          ‖w‖ ^ 2 + ‖inner ℝ (gpsU s t) (s' - gpsV s t) • gpsU s t‖ ^ 2 := by
        conv_lhs => rw [hdecomp]
        rw [norm_add_sq_real, inner_smul_right, hw_orth]
        ring
      rw [norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs, ht', hnorm] at hpyth
      linarith
    have hw0 : w = 0 := norm_eq_zero.mp (by nlinarith)
    have hs'_sub : s' - gpsV s t = t' • gpsU s t := by
      rw [hdecomp, hw0, zero_add, ht']
    exact eq_add_of_sub_eq' hs'_sub
  · rintro rfl p hp
    have hp' : p.2 = gpsV s t + p.1 • gpsU s t := hp
    rw [hp', show gpsV s t + t' • gpsU s t - (gpsV s t + p.1 • gpsU s t) =
      (t' - p.1) • gpsU s t by ext j; simp; ring]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu]
    ring

/-- Collinearity of all spatial positions occurring in the dual locus when `gpsG0 s t b = 0` for
all `b`. -/
theorem collinear_dual_gpsSqSolSet_of_forall_gpsG0_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hg : ∀ b : ℝ, gpsG0 s t b = 0) :
    Collinear ℝ
      {s' : Eucl n | ∃ t' : ℝ, ∀ p ∈ gpsSqSolSet s t, ‖s' - p.2‖ ^ 2 - (t' - p.1) ^ 2 = 0} := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨gpsV s t, gpsU s t, ?_⟩
  rintro s' ⟨t', ht'⟩
  refine ⟨t', ?_⟩
  have heq := (mem_dual_gpsSqSolSet_iff_of_forall_gpsG0_eq_zero hm hs hg t' s').mp ht'
  rw [heq, vadd_eq_add, add_comm]

/-- In particular, every satellite position satisfies `s i = gpsV s t + t i • gpsU s t` when
`gpsG0 s t b = 0` for all `b`. -/
theorem sat_eq_gpsV_add_smul_gpsU_of_forall_gpsG0_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hg : ∀ b : ℝ, gpsG0 s t b = 0) (i : Fin m) :
    s i = gpsV s t + t i • gpsU s t := by
  rw [← mem_dual_gpsSqSolSet_iff_of_forall_gpsG0_eq_zero hm hs hg (t i) (s i)]
  intro p hp
  rw [mem_gpsSqSolSet_iff.mp hp i, sub_self]

/-- In the degenerate case `gpsG0 s t b = 0` for all `b`, `solQuadric s t` equals
`satAffSubspace s`. -/
theorem solQuadric_eq_satAffSubspace_of_forall_gpsG0_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hg : ∀ b : ℝ, gpsG0 s t b = 0) :
    solQuadric s t = (satAffSubspace s : Set (Eucl n)) := by
  have hle : satDirSubspace s ≤ Submodule.span ℝ {gpsU s t} := by
    rw [satDirSubspace_eq_span_sub s hm, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [sat_eq_gpsV_add_smul_gpsU_of_forall_gpsG0_eq_zero hm hs hg i,
      sat_eq_gpsV_add_smul_gpsU_of_forall_gpsG0_eq_zero hm hs hg ⟨0, hm⟩,
      show gpsV s t + t i • gpsU s t - (gpsV s t + t ⟨0, hm⟩ • gpsU s t) =
        (t i - t ⟨0, hm⟩) • gpsU s t by ext j; simp; ring]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hdir : satDirSubspace s = Submodule.span ℝ {gpsU s t} :=
    le_antisymm hle
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (gpsU_mem_satDirSubspace hm hs)))
  rw [solQuadric_eq_mk'_span_gpsU_of_forall_gpsG0_eq_zero hm hs hg, ← hdir]
  have hv := gpsV_mem_satAffSubspace (t := t) hm hs
  ext x
  change x ∈ AffineSubspace.mk' (gpsV s t) (satDirSubspace s) ↔ x ∈ satAffSubspace s
  rw [AffineSubspace.mem_mk', vsub_eq_sub, mem_satAffSubspace_iff_sub_mem ⟨0, hm⟩]
  have hv0 : gpsV s t - s ⟨0, hm⟩ ∈ satDirSubspace s :=
    (mem_satAffSubspace_iff_sub_mem ⟨0, hm⟩).mp hv
  exact ⟨fun hx ↦ by simpa [sub_add_sub_cancel] using (satDirSubspace s).add_mem hx hv0,
    fun hx ↦ by simpa [sub_sub_sub_cancel_right] using (satDirSubspace s).sub_mem hx hv0⟩

/-- In the degenerate case `gpsG0 s t b = 0` for all `b`, `solQuadric s t` is an affine line
(dimension `1`). -/
theorem finrank_direction_affineSpan_solQuadric_of_forall_gpsG0_eq_zero {s : Fin m → Eucl n}
    {t : Fin m → ℝ} (hm : 0 < m) (hs : AffineIndependent ℝ s) (hg : ∀ b : ℝ, gpsG0 s t b = 0) :
    Module.finrank ℝ (affineSpan ℝ (solQuadric s t)).direction = 1 := by
  have hu_ne : gpsU s t ≠ 0 :=
    norm_pos_iff.mp (by rw [norm_gpsU_eq_one_of_forall_gpsG0_eq_zero hg]; exact one_pos)
  rw [solQuadric_eq_mk'_span_gpsU_of_forall_gpsG0_eq_zero hm hs hg,
    AffineSubspace.affineSpan_coe, AffineSubspace.direction_mk', finrank_span_singleton hu_ne]

/-- When `m = 2`, `gpsG0 s t b = 0` for all `b` if and only if `|t 0 - t 1| = ‖s 0 - s 1‖`. -/
theorem forall_gpsG0_eq_zero_iff_fin2 {s : Fin 2 → Eucl n} {t : Fin 2 → ℝ}
    (hs : AffineIndependent ℝ s) :
    (∀ b : ℝ, gpsG0 s t b = 0) ↔ |t 0 - t 1| = ‖s 0 - s 1‖ := by
  have hd_ne : ‖s 0 - s 1‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((affineIndependent_fin2_iff s).mp hs))
  constructor
  · intro hg
    have hnorm := norm_gpsU_eq_one_of_forall_gpsG0_eq_zero hg
    rw [norm_gpsU_fin2 hs t] at hnorm
    exact (div_eq_one_iff_eq hd_ne).mp hnorm
  · intro ht b
    have hm : (0 : ℕ) < 2 := by decide
    have hu_norm : ‖gpsU s t‖ = 1 := by
      rw [norm_gpsU_fin2 hs t, ht, div_self hd_ne]
    have hu_ne : gpsU s t ≠ 0 := norm_pos_iff.mp (hu_norm ▸ one_pos)
    let x : Eucl n := gpsV s t + b • gpsU s t
    have hx_aff : x ∈ satAffSubspace s := by
      rw [mem_satAffSubspace_iff_sub_mem 0]
      have hx_sub : x - s 0 = (gpsV s t - s 0) + b • gpsU s t := by dsimp [x]; abel
      rw [hx_sub]
      exact (satDirSubspace s).add_mem
        ((mem_satAffSubspace_iff_sub_mem 0).mp (gpsV_mem_satAffSubspace hm hs))
        ((satDirSubspace s).smul_mem b (gpsU_mem_satDirSubspace hm hs))
    rw [mem_satAffSubspace_iff_sub_mem 0, satDirSubspace_fin2, Submodule.mem_span_singleton]
      at hx_aff
    obtain ⟨c, hc⟩ := hx_aff
    have hx_comb : x = (1 + c) • s 0 + (-c) • s 1 := by
      have h1 : x = s 0 + c • (s 0 - s 1) := eq_add_of_sub_eq' hc.symm
      rw [h1]; ext j
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    let b' : ℝ := (1 + c) * t 0 + (-c) * t 1
    have hsq : (b', x) ∈ gpsSqSolSet s t := by
      rw [mem_gpsSqSolSet_iff]
      intro i
      have hdt : (t 0 - t 1) ^ 2 = ‖s 0 - s 1‖ ^ 2 := by
        rw [← sq_abs (t 0 - t 1), ht]
      rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
      · have hs0 : s 0 - x = c • (s 1 - s 0) := by
          rw [hx_comb]; ext j; simp; ring
        have ht0 : t 0 - b' = c * (t 1 - t 0) := by dsimp [b']; ring
        rw [hs0, ht0, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, norm_sub_rev,
          show (t 1 - t 0) ^ 2 = (t 0 - t 1) ^ 2 by ring, hdt]
      · have hs1 : s 1 - x = (1 + c) • (s 1 - s 0) := by
          rw [hx_comb]; ext j; simp; ring
        have ht1 : t 1 - b' = (1 + c) * (t 1 - t 0) := by dsimp [b']; ring
        rw [hs1, ht1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, norm_sub_rev,
          show (t 1 - t 0) ^ 2 = (t 0 - t 1) ^ 2 by ring, hdt]
    obtain ⟨y, hy_orth, hx', hg'⟩ := (mem_gpsSqSolSet_iff_orth hm hs).mp hsq
    have hdiff : (b - b') • gpsU s t = y := by
      have h0 : gpsV s t + b • gpsU s t = gpsV s t + b' • gpsU s t + y := by
        simpa [x] using hx'
      ext j
      have hj := congrArg (fun u : Eucl n ↦ u j) h0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hj ⊢
      linarith
    have hy0 : y = 0 := by
      refine (Submodule.disjoint_def.mp (satDirSubspace s).orthogonal_disjoint) y ?_ hy_orth
      rw [← hdiff]
      exact (satDirSubspace s).smul_mem (b - b') (gpsU_mem_satDirSubspace hm hs)
    have hb' : b' = b := by
      have h0 : (b - b') • gpsU s t = 0 := hdiff.trans hy0
      rcases smul_eq_zero.mp h0 with hb0 | hu0
      · linarith
      · exact absurd hu0 hu_ne
    rw [hy0, norm_zero, zero_pow (by norm_num), zero_add, hb'] at hg'
    simpa [gpsG0_def] using hg'

/-- When `m = 2`, `gpsG s t b 0 = 0` for all `b` if and only if `|t 0 - t 1| = ‖s 0 - s 1‖`. -/
theorem forall_gpsG_zero_eq_zero_iff_fin2 {s : Fin 2 → Eucl n} {t : Fin 2 → ℝ}
    (hs : AffineIndependent ℝ s) :
    (∀ b : ℝ, gpsG s t b (0 : Fin k → ℝ) = 0) ↔ |t 0 - t 1| = ‖s 0 - s 1‖ := by
  simpa using forall_gpsG0_eq_zero_iff_fin2 hs

/-- Characterization of `gpsG0 s t b = 0` for all `b` for arbitrary `m > 0`. -/
theorem forall_gpsG0_eq_zero_iff {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) :
    (∀ b : ℝ, gpsG0 s t b = 0) ↔
      ∃ h2 : m = 2,
        |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| =
          ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖ := by
  constructor
  · intro hg
    have hu_norm := norm_gpsU_eq_one_of_forall_gpsG0_eq_zero hg
    have hu_ne : gpsU s t ≠ 0 := norm_pos_iff.mp (hu_norm ▸ one_pos)
    have hle : satDirSubspace s ≤ Submodule.span ℝ {gpsU s t} := by
      rw [satDirSubspace_eq_span_sub s hm, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      dsimp only
      rw [sat_eq_gpsV_add_smul_gpsU_of_forall_gpsG0_eq_zero hm hs hg i,
        sat_eq_gpsV_add_smul_gpsU_of_forall_gpsG0_eq_zero hm hs hg ⟨0, hm⟩,
        show gpsV s t + t i • gpsU s t - (gpsV s t + t ⟨0, hm⟩ • gpsU s t) =
          (t i - t ⟨0, hm⟩) • gpsU s t by ext j; simp; ring]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hfin_le : m - 1 ≤ 1 := by
      calc m - 1 = Module.finrank ℝ (satDirSubspace s) :=
            ((finrank_satDirSubspace_eq_iff_affineIndependent s hm).mpr hs).symm
        _ ≤ Module.finrank ℝ (Submodule.span ℝ {gpsU s t}) := Submodule.finrank_mono hle
        _ = 1 := finrank_span_singleton hu_ne
    have hm_ne_1 : m ≠ 1 := by
      intro hm1
      rw [gpsU_eq_zero_of_card_eq_one hm1, norm_zero] at hu_norm
      linarith
    have h2 : m = 2 := by omega
    refine ⟨h2, ?_⟩
    subst h2
    exact (forall_gpsG0_eq_zero_iff_fin2 hs).mp hg
  · rintro ⟨h2, ht⟩
    subst h2
    exact (forall_gpsG0_eq_zero_iff_fin2 hs).mpr ht

/-- Characterization of `g(b, 0) = 0` for all `b` in terms of `m = 2` and
`|t 0 - t 1| = ‖s 0 - s 1‖`. -/
theorem forall_gpsG_zero_eq_zero_iff {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) :
    (∀ b : ℝ, gpsG s t b (0 : Fin k → ℝ) = 0) ↔
      ∃ h2 : m = 2,
        |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| =
          ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖ := by
  simpa using forall_gpsG0_eq_zero_iff hm hs

end CollinearDegenerateCase

end

end Papers.arxiv_2605_28436

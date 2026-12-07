module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Massucco, Davide Murari,
   Carola-Bibiane Schönlieb, "Deep Network Trainability via Persistent Subspace Orthogonality",
   arXiv:2508.02882 (v1), https://arxiv.org/abs/2508.02882. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02882.ExactOrthogonality

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Shift and Global-Isometry Composition Invariance

Formalization of the vector-shift and global orthogonal-isometry composition invariance remarks
following Theorem `\ref{thm:char_RtoR_fields}` (`mainArxiv_new.tex`,
line 309), proved strictly under standard Lean axioms.

## Main declarations

* `jacobianMatrix_add_const`, `ae_jacobianMatrix_add_const_orthogonal_iff`: invariance of the
  Jacobian matrix and almost-everywhere Jacobian orthogonality under constant vector shifts `v`.
* `ae_jacobianMatrix_piecewise_add_shift_orthogonal_iff`,
  `ae_jacobianMatrix_focusMap_add_shift_orthogonal_iff`: invariance under per-cell vector shifts
  `v i` over any admissible partition `Ωs`.
* `jacobianMatrix_ortho_affine_comp_orthogonal_iff`,
  `ae_jacobianMatrix_ortho_affine_comp_orthogonal_iff`,
  `jacobianMatrix_comp_ortho_affine_orthogonal_iff`,
  `ae_jacobianMatrix_comp_ortho_affine_orthogonal_iff`: pointwise and almost-everywhere invariance
  under post- and pre-composition with global affine orthogonal isometries `x ↦ R x + w`
  (`R ∈ O(n)`).

## Source correspondence

* `mainArxiv_new.tex` (`arXiv:2508.02882v1`):
  paragraph following Remark in `\label{se:theory}` (line 309).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2508_02882

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "Mat " n:arg => Matrix (Fin n) (Fin n) ℝ

private lemma transpose_mem_orthGroup {n : ℕ} {R : Mat n}
    (hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Rᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  rwa [← Matrix.mem_orthogonalGroup_iff']

private lemma orthogonalGroup_mul_mem_iff_left {n : ℕ} {R M : Mat n}
    (hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    R * M ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔ M ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  refine ⟨fun hRM ↦ ?_, fun hM ↦ Submonoid.mul_mem _ hR hM⟩
  have hRT : Rᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := transpose_mem_orthGroup hR
  have hRTR : Rᵀ * R = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff']
  have hmul := Submonoid.mul_mem _ hRT hRM
  have hEq : Rᵀ * (R * M) = M := by rw [← Matrix.mul_assoc, hRTR, Matrix.one_mul]
  rwa [hEq] at hmul

private lemma orthogonalGroup_mul_mem_iff_right {n : ℕ} {M R : Mat n}
    (hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    M * R ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔ M ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  refine ⟨fun hMR ↦ ?_, fun hM ↦ Submonoid.mul_mem _ hM hR⟩
  have hRT : Rᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := transpose_mem_orthGroup hR
  have hRRT : R * Rᵀ = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff]
  have hmul := Submonoid.mul_mem _ hMR hRT
  have hEq : (M * R) * Rᵀ = M := by rw [Matrix.mul_assoc, hRRT, Matrix.mul_one]
  rwa [hEq] at hmul

private lemma measurePreserving_orthoAffine {n : ℕ} {R : Mat n}
    (hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ) (w : Euc n) :
    MeasurePreserving (fun x : Euc n ↦ R.toEuclideanLin x + w) volume volume := by
  let L := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨R, hR⟩
  have hfun : (fun x : Euc n ↦ R.toEuclideanLin x + w) = fun x ↦ L x + w := by
    ext x i; simp [L, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  rw [hfun]
  exact (measurePreserving_add_right volume w).comp L.measurePreserving

/-- Adding a constant vector shift `v` leaves `EuclideanSpace.jacobianMatrix F x` unchanged at
every point `x`. -/
theorem jacobianMatrix_add_const {n : ℕ} (F : Euc n → Euc n) (v x : Euc n) :
    EuclideanSpace.jacobianMatrix (fun z ↦ F z + v) x =
      EuclideanSpace.jacobianMatrix F x := by
  ext r s
  rw [EuclideanSpace.jacobianMatrix_apply, EuclideanSpace.jacobianMatrix_apply, fderiv_add_const]

/-- Adding a constant vector shift `v` preserves almost-everywhere Jacobian orthogonality. -/
theorem ae_jacobianMatrix_add_const_orthogonal_iff {n : ℕ} (F : Euc n → Euc n) (v : Euc n) :
    (∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix (fun z ↦ F z + v) x ∈
      Matrix.orthogonalGroup (Fin n) ℝ) ↔
    ∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix F x ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  simp_rw [jacobianMatrix_add_const]

/-- Adding per-cell constant vector shifts `v i` on an admissible partition `Ωs` preserves
almost-everywhere Jacobian orthogonality. -/
theorem ae_jacobianMatrix_piecewise_add_shift_orthogonal_iff {n N : ℕ}
    {Ωs : Fin N → Set (Euc n)} (hpart : IsAdmissiblePartition Set.univ Ωs)
    (F : Fin N → Euc n → Euc n) (v : Fin N → Euc n) :
    (∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix
      (fun z ↦ ∑ i, (Ωs i).indicator (fun w ↦ F i w + v i) z) x ∈
        Matrix.orthogonalGroup (Fin n) ℝ) ↔
    ∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix
      (fun z ↦ ∑ i, (Ωs i).indicator (F i) z) x ∈
        Matrix.orthogonalGroup (Fin n) ℝ := by
  have hp := isAdmissiblePartition_iff.mp hpart
  have hae_union : ∀ᵐ x : Euc n, x ∈ ⋃ i, Ωs i := by
    have hnull : ∀ᵐ x : Euc n, x ∉ (Set.univ : Set (Euc n)) \ ⋃ i, Ωs i := by
      rw [ae_iff]; convert hpart.volume_diff_iUnion_eq_zero using 2; ext y; simp
    exact hnull.mono fun x hx ↦ by by_contra h; exact hx ⟨trivial, h⟩
  have hae_eq : ∀ᵐ x : Euc n,
      EuclideanSpace.jacobianMatrix
        (fun z ↦ ∑ i, (Ωs i).indicator (fun w ↦ F i w + v i) z) x =
      EuclideanSpace.jacobianMatrix
        (fun z ↦ ∑ i, (Ωs i).indicator (F i) z) x := by
    filter_upwards [hae_union] with x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    have hnhds := ((hp.2.2.2.1 i).2.1).mem_nhds hxi
    have hev1 : (fun z ↦ ∑ j, (Ωs j).indicator (fun w ↦ F j w + v j) z) =ᶠ[𝓝 x]
        fun w ↦ F i w + v i := by
      filter_upwards [hnhds] with y hy
      rw [Finset.sum_eq_single i]
      · exact indicator_of_mem hy _
      · intro j _ hji
        exact indicator_of_notMem (Disjoint.notMem_of_mem_left (hp.2.2.1 hji.symm) hy) _
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hev2 : (fun z ↦ ∑ j, (Ωs j).indicator (F j) z) =ᶠ[𝓝 x] F i := by
      filter_upwards [hnhds] with y hy
      rw [Finset.sum_eq_single i]
      · exact indicator_of_mem hy _
      · intro j _ hji
        exact indicator_of_notMem (Disjoint.notMem_of_mem_left (hp.2.2.1 hji.symm) hy) _
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    ext r s
    rw [EuclideanSpace.jacobianMatrix_apply, EuclideanSpace.jacobianMatrix_apply,
      hev1.fderiv_eq, hev2.fderiv_eq, fderiv_add_const]
  exact Filter.eventually_congr (hae_eq.mono fun x hx ↦ by rw [hx])

/-- Adding per-cell vector shifts `v i` to `focusMap` leaves almost-everywhere Jacobian
orthogonality invariant. -/
theorem ae_jacobianMatrix_focusMap_add_shift_orthogonal_iff {n N : ℕ}
    {Ωs : Fin N → Set (Euc n)} (hpart : IsAdmissiblePartition Set.univ Ωs)
    (A B : Mat n) (b : Euc n) (ℓ c d : Fin N → ℝ) (σ : Fin N → ℝ → ℝ) (v : Fin N → Euc n) :
    (∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix
      (fun z ↦ ∑ i, (Ωs i).indicator
        (fun w ↦ pieceLayer A B b (ℓ i) (c i) (d i) (σ i) w + v i) z) x ∈
        Matrix.orthogonalGroup (Fin n) ℝ) ↔
    ∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix (focusMap Ωs A B b ℓ c d σ) x ∈
      Matrix.orthogonalGroup (Fin n) ℝ := by
  simpa only [focusMap_def] using ae_jacobianMatrix_piecewise_add_shift_orthogonal_iff hpart
    (fun i w ↦ pieceLayer A B b (ℓ i) (c i) (d i) (σ i) w) v

/-- Post-composition with a global affine orthogonal isometry `z ↦ R z + w` (`R ∈ O(n)`)
preserves pointwise Jacobian orthogonality at every point `x`. -/
theorem jacobianMatrix_ortho_affine_comp_orthogonal_iff {n : ℕ} {R : Mat n}
    (hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ) (w : Euc n) (F : Euc n → Euc n) (x : Euc n) :
    EuclideanSpace.jacobianMatrix (fun z ↦ R.toEuclideanLin (F z) + w) x ∈
      Matrix.orthogonalGroup (Fin n) ℝ ↔
    EuclideanSpace.jacobianMatrix F x ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  have hRR2 : Rᵀ * R = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff']
  let Rclm := Matrix.toEuclideanCLM (𝕜 := ℝ) R
  let RTclm := Matrix.toEuclideanCLM (𝕜 := ℝ) Rᵀ
  have hφ : (fun z : Euc n ↦ R.toEuclideanLin (F z) + w) = fun z ↦ Rclm (F z) + w := by
    ext z i; simp [Rclm, Matrix.toEuclideanCLM_apply]
  rw [hφ]
  by_cases hdiff : DifferentiableAt ℝ F x
  · have hcomp : HasFDerivAt (fun z ↦ Rclm (F z) + w) (Rclm.comp (fderiv ℝ F x)) x :=
      (Rclm.hasFDerivAt.comp x hdiff.hasFDerivAt).add_const w
    have hJ : EuclideanSpace.jacobianMatrix (fun z ↦ Rclm (F z) + w) x =
        R * EuclideanSpace.jacobianMatrix F x := hcomp.jacobianMatrix_eq fun v ↦ by
      rw [ContinuousLinearMap.comp_apply, Matrix.toEuclideanCLM_apply,
        ← EuclideanSpace.toEuclideanLin_jacobianMatrix F x v]
      change WithLp.toLp 2 (R *ᵥ (EuclideanSpace.jacobianMatrix F x *ᵥ v.ofLp)) =
        WithLp.toLp 2 ((R * EuclideanSpace.jacobianMatrix F x) *ᵥ v.ofLp)
      rw [Matrix.mulVec_mulVec]
    rw [hJ, orthogonalGroup_mul_mem_iff_left hR]
  · have hndiff : ¬ DifferentiableAt ℝ (fun z ↦ Rclm (F z) + w) x := fun hG ↦ by
      apply hdiff
      have hrec : F = fun z ↦ RTclm ((fun y ↦ Rclm (F y) + w) z - w) := by
        ext z i
        simp only [Rclm, RTclm, Matrix.toEuclideanCLM_apply, add_sub_cancel_right]
        change (F z) i = (Rᵀ *ᵥ (R *ᵥ (F z).ofLp)) i
        rw [Matrix.mulVec_mulVec, hRR2, Matrix.one_mulVec]
      rw [hrec]
      exact RTclm.differentiableAt.comp x (hG.sub_const w)
    have hJ1 : EuclideanSpace.jacobianMatrix (fun z ↦ Rclm (F z) + w) x = 0 := by
      ext r s; rw [EuclideanSpace.jacobianMatrix_apply, fderiv_zero_of_not_differentiableAt hndiff]
      simp
    have hJ2 : EuclideanSpace.jacobianMatrix F x = 0 := by
      ext r s; rw [EuclideanSpace.jacobianMatrix_apply, fderiv_zero_of_not_differentiableAt hdiff]
      simp
    rw [hJ1, hJ2]

/-- Post-composition with a global affine orthogonal isometry `z ↦ R z + w` (`R ∈ O(n)`)
preserves almost-everywhere Jacobian orthogonality. -/
theorem ae_jacobianMatrix_ortho_affine_comp_orthogonal_iff {n : ℕ} {R : Mat n}
    (hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ) (w : Euc n) (F : Euc n → Euc n) :
    (∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix (fun z ↦ R.toEuclideanLin (F z) + w) x ∈
      Matrix.orthogonalGroup (Fin n) ℝ) ↔
    ∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix F x ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  simp_rw [jacobianMatrix_ortho_affine_comp_orthogonal_iff hR w F]

/-- Pre-composition with a global affine orthogonal isometry `z ↦ R z + w` (`R ∈ O(n)`)
preserves pointwise Jacobian orthogonality at `x` relative to `R x + w`. -/
theorem jacobianMatrix_comp_ortho_affine_orthogonal_iff {n : ℕ} {R : Mat n}
    (hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ) (w : Euc n) (F : Euc n → Euc n) (x : Euc n) :
    EuclideanSpace.jacobianMatrix (fun z ↦ F (R.toEuclideanLin z + w)) x ∈
      Matrix.orthogonalGroup (Fin n) ℝ ↔
    EuclideanSpace.jacobianMatrix F (R.toEuclideanLin x + w) ∈
      Matrix.orthogonalGroup (Fin n) ℝ := by
  have hRR1 : R * Rᵀ = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff]
  have hRR2 : Rᵀ * R = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff']
  let Rclm := Matrix.toEuclideanCLM (𝕜 := ℝ) R
  let RTclm := Matrix.toEuclideanCLM (𝕜 := ℝ) Rᵀ
  have hφ_eq : (fun z : Euc n ↦ R.toEuclideanLin z + w) = fun z ↦ Rclm z + w := by
    ext z i; simp [Rclm, Matrix.toEuclideanCLM_apply]
  have hφ_fd : HasFDerivAt (fun z : Euc n ↦ R.toEuclideanLin z + w) Rclm x := by
    rw [hφ_eq]; exact Rclm.hasFDerivAt.add_const w
  by_cases hdiff : DifferentiableAt ℝ F (R.toEuclideanLin x + w)
  · have hcomp : HasFDerivAt (fun z ↦ F (R.toEuclideanLin z + w))
        ((fderiv ℝ F (R.toEuclideanLin x + w)).comp Rclm) x := hdiff.hasFDerivAt.comp x hφ_fd
    have hJ : EuclideanSpace.jacobianMatrix (fun z ↦ F (R.toEuclideanLin z + w)) x =
        EuclideanSpace.jacobianMatrix F (R.toEuclideanLin x + w) * R :=
      hcomp.jacobianMatrix_eq fun v ↦ by
        rw [ContinuousLinearMap.comp_apply, Matrix.toEuclideanCLM_apply,
          ← EuclideanSpace.toEuclideanLin_jacobianMatrix F (R.toEuclideanLin x + w)
            (R.toEuclideanLin v)]
        change WithLp.toLp 2 (EuclideanSpace.jacobianMatrix F (R.toEuclideanLin x + w) *ᵥ
            (R *ᵥ v.ofLp)) =
          WithLp.toLp 2 ((EuclideanSpace.jacobianMatrix F (R.toEuclideanLin x + w) * R) *ᵥ v.ofLp)
        rw [Matrix.mulVec_mulVec]
    rw [hJ, orthogonalGroup_mul_mem_iff_right hR]
  · have hndiff : ¬ DifferentiableAt ℝ (fun z ↦ F (R.toEuclideanLin z + w)) x := fun hG ↦ by
      apply hdiff
      let ψ : Euc n → Euc n := fun y ↦ RTclm (y - w)
      have hψ_at : ψ (R.toEuclideanLin x + w) = x := by
        ext i; simp only [ψ, RTclm, Matrix.toEuclideanCLM_apply, add_sub_cancel_right]
        change (Rᵀ *ᵥ (R *ᵥ x.ofLp)) i = x.ofLp i
        rw [Matrix.mulVec_mulVec, hRR2, Matrix.one_mulVec]
      have hrec : F = fun y ↦ (fun z ↦ F (R.toEuclideanLin z + w)) (ψ y) := by
        ext y i; refine congrArg (fun u : Euc n ↦ F u i) ?_
        ext j; simp only [ψ, RTclm, Matrix.toEuclideanCLM_apply]
        change y.ofLp j = (R *ᵥ (Rᵀ *ᵥ (y - w).ofLp)) j + w.ofLp j
        rw [Matrix.mulVec_mulVec, hRR1, Matrix.one_mulVec]; simp
      have hψ_diff : DifferentiableAt ℝ ψ (R.toEuclideanLin x + w) :=
        RTclm.differentiableAt.comp _ (differentiableAt_id.sub_const w)
      rw [hrec]
      exact (hψ_at ▸ hG).comp (R.toEuclideanLin x + w) hψ_diff
    have hJ1 : EuclideanSpace.jacobianMatrix (fun z ↦ F (R.toEuclideanLin z + w)) x = 0 := by
      ext r s; rw [EuclideanSpace.jacobianMatrix_apply, fderiv_zero_of_not_differentiableAt hndiff]
      simp
    have hJ2 : EuclideanSpace.jacobianMatrix F (R.toEuclideanLin x + w) = 0 := by
      ext r s; rw [EuclideanSpace.jacobianMatrix_apply, fderiv_zero_of_not_differentiableAt hdiff]
      simp
    rw [hJ1, hJ2]

/-- Pre-composition with a global affine orthogonal isometry `z ↦ R z + w` (`R ∈ O(n)`)
preserves almost-everywhere Jacobian orthogonality. -/
theorem ae_jacobianMatrix_comp_ortho_affine_orthogonal_iff {n : ℕ} {R : Mat n}
    (hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ) (w : Euc n) (F : Euc n → Euc n) :
    (∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix (fun z ↦ F (R.toEuclideanLin z + w)) x ∈
      Matrix.orthogonalGroup (Fin n) ℝ) ↔
    ∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix F x ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  simp_rw [jacobianMatrix_comp_ortho_affine_orthogonal_iff hR w F]
  have hRT : Rᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := transpose_mem_orthGroup hR
  have hRR1 : R * Rᵀ = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff]
  have hinv : ∀ y : Euc n,
      R.toEuclideanLin (Rᵀ.toEuclideanLin y + (-Rᵀ.toEuclideanLin w)) + w = y := fun y ↦ by
    have : R.toEuclideanLin (Rᵀ.toEuclideanLin y + (-Rᵀ.toEuclideanLin w)) = y - w := by
      rw [map_add, map_neg, ← sub_eq_add_neg]
      have h1 : ∀ z : Euc n, R.toEuclideanLin (Rᵀ.toEuclideanLin z) = z := fun z ↦ by
        ext i; change (R *ᵥ (Rᵀ *ᵥ z.ofLp)) i = z.ofLp i
        rw [Matrix.mulVec_mulVec, hRR1, Matrix.one_mulVec]
      rw [h1 y, h1 w]
    rw [this, sub_add_cancel]
  refine ⟨fun h ↦ ?_, fun h ↦ (measurePreserving_orthoAffine hR w).quasiMeasurePreserving.ae h⟩
  have hmp := (measurePreserving_orthoAffine hRT (-Rᵀ.toEuclideanLin w)).quasiMeasurePreserving
  filter_upwards [hmp.ae h] with y hy
  rwa [hinv y] at hy

end Papers.arxiv_2508_02882

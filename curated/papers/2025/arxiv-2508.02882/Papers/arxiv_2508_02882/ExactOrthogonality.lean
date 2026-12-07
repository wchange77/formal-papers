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

public import Papers.arxiv_2508_02882.Defs

import PaperLib.Analysis.InnerProductSpace.LocalIsometryRigidity
import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Topology.Algebra.OrthogonalGroup

/-!
# Exact Jacobian Orthogonality Characterization

Piecewise orthogonal-Jacobian rigidity and exact necessary and sufficient structural
characterization of partition-gated orthogonal-Jacobian neural layers for Alex Massucco, Davide
Murari, and Carola-Bibiane Schönlieb, *Deep Network Trainability via Persistent Subspace
Orthogonality* (`arXiv:2508.02882v1`), proved under standard Lean axioms.

## Main declarations

* Piecewise rigidity: `IsPiecewiseRigidMap.isPiecewiseAffineMap`,
  `isPiecewiseRigidMap_of_ae_jacobianMatrix_orthogonal`,
  `ae_jacobianMatrix_orthogonal_iff_forall_isPiecewiseRigidMap`,
  `forall_isPiecewiseAffineMap_of_ae_jacobianMatrix_orthogonal`.
* Sufficiency & localization: `ae_jacobianMatrix_focusMap_orthogonal_of_case_one`,
  `ae_jacobianMatrix_focusMap_orthogonal_of_case_two`,
  `ae_jacobianMatrix_focusMap_orthogonal_of_case_two_neg`,
  `jacobianMatrix_pieceLayer_orthogonal_of_affine_activation`,
  `ae_jacobianMatrix_focusMap_orthogonal_of_affine_activation`,
  `forall_partition_ae_jacobianMatrix_focusMap_orthogonal_iff_forall_pieceLayer`.
* Exact characterization: `forall_partition_ae_jacobianMatrix_focusMap_orthogonal_iff`,
  `forall_partition_ae_jacobianMatrix_focusMap_orthogonal_iff_of_nonAffine`.

## Source correspondence

* `mainArxiv_new.tex` (`arXiv:2508.02882v1`):
  `\label{se:theory}` (`\label{lemma:char_orth_field}`, `\label{thm:char_RtoR_fields}`,
  shift/isometry remarks in `ShiftInvariance.lean`) and `\label{app:proofThm1}`.

## Formalization notes

* `\label{lemma:char_orth_field}`: the reverse implication requires piecewise rigid
  (orthogonal-affine) maps rather than arbitrary piecewise affine maps; formalized sharply via
  `ae_jacobianMatrix_orthogonal_iff_forall_isPiecewiseRigidMap`.
* `\label{thm:char_RtoR_fields}`: lines 279 and 295–301 state the theorem for general
  `A, B ∈ ℝ^{n×n}` (placing `A, B ∈ O(n)` only in the conclusions while assuming `A, B ∈ O(n)` at
  line 796), without which reciprocal scalings `A = 2 I_n, B = (1/2) I_n` refute the necessity
  direction; moreover, for fixed `A, B ∈ O(n)` (`1 ≤ n`), piecewise orthogonality across all
  admissible partitions also admits sign-flipped tying `A = -B` (`d_i' = -d_i` noted in
  `\label{app:proofThm1}`), mixed skip/non-skip pieces when `A = ±B`, and affine activations
  `σ_i(t) = γ_i t + μ_i` satisfying `ℓ_i I_n + d_i γ_i Aᵀ B ∈ O(n)`; formalized sharply in
  `forall_partition_ae_jacobianMatrix_focusMap_orthogonal_iff` and
  `forall_partition_ae_jacobianMatrix_focusMap_orthogonal_iff_of_nonAffine`.
* Remark (`mainArxiv_new.tex`, lines 303–305): refining a finite admissible partition does not
  render general piecewise $C^1$ (or locally finite piecewise affine) skip terms `g_i` affine on
  cells (counterexamples in `SkipRefinementErrata.lean`, conditional finite-breakpoint refinement
  in `ExactArchitectures.lean`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2508_02882

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "Mat " n:arg => Matrix (Fin n) (Fin n) ℝ

/-! ### 1. Piecewise Orthogonal-Jacobian Rigidity -/

private lemma isOpen_diff_nonDiffSetOn {n : ℕ} {U : Set (Euc n)} {F : Euc n → Euc n}
    (hUo : IsOpen U) (hclosed : IsClosed ((Subtype.val : U → Euc n) ⁻¹' nonDiffSetOn F U)) :
    IsOpen (U \ nonDiffSetOn F U) := by
  have heq : U \ nonDiffSetOn F U = (Subtype.val : U → Euc n) ''
      ((Subtype.val : U → Euc n) ⁻¹' nonDiffSetOn F U)ᶜ := by
    ext x; constructor
    · rintro ⟨hxU, hxn⟩; exact ⟨⟨x, hxU⟩, hxn, rfl⟩
    · rintro ⟨⟨y, hyU⟩, hyn, rfl⟩; exact ⟨hyU, hyn⟩
  rw [heq]
  exact hUo.isOpenEmbedding_subtypeVal.isOpenMap _ hclosed.isOpen_compl

private lemma continuousOn_jacobianMatrix_of_contDiffOn {n : ℕ} {C : Set (Euc n)}
    {F : Euc n → Euc n} (hCo : IsOpen C) (hF : ContDiffOn ℝ 1 F C) :
    ContinuousOn (EuclideanSpace.jacobianMatrix F) C := by
  have hfd : ContinuousOn (fderiv ℝ F) C :=
    (hF.continuousOn_fderivWithin hCo.uniqueDiffOn le_rfl).congr
      fun x hx ↦ (fderivWithin_of_isOpen hCo hx).symm
  change ContinuousOn (fun x ↦ fun i j ↦ (fderiv ℝ F x (EuclideanSpace.single j 1)) i) C
  refine continuousOn_pi' fun i ↦ continuousOn_pi' fun j ↦ ?_
  have heval : Continuous fun (L : Euc n →L[ℝ] Euc n) ↦ (L (EuclideanSpace.single j 1)) i :=
    (PiLp.continuous_apply 2 _ i).comp (ContinuousLinearMap.apply ℝ (Euc n)
      (EuclideanSpace.single j 1)).continuous
  exact heval.comp_continuousOn hfd

/-- Every piecewise rigid map on `Ω` is piecewise affine on `Ω`. -/
theorem IsPiecewiseRigidMap.isPiecewiseAffineMap {n : ℕ} {F : Euc n → Euc n} {Ω : Set (Euc n)}
    (h : IsPiecewiseRigidMap F Ω) : IsPiecewiseAffineMap F Ω := by
  rw [isPiecewiseRigidMap_iff] at h; rw [isPiecewiseAffineMap_iff]
  exact ⟨h.1, fun x hx ↦ let ⟨R, _, c, hc⟩ := h.2 x hx; ⟨R, c, hc⟩⟩

/-- Forward rigidity for piecewise $C^1$ maps: if `EuclideanSpace.jacobianMatrix F x` is
orthogonal almost everywhere on an admissible partition domain `Ω`, then `F` is piecewise rigid
on every partition cell `Ωs i`. -/
theorem isPiecewiseRigidMap_of_ae_jacobianMatrix_orthogonal {n N : ℕ} {Ω : Set (Euc n)}
    {Ωs : Fin N → Set (Euc n)} (hpart : IsAdmissiblePartition Ω Ωs) {F : Euc n → Euc n}
    (hpc1 : ∀ i, IsPiecewiseC1Map F (Ωs i))
    (horth : ∀ᵐ x ∂(volume.restrict Ω),
      EuclideanSpace.jacobianMatrix F x ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∀ i, IsPiecewiseRigidMap F (Ωs i) := by
  have hp := isAdmissiblePartition_iff.mp hpart
  intro i
  have hpc := isPiecewiseC1Map_iff.mp (hpc1 i)
  rw [isPiecewiseRigidMap_iff]
  refine ⟨hpc1 i, fun x hx ↦ ?_⟩
  have hUo : IsOpen (Ωs i \ nonDiffSetOn F (Ωs i)) :=
    isOpen_diff_nonDiffSetOn (hp.2.2.2.1 i).2.1 hpc.2.1
  set C := connectedComponentIn (Ωs i \ nonDiffSetOn F (Ωs i)) x
  have hCo : IsOpen C := hUo.connectedComponentIn
  have hCc : IsConnected C := isConnected_connectedComponentIn_iff.mpr hx
  have hCsubΩ : C ⊆ Ω :=
    connectedComponentIn_subset _ _ |>.trans (sdiff_subset.trans (hp.2.2.2.1 i).1)
  have haeC := ae_restrict_of_ae_restrict_of_subset hCsubΩ horth
  have hcont := continuousOn_jacobianMatrix_of_contDiffOn hCo (hpc.2.2.1 x hx)
  have hallC : ∀ z ∈ C, EuclideanSpace.jacobianMatrix F z ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    intro z hz; by_contra hnot
    have hV : IsOpen (C ∩ (EuclideanSpace.jacobianMatrix F) ⁻¹'
        (Matrix.orthogonalGroup (Fin n) ℝ : Set (Mat n))ᶜ) :=
      hcont.isOpen_inter_preimage hCo TauCeti.Matrix.isClosed_orthogonalGroup.isOpen_compl
    have hpos := hV.measure_ne_zero volume ⟨z, hz, hnot⟩
    have hzero : volume (C ∩ (EuclideanSpace.jacobianMatrix F) ⁻¹'
        (Matrix.orthogonalGroup (Fin n) ℝ : Set (Mat n))ᶜ) = 0 := by
      rw [ae_iff, Measure.restrict_apply' hCo.measurableSet] at haeC
      convert haeC using 2; ext y; simp [and_comm]
    exact hpos hzero
  exact InnerProductSpace.exists_orthogonal_affine_eqOn_of_contDiffOn_jacobianMatrix
    hCo hCc (hpc.2.2.1 x hx) hallC

/-- Sharp repaired characterization of a.e. orthogonal-Jacobian piecewise $C^1$ vector fields on
an admissible partition: `EuclideanSpace.jacobianMatrix F x ∈ Matrix.orthogonalGroup (Fin n) ℝ`
for almost every `x ∈ Ω` if and only if `F` is piecewise rigid on each `Ωs i`. -/
theorem ae_jacobianMatrix_orthogonal_iff_forall_isPiecewiseRigidMap {n N : ℕ} {Ω : Set (Euc n)}
    {Ωs : Fin N → Set (Euc n)} (hpart : IsAdmissiblePartition Ω Ωs) {F : Euc n → Euc n}
    (hpc1 : ∀ i, IsPiecewiseC1Map F (Ωs i)) :
    (∀ᵐ x ∂(volume.restrict Ω),
      EuclideanSpace.jacobianMatrix F x ∈ Matrix.orthogonalGroup (Fin n) ℝ) ↔
      ∀ i, IsPiecewiseRigidMap F (Ωs i) := by
  refine ⟨isPiecewiseRigidMap_of_ae_jacobianMatrix_orthogonal hpart hpc1, fun hrig ↦ ?_⟩
  have hp := isAdmissiblePartition_iff.mp hpart
  have hae_i : ∀ i : Fin N, ∀ᵐ x, x ∈ Ωs i →
      EuclideanSpace.jacobianMatrix F x ∈ Matrix.orthogonalGroup (Fin n) ℝ := fun i ↦ by
    obtain ⟨L, hLip⟩ := (isPiecewiseC1Map_iff.mp (hpc1 i)).1
    have hUo := isOpen_diff_nonDiffSetOn (hp.2.2.2.1 i).2.1 (isPiecewiseC1Map_iff.mp (hpc1 i)).2.1
    filter_upwards [hLip.ae_differentiableWithinAt_of_mem] with x hdiff hxΩi
    have hxU : x ∈ Ωs i \ nonDiffSetOn F (Ωs i) :=
      ⟨hxΩi, fun h ↦ (mem_nonDiffSetOn_iff.mp h).2 (hdiff hxΩi)⟩
    obtain ⟨R, hR, c, hc⟩ := (isPiecewiseRigidMap_iff.mp (hrig i)).2 x hxU
    set C := connectedComponentIn (Ωs i \ nonDiffSetOn F (Ωs i)) x
    have hev : F =ᶠ[𝓝 x] fun y ↦ R.toEuclideanLin y + c :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨C, hUo.connectedComponentIn.mem_nhds (mem_connectedComponentIn hxU), hc⟩
    have hlin : HasFDerivAt (fun y : Euc n ↦ R.toEuclideanLin y + c)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) R) x := by
      simpa [Matrix.toEuclideanCLM_apply] using
        (Matrix.toEuclideanCLM (𝕜 := ℝ) R).hasFDerivAt.add_const c
    have hJ : EuclideanSpace.jacobianMatrix F x = R :=
      (hlin.congr_of_eventuallyEq hev).jacobianMatrix_eq fun v ↦ by
        rw [Matrix.toEuclideanCLM_apply]; rfl
    rwa [hJ]
  have hdiff_null : ∀ᵐ x, x ∉ Ω \ ⋃ i, Ωs i := by
    rw [ae_iff]; convert hpart.volume_diff_iUnion_eq_zero using 2; ext y; simp
  rw [ae_restrict_iff' hp.1.measurableSet]
  filter_upwards [ae_all_iff.mpr hae_i, hdiff_null] with x hx hnot hxΩ
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (by by_contra h; exact hnot ⟨hxΩ, h⟩)
  exact hx i hxi

/-- True forward implication of Lemma `\ref{lemma:char_orth_field}` (`mainArxiv_new.tex:270–272`):
if `F` has orthogonal Jacobian almost everywhere on `Ω`, then each cell restriction `F|_{Ω_i}`
is piecewise affine. -/
theorem forall_isPiecewiseAffineMap_of_ae_jacobianMatrix_orthogonal {n N : ℕ} {Ω : Set (Euc n)}
    {Ωs : Fin N → Set (Euc n)} (hpart : IsAdmissiblePartition Ω Ωs) {F : Euc n → Euc n}
    (hpc1 : ∀ i, IsPiecewiseC1Map F (Ωs i))
    (horth : ∀ᵐ x ∂(volume.restrict Ω),
      EuclideanSpace.jacobianMatrix F x ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∀ i, IsPiecewiseAffineMap F (Ωs i) :=
  fun i ↦
    (isPiecewiseRigidMap_of_ae_jacobianMatrix_orthogonal hpart hpc1 horth i).isPiecewiseAffineMap

/-! ### 2. Sufficiency & Partition Localization for Orthogonal-Jacobian Layers -/

private lemma quasiMeasurePreserving_coord {n : ℕ} (j : Fin n) :
    QuasiMeasurePreserving (fun y : Euc n ↦ y j) volume volume := by
  have h1 : QuasiMeasurePreserving (Function.eval j)
      (volume : Measure (Fin n → ℝ)) volume := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n ↦ (volume : Measure ℝ)) j
  have h2 :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).quasiMeasurePreserving
  exact h1.comp h2

private lemma measurePreserving_ortho_affine {n : ℕ} {B : Mat n}
    (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (b : Euc n) :
    MeasurePreserving (fun x : Euc n ↦ B.toEuclideanLin x + b) volume volume := by
  let L := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨B, hB⟩
  have hfun : (fun x : Euc n ↦ B.toEuclideanLin x + b) = fun x ↦ L x + b := by
    ext x i; simp [L, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  rw [hfun]
  exact (measurePreserving_add_right volume b).comp L.measurePreserving

private lemma ae_coord_ortho_affine {n : ℕ} {B : Mat n}
    (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (b : Euc n) {p : ℝ → Prop}
    (hp : ∀ᵐ t : ℝ, p t) (j : Fin n) :
    ∀ᵐ x : Euc n, p ((B.toEuclideanLin x + b) j) :=
  ((quasiMeasurePreserving_coord j).comp
    (measurePreserving_ortho_affine hB b).quasiMeasurePreserving).ae hp

private lemma hasFDerivAt_entrywiseMap {n : ℕ} {σ : ℝ → ℝ} {y : Euc n}
    (hdiff : ∀ j : Fin n, DifferentiableAt ℝ σ (y j)) :
    HasFDerivAt (entrywiseMap σ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun j ↦ deriv σ (y j))) y := by
  let proj : Fin n → Euc n →L[ℝ] ℝ := fun j ↦
    (ContinuousLinearMap.proj j).comp (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  have hpi : HasFDerivAt (fun z : Euc n ↦ fun j : Fin n ↦ σ (z j))
      (ContinuousLinearMap.pi fun j ↦ (deriv σ (y j)) • proj j) y := by
    rw [hasFDerivAt_pi]; intro j
    have hcomp := (hdiff j).hasDerivAt.hasFDerivAt.comp y (proj j).hasFDerivAt
    have heqL : deriv σ (y j) • proj j =
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv σ (y j))).comp (proj j) := by
      ext v; simp [proj, mul_comm]
    rwa [← heqL] at hcomp
  have htot := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp y hpi
  have heqCLM : Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun j ↦ deriv σ (y j)) =
      (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun j ↦ (deriv σ (y j)) • proj j) := by
    ext v j; rw [Matrix.toEuclideanCLM_apply_apply]; simp [proj, Matrix.diagonal]
  rw [entrywiseMap_def, heqCLM]
  exact htot

private lemma jacobianMatrix_pieceLayer_of_diff {n : ℕ} (A B : Mat n) (b : Euc n)
    (ℓ c d : ℝ) (σ : ℝ → ℝ) {x : Euc n}
    (hdiff : ∀ j : Fin n, DifferentiableAt ℝ σ ((B.toEuclideanLin x + b) j)) :
    EuclideanSpace.jacobianMatrix (pieceLayer A B b ℓ c d σ) x =
      ℓ • (1 : Mat n) + d • (Aᵀ * Matrix.diagonal (fun j ↦ deriv σ ((B.toEuclideanLin x + b) j))
        * B) := by
  set D : Mat n := Matrix.diagonal fun j ↦ deriv σ ((B.toEuclideanLin x + b) j)
  have hBfun : (fun z : Euc n ↦ B.toEuclideanLin z + b) =
      fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) B z + b := by
    ext z i; rw [Matrix.toEuclideanCLM_apply]
  have hBx : HasFDerivAt (fun z : Euc n ↦ B.toEuclideanLin z + b)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) B) x := by
    rw [hBfun]; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) B).hasFDerivAt.add_const b
  have hAfun : (fun w : Euc n ↦ Aᵀ.toEuclideanLin w) = Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ := by
    ext w i; rw [Matrix.toEuclideanCLM_apply]
  have hAT : HasFDerivAt (fun w : Euc n ↦ Aᵀ.toEuclideanLin w)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ) (entrywiseMap σ (B.toEuclideanLin x + b)) := by
    rw [hAfun]; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ).hasFDerivAt
  have hfull : HasFDerivAt (pieceLayer A B b ℓ c d σ)
      (ℓ • ContinuousLinearMap.id ℝ (Euc n) +
        d • ((Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ).comp
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) D).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) B)))) x := by
    rw [pieceLayer_def]
    exact (((hasFDerivAt_id x).const_smul ℓ).add_const (c • onesVec n)).add
      ((hAT.comp x ((hasFDerivAt_entrywiseMap hdiff).comp x hBx)).const_smul d)
  refine hfull.jacobianMatrix_eq fun v ↦ ?_
  rw [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply]
  have hmul : Aᵀ.toEuclideanLin (D.toEuclideanLin (B.toEuclideanLin v)) =
      WithLp.toLp 2 ((Aᵀ * D * B) *ᵥ v.ofLp) := by
    change WithLp.toLp 2 (Aᵀ *ᵥ (D *ᵥ (B *ᵥ v.ofLp))) = WithLp.toLp 2 ((Aᵀ * D * B) *ᵥ v.ofLp)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hmul]; ext i; simp [Matrix.add_mulVec, Matrix.smul_mulVec]

private lemma ae_jacobianMatrix_focusMap_of_forall_pieceLayer {n N : ℕ}
    {Ωs : Fin N → Set (Euc n)} (hpart : IsAdmissiblePartition Set.univ Ωs)
    {A B : Mat n} {b : Euc n} {ℓ c d : Fin N → ℝ} {σ : Fin N → ℝ → ℝ}
    (hpieces : ∀ i : Fin N, ∀ᵐ x : Euc n,
      EuclideanSpace.jacobianMatrix (pieceLayer A B b (ℓ i) (c i) (d i) (σ i)) x ∈
        Matrix.orthogonalGroup (Fin n) ℝ) :
    ∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix (focusMap Ωs A B b ℓ c d σ) x ∈
      Matrix.orthogonalGroup (Fin n) ℝ := by
  have hp := isAdmissiblePartition_iff.mp hpart
  have hdiff_null : ∀ᵐ x : Euc n, x ∉ (Set.univ : Set (Euc n)) \ ⋃ i, Ωs i := by
    rw [ae_iff]; convert hpart.volume_diff_iUnion_eq_zero using 2; ext y; simp
  filter_upwards [ae_all_iff.mpr hpieces, hdiff_null] with x hx hnot
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (by by_contra h; exact hnot ⟨trivial, h⟩)
  have hev : focusMap Ωs A B b ℓ c d σ =ᶠ[𝓝 x] pieceLayer A B b (ℓ i) (c i) (d i) (σ i) := by
    filter_upwards [((hp.2.2.2.1 i).2.1).mem_nhds hxi] with y hy
    rw [focusMap_apply, Finset.sum_eq_single i]
    · exact indicator_of_mem hy _
    · intro j _ hji
      exact indicator_of_notMem (Disjoint.notMem_of_mem_left (hp.2.2.1 hji.symm) hy) _
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hJ : EuclideanSpace.jacobianMatrix (focusMap Ωs A B b ℓ c d σ) x =
      EuclideanSpace.jacobianMatrix (pieceLayer A B b (ℓ i) (c i) (d i) (σ i)) x := by
    ext r s; rw [EuclideanSpace.jacobianMatrix_apply, EuclideanSpace.jacobianMatrix_apply,
      hev.fderiv_eq]
  rw [hJ]; exact hx i

/-- Sufficiency of Case 1 (`ℓ i = 0`, `A, B ∈ O(n)`, `σ i ∈ L(-1/d_i, 1/d_i)`): the Jacobian of
`focusMap` is orthogonal almost everywhere for every admissible partition of `ℝⁿ`. -/
theorem ae_jacobianMatrix_focusMap_orthogonal_of_case_one {n N : ℕ}
    {Ωs : Fin N → Set (Euc n)} (hpart : IsAdmissiblePartition Set.univ Ωs)
    {A B : Mat n} (b : Euc n) {ℓ : Fin N → ℝ} (c : Fin N → ℝ) {d : Fin N → ℝ}
    {σ : Fin N → ℝ → ℝ} (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hd : ∀ i, d i ≠ 0) (hℓ : ∀ i, ℓ i = 0)
    (hL : ∀ i, σ i ∈ TwoSlopePiecewiseAffine (-1 / d i) (1 / d i)) :
    ∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix (focusMap Ωs A B b ℓ c d σ) x ∈
      Matrix.orthogonalGroup (Fin n) ℝ := by
  refine ae_jacobianMatrix_focusMap_of_forall_pieceLayer hpart fun i ↦ ?_
  have hLi := mem_twoSlopePiecewiseAffine_iff.mp (hL i)
  obtain ⟨K, hLip⟩ := (isScalarPiecewiseC1_iff.mp (isScalarPiecewiseAffine_iff.mp hLi.2.1).1).1
  have hae_diff : ∀ᵐ x : Euc n, ∀ j : Fin n,
      DifferentiableAt ℝ (σ i) ((B.toEuclideanLin x + b) j) :=
    ae_all_iff.mpr fun j ↦ ae_coord_ortho_affine hB b hLip.ae_differentiableAt j
  have hae_slope : ∀ᵐ x : Euc n, ∀ j : Fin n,
      deriv (σ i) ((B.toEuclideanLin x + b) j) ∈ ({-1 / d i, 1 / d i} : Set ℝ) :=
    ae_all_iff.mpr fun j ↦ ae_coord_ortho_affine hB b hLi.1 j
  filter_upwards [hae_diff, hae_slope] with x hdiff hslope
  rw [jacobianMatrix_pieceLayer_of_diff A B b (ℓ i) (c i) (d i) (σ i) hdiff, hℓ i, zero_smul,
    zero_add, Matrix.mem_orthogonalGroup_iff']
  set D : Mat n := Matrix.diagonal fun j ↦ deriv (σ i) ((B.toEuclideanLin x + b) j)
  have hDT : Dᵀ = D := Matrix.diagonal_transpose _
  have hdD : (d i • D) * (d i • D) = 1 := by
    ext r s
    simp only [D, Matrix.smul_mul, Matrix.mul_smul, Matrix.diagonal_mul_diagonal,
      Matrix.smul_apply, smul_eq_mul]
    by_cases hrs : r = s
    · subst hrs; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rcases hslope r with h1 | h2
      · rw [h1]; field_simp [hd i]
      · rw [mem_singleton_iff.mp h2]; field_simp [hd i]
    · simp [hrs]
  have hAA : A * Aᵀ = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff]
  have hBB : Bᵀ * B = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff']
  calc (d i • (Aᵀ * D * B))ᵀ * (d i • (Aᵀ * D * B))
      = Bᵀ * ((d i • D) * ((A * Aᵀ) * ((d i • D) * B))) := by
        simp [Matrix.transpose_smul, Matrix.transpose_mul, hDT, smul_smul, Matrix.mul_assoc]
    _ = Bᵀ * (((d i • D) * (d i • D)) * B) := by rw [hAA, Matrix.one_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hdD, Matrix.one_mul, hBB]

/-- Sufficiency of Case 2 (`A = B ∈ O(n)`, `σ i ∈ L((1 - ℓ_i)/d_i, -(1 + ℓ_i)/d_i)`): the
Jacobian of `focusMap` is orthogonal almost everywhere for every admissible partition of `ℝⁿ`. -/
theorem ae_jacobianMatrix_focusMap_orthogonal_of_case_two {n N : ℕ}
    {Ωs : Fin N → Set (Euc n)} (hpart : IsAdmissiblePartition Set.univ Ωs)
    {A B : Mat n} (b : Euc n) {ℓ : Fin N → ℝ} (c : Fin N → ℝ) {d : Fin N → ℝ}
    {σ : Fin N → ℝ → ℝ} (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hAB : A = B)
    (hd : ∀ i, d i ≠ 0)
    (hL : ∀ i, σ i ∈ TwoSlopePiecewiseAffine ((1 - ℓ i) / d i) (-(1 + ℓ i) / d i)) :
    ∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix (focusMap Ωs A B b ℓ c d σ) x ∈
      Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [hAB]
  refine ae_jacobianMatrix_focusMap_of_forall_pieceLayer hpart fun i ↦ ?_
  have hLi := mem_twoSlopePiecewiseAffine_iff.mp (hL i)
  obtain ⟨K, hLip⟩ := (isScalarPiecewiseC1_iff.mp (isScalarPiecewiseAffine_iff.mp hLi.2.1).1).1
  have hae_diff : ∀ᵐ x : Euc n, ∀ j : Fin n,
      DifferentiableAt ℝ (σ i) ((B.toEuclideanLin x + b) j) :=
    ae_all_iff.mpr fun j ↦ ae_coord_ortho_affine hB b hLip.ae_differentiableAt j
  have hae_slope : ∀ᵐ x : Euc n, ∀ j : Fin n,
      deriv (σ i) ((B.toEuclideanLin x + b) j) ∈
        ({(1 - ℓ i) / d i, -(1 + ℓ i) / d i} : Set ℝ) :=
    ae_all_iff.mpr fun j ↦ ae_coord_ortho_affine hB b hLi.1 j
  filter_upwards [hae_diff, hae_slope] with x hdiff hslope
  rw [jacobianMatrix_pieceLayer_of_diff B B b (ℓ i) (c i) (d i) (σ i) hdiff]
  set D : Mat n := Matrix.diagonal fun j ↦ deriv (σ i) ((B.toEuclideanLin x + b) j)
  set E : Mat n := Matrix.diagonal fun j ↦
    ℓ i + d i * deriv (σ i) ((B.toEuclideanLin x + b) j)
  have hBB1 : Bᵀ * B = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff']
  have hJ_eq : ℓ i • (1 : Mat n) + d i • (Bᵀ * D * B) = Bᵀ * E * B := by
    have h1 : ℓ i • (1 : Mat n) = Bᵀ * (ℓ i • (1 : Mat n)) * B := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hBB1]
    have h2 : d i • (Bᵀ * D * B) = Bᵀ * (d i • D) * B := by rw [Matrix.mul_smul, Matrix.smul_mul]
    have hsum : ℓ i • (1 : Mat n) + d i • D = E := by
      ext r s; by_cases hrs : r = s <;> simp [D, E, hrs]
    rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add, hsum]
  rw [hJ_eq, Matrix.mem_orthogonalGroup_iff']
  have hET : Eᵀ = E := Matrix.diagonal_transpose _
  have hE2 : E * E = 1 := by
    ext r s; by_cases hrs : r = s
    · subst hrs
      simp only [E, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rcases hslope r with h1 | h2
      · rw [h1]; field_simp [hd i]; ring
      · rw [mem_singleton_iff.mp h2]; field_simp [hd i]; ring
    · simp [E, hrs]
  have hBB2 : B * Bᵀ = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff]
  calc (Bᵀ * E * B)ᵀ * (Bᵀ * E * B)
      = Bᵀ * (E * ((B * Bᵀ) * (E * B))) := by simp [Matrix.transpose_mul, hET, Matrix.mul_assoc]
    _ = Bᵀ * ((E * E) * B) := by rw [hBB2, Matrix.one_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hE2, Matrix.one_mul, hBB1]

/-- Sufficiency of sign-flipped Case 2 (`A = -B`, `B ∈ O(n)`,
`σ i ∈ L((ℓ_i - 1)/d_i, (ℓ_i + 1)/d_i)`): the Jacobian of `focusMap` is orthogonal almost
everywhere for every admissible partition of `ℝⁿ`. -/
theorem ae_jacobianMatrix_focusMap_orthogonal_of_case_two_neg {n N : ℕ}
    {Ωs : Fin N → Set (Euc n)} (hpart : IsAdmissiblePartition Set.univ Ωs)
    {A B : Mat n} (b : Euc n) {ℓ : Fin N → ℝ} (c : Fin N → ℝ) {d : Fin N → ℝ}
    {σ : Fin N → ℝ → ℝ} (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hAB : A = -B)
    (hd : ∀ i, d i ≠ 0)
    (hL : ∀ i, σ i ∈ TwoSlopePiecewiseAffine ((ℓ i - 1) / d i) ((ℓ i + 1) / d i)) :
    ∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix (focusMap Ωs A B b ℓ c d σ) x ∈
      Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [hAB]
  have heq : focusMap Ωs (-B) B b ℓ c d σ = focusMap Ωs B B b ℓ c (fun i ↦ -d i) σ := by
    ext x k; simp only [focusMap_apply]
    refine congrArg (fun v : Euc n ↦ v k) (Finset.sum_congr rfl fun i _ ↦ ?_)
    refine congrArg (fun f ↦ (Ωs i).indicator f x) (funext fun z ↦ ?_)
    rw [pieceLayer_apply, pieceLayer_apply, Matrix.transpose_neg]
    ext r; simp [Matrix.toEuclideanLin]
  rw [heq]
  refine ae_jacobianMatrix_focusMap_orthogonal_of_case_two hpart b c hB rfl
    (fun i ↦ neg_ne_zero.mpr (hd i)) fun i ↦ ?_
  have h1 : (1 - ℓ i) / (-d i) = (ℓ i - 1) / d i := by field_simp [hd i]; ring
  have h2 : -(1 + ℓ i) / (-d i) = (ℓ i + 1) / d i := by field_simp [hd i]; ring
  rw [h1, h2]; exact hL i

/-- Single-cell sufficiency for an affine activation `σ t = γ * t + μ` whose induced linear matrix
`ℓ • 1 + (d * γ) • (Aᵀ * B)` lies in `O(n)`. -/
theorem jacobianMatrix_pieceLayer_orthogonal_of_affine_activation {n : ℕ}
    {A B : Mat n} (b : Euc n) {ℓ : ℝ} (c : ℝ) {d γ μ : ℝ} {σ : ℝ → ℝ}
    (hσ : ∀ t, σ t = γ * t + μ)
    (hM : ℓ • (1 : Mat n) + (d * γ) • (Aᵀ * B) ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (x : Euc n) :
    EuclideanSpace.jacobianMatrix (pieceLayer A B b ℓ c d σ) x ∈
      Matrix.orthogonalGroup (Fin n) ℝ := by
  have hdiff : ∀ j : Fin n, DifferentiableAt ℝ σ ((B.toEuclideanLin x + b) j) := fun j ↦ by
    rw [funext hσ]; exact (differentiableAt_id.const_mul γ).add_const μ
  have hder : ∀ j : Fin n, deriv σ ((B.toEuclideanLin x + b) j) = γ := fun j ↦ by
    rw [funext hσ]
    have hd : HasDerivAt (fun t : ℝ ↦ γ * t + μ) γ ((B.toEuclideanLin x + b) j) := by
      simpa using ((hasDerivAt_id ((B.toEuclideanLin x + b) j)).const_mul γ).add_const μ
    exact hd.deriv
  rw [jacobianMatrix_pieceLayer_of_diff A B b ℓ c d σ hdiff]
  have hdiag : Matrix.diagonal (fun j : Fin n ↦ deriv σ ((B.toEuclideanLin x + b) j)) =
      γ • (1 : Mat n) := by
    ext r s; by_cases hrs : r = s
    · subst hrs; simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]; exact hder r
    · simp [hrs]
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]; exact hM

/-- Sufficiency of globally affine activations across an admissible partition when each piece
matrix `ℓ i • 1 + (d i * γ i) • (Aᵀ * B)` lies in `O(n)`. -/
theorem ae_jacobianMatrix_focusMap_orthogonal_of_affine_activation {n N : ℕ}
    {Ωs : Fin N → Set (Euc n)} (hpart : IsAdmissiblePartition Set.univ Ωs)
    {A B : Mat n} (b : Euc n) {ℓ : Fin N → ℝ} (c : Fin N → ℝ) {d : Fin N → ℝ}
    {σ : Fin N → ℝ → ℝ} (haff : ∀ i, ∃ γ μ : ℝ, (∀ t, σ i t = γ * t + μ) ∧
      ℓ i • (1 : Mat n) + (d i * γ) • (Aᵀ * B) ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix (focusMap Ωs A B b ℓ c d σ) x ∈
      Matrix.orthogonalGroup (Fin n) ℝ :=
  ae_jacobianMatrix_focusMap_of_forall_pieceLayer hpart fun i ↦ by
    obtain ⟨γ, μ, hσi, hMi⟩ := haff i
    exact Filter.Eventually.of_forall
      (jacobianMatrix_pieceLayer_orthogonal_of_affine_activation b (c i) hσi hMi)

private noncomputable def eucSplitIsometry {n : ℕ} (hn : 1 ≤ n) :
    Euc n ≃ₗᵢ[ℝ] WithLp 2 (ℝ × Euc (n - 1)) where
  toFun x := WithLp.toLp 2 (x ⟨0, hn⟩,
    WithLp.toLp 2 fun j : Fin (n - 1) ↦ x ⟨j.1 + 1, by omega⟩)
  invFun p := WithLp.toLp 2 fun i : Fin n ↦
    if hi : i.1 = 0 then p.fst else p.snd ⟨i.1 - 1, by omega⟩
  left_inv x := by
    ext i; dsimp; split_ifs with hi
    · exact congrArg x (Fin.ext hi.symm)
    · exact congrArg x (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)))
  right_inv p := WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by ext j; simp)
  map_add' x y := WithLp.ofLp_injective 2 <| Prod.ext rfl (by ext j; rfl)
  map_smul' r x := WithLp.ofLp_injective 2 <| Prod.ext rfl (by ext j; rfl)
  norm_map' x := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; rfl

private lemma hasLipschitzZeroMeasureBoundary_of_open_convex {n : ℕ} {U : Set (Euc n)}
    (hUo : IsOpen U) (hUc : Convex ℝ U) : HasLipschitzZeroMeasureBoundary U := by
  rw [hasLipschitzZeroMeasureBoundary_iff]
  exact ⟨fun hn ↦ hUc.isLipschitzDomain_of_affineIsometryEquiv hUo
    (eucSplitIsometry hn).toAffineIsometryEquiv, hUc.closure.addHaar_frontier volume⟩

private def slabCell {n N : ℕ} (hn : 1 ≤ n) (R w : ℝ) (i : Fin N) : Set (Euc n) :=
  {x : Euc n | (i.1 = 0 ∨ R + w * (i.1 : ℝ) < x ⟨0, hn⟩) ∧
    (i.1 + 1 = N ∨ x ⟨0, hn⟩ < R + w * ((i.1 + 1 : ℕ) : ℝ))}

private lemma isAdmissiblePartition_slabs {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) (R : ℝ)
    {w : ℝ} (hw : 0 < w) :
    IsAdmissiblePartition Set.univ (slabCell (N := N) hn R w) := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hproj : Continuous (fun x : Euc n ↦ x i₀) :=
    (continuous_apply i₀).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous
  have hopen : ∀ i : Fin N, IsOpen (slabCell hn R w i) := fun i ↦ by
    have h1 : IsOpen {x : Euc n | i.1 = 0 ∨ R + w * (i.1 : ℝ) < x i₀} := by
      by_cases h0 : i.1 = 0
      · rw [show {x : Euc n | i.1 = 0 ∨ R + w * (i.1 : ℝ) < x i₀} = Set.univ by ext x; simp [h0]]
        exact isOpen_univ
      · rw [show {x : Euc n | i.1 = 0 ∨ R + w * (i.1 : ℝ) < x i₀} =
            {x : Euc n | R + w * (i.1 : ℝ) < x i₀} by ext x; simp [h0]]
        exact isOpen_lt (continuous_const : Continuous fun _ : Euc n ↦ R + w * (i.1 : ℝ)) hproj
    have h2 : IsOpen {x : Euc n | i.1 + 1 = N ∨ x i₀ < R + w * ((i.1 + 1 : ℕ) : ℝ)} := by
      by_cases hlast : i.1 + 1 = N
      · rw [show {x : Euc n | i.1 + 1 = N ∨ x i₀ < R + w * ((i.1 + 1 : ℕ) : ℝ)} = Set.univ by
            ext x; simp [hlast]]
        exact isOpen_univ
      · rw [show {x : Euc n | i.1 + 1 = N ∨ x i₀ < R + w * ((i.1 + 1 : ℕ) : ℝ)} =
            {x : Euc n | x i₀ < R + w * ((i.1 + 1 : ℕ) : ℝ)} by ext x; simp [hlast]]
        exact isOpen_lt hproj
          (continuous_const : Continuous fun _ : Euc n ↦ R + w * ((i.1 + 1 : ℕ) : ℝ))
    exact h1.inter h2
  have hconv : ∀ i : Fin N, Convex ℝ (slabCell hn R w i) := fun i x hx y hy a b ha hb hab ↦ by
    have hlin : (a • x + b • y) i₀ = a * x i₀ + b * y i₀ := rfl
    refine ⟨?_, ?_⟩
    · rcases hx.1 with h0 | hlt
      · exact Or.inl h0
      · rcases hy.1 with h0 | hy'
        · exact Or.inl h0
        · refine Or.inr ?_
          change R + w * (i.1 : ℝ) < (a • x + b • y) i₀; rw [hlin]
          calc R + w * (i.1 : ℝ) = (a + b) * (R + w * (i.1 : ℝ)) := by rw [hab, one_mul]
            _ < a * x i₀ + b * y i₀ := by
              rcases eq_or_lt_of_le ha with rfl | ha'
              · have hb1 : b = 1 := by linarith
                subst hb1; simpa using hy'
              · nlinarith
    · rcases hx.2 with hlast | hlt
      · exact Or.inl hlast
      · rcases hy.2 with hlast | hy'
        · exact Or.inl hlast
        · refine Or.inr ?_
          change (a • x + b • y) i₀ < R + w * ((i.1 + 1 : ℕ) : ℝ); rw [hlin]
          calc a * x i₀ + b * y i₀
              < (a + b) * (R + w * ((i.1 + 1 : ℕ) : ℝ)) := by
                rcases eq_or_lt_of_le ha with rfl | ha'
                · have hb1 : b = 1 := by linarith
                  subst hb1; simpa using hy'
                · nlinarith
            _ = R + w * ((i.1 + 1 : ℕ) : ℝ) := by rw [hab, one_mul]
  have hne : ∀ i : Fin N, (slabCell (N := N) hn R w i).Nonempty := fun i ↦ by
    let e₀ : Euc n := EuclideanSpace.single i₀ 1
    refine ⟨(R + w * (i.1 : ℝ) + w / 2) • e₀, ?_⟩
    have hv : ((R + w * (i.1 : ℝ) + w / 2) • e₀) i₀ = R + w * (i.1 : ℝ) + w / 2 := by
      simp [e₀, EuclideanSpace.single]
    change (i.1 = 0 ∨ R + w * (i.1 : ℝ) < ((R + w * (i.1 : ℝ) + w / 2) • e₀) i₀) ∧
      (i.1 + 1 = N ∨ ((R + w * (i.1 : ℝ) + w / 2) • e₀) i₀ < R + w * ((i.1 + 1 : ℕ) : ℝ))
    rw [hv]; exact ⟨Or.inr (by linarith), Or.inr (by push_cast; linarith)⟩
  have hdisj : Pairwise (fun i j : Fin N ↦ Disjoint (slabCell hn R w i) (slabCell hn R w j)) := by
    intro i j hij; rw [Set.disjoint_left]; intro x hxi hxj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hi_up := hxi.2.resolve_left (by omega); have hj_lo := hxj.1.resolve_left (by omega)
      have hle : ((i.1 + 1 : ℕ) : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hlt
      nlinarith
    · have hj_up := hxj.2.resolve_left (by omega); have hi_lo := hxi.1.resolve_left (by omega)
      have hle : ((j.1 + 1 : ℕ) : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hgt
      nlinarith
  have hcov : (Set.univ : Set (Euc n)) = ⋃ i : Fin N, closure (slabCell hn R w i) := by
    refine Subset.antisymm (fun x _ ↦ ?_) (subset_univ _)
    let k : ℕ := min (N - 1) (Nat.floor ((x i₀ - R) / w))
    refine mem_iUnion.mpr ⟨⟨k, by omega⟩, Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
    by_cases hx_lo : ¬ (k = 0 ∨ R + w * (k : ℝ) < x i₀)
    · push Not at hx_lo
      have hge : (k : ℝ) ≤ (x i₀ - R) / w :=
        (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by
          by_contra hneg
          have h0 := Nat.floor_of_nonpos (le_of_not_ge hneg); omega))
      have hk_le : R + w * (k : ℝ) ≤ x i₀ := by have := (le_div_iff₀ hw).mp hge; linarith
      have heq_x : x i₀ = R + w * (k : ℝ) := le_antisymm hx_lo.2 hk_le
      let δ := min (ε / 2) (w / 2)
      have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hw)
      let e₀ : Euc n := EuclideanSpace.single i₀ 1
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      refine ⟨x + δ • e₀, ⟨Or.inr ?_, Or.inr ?_⟩, ?_⟩
      · change R + w * (k : ℝ) < (x + δ • e₀) i₀
        simp [e₀, EuclideanSpace.single, heq_x]; linarith
      · change (x + δ • e₀) i₀ < R + w * ((k + 1 : ℕ) : ℝ)
        simp [e₀, EuclideanSpace.single, heq_x]
        have hδw : δ ≤ w / 2 := min_le_right _ _; linarith
      · rw [dist_eq_norm, show x - (x + δ • e₀) = -(δ • e₀) by abel, norm_neg, norm_smul,
          Real.norm_of_nonneg hδ.le, he₀, mul_one]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · push Not at hx_lo
      by_cases hx_hi : k + 1 = N ∨ x i₀ < R + w * ((k + 1 : ℕ) : ℝ)
      · exact ⟨x, ⟨hx_lo, hx_hi⟩, dist_self x ▸ hε⟩
      · push Not at hx_hi
        have hk_eq : k = Nat.floor ((x i₀ - R) / w) := by omega
        have hlt_fl : (x i₀ - R) / w < (k : ℝ) + 1 := by rw [hk_eq]; exact Nat.lt_floor_add_one _
        have hx_lt : x i₀ < R + w * ((k : ℝ) + 1) := by
          have := (div_lt_iff₀ hw).mp hlt_fl; linarith
        have hx_ge : R + w * ((k : ℝ) + 1) ≤ x i₀ := by
          have := hx_hi.2; push_cast at this; exact this
        linarith
  rw [isAdmissiblePartition_iff]
  exact ⟨isClosed_univ, isConnected_univ, hdisj,
    fun i ↦ ⟨subset_univ _, hopen i, ⟨hne i, (hconv i).isPreconnected⟩⟩, hcov,
    fun i ↦ hasLipschitzZeroMeasureBoundary_of_open_convex (hopen i) (hconv i)⟩

/-- Partition-localization equivalence: `focusMap` has orthogonal Jacobian a.e. across all
admissible partitions of `ℝⁿ` (`1 ≤ n`) if and only if each constituent `pieceLayer` has
orthogonal Jacobian a.e. on `ℝⁿ`. -/
theorem forall_partition_ae_jacobianMatrix_focusMap_orthogonal_iff_forall_pieceLayer
    {n N : ℕ} (hn : 1 ≤ n) {A B : Mat n} {b : Euc n} {ℓ c d : Fin N → ℝ} {σ : Fin N → ℝ → ℝ} :
    (∀ Ωs : Fin N → Set (Euc n), IsAdmissiblePartition Set.univ Ωs →
      ∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix (focusMap Ωs A B b ℓ c d σ) x ∈
        Matrix.orthogonalGroup (Fin n) ℝ) ↔
    ∀ i : Fin N, ∀ᵐ x : Euc n,
      EuclideanSpace.jacobianMatrix (pieceLayer A B b (ℓ i) (c i) (d i) (σ i)) x ∈
        Matrix.orthogonalGroup (Fin n) ℝ := by
  refine ⟨fun hall i ↦ ?_, fun hpieces Ωs hpart ↦
    ae_jacobianMatrix_focusMap_of_forall_pieceLayer hpart hpieces⟩
  have hN : 1 ≤ N := Nat.one_le_of_lt i.2
  have hball : ∀ m : ℕ, ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Euc n) (m + 1 : ℝ))),
      EuclideanSpace.jacobianMatrix (pieceLayer A B b (ℓ i) (c i) (d i) (σ i)) x ∈
        Matrix.orthogonalGroup (Fin n) ℝ := fun m ↦ by
    let w : ℝ := 2 * (m + 2 : ℝ)
    have hw : 0 < w := by positivity
    let R : ℝ := -(m + 2 : ℝ) - w * (i.1 : ℝ)
    let Ωs : Fin N → Set (Euc n) := slabCell hn R w
    have hpart := isAdmissiblePartition_slabs hn hN R hw
    have hp := isAdmissiblePartition_iff.mp hpart
    have hsub : Metric.ball (0 : Euc n) (m + 1 : ℝ) ⊆ Ωs i := fun x hx ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hcoord := abs_lt.mp
        ((abs_apply_le_supNorm x ⟨0, hn⟩).trans_lt ((supNorm_le_norm x).trans_lt hx))
      exact ⟨Or.inr (by simp only [R]; linarith),
        Or.inr (by simp only [R, w]; push_cast; linarith)⟩
    filter_upwards [ae_restrict_of_ae (hall Ωs hpart),
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with x horth hxball
    have hev : focusMap Ωs A B b ℓ c d σ =ᶠ[𝓝 x] pieceLayer A B b (ℓ i) (c i) (d i) (σ i) := by
      filter_upwards [((hp.2.2.2.1 i).2.1).mem_nhds (hsub hxball)] with y hy
      rw [focusMap_apply, Finset.sum_eq_single i]
      · exact indicator_of_mem hy _
      · intro j _ hji
        exact indicator_of_notMem (Disjoint.notMem_of_mem_left (hp.2.2.1 hji.symm) hy) _
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hJ : EuclideanSpace.jacobianMatrix (focusMap Ωs A B b ℓ c d σ) x =
        EuclideanSpace.jacobianMatrix (pieceLayer A B b (ℓ i) (c i) (d i) (σ i)) x := by
      ext r s; rw [EuclideanSpace.jacobianMatrix_apply, EuclideanSpace.jacobianMatrix_apply,
        hev.fderiv_eq]
    rwa [← hJ]
  have hiUnion : (⋃ m : ℕ, Metric.ball (0 : Euc n) (m + 1 : ℝ)) = Set.univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true, Metric.mem_ball, dist_zero_right]
    exact ⟨Nat.floor ‖x‖, Nat.lt_floor_add_one ‖x‖⟩
  have hres := (ae_restrict_iUnion_iff _ _).mpr hball
  rwa [hiUnion, Measure.restrict_univ] at hres

/-! ### 3. Necessity & Complete Characterization -/

private lemma mem_twoSlopePiecewiseAffine_of_ae_deriv {α β : ℝ} {σ : ℝ → ℝ}
    (hpc1 : IsScalarPiecewiseC1 σ) (hae : ∀ᵐ t : ℝ, deriv σ t ∈ ({α, β} : Set ℝ)) :
    σ ∈ TwoSlopePiecewiseAffine α β := by
  have hp := isScalarPiecewiseC1_iff.mp hpc1
  obtain ⟨K, hLip⟩ := hp.1
  rw [mem_twoSlopePiecewiseAffine_iff]
  refine ⟨hae, isScalarPiecewiseAffine_iff.mpr ⟨hpc1, fun t ht ↦ ?_⟩, hLip.continuous⟩
  set C := connectedComponentIn (scalarNonDiffSet σ)ᶜ t
  have hCo : IsOpen C := hp.2.1.isOpen_compl.connectedComponentIn
  have hCc : IsConnected C := isConnected_connectedComponentIn_iff.mpr ht
  have hcont_d : ContinuousOn (deriv σ) C :=
    ((hp.2.2.1 t ht).continuousOn_derivWithin hCo.uniqueDiffOn le_rfl).congr
      fun s hs ↦ (derivWithin_of_isOpen hCo hs).symm
  have hall_d : ∀ s ∈ C, deriv σ s ∈ ({α, β} : Set ℝ) := fun s hs ↦ by
    by_contra hnot
    have hV : IsOpen (C ∩ (deriv σ) ⁻¹' ({α, β} : Set ℝ)ᶜ) :=
      hcont_d.isOpen_inter_preimage hCo
        ((isClosed_singleton : IsClosed ({α} : Set ℝ)).union
          (isClosed_singleton : IsClosed ({β} : Set ℝ))).isOpen_compl
    exact hV.measure_ne_zero volume ⟨s, hs, hnot⟩
      (measure_mono_null (fun u hu ↦ hu.2) (ae_iff.mp hae))
  have hconst_d : ∀ s ∈ C, deriv σ s = deriv σ t := fun s hs ↦ by
    have htC : t ∈ C := mem_connectedComponentIn ht
    by_contra hne
    have h1 : deriv σ s = α ∨ deriv σ s = β := by simpa using hall_d s hs
    have h2 : deriv σ t = α ∨ deriv σ t = β := by simpa using hall_d t htC
    have hab : α ≠ β := by
      rintro rfl; rcases h1 with h | h <;> rcases h2 with h' | h' <;> exact hne (h.trans h'.symm)
    have himg : IsPreconnected (deriv σ '' C) := hCc.isPreconnected.image _ hcont_d
    have hmem_α : α ∈ deriv σ '' C := by
      rcases h1 with h1α | h1β
      · exact ⟨s, hs, h1α⟩
      · exact ⟨t, htC, h2.resolve_right fun h2β ↦ hne (h1β.trans h2β.symm)⟩
    have hmem_β : β ∈ deriv σ '' C := by
      rcases h1 with h1α | h1β
      · exact ⟨t, htC, h2.resolve_left fun h2α ↦ hne (h1α.trans h2α.symm)⟩
      · exact ⟨s, hs, h1β⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · obtain ⟨w, _, hw1, hw2⟩ :=
        himg (Iio ((α + β) / 2)) (Ioi ((α + β) / 2)) isOpen_Iio isOpen_Ioi
          (fun z ⟨u, hu, hzu⟩ ↦ by
            rcases hall_d u hu with hα | hβ
            · exact Or.inl (by rw [← hzu, hα]; change α < (α + β) / 2; linarith)
            · exact Or.inr (by
                rw [← hzu, mem_singleton_iff.mp hβ]; change (α + β) / 2 < β; linarith))
          ⟨α, hmem_α, by change α < (α + β) / 2; linarith⟩
          ⟨β, hmem_β, by change (α + β) / 2 < β; linarith⟩
      exact lt_asymm hw1 hw2
    · obtain ⟨w, _, hw1, hw2⟩ :=
        himg (Iio ((α + β) / 2)) (Ioi ((α + β) / 2)) isOpen_Iio isOpen_Ioi
          (fun z ⟨u, hu, hzu⟩ ↦ by
            rcases hall_d u hu with hα | hβ
            · exact Or.inr (by rw [← hzu, hα]; change (α + β) / 2 < α; linarith)
            · exact Or.inl (by
                rw [← hzu, mem_singleton_iff.mp hβ]; change β < (α + β) / 2; linarith))
          ⟨β, hmem_β, by change β < (α + β) / 2; linarith⟩
          ⟨α, hmem_α, by change (α + β) / 2 < α; linarith⟩
      exact lt_asymm hw1 hw2
  set a := deriv σ t
  have hdiff_C : DifferentiableOn ℝ σ C := fun s hs ↦ by
    have hnot : s ∉ scalarNonDiffSet σ := connectedComponentIn_subset _ _ hs
    rw [mem_scalarNonDiffSet_iff, not_not] at hnot
    exact hnot.differentiableWithinAt
  have hg_fn : DifferentiableOn ℝ (fun u : ℝ ↦ a * u) C :=
    (differentiable_id.const_mul a).differentiableOn
  obtain ⟨b, hb⟩ := hCo.exists_eq_add_of_fderiv_eq hCc.isPreconnected hdiff_C hg_fn fun s hs ↦ by
    have hs_diff : DifferentiableAt ℝ σ s := by
      have hnot : s ∉ scalarNonDiffSet σ := connectedComponentIn_subset _ _ hs
      rwa [mem_scalarNonDiffSet_iff, not_not] at hnot
    have hg_at : HasDerivAt (fun u : ℝ ↦ a * u) a s := by
      simpa using (hasDerivAt_id s).const_mul a
    ext
    rw [hs_diff.hasDerivAt.hasFDerivAt.fderiv,
      (show fderiv ℝ (fun u : ℝ ↦ a * u) s = ContinuousLinearMap.toSpanSingleton ℝ a from
        hg_at.hasFDerivAt.fderiv),
      hconst_d s hs]
  exact ⟨a, b, fun s hs ↦ by simpa [add_comm] using hb hs⟩

private lemma exists_affine_of_ae_deriv_eq_const {σ : ℝ → ℝ} (hpc1 : IsScalarPiecewiseC1 σ)
    {γ : ℝ} (hae : ∀ᵐ t : ℝ, deriv σ t = γ) :
    ∃ μ : ℝ, ∀ t : ℝ, σ t = γ * t + μ := by
  obtain ⟨K, hLip⟩ := (isScalarPiecewiseC1_iff.mp hpc1).1
  refine ⟨σ 0, fun t ↦ ?_⟩
  have hsub := hLip.lipschitzOnWith.absolutelyContinuousOnInterval.integral_deriv_eq_sub
    (a := 0) (b := t)
  have hint_eq : (∫ s in (0 : ℝ)..t, deriv σ s) = ∫ s in (0 : ℝ)..t, γ :=
    intervalIntegral.integral_congr_ae (by filter_upwards [hae] with s hs _ using hs)
  rw [hint_eq, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hsub
  linarith

private lemma measurableSet_ortho_mat_pi {m : ℕ} (A B : Mat (m + 1)) (ℓ d : ℝ) (σ : ℝ → ℝ) :
    MeasurableSet {y : Fin (m + 1) → ℝ |
      ℓ • (1 : Mat (m + 1)) + d • (Aᵀ * Matrix.diagonal (fun j ↦ deriv σ (y j)) * B) ∈
        Matrix.orthogonalGroup (Fin (m + 1)) ℝ} := by
  have heq : {y : Fin (m + 1) → ℝ |
      ℓ • (1 : Mat (m + 1)) + d • (Aᵀ * Matrix.diagonal (fun j ↦ deriv σ (y j)) * B) ∈
        Matrix.orthogonalGroup (Fin (m + 1)) ℝ} =
      ⋂ (u : Fin (m + 1)) (v : Fin (m + 1)),
        (fun y : Fin (m + 1) → ℝ ↦
          let M := ℓ • (1 : Mat (m + 1)) + d • (Aᵀ * Matrix.diagonal (fun j ↦ deriv σ (y j)) * B)
          (M * Mᵀ) u v) ⁻¹' {(1 : Mat (m + 1)) u v} := by
    ext y; simp only [mem_ofPred, Matrix.mem_orthogonalGroup_iff, mem_iInter, mem_preimage,
      mem_singleton_iff, ← Matrix.ext_iff]
  rw [heq]
  refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦
    isClosed_singleton.measurableSet.preimage ?_
  have hentry : ∀ r s : Fin (m + 1), Measurable (fun y : Fin (m + 1) → ℝ ↦
      (ℓ • (1 : Mat (m + 1)) + d • (Aᵀ * Matrix.diagonal (fun j ↦ deriv σ (y j)) * B)) r s) := by
    intro r s
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    refine measurable_const.add (Measurable.const_mul ?_ d)
    refine Finset.measurable_sum _ fun k _ ↦ (Finset.measurable_sum _ fun q _ ↦ ?_).mul_const _
    by_cases hkq : q = k
    · subst hkq; simp only [↓reduceIte]
      exact measurable_const.mul ((measurable_deriv σ).comp (measurable_pi_apply q))
    · simp only [hkq, ↓reduceIte, mul_zero]; exact measurable_const
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.measurable_sum _ fun k _ ↦ (hentry u k).mul (hentry v k)

private lemma rank_one_symm_ortho_ne_zero {m : ℕ} {A B : Mat (m + 1)}
    (hA : A ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
    (hB : B ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (r : Fin (m + 1)) :
    Aᵀ * Matrix.diagonal (Pi.single r (1 : ℝ)) * B +
      Bᵀ * Matrix.diagonal (Pi.single r (1 : ℝ)) * A ≠ 0 := by
  intro hzero
  set E₀ : Mat (m + 1) := Matrix.diagonal (Pi.single r (1 : ℝ))
  have hAA1 : A * Aᵀ = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff]
  have hBB1 : B * Bᵀ = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff]
  have hconj : E₀ * (B * Aᵀ) + (A * Bᵀ) * E₀ = 0 := by
    have h1 := congrArg (fun M ↦ A * M * Aᵀ) hzero
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul] at h1
    have ht1 : A * (Aᵀ * E₀ * B) * Aᵀ = E₀ * (B * Aᵀ) := by
      calc A * (Aᵀ * E₀ * B) * Aᵀ = ((A * Aᵀ) * E₀) * (B * Aᵀ) := by simp [Matrix.mul_assoc]
        _ = E₀ * (B * Aᵀ) := by rw [hAA1, Matrix.one_mul]
    have ht2 : A * (Bᵀ * E₀ * A) * Aᵀ = (A * Bᵀ) * E₀ := by
      calc A * (Bᵀ * E₀ * A) * Aᵀ = (A * Bᵀ) * E₀ * (A * Aᵀ) := by simp [Matrix.mul_assoc]
        _ = (A * Bᵀ) * E₀ := by rw [hAA1, Matrix.mul_one]
    rwa [ht1, ht2] at h1
  have hmul_left : ∀ j : Fin (m + 1), (E₀ * (B * Aᵀ)) r j = (B * Aᵀ) r j := fun j ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single r]
    · simp [E₀]
    · intro k _ hkr; simp [E₀, hkr.symm]
    · intro h; exact (h (Finset.mem_univ r)).elim
  have hmul_right : ∀ j : Fin (m + 1), ((A * Bᵀ) * E₀) r j =
      if j = r then (A * Bᵀ) r r else 0 := fun j ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · by_cases hjr : j = r
      · subst hjr; simp [E₀]
      · simp [E₀, hjr]
    · intro k _ hkj; simp [E₀, hkj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hrow_zero : ∀ j : Fin (m + 1), (B * Aᵀ) r j = 0 := fun j ↦ by
    have hrj := congrFun (congrFun hconj r) j
    rw [Matrix.add_apply, hmul_left j, hmul_right j, Matrix.zero_apply] at hrj
    by_cases hjr : j = r
    · subst hjr; simp only [↓reduceIte] at hrj
      have htr : (A * Bᵀ) j j = (B * Aᵀ) j j := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      linarith
    · simp only [hjr, ↓reduceIte, add_zero] at hrj; exact hrj
  have hBA_orth : (B * Aᵀ) * (B * Aᵀ)ᵀ = 1 := by
    have hAA2 : Aᵀ * A = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff']
    calc (B * Aᵀ) * (B * Aᵀ)ᵀ = B * ((Aᵀ * A) * Bᵀ) := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hAA2, Matrix.one_mul, hBB1]
  have h1 := congrFun (congrFun hBA_orth r) r
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hrow_zero, mul_zero,
    Finset.sum_const_zero, Matrix.one_apply_eq] at h1
  norm_num at h1

private lemma single_pieceLayer_necessity {n : ℕ} (hn : 1 ≤ n) {A B : Mat n} {b : Euc n}
    {ℓ c d : ℝ} {σ : ℝ → ℝ} (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hd : d ≠ 0) (hσ : IsScalarPiecewiseC1 σ)
    (horth : ∀ᵐ x : Euc n,
      EuclideanSpace.jacobianMatrix (pieceLayer A B b ℓ c d σ) x ∈
        Matrix.orthogonalGroup (Fin n) ℝ) :
    (ℓ = 0 ∧ σ ∈ TwoSlopePiecewiseAffine (-1 / d) (1 / d)) ∨
    (A = B ∧ σ ∈ TwoSlopePiecewiseAffine ((1 - ℓ) / d) (-(1 + ℓ) / d)) ∨
    (A = -B ∧ σ ∈ TwoSlopePiecewiseAffine ((ℓ - 1) / d) ((ℓ + 1) / d)) ∨
    (∃ γ μ : ℝ, (∀ t, σ t = γ * t + μ) ∧
      ℓ • (1 : Mat n) + (d * γ) • (Aᵀ * B) ∈ Matrix.orthogonalGroup (Fin n) ℝ) := by
  obtain ⟨K, hLip⟩ := (isScalarPiecewiseC1_iff.mp hσ).1
  have hae_diff : ∀ᵐ x : Euc n, ∀ j : Fin n,
      DifferentiableAt ℝ σ ((B.toEuclideanLin x + b) j) :=
    ae_all_iff.mpr fun j ↦ ae_coord_ortho_affine hB b hLip.ae_differentiableAt j
  have hae_mat : ∀ᵐ x : Euc n,
      ℓ • (1 : Mat n) + d • (Aᵀ * Matrix.diagonal
        (fun j ↦ deriv σ ((B.toEuclideanLin x + b) j)) * B) ∈
        Matrix.orthogonalGroup (Fin n) ℝ := by
    filter_upwards [horth, hae_diff] with x hx hdiff
    rwa [jacobianMatrix_pieceLayer_of_diff A B b ℓ c d σ hdiff] at hx
  let invAff : Euc n → Euc n := fun y ↦ Bᵀ.toEuclideanLin (y - b)
  have hBB1 : B * Bᵀ = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff]
  have hBB2 : Bᵀ * B = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff']
  have hAA1 : A * Aᵀ = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff]
  have hB_inv : ∀ y : Euc n, B.toEuclideanLin (invAff y) + b = y := fun y ↦ by
    have h1 : B.toEuclideanLin (Bᵀ.toEuclideanLin (y - b)) = y - b := by
      change WithLp.toLp 2 (B *ᵥ (Bᵀ *ᵥ (y - b).ofLp)) = y - b
      rw [Matrix.mulVec_mulVec, hBB1, Matrix.one_mulVec]
    rw [h1, sub_add_cancel]
  have hBT_orth : Bᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]; exact hBB2
  have hmp_inv : MeasurePreserving invAff volume volume := by
    have hfun : invAff =
        (fun z : Euc n ↦ Bᵀ.toEuclideanLin z + 0) ∘ (fun y : Euc n ↦ y + (-b)) := by
      ext y i; simp [invAff, sub_eq_add_neg]
    rw [hfun]
    exact (measurePreserving_ortho_affine hBT_orth 0).comp
      (measurePreserving_add_right volume (-b))
  have hae_pi : ∀ᵐ y : Fin n → ℝ,
      ℓ • (1 : Mat n) + d • (Aᵀ * Matrix.diagonal (fun j ↦ deriv σ (y j)) * B) ∈
        Matrix.orthogonalGroup (Fin n) ℝ := by
    have hae_y : ∀ᵐ y : Euc n,
        ℓ • (1 : Mat n) + d • (Aᵀ * Matrix.diagonal (fun j ↦ deriv σ (y j)) * B) ∈
          Matrix.orthogonalGroup (Fin n) ℝ := by
      filter_upwards [hmp_inv.quasiMeasurePreserving.ae hae_mat] with y hy
      simpa only [hB_inv y] using hy
    exact (PiLp.volume_preserving_toLp (Fin n)).quasiMeasurePreserving.ae hae_y
  set P : Mat n := A * Bᵀ
  have hP_orth : P ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    calc (A * Bᵀ) * (A * Bᵀ)ᵀ = A * ((Bᵀ * B) * Aᵀ) := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hBB2, Matrix.one_mul, hAA1]
  have horth_eqs : ∀ (w : Fin n → ℝ),
      ℓ • (1 : Mat n) + d • (Aᵀ * Matrix.diagonal w * B) ∈ Matrix.orthogonalGroup (Fin n) ℝ →
      let D := Matrix.diagonal w
      P * (D * D) = (D * D) * P ∧
      (ℓ ^ 2 - 1) • (1 : Mat n) + d ^ 2 • (Bᵀ * (D * D) * B) +
        (ℓ * d) • (Aᵀ * D * B + Bᵀ * D * A) = 0 := by
    intro w hw; dsimp only
    set D : Mat n := Matrix.diagonal w
    have hDT : Dᵀ = D := Matrix.diagonal_transpose w
    set M : Mat n := ℓ • (1 : Mat n) + d • (Aᵀ * D * B)
    have hMT : Mᵀ = ℓ • (1 : Mat n) + d • (Bᵀ * D * A) := by
      simp [M, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul, hDT,
        Matrix.mul_assoc]
    have h1 : Mᵀ * M = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff']
    have h2 : M * Mᵀ = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff]
    have hexp1 : (ℓ ^ 2 - 1) • (1 : Mat n) + d ^ 2 • (Bᵀ * (D * D) * B) +
        (ℓ * d) • (Aᵀ * D * B + Bᵀ * D * A) = 0 := by
      have hquad : Mᵀ * M = (ℓ * ℓ) • (1 : Mat n) + (d * d) • (Bᵀ * (D * D) * B) +
          (ℓ * d) • (Aᵀ * D * B + Bᵀ * D * A) := by
        rw [hMT]
        simp only [M, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one]
        have hmid : Bᵀ * D * A * (Aᵀ * D * B) = Bᵀ * (D * D) * B := by
          calc Bᵀ * D * A * (Aᵀ * D * B) = Bᵀ * (D * ((A * Aᵀ) * (D * B))) := by
                simp [Matrix.mul_assoc]
            _ = Bᵀ * (D * D) * B := by rw [hAA1, Matrix.one_mul]; simp [Matrix.mul_assoc]
        rw [hmid]; ext r s; simp [smul_eq_mul]; ring
      rw [h1] at hquad
      ext r s; have hrs := congrFun (congrFun hquad r) s
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
        smul_eq_mul] at hrs ⊢
      linarith
    have hexp2 : (ℓ ^ 2 - 1) • (1 : Mat n) + d ^ 2 • (Aᵀ * (D * D) * A) +
        (ℓ * d) • (Aᵀ * D * B + Bᵀ * D * A) = 0 := by
      have hquad : M * Mᵀ = (ℓ * ℓ) • (1 : Mat n) + (d * d) • (Aᵀ * (D * D) * A) +
          (ℓ * d) • (Aᵀ * D * B + Bᵀ * D * A) := by
        rw [hMT]
        simp only [M, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one]
        have hmid : Aᵀ * D * B * (Bᵀ * D * A) = Aᵀ * (D * D) * A := by
          calc Aᵀ * D * B * (Bᵀ * D * A) = Aᵀ * (D * ((B * Bᵀ) * (D * A))) := by
                simp [Matrix.mul_assoc]
            _ = Aᵀ * (D * D) * A := by rw [hBB1, Matrix.one_mul]; simp [Matrix.mul_assoc]
        rw [hmid]; ext r s; simp [smul_eq_mul]; ring
      rw [h2] at hquad
      ext r s; have hrs := congrFun (congrFun hquad r) s
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
        smul_eq_mul] at hrs ⊢
      linarith
    have hAB_sq : Aᵀ * (D * D) * A = Bᵀ * (D * D) * B := by
      refine smul_right_injective (Mat n) (pow_ne_zero 2 hd) ?_
      have hsub := congrArg₂ (· - ·) hexp2 hexp1
      simp only [sub_self, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub, sub_eq_zero] at hsub
      exact hsub
    have hcomm : P * (D * D) = (D * D) * P := by
      calc P * (D * D) = A * (Bᵀ * (D * D) * (B * Bᵀ)) := by
            rw [hBB1, Matrix.mul_one]; simp [P, Matrix.mul_assoc]
        _ = A * ((Bᵀ * (D * D) * B) * Bᵀ) := by simp [Matrix.mul_assoc]
        _ = A * ((Aᵀ * (D * D) * A) * Bᵀ) := by rw [hAB_sq]
        _ = ((A * Aᵀ) * (D * D)) * P := by simp [P, Matrix.mul_assoc]
        _ = (D * D) * P := by rw [hAA1, Matrix.one_mul]
    exact ⟨hcomm, hexp1⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  have hmeas_base := measurableSet_ortho_mat_pi A B ℓ d σ
  have hslice_all : ∀ (T : Set (Fin (m + 1) → ℝ)), MeasurableSet T → (∀ᵐ y, y ∈ T) →
      ∀ r : Fin (m + 1), ∃ w_rest : Fin m → ℝ, ∀ᵐ t : ℝ,
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) r).symm (t, w_rest) ∈ T := by
    intro T hT haeT r
    let e_r := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) r
    have hmp_r : MeasurePreserving e_r.symm
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) volume :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) r).symm
    have hmeas_prod : MeasurableSet {p : (Fin m → ℝ) × ℝ | e_r.symm p.swap ∈ T} :=
      hT.preimage (e_r.symm.measurable.comp measurable_swap)
    have hmp_swap : MeasurePreserving Prod.swap
        ((volume : Measure (Fin m → ℝ)).prod (volume : Measure ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      Measure.measurePreserving_swap
    have hae_prod : ∀ᵐ p : (Fin m → ℝ) × ℝ, e_r.symm p.swap ∈ T :=
      hmp_swap.quasiMeasurePreserving.ae (hmp_r.quasiMeasurePreserving.ae haeT)
    exact ((MeasureTheory.Measure.ae_prod_iff_ae_ae hmeas_prod).mp hae_prod).exists
  by_cases hℓ0 : ℓ = 0
  · refine Or.inl ⟨hℓ0, mem_twoSlopePiecewiseAffine_of_ae_deriv hσ ?_⟩
    subst hℓ0
    obtain ⟨w_rest, hae_t⟩ := hslice_all _ hmeas_base hae_pi 0
    filter_upwards [hae_t] with t ht
    set y := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm (t, w_rest)
    have hy0 : y 0 = t := congrArg Prod.fst
      ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).apply_symm_apply (t, w_rest))
    have heq2 := (horth_eqs (fun j ↦ deriv σ (y j)) ht).2
    have h1 : d ^ 2 • (Bᵀ * (Matrix.diagonal (fun j ↦ deriv σ (y j)) *
        Matrix.diagonal (fun j ↦ deriv σ (y j))) * B) = 1 := by
      ext u v; have huv := congrFun (congrFun heq2 u) v
      simp only [zero_pow (by norm_num : 2 ≠ 0), zero_sub, zero_mul, zero_smul, add_zero,
        neg_smul, one_smul, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply] at huv
      linarith
    have hD2 : d ^ 2 • (Matrix.diagonal (fun j ↦ deriv σ (y j)) *
        Matrix.diagonal (fun j ↦ deriv σ (y j))) = 1 := by
      have hmul := congrArg (fun X ↦ B * X * Bᵀ) h1
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at hmul
      have hlhs : B * (Bᵀ * (Matrix.diagonal (fun j ↦ deriv σ (y j)) *
          Matrix.diagonal (fun j ↦ deriv σ (y j))) * B) * Bᵀ =
          Matrix.diagonal (fun j ↦ deriv σ (y j)) *
            Matrix.diagonal (fun j ↦ deriv σ (y j)) := by
        calc B * (Bᵀ * (Matrix.diagonal (fun j ↦ deriv σ (y j)) *
                Matrix.diagonal (fun j ↦ deriv σ (y j))) * B) * Bᵀ
            = (B * Bᵀ) * (Matrix.diagonal (fun j ↦ deriv σ (y j)) *
                Matrix.diagonal (fun j ↦ deriv σ (y j))) * (B * Bᵀ) := by simp [Matrix.mul_assoc]
          _ = _ := by rw [hBB1, Matrix.one_mul, Matrix.mul_one]
      rwa [hlhs, hBB1] at hmul
    have h00 := congrFun (congrFun hD2 0) 0
    simp only [Matrix.smul_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq, smul_eq_mul, hy0] at h00
    have hsq : deriv σ t ^ 2 = (1 / d) ^ 2 := by field_simp [hd]; nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · exact Or.inr (mem_singleton_iff.mpr hpos)
    · exact Or.inl (by rw [hneg]; ring)
  · by_cases hconst_sq : ∃ b₀ : ℝ, ∀ᵐ t : ℝ, deriv σ t ^ 2 = b₀
    · obtain ⟨b₀, hae_b₀⟩ := hconst_sq
      have hae_all_b₀ : ∀ᵐ y : Fin (m + 1) → ℝ, ∀ j : Fin (m + 1), deriv σ (y j) ^ 2 = b₀ := by
        rw [ae_all_iff]; intro j
        have hq : QuasiMeasurePreserving (Function.eval j)
            (volume : Measure (Fin (m + 1) → ℝ)) volume := by
          rw [MeasureTheory.volume_pi]
          exact MeasureTheory.Measure.quasiMeasurePreserving_eval (fun _ ↦ (volume : Measure ℝ)) j
        exact hq.ae hae_b₀
      have hmeas_b₀ : MeasurableSet {y : Fin (m + 1) → ℝ | ∀ j, deriv σ (y j) ^ 2 = b₀} := by
        have h1 : {y : Fin (m + 1) → ℝ | ∀ j, deriv σ (y j) ^ 2 = b₀} =
            ⋂ j : Fin (m + 1), (fun y : Fin (m + 1) → ℝ ↦ deriv σ (y j) ^ 2) ⁻¹' {b₀} := by
          ext y; simp
        rw [h1]
        exact MeasurableSet.iInter fun j ↦ isClosed_singleton.measurableSet.preimage
          (((measurable_deriv σ).comp (measurable_pi_apply j)).pow_const 2)
      obtain ⟨w_rest, hae_t⟩ := hslice_all _ (hmeas_base.inter hmeas_b₀)
        (hae_pi.and hae_all_b₀) 0
      obtain ⟨t₀, ht₀_orth, ht₀_sq⟩ := hae_t.exists
      set γ := deriv σ t₀
      have hae_const : ∀ᵐ t : ℝ, deriv σ t = γ := by
        filter_upwards [hae_t] with t ⟨ht_orth, ht_sq⟩
        by_contra hne_t
        let e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
        set y₁ := e₀.symm (t, w_rest)
        set y₀ := e₀.symm (t₀, w_rest)
        have hdiff_y : ∀ j : Fin (m + 1), deriv σ (y₁ j) - deriv σ (y₀ j) =
            (deriv σ t - γ) * (Pi.single (0 : Fin (m + 1)) (1 : ℝ) : Fin (m + 1) → ℝ) j := by
          intro j; by_cases hj0 : j = 0
          · subst hj0
            have hy10 : y₁ 0 = t := congrArg Prod.fst (e₀.apply_symm_apply (t, w_rest))
            have hy00 : y₀ 0 = t₀ := congrArg Prod.fst (e₀.apply_symm_apply (t₀, w_rest))
            simp [hy10, hy00, γ]
          · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj0
            have hy1k : y₁ (Fin.succ k) = w_rest k :=
              congrFun (congrArg Prod.snd (e₀.apply_symm_apply (t, w_rest))) k
            have hy0k : y₀ (Fin.succ k) = w_rest k :=
              congrFun (congrArg Prod.snd (e₀.apply_symm_apply (t₀, w_rest))) k
            simp [hy1k, hy0k]
        set D₁ := Matrix.diagonal fun j ↦ deriv σ (y₁ j)
        set D₀ := Matrix.diagonal fun j ↦ deriv σ (y₀ j)
        have hD1_sq : D₁ * D₁ = b₀ • (1 : Mat (m + 1)) := by
          ext u v; by_cases huv : u = v
          · subst huv; simp [D₁, ← pow_two, ht_sq u]
          · simp [D₁, huv]
        have hD0_sq : D₀ * D₀ = b₀ • (1 : Mat (m + 1)) := by
          ext u v; by_cases huv : u = v
          · subst huv; simp [D₀, ← pow_two, ht₀_sq u]
          · simp [D₀, huv]
        have heq_t := (horth_eqs _ ht_orth).2
        have heq_t0 := (horth_eqs _ ht₀_orth).2
        change _ + d ^ 2 • (Bᵀ * (D₁ * D₁) * B) + (ℓ * d) • (Aᵀ * D₁ * B + Bᵀ * D₁ * A) = 0
          at heq_t
        change _ + d ^ 2 • (Bᵀ * (D₀ * D₀) * B) + (ℓ * d) • (Aᵀ * D₀ * B + Bᵀ * D₀ * A) = 0
          at heq_t0
        rw [hD1_sq] at heq_t; rw [hD0_sq] at heq_t0
        have hsub := congrArg₂ (· - ·) heq_t heq_t0
        simp only [sub_self, add_sub_add_left_eq_sub, ← smul_sub] at hsub
        have hzero_mat : (Aᵀ * D₁ * B + Bᵀ * D₁ * A) - (Aᵀ * D₀ * B + Bᵀ * D₀ * A) = 0 :=
          (smul_eq_zero.mp hsub).resolve_left (mul_ne_zero hℓ0 hd)
        have hD_diff : D₁ - D₀ = (deriv σ t - γ) • Matrix.diagonal (Pi.single 0 (1 : ℝ)) := by
          ext u v; by_cases huv : u = v
          · subst huv; simp [D₁, D₀, hdiff_y u]
          · simp [D₁, D₀, huv]
        have hlin_zero : (deriv σ t - γ) • (Aᵀ * Matrix.diagonal (Pi.single 0 (1 : ℝ)) * B +
            Bᵀ * Matrix.diagonal (Pi.single 0 (1 : ℝ)) * A) = 0 := by
          have hrw : (Aᵀ * D₁ * B + Bᵀ * D₁ * A) - (Aᵀ * D₀ * B + Bᵀ * D₀ * A) =
              Aᵀ * (D₁ - D₀) * B + Bᵀ * (D₁ - D₀) * A := by
            simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
          rw [hrw, hD_diff, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
            ← smul_add] at hzero_mat
          exact hzero_mat
        rcases smul_eq_zero.mp hlin_zero with hsc | hmat
        · exact hne_t (sub_eq_zero.mp hsc)
        · exact rank_one_symm_ortho_ne_zero hA hB 0 hmat
      obtain ⟨μ, hμ⟩ := exists_affine_of_ae_deriv_eq_const hσ hae_const
      refine Or.inr (Or.inr (Or.inr ⟨γ, μ, hμ, ?_⟩))
      have hae_all_γ : ∀ᵐ y : Fin (m + 1) → ℝ, ∀ j : Fin (m + 1), deriv σ (y j) = γ := by
        rw [ae_all_iff]; intro j
        have hq : QuasiMeasurePreserving (Function.eval j)
            (volume : Measure (Fin (m + 1) → ℝ)) volume := by
          rw [MeasureTheory.volume_pi]
          exact MeasureTheory.Measure.quasiMeasurePreserving_eval (fun _ ↦ (volume : Measure ℝ)) j
        exact hq.ae hae_const
      obtain ⟨y_wit, hy_orth, hy_γ⟩ := (hae_pi.and hae_all_γ).exists
      have hdiag_γ : Matrix.diagonal (fun j ↦ deriv σ (y_wit j)) = γ • (1 : Mat (m + 1)) := by
        ext u v; by_cases huv : u = v
        · subst huv; simp [hy_γ u]
        · simp [huv]
      rw [hdiag_γ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul] at hy_orth
      exact hy_orth
    · have hP_diag : ∀ r s : Fin (m + 1), r ≠ s → P r s = 0 := fun r s hrs ↦ by
        obtain ⟨w_rest, hae_t⟩ := hslice_all _ hmeas_base hae_pi r
        let e_r := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) r
        obtain ⟨k_idx, hk_idx⟩ : ∃ k : Fin m, r.succAbove k = s :=
          Fin.exists_succAbove_eq hrs.symm
        let b_s : ℝ := deriv σ (w_rest k_idx) ^ 2
        have hex_t : ∃ t : ℝ, e_r.symm (t, w_rest) ∈ {y : Fin (m + 1) → ℝ |
            ℓ • (1 : Mat (m + 1)) + d • (Aᵀ * Matrix.diagonal (fun j ↦ deriv σ (y j)) * B) ∈
              Matrix.orthogonalGroup (Fin (m + 1)) ℝ} ∧ deriv σ t ^ 2 ≠ b_s := by
          by_contra hall_eq; push Not at hall_eq
          exact hconst_sq ⟨b_s, hae_t.mono hall_eq⟩
        obtain ⟨t, ht_orth, ht_ne⟩ := hex_t
        set y := e_r.symm (t, w_rest)
        have hy_r : y r = t := congrArg Prod.fst (e_r.apply_symm_apply (t, w_rest))
        have hy_s : y s = w_rest k_idx := by
          rw [← hk_idx]
          exact congrFun (congrArg Prod.snd (e_r.apply_symm_apply (t, w_rest))) k_idx
        have hcomm := congrFun (congrFun (horth_eqs (fun j ↦ deriv σ (y j)) ht_orth).1 r) s
        simp only [Matrix.diagonal_mul_diagonal] at hcomm
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hy_r, hy_s, ← pow_two, ← pow_two] at hcomm
        have hzero : (deriv σ t ^ 2 - b_s) * P r s = 0 := by linarith
        exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ht_ne)
      have hP_pm : ∀ r : Fin (m + 1), P r r = 1 ∨ P r r = -1 := fun r ↦ by
        have hPP1 : P * Pᵀ = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff]
        have hrr := congrFun (congrFun hPP1 r) r
        rw [Matrix.mul_apply, Finset.sum_eq_single r, Matrix.transpose_apply, Matrix.one_apply_eq]
          at hrr
        · exact sq_eq_one_iff.mp (by rw [pow_two]; exact hrr)
        · intro k _ hkr; rw [Matrix.transpose_apply, hP_diag r k hkr.symm, zero_mul]
        · intro h; exact (h (Finset.mem_univ r)).elim
      have hPT : Pᵀ = P := by
        ext r s; by_cases hrs : r = s
        · subst hrs; rfl
        · rw [Matrix.transpose_apply, hP_diag s r (Ne.symm hrs), hP_diag r s hrs]
      have hA_eq_PB : A = P * B := by
        calc A = A * (Bᵀ * B) := by rw [hBB2, Matrix.mul_one]
          _ = P * B := by simp [P, Matrix.mul_assoc]
      have hB_diag_quad : ∀ r : Fin (m + 1), ∀ᵐ t : ℝ,
          (ℓ ^ 2 - 1) + d ^ 2 * deriv σ t ^ 2 + 2 * ℓ * d * P r r * deriv σ t = 0 := fun r ↦ by
        obtain ⟨w_rest, hae_t⟩ := hslice_all _ hmeas_base hae_pi r
        let e_r := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) r
        filter_upwards [hae_t] with t ht
        set y := e_r.symm (t, w_rest)
        have hy_r : y r = t := congrArg Prod.fst (e_r.apply_symm_apply (t, w_rest))
        set D := Matrix.diagonal fun j ↦ deriv σ (y j)
        have heq2 : (ℓ ^ 2 - 1) • (1 : Mat (m + 1)) + d ^ 2 • (Bᵀ * (D * D) * B) +
            (ℓ * d) • (Aᵀ * D * B + Bᵀ * D * A) = 0 :=
          (horth_eqs (fun j ↦ deriv σ (y j)) ht).2
        have hconj := congrArg (fun X ↦ B * X * Bᵀ) heq2
        have ht_mid0 : B * ((ℓ ^ 2 - 1) • (1 : Mat (m + 1))) * Bᵀ =
            (ℓ ^ 2 - 1) • (1 : Mat (m + 1)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hBB1]
        have ht_mid1 : B * (d ^ 2 • (Bᵀ * (D * D) * B)) * Bᵀ = d ^ 2 • (D * D) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
          refine congrArg (d ^ 2 • ·) ?_
          calc B * (Bᵀ * (D * D) * B) * Bᵀ = (B * Bᵀ) * (D * D) * (B * Bᵀ) := by
                simp [Matrix.mul_assoc]
            _ = D * D := by rw [hBB1, Matrix.one_mul, Matrix.mul_one]
        have ht_mid2 : B * ((ℓ * d) • (Aᵀ * D * B + Bᵀ * D * A)) * Bᵀ =
            (ℓ * d) • (Pᵀ * D + D * P) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
          refine congrArg ((ℓ * d) • ·) ?_
          simp only [Matrix.add_mul, Matrix.mul_add]
          have ha1 : B * (Aᵀ * D * B) * Bᵀ = Pᵀ * D := by
            calc B * (Aᵀ * D * B) * Bᵀ = (B * Aᵀ) * D * (B * Bᵀ) := by simp [Matrix.mul_assoc]
              _ = Pᵀ * D := by rw [hBB1, Matrix.mul_one]; simp [P, Matrix.transpose_mul]
          have ha2 : B * (Bᵀ * D * A) * Bᵀ = D * P := by
            calc B * (Bᵀ * D * A) * Bᵀ = (B * Bᵀ) * D * (A * Bᵀ) := by simp [Matrix.mul_assoc]
              _ = D * P := by rw [hBB1, Matrix.one_mul]
          rw [ha1, ha2]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_zero, Matrix.zero_mul] at hconj
        rw [ht_mid0, ht_mid1, ht_mid2, hPT] at hconj
        have hrr := congrFun (congrFun hconj r) r
        simp only [D, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          Matrix.diagonal_mul_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul,
          Matrix.diagonal_apply_eq, Matrix.zero_apply, smul_eq_mul, hy_r] at hrr
        linarith
      have hP_const : ∀ r : Fin (m + 1), P r r = P 0 0 := fun r ↦ by
        by_contra hne_r
        have hsum0 : P r r + P 0 0 = 0 := by
          rcases hP_pm r with hr1 | hr1 <;> rcases hP_pm 0 with h01 | h01
          · exact (hne_r (hr1.trans h01.symm)).elim
          · linarith
          · linarith
          · exact (hne_r (hr1.trans h01.symm)).elim
        have hae_b : ∀ᵐ t : ℝ, deriv σ t ^ 2 = (1 - ℓ ^ 2) / d ^ 2 := by
          filter_upwards [hB_diag_quad r, hB_diag_quad 0] with t htr ht0
          have hadd : 2 * ((ℓ ^ 2 - 1) + d ^ 2 * deriv σ t ^ 2) +
              2 * ℓ * d * (P r r + P 0 0) * deriv σ t = 0 := by linarith
          rw [hsum0, mul_zero, zero_mul, add_zero] at hadd
          have h1 : d ^ 2 * deriv σ t ^ 2 = 1 - ℓ ^ 2 := by linarith
          rw [eq_div_iff (pow_ne_zero 2 hd)]; linarith
        exact hconst_sq ⟨(1 - ℓ ^ 2) / d ^ 2, hae_b⟩
      rcases hP_pm 0 with hP1 | hPm1
      · have hP_one : P = 1 := by
          ext r s; by_cases hrs : r = s
          · subst hrs; rw [hP_const r, hP1, Matrix.one_apply_eq]
          · rw [hP_diag r s hrs, Matrix.one_apply_ne hrs]
        have hAB : A = B := by rw [hA_eq_PB, hP_one, Matrix.one_mul]
        refine Or.inr (Or.inl ⟨hAB, mem_twoSlopePiecewiseAffine_of_ae_deriv hσ ?_⟩)
        filter_upwards [hB_diag_quad 0] with t ht
        rw [hP1] at ht
        have hfac : (ℓ + d * deriv σ t) ^ 2 = 1 := by nlinarith
        rcases sq_eq_one_iff.mp hfac with hp | hn1
        · exact Or.inl (by rw [eq_div_iff hd]; linarith)
        · exact Or.inr (mem_singleton_iff.mpr (by rw [eq_div_iff hd]; linarith))
      · have hP_neg : P = -1 := by
          ext r s; by_cases hrs : r = s
          · subst hrs; rw [hP_const r, hPm1, Matrix.neg_apply, Matrix.one_apply_eq]
          · rw [hP_diag r s hrs, Matrix.neg_apply, Matrix.one_apply_ne hrs, neg_zero]
        have hAB : A = -B := by rw [hA_eq_PB, hP_neg, Matrix.neg_mul, Matrix.one_mul]
        refine Or.inr (Or.inr (Or.inl ⟨hAB, mem_twoSlopePiecewiseAffine_of_ae_deriv hσ ?_⟩))
        filter_upwards [hB_diag_quad 0] with t ht
        rw [hPm1] at ht
        have hfac : (ℓ - d * deriv σ t) ^ 2 = 1 := by nlinarith
        rcases sq_eq_one_iff.mp hfac with hp | hn1
        · exact Or.inl (by rw [eq_div_iff hd]; linarith)
        · exact Or.inr (mem_singleton_iff.mpr (by rw [eq_div_iff hd]; linarith))

/-- Complete necessary and sufficient characterization of partition-gated parametric layers
`focusMap` whose Jacobian is orthogonal almost everywhere across all admissible partitions of `ℝⁿ`
(`1 ≤ n`), for `A, B ∈ O(n)`, `d i ≠ 0`, and scalar piecewise $C^1$ activations `σ i`. -/
theorem forall_partition_ae_jacobianMatrix_focusMap_orthogonal_iff {n N : ℕ} (hn : 1 ≤ n)
    {A B : Mat n} (b : Euc n) {ℓ : Fin N → ℝ} (c : Fin N → ℝ) {d : Fin N → ℝ}
    {σ : Fin N → ℝ → ℝ} (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hd : ∀ i, d i ≠ 0)
    (hσ : ∀ i, IsScalarPiecewiseC1 (σ i)) :
    (∀ Ωs : Fin N → Set (Euc n), IsAdmissiblePartition Set.univ Ωs →
      ∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix (focusMap Ωs A B b ℓ c d σ) x ∈
        Matrix.orthogonalGroup (Fin n) ℝ) ↔
    ∀ i : Fin N,
      (ℓ i = 0 ∧ σ i ∈ TwoSlopePiecewiseAffine (-1 / d i) (1 / d i)) ∨
      (A = B ∧ σ i ∈ TwoSlopePiecewiseAffine ((1 - ℓ i) / d i) (-(1 + ℓ i) / d i)) ∨
      (A = -B ∧ σ i ∈ TwoSlopePiecewiseAffine ((ℓ i - 1) / d i) ((ℓ i + 1) / d i)) ∨
      (∃ γ μ : ℝ, (∀ t, σ i t = γ * t + μ) ∧
        ℓ i • (1 : Mat n) + (d i * γ) • (Aᵀ * B) ∈ Matrix.orthogonalGroup (Fin n) ℝ) := by
  rw [forall_partition_ae_jacobianMatrix_focusMap_orthogonal_iff_forall_pieceLayer hn]
  refine ⟨fun hall i ↦ single_pieceLayer_necessity hn hA hB (hd i) (hσ i) (hall i),
    fun hcases i ↦ ?_⟩
  have h1part := isAdmissiblePartition_univ_fin_one n
  have hfocus1 : ∀ (fℓ fc fd : ℝ) (fσ : ℝ → ℝ),
      focusMap (fun _ : Fin 1 ↦ Set.univ) A B b (fun _ ↦ fℓ) (fun _ ↦ fc) (fun _ ↦ fd)
        (fun _ ↦ fσ) = pieceLayer A B b fℓ fc fd fσ := by
    intro fℓ fc fd fσ; ext x k; simp [focusMap_apply]
  rcases hcases i with ⟨hℓ0, hL⟩ | ⟨hAB, hL⟩ | ⟨hAB, hL⟩ | ⟨γ, μ, haff, hM⟩
  · simpa only [hfocus1] using ae_jacobianMatrix_focusMap_orthogonal_of_case_one h1part b
      (fun _ ↦ c i) hA hB (fun _ ↦ hd i) (fun _ ↦ hℓ0) (fun _ ↦ hL)
  · simpa only [hfocus1] using ae_jacobianMatrix_focusMap_orthogonal_of_case_two h1part b
      (fun _ ↦ c i) hB hAB (fun _ ↦ hd i) (fun _ ↦ hL)
  · simpa only [hfocus1] using ae_jacobianMatrix_focusMap_orthogonal_of_case_two_neg h1part b
      (fun _ ↦ c i) hB hAB (fun _ ↦ hd i) (fun _ ↦ hL)
  · exact Filter.Eventually.of_forall
      (jacobianMatrix_pieceLayer_orthogonal_of_affine_activation b (c i) haff hM)

/-- Characterization under a genuine non-affine skip piece (`ℓ i₀ ≠ 0` and `σ i₀` not globally
affine): orthogonal Jacobian a.e. across all admissible partitions holds if and only if either
`A = B` with `σ i ∈ L((1 - ℓ_i)/d_i, -(1 + ℓ_i)/d_i)` for all `i`, or `A = -B` with
`σ i ∈ L((ℓ_i - 1)/d_i, (ℓ_i + 1)/d_i)` for all `i`. -/
theorem forall_partition_ae_jacobianMatrix_focusMap_orthogonal_iff_of_nonAffine {n N : ℕ}
    (hn : 1 ≤ n) {A B : Mat n} (b : Euc n) {ℓ : Fin N → ℝ} (c : Fin N → ℝ) {d : Fin N → ℝ}
    {σ : Fin N → ℝ → ℝ} (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hd : ∀ i, d i ≠ 0)
    (hσ : ∀ i, IsScalarPiecewiseC1 (σ i))
    (hnonaff : ∃ i₀ : Fin N, ℓ i₀ ≠ 0 ∧ ¬ ∃ γ μ : ℝ, ∀ t, σ i₀ t = γ * t + μ) :
    (∀ Ωs : Fin N → Set (Euc n), IsAdmissiblePartition Set.univ Ωs →
      ∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix (focusMap Ωs A B b ℓ c d σ) x ∈
        Matrix.orthogonalGroup (Fin n) ℝ) ↔
    (A = B ∧ ∀ i, σ i ∈ TwoSlopePiecewiseAffine ((1 - ℓ i) / d i) (-(1 + ℓ i) / d i)) ∨
    (A = -B ∧ ∀ i, σ i ∈ TwoSlopePiecewiseAffine ((ℓ i - 1) / d i) ((ℓ i + 1) / d i)) := by
  refine ⟨fun hall ↦ ?_, fun h ↦ ?_⟩
  · have hcases :=
      (forall_partition_ae_jacobianMatrix_focusMap_orthogonal_iff hn b c hA hB hd hσ).mp hall
    obtain ⟨i₀, hℓi₀, hnotaff⟩ := hnonaff
    have hBB2 : Bᵀ * B = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff']
    have hB_ne_neg : B ≠ -B := fun hBneg ↦ by
      have hB0 : B = 0 := by
        ext r s; have hrs := congrFun (congrFun hBneg r) s
        rw [Matrix.neg_apply] at hrs; rw [Matrix.zero_apply]; linarith
      have h01 := congrFun (congrFun hBB2 ⟨0, hn⟩) ⟨0, hn⟩
      simp [hB0] at h01
    have hpair_comm : ∀ u v : ℝ, TwoSlopePiecewiseAffine u v = TwoSlopePiecewiseAffine v u := by
      intro u v; ext g; simp only [mem_twoSlopePiecewiseAffine_iff, Set.pair_comm]
    rcases hcases i₀ with ⟨h0, _⟩ | ⟨hAB, _⟩ | ⟨hAB, _⟩ | ⟨γ, μ, haff, _⟩
    · exact (hℓi₀ h0).elim
    · refine Or.inl ⟨hAB, fun i ↦ ?_⟩
      rcases hcases i with ⟨h0, hL⟩ | ⟨_, hL⟩ | ⟨hneg, _⟩ | ⟨γ, μ, haff, hM⟩
      · rw [h0, sub_zero, add_zero, hpair_comm]; exact hL
      · exact hL
      · exact (hB_ne_neg (hAB.symm.trans hneg)).elim
      · rw [hAB, hBB2, ← add_smul] at hM
        rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_smul, Matrix.transpose_one,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul] at hM
        have h00 := congrFun (congrFun hM ⟨0, hn⟩) ⟨0, hn⟩
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
        have hsq : (ℓ i + d i * γ) ^ 2 = 1 := by nlinarith
        refine mem_twoSlopePiecewiseAffine_of_ae_deriv (hσ i)
          (Filter.Eventually.of_forall fun t ↦ ?_)
        have hder : deriv (σ i) t = γ := by
          rw [funext haff]
          exact (((hasDerivAt_id t).const_mul γ).add_const μ).deriv |>.trans (by ring)
        rw [hder]
        rcases sq_eq_one_iff.mp hsq with hp | hn1
        · exact Or.inl (by rw [eq_div_iff (hd i)]; linarith)
        · exact Or.inr (mem_singleton_iff.mpr (by rw [eq_div_iff (hd i)]; linarith))
    · refine Or.inr ⟨hAB, fun i ↦ ?_⟩
      rcases hcases i with ⟨h0, hL⟩ | ⟨hpos, _⟩ | ⟨_, hL⟩ | ⟨γ, μ, haff, hM⟩
      · rw [h0, zero_sub, zero_add]; exact hL
      · exact (hB_ne_neg (hpos.symm.trans hAB)).elim
      · exact hL
      · rw [hAB, Matrix.transpose_neg, Matrix.neg_mul, hBB2, smul_neg, ← sub_eq_add_neg,
          ← sub_smul] at hM
        rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_smul, Matrix.transpose_one,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul] at hM
        have h00 := congrFun (congrFun hM ⟨0, hn⟩) ⟨0, hn⟩
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
        have hsq : (ℓ i - d i * γ) ^ 2 = 1 := by nlinarith
        refine mem_twoSlopePiecewiseAffine_of_ae_deriv (hσ i)
          (Filter.Eventually.of_forall fun t ↦ ?_)
        have hder : deriv (σ i) t = γ := by
          rw [funext haff]
          exact (((hasDerivAt_id t).const_mul γ).add_const μ).deriv |>.trans (by ring)
        rw [hder]
        rcases sq_eq_one_iff.mp hsq with hp | hn1
        · exact Or.inl (by rw [eq_div_iff (hd i)]; linarith)
        · exact Or.inr (mem_singleton_iff.mpr (by rw [eq_div_iff (hd i)]; linarith))
    · exact (hnotaff ⟨γ, μ, haff⟩).elim
  · rcases h with ⟨hAB, hL⟩ | ⟨hAB, hL⟩
    · intro Ωs hpart
      exact ae_jacobianMatrix_focusMap_orthogonal_of_case_two hpart b c hB hAB hd hL
    · intro Ωs hpart
      exact ae_jacobianMatrix_focusMap_orthogonal_of_case_two_neg hpart b c hB hAB hd hL

end Papers.arxiv_2508_02882

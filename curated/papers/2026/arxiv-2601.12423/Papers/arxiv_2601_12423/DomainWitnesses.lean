module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antonin Clerc, Michael Quellmalz, Moritz Piening, Philipp Flotho, Gregor Kornhardt, and Gabriele
Steidl, "HOT-POT: Optimal Transport for Sparse Stereo Matching", arXiv:2601.12423 (v2),
https://arxiv.org/abs/2601.12423, published in Journal of Mathematical Imaging and Vision 68(6),
pages 951-976, 2026, https://doi.org/10.1007/s10851-026-01336-3. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2601_12423.EpipolarDistance
public import Papers.arxiv_2601_12423.HierarchicalMatching

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Concrete Stereo Camera Configurations and Non-Vacuity Domain Witnesses

Formalization under standard Lean axioms of concrete calibrated stereo camera configurations,
end-to-end hierarchical matching and 3D reconstruction witnesses, non-vacuity witnesses for
Remark 2.3 (`depthRegRayDist`) and Remark 2.6 (`epipolarRayRight_inter_squareImage_eq`), and
geometric separation and non-metric examples for `arXiv:2601.12423v2` in
`namespace Papers.arxiv_2601_12423`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_12423

open Matrix WithLp
open scoped RealInnerProductSpace

/-! ### 1. Concrete $\mathrm{SO}(3)$ Rotations and Intrinsic Matrices -/

/-- $90^\circ$ rotation around the $z$-axis: $(a, b, c)^\top \mapsto (-b, a, c)^\top$. -/
@[expose] def rotZ90 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with | 0, 1 => -1 | 1, 0 => 1 | 2, 2 => 1 | _, _ => 0

/-- Definitional unfolding of `rotZ90`. -/
theorem rotZ90_def : rotZ90 = Matrix.of fun i j : Fin 3 ↦
    match i, j with | 0, 1 => -1 | 1, 0 => 1 | 2, 2 => 1 | _, _ => 0 := rfl

theorem rotZ90_mem_SO3 : rotZ90 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, by rw [Matrix.det_fin_three]; simp [rotZ90]⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotZ90, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]

@[simp] theorem mulVec3_rotZ90 (a b c : ℝ) : mulVec3 rotZ90 (vec3 a b c) = vec3 (-b) a c := by
  apply euclideanSpace_fin3_ext <;> simp [rotZ90, mulVec3_apply, Fin.sum_univ_three]
@[simp] theorem mulVec3_rotZ90_transpose (a b c : ℝ) :
    mulVec3 rotZ90ᵀ (vec3 a b c) = vec3 b (-a) c := by
  apply euclideanSpace_fin3_ext <;>
    simp [rotZ90, mulVec3_apply, Fin.sum_univ_three, Function.swap]

/-- $90^\circ$ rotation around the $x$-axis: $(a, b, c)^\top \mapsto (a, c, -b)^\top$. -/
@[expose] def rotX90 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with | 0, 0 => 1 | 1, 2 => 1 | 2, 1 => -1 | _, _ => 0

theorem rotX90_def : rotX90 = Matrix.of fun i j : Fin 3 ↦
    match i, j with | 0, 0 => 1 | 1, 2 => 1 | 2, 1 => -1 | _, _ => 0 := rfl

theorem rotX90_mem_SO3 : rotX90 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, by rw [Matrix.det_fin_three]; simp [rotX90]⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotX90, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]

@[simp] theorem mulVec3_rotX90 (a b c : ℝ) : mulVec3 rotX90 (vec3 a b c) = vec3 a c (-b) := by
  apply euclideanSpace_fin3_ext <;> simp [rotX90, mulVec3_apply, Fin.sum_univ_three]
@[simp] theorem mulVec3_rotX90_transpose (a b c : ℝ) :
    mulVec3 rotX90ᵀ (vec3 a b c) = vec3 a (-c) b := by
  apply euclideanSpace_fin3_ext <;>
    simp [rotX90, mulVec3_apply, Fin.sum_univ_three, Function.swap]

/-- $90^\circ$ rotation around the $y$-axis: $(a, b, c)^\top \mapsto (c, b, -a)^\top$. -/
@[expose] def rotY90 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with | 0, 2 => 1 | 1, 1 => 1 | 2, 0 => -1 | _, _ => 0

theorem rotY90_def : rotY90 = Matrix.of fun i j : Fin 3 ↦
    match i, j with | 0, 2 => 1 | 1, 1 => 1 | 2, 0 => -1 | _, _ => 0 := rfl

theorem rotY90_mem_SO3 : rotY90 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, by rw [Matrix.det_fin_three]; simp [rotY90]⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotY90, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]

@[simp] theorem mulVec3_rotY90 (a b c : ℝ) : mulVec3 rotY90 (vec3 a b c) = vec3 c b (-a) := by
  apply euclideanSpace_fin3_ext <;> simp [rotY90, mulVec3_apply, Fin.sum_univ_three]
@[simp] theorem mulVec3_rotY90_transpose (a b c : ℝ) :
    mulVec3 rotY90ᵀ (vec3 a b c) = vec3 (-c) b a := by
  apply euclideanSpace_fin3_ext <;>
    simp [rotY90, mulVec3_apply, Fin.sum_univ_three, Function.swap]

/-- Non-trivial left camera intrinsic matrix with focal length `2` and principal point `(1, 0)`. -/
@[expose] def klStd : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with | 0, 0 => 2 | 0, 2 => 1 | 1, 1 => 2 | 2, 2 => 1 | _, _ => 0

theorem klStd_def : klStd = Matrix.of fun i j : Fin 3 ↦
    match i, j with | 0, 0 => 2 | 0, 2 => 1 | 1, 1 => 2 | 2, 2 => 1 | _, _ => 0 := rfl

theorem klStd_spec : klStd.IsUpperTriangularPosDiag := by
  rw [Matrix.isUpperTriangularPosDiag_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [klStd]
  · fin_cases i <;> simp [klStd]

/-- Non-trivial right camera intrinsic matrix with focal length `3` and principal point `(0, 1)`. -/
@[expose] def krStd : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with | 0, 0 => 3 | 1, 1 => 3 | 1, 2 => 1 | 2, 2 => 1 | _, _ => 0

theorem krStd_def : krStd = Matrix.of fun i j : Fin 3 ↦
    match i, j with | 0, 0 => 3 | 1, 1 => 3 | 1, 2 => 1 | 2, 2 => 1 | _, _ => 0 := rfl

theorem krStd_spec : krStd.IsUpperTriangularPosDiag := by
  rw [Matrix.isUpperTriangularPosDiag_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [krStd]
  · fin_cases i <;> simp [krStd]

/-! ### 2. End-to-End Calibrated Stereo Multi-Object Recovery Witness -/

/-- Non-degenerate calibrated stereo camera pair with upper-triangular intrinsics `klStd`,
`krStd`, $90^\circ$ rotation `rotZ90`, and baseline $t = (2, 0, 1)^\top$. -/
@[expose] def stdStereoCam : StereoCameraPair where
  kl := klStd; kr := krStd; rot := rotZ90; trans := vec3 2 0 1
  kl_spec := klStd_spec; kr_spec := krStd_spec; rot_mem_SO3 := rotZ90_mem_SO3
  trans_ne_zero := by intro h; have h0 := congrFun (congrArg ofLp h) 0; simp at h0

@[simp] theorem stdStereoCam_kl : stdStereoCam.kl = klStd := rfl
@[simp] theorem stdStereoCam_kr : stdStereoCam.kr = krStd := rfl
@[simp] theorem stdStereoCam_rot : stdStereoCam.rot = rotZ90 := rfl
@[simp] theorem stdStereoCam_trans : stdStereoCam.trans = vec3 2 0 1 := rfl

private theorem stdStereoCam_mem_visibleRegion {w : EuclideanSpace ℝ (Fin 3)}
    (hw2 : 0 < w 2) (hr2 : 0 < w 2 + 1) : w ∈ stdStereoCam.visibleRegion := by
  rw [stdStereoCam.mem_visibleRegion_iff, inner_e3, inner_e3]
  have hrot : (mulVec3 stdStereoCam.rot w + stdStereoCam.trans) 2 = w 2 + 1 := by
    simp [rotZ90, mulVec3_apply, Fin.sum_univ_three]
  exact ⟨hw2, hrot ▸ hr2⟩

private theorem stdStereoCam_originRight_eq :
    stdStereoCam.originRight = vec3 0 2 (-1) := by
  rw [StereoCameraPair.originRight_def, stdStereoCam_rot, stdStereoCam_trans,
    mulVec3_rotZ90_transpose]
  apply euclideanSpace_fin3_ext <;> simp

private theorem stdStereoCam_cross3_ne_zero {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ stdStereoCam.visibleRegion) (hw0 : w 0 ≠ 0) :
    cross3 (stdStereoCam.dirLeft (stdStereoCam.projectLeft w))
      (stdStereoCam.dirRight (stdStereoCam.projectRight w)) ≠ 0 := by
  obtain ⟨_, _, hwL, hwR⟩ :=
    (stdStereoCam.isProjection_iff_lines w _ _ _ _).1 (stdStereoCam.isProjection_project hw)
  intro hpar
  have hcross_w : cross3 w stdStereoCam.originRight = 0 := by
    have h1 : cross3 (stdStereoCam.depthLeft w • stdStereoCam.dirLeft (stdStereoCam.projectLeft w))
        (stdStereoCam.depthRight w • stdStereoCam.dirRight (stdStereoCam.projectRight w)) = 0 := by
      rw [cross3_smul_left, cross3_smul_right, hpar, smul_zero, smul_zero]
    rw [← hwL, eq_sub_of_add_eq hwR.symm, cross3_sub_right, cross3_self, zero_sub,
      neg_eq_zero] at h1
    exact h1
  have h1 := congrFun (congrArg ofLp hcross_w) 1
  rw [stdStereoCam_originRight_eq, cross3_apply_one, vec3_apply_zero, vec3_apply_two,
    PiLp.zero_apply] at h1
  simp only [mul_zero, zero_sub, mul_neg_one, neg_neg] at h1
  exact hw0 h1

private theorem stdStereoCam_rayDist_pos_of_skew {w₁ w₂ : EuclideanSpace ℝ (Fin 3)}
    (hw₁ : w₁ ∈ stdStereoCam.visibleRegion) (hw₂ : w₂ ∈ stdStereoCam.visibleRegion)
    (hskew : ∀ lamL lamR : ℝ, lamL • w₁ ≠ lamR • (w₂ - stdStereoCam.originRight) +
      stdStereoCam.originRight) :
    0 < stdStereoCam.rayDist (stdStereoCam.projectLeft w₁) (stdStereoCam.projectRight w₂) := by
  refine lt_of_le_of_ne (stdStereoCam.rayDist_nonneg _ _) ?_
  intro heq
  obtain ⟨w', lamL', lamR', hrel⟩ :=
    stdStereoCam.exists_isProjectiveRel_of_rayDist_eq_zero heq.symm
  obtain ⟨hw'L, hw'R⟩ := (stdStereoCam.isProjectiveRel_iff_lines w' _ _ lamL' lamR').1 hrel
  have hp1 := (stdStereoCam.isProjection_iff_lines w₁ _ _ _ _).1
    (stdStereoCam.isProjection_project hw₁)
  have hp2 := (stdStereoCam.isProjection_iff_lines w₂ _ _ _ _).1
    (stdStereoCam.isProjection_project hw₂)
  have hdirL : stdStereoCam.dirLeft (stdStereoCam.projectLeft w₁) =
      (stdStereoCam.depthLeft w₁)⁻¹ • w₁ := by
    have h := congrArg ((stdStereoCam.depthLeft w₁)⁻¹ • ·) hp1.2.2.1
    rwa [smul_smul, inv_mul_cancel₀ hp1.1.ne', one_smul, eq_comm] at h
  have hdirR : stdStereoCam.dirRight (stdStereoCam.projectRight w₂) =
      (stdStereoCam.depthRight w₂)⁻¹ • (w₂ - stdStereoCam.originRight) := by
    have h := congrArg ((stdStereoCam.depthRight w₂)⁻¹ • ·) (eq_sub_of_add_eq hp2.2.2.2.symm)
    rwa [smul_smul, inv_mul_cancel₀ hp2.2.1.ne', one_smul] at h
  rw [hdirL, smul_smul] at hw'L
  rw [hdirR, smul_smul] at hw'R
  exact hskew (lamL' * (stdStereoCam.depthLeft w₁)⁻¹)
    (lamR' * (stdStereoCam.depthRight w₂)⁻¹) (hw'L.symm.trans hw'R)

/-- Two 3D objects in `stdStereoCam.visibleRegion`, each consisting of two 3D points. -/
@[expose] def stdWorldObjects : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3)
  | 0, 0 => vec3 1 0 1
  | 0, 1 => vec3 2 0 1
  | 1, 0 => vec3 1 1 1
  | 1, 1 => vec3 2 (-1) 1

/-- Definitional unfolding of `stdWorldObjects`. -/
theorem stdWorldObjects_def : stdWorldObjects = fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => vec3 1 0 1
    | 0, 1 => vec3 2 0 1
    | 1, 0 => vec3 1 1 1
    | 1, 1 => vec3 2 (-1) 1 := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem stdWorldObjects_00 : stdWorldObjects 0 0 = vec3 1 0 1 := rfl
@[simp] theorem stdWorldObjects_01 : stdWorldObjects 0 1 = vec3 2 0 1 := rfl
@[simp] theorem stdWorldObjects_10 : stdWorldObjects 1 0 = vec3 1 1 1 := rfl
@[simp] theorem stdWorldObjects_11 : stdWorldObjects 1 1 = vec3 2 (-1) 1 := rfl

private theorem fin2_filter_singleton (r c : Fin 2) :
    ((List.finRange 2).flatMap (fun i ↦ (List.finRange 2).map (fun j ↦ (i, j)))).filter
      (fun p : Fin 2 × Fin 2 ↦ p.1 ∈ ({r} : Finset (Fin 2)) ∧
        p.2 ∈ ({c} : Finset (Fin 2))) = [(r, c)] := by
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;>
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> decide

private theorem naiveGreedyAux_fin2_step_singleton (C : Matrix (Fin 2) (Fin 2) ℝ)
    (r₀ c₀ : Fin 2) :
    naiveGreedyAux C 1 ({r₀} : Finset (Fin 2)) ({c₀} : Finset (Fin 2)) = [(r₀, c₀)] := by
  rw [naiveGreedyAux_succ, fin2_filter_singleton]; simp [naiveGreedyAux_zero]

private theorem naiveGreedyAux_fin2_of_min (C : Matrix (Fin 2) (Fin 2) ℝ)
    (h01 : C 0 0 ≤ C 0 1) (h10 : C 0 0 ≤ C 1 0) (h11 : C 0 0 ≤ C 1 1) :
    naiveGreedyAux C 2 Finset.univ Finset.univ = [(0, 0), (1, 1)] := by
  have hp : ((List.finRange 2).flatMap (fun i ↦ (List.finRange 2).map (fun j ↦ (i, j)))).filter
      (fun p : Fin 2 × Fin 2 ↦ p.1 ∈ (Finset.univ : Finset (Fin 2)) ∧
        p.2 ∈ (Finset.univ : Finset (Fin 2))) = [(0, 0), (0, 1), (1, 0), (1, 1)] := by decide
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [naiveGreedyAux_succ, hp]
  simp only [List.foldl_cons, List.foldl_nil, not_lt.2 h01, ↓reduceIte, not_lt.2 h10,
    not_lt.2 h11, herase, naiveGreedyAux_fin2_step_singleton]

/-- **End-to-end calibrated stereo multi-object matching and 3D reconstruction witness**:
for the two 3D objects `stdWorldObjects` observed by `stdStereoCam`, projecting into left and
right image point clouds and solving hierarchical balanced OT (`hotBalancedCost`) and equalized
hierarchical partial OT (`hotEqPotCost`) with ground cost `rayDist` yields zero matching cost,
zero object mismatch rate under canonical `naiveGreedyMatch`, exact 3D midpoint triangulation
`triangulateMidpoint` on every matched point, and zero squared 2-Wasserstein error. -/
theorem end_to_end_stereo_hot_recovery_witness :
    let X : Fin 2 → Fin 2 → ImagePlane :=
      fun i r ↦ stdStereoCam.projectLeft (stdWorldObjects i r)
    let Y : Fin 2 → Fin 2 → ImagePlane :=
      fun j s ↦ stdStereoCam.projectRight (stdWorldObjects j s)
    let idx : Fin 4 → Fin 2 × Fin 2 := (finProdFinEquiv (m := 2) (n := 2)).symm
    let W_gt : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
      fun k ↦ stdWorldObjects (idx k).1 (idx k).2
    let W_rec : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
      fun k ↦ stdStereoCam.triangulateMidpoint (X (idx k).1 (idx k).2) (Y (idx k).1 (idx k).2)
    (∀ i r, stdWorldObjects i r ∈ stdStereoCam.visibleRegion) ∧
    (∀ i r, stdStereoCam.rayDist (X i r) (Y i r) = 0 ∧
      stdStereoCam.epipolarDist (X i r) (Y i r) = 0) ∧
    (∀ i j : Fin 2, i ≠ j →
      0 < hotBalancedObjectCost stdStereoCam.rayDist X Y i j ∧
      0 < hotEqPotObjectCost stdStereoCam.rayDist X Y i j) ∧
    hotBalancedCost stdStereoCam.rayDist X Y = 0 ∧
    hotEqPotCost stdStereoCam.rayDist X Y = 0 ∧
    mismatchRate (fun i j : Fin 2 ↦ i = j)
      (naiveGreedyMatch (hotBalancedObjectCost stdStereoCam.rayDist X Y) id id) = 0 ∧
    mismatchRate (fun i j : Fin 2 ↦ i = j)
      (naiveGreedyMatch (hotEqPotObjectCost stdStereoCam.rayDist X Y) id id) = 0 ∧
    (∀ i r, stdStereoCam.triangulateMidpoint (X i r) (Y i r) = stdWorldObjects i r) ∧
    (TauCeti.wassersteinEDist 2
      (empiricalPointMeasure W_gt)
      (empiricalPointMeasure W_rec)).toReal ^ 2 = 0 := by
  intro X Y idx W_gt W_rec
  have hvis : ∀ i r, stdWorldObjects i r ∈ stdStereoCam.visibleRegion := fun i r ↦ by
    fin_cases i <;> fin_cases r <;> exact stdStereoCam_mem_visibleRegion (by simp) (by simp)
  have hw0 : ∀ i r, stdWorldObjects i r 0 ≠ 0 := fun i r ↦ by
    fin_cases i <;> fin_cases r <;> simp
  have hdiag : ∀ i r, stdStereoCam.rayDist (X i r) (Y i r) = 0 ∧
      stdStereoCam.epipolarDist (X i r) (Y i r) = 0 := fun i r ↦ by
    have hproj := stdStereoCam.isProjection_project (hvis i r)
    exact ⟨stdStereoCam.rayDist_eq_zero_of_isProjection (hvis i r) hproj,
      stdStereoCam.epipolarDist_eq_zero_of_isProjectiveRel hproj.toIsProjectiveRel⟩
  have hobj_diag : ∀ i : Fin 2, hotBalancedObjectCost stdStereoCam.rayDist X Y i i = 0 := fun i ↦ by
    rw [hotBalancedObjectCost_def]
    refine le_antisymm ?_ (otCost_nonneg (fun a b ↦ stdStereoCam.rayDist_nonneg a b) (X i) (Y i))
    refine (otCost_le_of_isTransportPlan stdStereoCam.rayDist (X i) (Y i)
      (isTransportPlan_permTransportPlan (Equiv.refl (Fin 2)))).trans_eq ?_
    rw [transportCost_permTransportPlan]; simp [hdiag]
  have hoff_point : ∀ i j : Fin 2, i ≠ j → ∀ r s : Fin 2,
      0 < stdStereoCam.rayDist (X i r) (Y j s) := fun i j hij r s ↦ by
    refine stdStereoCam_rayDist_pos_of_skew (hvis i r) (hvis j s) fun lamL lamR heq ↦ ?_
    have hc0 := congrFun (congrArg ofLp heq) 0
    have hc1 := congrFun (congrArg ofLp heq) 1
    have hc2 := congrFun (congrArg ofLp heq) 2
    rw [stdStereoCam_originRight_eq, ofLp_smul, Pi.smul_apply, smul_eq_mul, ofLp_add,
      Pi.add_apply, ofLp_smul, Pi.smul_apply, smul_eq_mul, ofLp_sub, Pi.sub_apply] at hc0 hc1 hc2
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hij rfl
    · rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;>
        rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
        simp only [stdWorldObjects_00, stdWorldObjects_01, stdWorldObjects_10, stdWorldObjects_11,
          vec3_apply_zero, vec3_apply_one, vec3_apply_two] at hc0 hc1 hc2 <;> linarith
    · rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;>
        rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
        simp only [stdWorldObjects_00, stdWorldObjects_01, stdWorldObjects_10, stdWorldObjects_11,
          vec3_apply_zero, vec3_apply_one, vec3_apply_two] at hc0 hc1 hc2 <;> linarith
    · exact hij rfl
  have hoff_obj : ∀ i j : Fin 2, i ≠ j →
      0 < hotBalancedObjectCost stdStereoCam.rayDist X Y i j := fun i j hij ↦ by
    rw [hotBalancedObjectCost_def]
    obtain ⟨σ, _, hσ⟩ := exists_perm_otCost_eq stdStereoCam.rayDist (X i) (Y j)
    rw [hσ]
    have hsum : 0 < ∑ r : Fin 2, stdStereoCam.rayDist (X i r) (Y j (σ r)) :=
      Finset.sum_pos (fun r _ ↦ hoff_point i j hij r (σ r)) Finset.univ_nonempty
    positivity
  have heq_obj : hotEqPotObjectCost stdStereoCam.rayDist X Y =
      hotBalancedObjectCost stdStereoCam.rayDist X Y := by
    funext i j; rw [hotEqPotObjectCost_def, hotBalancedObjectCost_def]
    have h1 : (((min 2 2 : ℕ) : ℝ) / ((max 2 2 : ℕ) : ℝ)) = 1 := by norm_num
    rw [h1, eqPotCost_one_eq_otCost]
  have hhot : hotBalancedCost stdStereoCam.rayDist X Y = 0 := by
    rw [hotBalancedCost_def]
    refine le_antisymm ?_ (otCost_nonneg (fun a b ↦ by
      rw [hotBalancedObjectCost_def]
      exact otCost_nonneg (fun u v ↦ stdStereoCam.rayDist_nonneg u v) _ _) id id)
    refine (otCost_le_of_isTransportPlan (hotBalancedObjectCost stdStereoCam.rayDist X Y) id id
      (isTransportPlan_permTransportPlan (Equiv.refl (Fin 2)))).trans_eq ?_
    rw [transportCost_permTransportPlan]; simp [hobj_diag]
  have heq_cost : hotEqPotCost stdStereoCam.rayDist X Y = 0 := by
    rw [hotEqPotCost_def, heq_obj]
    have h1 : (((min 2 2 : ℕ) : ℝ) / ((max 2 2 : ℕ) : ℝ)) = 1 := by norm_num
    rw [h1, eqPotCost_one_eq_otCost, ← hotBalancedCost_def, hhot]
  have hgreedy : naiveGreedyMatch (hotBalancedObjectCost stdStereoCam.rayDist X Y) id id =
      [(0, 0), (1, 1)] := by
    rw [naiveGreedyMatch_def]
    exact naiveGreedyAux_fin2_of_min _
      (by dsimp [Matrix.of_apply]; linarith [hobj_diag 0, hoff_obj 0 1 (by decide)])
      (by dsimp [Matrix.of_apply]; linarith [hobj_diag 0, hoff_obj 1 0 (by decide)])
      (by dsimp [Matrix.of_apply]; linarith [hobj_diag 0, hobj_diag 1])
  have hmismatch : mismatchRate (fun i j : Fin 2 ↦ i = j)
      (naiveGreedyMatch (hotBalancedObjectCost stdStereoCam.rayDist X Y) id id) = 0 := by
    rw [hgreedy, mismatchRate_def, mismatchCount_def]; simp
  have htriang : ∀ i r, stdStereoCam.triangulateMidpoint (X i r) (Y i r) = stdWorldObjects i r :=
    fun i r ↦ stdStereoCam.triangulateMidpoint_project_eq (hvis i r)
      (stdStereoCam_cross3_ne_zero (hvis i r) (hw0 i r))
  have hw2 : (TauCeti.wassersteinEDist 2
      (empiricalPointMeasure W_gt) (empiricalPointMeasure W_rec)).toReal ^ 2 = 0 := by
    have hcloud : W_rec = W_gt := funext fun k ↦ htriang (idx k).1 (idx k).2
    rw [hcloud, ← otCost_sq_dist_eq_wassersteinEDist_sq W_gt W_gt]
    refine le_antisymm ?_ (otCost_nonneg (fun u v ↦ sq_nonneg _) W_gt W_gt)
    refine (otCost_le_of_isTransportPlan _ W_gt W_gt
      (isTransportPlan_permTransportPlan (Equiv.refl (Fin 4)))).trans_eq ?_
    rw [transportCost_permTransportPlan]; simp
  exact ⟨hvis, hdiag, fun i j hij ↦ ⟨hoff_obj i j hij, heq_obj ▸ hoff_obj i j hij⟩, hhot,
    heq_cost, hmismatch, heq_obj ▸ hmismatch, htriang, hw2⟩

/-! ### 3. Non-Vacuity Witnesses for Remarks 2.3 and 2.6 -/

/-- Non-vacuity witness for Remark 2.3 (`depthRegRayDist_eq_zero_of_isProjection`): on
`stdStereoCam` with $\beta = 1$ and depth window $[\gamma_1, \gamma_2] = [1/2, 2]$, the
in-window visible point `w₁ = stdWorldObjects 0 0` satisfies all hypotheses and gives
`depthRegRayDist = 0`, while the out-of-window visible point `w₂ = vec3 1 0 3` has `rayDist = 0`
yet `depthRegRayDist = 1`. -/
theorem depthRegRayDist_witness :
    let w₁ := stdWorldObjects 0 0
    let x₁ := stdStereoCam.projectLeft w₁
    let y₁ := stdStereoCam.projectRight w₁
    let w₂ := vec3 1 0 3
    let x₂ := stdStereoCam.projectLeft w₂
    let y₂ := stdStereoCam.projectRight w₂
    w₁ ∈ stdStereoCam.visibleRegion ∧
    cross3 (stdStereoCam.dirLeft x₁) (stdStereoCam.dirRight y₁) ≠ 0 ∧
    ⟪w₁, e3⟫ ∈ Set.Icc (1 / 2 : ℝ) 2 ∧
    stdStereoCam.depthRegRayDist 1 (1 / 2) 2 x₁ y₁ = 0 ∧
    w₂ ∈ stdStereoCam.visibleRegion ∧
    stdStereoCam.rayDist x₂ y₂ = 0 ∧
    ⟪w₂, e3⟫ ∉ Set.Icc (1 / 2 : ℝ) 2 ∧
    stdStereoCam.depthRegRayDist 1 (1 / 2) 2 x₂ y₂ = 1 := by
  intro w₁ x₁ y₁ w₂ x₂ y₂
  have hvis₁ : w₁ ∈ stdStereoCam.visibleRegion :=
    stdStereoCam_mem_visibleRegion (by simp [w₁]) (by simp [w₁])
  have hproj₁ := stdStereoCam.isProjection_project hvis₁
  have hne₁ : cross3 (stdStereoCam.dirLeft x₁) (stdStereoCam.dirRight y₁) ≠ 0 :=
    stdStereoCam_cross3_ne_zero hvis₁ (by simp [w₁])
  have hdepth₁ : ⟪w₁, e3⟫ ∈ Set.Icc (1 / 2 : ℝ) 2 := by simp [w₁]; norm_num
  have hreg₁ : stdStereoCam.depthRegRayDist 1 (1 / 2) 2 x₁ y₁ = 0 :=
    stdStereoCam.depthRegRayDist_eq_zero_of_isProjection 1 (1 / 2) 2 hvis₁ hproj₁ hne₁ hdepth₁
  have hvis₂ : w₂ ∈ stdStereoCam.visibleRegion :=
    stdStereoCam_mem_visibleRegion (by simp [w₂]) (by simp [w₂]; norm_num)
  have hproj₂ := stdStereoCam.isProjection_project hvis₂
  have hne₂ : cross3 (stdStereoCam.dirLeft x₂) (stdStereoCam.dirRight y₂) ≠ 0 :=
    stdStereoCam_cross3_ne_zero hvis₂ (by simp [w₂])
  have hray₂ : stdStereoCam.rayDist x₂ y₂ = 0 :=
    stdStereoCam.rayDist_eq_zero_of_isProjection hvis₂ hproj₂
  have hdepth₂ : ⟪w₂, e3⟫ ∉ Set.Icc (1 / 2 : ℝ) 2 := by simp [w₂]; norm_num
  obtain ⟨_, _, hwL₂, hwR₂⟩ := (stdStereoCam.isProjection_iff_lines w₂ x₂ y₂ _ _).1 hproj₂
  obtain ⟨hbx₂, hby₂⟩ := stdStereoCam.eq_closestPoints_of_mem_lines x₂ y₂ hne₂
    ((stdStereoCam.mem_lineLeft_iff x₂ w₂).2 ⟨_, hwL₂⟩)
    ((stdStereoCam.mem_lineRight_iff y₂ w₂).2 ⟨_, hwR₂⟩)
  have hmid₂ : (1 / 2 : ℝ) •
      (stdStereoCam.closestPointLeft x₂ y₂ + stdStereoCam.closestPointRight x₂ y₂) = w₂ := by
    rw [← hbx₂, ← hby₂, ← two_smul ℝ w₂, smul_smul]; norm_num
  have hreg₂ : stdStereoCam.depthRegRayDist 1 (1 / 2) 2 x₂ y₂ = 1 := by
    rw [StereoCameraPair.depthRegRayDist_def, hray₂, hmid₂, depthPenalty_def]
    simp only [w₂, inner_e3, vec3_apply_two]
    rw [ite_eq_right_iff.2 (fun h ↦ by linarith), ite_eq_right_iff.2 (fun h ↦ by linarith)]
    norm_num
  exact ⟨hvis₁, hne₁, hdepth₁, hreg₁, hvis₂, hray₂, hdepth₂, hreg₂⟩

/-- Non-vacuity witness for Remark 2.6 (`epipolarRayRight_inter_squareImage_eq`): on `stdStereoCam`
with $t_3 = 1 \neq 0$, the unique right epipole $y_{\mathrm{e}} = (6, 1, 1)^\top$ lies outside
$I_3 = [-3, 3]^2 \times \{1\}$, the projection $y_0 = (3/2, 5/2, 1)^\top$ of `stdWorldObjects 1 0`
belongs to $H_x \cap I_3$, the point $y_2 = (21/2, -1/2, 1)^\top$ lies in
$E_r(x) \setminus H_x$, and $H_x \cap I_3 = E_r(x) \cap I_3$. -/
theorem epipolarRayRight_inter_squareImage_witness :
    let w := stdWorldObjects 1 0
    let x := stdStereoCam.projectLeft w
    let y₀ := stdStereoCam.projectRight w
    let y₂ := ImagePlane.mkXY (21 / 2) (-1 / 2)
    stdStereoCam.trans 2 ≠ 0 ∧
    (∀ ye : ImagePlane, stdStereoCam.IsEpipoleRight ye → ye ∉ squareImage 3) ∧
    y₀ ∈ stdStereoCam.epipolarRayRight x ∩ squareImage 3 ∧
    y₂ ∈ stdStereoCam.epipolarLineRight x ∧
    y₂ ∉ stdStereoCam.epipolarRayRight x ∧
    stdStereoCam.epipolarRayRight x ∩ squareImage 3 =
      stdStereoCam.epipolarLineRight x ∩ squareImage 3 := by
  intro w x y₀ y₂
  have ht2 : stdStereoCam.trans 2 ≠ 0 := by simp
  have hepi_val : stdStereoCam.epipoleRight = ImagePlane.mkXY 6 1 := by
    rw [StereoCameraPair.epipoleRight_def]; apply ImagePlane.ext_xy
    · simp [krStd, mulVec3_apply, Fin.sum_univ_three]; norm_num
    · simp [krStd, mulVec3_apply, Fin.sum_univ_three]
  have hepi_out : stdStereoCam.epipoleRight ∉ squareImage 3 := by
    rw [hepi_val, mem_squareImage_iff]; norm_num
  have hepi : ∀ ye : ImagePlane, stdStereoCam.IsEpipoleRight ye → ye ∉ squareImage 3 :=
    fun ye hye ↦ (stdStereoCam.isEpipoleRight_iff_eq_epipoleRight ht2 ye).1 hye ▸ hepi_out
  have hvis : w ∈ stdStereoCam.visibleRegion :=
    stdStereoCam_mem_visibleRegion (by simp [w]) (by simp [w])
  have hproj := stdStereoCam.isProjection_project hvis
  have hy₀_val : y₀ = ImagePlane.mkXY (3 / 2) (5 / 2) := by
    dsimp [y₀]; rw [StereoCameraPair.projectRight_def]
    apply ImagePlane.ext_xy <;> simp [w, krStd, mulVec3_apply, Fin.sum_univ_three] <;> norm_num
  have hy₀_sq : y₀ ∈ squareImage 3 := by rw [hy₀_val, mem_squareImage_iff]; norm_num
  have hinter : stdStereoCam.epipolarRayRight x ∩ squareImage 3 =
      stdStereoCam.epipolarLineRight x ∩ squareImage 3 :=
    stdStereoCam.epipolarRayRight_inter_squareImage_eq 3 hepi hy₀_sq hproj
  have hy₀_mem : y₀ ∈ stdStereoCam.epipolarRayRight x ∩ squareImage 3 := by
    rw [hinter]
    exact ⟨stdStereoCam.mem_epipolarLineRight_of_isProjectiveRel hproj.toIsProjectiveRel, hy₀_sq⟩
  have hy₂_vec : (y₂ : EuclideanSpace ℝ (Fin 3)) =
      (2 : ℝ) • (stdStereoCam.epipoleRight : EuclideanSpace ℝ (Fin 3)) -
        (y₀ : EuclideanSpace ℝ (Fin 3)) := by
    rw [hepi_val, hy₀_val]; apply euclideanSpace_fin3_ext <;> simp [y₂] <;> norm_num
  have hy₂_epi : y₂ ∈ stdStereoCam.epipolarLineRight x := by
    have he1 : ⟪mulVec3 stdStereoCam.fundamentalMatrix x, stdStereoCam.epipoleRight⟫ = 0 :=
      (stdStereoCam.mem_epipolarLineRight_iff x stdStereoCam.epipoleRight).1
        (stdStereoCam.epipoleRight_mem_epipolarLineRight ht2 x)
    have he0 : ⟪mulVec3 stdStereoCam.fundamentalMatrix x, y₀⟫ = 0 :=
      (stdStereoCam.mem_epipolarLineRight_iff x y₀).1
        (stdStereoCam.mem_epipolarLineRight_of_isProjectiveRel hproj.toIsProjectiveRel)
    rw [StereoCameraPair.mem_epipolarLineRight_iff, hy₂_vec, inner_sub_right, inner_smul_right,
      he1, he0, mul_zero, sub_zero]
  have hy₂_not_ray : y₂ ∉ stdStereoCam.epipolarRayRight x := by
    rw [StereoCameraPair.mem_epipolarRayRight_iff]; rintro ⟨_, hpos⟩
    obtain ⟨hcross, _⟩ := stdStereoCam.epipolar_cross_smul_of_isProjection hproj
    obtain ⟨hlamL, hlamR, _, _⟩ := (stdStereoCam.isProjection_iff w x y₀ _ _).1 hproj
    let u := cross3 stdStereoCam.trans (mulVec3 stdStereoCam.rot (mulVec3 stdStereoCam.kl⁻¹ x))
    have hvy₀ : cross3 stdStereoCam.trans (mulVec3 stdStereoCam.kr⁻¹ y₀) =
        (stdStereoCam.depthLeft w / stdStereoCam.depthRight w) • u := by
      have h := congrArg ((stdStereoCam.depthRight w)⁻¹ • ·) hcross
      rwa [smul_smul, inv_mul_cancel₀ hlamR.ne', one_smul, smul_smul, ← div_eq_inv_mul] at h
    have hvy₂ : cross3 stdStereoCam.trans (mulVec3 stdStereoCam.kr⁻¹ y₂) =
        -cross3 stdStereoCam.trans (mulVec3 stdStereoCam.kr⁻¹ y₀) := by
      rw [hy₂_vec, mulVec3_sub, mulVec3_smul, cross3_sub_right, cross3_smul_right,
        stdStereoCam.cross3_trans_inv_kr_epipoleRight ht2, smul_zero, zero_sub]
    have hneg : ⟪cross3 stdStereoCam.trans (mulVec3 stdStereoCam.kr⁻¹ y₂), u⟫ =
        -(stdStereoCam.depthLeft w / stdStereoCam.depthRight w * ‖u‖ ^ 2) := by
      rw [hvy₂, hvy₀, inner_neg_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    have hle : ⟪cross3 stdStereoCam.trans (mulVec3 stdStereoCam.kr⁻¹ y₂), u⟫ ≤ 0 := by
      rw [hneg]; exact neg_nonpos.2 (mul_nonneg (div_pos hlamL hlamR).le (sq_nonneg _))
    exact not_lt_of_ge hle hpos
  exact ⟨ht2, hepi, hy₀_mem, hy₂_epi, hy₂_not_ray, hinter⟩

/-! ### 4. Geometric Separation and Non-Metric Witnesses -/

/-- Canonical unit-baseline camera pair ($K_l = K_r = I_3, R = I_3, t = (-1, 0, 0)^\top$,
so right optical center is $s_y = (1, 0, 0)^\top$). -/
@[expose] def unitBaselineCam : StereoCameraPair where
  kl := 1
  kr := 1
  rot := 1
  trans := vec3 (-1) 0 0
  kl_spec := isUpperTriangularPosDiag_one
  kr_spec := isUpperTriangularPosDiag_one
  rot_mem_SO3 := (Matrix.specialOrthogonalGroup (Fin 3) ℝ).one_mem
  trans_ne_zero := by intro h; have h0 := congrFun (congrArg ofLp h) 0; simp at h0

@[simp] theorem unitBaselineCam_kl : unitBaselineCam.kl = 1 := rfl
@[simp] theorem unitBaselineCam_kr : unitBaselineCam.kr = 1 := rfl
@[simp] theorem unitBaselineCam_rot : unitBaselineCam.rot = 1 := rfl
@[simp] theorem unitBaselineCam_trans : unitBaselineCam.trans = vec3 (-1) 0 0 := rfl

private theorem unitBaselineCam_norm_trans : ‖unitBaselineCam.trans‖ = 1 := by
  have hnorm : ‖unitBaselineCam.trans‖ ^ 2 = 1 := by rw [norm_sq_fin3_eq]; simp
  exact (sq_eq_one_iff.1 hnorm).resolve_right (by linarith [norm_nonneg unitBaselineCam.trans])

/-- **Geometric separation between epipolar distance and 3D ray distance**:
for $x = (0, 0, 1)^\top$ and $y = (1, 0, 1)^\top$ in `unitBaselineCam`, the back-projected
lines intersect at $w = (0, 0, -1)^\top$ behind both cameras, so $d^{\mathrm{epi}}(x, y) = 0$
and $d(\mathcal{L}_x, \mathcal{L}_y) = 0$, whereas $d^{\mathrm{ray}}(x, y) = \|t\| = 1 > 0$. -/
theorem epipolarDist_eq_zero_and_rayDist_pos_behind_camera :
    let x := ImagePlane.mkXY 0 0
    let y := ImagePlane.mkXY 1 0
    unitBaselineCam.epipolarDist x y = 0 ∧
      unitBaselineCam.lineDist x y = 0 ∧
      unitBaselineCam.rayDist x y = 1 := by
  intro x y
  have hrel : unitBaselineCam.IsProjectiveRel (vec3 0 0 (-1)) x y (-1) (-1) := by
    rw [unitBaselineCam.isProjectiveRel_iff]
    refine ⟨?_, ?_⟩ <;> (apply euclideanSpace_fin3_ext <;> simp [x, y])
  have hepi : unitBaselineCam.epipolarDist x y = 0 :=
    unitBaselineCam.epipolarDist_eq_zero_of_isProjectiveRel hrel
  have hdirL : unitBaselineCam.dirLeft x = vec3 0 0 1 := by
    rw [StereoCameraPair.dirLeft_def]; apply euclideanSpace_fin3_ext <;> simp [x]
  have hdirR : unitBaselineCam.dirRight y = vec3 1 0 1 := by
    rw [StereoCameraPair.dirRight_def]; apply euclideanSpace_fin3_ext <;> simp [y]
  have hcross : cross3 (unitBaselineCam.dirLeft x) (unitBaselineCam.dirRight y) = vec3 0 1 0 := by
    rw [hdirL, hdirR]; apply euclideanSpace_fin3_ext <;> simp [cross3_def]
  have hne : cross3 (unitBaselineCam.dirLeft x) (unitBaselineCam.dirRight y) ≠ 0 := by
    intro h; have h1 := congrFun (congrArg ofLp h) 1; rw [hcross] at h1; simp at h1
  obtain ⟨hwL, hwR⟩ := (unitBaselineCam.isProjectiveRel_iff_lines _ x y (-1) (-1)).1 hrel
  obtain ⟨hbx, hby⟩ := unitBaselineCam.eq_closestPoints_of_mem_lines x y hne
    ((unitBaselineCam.mem_lineLeft_iff x _).2 ⟨-1, hwL⟩)
    ((unitBaselineCam.mem_lineRight_iff y _).2 ⟨-1, hwR⟩)
  have hbx_not_vis : unitBaselineCam.closestPointLeft x y ∉ unitBaselineCam.visibleRegion := by
    intro hvis; have hpos := (unitBaselineCam.mem_visibleRegion_iff _).1 hvis
    rw [← hbx, inner_e3, vec3_apply_two] at hpos; linarith
  have hld : unitBaselineCam.lineDist x y = 0 := by
    rw [← unitBaselineCam.dist_closestPointLeft_closestPointRight x y hne, ← hbx, ← hby, dist_self]
  have hray : unitBaselineCam.rayDist x y = 1 := by
    classical
    rw [StereoCameraPair.rayDist_def, ite_eq_right_iff.2 (fun h ↦ False.elim (hbx_not_vis h.2.1)),
      ite_eq_right_iff.2 (fun h ↦ False.elim (hne h)), unitBaselineCam_norm_trans]
  exact ⟨hepi, hld, hray⟩

/-- Non-zero diagonal of `rayDist` (Section 2.1, lines 546–548):
$d^{\mathrm{ray}}(x, x) = 1 > 0$ for $x = (0, 0, 1)^\top$ in `unitBaselineCam`. -/
theorem rayDist_diag_pos_witness :
    let x := ImagePlane.mkXY 0 0
    unitBaselineCam.rayDist x x = 1 := by
  intro x; classical
  have hdirL : unitBaselineCam.dirLeft x = vec3 0 0 1 := by
    rw [StereoCameraPair.dirLeft_def]; apply euclideanSpace_fin3_ext <;> simp [x]
  have hdirR : unitBaselineCam.dirRight x = vec3 0 0 1 := by
    rw [StereoCameraPair.dirRight_def]; apply euclideanSpace_fin3_ext <;> simp [x]
  have hpar : cross3 (unitBaselineCam.dirLeft x) (unitBaselineCam.dirRight x) = 0 := by
    rw [hdirL, hdirR, cross3_self]
  have hnot : ¬ (cross3 (unitBaselineCam.dirLeft x) (unitBaselineCam.dirRight x) ≠ 0 ∧
      unitBaselineCam.closestPointLeft x x ∈ unitBaselineCam.visibleRegion ∧
      unitBaselineCam.closestPointRight x x ∈ unitBaselineCam.visibleRegion) := fun h ↦ h.1 hpar
  rw [StereoCameraPair.rayDist_def, ite_eq_right_iff.2 (fun h ↦ False.elim (hnot h)),
    ite_eq_left_iff.2 (fun h ↦ False.elim (h hpar))]
  have hct : cross3 (unitBaselineCam.dirLeft x)
      (mulVec3 unitBaselineCam.rotᵀ unitBaselineCam.trans) = vec3 0 (-1) 0 := by
    rw [hdirL]; apply euclideanSpace_fin3_ext <;> simp [cross3_def]
  have hn1 : ‖cross3 (unitBaselineCam.dirLeft x)
      (mulVec3 unitBaselineCam.rotᵀ unitBaselineCam.trans)‖ = 1 := by
    refine (sq_eq_one_iff.1 (by rw [hct, norm_sq_fin3_eq]; simp)).resolve_right ?_
    linarith [norm_nonneg (cross3 (unitBaselineCam.dirLeft x)
      (mulVec3 unitBaselineCam.rotᵀ unitBaselineCam.trans))]
  have hn2 : ‖unitBaselineCam.dirLeft x‖ = 1 := by
    refine (sq_eq_one_iff.1 (by rw [hdirL, norm_sq_fin3_eq]; simp)).resolve_right ?_
    linarith [norm_nonneg (unitBaselineCam.dirLeft x)]
  rw [hn1, hn2, div_one]

/-- Asymmetry of `rayDist` (Section 2.1, lines 546–548):
for $x = (2, 0, 1)^\top$ and $y = (1, 0, 1)^\top$ in `unitBaselineCam`,
$d^{\mathrm{ray}}(x, y) = 0$ whereas $d^{\mathrm{ray}}(y, x) = 1$. -/
theorem rayDist_asymmetric_witness :
    let x := ImagePlane.mkXY 2 0
    let y := ImagePlane.mkXY 1 0
    unitBaselineCam.rayDist x y = 0 ∧ unitBaselineCam.rayDist y x = 1 := by
  intro x y; classical
  have hproj_xy : unitBaselineCam.IsProjection (vec3 2 0 1) x y 1 1 := by
    rw [unitBaselineCam.isProjection_iff]; refine ⟨zero_lt_one, zero_lt_one, ?_, ?_⟩
    · apply euclideanSpace_fin3_ext <;> simp [x]
    · apply euclideanSpace_fin3_ext <;> simp [y]; norm_num
  have hvis_w : vec3 2 0 1 ∈ unitBaselineCam.visibleRegion := by
    rw [unitBaselineCam.mem_visibleRegion_iff]; refine ⟨by simp, ?_⟩
    have h : mulVec3 unitBaselineCam.rot (vec3 2 0 1) + unitBaselineCam.trans = vec3 1 0 1 := by
      apply euclideanSpace_fin3_ext <;> simp; norm_num
    rw [h]; simp
  have hxy : unitBaselineCam.rayDist x y = 0 :=
    unitBaselineCam.rayDist_eq_zero_of_isProjection hvis_w hproj_xy
  have hrel_yx : unitBaselineCam.IsProjectiveRel (vec3 (-1) 0 (-1)) y x (-1) (-1) := by
    rw [unitBaselineCam.isProjectiveRel_iff]; refine ⟨?_, ?_⟩
    · apply euclideanSpace_fin3_ext <;> simp [y]
    · apply euclideanSpace_fin3_ext <;> simp [x]; norm_num
  have hdirL : unitBaselineCam.dirLeft y = vec3 1 0 1 := by
    rw [StereoCameraPair.dirLeft_def]; apply euclideanSpace_fin3_ext <;> simp [y]
  have hdirR : unitBaselineCam.dirRight x = vec3 2 0 1 := by
    rw [StereoCameraPair.dirRight_def]; apply euclideanSpace_fin3_ext <;> simp [x]
  have hcross : cross3 (unitBaselineCam.dirLeft y) (unitBaselineCam.dirRight x) = vec3 0 1 0 := by
    rw [hdirL, hdirR]; apply euclideanSpace_fin3_ext <;> simp [cross3_def]; norm_num
  have hne : cross3 (unitBaselineCam.dirLeft y) (unitBaselineCam.dirRight x) ≠ 0 := by
    intro h; have h1 := congrFun (congrArg ofLp h) 1; rw [hcross] at h1; simp at h1
  obtain ⟨hwL, hwR⟩ := (unitBaselineCam.isProjectiveRel_iff_lines _ y x (-1) (-1)).1 hrel_yx
  obtain ⟨hbx, _⟩ := unitBaselineCam.eq_closestPoints_of_mem_lines y x hne
    ((unitBaselineCam.mem_lineLeft_iff y _).2 ⟨-1, hwL⟩)
    ((unitBaselineCam.mem_lineRight_iff x _).2 ⟨-1, hwR⟩)
  have hbx_not_vis : unitBaselineCam.closestPointLeft y x ∉ unitBaselineCam.visibleRegion := by
    intro hvis; have hpos := (unitBaselineCam.mem_visibleRegion_iff _).1 hvis
    rw [← hbx, inner_e3, vec3_apply_two] at hpos; linarith
  have hyx : unitBaselineCam.rayDist y x = 1 := by
    rw [StereoCameraPair.rayDist_def, ite_eq_right_iff.2 (fun h ↦ False.elim (hbx_not_vis h.2.1)),
      ite_eq_right_iff.2 (fun h ↦ False.elim (hne h)), unitBaselineCam_norm_trans]
  exact ⟨hxy, hyx⟩

/-- Strict suboptimality of naive greedy matching relative to optimal transport (Remark 4.2):
for $C = \bigl(\begin{smallmatrix} 0 & 1 \\ 2 & 10 \end{smallmatrix}\bigr)$,
$\mathrm{OT}_c(X, Y) \le \frac{3}{2} < 5 = \mathrm{GreedyCost}_c(X, Y)$. -/
theorem otCost_lt_naiveGreedyMatchCost_witness :
    let c : Fin 2 → Fin 2 → ℝ := fun i j ↦
      match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => 10
    otCost c id id ≤ 3 / 2 ∧ naiveGreedyMatchCost c id id = 5 := by
  intro c
  have hot : otCost c id id ≤ 3 / 2 := by
    refine (otCost_le_of_isTransportPlan c id id
      (isTransportPlan_permTransportPlan (Equiv.swap (0 : Fin 2) 1))).trans_eq ?_
    rw [transportCost_permTransportPlan]; simp [Fin.sum_univ_two, c]; norm_num
  have hgreedy : naiveGreedyMatchCost c id id = 5 := by
    have hmatch : naiveGreedyMatch c id id = [(0, 0), (1, 1)] := by
      rw [naiveGreedyMatch_def]
      exact naiveGreedyAux_fin2_of_min _ (by simp [c]) (by simp [c]) (by simp [c])
    rw [naiveGreedyMatchCost_def, hmatch]; simp [c]; norm_num
  exact ⟨hot, hgreedy⟩

end Papers.arxiv_2601_12423

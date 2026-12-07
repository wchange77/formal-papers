module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shintaro Shiba, Yoshimitsu Aoki, Guillermo
   Gallego, "A Fast Geometric Regularizer to Mitigate Event Collapse in the Contrast
   Maximization Framework", arXiv:2212.07350 (v1), https://arxiv.org/abs/2212.07350, DOI:
   https://doi.org/10.1002/aisy.202200251. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07350.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Algebra.Lie.Orthogonal.CrossProduct
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal

/-!
# Homographic, Rotational (`SO(3)`), Similarity (`Sim(2)`), and Affine (`Aff(2)`) Warps

This module formalizes the geometric warp derivations and deformation formulas from Section III-C-3
and Appendix A (A.1–A.3) of Shintaro Shiba, Yoshimitsu Aoki, and Guillermo Gallego,
*"A Fast Geometric Regularizer to Mitigate Event Collapse in the Contrast Maximization Framework"*
(`arXiv:2212.07350v1`), together with the coordinate-sign erratum witness for the 3-DOF
trajectory-integral regularizer:

1. **General 8-DOF homographic warps**: trajectory-warp inversion, incremental homography
   composition, and the incremental Jacobian determinant formula.
2. **3-DOF rotational camera motion (`SO(3)`)**: special-orthogonal closure and inverse/transpose
   laws for `rotMatrix`, reduction of the incremental rotational homography to `rotMatrix (dt • ω)`,
   the `(-3)`-power area-element Jacobian determinant, third-row derivative at `dt = 0`,
   instantaneous rate `areaDeformationRate (incrMapRot ω) t x = 3 ω_y x - 3 ω_x y`, trajectory
   integral formula along non-horizon trajectories, origin rate, and pure Z-axis vanishing.
3. **Planar similarity warps (`Sim(2)`)**: 2D special-orthogonal group identities for `rot2D`,
   closure of `IsSim2Matrix` under multiplication and inversion, scaling-only incremental area
   deformation `(β (t + dt) / β t) ^ 2`, and specialization to the 1-DOF axial zoom warp.
4. **Planar affine warps (`Aff(2)`)**: closure of `IsAff2Matrix` under multiplication and
   inversion, incremental area deformation `|(A (t + dt)).det / (A t).det|`, and pure-shear vs.
   shear-coupled determinant witnesses.
5. **Erratum counterexample and joint 3-DOF witness**: exact exponential evaluation along a pure
   Y-axis pitch rotation at `ω = (0, 1/2, 0)` and `x₀ = 0`, establishing the closed-form
   regularizer `-3 * Real.log (Real.cos (1 / 2)) > 0` and proving inequality with the printed
   coordinate-sign variant.

## Source correspondence

From `main.tex` (`arXiv:2212.07350v1`):
* Appendix A (`main.tex:681-708`), Eqs. (18)–(21): `homographicWarp_homographicTraj`,
  `incrHomography_mul`, `incrMapHomography_homographicTraj`, `det_fderiv_incrMapHomography`.
* Section III-C-3 & Appendix A.1 (`main.tex:430-486, 709-740`), Eqs. (11)–(14), (22)–(24):
  `rotMatrix_zero`, `rotMatrix_mem_specialOrthogonalGroup`, `det_rotMatrix`, `rotMatrix_inv`,
  `rotMatrix_transpose`, `incrHomographyRot_eq_rotMatrix`, `incrMapRot_eq_homographyAction`,
  `det_fderiv_incrMapRot`, `hasDerivAt_rotMatrix_transpose_mulVec_stdBasisThree`,
  `areaDeformationRate_rot`, `areaDeformationRate_rot_coords`, `regularizerThreeDOFMap_eq`,
  `areaDeformationRate_rot_origin`, `areaDeformationRate_rot_zAxis`,
  `regularizerThreeDOFMap_zAxis`, `thresholdedMeanRegularizer_zAxis`.
* Appendix A.2 (`main.tex:741-775`), Eqs. (25)–(26) and Remarks (i)–(ii):
  `rot2D_mem_specialOrthogonalGroup`, `det_rot2D`, `rot2D_mul`, `det_sim2Homography`,
  `IsSim2Matrix`, `incrAreaDeformation_sim2`, `homographicTraj_sim2_eq_trajOneDOF`,
  `incrAreaDeformation_sim2_oneDOF_eq`.
* Appendix A.3 (`main.tex:777-803`), Eqs. (27)–(28): `IsAff2Matrix`, `incrAreaDeformation_aff2`,
  `incrAreaDeformation_aff2_simpleShear`, `incrAreaDeformation_aff2_shearCoupled`.
* Coordinate-sign erratum in `\label{eq:regularizer:threeDOF}` (`main.tex:471`):
  `printedRegularizerThreeDOFMap`, `regularizerThreeDOFMap_pitch_witness`,
  `erratum_regularizerThreeDOFMap_ne_printed`.
-/

public section

open EuclideanGeometry PaperLib.EuclideanGeometry MeasureTheory Matrix
open scoped Matrix

namespace Papers.arxiv_2212_07350

/-! ### 1. General 8-DOF Homographic Warps & Incremental Jacobian Determinant -/

section HomographicWarps

/-- Applying the inverse-homography warp at time `t` recovers the initial point `x₀` from the
forward homographic trajectory whenever `H t` is nonsingular and `H t *ᵥ x₀^h` is non-horizon. -/
theorem homographicWarp_homographicTraj {H : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hdet : (H t).det ≠ 0)
    (hw : (H t *ᵥ affineToProj x₀) 2 ≠ 0) :
    homographicWarp H (homographicTraj H x₀ t) t = x₀ := by
  rw [homographicWarp_def, homographicTraj_def]
  exact PaperLib.EuclideanGeometry.homographyAction_inv_mul hdet hw

/-- Right-multiplying the incremental homography `H(t + dt) * (H t)⁻¹` by `H t` recovers
`H (t + dt)` whenever `(H t).det ≠ 0`. -/
theorem incrHomography_mul (H : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t dt : ℝ)
    (hdet : (H t).det ≠ 0) :
    incrHomography H t dt * H t = H (t + dt) := by
  rw [incrHomography_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.mul_one]

/-- The incremental homography map advances the homographic trajectory from time `t` to `t + dt`
whenever `H t` is nonsingular and `(H t *ᵥ affineToProj x₀) 2 ≠ 0`. -/
theorem incrMapHomography_homographicTraj {H : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {t dt : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hdet : (H t).det ≠ 0)
    (hw : (H t *ᵥ affineToProj x₀) 2 ≠ 0) :
    incrMapHomography H t dt (homographicTraj H x₀ t) = homographicTraj H x₀ (t + dt) := by
  rw [incrMapHomography_def, homographicTraj_def, homographicTraj_def,
    ← PaperLib.EuclideanGeometry.homographyAction_mul (incrHomography H t dt) (H t) hw,
    incrHomography_mul H t dt hdet]

private lemma stdBasisThree_dotProduct (v : Fin 3 → ℝ) : stdBasisThree ⬝ᵥ v = v 2 := by
  simp [stdBasisThree_def, dotProduct, Fin.sum_univ_three]

/-- Exact Jacobian determinant of the incremental homography map in terms of the incremental
homography matrix `H_{t, t + dt}`. -/
theorem det_fderiv_incrMapHomography (H : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t dt : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hw : (incrHomography H t dt *ᵥ affineToProj x) 2 ≠ 0) :
    (fderiv ℝ (incrMapHomography H t dt) x).det =
      (incrHomography H t dt).det /
        (stdBasisThree ⬝ᵥ (incrHomography H t dt *ᵥ affineToProj x)) ^ 3 := by
  have hfun : incrMapHomography H t dt = homographyAction (incrHomography H t dt) :=
    funext (incrMapHomography_def H t dt)
  rw [hfun, PaperLib.EuclideanGeometry.det_fderiv_homographyAction _ hw, stdBasisThree_dotProduct]

/-- Incremental area deformation factor of a general time-varying homography warp. -/
theorem incrAreaDeformation_homography (H : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t dt : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hw : (incrHomography H t dt *ᵥ affineToProj x) 2 ≠ 0) :
    incrAreaDeformation (incrMapHomography H) t dt x =
      |(incrHomography H t dt).det /
        (stdBasisThree ⬝ᵥ (incrHomography H t dt *ᵥ affineToProj x)) ^ 3| := by
  rw [incrAreaDeformation_def, det_fderiv_incrMapHomography H t dt hw]

end HomographicWarps

/-! ### 2. 3-DOF Rotational Camera Motion (`SO(3)`) -/

section RotationalWarps

/-- The exponential rotation matrix at the zero vector is the identity. -/
@[simp]
theorem rotMatrix_zero : rotMatrix 0 = 1 := by
  rw [rotMatrix_def, map_zero, NormedSpace.exp_zero]

private lemma rotMatrix_eq_exp_smul (s : ℝ) (ω : Fin 3 → ℝ) :
    rotMatrix (s • ω) = NormedSpace.exp (s • TauCeti.crossProductMatrix ℝ ω) := by
  rw [rotMatrix_def, map_smul]

/-- Every exponential rotation matrix `rotMatrix φ` belongs to `SO(3)`. -/
theorem rotMatrix_mem_specialOrthogonalGroup (φ : Fin 3 → ℝ) :
    rotMatrix φ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [rotMatrix_def]
  exact Matrix.exp_mem_specialOrthogonalGroup_of_mem_so _ (TauCeti.crossProductMatrix_mem_so φ)

/-- Every exponential rotation matrix has unit determinant. -/
@[simp]
theorem det_rotMatrix (φ : Fin 3 → ℝ) : (rotMatrix φ).det = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp (rotMatrix_mem_specialOrthogonalGroup φ)).2

/-- Negating the rotation vector inverts `rotMatrix`. -/
theorem rotMatrix_inv (φ : Fin 3 → ℝ) : (rotMatrix φ)⁻¹ = rotMatrix (-φ) := by
  rw [rotMatrix_def, rotMatrix_def, map_neg, Matrix.exp_neg]

/-- The transpose of `rotMatrix φ` equals `rotMatrix (-φ)`. -/
theorem rotMatrix_transpose (φ : Fin 3 → ℝ) : (rotMatrix φ)ᵀ = rotMatrix (-φ) := by
  rw [rotMatrix_def, rotMatrix_def, ← Matrix.exp_transpose, TauCeti.transpose_crossProductMatrix,
    map_neg]

/-- The incremental homography for constant angular velocity `ω` reduces to `rotMatrix (dt • ω)`. -/
theorem incrHomographyRot_eq_rotMatrix (ω : Fin 3 → ℝ) (t dt : ℝ) :
    incrHomographyRot ω t dt = rotMatrix (dt • ω) := by
  rw [incrHomographyRot_def, incrHomography_def, rotMatrix_inv, ← neg_smul,
    rotMatrix_eq_exp_smul, rotMatrix_eq_exp_smul, rotMatrix_eq_exp_smul]
  have hcomm : Commute ((t + dt) • TauCeti.crossProductMatrix ℝ ω)
      ((-t) • TauCeti.crossProductMatrix ℝ ω) :=
    (Commute.refl (TauCeti.crossProductMatrix ℝ ω)).smul_left _ |>.smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
  ring_nf

/-- The incremental rotational map acts as `homographyAction (rotMatrix (dt • ω))`. -/
theorem incrMapRot_eq_homographyAction (ω : Fin 3 → ℝ) (t dt : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    incrMapRot ω t dt x = homographyAction (rotMatrix (dt • ω)) x := by
  rw [incrMapRot_def, incrMapHomography_def, ← incrHomographyRot_def,
    incrHomographyRot_eq_rotMatrix]

/-- Determinant of the incremental Jacobian for pure 3-DOF rotation in reciprocal-cube form. -/
theorem det_fderiv_incrMapRot_inv (ω : Fin 3 → ℝ) (t dt : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hw : (rotMatrix (dt • ω) *ᵥ affineToProj x) 2 ≠ 0) :
    (fderiv ℝ (incrMapRot ω t dt) x).det =
      1 / ((rotMatrix (dt • ω) *ᵥ affineToProj x) 2) ^ 3 := by
  have hfun : incrMapRot ω t dt = homographyAction (rotMatrix (dt • ω)) :=
    funext (incrMapRot_eq_homographyAction ω t dt)
  rw [hfun, PaperLib.EuclideanGeometry.det_fderiv_homographyAction _ hw, det_rotMatrix]

/-- Determinant of the incremental Jacobian for pure 3-DOF rotation in `zpow` form. -/
theorem det_fderiv_incrMapRot (ω : Fin 3 → ℝ) (t dt : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hw : (rotMatrix (dt • ω) *ᵥ affineToProj x) 2 ≠ 0) :
    (fderiv ℝ (incrMapRot ω t dt) x).det =
      ((rotMatrix (dt • ω) *ᵥ affineToProj x) 2) ^ (-3 : ℤ) := by
  rw [det_fderiv_incrMapRot_inv ω t dt hw, one_div,
    show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, _root_.zpow_neg, zpow_natCast]

/-- Coordinate evaluation of `-ω^ *ᵥ e₃ = (-ω_y, ω_x, 0)`. -/
theorem neg_crossProductMatrix_mulVec_stdBasisThree (ω : Fin 3 → ℝ) :
    -(TauCeti.crossProductMatrix ℝ ω *ᵥ stdBasisThree) = ![-ω 1, ω 0, 0] := by
  ext i
  fin_cases i <;> simp [TauCeti.crossProductMatrix_apply, stdBasisThree_def]

private def matEntryCLM (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
  { toLinearMap := Matrix.entryLinearMap ℝ ℝ i j, cont := continuous_id.matrix_elem i j }

private lemma hasDerivAt_exp_smul_entry (A : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ)
    (i j : Fin 3) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) i j)
      ((NormedSpace.exp (t • A) * A) i j) t :=
  open scoped Matrix.Norms.Operator in
  (matEntryCLM i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const (𝕂 := ℝ) A t)

private lemma hasDerivAt_exp_smul_entry' (A : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ)
    (i j : Fin 3) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) i j)
      ((A * NormedSpace.exp (t • A)) i j) t :=
  open scoped Matrix.Norms.Operator in
  (matEntryCLM i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t)

private lemma hasDerivAt_exp_smul_crossProductMatrix_mulVec (ω v : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • TauCeti.crossProductMatrix ℝ ω) *ᵥ v)
      (ω ⨯₃ (NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ ω) *ᵥ v)) t := by
  rw [hasDerivAt_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  refine (HasDerivAt.fun_sum fun j _ =>
    (hasDerivAt_exp_smul_entry' (TauCeti.crossProductMatrix ℝ ω) t i j).mul_const (v j)).congr_deriv
      ?_
  change ((TauCeti.crossProductMatrix ℝ ω *
      NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ ω)) *ᵥ v) i = _
  rw [← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec]

/-- Derivative at `dt = 0` of the third row `r_3(ω dt) = rotMatrix (dt • ω)ᵀ *ᵥ e₃` entrywise. -/
theorem hasDerivAt_rotMatrix_transpose_mulVec_stdBasisThree (ω : Fin 3 → ℝ) :
    ∀ i : Fin 3,
      HasDerivAt (fun dt : ℝ => ((rotMatrix (dt • ω))ᵀ *ᵥ stdBasisThree) i)
        ((-(TauCeti.crossProductMatrix ℝ ω *ᵥ stdBasisThree)) i) 0 := by
  have hvec :
      HasDerivAt (fun dt : ℝ => (rotMatrix (dt • ω))ᵀ *ᵥ stdBasisThree)
        (-(TauCeti.crossProductMatrix ℝ ω *ᵥ stdBasisThree)) 0 := by
    have hfun : (fun dt : ℝ => (rotMatrix (dt • ω))ᵀ *ᵥ stdBasisThree) =
        fun dt : ℝ =>
          NormedSpace.exp (dt • TauCeti.crossProductMatrix ℝ (-ω)) *ᵥ stdBasisThree := by
      ext dt i
      rw [rotMatrix_transpose, ← smul_neg, rotMatrix_eq_exp_smul]
    rw [hfun]
    refine (hasDerivAt_exp_smul_crossProductMatrix_mulVec (-ω) stdBasisThree 0).congr_deriv ?_
    rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec,
      ← TauCeti.crossProductMatrix_mulVec, map_neg, Matrix.neg_mulVec]
  exact hasDerivAt_pi.mp hvec

private lemma hasDerivAt_rot_third_coord (ω : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun dt : ℝ => (rotMatrix (dt • ω) *ᵥ affineToProj x) 2)
      ((ω ⨯₃ affineToProj x) 2) 0 := by
  have hfun : (fun dt : ℝ => rotMatrix (dt • ω) *ᵥ affineToProj x) =
      fun dt : ℝ =>
        NormedSpace.exp (dt • TauCeti.crossProductMatrix ℝ ω) *ᵥ affineToProj x := by
    ext dt i
    rw [rotMatrix_eq_exp_smul]
  have hv := (hasDerivAt_exp_smul_crossProductMatrix_mulVec ω (affineToProj x) 0).congr_deriv
    (by rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec])
  rw [← hfun] at hv
  exact hasDerivAt_pi.mp hv 2

private lemma continuous_rotMatrix_mulVec (ω : Fin 3 → ℝ) (v : Fin 3 → ℝ) :
    Continuous (fun s : ℝ => rotMatrix (s • ω) *ᵥ v) := by
  have hfun : (fun s : ℝ => rotMatrix (s • ω) *ᵥ v) =
      fun s : ℝ => NormedSpace.exp (s • TauCeti.crossProductMatrix ℝ ω) *ᵥ v := by
    ext s i
    rw [rotMatrix_eq_exp_smul]
  rw [hfun]
  exact continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_exp_smul_crossProductMatrix_mulVec ω v s).continuousAt

/-- Instantaneous rate of change of the differential area element under 3-DOF rotation:
`areaDeformationRate (incrMapRot ω) t x = 3 * (x^h ⬝ᵥ (ω^ *ᵥ e₃))`. -/
theorem areaDeformationRate_rot (ω : Fin 3 → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    areaDeformationRate (incrMapRot ω) t x =
      3 * (affineToProj x ⬝ᵥ (TauCeti.crossProductMatrix ℝ ω *ᵥ stdBasisThree)) := by
  let g : ℝ → ℝ := fun dt => (rotMatrix (dt • ω) *ᵥ affineToProj x) 2
  have hg0 : g 0 = 1 := by
    simp [g, zero_smul, rotMatrix_zero]
  have hg_cont : Continuous g := (continuous_apply 2).comp (continuous_rotMatrix_mulVec ω _)
  have hpos : ∀ᶠ dt in nhds (0 : ℝ), 0 < g dt :=
    hg_cont.continuousAt.eventually (by rw [hg0]; exact lt_mem_nhds one_pos)
  have heq : (fun dt => incrAreaDeformation (incrMapRot ω) t dt x) =ᶠ[nhds (0 : ℝ)]
      fun dt => ((g dt) ^ 3)⁻¹ := by
    filter_upwards [hpos] with dt hdt
    have hne : g dt ≠ 0 := hdt.ne'
    have hfun : incrMapRot ω t dt = homographyAction (rotMatrix (dt • ω)) :=
      funext (incrMapRot_eq_homographyAction ω t dt)
    rw [incrAreaDeformation_def, hfun, PaperLib.EuclideanGeometry.det_fderiv_homographyAction _ hne,
      det_rotMatrix, one_div, abs_of_pos (inv_pos.mpr (pow_pos hdt 3))]
  have hpow := (hasDerivAt_rot_third_coord ω x).pow 3
  have hinv : HasDerivAt (fun dt => (g dt ^ 3)⁻¹)
      (-(3 * (g 0) ^ (3 - 1) * (ω ⨯₃ affineToProj x) 2) / ((g 0) ^ 3) ^ 2) 0 :=
    hpow.inv (by change (g 0) ^ 3 ≠ 0; rw [hg0]; norm_num)
  rw [areaDeformationRate_def, heq.deriv_eq, hinv.deriv, hg0]
  have hdot : affineToProj x ⬝ᵥ (TauCeti.crossProductMatrix ℝ ω *ᵥ stdBasisThree) =
      -((ω ⨯₃ affineToProj x) 2) := by
    simp [TauCeti.crossProductMatrix_apply, stdBasisThree_def, dotProduct, Matrix.mulVec,
      Fin.sum_univ_three, crossProduct]
    ring
  rw [hdot]
  ring

/-- Coordinate form of the instantaneous 3-DOF area-deformation rate:
`areaDeformationRate (incrMapRot ω) t x = 3 * ω_y * x_0 - 3 * ω_x * x_1`. -/
theorem areaDeformationRate_rot_coords (ω : Fin 3 → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    areaDeformationRate (incrMapRot ω) t x = 3 * ω 1 * x 0 - 3 * ω 0 * x 1 := by
  rw [areaDeformationRate_rot]
  simp [TauCeti.crossProductMatrix_apply, stdBasisThree_def, dotProduct, Matrix.mulVec,
    Fin.sum_univ_three]
  ring

/-- At the image center `x = 0`, the instantaneous 3-DOF area-deformation rate vanishes. -/
theorem areaDeformationRate_rot_origin (ω : Fin 3 → ℝ) (t : ℝ) :
    areaDeformationRate (incrMapRot ω) t 0 = 0 := by
  rw [areaDeformationRate_rot_coords]
  simp

private lemma trajRot_apply_coord (ω : Fin 3 → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (i : Fin 2) :
    trajRot ω x₀ t i =
      (rotMatrix (t • ω) *ᵥ affineToProj x₀) i.castSucc /
        (rotMatrix (t • ω) *ᵥ affineToProj x₀) 2 := by
  fin_cases i <;>
    simp [trajRot_def, homographicTraj_def, homographyAction_def, perspProj_def]

private lemma intervalIntegrable_trajRot_coord (ω : Fin 3 → ℝ) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hno_horizon : ∀ t ∈ Set.Icc (0 : ℝ) 1, (rotMatrix (t • ω) *ᵥ affineToProj x₀) 2 ≠ 0)
    (i : Fin 2) :
    IntervalIntegrable (fun t => trajRot ω x₀ t i) volume 0 1 := by
  have hfun : (fun t => trajRot ω x₀ t i) =
      fun t => (rotMatrix (t • ω) *ᵥ affineToProj x₀) i.castSucc /
        (rotMatrix (t • ω) *ᵥ affineToProj x₀) 2 :=
    funext fun t => trajRot_apply_coord ω x₀ t i
  rw [hfun]
  refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
  exact ((continuous_apply i.castSucc).comp (continuous_rotMatrix_mulVec ω _)).continuousOn.div
    ((continuous_apply 2).comp (continuous_rotMatrix_mulVec ω _)).continuousOn hno_horizon

/-- Repaired trajectory-integral formula for the 3-DOF regularizer map along any trajectory
staying off the projective horizon on `[0, 1]`. -/
theorem regularizerThreeDOFMap_eq (ω : Fin 3 → ℝ) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hno_horizon : ∀ t ∈ Set.Icc (0 : ℝ) 1, (rotMatrix (t • ω) *ᵥ affineToProj x₀) 2 ≠ 0) :
    regularizerThreeDOFMap ω x₀ =
      3 * ω 1 * (∫ t in (0 : ℝ)..1, trajRot ω x₀ t 0) -
        3 * ω 0 * (∫ t in (0 : ℝ)..1, trajRot ω x₀ t 1) := by
  have hint0 := intervalIntegrable_trajRot_coord ω hno_horizon 0
  have hint1 := intervalIntegrable_trajRot_coord ω hno_horizon 1
  have hsub : (fun t => areaDeformationRate (incrMapRot ω) t (trajRot ω x₀ t)) =
      fun t => 3 * ω 1 * trajRot ω x₀ t 0 - 3 * ω 0 * trajRot ω x₀ t 1 := by
    ext t
    exact areaDeformationRate_rot_coords ω t (trajRot ω x₀ t)
  rw [regularizerThreeDOFMap_def, trajRegularizer_def, hsub,
    intervalIntegral.integral_sub (hint0.const_mul _) (hint1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Pure rotation about the optical Z-axis has zero instantaneous area-deformation rate. -/
theorem areaDeformationRate_rot_zAxis (ωz t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    areaDeformationRate (incrMapRot ![0, 0, ωz]) t x = 0 := by
  rw [areaDeformationRate_rot_coords]
  simp

/-- Pure rotation about the optical Z-axis has identically zero 3-DOF regularizer map. -/
theorem regularizerThreeDOFMap_zAxis (ωz : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    regularizerThreeDOFMap ![0, 0, ωz] x₀ = 0 := by
  rw [regularizerThreeDOFMap_def, trajRegularizer_def]
  simp [areaDeformationRate_rot_zAxis]

/-- For pure Z-axis rotation and any non-positive threshold `τ ≤ 0`, the thresholded mean 3-DOF
regularizer vanishes identically. -/
theorem thresholdedMeanRegularizer_zAxis {ι : Type*} [Fintype ι]
    (P : ι → EuclideanSpace ℝ (Fin 2)) {τ : ℝ} (hτ : τ ≤ 0) (ωz : ℝ) :
    thresholdedMeanRegularizer P τ (regularizerThreeDOFMap ![0, 0, ωz]) = 0 := by
  rw [thresholdedMeanRegularizer_def]
  simp [regularizerThreeDOFMap_zAxis, max_eq_right hτ]

end RotationalWarps

/-! ### 3. Planar Similarity Transformation `Sim(2)` -/

section Sim2Warps

/-- The 2D rotation matrix at angle `0` is the identity. -/
@[simp]
theorem rot2D_zero : rot2D 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot2D_def]

/-- Determinant of the 2D rotation matrix `rot2D θ` is `1`. -/
@[simp]
theorem det_rot2D (θ : ℝ) : (rot2D θ).det = 1 := by
  rw [rot2D_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val]
  linarith [Real.cos_sq_add_sin_sq θ]

/-- Every 2D rotation matrix `rot2D θ` belongs to `SO(2)`. -/
theorem rot2D_mem_specialOrthogonalGroup (θ : ℝ) :
    rot2D θ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, det_rot2D θ⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot2D_def, Matrix.mul_apply, Fin.sum_univ_two]
  · linarith [Real.cos_sq_add_sin_sq θ]
  · ring
  · ring
  · linarith [Real.cos_sq_add_sin_sq θ]

/-- Multiplicative homomorphism law `rot2D θ₁ * rot2D θ₂ = rot2D (θ₁ + θ₂)`. -/
theorem rot2D_mul (θ₁ θ₂ : ℝ) : rot2D θ₁ * rot2D θ₂ = rot2D (θ₁ + θ₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot2D_def, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;>
    ring

/-- Negating the angle gives the transpose of `rot2D`. -/
theorem rot2D_neg (θ : ℝ) : rot2D (-θ) = (rot2D θ)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot2D_def, Real.cos_neg, Real.sin_neg]

/-- Negating the angle inverts `rot2D`. -/
theorem rot2D_inv (θ : ℝ) : (rot2D θ)⁻¹ = rot2D (-θ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [rot2D_mul, add_neg_cancel, rot2D_zero]

/-- Determinant of the similarity homography matrix `sim2Homography β ωz v t` is `(β t) ^ 2`. -/
@[simp]
theorem det_sim2Homography (β : ℝ → ℝ) (ωz : ℝ) (v : Fin 2 → ℝ) (t : ℝ) :
    (sim2Homography β ωz v t).det = (β t) ^ 2 := by
  rw [sim2Homography_def, PaperLib.EuclideanGeometry.det_affHomographyMatrix, Matrix.det_smul,
    Fintype.card_fin, det_rot2D, mul_one, pow_two]

/-- Predicate characterizing $3 \times 3$ planar similarity homography matrices in `Sim(2)`. -/
def IsSim2Matrix (H : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ (s θ : ℝ) (b : Fin 2 → ℝ), s ≠ 0 ∧ H = affHomographyMatrix (s • rot2D θ) b

theorem isSim2Matrix_def (H : Matrix (Fin 3) (Fin 3) ℝ) :
    IsSim2Matrix H =
      ∃ (s θ : ℝ) (b : Fin 2 → ℝ), s ≠ 0 ∧ H = affHomographyMatrix (s • rot2D θ) b := by rfl

theorem isSim2Matrix_iff {H : Matrix (Fin 3) (Fin 3) ℝ} :
    IsSim2Matrix H ↔
      ∃ (s θ : ℝ) (b : Fin 2 → ℝ), s ≠ 0 ∧ H = affHomographyMatrix (s • rot2D θ) b := by
  rfl

/-- The identity matrix belongs to `Sim(2)`. -/
theorem IsSim2Matrix.one : IsSim2Matrix (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  ⟨1, 0, 0, one_ne_zero, by simp⟩

/-- Planar similarity matrices are closed under matrix multiplication. -/
theorem IsSim2Matrix.mul {H₁ H₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (h₁ : IsSim2Matrix H₁) (h₂ : IsSim2Matrix H₂) :
    IsSim2Matrix (H₁ * H₂) := by
  rcases h₁ with ⟨s₁, θ₁, b₁, hs₁, rfl⟩
  rcases h₂ with ⟨s₂, θ₂, b₂, hs₂, rfl⟩
  refine ⟨s₁ * s₂, θ₁ + θ₂, b₁ + (s₁ • rot2D θ₁) *ᵥ b₂, mul_ne_zero hs₁ hs₂, ?_⟩
  rw [PaperLib.EuclideanGeometry.affHomographyMatrix_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, rot2D_mul]

/-- Planar similarity matrices are closed under matrix inversion. -/
theorem IsSim2Matrix.inv {H : Matrix (Fin 3) (Fin 3) ℝ} (h : IsSim2Matrix H) :
    IsSim2Matrix H⁻¹ := by
  rcases h with ⟨s, θ, b, hs, rfl⟩
  have hdet : (s • rot2D θ).det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin, det_rot2D, mul_one]
    exact pow_ne_zero 2 hs
  have hinv : (s • rot2D θ)⁻¹ = s⁻¹ • rot2D (-θ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs, rot2D_mul,
      add_neg_cancel, rot2D_zero, one_smul]
  refine ⟨s⁻¹, -θ, -((s⁻¹ • rot2D (-θ)) *ᵥ b), inv_ne_zero hs, ?_⟩
  rw [PaperLib.EuclideanGeometry.affHomographyMatrix_inv hdet, hinv]

/-- `sim2Homography β ωz v t` lies in `Sim(2)` whenever `β t ≠ 0`. -/
theorem sim2Homography_isSim2Matrix (β : ℝ → ℝ) (ωz : ℝ) (v : Fin 2 → ℝ) {t : ℝ}
    (hβ : β t ≠ 0) :
    IsSim2Matrix (sim2Homography β ωz v t) :=
  ⟨β t, t * ωz, t • v, hβ, sim2Homography_def β ωz v t⟩

/-- The incremental similarity homography lies in `Sim(2)` when `β t ≠ 0` and `β (t + dt) ≠ 0`. -/
theorem incrHomography_sim2_isSim2Matrix (β : ℝ → ℝ) (ωz : ℝ) (v : Fin 2 → ℝ) {t dt : ℝ}
    (ht : β t ≠ 0) (htd : β (t + dt) ≠ 0) :
    IsSim2Matrix (incrHomography (sim2Homography β ωz v) t dt) := by
  rw [incrHomography_def]
  exact (sim2Homography_isSim2Matrix β ωz v htd).mul
    (sim2Homography_isSim2Matrix β ωz v ht).inv

private lemma incrHomography_sim2_eq_aff (β : ℝ → ℝ) (ωz : ℝ) (v : Fin 2 → ℝ) {t : ℝ}
    (hβ : β t ≠ 0) (dt : ℝ) :
    let A₁ := β (t + dt) • rot2D ((t + dt) * ωz)
    let A₀ := β t • rot2D (t * ωz)
    incrHomography (sim2Homography β ωz v) t dt =
      affHomographyMatrix (A₁ * A₀⁻¹) ((t + dt) • v + A₁ *ᵥ (-(A₀⁻¹ *ᵥ (t • v)))) := by
  intro A₁ A₀
  have hdet : A₀.det ≠ 0 := by
    simp only [A₀, Matrix.det_smul, Fintype.card_fin, det_rot2D, mul_one]
    exact pow_ne_zero 2 hβ
  rw [incrHomography_def, sim2Homography_def, sim2Homography_def,
    PaperLib.EuclideanGeometry.affHomographyMatrix_inv hdet,
    PaperLib.EuclideanGeometry.affHomographyMatrix_mul]

/-- The bottom row of `incrHomography (sim2Homography β ωz v) t dt` is `(0, 0, 1)` whenever
`β t ≠ 0`. -/
theorem incrHomography_sim2_row_two {β : ℝ → ℝ} (ωz : ℝ) (v : Fin 2 → ℝ) {t : ℝ}
    (hβ : β t ≠ 0) (dt : ℝ) :
    (incrHomography (sim2Homography β ωz v) t dt) 2 = ![0, 0, 1] := by
  rw [incrHomography_sim2_eq_aff β ωz v hβ dt,
    PaperLib.EuclideanGeometry.affHomographyMatrix_row_two]

/-- Incremental area deformation factor for a planar similarity warp `Sim(2)`:
depends solely on `(β (t + dt) / β t) ^ 2` and is independent of `ωz`, `v`, and `x`. -/
theorem incrAreaDeformation_sim2 {β : ℝ → ℝ} (ωz : ℝ) (v : Fin 2 → ℝ) {t : ℝ}
    (hβ : β t ≠ 0) (dt : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    incrAreaDeformation (incrMapHomography (sim2Homography β ωz v)) t dt x =
      (β (t + dt) / β t) ^ 2 := by
  have hfun : incrMapHomography (sim2Homography β ωz v) t dt =
      homographyAction (incrHomography (sim2Homography β ωz v) t dt) :=
    funext (incrMapHomography_def (sim2Homography β ωz v) t dt)
  rw [incrAreaDeformation_def, hfun, incrHomography_sim2_eq_aff β ωz v hβ dt,
    PaperLib.EuclideanGeometry.det_fderiv_homographyAction_affHomographyMatrix]
  have hdet₀ : (β t • rot2D (t * ωz)).det = (β t) ^ 2 := by
    rw [Matrix.det_smul, Fintype.card_fin, det_rot2D, mul_one, pow_two]
  have hdet₁ : (β (t + dt) • rot2D ((t + dt) * ωz)).det = (β (t + dt)) ^ 2 := by
    rw [Matrix.det_smul, Fintype.card_fin, det_rot2D, mul_one, pow_two]
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, hdet₀, hdet₁,
    ← div_eq_mul_inv, ← div_pow, abs_of_nonneg (sq_nonneg _)]

/-- Specialization of the `Sim(2)` homographic trajectory with `ωz = 0`, `v = 0`, and
`β(t) = (1 - t * hz)⁻¹` recovers `trajOneDOF`. -/
theorem homographicTraj_sim2_eq_trajOneDOF (hz : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    homographicTraj (sim2Homography (fun s => (1 - s * hz)⁻¹) 0 0) x₀ t =
      trajOneDOF hz x₀ t := by
  rw [homographicTraj_def, sim2Homography_def, mul_zero, rot2D_zero, smul_zero,
    PaperLib.EuclideanGeometry.homographyAction_affHomographyMatrix, trajOneDOF_def]
  ext i
  simp [Matrix.smul_mulVec]

/-- Specialization of the `Sim(2)` incremental map to `ωz = 0`, `v = 0`, `β(t) = (1 - t * hz)⁻¹`
recovers `incrMapOneDOF hz t dt`. -/
theorem incrMapHomography_sim2_oneDOF_eq {hz t : ℝ} (ht : 1 - t * hz ≠ 0) (dt : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    incrMapHomography (sim2Homography (fun s => (1 - s * hz)⁻¹) 0 0) t dt x =
      incrMapOneDOF hz t dt x := by
  have hβ : (1 - t * hz)⁻¹ ≠ 0 := inv_ne_zero ht
  rw [incrMapHomography_def,
    incrHomography_sim2_eq_aff (fun s => (1 - s * hz)⁻¹) 0 0 hβ dt]
  have hmat : ((1 - (t + dt) * hz)⁻¹ • rot2D ((t + dt) * 0)) *
      ((1 - t * hz)⁻¹ • rot2D (t * 0))⁻¹ =
      ((1 - t * hz) / (1 - (t + dt) * hz)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hinv : ((1 - t * hz)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
        (1 - t * hz) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ht, Matrix.mul_one,
        one_smul]
    rw [mul_zero, mul_zero, rot2D_zero, hinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_one, mul_comm, ← div_eq_mul_inv]
  rw [hmat]
  simp only [smul_zero, Matrix.mulVec_zero, neg_zero, add_zero]
  rw [PaperLib.EuclideanGeometry.homographyAction_affHomographyMatrix, incrMapOneDOF_def]
  ext i
  simp [Matrix.smul_mulVec]

/-- Specialization of the `Sim(2)` area-deformation formula recovers the 1-DOF zoom area
deformation `((1 - t * hz) / (1 - (t + dt) * hz)) ^ 2`. -/
theorem incrAreaDeformation_sim2_oneDOF_eq {hz t dt : ℝ} (ht : 1 - t * hz ≠ 0)
    (htd : 1 - (t + dt) * hz ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    incrAreaDeformation
        (incrMapHomography (sim2Homography (fun s => (1 - s * hz)⁻¹) 0 0)) t dt x =
      ((1 - t * hz) / (1 - (t + dt) * hz)) ^ 2 := by
  rw [incrAreaDeformation_sim2 (β := fun s => (1 - s * hz)⁻¹) 0 0 (inv_ne_zero ht) dt x]
  congr 1
  field_simp [ht, htd]

end Sim2Warps

/-! ### 4. Planar Affine Transformation `Aff(2)` -/

section Aff2Warps

/-- Predicate characterizing $3 \times 3$ invertible planar affine homography matrices in
`Aff(2)`. -/
def IsAff2Matrix (H : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ), A.det ≠ 0 ∧ H = affHomographyMatrix A b

theorem isAff2Matrix_def (H : Matrix (Fin 3) (Fin 3) ℝ) :
    IsAff2Matrix H =
      ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ), A.det ≠ 0 ∧ H = affHomographyMatrix A b :=
  by rfl

theorem isAff2Matrix_iff {H : Matrix (Fin 3) (Fin 3) ℝ} :
    IsAff2Matrix H ↔
      ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ), A.det ≠ 0 ∧ H = affHomographyMatrix A b :=
  by rfl

/-- The identity matrix belongs to `Aff(2)`. -/
theorem IsAff2Matrix.one : IsAff2Matrix (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  ⟨1, 0, by simp, by simp⟩

/-- Invertible planar affine matrices are closed under matrix multiplication. -/
theorem IsAff2Matrix.mul {H₁ H₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (h₁ : IsAff2Matrix H₁) (h₂ : IsAff2Matrix H₂) :
    IsAff2Matrix (H₁ * H₂) := by
  rcases h₁ with ⟨A₁, b₁, hA₁, rfl⟩
  rcases h₂ with ⟨A₂, b₂, hA₂, rfl⟩
  refine ⟨A₁ * A₂, b₁ + A₁ *ᵥ b₂, ?_,
    PaperLib.EuclideanGeometry.affHomographyMatrix_mul A₁ A₂ b₁ b₂⟩
  rw [Matrix.det_mul]
  exact mul_ne_zero hA₁ hA₂

/-- Invertible planar affine matrices are closed under matrix inversion. -/
theorem IsAff2Matrix.inv {H : Matrix (Fin 3) (Fin 3) ℝ} (h : IsAff2Matrix H) :
    IsAff2Matrix H⁻¹ := by
  rcases h with ⟨A, b, hA, rfl⟩
  refine ⟨A⁻¹, -(A⁻¹ *ᵥ b), ?_, PaperLib.EuclideanGeometry.affHomographyMatrix_inv hA b⟩
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  exact inv_ne_zero hA

/-- `aff2Homography A b t` lies in `Aff(2)` whenever `(A t).det ≠ 0`. -/
theorem aff2Homography_isAff2Matrix (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ)
    {t : ℝ} (hA : (A t).det ≠ 0) :
    IsAff2Matrix (aff2Homography A b t) :=
  ⟨A t, t • b, hA, aff2Homography_def A b t⟩

/-- The incremental affine homography lies in `Aff(2)` whenever both `A t` and `A (t + dt)` are
nonsingular. -/
theorem incrHomography_aff2_isAff2Matrix (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ)
    {t dt : ℝ} (ht : (A t).det ≠ 0) (htd : (A (t + dt)).det ≠ 0) :
    IsAff2Matrix (incrHomography (aff2Homography A b) t dt) := by
  rw [incrHomography_def]
  exact (aff2Homography_isAff2Matrix A b htd).mul (aff2Homography_isAff2Matrix A b ht).inv

private lemma incrHomography_aff2_eq_aff (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ)
    {t : ℝ} (hA : (A t).det ≠ 0) (dt : ℝ) :
    incrHomography (aff2Homography A b) t dt =
      affHomographyMatrix (A (t + dt) * (A t)⁻¹)
        ((t + dt) • b + A (t + dt) *ᵥ (-((A t)⁻¹ *ᵥ (t • b)))) := by
  rw [incrHomography_def, aff2Homography_def, aff2Homography_def,
    PaperLib.EuclideanGeometry.affHomographyMatrix_inv hA,
    PaperLib.EuclideanGeometry.affHomographyMatrix_mul]

/-- The bottom row of `incrHomography (aff2Homography A b) t dt` is `(0, 0, 1)` whenever
`(A t).det ≠ 0`. -/
theorem incrHomography_aff2_row_two {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (b : Fin 2 → ℝ) {t : ℝ}
    (hA : (A t).det ≠ 0) (dt : ℝ) :
    (incrHomography (aff2Homography A b) t dt) 2 = ![0, 0, 1] := by
  rw [incrHomography_aff2_eq_aff A b hA dt, PaperLib.EuclideanGeometry.affHomographyMatrix_row_two]

/-- Incremental area deformation factor for a planar affine warp `Aff(2)`:
equals `|(A (t + dt)).det / (A t).det|`. -/
theorem incrAreaDeformation_aff2 {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (b : Fin 2 → ℝ) {t : ℝ}
    (hA : (A t).det ≠ 0) (dt : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    incrAreaDeformation (incrMapHomography (aff2Homography A b)) t dt x =
      |(A (t + dt)).det / (A t).det| := by
  have hfun : incrMapHomography (aff2Homography A b) t dt =
      homographyAction (incrHomography (aff2Homography A b) t dt) :=
    funext (incrMapHomography_def (aff2Homography A b) t dt)
  rw [incrAreaDeformation_def, hfun, incrHomography_aff2_eq_aff A b hA dt,
    PaperLib.EuclideanGeometry.det_fderiv_homographyAction_affHomographyMatrix, Matrix.det_mul,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv, div_eq_mul_inv]

/-- Pure simple shear `t ↦ !![1, t; 0, 1]` preserves area identically across all increments. -/
theorem incrAreaDeformation_aff2_simpleShear (b : Fin 2 → ℝ) (t dt : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    incrAreaDeformation (incrMapHomography (aff2Homography (fun s => !![1, s; 0, 1]) b))
      t dt x = 1 := by
  have hdet : ∀ s : ℝ, (!![1, s; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := fun s => by
    rw [Matrix.det_fin_two]
    norm_num
  rw [incrAreaDeformation_aff2 b (by rw [hdet t]; exact one_ne_zero) dt x, hdet, hdet, div_one,
    abs_one]

/-- Time-varying shear-coupled affine family `t ↦ !![1, t; -t, 1]` with constant unit diagonal
entries exhibits genuine nontrivial area deformation `(1 + (t + dt) ^ 2) / (1 + t ^ 2)` driven
by the off-diagonal shear entries. -/
theorem incrAreaDeformation_aff2_shearCoupled (b : Fin 2 → ℝ) (t dt : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    incrAreaDeformation (incrMapHomography (aff2Homography (fun s => !![1, s; -s, 1]) b))
        t dt x =
      (1 + (t + dt) ^ 2) / (1 + t ^ 2) ∧
    incrAreaDeformation (incrMapHomography (aff2Homography (fun s => !![1, s; -s, 1]) b))
        0 1 x = 2 := by
  have hdet : ∀ s : ℝ, (!![1, s; -s, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 + s ^ 2 := fun s => by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hne : ∀ s : ℝ, (!![1, s; -s, 1] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := fun s => by
    rw [hdet s]
    positivity
  have hgen : incrAreaDeformation
      (incrMapHomography (aff2Homography (fun s => !![1, s; -s, 1]) b)) t dt x =
      (1 + (t + dt) ^ 2) / (1 + t ^ 2) := by
    have h := incrAreaDeformation_aff2 (A := fun s => !![1, s; -s, 1]) b (hne t) dt x
    rw [hdet, hdet, abs_of_pos (div_pos (by positivity) (by positivity))] at h
    exact h
  refine ⟨hgen, ?_⟩
  have h01 := incrAreaDeformation_aff2 (A := fun s => !![1, s; -s, 1]) b (hne 0) 1 x
  rw [hdet, hdet, abs_of_pos (div_pos (by positivity) (by positivity))] at h01
  norm_num at h01
  exact h01

end Aff2Warps

/-! ### 5. Coordinate-Sign Erratum & Joint 3-DOF Witness -/

section ThreeDOFErratumAndWitness

/-- The printed coordinate-sign variant of the 3-DOF trajectory regularizer map with swapped
signs on the `ω_x` and `ω_y` absement integrals. -/
noncomputable def printedRegularizerThreeDOFMap (ω : Fin 3 → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  3 * ω 0 * (∫ t in (0 : ℝ)..1, trajRot ω x₀ t 1) -
    3 * ω 1 * (∫ t in (0 : ℝ)..1, trajRot ω x₀ t 0)

theorem printedRegularizerThreeDOFMap_def (ω : Fin 3 → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    printedRegularizerThreeDOFMap ω x₀ =
      3 * ω 0 * (∫ t in (0 : ℝ)..1, trajRot ω x₀ t 1) -
        3 * ω 1 * (∫ t in (0 : ℝ)..1, trajRot ω x₀ t 0) := by rfl

private lemma exp_pitch_mulVec_e3 (θ : ℝ) :
    NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ ![0, 1, 0]) *ᵥ ![0, 0, 1] =
      ![Real.sin θ, 0, Real.cos θ] := by
  let N : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ ![0, 1, 0]
  let γ : ℝ → Fin 3 → ℝ := fun s => ![Real.sin s, 0, Real.cos s]
  let γ' : ℝ → Fin 3 → ℝ := fun s => ![Real.cos s, 0, -Real.sin s]
  let u : ℝ → Fin 3 → ℝ := fun s => NormedSpace.exp ((-s) • N) *ᵥ γ s
  have hγ : ∀ s j, HasDerivAt (fun r => γ r j) (γ' s j) s := fun s j => by
    fin_cases j
    · simpa [γ, γ'] using Real.hasDerivAt_sin s
    · simpa [γ, γ'] using hasDerivAt_const s (0 : ℝ)
    · simpa [γ, γ'] using Real.hasDerivAt_cos s
  have hNγ : ∀ s, -(N *ᵥ γ s) + γ' s = 0 := fun s => by
    ext j
    fin_cases j <;> simp [N, γ, γ', TauCeti.crossProductMatrix_apply]
  have hu_deriv : ∀ s : ℝ, ∀ i : Fin 3, HasDerivAt (fun r => u r i) 0 s := fun s i => by
    have hE : ∀ j : Fin 3, HasDerivAt (fun r => NormedSpace.exp ((-r) • N) i j)
        (-((NormedSpace.exp ((-s) • N) * N) i j)) s := fun j => by
      have hneg : HasDerivAt (fun r : ℝ => -r) (-1) s := hasDerivAt_neg' s
      have hc := (hasDerivAt_exp_smul_entry N (-s) i j).comp s hneg
      refine hc.congr_deriv ?_
      simp
    have hsum : (fun r => u r i) =
        fun r => ∑ j : Fin 3, NormedSpace.exp ((-r) • N) i j * γ r j := rfl
    rw [hsum]
    refine (HasDerivAt.fun_sum fun j _ => (hE j).mul (hγ s j)).congr_deriv ?_
    have hzero : (NormedSpace.exp ((-s) • N) *ᵥ (-(N *ᵥ γ s) + γ' s)) i = 0 := by
      rw [hNγ s, Matrix.mulVec_zero, Pi.zero_apply]
    rw [← hzero, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    simp only [Pi.add_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, neg_mul]
  have hu_eq : u θ = ![0, 0, 1] := by
    ext i
    have hconst := isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
      (fun s _ => (hu_deriv s i).differentiableAt.differentiableWithinAt)
      (fun s _ => (hu_deriv s i).deriv) (Set.mem_univ θ) (Set.mem_univ (0 : ℝ))
    simpa [u, γ] using hconst
  have hmul_id : NormedSpace.exp (θ • N) * NormedSpace.exp ((-θ) • N) = 1 := by
    have hcomm : Commute (θ • N) ((-θ) • N) := (Commute.refl N).smul_left _ |>.smul_right _
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero]
  calc
    NormedSpace.exp (θ • N) *ᵥ ![0, 0, 1]
        = NormedSpace.exp (θ • N) *ᵥ u θ := by rw [hu_eq]
    _ = (NormedSpace.exp (θ • N) * NormedSpace.exp ((-θ) • N)) *ᵥ γ θ := by
          simp only [u, Matrix.mulVec_mulVec]
    _ = γ θ := by rw [hmul_id, Matrix.one_mulVec]

/-- Exact evaluation of pure Y-axis pitch rotation `ω = ![0, 1 / 2, 0]` acting on the origin
`affineToProj 0 = ![0, 0, 1]`. -/
theorem rotMatrix_pitch_mulVec_zero (t : ℝ) :
    rotMatrix (t • (![0, 1 / 2, 0] : Fin 3 → ℝ)) *ᵥ affineToProj 0 =
      ![Real.sin (t / 2), 0, Real.cos (t / 2)] := by
  have hsmul : t • (![0, 1 / 2, 0] : Fin 3 → ℝ) = (t / 2) • ![0, 1, 0] := by
    ext i
    fin_cases i <;> simp [div_eq_mul_inv]
  have h0 : affineToProj (0 : EuclideanSpace ℝ (Fin 2)) = ![0, 0, 1] := by
    ext i
    fin_cases i <;> simp
  rw [hsmul, rotMatrix_eq_exp_smul, h0]
  exact exp_pitch_mulVec_e3 (t / 2)

private lemma cos_half_pos_on_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < Real.cos (t / 2) := by
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · have hpi := Real.pi_pos
    linarith [ht.1]
  · linarith [ht.2, Real.two_le_pi]

/-- Horizontal coordinate of the pure Y-axis pitch trajectory from `x₀ = 0`. -/
theorem trajRot_pitch_zero_coord0 (t : ℝ) :
    trajRot ![0, 1 / 2, 0] 0 t 0 = Real.sin (t / 2) / Real.cos (t / 2) := by
  rw [trajRot_apply_coord, rotMatrix_pitch_mulVec_zero]
  simp

/-- Vertical coordinate of the pure Y-axis pitch trajectory from `x₀ = 0` vanishes identically. -/
theorem trajRot_pitch_zero_coord1 (t : ℝ) :
    trajRot ![0, 1 / 2, 0] 0 t 1 = 0 := by
  rw [trajRot_apply_coord, rotMatrix_pitch_mulVec_zero]
  simp

private lemma integral_tan_half_eq :
    ∫ t in (0 : ℝ)..1, Real.sin (t / 2) / Real.cos (t / 2) = -2 * Real.log (Real.cos (1 / 2)) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => -2 * Real.log (Real.cos (s / 2)))
        (Real.sin (t / 2) / Real.cos (t / 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have hcos : 0 < Real.cos (t / 2) := cos_half_pos_on_Icc ht
    have hlin : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t :=
      (hasDerivAt_id t).div_const 2
    have hlog := (hlin.cos).log hcos.ne'
    refine (hlog.const_mul (-2)).congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun t => Real.sin (t / 2) / Real.cos (t / 2)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    exact (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousOn.div
      (Real.continuous_cos.comp (continuous_id.div_const 2)).continuousOn
      (fun t ht => (cos_half_pos_on_Icc ht).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

private lemma log_cos_half_neg : Real.log (Real.cos (1 / 2)) < 0 := by
  have hpos : 0 < Real.cos (1 / 2) := cos_half_pos_on_Icc ⟨by norm_num, by norm_num⟩
  have hlt1 : Real.cos (1 / 2) < 1 := by
    have hpi := Real.two_le_pi
    have hlt := Real.strictAntiOn_cos (⟨by norm_num, by linarith⟩ : (0 : ℝ) ∈ Set.Icc 0 Real.pi)
      (⟨by norm_num, by linarith⟩ : (1 / 2 : ℝ) ∈ Set.Icc 0 Real.pi) (by norm_num)
    simpa using hlt
  exact Real.log_neg hpos hlt1

/-- Joint intended-domain witness for `regularizerThreeDOFMap_eq`: pure Y-axis pitch rotation
`ω = ![0, 1 / 2, 0]` from `x₀ = 0` remains off the projective horizon on `[0, 1]` and evaluates to
the closed form `-3 * Real.log (Real.cos (1 / 2)) > 0`. -/
theorem regularizerThreeDOFMap_pitch_witness :
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      (rotMatrix (t • (![0, 1 / 2, 0] : Fin 3 → ℝ)) *ᵥ affineToProj 0) 2 ≠ 0) ∧
    regularizerThreeDOFMap ![0, 1 / 2, 0] 0 = -3 * Real.log (Real.cos (1 / 2)) ∧
    0 < regularizerThreeDOFMap ![0, 1 / 2, 0] 0 := by
  have hno : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (rotMatrix (t • (![0, 1 / 2, 0] : Fin 3 → ℝ)) *ᵥ affineToProj 0) 2 ≠ 0 := by
    intro t ht
    rw [rotMatrix_pitch_mulVec_zero]
    exact (cos_half_pos_on_Icc ht).ne'
  have hval : regularizerThreeDOFMap ![0, 1 / 2, 0] 0 = -3 * Real.log (Real.cos (1 / 2)) := by
    rw [regularizerThreeDOFMap_eq ![0, 1 / 2, 0] hno]
    simp_rw [trajRot_pitch_zero_coord0, trajRot_pitch_zero_coord1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, sub_zero,
      integral_tan_half_eq]
    ring
  refine ⟨hno, hval, ?_⟩
  rw [hval]
  linarith [log_cos_half_neg]

/-- Genuine-carrier counterexample showing that the printed formula
`printedRegularizerThreeDOFMap` differs strictly from `regularizerThreeDOFMap` at
`ω = ![0, 1 / 2, 0]` and `x₀ = 0`: the exact regularizer is strictly positive while the printed
expression is strictly negative. -/
theorem erratum_regularizerThreeDOFMap_ne_printed :
    0 < regularizerThreeDOFMap ![0, 1 / 2, 0] 0 ∧
    printedRegularizerThreeDOFMap ![0, 1 / 2, 0] 0 < 0 ∧
    regularizerThreeDOFMap ![0, 1 / 2, 0] 0 ≠
      printedRegularizerThreeDOFMap ![0, 1 / 2, 0] 0 := by
  have hwit := regularizerThreeDOFMap_pitch_witness
  have hprinted : printedRegularizerThreeDOFMap ![0, 1 / 2, 0] 0 =
      3 * Real.log (Real.cos (1 / 2)) := by
    rw [printedRegularizerThreeDOFMap_def]
    simp_rw [trajRot_pitch_zero_coord0, trajRot_pitch_zero_coord1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
      intervalIntegral.integral_zero, zero_sub, integral_tan_half_eq]
    ring
  have hneg : printedRegularizerThreeDOFMap ![0, 1 / 2, 0] 0 < 0 := by
    rw [hprinted]
    linarith [log_cos_half_neg]
  exact ⟨hwit.2.2, hneg, ne_of_gt (lt_trans hneg hwit.2.2)⟩

end ThreeDOFErratumAndWitness

end Papers.arxiv_2212_07350

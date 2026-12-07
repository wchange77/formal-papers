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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_2212_07350.LowDofWarps

/-!
# Time-to-Contact, Pinhole Feature Sensitivity, and Errata Witnesses (`arXiv:2212.07350v1`)

This module formalizes Section IV-F (*Application: Time-to-contact*, Eqs. (15)–(17)) of
Shintaro Shiba, Yoshimitsu Aoki, and Guillermo Gallego, *"A Fast Geometric Regularizer to Mitigate
Event Collapse in the Contrast Maximization Framework"* (`arXiv:2212.07350v1`), together with
genuine-carrier counterexamples for the compiled source discrepancies in Section IV-F and a joint
non-degenerate intended-domain witness, all proved under standard Lean axioms.

## Main declarations

* First-principles pinhole feature sensitivity derivation:
  `Papers.arxiv_2212_07350.apparentVelocity_zero`,
  `Papers.arxiv_2212_07350.apparentVelocity_one`,
  `Papers.arxiv_2212_07350.printedApparentVelocity_zero`,
  `Papers.arxiv_2212_07350.printedApparentVelocity_one`,
  `Papers.arxiv_2212_07350.perspProj_of_scaled`,
  `Papers.arxiv_2212_07350.hasDerivAt_perspProj_rigidMotion`,
  `Papers.arxiv_2212_07350.deriv_perspProj_rigidMotion`.
* Time-to-contact specialization and depth/speed recovery:
  `Papers.arxiv_2212_07350.printedApparentVelocity_eq_of_omega_z_zero`,
  `Papers.arxiv_2212_07350.apparentVelocity_axial`,
  `Papers.arxiv_2212_07350.printedApparentVelocity_axial`,
  `Papers.arxiv_2212_07350.flowWarp_apparentVelocity_axial`,
  `Papers.arxiv_2212_07350.flowWarp_printedApparentVelocity_axial`,
  `Papers.arxiv_2212_07350.ttcParam_inv_eq_timeToContact`,
  `Papers.arxiv_2212_07350.depth_eq_mul_timeToContact`,
  `Papers.arxiv_2212_07350.speed_eq_div_timeToContact`,
  `Papers.arxiv_2212_07350.ttcParam_pos_and_timeToContact_pos`.
* Genuine-carrier discrepancy witnesses for Section IV-F:
  `Papers.arxiv_2212_07350.rotMatrix_neg_z_mulVec_witness`,
  `Papers.arxiv_2212_07350.perspProj_rotMatrix_neg_z_witness`,
  `Papers.arxiv_2212_07350.erratum_featureSensitivity_z_roll_witness`,
  `Papers.arxiv_2212_07350.erratum_flowWarp_axial_ne_scalar_time`,
  `Papers.arxiv_2212_07350.erratum_flowWarp_axial_at_zero_ne`.
* Concrete non-degenerate intended-domain witness:
  `Papers.arxiv_2212_07350.twoEventStream`,
  `Papers.arxiv_2212_07350.twoEventStream_def`,
  `Papers.arxiv_2212_07350.twoEventStream_zero`,
  `Papers.arxiv_2212_07350.twoEventStream_one`,
  `Papers.arxiv_2212_07350.iwe_oneDOF_pos`,
  `Papers.arxiv_2212_07350.intendedDomain_ttc_witness`.

## Source correspondence

From `main.tex` (`arXiv:2212.07350v1`, `main.tex:599-647`):
* `\label{sec:ttc}`, `\label{eq:featureSensitivity}` (`main.tex:599-620`):
  `apparentVelocity_zero`, `apparentVelocity_one`, `hasDerivAt_perspProj_rigidMotion`,
  `deriv_perspProj_rigidMotion`.
* `\label{eq:warp:flowhz}`, `\label{eq:ttc}` (`main.tex:621-647`):
  `printedApparentVelocity_eq_of_omega_z_zero`, `apparentVelocity_axial`,
  `flowWarp_apparentVelocity_axial`, `ttcParam_inv_eq_timeToContact`,
  `depth_eq_mul_timeToContact`, `speed_eq_div_timeToContact`.

## Formalization Notes

* Eq. (15) (`main.tex:612`): the `(2, 6)` entry of the printed feature sensitivity matrix is
  `+x` rather than `-x`, causing the printed flow to disagree with the true Z-axis roll velocity
  `apparentVelocity !₂[1, 0] 1 0 ![0, 0, 1] = !₂[0, -1]`
  (`erratum_featureSensitivity_z_roll_witness`).
* `main.tex:631`: the substituted warp prints `(1 - v_z / Z) t_k` instead of
  `(1 - (v_z / Z) t_k) x_k`, failing to match `flowWarp` and failing to preserve `x_k` at
  `t_k = 0` (`erratum_flowWarp_axial_ne_scalar_time`, `erratum_flowWarp_axial_at_zero_ne`).
-/

public section

open EuclideanGeometry PaperLib.EuclideanGeometry MeasureTheory Matrix
open scoped Matrix

namespace Papers.arxiv_2212_07350

/-! ### 1. First-Principles Pinhole Feature Sensitivity Derivation -/

private lemma append_apply_zero (V ω : Fin 3 → ℝ) : Fin.append V ω 0 = V 0 := rfl
private lemma append_apply_one (V ω : Fin 3 → ℝ) : Fin.append V ω 1 = V 1 := rfl
private lemma append_apply_two (V ω : Fin 3 → ℝ) : Fin.append V ω 2 = V 2 := rfl
private lemma append_apply_three (V ω : Fin 3 → ℝ) : Fin.append V ω 3 = ω 0 := rfl
private lemma append_apply_four (V ω : Fin 3 → ℝ) : Fin.append V ω 4 = ω 1 := rfl
private lemma append_apply_five (V ω : Fin 3 → ℝ) : Fin.append V ω 5 = ω 2 := rfl

/-- First coordinate of the exact pinhole apparent velocity `apparentVelocity x Z V ω`. -/
@[simp]
theorem apparentVelocity_zero (x : EuclideanSpace ℝ (Fin 2)) (Z : ℝ) (V ω : Fin 3 → ℝ) :
    apparentVelocity x Z V ω 0 =
      -(V 0 / Z) + (x 0 / Z) * V 2 + (x 0 * x 1) * ω 0 -
        (1 + x 0 ^ 2) * ω 1 + x 1 * ω 2 := by
  rw [apparentVelocity_def, featureSensitivityMatrix_def]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_six,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    append_apply_zero, append_apply_one, append_apply_two,
    append_apply_three, append_apply_four, append_apply_five]
  ring

/-- Second coordinate of the exact pinhole apparent velocity `apparentVelocity x Z V ω`. -/
@[simp]
theorem apparentVelocity_one (x : EuclideanSpace ℝ (Fin 2)) (Z : ℝ) (V ω : Fin 3 → ℝ) :
    apparentVelocity x Z V ω 1 =
      -(V 1 / Z) + (x 1 / Z) * V 2 + (1 + x 1 ^ 2) * ω 0 -
        (x 0 * x 1) * ω 1 - x 0 * ω 2 := by
  rw [apparentVelocity_def, featureSensitivityMatrix_def]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_six,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    append_apply_zero, append_apply_one, append_apply_two,
    append_apply_three, append_apply_four, append_apply_five]
  ring

/-- First coordinate of the printed apparent velocity `printedApparentVelocity x Z V ω`. -/
@[simp]
theorem printedApparentVelocity_zero (x : EuclideanSpace ℝ (Fin 2)) (Z : ℝ) (V ω : Fin 3 → ℝ) :
    printedApparentVelocity x Z V ω 0 =
      -(V 0 / Z) + (x 0 / Z) * V 2 + (x 0 * x 1) * ω 0 -
        (1 + x 0 ^ 2) * ω 1 + x 1 * ω 2 := by
  rw [printedApparentVelocity_def, printedFeatureSensitivityMatrix_def]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_six,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    append_apply_zero, append_apply_one, append_apply_two,
    append_apply_three, append_apply_four, append_apply_five]
  ring

/-- Second coordinate of the printed apparent velocity `printedApparentVelocity x Z V ω`
(featuring the printed `+x₀ ω₂` term). -/
@[simp]
theorem printedApparentVelocity_one (x : EuclideanSpace ℝ (Fin 2)) (Z : ℝ) (V ω : Fin 3 → ℝ) :
    printedApparentVelocity x Z V ω 1 =
      -(V 1 / Z) + (x 1 / Z) * V 2 + (1 + x 1 ^ 2) * ω 0 -
        (x 0 * x 1) * ω 1 + x 0 * ω 2 := by
  rw [printedApparentVelocity_def, printedFeatureSensitivityMatrix_def]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_six,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    append_apply_zero, append_apply_one, append_apply_two,
    append_apply_three, append_apply_four, append_apply_five]
  ring

/-- Perspective projection recovers `x` from `![x 0 * Z, x 1 * Z, Z]` whenever `Z ≠ 0`. -/
theorem perspProj_of_scaled {x : EuclideanSpace ℝ (Fin 2)} {Z : ℝ} (hZ : Z ≠ 0) :
    perspProj ![x 0 * Z, x 1 * Z, Z] = x := by
  ext j
  fin_cases j
  · simp [perspProj_apply_zero, mul_div_cancel_right₀ _ hZ]
  · simp [perspProj_apply_one, mul_div_cancel_right₀ _ hZ]

/-- **First-principles pinhole feature sensitivity derivation** (Eq. (15)):
If a 3D world point stationary in space moves in the camera frame along `X : ℝ → Fin 3 → ℝ` with
initial coordinates `X 0 = ![x 0 * Z, x 1 * Z, Z]` (`Z ≠ 0`) and rigid-body camera-frame velocity
`X'(0) = -(V + ω ⨯₃ X 0)` under camera linear velocity `V` and angular velocity `ω`, then the
projected image coordinates `t ↦ perspProj (X t) j` have derivative `apparentVelocity x Z V ω j`
at `t = 0`. -/
theorem hasDerivAt_perspProj_rigidMotion {X : ℝ → Fin 3 → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {Z : ℝ} {V ω : Fin 3 → ℝ}
    (hX : ∀ i, HasDerivAt (fun t => X t i) (-(V + ω ⨯₃ X 0) i) 0)
    (hX0 : X 0 = ![x 0 * Z, x 1 * Z, Z]) (hZ : Z ≠ 0) (j : Fin 2) :
    HasDerivAt (fun t => perspProj (X t) j) (apparentVelocity x Z V ω j) 0 := by
  have hX2_0 : X 0 2 = Z := by simp [hX0]
  have hX0_0 : X 0 0 = x 0 * Z := by simp [hX0]
  have hX1_0 : X 0 1 = x 1 * Z := by simp [hX0]
  have hX2_ne : X 0 2 ≠ 0 := by rwa [hX2_0]
  fin_cases j
  · change HasDerivAt (fun t => perspProj (X t) 0) (apparentVelocity x Z V ω 0) 0
    have hfn : (fun t => perspProj (X t) 0) = fun t => X t 0 / X t 2 := by
      ext t
      exact perspProj_apply_zero (X t)
    rw [hfn]
    refine ((hX 0).div (hX 2) hX2_ne).congr_deriv ?_
    rw [apparentVelocity_zero, hX2_0, hX0_0]
    simp only [Pi.add_apply, cross_apply, hX0,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hZ]
    ring
  · change HasDerivAt (fun t => perspProj (X t) 1) (apparentVelocity x Z V ω 1) 0
    have hfn : (fun t => perspProj (X t) 1) = fun t => X t 1 / X t 2 := by
      ext t
      exact perspProj_apply_one (X t)
    rw [hfn]
    refine ((hX 1).div (hX 2) hX2_ne).congr_deriv ?_
    rw [apparentVelocity_one, hX2_0, hX1_0]
    simp only [Pi.add_apply, cross_apply, hX0,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hZ]
    ring

/-- Derivative version of `hasDerivAt_perspProj_rigidMotion`. -/
theorem deriv_perspProj_rigidMotion {X : ℝ → Fin 3 → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {Z : ℝ} {V ω : Fin 3 → ℝ}
    (hX : ∀ i, HasDerivAt (fun t => X t i) (-(V + ω ⨯₃ X 0) i) 0)
    (hX0 : X 0 = ![x 0 * Z, x 1 * Z, Z]) (hZ : Z ≠ 0) (j : Fin 2) :
    deriv (fun t => perspProj (X t) j) 0 = apparentVelocity x Z V ω j :=
  (hasDerivAt_perspProj_rigidMotion hX hX0 hZ j).deriv

/-! ### 2. Time-to-Contact Specialization & Depth/Speed Recovery -/

/-- Whenever `ω 2 = 0` (no roll around the optical Z-axis), `printedApparentVelocity` agrees
identically with the exact `apparentVelocity`. -/
theorem printedApparentVelocity_eq_of_omega_z_zero
    (x : EuclideanSpace ℝ (Fin 2)) (Z : ℝ) (V ω : Fin 3 → ℝ) (hωz : ω 2 = 0) :
    printedApparentVelocity x Z V ω = apparentVelocity x Z V ω := by
  ext j
  fin_cases j
  · simp [hωz]
  · simp [hωz]

/-- For pure axial translation `V = ![0, 0, vz]` and `ω = 0`, the exact motion field reduces to
`(vz / Z) • x` (`main.tex:627-629`). -/
theorem apparentVelocity_axial (x : EuclideanSpace ℝ (Fin 2)) (Z vz : ℝ) :
    apparentVelocity x Z ![0, 0, vz] 0 = (vz / Z) • x := by
  ext j
  fin_cases j
  · simp [apparentVelocity_zero, PiLp.smul_apply, smul_eq_mul]; ring
  · simp [apparentVelocity_one, PiLp.smul_apply, smul_eq_mul]; ring

/-- For pure axial translation `V = ![0, 0, vz]` and `ω = 0`, the printed motion field also
reduces to `(vz / Z) • x`. -/
theorem printedApparentVelocity_axial (x : EuclideanSpace ℝ (Fin 2)) (Z vz : ℝ) :
    printedApparentVelocity x Z ![0, 0, vz] 0 = (vz / Z) • x := by
  rw [printedApparentVelocity_eq_of_omega_z_zero _ _ _ _ rfl, apparentVelocity_axial]

/-- Substituting the axial motion field into `flowWarp` (Eq. (16)) reproduces the 1-DOF zoom
warp `warpOneDOF` (Eq. (6)) with parameter `hz = ttcParam vz Z = vz / Z`. -/
theorem flowWarp_apparentVelocity_axial (Z vz : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    flowWarp (fun y => apparentVelocity y Z ![0, 0, vz] 0) x t =
      warpOneDOF (ttcParam vz Z) x t := by
  rw [flowWarp_apply, apparentVelocity_axial, warpOneDOF_apply, ttcParam_apply, smul_smul,
    sub_smul, one_smul]

/-- Substituting `printedApparentVelocity` under pure axial translation into `flowWarp` also
reproduces `warpOneDOF (ttcParam vz Z) x t`. -/
theorem flowWarp_printedApparentVelocity_axial (Z vz : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    flowWarp (fun y => printedApparentVelocity y Z ![0, 0, vz] 0) x t =
      warpOneDOF (ttcParam vz Z) x t := by
  rw [flowWarp_apply, printedApparentVelocity_axial, warpOneDOF_apply, ttcParam_apply,
    smul_smul, sub_smul, one_smul]

/-- The inverse of `ttcParam vz Z = vz / Z` is `timeToContact vz Z = Z / vz` (Eq. (17)). -/
theorem ttcParam_inv_eq_timeToContact (vz Z : ℝ) :
    (ttcParam vz Z)⁻¹ = timeToContact vz Z := by
  rw [ttcParam_apply, timeToContact_apply, inv_div]

/-- Scene depth recovery from vehicle speed and time-to-contact: `Z = vz * TTC`
(`main.tex:644-645`). -/
theorem depth_eq_mul_timeToContact {vz : ℝ} (hvz : vz ≠ 0) (Z : ℝ) :
    Z = vz * timeToContact vz Z := by
  rw [timeToContact_apply, mul_div_cancel₀ _ hvz]

/-- Vehicle speed recovery from scene depth and time-to-contact: `vz = Z / TTC`
(`main.tex:644-645`). -/
theorem speed_eq_div_timeToContact {vz Z : ℝ} (hvz : vz ≠ 0) (hZ : Z ≠ 0) :
    vz = Z / timeToContact vz Z := by
  have httc : timeToContact vz Z ≠ 0 := by
    rw [timeToContact_apply]
    exact div_ne_zero hZ hvz
  exact eq_div_of_mul_eq httc (depth_eq_mul_timeToContact hvz Z).symm

/-- Positivity of `ttcParam` and `timeToContact` for forward motion `vz > 0` and depth
`Z > 0`. -/
theorem ttcParam_pos_and_timeToContact_pos {vz Z : ℝ} (hvz : 0 < vz) (hZ : 0 < Z) :
    0 < ttcParam vz Z ∧ 0 < timeToContact vz Z := by
  rw [ttcParam_apply, timeToContact_apply]
  exact ⟨div_pos hvz hZ, div_pos hZ hvz⟩

/-! ### 3. Genuine-Carrier Discrepancy Witnesses (`README.md#formalization-notes` Section IV-F) -/

open scoped Matrix.Norms.Operator in
private noncomputable def matrixEntryCLM (i j : Fin 3) :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

open scoped Matrix.Norms.Operator in
private lemma hasDerivAt_exp_smul_entry_aux (A : Matrix (Fin 3) (Fin 3) ℝ)
    (s : ℝ) (i j : Fin 3) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A) i j)
      ((NormedSpace.exp (s • A) * A) i j) s :=
  (matrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const A s)

/-- Exact evaluation of `rotMatrix ((-t) • ![0, 0, 1]) *ᵥ ![1, 0, 1]` via differentiation of
`t ↦ rotMatrix (t • ![0, 0, 1]) *ᵥ ![Real.cos t, -Real.sin t, 1]`. -/
theorem rotMatrix_neg_z_mulVec_witness (t : ℝ) :
    rotMatrix ((-t) • ![0, 0, 1]) *ᵥ ![1, 0, 1] = ![Real.cos t, -Real.sin t, 1] := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ ![0, 0, 1]
  let w : ℝ → Fin 3 → ℝ := fun s => ![Real.cos s, -Real.sin s, 1]
  let g : ℝ → Fin 3 → ℝ := fun s => NormedSpace.exp (s • A) *ᵥ w s
  have hA_mul : ∀ s, A *ᵥ w s = ![Real.sin s, Real.cos s, 0] := by
    intro s
    ext i
    dsimp [A]
    rw [TauCeti.crossProductMatrix_mulVec]
    fin_cases i <;> simp [w, cross_apply]
  have hw_deriv : ∀ s j, HasDerivAt (fun u => w u j) (-(A *ᵥ w s) j) s := by
    intro s j
    rw [hA_mul s]
    fin_cases j <;> dsimp [w]
    · exact Real.hasDerivAt_cos s
    · exact (Real.hasDerivAt_sin s).neg
    · simpa using hasDerivAt_const s (1 : ℝ)
  have hg_deriv : ∀ (i : Fin 3) (s : ℝ), HasDerivAt (fun u => g u i) 0 s := by
    intro i s
    have hsum := ((hasDerivAt_exp_smul_entry_aux A s i 0).mul (hw_deriv s 0)).add
      (((hasDerivAt_exp_smul_entry_aux A s i 1).mul (hw_deriv s 1)).add
        ((hasDerivAt_exp_smul_entry_aux A s i 2).mul (hw_deriv s 2)))
    have hfn : (fun u => g u i) =
        fun u => NormedSpace.exp (u • A) i 0 * w u 0 +
          (NormedSpace.exp (u • A) i 1 * w u 1 +
            NormedSpace.exp (u • A) i 2 * w u 2) := by
      ext u
      simp [g, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]
    rw [hfn]
    refine hsum.congr_deriv ?_
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_neg, Fin.sum_univ_three]
    ring
  have hg_const : g t = g 0 := by
    ext i
    exact is_const_of_deriv_eq_zero (fun s => (hg_deriv i s).differentiableAt)
      (fun s => (hg_deriv i s).deriv) t 0
  have hg0 : g 0 = ![1, 0, 1] := by
    simp [g, w, NormedSpace.exp_zero]
  have hcomm : Commute ((-t) • A) (t • A) :=
    ((Commute.refl A).smul_left (-t)).smul_right t
  have hinv : NormedSpace.exp ((-t) • A) * NormedSpace.exp (t • A) = 1 := by
    rw [← Matrix.exp_add_of_commute ((-t) • A) (t • A) hcomm, ← add_smul, neg_add_cancel,
      zero_smul, NormedSpace.exp_zero]
  rw [rotMatrix_def, map_smul]
  calc
    NormedSpace.exp ((-t) • A) *ᵥ ![1, 0, 1]
      = NormedSpace.exp ((-t) • A) *ᵥ g t := by rw [hg_const, hg0]
    _ = (NormedSpace.exp ((-t) • A) * NormedSpace.exp (t • A)) *ᵥ w t := by
      simp [g, Matrix.mulVec_mulVec]
    _ = ![Real.cos t, -Real.sin t, 1] := by rw [hinv, Matrix.one_mulVec]

/-- Perspective projection of the pure Z-axis roll trajectory `X(t) = R(-t e₃) *ᵥ (1, 0, 1)ᵀ`
equals `(cos t, -sin t)ᵀ`. -/
theorem perspProj_rotMatrix_neg_z_witness (t : ℝ) :
    perspProj (rotMatrix ((-t) • ![0, 0, 1]) *ᵥ ![1, 0, 1]) = !₂[Real.cos t, -Real.sin t] := by
  rw [rotMatrix_neg_z_mulVec_witness]
  ext j
  fin_cases j
  · simp [perspProj_apply_zero]
  · simp [perspProj_apply_one]

/-- **Erratum 2 witness** (`main.tex:612`, `(2, 6)` sign entry `+x` vs `-x`):
For a stationary point `X(0) = ![1, 0, 1]` (`x = !₂[1, 0]`, `Z = 1`) and pure Z-axis camera roll
`V = 0`, `ω = ![0, 0, 1]`, the camera-frame trajectory `X(t) = rotMatrix ((-t) • ![0, 0, 1]) *ᵥ
![1, 0, 1]` projects to `!₂[Real.cos t, -Real.sin t]`, whose true image velocity at `t = 0` is
`!₂[0, -1] = apparentVelocity !₂[1, 0] 1 0 ![0, 0, 1]`, whereas `printedApparentVelocity` gives
`!₂[0, 1] ≠ !₂[0, -1]`. -/
theorem erratum_featureSensitivity_z_roll_witness :
    let X : ℝ → Fin 3 → ℝ := fun t => rotMatrix ((-t) • ![0, 0, 1]) *ᵥ ![1, 0, 1]
    (∀ t, perspProj (X t) = !₂[Real.cos t, -Real.sin t]) ∧
      (∀ j, HasDerivAt (fun t => perspProj (X t) j)
        (apparentVelocity !₂[1, 0] 1 0 ![0, 0, 1] j) 0) ∧
      apparentVelocity !₂[1, 0] 1 0 ![0, 0, 1] = !₂[0, -1] ∧
      printedApparentVelocity !₂[1, 0] 1 0 ![0, 0, 1] = !₂[0, 1] ∧
      printedApparentVelocity !₂[1, 0] 1 0 ![0, 0, 1] ≠ !₂[0, -1] := by
  intro X
  have hX0_val : X 0 = ![1, 0, 1] := by
    dsimp [X]
    rw [rotMatrix_neg_z_mulVec_witness 0]
    simp
  have hX0 : X 0 = ![(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 0 * 1,
      (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 1 * 1, 1] := by
    rw [hX0_val]
    ext i
    fin_cases i <;> simp
  have hXderiv : ∀ i, HasDerivAt (fun t => X t i)
      (-(0 + (![0, 0, 1] : Fin 3 → ℝ) ⨯₃ X 0) i) 0 := by
    intro i
    have hfn : (fun t => X t i) = fun t => (![Real.cos t, -Real.sin t, (1 : ℝ)]) i := by
      ext t
      exact congr_fun (rotMatrix_neg_z_mulVec_witness t) i
    rw [hfn]
    fin_cases i <;> dsimp only
    · refine (Real.hasDerivAt_cos 0).congr_deriv ?_
      simp [hX0_val, cross_apply, Real.sin_zero]
    · refine (Real.hasDerivAt_sin 0).neg.congr_deriv ?_
      simp [hX0_val, cross_apply, Real.cos_zero]
    · refine (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_deriv ?_
      simp [hX0_val, cross_apply]
  have hderiv := hasDerivAt_perspProj_rigidMotion hXderiv hX0 one_ne_zero
  have happ : apparentVelocity !₂[1, 0] 1 0 ![0, 0, 1] = !₂[0, -1] := by
    ext j
    fin_cases j <;> simp [apparentVelocity_zero, apparentVelocity_one]
  have hprint : printedApparentVelocity !₂[1, 0] 1 0 ![0, 0, 1] = !₂[0, 1] := by
    ext j
    fin_cases j <;> simp [printedApparentVelocity_zero, printedApparentVelocity_one]
  have hne : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[0, -1] := by
    intro h
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    norm_num at h1
  refine ⟨fun t => perspProj_rotMatrix_neg_z_witness t, hderiv, happ, hprint, ?_⟩
  rw [hprint]
  exact hne

/-- **Erratum 3 witness** (`main.tex:631`, omitted `x_k` factor):
At `x = !₂[2, 0]`, `t = 0`, `vz = 1`, `Z = 2`, the true flow warp reproduces `x` (`!₂[2, 0]`),
whereas the printed scalar-times-time expression `(1 - vz / Z) t_k` vanishes at `t = 0` and
fails to reproduce the identity warp. -/
theorem erratum_flowWarp_axial_ne_scalar_time :
    flowWarp (fun y => apparentVelocity y 2 ![0, 0, 1] 0) !₂[2, 0] 0 = !₂[2, 0] ∧
      ((1 - (1 : ℝ) / 2) * 0) • (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) = 0 ∧
      flowWarp (fun y => apparentVelocity y 2 ![0, 0, 1] 0) !₂[2, 0] 0 ≠
        ((1 - (1 : ℝ) / 2) * 0) • (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) := by
  have hw : flowWarp (fun y => apparentVelocity y 2 ![0, 0, 1] 0) !₂[2, 0] 0 = !₂[2, 0] := by
    rw [flowWarp_apply, zero_smul, sub_zero]
  have hz : ((1 - (1 : ℝ) / 2) * 0) • (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) = 0 := by
    rw [mul_zero, zero_smul]
  refine ⟨hw, hz, ?_⟩
  rw [hw, hz]
  intro h
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  norm_num at h0

/-- General `t = 0` failure of the printed `(1 - v_z / Z) t_k` expression for any nonzero pixel
`x ≠ 0` and any vector `v`. -/
theorem erratum_flowWarp_axial_at_zero_ne (Z vz : ℝ)
    {x v : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    flowWarp (fun y => apparentVelocity y Z ![0, 0, vz] 0) x 0 = x ∧
      ((1 - vz / Z) * (0 : ℝ)) • v = 0 ∧
      flowWarp (fun y => apparentVelocity y Z ![0, 0, vz] 0) x 0 ≠
        ((1 - vz / Z) * (0 : ℝ)) • v := by
  have hw : flowWarp (fun y => apparentVelocity y Z ![0, 0, vz] 0) x 0 = x := by
    rw [flowWarp_apply, zero_smul, sub_zero]
  have hz : ((1 - vz / Z) * (0 : ℝ)) • v = 0 := by rw [mul_zero, zero_smul]
  refine ⟨hw, hz, ?_⟩
  rwa [hw, hz]

/-! ### 4. Concrete Non-Degenerate Intended-Domain Witness -/

/-- Non-trivial two-event stream on `Metric.ball 0 1 ⊆ ℝ²` with distinct spatial coordinates,
timestamps in `[0, 1]`, and opposite polarities `+1` and `-1`. -/
noncomputable def twoEventStream : Fin 2 → Event :=
  ![⟨!₂[1 / 2, 0], 0, 1⟩, ⟨!₂[0, 1 / 2], 1 / 2, -1⟩]

theorem twoEventStream_def :
    twoEventStream = ![⟨!₂[1 / 2, 0], 0, 1⟩, ⟨!₂[0, 1 / 2], 1 / 2, -1⟩] := by rfl

@[simp, grind =]
theorem twoEventStream_zero : twoEventStream 0 = ⟨!₂[1 / 2, 0], 0, 1⟩ := by rfl

@[simp, grind =]
theorem twoEventStream_one : twoEventStream 1 = ⟨!₂[0, 1 / 2], 1 / 2, -1⟩ := by rfl

/-- The unsigned IWE formed from `twoEventStream` with `ε = 1` and the 1-DOF warp is strictly
positive everywhere on the image plane. -/
theorem iwe_oneDOF_pos (hz : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < iwe (gaussianKernel2D 1) (fun y t θ => warpOneDOF θ y t)
      twoEventStream (fun _ => 1) hz x := by
  rw [iwe_def, Fin.sum_univ_two]
  simp only [one_mul]
  exact add_pos (gaussianKernel2D_pos one_ne_zero _ _) (gaussianKernel2D_pos one_ne_zero _ _)

private lemma continuous_gaussianKernel2D (ε : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    Continuous fun x => gaussianKernel2D ε x μ := by
  have hfn : (fun x => gaussianKernel2D ε x μ) =
      fun x => (2 * Real.pi * ε ^ 2)⁻¹ * Real.exp (-‖x - μ‖ ^ 2 / (2 * ε ^ 2)) :=
    funext fun x => gaussianKernel2D_def ε x μ
  rw [hfn]
  refine continuous_const.mul (Real.continuous_exp.comp ?_)
  exact (((continuous_id.sub continuous_const).norm.pow 2).neg).div_const _

private lemma continuous_iwe_twoEventStream (hz : ℝ) :
    Continuous (iwe (gaussianKernel2D 1) (fun y t θ => warpOneDOF θ y t)
      twoEventStream (fun _ => 1) hz) := by
  have hfn : iwe (gaussianKernel2D 1) (fun y t θ => warpOneDOF θ y t)
      twoEventStream (fun _ => 1) hz =
      fun x =>
        gaussianKernel2D 1 x (warpOneDOF hz (twoEventStream 0).pos (twoEventStream 0).time) +
          gaussianKernel2D 1 x
            (warpOneDOF hz (twoEventStream 1).pos (twoEventStream 1).time) := by
    ext x
    rw [iwe_def, Fin.sum_univ_two]
    simp only [one_mul]
  rw [hfn]
  exact (continuous_gaussianKernel2D 1 _).add (continuous_gaussianKernel2D 1 _)

/-- **Joint intended-domain non-vacuity witness**:
On the open unit disk `Ω = Metric.ball 0 1 ⊆ EuclideanSpace ℝ (Fin 2)` with positive smoothing
`ε = 1`, non-trivial `twoEventStream`, forward vehicle speed `vz = 5`, and scene depth `Z = 10`:
1. `0 < volume.real Ω` and `volume Ω ≠ ⊤` (in fact `volume.real Ω = Real.pi`),
2. `twoEventStream 0 ≠ twoEventStream 1` with spatial points inside `Ω`,
3. `ttcParam 5 10 = 1 / 2 ∈ Set.Ioo 0 1` and `timeToContact 5 10 = 2`,
4. `closedRegularizerOneDOF (ttcParam 5 10) = 2 * Real.log 2 > 0`,
5. `0 < marginRegularizerFourDOF 1 (ttcParam 5 10)`, and
6. both the pointwise Gaussian kernel / IWE and the spatial mean `iweMean volume Ω I` are
   strictly positive. -/
theorem intendedDomain_ttc_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let hz : ℝ := ttcParam 5 10
    let I : EuclideanSpace ℝ (Fin 2) → ℝ :=
      iwe (gaussianKernel2D 1) (fun y t θ => warpOneDOF θ y t)
        twoEventStream (fun _ => 1) hz
    (0 < MeasureTheory.volume.real Ω ∧ MeasureTheory.volume Ω ≠ ⊤ ∧
      MeasureTheory.volume.real Ω = Real.pi) ∧
    (twoEventStream 0 ≠ twoEventStream 1 ∧
      (twoEventStream 0).pos ∈ Ω ∧ (twoEventStream 1).pos ∈ Ω) ∧
    (hz = 1 / 2 ∧ hz ∈ Set.Ioo (0 : ℝ) 1 ∧ timeToContact 5 10 = 2) ∧
    (closedRegularizerOneDOF hz = 2 * Real.log 2 ∧ 0 < closedRegularizerOneDOF hz) ∧
    0 < marginRegularizerFourDOF 1 hz ∧
    (∀ x, 0 < gaussianKernel2D 1 x (twoEventStream 0).pos ∧ 0 < I x) ∧
    0 < iweMean MeasureTheory.volume Ω I := by
  intro Ω hz I
  have hvol : MeasureTheory.volume Ω = ENNReal.ofReal Real.pi := by
    simp [Ω, EuclideanSpace.volume_ball_fin_two]
  have hvol_ne_top : MeasureTheory.volume Ω ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.ofReal_ne_top
  have hvol_real : MeasureTheory.volume.real Ω = Real.pi := by
    rw [MeasureTheory.measureReal_def, hvol, ENNReal.toReal_ofReal Real.pi_pos.le]
  have hvol_pos : 0 < MeasureTheory.volume.real Ω := by
    rw [hvol_real]
    exact Real.pi_pos
  have hev_ne : twoEventStream 0 ≠ twoEventStream 1 := by
    intro h
    have ht := congr_arg Event.time h
    simp only [twoEventStream_zero, twoEventStream_one] at ht
    norm_num at ht
  have he0_mem : (twoEventStream 0).pos ∈ Ω := by
    simp only [Ω, twoEventStream_zero, Metric.mem_ball, dist_zero_right]
    have hnorm : ‖(!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    nlinarith [norm_nonneg (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2))]
  have he1_mem : (twoEventStream 1).pos ∈ Ω := by
    simp only [Ω, twoEventStream_one, Metric.mem_ball, dist_zero_right]
    have hnorm : ‖(!₂[0, 1 / 2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    nlinarith [norm_nonneg (!₂[0, 1 / 2] : EuclideanSpace ℝ (Fin 2))]
  have hhz : hz = 1 / 2 := by
    dsimp [hz]
    rw [ttcParam_apply]
    norm_num
  have httc : timeToContact 5 10 = 2 := by
    rw [timeToContact_apply]
    norm_num
  have hhz_mem : hz ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hhz]
    constructor <;> norm_num
  have hreg1 : closedRegularizerOneDOF hz = 2 * Real.log 2 := by
    rw [hhz, closedRegularizerOneDOF_def]
    have hsub : |(1 : ℝ) - 1 / 2| = (2 : ℝ)⁻¹ := by norm_num
    rw [hsub, Real.log_inv]
    ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hreg1_pos : 0 < closedRegularizerOneDOF hz := by
    rw [hreg1]
    exact mul_pos two_pos hlog2_pos
  have hlog2_gt : 1 < 2 * Real.log 2 := by
    have hexp : Real.exp 1 < (4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog4 : 1 < Real.log 4 := by
      have h := Real.log_lt_log (Real.exp_pos 1) hexp
      rwa [Real.log_exp] at h
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have hpow : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [hpow, Real.log_pow]
      ring
    linarith
  have hreg4_pos : 0 < marginRegularizerFourDOF 1 hz := by
    rw [marginRegularizerFourDOF_def, hreg1]
    have hmax : max (1 : ℝ) (2 * Real.log 2) = 2 * Real.log 2 := max_eq_right hlog2_gt.le
    rw [hmax]
    linarith
  have hmean_pos : 0 < iweMean MeasureTheory.volume Ω I := by
    rw [iweMean_def]
    have hc_pos : 0 < (2 * Real.pi)⁻¹ * Real.exp (-2) := by positivity
    have hI_cont : Continuous I := continuous_iwe_twoEventStream hz
    have hI_int : IntegrableOn I Ω MeasureTheory.volume :=
      (hI_cont.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).mono_set
        Metric.ball_subset_closedBall
    have hc_int : IntegrableOn (fun _ => (2 * Real.pi)⁻¹ * Real.exp (-2)) Ω
        MeasureTheory.volume :=
      integrableOn_const hvol_ne_top
    have hmono : ∀ x ∈ Ω, (2 * Real.pi)⁻¹ * Real.exp (-2) ≤ I x := by
      intro x hx
      have hx_le : ‖x‖ ≤ 1 := by
        simpa [Ω, Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hx).le
      have hμ0 :
          warpOneDOF hz (twoEventStream 0).pos (twoEventStream 0).time = !₂[1 / 2, 0] := by
        simp [warpOneDOF_apply, twoEventStream_zero]
      have hμ0_norm : ‖(!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 2 := by
        have hsq : ‖(!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [Fin.sum_univ_two]
        nlinarith [norm_nonneg (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2))]
      have hdist : ‖x - !₂[1 / 2, 0]‖ ≤ 2 := by
        calc
          ‖x - !₂[1 / 2, 0]‖ ≤ ‖x‖ + ‖(!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ :=
            norm_sub_le _ _
          _ ≤ 1 + 1 / 2 := add_le_add hx_le hμ0_norm
          _ ≤ 2 := by norm_num
      have hsq : ‖x - !₂[1 / 2, 0]‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg (x - !₂[1 / 2, 0])]
      have hexp_le :
          Real.exp (-2) ≤ Real.exp (-‖x - !₂[1 / 2, 0]‖ ^ 2 / (2 * (1 : ℝ) ^ 2)) := by
        apply Real.exp_le_exp.mpr
        linarith
      have hk0 : (2 * Real.pi)⁻¹ * Real.exp (-2) ≤ gaussianKernel2D 1 x !₂[1 / 2, 0] := by
        rw [gaussianKernel2D_def]
        have h2pi : (2 * Real.pi * (1 : ℝ) ^ 2)⁻¹ = (2 * Real.pi)⁻¹ := by ring
        rw [h2pi]
        exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
      have hk1 : 0 ≤ gaussianKernel2D 1 x
          (warpOneDOF hz (twoEventStream 1).pos (twoEventStream 1).time) :=
        (gaussianKernel2D_pos one_ne_zero _ _).le
      have hI_eq : I x = gaussianKernel2D 1 x !₂[1 / 2, 0] +
          gaussianKernel2D 1 x
            (warpOneDOF hz (twoEventStream 1).pos (twoEventStream 1).time) := by
        dsimp [I]
        rw [iwe_def, Fin.sum_univ_two]
        simp only [one_mul, hμ0]
      linarith
    have hint_le : ∫ _ in Ω, (2 * Real.pi)⁻¹ * Real.exp (-2) ∂MeasureTheory.volume ≤
        ∫ x in Ω, I x ∂MeasureTheory.volume :=
      setIntegral_mono_on hc_int hI_int measurableSet_ball hmono
    have hconst_int : ∫ _ in Ω, (2 * Real.pi)⁻¹ * Real.exp (-2) ∂MeasureTheory.volume =
        MeasureTheory.volume.real Ω * ((2 * Real.pi)⁻¹ * Real.exp (-2)) := by
      simp [smul_eq_mul]
    have hint_pos : 0 < ∫ x in Ω, I x ∂MeasureTheory.volume := by
      have hprod_pos : 0 < MeasureTheory.volume.real Ω * ((2 * Real.pi)⁻¹ * Real.exp (-2)) :=
        mul_pos hvol_pos hc_pos
      linarith
    exact mul_pos (inv_pos.mpr hvol_pos) hint_pos
  exact ⟨⟨hvol_pos, hvol_ne_top, hvol_real⟩, ⟨hev_ne, he0_mem, he1_mem⟩,
    ⟨hhz, hhz_mem, httc⟩, ⟨hreg1, hreg1_pos⟩, hreg4_pos,
    fun x => ⟨gaussianKernel2D_pos one_ne_zero _ _, iwe_oneDOF_pos hz x⟩, hmean_pos⟩

end Papers.arxiv_2212_07350

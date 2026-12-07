module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Liqun Qi, Xiangke Wang, Chunfeng Cui, "Augmented Quaternion and Augmented Unit Quaternion
   Optimization", arXiv:2301.03174 (v1), https://arxiv.org/abs/2301.03174. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2301_03174.Algebra

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Algebra.Quaternion.NormForm

/-!
# Appendix: Six-Dimensional Motion Optimization and Rotation Discontinuities

Six-dimensional rigid-body motions, the exponential/logarithmic bridge between rotation vectors
and unit quaternions, the rotation operator `R(q)`, induced motion composition `r ⊕ s` and
`x ⊙ y`, and exact discontinuity theorems (`arXiv:2301.03174v1`, Section 7 Appendix: Motion
Optimization):

1. **Motion vectors and motion-to-quaternion maps**: `Motion`, its canonical subspace topology
   `Motion.instTopologicalSpace` and homeomorphism `Motion.homeomorphBallProd`, `motionToQuat`,
   `motionToUnitQuat`, `motionToAUQ`, `motionToUnitDualQuat`, axis–angle evaluation
   `motionToQuat_axisAngle`, and global continuity `continuous_motionToQuat`,
   `continuous_motionToUnitQuat`.
2. **Quaternion-to-rotation-vector operator `motionRotOp` (`R(q)`)**: closed-form definition,
   strict open-ball bound `norm_motionRotOp_lt_two_pi`, and round-trip identities
   `motionRotOp_motionToQuat` and `motionToQuat_motionRotOp`.
3. **Discontinuity at `q₀ = -1` and sharpness**: `unitMotionRotOp`, discontinuity at `-1`
   (`not_continuousAt_unitMotionRotOp_neg_one`, `not_continuousAt_motionRotOp_neg_one`), and
   continuity at every `q ≠ -1` in `unitary ℍ[ℝ]` (`continuousAt_unitMotionRotOp`).
4. **Motion composition `motionRotAdd` (`r ⊕ s`), `motionComp`, `Motion.comp` (`x ⊙ y`), and
   collinear cancellation discontinuity**: exact unit-dual-quaternion multiplication bridge
   `motionToUnitDualQuat_comp`, characterization of collinear nonzero rotation vectors summing to
   zero under `motionRotAdd`, and discontinuity of `motionRotAdd`, `motionComp`, and `Motion.comp`
   at every such pair (`not_continuousAt_motionRotAdd_of_add_eq_zero`,
   `not_continuousWithinAt_motionRotAdd_of_add_eq_zero`,
   `not_continuousAt_motionComp_of_add_eq_zero`,
   `not_continuousAt_motion_comp_of_add_eq_zero`, and `not_continuousAt_motionRotAdd_pi_e0`).

This module uses only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_03174.Motion`, `Papers.arxiv_2301_03174.Motion.instTopologicalSpace`,
  `Papers.arxiv_2301_03174.Motion.homeomorphBallProd`,
  `Papers.arxiv_2301_03174.motionToQuat`, `Papers.arxiv_2301_03174.motionToUnitQuat`,
  `Papers.arxiv_2301_03174.motionToAUQ`, `Papers.arxiv_2301_03174.motionToUnitDualQuat`,
  `Papers.arxiv_2301_03174.motionToQuat_axisAngle`,
  `Papers.arxiv_2301_03174.continuous_motionToQuat`,
  `Papers.arxiv_2301_03174.continuous_motionToUnitQuat`.
* `Papers.arxiv_2301_03174.motionRotOp`, `Papers.arxiv_2301_03174.norm_motionRotOp_lt_two_pi`,
  `Papers.arxiv_2301_03174.motionRotOp_motionToQuat`,
  `Papers.arxiv_2301_03174.motionToQuat_motionRotOp`.
* `Papers.arxiv_2301_03174.unitMotionRotOp`,
  `Papers.arxiv_2301_03174.not_continuousAt_unitMotionRotOp_neg_one`,
  `Papers.arxiv_2301_03174.not_continuousAt_motionRotOp_neg_one`,
  `Papers.arxiv_2301_03174.continuousAt_unitMotionRotOp`.
* `Papers.arxiv_2301_03174.motionRotAdd`, `Papers.arxiv_2301_03174.motionComp`,
  `Papers.arxiv_2301_03174.Motion.comp`, `Papers.arxiv_2301_03174.motionToUnitDualQuat_comp`,
  `Papers.arxiv_2301_03174.collinear_complement_motionRotAdd_eq_zero`,
  `Papers.arxiv_2301_03174.eq_two_pi_sub_norm_of_collinear_motionRotAdd_eq_zero`,
  `Papers.arxiv_2301_03174.not_continuousAt_motionRotAdd_of_add_eq_zero`,
  `Papers.arxiv_2301_03174.not_continuousWithinAt_motionRotAdd_of_add_eq_zero`,
  `Papers.arxiv_2301_03174.not_continuousAt_motionComp_of_add_eq_zero`,
  `Papers.arxiv_2301_03174.not_continuousAt_motion_comp_of_add_eq_zero`,
  `Papers.arxiv_2301_03174.not_continuousAt_motionRotAdd_pi_e0`.

## Source correspondence

* `arXiv:2301.03174v1`, Section 7 (Appendix: Motion Optimization):
  - Motion representation `x = [r, t]` with `r = θ l`, `‖l‖ = 1`, `0 ≤ θ < 2π` and relation to
    unit dual quaternions: `Motion`, `Motion.instTopologicalSpace`,
    `Motion.homeomorphBallProd`, `motionToQuat`, `motionToUnitQuat`, `motionToAUQ`,
    `motionToUnitDualQuat`, `motionToQuat_axisAngle`, `continuous_motionToQuat`,
    `continuous_motionToUnitQuat`.
  - Rotation operator (Eq. (42)): `motionRotOp`, `norm_motionRotOp_lt_two_pi`,
    `motionRotOp_motionToQuat`, `motionToQuat_motionRotOp`.
  - Discontinuity of `R(q)` at `q₀ = -1` and regularity away from `-1`: `unitMotionRotOp`,
    `not_continuousAt_unitMotionRotOp_neg_one`, `not_continuousAt_motionRotOp_neg_one`,
    `continuousAt_unitMotionRotOp`.
  - Motion operations `x ⊙ y` and `r ⊕ s`, bridge to unit dual quaternion multiplication, and
    discontinuity when `r ⊕ s = 0`, `s ≠ 0`, `r / ‖r‖₂ = s / ‖s‖₂`: `motionRotAdd`,
    `motionComp`, `Motion.comp`, `motionToUnitDualQuat_comp`,
    `collinear_complement_motionRotAdd_eq_zero`,
    `eq_two_pi_sub_norm_of_collinear_motionRotAdd_eq_zero`,
    `not_continuousAt_motionRotAdd_of_add_eq_zero`,
    `not_continuousWithinAt_motionRotAdd_of_add_eq_zero`,
    `not_continuousAt_motionComp_of_add_eq_zero`,
    `not_continuousAt_motion_comp_of_add_eq_zero`, `not_continuousAt_motionRotAdd_pi_e0`.
-/

public section

namespace Papers.arxiv_2301_03174

open Filter Topology
open scoped Matrix Quaternion RealInnerProductSpace

/-! ### 1. Six-dimensional motion vectors and motion-to-unit-quaternion map -/

/-- A six-dimensional rigid-body motion `x = [r, t]` consisting of a rotation vector
`rot ∈ Metric.ball 0 (2 * Real.pi)` (`‖rot‖ < 2π`, representing axis `rot / ‖rot‖` and angle
`θ = ‖rot‖ ∈ [0, 2π)`) and a translation vector `trans ∈ ℝ³`. -/
@[ext]
structure Motion where
  /-- Rotation vector `r ∈ ℝ³` with `‖r‖ < 2π`. -/
  rot : EuclideanSpace ℝ (Fin 3)
  /-- Translation vector `t ∈ ℝ³`. -/
  trans : EuclideanSpace ℝ (Fin 3)
  /-- Strict angle bound `‖rot‖ < 2π`. -/
  norm_rot_lt : ‖rot‖ < 2 * Real.pi

/-- Equivalence between `Motion` and `Metric.ball 0 (2 * Real.pi) × EuclideanSpace ℝ (Fin 3)`. -/
def Motion.equivBallProd :
    Motion ≃
      Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (2 * Real.pi) × EuclideanSpace ℝ (Fin 3) where
  toFun m := (⟨m.rot, mem_ball_zero_iff.mpr m.norm_rot_lt⟩, m.trans)
  invFun p := ⟨p.1.1, p.2, mem_ball_zero_iff.mp p.1.2⟩
  left_inv m := by cases m; rfl
  right_inv p := by rcases p with ⟨⟨r, hr⟩, t⟩; rfl

/-- Canonical subspace topology on `Motion` induced by `Motion.equivBallProd`. -/
instance Motion.instTopologicalSpace : TopologicalSpace Motion :=
  TopologicalSpace.induced Motion.equivBallProd inferInstance

/-- Canonical homeomorphism `Motion ≃ₜ Metric.ball 0 (2 * Real.pi) × EuclideanSpace ℝ (Fin 3)`
identifying `Motion` with the open ball product. -/
def Motion.homeomorphBallProd :
    Motion ≃ₜ
      Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (2 * Real.pi) × EuclideanSpace ℝ (Fin 3) where
  toEquiv := Motion.equivBallProd
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr <| by
    have hcomp : (Motion.equivBallProd ∘ Motion.equivBallProd.symm) = id :=
      Motion.equivBallProd.self_comp_symm
    simpa [hcomp] using continuous_id

/-- Evaluation of `Motion.homeomorphBallProd`. -/
@[simp, grind =] theorem Motion.homeomorphBallProd_apply (m : Motion) :
    Motion.homeomorphBallProd m = (⟨m.rot, mem_ball_zero_iff.mpr m.norm_rot_lt⟩, m.trans) := by
  rfl

/-- Evaluation of `Motion.homeomorphBallProd.symm`. -/
@[simp, grind =] theorem Motion.homeomorphBallProd_symm_apply
    (p : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (2 * Real.pi) × EuclideanSpace ℝ (Fin 3)) :
    Motion.homeomorphBallProd.symm p = ⟨p.1.1, p.2, mem_ball_zero_iff.mp p.1.2⟩ := by
  rfl

/-- `Motion.equivBallProd` is a topological inducing map. -/
theorem Motion.isInducing_equivBallProd : Topology.IsInducing Motion.equivBallProd :=
  Motion.homeomorphBallProd.isInducing

/-- The rotation-vector projection `Motion.rot` is continuous. -/
theorem Motion.continuous_rot : Continuous Motion.rot :=
  continuous_subtype_val.comp (continuous_fst.comp Motion.homeomorphBallProd.continuous)

/-- The translation-vector projection `Motion.trans` is continuous. -/
theorem Motion.continuous_trans : Continuous Motion.trans :=
  continuous_snd.comp Motion.homeomorphBallProd.continuous

private lemma norm_sq_vecPart (q : ℍ[ℝ]) :
    ‖q.vecPart‖ ^ 2 = q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Quaternion.vecPart_def, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  dsimp; ring

private lemma continuous_mkVec :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ Quaternion.mkVec p.1 p.2) := by
  have h1 : (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ Quaternion.mkVec p.1 p.2) =
      fun p ↦ (p.1 : ℍ[ℝ]) + (p.2 0 : ℝ) • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) +
        (p.2 1 : ℝ) • (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) + (p.2 2 : ℝ) • (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) := by
    ext p <;> simp [Quaternion.mkVec_def]
  rw [h1]
  exact (((Quaternion.continuous_coe.comp continuous_fst).add
    (((PiLp.continuous_apply 2 _ 0).comp continuous_snd).smul continuous_const)).add
    (((PiLp.continuous_apply 2 _ 1).comp continuous_snd).smul continuous_const)).add
    (((PiLp.continuous_apply 2 _ 2).comp continuous_snd).smul continuous_const)

private lemma continuous_vecPart :
    Continuous (Quaternion.vecPart : ℍ[ℝ] → EuclideanSpace ℝ (Fin 3)) := by
  have h1 : (Quaternion.vecPart : ℍ[ℝ] → EuclideanSpace ℝ (Fin 3)) =
      fun q ↦ q.imI • WithLp.toLp 2 ![1, 0, 0] + q.imJ • WithLp.toLp 2 ![0, 1, 0] +
        q.imK • WithLp.toLp 2 ![0, 0, 1] := by
    ext q i; fin_cases i <;> simp [Quaternion.vecPart_def]
  rw [h1]
  exact ((Quaternion.continuous_imI.smul continuous_const).add
    (Quaternion.continuous_imJ.smul continuous_const)).add
    (Quaternion.continuous_imK.smul continuous_const)

/-- Map a three-dimensional rotation vector `r : EuclideanSpace ℝ (Fin 3)` to its unit quaternion
`cos(‖r‖ / 2) + sin(‖r‖ / 2) (r / ‖r‖)` (equal to `1` at `r = 0`). -/
noncomputable def motionToQuat (r : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] :=
  if r = 0 then 1 else Quaternion.axisAngleQuat (‖r‖⁻¹ • r) (‖r‖ / 2)

/-- Explicit definition of `motionToQuat`. -/
theorem motionToQuat_def (r : EuclideanSpace ℝ (Fin 3)) :
    motionToQuat r = if r = 0 then 1 else Quaternion.axisAngleQuat (‖r‖⁻¹ • r) (‖r‖ / 2) := by
  rfl

@[simp, grind =] theorem motionToQuat_zero : motionToQuat 0 = 1 := by simp [motionToQuat_def]

/-- Smooth `sinc` representation of `motionToQuat`:
`motionToQuat r = mkVec (cos (‖r‖ / 2)) (((1 / 2) * sinc (‖r‖ / 2)) • r)`. -/
theorem motionToQuat_eq_mkVec_sinc (r : EuclideanSpace ℝ (Fin 3)) :
    motionToQuat r =
      Quaternion.mkVec (Real.cos (‖r‖ / 2)) (((1 / 2 : ℝ) * Real.sinc (‖r‖ / 2)) • r) := by
  by_cases hr : r = 0
  · subst hr; ext <;> simp [motionToQuat_def, Quaternion.mkVec_def]
  · have hnorm : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
    rw [motionToQuat_def, ite_eq_right_iff.mpr (absurd · hr), Quaternion.axisAngleQuat_def,
      Real.sinc_of_ne_zero (div_ne_zero hnorm two_ne_zero), smul_smul]
    congr 2; field_simp [hnorm]

@[simp, grind =] theorem re_motionToQuat (r : EuclideanSpace ℝ (Fin 3)) :
    (motionToQuat r).re = Real.cos (‖r‖ / 2) := by
  rw [motionToQuat_eq_mkVec_sinc, Quaternion.re_mkVec]

@[simp, grind =] theorem vecPart_motionToQuat (r : EuclideanSpace ℝ (Fin 3)) :
    (motionToQuat r).vecPart = ((1 / 2 : ℝ) * Real.sinc (‖r‖ / 2)) • r := by
  rw [motionToQuat_eq_mkVec_sinc, Quaternion.vecPart_mkVec]

/-- Every rotation vector `r` maps to a unit quaternion (`normSq (motionToQuat r) = 1`). -/
@[simp, grind =] theorem normSq_motionToQuat (r : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.normSq (motionToQuat r) = 1 := by
  by_cases hr : r = 0
  · simp [hr]
  · rw [motionToQuat_def, ite_eq_right_iff.mpr (absurd · hr)]
    apply Quaternion.normSq_axisAngleQuat
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr)]

/-- Membership of `motionToQuat r` in the unit quaternion group `unitary ℍ[ℝ]`. -/
theorem motionToQuat_mem_unitary (r : EuclideanSpace ℝ (Fin 3)) :
    motionToQuat r ∈ unitary ℍ[ℝ] :=
  (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (normSq_motionToQuat r)

/-- Map a three-dimensional rotation vector `r` into the topological group `unitary ℍ[ℝ]` of unit
quaternions. -/
noncomputable def motionToUnitQuat (r : EuclideanSpace ℝ (Fin 3)) : unitary ℍ[ℝ] :=
  ⟨motionToQuat r, motionToQuat_mem_unitary r⟩

/-- Explicit definition of `motionToUnitQuat`. -/
theorem motionToUnitQuat_def (r : EuclideanSpace ℝ (Fin 3)) :
    motionToUnitQuat r = ⟨motionToQuat r, motionToQuat_mem_unitary r⟩ := by rfl

@[simp, grind =] theorem coe_motionToUnitQuat (r : EuclideanSpace ℝ (Fin 3)) :
    (motionToUnitQuat r : ℍ[ℝ]) = motionToQuat r := by rfl

@[simp, grind =] theorem motionToUnitQuat_zero : motionToUnitQuat 0 = 1 :=
  Subtype.ext motionToQuat_zero

/-- Map a six-dimensional motion `m : Motion` to its corresponding augmented unit quaternion
`[motionToQuat m.rot, m.trans] ∈ 𝔸𝕌`. -/
noncomputable def motionToAUQ (m : Motion) : AugmentedUnitQuaternion :=
  ⟨motionToQuat m.rot, m.trans, normSq_motionToQuat m.rot⟩

/-- Explicit definition of `motionToAUQ`. -/
theorem motionToAUQ_def (m : Motion) :
    motionToAUQ m = ⟨motionToQuat m.rot, m.trans, normSq_motionToQuat m.rot⟩ := by rfl

/-- Map a six-dimensional motion `m : Motion` to its corresponding unit dual quaternion via
`motionToAUQ` and `AugmentedUnitQuaternion.toUnitaryDualQuat`. -/
noncomputable def motionToUnitDualQuat (m : Motion) : unitary ℍ[DualNumber ℝ] :=
  AugmentedUnitQuaternion.toUnitaryDualQuat (motionToAUQ m)

/-- Explicit definition of `motionToUnitDualQuat`. -/
theorem motionToUnitDualQuat_def (m : Motion) :
    motionToUnitDualQuat m = AugmentedUnitQuaternion.toUnitaryDualQuat (motionToAUQ m) := by
  rfl

/-- Axis–angle evaluation: for any unit vector `l` (`‖l‖ = 1`) and nonnegative angle `θ ≥ 0`,
`motionToQuat (θ • l) = Quaternion.axisAngleQuat l (θ / 2)`. -/
theorem motionToQuat_axisAngle {l : EuclideanSpace ℝ (Fin 3)} (hl : ‖l‖ = 1) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    motionToQuat (θ • l) = Quaternion.axisAngleQuat l (θ / 2) := by
  rcases hθ.eq_or_lt with rfl | hθpos
  · simp
  · have hne : θ • l ≠ 0 := smul_ne_zero hθpos.ne' fun h0 ↦ by simp [h0] at hl
    have hnorm : ‖θ • l‖ = θ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hθpos, hl, mul_one]
    rw [motionToQuat_def, ite_eq_right_iff.mpr (absurd · hne), hnorm, inv_smul_smul₀ hθpos.ne']

/-- Global continuity of `motionToQuat : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]`. -/
theorem continuous_motionToQuat : Continuous motionToQuat := by
  have heq : motionToQuat =
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ Quaternion.mkVec p.1 p.2) ∘
        fun r ↦ (Real.cos (‖r‖ / 2), ((1 / 2 : ℝ) * Real.sinc (‖r‖ / 2)) • r) :=
    funext motionToQuat_eq_mkVec_sinc
  rw [heq]
  exact continuous_mkVec.comp ((Real.continuous_cos.comp (continuous_norm.div_const 2)).prodMk
    ((continuous_const.mul (Real.continuous_sinc.comp (continuous_norm.div_const 2))).smul
      continuous_id))

/-- Global continuity of `motionToUnitQuat : EuclideanSpace ℝ (Fin 3) → unitary ℍ[ℝ]`. -/
theorem continuous_motionToUnitQuat : Continuous motionToUnitQuat :=
  continuous_motionToQuat.subtype_mk motionToQuat_mem_unitary

/-! ### 2. Quaternion-to-rotation-vector operator `motionRotOp` (`R(q)`) -/

/-- Rotation operator `R(q)` mapping a quaternion `q = [q₀, q₁, q₂, q₃]` to the rotation vector
`(2 arccos(q₀) / √(q₁² + q₂² + q₃²)) [q₁, q₂, q₃]` when `q₀² ≠ 1`, and `0` otherwise. -/
noncomputable def motionRotOp (q : ℍ[ℝ]) : EuclideanSpace ℝ (Fin 3) :=
  if q.re ^ 2 ≠ 1 then
    ((2 * Real.arccos q.re) / Real.sqrt (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2)) • q.vecPart
  else 0

/-- Explicit definition of `motionRotOp`. -/
theorem motionRotOp_def (q : ℍ[ℝ]) :
    motionRotOp q =
      if q.re ^ 2 ≠ 1 then
        ((2 * Real.arccos q.re) / Real.sqrt (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2)) • q.vecPart
      else 0 := by rfl

@[simp, grind =] theorem motionRotOp_one : motionRotOp 1 = 0 := by simp [motionRotOp_def]

@[simp, grind =] theorem motionRotOp_neg_one : motionRotOp (-1) = 0 := by simp [motionRotOp_def]

/-- For a unit quaternion (`normSq q = 1`), the squared imaginary norm satisfies
`q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 - q.re ^ 2` and equals `‖q.vecPart‖ ^ 2`. -/
theorem unit_im_sq_eq_one_sub_re_sq {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) :
    q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 - q.re ^ 2 ∧ ‖q.vecPart‖ ^ 2 = 1 - q.re ^ 2 := by
  have h1 : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    simpa [Quaternion.normSq_def', sq] using hq
  exact ⟨by linarith, by rw [norm_sq_vecPart]; linarith⟩

private lemma re_sq_le_one_of_normSq_eq_one {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) :
    q.re ^ 2 ≤ 1 := by
  nlinarith [(unit_im_sq_eq_one_sub_re_sq hq).2, sq_nonneg ‖q.vecPart‖]

/-- For a unit quaternion (`normSq q = 1`), `q.re = -1 ↔ q = -1`. -/
theorem re_eq_neg_one_iff_eq_neg_one {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) :
    q.re = -1 ↔ q = -1 := by
  refine ⟨fun hre ↦ ?_, by rintro rfl; simp⟩
  have him := (unit_im_sq_eq_one_sub_re_sq hq).2
  have hv0 : q.vecPart = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hre] at him; linarith))
  rw [← Quaternion.mkVec_re_vecPart q, hre, hv0]; ext <;> simp [Quaternion.mkVec_def]

/-- For a unit quaternion (`normSq q = 1`), `q.re ≠ -1 ↔ q ≠ -1`. -/
theorem re_ne_neg_one_iff_ne_neg_one {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) :
    q.re ≠ -1 ↔ q ≠ -1 :=
  (re_eq_neg_one_iff_eq_neg_one hq).not

private lemma re_eq_one_iff_eq_one {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) :
    q.re = 1 ↔ q = 1 := by
  refine ⟨fun hre ↦ ?_, by rintro rfl; simp⟩
  have him := (unit_im_sq_eq_one_sub_re_sq hq).2
  have hv0 : q.vecPart = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hre] at him; linarith))
  rw [← Quaternion.mkVec_re_vecPart q, hre, hv0]; ext <;> simp [Quaternion.mkVec_def]

/-- Exact norm formula for `motionRotOp` on unit quaternions:
`‖motionRotOp q‖ = 2 * Real.arccos q.re` whenever `q.re ^ 2 ≠ 1`, and `0` otherwise. -/
theorem norm_motionRotOp_of_normSq_eq_one {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) :
    ‖motionRotOp q‖ = if q.re ^ 2 ≠ 1 then 2 * Real.arccos q.re else 0 := by
  by_cases hre2 : q.re ^ 2 ≠ 1
  · rw [motionRotOp_def, ite_eq_left_iff.mpr (absurd hre2 ·), ite_eq_left_iff.mpr (absurd hre2 ·)]
    have hpos : 0 < 1 - q.re ^ 2 :=
      sub_pos.mpr (lt_of_le_of_ne (re_sq_le_one_of_normSq_eq_one hq) hre2)
    have him := unit_im_sq_eq_one_sub_re_sq hq
    have hvnorm : ‖q.vecPart‖ = Real.sqrt (1 - q.re ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg q.vecPart), him.2]
    rw [norm_smul, Real.norm_eq_abs, him.1, hvnorm,
      abs_of_nonneg (div_nonneg (mul_nonneg zero_le_two (Real.arccos_nonneg _))
        (Real.sqrt_nonneg _)),
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne']
  · simp [motionRotOp_def, hre2]

/-- Every unit quaternion (`normSq q = 1`) maps under `motionRotOp` into the open ball
`Metric.ball 0 (2 * Real.pi)` (`‖motionRotOp q‖ < 2π`). -/
theorem norm_motionRotOp_lt_two_pi {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) :
    ‖motionRotOp q‖ < 2 * Real.pi := by
  rw [norm_motionRotOp_of_normSq_eq_one hq]
  split_ifs with hre2
  · have hlt : q.re ^ 2 < 1 := lt_of_le_of_ne (re_sq_le_one_of_normSq_eq_one hq) hre2
    have habs : |q.re| < 1 := (sq_lt_one_iff₀ (abs_nonneg _)).mp (by simpa using hlt)
    linarith [Real.arccos_lt_pi.mpr (abs_lt.mp habs).1]
  · positivity

/-- Left-inverse round-trip on `Metric.ball 0 (2 * Real.pi)`: for every rotation vector `r` with
`‖r‖ < 2π`, `motionRotOp (motionToQuat r) = r`. -/
theorem motionRotOp_motionToQuat {r : EuclideanSpace ℝ (Fin 3)} (hr : ‖r‖ < 2 * Real.pi) :
    motionRotOp (motionToQuat r) = r := by
  by_cases hr0 : r = 0
  · subst hr0; simp
  · have hpos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
    have hsin_pos : 0 < Real.sin (‖r‖ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (half_pos hpos) (by linarith)
    have hqre : (motionToQuat r).re = Real.cos (‖r‖ / 2) := re_motionToQuat r
    have hre2_ne : (motionToQuat r).re ^ 2 ≠ 1 := by
      rw [hqre]
      exact (by nlinarith [Real.cos_sq_add_sin_sq (‖r‖ / 2), sq_pos_of_pos hsin_pos] :
        Real.cos (‖r‖ / 2) ^ 2 < 1).ne
    have him := (unit_im_sq_eq_one_sub_re_sq (normSq_motionToQuat r)).1
    have hsqrt : Real.sqrt ((motionToQuat r).imI ^ 2 + (motionToQuat r).imJ ^ 2 +
        (motionToQuat r).imK ^ 2) = Real.sin (‖r‖ / 2) := by
      rw [him, hqre, show 1 - Real.cos (‖r‖ / 2) ^ 2 = Real.sin (‖r‖ / 2) ^ 2 by
        linarith [Real.cos_sq_add_sin_sq (‖r‖ / 2)], Real.sqrt_sq hsin_pos.le]
    have harc : Real.arccos (motionToQuat r).re = ‖r‖ / 2 := by
      rw [hqre, Real.arccos_cos (half_pos hpos).le (by linarith)]
    have hvec : (motionToQuat r).vecPart = (Real.sin (‖r‖ / 2) * ‖r‖⁻¹) • r := by
      rw [motionToQuat_def, ite_eq_right_iff.mpr (absurd · hr0),
        Quaternion.vecPart_axisAngleQuat, smul_smul]
    rw [motionRotOp_def, ite_eq_left_iff.mpr (absurd hre2_ne ·), hsqrt, harc, hvec, smul_smul,
      show (2 * (‖r‖ / 2) / Real.sin (‖r‖ / 2)) * (Real.sin (‖r‖ / 2) * ‖r‖⁻¹) = 1 by
        field_simp [hsin_pos.ne', hpos.ne'], one_smul]

/-- Right-inverse round-trip away from `-1`: for every unit quaternion `q` (`normSq q = 1`) with
`q ≠ -1`, `motionToQuat (motionRotOp q) = q`. -/
theorem motionToQuat_motionRotOp {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) (hne : q ≠ -1) :
    motionToQuat (motionRotOp q) = q := by
  by_cases hre2 : q.re ^ 2 ≠ 1
  · have hlt : q.re ^ 2 < 1 := lt_of_le_of_ne (re_sq_le_one_of_normSq_eq_one hq) hre2
    have habs : |q.re| < 1 := (sq_lt_one_iff₀ (abs_nonneg _)).mp (by simpa using hlt)
    have harc_pos : 0 < Real.arccos q.re := Real.arccos_pos.mpr (abs_lt.mp habs).2
    have him := unit_im_sq_eq_one_sub_re_sq hq
    have hsqrt_pos : 0 < Real.sqrt (1 - q.re ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
    have hnorm_op : ‖motionRotOp q‖ = 2 * Real.arccos q.re := by
      rw [norm_motionRotOp_of_normSq_eq_one hq, ite_eq_left_iff.mpr (absurd hre2 ·)]
    have hop_ne : motionRotOp q ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm_op]; positivity)
    have haxis : ‖motionRotOp q‖⁻¹ • motionRotOp q = (Real.sqrt (1 - q.re ^ 2))⁻¹ • q.vecPart := by
      rw [hnorm_op, motionRotOp_def, ite_eq_left_iff.mpr (absurd hre2 ·), him.1, smul_smul]
      congr 1; have h2arc : 2 * Real.arccos q.re ≠ 0 := by positivity
      field_simp [h2arc, hsqrt_pos.ne']
    rw [motionToQuat_def, ite_eq_right_iff.mpr (absurd · hop_ne),
      show ‖motionRotOp q‖ / 2 = Real.arccos q.re by rw [hnorm_op]; ring, haxis,
      Quaternion.axisAngleQuat_def, Real.cos_arccos (abs_lt.mp habs).1.le (abs_lt.mp habs).2.le,
      Real.sin_arccos, smul_smul, mul_inv_cancel₀ hsqrt_pos.ne', one_smul,
      Quaternion.mkVec_re_vecPart]
  · push Not at hre2
    rcases sq_eq_one_iff.mp hre2 with h1 | hm1
    · rw [(re_eq_one_iff_eq_one hq).mp h1]; simp
    · exact absurd ((re_eq_neg_one_iff_eq_neg_one hq).mp hm1) hne

/-! ### 3. Discontinuity of `motionRotOp` at `q₀ = -1` and continuity away from `-1` -/

/-- Restriction of the rotation operator `motionRotOp` to the unit quaternion group
`unitary ℍ[ℝ]`. -/
noncomputable def unitMotionRotOp (q : unitary ℍ[ℝ]) : EuclideanSpace ℝ (Fin 3) :=
  motionRotOp q.val

/-- Explicit definition of `unitMotionRotOp`. -/
theorem unitMotionRotOp_def (q : unitary ℍ[ℝ]) :
    unitMotionRotOp q = motionRotOp q.val := by rfl

@[simp, grind =] theorem unitMotionRotOp_one : unitMotionRotOp 1 = 0 := by
  simp [unitMotionRotOp_def]

@[simp, grind =] theorem unitMotionRotOp_neg_one : unitMotionRotOp (-1) = 0 := by
  have hval : ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ]) = -1 := rfl
  rw [unitMotionRotOp_def, hval, motionRotOp_neg_one]

private noncomputable def stdBasis0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]

private lemma norm_stdBasis0 : ‖stdBasis0‖ = 1 := by
  have hsq : ‖stdBasis0‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]; simp [stdBasis0]
  nlinarith [norm_nonneg stdBasis0]

/-- Explicit sequence of unit quaternions converging to `-1` whose `unitMotionRotOp` norms converge
to `2π ≠ 0`, proving that `unitMotionRotOp` is discontinuous at `-1 : unitary ℍ[ℝ]` (`q₀ = -1`). -/
theorem not_continuousAt_unitMotionRotOp_neg_one :
    ¬ ContinuousAt unitMotionRotOp (-1 : unitary ℍ[ℝ]) := by
  intro hcont
  let θ : ℕ → ℝ := fun n ↦ Real.pi - 1 / ((n : ℝ) + 1)
  have hθ_tendsto : Tendsto θ atTop (𝓝 Real.pi) := by
    simpa [θ] using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let qSeq : ℕ → unitary ℍ[ℝ] := fun n ↦
    ⟨Quaternion.axisAngleQuat stdBasis0 (θ n),
      (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr
        (Quaternion.normSq_axisAngleQuat norm_stdBasis0 (θ n))⟩
  have hval_tendsto : Tendsto (fun n ↦ (qSeq n : ℍ[ℝ])) atTop (𝓝 (-1 : ℍ[ℝ])) := by
    have heq : (fun n ↦ (qSeq n : ℍ[ℝ])) =
        fun n ↦ Quaternion.mkVec (Real.cos (θ n)) (Real.sin (θ n) • stdBasis0) :=
      funext fun n ↦ Quaternion.axisAngleQuat_def stdBasis0 (θ n)
    have hlim :
        Quaternion.mkVec (Real.cos Real.pi) (Real.sin Real.pi • stdBasis0) = (-1 : ℍ[ℝ]) := by
      ext <;> simp [Quaternion.mkVec_def]
    rw [heq, ← hlim]
    simpa [Function.comp_def] using continuous_mkVec.continuousAt.tendsto.comp
      ((Real.continuous_cos.continuousAt.tendsto.comp hθ_tendsto).prodMk_nhds
        ((Real.continuous_sin.continuousAt.tendsto.comp hθ_tendsto).smul_const stdBasis0))
  have hop_tendsto : Tendsto (fun n ↦ ‖unitMotionRotOp (qSeq n)‖) atTop (𝓝 0) := by
    simpa [Function.comp_def, unitMotionRotOp_neg_one] using
      continuous_norm.continuousAt.tendsto.comp
        (hcont.tendsto.comp (tendsto_subtype_rng.mpr hval_tendsto))
  have hop_eq : ∀ n : ℕ, ‖unitMotionRotOp (qSeq n)‖ = 2 * θ n := fun n ↦ by
    have hpos_inv : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hle_one : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hθ_pos : 0 < θ n := by dsimp [θ]; linarith [Real.pi_gt_three]
    have hθ_lt_pi : θ n < Real.pi := by dsimp [θ]; linarith
    have hsin_pos : 0 < Real.sin (θ n) := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
    have hre : (qSeq n : ℍ[ℝ]).re = Real.cos (θ n) := Quaternion.re_axisAngleQuat stdBasis0 (θ n)
    have hre2_ne : (qSeq n : ℍ[ℝ]).re ^ 2 ≠ 1 := by
      rw [hre]
      exact (by nlinarith [Real.cos_sq_add_sin_sq (θ n), sq_pos_of_pos hsin_pos] :
        Real.cos (θ n) ^ 2 < 1).ne
    rw [unitMotionRotOp_def,
      norm_motionRotOp_of_normSq_eq_one (Quaternion.normSq_axisAngleQuat norm_stdBasis0 (θ n)),
      ite_eq_left_iff.mpr (absurd hre2_ne ·), hre, Real.arccos_cos hθ_pos.le hθ_lt_pi.le]
  have hop_tendsto' : Tendsto (fun n ↦ ‖unitMotionRotOp (qSeq n)‖) atTop (𝓝 (2 * Real.pi)) := by
    simp_rw [hop_eq]; exact tendsto_const_nhds.mul hθ_tendsto
  linarith [tendsto_nhds_unique hop_tendsto' hop_tendsto, Real.pi_pos]

/-- Discontinuity of `motionRotOp : ℍ[ℝ] → EuclideanSpace ℝ (Fin 3)` at `-1 : ℍ[ℝ]`. -/
theorem not_continuousAt_motionRotOp_neg_one :
    ¬ ContinuousAt motionRotOp (-1 : ℍ[ℝ]) := fun hcont ↦
  not_continuousAt_unitMotionRotOp_neg_one <|
    ContinuousAt.comp (g := motionRotOp) (f := Subtype.val)
      (by simpa [show ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ]) = -1 from rfl] using hcont)
      continuous_subtype_val.continuousAt

/-- Sharpness of the discontinuity locus on `unitary ℍ[ℝ]`: `unitMotionRotOp` is continuous at
every unit quaternion `q ≠ -1`. -/
theorem continuousAt_unitMotionRotOp {q : unitary ℍ[ℝ]} (hq : q ≠ -1) :
    ContinuousAt unitMotionRotOp q := by
  by_cases hq1 : q = 1
  · subst hq1
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hbound : Continuous (fun q' : unitary ℍ[ℝ] ↦ 2 * Real.arccos (q' : ℍ[ℝ]).re) :=
      continuous_const.mul
        (Real.continuous_arccos.comp (Quaternion.continuous_re.comp continuous_subtype_val))
    rcases Metric.continuousAt_iff.mp hbound.continuousAt ε hε with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun q' hq' ↦ ?_⟩
    have hq'_unit := (Quaternion.mem_unitary_iff_normSq_eq_one _).mp q'.2
    have hnorm_le : ‖unitMotionRotOp q'‖ ≤ 2 * Real.arccos (q' : ℍ[ℝ]).re := by
      rw [unitMotionRotOp_def, norm_motionRotOp_of_normSq_eq_one hq'_unit]
      split_ifs <;> [exact le_rfl; exact mul_nonneg zero_le_two (Real.arccos_nonneg _)]
    have hdist_arc : |2 * Real.arccos (q' : ℍ[ℝ]).re| < ε := by
      simpa [Real.dist_eq] using hball hq'
    rw [unitMotionRotOp_one, dist_zero_right]
    exact lt_of_le_of_lt hnorm_le (lt_of_le_of_lt (le_abs_self _) hdist_arc)
  · have hq_unit := (Quaternion.mem_unitary_iff_normSq_eq_one _).mp q.2
    have hre2_ne : (q : ℍ[ℝ]).re ^ 2 ≠ 1 := fun hsq ↦ by
      rcases sq_eq_one_iff.mp hsq with h | h
      · exact hq1 (Subtype.ext ((re_eq_one_iff_eq_one hq_unit).mp h))
      · exact hq (Subtype.ext ((re_eq_neg_one_iff_eq_neg_one hq_unit).mp h))
    have him_pos : 0 < (q : ℍ[ℝ]).imI ^ 2 + (q : ℍ[ℝ]).imJ ^ 2 + (q : ℍ[ℝ]).imK ^ 2 := by
      rw [(unit_im_sq_eq_one_sub_re_sq hq_unit).1]
      exact sub_pos.mpr (lt_of_le_of_ne (re_sq_le_one_of_normSq_eq_one hq_unit) hre2_ne)
    let f : unitary ℍ[ℝ] → EuclideanSpace ℝ (Fin 3) := fun q' ↦
      ((2 * Real.arccos (q' : ℍ[ℝ]).re) /
        Real.sqrt ((q' : ℍ[ℝ]).imI ^ 2 + (q' : ℍ[ℝ]).imJ ^ 2 + (q' : ℍ[ℝ]).imK ^ 2)) •
        (q' : ℍ[ℝ]).vecPart
    have hf_cont : ContinuousAt f q :=
      (((continuous_const.mul (Real.continuous_arccos.comp
          (Quaternion.continuous_re.comp continuous_subtype_val))).continuousAt.div
        (Real.continuous_sqrt.comp
          ((((Quaternion.continuous_imI.comp continuous_subtype_val).pow 2).add
            ((Quaternion.continuous_imJ.comp continuous_subtype_val).pow 2)).add
            ((Quaternion.continuous_imK.comp continuous_subtype_val).pow 2))).continuousAt
        (Real.sqrt_pos.mpr him_pos).ne').smul
        (continuous_vecPart.comp continuous_subtype_val).continuousAt)
    have hopen : IsOpen {q' : unitary ℍ[ℝ] | (q' : ℍ[ℝ]).re ^ 2 ≠ 1} :=
      isOpen_ne_fun ((Quaternion.continuous_re.comp continuous_subtype_val).pow 2) continuous_const
    refine hf_cont.congr ?_
    filter_upwards [hopen.mem_nhds hre2_ne] with q' hq'
    simp [unitMotionRotOp_def, motionRotOp_def, hq', f]

/-! ### 4. Motion composition `r ⊕ s`, `x ⊙ y`, and collinear cancellation discontinuity -/

/-- Induced rotation addition `r ⊕ s` on three-dimensional rotation vectors, defined by
multiplying their unit quaternions and projecting back via `motionRotOp`. -/
noncomputable def motionRotAdd (r s : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  motionRotOp (motionToQuat r * motionToQuat s)

/-- Explicit definition of `motionRotAdd`. -/
theorem motionRotAdd_def (r s : EuclideanSpace ℝ (Fin 3)) :
    motionRotAdd r s = motionRotOp (motionToQuat r * motionToQuat s) := by rfl

/-- Six-dimensional motion composition `x ⊙ y` on pairs `[r, t]` and `[s, u]`, induced by
augmented unit quaternion (equivalently unit dual quaternion) multiplication `[p, t] * [q, u] =
[p * q, u + R(q)ᵀ t]` followed by `motionRotOp` on the rotation component. -/
noncomputable def motionComp
    (x y : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (motionRotAdd x.1 y.1, y.2 + AugmentedQuaternion.rotTransposeAct (motionToQuat y.1) x.2)

/-- Explicit definition of `motionComp`. -/
theorem motionComp_def (x y : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    motionComp x y =
      (motionRotAdd x.1 y.1, y.2 + AugmentedQuaternion.rotTransposeAct (motionToQuat y.1) x.2) := by
  rfl

@[simp, grind =] theorem motionRotAdd_zero_left {s : EuclideanSpace ℝ (Fin 3)}
    (hs : ‖s‖ < 2 * Real.pi) : motionRotAdd 0 s = s := by
  rw [motionRotAdd_def, motionToQuat_zero, one_mul, motionRotOp_motionToQuat hs]

@[simp, grind =] theorem motionRotAdd_zero_right {r : EuclideanSpace ℝ (Fin 3)}
    (hr : ‖r‖ < 2 * Real.pi) : motionRotAdd r 0 = r := by
  rw [motionRotAdd_def, motionToQuat_zero, mul_one, motionRotOp_motionToQuat hr]

/-- Bridge between `motionComp` and `AugmentedQuaternion` multiplication: multiplying the
augmented unit quaternions of `[r, t]` and `[s, u]` and applying `motionRotOp` to the quaternion
component yields `motionComp (r, t) (s, u)`. -/
theorem motionComp_eq_mul_augmentedQuaternion
    (x y : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    let prod := (⟨motionToQuat x.1, x.2⟩ : AugmentedQuaternion) * ⟨motionToQuat y.1, y.2⟩
    (motionRotOp prod.quat, prod.trans) = motionComp x y := by
  simp [motionComp_def, motionRotAdd_def]

private lemma normSq_mul_motionToQuat (r s : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.normSq (motionToQuat r * motionToQuat s) = 1 := by
  rw [map_mul, normSq_motionToQuat, normSq_motionToQuat, mul_one]

/-- Every induced rotation sum `motionRotAdd r s` lies in the open ball
`Metric.ball 0 (2 * Real.pi)`. -/
theorem norm_motionRotAdd_lt_two_pi (r s : EuclideanSpace ℝ (Fin 3)) :
    ‖motionRotAdd r s‖ < 2 * Real.pi :=
  norm_motionRotOp_lt_two_pi (normSq_mul_motionToQuat r s)

/-- Closed six-dimensional motion composition `x ⊙ y` on `Motion`, with rotation component
`motionRotAdd x.rot y.rot` in `Metric.ball 0 (2 * Real.pi)` and translation component
`y.trans + R(motionToQuat y.rot)ᵀ x.trans`. -/
noncomputable def Motion.comp (x y : Motion) : Motion :=
  ⟨motionRotAdd x.rot y.rot,
    y.trans + AugmentedQuaternion.rotTransposeAct (motionToQuat y.rot) x.trans,
    norm_motionRotAdd_lt_two_pi x.rot y.rot⟩

/-- Explicit definition of `Motion.comp`. -/
theorem Motion.comp_def (x y : Motion) :
    x.comp y =
      ⟨motionRotAdd x.rot y.rot,
        y.trans + AugmentedQuaternion.rotTransposeAct (motionToQuat y.rot) x.trans,
        norm_motionRotAdd_lt_two_pi x.rot y.rot⟩ :=
  Motion.ext rfl rfl

/-- Rotation component `motionRotAdd x.rot y.rot` of `x.comp y`. -/
@[simp, grind =] theorem Motion.comp_rot (x y : Motion) :
    (x.comp y).rot = motionRotAdd x.rot y.rot := by rfl

/-- Translation component `y.trans + R(motionToQuat y.rot)ᵀ x.trans` of `x.comp y`. -/
@[simp, grind =] theorem Motion.comp_trans (x y : Motion) :
    (x.comp y).trans =
      y.trans + AugmentedQuaternion.rotTransposeAct (motionToQuat y.rot) x.trans := by rfl

/-- Away from the antipodal singularity `motionToQuat x.rot * motionToQuat y.rot = -1`,
`motionToUnitDualQuat` maps `Motion.comp` to unit dual quaternion multiplication. -/
theorem motionToUnitDualQuat_comp (x y : Motion)
    (hne : motionToQuat x.rot * motionToQuat y.rot ≠ -1) :
    motionToUnitDualQuat (x.comp y) = motionToUnitDualQuat x * motionToUnitDualQuat y := by
  rw [motionToUnitDualQuat_def, motionToUnitDualQuat_def, motionToUnitDualQuat_def, ← map_mul]
  refine congrArg AugmentedUnitQuaternion.toUnitaryDualQuat ?_
  ext1
  · simp only [motionToAUQ_def, Motion.comp_rot, motionRotAdd_def,
      AugmentedUnitQuaternion.mul_quat]
    exact motionToQuat_motionRotOp
      (by rw [map_mul, normSq_motionToQuat, normSq_motionToQuat, mul_one]) hne
  · rfl

private lemma norm_unit_dir {s : EuclideanSpace ℝ (Fin 3)} (hs0 : s ≠ 0) :
    ‖‖s‖⁻¹ • s‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs0)]

/-- Forward collinear cancellation: for any nonzero rotation vector `s` with `‖s‖ < 2π`, setting
`r := (2π - ‖s‖) • (‖s‖⁻¹ • s)` yields a nonzero vector `r` in `Metric.ball 0 (2 * Real.pi)`
pointing in the same unit direction as `s` such that `motionToQuat r * motionToQuat s = -1` and
`motionRotAdd r s = 0`. -/
theorem collinear_complement_motionRotAdd_eq_zero {s : EuclideanSpace ℝ (Fin 3)}
    (hs0 : s ≠ 0) (hs : ‖s‖ < 2 * Real.pi) :
    let r := (2 * Real.pi - ‖s‖) • (‖s‖⁻¹ • s)
    r ≠ 0 ∧ ‖r‖ < 2 * Real.pi ∧ ‖r‖⁻¹ • r = ‖s‖⁻¹ • s ∧
      motionToQuat r * motionToQuat s = -1 ∧ motionRotAdd r s = 0 := by
  intro r
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hl : ‖‖s‖⁻¹ • s‖ = 1 := norm_unit_dir hs0
  have hθr_pos : 0 < 2 * Real.pi - ‖s‖ := sub_pos.mpr hs
  have hr_norm : ‖r‖ = 2 * Real.pi - ‖s‖ := by
    dsimp [r]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hθr_pos, hl, mul_one]
  have hr_ne : r ≠ 0 := norm_ne_zero_iff.mp (by rw [hr_norm]; exact hθr_pos.ne')
  have hr_quat :
      motionToQuat r = Quaternion.axisAngleQuat (‖s‖⁻¹ • s) ((2 * Real.pi - ‖s‖) / 2) :=
    motionToQuat_axisAngle hl hθr_pos.le
  have hs_quat : motionToQuat s = Quaternion.axisAngleQuat (‖s‖⁻¹ • s) (‖s‖ / 2) := by
    conv_lhs => rw [← smul_inv_smul₀ hs_pos.ne' s]
    exact motionToQuat_axisAngle hl hs_pos.le
  have hprod : motionToQuat r * motionToQuat s = -1 := by
    rw [hr_quat, hs_quat, Quaternion.axisAngleQuat_add hl,
      show (2 * Real.pi - ‖s‖) / 2 + ‖s‖ / 2 = Real.pi by ring]
    ext <;> simp [Quaternion.axisAngleQuat_def, Quaternion.mkVec_def]
  exact ⟨hr_ne, by linarith, by dsimp [r]; rw [hr_norm, inv_smul_smul₀ hθr_pos.ne'], hprod,
    by rw [motionRotAdd_def, hprod, motionRotOp_neg_one]⟩

/-- Converse collinear cancellation classification: if `‖r‖ < 2π`, `‖s‖ < 2π`, `s ≠ 0`,
`‖r‖⁻¹ • r = ‖s‖⁻¹ • s`, and `motionRotAdd r s = 0`, then `r ≠ 0`, `‖r‖ + ‖s‖ = 2π`, and
`motionToQuat r * motionToQuat s = -1`. -/
theorem eq_two_pi_sub_norm_of_collinear_motionRotAdd_eq_zero
    {r s : EuclideanSpace ℝ (Fin 3)} (hr : ‖r‖ < 2 * Real.pi) (hs : ‖s‖ < 2 * Real.pi)
    (hs0 : s ≠ 0) (hdir : ‖r‖⁻¹ • r = ‖s‖⁻¹ • s) (hsum : motionRotAdd r s = 0) :
    r ≠ 0 ∧ ‖r‖ + ‖s‖ = 2 * Real.pi ∧ motionToQuat r * motionToQuat s = -1 := by
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  let l : EuclideanSpace ℝ (Fin 3) := ‖s‖⁻¹ • s
  have hl : ‖l‖ = 1 := norm_unit_dir hs0
  have hr0 : r ≠ 0 := fun h0 ↦ by
    subst h0; have hl0 : (0 : EuclideanSpace ℝ (Fin 3)) = l := by simpa [l] using hdir
    simp [← hl0] at hl
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
  have hr_eq : r = ‖r‖ • l := by
    calc r = ‖r‖ • (‖r‖⁻¹ • r) := (smul_inv_smul₀ hr_pos.ne' r).symm
      _ = ‖r‖ • l := by rw [hdir]
  have hs_eq : s = ‖s‖ • l := (smul_inv_smul₀ hs_pos.ne' s).symm
  have hr_quat : motionToQuat r = Quaternion.axisAngleQuat l (‖r‖ / 2) := by
    conv_lhs => rw [hr_eq]
    exact motionToQuat_axisAngle hl hr_pos.le
  have hs_quat : motionToQuat s = Quaternion.axisAngleQuat l (‖s‖ / 2) := by
    conv_lhs => rw [hs_eq]
    exact motionToQuat_axisAngle hl hs_pos.le
  have hprod_axis :
      motionToQuat r * motionToQuat s = Quaternion.axisAngleQuat l ((‖r‖ + ‖s‖) / 2) := by
    rw [hr_quat, hs_quat, Quaternion.axisAngleQuat_add hl]; congr 1; ring
  have hprod_unit : Quaternion.normSq (motionToQuat r * motionToQuat s) = 1 := by
    rw [map_mul, normSq_motionToQuat, normSq_motionToQuat, mul_one]
  have hprod_pm1 : motionToQuat r * motionToQuat s = 1 ∨ motionToQuat r * motionToQuat s = -1 := by
    by_contra hnot; push Not at hnot
    have hrt := motionToQuat_motionRotOp hprod_unit hnot.2
    rw [← motionRotAdd_def, hsum, motionToQuat_zero] at hrt
    exact hnot.1 hrt.symm
  let φ : ℝ := (‖r‖ + ‖s‖) / 2
  have hφ_pos : 0 < φ := by dsimp [φ]; linarith
  have hφ_lt : φ < 2 * Real.pi := by dsimp [φ]; linarith
  rcases hprod_pm1 with h1 | hm1
  · exfalso
    have hcos1 : Real.cos φ = 1 := by
      simpa [Quaternion.re_axisAngleQuat, φ] using
        congrArg QuaternionAlgebra.re (hprod_axis.symm.trans h1)
    rcases le_or_gt φ Real.pi with hle | hgt
    · have harc := Real.arccos_cos hφ_pos.le hle
      rw [hcos1, Real.arccos_one] at harc; linarith
    · have hcos_sub : Real.cos (2 * Real.pi - φ) = 1 := by
        rw [sub_eq_neg_add, Real.cos_add_two_pi, Real.cos_neg, hcos1]
      have harc := Real.arccos_cos (by linarith : 0 ≤ 2 * Real.pi - φ) (by linarith)
      rw [hcos_sub, Real.arccos_one] at harc; linarith
  · refine ⟨hr0, ?_, hm1⟩
    have hcos_neg1 : Real.cos φ = -1 := by
      simpa [Quaternion.re_axisAngleQuat, φ] using
        congrArg QuaternionAlgebra.re (hprod_axis.symm.trans hm1)
    rcases le_or_gt φ Real.pi with hle | hgt
    · have harc := Real.arccos_cos hφ_pos.le hle
      rw [hcos_neg1, Real.arccos_neg_one] at harc; dsimp [φ] at harc; linarith
    · have hcos_sub : Real.cos (2 * Real.pi - φ) = -1 := by
        rw [sub_eq_neg_add, Real.cos_add_two_pi, Real.cos_neg, hcos_neg1]
      have harc := Real.arccos_cos (by linarith : 0 ≤ 2 * Real.pi - φ) (by linarith)
      rw [hcos_sub, Real.arccos_neg_one] at harc; dsimp [φ] at harc; linarith

/-- Discontinuity within the open motion ball `Metric.ball 0 (2π) ×ˢ Metric.ball 0 (2π)` of
rotation addition `motionRotAdd` (`r ⊕ s`) at every collinear cancelling pair (`r ⊕ s = 0`,
`s ≠ 0`, `r / ‖r‖ = s / ‖s‖`). -/
theorem not_continuousWithinAt_motionRotAdd_of_add_eq_zero
    {r s : EuclideanSpace ℝ (Fin 3)} (hr : ‖r‖ < 2 * Real.pi) (hs : ‖s‖ < 2 * Real.pi)
    (hs0 : s ≠ 0) (hdir : ‖r‖⁻¹ • r = ‖s‖⁻¹ • s) (hsum : motionRotAdd r s = 0) :
    ¬ ContinuousWithinAt
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ motionRotAdd p.1 p.2)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (2 * Real.pi) ×ˢ
          Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (2 * Real.pi))
        (r, s) := by
  rcases eq_two_pi_sub_norm_of_collinear_motionRotAdd_eq_zero hr hs hs0 hdir hsum with
    ⟨hr0, hnorm_sum, _⟩
  intro hcont
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
  let l : EuclideanSpace ℝ (Fin 3) := ‖s‖⁻¹ • s
  have hl : ‖l‖ = 1 := norm_unit_dir hs0
  have hr_eq : r = ‖r‖ • l := by
    calc r = ‖r‖ • (‖r‖⁻¹ • r) := (smul_inv_smul₀ hr_pos.ne' r).symm
      _ = ‖r‖ • l := by rw [hdir]
  have hs_eq : s = ‖s‖ • l := (smul_inv_smul₀ hs_pos.ne' s).symm
  let εSeq : ℕ → ℝ := fun n ↦ ‖r‖ / ((n : ℝ) + 2)
  have hε_tendsto : Tendsto εSeq atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h2 : (fun n : ℕ ↦ ‖r‖ * (1 / (((n + 1 : ℕ) : ℝ) + 1))) = εSeq := by
      ext n; dsimp [εSeq]; push_cast; ring
    rw [← h2, ← mul_zero ‖r‖]; exact tendsto_const_nhds.mul h1
  let rSeq : ℕ → EuclideanSpace ℝ (Fin 3) := fun n ↦ (‖r‖ - εSeq n) • l
  have hrSeq_tendsto : Tendsto rSeq atTop (𝓝 r) := by
    rw [show r = (‖r‖ - 0) • l by rw [sub_zero, ← hr_eq]]
    exact (tendsto_const_nhds.sub hε_tendsto).smul_const l
  have hε_bounds : ∀ n : ℕ, 0 < εSeq n ∧ εSeq n < ‖r‖ := fun n ↦
    ⟨by dsimp [εSeq]; positivity, div_lt_self hr_pos (by linarith)⟩
  have hp_tendsto :
      Tendsto (fun n ↦ (rSeq n, s)) atTop
        (𝓝[Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (2 * Real.pi) ×ˢ
            Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (2 * Real.pi)] (r, s)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hrSeq_tendsto.prodMk_nhds tendsto_const_nhds, Filter.Eventually.of_forall fun n ↦ ?_⟩
    have hrSeq_norm : ‖rSeq n‖ = ‖r‖ - εSeq n := by
      dsimp [rSeq]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (hε_bounds n).2), hl, mul_one]
    exact ⟨mem_ball_zero_iff.mpr (by linarith [(hε_bounds n).1]), mem_ball_zero_iff.mpr hs⟩
  have hnorm_zero : Tendsto (fun n ↦ ‖motionRotAdd (rSeq n) s‖) atTop (𝓝 0) := by
    simpa [Function.comp_def, hsum] using
      continuous_norm.continuousAt.tendsto.comp (hcont.tendsto.comp hp_tendsto)
  have hop_eq : ∀ n : ℕ, ‖motionRotAdd (rSeq n) s‖ = 2 * Real.pi - εSeq n := fun n ↦ by
    have hb := hε_bounds n
    have hr_n_quat : motionToQuat (rSeq n) = Quaternion.axisAngleQuat l ((‖r‖ - εSeq n) / 2) :=
      motionToQuat_axisAngle hl (sub_pos.mpr hb.2).le
    have hs_quat : motionToQuat s = Quaternion.axisAngleQuat l (‖s‖ / 2) := by
      conv_lhs => rw [hs_eq]
      exact motionToQuat_axisAngle hl hs_pos.le
    have hprod_n :
        motionToQuat (rSeq n) * motionToQuat s = motionToQuat ((2 * Real.pi - εSeq n) • l) := by
      rw [hr_n_quat, hs_quat, Quaternion.axisAngleQuat_add hl,
        motionToQuat_axisAngle hl (by linarith [hb.2] : 0 ≤ 2 * Real.pi - εSeq n)]
      congr 1; linarith
    have hvec_lt : ‖(2 * Real.pi - εSeq n) • l‖ < 2 * Real.pi := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hb.2]), hl, mul_one]
      linarith [hb.1]
    rw [motionRotAdd_def, hprod_n, motionRotOp_motionToQuat hvec_lt, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith [hb.2]), hl, mul_one]
  have hnorm_two_pi : Tendsto (fun n ↦ ‖motionRotAdd (rSeq n) s‖) atTop (𝓝 (2 * Real.pi)) := by
    simp_rw [hop_eq]; simpa using tendsto_const_nhds.sub hε_tendsto
  linarith [tendsto_nhds_unique hnorm_two_pi hnorm_zero, Real.pi_pos]

/-- Discontinuity of rotation addition `motionRotAdd` (`r ⊕ s`) at every collinear cancelling pair
(`‖r‖ < 2π`, `‖s‖ < 2π`, `s ≠ 0`, `‖r‖⁻¹ • r = ‖s‖⁻¹ • s`, `motionRotAdd r s = 0`). -/
theorem not_continuousAt_motionRotAdd_of_add_eq_zero
    {r s : EuclideanSpace ℝ (Fin 3)} (hr : ‖r‖ < 2 * Real.pi) (hs : ‖s‖ < 2 * Real.pi)
    (hs0 : s ≠ 0) (hdir : ‖r‖⁻¹ • r = ‖s‖⁻¹ • s) (hsum : motionRotAdd r s = 0) :
    ¬ ContinuousAt
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ motionRotAdd p.1 p.2)
        (r, s) := fun hcont ↦
  not_continuousWithinAt_motionRotAdd_of_add_eq_zero hr hs hs0 hdir hsum hcont.continuousWithinAt

/-- Discontinuity of full six-dimensional motion composition `motionComp` (`x ⊙ y`) at
`((r, t), (s, u))` for all translations `t, u` whenever `r` and `s` are collinear nonzero rotation
vectors in `Metric.ball 0 (2 * Real.pi)` satisfying `motionRotAdd r s = 0`. -/
theorem not_continuousAt_motionComp_of_add_eq_zero
    {r s : EuclideanSpace ℝ (Fin 3)} (hr : ‖r‖ < 2 * Real.pi) (hs : ‖s‖ < 2 * Real.pi)
    (hs0 : s ≠ 0) (hdir : ‖r‖⁻¹ • r = ‖s‖⁻¹ • s) (hsum : motionRotAdd r s = 0)
    (t u : EuclideanSpace ℝ (Fin 3)) :
    ¬ ContinuousAt
        (fun xy : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ×
            (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
          motionComp xy.1 xy.2)
        ((r, t), (s, u)) := by
  intro hcont
  apply not_continuousAt_motionRotAdd_of_add_eq_zero hr hs hs0 hdir hsum
  rw [Metric.continuousAt_iff] at hcont ⊢
  intro ε hε
  rcases hcont ε hε with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun p hp ↦ ?_⟩
  have hdist_in :
      dist ((p.1, t), (p.2, u)) ((r, t), (s, u)) < δ := by
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, dist_self, dist_self,
      max_eq_left dist_nonneg, max_eq_left dist_nonneg]
    rwa [Prod.dist_eq] at hp
  have hdist_out := hball hdist_in
  rw [motionComp_def, motionComp_def, Prod.dist_eq] at hdist_out
  exact lt_of_le_of_lt (le_max_left _ _) hdist_out

/-- Discontinuity of closed motion composition `Motion.comp` directly on `Motion × Motion` at
every collinear cancelling pair (`y.rot ≠ 0`, `‖x.rot‖⁻¹ • x.rot = ‖y.rot‖⁻¹ • y.rot`,
`motionRotAdd x.rot y.rot = 0`). -/
theorem not_continuousAt_motion_comp_of_add_eq_zero (x y : Motion)
    (hy0 : y.rot ≠ 0) (hdir : ‖x.rot‖⁻¹ • x.rot = ‖y.rot‖⁻¹ • y.rot)
    (hsum : motionRotAdd x.rot y.rot = 0) :
    ¬ ContinuousAt (fun p : Motion × Motion ↦ p.1.comp p.2) (x, y) := by
  intro hcont
  apply not_continuousWithinAt_motionRotAdd_of_add_eq_zero
    x.norm_rot_lt y.norm_rot_lt hy0 hdir hsum
  let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 (2 * Real.pi)
  have hxy : (x.rot, y.rot) ∈ B ×ˢ B :=
    ⟨mem_ball_zero_iff.mpr x.norm_rot_lt, mem_ball_zero_iff.mpr y.norm_rot_lt⟩
  let ι : ↑(B ×ˢ B) → Motion × Motion := fun p ↦
    (Motion.homeomorphBallProd.symm (⟨p.1.1, p.2.1⟩, x.trans),
      Motion.homeomorphBallProd.symm (⟨p.1.2, p.2.2⟩, y.trans))
  have hι_cont : Continuous ι :=
    (Motion.homeomorphBallProd.symm.continuous.comp
      (((continuous_fst.comp continuous_subtype_val).subtype_mk fun p ↦ p.2.1).prodMk
        continuous_const)).prodMk
      (Motion.homeomorphBallProd.symm.continuous.comp
        (((continuous_snd.comp continuous_subtype_val).subtype_mk fun p ↦ p.2.2).prodMk
          continuous_const))
  have hι_eq : ι ⟨(x.rot, y.rot), hxy⟩ = (x, y) := by
    ext <;> rfl
  have h1 : ContinuousAt (fun p : Motion × Motion ↦ (p.1.comp p.2).rot) (x, y) :=
    Motion.continuous_rot.continuousAt.comp hcont
  have h2 : ContinuousAt (fun p : Motion × Motion ↦ (p.1.comp p.2).rot)
      (ι ⟨(x.rot, y.rot), hxy⟩) := by
    rwa [hι_eq]
  have hcomp_cont :
      ContinuousAt (fun p : ↑(B ×ˢ B) ↦ motionRotAdd p.1.1 p.1.2) ⟨(x.rot, y.rot), hxy⟩ := by
    simpa [Function.comp_def, ι] using h2.comp hι_cont.continuousAt
  rw [ContinuousWithinAt, nhdsWithin_eq_map_subtype_coe hxy, tendsto_map'_iff]
  exact hcomp_cont.tendsto

/-- Concrete witness `r = s = π • e₀` of collinear rotation vectors in `Metric.ball 0 (2 * Real.pi)`
with `s ≠ 0`, `‖r‖⁻¹ • r = ‖s‖⁻¹ • s`, `motionRotAdd r s = 0`, and discontinuity of
`motionRotAdd` at `(r, s)`. -/
theorem not_continuousAt_motionRotAdd_pi_e0 :
    let v : EuclideanSpace ℝ (Fin 3) := Real.pi • WithLp.toLp 2 ![1, 0, 0]
    v ≠ 0 ∧ ‖v‖ < 2 * Real.pi ∧ motionRotAdd v v = 0 ∧
      ¬ ContinuousAt
          (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ motionRotAdd p.1 p.2)
          (v, v) := by
  intro v
  have hv_norm : ‖v‖ = Real.pi := by
    change ‖Real.pi • stdBasis0‖ = Real.pi
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_stdBasis0, mul_one]
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv_norm]; exact Real.pi_pos.ne')
  have hv_lt : ‖v‖ < 2 * Real.pi := by rw [hv_norm]; linarith [Real.pi_pos]
  have hsum : motionRotAdd v v = 0 := by
    have hcomp := (collinear_complement_motionRotAdd_eq_zero hv_ne hv_lt).2.2.2.2
    rwa [hv_norm, show 2 * Real.pi - Real.pi = Real.pi by ring,
      smul_inv_smul₀ Real.pi_pos.ne'] at hcomp
  exact ⟨hv_ne, hv_lt, hsum,
    not_continuousAt_motionRotAdd_of_add_eq_zero hv_lt hv_lt hv_ne rfl hsum⟩

end Papers.arxiv_2301_03174

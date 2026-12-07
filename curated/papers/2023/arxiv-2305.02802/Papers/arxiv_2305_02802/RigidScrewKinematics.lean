module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Kenwright, "Dual-Quaternion
   Fourier Transform", arXiv:2305.02802 (v1), https://arxiv.org/abs/2305.02802. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02802.DualQuaternionAlgebra
public import PaperLib.Algebra.Quaternion.SpatialRotation
public import PaperLib.Algebra.Quaternion.AttitudeRotation
public import PaperLib.Algebra.Quaternion.RigidScrew

/-!
# 3D Rigid-Body Kinematics, Plücker Screw Coordinates, and Screw Exponentials

This module formalizes 3D rigid-body transformations, Plücker line and screw coordinates,
Mozzi–Chasles screw exponentials, and inverse screw-parameter / logarithm extraction over
`DualNumber ℍ[ℝ]` and `EuclideanSpace ℝ (Fin 3)` from `arXiv:2305.02802v1` (Section 3.3,
Equations (10)–(11) and Footnote 1) under standard Lean axioms.

It builds directly on `Quaternion.mkVec`, `Quaternion.vecPart`, `Quaternion.ofVec`, and
`Quaternion.rotateVec` from `PaperLib.Algebra.Quaternion.SpatialRotation`, bridges to
`Quaternion.toSO3Hom` from `PaperLib.Algebra.Quaternion.AttitudeRotation`, and bridges to
`QuaternionAlgebra.pointEmbed`, `QuaternionAlgebra.screwAct`, `QuaternionAlgebra.screwParamEquiv`,
and `QuaternionAlgebra.screwSemidirectMulEquiv` from `PaperLib.Algebra.Quaternion.RigidScrew`.

## Main declarations

* `pointDualQuat`, `pointDualQuat_eq_pointEmbed`, `rigidDualQuat`, `isUnitDualQuat_rigidDualQuat`,
  `rigidDualQuat_eq_screwParamEquiv`, `rotateVec_eq_toSO3Hom_mulVec`, `rigidDualQuat_mul`,
  `rigidDualQuat_transform_point_combinedConj`, `rigidDualQuat_transform_point_via_screwAct`:
  affine 3D point embedding `1 + ε v`, rigid-body dual quaternions `r + (1 / 2) ε (t * r)`,
  bridges to `SO(3)` and `unitary ℍ[ℝ[ε]]`, semidirect composition law, and rigid transformation
  via `combinedConj`.
* `rigidDualQuat_mul_point_mul_inv`, `exists_unitDualQuat_inv_action_drops_translation`,
  `exists_unitDualQuat_dualConj_not_point`: formal counterexamples for Equation (10) and Footnote 1
  showing why literal inversion `ζ⁻¹` drops translation and `dualConj` can leave the point locus.
* `pluckerMoment`, `pluckerClosestPoint`, `screwAxis`, `isPureDualQuat_screwAxis`,
  `isUnitDualQuat_screwAxis_pluckerMoment`, `screwDualQuat`, `screwDualQuat_eq_inl_add_inr`,
  `screwDualQuat_pluckerMoment_eq_rigidDualQuat`: Plücker line coordinates `(l, m = p × l)`,
  closest point to the origin `l × m`, pure unit screw axes `l + ε m`, and closed-form
  Mozzi–Chasles screw exponentials `exp (((θ + ε d) / 2) * (l + ε m))`.
* `exp_inr_ofVec`, `exists_screwParams_of_isUnitDualQuat`, `exists_exp_eq_of_isUnitDualQuat`:
  pure-translation exponential, full three-branch inverse screw-parameter extraction (including
  the zero-angle pure-translation branch `θ = 0` and half-turn branch `θ = 2π`), and surjectivity
  of `NormedSpace.exp` from pure dual quaternions onto unit dual quaternions.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_02802

open scoped Matrix Quaternion RealInnerProductSpace

/-! ### 1. 3D Point and Rigid-Body Dual Quaternions -/

private lemma normSq_eq_one_of_norm_eq_one {r : ℍ[ℝ]} (hr : ‖r‖ = 1) :
    Quaternion.normSq r = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self, hr, mul_one]

private lemma mul_star_self_eq_one_of_norm_eq_one {r : ℍ[ℝ]} (hr : ‖r‖ = 1) :
    r * star r = 1 := by
  rw [Quaternion.self_mul_star, normSq_eq_one_of_norm_eq_one hr, Quaternion.coe_one]

private lemma star_mul_self_eq_one_of_norm_eq_one {r : ℍ[ℝ]} (hr : ‖r‖ = 1) :
    star r * r = 1 := by
  rw [Quaternion.star_mul_self, normSq_eq_one_of_norm_eq_one hr, Quaternion.coe_one]

/-- Every real quaternion of unit Euclidean norm belongs to `unitary ℍ[ℝ]`. -/
theorem mem_unitary_of_norm_eq_one {r : ℍ[ℝ]} (hr : ‖r‖ = 1) : r ∈ unitary ℍ[ℝ] :=
  (Quaternion.mem_unitary_iff_normSq_eq_one r).mpr (normSq_eq_one_of_norm_eq_one hr)

private lemma inner_eq_dotProduct (x y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ x y = WithLp.ofLp x ⬝ᵥ WithLp.ofLp y := by
  rw [PiLp.inner_apply, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]

private lemma inner_quat_eq_re_add_inner_vecPart (p q : ℍ[ℝ]) :
    inner ℝ p q = p.re * q.re + inner ℝ (Quaternion.vecPart p) (Quaternion.vecPart q) := by
  rw [Quaternion.inner_def, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Quaternion.vecPart_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    RCLike.inner_apply, starRingEnd_apply, star_trivial, Quaternion.re_mul, Quaternion.re_star,
    QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
  ring

private lemma inner_ofVec (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (Quaternion.ofVec u) (Quaternion.ofVec v) = inner ℝ u v := by
  rw [inner_quat_eq_re_add_inner_vecPart, Quaternion.re_ofVec, zero_mul, zero_add,
    Quaternion.vecPart_ofVec, Quaternion.vecPart_ofVec]

private lemma norm_ofVec (v : EuclideanSpace ℝ (Fin 3)) :
    ‖Quaternion.ofVec v‖ = ‖v‖ := by
  have hsq : ‖Quaternion.ofVec v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_ofVec]
  nlinarith [norm_nonneg (Quaternion.ofVec v), norm_nonneg v]

private lemma mkVec_re_vecPart_eq_coe_add_ofVec (q : ℍ[ℝ]) :
    q = (q.re : ℍ[ℝ]) + Quaternion.ofVec (Quaternion.vecPart q) := by
  ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, Quaternion.vecPart_def]

private lemma norm_vecPart_eq_norm_im (q : ℍ[ℝ]) :
    ‖Quaternion.vecPart q‖ = ‖q.im‖ := by
  rw [← norm_ofVec]
  congr 1
  ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, Quaternion.vecPart_def]

private lemma norm_sq_add_norm_im_sq (q : ℍ[ℝ]) :
    q.re ^ 2 + ‖q.im‖ ^ 2 = ‖q‖ ^ 2 := by
  have h1 : ‖q‖ ^ 2 = Quaternion.normSq q := by
    rw [sq, Quaternion.normSq_eq_norm_mul_self]
  have h2 : ‖q.im‖ ^ 2 = Quaternion.normSq q.im := by
    rw [sq, Quaternion.normSq_eq_norm_mul_self]
  rw [h1, h2, Quaternion.normSq_def', Quaternion.normSq_def']
  simp
  ring

private lemma ofVec_eq_pureOfVec (v : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.ofVec v = Quaternion.pureOfVec (WithLp.ofLp v) := by
  ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, Quaternion.pureOfVec_def]

private lemma ofVec_sub (u v : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.ofVec (u - v) = Quaternion.ofVec u - Quaternion.ofVec v := by
  ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def]

private lemma vecPart_eq_zero_of_im_eq_zero {q : ℍ[ℝ]} (him : q.im = 0) :
    Quaternion.vecPart q = 0 := by
  have hI : q.imI = 0 := by simpa using congrArg QuaternionAlgebra.imI him
  have hJ : q.imJ = 0 := by simpa using congrArg QuaternionAlgebra.imJ him
  have hK : q.imK = 0 := by simpa using congrArg QuaternionAlgebra.imK him
  ext i
  fin_cases i <;> simp [Quaternion.vecPart_def, hI, hJ, hK]

/-- Affine dual-quaternion embedding `1 + ε v` of a 3D Euclidean point
`v : EuclideanSpace ℝ (Fin 3)` into `DualNumber ℍ[ℝ]`. -/
def pointDualQuat (v : EuclideanSpace ℝ (Fin 3)) : DualNumber ℍ[ℝ] :=
  1 + TrivSqZeroExt.inr (Quaternion.ofVec v)

/-- Unfolding equation for `pointDualQuat`. -/
theorem pointDualQuat_def (v : EuclideanSpace ℝ (Fin 3)) :
    pointDualQuat v = 1 + TrivSqZeroExt.inr (Quaternion.ofVec v) := by rfl

/-- Primal quaternion part of `pointDualQuat v` is `1`. -/
@[simp, grind =]
theorem fst_pointDualQuat (v : EuclideanSpace ℝ (Fin 3)) : (pointDualQuat v).fst = 1 := by
  simp [pointDualQuat]

/-- Dual quaternion part of `pointDualQuat v` is `Quaternion.ofVec v`. -/
@[simp, grind =]
theorem snd_pointDualQuat (v : EuclideanSpace ℝ (Fin 3)) :
    (pointDualQuat v).snd = Quaternion.ofVec v := by
  simp [pointDualQuat]

/-- `pointDualQuat` is injective on `EuclideanSpace ℝ (Fin 3)`. -/
theorem pointDualQuat_injective : Function.Injective pointDualQuat := by
  intro u v huv
  exact Quaternion.ofVec_inj.mp (by simpa using congrArg TrivSqZeroExt.snd huv)

/-- Bridge relating `pointDualQuat v` via `Quaternion.dualNumberEquiv` to
`QuaternionAlgebra.pointEmbed (-1 : ℝ) (-1)` from `PaperLib.Algebra.Quaternion.RigidScrew`. -/
theorem pointDualQuat_eq_pointEmbed (v : EuclideanSpace ℝ (Fin 3)) :
    pointDualQuat v =
      let p := QuaternionAlgebra.pointEmbed (-1 : ℝ) (-1)
        ⟨Quaternion.ofVec v, Quaternion.re_ofVec v⟩
      Quaternion.dualNumberEquiv ⟨p.re, p.imI, p.imJ, p.imK⟩ := by
  dsimp only
  set p := QuaternionAlgebra.pointEmbed (-1 : ℝ) (-1)
    ⟨Quaternion.ofVec v, Quaternion.re_ofVec v⟩
  have hp := QuaternionAlgebra.dualNumberEquivTwoParams_pointEmbed
    (a := (-1 : ℝ)) (b := (-1 : ℝ)) ⟨Quaternion.ofVec v, Quaternion.re_ofVec v⟩
  have hfst : (⟨p.re.fst, p.imI.fst, p.imJ.fst, p.imK.fst⟩ : ℍ[ℝ]) = 1 := by
    rw [← QuaternionAlgebra.fst_dualNumberEquivTwoParams (a := (-1 : ℝ)) (b := (-1 : ℝ)) p, hp]
    simp
  have hsnd : (⟨p.re.snd, p.imI.snd, p.imJ.snd, p.imK.snd⟩ : ℍ[ℝ]) = Quaternion.ofVec v := by
    rw [← QuaternionAlgebra.snd_dualNumberEquivTwoParams (a := (-1 : ℝ)) (b := (-1 : ℝ)) p, hp]
    simp
  rw [dualNumberEquiv_eq_inl_add_mul_eps, hfst, hsnd]
  ext1 <;> simp

/-- Rigid-body unit dual quaternion `r + (1 / 2) ε (t * r)` encoding rotation `r` and 3D
translation `t : EuclideanSpace ℝ (Fin 3)`. -/
def rigidDualQuat (r : ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) : DualNumber ℍ[ℝ] :=
  TrivSqZeroExt.inl r + TrivSqZeroExt.inr ((1 / 2 : ℝ) • (Quaternion.ofVec t * r))

/-- Unfolding equation for `rigidDualQuat`. -/
theorem rigidDualQuat_def (r : ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) :
    rigidDualQuat r t =
      TrivSqZeroExt.inl r + TrivSqZeroExt.inr ((1 / 2 : ℝ) • (Quaternion.ofVec t * r)) := by
  rfl

/-- Primal (rotational) quaternion part of `rigidDualQuat r t`. -/
@[simp, grind =]
theorem fst_rigidDualQuat (r : ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) :
    (rigidDualQuat r t).fst = r := by
  simp [rigidDualQuat]

/-- Dual (translational) quaternion part of `rigidDualQuat r t`. -/
@[simp, grind =]
theorem snd_rigidDualQuat (r : ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) :
    (rigidDualQuat r t).snd = (1 / 2 : ℝ) • (Quaternion.ofVec t * r) := by
  simp [rigidDualQuat]

/-- Every rigid-body dual quaternion `rigidDualQuat r t` with `‖r‖ = 1` is a unit dual
quaternion. -/
theorem isUnitDualQuat_rigidDualQuat {r : ℍ[ℝ]} (hr : ‖r‖ = 1)
    (t : EuclideanSpace ℝ (Fin 3)) : IsUnitDualQuat (rigidDualQuat r t) := by
  rw [isUnitDualQuat_iff_norm_and_inner, fst_rigidDualQuat, snd_rigidDualQuat]
  refine ⟨hr, ?_⟩
  rw [Quaternion.inner_def, QuaternionAlgebra.star_smul, star_mul, Quaternion.star_ofVec,
    mul_smul_comm, ← mul_assoc, mul_star_self_eq_one_of_norm_eq_one hr, one_mul]
  simp only [smul_neg, Quaternion.re_neg, Quaternion.re_smul, Quaternion.re_ofVec, smul_zero,
    neg_zero]

/-- Bridge relating `rigidDualQuat r t` (for `‖r‖ = 1`) via `Quaternion.dualNumberEquiv` to
`QuaternionAlgebra.screwParamEquiv (-1 : ℝ) (-1)` and
`QuaternionAlgebra.screwSemidirectMulEquiv (-1 : ℝ) (-1)` from
`PaperLib.Algebra.Quaternion.RigidScrew`. -/
theorem rigidDualQuat_eq_screwParamEquiv {r : ℍ[ℝ]} (hr : ‖r‖ = 1)
    (t : EuclideanSpace ℝ (Fin 3)) :
    let r' : unitary ℍ[ℝ, (-1 : ℝ), (-1 : ℝ)] := ⟨r, mem_unitary_of_norm_eq_one hr⟩
    let t' : LinearMap.ker (QuaternionAlgebra.reₗ (-1 : ℝ) (0 : ℝ) (-1)) :=
      ⟨Quaternion.ofVec t, Quaternion.re_ofVec t⟩
    let q₁ := (QuaternionAlgebra.screwParamEquiv (-1 : ℝ) (-1) (r', t')).val
    let q₂ := (QuaternionAlgebra.screwSemidirectMulEquiv (-1 : ℝ) (-1)
      ⟨Multiplicative.ofAdd t', r'⟩).val
    rigidDualQuat r t = Quaternion.dualNumberEquiv ⟨q₁.re, q₁.imI, q₁.imJ, q₁.imK⟩ ∧
      rigidDualQuat r t = Quaternion.dualNumberEquiv ⟨q₂.re, q₂.imI, q₂.imJ, q₂.imK⟩ := by
  dsimp only
  set r' : unitary ℍ[ℝ, (-1 : ℝ), (-1 : ℝ)] := ⟨r, mem_unitary_of_norm_eq_one hr⟩
  set t' : LinearMap.ker (QuaternionAlgebra.reₗ (-1 : ℝ) (0 : ℝ) (-1)) :=
    ⟨Quaternion.ofVec t, Quaternion.re_ofVec t⟩
  set q₁ := (QuaternionAlgebra.screwParamEquiv (-1 : ℝ) (-1) (r', t')).val
  have hq : QuaternionAlgebra.dualNumberEquivTwoParams (-1 : ℝ) (-1) q₁ =
      rigidDualQuat r t := by
    rw [QuaternionAlgebra.dualNumberEquivTwoParams_screwParamEquiv]
    change TrivSqZeroExt.inl r + TrivSqZeroExt.inr (⅟(2 : ℝ) • (Quaternion.ofVec t * r)) =
      rigidDualQuat r t
    rw [invOf_eq_inv, rigidDualQuat_def, one_div]
  have hfst : (⟨q₁.re.fst, q₁.imI.fst, q₁.imJ.fst, q₁.imK.fst⟩ : ℍ[ℝ]) = r := by
    rw [← QuaternionAlgebra.fst_dualNumberEquivTwoParams (a := (-1 : ℝ)) (b := (-1 : ℝ)) q₁, hq,
      fst_rigidDualQuat]
  have hsnd : (⟨q₁.re.snd, q₁.imI.snd, q₁.imJ.snd, q₁.imK.snd⟩ : ℍ[ℝ]) =
      (1 / 2 : ℝ) • (Quaternion.ofVec t * r) := by
    rw [← QuaternionAlgebra.snd_dualNumberEquivTwoParams (a := (-1 : ℝ)) (b := (-1 : ℝ)) q₁, hq,
      snd_rigidDualQuat]
  have hbridge :
      rigidDualQuat r t = Quaternion.dualNumberEquiv ⟨q₁.re, q₁.imI, q₁.imJ, q₁.imK⟩ := by
    rw [dualNumberEquiv_eq_inl_add_mul_eps, hfst, hsnd]
    ext1 <;> simp
  have hsemi :
      (QuaternionAlgebra.screwSemidirectMulEquiv (-1 : ℝ) (-1)
        ⟨Multiplicative.ofAdd t', r'⟩).val = q₁ := by
    rw [QuaternionAlgebra.screwSemidirectMulEquiv_apply, toAdd_ofAdd]
  exact ⟨hbridge, hsemi ▸ hbridge⟩

/-- Bridge relating `Quaternion.rotateVec r v` (for `hr : r ∈ unitary ℍ[ℝ]`) to the `SO(3)`
matrix action `Quaternion.toSO3Hom ⟨r, hr⟩` from
`PaperLib.Algebra.Quaternion.AttitudeRotation`. -/
theorem rotateVec_eq_toSO3Hom_mulVec {r : ℍ[ℝ]} (hr : r ∈ unitary ℍ[ℝ])
    (v : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.rotateVec r v =
      WithLp.toLp 2
        ((Quaternion.toSO3Hom ⟨r, hr⟩ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ WithLp.ofLp v) := by
  rw [Quaternion.toSO3Hom_def]
  have hpure := Quaternion.pureOfVec_rotMatrix_mulVec r (WithLp.ofLp v)
  rw [← ofVec_eq_pureOfVec, ← ofVec_eq_pureOfVec, ← Quaternion.ofVec_rotateVec r v] at hpure
  have hv := Quaternion.ofVec_inj.mp hpure.symm
  simpa using hv

/-- Semidirect composition law for rigid-body dual quaternions:
`rigidDualQuat r₁ t₁ * rigidDualQuat r₂ t₂ = rigidDualQuat (r₁ * r₂) (rotateVec r₁ t₂ + t₁)`. -/
theorem rigidDualQuat_mul {r₁ r₂ : ℍ[ℝ]} (hr₁ : ‖r₁‖ = 1)
    (t₁ t₂ : EuclideanSpace ℝ (Fin 3)) :
    rigidDualQuat r₁ t₁ * rigidDualQuat r₂ t₂ =
      rigidDualQuat (r₁ * r₂) (Quaternion.rotateVec r₁ t₂ + t₁) := by
  ext1
  · simp
  · simp only [DualNumber.snd_mul, fst_rigidDualQuat, snd_rigidDualQuat, Quaternion.ofVec_add,
      add_mul]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add]
    congr 1
    have h1 : r₁ * (Quaternion.ofVec t₂ * r₂) =
        Quaternion.ofVec (Quaternion.rotateVec r₁ t₂) * (r₁ * r₂) := by
      rw [Quaternion.ofVec_rotateVec r₁ t₂]
      calc
        r₁ * (Quaternion.ofVec t₂ * r₂)
            = r₁ * Quaternion.ofVec t₂ * 1 * r₂ := by simp only [mul_assoc, mul_one]
        _ = r₁ * Quaternion.ofVec t₂ * (star r₁ * r₁) * r₂ := by
              rw [star_mul_self_eq_one_of_norm_eq_one hr₁]
        _ = (r₁ * Quaternion.ofVec t₂ * star r₁) * (r₁ * r₂) := by
              simp only [mul_assoc]
    rw [h1, mul_assoc]

/-- Rigid-body point transformation via the third (combined) conjugate `combinedConj`:
for `‖r‖ = 1`, `rigidDualQuat r t * pointDualQuat v * combinedConj (rigidDualQuat r t) =
pointDualQuat (Quaternion.rotateVec r v + t)`. -/
theorem rigidDualQuat_transform_point_combinedConj {r : ℍ[ℝ]} (hr : ‖r‖ = 1)
    (t v : EuclideanSpace ℝ (Fin 3)) :
    rigidDualQuat r t * pointDualQuat v * combinedConj (rigidDualQuat r t) =
      pointDualQuat (Quaternion.rotateVec r v + t) := by
  have hrstar : r * star r = 1 := mul_star_self_eq_one_of_norm_eq_one hr
  have hstar_tr : star ((1 / 2 : ℝ) • (Quaternion.ofVec t * r)) =
      (1 / 2 : ℝ) • (star r * (-Quaternion.ofVec t)) := by
    rw [QuaternionAlgebra.star_smul, star_mul, Quaternion.star_ofVec]
  ext1
  · simp [hrstar]
  · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_mul, fst_rigidDualQuat, snd_rigidDualQuat,
      fst_pointDualQuat, snd_pointDualQuat, fst_combinedConj, snd_combinedConj, mul_one,
      hstar_tr, Quaternion.ofVec_add]
    rw [mul_neg, Algebra.mul_smul_comm, ← mul_assoc, hrstar, one_mul, smul_neg, neg_neg, add_mul,
      Algebra.smul_mul_assoc, mul_assoc (Quaternion.ofVec t) r (star r), hrstar, mul_one,
      ← Quaternion.ofVec_rotateVec r v]
    have hhalf : (1 / 2 : ℝ) • Quaternion.ofVec t + (1 / 2 : ℝ) • Quaternion.ofVec t =
        Quaternion.ofVec t := by
      rw [← add_smul]
      norm_num
    calc
      (1 / 2 : ℝ) • Quaternion.ofVec t +
          (Quaternion.ofVec (Quaternion.rotateVec r v) +
            (1 / 2 : ℝ) • Quaternion.ofVec t)
          = Quaternion.ofVec (Quaternion.rotateVec r v) +
              ((1 / 2 : ℝ) • Quaternion.ofVec t + (1 / 2 : ℝ) • Quaternion.ofVec t) := by
            abel
      _ = Quaternion.ofVec (Quaternion.rotateVec r v) + Quaternion.ofVec t := by rw [hhalf]

/-- Bridge connecting the rigid-body transformation `rigidDualQuat_transform_point_combinedConj`
to `QuaternionAlgebra.pointEmbed_screwAct` and `QuaternionAlgebra.screwAct_screwParamEquiv`
from `PaperLib.Algebra.Quaternion.RigidScrew`. -/
theorem rigidDualQuat_transform_point_via_screwAct {r : ℍ[ℝ]} (hr : ‖r‖ = 1)
    (t v : EuclideanSpace ℝ (Fin 3)) :
    let r' : unitary ℍ[ℝ, (-1 : ℝ), (-1 : ℝ)] := ⟨r, mem_unitary_of_norm_eq_one hr⟩
    let t' : LinearMap.ker (QuaternionAlgebra.reₗ (-1 : ℝ) (0 : ℝ) (-1)) :=
      ⟨Quaternion.ofVec t, Quaternion.re_ofVec t⟩
    let v' : LinearMap.ker (QuaternionAlgebra.reₗ (-1 : ℝ) (0 : ℝ) (-1)) :=
      ⟨Quaternion.ofVec v, Quaternion.re_ofVec v⟩
    let q := QuaternionAlgebra.screwParamEquiv (-1 : ℝ) (-1) (r', t')
    (QuaternionAlgebra.screwAct (-1 : ℝ) (-1) q v' : ℍ[ℝ]) =
        Quaternion.ofVec (Quaternion.rotateVec r v + t) ∧
      rigidDualQuat r t * pointDualQuat v * combinedConj (rigidDualQuat r t) =
        let res := q.val * QuaternionAlgebra.pointEmbed (-1 : ℝ) (-1) v' *
          QuaternionAlgebra.screwStarTwoParams (-1 : ℝ) (-1) q.val
        Quaternion.dualNumberEquiv ⟨res.re, res.imI, res.imJ, res.imK⟩ := by
  dsimp only
  set r' : unitary ℍ[ℝ, (-1 : ℝ), (-1 : ℝ)] := ⟨r, mem_unitary_of_norm_eq_one hr⟩
  set t' : LinearMap.ker (QuaternionAlgebra.reₗ (-1 : ℝ) (0 : ℝ) (-1)) :=
    ⟨Quaternion.ofVec t, Quaternion.re_ofVec t⟩
  set v' : LinearMap.ker (QuaternionAlgebra.reₗ (-1 : ℝ) (0 : ℝ) (-1)) :=
    ⟨Quaternion.ofVec v, Quaternion.re_ofVec v⟩
  set q := QuaternionAlgebra.screwParamEquiv (-1 : ℝ) (-1) (r', t')
  have hact : (QuaternionAlgebra.screwAct (-1 : ℝ) (-1) q v' : ℍ[ℝ]) =
      Quaternion.ofVec (Quaternion.rotateVec r v + t) := by
    rw [QuaternionAlgebra.screwAct_screwParamEquiv, Submodule.coe_add,
      QuaternionAlgebra.coe_unitaryConjLinearEquiv]
    change r * Quaternion.ofVec v * star r + Quaternion.ofVec t =
      Quaternion.ofVec (Quaternion.rotateVec r v + t)
    rw [← Quaternion.ofVec_rotateVec r v, Quaternion.ofVec_add]
  refine ⟨hact, ?_⟩
  rw [rigidDualQuat_transform_point_combinedConj hr t v,
    QuaternionAlgebra.pointEmbed_screwAct q v']
  set res := QuaternionAlgebra.pointEmbed (-1 : ℝ) (-1)
    (QuaternionAlgebra.screwAct (-1 : ℝ) (-1) q v')
  have hp := QuaternionAlgebra.dualNumberEquivTwoParams_pointEmbed
    (a := (-1 : ℝ)) (b := (-1 : ℝ)) (QuaternionAlgebra.screwAct (-1 : ℝ) (-1) q v')
  have hfst : (⟨res.re.fst, res.imI.fst, res.imJ.fst, res.imK.fst⟩ : ℍ[ℝ]) = 1 := by
    rw [← QuaternionAlgebra.fst_dualNumberEquivTwoParams (a := (-1 : ℝ)) (b := (-1 : ℝ)) res, hp]
    simp
  have hsnd : (⟨res.re.snd, res.imI.snd, res.imJ.snd, res.imK.snd⟩ : ℍ[ℝ]) =
      Quaternion.ofVec (Quaternion.rotateVec r v + t) := by
    rw [← QuaternionAlgebra.snd_dualNumberEquivTwoParams (a := (-1 : ℝ)) (b := (-1 : ℝ)) res, hp,
      hact]
    simp
  rw [dualNumberEquiv_eq_inl_add_mul_eps, hfst, hsnd]
  ext1 <;> simp

/-- Using the literal inverse `(rigidDualQuat r t)⁻¹` (`= quatConj (rigidDualQuat r t)`)
in `ζ * pointDualQuat v * ζ⁻¹` cancels the translation `t` completely and yields
`pointDualQuat (Quaternion.rotateVec r v)`. -/
theorem rigidDualQuat_mul_point_mul_inv {r : ℍ[ℝ]} (hr : ‖r‖ = 1)
    (t v : EuclideanSpace ℝ (Fin 3)) :
    rigidDualQuat r t * pointDualQuat v * (rigidDualQuat r t)⁻¹ =
      pointDualQuat (Quaternion.rotateVec r v) := by
  have hrstar : r * star r = 1 := mul_star_self_eq_one_of_norm_eq_one hr
  have hinv : (rigidDualQuat r t)⁻¹ = quatConj (rigidDualQuat r t) :=
    (isUnitDualQuat_rigidDualQuat hr t).inv_eq_quatConj
  have hstar_tr : star ((1 / 2 : ℝ) • (Quaternion.ofVec t * r)) =
      (1 / 2 : ℝ) • (star r * (-Quaternion.ofVec t)) := by
    rw [QuaternionAlgebra.star_smul, star_mul, Quaternion.star_ofVec]
  rw [hinv]
  ext1
  · simp [hrstar]
  · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_mul, fst_rigidDualQuat, snd_rigidDualQuat,
      fst_pointDualQuat, snd_pointDualQuat, fst_quatConj, snd_quatConj, mul_one, hstar_tr]
    rw [Algebra.mul_smul_comm, ← mul_assoc, hrstar, one_mul, smul_neg, add_mul,
      Algebra.smul_mul_assoc, mul_assoc (Quaternion.ofVec t) r (star r), hrstar, mul_one,
      ← Quaternion.ofVec_rotateVec r v]
    abel

/-- Counterexample to Equation (10) (`\label{eq:dqtransf}`): there exists a unit dual
quaternion `ζ = rigidDualQuat 1 t` with nonzero translation `t ≠ 0` such that
`ζ * pointDualQuat v * ζ⁻¹ = pointDualQuat v ≠ pointDualQuat (v + t)` for every point `v`. -/
theorem exists_unitDualQuat_inv_action_drops_translation :
    ∃ (ζ : DualNumber ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)),
      IsUnitDualQuat ζ ∧ t ≠ 0 ∧
        ∀ v : EuclideanSpace ℝ (Fin 3),
          ζ * pointDualQuat v * ζ⁻¹ = pointDualQuat v ∧
            ζ * pointDualQuat v * ζ⁻¹ ≠ pointDualQuat (v + t) := by
  let t : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  refine ⟨rigidDualQuat 1 t, t, isUnitDualQuat_rigidDualQuat norm_one t, ?_, fun v ↦ ?_⟩
  · intro ht0
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) ht0
    norm_num [t] at h0
  · have hact : rigidDualQuat 1 t * pointDualQuat v * (rigidDualQuat 1 t)⁻¹ = pointDualQuat v := by
      rw [rigidDualQuat_mul_point_mul_inv norm_one t v, Quaternion.rotateVec_one]
    refine ⟨hact, fun heq ↦ ?_⟩
    rw [hact] at heq
    have hv : v = v + t := pointDualQuat_injective heq
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hv
    norm_num [t] at h0

/-- Counterexample to Footnote 1 of `arXiv:2305.02802v1`: using the second dual-quaternion
conjugate `dualConj ζ` in `ζ * pointDualQuat v * dualConj ζ` can leave the affine point locus
`{pointDualQuat v' | v' : EuclideanSpace ℝ (Fin 3)}` (for instance at `r = i`, where
`(ζ * pointDualQuat v * dualConj ζ).fst = -1 ≠ 1`). -/
theorem exists_unitDualQuat_dualConj_not_point :
    ∃ (ζ : DualNumber ℍ[ℝ]) (v : EuclideanSpace ℝ (Fin 3)),
      IsUnitDualQuat ζ ∧
        ∀ v' : EuclideanSpace ℝ (Fin 3),
          ζ * pointDualQuat v * dualConj ζ ≠ pointDualQuat v' := by
  refine ⟨rigidDualQuat Quaternion.quatI 0, 0,
    isUnitDualQuat_rigidDualQuat Quaternion.norm_quatI 0, fun v' heq ↦ ?_⟩
  have hfst : Quaternion.quatI * 1 * Quaternion.quatI = (1 : ℍ[ℝ]) := by
    simpa [fst_dualConj] using congrArg TrivSqZeroExt.fst heq
  have hre := congrArg QuaternionAlgebra.re hfst
  norm_num at hre

/-! ### 2. Plücker Line Coordinates and Screw Exponential -/

/-- Plücker moment vector `m = p × l` of a 3D line passing through `p` with direction `l`. -/
def pluckerMoment (p l : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp p) (WithLp.ofLp l))

/-- Unfolding equation for `pluckerMoment`. -/
theorem pluckerMoment_def (p l : EuclideanSpace ℝ (Fin 3)) :
    pluckerMoment p l = WithLp.toLp 2 (crossProduct (WithLp.ofLp p) (WithLp.ofLp l)) := by
  rfl

/-- The Plücker moment `m = p × l` is orthogonal to the line direction `l`. -/
theorem inner_dir_pluckerMoment (p l : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ l (pluckerMoment p l) = 0 := by
  rw [pluckerMoment_def, inner_eq_dotProduct]
  exact dot_cross_self (WithLp.ofLp p) (WithLp.ofLp l)

/-- The Plücker moment `m = p × l` is orthogonal to the base point `p`. -/
theorem inner_point_pluckerMoment (p l : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ p (pluckerMoment p l) = 0 := by
  rw [pluckerMoment_def, inner_eq_dotProduct]
  exact dot_self_cross (WithLp.ofLp p) (WithLp.ofLp l)

/-- Shifting the base point `p` along the line direction `l` leaves `pluckerMoment p l`
unchanged: `pluckerMoment (p + s • l) l = pluckerMoment p l`. -/
theorem pluckerMoment_add_smul (p l : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    pluckerMoment (p + s • l) l = pluckerMoment p l := by
  rw [pluckerMoment_def, pluckerMoment_def]
  congr 1
  change (WithLp.ofLp p + s • WithLp.ofLp l) ⨯₃ WithLp.ofLp l = _
  rw [LinearMap.map_add₂, LinearMap.map_smul₂, cross_self, smul_zero, add_zero]

/-- Closest point `p₀ = l × m` to the origin on the Plücker line `(l, m)` with `‖l‖ = 1` and
`⟪l, m⟫ = 0`. -/
def pluckerClosestPoint (l m : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp l) (WithLp.ofLp m))

/-- Unfolding equation for `pluckerClosestPoint`. -/
theorem pluckerClosestPoint_def (l m : EuclideanSpace ℝ (Fin 3)) :
    pluckerClosestPoint l m = WithLp.toLp 2 (crossProduct (WithLp.ofLp l) (WithLp.ofLp m)) := by
  rfl

/-- `pluckerClosestPoint l m` is orthogonal to the line direction `l`. -/
theorem inner_dir_pluckerClosestPoint (l m : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ l (pluckerClosestPoint l m) = 0 := by
  rw [pluckerClosestPoint_def, inner_eq_dotProduct]
  exact dot_self_cross (WithLp.ofLp l) (WithLp.ofLp m)

/-- For a unit direction `‖l‖ = 1` and orthogonal moment `⟪l, m⟫ = 0`, `pluckerClosestPoint l m`
recovers the Plücker moment `m`: `pluckerMoment (pluckerClosestPoint l m) l = m`. -/
theorem pluckerMoment_pluckerClosestPoint {l m : EuclideanSpace ℝ (Fin 3)}
    (hl : ‖l‖ = 1) (hlm : inner ℝ l m = 0) :
    pluckerMoment (pluckerClosestPoint l m) l = m := by
  have hll : WithLp.ofLp l ⬝ᵥ WithLp.ofLp l = 1 := by
    rw [← inner_eq_dotProduct, real_inner_self_eq_norm_sq, hl, one_pow]
  have hml : WithLp.ofLp m ⬝ᵥ WithLp.ofLp l = 0 := by
    rw [dotProduct_comm, ← inner_eq_dotProduct, hlm]
  rw [pluckerMoment_def, pluckerClosestPoint_def]
  ext i
  change ((WithLp.ofLp l ⨯₃ WithLp.ofLp m) ⨯₃ WithLp.ofLp l) i = m i
  rw [cross_cross_eq_smul_sub_smul, hll, hml]
  simp

/-- Dual-quaternion Plücker screw axis `l + ε m` associated to direction `l` and moment `m`. -/
def screwAxis (l m : EuclideanSpace ℝ (Fin 3)) : DualNumber ℍ[ℝ] :=
  TrivSqZeroExt.inl (Quaternion.ofVec l) + TrivSqZeroExt.inr (Quaternion.ofVec m)

/-- Unfolding equation for `screwAxis`. -/
theorem screwAxis_def (l m : EuclideanSpace ℝ (Fin 3)) :
    screwAxis l m =
      TrivSqZeroExt.inl (Quaternion.ofVec l) + TrivSqZeroExt.inr (Quaternion.ofVec m) := by
  rfl

/-- Primal quaternion part of `screwAxis l m`. -/
@[simp, grind =]
theorem fst_screwAxis (l m : EuclideanSpace ℝ (Fin 3)) :
    (screwAxis l m).fst = Quaternion.ofVec l := by
  simp [screwAxis]

/-- Dual quaternion part of `screwAxis l m`. -/
@[simp, grind =]
theorem snd_screwAxis (l m : EuclideanSpace ℝ (Fin 3)) :
    (screwAxis l m).snd = Quaternion.ofVec m := by
  simp [screwAxis]

/-- Every Plücker screw axis `screwAxis l m` is a pure dual quaternion. -/
theorem isPureDualQuat_screwAxis (l m : EuclideanSpace ℝ (Fin 3)) :
    IsPureDualQuat (screwAxis l m) := by
  rw [isPureDualQuat_iff, fst_screwAxis, snd_screwAxis]
  exact ⟨Quaternion.re_ofVec l, Quaternion.re_ofVec m⟩

/-- A Plücker screw axis `screwAxis l m` is a unit dual quaternion when `‖l‖ = 1` and
`⟪l, m⟫ = 0`. -/
theorem isUnitDualQuat_screwAxis {l m : EuclideanSpace ℝ (Fin 3)}
    (hl : ‖l‖ = 1) (hlm : inner ℝ l m = 0) :
    IsUnitDualQuat (screwAxis l m) := by
  rw [isUnitDualQuat_iff_norm_and_inner, fst_screwAxis, snd_screwAxis, norm_ofVec, inner_ofVec]
  exact ⟨hl, hlm⟩

/-- Every normalized orthogonal Plücker screw axis satisfies `screwAxis l m ^ 2 = -1`. -/
theorem screwAxis_sq_eq_neg_one {l m : EuclideanSpace ℝ (Fin 3)}
    (hl : ‖l‖ = 1) (hlm : inner ℝ l m = 0) :
    screwAxis l m ^ 2 = -1 :=
  sq_eq_neg_one_of_pure_unit (isPureDualQuat_screwAxis l m) (isUnitDualQuat_screwAxis hl hlm)

/-- For any base point `p` and unit direction `‖l‖ = 1`, `screwAxis l (pluckerMoment p l)` is a
unit dual quaternion. -/
theorem isUnitDualQuat_screwAxis_pluckerMoment (p : EuclideanSpace ℝ (Fin 3))
    {l : EuclideanSpace ℝ (Fin 3)} (hl : ‖l‖ = 1) :
    IsUnitDualQuat (screwAxis l (pluckerMoment p l)) :=
  isUnitDualQuat_screwAxis hl (inner_dir_pluckerMoment p l)

/-- For any base point `p` and unit direction `‖l‖ = 1`,
`screwAxis l (pluckerMoment p l) ^ 2 = -1`. -/
theorem screwAxis_pluckerMoment_sq_eq_neg_one (p : EuclideanSpace ℝ (Fin 3))
    {l : EuclideanSpace ℝ (Fin 3)} (hl : ‖l‖ = 1) :
    screwAxis l (pluckerMoment p l) ^ 2 = -1 :=
  screwAxis_sq_eq_neg_one hl (inner_dir_pluckerMoment p l)

/-- Mozzi–Chasles screw exponential `exp (((θ + ε d) / 2) * (l + ε m))` for rotation angle `θ`,
translation distance `d`, and Plücker line `(l, m)`. -/
def screwDualQuat (θ d : ℝ) (l m : EuclideanSpace ℝ (Fin 3)) : DualNumber ℍ[ℝ] :=
  NormedSpace.exp (screwTwist θ d (screwAxis l m))

/-- Unfolding equation for `screwDualQuat`. -/
theorem screwDualQuat_def (θ d : ℝ) (l m : EuclideanSpace ℝ (Fin 3)) :
    screwDualQuat θ d l m = NormedSpace.exp (screwTwist θ d (screwAxis l m)) := by rfl

/-- For `‖l‖ = 1` and `⟪l, m⟫ = 0`, `screwDualQuat θ d l m` is a unit dual quaternion. -/
theorem isUnitDualQuat_screwDualQuat (θ d : ℝ) {l m : EuclideanSpace ℝ (Fin 3)}
    (hl : ‖l‖ = 1) (hlm : inner ℝ l m = 0) :
    IsUnitDualQuat (screwDualQuat θ d l m) :=
  isUnitDualQuat_exp_screwTwist (isPureDualQuat_screwAxis l m) (isUnitDualQuat_screwAxis hl hlm)
    θ d

/-- Closed-form primal-dual expansion of the screw exponential `screwDualQuat θ d l m`
(Equation (11), `\label{eq:dqscrew}` of `arXiv:2305.02802v1`). -/
theorem screwDualQuat_eq_inl_add_inr (θ d : ℝ) {l m : EuclideanSpace ℝ (Fin 3)}
    (hl : ‖l‖ = 1) (hlm : inner ℝ l m = 0) :
    screwDualQuat θ d l m =
      TrivSqZeroExt.inl
          ((Real.cos (θ / 2) : ℍ[ℝ]) + Real.sin (θ / 2) • Quaternion.ofVec l) +
        TrivSqZeroExt.inr
          (-(↑(d / 2 * Real.sin (θ / 2)) : ℍ[ℝ]) +
            Real.sin (θ / 2) • Quaternion.ofVec m +
            (d / 2 * Real.cos (θ / 2)) • Quaternion.ofVec l) := by
  rw [screwDualQuat_def, exp_screwTwist (screwAxis_sq_eq_neg_one hl hlm) θ d]
  ext1
  · simp [Quaternion.coe_mul_eq_smul]
  · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, fst_screwAxis, snd_screwAxis, add_zero, zero_add, zero_sub,
      Quaternion.coe_mul_eq_smul]
    abel

/-- Equivalence between the Mozzi–Chasles screw exponential
`screwDualQuat θ d l (pluckerMoment p l)` and the rigid-body dual quaternion
`rigidDualQuat r (d • l + p - rotateVec r p)` with `r = Quaternion.axisAngleQuat l (θ / 2)`. -/
theorem screwDualQuat_pluckerMoment_eq_rigidDualQuat (θ d : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) {l : EuclideanSpace ℝ (Fin 3)} (hl : ‖l‖ = 1) :
    let r := Quaternion.axisAngleQuat l (θ / 2)
    screwDualQuat θ d l (pluckerMoment p l) =
      rigidDualQuat r (d • l + p - Quaternion.rotateVec r p) := by
  dsimp only
  set r := Quaternion.axisAngleQuat l (θ / 2)
  have hr_eq : r = (Real.cos (θ / 2) : ℍ[ℝ]) + Real.sin (θ / 2) • Quaternion.ofVec l := by
    ext <;> simp [r, Quaternion.axisAngleQuat_def, Quaternion.mkVec_def, Quaternion.ofVec_def]
  have hr_norm : ‖r‖ = 1 := by
    have hsq : ‖r‖ ^ 2 = 1 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_axisAngleQuat hl (θ / 2)]
    nlinarith [norm_nonneg r]
  have hrstar : r * star r = 1 := mul_star_self_eq_one_of_norm_eq_one hr_norm
  have hll_ofVec : Quaternion.ofVec l * Quaternion.ofVec l = -1 := by
    rw [Quaternion.ofVec_mul_ofVec, real_inner_self_eq_norm_sq, hl, one_pow,
      show WithLp.ofLp l ⨯₃ WithLp.ofLp l = 0 from cross_self _, WithLp.toLp_zero]
    ext <;> simp [Quaternion.mkVec_def]
  have hcomm_pl : Quaternion.ofVec p * Quaternion.ofVec l -
      Quaternion.ofVec l * Quaternion.ofVec p =
      (2 : ℝ) • Quaternion.ofVec (pluckerMoment p l) := by
    rw [Quaternion.ofVec_mul_ofVec, Quaternion.ofVec_mul_ofVec, pluckerMoment_def]
    have hanti : WithLp.ofLp l ⨯₃ WithLp.ofLp p = -(WithLp.ofLp p ⨯₃ WithLp.ofLp l) :=
      (cross_anticomm (WithLp.ofLp p) (WithLp.ofLp l)).symm
    rw [real_inner_comm l p, hanti, WithLp.toLp_neg]
    ext <;> simp [Quaternion.mkVec_def, Quaternion.ofVec_def] <;> ring
  have hrot_term : Quaternion.ofVec (p - Quaternion.rotateVec r p) * r =
      (2 * Real.sin (θ / 2)) • Quaternion.ofVec (pluckerMoment p l) := by
    rw [ofVec_sub, sub_mul, Quaternion.ofVec_rotateVec r p,
      mul_assoc, mul_assoc, star_mul_self_eq_one_of_norm_eq_one hr_norm, mul_one, hr_eq,
      mul_add, add_mul, ← Quaternion.coe_commutes (Real.cos (θ / 2)) (Quaternion.ofVec p),
      Quaternion.coe_mul_eq_smul, mul_smul_comm, smul_mul_assoc]
    calc
      (Real.cos (θ / 2) • Quaternion.ofVec p +
          Real.sin (θ / 2) • (Quaternion.ofVec p * Quaternion.ofVec l)) -
          (Real.cos (θ / 2) • Quaternion.ofVec p +
            Real.sin (θ / 2) • (Quaternion.ofVec l * Quaternion.ofVec p))
          = Real.sin (θ / 2) •
              (Quaternion.ofVec p * Quaternion.ofVec l -
                Quaternion.ofVec l * Quaternion.ofVec p) := by
            rw [smul_sub]
            abel
      _ = (2 * Real.sin (θ / 2)) • Quaternion.ofVec (pluckerMoment p l) := by
            rw [hcomm_pl, smul_smul, mul_comm]
  have hd_term : Quaternion.ofVec (d • l) * r =
      -(↑(d * Real.sin (θ / 2)) : ℍ[ℝ]) + (d * Real.cos (θ / 2)) • Quaternion.ofVec l := by
    rw [Quaternion.ofVec_smul, hr_eq, mul_add, smul_mul_assoc,
      ← Quaternion.coe_commutes (Real.cos (θ / 2)) (Quaternion.ofVec l),
      Quaternion.coe_mul_eq_smul, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hll_ofVec,
      smul_neg, ← Quaternion.coe_one, ← Quaternion.coe_smul, smul_eq_mul, mul_one,
      mul_comm d (Real.cos (θ / 2)), mul_comm d (Real.sin (θ / 2)), add_comm]
  rw [screwDualQuat_eq_inl_add_inr θ d hl (inner_dir_pluckerMoment p l)]
  ext1
  · rw [fst_rigidDualQuat, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      add_zero, hr_eq]
  · rw [snd_rigidDualQuat, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      zero_add, add_sub_assoc, Quaternion.ofVec_add, add_mul, hd_term, hrot_term, smul_add,
      smul_add, smul_neg, ← Quaternion.coe_smul, smul_eq_mul, smul_smul, smul_smul]
    have h1 : (1 / 2 : ℝ) * (d * Real.sin (θ / 2)) = d / 2 * Real.sin (θ / 2) := by ring
    have h2 : (1 / 2 : ℝ) * (d * Real.cos (θ / 2)) = d / 2 * Real.cos (θ / 2) := by ring
    have h3 : (1 / 2 : ℝ) * (2 * Real.sin (θ / 2)) = Real.sin (θ / 2) := by ring
    rw [h1, h2, h3]
    abel

/-! ### 3. Inverse Screw Extraction, Logarithm Existence, and Zero-Angle Singularity -/

/-- Exponential of a pure dual vector `ε v` yields the affine point `pointDualQuat v`. -/
theorem exp_inr_ofVec (v : EuclideanSpace ℝ (Fin 3)) :
    NormedSpace.exp (TrivSqZeroExt.inr (Quaternion.ofVec v)) = pointDualQuat v := by
  let : NormedAlgebra ℚ (DualNumber ℍ[ℝ]) := .restrictScalars ℚ ℝ (DualNumber ℍ[ℝ])
  rw [TrivSqZeroExt.exp_inr, pointDualQuat_def]

private lemma norm_std_e0 :
    ‖(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))]

private lemma exists_screwParams_of_im_eq_zero {ζ : DualNumber ℍ[ℝ]}
    (hnorm : ‖ζ.fst‖ = 1) (hinner : inner ℝ ζ.fst ζ.snd = 0) (him : ζ.fst.im = 0) :
    ∃ (θ d : ℝ) (l m : EuclideanSpace ℝ (Fin 3)),
      ‖l‖ = 1 ∧ inner ℝ l m = 0 ∧ ζ = screwDualQuat θ d l m := by
  have hre_sq : ζ.fst.re ^ 2 = 1 := by
    have hsq := norm_sq_add_norm_im_sq ζ.fst
    rw [him, norm_zero, zero_pow two_ne_zero, add_zero, hnorm, one_pow] at hsq
    exact hsq
  have hre_snd : ζ.snd.re = 0 := by
    have h1 := inner_quat_eq_re_add_inner_vecPart ζ.fst ζ.snd
    rw [vecPart_eq_zero_of_im_eq_zero him, inner_zero_left, add_zero, hinner] at h1
    rcases sq_eq_one_iff.mp hre_sq with hre | hre <;> rw [hre] at h1 <;> linarith
  have hsnd_eq : ζ.snd = Quaternion.ofVec (Quaternion.vecPart ζ.snd) := by
    have h := mkVec_re_vecPart_eq_coe_add_ofVec ζ.snd
    rwa [hre_snd, Quaternion.coe_zero, zero_add] at h
  let l : EuclideanSpace ℝ (Fin 3) :=
    @ite (EuclideanSpace ℝ (Fin 3)) (ζ.snd.im = 0) (Classical.propDecidable _)
      (WithLp.toLp 2 ![1, 0, 0]) (‖ζ.snd.im‖⁻¹ • Quaternion.vecPart ζ.snd)
  have hl : ‖l‖ = 1 := by
    by_cases hsnd0 : ζ.snd.im = 0
    · simp only [l, hsnd0, ↓reduceIte, norm_std_e0]
    · have hsnd_pos : 0 < ‖ζ.snd.im‖ := norm_pos_iff.mpr hsnd0
      simp only [l, hsnd0, ↓reduceIte, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hsnd_pos), norm_vecPart_eq_norm_im, inv_mul_cancel₀ hsnd_pos.ne']
  have hl_snd : ‖ζ.snd.im‖ • Quaternion.ofVec l = ζ.snd := by
    by_cases hsnd0 : ζ.snd.im = 0
    · have hsnd_zero : ζ.snd = 0 := by
        have h := mkVec_re_vecPart_eq_coe_add_ofVec ζ.snd
        rwa [hre_snd, vecPart_eq_zero_of_im_eq_zero hsnd0, Quaternion.coe_zero,
          Quaternion.ofVec_zero, add_zero] at h
      simp [hsnd_zero]
    · have hsnd_pos : 0 < ‖ζ.snd.im‖ := norm_pos_iff.mpr hsnd0
      simp only [l, hsnd0, ↓reduceIte, Quaternion.ofVec_smul, smul_smul,
        mul_inv_cancel₀ hsnd_pos.ne', one_smul, ← hsnd_eq]
  rcases sq_eq_one_iff.mp hre_sq with hre | hre
  · refine ⟨0, 2 * ‖ζ.snd.im‖, l, 0, hl, inner_zero_right l, ?_⟩
    rw [screwDualQuat_eq_inl_add_inr 0 (2 * ‖ζ.snd.im‖) hl (inner_zero_right l)]
    have hfst1 : ζ.fst = 1 := by
      have h := mkVec_re_vecPart_eq_coe_add_ofVec ζ.fst
      rwa [hre, vecPart_eq_zero_of_im_eq_zero him, Quaternion.coe_one,
        Quaternion.ofVec_zero, add_zero] at h
    ext1
    · simp [hfst1]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        zero_div, Real.sin_zero, mul_zero, Quaternion.coe_zero, neg_zero, Quaternion.ofVec_zero,
        smul_zero, add_zero, Real.cos_zero, mul_one,
        show 2 * ‖ζ.snd.im‖ / 2 = ‖ζ.snd.im‖ by ring, hl_snd]
  · refine ⟨2 * Real.pi, -2 * ‖ζ.snd.im‖, l, 0, hl, inner_zero_right l, ?_⟩
    rw [screwDualQuat_eq_inl_add_inr (2 * Real.pi) (-2 * ‖ζ.snd.im‖) hl (inner_zero_right l)]
    have hfst_neg1 : ζ.fst = -1 := by
      have h := mkVec_re_vecPart_eq_coe_add_ofVec ζ.fst
      rwa [hre, vecPart_eq_zero_of_im_eq_zero him, Quaternion.coe_neg, Quaternion.coe_one,
        Quaternion.ofVec_zero, add_zero] at h
    have hdiv : 2 * Real.pi / 2 = Real.pi := by ring
    ext1
    · simp [hfst_neg1, hdiv]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        hdiv, Real.sin_pi, mul_zero, Quaternion.coe_zero, neg_zero, Quaternion.ofVec_zero,
        smul_zero, add_zero, Real.cos_pi,
        show -2 * ‖ζ.snd.im‖ / 2 * -1 = ‖ζ.snd.im‖ by ring, hl_snd]

/-- Inverse screw-parameter extraction (Mozzi–Chasles theorem): every unit dual quaternion
`ζ : DualNumber ℍ[ℝ]` (`IsUnitDualQuat ζ`) can be represented as `screwDualQuat θ d l m` for
some angle `θ : ℝ`, translation `d : ℝ`, unit direction `‖l‖ = 1`, and orthogonal Plücker
moment `inner ℝ l m = 0` (including the zero-angle pure-translation case `θ = 0` and the
half-turn case `θ = 2π`). -/
theorem exists_screwParams_of_isUnitDualQuat {ζ : DualNumber ℍ[ℝ]}
    (hζ : IsUnitDualQuat ζ) :
    ∃ (θ d : ℝ) (l m : EuclideanSpace ℝ (Fin 3)),
      ‖l‖ = 1 ∧ inner ℝ l m = 0 ∧ ζ = screwDualQuat θ d l m := by
  rcases isUnitDualQuat_iff_norm_and_inner.mp hζ with ⟨hnorm, hinner⟩
  by_cases him : ζ.fst.im = 0
  · exact exists_screwParams_of_im_eq_zero hnorm hinner him
  · set s : ℝ := ‖ζ.fst.im‖
    have hs_pos : 0 < s := norm_pos_iff.mpr him
    have hsq_sum : ζ.fst.re ^ 2 + s ^ 2 = 1 := by
      rw [norm_sq_add_norm_im_sq ζ.fst, hnorm, one_pow]
    have hre_le : -1 ≤ ζ.fst.re ∧ ζ.fst.re ≤ 1 := by
      have hre_sq : ζ.fst.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
      exact ⟨by nlinarith, by nlinarith⟩
    let θ : ℝ := 2 * Real.arccos ζ.fst.re
    let l : EuclideanSpace ℝ (Fin 3) := s⁻¹ • Quaternion.vecPart ζ.fst
    let d : ℝ := -2 * ζ.snd.re / s
    let m : EuclideanSpace ℝ (Fin 3) :=
      s⁻¹ • (Quaternion.vecPart ζ.snd - (d / 2 * ζ.fst.re) • l)
    have hl : ‖l‖ = 1 := by
      simp only [l, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos),
        norm_vecPart_eq_norm_im]
      exact inv_mul_cancel₀ hs_pos.ne'
    have hinner_vp : inner ℝ (Quaternion.vecPart ζ.fst) (Quaternion.vecPart ζ.snd) =
        -(ζ.fst.re * ζ.snd.re) := by
      have h1 := inner_quat_eq_re_add_inner_vecPart ζ.fst ζ.snd
      linarith
    have hvp_norm : inner ℝ (Quaternion.vecPart ζ.fst) (Quaternion.vecPart ζ.fst) = s ^ 2 := by
      rw [real_inner_self_eq_norm_sq, norm_vecPart_eq_norm_im]
    have hlm : inner ℝ l m = 0 := by
      simp only [m, l, real_inner_smul_right, inner_sub_right, real_inner_smul_left, hinner_vp,
        hvp_norm]
      simp only [d]
      field_simp [hs_pos.ne']
      ring
    refine ⟨θ, d, l, m, hl, hlm, ?_⟩
    rw [screwDualQuat_eq_inl_add_inr θ d hl hlm]
    have hhalf : θ / 2 = Real.arccos ζ.fst.re := by simp only [θ]; ring
    have hcos : Real.cos (θ / 2) = ζ.fst.re := by
      rw [hhalf, Real.cos_arccos hre_le.1 hre_le.2]
    have hsin : Real.sin (θ / 2) = s := by
      have h1m : 1 - ζ.fst.re ^ 2 = s ^ 2 := by linarith
      rw [hhalf, Real.sin_arccos, h1m, Real.sqrt_sq hs_pos.le]
    have hfst : (Real.cos (θ / 2) : ℍ[ℝ]) + Real.sin (θ / 2) • Quaternion.ofVec l = ζ.fst := by
      rw [hcos, hsin]
      simp only [l, Quaternion.ofVec_smul, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
      exact (mkVec_re_vecPart_eq_coe_add_ofVec ζ.fst).symm
    have hsnd :
        -(↑(d / 2 * Real.sin (θ / 2)) : ℍ[ℝ]) +
            Real.sin (θ / 2) • Quaternion.ofVec m +
            (d / 2 * Real.cos (θ / 2)) • Quaternion.ofVec l = ζ.snd := by
      rw [hcos, hsin]
      have hd_sin : -(d / 2 * s) = ζ.snd.re := by
        simp only [d]
        field_simp [hs_pos.ne']
      have hm_comb : s • Quaternion.ofVec m + (d / 2 * ζ.fst.re) • Quaternion.ofVec l =
          Quaternion.ofVec (Quaternion.vecPart ζ.snd) := by
        simp only [m, Quaternion.ofVec_smul, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul,
          ofVec_sub, sub_add_cancel]
      rw [← Quaternion.coe_neg, hd_sin, add_assoc, hm_comb]
      exact (mkVec_re_vecPart_eq_coe_add_ofVec ζ.snd).symm
    ext1
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      exact hfst.symm
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
      exact hsnd.symm

/-- Surjectivity of `NormedSpace.exp` from pure dual quaternions onto unit dual quaternions:
every `ζ : DualNumber ℍ[ℝ]` satisfying `IsUnitDualQuat ζ` is `NormedSpace.exp ξ` for some
pure dual quaternion `ξ` (`IsPureDualQuat ξ`). -/
theorem exists_exp_eq_of_isUnitDualQuat {ζ : DualNumber ℍ[ℝ]} (hζ : IsUnitDualQuat ζ) :
    ∃ ξ : DualNumber ℍ[ℝ], IsPureDualQuat ξ ∧ NormedSpace.exp ξ = ζ := by
  rcases exists_screwParams_of_isUnitDualQuat hζ with ⟨θ, d, l, m, _, _, rfl⟩
  refine ⟨screwTwist θ d (screwAxis l m), ?_, rfl⟩
  rw [screwTwist_eq_add_inr, isPureDualQuat_iff]
  simp

end Papers.arxiv_2305_02802

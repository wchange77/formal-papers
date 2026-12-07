module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. P. Ferreira, M. L. N. Goncalves, P. R.
   Oliveira, "Local convergence analysis of inexact Gauss-Newton like methods under majorant
   condition", arXiv:1008.1916v1, https://arxiv.org/abs/1008.1916. Public domain dedication under
   CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1008_1916.LocalConvergence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Overdetermined Real Witness for Inexact Gauss–Newton Convergence

Constructs an explicit overdetermined nonlinear least-squares map
`F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)` with nonzero solution residual,
strictly approximate normal operator `B k ≠ F'(x k)^* F'(x k)`, non-scalar preconditioner
`P k`, positive forcing parameter `ϑ = 1 / 10`, and nonzero initial residual `rem 0 ≠ 0`,
verifying joint satisfiability of every hypothesis of `inexactGaussNewton_converges` in the
intended domain of Ferreira, Goncalves, and Oliveira, *Local convergence analysis of inexact
Gauss-Newton like methods under majorant condition* (`arXiv:1008.1916v1`).

## Main declarations

* `Papers.«arxiv-1008.1916».exists_overdetermined_inexactGaussNewton_witness`: joint
  non-vacuity and convergence witness on `EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)`.

## Source correspondence

* Section 2, Theorem 7: intended-domain non-vacuity check
  `exists_overdetermined_inexactGaussNewton_witness`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProduct InnerProductSpace

namespace Papers.arxiv_1008_1916

section Witness

private noncomputable def witnessF
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0 + x 0 ^ 2 / 2, 2 * x 1, (1 / 4 : ℝ)]

private noncomputable def witnessDF (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![(1 + x 0) * v 0, 2 * v 1, 0]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp <;> ring }

private lemma witnessDF_apply (x v : EuclideanSpace ℝ (Fin 2)) :
    witnessDF x v = WithLp.toLp 2 ![(1 + x 0) * v 0, 2 * v 1, 0] :=
  rfl

private lemma hasFDerivAt_witnessF (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt witnessF (witnessDF x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) (by positivity : 0 < 2 * c)]
    with h hh
  have hh_lt : ‖h‖ < 2 * c := by simpa only [Metric.mem_ball, dist_zero_right] using hh
  have hh0_le : |h 0| ≤ ‖h‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le h 0
  have hh0_sq : h 0 ^ 2 ≤ ‖h‖ ^ 2 := by
    simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (h 0)]) hh0_le
  have hrem_norm :
      ‖witnessF (x + h) - witnessF x - witnessDF x h‖ = h 0 ^ 2 / 2 := by
    have hrem :
        witnessF (x + h) - witnessF x - witnessDF x h =
          WithLp.toLp 2 ![h 0 ^ 2 / 2, 0, 0] := by
      ext i
      fin_cases i
      · simp [witnessF, witnessDF_apply]
        ring
      · simp [witnessF, witnessDF_apply]
        ring
      · simp [witnessF, witnessDF_apply]
    rw [hrem]
    have hsq :
        ‖(WithLp.toLp 2 ![h 0 ^ 2 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
          (h 0 ^ 2 / 2) ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      change (h 0 ^ 2 / 2) ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = (h 0 ^ 2 / 2) ^ 2
      ring
    have hsqrt := congrArg Real.sqrt hsq
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ h 0 ^ 2 / 2)]
      using hsqrt
  rw [hrem_norm]
  calc
    h 0 ^ 2 / 2 ≤ ‖h‖ ^ 2 / 2 := by linarith
    _ = (‖h‖ / 2) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)

private lemma norm_sub_witnessDF_le (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖witnessDF x - witnessDF y‖ ≤ ‖x - y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have hxy : |x 0 - y 0| ≤ ‖x - y‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  have hv0 : |v 0| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
  have hsq :
      ‖(witnessDF x - witnessDF y) v‖ ^ 2 ≤ (‖x - y‖ * ‖v‖) ^ 2 := by
    have h0 : ((witnessDF x - witnessDF y) v) 0 = (x 0 - y 0) * v 0 := by
      rw [sub_apply, PiLp.sub_apply, witnessDF_apply, witnessDF_apply]
      change (1 + x 0) * v 0 - (1 + y 0) * v 0 = (x 0 - y 0) * v 0
      ring
    have h1 : ((witnessDF x - witnessDF y) v) 1 = 0 := by
      rw [sub_apply, PiLp.sub_apply, witnessDF_apply, witnessDF_apply]
      change 2 * v 1 - 2 * v 1 = 0
      ring
    have h2 : ((witnessDF x - witnessDF y) v) 2 = 0 := by
      rw [sub_apply, PiLp.sub_apply, witnessDF_apply, witnessDF_apply]
      change (0 : ℝ) - 0 = 0
      ring
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change ((witnessDF x - witnessDF y) v 0) ^ 2 + ((witnessDF x - witnessDF y) v 1) ^ 2 +
        ((witnessDF x - witnessDF y) v 2) ^ 2 ≤ (‖x - y‖ * ‖v‖) ^ 2
    rw [h0, h1, h2]
    have hmul : |x 0 - y 0| * |v 0| ≤ ‖x - y‖ * ‖v‖ :=
      mul_le_mul hxy hv0 (abs_nonneg _) (norm_nonneg _)
    have hsq' : (|x 0 - y 0| * |v 0|) ^ 2 ≤ (‖x - y‖ * ‖v‖) ^ 2 :=
      sq_le_sq' (by linarith [mul_nonneg (abs_nonneg (x 0 - y 0)) (abs_nonneg (v 0))]) hmul
    nlinarith [sq_abs (x 0 - y 0), sq_abs (v 0)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

private noncomputable def witnessNormalOp (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![(1 + x 0) ^ 2 * v 0, 4 * v 1]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp <;> ring }

private noncomputable def witnessNormalOpInv (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![((1 + x 0) ^ 2)⁻¹ * v 0, (1 / 4 : ℝ) * v 1]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp <;> ring }

private noncomputable def witnessPrecond :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![v 0, (1 / 4 : ℝ) * v 1]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp
        ring }

private noncomputable def witnessPrecondInv :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![v 0, 4 * v 1]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp
        ring }

private noncomputable def witnessPM (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![(1 + x 0) ^ 2 * v 0, v 1]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp
        ring }

private noncomputable def witnessPMInv (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![((1 + x 0) ^ 2)⁻¹ * v 0, v 1]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp
        ring }

private lemma adjoint_comp_witnessDF_eq (x : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ witnessF x).adjoint ∘L fderiv ℝ witnessF x = witnessNormalOp x := by
  have hfderiv : fderiv ℝ witnessF x = witnessDF x := (hasFDerivAt_witnessF x).fderiv
  rw [hfderiv]
  ext u : 1
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    Fin.sum_univ_two]
  have hu0 : witnessDF x u 0 = (1 + x 0) * u 0 := rfl
  have hu1 : witnessDF x u 1 = 2 * u 1 := rfl
  have hu2 : witnessDF x u 2 = 0 := rfl
  have hv0 : witnessDF x v 0 = (1 + x 0) * v 0 := rfl
  have hv1 : witnessDF x v 1 = 2 * v 1 := rfl
  have hv2 : witnessDF x v 2 = 0 := rfl
  have hm0 : witnessNormalOp x u 0 = (1 + x 0) ^ 2 * u 0 := rfl
  have hm1 : witnessNormalOp x u 1 = 4 * u 1 := rfl
  change witnessDF x v 0 * witnessDF x u 0 + witnessDF x v 1 * witnessDF x u 1 +
      witnessDF x v 2 * witnessDF x u 2 =
    v 0 * witnessNormalOp x u 0 + v 1 * witnessNormalOp x u 1
  rw [hu0, hu1, hu2, hv0, hv1, hv2, hm0, hm1]
  ring

private lemma witnessPrecond_isInvertible : witnessPrecond.IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := witnessPrecondInv) ?_ ?_
  · ext v i
    fin_cases i
    · rfl
    · change (1 / 4 : ℝ) * (4 * v 1) = v 1
      ring
  · ext v i
    fin_cases i
    · rfl
    · change 4 * ((1 / 4 : ℝ) * v 1) = v 1
      ring

private lemma witnessPrecond_comp_witnessNormalOp (x : EuclideanSpace ℝ (Fin 2)) :
    witnessPrecond ∘L witnessNormalOp x = witnessPM x := by
  ext v i
  fin_cases i
  · rfl
  · change (1 / 4 : ℝ) * (4 * v 1) = v 1
    ring

private lemma witnessPM_isInvertible_and_cond_le {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ ≤ 1 / 100) :
    (witnessPrecond ∘L witnessNormalOp x).IsInvertible ∧
      opCond (witnessPrecond ∘L witnessNormalOp x) ≤ 4 := by
  have hx0_abs : |x 0| ≤ 1 / 100 := by
    have hle := PiLp.norm_apply_le x 0
    rw [Real.norm_eq_abs] at hle
    exact hle.trans hx
  have hx0_bounds : -(1 / 100 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 100 := abs_le.1 hx0_abs
  have h1x_lo : 99 / 100 ≤ 1 + x 0 := by linarith
  have h1x_hi : 1 + x 0 ≤ 101 / 100 := by linarith
  have hsq_lo : 1 / 2 ≤ (1 + x 0) ^ 2 := by nlinarith
  have hsq_hi : (1 + x 0) ^ 2 ≤ 2 := by nlinarith
  have hsq_ne : (1 + x 0) ^ 2 ≠ 0 := by linarith
  have hinv_lo : ((1 + x 0) ^ 2)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hinv_nn : 0 ≤ ((1 + x 0) ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
  have hPM_eq : witnessPrecond ∘L witnessNormalOp x = witnessPM x :=
    witnessPrecond_comp_witnessNormalOp x
  have hPM_inv : (witnessPM x).IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := witnessPMInv x) ?_ ?_
    · ext v i
      fin_cases i
      · change (1 + x 0) ^ 2 * (((1 + x 0) ^ 2)⁻¹ * v 0) = v 0
        rw [← mul_assoc, mul_inv_cancel₀ hsq_ne, one_mul]
      · rfl
    · ext v i
      fin_cases i
      · change ((1 + x 0) ^ 2)⁻¹ * ((1 + x 0) ^ 2 * v 0) = v 0
        rw [← mul_assoc, inv_mul_cancel₀ hsq_ne, one_mul]
      · rfl
  have hPM_inverse_eq : (witnessPM x).inverse = witnessPMInv x := by
    refine ContinuousLinearMap.inverse_eq ?_ ?_
    · ext v i
      fin_cases i
      · change (1 + x 0) ^ 2 * (((1 + x 0) ^ 2)⁻¹ * v 0) = v 0
        rw [← mul_assoc, mul_inv_cancel₀ hsq_ne, one_mul]
      · rfl
    · ext v i
      fin_cases i
      · change ((1 + x 0) ^ 2)⁻¹ * ((1 + x 0) ^ 2 * v 0) = v 0
        rw [← mul_assoc, inv_mul_cancel₀ hsq_ne, one_mul]
      · rfl
  have hnorm_PM : ‖witnessPM x‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    have hv_sq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hsq : ‖witnessPM x v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have h0 : witnessPM x v 0 = (1 + x 0) ^ 2 * v 0 := rfl
      have h1 : witnessPM x v 1 = v 1 := rfl
      change witnessPM x v 0 ^ 2 + witnessPM x v 1 ^ 2 ≤ (2 * ‖v‖) ^ 2
      rw [h0, h1, mul_pow, mul_pow (2 : ℝ), hv_sq]
      have hsq_sq : ((1 + x 0) ^ 2) ^ 2 ≤ 4 := by nlinarith
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg v))).mp hsq
  have hnorm_PMInv : ‖witnessPMInv x‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    have hv_sq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hsq : ‖witnessPMInv x v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have h0 : witnessPMInv x v 0 = ((1 + x 0) ^ 2)⁻¹ * v 0 := rfl
      have h1 : witnessPMInv x v 1 = v 1 := rfl
      change witnessPMInv x v 0 ^ 2 + witnessPMInv x v 1 ^ 2 ≤ (2 * ‖v‖) ^ 2
      rw [h0, h1, mul_pow, mul_pow (2 : ℝ), hv_sq]
      have hinv_sq : (((1 + x 0) ^ 2)⁻¹) ^ 2 ≤ 4 := by nlinarith
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg v))).mp hsq
  rw [hPM_eq]
  refine ⟨hPM_inv, ?_⟩
  rw [opCond_def, hPM_inverse_eq]
  calc
    ‖witnessPM x‖ * ‖witnessPMInv x‖ ≤ 2 * 2 :=
      mul_le_mul hnorm_PM hnorm_PMInv (norm_nonneg _) (by norm_num)
    _ = 4 := by norm_num

private lemma scaled_witnessNormalOp_props {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ ≤ 1 / 100) :
    let M := witnessNormalOp x
    let B := (9 / 10 : ℝ) • M
    B.IsInvertible ∧ ‖B.inverse ∘L M‖ ≤ 10 / 9 ∧ ‖B.inverse ∘L M - 1‖ ≤ 1 / 9 := by
  have hx0_abs : |x 0| ≤ 1 / 100 := by
    have hle := PiLp.norm_apply_le x 0
    rw [Real.norm_eq_abs] at hle
    exact hle.trans hx
  have hx0_bounds : -(1 / 100 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 100 := abs_le.1 hx0_abs
  have h1x_lo : 99 / 100 ≤ 1 + x 0 := by linarith
  have hsq_ne : (1 + x 0) ^ 2 ≠ 0 := by nlinarith
  let M := witnessNormalOp x
  let B := (9 / 10 : ℝ) • M
  let BInv := (10 / 9 : ℝ) • witnessNormalOpInv x
  have hB_left : B ∘L BInv = 1 := by
    ext v i
    fin_cases i
    · change (9 / 10 : ℝ) * ((1 + x 0) ^ 2 * ((10 / 9 : ℝ) * (((1 + x 0) ^ 2)⁻¹ * v 0))) = v 0
      field_simp [hsq_ne]
    · change (9 / 10 : ℝ) * (4 * ((10 / 9 : ℝ) * ((1 / 4 : ℝ) * v 1))) = v 1
      ring
  have hB_right : BInv ∘L B = 1 := by
    ext v i
    fin_cases i
    · change (10 / 9 : ℝ) * (((1 + x 0) ^ 2)⁻¹ * ((9 / 10 : ℝ) * ((1 + x 0) ^ 2 * v 0))) = v 0
      field_simp [hsq_ne]
    · change (10 / 9 : ℝ) * ((1 / 4 : ℝ) * ((9 / 10 : ℝ) * (4 * v 1))) = v 1
      ring
  have hB_inv : B.IsInvertible := ContinuousLinearMap.IsInvertible.of_inverse hB_left hB_right
  have hB_inverse_eq : B.inverse = BInv := ContinuousLinearMap.inverse_eq hB_left hB_right
  have hBM : B.inverse ∘L M = (10 / 9 : ℝ) • 1 := by
    rw [hB_inverse_eq]
    ext v i
    fin_cases i
    · change (10 / 9 : ℝ) * (((1 + x 0) ^ 2)⁻¹ * ((1 + x 0) ^ 2 * v 0)) = (10 / 9 : ℝ) * v 0
      field_simp [hsq_ne]
    · change (10 / 9 : ℝ) * ((1 / 4 : ℝ) * (4 * v 1)) = (10 / 9 : ℝ) * v 1
      ring
  have hBM_sub : B.inverse ∘L M - 1 = (1 / 9 : ℝ) • 1 := by
    rw [hBM]
    ext v i
    fin_cases i <;>
    · change (10 / 9 : ℝ) * v _ - v _ = (1 / 9 : ℝ) * v _
      ring
  have hone_le : ‖(1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  refine ⟨hB_inv, ?_, ?_⟩
  · rw [hBM, norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_of_le_one_right (by norm_num) hone_le
  · rw [hBM_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_of_le_one_right (by norm_num) hone_le

private noncomputable def witnessIterSeq
    (x₀ : EuclideanSpace ℝ (Fin 2)) : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => x₀
  | k + 1 =>
    let x := witnessIterSeq x₀ k
    let M := (fderiv ℝ witnessF x).adjoint ∘L fderiv ℝ witnessF x
    let B := (9 / 10 : ℝ) • M
    let rem := -(1 / 100 : ℝ) • ((fderiv ℝ witnessF x).adjoint (witnessF x))
    x + B.inverse (-((fderiv ℝ witnessF x).adjoint (witnessF x)) + rem)

/-- Overdetermined non-degenerate real witness for `inexactGaussNewton_converges`: on
`EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)`, the map
`F(x₀, x₁) = (x₀ + x₀ ^ 2 / 2, 2 * x₁, 1 / 4)` with nonzero solution residual `‖F 0‖ = 1 / 4`,
strictly approximate normal operators `B k = (9 / 10) • F'(x k)^* F'(x k)`, non-scalar invertible
preconditioner `P k = diag(1, 1 / 4)`, positive forcing term `ϑ = 1 / 10`, and nonzero initial
residual `rem 0 ≠ 0` satisfies every hypothesis of `inexactGaussNewton_converges`, remains in
the convergence ball, and converges to `0`. -/
theorem exists_overdetermined_inexactGaussNewton_witness :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
      fun x ↦ WithLp.toLp 2 ![x 0 + x 0 ^ 2 / 2, 2 * x 1, (1 / 4 : ℝ)]
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let R : ℝ := 2
    let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - t
    let f' : ℝ → ℝ := fun t ↦ t - 1
    let ϑ : ℝ := 1 / 10
    let ω₁ : ℝ := 10 / 9
    let ω₂ : ℝ := 1 / 9
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 100, 0]
    ∃ (hClosed : IsClosed ((fderiv ℝ F xStar).range : Set (EuclideanSpace ℝ (Fin 3))))
      (B P : ℕ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (θ : ℕ → ℝ) (rem : ℕ → EuclideanSpace ℝ (Fin 2)),
      let β := ‖moorePenrose (fderiv ℝ F xStar) hClosed‖
      let r := min (domainKappa Ω xStar R) (majorantRho ‖F xStar‖ β ϑ ω₁ ω₂ f f' R)
      0 < ‖F xStar‖ ∧
      0 < ϑ ∧
      B 0 ≠ (fderiv ℝ F x₀).adjoint ∘L fderiv ℝ F x₀ ∧
      (P 0).IsInvertible ∧
      (∀ c : ℝ, P 0 ≠ c • 1) ∧
      0 < θ 0 ∧
      rem 0 ≠ 0 ∧
      0 < r ∧
      x₀ ∈ Metric.ball xStar r ∧
      (∀ k, inexactGaussNewtonIter ℝ F B rem x₀ k ∈ Metric.ball xStar r) ∧
      Tendsto (inexactGaussNewtonIter ℝ F B rem x₀) atTop (𝓝 xStar) := by
  dsimp only
  change
    ∃ (hClosed : IsClosed ((fderiv ℝ witnessF 0).range : Set (EuclideanSpace ℝ (Fin 3))))
      (B P : ℕ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (θ : ℕ → ℝ) (rem : ℕ → EuclideanSpace ℝ (Fin 2)),
      let β := ‖moorePenrose (fderiv ℝ witnessF 0) hClosed‖
      let r := min (domainKappa (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 0 2)
        (majorantRho ‖witnessF 0‖ β (1 / 10) (10 / 9) (1 / 9)
          (fun t : ℝ ↦ t ^ 2 / 2 - t) (fun t : ℝ ↦ t - 1) 2)
      0 < ‖witnessF 0‖ ∧
      0 < (1 / 10 : ℝ) ∧
      B 0 ≠ (fderiv ℝ witnessF (WithLp.toLp 2 ![1 / 100, 0])).adjoint ∘L
        fderiv ℝ witnessF (WithLp.toLp 2 ![1 / 100, 0]) ∧
      (P 0).IsInvertible ∧
      (∀ c : ℝ, P 0 ≠ c • 1) ∧
      0 < θ 0 ∧
      rem 0 ≠ 0 ∧
      0 < r ∧
      WithLp.toLp 2 ![1 / 100, 0] ∈ Metric.ball 0 r ∧
      (∀ k, inexactGaussNewtonIter ℝ witnessF B rem (WithLp.toLp 2 ![1 / 100, 0]) k ∈
        Metric.ball 0 r) ∧
      Tendsto (inexactGaussNewtonIter ℝ witnessF B rem (WithLp.toLp 2 ![1 / 100, 0]))
        atTop (𝓝 0)
  let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - t
  let f' : ℝ → ℝ := fun t ↦ t - 1
  let ϑ : ℝ := 1 / 10
  let ω₁ : ℝ := 10 / 9
  let ω₂ : ℝ := 1 / 9
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 100, 0]
  have hfderiv_eq : ∀ x, fderiv ℝ witnessF x = witnessDF x :=
    fun x ↦ (hasFDerivAt_witnessF x).fderiv
  have hClosed :
      IsClosed ((fderiv ℝ witnessF 0).range : Set (EuclideanSpace ℝ (Fin 3))) :=
    Submodule.isClosed_of_finiteDimensional _
  have hF_cd : ContDiffOn ℝ 1 witnessF Set.univ := by
    refine ContDiff.contDiffOn ?_
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hasFDerivAt_witnessF x).differentiableAt, ?_⟩
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [dist_eq_norm, hfderiv_eq y, hfderiv_eq x]
    exact (norm_sub_witnessDF_le y x).trans_lt (by simpa only [dist_eq_norm] using hy)
  have hF0_norm : ‖witnessF 0‖ = 1 / 4 := by
    have hsq : ‖witnessF 0‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
      have h0 : witnessF 0 0 = 0 := by simp [witnessF]
      have h1 : witnessF 0 1 = 0 := by simp [witnessF]
      have h2 : witnessF 0 2 = 1 / 4 := by simp [witnessF]
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      change (witnessF 0 0) ^ 2 + (witnessF 0 1) ^ 2 + (witnessF 0 2) ^ 2 = (1 / 4 : ℝ) ^ 2
      rw [h0, h1, h2]
      ring
    have hsqrt := congrArg Real.sqrt hsq
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      using hsqrt
  have hstat : (fderiv ℝ witnessF 0).adjoint (witnessF 0) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), ContinuousLinearMap.adjoint_inner_left, hfderiv_eq 0]
    set w := (witnessDF 0).adjoint (witnessF 0)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
    have hw0 : witnessDF 0 w 0 = w 0 := by simp [witnessDF_apply]
    have hw1 : witnessDF 0 w 1 = 2 * w 1 := by simp [witnessDF_apply]
    have hw2 : witnessDF 0 w 2 = 0 := by simp [witnessDF_apply]
    have hf0 : witnessF 0 0 = 0 := by simp [witnessF]
    have hf1 : witnessF 0 1 = 0 := by simp [witnessF]
    change witnessDF 0 w 0 * witnessF 0 0 + witnessDF 0 w 1 * witnessF 0 1 +
      witnessDF 0 w 2 * witnessF 0 2 = 0
    rw [hw0, hw1, hw2, hf0, hf1]
    ring
  have hnorm_lower : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ ‖fderiv ℝ witnessF 0 v‖ := by
    intro v
    rw [hfderiv_eq 0]
    have hsq : ‖v‖ ^ 2 ≤ ‖witnessDF 0 v‖ ^ 2 := by
      have hv0 : witnessDF 0 v 0 = v 0 := by simp [witnessDF_apply]
      have hv1 : witnessDF 0 v 1 = 2 * v 1 := by simp [witnessDF_apply]
      have hv2 : witnessDF 0 v 2 = 0 := by simp [witnessDF_apply]
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three,
        Real.norm_eq_abs, sq_abs]
      change v 0 ^ 2 + v 1 ^ 2 ≤
        (witnessDF 0 v 0) ^ 2 + (witnessDF 0 v 1) ^ 2 + (witnessDF 0 v 2) ^ 2
      rw [hv0, hv1, hv2]
      nlinarith [sq_nonneg (v 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hinj : Function.Injective (fderiv ℝ witnessF 0) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hle := hnorm_lower v
    rw [hv, norm_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg v))
  have hβ_eq : ‖moorePenrose (fderiv ℝ witnessF 0) hClosed‖ = 1 := by
    refine le_antisymm ?_ ?_
    · have : CompleteSpace (fderiv ℝ witnessF 0).range := hClosed.completeSpace_coe
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
      rw [one_mul]
      calc
        ‖moorePenrose (fderiv ℝ witnessF 0) hClosed y‖
            ≤ ‖fderiv ℝ witnessF 0 (moorePenrose (fderiv ℝ witnessF 0) hClosed y)‖ :=
              hnorm_lower _
        _ = ‖(fderiv ℝ witnessF 0).range.starProjection y‖ := by
          rw [apply_moorePenrose_eq_starProjection (fderiv ℝ witnessF 0) hClosed y]
        _ ≤ ‖y‖ := (fderiv ℝ witnessF 0).range.norm_starProjection_apply_le y
    · let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      have he₀_norm : ‖e₀‖ = 1 := by
        have hsq : ‖e₀‖ ^ 2 = 1 := by
          simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
          change e₀ 0 ^ 2 + e₀ 1 ^ 2 = 1
          have h0 : e₀ 0 = 1 := rfl
          have h1 : e₀ 1 = 0 := rfl
          rw [h0, h1]
          ring
        have hsqrt := congrArg Real.sqrt hsq
        simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using hsqrt
      have hFe₀_norm : ‖fderiv ℝ witnessF 0 e₀‖ = 1 := by
        rw [hfderiv_eq 0]
        have hsq : ‖witnessDF 0 e₀‖ ^ 2 = 1 := by
          simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
          change (witnessDF 0 e₀ 0) ^ 2 + (witnessDF 0 e₀ 1) ^ 2 + (witnessDF 0 e₀ 2) ^ 2 = 1
          have h0 : witnessDF 0 e₀ 0 = 1 := by simp [witnessDF_apply, e₀]
          have h1 : witnessDF 0 e₀ 1 = 0 := by simp [witnessDF_apply, e₀]
          have h2 : witnessDF 0 e₀ 2 = 0 := by simp [witnessDF_apply]
          rw [h0, h1, h2]
          ring
        have hsqrt := congrArg Real.sqrt hsq
        simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using hsqrt
      have hle :=
        norm_le_norm_moorePenrose_mul_norm_apply
          (fderiv ℝ witnessF 0) hClosed hinj e₀
      rwa [he₀_norm, hFe₀_norm, mul_one] at hle
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 2, HasDerivWithinAt f (f' t) (Set.Ico 0 2) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - t) (2 * t ^ (2 - 1) / 2 - 1) t :=
      ((hasDerivAt_pow 2 t).div_const 2).sub (hasDerivAt_id t)
    have h2 : 2 * t ^ (2 - 1) / 2 - 1 = t - 1 := by ring
    exact (h2 ▸ h1).hasDerivWithinAt
  have hf'_cont : ContinuousOn f' (Set.Ico 0 2) := by fun_prop
  have hf'_conv : ConvexOn ℝ (Set.Ico (0 : ℝ) 2) f' :=
    (convexOn_id (convex_Ico 0 2)).sub (concaveOn_const 1 (convex_Ico 0 2))
  have hf'_smono : StrictMonoOn f' (Set.Ico 0 2) := fun _ _ _ _ h ↦ sub_lt_sub_right h 1
  have hmaj : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2))
        (domainKappa (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 0 2),
      ‖fderiv ℝ witnessF y - fderiv ℝ witnessF (0 + τ • (y - 0))‖ ≤
        f' ‖y - 0‖ - f' (τ * ‖y - 0‖) := by
    intro τ hτ y _
    rw [hfderiv_eq y, hfderiv_eq (0 + τ • (y - 0)), zero_add, sub_zero]
    have hle := norm_sub_witnessDF_le y (τ • y)
    have hnorm_smul : ‖y - τ • y‖ = (1 - τ) * ‖y‖ := by
      have hsub : y - τ • y = (1 - τ) • y := by rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hτ.2)]
    rw [hnorm_smul] at hle
    dsimp only [f']
    linarith
  have hrderiv : rightDerivZero f' 2 = 1 := by
    rw [rightDerivZero_def]
    have himg : ((fun u : ℝ ↦ (f' u - f' 0) / u) '' Set.Ioo 0 2) = {1} := by
      ext y
      simp only [Set.mem_image, Set.mem_Ioo, Set.mem_singleton_iff, f']
      constructor
      · rintro ⟨u, hu, rfl⟩
        field_simp [hu.1.ne']
        ring
      · rintro rfl
        exact ⟨1, by norm_num, by norm_num⟩
    rw [himg, csInf_singleton]
  have halpha_eq :
      majorantAlpha ‖witnessF 0‖ ‖moorePenrose (fderiv ℝ witnessF 0) hClosed‖ f' 2 =
        Real.sqrt 2 / 4 := by
    rw [majorantAlpha_def, hF0_norm, hβ_eq, hrderiv]
    ring
  have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hcond :
      ω₁ * (majorantAlpha ‖witnessF 0‖ ‖moorePenrose (fderiv ℝ witnessF 0) hClosed‖ f' 2 +
          majorantAlpha ‖witnessF 0‖ ‖moorePenrose (fderiv ℝ witnessF 0) hClosed‖ f' 2 * ϑ + ϑ) +
        ω₂ < 1 := by
    rw [halpha_eq]
    dsimp only [ω₁, ω₂, ϑ]
    linarith [hsqrt_lt]
  let β := ‖moorePenrose (fderiv ℝ witnessF 0) hClosed‖
  let r := min (domainKappa (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 0 2)
    (majorantRho ‖witnessF 0‖ β ϑ ω₁ ω₂ f f' 2)
  have hκ_ge :
      (1 / 2 : ℝ) ≤ domainKappa (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 0 2 := by
    rw [domainKappa_def]
    refine le_csSup ⟨2, fun _ ht ↦ ht.1.2.le⟩ ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    exact Set.subset_univ _
  have hν_ge : (1 / 2 : ℝ) ≤ majorantNu β f' 2 := by
    rw [majorantNu_def]
    refine le_csSup ⟨2, fun _ ht ↦ ht.1.2.le⟩ ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp only [β]
    rw [hβ_eq]
    change 1 * ((1 / 2 : ℝ) - 1 + 1) < 1
    norm_num
  have hρ_ge : (1 / 10 : ℝ) ≤ majorantRho ‖witnessF 0‖ β ϑ ω₁ ω₂ f f' 2 := by
    rw [majorantRho_def]
    refine le_csSup ⟨majorantNu β f' 2, fun _ ht ↦ ht.1.2.le⟩ ?_
    refine ⟨⟨by norm_num, by linarith⟩, ?_⟩
    dsimp only [β]
    rw [hF0_norm, hβ_eq]
    dsimp only [f, f', ϑ, ω₁, ω₂]
    have hnum_lt :
        (1 + 1 / 10 : ℝ) * (10 / 9) * 1 *
            (1 / 10 * (1 / 10 - 1) - ((1 / 10) ^ 2 / 2 - 1 / 10) +
              Real.sqrt 2 * (1 / 4) * 1 * (1 / 10 - 1 + 1)) /
            (1 / 10 * (1 - 1 * (1 / 10 - 1 + 1))) +
          10 / 9 * (1 / 10) + 1 / 9 < 1 := by
      have hdiv :
          (1 + 1 / 10 : ℝ) * (10 / 9) * 1 *
              (1 / 10 * (1 / 10 - 1) - ((1 / 10) ^ 2 / 2 - 1 / 10) +
                Real.sqrt 2 * (1 / 4) * 1 * (1 / 10 - 1 + 1)) /
              (1 / 10 * (1 - 1 * (1 / 10 - 1 + 1))) +
            10 / 9 * (1 / 10) + 1 / 9 =
          (11 / 9) * (1 / 200 + Real.sqrt 2 / 40) / (9 / 100) + 2 / 9 := by
        ring
      rw [hdiv]
      linarith [hsqrt_lt]
    exact hnum_lt
  have hr_ge : (1 / 10 : ℝ) ≤ r := le_min (by linarith) hρ_ge
  have hx₀_norm : ‖x₀‖ = 1 / 100 := by
    have hsq : ‖x₀‖ ^ 2 = (1 / 100 : ℝ) ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have h0 : x₀ 0 = 1 / 100 := rfl
      have h1 : x₀ 1 = 0 := rfl
      change x₀ 0 ^ 2 + x₀ 1 ^ 2 = (1 / 100 : ℝ) ^ 2
      rw [h0, h1]
      ring
    have hsqrt := congrArg Real.sqrt hsq
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 100)]
      using hsqrt
  have hx₀_ball : x₀ ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right, hx₀_norm]
    linarith
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx₀_norm
    norm_num at hx₀_norm
  let seq := witnessIterSeq x₀
  let B : ℕ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    fun k ↦ (9 / 10 : ℝ) • ((fderiv ℝ witnessF (seq k)).adjoint ∘L fderiv ℝ witnessF (seq k))
  let P : ℕ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    fun _ ↦ witnessPrecond
  let θ : ℕ → ℝ := fun _ ↦ 1 / 100
  let rem : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ -(1 / 100 : ℝ) • ((fderiv ℝ witnessF (seq k)).adjoint (witnessF (seq k)))
  have hseq_eq : ∀ k : ℕ, inexactGaussNewtonIter ℝ witnessF B rem x₀ k = seq k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [inexactGaussNewtonIter_succ, ih]
      rfl
  have hseq_props : ∀ k : ℕ,
      ‖seq k‖ ≤ 1 / 100 ∧
      (B k).IsInvertible ∧
      ‖(B k).inverse ∘L ((fderiv ℝ witnessF (seq k)).adjoint ∘L fderiv ℝ witnessF (seq k))‖ ≤ ω₁ ∧
      ‖(B k).inverse ∘L ((fderiv ℝ witnessF (seq k)).adjoint ∘L fderiv ℝ witnessF (seq k)) - 1‖ ≤
        ω₂ ∧
      0 ≤ θ k * opCond (P k ∘L ((fderiv ℝ witnessF (seq k)).adjoint ∘L fderiv ℝ witnessF (seq k))) ∧
      θ k * opCond (P k ∘L
        ((fderiv ℝ witnessF (seq k)).adjoint ∘L fderiv ℝ witnessF (seq k))) ≤ ϑ := by
    have hstep_props : ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ ≤ 1 / 100 →
        let M := (fderiv ℝ witnessF y).adjoint ∘L fderiv ℝ witnessF y
        let By := (9 / 10 : ℝ) • M
        By.IsInvertible ∧ ‖By.inverse ∘L M‖ ≤ ω₁ ∧ ‖By.inverse ∘L M - 1‖ ≤ ω₂ ∧
          0 ≤ (1 / 100 : ℝ) * opCond (witnessPrecond ∘L M) ∧
          (1 / 100 : ℝ) * opCond (witnessPrecond ∘L M) ≤ ϑ := by
      intro y hy
      dsimp only
      rw [adjoint_comp_witnessDF_eq y]
      obtain ⟨hB_inv, hB1, hB2⟩ := scaled_witnessNormalOp_props hy
      obtain ⟨_, hcond_le⟩ := witnessPM_isInvertible_and_cond_le hy
      refine ⟨hB_inv, hB1, hB2, mul_nonneg (by norm_num) (opCond_nonneg _), ?_⟩
      calc
        (1 / 100 : ℝ) * opCond (witnessPrecond ∘L witnessNormalOp y)
            ≤ (1 / 100 : ℝ) * 4 := mul_le_mul_of_nonneg_left hcond_le (by norm_num)
        _ ≤ ϑ := by dsimp only [ϑ]; norm_num
    intro k
    induction k with
    | zero =>
      have h0 : ‖seq 0‖ ≤ 1 / 100 := by simpa only [seq, witnessIterSeq, hx₀_norm] using le_rfl
      exact ⟨h0, hstep_props (seq 0) h0⟩
    | succ k ih =>
      obtain ⟨hk_le, hk_Binv, hk_B1, hk_B2, _, hk_θ⟩ := ih
      have hk_ball : seq k ∈ Metric.ball 0 r := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hk_le.trans_lt (by linarith)
      have hk_rem : ‖P k (rem k)‖ ≤
          θ k * ‖P k ((fderiv ℝ witnessF (seq k)).adjoint (witnessF (seq k)))‖ := by
        change ‖witnessPrecond (-(1 / 100 : ℝ) •
            ((fderiv ℝ witnessF (seq k)).adjoint (witnessF (seq k))))‖ ≤
          (1 / 100 : ℝ) *
            ‖witnessPrecond ((fderiv ℝ witnessF (seq k)).adjoint (witnessF (seq k)))‖
        rw [map_smul, norm_smul, Real.norm_of_nonpos (by norm_num), neg_neg]
      have hnext_le : ‖seq (k + 1)‖ ≤ 1 / 100 := by
        by_cases hk0 : seq k = 0
        · have hnext0 : seq (k + 1) = 0 := by
            change seq k + (B k).inverse
              (-((fderiv ℝ witnessF (seq k)).adjoint (witnessF (seq k))) + rem k) = 0
            have hrem0 : rem k = 0 := by
              change -(1 / 100 : ℝ) • ((fderiv ℝ witnessF (seq k)).adjoint (witnessF (seq k))) = 0
              rw [hk0, hstat, smul_zero]
            rw [hk0, hstat, hrem0, neg_zero, add_zero, map_zero, add_zero]
          rw [hnext0, norm_zero]
          norm_num
        · obtain ⟨_, _, _, hstrict⟩ :=
            inexactGaussNewtonStep_bounds isOpen_univ hF_cd (by norm_num : (0 : ℝ) < 2)
              hClosed hinj hstat (by norm_num) (by norm_num) hderiv hf'_cont hf'_conv
              hf'_smono hmaj (by norm_num) (by norm_num) (by simpa only [r, β] using hk_ball) hk0
              hk_Binv hk_B1 hk_B2 witnessPrecond_isInvertible hk_rem hk_θ
          have hseq_succ : seq (k + 1) = seq k + (B k).inverse
              (-((fderiv ℝ witnessF (seq k)).adjoint (witnessF (seq k))) + rem k) := rfl
          rw [← hseq_succ] at hstrict
          simp only [sub_zero] at hstrict
          exact hstrict.le.trans hk_le
      exact ⟨hnext_le, hstep_props (seq (k + 1)) hnext_le⟩
  obtain ⟨hr_pos, hconv⟩ :=
    inexactGaussNewton_converges isOpen_univ hF_cd (Set.mem_univ 0) (by norm_num : (0 : ℝ) < 2)
      hClosed hstat hinj (by norm_num) (by norm_num) hderiv hf'_cont hf'_conv hf'_smono hmaj
      (by norm_num) (by norm_num) hcond
  have hrem_all : ∀ k : ℕ, ‖P k (rem k)‖ ≤
      θ k * ‖P k ((fderiv ℝ witnessF (inexactGaussNewtonIter ℝ witnessF B rem x₀ k)).adjoint
        (witnessF (inexactGaussNewtonIter ℝ witnessF B rem x₀ k)))‖ := by
    intro k
    rw [hseq_eq k]
    change ‖witnessPrecond (-(1 / 100 : ℝ) •
        ((fderiv ℝ witnessF (seq k)).adjoint (witnessF (seq k))))‖ ≤
      (1 / 100 : ℝ) *
        ‖witnessPrecond ((fderiv ℝ witnessF (seq k)).adjoint (witnessF (seq k)))‖
    rw [map_smul, norm_smul, Real.norm_of_nonpos (by norm_num), neg_neg]
  obtain ⟨_, _, hball_all, htend, _⟩ :=
    hconv x₀ (by simpa only [r, β] using hx₀_ball) hx₀_ne B P θ rem
      (fun k ↦ (hseq_props k).2.1)
      (fun k ↦ by rw [hseq_eq k]; exact (hseq_props k).2.2.1)
      (fun k ↦ by rw [hseq_eq k]; exact (hseq_props k).2.2.2.1)
      (fun _ ↦ witnessPrecond_isInvertible)
      hrem_all
      (fun k ↦ by rw [hseq_eq k]; exact ⟨(hseq_props k).2.2.2.2.1, (hseq_props k).2.2.2.2.2⟩)
  have hF0_pos : 0 < ‖witnessF 0‖ := by
    rw [hF0_norm]
    norm_num
  have hDadj_ne : (fderiv ℝ witnessF x₀).adjoint (witnessF x₀) ≠ 0 := by
    intro h0
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hinner : ⟪(fderiv ℝ witnessF x₀).adjoint (witnessF x₀), e₀⟫_ℝ = 0 := by
      rw [h0, inner_zero_left]
    rw [ContinuousLinearMap.adjoint_inner_left, hfderiv_eq x₀] at hinner
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three] at hinner
    have hf0 : witnessF x₀ 0 = 1 / 100 + (1 / 100) ^ 2 / 2 := rfl
    have hf1 : witnessF x₀ 1 = 0 := by simp [witnessF, x₀]
    have hd0 : witnessDF x₀ e₀ 0 = 1 + 1 / 100 := by simp [witnessDF_apply, e₀, x₀]
    have hd1 : witnessDF x₀ e₀ 1 = 0 := by simp [witnessDF_apply, e₀]
    have hd2 : witnessDF x₀ e₀ 2 = 0 := by simp [witnessDF_apply]
    change witnessDF x₀ e₀ 0 * witnessF x₀ 0 + witnessDF x₀ e₀ 1 * witnessF x₀ 1 +
      witnessDF x₀ e₀ 2 * witnessF x₀ 2 = 0 at hinner
    rw [hf0, hf1, hd0, hd1, hd2] at hinner
    norm_num at hinner
  have hrem0_ne : rem 0 ≠ 0 := by
    change -(1 / 100 : ℝ) • ((fderiv ℝ witnessF x₀).adjoint (witnessF x₀)) ≠ 0
    exact smul_ne_zero (by norm_num) hDadj_ne
  have hB0_ne : B 0 ≠ (fderiv ℝ witnessF x₀).adjoint ∘L fderiv ℝ witnessF x₀ := by
    intro hEq
    change (9 / 10 : ℝ) • ((fderiv ℝ witnessF x₀).adjoint ∘L fderiv ℝ witnessF x₀) =
      (fderiv ℝ witnessF x₀).adjoint ∘L fderiv ℝ witnessF x₀ at hEq
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hval := congrArg (fun L ↦ (L e₀) 0) hEq
    rw [smul_apply, PiLp.smul_apply, smul_eq_mul,
      adjoint_comp_witnessDF_eq x₀] at hval
    have hm0 : witnessNormalOp x₀ e₀ 0 = (1 + (1 / 100 : ℝ)) ^ 2 * 1 := rfl
    rw [hm0] at hval
    norm_num at hval
  have hP0_nonscalar : ∀ c : ℝ, P 0 ≠ c • 1 := by
    intro c hc
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have h0 := congrArg (fun L ↦ (L e₀) 0) hc
    have h1 := congrArg (fun L ↦ (L e₁) 1) hc
    have hp0 : (P 0) e₀ 0 = 1 := by simp [P, witnessPrecond, e₀]
    have hp1 : (P 0) e₁ 1 = 1 / 4 := by simp [P, witnessPrecond, e₁]
    have hs0 :
        (c • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) e₀ 0 =
          c * 1 := by
      simp [e₀]
    have hs1 :
        (c • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) e₁ 1 =
          c * 1 := by
      simp [e₁]
    rw [hp0, hs0] at h0
    rw [hp1, hs1] at h1
    linarith
  exact ⟨hClosed, B, P, θ, rem, hF0_pos, by norm_num, hB0_ne, witnessPrecond_isInvertible,
    hP0_nonscalar, by norm_num, hrem0_ne, by simpa only [r, β] using hr_pos,
    by simpa only [r, β, x₀] using hx₀_ball,
    by simpa only [r, β, x₀] using hball_all, htend⟩

end Witness

end Papers.arxiv_1008_1916

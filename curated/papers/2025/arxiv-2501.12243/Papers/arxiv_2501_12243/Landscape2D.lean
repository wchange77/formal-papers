module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Liu, Ziming Liu, Jeff Gore, "FOCUS:
   First Order Concentrated Updating Scheme", arXiv:2501.12243 (v1),
   https://arxiv.org/abs/2501.12243v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Two-Dimensional Narrowing-Valley Loss Landscape and Optimization Metrics

Formalization under standard Lean axioms of the two-dimensional narrowing-valley loss landscape,
orthogonal coordinate rotation, gradient non-stationarity, increasing orthogonal curvature, relative
Signum improvement metric, and thermodynamic free energy from Yizhou Liu, Ziming Liu, and Jeff
Gore, *FOCUS: First Order Concentrated Updating Scheme* (`arXiv:2501.12243v1`,
`FOCUS.tex`).

## Main declarations

- **2D rotated coordinates and orthogonal frame**: `Papers.arxiv_2501_12243.rotU`,
  `Papers.arxiv_2501_12243.rotU_def`, `Papers.arxiv_2501_12243.rotU_apply`,
  `Papers.arxiv_2501_12243.rotV`, `Papers.arxiv_2501_12243.rotV_def`,
  `Papers.arxiv_2501_12243.rotV_apply`, `Papers.arxiv_2501_12243.rotU_sq_add_rotV_sq`,
  `Papers.arxiv_2501_12243.rotU_inv`, `Papers.arxiv_2501_12243.rotV_inv`,
  `Papers.arxiv_2501_12243.eq_rotU_cos_sub_rotV_sin`,
  `Papers.arxiv_2501_12243.eq_rotU_sin_add_rotV_cos`,
  `Papers.arxiv_2501_12243.rotU_mul_cos_mul_sin`,
  `Papers.arxiv_2501_12243.rotV_mul_cos_mul_sin`, `Papers.arxiv_2501_12243.rotU_zero`,
  `Papers.arxiv_2501_12243.rotV_zero`, `Papers.arxiv_2501_12243.rotEquiv`,
  `Papers.arxiv_2501_12243.rotEquiv_def`, `Papers.arxiv_2501_12243.rotEquiv_apply`,
  `Papers.arxiv_2501_12243.rotEquiv_symm_apply`, `Papers.arxiv_2501_12243.rotEquiv_zero`,
  `Papers.arxiv_2501_12243.rotEquiv_trans`.
- **2D narrowing-valley loss and valley-floor divergence**:
  `Papers.arxiv_2501_12243.toyLoss`, `Papers.arxiv_2501_12243.toyLoss_def`,
  `Papers.arxiv_2501_12243.toyLoss_apply`, `Papers.arxiv_2501_12243.toyLossVec`,
  `Papers.arxiv_2501_12243.toyLossVec_def`, `Papers.arxiv_2501_12243.toyLossVec_apply`,
  `Papers.arxiv_2501_12243.canonicalToyLoss`,
  `Papers.arxiv_2501_12243.canonicalToyLoss_def`,
  `Papers.arxiv_2501_12243.canonicalToyLoss_apply`,
  `Papers.arxiv_2501_12243.toyLoss_valleyFloor`,
  `Papers.arxiv_2501_12243.toyLoss_mul_cos_mul_sin`,
  `Papers.arxiv_2501_12243.tendsto_toyLoss_valleyFloor_atBot`.
- **Exact derivatives, gradient, non-stationarity, and narrowing curvature**:
  `Papers.arxiv_2501_12243.hasFDerivAt_toyLossVec`,
  `Papers.arxiv_2501_12243.differentiable_toyLossVec`,
  `Papers.arxiv_2501_12243.hasGradientAt_toyLossVec`,
  `Papers.arxiv_2501_12243.gradient_toyLossVec`,
  `Papers.arxiv_2501_12243.gradient_toyLossVec_valleyFloor`,
  `Papers.arxiv_2501_12243.gradient_toyLossVec_ne_zero`,
  `Papers.arxiv_2501_12243.orthDir`, `Papers.arxiv_2501_12243.orthDir_def`,
  `Papers.arxiv_2501_12243.orthDir_apply`, `Papers.arxiv_2501_12243.norm_orthDir`,
  `Papers.arxiv_2501_12243.rotU_add_smul_orthDir`,
  `Papers.arxiv_2501_12243.rotV_add_smul_orthDir`,
  `Papers.arxiv_2501_12243.toyLossVec_add_smul_orthDir`,
  `Papers.arxiv_2501_12243.deriv_toyLossVec_orthDir`,
  `Papers.arxiv_2501_12243.secondDeriv_toyLossVec_orthDir_eq`,
  `Papers.arxiv_2501_12243.secondDeriv_toyLossVec_orthDir_strictMono`.
- **Metrics and canonical benchmark checks**:
  `Papers.arxiv_2501_12243.signumImprovement`,
  `Papers.arxiv_2501_12243.signumImprovement_def`,
  `Papers.arxiv_2501_12243.signumImprovement_apply`,
  `Papers.arxiv_2501_12243.signumImprovement_pos_iff`,
  `Papers.arxiv_2501_12243.signumImprovement_neg_iff`,
  `Papers.arxiv_2501_12243.freeEnergy`, `Papers.arxiv_2501_12243.freeEnergy_def`,
  `Papers.arxiv_2501_12243.freeEnergy_apply`,
  `Papers.arxiv_2501_12243.freeEnergy_strictAnti_entropy`,
  `Papers.arxiv_2501_12243.freeEnergy_strictMono_energy`,
  `Papers.arxiv_2501_12243.gradient_canonicalToyLoss_zero_ne_zero`,
  `Papers.arxiv_2501_12243.secondDeriv_canonicalToyLoss_orthDir_one`,
  `Papers.arxiv_2501_12243.secondDeriv_canonicalToyLoss_orthDir_two`,
  `Papers.arxiv_2501_12243.secondDeriv_canonicalToyLoss_orthDir_one_lt_two`,
  `Papers.arxiv_2501_12243.tendsto_canonicalToyLoss_valleyFloor_atBot`.

## Source correspondence

Corresponds to `FOCUS.tex` (`arXiv:2501.12243v1`):
- Section 2.2, eq., Appendix A.1,
  and Appendix B:
  `rotU`, `rotV`, `rotEquiv`, `toyLoss`, `toyLossVec`, `canonicalToyLoss`,
  `toyLoss_valleyFloor`, `tendsto_toyLoss_valleyFloor_atBot`, `gradient_toyLossVec`,
  `gradient_toyLossVec_ne_zero`, `orthDir`, `secondDeriv_toyLossVec_orthDir_eq`,
  `secondDeriv_toyLossVec_orthDir_strictMono`.
- Section 2.2 eq. (4): `signumImprovement`, `signumImprovement_pos_iff`.
- Section 6: `freeEnergy`, `freeEnergy_strictAnti_entropy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_12243

/-! ### Rotated 2D coordinates and orthogonal frame -/

section RotatedCoords

/-- First rotated coordinate `u = x cos θ + y sin θ` in the frame rotated counter-clockwise
by `θ` from `(x, y)` (so `(x, y) = (u cos θ - v sin θ, u sin θ + v cos θ)`). -/
@[expose] noncomputable def rotU (θ x y : ℝ) : ℝ :=
  x * Real.cos θ + y * Real.sin θ

/-- Definitional unfolding of `rotU`. -/
theorem rotU_def :
    rotU = fun θ x y : ℝ ↦ x * Real.cos θ + y * Real.sin θ := rfl

/-- Pointwise evaluation of `rotU`. -/
@[simp, grind =]
theorem rotU_apply (θ x y : ℝ) :
    rotU θ x y = x * Real.cos θ + y * Real.sin θ := rfl

/-- Second rotated coordinate `v = -x sin θ + y cos θ` orthogonal to `rotU θ x y`. -/
@[expose] noncomputable def rotV (θ x y : ℝ) : ℝ :=
  -x * Real.sin θ + y * Real.cos θ

/-- Definitional unfolding of `rotV`. -/
theorem rotV_def :
    rotV = fun θ x y : ℝ ↦ -x * Real.sin θ + y * Real.cos θ := rfl

/-- Pointwise evaluation of `rotV`. -/
@[simp, grind =]
theorem rotV_apply (θ x y : ℝ) :
    rotV θ x y = -x * Real.sin θ + y * Real.cos θ := rfl

/-- Rotation by `θ` preserves the squared Euclidean norm: `u ^ 2 + v ^ 2 = x ^ 2 + y ^ 2`. -/
theorem rotU_sq_add_rotV_sq (θ x y : ℝ) :
    rotU θ x y ^ 2 + rotV θ x y ^ 2 = x ^ 2 + y ^ 2 := by
  simp only [rotU_apply, rotV_apply]
  have hsc := Real.sin_sq_add_cos_sq θ
  calc
    (x * Real.cos θ + y * Real.sin θ) ^ 2 + (-x * Real.sin θ + y * Real.cos θ) ^ 2
      = x ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) +
          y ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = x ^ 2 + y ^ 2 := by rw [hsc]; ring

/-- Left-inverse identity for `rotU` under the standard 2D rotation matrix. -/
theorem rotU_inv (θ u v : ℝ) :
    rotU θ (u * Real.cos θ - v * Real.sin θ) (u * Real.sin θ + v * Real.cos θ) = u := by
  simp only [rotU_apply]
  have hsc := Real.sin_sq_add_cos_sq θ
  calc
    (u * Real.cos θ - v * Real.sin θ) * Real.cos θ +
        (u * Real.sin θ + v * Real.cos θ) * Real.sin θ
      = u * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = u := by rw [hsc, mul_one]

/-- Left-inverse identity for `rotV` under the standard 2D rotation matrix. -/
theorem rotV_inv (θ u v : ℝ) :
    rotV θ (u * Real.cos θ - v * Real.sin θ) (u * Real.sin θ + v * Real.cos θ) = v := by
  simp only [rotV_apply]
  have hsc := Real.sin_sq_add_cos_sq θ
  calc
    -(u * Real.cos θ - v * Real.sin θ) * Real.sin θ +
        (u * Real.sin θ + v * Real.cos θ) * Real.cos θ
      = v * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = v := by rw [hsc, mul_one]

/-- Reconstruction of `x` from rotated coordinates `(rotU θ x y, rotV θ x y)`. -/
theorem eq_rotU_cos_sub_rotV_sin (θ x y : ℝ) :
    rotU θ x y * Real.cos θ - rotV θ x y * Real.sin θ = x := by
  simp only [rotU_apply, rotV_apply]
  have hsc := Real.sin_sq_add_cos_sq θ
  calc
    (x * Real.cos θ + y * Real.sin θ) * Real.cos θ -
        (-x * Real.sin θ + y * Real.cos θ) * Real.sin θ
      = x * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = x := by rw [hsc, mul_one]

/-- Reconstruction of `y` from rotated coordinates `(rotU θ x y, rotV θ x y)`. -/
theorem eq_rotU_sin_add_rotV_cos (θ x y : ℝ) :
    rotU θ x y * Real.sin θ + rotV θ x y * Real.cos θ = y := by
  simp only [rotU_apply, rotV_apply]
  have hsc := Real.sin_sq_add_cos_sq θ
  calc
    (x * Real.cos θ + y * Real.sin θ) * Real.sin θ +
        (-x * Real.sin θ + y * Real.cos θ) * Real.cos θ
      = y * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = y := by rw [hsc, mul_one]

/-- Evaluation of `rotU` along the valley-floor ray `u ↦ (u * cos θ, u * sin θ)`. -/
theorem rotU_mul_cos_mul_sin (θ u : ℝ) :
    rotU θ (u * Real.cos θ) (u * Real.sin θ) = u := by
  simpa using rotU_inv θ u 0

/-- Evaluation of `rotV` along the valley-floor ray `u ↦ (u * cos θ, u * sin θ)`. -/
theorem rotV_mul_cos_mul_sin (θ u : ℝ) :
    rotV θ (u * Real.cos θ) (u * Real.sin θ) = 0 := by
  simpa using rotV_inv θ u 0

/-- At rotation angle `0`, `rotU 0 x y = x`. -/
theorem rotU_zero (x y : ℝ) : rotU 0 x y = x := by
  simp [rotU_apply]

/-- At rotation angle `0`, `rotV 0 x y = y`. -/
theorem rotV_zero (x y : ℝ) : rotV 0 x y = y := by
  simp [rotV_apply]

/-- Orthogonal coordinate rotation on `EuclideanSpace ℝ (Fin 2)` by angle `θ`. -/
@[expose] noncomputable def rotEquiv (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := !₂[rotU θ (z 0) (z 1), rotV θ (z 0) (z 1)]
  invFun w := !₂[w 0 * Real.cos θ - w 1 * Real.sin θ, w 0 * Real.sin θ + w 1 * Real.cos θ]
  left_inv z := by
    ext i
    fin_cases i
    · exact eq_rotU_cos_sub_rotV_sin θ (z 0) (z 1)
    · exact eq_rotU_sin_add_rotV_cos θ (z 0) (z 1)
  right_inv w := by
    ext i
    fin_cases i
    · exact rotU_inv θ (w 0) (w 1)
    · exact rotV_inv θ (w 0) (w 1)
  map_add' z₁ z₂ := by
    ext i
    fin_cases i <;> simp [rotU_apply, rotV_apply] <;> ring
  map_smul' r z := by
    ext i
    fin_cases i <;> simp [rotU_apply, rotV_apply] <;> ring
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    exact rotU_sq_add_rotV_sq θ (z 0) (z 1)

/-- Definitional unfolding of `rotEquiv`. -/
theorem rotEquiv_def (θ : ℝ) :
    (rotEquiv θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      fun z ↦ !₂[rotU θ (z 0) (z 1), rotV θ (z 0) (z 1)] := rfl

/-- Pointwise forward evaluation of `rotEquiv`. -/
@[simp, grind =]
theorem rotEquiv_apply (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    rotEquiv θ z = !₂[rotU θ (z 0) (z 1), rotV θ (z 0) (z 1)] := rfl

/-- Pointwise inverse evaluation of `rotEquiv`. -/
@[simp, grind =]
theorem rotEquiv_symm_apply (θ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    (rotEquiv θ).symm w =
      !₂[w 0 * Real.cos θ - w 1 * Real.sin θ, w 0 * Real.sin θ + w 1 * Real.cos θ] := rfl

/-- Rotation by `0` is the identity linear isometry equivalence. -/
theorem rotEquiv_zero :
    rotEquiv 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext z i
  fin_cases i <;> simp [rotEquiv_apply, rotU_apply, rotV_apply]

/-- Composition of 2D coordinate rotations adds the rotation angles. -/
theorem rotEquiv_trans (θ₁ θ₂ : ℝ) :
    (rotEquiv θ₁).trans (rotEquiv θ₂) = rotEquiv (θ₁ + θ₂) := by
  ext z i
  fin_cases i <;>
    simp [LinearIsometryEquiv.trans_apply, rotEquiv_apply, rotU_apply, rotV_apply,
      Real.cos_add, Real.sin_add] <;>
    ring

end RotatedCoords

/-! ### Two-dimensional narrowing-valley loss and valley-floor divergence -/

section TwoDimLandscape

/-- Two-dimensional narrowing-valley loss `L(x, y) = (a / 2) * u^2 * v^2 - c * u`, where
`(u, v) = (rotU θ x y, rotV θ x y)`. -/
@[expose] noncomputable def toyLoss (a c θ x y : ℝ) : ℝ :=
  (a / 2) * (rotU θ x y) ^ 2 * (rotV θ x y) ^ 2 - c * (rotU θ x y)

/-- Definitional unfolding of `toyLoss`. -/
theorem toyLoss_def :
    toyLoss = fun a c θ x y : ℝ ↦
      (a / 2) * (rotU θ x y) ^ 2 * (rotV θ x y) ^ 2 - c * (rotU θ x y) := rfl

/-- Pointwise evaluation of `toyLoss`. -/
@[simp, grind =]
theorem toyLoss_apply (a c θ x y : ℝ) :
    toyLoss a c θ x y =
      (a / 2) * (rotU θ x y) ^ 2 * (rotV θ x y) ^ 2 - c * (rotU θ x y) := rfl

/-- Two-dimensional narrowing-valley loss on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def toyLossVec (a c θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  toyLoss a c θ (z 0) (z 1)

/-- Definitional unfolding of `toyLossVec`. -/
theorem toyLossVec_def (a c θ : ℝ) :
    toyLossVec a c θ = fun z : EuclideanSpace ℝ (Fin 2) ↦ toyLoss a c θ (z 0) (z 1) := rfl

/-- Pointwise evaluation of `toyLossVec`. -/
@[simp, grind =]
theorem toyLossVec_apply (a c θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    toyLossVec a c θ z = toyLoss a c θ (z 0) (z 1) := rfl

/-- Canonical 2D narrowing-valley benchmark loss (`a = 10`, `c = 1 / 10`, `θ = π / 6`). -/
@[expose] noncomputable def canonicalToyLoss (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  toyLossVec 10 (1 / 10) (Real.pi / 6) z

/-- Definitional unfolding of `canonicalToyLoss`. -/
theorem canonicalToyLoss_def :
    canonicalToyLoss = fun z : EuclideanSpace ℝ (Fin 2) ↦
      toyLossVec 10 (1 / 10) (Real.pi / 6) z := rfl

/-- Pointwise evaluation of `canonicalToyLoss`. -/
@[simp, grind =]
theorem canonicalToyLoss_apply (z : EuclideanSpace ℝ (Fin 2)) :
    canonicalToyLoss z = toyLossVec 10 (1 / 10) (Real.pi / 6) z := rfl

/-- Along the valley floor `rotV θ x y = 0`, `toyLoss a c θ x y` reduces to `-c * rotU θ x y`. -/
theorem toyLoss_valleyFloor {a c θ x y : ℝ} (hv : rotV θ x y = 0) :
    toyLoss a c θ x y = -c * rotU θ x y := by
  rw [toyLoss_apply, hv]
  ring

/-- Along the valley-floor ray `u ↦ (u * cos θ, u * sin θ)`, the loss equals `-c * u`. -/
theorem toyLoss_mul_cos_mul_sin (a c θ u : ℝ) :
    toyLoss a c θ (u * Real.cos θ) (u * Real.sin θ) = -c * u := by
  rw [toyLoss_valleyFloor (rotV_mul_cos_mul_sin θ u), rotU_mul_cos_mul_sin]

/-- For `c > 0`, the 2D narrowing-valley loss diverges to `-∞` along the valley floor
`u ↦ (u * cos θ, u * sin θ)` as `u → +∞`. -/
theorem tendsto_toyLoss_valleyFloor_atBot {a c θ : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun u : ℝ ↦ toyLoss a c θ (u * Real.cos θ) (u * Real.sin θ))
      Filter.atTop Filter.atBot := by
  simp_rw [toyLoss_mul_cos_mul_sin]
  exact Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) Filter.tendsto_id

/-- At zero rotation angle `θ = 0`, `toyLossVec a c 0` reduces to the unrotated narrowing-valley
loss `(a / 2) * (z 0) ^ 2 * (z 1) ^ 2 - c * (z 0)`. -/
theorem toyLossVec_zero_angle (a c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    toyLossVec a c 0 z = (a / 2) * (z 0) ^ 2 * (z 1) ^ 2 - c * (z 0) := by
  simp [toyLossVec_apply, toyLoss_apply]

end TwoDimLandscape

/-! ### Exact derivatives, gradient, non-stationarity, and orthogonal curvature -/

section DifferentialProperties

/-- Exact Fréchet derivative of `toyLossVec a c θ` at any `z : EuclideanSpace ℝ (Fin 2)`. -/
theorem hasFDerivAt_toyLossVec (a c θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (toyLossVec a c θ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        !₂[(a * rotU θ (z 0) (z 1) * rotV θ (z 0) (z 1) ^ 2 - c) * Real.cos θ -
            a * rotU θ (z 0) (z 1) ^ 2 * rotV θ (z 0) (z 1) * Real.sin θ,
          (a * rotU θ (z 0) (z 1) * rotV θ (z 0) (z 1) ^ 2 - c) * Real.sin θ +
            a * rotU θ (z 0) (z 1) ^ 2 * rotV θ (z 0) (z 1) * Real.cos θ])
      z := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let du : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := Real.cos θ • p0 + Real.sin θ • p1
  let dv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := (-Real.sin θ) • p0 + Real.cos θ • p1
  have hu : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ rotU θ (w 0) (w 1)) du z := by
    have hlin : (fun w : EuclideanSpace ℝ (Fin 2) ↦ rotU θ (w 0) (w 1)) = ⇑du := by
      ext w
      simp [du, p0, p1, rotU_apply, mul_comm]
    rw [hlin]
    exact du.hasFDerivAt
  have hv : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ rotV θ (w 0) (w 1)) dv z := by
    have hlin : (fun w : EuclideanSpace ℝ (Fin 2) ↦ rotV θ (w 0) (w 1)) = ⇑dv := by
      ext w
      simp [dv, p0, p1, rotV_apply, mul_comm]
    rw [hlin]
    exact dv.hasFDerivAt
  have hraw := (((hu.pow 2).const_mul (a / 2)).mul (hv.pow 2)).sub (hu.const_mul c)
  have hcongr : HasFDerivAt (toyLossVec a c θ) _ z :=
    hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
      simp [toyLossVec_apply, toyLoss_apply])
  convert hcongr using 1
  ext h
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp [du, dv, p0, p1]
  ring

/-- `toyLossVec a c θ` is everywhere differentiable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem differentiable_toyLossVec (a c θ : ℝ) :
    Differentiable ℝ (toyLossVec a c θ) :=
  fun z ↦ (hasFDerivAt_toyLossVec a c θ z).differentiableAt

/-- Exact gradient relation `HasGradientAt` for `toyLossVec a c θ`. -/
theorem hasGradientAt_toyLossVec (a c θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (toyLossVec a c θ)
      !₂[(a * rotU θ (z 0) (z 1) * rotV θ (z 0) (z 1) ^ 2 - c) * Real.cos θ -
          a * rotU θ (z 0) (z 1) ^ 2 * rotV θ (z 0) (z 1) * Real.sin θ,
        (a * rotU θ (z 0) (z 1) * rotV θ (z 0) (z 1) ^ 2 - c) * Real.sin θ +
          a * rotU θ (z 0) (z 1) ^ 2 * rotV θ (z 0) (z 1) * Real.cos θ]
      z :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_toyLossVec a c θ z)

/-- Explicit formula for `gradient (toyLossVec a c θ) z`. -/
theorem gradient_toyLossVec (a c θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    gradient (toyLossVec a c θ) z =
      !₂[(a * rotU θ (z 0) (z 1) * rotV θ (z 0) (z 1) ^ 2 - c) * Real.cos θ -
          a * rotU θ (z 0) (z 1) ^ 2 * rotV θ (z 0) (z 1) * Real.sin θ,
        (a * rotU θ (z 0) (z 1) * rotV θ (z 0) (z 1) ^ 2 - c) * Real.sin θ +
          a * rotU θ (z 0) (z 1) ^ 2 * rotV θ (z 0) (z 1) * Real.cos θ] :=
  (hasGradientAt_toyLossVec a c θ z).gradient

/-- Along the valley floor `rotV θ (z 0) (z 1) = 0`, the gradient equals
`(-c * cos θ, -c * sin θ)`. -/
theorem gradient_toyLossVec_valleyFloor {a c θ : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hv : rotV θ (z 0) (z 1) = 0) :
    gradient (toyLossVec a c θ) z = !₂[-c * Real.cos θ, -c * Real.sin θ] := by
  rw [gradient_toyLossVec, hv]
  ext i
  fin_cases i <;> simp

/-- Whenever `c ≠ 0`, `toyLossVec a c θ` has no stationary points anywhere in `ℝ^2`. -/
theorem gradient_toyLossVec_ne_zero {a c θ : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hc : c ≠ 0) :
    gradient (toyLossVec a c θ) z ≠ 0 := by
  rw [gradient_toyLossVec]
  intro hzero
  set u := rotU θ (z 0) (z 1)
  set v := rotV θ (z 0) (z 1)
  have h0 : (a * u * v ^ 2 - c) * Real.cos θ - a * u ^ 2 * v * Real.sin θ = 0 := by
    simpa using congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hzero
  have h1 : (a * u * v ^ 2 - c) * Real.sin θ + a * u ^ 2 * v * Real.cos θ = 0 := by
    simpa using congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hzero
  have hsc := Real.sin_sq_add_cos_sq θ
  have hu_eq : a * u * v ^ 2 = c := by
    have hcomb : a * u * v ^ 2 - c = 0 := by
      calc
        a * u * v ^ 2 - c
          = (a * u * v ^ 2 - c) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by rw [hsc, mul_one]
        _ = ((a * u * v ^ 2 - c) * Real.cos θ - a * u ^ 2 * v * Real.sin θ) * Real.cos θ +
              ((a * u * v ^ 2 - c) * Real.sin θ + a * u ^ 2 * v * Real.cos θ) * Real.sin θ := by
            ring
        _ = 0 := by rw [h0, h1]; ring
    linarith
  have hv_eq : a * u ^ 2 * v = 0 := by
    calc
      a * u ^ 2 * v
        = (a * u ^ 2 * v) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by rw [hsc, mul_one]
      _ = ((a * u * v ^ 2 - c) * Real.sin θ + a * u ^ 2 * v * Real.cos θ) * Real.cos θ -
            ((a * u * v ^ 2 - c) * Real.cos θ - a * u ^ 2 * v * Real.sin θ) * Real.sin θ := by
          ring
      _ = 0 := by rw [h0, h1]; ring
  have hcu : c * u = 0 := by
    calc
      c * u = (a * u * v ^ 2) * u := by rw [hu_eq]
      _ = (a * u ^ 2 * v) * v := by ring
      _ = 0 := by rw [hv_eq, zero_mul]
  rcases mul_eq_zero.mp hcu with rfl | hu0
  · exact hc rfl
  · rw [hu0, mul_zero, zero_mul] at hu_eq
    exact hc hu_eq.symm

/-- Unit direction `(-sin θ, cos θ)` orthogonal to the valley floor `(cos θ, sin θ)`. -/
@[expose] noncomputable def orthDir (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-Real.sin θ, Real.cos θ]

/-- Definitional unfolding of `orthDir`. -/
theorem orthDir_def :
    orthDir = fun θ : ℝ ↦ !₂[-Real.sin θ, Real.cos θ] := rfl

/-- Pointwise evaluation of `orthDir`. -/
@[simp, grind =]
theorem orthDir_apply (θ : ℝ) :
    orthDir θ = !₂[-Real.sin θ, Real.cos θ] := rfl

/-- `orthDir θ` has unit Euclidean norm. -/
theorem norm_orthDir (θ : ℝ) : ‖orthDir θ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  simp [orthDir_apply, Real.sin_sq_add_cos_sq]

/-- Moving along `orthDir θ` leaves the valley coordinate `rotU` unchanged. -/
theorem rotU_add_smul_orthDir (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    rotU θ ((z + s • orthDir θ) 0) ((z + s • orthDir θ) 1) = rotU θ (z 0) (z 1) := by
  simp [rotU_apply, orthDir_apply]
  ring

/-- Moving along `orthDir θ` shifts the orthogonal coordinate `rotV` by `s`. -/
theorem rotV_add_smul_orthDir (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    rotV θ ((z + s • orthDir θ) 0) ((z + s • orthDir θ) 1) = rotV θ (z 0) (z 1) + s := by
  simp only [rotV_apply, orthDir_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsc := Real.sin_sq_add_cos_sq θ
  calc
    -(z 0 + s * -Real.sin θ) * Real.sin θ + (z 1 + s * Real.cos θ) * Real.cos θ
      = -z 0 * Real.sin θ + z 1 * Real.cos θ + s * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = -z 0 * Real.sin θ + z 1 * Real.cos θ + s := by rw [hsc, mul_one]

/-- Along `orthDir θ`, `toyLossVec a c θ` is a pure quadratic function of `s`. -/
theorem toyLossVec_add_smul_orthDir (a c θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    toyLossVec a c θ (z + s • orthDir θ) =
      (a / 2) * (rotU θ (z 0) (z 1)) ^ 2 * (rotV θ (z 0) (z 1) + s) ^ 2 -
        c * (rotU θ (z 0) (z 1)) := by
  rw [toyLossVec_apply, toyLoss_apply, rotU_add_smul_orthDir, rotV_add_smul_orthDir]

/-- First directional derivative of `toyLossVec a c θ` along `orthDir θ` at `z + t • orthDir θ`. -/
theorem deriv_toyLossVec_orthDir (a c θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv (fun s : ℝ ↦ toyLossVec a c θ (z + s • orthDir θ)) t =
      a * (rotU θ (z 0) (z 1)) ^ 2 * (rotV θ (z 0) (z 1) + t) := by
  simp_rw [toyLossVec_add_smul_orthDir]
  set u := rotU θ (z 0) (z 1)
  set v := rotV θ (z 0) (z 1)
  have h1 : HasDerivAt (fun s : ℝ ↦ v + s) 1 t := by
    simpa using (hasDerivAt_id t).const_add v
  have h2 : HasDerivAt (fun s : ℝ ↦ (v + s) ^ 2) (2 * (v + t) ^ 1 * 1) t := h1.pow 2
  have h3 : HasDerivAt (fun s : ℝ ↦ (a / 2) * u ^ 2 * (v + s) ^ 2 - c * u)
      ((a / 2) * u ^ 2 * (2 * (v + t) ^ 1 * 1)) t :=
    (h2.const_mul ((a / 2) * u ^ 2)).sub_const (c * u)
  rw [h3.deriv]
  ring

/-- Second directional derivative of `toyLossVec a c θ` along `orthDir θ` at `z`,
showing orthogonal curvature `a * u ^ 2`. -/
theorem secondDeriv_toyLossVec_orthDir_eq (a c θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ toyLossVec a c θ (z + s • orthDir θ)) t) 0 =
      a * (rotU θ (z 0) (z 1)) ^ 2 := by
  simp_rw [deriv_toyLossVec_orthDir]
  set u := rotU θ (z 0) (z 1)
  set v := rotV θ (z 0) (z 1)
  have h1 : HasDerivAt (fun t : ℝ ↦ v + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add v
  have h2 : HasDerivAt (fun t : ℝ ↦ a * u ^ 2 * (v + t)) (a * u ^ 2 * 1) 0 :=
    h1.const_mul (a * u ^ 2)
  rw [h2.deriv, mul_one]

/-- Along the valley floor `u ↦ !₂[u * cos θ, u * sin θ]`, the orthogonal curvature `a * u ^ 2`
is strictly increasing for `0 ≤ u₁ < u₂` and `a > 0`. -/
theorem secondDeriv_toyLossVec_orthDir_strictMono {a : ℝ} (c θ : ℝ) {u₁ u₂ : ℝ}
    (ha : 0 < a) (hu₁ : 0 ≤ u₁) (hu : u₁ < u₂) :
    deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦
      toyLossVec a c θ (!₂[u₁ * Real.cos θ, u₁ * Real.sin θ] + s • orthDir θ)) t) 0 <
    deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦
      toyLossVec a c θ (!₂[u₂ * Real.cos θ, u₂ * Real.sin θ] + s • orthDir θ)) t) 0 := by
  rw [secondDeriv_toyLossVec_orthDir_eq, secondDeriv_toyLossVec_orthDir_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, rotU_mul_cos_mul_sin]
  have hsq : u₁ ^ 2 < u₂ ^ 2 := by nlinarith
  exact mul_lt_mul_of_pos_left hsq ha

end DifferentialProperties

/-! ### Optimization performance metrics and thermodynamic free energy -/

section Metrics

/-- Relative test-loss improvement of Signum over Adam,
`I_Signum = (L_Adam - L_Signum) / L_Adam`. -/
@[expose] noncomputable def signumImprovement (LAdam LSignum : ℝ) : ℝ :=
  (LAdam - LSignum) / LAdam

/-- Definitional unfolding of `signumImprovement`. -/
theorem signumImprovement_def :
    signumImprovement = fun LAdam LSignum : ℝ ↦ (LAdam - LSignum) / LAdam := rfl

/-- Pointwise evaluation of `signumImprovement`. -/
@[simp, grind =]
theorem signumImprovement_apply (LAdam LSignum : ℝ) :
    signumImprovement LAdam LSignum = (LAdam - LSignum) / LAdam := rfl

/-- For `L_Adam > 0`, Signum achieves positive relative improvement iff `L_Signum < L_Adam`. -/
theorem signumImprovement_pos_iff {LAdam LSignum : ℝ} (hAdam : 0 < LAdam) :
    0 < signumImprovement LAdam LSignum ↔ LSignum < LAdam := by
  rw [signumImprovement_apply, div_pos_iff_of_pos_right hAdam, sub_pos]

/-- For `L_Adam > 0`, Signum has negative relative improvement iff `L_Adam < L_Signum`. -/
theorem signumImprovement_neg_iff {LAdam LSignum : ℝ} (hAdam : 0 < LAdam) :
    signumImprovement LAdam LSignum < 0 ↔ LAdam < LSignum := by
  rw [signumImprovement_apply, div_neg_iff]
  constructor
  · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
    · linarith
    · linarith
  · intro hlt
    exact Or.inr ⟨by linarith, hAdam⟩

/-- Effective thermodynamic free energy `F = E - Θ * S` of stochastic optimization dynamics,
where `E` is the loss (energy), `Θ` is effective temperature, and `S` is entropy. -/
@[expose] noncomputable def freeEnergy (E Θ S : ℝ) : ℝ :=
  E - Θ * S

/-- Definitional unfolding of `freeEnergy`. -/
theorem freeEnergy_def :
    freeEnergy = fun E Θ S : ℝ ↦ E - Θ * S := rfl

/-- Pointwise evaluation of `freeEnergy`. -/
@[simp, grind =]
theorem freeEnergy_apply (E Θ S : ℝ) :
    freeEnergy E Θ S = E - Θ * S := rfl

/-- At positive temperature `Θ > 0`, decreasing entropy `S₂ < S₁` strictly increases free energy. -/
theorem freeEnergy_strictAnti_entropy {E Θ S₁ S₂ : ℝ} (hΘ : 0 < Θ) (hS : S₁ < S₂) :
    freeEnergy E Θ S₂ < freeEnergy E Θ S₁ := by
  simp only [freeEnergy_apply]
  nlinarith

/-- At fixed temperature and entropy, strictly smaller loss gives strictly smaller free energy. -/
theorem freeEnergy_strictMono_energy {E₁ E₂ Θ S : ℝ} (hE : E₁ < E₂) :
    freeEnergy E₁ Θ S < freeEnergy E₂ Θ S := by
  simp only [freeEnergy_apply]
  linarith

end Metrics

/-! ### Concrete benchmark checks on `canonicalToyLoss` -/

section CanonicalBenchmarks

/-- On the canonical benchmark (`a = 10`, `c = 1 / 10`, `θ = π / 6`), the gradient at the origin
is nonzero. -/
theorem gradient_canonicalToyLoss_zero_ne_zero :
    gradient canonicalToyLoss 0 ≠ 0 := by
  rw [canonicalToyLoss_def]
  exact gradient_toyLossVec_ne_zero (by norm_num)

/-- At valley position `u = 1` on `canonicalToyLoss`, the orthogonal second derivative is `10`. -/
theorem secondDeriv_canonicalToyLoss_orthDir_one :
    deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦
      canonicalToyLoss (!₂[1 * Real.cos (Real.pi / 6), 1 * Real.sin (Real.pi / 6)] +
        s • orthDir (Real.pi / 6))) t) 0 = 10 := by
  simp_rw [canonicalToyLoss_apply]
  rw [secondDeriv_toyLossVec_orthDir_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, rotU_mul_cos_mul_sin]
  norm_num

/-- At valley position `u = 2` on `canonicalToyLoss`, the orthogonal second derivative is `40`. -/
theorem secondDeriv_canonicalToyLoss_orthDir_two :
    deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦
      canonicalToyLoss (!₂[2 * Real.cos (Real.pi / 6), 2 * Real.sin (Real.pi / 6)] +
        s • orthDir (Real.pi / 6))) t) 0 = 40 := by
  simp_rw [canonicalToyLoss_apply]
  rw [secondDeriv_toyLossVec_orthDir_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, rotU_mul_cos_mul_sin]
  norm_num

/-- Concrete curvature comparison `10 < 40` between valley positions `u = 1` and `u = 2` on
`canonicalToyLoss`. -/
theorem secondDeriv_canonicalToyLoss_orthDir_one_lt_two :
    deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦
      canonicalToyLoss (!₂[1 * Real.cos (Real.pi / 6), 1 * Real.sin (Real.pi / 6)] +
        s • orthDir (Real.pi / 6))) t) 0 <
    deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦
      canonicalToyLoss (!₂[2 * Real.cos (Real.pi / 6), 2 * Real.sin (Real.pi / 6)] +
        s • orthDir (Real.pi / 6))) t) 0 := by
  rw [secondDeriv_canonicalToyLoss_orthDir_one, secondDeriv_canonicalToyLoss_orthDir_two]
  norm_num

/-- Along the valley floor at angle `π / 6`, `canonicalToyLoss` diverges to `-∞`. -/
theorem tendsto_canonicalToyLoss_valleyFloor_atBot :
    Filter.Tendsto
      (fun u : ℝ ↦ canonicalToyLoss !₂[u * Real.cos (Real.pi / 6), u * Real.sin (Real.pi / 6)])
      Filter.atTop Filter.atBot := by
  simp only [canonicalToyLoss_apply, toyLossVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact tendsto_toyLoss_valleyFloor_atBot (by norm_num)

end CanonicalBenchmarks

end Papers.arxiv_2501_12243

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, Wai Ming Chau, Young Kyu
   Lee, "SLERP-TVDRK (STVDRK) Methods for Ordinary Differential Equations on Spheres",
   arXiv:2410.10420, https://arxiv.org/abs/2410.10420, DOI:
   https://doi.org/10.1007/s10915-024-02702-2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2410_10420.ProjectedAndSlerpRK

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Four-Point Vortices Flow and Surface Eikonal Ray Tracing

Formalization of the spherical dynamical systems, error measures, surface eikonal ray-tracing
formulation, and source discrepancies from Sections 4.1 and 4.3 of Leung, Chau, and Lee (using only
standard Lean axioms):

1. **Four-Point Vortices Flow and Error Measures**: the four unit-sphere vortex centers
   `vortex1`–`vortex4`, initial point `vortexP0 = (1, 0, 0)`, vector field `fourPointVortexField`,
   nonsingularity away from the vortex centers, unconditional tangency `⟪x, f(x)⟫ = 0`, exact
   unit-sphere invariance and zero norm error of `SFE`, `STVDRK2`, `STVDRK3`, `STVDRK4`,
   `SSSPRK(5,4)`, and `SSSPRK(10,4)`, and the `E_2` / `E_norm` error comparison
   `eNormError pNum ≤ e2Error pNum pExact`.
2. **Surface Eikonal Equation and Ray Tracing**: the surface gradient projection `surfaceGrad`,
   the surface eikonal Hamiltonian `eikonalHamiltonian`, its exact Hamiltonian vector fields
   `eikonalF1Exact` and `eikonalF2Exact` (verified via `HasFDerivAt`), agreement with the
   paper's formulas `eikonalF1Paper` and `eikonalF2Paper` on the unit sphere and zero-energy
   shell, `u'(t) = ⟪k, ∇_k H⟫ = 1`, conservation of `H` and `‖x(t)‖ = 1` along Hamiltonian rays,
   off-sphere erratum disproofs for `f₁` and `f₂`, the exact constant-velocity `v ≡ 1` ray
   solution with `d(x(π/2), x_s) = π/2`, the coupled `STVDRK2`–`TVDRK2` ray-tracing integrator
   and its sphere invariance, and the inhomogeneous velocity models `eikonalVelExp` and
   `sphericalHarmonicY31`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2410_10420`:

* `vortex1`, `vortex2`, `vortex3`, `vortex4`, `vortexCenter`, `vortexP0`, `fourPointVortexField`,
  `vortexCenter_mem_sphere`, `one_sub_inner_vortexCenter_vortexP0_pos`,
  `inner_self_fourPointVortexField`, `e2Error`, `eNormError`, `eNormError_le_e2Error`:
  four-point vortices benchmark, tangency, trajectory sphere invariance, and error measures.
* `surfaceGrad`, `eikonalHamiltonian`, `eikonalF1Exact`, `eikonalF2Exact`, `eikonalF1Paper`,
  `eikonalF2Paper`, `hasFDerivAt_eikonalHamiltonian_snd`, `hasFDerivAt_eikonalHamiltonian_fst`,
  `eikonal_hamiltonian_and_sphere_invariant`, `eikonal_f1_paper_ne_exact_off_sphere`,
  `eikonal_f2_paper_ne_exact_off_sphere`, `eikonalConstVelX`, `eikonalConstVelK`,
  `coupledStvdrk2Tvdrk2Step`, `eikonalVelExp`, `sphericalHarmonicY31`: surface eikonal ray
  tracing, exact Hamiltonian derivation, off-sphere errata, exact `v ≡ 1` solution, coupled
  `STVDRK2`–`TVDRK2` scheme, and velocity profiles.

## Source correspondence

* `leuchalee24_NoFormat.tex`:
  - Section 4.1: four-point vortices flow and `E_2`/`E_norm`.
  - Section 4.3: surface eikonal equation, ray-tracing Hamiltonian
    system, coupled `STVDRK2`–`TVDRK2` integrator, `v = 1`, `v = exp(-z^2)`, and `1 + Y_3^1`.

## Formalization Notes

* Section 4.3 (`leuchalee24_NoFormat.tex`, lines 907–908): in `f₁` and `f₂`, the printed factors
  `‖x‖` in the denominators should be `‖x‖^2`, and the `∇v` term in `f₂` agrees with `-∇_x H`
  only on the zero-energy shell `H = 0`; proved via `eikonal_f1_paper_ne_exact_off_sphere` and
  `eikonal_f2_paper_ne_exact_off_sphere`, with exact agreement on `S² ∩ {H = 0}`.
-/

public section

namespace Papers.arxiv_2410_10420

open scoped RealInnerProductSpace
open Metric

private lemma e3_norm_sq (a b c : ℝ) :
    ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma e3_norm_eq_one_of_sq (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [e3_norm_sq, h]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))]

private lemma e3_inner_eq (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⟪(WithLp.toLp 2 ![a₁, b₁, c₁] : EuclideanSpace ℝ (Fin 3)),
      WithLp.toLp 2 ![a₂, b₂, c₂]⟫ = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma hasDerivAt_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} {v : E} {t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun τ ↦ ‖γ τ‖ ^ 2) (2 * ⟪γ t, v⟫) t := by
  have h := (hγ.inner ℝ hγ).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ (real_inner_self_eq_norm_sq (γ τ)).symm)
  convert h using 1
  rw [real_inner_comm (γ t) v]
  ring

/-! ### 1. Section 4.1: Four-Point Vortices Flow and Error Measures -/

section FourPointVortices

/-- First vortex center `x₁ = (1 / √3) (1, -1, 1)` on `S²`. -/
noncomputable def vortex1 : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt 3)⁻¹ • WithLp.toLp 2 ![1, -1, 1]

/-- Definitional unfolding of `vortex1`. -/
theorem vortex1_def : vortex1 = (Real.sqrt 3)⁻¹ • WithLp.toLp 2 ![1, -1, 1] := by rfl

/-- Second vortex center `x₂ = (1 / √3) (1, -1, -1)` on `S²`. -/
noncomputable def vortex2 : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt 3)⁻¹ • WithLp.toLp 2 ![1, -1, -1]

/-- Definitional unfolding of `vortex2`. -/
theorem vortex2_def : vortex2 = (Real.sqrt 3)⁻¹ • WithLp.toLp 2 ![1, -1, -1] := by rfl

/-- Third vortex center `x₃ = (1 / √5) (-2, 1, 0)` on `S²`. -/
noncomputable def vortex3 : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt 5)⁻¹ • WithLp.toLp 2 ![-2, 1, 0]

/-- Definitional unfolding of `vortex3`. -/
theorem vortex3_def : vortex3 = (Real.sqrt 5)⁻¹ • WithLp.toLp 2 ![-2, 1, 0] := by rfl

/-- Fourth vortex center `x₄ = (1 / √2) (-1, -1, 0)` on `S²`. -/
noncomputable def vortex4 : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![-1, -1, 0]

/-- Definitional unfolding of `vortex4`. -/
theorem vortex4_def : vortex4 = (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![-1, -1, 0] := by rfl

/-- Indexed family `i ↦ x_{i+1}` of the four vortex centers on `S²`. -/
noncomputable def vortexCenter : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => vortex1
  | 1 => vortex2
  | 2 => vortex3
  | 3 => vortex4

@[simp, grind =] theorem vortexCenter_zero : vortexCenter 0 = vortex1 := by rfl
@[simp, grind =] theorem vortexCenter_one : vortexCenter 1 = vortex2 := by rfl
@[simp, grind =] theorem vortexCenter_two : vortexCenter 2 = vortex3 := by rfl
@[simp, grind =] theorem vortexCenter_three : vortexCenter 3 = vortex4 := by rfl

/-- Initial point `p₀ = (1, 0, 0)` for the four-point vortices benchmark (and eikonal source). -/
noncomputable def vortexP0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]

/-- Definitional unfolding of `vortexP0`. -/
theorem vortexP0_def : vortexP0 = WithLp.toLp 2 ![1, 0, 0] := by rfl

/-- Four-point vortices vector field `f(x) = ∑_{i=1}^4 (x_i × x) / (2 (1 - ⟪x_i, x⟫))` on `S²`. -/
noncomputable def fourPointVortexField (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  ∑ i : Fin 4, (2 * (1 - ⟪vortexCenter i, x⟫))⁻¹ • (vortexCenter i).cross x

/-- Definitional unfolding of `fourPointVortexField`. -/
theorem fourPointVortexField_def (x : EuclideanSpace ℝ (Fin 3)) :
    fourPointVortexField x =
      ∑ i : Fin 4, (2 * (1 - ⟪vortexCenter i, x⟫))⁻¹ • (vortexCenter i).cross x := by rfl

private lemma norm_inv_sqrt_smul_e3 {a b c r : ℝ} (hr : 0 < r) (hsq : a ^ 2 + b ^ 2 + c ^ 2 = r) :
    ‖(Real.sqrt r)⁻¹ • (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hrt : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hn : ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ = Real.sqrt r := by
    have h1 : ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = Real.sqrt r ^ 2 := by
      rw [e3_norm_sq, hsq, Real.sq_sqrt hr.le]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hrt.le), hn, inv_mul_cancel₀ hrt.ne']

/-- Every vortex center `vortexCenter i` has unit norm. -/
theorem norm_vortexCenter (i : Fin 4) : ‖vortexCenter i‖ = 1 := by
  fin_cases i
  · exact norm_inv_sqrt_smul_e3 (by norm_num) (by norm_num)
  · exact norm_inv_sqrt_smul_e3 (by norm_num) (by norm_num)
  · exact norm_inv_sqrt_smul_e3 (by norm_num) (by norm_num)
  · exact norm_inv_sqrt_smul_e3 (by norm_num) (by norm_num)

/-- Every vortex center `vortexCenter i` lies on the unit sphere `S²`. -/
theorem vortexCenter_mem_sphere (i : Fin 4) :
    vortexCenter i ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  mem_sphere_zero_iff_norm.2 (norm_vortexCenter i)

/-- The initial point `vortexP0 = (1, 0, 0)` has unit norm. -/
theorem norm_vortexP0 : ‖vortexP0‖ = 1 := by
  rw [vortexP0_def]
  exact e3_norm_eq_one_of_sq 1 0 0 (by norm_num)

/-- The initial point `vortexP0 = (1, 0, 0)` lies on `S²`. -/
theorem vortexP0_mem_sphere : vortexP0 ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  mem_sphere_zero_iff_norm.2 norm_vortexP0

/-- Distinct unit vectors `a ≠ x` satisfy `1 - ⟪a, x⟫ > 0`. -/
theorem one_sub_inner_pos_of_norm_eq_one_ne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a x : E} (ha : ‖a‖ = 1) (hx : ‖x‖ = 1) (hne : a ≠ x) :
    0 < 1 - ⟪a, x⟫ := by
  have hpos : 0 < ‖a - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
  rw [norm_sub_sq_real, ha, hx] at hpos
  linarith

/-- Nonsingularity of `fourPointVortexField`: at every point `x ∈ S²` distinct from the four
vortex centers, every denominator factor `1 - ⟪vortexCenter i, x⟫` is strictly positive. -/
theorem one_sub_inner_vortexCenter_pos {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hne : ∀ i : Fin 4, x ≠ vortexCenter i) (i : Fin 4) :
    0 < 1 - ⟪vortexCenter i, x⟫ :=
  one_sub_inner_pos_of_norm_eq_one_ne (norm_vortexCenter i)
    (mem_sphere_zero_iff_norm.1 hx) (hne i).symm

/-- At the initial condition `vortexP0 = (1, 0, 0)`, every denominator factor
`1 - ⟪vortexCenter i, vortexP0⟫` is strictly positive. -/
theorem one_sub_inner_vortexCenter_vortexP0_pos (i : Fin 4) :
    0 < 1 - ⟪vortexCenter i, vortexP0⟫ := by
  have h3 : (1 : ℝ) < Real.sqrt 3 := by
    have : Real.sqrt 1 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa using this
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  fin_cases i
  · change 0 < 1 - ⟪vortexCenter 0, vortexP0⟫
    rw [vortexCenter_zero, vortex1_def, vortexP0_def, real_inner_smul_left, e3_inner_eq]
    have hinv : (Real.sqrt 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h3
    linarith
  · change 0 < 1 - ⟪vortexCenter 1, vortexP0⟫
    rw [vortexCenter_one, vortex2_def, vortexP0_def, real_inner_smul_left, e3_inner_eq]
    have hinv : (Real.sqrt 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h3
    linarith
  · change 0 < 1 - ⟪vortexCenter 2, vortexP0⟫
    rw [vortexCenter_two, vortex3_def, vortexP0_def, real_inner_smul_left, e3_inner_eq]
    have hneg : (Real.sqrt 5)⁻¹ * (-2 : ℝ) < 0 := by
      have : (0 : ℝ) < (Real.sqrt 5)⁻¹ := inv_pos.2 h5
      linarith
    linarith
  · change 0 < 1 - ⟪vortexCenter 3, vortexP0⟫
    rw [vortexCenter_three, vortex4_def, vortexP0_def, real_inner_smul_left, e3_inner_eq]
    have hneg : (Real.sqrt 2)⁻¹ * (-1 : ℝ) < 0 := by
      have : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.2 h2
      linarith
    linarith

/-- Unconditional tangency: `⟪x, fourPointVortexField x⟫ = 0` for all `x ∈ ℝ³`. -/
theorem inner_self_fourPointVortexField (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, fourPointVortexField x⟫ = 0 := by
  rw [fourPointVortexField_def, inner_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [real_inner_smul_right, EuclideanSpace.inner_cross_self, mul_zero]

/-- Symmetric form of tangency: `⟪fourPointVortexField x, x⟫ = 0` for all `x ∈ ℝ³`. -/
theorem inner_fourPointVortexField_self (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪fourPointVortexField x, x⟫ = 0 := by
  rw [real_inner_comm]
  exact inner_self_fourPointVortexField x

/-- Euclidean `L₂` error measure `E_2 = ‖pNum - pExact‖`. -/
noncomputable def e2Error {E : Type*} [NormedAddCommGroup E] (pNum pExact : E) : ℝ :=
  ‖pNum - pExact‖

/-- Definitional unfolding of `e2Error`. -/
theorem e2Error_def {E : Type*} [NormedAddCommGroup E] (pNum pExact : E) :
    e2Error pNum pExact = ‖pNum - pExact‖ := by rfl

@[simp, grind =] theorem e2Error_self {E : Type*} [NormedAddCommGroup E] (p : E) :
    e2Error p p = 0 := by simp [e2Error_def]

/-- `e2Error` is nonnegative. -/
theorem e2Error_nonneg {E : Type*} [NormedAddCommGroup E] (pNum pExact : E) :
    0 ≤ e2Error pNum pExact := by
  rw [e2Error_def]
  exact norm_nonneg _

/-- Unit-sphere norm error measure `E_norm = |‖pNum‖ - 1|`. -/
noncomputable def eNormError {E : Type*} [NormedAddCommGroup E] (pNum : E) : ℝ :=
  |‖pNum‖ - 1|

/-- Definitional unfolding of `eNormError`. -/
theorem eNormError_def {E : Type*} [NormedAddCommGroup E] (pNum : E) :
    eNormError pNum = |‖pNum‖ - 1| := by rfl

/-- `eNormError` is nonnegative. -/
theorem eNormError_nonneg {E : Type*} [NormedAddCommGroup E] (pNum : E) :
    0 ≤ eNormError pNum := by
  rw [eNormError_def]
  exact abs_nonneg _

/-- Any point on the unit sphere has zero norm error (`eNormError = 0`). -/
theorem eNormError_eq_zero_of_mem_sphere {E : Type*} [NormedAddCommGroup E] {pNum : E}
    (hp : pNum ∈ sphere (0 : E) 1) : eNormError pNum = 0 := by
  rw [eNormError_def, mem_sphere_zero_iff_norm.1 hp, sub_self, abs_zero]

/-- Triangle-inequality bound `E_norm(pNum) ≤ E_2(pNum, pExact)` whenever `‖pExact‖ = 1`. -/
theorem eNormError_le_e2Error {E : Type*} [NormedAddCommGroup E] {pNum pExact : E}
    (hpExact : ‖pExact‖ = 1) : eNormError pNum ≤ e2Error pNum pExact := by
  rw [eNormError_def, e2Error_def, ← hpExact]
  exact abs_norm_sub_norm_le pNum pExact

/-- Exact unit-sphere invariance and zero `E_norm` error of `SFE` trajectories for the
four-point vortices flow from `vortexP0`. -/
theorem fourPointVortex_sfe_mem_sphere (h t₀ : ℝ) (n : ℕ) :
    let q := rkTrajectory sfeStep (fun x _ ↦ fourPointVortexField x) h vortexP0 t₀ n
    q ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧ eNormError q = 0 := by
  have hmem := rkTrajectory_sfeStep_mem_sphere
    (fun x _ _ ↦ inner_fourPointVortexField_self x) vortexP0_mem_sphere h t₀ n
  exact ⟨hmem, eNormError_eq_zero_of_mem_sphere hmem⟩

/-- Exact unit-sphere invariance and zero `E_norm` error of `STVDRK2` trajectories for the
four-point vortices flow from `vortexP0`. -/
theorem fourPointVortex_stvdrk2_mem_sphere (h t₀ : ℝ) (n : ℕ) :
    let q := rkTrajectory stvdrk2Step (fun x _ ↦ fourPointVortexField x) h vortexP0 t₀ n
    q ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧ eNormError q = 0 := by
  have hmem := rkTrajectory_stvdrk2Step_mem_sphere
    (fun x _ _ ↦ inner_fourPointVortexField_self x) vortexP0_mem_sphere h t₀ n
  exact ⟨hmem, eNormError_eq_zero_of_mem_sphere hmem⟩

/-- Exact unit-sphere invariance and zero `E_norm` error of `STVDRK3` trajectories for the
four-point vortices flow from `vortexP0`. -/
theorem fourPointVortex_stvdrk3_mem_sphere (h t₀ : ℝ) (n : ℕ) :
    let q := rkTrajectory stvdrk3Step (fun x _ ↦ fourPointVortexField x) h vortexP0 t₀ n
    q ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧ eNormError q = 0 := by
  have hmem := rkTrajectory_stvdrk3Step_mem_sphere
    (fun x _ _ ↦ inner_fourPointVortexField_self x) vortexP0_mem_sphere h t₀ n
  exact ⟨hmem, eNormError_eq_zero_of_mem_sphere hmem⟩

private lemma iterate_mem_sphere {E : Type*} [NormedAddCommGroup E] {step : E → E}
    (hstep : ∀ p : E, p ∈ sphere (0 : E) 1 → step p ∈ sphere (0 : E) 1)
    {p₀ : E} (hp₀ : p₀ ∈ sphere (0 : E) 1) (n : ℕ) : step^[n] p₀ ∈ sphere (0 : E) 1 := by
  induction n generalizing p₀ with
  | zero => exact hp₀
  | succ m ih => rw [Function.iterate_succ_apply]; exact ih (hstep p₀ hp₀)

/-- Exact unit-sphere invariance and zero `E_norm` error of `STVDRK4` trajectories for the
four-point vortices flow from `vortexP0`. -/
theorem fourPointVortex_stvdrk4_mem_sphere (h : ℝ) (n : ℕ) :
    let q := (stvdrk4Step fourPointVortexField h)^[n] vortexP0
    q ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧ eNormError q = 0 := by
  have hmem := iterate_mem_sphere
    (fun _ hp ↦ stvdrk4Step_mem_sphere (fun x _ ↦ inner_fourPointVortexField_self x) hp h)
    vortexP0_mem_sphere n
  exact ⟨hmem, eNormError_eq_zero_of_mem_sphere hmem⟩

/-- Exact unit-sphere invariance and zero `E_norm` error of `SSSPRK(5,4)` trajectories for the
four-point vortices flow from `vortexP0`. -/
theorem fourPointVortex_sssprk54_mem_sphere (h : ℝ) (n : ℕ) :
    let q := (sssprk54Step fourPointVortexField h)^[n] vortexP0
    q ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧ eNormError q = 0 := by
  have hmem := iterate_mem_sphere
    (fun _ hp ↦ sssprk54Step_mem_sphere (fun x _ ↦ inner_fourPointVortexField_self x) hp h)
    vortexP0_mem_sphere n
  exact ⟨hmem, eNormError_eq_zero_of_mem_sphere hmem⟩

/-- Exact unit-sphere invariance and zero `E_norm` error of `SSSPRK(10,4)` trajectories for the
four-point vortices flow from `vortexP0`. -/
theorem fourPointVortex_sssprk104_mem_sphere (h : ℝ) (n : ℕ) :
    let q := (sssprk104Step fourPointVortexField h)^[n] vortexP0
    q ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧ eNormError q = 0 := by
  have hmem := iterate_mem_sphere
    (fun _ hp ↦ sssprk104Step_mem_sphere (fun x _ ↦ inner_fourPointVortexField_self x) hp h)
    vortexP0_mem_sphere n
  exact ⟨hmem, eNormError_eq_zero_of_mem_sphere hmem⟩

end FourPointVortices

/-! ### 2. Section 4.3: Surface Eikonal Equation and Ray Tracing -/

section SurfaceEikonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Surface gradient projection onto the tangent hyperplane orthogonal to `x`:
`∇_{S} g = g - ⟪n, g⟫ • n` where `n = sphereProj x`. -/
noncomputable def surfaceGrad (x g : E) : E :=
  g - ⟪sphereProj x, g⟫ • sphereProj x

/-- Definitional unfolding of `surfaceGrad`. -/
theorem surfaceGrad_def (x g : E) :
    surfaceGrad x g = g - ⟪sphereProj x, g⟫ • sphereProj x := by rfl

/-- Explicit `‖x‖^2`-denominator formula `surfaceGrad x g = g - (⟪x, g⟫ / ‖x‖^2) • x`
for `x ≠ 0`. -/
theorem surfaceGrad_eq_sub_div_norm_sq {x : E} (hx : x ≠ 0) (g : E) :
    surfaceGrad x g = g - (⟪x, g⟫ / ‖x‖ ^ 2) • x := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [surfaceGrad_def, sphereProj_def, real_inner_smul_left, smul_smul]
  congr 2
  field_simp [hnx]

/-- On the unit sphere `‖x‖ = 1`, `surfaceGrad x g = g - ⟪x, g⟫ • x`. -/
theorem surfaceGrad_of_norm_eq_one {x : E} (hx : ‖x‖ = 1) (g : E) :
    surfaceGrad x g = g - ⟪x, g⟫ • x := by
  rw [surfaceGrad_def, sphereProj_of_norm_eq_one hx]

/-- `surfaceGrad x g` is orthogonal to `x` for every `x ≠ 0`. -/
theorem inner_self_surfaceGrad {x : E} (hx : x ≠ 0) (g : E) :
    ⟪x, surfaceGrad x g⟫ = 0 := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [surfaceGrad_eq_sub_div_norm_sq hx, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (pow_ne_zero 2 hnx), sub_self]

/-- Pythagorean norm-squared identity `‖surfaceGrad x g‖^2 = ‖g‖^2 - ⟪sphereProj x, g⟫^2`
for every `x ≠ 0`. -/
theorem norm_sq_surfaceGrad {x : E} (hx : x ≠ 0) (g : E) :
    ‖surfaceGrad x g‖ ^ 2 = ‖g‖ ^ 2 - ⟪sphereProj x, g⟫ ^ 2 := by
  have hsp : ‖sphereProj x‖ = 1 := norm_sphereProj hx
  rw [surfaceGrad_def, norm_sub_sq_real, real_inner_smul_right, real_inner_comm g (sphereProj x),
    norm_smul, Real.norm_eq_abs, hsp, mul_one, sq_abs]
  ring

/-- Surface eikonal Hamiltonian `H(x, k) = (1/2) (v(x)^2 (‖k‖^2 - ⟪n, k⟫^2) - 1)` with
`n = sphereProj x`. -/
noncomputable def eikonalHamiltonian (v : E → ℝ) (x k : E) : ℝ :=
  (1 / 2 : ℝ) * (v x ^ 2 * (‖k‖ ^ 2 - ⟪sphereProj x, k⟫ ^ 2) - 1)

/-- Definitional unfolding of `eikonalHamiltonian`. -/
theorem eikonalHamiltonian_def (v : E → ℝ) (x k : E) :
    eikonalHamiltonian v x k =
      (1 / 2 : ℝ) * (v x ^ 2 * (‖k‖ ^ 2 - ⟪sphereProj x, k⟫ ^ 2) - 1) := by rfl

/-- Explicit `‖x‖^2`-denominator formula for `eikonalHamiltonian` when `x ≠ 0`. -/
theorem eikonalHamiltonian_eq_of_ne_zero (v : E → ℝ) {x : E} (_hx : x ≠ 0) (k : E) :
    eikonalHamiltonian v x k =
      (1 / 2 : ℝ) * (v x ^ 2 * (‖k‖ ^ 2 - ⟪x, k⟫ ^ 2 / ‖x‖ ^ 2) - 1) := by
  rw [eikonalHamiltonian_def, sphereProj_def, real_inner_smul_left, mul_pow, inv_pow,
    div_eq_inv_mul]
  ring

/-- Equivalence between the zero-energy shell `H(x, k) = 0` and the surface eikonal equation
`‖surfaceGrad x k‖ = 1 / v x` for `x ≠ 0` and `0 < v x`. -/
theorem eikonalHamiltonian_eq_zero_iff {v : E → ℝ} {x k : E} (hx : x ≠ 0) (hv : 0 < v x) :
    eikonalHamiltonian v x k = 0 ↔ ‖surfaceGrad x k‖ = (v x)⁻¹ := by
  rw [eikonalHamiltonian_def, ← norm_sq_surfaceGrad hx k]
  constructor
  · intro hH
    have hsq : (v x * ‖surfaceGrad x k‖) ^ 2 = 1 := by
      have : v x ^ 2 * ‖surfaceGrad x k‖ ^ 2 = 1 := by linarith
      linarith [mul_pow (v x) ‖surfaceGrad x k‖ 2]
    have h1 : v x * ‖surfaceGrad x k‖ = 1 := by
      nlinarith [mul_nonneg hv.le (norm_nonneg (surfaceGrad x k))]
    exact eq_inv_of_mul_eq_one_right h1
  · intro heq
    rw [heq, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hv.ne'), sub_self, mul_zero]

/-- Exact `k`-gradient `∇_k H(x, k) = v(x)^2 • (k - (⟪x, k⟫ / ‖x‖^2) • x)` of the surface
eikonal Hamiltonian. -/
noncomputable def eikonalF1Exact (v : E → ℝ) (x k : E) : E :=
  v x ^ 2 • (k - (⟪x, k⟫ / ‖x‖ ^ 2) • x)

/-- Definitional unfolding of `eikonalF1Exact`. -/
theorem eikonalF1Exact_def (v : E → ℝ) (x k : E) :
    eikonalF1Exact v x k = v x ^ 2 • (k - (⟪x, k⟫ / ‖x‖ ^ 2) • x) := by rfl

/-- Exact negative `x`-gradient `-∇_x H(x, k)` of the surface eikonal Hamiltonian. -/
noncomputable def eikonalF2Exact (v : E → ℝ) (gradV : E → E) (x k : E) : E :=
  (v x ^ 2 * ⟪x, k⟫ / ‖x‖ ^ 2) • (k - (⟪x, k⟫ / ‖x‖ ^ 2) • x) -
    (v x * (‖k‖ ^ 2 - ⟪x, k⟫ ^ 2 / ‖x‖ ^ 2)) • gradV x

/-- Definitional unfolding of `eikonalF2Exact`. -/
theorem eikonalF2Exact_def (v : E → ℝ) (gradV : E → E) (x k : E) :
    eikonalF2Exact v gradV x k =
      (v x ^ 2 * ⟪x, k⟫ / ‖x‖ ^ 2) • (k - (⟪x, k⟫ / ‖x‖ ^ 2) • x) -
        (v x * (‖k‖ ^ 2 - ⟪x, k⟫ ^ 2 / ‖x‖ ^ 2)) • gradV x := by rfl

/-- Paper's printed ray-tracing position RHS `f₁(x, k) = v(x)^2 [k - (x · k) x / ‖x‖]`. -/
noncomputable def eikonalF1Paper (v : E → ℝ) (x k : E) : E :=
  v x ^ 2 • (k - ⟪x, k⟫ • sphereProj x)

/-- Definitional unfolding of `eikonalF1Paper`. -/
theorem eikonalF1Paper_def (v : E → ℝ) (x k : E) :
    eikonalF1Paper v x k = v x ^ 2 • (k - ⟪x, k⟫ • sphereProj x) := by rfl

/-- Paper's printed ray-tracing slowness RHS
`f₂(x, k) = (v(x)^2 (x · k) / ‖x‖) [k - ((x · k) / ‖x‖) x] - (1 / v(x)) ∇v(x)`. -/
noncomputable def eikonalF2Paper (v : E → ℝ) (gradV : E → E) (x k : E) : E :=
  (v x ^ 2 * ⟪x, k⟫ / ‖x‖) • (k - (⟪x, k⟫ / ‖x‖) • x) - (v x)⁻¹ • gradV x

/-- Definitional unfolding of `eikonalF2Paper`. -/
theorem eikonalF2Paper_def (v : E → ℝ) (gradV : E → E) (x k : E) :
    eikonalF2Paper v gradV x k =
      (v x ^ 2 * ⟪x, k⟫ / ‖x‖) • (k - (⟪x, k⟫ / ‖x‖) • x) - (v x)⁻¹ • gradV x := by rfl

/-- Unconditional tangency of `eikonalF1Exact`: `⟪x, eikonalF1Exact v x k⟫ = 0` for all `x, k`. -/
theorem inner_self_eikonalF1Exact (v : E → ℝ) (x k : E) :
    ⟪x, eikonalF1Exact v x k⟫ = 0 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    rw [eikonalF1Exact_def, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (pow_ne_zero 2 hnx), sub_self, mul_zero]

/-- Symmetric form: `⟪eikonalF1Exact v x k, x⟫ = 0` for all `x, k`. -/
theorem inner_eikonalF1Exact_self (v : E → ℝ) (x k : E) :
    ⟪eikonalF1Exact v x k, x⟫ = 0 := by
  rw [real_inner_comm]
  exact inner_self_eikonalF1Exact v x k

private lemma hasFDerivAt_norm_sq_e (x : E) :
    HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
    (real_inner_self_eq_norm_sq y).symm)).congr_fderiv ?_
  ext δ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply, innerSL_apply_apply,
    id_eq, real_inner_comm x δ, smul_eq_mul]
  ring

/-- Exact Fréchet derivative of `k ↦ eikonalHamiltonian v x k` equals
`innerSL ℝ (eikonalF1Exact v x k)` for every `x ≠ 0`. -/
theorem hasFDerivAt_eikonalHamiltonian_snd (v : E → ℝ) {x : E} (hx : x ≠ 0) (k : E) :
    HasFDerivAt (fun k' ↦ eikonalHamiltonian v x k')
      (innerSL ℝ (eikonalF1Exact v x k)) k := by
  have heq : (fun k' ↦ eikonalHamiltonian v x k') =
      fun k' ↦ (1 / 2 : ℝ) * (v x ^ 2 * (‖k'‖ ^ 2 - ⟪x, k'⟫ ^ 2 / ‖x‖ ^ 2) - 1) :=
    funext fun k' ↦ eikonalHamiltonian_eq_of_ne_zero v hx k'
  rw [heq]
  have hnorm : HasFDerivAt (fun k' : E ↦ ‖k'‖ ^ 2) ((2 : ℝ) • innerSL ℝ k) k :=
    hasFDerivAt_norm_sq_e k
  have hxk : HasFDerivAt (fun k' : E ↦ ⟪x, k'⟫) (innerSL ℝ x) k :=
    (innerSL ℝ x).hasFDerivAt
  have hxk2 : HasFDerivAt (fun k' : E ↦ ⟪x, k'⟫ ^ 2 / ‖x‖ ^ 2)
      ((2 * ⟪x, k⟫ / ‖x‖ ^ 2) • innerSL ℝ x) k := by
    have h := (hxk.pow 2).mul_const (‖x‖ ^ 2)⁻¹
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun k' ↦
      div_eq_mul_inv _ _)).congr_fderiv ?_
    ext δ
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have htot := (((hnorm.sub hxk2).const_mul (v x ^ 2)).sub_const 1).const_mul (1 / 2 : ℝ)
  refine htot.congr_fderiv ?_
  ext δ
  simp only [sub_apply, smul_apply, innerSL_apply_apply, eikonalF1Exact_def,
    real_inner_smul_left, inner_sub_left, smul_eq_mul]
  ring

/-- Exact Fréchet derivative of `x ↦ eikonalHamiltonian v x k` equals
`innerSL ℝ (-eikonalF2Exact v gradV x k)` whenever `x ≠ 0` and
`HasFDerivAt v (innerSL ℝ (gradV x)) x`. -/
theorem hasFDerivAt_eikonalHamiltonian_fst {v : E → ℝ} {gradV : E → E} {x : E}
    (hx : x ≠ 0) (hv : HasFDerivAt v (innerSL ℝ (gradV x)) x) (k : E) :
    HasFDerivAt (fun x' ↦ eikonalHamiltonian v x' k)
      (innerSL ℝ (-eikonalF2Exact v gradV x k)) x := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hnx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnx
  have hev : (fun x' ↦ eikonalHamiltonian v x' k) =ᶠ[nhds x]
      fun x' ↦ (1 / 2 : ℝ) * (v x' ^ 2 * (‖k‖ ^ 2 - ⟪x', k⟫ ^ 2 / ‖x'‖ ^ 2) - 1) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with x' hx'
    exact eikonalHamiltonian_eq_of_ne_zero v hx' k
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
  have hnorm : HasFDerivAt (fun x' : E ↦ ‖x'‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x :=
    hasFDerivAt_norm_sq_e x
  have hxk : HasFDerivAt (fun x' : E ↦ ⟪x', k⟫) (innerSL ℝ k) x := by
    have h := (innerSL ℝ k).hasFDerivAt (x := x)
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x' ↦ real_inner_comm k x')
  have hquo : HasFDerivAt (fun x' : E ↦ ⟪x', k⟫ ^ 2 / ‖x'‖ ^ 2)
      ((2 * ⟪x, k⟫ / ‖x‖ ^ 2) • innerSL ℝ k -
        (2 * ⟪x, k⟫ ^ 2 / (‖x‖ ^ 2) ^ 2) • innerSL ℝ x) x := by
    have hxk_sq : HasFDerivAt (fun x' : E ↦ ⟪x', k⟫ ^ 2)
        ((2 • ⟪x, k⟫ ^ (2 - 1)) • innerSL ℝ k) x := hxk.pow 2
    have hinv : HasFDerivAt (fun x' : E ↦ (‖x'‖ ^ 2)⁻¹)
        ((-((‖x‖ ^ 2) ^ 2)⁻¹) • ((2 : ℝ) • innerSL ℝ x)) x :=
      (hasDerivAt_inv hnx2).comp_hasFDerivAt x hnorm
    have h := (hxk_sq.mul hinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x' ↦ div_eq_mul_inv _ _)
    refine h.congr_fderiv ?_
    ext δ
    simp only [add_apply, sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hnx]
    ring
  have hg := (hasFDerivAt_const (‖k‖ ^ 2) x).sub hquo
  have hv2 : HasFDerivAt (fun x' : E ↦ v x' ^ 2)
      ((2 • v x ^ (2 - 1)) • innerSL ℝ (gradV x)) x := hv.pow 2
  have htot := (((hv2.mul hg).sub_const 1).const_mul (1 / 2 : ℝ))
  refine htot.congr_fderiv ?_
  ext δ
  simp only [add_apply, sub_apply, smul_apply, zero_apply, Pi.sub_apply,
    innerSL_apply_apply, eikonalF2Exact_def, inner_neg_left, inner_sub_left,
    real_inner_smul_left, smul_eq_mul]
  field_simp [hnx]
  ring

/-- On the unit sphere `‖x‖ = 1`, `eikonalF1Exact` agrees verbatim with `eikonalF1Paper`. -/
theorem eikonalF1Exact_eq_paper_of_norm_eq_one (v : E → ℝ) {x : E} (hx : ‖x‖ = 1) (k : E) :
    eikonalF1Exact v x k = eikonalF1Paper v x k := by
  rw [eikonalF1Exact_def, eikonalF1Paper_def, hx, one_pow, div_one, sphereProj_of_norm_eq_one hx]

/-- On the unit sphere `‖x‖ = 1` and the zero-energy shell `H(x, k) = 0`,
`eikonalF2Exact` agrees verbatim with the paper's `eikonalF2Paper`. -/
theorem eikonalF2Exact_eq_paper_of_norm_eq_one_and_zero_energy {v : E → ℝ} (gradV : E → E)
    {x k : E} (hx : ‖x‖ = 1) (hH : eikonalHamiltonian v x k = 0) :
    eikonalF2Exact v gradV x k = eikonalF2Paper v gradV x k := by
  rw [eikonalHamiltonian_def, sphereProj_of_norm_eq_one hx] at hH
  have hshell : v x ^ 2 * (‖k‖ ^ 2 - ⟪x, k⟫ ^ 2) = 1 := by linarith
  have hcoeff : v x * (‖k‖ ^ 2 - ⟪x, k⟫ ^ 2) = (v x)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    linarith [sq (v x)]
  rw [eikonalF2Exact_def, eikonalF2Paper_def, hx, one_pow, div_one, div_one, div_one, hcoeff]

/-- Travel-time equation `u'(t) = ⟪k, ∇_k H(x, k)⟫ = 1` on the zero-energy shell `H(x, k) = 0`
for every `x ≠ 0`. -/
theorem inner_k_eikonalF1Exact_eq_one {v : E → ℝ} {x k : E} (hx : x ≠ 0)
    (hH : eikonalHamiltonian v x k = 0) :
    ⟪k, eikonalF1Exact v x k⟫ = 1 := by
  rw [eikonalHamiltonian_eq_of_ne_zero v hx] at hH
  rw [eikonalF1Exact_def, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_smul_right, real_inner_comm x k]
  have h1 : ⟪x, k⟫ / ‖x‖ ^ 2 * ⟪x, k⟫ = ⟪x, k⟫ ^ 2 / ‖x‖ ^ 2 := by ring
  rw [h1]
  linarith

/-- Conservation of the unit sphere `‖x(t)‖ = 1` and Hamiltonian `H(x(t), k(t)) = H(x(0), k(0))`
along any smooth solution `(x(t), k(t))` of the exact ray-tracing system. -/
theorem eikonal_hamiltonian_and_sphere_invariant {v : E → ℝ} {gradV : E → E} {x k : ℝ → E}
    (hx0 : ‖x 0‖ = 1)
    (hv : ∀ t : ℝ, HasFDerivAt v (innerSL ℝ (gradV (x t))) (x t))
    (hx : ∀ t : ℝ, HasDerivAt x (eikonalF1Exact v (x t) (k t)) t)
    (hk : ∀ t : ℝ, HasDerivAt k (eikonalF2Exact v gradV (x t) (k t)) t) (t : ℝ) :
    ‖x t‖ = 1 ∧ eikonalHamiltonian v (x t) (k t) = eikonalHamiltonian v (x 0) (k 0) := by
  have hnorm : ∀ s : ℝ, ‖x s‖ = 1 := fun s ↦ by
    have hc := norm_eq_norm_zero_of_hasDerivAt_inner_zero hx
      (fun τ ↦ inner_eikonalF1Exact_self v (x τ) (k τ)) s
    rwa [hx0] at hc
  refine ⟨hnorm t, ?_⟩
  have hHder : ∀ s : ℝ, HasDerivAt (fun τ ↦ eikonalHamiltonian v (x τ) (k τ)) 0 s := by
    intro s
    have hcongr : (fun τ ↦ eikonalHamiltonian v (x τ) (k τ)) =
        fun τ ↦ (1 / 2 : ℝ) * (v (x τ) ^ 2 * (‖k τ‖ ^ 2 - ⟪x τ, k τ⟫ ^ 2) - 1) := by
      ext τ
      rw [eikonalHamiltonian_def, sphereProj_of_norm_eq_one (hnorm τ)]
    rw [hcongr]
    have hv_t : HasDerivAt (fun τ ↦ v (x τ)) ⟪gradV (x s), eikonalF1Exact v (x s) (k s)⟫ s := by
      have hcomp := (hv s).comp_hasDerivAt s (hx s)
      simpa [Function.comp_def, innerSL_apply_apply] using hcomp
    have hk2 : HasDerivAt (fun τ ↦ ‖k τ‖ ^ 2)
        (2 * ⟪k s, eikonalF2Exact v gradV (x s) (k s)⟫) s :=
      hasDerivAt_norm_sq (hk s)
    have hxk : HasDerivAt (fun τ ↦ ⟪x τ, k τ⟫)
        (⟪x s, eikonalF2Exact v gradV (x s) (k s)⟫ +
          ⟪eikonalF1Exact v (x s) (k s), k s⟫) s := (hx s).inner ℝ (hk s)
    have hdiff := ((((hv_t.pow 2).mul (hk2.sub (hxk.pow 2))).sub_const 1).const_mul (1 / 2 : ℝ))
    refine hdiff.congr_deriv ?_
    have hf1 : eikonalF1Exact v (x s) (k s) = v (x s) ^ 2 • (k s - ⟪x s, k s⟫ • x s) := by
      rw [eikonalF1Exact_def, hnorm s, one_pow, div_one]
    have hf2 : eikonalF2Exact v gradV (x s) (k s) =
        (v (x s) ^ 2 * ⟪x s, k s⟫) • (k s - ⟪x s, k s⟫ • x s) -
          (v (x s) * (‖k s‖ ^ 2 - ⟪x s, k s⟫ ^ 2)) • gradV (x s) := by
      rw [eikonalF2Exact_def, hnorm s, one_pow, div_one, div_one, div_one]
    have h12 : ⟪eikonalF1Exact v (x s) (k s), k s⟫ =
        v (x s) ^ 2 * (‖k s‖ ^ 2 - ⟪x s, k s⟫ ^ 2) := by
      rw [hf1, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      ring
    have hkf2 : ⟪k s, eikonalF2Exact v gradV (x s) (k s)⟫ =
        v (x s) ^ 2 * ⟪x s, k s⟫ * (‖k s‖ ^ 2 - ⟪x s, k s⟫ ^ 2) -
          v (x s) * (‖k s‖ ^ 2 - ⟪x s, k s⟫ ^ 2) * ⟪k s, gradV (x s)⟫ := by
      rw [hf2, inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_smul_right, real_inner_comm (k s) (x s)]
      ring
    have hxf2 : ⟪x s, eikonalF2Exact v gradV (x s) (k s)⟫ =
        -(v (x s) * (‖k s‖ ^ 2 - ⟪x s, k s⟫ ^ 2)) * ⟪x s, gradV (x s)⟫ := by
      rw [hf2, inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_sub_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm s]
      ring
    have hgf1 : ⟪gradV (x s), eikonalF1Exact v (x s) (k s)⟫ =
        v (x s) ^ 2 * (⟪k s, gradV (x s)⟫ - ⟪x s, k s⟫ * ⟪x s, gradV (x s)⟫) := by
      rw [hf1, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
        real_inner_comm (gradV (x s)) (k s), real_inner_comm (gradV (x s)) (x s)]
    simp only [Pi.pow_apply, Pi.sub_apply]
    rw [h12, hkf2, hxf2, hgf1]
    ring
  exact is_const_of_deriv_eq_zero (fun s ↦ (hHder s).differentiableAt)
    (fun s ↦ (hHder s).deriv) t 0

/-- Off-sphere erratum disproof for the paper's `f₁` formula (Section 4.3, line 907): at
`x = (2, 0, 0)`, `k = (1, 0, 0)`, `v ≡ 1`, `eikonalF1Paper` gives `(-1, 0, 0)` (not even
orthogonal to `x`), whereas the exact gradient `∇_k H` is `(0, 0, 0)`. -/
theorem eikonal_f1_paper_ne_exact_off_sphere :
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 0]
    let k : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let v : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    eikonalF1Paper v x k = WithLp.toLp 2 ![-1, 0, 0] ∧
      eikonalF1Exact v x k = 0 ∧
      ⟪x, eikonalF1Paper v x k⟫ ≠ 0 ∧
      eikonalF1Paper v x k ≠ eikonalF1Exact v x k ∧
      ¬ HasFDerivAt (fun k' ↦ eikonalHamiltonian v x k')
          (innerSL ℝ (eikonalF1Paper v x k)) k := by
  intro x k v
  have hnx : ‖x‖ = 2 := by
    have hsq : ‖x‖ ^ 2 = 4 := by
      change ‖(WithLp.toLp 2 ![2, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 4
      rw [e3_norm_sq]; norm_num
    nlinarith [norm_nonneg x]
  have hxk : ⟪x, k⟫ = 2 := by simpa [x, k] using e3_inner_eq 2 0 0 1 0 0
  have hsp : sphereProj x = WithLp.toLp 2 ![1, 0, 0] := by
    rw [sphereProj_def, hnx]
    ext i; fin_cases i <;> simp [x]
  have hpaper : eikonalF1Paper v x k = WithLp.toLp 2 ![-1, 0, 0] := by
    rw [eikonalF1Paper_def, hxk, hsp]
    ext i; fin_cases i <;> simp [v, k]; norm_num
  have hexact : eikonalF1Exact v x k = 0 := by
    rw [eikonalF1Exact_def, hxk, hnx]
    ext i; fin_cases i <;> simp [v, x, k]; norm_num
  have hne : eikonalF1Paper v x k ≠ eikonalF1Exact v x k := by
    rw [hpaper, hexact]
    intro h0
    have h := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) h0
    simp at h
  have hnot_orth : ⟪x, eikonalF1Paper v x k⟫ ≠ 0 := by
    rw [hpaper]
    have hi : ⟪x, WithLp.toLp 2 ![-1, 0, 0]⟫ = -2 := by
      simpa [x] using e3_inner_eq 2 0 0 (-1) 0 0
    rw [hi]; norm_num
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnx; norm_num at hnx
  have hnot_der : ¬ HasFDerivAt (fun k' ↦ eikonalHamiltonian v x k')
      (innerSL ℝ (eikonalF1Paper v x k)) k := by
    intro hder
    have huniq := hder.unique (hasFDerivAt_eikonalHamiltonian_snd v hx0 k)
    have heval := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ L x) huniq
    simp only [innerSL_apply_apply, hexact, inner_zero_left] at heval
    exact hnot_orth (by rwa [real_inner_comm])
  exact ⟨hpaper, hexact, hnot_orth, hne, hnot_der⟩

/-- Off-sphere erratum disproof for the paper's `f₂` formula (Section 4.3, line 908): at
`x = (2, 0, 0)`, `k = (1, 1, 0)`, `v ≡ 1`, `gradV ≡ 0` (which even satisfies `H(x, k) = 0`),
`eikonalF2Paper` gives `(-1, 1, 0)`, whereas exact `-∇_x H` is `(0, 1/2, 0)`. -/
theorem eikonal_f2_paper_ne_exact_off_sphere :
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 0]
    let k : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
    let v : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let gradV : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
    eikonalHamiltonian v x k = 0 ∧
      eikonalF2Paper v gradV x k = WithLp.toLp 2 ![-1, 1, 0] ∧
      eikonalF2Exact v gradV x k = WithLp.toLp 2 ![0, 1 / 2, 0] ∧
      eikonalF2Paper v gradV x k ≠ eikonalF2Exact v gradV x k ∧
      ¬ HasFDerivAt (fun x' ↦ eikonalHamiltonian v x' k)
          (innerSL ℝ (-eikonalF2Paper v gradV x k)) x := by
  intro x k v gradV
  have hnx : ‖x‖ = 2 := by
    have hsq : ‖x‖ ^ 2 = 4 := by
      change ‖(WithLp.toLp 2 ![2, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 4
      rw [e3_norm_sq]; norm_num
    nlinarith [norm_nonneg x]
  have hnk2 : ‖k‖ ^ 2 = 2 := by
    change ‖(WithLp.toLp 2 ![1, 1, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 2
    rw [e3_norm_sq]; norm_num
  have hxk : ⟪x, k⟫ = 2 := by simpa [x, k] using e3_inner_eq 2 0 0 1 1 0
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnx; norm_num at hnx
  have hH0 : eikonalHamiltonian v x k = 0 := by
    rw [eikonalHamiltonian_eq_of_ne_zero v hx0, hnk2, hxk, hnx]
    dsimp only [v]; norm_num
  have hpaper : eikonalF2Paper v gradV x k = WithLp.toLp 2 ![-1, 1, 0] := by
    rw [eikonalF2Paper_def, hxk, hnx]
    ext i; fin_cases i <;> simp [v, gradV, x, k]; norm_num
  have hexact : eikonalF2Exact v gradV x k = WithLp.toLp 2 ![0, 1 / 2, 0] := by
    rw [eikonalF2Exact_def, hxk, hnx]
    ext i; fin_cases i <;> simp [v, gradV, x, k] <;> norm_num
  have hne : eikonalF2Paper v gradV x k ≠ eikonalF2Exact v gradV x k := by
    rw [hpaper, hexact]
    intro h0
    have h := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) h0
    simp at h
  have hnot_der : ¬ HasFDerivAt (fun x' ↦ eikonalHamiltonian v x' k)
      (innerSL ℝ (-eikonalF2Paper v gradV x k)) x := by
    intro hder
    have hv : HasFDerivAt v (innerSL ℝ (gradV x)) x := by
      have h0 : innerSL ℝ (gradV x) = 0 := by ext u; simp [gradV]
      rw [h0]
      exact hasFDerivAt_const (1 : ℝ) x
    have huniq := hder.unique (hasFDerivAt_eikonalHamiltonian_fst hx0 hv k)
    have heval := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ L x) huniq
    simp only [innerSL_apply_apply, inner_neg_left, hpaper, hexact] at heval
    have hi1 : ⟪WithLp.toLp 2 ![-1, 1, 0], x⟫ = -2 := by
      simpa [x] using e3_inner_eq (-1) 1 0 2 0 0
    have hi2 : ⟪WithLp.toLp 2 ![0, 1 / 2, 0], x⟫ = 0 := by
      simpa [x] using e3_inner_eq 0 (1 / 2) 0 2 0 0
    rw [hi1, hi2] at heval
    norm_num at heval
  exact ⟨hH0, hpaper, hexact, hne, hnot_der⟩

/-- Exact ray position `x(t) = cos t • x_s + sin t • k₀` for constant velocity `v ≡ 1`. -/
noncomputable def eikonalConstVelX (x_s k₀ : E) (t : ℝ) : E :=
  Real.cos t • x_s + Real.sin t • k₀

/-- Definitional unfolding of `eikonalConstVelX`. -/
theorem eikonalConstVelX_def (x_s k₀ : E) (t : ℝ) :
    eikonalConstVelX x_s k₀ t = Real.cos t • x_s + Real.sin t • k₀ := by rfl

/-- Exact ray slowness vector
`k(t) = (t cos t - sin t) • x_s + (t sin t + cos t) • k₀` for constant velocity `v ≡ 1`. -/
noncomputable def eikonalConstVelK (x_s k₀ : E) (t : ℝ) : E :=
  (t * Real.cos t - Real.sin t) • x_s + (t * Real.sin t + Real.cos t) • k₀

/-- Definitional unfolding of `eikonalConstVelK`. -/
theorem eikonalConstVelK_def (x_s k₀ : E) (t : ℝ) :
    eikonalConstVelK x_s k₀ t =
      (t * Real.cos t - Real.sin t) • x_s + (t * Real.sin t + Real.cos t) • k₀ := by rfl

@[simp, grind =] theorem eikonalConstVelX_zero (x_s k₀ : E) :
    eikonalConstVelX x_s k₀ 0 = x_s := by simp [eikonalConstVelX_def]

@[simp, grind =] theorem eikonalConstVelK_zero (x_s k₀ : E) :
    eikonalConstVelK x_s k₀ 0 = k₀ := by simp [eikonalConstVelK_def]

/-- Along the constant-velocity `v ≡ 1` ray, `‖x(t)‖ = 1` for all `t : ℝ`. -/
theorem norm_eikonalConstVelX {x_s k₀ : E} (hx : ‖x_s‖ = 1) (hk : ‖k₀‖ = 1)
    (horth : ⟪x_s, k₀⟫ = 0) (t : ℝ) :
    ‖eikonalConstVelX x_s k₀ t‖ = 1 := by
  rw [eikonalConstVelX_def]
  exact Metric.norm_cos_smul_add_sin_smul_of_norm_eq zero_le_one hx hk horth t

/-- Inner product `⟪x(t), k(t)⟫ = t` along the constant-velocity `v ≡ 1` ray. -/
theorem inner_eikonalConstVelX_K {x_s k₀ : E} (hx : ‖x_s‖ = 1) (hk : ‖k₀‖ = 1)
    (horth : ⟪x_s, k₀⟫ = 0) (t : ℝ) :
    ⟪eikonalConstVelX x_s k₀ t, eikonalConstVelK x_s k₀ t⟫ = t := by
  have hkx : ⟪k₀, x_s⟫ = 0 := by rwa [real_inner_comm]
  rw [eikonalConstVelX_def, eikonalConstVelK_def, inner_add_left, inner_add_right,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    hx, hk, horth, hkx]
  linear_combination t * Real.cos_sq_add_sin_sq t

/-- Exact verification that `(eikonalConstVelX, eikonalConstVelK)` solves the `v ≡ 1` surface
eikonal ray-tracing ODEs on the zero-energy shell `H = 0` for all `t : ℝ`. -/
theorem eikonalConstVel_solves_ode {x_s k₀ : E} (hx : ‖x_s‖ = 1) (hk : ‖k₀‖ = 1)
    (horth : ⟪x_s, k₀⟫ = 0) (t : ℝ) :
    HasDerivAt (eikonalConstVelX x_s k₀)
      (eikonalF1Exact (fun _ ↦ 1) (eikonalConstVelX x_s k₀ t) (eikonalConstVelK x_s k₀ t)) t ∧
    HasDerivAt (eikonalConstVelK x_s k₀)
      (eikonalF2Exact (fun _ ↦ 1) (fun _ ↦ 0)
        (eikonalConstVelX x_s k₀ t) (eikonalConstVelK x_s k₀ t)) t ∧
    eikonalHamiltonian (fun _ ↦ 1) (eikonalConstVelX x_s k₀ t) (eikonalConstVelK x_s k₀ t) = 0 := by
  have hnx : ‖eikonalConstVelX x_s k₀ t‖ = 1 := norm_eikonalConstVelX hx hk horth t
  have hxk : ⟪eikonalConstVelX x_s k₀ t, eikonalConstVelK x_s k₀ t⟫ = t :=
    inner_eikonalConstVelX_K hx hk horth t
  have hkx : ⟪k₀, x_s⟫ = 0 := by rwa [real_inner_comm]
  have htan : eikonalConstVelK x_s k₀ t - t • eikonalConstVelX x_s k₀ t =
      (-Real.sin t) • x_s + Real.cos t • k₀ := by
    rw [eikonalConstVelK_def, eikonalConstVelX_def]; module
  have hdx : HasDerivAt (eikonalConstVelX x_s k₀)
      ((-Real.sin t) • x_s + Real.cos t • k₀) t := by
    have h := ((Real.hasDerivAt_cos t).smul_const x_s).fun_add
      ((Real.hasDerivAt_sin t).smul_const k₀)
    exact h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ eikonalConstVelX_def x_s k₀ τ)
  have hdk : HasDerivAt (eikonalConstVelK x_s k₀)
      (t • ((-Real.sin t) • x_s + Real.cos t • k₀)) t := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ τ * Real.cos τ - Real.sin τ) (-t * Real.sin t) t := by
      have h := ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_cos t)).fun_sub
        (Real.hasDerivAt_sin t)
      refine h.congr_deriv ?_
      simp only [id_eq]; ring
    have h2 : HasDerivAt (fun τ : ℝ ↦ τ * Real.sin τ + Real.cos τ) (t * Real.cos t) t := by
      have h := ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_sin t)).fun_add
        (Real.hasDerivAt_cos t)
      refine h.congr_deriv ?_
      simp only [id_eq]; ring
    have hadd := (h1.smul_const x_s).fun_add (h2.smul_const k₀)
    refine (hadd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ eikonalConstVelK_def x_s k₀ τ)).congr_deriv ?_
    rw [smul_add, smul_smul, smul_smul]
    congr 2; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [eikonalF1Exact_def, hnx, hxk, one_pow, div_one, one_smul, htan]
    exact hdx
  · rw [eikonalF2Exact_def, hnx, hxk, one_pow, div_one, div_one, one_mul, smul_zero, sub_zero,
      htan]
    exact hdk
  · rw [eikonalHamiltonian_def, sphereProj_of_norm_eq_one hnx, hxk]
    have hksq : ‖eikonalConstVelK x_s k₀ t‖ ^ 2 = t ^ 2 + 1 := by
      rw [← real_inner_self_eq_norm_sq, eikonalConstVelK_def, inner_add_left, inner_add_right,
        inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        hx, hk, horth, hkx]
      linear_combination (t ^ 2 + 1) * Real.cos_sq_add_sin_sq t
    rw [hksq]
    ring

/-- At `t = π / 2`, the constant-velocity `v ≡ 1` wavefront satisfies
`sphericalDist 1 (x(π / 2)) x_s = π / 2` (exact zero wavefront error in Section 4.3). -/
theorem sphericalDist_eikonalConstVelX_pi_div_two {x_s k₀ : E} (hx : ‖x_s‖ = 1) (hk : ‖k₀‖ = 1)
    (horth : ⟪x_s, k₀⟫ = 0) :
    sphericalDist 1
      ⟨eikonalConstVelX x_s k₀ (Real.pi / 2),
        mem_sphere_zero_iff_norm.2 (norm_eikonalConstVelX hx hk horth (Real.pi / 2))⟩
      ⟨x_s, mem_sphere_zero_iff_norm.2 hx⟩ = Real.pi / 2 := by
  rw [sphericalDist_one]
  change InnerProductGeometry.angle (eikonalConstVelX x_s k₀ (Real.pi / 2)) x_s = Real.pi / 2
  have hval : eikonalConstVelX x_s k₀ (Real.pi / 2) = k₀ := by
    simp [eikonalConstVelX_def]
  rw [hval, (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two k₀ x_s).1
    (by rwa [real_inner_comm])]

/-- Coupled `STVDRK2`–`TVDRK2` one-step ray-tracing integrator for `(x, k)` (Section 4.3):
uses `sphereExp` and `sphereSlerp` for `x ∈ S²` and `TVDRK2` for `k ∈ E`. -/
noncomputable def coupledStvdrk2Tvdrk2Step (f₁ f₂ : E → E → E) (h : ℝ) (x k : E) : E × E :=
  let q₁ := sphereExp x (h • f₁ x k)
  let s₁ := k + h • f₂ x k
  let q₂ := sphereExp q₁ (h • f₁ q₁ s₁)
  let s₂ := s₁ + h • f₂ q₁ s₁
  (sphereSlerp x q₂ (1 / 2), (1 / 2 : ℝ) • (k + s₂))

/-- Definitional unfolding of `coupledStvdrk2Tvdrk2Step`. -/
theorem coupledStvdrk2Tvdrk2Step_def (f₁ f₂ : E → E → E) (h : ℝ) (x k : E) :
    coupledStvdrk2Tvdrk2Step f₁ f₂ h x k =
      let q₁ := sphereExp x (h • f₁ x k)
      let s₁ := k + h • f₂ x k
      let q₂ := sphereExp q₁ (h • f₁ q₁ s₁)
      let s₂ := s₁ + h • f₂ q₁ s₁
      (sphereSlerp x q₂ (1 / 2), (1 / 2 : ℝ) • (k + s₂)) := by rfl

@[simp, grind =] theorem coupledStvdrk2Tvdrk2Step_zero_step (f₁ f₂ : E → E → E) (x k : E) :
    coupledStvdrk2Tvdrk2Step f₁ f₂ 0 x k = (x, k) := by
  simp only [coupledStvdrk2Tvdrk2Step_def, zero_smul, sphereExp_zero, add_zero, sphereSlerp_self]
  ext
  · rfl
  · module

/-- Trajectory rollout of the coupled `STVDRK2`–`TVDRK2` ray-tracing scheme. -/
noncomputable def coupledStvdrk2Tvdrk2Trajectory (f₁ f₂ : E → E → E) (h : ℝ) (x₀ k₀ : E) :
    ℕ → E × E
  | 0 => (x₀, k₀)
  | n + 1 =>
    let prev := coupledStvdrk2Tvdrk2Trajectory f₁ f₂ h x₀ k₀ n
    coupledStvdrk2Tvdrk2Step f₁ f₂ h prev.1 prev.2

@[simp, grind =] theorem coupledStvdrk2Tvdrk2Trajectory_zero (f₁ f₂ : E → E → E) (h : ℝ)
    (x₀ k₀ : E) : coupledStvdrk2Tvdrk2Trajectory f₁ f₂ h x₀ k₀ 0 = (x₀, k₀) := by rfl

@[simp, grind =] theorem coupledStvdrk2Tvdrk2Trajectory_succ (f₁ f₂ : E → E → E) (h : ℝ)
    (x₀ k₀ : E) (n : ℕ) :
    coupledStvdrk2Tvdrk2Trajectory f₁ f₂ h x₀ k₀ (n + 1) =
      let prev := coupledStvdrk2Tvdrk2Trajectory f₁ f₂ h x₀ k₀ n
      coupledStvdrk2Tvdrk2Step f₁ f₂ h prev.1 prev.2 := by rfl

/-- Exact unit-sphere invariance of the `x`-component of `coupledStvdrk2Tvdrk2Step` whenever `f₁`
is tangential on the unit sphere. -/
theorem coupledStvdrk2Tvdrk2Step_fst_mem_sphere {f₁ f₂ : E → E → E}
    (hf₁ : ∀ x k : E, ‖x‖ = 1 → ⟪x, f₁ x k⟫ = 0)
    {x : E} (hx : x ∈ sphere (0 : E) 1) (k : E) (h : ℝ) :
    (coupledStvdrk2Tvdrk2Step f₁ f₂ h x k).1 ∈ sphere (0 : E) 1 := by
  rw [coupledStvdrk2Tvdrk2Step_def]
  have hq₁ : sphereExp x (h • f₁ x k) ∈ sphere (0 : E) 1 :=
    sphereExp_mem_sphere hx
      (by rw [real_inner_smul_right, hf₁ x k (mem_sphere_zero_iff_norm.1 hx), mul_zero])
  have hq₂ : sphereExp (sphereExp x (h • f₁ x k))
      (h • f₁ (sphereExp x (h • f₁ x k)) (k + h • f₂ x k)) ∈ sphere (0 : E) 1 :=
    sphereExp_mem_sphere hq₁
      (by rw [real_inner_smul_right, hf₁ _ _ (mem_sphere_zero_iff_norm.1 hq₁), mul_zero])
  exact sphereSlerp_mem_sphere hx hq₂ (1 / 2)

/-- Trajectory-level unit-sphere invariance of the `x`-component of the coupled
`STVDRK2`–`TVDRK2` ray-tracing integrator for all `n : ℕ`. -/
theorem coupledStvdrk2Tvdrk2Trajectory_fst_mem_sphere {f₁ f₂ : E → E → E}
    (hf₁ : ∀ x k : E, ‖x‖ = 1 → ⟪x, f₁ x k⟫ = 0)
    {x₀ : E} (hx₀ : x₀ ∈ sphere (0 : E) 1) (k₀ : E) (h : ℝ) (n : ℕ) :
    (coupledStvdrk2Tvdrk2Trajectory f₁ f₂ h x₀ k₀ n).1 ∈ sphere (0 : E) 1 := by
  induction n with
  | zero => exact hx₀
  | succ m ih => exact coupledStvdrk2Tvdrk2Step_fst_mem_sphere hf₁ ih _ h

/-- Specialization of coupled `STVDRK2`–`TVDRK2` sphere invariance to the exact surface eikonal
system `(eikonalF1Exact v, eikonalF2Exact v gradV)`. -/
theorem eikonal_coupledStvdrk2Tvdrk2_mem_sphere (v : E → ℝ) (gradV : E → E)
    {x₀ : E} (hx₀ : x₀ ∈ sphere (0 : E) 1) (k₀ : E) (h : ℝ) (n : ℕ) :
    (coupledStvdrk2Tvdrk2Trajectory (eikonalF1Exact v) (eikonalF2Exact v gradV) h x₀ k₀ n).1 ∈
      sphere (0 : E) 1 :=
  coupledStvdrk2Tvdrk2Trajectory_fst_mem_sphere
    (fun x k _ ↦ inner_self_eikonalF1Exact v x k) hx₀ k₀ h n

/-- Inhomogeneous exponential velocity model `v(x) = exp(-z^2)` on `ℝ³` (Section 4.3). -/
noncomputable def eikonalVelExp (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (-(x 2) ^ 2)

/-- Definitional unfolding of `eikonalVelExp`. -/
theorem eikonalVelExp_def (x : EuclideanSpace ℝ (Fin 3)) :
    eikonalVelExp x = Real.exp (-(x 2) ^ 2) := by rfl

/-- Positivity of the exponential velocity model `0 < eikonalVelExp x`. -/
theorem eikonalVelExp_pos (x : EuclideanSpace ℝ (Fin 3)) : 0 < eikonalVelExp x := by
  rw [eikonalVelExp_def]
  exact Real.exp_pos _

/-- Upper bound `eikonalVelExp x ≤ 1` for all `x ∈ ℝ³`. -/
theorem eikonalVelExp_le_one (x : EuclideanSpace ℝ (Fin 3)) : eikonalVelExp x ≤ 1 := by
  rw [eikonalVelExp_def, Real.exp_le_one_iff]
  linarith [sq_nonneg (x 2)]

/-- Gradient of `eikonalVelExp` at `x`: `(-2 z exp(-z^2)) • e₂`. -/
noncomputable def eikonalVelExpGrad (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (-2 * x 2 * Real.exp (-(x 2) ^ 2)) • WithLp.toLp 2 ![0, 0, 1]

/-- Definitional unfolding of `eikonalVelExpGrad`. -/
theorem eikonalVelExpGrad_def (x : EuclideanSpace ℝ (Fin 3)) :
    eikonalVelExpGrad x = (-2 * x 2 * Real.exp (-(x 2) ^ 2)) • WithLp.toLp 2 ![0, 0, 1] := by rfl

/-- Exact Fréchet derivative of `eikonalVelExp` equals `innerSL ℝ (eikonalVelExpGrad x)`. -/
theorem hasFDerivAt_eikonalVelExp (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt eikonalVelExp (innerSL ℝ (eikonalVelExpGrad x)) x := by
  have hz : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2)
      (innerSL ℝ (WithLp.toLp 2 ![0, 0, 1])) x := by
    have h :=
      (innerSL ℝ (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3))).hasFDerivAt (x := x)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_three]
    simp
  have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ -(u 2) ^ 2)
      ((-2 * x 2) • innerSL ℝ (WithLp.toLp 2 ![0, 0, 1])) x := by
    refine (hz.pow 2).neg.congr_fderiv ?_
    ext δ
    simp only [neg_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have hexp : HasDerivAt Real.exp (Real.exp (-(x 2) ^ 2)) (-(x 2) ^ 2) :=
    Real.hasDerivAt_exp _
  refine (hexp.comp_hasFDerivAt x h1).congr_fderiv ?_
  ext δ
  simp only [smul_apply, innerSL_apply_apply, eikonalVelExpGrad_def,
    real_inner_smul_left, smul_eq_mul]
  ring

/-- Spherical harmonic `Y_3^1(θ, φ) = (-1/8) √(21 / π) cos φ sin θ (5 cos^2 θ - 1)`
(Section 4.3). -/
noncomputable def sphericalHarmonicY31 (θ φ : ℝ) : ℝ :=
  (-1 / 8 : ℝ) * Real.sqrt (21 / Real.pi) * Real.cos φ * Real.sin θ * (5 * Real.cos θ ^ 2 - 1)

/-- Definitional unfolding of `sphericalHarmonicY31`. -/
theorem sphericalHarmonicY31_def (θ φ : ℝ) :
    sphericalHarmonicY31 θ φ =
      (-1 / 8 : ℝ) * Real.sqrt (21 / Real.pi) * Real.cos φ * Real.sin θ *
        (5 * Real.cos θ ^ 2 - 1) := by rfl

/-- Spherical-harmonic velocity model `v(θ, φ) = 1 + Y_3^1(θ, φ)` (Section 4.3). -/
noncomputable def eikonalVelY31 (θ φ : ℝ) : ℝ := 1 + sphericalHarmonicY31 θ φ

/-- Definitional unfolding of `eikonalVelY31`. -/
theorem eikonalVelY31_def (θ φ : ℝ) : eikonalVelY31 θ φ = 1 + sphericalHarmonicY31 θ φ := by rfl

/-- The spherical-harmonic velocity model `1 + Y_3^1(θ, φ)` is strictly positive everywhere. -/
theorem eikonalVelY31_pos (θ φ : ℝ) : 0 < eikonalVelY31 θ φ := by
  have hpi_gt : (3 : ℝ) < Real.pi := by
    have hsin6 : (1 / 2 : ℝ) < Real.pi / 6 := by
      simpa [Real.sin_pi_div_six] using Real.sin_lt (by positivity : (0 : ℝ) < Real.pi / 6)
    linarith
  have hsqrt_lt : Real.sqrt (21 / Real.pi) < 4 := by
    have hlt : 21 / Real.pi < (4 : ℝ) ^ 2 := by
      rw [div_lt_iff₀ Real.pi_pos]
      linarith
    calc Real.sqrt (21 / Real.pi)
        < Real.sqrt ((4 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hlt
      _ = 4 := Real.sqrt_sq (by norm_num)
  have hpoly : |Real.sin θ * (5 * Real.cos θ ^ 2 - 1)| ≤ 2 := by
    set s := Real.sin θ ^ 2
    have hs0 : 0 ≤ s := sq_nonneg _
    have hs1 : s ≤ 1 := by nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ)]
    have hcos : 5 * Real.cos θ ^ 2 - 1 = 4 - 5 * s := by
      linarith [Real.cos_sq_add_sin_sq θ]
    have hsq : (Real.sin θ * (5 * Real.cos θ ^ 2 - 1)) ^ 2 ≤ 4 := by
      rw [hcos, mul_pow]
      have hfactor : 4 - s * (4 - 5 * s) ^ 2 =
          (1 - s) * ((5 * s - 6 / 5) ^ 2 + 64 / 25) + 3 * s ^ 2 := by ring
      have hnn : 0 ≤ (1 - s) * ((5 * s - 6 / 5) ^ 2 + 64 / 25) + 3 * s ^ 2 := by
        nlinarith [sq_nonneg (5 * s - 6 / 5), sq_nonneg s]
      linarith
    nlinarith [sq_abs (Real.sin θ * (5 * Real.cos θ ^ 2 - 1)),
      abs_nonneg (Real.sin θ * (5 * Real.cos θ ^ 2 - 1))]
  have habs : |sphericalHarmonicY31 θ φ| < 1 := by
    rw [sphericalHarmonicY31_def]
    have hrew : (-1 / 8 : ℝ) * Real.sqrt (21 / Real.pi) * Real.cos φ * Real.sin θ *
        (5 * Real.cos θ ^ 2 - 1) =
        ((-1 / 8 : ℝ) * Real.sqrt (21 / Real.pi)) * Real.cos φ *
          (Real.sin θ * (5 * Real.cos θ ^ 2 - 1)) := by ring
    rw [hrew, abs_mul, abs_mul, abs_mul, abs_of_neg (by norm_num : (-1 / 8 : ℝ) < 0),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hcos1 : |Real.cos φ| ≤ 1 := Real.abs_cos_le_one φ
    have h1 : (1 / 8 : ℝ) * Real.sqrt (21 / Real.pi) < 1 / 2 := by linarith
    have h2 : |Real.cos φ| * |Real.sin θ * (5 * Real.cos θ ^ 2 - 1)| ≤ 2 := by
      nlinarith [abs_nonneg (Real.cos φ), abs_nonneg (Real.sin θ * (5 * Real.cos θ ^ 2 - 1))]
    nlinarith [abs_nonneg (Real.cos φ), abs_nonneg (Real.sin θ * (5 * Real.cos θ ^ 2 - 1)),
      Real.sqrt_nonneg (21 / Real.pi)]
  rw [eikonalVelY31_def]
  linarith [(abs_lt.1 habs).1]

end SurfaceEikonal

end Papers.arxiv_2410_10420

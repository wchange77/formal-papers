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

public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import Papers.arxiv_2410_10420.SphereExpAndSlerp

/-!
# Classical, Projected, and SLERP-TVDRK Time Integrators on the Unit Sphere

Formalization of classical and projected Runge–Kutta schemes, Spherical Forward Euler (`SFE`),
second- and third-order SLERP-TVDRK schemes (`STVDRK2`, `STVDRK3`), higher-order progressive
SLERP schemes (`STVDRK4`, `SSSPRK(5,4)`, `SSSPRK(10,4)`), non-associativity of progressive SLERP,
and existence of Fréchet means on the unit sphere:

1. **Classical and Projected RK Methods**: non-autonomous one-step operators `feStep`, `pfeStep`,
   `rk2Step`, `prk2Step`, `rk3Step`, `prk3Step`, `rk4StepNonaut`, `prk4Step`, `tvdrk2Step`,
   `ptvdrk2Step`, `ptvdrk2PrimeStep`, `tvdrk3Step`, `ptvdrk3Step`, `ptvdrk3PrimeStep`, generic
   trajectory rollout `rkTrajectory`, sphere invariance, `PTVDRK2 = PRK2`, connections to
   `heunStep` and `shuOsherStages`, and a `PTVDRK2'` vs `PTVDRK2` separation witness under
   `velExt`.
2. **SFE, STVDRK2, and STVDRK3**: `sfeStep`, `stvdrk2Step`, `stvdrk3Step`, unit-sphere and
   trajectory invariance for tangential fields, `O(E)` linear-isometry equivariance, and exact
   great-circle angle progression along `TauCeti.greatCircle` for `θ' = θ`.
3. **General `STVDRK-r` (`r ≥ 4`), Non-Associativity, and Fréchet Mean**: `progressiveSlerpPrefix`,
   `progressiveSlerp`, `norm_progressiveSlerp`, `progressiveSlerp_final_weight`,
   `generalStvdrkStages`, `generalStvdrkStep`, `stvdrk4Step`, `sssprk54Step`, `sssprk104Step`,
   non-order-invariance witnesses on `S²`, and `frechetEnergy` continuity and minimization.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2410_10420`:

* `rkTrajectory`, `feStep`, `pfeStep`, `rk2Step`, `prk2Step`, `rk3Step`, `prk3Step`,
  `rk4StepNonaut`, `prk4Step`, `tvdrk2Step`, `ptvdrk2Step`, `ptvdrk2PrimeStep`, `tvdrk3Step`,
  `ptvdrk3Step`, `ptvdrk3PrimeStep`: classical and projected RK integrators and trajectory
  rollouts.
* `tvdrk2Step_eq_rk2Step`, `ptvdrk2Step_eq_prk2Step`, `tvdrk2Step_autonomous_eq_heunStep`,
  `tvdrk3Step_autonomous_eq_shuOsher`, `exists_ptvdrk2PrimeStep_velExt_ne_ptvdrk2Step`: algebraic
  equivalences and `PTVDRK2'` vs `PTVDRK2` witness.
* `sfeStep`, `stvdrk2Step`, `stvdrk3Step`, `sfeStep_mem_sphere`, `stvdrk2Step_mem_sphere`,
  `stvdrk3Step_mem_sphere`, `sfeStep_greatCircle_eq`, `stvdrk2Step_greatCircle_eq`,
  `stvdrk3Step_greatCircle_eq`: `SFE`, `STVDRK2`, and `STVDRK3` integrators, sphere invariance,
  equivariance, and great-circle angle progression.
* `progressiveSlerpPrefix`, `progressiveSlerp`, `norm_progressiveSlerp`,
  `progressiveSlerp_final_weight`, `generalStvdrkStages`, `generalStvdrkStep`, `stvdrk4Step`,
  `sssprk54Step`, `sssprk104Step`, `progressiveSlerp_third_ne_rev`, `stvdrk4_q3_ne_rev`:
  progressive SLERP, general and 4th-order candidate `STVDRK` schemes, and non-associativity
  witnesses.
* `frechetEnergy`, `continuous_frechetEnergy`, `exists_isMinOn_frechetEnergy`: spherical Fréchet
  objective and minimization.

## Source correspondence

* `leuchalee24_NoFormat.tex`:
  - Section 2.2: projected RK schemes,
    `PTVDRK2 = PRK2`, and `PTVDRK2' ≠ PTVDRK2`.
  - Section 3.1: Spherical Forward Euler (`sfeStep`).
  - Section 3.2: `STVDRK2`, `STVDRK3`, and great-circle `θ' = θ`
    angle-coordinate analysis.
  - Section 3.3: general `STVDRK-r`, `STVDRK4`, `SSSPRK(5,4)`, `SSSPRK(10,4)`, non-associativity
    of progressive SLERP, and Fréchet mean minimization on the unit sphere.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_10420

open scoped RealInnerProductSpace
open Metric

private lemma e3_norm_eq_one (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linarith
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))]

/-! ### 1. Classical and Projected Runge–Kutta Methods -/

section ClassicalAndProjectedRK

/-- Generic trajectory generated by iterating a non-autonomous one-step operator `step` from
initial state `p₀` and initial time `t₀` with uniform step size `h`. -/
def rkTrajectory {E : Type*} (step : (E → ℝ → E) → ℝ → E → ℝ → E)
    (f : E → ℝ → E) (h : ℝ) (p₀ : E) (t₀ : ℝ) : ℕ → E
  | 0 => p₀
  | n + 1 => step f h (rkTrajectory step f h p₀ t₀ n) (t₀ + (n : ℝ) * h)

@[simp, grind =] theorem rkTrajectory_zero {E : Type*}
    (step : (E → ℝ → E) → ℝ → E → ℝ → E) (f : E → ℝ → E) (h : ℝ) (p₀ : E) (t₀ : ℝ) :
    rkTrajectory step f h p₀ t₀ 0 = p₀ := rfl

@[simp, grind =] theorem rkTrajectory_succ {E : Type*}
    (step : (E → ℝ → E) → ℝ → E → ℝ → E) (f : E → ℝ → E) (h : ℝ) (p₀ : E) (t₀ : ℝ) (n : ℕ) :
    rkTrajectory step f h p₀ t₀ (n + 1) =
      step f h (rkTrajectory step f h p₀ t₀ n) (t₀ + (n : ℝ) * h) := rfl

section ClassicalSteps

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Non-autonomous Forward Euler one-step operator `p + h • f p t`. -/
def feStep (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) : E := p + h • f p t

/-- Definitional unfolding of `feStep`. -/
theorem feStep_def (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) : feStep f h p t = p + h • f p t := rfl

@[simp, grind =] theorem feStep_zero_step (f : E → ℝ → E) (p : E) (t : ℝ) :
    feStep f 0 p t = p := by simp [feStep_def]

/-- Non-autonomous classical 2nd-order Runge–Kutta (Heun / improved Euler) one-step operator. -/
noncomputable def rk2Step (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) : E :=
  let s₁ := f p t; let s₂ := f (p + h • s₁) (t + h)
  p + (h / 2) • (s₁ + s₂)

/-- Definitional unfolding of `rk2Step`. -/
theorem rk2Step_def (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) :
    rk2Step f h p t = p + (h / 2) • (f p t + f (p + h • f p t) (t + h)) := rfl

@[simp, grind =] theorem rk2Step_zero_step (f : E → ℝ → E) (p : E) (t : ℝ) :
    rk2Step f 0 p t = p := by simp [rk2Step_def]

/-- Non-autonomous classical 3rd-order Runge–Kutta one-step operator. -/
noncomputable def rk3Step (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) : E :=
  let s₁ := f p t; let s₂ := f (p + (h / 2) • s₁) (t + h / 2)
  let s₃ := f (p + (2 * h) • s₂ - h • s₁) (t + h)
  p + (h / 6) • (s₁ + (4 : ℝ) • s₂ + s₃)

/-- Definitional unfolding of `rk3Step`. -/
theorem rk3Step_def (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) :
    rk3Step f h p t =
      let s₁ := f p t; let s₂ := f (p + (h / 2) • s₁) (t + h / 2)
      let s₃ := f (p + (2 * h) • s₂ - h • s₁) (t + h)
      p + (h / 6) • (s₁ + (4 : ℝ) • s₂ + s₃) := rfl

@[simp, grind =] theorem rk3Step_zero_step (f : E → ℝ → E) (p : E) (t : ℝ) :
    rk3Step f 0 p t = p := by simp [rk3Step_def]

/-- Non-autonomous classical 4th-order Runge–Kutta one-step operator. -/
noncomputable def rk4StepNonaut (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) : E :=
  let s₁ := f p t; let s₂ := f (p + (h / 2) • s₁) (t + h / 2)
  let s₃ := f (p + (h / 2) • s₂) (t + h / 2); let s₄ := f (p + h • s₃) (t + h)
  p + (h / 6) • (s₁ + (2 : ℝ) • s₂ + (2 : ℝ) • s₃ + s₄)

/-- Definitional unfolding of `rk4StepNonaut`. -/
theorem rk4StepNonaut_def (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) :
    rk4StepNonaut f h p t =
      let s₁ := f p t; let s₂ := f (p + (h / 2) • s₁) (t + h / 2)
      let s₃ := f (p + (h / 2) • s₂) (t + h / 2); let s₄ := f (p + h • s₃) (t + h)
      p + (h / 6) • (s₁ + (2 : ℝ) • s₂ + (2 : ℝ) • s₃ + s₄) := rfl

@[simp, grind =] theorem rk4StepNonaut_zero_step (f : E → ℝ → E) (p : E) (t : ℝ) :
    rk4StepNonaut f 0 p t = p := by simp [rk4StepNonaut_def]

/-- Non-autonomous 2-stage, 2nd-order Total Variation Diminishing Runge–Kutta (`TVDRK2`) step. -/
noncomputable def tvdrk2Step (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) : E :=
  let q₁ := p + h • f p t; let q₂ := q₁ + h • f q₁ (t + h)
  (1 / 2 : ℝ) • (p + q₂)

/-- Definitional unfolding of `tvdrk2Step`. -/
theorem tvdrk2Step_def (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) :
    tvdrk2Step f h p t =
      let q₁ := p + h • f p t; let q₂ := q₁ + h • f q₁ (t + h)
      (1 / 2 : ℝ) • (p + q₂) := rfl

@[simp, grind =] theorem tvdrk2Step_zero_step (f : E → ℝ → E) (p : E) (t : ℝ) :
    tvdrk2Step f 0 p t = p := by
  simp only [tvdrk2Step_def, zero_smul, add_zero]; module

/-- Non-autonomous 3-stage, 3rd-order Total Variation Diminishing Runge–Kutta (`TVDRK3`) step. -/
noncomputable def tvdrk3Step (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) : E :=
  let q₁ := p + h • f p t; let q₂ := q₁ + h • f q₁ (t + h)
  let q₃ := (1 / 4 : ℝ) • ((3 : ℝ) • p + q₂); let q₄ := q₃ + h • f q₃ (t + h / 2)
  (1 / 3 : ℝ) • (p + (2 : ℝ) • q₄)

/-- Definitional unfolding of `tvdrk3Step`. -/
theorem tvdrk3Step_def (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) :
    tvdrk3Step f h p t =
      let q₁ := p + h • f p t; let q₂ := q₁ + h • f q₁ (t + h)
      let q₃ := (1 / 4 : ℝ) • ((3 : ℝ) • p + q₂); let q₄ := q₃ + h • f q₃ (t + h / 2)
      (1 / 3 : ℝ) • (p + (2 : ℝ) • q₄) := rfl

@[simp, grind =] theorem tvdrk3Step_zero_step (f : E → ℝ → E) (p : E) (t : ℝ) :
    tvdrk3Step f 0 p t = p := by
  simp only [tvdrk3Step_def, zero_smul, add_zero]; module

/-- `TVDRK2` is algebraically identical to `RK2`. -/
theorem tvdrk2Step_eq_rk2Step (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) :
    tvdrk2Step f h p t = rk2Step f h p t := by
  rw [tvdrk2Step_def, rk2Step_def]; module

/-- On any autonomous vector field `fun x _ ↦ F x`, `tvdrk2Step` agrees with `heunStep`. -/
theorem tvdrk2Step_autonomous_eq_heunStep (F : E → E) (h : ℝ) (p : E) (t : ℝ) :
    tvdrk2Step (fun x _ ↦ F x) h p t = heunStep F h p := by
  rw [tvdrk2Step_eq_rk2Step, rk2Step_def, heunStep_apply]

/-- On any autonomous vector field `fun x _ ↦ F x`, `tvdrk3Step` agrees with the 3-stage
Shu–Osher SSP Runge–Kutta output `shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta F h p 3`. -/
theorem tvdrk3Step_autonomous_eq_shuOsher (F : E → E) (h : ℝ) (p : E) (t : ℝ) :
    tvdrk3Step (fun x _ ↦ F x) h p t =
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta F h p 3 := by
  rw [shuOsherStages_three_eq_stageOut]
  have hY : (fun i : Fin 3 ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta F h p i) =
      shuOsherRK3Tableau.explicitStages F h p :=
    shuOsherRK3Tableau.eq_explicitStages_of_isStageSolution shuOsherRK3Tableau_isExplicit
      (shuOsherRK3Tableau_isStageSolution F h p)
  rw [hY, ButcherTableau.stageOut_apply, Fin.sum_univ_three]
  have h0 : shuOsherRK3Tableau.explicitStages F h p 0 = p :=
    shuOsherRK3Tableau.explicitStages_zero F h p
  have h1 : shuOsherRK3Tableau.explicitStages F h p 1 = p + h • F p := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_three]; simp [h0]
  have h2 : shuOsherRK3Tableau.explicitStages F h p 2 =
      (1 / 4 : ℝ) • ((3 : ℝ) • p + ((p + h • F p) + h • F (p + h • F p))) := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_three]
    have h02 : (0 : Fin 3).1 < (2 : Fin 3).1 := by decide
    have h12 : (1 : Fin 3).1 < (2 : Fin 3).1 := by decide
    have h22 : ¬ ((2 : Fin 3).1 < (2 : Fin 3).1) := by decide
    simp only [Fin.isValue, h02, h12, h22, ↓reduceIte,
      shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one, add_zero, h0, h1]
    module
  simp only [Fin.isValue, shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_weights_one,
    shuOsherRK3Tableau_weights_two, h0, h1, h2, tvdrk3Step_def]
  module

end ClassicalSteps

section ProjectedSteps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Projected Forward Euler (`PFE`) one-step operator `sphereProj (feStep f h p t)`. -/
noncomputable def pfeStep (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) : E := sphereProj (feStep f h p t)

/-- Definitional unfolding of `pfeStep`. -/
theorem pfeStep_def (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) :
    pfeStep f h p t = sphereProj (feStep f h p t) := rfl

@[simp, grind =] theorem pfeStep_zero_step (f : E → ℝ → E) (p : E) (t : ℝ) :
    pfeStep f 0 p t = sphereProj p := by simp [pfeStep_def]

/-- Unconditional unit-sphere invariance of `pfeStep` when `p ∈ sphere (0 : E) 1` and
`⟪f p t, p⟫ = 0`: the pre-projection norm satisfies `‖feStep f h p t‖^2 = 1 + h^2 ‖f p t‖^2 ≥ 1`. -/
theorem pfeStep_mem_sphere {f : E → ℝ → E} {p : E} (hp : p ∈ sphere (0 : E) 1)
    {t : ℝ} (htan : ⟪f p t, p⟫ = 0) (h : ℝ) : pfeStep f h p t ∈ sphere (0 : E) 1 := by
  have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hp
  have hpf : ⟪p, f p t⟫ = 0 := by rw [real_inner_comm]; exact htan
  have hne : feStep f h p t ≠ 0 := by
    intro h0
    have hsq : ‖feStep f h p t‖ ^ 2 = 1 + h ^ 2 * ‖f p t‖ ^ 2 := by
      rw [feStep_def, norm_add_sq_real, hp1, one_pow, real_inner_smul_right, hpf,
        mul_zero, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    nlinarith only [hsq, sq_nonneg (h * ‖f p t‖)]
  exact sphereProj_mem_sphere hne

/-- Projected 2nd-order Runge–Kutta (`PRK2`) one-step operator. -/
noncomputable def prk2Step (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) : E :=
  sphereProj (rk2Step f h p t)

/-- Definitional unfolding of `prk2Step`. -/
theorem prk2Step_def (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) :
    prk2Step f h p t = sphereProj (rk2Step f h p t) := rfl

@[simp, grind =] theorem prk2Step_zero_step (f : E → ℝ → E) (p : E) (t : ℝ) :
    prk2Step f 0 p t = sphereProj p := by simp [prk2Step_def]

/-- Sphere invariance of `prk2Step` whenever `rk2Step f h p t ≠ 0`. -/
theorem prk2Step_mem_sphere {f : E → ℝ → E} {h : ℝ} {p : E} {t : ℝ} (hne : rk2Step f h p t ≠ 0) :
    prk2Step f h p t ∈ sphere (0 : E) 1 := sphereProj_mem_sphere hne

/-- Projected 3rd-order Runge–Kutta (`PRK3`) one-step operator. -/
noncomputable def prk3Step (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) : E :=
  sphereProj (rk3Step f h p t)

/-- Definitional unfolding of `prk3Step`. -/
theorem prk3Step_def (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) :
    prk3Step f h p t = sphereProj (rk3Step f h p t) := rfl

@[simp, grind =] theorem prk3Step_zero_step (f : E → ℝ → E) (p : E) (t : ℝ) :
    prk3Step f 0 p t = sphereProj p := by simp [prk3Step_def]

/-- Sphere invariance of `prk3Step` whenever `rk3Step f h p t ≠ 0`. -/
theorem prk3Step_mem_sphere {f : E → ℝ → E} {h : ℝ} {p : E} {t : ℝ} (hne : rk3Step f h p t ≠ 0) :
    prk3Step f h p t ∈ sphere (0 : E) 1 := sphereProj_mem_sphere hne

/-- Projected 4th-order Runge–Kutta (`PRK4`) one-step operator. -/
noncomputable def prk4Step (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) : E :=
  sphereProj (rk4StepNonaut f h p t)

/-- Definitional unfolding of `prk4Step`. -/
theorem prk4Step_def (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) :
    prk4Step f h p t = sphereProj (rk4StepNonaut f h p t) := rfl

@[simp, grind =] theorem prk4Step_zero_step (f : E → ℝ → E) (p : E) (t : ℝ) :
    prk4Step f 0 p t = sphereProj p := by simp [prk4Step_def]

/-- Sphere invariance of `prk4Step` whenever `rk4StepNonaut f h p t ≠ 0`. -/
theorem prk4Step_mem_sphere {f : E → ℝ → E} {h : ℝ} {p : E} {t : ℝ}
    (hne : rk4StepNonaut f h p t ≠ 0) : prk4Step f h p t ∈ sphere (0 : E) 1 :=
  sphereProj_mem_sphere hne

/-- Projected `TVDRK2` (`PTVDRK2`) one-step operator, projecting only at the final stage. -/
noncomputable def ptvdrk2Step (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) : E :=
  sphereProj (tvdrk2Step f h p t)

/-- Definitional unfolding of `ptvdrk2Step`. -/
theorem ptvdrk2Step_def (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) :
    ptvdrk2Step f h p t = sphereProj (tvdrk2Step f h p t) := rfl

@[simp, grind =] theorem ptvdrk2Step_zero_step (f : E → ℝ → E) (p : E) (t : ℝ) :
    ptvdrk2Step f 0 p t = sphereProj p := by simp [ptvdrk2Step_def]

/-- Sphere invariance of `ptvdrk2Step` whenever `tvdrk2Step f h p t ≠ 0`. -/
theorem ptvdrk2Step_mem_sphere {f : E → ℝ → E} {h : ℝ} {p : E} {t : ℝ}
    (hne : tvdrk2Step f h p t ≠ 0) : ptvdrk2Step f h p t ∈ sphere (0 : E) 1 :=
  sphereProj_mem_sphere hne

/-- `PTVDRK2` coincides with `PRK2`. -/
theorem ptvdrk2Step_eq_prk2Step (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) :
    ptvdrk2Step f h p t = prk2Step f h p t := by
  rw [ptvdrk2Step_def, prk2Step_def, tvdrk2Step_eq_rk2Step]

/-- Internal-projection `PTVDRK2'` operator, projecting at intermediate and final stages. -/
noncomputable def ptvdrk2PrimeStep (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) : E :=
  let q₁ := pfeStep f h p t; let q₂ := pfeStep f h q₁ (t + h)
  sphereProj ((1 / 2 : ℝ) • (p + q₂))

/-- Definitional unfolding of `ptvdrk2PrimeStep`. -/
theorem ptvdrk2PrimeStep_def (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) :
    ptvdrk2PrimeStep f h p t =
      let q₁ := pfeStep f h p t; let q₂ := pfeStep f h q₁ (t + h)
      sphereProj ((1 / 2 : ℝ) • (p + q₂)) := rfl

@[simp, grind =] theorem ptvdrk2PrimeStep_zero_step (f : E → ℝ → E) (p : E) (t : ℝ) :
    ptvdrk2PrimeStep f 0 p t = sphereProj p := by
  rw [ptvdrk2PrimeStep_def]
  simp only [pfeStep_zero_step, sphereProj_idem]
  by_cases hp : p = 0
  · subst hp; simp
  · have hpos : 0 < (1 + ‖p‖⁻¹) / 2 := by positivity
    have heq : (1 / 2 : ℝ) • (p + sphereProj p) = ((1 + ‖p‖⁻¹) / 2) • p := by
      rw [sphereProj_def]; module
    rw [heq, sphereProj_smul_pos p hpos]

/-- Sphere invariance of `ptvdrk2PrimeStep` whenever its final pre-projection average is nonzero. -/
theorem ptvdrk2PrimeStep_mem_sphere {f : E → ℝ → E} {h : ℝ} {p : E} {t : ℝ}
    (hne : (1 / 2 : ℝ) • (p + pfeStep f h (pfeStep f h p t) (t + h)) ≠ 0) :
    ptvdrk2PrimeStep f h p t ∈ sphere (0 : E) 1 := sphereProj_mem_sphere hne

/-- Projected `TVDRK3` (`PTVDRK3`) one-step operator, projecting only at the final stage. -/
noncomputable def ptvdrk3Step (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) : E :=
  sphereProj (tvdrk3Step f h p t)

/-- Definitional unfolding of `ptvdrk3Step`. -/
theorem ptvdrk3Step_def (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) :
    ptvdrk3Step f h p t = sphereProj (tvdrk3Step f h p t) := rfl

@[simp, grind =] theorem ptvdrk3Step_zero_step (f : E → ℝ → E) (p : E) (t : ℝ) :
    ptvdrk3Step f 0 p t = sphereProj p := by simp [ptvdrk3Step_def]

/-- Sphere invariance of `ptvdrk3Step` whenever `tvdrk3Step f h p t ≠ 0`. -/
theorem ptvdrk3Step_mem_sphere {f : E → ℝ → E} {h : ℝ} {p : E} {t : ℝ}
    (hne : tvdrk3Step f h p t ≠ 0) : ptvdrk3Step f h p t ∈ sphere (0 : E) 1 :=
  sphereProj_mem_sphere hne

/-- Internal-projection `PTVDRK3'` one-step operator, projecting after every stage. -/
noncomputable def ptvdrk3PrimeStep (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) : E :=
  let q₁ := pfeStep f h p t; let q₂ := pfeStep f h q₁ (t + h)
  let q₃ := sphereProj ((1 / 4 : ℝ) • ((3 : ℝ) • p + q₂))
  let q₄ := pfeStep f h q₃ (t + h / 2)
  sphereProj ((1 / 3 : ℝ) • (p + (2 : ℝ) • q₄))

/-- Definitional unfolding of `ptvdrk3PrimeStep`. -/
theorem ptvdrk3PrimeStep_def (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) :
    ptvdrk3PrimeStep f h p t =
      let q₁ := pfeStep f h p t; let q₂ := pfeStep f h q₁ (t + h)
      let q₃ := sphereProj ((1 / 4 : ℝ) • ((3 : ℝ) • p + q₂))
      let q₄ := pfeStep f h q₃ (t + h / 2)
      sphereProj ((1 / 3 : ℝ) • (p + (2 : ℝ) • q₄)) := rfl

@[simp, grind =] theorem ptvdrk3PrimeStep_zero_step (f : E → ℝ → E) (p : E) (t : ℝ) :
    ptvdrk3PrimeStep f 0 p t = sphereProj p := by
  rw [ptvdrk3PrimeStep_def]
  simp only [pfeStep_zero_step, sphereProj_idem]
  by_cases hp : p = 0
  · subst hp; simp
  · have heq3 : (1 / 4 : ℝ) • ((3 : ℝ) • p + sphereProj p) = ((3 + ‖p‖⁻¹) / 4) • p := by
      rw [sphereProj_def]; module
    rw [heq3, sphereProj_smul_pos p (by positivity)]
    have heq12 : (1 / 3 : ℝ) • (p + (2 : ℝ) • sphereProj p) = ((1 + 2 * ‖p‖⁻¹) / 3) • p := by
      rw [sphereProj_def]; module
    rw [heq12, sphereProj_smul_pos p (by positivity)]

/-- Sphere invariance of `ptvdrk3PrimeStep` whenever its final pre-projection vector is nonzero. -/
theorem ptvdrk3PrimeStep_mem_sphere {f : E → ℝ → E} {h : ℝ} {p : E} {t : ℝ}
    (hne :
      let q₂ := pfeStep f h (pfeStep f h p t) (t + h)
      let q₃ := sphereProj ((1 / 4 : ℝ) • ((3 : ℝ) • p + q₂))
      (1 / 3 : ℝ) • (p + (2 : ℝ) • pfeStep f h q₃ (t + h / 2)) ≠ 0) :
    ptvdrk3PrimeStep f h p t ∈ sphere (0 : E) 1 := sphereProj_mem_sphere hne

end ProjectedSteps

/-- Non-degenerate witness on `S² ⊂ EuclideanSpace ℝ (Fin 3)` showing that `PTVDRK2'` differs
from `PTVDRK2` even under the radial velocity extension `velExt f`, using `f x _ = e₂ × x` at
`p = (1, 0, 0)` and `h = 1`. -/
theorem exists_ptvdrk2PrimeStep_velExt_ne_ptvdrk2Step :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
      (p : EuclideanSpace ℝ (Fin 3)) (h t : ℝ),
      p ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 → ∀ τ : ℝ, ⟪f x τ, x⟫ = 0) ∧
      f p t ≠ 0 ∧ 0 < h ∧
      ptvdrk2PrimeStep (velExt f) h p t ≠ ptvdrk2Step (velExt f) h p t := by
  let e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  let f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) := fun x _ ↦ e₂.cross x
  let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have hp_norm : ‖p‖ = 1 := e3_norm_eq_one 1 0 0 (by norm_num)
  have htan : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 → ∀ τ : ℝ, ⟪f x τ, x⟫ = 0 := fun x _ _ ↦ by
    rw [real_inner_comm]; exact EuclideanSpace.inner_cross_self e₂ x
  have hfp0 : f p 0 ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h0
    simp [f, e₂, p, EuclideanSpace.cross_def, cross_apply] at h1
  refine ⟨f, p, 1, 0, mem_sphere_zero_iff_norm.2 hp_norm, htan, hfp0, zero_lt_one, ?_⟩
  have hfp : velExt f p 0 = WithLp.toLp 2 ![0, 1, 0] := by
    rw [velExt_eq_of_norm_eq_one f hp_norm]; ext i
    fin_cases i <;> simp [f, e₂, p, EuclideanSpace.cross_def, cross_apply]
  let q₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
  have hfe1 : feStep (velExt f) 1 p 0 = q₁ := by
    rw [feStep_def, one_smul, hfp]; ext i; fin_cases i <;> simp [p, q₁]
  have hq₁_norm : ‖q₁‖ = Real.sqrt 2 := by
    have hsq : ‖q₁‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp [q₁]; norm_num
    have hrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith only [hsq, hrt, norm_nonneg q₁, Real.sqrt_nonneg 2]
  have hfq₁ : velExt f q₁ 1 = WithLp.toLp 2 ![-(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0] := by
    rw [velExt_def, sphereProj_def, hq₁_norm]; ext i
    fin_cases i <;> simp [f, e₂, q₁, EuclideanSpace.cross_def, cross_apply]
  have hfq₁_proj : velExt f (pfeStep (velExt f) 1 p 0) (0 + 1) =
      WithLp.toLp 2 ![-(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0] := by
    rw [pfeStep_def, hfe1, velExt_def, sphereProj_idem]; simpa [velExt_def] using hfq₁
  have hprime : ptvdrk2PrimeStep (velExt f) 1 p 0 =
      sphereProj (WithLp.toLp 2 ![1 / 2, 1 / 2, 0]) := by
    rw [ptvdrk2PrimeStep_def]; dsimp only
    have hq₂ : pfeStep (velExt f) 1 (pfeStep (velExt f) 1 p 0) (0 + 1) =
        WithLp.toLp 2 ![0, 1, 0] := by
      rw [pfeStep_def, feStep_def, one_smul, hfq₁_proj, pfeStep_def, hfe1]
      have hsp : sphereProj q₁ = (Real.sqrt 2)⁻¹ • q₁ := by rw [sphereProj_def, hq₁_norm]
      rw [hsp]
      have hsmul : (Real.sqrt 2)⁻¹ • q₁ +
          WithLp.toLp 2 ![-(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0] =
          (2 * (Real.sqrt 2)⁻¹) • WithLp.toLp 2 ![0, 1, 0] := by
        (ext i; fin_cases i <;> simp [q₁]); ring
      rw [hsmul, sphereProj_smul_pos _ (by positivity),
        sphereProj_of_norm_eq_one (e3_norm_eq_one 0 1 0 (by norm_num))]
    rw [hq₂]; congr 1; ext i; fin_cases i <;> simp [p]
  have hptvd : ptvdrk2Step (velExt f) 1 p 0 =
      sphereProj (WithLp.toLp 2 ![1 - (Real.sqrt 2)⁻¹ / 2, (1 + (Real.sqrt 2)⁻¹) / 2, 0]) := by
    rw [ptvdrk2Step_def, tvdrk2Step_def]; dsimp only; simp only [one_smul]
    have hq1' : p + velExt f p 0 = q₁ := by simpa [feStep_def] using hfe1
    rw [hq1', show (0 + 1 : ℝ) = 1 by norm_num, hfq₁]; congr 1
    ext i; fin_cases i <;> simp [p, q₁] <;> ring
  intro hEq
  rw [hprime, hptvd, sphereProj_def, sphereProj_def] at hEq
  let w : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![1 - (Real.sqrt 2)⁻¹ / 2, (1 + (Real.sqrt 2)⁻¹) / 2, 0]
  have hw0 : w ≠ 0 := fun hw ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hw
    simp only [w, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.zero_apply] at h1
    have hpos : (0 : ℝ) < (1 + (Real.sqrt 2)⁻¹) / 2 := by positivity
    linarith
  have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hEq
  have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hEq
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
  have hcancel := mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.2 hw0)) (hc0.symm.trans hc1)
  have hsq2 : Real.sqrt 2 = 2 := by
    have hinv : (Real.sqrt 2)⁻¹ = 1 / 2 := by linarith
    simpa using congrArg Inv.inv hinv
  have h2 : (2 : ℝ) = 4 := by
    calc (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ = 4 := by rw [hsq2]; norm_num
  norm_num at h2

end ClassicalAndProjectedRK

/-! ### 2. Spherical Forward Euler (`SFE`) and `STVDRK2` / `STVDRK3` -/

section SfeAndStvdrk

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Spherical Forward Euler (`SFE`) one-step operator `sphereExp p (h • f p t)`. -/
noncomputable def sfeStep (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) : E := sphereExp p (h • f p t)

/-- Definitional unfolding of `sfeStep`. -/
theorem sfeStep_def (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) :
    sfeStep f h p t = sphereExp p (h • f p t) := rfl

@[simp, grind =] theorem sfeStep_zero_step (f : E → ℝ → E) (p : E) (t : ℝ) :
    sfeStep f 0 p t = p := by simp [sfeStep_def]

/-- Exact unit-sphere invariance of `sfeStep` for a tangent vector `⟪f p t, p⟫ = 0`. -/
theorem sfeStep_mem_sphere {f : E → ℝ → E} {p : E} (hp : p ∈ sphere (0 : E) 1)
    {t : ℝ} (htan : ⟪f p t, p⟫ = 0) (h : ℝ) : sfeStep f h p t ∈ sphere (0 : E) 1 := by
  rw [sfeStep_def]
  exact sphereExp_mem_sphere hp (by rw [real_inner_smul_right, real_inner_comm, htan, mul_zero])

/-- `O(E)` linear-isometry equivariance of `sfeStep`. -/
theorem sfeStep_linearIsometryEquiv (T : E ≃ₗᵢ[ℝ] E) {f g : E → ℝ → E}
    (hfg : ∀ x : E, ∀ τ : ℝ, g (T x) τ = T (f x τ)) (h : ℝ) (p : E) (t : ℝ) :
    sfeStep g h (T p) t = T (sfeStep f h p t) := by
  rw [sfeStep_def, sfeStep_def, hfg p t, ← map_smul, sphereExp_linearIsometryEquiv]

/-- Second-order SLERP-TVDRK (`STVDRK2`) one-step operator. -/
noncomputable def stvdrk2Step (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) : E :=
  let q₁ := sfeStep f h p t; let q₂ := sfeStep f h q₁ (t + h)
  sphereSlerp p q₂ (1 / 2)

/-- Definitional unfolding of `stvdrk2Step`. -/
theorem stvdrk2Step_def (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) :
    stvdrk2Step f h p t =
      let q₁ := sfeStep f h p t; let q₂ := sfeStep f h q₁ (t + h)
      sphereSlerp p q₂ (1 / 2) := rfl

@[simp, grind =] theorem stvdrk2Step_zero_step (f : E → ℝ → E) (p : E) (t : ℝ) :
    stvdrk2Step f 0 p t = p := by simp [stvdrk2Step_def]

/-- Exact unit-sphere invariance of `stvdrk2Step` for tangential fields on `sphere (0 : E) 1`. -/
theorem stvdrk2Step_mem_sphere {f : E → ℝ → E}
    (hf : ∀ x : E, ‖x‖ = 1 → ∀ τ : ℝ, ⟪f x τ, x⟫ = 0)
    {p : E} (hp : p ∈ sphere (0 : E) 1) (h t : ℝ) : stvdrk2Step f h p t ∈ sphere (0 : E) 1 := by
  rw [stvdrk2Step_def]
  have hq₁ := sfeStep_mem_sphere hp (hf p (mem_sphere_zero_iff_norm.1 hp) t) h
  have hq₂ := sfeStep_mem_sphere hq₁ (hf _ (mem_sphere_zero_iff_norm.1 hq₁) (t + h)) h
  exact sphereSlerp_mem_sphere hp hq₂ (1 / 2)

/-- `O(E)` linear-isometry equivariance of `stvdrk2Step`. -/
theorem stvdrk2Step_linearIsometryEquiv (T : E ≃ₗᵢ[ℝ] E) {f g : E → ℝ → E}
    (hfg : ∀ x : E, ∀ τ : ℝ, g (T x) τ = T (f x τ)) (h : ℝ) (p : E) (t : ℝ) :
    stvdrk2Step g h (T p) t = T (stvdrk2Step f h p t) := by
  rw [stvdrk2Step_def, stvdrk2Step_def]; dsimp only
  rw [sfeStep_linearIsometryEquiv T hfg, sfeStep_linearIsometryEquiv T hfg,
    sphereSlerp_linearIsometryEquiv]

/-- Third-order SLERP-TVDRK (`STVDRK3`) one-step operator. -/
noncomputable def stvdrk3Step (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) : E :=
  let q₁ := sfeStep f h p t; let q₂ := sfeStep f h q₁ (t + h)
  let q₃ := sphereSlerp p q₂ (1 / 4); let q₄ := sfeStep f h q₃ (t + h / 2)
  sphereSlerp p q₄ (2 / 3)

/-- Definitional unfolding of `stvdrk3Step`. -/
theorem stvdrk3Step_def (f : E → ℝ → E) (h : ℝ) (p : E) (t : ℝ) :
    stvdrk3Step f h p t =
      let q₁ := sfeStep f h p t; let q₂ := sfeStep f h q₁ (t + h)
      let q₃ := sphereSlerp p q₂ (1 / 4); let q₄ := sfeStep f h q₃ (t + h / 2)
      sphereSlerp p q₄ (2 / 3) := rfl

@[simp, grind =] theorem stvdrk3Step_zero_step (f : E → ℝ → E) (p : E) (t : ℝ) :
    stvdrk3Step f 0 p t = p := by simp [stvdrk3Step_def]

/-- Exact unit-sphere invariance of `stvdrk3Step` for tangential fields on `sphere (0 : E) 1`. -/
theorem stvdrk3Step_mem_sphere {f : E → ℝ → E}
    (hf : ∀ x : E, ‖x‖ = 1 → ∀ τ : ℝ, ⟪f x τ, x⟫ = 0)
    {p : E} (hp : p ∈ sphere (0 : E) 1) (h t : ℝ) : stvdrk3Step f h p t ∈ sphere (0 : E) 1 := by
  rw [stvdrk3Step_def]
  have hq₁ := sfeStep_mem_sphere hp (hf p (mem_sphere_zero_iff_norm.1 hp) t) h
  have hq₂ := sfeStep_mem_sphere hq₁ (hf _ (mem_sphere_zero_iff_norm.1 hq₁) (t + h)) h
  have hq₃ := sphereSlerp_mem_sphere hp hq₂ (1 / 4)
  have hq₄ := sfeStep_mem_sphere hq₃ (hf _ (mem_sphere_zero_iff_norm.1 hq₃) (t + h / 2)) h
  exact sphereSlerp_mem_sphere hp hq₄ (2 / 3)

/-- `O(E)` linear-isometry equivariance of `stvdrk3Step`. -/
theorem stvdrk3Step_linearIsometryEquiv (T : E ≃ₗᵢ[ℝ] E) {f g : E → ℝ → E}
    (hfg : ∀ x : E, ∀ τ : ℝ, g (T x) τ = T (f x τ)) (h : ℝ) (p : E) (t : ℝ) :
    stvdrk3Step g h (T p) t = T (stvdrk3Step f h p t) := by
  rw [stvdrk3Step_def, stvdrk3Step_def]; dsimp only
  rw [sfeStep_linearIsometryEquiv T hfg, sfeStep_linearIsometryEquiv T hfg,
    sphereSlerp_linearIsometryEquiv, sfeStep_linearIsometryEquiv T hfg,
    sphereSlerp_linearIsometryEquiv]

omit [InnerProductSpace ℝ E] in
/-- Generic trajectory-level unit-sphere invariance for any sphere-preserving one-step operator. -/
theorem rkTrajectory_mem_sphere {step : (E → ℝ → E) → ℝ → E → ℝ → E} {f : E → ℝ → E} {h : ℝ}
    (hstep : ∀ p : E, p ∈ sphere (0 : E) 1 → ∀ t : ℝ, step f h p t ∈ sphere (0 : E) 1)
    {p₀ : E} (hp₀ : p₀ ∈ sphere (0 : E) 1) (t₀ : ℝ) (n : ℕ) :
    rkTrajectory step f h p₀ t₀ n ∈ sphere (0 : E) 1 := by
  induction n with
  | zero => exact hp₀
  | succ m ih => exact hstep _ ih _

/-- Trajectory-level unit-sphere invariance of `sfeStep` for tangential vector fields. -/
theorem rkTrajectory_sfeStep_mem_sphere {f : E → ℝ → E}
    (hf : ∀ x : E, ‖x‖ = 1 → ∀ τ : ℝ, ⟪f x τ, x⟫ = 0)
    {p₀ : E} (hp₀ : p₀ ∈ sphere (0 : E) 1) (h t₀ : ℝ) (n : ℕ) :
    rkTrajectory sfeStep f h p₀ t₀ n ∈ sphere (0 : E) 1 :=
  rkTrajectory_mem_sphere
    (fun p hp t ↦ sfeStep_mem_sphere hp (hf p (mem_sphere_zero_iff_norm.1 hp) t) h) hp₀ t₀ n

/-- Trajectory-level unit-sphere invariance of `stvdrk2Step` for tangential vector fields. -/
theorem rkTrajectory_stvdrk2Step_mem_sphere {f : E → ℝ → E}
    (hf : ∀ x : E, ‖x‖ = 1 → ∀ τ : ℝ, ⟪f x τ, x⟫ = 0)
    {p₀ : E} (hp₀ : p₀ ∈ sphere (0 : E) 1) (h t₀ : ℝ) (n : ℕ) :
    rkTrajectory stvdrk2Step f h p₀ t₀ n ∈ sphere (0 : E) 1 :=
  rkTrajectory_mem_sphere (fun _ hp t ↦ stvdrk2Step_mem_sphere hf hp h t) hp₀ t₀ n

/-- Trajectory-level unit-sphere invariance of `stvdrk3Step` for tangential vector fields. -/
theorem rkTrajectory_stvdrk3Step_mem_sphere {f : E → ℝ → E}
    (hf : ∀ x : E, ‖x‖ = 1 → ∀ τ : ℝ, ⟪f x τ, x⟫ = 0)
    {p₀ : E} (hp₀ : p₀ ∈ sphere (0 : E) 1) (h t₀ : ℝ) (n : ℕ) :
    rkTrajectory stvdrk3Step f h p₀ t₀ n ∈ sphere (0 : E) 1 :=
  rkTrajectory_mem_sphere (fun _ hp t ↦ stvdrk3Step_mem_sphere hf hp h t) hp₀ t₀ n

private lemma mul_sinc_eq_sin (x : ℝ) : x * Real.sinc x = Real.sin x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Real.sinc_of_ne_zero hx, mul_div_cancel₀ _ hx]

private lemma sphereExp_greatCircle_deriv (p₀ q₀ : sphere (0 : E) 1)
    (hpq : ⟪(p₀ : E), (q₀ : E)⟫ = 0) (φ α : ℝ) :
    sphereExp (TauCeti.greatCircle p₀ q₀ hpq φ : E)
        (α • (TauCeti.greatCircle p₀ q₀ hpq (φ + Real.pi / 2) : E)) =
      (TauCeti.greatCircle p₀ q₀ hpq (φ + α) : E) := by
  rw [sphereExp_smul_eq, norm_eq_of_mem_sphere _, mul_one, mul_sinc_eq_sin,
    TauCeti.coe_greatCircle_apply, TauCeti.coe_greatCircle_add_pi_div_two,
    TauCeti.coe_greatCircle_apply, Real.cos_add, Real.sin_add]
  module

private lemma sphereSlerp_greatCircle_eq (p₀ q₀ : sphere (0 : E) 1)
    (hpq : ⟪(p₀ : E), (q₀ : E)⟫ = 0) {φ₁ φ₂ : ℝ} (hdiff : |φ₂ - φ₁| < Real.pi) (s : ℝ) :
    sphereSlerp (TauCeti.greatCircle p₀ q₀ hpq φ₁ : E)
        (TauCeti.greatCircle p₀ q₀ hpq φ₂ : E) s =
      (TauCeti.greatCircle p₀ q₀ hpq ((1 - s) * φ₁ + s * φ₂) : E) := by
  have hstep : (TauCeti.greatCircle p₀ q₀ hpq φ₂ : E) =
      sphereExp (TauCeti.greatCircle p₀ q₀ hpq φ₁ : E)
        ((φ₂ - φ₁) • (TauCeti.greatCircle p₀ q₀ hpq (φ₁ + Real.pi / 2) : E)) := by
    rw [sphereExp_greatCircle_deriv, add_sub_cancel]
  have horth : ⟪(TauCeti.greatCircle p₀ q₀ hpq φ₁ : E),
      (φ₂ - φ₁) • (TauCeti.greatCircle p₀ q₀ hpq (φ₁ + Real.pi / 2) : E)⟫ = 0 := by
    rw [real_inner_smul_right, TauCeti.inner_greatCircle]; simp [Real.cos_neg]
  have hbound : ‖(φ₂ - φ₁) • (TauCeti.greatCircle p₀ q₀ hpq (φ₁ + Real.pi / 2) : E)‖ < Real.pi := by
    rwa [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere _, mul_one]
  rw [hstep, sphereSlerp_exp_eq (norm_eq_of_mem_sphere _) horth hbound s, smul_smul,
    sphereExp_greatCircle_deriv]
  congr 2; ring

/-- Great-circle angle-coordinate progression for `sfeStep` along the angular-velocity flow
`θ' = θ` on `|φ| < π`: sends `greatCircle p₀ q₀ hpq θ` to `greatCircle p₀ q₀ hpq ((1 + h) * θ)`. -/
theorem sfeStep_greatCircle_eq (p₀ q₀ : sphere (0 : E) 1) (hpq : ⟪(p₀ : E), (q₀ : E)⟫ = 0)
    {f : E → ℝ → E}
    (hf : ∀ φ : ℝ, |φ| < Real.pi → ∀ τ : ℝ,
      f (TauCeti.greatCircle p₀ q₀ hpq φ : E) τ =
        φ • (TauCeti.greatCircle p₀ q₀ hpq (φ + Real.pi / 2) : E))
    {θ : ℝ} (hθ : |θ| < Real.pi) (h t : ℝ) :
    sfeStep f h (TauCeti.greatCircle p₀ q₀ hpq θ : E) t =
      (TauCeti.greatCircle p₀ q₀ hpq ((1 + h) * θ) : E) := by
  rw [sfeStep_def, hf θ hθ t, smul_smul, sphereExp_greatCircle_deriv]; congr 2; ring

/-- Great-circle angle-coordinate progression for `stvdrk2Step` along `θ' = θ` under small-step
angle bounds: advances `greatCircle p₀ q₀ hpq θ` to
`greatCircle p₀ q₀ hpq ((1 + h + h^2 / 2) * θ)`. -/
theorem stvdrk2Step_greatCircle_eq (p₀ q₀ : sphere (0 : E) 1) (hpq : ⟪(p₀ : E), (q₀ : E)⟫ = 0)
    {f : E → ℝ → E}
    (hf : ∀ φ : ℝ, |φ| < Real.pi → ∀ τ : ℝ,
      f (TauCeti.greatCircle p₀ q₀ hpq φ : E) τ =
        φ • (TauCeti.greatCircle p₀ q₀ hpq (φ + Real.pi / 2) : E))
    {θ h : ℝ} (hθ : |θ| < Real.pi) (hθ1 : |(1 + h) * θ| < Real.pi)
    (hdiff : |(2 * h + h ^ 2) * θ| < Real.pi) (t : ℝ) :
    stvdrk2Step f h (TauCeti.greatCircle p₀ q₀ hpq θ : E) t =
      (TauCeti.greatCircle p₀ q₀ hpq ((1 + h + h ^ 2 / 2) * θ) : E) := by
  rw [stvdrk2Step_def]; dsimp only
  rw [sfeStep_greatCircle_eq p₀ q₀ hpq hf hθ h t, sfeStep_greatCircle_eq p₀ q₀ hpq hf hθ1 h (t + h),
    sphereSlerp_greatCircle_eq p₀ q₀ hpq (by
      rwa [show (1 + h) * ((1 + h) * θ) - θ = (2 * h + h ^ 2) * θ by ring]) (1 / 2)]
  congr 2; ring

/-- Great-circle angle-coordinate progression for `stvdrk3Step` along `θ' = θ` under small-step
angle bounds: advances `greatCircle p₀ q₀ hpq θ` to
`greatCircle p₀ q₀ hpq ((1 + h + h^2 / 2 + h^3 / 6) * θ)`. -/
theorem stvdrk3Step_greatCircle_eq (p₀ q₀ : sphere (0 : E) 1) (hpq : ⟪(p₀ : E), (q₀ : E)⟫ = 0)
    {f : E → ℝ → E}
    (hf : ∀ φ : ℝ, |φ| < Real.pi → ∀ τ : ℝ,
      f (TauCeti.greatCircle p₀ q₀ hpq φ : E) τ =
        φ • (TauCeti.greatCircle p₀ q₀ hpq (φ + Real.pi / 2) : E))
    {θ h : ℝ} (hθ : |θ| < Real.pi) (hθ1 : |(1 + h) * θ| < Real.pi)
    (hθ3 : |(1 + h / 2 + h ^ 2 / 4) * θ| < Real.pi)
    (hdiff1 : |(2 * h + h ^ 2) * θ| < Real.pi)
    (hdiff2 : |(3 * h / 2 + 3 * h ^ 2 / 4 + h ^ 3 / 4) * θ| < Real.pi) (t : ℝ) :
    stvdrk3Step f h (TauCeti.greatCircle p₀ q₀ hpq θ : E) t =
      (TauCeti.greatCircle p₀ q₀ hpq ((1 + h + h ^ 2 / 2 + h ^ 3 / 6) * θ) : E) := by
  rw [stvdrk3Step_def]; dsimp only
  rw [sfeStep_greatCircle_eq p₀ q₀ hpq hf hθ h t, sfeStep_greatCircle_eq p₀ q₀ hpq hf hθ1 h (t + h),
    sphereSlerp_greatCircle_eq p₀ q₀ hpq (by
      rwa [show (1 + h) * ((1 + h) * θ) - θ = (2 * h + h ^ 2) * θ by ring]) (1 / 4),
    show (1 - 1 / 4 : ℝ) * θ + 1 / 4 * ((1 + h) * ((1 + h) * θ)) =
      (1 + h / 2 + h ^ 2 / 4) * θ by ring,
    sfeStep_greatCircle_eq p₀ q₀ hpq hf hθ3 h (t + h / 2),
    sphereSlerp_greatCircle_eq p₀ q₀ hpq (by
      rwa [show (1 + h) * ((1 + h / 2 + h ^ 2 / 4) * θ) - θ =
        (3 * h / 2 + 3 * h ^ 2 / 4 + h ^ 3 / 4) * θ by ring]) (2 / 3)]
  congr 2; ring

end SfeAndStvdrk

/-! ### 3. General `STVDRK-r` (`r ≥ 4`), Progressive SLERP, Non-Associativity, and Fréchet Mean -/

section GeneralStvdrkAndFrechet

section ProgressiveSlerp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Progressive pairwise SLERP accumulation `(r, s)` over `0, ..., n - 1`, skipping `α k = 0`. -/
noncomputable def progressiveSlerpPrefix (α : ℕ → ℝ) (q : ℕ → E) : ℕ → E × ℝ
  | 0 => (0, 0)
  | m + 1 =>
    let prev := progressiveSlerpPrefix α q m
    if α m = 0 then prev
    else if prev.2 = 0 then (q m, α m)
    else (sphereSlerp prev.1 (q m) (α m / (prev.2 + α m)), prev.2 + α m)

@[simp, grind =] theorem progressiveSlerpPrefix_zero (α : ℕ → ℝ) (q : ℕ → E) :
    progressiveSlerpPrefix α q 0 = (0, 0) := rfl

@[simp, grind =] theorem progressiveSlerpPrefix_succ (α : ℕ → ℝ) (q : ℕ → E) (m : ℕ) :
    progressiveSlerpPrefix α q (m + 1) =
      let prev := progressiveSlerpPrefix α q m
      if α m = 0 then prev
      else if prev.2 = 0 then (q m, α m)
      else (sphereSlerp prev.1 (q m) (α m / (prev.2 + α m)), prev.2 + α m) := rfl

/-- Progressive SLERP combination of stages `q 0, ..., q (n - 1)` with weights
`α 0, ..., α (n - 1)`, skipping zero-weight stages `α k = 0`. -/
noncomputable def progressiveSlerp (α : ℕ → ℝ) (q : ℕ → E) (n : ℕ) : E :=
  (progressiveSlerpPrefix α q n).1

/-- Definitional unfolding of `progressiveSlerp`. -/
theorem progressiveSlerp_def (α : ℕ → ℝ) (q : ℕ → E) (n : ℕ) :
    progressiveSlerp α q n = (progressiveSlerpPrefix α q n).1 := rfl

@[simp, grind =] theorem progressiveSlerp_zero (α : ℕ → ℝ) (q : ℕ → E) :
    progressiveSlerp α q 0 = 0 := rfl

/-- The second component of `progressiveSlerpPrefix` equals `∑ k ∈ Finset.range n, α k`. -/
theorem progressiveSlerpPrefix_snd_eq_sum (α : ℕ → ℝ) (q : ℕ → E) (n : ℕ) :
    (progressiveSlerpPrefix α q n).2 = ∑ k ∈ Finset.range n, α k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [progressiveSlerpPrefix_succ, Finset.sum_range_succ, ← ih]; dsimp only
    split_ifs with h0 hs
    · rw [h0, add_zero]
    · rw [hs, zero_add]
    · rfl

/-- Congruence of `progressiveSlerpPrefix` on weights `α k` and active points `q k` (`α k ≠ 0`). -/
theorem progressiveSlerpPrefix_congr {α₁ α₂ : ℕ → ℝ} {q₁ q₂ : ℕ → E} {n : ℕ}
    (hα : ∀ k < n, α₁ k = α₂ k) (hq : ∀ k < n, α₁ k ≠ 0 → q₁ k = q₂ k) :
    progressiveSlerpPrefix α₁ q₁ n = progressiveSlerpPrefix α₂ q₂ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have ih' := ih (fun k hk ↦ hα k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hq k (Nat.lt_succ_of_lt hk))
    rw [progressiveSlerpPrefix_succ, progressiveSlerpPrefix_succ, ih', hα m (Nat.lt_succ_self m)]
    dsimp only
    by_cases h0 : α₂ m = 0
    · simp [h0]
    · rw [hq m (Nat.lt_succ_self m) (by rwa [hα m (Nat.lt_succ_self m)])]

private lemma norm_progressiveSlerpPrefix {α : ℕ → ℝ} {q : ℕ → E} :
    ∀ n : ℕ, (∀ k < n, 0 ≤ α k) → (∃ k < n, 0 < α k) → (∀ k < n, 0 < α k → ‖q k‖ = 1) →
      ‖(progressiveSlerpPrefix α q n).1‖ = 1 ∧ 0 < (progressiveSlerpPrefix α q n).2
  | 0, _, hpos, _ => by rcases hpos with ⟨k, hk, _⟩; exact absurd hk (Nat.not_lt_zero k)
  | m + 1, hα, hpos, hq => by
    have hαm : ∀ k < m, 0 ≤ α k := fun k hk ↦ hα k (Nat.lt_succ_of_lt hk)
    have hqm : ∀ k < m, 0 < α k → ‖q k‖ = 1 := fun k hk ↦ hq k (Nat.lt_succ_of_lt hk)
    rw [progressiveSlerpPrefix_succ]; dsimp only
    by_cases h0 : α m = 0
    · rw [ite_eq_left h0]
      have hposm : ∃ k < m, 0 < α k := by
        rcases hpos with ⟨k, hk, hkp⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
        · exact ⟨k, hlt, hkp⟩
        · exact absurd h0 hkp.ne'
      exact norm_progressiveSlerpPrefix m hαm hposm hqm
    · have hm_pos : 0 < α m := lt_of_le_of_ne (hα m (Nat.lt_succ_self m)) (Ne.symm h0)
      rw [ite_eq_right h0]
      by_cases hs : (progressiveSlerpPrefix α q m).2 = 0
      · rw [ite_eq_left hs]; exact ⟨hq m (Nat.lt_succ_self m) hm_pos, hm_pos⟩
      · rw [ite_eq_right hs]
        have hposm : ∃ k < m, 0 < α k := by
          by_contra hnone; push Not at hnone
          exact hs (by
            rw [progressiveSlerpPrefix_snd_eq_sum]
            exact Finset.sum_eq_zero fun k hk ↦
              le_antisymm (hnone k (Finset.mem_range.1 hk)) (hαm k (Finset.mem_range.1 hk)))
        have ih := norm_progressiveSlerpPrefix m hαm hposm hqm
        exact ⟨norm_sphereSlerp ih.1 (hq m (Nat.lt_succ_self m) hm_pos) _, add_pos ih.2 hm_pos⟩

/-- Unit-sphere invariance of `progressiveSlerp` for nonnegative weights not all zero. -/
theorem norm_progressiveSlerp {α : ℕ → ℝ} {q : ℕ → E} {n : ℕ}
    (hα : ∀ k < n, 0 ≤ α k) (hpos : ∃ k < n, 0 < α k) (hq : ∀ k < n, 0 < α k → ‖q k‖ = 1) :
    ‖progressiveSlerp α q n‖ = 1 :=
  (norm_progressiveSlerpPrefix n hα hpos hq).1

/-- Sphere-membership corollary of `norm_progressiveSlerp` on `Metric.sphere (0 : E) 1`. -/
theorem progressiveSlerp_mem_sphere {α : ℕ → ℝ} {q : ℕ → E} {n : ℕ}
    (hα : ∀ k < n, 0 ≤ α k) (hpos : ∃ k < n, 0 < α k)
    (hq : ∀ k < n, 0 < α k → q k ∈ sphere (0 : E) 1) :
    progressiveSlerp α q n ∈ sphere (0 : E) 1 :=
  mem_sphere_zero_iff_norm.2
    (norm_progressiveSlerp hα hpos fun k hk hkp ↦ mem_sphere_zero_iff_norm.1 (hq k hk hkp))

/-- Under `∑_{k=0}^{i-1} α_{ik} = 1`, `α_{i,i-1} / (∑_{k=0}^{i-1} α_{ik}) = α_{i,i-1}`. -/
theorem progressiveSlerp_final_weight {α : ℕ → ℕ → ℝ} {i : ℕ}
    (hsum : (∑ k ∈ Finset.range i, α i k) = 1) :
    α i (i - 1) / (∑ k ∈ Finset.range i, α i k) = α i (i - 1) := by
  rw [hsum, div_one]

/-- Under `∑_{k=0}^m α k = 1`, `α m ≠ 0`, and nonzero prefix weight sum, the final step equals
`sphereSlerp (progressiveSlerp α q m) (q m) (α m)`. -/
theorem progressiveSlerp_succ_of_sum_eq_one {α : ℕ → ℝ} (q : ℕ → E) {m : ℕ}
    (hsum : (∑ k ∈ Finset.range (m + 1), α k) = 1)
    (hm : α m ≠ 0) (hprev : (progressiveSlerpPrefix α q m).2 ≠ 0) :
    progressiveSlerp α q (m + 1) = sphereSlerp (progressiveSlerp α q m) (q m) (α m) := by
  rw [progressiveSlerp_def, progressiveSlerpPrefix_succ]; dsimp only
  rw [ite_eq_right hm, ite_eq_right hprev, progressiveSlerpPrefix_snd_eq_sum,
    ← Finset.sum_range_succ, hsum, div_one, progressiveSlerp_def]

end ProgressiveSlerp

section GeneralStvdrk

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- General Shu–Osher `STVDRK` stage recursion driven by `(α, β)` via `sphereExp` and
`progressiveSlerp`. -/
noncomputable def generalStvdrkStages (α β : ℕ → ℕ → ℝ) (f : E → E) (h : ℝ) (p : E) : ℕ → E
  | 0 => p
  | m + 1 =>
    progressiveSlerp (α (m + 1))
      (fun k ↦
        if _ : k ≤ m then
          let qk := generalStvdrkStages α β f h p k
          if α (m + 1) k = 0 then qk
          else sphereExp qk (((β (m + 1) k / α (m + 1) k) * h) • f qk)
        else 0)
      (m + 1)
termination_by n => n
decreasing_by omega

@[simp, grind =] theorem generalStvdrkStages_zero (α β : ℕ → ℕ → ℝ) (f : E → E) (h : ℝ) (p : E) :
    generalStvdrkStages α β f h p 0 = p := by rw [generalStvdrkStages]

/-- Recursive stage `m + 1` of `generalStvdrkStages`. -/
theorem generalStvdrkStages_succ (α β : ℕ → ℕ → ℝ) (f : E → E) (h : ℝ) (p : E) (m : ℕ) :
    generalStvdrkStages α β f h p (m + 1) =
      progressiveSlerp (α (m + 1)) (fun k ↦
        let qk := generalStvdrkStages α β f h p k
        sphereExp qk (((β (m + 1) k / α (m + 1) k) * h) • f qk)) (m + 1) := by
  rw [generalStvdrkStages]; simp only [progressiveSlerp_def]; congr 1
  refine progressiveSlerpPrefix_congr (fun _ _ ↦ rfl) fun k hk hne ↦ ?_
  simp [Nat.le_of_lt_succ hk, hne]

/-- General `s`-stage `STVDRK` one-step operator associated with Shu–Osher `(α, β)`. -/
noncomputable def generalStvdrkStep (α β : ℕ → ℕ → ℝ) (s : ℕ) (f : E → E) (h : ℝ) (p : E) : E :=
  generalStvdrkStages α β f h p s

/-- Definitional unfolding of `generalStvdrkStep`. -/
theorem generalStvdrkStep_def (α β : ℕ → ℕ → ℝ) (s : ℕ) (f : E → E) (h : ℝ) (p : E) :
    generalStvdrkStep α β s f h p = generalStvdrkStages α β f h p s := rfl

private lemma sphereExp_smul_mem_sphere {f : E → E}
    (hf : ∀ x : E, ‖x‖ = 1 → ⟪f x, x⟫ = 0) {q : E} (hq : q ∈ sphere (0 : E) 1) (c : ℝ) :
    sphereExp q (c • f q) ∈ sphere (0 : E) 1 :=
  sphereExp_mem_sphere hq (by
    rw [real_inner_smul_right, real_inner_comm, hf q (mem_sphere_zero_iff_norm.1 hq), mul_zero])

/-- Unit-sphere invariance of `generalStvdrkStages` for all stages `i ≤ s`. -/
theorem generalStvdrkStages_mem_sphere {α β : ℕ → ℕ → ℝ} {s : ℕ} {f : E → E}
    (hf : ∀ x : E, ‖x‖ = 1 → ⟪f x, x⟫ = 0)
    (hα_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k < i, 0 ≤ α i k)
    (hα_sum : ∀ i, 1 ≤ i → i ≤ s → (∑ k ∈ Finset.range i, α i k) = 1)
    {p : E} (hp : p ∈ sphere (0 : E) 1) (h : ℝ) :
    ∀ i ≤ s, generalStvdrkStages α β f h p i ∈ sphere (0 : E) 1 := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simpa using hp
    | succ m =>
      rw [generalStvdrkStages_succ]
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hpos : ∃ k < m + 1, 0 < α (m + 1) k := by
        by_contra hnone; push Not at hnone
        have h0 : (∑ k ∈ Finset.range (m + 1), α (m + 1) k) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ le_antisymm (hnone k (Finset.mem_range.1 hk))
            (hα_nonneg (m + 1) hm1 hi k (Finset.mem_range.1 hk))
        linarith [hα_sum (m + 1) hm1 hi]
      exact progressiveSlerp_mem_sphere (hα_nonneg (m + 1) hm1 hi) hpos fun k hk _ ↦
        sphereExp_smul_mem_sphere hf (ih k hk (Nat.le_of_lt (Nat.lt_of_lt_of_le hk hi))) _

/-- Exact unit-sphere invariance of `generalStvdrkStep`. -/
theorem generalStvdrkStep_mem_sphere {α β : ℕ → ℕ → ℝ} {s : ℕ} {f : E → E}
    (hf : ∀ x : E, ‖x‖ = 1 → ⟪f x, x⟫ = 0)
    (hα_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k < i, 0 ≤ α i k)
    (hα_sum : ∀ i, 1 ≤ i → i ≤ s → (∑ k ∈ Finset.range i, α i k) = 1)
    {p : E} (hp : p ∈ sphere (0 : E) 1) (h : ℝ) :
    generalStvdrkStep α β s f h p ∈ sphere (0 : E) 1 :=
  generalStvdrkStages_mem_sphere hf hα_nonneg hα_sum hp h s le_rfl

/-- Gottlieb–Shu (1998) 4-stage `STVDRK4` candidate one-step operator using progressive SLERP. -/
noncomputable def stvdrk4Step (f : E → E) (h : ℝ) (p : E) : E :=
  let q₁ := sphereExp p (((0.500000000000000 : ℝ) * h) • f p)
  let q₂ := sphereSlerp (sphereExp p (((-1.065687335761845 : ℝ) * h) • f p))
    (sphereExp q₁ (((1.068486941019387 : ℝ) * h) • f q₁)) (0.594375000000000 : ℝ)
  let r₃₁ := sphereSlerp (sphereExp p (((-0.947054029524533 : ℝ) * h) • f p))
    (sphereExp q₁ (((-1.065495848810696 : ℝ) * h) • f q₁)) (0.917544541224197 : ℝ)
  let q₃ := sphereSlerp r₃₁ (sphereExp q₂ (((1.066666666666667 : ℝ) * h) • f q₂))
    (0.738093750000000 : ℝ)
  let r₄₁ := sphereSlerp (sphereExp p (((0.500000000000000 : ℝ) * h) • f p))
    (sphereExp q₁ (((0.816060062020566 : ℝ) * h) • f q₁)) (0.505236249690773 : ℝ)
  let r₄₂ := sphereSlerp r₄₁ q₂ (0.393650000000000 : ℝ)
  sphereSlerp r₄₂ (sphereExp q₃ (((0.500000000000000 : ℝ) * h) • f q₃)) (0.333333333333333 : ℝ)

/-- Definitional unfolding of `stvdrk4Step`. -/
theorem stvdrk4Step_def (f : E → E) (h : ℝ) (p : E) :
    stvdrk4Step f h p =
      let q₁ := sphereExp p (((0.500000000000000 : ℝ) * h) • f p)
      let q₂ := sphereSlerp (sphereExp p (((-1.065687335761845 : ℝ) * h) • f p))
        (sphereExp q₁ (((1.068486941019387 : ℝ) * h) • f q₁)) (0.594375000000000 : ℝ)
      let r₃₁ := sphereSlerp (sphereExp p (((-0.947054029524533 : ℝ) * h) • f p))
        (sphereExp q₁ (((-1.065495848810696 : ℝ) * h) • f q₁)) (0.917544541224197 : ℝ)
      let q₃ := sphereSlerp r₃₁ (sphereExp q₂ (((1.066666666666667 : ℝ) * h) • f q₂))
        (0.738093750000000 : ℝ)
      let r₄₁ := sphereSlerp (sphereExp p (((0.500000000000000 : ℝ) * h) • f p))
        (sphereExp q₁ (((0.816060062020566 : ℝ) * h) • f q₁)) (0.505236249690773 : ℝ)
      let r₄₂ := sphereSlerp r₄₁ q₂ (0.393650000000000 : ℝ)
      sphereSlerp r₄₂ (sphereExp q₃ (((0.500000000000000 : ℝ) * h) • f q₃))
        (0.333333333333333 : ℝ) := rfl

@[simp, grind =] theorem stvdrk4Step_zero_step (f : E → E) (p : E) :
    stvdrk4Step f 0 p = p := by
  simp only [stvdrk4Step_def, mul_zero, zero_smul, sphereExp_zero, sphereSlerp_self]

/-- Exact unit-sphere invariance of `stvdrk4Step` for tangential fields on `sphere (0 : E) 1`. -/
theorem stvdrk4Step_mem_sphere {f : E → E} (hf : ∀ x : E, ‖x‖ = 1 → ⟪f x, x⟫ = 0)
    {p : E} (hp : p ∈ sphere (0 : E) 1) (h : ℝ) : stvdrk4Step f h p ∈ sphere (0 : E) 1 := by
  rw [stvdrk4Step_def]
  have h1 := sphereExp_smul_mem_sphere hf hp ((0.500000000000000 : ℝ) * h)
  have h2 := sphereSlerp_mem_sphere (sphereExp_smul_mem_sphere hf hp ((-1.065687335761845 : ℝ) * h))
    (sphereExp_smul_mem_sphere hf h1 ((1.068486941019387 : ℝ) * h)) (0.594375000000000 : ℝ)
  have h3 := sphereSlerp_mem_sphere
    (sphereSlerp_mem_sphere (sphereExp_smul_mem_sphere hf hp ((-0.947054029524533 : ℝ) * h))
      (sphereExp_smul_mem_sphere hf h1 ((-1.065495848810696 : ℝ) * h)) (0.917544541224197 : ℝ))
    (sphereExp_smul_mem_sphere hf h2 ((1.066666666666667 : ℝ) * h)) (0.738093750000000 : ℝ)
  exact sphereSlerp_mem_sphere
    (sphereSlerp_mem_sphere
      (sphereSlerp_mem_sphere (sphereExp_smul_mem_sphere hf hp ((0.500000000000000 : ℝ) * h))
        (sphereExp_smul_mem_sphere hf h1 ((0.816060062020566 : ℝ) * h)) (0.505236249690773 : ℝ))
      h2 (0.393650000000000 : ℝ))
    (sphereExp_smul_mem_sphere hf h3 ((0.500000000000000 : ℝ) * h)) (0.333333333333333 : ℝ)

/-- Spiteri–Ruuth 5-stage 4th-order `SSSPRK(5,4)` candidate one-step operator. -/
noncomputable def sssprk54Step (f : E → E) (h : ℝ) (p : E) : E :=
  let q₁ := sphereExp p (((0.39175222700392 : ℝ) * h) • f p)
  let q₂ := sphereSlerp p (sphereExp q₁ (((0.663050807590193 : ℝ) * h) • f q₁)) 0.55562950593266
  let q₃ := sphereSlerp p (sphereExp q₂ (((0.663050807607172 : ℝ) * h) • f q₂)) 0.37989814861460
  let q₄ := sphereSlerp p (sphereExp q₃ (((0.663050807601060 : ℝ) * h) • f q₃)) 0.82192004589227
  let q₅₃ := sphereExp q₃ (((0.663050807634935 : ℝ) * h) • f q₃)
  let q₅₄ := sphereExp q₄ (((0.648818932180072 : ℝ) * h) • f q₄)
  let r₅₂ := sphereSlerp p q₂ (0.986961045402787 : ℝ)
  sphereSlerp (sphereSlerp r₅₂ q₅₃ (0.195804064212316 : ℝ)) q₅₄ (0.348336757736944 : ℝ)

/-- Definitional unfolding of `sssprk54Step`. -/
theorem sssprk54Step_def (f : E → E) (h : ℝ) (p : E) :
    sssprk54Step f h p =
      let q₁ := sphereExp p (((0.39175222700392 : ℝ) * h) • f p)
      let q₂ := sphereSlerp p (sphereExp q₁ (((0.663050807590193 : ℝ) * h) • f q₁)) 0.55562950593266
      let q₃ := sphereSlerp p (sphereExp q₂ (((0.663050807607172 : ℝ) * h) • f q₂)) 0.37989814861460
      let q₄ := sphereSlerp p (sphereExp q₃ (((0.663050807601060 : ℝ) * h) • f q₃)) 0.82192004589227
      let q₅₃ := sphereExp q₃ (((0.663050807634935 : ℝ) * h) • f q₃)
      let q₅₄ := sphereExp q₄ (((0.648818932180072 : ℝ) * h) • f q₄)
      let r₅₂ := sphereSlerp p q₂ (0.986961045402787 : ℝ)
      sphereSlerp (sphereSlerp r₅₂ q₅₃ (0.195804064212316 : ℝ)) q₅₄ (0.348336757736944 : ℝ) := rfl

@[simp, grind =] theorem sssprk54Step_zero_step (f : E → E) (p : E) :
    sssprk54Step f 0 p = p := by
  simp only [sssprk54Step_def, mul_zero, zero_smul, sphereExp_zero, sphereSlerp_self]

/-- Exact unit-sphere invariance of `sssprk54Step` for tangential fields on `sphere (0 : E) 1`. -/
theorem sssprk54Step_mem_sphere {f : E → E} (hf : ∀ x : E, ‖x‖ = 1 → ⟪f x, x⟫ = 0)
    {p : E} (hp : p ∈ sphere (0 : E) 1) (h : ℝ) : sssprk54Step f h p ∈ sphere (0 : E) 1 := by
  rw [sssprk54Step_def]
  have h1 := sphereExp_smul_mem_sphere hf hp ((0.39175222700392 : ℝ) * h)
  have h2 := sphereSlerp_mem_sphere hp
    (sphereExp_smul_mem_sphere hf h1 ((0.663050807590193 : ℝ) * h)) 0.55562950593266
  have h3 := sphereSlerp_mem_sphere hp
    (sphereExp_smul_mem_sphere hf h2 ((0.663050807607172 : ℝ) * h)) 0.37989814861460
  have h4 := sphereSlerp_mem_sphere hp
    (sphereExp_smul_mem_sphere hf h3 ((0.663050807601060 : ℝ) * h)) 0.82192004589227
  exact sphereSlerp_mem_sphere
    (sphereSlerp_mem_sphere (sphereSlerp_mem_sphere hp h2 (0.986961045402787 : ℝ))
      (sphereExp_smul_mem_sphere hf h3 ((0.663050807634935 : ℝ) * h)) (0.195804064212316 : ℝ))
    (sphereExp_smul_mem_sphere hf h4 ((0.648818932180072 : ℝ) * h)) (0.348336757736944 : ℝ)

/-- Ketcheson 10-stage 4th-order `SSSPRK(10,4)` candidate one-step operator. -/
noncomputable def sssprk104Step (f : E → E) (h : ℝ) (p : E) : E :=
  let fe : E → E := fun q ↦ sphereExp q ((h / 6) • f q)
  let q₆₅ := fe^[5] p
  let q₆ := sphereSlerp p q₆₅ (0.4 : ℝ)
  let q₁₀₁₀ := fe^[5] q₆
  sphereSlerp (sphereSlerp p q₆₅ (0.9 : ℝ)) q₁₀₁₀ (0.6 : ℝ)

/-- Definitional unfolding of `sssprk104Step`. -/
theorem sssprk104Step_def (f : E → E) (h : ℝ) (p : E) :
    sssprk104Step f h p =
      let fe : E → E := fun q ↦ sphereExp q ((h / 6) • f q)
      let q₆₅ := fe^[5] p
      let q₆ := sphereSlerp p q₆₅ (0.4 : ℝ)
      let q₁₀₁₀ := fe^[5] q₆
      sphereSlerp (sphereSlerp p q₆₅ (0.9 : ℝ)) q₁₀₁₀ (0.6 : ℝ) := rfl

@[simp, grind =] theorem sssprk104Step_zero_step (f : E → E) (p : E) :
    sssprk104Step f 0 p = p := by
  simp only [sssprk104Step_def, zero_div, zero_smul, sphereExp_zero]
  change sphereSlerp (sphereSlerp p p 0.9) (sphereSlerp p p 0.4) 0.6 = p
  simp only [sphereSlerp_self]

/-- Exact unit-sphere invariance of `sssprk104Step` for tangential fields on `sphere (0 : E) 1`. -/
theorem sssprk104Step_mem_sphere {f : E → E} (hf : ∀ x : E, ‖x‖ = 1 → ⟪f x, x⟫ = 0)
    {p : E} (hp : p ∈ sphere (0 : E) 1) (h : ℝ) : sssprk104Step f h p ∈ sphere (0 : E) 1 := by
  rw [sssprk104Step_def]
  have hiter : ∀ (n : ℕ) {q : E}, q ∈ sphere (0 : E) 1 →
      (fun x ↦ sphereExp x ((h / 6) • f x))^[n] q ∈ sphere (0 : E) 1 := by
    intro n q hq
    induction n generalizing q with
    | zero => exact hq
    | succ m ih =>
      rw [Function.iterate_succ_apply]
      exact ih (sphereExp_smul_mem_sphere hf hq _)
  have h65 := hiter 5 hp
  have h6 := sphereSlerp_mem_sphere hp h65 (0.4 : ℝ)
  exact sphereSlerp_mem_sphere (sphereSlerp_mem_sphere hp h65 (0.9 : ℝ)) (hiter 5 h6) (0.6 : ℝ)

end GeneralStvdrk

section NonAssociativityAndFrechet

private lemma sphereSlerp_inner_ortho {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v w : E} (hu : ⟪u, w⟫ = 0) (hv : ⟪v, w⟫ = 0) (t : ℝ) :
    ⟪sphereSlerp u v t, w⟫ = 0 := by
  rw [sphereSlerp_def]; dsimp only
  split_ifs
  · exact hu
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hu, hv]; ring

private lemma inner_sphereSlerp_ortho_basis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v w : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (huw : ⟪u, w⟫ = 0) (hvw : ⟪v, w⟫ = 0) (s t : ℝ) :
    ⟪sphereSlerp (sphereSlerp u v s) w t, u⟫ =
      Real.cos (t * (Real.pi / 2)) * Real.cos (s * (Real.pi / 2)) := by
  let r := sphereSlerp u v s
  have hr : ‖r‖ = 1 := norm_sphereSlerp hu hv s
  have hrw : ⟪r, w⟫ = 0 := sphereSlerp_inner_ortho huw hvw s
  have hang_rw : InnerProductGeometry.angle r w = Real.pi / 2 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two r w).1 hrw
  have hru : ⟪r, u⟫ = Real.cos (s * (Real.pi / 2)) := by
    dsimp only [r]
    rw [inner_sphereSlerp_left hu hv (by rw [huv]; norm_num),
      (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two u v).1 huv]
  have hwu : ⟪w, u⟫ = 0 := by rw [real_inner_comm, huw]
  rw [sphereSlerp_of_sin_ne_zero (by rw [hang_rw, Real.sin_pi_div_two]; norm_num), hang_rw,
    Real.sin_pi_div_two, div_one, div_one, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, hru, hwu, mul_zero, add_zero, ← Real.cos_pi_div_two_sub]
  congr 2; ring

/-- Clean equal-weight `(1/3, 1/3, 1/3)` non-order-invariance witness for progressive SLERP on
`(e₀, e₁, e₂)` in `S² ⊂ EuclideanSpace ℝ (Fin 3)`. -/
theorem progressiveSlerp_third_ne_rev :
    let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    let e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    let w : ℕ → ℝ := fun _ ↦ 1 / 3
    let q : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦ if k = 0 then e₀ else if k = 1 then e₁ else e₂
    let qRev : ℕ → EuclideanSpace ℝ (Fin 3) :=
      fun k ↦ if k = 0 then e₂ else if k = 1 then e₁ else e₀
    progressiveSlerp w q 3 ≠ progressiveSlerp w qRev 3 ∧
      sphereSlerp (sphereSlerp e₀ e₁ (1 / 2)) e₂ (1 / 3) ≠
        sphereSlerp (sphereSlerp e₂ e₁ (1 / 2)) e₀ (1 / 3) := by
  intro e₀ e₁ e₂ w q qRev
  have he0 : ‖e₀‖ = 1 := e3_norm_eq_one 1 0 0 (by norm_num)
  have he1 : ‖e₁‖ = 1 := e3_norm_eq_one 0 1 0 (by norm_num)
  have he2 : ‖e₂‖ = 1 := e3_norm_eq_one 0 0 1 (by norm_num)
  have h01 : ⟪e₀, e₁⟫ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [e₀, e₁]
  have h02 : ⟪e₀, e₂⟫ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [e₀, e₂]
  have h12 : ⟪e₁, e₂⟫ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [e₁, e₂]
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, h12]
  have h20 : ⟪e₂, e₀⟫ = 0 := by rw [real_inner_comm, h02]
  have h10 : ⟪e₁, e₀⟫ = 0 := by rw [real_inner_comm, h01]
  have hfwd_eq : progressiveSlerp w q 3 = sphereSlerp (sphereSlerp e₀ e₁ (1 / 2)) e₂ (1 / 3) := by
    rw [progressiveSlerp_def, progressiveSlerpPrefix_succ, progressiveSlerpPrefix_succ,
      progressiveSlerpPrefix_succ, progressiveSlerpPrefix_zero]
    dsimp only [w, q]; norm_num
  have hrev_eq : progressiveSlerp w qRev 3 =
      sphereSlerp (sphereSlerp e₂ e₁ (1 / 2)) e₀ (1 / 3) := by
    rw [progressiveSlerp_def, progressiveSlerpPrefix_succ, progressiveSlerpPrefix_succ,
      progressiveSlerpPrefix_succ, progressiveSlerpPrefix_zero]
    dsimp only [w, qRev]; norm_num
  have hne : sphereSlerp (sphereSlerp e₀ e₁ (1 / 2)) e₂ (1 / 3) ≠
      sphereSlerp (sphereSlerp e₂ e₁ (1 / 2)) e₀ (1 / 3) := by
    have hr1_e2 : ⟪sphereSlerp e₀ e₁ (1 / 2), e₂⟫ = 0 := sphereSlerp_inner_ortho h02 h12 (1 / 2)
    have hinner_fwd : ⟪sphereSlerp (sphereSlerp e₀ e₁ (1 / 2)) e₂ (1 / 3), e₂⟫ = 1 / 2 := by
      rw [inner_sphereSlerp_right (norm_sphereSlerp he0 he1 _) he2 (by rw [hr1_e2]; norm_num),
        (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ e₂).1 hr1_e2,
        show (1 - 1 / 3 : ℝ) * (Real.pi / 2) = Real.pi / 3 by ring, Real.cos_pi_div_three]
    have hinner_rev : ⟪sphereSlerp (sphereSlerp e₂ e₁ (1 / 2)) e₀ (1 / 3), e₂⟫ =
        (Real.sqrt 3 / 2) * (Real.sqrt 2 / 2) := by
      rw [inner_sphereSlerp_ortho_basis he2 he1 h21 h20 h10 (1 / 2) (1 / 3),
        show (1 / 3 : ℝ) * (Real.pi / 2) = Real.pi / 6 by ring,
        show (1 / 2 : ℝ) * (Real.pi / 2) = Real.pi / 4 by ring,
        Real.cos_pi_div_six, Real.cos_pi_div_four]
    intro hEq
    have h1 := congrArg (fun v ↦ ⟪v, e₂⟫) hEq
    rw [hinner_fwd, hinner_rev] at h1
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h1
    have hrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith only [hsq, hrt3, hrt2]
  exact ⟨by rw [hfwd_eq, hrev_eq]; exact hne, hne⟩

private lemma stvdrk4_q3_ne_rev_aux {a c : ℝ} (ha_lo : (0.917 : ℝ) ≤ a) (ha_hi : a ≤ 0.918) :
    let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    let e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    sphereSlerp (sphereSlerp e₀ e₁ a) e₂ (0.73809375 : ℝ) ≠
      sphereSlerp (sphereSlerp e₂ e₁ c) e₀ (0.0215956 : ℝ) := by
  intro e₀ e₁ e₂
  have he0 : ‖e₀‖ = 1 := e3_norm_eq_one 1 0 0 (by norm_num)
  have he1 : ‖e₁‖ = 1 := e3_norm_eq_one 0 1 0 (by norm_num)
  have he2 : ‖e₂‖ = 1 := e3_norm_eq_one 0 0 1 (by norm_num)
  have h01 : ⟪e₀, e₁⟫ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [e₀, e₁]
  have h02 : ⟪e₀, e₂⟫ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [e₀, e₂]
  have h12 : ⟪e₁, e₂⟫ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [e₁, e₂]
  have h10 : ⟪e₁, e₀⟫ = 0 := by rw [real_inner_comm, h01]
  have h20 : ⟪e₂, e₀⟫ = 0 := by rw [real_inner_comm, h02]
  have hr1'_e0 : ⟪sphereSlerp e₂ e₁ c, e₀⟫ = 0 := sphereSlerp_inner_ortho h20 h10 c
  let u : ℝ := (1 - 0.73809375 : ℝ) * (Real.pi / 2)
  let v : ℝ := (1 - a) * (Real.pi / 2)
  have hfwd_e0 : ⟪sphereSlerp (sphereSlerp e₀ e₁ a) e₂ (0.73809375 : ℝ), e₀⟫ =
      Real.sin u * Real.sin v := by
    rw [inner_sphereSlerp_ortho_basis he0 he1 h01 h02 h12 a (0.73809375 : ℝ),
      ← Real.sin_pi_div_two_sub, ← Real.sin_pi_div_two_sub]
    congr 2 <;> [dsimp [u]; dsimp [v]] <;> ring
  have hrev_e0 : ⟪sphereSlerp (sphereSlerp e₂ e₁ c) e₀ (0.0215956 : ℝ), e₀⟫ =
      Real.sin ((0.0215956 : ℝ) * (Real.pi / 2)) := by
    rw [inner_sphereSlerp_right (norm_sphereSlerp he2 he1 c) he0 (by rw [hr1'_e0]; norm_num),
      (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ e₀).1 hr1'_e0,
      ← Real.sin_pi_div_two_sub]
    congr 1; ring
  have hpi_lo : (3 : ℝ) < Real.pi := by
    have hsin6 : (1 / 2 : ℝ) < Real.pi / 6 := by
      simpa [Real.sin_pi_div_six] using Real.sin_lt (by positivity : (0 : ℝ) < Real.pi / 6)
    linarith
  have hpi_hi : Real.pi < (4 : ℝ) := by
    have harctan1 : Real.pi / 4 < 1 := by
      simpa [Real.arctan_one] using Real.arctan_lt_self zero_lt_one
    linarith
  have hsin_u : (0.365 : ℝ) < Real.sin u := by
    have hu_lo : (0.392 : ℝ) < u := by dsimp [u]; linarith
    have hu_hi : u < (0.524 : ℝ) := by dsimp [u]; linarith
    have hgt := Real.sin_gt_sub_cube (by linarith : (0 : ℝ) < u)
    have hcube : u ^ 3 < (0.524 : ℝ) ^ 3 := pow_lt_pow_left₀ hu_hi (by linarith) (by norm_num)
    linarith
  have hsin_v : (0.121 : ℝ) < Real.sin v := by
    have hv_lo : (0.123 : ℝ) < v := by
      calc (0.123 : ℝ) = 0.082 * (3 / 2) := by norm_num
        _ ≤ (1 - a) * (3 / 2) := by linarith
        _ < v := mul_lt_mul_of_pos_left (by linarith) (by linarith)
    have hv_hi : v < (0.166 : ℝ) := by
      calc v ≤ (1 - 0.917 : ℝ) * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ < (1 - 0.917 : ℝ) * (4 / 2) := mul_lt_mul_of_pos_left (by linarith) (by norm_num)
        _ = 0.166 := by norm_num
    have hgt := Real.sin_gt_sub_cube (by linarith : (0 : ℝ) < v)
    have hcube : v ^ 3 < (0.166 : ℝ) ^ 3 := pow_lt_pow_left₀ hv_hi (by linarith) (by norm_num)
    linarith
  have hfwd_gt : (0.0435 : ℝ) < ⟪sphereSlerp (sphereSlerp e₀ e₁ a) e₂ (0.73809375 : ℝ), e₀⟫ := by
    rw [hfwd_e0]; nlinarith only [hsin_u, hsin_v]
  have hrev_lt : ⟪sphereSlerp (sphereSlerp e₂ e₁ c) e₀ (0.0215956 : ℝ), e₀⟫ < (0.0435 : ℝ) := by
    rw [hrev_e0]
    have hle := Real.sin_le (by positivity : (0 : ℝ) ≤ (0.0215956 : ℝ) * (Real.pi / 2))
    linarith
  intro hEq
  have h1 := congrArg (fun x ↦ ⟪x, e₀⟫) hEq
  linarith

/-- Non-associativity witness for `STVDRK4` `q₃ ≠ q'₃` on `S²`: both the paper's rounded
formulas `(0.917544541224197, 0.73809375)` vs `(0.245614850055866, 0.0215956)` and exact
`progressiveSlerp` with weights `(0.0215956, 0.24031065, 0.73809375)` differ on `(e₀, e₁, e₂)`. -/
theorem stvdrk4_q3_ne_rev :
    let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    let e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    let w : ℕ → ℝ := fun k ↦ match k with | 0 => 0.0215956 | 1 => 0.24031065 | _ => 0.73809375
    let wRev : ℕ → ℝ := fun k ↦ match k with | 0 => 0.73809375 | 1 => 0.24031065 | _ => 0.0215956
    let q : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦ if k = 0 then e₀ else if k = 1 then e₁ else e₂
    let qRev : ℕ → EuclideanSpace ℝ (Fin 3) :=
      fun k ↦ if k = 0 then e₂ else if k = 1 then e₁ else e₀
    sphereSlerp (sphereSlerp e₀ e₁ (0.917544541224197 : ℝ)) e₂ (0.73809375 : ℝ) ≠
        sphereSlerp (sphereSlerp e₂ e₁ (0.245614850055866 : ℝ)) e₀ (0.0215956 : ℝ) ∧
      progressiveSlerp w q 3 ≠ progressiveSlerp wRev qRev 3 := by
  intro e₀ e₁ e₂ w wRev q qRev
  refine ⟨stvdrk4_q3_ne_rev_aux (by norm_num) (by norm_num), ?_⟩
  have hfwd : progressiveSlerp w q 3 =
      sphereSlerp (sphereSlerp e₀ e₁ ((0.24031065 : ℝ) / (0.0215956 + 0.24031065))) e₂
        (0.73809375 : ℝ) := by
    rw [progressiveSlerp_def, progressiveSlerpPrefix_succ, progressiveSlerpPrefix_succ,
      progressiveSlerpPrefix_succ, progressiveSlerpPrefix_zero]
    dsimp only [w, q]; norm_num
  have hrev : progressiveSlerp wRev qRev 3 =
      sphereSlerp (sphereSlerp e₂ e₁ ((0.24031065 : ℝ) / (0.73809375 + 0.24031065))) e₀
        (0.0215956 : ℝ) := by
    rw [progressiveSlerp_def, progressiveSlerpPrefix_succ, progressiveSlerpPrefix_succ,
      progressiveSlerpPrefix_succ, progressiveSlerpPrefix_zero]
    dsimp only [wRev, qRev]; norm_num
  rw [hfwd, hrev]
  exact stvdrk4_q3_ne_rev_aux (by norm_num) (by norm_num)

/-- Spherical Fréchet mean energy `∑ i, w i * (sphericalDist 1 q (pts i)) ^ 2` on `sphere 0 1`. -/
noncomputable def frechetEnergy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (pts : ι → sphere (0 : E) 1)
    (q : sphere (0 : E) 1) : ℝ :=
  ∑ i : ι, w i * (sphericalDist 1 q (pts i)) ^ 2

/-- Definitional unfolding of `frechetEnergy`. -/
theorem frechetEnergy_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (pts : ι → sphere (0 : E) 1)
    (q : sphere (0 : E) 1) :
    frechetEnergy w pts q = ∑ i : ι, w i * (sphericalDist 1 q (pts i)) ^ 2 := rfl

/-- The Fréchet mean objective `frechetEnergy w pts` is continuous on `Metric.sphere (0 : E) 1`. -/
theorem continuous_frechetEnergy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (pts : ι → sphere (0 : E) 1) :
    Continuous (frechetEnergy w pts) := by
  have hdist : ∀ i : ι, Continuous fun q : sphere (0 : E) 1 ↦ sphericalDist 1 q (pts i) := by
    intro i
    have heq : (fun q : sphere (0 : E) 1 ↦ sphericalDist 1 q (pts i)) =
        fun q : sphere (0 : E) 1 ↦ Real.arccos ⟪(q : E), (pts i : E)⟫ := by
      ext q
      rw [sphericalDist_one, ← Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _)
        (InnerProductGeometry.angle_le_pi _ _), InnerProductGeometry.cos_angle,
        norm_eq_of_mem_sphere q, norm_eq_of_mem_sphere (pts i), mul_one, div_one]
    rw [heq]
    exact Real.continuous_arccos.comp (continuous_subtype_val.inner continuous_const)
  have hsum : ∀ s : Finset ι, Continuous fun q : sphere (0 : E) 1 ↦
      ∑ i ∈ s, w i * (sphericalDist 1 q (pts i)) ^ 2 := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (continuous_const.mul ((hdist a).pow 2)).add ih
  exact hsum Finset.univ

/-- Existence of a Fréchet mean minimizer on `Metric.sphere (0 : E) 1` in any nontrivial
finite-dimensional real inner product space `E`. -/
theorem exists_isMinOn_frechetEnergy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (pts : ι → sphere (0 : E) 1) :
    ∃ q : sphere (0 : E) 1, IsMinOn (frechetEnergy w pts) Set.univ q := by
  have hcomp : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E) 1)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact (isCompact_univ.exists_isMinOn
    ⟨⟨sphereProj v, sphereProj_mem_sphere hv⟩, Set.mem_univ _⟩
    (continuous_frechetEnergy w pts).continuousOn).imp fun _ h ↦ h.2

end NonAssociativityAndFrechet

end GeneralStvdrkAndFrechet

end Papers.arxiv_2410_10420

module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Harsh Sharma, Mayuresh Patil, and Craig Woolsey,
"Hermite-based, One-step, Variational and Galerkin Time Integrators for Mechanical Systems",
arXiv:2201.07327 (v1), https://arxiv.org/abs/2201.07327. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2201_07327.OneStepMethods

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coupled Two-DOF Nonlinear Aeroelastic Airfoil Dynamics and One-Step Integrators

Formalization of Subsection 5.3 (, "Aeroelastic System") of Harsh Sharma, Mayuresh
Patil, and Craig Woolsey, *Hermite-based, One-step, Variational and Galerkin Time Integrators for
Mechanical Systems* (`arXiv:2201.07327v1`, `main.tex`,
lines 632–773), under standard Lean axioms.

## Main declarations

* **System carriers & positive-definite mass operator**:
  `AeroelasticSystem`, `exampleAeroelasticSystem`, `coupledAeroelasticSystem`, `aeroMassCLM`,
  `aeroMassCLM_symm`, `aeroMassCLM_pos_def_iff`, `exampleAeroelasticSystem_mass_pos_def`,
  `coupledAeroelasticSystem_mass_pos_def`.
* **Nonlinear elastic potential, quasi-steady aerodynamics & coupled Euler–Lagrange equations**:
  `aeroPitchStiffness`, `aeroPotential`, `aeroGradPotential`, `hasFDerivAt_aeroPotential`,
  `aeroEffectiveAoA`, `aeroForce`, `aeroLagrangian`, `contDiff_aeroLagrangian`, `aeroTotalEnergy`,
  `forcedELFunctional_aero_eq_zero_iff`.
* **Compiled-source discrepancy counterexamples & mechanical power balance**:
  `printedAeroLagrangian`, `printedAeroLagrangian_discrepancy_counterexample`,
  `printedAeroPitchResidual`, `printedAeroPitchResidual_sign_counterexample`,
  `deriv_aeroTotalEnergy_eq`, `aeroTotalEnergy_antitone_zero_aero`.
* **One-step variational & Petrov–Galerkin characterizations and coupled 2-DOF witnesses**:
  `isOneStepVariationalStep_aero_iff`, `isOneStepGalerkinStep_aero_iff`,
  `isOneStepGalerkinStep_aero_components_iff`,
  `exampleAeroelasticSystem_equilibrium_solves_oneStep`,
  `coupledAeroelastic_nonconstant_oneStep_witness`.

## Source correspondence

* Subsection 5.3 (lines 632–773, Figures 8–12): Eqs. (41)–(45) (lines 636–653), coupled 2-DOF
  plunge–pitch Euler–Lagrange equations on `EuclideanSpace ℝ (Fin 2)`, structural damping and
  aerodynamic lift/moment power balance, discrepancy counterexamples for Eqs. (41) and (45)
  (lines 636 and 651), and coupled 2-DOF instantiations of both `IsOneStepVariationalStep` and
  `IsOneStepGalerkinStep`.

## Formalization Notes

* In `arXiv:2201.07327v1`, Subsection 5.3, Eq. (41) (line 636) omits the $\tfrac{1}{2}$ factors on
  $m_{\mathrm{T}} \dot{h}^2$ and $I_\alpha \dot{\alpha}^2$ and the semi-chord $b$ in
  $m_{\mathrm{W}} x_\alpha b \dot{h}\dot{\alpha}$ needed to produce Eqs. (44) and (45) (lines 648
  and 651) (`printedAeroLagrangian_discrepancy_counterexample`).
* In `arXiv:2201.07327v1`, Subsection 5.3, Eq. (45) (line 651) prints
  $+\rho U^2 b^2 C_{M_\alpha} \alpha_{\mathrm{eff}}$ instead of
  $-\rho U^2 b^2 C_{M_\alpha} \alpha_{\mathrm{eff}}$ from $f_\alpha$ in Eq. (43) (line 644)
  (`printedAeroPitchResidual_sign_counterexample`).
-/

public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff Interval InnerProductSpace Topology

namespace Papers.arxiv_2201_07327

open NumericalAnalysis VariationalIntegrator

section AeroelasticAirfoil

/-- Coupled 2-DOF plunge–pitch nonlinear aeroelastic airfoil. -/
@[ext] structure AeroelasticSystem where
  /-- Total mass $m_{\mathrm{T}}$ of the plunge–pitch assembly. -/
  mT : ℝ
  /-- Wing mass $m_{\mathrm{W}}$. -/
  mW : ℝ
  /-- Pitch moment of inertia $I_\alpha$ about the elastic axis. -/
  Iα : ℝ
  /-- Dimensionless static unbalance $x_\alpha$. -/
  xα : ℝ
  /-- Airfoil semi-chord $b$. -/
  b : ℝ
  /-- Elastic axis location $a$. -/
  a : ℝ
  /-- Linear plunge spring stiffness $k_h$. -/
  kh : ℝ
  /-- Linear pitch spring stiffness $k_{\alpha_0}$. -/
  kα0 : ℝ
  /-- Quadratic pitch spring stiffness $k_{\alpha_1}$. -/
  kα1 : ℝ
  /-- Cubic pitch spring stiffness $k_{\alpha_2}$. -/
  kα2 : ℝ
  /-- Structural plunge damping $c_h$. -/
  ch : ℝ
  /-- Structural pitch damping $c_\alpha$. -/
  cα : ℝ
  /-- Freestream air density $\rho$. -/
  ρ : ℝ
  /-- Freestream velocity $U$. -/
  U : ℝ
  /-- Lift-curve slope $C_{L_\alpha}$. -/
  CLα : ℝ
  /-- Moment-curve slope $C_{M_\alpha}$. -/
  CMα : ℝ

/-- Concrete physically realistic coupled 2-DOF aeroelastic airfoil instance (`mT > 0`,
`mT * Iα - (mW * xα * b)^2 > 0`, `U > 0`, positive stiffnesses and structural damping). -/
@[expose] noncomputable def exampleAeroelasticSystem : AeroelasticSystem where
  mT := 12; mW := 2; Iα := 1 / 2; xα := 1 / 4; b := 1 / 5; a := -1 / 5
  kh := 2000; kα0 := 50; kα1 := 10; kα2 := 100
  ch := 20; cα := 1 / 2; ρ := 6 / 5; U := 10; CLα := 6; CMα := 1

/-- Explicitly parameterized physically non-degenerate coupled 2-DOF aeroelastic airfoil instance
with strictly positive masses, inertia, static unbalance coupling, positive-definite mass matrix,
positive plunge and cubic pitch stiffnesses, structural damping, air density, and freestream speed,
admitting an exact non-constant coupled 2-DOF step for both one-step integrators. -/
@[expose] noncomputable def coupledAeroelasticSystem : AeroelasticSystem where
  mT := 7 / 2; mW := 1; Iα := 3 / 2; xα := 1 / 2; b := 1; a := -1 / 2
  kh := 8; kα0 := 216; kα1 := -280; kα2 := 168
  ch := 8; cα := 4; ρ := 1; U := 2; CLα := 2; CMα := 9

/-- Coupled `2 × 2` aeroelastic mass operator on `EuclideanSpace ℝ (Fin 2)` (`q 0 = h`, `q 1 = α`):
`M = [[mT, mW * xα * b], [mW * xα * b, Iα]]`. -/
@[expose] noncomputable def aeroMassCLM (S : AeroelasticSystem) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Matrix.toEuclideanLin (Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => S.mT | 0, 1 => S.mW * S.xα * S.b
    | 1, 0 => S.mW * S.xα * S.b | 1, 1 => S.Iα)).toContinuousLinearMap

@[simp, grind =] theorem aeroMassCLM_apply_zero (S : AeroelasticSystem)
    (v : EuclideanSpace ℝ (Fin 2)) :
    aeroMassCLM S v 0 = S.mT * v 0 + S.mW * S.xα * S.b * v 1 := by
  simp [aeroMassCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp, grind =] theorem aeroMassCLM_apply_one (S : AeroelasticSystem)
    (v : EuclideanSpace ℝ (Fin 2)) :
    aeroMassCLM S v 1 = S.mW * S.xα * S.b * v 0 + S.Iα * v 1 := by
  simp [aeroMassCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Symmetry (self-adjointness) of `aeroMassCLM S` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem aeroMassCLM_symm (S : AeroelasticSystem) (u w : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, aeroMassCLM S w⟫_ℝ = ⟪aeroMassCLM S u, w⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    aeroMassCLM_apply_zero, aeroMassCLM_apply_one]; ring

/-- Sylvester positive-definiteness criterion (`↔`) for `aeroMassCLM S`. -/
theorem aeroMassCLM_pos_def_iff (S : AeroelasticSystem) :
    (∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → 0 < ⟪v, aeroMassCLM S v⟫_ℝ) ↔
      0 < S.mT ∧ 0 < S.mT * S.Iα - (S.mW * S.xα * S.b) ^ 2 := by
  have hq (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, aeroMassCLM S v⟫_ℝ =
      S.mT * (v 0) ^ 2 + 2 * (S.mW * S.xα * S.b) * (v 0) * (v 1) + S.Iα * (v 1) ^ 2 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      aeroMassCLM_apply_zero, aeroMassCLM_apply_one]; ring
  constructor
  · intro h
    have hmT : 0 < S.mT := by
      have hne : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun heq ↦ by
        simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
      simpa [hq] using h !₂[1, 0] hne
    refine ⟨hmT, ?_⟩
    let w : EuclideanSpace ℝ (Fin 2) := !₂[-(S.mW * S.xα * S.b), S.mT]
    have hw : w ≠ 0 := fun heq ↦ hmT.ne' (by
      simpa [w] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) heq)
    have hpos := h w hw
    rw [hq] at hpos; simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one] at hpos
    have hfac : S.mT * (-(S.mW * S.xα * S.b)) ^ 2 +
        2 * (S.mW * S.xα * S.b) * -(S.mW * S.xα * S.b) * S.mT + S.Iα * S.mT ^ 2 =
        S.mT * (S.mT * S.Iα - (S.mW * S.xα * S.b) ^ 2) := by ring
    rw [hfac] at hpos; nlinarith
  · rintro ⟨hmT, hdet⟩ v hv
    rw [hq]
    have hcomp : S.mT * (S.mT * (v 0) ^ 2 + 2 * (S.mW * S.xα * S.b) * (v 0) * (v 1) +
        S.Iα * (v 1) ^ 2) = (S.mT * v 0 + S.mW * S.xα * S.b * v 1) ^ 2 +
        (S.mT * S.Iα - (S.mW * S.xα * S.b) ^ 2) * (v 1) ^ 2 := by ring
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hv (by ext i; fin_cases i <;> simp [h0.1, h0.2])
    have hsum_pos : 0 < (S.mT * v 0 + S.mW * S.xα * S.b * v 1) ^ 2 +
        (S.mT * S.Iα - (S.mW * S.xα * S.b) ^ 2) * (v 1) ^ 2 := by
      rcases eq_or_ne (v 1) 0 with h1 | h1
      · have h0 : v 0 ≠ 0 := hne.resolve_right (not_not.2 h1)
        rw [h1, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
        exact sq_pos_of_ne_zero (mul_ne_zero hmT.ne' h0)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero h1))
    nlinarith

/-- Positive-definiteness of the mass operator on `exampleAeroelasticSystem`. -/
theorem exampleAeroelasticSystem_mass_pos_def :
    ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → 0 < ⟪v, aeroMassCLM exampleAeroelasticSystem v⟫_ℝ :=
  (aeroMassCLM_pos_def_iff exampleAeroelasticSystem).2 ⟨by norm_num [exampleAeroelasticSystem],
    by norm_num [exampleAeroelasticSystem]⟩

/-- Positive-definiteness of the mass operator on `coupledAeroelasticSystem`. -/
theorem coupledAeroelasticSystem_mass_pos_def :
    ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → 0 < ⟪v, aeroMassCLM coupledAeroelasticSystem v⟫_ℝ :=
  (aeroMassCLM_pos_def_iff coupledAeroelasticSystem).2 ⟨by norm_num [coupledAeroelasticSystem],
    by norm_num [coupledAeroelasticSystem]⟩

/-- Nonlinear cubic pitch stiffness $k_\alpha(\alpha) = k_{\alpha_0} + k_{\alpha_1}\alpha +
k_{\alpha_2}\alpha^2$. -/
@[expose] def aeroPitchStiffness (S : AeroelasticSystem) (α : ℝ) : ℝ :=
  S.kα0 + S.kα1 * α + S.kα2 * α ^ 2
theorem aeroPitchStiffness_def (S : AeroelasticSystem) (α : ℝ) :
    aeroPitchStiffness S α = S.kα0 + S.kα1 * α + S.kα2 * α ^ 2 := rfl

/-- Elastic potential energy on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def aeroPotential (S : AeroelasticSystem) (q : EuclideanSpace ℝ (Fin 2)) :
    ℝ := (1 / 2 : ℝ) * S.kh * (q 0) ^ 2 + (1 / 2 : ℝ) * S.kα0 * (q 1) ^ 2 +
      (1 / 3 : ℝ) * S.kα1 * (q 1) ^ 3 + (1 / 4 : ℝ) * S.kα2 * (q 1) ^ 4
theorem aeroPotential_def (S : AeroelasticSystem) (q : EuclideanSpace ℝ (Fin 2)) :
    aeroPotential S q = (1 / 2 : ℝ) * S.kh * (q 0) ^ 2 + (1 / 2 : ℝ) * S.kα0 * (q 1) ^ 2 +
      (1 / 3 : ℝ) * S.kα1 * (q 1) ^ 3 + (1 / 4 : ℝ) * S.kα2 * (q 1) ^ 4 := rfl

/-- Exact Euclidean gradient of `aeroPotential S` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def aeroGradPotential (S : AeroelasticSystem) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := !₂[S.kh * q 0, aeroPitchStiffness S (q 1) * q 1]
@[simp, grind =] theorem aeroGradPotential_zero (S : AeroelasticSystem)
    (q : EuclideanSpace ℝ (Fin 2)) : aeroGradPotential S q 0 = S.kh * q 0 := rfl
@[simp, grind =] theorem aeroGradPotential_one (S : AeroelasticSystem)
    (q : EuclideanSpace ℝ (Fin 2)) :
    aeroGradPotential S q 1 = aeroPitchStiffness S (q 1) * q 1 := rfl

private theorem hasFDerivAt_euclid_coord (i : Fin 2) (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) q :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private theorem hasDerivAt_euclid_pair {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ ↦ (!₂[f s, g s] : EuclideanSpace ℝ (Fin 2))) !₂[f', g'] t := by
  have hl : HasDerivAt (fun s : ℝ ↦ (![f s, g s] : Fin 2 → ℝ)) ![f', g'] t :=
    hasDerivAt_pi.2 fun i ↦ by
      fin_cases i
      · exact hf
      · exact hg
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hl

private theorem continuous_euclid_pair {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X ↦ (!₂[f x, g x] : EuclideanSpace ℝ (Fin 2))) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact hf
  · exact hg

/-- Exact Fréchet derivative of `aeroPotential S` via `innerSL ℝ (aeroGradPotential S q)`. -/
theorem hasFDerivAt_aeroPotential (S : AeroelasticSystem) (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (aeroPotential S) (innerSL ℝ (aeroGradPotential S q)) q := by
  have hp0 := hasFDerivAt_euclid_coord 0 q
  have hp1 := hasFDerivAt_euclid_coord 1 q
  have h := ((((hp0.pow 2).const_mul ((1 / 2 : ℝ) * S.kh)).fun_add
    ((hp1.pow 2).const_mul ((1 / 2 : ℝ) * S.kα0))).fun_add
    ((hp1.pow 3).const_mul ((1 / 3 : ℝ) * S.kα1))).fun_add
    ((hp1.pow 4).const_mul ((1 / 4 : ℝ) * S.kα2))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj,
    innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    aeroGradPotential_zero, aeroGradPotential_one, aeroPitchStiffness_def]; ring

/-- Quasi-steady effective angle of attack $\alpha_{\mathrm{eff}}$. -/
@[expose] noncomputable def aeroEffectiveAoA (S : AeroelasticSystem)
    (q v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  q 1 + v 0 / S.U + (1 / 2 - S.a) * S.b * (v 1 / S.U)
theorem aeroEffectiveAoA_def (S : AeroelasticSystem) (q v : EuclideanSpace ℝ (Fin 2)) :
    aeroEffectiveAoA S q v = q 1 + v 0 / S.U + (1 / 2 - S.a) * S.b * (v 1 / S.U) := rfl

/-- Coupled nonconservative structural-damping and aerodynamic force vector `(f_h, f_α)`. -/
@[expose] noncomputable def aeroForce (S : AeroelasticSystem)
    (qv : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-S.ch * qv.2 0 + S.ρ * S.U ^ 2 * S.b * S.CLα * aeroEffectiveAoA S qv.1 qv.2,
     -S.cα * qv.2 1 + S.ρ * S.U ^ 2 * S.b ^ 2 * S.CMα * aeroEffectiveAoA S qv.1 qv.2]
@[simp, grind =] theorem aeroForce_zero (S : AeroelasticSystem) (q v : EuclideanSpace ℝ (Fin 2)) :
    aeroForce S (q, v) 0 =
      -S.ch * v 0 + S.ρ * S.U ^ 2 * S.b * S.CLα * aeroEffectiveAoA S q v := rfl
@[simp, grind =] theorem aeroForce_one (S : AeroelasticSystem) (q v : EuclideanSpace ℝ (Fin 2)) :
    aeroForce S (q, v) 1 =
      -S.cα * v 1 + S.ρ * S.U ^ 2 * S.b ^ 2 * S.CMα * aeroEffectiveAoA S q v := rfl

/-- True mechanical Lagrangian for the 2-DOF aeroelastic system on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def aeroLagrangian (S : AeroelasticSystem) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
  separableLagrangian (fun _ ↦ aeroMassCLM S) (aeroPotential S)
theorem aeroLagrangian_def (S : AeroelasticSystem) :
    aeroLagrangian S = separableLagrangian (fun _ ↦ aeroMassCLM S) (aeroPotential S) := rfl

/-- `C¹` smoothness of `aeroLagrangian S` on `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`.
-/
theorem contDiff_aeroLagrangian (S : AeroelasticSystem) : ContDiff ℝ 1 (aeroLagrangian S) := by
  have hp0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := by
    simpa only [EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff (n := 1)
  have hp1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := by
    simpa only [EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff (n := 1)
  have hpot_c1 : ContDiff ℝ 1 (aeroPotential S) :=
    ((((contDiff_const.mul (hp0.pow 2)).add (contDiff_const.mul (hp1.pow 2))).add
      (contDiff_const.mul (hp1.pow 3))).add (contDiff_const.mul (hp1.pow 4)))
  have hkin_c1 : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * ⟪p.2, aeroMassCLM S p.2⟫_ℝ) :=
    contDiff_const.mul ((contDiff_snd (n := 1)).inner ℝ
      (((aeroMassCLM S).contDiff (n := 1)).comp contDiff_snd))
  have hfun : aeroLagrangian S = fun p ↦ (1 / 2 : ℝ) * ⟪p.2, aeroMassCLM S p.2⟫_ℝ -
      aeroPotential S p.1 := by ext ⟨q, v⟩; rw [aeroLagrangian_def, separableLagrangian_def]
  rw [hfun]; exact hkin_c1.sub (hpot_c1.comp contDiff_fst)

private theorem continuous_aeroForce (S : AeroelasticSystem) : Continuous (aeroForce S) := by
  have hq0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_fst).congr fun _ ↦ rfl
  have hq1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_fst).congr fun _ ↦ rfl
  have hv0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_snd).congr fun _ ↦ rfl
  have hv1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_snd).congr fun _ ↦ rfl
  have haoa : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      aeroEffectiveAoA S p.1 p.2) :=
    (hq1.add (hv0.div_const S.U)).add (continuous_const.mul (hv1.div_const S.U))
  exact continuous_euclid_pair
    ((continuous_const.mul hv0).add (continuous_const.mul haoa))
    ((continuous_const.mul hv1).add (continuous_const.mul haoa))

private theorem continuous_aeroGradPotential (S : AeroelasticSystem) :
    Continuous (aeroGradPotential S) := by
  have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.congr fun _ ↦ rfl
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.congr fun _ ↦ rfl
  exact continuous_euclid_pair (continuous_const.mul h0)
    (((continuous_const.add (continuous_const.mul h1)).add
      (continuous_const.mul (h1.pow 2))).mul h1)

/-- Total mechanical energy $E = \frac{1}{2}\langle \dot{\mathbf{q}}, \mathbb{M}\dot{\mathbf{q}}
\rangle + U(\mathbf{q})$ of the 2-DOF aeroelastic system. -/
@[expose] noncomputable def aeroTotalEnergy (S : AeroelasticSystem)
    (qv : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ⟪qv.2, aeroMassCLM S qv.2⟫_ℝ + aeroPotential S qv.1
theorem aeroTotalEnergy_def (S : AeroelasticSystem)
    (qv : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    aeroTotalEnergy S qv = (1 / 2 : ℝ) * ⟪qv.2, aeroMassCLM S qv.2⟫_ℝ + aeroPotential S qv.1 := rfl

/-- **Exact Coupled 2-DOF Forced Euler–Lagrange Equations** on `EuclideanSpace ℝ (Fin 2)`:
`forcedELFunctional (aeroLagrangian S) (aeroForce S) q t = 0` holds iff both plunge and pitch
governing equations hold simultaneously. -/
theorem forcedELFunctional_aero_eq_zero_iff (S : AeroelasticSystem)
    {q : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) (hq' : DifferentiableAt ℝ (deriv q) t) :
    forcedELFunctional (aeroLagrangian S) (aeroForce S) q t = 0 ↔
      (S.mT * deriv (deriv q) t 0 + S.mW * S.xα * S.b * deriv (deriv q) t 1 +
          S.ch * deriv q t 0 + S.kh * q t 0 -
          S.ρ * S.U ^ 2 * S.b * S.CLα * aeroEffectiveAoA S (q t) (deriv q t) = 0 ∧
       S.Iα * deriv (deriv q) t 1 + S.mW * S.xα * S.b * deriv (deriv q) t 0 +
          S.cα * deriv q t 1 + aeroPitchStiffness S (q t 1) * q t 1 -
          S.ρ * S.U ^ 2 * S.b ^ 2 * S.CMα * aeroEffectiveAoA S (q t) (deriv q t) = 0) := by
  rw [aeroLagrangian_def, forcedELFunctional_separableLagrangian_const_mass_eq_zero_iff
    (aeroForce S) (aeroMassCLM_symm S) (hasFDerivAt_aeroPotential S (q t)) hq hq']
  rw [PiLp.ext_iff, Fin.forall_fin_two]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply, aeroMassCLM_apply_zero,
    aeroMassCLM_apply_one, aeroGradPotential_zero, aeroGradPotential_one, aeroForce_zero,
    aeroForce_one]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Aeroelastic Lagrangian expression omitting the `1/2` kinetic factors and the semi-chord `b` on
the cross-coupling term. -/
@[expose] noncomputable def printedAeroLagrangian (S : AeroelasticSystem)
    (qv : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  S.mT * (qv.2 0) ^ 2 + S.Iα * (qv.2 1) ^ 2 + S.mW * S.xα * qv.2 0 * qv.2 1 - aeroPotential S qv.1
theorem printedAeroLagrangian_def (S : AeroelasticSystem)
    (qv : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    printedAeroLagrangian S qv = S.mT * (qv.2 0) ^ 2 + S.Iα * (qv.2 1) ^ 2 +
      S.mW * S.xα * qv.2 0 * qv.2 1 - aeroPotential S qv.1 := rfl

/-- Discrepancy witness for `printedAeroLagrangian`: on `exampleAeroelasticSystem` at
`q(t) = (t^2/2, 0)` at `t = 0`, the true equations give inertial acceleration `mT = 12` whereas
`printedAeroLagrangian` produces `2 * mT = 24 ≠ 12` (non-vanishing residual `-12 ≠ 0`). -/
theorem printedAeroLagrangian_discrepancy_counterexample :
    let S := exampleAeroelasticSystem
    let q : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[t ^ 2 / 2, 0]
    let f₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ !₂[S.mT, S.mW * S.xα * S.b]
    forcedELFunctional (aeroLagrangian S) f₀ q 0 = 0 ∧
      forcedELFunctional (printedAeroLagrangian S) f₀ q 0 !₂[1, 0] = -S.mT ∧
      forcedELFunctional (printedAeroLagrangian S) f₀ q 0 ≠ 0 := by
  intro S q f₀
  have hq_d (t : ℝ) : HasDerivAt q !₂[t, 0] t :=
    hasDerivAt_euclid_pair (((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring))
      (hasDerivAt_const t 0)
  have hq' : deriv q = fun t ↦ !₂[t, 0] := funext fun t ↦ (hq_d t).deriv
  have hq'_d (t : ℝ) : HasDerivAt (deriv q) !₂[1, 0] t := by
    rw [hq']; exact hasDerivAt_euclid_pair (hasDerivAt_id t) (hasDerivAt_const t 0)
  have hq'' : deriv (deriv q) 0 = !₂[1, 0] := (hq'_d 0).deriv
  have htrue : forcedELFunctional (aeroLagrangian S) f₀ q 0 = 0 := by
    rw [aeroLagrangian_def, forcedELFunctional_separableLagrangian_const_mass_eq_zero_iff f₀
      (aeroMassCLM_symm S) (hasFDerivAt_aeroPotential S (q 0)) (hq_d 0).differentiableAt
      (hq'_d 0).differentiableAt, hq'']
    ext i; fin_cases i <;> simp [q, f₀, aeroPitchStiffness_def]
  have hpr_pos : fderiv ℝ (fun x ↦ printedAeroLagrangian S (x, deriv q 0)) (q 0) = 0 := by
    have hconst : (fun x ↦ printedAeroLagrangian S (x, deriv q 0)) =
        fun x ↦ -aeroPotential S x := by
      ext x; rw [printedAeroLagrangian_def, hq']; simp
    rw [hconst, ((hasFDerivAt_aeroPotential S (q 0)).fun_neg).fderiv]
    exact ContinuousLinearMap.ext fun w ↦ by
      simp [q, PiLp.inner_apply, Fin.sum_univ_two, aeroPitchStiffness_def]
  have hpr_vel (s : ℝ) : fderiv ℝ (fun v ↦ printedAeroLagrangian S (q s, v)) (deriv q s) =
      (2 * S.mT * s) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (S.mW * S.xα * s) • EuclideanSpace.proj (𝕜 := ℝ) 1 := by
    have hp0 := hasFDerivAt_euclid_coord 0 (deriv q s)
    have hp1 := hasFDerivAt_euclid_coord 1 (deriv q s)
    have hd := ((((hp0.pow 2).const_mul S.mT).fun_add ((hp1.pow 2).const_mul S.Iα)).fun_add
      ((hp0.const_mul (S.mW * S.xα)).fun_mul hp1)).sub_const (aeroPotential S (q s))
    refine (hd.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)).fderiv
    rw [hq']; simp [S]; ring
  have hmom_d : HasDerivAt (fun s ↦ fderiv ℝ (fun v ↦ printedAeroLagrangian S (q s, v)) (deriv q s))
      ((2 * S.mT) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (S.mW * S.xα) • EuclideanSpace.proj (𝕜 := ℝ) 1) 0 := by
    simp_rw [hpr_vel]
    exact (((hasDerivAt_id (0 : ℝ)).const_mul (2 * S.mT) |>.congr_deriv (by ring)).smul_const
      _).fun_add
      (((hasDerivAt_id (0 : ℝ)).const_mul (S.mW * S.xα) |>.congr_deriv (by ring)).smul_const _)
  have hval : forcedELFunctional (printedAeroLagrangian S) f₀ q 0 !₂[1, 0] = -S.mT := by
    rw [forcedELFunctional_apply, hpr_pos, hmom_d.deriv]
    simp only [zero_apply, add_apply, smul_apply, EuclideanSpace.coe_proj, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      conj_trivial, f₀]; ring
  refine ⟨htrue, hval, fun h0 ↦ ?_⟩
  rw [h0, zero_apply] at hval; norm_num [S, exampleAeroelasticSystem] at hval

/-- Pitch residual expression with `+ ρ U^2 b^2 C_{Mα} α_eff` instead of `-`. -/
@[expose] noncomputable def printedAeroPitchResidual (S : AeroelasticSystem)
    (q q' q'' : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  S.Iα * q'' 1 + S.mW * S.xα * S.b * q'' 0 + S.cα * q' 1 +
    aeroPitchStiffness S (q 1) * q 1 + S.ρ * S.U ^ 2 * S.b ^ 2 * S.CMα * aeroEffectiveAoA S q q'
theorem printedAeroPitchResidual_def (S : AeroelasticSystem)
    (q q' q'' : EuclideanSpace ℝ (Fin 2)) :
    printedAeroPitchResidual S q q' q'' = S.Iα * q'' 1 + S.mW * S.xα * S.b * q'' 0 +
      S.cα * q' 1 + aeroPitchStiffness S (q 1) * q 1 +
      S.ρ * S.U ^ 2 * S.b ^ 2 * S.CMα * aeroEffectiveAoA S q q' := rfl

/-- Sign discrepancy witness for `printedAeroPitchResidual`: on `exampleAeroelasticSystem`, for
`q(t) = (0, 1 + a₂ t^2/2)` solving the true pitch equation at `t = 0`, `printedAeroPitchResidual`
evaluates to `2 * ρ * U^2 * b^2 * CMα = 48 / 5 ≠ 0`. -/
theorem printedAeroPitchResidual_sign_counterexample :
    let S := exampleAeroelasticSystem
    let a₂ : ℝ := (S.ρ * S.U ^ 2 * S.b ^ 2 * S.CMα - aeroPitchStiffness S 1 * 1) / S.Iα
    let q : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[0, 1 + a₂ * t ^ 2 / 2]
    S.Iα * deriv (deriv q) 0 1 + S.mW * S.xα * S.b * deriv (deriv q) 0 0 + S.cα * deriv q 0 1 +
        aeroPitchStiffness S (q 0 1) * q 0 1 -
        S.ρ * S.U ^ 2 * S.b ^ 2 * S.CMα * aeroEffectiveAoA S (q 0) (deriv q 0) = 0 ∧
      printedAeroPitchResidual S (q 0) (deriv q 0) (deriv (deriv q) 0) = 48 / 5 ∧
      printedAeroPitchResidual S (q 0) (deriv q 0) (deriv (deriv q) 0) ≠ 0 := by
  intro S a₂ q
  have hq_d (t : ℝ) : HasDerivAt q !₂[0, a₂ * t] t :=
    hasDerivAt_euclid_pair (hasDerivAt_const t 0)
      ((((hasDerivAt_pow 2 t).const_mul a₂ |>.div_const 2).const_add 1).congr_deriv (by ring))
  have hq' : deriv q = fun t ↦ !₂[0, a₂ * t] := funext fun t ↦ (hq_d t).deriv
  have hq'' : deriv (deriv q) 0 = !₂[0, a₂] := by
    rw [hq']
    exact (hasDerivAt_euclid_pair (hasDerivAt_const 0 0)
      (((hasDerivAt_id 0).const_mul a₂).congr_deriv (by ring))).deriv
  rw [hq'', hq']; simp only [printedAeroPitchResidual_def, aeroEffectiveAoA_def,
    aeroPitchStiffness_def, q, a₂, S, exampleAeroelasticSystem, Matrix.cons_val_zero,
    Matrix.cons_val_one]; norm_num

/-- **Exact Coupled Aeroelastic Energy Rate / Power Balance Identity**: along any solution of the
coupled 2-DOF Euler–Lagrange equations, `dE/dt` equals structural damping dissipation plus
aerodynamic lift and moment power. -/
theorem deriv_aeroTotalEnergy_eq (S : AeroelasticSystem) {q : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) (hq' : DifferentiableAt ℝ (deriv q) t)
    (heq : forcedELFunctional (aeroLagrangian S) (aeroForce S) q t = 0) :
    deriv (fun s ↦ aeroTotalEnergy S (q s, deriv q s)) t =
      -S.ch * (deriv q t 0) ^ 2 - S.cα * (deriv q t 1) ^ 2 +
        S.ρ * S.U ^ 2 * S.b * aeroEffectiveAoA S (q t) (deriv q t) *
          (S.CLα * deriv q t 0 + S.b * S.CMα * deriv q t 1) := by
  have hkin : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ⟪deriv q s, aeroMassCLM S (deriv q s)⟫_ℝ)
      ⟪deriv q t, aeroMassCLM S (deriv (deriv q) t)⟫_ℝ t := by
    have h1 := hq'.hasDerivAt.inner ℝ
      ((aeroMassCLM S).hasFDerivAt.comp_hasDerivAt t hq'.hasDerivAt)
    refine (h1.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    dsimp only [Function.comp_def]
    rw [aeroMassCLM_symm S (deriv q t), real_inner_comm (deriv (deriv q) t)]; ring
  have hpot : HasDerivAt (fun s ↦ aeroPotential S (q s))
      ⟪aeroGradPotential S (q t), deriv q t⟫_ℝ t :=
    ((hasFDerivAt_aeroPotential S (q t)).comp_hasDerivAt t hq.hasDerivAt).congr_deriv
      (innerSL_apply_apply ℝ (aeroGradPotential S (q t)) (deriv q t))
  have hE : deriv (fun s ↦ aeroTotalEnergy S (q s, deriv q s)) t =
      ⟪deriv q t, aeroMassCLM S (deriv (deriv q) t) + aeroGradPotential S (q t)⟫_ℝ := by
    simp only [aeroTotalEnergy_def]
    rw [(hkin.fun_add hpot).deriv, inner_add_right, real_inner_comm (aeroGradPotential S (q t))]
  rw [hE]
  have hres := (forcedELFunctional_separableLagrangian_const_mass_eq_zero_iff (aeroForce S)
    (aeroMassCLM_symm S) (hasFDerivAt_aeroPotential S (q t)) hq hq').1 (aeroLagrangian_def S ▸ heq)
  rw [sub_eq_zero.1 hres]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    aeroForce_zero, aeroForce_one]; ring

/-- Monotonic total-energy decay on `[ti, tf]` in the purely structural-damped regime
(`CLα = 0, CMα = 0, 0 ≤ ch, 0 ≤ cα`). -/
theorem aeroTotalEnergy_antitone_zero_aero (S : AeroelasticSystem)
    (hCL : S.CLα = 0) (hCM : S.CMα = 0) (hch : 0 ≤ S.ch) (hcα : 0 ≤ S.cα)
    {ti tf : ℝ} (hti : ti ≤ tf) {q : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hq : ∀ t ∈ Icc ti tf, DifferentiableAt ℝ q t)
    (hq' : ∀ t ∈ Icc ti tf, DifferentiableAt ℝ (deriv q) t)
    (heq : ∀ t ∈ Icc ti tf, forcedELFunctional (aeroLagrangian S) (aeroForce S) q t = 0) :
    aeroTotalEnergy S (q tf, deriv q tf) ≤ aeroTotalEnergy S (q ti, deriv q ti) := by
  let E : ℝ → ℝ := fun s ↦ aeroTotalEnergy S (q s, deriv q s)
  have hE_diff (t : ℝ) (ht : t ∈ Icc ti tf) : DifferentiableAt ℝ E t := by
    have h1 := (((hq' t ht).hasDerivAt.inner ℝ
      ((aeroMassCLM S).hasFDerivAt.comp_hasDerivAt t (hq' t ht).hasDerivAt)).const_mul
      (1 / 2 : ℝ)).differentiableAt
    have h2 := ((hasFDerivAt_aeroPotential S (q t)).comp_hasDerivAt t
      (hq t ht).hasDerivAt).differentiableAt
    exact h1.add h2
  have hanti : AntitoneOn E (Icc ti tf) := antitoneOn_of_deriv_nonpos (convex_Icc ti tf)
    (fun t ht ↦ (hE_diff t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hE_diff t (interior_subset ht)).differentiableWithinAt)
    fun t ht ↦ by
      rw [deriv_aeroTotalEnergy_eq S (hq t (interior_subset ht)) (hq' t (interior_subset ht))
        (heq t (interior_subset ht)), hCL, hCM]
      have h1 : 0 ≤ S.ch * (deriv q t 0) ^ 2 := mul_nonneg hch (sq_nonneg _)
      have h2 : 0 ≤ S.cα * (deriv q t 1) ^ 2 := mul_nonneg hcα (sq_nonneg _)
      linarith
  exact hanti ⟨le_rfl, hti⟩ ⟨hti, le_rfl⟩ hti

/-- Hermite velocity-bubble weak-residual characterization of `IsOneStepVariationalStep` on
`AeroelasticSystem`: for `0 < dt`, `IsOneStepVariationalStep` holds iff the coupled 2-DOF
Euler–Lagrange residual along the cubic Hermite curve is orthogonal to `cubicHermiteN2 dt` and
`cubicHermiteN4 dt` on `[0, dt]`. -/
theorem isOneStepVariationalStep_aero_iff (S : AeroelasticSystem) {dt : ℝ} (hdt : 0 < dt)
    (q₀ v₀ q₁ v₁ : EuclideanSpace ℝ (Fin 2)) :
    let qd := panelCubicHermite dt q₀ v₀ q₁ v₁
    let R : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      separableResidual (fun _ ↦ aeroMassCLM S) (aeroGradPotential S) (aeroForce S)
        (qd t) (deriv qd t) (iteratedDeriv 2 qd t)
    IsOneStepVariationalStep (aeroLagrangian S) (aeroForce S) dt q₀ v₀ q₁ v₁ ↔
      (∫ t in (0 : ℝ)..dt, cubicHermiteN2 dt t • R t) = 0 ∧
        (∫ t in (0 : ℝ)..dt, cubicHermiteN4 dt t • R t) = 0 := by
  intro qd R
  have hqd_c1 : ContDiff ℝ 1 qd := (contDiff_panelCubicHermite dt q₀ v₀ q₁ v₁).of_le le_top
  have hqd'_c1 : ContDiff ℝ 1 (deriv qd) :=
    ((contDiff_succ_iff_deriv (n := 1)).1
      ((contDiff_panelCubicHermite dt q₀ v₀ q₁ v₁).of_le (by simp))).2.2
  have hp_c1 : ContDiff ℝ 1
      (fun s ↦ fderiv ℝ (fun v ↦ aeroLagrangian S (qd s, v)) (deriv qd s)) := by
    have heq : (fun s ↦ fderiv ℝ (fun v ↦ aeroLagrangian S (qd s, v)) (deriv qd s)) =
        fun s ↦ innerSL ℝ (aeroMassCLM S (deriv qd s)) := funext fun s ↦ by
      rw [aeroLagrangian_def, fderiv_velocity_separableLagrangian (aeroPotential S)
        (fun _ ↦ aeroMassCLM_symm S)]
    rw [heq]
    exact ((innerSL ℝ).contDiff (n := 1)).comp (((aeroMassCLM S).contDiff (n := 1)).comp hqd'_c1)
  have hfL_c : Continuous (fun t ↦ aeroForce S (qd t, deriv qd t)) :=
    (continuous_aeroForce S).comp (hqd_c1.continuous.prodMk (hqd_c1.continuous_deriv le_rfl))
  have hqd''_eq (t : ℝ) : iteratedDeriv 2 qd t = deriv (deriv qd) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hR_c : Continuous R := by
    have hq''_c : Continuous (iteratedDeriv 2 qd) :=
      (hqd'_c1.continuous_deriv le_rfl).congr fun t ↦ (hqd''_eq t).symm
    exact ((((aeroMassCLM S).continuous.comp hq''_c).add
      ((continuous_aeroGradPotential S).comp hqd_c1.continuous)).sub hfL_c).congr fun t ↦
        (separableResidual_def (fun _ ↦ aeroMassCLM S) (aeroGradPotential S) (aeroForce S)
          (qd t) (deriv qd t) (iteratedDeriv 2 qd t)).symm
  let I₂ := ∫ t in (0 : ℝ)..dt, cubicHermiteN2 dt t • R t
  let I₄ := ∫ t in (0 : ℝ)..dt, cubicHermiteN4 dt t • R t
  have hN2_c : Continuous (cubicHermiteN2 dt) := by
    rw [funext (cubicHermiteN2_def dt)]; fun_prop
  have hN4_c : Continuous (cubicHermiteN4 dt) := by
    rw [funext (cubicHermiteN4_def dt)]; fun_prop
  have hpair (N : ℝ → ℝ) (hN : Continuous N) (δ : EuclideanSpace ℝ (Fin 2)) :
      ∫ t in (0 : ℝ)..dt, ⟪N t • R t, δ⟫_ℝ = ⟪∫ t in (0 : ℝ)..dt, N t • R t, δ⟫_ℝ := by
    have hcom := (innerSL ℝ δ).intervalIntegral_comp_comm
      ((hN.smul hR_c).intervalIntegrable (μ := volume) 0 dt)
    simp only [innerSL_apply_apply] at hcom
    refine (intervalIntegral.integral_congr fun t _ ↦
      real_inner_comm δ (N t • R t)).trans (hcom.trans (real_inner_comm _ _))
  have hvar_id (δv₀ δv₁ : EuclideanSpace ℝ (Fin 2)) :
      deriv (fun ε : ℝ ↦
          oneStepDiscreteAction (aeroLagrangian S) dt q₀ (v₀ + ε • δv₀) q₁ (v₁ + ε • δv₁)) 0 +
        ⟪oneStepVelForceMinus (aeroForce S) dt q₀ v₀ q₁ v₁, δv₀⟫_ℝ +
        ⟪oneStepVelForcePlus (aeroForce S) dt q₀ v₀ q₁ v₁, δv₁⟫_ℝ =
        -⟪I₂, δv₀⟫_ℝ - ⟪I₄, δv₁⟫_ℝ := by
    let δq := panelCubicHermite dt 0 δv₀ 0 δv₁
    have hact_eq : (fun ε : ℝ ↦
          oneStepDiscreteAction (aeroLagrangian S) dt q₀ (v₀ + ε • δv₀) q₁ (v₁ + ε • δv₁)) =
        fun ε : ℝ ↦ autonomousAction (aeroLagrangian S) (fun t ↦ qd t + ε • δq t) 0 dt := by
      ext ε; rw [oneStepDiscreteAction_def, autonomousAction_def]
      have hcurve : panelCubicHermite dt q₀ (v₀ + ε • δv₀) q₁ (v₁ + ε • δv₁) =
          fun t ↦ qd t + ε • δq t := by
        ext t i; dsimp only [qd, δq]; simp [panelCubicHermite_def]; ring
      rw [hcurve]
    have hvw : virtualWork (aeroForce S) qd δq 0 dt =
        ⟪oneStepVelForcePlus (aeroForce S) dt q₀ v₀ q₁ v₁, δv₁⟫_ℝ +
          ⟪oneStepVelForceMinus (aeroForce S) dt q₀ v₀ q₁ v₁, δv₀⟫_ℝ := by
      simpa only [inner_zero_right, zero_add] using
        virtualWork_panelCubicHermite_eq (aeroForce S) q₀ v₀ q₁ v₁ 0 δv₀ 0 δv₁ hfL_c.continuousOn
    have hδq_c1 : ContDiff ℝ 1 δq := (contDiff_panelCubicHermite dt 0 δv₀ 0 δv₁).of_le le_top
    have hibp := lagrangeDAlembert_variation_eq_integral_forcedELFunctional hdt
      (contDiff_aeroLagrangian S) (fun t _ ↦ hqd_c1.contDiffAt) (fun t _ ↦ hp_c1.contDiffAt)
      hfL_c.continuousOn hδq_c1.contDiffOn
      (panelCubicHermite_zero hdt.ne' 0 δv₀ 0 δv₁) (panelCubicHermite_right hdt.ne' 0 δv₀ 0 δv₁)
    have hadd : deriv (fun ε : ℝ ↦ autonomousAction (aeroLagrangian S)
          (fun t ↦ qd t + ε • δq t) 0 dt) 0 +
        ⟪oneStepVelForceMinus (aeroForce S) dt q₀ v₀ q₁ v₁, δv₀⟫_ℝ +
        ⟪oneStepVelForcePlus (aeroForce S) dt q₀ v₀ q₁ v₁, δv₁⟫_ℝ =
        deriv (fun ε : ℝ ↦ autonomousAction (aeroLagrangian S)
          (fun t ↦ qd t + ε • δq t) 0 dt) 0 +
        virtualWork (aeroForce S) qd δq 0 dt := by
      linarith [hvw]
    rw [hact_eq, hadd, hibp]
    have hcongr : (∫ t in (0 : ℝ)..dt, forcedELFunctional (aeroLagrangian S) (aeroForce S) qd t
        (δq t)) = ∫ t in (0 : ℝ)..dt, (-⟪cubicHermiteN2 dt t • R t, δv₀⟫_ℝ +
          -⟪cubicHermiteN4 dt t • R t, δv₁⟫_ℝ) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hneg := DFunLike.congr_fun (neg_forcedELFunctional_separableLagrangian_const_mass
        (aeroForce S) (aeroMassCLM_symm S) (hasFDerivAt_aeroPotential S (qd t))
        (hqd_c1.differentiable one_ne_zero t) (hqd'_c1.differentiable one_ne_zero t)) (δq t)
      rw [neg_apply, innerSL_apply_apply] at hneg
      have hval : forcedELFunctional (aeroLagrangian S) (aeroForce S) qd t (δq t) =
          -⟪R t, δq t⟫_ℝ := by
        rw [aeroLagrangian_def]; dsimp only [R]; rw [hqd''_eq t]; linarith [hneg]
      rw [hval]; dsimp only [δq]; rw [panelCubicHermite_def]
      simp only [smul_zero, zero_add, add_zero, inner_add_right, real_inner_smul_left,
        real_inner_smul_right]; ring
    rw [hcongr, intervalIntegral.integral_add
      (((hN2_c.smul hR_c).inner continuous_const).neg.intervalIntegrable 0 dt)
      (((hN4_c.smul hR_c).inner continuous_const).neg.intervalIntegrable 0 dt),
      intervalIntegral.integral_neg, intervalIntegral.integral_neg, hpair _ hN2_c δv₀,
      hpair _ hN4_c δv₁]; ring
  rw [← oneStepLagrangeDAlembert_iff_isOneStepVariationalStep (contDiff_aeroLagrangian S)]
  simp_rw [hvar_id]
  constructor
  · intro h
    have h2 := h I₂ 0; simp only [inner_zero_right, sub_zero, neg_eq_zero,
      inner_self_eq_zero] at h2
    have h4 := h 0 I₄; simp only [inner_zero_right, neg_zero, zero_sub, neg_eq_zero,
      inner_self_eq_zero] at h4
    exact ⟨h2, h4⟩
  · rintro ⟨h2, h4⟩ δv₀ δv₁
    dsimp only [I₂, I₄]; rw [h2, h4, inner_zero_left, inner_zero_left]; ring

/-- Shifted-Legendre `P_0, P_1` Petrov–Galerkin characterization of `IsOneStepGalerkinStep` on
`AeroelasticSystem`: `IsOneStepGalerkinStep` holds iff the coupled 2-DOF Euler–Lagrange residual
along the cubic Hermite curve is orthogonal to `1` and `(2 * t - dt) / dt` on `[0, dt]`. -/
theorem isOneStepGalerkinStep_aero_iff (S : AeroelasticSystem) (dt : ℝ)
    (q₀ v₀ q₁ v₁ : EuclideanSpace ℝ (Fin 2)) :
    let qd := panelCubicHermite dt q₀ v₀ q₁ v₁
    let R : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      separableResidual (fun _ ↦ aeroMassCLM S) (aeroGradPotential S) (aeroForce S)
        (qd t) (deriv qd t) (iteratedDeriv 2 qd t)
    IsOneStepGalerkinStep
        (separableResidual (fun _ ↦ aeroMassCLM S) (aeroGradPotential S) (aeroForce S))
        dt q₀ v₀ q₁ v₁ ↔
      (∫ t in (0 : ℝ)..dt, R t) = 0 ∧
        (∫ t in (0 : ℝ)..dt, ((2 * t - dt) / dt) • R t) = 0 := Iff.rfl

/-- Componentwise plunge–pitch Petrov–Galerkin characterization of `IsOneStepGalerkinStep` on
`AeroelasticSystem`: `IsOneStepGalerkinStep` holds iff both `0` (plunge) and `1` (pitch) coordinates
of the `P_0` and `P_1` weighted-residual integrals vanish on `[0, dt]`. -/
theorem isOneStepGalerkinStep_aero_components_iff (S : AeroelasticSystem) (dt : ℝ)
    (q₀ v₀ q₁ v₁ : EuclideanSpace ℝ (Fin 2)) :
    let qd := panelCubicHermite dt q₀ v₀ q₁ v₁
    let R : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      separableResidual (fun _ ↦ aeroMassCLM S) (aeroGradPotential S) (aeroForce S)
        (qd t) (deriv qd t) (iteratedDeriv 2 qd t)
    IsOneStepGalerkinStep
        (separableResidual (fun _ ↦ aeroMassCLM S) (aeroGradPotential S) (aeroForce S))
        dt q₀ v₀ q₁ v₁ ↔
      ((∫ t in (0 : ℝ)..dt, R t) 0 = 0 ∧ (∫ t in (0 : ℝ)..dt, R t) 1 = 0) ∧
        ((∫ t in (0 : ℝ)..dt, ((2 * t - dt) / dt) • R t) 0 = 0 ∧
          (∫ t in (0 : ℝ)..dt, ((2 * t - dt) / dt) • R t) 1 = 0) := by
  refine (isOneStepGalerkinStep_aero_iff S dt q₀ v₀ q₁ v₁).trans ?_
  dsimp only
  rw [PiLp.ext_iff, PiLp.ext_iff, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [PiLp.zero_apply]

/-- Concrete instantiation of both `IsOneStepVariationalStep` and `IsOneStepGalerkinStep` on
`EuclideanSpace ℝ (Fin 2)` for `exampleAeroelasticSystem` at the zero equilibrium `(0, 0) ↦ (0, 0)`.
-/
theorem exampleAeroelasticSystem_equilibrium_solves_oneStep (dt : ℝ) :
    let S := exampleAeroelasticSystem
    let q0 : EuclideanSpace ℝ (Fin 2) := 0
    IsOneStepVariationalStep (aeroLagrangian S) (aeroForce S) dt q0 q0 q0 q0 ∧
      IsOneStepGalerkinStep
        (separableResidual (fun _ ↦ aeroMassCLM S) (aeroGradPotential S) (aeroForce S))
        dt q0 q0 q0 q0 := by
  intro S q0
  have hqd : panelCubicHermite dt q0 q0 q0 q0 = fun _ ↦ 0 := by
    ext t; simp [panelCubicHermite_def, q0]
  have hL_c1 := contDiff_aeroLagrangian S
  have hf0 : aeroForce S (0, 0) = 0 := by ext i; fin_cases i <;> simp [aeroEffectiveAoA_def]
  have hg0 : aeroGradPotential S 0 = 0 := by ext i; fin_cases i <;> simp [aeroPitchStiffness_def]
  have hfx : fderiv ℝ (fun x ↦ aeroLagrangian S (x, 0)) 0 = 0 := by
    rw [aeroLagrangian_def, fderiv_position_separableLagrangian 0 (differentiableAt_const _)
      (hasFDerivAt_aeroPotential S 0)]; simp [hg0]
  have hfv : fderiv ℝ (fun v ↦ aeroLagrangian S (0, v)) 0 = 0 := by
    rw [aeroLagrangian_def, fderiv_velocity_separableLagrangian (aeroPotential S)
      (fun _ ↦ aeroMassCLM_symm S) 0 0]; simp
  refine ⟨?_, ?_⟩
  · rw [isOneStepVariationalStep_iff, fderiv_oneStepDiscreteAction_v0 hL_c1,
      fderiv_oneStepDiscreteAction_v1 hL_c1, oneStepVelForceMinus_def, oneStepVelForcePlus_def,
      hqd]
    simp_rw [deriv_const' (0 : EuclideanSpace ℝ (Fin 2)), hfx, hfv, hf0]; simp
  · rw [isOneStepGalerkinStep_iff, hqd]
    simp [deriv_const, separableResidual_def, hg0, hf0]

private theorem integral_poly_zero_one_aero (c : ℕ → ℝ) (m : ℕ) :
    (∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range m, c k * t ^ k) =
      ∑ k ∈ Finset.range m, c k / (k + 1 : ℝ) := by
  rw [intervalIntegral.integral_finsetSum fun _ _ ↦
    Continuous.intervalIntegrable (by fun_prop) 0 1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k), one_pow,
    sub_zero]; ring

/-- **Non-Constant Coupled 2-DOF One-Step Variational and Petrov–Galerkin Witness**:
`coupledAeroelasticSystem` satisfies all strict physical positivity and inertial plunge–pitch
coupling inequalities (`0 < mT`, `0 < mW`, `0 < Iα`, `xα ≠ 0`, `mW * xα * b ≠ 0`, `0 < b`,
`0 < mT * Iα - (mW * xα * b)^2`, `0 < kh`, `0 < kα0`, `0 < kα2`, `0 < ch`, `0 < cα`, `0 < ρ`,
`0 < U`, `0 < CLα`, `0 < CMα`), and the non-constant coupled 2-DOF transition
`q₀ = !₂[-1, 0], v₀ = 0 ↦ q₁ = !₂[0, 1], v₁ = !₂[2, 2]` on `dt = 1` (with both plunge and pitch
coordinates non-constant and non-vanishing continuous pitch residual at `t = 0`) simultaneously
solves **both** `IsOneStepVariationalStep` and `IsOneStepGalerkinStep`. -/
theorem coupledAeroelastic_nonconstant_oneStep_witness :
    let S := coupledAeroelasticSystem
    let q₀ : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
    let v₀ : EuclideanSpace ℝ (Fin 2) := 0
    let q₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let v₁ : EuclideanSpace ℝ (Fin 2) := !₂[2, 2]
    0 < S.mT ∧ 0 < S.mW ∧ 0 < S.Iα ∧ S.xα ≠ 0 ∧ S.mW * S.xα * S.b ≠ 0 ∧ 0 < S.b ∧
      0 < S.mT * S.Iα - (S.mW * S.xα * S.b) ^ 2 ∧
      0 < S.kh ∧ 0 < S.kα0 ∧ 0 < S.kα2 ∧ 0 < S.ch ∧ 0 < S.cα ∧
      0 < S.ρ ∧ 0 < S.U ∧ 0 < S.CLα ∧ 0 < S.CMα ∧
      q₁ ≠ q₀ ∧ q₁ 0 ≠ q₀ 0 ∧ q₁ 1 ≠ q₀ 1 ∧ v₁ 0 ≠ v₀ 0 ∧ v₁ 1 ≠ v₀ 1 ∧
      forcedELFunctional (aeroLagrangian S) (aeroForce S)
        (panelCubicHermite 1 q₀ v₀ q₁ v₁) 0 ≠ 0 ∧
      IsOneStepVariationalStep (aeroLagrangian S) (aeroForce S) 1 q₀ v₀ q₁ v₁ ∧
      IsOneStepGalerkinStep
        (separableResidual (fun _ ↦ aeroMassCLM S) (aeroGradPotential S) (aeroForce S))
        1 q₀ v₀ q₁ v₁ := by
  intro S q₀ v₀ q₁ v₁
  have hqd : panelCubicHermite 1 q₀ v₀ q₁ v₁ = fun t ↦ !₂[t ^ 2 - 1, t ^ 2] := by
    ext t i; fin_cases i <;>
      simp [panelCubicHermite_def, cubicHermiteN1_def, cubicHermiteN2_def,
        cubicHermiteN3_def, cubicHermiteN4_def, q₀, v₀, q₁, v₁] <;> ring
  have hqd_d (t : ℝ) : HasDerivAt (panelCubicHermite 1 q₀ v₀ q₁ v₁) !₂[2 * t, 2 * t] t := by
    rw [hqd]
    exact hasDerivAt_euclid_pair
      (((hasDerivAt_pow 2 t).sub_const 1).congr_deriv (by ring))
      ((hasDerivAt_pow 2 t).congr_deriv (by ring))
  have hqd' : deriv (panelCubicHermite 1 q₀ v₀ q₁ v₁) = fun t ↦ !₂[2 * t, 2 * t] :=
    funext fun t ↦ (hqd_d t).deriv
  have hqd'_d (t : ℝ) :
      HasDerivAt (deriv (panelCubicHermite 1 q₀ v₀ q₁ v₁)) !₂[2, 2] t := by
    rw [hqd']
    exact hasDerivAt_euclid_pair
      (((hasDerivAt_id t).const_mul (2 : ℝ)).congr_deriv (by ring))
      (((hasDerivAt_id t).const_mul (2 : ℝ)).congr_deriv (by ring))
  have hqd''_deriv (t : ℝ) :
      deriv (deriv (panelCubicHermite 1 q₀ v₀ q₁ v₁)) t = !₂[2, 2] := (hqd'_d t).deriv
  have hqd'' : iteratedDeriv 2 (panelCubicHermite 1 q₀ v₀ q₁ v₁) = fun _ ↦ !₂[2, 2] :=
    funext fun t ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one, hqd''_deriv t]
  let p₁ : ℝ → ℝ := fun t ↦ 4 - 64 * t + 180 * t ^ 2 - 280 * t ^ 4 + 168 * t ^ 6
  have hR (t : ℝ) : separableResidual (fun _ ↦ aeroMassCLM S) (aeroGradPotential S) (aeroForce S)
      (panelCubicHermite 1 q₀ v₀ q₁ v₁ t) (deriv (panelCubicHermite 1 q₀ v₀ q₁ v₁) t)
      (iteratedDeriv 2 (panelCubicHermite 1 q₀ v₀ q₁ v₁) t) = !₂[0, p₁ t] := by
    rw [hqd'', hqd', hqd]; ext i; fin_cases i <;>
      simp [separableResidual_def, aeroPitchStiffness_def, aeroEffectiveAoA_def, p₁, S,
        coupledAeroelasticSystem] <;> ring
  have hvec_zero {w : ℝ → ℝ} (hw : Continuous w)
      (hint : ∫ t in (0 : ℝ)..1, w t * p₁ t = 0) :
      (∫ t in (0 : ℝ)..1, w t • (!₂[0, p₁ t] : EuclideanSpace ℝ (Fin 2))) = 0 := by
    let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    have hsmul (t : ℝ) : w t • (!₂[0, p₁ t] : EuclideanSpace ℝ (Fin 2)) =
        ((1 : ℝ →L[ℝ] ℝ).smulRight e₁) (w t * p₁ t) := by
      ext i; fin_cases i <;> simp [e₁]
    have hp₁ : Continuous (fun t ↦ w t * p₁ t) := by dsimp only [p₁]; fun_prop
    have hcomm := ((1 : ℝ →L[ℝ] ℝ).smulRight e₁).intervalIntegral_comp_comm
      (hp₁.intervalIntegrable (μ := volume) 0 1)
    simp_rw [hsmul]
    rw [hcomm, hint, map_zero]
  have hq1_ne : q₁ ≠ q₀ := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    norm_num [q₁, q₀] at h0
  have hEL_ne : forcedELFunctional (aeroLagrangian S) (aeroForce S)
      (panelCubicHermite 1 q₀ v₀ q₁ v₁) 0 ≠ 0 := by
    rw [Ne, forcedELFunctional_aero_eq_zero_iff S (hqd_d 0).differentiableAt
      (hqd'_d 0).differentiableAt, hqd''_deriv 0, hqd', hqd]
    rintro ⟨_, hpitch⟩
    norm_num [aeroPitchStiffness_def, aeroEffectiveAoA_def, S, coupledAeroelasticSystem] at hpitch
  have hvar : IsOneStepVariationalStep (aeroLagrangian S) (aeroForce S) 1 q₀ v₀ q₁ v₁ := by
    refine (isOneStepVariationalStep_aero_iff S zero_lt_one q₀ v₀ q₁ v₁).2 ?_
    dsimp only
    simp_rw [hR]
    constructor
    · refine hvec_zero (by rw [funext (cubicHermiteN2_def 1)]; fun_prop) ?_
      let c : ℕ → ℝ := fun
        | 1 => 4 | 2 => -72 | 3 => 312 | 4 => -424 | 5 => -100 | 6 => 560 | 7 => -112
        | 8 => -336 | 9 => 168 | _ => 0
      have hi : (fun t : ℝ ↦ cubicHermiteN2 1 t * p₁ t) =
          fun t ↦ ∑ k ∈ Finset.range 10, c k * t ^ k := by
        ext t; simp only [cubicHermiteN2_def, div_one, p₁, Finset.sum_range_succ,
          Finset.range_zero, Finset.sum_empty, zero_add, c]; ring
      rw [hi, integral_poly_zero_one_aero]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c]; norm_num
    · refine hvec_zero (by rw [funext (cubicHermiteN4_def 1)]; fun_prop) ?_
      let c : ℕ → ℝ := fun
        | 2 => -4 | 3 => 68 | 4 => -244 | 5 => 180 | 6 => 280 | 7 => -280 | 8 => -168
        | 9 => 168 | _ => 0
      have hi : (fun t : ℝ ↦ cubicHermiteN4 1 t * p₁ t) =
          fun t ↦ ∑ k ∈ Finset.range 10, c k * t ^ k := by
        ext t; simp only [cubicHermiteN4_def, div_one, p₁, Finset.sum_range_succ,
          Finset.range_zero, Finset.sum_empty, zero_add, c]; ring
      rw [hi, integral_poly_zero_one_aero]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c]; norm_num
  have hgal : IsOneStepGalerkinStep
      (separableResidual (fun _ ↦ aeroMassCLM S) (aeroGradPotential S) (aeroForce S))
      1 q₀ v₀ q₁ v₁ := by
    rw [isOneStepGalerkinStep_iff]
    simp_rw [hR]
    constructor
    · rw [intervalIntegral.integral_congr fun t _ ↦
        (one_smul ℝ (!₂[0, p₁ t] : EuclideanSpace ℝ (Fin 2))).symm]
      refine hvec_zero continuous_const ?_
      let c : ℕ → ℝ := fun | 0 => 4 | 1 => -64 | 2 => 180 | 4 => -280 | 6 => 168 | _ => 0
      have hi : (fun t : ℝ ↦ 1 * p₁ t) = fun t ↦ ∑ k ∈ Finset.range 7, c k * t ^ k := by
        ext t; simp only [p₁, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          zero_add, c]; ring
      rw [hi, integral_poly_zero_one_aero]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c]; norm_num
    · refine hvec_zero (by fun_prop) ?_
      let c : ℕ → ℝ := fun
        | 0 => -4 | 1 => 72 | 2 => -308 | 3 => 360 | 4 => 280 | 5 => -560 | 6 => -168
        | 7 => 336 | _ => 0
      have hi : (fun t : ℝ ↦ ((2 * t - 1) / 1) * p₁ t) =
          fun t ↦ ∑ k ∈ Finset.range 8, c k * t ^ k := by
        ext t; simp only [p₁, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          zero_add, c]; ring
      rw [hi, integral_poly_zero_one_aero]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hq1_ne, ?_, ?_, ?_, ?_, hEL_ne, hvar, hgal⟩ <;>
    norm_num [S, coupledAeroelasticSystem, q₀, v₀, q₁, v₁]

end AeroelasticAirfoil

end Papers.arxiv_2201_07327

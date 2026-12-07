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
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Higher-Order Hermite One-Step Variational and Petrov–Galerkin Time Integrators

Formalization of Section 3, Subsection 3.4 ("One-step Methods based on Higher-order
Hermite Polynomials") of Harsh Sharma, Mayuresh Patil, and Craig Woolsey, *Hermite-based,
One-step, Variational and Galerkin Time Integrators for Mechanical Systems* (`arXiv:2201.07327v1`,
`main.tex`, lines 300–330, Eqs. (26)–(30)), under standard Lean
axioms.

## Main declarations

* **Discrete action & endpoint forces**: `higherOrderDiscreteAction`,
  `higherOrderDiscreteAction_two`, `higherOrderForceLeft`, `higherOrderForceRight`,
  `virtualWork_twoPointHermiteInterp_eq`, `hasDerivAt_higherOrderDiscreteAction`.
* **Forced & conservative higher-order variational principles**:
  `IsForcedHigherOrderVariationalStep`, `IsHigherOrderVariationalStep`,
  `higherOrder_one_linear_reduction`, `isForcedHigherOrderVariationalStep_two_iff`,
  `forcedHigherOrderVariationalPrinciple_iff`,
  `forcedHigherOrderLagrangeDAlembert_virtualWork_iff`, `higherOrderVariationalPrinciple_iff`.
* **Higher-order Petrov–Galerkin weighted residuals**: `IsHigherOrderGalerkinStep`,
  `isHigherOrderGalerkinStep_two_iff`.
* **Exact ODE polynomial reproduction & `n ≥ 3` quintic witnesses**:
  `higherOrder_exact_of_ode_solution`,
  `higherOrder_constantForce_parabola_solves_variational_and_galerkin`,
  `quintic_nonconstant_solves_higherOrder_variational_and_galerkin`.
* **Source discrepancy counterexample**: `unsignedTwoPointHermiteInterp`,
  `unsignedTwoPointHermiteInterp_right_deriv_counterexample`.

## Source correspondence

* Subsection 3.4, Eqs. (26)–(30) (`main.tex`, lines 300–329):
  degree-`(2n - 1)` two-point Hermite trajectories, forced and conservative discrete variational
  principles (`1 ≤ j < n`), shifted-Legendre Petrov–Galerkin equations (`0 ≤ j < 2n - 2`), and
  quintic (`n = 3`) / general `n ≥ 2` exactness benchmarks.

## Formalization Notes

* In `arXiv:2201.07327v1`, Subsection 3.4, Eq. (26) (line 304) writes the right-endpoint term with
  unsigned $H_{n,j}(\Delta t - t)$ instead of $(-1)^j H_{n,j}(\Delta t - t)$; at $n = 2$, $j = 1$,
  this gives $\dot{q}_{\mathrm{d}}(\Delta t) = -\dot{q}_1$ rather than Eq. (28) (line 315)'s
  $\dot{q}_1$ (`unsignedTwoPointHermiteInterp_right_deriv_counterexample`).
-/

public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff Interval InnerProductSpace

namespace Papers.arxiv_2201_07327

open NumericalAnalysis

section HigherOrderHermite

section Definitions
variable {E : Type*} [NormedAddCommGroup E]

/-- Order-`n` two-point Hermite one-step discrete action $S_{\mathrm{d}}(\mathbf{c}_0,
\mathbf{c}_1)$. -/
@[expose] noncomputable def higherOrderDiscreteAction [InnerProductSpace ℝ E] (L : E × E → ℝ)
    (n : ℕ) (dt : ℝ) (c₀ c₁ : ℕ → E) : ℝ :=
  autonomousAction L (twoPointHermiteInterp n dt c₀ c₁) 0 dt

theorem higherOrderDiscreteAction_def [InnerProductSpace ℝ E] (L : E × E → ℝ) (n : ℕ) (dt : ℝ)
    (c₀ c₁ : ℕ → E) : higherOrderDiscreteAction L n dt c₀ c₁ = ∫ t in (0 : ℝ)..dt,
      L (twoPointHermiteInterp n dt c₀ c₁ t, deriv (twoPointHermiteInterp n dt c₀ c₁) t) :=
  autonomousAction_def L (twoPointHermiteInterp n dt c₀ c₁) 0 dt

@[simp, grind =] theorem higherOrderDiscreteAction_zero_dt [InnerProductSpace ℝ E]
    (L : E × E → ℝ) (n : ℕ) (c₀ c₁ : ℕ → E) : higherOrderDiscreteAction L n 0 c₀ c₁ = 0 := by
  simp [higherOrderDiscreteAction_def]

@[simp, grind =] theorem higherOrderDiscreteAction_zero_lagrangian [InnerProductSpace ℝ E]
    (n : ℕ) (dt : ℝ) (c₀ c₁ : ℕ → E) :
    higherOrderDiscreteAction (0 : E × E → ℝ) n dt c₀ c₁ = 0 := by
  simp [higherOrderDiscreteAction_def]

/-- At `n = 2` (`dt ≠ 0`), `higherOrderDiscreteAction` reduces to the cubic Hermite
`oneStepDiscreteAction`. -/
theorem higherOrderDiscreteAction_two [InnerProductSpace ℝ E] (L : E × E → ℝ) {dt : ℝ}
    (hdt : dt ≠ 0) (q₀ v₀ q₁ v₁ : E) :
    higherOrderDiscreteAction L 2 dt (fun j ↦ if j = 0 then q₀ else v₀)
        (fun j ↦ if j = 0 then q₁ else v₁) = oneStepDiscreteAction L dt q₀ v₀ q₁ v₁ := by
  rw [higherOrderDiscreteAction_def, oneStepDiscreteAction_def,
    (funext (panelCubicHermite_eq_twoPointHermiteInterp hdt q₀ v₀ q₁ v₁)).symm]

section HigherOrderForces
variable [NormedSpace ℝ E]

/-- Left endpoint higher-order discrete generalized force $\mathbf{f}_{\mathrm{d}, n, j}^-$. -/
@[expose] noncomputable def higherOrderForceLeft (fL : E × E → E) (n j : ℕ) (dt : ℝ)
    (c₀ c₁ : ℕ → E) : E := ∫ t in (0 : ℝ)..dt, hermiteBasisLeft n j dt t •
      fL (twoPointHermiteInterp n dt c₀ c₁ t, deriv (twoPointHermiteInterp n dt c₀ c₁) t)

theorem higherOrderForceLeft_def (fL : E × E → E) (n j : ℕ) (dt : ℝ) (c₀ c₁ : ℕ → E) :
    higherOrderForceLeft fL n j dt c₀ c₁ = ∫ t in (0 : ℝ)..dt, hermiteBasisLeft n j dt t •
      fL (twoPointHermiteInterp n dt c₀ c₁ t, deriv (twoPointHermiteInterp n dt c₀ c₁) t) := rfl

@[simp, grind =] theorem higherOrderForceLeft_zero_dt (fL : E × E → E) (n j : ℕ)
    (c₀ c₁ : ℕ → E) : higherOrderForceLeft fL n j 0 c₀ c₁ = 0 := by simp [higherOrderForceLeft_def]

@[simp, grind =] theorem higherOrderForceLeft_zero_force (n j : ℕ) (dt : ℝ) (c₀ c₁ : ℕ → E) :
    higherOrderForceLeft (0 : E × E → E) n j dt c₀ c₁ = 0 := by simp [higherOrderForceLeft_def]

/-- Right endpoint higher-order discrete generalized force $\mathbf{f}_{\mathrm{d}, n, j}^+$. -/
@[expose] noncomputable def higherOrderForceRight (fL : E × E → E) (n j : ℕ) (dt : ℝ)
    (c₀ c₁ : ℕ → E) : E := ∫ t in (0 : ℝ)..dt, hermiteBasisRight n j dt t •
      fL (twoPointHermiteInterp n dt c₀ c₁ t, deriv (twoPointHermiteInterp n dt c₀ c₁) t)

theorem higherOrderForceRight_def (fL : E × E → E) (n j : ℕ) (dt : ℝ) (c₀ c₁ : ℕ → E) :
    higherOrderForceRight fL n j dt c₀ c₁ = ∫ t in (0 : ℝ)..dt, hermiteBasisRight n j dt t •
      fL (twoPointHermiteInterp n dt c₀ c₁ t, deriv (twoPointHermiteInterp n dt c₀ c₁) t) := rfl

@[simp, grind =] theorem higherOrderForceRight_zero_dt (fL : E × E → E) (n j : ℕ)
    (c₀ c₁ : ℕ → E) : higherOrderForceRight fL n j 0 c₀ c₁ = 0 := by
  simp [higherOrderForceRight_def]

@[simp, grind =] theorem higherOrderForceRight_zero_force (n j : ℕ) (dt : ℝ) (c₀ c₁ : ℕ → E) :
    higherOrderForceRight (0 : E × E → E) n j dt c₀ c₁ = 0 := by simp [higherOrderForceRight_def]
end HigherOrderForces
end Definitions

section HigherOrderTheorems
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Forced higher-order one-step variational equations on interior endpoint jets `1 ≤ j < n`. -/
@[expose] def IsForcedHigherOrderVariationalStep (L : E × E → ℝ) (fL : E × E → E) (n : ℕ)
    (dt : ℝ) (c₀ c₁ : ℕ → E) : Prop := ∀ j, 1 ≤ j → j < n →
      fderiv ℝ (fun w ↦ higherOrderDiscreteAction L n dt (Function.update c₀ j w) c₁) (c₀ j) +
          innerSL ℝ (higherOrderForceLeft fL n j dt c₀ c₁) = 0 ∧
        fderiv ℝ (fun w ↦ higherOrderDiscreteAction L n dt c₀ (Function.update c₁ j w)) (c₁ j) +
          innerSL ℝ (higherOrderForceRight fL n j dt c₀ c₁) = 0

/-- Conservative higher-order one-step variational equations on interior endpoint jets
`1 ≤ j < n`. -/
@[expose] def IsHigherOrderVariationalStep (L : E × E → ℝ) (n : ℕ) (dt : ℝ)
    (c₀ c₁ : ℕ → E) : Prop := ∀ j, 1 ≤ j → j < n →
      fderiv ℝ (fun w ↦ higherOrderDiscreteAction L n dt (Function.update c₀ j w) c₁) (c₀ j) = 0 ∧
        fderiv ℝ (fun w ↦ higherOrderDiscreteAction L n dt c₀ (Function.update c₁ j w)) (c₁ j) = 0

@[simp, grind =] theorem isForcedHigherOrderVariationalStep_iff {L : E × E → ℝ} {fL : E × E → E}
    {n : ℕ} {dt : ℝ} {c₀ c₁ : ℕ → E} : IsForcedHigherOrderVariationalStep L fL n dt c₀ c₁ ↔
      ∀ j, 1 ≤ j → j < n →
        fderiv ℝ (fun w ↦ higherOrderDiscreteAction L n dt (Function.update c₀ j w) c₁) (c₀ j) +
            innerSL ℝ (higherOrderForceLeft fL n j dt c₀ c₁) = 0 ∧
          fderiv ℝ (fun w ↦ higherOrderDiscreteAction L n dt c₀ (Function.update c₁ j w)) (c₁ j) +
            innerSL ℝ (higherOrderForceRight fL n j dt c₀ c₁) = 0 := Iff.rfl

@[simp, grind =] theorem isHigherOrderVariationalStep_iff {L : E × E → ℝ} {n : ℕ} {dt : ℝ}
    {c₀ c₁ : ℕ → E} : IsHigherOrderVariationalStep L n dt c₀ c₁ ↔ ∀ j, 1 ≤ j → j < n →
      fderiv ℝ (fun w ↦ higherOrderDiscreteAction L n dt (Function.update c₀ j w) c₁) (c₀ j) = 0 ∧
        fderiv ℝ (fun w ↦ higherOrderDiscreteAction L n dt c₀ (Function.update c₁ j w)) (c₁ j) =
          0 := Iff.rfl

@[grind =] theorem isForcedHigherOrderVariationalStep_zero_force (L : E × E → ℝ) (n : ℕ)
    (dt : ℝ) (c₀ c₁ : ℕ → E) : IsForcedHigherOrderVariationalStep L 0 n dt c₀ c₁ ↔
      IsHigherOrderVariationalStep L n dt c₀ c₁ := by
  simp [isForcedHigherOrderVariationalStep_iff, isHigherOrderVariationalStep_iff]

/-- Exact one-step virtual work decomposition along a degree-`(2n - 1)` two-point Hermite
variation. -/
theorem virtualWork_twoPointHermiteInterp_eq [CompleteSpace E] (fL : E × E → E) (n : ℕ) {dt : ℝ}
    (c₀ c₁ δc₀ δc₁ : ℕ → E)
    (hfL : ContinuousOn (fun t ↦ fL (twoPointHermiteInterp n dt c₀ c₁ t,
      deriv (twoPointHermiteInterp n dt c₀ c₁) t)) (uIcc 0 dt)) :
    virtualWork fL (twoPointHermiteInterp n dt c₀ c₁)
        (twoPointHermiteInterp n dt δc₀ δc₁) 0 dt =
      ∑ j ∈ Finset.range n,
        (⟪higherOrderForceLeft fL n j dt c₀ c₁, δc₀ j⟫_ℝ +
          ⟪higherOrderForceRight fL n j dt c₀ c₁, δc₁ j⟫_ℝ) := by
  let F : ℝ → E := fun t ↦
    fL (twoPointHermiteInterp n dt c₀ c₁ t, deriv (twoPointHermiteInterp n dt c₀ c₁) t)
  have hpair (N : ℝ → ℝ) (hN : Continuous N) (δ : E) :
      ⟪∫ t in (0 : ℝ)..dt, N t • F t, δ⟫_ℝ = ∫ t in (0 : ℝ)..dt, N t * ⟪F t, δ⟫_ℝ := by
    have hcom := (innerSL ℝ δ).intervalIntegral_comp_comm
      ((hN.continuousOn.smul hfL).intervalIntegrable (μ := volume) :
        IntervalIntegrable (fun t ↦ N t • F t) volume 0 dt)
    simp only [innerSL_apply_apply] at hcom
    refine (real_inner_comm _ _).trans (hcom.symm.trans (intervalIntegral.integral_congr fun _ _ ↦
      by simp [F, real_inner_smul_right, real_inner_comm]))
  have hi' (N : ℝ → ℝ) (hN : Continuous N) (δ : E) :
      IntervalIntegrable (fun t ↦ N t * ⟪F t, δ⟫_ℝ) volume 0 dt :=
    (hN.continuousOn.mul (hfL.inner continuousOn_const)).intervalIntegrable
  have hsum : ∑ j ∈ Finset.range n,
      (⟪higherOrderForceLeft fL n j dt c₀ c₁, δc₀ j⟫_ℝ +
        ⟪higherOrderForceRight fL n j dt c₀ c₁, δc₁ j⟫_ℝ) =
      ∑ j ∈ Finset.range n,
        ∫ t in (0 : ℝ)..dt, (hermiteBasisLeft n j dt t * ⟪F t, δc₀ j⟫_ℝ +
          hermiteBasisRight n j dt t * ⟪F t, δc₁ j⟫_ℝ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcL := (contDiff_hermiteBasisLeft n j dt).continuous
    have hcR := (contDiff_hermiteBasisRight n j dt).continuous
    rw [higherOrderForceLeft_def, higherOrderForceRight_def, hpair _ hcL (δc₀ j),
      hpair _ hcR (δc₁ j), ← intervalIntegral.integral_add (hi' _ hcL (δc₀ j)) (hi' _ hcR (δc₁ j))]
  rw [hsum, ← intervalIntegral.integral_finsetSum (fun j _ ↦
      (hi' _ (contDiff_hermiteBasisLeft n j dt).continuous (δc₀ j)).add
      (hi' _ (contDiff_hermiteBasisRight n j dt).continuous (δc₁ j))), virtualWork_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only [F]; rw [twoPointHermiteInterp_def n dt δc₀ δc₁ t, inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [inner_add_right, real_inner_smul_right]

/-- At `n = 1` (`dt ≠ 0`), `twoPointHermiteInterp 1 dt c₀ c₁` reduces to the linear interpolant
between `c₀ 0` and `c₁ 0`, and `IsForcedHigherOrderVariationalStep` holds vacuously because there
are no interior jet indices `1 ≤ j < 1`. -/
theorem higherOrder_one_linear_reduction {dt : ℝ} (hdt : dt ≠ 0) (c₀ c₁ : ℕ → E) :
    (∀ t : ℝ, twoPointHermiteInterp 1 dt c₀ c₁ t = ((dt - t) / dt) • c₀ 0 + (t / dt) • c₁ 0) ∧
      ∀ (L : E × E → ℝ) (fL : E × E → E), IsForcedHigherOrderVariationalStep L fL 1 dt c₀ c₁ :=
  ⟨twoPointHermiteInterp_one hdt c₀ c₁, fun _ _ j hj1 hj2 ↦ by omega⟩

/-- At `n = 2` (`dt ≠ 0`), `IsForcedHigherOrderVariationalStep` reduces to the cubic Hermite
`IsOneStepVariationalStep`. -/
theorem isForcedHigherOrderVariationalStep_two_iff (L : E × E → ℝ) (fL : E × E → E) {dt : ℝ}
    (hdt : dt ≠ 0) (q₀ v₀ q₁ v₁ : E) :
    IsForcedHigherOrderVariationalStep L fL 2 dt (fun j ↦ if j = 0 then q₀ else v₀)
        (fun j ↦ if j = 0 then q₁ else v₁) ↔ IsOneStepVariationalStep L fL dt q₀ v₀ q₁ v₁ := by
  let c₀ : ℕ → E := fun j ↦ if j = 0 then q₀ else v₀
  let c₁ : ℕ → E := fun j ↦ if j = 0 then q₁ else v₁
  have hqd : twoPointHermiteInterp 2 dt c₀ c₁ = panelCubicHermite dt q₀ v₀ q₁ v₁ :=
    (funext (panelCubicHermite_eq_twoPointHermiteInterp hdt q₀ v₀ q₁ v₁)).symm
  have hfl : higherOrderForceLeft fL 2 1 dt c₀ c₁ = oneStepVelForceMinus fL dt q₀ v₀ q₁ v₁ := by
    rw [higherOrderForceLeft_def, oneStepVelForceMinus_def, hqd]
    exact intervalIntegral.integral_congr fun _ _ ↦ by rw [cubicHermiteN2_eq_hermiteBasisLeft]
  have hfr : higherOrderForceRight fL 2 1 dt c₀ c₁ = oneStepVelForcePlus fL dt q₀ v₀ q₁ v₁ := by
    rw [higherOrderForceRight_def, oneStepVelForcePlus_def, hqd]
    exact intervalIntegral.integral_congr fun _ _ ↦ by rw [cubicHermiteN4_eq_hermiteBasisRight hdt]
  have hf0 : (fun w ↦ higherOrderDiscreteAction L 2 dt (Function.update c₀ 1 w) c₁) =
      fun w ↦ oneStepDiscreteAction L dt q₀ w q₁ v₁ := funext fun w ↦ by
    have hcur : twoPointHermiteInterp 2 dt (Function.update c₀ 1 w) c₁ =
        panelCubicHermite dt q₀ w q₁ v₁ := funext fun t ↦ by
      rw [panelCubicHermite_eq_twoPointHermiteInterp hdt]
      simp [twoPointHermiteInterp_def, Finset.sum_range_succ, c₀, c₁, Function.update]
    rw [higherOrderDiscreteAction_def, oneStepDiscreteAction_def, hcur]
  have hf1 : (fun w ↦ higherOrderDiscreteAction L 2 dt c₀ (Function.update c₁ 1 w)) =
      fun w ↦ oneStepDiscreteAction L dt q₀ v₀ q₁ w := funext fun w ↦ by
    have hcur : twoPointHermiteInterp 2 dt c₀ (Function.update c₁ 1 w) =
        panelCubicHermite dt q₀ v₀ q₁ w := funext fun t ↦ by
      rw [panelCubicHermite_eq_twoPointHermiteInterp hdt]
      simp [twoPointHermiteInterp_def, Finset.sum_range_succ, c₀, c₁, Function.update]
    rw [higherOrderDiscreteAction_def, oneStepDiscreteAction_def, hcur]
  rw [isForcedHigherOrderVariationalStep_iff, isOneStepVariationalStep_iff]
  refine ⟨fun h ↦ ?_, fun h j hj1 hj2 ↦ ?_⟩
  · obtain ⟨ha, hb⟩ := h 1 le_rfl (by omega); rw [hf0, hfl] at ha; rw [hf1, hfr] at hb
    exact ⟨by simpa [c₀] using ha, by simpa [c₁] using hb⟩
  · obtain rfl : j = 1 := by omega
    change fderiv ℝ (fun w ↦ higherOrderDiscreteAction L 2 dt (Function.update c₀ 1 w) c₁) (c₀ 1) +
        innerSL ℝ (higherOrderForceLeft fL 2 1 dt c₀ c₁) = 0 ∧
      fderiv ℝ (fun w ↦ higherOrderDiscreteAction L 2 dt c₀ (Function.update c₁ 1 w)) (c₁ 1) +
        innerSL ℝ (higherOrderForceRight fL 2 1 dt c₀ c₁) = 0
    rw [hf0, hf1, hfl, hfr]; simpa [c₀, c₁] using h

private theorem fderiv_higherOrder_side {L : E × E → ℝ} (hL : ContDiff ℝ 1 L) (right : Bool)
    (n : ℕ) (dt : ℝ) (c₀ c₁ : ℕ → E) (j : ℕ) (hj : j < n) :
    HasFDerivAt
      (fun w ↦ higherOrderDiscreteAction L n dt (if right then c₀ else Function.update c₀ j w)
        (if right then Function.update c₁ j w else c₁))
      (∫ t in (0 : ℝ)..dt,
        (if right then hermiteBasisRight else hermiteBasisLeft) n j dt t •
          fderiv ℝ (fun x ↦ L (x, deriv (twoPointHermiteInterp n dt c₀ c₁) t))
            (twoPointHermiteInterp n dt c₀ c₁ t) +
        deriv ((if right then hermiteBasisRight else hermiteBasisLeft) n j dt) t •
          fderiv ℝ (fun v ↦ L (twoPointHermiteInterp n dt c₀ c₁ t, v))
            (deriv (twoPointHermiteInterp n dt c₀ c₁) t)) ((if right then c₁ else c₀) j) := by
  let qd := twoPointHermiteInterp n dt c₀ c₁
  have hb : ContDiff ℝ 1 ((if right then hermiteBasisRight else hermiteBasisLeft) n j dt) := by
    cases right
    · exact (contDiff_hermiteBasisLeft n j dt).of_le le_top
    · exact (contDiff_hermiteBasisRight n j dt).of_le le_top
  have hres := hasFDerivAt_autonomousAction_along hL dt
    ((contDiff_twoPointHermiteInterp n dt c₀ c₁).of_le le_top) hb ((if right then c₁ else c₀) j)
  have heq : (fun w ↦ higherOrderDiscreteAction L n dt
      (if right then c₀ else Function.update c₀ j w)
      (if right then Function.update c₁ j w else c₁)) =
      fun w ↦ autonomousAction L (fun t ↦ qd t +
        (if right then hermiteBasisRight else hermiteBasisLeft) n j dt t •
          (w - (if right then c₁ else c₀) j)) 0 dt := by
    ext w; dsimp only [higherOrderDiscreteAction]; congr 1; ext t
    cases right <;> simp only [Bool.false_eq_true, ↓reduceIte, twoPointHermiteInterp_def,
      smul_sub, qd] <;> rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single j
        (fun k _ hk ↦ by simp [Function.update_of_ne hk])
        (fun h ↦ absurd (Finset.mem_range.2 hj) h)] <;> simp [Function.update_self]
  rw [← heq] at hres; exact hres

/-- Directional first variation of `higherOrderDiscreteAction` along arbitrary endpoint jet
variations `(δc₀, δc₁)`. -/
theorem hasDerivAt_higherOrderDiscreteAction {L : E × E → ℝ} (hL : ContDiff ℝ 1 L) (n : ℕ)
    (dt : ℝ) (c₀ c₁ δc₀ δc₁ : ℕ → E) :
    HasDerivAt (fun ε : ℝ ↦ higherOrderDiscreteAction L n dt (fun j ↦ c₀ j + ε • δc₀ j)
        (fun j ↦ c₁ j + ε • δc₁ j))
      (∑ j ∈ Finset.range n,
        (fderiv ℝ (fun w ↦ higherOrderDiscreteAction L n dt (Function.update c₀ j w) c₁)
            (c₀ j) (δc₀ j) +
          fderiv ℝ (fun w ↦ higherOrderDiscreteAction L n dt c₀ (Function.update c₁ j w))
            (c₁ j) (δc₁ j))) 0 := by
  let qd := twoPointHermiteInterp n dt c₀ c₁
  let s : Finset (ℕ × Bool) := Finset.range n ×ˢ Finset.univ
  let b (jb : ℕ × Bool) := (if jb.2 then hermiteBasisRight else hermiteBasisLeft) n jb.1 dt
  let δ (jb : ℕ × Bool) : E := if jb.2 then δc₁ jb.1 else δc₀ jb.1
  have hb : ∀ jb ∈ s, ContDiff ℝ 1 (b jb) := fun ⟨j, r⟩ _ ↦ by
    cases r
    · exact (contDiff_hermiteBasisLeft n j dt).of_le le_top
    · exact (contDiff_hermiteBasisRight n j dt).of_le le_top
  have hsum := hasDerivAt_autonomousAction_basis_sum hL dt
    ((contDiff_twoPointHermiteInterp n dt c₀ c₁).of_le le_top) s b hb δ
  have hsum_fn (t : ℝ) : ∑ jb ∈ s, b jb t • δ jb = twoPointHermiteInterp n dt δc₀ δc₁ t := by
    simp only [s, Finset.sum_product, Fintype.sum_bool, b, δ, twoPointHermiteInterp_def, ↓reduceIte]
    exact Finset.sum_congr rfl fun j _ ↦ add_comm (hermiteBasisRight n j dt t • δc₁ j) _
  have hact : (fun ε : ℝ ↦ autonomousAction L (fun t ↦ qd t + ε • ∑ jb ∈ s, b jb t • δ jb) 0 dt) =
      fun ε ↦ higherOrderDiscreteAction L n dt (fun j ↦ c₀ j + ε • δc₀ j)
        (fun j ↦ c₁ j + ε • δc₁ j) := by
    ext ε; dsimp only [higherOrderDiscreteAction]; simp_rw [hsum_fn]; congr 1; ext t
    simp only [qd, twoPointHermiteInterp_def, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [smul_add, smul_smul]; module
  rw [hact] at hsum; refine hsum.congr_deriv ?_
  rw [show s = Finset.range n ×ˢ Finset.univ from rfl, Finset.sum_product]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j < n := Finset.mem_range.1 hj
  rw [Fintype.sum_bool, ← (fderiv_higherOrder_side hL true n dt c₀ c₁ j hjn).fderiv,
    ← (fderiv_higherOrder_side hL false n dt c₀ c₁ j hjn).fderiv]
  simp [δ, add_comm]

private theorem sum_range_eq_sum_Ico_one {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M)
    (h0 : f 0 = 0) : ∑ j ∈ Finset.range n, f j = ∑ j ∈ Finset.Ico 1 n, f j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn, h0, zero_add]

/-- Forced higher-order one-step discrete Lagrange–d'Alembert principle (`↔`): stationarity of the
degree-`(2n - 1)` discrete action plus generalized endpoint forces under fixed-configuration jet
variations (`δc₀ 0 = 0`, `δc₁ 0 = 0`) holds if and only if `IsForcedHigherOrderVariationalStep` is
satisfied. -/
theorem forcedHigherOrderVariationalPrinciple_iff {L : E × E → ℝ} (hL : ContDiff ℝ 1 L)
    (fL : E × E → E) (n : ℕ) (dt : ℝ) (c₀ c₁ : ℕ → E) :
    (∀ δc₀ δc₁ : ℕ → E, δc₀ 0 = 0 → δc₁ 0 = 0 →
      deriv (fun ε : ℝ ↦ higherOrderDiscreteAction L n dt (fun j ↦ c₀ j + ε • δc₀ j)
        (fun j ↦ c₁ j + ε • δc₁ j)) 0 +
      ∑ j ∈ Finset.Ico 1 n,
        (⟪higherOrderForceLeft fL n j dt c₀ c₁, δc₀ j⟫_ℝ +
          ⟪higherOrderForceRight fL n j dt c₀ c₁, δc₁ j⟫_ℝ) = 0) ↔
      IsForcedHigherOrderVariationalStep L fL n dt c₀ c₁ := by
  rw [isForcedHigherOrderVariationalStep_iff]; constructor
  · intro h j hj1 hjn
    have hmem : j ∈ Finset.Ico 1 n := Finset.mem_Ico.2 ⟨hj1, hjn⟩
    have hmem_r : j ∈ Finset.range n := Finset.mem_range.2 hjn
    refine ⟨ContinuousLinearMap.ext fun δ ↦ ?_, ContinuousLinearMap.ext fun δ ↦ ?_⟩
    · have hline := h (fun k ↦ if k = j then δ else 0) 0
        (by simp [show (0 : ℕ) ≠ j by omega]) rfl
      rw [(hasDerivAt_higherOrderDiscreteAction hL n dt c₀ c₁ _ _).deriv,
        Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (fun hk ↦ absurd hmem_r hk),
        Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (fun hk ↦ absurd hmem hk)] at hline
      simpa [add_apply, innerSL_apply_apply] using hline
    · have hline := h 0 (fun k ↦ if k = j then δ else 0)
        rfl (by simp [show (0 : ℕ) ≠ j by omega])
      rw [(hasDerivAt_higherOrderDiscreteAction hL n dt c₀ c₁ _ _).deriv,
        Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (fun hk ↦ absurd hmem_r hk),
        Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (fun hk ↦ absurd hmem hk)] at hline
      simpa [add_apply, innerSL_apply_apply] using hline
  · intro h δc₀ δc₁ h00 h10
    rw [(hasDerivAt_higherOrderDiscreteAction hL n dt c₀ c₁ δc₀ δc₁).deriv,
      sum_range_eq_sum_Ico_one n _ (by simp [h00, h10]), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    obtain ⟨hj1, hjn⟩ := Finset.mem_Ico.1 hj
    obtain ⟨ha, hb⟩ := h j hj1 hjn
    have ha' := DFunLike.congr_fun ha (δc₀ j)
    have hb' := DFunLike.congr_fun hb (δc₁ j)
    simp only [add_apply, innerSL_apply_apply, zero_apply] at ha' hb'
    linarith

/-- Integral virtual-work form of the forced higher-order discrete Lagrange–d'Alembert
principle (`↔`). -/
theorem forcedHigherOrderLagrangeDAlembert_virtualWork_iff [CompleteSpace E] {L : E × E → ℝ}
    (hL : ContDiff ℝ 1 L) (fL : E × E → E) (n : ℕ) {dt : ℝ} (c₀ c₁ : ℕ → E)
    (hfL : ContinuousOn (fun t ↦ fL (twoPointHermiteInterp n dt c₀ c₁ t,
      deriv (twoPointHermiteInterp n dt c₀ c₁) t)) (uIcc 0 dt)) :
    (∀ δc₀ δc₁ : ℕ → E, δc₀ 0 = 0 → δc₁ 0 = 0 →
      deriv (fun ε : ℝ ↦ higherOrderDiscreteAction L n dt (fun j ↦ c₀ j + ε • δc₀ j)
        (fun j ↦ c₁ j + ε • δc₁ j)) 0 +
      virtualWork fL (twoPointHermiteInterp n dt c₀ c₁)
        (twoPointHermiteInterp n dt δc₀ δc₁) 0 dt = 0) ↔
      IsForcedHigherOrderVariationalStep L fL n dt c₀ c₁ := by
  rw [← forcedHigherOrderVariationalPrinciple_iff hL fL n dt c₀ c₁]
  refine forall₄_congr fun δc₀ δc₁ h00 h10 ↦ ?_
  rw [virtualWork_twoPointHermiteInterp_eq fL n c₀ c₁ δc₀ δc₁ hfL,
    sum_range_eq_sum_Ico_one n _ (by simp [h00, h10])]

/-- Conservative higher-order one-step variational principle (`↔`). -/
theorem higherOrderVariationalPrinciple_iff {L : E × E → ℝ} (hL : ContDiff ℝ 1 L) (n : ℕ) (dt : ℝ)
    (c₀ c₁ : ℕ → E) :
    (∀ δc₀ δc₁ : ℕ → E, δc₀ 0 = 0 → δc₁ 0 = 0 →
      HasDerivAt (fun ε : ℝ ↦ higherOrderDiscreteAction L n dt (fun j ↦ c₀ j + ε • δc₀ j)
        (fun j ↦ c₁ j + ε • δc₁ j)) 0 0) ↔ IsHigherOrderVariationalStep L n dt c₀ c₁ := by
  rw [← isForcedHigherOrderVariationalStep_zero_force,
    ← forcedHigherOrderVariationalPrinciple_iff hL 0 n dt c₀ c₁]
  refine forall₄_congr fun δc₀ δc₁ _ _ ↦ ?_
  simp only [higherOrderForceLeft_zero_force, higherOrderForceRight_zero_force, inner_zero_left,
    add_zero, Finset.sum_const_zero]
  exact ⟨fun h ↦ h.deriv, fun h ↦
    let hd := hasDerivAt_higherOrderDiscreteAction hL n dt c₀ c₁ δc₀ δc₁
    hd.congr_deriv (hd.deriv.symm.trans h)⟩
end HigherOrderTheorems

section HigherOrderGalerkin
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Higher-order one-step Petrov–Galerkin weighted-residual equations against shifted Legendre
polynomials `P_0, ..., P_{2n - 3}`. -/
@[expose] def IsHigherOrderGalerkinStep (Meq : E → E → E → E) (n : ℕ) (dt : ℝ)
    (c₀ c₁ : ℕ → E) : Prop := ∀ j < 2 * n - 2,
      (∫ t in (0 : ℝ)..dt, intervalShiftedLegendre j dt t • Meq (twoPointHermiteInterp n dt c₀ c₁ t)
        (deriv (twoPointHermiteInterp n dt c₀ c₁) t)
        (iteratedDeriv 2 (twoPointHermiteInterp n dt c₀ c₁) t)) = 0

@[simp, grind =] theorem isHigherOrderGalerkinStep_iff {Meq : E → E → E → E} {n : ℕ} {dt : ℝ}
    {c₀ c₁ : ℕ → E} : IsHigherOrderGalerkinStep Meq n dt c₀ c₁ ↔ ∀ j < 2 * n - 2,
      (∫ t in (0 : ℝ)..dt, intervalShiftedLegendre j dt t • Meq (twoPointHermiteInterp n dt c₀ c₁ t)
        (deriv (twoPointHermiteInterp n dt c₀ c₁) t)
        (iteratedDeriv 2 (twoPointHermiteInterp n dt c₀ c₁) t)) = 0 := Iff.rfl

/-- At `n = 2` (`dt ≠ 0`), `IsHigherOrderGalerkinStep` reduces to the cubic Hermite
`IsOneStepGalerkinStep`. -/
theorem isHigherOrderGalerkinStep_two_iff (Meq : E → E → E → E) {dt : ℝ} (hdt : dt ≠ 0)
    (q₀ v₀ q₁ v₁ : E) : IsHigherOrderGalerkinStep Meq 2 dt (fun j ↦ if j = 0 then q₀ else v₀)
      (fun j ↦ if j = 0 then q₁ else v₁) ↔ IsOneStepGalerkinStep Meq dt q₀ v₀ q₁ v₁ := by
  have hqd : twoPointHermiteInterp 2 dt (fun j ↦ if j = 0 then q₀ else v₀)
      (fun j ↦ if j = 0 then q₁ else v₁) = panelCubicHermite dt q₀ v₀ q₁ v₁ :=
    (funext (panelCubicHermite_eq_twoPointHermiteInterp hdt q₀ v₀ q₁ v₁)).symm
  rw [isHigherOrderGalerkinStep_iff, isOneStepGalerkinStep_iff, hqd]
  simp only [show 2 * 2 - 2 = 2 from rfl]; constructor
  · intro h; exact ⟨by simpa [intervalShiftedLegendre_zero] using h 0 (by omega),
      by simpa [intervalShiftedLegendre_one hdt] using h 1 (by omega)⟩
  · rintro ⟨h0, h1⟩ j hj; interval_cases j
    · simpa [intervalShiftedLegendre_zero] using h0
    · simpa [intervalShiftedLegendre_one hdt] using h1
end HigherOrderGalerkin

section HigherOrderNonVacuity
private theorem twoPointHermiteInterp_eval_poly {n : ℕ} (hn : 1 ≤ n) {dt : ℝ} (hdt : dt ≠ 0)
    {P : Polynomial ℝ} (hP : P.natDegree ≤ 2 * n - 1) (t : ℝ) :
    twoPointHermiteInterp n dt (fun k ↦ iteratedDeriv k (fun s ↦ P.eval s) 0)
      (fun k ↦ iteratedDeriv k (fun s ↦ P.eval s) dt) t = P.eval t := by
  let p₀ : ℕ → ℝ := fun k ↦ iteratedDeriv k (fun s ↦ P.eval s) 0
  let p₁ : ℕ → ℝ := fun k ↦ iteratedDeriv k (fun s ↦ P.eval s) dt
  let Q : Polynomial ℝ := ∑ j ∈ Finset.range n,
    (Polynomial.C (p₀ j * dt ^ j) *
        (Polynomial.unitHermiteBasis n j).comp (Polynomial.C dt⁻¹ * Polynomial.X) +
      Polynomial.C (p₁ j * dt ^ j) *
        (Polynomial.unitHermiteBasisRight n j).comp (Polynomial.C dt⁻¹ * Polynomial.X))
  have hS := (Polynomial.natDegree_C_mul_le dt⁻¹ Polynomial.X).trans Polynomial.natDegree_X_le
  have hQ_deg : Q.natDegree ≤ 2 * n - 1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
      Polynomial.natDegree_add_le_of_degree_le
        ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_comp_le.trans
          (Nat.mul_le_mul (Polynomial.natDegree_unitHermiteBasis_le hn j) hS |>.trans_eq
            (mul_one _))))
        ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_comp_le.trans
          (Nat.mul_le_mul (Polynomial.natDegree_unitHermiteBasisRight_le hn j) hS |>.trans_eq
            (mul_one _))))
  have hQ_eval : (fun s : ℝ ↦ Q.eval s) = twoPointHermiteInterp n dt p₀ p₁ := by
    ext s
    simp only [Q, twoPointHermiteInterp_def, Polynomial.eval_finsetSum, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hermiteBasisLeft_def, hermiteBasisRight_eq_eval_unitHermiteBasisRight n j hdt,
      div_eq_inv_mul]
    ring
  obtain ⟨R, _, hR_uniq⟩ := existsUnique_twoPointHermitePoly hn hdt p₀ p₁
  have hQR : Q = R := hR_uniq Q ⟨hQ_deg,
    fun k hk ↦ by rw [hQ_eval]; exact iteratedDeriv_twoPointHermiteInterp_zero hdt p₀ p₁ hk,
    fun k hk ↦ by rw [hQ_eval]; exact iteratedDeriv_twoPointHermiteInterp_right hdt p₀ p₁ hk⟩
  have hPR : P = R := hR_uniq P ⟨hP, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  exact (congrFun hQ_eval t).symm.trans (by rw [hQR, ← hPR])

/-- Exact trajectory reproduction for higher-order Hermite integrators: any `C²` solution `q` of
`m • q''(t) = fL (q t, q' t)` that lies in the degree-`(2n - 1)` two-point Hermite space
(`twoPointHermiteInterp n dt c₀ c₁ = q`) simultaneously satisfies both
`IsForcedHigherOrderVariationalStep` and `IsHigherOrderGalerkinStep`. -/
theorem higherOrder_exact_of_ode_solution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (m : ℝ) {dt : ℝ} (hdt : dt ≠ 0) (fL : E × E → E)
    (n : ℕ) (c₀ c₁ : ℕ → E) {q : ℝ → E} (hq_c2 : ContDiff ℝ 2 q)
    (hfL_cont : Continuous fun t ↦ fL (q t, deriv q t))
    (hq_interp : twoPointHermiteInterp n dt c₀ c₁ = q)
    (hq_ode : ∀ t, m • iteratedDeriv 2 q t = fL (q t, deriv q t)) :
    let L : E × E → ℝ := fun qv ↦ (1 / 2 : ℝ) * m * ⟪qv.2, qv.2⟫_ℝ
    let Meq : E → E → E → E := fun x v a ↦ m • a - fL (x, v)
    IsForcedHigherOrderVariationalStep L fL n dt c₀ c₁ ∧
      IsHigherOrderGalerkinStep Meq n dt c₀ c₁ := by
  intro L Meq
  have hL_c1 : ContDiff ℝ 1 L :=
    (contDiff_const.mul (contDiff_snd.inner ℝ contDiff_snd)).of_le le_top
  have hf_x (x v : E) : fderiv ℝ (fun y ↦ L (y, v)) x = 0 :=
    (hasFDerivAt_const (L (x, v)) x).fderiv
  have hf_v (x v : E) : fderiv ℝ (fun w ↦ L (x, w)) v = m • innerSL ℝ v := by
    refine ((((hasFDerivAt_id (𝕜 := ℝ) v).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) v)).const_mul
      ((1 / 2 : ℝ) * m)).congr_fderiv ?_).fderiv
    ext u; simp [real_inner_comm v u]; ring
  have hq' : ContDiff ℝ 1 (deriv q) := ((contDiff_succ_iff_deriv (n := 1)).1 hq_c2).2.2
  have hside_zero (r : Bool) (j : ℕ) (hj1 : 1 ≤ j) (hjn : j < n) (w : E) :
      (fderiv ℝ (fun u ↦ higherOrderDiscreteAction L n dt
          (if r then c₀ else Function.update c₀ j u)
          (if r then Function.update c₁ j u else c₁)) ((if r then c₁ else c₀) j) +
        innerSL ℝ ((if r then higherOrderForceRight else higherOrderForceLeft) fL n j dt c₀ c₁))
          w = 0 := by
    let b := (if r then hermiteBasisRight else hermiteBasisLeft) n j dt
    have hb_c1 : ContDiff ℝ 1 b := by
      cases r
      · exact (contDiff_hermiteBasisLeft n j dt).of_le le_top
      · exact (contDiff_hermiteBasisRight n j dt).of_le le_top
    have hb0 : b 0 = 0 := by
      cases r
      · simpa [b, show (0 : ℕ) ≠ j by omega] using
          iteratedDeriv_hermiteBasisLeft_zero (k := 0) hdt hjn (by omega)
      · simpa [b] using iteratedDeriv_hermiteBasisRight_zero (k := 0) j hdt (by omega)
    have hbdt : b dt = 0 := by
      cases r
      · simpa [b] using iteratedDeriv_hermiteBasisLeft_right (k := 0) j hdt (by omega)
      · simpa [b, show (0 : ℕ) ≠ j by omega] using
          iteratedDeriv_hermiteBasisRight_right (k := 0) hdt hjn (by omega)
    have hfd := (fderiv_higherOrder_side hL_c1 r n dt c₀ c₁ j hjn).fderiv
    have heval := eval_integral_basis_clm hL_c1 dt
      ((contDiff_twoPointHermiteInterp n dt c₀ c₁).of_le le_top) hb_c1 w
    have hforce : ⟪(if r then higherOrderForceRight else higherOrderForceLeft) fL n j dt c₀ c₁,
        w⟫_ℝ = ∫ t in (0 : ℝ)..dt, b t * ⟪fL (q t, deriv q t), w⟫_ℝ := by
      have hf_eq : (if r then higherOrderForceRight else higherOrderForceLeft) fL n j dt c₀ c₁ =
          ∫ t in (0 : ℝ)..dt, b t • fL (q t, deriv q t) := by
        cases r <;> simp [higherOrderForceLeft_def, higherOrderForceRight_def, hq_interp, b]
      rw [hf_eq]
      have hcom := (innerSL ℝ w).intervalIntegral_comp_comm
        ((hb_c1.continuous.smul hfL_cont).intervalIntegrable (μ := volume) 0 dt)
      simp only [innerSL_apply_apply] at hcom
      exact (real_inner_comm _ _).trans (hcom.symm.trans (intervalIntegral.integral_congr
        fun _ _ ↦ by simp [real_inner_smul_right, real_inner_comm]))
    have hd_ibp (t : ℝ) (_ : t ∈ uIcc (0 : ℝ) dt) :
        HasDerivAt (fun s ↦ b s * ⟪m • deriv q s, w⟫_ℝ)
          (deriv b t * ⟪m • deriv q t, w⟫_ℝ + b t * ⟪fL (q t, deriv q t), w⟫_ℝ) t := by
      have hdv : HasDerivAt (fun s ↦ ⟪m • deriv q s, w⟫_ℝ) ⟪fL (q t, deriv q t), w⟫_ℝ t :=
        ((((hq'.differentiable one_ne_zero t).hasDerivAt).const_smul m).inner ℝ
          (hasDerivAt_const t w)).congr_deriv
          (by simp only [Pi.smul_apply, inner_zero_right, zero_add]
              rw [← hq_ode t, iteratedDeriv_succ, iteratedDeriv_one])
      exact ((hb_c1.differentiable one_ne_zero t).hasDerivAt.fun_mul hdv).congr_deriv (by ring)
    have hi1 : IntervalIntegrable (fun s ↦ deriv b s * ⟪m • deriv q s, w⟫_ℝ) volume 0 dt :=
      ((hb_c1.continuous_deriv le_rfl).mul
        ((continuous_const.smul hq'.continuous).inner continuous_const)).intervalIntegrable 0 dt
    have hi2 : IntervalIntegrable (fun s ↦ b s * ⟪fL (q s, deriv q s), w⟫_ℝ) volume 0 dt :=
      (hb_c1.continuous.mul (hfL_cont.inner continuous_const)).intervalIntegrable 0 dt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_ibp (hi1.add hi2)
    simp only [hbdt, hb0, zero_mul, sub_self, intervalIntegral.integral_add hi1 hi2] at hftc
    simp only [add_apply, innerSL_apply_apply, hfd, hforce]
    change (∫ t in (0 : ℝ)..dt, b t • fderiv ℝ (fun x ↦ L (x, deriv (twoPointHermiteInterp n dt
        c₀ c₁) t)) (twoPointHermiteInterp n dt c₀ c₁ t) + deriv b t • fderiv ℝ
        (fun v ↦ L (twoPointHermiteInterp n dt c₀ c₁ t, v))
        (deriv (twoPointHermiteInterp n dt c₀ c₁) t)) w + _ = 0
    rw [heval]
    have hint_eq : (∫ t in (0 : ℝ)..dt, b t * fderiv ℝ (fun x ↦ L (x, deriv (twoPointHermiteInterp
          n dt c₀ c₁) t)) (twoPointHermiteInterp n dt c₀ c₁ t) w + deriv b t * fderiv ℝ
          (fun v ↦ L (twoPointHermiteInterp n dt c₀ c₁ t, v))
          (deriv (twoPointHermiteInterp n dt c₀ c₁) t) w) =
        ∫ t in (0 : ℝ)..dt, deriv b t * ⟪m • deriv q t, w⟫_ℝ :=
      intervalIntegral.integral_congr fun t _ ↦ by
        simp [hq_interp, hf_x, hf_v, real_inner_smul_left]
    rw [hint_eq, hftc]
  refine ⟨fun j hj1 hjn ↦ ⟨ContinuousLinearMap.ext fun w ↦
      (by simpa using hside_zero false j hj1 hjn w),
    ContinuousLinearMap.ext fun w ↦ (by simpa using hside_zero true j hj1 hjn w)⟩, ?_⟩
  rw [isHigherOrderGalerkinStep_iff, hq_interp]
  intro j _
  have hzero (t : ℝ) : Meq (q t) (deriv q t) (iteratedDeriv 2 q t) = 0 := by
    dsimp only [Meq]; rw [hq_ode t, sub_self]
  simp [hzero]

/-- Higher-order (`2 ≤ n`, including quintic `n = 3` and arbitrary `n ≥ 3`) exactness benchmark:
parabolic motion under constant force `F` (`m ≠ 0`, `dt ≠ 0`) simultaneously satisfies both
`IsForcedHigherOrderVariationalStep` and `IsHigherOrderGalerkinStep`. -/
theorem higherOrder_constantForce_parabola_solves_variational_and_galerkin {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ} (hn : 2 ≤ n)
    {m dt : ℝ} (hm : m ≠ 0) (hdt : dt ≠ 0) (q₀ v₀ F : E) :
    let L : E × E → ℝ := fun qv ↦ (1 / 2 : ℝ) * m * ⟪qv.2, qv.2⟫_ℝ
    let fL : E × E → E := fun _ ↦ F; let Meq : E → E → E → E := fun _ _ q'' ↦ m • q'' - F
    let a : E := (1 / m) • F; let c₀ : ℕ → E := fun | 0 => q₀ | 1 => v₀ | 2 => a | _ => 0
    let c₁ : ℕ → E := fun
      | 0 => q₀ + dt • v₀ + (dt ^ 2 / 2) • a | 1 => v₀ + dt • a | 2 => a | _ => 0
    (∀ t, twoPointHermiteInterp n dt c₀ c₁ t = q₀ + t • v₀ + (t ^ 2 / 2) • a) ∧
      IsForcedHigherOrderVariationalStep L fL n dt c₀ c₁ ∧
      IsHigherOrderGalerkinStep Meq n dt c₀ c₁ := by
  intro L fL Meq a c₀ c₁
  have hn1 : 1 ≤ n := by omega
  have hdeg_le (d : ℕ) (hd : d ≤ 2) : d ≤ 2 * n - 1 := by omega
  let P₀ : Polynomial ℝ := 1; let P₁ : Polynomial ℝ := Polynomial.X
  let P₂ : Polynomial ℝ := Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2
  have hP₀ (t : ℝ) := twoPointHermiteInterp_eval_poly hn1 hdt
    (show P₀.natDegree ≤ 2 * n - 1 by simp [P₀]) t
  have hP₁ (t : ℝ) := twoPointHermiteInterp_eval_poly hn1 hdt
    (show P₁.natDegree ≤ 2 * n - 1 by simpa [P₁] using hdeg_le 1 (by omega)) t
  have hP₂ (t : ℝ) := twoPointHermiteInterp_eval_poly hn1 hdt
    (show P₂.natDegree ≤ 2 * n - 1 from
      (Polynomial.natDegree_C_mul_X_pow_le _ 2).trans (hdeg_le 2 le_rfl)) t
  have hd_lin : deriv (fun s : ℝ ↦ s) = fun _ : ℝ ↦ (1 : ℝ) := deriv_id''
  have hj₀ (c : ℝ) (k : ℕ) : iteratedDeriv k (fun s : ℝ ↦ P₀.eval s) c =
      if k = 0 then 1 else 0 := by
    cases k with | zero => simp [P₀] | succ k => simp [P₀, iteratedDeriv_succ']
  have hj₁ (c : ℝ) (k : ℕ) : iteratedDeriv k (fun s : ℝ ↦ P₁.eval s) c =
      if k = 0 then c else if k = 1 then 1 else 0 := by
    have hfn : (fun s : ℝ ↦ P₁.eval s) = fun s ↦ s := funext fun _ ↦ by simp [P₁]
    match k with
    | 0 => simp [hfn] | 1 => simp [hfn]
    | k + 2 => rw [hfn, iteratedDeriv_succ', hd_lin, iteratedDeriv_succ']; simp
  have hj₂ (c : ℝ) (k : ℕ) : iteratedDeriv k (fun s : ℝ ↦ P₂.eval s) c =
      if k = 0 then c ^ 2 / 2 else if k = 1 then c else if k = 2 then 1 else 0 := by
    have hfn : (fun s : ℝ ↦ P₂.eval s) = fun s : ℝ ↦ s ^ 2 / 2 := by ext s; simp [P₂]; ring
    have hd1 : deriv (fun s : ℝ ↦ s ^ 2 / 2) = fun s : ℝ ↦ s := by
      ext s; exact (((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)).deriv
    match k with
    | 0 => simp [hfn] | 1 => rw [iteratedDeriv_one, hfn, hd1]; simp
    | 2 => rw [iteratedDeriv_succ', hfn, hd1, iteratedDeriv_one, hd_lin]; simp
    | k + 3 =>
      rw [iteratedDeriv_succ', hfn, hd1, iteratedDeriv_succ', hd_lin, iteratedDeriv_succ']; simp
  have hqd (t : ℝ) : twoPointHermiteInterp n dt c₀ c₁ t = q₀ + t • v₀ + (t ^ 2 / 2) • a := by
    have hc₀ (j : ℕ) : c₀ j = (iteratedDeriv j (fun s ↦ P₀.eval s) 0) • q₀ +
        (iteratedDeriv j (fun s ↦ P₁.eval s) 0) • v₀ +
        (iteratedDeriv j (fun s ↦ P₂.eval s) 0) • a := by
      rw [hj₀, hj₁, hj₂]
      match j with | 0 => simp [c₀] | 1 => simp [c₀] | 2 => simp [c₀] | j + 3 => simp [c₀]
    have hc₁ (j : ℕ) : c₁ j = (iteratedDeriv j (fun s ↦ P₀.eval s) dt) • q₀ +
        (iteratedDeriv j (fun s ↦ P₁.eval s) dt) • v₀ +
        (iteratedDeriv j (fun s ↦ P₂.eval s) dt) • a := by
      rw [hj₀, hj₁, hj₂]
      match j with | 0 => simp [c₁] | 1 => simp [c₁] | 2 => simp [c₁] | j + 3 => simp [c₁]
    have hlin : twoPointHermiteInterp n dt c₀ c₁ t =
        (twoPointHermiteInterp n dt (fun k ↦ iteratedDeriv k (fun s ↦ P₀.eval s) 0)
          (fun k ↦ iteratedDeriv k (fun s ↦ P₀.eval s) dt) t) • q₀ +
        (twoPointHermiteInterp n dt (fun k ↦ iteratedDeriv k (fun s ↦ P₁.eval s) 0)
          (fun k ↦ iteratedDeriv k (fun s ↦ P₁.eval s) dt) t) • v₀ +
        (twoPointHermiteInterp n dt (fun k ↦ iteratedDeriv k (fun s ↦ P₂.eval s) 0)
          (fun k ↦ iteratedDeriv k (fun s ↦ P₂.eval s) dt) t) • a := by
      simp only [twoPointHermiteInterp_def, Finset.sum_smul]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hc₀ j, hc₁ j]; simp only [smul_add, smul_smul]; module
    rw [hlin, hP₀ t, hP₁ t, hP₂ t]
    have hp2 : P₂.eval t = t ^ 2 / 2 := by simp [P₂]; ring
    simp [P₀, P₁, hp2]
  let q : ℝ → E := fun t ↦ q₀ + t • v₀ + (t ^ 2 / 2) • a
  have hq' (t : ℝ) : deriv q t = v₀ + t • a := by
    have hlin : HasDerivAt (fun s : ℝ ↦ q₀ + s • v₀) v₀ t := by
      simpa using ((hasDerivAt_id' t).smul_const v₀).const_add q₀
    exact (hlin.add ((((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)).smul_const a)).deriv
  have hq'' (t : ℝ) : iteratedDeriv 2 q t = a := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hq']
    simpa using (((hasDerivAt_id' t).smul_const a).const_add v₀).deriv
  have hq_c2 : ContDiff ℝ 2 q :=
    ((contDiff_const.add (contDiff_id.smul contDiff_const)).add
      (((contDiff_id.pow 2).div_const 2).smul contDiff_const))
  refine ⟨hqd, higherOrder_exact_of_ode_solution m hdt fL n c₀ c₁ hq_c2 continuous_const
    (funext hqd) fun t ↦ ?_⟩
  rw [hq'' t]; dsimp only [a, fL]; rw [smul_smul, mul_one_div_cancel hm, one_smul]

/-- Concrete `n = 3` (quintic Hermite) non-constant degree-`5` trajectory witness on
`EuclideanSpace ℝ (Fin 2)`: for `dt ≠ 0`, the smooth autonomous 2-DOF system `q'' = (0, q₀³)` has
exact quintic trajectory `q(t) = (t, t⁵ / 20)` with non-constant position (`c₁ 0 ≠ c₀ 0`) and
non-constant acceleration (`c₁ 2 ≠ c₀ 2`), simultaneously satisfying both
`IsForcedHigherOrderVariationalStep` and `IsHigherOrderGalerkinStep` at `n = 3`. -/
theorem quintic_nonconstant_solves_higherOrder_variational_and_galerkin {dt : ℝ} (hdt : dt ≠ 0) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let L : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun qv ↦ (1 / 2 : ℝ) * ⟪qv.2, qv.2⟫_ℝ
    let fL : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun qv ↦ ((qv.1 0) ^ 3) • e₁
    let Meq : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) := fun x v a ↦ a - fL (x, v)
    let c₀ : ℕ → EuclideanSpace ℝ (Fin 2) := fun | 1 => e₀ | _ => 0
    let c₁ : ℕ → EuclideanSpace ℝ (Fin 2) := fun
      | 0 => dt • e₀ + (dt ^ 5 / 20) • e₁ | 1 => e₀ + (dt ^ 4 / 4) • e₁
      | 2 => (dt ^ 3) • e₁ | _ => 0
    c₁ 0 ≠ c₀ 0 ∧ c₁ 2 ≠ c₀ 2 ∧
      (∀ t, twoPointHermiteInterp 3 dt c₀ c₁ t = t • e₀ + (t ^ 5 / 20) • e₁) ∧
      IsForcedHigherOrderVariationalStep L fL 3 dt c₀ c₁ ∧
      IsHigherOrderGalerkinStep Meq 3 dt c₀ c₁ := by
  intro e₀ e₁ L fL Meq c₀ c₁
  have hc10_ne : c₁ 0 ≠ c₀ 0 := fun h ↦ hdt (by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simpa [c₁, c₀, e₀, e₁] using h0)
  have hc12_ne : c₁ 2 ≠ c₀ 2 := fun h ↦ hdt (by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simpa [c₁, c₀, e₁] using h1)
  let P₁ : Polynomial ℝ := Polynomial.X
  let P₅ : Polynomial ℝ := Polynomial.C (1 / 20 : ℝ) * Polynomial.X ^ 5
  have hP₁ (t : ℝ) := twoPointHermiteInterp_eval_poly (n := 3) (by omega) hdt
    (show P₁.natDegree ≤ 2 * 3 - 1 by simp [P₁]) t
  have hP₅ (t : ℝ) := twoPointHermiteInterp_eval_poly (n := 3) (by omega) hdt
    (show P₅.natDegree ≤ 2 * 3 - 1 from (Polynomial.natDegree_C_mul_X_pow_le _ 5).trans (by omega))
    t
  have hd_lin : deriv (fun s : ℝ ↦ s) = fun _ : ℝ ↦ (1 : ℝ) := deriv_id''
  have hd5_1 : deriv (fun s : ℝ ↦ s ^ 5 / 20) = fun s : ℝ ↦ s ^ 4 / 4 := by
    ext s; exact (((hasDerivAt_pow 5 s).div_const 20).congr_deriv (by ring)).deriv
  have hd5_2 : deriv (fun s : ℝ ↦ s ^ 4 / 4) = fun s : ℝ ↦ s ^ 3 := by
    ext s; exact (((hasDerivAt_pow 4 s).div_const 4).congr_deriv (by ring)).deriv
  have hfn5 : (fun s : ℝ ↦ P₅.eval s) = fun s : ℝ ↦ s ^ 5 / 20 := by ext s; simp [P₅]; ring
  have hj₁ (c : ℝ) (k : ℕ) (hk : k < 3) : iteratedDeriv k (fun s : ℝ ↦ P₁.eval s) c =
      if k = 0 then c else if k = 1 then 1 else 0 := by
    have hfn : (fun s : ℝ ↦ P₁.eval s) = fun s ↦ s := funext fun _ ↦ by simp [P₁]
    interval_cases k
    · simp [hfn]
    · simp [hfn]
    · rw [hfn, iteratedDeriv_succ', hd_lin, iteratedDeriv_one, deriv_const]; simp
  have hj₅ (c : ℝ) (k : ℕ) (hk : k < 3) : iteratedDeriv k (fun s : ℝ ↦ P₅.eval s) c =
      if k = 0 then c ^ 5 / 20 else if k = 1 then c ^ 4 / 4 else c ^ 3 := by
    interval_cases k
    · simp [hfn5]
    · rw [iteratedDeriv_one, hfn5, hd5_1]; simp
    · rw [iteratedDeriv_succ', hfn5, hd5_1, iteratedDeriv_one, hd5_2]; simp
  have hqd (t : ℝ) : twoPointHermiteInterp 3 dt c₀ c₁ t = t • e₀ + (t ^ 5 / 20) • e₁ := by
    have hlin : twoPointHermiteInterp 3 dt c₀ c₁ t =
        (twoPointHermiteInterp 3 dt (fun k ↦ iteratedDeriv k (fun s ↦ P₁.eval s) 0)
          (fun k ↦ iteratedDeriv k (fun s ↦ P₁.eval s) dt) t) • e₀ +
        (twoPointHermiteInterp 3 dt (fun k ↦ iteratedDeriv k (fun s ↦ P₅.eval s) 0)
          (fun k ↦ iteratedDeriv k (fun s ↦ P₅.eval s) dt) t) • e₁ := by
      simp only [twoPointHermiteInterp_def, Finset.sum_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hlt : j < 3 := Finset.mem_range.1 hj
      rw [hj₁ 0 j hlt, hj₁ dt j hlt, hj₅ 0 j hlt, hj₅ dt j hlt]
      interval_cases j
      · simp [c₀, c₁, smul_add, smul_smul]
      · simp [c₀, c₁, smul_add, smul_smul]; module
      · simp [c₀, c₁, smul_smul]
    rw [hlin, hP₁ t, hP₅ t, congrFun hfn5 t]; simp [P₁]
  let q : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • e₀ + (t ^ 5 / 20) • e₁
  have hq' (t : ℝ) : deriv q t = e₀ + (t ^ 4 / 4) • e₁ := by
    have hd0 : HasDerivAt (fun s : ℝ ↦ s • e₀) e₀ t := by
      simpa using (hasDerivAt_id' t).smul_const e₀
    have hd1 : HasDerivAt (fun s : ℝ ↦ (s ^ 5 / 20) • e₁) ((t ^ 4 / 4) • e₁) t :=
      (((hasDerivAt_pow 5 t).div_const 20).congr_deriv (by ring)).smul_const e₁
    exact (hd0.add hd1).deriv
  have hq'' (t : ℝ) : iteratedDeriv 2 q t = (t ^ 3) • e₁ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hq']
    have hd1 : HasDerivAt (fun s : ℝ ↦ (s ^ 4 / 4) • e₁) ((t ^ 3) • e₁) t :=
      (((hasDerivAt_pow 4 t).div_const 4).congr_deriv (by ring)).smul_const e₁
    simpa using (hd1.const_add e₀).deriv
  have hq_c2 : ContDiff ℝ 2 q :=
    (contDiff_id.smul contDiff_const).add (((contDiff_id.pow 5).div_const 20).smul contDiff_const)
  have hfL_cont : Continuous fun t ↦ fL (q t, deriv q t) := by
    have hq0_cont : Continuous fun t : ℝ ↦ (q t 0) ^ 3 := by
      have heq : (fun t : ℝ ↦ (q t 0) ^ 3) = fun t ↦ t ^ 3 := by
        ext t; simp [q, e₀, e₁]
      rw [heq]; fun_prop
    exact hq0_cont.smul continuous_const
  have hsol := higherOrder_exact_of_ode_solution 1 hdt fL 3 c₀ c₁ hq_c2 hfL_cont (funext hqd)
    fun t ↦ by rw [one_smul, hq'' t]; dsimp only [fL]; simp [q, e₀, e₁]
  simp only [mul_one, one_smul] at hsol
  exact ⟨hc10_ne, hc12_ne, hqd, hsol.1, hsol.2⟩
end HigherOrderNonVacuity

section UnsignedCounterexample
/-- Un-signed sum of left and reflected two-point Hermite basis polynomials without the
`(-1)^j` parity factor on the right-endpoint jet terms. -/
@[expose] noncomputable def unsignedTwoPointHermiteInterp {E : Type*} [AddCommMonoid E]
    [Module ℝ E] (n : ℕ) (dt : ℝ) (c₀ c₁ : ℕ → E) (t : ℝ) : E :=
  ∑ j ∈ Finset.range n, (hermiteBasisLeft n j dt t • c₀ j +
    hermiteBasisLeft n j dt (dt - t) • c₁ j)

theorem unsignedTwoPointHermiteInterp_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (dt : ℝ) (c₀ c₁ : ℕ → E) (t : ℝ) : unsignedTwoPointHermiteInterp n dt c₀ c₁ t =
      ∑ j ∈ Finset.range n, (hermiteBasisLeft n j dt t • c₀ j +
        hermiteBasisLeft n j dt (dt - t) • c₁ j) := rfl

/-- Right-endpoint derivative discrepancy at `n = 2`: for `dt ≠ 0`, omitting `(-1)^j` yields
right-endpoint first derivative `-1 ≠ c₁ 1`, whereas `twoPointHermiteInterp` yields `1 = c₁ 1`. -/
theorem unsignedTwoPointHermiteInterp_right_deriv_counterexample {dt : ℝ} (hdt : dt ≠ 0) :
    let c₀ : ℕ → ℝ := 0; let c₁ : ℕ → ℝ := fun j ↦ if j = 1 then 1 else 0
    deriv (unsignedTwoPointHermiteInterp 2 dt c₀ c₁) dt = -1 ∧
      deriv (unsignedTwoPointHermiteInterp 2 dt c₀ c₁) dt ≠ c₁ 1 ∧
      deriv (twoPointHermiteInterp 2 dt c₀ c₁) dt = c₁ 1 := by
  intro c₀ c₁
  have huns : unsignedTwoPointHermiteInterp 2 dt c₀ c₁ =
      fun t ↦ hermiteBasisLeft 2 1 dt (dt - t) := by
    ext t; simp [unsignedTwoPointHermiteInterp_def, c₀, c₁]
  have hsgn : deriv (twoPointHermiteInterp 2 dt c₀ c₁) dt = c₁ 1 := by
    simpa [iteratedDeriv_one] using
      iteratedDeriv_twoPointHermiteInterp_right (n := 2) (k := 1) hdt c₀ c₁ (by omega)
  rw [huns, (deriv_hermiteBasisRight_vs_reflected_left_two_one hdt).2.1]
  exact ⟨rfl, by simp [c₁]; norm_num, hsgn⟩
end UnsignedCounterexample

end HigherOrderHermite

end Papers.arxiv_2201_07327

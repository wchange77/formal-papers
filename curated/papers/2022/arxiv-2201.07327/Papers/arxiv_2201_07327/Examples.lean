module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Harsh Sharma, Mayuresh Patil, and Craig Woolsey,
"Hermite-based, One-step, Variational and Galerkin Time Integrators for Mechanical Systems",
arXiv:2201.07327 (v1), https://arxiv.org/abs/2201.07327. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2201_07327.OneStepMethods

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Double-Well Potential, Convergence Order Analysis, and Dissipative Duffing Dynamics

Formalization of Subsections 5.1–5.2 of Harsh Sharma, Mayuresh Patil, and Craig
Woolsey, *Hermite-based, One-step, Variational and Galerkin Time Integrators for Mechanical
Systems* (`arXiv:2201.07327v1`, `main.tex`, lines 441–631), under
standard Lean axioms. Subsection 5.3 (coupled 2-DOF nonlinear aeroelastic airfoil) is formalized in
`Papers.arxiv_2201_07327.Aeroelastic`.

## Main declarations

* **5.1 Double-well potential, 3-point quadratic variational integrator & order analysis**:
  `doubleWellPotential`, `doubleWellLagrangian`, `doubleWellResidual`, `doubleWellEnergy`,
  `forcedELFunctional_doubleWell_eq_zero_iff`, `deriv_doubleWellEnergy_eq_zero`,
  `doubleWellEnergy_conserved`, `deriv_doubleWellPotential_eq_zero_iff`,
  `doubleWellPotential_ge_neg_one_eighth`, `doubleWell_well_trapped_of_neg_energy`,
  `doubleWell_paper_initial_conditions_well_trapped`, `quadraticPanelInterp`,
  `quadraticStageDiscreteLagrangian`, `doubleWell_equilibrium_solves_all_three_integrators`,
  `oneStepVariational_order_two_local_error`, `oneStepGalerkin_order_four_local_error`,
  `quadraticStage_harmonic_step_order_four_and_velocity_order_two`,
  `quadraticStage_harmonic_energy_error_order_two`,
  `oneStepVariational_modifiedEnergy_order_two`, `oneStepGalerkin_modifiedEnergy_order_four`,
  `oneStepVariational_allTime_energy_bound`, `oneStepGalerkin_allTime_energy_bound`.
* **5.2 Dissipative Duffing oscillator**:
  `duffingPotential`, `duffingLagrangian`, `duffingForce`, `duffingResidual`, `duffingEnergy`,
  `forcedELFunctional_duffing_eq_zero_iff`, `deriv_duffingEnergy_eq`,
  `duffingEnergy_sub_eq_neg_mul_integral`, `duffingEnergy_decay_le`,
  `duffingLagrangian_doubleWell_eq`, `duffingPotential_prose_vs_caption_equilibria`,
  `oneStepVelForceMinus_duffingForce`, `oneStepVelForcePlus_duffingForce`,
  `duffing_variational_and_galerkin_instantiation`.

## Source correspondence

* Subsection 5.1 (lines 446–547): Eqs. (37)–(38) (lines 450, 454), 3-point quadratic stage
  variational integrator (lines 510–514), and analytical 2nd-order vs 4th-order trajectory and
  energy convergence analysis (Figure 5).
* Subsection 5.2 (lines 550–630): Eqs. (39)–(40) (lines 554, 558), energy dissipation, prose vs
  caption parameters (lines 561, 596, 629; Figures 6–7), and closed-form discrete damping forces.

## Formalization Notes

* In `arXiv:2201.07327v1`, Subsection 5.2 prose (line 561) writes $(\alpha, \beta) = (1, 0.5)$
  while the captions of Figures 6 and 7 (lines 596, 629) write $(\alpha, \beta) = (-1, 2)$, which
  matches Eq. (37) (line 450)'s double-well potential (`duffingLagrangian_doubleWell_eq`,
  `duffingPotential_prose_vs_caption_equilibria`).
-/

public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff Interval InnerProductSpace Topology

namespace Papers.arxiv_2201_07327

open NumericalAnalysis VariationalIntegrator

/-! ### 1. Particle in a Double-Well Potential and Convergence Order Analysis (Subsection 5.1) -/

section DoubleWellAndOrder

/-- Quartic double-well potential $U(q) = \frac{1}{2}(q^4 - q^2)$. -/
@[expose] noncomputable def doubleWellPotential (q : ℝ) : ℝ := (1 / 2 : ℝ) * (q ^ 4 - q ^ 2)
theorem doubleWellPotential_def (q : ℝ) :
    doubleWellPotential q = (1 / 2 : ℝ) * (q ^ 4 - q ^ 2) := rfl
@[simp, grind =] theorem doubleWellPotential_zero : doubleWellPotential 0 = 0 := by
  simp [doubleWellPotential_def]

/-- Double-well Lagrangian $L(q, \dot{q}) = \frac{1}{2} m \dot{q}^2 - U(q)$. -/
@[expose] noncomputable def doubleWellLagrangian (m : ℝ) (qv : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * m * qv.2 ^ 2 - doubleWellPotential qv.1
theorem doubleWellLagrangian_def (m : ℝ) (qv : ℝ × ℝ) :
    doubleWellLagrangian m qv = (1 / 2 : ℝ) * m * qv.2 ^ 2 - doubleWellPotential qv.1 := rfl
@[simp, grind =] theorem doubleWellLagrangian_apply (m q v : ℝ) :
    doubleWellLagrangian m (q, v) = (1 / 2 : ℝ) * m * v ^ 2 - (1 / 2 : ℝ) * (q ^ 4 - q ^ 2) := rfl

/-- Double-well Euler–Lagrange residual $m \ddot{q} - q + 2 q^3$. -/
@[expose] def doubleWellResidual (m q : ℝ) : ℝ → ℝ → ℝ := fun _ q'' ↦ m * q'' - q + 2 * q ^ 3
theorem doubleWellResidual_def (m q q' q'' : ℝ) :
    doubleWellResidual m q q' q'' = m * q'' - q + 2 * q ^ 3 := rfl

/-- Double-well mechanical total energy $E(q, \dot{q}) = \frac{1}{2} m \dot{q}^2 + U(q)$. -/
@[expose] noncomputable def doubleWellEnergy (m : ℝ) (qv : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * m * qv.2 ^ 2 + doubleWellPotential qv.1
theorem doubleWellEnergy_def (m : ℝ) (qv : ℝ × ℝ) :
    doubleWellEnergy m qv = (1 / 2 : ℝ) * m * qv.2 ^ 2 + doubleWellPotential qv.1 := rfl
@[simp, grind =] theorem doubleWellEnergy_apply (m q v : ℝ) :
    doubleWellEnergy m (q, v) = (1 / 2 : ℝ) * m * v ^ 2 + (1 / 2 : ℝ) * (q ^ 4 - q ^ 2) := rfl

private theorem hasDerivAt_doubleWellPotential (q : ℝ) :
    HasDerivAt doubleWellPotential (2 * q ^ 3 - q) q :=
  (((hasDerivAt_pow 4 q).fun_sub (hasDerivAt_pow 2 q)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)

/-- Exact Euler–Lagrange characterization for the double-well system. -/
theorem forcedELFunctional_doubleWell_eq_zero_iff (m : ℝ) {q : ℝ → ℝ} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) (hq' : DifferentiableAt ℝ (deriv q) t) :
    forcedELFunctional (doubleWellLagrangian m) 0 q t = 0 ↔
      m * deriv (deriv q) t - q t + 2 * (q t) ^ 3 = 0 := by
  let M₀ : ℝ →L[ℝ] ℝ := m • ContinuousLinearMap.id ℝ ℝ
  have hL : doubleWellLagrangian m = separableLagrangian (fun _ ↦ M₀) doubleWellPotential := by
    ext ⟨x, v⟩; simp [doubleWellLagrangian_def, separableLagrangian_def, M₀]; ring
  have hU : HasFDerivAt doubleWellPotential (innerSL ℝ (2 * (q t) ^ 3 - q t)) (q t) :=
    (hasDerivAt_doubleWellPotential (q t)).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext_ring (by simp))
  rw [hL, forcedELFunctional_separableLagrangian_const_mass_eq_zero_iff
    (gradU := fun y ↦ 2 * y ^ 3 - y) 0 (fun u w ↦ by simp [M₀]; ring) hU hq hq']
  simp only [M₀, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Pi.zero_apply, sub_zero]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exact instantaneous energy conservation along any solution of the double-well ODE. -/
theorem deriv_doubleWellEnergy_eq_zero {m : ℝ} {q : ℝ → ℝ} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) (hq' : DifferentiableAt ℝ (deriv q) t)
    (heq : m * deriv (deriv q) t - q t + 2 * (q t) ^ 3 = 0) :
    deriv (fun s ↦ doubleWellEnergy m (q s, deriv q s)) t = 0 := by
  have hd : HasDerivAt (fun s ↦ doubleWellEnergy m (q s, deriv q s))
      (deriv q t * (m * deriv (deriv q) t - q t + 2 * (q t) ^ 3)) t := by
    have hkin : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * m * (deriv q s) ^ 2)
        (m * deriv q t * deriv (deriv q) t) t :=
      ((hq'.hasDerivAt.pow 2).const_mul ((1 / 2 : ℝ) * m)).congr_deriv (by ring)
    have hpot := (hasDerivAt_doubleWellPotential (q t)).comp t hq.hasDerivAt
    exact (hkin.fun_add hpot).congr_deriv (by ring)
  rw [hd.deriv, heq, mul_zero]

/-- Exact total energy conservation on `[ti, tf]` along a differentiable double-well solution. -/
theorem doubleWellEnergy_conserved {m ti tf : ℝ} (hti : ti ≤ tf) {q : ℝ → ℝ}
    (hq : ∀ t ∈ Icc ti tf, DifferentiableAt ℝ q t)
    (hq' : ∀ t ∈ Icc ti tf, DifferentiableAt ℝ (deriv q) t)
    (heq : ∀ t ∈ Icc ti tf, m * deriv (deriv q) t - q t + 2 * (q t) ^ 3 = 0) :
    doubleWellEnergy m (q tf, deriv q tf) = doubleWellEnergy m (q ti, deriv q ti) := by
  let E : ℝ → ℝ := fun s ↦ doubleWellEnergy m (q s, deriv q s)
  have hE_diff (t : ℝ) (ht : t ∈ Icc ti tf) : DifferentiableAt ℝ E t :=
    (((hq' t ht).pow 2).const_mul ((1 / 2 : ℝ) * m)).add
      ((hasDerivAt_doubleWellPotential (q t)).comp t (hq t ht).hasDerivAt).differentiableAt
  have hE_zero (t : ℝ) (ht : t ∈ interior (Icc ti tf)) : deriv E t = 0 :=
    deriv_doubleWellEnergy_eq_zero (hq t (interior_subset ht)) (hq' t (interior_subset ht))
      (heq t (interior_subset ht))
  have hc : ContinuousOn E (Icc ti tf) := fun t ht ↦ (hE_diff t ht).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ E (interior (Icc ti tf)) :=
    fun t ht ↦ (hE_diff t (interior_subset ht)).differentiableWithinAt
  exact le_antisymm
    (antitoneOn_of_deriv_nonpos (convex_Icc ti tf) hc hd (fun t ht ↦ (hE_zero t ht).le)
      ⟨le_rfl, hti⟩ ⟨hti, le_rfl⟩ hti)
    (monotoneOn_of_deriv_nonneg (convex_Icc ti tf) hc hd (fun t ht ↦ (hE_zero t ht).ge)
      ⟨le_rfl, hti⟩ ⟨hti, le_rfl⟩ hti)

/-- Equilibria of `doubleWellPotential` are exactly `0` and `± 1 / √2`. -/
theorem deriv_doubleWellPotential_eq_zero_iff (q : ℝ) :
    deriv doubleWellPotential q = 0 ↔
      q = 0 ∨ q = 1 / Real.sqrt 2 ∨ q = -(1 / Real.sqrt 2) := by
  rw [(hasDerivAt_doubleWellPotential q).deriv]
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  constructor
  · intro h; rcases mul_eq_zero.1 (show q * (2 * q ^ 2 - 1) = 0 by linarith) with rfl | hq2
    · exact Or.inl rfl
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show q ^ 2 = (1 / Real.sqrt 2) ^ 2 by
        rw [div_pow, one_pow, hs]; linarith) with h1 | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
  · rintro (rfl | rfl | rfl)
    · norm_num
    · field_simp [hs0]; rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring, hs]; ring
    · field_simp [hs0]; rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring, hs]; ring

/-- Global minimum of `doubleWellPotential`: `-1 / 8 ≤ doubleWellPotential q` for all `q : ℝ`,
attained at `± 1 / √2`. -/
theorem doubleWellPotential_ge_neg_one_eighth :
    (∀ q : ℝ, (-1 / 8 : ℝ) ≤ doubleWellPotential q) ∧
      doubleWellPotential (1 / Real.sqrt 2) = -1 / 8 ∧
      doubleWellPotential (-(1 / Real.sqrt 2)) = -1 / 8 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hval : doubleWellPotential (1 / Real.sqrt 2) = -1 / 8 := by
    rw [doubleWellPotential_def, div_pow, div_pow, one_pow, one_pow,
      show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, hs]; norm_num
  refine ⟨fun q ↦ by
    have hsq : (0 : ℝ) ≤ (1 / 2 : ℝ) * (q ^ 2 - 1 / 2) ^ 2 := by positivity
    rw [doubleWellPotential_def]; linarith, hval, ?_⟩
  rw [doubleWellPotential_def, show (-(1 / Real.sqrt 2)) ^ 4 = (1 / Real.sqrt 2) ^ 4 by ring,
    show (-(1 / Real.sqrt 2)) ^ 2 = (1 / Real.sqrt 2) ^ 2 by ring]; exact hval

/-- Well-trapping in the right double-well `(0, 1)`: any differentiable solution of the
double-well Euler–Lagrange equation with positive mass `0 < m`, strictly negative initial total
energy `doubleWellEnergy m (q t₀, deriv q t₀) < 0 = U(0) = U(1)`, and `0 < q t₀` remains strictly
trapped in `(0, 1)` on the entire interval `[t₀, t₁]`. -/
theorem doubleWell_well_trapped_of_neg_energy
    {m t₀ t₁ : ℝ} (hm : 0 < m) (ht : t₀ ≤ t₁) {q : ℝ → ℝ}
    (hq : ∀ t ∈ Icc t₀ t₁, DifferentiableAt ℝ q t)
    (hq' : ∀ t ∈ Icc t₀ t₁, DifferentiableAt ℝ (deriv q) t)
    (heq : ∀ t ∈ Icc t₀ t₁, m * deriv (deriv q) t - q t + 2 * (q t) ^ 3 = 0)
    (hE0 : doubleWellEnergy m (q t₀, deriv q t₀) < 0)
    (hq0_pos : 0 < q t₀) :
    ∀ t ∈ Icc t₀ t₁, 0 < q t ∧ q t < 1 := by
  have hE1 : doubleWellEnergy m (q t₁, deriv q t₁) < 0 :=
    (doubleWellEnergy_conserved ht hq hq' heq).trans_lt hE0
  have hbound : ∀ s ∈ Icc t₀ t₁, q s ≠ 0 ∧ q s < 1 := by
    intro s hs
    have hsub : Icc s t₁ ⊆ Icc t₀ t₁ := Icc_subset_Icc_left hs.1
    have hEs : doubleWellEnergy m (q s, deriv q s) < 0 :=
      (doubleWellEnergy_conserved hs.2 (fun r hr ↦ hq r (hsub hr))
        (fun r hr ↦ hq' r (hsub hr)) (fun r hr ↦ heq r (hsub hr))).symm.trans_lt hE1
    rw [doubleWellEnergy_apply] at hEs
    have hkin : (0 : ℝ) ≤ (1 / 2 : ℝ) * m * (deriv q s) ^ 2 := by positivity
    have hpot : (q s) ^ 4 - (q s) ^ 2 < 0 := by linarith
    have hne : q s ≠ 0 := by
      intro h0; rw [h0] at hpot; norm_num at hpot
    have hlt1 : q s < 1 := by
      by_contra hge
      push Not at hge
      have hsq1 : (1 : ℝ) ≤ q s ^ 2 := by nlinarith
      have hnn : (0 : ℝ) ≤ (q s ^ 2 - 1) * q s ^ 2 := by positivity
      linarith [show (q s ^ 2 - 1) * q s ^ 2 = q s ^ 4 - q s ^ 2 by ring]
    exact ⟨hne, hlt1⟩
  intro t ht_mem
  refine ⟨?_, (hbound t ht_mem).2⟩
  by_contra hle
  push Not at hle
  have hsub : Icc t₀ t ⊆ Icc t₀ t₁ := Icc_subset_Icc_right ht_mem.2
  have hcont : ContinuousOn q (Icc t₀ t) :=
    fun s hs ↦ (hq s (hsub hs)).continuousAt.continuousWithinAt
  obtain ⟨s, hs, hqs⟩ := intermediate_value_Icc' ht_mem.1 hcont ⟨hle, hq0_pos.le⟩
  exact (hbound s (hsub hs)).1 hqs

/-- Right-well confinement `(0, 1)` for both unit-mass double-well initial conditions
`(q(0), v(0)) = (0.74, 0)` and `(q(0), v(0)) = (0.995, 0)` studied in the numerical experiments. -/
theorem doubleWell_paper_initial_conditions_well_trapped
    {T : ℝ} (hT : 0 ≤ T) {q : ℝ → ℝ}
    (hq : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ q t)
    (hq' : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (deriv q) t)
    (heq : ∀ t ∈ Icc 0 T, 1 * deriv (deriv q) t - q t + 2 * (q t) ^ 3 = 0)
    (hv0 : deriv q 0 = 0)
    (hq0 : q 0 = 0.74 ∨ q 0 = 0.995) :
    ∀ t ∈ Icc 0 T, 0 < q t ∧ q t < 1 := by
  rcases hq0 with hq0 | hq0
  · refine doubleWell_well_trapped_of_neg_energy zero_lt_one hT hq hq' heq ?_ (by linarith)
    rw [hq0, hv0, doubleWellEnergy_apply]; norm_num
  · refine doubleWell_well_trapped_of_neg_energy zero_lt_one hT hq hq' heq ?_ (by linarith)
    rw [hq0, hv0, doubleWellEnergy_apply]; norm_num

/-- Three-point quadratic Lagrange interpolant on `[0, dt]` through
`(0, q₀), (dt / 2, qm), (dt, q₁)`. -/
@[expose] noncomputable def quadraticPanelInterp (dt q₀ qm q₁ t : ℝ) : ℝ :=
  (2 * (t / dt) ^ 2 - 3 * (t / dt) + 1) * q₀ +
    (4 * (t / dt) - 4 * (t / dt) ^ 2) * qm + (2 * (t / dt) ^ 2 - t / dt) * q₁
theorem quadraticPanelInterp_def (dt q₀ qm q₁ t : ℝ) :
    quadraticPanelInterp dt q₀ qm q₁ t = (2 * (t / dt) ^ 2 - 3 * (t / dt) + 1) * q₀ +
      (4 * (t / dt) - 4 * (t / dt) ^ 2) * qm + (2 * (t / dt) ^ 2 - t / dt) * q₁ := rfl
@[simp, grind =] theorem quadraticPanelInterp_zero {dt : ℝ} (hdt : dt ≠ 0) (q₀ qm q₁ : ℝ) :
    quadraticPanelInterp dt q₀ qm q₁ 0 = q₀ := by
  rw [← sub_self dt, quadraticPanelInterp_def, sub_div, div_self hdt]; ring
@[simp, grind =] theorem quadraticPanelInterp_mid {dt : ℝ} (hdt : dt ≠ 0) (q₀ qm q₁ : ℝ) :
    quadraticPanelInterp dt q₀ qm q₁ (dt / 2) = qm := by
  rw [quadraticPanelInterp_def, div_div_cancel_left₀ hdt]; ring
@[simp, grind =] theorem quadraticPanelInterp_right {dt : ℝ} (hdt : dt ≠ 0) (q₀ qm q₁ : ℝ) :
    quadraticPanelInterp dt q₀ qm q₁ dt = q₁ := by
  rw [quadraticPanelInterp_def, div_self hdt]; ring

private theorem deriv_quadraticPanelInterp (dt q₀ qm q₁ t : ℝ) :
    deriv (quadraticPanelInterp dt q₀ qm q₁) t =
      ((4 * (t / dt) - 3) * q₀ + (4 - 8 * (t / dt)) * qm + (4 * (t / dt) - 1) * q₁) / dt := by
  have hu : HasDerivAt (fun s : ℝ ↦ s / dt) (1 / dt) t := by
    simpa using (hasDerivAt_id t).div_const dt
  have h1 : HasDerivAt (fun s : ℝ ↦ (2 * (s / dt) ^ 2 - 3 * (s / dt) + 1) * q₀)
      (((4 * (t / dt) - 3) / dt) * q₀) t :=
    ((((hu.pow 2).const_mul 2).fun_sub (hu.const_mul 3)).add_const 1).mul_const q₀ |>.congr_deriv
      (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ (4 * (s / dt) - 4 * (s / dt) ^ 2) * qm)
      (((4 - 8 * (t / dt)) / dt) * qm) t :=
    ((hu.const_mul 4).fun_sub ((hu.pow 2).const_mul 4)).mul_const qm |>.congr_deriv (by ring)
  have h3 : HasDerivAt (fun s : ℝ ↦ (2 * (s / dt) ^ 2 - s / dt) * q₁)
      (((4 * (t / dt) - 1) / dt) * q₁) t :=
    (((hu.pow 2).const_mul 2).fun_sub hu).mul_const q₁ |>.congr_deriv (by ring)
  exact ((h1.fun_add h2).fun_add h3).congr_deriv (by ring) |>.deriv

/-- Three-point quadratic stage discrete Lagrangian `∫ t in 0..dt, L (qd t, qd' t)`. -/
@[expose] noncomputable def quadraticStageDiscreteLagrangian (L : ℝ × ℝ → ℝ) (dt q₀ qm q₁ : ℝ) :
    ℝ := ∫ t in (0 : ℝ)..dt, L (quadraticPanelInterp dt q₀ qm q₁ t,
      deriv (quadraticPanelInterp dt q₀ qm q₁) t)
theorem quadraticStageDiscreteLagrangian_def (L : ℝ × ℝ → ℝ) (dt q₀ qm q₁ : ℝ) :
    quadraticStageDiscreteLagrangian L dt q₀ qm q₁ = ∫ t in (0 : ℝ)..dt,
      L (quadraticPanelInterp dt q₀ qm q₁ t, deriv (quadraticPanelInterp dt q₀ qm q₁) t) := rfl

private theorem integral_unit_pow_ex (n : ℕ) {dt : ℝ} (hdt : dt ≠ 0) :
    ∫ t in (0 : ℝ)..dt, (t / dt) ^ n = dt / (n + 1 : ℝ) := by
  rw [intervalIntegral.integral_comp_div (fun x : ℝ ↦ x ^ n) hdt, zero_div, div_self hdt,
    integral_pow, zero_pow (Nat.succ_ne_zero n), one_pow, sub_zero, smul_eq_mul]; ring

private theorem integral_poly_sum_zero_one (c : ℕ → ℝ) (m : ℕ) :
    (∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range m, c k * t ^ k) =
      ∑ k ∈ Finset.range m, c k / (k + 1 : ℝ) := by
  rw [intervalIntegral.integral_finsetSum fun _ _ ↦
    Continuous.intervalIntegrable (by fun_prop) 0 1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : ∫ t in (0 : ℝ)..1, t ^ k = 1 / (k + 1 : ℝ) := by simp
  rw [intervalIntegral.integral_const_mul, hk]; ring

private theorem deriv_quadraticStage_at_const {L : ℝ × ℝ → ℝ} (hL : ContDiff ℝ 1 L) (dt qstar : ℝ)
    (hq_zero : deriv (fun x ↦ L (x, 0)) qstar = 0)
    (hv_zero : deriv (fun v ↦ L (qstar, v)) 0 = 0) :
    deriv (fun x ↦ quadraticStageDiscreteLagrangian L dt x qstar qstar) qstar = 0 ∧
      deriv (fun m ↦ quadraticStageDiscreteLagrangian L dt qstar m qstar) qstar = 0 ∧
      deriv (fun z ↦ quadraticStageDiscreteLagrangian L dt qstar qstar z) qstar = 0 := by
  have hslot (b : ℝ → ℝ) (hb : ContDiff ℝ 1 b) :
      deriv (fun w : ℝ ↦ ∫ t in (0 : ℝ)..dt, L (qstar + b t * (w - qstar),
        deriv b t * (w - qstar))) qstar = 0 := by
    let F : ℝ → ℝ → ℝ := fun w t ↦ L (qstar + b t * (w - qstar), deriv b t * (w - qstar))
    let F' : ℝ → ℝ → StrongDual ℝ ℝ := fun w t ↦
      (fderiv ℝ L (qstar + b t * (w - qstar), deriv b t * (w - qstar))).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (b t, deriv b t))
    have hq_c : Continuous fun wt : ℝ × ℝ ↦ qstar + b wt.2 * (wt.1 - qstar) :=
      continuous_const.add ((hb.continuous.comp continuous_snd).mul
        (continuous_fst.sub continuous_const))
    have hv_c : Continuous fun wt : ℝ × ℝ ↦ deriv b wt.2 * (wt.1 - qstar) :=
      ((hb.continuous_deriv le_rfl).comp continuous_snd).mul (continuous_fst.sub continuous_const)
    have hvec_c : Continuous fun wt : ℝ × ℝ ↦
        (ContinuousLinearMap.id ℝ ℝ).smulRight (b wt.2, deriv b wt.2) :=
      ((smulRightL ℝ ℝ (ℝ × ℝ) (ContinuousLinearMap.id ℝ ℝ)).continuous).comp
        ((hb.continuous.comp continuous_snd).prodMk
          ((hb.continuous_deriv le_rfl).comp continuous_snd))
    have hF'_c : Continuous F'.uncurry :=
      ((compL ℝ ℝ (ℝ × ℝ) ℝ).continuous₂.comp
        (((hL.continuous_fderiv one_ne_zero).comp (hq_c.prodMk hv_c)).prodMk hvec_c))
    have hdiff (t w : ℝ) : HasFDerivAt (fun y ↦ F y t) (F' w t) w := by
      have h1 : HasDerivAt (fun y : ℝ ↦ qstar + b t * (y - qstar)) (b t) w := by
        simpa using (((hasDerivAt_id w).sub_const qstar).const_mul (b t)).const_add qstar
      have h2 : HasDerivAt (fun y : ℝ ↦ deriv b t * (y - qstar)) (deriv b t) w := by
        simpa using ((hasDerivAt_id w).sub_const qstar).const_mul (deriv b t)
      have hp := (hL.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt w (h1.prodMk h2)
      refine hp.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
      simp only [F', ContinuousLinearMap.comp_apply, smulRight_apply,
        ContinuousLinearMap.id_apply, toSpanSingleton_apply, map_smul]
    have hres := (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (μ := volume) (a := 0) (b := dt) (u := univ) (f := F) (x₀ := qstar) Filter.univ_mem
      (hL.continuous.comp (hq_c.prodMk hv_c)).continuousOn
      (fun t _ w _ ↦ (hdiff t w).differentiableAt.differentiableWithinAt)
      (hF'_c.continuousOn.congr fun wt _ ↦ (hdiff wt.2 wt.1).fderiv)).hasDerivAt
    have h0 (t : ℝ) : F' qstar t = 0 := ContinuousLinearMap.ext fun u ↦ by
      simp only [F', sub_self, mul_zero, add_zero, ContinuousLinearMap.comp_apply,
        smulRight_apply, ContinuousLinearMap.id_apply, zero_apply]
      have hL0 := (hL.differentiable one_ne_zero (qstar, 0)).hasFDerivAt
      have hfst : fderiv ℝ L (qstar, 0) (1, 0) = 0 := by
        have h1 : HasDerivAt (fun x ↦ L (x, 0)) (fderiv ℝ L (qstar, 0) (1, 0)) qstar :=
          hL0.comp_hasDerivAt qstar ((hasDerivAt_id qstar).prodMk (hasDerivAt_const qstar 0))
        rw [← h1.deriv, hq_zero]
      have hsnd : fderiv ℝ L (qstar, 0) (0, 1) = 0 := by
        have h2 : HasDerivAt (fun v ↦ L (qstar, v)) (fderiv ℝ L (qstar, 0) (0, 1)) 0 :=
          hL0.comp_hasDerivAt 0 ((hasDerivAt_const 0 qstar).prodMk (hasDerivAt_id 0))
        rw [← h2.deriv, hv_zero]
      have hsplit : u • (b t, deriv b t) =
          (u * b t) • ((1 : ℝ), (0 : ℝ)) + (u * deriv b t) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hsplit, map_add, map_smul, map_smul, hfst, hsnd]; simp
    rw [hres.deriv]
    have hzero : (∫ t in (0 : ℝ)..dt, fderiv ℝ (fun y ↦ F y t) qstar) = 0 :=
      (intervalIntegral.integral_congr fun t _ ↦ by rw [(hdiff t qstar).fderiv, h0 t]).trans
        intervalIntegral.integral_zero
    rw [hzero, zero_apply]
  have hb0 : ContDiff ℝ 1 (fun t : ℝ ↦ 2 * (t / dt) ^ 2 - 3 * (t / dt) + 1) := by fun_prop
  have hb1 : ContDiff ℝ 1 (fun t : ℝ ↦ 4 * (t / dt) - 4 * (t / dt) ^ 2) := by fun_prop
  have hb2 : ContDiff ℝ 1 (fun t : ℝ ↦ 2 * (t / dt) ^ 2 - t / dt) := by fun_prop
  have hu (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s / dt) (1 / dt) t := by
    simpa using (hasDerivAt_id t).div_const dt
  have hdb0 (t : ℝ) : deriv (fun s : ℝ ↦ 2 * (s / dt) ^ 2 - 3 * (s / dt) + 1) t =
      (4 * (t / dt) - 3) / dt :=
    (((((hu t).pow 2).const_mul 2).fun_sub ((hu t).const_mul 3)).add_const 1).congr_deriv
      (by ring) |>.deriv
  have hdb1 (t : ℝ) : deriv (fun s : ℝ ↦ 4 * (s / dt) - 4 * (s / dt) ^ 2) t =
      (4 - 8 * (t / dt)) / dt :=
    (((hu t).const_mul 4).fun_sub (((hu t).pow 2).const_mul 4)).congr_deriv (by ring) |>.deriv
  have hdb2 (t : ℝ) : deriv (fun s : ℝ ↦ 2 * (s / dt) ^ 2 - s / dt) t =
      (4 * (t / dt) - 1) / dt :=
    ((((hu t).pow 2).const_mul 2).fun_sub (hu t)).congr_deriv (by ring) |>.deriv
  refine ⟨?_, ?_, ?_⟩
  · convert hslot _ hb0 using 2; ext w; rw [quadraticStageDiscreteLagrangian_def]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [quadraticPanelInterp_def, deriv_quadraticPanelInterp, hdb0 t]
    congr 1; ext <;> simp <;> ring
  · convert hslot _ hb1 using 2; ext w; rw [quadraticStageDiscreteLagrangian_def]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [quadraticPanelInterp_def, deriv_quadraticPanelInterp, hdb1 t]
    congr 1; ext <;> simp <;> ring
  · convert hslot _ hb2 using 2; ext w; rw [quadraticStageDiscreteLagrangian_def]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [quadraticPanelInterp_def, deriv_quadraticPanelInterp, hdb2 t]
    congr 1; ext <;> simp <;> ring

/-- Equilibrium preservation for all three conservative integrators on the double-well potential:
for any `m : ℝ`, `dt ≠ 0`, and any equilibrium `qstar ∈ {0, ±1/√2}`, the constant state
`(qstar, 0)` solves `IsScalarOneStepVariationalStep`, `IsScalarOneStepGalerkinStep`, and the
3-point quadratic stage variational integrator (`IsScalarStageInternalStationary` and
`IsScalarStageDiscreteEulerLagrange`). -/
theorem doubleWell_equilibrium_solves_all_three_integrators (m : ℝ) {dt : ℝ} (hdt : dt ≠ 0)
    {qstar : ℝ} (heq : deriv doubleWellPotential qstar = 0) (N : ℕ) :
    IsScalarOneStepVariationalStep (doubleWellLagrangian m) 0 dt qstar 0 qstar 0 ∧
      IsScalarOneStepGalerkinStep (doubleWellResidual m) dt qstar 0 qstar 0 ∧
      IsScalarStageInternalStationary
        (quadraticStageDiscreteLagrangian (doubleWellLagrangian m) dt)
        (fun _ : Fin (N + 1) ↦ qstar) (fun _ : Fin N ↦ qstar) ∧
      IsScalarStageDiscreteEulerLagrange
        (quadraticStageDiscreteLagrangian (doubleWellLagrangian m) dt)
        (fun _ : Fin (N + 1) ↦ qstar) (fun _ : Fin N ↦ qstar) := by
  have hcrit : 2 * qstar ^ 3 - qstar = 0 := by
    rwa [(hasDerivAt_doubleWellPotential qstar).deriv] at heq
  have hqd : panelCubicHermite dt qstar 0 qstar 0 = fun _ ↦ qstar := by
    ext t; rw [panelCubicHermite_def]; simp only [smul_eq_mul, mul_zero, add_zero]
    calc cubicHermiteN1 dt t * qstar + cubicHermiteN3 dt t * qstar
        = (cubicHermiteN1 dt t + cubicHermiteN3 dt t) * qstar := by ring
      _ = qstar := by rw [cubicHermiteN1_add_cubicHermiteN3 hdt, one_mul]
  have hL_c1 : ContDiff ℝ 1 (doubleWellLagrangian m) := by
    have h : doubleWellLagrangian m = fun p : ℝ × ℝ ↦
        (1 / 2 : ℝ) * m * p.2 ^ 2 - (1 / 2 : ℝ) * (p.1 ^ 4 - p.1 ^ 2) := rfl
    rw [h]; fun_prop
  have hLx : deriv (fun x ↦ doubleWellLagrangian m (x, 0)) qstar = 0 := by
    have hd : HasDerivAt (fun x ↦ doubleWellLagrangian m (x, 0)) (-(2 * qstar ^ 3 - qstar)) qstar :=
      ((hasDerivAt_const qstar ((1 / 2 : ℝ) * m * 0 ^ 2)).fun_sub
        (hasDerivAt_doubleWellPotential qstar)).congr_deriv (by ring)
    rw [hd.deriv, hcrit, neg_zero]
  have hLv : deriv (fun v ↦ doubleWellLagrangian m (qstar, v)) 0 = 0 := by
    have hd : HasDerivAt (fun v ↦ doubleWellLagrangian m (qstar, v)) (m * 0) 0 :=
      ((((hasDerivAt_pow 2 (0 : ℝ)).const_mul ((1 / 2 : ℝ) * m)).sub_const
        (doubleWellPotential qstar)).congr_deriv (by ring))
    rw [hd.deriv, mul_zero]
  have hstage := deriv_quadraticStage_at_const hL_c1 dt qstar hLx hLv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isScalarOneStepVariationalStep_zero_force, deriv_oneStepDiscreteAction_v0 hL_c1,
      deriv_oneStepDiscreteAction_v1 hL_c1, hqd]
    simp_rw [deriv_const' qstar, hLx, hLv]; simp
  · rw [isScalarOneStepGalerkinStep_iff, hqd]
    have hr : doubleWellResidual m qstar 0 0 = 0 := by rw [doubleWellResidual_def]; linarith
    simp [iteratedDeriv_succ, deriv_const, hr]
  · rw [isScalarStageInternalStationary_iff]; intro _; exact hstage.2.1
  · rw [isScalarStageDiscreteEulerLagrange_iff]; intro _ _; rw [hstage.2.2, hstage.1, add_zero]

/-! #### Analytical Convergence Order and Energy-Error Analysis (Subsection 5.1, lines 510–514) -/

private theorem sin_taylor_five_tendsto :
    Tendsto (fun z : ℝ ↦ (Real.sin z - (z - z ^ 3 / 6 + z ^ 5 / 120)) / z ^ 5)
      (𝓝[≠] 0) (𝓝 0) := by
  have ht : Tendsto (fun z : ℝ ↦ (Real.sin z - taylorWithinEval Real.sin 5 univ 0 z) /
      (z - 0) ^ 5) (𝓝[≠] 0) (𝓝 0) :=
    (Real.taylor_tendsto convex_univ (mem_univ (0 : ℝ))
      (Real.contDiff_sin.of_le le_top).contDiffOn (n := 5)).mono_left
      (nhdsWithin_mono (0 : ℝ) (subset_univ ({0}ᶜ : Set ℝ)))
  refine ht.congr fun z ↦ ?_
  have htw : taylorWithinEval Real.sin 5 univ 0 z = z - z ^ 3 / 6 + z ^ 5 / 120 := by
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, sub_zero,
      iteratedDerivWithin_univ, iteratedDeriv_succ, iteratedDeriv_zero, Real.deriv_sin,
      Real.deriv_cos, Real.sin_zero, Real.cos_zero, Nat.factorial]
    norm_num [smul_eq_mul]; ring
  rw [htw, sub_zero]

private theorem cos_taylor_five_tendsto :
    Tendsto (fun z : ℝ ↦ (Real.cos z - (1 - z ^ 2 / 2 + z ^ 4 / 24)) / z ^ 5)
      (𝓝[≠] 0) (𝓝 0) := by
  have ht : Tendsto (fun z : ℝ ↦ (Real.cos z - taylorWithinEval Real.cos 5 univ 0 z) /
      (z - 0) ^ 5) (𝓝[≠] 0) (𝓝 0) :=
    (Real.taylor_tendsto convex_univ (mem_univ (0 : ℝ))
      (Real.contDiff_cos.of_le le_top).contDiffOn (n := 5)).mono_left
      (nhdsWithin_mono (0 : ℝ) (subset_univ ({0}ᶜ : Set ℝ)))
  refine ht.congr fun z ↦ ?_
  have htw : taylorWithinEval Real.cos 5 univ 0 z = 1 - z ^ 2 / 2 + z ^ 4 / 24 := by
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, sub_zero,
      iteratedDerivWithin_univ, iteratedDeriv_succ, iteratedDeriv_zero,
      Real.deriv_cos, Real.sin_zero, Real.cos_zero, Nat.factorial]
    norm_num [smul_eq_mul]; ring
  rw [htw, sub_zero]

private theorem sin_taylor_three_tendsto :
    Tendsto (fun z : ℝ ↦ (Real.sin z - (z - z ^ 3 / 6)) / z ^ 3) (𝓝[≠] 0) (𝓝 0) := by
  have h1 : Tendsto (fun z : ℝ ↦ (Real.sin z - (z - z ^ 3 / 6 + z ^ 5 / 120)) / z ^ 5 * z ^ 2)
      (𝓝[≠] 0) (𝓝 (0 * (0 : ℝ) ^ 2)) :=
    sin_taylor_five_tendsto.mul (((continuous_pow 2).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds)
  have h2 : Tendsto (fun z : ℝ ↦ z ^ 2 / 120) (𝓝[≠] 0) (𝓝 ((0 : ℝ) ^ 2 / 120)) :=
    (((continuous_pow 2).div_const (120 : ℝ)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hsum := h1.add h2
  rw [show 0 * (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 / 120 = 0 by norm_num] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : z ≠ 0 := hz; field_simp [hz0]; ring

private theorem tendsto_rat_at_zero {P Q : ℝ → ℝ} (hP : ContinuousAt P 0) (hQ : ContinuousAt Q 0)
    (hQ0 : Q 0 ≠ 0) : Tendsto (fun z ↦ P z / Q z) (𝓝[≠] 0) (𝓝 (P 0 / Q 0)) :=
  (hP.div hQ hQ0).tendsto.mono_left nhdsWithin_le_nhds

/-- **One-Step Variational local truncation error is exactly `O(z^3)` (2nd-order global)**:
on the harmonic oscillator with `z = dt * ω`, the `(0, 1)` amplification entry differs from
`-sin z` by `-z^3 / 60 + o(z^3)` (`-1/60 ≠ 0`), proving global convergence order is exactly 2. -/
theorem oneStepVariational_order_two_local_error :
    let D (z : ℝ) : ℝ := 2 * z ^ 4 + 18 * z ^ 2 + 420
    Tendsto (fun z : ℝ ↦ (15 * z * (3 * z ^ 2 - 28) / D z + Real.sin z) / z ^ 3)
      (𝓝[≠] 0) (𝓝 (-1 / 60 : ℝ)) ∧
    Tendsto (fun z : ℝ ↦ ((7 * z ^ 4 - 192 * z ^ 2 + 420) / D z - Real.cos z) / z ^ 3)
      (𝓝[≠] 0) (𝓝 0) := by
  intro D
  have hD0 : ∀ z : ℝ, D z ≠ 0 := fun z ↦ by dsimp only [D]; positivity
  constructor
  · have hrat : Tendsto (fun z : ℝ ↦ -(z ^ 4 + 3 * z ^ 2 + 21) / (3 * D z))
        (𝓝[≠] 0) (𝓝 (-1 / 60 : ℝ)) := by
      have h := tendsto_rat_at_zero (P := fun z ↦ -(z ^ 4 + 3 * z ^ 2 + 21))
        (Q := fun z ↦ 3 * D z) (by fun_prop) (by dsimp only [D]; fun_prop)
        (by dsimp only [D]; norm_num)
      convert h using 2; dsimp only [D]; norm_num
    have hsum := hrat.add sin_taylor_three_tendsto
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz; have hDz := hD0 z
    set Dz := D z with hDz_def
    field_simp [hz0, hDz]; rw [hDz_def]; dsimp only [D]; ring
  · have hcos3 : Tendsto (fun z : ℝ ↦ (Real.cos z - (1 - z ^ 2 / 2 + z ^ 4 / 24)) / z ^ 3)
        (𝓝[≠] 0) (𝓝 0) := by
      have h := cos_taylor_five_tendsto.mul
        (((continuous_pow 2).continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
      rw [show 0 * (0 : ℝ) ^ 2 = 0 by norm_num] at h
      refine h.congr' ?_; filter_upwards [self_mem_nhdsWithin] with z hz
      have hz0 : z ≠ 0 := hz; field_simp [hz0]
    have hrat : Tendsto (fun z : ℝ ↦ z * (-z ^ 4 + 3 * z ^ 2 - 42) / (12 * D z))
        (𝓝[≠] 0) (𝓝 0) := by
      have h := tendsto_rat_at_zero (P := fun z ↦ z * (-z ^ 4 + 3 * z ^ 2 - 42))
        (Q := fun z ↦ 12 * D z) (by fun_prop) (by dsimp only [D]; fun_prop)
        (by dsimp only [D]; norm_num)
      simpa using h
    have hsub := hrat.sub hcos3
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz; have hDz := hD0 z
    set Dz := D z with hDz_def
    field_simp [hz0, hDz]; rw [hDz_def]; dsimp only [D]; ring

/-- **One-Step Petrov–Galerkin local truncation error is `O(z^5)` (4th-order global)**:
all amplification entries match `cos z` and `± sin z` through degree 4, with exact leading `z^5`
coefficient `1 / 720` in the `(0, 1)` entry. -/
theorem oneStepGalerkin_order_four_local_error :
    let D (z : ℝ) : ℝ := z ^ 4 + 16 * z ^ 2 + 240
    Tendsto (fun z : ℝ ↦ ((3 * z ^ 4 - 104 * z ^ 2 + 240) / D z - Real.cos z) / z ^ 5)
      (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun z : ℝ ↦ (24 * z * (z ^ 2 - 10) / D z + Real.sin z) / z ^ 5)
      (𝓝[≠] 0) (𝓝 (1 / 720 : ℝ)) ∧
    Tendsto (fun z : ℝ ↦ (z * (z ^ 4 - 72 * z ^ 2 + 720) / (3 * D z) - Real.sin z) / z ^ 5)
      (𝓝[≠] 0) (𝓝 0) := by
  intro D
  have hD0 : ∀ z : ℝ, D z ≠ 0 := fun z ↦ by dsimp only [D]; positivity
  refine ⟨?_, ?_, ?_⟩
  · have hrat : Tendsto (fun z : ℝ ↦ -z * (z ^ 2 + 4) / (24 * D z)) (𝓝[≠] 0) (𝓝 0) := by
      have h := tendsto_rat_at_zero (P := fun z ↦ -z * (z ^ 2 + 4)) (Q := fun z ↦ 24 * D z)
        (by fun_prop) (by dsimp only [D]; fun_prop) (by dsimp only [D]; norm_num)
      convert h using 2; dsimp only [D]; norm_num
    have hsub := hrat.sub cos_taylor_five_tendsto
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz; have hDz := hD0 z
    set Dz := D z with hDz_def
    field_simp [hz0, hDz]; rw [hDz_def]; dsimp only [D]; ring
  · have hrat : Tendsto (fun z : ℝ ↦ (z ^ 4 - 4 * z ^ 2 + 40) / (120 * D z))
        (𝓝[≠] 0) (𝓝 (1 / 720 : ℝ)) := by
      have h := tendsto_rat_at_zero (P := fun z ↦ z ^ 4 - 4 * z ^ 2 + 40)
        (Q := fun z ↦ 120 * D z) (by fun_prop) (by dsimp only [D]; fun_prop)
        (by dsimp only [D]; norm_num)
      convert h using 2; dsimp only [D]; norm_num
    have hsum := hrat.add sin_taylor_five_tendsto
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz; have hDz := hD0 z
    set Dz := D z with hDz_def
    field_simp [hz0, hDz]; rw [hDz_def]; dsimp only [D]; ring
  · have hrat : Tendsto (fun z : ℝ ↦ z ^ 2 * (4 - z ^ 2) / (120 * D z)) (𝓝[≠] 0) (𝓝 0) := by
      have h := tendsto_rat_at_zero (P := fun z ↦ z ^ 2 * (4 - z ^ 2))
        (Q := fun z ↦ 120 * D z) (by fun_prop) (by dsimp only [D]; fun_prop)
        (by dsimp only [D]; norm_num)
      convert h using 2; dsimp only [D]; norm_num
    have hsub := hrat.sub sin_taylor_five_tendsto
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz; have hDz := hD0 z
    set Dz := D z with hDz_def
    field_simp [hz0, hDz]; rw [hDz_def]; dsimp only [D]; ring

private theorem quadraticStageDiscreteLagrangian_harmonic {dt : ℝ} (hdt : dt ≠ 0)
    (om q₀ qm q₁ : ℝ) :
    quadraticStageDiscreteLagrangian
        (fun qv ↦ (1 / 2 : ℝ) * qv.2 ^ 2 - (1 / 2 : ℝ) * om ^ 2 * qv.1 ^ 2) dt q₀ qm q₁ =
      (1 / (6 * dt)) * (7 * q₀ ^ 2 + 16 * qm ^ 2 + 7 * q₁ ^ 2 - 16 * q₀ * qm - 16 * qm * q₁ +
          2 * q₀ * q₁) -
        (om ^ 2 * dt / 60) * (4 * q₀ ^ 2 + 16 * qm ^ 2 + 4 * q₁ ^ 2 + 4 * q₀ * qm + 4 * qm * q₁ -
          2 * q₀ * q₁) := by
  let k0 := (-3 * q₀ + 4 * qm - q₁) / dt
  let k1 := (4 * q₀ - 8 * qm + 4 * q₁) / dt
  let p0 := q₀
  let p1 := -3 * q₀ + 4 * qm - q₁
  let p2 := 2 * q₀ - 4 * qm + 2 * q₁
  let c : ℕ → ℝ := fun
    | 0 => (1 / 2 : ℝ) * k0 ^ 2 - (1 / 2 : ℝ) * om ^ 2 * p0 ^ 2
    | 1 => k0 * k1 - om ^ 2 * p0 * p1
    | 2 => (1 / 2 : ℝ) * k1 ^ 2 - (1 / 2 : ℝ) * om ^ 2 * (p1 ^ 2 + 2 * p0 * p2)
    | 3 => -om ^ 2 * p1 * p2
    | _ => -(1 / 2 : ℝ) * om ^ 2 * p2 ^ 2
  rw [quadraticStageDiscreteLagrangian_def]
  have heq : (fun t ↦ (1 / 2 : ℝ) * (deriv (quadraticPanelInterp dt q₀ qm q₁) t) ^ 2 -
      (1 / 2 : ℝ) * om ^ 2 * (quadraticPanelInterp dt q₀ qm q₁ t) ^ 2) =
      fun t ↦ ∑ k ∈ Finset.range 5, c k * (t / dt) ^ k := by
    ext t; rw [quadraticPanelInterp_def, deriv_quadraticPanelInterp]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c, k0, k1,
      p0, p1, p2]; field_simp [hdt]; ring
  rw [heq, intervalIntegral.integral_finsetSum fun _ _ ↦
    Continuous.intervalIntegrable (by fun_prop) 0 dt]
  simp_rw [intervalIntegral.integral_const_mul, integral_unit_pow_ex _ hdt]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c, k0, k1,
    p0, p1, p2]; field_simp [hdt]; ring

/-- **3-point quadratic stage variational integrator**:
its canonical `(p, om * q)` transition is exact through `z^4` (4th-order trajectory convergence,
`O(z^5)` local error with leading `-1 / 720` coefficient), whereas the quadratic panel
interpolant's endpoint velocity `deriv (quadraticPanelInterp dt q₀ qm q₁) 0` differs from
canonical momentum `p₀` at order `z^2` (`(v₀_quad - p₀) / (z^2 * p₀) → 1 / 12 ≠ 0` when
`q₀ = 0`). -/
theorem quadraticStage_harmonic_step_order_four_and_velocity_order_two :
    let Lh (om : ℝ) : ℝ × ℝ → ℝ := fun qv ↦ (1 / 2 : ℝ) * qv.2 ^ 2 - (1 / 2 : ℝ) * om ^ 2 * qv.1 ^ 2
    let D (z : ℝ) : ℝ := z ^ 4 + 16 * z ^ 2 + 240
    (∀ {dt om : ℝ}, 0 < dt → 0 < om → (dt * om) ^ 2 ≠ 10 →
      ∀ q₀ qm q₁ p₀ p₁ : ℝ,
        (deriv (fun m ↦ quadraticStageDiscreteLagrangian (Lh om) dt q₀ m q₁) qm = 0 ∧
          p₀ = scalarStageMomentumMinus (quadraticStageDiscreteLagrangian (Lh om) dt) q₀ qm q₁ ∧
          p₁ = scalarStageMomentumPlus (quadraticStageDiscreteLagrangian (Lh om) dt) q₀ qm q₁) →
        let z := dt * om
        p₁ = ((3 * z ^ 4 - 104 * z ^ 2 + 240) / D z) * p₀ -
            (z * (z ^ 4 - 72 * z ^ 2 + 720) / (3 * D z)) * (om * q₀) ∧
          om * q₁ = (24 * z * (10 - z ^ 2) / D z) * p₀ +
            ((3 * z ^ 4 - 104 * z ^ 2 + 240) / D z) * (om * q₀) ∧
          deriv (quadraticPanelInterp dt q₀ qm q₁) 0 - p₀ =
            (z ^ 2 * (20 - z ^ 2) / D z) * p₀ - (8 * z ^ 3 / D z) * (om * q₀)) ∧
    Tendsto (fun z : ℝ ↦ ((3 * z ^ 4 - 104 * z ^ 2 + 240) / D z - Real.cos z) / z ^ 5)
      (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun z : ℝ ↦ (-(z * (z ^ 4 - 72 * z ^ 2 + 720) / (3 * D z)) + Real.sin z) / z ^ 5)
      (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun z : ℝ ↦ (24 * z * (10 - z ^ 2) / D z - Real.sin z) / z ^ 5)
      (𝓝[≠] 0) (𝓝 (-1 / 720 : ℝ)) ∧
    Tendsto (fun z : ℝ ↦ (z ^ 2 * (20 - z ^ 2) / D z) / z ^ 2) (𝓝[≠] 0) (𝓝 (1 / 12 : ℝ)) := by
  intro Lh D
  obtain ⟨hg_diag, hg_01, hg_10⟩ := oneStepGalerkin_order_four_local_error
  refine ⟨fun {dt om} hdt hom hz10 q₀ qm q₁ p₀ p₁ ⟨hm, hp0, hp1⟩ ↦ ?_, hg_diag, ?_, ?_, ?_⟩
  · have hdt0 : dt ≠ 0 := hdt.ne'; have hom0 : om ≠ 0 := hom.ne'
    have hLs_eq : quadraticStageDiscreteLagrangian (Lh om) dt = fun x m z ↦
        (1 / (6 * dt)) * (7 * x ^ 2 + 16 * m ^ 2 + 7 * z ^ 2 - 16 * x * m - 16 * m * z +
            2 * x * z) -
          (om ^ 2 * dt / 60) * (4 * x ^ 2 + 16 * m ^ 2 + 4 * z ^ 2 + 4 * x * m + 4 * m * z -
            2 * x * z) := by
      ext x m z; exact quadraticStageDiscreteLagrangian_harmonic hdt0 om x m z
    have hquad_d (a b c x : ℝ) :
        HasDerivAt (fun t : ℝ ↦ a * t ^ 2 + b * t + c) (2 * a * x + b) x :=
      ((((hasDerivAt_pow 2 x).const_mul a).fun_add
        ((hasDerivAt_id x).const_mul b)).add_const c).congr_deriv (by ring)
    have hdm : deriv (fun m ↦ quadraticStageDiscreteLagrangian (Lh om) dt q₀ m q₁) qm =
        (1 / (6 * dt)) * (32 * qm - 16 * q₀ - 16 * q₁) -
          (om ^ 2 * dt / 60) * (32 * qm + 4 * q₀ + 4 * q₁) := by
      rw [hLs_eq]
      have hre : (fun m ↦ (1 / (6 * dt)) * (7 * q₀ ^ 2 + 16 * m ^ 2 + 7 * q₁ ^ 2 - 16 * q₀ * m -
          16 * m * q₁ + 2 * q₀ * q₁) - (om ^ 2 * dt / 60) * (4 * q₀ ^ 2 + 16 * m ^ 2 + 4 * q₁ ^ 2 +
          4 * q₀ * m + 4 * m * q₁ - 2 * q₀ * q₁)) = fun m ↦
          ((16 / (6 * dt) - 16 * om ^ 2 * dt / 60) * m ^ 2 +
            ((-16 * q₀ - 16 * q₁) / (6 * dt) - (4 * q₀ + 4 * q₁) * om ^ 2 * dt / 60) * m +
            ((7 * q₀ ^ 2 + 7 * q₁ ^ 2 + 2 * q₀ * q₁) / (6 * dt) -
              (4 * q₀ ^ 2 + 4 * q₁ ^ 2 - 2 * q₀ * q₁) * om ^ 2 * dt / 60)) := by ext m; ring
      rw [hre]; exact (hquad_d _ _ _ qm).congr_deriv (by ring) |>.deriv
    have hdx : deriv (fun x ↦ quadraticStageDiscreteLagrangian (Lh om) dt x qm q₁) q₀ =
        (1 / (6 * dt)) * (14 * q₀ - 16 * qm + 2 * q₁) -
          (om ^ 2 * dt / 60) * (8 * q₀ + 4 * qm - 2 * q₁) := by
      rw [hLs_eq]
      have hre : (fun x ↦ (1 / (6 * dt)) * (7 * x ^ 2 + 16 * qm ^ 2 + 7 * q₁ ^ 2 - 16 * x * qm -
          16 * qm * q₁ + 2 * x * q₁) - (om ^ 2 * dt / 60) * (4 * x ^ 2 + 16 * qm ^ 2 + 4 * q₁ ^ 2 +
          4 * x * qm + 4 * qm * q₁ - 2 * x * q₁)) = fun x ↦
          ((7 / (6 * dt) - 4 * om ^ 2 * dt / 60) * x ^ 2 +
            ((-16 * qm + 2 * q₁) / (6 * dt) - (4 * qm - 2 * q₁) * om ^ 2 * dt / 60) * x +
            ((16 * qm ^ 2 + 7 * q₁ ^ 2 - 16 * qm * q₁) / (6 * dt) -
              (16 * qm ^ 2 + 4 * q₁ ^ 2 + 4 * qm * q₁) * om ^ 2 * dt / 60)) := by ext x; ring
      rw [hre]; exact (hquad_d _ _ _ q₀).congr_deriv (by ring) |>.deriv
    have hdz : deriv (fun z ↦ quadraticStageDiscreteLagrangian (Lh om) dt q₀ qm z) q₁ =
        (1 / (6 * dt)) * (14 * q₁ - 16 * qm + 2 * q₀) -
          (om ^ 2 * dt / 60) * (8 * q₁ + 4 * qm - 2 * q₀) := by
      rw [hLs_eq]
      have hre : (fun z ↦ (1 / (6 * dt)) * (7 * q₀ ^ 2 + 16 * qm ^ 2 + 7 * z ^ 2 - 16 * q₀ * qm -
          16 * qm * z + 2 * q₀ * z) - (om ^ 2 * dt / 60) * (4 * q₀ ^ 2 + 16 * qm ^ 2 + 4 * z ^ 2 +
          4 * q₀ * qm + 4 * qm * z - 2 * q₀ * z)) = fun z ↦
          ((7 / (6 * dt) - 4 * om ^ 2 * dt / 60) * z ^ 2 +
            ((-16 * qm + 2 * q₀) / (6 * dt) - (4 * qm - 2 * q₀) * om ^ 2 * dt / 60) * z +
            ((7 * q₀ ^ 2 + 16 * qm ^ 2 - 16 * q₀ * qm) / (6 * dt) -
              (4 * q₀ ^ 2 + 16 * qm ^ 2 + 4 * q₀ * qm) * om ^ 2 * dt / 60)) := by ext z; ring
      rw [hre]; exact (hquad_d _ _ _ q₁).congr_deriv (by ring) |>.deriv
    rw [hdm] at hm; rw [scalarStageMomentumMinus_def, hdx] at hp0
    rw [scalarStageMomentumPlus_def, hdz] at hp1
    set z := dt * om with hz_def
    have hDpos : D z ≠ 0 := by dsimp only [D]; positivity
    set s10 := 10 - z ^ 2 with hs10_def
    have h10 : s10 ≠ 0 := by rw [hs10_def]; exact sub_ne_zero.2 hz10.symm
    have hqm : qm = ((z ^ 2 + 40) / (8 * s10)) * (q₀ + q₁) := by
      have hm' : 8 * s10 * qm = (z ^ 2 + 40) * (q₀ + q₁) := by
        have hmul := congrArg (· * (15 * dt)) hm
        rw [zero_mul] at hmul; rw [hs10_def, hz_def]
        have hsimp : ((1 / (6 * dt)) * (32 * qm - 16 * q₀ - 16 * q₁) -
            (om ^ 2 * dt / 60) * (32 * qm + 4 * q₀ + 4 * q₁)) * (15 * dt) =
            8 * (10 - (dt * om) ^ 2) * qm - ((dt * om) ^ 2 + 40) * (q₀ + q₁) := by
          field_simp [hdt0]; ring
        linarith
      field_simp [h10]; linarith
    have hq1 : om * q₁ = (24 * z * s10 / D z) * p₀ +
        ((3 * z ^ 4 - 104 * z ^ 2 + 240) / D z) * (om * q₀) := by
      have hp0' : D z * (om * q₁) = 24 * z * s10 * p₀ +
          (3 * z ^ 4 - 104 * z ^ 2 + 240) * (om * q₀) := by
        rw [hp0, hqm]; field_simp [hdt0, h10]
        dsimp only [D]; rw [hs10_def, hz_def]; ring
      field_simp [hDpos]; linarith
    have hq1_raw : q₁ = ((24 * z * s10 / D z) * p₀ +
        ((3 * z ^ 4 - 104 * z ^ 2 + 240) / D z) * (om * q₀)) / om := by
      rw [← hq1, mul_div_cancel_left₀ _ hom0]
    refine ⟨?_, hq1, ?_⟩
    · rw [hp1, hqm, hq1_raw]; set Dz := D z with hDz_def
      field_simp [hdt0, hom0, hDpos, h10]
      rw [hDz_def]; dsimp only [D]; rw [hs10_def, hz_def]; ring
    · rw [deriv_quadraticPanelInterp, zero_div, hqm, hq1_raw]
      set Dz := D z with hDz_def
      field_simp [hdt0, hom0, hDpos, h10]
      rw [hDz_def]; dsimp only [D]; rw [hs10_def, hz_def]; ring
  · have hneg := hg_10.neg
    rw [neg_zero] at hneg
    exact hneg.congr fun z ↦ by dsimp only [D]; ring
  · have hneg := hg_01.neg
    rw [show -(1 / 720 : ℝ) = -1 / 720 by norm_num] at hneg
    exact hneg.congr fun z ↦ by dsimp only [D]; ring
  · have h := tendsto_rat_at_zero (P := fun z : ℝ ↦ 20 - z ^ 2) (Q := D)
      (by fun_prop) (by dsimp only [D]; fun_prop) (by dsimp only [D]; norm_num)
    have hlim : (20 - (0 : ℝ) ^ 2) / D 0 = 1 / 12 := by dsimp only [D]; norm_num
    rw [hlim] at h
    refine h.congr' ?_; filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz; field_simp [hz0]

/-- **Sharp `O(z^2)` mechanical energy error of the 3-point quadratic stage panel velocity**:
evaluating the harmonic oscillator mechanical energy `E(q, v) = ½ v^2 + ½ om^2 q^2` at the
quadratic panel interpolant's endpoint velocity `vPanel(z)` yields exact second-order asymptotic
error `(E(q₀, vPanel(z)) - E(q₀, p₀)) / z^2 → (1 / 12) * p₀^2`, which is strictly positive whenever
`p₀ ≠ 0`. -/
theorem quadraticStage_harmonic_energy_error_order_two (om q₀ p₀ : ℝ) :
    let D (z : ℝ) : ℝ := z ^ 4 + 16 * z ^ 2 + 240
    let vPanel (z : ℝ) : ℝ :=
      p₀ + (z ^ 2 * (20 - z ^ 2) / D z) * p₀ - (8 * z ^ 3 / D z) * (om * q₀)
    let E (q v : ℝ) : ℝ := (1 / 2 : ℝ) * v ^ 2 + (1 / 2 : ℝ) * om ^ 2 * q ^ 2
    Tendsto (fun z : ℝ ↦ (E q₀ (vPanel z) - E q₀ p₀) / z ^ 2)
      (𝓝[≠] 0) (𝓝 ((1 / 12 : ℝ) * p₀ ^ 2)) ∧
    (p₀ ≠ 0 → (1 / 12 : ℝ) * p₀ ^ 2 ≠ 0) := by
  intro D vPanel E
  refine ⟨?_, fun hp0 ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 hp0)⟩
  let P (z : ℝ) : ℝ := ((20 - z ^ 2) * p₀ - 8 * z * (om * q₀)) *
    (2 * D z * p₀ + z ^ 2 * ((20 - z ^ 2) * p₀ - 8 * z * (om * q₀)))
  let Q (z : ℝ) : ℝ := 2 * (D z) ^ 2
  have hrat := tendsto_rat_at_zero (P := P) (Q := Q)
    (by dsimp only [P, D]; fun_prop) (by dsimp only [Q, D]; fun_prop)
    (by dsimp only [Q, D]; norm_num)
  have hlim : P 0 / Q 0 = (1 / 12 : ℝ) * p₀ ^ 2 := by dsimp only [P, Q, D]; ring
  rw [hlim] at hrat
  refine hrat.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : z ≠ 0 := hz
  have hD0 : D z ≠ 0 := by dsimp only [D]; positivity
  dsimp only [E, vPanel, P, Q]
  set Dz := D z
  field_simp [hz0, hD0]; ring

/-- **One-Step Variational uniform all-time `O(dt^2)` modified-energy conservation**:
for `0 < z < √(28/3)`, the one-step variational harmonic transition preserves the modified energy
`v^2 + cVar z * (ω * q)^2` for all steps `k : ℕ`, with `cVar z - 1 = Θ(z^2)` (`lim / z^2 = 1/60`).
-/
theorem oneStepVariational_modifiedEnergy_order_two :
    let D (z : ℝ) : ℝ := 2 * z ^ 4 + 18 * z ^ 2 + 420
    let cVar (z : ℝ) : ℝ := 15 * (28 - 3 * z ^ 2) / (z ^ 4 - 52 * z ^ 2 + 420)
    (∀ {z : ℝ}, 0 < z → z < Real.sqrt (28 / 3) →
      0 < cVar z ∧
      ∀ v q : ℝ,
        let v' := ((7 * z ^ 4 - 192 * z ^ 2 + 420) / D z) * v +
          (15 * z * (3 * z ^ 2 - 28) / D z) * q
        let q' := (z * (z ^ 4 - 52 * z ^ 2 + 420) / D z) * v +
          ((7 * z ^ 4 - 192 * z ^ 2 + 420) / D z) * q
        v' ^ 2 + cVar z * q' ^ 2 = v ^ 2 + cVar z * q ^ 2) ∧
    (∀ {z : ℝ}, z ^ 4 - 52 * z ^ 2 + 420 ≠ 0 →
      cVar z - 1 = (7 * z ^ 2 - z ^ 4) / (z ^ 4 - 52 * z ^ 2 + 420)) ∧
    Tendsto (fun z : ℝ ↦ (cVar z - 1) / z ^ 2) (𝓝[≠] 0) (𝓝 (1 / 60 : ℝ)) := by
  intro D cVar
  refine ⟨fun {z} hz hzlt ↦ ?_, fun {z} hden ↦ ?_, ?_⟩
  · have hz2 : z ^ 2 < 28 / 3 := by
      have hsq := (Real.lt_sqrt hz.le).1 hzlt; linarith
    have hnum : 0 < 15 * (28 - 3 * z ^ 2) := by linarith
    have hden : 0 < z ^ 4 - 52 * z ^ 2 + 420 := by
      have : z ^ 4 - 52 * z ^ 2 + 420 = (z ^ 2 - 10) * (z ^ 2 - 42) := by ring
      rw [this]; nlinarith
    have hD0 : D z ≠ 0 := by dsimp only [D]; positivity
    refine ⟨div_pos hnum hden, fun v q ↦ ?_⟩
    dsimp only [cVar]; set E := z ^ 4 - 52 * z ^ 2 + 420 with hE_def
    set Dz := D z with hDz_def
    have hE0 : E ≠ 0 := hden.ne'
    field_simp [hD0, hE0]; rw [hE_def, hDz_def]; dsimp only [D]; ring
  · dsimp only [cVar]; set E := z ^ 4 - 52 * z ^ 2 + 420 with hE_def
    field_simp [hden]; rw [hE_def]; ring
  · have h := tendsto_rat_at_zero (P := fun z : ℝ ↦ 7 - z ^ 2)
      (Q := fun z : ℝ ↦ z ^ 4 - 52 * z ^ 2 + 420) (by fun_prop) (by fun_prop) (by norm_num)
    have hlim : (7 - (0 : ℝ) ^ 2) / ((0 : ℝ) ^ 4 - 52 * 0 ^ 2 + 420) = 1 / 60 := by norm_num
    rw [hlim] at h
    refine h.congr' ?_
    have hnear : ∀ᶠ z : ℝ in 𝓝[≠] 0, z ^ 4 - 52 * z ^ 2 + 420 ≠ 0 := by
      have hc : ContinuousAt (fun z : ℝ ↦ z ^ 4 - 52 * z ^ 2 + 420) 0 := by fun_prop
      exact (hc.eventually_ne (by norm_num)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hnear] with z hz hden
    have hz0 : z ≠ 0 := hz; dsimp only [cVar]
    set E := z ^ 4 - 52 * z ^ 2 + 420 with hE_def
    field_simp [hz0, hden]; rw [hE_def]; ring

/-- **One-Step Petrov–Galerkin uniform all-time `O(dt^4)` modified-energy conservation**:
for `0 < z < √10`, the one-step Galerkin harmonic transition preserves the modified energy
`v^2 + cGal z * (ω * q)^2` for all steps `k : ℕ`, with `cGal z - 1 = Θ(z^4)` (`lim / z^4 = -1/720`).
-/
theorem oneStepGalerkin_modifiedEnergy_order_four :
    let D (z : ℝ) : ℝ := z ^ 4 + 16 * z ^ 2 + 240
    let cGal (z : ℝ) : ℝ := 72 * (10 - z ^ 2) / (z ^ 4 - 72 * z ^ 2 + 720)
    (∀ {z : ℝ}, 0 < z → z < Real.sqrt 10 →
      0 < cGal z ∧
      ∀ v q : ℝ,
        let v' := ((3 * z ^ 4 - 104 * z ^ 2 + 240) / D z) * v +
          (24 * z * (z ^ 2 - 10) / D z) * q
        let q' := (z * (z ^ 4 - 72 * z ^ 2 + 720) / (3 * D z)) * v +
          ((3 * z ^ 4 - 104 * z ^ 2 + 240) / D z) * q
        v' ^ 2 + cGal z * q' ^ 2 = v ^ 2 + cGal z * q ^ 2) ∧
    (∀ {z : ℝ}, z ^ 4 - 72 * z ^ 2 + 720 ≠ 0 →
      cGal z - 1 = -(z ^ 4) / (z ^ 4 - 72 * z ^ 2 + 720)) ∧
    Tendsto (fun z : ℝ ↦ (cGal z - 1) / z ^ 4) (𝓝[≠] 0) (𝓝 (-1 / 720 : ℝ)) := by
  intro D cGal
  refine ⟨fun {z} hz hzlt ↦ ?_, fun {z} hden ↦ ?_, ?_⟩
  · have hz2 : z ^ 2 < 10 := by
      have hsq := (Real.lt_sqrt hz.le).1 hzlt; linarith
    have hnum : 0 < 72 * (10 - z ^ 2) := by linarith
    have hden : 0 < z ^ 4 - 72 * z ^ 2 + 720 := by
      have : z ^ 4 - 72 * z ^ 2 + 720 = (z ^ 2 - 12) * (z ^ 2 - 60) := by ring
      rw [this]; nlinarith
    have hD0 : D z ≠ 0 := by dsimp only [D]; positivity
    refine ⟨div_pos hnum hden, fun v q ↦ ?_⟩
    dsimp only [cGal]; set E := z ^ 4 - 72 * z ^ 2 + 720 with hE_def
    set Dz := D z with hDz_def
    have hE0 : E ≠ 0 := hden.ne'
    field_simp [hD0, hE0]; rw [hE_def, hDz_def]; dsimp only [D]; ring
  · dsimp only [cGal]; set E := z ^ 4 - 72 * z ^ 2 + 720 with hE_def
    field_simp [hden]; rw [hE_def]; ring
  · have h := tendsto_rat_at_zero (P := fun _ : ℝ ↦ (-1 : ℝ))
      (Q := fun z : ℝ ↦ z ^ 4 - 72 * z ^ 2 + 720) continuousAt_const (by fun_prop) (by norm_num)
    have hlim : (-1 : ℝ) / ((0 : ℝ) ^ 4 - 72 * 0 ^ 2 + 720) = -1 / 720 := by norm_num
    rw [hlim] at h
    refine h.congr' ?_
    have hnear : ∀ᶠ z : ℝ in 𝓝[≠] 0, z ^ 4 - 72 * z ^ 2 + 720 ≠ 0 := by
      have hc : ContinuousAt (fun z : ℝ ↦ z ^ 4 - 72 * z ^ 2 + 720) 0 := by fun_prop
      exact (hc.eventually_ne (by norm_num)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hnear] with z hz hden
    have hz0 : z ≠ 0 := hz; dsimp only [cGal]
    set E := z ^ 4 - 72 * z ^ 2 + 720 with hE_def
    field_simp [hz0, hden]; rw [hE_def]; ring

private theorem modifiedEnergy_allTime_energy_bound
    {c : ℝ} (hc : 0 < c) {v q : ℕ → ℝ}
    (hstep : ∀ k : ℕ, v (k + 1) ^ 2 + c * q (k + 1) ^ 2 = v k ^ 2 + c * q k ^ 2) :
    let E₀ := v 0 ^ 2 + c * q 0 ^ 2
    (∀ k : ℕ, v k ^ 2 + c * q k ^ 2 = E₀) ∧
      ∀ k : ℕ, |(v k ^ 2 + q k ^ 2) - (v 0 ^ 2 + q 0 ^ 2)| ≤ |c - 1| * (E₀ / min 1 c) := by
  intro E₀
  have hcons : ∀ k : ℕ, v k ^ 2 + c * q k ^ 2 = E₀ := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [hstep k, ih]
  refine ⟨hcons, fun k ↦ ?_⟩
  have hmin_pos : 0 < min 1 c := lt_min zero_lt_one hc
  have hq_le : ∀ j : ℕ, q j ^ 2 ≤ E₀ / min 1 c := by
    intro j
    have hj : c * q j ^ 2 ≤ E₀ := by
      have hv : (0 : ℝ) ≤ v j ^ 2 := sq_nonneg _
      linarith [hcons j]
    have hmul : min 1 c * q j ^ 2 ≤ c * q j ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right 1 c) (sq_nonneg _)
    rw [le_div_iff₀ hmin_pos]
    linarith
  have habs_q : |q k ^ 2 - q 0 ^ 2| ≤ E₀ / min 1 c := by
    rw [abs_le]
    have hk0 : (0 : ℝ) ≤ q k ^ 2 := sq_nonneg _
    have h00 : (0 : ℝ) ≤ q 0 ^ 2 := sq_nonneg _
    exact ⟨by linarith [hq_le 0], by linarith [hq_le k]⟩
  have hdiff : (v k ^ 2 + q k ^ 2) - (v 0 ^ 2 + q 0 ^ 2) = (1 - c) * (q k ^ 2 - q 0 ^ 2) := by
    have hk := hcons k
    dsimp only [E₀] at hk
    linarith
  rw [hdiff, abs_mul, abs_sub_comm 1 c]
  exact mul_le_mul_of_nonneg_left habs_q (abs_nonneg _)

/-- **All-time modified-energy conservation and uniform `O(z^2)` physical-energy error bound for
the one-step variational integrator**: along any multi-step harmonic-oscillator trajectory with
`0 < z < √(28/3)`, the modified energy `v k ^ 2 + cVar * q k ^ 2` is conserved for all `k : ℕ`,
and the physical energy drift is uniformly bounded by `|cVar - 1| * (E₀ / min 1 cVar) = O(z^2)`. -/
theorem oneStepVariational_allTime_energy_bound
    {z : ℝ} (hz : 0 < z) (hzlt : z < Real.sqrt (28 / 3)) {v q : ℕ → ℝ}
    (hstep : ∀ k : ℕ,
      let D := 2 * z ^ 4 + 18 * z ^ 2 + 420
      v (k + 1) = ((7 * z ^ 4 - 192 * z ^ 2 + 420) / D) * v k +
        (15 * z * (3 * z ^ 2 - 28) / D) * q k ∧
      q (k + 1) = (z * (z ^ 4 - 52 * z ^ 2 + 420) / D) * v k +
        ((7 * z ^ 4 - 192 * z ^ 2 + 420) / D) * q k) :
    let cVar := 15 * (28 - 3 * z ^ 2) / (z ^ 4 - 52 * z ^ 2 + 420)
    let E₀ := v 0 ^ 2 + cVar * q 0 ^ 2
    (∀ k : ℕ, v k ^ 2 + cVar * q k ^ 2 = E₀) ∧
      ∀ k : ℕ, |(v k ^ 2 + q k ^ 2) - (v 0 ^ 2 + q 0 ^ 2)| ≤ |cVar - 1| * (E₀ / min 1 cVar) := by
  obtain ⟨hc, hinv⟩ := oneStepVariational_modifiedEnergy_order_two.1 hz hzlt
  refine modifiedEnergy_allTime_energy_bound hc fun k ↦ ?_
  obtain ⟨hv, hq⟩ := hstep k
  rw [hv, hq]
  exact hinv (v k) (q k)

/-- **All-time modified-energy conservation and uniform `O(z^4)` physical-energy error bound for
the one-step Petrov–Galerkin integrator**: along any multi-step harmonic-oscillator trajectory with
`0 < z < √10`, the modified energy `v k ^ 2 + cGal * q k ^ 2` is conserved for all `k : ℕ`, and
the physical energy drift is uniformly bounded by `|cGal - 1| * (E₀ / min 1 cGal) = O(z^4)`. -/
theorem oneStepGalerkin_allTime_energy_bound
    {z : ℝ} (hz : 0 < z) (hzlt : z < Real.sqrt 10) {v q : ℕ → ℝ}
    (hstep : ∀ k : ℕ,
      let D := z ^ 4 + 16 * z ^ 2 + 240
      v (k + 1) = ((3 * z ^ 4 - 104 * z ^ 2 + 240) / D) * v k +
        (24 * z * (z ^ 2 - 10) / D) * q k ∧
      q (k + 1) = (z * (z ^ 4 - 72 * z ^ 2 + 720) / (3 * D)) * v k +
        ((3 * z ^ 4 - 104 * z ^ 2 + 240) / D) * q k) :
    let cGal := 72 * (10 - z ^ 2) / (z ^ 4 - 72 * z ^ 2 + 720)
    let E₀ := v 0 ^ 2 + cGal * q 0 ^ 2
    (∀ k : ℕ, v k ^ 2 + cGal * q k ^ 2 = E₀) ∧
      ∀ k : ℕ, |(v k ^ 2 + q k ^ 2) - (v 0 ^ 2 + q 0 ^ 2)| ≤ |cGal - 1| * (E₀ / min 1 cGal) := by
  obtain ⟨hc, hinv⟩ := oneStepGalerkin_modifiedEnergy_order_four.1 hz hzlt
  refine modifiedEnergy_allTime_energy_bound hc fun k ↦ ?_
  obtain ⟨hv, hq⟩ := hstep k
  rw [hv, hq]
  exact hinv (v k) (q k)
end DoubleWellAndOrder

/-! ### 2. Dissipative Duffing Oscillator (Subsection 5.2) -/

section DuffingOscillator

/-- Duffing potential $U(x) = \frac{1}{2}\alpha x^2 + \frac{1}{4}\beta x^4$. -/
@[expose] noncomputable def duffingPotential (α β x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * α * x ^ 2 + (1 / 4 : ℝ) * β * x ^ 4
theorem duffingPotential_def (α β x : ℝ) :
    duffingPotential α β x = (1 / 2 : ℝ) * α * x ^ 2 + (1 / 4 : ℝ) * β * x ^ 4 := rfl

/-- Duffing Lagrangian $L(x, \dot{x}) = \frac{1}{2}\dot{x}^2 - U(x)$. -/
@[expose] noncomputable def duffingLagrangian (α β : ℝ) (xv : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * xv.2 ^ 2 - duffingPotential α β xv.1
theorem duffingLagrangian_def (α β : ℝ) (xv : ℝ × ℝ) :
    duffingLagrangian α β xv = (1 / 2 : ℝ) * xv.2 ^ 2 - duffingPotential α β xv.1 := rfl
@[simp, grind =] theorem duffingLagrangian_apply (α β x v : ℝ) :
    duffingLagrangian α β (x, v) =
      (1 / 2 : ℝ) * v ^ 2 - ((1 / 2 : ℝ) * α * x ^ 2 + (1 / 4 : ℝ) * β * x ^ 4) := rfl

/-- Linear viscous damping force $f(x, \dot{x}) = -\delta \dot{x}$. -/
@[expose] def duffingForce (δ : ℝ) (xv : ℝ × ℝ) : ℝ := -δ * xv.2
theorem duffingForce_def (δ : ℝ) (xv : ℝ × ℝ) : duffingForce δ xv = -δ * xv.2 := rfl
@[simp, grind =] theorem duffingForce_apply (δ x v : ℝ) : duffingForce δ (x, v) = -δ * v := rfl

/-- Forced Duffing ODE residual $\ddot{x} + \delta \dot{x} + \alpha x + \beta x^3$. -/
@[expose] def duffingResidual (δ α β x x' x'' : ℝ) : ℝ := x'' + δ * x' + α * x + β * x ^ 3
theorem duffingResidual_def (δ α β x x' x'' : ℝ) :
    duffingResidual δ α β x x' x'' = x'' + δ * x' + α * x + β * x ^ 3 := rfl

/-- Duffing mechanical energy $E(x, \dot{x}) = \frac{1}{2}\dot{x}^2 + U(x)$. -/
@[expose] noncomputable def duffingEnergy (α β : ℝ) (xv : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * xv.2 ^ 2 + duffingPotential α β xv.1
theorem duffingEnergy_def (α β : ℝ) (xv : ℝ × ℝ) :
    duffingEnergy α β xv = (1 / 2 : ℝ) * xv.2 ^ 2 + duffingPotential α β xv.1 := rfl

private theorem hasDerivAt_duffingPotential (α β x : ℝ) :
    HasDerivAt (duffingPotential α β) (α * x + β * x ^ 3) x :=
  (((hasDerivAt_pow 2 x).const_mul ((1 / 2 : ℝ) * α)).fun_add
    ((hasDerivAt_pow 4 x).const_mul ((1 / 4 : ℝ) * β))).congr_deriv (by ring)

/-- Exact forced Euler–Lagrange characterization for the dissipative Duffing oscillator. -/
theorem forcedELFunctional_duffing_eq_zero_iff (δ α β : ℝ) {x : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hx' : DifferentiableAt ℝ (deriv x) t) :
    forcedELFunctional (duffingLagrangian α β) (duffingForce δ) x t = 0 ↔
      deriv (deriv x) t + δ * deriv x t + α * x t + β * (x t) ^ 3 = 0 := by
  have hL : duffingLagrangian α β =
      separableLagrangian (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (duffingPotential α β) := by
    ext ⟨q, v⟩; simp [duffingLagrangian_def, separableLagrangian_def]
  have hU : HasFDerivAt (duffingPotential α β) (innerSL ℝ (α * x t + β * (x t) ^ 3)) (x t) :=
    (hasDerivAt_duffingPotential α β (x t)).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext_ring (by simp))
  rw [hL, forcedELFunctional_separableLagrangian_const_mass_eq_zero_iff
    (gradU := fun y ↦ α * y + β * y ^ 3) (duffingForce δ)
    (fun u w ↦ by simp [mul_comm]) hU hx hx']
  simp only [ContinuousLinearMap.id_apply, duffingForce_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exact instantaneous energy dissipation rate $\dot{E}(t) = -\delta \dot{x}(t)^2$. -/
theorem deriv_duffingEnergy_eq {δ α β : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hx' : DifferentiableAt ℝ (deriv x) t)
    (heq : deriv (deriv x) t + δ * deriv x t + α * x t + β * (x t) ^ 3 = 0) :
    deriv (fun s ↦ duffingEnergy α β (x s, deriv x s)) t = -δ * (deriv x t) ^ 2 := by
  have hd : HasDerivAt (fun s ↦ duffingEnergy α β (x s, deriv x s))
      (deriv x t * (deriv (deriv x) t + α * x t + β * (x t) ^ 3)) t := by
    have hkin : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (deriv x s) ^ 2)
        (deriv x t * deriv (deriv x) t) t :=
      ((hx'.hasDerivAt.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have hpot := (hasDerivAt_duffingPotential α β (x t)).comp t hx.hasDerivAt
    exact (hkin.fun_add hpot).congr_deriv (by ring)
  have hacc : deriv (deriv x) t + α * x t + β * (x t) ^ 3 = -δ * deriv x t := by linarith
  rw [hd.deriv, hacc]; ring

/-- Exact integral energy dissipation balance on `[ti, tf]`. -/
theorem duffingEnergy_sub_eq_neg_mul_integral {δ α β ti tf : ℝ} {x : ℝ → ℝ}
    (hx : ∀ t ∈ uIcc ti tf, DifferentiableAt ℝ x t)
    (hx' : ∀ t ∈ uIcc ti tf, DifferentiableAt ℝ (deriv x) t)
    (hxc : ContinuousOn (deriv x) (uIcc ti tf))
    (heq : ∀ t ∈ uIcc ti tf, deriv (deriv x) t + δ * deriv x t + α * x t + β * (x t) ^ 3 = 0) :
    duffingEnergy α β (x tf, deriv x tf) - duffingEnergy α β (x ti, deriv x ti) =
      -δ * ∫ t in ti..tf, (deriv x t) ^ 2 := by
  have hd : ∀ t ∈ uIcc ti tf, HasDerivAt (fun s ↦ duffingEnergy α β (x s, deriv x s))
      (-δ * (deriv x t) ^ 2) t := fun t ht ↦ by
    have h1 := ((hx' t ht).pow 2).const_mul (1 / 2 : ℝ)
    have h2 := ((hasDerivAt_duffingPotential α β (x t)).comp t (hx t ht).hasDerivAt)
      |>.differentiableAt
    rw [← deriv_duffingEnergy_eq (hx t ht) (hx' t ht) (heq t ht)]
    exact (h1.add h2).hasDerivAt
  have hint : IntervalIntegrable (fun t ↦ -δ * (deriv x t) ^ 2) volume ti tf :=
    (continuousOn_const.mul (hxc.pow 2)).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]

/-- Energy monotonically decays for `0 ≤ δ` and `ti ≤ tf`, with steeper dissipation for larger
`δ`. -/
theorem duffingEnergy_decay_le {δ₁ δ₂ α β ti tf : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₁₂ : δ₁ ≤ δ₂)
    (hti : ti ≤ tf) {x : ℝ → ℝ} (hx : ∀ t ∈ uIcc ti tf, DifferentiableAt ℝ x t)
    (hx' : ∀ t ∈ uIcc ti tf, DifferentiableAt ℝ (deriv x) t)
    (hxc : ContinuousOn (deriv x) (uIcc ti tf))
    (heq : ∀ t ∈ uIcc ti tf, deriv (deriv x) t + δ₁ * deriv x t + α * x t + β * (x t) ^ 3 = 0) :
    duffingEnergy α β (x tf, deriv x tf) ≤ duffingEnergy α β (x ti, deriv x ti) ∧
      -δ₂ * ∫ t in ti..tf, (deriv x t) ^ 2 ≤
        duffingEnergy α β (x tf, deriv x tf) - duffingEnergy α β (x ti, deriv x ti) := by
  have hbal := duffingEnergy_sub_eq_neg_mul_integral hx hx' hxc heq
  have hint_nonneg : 0 ≤ ∫ t in ti..tf, (deriv x t) ^ 2 :=
    intervalIntegral.integral_nonneg hti fun _ _ ↦ sq_nonneg _
  rw [hbal]; exact ⟨by nlinarith, by nlinarith⟩

/-- At `(α, β) = (-1, 2)`, `duffingLagrangian` coincides with the unit-mass double-well
Lagrangian. -/
theorem duffingLagrangian_doubleWell_eq : duffingLagrangian (-1) 2 = doubleWellLagrangian 1 := by
  ext ⟨q, v⟩; simp [duffingLagrangian_apply, doubleWellLagrangian_apply]; ring

/-- Equilibrium contrast between `(α, β) = (1, 1 / 2)` (single-well with unique critical point
`x = 0`) and `(α, β) = (-1, 2)` (double-well with critical points `{0, ± 1 / √2}`). -/
theorem duffingPotential_prose_vs_caption_equilibria :
    (∀ x : ℝ, deriv (duffingPotential 1 (1 / 2)) x = 0 ↔ x = 0) ∧
      (∀ x : ℝ, deriv (duffingPotential (-1) 2) x = 0 ↔
        x = 0 ∨ x = 1 / Real.sqrt 2 ∨ x = -(1 / Real.sqrt 2)) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [(hasDerivAt_duffingPotential 1 (1 / 2) x).deriv]
    have hfac : 1 * x + (1 / 2 : ℝ) * x ^ 3 = x * (1 + (1 / 2 : ℝ) * x ^ 2) := by ring
    have hpos : (1 : ℝ) + (1 / 2 : ℝ) * x ^ 2 ≠ 0 := by positivity
    rw [hfac, mul_eq_zero]; exact ⟨fun h ↦ h.resolve_right hpos, Or.inl⟩
  · have hpot : duffingPotential (-1) 2 = doubleWellPotential := by
      ext y; rw [duffingPotential_def, doubleWellPotential_def]; ring
    rw [hpot]; exact deriv_doubleWellPotential_eq_zero_iff x

/-- Exact closed-form left velocity discrete damping force `g_d^-` for `duffingForce δ`. -/
theorem oneStepVelForceMinus_duffingForce (δ : ℝ) {dt : ℝ} (hdt : dt ≠ 0) (q₀ v₀ q₁ v₁ : ℝ) :
    oneStepVelForceMinus (duffingForce δ) dt q₀ v₀ q₁ v₁ =
      -δ * ((dt / 10) * (q₁ - q₀) - (dt ^ 2 / 60) * v₁) := by
  rw [oneStepVelForceMinus_def]
  let c : ℕ → ℝ := fun
    | 0 => 0 | 1 => dt * v₀
    | 2 => -6 * q₀ - 6 * dt * v₀ + 6 * q₁ - 2 * dt * v₁
    | 3 => 18 * q₀ + 12 * dt * v₀ - 18 * q₁ + 7 * dt * v₁
    | 4 => -18 * q₀ - 10 * dt * v₀ + 18 * q₁ - 8 * dt * v₁
    | _ => 6 * q₀ + 3 * dt * v₀ - 6 * q₁ + 3 * dt * v₁
  have heq : (fun t ↦ cubicHermiteN2 dt t • duffingForce δ
      (panelCubicHermite dt q₀ v₀ q₁ v₁ t, deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t)) =
      fun t ↦ -δ * ∑ k ∈ Finset.range 6, c k * (t / dt) ^ k := by
    ext t; simp only [smul_eq_mul, duffingForce_apply, cubicHermiteN2_def]
    rw [deriv_panelCubicHermite hdt]
    simp only [smul_eq_mul, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c]
    field_simp [hdt]; ring
  rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun _ _ ↦
    Continuous.intervalIntegrable (by fun_prop) 0 dt]
  simp_rw [intervalIntegral.integral_const_mul, integral_unit_pow_ex _ hdt]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c]; ring

/-- Exact closed-form right velocity discrete damping force `g_d^+` for `duffingForce δ`. -/
theorem oneStepVelForcePlus_duffingForce (δ : ℝ) {dt : ℝ} (hdt : dt ≠ 0) (q₀ v₀ q₁ v₁ : ℝ) :
    oneStepVelForcePlus (duffingForce δ) dt q₀ v₀ q₁ v₁ =
      -δ * ((dt / 10) * (q₀ - q₁) + (dt ^ 2 / 60) * v₀) := by
  rw [oneStepVelForcePlus_def]
  let c : ℕ → ℝ := fun
    | 0 => 0 | 1 => 0 | 2 => -dt * v₀
    | 3 => 6 * q₀ + 5 * dt * v₀ - 6 * q₁ + 2 * dt * v₁
    | 4 => -12 * q₀ - 7 * dt * v₀ + 12 * q₁ - 5 * dt * v₁
    | _ => 6 * q₀ + 3 * dt * v₀ - 6 * q₁ + 3 * dt * v₁
  have heq : (fun t ↦ cubicHermiteN4 dt t • duffingForce δ
      (panelCubicHermite dt q₀ v₀ q₁ v₁ t, deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t)) =
      fun t ↦ -δ * ∑ k ∈ Finset.range 6, c k * (t / dt) ^ k := by
    ext t; simp only [smul_eq_mul, duffingForce_apply, cubicHermiteN4_def]
    rw [deriv_panelCubicHermite hdt]
    simp only [smul_eq_mul, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c]
    field_simp [hdt]; ring
  rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun _ _ ↦
    Continuous.intervalIntegrable (by fun_prop) 0 dt]
  simp_rw [intervalIntegral.integral_const_mul, integral_unit_pow_ex _ hdt]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c]; ring

/-- Non-degenerate instantiation of both `IsScalarOneStepVariationalStep` and
`IsScalarOneStepGalerkinStep` on dissipative double-well Duffing oscillators (`δ > 0, α < 0,
β > 0`) along the non-constant motion `(0, 0) ↦ (1, 2)` on `[0, 1]`. -/
theorem duffing_variational_and_galerkin_instantiation :
    IsScalarOneStepVariationalStep (duffingLagrangian (-31 / 2) (153 / 5))
        (duffingForce (1 / 10)) 1 0 0 1 2 ∧
      IsScalarOneStepGalerkinStep (duffingResidual (3 / 10) (-39 / 2) (147 / 5)) 1 0 0 1 2 := by
  have hqd : panelCubicHermite 1 (0 : ℝ) 0 1 2 = fun t ↦ t ^ 2 := by
    ext t; simp [panelCubicHermite_def, cubicHermiteN1_def, cubicHermiteN2_def,
      cubicHermiteN3_def, cubicHermiteN4_def]; ring
  have hqd' : deriv (fun t : ℝ ↦ t ^ 2) = fun t ↦ 2 * t :=
    funext fun t ↦ ((hasDerivAt_pow 2 t).congr_deriv (by ring)).deriv
  have hqd'' : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2) = fun _ ↦ 2 := funext fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hqd']; simp
  constructor
  · have hL_c1 : ContDiff ℝ 1 (duffingLagrangian (-31 / 2) (153 / 5)) := by
      have h : duffingLagrangian (-31 / 2) (153 / 5) = fun p : ℝ × ℝ ↦
          (1 / 2 : ℝ) * p.2 ^ 2 -
            ((1 / 2 : ℝ) * (-31 / 2) * p.1 ^ 2 + (1 / 4 : ℝ) * (153 / 5) * p.1 ^ 4) := rfl
      rw [h]; fun_prop
    have hLx (x v : ℝ) : deriv (fun y ↦ duffingLagrangian (-31 / 2) (153 / 5) (y, v)) x =
        -((-31 / 2 : ℝ) * x + (153 / 5 : ℝ) * x ^ 3) :=
      ((hasDerivAt_const x ((1 / 2 : ℝ) * v ^ 2)).fun_sub
        (hasDerivAt_duffingPotential (-31 / 2) (153 / 5) x)).congr_deriv (by ring) |>.deriv
    have hLv (x v : ℝ) : deriv (fun w ↦ duffingLagrangian (-31 / 2) (153 / 5) (x, w)) v = v := by
      simp only [duffingLagrangian_def]
      exact (((hasDerivAt_pow 2 v).const_mul (1 / 2 : ℝ)).sub_const
        (duffingPotential (-31 / 2) (153 / 5) x)).congr_deriv (by ring) |>.deriv
    rw [isScalarOneStepVariationalStep_iff, deriv_oneStepDiscreteAction_v0 hL_c1,
      deriv_oneStepDiscreteAction_v1 hL_c1, oneStepVelForceMinus_duffingForce _ one_ne_zero,
      oneStepVelForcePlus_duffingForce _ one_ne_zero]
    simp_rw [hLx, hLv, hqd, hqd', deriv_cubicHermiteN2 one_ne_zero,
      deriv_cubicHermiteN4 one_ne_zero, cubicHermiteN2_def, cubicHermiteN4_def, div_one, one_mul]
    constructor
    · let c : ℕ → ℝ := fun
        | 0 => 0 | 1 => 2 | 2 => -8 | 3 => 6 + 31 / 2 | 4 => -31 | 5 => 31 / 2
        | 7 => -153 / 5 | 8 => 306 / 5 | 9 => -153 / 5 | _ => 0
      have hi : (fun t : ℝ ↦ (t ^ 3 - 2 * t ^ 2 + t) * -(-31 / 2 * t ^ 2 + 153 / 5 * (t ^ 2) ^ 3) +
          (3 * t ^ 2 - 4 * t + 1) * (2 * t)) = fun t ↦ ∑ k ∈ Finset.range 10, c k * t ^ k := by
        ext t; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c]
        ring
      rw [hi, integral_poly_sum_zero_one]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c]; norm_num
    · let c : ℕ → ℝ := fun
        | 0 => 0 | 1 => 0 | 2 => -4 | 3 => 6 | 4 => -31 / 2 | 5 => 31 / 2
        | 8 => 153 / 5 | 9 => -153 / 5 | _ => 0
      have hi : (fun t : ℝ ↦ (t ^ 3 - t ^ 2) * -(-31 / 2 * t ^ 2 + 153 / 5 * (t ^ 2) ^ 3) +
          (3 * t ^ 2 - 2 * t) * (2 * t)) = fun t ↦ ∑ k ∈ Finset.range 10, c k * t ^ k := by
        ext t; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c]
        ring
      rw [hi, integral_poly_sum_zero_one]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c]; norm_num
  · rw [isScalarOneStepGalerkinStep_iff, hqd, hqd', hqd'']
    simp_rw [duffingResidual_def, div_one]
    constructor
    · let c : ℕ → ℝ := fun | 0 => 2 | 1 => 3 / 5 | 2 => -39 / 2 | 6 => 147 / 5 | _ => 0
      have hi : (fun t : ℝ ↦ (2 : ℝ) + 3 / 10 * (2 * t) + -39 / 2 * t ^ 2 + 147 / 5 * (t ^ 2) ^ 3) =
          fun t ↦ ∑ k ∈ Finset.range 7, c k * t ^ k := by
        ext t; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c]
        ring
      rw [hi, integral_poly_sum_zero_one]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c]; norm_num
    · let c : ℕ → ℝ := fun
        | 0 => -2 | 1 => 4 - 3 / 5 | 2 => 6 / 5 + 39 / 2 | 3 => -39 | 6 => -147 / 5
        | 7 => 294 / 5 | _ => 0
      have hi : (fun t : ℝ ↦ (2 * t - 1) * ((2 : ℝ) + 3 / 10 * (2 * t) + -39 / 2 * t ^ 2 +
          147 / 5 * (t ^ 2) ^ 3)) = fun t ↦ ∑ k ∈ Finset.range 8, c k * t ^ k := by
        ext t; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c]
        ring
      rw [hi, integral_poly_sum_zero_one]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c]; norm_num
end DuffingOscillator

end Papers.arxiv_2201_07327

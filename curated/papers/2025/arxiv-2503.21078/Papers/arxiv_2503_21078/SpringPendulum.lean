module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nedialko S. Nedialkov, John D. Pryce,
   "Sub-ODEs Simplify Taylor Series Algorithms for Ordinary Differential Equations",
   arXiv:2503.21078, https://arxiv.org/abs/2503.21078, DOI: https://doi.org/10.1137/24m1716161.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# Nonlinear Spring-Pendulum Mechanics, Euler–Lagrange Equations, and Equilibrium

Formalization of Section 4.3 (`\label{ss:springpend}`, `\label{eq:spendnl1a}`–`\label{eq:spendnl2}`)
of Nedialkov and Pryce (`arXiv:2503.21078v1`): strict convexity and stiffness asymptotics of the
nonlinear spring potential, polar Lagrangian mechanics and Euler–Lagrange equations (with disproof
of the omitted radial factor `r` in the prose gravity potential), reduction to the 4-state
first-order ODE system, and unique downward equilibrium strictly shorter than the Hooke rest length
`r_0 = a + m g / k`.

## Main declarations

* Spring potential & stiffness: `Papers.arxiv_2503_21078.springExtraTerm`,
  `Papers.arxiv_2503_21078.springAuxProfile`, `Papers.arxiv_2503_21078.springPotential`,
  `Papers.arxiv_2503_21078.strictConvexOn_springAuxProfile`,
  `Papers.arxiv_2503_21078.tendsto_stiffness_atTop`,
  `Papers.arxiv_2503_21078.tendsto_stiffness_atBot`.
* Polar Lagrangian & first-order reduction: `Papers.arxiv_2503_21078.gravPotential`,
  `Papers.arxiv_2503_21078.gravPotentialPrinted`,
  `Papers.arxiv_2503_21078.springPendKinetic`, `Papers.arxiv_2503_21078.springPendLagrangian`,
  `Papers.arxiv_2503_21078.springPendLagrangianPrinted`,
  `Papers.arxiv_2503_21078.deriv_r_springPendLagrangianPrinted_ne`,
  `Papers.arxiv_2503_21078.eulerLagrange_springPend_radial_iff`,
  `Papers.arxiv_2503_21078.eulerLagrange_springPend_angular_iff`,
  `Papers.arxiv_2503_21078.springPendFirstOrder`, `Papers.arxiv_2503_21078.hookeRestLength`,
  `Papers.arxiv_2503_21078.IsSpringPendSecondOrderSolOn`,
  `Papers.arxiv_2503_21078.IsSpringPendFirstOrderSolOn`,
  `Papers.arxiv_2503_21078.isSpringPendSecondOrderSolOn_iff_firstOrder`,
  `Papers.arxiv_2503_21078.existsUnique_springPend_downward_equilibrium`.

## Source correspondence

From `TaylorSeries.tex` (`arXiv:2503.21078v1`):

* `\label{ss:springpend}`, `\label{eq:spendnl1a}`–`\label{eq:spendnl2}`, and line 1718:
  `springExtraTerm`, `springAuxProfile`, `strictConvexOn_springExtraTerm`,
  `strictConvexOn_springAuxProfile`, `springAuxProfile_eq_zero_iff`, `springPotential`,
  `deriv_deriv_springPotential`, `tendsto_stiffness_atTop`, `tendsto_stiffness_atBot`,
  `springPendLagrangian`, `eulerLagrange_springPend_radial_iff`,
  `eulerLagrange_springPend_angular_iff`, `springPendFirstOrder`,
  `isSpringPendSecondOrderSolOn_iff_firstOrder`, `existsUnique_springPend_downward_equilibrium`,
  `springPendFirstOrder_hookeRestLength_ne_zero`.

## Formalization Notes

* `TaylorSeries.tex` line 1600 (`arXiv:2503.21078v1`): prose writes `V_{grav} = -m g \cos \theta`
  (omitting the radial coordinate `r`), whereas the Euler–Lagrange equations
  `\label{eq:spendnl1a}`–`\label{eq:spendnl1b}` require the true polar potential
  `V_{grav} = -m g r \cos \theta`; refuted in `deriv_r_springPendLagrangianPrinted_ne` and
  `springPendLagrangianPrinted_forces_ne`.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2503_21078

/-! ### Section 4.3: Nonlinear Spring Profile, Stiffness, and Asymptotics -/

section SpringProfile

/-- Extra exponential stiffening term `exp(-x) - 1 + x` added to the Hooke quadratic profile. -/
noncomputable def springExtraTerm (x : ℝ) : ℝ := Real.exp (-x) - 1 + x
theorem springExtraTerm_def (x : ℝ) : springExtraTerm x = Real.exp (-x) - 1 + x := rfl
@[simp, grind =] theorem springExtraTerm_zero : springExtraTerm 0 = 0 := by
  simp [springExtraTerm_def]
/-- Nonlinear spring profile `v(x) = (1 / 2) * x ^ 2 + exp(-x) - 1 + x`. -/
noncomputable def springAuxProfile (x : ℝ) : ℝ := (1 / 2 : ℝ) * x ^ 2 + Real.exp (-x) - 1 + x
theorem springAuxProfile_def (x : ℝ) :
    springAuxProfile x = (1 / 2 : ℝ) * x ^ 2 + Real.exp (-x) - 1 + x := rfl
@[simp, grind =] theorem springAuxProfile_zero : springAuxProfile 0 = 0 := by
  simp [springAuxProfile_def]
private lemma springAuxProfile_eq_add_springExtraTerm (x : ℝ) :
    springAuxProfile x = (1 / 2 : ℝ) * x ^ 2 + springExtraTerm x := by
  rw [springAuxProfile_def, springExtraTerm_def]; ring
/-- Derivative of `springExtraTerm` at `x` is `1 - exp(-x)`. -/
theorem hasDerivAt_springExtraTerm (x : ℝ) : HasDerivAt springExtraTerm (1 - Real.exp (-x)) x := by
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_id' x).neg.exp
  exact (((hexp.sub_const 1).add (hasDerivAt_id' x)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
@[simp, grind =] theorem deriv_springExtraTerm (x : ℝ) :
    deriv springExtraTerm x = 1 - Real.exp (-x) := (hasDerivAt_springExtraTerm x).deriv
/-- Derivative of `springAuxProfile` at `x` is `x + 1 - exp(-x)`. -/
theorem hasDerivAt_springAuxProfile (x : ℝ) :
    HasDerivAt springAuxProfile (x + 1 - Real.exp (-x)) x := by
  have hquad := ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  exact ((hquad.add (hasDerivAt_springExtraTerm x)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall springAuxProfile_eq_add_springExtraTerm)).congr_deriv (by ring)
@[simp, grind =] theorem deriv_springAuxProfile (x : ℝ) :
    deriv springAuxProfile x = x + 1 - Real.exp (-x) := (hasDerivAt_springAuxProfile x).deriv
private lemma hasDerivAt_deriv_springExtraTerm (x : ℝ) :
    HasDerivAt (deriv springExtraTerm) (Real.exp (-x)) x := by
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_id' x).neg.exp
  exact (((hasDerivAt_const x (1 : ℝ)).sub hexp).congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall deriv_springExtraTerm)
/-- Second derivative of `springAuxProfile` at `x` is `1 + exp(-x)`. -/
theorem hasDerivAt_deriv_springAuxProfile (x : ℝ) :
    HasDerivAt (deriv springAuxProfile) (1 + Real.exp (-x)) x := by
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_id' x).neg.exp
  have h1 := (hasDerivAt_id' x).add_const (1 : ℝ)
  exact ((h1.sub hexp).congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall deriv_springAuxProfile)
@[simp, grind =] theorem deriv_deriv_springAuxProfile (x : ℝ) :
    deriv (deriv springAuxProfile) x = 1 + Real.exp (-x) :=
  (hasDerivAt_deriv_springAuxProfile x).deriv
/-- Strict positivity `0 < 1 + exp(-x)` of the second derivative of `springAuxProfile`. -/
theorem deriv_deriv_springAuxProfile_pos (x : ℝ) : 0 < deriv (deriv springAuxProfile) x := by
  rw [deriv_deriv_springAuxProfile]; positivity
private lemma strictMono_deriv_springAuxProfile : StrictMono (deriv springAuxProfile) :=
  fun x y hxy ↦ by
    rw [deriv_springAuxProfile, deriv_springAuxProfile]
    linarith [Real.exp_strictMono (neg_lt_neg hxy)]
/-- `springExtraTerm` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_springExtraTerm : StrictConvexOn ℝ Set.univ springExtraTerm := by
  refine strictConvexOn_univ_of_deriv2_pos
    (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_springExtraTerm x).continuousAt) fun x ↦ ?_
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply,
    (hasDerivAt_deriv_springExtraTerm x).deriv]; exact Real.exp_pos (-x)
/-- `springAuxProfile` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_springAuxProfile : StrictConvexOn ℝ Set.univ springAuxProfile := by
  refine strictConvexOn_univ_of_deriv2_pos
    (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_springAuxProfile x).continuousAt)
    fun x ↦ ?_
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply]
  exact deriv_deriv_springAuxProfile_pos x
/-- Nonnegativity of `springAuxProfile` on `ℝ`. -/
theorem springAuxProfile_nonneg (x : ℝ) : 0 ≤ springAuxProfile x := by
  rw [springAuxProfile_def]; nlinarith [sq_nonneg x, Real.add_one_le_exp (-x)]
/-- `springAuxProfile x` vanishes if and only if `x = 0` (unique global minimum `0` at `0`). -/
@[simp, grind =] theorem springAuxProfile_eq_zero_iff (x : ℝ) :
    springAuxProfile x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, springAuxProfile_zero]⟩
  rw [springAuxProfile_def] at h
  exact sq_eq_zero_iff.mp (le_antisymm (by linarith [Real.add_one_le_exp (-x)]) (sq_nonneg x))
/-- Nonlinear spring potential energy `V_spr(r) = k * v(r - a)`. -/
noncomputable def springPotential (k a r : ℝ) : ℝ := k * springAuxProfile (r - a)
theorem springPotential_def (k a r : ℝ) :
    springPotential k a r = k * springAuxProfile (r - a) := rfl
@[simp, grind =] theorem springPotential_self (k a : ℝ) : springPotential k a a = 0 := by
  simp [springPotential_def]
/-- First derivative of `springPotential k a` with respect to `r`. -/
theorem hasDerivAt_springPotential (k a r : ℝ) :
    HasDerivAt (springPotential k a) (k * ((r - a) + 1 - Real.exp (-(r - a)))) r := by
  have hcomp := (hasDerivAt_springAuxProfile (r - a)).comp r ((hasDerivAt_id' r).sub_const a)
  rw [mul_one] at hcomp; exact hcomp.const_mul k
@[simp, grind =] theorem deriv_springPotential (k a r : ℝ) :
    deriv (springPotential k a) r = k * ((r - a) + 1 - Real.exp (-(r - a))) :=
  (hasDerivAt_springPotential k a r).deriv
/-- Second derivative (nonlinear spring stiffness `d²V_spr / dr²`) of `springPotential k a`. -/
theorem hasDerivAt_deriv_springPotential (k a r : ℝ) :
    HasDerivAt (deriv (springPotential k a)) (k * (1 + Real.exp (-(r - a)))) r := by
  have hcomp := (hasDerivAt_deriv_springAuxProfile (r - a)).comp r ((hasDerivAt_id' r).sub_const a)
  rw [mul_one] at hcomp
  exact (hcomp.const_mul k).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ by
    change deriv (springPotential k a) q = k * deriv springAuxProfile (q - a)
    rw [deriv_springPotential, deriv_springAuxProfile])
@[simp, grind =] theorem deriv_deriv_springPotential (k a r : ℝ) :
    deriv (deriv (springPotential k a)) r = k * (1 + Real.exp (-(r - a))) :=
  (hasDerivAt_deriv_springPotential k a r).deriv
/-- As `r → +∞`, the spring stiffness `d²V_spr / dr²` tends to the linear Hooke modulus `k`. -/
theorem tendsto_stiffness_atTop (k a : ℝ) :
    Filter.Tendsto (fun r ↦ deriv (deriv (springPotential k a)) r) Filter.atTop (𝓝 k) := by
  simp_rw [deriv_deriv_springPotential]
  have harg : Filter.Tendsto (fun r : ℝ ↦ -(r - a)) Filter.atTop Filter.atBot :=
    (Filter.tendsto_atBot_add_const_right Filter.atTop a Filter.tendsto_neg_atTop_atBot).congr
      fun r ↦ by ring
  simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add
    (Real.tendsto_exp_atBot.comp harg)).const_mul k)
/-- When `0 < k`, as `r → -∞` (compression), the spring stiffness `d²V_spr / dr²` tends to `+∞`. -/
theorem tendsto_stiffness_atBot {k : ℝ} (hk : 0 < k) (a : ℝ) :
    Filter.Tendsto (fun r ↦ deriv (deriv (springPotential k a)) r) Filter.atBot Filter.atTop := by
  simp_rw [deriv_deriv_springPotential]
  have harg : Filter.Tendsto (fun r : ℝ ↦ -(r - a)) Filter.atBot Filter.atTop :=
    (Filter.tendsto_atTop_add_const_right Filter.atBot a Filter.tendsto_neg_atBot_atTop).congr
      fun r ↦ by ring
  exact Filter.Tendsto.const_mul_atTop hk
    (Filter.tendsto_atTop_add_const_left _ 1 (Real.tendsto_exp_atTop.comp harg))

end SpringProfile

/-! ### Polar Lagrangian, Euler–Lagrange Equations, and Gravity Potential Erratum -/

section SpringPendLagrangian

/-- True polar gravitational potential energy `V_grav(r, θ) = -m * g * r * cos θ`. -/
noncomputable def gravPotential (m g r θ : ℝ) : ℝ := -m * g * r * Real.cos θ
theorem gravPotential_def (m g r θ : ℝ) : gravPotential m g r θ = -m * g * r * Real.cos θ := rfl
/-- Polar kinetic energy `T = (1 / 2) * m * (rdot ^ 2 + (r * θdot) ^ 2)`. -/
noncomputable def springPendKinetic (m r rdot θdot : ℝ) : ℝ :=
  (1 / 2 : ℝ) * m * (rdot ^ 2 + (r * θdot) ^ 2)
theorem springPendKinetic_def (m r rdot θdot : ℝ) :
    springPendKinetic m r rdot θdot = (1 / 2 : ℝ) * m * (rdot ^ 2 + (r * θdot) ^ 2) := rfl
/-- Polar Lagrangian `L = T - (V_spr + V_grav)` of the nonlinear spring-pendulum. -/
noncomputable def springPendLagrangian (k m g a r θ rdot θdot : ℝ) : ℝ :=
  springPendKinetic m r rdot θdot - (springPotential k a r + gravPotential m g r θ)
theorem springPendLagrangian_def (k m g a r θ rdot θdot : ℝ) :
    springPendLagrangian k m g a r θ rdot θdot =
      springPendKinetic m r rdot θdot - (springPotential k a r + gravPotential m g r θ) := rfl
/-- Generalized radial momentum `∂L / ∂rdot = m * rdot`. -/
@[simp] theorem deriv_rdot_springPendLagrangian (k m g a r θ rdot θdot : ℝ) :
    deriv (fun v ↦ springPendLagrangian k m g a r θ v θdot) rdot = m * rdot := by
  have hT : HasDerivAt (fun v : ℝ ↦ springPendKinetic m r v θdot) (m * rdot) rdot :=
    (((hasDerivAt_pow 2 rdot).add_const ((r * θdot) ^ 2)).const_mul
      ((1 / 2 : ℝ) * m)).congr_deriv (by ring)
  exact (hT.sub_const (springPotential k a r + gravPotential m g r θ)).deriv
/-- Generalized angular momentum `∂L / ∂θdot = m * r ^ 2 * θdot`. -/
@[simp] theorem deriv_thetadot_springPendLagrangian (k m g a r θ rdot θdot : ℝ) :
    deriv (fun ω ↦ springPendLagrangian k m g a r θ rdot ω) θdot = m * r ^ 2 * θdot := by
  have hT : HasDerivAt (fun ω : ℝ ↦ springPendKinetic m r rdot ω) (m * r ^ 2 * θdot) θdot :=
    (((((hasDerivAt_id' θdot).const_mul r).pow 2).const_add (rdot ^ 2)).const_mul
      ((1 / 2 : ℝ) * m)).congr_deriv (by ring)
  exact (hT.sub_const (springPotential k a r + gravPotential m g r θ)).deriv
/-- Generalized radial force `∂L / ∂r` matching the right-hand side of `eq:spendnl1a`. -/
@[simp] theorem deriv_r_springPendLagrangian (k m g a r θ rdot θdot : ℝ) :
    deriv (fun q ↦ springPendLagrangian k m g a q θ rdot θdot) r =
      m * r * θdot ^ 2 + m * g * Real.cos θ - k * ((r - a) + 1 - Real.exp (-(r - a))) := by
  have hT : HasDerivAt (fun q : ℝ ↦ springPendKinetic m q rdot θdot) (m * r * θdot ^ 2) r :=
    (((((hasDerivAt_id' r).mul_const θdot).pow 2).const_add (rdot ^ 2)).const_mul
      ((1 / 2 : ℝ) * m)).congr_deriv (by ring)
  have hG : HasDerivAt (fun q : ℝ ↦ gravPotential m g q θ) (-m * g * Real.cos θ) r :=
    (((hasDerivAt_id' r).const_mul (-m * g)).mul_const (Real.cos θ)).congr_deriv (by ring)
  have hL := (hT.sub ((hasDerivAt_springPotential k a r).add hG)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact (hL.congr_deriv (by ring)).deriv
/-- Generalized angular torque `∂L / ∂θ = -m * g * r * sin θ` matching `eq:spendnl1b`. -/
@[simp] theorem deriv_theta_springPendLagrangian (k m g a r θ rdot θdot : ℝ) :
    deriv (fun q ↦ springPendLagrangian k m g a r q rdot θdot) θ = -m * g * r * Real.sin θ := by
  have hG : HasDerivAt (fun q : ℝ ↦ gravPotential m g r q) (m * g * r * Real.sin θ) θ :=
    ((Real.hasDerivAt_cos θ).const_mul (-m * g * r)).congr_deriv (by ring)
  have hL := ((hasDerivAt_const θ (springPendKinetic m r rdot θdot)).sub
    (hG.const_add (springPotential k a r))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact (hL.congr_deriv (by ring)).deriv
/-- Radial Euler–Lagrange equation `(d/dt)(∂L/∂rdot) = ∂L/∂r` is equivalent to `eq:spendnl1a`. -/
theorem eulerLagrange_springPend_radial_iff (k m g a : ℝ) (r θ : ℝ → ℝ) (t : ℝ) :
    deriv (fun s ↦ deriv (fun v ↦ springPendLagrangian k m g a (r s) (θ s) v (deriv θ s))
        (deriv r s)) t =
      deriv (fun q ↦ springPendLagrangian k m g a q (θ t) (deriv r t) (deriv θ t)) (r t) ↔
    deriv (fun s ↦ m * deriv r s) t = m * r t * (deriv θ t) ^ 2 + m * g * Real.cos (θ t) -
      k * ((r t - a) + 1 - Real.exp (-(r t - a))) := by
  simp only [deriv_rdot_springPendLagrangian, deriv_r_springPendLagrangian]
/-- Angular Euler–Lagrange equation `(d/dt)(∂L/∂θdot) = ∂L/∂θ` is equivalent to `eq:spendnl1b`. -/
theorem eulerLagrange_springPend_angular_iff (k m g a : ℝ) (r θ : ℝ → ℝ) (t : ℝ) :
    deriv (fun s ↦ deriv (fun ω ↦ springPendLagrangian k m g a (r s) (θ s) (deriv r s) ω)
        (deriv θ s)) t =
      deriv (fun q ↦ springPendLagrangian k m g a (r t) q (deriv r t) (deriv θ t)) (θ t) ↔
    deriv (fun s ↦ m * (r s) ^ 2 * deriv θ s) t = -m * g * r t * Real.sin (θ t) := by
  simp only [deriv_thetadot_springPendLagrangian, deriv_theta_springPendLagrangian]
/-- Literal printed gravitational potential `-m * g * cos θ` (erroneously omitting `r`). -/
noncomputable def gravPotentialPrinted (m g θ : ℝ) : ℝ := -m * g * Real.cos θ
theorem gravPotentialPrinted_def (m g θ : ℝ) :
    gravPotentialPrinted m g θ = -m * g * Real.cos θ := rfl
/-- Lagrangian formed with the literal printed potential `gravPotentialPrinted` omitting `r`. -/
noncomputable def springPendLagrangianPrinted (k m g a r θ rdot θdot : ℝ) : ℝ :=
  springPendKinetic m r rdot θdot - (springPotential k a r + gravPotentialPrinted m g θ)
theorem springPendLagrangianPrinted_def (k m g a r θ rdot θdot : ℝ) :
    springPendLagrangianPrinted k m g a r θ rdot θdot =
      springPendKinetic m r rdot θdot - (springPotential k a r + gravPotentialPrinted m g θ) := rfl
/-- Radial derivative `∂L_printed / ∂r` omits `+m * g * cos θ`. -/
theorem deriv_r_springPendLagrangianPrinted (k m g a r θ rdot θdot : ℝ) :
    deriv (fun q ↦ springPendLagrangianPrinted k m g a q θ rdot θdot) r =
      m * r * θdot ^ 2 - k * ((r - a) + 1 - Real.exp (-(r - a))) := by
  have hdiff : (fun q ↦ springPendLagrangianPrinted k m g a q θ rdot θdot) =
      fun q ↦ springPendLagrangian k m 0 a q θ rdot θdot - gravPotentialPrinted m g θ := by
    ext q; simp [springPendLagrangianPrinted_def, springPendLagrangian_def, gravPotential_def]; ring
  rw [hdiff, deriv_sub_const, deriv_r_springPendLagrangian]; ring
private lemma deriv_theta_springPendLagrangianPrinted (k m g a r θ rdot θdot : ℝ) :
    deriv (fun q ↦ springPendLagrangianPrinted k m g a r q rdot θdot) θ = -m * g * Real.sin θ := by
  have hG : HasDerivAt (fun q : ℝ ↦ gravPotentialPrinted m g q) (m * g * Real.sin θ) θ :=
    ((Real.hasDerivAt_cos θ).const_mul (-m * g)).congr_deriv (by ring)
  have hL := ((hasDerivAt_const θ (springPendKinetic m r rdot θdot)).sub
    (hG.const_add (springPotential k a r))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact (hL.congr_deriv (by ring)).deriv
/-- Erratum disproof (radial): whenever `m * g ≠ 0` and `cos θ ≠ 0`, `springPendLagrangianPrinted`
fails to produce the radial generalized force of `eq:spendnl1a`. -/
theorem deriv_r_springPendLagrangianPrinted_ne {m g θ : ℝ} (hmg : m * g ≠ 0)
    (hcos : Real.cos θ ≠ 0) (k a r rdot θdot : ℝ) :
    deriv (fun q ↦ springPendLagrangianPrinted k m g a q θ rdot θdot) r ≠
      deriv (fun q ↦ springPendLagrangian k m g a q θ rdot θdot) r := by
  rw [deriv_r_springPendLagrangianPrinted, deriv_r_springPendLagrangian]
  exact fun heq ↦ mul_ne_zero hmg hcos (by linarith)
/-- Erratum disproof (universal pair): whenever `m * g ≠ 0` and `r ≠ 1`, for every angle `θ`
the printed Lagrangian fails to match at least one generalized force `(∂L/∂r, ∂L/∂θ)`. -/
theorem springPendLagrangianPrinted_forces_ne {m g r : ℝ} (hmg : m * g ≠ 0) (hr : r ≠ 1)
    (k a θ rdot θdot : ℝ) :
    deriv (fun q ↦ springPendLagrangianPrinted k m g a q θ rdot θdot) r ≠
      deriv (fun q ↦ springPendLagrangian k m g a q θ rdot θdot) r ∨
    deriv (fun q ↦ springPendLagrangianPrinted k m g a r q rdot θdot) θ ≠
      deriv (fun q ↦ springPendLagrangian k m g a r q rdot θdot) θ := by
  by_cases hcos : Real.cos θ = 0
  · right; rw [deriv_theta_springPendLagrangianPrinted, deriv_theta_springPendLagrangian]
    have hsin_sq : Real.sin θ ^ 2 = 1 := by
      linarith [Real.sin_sq_add_cos_sq θ, show Real.cos θ ^ 2 = 0 by rw [hcos]; ring]
    have hsin : Real.sin θ ≠ 0 := fun hs ↦ by rw [hs] at hsin_sq; norm_num at hsin_sq
    exact fun heq ↦ mul_ne_zero (mul_ne_zero hmg hsin) (sub_ne_zero.mpr hr) (by linarith)
  · exact Or.inl (deriv_r_springPendLagrangianPrinted_ne hmg hcos k a r rdot θdot)

end SpringPendLagrangian

/-! ### First-Order 4-State Reduction (`eq:spendnl2`) and Nonlinear Downward Equilibrium -/

section FirstOrderAndEquilibrium

/-- Right-hand side of the 4-state first-order nonlinear spring-pendulum ODE (`eq:spendnl2`). -/
noncomputable def springPendFirstOrder (k m g a : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![y 1, y 0 * (y 3) ^ 2 + g * Real.cos (y 2) - (k / m) * ((y 0 - a) + 1 - Real.exp (-(y 0 - a))),
    y 3, (-g * Real.sin (y 2) - 2 * y 1 * y 3) / y 0]
theorem springPendFirstOrder_def (k m g a : ℝ) (y : Fin 4 → ℝ) :
    springPendFirstOrder k m g a y = ![y 1, y 0 * (y 3) ^ 2 + g * Real.cos (y 2) -
        (k / m) * ((y 0 - a) + 1 - Real.exp (-(y 0 - a))),
      y 3, (-g * Real.sin (y 2) - 2 * y 1 * y 3) / y 0] := rfl
@[simp, grind =] theorem springPendFirstOrder_zero (k m g a : ℝ) (y : Fin 4 → ℝ) :
    springPendFirstOrder k m g a y 0 = y 1 := rfl
@[simp, grind =] theorem springPendFirstOrder_one (k m g a : ℝ) (y : Fin 4 → ℝ) :
    springPendFirstOrder k m g a y 1 = y 0 * (y 3) ^ 2 + g * Real.cos (y 2) -
      (k / m) * ((y 0 - a) + 1 - Real.exp (-(y 0 - a))) := rfl
@[simp, grind =] theorem springPendFirstOrder_two (k m g a : ℝ) (y : Fin 4 → ℝ) :
    springPendFirstOrder k m g a y 2 = y 3 := rfl
@[simp, grind =] theorem springPendFirstOrder_three (k m g a : ℝ) (y : Fin 4 → ℝ) :
    springPendFirstOrder k m g a y 3 = (-g * Real.sin (y 2) - 2 * y 1 * y 3) / y 0 := rfl
/-- `(r, θ)` solves the second-order Euler–Lagrange equations `eq:spendnl1a`–`eq:spendnl1b`
on `U`. -/
def IsSpringPendSecondOrderSolOn (k m g a : ℝ) (r θ : ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∀ t ∈ U, deriv (fun s ↦ m * deriv r s) t = m * r t * (deriv θ t) ^ 2 + m * g * Real.cos (θ t) -
      k * ((r t - a) + 1 - Real.exp (-(r t - a))) ∧
    deriv (fun s ↦ m * (r s) ^ 2 * deriv θ s) t = -m * g * r t * Real.sin (θ t)
theorem isSpringPendSecondOrderSolOn_def (k m g a : ℝ) (r θ : ℝ → ℝ) (U : Set ℝ) :
    IsSpringPendSecondOrderSolOn k m g a r θ U = ∀ t ∈ U,
      deriv (fun s ↦ m * deriv r s) t = m * r t * (deriv θ t) ^ 2 + m * g * Real.cos (θ t) -
        k * ((r t - a) + 1 - Real.exp (-(r t - a))) ∧
      deriv (fun s ↦ m * (r s) ^ 2 * deriv θ s) t = -m * g * r t * Real.sin (θ t) := rfl
@[simp, grind =] theorem isSpringPendSecondOrderSolOn_iff {k m g a : ℝ} {r θ : ℝ → ℝ}
    {U : Set ℝ} : IsSpringPendSecondOrderSolOn k m g a r θ U ↔ ∀ t ∈ U,
      deriv (fun s ↦ m * deriv r s) t = m * r t * (deriv θ t) ^ 2 + m * g * Real.cos (θ t) -
        k * ((r t - a) + 1 - Real.exp (-(r t - a))) ∧
      deriv (fun s ↦ m * (r s) ^ 2 * deriv θ s) t = -m * g * r t * Real.sin (θ t) := Iff.rfl
/-- `y : ℝ → Fin 4 → ℝ` solves the first-order ODE `y' = springPendFirstOrder k m g a y` on `U`. -/
def IsSpringPendFirstOrderSolOn (k m g a : ℝ) (y : ℝ → Fin 4 → ℝ) (U : Set ℝ) : Prop :=
  ∀ t ∈ U, ∀ i : Fin 4, HasDerivAt (fun s ↦ y s i) (springPendFirstOrder k m g a (y t) i) t
theorem isSpringPendFirstOrderSolOn_def (k m g a : ℝ) (y : ℝ → Fin 4 → ℝ) (U : Set ℝ) :
    IsSpringPendFirstOrderSolOn k m g a y U = ∀ t ∈ U, ∀ i : Fin 4,
      HasDerivAt (fun s ↦ y s i) (springPendFirstOrder k m g a (y t) i) t := rfl
@[simp, grind =] theorem isSpringPendFirstOrderSolOn_iff {k m g a : ℝ} {y : ℝ → Fin 4 → ℝ}
    {U : Set ℝ} : IsSpringPendFirstOrderSolOn k m g a y U ↔ ∀ t ∈ U, ∀ i : Fin 4,
      HasDerivAt (fun s ↦ y s i) (springPendFirstOrder k m g a (y t) i) t := Iff.rfl
/-- Bidirectional equivalence between twice-differentiable solutions `(r, θ)` of
`eq:spendnl1a`–`eq:spendnl1b` (with `m ≠ 0` and `r t ≠ 0`) and first-order solutions
`![r, r', θ, θ']` of `eq:spendnl2`. -/
theorem isSpringPendSecondOrderSolOn_iff_firstOrder {k m g a : ℝ} {r θ : ℝ → ℝ} {U : Set ℝ}
    (hm : m ≠ 0) (hr0 : ∀ t ∈ U, r t ≠ 0)
    (hr : ∀ t ∈ U, DifferentiableAt ℝ r t) (hr' : ∀ t ∈ U, DifferentiableAt ℝ (deriv r) t)
    (hθ : ∀ t ∈ U, DifferentiableAt ℝ θ t) (hθ' : ∀ t ∈ U, DifferentiableAt ℝ (deriv θ) t) :
    IsSpringPendSecondOrderSolOn k m g a r θ U ↔
      IsSpringPendFirstOrderSolOn k m g a (fun t ↦ ![r t, deriv r t, θ t, deriv θ t]) U := by
  rw [isSpringPendSecondOrderSolOn_iff, isSpringPendFirstOrderSolOn_iff]
  refine forall₂_congr fun t ht ↦ ?_
  have hrt : r t ≠ 0 := hr0 t ht
  have hd_mr : deriv (fun s ↦ m * deriv r s) t = m * deriv (deriv r) t :=
    ((hr' t ht).hasDerivAt.const_mul m).deriv
  have hd_ang : deriv (fun s ↦ m * (r s) ^ 2 * deriv θ s) t =
      m * r t * (2 * deriv r t * deriv θ t + r t * deriv (deriv θ) t) := by
    have hrsq : HasDerivAt (fun s ↦ (r s) ^ 2) (2 * r t * deriv r t) t :=
      ((hr t ht).hasDerivAt.pow 2).congr_deriv (by ring)
    exact (((hrsq.mul (hθ' t ht).hasDerivAt).const_mul m).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by
        change m * (r s) ^ 2 * deriv θ s = m * ((r s) ^ 2 * deriv θ s); ring)).deriv.trans (by ring)
  rw [hd_mr, hd_ang]; constructor
  · rintro ⟨hrad, hang⟩ i; fin_cases i
    · simpa using (hr t ht).hasDerivAt
    · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, springPendFirstOrder_one, Matrix.head_cons, Matrix.tail_cons]
      have hdr_eq : deriv (deriv r) t = r t * (deriv θ t) ^ 2 + g * Real.cos (θ t) -
          (k / m) * ((r t - a) + 1 - Real.exp (-(r t - a))) :=
        mul_left_cancel₀ hm (hrad.trans (by field_simp [hm]))
      exact hdr_eq ▸ (hr' t ht).hasDerivAt
    · simpa using (hθ t ht).hasDerivAt
    · simp only [Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, springPendFirstOrder_three, Matrix.head_cons, Matrix.tail_cons]
      have hlin : 2 * deriv r t * deriv θ t + r t * deriv (deriv θ) t = -g * Real.sin (θ t) :=
        mul_left_cancel₀ (mul_ne_zero hm hrt) (by linarith)
      have hdθ_eq :
          deriv (deriv θ) t = (-g * Real.sin (θ t) - 2 * deriv r t * deriv θ t) / r t := by
        rw [eq_div_iff hrt]; linarith
      exact hdθ_eq ▸ (hθ' t ht).hasDerivAt
  · intro hfo
    have h1 := (hfo 1).deriv; have h3 := (hfo 3).deriv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, springPendFirstOrder_one, Matrix.head_cons, Matrix.tail_cons] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, springPendFirstOrder_three, Matrix.head_cons, Matrix.tail_cons] at h3
    refine ⟨by rw [h1]; field_simp [hm], ?_⟩
    have h3' := h3 ▸ div_mul_cancel₀ (-g * Real.sin (θ t) - 2 * deriv r t * deriv θ t) hrt
    calc m * r t * (2 * deriv r t * deriv θ t + r t * deriv (deriv θ) t)
        = m * r t * (2 * deriv r t * deriv θ t + deriv (deriv θ) t * r t) := by ring
      _ = -m * g * r t * Real.sin (θ t) := by rw [h3']; ring
/-- Conversely, any solution `y : ℝ → Fin 4 → ℝ` of `eq:spendnl2` on an open set `U`
(with `m ≠ 0` and `y t 0 ≠ 0`) projects to a solution `(fun t ↦ y t 0, fun t ↦ y t 2)` on `U`. -/
theorem IsSpringPendFirstOrderSolOn.to_secondOrder {k m g a : ℝ} {y : ℝ → Fin 4 → ℝ} {U : Set ℝ}
    (hsol : IsSpringPendFirstOrderSolOn k m g a y U) (hU : IsOpen U) (hm : m ≠ 0)
    (hy0 : ∀ t ∈ U, y t 0 ≠ 0) :
    IsSpringPendSecondOrderSolOn k m g a (fun t ↦ y t 0) (fun t ↦ y t 2) U := by
  rw [isSpringPendSecondOrderSolOn_iff]; intro t ht
  have hdr_ev : deriv (fun s ↦ y s 0) =ᶠ[𝓝 t] fun s ↦ y s 1 := by
    filter_upwards [hU.mem_nhds ht] with s hs; exact (hsol s hs 0).deriv
  have hdθ_ev : deriv (fun s ↦ y s 2) =ᶠ[𝓝 t] fun s ↦ y s 3 := by
    filter_upwards [hU.mem_nhds ht] with s hs; exact (hsol s hs 2).deriv
  have h1 := ((hsol t ht 1).congr_of_eventuallyEq hdr_ev).const_mul m
  have hrsq : HasDerivAt (fun s ↦ (y s 0) ^ 2) (2 * y t 0 * y t 1) t := by
    have hp := (hsol t ht 0).pow 2; rw [springPendFirstOrder_zero] at hp
    exact hp.congr_deriv (by ring)
  have hang_ev : (fun s ↦ m * (y s 0) ^ 2 * deriv (fun τ ↦ y τ 2) s) =ᶠ[𝓝 t]
      fun s ↦ m * ((y s 0) ^ 2 * y s 3) := by
    filter_upwards [hdθ_ev] with s hs; rw [hs, mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [(h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).deriv,
      springPendFirstOrder_one, hdθ_ev.eq_of_nhds]; field_simp [hm]
  · rw [(((hrsq.mul (hsol t ht 3)).const_mul m).congr_of_eventuallyEq hang_ev).deriv,
      springPendFirstOrder_three]
    have hdiv := div_mul_cancel₀ (-g * Real.sin (y t 2) - 2 * y t 1 * y t 3) (hy0 t ht)
    calc m * (2 * y t 0 * y t 1 * y t 3 + (y t 0) ^ 2 *
            ((-g * Real.sin (y t 2) - 2 * y t 1 * y t 3) / y t 0))
        = m * y t 0 * (2 * y t 1 * y t 3 +
            (-g * Real.sin (y t 2) - 2 * y t 1 * y t 3) / y t 0 * y t 0) := by ring
      _ = -m * g * y t 0 * Real.sin (y t 2) := by rw [hdiv]; ring
/-- Classic Hooke downward rest length `r₀ = a + m * g / k`. -/
noncomputable def hookeRestLength (k m g a : ℝ) : ℝ := a + m * g / k
theorem hookeRestLength_def (k m g a : ℝ) : hookeRestLength k m g a = a + m * g / k := rfl
private lemma springPendFirstOrder_downward_eq_zero_iff {k m : ℝ} (hk : k ≠ 0) (hm : m ≠ 0)
    (g a r : ℝ) : springPendFirstOrder k m g a ![r, 0, 0, 0] = 0 ↔
      (r - a) + 1 - Real.exp (-(r - a)) = m * g / k := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congr_fun h 1
    simp only [springPendFirstOrder_one, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.cos_zero, Pi.zero_apply] at h1
    field_simp [hk, hm] at h1 ⊢; linarith
  · ext i; fin_cases i
    · simp
    · simp only [Fin.mk_one, springPendFirstOrder_one, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.cos_zero, Pi.zero_apply]
      rw [h]; field_simp [hk, hm]; ring
    · simp
    · simp
/-- Existence and global uniqueness of the exact nonlinear downward equilibrium `r_eq`, which lies
strictly inside `(a, a + m * g / k)` when `0 < k`, `0 < m`, `0 < g`. -/
theorem existsUnique_springPend_downward_equilibrium {k m g : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hg : 0 < g) (a : ℝ) : ∃! r_eq : ℝ, springPendFirstOrder k m g a ![r_eq, 0, 0, 0] = 0 ∧
      r_eq ∈ Set.Ioo a (hookeRestLength k m g a) := by
  let c : ℝ := m * g / k
  have hc_pos : 0 < c := div_pos (mul_pos hm hg) hk
  let φ : ℝ → ℝ := fun r ↦ deriv springAuxProfile (r - a)
  have hφ_cont : Continuous φ :=
    (Continuous.sub (continuous_id.sub continuous_const |>.add continuous_const)
      (Real.continuous_exp.comp (continuous_id.sub continuous_const).neg)).congr fun r ↦
      (deriv_springAuxProfile (r - a)).symm
  have hφ_mono : StrictMono φ := fun r₁ r₂ hr ↦
    strictMono_deriv_springAuxProfile (sub_lt_sub_right hr a)
  have hφ_a : φ a = 0 := by simp [φ]
  have hφ_top : c < φ (a + c) := by
    have hexp_lt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc_pos)
    have hval : φ (a + c) = c + 1 - Real.exp (-c) := by simp [φ]
    linarith
  obtain ⟨r_eq, hr_Icc, hr_eq⟩ :=
    intermediate_value_Icc (by linarith : a ≤ a + c) hφ_cont.continuousOn ⟨by linarith, hφ_top.le⟩
  have hr_gt : a < r_eq := lt_of_le_of_ne hr_Icc.1 fun heq ↦ by rw [← heq, hφ_a] at hr_eq; linarith
  have hr_lt : r_eq < hookeRestLength k m g a := by
    rw [hookeRestLength_def]; exact lt_of_le_of_ne hr_Icc.2 fun heq ↦ by rw [heq] at hr_eq; linarith
  have hsol : springPendFirstOrder k m g a ![r_eq, 0, 0, 0] = 0 := by
    rw [springPendFirstOrder_downward_eq_zero_iff hk.ne' hm.ne']
    simpa [φ, deriv_springAuxProfile] using hr_eq
  refine ⟨r_eq, ⟨hsol, ⟨hr_gt, hr_lt⟩⟩, ?_⟩
  rintro r' ⟨hsol', -⟩
  have hr'_eq : φ r' = c := by
    simpa [φ, deriv_springAuxProfile] using
      (springPendFirstOrder_downward_eq_zero_iff hk.ne' hm.ne' g a r').mp hsol'
  exact hφ_mono.injective (hr'_eq.trans hr_eq.symm)
/-- At Hooke rest length `r₀ = a + m * g / k`, `![r₀, 0, 0, 0]` is not an equilibrium
(`k, m, g > 0`) because exponential stiffening makes the radial acceleration strictly negative. -/
theorem springPendFirstOrder_hookeRestLength_ne_zero {k m g : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hg : 0 < g) (a : ℝ) :
    springPendFirstOrder k m g a ![hookeRestLength k m g a, 0, 0, 0] 1 ≠ 0 := by
  have hexp : Real.exp (-(m * g / k)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (mul_pos hm hg) hk))
  have hkm : 0 < k / m := div_pos hk hm
  have hval : springPendFirstOrder k m g a ![hookeRestLength k m g a, 0, 0, 0] 1 =
      -(k / m) * (1 - Real.exp (-(m * g / k))) := by
    simp only [springPendFirstOrder_one, hookeRestLength_def, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Real.cos_zero, add_sub_cancel_left]
    field_simp [hk.ne', hm.ne']; ring
  rw [hval]; exact (by nlinarith : -(k / m) * (1 - Real.exp (-(m * g / k))) < 0).ne

end FirstOrderAndEquilibrium

end Papers.arxiv_2503_21078

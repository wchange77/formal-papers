module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khaled Hariz, Sina Ober-Blöbaum, Fernando
   Jimenez, "On Runge-Kutta convolution quadrature based fractional variational integrators",
   arXiv:2510.11082 (v1), https://arxiv.org/abs/2510.11082. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11082.FractionalCalculus

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Continuous Restricted Variational Principle and FEL Equations (Section 4.1)

Formalization of Section 4.1 ("Continuous Setting of Restricted Variational Principle") of
Belgacem, Ober-Blöbaum, and Jiménez (`arXiv:2510.11082v1`), proved under standard Lean axioms:
1. The augmented fractional Lagrangian `L^{(α)}` (`\label{GenerLag}`), conservative and fractional
   action parts `ℒ^{con}`, `ℒ^{fra}`, and total restricted action `ℒ = ℒ^{con} + ℒ^{fra}`
   (`\label{FracAction}`).
2. Continuous Fractional Euler–Lagrange (FEL) equations (`\label{ContFracDamp}`) on `(0, T)` and
   first variation of `restrictedFractionalAction`.
3. Callback-free Theorem 4.1 (`\label{ContTheo}`, `isStationary_restrictedAction_of_fel`):
   sufficiency of the FEL equations for stationarity of `restrictedAction` under all `C^1`
   restricted variations `(x + ε δx, y + ε δx)` vanishing at `0` and `T` for `0 < α < 1`.
4. Concrete damped harmonic oscillator non-vacuity witnesses
   (`exists_restrictedEulerLagrange_witness` and `exists_stationary_restrictedAction_witness`)
   at `α = 1 / 2`, `ρ = 2 > 0`, `T = 1`.

## Main declarations

* `Papers.«arxiv-2510.11082».augmentedFracLagrangian`
* `Papers.«arxiv-2510.11082».restrictedConservativeAction`
* `Papers.«arxiv-2510.11082».restrictedFractionalAction`
* `Papers.«arxiv-2510.11082».restrictedAction`
* `Papers.«arxiv-2510.11082».IsRestrictedEulerLagrange`
* `Papers.«arxiv-2510.11082».hasDerivAt_restrictedFractionalAction`
* `Papers.«arxiv-2510.11082».isStationary_restrictedAction_of_fel`
* `Papers.«arxiv-2510.11082».exists_restrictedEulerLagrange_witness`
* `Papers.«arxiv-2510.11082».exists_stationary_restrictedAction_witness`

## Source correspondence

Read against `main_RKCQ.tex` (`arXiv:2510.11082v1`), Section 4.1
(`\label{sec:restrectedCOV}`, lines 452–481):

* `\label{GenerLag}` (eq. `(29)`): `augmentedFracLagrangian`.
* `\label{FracAction}` (eq. `(30)`): `restrictedConservativeAction`, `restrictedFractionalAction`,
  `restrictedAction`.
* `\label{ContFracDamp}` (eqs. `(32a)`–`(32b)`): `IsRestrictedEulerLagrange`.
* `\label{ContTheo}` (Theorem 4.1): `hasDerivAt_restrictedFractionalAction`,
  `isStationary_restrictedAction_of_fel`.
-/

public section

namespace Papers.arxiv_2510_11082

open ContinuousLinearMap Filter Function MeasureTheory Set
open scoped ContDiff Interval InnerProductSpace Topology

/-! ### 1. Augmented Fractional Lagrangian, Restricted Action, and FEL Equations -/

section RestrictedVariationalDefs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Augmented fractional Lagrangian `L^{(α)}(x, y, v_x, v_y, d_x, d_y) = L(x, v_x) + L(y, v_y)
- ρ ⟪d_x, d_y⟫_ℝ` (`\label{GenerLag}`). -/
def augmentedFracLagrangian (L : E × E → ℝ) (ρ : ℝ)
    (x y vx vy dx dy : E) : ℝ :=
  L (x, vx) + L (y, vy) - ρ * ⟪dx, dy⟫_ℝ

/-- Unfolding lemma for `augmentedFracLagrangian`. -/
theorem augmentedFracLagrangian_def (L : E × E → ℝ) (ρ : ℝ)
    (x y vx vy dx dy : E) :
    augmentedFracLagrangian L ρ x y vx vy dx dy =
      L (x, vx) + L (y, vy) - ρ * ⟪dx, dy⟫_ℝ := by
  rw [augmentedFracLagrangian]

/-- Conservative part `ℒ^{con}(x, y) = ∫_0^T (L(x(t), x'(t)) + L(y(t), y'(t))) dt` of the
restricted action (`\label{FracAction}`). -/
noncomputable def restrictedConservativeAction (L : E × E → ℝ) (T : ℝ)
    (x y : ℝ → E) : ℝ :=
  autonomousAction L T x + autonomousAction L T y

/-- Unfolding lemma for `restrictedConservativeAction`. -/
theorem restrictedConservativeAction_def (L : E × E → ℝ) (T : ℝ) (x y : ℝ → E) :
    restrictedConservativeAction L T x y =
      autonomousAction L T x + autonomousAction L T y := by
  rw [restrictedConservativeAction]

/-- Fractional part `ℒ^{fra}(x, y) = -ρ ∫_0^T ⟪D^α_- x(t), D^α_+ y(t)⟫_ℝ dt` of the restricted
action (`\label{FracAction}`). -/
noncomputable def restrictedFractionalAction (n : ℕ) (α ρ T : ℝ) (x y : ℝ → E) : ℝ :=
  -ρ * ∫ t in (0 : ℝ)..T, ⟪leftFracDeriv n α x t, rightFracDeriv n α T y t⟫_ℝ

/-- Unfolding lemma for `restrictedFractionalAction`. -/
theorem restrictedFractionalAction_def (n : ℕ) (α ρ T : ℝ) (x y : ℝ → E) :
    restrictedFractionalAction n α ρ T x y =
      -ρ * ∫ t in (0 : ℝ)..T, ⟪leftFracDeriv n α x t, rightFracDeriv n α T y t⟫_ℝ := by
  rw [restrictedFractionalAction]

/-- Total restricted action `ℒ(x, y) = ℒ^{con}(x, y) + ℒ^{fra}(x, y)`. -/
noncomputable def restrictedAction (L : E × E → ℝ) (n : ℕ) (α ρ T : ℝ) (x y : ℝ → E) : ℝ :=
  restrictedConservativeAction L T x y + restrictedFractionalAction n α ρ T x y

/-- Unfolding lemma for `restrictedAction`. -/
theorem restrictedAction_def (L : E × E → ℝ) (n : ℕ) (α ρ T : ℝ) (x y : ℝ → E) :
    restrictedAction L n α ρ T x y =
      restrictedConservativeAction L T x y + restrictedFractionalAction n α ρ T x y := by
  rw [restrictedAction]

variable [CompleteSpace E]

/-- Continuous Fractional Euler–Lagrange (FEL) equations (`\label{ContFracDamp}`) on `(0, T)`:
1. `(d/dt)(∂L/∂v(x(t), x'(t))) - ∂L/∂q(x(t), x'(t)) = -ρ D^{(2α)}_- x(t)`,
2. `(d/dt)(∂L/∂v(y(t), y'(t))) - ∂L/∂q(y(t), y'(t)) = -ρ D^{(2α)}_+ y(t)`. -/
def IsRestrictedEulerLagrange (L : E × E → ℝ) (n2 : ℕ) (α ρ T : ℝ)
    (x y : ℝ → E) : Prop :=
  (∀ t ∈ Ioo 0 T,
    derivWithin (fun s ↦ lagrangianVelGrad L (x s, derivWithin x (Icc 0 T) s)) (Icc 0 T) t -
      lagrangianPosGrad L (x t, derivWithin x (Icc 0 T) t) =
      -ρ • leftFracDeriv n2 (2 * α) x t) ∧
  (∀ t ∈ Ioo 0 T,
    derivWithin (fun s ↦ lagrangianVelGrad L (y s, derivWithin y (Icc 0 T) s)) (Icc 0 T) t -
      lagrangianPosGrad L (y t, derivWithin y (Icc 0 T) t) =
      -ρ • rightFracDeriv n2 (2 * α) T y t)

/-- Unfolding lemma for `IsRestrictedEulerLagrange`. -/
theorem isRestrictedEulerLagrange_def (L : E × E → ℝ) (n2 : ℕ) (α ρ T : ℝ)
    (x y : ℝ → E) :
    IsRestrictedEulerLagrange L n2 α ρ T x y =
      ((∀ t ∈ Ioo 0 T,
        derivWithin (fun s ↦ lagrangianVelGrad L (x s, derivWithin x (Icc 0 T) s)) (Icc 0 T) t -
          lagrangianPosGrad L (x t, derivWithin x (Icc 0 T) t) =
          -ρ • leftFracDeriv n2 (2 * α) x t) ∧
      (∀ t ∈ Ioo 0 T,
        derivWithin (fun s ↦ lagrangianVelGrad L (y s, derivWithin y (Icc 0 T) s)) (Icc 0 T) t -
          lagrangianPosGrad L (y t, derivWithin y (Icc 0 T) t) =
          -ρ • rightFracDeriv n2 (2 * α) T y t)) := by
  rw [IsRestrictedEulerLagrange]

@[simp, grind =] theorem isRestrictedEulerLagrange_iff {L : E × E → ℝ} {n2 : ℕ} {α ρ T : ℝ}
    {x y : ℝ → E} :
    IsRestrictedEulerLagrange L n2 α ρ T x y ↔
      ((∀ t ∈ Ioo 0 T,
        derivWithin (fun s ↦ lagrangianVelGrad L (x s, derivWithin x (Icc 0 T) s)) (Icc 0 T) t -
          lagrangianPosGrad L (x t, derivWithin x (Icc 0 T) t) =
          -ρ • leftFracDeriv n2 (2 * α) x t) ∧
      (∀ t ∈ Ioo 0 T,
        derivWithin (fun s ↦ lagrangianVelGrad L (y s, derivWithin y (Icc 0 T) s)) (Icc 0 T) t -
          lagrangianPosGrad L (y t, derivWithin y (Icc 0 T) t) =
          -ρ • rightFracDeriv n2 (2 * α) T y t)) := by
  rw [isRestrictedEulerLagrange_def]

end RestrictedVariationalDefs

/-! ### 2. First Variation of the Fractional Action and Theorem 4.1 (`ContTheo`) -/

section RestrictedVariationalTheorem
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- First variation of `restrictedFractionalAction 1 α ρ T` along `(x + ε δx, y + ε δy)` for
`0 < α < 1`, `0 < T`, and `C^1([0, T])` curves `x, y, δx, δy`. -/
theorem hasDerivAt_restrictedFractionalAction {α ρ T : ℝ} {x y δx δy : ℝ → E}
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1)
    (hx : ContDiffOn ℝ 1 x (Icc 0 T)) (hy : ContDiffOn ℝ 1 y (Icc 0 T))
    (hδx : ContDiffOn ℝ 1 δx (Icc 0 T)) (hδy : ContDiffOn ℝ 1 δy (Icc 0 T)) :
    HasDerivAt
      (fun ε : ℝ ↦ restrictedFractionalAction 1 α ρ T
        (fun t ↦ x t + ε • δx t) (fun t ↦ y t + ε • δy t))
      (-ρ * ((∫ t in (0 : ℝ)..T, ⟪leftFracDeriv 1 α δx t, rightFracDeriv 1 α T y t⟫_ℝ) +
        ∫ t in (0 : ℝ)..T, ⟪leftFracDeriv 1 α x t, rightFracDeriv 1 α T δy t⟫_ℝ)) 0 := by
  have hint0 := intervalIntegrable_inner_leftFracDeriv_rightFracDeriv hT hα0 hα1 hx hy
  have hint1 := intervalIntegrable_inner_leftFracDeriv_rightFracDeriv hT hα0 hα1 hx hδy
  have hint2 := intervalIntegrable_inner_leftFracDeriv_rightFracDeriv hT hα0 hα1 hδx hy
  have hint3 := intervalIntegrable_inner_leftFracDeriv_rightFracDeriv hT hα0 hα1 hδx hδy
  have heq : (fun ε : ℝ ↦ restrictedFractionalAction 1 α ρ T
      (fun t ↦ x t + ε • δx t) (fun t ↦ y t + ε • δy t)) =
      fun ε : ℝ ↦ -ρ * ((∫ t in (0 : ℝ)..T, ⟪leftFracDeriv 1 α x t, rightFracDeriv 1 α T y t⟫_ℝ) +
        ε * ((∫ t in (0 : ℝ)..T, ⟪leftFracDeriv 1 α x t, rightFracDeriv 1 α T δy t⟫_ℝ) +
          ∫ t in (0 : ℝ)..T, ⟪leftFracDeriv 1 α δx t, rightFracDeriv 1 α T y t⟫_ℝ) +
        ε ^ 2 * ∫ t in (0 : ℝ)..T, ⟪leftFracDeriv 1 α δx t, rightFracDeriv 1 α T δy t⟫_ℝ) := by
    ext ε
    rw [restrictedFractionalAction_def]
    congr 1
    have hcongr : (∫ t in (0 : ℝ)..T,
        ⟪leftFracDeriv 1 α (fun s ↦ x s + ε • δx s) t,
          rightFracDeriv 1 α T (fun s ↦ y s + ε • δy s) t⟫_ℝ) =
        ∫ t in (0 : ℝ)..T, (⟪leftFracDeriv 1 α x t, rightFracDeriv 1 α T y t⟫_ℝ +
          ε * (⟪leftFracDeriv 1 α x t, rightFracDeriv 1 α T δy t⟫_ℝ +
            ⟪leftFracDeriv 1 α δx t, rightFracDeriv 1 α T y t⟫_ℝ) +
          ε ^ 2 * ⟪leftFracDeriv 1 α δx t, rightFracDeriv 1 α T δy t⟫_ℝ) := by
      rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [leftFracDeriv_one_add_smul hα1 ht hx hδx ε,
        rightFracDeriv_one_add_smul hα1 ht hy hδy ε,
        inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hcongr,
      intervalIntegral.integral_add (hint0.add ((hint1.add hint2).const_mul ε))
        (hint3.const_mul (ε ^ 2)),
      intervalIntegral.integral_add hint0 ((hint1.add hint2).const_mul ε),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul]
  rw [heq]
  set c0 : ℝ := ∫ t in (0 : ℝ)..T, ⟪leftFracDeriv 1 α x t, rightFracDeriv 1 α T y t⟫_ℝ
  set c1 : ℝ := (∫ t in (0 : ℝ)..T, ⟪leftFracDeriv 1 α x t, rightFracDeriv 1 α T δy t⟫_ℝ) +
    ∫ t in (0 : ℝ)..T, ⟪leftFracDeriv 1 α δx t, rightFracDeriv 1 α T y t⟫_ℝ
  set c2 : ℝ := ∫ t in (0 : ℝ)..T, ⟪leftFracDeriv 1 α δx t, rightFracDeriv 1 α T δy t⟫_ℝ
  have hd1 : HasDerivAt (fun ε : ℝ ↦ c0 + ε * c1) (1 * c1) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).mul_const c1).const_add c0
  have hd2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * c2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * c2) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).mul_const c2
  have hd : HasDerivAt (fun ε : ℝ ↦ c0 + ε * c1 + ε ^ 2 * c2)
      ((∫ t in (0 : ℝ)..T, ⟪leftFracDeriv 1 α δx t, rightFracDeriv 1 α T y t⟫_ℝ) +
        ∫ t in (0 : ℝ)..T, ⟪leftFracDeriv 1 α x t, rightFracDeriv 1 α T δy t⟫_ℝ) 0 :=
    (hd1.add hd2).congr_deriv (by dsimp only [c1]; ring)
  simpa using hd.const_mul (-ρ)

/-- **Theorem 4.1 (`ContTheo`, sufficiency of the Fractional Euler–Lagrange equations).**
For `0 < T`, `0 < α < 1`, `n2 - 1 ≤ 2 * α < n2`, a `C^2` autonomous Lagrangian `L`, and
`C^2([0, T])` curves `x, y` satisfying `IsRestrictedEulerLagrange L n2 α ρ T x y`, the
restricted action `restrictedAction L 1 α ρ T` is stationary at `(x, y)` under all `C^1([0, T])`
restricted variations `(x + ε δx, y + ε δx)` with `δx 0 = 0` and `δx T = 0`. -/
theorem isStationary_restrictedAction_of_fel
    {L : E × E → ℝ} {n2 : ℕ} {α ρ T : ℝ} {x y : ℝ → E}
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1)
    (hn2_pos : 1 ≤ n2) (hn2_lo : (n2 : ℝ) - 1 ≤ 2 * α) (hn2_hi : 2 * α < (n2 : ℝ))
    (hL : ContDiff ℝ 2 L) (hx : ContDiffOn ℝ 2 x (Icc 0 T)) (hy : ContDiffOn ℝ 2 y (Icc 0 T))
    (hfel : IsRestrictedEulerLagrange L n2 α ρ T x y) :
    ∀ δx : ℝ → E, ContDiffOn ℝ 1 δx (Icc 0 T) → δx 0 = 0 → δx T = 0 →
      HasDerivAt
        (fun ε : ℝ ↦ restrictedAction L 1 α ρ T
          (fun t ↦ x t + ε • δx t) (fun t ↦ y t + ε • δx t)) 0 0 := by
  intro δx hδ1 hδ0 hδT
  have hu := uniqueDiffOn_Icc hT
  have hL1 : ContDiff ℝ 1 L := hL.of_le one_le_two
  have hx1 : ContDiffOn ℝ 1 x (Icc 0 T) := hx.of_le one_le_two
  have hy1 : ContDiffOn ℝ 1 y (Icc 0 T) := hy.of_le one_le_two
  have hdx_act := hasDerivAt_autonomousAction hT hL1 hx1 hδ1
  have hdy_act := hasDerivAt_autonomousAction hT hL1 hy1 hδ1
  have hcon_act : HasDerivAt
      (fun ε : ℝ ↦ restrictedConservativeAction L T
        (fun t ↦ x t + ε • δx t) (fun t ↦ y t + ε • δx t))
      (TauCeti.firstVariation (fun p : ℝ × E × E ↦ lagrangianPosGrad L p.2)
        (fun p : ℝ × E × E ↦ lagrangianVelGrad L p.2) x δx 0 T +
       TauCeti.firstVariation (fun p : ℝ × E × E ↦ lagrangianPosGrad L p.2)
        (fun p : ℝ × E × E ↦ lagrangianVelGrad L p.2) y δx 0 T) 0 :=
    (hdx_act.add hdy_act).congr_of_eventuallyEq
      (Eventually.of_forall fun ε ↦ restrictedConservativeAction_def L T _ _)
  have hfrac_act := hasDerivAt_restrictedFractionalAction (ρ := ρ) hT hα0 hα1 hx1 hy1 hδ1 hδ1
  have htot : HasDerivAt
      (fun ε : ℝ ↦ restrictedAction L 1 α ρ T
        (fun t ↦ x t + ε • δx t) (fun t ↦ y t + ε • δx t))
      ((TauCeti.firstVariation (fun p : ℝ × E × E ↦ lagrangianPosGrad L p.2)
          (fun p : ℝ × E × E ↦ lagrangianVelGrad L p.2) x δx 0 T +
        TauCeti.firstVariation (fun p : ℝ × E × E ↦ lagrangianPosGrad L p.2)
          (fun p : ℝ × E × E ↦ lagrangianVelGrad L p.2) y δx 0 T) +
        (-ρ * ((∫ t in (0 : ℝ)..T, ⟪leftFracDeriv 1 α δx t, rightFracDeriv 1 α T y t⟫_ℝ) +
          ∫ t in (0 : ℝ)..T, ⟪leftFracDeriv 1 α x t, rightFracDeriv 1 α T δx t⟫_ℝ))) 0 :=
    (hcon_act.add hfrac_act).congr_of_eventuallyEq
      (Eventually.of_forall fun ε ↦ restrictedAction_def L 1 α ρ T _ _)
  refine htot.congr_deriv ?_
  · have hL_succ : ContDiff ℝ ((1 : ℕ) + 1) L := hL
    let Px : ℝ → E := fun t ↦ lagrangianVelGrad L (x t, derivWithin x (Icc 0 T) t)
    let Py : ℝ → E := fun t ↦ lagrangianVelGrad L (y t, derivWithin y (Icc 0 T) t)
    have hPx : ContDiffOn ℝ 1 Px (Icc 0 T) := (contDiff_lagrangianVelGrad hL_succ).comp_contDiffOn
      (hx1.prodMk (hx.derivWithin hu (by norm_num)))
    have hPy : ContDiffOn ℝ 1 Py (Icc 0 T) := (contDiff_lagrangianVelGrad hL_succ).comp_contDiffOn
      (hy1.prodMk (hy.derivWithin hu (by norm_num)))
    have hftc_ibp : ∀ P : ℝ → E, ContDiffOn ℝ 1 P (Icc 0 T) →
        (∫ t in (0 : ℝ)..T, ⟪P t, derivWithin δx (Icc 0 T) t⟫_ℝ) =
          -(∫ t in (0 : ℝ)..T, ⟪derivWithin P (Icc 0 T) t, δx t⟫_ℝ) := fun P hP ↦ by
      have hi1 : IntervalIntegrable (fun t ↦ ⟪derivWithin P (Icc 0 T) t, δx t⟫_ℝ) volume 0 T :=
        ((hP.continuousOn_derivWithin hu le_rfl).inner (𝕜 := ℝ)
          hδ1.continuousOn).intervalIntegrable_of_Icc hT.le
      have hi2 : IntervalIntegrable (fun t ↦ ⟪P t, derivWithin δx (Icc 0 T) t⟫_ℝ) volume 0 T :=
        (hP.continuousOn.inner (𝕜 := ℝ)
          (hδ1.continuousOn_derivWithin hu le_rfl)).intervalIntegrable_of_Icc hT.le
      have hstep : (∫ t in (0 : ℝ)..T, (⟪derivWithin P (Icc 0 T) t, δx t⟫_ℝ +
          ⟪P t, derivWithin δx (Icc 0 T) t⟫_ℝ)) = ⟪P T, δx T⟫_ℝ - ⟪P 0, δx 0⟫_ℝ := by
        have hfd1 := hP.differentiableOn one_ne_zero; have hfd2 := hδ1.differentiableOn one_ne_zero
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
          (hP.continuousOn.inner (𝕜 := ℝ) hδ1.continuousOn) (fun t ht ↦ ?_) (hi1.add hi2)
        simpa only [add_comm] using ((hfd1 t (Ioo_subset_Icc_self ht)).hasDerivWithinAt.inner ℝ
          (hfd2 t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      rw [hδ0, hδT, inner_zero_right, inner_zero_right, sub_self,
        intervalIntegral.integral_add hi1 hi2] at hstep
      linarith
    have hx_fv : TauCeti.firstVariation (fun p : ℝ × E × E ↦ lagrangianPosGrad L p.2)
        (fun p : ℝ × E × E ↦ lagrangianVelGrad L p.2) x δx 0 T =
        ∫ t in (0 : ℝ)..T, ⟪ρ • leftFracDeriv n2 (2 * α) x t, δx t⟫_ℝ := by
      rw [TauCeti.firstVariation_def]
      have hint_a : IntervalIntegrable
          (fun t ↦ ⟪lagrangianPosGrad L (x t, derivWithin x (Icc 0 T) t), δx t⟫_ℝ) volume 0 T :=
        (((continuous_lagrangianPosGrad hL1).comp_continuousOn
          (hx1.continuousOn.prodMk (hx1.continuousOn_derivWithin hu le_rfl))).inner
            hδ1.continuousOn).intervalIntegrable_of_Icc hT.le
      have hint_b : IntervalIntegrable (fun t ↦ ⟪Px t, derivWithin δx (Icc 0 T) t⟫_ℝ) volume 0 T :=
        (hPx.continuousOn.inner (hδ1.continuousOn_derivWithin hu le_rfl)).intervalIntegrable_of_Icc
          hT.le
      rw [intervalIntegral.integral_add hint_a hint_b, hftc_ibp Px hPx, ← sub_eq_add_neg,
        ← intervalIntegral.integral_sub hint_a
          ((hPx.continuousOn_derivWithin hu le_rfl).inner
            hδ1.continuousOn |>.intervalIntegrable_of_Icc hT.le),
        intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hfel1 := (isRestrictedEulerLagrange_iff.mp hfel).1 t ht
      have hneg : lagrangianPosGrad L (x t, derivWithin x (Icc 0 T) t) -
          derivWithin Px (Icc 0 T) t = ρ • leftFracDeriv n2 (2 * α) x t := by
        calc lagrangianPosGrad L (x t, derivWithin x (Icc 0 T) t) - derivWithin Px (Icc 0 T) t
            = -(derivWithin Px (Icc 0 T) t -
                lagrangianPosGrad L (x t, derivWithin x (Icc 0 T) t)) := by abel
          _ = -(-ρ • leftFracDeriv n2 (2 * α) x t) := by rw [hfel1]
          _ = ρ • leftFracDeriv n2 (2 * α) x t := by simp [neg_smul]
      rw [← inner_sub_left, hneg]
    have hy_fv : TauCeti.firstVariation (fun p : ℝ × E × E ↦ lagrangianPosGrad L p.2)
        (fun p : ℝ × E × E ↦ lagrangianVelGrad L p.2) y δx 0 T =
        ∫ t in (0 : ℝ)..T, ⟪δx t, ρ • rightFracDeriv n2 (2 * α) T y t⟫_ℝ := by
      rw [TauCeti.firstVariation_def]
      have hint_a : IntervalIntegrable
          (fun t ↦ ⟪lagrangianPosGrad L (y t, derivWithin y (Icc 0 T) t), δx t⟫_ℝ) volume 0 T :=
        (((continuous_lagrangianPosGrad hL1).comp_continuousOn
          (hy1.continuousOn.prodMk (hy1.continuousOn_derivWithin hu le_rfl))).inner
            hδ1.continuousOn).intervalIntegrable_of_Icc hT.le
      have hint_b : IntervalIntegrable (fun t ↦ ⟪Py t, derivWithin δx (Icc 0 T) t⟫_ℝ) volume 0 T :=
        (hPy.continuousOn.inner (hδ1.continuousOn_derivWithin hu le_rfl)).intervalIntegrable_of_Icc
          hT.le
      rw [intervalIntegral.integral_add hint_a hint_b, hftc_ibp Py hPy, ← sub_eq_add_neg,
        ← intervalIntegral.integral_sub hint_a
          ((hPy.continuousOn_derivWithin hu le_rfl).inner
            hδ1.continuousOn |>.intervalIntegrable_of_Icc hT.le),
        intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hfel2 := (isRestrictedEulerLagrange_iff.mp hfel).2 t ht
      have hneg : lagrangianPosGrad L (y t, derivWithin y (Icc 0 T) t) -
          derivWithin Py (Icc 0 T) t = ρ • rightFracDeriv n2 (2 * α) T y t := by
        calc lagrangianPosGrad L (y t, derivWithin y (Icc 0 T) t) - derivWithin Py (Icc 0 T) t
            = -(derivWithin Py (Icc 0 T) t -
                lagrangianPosGrad L (y t, derivWithin y (Icc 0 T) t)) := by abel
          _ = -(-ρ • rightFracDeriv n2 (2 * α) T y t) := by rw [hfel2]
          _ = ρ • rightFracDeriv n2 (2 * α) T y t := by simp [neg_smul]
      rw [← inner_sub_left, hneg, real_inner_comm]
    rw [hx_fv, hy_fv,
      integral_inner_leftFracDeriv_eq_rightFracDeriv hT hα0 hα1 hn2_pos hn2_lo hn2_hi
        hδ1 hδ0 hδT hy,
      integral_inner_rightFracDeriv_eq_leftFracDeriv hT hα0 hα1 hn2_pos hn2_lo hn2_hi
        hx hδ1 hδ0 hδT]
    simp only [real_inner_smul_left, real_inner_smul_right, intervalIntegral.integral_const_mul]
    ring

end RestrictedVariationalTheorem

/-! ### 3. Concrete Non-Vacuity Witnesses at Genuine Fractional Order `α = 1 / 2` -/

/-- Non-vacuity witness for `IsRestrictedEulerLagrange` at `α = 1 / 2`, `n2 = 2`, `ρ = 2 > 0`,
`T = 1` on `ℝ` for `L(q, v) = (1/2) v^2 + 2 q` with `x(t) = t - (1 - exp (-2 t)) / 2` and
`y(t) = x(1 - t)`, satisfying `x'' - 2 = -2 D^1_- x` and `y'' - 2 = -2 D^1_+ y` on `(0, 1)`. -/
theorem exists_restrictedEulerLagrange_witness :
    ∃ (L : ℝ × ℝ → ℝ) (ρ T : ℝ) (x y : ℝ → ℝ),
      0 < T ∧ 0 < ρ ∧ ContDiff ℝ 2 L ∧
      ContDiffOn ℝ 2 x (Icc 0 T) ∧ ContDiffOn ℝ 2 y (Icc 0 T) ∧
      IsRestrictedEulerLagrange L 2 (1 / 2) ρ T x y := by
  let L : ℝ × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * p.2 ^ 2 + 2 * p.1
  let x : ℝ → ℝ := fun t ↦ t - (1 - Real.exp (-2 * t)) / 2
  let y : ℝ → ℝ := fun t ↦ x (1 - t)
  have hu := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hL : ContDiff ℝ 2 L :=
    (contDiff_const.mul (contDiff_snd.pow 2)).add (contDiff_const.mul contDiff_fst)
  have hx : ContDiff ℝ 2 x :=
    contDiff_id.sub ((contDiff_const.sub
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).div_const 2)
  have hy : ContDiff ℝ 2 y := hx.comp (contDiff_const.sub contDiff_id)
  have hpos : ∀ p, lagrangianPosGrad L p = 2 := fun p ↦ by
    apply ext_inner_right ℝ; intro w; rw [inner_lagrangianPosGrad_left]
    have hd : HasDerivAt (fun q : ℝ ↦ (1 / 2 : ℝ) * p.2 ^ 2 + 2 * q) 2 p.1 := by
      simpa using ((hasDerivAt_id p.1).const_mul (2 : ℝ)).const_add ((1 / 2 : ℝ) * p.2 ^ 2)
    rw [show (fun q ↦ L (q, p.2)) = fun q : ℝ ↦ (1 / 2 : ℝ) * p.2 ^ 2 + 2 * q from rfl,
      hd.hasFDerivAt.fderiv]
    simp
  have hvel : ∀ p, lagrangianVelGrad L p = p.2 := fun p ↦ by
    apply ext_inner_right ℝ; intro w; rw [inner_lagrangianVelGrad_left]
    have hd : HasDerivAt (fun v : ℝ ↦ (1 / 2 : ℝ) * v ^ 2 + 2 * p.1) p.2 p.2 := by
      simpa using ((hasDerivAt_pow 2 p.2).const_mul (1 / 2 : ℝ)).add_const (2 * p.1)
    rw [show (fun w' ↦ L (p.1, w')) = fun v : ℝ ↦ (1 / 2 : ℝ) * v ^ 2 + 2 * p.1 from rfl,
      hd.hasFDerivAt.fderiv]
    simp
  have h_exp_neg2 : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t :=
    fun t ↦ (((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp).congr_deriv (by ring)
  have hx_hd : ∀ t : ℝ, HasDerivAt x (1 - Real.exp (-2 * t)) t := fun t ↦
    ((hasDerivAt_id' t).sub (((h_exp_neg2 t).const_sub 1).div_const 2)).congr_deriv (by ring)
  have hx' : ∀ t : ℝ, deriv x t = 1 - Real.exp (-2 * t) := fun t ↦ (hx_hd t).deriv
  have hx'_cd : ContDiff ℝ 2 (deriv x) := by
    rw [show deriv x = fun s ↦ 1 - Real.exp (-2 * s) from funext hx']
    exact contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hx'' : ∀ t : ℝ, deriv (deriv x) t = 2 * Real.exp (-2 * t) := fun t ↦ by
    rw [show deriv x = fun s ↦ 1 - Real.exp (-2 * s) from funext hx']
    exact ((h_exp_neg2 t).const_sub 1).deriv.trans (by ring)
  have hy_hd : ∀ t : ℝ, HasDerivAt y (-(1 - Real.exp (-2 * (1 - t)))) t := fun t ↦
    ((hx_hd (1 - t)).comp t ((hasDerivAt_id' t).const_sub 1)).congr_deriv (by ring)
  have hy' : ∀ t : ℝ, deriv y t = -(1 - Real.exp (-2 * (1 - t))) := fun t ↦ (hy_hd t).deriv
  have hy'_cd : ContDiff ℝ 2 (deriv y) := by
    rw [show deriv y = fun s ↦ -(1 - Real.exp (-2 * (1 - s))) from funext hy']
    exact (contDiff_const.sub (Real.contDiff_exp.comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id)))).neg
  have hy'' : ∀ t : ℝ, deriv (deriv y) t = 2 * Real.exp (-2 * (1 - t)) := fun t ↦ by
    rw [show deriv y = fun s ↦ -(1 - Real.exp (-2 * (1 - s))) from funext hy']
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * (1 - s)))
        (2 * Real.exp (-2 * (1 - t))) t :=
      ((((hasDerivAt_id' t).const_sub 1).const_mul (-2 : ℝ)).exp).congr_deriv (by ring)
    exact ((he.const_sub 1).neg).deriv.trans (by ring)
  refine ⟨L, 2, 1, x, y, zero_lt_one, zero_lt_two, hL, hx.contDiffOn, hy.contDiffOn, ?_⟩
  rw [isRestrictedEulerLagrange_iff]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    rw [hpos]
    have hdw_x : (fun s ↦ lagrangianVelGrad L (x s, derivWithin x (Icc 0 1) s)) =ᶠ[𝓝[Icc 0 1] t]
        deriv x := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [hvel, (hx.differentiable two_ne_zero s).derivWithin (hu s hs)]
    have hld := leftFracDeriv_nat (n := 1) hx.continuous.continuousOn ht
    rw [Nat.cast_one, iteratedDeriv_one] at hld
    rw [Filter.EventuallyEq.derivWithin_eq hdw_x (by
          rw [hvel, (hx.differentiable two_ne_zero t).derivWithin (hu t ht_icc)]),
        (hx'_cd.differentiable two_ne_zero t).derivWithin (hu t ht_icc),
        hx'', show (2 : ℝ) * (1 / 2 : ℝ) = (1 : ℝ) by norm_num, hld, hx', smul_eq_mul]
    ring
  · have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    rw [hpos]
    have hdw_y : (fun s ↦ lagrangianVelGrad L (y s, derivWithin y (Icc 0 1) s)) =ᶠ[𝓝[Icc 0 1] t]
        deriv y := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [hvel, (hy.differentiable two_ne_zero s).derivWithin (hu s hs)]
    have hrd := rightFracDeriv_nat (n := 1) hy.continuous.continuousOn ht
    rw [Nat.cast_one, iteratedDeriv_one, pow_one, neg_one_smul] at hrd
    rw [Filter.EventuallyEq.derivWithin_eq hdw_y (by
          rw [hvel, (hy.differentiable two_ne_zero t).derivWithin (hu t ht_icc)]),
        (hy'_cd.differentiable two_ne_zero t).derivWithin (hu t ht_icc),
        hy'', show (2 : ℝ) * (1 / 2 : ℝ) = (1 : ℝ) by norm_num, hrd, hy', smul_eq_mul]
    ring

/-- **Joint non-vacuity witness for Theorem 4.1 (`isStationary_restrictedAction_of_fel`).**
Demonstrates that all hypotheses of `isStationary_restrictedAction_of_fel` hold simultaneously
at genuine fractional order `α = 1 / 2 ∈ (0, 1)` with `n2 = 2` and positive damping `ρ = 2 > 0`,
yielding stationarity of `restrictedAction L 1 (1 / 2) 2 1` under all `C^1([0, 1])` restricted
variations vanishing at `0` and `1`. -/
theorem exists_stationary_restrictedAction_witness :
    ∃ (L : ℝ × ℝ → ℝ) (n2 : ℕ) (α ρ T : ℝ) (x y : ℝ → ℝ),
      0 < T ∧ 0 < α ∧ α < 1 ∧ 0 < ρ ∧
      1 ≤ n2 ∧ (n2 : ℝ) - 1 ≤ 2 * α ∧ 2 * α < (n2 : ℝ) ∧
      ContDiff ℝ 2 L ∧ ContDiffOn ℝ 2 x (Icc 0 T) ∧ ContDiffOn ℝ 2 y (Icc 0 T) ∧
      IsRestrictedEulerLagrange L n2 α ρ T x y ∧
      ∀ δx : ℝ → ℝ, ContDiffOn ℝ 1 δx (Icc 0 T) → δx 0 = 0 → δx T = 0 →
        HasDerivAt
          (fun ε : ℝ ↦ restrictedAction L 1 α ρ T
            (fun t ↦ x t + ε • δx t) (fun t ↦ y t + ε • δx t)) 0 0 := by
  obtain ⟨L, ρ, T, x, y, hT, hρ, hL, hx, hy, hfel⟩ := exists_restrictedEulerLagrange_witness
  refine ⟨L, 2, 1 / 2, ρ, T, x, y, hT, by norm_num, by norm_num, hρ, by omega, by norm_num,
    by norm_num, hL, hx, hy, hfel, ?_⟩
  exact isStationary_restrictedAction_of_fel hT (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num) hL hx hy hfel

end Papers.arxiv_2510_11082

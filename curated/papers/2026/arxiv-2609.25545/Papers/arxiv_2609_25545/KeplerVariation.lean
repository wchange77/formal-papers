module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Pieter Johannes Andrée, "Identifiable
   Uniqueness of Impulsively Forced, Inert, and Stabilized Body Trajectories",
   arXiv:2609.25545, https://arxiv.org/abs/2609.25545. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Linearized Keplerian Variation, Tidal Screening Scale, and Bound-Orbit Secular Envelopes

This module formalizes the local free-flight gravitational variational approximation, the Kepler
tidal screening identity, and the first-order bound-orbit variation theory from `arXiv:2609.25545`
under standard Lean axioms:

1. **Kepler tidal gravity gradient and screening scale** (`cor:classnull`(i), `rem:kepler`):
   `keplerAccel`, `keplerGravityGradient`, `hasFDerivAt_keplerAccel`, exact operator norm
   $\|A(\mathbf{r})\| = 2\mu/\|\mathbf{r}\|^3$, `tidalIndicator` ($\chi$), `gravityGradientSup`
   ($L$), and $L T^2 = 2\chi^2$.
2. **Free-flight double integrator and variational remainder** (`cor:classnull`(i),
   `proof:classnull`): Volterra integral identity `variational_volterra_eq`, exact double
   integrator `doubleIntegrator_eq_smul`, continuous extension `sinhDivSqrt`, norm bound
   $\|\mathbf{d}(t)\| \le \|\bm{\delta}\|\sinh(\sqrt{L}\,t)/\sqrt{L}$, local remainder bound
   $\|\mathbf{d}(t) - t\bm{\delta}\| \le \|\bm{\delta}\|(\sinh(\sqrt{L}\,t)/\sqrt{L} - t)$,
   quantitative and `IsBigO` $O(\|\bm{\delta}\| L t^3)$ estimates as $L t^2 \to 0$, and the
   Kepler $\chi^2$ specialization.
3. **Vis-viva energy neutrality and orbital-element variations** (`cor:classnull`(ii),
   `proof:classnull`): `specificEnergy`, exact impulse energy change
   $\Delta \mathcal{E} = \langle \mathbf{v}, \bm{\delta}\rangle + \|\bm{\delta}\|^2 / 2$,
   strict energy increase for nonzero orthogonal impulses, and exact impulse derivatives
   `deltaSemimajorAxis` ($\delta a$) and `deltaMeanMotion` ($\delta n$).
4. **Bound elliptic variation, secular envelopes, and dichotomy** (`cor:classnull`(ii),
   `proof:classnull`): Kepler's equation `keplerMeanAnomaly` and inverse `eccentricAnomaly`,
   perifocal unit vectors ($\hat{\mathbf{h}} \times \hat{\mathbf{r}} = \hat{\mathbf{t}}$),
   exact mean-anomaly derivatives $\partial r/\partial M$ and $r\,\partial\theta/\partial M$,
   sharp envelope maxima attained at $\cos E = e$ and $E = 0$, secular rates $R_R$, $R_T$ with
   $R_R / R_T = e/(1 + e)$ and $R_R = 0$ at $e = 0$, bounded periodic cross-track variation, and
   the in-plane boundedness and periodicity dichotomy ($\iff \delta a = 0$).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_25545

open Filter Set
open scoped InnerProductSpace

public section

noncomputable section

/-! ### Part 1: Kepler Gravitational Acceleration, Tidal Operator, and Screening Scale -/

/-- Newtonian two-body gravitational acceleration vector field `-(μ / ‖r‖ ^ 3) • r`. -/
def keplerAccel (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -(μ / ‖r‖ ^ 3) • r

/-- Unapplied definitional equality for `keplerAccel`. -/
theorem keplerAccel_def (μ : ℝ) : keplerAccel μ = fun r ↦ -(μ / ‖r‖ ^ 3) • r := by rfl

/-- Pointwise evaluation of `keplerAccel`. -/
@[simp] theorem keplerAccel_apply (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    keplerAccel μ r = -(μ / ‖r‖ ^ 3) • r := by rfl

/-- Linearized Kepler tidal / gravity-gradient operator
`v ↦ (μ / ‖r‖ ^ 3) • ((3 / ‖r‖ ^ 2 * ⟪r, v⟫_ℝ) • r - v)`. -/
def keplerGravityGradient (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (μ / ‖r‖ ^ 3) •
    (((3 / ‖r‖ ^ 2) • innerSL ℝ r).smulRight r - ContinuousLinearMap.id ℝ _)

/-- Pointwise action of `keplerGravityGradient`. -/
@[simp] theorem keplerGravityGradient_apply (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    keplerGravityGradient μ r v =
      (μ / ‖r‖ ^ 3) • ((3 / ‖r‖ ^ 2 * ⟪r, v⟫_ℝ) • r - v) := by
  simp [keplerGravityGradient]

/-- Along the radial direction `r ≠ 0`, `keplerGravityGradient μ r r = (2 * μ / ‖r‖ ^ 3) • r`. -/
theorem keplerGravityGradient_self {μ : ℝ} {r : EuclideanSpace ℝ (Fin 3)} (hr : r ≠ 0) :
    keplerGravityGradient μ r r = (2 * μ / ‖r‖ ^ 3) • r := by
  have hnorm : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  rw [keplerGravityGradient_apply, real_inner_self_eq_norm_sq,
    show 3 / ‖r‖ ^ 2 * ‖r‖ ^ 2 = (3 : ℝ) by field_simp,
    show (3 : ℝ) • r - r = (2 : ℝ) • r by module, smul_smul]
  congr 1; ring

/-- On vectors orthogonal to `r`, `keplerGravityGradient μ r v = -(μ / ‖r‖ ^ 3) • v`. -/
theorem keplerGravityGradient_of_inner_eq_zero {μ : ℝ} {r v : EuclideanSpace ℝ (Fin 3)}
    (hperp : ⟪r, v⟫_ℝ = 0) :
    keplerGravityGradient μ r v = -(μ / ‖r‖ ^ 3) • v := by
  simp [keplerGravityGradient_apply, hperp]

/-- `keplerGravityGradient μ r` is the Fréchet derivative of `keplerAccel μ` at `r ≠ 0`. -/
theorem hasFDerivAt_keplerAccel (μ : ℝ) {r : EuclideanSpace ℝ (Fin 3)} (hr : r ≠ 0) :
    HasFDerivAt (keplerAccel μ) (keplerGravityGradient μ r) r := by
  have hnorm : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have hcoeff : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ -(μ / ‖x‖ ^ 3))
      ((-μ) • (((-3 : ℝ) * ‖r‖ ^ ((-3 : ℝ) - 2)) • innerSL ℝ r)) r := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 3) ↦ -(μ / ‖x‖ ^ 3)) =
        fun x ↦ (-μ) * ‖x‖ ^ (-3 : ℝ) := by
      ext x; rw [Real.rpow_neg (norm_nonneg x), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]; ring
    rw [hfun]; exact (TauCeti.hasFDerivAt_norm_rpow_of_ne (-3 : ℝ) hr).const_mul (-μ)
  have hprod := hcoeff.smul (hasFDerivAt_id r)
  have hderiv :
      (-(μ / ‖r‖ ^ 3)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
        ((-μ) • (((-3 : ℝ) * ‖r‖ ^ ((-3 : ℝ) - 2)) • innerSL ℝ r)).smulRight r =
      keplerGravityGradient μ r := by
    apply ContinuousLinearMap.ext; intro v
    simp only [keplerGravityGradient_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, smul_sub, smul_smul, neg_smul]
    have h2 : (-((μ / ‖r‖ ^ 3) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) v =
        -((μ / ‖r‖ ^ 3) • v) := rfl
    rw [h2, add_comm, ← sub_eq_add_neg]; congr 1; congr 1
    rw [show (-3 : ℝ) - 2 = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg r),
      Real.rpow_natCast]
    field_simp
  dsimp only [id_eq] at hprod; rw [hderiv] at hprod
  exact hprod.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [keplerAccel_apply])

/-- Exact operator norm: `‖keplerGravityGradient μ r‖ = 2 * μ / ‖r‖ ^ 3` for `0 ≤ μ`, `r ≠ 0`. -/
theorem norm_keplerGravityGradient {μ : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hμ : 0 ≤ μ) (hr : r ≠ 0) :
    ‖keplerGravityGradient μ r‖ = 2 * μ / ‖r‖ ^ 3 := by
  have hnorm_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have hnorm_ne : ‖r‖ ≠ 0 := hnorm_pos.ne'
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [keplerGravityGradient_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hinner : ⟪r, v⟫_ℝ ^ 2 ≤ ‖r‖ ^ 2 * ‖v‖ ^ 2 := by
      calc ⟪r, v⟫_ℝ ^ 2 = |⟪r, v⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ (‖r‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm r v) 2
        _ = ‖r‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2
    have hsq : ‖(3 / ‖r‖ ^ 2 * ⟪r, v⟫_ℝ) • r - v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_left]
      have h1 : (|3 / ‖r‖ ^ 2 * ⟪r, v⟫_ℝ| * ‖r‖) ^ 2 = 9 / ‖r‖ ^ 2 * ⟪r, v⟫_ℝ ^ 2 := by
        rw [mul_pow, sq_abs]; field_simp; ring
      have h3 : 3 / ‖r‖ ^ 2 * ⟪r, v⟫_ℝ ^ 2 ≤ 3 * ‖v‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hnorm_pos)]; nlinarith
      rw [h1, show 2 * (3 / ‖r‖ ^ 2 * ⟪r, v⟫_ℝ * ⟪r, v⟫_ℝ) = 6 / ‖r‖ ^ 2 * ⟪r, v⟫_ℝ ^ 2 by ring,
        show 9 / ‖r‖ ^ 2 * ⟪r, v⟫_ℝ ^ 2 - 6 / ‖r‖ ^ 2 * ⟪r, v⟫_ℝ ^ 2 =
          3 / ‖r‖ ^ 2 * ⟪r, v⟫_ℝ ^ 2 by ring]
      nlinarith
    have hvec : ‖(3 / ‖r‖ ^ 2 * ⟪r, v⟫_ℝ) • r - v‖ ≤ 2 * ‖v‖ := by
      nlinarith [norm_nonneg ((3 / ‖r‖ ^ 2 * ⟪r, v⟫_ℝ) • r - v), norm_nonneg v]
    calc μ / ‖r‖ ^ 3 * ‖(3 / ‖r‖ ^ 2 * ⟪r, v⟫_ℝ) • r - v‖
        ≤ μ / ‖r‖ ^ 3 * (2 * ‖v‖) := by gcongr
      _ = 2 * μ / ‖r‖ ^ 3 * ‖v‖ := by ring
  · have hle := ContinuousLinearMap.le_opNorm (keplerGravityGradient μ r) r
    rw [keplerGravityGradient_self hr, norm_smul, Real.norm_of_nonneg (by positivity)] at hle
    exact le_of_mul_le_mul_right hle hnorm_pos

/-- Dimensionless tidal screening indicator `χ = T * sup_{t ∈ [0, T]} √(μ / ‖r(t)‖ ^ 3)`. -/
def tidalIndicator (μ T : ℝ) (r : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  T * sSup ((fun t ↦ √(μ / ‖r t‖ ^ 3)) '' Icc 0 T)

/-- Pointwise evaluation of `tidalIndicator`. -/
@[simp] theorem tidalIndicator_apply (μ T : ℝ) (r : ℝ → EuclideanSpace ℝ (Fin 3)) :
    tidalIndicator μ T r = T * sSup ((fun t ↦ √(μ / ‖r t‖ ^ 3)) '' Icc 0 T) := by rfl

/-- Supremum of the Kepler gravity-gradient operator norm over `[0, T]`. -/
def gravityGradientSup (μ T : ℝ) (r : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sSup ((fun t ↦ ‖keplerGravityGradient μ (r t)‖) '' Icc 0 T)

/-- Pointwise evaluation of `gravityGradientSup`. -/
@[simp] theorem gravityGradientSup_apply (μ T : ℝ) (r : ℝ → EuclideanSpace ℝ (Fin 3)) :
    gravityGradientSup μ T r =
      sSup ((fun t ↦ ‖keplerGravityGradient μ (r t)‖) '' Icc 0 T) := by rfl

/-- Pointwise bound by `gravityGradientSup` along a continuous nonzero reference orbit. -/
theorem norm_keplerGravityGradient_le_gravityGradientSup {μ T : ℝ}
    {r : ℝ → EuclideanSpace ℝ (Fin 3)} (hμ : 0 ≤ μ)
    (hr_cont : ContinuousOn r (Icc 0 T)) (hr_ne : ∀ t ∈ Icc 0 T, r t ≠ 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖keplerGravityGradient μ (r t)‖ ≤ gravityGradientSup μ T r := by
  have hcomp : ContinuousOn (fun s ↦ ‖keplerGravityGradient μ (r s)‖) (Icc 0 T) :=
    (continuousOn_const.div ((hr_cont.norm).pow 3) fun s hs ↦
      pow_ne_zero 3 (norm_ne_zero_iff.mpr (hr_ne s hs))).congr fun s hs ↦
      norm_keplerGravityGradient hμ (hr_ne s hs)
  exact le_csSup (isCompact_Icc.image_of_continuousOn hcomp).bddAbove ⟨t, ht, rfl⟩

/-- `gravityGradientSup` is nonnegative on a continuous nonzero orbit for `0 ≤ μ`, `0 ≤ T`. -/
theorem gravityGradientSup_nonneg {μ T : ℝ} {r : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hμ : 0 ≤ μ) (hT : 0 ≤ T) (hr_cont : ContinuousOn r (Icc 0 T))
    (hr_ne : ∀ t ∈ Icc 0 T, r t ≠ 0) :
    0 ≤ gravityGradientSup μ T r :=
  (norm_nonneg _).trans
    (norm_keplerGravityGradient_le_gravityGradientSup hμ hr_cont hr_ne ⟨le_rfl, hT⟩)

/-- Kepler tidal screening identity: for a continuous nonzero trajectory on `[0, T]` with
`0 ≤ μ` and `0 ≤ T`, the gravity-gradient supremum `L` satisfies `L * T ^ 2 = 2 * χ ^ 2`. -/
theorem gravityGradientSup_mul_sq_eq_two_mul_tidalIndicator_sq {μ T : ℝ}
    {r : ℝ → EuclideanSpace ℝ (Fin 3)} (hμ : 0 ≤ μ) (hT : 0 ≤ T)
    (hr_cont : ContinuousOn r (Icc 0 T)) (hr_ne : ∀ t ∈ Icc 0 T, r t ≠ 0) :
    gravityGradientSup μ T r * T ^ 2 = 2 * (tidalIndicator μ T r) ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ √(μ / ‖r t‖ ^ 3)
  have hf_cont : ContinuousOn f (Icc 0 T) :=
    (continuousOn_const.div ((hr_cont.norm).pow 3) fun s hs ↦
      pow_ne_zero 3 (norm_ne_zero_iff.mpr (hr_ne s hs))).sqrt
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hf_cont
  have hf_sup : sSup (f '' Icc 0 T) = f t₀ :=
    IsGreatest.csSup_eq ⟨⟨t₀, ht₀, rfl⟩, by rintro _ ⟨t, ht, rfl⟩; exact hmax ht⟩
  have hnorm_eq : ∀ t ∈ Icc 0 T, ‖keplerGravityGradient μ (r t)‖ = 2 * (f t) ^ 2 := fun t ht ↦ by
    rw [norm_keplerGravityGradient hμ (hr_ne t ht), Real.sq_sqrt (by positivity)]; ring
  have hL_sup : gravityGradientSup μ T r = 2 * (f t₀) ^ 2 := by
    refine IsGreatest.csSup_eq ⟨⟨t₀, ht₀, hnorm_eq t₀ ht₀⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [hnorm_eq t ht]
    have hft : 0 ≤ f t := Real.sqrt_nonneg _; have hle : f t ≤ f t₀ := hmax ht; nlinarith
  rw [tidalIndicator_apply, hf_sup, hL_sup]; ring

/-! ### Part 2: Variational Volterra Equation, Free-Flight Limit, and Sinh Remainder Bound -/

/-- Continuous extension of `sinh(√L * t) / √L` to `L = 0`, where its value is `t`. -/
def sinhDivSqrt (L t : ℝ) : ℝ :=
  if L = 0 then t else Real.sinh (√L * t) / √L

/-- At `L = 0`, `sinhDivSqrt 0 t = t`. -/
@[simp] theorem sinhDivSqrt_zero (t : ℝ) : sinhDivSqrt 0 t = t := by simp [sinhDivSqrt]

/-- At `t = 0`, `sinhDivSqrt L 0 = 0`. -/
@[simp] theorem sinhDivSqrt_eval_zero (L : ℝ) : sinhDivSqrt L 0 = 0 := by
  by_cases hL : L = 0 <;> simp [sinhDivSqrt, hL]

/-- Formula for `sinhDivSqrt L t` when `L ≠ 0`. -/
theorem sinhDivSqrt_of_ne_zero {L : ℝ} (hL : L ≠ 0) (t : ℝ) :
    sinhDivSqrt L t = Real.sinh (√L * t) / √L := by simp [sinhDivSqrt, hL]

/-- `sinhDivSqrt L t ≥ 0` for `0 ≤ t`. -/
theorem sinhDivSqrt_nonneg (L : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ sinhDivSqrt L t := by
  by_cases hL0 : L = 0
  · simp [hL0, ht]
  · rw [sinhDivSqrt_of_ne_zero hL0]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg (Real.sqrt_nonneg L) ht))
      (Real.sqrt_nonneg L)

/-- Continuity of `L ↦ sinhDivSqrt L t` as `L → 0⁺`: `sinh(√L * t) / √L → t`. -/
theorem tendsto_sinhDivSqrt_zero (t : ℝ) :
    Tendsto (fun L ↦ sinhDivSqrt L t) (nhdsWithin 0 (Ioi 0)) (nhds t) := by
  by_cases ht : t = 0
  · subst ht; simp
  · have hslope : Tendsto (fun u : ℝ ↦ Real.sinh u / u) (nhdsWithin 0 ({0}ᶜ)) (nhds 1) := by
      simpa [Real.sinh_zero, Real.cosh_zero, smul_eq_mul, inv_mul_eq_div] using
        (Real.hasDerivAt_sinh 0).tendsto_slope_zero
    have hu : Tendsto (fun L : ℝ ↦ √L * t) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 ({0}ᶜ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using ((Real.continuous_sqrt.tendsto 0).mul_const t).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with L hL
        exact mul_ne_zero (Real.sqrt_pos.mpr hL).ne' ht
    have hcomp := (hslope.comp hu).const_mul t
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with L hL
    rw [Function.comp_apply, sinhDivSqrt_of_ne_zero (ne_of_gt hL)]; field_simp

/-- Right-continuity of `L ↦ sinhDivSqrt L t` on `[0, ∞)` at `0`. -/
theorem continuousWithinAt_sinhDivSqrt_zero (t : ℝ) :
    ContinuousWithinAt (fun L ↦ sinhDivSqrt L t) (Ici 0) 0 := by
  rw [ContinuousWithinAt, sinhDivSqrt_zero]
  have hIci : Ici (0 : ℝ) = insert 0 (Ioi 0) := by ext x; simp [le_iff_eq_or_lt, eq_comm]
  rw [hIci, nhdsWithin_insert, tendsto_sup]
  exact ⟨tendsto_pure_left.mpr fun _ h ↦ by simpa [sinhDivSqrt_zero] using mem_of_mem_nhds h,
    tendsto_sinhDivSqrt_zero t⟩

private theorem hasDerivAt_const_sub_id (t s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ t - u) (-1) s :=
  ((hasDerivAt_const s t).sub (hasDerivAt_id' s)).congr_deriv (by ring)

private theorem integral_volterra_sinh {L t : ℝ} (hL : 0 < L) :
    ∫ s in (0 : ℝ)..t, (t - s) * (L * (Real.sinh (√L * s) / √L)) =
      Real.sinh (√L * t) / √L - t := by
  have hne : √L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hF : ∀ s ∈ uIcc 0 t,
      HasDerivAt (fun u ↦ (t - u) * Real.cosh (√L * u) + Real.sinh (√L * u) / √L)
        ((t - s) * (L * (Real.sinh (√L * s) / √L))) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ √L * u) (√L) s := by
      simpa using (hasDerivAt_id' s).const_mul (√L)
    exact (((hasDerivAt_const_sub_id t s).mul ((Real.hasDerivAt_cosh (√L * s)).comp s hlin)).add
      (((Real.hasDerivAt_sinh (√L * s)).comp s hlin).div_const (√L))).congr_deriv <| by
        dsimp only [Function.comp_apply]; field_simp; ring_nf; rw [Real.sq_sqrt hL.le]; ring
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) 0 t)

private theorem integral_volterra_cosh {L t : ℝ} (hL : 0 < L) :
    ∫ s in (0 : ℝ)..t, (t - s) * (L * Real.cosh (√L * s)) = Real.cosh (√L * t) - 1 := by
  have hF : ∀ s ∈ uIcc 0 t,
      HasDerivAt (fun u ↦ (t - u) * (√L * Real.sinh (√L * u)) + Real.cosh (√L * u))
        ((t - s) * (L * Real.cosh (√L * s))) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ √L * u) (√L) s := by
      simpa using (hasDerivAt_id' s).const_mul (√L)
    exact (((hasDerivAt_const_sub_id t s).mul
      (((Real.hasDerivAt_sinh (√L * s)).comp s hlin).const_mul (√L))).add
      ((Real.hasDerivAt_cosh (√L * s)).comp s hlin)).congr_deriv <| by
        dsimp only [Function.comp_apply]; ring_nf; rw [Real.sq_sqrt hL.le]; ring
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) 0 t)

section BanachVariational

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Volterra integral identity for the second-order linear variational equation
`d(0) = 0`, `d'(0) = δ`, `d''(t) = A(t)(d(t))` in any real Banach space. -/
theorem variational_volterra_eq {T : ℝ} {A : ℝ → E →L[ℝ] E} {d v : ℝ → E} {δ : E}
    (hd0 : d 0 = 0) (hv0 : v 0 = δ)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt d (v t) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivAt v (A t (d t)) t)
    (hAd_cont : ContinuousOn (fun s ↦ A s (d s)) (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, d t = t • δ + ∫ s in (0 : ℝ)..t, (t - s) • A s (d s) := fun t ht ↦ by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hF : ∀ s ∈ uIcc 0 t,
      HasDerivAt (fun u ↦ (t - u) • v u + d u) ((t - s) • A s (d s)) s := fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs
    exact (((hasDerivAt_const_sub_id t s).smul (hv s (hsub hs))).add
      (hd s (hsub hs))).congr_deriv (by simp)
  have hint : IntervalIntegrable (fun s ↦ (t - s) • A s (d s)) MeasureTheory.volume 0 t :=
    ((continuousOn_const.sub continuousOn_id).smul (hAd_cont.mono hsub)).intervalIntegrable_of_Icc
      ht.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  simp only [sub_self, zero_smul, zero_add, sub_zero, hv0, hd0, add_zero] at hftc
  rw [hftc]; abel

/-- Exact free-flight double-integrator law: if `d'' = 0`, `d(0) = 0`, `d'(0) = δ`, then
`d(t) = t • δ` on `[0, T]`. -/
theorem doubleIntegrator_eq_smul {T : ℝ} {d v : ℝ → E} {δ : E}
    (hd0 : d 0 = 0) (hv0 : v 0 = δ)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt d (v t) t) (hv : ∀ t ∈ Icc 0 T, HasDerivAt v 0 t) :
    ∀ t ∈ Icc 0 T, d t = t • δ := fun t ht ↦ by
  simpa using variational_volterra_eq (A := fun _ ↦ (0 : E →L[ℝ] E)) hd0 hv0 hd
    (by simpa using hv) continuousOn_const t ht

/-- Norm bound for the second-order variational ODE: if `‖A(t)‖ ≤ L` on `[0, T]`, then
`‖d(t)‖ ≤ ‖δ‖ * sinhDivSqrt L t` for all `t ∈ [0, T]`. -/
theorem variational_norm_le_sinhDivSqrt {T L : ℝ} (hL : 0 ≤ L) {A : ℝ → E →L[ℝ] E}
    {d v : ℝ → E} {δ : E} (hA : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ L)
    (hd0 : d 0 = 0) (hv0 : v 0 = δ)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt d (v t) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivAt v (A t (d t)) t)
    (hAd_cont : ContinuousOn (fun s ↦ A s (d s)) (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, ‖d t‖ ≤ ‖δ‖ * sinhDivSqrt L t := by
  have hvol := variational_volterra_eq hd0 hv0 hd hv hAd_cont
  rcases hL.eq_or_lt with rfl | hL_pos
  · intro t ht
    have hint0 : ∫ s in (0 : ℝ)..t, (t - s) • A s (d s) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : E)) fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs
        simp [norm_le_zero_iff.mp (hA s ⟨hs.1, hs.2.trans ht.2⟩)],
        intervalIntegral.integral_zero]
    rw [hvol t ht, hint0, add_zero, norm_smul, Real.norm_of_nonneg ht.1, sinhDivSqrt_zero,
      mul_comm]
  · have hd_cont : ContinuousOn d (Icc 0 T) := fun t ht ↦
      (hd t ht).continuousAt.continuousWithinAt
    have hstrict : ∀ ε > 0, ∀ t ∈ Icc 0 T,
        ‖d t‖ < (‖δ‖ + ε) * (Real.sinh (√L * t) / √L) + ε * Real.cosh (√L * t) := by
      intro ε hε
      let f : ℝ → ℝ := fun s ↦
        (‖δ‖ + ε) * (Real.sinh (√L * s) / √L) + ε * Real.cosh (√L * s)
      by_contra hnot; push Not at hnot
      let S : Set ℝ := Icc 0 T ∩ (fun s ↦ f s - ‖d s‖) ⁻¹' Iic 0
      have hS_ne : S.Nonempty := by
        rcases hnot with ⟨t, ht, hle⟩; exact ⟨t, ht, sub_nonpos.mpr hle⟩
      have hf_cont : Continuous f := by fun_prop
      have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset
        ((hf_cont.continuousOn.sub hd_cont.norm).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Iic) inter_subset_left
      obtain ⟨t₁, ht₁S, ht₁min⟩ := hS_compact.exists_isMinOn hS_ne continuousOn_id
      have ht₁ : t₁ ∈ Icc 0 T := ht₁S.1
      have hsub : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc_right ht₁.2
      have hdom : ∀ s ∈ Icc 0 t₁, ‖(t₁ - s) • A s (d s)‖ ≤ (t₁ - s) * (L * f s) := fun s hs ↦ by
        rcases hs.2.eq_or_lt with rfl | hlt
        · simp
        · have hds_lt : ‖d s‖ < f s := by
            by_contra hge; push Not at hge
            exact not_le_of_gt hlt (ht₁min ⟨hsub hs, sub_nonpos.mpr hge⟩)
          rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
          have h1 : ‖A s (d s)‖ ≤ L * ‖d s‖ := (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hA s (hsub hs)) (norm_nonneg _))
          exact mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_left hds_lt.le hL_pos.le)) (sub_nonneg.mpr hs.2)
      have hInt_f : ∫ s in (0 : ℝ)..t₁, (t₁ - s) * (L * f s) = f t₁ - (‖δ‖ + ε) * t₁ - ε := by
        have hsp : (fun s ↦ (t₁ - s) * (L * f s)) =
            fun s ↦ (‖δ‖ + ε) * ((t₁ - s) * (L * (Real.sinh (√L * s) / √L))) +
              ε * ((t₁ - s) * (L * Real.cosh (√L * s))) := by ext s; simp only [f]; ring
        rw [hsp, intervalIntegral.integral_add
            (Continuous.intervalIntegrable (by fun_prop) 0 t₁)
            (Continuous.intervalIntegrable (by fun_prop) 0 t₁),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_volterra_sinh hL_pos, integral_volterra_cosh hL_pos]
        simp only [f]; ring
      have hint_lhs : IntervalIntegrable (fun s ↦ ‖(t₁ - s) • A s (d s)‖)
          MeasureTheory.volume 0 t₁ :=
        (((continuousOn_const.sub continuousOn_id).smul
          (hAd_cont.mono hsub)).norm).intervalIntegrable_of_Icc ht₁.1
      have hbd : ‖d t₁‖ < f t₁ := calc
        ‖d t₁‖ = ‖t₁ • δ + ∫ s in (0 : ℝ)..t₁, (t₁ - s) • A s (d s)‖ := by rw [hvol t₁ ht₁]
        _ ≤ ‖t₁ • δ‖ + ‖∫ s in (0 : ℝ)..t₁, (t₁ - s) • A s (d s)‖ := norm_add_le _ _
        _ ≤ t₁ * ‖δ‖ + ∫ s in (0 : ℝ)..t₁, ‖(t₁ - s) • A s (d s)‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht₁.1]
          gcongr; exact intervalIntegral.norm_integral_le_integral_norm ht₁.1
        _ ≤ t₁ * ‖δ‖ + ∫ s in (0 : ℝ)..t₁, (t₁ - s) * (L * f s) := by
          gcongr
          exact intervalIntegral.integral_mono_on ht₁.1 hint_lhs
            (Continuous.intervalIntegrable (by fun_prop) 0 t₁) hdom
        _ = t₁ * ‖δ‖ + (f t₁ - (‖δ‖ + ε) * t₁ - ε) := by rw [hInt_f]
        _ < f t₁ := by nlinarith [ht₁.1, hε]
      exact not_lt_of_ge (sub_nonpos.mp ht₁S.2) hbd
    intro t ht
    rw [sinhDivSqrt_of_ne_zero hL_pos.ne']
    let C : ℝ := Real.sinh (√L * t) / √L + Real.cosh (√L * t)
    have hC : 0 < C := by
      have h1 : 0 ≤ Real.sinh (√L * t) / √L := div_nonneg
        (Real.sinh_nonneg_iff.mpr (mul_nonneg (Real.sqrt_nonneg L) ht.1)) (Real.sqrt_nonneg L)
      linarith [Real.cosh_pos (√L * t)]
    refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    have hlt := hstrict (η / C) (div_pos hη hC) t ht
    have hrew : (‖δ‖ + η / C) * (Real.sinh (√L * t) / √L) + η / C * Real.cosh (√L * t) =
        ‖δ‖ * (Real.sinh (√L * t) / √L) + η := by
      calc (‖δ‖ + η / C) * (Real.sinh (√L * t) / √L) + η / C * Real.cosh (√L * t)
          = ‖δ‖ * (Real.sinh (√L * t) / √L) + (η / C) * C := by simp only [C]; ring
        _ = ‖δ‖ * (Real.sinh (√L * t) / √L) + η := by rw [div_mul_cancel₀ η hC.ne']
    linarith

/-- Local free-flight remainder bound:
`‖d(t) - t • δ‖ ≤ ‖δ‖ * (sinhDivSqrt L t - t)` on `[0, T]`. -/
theorem variational_sub_freeFlight_le {T L : ℝ} (hL : 0 ≤ L) {A : ℝ → E →L[ℝ] E}
    {d v : ℝ → E} {δ : E} (hA : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ L)
    (hd0 : d 0 = 0) (hv0 : v 0 = δ)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt d (v t) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivAt v (A t (d t)) t)
    (hAd_cont : ContinuousOn (fun s ↦ A s (d s)) (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, ‖d t - t • δ‖ ≤ ‖δ‖ * (sinhDivSqrt L t - t) := by
  have hvol := variational_volterra_eq hd0 hv0 hd hv hAd_cont
  have hnorm := variational_norm_le_sinhDivSqrt hL hA hd0 hv0 hd hv hAd_cont
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  rw [show d t - t • δ = ∫ s in (0 : ℝ)..t, (t - s) • A s (d s) by
    rw [hvol t ht, add_sub_cancel_left]]
  rcases hL.eq_or_lt with rfl | hL_pos
  · rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : E)) fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs; simp [norm_le_zero_iff.mp (hA s (hsub hs))],
      intervalIntegral.integral_zero, norm_zero, sinhDivSqrt_zero, sub_self, mul_zero]
  · rw [sinhDivSqrt_of_ne_zero hL_pos.ne']
    have hint_lhs : IntervalIntegrable (fun s ↦ ‖(t - s) • A s (d s)‖)
        MeasureTheory.volume 0 t :=
      (((continuousOn_const.sub continuousOn_id).smul
        (hAd_cont.mono hsub)).norm).intervalIntegrable_of_Icc ht.1
    calc ‖∫ s in (0 : ℝ)..t, (t - s) • A s (d s)‖
        ≤ ∫ s in (0 : ℝ)..t, ‖(t - s) • A s (d s)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, ‖δ‖ * ((t - s) * (L * (Real.sinh (√L * s) / √L))) := by
        refine intervalIntegral.integral_mono_on ht.1 hint_lhs
          (Continuous.intervalIntegrable (by fun_prop) 0 t) fun s hs ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
        have h1 : ‖A s (d s)‖ ≤ L * ‖d s‖ := (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hA s (hsub hs)) (norm_nonneg _))
        have h2 : ‖d s‖ ≤ ‖δ‖ * (Real.sinh (√L * s) / √L) := by
          simpa [sinhDivSqrt_of_ne_zero hL_pos.ne'] using hnorm s (hsub hs)
        linarith [mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul_of_nonneg_left h2 hL_pos.le)) (sub_nonneg.mpr hs.2)]
      _ = ‖δ‖ * (Real.sinh (√L * t) / √L - t) := by
        rw [intervalIntegral.integral_const_mul, integral_volterra_sinh hL_pos]

end BanachVariational

private theorem nonneg_on_Icc_zero_one {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (h' : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f' x) :
    ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x := fun x hx ↦ by
  have hmono : MonotoneOn f (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ by rw [(hd u (interior_subset hu)).deriv]; exact h' u (interior_subset hu)
  exact h0.trans (hmono ⟨le_rfl, zero_le_one⟩ hx hx.1)

private theorem sinh_sub_self_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x - x := by
  have hmono : MonotoneOn (fun u : ℝ ↦ Real.sinh u - u) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun u _ ↦ by
      have hd : HasDerivAt (fun u : ℝ ↦ Real.sinh u - u) (Real.cosh u - 1) u :=
        (Real.hasDerivAt_sinh u).sub (hasDerivAt_id' u)
      rw [hd.deriv]; linarith [Real.one_le_cosh u]
  simpa using hmono (by simp : (0 : ℝ) ∈ Ici 0) hx hx

private theorem sinh_sub_self_le_cosh_one_div_six_mul_cube {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.sinh x - x ≤ Real.cosh 1 / 6 * x ^ 3 := by
  have hcosh_le : ∀ u ∈ Icc (0 : ℝ) 1, Real.cosh u ≤ Real.cosh 1 := fun u hu ↦ by
    have hmono : MonotoneOn Real.cosh (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun y hy ↦ by
        rw [(Real.hasDerivAt_cosh y).deriv]; exact Real.sinh_nonneg_iff.mpr (interior_subset hy)
    exact hmono hu.1 (by norm_num) hu.2
  have hg2 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ Real.cosh 1 * u - Real.sinh u :=
    nonneg_on_Icc_zero_one (by simp)
      (fun u _ ↦ (((hasDerivAt_id' u).const_mul (Real.cosh 1)).sub
        (Real.hasDerivAt_sinh u)).congr_deriv (by ring))
      (fun u hu ↦ sub_nonneg.mpr (hcosh_le u hu))
  have hg1 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ Real.cosh 1 / 2 * u ^ 2 - (Real.cosh u - 1) :=
    nonneg_on_Icc_zero_one (by simp)
      (fun u _ ↦ (((hasDerivAt_pow 2 u).const_mul (Real.cosh 1 / 2)).sub
        ((Real.hasDerivAt_cosh u).sub (hasDerivAt_const u (1 : ℝ)))).congr_deriv (by ring))
      hg2
  linarith [nonneg_on_Icc_zero_one (f := fun u ↦ Real.cosh 1 / 6 * u ^ 3 - (Real.sinh u - u))
    (by simp)
    (fun u _ ↦ (((hasDerivAt_pow 3 u).const_mul (Real.cosh 1 / 6)).sub
      ((Real.hasDerivAt_sinh u).sub (hasDerivAt_id' u))).congr_deriv (by ring))
    hg1 x ⟨hx0, hx1⟩]

/-- Quantitative cubic remainder bound for `sinhDivSqrt L t - t` whenever `L * t ^ 2 ≤ 1`. -/
theorem sinhDivSqrt_sub_le_cube {L t : ℝ} (hL : 0 ≤ L) (ht : 0 ≤ t) (hLt : L * t ^ 2 ≤ 1) :
    sinhDivSqrt L t - t ≤ Real.cosh 1 / 6 * L * t ^ 3 := by
  rcases hL.eq_or_lt with rfl | hL_pos
  · simp
  · rw [sinhDivSqrt_of_ne_zero hL_pos.ne']
    have hsq_pos : 0 < √L := Real.sqrt_pos.mpr hL_pos
    have hx1 : √L * t ≤ 1 := by
      have hsq : (√L * t) ^ 2 ≤ 1 ^ 2 := by rw [mul_pow, Real.sq_sqrt hL_pos.le]; simpa using hLt
      nlinarith [mul_nonneg hsq_pos.le ht]
    calc Real.sinh (√L * t) / √L - t
        = (Real.sinh (√L * t) - √L * t) / √L := by field_simp
      _ ≤ (Real.cosh 1 / 6 * (√L * t) ^ 3) / √L :=
        div_le_div_of_nonneg_right
          (sinh_sub_self_le_cosh_one_div_six_mul_cube (mul_nonneg hsq_pos.le ht) hx1) hsq_pos.le
      _ = Real.cosh 1 / 6 * L * t ^ 3 := by
        have hne : √L ≠ 0 := hsq_pos.ne'; field_simp; rw [Real.sq_sqrt hL_pos.le]; ring

/-- Quantitative `O(‖δ‖ * L * t ^ 3)` bound on the local free-flight remainder whenever
`L * t ^ 2 ≤ 1`. -/
theorem variational_sub_freeFlight_le_cube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T L : ℝ} (hL : 0 ≤ L) {A : ℝ → E →L[ℝ] E} {d v : ℝ → E} {δ : E}
    (hA : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ L) (hd0 : d 0 = 0) (hv0 : v 0 = δ)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt d (v t) t) (hv : ∀ t ∈ Icc 0 T, HasDerivAt v (A t (d t)) t)
    (hAd_cont : ContinuousOn (fun s ↦ A s (d s)) (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) (hLt : L * t ^ 2 ≤ 1) :
    ‖d t - t • δ‖ ≤ Real.cosh 1 / 6 * ‖δ‖ * L * t ^ 3 := by
  calc ‖d t - t • δ‖
      ≤ ‖δ‖ * (sinhDivSqrt L t - t) :=
        variational_sub_freeFlight_le hL hA hd0 hv0 hd hv hAd_cont t ht
    _ ≤ ‖δ‖ * (Real.cosh 1 / 6 * L * t ^ 3) :=
        mul_le_mul_of_nonneg_left (sinhDivSqrt_sub_le_cube hL ht.1 hLt) (norm_nonneg δ)
    _ = Real.cosh 1 / 6 * ‖δ‖ * L * t ^ 3 := by ring

/-- Asymptotic `O(L * t ^ 3)` estimate for `sinhDivSqrt L t - t` as `L * t ^ 2 → 0` with
`0 ≤ L, 0 ≤ t`. -/
theorem isBigO_sinhDivSqrt_sub :
    (fun p : ℝ × ℝ ↦ sinhDivSqrt p.1 p.2 - p.2) =O[
      comap (fun p : ℝ × ℝ ↦ p.1 * p.2 ^ 2) (nhds 0) ⊓
        principal {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}]
      (fun p : ℝ × ℝ ↦ p.1 * p.2 ^ 3) := by
  refine Asymptotics.IsBigO.of_bound (Real.cosh 1 / 6) ?_
  have hmem1 : {p : ℝ × ℝ | p.1 * p.2 ^ 2 ≤ 1} ∈
      comap (fun p : ℝ × ℝ ↦ p.1 * p.2 ^ 2) (nhds 0) :=
    ⟨Iic 1, Iic_mem_nhds zero_lt_one, fun _ h ↦ h⟩
  filter_upwards [inter_mem_inf hmem1 (mem_principal_self _)] with p ⟨hLt, hL, ht⟩
  have hnn : 0 ≤ sinhDivSqrt p.1 p.2 - p.2 := by
    rcases hL.eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [sinhDivSqrt_of_ne_zero hpos.ne']
      have hsq : 0 < √p.1 := Real.sqrt_pos.mpr hpos
      rw [sub_nonneg, le_div_iff₀ hsq, mul_comm]
      linarith [sinh_sub_self_nonneg (mul_nonneg hsq.le ht)]
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
  simpa [mul_assoc] using sinhDivSqrt_sub_le_cube hL ht hLt

/-- Kepler local free-flight remainder bound in terms of `χ = tidalIndicator μ T r`: whenever
`2 * χ ^ 2 ≤ 1`, `‖d(T) - T • δ‖ ≤ (cosh 1 / 3) * ‖δ‖ * T * χ ^ 2`. -/
theorem keplerVariational_sub_freeFlight_le_tidalIndicator {μ T : ℝ}
    {r d v : ℝ → EuclideanSpace ℝ (Fin 3)} {δ : EuclideanSpace ℝ (Fin 3)}
    (hμ : 0 ≤ μ) (hT : 0 ≤ T)
    (hr_cont : ContinuousOn r (Icc 0 T)) (hr_ne : ∀ t ∈ Icc 0 T, r t ≠ 0)
    (hd0 : d 0 = 0) (hv0 : v 0 = δ) (hd : ∀ t ∈ Icc 0 T, HasDerivAt d (v t) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivAt v (keplerGravityGradient μ (r t) (d t)) t)
    (hAd_cont : ContinuousOn (fun s ↦ keplerGravityGradient μ (r s) (d s)) (Icc 0 T))
    (hχ : 2 * (tidalIndicator μ T r) ^ 2 ≤ 1) :
    ‖d T - T • δ‖ ≤ Real.cosh 1 / 3 * ‖δ‖ * T * (tidalIndicator μ T r) ^ 2 := by
  have hLT := gravityGradientSup_mul_sq_eq_two_mul_tidalIndicator_sq hμ hT hr_cont hr_ne
  have hbd := variational_sub_freeFlight_le_cube (gravityGradientSup_nonneg hμ hT hr_cont hr_ne)
    (fun t ht ↦ norm_keplerGravityGradient_le_gravityGradientSup hμ hr_cont hr_ne ht)
    hd0 hv0 hd hv hAd_cont ⟨hT, le_rfl⟩ (hLT.trans_le hχ)
  calc ‖d T - T • δ‖ ≤ Real.cosh 1 / 6 * ‖δ‖ * gravityGradientSup μ T r * T ^ 3 := hbd
    _ = Real.cosh 1 / 6 * ‖δ‖ * T * (gravityGradientSup μ T r * T ^ 2) := by ring
    _ = Real.cosh 1 / 3 * ‖δ‖ * T * (tidalIndicator μ T r) ^ 2 := by rw [hLT]; ring

/-! ### Part 3: Vis-Viva Energy Neutrality and First-Order Variations `δa`, `δn` -/

/-- Specific two-body orbital energy `‖v‖ ^ 2 / 2 - μ / ‖r‖`. -/
def specificEnergy (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖v‖ ^ 2 / 2 - μ / ‖r‖

/-- Pointwise evaluation of `specificEnergy`. -/
@[simp] theorem specificEnergy_apply (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    specificEnergy μ r v = ‖v‖ ^ 2 / 2 - μ / ‖r‖ := by rfl

/-- Exact energy change under an instantaneous velocity impulse `δ` at fixed position `r`. -/
theorem specificEnergy_add_sub (μ : ℝ) (r v δ : EuclideanSpace ℝ (Fin 3)) :
    specificEnergy μ r (v + δ) - specificEnergy μ r v = ⟪v, δ⟫_ℝ + ‖δ‖ ^ 2 / 2 := by
  simp only [specificEnergy_apply]; rw [norm_add_sq_real]; ring

/-- Exact energy neutrality holds if and only if `⟪v, δ⟫_ℝ + ‖δ‖ ^ 2 / 2 = 0`. -/
theorem specificEnergy_add_eq_iff (μ : ℝ) (r v δ : EuclideanSpace ℝ (Fin 3)) :
    specificEnergy μ r (v + δ) = specificEnergy μ r v ↔ ⟪v, δ⟫_ℝ + ‖δ‖ ^ 2 / 2 = 0 := by
  rw [← sub_eq_zero, specificEnergy_add_sub]

/-- Any nonzero velocity impulse orthogonal to `v` strictly increases the specific energy. -/
theorem specificEnergy_add_gt_of_inner_eq_zero {μ : ℝ} {r v δ : EuclideanSpace ℝ (Fin 3)}
    (hperp : ⟪v, δ⟫_ℝ = 0) (hδ : δ ≠ 0) :
    specificEnergy μ r v < specificEnergy μ r (v + δ) := by
  have hpos : 0 < ‖δ‖ ^ 2 / 2 := by positivity
  linarith [specificEnergy_add_sub μ r v δ]

/-- Keplerian mean motion `n = √(μ / a ^ 3)`. -/
def meanMotion (μ a : ℝ) : ℝ := √(μ / a ^ 3)

/-- Pointwise evaluation of `meanMotion`. -/
@[simp] theorem meanMotion_apply (μ a : ℝ) : meanMotion μ a = √(μ / a ^ 3) := by rfl

/-- Positivity of `meanMotion μ a` for `0 < μ` and `0 < a`. -/
theorem meanMotion_pos {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a) : 0 < meanMotion μ a :=
  Real.sqrt_pos.mpr (div_pos hμ (pow_pos ha 3))

/-- First-order semimajor-axis variation `δa = (2 * a ^ 2 / μ) * ⟪v, δ⟫_ℝ`. -/
def deltaSemimajorAxis (μ a : ℝ) (v δ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (2 * a ^ 2 / μ) * ⟪v, δ⟫_ℝ

/-- Pointwise evaluation of `deltaSemimajorAxis`. -/
@[simp] theorem deltaSemimajorAxis_apply (μ a : ℝ) (v δ : EuclideanSpace ℝ (Fin 3)) :
    deltaSemimajorAxis μ a v δ = (2 * a ^ 2 / μ) * ⟪v, δ⟫_ℝ := by rfl

/-- First-order mean-motion variation `δn = -(3 * n * δa) / (2 * a)`. -/
def deltaMeanMotion (μ a : ℝ) (v δ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(3 * meanMotion μ a * deltaSemimajorAxis μ a v δ) / (2 * a)

/-- Pointwise evaluation of `deltaMeanMotion`. -/
@[simp] theorem deltaMeanMotion_apply (μ a : ℝ) (v δ : EuclideanSpace ℝ (Fin 3)) :
    deltaMeanMotion μ a v δ =
      -(3 * meanMotion μ a * deltaSemimajorAxis μ a v δ) / (2 * a) := by rfl

/-- Differentiating `-μ / (2 * ℰ(v + s • δ))` at `s = 0` yields `deltaSemimajorAxis μ a v δ`. -/
theorem hasDerivAt_semimajorAxis_impulse {μ a : ℝ} {r v δ : EuclideanSpace ℝ (Fin 3)}
    (hμ : 0 < μ) (ha : 0 < a) (hE : specificEnergy μ r v = -μ / (2 * a)) :
    HasDerivAt (fun s : ℝ ↦ -μ / (2 * specificEnergy μ r (v + s • δ)))
      (deltaSemimajorAxis μ a v δ) 0 := by
  have hfun : (fun s : ℝ ↦ 2 * specificEnergy μ r (v + s • δ)) =
      fun s : ℝ ↦ (-μ / a) + (2 * ⟪v, δ⟫_ℝ) * s + ‖δ‖ ^ 2 * s ^ 2 := by
    ext s; have hdiff := specificEnergy_add_sub μ r v (s • δ)
    rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hdiff
    have hE2 : 2 * specificEnergy μ r v = -μ / a := by rw [hE]; field_simp
    linarith
  have hd_den : HasDerivAt (fun s : ℝ ↦ 2 * specificEnergy μ r (v + s • δ)) (2 * ⟪v, δ⟫_ℝ) 0 := by
    rw [hfun]
    exact (((hasDerivAt_const (0 : ℝ) (-μ / a)).add
      ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * ⟪v, δ⟫_ℝ))).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖δ‖ ^ 2))).congr_deriv (by ring)
  have hval : 2 * specificEnergy μ r (v + (0 : ℝ) • δ) = -μ / a := by
    simp only [zero_smul, add_zero, hE]; field_simp
  have hval_ne : 2 * specificEnergy μ r (v + (0 : ℝ) • δ) ≠ 0 := by
    rw [hval]; exact div_ne_zero (neg_ne_zero.mpr hμ.ne') ha.ne'
  exact ((hasDerivAt_const (0 : ℝ) (-μ)).div hd_den hval_ne).congr_deriv <| by
    rw [hval, deltaSemimajorAxis_apply]
    have hμne := hμ.ne'; have hane := ha.ne'; field_simp; ring

/-- Derivative of the mean motion `a ↦ √(μ / a ^ 3)` is `-3 * n / (2 * a)`. -/
theorem hasDerivAt_meanMotion {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a) :
    HasDerivAt (meanMotion μ) (-(3 * meanMotion μ a) / (2 * a)) a := by
  have hane : a ≠ 0 := ha.ne'
  have hdiv : HasDerivAt (fun x : ℝ ↦ μ / x ^ 3) (-(3 * μ) / a ^ 4) a :=
    ((hasDerivAt_const a μ).div (hasDerivAt_pow 3 a) (pow_ne_zero 3 hane)).congr_deriv
      (by field_simp; ring)
  have hpos : 0 < μ / a ^ 3 := div_pos hμ (pow_pos ha 3)
  have hcomp : HasDerivAt (meanMotion μ) (1 / (2 * √(μ / a ^ 3)) * (-(3 * μ) / a ^ 4)) a :=
    (Real.hasDerivAt_sqrt hpos.ne').comp a hdiv
  exact hcomp.congr_deriv <| by
    rw [meanMotion_apply]; have hsq_ne := (Real.sqrt_pos.mpr hpos).ne'
    field_simp; rw [Real.sq_sqrt hpos.le]; field_simp

/-- Chain-rule first-order variation of the mean motion under impulse `s ↦ v + s • δ`. -/
theorem hasDerivAt_meanMotion_impulse {μ a : ℝ} {r v δ : EuclideanSpace ℝ (Fin 3)}
    (hμ : 0 < μ) (ha : 0 < a) (hE : specificEnergy μ r v = -μ / (2 * a)) :
    HasDerivAt (fun s : ℝ ↦ meanMotion μ (-μ / (2 * specificEnergy μ r (v + s • δ))))
      (deltaMeanMotion μ a v δ) 0 := by
  have ha0 : -μ / (2 * specificEnergy μ r (v + (0 : ℝ) • δ)) = a := by
    simp only [zero_smul, add_zero, hE]; have hμne := hμ.ne'; have hane := ha.ne'; field_simp
  have h1 := hasDerivAt_meanMotion hμ ha; rw [← ha0] at h1
  have hcomp : HasDerivAt (fun s : ℝ ↦ meanMotion μ (-μ / (2 * specificEnergy μ r (v + s • δ))))
      ((-(3 * meanMotion μ (-μ / (2 * specificEnergy μ r (v + (0 : ℝ) • δ)))) /
        (2 * (-μ / (2 * specificEnergy μ r (v + (0 : ℝ) • δ))))) *
        deltaSemimajorAxis μ a v δ) 0 :=
    HasDerivAt.comp (h₂ := meanMotion μ) 0 h1 (hasDerivAt_semimajorAxis_impulse hμ ha hE)
  exact hcomp.congr_deriv <| by rw [ha0, deltaMeanMotion_apply]; ring

/-! ### Part 4: Kepler's Equation, Perifocal Derivatives, Envelope Maxima, and Dichotomy -/

/-- Kepler's equation map `E ↦ E - e * sin E`. -/
def keplerMeanAnomaly (e E : ℝ) : ℝ := E - e * Real.sin E

/-- Pointwise evaluation of `keplerMeanAnomaly`. -/
@[simp] theorem keplerMeanAnomaly_apply (e E : ℝ) :
    keplerMeanAnomaly e E = E - e * Real.sin E := by rfl

/-- Elliptic orbital radius `r(E) = a * (1 - e * cos E)`. -/
def keplerRadius (a e E : ℝ) : ℝ := a * (1 - e * Real.cos E)

/-- Pointwise evaluation of `keplerRadius`. -/
@[simp] theorem keplerRadius_apply (a e E : ℝ) :
    keplerRadius a e E = a * (1 - e * Real.cos E) := by rfl

/-- Position vector along an elliptic orbit in an orthonormal perifocal frame `(P, Q)`. -/
def keplerOrbitPos (a e : ℝ) (P Q : EuclideanSpace ℝ (Fin 3)) (E : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (a * (Real.cos E - e)) • P + (a * √(1 - e ^ 2) * Real.sin E) • Q

/-- Pointwise evaluation of `keplerOrbitPos`. -/
@[simp] theorem keplerOrbitPos_apply (a e : ℝ) (P Q : EuclideanSpace ℝ (Fin 3)) (E : ℝ) :
    keplerOrbitPos a e P Q E =
      (a * (Real.cos E - e)) • P + (a * √(1 - e ^ 2) * Real.sin E) • Q := by rfl

/-- Instantaneous radial unit vector `r̂(E)` in the perifocal frame `(P, Q)`. -/
def keplerRadialUnit (e : ℝ) (P Q : EuclideanSpace ℝ (Fin 3)) (E : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 / (1 - e * Real.cos E)) •
    ((Real.cos E - e) • P + (√(1 - e ^ 2) * Real.sin E) • Q)

/-- Pointwise evaluation of `keplerRadialUnit`. -/
@[simp] theorem keplerRadialUnit_apply (e : ℝ) (P Q : EuclideanSpace ℝ (Fin 3)) (E : ℝ) :
    keplerRadialUnit e P Q E =
      (1 / (1 - e * Real.cos E)) •
        ((Real.cos E - e) • P + (√(1 - e ^ 2) * Real.sin E) • Q) := by rfl

/-- Instantaneous in-plane transverse unit vector `t̂(E) = ĥ × r̂(E)` in `(P, Q)`. -/
def keplerTransverseUnit (e : ℝ) (P Q : EuclideanSpace ℝ (Fin 3)) (E : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 / (1 - e * Real.cos E)) •
    ((-(√(1 - e ^ 2) * Real.sin E)) • P + (Real.cos E - e) • Q)

/-- Pointwise evaluation of `keplerTransverseUnit`. -/
@[simp] theorem keplerTransverseUnit_apply (e : ℝ) (P Q : EuclideanSpace ℝ (Fin 3)) (E : ℝ) :
    keplerTransverseUnit e P Q E =
      (1 / (1 - e * Real.cos E)) •
        ((-(√(1 - e ^ 2) * Real.sin E)) • P + (Real.cos E - e) • Q) := by rfl

/-- Radial partial derivative `∂r/∂M = (a * e * sin E) / (1 - e * cos E)`. -/
def radialDerivM (a e E : ℝ) : ℝ := (a * e * Real.sin E) / (1 - e * Real.cos E)

/-- Pointwise evaluation of `radialDerivM`. -/
@[simp] theorem radialDerivM_apply (a e E : ℝ) :
    radialDerivM a e E = (a * e * Real.sin E) / (1 - e * Real.cos E) := by rfl

/-- Transverse partial derivative `r * ∂θ/∂M = (a * √(1 - e ^ 2)) / (1 - e * cos E)`. -/
def transverseDerivM (a e E : ℝ) : ℝ := (a * √(1 - e ^ 2)) / (1 - e * Real.cos E)

/-- Pointwise evaluation of `transverseDerivM`. -/
@[simp] theorem transverseDerivM_apply (a e E : ℝ) :
    transverseDerivM a e E = (a * √(1 - e ^ 2)) / (1 - e * Real.cos E) := by rfl

/-- Partial derivative `∂r_vec/∂M` of the elliptic position vector in `(P, Q)`. -/
def keplerOrbitPosDerivM (a e : ℝ) (P Q : EuclideanSpace ℝ (Fin 3)) (E : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (-(a * Real.sin E) / (1 - e * Real.cos E)) • P +
    (a * √(1 - e ^ 2) * Real.cos E / (1 - e * Real.cos E)) • Q

/-- Pointwise evaluation of `keplerOrbitPosDerivM`. -/
@[simp] theorem keplerOrbitPosDerivM_apply (a e : ℝ) (P Q : EuclideanSpace ℝ (Fin 3)) (E : ℝ) :
    keplerOrbitPosDerivM a e P Q E =
      (-(a * Real.sin E) / (1 - e * Real.cos E)) • P +
        (a * √(1 - e ^ 2) * Real.cos E / (1 - e * Real.cos E)) • Q := by rfl

/-- Eccentric anomaly `E(M)` inverting Kepler's equation `M = E - e * sin E`. -/
def eccentricAnomaly (e M : ℝ) : ℝ := Function.invFun (keplerMeanAnomaly e) M

/-- Unapplied definitional equality for `eccentricAnomaly`. -/
theorem eccentricAnomaly_def (e : ℝ) :
    eccentricAnomaly e = Function.invFun (keplerMeanAnomaly e) := by rfl

section EllipticOrbit

variable {a e : ℝ} {P Q : EuclideanSpace ℝ (Fin 3)}

private theorem one_sub_mul_cos_pos (he0 : 0 ≤ e) (he1 : e < 1) (E : ℝ) :
    0 < 1 - e * Real.cos E := by nlinarith [Real.cos_le_one E]

private theorem perifocal_pythag {E : ℝ} (he1 : e ^ 2 ≤ 1) :
    (Real.cos E - e) ^ 2 + (√(1 - e ^ 2) * Real.sin E) ^ 2 = (1 - e * Real.cos E) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith [Real.sin_sq_add_cos_sq E]

private theorem norm_linear_comb_orthonormal
    (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (hPQ : ⟪P, Q⟫_ℝ = 0) (α β : ℝ) :
    ‖α • P + β • Q‖ ^ 2 = α ^ 2 + β ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, hP, hQ, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right, hPQ]; ring

private theorem sqrt_one_sub_sq_div_one_sub (he0 : 0 ≤ e) (he1 : e < 1) :
    √(1 - e ^ 2) / (1 - e) = √((1 + e) / (1 - e)) := by
  have h1me : 0 < 1 - e := by linarith
  have h1pe : 0 < 1 + e := by linarith
  rw [Real.sqrt_div h1pe.le, show 1 - e ^ 2 = (1 + e) * (1 - e) by ring, Real.sqrt_mul h1pe.le]
  have hne := (Real.sqrt_pos.mpr h1me).ne'; field_simp; rw [Real.sq_sqrt h1me.le]

private theorem sqrt_one_sub_sq_div_one_add (he0 : 0 ≤ e) (he1 : e < 1) :
    √(1 - e ^ 2) / (1 + e) = √((1 - e) / (1 + e)) := by
  have h1me : 0 < 1 - e := by linarith
  have h1pe : 0 < 1 + e := by linarith
  rw [Real.sqrt_div h1me.le, show 1 - e ^ 2 = (1 - e) * (1 + e) by ring, Real.sqrt_mul h1me.le]
  have hne := (Real.sqrt_pos.mpr h1pe).ne'; field_simp; rw [Real.sq_sqrt h1pe.le]

/-- Derivative of Kepler's mean-anomaly map `E ↦ E - e * sin E`. -/
theorem hasDerivAt_keplerMeanAnomaly (e E : ℝ) :
    HasDerivAt (keplerMeanAnomaly e) (1 - e * Real.cos E) E :=
  ((hasDerivAt_id' E).sub ((Real.hasDerivAt_sin E).const_mul e)).congr_deriv (by ring)

/-- Kepler's map `E ↦ E - e * sin E` is strictly increasing for `0 ≤ e < 1`. -/
theorem strictMono_keplerMeanAnomaly (he0 : 0 ≤ e) (he1 : e < 1) :
    StrictMono (keplerMeanAnomaly e) :=
  strictMono_of_deriv_pos fun E ↦ by
    rw [(hasDerivAt_keplerMeanAnomaly e E).deriv]; exact one_sub_mul_cos_pos he0 he1 E

/-- Kepler's map `E ↦ E - e * sin E` is a bijection `ℝ → ℝ` for `0 ≤ e < 1`. -/
theorem bijective_keplerMeanAnomaly (he0 : 0 ≤ e) (he1 : e < 1) :
    Function.Bijective (keplerMeanAnomaly e) := by
  refine ⟨(strictMono_keplerMeanAnomaly he0 he1).injective, fun M ↦ ?_⟩
  have hcont : Continuous (keplerMeanAnomaly e) := by
    change Continuous (fun E ↦ E - e * Real.sin E); fun_prop
  have hmem : M ∈ Icc (keplerMeanAnomaly e (M - e)) (keplerMeanAnomaly e (M + e)) :=
    ⟨by simp only [keplerMeanAnomaly_apply]; nlinarith [Real.neg_one_le_sin (M - e)],
     by simp only [keplerMeanAnomaly_apply]; nlinarith [Real.sin_le_one (M + e)]⟩
  obtain ⟨E, _, hE⟩ :=
    intermediate_value_Icc (by linarith : M - e ≤ M + e) hcont.continuousOn hmem
  exact ⟨E, hE⟩

/-- Right-inverse identity: `keplerMeanAnomaly e (eccentricAnomaly e M) = M`. -/
theorem keplerMeanAnomaly_eccentricAnomaly (he0 : 0 ≤ e) (he1 : e < 1) (M : ℝ) :
    keplerMeanAnomaly e (eccentricAnomaly e M) = M :=
  Function.rightInverse_invFun (bijective_keplerMeanAnomaly he0 he1).2 M

/-- Left-inverse identity: `eccentricAnomaly e (keplerMeanAnomaly e E) = E`. -/
theorem eccentricAnomaly_keplerMeanAnomaly (he0 : 0 ≤ e) (he1 : e < 1) (E : ℝ) :
    eccentricAnomaly e (keplerMeanAnomaly e E) = E :=
  Function.leftInverse_invFun (bijective_keplerMeanAnomaly he0 he1).1 E

/-- Quasi-periodicity of the eccentric anomaly: `E(M + 2π) = E(M) + 2π`. -/
theorem eccentricAnomaly_add_two_pi (he0 : 0 ≤ e) (he1 : e < 1) (M : ℝ) :
    eccentricAnomaly e (M + 2 * Real.pi) = eccentricAnomaly e M + 2 * Real.pi := by
  apply (bijective_keplerMeanAnomaly he0 he1).1
  rw [keplerMeanAnomaly_eccentricAnomaly he0 he1, keplerMeanAnomaly_apply, Real.sin_add_two_pi]
  have h := keplerMeanAnomaly_eccentricAnomaly he0 he1 M
  rw [keplerMeanAnomaly_apply] at h; linarith

/-- Global continuity of the eccentric anomaly `M ↦ E(M)` for `0 ≤ e < 1`. -/
theorem continuous_eccentricAnomaly (he0 : 0 ≤ e) (he1 : e < 1) :
    Continuous (eccentricAnomaly e) := by
  let iso : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (keplerMeanAnomaly e)
    (strictMono_keplerMeanAnomaly he0 he1) (bijective_keplerMeanAnomaly he0 he1).2
  have hsymm : (iso.symm : ℝ → ℝ) = eccentricAnomaly e := by
    ext M; apply (bijective_keplerMeanAnomaly he0 he1).1
    rw [keplerMeanAnomaly_eccentricAnomaly he0 he1]; exact iso.apply_symm_apply M
  rw [← hsymm]; exact iso.symm.continuous

/-- Derivative of the eccentric anomaly: `dE/dM = 1 / (1 - e * cos(E(M)))`. -/
theorem hasDerivAt_eccentricAnomaly (he0 : 0 ≤ e) (he1 : e < 1) (M : ℝ) :
    HasDerivAt (eccentricAnomaly e)
      (1 / (1 - e * Real.cos (eccentricAnomaly e M))) M := by
  simpa [one_div] using HasDerivAt.of_local_left_inverse
    (continuous_eccentricAnomaly he0 he1).continuousAt
    (hasDerivAt_keplerMeanAnomaly e (eccentricAnomaly e M))
    (one_sub_mul_cos_pos he0 he1 (eccentricAnomaly e M)).ne'
    (Eventually.of_forall (keplerMeanAnomaly_eccentricAnomaly he0 he1))

/-- The Euclidean norm of `keplerOrbitPos a e P Q E` equals `keplerRadius a e E`. -/
theorem norm_keplerOrbitPos (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (hPQ : ⟪P, Q⟫_ℝ = 0) (E : ℝ) :
    ‖keplerOrbitPos a e P Q E‖ = keplerRadius a e E := by
  have hrad_pos : 0 < keplerRadius a e E := mul_pos ha (one_sub_mul_cos_pos he0 he1 E)
  have hsq : ‖keplerOrbitPos a e P Q E‖ ^ 2 = (keplerRadius a e E) ^ 2 := by
    rw [keplerOrbitPos_apply, norm_linear_comb_orthonormal hP hQ hPQ, keplerRadius_apply]
    have hpy := perifocal_pythag (e := e) (E := E) (by nlinarith)
    calc (a * (Real.cos E - e)) ^ 2 + (a * √(1 - e ^ 2) * Real.sin E) ^ 2
        = a ^ 2 * ((Real.cos E - e) ^ 2 + (√(1 - e ^ 2) * Real.sin E) ^ 2) := by ring
      _ = (a * (1 - e * Real.cos E)) ^ 2 := by rw [hpy]; ring
  nlinarith [norm_nonneg (keplerOrbitPos a e P Q E), hrad_pos]

/-- The radial unit vector equals `‖r‖⁻¹ • r` along the reference ellipse. -/
theorem keplerRadialUnit_eq_inv_norm_smul (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (hPQ : ⟪P, Q⟫_ℝ = 0) (E : ℝ) :
    keplerRadialUnit e P Q E = ‖keplerOrbitPos a e P Q E‖⁻¹ • keplerOrbitPos a e P Q E := by
  rw [norm_keplerOrbitPos ha he0 he1 hP hQ hPQ E, keplerRadialUnit_apply, keplerOrbitPos_apply,
    keplerRadius_apply, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  have hane := ha.ne'; have hden := (one_sub_mul_cos_pos he0 he1 E).ne'
  congr 1 <;> congr 1 <;> field_simp

/-- The radial vector `keplerRadialUnit e P Q E` has unit norm. -/
theorem norm_keplerRadialUnit (he0 : 0 ≤ e) (he1 : e < 1)
    (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (hPQ : ⟪P, Q⟫_ℝ = 0) (E : ℝ) :
    ‖keplerRadialUnit e P Q E‖ = 1 := by
  have hpos := one_sub_mul_cos_pos he0 he1 E
  have hsq : ‖keplerRadialUnit e P Q E‖ ^ 2 = 1 ^ 2 := by
    rw [keplerRadialUnit_apply, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      norm_linear_comb_orthonormal hP hQ hPQ, perifocal_pythag (by nlinarith)]
    have hne := hpos.ne'; field_simp
  nlinarith [norm_nonneg (keplerRadialUnit e P Q E)]

/-- The transverse vector `keplerTransverseUnit e P Q E` has unit norm. -/
theorem norm_keplerTransverseUnit (he0 : 0 ≤ e) (he1 : e < 1)
    (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (hPQ : ⟪P, Q⟫_ℝ = 0) (E : ℝ) :
    ‖keplerTransverseUnit e P Q E‖ = 1 := by
  have hpos := one_sub_mul_cos_pos he0 he1 E
  have hsq : ‖keplerTransverseUnit e P Q E‖ ^ 2 = 1 ^ 2 := by
    rw [keplerTransverseUnit_apply, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      norm_linear_comb_orthonormal hP hQ hPQ,
      show (-(√(1 - e ^ 2) * Real.sin E)) ^ 2 + (Real.cos E - e) ^ 2 = (1 - e * Real.cos E) ^ 2
        by linarith [perifocal_pythag (e := e) (E := E) (by nlinarith)]]
    have hne := hpos.ne'; field_simp
  nlinarith [norm_nonneg (keplerTransverseUnit e P Q E)]

/-- The radial and transverse unit vectors are orthogonal. -/
theorem inner_keplerRadialUnit_keplerTransverseUnit
    (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (hPQ : ⟪P, Q⟫_ℝ = 0) (E : ℝ) :
    ⟪keplerRadialUnit e P Q E, keplerTransverseUnit e P Q E⟫_ℝ = 0 := by
  have hQP : ⟪Q, P⟫_ℝ = 0 := by rw [real_inner_comm, hPQ]
  simp only [keplerRadialUnit_apply, keplerTransverseUnit_apply, real_inner_smul_left,
    real_inner_smul_right, inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, hP, hQ,
    hPQ, hQP]
  ring

/-- The transverse unit vector satisfies `t̂(E) = ĥ × r̂(E)`, where `ĥ = P × Q`. -/
theorem crossProduct_normal_keplerRadialUnit
    (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (hPQ : ⟪P, Q⟫_ℝ = 0) (E : ℝ) :
    WithLp.toLp 2 (crossProduct (crossProduct P.ofLp Q.ofLp) (keplerRadialUnit e P Q E).ofLp) =
      keplerTransverseUnit e P Q E := by
  have hdot : ∀ u v : EuclideanSpace ℝ (Fin 3), u.ofLp ⬝ᵥ v.ofLp = ⟪u, v⟫_ℝ := fun u v ↦ by
    simp [dotProduct, EuclideanSpace.inner_eq_star_dotProduct, mul_comm]
  have hPP : P.ofLp ⬝ᵥ P.ofLp = 1 := by rw [hdot, real_inner_self_eq_norm_sq, hP]; norm_num
  have hQQ : Q.ofLp ⬝ᵥ Q.ofLp = 1 := by rw [hdot, real_inner_self_eq_norm_sq, hQ]; norm_num
  have hHP : crossProduct (crossProduct P.ofLp Q.ofLp) P.ofLp = Q.ofLp := by
    rw [cross_cross_eq_smul_sub_smul, hPP, hdot, real_inner_comm, hPQ]; simp
  have hHQ : crossProduct (crossProduct P.ofLp Q.ofLp) Q.ofLp = -P.ofLp := by
    rw [cross_cross_eq_smul_sub_smul, hdot, hPQ, hQQ]; simp
  apply WithLp.ofLp_injective 2
  simp only [keplerRadialUnit_apply, keplerTransverseUnit_apply,
    WithLp.ofLp_smul, WithLp.ofLp_add, map_smul, map_add, hHP, hHQ]
  ext i
  simp only [one_div, smul_neg, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.neg_apply, neg_smul]
  ring

/-- Derivative of orbital radius with respect to mean anomaly `M`: `∂r/∂M = radialDerivM`. -/
theorem hasDerivAt_keplerRadius_comp_eccentricAnomaly (he0 : 0 ≤ e) (he1 : e < 1) (M : ℝ) :
    HasDerivAt (fun m ↦ keplerRadius a e (eccentricAnomaly e m))
      (radialDerivM a e (eccentricAnomaly e M)) M := by
  have hr : HasDerivAt (keplerRadius a e) (a * (e * Real.sin (eccentricAnomaly e M)))
      (eccentricAnomaly e M) :=
    (((hasDerivAt_const _ (1 : ℝ)).sub
      ((Real.hasDerivAt_cos (eccentricAnomaly e M)).const_mul e)).const_mul a).congr_deriv
      (by ring)
  have hcomp : HasDerivAt (fun m ↦ keplerRadius a e (eccentricAnomaly e m))
      (a * (e * Real.sin (eccentricAnomaly e M)) *
        (1 / (1 - e * Real.cos (eccentricAnomaly e M)))) M :=
    hr.comp M (hasDerivAt_eccentricAnomaly he0 he1 M)
  exact hcomp.congr_deriv <| by rw [radialDerivM_apply]; ring

/-- Derivative of the elliptic position vector with respect to mean anomaly `M`. -/
theorem hasDerivAt_keplerOrbitPos_comp_eccentricAnomaly (he0 : 0 ≤ e) (he1 : e < 1) (M : ℝ) :
    HasDerivAt (fun m ↦ keplerOrbitPos a e P Q (eccentricAnomaly e m))
      (keplerOrbitPosDerivM a e P Q (eccentricAnomaly e M)) M := by
  have hx : HasDerivAt (fun u ↦ a * (Real.cos u - e))
      (-(a * Real.sin (eccentricAnomaly e M))) (eccentricAnomaly e M) :=
    (((Real.hasDerivAt_cos _).sub (hasDerivAt_const _ e)).const_mul a).congr_deriv (by ring)
  have hy : HasDerivAt (fun u ↦ a * √(1 - e ^ 2) * Real.sin u)
      (a * √(1 - e ^ 2) * Real.cos (eccentricAnomaly e M)) (eccentricAnomaly e M) :=
    ((Real.hasDerivAt_sin _).const_mul (a * √(1 - e ^ 2))).congr_deriv (by ring)
  have hpos : HasDerivAt (keplerOrbitPos a e P Q)
      ((-(a * Real.sin (eccentricAnomaly e M))) • P +
        (a * √(1 - e ^ 2) * Real.cos (eccentricAnomaly e M)) • Q) (eccentricAnomaly e M) :=
    (hx.smul_const P).add (hy.smul_const Q)
  have hcomp : HasDerivAt (fun m ↦ keplerOrbitPos a e P Q (eccentricAnomaly e m))
      ((1 / (1 - e * Real.cos (eccentricAnomaly e M))) •
        ((-(a * Real.sin (eccentricAnomaly e M))) • P +
          (a * √(1 - e ^ 2) * Real.cos (eccentricAnomaly e M)) • Q)) M :=
    hpos.scomp M (hasDerivAt_eccentricAnomaly he0 he1 M)
  exact hcomp.congr_deriv <| by
    rw [keplerOrbitPosDerivM_apply, smul_add, smul_smul, smul_smul]; congr 1 <;> congr 1 <;> ring

/-- Exact radial-transverse decomposition of `∂r_vec/∂M`. -/
theorem keplerOrbitPosDerivM_eq_radial_add_transverse (he0 : 0 ≤ e) (he1 : e < 1) (E : ℝ) :
    keplerOrbitPosDerivM a e P Q E =
      radialDerivM a e E • keplerRadialUnit e P Q E +
        transverseDerivM a e E • keplerTransverseUnit e P Q E := by
  have hden := (one_sub_mul_cos_pos he0 he1 E).ne'
  simp only [keplerOrbitPosDerivM_apply, radialDerivM_apply, transverseDerivM_apply,
    keplerRadialUnit_apply, keplerTransverseUnit_apply, smul_add, smul_smul]
  rw [add_add_add_comm, ← add_smul, ← add_smul]
  congr 1
  · congr 1; field_simp; rw [Real.sq_sqrt (by nlinarith)]; ring
  · congr 1; field_simp
    rw [show Real.sin E ^ 2 = 1 - Real.cos E ^ 2 by linarith [Real.sin_sq_add_cos_sq E]]; ring

/-- Radial projection of `∂r_vec/∂M` equals `radialDerivM`. -/
theorem inner_keplerOrbitPosDerivM_radial (he0 : 0 ≤ e) (he1 : e < 1)
    (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (hPQ : ⟪P, Q⟫_ℝ = 0) (E : ℝ) :
    ⟪keplerOrbitPosDerivM a e P Q E, keplerRadialUnit e P Q E⟫_ℝ = radialDerivM a e E := by
  rw [keplerOrbitPosDerivM_eq_radial_add_transverse he0 he1 E, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_keplerRadialUnit he0 he1 hP hQ hPQ E,
    real_inner_comm (keplerRadialUnit e P Q E) (keplerTransverseUnit e P Q E),
    inner_keplerRadialUnit_keplerTransverseUnit hP hQ hPQ E]
  ring

/-- Transverse projection of `∂r_vec/∂M` equals `transverseDerivM`. -/
theorem inner_keplerOrbitPosDerivM_transverse (he0 : 0 ≤ e) (he1 : e < 1)
    (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (hPQ : ⟪P, Q⟫_ℝ = 0) (E : ℝ) :
    ⟪keplerOrbitPosDerivM a e P Q E, keplerTransverseUnit e P Q E⟫_ℝ =
      transverseDerivM a e E := by
  rw [keplerOrbitPosDerivM_eq_radial_add_transverse he0 he1 E, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_keplerTransverseUnit he0 he1 hP hQ hPQ E,
    inner_keplerRadialUnit_keplerTransverseUnit hP hQ hPQ E]
  ring

/-- For any differentiable true-anomaly lift `θ(M)`, `r * ∂θ/∂M = transverseDerivM`. -/
theorem keplerRadius_mul_deriv_trueAnomaly (he0 : 0 ≤ e) (he1 : e < 1)
    {θ : ℝ → ℝ} {M θ' : ℝ} (hθ : HasDerivAt θ θ' M)
    (hcos : ∀ m, Real.cos (θ m) =
      (Real.cos (eccentricAnomaly e m) - e) / (1 - e * Real.cos (eccentricAnomaly e m)))
    (hsin : ∀ m, Real.sin (θ m) =
      √(1 - e ^ 2) * Real.sin (eccentricAnomaly e m) /
        (1 - e * Real.cos (eccentricAnomaly e m))) :
    keplerRadius a e (eccentricAnomaly e M) * θ' =
      transverseDerivM a e (eccentricAnomaly e M) := by
  have hr := hasDerivAt_keplerRadius_comp_eccentricAnomaly (a := a) he0 he1 M
  have hE := hasDerivAt_eccentricAnomaly he0 he1 M
  have hdx1 : HasDerivAt (fun m ↦ keplerRadius a e (eccentricAnomaly e m) * Real.cos (θ m))
      (radialDerivM a e (eccentricAnomaly e M) * Real.cos (θ M) +
        keplerRadius a e (eccentricAnomaly e M) * (-Real.sin (θ M) * θ')) M :=
    hr.mul ((Real.hasDerivAt_cos (θ M)).comp M hθ)
  have hdy1 : HasDerivAt (fun m ↦ keplerRadius a e (eccentricAnomaly e m) * Real.sin (θ m))
      (radialDerivM a e (eccentricAnomaly e M) * Real.sin (θ M) +
        keplerRadius a e (eccentricAnomaly e M) * (Real.cos (θ M) * θ')) M :=
    hr.mul ((Real.hasDerivAt_sin (θ M)).comp M hθ)
  have hdx2 : HasDerivAt (fun m ↦ keplerRadius a e (eccentricAnomaly e m) * Real.cos (θ m))
      (-(a * Real.sin (eccentricAnomaly e M)) / (1 - e * Real.cos (eccentricAnomaly e M))) M := by
    rw [show (fun m ↦ keplerRadius a e (eccentricAnomaly e m) * Real.cos (θ m)) =
        fun m ↦ a * (Real.cos (eccentricAnomaly e m) - e) by
      ext m; rw [keplerRadius_apply, hcos m]
      have hne := (one_sub_mul_cos_pos he0 he1 (eccentricAnomaly e m)).ne'; field_simp]
    have h1 : HasDerivAt (fun u ↦ a * (Real.cos u - e))
        (-(a * Real.sin (eccentricAnomaly e M))) (eccentricAnomaly e M) :=
      (((Real.hasDerivAt_cos _).sub (hasDerivAt_const _ e)).const_mul a).congr_deriv (by ring)
    have h2 : HasDerivAt (fun m ↦ a * (Real.cos (eccentricAnomaly e m) - e))
        (-(a * Real.sin (eccentricAnomaly e M)) *
          (1 / (1 - e * Real.cos (eccentricAnomaly e M)))) M := h1.comp M hE
    exact h2.congr_deriv (by ring)
  have hdy2 : HasDerivAt (fun m ↦ keplerRadius a e (eccentricAnomaly e m) * Real.sin (θ m))
      (a * √(1 - e ^ 2) * Real.cos (eccentricAnomaly e M) /
        (1 - e * Real.cos (eccentricAnomaly e M))) M := by
    rw [show (fun m ↦ keplerRadius a e (eccentricAnomaly e m) * Real.sin (θ m)) =
        fun m ↦ a * √(1 - e ^ 2) * Real.sin (eccentricAnomaly e m) by
      ext m; rw [keplerRadius_apply, hsin m]
      have hne := (one_sub_mul_cos_pos he0 he1 (eccentricAnomaly e m)).ne'; field_simp]
    have h1 : HasDerivAt (fun u ↦ a * √(1 - e ^ 2) * Real.sin u)
        (a * √(1 - e ^ 2) * Real.cos (eccentricAnomaly e M)) (eccentricAnomaly e M) :=
      ((Real.hasDerivAt_sin _).const_mul (a * √(1 - e ^ 2))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun m ↦ a * √(1 - e ^ 2) * Real.sin (eccentricAnomaly e m))
        (a * √(1 - e ^ 2) * Real.cos (eccentricAnomaly e M) *
          (1 / (1 - e * Real.cos (eccentricAnomaly e M)))) M := h1.comp M hE
    exact h2.congr_deriv (by ring)
  have hcomb : keplerRadius a e (eccentricAnomaly e M) * θ' *
      (Real.sin (θ M) ^ 2 + Real.cos (θ M) ^ 2) =
      Real.cos (θ M) * (a * √(1 - e ^ 2) * Real.cos (eccentricAnomaly e M) /
        (1 - e * Real.cos (eccentricAnomaly e M))) -
        Real.sin (θ M) * (-(a * Real.sin (eccentricAnomaly e M)) /
          (1 - e * Real.cos (eccentricAnomaly e M))) := by
    linear_combination Real.cos (θ M) * (hdy1.unique hdy2) - Real.sin (θ M) * (hdx1.unique hdx2)
  rw [Real.sin_sq_add_cos_sq, mul_one, hcos M, hsin M] at hcomb
  rw [hcomb, transverseDerivM_apply]
  have hden_ne := (one_sub_mul_cos_pos he0 he1 (eccentricAnomaly e M)).ne'
  have hnum : (Real.cos (eccentricAnomaly e M) - e) * Real.cos (eccentricAnomaly e M) +
      Real.sin (eccentricAnomaly e M) * Real.sin (eccentricAnomaly e M) =
      1 - e * Real.cos (eccentricAnomaly e M) := by
    nlinarith [Real.sin_sq_add_cos_sq (eccentricAnomaly e M)]
  have hstep : (Real.cos (eccentricAnomaly e M) - e) / (1 - e * Real.cos (eccentricAnomaly e M)) *
        (a * √(1 - e ^ 2) * Real.cos (eccentricAnomaly e M) /
          (1 - e * Real.cos (eccentricAnomaly e M))) -
      √(1 - e ^ 2) * Real.sin (eccentricAnomaly e M) / (1 - e * Real.cos (eccentricAnomaly e M)) *
        (-(a * Real.sin (eccentricAnomaly e M)) / (1 - e * Real.cos (eccentricAnomaly e M))) =
      a * √(1 - e ^ 2) *
        ((Real.cos (eccentricAnomaly e M) - e) * Real.cos (eccentricAnomaly e M) +
          Real.sin (eccentricAnomaly e M) * Real.sin (eccentricAnomaly e M)) /
        (1 - e * Real.cos (eccentricAnomaly e M)) ^ 2 := by field_simp; ring
  rw [hstep, hnum]; field_simp

/-- Sharp radial envelope bound: `|radialDerivM a e E| ≤ a * e / √(1 - e ^ 2)`. -/
theorem abs_radialDerivM_le (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) (E : ℝ) :
    |radialDerivM a e E| ≤ a * e / √(1 - e ^ 2) := by
  have hden_pos := one_sub_mul_cos_pos he0 he1 E
  have hsq_pos : 0 < √(1 - e ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  rw [radialDerivM_apply, abs_div, abs_of_pos hden_pos, abs_mul, abs_mul,
    abs_of_pos ha, abs_of_nonneg he0, div_le_div_iff₀ hden_pos hsq_pos]
  have hkey : √(1 - e ^ 2) * |Real.sin E| ≤ 1 - e * Real.cos E := by
    have hsq : (√(1 - e ^ 2) * |Real.sin E|) ^ 2 ≤ (1 - e * Real.cos E) ^ 2 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt (by nlinarith)]
      nlinarith [Real.sin_sq_add_cos_sq E, sq_nonneg (Real.cos E - e)]
    nlinarith [mul_nonneg hsq_pos.le (abs_nonneg (Real.sin E)), hden_pos]
  nlinarith [mul_nonneg ha.le he0]

/-- Attainment of the radial envelope maximum at `E = arccos e` (`cos E = e`). -/
theorem abs_radialDerivM_arccos (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    |radialDerivM a e (Real.arccos e)| = a * e / √(1 - e ^ 2) := by
  rw [radialDerivM_apply, Real.cos_arccos (by linarith) he1.le, Real.sin_arccos]
  have hsq_pos : 0 < √(1 - e ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hval : a * e * √(1 - e ^ 2) / (1 - e * e) = a * e / √(1 - e ^ 2) := by
    have hne := hsq_pos.ne'; have hden_ne : 1 - e ^ 2 ≠ 0 := by nlinarith
    rw [show 1 - e * e = 1 - e ^ 2 by ring]; field_simp; rw [Real.sq_sqrt (by nlinarith)]
  rw [hval, abs_of_nonneg (by positivity)]

/-- The maximum of `|∂r/∂M|` over all eccentric anomalies is `a * e / √(1 - e ^ 2)`. -/
theorem isGreatest_range_abs_radialDerivM (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    IsGreatest (range (fun E ↦ |radialDerivM a e E|)) (a * e / √(1 - e ^ 2)) :=
  ⟨⟨Real.arccos e, abs_radialDerivM_arccos ha he0 he1⟩, by
    rintro _ ⟨E, rfl⟩; exact abs_radialDerivM_le ha he0 he1 E⟩

/-- Strict positivity of `transverseDerivM a e E` for `a > 0` and `0 ≤ e < 1`. -/
theorem transverseDerivM_pos (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) (E : ℝ) :
    0 < transverseDerivM a e E :=
  div_pos (mul_pos ha (Real.sqrt_pos.mpr (by nlinarith))) (one_sub_mul_cos_pos he0 he1 E)

/-- Uniform positive lower bound: `a * √((1 - e) / (1 + e)) ≤ transverseDerivM a e E`. -/
theorem transverseDerivM_ge_min (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) (E : ℝ) :
    a * √((1 - e) / (1 + e)) ≤ transverseDerivM a e E := by
  rw [transverseDerivM_apply, ← sqrt_one_sub_sq_div_one_add he0 he1, ← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (one_sub_mul_cos_pos he0 he1 E)
    (by nlinarith [Real.neg_one_le_cos E])

/-- Sharp transverse envelope bound: `|transverseDerivM a e E| ≤ a * √((1 + e) / (1 - e))`. -/
theorem abs_transverseDerivM_le (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) (E : ℝ) :
    |transverseDerivM a e E| ≤ a * √((1 + e) / (1 - e)) := by
  rw [abs_of_pos (transverseDerivM_pos ha he0 he1 E), transverseDerivM_apply,
    ← sqrt_one_sub_sq_div_one_sub he0 he1, ← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by nlinarith [Real.cos_le_one E])

/-- Attainment of the transverse envelope maximum at periapsis `E = 0`. -/
theorem abs_transverseDerivM_zero (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    |transverseDerivM a e 0| = a * √((1 + e) / (1 - e)) := by
  rw [abs_of_pos (transverseDerivM_pos ha he0 he1 0), transverseDerivM_apply, Real.cos_zero,
    mul_one, ← sqrt_one_sub_sq_div_one_sub he0 he1, mul_div_assoc]

/-- The maximum of `|r * ∂θ/∂M|` over all eccentric anomalies is `a * √((1 + e) / (1 - e))`. -/
theorem isGreatest_range_abs_transverseDerivM (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    IsGreatest (range (fun E ↦ |transverseDerivM a e E|)) (a * √((1 + e) / (1 - e))) :=
  ⟨⟨0, abs_transverseDerivM_zero ha he0 he1⟩, by
    rintro _ ⟨E, rfl⟩; exact abs_transverseDerivM_le ha he0 he1 E⟩

end EllipticOrbit

/-- Linearized radial secular envelope rate `R_R = (3 / 2) * n * |δa| * (e / √(1 - e ^ 2))`. -/
def radialSecularRate (n da e : ℝ) : ℝ :=
  (3 / 2) * n * |da| * (e / √(1 - e ^ 2))

/-- Pointwise evaluation of `radialSecularRate`. -/
@[simp] theorem radialSecularRate_apply (n da e : ℝ) :
    radialSecularRate n da e = (3 / 2) * n * |da| * (e / √(1 - e ^ 2)) := by rfl

/-- Linearized transverse secular envelope rate
`R_T = (3 / 2) * n * |δa| * √((1 + e) / (1 - e))`. -/
def transverseSecularRate (n da e : ℝ) : ℝ :=
  (3 / 2) * n * |da| * √((1 + e) / (1 - e))

/-- Pointwise evaluation of `transverseSecularRate`. -/
@[simp] theorem transverseSecularRate_apply (n da e : ℝ) :
    transverseSecularRate n da e = (3 / 2) * n * |da| * √((1 + e) / (1 - e)) := by rfl

/-- For a circular reference orbit (`e = 0`), the radial secular envelope rate vanishes. -/
theorem radialSecularRate_zero_ecc (n da : ℝ) : radialSecularRate n da 0 = 0 := by
  simp [radialSecularRate]

private theorem abs_secular_coeff {n da a : ℝ} (hn : 0 < n) (ha : 0 < a) :
    |-(3 * n * da) / (2 * a)| = 3 * n * |da| / (2 * a) := by
  rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
    abs_of_pos hn, abs_of_pos (mul_pos two_pos ha)]

/-- `radialSecularRate` equals `|δn|` times the maximum radial coefficient. -/
theorem radialSecularRate_eq_abs_deltaMeanMotion_mul {μ a e : ℝ}
    {v δ : EuclideanSpace ℝ (Fin 3)} (hμ : 0 < μ) (ha : 0 < a) :
    radialSecularRate (meanMotion μ a) (deltaSemimajorAxis μ a v δ) e =
      |deltaMeanMotion μ a v δ| * (a * e / √(1 - e ^ 2)) := by
  rw [radialSecularRate_apply, deltaMeanMotion_apply,
    abs_secular_coeff (meanMotion_pos hμ ha) ha]
  have hane := ha.ne'; field_simp

/-- `transverseSecularRate` equals `|δn|` times the maximum transverse coefficient. -/
theorem transverseSecularRate_eq_abs_deltaMeanMotion_mul {μ a e : ℝ}
    {v δ : EuclideanSpace ℝ (Fin 3)} (hμ : 0 < μ) (ha : 0 < a) :
    transverseSecularRate (meanMotion μ a) (deltaSemimajorAxis μ a v δ) e =
      |deltaMeanMotion μ a v δ| * (a * √((1 + e) / (1 - e))) := by
  rw [transverseSecularRate_apply, deltaMeanMotion_apply,
    abs_secular_coeff (meanMotion_pos hμ ha) ha]
  have hane := ha.ne'; field_simp

/-- Ratio of linearized secular envelope rates: `R_R / R_T = e / (1 + e)`. -/
theorem radialSecularRate_div_transverseSecularRate {n da e : ℝ}
    (hn : 0 < n) (hda : da ≠ 0) (he0 : 0 ≤ e) (he1 : e < 1) :
    radialSecularRate n da e / transverseSecularRate n da e = e / (1 + e) := by
  rw [radialSecularRate_apply, transverseSecularRate_apply]
  have h1pe : 0 < 1 + e := by linarith
  have h1me : 0 < 1 - e := by linarith
  have hfac : (3 / 2) * n * |da| ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hfac, ← sqrt_one_sub_sq_div_one_sub he0 he1]
  have hsq_ne := (Real.sqrt_pos.mpr (by nlinarith : 0 < 1 - e ^ 2)).ne'
  field_simp; rw [Real.sq_sqrt (by nlinarith)]; ring

/-- Pointwise radial secular envelope bound along the reference orbit. -/
theorem abs_inner_secularTerm_radial_le {a e n t₀ M₀ da : ℝ}
    {P Q : EuclideanSpace ℝ (Fin 3)} (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) (hn : 0 < n)
    (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (hPQ : ⟪P, Q⟫_ℝ = 0) (t : ℝ) :
    |⟪((-(3 * n * da) / (2 * a)) * (t - t₀)) •
        keplerOrbitPosDerivM a e P Q (eccentricAnomaly e (M₀ + n * (t - t₀))),
        keplerRadialUnit e P Q (eccentricAnomaly e (M₀ + n * (t - t₀)))⟫_ℝ| ≤
      radialSecularRate n da e * |t - t₀| := by
  rw [real_inner_smul_left, inner_keplerOrbitPosDerivM_radial he0 he1 hP hQ hPQ,
    abs_mul, abs_mul, abs_secular_coeff hn ha]
  calc 3 * n * |da| / (2 * a) * |t - t₀| *
        |radialDerivM a e (eccentricAnomaly e (M₀ + n * (t - t₀)))|
      ≤ 3 * n * |da| / (2 * a) * |t - t₀| * (a * e / √(1 - e ^ 2)) :=
        mul_le_mul_of_nonneg_left (abs_radialDerivM_le ha he0 he1 _) (by positivity)
    _ = radialSecularRate n da e * |t - t₀| := by
        rw [radialSecularRate_apply]; have hane := ha.ne'; field_simp

/-- Pointwise transverse secular envelope bound along the reference orbit. -/
theorem abs_inner_secularTerm_transverse_le {a e n t₀ M₀ da : ℝ}
    {P Q : EuclideanSpace ℝ (Fin 3)} (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) (hn : 0 < n)
    (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (hPQ : ⟪P, Q⟫_ℝ = 0) (t : ℝ) :
    |⟪((-(3 * n * da) / (2 * a)) * (t - t₀)) •
        keplerOrbitPosDerivM a e P Q (eccentricAnomaly e (M₀ + n * (t - t₀))),
        keplerTransverseUnit e P Q (eccentricAnomaly e (M₀ + n * (t - t₀)))⟫_ℝ| ≤
      transverseSecularRate n da e * |t - t₀| := by
  rw [real_inner_smul_left, inner_keplerOrbitPosDerivM_transverse he0 he1 hP hQ hPQ,
    abs_mul, abs_mul, abs_secular_coeff hn ha]
  calc 3 * n * |da| / (2 * a) * |t - t₀| *
        |transverseDerivM a e (eccentricAnomaly e (M₀ + n * (t - t₀)))|
      ≤ 3 * n * |da| / (2 * a) * |t - t₀| * (a * √((1 + e) / (1 - e))) :=
        mul_le_mul_of_nonneg_left (abs_transverseDerivM_le ha he0 he1 _) (by positivity)
    _ = transverseSecularRate n da e * |t - t₀| := by
        rw [transverseSecularRate_apply]; have hane := ha.ne'; field_simp

/-- First-order out-of-plane (cross-track) displacement `c₁ * x_ref(t) + c₂ * y_ref(t)`. -/
def crossTrackVariation (a e n t₀ M₀ c₁ c₂ t : ℝ) : ℝ :=
  c₁ * (a * (Real.cos (eccentricAnomaly e (M₀ + n * (t - t₀))) - e)) +
    c₂ * (a * √(1 - e ^ 2) * Real.sin (eccentricAnomaly e (M₀ + n * (t - t₀))))

/-- Pointwise evaluation of `crossTrackVariation`. -/
@[simp] theorem crossTrackVariation_apply (a e n t₀ M₀ c₁ c₂ t : ℝ) :
    crossTrackVariation a e n t₀ M₀ c₁ c₂ t =
      c₁ * (a * (Real.cos (eccentricAnomaly e (M₀ + n * (t - t₀))) - e)) +
        c₂ * (a * √(1 - e ^ 2) * Real.sin (eccentricAnomaly e (M₀ + n * (t - t₀)))) := by rfl

private theorem meanAnomaly_add_period {n : ℝ} (hn : n ≠ 0) (t₀ M₀ t : ℝ) :
    M₀ + n * (t + 2 * Real.pi / n - t₀) = M₀ + n * (t - t₀) + 2 * Real.pi := by
  field_simp; ring

/-- The cross-track first-order variation is `(2π / n)`-periodic for every impulse. -/
theorem crossTrackVariation_periodic {a e n t₀ M₀ c₁ c₂ : ℝ}
    (he0 : 0 ≤ e) (he1 : e < 1) (hn : n ≠ 0) :
    Function.Periodic (crossTrackVariation a e n t₀ M₀ c₁ c₂) (2 * Real.pi / n) := fun t ↦ by
  simp only [crossTrackVariation_apply, meanAnomaly_add_period hn,
    eccentricAnomaly_add_two_pi he0 he1, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The cross-track first-order variation is uniformly bounded for every impulse. -/
theorem crossTrackVariation_isBounded (a e n t₀ M₀ c₁ c₂ : ℝ) :
    Bornology.IsBounded (range (crossTrackVariation a e n t₀ M₀ c₁ c₂)) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨|c₁| * (|a| * (1 + |e|)) + |c₂| * (|a| * √(1 - e ^ 2)), ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, crossTrackVariation_apply]
  have h1 : |c₁ * (a * (Real.cos (eccentricAnomaly e (M₀ + n * (t - t₀))) - e))| ≤
      |c₁| * (|a| * (1 + |e|)) := by
    rw [abs_mul, abs_mul]
    have hcos : |Real.cos (eccentricAnomaly e (M₀ + n * (t - t₀))) - e| ≤ 1 + |e| :=
      (abs_sub _ _).trans (add_le_add (Real.abs_cos_le_one _) le_rfl)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hcos (abs_nonneg a)) (abs_nonneg c₁)
  have h2 : |c₂ * (a * √(1 - e ^ 2) * Real.sin (eccentricAnomaly e (M₀ + n * (t - t₀))))| ≤
      |c₂| * (|a| * √(1 - e ^ 2)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsin : |a| * √(1 - e ^ 2) * |Real.sin (eccentricAnomaly e (M₀ + n * (t - t₀)))| ≤
        |a| * √(1 - e ^ 2) := by
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
        (mul_nonneg (abs_nonneg a) (Real.sqrt_nonneg _))
    exact mul_le_mul_of_nonneg_left hsin (abs_nonneg c₂)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- First-order in-plane displacement about a bound elliptic reference orbit, decomposed into the
secular mean-anomaly drift `(δn * (t - t₀)) • (∂r_vec/∂M)` and periodic part `p(t)`. -/
def inPlaneVariation (a e n t₀ M₀ da : ℝ)
    (P Q : EuclideanSpace ℝ (Fin 3)) (p : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  ((-(3 * n * da) / (2 * a)) * (t - t₀)) •
      keplerOrbitPosDerivM a e P Q (eccentricAnomaly e (M₀ + n * (t - t₀))) + p t

/-- Pointwise evaluation of `inPlaneVariation`. -/
@[simp] theorem inPlaneVariation_apply (a e n t₀ M₀ da : ℝ)
    (P Q : EuclideanSpace ℝ (Fin 3)) (p : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    inPlaneVariation a e n t₀ M₀ da P Q p t =
      ((-(3 * n * da) / (2 * a)) * (t - t₀)) •
          keplerOrbitPosDerivM a e P Q (eccentricAnomaly e (M₀ + n * (t - t₀))) + p t := by rfl

section InPlaneDichotomy

variable {a e n t₀ M₀ da : ℝ} {P Q : EuclideanSpace ℝ (Fin 3)}
  {p : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The mean-anomaly derivative `t ↦ ∂r_vec/∂M(E(t))` is `(2π / n)`-periodic. -/
theorem keplerOrbitPosDerivM_periodic (he0 : 0 ≤ e) (he1 : e < 1) (hn : n ≠ 0) :
    Function.Periodic
      (fun t ↦ keplerOrbitPosDerivM a e P Q (eccentricAnomaly e (M₀ + n * (t - t₀))))
      (2 * Real.pi / n) := fun t ↦ by
  simp only [keplerOrbitPosDerivM_apply, meanAnomaly_add_period hn,
    eccentricAnomaly_add_two_pi he0 he1, Real.sin_add_two_pi, Real.cos_add_two_pi]

private theorem norm_keplerOrbitPosDerivM_ge (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (hPQ : ⟪P, Q⟫_ℝ = 0) (E : ℝ) :
    a * √((1 - e) / (1 + e)) ≤ ‖keplerOrbitPosDerivM a e P Q E‖ := by
  have hcs := abs_real_inner_le_norm (keplerOrbitPosDerivM a e P Q E)
    (keplerTransverseUnit e P Q E)
  rw [inner_keplerOrbitPosDerivM_transverse he0 he1 hP hQ hPQ E,
    norm_keplerTransverseUnit he0 he1 hP hQ hPQ E, mul_one,
    abs_of_pos (transverseDerivM_pos ha he0 he1 E)] at hcs
  exact (transverseDerivM_ge_min ha he0 he1 E).trans hcs

/-- Whenever `da ≠ 0`, `‖inPlaneVariation ... t‖ → +∞` as `t → +∞`. -/
theorem tendsto_norm_inPlaneVariation_atTop (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) (hn : 0 < n)
    (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (hPQ : ⟪P, Q⟫_ℝ = 0)
    (hp_bdd : Bornology.IsBounded (range p)) (hda : da ≠ 0) :
    Tendsto (fun t ↦ ‖inPlaneVariation a e n t₀ M₀ da P Q p t‖) atTop atTop := by
  rw [Metric.isBounded_iff_subset_closedBall 0] at hp_bdd
  obtain ⟨M, hM⟩ := hp_bdd
  have hp_le : ∀ t, ‖p t‖ ≤ M := fun t ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hM ⟨t, rfl⟩
  let c : ℝ := |-(3 * n * da) / (2 * a)| * (a * √((1 - e) / (1 + e)))
  have hc_pos : 0 < c := mul_pos
    (abs_pos.mpr (div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)))
    (mul_pos ha (Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))))
  have hlin : Tendsto (fun t : ℝ ↦ c * (t - t₀) - M) atTop atTop :=
    tendsto_atTop_add_const_right _ (-M)
      (Tendsto.const_mul_atTop hc_pos (tendsto_atTop_add_const_right _ (-t₀) tendsto_id))
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop t₀] with t ht
  have htri : ‖((-(3 * n * da) / (2 * a)) * (t - t₀)) •
      keplerOrbitPosDerivM a e P Q (eccentricAnomaly e (M₀ + n * (t - t₀)))‖ - ‖p t‖ ≤
      ‖inPlaneVariation a e n t₀ M₀ da P Q p t‖ := by
    simpa [inPlaneVariation_apply, sub_neg_eq_add, norm_neg] using norm_sub_norm_le
      (((-(3 * n * da) / (2 * a)) * (t - t₀)) •
        keplerOrbitPosDerivM a e P Q (eccentricAnomaly e (M₀ + n * (t - t₀)))) (-p t)
  have hsec : c * (t - t₀) ≤ ‖((-(3 * n * da) / (2 * a)) * (t - t₀)) •
      keplerOrbitPosDerivM a e P Q (eccentricAnomaly e (M₀ + n * (t - t₀)))‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht)]
    calc c * (t - t₀) = |-(3 * n * da) / (2 * a)| * (t - t₀) * (a * √((1 - e) / (1 + e))) := by
          simp only [c]; ring
      _ ≤ |-(3 * n * da) / (2 * a)| * (t - t₀) *
          ‖keplerOrbitPosDerivM a e P Q (eccentricAnomaly e (M₀ + n * (t - t₀)))‖ :=
        mul_le_mul_of_nonneg_left (norm_keplerOrbitPosDerivM_ge ha he0 he1 hP hQ hPQ _)
          (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr ht))
  linarith [hp_le t]

/-- The linearized in-plane variation is bounded if and only if `δa = 0`. -/
theorem inPlaneVariation_isBounded_iff (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) (hn : 0 < n)
    (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (hPQ : ⟪P, Q⟫_ℝ = 0)
    (hp_bdd : Bornology.IsBounded (range p)) :
    Bornology.IsBounded (range (inPlaneVariation a e n t₀ M₀ da P Q p)) ↔ da = 0 := by
  constructor
  · intro hbdd; by_contra hda
    rw [Metric.isBounded_iff_subset_closedBall 0] at hbdd
    obtain ⟨R, hR⟩ := hbdd
    obtain ⟨T, hT⟩ := eventually_atTop.mp <|
      tendsto_atTop.mp (tendsto_norm_inPlaneVariation_atTop ha he0 he1 hn hP hQ hPQ hp_bdd hda)
        (R + 1)
    have hle : ‖inPlaneVariation a e n t₀ M₀ da P Q p T‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨T, rfl⟩
    linarith [hT T le_rfl]
  · rintro rfl
    have hEq : inPlaneVariation a e n t₀ M₀ 0 P Q p = p := by ext t; simp [inPlaneVariation_apply]
    simpa [hEq] using hp_bdd

/-- The linearized in-plane variation is `(2π / n)`-periodic if and only if `δa = 0`. -/
theorem inPlaneVariation_periodic_iff (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) (hn : 0 < n)
    (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (hPQ : ⟪P, Q⟫_ℝ = 0)
    (hp_per : Function.Periodic p (2 * Real.pi / n)) :
    Function.Periodic (inPlaneVariation a e n t₀ M₀ da P Q p) (2 * Real.pi / n) ↔ da = 0 := by
  constructor
  · intro hper
    have h0 := hper t₀
    have hdper := keplerOrbitPosDerivM_periodic (a := a) (t₀ := t₀) (M₀ := M₀) (P := P) (Q := Q)
      he0 he1 hn.ne' t₀
    dsimp only at hdper
    rw [inPlaneVariation_apply, inPlaneVariation_apply, hdper, hp_per t₀] at h0
    simp only [sub_self, mul_zero, zero_smul, zero_add, add_sub_cancel_left, add_eq_right] at h0
    have hvec_ne : keplerOrbitPosDerivM a e P Q (eccentricAnomaly e (M₀ + 0)) ≠ 0 := by
      intro hzero
      have hge := norm_keplerOrbitPosDerivM_ge ha he0 he1 hP hQ hPQ (eccentricAnomaly e (M₀ + 0))
      rw [hzero, norm_zero] at hge
      linarith [mul_pos ha (Real.sqrt_pos.mpr (div_pos (by linarith : 0 < 1 - e)
        (by linarith : 0 < 1 + e)))]
    have hsc := (smul_eq_zero.mp h0).resolve_right hvec_ne
    have hdn := (mul_eq_zero.mp hsc).resolve_right (div_ne_zero (by positivity) hn.ne')
    have hnum : 3 * n * da = 0 := by
      linarith [(div_eq_zero_iff.mp hdn).resolve_right (by positivity : (2 * a) ≠ 0)]
    exact (mul_eq_zero.mp hnum).resolve_left (by positivity)
  · rintro rfl
    have hEq : inPlaneVariation a e n t₀ M₀ 0 P Q p = p := by ext t; simp [inPlaneVariation_apply]
    simpa [hEq] using hp_per

/-- Combined boundedness and periodicity dichotomy for first-order in-plane variation about a
bound elliptic reference orbit: bounded and `(2π / n)`-periodic if and only if `δa = 0`. -/
theorem inPlaneVariation_bounded_and_periodic_iff (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (hn : 0 < n) (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (hPQ : ⟪P, Q⟫_ℝ = 0)
    (hp_per : Function.Periodic p (2 * Real.pi / n))
    (hp_bdd : Bornology.IsBounded (range p)) :
    (Bornology.IsBounded (range (inPlaneVariation a e n t₀ M₀ da P Q p)) ∧
      Function.Periodic (inPlaneVariation a e n t₀ M₀ da P Q p) (2 * Real.pi / n)) ↔
      da = 0 := by
  rw [inPlaneVariation_isBounded_iff ha he0 he1 hn hP hQ hPQ hp_bdd,
    inPlaneVariation_periodic_iff ha he0 he1 hn hP hQ hPQ hp_per, and_self]

end InPlaneDichotomy

end

end

end Papers.arxiv_2609_25545

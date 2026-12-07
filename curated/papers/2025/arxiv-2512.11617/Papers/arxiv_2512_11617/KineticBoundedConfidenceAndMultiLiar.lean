module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sasha Glendinning, Susana N. Gomes,
   Marie-Therese Wolfram, "What is the optimal way to lie? From microscopic to kinetic
   descriptions of consensus control", arXiv:2512.11617, https://arxiv.org/abs/2512.11617v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11617.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kinetic Bounded Confidence Control, Multiple Liars, and Numerical Schemes

This module formalizes Sections 5.2, 6, and Appendices A.2–A.4 of Glendinning, Gomes, and Wolfram
(`arXiv:2512.11617`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsKineticBCControl`, `smoothedBoundedConfidenceDeriv`,
  `isKineticBCControl_iff_gControlResidual_eq_zero`, `kineticBCControl_inner_sufficient`,
  `kineticDrift_stateDependent_reduction`: three-regime kinetic bounded confidence control,
  equivalence with the stationarity residual `g(y; x) = 0`, inner-region explicit solution, and
  Fokker–Planck drift reduction (`sec:bounded-con-kinetic`, `eq:bounded-con-control-num`).
- `cubicHermiteDerivPos`, `hasDerivAt_cubicHermiteInterpolant_pos`,
  `hasDerivAt_cubicHermite_flux_pos`, `hasDerivAt_smoothedBoundedConfidence_cubicHermite_boundary`,
  `gControlResidual_cubicHermite_poly`, `cubicHermiteInterpolant_line1066_counterexample`:
  differentiability and `C^1` boundary gluing of the cubic Hermite transition kernel, polynomial
  stationarity structure, and the cubic Hermite sign discrepancy (`main.tex:1066`).
- `kineticFlux_lyapunov_identity`, `kineticFlux_bracket_signs`, `odd_antitone_deriv_mul_nonpos`,
  `kineticLyapunov_deriv_identity`: pointwise and integral Lyapunov derivative identities for
  `V(t) = (m_T(t) - x_d)^2` (`sec:bounded-con-kinetic`, lines 1120–1124).
- `multiLiarRate`, `multiLiarWeight`, `multiLiarMeanSolution`, `multiLiarMeanSolution_hasDerivAt`,
  `multiLiarMeanSolution_tendsto_of_equal_reg`, `twoLiar_meanSolution_tendsto`: exact ODE solution,
  weighted-average asymptotic mean (`eq:Kliars-weightedmean`), and two-liar specialization
  (`sec:multiple-liars`).
- `nmpcSparseCost`, `gControlResidual`, `gControlResidual_line1322_counterexample`, `fineGridPoint`,
  `fineGridPoint_coarsen_eq`, `fvBoundaryMatrix`, `fvAdvectionMatrix`, `fvLiarMatrix`, `fvStep`,
  `fvStep_mass_conserved`: sparse NMPC cost (`eq:sparse-cost-NMPC`), continuation residual
  (`eq:discrete-numeric-solve`), the Appendix A.3 residual discrepancy (`main.tex:1322`),
  dyadic grid coarsening (`app:y(x)-approximation`), and mass-conserving finite-volume update
  (`app:finite-volume`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_11617

open scoped BigOperators MeasureTheory

/-! ### Section 5.2: Kinetic Bounded Confidence Control -/

/-- Three-regime implicit optimality relation for the kinetic bounded-confidence control `y(x)`
(`eq:bounded-con-control-num`). -/
def IsKineticBCControl (r₁ r₂ κ xd : ℝ) (Ptilde dPtilde : ℝ → ℝ) (x y : ℝ) : Prop :=
  (|y - x| < r₁ ∧ y = xd - (1 / κ) * (x - xd)) ∨
    (r₁ ≤ |y - x| ∧ |y - x| ≤ r₂ ∧
      y = xd - (1 / κ) * (x - xd) * (Ptilde (y - x) + dPtilde (y - x) * (y - x))) ∨
    (r₂ < |y - x| ∧ y = xd)

lemma IsKineticBCControl_def (r₁ r₂ κ xd : ℝ) (Ptilde dPtilde : ℝ → ℝ) (x y : ℝ) :
    IsKineticBCControl r₁ r₂ κ xd Ptilde dPtilde x y =
      ((|y - x| < r₁ ∧ y = xd - (1 / κ) * (x - xd)) ∨
        (r₁ ≤ |y - x| ∧ |y - x| ≤ r₂ ∧
          y = xd - (1 / κ) * (x - xd) * (Ptilde (y - x) + dPtilde (y - x) * (y - x))) ∨
        (r₂ < |y - x| ∧ y = xd)) := rfl

/-- Piecewise derivative `P'(d)` of the smoothed bounded-confidence kernel `P(d)` on `r₁ ≤ r₂`. -/
def smoothedBoundedConfidenceDeriv (r₁ r₂ : ℝ) (dPtilde : ℝ → ℝ) (d : ℝ) : ℝ :=
  if |d| < r₁ then 0 else if |d| ≤ r₂ then dPtilde d else 0

lemma smoothedBoundedConfidenceDeriv_def (r₁ r₂ : ℝ) (dPtilde : ℝ → ℝ) (d : ℝ) :
    smoothedBoundedConfidenceDeriv r₁ r₂ dPtilde d =
      if |d| < r₁ then 0 else if |d| ≤ r₂ then dPtilde d else 0 := rfl

@[simp]
lemma smoothedBoundedConfidenceDeriv_of_lt {r₁ r₂ : ℝ} {dPtilde : ℝ → ℝ} {d : ℝ} (hd : |d| < r₁) :
    smoothedBoundedConfidenceDeriv r₁ r₂ dPtilde d = 0 := by
  simp [smoothedBoundedConfidenceDeriv, hd]

@[simp]
lemma smoothedBoundedConfidenceDeriv_of_gt {r₁ r₂ : ℝ} {dPtilde : ℝ → ℝ} {d : ℝ}
    (hr : r₁ ≤ r₂) (hd : r₂ < |d|) :
    smoothedBoundedConfidenceDeriv r₁ r₂ dPtilde d = 0 := by
  simp [smoothedBoundedConfidenceDeriv, not_lt.mpr (hr.trans hd.le), not_le.mpr hd]

lemma smoothedBoundedConfidenceDeriv_of_mem {r₁ r₂ : ℝ} {dPtilde : ℝ → ℝ} {d : ℝ}
    (hd₁ : r₁ ≤ |d|) (hd₂ : |d| ≤ r₂) :
    smoothedBoundedConfidenceDeriv r₁ r₂ dPtilde d = dPtilde d := by
  simp [smoothedBoundedConfidenceDeriv, not_lt.mpr hd₁, hd₂]

/-- Inner-region sufficiency (`sec:bounded-con-kinetic`, line 1038): for
`|x_d - x| < r₁ κ / (κ + 1)`, the explicit formula `y = x_d - (1 / κ)(x - x_d)` satisfies
`|y - x| < r₁` and solves `IsKineticBCControl`. -/
theorem kineticBCControl_inner_sufficient (r₁ r₂ κ xd x : ℝ) {Ptilde dPtilde : ℝ → ℝ}
    (hκ : 0 < κ) (hx : |xd - x| < r₁ * κ / (κ + 1)) :
    let y := xd - (1 / κ) * (x - xd)
    |y - x| < r₁ ∧ IsKineticBCControl r₁ r₂ κ xd Ptilde dPtilde x y := by
  dsimp only
  have hκ1 : 0 < κ + 1 := by linarith
  have hdiff : xd - (1 / κ) * (x - xd) - x = ((κ + 1) / κ) * (xd - x) := by
    field_simp [hκ.ne']
    ring
  have hratio_pos : 0 < (κ + 1) / κ := div_pos hκ1 hκ
  have habs : |xd - (1 / κ) * (x - xd) - x| < r₁ := by
    rw [hdiff, abs_mul, abs_of_pos hratio_pos]
    have hx' : |xd - x| * (κ + 1) < r₁ * κ := (lt_div_iff₀ hκ1).mp hx
    rw [div_mul_eq_mul_div, div_lt_iff₀ hκ]
    linarith
  exact ⟨habs, Or.inl ⟨habs, rfl⟩⟩

/-- **Remark (Section 5.2, line 1017)**: replacing `P(y(x) - x)` by a state-dependent kernel `P(x)`
reduces `K[f_T](x) = P(x)(y(x) - x)` with `y(x) = x_d - (1 / κ)(x - x_d) P(x)` to the Fokker–Planck
drift `P(x)(1 + P(x) / κ)(x_d - x)` of `eq:fokplanck`. -/
theorem kineticDrift_stateDependent_reduction {κ xd x : ℝ} (P : ℝ → ℝ) (hκ : κ ≠ 0) :
    let y := xd - (1 / κ) * (x - xd) * P x
    P x * (y - x) = P x * (1 + P x / κ) * (xd - x) := by
  dsimp only
  field_simp [hκ]
  ring

/-- Derivative of the cubic Hermite transition `cubicHermiteInterpolant r₁ r₂` on `d > 0`
(`sec:bounded-con-kinetic`, line 1066). -/
def cubicHermiteDerivPos (r₁ r₂ d : ℝ) : ℝ :=
  let t := (d - r₁) / (r₂ - r₁)
  (-6 * t + 6 * t ^ 2) / (r₂ - r₁)

lemma cubicHermiteDerivPos_def (r₁ r₂ d : ℝ) :
    cubicHermiteDerivPos r₁ r₂ d =
      let t := (d - r₁) / (r₂ - r₁)
      (-6 * t + 6 * t ^ 2) / (r₂ - r₁) := rfl

@[simp]
lemma cubicHermiteDerivPos_left (r₁ r₂ : ℝ) :
    cubicHermiteDerivPos r₁ r₂ r₁ = 0 := by
  simp [cubicHermiteDerivPos]

@[simp]
lemma cubicHermiteDerivPos_right {r₁ r₂ : ℝ} (hr : r₁ ≠ r₂) :
    cubicHermiteDerivPos r₁ r₂ r₂ = 0 := by
  have hne : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr.symm
  simp [cubicHermiteDerivPos, div_self hne]

/-- Differentiability of `cubicHermiteInterpolant r₁ r₂` for `d > 0`. -/
theorem hasDerivAt_cubicHermiteInterpolant_pos {r₁ r₂ d : ℝ} (hd : 0 < d) :
    HasDerivAt (cubicHermiteInterpolant r₁ r₂) (cubicHermiteDerivPos r₁ r₂ d) d := by
  have ht : HasDerivAt (fun z ↦ (z - r₁) / (r₂ - r₁)) (1 / (r₂ - r₁)) d :=
    ((hasDerivAt_id d).sub_const r₁).div_const (r₂ - r₁)
  set t₀ := (d - r₁) / (r₂ - r₁)
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - 3 * t ^ 2) (-(3 * ((2 : ℕ) * t₀ ^ (2 - 1)))) t₀ :=
    ((hasDerivAt_pow 2 t₀).const_mul (3 : ℝ)).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 3) (2 * ((3 : ℕ) * t₀ ^ (3 - 1))) t₀ :=
    (hasDerivAt_pow 3 t₀).const_mul (2 : ℝ)
  have hp : HasDerivAt (fun t : ℝ ↦ 1 - 3 * t ^ 2 + 2 * t ^ 3) (-6 * t₀ + 6 * t₀ ^ 2) t₀ := by
    refine (h1.add h2).congr_deriv ?_
    ring
  have hcomp : HasDerivAt
      ((fun t : ℝ ↦ 1 - 3 * t ^ 2 + 2 * t ^ 3) ∘ fun z ↦ (z - r₁) / (r₂ - r₁))
      ((-6 * t₀ + 6 * t₀ ^ 2) * (1 / (r₂ - r₁))) d :=
    hp.comp d ht
  have hev : ((fun t : ℝ ↦ 1 - 3 * t ^ 2 + 2 * t ^ 3) ∘ fun z ↦ (z - r₁) / (r₂ - r₁)) =ᶠ[nhds d]
      cubicHermiteInterpolant r₁ r₂ := by
    filter_upwards [eventually_gt_nhds hd] with z hz
    simp [cubicHermiteInterpolant_def, abs_of_pos hz]
  refine (hcomp.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [cubicHermiteDerivPos_def]
  dsimp only [t₀]
  ring

/-- Product-rule derivative of `y ↦ P(y - x)(y - x)` for the cubic Hermite transition on `x < y`. -/
theorem hasDerivAt_cubicHermite_flux_pos {r₁ r₂ x y : ℝ} (hxy : x < y) :
    HasDerivAt (fun z ↦ cubicHermiteInterpolant r₁ r₂ (z - x) * (z - x))
      (cubicHermiteDerivPos r₁ r₂ (y - x) * (y - x) + cubicHermiteInterpolant r₁ r₂ (y - x)) y := by
  have hd : 0 < y - x := sub_pos.mpr hxy
  have hsub : HasDerivAt (fun z ↦ z - x) 1 y := (hasDerivAt_id y).sub_const x
  have hP : HasDerivAt ((cubicHermiteInterpolant r₁ r₂) ∘ fun z ↦ z - x)
      (cubicHermiteDerivPos r₁ r₂ (y - x) * 1) y :=
    (hasDerivAt_cubicHermiteInterpolant_pos hd).comp y hsub
  have hmul : HasDerivAt
      (fun z ↦ cubicHermiteInterpolant r₁ r₂ (z - x) * (z - x))
      ((cubicHermiteDerivPos r₁ r₂ (y - x) * 1) * (y - x) +
        cubicHermiteInterpolant r₁ r₂ (y - x) * 1) y :=
    hP.mul hsub
  refine hmul.congr_deriv ?_
  ring

private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {c : ℝ}
    (hL : HasDerivWithinAt f 0 (Set.Iic c) c) (hR : HasDerivWithinAt f 0 (Set.Ici c) c) :
    HasDerivAt f 0 c := by
  have h := hL.union hR
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h

/-- `C^1` boundary gluing of `smoothedBoundedConfidence r₁ r₂ (cubicHermiteInterpolant r₁ r₂)` at
`d = r₁` and `d = r₂` (`sec:bounded-con-kinetic`, lines 1020–1027): both one-sided derivatives
vanish so the piecewise kernel is differentiable with derivative `0` at both thresholds. -/
theorem hasDerivAt_smoothedBoundedConfidence_cubicHermite_boundary {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    HasDerivAt (smoothedBoundedConfidence r₁ r₂ (cubicHermiteInterpolant r₁ r₂)) 0 r₁ ∧
      HasDerivAt (smoothedBoundedConfidence r₁ r₂ (cubicHermiteInterpolant r₁ r₂)) 0 r₂ := by
  set P := smoothedBoundedConfidence r₁ r₂ (cubicHermiteInterpolant r₁ r₂)
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hP_r₁ : HasDerivAt (cubicHermiteInterpolant r₁ r₂) 0 r₁ := by
    simpa [cubicHermiteDerivPos_left] using
      hasDerivAt_cubicHermiteInterpolant_pos (r₁ := r₁) (r₂ := r₂) hr₁
  have hP_r₂ : HasDerivAt (cubicHermiteInterpolant r₁ r₂) 0 r₂ := by
    simpa [cubicHermiteDerivPos_right hr.ne] using
      hasDerivAt_cubicHermiteInterpolant_pos (r₁ := r₁) (r₂ := r₂) hr₂
  have hval₁_mem : P r₁ = cubicHermiteInterpolant r₁ r₂ r₁ := by
    dsimp only [P]
    exact smoothedBoundedConfidence_of_mem
      (le_of_eq (abs_of_pos hr₁).symm) ((abs_of_pos hr₁).le.trans hr.le)
  have hval₁ : P r₁ = 1 :=
    hval₁_mem.trans (cubicHermiteInterpolant_left (abs_of_pos hr₁))
  have hval₂_mem : P r₂ = cubicHermiteInterpolant r₁ r₂ r₂ := by
    dsimp only [P]
    exact smoothedBoundedConfidence_of_mem
      (hr.le.trans_eq (abs_of_pos hr₂).symm) (le_of_eq (abs_of_pos hr₂))
  have hval₂ : P r₂ = 0 :=
    hval₂_mem.trans (cubicHermiteInterpolant_right hr.ne (abs_of_pos hr₂))
  refine ⟨hasDerivAt_of_Iic_Ici ?_ ?_, hasDerivAt_of_Iic_Ici ?_ ?_⟩
  · refine (hasDerivAt_const r₁ (1 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq ?_ hval₁
    filter_upwards [Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Ioi_mem_nhds hr₁))] with x hx
    rcases lt_or_eq_of_le hx.1 with hlt | rfl
    · exact smoothedBoundedConfidence_of_lt (by rwa [abs_of_pos hx.2])
    · exact hval₁
  · refine hP_r₁.hasDerivWithinAt.congr_of_eventuallyEq ?_ hval₁_mem
    filter_upwards [Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds hr))] with x hx
    have hxpos : 0 < x := hr₁.trans_le hx.1
    exact smoothedBoundedConfidence_of_mem
      (hx.1.trans_eq (abs_of_pos hxpos).symm) ((abs_of_pos hxpos).le.trans hx.2.le)
  · refine hP_r₂.hasDerivWithinAt.congr_of_eventuallyEq ?_ hval₂_mem
    filter_upwards [Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Ioi_mem_nhds hr))] with x hx
    have hxpos : 0 < x := hr₁.trans hx.2
    exact smoothedBoundedConfidence_of_mem
      (hx.2.le.trans_eq (abs_of_pos hxpos).symm) ((abs_of_pos hxpos).le.trans hx.1)
  · refine (hasDerivAt_const r₂ (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq ?_ hval₂
    filter_upwards [self_mem_nhdsWithin] with x (hx : r₂ ≤ x)
    rcases lt_or_eq_of_le hx with hgt | rfl
    · exact smoothedBoundedConfidence_of_gt hr.le (by rwa [abs_of_pos (hr₂.trans_le hx)])
    · exact hval₂

/-- **Discrepancy (`main.tex:1066`)**: Remark 5.2 prints the interpolating polynomial as
`1 - 3 t^2 - 2 t^3` (with a minus sign before `2 t^3`), which evaluates to `-4 ≠ 0` at `t = 1`
(`|d| = r₂`), violating continuity at `|d| = r₂`; the true cubic Hermite polynomial
`1 - 3 t^2 + 2 t^3` (`cubicHermiteInterpolant`) vanishes at `d = r₂`. -/
theorem cubicHermiteInterpolant_line1066_counterexample {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) :
    let t := (|r₂| - r₁) / (r₂ - r₁)
    1 - 3 * t ^ 2 - 2 * t ^ 3 = -4 ∧ (1 - 3 * t ^ 2 - 2 * t ^ 3) ≠ 0 ∧
      cubicHermiteInterpolant r₁ r₂ r₂ = 0 := by
  dsimp only
  have hr₂ : 0 < r₂ := lt_of_le_of_lt hr₁ hr
  have ht : (|r₂| - r₁) / (r₂ - r₁) = 1 := by
    rw [abs_of_pos hr₂, div_self (sub_ne_zero.mpr hr.ne')]
  refine ⟨?_, ?_, cubicHermiteInterpolant_right hr.ne (abs_of_pos hr₂)⟩ <;> · rw [ht]; norm_num

/-- Grid-continuation residual `g(y; x) = κ(y - x_d) + (x - x_d)(P + dP (y - x))`
(`eq:discrete-numeric-solve`). -/
def gControlResidual (κ xd P dP x y : ℝ) : ℝ :=
  κ * (y - xd) + (x - xd) * (P + dP * (y - x))

lemma gControlResidual_def (κ xd P dP x y : ℝ) :
    gControlResidual κ xd P dP x y = κ * (y - xd) + (x - xd) * (P + dP * (y - x)) := rfl

private lemma affine_root_iff {κ xd r y : ℝ} (hκ : κ ≠ 0) :
    y = xd - (1 / κ) * r ↔ κ * (y - xd) + r = 0 := by
  constructor
  · intro hy
    rw [hy]
    field_simp [hκ]
    ring
  · intro hg
    have hsub : y - xd = -((1 / κ) * r) := by
      calc
        y - xd = (κ * (y - xd)) / κ := by field_simp [hκ]
        _ = -r / κ := by congr 1; linarith
        _ = -((1 / κ) * r) := by ring
    linarith

/-- Equivalence between the piecewise kinetic optimality relation `IsKineticBCControl`
(`eq:bounded-con-control-num`) and vanishing of the stationarity residual
`g(y; x) = 0` (`eq:discrete-numeric-solve`) for `r₁ ≤ r₂` and `κ ≠ 0`. -/
theorem isKineticBCControl_iff_gControlResidual_eq_zero {r₁ r₂ κ xd x y : ℝ}
    {Ptilde dPtilde : ℝ → ℝ} (hr : r₁ ≤ r₂) (hκ : κ ≠ 0) :
    IsKineticBCControl r₁ r₂ κ xd Ptilde dPtilde x y ↔
      gControlResidual κ xd
        (smoothedBoundedConfidence r₁ r₂ Ptilde (y - x))
        (smoothedBoundedConfidenceDeriv r₁ r₂ dPtilde (y - x)) x y = 0 := by
  rw [IsKineticBCControl_def, gControlResidual_def]
  by_cases h1 : |y - x| < r₁
  · rw [smoothedBoundedConfidence_of_lt h1, smoothedBoundedConfidenceDeriv_of_lt h1]
    simp only [h1, true_and, not_le.mpr h1, false_and, not_lt.mpr (h1.le.trans hr), or_false,
      zero_mul, add_zero, mul_one]
    exact affine_root_iff hκ
  · have hr1_le : r₁ ≤ |y - x| := not_lt.mp h1
    by_cases h2 : |y - x| ≤ r₂
    · rw [smoothedBoundedConfidence_of_mem hr1_le h2,
        smoothedBoundedConfidenceDeriv_of_mem hr1_le h2]
      simp only [h1, false_and, hr1_le, h2, true_and, not_lt.mpr h2, or_false, false_or, mul_assoc]
      exact affine_root_iff hκ
    · have hr2_lt : r₂ < |y - x| := not_le.mp h2
      rw [smoothedBoundedConfidence_of_gt hr hr2_lt, smoothedBoundedConfidenceDeriv_of_gt hr hr2_lt]
      simp only [h1, false_and, h2, and_false, hr2_lt, true_and, false_or, zero_mul, add_zero,
        mul_zero]
      simpa using affine_root_iff (r := 0) hκ

/-- **Remark (Section 5.2, line 1066)**: when `κ = 0` and `x ≠ x_d`, the stationarity equation
`g(y; x) = 0` reduces to `∂_y {P(y - x)(y - x)} = 0`, which depends only on `y - x` and therefore
produces piecewise-linear boundary-tracking solutions `y(x) = x + c`. -/
theorem gControlResidual_zero_kappa_iff {xd P dP x y : ℝ} (hx : x ≠ xd) :
    gControlResidual 0 xd P dP x y = 0 ↔ P + dP * (y - x) = 0 := by
  rw [gControlResidual_def, zero_mul, zero_add, mul_eq_zero, or_iff_right (sub_ne_zero.mpr hx)]

/-- **Remark (Section 5.2, line 1066)**: clearing the denominator `(r₂ - r₁)^3` in `g(y; x)` for
the cubic Hermite transition polynomial yields an explicit cubic polynomial in `d = y - x` (and
hence in `y` when `κ > 0`). -/
theorem gControlResidual_cubicHermite_poly (r₁ r₂ κ xd x y : ℝ) (hr : r₁ ≠ r₂) (hxy : x < y) :
    let d := y - x
    (r₂ - r₁) ^ 3 *
      gControlResidual κ xd (cubicHermiteInterpolant r₁ r₂ d)
        (cubicHermiteDerivPos r₁ r₂ d) x y =
      κ * (r₂ - r₁) ^ 3 * (d + x - xd) +
        (x - xd) * ((r₂ - r₁) ^ 3 - 3 * (r₂ - r₁) * (d - r₁) ^ 2 + 2 * (d - r₁) ^ 3 +
          d * (-6 * (r₂ - r₁) * (d - r₁) + 6 * (d - r₁) ^ 2)) := by
  dsimp only
  have hne : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr.symm
  rw [gControlResidual_def, cubicHermiteInterpolant_def, cubicHermiteDerivPos_def,
    abs_of_pos (sub_pos.mpr hxy)]
  dsimp only
  field_simp [hne]
  ring

/-- **Remark (Section 5.2, lines 1120–1125)**: substituting `eq:yeqn` into `P(y - x)(y - x)` yields
the exact Lyapunov moment derivative integrand identity. -/
theorem kineticFlux_lyapunov_identity {κ xd x y Pval dPval : ℝ} (hκ : κ ≠ 0)
    (hy : y = xd - (1 / κ) * (x - xd) * (Pval + dPval * (y - x))) :
    Pval * (y - x) = -Pval * (1 + (1 / κ) * Pval + (1 / κ) * dPval * (y - x)) * (x - xd) := by
  calc
    Pval * (y - x)
      = Pval * ((xd - (1 / κ) * (x - xd) * (Pval + dPval * (y - x))) - x) := by
          conv_lhs => rw [hy]
    _ = -Pval * (1 + (1 / κ) * Pval + (1 / κ) * dPval * (y - x)) * (x - xd) := by
          field_simp [hκ]
          ring

/-- Sign structure of the bracket `1 + (1/κ) P + (1/κ) P'(y - x)(y - x)` in line 1124: the first
two terms are non-negative while the third term is non-positive whenever `P ≥ 0`, `κ > 0`, and
`P'(y - x)(y - x) ≤ 0`. -/
theorem kineticFlux_bracket_signs {κ y x Pval dPval : ℝ}
    (hP : 0 ≤ Pval) (hκ : 0 < κ) (hdP : dPval * (y - x) ≤ 0) :
    (0 : ℝ) ≤ 1 ∧ 0 ≤ (1 / κ) * Pval ∧ (1 / κ) * dPval * (y - x) ≤ 0 := by
  refine ⟨zero_le_one, mul_nonneg (one_div_nonneg.mpr hκ.le) hP, ?_⟩
  rw [mul_assoc]
  exact mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hκ.le) hdP

/-- Oddness and non-positivity on `[0, ∞)` of `P'` imply `P'(d) * d ≤ 0` for all `d ∈ ℝ`
(`sec:bounded-con-kinetic`, line 1124). -/
theorem odd_antitone_deriv_mul_nonpos {dP : ℝ → ℝ}
    (hodd : ∀ d : ℝ, dP (-d) = -dP d) (hnonpos : ∀ d : ℝ, 0 ≤ d → dP d ≤ 0) (d : ℝ) :
    dP d * d ≤ 0 := by
  rcases le_total 0 d with hd | hd
  · exact mul_nonpos_of_nonpos_of_nonneg (hnonpos d hd) hd
  · have hdP_nonneg : 0 ≤ dP d := by
      have : dP d = -dP (-d) := by rw [hodd, neg_neg]
      linarith [hnonpos (-d) (neg_nonneg.mpr hd)]
    exact mul_nonpos_of_nonneg_of_nonpos hdP_nonneg hd

/-- **Integral Lyapunov derivative identity (`sec:bounded-con-kinetic`, lines 1120–1124)**:
for `V(t) = (m_T(t) - x_d)^2` whose first moment satisfies
`m_T'(t) = (ρ / c_L) ∫_{-1}^1 P(y(x) - x)(y(x) - x) f_T(x, t) dx` with `y(x)` solving `eq:yeqn`,
`V` is differentiable at `t` with exact derivative
`V'(t) = -2 (ρ / c_L) (m_T(t) - x_d) ∫_{-1}^1 P(y(x) - x)[1 + (1/κ) P(y(x) - x) +
  (1/κ) P'(y(x) - x)(y(x) - x)](x - x_d) f_T(x, t) dx`. -/
theorem kineticLyapunov_deriv_identity {ρ cL κ xd t : ℝ} {mT : ℝ → ℝ} {y P dP fT : ℝ → ℝ}
    (hκ : κ ≠ 0)
    (hmT : HasDerivAt mT
      ((ρ / cL) * ∫ x in opinionInterval, P (y x - x) * (y x - x) * fT x) t)
    (hy : ∀ x ∈ opinionInterval,
      y x = xd - (1 / κ) * (x - xd) * (P (y x - x) + dP (y x - x) * (y x - x))) :
    HasDerivAt (fun s ↦ (mT s - xd) ^ 2)
      (-2 * (ρ / cL) * (mT t - xd) *
        ∫ x in opinionInterval,
          P (y x - x) *
            (1 + (1 / κ) * P (y x - x) + (1 / κ) * dP (y x - x) * (y x - x)) *
            (x - xd) * fT x) t := by
  have hint :
      (∫ x in opinionInterval, P (y x - x) * (y x - x) * fT x) =
        -(∫ x in opinionInterval,
          P (y x - x) *
            (1 + (1 / κ) * P (y x - x) + (1 / κ) * dP (y x - x) * (y x - x)) *
            (x - xd) * fT x) := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with x hx
    rw [kineticFlux_lyapunov_identity hκ (hy x hx)]
    ring
  refine ((hmT.sub_const xd).pow 2).congr_deriv ?_
  rw [hint]
  norm_num
  ring

/-! ### Section 6: Multiple Liars -/

/-- Effective relaxation rate `ρ_p η_{L_p} (ν_p α P₀ + α² P₀²) / (ν_p + α² P₀²)` of liar group `p`
in the constant-interaction multi-liar mean ODE (`sec:multiple-liars`, line 1139). -/
def multiLiarRate (ρ ηL ν α P₀ : ℝ) : ℝ :=
  ρ * ηL * ((ν * α * P₀ + α ^ 2 * P₀ ^ 2) / (ν + α ^ 2 * P₀ ^ 2))

lemma multiLiarRate_def (ρ ηL ν α P₀ : ℝ) :
    multiLiarRate ρ ηL ν α P₀ =
      ρ * ηL * ((ν * α * P₀ + α ^ 2 * P₀ ^ 2) / (ν + α ^ 2 * P₀ ^ 2)) := rfl

/-- Asymptotic target weight `ρ_p η_{L_p} (ν_p + α P₀) / (ν_p + α² P₀²)` of liar group `p`
(`sec:multiple-liars`, line 1143). -/
def multiLiarWeight (ρ ηL ν α P₀ : ℝ) : ℝ :=
  ρ * ηL * ((ν + α * P₀) / (ν + α ^ 2 * P₀ ^ 2))

lemma multiLiarWeight_def (ρ ηL ν α P₀ : ℝ) :
    multiLiarWeight ρ ηL ν α P₀ =
      ρ * ηL * ((ν + α * P₀) / (ν + α ^ 2 * P₀ ^ 2)) := rfl

lemma multiLiarRate_eq_mul_weight (ρ ηL ν α P₀ : ℝ) :
    multiLiarRate ρ ηL ν α P₀ = α * P₀ * multiLiarWeight ρ ηL ν α P₀ := by
  rw [multiLiarRate_def, multiLiarWeight_def]
  ring

/-- Asymptotic weighted mean opinion `x̄` under `K` liar populations (`sec:multiple-liars`,
line 1143). -/
def multiLiarAsymptoticMean (K : ℕ) (ρ ηL ν xd : Fin K → ℝ) (α P₀ : ℝ) : ℝ :=
  (∑ p : Fin K, multiLiarWeight (ρ p) (ηL p) (ν p) α P₀ * xd p) /
    (∑ p : Fin K, multiLiarWeight (ρ p) (ηL p) (ν p) α P₀)

lemma multiLiarAsymptoticMean_def (K : ℕ) (ρ ηL ν xd : Fin K → ℝ) (α P₀ : ℝ) :
    multiLiarAsymptoticMean K ρ ηL ν xd α P₀ =
      (∑ p : Fin K, multiLiarWeight (ρ p) (ηL p) (ν p) α P₀ * xd p) /
        (∑ p : Fin K, multiLiarWeight (ρ p) (ηL p) (ν p) α P₀) := rfl

/-- Exact solution `m_T(t)` of the multi-liar mean opinion ODE with initial condition `m_T(0) = m₀`
(`sec:multiple-liars`, line 1143). -/
def multiLiarMeanSolution (K : ℕ) (ρ ηL ν xd : Fin K → ℝ) (α P₀ m₀ t : ℝ) : ℝ :=
  let xBar := multiLiarAsymptoticMean K ρ ηL ν xd α P₀
  (m₀ - xBar) * Real.exp (-(∑ p : Fin K, multiLiarRate (ρ p) (ηL p) (ν p) α P₀) * t) + xBar

lemma multiLiarMeanSolution_def (K : ℕ) (ρ ηL ν xd : Fin K → ℝ) (α P₀ m₀ t : ℝ) :
    multiLiarMeanSolution K ρ ηL ν xd α P₀ m₀ t =
      let xBar := multiLiarAsymptoticMean K ρ ηL ν xd α P₀
      (m₀ - xBar) * Real.exp (-(∑ p : Fin K, multiLiarRate (ρ p) (ηL p) (ν p) α P₀) * t) + xBar :=
  rfl

@[simp]
lemma multiLiarMeanSolution_zero (K : ℕ) (ρ ηL ν xd : Fin K → ℝ) (α P₀ m₀ : ℝ) :
    multiLiarMeanSolution K ρ ηL ν xd α P₀ m₀ 0 = m₀ := by
  simp [multiLiarMeanSolution_def]

/-- `multiLiarMeanSolution` satisfies the multi-liar mean opinion ODE (`sec:multiple-liars`,
line 1139). -/
theorem multiLiarMeanSolution_hasDerivAt {K : ℕ} {ρ ηL ν xd : Fin K → ℝ} {α P₀ m₀ : ℝ}
    (hW : ∑ p : Fin K, multiLiarWeight (ρ p) (ηL p) (ν p) α P₀ ≠ 0) (t : ℝ) :
    HasDerivAt (multiLiarMeanSolution K ρ ηL ν xd α P₀ m₀)
      (∑ p : Fin K,
        multiLiarRate (ρ p) (ηL p) (ν p) α P₀ *
          (-(multiLiarMeanSolution K ρ ηL ν xd α P₀ m₀ t) + xd p)) t := by
  set lam := ∑ p : Fin K, multiLiarRate (ρ p) (ηL p) (ν p) α P₀
  set W := ∑ p : Fin K, multiLiarWeight (ρ p) (ηL p) (ν p) α P₀
  set xBar := multiLiarAsymptoticMean K ρ ηL ν xd α P₀
  have hlamW : lam = α * P₀ * W := by
    simp only [lam, W, multiLiarRate_eq_mul_weight, ← Finset.mul_sum]
  have hlam_xBar : lam * xBar = ∑ p : Fin K, multiLiarRate (ρ p) (ηL p) (ν p) α P₀ * xd p := by
    calc
      lam * xBar = α * P₀ * (W * xBar) := by rw [hlamW]; ring
      _ = α * P₀ * ∑ p : Fin K, multiLiarWeight (ρ p) (ηL p) (ν p) α P₀ * xd p := by
          dsimp only [xBar]
          rw [multiLiarAsymptoticMean_def, mul_div_cancel₀ _ hW]
      _ = ∑ p : Fin K, multiLiarRate (ρ p) (ηL p) (ν p) α P₀ * xd p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [multiLiarRate_eq_mul_weight]
          ring
  have hlin : HasDerivAt (fun s ↦ -lam * s) (-lam) t := by
    simpa using (hasDerivAt_id t).const_mul (-lam)
  have hexp : HasDerivAt
      (fun s ↦ (m₀ - xBar) * Real.exp (-lam * s) + xBar)
      ((m₀ - xBar) * (Real.exp (-lam * t) * (-lam))) t :=
    ((Real.hasDerivAt_exp (-lam * t)).comp t hlin |>.const_mul (m₀ - xBar)).add_const xBar
  refine hexp.congr_deriv ?_
  rw [multiLiarMeanSolution_def]
  dsimp only
  have hrhs :
      (∑ p : Fin K, multiLiarRate (ρ p) (ηL p) (ν p) α P₀ *
          (-((m₀ - xBar) * Real.exp (-lam * t) + xBar) + xd p)) =
        (∑ p : Fin K, multiLiarRate (ρ p) (ηL p) (ν p) α P₀ * xd p) -
          lam * ((m₀ - xBar) * Real.exp (-lam * t) + xBar) := by
    simp only [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_mul, lam]
    ring
  rw [hrhs, ← hlam_xBar]
  ring

/-- Equality of `multiLiarAsymptoticMean` with the `(ρ_p η_{L_p})`-weighted average when all liar
groups share the same regularisation parameter `ν_p = ν₀` (`eq:Kliars-weightedmean`). -/
theorem multiLiarAsymptoticMean_eq_of_equal_reg {K : ℕ} {ρ ηL ν xd : Fin K → ℝ}
    {ν₀ α P₀ : ℝ} (hν : ∀ p, ν p = ν₀) (hν₀ : 0 < ν₀) (hα : 0 < α) (hP₀ : 0 < P₀) :
    multiLiarAsymptoticMean K ρ ηL ν xd α P₀ =
      (∑ p : Fin K, ρ p * ηL p * xd p) / (∑ p : Fin K, ρ p * ηL p) := by
  set cw := (ν₀ + α * P₀) / (ν₀ + α ^ 2 * P₀ ^ 2)
  have hcw_ne : cw ≠ 0 := by
    dsimp [cw]
    exact div_ne_zero (by positivity) (by positivity)
  have hw : ∀ p, multiLiarWeight (ρ p) (ηL p) (ν p) α P₀ = cw * (ρ p * ηL p) := by
    intro p
    rw [multiLiarWeight_def, hν p]
    dsimp [cw]
    ring
  rw [multiLiarAsymptoticMean_def]
  simp only [hw, mul_assoc, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hcw_ne

/-- **Equal-regularisation multi-liar limit** (`eq:Kliars-weightedmean`, line 1147): when
`ν_p = ν₀ > 0` for all `p = 1, ..., K`, `m_T(t)` converges exponentially as `t → ∞` to the
`(ρ_p η_{L_p})`-weighted average of the goal opinions `x_{d_p}`. -/
theorem multiLiarMeanSolution_tendsto_of_equal_reg {K : ℕ} {ρ ηL ν xd : Fin K → ℝ}
    {ν₀ α P₀ m₀ : ℝ} (hν : ∀ p, ν p = ν₀) (hν₀ : 0 < ν₀) (hα : 0 < α) (hP₀ : 0 < P₀)
    (hsum : 0 < ∑ p : Fin K, ρ p * ηL p) :
    Filter.Tendsto (multiLiarMeanSolution K ρ ηL ν xd α P₀ m₀) Filter.atTop
      (nhds ((∑ p : Fin K, ρ p * ηL p * xd p) / (∑ p : Fin K, ρ p * ηL p))) := by
  have hxBar : multiLiarAsymptoticMean K ρ ηL ν xd α P₀ =
      (∑ p : Fin K, ρ p * ηL p * xd p) / (∑ p : Fin K, ρ p * ηL p) :=
    multiLiarAsymptoticMean_eq_of_equal_reg hν hν₀ hα hP₀
  set cLam := (ν₀ * α * P₀ + α ^ 2 * P₀ ^ 2) / (ν₀ + α ^ 2 * P₀ ^ 2)
  have hcLam_pos : 0 < cLam := div_pos (by positivity) (by positivity)
  have hlam_eq :
      (∑ p : Fin K, multiLiarRate (ρ p) (ηL p) (ν p) α P₀) =
        cLam * ∑ p : Fin K, ρ p * ηL p := by
    have h1 : ∀ p, multiLiarRate (ρ p) (ηL p) (ν p) α P₀ = cLam * (ρ p * ηL p) := by
      intro p
      rw [multiLiarRate_def, hν p]
      dsimp [cLam]
      ring
    simp only [h1, ← Finset.mul_sum]
  have hlam_pos : 0 < ∑ p : Fin K, multiLiarRate (ρ p) (ηL p) (ν p) α P₀ := by
    rw [hlam_eq]
    exact mul_pos hcLam_pos hsum
  have hexp_tendsto : Filter.Tendsto
      (fun t : ℝ ↦ Real.exp (-(∑ p : Fin K, multiLiarRate (ρ p) (ηL p) (ν p) α P₀) * t))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam_pos))
  have hsol_tendsto : Filter.Tendsto (multiLiarMeanSolution K ρ ηL ν xd α P₀ m₀)
      Filter.atTop (nhds (multiLiarAsymptoticMean K ρ ηL ν xd α P₀)) := by
    unfold multiLiarMeanSolution
    dsimp only
    simpa using (hexp_tendsto.const_mul (m₀ - multiLiarAsymptoticMean K ρ ηL ν xd α P₀)).add_const
      (multiLiarAsymptoticMean K ρ ηL ν xd α P₀)
  rwa [hxBar] at hsol_tendsto

/-- **Two-liar specialization** (`sec:multiple-liars`, lines 1167–1169): for two liar groups with
`x_{d_1} = 0.5`, `x_{d_2} = -0.5`, `ρ₁ = 0.02`, `ρ₂ = 0.1`, `η_{L_1} = η_{L_2} = η > 0`, and
`ν₁ = ν₂ = ν₀ > 0`, the asymptotic mean opinion is `-1 / 3`. -/
theorem twoLiar_asymptoticMean_eq {η ν₀ α P₀ : ℝ}
    (hη : 0 < η) (hν₀ : 0 < ν₀) (hα : 0 < α) (hP₀ : 0 < P₀) :
    multiLiarAsymptoticMean 2 ![0.02, 0.1] ![η, η] ![ν₀, ν₀] ![0.5, -0.5] α P₀ = -1 / 3 := by
  rw [multiLiarAsymptoticMean_eq_of_equal_reg (ν := ![ν₀, ν₀])
    (fun p ↦ by fin_cases p <;> rfl) hν₀ hα hP₀]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [hη.ne']
  norm_num

/-- **Two-liar convergence theorem** (`sec:multiple-liars`, lines 1167–1169): `m_T(t) → -1 / 3` as
`t → ∞` for the two-liar benchmark parameters. -/
theorem twoLiar_meanSolution_tendsto {η ν₀ α P₀ m₀ : ℝ}
    (hη : 0 < η) (hν₀ : 0 < ν₀) (hα : 0 < α) (hP₀ : 0 < P₀) :
    Filter.Tendsto
      (multiLiarMeanSolution 2 ![0.02, 0.1] ![η, η] ![ν₀, ν₀] ![0.5, -0.5] α P₀ m₀)
      Filter.atTop (nhds (-1 / 3)) := by
  have hsum : 0 < ∑ p : Fin 2, (![0.02, 0.1] : Fin 2 → ℝ) p * (![η, η] : Fin 2 → ℝ) p := by
    simp [Fin.sum_univ_two]
    linarith
  have ht := multiLiarMeanSolution_tendsto_of_equal_reg
    (ν := ![ν₀, ν₀]) (m₀ := m₀) (xd := ![0.5, -0.5])
    (fun p ↦ by fin_cases p <;> rfl) hν₀ hα hP₀ hsum
  have hval :
      (∑ p : Fin 2, (![0.02, 0.1] : Fin 2 → ℝ) p * (![η, η] : Fin 2 → ℝ) p *
          (![0.5, -0.5] : Fin 2 → ℝ) p) /
        (∑ p : Fin 2, (![0.02, 0.1] : Fin 2 → ℝ) p * (![η, η] : Fin 2 → ℝ) p) = -1 / 3 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hη.ne']
    norm_num
  rwa [hval] at ht

/-! ### Appendix A.2–A.4: Sparse NMPC Cost, Continuation Grid, and Finite Volume Scheme -/

/-- Horizon-`H` discrete NMPC objective functional `C_n(y)` with `ℓ¹` sparsity penalty
(`eq:sparse-cost-NMPC`, `app:nmpc-algorithm`). -/
def nmpcSparseCost {N : ℕ} [NeZero N] (H : ℕ) (dt ν xd : ℝ)
    (x : Fin (H + 2) → Fin N → ℝ) (y : Fin (H + 1) → Fin N → ℝ) : ℝ :=
  ∑ h : Fin (H + 1), (dt / (N : ℝ)) *
    (∑ i : Fin N, (1 / 2 : ℝ) * (x h.succ i - xd) ^ 2 +
      ∑ i ∈ Finset.univ.erase 0, ν * |y h i - xd|)

lemma nmpcSparseCost_def {N : ℕ} [NeZero N] (H : ℕ) (dt ν xd : ℝ)
    (x : Fin (H + 2) → Fin N → ℝ) (y : Fin (H + 1) → Fin N → ℝ) :
    nmpcSparseCost H dt ν xd x y =
      ∑ h : Fin (H + 1), (dt / (N : ℝ)) *
        (∑ i : Fin N, (1 / 2 : ℝ) * (x h.succ i - xd) ^ 2 +
          ∑ i ∈ Finset.univ.erase 0, ν * |y h i - xd|) := rfl

/-- Decomposition of `nmpcSparseCost` as the time-step sum of `liarCostIntegrand (psiSparse xd)`. -/
theorem nmpcSparseCost_eq_sum_liarCostIntegrand {N : ℕ} [NeZero N] (H : ℕ) (dt ν xd : ℝ)
    (x : Fin (H + 2) → Fin N → ℝ) (y : Fin (H + 1) → Fin N → ℝ) :
    nmpcSparseCost H dt ν xd x y =
      ∑ h : Fin (H + 1), dt * liarCostIntegrand (psiSparse xd) ν xd (x h.succ) (y h) := by
  rw [nmpcSparseCost_def]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hsum :
      (∑ i ∈ Finset.univ.erase (0 : Fin N), ν * |y h i - xd|) =
        ν * ∑ i ∈ Finset.univ.erase 0, |y h i - xd| := by
    rw [← Finset.mul_sum]
  rw [liarCostIntegrand_def, psiSparse_def, hsum]
  ring

/-- Non-negativity of `nmpcSparseCost` for `0 ≤ Δt` and `0 ≤ ν`. -/
theorem nmpcSparseCost_nonneg {N : ℕ} [NeZero N] (H : ℕ) {dt ν : ℝ} (xd : ℝ)
    (x : Fin (H + 2) → Fin N → ℝ) (y : Fin (H + 1) → Fin N → ℝ)
    (hdt : 0 ≤ dt) (hν : 0 ≤ ν) :
    0 ≤ nmpcSparseCost H dt ν xd x y := by
  rw [nmpcSparseCost_def]
  refine Finset.sum_nonneg fun h _ ↦ mul_nonneg (div_nonneg hdt (Nat.cast_nonneg N)) ?_
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ by positivity) ?_
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg hν (abs_nonneg _)

/-- `y = x_d` is always a root of `gControlResidual κ xd 0 0 x` (`app:y(x)-approximation`,
line 1043). -/
@[simp]
theorem gControlResidual_self (κ xd x : ℝ) : gControlResidual κ xd 0 0 x xd = 0 := by
  simp [gControlResidual_def]

/-- For the smoothed bounded-confidence kernel `smoothedBoundedConfidence r₁ r₂ Ptilde`, `y = x_d`
is always a root of `g(y; x) = 0` in the outer region `|x_d - x| > r₂` (`sec:bounded-con-kinetic`,
line 1043). -/
theorem gControlResidual_outer_root {r₁ r₂ κ xd x : ℝ} {Ptilde dPtilde : ℝ → ℝ}
    (hr : r₁ ≤ r₂) (hx : r₂ < |xd - x|) :
    let dP := if |xd - x| < r₁ then 0 else if |xd - x| ≤ r₂ then dPtilde (xd - x) else 0
    gControlResidual κ xd (smoothedBoundedConfidence r₁ r₂ Ptilde (xd - x)) dP x xd = 0 := by
  dsimp only
  have h1 : ¬ |xd - x| < r₁ := not_lt.mpr (hr.trans hx.le)
  have h2 : ¬ |xd - x| ≤ r₂ := not_le.mpr hx
  rw [smoothedBoundedConfidence_of_gt hr hx, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h h2), gControlResidual_self]

/-- **Discrepancy (`main.tex:1322`)**: Appendix A.3 prints
`g(y; x_i) = κ(y - x_d) + ∂_y{P(y - x_i)(y - x_i)}`, omitting the factor `(x_i - x_d)` from
`eq:discrete-numeric-solve` (`gControlResidual`). In the inner region `P = 1, P' = 0`, the printed
formula evaluates to `1 ≠ 0` at `y = x_d` for every `κ, x_d, x`, whereas `gControlResidual`
vanishes at `(x, y) = (x_d, x_d)` for arbitrary `(P, dP)` and at `y = x_d` in the outer region
`P = 0, dP = 0` (`gControlResidual_self`). -/
theorem gControlResidual_line1322_counterexample (κ xd x P dP : ℝ) :
    (κ * (xd - xd) + ((1 : ℝ) + 0 * (xd - x)) = 1 ∧
      κ * (xd - xd) + ((1 : ℝ) + 0 * (xd - x)) ≠ 0) ∧
      gControlResidual κ xd P dP xd xd = 0 ∧
      gControlResidual κ xd 0 0 x xd = 0 := by
  refine ⟨⟨by ring, by norm_num⟩, ?_, gControlResidual_self κ xd x⟩
  simp [gControlResidual_def]

/-- Dyadic continuation grid point `x̃_j = -1 + j · (2 / (2^k L))` on `[-1, 1]`
(`app:y(x)-approximation`, lines 1329–1342). -/
def fineGridPoint (L k : ℕ) (j : ℕ) : ℝ :=
  -1 + (j : ℝ) * (2 / ((2 ^ k * L : ℕ) : ℝ))

lemma fineGridPoint_def (L k j : ℕ) :
    fineGridPoint L k j = -1 + (j : ℝ) * (2 / ((2 ^ k * L : ℕ) : ℝ)) := rfl

/-- Subsampling every `2^k`-th fine grid point recovers the coarse grid point
`x_p = -1 + p · (2 / L)` (`app:y(x)-approximation`, line 1342). -/
theorem fineGridPoint_coarsen_eq (L k p : ℕ) :
    fineGridPoint L k (2 ^ k * p) = -1 + (p : ℝ) * (2 / (L : ℝ)) := by
  rw [fineGridPoint_def]
  push_cast
  have h2k : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k two_ne_zero
  by_cases hL : (L : ℝ) = 0
  · simp [hL]
  · field_simp [h2k, hL]

/-- Discrete divergence / boundary-flux operator `B ∈ ℝ^{(L+1) × L}` encoding no-flux boundary
conditions (`app:finite-volume`, lines 1408–1414). -/
def fvBoundaryMatrix (L : ℕ) : Matrix (Fin (L + 1)) (Fin L) ℝ :=
  Matrix.of fun i j ↦ if i = j.castSucc then 1 else if i = j.succ then -1 else 0

lemma fvBoundaryMatrix_def (L : ℕ) :
    fvBoundaryMatrix L =
      Matrix.of fun i j ↦ if i = j.castSucc then 1 else if i = j.succ then -1 else 0 := rfl

/-- Cell-interface averaging matrix `F₁ ∈ ℝ^{L × (L+1)}` for the truth-teller convolution flux
(`app:finite-volume`, lines 1388–1394). -/
def fvAdvectionMatrix (L : ℕ) (cT : ℝ) : Matrix (Fin L) (Fin (L + 1)) ℝ :=
  Matrix.of fun j i ↦ -(1 / cT) * (if i = j.castSucc ∨ i = j.succ then 1 else 0)

lemma fvAdvectionMatrix_def (L : ℕ) (cT : ℝ) :
    fvAdvectionMatrix L cT =
      Matrix.of fun j i ↦ -(1 / cT) * (if i = j.castSucc ∨ i = j.succ then 1 else 0) := rfl

/-- Cell-interface liar drift matrix `F₂ ∈ ℝ^{L × (L+1)}` weighted by
`Y_i = P(x_i, y(x_i))(y(x_i) - x_i)` (`app:finite-volume`, lines 1396–1402). -/
def fvLiarMatrix (L : ℕ) (ρ cL : ℝ) (Y : Fin (L + 1) → ℝ) : Matrix (Fin L) (Fin (L + 1)) ℝ :=
  Matrix.of fun j i ↦ -(ρ / (2 * cL)) * (if i = j.castSucc ∨ i = j.succ then Y i else 0)

lemma fvLiarMatrix_def (L : ℕ) (ρ cL : ℝ) (Y : Fin (L + 1) → ℝ) :
    fvLiarMatrix L ρ cL Y =
      Matrix.of fun j i ↦ -(ρ / (2 * cL)) * (if i = j.castSucc ∨ i = j.succ then Y i else 0) := rfl

/-- Single forward-Euler finite-volume update step `u^{n+1}` (`app:finite-volume`, line 1416). -/
def fvStep (L : ℕ) (dt dx cT cL ρ ζ : ℝ)
    (PiMat F3 : Matrix (Fin L) (Fin (L + 1)) ℝ) (Y d u : Fin (L + 1) → ℝ) : Fin (L + 1) → ℝ :=
  let flux : Fin L → ℝ := fun j ↦
    (fvAdvectionMatrix L cT).mulVec u j * PiMat.mulVec u j +
      (fvLiarMatrix L ρ cL Y).mulVec u j +
      ((1 / cT + ρ / cL) * (ζ / 2)) * F3.mulVec (fun i ↦ d i * u i) j
  u + (dt / dx) • (fvBoundaryMatrix L).mulVec flux

lemma fvStep_def (L : ℕ) (dt dx cT cL ρ ζ : ℝ)
    (PiMat F3 : Matrix (Fin L) (Fin (L + 1)) ℝ) (Y d u : Fin (L + 1) → ℝ) :
    fvStep L dt dx cT cL ρ ζ PiMat F3 Y d u =
      let flux : Fin L → ℝ := fun j ↦
        (fvAdvectionMatrix L cT).mulVec u j * PiMat.mulVec u j +
          (fvLiarMatrix L ρ cL Y).mulVec u j +
          ((1 / cT + ρ / cL) * (ζ / 2)) * F3.mulVec (fun i ↦ d i * u i) j
      u + (dt / dx) • (fvBoundaryMatrix L).mulVec flux := rfl

/-- Every column of `fvBoundaryMatrix L` sums to zero, so `∑_i (B w)_i = 0` for any interface flux
vector `w` (`app:finite-volume`, lines 1408–1414). -/
theorem sum_fvBoundaryMatrix_mulVec (L : ℕ) (w : Fin L → ℝ) :
    ∑ i : Fin (L + 1), (fvBoundaryMatrix L).mulVec w i = 0 := by
  simp only [fvBoundaryMatrix_def, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.sum_mul]
  have hcol : ∑ i : Fin (L + 1),
      (if i = j.castSucc then (1 : ℝ) else if i = j.succ then -1 else 0) = 0 := by
    have hne : j.succ ≠ j.castSucc := (Fin.castSucc_lt_succ (i := j)).ne'
    have hsplit : ∀ i : Fin (L + 1),
        (if i = j.castSucc then (1 : ℝ) else if i = j.succ then -1 else 0) =
          (if i = j.castSucc then (1 : ℝ) else 0) + (if i = j.succ then (-1 : ℝ) else 0) := by
      intro i
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hne.symm
      · ring
      · ring
      · ring
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [hcol, zero_mul]

/-- **Discrete mass conservation** (`app:finite-volume`, line 1416): the finite-volume update
preserves the total cell sum `∑_i u_i^{n+1} = ∑_i u_i^n` for arbitrary numerical fluxes. -/
theorem fvStep_mass_conserved (L : ℕ) (dt dx cT cL ρ ζ : ℝ)
    (PiMat F3 : Matrix (Fin L) (Fin (L + 1)) ℝ) (Y d u : Fin (L + 1) → ℝ) :
    ∑ i : Fin (L + 1), fvStep L dt dx cT cL ρ ζ PiMat F3 Y d u i =
      ∑ i : Fin (L + 1), u i := by
  rw [fvStep_def]
  dsimp only
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_fvBoundaryMatrix_mulVec, mul_zero, add_zero]

/-- Unconditional non-vacuity witness instantiating `IsKineticBCControl`,
`twoLiar_meanSolution_tendsto`, and `fvStep_mass_conserved` simultaneously. -/
theorem kineticBCAndMultiLiar_witness :
    IsKineticBCControl (1 / 10) (1 / 5) 1 0
      (cubicHermiteInterpolant (1 / 10) (1 / 5))
      (cubicHermiteDerivPos (1 / 10) (1 / 5)) (1 / 40) (-(1 / 40)) ∧
    Filter.Tendsto
      (multiLiarMeanSolution 2 ![0.02, 0.1] ![1, 1] ![1, 1] ![0.5, -0.5] (1 / 2) 1 0)
      Filter.atTop (nhds (-1 / 3)) ∧
    ∑ i : Fin 4, fvStep 3 (1 / 10) (2 / 3) 1 1 (1 / 2) (1 / 10) 0 0 0 0
      ![1, 2, 3, 4] i = 10 := by
  refine ⟨?_, twoLiar_meanSolution_tendsto one_pos one_pos (by norm_num) one_pos, ?_⟩
  · have h := kineticBCControl_inner_sufficient (1 / 10) (1 / 5) 1 0 (1 / 40)
      (Ptilde := cubicHermiteInterpolant (1 / 10) (1 / 5))
      (dPtilde := cubicHermiteDerivPos (1 / 10) (1 / 5)) one_pos
      (by norm_num)
    simpa [sub_eq_add_neg] using h.2
  · rw [fvStep_mass_conserved]
    simp [Fin.sum_univ_four]
    norm_num

end Papers.arxiv_2512_11617

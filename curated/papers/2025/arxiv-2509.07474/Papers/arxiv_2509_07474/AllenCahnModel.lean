module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Wu, Sicheng He, "DKFNet:
   Differentiable Kalman Filter for Field Inversion and Machine Learning", arXiv:2509.07474,
   https://arxiv.org/abs/2509.07474. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Allen--Cahn Boundary Value Problem, Finite-Volume Discretization, and Linearized DKF Operators

Formalizes Section 4.2 (`\label{subsec:Allen--Cahn}`, lines 810--1264) of Yuan Wu and Sicheng He,
*DKFNet: Differentiable Kalman Filter for Field Inversion and Machine Learning*
(`arXiv:2509.07474v1`, `main.tex`), proved under standard Lean
axioms.

## Main declarations

* **Nonlinear diffusivity**: `Papers.«arxiv-2509.07474».acDiffusivity`,
  `Papers.«arxiv-2509.07474».contDiff_acDiffusivity`,
  `Papers.«arxiv-2509.07474».hasDerivAt_acDiffusivity`,
  `Papers.«arxiv-2509.07474».acDiffusivity_strictMono`,
  `Papers.«arxiv-2509.07474».abs_acDiffusivity_lt`,
  `Papers.«arxiv-2509.07474».acDiffusivity_pos_of_pos`.
* **Continuous periodic Allen--Cahn PDE**: `Papers.«arxiv-2509.07474».IsPeriodicAllenCahnSolution`,
  `Papers.«arxiv-2509.07474».IsPeriodicAllenCahnSolution.boundary_val_eq`,
  `Papers.«arxiv-2509.07474».IsPeriodicAllenCahnSolution.boundary_deriv_eq`,
  `Papers.«arxiv-2509.07474».isPeriodicAllenCahnSolution_const_iff`,
  `Papers.«arxiv-2509.07474».isPeriodicAllenCahnSolution_zero`,
  `Papers.«arxiv-2509.07474».isPeriodicAllenCahnSolution_one`,
  `Papers.«arxiv-2509.07474».isPeriodicAllenCahnSolution_neg_one`.
* **Initial stripe pattern,  statement discrepancy,  and repair**:
  `Papers.«arxiv-2509.07474».paperStripeTemplate`,
  `Papers.«arxiv-2509.07474».paperStripeTemplate_eq_half`,
  `Papers.«arxiv-2509.07474».paperStripeTemplate_not_mem_zero_one`,
  `Papers.«arxiv-2509.07474».intendedSineStripe`,
  `Papers.«arxiv-2509.07474».intendedSineStripe_zero`,
  `Papers.«arxiv-2509.07474».repairedStripeTemplate`,
  `Papers.«arxiv-2509.07474».repairedStripeTemplate_mem_zero_one`,
  `Papers.«arxiv-2509.07474».repairedStripeTemplate_periodic`,
  `Papers.«arxiv-2509.07474».clipUnitInterval`,
  `Papers.«arxiv-2509.07474».acInitialPerturbed`,  `Papers.«arxiv-2509.07474».acInitialClipped`,
  `Papers.«arxiv-2509.07474».acInitialClipped_mem_Icc`.
* **Conservative finite-volume explicit Euler scheme**: `Papers.«arxiv-2509.07474».fvFaceDiff`,
  `Papers.«arxiv-2509.07474».fvFlux`,
  `Papers.«arxiv-2509.07474».fvDiffusionDiv`,  `Papers.«arxiv-2509.07474».fvEulerStep`,
  `Papers.«arxiv-2509.07474».fvEulerStep_eq_expanded`,
  `Papers.«arxiv-2509.07474».sum_fvDiffusionDiv`, `Papers.«arxiv-2509.07474».fvDiffusionDiv_const`,
  `Papers.«arxiv-2509.07474».fvEulerStep_const_eq_self_of_mem`.
* **Whitened innovation loss**: `Papers.«arxiv-2509.07474».whitenedInnovSq`,
  `Papers.«arxiv-2509.07474».whitenedInnovSq_eq_dotProduct_inv`,
  `Papers.«arxiv-2509.07474».whitenedInnovLoss`,
  `Papers.«arxiv-2509.07474».whitenedInnovLoss_nonneg`,
  `Papers.«arxiv-2509.07474».whitenedInnovLoss_eq_zero_iff`.
* **Linearized DKF transition operator**: `Papers.«arxiv-2509.07474».acLaplacian`,
  `Papers.«arxiv-2509.07474».acLaplacian_apply_of_three_le`,
  `Papers.«arxiv-2509.07474».acLinearizedOp`,
  `Papers.«arxiv-2509.07474».acLinearizedOp_apply_of_three_le`,
  `Papers.«arxiv-2509.07474».acBias`,  `Papers.«arxiv-2509.07474».acFixedDiffStep`,
  `Papers.«arxiv-2509.07474».coordJacobian_acFixedDiffStep_eq_acLinearizedOp`,
  `Papers.«arxiv-2509.07474».acFixedDiffStep_eq_acLinearizedOp_mulVec_add_acBias`.
* **Intended-domain witnesses (`N = 16`, `Δt = 0.01`, `l = 1`, `Δx = 1 / 16`, `m_stripes = 8`)**:
  `Papers.«arxiv-2509.07474».acDiffusivity_intended_witness`,
  `Papers.«arxiv-2509.07474».isPeriodicAllenCahnSolution_intended_witness`,
  `Papers.«arxiv-2509.07474».stripe_erratum_intended_witness`,
  `Papers.«arxiv-2509.07474».fvEulerStep_intended_witness`,
  `Papers.«arxiv-2509.07474».whitenedInnovLoss_intended_witness`,
  `Papers.«arxiv-2509.07474».acLinearizedOp_intended_witness`.

## Source correspondence

* `main.tex` (`\label{subsec:Allen--Cahn}`):
  * `\label{subsubsec:Govern}` (lines 824--850): `acDiffusivity`, `IsPeriodicAllenCahnSolution`,
    `paperStripeTemplate`, `intendedSineStripe`, `repairedStripeTemplate`, `clipUnitInterval`,
    `acInitialPerturbed`, `acInitialClipped`.
  * `\label{subsubsec:Solution method}` (lines 852--900): `fvFaceDiff`, `fvFlux`,
    `fvDiffusionDiv`, `fvEulerStep`, `whitenedInnovSq`, `whitenedInnovLoss`.
  * `\label{subsubsec:Learning the underlying dynamics via DKF}` (lines 948--982):
    `acLaplacian`, `acLinearizedOp`, `acBias`, `acFixedDiffStep`.
  (See `README.md#formalization-notes` for discussion of the stripe template `b(x)`.)
-/

@[expose] public section

namespace Papers.arxiv_2509_07474

open scoped BigOperators ContDiff Matrix MatrixOrder

/-! ### 1. Nonlinear Diffusivity -/

section Diffusivity

/-- State-dependent diffusivity `d(v) = 0.1 * tanh(v)` of the Allen--Cahn equation. -/
noncomputable def acDiffusivity (v : ℝ) : ℝ := (1 / 10 : ℝ) * Real.tanh v

theorem acDiffusivity_def : acDiffusivity = fun v ↦ (1 / 10 : ℝ) * Real.tanh v := rfl
@[simp, grind =] theorem acDiffusivity_apply (v : ℝ) :
    acDiffusivity v = (1 / 10 : ℝ) * Real.tanh v := rfl

/-- At `v = 0`, the nonlinear diffusivity vanishes. -/
theorem acDiffusivity_zero : acDiffusivity 0 = 0 := by simp [acDiffusivity_apply]

/-- `acDiffusivity` is an odd function of `v`. -/
theorem acDiffusivity_neg (v : ℝ) : acDiffusivity (-v) = -acDiffusivity v := by
  simp [acDiffusivity_apply]

/-- `acDiffusivity` is smooth (`ContDiff ℝ n`) for every regularity order `n : ℕ∞ω`. -/
theorem contDiff_acDiffusivity {n : ℕ∞ω} : ContDiff ℝ n acDiffusivity := by
  have hfun : acDiffusivity = fun v : ℝ ↦ (1 / 10 : ℝ) * (Real.sinh v / Real.cosh v) := by
    ext v; rw [acDiffusivity_apply, Real.tanh_eq_sinh_div_cosh]
  rw [hfun]
  exact contDiff_const.mul (Real.contDiff_sinh.div Real.contDiff_cosh fun v ↦ (Real.cosh_pos v).ne')

/-- Pointwise derivative `HasDerivAt acDiffusivity ((1 / 10) / cosh(v)^2) v`. -/
theorem hasDerivAt_acDiffusivity (v : ℝ) :
    HasDerivAt acDiffusivity ((1 / 10 : ℝ) / Real.cosh v ^ 2) v := by
  have hfun : acDiffusivity = fun x : ℝ ↦ (1 / 10 : ℝ) * (Real.sinh x / Real.cosh x) := by
    ext x; rw [acDiffusivity_apply, Real.tanh_eq_sinh_div_cosh]
  rw [hfun]
  have htanh :
      HasDerivAt (fun x : ℝ ↦ Real.sinh x / Real.cosh x)
        ((Real.cosh v * Real.cosh v - Real.sinh v * Real.sinh v) / Real.cosh v ^ 2) v :=
    (Real.hasDerivAt_sinh v).div (Real.hasDerivAt_cosh v) (Real.cosh_pos v).ne'
  refine (htanh.const_mul (1 / 10 : ℝ)).congr_deriv ?_
  rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq, mul_one_div]

/-- `acDiffusivity` is everywhere differentiable on `ℝ`. -/
theorem differentiable_acDiffusivity : Differentiable ℝ acDiffusivity := fun v ↦
  (hasDerivAt_acDiffusivity v).differentiableAt

/-- `acDiffusivity` is strictly increasing on `ℝ`. -/
theorem acDiffusivity_strictMono : StrictMono acDiffusivity := by
  refine strictMono_of_deriv_pos fun v ↦ ?_
  rw [(hasDerivAt_acDiffusivity v).deriv]
  exact div_pos (by norm_num) (sq_pos_of_pos (Real.cosh_pos v))

/-- Strict uniform diffusivity bound `|acDiffusivity v| < 1 / 10` for all `v : ℝ`. -/
theorem abs_acDiffusivity_lt (v : ℝ) : |acDiffusivity v| < 1 / 10 := by
  rw [acDiffusivity_apply, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
  simpa using mul_lt_mul_of_pos_left (Real.abs_tanh_lt_one v) (by norm_num : (0 : ℝ) < 1 / 10)

/-- Sign characterization: `0 < acDiffusivity v ↔ 0 < v`. -/
theorem acDiffusivity_pos_iff {v : ℝ} : 0 < acDiffusivity v ↔ 0 < v := by
  simpa [acDiffusivity_zero] using acDiffusivity_strictMono.lt_iff_lt (a := 0) (b := v)

/-- Positivity of `acDiffusivity v` for positive states `0 < v`. -/
theorem acDiffusivity_pos_of_pos {v : ℝ} (hv : 0 < v) : 0 < acDiffusivity v :=
  acDiffusivity_pos_iff.mpr hv

end Diffusivity

/-! ### 2. Continuous Periodic Allen--Cahn PDE -/

section ContinuousPDE

/-- Classical `l`-periodic solution of the nonlinear-diffusivity Allen--Cahn equation
`∂_t v = ∂_x(d(v) ∂_x v) - v^3 + v` on `x ∈ ℝ`, `t > 0`, with spatial domain length `0 < l`. -/
def IsPeriodicAllenCahnSolution (l : ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  0 < l ∧
  (∀ t > 0, ∀ x : ℝ, v t (x + l) = v t x) ∧
  (∀ t > 0, Differentiable ℝ (v t)) ∧
  (∀ t > 0, ∀ x : ℝ, ∃ fluxDeriv : ℝ,
    HasDerivAt (fun y ↦ acDiffusivity (v t y) * deriv (v t) y) fluxDeriv x ∧
    HasDerivAt (fun τ ↦ v τ x) (fluxDeriv - v t x ^ 3 + v t x) t)

theorem isPeriodicAllenCahnSolution_def (l : ℝ) (v : ℝ → ℝ → ℝ) :
    IsPeriodicAllenCahnSolution l v ↔
      0 < l ∧ (∀ t > 0, ∀ x : ℝ, v t (x + l) = v t x) ∧
      (∀ t > 0, Differentiable ℝ (v t)) ∧
      (∀ t > 0, ∀ x : ℝ, ∃ fluxDeriv : ℝ,
        HasDerivAt (fun y ↦ acDiffusivity (v t y) * deriv (v t) y) fluxDeriv x ∧
        HasDerivAt (fun τ ↦ v τ x) (fluxDeriv - v t x ^ 3 + v t x) t) := Iff.rfl

/-- Domain length positivity extracted from `IsPeriodicAllenCahnSolution`. -/
theorem IsPeriodicAllenCahnSolution.pos_length {l : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsPeriodicAllenCahnSolution l v) : 0 < l := hv.1

/-- Spatial `l`-periodicity at positive times. -/
theorem IsPeriodicAllenCahnSolution.periodic {l : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsPeriodicAllenCahnSolution l v) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    v t (x + l) = v t x := hv.2.1 t ht x

/-- Periodic Dirichlet endpoint condition `v t 0 = v t l` for `t > 0`. -/
theorem IsPeriodicAllenCahnSolution.boundary_val_eq {l : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsPeriodicAllenCahnSolution l v) {t : ℝ} (ht : 0 < t) :
    v t 0 = v t l := by simpa using (hv.periodic ht 0).symm

/-- Spatial derivative `l`-periodicity `deriv (v t) (x + l) = deriv (v t) x` for `t > 0`. -/
theorem IsPeriodicAllenCahnSolution.periodic_deriv {l : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsPeriodicAllenCahnSolution l v) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (v t) (x + l) = deriv (v t) x := by
  have hfun : (fun y ↦ v t (y + l)) = v t := funext fun y ↦ hv.periodic ht y
  rw [← deriv_comp_add_const (v t) l x, hfun]

/-- Periodic Neumann endpoint condition `deriv (v t) 0 = deriv (v t) l` for `t > 0`. -/
theorem IsPeriodicAllenCahnSolution.boundary_deriv_eq {l : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsPeriodicAllenCahnSolution l v) {t : ℝ} (ht : 0 < t) :
    deriv (v t) 0 = deriv (v t) l := by simpa using (hv.periodic_deriv ht 0).symm

/-- Pointwise `deriv` identity for the continuous Allen--Cahn equation at `t > 0`. -/
theorem IsPeriodicAllenCahnSolution.pde_deriv {l : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsPeriodicAllenCahnSolution l v) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun τ ↦ v τ x) t =
      deriv (fun y ↦ acDiffusivity (v t y) * deriv (v t) y) x - v t x ^ 3 + v t x := by
  obtain ⟨fluxDeriv, hflux, htime⟩ := hv.2.2.2 t ht x
  rw [htime.deriv, hflux.deriv]

/-- Characterization of spatially-and-temporally constant solutions for `0 < l`:
`v _ _ = c` solves the periodic Allen--Cahn PDE if and only if `c ∈ {0, 1, -1}`. -/
theorem isPeriodicAllenCahnSolution_const_iff {l : ℝ} (hl : 0 < l) (c : ℝ) :
    IsPeriodicAllenCahnSolution l (fun _ _ ↦ c) ↔ c = 0 ∨ c = 1 ∨ c = -1 := by
  constructor
  · intro hv
    have hpde := hv.pde_deriv one_pos 0
    have h0 : deriv (fun _ : ℝ ↦ c) 1 = 0 := deriv_const 1 c
    have h1 : deriv (fun y : ℝ ↦ acDiffusivity c * deriv (fun _ : ℝ ↦ c) y) 0 = 0 := by
      simp [deriv_const]
    rw [h0, h1] at hpde
    have hfac : c * (c - 1) * (c + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hc01 | hc1
    · rcases mul_eq_zero.mp hc01 with hc0 | hc_sub
      · exact Or.inl hc0
      · exact Or.inr (Or.inl (sub_eq_zero.mp hc_sub))
    · exact Or.inr (Or.inr (add_eq_zero_iff_eq_neg.mp hc1))
  · intro hc
    refine ⟨hl, fun _ _ _ ↦ rfl, fun _ _ ↦ differentiable_const c, fun t _ x ↦ ⟨0, ?_, ?_⟩⟩
    · have hflux : (fun y : ℝ ↦ acDiffusivity c * deriv (fun _ : ℝ ↦ c) y) = fun _ ↦ 0 := by
        ext y; simp
      rw [hflux]; exact hasDerivAt_const x 0
    · have hzero : 0 - c ^ 3 + c = 0 := by rcases hc with rfl | rfl | rfl <;> norm_num
      rw [hzero]; exact hasDerivAt_const t c

/-- The zero equilibrium `0` is a periodic Allen--Cahn solution for any `0 < l`. -/
theorem isPeriodicAllenCahnSolution_zero {l : ℝ} (hl : 0 < l) :
    IsPeriodicAllenCahnSolution l (fun _ _ ↦ 0) :=
  (isPeriodicAllenCahnSolution_const_iff hl 0).mpr (Or.inl rfl)

/-- The unit equilibrium `1` is a periodic Allen--Cahn solution for any `0 < l`. -/
theorem isPeriodicAllenCahnSolution_one {l : ℝ} (hl : 0 < l) :
    IsPeriodicAllenCahnSolution l (fun _ _ ↦ 1) :=
  (isPeriodicAllenCahnSolution_const_iff hl 1).mpr (Or.inr (Or.inl rfl))

/-- The negative unit equilibrium `-1` is a periodic Allen--Cahn solution for any `0 < l`. -/
theorem isPeriodicAllenCahnSolution_neg_one {l : ℝ} (hl : 0 < l) :
    IsPeriodicAllenCahnSolution l (fun _ _ ↦ -1) :=
  (isPeriodicAllenCahnSolution_const_iff hl (-1)).mpr (Or.inr (Or.inr rfl))

end ContinuousPDE

/-! ### 3. Initial Stripe Pattern, Statement Discrepancy, Repair, and Clipping -/

section InitialPattern

/-- Literal printed stripe-pattern formula `(1 + sign(sin(2 * π * mStripes) * x / l)) / 2`. -/
noncomputable def paperStripeTemplate (l : ℝ) (mStripes : ℕ) (x : ℝ) : ℝ :=
  (1 + Real.sign (Real.sin (2 * Real.pi * (mStripes : ℝ)) * x / l)) / 2

theorem paperStripeTemplate_def (l : ℝ) (mStripes : ℕ) :
    paperStripeTemplate l mStripes =
      fun x ↦ (1 + Real.sign (Real.sin (2 * Real.pi * (mStripes : ℝ)) * x / l)) / 2 := rfl
@[simp, grind =] theorem paperStripeTemplate_apply (l : ℝ) (mStripes : ℕ) (x : ℝ) :
    paperStripeTemplate l mStripes x =
      (1 + Real.sign (Real.sin (2 * Real.pi * (mStripes : ℝ)) * x / l)) / 2 := rfl

/-- Because `sin(2 * π * mStripes) = 0` for every `mStripes : ℕ`, the literal printed stripe
formula is identically constant equal to `1 / 2` for all `l`, `mStripes`, and `x`. -/
theorem paperStripeTemplate_eq_half (l : ℝ) (mStripes : ℕ) (x : ℝ) :
    paperStripeTemplate l mStripes x = 1 / 2 := by
  have harg : 2 * Real.pi * (mStripes : ℝ) = ((2 * mStripes : ℕ) : ℝ) * Real.pi := by
    push_cast; ring
  rw [paperStripeTemplate_apply, harg, Real.sin_nat_mul_pi, zero_mul, zero_div, Real.sign_zero,
    add_zero]

/-- Disproof of the claimed `{0, 1}` membership for the literal printed stripe formula:
for all `l`, `mStripes`, and `x`, `paperStripeTemplate l mStripes x ∉ ({0, 1} : Set ℝ)`. -/
theorem paperStripeTemplate_not_mem_zero_one (l : ℝ) (mStripes : ℕ) (x : ℝ) :
    paperStripeTemplate l mStripes x ∉ ({0, 1} : Set ℝ) := by
  rw [paperStripeTemplate_eq_half]; norm_num

/-- Regrouped sinusoidal stripe template `(1 + sign(sin(2 * π * mStripes * x / l))) / 2`. -/
noncomputable def intendedSineStripe (l : ℝ) (mStripes : ℕ) (x : ℝ) : ℝ :=
  (1 + Real.sign (Real.sin (2 * Real.pi * (mStripes : ℝ) * x / l))) / 2

theorem intendedSineStripe_def (l : ℝ) (mStripes : ℕ) :
    intendedSineStripe l mStripes =
      fun x ↦ (1 + Real.sign (Real.sin (2 * Real.pi * (mStripes : ℝ) * x / l))) / 2 := rfl
@[simp, grind =] theorem intendedSineStripe_apply (l : ℝ) (mStripes : ℕ) (x : ℝ) :
    intendedSineStripe l mStripes x =
      (1 + Real.sign (Real.sin (2 * Real.pi * (mStripes : ℝ) * x / l))) / 2 := rfl

/-- Even after regrouping the sine argument, `Real.sign 0 = 0` forces `intendedSineStripe` to take
the value `1 / 2 ∉ {0, 1}` at `x = 0` (and at every node where the sine vanishes). -/
theorem intendedSineStripe_zero (l : ℝ) (mStripes : ℕ) :
    intendedSineStripe l mStripes 0 = 1 / 2 := by simp [intendedSineStripe_apply]

/-- At `x = 0`, `intendedSineStripe l mStripes 0 ∉ ({0, 1} : Set ℝ)`. -/
theorem intendedSineStripe_zero_not_mem_zero_one (l : ℝ) (mStripes : ℕ) :
    intendedSineStripe l mStripes 0 ∉ ({0, 1} : Set ℝ) := by
  rw [intendedSineStripe_zero]; norm_num

/-- Away from sinusoidal zeros, `intendedSineStripe` takes values in `{0, 1}`. -/
theorem intendedSineStripe_mem_zero_one_of_sin_ne_zero {l : ℝ} {mStripes : ℕ} {x : ℝ}
    (hsin : Real.sin (2 * Real.pi * (mStripes : ℝ) * x / l) ≠ 0) :
    intendedSineStripe l mStripes x ∈ ({0, 1} : Set ℝ) := by
  rw [intendedSineStripe_apply]
  rcases Real.sign_apply_eq_of_ne_zero _ hsin with hs | hs <;> rw [hs] <;> norm_num

/-- Sharp `{0, 1}`-valued periodic stripe template
`if 0 ≤ sin(2 * π * mStripes * x / l) then 1 else 0`. -/
noncomputable def repairedStripeTemplate (l : ℝ) (mStripes : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ Real.sin (2 * Real.pi * (mStripes : ℝ) * x / l) then 1 else 0

theorem repairedStripeTemplate_def (l : ℝ) (mStripes : ℕ) :
    repairedStripeTemplate l mStripes =
      fun x ↦ if 0 ≤ Real.sin (2 * Real.pi * (mStripes : ℝ) * x / l) then 1 else 0 := rfl
@[simp, grind =] theorem repairedStripeTemplate_apply (l : ℝ) (mStripes : ℕ) (x : ℝ) :
    repairedStripeTemplate l mStripes x =
      if 0 ≤ Real.sin (2 * Real.pi * (mStripes : ℝ) * x / l) then 1 else 0 := rfl

/-- `repairedStripeTemplate` takes values in `{0, 1}` everywhere on `ℝ`. -/
theorem repairedStripeTemplate_mem_zero_one (l : ℝ) (mStripes : ℕ) (x : ℝ) :
    repairedStripeTemplate l mStripes x ∈ ({0, 1} : Set ℝ) := by
  rw [repairedStripeTemplate_apply]; split_ifs <;> simp

private lemma sin_periodic_nat_scaled {l : ℝ} (hl : l ≠ 0) (m : ℕ) (x : ℝ) :
    Real.sin (2 * Real.pi * (m : ℝ) * (x + l) / l) =
      Real.sin (2 * Real.pi * (m : ℝ) * x / l) := by
  have harg : 2 * Real.pi * (m : ℝ) * (x + l) / l =
      2 * Real.pi * (m : ℝ) * x / l + (m : ℝ) * (2 * Real.pi) := by field_simp
  rw [harg, Real.sin_add_nat_mul_two_pi]

/-- For `l ≠ 0`, `repairedStripeTemplate l mStripes` is `l`-periodic. -/
theorem repairedStripeTemplate_periodic {l : ℝ} (hl : l ≠ 0) (mStripes : ℕ) (x : ℝ) :
    repairedStripeTemplate l mStripes (x + l) = repairedStripeTemplate l mStripes x := by
  simp only [repairedStripeTemplate_apply, sin_periodic_nat_scaled hl]

/-- Away from sinusoidal zeros, `repairedStripeTemplate` agrees with `intendedSineStripe`. -/
theorem repairedStripeTemplate_eq_intendedSineStripe_of_sin_ne_zero {l : ℝ} {mStripes : ℕ} {x : ℝ}
    (hsin : Real.sin (2 * Real.pi * (mStripes : ℝ) * x / l) ≠ 0) :
    repairedStripeTemplate l mStripes x = intendedSineStripe l mStripes x := by
  rw [repairedStripeTemplate_apply, intendedSineStripe_apply]
  rcases lt_or_gt_of_ne hsin with hneg | hpos
  · simp [hneg.not_ge, Real.sign_of_neg hneg]
  · simp [hpos.le, Real.sign_of_pos hpos]

/-- Projection `Π_{[0, 1]}(w) = min 1 (max 0 w)` onto the unit interval `[0, 1]`. -/
def clipUnitInterval (w : ℝ) : ℝ := min 1 (max 0 w)

theorem clipUnitInterval_def : clipUnitInterval = fun w ↦ min 1 (max 0 w) := rfl
@[simp, grind =] theorem clipUnitInterval_apply (w : ℝ) :
    clipUnitInterval w = min 1 (max 0 w) := rfl

/-- `clipUnitInterval w` always lies in `[0, 1]`. -/
theorem clipUnitInterval_mem_Icc (w : ℝ) : clipUnitInterval w ∈ Set.Icc (0 : ℝ) 1 := by
  rw [clipUnitInterval_apply, Set.mem_Icc]
  exact ⟨le_min zero_le_one (le_max_left 0 w), min_le_left 1 _⟩

/-- `clipUnitInterval` acts as the identity on `[0, 1]`. -/
theorem clipUnitInterval_eq_self {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    clipUnitInterval w = w := by
  rw [clipUnitInterval_apply, max_eq_right hw.1, min_eq_right hw.2]

/-- Perturbed initial profile `ṽ_0(x) = b(x) + A * sin(2 * π * k * x / l + φ)`. -/
noncomputable def acInitialPerturbed (b : ℝ → ℝ) (l A : ℝ) (k : ℕ) (phi x : ℝ) : ℝ :=
  b x + A * Real.sin (2 * Real.pi * (k : ℝ) * x / l + phi)

theorem acInitialPerturbed_def (b : ℝ → ℝ) (l A : ℝ) (k : ℕ) (phi : ℝ) :
    acInitialPerturbed b l A k phi =
      fun x ↦ b x + A * Real.sin (2 * Real.pi * (k : ℝ) * x / l + phi) := rfl
@[simp, grind =] theorem acInitialPerturbed_apply (b : ℝ → ℝ) (l A : ℝ) (k : ℕ) (phi x : ℝ) :
    acInitialPerturbed b l A k phi x =
      b x + A * Real.sin (2 * Real.pi * (k : ℝ) * x / l + phi) := rfl

/-- Clipped initial condition `v_0(x) = Π_{[0, 1]}(b(x) + A * sin(2 * π * k * x / l + φ))`. -/
noncomputable def acInitialClipped (b : ℝ → ℝ) (l A : ℝ) (k : ℕ) (phi x : ℝ) : ℝ :=
  clipUnitInterval (acInitialPerturbed b l A k phi x)

theorem acInitialClipped_def (b : ℝ → ℝ) (l A : ℝ) (k : ℕ) (phi : ℝ) :
    acInitialClipped b l A k phi =
      fun x ↦ clipUnitInterval (acInitialPerturbed b l A k phi x) := rfl
@[simp, grind =] theorem acInitialClipped_apply (b : ℝ → ℝ) (l A : ℝ) (k : ℕ) (phi x : ℝ) :
    acInitialClipped b l A k phi x =
      clipUnitInterval (acInitialPerturbed b l A k phi x) := rfl

/-- `acInitialClipped` takes values in `[0, 1]` unconditionally. -/
theorem acInitialClipped_mem_Icc (b : ℝ → ℝ) (l A : ℝ) (k : ℕ) (phi x : ℝ) :
    acInitialClipped b l A k phi x ∈ Set.Icc (0 : ℝ) 1 := clipUnitInterval_mem_Icc _

/-- When `l ≠ 0` and the template `b` is `l`-periodic, `acInitialClipped` is `l`-periodic. -/
theorem acInitialClipped_periodic {b : ℝ → ℝ} {l : ℝ} (hl : l ≠ 0)
    (hb : ∀ x, b (x + l) = b x) (A : ℝ) (k : ℕ) (phi x : ℝ) :
    acInitialClipped b l A k phi (x + l) = acInitialClipped b l A k phi x := by
  have harg : 2 * Real.pi * (k : ℝ) * (x + l) / l + phi =
      (2 * Real.pi * (k : ℝ) * x / l + phi) + (k : ℝ) * (2 * Real.pi) := by
    field_simp; ring
  simp only [acInitialClipped_apply, acInitialPerturbed_apply, hb x, harg,
    Real.sin_add_nat_mul_two_pi]

end InitialPattern

/-! ### 4. Conservative Periodic Finite-Volume Explicit Euler Scheme -/

section FiniteVolumeScheme

/-- Cell-face arithmetic-averaged diffusivity `d_{i + 1/2} = (d(v_i) + d(v_{i+1})) / 2`
with periodic indexing on `ZMod N`. -/
noncomputable def fvFaceDiff {N : ℕ} (d : ℝ → ℝ) (v : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  (d (v i) + d (v (i + 1))) / 2

theorem fvFaceDiff_def {N : ℕ} (d : ℝ → ℝ) (v : ZMod N → ℝ) :
    fvFaceDiff d v = fun i ↦ (d (v i) + d (v (i + 1))) / 2 := rfl

@[simp, grind =] theorem fvFaceDiff_apply {N : ℕ} (d : ℝ → ℝ) (v : ZMod N → ℝ) (i : ZMod N) :
    fvFaceDiff d v i = (d (v i) + d (v (i + 1))) / 2 := rfl

/-- Periodic finite-volume diffusive flux `J_{i + 1/2} = d_{i + 1/2} * (v_{i+1} - v_i) / Δx`. -/
noncomputable def fvFlux {N : ℕ} (d : ℝ → ℝ) (Δx : ℝ) (v : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  fvFaceDiff d v i * (v (i + 1) - v i) / Δx

theorem fvFlux_def {N : ℕ} (d : ℝ → ℝ) (Δx : ℝ) (v : ZMod N → ℝ) :
    fvFlux d Δx v = fun i ↦ fvFaceDiff d v i * (v (i + 1) - v i) / Δx := rfl

@[simp, grind =] theorem fvFlux_apply {N : ℕ} (d : ℝ → ℝ) (Δx : ℝ) (v : ZMod N → ℝ) (i : ZMod N) :
    fvFlux d Δx v i = fvFaceDiff d v i * (v (i + 1) - v i) / Δx := rfl

/-- Conservative finite-volume diffusive flux divergence `(J_{i + 1/2} - J_{i - 1/2}) / Δx`. -/
noncomputable def fvDiffusionDiv {N : ℕ} (d : ℝ → ℝ) (Δx : ℝ) (v : ZMod N → ℝ)
    (i : ZMod N) : ℝ :=
  (fvFlux d Δx v i - fvFlux d Δx v (i - 1)) / Δx

theorem fvDiffusionDiv_def {N : ℕ} (d : ℝ → ℝ) (Δx : ℝ) (v : ZMod N → ℝ) :
    fvDiffusionDiv d Δx v = fun i ↦ (fvFlux d Δx v i - fvFlux d Δx v (i - 1)) / Δx := rfl

@[simp, grind =] theorem fvDiffusionDiv_apply {N : ℕ} (d : ℝ → ℝ) (Δx : ℝ) (v : ZMod N → ℝ)
    (i : ZMod N) :
    fvDiffusionDiv d Δx v i = (fvFlux d Δx v i - fvFlux d Δx v (i - 1)) / Δx := rfl

/-- Explicit Euler update for the finite-volume Allen--Cahn scheme on `ZMod N`. -/
noncomputable def fvEulerStep {N : ℕ} (d : ℝ → ℝ) (Δt Δx : ℝ) (v : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  v i + Δt * (fvDiffusionDiv d Δx v i - v i ^ 3 + v i)

theorem fvEulerStep_def {N : ℕ} (d : ℝ → ℝ) (Δt Δx : ℝ) (v : ZMod N → ℝ) :
    fvEulerStep d Δt Δx v = fun i ↦ v i + Δt * (fvDiffusionDiv d Δx v i - v i ^ 3 + v i) := rfl

@[simp, grind =] theorem fvEulerStep_apply {N : ℕ} (d : ℝ → ℝ) (Δt Δx : ℝ) (v : ZMod N → ℝ)
    (i : ZMod N) :
    fvEulerStep d Δt Δx v i = v i + Δt * (fvDiffusionDiv d Δx v i - v i ^ 3 + v i) := rfl

/-- Expanded stencil form of `fvEulerStep` in terms of face diffusivities `fvFaceDiff` and
`(Δx)^2`. -/
theorem fvEulerStep_eq_expanded {N : ℕ} (d : ℝ → ℝ) (Δt Δx : ℝ) (v : ZMod N → ℝ) (i : ZMod N) :
    fvEulerStep d Δt Δx v i =
      v i + Δt * ((fvFaceDiff d v i * (v (i + 1) - v i) -
        fvFaceDiff d v (i - 1) * (v i - v (i - 1))) / Δx ^ 2 - v i ^ 3 + v i) := by
  simp only [fvEulerStep_apply, fvDiffusionDiv_apply, fvFlux_apply, sub_add_cancel]
  ring

/-- Discrete diffusive conservation: the conservative flux divergence sums to `0` over `ZMod N`. -/
theorem sum_fvDiffusionDiv {N : ℕ} [NeZero N] (d : ℝ → ℝ) (Δx : ℝ) (v : ZMod N → ℝ) :
    ∑ i : ZMod N, fvDiffusionDiv d Δx v i = 0 := by
  simp_rw [fvDiffusionDiv_apply, ← Finset.sum_div, Finset.sum_sub_distrib]
  have hshift : ∑ i : ZMod N, fvFlux d Δx v (i - 1) = ∑ i : ZMod N, fvFlux d Δx v i :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) (fvFlux d Δx v)
  rw [hshift, sub_self, zero_div]

/-- Discrete total-mass update of one explicit Euler step depends solely on the reaction term. -/
theorem sum_fvEulerStep {N : ℕ} [NeZero N] (d : ℝ → ℝ) (Δt Δx : ℝ) (v : ZMod N → ℝ) :
    ∑ i : ZMod N, fvEulerStep d Δt Δx v i =
      ∑ i : ZMod N, (v i + Δt * (v i - v i ^ 3)) := by
  simp_rw [fvEulerStep_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hreac : ∑ i : ZMod N, (fvDiffusionDiv d Δx v i - v i ^ 3 + v i) =
      ∑ i : ZMod N, (v i - v i ^ 3) := by
    have hsplit : ∀ i : ZMod N,
        fvDiffusionDiv d Δx v i - v i ^ 3 + v i = fvDiffusionDiv d Δx v i + (v i - v i ^ 3) :=
      fun i ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, sum_fvDiffusionDiv, zero_add]
  rw [hreac]

/-- Constant-diffusivity bridge: for `d ≡ c`, `fvDiffusionDiv` equals
`-(c / Δx ^ 2) • (Matrix.periodicLaplacian N *ᵥ v)`. -/
theorem fvDiffusionDiv_const {N : ℕ} [NeZero N] (c Δx : ℝ) (v : ZMod N → ℝ) :
    fvDiffusionDiv (fun _ ↦ c) Δx v = -(c / Δx ^ 2) • (Matrix.periodicLaplacian N *ᵥ v) := by
  ext i
  rw [Pi.smul_apply, smul_eq_mul, fvDiffusionDiv_apply, fvFlux_apply, fvFlux_apply,
    fvFaceDiff_apply, fvFaceDiff_apply, sub_add_cancel, Matrix.periodicLaplacian_mulVec]
  ring

/-- For nonzero constant diffusivity `c ≠ 0` and nonzero mesh spacing `Δx ≠ 0`, `fvDiffusionDiv`
vanishes if and only if `v` is constant on `ZMod N`. -/
theorem fvDiffusionDiv_const_eq_zero_iff {N : ℕ} [NeZero N] {c Δx : ℝ} (hc : c ≠ 0)
    (hΔx : Δx ≠ 0) (v : ZMod N → ℝ) :
    fvDiffusionDiv (fun _ ↦ c) Δx v = 0 ↔ ∀ i j : ZMod N, v i = v j := by
  rw [fvDiffusionDiv_const, neg_smul, neg_eq_zero, smul_eq_zero,
    ← Matrix.periodicLaplacian_mulVec_eq_zero_iff N v]
  have hcoeff : c / Δx ^ 2 ≠ 0 := div_ne_zero hc (pow_ne_zero 2 hΔx)
  simp [hcoeff]

/-- Equilibrium preservation: constant states `0`, `1`, and `-1` are fixed points of `fvEulerStep`
for every diffusivity `d`, step size `Δt`, and mesh spacing `Δx`. -/
theorem fvEulerStep_const_eq_self_of_mem (N : ℕ) (d : ℝ → ℝ) (Δt Δx : ℝ) {c : ℝ}
    (hc : c = 0 ∨ c = 1 ∨ c = -1) :
    fvEulerStep d Δt Δx (fun _ : ZMod N ↦ c) = fun _ : ZMod N ↦ c := by
  ext i
  have hflux : ∀ j : ZMod N, fvFlux d Δx (fun _ ↦ c) j = 0 := fun j ↦ by simp [fvFlux_apply]
  rw [fvEulerStep_apply, fvDiffusionDiv_apply, hflux, hflux, sub_self, zero_div, zero_sub]
  rcases hc with rfl | rfl | rfl <;> norm_num

/-- Characterization of constant fixed points of `fvEulerStep` for `Δt ≠ 0`. -/
theorem fvEulerStep_const_eq_self_iff (N : ℕ) (d : ℝ → ℝ) {Δt : ℝ} (hΔt : Δt ≠ 0)
    (Δx c : ℝ) :
    fvEulerStep d Δt Δx (fun _ : ZMod N ↦ c) = (fun _ : ZMod N ↦ c) ↔
      c = 0 ∨ c = 1 ∨ c = -1 := by
  constructor
  · intro hfix
    have h0 := congr_fun hfix 0
    have hdiv : fvDiffusionDiv d Δx (fun _ : ZMod N ↦ c) 0 = 0 := by
      simp [fvDiffusionDiv_apply, fvFlux_apply]
    rw [fvEulerStep_apply, hdiv, zero_sub] at h0
    have hmul : Δt * (-c ^ 3 + c) = 0 := by linarith
    have hpoly : -c ^ 3 + c = 0 := (mul_eq_zero.mp hmul).resolve_left hΔt
    have hfac : c * (c - 1) * (c + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hc01 | hc1
    · rcases mul_eq_zero.mp hc01 with hc0 | hc_sub
      · exact Or.inl hc0
      · exact Or.inr (Or.inl (sub_eq_zero.mp hc_sub))
    · exact Or.inr (Or.inr (add_eq_zero_iff_eq_neg.mp hc1))
  · exact fvEulerStep_const_eq_self_of_mem N d Δt Δx

end FiniteVolumeScheme

/-! ### 5. Whitened Innovation Loss -/

section WhitenedLoss

/-- Squared whitened innovation `‖S^{-1/2} e‖_2^2` computed via `(CFC.sqrt S)⁻¹ *ᵥ e` in
`EuclideanSpace ℝ m`. -/
noncomputable def whitenedInnovSq {m : Type*} [Fintype m] [DecidableEq m]
    (S : Matrix m m ℝ) (e : m → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ e) : EuclideanSpace ℝ m)‖ ^ 2

theorem whitenedInnovSq_def {m : Type*} [Fintype m] [DecidableEq m]
    (S : Matrix m m ℝ) (e : m → ℝ) :
    whitenedInnovSq S e = ‖(WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ e) : EuclideanSpace ℝ m)‖ ^ 2 := rfl

/-- `whitenedInnovSq S e` is always nonnegative. -/
theorem whitenedInnovSq_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    (S : Matrix m m ℝ) (e : m → ℝ) : 0 ≤ whitenedInnovSq S e := by
  rw [whitenedInnovSq_def]; positivity

private lemma cfc_sqrt_transpose_inv_mul_inv {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : S.PosDef) :
    ((CFC.sqrt S)⁻¹)ᵀ * (CFC.sqrt S)⁻¹ = S⁻¹ := by
  have hsq : CFC.sqrt S * (CFC.sqrt S)ᵀ = S := hS.posSemidef.sqrt_mul_transpose_sqrt
  have hdet_sq : (CFC.sqrt S).det * (CFC.sqrt S).det = S.det := by
    simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hsq
  have hdet_ne : (CFC.sqrt S).det ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hdet_sq; exact hS.det_pos.ne hdet_sq
  have hunitA : IsUnit (CFC.sqrt S).det := isUnit_iff_ne_zero.mpr hdet_ne
  have hunitAt : IsUnit ((CFC.sqrt S)ᵀ).det := by rw [Matrix.det_transpose]; exact hunitA
  have hprod : S * (((CFC.sqrt S)⁻¹)ᵀ * (CFC.sqrt S)⁻¹) = 1 := by
    calc S * (((CFC.sqrt S)⁻¹)ᵀ * (CFC.sqrt S)⁻¹)
        = (CFC.sqrt S * (CFC.sqrt S)ᵀ) * (((CFC.sqrt S)ᵀ)⁻¹ * (CFC.sqrt S)⁻¹) := by
          rw [hsq, Matrix.transpose_nonsing_inv]
      _ = CFC.sqrt S * ((CFC.sqrt S)ᵀ * ((CFC.sqrt S)ᵀ)⁻¹) * (CFC.sqrt S)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = CFC.sqrt S * (CFC.sqrt S)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hunitAt, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv _ hunitA
  exact (Matrix.inv_eq_right_inv hprod).symm

/-- For positive-definite `S`, the squared whitened innovation equals the Mahalanobis quadratic
form `e ⬝ᵥ S⁻¹ *ᵥ e`. -/
theorem whitenedInnovSq_eq_dotProduct_inv {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : S.PosDef) (e : m → ℝ) :
    whitenedInnovSq S e = e ⬝ᵥ S⁻¹ *ᵥ e := by
  rw [whitenedInnovSq_def, EuclideanSpace.real_norm_sq_eq]
  have hdot : (∑ i : m, (WithLp.toLp 2 ((CFC.sqrt S)⁻¹ *ᵥ e) : EuclideanSpace ℝ m) i ^ 2) =
      ((CFC.sqrt S)⁻¹ *ᵥ e) ⬝ᵥ ((CFC.sqrt S)⁻¹ *ᵥ e) := by
    simp only [dotProduct, sq]
  rw [hdot]
  nth_rewrite 1 [← Matrix.vecMul_transpose]
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, cfc_sqrt_transpose_inv_mul_inv hS]

/-- For positive-definite `S`, `whitenedInnovSq S e = 0` if and only if `e = 0`. -/
theorem whitenedInnovSq_eq_zero_iff {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : S.PosDef) (e : m → ℝ) :
    whitenedInnovSq S e = 0 ↔ e = 0 := by
  rw [whitenedInnovSq_eq_dotProduct_inv hS]
  constructor
  · intro h0; by_contra he
    have hpos := hS.inv.dotProduct_mulVec_pos he
    rw [star_trivial, h0] at hpos; exact lt_irrefl 0 hpos
  · rintro rfl; simp

/-- Mean whitened innovation loss `(1 / n_t) * ∑ t, ‖S_t^{-1/2} (z_t - H *ᵥ x_t)‖_2^2`. -/
noncomputable def whitenedInnovLoss {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (n_t : ℕ) (S : Fin n_t → Matrix m m ℝ) (H : Matrix m n ℝ) (z : Fin n_t → m → ℝ)
    (x : Fin n_t → n → ℝ) : ℝ :=
  (1 / (n_t : ℝ)) * ∑ t : Fin n_t, whitenedInnovSq (S t) (z t - H *ᵥ x t)

theorem whitenedInnovLoss_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (n_t : ℕ) (S : Fin n_t → Matrix m m ℝ) (H : Matrix m n ℝ) (z : Fin n_t → m → ℝ)
    (x : Fin n_t → n → ℝ) :
    whitenedInnovLoss n_t S H z x =
      (1 / (n_t : ℝ)) * ∑ t : Fin n_t, whitenedInnovSq (S t) (z t - H *ᵥ x t) := rfl

/-- `whitenedInnovLoss` is nonnegative. -/
theorem whitenedInnovLoss_nonneg {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (n_t : ℕ) (S : Fin n_t → Matrix m m ℝ) (H : Matrix m n ℝ) (z : Fin n_t → m → ℝ)
    (x : Fin n_t → n → ℝ) : 0 ≤ whitenedInnovLoss n_t S H z x := by
  rw [whitenedInnovLoss_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ whitenedInnovSq_nonneg _ _)

/-- Under `[NeZero n_t]` and `∀ t, (S t).PosDef`, the whitened innovation loss vanishes if and only
if every predicted observation `H *ᵥ x t` matches `z t`. -/
theorem whitenedInnovLoss_eq_zero_iff {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {n_t : ℕ} [NeZero n_t] {S : Fin n_t → Matrix m m ℝ} (hS : ∀ t, (S t).PosDef)
    (H : Matrix m n ℝ) (z : Fin n_t → m → ℝ) (x : Fin n_t → n → ℝ) :
    whitenedInnovLoss n_t S H z x = 0 ↔ ∀ t : Fin n_t, H *ᵥ x t = z t := by
  have hnt_pos : (0 : ℝ) < (n_t : ℝ) := Nat.cast_pos.mpr (NeZero.pos n_t)
  have hcoef : (1 / (n_t : ℝ)) ≠ 0 := one_div_ne_zero hnt_pos.ne'
  rw [whitenedInnovLoss_def, mul_eq_zero, or_iff_right hcoef,
    Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ whitenedInnovSq_nonneg _ _)]
  refine ⟨fun h t ↦ ?_, fun h t _ ↦ ?_⟩
  · have ht0 := (whitenedInnovSq_eq_zero_iff (hS t) (z t - H *ᵥ x t)).mp (h t (Finset.mem_univ t))
    exact (sub_eq_zero.mp ht0).symm
  · rw [whitenedInnovSq_eq_zero_iff (hS t), sub_eq_zero, (h t).symm]

end WhitenedLoss

/-! ### 6. Linearized Discrete Operator, Bias, and Coordinate Jacobian -/

section LinearizedOperator

/-- Periodic central-difference Laplacian matrix `d_2 = -Matrix.periodicLaplacian N` on `ZMod N`. -/
def acLaplacian (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℝ :=
  -Matrix.periodicLaplacian N

theorem acLaplacian_def (N : ℕ) [NeZero N] : acLaplacian N = -Matrix.periodicLaplacian N := rfl
@[simp, grind =] theorem acLaplacian_apply (N : ℕ) [NeZero N] (i j : ZMod N) :
    acLaplacian N i j = -Matrix.periodicLaplacian N i j := rfl

/-- Matrix-vector action of `acLaplacian N`: `(d_2 *ᵥ v) i = v (i + 1) - 2 * v i + v (i - 1)`. -/
theorem acLaplacian_mulVec {N : ℕ} [NeZero N] (v : ZMod N → ℝ) (i : ZMod N) :
    (acLaplacian N *ᵥ v) i = v (i + 1) - 2 * v i + v (i - 1) := by
  rw [acLaplacian_def, Matrix.neg_mulVec, Pi.neg_apply, Matrix.periodicLaplacian_mulVec]; ring

private lemma zmod_nat_ne_zero_of_pos_lt {N k : ℕ} (hk0 : 0 < k) (hkN : k < N) :
    (k : ZMod N) ≠ 0 := by
  intro h
  have hv : (k : ZMod N).val = 0 := by simpa using congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkN] at hv; omega

private lemma zmod_stencil_distinct {N : ℕ} (hN : 3 ≤ N) (i : ZMod N) :
    i - 1 ≠ i ∧ i + 1 ≠ i ∧ i - 1 ≠ i + 1 := by
  have h1 : (1 : ZMod N) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_pos_lt (N := N) (k := 1) one_pos (by omega)
  have h2 : (2 : ZMod N) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_pos_lt (N := N) (k := 2) two_pos (by omega)
  exact ⟨fun h ↦ h1 (by linear_combination -h), fun h ↦ h1 (by linear_combination h),
    fun h ↦ h2 (by linear_combination -h)⟩

/-- For `3 ≤ N`, `acLaplacian N` has the exact four-branch stencil with `1` at `i - 1` and `i + 1`,
`-2` at `i`, and `0` elsewhere. -/
theorem acLaplacian_apply_of_three_le {N : ℕ} [NeZero N] (hN : 3 ≤ N) (i j : ZMod N) :
    acLaplacian N i j =
      if j = i - 1 then 1 else if j = i then -2 else if j = i + 1 then 1 else 0 := by
  obtain ⟨hnc1, hnc2, hpn⟩ := zmod_stencil_distinct hN i
  rw [acLaplacian_apply, Matrix.periodicLaplacian_apply]
  by_cases hprev : j = i - 1
  · subst hprev; simp [hnc1, hpn]
  · by_cases hcur : j = i
    · subst hcur; simp [hnc1.symm, hnc2.symm]
    · by_cases hnext : j = i + 1
      · subst hnext; simp [hnc2, hpn.symm]
      · simp [hprev, hcur, hnext]

/-- Linearized discrete state-transition operator
`F̂_k = I + Δt * (diag(d(v)) * (d_2 / Δx^2) + diag(1 - 3 * v^2))`. -/
noncomputable def acLinearizedOp {N : ℕ} [NeZero N] (d : ℝ → ℝ) (Δt Δx : ℝ)
    (v : ZMod N → ℝ) : Matrix (ZMod N) (ZMod N) ℝ :=
  1 + Δt • (Matrix.diagonal (fun i ↦ d (v i)) * ((1 / Δx ^ 2) • acLaplacian N) +
    Matrix.diagonal (fun i ↦ 1 - 3 * v i ^ 2))

theorem acLinearizedOp_def {N : ℕ} [NeZero N] (d : ℝ → ℝ) (Δt Δx : ℝ) (v : ZMod N → ℝ) :
    acLinearizedOp d Δt Δx v =
      1 + Δt • (Matrix.diagonal (fun i ↦ d (v i)) * ((1 / Δx ^ 2) • acLaplacian N) +
        Matrix.diagonal (fun i ↦ 1 - 3 * v i ^ 2)) := rfl

/-- Entrywise formula for `acLinearizedOp`. -/
@[simp, grind =] theorem acLinearizedOp_apply {N : ℕ} [NeZero N] (d : ℝ → ℝ) (Δt Δx : ℝ)
    (v : ZMod N → ℝ) (i j : ZMod N) :
    acLinearizedOp d Δt Δx v i j =
      (if i = j then 1 else 0) +
        Δt * (d (v i) * (acLaplacian N i j / Δx ^ 2) +
          if i = j then 1 - 3 * v i ^ 2 else 0) := by
  rw [acLinearizedOp_def, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
  ring

/-- For `3 ≤ N`, explicit four-branch stencil of `acLinearizedOp d Δt Δx v i j`. -/
theorem acLinearizedOp_apply_of_three_le {N : ℕ} [NeZero N] (hN : 3 ≤ N) (d : ℝ → ℝ)
    (Δt Δx : ℝ) (v : ZMod N → ℝ) (i j : ZMod N) :
    acLinearizedOp d Δt Δx v i j =
      if j = i - 1 then Δt * d (v i) / Δx ^ 2
      else if j = i then 1 + Δt * (1 - 3 * v i ^ 2 - 2 * d (v i) / Δx ^ 2)
      else if j = i + 1 then Δt * d (v i) / Δx ^ 2 else 0 := by
  obtain ⟨hnc1, hnc2, _⟩ := zmod_stencil_distinct hN i
  rw [acLinearizedOp_apply, acLaplacian_apply_of_three_le hN]
  by_cases hprev : j = i - 1
  · subst hprev; simp only [hnc1.symm, ite_true, ite_false]; ring
  · by_cases hcur : j = i
    · subst hcur; simp only [hprev, ite_true, ite_false]; ring
    · by_cases hnext : j = i + 1
      · subst hnext; simp only [hprev, hcur, hnc2.symm, ite_true, ite_false]; ring
      · simp only [hprev, hcur, hnext, Ne.symm hcur, ite_false]; ring

/-- Additive reaction bias `b_k = 2 * Δt * v^3` accompanying the linearization `acLinearizedOp`. -/
def acBias {N : ℕ} (Δt : ℝ) (v : ZMod N → ℝ) : ZMod N → ℝ :=
  fun i ↦ 2 * Δt * v i ^ 3

theorem acBias_def {N : ℕ} (Δt : ℝ) (v : ZMod N → ℝ) :
    acBias Δt v = fun i ↦ 2 * Δt * v i ^ 3 := rfl
@[simp, grind =] theorem acBias_apply {N : ℕ} (Δt : ℝ) (v : ZMod N → ℝ) (i : ZMod N) :
    acBias Δt v i = 2 * Δt * v i ^ 3 := rfl

/-- Fixed-diffusivity discrete Allen--Cahn RHS step with cell diffusivity vector `d0 : ZMod N → ℝ`
and central-difference Laplacian `acLaplacian N`. -/
noncomputable def acFixedDiffStep {N : ℕ} [NeZero N] (d0 : ZMod N → ℝ) (Δt Δx : ℝ)
    (w : ZMod N → ℝ) : ZMod N → ℝ :=
  fun i ↦ w i + Δt * (d0 i * (acLaplacian N *ᵥ w) i / Δx ^ 2 - w i ^ 3 + w i)

theorem acFixedDiffStep_def {N : ℕ} [NeZero N] (d0 : ZMod N → ℝ) (Δt Δx : ℝ) (w : ZMod N → ℝ) :
    acFixedDiffStep d0 Δt Δx w =
      fun i ↦ w i + Δt * (d0 i * (acLaplacian N *ᵥ w) i / Δx ^ 2 - w i ^ 3 + w i) := rfl
@[simp, grind =] theorem acFixedDiffStep_apply {N : ℕ} [NeZero N] (d0 : ZMod N → ℝ) (Δt Δx : ℝ)
    (w : ZMod N → ℝ) (i : ZMod N) :
    acFixedDiffStep d0 Δt Δx w i =
      w i + Δt * (d0 i * (acLaplacian N *ᵥ w) i / Δx ^ 2 - w i ^ 3 + w i) := rfl

/-- For constant diffusivity `c`, `acFixedDiffStep` coincides with the finite-volume Euler step
`fvEulerStep (fun _ ↦ c) Δt Δx`. -/
theorem acFixedDiffStep_const_eq_fvEulerStep {N : ℕ} [NeZero N] (c Δt Δx : ℝ) (w : ZMod N → ℝ) :
    acFixedDiffStep (fun _ ↦ c) Δt Δx w = fvEulerStep (fun _ ↦ c) Δt Δx w := by
  ext i
  rw [acFixedDiffStep_apply, acLaplacian_mulVec, fvEulerStep_apply, fvDiffusionDiv_apply,
    fvFlux_apply, fvFlux_apply, fvFaceDiff_apply, fvFaceDiff_apply, sub_add_cancel]
  ring

private lemma hasFDerivAt_acFixedDiffStep_coord {N : ℕ} [NeZero N] (d0 : ZMod N → ℝ)
    (Δt Δx : ℝ) (v : ZMod N → ℝ) (i : ZMod N) :
    HasFDerivAt (fun w : ZMod N → ℝ ↦ acFixedDiffStep d0 Δt Δx w i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod N ↦ ℝ) i +
        Δt • ((d0 i / Δx ^ 2) •
          (∑ k : ZMod N, acLaplacian N i k •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod N ↦ ℝ) k) -
          (3 * v i ^ 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod N ↦ ℝ) i +
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod N ↦ ℝ) i)) v := by
  let p : ZMod N → (ZMod N → ℝ) →L[ℝ] ℝ := fun k ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod N ↦ ℝ) k
  have hp : ∀ k : ZMod N, HasFDerivAt (fun w : ZMod N → ℝ ↦ w k) (p k) v := fun k ↦
    (p k).hasFDerivAt
  have hmulVec :
      HasFDerivAt (fun w : ZMod N → ℝ ↦ (acLaplacian N *ᵥ w) i)
        (∑ k : ZMod N, acLaplacian N i k • p k) v := by
    have hsum : (fun w : ZMod N → ℝ ↦ (acLaplacian N *ᵥ w) i) =
        fun w ↦ ∑ k : ZMod N, acLaplacian N i k * w k := rfl
    rw [hsum]
    exact HasFDerivAt.fun_sum fun k _ ↦ (hp k).const_mul (acLaplacian N i k)
  have hdiff_term :
      HasFDerivAt (fun w : ZMod N → ℝ ↦ d0 i * (acLaplacian N *ᵥ w) i / Δx ^ 2)
        ((d0 i / Δx ^ 2) • ∑ k : ZMod N, acLaplacian N i k • p k) v := by
    have hrewrite : (fun w : ZMod N → ℝ ↦ d0 i * (acLaplacian N *ᵥ w) i / Δx ^ 2) =
        fun w ↦ (d0 i / Δx ^ 2) * (acLaplacian N *ᵥ w) i := by ext w; ring
    rw [hrewrite]; exact hmulVec.const_mul (d0 i / Δx ^ 2)
  have hpow : HasFDerivAt (fun w : ZMod N → ℝ ↦ w i ^ 3) ((3 * v i ^ 2) • p i) v := by
    simpa [Nat.cast_ofNat, smul_smul, mul_comm] using (hp i).pow 3
  have hfun : (fun w : ZMod N → ℝ ↦ acFixedDiffStep d0 Δt Δx w i) =
      fun w ↦ w i + Δt * (d0 i * (acLaplacian N *ᵥ w) i / Δx ^ 2 - w i ^ 3 + w i) := rfl
  rw [hfun]
  exact (hp i).add (((hdiff_term.sub hpow).add (hp i)).const_mul Δt)

/-- Coordinate Jacobian of the fixed-diffusivity discrete step operator `acFixedDiffStep` at `v`. -/
theorem coordJacobian_acFixedDiffStep {N : ℕ} [NeZero N] (d0 : ZMod N → ℝ) (Δt Δx : ℝ)
    (v : ZMod N → ℝ) :
    AdjointSensitivity.coordJacobian (acFixedDiffStep d0 Δt Δx) v =
      1 + Δt • (Matrix.diagonal d0 * ((1 / Δx ^ 2) • acLaplacian N) +
        Matrix.diagonal (fun i ↦ 1 - 3 * v i ^ 2)) := by
  ext i j
  rw [AdjointSensitivity.coordJacobian_apply,
    (hasFDerivAt_acFixedDiffStep_coord d0 Δt Δx v i).fderiv]
  simp only [add_apply, sub_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.diagonal_mul,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp only [ite_true]; ring
  · simp only [hij, ite_false]; ring

/-- Setting the frozen diffusivity to `d0 i = d (v i)`, the coordinate Jacobian of
`acFixedDiffStep` equals `acLinearizedOp d Δt Δx v`. -/
theorem coordJacobian_acFixedDiffStep_eq_acLinearizedOp {N : ℕ} [NeZero N] (d : ℝ → ℝ)
    (Δt Δx : ℝ) (v : ZMod N → ℝ) :
    AdjointSensitivity.coordJacobian (acFixedDiffStep (fun i ↦ d (v i)) Δt Δx) v =
      acLinearizedOp d Δt Δx v :=
  coordJacobian_acFixedDiffStep (fun i ↦ d (v i)) Δt Δx v

private lemma acLinearizedOp_mulVec_apply {N : ℕ} [NeZero N] (d : ℝ → ℝ) (Δt Δx : ℝ)
    (v w : ZMod N → ℝ) (i : ZMod N) :
    (acLinearizedOp d Δt Δx v *ᵥ w) i =
      w i + Δt * (d (v i) * ((acLaplacian N *ᵥ w) i) / Δx ^ 2 + (1 - 3 * v i ^ 2) * w i) := by
  change (∑ j : ZMod N, acLinearizedOp d Δt Δx v i j * w j) = _
  simp_rw [acLinearizedOp_apply]
  have hsplit : ∀ j : ZMod N,
      ((if i = j then (1 : ℝ) else 0) +
        Δt * (d (v i) * (acLaplacian N i j / Δx ^ 2) +
          if i = j then 1 - 3 * v i ^ 2 else 0)) * w j =
        (if i = j then w j else 0) +
          (Δt * (d (v i) / Δx ^ 2)) * (acLaplacian N i j * w j) +
          (if i = j then Δt * ((1 - 3 * v i ^ 2) * w j) else 0) := fun j ↦ by
    split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs1 : (∑ j : ZMod N, if i = j then w j else 0) = w i := by simp
  have hs2 : (∑ j : ZMod N, if i = j then Δt * ((1 - 3 * v i ^ 2) * w j) else 0) =
      Δt * ((1 - 3 * v i ^ 2) * w i) := by simp
  rw [hs1, hs2]
  change w i + Δt * (d (v i) / Δx ^ 2) * (acLaplacian N *ᵥ w) i +
      Δt * ((1 - 3 * v i ^ 2) * w i) = _
  ring

/-- Exact affine representation of the discrete step at `v`:
`acFixedDiffStep (fun i ↦ d (v i)) Δt Δx v = acLinearizedOp d Δt Δx v *ᵥ v + acBias Δt v`. -/
theorem acFixedDiffStep_eq_acLinearizedOp_mulVec_add_acBias {N : ℕ} [NeZero N] (d : ℝ → ℝ)
    (Δt Δx : ℝ) (v : ZMod N → ℝ) :
    acFixedDiffStep (fun i ↦ d (v i)) Δt Δx v =
      acLinearizedOp d Δt Δx v *ᵥ v + acBias Δt v := by
  ext i; rw [acFixedDiffStep_apply, Pi.add_apply, acBias_apply, acLinearizedOp_mulVec_apply]; ring

/-- Constant-diffusivity affine step identity for `fvEulerStep`:
`fvEulerStep (fun _ ↦ c) Δt Δx v = acLinearizedOp (fun _ ↦ c) Δt Δx v *ᵥ v + acBias Δt v`. -/
theorem fvEulerStep_const_eq_acLinearizedOp_mulVec_add_acBias {N : ℕ} [NeZero N] (c Δt Δx : ℝ)
    (v : ZMod N → ℝ) :
    fvEulerStep (fun _ ↦ c) Δt Δx v = acLinearizedOp (fun _ ↦ c) Δt Δx v *ᵥ v + acBias Δt v := by
  rw [← acFixedDiffStep_const_eq_fvEulerStep]
  exact acFixedDiffStep_eq_acLinearizedOp_mulVec_add_acBias (fun _ ↦ c) Δt Δx v

/-- Exact cubic Taylor remainder of `w ↦ F̂_k(v) *ᵥ w + b_k(v)` around `v`: the diffusive and
linear terms cancel identically, leaving `-Δt * (w_i - v_i)^2 * (w_i + 2 v_i)`. -/
theorem acFixedDiffStep_sub_affine {N : ℕ} [NeZero N] (d : ℝ → ℝ) (Δt Δx : ℝ)
    (v w : ZMod N → ℝ) (i : ZMod N) :
    acFixedDiffStep (fun j ↦ d (v j)) Δt Δx w i -
        (acLinearizedOp d Δt Δx v *ᵥ w + acBias Δt v) i =
      -(Δt * (w i - v i) ^ 2 * (w i + 2 * v i)) := by
  rw [acFixedDiffStep_apply, Pi.add_apply, acBias_apply, acLinearizedOp_mulVec_apply]; ring

end LinearizedOperator

/-! ### 7. Intended-Domain Witnesses (`N=16`, `Δt=0.01`, `l=1`, `Δx=1/16`, `m=8`) -/

section Witnesses

/-- Intended-domain witness for `acDiffusivity`: strictly positive at `1`, bounded by `1 / 10`,
and vanishing at `0`. -/
theorem acDiffusivity_intended_witness :
    0 < acDiffusivity 1 ∧ acDiffusivity 1 < 1 / 10 ∧ acDiffusivity 0 = 0 :=
  ⟨acDiffusivity_pos_of_pos one_pos, (abs_lt.mp (abs_acDiffusivity_lt 1)).2, acDiffusivity_zero⟩

/-- Intended-domain non-vacuity and non-tautology witness on `l = 1`: `0`, `1`, and `-1` are
periodic Allen--Cahn solutions while `2` is not. -/
theorem isPeriodicAllenCahnSolution_intended_witness :
    IsPeriodicAllenCahnSolution 1 (fun _ _ ↦ 0) ∧ IsPeriodicAllenCahnSolution 1 (fun _ _ ↦ 1) ∧
      IsPeriodicAllenCahnSolution 1 (fun _ _ ↦ -1) ∧
      ¬ IsPeriodicAllenCahnSolution 1 (fun _ _ ↦ 2) := by
  refine ⟨isPeriodicAllenCahnSolution_zero one_pos, isPeriodicAllenCahnSolution_one one_pos,
    isPeriodicAllenCahnSolution_neg_one one_pos, ?_⟩
  rw [isPeriodicAllenCahnSolution_const_iff one_pos]; norm_num

/-- Intended-domain witness for the initial stripe pattern (`l = 1`, `mStripes = 8`, `A = 0.18`,
`k = 3`): disproves the printed formula everywhere, exhibits the node defect at `x = 0`, and
verifies alternating `{0, 1}` values, `1`-periodicity, and `[0, 1]` clipping of the repaired
template. -/
theorem stripe_erratum_intended_witness (phi : ℝ) :
    (∀ x, paperStripeTemplate 1 8 x = 1 / 2 ∧ paperStripeTemplate 1 8 x ∉ ({0, 1} : Set ℝ)) ∧
      intendedSineStripe 1 8 0 = 1 / 2 ∧
      intendedSineStripe 1 8 0 ∉ ({0, 1} : Set ℝ) ∧
      repairedStripeTemplate 1 8 (1 / 32) = 1 ∧
      repairedStripeTemplate 1 8 (3 / 32) = 0 ∧
      (∀ x, repairedStripeTemplate 1 8 (x + 1) = repairedStripeTemplate 1 8 x) ∧
      (∀ x, repairedStripeTemplate 1 8 x ∈ ({0, 1} : Set ℝ)) ∧
      (∀ x, acInitialClipped (repairedStripeTemplate 1 8) 1 (9 / 50) 3 phi x ∈ Set.Icc 0 1) ∧
      (∀ x, acInitialClipped (repairedStripeTemplate 1 8) 1 (9 / 50) 3 phi (x + 1) =
        acInitialClipped (repairedStripeTemplate 1 8) 1 (9 / 50) 3 phi x) := by
  refine ⟨fun x ↦ ⟨paperStripeTemplate_eq_half 1 8 x, paperStripeTemplate_not_mem_zero_one 1 8 x⟩,
    intendedSineStripe_zero 1 8, intendedSineStripe_zero_not_mem_zero_one 1 8, ?_, ?_,
    repairedStripeTemplate_periodic one_ne_zero 8, repairedStripeTemplate_mem_zero_one 1 8,
    fun x ↦ acInitialClipped_mem_Icc _ 1 (9 / 50) 3 phi x,
    fun x ↦ acInitialClipped_periodic one_ne_zero (repairedStripeTemplate_periodic one_ne_zero 8)
      (9 / 50) 3 phi x⟩
  · have harg : 2 * Real.pi * ((8 : ℕ) : ℝ) * (1 / 32 : ℝ) / 1 = Real.pi / 2 := by ring
    rw [repairedStripeTemplate_apply, harg, Real.sin_pi_div_two]; simp
  · have harg : 2 * Real.pi * ((8 : ℕ) : ℝ) * (3 / 32 : ℝ) / 1 = Real.pi / 2 + Real.pi := by ring
    rw [repairedStripeTemplate_apply, harg, Real.sin_add_pi, Real.sin_pi_div_two]; simp

/-- Intended-domain witness for the conservative finite-volume explicit Euler scheme on `ZMod 16`
with `Δt = 0.01`, `l = 1`, and `Δx = 1 / 16`. -/
theorem fvEulerStep_intended_witness :
    let Δt : ℝ := 1 / 100
    let Δx : ℝ := 1 / 16
    let v0 : ZMod 16 → ℝ := fun i ↦
      acInitialClipped (repairedStripeTemplate 1 8) 1 (9 / 50) 3 0 (((i.val : ℝ) + 1 / 2) / 16)
    let vBump : ZMod 16 → ℝ := fun i ↦ if i = 0 then 1 else 0
    (∀ i : ZMod 16, v0 i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ i : ZMod 16, fvDiffusionDiv acDiffusivity Δx v0 i = 0) ∧
      fvEulerStep acDiffusivity Δt Δx (fun _ : ZMod 16 ↦ 1) = (fun _ : ZMod 16 ↦ 1) ∧
      fvEulerStep acDiffusivity Δt Δx vBump 0 < 1 := by
  intro Δt Δx v0 vBump
  refine ⟨fun i ↦ acInitialClipped_mem_Icc _ 1 (9 / 50) 3 0 _,
    sum_fvDiffusionDiv acDiffusivity Δx v0,
    fvEulerStep_const_eq_self_of_mem 16 acDiffusivity Δt Δx (Or.inr (Or.inl rfl)), ?_⟩
  have h01 : (1 : ZMod 16) ≠ 0 := by decide
  have h0m1 : (-1 : ZMod 16) ≠ 0 := by decide
  have hm1p1 : (-1 : ZMod 16) + 1 = 0 := by ring
  have hdiff0 : fvFaceDiff acDiffusivity vBump 0 = acDiffusivity 1 / 2 := by
    simp [fvFaceDiff_apply, vBump, h01]
  have hdiffm1 : fvFaceDiff acDiffusivity vBump (-1) = acDiffusivity 1 / 2 := by
    simp [fvFaceDiff_apply, vBump, h0m1, hm1p1]
  have hstep : fvEulerStep acDiffusivity Δt Δx vBump 0 =
      1 - (256 / 100 : ℝ) * acDiffusivity 1 := by
    rw [fvEulerStep_eq_expanded]
    simp only [vBump, ite_true, zero_add, zero_sub, h01, h0m1, ite_false]
    rw [hdiff0, hdiffm1]; norm_num [Δt, Δx]; ring
  rw [hstep]
  have hpos : 0 < (256 / 100 : ℝ) * acDiffusivity 1 :=
    mul_pos (by norm_num) (acDiffusivity_pos_of_pos one_pos)
  linarith

/-- Intended-domain witness for the whitened innovation loss on `ZMod 16` over `n_t = 30` steps
with noise covariance `S_t = (0.01)^2 I` and `H = I`. -/
theorem whitenedInnovLoss_intended_witness :
    let S : Fin 30 → Matrix (ZMod 16) (ZMod 16) ℝ := fun _ ↦ (1 / 100 : ℝ) ^ 2 • 1
    let H : Matrix (ZMod 16) (ZMod 16) ℝ := 1
    let z : Fin 30 → ZMod 16 → ℝ := fun _ i ↦ if i = 0 then 1 else 0
    (∀ t : Fin 30, (S t).PosDef) ∧
      (∀ x : Fin 30 → ZMod 16 → ℝ,
        whitenedInnovLoss 30 S H z x = 0 ↔ ∀ t : Fin 30, x t = z t) ∧
      whitenedInnovLoss 30 S H z 0 = 10000 := by
  intro S H z
  have hS : ∀ t : Fin 30, (S t).PosDef := fun _ ↦ Matrix.PosDef.one.smul (by norm_num)
  refine ⟨hS, fun x ↦ ?_, ?_⟩
  · simpa [H, Matrix.one_mulVec] using whitenedInnovLoss_eq_zero_iff hS H z x
  · have hinv : ((1 / 100 : ℝ) ^ 2 • (1 : Matrix (ZMod 16) (ZMod 16) ℝ))⁻¹ =
        (10000 : ℝ) • 1 := by
      have hmul : ((1 / 100 : ℝ) ^ 2 • (1 : Matrix (ZMod 16) (ZMod 16) ℝ)) * ((10000 : ℝ) • 1) =
          1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
      exact Matrix.inv_eq_right_inv hmul
    have hterm : ∀ t : Fin 30, whitenedInnovSq (S t) (z t) = 10000 := fun t ↦ by
      rw [whitenedInnovSq_eq_dotProduct_inv (hS t)]
      change z t ⬝ᵥ (((1 / 100 : ℝ) ^ 2 • (1 : Matrix (ZMod 16) (ZMod 16) ℝ))⁻¹ *ᵥ z t) = 10000
      rw [hinv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have hdot : z t ⬝ᵥ z t = 1 := by simp [dotProduct, z]
      rw [hdot, mul_one]
    simp [whitenedInnovLoss_def, hterm]

/-- Intended-domain witness for `acLaplacian` and `acLinearizedOp` on `ZMod 16` (`Δt = 0.01`,
`Δx = 1 / 16`): verifies the periodic stencil, Jacobian identification, affine step identity, and
strict positivity of the off-diagonal coupling at `v ≡ 1`. -/
theorem acLinearizedOp_intended_witness (v : ZMod 16 → ℝ) :
    let Δt : ℝ := 1 / 100
    let Δx : ℝ := 1 / 16
    (acLaplacian 16 0 15 = 1 ∧ acLaplacian 16 0 0 = -2 ∧
        acLaplacian 16 0 1 = 1 ∧ acLaplacian 16 0 2 = 0) ∧
      AdjointSensitivity.coordJacobian
        (acFixedDiffStep (fun i ↦ acDiffusivity (v i)) Δt Δx) v =
          acLinearizedOp acDiffusivity Δt Δx v ∧
      acFixedDiffStep (fun i ↦ acDiffusivity (v i)) Δt Δx v =
        acLinearizedOp acDiffusivity Δt Δx v *ᵥ v + acBias Δt v ∧
      acLinearizedOp acDiffusivity Δt Δx (fun _ : ZMod 16 ↦ 1) 0 1 =
        (256 / 100 : ℝ) * acDiffusivity 1 ∧
      0 < acLinearizedOp acDiffusivity Δt Δx (fun _ : ZMod 16 ↦ 1) 0 1 := by
  intro Δt Δx
  have h01 : (0 : ZMod 16) ≠ 1 := by decide
  have hlap : acLaplacian 16 0 15 = 1 ∧ acLaplacian 16 0 0 = -2 ∧
      acLaplacian 16 0 1 = 1 ∧ acLaplacian 16 0 2 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [acLaplacian_apply_of_three_le (N := 16) (by norm_num), ite_eq_left (by decide)]
    · rw [acLaplacian_apply_of_three_le (N := 16) (by norm_num),
        ite_eq_right (by decide), ite_eq_left rfl]
    · rw [acLaplacian_apply_of_three_le (N := 16) (by norm_num),
        ite_eq_right (by decide), ite_eq_right h01.symm, ite_eq_left (by decide)]
    · rw [acLaplacian_apply_of_three_le (N := 16) (by norm_num),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
  have hoff : acLinearizedOp acDiffusivity Δt Δx (fun _ : ZMod 16 ↦ 1) 0 1 =
      (256 / 100 : ℝ) * acDiffusivity 1 := by
    rw [acLinearizedOp_apply, ite_eq_right h01, ite_eq_right h01, hlap.2.2.1]
    norm_num [Δt, Δx]; ring
  refine ⟨hlap, coordJacobian_acFixedDiffStep_eq_acLinearizedOp acDiffusivity Δt Δx v,
    acFixedDiffStep_eq_acLinearizedOp_mulVec_add_acBias acDiffusivity Δt Δx v, hoff, ?_⟩
  rw [hoff]; exact mul_pos (by norm_num) (acDiffusivity_pos_of_pos one_pos)

end Witnesses

end Papers.arxiv_2509_07474

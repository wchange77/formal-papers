module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łoś, Tomasz Służalec, Paweł Maczuga,
   Askold Vilkha, Carlos Uriarte, Maciej Paszyński, "Collocation-based Robust Variational
   Physics-Informed Neural Networks (CRVPINN)", arXiv:2401.02300 (v1),
   https://arxiv.org/abs/2401.02300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# Analytical Model PDE Solutions and Boundary Shifts (Section 3)

This module formalizes the exact analytical PDE verifications and boundary-shift constructions
from Sections 3.1–3.5 of `arXiv:2401.02300v1`:
- Section 3.1 (`sec:PINN2D1`): 2D Poisson/Laplace problem with `sin(2π x₁) sin(2π x₂)` solution;
- Section 3.2 (`sec:PINN2D2`): 2D Poisson/Laplace problem with exponential-trigonometric
  manufactured solution `-exp(π(x₁ - 2 x₂)) sin(2π x₁) sin(π x₂)`;
- Section 3.3 (`sec:PINN2D3`): Eriksson–Johnson 2D advection–diffusion exact solution and boundary
  homogenization via `u_shift(x₁, x₂) = (1 - x₁) sin(π x₂)`;
- Section 3.4: variable-diffusion Poisson identity `∇ · (ε(x₂) ∇u) = f₄` for
  `u(x₁, x₂) = sin(π x₁) sin(π x₂)`, plus an explicit counterexample refuting the `sin(2π x₁)`
  typo in eq. (44);
- Section 3.5: 2D Poisson problem with a steep hyperbolic-tangent jump along `x₂ = 1/2`.
-/

namespace Papers.arxiv_2401_02300

public section

/-- Partial derivative with respect to the first coordinate `x₁`. -/
noncomputable def partialX (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ f (t, x.2)) x.1

/-- Partial derivative with respect to the second coordinate `x₂`. -/
noncomputable def partialY (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ f (x.1, s)) x.2

/-- Two-dimensional continuum Laplacian `Δ f = ∂²f/∂x₁² + ∂²f/∂x₂²`. -/
noncomputable def laplacian2D (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  partialX (partialX f) x + partialY (partialY f) x

lemma partialX_def (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    partialX f x = deriv (fun t : ℝ ↦ f (t, x.2)) x.1 := by rfl

lemma partialY_def (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    partialY f x = deriv (fun s : ℝ ↦ f (x.1, s)) x.2 := by rfl

lemma laplacian2D_def (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    laplacian2D f x = partialX (partialX f) x + partialY (partialY f) x := by rfl

private lemma hasDerivAt_sin_mul_const (a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (a * t)) (a * Real.cos (a * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a * t) a x :=
    ((hasDerivAt_id x).const_mul a).congr_deriv (by simp)
  exact ((Real.hasDerivAt_sin (a * x)).comp x h1).congr_deriv (by ring)

private lemma hasDerivAt_cos_mul_const (a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (a * t)) (-a * Real.sin (a * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a * t) a x :=
    ((hasDerivAt_id x).const_mul a).congr_deriv (by simp)
  exact ((Real.hasDerivAt_cos (a * x)).comp x h1).congr_deriv (by ring)

private lemma hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hcosh_ne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hdiv : HasDerivAt (fun t : ℝ ↦ Real.sinh t / Real.cosh t)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hcosh_ne
  have hid : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq x]
  have hfun : Real.tanh = fun t : ℝ ↦ Real.sinh t / Real.cosh t := by
    ext t
    exact Real.tanh_eq_sinh_div_cosh t
  rw [hfun]
  exact hdiv.congr_deriv (by rw [hid])

private lemma hasDerivAt_inv_cosh_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 / Real.cosh t ^ 2)
      (-2 * Real.tanh x / Real.cosh x ^ 2) x := by
  have hcosh_ne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hsq_ne : Real.cosh x ^ 2 ≠ 0 := pow_ne_zero 2 hcosh_ne
  have hpow : HasDerivAt (fun t : ℝ ↦ Real.cosh t ^ 2)
      (2 * Real.cosh x ^ 1 * Real.sinh x) x :=
    (Real.hasDerivAt_cosh x).pow 2
  have hdiv := (hpow.inv hsq_ne).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ one_div (Real.cosh t ^ 2))
  refine hdiv.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hcosh_ne]

/-! ### Section 3.1: Laplace problem with `sin-sin` manufactured solution -/

/-- Exact solution `u₁(x₁, x₂) = sin(2π x₁) sin(2π x₂)` (eq. (35)). -/
noncomputable def uEx1 (x : ℝ × ℝ) : ℝ :=
  Real.sin (2 * Real.pi * x.1) * Real.sin (2 * Real.pi * x.2)

/-- Right-hand side `f₁(x₁, x₂) = 8π² sin(2π x₁) sin(2π x₂)` (eq. (36)). -/
noncomputable def fEx1 (x : ℝ × ℝ) : ℝ :=
  8 * Real.pi ^ 2 * Real.sin (2 * Real.pi * x.1) * Real.sin (2 * Real.pi * x.2)

theorem uEx1_def (x : ℝ × ℝ) :
    uEx1 x = Real.sin (2 * Real.pi * x.1) * Real.sin (2 * Real.pi * x.2) := by rfl

theorem fEx1_def (x : ℝ × ℝ) :
    fEx1 x = 8 * Real.pi ^ 2 * Real.sin (2 * Real.pi * x.1) * Real.sin (2 * Real.pi * x.2) := by rfl

/-- Homogeneous Dirichlet boundary values of `uEx1` on `∂([0, 1]^2)`. -/
theorem uEx1_eq_zero_boundary {x : ℝ × ℝ}
    (hx : x.1 = 0 ∨ x.1 = 1 ∨ x.2 = 0 ∨ x.2 = 1) : uEx1 x = 0 := by
  rcases hx with h | h | h | h <;> simp [uEx1, h, Real.sin_two_pi]

private lemma partialX_uEx1 (x : ℝ × ℝ) :
    partialX uEx1 x =
      2 * Real.pi * Real.cos (2 * Real.pi * x.1) * Real.sin (2 * Real.pi * x.2) := by
  rw [partialX_def]
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * t) * Real.sin (2 * Real.pi * x.2))
      (2 * Real.pi * Real.cos (2 * Real.pi * x.1) * Real.sin (2 * Real.pi * x.2)) x.1 :=
    (hasDerivAt_sin_mul_const (2 * Real.pi) x.1).mul_const (Real.sin (2 * Real.pi * x.2))
  exact hd.deriv

private lemma partialY_uEx1 (x : ℝ × ℝ) :
    partialY uEx1 x =
      2 * Real.pi * Real.sin (2 * Real.pi * x.1) * Real.cos (2 * Real.pi * x.2) := by
  rw [partialY_def]
  have hd : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * x.1) * Real.sin (2 * Real.pi * s))
      (Real.sin (2 * Real.pi * x.1) * (2 * Real.pi * Real.cos (2 * Real.pi * x.2))) x.2 :=
    (hasDerivAt_sin_mul_const (2 * Real.pi) x.2).const_mul (Real.sin (2 * Real.pi * x.1))
  rw [show (fun s : ℝ ↦ uEx1 (x.1, s)) =
    fun s : ℝ ↦ Real.sin (2 * Real.pi * x.1) * Real.sin (2 * Real.pi * s) from rfl]
  rw [hd.deriv]
  ring

/-- Exact PDE verification `-Δ u₁ = f₁` for Section 3.1 (eqs. (34)–(36)). -/
theorem neg_laplacian2D_uEx1 (x : ℝ × ℝ) : -laplacian2D uEx1 x = fEx1 x := by
  have hxx : partialX (partialX uEx1) x =
      -(4 * Real.pi ^ 2 * Real.sin (2 * Real.pi * x.1) * Real.sin (2 * Real.pi * x.2)) := by
    rw [partialX_def]
    have hfun : (fun t : ℝ ↦ partialX uEx1 (t, x.2)) =
        (fun t : ℝ ↦ 2 * Real.pi * Real.cos (2 * Real.pi * t) *
          Real.sin (2 * Real.pi * x.2)) := by
      ext t
      exact partialX_uEx1 (t, x.2)
    rw [hfun]
    have hd : HasDerivAt
        (fun t : ℝ ↦ 2 * Real.pi * Real.cos (2 * Real.pi * t) * Real.sin (2 * Real.pi * x.2))
        ((2 * Real.pi * (-(2 * Real.pi) * Real.sin (2 * Real.pi * x.1))) *
          Real.sin (2 * Real.pi * x.2)) x.1 :=
      ((hasDerivAt_cos_mul_const (2 * Real.pi) x.1).const_mul (2 * Real.pi)).mul_const
        (Real.sin (2 * Real.pi * x.2))
    rw [hd.deriv]
    ring
  have hyy : partialY (partialY uEx1) x =
      -(4 * Real.pi ^ 2 * Real.sin (2 * Real.pi * x.1) * Real.sin (2 * Real.pi * x.2)) := by
    rw [partialY_def]
    have hfun : (fun s : ℝ ↦ partialY uEx1 (x.1, s)) =
        (fun s : ℝ ↦ (2 * Real.pi * Real.sin (2 * Real.pi * x.1)) *
          Real.cos (2 * Real.pi * s)) := by
      ext s
      rw [partialY_uEx1 (x.1, s)]
    rw [hfun]
    have hd : HasDerivAt
        (fun s : ℝ ↦ (2 * Real.pi * Real.sin (2 * Real.pi * x.1)) * Real.cos (2 * Real.pi * s))
        ((2 * Real.pi * Real.sin (2 * Real.pi * x.1)) *
          (-(2 * Real.pi) * Real.sin (2 * Real.pi * x.2))) x.2 :=
      (hasDerivAt_cos_mul_const (2 * Real.pi) x.2).const_mul
        (2 * Real.pi * Real.sin (2 * Real.pi * x.1))
    rw [hd.deriv]
    ring
  rw [laplacian2D_def, hxx, hyy]
  unfold fEx1
  ring

/-! ### Section 3.2: Laplace problem with `exp-sin` manufactured solution -/

/-- Exact solution `u₂(x₁, x₂) = -exp(π(x₁ - 2 x₂)) sin(2π x₁) sin(π x₂)` (eq. (39)). -/
noncomputable def uEx2 (x : ℝ × ℝ) : ℝ :=
  -Real.exp (Real.pi * (x.1 - 2 * x.2)) * Real.sin (2 * Real.pi * x.1) *
    Real.sin (Real.pi * x.2)

/-- Right-hand side `f₂ = -Δ u₂` from Section 3.2 (eq. (40)). -/
noncomputable def fEx2 (x : ℝ × ℝ) : ℝ :=
  Real.pi ^ 2 * Real.exp (Real.pi * (x.1 - 2 * x.2)) * Real.sin (Real.pi * x.2) *
      (4 * Real.cos (2 * Real.pi * x.1) - 3 * Real.sin (2 * Real.pi * x.1)) -
    Real.pi ^ 2 * Real.exp (Real.pi * (x.1 - 2 * x.2)) * Real.sin (2 * Real.pi * x.1) *
      (4 * Real.cos (Real.pi * x.2) - 3 * Real.sin (Real.pi * x.2))

theorem uEx2_def (x : ℝ × ℝ) :
    uEx2 x = -Real.exp (Real.pi * (x.1 - 2 * x.2)) * Real.sin (2 * Real.pi * x.1) *
      Real.sin (Real.pi * x.2) := by rfl

theorem fEx2_def (x : ℝ × ℝ) :
    fEx2 x =
      Real.pi ^ 2 * Real.exp (Real.pi * (x.1 - 2 * x.2)) * Real.sin (Real.pi * x.2) *
          (4 * Real.cos (2 * Real.pi * x.1) - 3 * Real.sin (2 * Real.pi * x.1)) -
        Real.pi ^ 2 * Real.exp (Real.pi * (x.1 - 2 * x.2)) * Real.sin (2 * Real.pi * x.1) *
          (4 * Real.cos (Real.pi * x.2) - 3 * Real.sin (Real.pi * x.2)) := by rfl

/-- Homogeneous Dirichlet boundary values of `uEx2` on `∂([0, 1]^2)`. -/
theorem uEx2_eq_zero_boundary {x : ℝ × ℝ}
    (hx : x.1 = 0 ∨ x.1 = 1 ∨ x.2 = 0 ∨ x.2 = 1) : uEx2 x = 0 := by
  rcases hx with h | h | h | h <;> simp [uEx2, h, Real.sin_two_pi, Real.sin_pi]

private lemma hasDerivAt_exp_x (x : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (Real.pi * (t - 2 * x.2)))
      (Real.pi * Real.exp (Real.pi * (x.1 - 2 * x.2))) x.1 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * (t - 2 * x.2)) Real.pi x.1 := by
    refine (((hasDerivAt_id x.1).sub_const _).const_mul Real.pi).congr_deriv ?_
    simp
  have hexp : HasDerivAt Real.exp (Real.exp (Real.pi * (x.1 - 2 * x.2)))
      (Real.pi * (x.1 - 2 * x.2)) := Real.hasDerivAt_exp _
  refine (hexp.comp x.1 hlin).congr_deriv ?_
  ring

private lemma hasDerivAt_exp_y (x : ℝ × ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (Real.pi * (x.1 - 2 * s)))
      (-2 * Real.pi * Real.exp (Real.pi * (x.1 - 2 * x.2))) x.2 := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * (x.1 - 2 * s)) (-2 * Real.pi) x.2 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ x.1 - 2 * s) (-2) x.2 := by
      refine (((hasDerivAt_id x.2).const_mul 2).const_sub x.1).congr_deriv ?_
      simp
    refine (h1.const_mul Real.pi).congr_deriv ?_
    ring
  have hexp : HasDerivAt Real.exp (Real.exp (Real.pi * (x.1 - 2 * x.2)))
      (Real.pi * (x.1 - 2 * x.2)) := Real.hasDerivAt_exp _
  refine (hexp.comp x.2 hlin).congr_deriv ?_
  ring

private lemma partialX_uEx2 (x : ℝ × ℝ) :
    partialX uEx2 x =
      -Real.pi * Real.exp (Real.pi * (x.1 - 2 * x.2)) * Real.sin (Real.pi * x.2) *
        (Real.sin (2 * Real.pi * x.1) + 2 * Real.cos (2 * Real.pi * x.1)) := by
  rw [partialX_def]
  have hprod :=
    ((hasDerivAt_exp_x x).mul (hasDerivAt_sin_mul_const (2 * Real.pi) x.1)).const_mul
      (-Real.sin (Real.pi * x.2))
  have hfun : (fun t : ℝ ↦ uEx2 (t, x.2)) =
      (fun t : ℝ ↦ (-Real.sin (Real.pi * x.2)) *
        (Real.exp (Real.pi * (t - 2 * x.2)) * Real.sin (2 * Real.pi * t))) := by
    ext t
    simp only [uEx2]
    ring
  rw [hfun]
  refine Eq.trans hprod.deriv ?_
  ring

private lemma partialY_uEx2 (x : ℝ × ℝ) :
    partialY uEx2 x =
      -Real.pi * Real.exp (Real.pi * (x.1 - 2 * x.2)) * Real.sin (2 * Real.pi * x.1) *
        (-2 * Real.sin (Real.pi * x.2) + Real.cos (Real.pi * x.2)) := by
  rw [partialY_def]
  have hprod :=
    ((hasDerivAt_exp_y x).mul (hasDerivAt_sin_mul_const Real.pi x.2)).const_mul
      (-Real.sin (2 * Real.pi * x.1))
  have hfun : (fun s : ℝ ↦ uEx2 (x.1, s)) =
      (fun s : ℝ ↦ (-Real.sin (2 * Real.pi * x.1)) *
        (Real.exp (Real.pi * (x.1 - 2 * s)) * Real.sin (Real.pi * s))) := by
    ext s
    simp only [uEx2]
    ring
  rw [hfun]
  refine Eq.trans hprod.deriv ?_
  ring

/-- Exact PDE verification `-Δ u₂ = f₂` for Section 3.2 (eqs. (38)–(40)). -/
theorem neg_laplacian2D_uEx2 (x : ℝ × ℝ) : -laplacian2D uEx2 x = fEx2 x := by
  have hxx : partialX (partialX uEx2) x =
      -Real.pi ^ 2 * Real.exp (Real.pi * (x.1 - 2 * x.2)) * Real.sin (Real.pi * x.2) *
        (4 * Real.cos (2 * Real.pi * x.1) - 3 * Real.sin (2 * Real.pi * x.1)) := by
    rw [partialX_def]
    have hfun : (fun t : ℝ ↦ partialX uEx2 (t, x.2)) =
        (fun t : ℝ ↦ (-Real.pi * Real.sin (Real.pi * x.2)) *
          (Real.exp (Real.pi * (t - 2 * x.2)) *
            (Real.sin (2 * Real.pi * t) + 2 * Real.cos (2 * Real.pi * t)))) := by
      ext t
      rw [partialX_uEx2 (t, x.2)]
      ring
    rw [hfun]
    have htrig := (hasDerivAt_sin_mul_const (2 * Real.pi) x.1).add
      ((hasDerivAt_cos_mul_const (2 * Real.pi) x.1).const_mul 2)
    have hprod := ((hasDerivAt_exp_x x).mul htrig).const_mul
      (-Real.pi * Real.sin (Real.pi * x.2))
    refine Eq.trans hprod.deriv ?_
    dsimp only [Pi.add_apply]
    ring
  have hyy : partialY (partialY uEx2) x =
      Real.pi ^ 2 * Real.exp (Real.pi * (x.1 - 2 * x.2)) * Real.sin (2 * Real.pi * x.1) *
        (4 * Real.cos (Real.pi * x.2) - 3 * Real.sin (Real.pi * x.2)) := by
    rw [partialY_def]
    have hfun : (fun s : ℝ ↦ partialY uEx2 (x.1, s)) =
        (fun s : ℝ ↦ (-Real.pi * Real.sin (2 * Real.pi * x.1)) *
          (Real.exp (Real.pi * (x.1 - 2 * s)) *
            (-2 * Real.sin (Real.pi * s) + Real.cos (Real.pi * s)))) := by
      ext s
      rw [partialY_uEx2 (x.1, s)]
      ring
    rw [hfun]
    have htrig := ((hasDerivAt_sin_mul_const Real.pi x.2).const_mul (-2)).add
      (hasDerivAt_cos_mul_const Real.pi x.2)
    have hprod := ((hasDerivAt_exp_y x).mul htrig).const_mul
      (-Real.pi * Real.sin (2 * Real.pi * x.1))
    refine Eq.trans hprod.deriv ?_
    dsimp only [Pi.add_apply]
    ring
  rw [laplacian2D_def, hxx, hyy]
  unfold fEx2
  ring

/-! ### Section 3.3: Eriksson–Johnson Advection–Diffusion Problem -/

/-- Positive characteristic root `r₁ = (1 + √(1 + 4ε²π²)) / (2ε)` (eq. (44)). -/
noncomputable def ejR1 (ε : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 4 * ε ^ 2 * Real.pi ^ 2)) / (2 * ε)

/-- Negative characteristic root `r₂ = (1 - √(1 + 4ε²π²)) / (2ε)` (eq. (44)). -/
noncomputable def ejR2 (ε : ℝ) : ℝ :=
  (1 - Real.sqrt (1 + 4 * ε ^ 2 * Real.pi ^ 2)) / (2 * ε)

lemma ejR1_charPoly {ε : ℝ} (hε : 0 < ε) :
    ε * ejR1 ε ^ 2 - ejR1 ε - ε * Real.pi ^ 2 = 0 := by
  set s := Real.sqrt (1 + 4 * ε ^ 2 * Real.pi ^ 2)
  have hsq : s ^ 2 = 1 + 4 * ε ^ 2 * Real.pi ^ 2 := Real.sq_sqrt (by positivity)
  change ε * ((1 + s) / (2 * ε)) ^ 2 - (1 + s) / (2 * ε) - ε * Real.pi ^ 2 = 0
  field_simp [hε.ne']
  nlinarith [hsq]

lemma ejR2_charPoly {ε : ℝ} (hε : 0 < ε) :
    ε * ejR2 ε ^ 2 - ejR2 ε - ε * Real.pi ^ 2 = 0 := by
  set s := Real.sqrt (1 + 4 * ε ^ 2 * Real.pi ^ 2)
  have hsq : s ^ 2 = 1 + 4 * ε ^ 2 * Real.pi ^ 2 := Real.sq_sqrt (by positivity)
  change ε * ((1 - s) / (2 * ε)) ^ 2 - (1 - s) / (2 * ε) - ε * Real.pi ^ 2 = 0
  field_simp [hε.ne']
  nlinarith [hsq]

lemma ejR2_lt_ejR1 {ε : ℝ} (hε : 0 < ε) : ejR2 ε < ejR1 ε := by
  rw [ejR2, ejR1]
  have hsqrt : 0 < Real.sqrt (1 + 4 * ε ^ 2 * Real.pi ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

lemma ejDenom_ne_zero {ε : ℝ} (hε : 0 < ε) :
    Real.exp (-ejR1 ε) - Real.exp (-ejR2 ε) ≠ 0 := by
  have hlt : -ejR1 ε < -ejR2 ε := neg_lt_neg (ejR2_lt_ejR1 hε)
  exact sub_ne_zero.mpr (Real.exp_lt_exp.mpr hlt).ne

/-- Exact Eriksson–Johnson analytical solution (eq. (44)). -/
noncomputable def uEx3 (ε : ℝ) (x : ℝ × ℝ) : ℝ :=
  ((Real.exp (ejR1 ε * (x.1 - 1)) - Real.exp (ejR2 ε * (x.1 - 1))) /
    (Real.exp (-ejR1 ε) - Real.exp (-ejR2 ε))) * Real.sin (Real.pi * x.2)

/-- Boundary shift function `u_shift(x₁, x₂) = (1 - x₁) sin(π x₂)` (eq. (41)). -/
noncomputable def uShift3 (x : ℝ × ℝ) : ℝ :=
  (1 - x.1) * Real.sin (Real.pi * x.2)

theorem ejR1_def (ε : ℝ) :
    ejR1 ε = (1 + Real.sqrt (1 + 4 * ε ^ 2 * Real.pi ^ 2)) / (2 * ε) := by rfl

theorem ejR2_def (ε : ℝ) :
    ejR2 ε = (1 - Real.sqrt (1 + 4 * ε ^ 2 * Real.pi ^ 2)) / (2 * ε) := by rfl

theorem uEx3_def (ε : ℝ) (x : ℝ × ℝ) :
    uEx3 ε x = ((Real.exp (ejR1 ε * (x.1 - 1)) - Real.exp (ejR2 ε * (x.1 - 1))) /
      (Real.exp (-ejR1 ε) - Real.exp (-ejR2 ε))) * Real.sin (Real.pi * x.2) := by rfl

theorem uShift3_def (x : ℝ × ℝ) :
    uShift3 x = (1 - x.1) * Real.sin (Real.pi * x.2) := by rfl

/-- Prescribed Eriksson–Johnson Dirichlet boundary data `g` (eq. (40)). -/
theorem uEx3_boundary {ε : ℝ} (hε : 0 < ε) (x₁ x₂ : ℝ) :
    uEx3 ε (0, x₂) = Real.sin (Real.pi * x₂) ∧
    uEx3 ε (1, x₂) = 0 ∧
    uEx3 ε (x₁, 0) = 0 ∧
    uEx3 ε (x₁, 1) = 0 := by
  have hd : Real.exp (-ejR1 ε) - Real.exp (-ejR2 ε) ≠ 0 := ejDenom_ne_zero hε
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [uEx3, div_self hd]
  · simp [uEx3]
  · simp [uEx3]
  · simp [uEx3, Real.sin_pi]

/-- Boundary values of the shift `uShift3` agree with `uEx3` on `∂([0, 1]^2)`. -/
theorem uShift3_boundary (x₁ x₂ : ℝ) :
    uShift3 (0, x₂) = Real.sin (Real.pi * x₂) ∧
    uShift3 (1, x₂) = 0 ∧
    uShift3 (x₁, 0) = 0 ∧
    uShift3 (x₁, 1) = 0 := by
  refine ⟨by simp [uShift3], by simp [uShift3], by simp [uShift3], by simp [uShift3, Real.sin_pi]⟩

/-- Exact PDE verification `∂u₃/∂x₁ - ε Δ u₃ = 0` everywhere on `ℝ × ℝ`. -/
theorem advectionDiffusion_uEx3 {ε : ℝ} (hε : 0 < ε) (x : ℝ × ℝ) :
    partialX (uEx3 ε) x - ε * laplacian2D (uEx3 ε) x = 0 := by
  set D := Real.exp (-ejR1 ε) - Real.exp (-ejR2 ε)
  have hasExp (r t : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (r * (s - 1)))
      (r * Real.exp (r * (t - 1))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ r * (s - 1)) r t := by
      refine (((hasDerivAt_id t).sub_const 1).const_mul r).congr_deriv ?_
      simp
    have hexp : HasDerivAt Real.exp (Real.exp (r * (t - 1))) (r * (t - 1)) :=
      Real.hasDerivAt_exp _
    refine (hexp.comp t hlin).congr_deriv ?_
    ring
  have hx1 : ∀ t : ℝ, partialX (uEx3 ε) (t, x.2) =
      ((ejR1 ε * Real.exp (ejR1 ε * (t - 1)) - ejR2 ε * Real.exp (ejR2 ε * (t - 1))) / D) *
        Real.sin (Real.pi * x.2) := by
    intro t
    rw [partialX_def]
    have hd := (((hasExp (ejR1 ε) t).sub (hasExp (ejR2 ε) t)).div_const D).mul_const
      (Real.sin (Real.pi * x.2))
    exact hd.deriv
  have hxx : partialX (partialX (uEx3 ε)) x =
      ((ejR1 ε ^ 2 * Real.exp (ejR1 ε * (x.1 - 1)) -
        ejR2 ε ^ 2 * Real.exp (ejR2 ε * (x.1 - 1))) / D) * Real.sin (Real.pi * x.2) := by
    rw [partialX_def]
    have hfun : (fun t : ℝ ↦ partialX (uEx3 ε) (t, x.2)) = fun t : ℝ ↦
        ((ejR1 ε * Real.exp (ejR1 ε * (t - 1)) - ejR2 ε * Real.exp (ejR2 ε * (t - 1))) / D) *
          Real.sin (Real.pi * x.2) := funext hx1
    rw [hfun]
    have hd := ((((hasExp (ejR1 ε) x.1).const_mul (ejR1 ε)).sub
      ((hasExp (ejR2 ε) x.1).const_mul (ejR2 ε))).div_const D).mul_const
        (Real.sin (Real.pi * x.2))
    refine Eq.trans hd.deriv ?_
    ring
  have hy1 : ∀ s : ℝ, partialY (uEx3 ε) (x.1, s) =
      ((Real.exp (ejR1 ε * (x.1 - 1)) - Real.exp (ejR2 ε * (x.1 - 1))) / D) *
        (Real.pi * Real.cos (Real.pi * s)) := by
    intro s
    rw [partialY_def]
    have hd := (hasDerivAt_sin_mul_const Real.pi s).const_mul
      ((Real.exp (ejR1 ε * (x.1 - 1)) - Real.exp (ejR2 ε * (x.1 - 1))) / D)
    exact hd.deriv
  have hyy : partialY (partialY (uEx3 ε)) x =
      ((Real.exp (ejR1 ε * (x.1 - 1)) - Real.exp (ejR2 ε * (x.1 - 1))) / D) *
        (-Real.pi ^ 2 * Real.sin (Real.pi * x.2)) := by
    rw [partialY_def]
    have hfun : (fun s : ℝ ↦ partialY (uEx3 ε) (x.1, s)) = fun s : ℝ ↦
        ((Real.exp (ejR1 ε * (x.1 - 1)) - Real.exp (ejR2 ε * (x.1 - 1))) / D) *
          (Real.pi * Real.cos (Real.pi * s)) := funext hy1
    rw [hfun]
    have hd := ((hasDerivAt_cos_mul_const Real.pi x.2).const_mul Real.pi).const_mul
      ((Real.exp (ejR1 ε * (x.1 - 1)) - Real.exp (ejR2 ε * (x.1 - 1))) / D)
    rw [hd.deriv]
    ring
  rw [hx1 x.1, laplacian2D_def, hxx, hyy]
  have hc1 := ejR1_charPoly hε
  have hc2 := ejR2_charPoly hε
  have h1 : ejR1 ε - ε * ejR1 ε ^ 2 + ε * Real.pi ^ 2 = 0 := by linarith
  have h2 : ejR2 ε - ε * ejR2 ε ^ 2 + ε * Real.pi ^ 2 = 0 := by linarith
  calc ((ejR1 ε * Real.exp (ejR1 ε * (x.1 - 1)) - ejR2 ε * Real.exp (ejR2 ε * (x.1 - 1))) / D) *
          Real.sin (Real.pi * x.2) -
        ε * (((ejR1 ε ^ 2 * Real.exp (ejR1 ε * (x.1 - 1)) -
            ejR2 ε ^ 2 * Real.exp (ejR2 ε * (x.1 - 1))) / D) * Real.sin (Real.pi * x.2) +
          ((Real.exp (ejR1 ε * (x.1 - 1)) - Real.exp (ejR2 ε * (x.1 - 1))) / D) *
            (-Real.pi ^ 2 * Real.sin (Real.pi * x.2)))
      = (Real.exp (ejR1 ε * (x.1 - 1)) * (ejR1 ε - ε * ejR1 ε ^ 2 + ε * Real.pi ^ 2) -
          Real.exp (ejR2 ε * (x.1 - 1)) * (ejR2 ε - ε * ejR2 ε ^ 2 + ε * Real.pi ^ 2)) /
          D * Real.sin (Real.pi * x.2) := by ring
    _ = 0 := by rw [h1, h2]; ring

/-- Exact strong advection–diffusion residual of the shift function `uShift3`. -/
theorem advectionDiffusion_uShift3 (ε : ℝ) (x : ℝ × ℝ) :
    partialX uShift3 x - ε * laplacian2D uShift3 x =
      (-1 + ε * Real.pi ^ 2 * (1 - x.1)) * Real.sin (Real.pi * x.2) := by
  have hx1 : ∀ t : ℝ, partialX uShift3 (t, x.2) = -Real.sin (Real.pi * x.2) := by
    intro t
    rw [partialX_def]
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      ((hasDerivAt_id t).const_sub (1 : ℝ)).congr_deriv (by simp)
    have hd := hlin.mul_const (Real.sin (Real.pi * x.2))
    rw [show (fun t : ℝ ↦ uShift3 (t, x.2)) =
      fun t : ℝ ↦ (1 - t) * Real.sin (Real.pi * x.2) from rfl]
    rw [hd.deriv]
    ring
  have hxx : partialX (partialX uShift3) x = 0 := by
    rw [partialX_def]
    have hfun : (fun t : ℝ ↦ partialX uShift3 (t, x.2)) = fun _ ↦ -Real.sin (Real.pi * x.2) :=
      funext hx1
    rw [hfun, deriv_const]
  have hy1 : ∀ s : ℝ, partialY uShift3 (x.1, s) =
      (1 - x.1) * (Real.pi * Real.cos (Real.pi * s)) := by
    intro s
    rw [partialY_def]
    exact ((hasDerivAt_sin_mul_const Real.pi s).const_mul (1 - x.1)).deriv
  have hyy : partialY (partialY uShift3) x =
      (1 - x.1) * (-Real.pi ^ 2 * Real.sin (Real.pi * x.2)) := by
    rw [partialY_def]
    have hfun : (fun s : ℝ ↦ partialY uShift3 (x.1, s)) =
        fun s : ℝ ↦ (1 - x.1) * (Real.pi * Real.cos (Real.pi * s)) := funext hy1
    rw [hfun]
    have hd := ((hasDerivAt_cos_mul_const Real.pi x.2).const_mul Real.pi).const_mul (1 - x.1)
    rw [hd.deriv]
    ring
  rw [hx1 x.1, laplacian2D_def, hxx, hyy]
  ring

/-! ### Section 3.4: Variable-diffusion Poisson identity -/

/-- Variable diffusion coefficient `ε(x₂) = 2(x₂ + 1)` from Section 3.4. -/
def diffCoeff4 (y : ℝ) : ℝ := 2 * (y + 1)

/-- Sharp exact solution `u₄(x₁, x₂) = sin(π x₁) sin(π x₂)` matching `f₄` in Section 3.4
(correcting the `sin(2π x₁)` typo in eq. (44)). -/
noncomputable def uEx4Sharp (x : ℝ × ℝ) : ℝ :=
  Real.sin (Real.pi * x.1) * Real.sin (Real.pi * x.2)

/-- Literal printed solution `u_{4,typo}(x₁, x₂) = sin(2π x₁) sin(π x₂)` from Section 3.4
(main.tex eq. at line 820). -/
noncomputable def uEx4Typo (x : ℝ × ℝ) : ℝ :=
  Real.sin (2 * Real.pi * x.1) * Real.sin (Real.pi * x.2)

/-- Right-hand side `f₄(x₁, x₂)` from Section 3.4 (eq. (45)). -/
noncomputable def fEx4 (x : ℝ × ℝ) : ℝ :=
  Real.pi * Real.sin (Real.pi * x.1) *
    (Real.cos (Real.pi * x.2) * 2 - 2 * Real.pi * diffCoeff4 x.2 * Real.sin (Real.pi * x.2))

theorem diffCoeff4_def (y : ℝ) : diffCoeff4 y = 2 * (y + 1) := by rfl

theorem uEx4Sharp_def (x : ℝ × ℝ) :
    uEx4Sharp x = Real.sin (Real.pi * x.1) * Real.sin (Real.pi * x.2) := by rfl

theorem uEx4Typo_def (x : ℝ × ℝ) :
    uEx4Typo x = Real.sin (2 * Real.pi * x.1) * Real.sin (Real.pi * x.2) := by rfl

theorem fEx4_def (x : ℝ × ℝ) :
    fEx4 x = Real.pi * Real.sin (Real.pi * x.1) *
      (Real.cos (Real.pi * x.2) * 2 -
        2 * Real.pi * diffCoeff4 x.2 * Real.sin (Real.pi * x.2)) := by rfl

/-- Homogeneous Dirichlet boundary values of `uEx4Sharp` on `∂([0, 1]^2)`. -/
theorem uEx4Sharp_eq_zero_boundary {x : ℝ × ℝ}
    (hx : x.1 = 0 ∨ x.1 = 1 ∨ x.2 = 0 ∨ x.2 = 1) : uEx4Sharp x = 0 := by
  rcases hx with h | h | h | h <;> simp [uEx4Sharp, h, Real.sin_pi]

/-- Exact variable-diffusion identity `∇ · (ε(x₂) ∇ u₄) = f₄` for `u₄ = sin(π x₁) sin(π x₂)`. -/
theorem div_diffCoeff4_grad_uEx4Sharp (x : ℝ × ℝ) :
    partialX (fun z ↦ diffCoeff4 z.2 * partialX uEx4Sharp z) x +
      partialY (fun z ↦ diffCoeff4 z.2 * partialY uEx4Sharp z) x = fEx4 x := by
  have hx1 : ∀ z : ℝ × ℝ, partialX uEx4Sharp z =
      Real.pi * Real.cos (Real.pi * z.1) * Real.sin (Real.pi * z.2) := by
    intro z
    rw [partialX_def]
    exact ((hasDerivAt_sin_mul_const Real.pi z.1).mul_const (Real.sin (Real.pi * z.2))).deriv
  have hy1 : ∀ z : ℝ × ℝ, partialY uEx4Sharp z =
      Real.pi * Real.sin (Real.pi * z.1) * Real.cos (Real.pi * z.2) := by
    intro z
    rw [partialY_def]
    have hd := (hasDerivAt_sin_mul_const Real.pi z.2).const_mul (Real.sin (Real.pi * z.1))
    rw [show (fun s : ℝ ↦ uEx4Sharp (z.1, s)) =
      fun s : ℝ ↦ Real.sin (Real.pi * z.1) * Real.sin (Real.pi * s) from rfl]
    rw [hd.deriv]
    ring
  have hdivX : partialX (fun z ↦ diffCoeff4 z.2 * partialX uEx4Sharp z) x =
      -Real.pi ^ 2 * diffCoeff4 x.2 * Real.sin (Real.pi * x.1) * Real.sin (Real.pi * x.2) := by
    rw [partialX_def]
    have hfun : (fun t : ℝ ↦ diffCoeff4 x.2 * partialX uEx4Sharp (t, x.2)) =
        fun t : ℝ ↦ (diffCoeff4 x.2 * Real.pi * Real.sin (Real.pi * x.2)) *
          Real.cos (Real.pi * t) := by
      ext t
      rw [hx1 (t, x.2)]
      ring
    rw [hfun]
    have hd := (hasDerivAt_cos_mul_const Real.pi x.1).const_mul
      (diffCoeff4 x.2 * Real.pi * Real.sin (Real.pi * x.2))
    rw [hd.deriv]
    ring
  have hdivY : partialY (fun z ↦ diffCoeff4 z.2 * partialY uEx4Sharp z) x =
      Real.pi * Real.sin (Real.pi * x.1) *
        (2 * Real.cos (Real.pi * x.2) - Real.pi * diffCoeff4 x.2 * Real.sin (Real.pi * x.2)) := by
    rw [partialY_def]
    have hfun : (fun s : ℝ ↦ diffCoeff4 s * partialY uEx4Sharp (x.1, s)) =
        fun s : ℝ ↦ (Real.pi * Real.sin (Real.pi * x.1)) *
          (diffCoeff4 s * Real.cos (Real.pi * s)) := by
      ext s
      rw [hy1 (x.1, s)]
      ring
    rw [hfun]
    have heps : HasDerivAt diffCoeff4 2 x.2 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s + 1) 1 x.2 := (hasDerivAt_id x.2).add_const 1
      have h2 : HasDerivAt (fun s : ℝ ↦ 2 * (s + 1)) 2 x.2 := by
        refine (h1.const_mul 2).congr_deriv ?_
        simp
      exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hd := (heps.mul (hasDerivAt_cos_mul_const Real.pi x.2)).const_mul
      (Real.pi * Real.sin (Real.pi * x.1))
    refine Eq.trans hd.deriv ?_
    ring
  rw [hdivX, hdivY, fEx4]
  ring

/-- Counterexample for the Section 3.4 typo (`main.tex:820`): at `(1/2, 1/2) ∈ (0, 1)^2`,
`uEx4Typo` gives `∇ · (ε ∇ uEx4Typo) = 0 ≠ -6 π² = fEx4 (1/2, 1/2)`. -/
theorem div_diffCoeff4_grad_uEx4Typo_ne_fEx4 :
    partialX (fun z ↦ diffCoeff4 z.2 * partialX uEx4Typo z) (1 / 2, 1 / 2) +
      partialY (fun z ↦ diffCoeff4 z.2 * partialY uEx4Typo z) (1 / 2, 1 / 2) ≠
        fEx4 (1 / 2, 1 / 2) := by
  have hx1 : ∀ z : ℝ × ℝ, partialX uEx4Typo z =
      2 * Real.pi * Real.cos (2 * Real.pi * z.1) * Real.sin (Real.pi * z.2) := by
    intro z
    rw [partialX_def]
    exact ((hasDerivAt_sin_mul_const (2 * Real.pi) z.1).mul_const
      (Real.sin (Real.pi * z.2))).deriv
  have hy1 : ∀ z : ℝ × ℝ, partialY uEx4Typo z =
      Real.pi * Real.sin (2 * Real.pi * z.1) * Real.cos (Real.pi * z.2) := by
    intro z
    rw [partialY_def]
    have hd := (hasDerivAt_sin_mul_const Real.pi z.2).const_mul (Real.sin (2 * Real.pi * z.1))
    rw [show (fun s : ℝ ↦ uEx4Typo (z.1, s)) =
      fun s : ℝ ↦ Real.sin (2 * Real.pi * z.1) * Real.sin (Real.pi * s) from rfl]
    rw [hd.deriv]
    ring
  have hdivX : partialX (fun z ↦ diffCoeff4 z.2 * partialX uEx4Typo z) (1 / 2, 1 / 2) = 0 := by
    rw [partialX_def]
    have hfun : (fun t : ℝ ↦ diffCoeff4 (1 / 2 : ℝ) * partialX uEx4Typo (t, 1 / 2)) =
        fun t : ℝ ↦ (diffCoeff4 (1 / 2 : ℝ) * (2 * Real.pi) * Real.sin (Real.pi * (1 / 2))) *
          Real.cos (2 * Real.pi * t) := by
      ext t
      rw [hx1 (t, 1 / 2)]
      ring
    rw [hfun]
    have hd := (hasDerivAt_cos_mul_const (2 * Real.pi) (1 / 2)).const_mul
      (diffCoeff4 (1 / 2 : ℝ) * (2 * Real.pi) * Real.sin (Real.pi * (1 / 2)))
    rw [hd.deriv, show (2 * Real.pi * (1 / 2 : ℝ) : ℝ) = Real.pi by ring, Real.sin_pi]
    ring
  have hdivY : partialY (fun z ↦ diffCoeff4 z.2 * partialY uEx4Typo z) (1 / 2, 1 / 2) = 0 := by
    rw [partialY_def]
    have hfun : (fun s : ℝ ↦ diffCoeff4 s * partialY uEx4Typo (1 / 2, s)) = fun _ ↦ 0 := by
      ext s
      rw [hy1 (1 / 2, s), show (2 * Real.pi * (1 / 2 : ℝ) : ℝ) = Real.pi by ring, Real.sin_pi]
      ring
    rw [hfun, deriv_const]
  rw [hdivX, hdivY, zero_add]
  have hf : fEx4 (1 / 2, 1 / 2) = -6 * Real.pi ^ 2 := by
    unfold fEx4 diffCoeff4
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two,
      Real.cos_pi_div_two]
    ring
  rw [hf]
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith

/-! ### Section 3.5: Poisson problem with a jump -/

/-- Exact solution `u₅(x₁, x₂) = (0.45 tanh(100(x₂ - 0.5)) + 0.55) sin(π x₁) sin(π x₂)`
from Section 3.5 (`main.tex:888`). -/
noncomputable def uEx5 (x : ℝ × ℝ) : ℝ :=
  ((9 / 20 : ℝ) * Real.tanh (100 * (x.2 - 1 / 2)) + 11 / 20) *
    Real.sin (Real.pi * x.1) * Real.sin (Real.pi * x.2)

/-- Exact Laplacian `f₅ = Δ u₅` for Section 3.5 (the printed eq. at `main.tex:893` uses rounded
decimal approximations for `-2π² · 0.55`, `-2π² · 0.45`, and `90π`). -/
noncomputable def fEx5Exact (x : ℝ × ℝ) : ℝ :=
  Real.sin (Real.pi * x.1) *
    (Real.sin (Real.pi * x.2) *
        (-(11 / 10 : ℝ) * Real.pi ^ 2 -
          (9 / 10 : ℝ) * Real.pi ^ 2 * Real.tanh (100 * (x.2 - 1 / 2))) +
      (1 / Real.cosh (100 * (x.2 - 1 / 2)) ^ 2) *
        (90 * Real.pi * Real.cos (Real.pi * x.2) -
          9000 * Real.sin (Real.pi * x.2) * Real.tanh (100 * (x.2 - 1 / 2))))

theorem uEx5_def (x : ℝ × ℝ) :
    uEx5 x = ((9 / 20 : ℝ) * Real.tanh (100 * (x.2 - 1 / 2)) + 11 / 20) *
      Real.sin (Real.pi * x.1) * Real.sin (Real.pi * x.2) := by rfl

theorem fEx5Exact_def (x : ℝ × ℝ) :
    fEx5Exact x =
      Real.sin (Real.pi * x.1) *
        (Real.sin (Real.pi * x.2) *
            (-(11 / 10 : ℝ) * Real.pi ^ 2 -
              (9 / 10 : ℝ) * Real.pi ^ 2 * Real.tanh (100 * (x.2 - 1 / 2))) +
          (1 / Real.cosh (100 * (x.2 - 1 / 2)) ^ 2) *
            (90 * Real.pi * Real.cos (Real.pi * x.2) -
              9000 * Real.sin (Real.pi * x.2) * Real.tanh (100 * (x.2 - 1 / 2)))) := by rfl

/-- Homogeneous Dirichlet boundary values of `uEx5` on `∂([0, 1]^2)`. -/
theorem uEx5_eq_zero_boundary {x : ℝ × ℝ}
    (hx : x.1 = 0 ∨ x.1 = 1 ∨ x.2 = 0 ∨ x.2 = 1) : uEx5 x = 0 := by
  rcases hx with h | h | h | h <;> simp [uEx5, h, Real.sin_pi]

/-- Exact PDE verification `Δ u₅ = f_{5,exact}` for Section 3.5. -/
theorem laplacian2D_uEx5 (x : ℝ × ℝ) : laplacian2D uEx5 x = fEx5Exact x := by
  set A : ℝ → ℝ := fun y ↦ (9 / 20 : ℝ) * Real.tanh (100 * (y - 1 / 2)) + 11 / 20
  set A' : ℝ → ℝ := fun y ↦ 45 / Real.cosh (100 * (y - 1 / 2)) ^ 2
  set A'' : ℝ → ℝ := fun y ↦
    -9000 * Real.tanh (100 * (y - 1 / 2)) / Real.cosh (100 * (y - 1 / 2)) ^ 2
  have hlin (y : ℝ) : HasDerivAt (fun s : ℝ ↦ 100 * (s - 1 / 2)) 100 y := by
    refine (((hasDerivAt_id y).sub_const _).const_mul 100).congr_deriv ?_
    simp
  have hA (y : ℝ) : HasDerivAt A (A' y) y := by
    have ht : HasDerivAt (fun s : ℝ ↦ Real.tanh (100 * (s - 1 / 2)))
        (100 / Real.cosh (100 * (y - 1 / 2)) ^ 2) y := by
      refine ((hasDerivAt_tanh (100 * (y - 1 / 2))).comp y (hlin y)).congr_deriv ?_
      ring
    refine ((ht.const_mul (9 / 20 : ℝ)).add_const (11 / 20 : ℝ)).congr_deriv ?_
    dsimp [A']
    ring
  have hA' (y : ℝ) : HasDerivAt A' (A'' y) y := by
    have hs : HasDerivAt (fun s : ℝ ↦ 1 / Real.cosh (100 * (s - 1 / 2)) ^ 2)
        (-200 * Real.tanh (100 * (y - 1 / 2)) / Real.cosh (100 * (y - 1 / 2)) ^ 2) y := by
      refine ((hasDerivAt_inv_cosh_sq (100 * (y - 1 / 2))).comp y (hlin y)).congr_deriv ?_
      ring
    have hfun : A' = fun s : ℝ ↦ (45 : ℝ) * (1 / Real.cosh (100 * (s - 1 / 2)) ^ 2) := by
      ext s
      dsimp [A']
      ring
    rw [hfun]
    refine (hs.const_mul 45).congr_deriv ?_
    dsimp [A'']
    ring
  have hx1 : ∀ t : ℝ, partialX uEx5 (t, x.2) =
      (A x.2 * Real.sin (Real.pi * x.2)) * (Real.pi * Real.cos (Real.pi * t)) := by
    intro t
    rw [partialX_def]
    have hfun : (fun s : ℝ ↦ uEx5 (s, x.2)) =
        fun s : ℝ ↦ (A x.2 * Real.sin (Real.pi * x.2)) * Real.sin (Real.pi * s) := by
      ext s
      dsimp [uEx5, A]
      ring
    rw [hfun]
    exact ((hasDerivAt_sin_mul_const Real.pi t).const_mul
      (A x.2 * Real.sin (Real.pi * x.2))).deriv
  have hxx : partialX (partialX uEx5) x =
      -Real.pi ^ 2 * A x.2 * Real.sin (Real.pi * x.1) * Real.sin (Real.pi * x.2) := by
    rw [partialX_def]
    have hfun : (fun t : ℝ ↦ partialX uEx5 (t, x.2)) =
        fun t : ℝ ↦ (A x.2 * Real.sin (Real.pi * x.2) * Real.pi) * Real.cos (Real.pi * t) := by
      ext t
      rw [hx1 t]
      ring
    rw [hfun]
    have hd := (hasDerivAt_cos_mul_const Real.pi x.1).const_mul
      (A x.2 * Real.sin (Real.pi * x.2) * Real.pi)
    rw [hd.deriv]
    ring
  have hy1 : ∀ s : ℝ, partialY uEx5 (x.1, s) =
      Real.sin (Real.pi * x.1) *
        (A' s * Real.sin (Real.pi * s) + A s * (Real.pi * Real.cos (Real.pi * s))) := by
    intro s
    rw [partialY_def]
    have hfun : (fun r : ℝ ↦ uEx5 (x.1, r)) =
        fun r : ℝ ↦ Real.sin (Real.pi * x.1) * (A r * Real.sin (Real.pi * r)) := by
      ext r
      dsimp [uEx5, A]
      ring
    rw [hfun]
    exact (((hA s).mul (hasDerivAt_sin_mul_const Real.pi s)).const_mul
      (Real.sin (Real.pi * x.1))).deriv
  have hyy : partialY (partialY uEx5) x =
      Real.sin (Real.pi * x.1) *
        ((A'' x.2 - Real.pi ^ 2 * A x.2) * Real.sin (Real.pi * x.2) +
          2 * Real.pi * A' x.2 * Real.cos (Real.pi * x.2)) := by
    rw [partialY_def]
    have hfun : (fun s : ℝ ↦ partialY uEx5 (x.1, s)) =
        fun s : ℝ ↦ Real.sin (Real.pi * x.1) *
          (A' s * Real.sin (Real.pi * s) + A s * (Real.pi * Real.cos (Real.pi * s))) :=
      funext hy1
    rw [hfun]
    have hd1 := (hA' x.2).mul (hasDerivAt_sin_mul_const Real.pi x.2)
    have hd2 := (hA x.2).mul ((hasDerivAt_cos_mul_const Real.pi x.2).const_mul Real.pi)
    have hd := (hd1.add hd2).const_mul (Real.sin (Real.pi * x.1))
    refine Eq.trans hd.deriv ?_
    ring
  rw [laplacian2D_def, hxx, hyy]
  dsimp [fEx5Exact, A, A', A'']
  ring

end

end Papers.arxiv_2401_02300

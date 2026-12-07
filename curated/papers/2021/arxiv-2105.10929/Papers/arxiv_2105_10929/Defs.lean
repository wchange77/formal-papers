module

/- Source paper attribution (adapted work):
   Adapted from: Benjamin K Tapley, "On the preservation of second integrals by Runge-Kutta
   methods", arXiv:2105.10929 (v1), https://arxiv.org/abs/2105.10929.
   Copyright (c) 2021 Benjamin K Tapley, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author is implied. See README.md. -/

public import PaperLib.AlgebraicGeometry.Singularity.JacobianCotangent
public import PaperLib.Dynamics.Flow.DarbouxIntegrability.Defs
public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun

import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Continuous and Discrete Second Integrals, Darboux Polynomials, and Cofactor Pencils

This module develops the foundational definitions and algebraic-analytic bridge lemmas for
continuous and discrete first and second integrals of autonomous ordinary differential equations,
multivariate Darboux polynomials, Runge–Kutta discrete affine cofactor pencils, and polynomial and
matrix stability representations.

## Main declarations

- `Papers.arxiv_2105_10929.IsFirstIntegral`, `Papers.arxiv_2105_10929.IsFirstIntegralOn`,
  `Papers.arxiv_2105_10929.IsSecondIntegral`, `Papers.arxiv_2105_10929.IsSecondIntegralOn`:
  continuous first and second integrals on normed spaces with product, quotient, and trajectory
  evolution laws.
- `Papers.arxiv_2105_10929.IsDiscreteFirstIntegral`,
  `Papers.arxiv_2105_10929.IsDiscreteFirstIntegralOn`,
  `Papers.arxiv_2105_10929.IsDiscreteSecondIntegral`,
  `Papers.arxiv_2105_10929.IsDiscreteSecondIntegralOn`: discrete-time first and second
  integrals with zero-level-set invariance, product, and quotient preservation.
- `Papers.arxiv_2105_10929.affineForm`,
  `Papers.arxiv_2105_10929.isSecondIntegral_affineForm_iff`,
  `Papers.arxiv_2105_10929.isSecondIntegral_dotProduct_iff`,
  `Papers.arxiv_2105_10929.exists_isSecondIntegral_and_not`: affine forms on `Fin n → ℝ`, Fréchet
  derivative formulas, second-integral characterizations, and planar benchmark witnesses.
- `Papers.arxiv_2105_10929.lieDeriv`, `Papers.arxiv_2105_10929.IsDarbouxPolynomial`,
  `Papers.arxiv_2105_10929.IsDiscreteDarbouxPolynomial`,
  `Papers.arxiv_2105_10929.isDarbouxPolynomial_iff_isSecondIntegral`,
  `Papers.arxiv_2105_10929.isDiscreteDarbouxPolynomial_iff_isDiscreteSecondIntegral`: algebraic
  Lie derivatives, continuous and discrete Darboux polynomials, and equivalence over `ℝ` with
  analytic and discrete second integrals.
- `Papers.arxiv_2105_10929.discreteCofactorPencil`,
  `Papers.arxiv_2105_10929.discreteAffineCofactor`,
  `Papers.arxiv_2105_10929.stabilityFunction_ofReal_eq_discreteAffineCofactor`: Runge–Kutta stage
  cofactor pencil `I - h (A D_c)`, discrete affine cofactor `1 + h bᵀ D_c (I - h A D_c)⁻¹ 1`, and
  constant cofactor reduction to `ButcherTableau.stabilityFunction`.
- `Papers.arxiv_2105_10929.stabilityDenom`, `Papers.arxiv_2105_10929.stabilityNum`,
  `Papers.arxiv_2105_10929.stabilityFunction_eq_aeval_div`,
  `Papers.arxiv_2105_10929.matrixStabilityFunction`: real stability denominator and numerator
  polynomials, degree bounds, complex rational agreement, and matrix stability evaluation
  `R(M) = Q(M)⁻¹ P(M)`.

## Source correspondence

- `AffineDPs.tex` (`arXiv:2105.10929v1`):
  - ``, ``: `Papers.arxiv_2105_10929.IsFirstIntegral`,
    `Papers.arxiv_2105_10929.IsFirstIntegralOn`, `Papers.arxiv_2105_10929.IsSecondIntegral`,
    `Papers.arxiv_2105_10929.IsSecondIntegralOn`,
    `Papers.arxiv_2105_10929.IsSecondIntegral.mul`,
    `Papers.arxiv_2105_10929.IsSecondIntegral.div_isSecondIntegralOn`,
    `Papers.arxiv_2105_10929.IsSecondIntegral.div_isFirstIntegralOn`,
    `Papers.arxiv_2105_10929.IsFirstIntegral.eval_trajectory_eq`,
    `Papers.arxiv_2105_10929.IsSecondIntegral.eval_trajectory_const_cofactor`,
    `Papers.arxiv_2105_10929.affineForm`,
    `Papers.arxiv_2105_10929.isSecondIntegral_affineForm_iff`,
    `Papers.arxiv_2105_10929.isSecondIntegral_dotProduct_iff`,
    `Papers.arxiv_2105_10929.exists_isSecondIntegral_and_not`,
    `Papers.arxiv_2105_10929.lieDeriv`, `Papers.arxiv_2105_10929.IsDarbouxPolynomial`,
    `Papers.arxiv_2105_10929.isDarbouxPolynomial_iff_isSecondIntegral`.
  - ``: `Papers.arxiv_2105_10929.IsDiscreteFirstIntegral`,
    `Papers.arxiv_2105_10929.IsDiscreteFirstIntegralOn`,
    `Papers.arxiv_2105_10929.IsDiscreteSecondIntegral`,
    `Papers.arxiv_2105_10929.IsDiscreteSecondIntegralOn`,
    `Papers.arxiv_2105_10929.IsDiscreteSecondIntegral.iterate_eq_zero`,
    `Papers.arxiv_2105_10929.IsDiscreteSecondIntegral.mul`,
    `Papers.arxiv_2105_10929.IsDiscreteSecondIntegral.ne_zero_and_div_eq`,
    `Papers.arxiv_2105_10929.IsDiscreteDarbouxPolynomial`,
    `Papers.arxiv_2105_10929.isDiscreteDarbouxPolynomial_iff_isDiscreteSecondIntegral`.
  - ``, ``, ``, ``:
    `Papers.arxiv_2105_10929.discreteCofactorPencil`,
    `Papers.arxiv_2105_10929.discreteAffineCofactor`,
    `Papers.arxiv_2105_10929.det_stabilityPencil_ofReal_ne_zero`,
    `Papers.arxiv_2105_10929.stabilityFunction_ofReal_eq_discreteAffineCofactor`,
    `Papers.arxiv_2105_10929.re_stabilityFunction_ofReal_eq_discreteAffineCofactor`,
    `Papers.arxiv_2105_10929.stabilityDenom`, `Papers.arxiv_2105_10929.stabilityNum`,
    `Papers.arxiv_2105_10929.stabilityFunction_eq_aeval_div`,
    `Papers.arxiv_2105_10929.matrixStabilityFunction`,
    `Papers.arxiv_2105_10929.matrixStabilityFunction_eq_mul_inv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_10929

open scoped Matrix
open MvPolynomial ButcherTableau

/-! ### Continuous and Discrete First and Second Integrals -/

section ContinuousIntegrals
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real-valued function `H : E → ℝ` is a continuous *first integral* of an autonomous vector
field `f : E → E` if `H` is differentiable everywhere over `ℝ` and `DH(x)(f(x)) = 0` for all `x`. -/
def IsFirstIntegral (f : E → E) (H : E → ℝ) : Prop :=
  Differentiable ℝ H ∧ ∀ x : E, fderiv ℝ H x (f x) = 0
/-- Definitional unfolding of `NumericalAnalysis.IsFirstIntegral`. -/
lemma isFirstIntegral_def (f : E → E) (H : E → ℝ) :
    IsFirstIntegral f H = (Differentiable ℝ H ∧ ∀ x : E, fderiv ℝ H x (f x) = 0) := rfl
/-- Characterization of `NumericalAnalysis.IsFirstIntegral`. -/
@[simp, grind =] lemma isFirstIntegral_iff {f : E → E} {H : E → ℝ} :
    IsFirstIntegral f H ↔ Differentiable ℝ H ∧ ∀ x : E, fderiv ℝ H x (f x) = 0 := Iff.rfl
/-- Every first integral `H` of `f` is differentiable over `ℝ`. -/
theorem IsFirstIntegral.differentiable {f : E → E} {H : E → ℝ} (hH : IsFirstIntegral f H) :
    Differentiable ℝ H := hH.1
/-- Directional Fréchet derivative vanishing for a first integral `H` along `f`. -/
theorem IsFirstIntegral.fderiv_apply {f : E → E} {H : E → ℝ} (hH : IsFirstIntegral f H) (x : E) :
    fderiv ℝ H x (f x) = 0 := hH.2 x

/-- A function `H : E → ℝ` is a *first integral on `s ⊆ E`* of `f : E → E` if `H` is differentiable
at every point of `s` and `DH(x)(f(x)) = 0` for all `x ∈ s`. -/
def IsFirstIntegralOn (s : Set E) (f : E → E) (H : E → ℝ) : Prop :=
  (∀ x ∈ s, DifferentiableAt ℝ H x) ∧ ∀ x ∈ s, fderiv ℝ H x (f x) = 0
/-- Definitional unfolding of `NumericalAnalysis.IsFirstIntegralOn`. -/
lemma isFirstIntegralOn_def (s : Set E) (f : E → E) (H : E → ℝ) :
    IsFirstIntegralOn s f H =
      ((∀ x ∈ s, DifferentiableAt ℝ H x) ∧ ∀ x ∈ s, fderiv ℝ H x (f x) = 0) := rfl
/-- Characterization of `NumericalAnalysis.IsFirstIntegralOn`. -/
@[simp, grind =] lemma isFirstIntegralOn_iff {s : Set E} {f : E → E} {H : E → ℝ} :
    IsFirstIntegralOn s f H ↔
      (∀ x ∈ s, DifferentiableAt ℝ H x) ∧ ∀ x ∈ s, fderiv ℝ H x (f x) = 0 := Iff.rfl

/-- A function `p : E → ℝ` is a *second integral* (weak integral) of `f : E → E` with cofactor
`c : E → ℝ` if `p` is differentiable over `ℝ` and `Dp(x)(f(x)) = c(x) p(x)` for all `x : E`. -/
def IsSecondIntegral (f : E → E) (p c : E → ℝ) : Prop :=
  Differentiable ℝ p ∧ ∀ x : E, fderiv ℝ p x (f x) = c x * p x
/-- Definitional unfolding of `NumericalAnalysis.IsSecondIntegral`. -/
lemma isSecondIntegral_def (f : E → E) (p c : E → ℝ) :
    IsSecondIntegral f p c = (Differentiable ℝ p ∧ ∀ x : E, fderiv ℝ p x (f x) = c x * p x) := rfl
/-- Characterization of `NumericalAnalysis.IsSecondIntegral` via differentiability and the cofactor
identity. -/
@[grind =] lemma isSecondIntegral_iff {f : E → E} {p c : E → ℝ} :
    IsSecondIntegral f p c ↔ Differentiable ℝ p ∧ ∀ x : E, fderiv ℝ p x (f x) = c x * p x :=
  Iff.rfl
/-- Every second integral `p` of `f` is differentiable over `ℝ`. -/
theorem IsSecondIntegral.differentiable {f : E → E} {p c : E → ℝ} (hp : IsSecondIntegral f p c) :
    Differentiable ℝ p := hp.1
/-- Cofactor directional derivative identity `Dp(x)(f(x)) = c(x) p(x)` for a second integral. -/
theorem IsSecondIntegral.fderiv_apply {f : E → E} {p c : E → ℝ} (hp : IsSecondIntegral f p c)
    (x : E) : fderiv ℝ p x (f x) = c x * p x := hp.2 x

/-- A function `p : E → ℝ` is a *second integral on `s ⊆ E`* of `f : E → E` with cofactor
`c : E → ℝ` if `p` is differentiable at every `x ∈ s` and `Dp(x)(f(x)) = c(x) p(x)` on `s`. -/
def IsSecondIntegralOn (s : Set E) (f : E → E) (p c : E → ℝ) : Prop :=
  (∀ x ∈ s, DifferentiableAt ℝ p x) ∧ ∀ x ∈ s, fderiv ℝ p x (f x) = c x * p x
/-- Definitional unfolding of `NumericalAnalysis.IsSecondIntegralOn`. -/
lemma isSecondIntegralOn_def (s : Set E) (f : E → E) (p c : E → ℝ) :
    IsSecondIntegralOn s f p c =
      ((∀ x ∈ s, DifferentiableAt ℝ p x) ∧ ∀ x ∈ s, fderiv ℝ p x (f x) = c x * p x) := rfl
/-- Characterization of `NumericalAnalysis.IsSecondIntegralOn`. -/
@[simp, grind =] lemma isSecondIntegralOn_iff {s : Set E} {f : E → E} {p c : E → ℝ} :
    IsSecondIntegralOn s f p c ↔
      (∀ x ∈ s, DifferentiableAt ℝ p x) ∧ ∀ x ∈ s, fderiv ℝ p x (f x) = c x * p x := Iff.rfl

/-- A function `H` is a first integral of `f` if and only if it is a second integral of `f` with
identically zero cofactor `fun _ ↦ 0`. -/
theorem isFirstIntegral_iff_isSecondIntegral_zero {f : E → E} {H : E → ℝ} :
    IsFirstIntegral f H ↔ IsSecondIntegral f H (fun _ ↦ 0) := by
  rw [isFirstIntegral_iff, isSecondIntegral_iff]; simp

/-- A function `H` is a first integral of `f` on `s` if and only if it is a second integral of `f`
on `s` with identically zero cofactor `fun _ ↦ 0`. -/
theorem isFirstIntegralOn_iff_isSecondIntegralOn_zero {s : Set E} {f : E → E} {H : E → ℝ} :
    IsFirstIntegralOn s f H ↔ IsSecondIntegralOn s f H (fun _ ↦ 0) := by simp

/-- Every global first integral restricts to `IsFirstIntegralOn s` on any subset `s ⊆ E`. -/
theorem IsFirstIntegral.isFirstIntegralOn {f : E → E} {H : E → ℝ} (hH : IsFirstIntegral f H)
    (s : Set E) : IsFirstIntegralOn s f H :=
  ⟨fun x _ ↦ hH.differentiable x, fun x _ ↦ hH.fderiv_apply x⟩

/-- Every global second integral restricts to `IsSecondIntegralOn s` on any subset `s ⊆ E`. -/
theorem IsSecondIntegral.isSecondIntegralOn {f : E → E} {p c : E → ℝ}
    (hp : IsSecondIntegral f p c) (s : Set E) : IsSecondIntegralOn s f p c :=
  ⟨fun x _ ↦ hp.differentiable x, fun x _ ↦ hp.fderiv_apply x⟩

/-- Product rule for continuous second integrals: the product `p₁ * p₂` of two second integrals with
cofactors `c₁` and `c₂` is a second integral with additive cofactor `c₁ + c₂`. -/
theorem IsSecondIntegral.mul {f : E → E} {p₁ c₁ p₂ c₂ : E → ℝ}
    (hp₁ : IsSecondIntegral f p₁ c₁) (hp₂ : IsSecondIntegral f p₂ c₂) :
    IsSecondIntegral f (fun x ↦ p₁ x * p₂ x) (fun x ↦ c₁ x + c₂ x) := by
  rw [isSecondIntegral_iff]
  refine ⟨hp₁.differentiable.mul hp₂.differentiable, fun x ↦ ?_⟩
  have hd := ((hp₁.differentiable x).hasFDerivAt.fun_mul (hp₂.differentiable x).hasFDerivAt).fderiv
  rw [hd]
  simp only [add_apply, smul_apply, smul_eq_mul, hp₁.fderiv_apply x, hp₂.fderiv_apply x]
  ring

/-- Quotient rule for continuous second integrals: on `{x | p₂ x ≠ 0}`, `p₁ / p₂` is a second
integral of `f` with cofactor `c₁ - c₂`. -/
theorem IsSecondIntegral.div_isSecondIntegralOn {f : E → E} {p₁ c₁ p₂ c₂ : E → ℝ}
    (hp₁ : IsSecondIntegral f p₁ c₁) (hp₂ : IsSecondIntegral f p₂ c₂) :
    IsSecondIntegralOn {x | p₂ x ≠ 0} f (fun x ↦ p₁ x / p₂ x) (fun x ↦ c₁ x - c₂ x) := by
  have hquot : ∀ x : E, p₂ x ≠ 0 → HasFDerivAt (fun y ↦ p₁ y / p₂ y)
      (p₁ x • ((ContinuousLinearMap.toSpanSingleton ℝ (-(p₂ x ^ 2)⁻¹)).comp (fderiv ℝ p₂ x)) +
        (p₂ x)⁻¹ • fderiv ℝ p₁ x) x := fun x hx ↦ by
    have hinv : HasFDerivAt (fun y ↦ (p₂ y)⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-(p₂ x ^ 2)⁻¹)).comp (fderiv ℝ p₂ x)) x :=
      (hasFDerivAt_inv hx).comp x (hp₂.differentiable x).hasFDerivAt
    have hfn : (fun y ↦ p₁ y / p₂ y) = fun y ↦ p₁ y * (p₂ y)⁻¹ :=
      funext fun _ ↦ div_eq_mul_inv _ _
    rw [hfn]
    exact (hp₁.differentiable x).hasFDerivAt.fun_mul hinv
  refine ⟨fun x hx ↦ (hquot x hx).differentiableAt, fun x hx ↦ ?_⟩
  have hx_ne : p₂ x ≠ 0 := hx
  rw [(hquot x hx_ne).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hp₁.fderiv_apply x, hp₂.fderiv_apply x]
  field_simp [hx_ne]
  ring

/-- Quotient of two second integrals sharing equal cofactors `c₁ = c₂` is a first integral on the
nonvanishing locus `{x | p₂ x ≠ 0}`. -/
theorem IsSecondIntegral.div_isFirstIntegralOn_of_eq {f : E → E} {p₁ c₁ p₂ c₂ : E → ℝ}
    (hp₁ : IsSecondIntegral f p₁ c₁) (hp₂ : IsSecondIntegral f p₂ c₂) (hc : c₁ = c₂) :
    IsFirstIntegralOn {x | p₂ x ≠ 0} f (fun x ↦ p₁ x / p₂ x) := by
  subst hc
  rw [isFirstIntegralOn_iff_isSecondIntegralOn_zero]
  have hdiv := hp₁.div_isSecondIntegralOn hp₂
  simpa [sub_self] using hdiv

/-- Quotient of two second integrals with a common cofactor `c` is a first integral on
`{x | p₂ x ≠ 0}`. -/
theorem IsSecondIntegral.div_isFirstIntegralOn {f : E → E} {p₁ p₂ c : E → ℝ}
    (hp₁ : IsSecondIntegral f p₁ c) (hp₂ : IsSecondIntegral f p₂ c) :
    IsFirstIntegralOn {x | p₂ x ≠ 0} f (fun x ↦ p₁ x / p₂ x) :=
  hp₁.div_isFirstIntegralOn_of_eq hp₂ rfl

/-- Along any trajectory `x : ℝ → E` solving `x'(t) = f(x(t))`, a first integral `H` has vanishing
time derivative `HasDerivAt (fun s ↦ H (x s)) 0 t`. -/
theorem IsFirstIntegral.hasDerivAt_comp {f : E → E} {H : E → ℝ} (hH : IsFirstIntegral f H)
    {x : ℝ → E} (hx : ∀ t : ℝ, HasDerivAt x (f (x t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ H (x s)) 0 t :=
  ((hH.differentiable (x t)).hasFDerivAt.comp_hasDerivAt t (hx t)).congr_deriv
    (hH.fderiv_apply (x t))

/-- Every first integral `H` of `f` is conserved along any global trajectory `x'(t) = f(x(t))`:
`H (x t) = H (x 0)` for all `t : ℝ`. -/
theorem IsFirstIntegral.eval_trajectory_eq {f : E → E} {H : E → ℝ} (hH : IsFirstIntegral f H)
    {x : ℝ → E} (hx : ∀ t : ℝ, HasDerivAt x (f (x t)) t) (t : ℝ) :
    H (x t) = H (x 0) :=
  is_const_of_deriv_eq_zero (fun s ↦ (hH.hasDerivAt_comp hx s).differentiableAt)
    (fun s ↦ (hH.hasDerivAt_comp hx s).deriv) t 0

/-- Along any trajectory `x : ℝ → E` solving `x'(t) = f(x(t))`, a second integral `p` with cofactor
`c` satisfies `(p ∘ x)'(t) = c(x(t)) * p(x(t))`. -/
theorem IsSecondIntegral.hasDerivAt_comp {f : E → E} {p c : E → ℝ} (hp : IsSecondIntegral f p c)
    {x : ℝ → E} (hx : ∀ t : ℝ, HasDerivAt x (f (x t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ p (x s)) (c (x t) * p (x t)) t :=
  ((hp.differentiable (x t)).hasFDerivAt.comp_hasDerivAt t (hx t)).congr_deriv
    (hp.fderiv_apply (x t))

/-- For a second integral `p` with constant cofactor `lam`, the rescaled quantity
`s ↦ Real.exp (-(lam * s)) * p (x s)` has derivative `0` along any solution of `x' = f ∘ x`. -/
theorem IsSecondIntegral.hasDerivAt_exp_neg_mul_comp {f : E → E} {p : E → ℝ} {lam : ℝ}
    (hp : IsSecondIntegral f p (fun _ ↦ lam)) {x : ℝ → E}
    (hx : ∀ t : ℝ, HasDerivAt x (f (x t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (-(lam * s)) * p (x s)) 0 t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(lam * s)))
      (Real.exp (-(lam * t)) * -lam) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -(lam * s)) (-lam) t :=
      (((hasDerivAt_id t).const_mul lam).fun_neg).congr_deriv (by ring)
    exact hlin.exp
  exact (hexp.fun_mul (hp.hasDerivAt_comp hx t)).congr_deriv (by ring)

/-- For a second integral `p` with constant cofactor `lam`, the time-dependent invariant
`Real.exp (-(lam * t)) * p (x t)` equals `p (x 0)` for all `t : ℝ`. -/
theorem IsSecondIntegral.exp_neg_mul_trajectory_eq {f : E → E} {p : E → ℝ} {lam : ℝ}
    (hp : IsSecondIntegral f p (fun _ ↦ lam)) {x : ℝ → E}
    (hx : ∀ t : ℝ, HasDerivAt x (f (x t)) t) (t : ℝ) :
    Real.exp (-(lam * t)) * p (x t) = p (x 0) := by
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hp.hasDerivAt_exp_neg_mul_comp hx s).differentiableAt)
    (fun s ↦ (hp.hasDerivAt_exp_neg_mul_comp hx s).deriv) t 0
  simpa using hconst

/-- Exact exponential evolution `p (x t) = p (x 0) * Real.exp (lam * t)` of a second integral `p`
with constant cofactor `lam` along any trajectory `x'(t) = f(x(t))`. -/
theorem IsSecondIntegral.eval_trajectory_const_cofactor {f : E → E} {p : E → ℝ} {lam : ℝ}
    (hp : IsSecondIntegral f p (fun _ ↦ lam)) {x : ℝ → E}
    (hx : ∀ t : ℝ, HasDerivAt x (f (x t)) t) (t : ℝ) :
    p (x t) = p (x 0) * Real.exp (lam * t) := by
  have h0 := congrArg (fun v ↦ Real.exp (lam * t) * v) (hp.exp_neg_mul_trajectory_eq hx t)
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_comm] at h0
  exact h0

end ContinuousIntegrals

section DiscreteIntegrals
variable {X : Type*}

/-- A function `H : X → ℝ` is a *discrete first integral* of a map `φ : X → X` if
`H (φ x) = H x` for all `x : X`. -/
def IsDiscreteFirstIntegral (φ : X → X) (H : X → ℝ) : Prop := ∀ x : X, H (φ x) = H x
/-- Definitional unfolding of `NumericalAnalysis.IsDiscreteFirstIntegral`. -/
lemma isDiscreteFirstIntegral_def (φ : X → X) (H : X → ℝ) :
    IsDiscreteFirstIntegral φ H = ∀ x : X, H (φ x) = H x := rfl
/-- Characterization of `NumericalAnalysis.IsDiscreteFirstIntegral`. -/
@[simp, grind =] lemma isDiscreteFirstIntegral_iff {φ : X → X} {H : X → ℝ} :
    IsDiscreteFirstIntegral φ H ↔ ∀ x : X, H (φ x) = H x := Iff.rfl

/-- A function `H : X → ℝ` is a *discrete first integral on `s ⊆ X`* of `φ : X → X` if
`H (φ x) = H x` for all `x ∈ s`. -/
def IsDiscreteFirstIntegralOn (s : Set X) (φ : X → X) (H : X → ℝ) : Prop :=
  ∀ x ∈ s, H (φ x) = H x
/-- Definitional unfolding of `NumericalAnalysis.IsDiscreteFirstIntegralOn`. -/
lemma isDiscreteFirstIntegralOn_def (s : Set X) (φ : X → X) (H : X → ℝ) :
    IsDiscreteFirstIntegralOn s φ H = ∀ x ∈ s, H (φ x) = H x := rfl
/-- Characterization of `NumericalAnalysis.IsDiscreteFirstIntegralOn`. -/
@[simp, grind =] lemma isDiscreteFirstIntegralOn_iff {s : Set X} {φ : X → X} {H : X → ℝ} :
    IsDiscreteFirstIntegralOn s φ H ↔ ∀ x ∈ s, H (φ x) = H x := Iff.rfl

/-- A function `p : X → ℝ` is a *discrete second integral* of a map `φ : X → X` with discrete
cofactor `cTilde : X → ℝ` if `p (φ x) = cTilde x * p x` for all `x : X`. -/
def IsDiscreteSecondIntegral (φ : X → X) (p cTilde : X → ℝ) : Prop :=
  ∀ x : X, p (φ x) = cTilde x * p x
/-- Definitional unfolding of `NumericalAnalysis.IsDiscreteSecondIntegral`. -/
lemma isDiscreteSecondIntegral_def (φ : X → X) (p cTilde : X → ℝ) :
    IsDiscreteSecondIntegral φ p cTilde = ∀ x : X, p (φ x) = cTilde x * p x := rfl
/-- Characterization of `NumericalAnalysis.IsDiscreteSecondIntegral`. -/
@[simp, grind =] lemma isDiscreteSecondIntegral_iff {φ : X → X} {p cTilde : X → ℝ} :
    IsDiscreteSecondIntegral φ p cTilde ↔ ∀ x : X, p (φ x) = cTilde x * p x := Iff.rfl

/-- A function `p : X → ℝ` is a *discrete second integral on `s ⊆ X`* of `φ : X → X` with discrete
cofactor `cTilde : X → ℝ` if `p (φ x) = cTilde x * p x` for all `x ∈ s`. -/
def IsDiscreteSecondIntegralOn (s : Set X) (φ : X → X) (p cTilde : X → ℝ) : Prop :=
  ∀ x ∈ s, p (φ x) = cTilde x * p x
/-- Definitional unfolding of `NumericalAnalysis.IsDiscreteSecondIntegralOn`. -/
lemma isDiscreteSecondIntegralOn_def (s : Set X) (φ : X → X) (p cTilde : X → ℝ) :
    IsDiscreteSecondIntegralOn s φ p cTilde = ∀ x ∈ s, p (φ x) = cTilde x * p x := rfl
/-- Characterization of `NumericalAnalysis.IsDiscreteSecondIntegralOn`. -/
@[simp, grind =] lemma isDiscreteSecondIntegralOn_iff {s : Set X} {φ : X → X} {p cTilde : X → ℝ} :
    IsDiscreteSecondIntegralOn s φ p cTilde ↔ ∀ x ∈ s, p (φ x) = cTilde x * p x := Iff.rfl

/-- A function `H` is a discrete first integral of `φ` if and only if it is a discrete second
integral of `φ` with unit discrete cofactor `fun _ ↦ 1`. -/
theorem isDiscreteFirstIntegral_iff_isDiscreteSecondIntegral_one {φ : X → X} {H : X → ℝ} :
    IsDiscreteFirstIntegral φ H ↔ IsDiscreteSecondIntegral φ H (fun _ ↦ 1) := by simp

/-- A function `H` is a discrete first integral of `φ` on `s` if and only if it is a discrete
second integral of `φ` on `s` with unit discrete cofactor `fun _ ↦ 1`. -/
theorem isDiscreteFirstIntegralOn_iff_isDiscreteSecondIntegralOn_one {s : Set X} {φ : X → X}
    {H : X → ℝ} :
    IsDiscreteFirstIntegralOn s φ H ↔ IsDiscreteSecondIntegralOn s φ H (fun _ ↦ 1) := by simp

/-- Every global discrete first integral restricts to `IsDiscreteFirstIntegralOn s`. -/
theorem IsDiscreteFirstIntegral.isDiscreteFirstIntegralOn {φ : X → X} {H : X → ℝ}
    (hH : IsDiscreteFirstIntegral φ H) (s : Set X) : IsDiscreteFirstIntegralOn s φ H :=
  fun x _ ↦ hH x

/-- Every global discrete second integral restricts to `IsDiscreteSecondIntegralOn s`. -/
theorem IsDiscreteSecondIntegral.isDiscreteSecondIntegralOn {φ : X → X} {p cTilde : X → ℝ}
    (hp : IsDiscreteSecondIntegral φ p cTilde) (s : Set X) :
    IsDiscreteSecondIntegralOn s φ p cTilde := fun x _ ↦ hp x

/-- Iterated invariance `H (φ^[k] x) = H x` of a discrete first integral. -/
theorem IsDiscreteFirstIntegral.iterate {φ : X → X} {H : X → ℝ}
    (hH : IsDiscreteFirstIntegral φ H) (k : ℕ) (x : X) : H (φ^[k] x) = H x := by
  induction k with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', hH, ih]

/-- Zero-level-set invariance of a discrete second integral under one application of `φ`. -/
theorem IsDiscreteSecondIntegral.map_eq_zero {φ : X → X} {p cTilde : X → ℝ}
    (hp : IsDiscreteSecondIntegral φ p cTilde) {x : X} (hx : p x = 0) : p (φ x) = 0 := by
  rw [hp x, hx, mul_zero]

/-- Iterated zero-level-set invariance `p (φ^[k] x) = 0` for any discrete second integral starting
at `p x = 0`. -/
theorem IsDiscreteSecondIntegral.iterate_eq_zero {φ : X → X} {p cTilde : X → ℝ}
    (hp : IsDiscreteSecondIntegral φ p cTilde) (k : ℕ) {x : X} (hx : p x = 0) :
    p (φ^[k] x) = 0 := by
  induction k with
  | zero => exact hx
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact hp.map_eq_zero ih

/-- Iterated geometric evolution `p (φ^[k] x) = c ^ k * p x` for a discrete second integral with
constant cofactor `c`. -/
theorem IsDiscreteSecondIntegral.iterate_const_cofactor {φ : X → X} {p : X → ℝ} {c : ℝ}
    (hp : IsDiscreteSecondIntegral φ p (fun _ ↦ c)) (k : ℕ) (x : X) :
    p (φ^[k] x) = c ^ k * p x := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', hp, ih, pow_succ', mul_assoc]

/-- Product rule for discrete second integrals: `p₁ * p₂` has discrete cofactor
`cTilde₁ * cTilde₂`. -/
theorem IsDiscreteSecondIntegral.mul {φ : X → X} {p₁ cTilde₁ p₂ cTilde₂ : X → ℝ}
    (hp₁ : IsDiscreteSecondIntegral φ p₁ cTilde₁) (hp₂ : IsDiscreteSecondIntegral φ p₂ cTilde₂) :
    IsDiscreteSecondIntegral φ (fun x ↦ p₁ x * p₂ x) (fun x ↦ cTilde₁ x * cTilde₂ x) := fun x ↦ by
  dsimp only
  rw [hp₁ x, hp₂ x]
  ring

/-- Nonvanishing preservation: if `cTilde x ≠ 0` and `p x ≠ 0`, then `p (φ x) ≠ 0`. -/
theorem IsDiscreteSecondIntegral.map_ne_zero {φ : X → X} {p cTilde : X → ℝ}
    (hp : IsDiscreteSecondIntegral φ p cTilde) {x : X} (hc : cTilde x ≠ 0) (hpx : p x ≠ 0) :
    p (φ x) ≠ 0 := by
  rw [hp x]
  exact mul_ne_zero hc hpx

/-- Quotient preservation at `x` for two discrete second integrals with equal discrete cofactors
`cTilde₁ = cTilde₂` when `cTilde₁ x ≠ 0` and `p₂ x ≠ 0`, preserving denominator nonvanishing
`p₂ (φ x) ≠ 0` and the ratio `p₁ (φ x) / p₂ (φ x) = p₁ x / p₂ x`. -/
theorem IsDiscreteSecondIntegral.ne_zero_and_div_eq {φ : X → X}
    {p₁ cTilde₁ p₂ cTilde₂ : X → ℝ}
    (hp₁ : IsDiscreteSecondIntegral φ p₁ cTilde₁)
    (hp₂ : IsDiscreteSecondIntegral φ p₂ cTilde₂)
    (hc_eq : cTilde₁ = cTilde₂) {x : X} (hc : cTilde₁ x ≠ 0) (hp₂x : p₂ x ≠ 0) :
    p₂ (φ x) ≠ 0 ∧ p₁ (φ x) / p₂ (φ x) = p₁ x / p₂ x := by
  subst hc_eq
  exact ⟨hp₂.map_ne_zero hc hp₂x, by rw [hp₁ x, hp₂ x, mul_div_mul_left _ _ hc]⟩

/-- When two discrete second integrals share the same discrete cofactor `cTilde₁ = cTilde₂`, their
quotient `p₁ / p₂` is a discrete first integral on `{x | cTilde₁ x ≠ 0 ∧ p₂ x ≠ 0}`. -/
theorem IsDiscreteSecondIntegral.isDiscreteFirstIntegralOn_div {φ : X → X}
    {p₁ cTilde₁ p₂ cTilde₂ : X → ℝ}
    (hp₁ : IsDiscreteSecondIntegral φ p₁ cTilde₁)
    (hp₂ : IsDiscreteSecondIntegral φ p₂ cTilde₂) (hc_eq : cTilde₁ = cTilde₂) :
    IsDiscreteFirstIntegralOn {x | cTilde₁ x ≠ 0 ∧ p₂ x ≠ 0} φ (fun x ↦ p₁ x / p₂ x) :=
  fun _ hx ↦ (hp₁.ne_zero_and_div_eq hp₂ hc_eq hx.1 hx.2).2

end DiscreteIntegrals

/-! ### Affine Forms on `Fin n → ℝ` and Planar Benchmark Witnesses -/

section AffineForms
variable {n : ℕ}

/-- The real affine scalar form `x ↦ p ⬝ᵥ x + r` on `Fin n → ℝ`. -/
def affineForm (p : Fin n → ℝ) (r : ℝ) (x : Fin n → ℝ) : ℝ := dotProduct p x + r
/-- Definitional unfolding of `NumericalAnalysis.affineForm`. -/
lemma affineForm_def (p : Fin n → ℝ) (r : ℝ) :
    affineForm p r = fun x ↦ dotProduct p x + r := rfl
/-- Pointwise evaluation of `NumericalAnalysis.affineForm`. -/
@[simp, grind =] lemma affineForm_apply (p : Fin n → ℝ) (r : ℝ) (x : Fin n → ℝ) :
    affineForm p r x = dotProduct p x + r := rfl
/-- With zero constant offset `r = 0`, `affineForm p 0 x` reduces to `dotProduct p x`. -/
lemma affineForm_zero_right (p : Fin n → ℝ) (x : Fin n → ℝ) :
    affineForm p 0 x = dotProduct p x := add_zero _

/-- Exact Fréchet derivative of `affineForm p r` at `x : Fin n → ℝ` as a linear combination of
coordinate projections. -/
theorem hasFDerivAt_affineForm (p : Fin n → ℝ) (r : ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (affineForm p r)
      (∑ i : Fin n, p i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
  have hlin : HasFDerivAt (fun y : Fin n → ℝ ↦ ∑ i : Fin n, p i * y i)
      (∑ i : Fin n, p i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (hasFDerivAt_apply i x).const_smul (p i)
  exact hlin.add_const r

/-- Every affine form `affineForm p r` on `Fin n → ℝ` is differentiable over `ℝ`. -/
theorem differentiable_affineForm (p : Fin n → ℝ) (r : ℝ) :
    Differentiable ℝ (affineForm p r) :=
  fun x ↦ (hasFDerivAt_affineForm p r x).differentiableAt

/-- Directional evaluation of `fderiv ℝ (affineForm p r) x` on `v : Fin n → ℝ` equals
`dotProduct p v`. -/
@[simp, grind =] theorem fderiv_affineForm_apply (p : Fin n → ℝ) (r : ℝ) (x v : Fin n → ℝ) :
    fderiv ℝ (affineForm p r) x v = dotProduct p v := by
  rw [(hasFDerivAt_affineForm p r x).fderiv]
  simp [dotProduct]

/-- An affine form `affineForm p r` is a second integral of `f` with cofactor `c` if and only if
`p ⬝ᵥ f x = c x * affineForm p r x` for every `x : Fin n → ℝ`. -/
@[simp, grind =] theorem isSecondIntegral_affineForm_iff {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {p : Fin n → ℝ} {r : ℝ} {c : (Fin n → ℝ) → ℝ} :
    IsSecondIntegral f (affineForm p r) c ↔
      ∀ x : Fin n → ℝ, dotProduct p (f x) = c x * affineForm p r x := by
  rw [isSecondIntegral_iff]
  refine ⟨fun h x ↦ ?_, fun h ↦ ⟨differentiable_affineForm p r, fun x ↦ ?_⟩⟩
  · have hx := h.2 x
    rwa [fderiv_affineForm_apply] at hx
  · rw [fderiv_affineForm_apply]
    exact h x

/-- A homogeneous linear form `fun x ↦ dotProduct p x` is a second integral of `f` with cofactor
`c` if and only if `p ⬝ᵥ f x = c x * (p ⬝ᵥ x)` for every `x : Fin n → ℝ`. -/
@[simp, grind =] theorem isSecondIntegral_dotProduct_iff {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {p : Fin n → ℝ} {c : (Fin n → ℝ) → ℝ} :
    IsSecondIntegral f (fun x ↦ dotProduct p x) c ↔
      ∀ x : Fin n → ℝ, dotProduct p (f x) = c x * dotProduct p x := by
  have heq : (fun x : Fin n → ℝ ↦ dotProduct p x) = affineForm p 0 := by
    ext x
    simp
  rw [heq, isSecondIntegral_affineForm_iff]
  simp

/-- Planar Lotka–Volterra separation witness: for `f(x₀, x₁) = (x₀(x₀ - x₁), x₁(x₀ - x₁))` on
`Fin 2 → ℝ`, the coordinate form `x₀` is a nontrivial second integral with nonconstant cofactor
`x₀ - x₁`, whereas `x₀ + 1` fails to be a second integral for every candidate cofactor `c`. -/
theorem exists_isSecondIntegral_and_not :
    ∃ f : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      (∃ p c : (Fin 2 → ℝ) → ℝ, p ≠ 0 ∧ c ≠ 0 ∧ IsSecondIntegral f p c) ∧
      ∃ q : (Fin 2 → ℝ) → ℝ, ∀ c : (Fin 2 → ℝ) → ℝ, ¬ IsSecondIntegral f q c := by
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 0 * (x 0 - x 1), x 1 * (x 0 - x 1)]
  refine ⟨f, ⟨affineForm ![1, 0] 0, fun x ↦ x 0 - x 1, ?_, ?_, ?_⟩, affineForm ![1, 0] 1, ?_⟩
  · intro hp0
    have h1 := congrFun hp0 ![1, 0]
    norm_num [affineForm, dotProduct, Fin.sum_univ_two] at h1
  · intro hc0
    have h1 := congrFun hc0 ![1, 0]
    norm_num at h1
  · rw [isSecondIntegral_affineForm_iff]
    intro x
    simp [f, dotProduct, Fin.sum_univ_two]
    ring
  · intro c hq
    rw [isSecondIntegral_affineForm_iff] at hq
    have hbad := hq ![-1, -2]
    norm_num [f, dotProduct, Fin.sum_univ_two] at hbad

end AffineForms

/-! ### Algebraic Lie Derivatives and Multivariate Darboux Polynomials -/

section CommRing
variable {K : Type*} [CommRing K] {n : ℕ}

/-- Algebraic Lie derivative `L_f(p) = ∑ i, f_i * ∂p/∂x_i` of `p : MvPolynomial (Fin n) K` along a
polynomial vector field `f : Fin n → MvPolynomial (Fin n) K`, recalling canonical
`MvPolynomial.vectorFieldDeriv`. -/
noncomputable abbrev lieDeriv (f : Fin n → MvPolynomial (Fin n) K)
    (p : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  PaperLib.MvPolynomial.vectorFieldDeriv f p
/-- Definitional unfolding of `lieDeriv`. -/
lemma lieDeriv_def (f : Fin n → MvPolynomial (Fin n) K) (p : MvPolynomial (Fin n) K) :
    lieDeriv f p = ∑ i : Fin n, f i * pderiv i p :=
  PaperLib.MvPolynomial.vectorFieldDeriv_apply f p
/-- Explicit sum formula for `lieDeriv`. -/
lemma lieDeriv_apply (f : Fin n → MvPolynomial (Fin n) K)
    (p : MvPolynomial (Fin n) K) : lieDeriv f p = ∑ i : Fin n, f i * pderiv i p :=
  PaperLib.MvPolynomial.vectorFieldDeriv_apply f p
/-- The algebraic Lie derivative of any constant polynomial `C a` vanishes. -/
theorem lieDeriv_C (f : Fin n → MvPolynomial (Fin n) K) (a : K) :
    lieDeriv f (C a) = 0 := PaperLib.MvPolynomial.vectorFieldDeriv_C f a
/-- The algebraic Lie derivative of `0` vanishes. -/
theorem lieDeriv_zero (f : Fin n → MvPolynomial (Fin n) K) :
    lieDeriv f 0 = 0 := map_zero (PaperLib.MvPolynomial.vectorFieldDeriv f)
/-- The algebraic Lie derivative of `1` vanishes. -/
theorem lieDeriv_one (f : Fin n → MvPolynomial (Fin n) K) :
    lieDeriv f 1 = 0 := PaperLib.MvPolynomial.vectorFieldDeriv_one f
/-- The algebraic Lie derivative of the `i`-th coordinate variable `X i` equals `f i`. -/
theorem lieDeriv_X (f : Fin n → MvPolynomial (Fin n) K) (i : Fin n) :
    lieDeriv f (X i) = f i := PaperLib.MvPolynomial.vectorFieldDeriv_X f i
/-- Additivity of `lieDeriv` in the polynomial argument. -/
theorem lieDeriv_add (f : Fin n → MvPolynomial (Fin n) K)
    (p q : MvPolynomial (Fin n) K) :
    lieDeriv f (p + q) = lieDeriv f p + lieDeriv f q :=
  map_add (PaperLib.MvPolynomial.vectorFieldDeriv f) p q
/-- Negation equivariance of `lieDeriv`. -/
theorem lieDeriv_neg (f : Fin n → MvPolynomial (Fin n) K)
    (p : MvPolynomial (Fin n) K) : lieDeriv f (-p) = -lieDeriv f p :=
  map_neg (PaperLib.MvPolynomial.vectorFieldDeriv f) p
/-- Subtraction linearity of `lieDeriv`. -/
theorem lieDeriv_sub (f : Fin n → MvPolynomial (Fin n) K)
    (p q : MvPolynomial (Fin n) K) :
    lieDeriv f (p - q) = lieDeriv f p - lieDeriv f q :=
  map_sub (PaperLib.MvPolynomial.vectorFieldDeriv f) p q
/-- Scalar-multiplication linearity of `lieDeriv`. -/
theorem lieDeriv_smul (f : Fin n → MvPolynomial (Fin n) K) (a : K)
    (p : MvPolynomial (Fin n) K) : lieDeriv f (a • p) = a • lieDeriv f p :=
  Derivation.map_smul (PaperLib.MvPolynomial.vectorFieldDeriv f) a p
/-- Leibniz product rule for `lieDeriv`. -/
theorem lieDeriv_mul (f : Fin n → MvPolynomial (Fin n) K)
    (p q : MvPolynomial (Fin n) K) :
    lieDeriv f (p * q) = lieDeriv f p * q + p * lieDeriv f q :=
  PaperLib.MvPolynomial.vectorFieldDeriv_mul f p q
/-- Pointwise evaluation of `lieDeriv` at `x : Fin n → K`. -/
theorem eval_lieDeriv (f : Fin n → MvPolynomial (Fin n) K) (p : MvPolynomial (Fin n) K)
    (x : Fin n → K) :
    eval x (lieDeriv f p) = ∑ i : Fin n, eval x (f i) * eval x (pderiv i p) :=
  PaperLib.MvPolynomial.eval_vectorFieldDeriv f p x
/-- Action of the polynomial Jacobian matrix `jacobianMatrix g` on a vector field `f` recovers the
componentwise algebraic Lie derivatives `lieDeriv f (g j)`. -/
@[simp, grind =] theorem jacobianMatrix_mulVec_apply {m : ℕ}
    (g : Fin m → MvPolynomial (Fin n) K) (f : Fin n → MvPolynomial (Fin n) K) (j : Fin m) :
    (jacobianMatrix g *ᵥ f) j = lieDeriv f (g j) := by
  simp only [Matrix.mulVec, dotProduct, jacobianMatrix_apply, lieDeriv_def]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- A polynomial `p` is an algebraic *Darboux polynomial* of a polynomial vector field `f` with
cofactor `c` if `lieDeriv f p = c * p`, recalling canonical `MvPolynomial.IsDarbouxPoly`. -/
abbrev IsDarbouxPolynomial (f : Fin n → MvPolynomial (Fin n) K)
    (p c : MvPolynomial (Fin n) K) : Prop := PaperLib.MvPolynomial.IsDarbouxPoly f p c
/-- Definitional unfolding of `IsDarbouxPolynomial`. -/
lemma isDarbouxPolynomial_def (f : Fin n → MvPolynomial (Fin n) K)
    (p c : MvPolynomial (Fin n) K) : IsDarbouxPolynomial f p c = (lieDeriv f p = c * p) :=
  PaperLib.MvPolynomial.isDarbouxPoly_def f p c
/-- Characterization of `IsDarbouxPolynomial`. -/
lemma isDarbouxPolynomial_iff {f : Fin n → MvPolynomial (Fin n) K}
    {p c : MvPolynomial (Fin n) K} : IsDarbouxPolynomial f p c ↔ lieDeriv f p = c * p :=
  PaperLib.MvPolynomial.isDarbouxPoly_iff f p c
/-- Product rule for algebraic Darboux polynomials: the product `p₁ * p₂` has cofactor `c₁ + c₂`. -/
theorem IsDarbouxPolynomial.mul {f : Fin n → MvPolynomial (Fin n) K}
    {p₁ c₁ p₂ c₂ : MvPolynomial (Fin n) K}
    (hp₁ : IsDarbouxPolynomial f p₁ c₁) (hp₂ : IsDarbouxPolynomial f p₂ c₂) :
    IsDarbouxPolynomial f (p₁ * p₂) (c₁ + c₂) := by
  rw [isDarbouxPolynomial_iff, lieDeriv_mul, isDarbouxPolynomial_iff.mp hp₁,
    isDarbouxPolynomial_iff.mp hp₂]
  ring

/-- A polynomial `p` is a *discrete Darboux polynomial* of a polynomial map `φ` with discrete
cofactor `cTilde` if `aeval φ p = cTilde * p`. -/
def IsDiscreteDarbouxPolynomial (φ : Fin n → MvPolynomial (Fin n) K)
    (p cTilde : MvPolynomial (Fin n) K) : Prop := aeval φ p = cTilde * p
/-- Definitional unfolding of `IsDiscreteDarbouxPolynomial`. -/
lemma isDiscreteDarbouxPolynomial_def (φ : Fin n → MvPolynomial (Fin n) K)
    (p cTilde : MvPolynomial (Fin n) K) :
    IsDiscreteDarbouxPolynomial φ p cTilde = (aeval φ p = cTilde * p) := rfl
/-- Characterization of `IsDiscreteDarbouxPolynomial`. -/
@[simp, grind =] lemma isDiscreteDarbouxPolynomial_iff {φ : Fin n → MvPolynomial (Fin n) K}
    {p cTilde : MvPolynomial (Fin n) K} :
    IsDiscreteDarbouxPolynomial φ p cTilde ↔ aeval φ p = cTilde * p := Iff.rfl

/-- Product rule for discrete Darboux polynomials: `p₁ * p₂` has discrete cofactor
`cTilde₁ * cTilde₂`. -/
theorem IsDiscreteDarbouxPolynomial.mul {φ : Fin n → MvPolynomial (Fin n) K}
    {p₁ cTilde₁ p₂ cTilde₂ : MvPolynomial (Fin n) K}
    (hp₁ : IsDiscreteDarbouxPolynomial φ p₁ cTilde₁)
    (hp₂ : IsDiscreteDarbouxPolynomial φ p₂ cTilde₂) :
    IsDiscreteDarbouxPolynomial φ (p₁ * p₂) (cTilde₁ * cTilde₂) := by
  rw [isDiscreteDarbouxPolynomial_iff, map_mul, hp₁, hp₂]
  ring

end CommRing

section RealBridge
variable {n : ℕ}

/-- Over `ℝ`, `p` is an algebraic Darboux polynomial of `f` with cofactor `c` if and only if its
polynomial evaluation `x ↦ eval x p` is an analytic second integral of `x ↦ fun i ↦ eval x (f i)`
with cofactor `x ↦ eval x c`. -/
theorem isDarbouxPolynomial_iff_isSecondIntegral
    {f : Fin n → MvPolynomial (Fin n) ℝ} {p c : MvPolynomial (Fin n) ℝ} :
    IsDarbouxPolynomial f p c ↔
      IsSecondIntegral
        (fun x i ↦ eval x (f i)) (fun x ↦ eval x p) (fun x ↦ eval x c) := by
  rw [isDarbouxPolynomial_iff, MvPolynomial.funext_iff, isSecondIntegral_iff]
  have hdiff : Differentiable ℝ (fun x : Fin n → ℝ ↦ eval x p) :=
    fun x ↦ (p.hasFDerivAt_eval x).differentiableAt
  have hfderiv : ∀ x : Fin n → ℝ,
      fderiv ℝ (fun y : Fin n → ℝ ↦ eval y p) x (fun i ↦ eval x (f i)) =
        eval x (lieDeriv f p) := fun x ↦ by
    rw [(p.hasFDerivAt_eval x).fderiv, eval_lieDeriv]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  refine ⟨fun h ↦ ⟨hdiff, fun x ↦ ?_⟩, fun h x ↦ ?_⟩
  · rw [hfderiv x, h x, map_mul]
  · have hx := h.2 x
    rwa [hfderiv x, ← map_mul] at hx

/-- Over `ℝ`, `p` is a discrete Darboux polynomial of `φ` with cofactor `cTilde` if and only if
`x ↦ eval x p` is a discrete second integral of `x ↦ fun i ↦ eval x (φ i)` with cofactor
`x ↦ eval x cTilde`. -/
theorem isDiscreteDarbouxPolynomial_iff_isDiscreteSecondIntegral
    {φ : Fin n → MvPolynomial (Fin n) ℝ} {p cTilde : MvPolynomial (Fin n) ℝ} :
    IsDiscreteDarbouxPolynomial φ p cTilde ↔
      IsDiscreteSecondIntegral
        (fun x i ↦ eval x (φ i)) (fun x ↦ eval x p) (fun x ↦ eval x cTilde) := by
  rw [isDiscreteDarbouxPolynomial_iff, MvPolynomial.funext_iff,
    isDiscreteSecondIntegral_iff]
  refine forall_congr' fun x ↦ ?_
  have heval : eval x (aeval φ p) = eval (fun i ↦ eval x (φ i)) p := by
    rw [aeval_eq_bind₁, ← aeval_eq_eval, aeval_bind₁]
    rfl
  rw [heval, map_mul]

end RealBridge

/-! ### Runge–Kutta Discrete Affine Cofactor Pencil and Stability Polynomials -/

section DiscreteCofactor
variable {s : ℕ}

/-- The `s × s` real stage cofactor pencil `I_s - h • (A * diag(cVals))` governing stage
elimination of an affine second integral at step size `h` and stage cofactor values `cVals`. -/
def discreteCofactorPencil (T : ButcherTableau s) (h : ℝ) (cVals : Fin s → ℝ) :
    Matrix (Fin s) (Fin s) ℝ := 1 - h • (T.matrix * Matrix.diagonal cVals)
/-- Definitional unfolding of `discreteCofactorPencil`. -/
lemma discreteCofactorPencil_def (T : ButcherTableau s) (h : ℝ) (cVals : Fin s → ℝ) :
    discreteCofactorPencil T h cVals = 1 - h • (T.matrix * Matrix.diagonal cVals) := rfl
/-- Entrywise evaluation of `discreteCofactorPencil`. -/
@[simp, grind =] lemma discreteCofactorPencil_apply (T : ButcherTableau s) (h : ℝ)
    (cVals : Fin s → ℝ) (i j : Fin s) :
    discreteCofactorPencil T h cVals i j =
      (1 : Matrix (Fin s) (Fin s) ℝ) i j - h * (T.matrix i j * cVals j) := by
  simp [discreteCofactorPencil_def, Matrix.mul_diagonal]
/-- At step size `h = 0`, `discreteCofactorPencil` equals the identity matrix `1`. -/
@[simp, grind =] theorem discreteCofactorPencil_zero (T : ButcherTableau s)
    (cVals : Fin s → ℝ) : discreteCofactorPencil T 0 cVals = 1 := by
  simp [discreteCofactorPencil_def]

/-- For constant stage cofactor `fun _ ↦ lam`, `discreteCofactorPencil` simplifies to the real
stability pencil `1 - (h * lam) • T.matrix`. -/
theorem discreteCofactorPencil_const (T : ButcherTableau s) (h lam : ℝ) :
    discreteCofactorPencil T h (fun _ ↦ lam) = 1 - (h * lam) • T.matrix := by
  ext i j
  simp [discreteCofactorPencil_apply]
  ring

/-- For an explicit Butcher tableau, `discreteCofactorPencil h cVals` is unit lower-triangular and
therefore has determinant `1` for all `h` and `cVals`. -/
theorem det_discreteCofactorPencil_of_isExplicit {T : ButcherTableau s} (hT : T.IsExplicit)
    (h : ℝ) (cVals : Fin s → ℝ) :
    (discreteCofactorPencil T h cVals).det = 1 := by
  have hlow : (discreteCofactorPencil T h cVals).IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := hij
    rw [discreteCofactorPencil_apply, Matrix.one_apply_ne hij'.ne, hT i j hij'.le]
    ring
  rw [Matrix.det_of_isLowerTriangular _ hlow]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [discreteCofactorPencil_apply, Matrix.one_apply_eq, hT i i le_rfl]
  ring

/-- The Runge–Kutta discrete affine cofactor
`1 + h * bᵀ D_c (I_s - h A D_c)⁻¹ 1` associated with step size `h` and stage cofactor values
`cVals`. -/
noncomputable def discreteAffineCofactor (T : ButcherTableau s) (h : ℝ) (cVals : Fin s → ℝ) : ℝ :=
  1 + h * dotProduct T.weights
    (Matrix.diagonal cVals *ᵥ ((discreteCofactorPencil T h cVals)⁻¹ *ᵥ 1))

/-- Definitional unfolding of `discreteAffineCofactor`. -/
lemma discreteAffineCofactor_def (T : ButcherTableau s) (h : ℝ) (cVals : Fin s → ℝ) :
    discreteAffineCofactor T h cVals =
      1 + h * dotProduct T.weights
        (Matrix.diagonal cVals *ᵥ ((discreteCofactorPencil T h cVals)⁻¹ *ᵥ 1)) := rfl

/-- Equivalent `dotProduct (T.weights * cVals)` expression for `discreteAffineCofactor`. -/
theorem discreteAffineCofactor_eq_dotProduct_mul (T : ButcherTableau s) (h : ℝ)
    (cVals : Fin s → ℝ) :
    discreteAffineCofactor T h cVals =
      1 + h * dotProduct (T.weights * cVals) ((discreteCofactorPencil T h cVals)⁻¹ *ᵥ 1) := by
  rw [discreteAffineCofactor_def]
  congr 2
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- At step size `h = 0`, `discreteAffineCofactor` equals `1`. -/
@[simp, grind =] theorem discreteAffineCofactor_zero (T : ButcherTableau s)
    (cVals : Fin s → ℝ) :
    discreteAffineCofactor T 0 cVals = 1 := by
  simp [discreteAffineCofactor_def]

/-- For constant stage cofactor `fun _ ↦ lam`, `discreteAffineCofactor` reduces to
`1 + (h * lam) * bᵀ (1 - (h * lam) A)⁻¹ 1`. -/
theorem discreteAffineCofactor_const (T : ButcherTableau s) (h lam : ℝ) :
    discreteAffineCofactor T h (fun _ ↦ lam) =
      1 + (h * lam) * dotProduct T.weights ((1 - (h * lam) • T.matrix)⁻¹ *ᵥ 1) := by
  rw [discreteAffineCofactor_eq_dotProduct_mul, discreteCofactorPencil_const]
  have hmul : T.weights * (fun _ : Fin s ↦ lam) = lam • T.weights := by
    ext i
    simp [mul_comm]
  rw [hmul, smul_dotProduct, smul_eq_mul, ← mul_assoc]

private lemma mapMatrix_ofReal_realPencil (T : ButcherTableau s) (r : ℝ) :
    Complex.ofRealHom.mapMatrix (1 - r • T.matrix) = T.stabilityPencil (r : ℂ) := by
  ext i j
  simp [stabilityPencil_apply, Matrix.one_apply, apply_ite]

/-- If `1 - (h * lam) • T.matrix` has invertible real determinant, then the complex stability
pencil `T.stabilityPencil ((h * lam : ℝ) : ℂ)` has nonzero determinant. -/
theorem det_stabilityPencil_ofReal_ne_zero (T : ButcherTableau s) {h lam : ℝ}
    (hu : IsUnit (1 - (h * lam) • T.matrix).det) :
    (T.stabilityPencil ((h * lam : ℝ) : ℂ)).det ≠ 0 := by
  rw [← mapMatrix_ofReal_realPencil T (h * lam), ← RingHom.map_det]
  exact Complex.ofReal_ne_zero.mpr hu.ne_zero

/-- Constant-cofactor bridge: whenever `IsUnit (1 - (h * lam) • T.matrix).det`, the complex
stability function `T.stabilityFunction` at `h * lam` equals the cast of
`discreteAffineCofactor T h (fun _ ↦ lam)`. -/
theorem stabilityFunction_ofReal_eq_discreteAffineCofactor (T : ButcherTableau s) {h lam : ℝ}
    (hu : IsUnit (1 - (h * lam) • T.matrix).det) :
    T.stabilityFunction ((h * lam : ℝ) : ℂ) =
      ((discreteAffineCofactor T h (fun _ ↦ lam) : ℝ) : ℂ) := by
  have hdet_ne : (T.stabilityPencil ((h * lam : ℝ) : ℂ)).det ≠ 0 :=
    det_stabilityPencil_ofReal_ne_zero T hu
  let P : Matrix (Fin s) (Fin s) ℝ := 1 - (h * lam) • T.matrix
  have hP_map : Complex.ofRealHom.mapMatrix P = T.stabilityPencil ((h * lam : ℝ) : ℂ) :=
    mapMatrix_ofReal_realPencil T (h * lam)
  have hinv : (T.stabilityPencil ((h * lam : ℝ) : ℂ))⁻¹ = Complex.ofRealHom.mapMatrix P⁻¹ := by
    rw [← hP_map]
    refine Matrix.inv_eq_right_inv ?_
    rw [← map_mul, Matrix.mul_nonsing_inv P hu, map_one]
  rw [T.stabilityFunction_of_det_ne_zero hdet_ne, discreteAffineCofactor_const, hinv]
  simp only [P, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, dotProduct,
    complexWeights_apply, Matrix.mulVec, RingHom.mapMatrix_apply, Matrix.map_apply,
    Complex.ofRealHom_eq_coe, Pi.one_apply, mul_one, Complex.ofReal_sum]

/-- Real-part specialization of `stabilityFunction_ofReal_eq_discreteAffineCofactor`: whenever
`IsUnit (1 - (h * lam) • T.matrix).det`, `(T.stabilityFunction (h * lam)).re` equals
`discreteAffineCofactor T h (fun _ ↦ lam)`. -/
theorem re_stabilityFunction_ofReal_eq_discreteAffineCofactor (T : ButcherTableau s) {h lam : ℝ}
    (hu : IsUnit (1 - (h * lam) • T.matrix).det) :
    (T.stabilityFunction ((h * lam : ℝ) : ℂ)).re =
      discreteAffineCofactor T h (fun _ ↦ lam) := by
  rw [stabilityFunction_ofReal_eq_discreteAffineCofactor T hu, Complex.ofReal_re]

end DiscreteCofactor

/-! ### Real Stability Polynomials and Matrix Stability Function -/

section StabilityPolynomials
variable {s m : ℕ}

/-- The real stability denominator polynomial `Q_T(X) = det(I_s - X • A)` in `Polynomial ℝ`. -/
noncomputable def stabilityDenom (T : ButcherTableau s) : Polynomial ℝ :=
  (1 - (Polynomial.X : Polynomial ℝ) • T.matrix.map Polynomial.C).det
/-- Definitional unfolding of `stabilityDenom`. -/
lemma stabilityDenom_def (T : ButcherTableau s) :
    stabilityDenom T = (1 - (Polynomial.X : Polynomial ℝ) • T.matrix.map Polynomial.C).det := rfl

/-- The real stability numerator polynomial `P_T(X) = det(I_s - X • A + X • (1 bᵀ))` in
`Polynomial ℝ`. -/
noncomputable def stabilityNum (T : ButcherTableau s) : Polynomial ℝ :=
  (1 - (Polynomial.X : Polynomial ℝ) • T.matrix.map Polynomial.C +
    (Polynomial.X : Polynomial ℝ) • (Matrix.vecMulVec 1 T.weights).map Polynomial.C).det
/-- Definitional unfolding of `stabilityNum`. -/
lemma stabilityNum_def (T : ButcherTableau s) :
    stabilityNum T =
      (1 - (Polynomial.X : Polynomial ℝ) • T.matrix.map Polynomial.C +
        (Polynomial.X : Polynomial ℝ) • (Matrix.vecMulVec 1 T.weights).map Polynomial.C).det := rfl

/-- Algebra evaluation of `stabilityDenom T` at any `a : A` in a commutative `ℝ`-algebra `A`. -/
theorem aeval_stabilityDenom {A : Type*} [CommRing A] [Algebra ℝ A] (T : ButcherTableau s)
    (a : A) :
    Polynomial.aeval a (stabilityDenom T) =
      (1 - a • T.matrix.map (algebraMap ℝ A)).det := by
  rw [stabilityDenom_def, ← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.one_apply, apply_ite]
  ring

/-- Algebra evaluation of `stabilityNum T` at any `a : A` in a commutative `ℝ`-algebra `A`. -/
theorem aeval_stabilityNum {A : Type*} [CommRing A] [Algebra ℝ A] (T : ButcherTableau s)
    (a : A) :
    Polynomial.aeval a (stabilityNum T) =
      (1 - a • T.matrix.map (algebraMap ℝ A) +
        a • (Matrix.vecMulVec 1 T.weights).map (algebraMap ℝ A)).det := by
  rw [stabilityNum_def, ← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.one_apply, apply_ite]
  ring

/-- At `0 : ℝ`, the stability denominator polynomial evaluates to `1`. -/
@[simp, grind =] theorem eval_zero_stabilityDenom (T : ButcherTableau s) :
    (stabilityDenom T).eval 0 = 1 := by
  have h0 := aeval_stabilityDenom T (0 : ℝ)
  rwa [Polynomial.coe_aeval_eq_eval, zero_smul, sub_zero, Matrix.det_one] at h0

/-- At `0 : ℝ`, the stability numerator polynomial evaluates to `1`. -/
@[simp, grind =] theorem eval_zero_stabilityNum (T : ButcherTableau s) :
    (stabilityNum T).eval 0 = 1 := by
  have h0 := aeval_stabilityNum T (0 : ℝ)
  rwa [Polynomial.coe_aeval_eq_eval, zero_smul, zero_smul, sub_zero, add_zero, Matrix.det_one] at h0

/-- The stability denominator polynomial `stabilityDenom T` is nonzero. -/
theorem stabilityDenom_ne_zero (T : ButcherTableau s) : stabilityDenom T ≠ 0 := by
  intro h0
  have h1 := eval_zero_stabilityDenom T
  rw [h0, Polynomial.eval_zero] at h1
  exact zero_ne_one h1

/-- For any explicit Butcher tableau (`T.matrix i j = 0` whenever `i ≤ j`), the stability
denominator polynomial `stabilityDenom T` is identically `1`. -/
theorem stabilityDenom_of_isExplicit {T : ButcherTableau s} (hT : T.IsExplicit) :
    stabilityDenom T = 1 := by
  rw [stabilityDenom_def]
  have hlow : (1 - (Polynomial.X : Polynomial ℝ) • T.matrix.map Polynomial.C).IsLowerTriangular :=
    fun i j hij ↦ by
      have hij' : i < j := hij
      simp [Matrix.one_apply_ne hij'.ne, hT i j hij'.le]
  rw [Matrix.det_of_isLowerTriangular _ hlow]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp [hT i i le_rfl]

/-- The stability numerator polynomial `stabilityNum T` is nonzero. -/
theorem stabilityNum_ne_zero (T : ButcherTableau s) : stabilityNum T ≠ 0 := by
  intro h0
  have h1 := eval_zero_stabilityNum T
  rw [h0, Polynomial.eval_zero] at h1
  exact zero_ne_one h1

private lemma natDegree_det_le_of_entry_le_one (P : Matrix (Fin s) (Fin s) (Polynomial ℝ))
    (hP : ∀ i j : Fin s, (P i j).natDegree ≤ 1) : P.det.natDegree ≤ s := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  refine (Polynomial.natDegree_smul_le (Equiv.Perm.sign σ) _).trans ?_
  refine (Polynomial.natDegree_prod_le (s := Finset.univ) (f := fun i ↦ P (σ i) i)).trans ?_
  simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hP (σ i) i

private lemma natDegree_one_entry_le_one (i j : Fin s) :
    ((1 : Matrix (Fin s) (Fin s) (Polynomial ℝ)) i j).natDegree ≤ 1 := by
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma natDegree_X_mul_C_le_one (r : ℝ) :
    ((Polynomial.X : Polynomial ℝ) * Polynomial.C r).natDegree ≤ 1 :=
  (Polynomial.natDegree_mul_le).trans (by simp)

/-- The degree of `stabilityDenom T` is at most the stage count `s`. -/
theorem natDegree_stabilityDenom_le (T : ButcherTableau s) :
    (stabilityDenom T).natDegree ≤ s := by
  refine natDegree_det_le_of_entry_le_one _ fun i j ↦ ?_
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact (Polynomial.natDegree_sub_le _ _).trans
    (max_le (natDegree_one_entry_le_one i j) (natDegree_X_mul_C_le_one (T.matrix i j)))

/-- The degree of `stabilityNum T` is at most the stage count `s`. -/
theorem natDegree_stabilityNum_le (T : ButcherTableau s) :
    (stabilityNum T).natDegree ≤ s := by
  refine natDegree_det_le_of_entry_le_one _ fun i j ↦ ?_
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_sub_le _ _).trans
      (max_le (natDegree_one_entry_le_one i j) (natDegree_X_mul_C_le_one (T.matrix i j))))
      (natDegree_X_mul_C_le_one (Matrix.vecMulVec 1 T.weights i j)))

/-- Complex evaluation of `stabilityDenom T` at `z : ℂ` equals `(T.stabilityPencil z).det`. -/
@[simp, grind =] theorem aeval_complex_stabilityDenom (T : ButcherTableau s) (z : ℂ) :
    Polynomial.aeval z (stabilityDenom T) = (T.stabilityPencil z).det :=
  aeval_stabilityDenom T z

/-- Complex evaluation of `stabilityNum T` at `z : ℂ` coincides with
`(T.stabilityPencil z + z • Matrix.vecMulVec 1 T.complexWeights).det`. -/
@[simp, grind =] theorem aeval_complex_stabilityNum (T : ButcherTableau s) (z : ℂ) :
    Polynomial.aeval z (stabilityNum T) =
      (T.stabilityPencil z + z • Matrix.vecMulVec 1 T.complexWeights).det := by
  rw [aeval_stabilityNum T z]
  congr 2
  ext i j
  simp [complexWeights_apply]

/-- Rational polynomial representation of `T.stabilityFunction`: whenever
`(T.stabilityPencil z).det ≠ 0`, `R_T(z) = P_T(z) / Q_T(z)`. -/
theorem stabilityFunction_eq_aeval_div (T : ButcherTableau s) {z : ℂ}
    (hz : (T.stabilityPencil z).det ≠ 0) :
    T.stabilityFunction z =
      Polynomial.aeval z (stabilityNum T) / Polynomial.aeval z (stabilityDenom T) := by
  rw [T.stabilityFunction_eq_det_div hz, aeval_complex_stabilityNum, aeval_complex_stabilityDenom]

/-- The matrix stability function `R_T(M) = Q_T(M)⁻¹ * P_T(M)` evaluated at a square real matrix
`M : Matrix (Fin m) (Fin m) ℝ`. -/
noncomputable def matrixStabilityFunction (T : ButcherTableau s)
    (M : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (Polynomial.aeval M (stabilityDenom T))⁻¹ * Polynomial.aeval M (stabilityNum T)

/-- Definitional unfolding of `matrixStabilityFunction`. -/
lemma matrixStabilityFunction_def (T : ButcherTableau s) (M : Matrix (Fin m) (Fin m) ℝ) :
    matrixStabilityFunction T M =
      (Polynomial.aeval M (stabilityDenom T))⁻¹ * Polynomial.aeval M (stabilityNum T) := rfl

private lemma aeval_zero_matrix_eq_algebraMap (p : Polynomial ℝ) :
    Polynomial.aeval (0 : Matrix (Fin m) (Fin m) ℝ) p = algebraMap ℝ _ (p.eval 0) := by
  have hext : (Polynomial.aeval (0 : Matrix (Fin m) (Fin m) ℝ)) =
      (Algebra.ofId ℝ (Matrix (Fin m) (Fin m) ℝ)).comp (Polynomial.aeval (0 : ℝ)) := by
    ext
    simp
  simpa [Polynomial.aeval_def] using DFunLike.congr_fun hext p

/-- At the zero matrix `0`, `matrixStabilityFunction` evaluates to `1`. -/
@[simp, grind =] theorem matrixStabilityFunction_zero (T : ButcherTableau s) :
    matrixStabilityFunction T (0 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  have hone_inv : (1 : Matrix (Fin m) (Fin m) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (mul_one 1)
  rw [matrixStabilityFunction_def, aeval_zero_matrix_eq_algebraMap, aeval_zero_matrix_eq_algebraMap,
    eval_zero_stabilityDenom, eval_zero_stabilityNum, map_one, hone_inv, mul_one]

/-- Whenever `Polynomial.aeval M (stabilityDenom T)` is nonsingular (`IsUnit det`), the numerator
and denominator factors of `matrixStabilityFunction T M` commute:
`Q_T(M)⁻¹ * P_T(M) = P_T(M) * Q_T(M)⁻¹`. -/
theorem matrixStabilityFunction_eq_mul_inv (T : ButcherTableau s)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : IsUnit (Polynomial.aeval M (stabilityDenom T)).det) :
    matrixStabilityFunction T M =
      Polynomial.aeval M (stabilityNum T) * (Polynomial.aeval M (stabilityDenom T))⁻¹ := by
  let Q := Polynomial.aeval M (stabilityDenom T)
  let P := Polynomial.aeval M (stabilityNum T)
  have hQP : P * Q = Q * P := by
    dsimp only [P, Q]
    rw [← map_mul, mul_comm, map_mul]
  calc
    matrixStabilityFunction T M = Q⁻¹ * P := rfl
    _ = Q⁻¹ * P * (Q * Q⁻¹) := by rw [Matrix.mul_nonsing_inv Q hM, mul_one]
    _ = Q⁻¹ * (P * Q) * Q⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (Q⁻¹ * Q) * P * Q⁻¹ := by rw [hQP]; simp only [Matrix.mul_assoc]
    _ = P * Q⁻¹ := by rw [Matrix.nonsing_inv_mul Q hM, one_mul]

end StabilityPolynomials

end Papers.arxiv_2105_10929

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuheng Liu, Xiyue Huang, Pavlos
   Protopapas, "Residual-based error bound for physics-informed neural networks",
   arXiv:2306.03786 (v1), https://arxiv.org/abs/2306.03786v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import PaperLib.Analysis.ODE.ConstantCoeffODE.Basic
public import PaperLib.Analysis.ODE.IntegratingFactor
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Residual-Error Formulation and Integrating-Factor Operators

This module formalizes Section 2 (residual-error equations and $L^2$ physics-informed losses) and
the core Duhamel / integrating-factor operator $\mathcal{I}_\lambda$ of Section 5.1.1 in
Shuheng Liu, Xiyue Huang, and Pavlos Protopapas, *Residual-Based Error Bound for Physics-Informed
Neural Networks* (`arXiv:2306.03786v1`).

## Main declarations

* `Papers.arxiv_2306_03786.errFun`, `Papers.arxiv_2306_03786.pinnL2Loss1D`,
  `Papers.arxiv_2306_03786.pinnL2Loss2D`, `Papers.arxiv_2306_03786.pinnL2Loss1D_eq_setIntegral`,
  `Papers.arxiv_2306_03786.pinnL2Loss1D_physicsResidual`,
  `Papers.arxiv_2306_03786.pinnL2Loss2D_physicsResidual`,
  `Papers.arxiv_2306_03786.pinnL2Loss1D_le_sq_of_norm_le`: residual/error definitions and
  domain-averaged $L^2$ residuals connected to `NeuralNetwork.physicsResidual`.
* `Papers.arxiv_2306_03786.polyDiffOp_apply`, `Papers.arxiv_2306_03786.polyDiffOp_one`,
  `Papers.arxiv_2306_03786.polyDiffOp_C_mul`, `Papers.arxiv_2306_03786.polyDiffOp_const_mul`,
  `Papers.arxiv_2306_03786.polyDiffOp_mul_X`, `Papers.arxiv_2306_03786.polyDiffOp_sub_left`,
  `Papers.arxiv_2306_03786.polyDiffOp_sub`, `Papers.arxiv_2306_03786.realPolyDiffOp_apply`,
  `Papers.arxiv_2306_03786.realPolyDiffOp_C`, `Papers.arxiv_2306_03786.realPolyDiffOp_one`,
  `Papers.arxiv_2306_03786.realPolyDiffOp_X`, `Papers.arxiv_2306_03786.realPolyDiffOp_X_pow`,
  `Papers.arxiv_2306_03786.realPolyDiffOp_C_mul`,
  `Papers.arxiv_2306_03786.realPolyDiffOp_add_left`,
  `Papers.arxiv_2306_03786.realPolyDiffOp_sub_left`,
  `Papers.arxiv_2306_03786.realPolyDiffOp_add`, `Papers.arxiv_2306_03786.realPolyDiffOp_sub`,
  `Papers.arxiv_2306_03786.realPolyDiffOp_zero_fun`,
  `Papers.arxiv_2306_03786.realPolyDiffOp_X_sq_add_one_cos`: preserved polynomial differential
  operator identities for `PaperLib.ODE.polyDiffOp` and `PaperLib.ODE.realPolyDiffOp`.
* `Papers.arxiv_2306_03786.polyDiffOp_err_eq`,
  `Papers.arxiv_2306_03786.realPolyDiffOp_err_eq`,
  `Papers.arxiv_2306_03786.iteratedDeriv_err_eq_zero`: linear error-residual ODE and
  homogeneous initial conditions for matching derivatives.
* `Papers.arxiv_2306_03786.intOp`, `Papers.arxiv_2306_03786.realIntOp`,
  `Papers.arxiv_2306_03786.realIntOp_eq_forwardIntegratingFactor`,
  `Papers.arxiv_2306_03786.intOpWithIC`: integrating-factor operators
  $\mathcal{I}_\lambda \psi(t) = e^{\lambda t} \int_0^t e^{-\lambda \tau} \psi(\tau)\, d\tau$,
  canonical alignment with `ODE.forwardIntegratingFactor`, and inhomogeneous initial-condition
  extension $\mathcal{I}_{\lambda,\delta}$.
* `Papers.arxiv_2306_03786.intOp_linear`, `Papers.arxiv_2306_03786.realIntOp_linear`,
  `Papers.arxiv_2306_03786.eq_intOp_of_hasDerivWithinAt`,
  `Papers.arxiv_2306_03786.eq_intOp_of_hasDerivAt_Ioo`,
  `Papers.arxiv_2306_03786.eq_realIntOp_of_hasDerivAt_Icc`,
  `Papers.arxiv_2306_03786.commute_intOp`,
  `Papers.arxiv_2306_03786.norm_intOp_le_realIntOp`,
  `Papers.arxiv_2306_03786.realIntOp_mono`,
  `Papers.arxiv_2306_03786.polyDiffOp_prod_eq_iterated_intOp`,
  `Papers.arxiv_2306_03786.realPolyDiffOp_prod_eq_iterated_intOp`,
  `Papers.arxiv_2306_03786.contDiff_foldl_intOp`,
  `Papers.arxiv_2306_03786.iteratedDeriv_foldl_intOp_zero`,
  `Papers.arxiv_2306_03786.polyDiffOp_prod_foldl_intOp`: linearity, continuity,
  differentiation, uniqueness, commutativity, monotonicity, norm inequality, and two-sided
  $n$-th order operator inversion $\mathcal{L}^{-1} = \mathcal{I}_{\lambda_n} \circ \cdots \circ
  \mathcal{I}_{\lambda_1}$.

## Source correspondence

* `ms.tex` Section 2 (`section:symbols-and-notations`): residual $r = \mathcal{D} u - f$,
  error $\eta = u - v$, and $L^2$ loss functional.
* `ms.tex` Section 5.1 (`eq:linear-error-master`, `eq:linear-error-initial-condition`):
  linear ODE error equation $\mathcal{L}\eta = r$ with zero initial conditions.
* `ms.tex` Section 5.1.1 (`eq:integral-operator-definition`, Footnote 1): operator
  $\mathcal{I}_\lambda$, inhomogeneous variant $\mathcal{I}_{\lambda,\delta}$, operator inequality
  $|\mathcal{I}_\lambda \psi| \le \mathcal{I}_{\mathrm{Re}(\lambda)} |\psi|$, and
  inversion of factored constant-coefficient operators.

## Formalization Notes

None in this module (see `ErrataCounterexamples.lean` and `README.md` (`## Formalization Notes`)
for source-formula counterexamples and repairs).
-/

public section

namespace Papers.arxiv_2306_03786

open MeasureTheory Polynomial Set Filter
open scoped ContDiff Topology

/-! ### Polynomial Differential Operator Identities -/

/-- Pointwise expansion of `PaperLib.ODE.polyDiffOp`. -/
theorem polyDiffOp_apply (P : ℂ[X]) (y : ℝ → ℂ) (t : ℝ) :
    PaperLib.ODE.polyDiffOp P y t =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * iteratedDeriv k y t :=
  PaperLib.ODE.polyDiffOp_apply P y t

/-- Applying `1(D)` returns the function unchanged. -/
theorem polyDiffOp_one (y : ℝ → ℂ) (t : ℝ) : PaperLib.ODE.polyDiffOp 1 y t = y t :=
  PaperLib.ODE.polyDiffOp_one y t

/-- Scalar multiplication on the polynomial argument of `PaperLib.ODE.polyDiffOp`. -/
theorem polyDiffOp_C_mul (c : ℂ) (P : ℂ[X]) (y : ℝ → ℂ) (t : ℝ) :
    PaperLib.ODE.polyDiffOp (C c * P) y t = c * PaperLib.ODE.polyDiffOp P y t :=
  PaperLib.ODE.polyDiffOp_C_mul c P y t

/-- Scalar multiplication on the function argument of `PaperLib.ODE.polyDiffOp`. -/
theorem polyDiffOp_const_mul (P : ℂ[X]) (c : ℂ) (y : ℝ → ℂ) (t : ℝ) :
    PaperLib.ODE.polyDiffOp P (fun s ↦ c * y s) t = c * PaperLib.ODE.polyDiffOp P y t :=
  PaperLib.ODE.polyDiffOp_const_mul P c y t

/-- Right multiplication by `X` differentiates the input function. -/
theorem polyDiffOp_mul_X (P : ℂ[X]) (y : ℝ → ℂ) (t : ℝ) :
    PaperLib.ODE.polyDiffOp (P * X) y t = PaperLib.ODE.polyDiffOp P (deriv y) t :=
  PaperLib.ODE.polyDiffOp_mul_X P y t

/-- Subtraction in the polynomial argument of `PaperLib.ODE.polyDiffOp`. -/
theorem polyDiffOp_sub_left (P Q : ℂ[X]) (y : ℝ → ℂ) (t : ℝ) :
    PaperLib.ODE.polyDiffOp (P - Q) y t =
      PaperLib.ODE.polyDiffOp P y t - PaperLib.ODE.polyDiffOp Q y t :=
  PaperLib.ODE.polyDiffOp_sub_left P Q y t

/-- Subtraction in the function argument of `PaperLib.ODE.polyDiffOp`. -/
theorem polyDiffOp_sub (P : ℂ[X]) {u v : ℝ → ℂ} {t : ℝ}
    (hu : ContDiffAt ℝ P.natDegree u t) (hv : ContDiffAt ℝ P.natDegree v t) :
    PaperLib.ODE.polyDiffOp P (u - v) t =
      PaperLib.ODE.polyDiffOp P u t - PaperLib.ODE.polyDiffOp P v t :=
  PaperLib.ODE.polyDiffOp_sub P hu hv

/-- Pointwise expansion of `PaperLib.ODE.realPolyDiffOp`. -/
theorem realPolyDiffOp_apply (P : ℝ[X]) (y : ℝ → ℝ) (t : ℝ) :
    PaperLib.ODE.realPolyDiffOp P y t =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * iteratedDeriv k y t :=
  PaperLib.ODE.realPolyDiffOp_apply P y t

/-- Constant polynomial differential operator. -/
theorem realPolyDiffOp_C (c : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    PaperLib.ODE.realPolyDiffOp (C c) y t = c * y t :=
  PaperLib.ODE.realPolyDiffOp_C c y t

/-- Applying `1(D)` returns the real function unchanged. -/
theorem realPolyDiffOp_one (y : ℝ → ℝ) (t : ℝ) : PaperLib.ODE.realPolyDiffOp 1 y t = y t :=
  PaperLib.ODE.realPolyDiffOp_one y t

/-- Applying `X(D)` differentiates the real function once. -/
theorem realPolyDiffOp_X (y : ℝ → ℝ) (t : ℝ) :
    PaperLib.ODE.realPolyDiffOp X y t = deriv y t :=
  PaperLib.ODE.realPolyDiffOp_X y t

/-- Applying `(X ^ n)(D)` takes the `n`-th iterated derivative. -/
theorem realPolyDiffOp_X_pow (n : ℕ) (y : ℝ → ℝ) (t : ℝ) :
    PaperLib.ODE.realPolyDiffOp (X ^ n) y t = iteratedDeriv n y t :=
  PaperLib.ODE.realPolyDiffOp_X_pow n y t

/-- Scalar multiplication on the polynomial argument of `PaperLib.ODE.realPolyDiffOp`. -/
theorem realPolyDiffOp_C_mul (c : ℝ) (P : ℝ[X]) (y : ℝ → ℝ) (t : ℝ) :
    PaperLib.ODE.realPolyDiffOp (C c * P) y t = c * PaperLib.ODE.realPolyDiffOp P y t :=
  PaperLib.ODE.realPolyDiffOp_C_mul c P y t

/-- Addition in the polynomial argument of `PaperLib.ODE.realPolyDiffOp`. -/
theorem realPolyDiffOp_add_left (P Q : ℝ[X]) (y : ℝ → ℝ) (t : ℝ) :
    PaperLib.ODE.realPolyDiffOp (P + Q) y t =
      PaperLib.ODE.realPolyDiffOp P y t + PaperLib.ODE.realPolyDiffOp Q y t :=
  PaperLib.ODE.realPolyDiffOp_add_left P Q y t

/-- Subtraction in the polynomial argument of `PaperLib.ODE.realPolyDiffOp`. -/
theorem realPolyDiffOp_sub_left (P Q : ℝ[X]) (y : ℝ → ℝ) (t : ℝ) :
    PaperLib.ODE.realPolyDiffOp (P - Q) y t =
      PaperLib.ODE.realPolyDiffOp P y t - PaperLib.ODE.realPolyDiffOp Q y t :=
  PaperLib.ODE.realPolyDiffOp_sub_left P Q y t

/-- Addition in the function argument of `PaperLib.ODE.realPolyDiffOp`. -/
theorem realPolyDiffOp_add (P : ℝ[X]) {u v : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ P.natDegree u t) (hv : ContDiffAt ℝ P.natDegree v t) :
    PaperLib.ODE.realPolyDiffOp P (u + v) t =
      PaperLib.ODE.realPolyDiffOp P u t + PaperLib.ODE.realPolyDiffOp P v t :=
  PaperLib.ODE.realPolyDiffOp_add P hu hv

/-- Subtraction in the function argument of `PaperLib.ODE.realPolyDiffOp`. -/
theorem realPolyDiffOp_sub (P : ℝ[X]) {u v : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ P.natDegree u t) (hv : ContDiffAt ℝ P.natDegree v t) :
    PaperLib.ODE.realPolyDiffOp P (u - v) t =
      PaperLib.ODE.realPolyDiffOp P u t - PaperLib.ODE.realPolyDiffOp P v t :=
  PaperLib.ODE.realPolyDiffOp_sub P hu hv

/-- Applying `PaperLib.ODE.realPolyDiffOp` to the zero function yields zero. -/
theorem realPolyDiffOp_zero_fun (P : ℝ[X]) (t : ℝ) :
    PaperLib.ODE.realPolyDiffOp P (0 : ℝ → ℝ) t = 0 :=
  PaperLib.ODE.realPolyDiffOp_zero_fun P t

/-- Harmonic oscillator identity: `Real.cos` is smooth and satisfies `(D^2 + 1) cos = 0`. -/
theorem realPolyDiffOp_X_sq_add_one_cos :
    ContDiff ℝ (⊤ : ℕ∞) Real.cos ∧
      ∀ t : ℝ, PaperLib.ODE.realPolyDiffOp (X ^ 2 + 1) Real.cos t = 0 :=
  ⟨Real.contDiff_cos.of_le le_top, PaperLib.ODE.realPolyDiffOp_X_sq_add_one_cos.2⟩

/-! ### Private Calculus Helpers -/

private lemma hasDerivAt_cexp_const_mul (r : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (r * (s : ℂ)))
      (r * Complex.exp (r * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ r * (s : ℂ)) r t := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      ((Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt).const_mul r
  simpa only [mul_comm (Complex.exp _)] using hlin.cexp

private lemma continuousOn_cexp_const_mul (r : ℂ) (s : Set ℝ) :
    ContinuousOn (fun t : ℝ ↦ Complex.exp (r * (t : ℂ))) s :=
  (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn

private lemma continuousOn_rexp_const_mul (r : ℝ) (s : Set ℝ) :
    ContinuousOn (fun t : ℝ ↦ Real.exp (r * t)) s :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn

private lemma intervalIntegrable_cexp_mul {lam : ℂ} {psi : ℝ → ℂ} {T : ℝ}
    (hpsi : ContinuousOn psi (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun tau : ℝ ↦ Complex.exp (-lam * (tau : ℂ)) * psi tau) volume 0 t := by
  have hcont : ContinuousOn (fun tau : ℝ ↦ Complex.exp (-lam * (tau : ℂ)) * psi tau) (Icc 0 T) :=
    (continuousOn_cexp_const_mul (-lam) (Icc 0 T)).mul hpsi
  exact (hcont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1

private lemma intervalIntegrable_rexp_mul {mu : ℝ} {psi : ℝ → ℝ} {T : ℝ}
    (hpsi : ContinuousOn psi (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun tau : ℝ ↦ Real.exp (-mu * tau) * psi tau) volume 0 t := by
  have hcont : ContinuousOn (fun tau : ℝ ↦ Real.exp (-mu * tau) * psi tau) (Icc 0 T) :=
    (continuousOn_rexp_const_mul (-mu) (Icc 0 T)).mul hpsi
  exact (hcont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1

private lemma hasDerivWithinAt_primitive_cexp {lam : ℂ} {psi : ℝ → ℂ} {T : ℝ}
    (hpsi : ContinuousOn psi (Icc 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt
      (fun s : ℝ ↦ ∫ tau in (0 : ℝ)..s, Complex.exp (-lam * (tau : ℂ)) * psi tau)
      (Complex.exp (-lam * (t : ℂ)) * psi t) (Ici t) t := by
  have hint := intervalIntegrable_cexp_mul (lam := lam) hpsi (mem_Icc_of_Ico ht)
  have hcont : ContinuousOn (fun tau : ℝ ↦ Complex.exp (-lam * (tau : ℂ)) * psi tau) (Icc 0 T) :=
    (continuousOn_cexp_const_mul (-lam) (Icc 0 T)).mul hpsi
  have hmem : Icc 0 T ∈ 𝓝[>] t :=
    mem_nhdsWithin.mpr ⟨Ioo (t - 1) T, isOpen_Ioo, ⟨by linarith, ht.2⟩,
      fun x hx ↦ ⟨ht.1.trans hx.2.le, hx.1.2.le⟩⟩
  have hmeas : StronglyMeasurableAtFilter
      (fun tau : ℝ ↦ Complex.exp (-lam * (tau : ℂ)) * psi tau) (𝓝[>] t) :=
    (hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t).filter_mono
      (nhdsWithin_le_of_mem hmem)
  have hcwa : ContinuousWithinAt
      (fun tau : ℝ ↦ Complex.exp (-lam * (tau : ℂ)) * psi tau) (Ioi t) t :=
    (hcont t (mem_Icc_of_Ico ht)).mono_of_mem_nhdsWithin hmem
  exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hcwa

private lemma cexp_mul_neg_cancel (lam : ℂ) (t : ℝ) :
    Complex.exp (lam * (t : ℂ)) * Complex.exp (-lam * (t : ℂ)) = 1 := by
  rw [← Complex.exp_add]
  have h0 : lam * (t : ℂ) + -lam * (t : ℂ) = 0 := by ring
  rw [h0, Complex.exp_zero]

/-! ### 1. Residual-Error Setup and $L^2$ Loss -/

/-- Pointwise approximation error $\eta := u - v$ between a candidate solution $u$ and exact
solution $v$. -/
@[nolint defsWithUnderscore]
def errFun {α β : Type*} [Sub β] (u v : α → β) : α → β := u - v

/-- Function-level defining formula for `errFun`. -/
theorem errFun_def {α β : Type*} [Sub β] (u v : α → β) : errFun u v = u - v := by rfl

/-- Pointwise evaluation of `errFun`. -/
@[simp, grind =]
theorem errFun_apply {α β : Type*} [Sub β] (u v : α → β) (x : α) :
    errFun u v x = u x - v x := by rfl

/-- 1D domain-averaged $L^2$ PINN residual loss $\frac{1}{b - a} \int_a^b \|r(t)\|^2\, dt$
over $I = [a, b]$ (guarded by $a < b$ in theorems). -/
@[nolint defsWithUnderscore]
noncomputable def pinnL2Loss1D {E : Type*} [NormedAddCommGroup E] (r : ℝ → E) (a b : ℝ) : ℝ :=
  (b - a)⁻¹ * ∫ t in a..b, ‖r t‖ ^ 2

/-- Defining formula for `pinnL2Loss1D`. -/
theorem pinnL2Loss1D_def {E : Type*} [NormedAddCommGroup E] (r : ℝ → E) (a b : ℝ) :
    pinnL2Loss1D r a b = (b - a)⁻¹ * ∫ t in a..b, ‖r t‖ ^ 2 := by rfl

/-- 2D domain-averaged $L^2$ PINN residual loss $\frac{1}{|\Omega|} \int_\Omega \|r(p)\|^2\, dp$. -/
@[nolint defsWithUnderscore]
noncomputable def pinnL2Loss2D {E : Type*} [NormedAddCommGroup E]
    (r : ℝ × ℝ → E) (Ω : Set (ℝ × ℝ)) : ℝ :=
  (MeasureTheory.volume.real Ω)⁻¹ * ∫ p in Ω, ‖r p‖ ^ 2

/-- Defining formula for `pinnL2Loss2D`. -/
theorem pinnL2Loss2D_def {E : Type*} [NormedAddCommGroup E] (r : ℝ × ℝ → E) (Ω : Set (ℝ × ℝ)) :
    pinnL2Loss2D r Ω = (MeasureTheory.volume.real Ω)⁻¹ * ∫ p in Ω, ‖r p‖ ^ 2 := by rfl

/-- Nonnegativity of the 1D $L^2$ residual loss on non-degenerate intervals $a < b$. -/
theorem pinnL2Loss1D_nonneg {E : Type*} [NormedAddCommGroup E]
    (r : ℝ → E) {a b : ℝ} (hab : a < b) :
    0 ≤ pinnL2Loss1D r a b := by
  rw [pinnL2Loss1D_def]
  refine mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hab.le)) ?_
  exact intervalIntegral.integral_nonneg hab.le fun t _ ↦ sq_nonneg (‖r t‖)

/-- Vanishing of the 1D $L^2$ residual loss when the residual vanishes on $[a, b]$. -/
theorem pinnL2Loss1D_eq_zero_of_eqOn {E : Type*} [NormedAddCommGroup E]
    {r : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hr : ∀ t ∈ Icc a b, r t = 0) :
    pinnL2Loss1D r a b = 0 := by
  rw [pinnL2Loss1D_def]
  have hint : ∫ t in a..b, ‖r t‖ ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
    · simp
    · intro t ht
      rw [uIcc_of_le hab] at ht
      simp [hr t ht]
  rw [hint, mul_zero]

/-- Nonnegativity of the 2D $L^2$ residual loss. -/
theorem pinnL2Loss2D_nonneg {E : Type*} [NormedAddCommGroup E]
    (r : ℝ × ℝ → E) (Ω : Set (ℝ × ℝ)) :
    0 ≤ pinnL2Loss2D r Ω := by
  rw [pinnL2Loss2D_def]
  refine mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) ?_
  exact MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _

/-- Set-integral representation of `pinnL2Loss1D` over `[a, b]` for `a ≤ b`
(`ms.tex:123`, Eq. (1)). -/
theorem pinnL2Loss1D_eq_setIntegral {E : Type*} [NormedAddCommGroup E]
    (r : ℝ → E) {a b : ℝ} (hab : a ≤ b) :
    pinnL2Loss1D r a b = (MeasureTheory.volume.real (Icc a b))⁻¹ * ∫ t in Icc a b, ‖r t‖ ^ 2 := by
  rw [pinnL2Loss1D_def, Real.volume_real_Icc_of_le hab,
    intervalIntegral.integral_of_le hab, MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Second equality of Eq. (1) (`ms.tex:123`) for 1D PINN loss via
`NeuralNetwork.physicsResidual`. -/
theorem pinnL2Loss1D_physicsResidual {Y W : Type*} [NormedAddCommGroup W]
    (D : (ℝ → Y) → ℝ → W) (f : ℝ → W) (u : ℝ → Y) (a b : ℝ) :
    pinnL2Loss1D (NeuralNetwork.physicsResidual D f u) a b =
      (b - a)⁻¹ * ∫ t in a..b, ‖D u t - f t‖ ^ 2 := by
  simp only [pinnL2Loss1D_def, NeuralNetwork.physicsResidual_apply]

/-- Second equality of Eq. (1) (`ms.tex:123`) for 2D PINN loss via
`NeuralNetwork.physicsResidual`. -/
theorem pinnL2Loss2D_physicsResidual {Y W : Type*} [NormedAddCommGroup W]
    (D : (ℝ × ℝ → Y) → ℝ × ℝ → W) (f : ℝ × ℝ → W) (u : ℝ × ℝ → Y) (Ω : Set (ℝ × ℝ)) :
    pinnL2Loss2D (NeuralNetwork.physicsResidual D f u) Ω =
      (MeasureTheory.volume.real Ω)⁻¹ * ∫ p in Ω, ‖D u p - f p‖ ^ 2 := by
  simp only [pinnL2Loss2D_def, NeuralNetwork.physicsResidual_apply]

/-- Upper bound on `pinnL2Loss1D` from a uniform residual norm bound on `[a, b]` (`a < b`). -/
theorem pinnL2Loss1D_le_sq_of_norm_le {E : Type*} [NormedAddCommGroup E]
    {r : ℝ → E} {a b : ℝ} (hab : a < b) {Rmax : ℝ} (hR : 0 ≤ Rmax)
    (hr : IntervalIntegrable (fun t ↦ ‖r t‖ ^ 2) volume a b)
    (hle : ∀ t ∈ Icc a b, ‖r t‖ ≤ Rmax) :
    pinnL2Loss1D r a b ≤ Rmax ^ 2 := by
  rw [pinnL2Loss1D_def]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hint : ∫ t in a..b, ‖r t‖ ^ 2 ≤ ∫ _t in a..b, Rmax ^ 2 := by
    refine intervalIntegral.integral_mono_on hab.le hr intervalIntegrable_const fun t ht ↦ ?_
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hR]; exact hle t ht)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  calc
    (b - a)⁻¹ * ∫ t in a..b, ‖r t‖ ^ 2 ≤ (b - a)⁻¹ * ((b - a) * Rmax ^ 2) :=
      mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hba.le)
    _ = Rmax ^ 2 := by field_simp [hba.ne']

/-- Linear complex error-residual ODE: if $P(\mathrm{D}) v = f$ and $P(\mathrm{D}) u = f + r$ at
$t$ with $u, v$ of class $C^{\deg(P)}$ at $t$, then $P(\mathrm{D})(u - v)(t) = r(t)$. -/
theorem polyDiffOp_err_eq (P : ℂ[X]) {u v f r : ℝ → ℂ} {t : ℝ}
    (hu : ContDiffAt ℝ P.natDegree u t) (hv : ContDiffAt ℝ P.natDegree v t)
    (hv_eq : PaperLib.ODE.polyDiffOp P v t = f t)
    (hu_eq : PaperLib.ODE.polyDiffOp P u t = f t + r t) :
    PaperLib.ODE.polyDiffOp P (errFun u v) t = r t := by
  rw [errFun_def, PaperLib.ODE.polyDiffOp_sub P hu hv, hu_eq, hv_eq, add_sub_cancel_left]

/-- Linear complex error-residual ODE expressed via `NeuralNetwork.physicsResidual`. -/
theorem polyDiffOp_err_eq_physicsResidual (P : ℂ[X]) {u v f : ℝ → ℂ} {t : ℝ}
    (hu : ContDiffAt ℝ P.natDegree u t) (hv : ContDiffAt ℝ P.natDegree v t)
    (hv_eq : PaperLib.ODE.polyDiffOp P v t = f t) :
    PaperLib.ODE.polyDiffOp P (errFun u v) t =
      NeuralNetwork.physicsResidual (PaperLib.ODE.polyDiffOp P) f u t := by
  rw [errFun_def, PaperLib.ODE.polyDiffOp_sub P hu hv, hv_eq, NeuralNetwork.physicsResidual_apply]

/-- Linear real error-residual ODE: if $P(\mathrm{D}) v = f$ and $P(\mathrm{D}) u = f + r$ at $t$
with $u, v$ of class $C^{\deg(P)}$ at $t$, then $P(\mathrm{D})(u - v)(t) = r(t)$. -/
theorem realPolyDiffOp_err_eq (P : ℝ[X]) {u v f r : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ P.natDegree u t) (hv : ContDiffAt ℝ P.natDegree v t)
    (hv_eq : PaperLib.ODE.realPolyDiffOp P v t = f t)
    (hu_eq : PaperLib.ODE.realPolyDiffOp P u t = f t + r t) :
    PaperLib.ODE.realPolyDiffOp P (errFun u v) t = r t := by
  rw [errFun_def, PaperLib.ODE.realPolyDiffOp_sub P hu hv, hu_eq, hv_eq, add_sub_cancel_left]

/-- Linear real error-residual ODE expressed via `NeuralNetwork.physicsResidual`. -/
theorem realPolyDiffOp_err_eq_physicsResidual (P : ℝ[X]) {u v f : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ P.natDegree u t) (hv : ContDiffAt ℝ P.natDegree v t)
    (hv_eq : PaperLib.ODE.realPolyDiffOp P v t = f t) :
    PaperLib.ODE.realPolyDiffOp P (errFun u v) t =
      NeuralNetwork.physicsResidual (PaperLib.ODE.realPolyDiffOp P) f u t := by
  rw [errFun_def, PaperLib.ODE.realPolyDiffOp_sub P hu hv, hv_eq,
    NeuralNetwork.physicsResidual_apply]

/-- Matching initial derivatives up to order $n - 1$ at $t = 0$ yield homogeneous zero initial
conditions for $\eta = u - v$. -/
theorem iteratedDeriv_err_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {u v : ℝ → E}
    (hu : ContDiffAt ℝ n u 0) (hv : ContDiffAt ℝ n v 0)
    (hic : ∀ k < n, iteratedDeriv k u 0 = iteratedDeriv k v 0) :
    ∀ k < n, iteratedDeriv k (errFun u v) 0 = 0 := by
  intro k hk
  have hle : (k : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast hk.le
  rw [errFun_def, iteratedDeriv_sub (hu.of_le hle) (hv.of_le hle), hic k hk, sub_self]

/-! ### 2. Integrating-Factor Operator $\mathcal{I}_\lambda$ -/

/-- Complex integrating-factor operator
$\mathcal{I}_\lambda \psi(t) := e^{\lambda t} \int_0^t e^{-\lambda \tau} \psi(\tau)\, d\tau$
inverting $\phi' - \lambda \phi = \psi$ with $\phi(0) = 0$. -/
@[nolint defsWithUnderscore]
noncomputable def intOp (lam : ℂ) (psi : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (lam * (t : ℂ)) *
    ∫ tau in (0 : ℝ)..t, Complex.exp (-lam * (tau : ℂ)) * psi tau

/-- Defining formula for `intOp`. -/
theorem intOp_def (lam : ℂ) (psi : ℝ → ℂ) :
    intOp lam psi = fun (t : ℝ) ↦ Complex.exp (lam * (t : ℂ)) *
      ∫ tau in (0 : ℝ)..t, Complex.exp (-lam * (tau : ℂ)) * psi tau := by rfl

/-- Pointwise evaluation of `intOp`. -/
@[simp, grind =]
theorem intOp_apply (lam : ℂ) (psi : ℝ → ℂ) (t : ℝ) :
    intOp lam psi t = Complex.exp (lam * (t : ℂ)) *
      ∫ tau in (0 : ℝ)..t, Complex.exp (-lam * (tau : ℂ)) * psi tau := by rfl

/-- Real integrating-factor operator
$\mathcal{I}_\mu \psi(t) := e^{\mu t} \int_0^t e^{-\mu \tau} \psi(\tau)\, d\tau$
defined directly via the canonical `ODE.forwardIntegratingFactor` operator. -/
@[nolint defsWithUnderscore]
noncomputable def realIntOp (mu : ℝ) (psi : ℝ → ℝ) (t : ℝ) : ℝ :=
  ODE.forwardIntegratingFactor 0 (fun _ ↦ mu) psi 0 t

/-- Definitional identification of `realIntOp` with `ODE.forwardIntegratingFactor`. -/
theorem realIntOp_eq_forwardIntegratingFactor (mu : ℝ) (psi : ℝ → ℝ) (t : ℝ) :
    realIntOp mu psi t = ODE.forwardIntegratingFactor 0 (fun _ ↦ mu) psi 0 t := by rfl

/-- Pointwise evaluation of `realIntOp`. -/
@[simp, grind =]
theorem realIntOp_apply (mu : ℝ) (psi : ℝ → ℝ) (t : ℝ) :
    realIntOp mu psi t =
      Real.exp (mu * t) * ∫ tau in (0 : ℝ)..t, Real.exp (-mu * tau) * psi tau := by
  rw [realIntOp_eq_forwardIntegratingFactor,
    ODE.forwardIntegratingFactor_eq_exp_mul (continuous_const.intervalIntegrable 0 t)]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm _ mu,
    neg_mul, zero_add]

/-- Defining formula for `realIntOp`. -/
theorem realIntOp_def (mu : ℝ) (psi : ℝ → ℝ) :
    realIntOp mu psi = fun (t : ℝ) ↦
      Real.exp (mu * t) * ∫ tau in (0 : ℝ)..t, Real.exp (-mu * tau) * psi tau :=
  funext fun t ↦ realIntOp_apply mu psi t

/-- Inhomogeneous initial-condition extension $\mathcal{I}_{\lambda,\delta} \psi(t) =
\mathcal{I}_\lambda \psi(t) + \delta e^{\lambda t}$ solving $\phi' - \lambda\phi = \psi$ with
$\phi(0) = \delta$. -/
@[nolint defsWithUnderscore]
noncomputable def intOpWithIC (lam delta : ℂ) (psi : ℝ → ℂ) (t : ℝ) : ℂ :=
  intOp lam psi t + delta * Complex.exp (lam * (t : ℂ))

/-- Defining formula for `intOpWithIC`. -/
theorem intOpWithIC_def (lam delta : ℂ) (psi : ℝ → ℂ) :
    intOpWithIC lam delta psi =
      fun (t : ℝ) ↦ intOp lam psi t + delta * Complex.exp (lam * (t : ℂ)) := by rfl

/-- Pointwise evaluation of `intOpWithIC`. -/
@[simp, grind =]
theorem intOpWithIC_apply (lam delta : ℂ) (psi : ℝ → ℂ) (t : ℝ) :
    intOpWithIC lam delta psi t = intOp lam psi t + delta * Complex.exp (lam * (t : ℂ)) := by rfl

/-- Evaluation of `intOp` at $t = 0$ vanishes. -/
theorem intOp_zero_pt (lam : ℂ) (psi : ℝ → ℂ) : intOp lam psi 0 = 0 := by simp

/-- Evaluation of `realIntOp` at $t = 0$ vanishes. -/
theorem realIntOp_zero_pt (mu : ℝ) (psi : ℝ → ℝ) : realIntOp mu psi 0 = 0 :=
  ODE.forwardIntegratingFactor_init 0 (fun _ ↦ mu) psi 0

/-- Evaluation of `intOpWithIC` at $t = 0$ equals $\delta$. -/
theorem intOpWithIC_zero_pt (lam delta : ℂ) (psi : ℝ → ℂ) :
    intOpWithIC lam delta psi 0 = delta := by simp

/-- Applying `intOp` to a real scalar parameter and real-valued integrand equals casting
`realIntOp` into $\mathbb{C}$. -/
theorem intOp_ofReal (mu : ℝ) (psi : ℝ → ℝ) (t : ℝ) :
    intOp (mu : ℂ) (fun tau ↦ (psi tau : ℂ)) t = (realIntOp mu psi t : ℂ) := by
  simp only [intOp_apply, realIntOp_apply, Complex.ofReal_mul, Complex.ofReal_exp]
  have hfun : (fun tau : ℝ ↦ Complex.exp (-(mu : ℂ) * (tau : ℂ)) * (psi tau : ℂ)) =
      fun tau : ℝ ↦ ((Real.exp (-mu * tau) * psi tau : ℝ) : ℂ) := by
    ext tau
    push_cast
    rfl
  rw [hfun, intervalIntegral.integral_ofReal]

/-- `intOp` sends the zero function to $0$. -/
theorem intOp_zero_fun (lam : ℂ) (t : ℝ) : intOp lam (0 : ℝ → ℂ) t = 0 := by simp

/-- `realIntOp` sends the zero function to $0$. -/
theorem realIntOp_zero_fun (mu : ℝ) (t : ℝ) : realIntOp mu (0 : ℝ → ℝ) t = 0 := by simp

/-- Additivity of `intOp` on interval-integrable functions. -/
theorem intOp_add (lam : ℂ) {psi₁ psi₂ : ℝ → ℂ} {t : ℝ}
    (h₁ : IntervalIntegrable (fun tau ↦ Complex.exp (-lam * (tau : ℂ)) * psi₁ tau) volume 0 t)
    (h₂ : IntervalIntegrable (fun tau ↦ Complex.exp (-lam * (tau : ℂ)) * psi₂ tau) volume 0 t) :
    intOp lam (psi₁ + psi₂) t = intOp lam psi₁ t + intOp lam psi₂ t := by
  simp only [intOp_apply, Pi.add_apply, mul_add]
  rw [intervalIntegral.integral_add h₁ h₂, mul_add]

/-- Subtractitivity of `intOp` on interval-integrable functions. -/
theorem intOp_sub (lam : ℂ) {psi₁ psi₂ : ℝ → ℂ} {t : ℝ}
    (h₁ : IntervalIntegrable (fun tau ↦ Complex.exp (-lam * (tau : ℂ)) * psi₁ tau) volume 0 t)
    (h₂ : IntervalIntegrable (fun tau ↦ Complex.exp (-lam * (tau : ℂ)) * psi₂ tau) volume 0 t) :
    intOp lam (psi₁ - psi₂) t = intOp lam psi₁ t - intOp lam psi₂ t := by
  simp only [intOp_apply, Pi.sub_apply, mul_sub]
  rw [intervalIntegral.integral_sub h₁ h₂, mul_sub]

/-- Scalar homogeneity of `intOp`. -/
theorem intOp_const_mul (lam c : ℂ) (psi : ℝ → ℂ) (t : ℝ) :
    intOp lam (fun tau ↦ c * psi tau) t = c * intOp lam psi t := by
  simp only [intOp_apply]
  have hfun : (fun tau : ℝ ↦ Complex.exp (-lam * (tau : ℂ)) * (c * psi tau)) =
      fun tau : ℝ ↦ c * (Complex.exp (-lam * (tau : ℂ)) * psi tau) := by
    ext tau; ring
  rw [hfun, intervalIntegral.integral_const_mul]
  ring

/-- Full $\mathbb{C}$-linearity of `intOp` (`Supplement A.1`, Item 1). -/
theorem intOp_linear (lam c₁ c₂ : ℂ) {psi₁ psi₂ : ℝ → ℂ} {t : ℝ}
    (h₁ : IntervalIntegrable (fun tau ↦ Complex.exp (-lam * (tau : ℂ)) * psi₁ tau) volume 0 t)
    (h₂ : IntervalIntegrable (fun tau ↦ Complex.exp (-lam * (tau : ℂ)) * psi₂ tau) volume 0 t) :
    intOp lam (fun tau ↦ c₁ * psi₁ tau + c₂ * psi₂ tau) t =
      c₁ * intOp lam psi₁ t + c₂ * intOp lam psi₂ t := by
  have h1' : IntervalIntegrable
      (fun tau ↦ Complex.exp (-lam * (tau : ℂ)) * (c₁ * psi₁ tau)) volume 0 t := by
    have hfun : (fun tau : ℝ ↦ Complex.exp (-lam * (tau : ℂ)) * (c₁ * psi₁ tau)) =
        fun tau : ℝ ↦ c₁ * (Complex.exp (-lam * (tau : ℂ)) * psi₁ tau) := by ext tau; ring
    rw [hfun]; exact h₁.const_mul c₁
  have h2' : IntervalIntegrable
      (fun tau ↦ Complex.exp (-lam * (tau : ℂ)) * (c₂ * psi₂ tau)) volume 0 t := by
    have hfun : (fun tau : ℝ ↦ Complex.exp (-lam * (tau : ℂ)) * (c₂ * psi₂ tau)) =
        fun tau : ℝ ↦ c₂ * (Complex.exp (-lam * (tau : ℂ)) * psi₂ tau) := by ext tau; ring
    rw [hfun]; exact h₂.const_mul c₂
  have hadd := intOp_add lam h1' h2'
  change intOp lam ((fun tau ↦ c₁ * psi₁ tau) + fun tau ↦ c₂ * psi₂ tau) t =
    c₁ * intOp lam psi₁ t + c₂ * intOp lam psi₂ t
  rw [hadd, intOp_const_mul, intOp_const_mul]

/-- Additivity of `realIntOp` on interval-integrable functions. -/
theorem realIntOp_add (mu : ℝ) {psi₁ psi₂ : ℝ → ℝ} {t : ℝ}
    (h₁ : IntervalIntegrable (fun tau ↦ Real.exp (-mu * tau) * psi₁ tau) volume 0 t)
    (h₂ : IntervalIntegrable (fun tau ↦ Real.exp (-mu * tau) * psi₂ tau) volume 0 t) :
    realIntOp mu (psi₁ + psi₂) t = realIntOp mu psi₁ t + realIntOp mu psi₂ t := by
  simp only [realIntOp_apply, Pi.add_apply, mul_add]
  rw [intervalIntegral.integral_add h₁ h₂, mul_add]

/-- Subtractitivity of `realIntOp` on interval-integrable functions. -/
theorem realIntOp_sub (mu : ℝ) {psi₁ psi₂ : ℝ → ℝ} {t : ℝ}
    (h₁ : IntervalIntegrable (fun tau ↦ Real.exp (-mu * tau) * psi₁ tau) volume 0 t)
    (h₂ : IntervalIntegrable (fun tau ↦ Real.exp (-mu * tau) * psi₂ tau) volume 0 t) :
    realIntOp mu (psi₁ - psi₂) t = realIntOp mu psi₁ t - realIntOp mu psi₂ t := by
  simp only [realIntOp_apply, Pi.sub_apply, mul_sub]
  rw [intervalIntegral.integral_sub h₁ h₂, mul_sub]

/-- Scalar homogeneity of `realIntOp`. -/
theorem realIntOp_const_mul (mu c : ℝ) (psi : ℝ → ℝ) (t : ℝ) :
    realIntOp mu (fun tau ↦ c * psi tau) t = c * realIntOp mu psi t := by
  simp only [realIntOp_apply]
  have hfun : (fun tau : ℝ ↦ Real.exp (-mu * tau) * (c * psi tau)) =
      fun tau : ℝ ↦ c * (Real.exp (-mu * tau) * psi tau) := by
    ext tau; ring
  rw [hfun, intervalIntegral.integral_const_mul]
  ring

/-- Full $\mathbb{R}$-linearity of `realIntOp` (`Supplement A.1`, Item 1). -/
theorem realIntOp_linear (mu c₁ c₂ : ℝ) {psi₁ psi₂ : ℝ → ℝ} {t : ℝ}
    (h₁ : IntervalIntegrable (fun tau ↦ Real.exp (-mu * tau) * psi₁ tau) volume 0 t)
    (h₂ : IntervalIntegrable (fun tau ↦ Real.exp (-mu * tau) * psi₂ tau) volume 0 t) :
    realIntOp mu (fun tau ↦ c₁ * psi₁ tau + c₂ * psi₂ tau) t =
      c₁ * realIntOp mu psi₁ t + c₂ * realIntOp mu psi₂ t := by
  have h1' : IntervalIntegrable
      (fun tau ↦ Real.exp (-mu * tau) * (c₁ * psi₁ tau)) volume 0 t := by
    have hfun : (fun tau : ℝ ↦ Real.exp (-mu * tau) * (c₁ * psi₁ tau)) =
        fun tau : ℝ ↦ c₁ * (Real.exp (-mu * tau) * psi₁ tau) := by ext tau; ring
    rw [hfun]; exact h₁.const_mul c₁
  have h2' : IntervalIntegrable
      (fun tau ↦ Real.exp (-mu * tau) * (c₂ * psi₂ tau)) volume 0 t := by
    have hfun : (fun tau : ℝ ↦ Real.exp (-mu * tau) * (c₂ * psi₂ tau)) =
        fun tau : ℝ ↦ c₂ * (Real.exp (-mu * tau) * psi₂ tau) := by ext tau; ring
    rw [hfun]; exact h₂.const_mul c₂
  have hadd := realIntOp_add mu h1' h2'
  change realIntOp mu ((fun tau ↦ c₁ * psi₁ tau) + fun tau ↦ c₂ * psi₂ tau) t =
    c₁ * realIntOp mu psi₁ t + c₂ * realIntOp mu psi₂ t
  rw [hadd, realIntOp_const_mul, realIntOp_const_mul]

/-- Continuity of `intOp lam psi` on $[0, T]$ for `ContinuousOn psi (Icc 0 T)`. -/
theorem continuousOn_intOp (lam : ℂ) {psi : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hpsi : ContinuousOn psi (Icc 0 T)) :
    ContinuousOn (intOp lam psi) (Icc 0 T) := by
  rw [intOp_def]
  have hcont : ContinuousOn (fun tau : ℝ ↦ Complex.exp (-lam * (tau : ℂ)) * psi tau) (Icc 0 T) :=
    (continuousOn_cexp_const_mul (-lam) (Icc 0 T)).mul hpsi
  have hprim : ContinuousOn
      (fun t ↦ ∫ tau in (0 : ℝ)..t, Complex.exp (-lam * (tau : ℂ)) * psi tau) (Icc 0 T) := by
    rw [← uIcc_of_le hT]
    exact intervalIntegral.continuousOn_primitive_interval
      ((uIcc_of_le hT).symm ▸ hcont.integrableOn_Icc (μ := volume))
  exact (continuousOn_cexp_const_mul lam (Icc 0 T)).mul hprim

/-- Continuity of `realIntOp mu psi` on $[0, T]$ for `ContinuousOn psi (Icc 0 T)`. -/
theorem continuousOn_realIntOp (mu : ℝ) {psi : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hpsi : ContinuousOn psi (Icc 0 T)) :
    ContinuousOn (realIntOp mu psi) (Icc 0 T) := by
  rw [realIntOp_def]
  have hcont : ContinuousOn (fun tau : ℝ ↦ Real.exp (-mu * tau) * psi tau) (Icc 0 T) :=
    (continuousOn_rexp_const_mul (-mu) (Icc 0 T)).mul hpsi
  have hprim : ContinuousOn
      (fun t ↦ ∫ tau in (0 : ℝ)..t, Real.exp (-mu * tau) * psi tau) (Icc 0 T) := by
    rw [← uIcc_of_le hT]
    exact intervalIntegral.continuousOn_primitive_interval
      ((uIcc_of_le hT).symm ▸ hcont.integrableOn_Icc (μ := volume))
  exact (continuousOn_rexp_const_mul mu (Icc 0 T)).mul hprim

/-- Global continuity of `intOp lam psi` when `psi` is globally continuous. -/
theorem continuous_intOp (lam : ℂ) {psi : ℝ → ℂ} (hpsi : Continuous psi) :
    Continuous (intOp lam psi) := by
  rw [intOp_def]
  have hint : Continuous (fun tau : ℝ ↦ Complex.exp (-lam * (tau : ℂ)) * psi tau) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hpsi
  exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
    (intervalIntegral.continuous_primitive (fun a b ↦ hint.intervalIntegrable a b) 0)

/-- Global continuity of `realIntOp mu psi` when `psi` is globally continuous. -/
theorem continuous_realIntOp (mu : ℝ) {psi : ℝ → ℝ} (hpsi : Continuous psi) :
    Continuous (realIntOp mu psi) := by
  rw [realIntOp_def]
  have hint : Continuous (fun tau : ℝ ↦ Real.exp (-mu * tau) * psi tau) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hpsi
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (intervalIntegral.continuous_primitive (fun a b ↦ hint.intervalIntegrable a b) 0)

/-- Right-differentiation of `intOpWithIC lam delta psi` on $[0, T)$:
$\frac{d}{dt}(\mathcal{I}_{\lambda,\delta}\psi) = \lambda \mathcal{I}_{\lambda,\delta}\psi + \psi$.
-/
theorem hasDerivWithinAt_intOpWithIC (lam delta : ℂ) {psi : ℝ → ℂ} {T : ℝ}
    (hpsi : ContinuousOn psi (Icc 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (intOpWithIC lam delta psi)
      (lam * intOpWithIC lam delta psi t + psi t) (Ici t) t := by
  rw [intOpWithIC_def]
  have hprim := hasDerivWithinAt_primitive_cexp (lam := lam) hpsi ht
  have hexp : HasDerivWithinAt (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)))
      (lam * Complex.exp (lam * (t : ℂ))) (Ici t) t :=
    (hasDerivAt_cexp_const_mul lam t).hasDerivWithinAt
  have hmul : HasDerivWithinAt (fun (s : ℝ) ↦ Complex.exp (lam * (s : ℂ)) *
      ∫ tau in (0 : ℝ)..s, Complex.exp (-lam * (tau : ℂ)) * psi tau)
      (lam * intOp lam psi t + psi t) (Ici t) t := by
    convert (hexp.mul hprim) using 1
    rw [intOp_apply, ← mul_assoc (Complex.exp (lam * (t : ℂ))) (Complex.exp (-lam * (t : ℂ))),
      cexp_mul_neg_cancel, one_mul]
    ring
  have hic : HasDerivWithinAt (fun s : ℝ ↦ delta * Complex.exp (lam * (s : ℂ)))
      (delta * (lam * Complex.exp (lam * (t : ℂ)))) (Ici t) t := hexp.const_mul delta
  have hsum := hmul.add hic
  simp only [intOp_def] at hsum ⊢
  convert hsum using 1
  ring

/-- Right-differentiation of `intOp lam psi` on $[0, T)$. -/
theorem hasDerivWithinAt_intOp (lam : ℂ) {psi : ℝ → ℂ} {T : ℝ}
    (hpsi : ContinuousOn psi (Icc 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (intOp lam psi) (lam * intOp lam psi t + psi t) (Ici t) t := by
  have h := hasDerivWithinAt_intOpWithIC lam 0 hpsi ht
  have heq : intOpWithIC lam 0 psi = intOp lam psi := by
    ext s; simp only [intOpWithIC_apply, zero_mul, add_zero]
  rwa [heq] at h

/-- Global `HasDerivAt` for `intOp lam psi` when `psi` is globally continuous. -/
theorem hasDerivAt_intOp (lam : ℂ) {psi : ℝ → ℂ} (hpsi : Continuous psi) (t : ℝ) :
    HasDerivAt (intOp lam psi) (lam * intOp lam psi t + psi t) t := by
  have hint : IntervalIntegrable (fun tau ↦ Complex.exp (-lam * (tau : ℂ)) * psi tau)
      volume 0 t :=
    ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul hpsi).intervalIntegrable 0 t
  have hcont : Continuous (fun tau : ℝ ↦ Complex.exp (-lam * (tau : ℂ)) * psi tau) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hpsi
  have hprim : HasDerivAt
      (fun s : ℝ ↦ ∫ tau in (0 : ℝ)..s, Complex.exp (-lam * (tau : ℂ)) * psi tau)
      (Complex.exp (-lam * (t : ℂ)) * psi t) t :=
    intervalIntegral.integral_hasDerivAt_right hint
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hexp := hasDerivAt_cexp_const_mul lam t
  rw [intOp_def]
  convert hexp.mul hprim using 1
  dsimp only
  rw [← mul_assoc (Complex.exp (lam * (t : ℂ))) (Complex.exp (-lam * (t : ℂ))),
    cexp_mul_neg_cancel, one_mul]
  ring

/-- Uniqueness / inversion of $\phi' - \lambda \phi = \psi$ with $\phi(0) = \delta$ on $[0, T]$
from right derivatives on $[0, T)$. -/
theorem eq_intOpWithIC_of_hasDerivWithinAt {lam delta : ℂ} {phi psi : ℝ → ℂ} {T : ℝ}
    (hT : 0 ≤ T) (hphi_cont : ContinuousOn phi (Icc 0 T))
    (hpsi_cont : ContinuousOn psi (Icc 0 T)) (h0 : phi 0 = delta)
    (hode : ∀ t ∈ Ico 0 T, HasDerivWithinAt phi (lam * phi t + psi t) (Ici t) t) :
    ∀ t ∈ Icc 0 T, phi t = intOpWithIC lam delta psi t := by
  let g : ℝ → ℂ := fun t ↦
    Complex.exp (-lam * (t : ℂ)) * phi t -
      ∫ tau in (0 : ℝ)..t, Complex.exp (-lam * (tau : ℂ)) * psi tau
  have hcont_int : ContinuousOn (fun tau : ℝ ↦ Complex.exp (-lam * (tau : ℂ)) * psi tau)
      (Icc 0 T) := (continuousOn_cexp_const_mul (-lam) (Icc 0 T)).mul hpsi_cont
  have hprim_cont : ContinuousOn
      (fun t ↦ ∫ tau in (0 : ℝ)..t, Complex.exp (-lam * (tau : ℂ)) * psi tau) (Icc 0 T) := by
    rw [← uIcc_of_le hT]
    exact intervalIntegral.continuousOn_primitive_interval
      ((uIcc_of_le hT).symm ▸ hcont_int.integrableOn_Icc (μ := volume))
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    ((continuousOn_cexp_const_mul (-lam) (Icc 0 T)).mul hphi_cont).sub hprim_cont
  have hg_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt g 0 (Ici t) t := by
    intro t ht
    have h1 : HasDerivWithinAt (fun s : ℝ ↦ Complex.exp (-lam * (s : ℂ)))
        (-lam * Complex.exp (-lam * (t : ℂ))) (Ici t) t :=
      (hasDerivAt_cexp_const_mul (-lam) t).hasDerivWithinAt
    have h2 : HasDerivWithinAt phi (lam * phi t + psi t) (Ici t) t := hode t ht
    have h3 : HasDerivWithinAt
        (fun s : ℝ ↦ ∫ tau in (0 : ℝ)..s, Complex.exp (-lam * (tau : ℂ)) * psi tau)
        (Complex.exp (-lam * (t : ℂ)) * psi t) (Ici t) t :=
      hasDerivWithinAt_primitive_cexp hpsi_cont ht
    convert ((h1.mul h2).sub h3) using 1
    ring
  have hg_const := constant_of_has_deriv_right_zero hg_cont hg_deriv
  intro t ht
  have hgt : g t = g 0 := hg_const t ht
  have hg0 : g 0 = delta := by simp [g, h0]
  rw [hg0] at hgt
  calc
    phi t = Complex.exp (lam * (t : ℂ)) * (Complex.exp (-lam * (t : ℂ)) * phi t) := by
      rw [← mul_assoc, cexp_mul_neg_cancel, one_mul]
    _ = Complex.exp (lam * (t : ℂ)) *
          (delta + ∫ tau in (0 : ℝ)..t, Complex.exp (-lam * (tau : ℂ)) * psi tau) := by
      have heq : Complex.exp (-lam * (t : ℂ)) * phi t =
          delta + ∫ tau in (0 : ℝ)..t, Complex.exp (-lam * (tau : ℂ)) * psi tau := by
        linear_combination hgt
      rw [heq]
    _ = intOpWithIC lam delta psi t := by
      simp only [intOpWithIC_apply, intOp_apply]
      ring

/-- Homogeneous zero-IC uniqueness on $[0, T]$ from right derivatives on $[0, T)$. -/
theorem eq_intOp_of_hasDerivWithinAt {lam : ℂ} {phi psi : ℝ → ℂ} {T : ℝ}
    (hT : 0 ≤ T) (hphi_cont : ContinuousOn phi (Icc 0 T))
    (hpsi_cont : ContinuousOn psi (Icc 0 T)) (h0 : phi 0 = 0)
    (hode : ∀ t ∈ Ico 0 T, HasDerivWithinAt phi (lam * phi t + psi t) (Ici t) t) :
    ∀ t ∈ Icc 0 T, phi t = intOp lam psi t := by
  intro t ht
  simpa only [intOpWithIC_apply, zero_mul, add_zero] using
    eq_intOpWithIC_of_hasDerivWithinAt hT hphi_cont hpsi_cont h0 hode t ht

/-- Homogeneous zero-IC uniqueness on $[0, T]$ from interior two-sided `HasDerivAt` on $(0, T)$. -/
theorem eq_intOp_of_hasDerivAt_Ioo {lam : ℂ} {phi psi : ℝ → ℂ} {T : ℝ}
    (hT : 0 ≤ T) (hphi_cont : ContinuousOn phi (Icc 0 T))
    (hpsi_cont : ContinuousOn psi (Icc 0 T)) (h0 : phi 0 = 0)
    (hode : ∀ t ∈ Ioo 0 T, HasDerivAt phi (lam * phi t + psi t) t) :
    ∀ t ∈ Icc 0 T, phi t = intOp lam psi t := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [h0]
  · have h_eps : ∀ ε ∈ Ioo 0 t,
        Complex.exp (-lam * (t : ℂ)) * (phi t - intOp lam psi t) =
          Complex.exp (-lam * (ε : ℂ)) * (phi ε - intOp lam psi ε) := by
      intro ε hε
      have hd : ∀ s ∈ Ico ε t,
          HasDerivWithinAt (fun x ↦ phi x - intOp lam psi x)
            (lam * (phi s - intOp lam psi s)) (Ici s) s := by
        intro s hs
        have hs_Ioo : s ∈ Ioo 0 T := ⟨hε.1.trans_le hs.1, hs.2.trans_le ht.2⟩
        have hs_Ico : s ∈ Ico 0 T := ⟨hs_Ioo.1.le, hs_Ioo.2⟩
        have h1 : HasDerivWithinAt phi (lam * phi s + psi s) (Ici s) s :=
          (hode s hs_Ioo).hasDerivWithinAt
        have h2 : HasDerivWithinAt (intOp lam psi) (lam * intOp lam psi s + psi s) (Ici s) s :=
          hasDerivWithinAt_intOp lam hpsi_cont hs_Ico
        convert h1.sub h2 using 1
        ring
      let g : ℝ → ℂ := fun s ↦ Complex.exp (-lam * (s : ℂ)) * (phi s - intOp lam psi s)
      have hIcc_sub : Icc ε t ⊆ Icc 0 T := Icc_subset_Icc hε.1.le ht.2
      have hg_cont : ContinuousOn g (Icc ε t) :=
        ((continuousOn_cexp_const_mul (-lam) (Icc ε t)).mul
          ((hphi_cont.sub (continuousOn_intOp lam hT hpsi_cont)).mono hIcc_sub))
      have hg_deriv : ∀ s ∈ Ico ε t, HasDerivWithinAt g 0 (Ici s) s := by
        intro s hs
        have hexp : HasDerivWithinAt (fun x : ℝ ↦ Complex.exp (-lam * (x : ℂ)))
            (-lam * Complex.exp (-lam * (s : ℂ))) (Ici s) s :=
          (hasDerivAt_cexp_const_mul (-lam) s).hasDerivWithinAt
        convert hexp.mul (hd s hs) using 1
        ring
      exact constant_of_has_deriv_right_zero hg_cont hg_deriv t (right_mem_Icc.mpr hε.2.le)
    let g : ℝ → ℂ := fun s ↦ Complex.exp (-lam * (s : ℂ)) * (phi s - intOp lam psi s)
    have hg_cont0 : ContinuousWithinAt g (Icc 0 T) 0 :=
      ((continuousOn_cexp_const_mul (-lam) (Icc 0 T)).mul
        (hphi_cont.sub (continuousOn_intOp lam hT hpsi_cont))) 0 (left_mem_Icc.mpr hT)
    have hg_tend_0 : Tendsto g (𝓝[>] 0) (𝓝 0) := by
      have hg0 : g 0 = 0 := by simp [g, h0]
      rw [← hg0]
      exact hg_cont0.mono_left (nhdsWithin_le_of_mem
        (mem_nhdsWithin.mpr ⟨Ioo (-1) T, isOpen_Ioo, ⟨by norm_num, ht_pos.trans_le ht.2⟩,
          fun x hx ↦ ⟨hx.2.le, hx.1.2.le⟩⟩))
    have hg_ev : g =ᶠ[𝓝[>] 0] fun _ ↦ g t := by
      filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε hε
      exact (h_eps ε hε).symm
    have hgt0 : g t = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' hg_ev.symm) hg_tend_0
    have hmul := congr_arg (fun z : ℂ ↦ Complex.exp (lam * (t : ℂ)) * z) hgt0
    simp only [g, mul_zero] at hmul
    rw [← mul_assoc, cexp_mul_neg_cancel, one_mul, sub_eq_zero] at hmul
    exact hmul

/-- Real-valued homogeneous zero-IC uniqueness on $[0, T]$ from `HasDerivWithinAt`. -/
theorem eq_realIntOp_of_hasDerivWithinAt {mu : ℝ} {phi psi : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hphi_cont : ContinuousOn phi (Icc 0 T))
    (hpsi_cont : ContinuousOn psi (Icc 0 T)) (h0 : phi 0 = 0)
    (hode : ∀ t ∈ Ico 0 T, HasDerivWithinAt phi (mu * phi t + psi t) (Ici t) t) :
    ∀ t ∈ Icc 0 T, phi t = realIntOp mu psi t := by
  intro t ht
  have hc : (phi t : ℂ) = intOp (mu : ℂ) (fun s ↦ (psi s : ℂ)) t := by
    refine eq_intOp_of_hasDerivWithinAt hT
      (Complex.ofRealCLM.continuous.comp_continuousOn hphi_cont)
      (Complex.ofRealCLM.continuous.comp_continuousOn hpsi_cont) (by simp [h0]) ?_ t ht
    intro s hs
    convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt s (hode s hs) using 1
    simp
  rw [intOp_ofReal, Complex.ofReal_inj] at hc
  exact hc

/-- Real-valued homogeneous zero-IC uniqueness on $[0, T]$ from interior `HasDerivAt`. -/
theorem eq_realIntOp_of_hasDerivAt_Ioo {mu : ℝ} {phi psi : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hphi_cont : ContinuousOn phi (Icc 0 T))
    (hpsi_cont : ContinuousOn psi (Icc 0 T)) (h0 : phi 0 = 0)
    (hode : ∀ t ∈ Ioo 0 T, HasDerivAt phi (mu * phi t + psi t) t) :
    ∀ t ∈ Icc 0 T, phi t = realIntOp mu psi t := by
  intro t ht
  have hc : (phi t : ℂ) = intOp (mu : ℂ) (fun s ↦ (psi s : ℂ)) t := by
    refine eq_intOp_of_hasDerivAt_Ioo hT
      (Complex.ofRealCLM.continuous.comp_continuousOn hphi_cont)
      (Complex.ofRealCLM.continuous.comp_continuousOn hpsi_cont) (by simp [h0]) ?_ t ht
    intro s hs
    convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hode s hs) using 1
    simp
  rw [intOp_ofReal, Complex.ofReal_inj] at hc
  exact hc

/-- Real-valued homogeneous zero-IC uniqueness on $[0, T]$ from interior `HasDerivAt` via
`ODE.eq_forwardIntegratingFactor_of_hasDerivAt_Icc`. -/
theorem eq_realIntOp_of_hasDerivAt_Icc {mu : ℝ} {phi psi : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hphi_cont : ContinuousOn phi (Icc 0 T))
    (hpsi_cont : ContinuousOn psi (Icc 0 T)) (h0 : phi 0 = 0)
    (hode : ∀ t ∈ Ioo 0 T, HasDerivAt phi (mu * phi t + psi t) t) :
    ∀ t ∈ Icc 0 T, phi t = realIntOp mu psi t :=
  ODE.eq_forwardIntegratingFactor_of_hasDerivAt_Icc hT continuousOn_const hpsi_cont
    hphi_cont h0 hode

/-- Commutativity $\mathcal{I}_{\lambda_1} \circ \mathcal{I}_{\lambda_2} =
\mathcal{I}_{\lambda_2} \circ \mathcal{I}_{\lambda_1}$ on continuous functions on $[0, T]$. -/
theorem commute_intOp (lam₁ lam₂ : ℂ) {psi : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hpsi : ContinuousOn psi (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, intOp lam₁ (intOp lam₂ psi) t = intOp lam₂ (intOp lam₁ psi) t := by
  rcases eq_or_ne lam₁ lam₂ with rfl | hne
  · intro t _; rfl
  · let w : ℝ → ℂ := fun t ↦ (intOp lam₁ psi t - intOp lam₂ psi t) / (lam₁ - lam₂)
    have h1_cont := continuousOn_intOp lam₁ hT hpsi
    have h2_cont := continuousOn_intOp lam₂ hT hpsi
    have hw_cont : ContinuousOn w (Icc 0 T) :=
      (h1_cont.sub h2_cont).div_const (lam₁ - lam₂)
    have hw0 : w 0 = 0 := by simp [w]
    have hdiff : lam₁ - lam₂ ≠ 0 := sub_ne_zero.mpr hne
    have hw_ode₁ : ∀ t ∈ Ico 0 T,
        HasDerivWithinAt w (lam₁ * w t + intOp lam₂ psi t) (Ici t) t := by
      intro t ht
      have d1 := hasDerivWithinAt_intOp lam₁ hpsi ht
      have d2 := hasDerivWithinAt_intOp lam₂ hpsi ht
      convert ((d1.sub d2).div_const (lam₁ - lam₂)) using 1
      simp only [w]
      field_simp [hdiff]
      ring
    have hw_ode₂ : ∀ t ∈ Ico 0 T,
        HasDerivWithinAt w (lam₂ * w t + intOp lam₁ psi t) (Ici t) t := by
      intro t ht
      have d1 := hasDerivWithinAt_intOp lam₁ hpsi ht
      have d2 := hasDerivWithinAt_intOp lam₂ hpsi ht
      convert ((d1.sub d2).div_const (lam₁ - lam₂)) using 1
      simp only [w]
      field_simp [hdiff]
      ring
    intro t ht
    have e1 := eq_intOp_of_hasDerivWithinAt hT hw_cont h2_cont hw0 hw_ode₁ t ht
    have e2 := eq_intOp_of_hasDerivWithinAt hT hw_cont h1_cont hw0 hw_ode₂ t ht
    exact e1.symm.trans e2

/-- Real commutativity $\mathcal{I}_{\mu_1} \circ \mathcal{I}_{\mu_2} =
\mathcal{I}_{\mu_2} \circ \mathcal{I}_{\mu_1}$ on continuous functions on $[0, T]$. -/
theorem commute_realIntOp (mu₁ mu₂ : ℝ) {psi : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hpsi : ContinuousOn psi (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, realIntOp mu₁ (realIntOp mu₂ psi) t = realIntOp mu₂ (realIntOp mu₁ psi) t := by
  intro t ht
  have h := commute_intOp (mu₁ : ℂ) (mu₂ : ℂ) hT
    (Complex.ofRealCLM.continuous.comp_continuousOn hpsi) t ht
  change intOp (mu₁ : ℂ) (intOp (mu₂ : ℂ) (fun s ↦ (psi s : ℂ))) t =
      intOp (mu₂ : ℂ) (intOp (mu₁ : ℂ) (fun s ↦ (psi s : ℂ))) t at h
  have hl : intOp (mu₁ : ℂ) (intOp (mu₂ : ℂ) (fun s ↦ (psi s : ℂ))) t =
      (realIntOp mu₁ (realIntOp mu₂ psi) t : ℂ) := by
    have hsub : intOp (mu₂ : ℂ) (fun s ↦ (psi s : ℂ)) =
        fun s ↦ (realIntOp mu₂ psi s : ℂ) := funext fun s ↦ intOp_ofReal mu₂ psi s
    rw [hsub, intOp_ofReal]
  have hr : intOp (mu₂ : ℂ) (intOp (mu₁ : ℂ) (fun s ↦ (psi s : ℂ))) t =
      (realIntOp mu₂ (realIntOp mu₁ psi) t : ℂ) := by
    have hsub : intOp (mu₁ : ℂ) (fun s ↦ (psi s : ℂ)) =
        fun s ↦ (realIntOp mu₁ psi s : ℂ) := funext fun s ↦ intOp_ofReal mu₁ psi s
    rw [hsub, intOp_ofReal]
  rw [hl, hr, Complex.ofReal_inj] at h
  exact h

/-- Operator norm inequality (`ms.tex:283`):
$|\mathcal{I}_\lambda \psi(t)| \le \mathcal{I}_{\mathrm{Re}(\lambda)} |\psi|(t)$ for
$t \ge 0$. -/
theorem norm_intOp_le_realIntOp (lam : ℂ) (psi : ℝ → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖intOp lam psi t‖ ≤ realIntOp lam.re (fun tau ↦ ‖psi tau‖) t := by
  rw [intOp_apply, realIntOp_apply, norm_mul, Complex.norm_exp]
  have hre_t : (lam * (t : ℂ)).re = lam.re * t := by simp
  rw [hre_t]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hnorm_int := intervalIntegral.norm_integral_le_integral_norm (μ := volume) ht
    (f := fun tau : ℝ ↦ Complex.exp (-lam * (tau : ℂ)) * psi tau)
  have hfun : (fun tau : ℝ ↦ ‖Complex.exp (-lam * (tau : ℂ)) * psi tau‖) =
      fun tau : ℝ ↦ Real.exp (-lam.re * tau) * ‖psi tau‖ := by
    ext tau
    rw [norm_mul, Complex.norm_exp]
    simp
  rwa [hfun] at hnorm_int

/-- Pointwise norm inequality for `ContinuousOn psi (Icc 0 T)`. -/
theorem norm_intOp_le_realIntOp_of_continuousOn (lam : ℂ) {psi : ℝ → ℂ} {T : ℝ}
    (_hpsi : ContinuousOn psi (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖intOp lam psi t‖ ≤ realIntOp lam.re (fun tau ↦ ‖psi tau‖) t :=
  norm_intOp_le_realIntOp lam psi ht.1

/-- Monotonicity of `realIntOp mu` on $[0, t]$ for $t \ge 0$. -/
theorem realIntOp_mono (mu : ℝ) {f g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable (fun tau ↦ Real.exp (-mu * tau) * f tau) volume 0 t)
    (hg : IntervalIntegrable (fun tau ↦ Real.exp (-mu * tau) * g tau) volume 0 t)
    (hle : ∀ tau ∈ Icc 0 t, f tau ≤ g tau) :
    realIntOp mu f t ≤ realIntOp mu g t := by
  rw [realIntOp_apply, realIntOp_apply]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine intervalIntegral.integral_mono_on ht hf hg fun tau htau ↦ ?_
  exact mul_le_mul_of_nonneg_left (hle tau htau) (Real.exp_pos _).le

/-- Monotonicity of `realIntOp mu` for `ContinuousOn` functions on $[0, T]$. -/
theorem realIntOp_mono_of_continuousOn (mu : ℝ) {f g : ℝ → ℝ} {T : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hle : ∀ tau ∈ Icc 0 T, f tau ≤ g tau) {t : ℝ} (ht : t ∈ Icc 0 T) :
    realIntOp mu f t ≤ realIntOp mu g t :=
  realIntOp_mono mu ht.1 (intervalIntegrable_rexp_mul hf ht) (intervalIntegrable_rexp_mul hg ht)
    fun tau htau ↦ hle tau ⟨htau.1, htau.2.trans ht.2⟩

/-- Nonnegativity of `realIntOp mu` for nonnegative integrands on $[0, t]$ ($t \ge 0$). -/
theorem realIntOp_nonneg (mu : ℝ) {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ tau ∈ Icc 0 t, 0 ≤ f tau) :
    0 ≤ realIntOp mu f t := by
  rw [realIntOp_apply]
  refine mul_nonneg (Real.exp_pos _).le ?_
  refine intervalIntegral.integral_nonneg ht fun tau htau ↦ ?_
  exact mul_nonneg (Real.exp_pos _).le (hf tau htau)

/-! ### 3. Factorization of $n$-th Order Constant-Coefficient Linear Operators -/

private lemma polyDiffOp_mul_X_sub_C_at (Q : ℂ[X]) (r : ℂ) {y : ℝ → ℂ} {t : ℝ}
    (hy : ContDiffAt ℝ (Q.natDegree + 1 : ℕ) y t) :
    PaperLib.ODE.polyDiffOp (Q * (X - C r)) y t =
      PaperLib.ODE.polyDiffOp Q (fun s ↦ deriv y s - r * y s) t := by
  have hhy : ContDiffAt ℝ ((Q.natDegree : ℕ∞ω) + 1) y t := by exact_mod_cast hy
  have hdy : ContDiffAt ℝ Q.natDegree (deriv y) t := hhy.derivWithin (by rfl)
  have hry : ContDiffAt ℝ Q.natDegree (fun s ↦ r * y s) t :=
    (hhy.of_le le_self_add).const_smul r
  have hmul : Q * (X - C r) = Q * X - C r * Q := by ring
  rw [hmul, PaperLib.ODE.polyDiffOp_sub_left, PaperLib.ODE.polyDiffOp_mul_X,
    PaperLib.ODE.polyDiffOp_C_mul, ← PaperLib.ODE.polyDiffOp_const_mul]
  exact (PaperLib.ODE.polyDiffOp_sub Q hdy hry).symm

/-- Exact inverse formula for factored constant-coefficient linear ODEs:
if $P = \prod_{j=0}^{n-1} (X - C(\lambda_j))$, $y$ is $C^n$ on $[0, T]$, $y^{(k)}(0) = 0$ for
$k < n$, and $P(\mathrm{D})y = r$ on $[0, T]$ with $r$ continuous on $[0, T]$, then
$y = (\mathcal{I}_{\lambda_{n-1}} \circ \cdots \circ \mathcal{I}_{\lambda_0}) r$ on $[0, T]$. -/
theorem polyDiffOp_prod_eq_iterated_intOp :
    ∀ (n : ℕ) (roots : Fin n → ℂ) {y r : ℝ → ℂ} {T : ℝ},
      0 ≤ T →
      (∀ t ∈ Icc 0 T, ContDiffAt ℝ n y t) →
      (∀ k < n, iteratedDeriv k y 0 = 0) →
      ContinuousOn r (Icc 0 T) →
      (∀ t ∈ Icc 0 T, PaperLib.ODE.polyDiffOp (∏ j : Fin n, (X - C (roots j))) y t = r t) →
      ∀ t ∈ Icc 0 T, y t = (List.ofFn roots).foldl (fun acc lam ↦ intOp lam acc) r t
  | 0, roots, y, r, T, _hT, _hy_cd, _hy0, _hr_cont, hode, t, ht => by
    have h1 : (∏ j : Fin 0, (X - C (roots j))) = 1 := Finset.prod_empty
    have hode_t := hode t ht
    rw [h1, PaperLib.ODE.polyDiffOp_one] at hode_t
    simpa [List.ofFn_zero] using hode_t
  | n + 1, roots, y, r, T, hT, hy_cd, hy0, hr_cont, hode, t, ht => by
    let roots' : Fin n → ℂ := fun j ↦ roots j.castSucc
    let lamLast : ℂ := roots (Fin.last n)
    let Q : ℂ[X] := ∏ j : Fin n, (X - C (roots' j))
    let z : ℝ → ℂ := fun s ↦ deriv y s - lamLast * y s
    have hQ_deg : Q.natDegree = n := by
      rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (roots' j)]
      simp
    have hprod : (∏ j : Fin (n + 1), (X - C (roots j))) = Q * (X - C lamLast) :=
      Fin.prod_univ_castSucc fun j ↦ X - C (roots j)
    have hz_cd : ∀ s ∈ Icc 0 T, ContDiffAt ℝ n z s := by
      intro s hs
      have hs_succ : ContDiffAt ℝ ((n : ℕ∞ω) + 1) y s := by exact_mod_cast hy_cd s hs
      have hdy : ContDiffAt ℝ n (deriv y) s := hs_succ.derivWithin (by rfl)
      have hsy := (hs_succ.of_le le_self_add).const_smul lamLast
      exact hdy.sub hsy
    have hz0 : ∀ k < n, iteratedDeriv k z 0 = 0 := by
      intro k hk
      have h0_succ : ContDiffAt ℝ ((n : ℕ∞ω) + 1) y 0 := by
        exact_mod_cast hy_cd 0 (left_mem_Icc.mpr hT)
      have hdy0 : ContDiffAt ℝ k (deriv y) 0 :=
        (h0_succ.derivWithin (by rfl)).of_le (by exact_mod_cast hk.le)
      have hsy0 : ContDiffAt ℝ k (fun s ↦ lamLast * y s) 0 :=
        (h0_succ.of_le (by exact_mod_cast (Nat.le_succ_of_le hk.le))).const_smul lamLast
      change iteratedDeriv k (deriv y - fun s ↦ lamLast * y s) 0 = 0
      rw [iteratedDeriv_sub hdy0 hsy0, ← iteratedDeriv_succ', iteratedDeriv_const_mul_field]
      rw [hy0 (k + 1) (Nat.succ_lt_succ hk), hy0 k (Nat.lt_succ_of_lt hk), mul_zero, sub_zero]
    have hz_ode : ∀ s ∈ Icc 0 T, PaperLib.ODE.polyDiffOp Q z s = r s := by
      intro s hs
      have hs_Q : ContDiffAt ℝ (Q.natDegree + 1 : ℕ) y s := by
        rw [hQ_deg]; exact hy_cd s hs
      rw [← polyDiffOp_mul_X_sub_C_at Q lamLast hs_Q, ← hprod]
      exact hode s hs
    have hz_eq : ∀ s ∈ Icc 0 T,
        z s = (List.ofFn roots').foldl (fun acc lam ↦ intOp lam acc) r s :=
      polyDiffOp_prod_eq_iterated_intOp n roots' hT hz_cd hz0 hr_cont hz_ode
    have hz_cont : ContinuousOn z (Icc 0 T) :=
      fun s hs ↦ (hz_cd s hs).continuousAt.continuousWithinAt
    have hy_cont : ContinuousOn y (Icc 0 T) := fun s hs ↦
      ((hy_cd s hs).continuousAt).continuousWithinAt
    have hy_ode1 : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (lamLast * y s + z s) (Ici s) s := by
      intro s hs
      have hs_succ : ContDiffAt ℝ ((n : ℕ∞ω) + 1) y s := by
        exact_mod_cast hy_cd s (mem_Icc_of_Ico hs)
      have hy_diff : DifferentiableAt ℝ y s := hs_succ.differentiableAt (by simp)
      have hderiv : HasDerivAt y (deriv y s) s := hy_diff.hasDerivAt
      have heq : deriv y s = lamLast * y s + z s := by simp [z]
      rw [heq] at hderiv
      exact hderiv.hasDerivWithinAt
    have hy_int : y t = intOp lamLast z t :=
      eq_intOp_of_hasDerivWithinAt hT hy_cont hz_cont (hy0 0 (Nat.zero_lt_succ n)) hy_ode1 t ht
    have hfold_congr : intOp lamLast z t =
        intOp lamLast ((List.ofFn roots').foldl (fun acc lam ↦ intOp lam acc) r) t := by
      simp only [intOp_apply]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      rw [hz_eq s ⟨hs.1, hs.2.trans ht.2⟩]
    have hlist : List.ofFn roots = List.ofFn roots' ++ [lamLast] := by
      simpa [roots', lamLast] using List.ofFn_succ' roots
    rw [hy_int, hfold_congr, hlist, List.foldl_append]
    rfl

private lemma iteratedDeriv_ofReal_eq (k : ℕ) (y : ℝ → ℝ) :
    iteratedDeriv k (fun t ↦ (y t : ℂ)) = fun x ↦ Complex.ofReal (iteratedDeriv k y x) := by
  induction k generalizing y with
  | zero => ext x; simp
  | succ k ih =>
    have hderiv : deriv (fun t ↦ (y t : ℂ)) = fun t ↦ Complex.ofReal (deriv y t) := by
      ext t
      by_cases hd : DifferentiableAt ℝ y t
      · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
      · have hnd : ¬DifferentiableAt ℝ (fun s ↦ (y s : ℂ)) t := by
          intro hcd
          have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcd.hasDerivAt
          have hfun : (Complex.reCLM ∘ fun s ↦ (y s : ℂ)) = y := by ext s; simp
          rw [hfun] at hre
          exact hd hre.differentiableAt
        rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd,
          Complex.ofReal_zero]
    rw [iteratedDeriv_succ', hderiv, ih (deriv y)]
    ext x
    rw [iteratedDeriv_succ']

/-- Pointwise complexification compatibility for `PaperLib.ODE.realPolyDiffOp` at `x`. -/
theorem polyDiffOp_map_ofReal_at (P : ℝ[X]) {y : ℝ → ℝ} {x : ℝ}
    (_hy : ContDiffAt ℝ P.natDegree y x) :
    PaperLib.ODE.polyDiffOp (P.map (algebraMap ℝ ℂ)) (fun t ↦ (y t : ℂ)) x =
      (PaperLib.ODE.realPolyDiffOp P y x : ℂ) := by
  rw [PaperLib.ODE.polyDiffOp_apply, PaperLib.ODE.realPolyDiffOp_apply,
    natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective P, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_map, Complex.coe_algebraMap, iteratedDeriv_ofReal_eq, Complex.ofReal_mul]

/-- Real-valued version of `polyDiffOp_prod_eq_iterated_intOp`: if a monic real polynomial $P$
has complex roots `roots : Fin n → ℂ` and $P(\mathrm{D})y = r$ on $[0, T]$ with $y$ locally
$C^n$ on $[0, T]$ and homogeneous initial conditions at $t = 0$, then $(y(t) : \mathbb{C})$
equals the iterated $\mathcal{I}_{\lambda_j}$ application to $(r(t) : \mathbb{C})$. -/
theorem realPolyDiffOp_prod_eq_iterated_intOp {n : ℕ} {P : ℝ[X]} (roots : Fin n → ℂ)
    (hP : P.map (algebraMap ℝ ℂ) = ∏ j : Fin n, (X - C (roots j)))
    {y r : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hy : ∀ t ∈ Icc 0 T, ContDiffAt ℝ n y t)
    (hy0 : ∀ k < n, iteratedDeriv k y 0 = 0)
    (hr_cont : ContinuousOn r (Icc 0 T))
    (hode : ∀ t ∈ Icc 0 T, PaperLib.ODE.realPolyDiffOp P y t = r t) :
    ∀ t ∈ Icc 0 T,
      (y t : ℂ) = (List.ofFn roots).foldl (fun acc lam ↦ intOp lam acc) (fun s ↦ (r s : ℂ)) t := by
  have hP_deg : P.natDegree = n := by
    rw [← natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective P, hP,
      natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (roots j)]
    simp
  have hy_cd : ∀ t ∈ Icc 0 T, ContDiffAt ℝ n (fun s ↦ (y s : ℂ)) t := fun t ht ↦
    (Complex.ofRealCLM.contDiff.contDiffAt).comp t (hy t ht)
  have hyc0 : ∀ k < n, iteratedDeriv k (fun s ↦ (y s : ℂ)) 0 = 0 := by
    intro k hk
    rw [iteratedDeriv_ofReal_eq]
    dsimp only
    rw [hy0 k hk, Complex.ofReal_zero]
  have hrc_cont : ContinuousOn (fun s ↦ (r s : ℂ)) (Icc 0 T) :=
    Complex.continuous_ofReal.comp_continuousOn hr_cont
  have hode_c : ∀ t ∈ Icc 0 T,
      PaperLib.ODE.polyDiffOp (∏ j : Fin n, (X - C (roots j))) (fun s ↦ (y s : ℂ)) t =
        (r t : ℂ) := by
    intro t ht
    have hy_deg : ContDiffAt ℝ P.natDegree y t := hP_deg ▸ hy t ht
    rw [← hP, polyDiffOp_map_ofReal_at P hy_deg, hode t ht]
  exact polyDiffOp_prod_eq_iterated_intOp n roots hT hy_cd hyc0 hrc_cont hode_c

private lemma contDiff_succ_intOp (lam : ℂ) :
    ∀ (m : ℕ) {psi : ℝ → ℂ}, ContDiff ℝ m psi → ContDiff ℝ (m + 1 : ℕ) (intOp lam psi)
  | 0, psi, hpsi => by
    have hcont : Continuous psi := contDiff_zero.mp hpsi
    have hd : ∀ t : ℝ, HasDerivAt (intOp lam psi) (lam * intOp lam psi t + psi t) t :=
      hasDerivAt_intOp lam hcont
    have hderiv : deriv (intOp lam psi) = fun t ↦ lam * intOp lam psi t + psi t :=
      funext fun t ↦ (hd t).deriv
    have hcd1 : ContDiff ℝ ((0 : ℕ) + 1) (intOp lam psi) := by
      rw [contDiff_succ_iff_deriv]
      refine ⟨fun t ↦ (hd t).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
      rw [hderiv]
      exact contDiff_zero.mpr ((continuous_const.mul (continuous_intOp lam hcont)).add hcont)
    exact_mod_cast hcd1
  | m + 1, psi, hpsi => by
    have hcont : Continuous psi := hpsi.continuous
    have hd : ∀ t : ℝ, HasDerivAt (intOp lam psi) (lam * intOp lam psi t + psi t) t :=
      hasDerivAt_intOp lam hcont
    have hderiv : deriv (intOp lam psi) = fun t ↦ lam * intOp lam psi t + psi t :=
      funext fun t ↦ (hd t).deriv
    have ih : ContDiff ℝ (m + 1 : ℕ) (intOp lam psi) :=
      contDiff_succ_intOp lam m (hpsi.of_le (by exact_mod_cast Nat.le_succ m))
    have hcd : ContDiff ℝ ((m + 1 : ℕ) + 1) (intOp lam psi) := by
      rw [contDiff_succ_iff_deriv]
      refine ⟨fun t ↦ (hd t).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
      rw [hderiv]
      exact (ih.const_smul lam).add hpsi
    exact_mod_cast hcd

private lemma contDiff_list_foldl_intOp_of_contDiff :
    ∀ (l : List ℂ) {m : ℕ} {phi : ℝ → ℂ}, ContDiff ℝ m phi →
      ContDiff ℝ (m + l.length : ℕ) (l.foldl (fun acc lam ↦ intOp lam acc) phi)
  | [], _m, _phi, hphi => by simpa using hphi
  | lam :: tl, m, phi, hphi => by
    simp only [List.foldl_cons, List.length_cons]
    have hstep : ContDiff ℝ (m + 1 : ℕ) (intOp lam phi) := contDiff_succ_intOp lam m hphi
    have ih := contDiff_list_foldl_intOp_of_contDiff tl hstep
    have hlen : m + 1 + tl.length = m + (tl.length + 1) := by ring
    rwa [hlen] at ih

/-- Global $C^n$ regularity of iterated `intOp` applied along `roots : Fin n → ℂ` to a
continuous forcing function `r : ℝ → ℂ`. -/
theorem contDiff_foldl_intOp {n : ℕ} (roots : Fin n → ℂ) {r : ℝ → ℂ} (hr : Continuous r) :
    ContDiff ℝ n ((List.ofFn roots).foldl (fun acc lam ↦ intOp lam acc) r) := by
  have h := contDiff_list_foldl_intOp_of_contDiff (List.ofFn roots) (contDiff_zero.mpr hr)
  simpa [List.length_ofFn] using h

/-- Vanishing of all derivatives of order $k < n$ at $t = 0$ for iterated `intOp` applied to a
continuous forcing function `r : ℝ → ℂ`. -/
theorem iteratedDeriv_foldl_intOp_zero :
    ∀ {n : ℕ} (roots : Fin n → ℂ) {r : ℝ → ℂ}, Continuous r →
      ∀ k < n, iteratedDeriv k ((List.ofFn roots).foldl (fun acc lam ↦ intOp lam acc) r) 0 = 0
  | 0, _roots, _r, _hr, _k, hk => (Nat.not_lt_zero _ hk).elim
  | n + 1, roots, r, hr, k, hk => by
    let roots' : Fin n → ℂ := fun j ↦ roots j.castSucc
    let lamLast : ℂ := roots (Fin.last n)
    let z : ℝ → ℂ := (List.ofFn roots').foldl (fun acc lam ↦ intOp lam acc) r
    let y : ℝ → ℂ := intOp lamLast z
    have hlist : List.ofFn roots = List.ofFn roots' ++ [lamLast] := by
      simpa [roots', lamLast] using List.ofFn_succ' roots
    have hy_eq : (List.ofFn roots).foldl (fun acc lam ↦ intOp lam acc) r = y := by
      rw [hlist, List.foldl_append]; rfl
    rw [hy_eq]
    have hz_cd : ContDiff ℝ n z := contDiff_foldl_intOp roots' hr
    have hy_cd : ContDiff ℝ (n + 1 : ℕ) y := contDiff_succ_intOp lamLast n hz_cd
    have hderiv : deriv y = fun s ↦ lamLast * y s + z s :=
      funext fun s ↦ (hasDerivAt_intOp lamLast hz_cd.continuous s).deriv
    induction k with
    | zero => exact intOp_zero_pt lamLast z
    | succ k ihk =>
      have hk_lt : k < n := Nat.lt_of_succ_lt_succ hk
      have hy0_k : iteratedDeriv k y 0 = 0 := ihk (Nat.lt_succ_of_lt hk_lt)
      have hz0_k : iteratedDeriv k z 0 = 0 := iteratedDeriv_foldl_intOp_zero roots' hr k hk_lt
      have hle_n : (k : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast hk_lt.le
      have hly_cd : ContDiffAt ℝ k (fun s ↦ lamLast * y s) 0 :=
        ((hy_cd.of_le (by exact_mod_cast (Nat.le_succ_of_le hk_lt.le))).const_smul
          lamLast).contDiffAt
      have hz_cd_k : ContDiffAt ℝ k z 0 := (hz_cd.of_le hle_n).contDiffAt
      rw [iteratedDeriv_succ', hderiv]
      change iteratedDeriv k ((fun s ↦ lamLast * y s) + z) 0 = 0
      rw [iteratedDeriv_add hly_cd hz_cd_k, iteratedDeriv_const_mul_field, hy0_k, hz0_k,
        mul_zero, add_zero]

/-- Right-inverse property of iterated `intOp` (`Supplement A.1`, `ms.tex:283`): for any globally
continuous `r : ℝ → ℂ` and `roots : Fin n → ℂ`,
$y := (\mathcal{I}_{\lambda_{n-1}} \circ \cdots \circ \mathcal{I}_{\lambda_0}) r$ satisfies
$\bigl(\prod_{j=0}^{n-1} (\mathrm{D} - \lambda_j)\bigr) y(t) = r(t)$ for all $t \in \mathbb{R}$. -/
theorem polyDiffOp_prod_foldl_intOp :
    ∀ {n : ℕ} (roots : Fin n → ℂ) {r : ℝ → ℂ}, Continuous r →
      ∀ t : ℝ,
        PaperLib.ODE.polyDiffOp (∏ j : Fin n, (X - C (roots j)))
          ((List.ofFn roots).foldl (fun acc lam ↦ intOp lam acc) r) t = r t
  | 0, roots, _r, _hr, t => by
    have h1 : (∏ j : Fin 0, (X - C (roots j))) = 1 := Finset.prod_empty
    rw [h1, PaperLib.ODE.polyDiffOp_one]
    simp [List.ofFn_zero]
  | n + 1, roots, r, hr, t => by
    let roots' : Fin n → ℂ := fun j ↦ roots j.castSucc
    let lamLast : ℂ := roots (Fin.last n)
    let Q : ℂ[X] := ∏ j : Fin n, (X - C (roots' j))
    let z : ℝ → ℂ := (List.ofFn roots').foldl (fun acc lam ↦ intOp lam acc) r
    let y : ℝ → ℂ := intOp lamLast z
    have hlist : List.ofFn roots = List.ofFn roots' ++ [lamLast] := by
      simpa [roots', lamLast] using List.ofFn_succ' roots
    have hy_eq : (List.ofFn roots).foldl (fun acc lam ↦ intOp lam acc) r = y := by
      rw [hlist, List.foldl_append]; rfl
    rw [hy_eq]
    have hQ_deg : Q.natDegree = n := by
      rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (roots' j)]
      simp
    have hprod : (∏ j : Fin (n + 1), (X - C (roots j))) = Q * (X - C lamLast) :=
      Fin.prod_univ_castSucc fun j ↦ X - C (roots j)
    have hz_cd : ContDiff ℝ n z := contDiff_foldl_intOp roots' hr
    have hy_cd : ContDiff ℝ (n + 1 : ℕ) y := contDiff_succ_intOp lamLast n hz_cd
    have hy_Q : ContDiffAt ℝ (Q.natDegree + 1 : ℕ) y t := by
      rw [hQ_deg]; exact hy_cd.contDiffAt
    have hderiv : (fun s ↦ deriv y s - lamLast * y s) = z := funext fun s ↦ by
      rw [(hasDerivAt_intOp lamLast hz_cd.continuous s).deriv]
      ring
    rw [hprod, polyDiffOp_mul_X_sub_C_at Q lamLast hy_Q, hderiv]
    exact polyDiffOp_prod_foldl_intOp roots' hr t

/-- Characteristic root factorization over $\mathbb{C}$ for any monic complex polynomial
$P \in \mathbb{C}[X]$ of degree $n = \deg_{\mathbb{N}}(P)$
(`eq:single-linear-ode-characteristic-polynomial-factorization`). -/
theorem exists_roots_of_monic_complex (P : ℂ[X]) (hP : P.Monic) :
    ∃ roots : Fin P.natDegree → ℂ, P = ∏ j : Fin P.natDegree, (X - C (roots j)) := by
  have hsplits : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = P.natDegree := hsplits.natDegree_eq_card_roots.symm
  let l : List ℂ := P.roots.toList
  have hl_len : l.length = P.natDegree := by simp [l, hcard]
  refine ⟨fun j ↦ l.get (j.cast hl_len.symm), ?_⟩
  have hm : Multiset.ofList l = P.roots := Multiset.coe_toList P.roots
  have hprod_list : (l.map (fun r ↦ X - C r)).prod =
      ∏ j : Fin P.natDegree, (X - C (l.get (j.cast hl_len.symm))) := by
    rw [← List.prod_ofFn]
    congr 1
    refine List.ext_get (by simp [hl_len]) fun i hi1 hi2 ↦ ?_
    simp
  conv_lhs => rw [hsplits.eq_prod_roots_of_monic hP, ← hm]
  simpa using hprod_list

/-- Characteristic root factorization over $\mathbb{C}$ for any monic real polynomial
$P \in \mathbb{R}[X]$ (`eq:single-linear-ode-characteristic-polynomial-factorization`). -/
theorem exists_roots_of_monic_real (P : ℝ[X]) (hP : P.Monic) :
    ∃ roots : Fin P.natDegree → ℂ,
      P.map (algebraMap ℝ ℂ) = ∏ j : Fin P.natDegree, (X - C (roots j)) := by
  obtain ⟨roots, hroots⟩ := exists_roots_of_monic_complex (P.map (algebraMap ℝ ℂ))
    (hP.map (algebraMap ℝ ℂ))
  have hdeg : (P.map (algebraMap ℝ ℂ)).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective P
  refine ⟨fun j ↦ roots (j.cast hdeg.symm), ?_⟩
  refine hroots.trans ?_
  refine Finset.prod_equiv (Fin.castOrderIso hdeg).toEquiv (by simp) fun j _ ↦ ?_
  rfl

end Papers.arxiv_2306_03786

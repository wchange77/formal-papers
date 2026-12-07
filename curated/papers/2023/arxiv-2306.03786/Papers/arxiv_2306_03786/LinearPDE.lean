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

public import Papers.arxiv_2306_03786.Operators
public import PaperLib.Analysis.ODE.IntegratingFactor
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.ODE.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Residual-Based Error Bounds for First-Order Linear PDEs

This module formalizes Section 6 (`eq:pde-master` through Algorithm 6) of Shuheng Liu, Xiyue Huang,
and Pavlos Protopapas, *Residual-Based Error Bound for Physics-Informed Neural Networks*
(`arXiv:2306.03786v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_03786.firstOrderPdeOp`,
  `Papers.arxiv_2306_03786.firstOrderPdeOp_err_eq`,
  `Papers.arxiv_2306_03786.firstOrderPdeOp_err_eq_physicsResidual`: first-order 2D linear PDE
  operator $\mathcal{L}v = a\,\partial_x v + b\,\partial_y v + c\,v$ and residual-error identity.
* `Papers.arxiv_2306_03786.charVecField`,
  `Papers.arxiv_2306_03786.hasDerivWithinAt_comp_char`,
  `Papers.arxiv_2306_03786.pde_comp_char_ode_Icc`,
  `Papers.arxiv_2306_03786.pde_comp_char_ode`,
  `Papers.arxiv_2306_03786.errFun_comp_char_ode`: characteristic vector field $(a, b)$ and
  chain-rule reduction of the PDE and error equation along `IsIntegralCurveOn` trajectories.
* `Papers.arxiv_2306_03786.charGeneralBound`,
  `Papers.arxiv_2306_03786.charGeneralBound_eq_forwardIntegratingFactor`,
  `Papers.arxiv_2306_03786.charGeneralBound_apply_of_continuousOn`,
  `Papers.arxiv_2306_03786.pde_characteristic_errFun_eq`,
  `Papers.arxiv_2306_03786.abs_errFun_le_charGeneralBound`,
  `Papers.arxiv_2306_03786.abs_errFun_le_charGeneralBound_of_bcData`,
  `Papers.arxiv_2306_03786.abs_errFun_le_charGeneralBound_of_hasDerivAt_Ioo`: exact
  integrating-factor formula via `ODE.forwardIntegratingFactor` and repaired general characteristic
  error bounds (Algorithm 6, `alg:linear-first-order-pde-general`), including literal Eq. (29)
  boundary-data and interior-derivative variants.
* `Papers.arxiv_2306_03786.charGeneralBound_le_constBound_sharp`,
  `Papers.arxiv_2306_03786.charGeneralBound_le_constBound`,
  `Papers.arxiv_2306_03786.abs_errFun_at_equilibrium`,
  `Papers.arxiv_2306_03786.abs_errFun_le_constBound_of_reach_or_eq`,
  `Papers.arxiv_2306_03786.abs_errFun_le_constBound_of_bcData`,
  `Papers.arxiv_2306_03786.abs_errFun_le_constBound_sSup_of_reach_or_eq`,
  `Papers.arxiv_2306_03786.abs_errFun_le_constBound_sSup_of_isCompact`: tightness of the
  characteristic bound over the constant residual bound and repaired constant PDE bounds
  (Algorithm 5, `alg:linear-first-order-pde-constant`) under $c > 0$ and forward characteristic
  reachability or equilibrium.

## Source correspondence

* `ms.tex` Section 6 (`eq:pde-master`, `eq:pde-bc-master`, lines 494–533): first-order 2D linear
  PDE with Dirichlet boundary data on $\Gamma \subset \partial\Omega$ and reduction along
  characteristic integral curves.
* `ms.tex` Section 6 (`alg:linear-first-order-pde-constant`, lines 535–554): constant residual
  bound over $\Omega$.
* `ms.tex` Section 6 (`alg:linear-first-order-pde-general`, lines 556–574): characteristic integral
  error bound along integral curves starting on $\Gamma$.

## Formalization Notes

Two statements in `ms.tex` Section 6 require repair and are formalized here in their corrected
forms (see `ErrataCounterexamples.lean` and `README.md` (`## Formalization Notes`) for
counterexamples to the unamended wording):
1. Algorithm 5 (`alg:linear-first-order-pde-constant`) assumes only $c(x, y) \neq 0$ on $\Omega$,
   which fails when $c < 0$ (exponential growth along characteristics) or when $\Gamma$ does not
   supply forward characteristics to all points of $\Omega$;
   `abs_errFun_le_constBound_of_reach_or_eq` imposes $c > 0$ on $\Omega$ together with forward
   characteristic reachability from $\Gamma$ or equilibrium $(a, b) = (0, 0)$.
2. Line 570 of Algorithm 6 (`alg:linear-first-order-pde-general`) omits $|r|$, flips the sign of
   $c$, omits $s^*$ in the outer exponential, and writes $c(x(s), y(s))\,s$ instead of
   $\int_0^s c(\gamma(\tau))\,d\tau$; `charGeneralBound` and `abs_errFun_le_charGeneralBound`
   formalize the exact integrating-factor bound.
-/

public section

namespace Papers.arxiv_2306_03786

open MeasureTheory Set Filter
open scoped Topology

/-! ### Private Calculus Helpers -/

private lemma hasDerivWithinAt_primitive_real {f : ℝ → ℝ} {T : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s : ℝ ↦ ∫ tau in (0 : ℝ)..s, f tau) (f t) (Ici t) t := by
  have hint : IntervalIntegrable f volume 0 t :=
    (hf.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1
  have hmem : Icc 0 T ∈ 𝓝[>] t :=
    mem_nhdsWithin.mpr ⟨Ioo (t - 1) T, isOpen_Ioo, ⟨by linarith, ht.2⟩,
      fun x hx ↦ ⟨ht.1.trans hx.2.le, hx.1.2.le⟩⟩
  have hmeas : StronglyMeasurableAtFilter f (𝓝[>] t) :=
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t).filter_mono
      (nhdsWithin_le_of_mem hmem)
  have hcwa : ContinuousWithinAt f (Ioi t) t :=
    (hf t (mem_Icc_of_Ico ht)).mono_of_mem_nhdsWithin hmem
  exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hcwa

private lemma continuousOn_primitive_Icc {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) :
    ContinuousOn (fun s : ℝ ↦ ∫ tau in (0 : ℝ)..s, f tau) (Icc 0 T) := by
  rw [← uIcc_of_le hT]
  exact intervalIntegral.continuousOn_primitive_interval
    ((uIcc_of_le hT).symm ▸ hf.integrableOn_Icc (μ := volume))

private lemma rexp_neg_mul_cancel (x : ℝ) : Real.exp (-x) * Real.exp x = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-! ### 1. First-Order 2D Linear PDE Operator and Residual-Error Identity -/

/-- First-order 2D linear partial differential operator
$(\mathcal{L}v)(x, y) := a(x, y)\,\partial_x v(x, y) + b(x, y)\,\partial_y v(x, y) +
c(x, y)\,v(x, y)$ (`eq:pde-master`). -/
@[nolint defsWithUnderscore]
noncomputable def firstOrderPdeOp (a b c : ℝ × ℝ → ℝ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  a p * fderiv ℝ v p (1, 0) + b p * fderiv ℝ v p (0, 1) + c p * v p

/-- Function-level defining formula for `firstOrderPdeOp`. -/
theorem firstOrderPdeOp_def (a b c : ℝ × ℝ → ℝ) (v : ℝ × ℝ → ℝ) :
    firstOrderPdeOp a b c v = fun (p : ℝ × ℝ) ↦
      a p * fderiv ℝ v p (1, 0) + b p * fderiv ℝ v p (0, 1) + c p * v p := by rfl

/-- Pointwise evaluation of `firstOrderPdeOp`. -/
@[simp, grind =]
theorem firstOrderPdeOp_apply (a b c : ℝ × ℝ → ℝ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    firstOrderPdeOp a b c v p =
      a p * fderiv ℝ v p (1, 0) + b p * fderiv ℝ v p (0, 1) + c p * v p := by rfl

/-- Additivity of `firstOrderPdeOp` at a point where both functions are differentiable. -/
theorem firstOrderPdeOp_add (a b c : ℝ × ℝ → ℝ) {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    firstOrderPdeOp a b c (u + v) p = firstOrderPdeOp a b c u p + firstOrderPdeOp a b c v p := by
  simp only [firstOrderPdeOp_apply, fderiv_add hu hv, FunLike.coe_add, Pi.add_apply]
  ring

/-- Subtractitivity of `firstOrderPdeOp` at a point where both functions are differentiable. -/
theorem firstOrderPdeOp_sub (a b c : ℝ × ℝ → ℝ) {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    firstOrderPdeOp a b c (u - v) p = firstOrderPdeOp a b c u p - firstOrderPdeOp a b c v p := by
  simp only [firstOrderPdeOp_apply, fderiv_sub hu hv, FunLike.coe_sub, Pi.sub_apply]
  ring

/-- Scalar homogeneity of `firstOrderPdeOp` at a differentiable point. -/
theorem firstOrderPdeOp_const_mul (a b c : ℝ × ℝ → ℝ) (k : ℝ) {v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hv : DifferentiableAt ℝ v p) :
    firstOrderPdeOp a b c (fun q ↦ k * v q) p = k * firstOrderPdeOp a b c v p := by
  have hfun : (fun q ↦ k * v q) = k • v := rfl
  simp only [firstOrderPdeOp_apply, hfun, fderiv_const_smul hv, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- Linear PDE error-residual identity: if $\mathcal{L}v = f$ and $\mathcal{L}u = f + r$ at $p$
with $u, v$ differentiable at $p$, then $\mathcal{L}(u - v)(p) = r(p)$. -/
theorem firstOrderPdeOp_err_eq (a b c : ℝ × ℝ → ℝ) {u v f r : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p)
    (hv_eq : firstOrderPdeOp a b c v p = f p)
    (hu_eq : firstOrderPdeOp a b c u p = f p + r p) :
    firstOrderPdeOp a b c (errFun u v) p = r p := by
  rw [errFun_def, firstOrderPdeOp_sub a b c hu hv, hv_eq, hu_eq, add_sub_cancel_left]

/-- Linear PDE error-residual identity expressed via `NeuralNetwork.physicsResidual`. -/
theorem firstOrderPdeOp_err_eq_physicsResidual (a b c : ℝ × ℝ → ℝ) {u v f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p)
    (hv_eq : firstOrderPdeOp a b c v p = f p) :
    firstOrderPdeOp a b c (errFun u v) p =
      NeuralNetwork.physicsResidual (firstOrderPdeOp a b c) f u p := by
  rw [errFun_def, firstOrderPdeOp_sub a b c hu hv, hv_eq, NeuralNetwork.physicsResidual_apply]

/-! ### 2. Characteristic Curves and Chain-Rule ODE Reduction -/

/-- Autonomous characteristic vector field $V(s, (x, y)) := (a(x, y), b(x, y))$ associated to the
principal part $a\,\partial_x + b\,\partial_y$ of a first-order 2D linear PDE. -/
@[nolint defsWithUnderscore]
def charVecField (a b : ℝ × ℝ → ℝ) : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun _ p ↦ (a p, b p)

/-- Function-level defining formula for `charVecField`. -/
theorem charVecField_def (a b : ℝ × ℝ → ℝ) :
    charVecField a b = fun _ p ↦ (a p, b p) := by rfl

/-- Pointwise evaluation of `charVecField`. -/
@[simp, grind =]
theorem charVecField_apply (a b : ℝ × ℝ → ℝ) (s : ℝ) (p : ℝ × ℝ) :
    charVecField a b s p = (a p, b p) := by rfl

/-- Chain rule along a characteristic curve: if $\gamma'(s) = (a(\gamma(s)), b(\gamma(s)))$ within
$S$ at $s$ and $w$ is differentiable at $\gamma(s)$, then
$(w \circ \gamma)'(s) =
a(\gamma(s))\,\partial_x w(\gamma(s)) + b(\gamma(s))\,\partial_y w(\gamma(s))$. -/
theorem hasDerivWithinAt_comp_char {a b : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {w : ℝ × ℝ → ℝ}
    {S : Set ℝ} {s : ℝ}
    (hγ : HasDerivWithinAt γ (a (γ s), b (γ s)) S s)
    (hw : DifferentiableAt ℝ w (γ s)) :
    HasDerivWithinAt (w ∘ γ)
      (a (γ s) * fderiv ℝ w (γ s) (1, 0) + b (γ s) * fderiv ℝ w (γ s) (0, 1)) S s := by
  have hbasis : (a (γ s), b (γ s)) =
      a (γ s) • ((1 : ℝ), (0 : ℝ)) + b (γ s) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  convert hw.hasFDerivAt.comp_hasDerivWithinAt s hγ using 1
  rw [hbasis, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Reduction of a first-order 2D linear PDE along a characteristic curve $\gamma$ on $[0, s^*]$
to a 1D first-order linear ODE within $[0, s^*]$: if $\gamma$ is an integral curve of $(a, b)$ on
$[0, s^*]$ and $\mathcal{L}w = g$ along $\gamma$, then
$(w \circ \gamma)'(s) = -c(\gamma(s))\,w(\gamma(s)) + g(\gamma(s))$ within $[0, s^*]$ for all
$s \in [0, s^*]$. -/
theorem pde_comp_char_ode_Icc {a b c : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {w g : ℝ × ℝ → ℝ} {sStar : ℝ}
    (hγ : IsIntegralCurveOn γ (charVecField a b) (Icc 0 sStar))
    (hw : ∀ s ∈ Icc 0 sStar, DifferentiableAt ℝ w (γ s))
    (hpde : ∀ s ∈ Icc 0 sStar, firstOrderPdeOp a b c w (γ s) = g (γ s)) :
    ∀ s ∈ Icc 0 sStar,
      HasDerivWithinAt (w ∘ γ) (-c (γ s) * (w ∘ γ) s + g (γ s)) (Icc 0 sStar) s := by
  intro s hs
  have hγ_s : HasDerivWithinAt γ (a (γ s), b (γ s)) (Icc 0 sStar) s := by
    simpa using hγ s hs
  have hd_Icc := hasDerivWithinAt_comp_char hγ_s (hw s hs)
  have hval : a (γ s) * fderiv ℝ w (γ s) (1, 0) + b (γ s) * fderiv ℝ w (γ s) (0, 1) =
      -c (γ s) * (w ∘ γ) s + g (γ s) := by
    have hp := hpde s hs
    simp only [firstOrderPdeOp_apply] at hp
    change _ = -c (γ s) * w (γ s) + g (γ s)
    linear_combination hp
  rwa [hval] at hd_Icc

/-- Reduction of a first-order 2D linear PDE along a characteristic curve $\gamma$ to a 1D
first-order linear ODE: if $\gamma$ is an integral curve of $(a, b)$ on $[0, s^*]$ and
$\mathcal{L}w = g$ along $\gamma$, then
$(w \circ \gamma)'(s) = -c(\gamma(s))\,w(\gamma(s)) + g(\gamma(s))$ for $s \in [0, s^*)$. -/
theorem pde_comp_char_ode {a b c : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {w g : ℝ × ℝ → ℝ} {sStar : ℝ}
    (hγ : IsIntegralCurveOn γ (charVecField a b) (Icc 0 sStar))
    (hw : ∀ s ∈ Icc 0 sStar, DifferentiableAt ℝ w (γ s))
    (hpde : ∀ s ∈ Icc 0 sStar, firstOrderPdeOp a b c w (γ s) = g (γ s)) :
    ∀ s ∈ Ico 0 sStar,
      HasDerivWithinAt (w ∘ γ) (-c (γ s) * (w ∘ γ) s + g (γ s)) (Ici s) s := by
  intro s hs
  have hmem : Icc 0 sStar ∈ 𝓝[Ici s] s :=
    mem_nhdsWithin.mpr ⟨Iio sStar, isOpen_Iio, hs.2, fun y hy ↦ ⟨hs.1.trans hy.2, hy.1.le⟩⟩
  exact (pde_comp_char_ode_Icc hγ hw hpde s (mem_Icc_of_Ico hs)).mono_of_mem_nhdsWithin hmem

/-- Characteristic ODE satisfied by the approximation error $\eta = u - v$ along $\gamma$:
if $\mathcal{L}\eta = r$ along $\gamma([0, s^*])$, then
$(\eta \circ \gamma)'(s) = -c(\gamma(s))\,\eta(\gamma(s)) + r(\gamma(s))$ for $s \in [0, s^*)$. -/
theorem errFun_comp_char_ode {a b c : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {u v r : ℝ × ℝ → ℝ} {sStar : ℝ}
    (hγ : IsIntegralCurveOn γ (charVecField a b) (Icc 0 sStar))
    (hu : ∀ s ∈ Icc 0 sStar, DifferentiableAt ℝ u (γ s))
    (hv : ∀ s ∈ Icc 0 sStar, DifferentiableAt ℝ v (γ s))
    (hpde : ∀ s ∈ Icc 0 sStar, firstOrderPdeOp a b c (errFun u v) (γ s) = r (γ s)) :
    ∀ s ∈ Ico 0 sStar,
      HasDerivWithinAt (errFun u v ∘ γ)
        (-c (γ s) * (errFun u v ∘ γ) s + r (γ s)) (Ici s) s :=
  pde_comp_char_ode hγ (fun s hs ↦ by rw [errFun_def]; exact (hu s hs).sub (hv s hs)) hpde

/-! ### 3. Repaired General Characteristic Integral Bound (Algorithm 6) -/

/-- Repaired characteristic integral error bound (Algorithm 6,
`alg:linear-first-order-pde-general`), instantiated via `ODE.forwardIntegratingFactor`:
$$\mathcal{B}(\gamma(s^*)) := \int_0^{s^*} \exp\!\left(-\int_\tau^{s^*} c(\gamma(\xi))\,d\xi\right)
|r(\gamma(\tau))|\,d\tau = \exp\!\left(-\int_0^{s^*} c(\gamma(\tau))\,d\tau\right)
\int_0^{s^*} \exp\!\left(\int_0^s c(\gamma(\tau))\,d\tau\right) |r(\gamma(s))|\,ds.$$ -/
@[nolint defsWithUnderscore]
noncomputable def charGeneralBound (c r : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) (sStar : ℝ) : ℝ :=
  ODE.forwardIntegratingFactor 0 (fun s ↦ -c (γ s)) (fun s ↦ |r (γ s)|) 0 sStar

/-- Function-level defining formula for `charGeneralBound`. -/
theorem charGeneralBound_def (c r : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) :
    charGeneralBound c r γ = fun (sStar : ℝ) ↦
      ODE.forwardIntegratingFactor 0 (fun s ↦ -c (γ s)) (fun s ↦ |r (γ s)|) 0 sStar := by
  rfl

/-- Pointwise evaluation of `charGeneralBound`. -/
@[simp, grind =]
theorem charGeneralBound_apply (c r : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) (sStar : ℝ) :
    charGeneralBound c r γ sStar =
      ODE.forwardIntegratingFactor 0 (fun s ↦ -c (γ s)) (fun s ↦ |r (γ s)|) 0 sStar := by
  rfl

/-- Definitional identification of `charGeneralBound` with `ODE.forwardIntegratingFactor`. -/
theorem charGeneralBound_eq_forwardIntegratingFactor (c r : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ)
    (sStar : ℝ) :
    charGeneralBound c r γ sStar =
      ODE.forwardIntegratingFactor 0 (fun s ↦ -c (γ s)) (fun s ↦ |r (γ s)|) 0 sStar := by
  rfl

/-- Factored exponential-integral representation of `charGeneralBound` when $s^* \ge 0$ and
$c \circ \gamma$ is continuous on $[0, s^*]$. -/
theorem charGeneralBound_apply_of_continuousOn {c r : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {sStar : ℝ}
    (hsStar : 0 ≤ sStar) (hc_cont : ContinuousOn (c ∘ γ) (Icc 0 sStar)) :
    charGeneralBound c r γ sStar =
      Real.exp (-∫ u in (0 : ℝ)..sStar, c (γ u)) *
        ∫ s in (0 : ℝ)..sStar, Real.exp (∫ u in (0 : ℝ)..s, c (γ u)) * |r (γ s)| := by
  have hint : IntervalIntegrable (fun s ↦ -c (γ s)) volume 0 sStar :=
    (hc_cont.neg).intervalIntegrable_of_Icc hsStar
  rw [charGeneralBound_apply, ODE.forwardIntegratingFactor_eq_exp_mul hint, zero_add,
    intervalIntegral.integral_neg]
  congr 2
  ext s
  rw [intervalIntegral.integral_neg, neg_neg]

/-- Nonnegativity of `charGeneralBound` for $s^* \ge 0$. -/
theorem charGeneralBound_nonneg (c r : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) {sStar : ℝ}
    (hsStar : 0 ≤ sStar) :
    0 ≤ charGeneralBound c r γ sStar := by
  rw [charGeneralBound_apply, ODE.forwardIntegratingFactor_apply, zero_mul, zero_add]
  refine intervalIntegral.integral_nonneg hsStar fun s _ ↦ ?_
  exact mul_nonneg (Real.exp_pos _).le (abs_nonneg _)

/-- Exact characteristic integral representation of the approximation error $\eta = u - v$ along
a characteristic curve $\gamma : [0, s^*] \to \mathbb{R}^2$ starting on the Dirichlet boundary
$\Gamma$. -/
theorem pde_characteristic_errFun_eq {a b c : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ}
    {u v f r : ℝ × ℝ → ℝ} {Γ : Set (ℝ × ℝ)} {sStar : ℝ}
    (hsStar : 0 ≤ sStar)
    (hγ : IsIntegralCurveOn γ (charVecField a b) (Icc 0 sStar))
    (hγ0 : γ 0 ∈ Γ)
    (hbc : ∀ p ∈ Γ, u p = v p)
    (hu : ∀ s ∈ Icc 0 sStar, DifferentiableAt ℝ u (γ s))
    (hv : ∀ s ∈ Icc 0 sStar, DifferentiableAt ℝ v (γ s))
    (hc_cont : ContinuousOn (c ∘ γ) (Icc 0 sStar))
    (hr_cont : ContinuousOn (r ∘ γ) (Icc 0 sStar))
    (hv_eq : ∀ s ∈ Icc 0 sStar, firstOrderPdeOp a b c v (γ s) = f (γ s))
    (hu_eq : ∀ s ∈ Icc 0 sStar, firstOrderPdeOp a b c u (γ s) = f (γ s) + r (γ s)) :
    errFun u v (γ sStar) =
      Real.exp (-∫ u in (0 : ℝ)..sStar, c (γ u)) *
        ∫ s in (0 : ℝ)..sStar, Real.exp (∫ u in (0 : ℝ)..s, c (γ u)) * r (γ s) := by
  have herr_diff : ∀ s ∈ Icc 0 sStar, DifferentiableAt ℝ (errFun u v) (γ s) :=
    fun s hs ↦ by rw [errFun_def]; exact (hu s hs).sub (hv s hs)
  have herr_pde : ∀ s ∈ Icc 0 sStar, firstOrderPdeOp a b c (errFun u v) (γ s) = r (γ s) :=
    fun s hs ↦ firstOrderPdeOp_err_eq a b c (hu s hs) (hv s hs) (hv_eq s hs) (hu_eq s hs)
  have hϕ0 : (errFun u v ∘ γ) 0 = 0 := by
    simp only [Function.comp_apply, errFun_apply, hbc (γ 0) hγ0, sub_self]
  have hode := pde_comp_char_ode_Icc hγ herr_diff herr_pde
  have heq_if := ODE.eq_forwardIntegratingFactor_of_hasDerivWithinAt ordConnected_Icc
    (left_mem_Icc.mpr hsStar) hc_cont.neg hr_cont hϕ0 hode sStar (right_mem_Icc.mpr hsStar)
  dsimp only [Function.comp_apply] at heq_if
  rw [heq_if, ODE.forwardIntegratingFactor_eq_exp_mul
    ((hc_cont.neg).intervalIntegrable_of_Icc hsStar), zero_add]
  dsimp only [Function.comp_apply, Pi.neg_apply]
  rw [intervalIntegral.integral_neg]
  congr 2
  ext s
  rw [intervalIntegral.integral_neg, neg_neg]

/-- Repaired general characteristic error bound (Algorithm 6,
`alg:linear-first-order-pde-general`): $|\eta(\gamma(s^*))| \le \mathcal{B}(\gamma(s^*))$ for
$s^* \ge 0$. -/
theorem abs_errFun_le_charGeneralBound {a b c : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ}
    {u v f r : ℝ × ℝ → ℝ} {Γ : Set (ℝ × ℝ)} {sStar : ℝ}
    (hsStar : 0 ≤ sStar)
    (hγ : IsIntegralCurveOn γ (charVecField a b) (Icc 0 sStar))
    (hγ0 : γ 0 ∈ Γ)
    (hbc : ∀ p ∈ Γ, u p = v p)
    (hu : ∀ s ∈ Icc 0 sStar, DifferentiableAt ℝ u (γ s))
    (hv : ∀ s ∈ Icc 0 sStar, DifferentiableAt ℝ v (γ s))
    (hc_cont : ContinuousOn (c ∘ γ) (Icc 0 sStar))
    (hr_cont : ContinuousOn (r ∘ γ) (Icc 0 sStar))
    (hv_eq : ∀ s ∈ Icc 0 sStar, firstOrderPdeOp a b c v (γ s) = f (γ s))
    (hu_eq : ∀ s ∈ Icc 0 sStar, firstOrderPdeOp a b c u (γ s) = f (γ s) + r (γ s)) :
    |errFun u v (γ sStar)| ≤ charGeneralBound c r γ sStar := by
  rw [pde_characteristic_errFun_eq hsStar hγ hγ0 hbc hu hv hc_cont hr_cont hv_eq hu_eq,
    charGeneralBound_apply_of_continuousOn hsStar hc_cont, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hsStar
    (f := fun s ↦ Real.exp (∫ u in (0 : ℝ)..s, c (γ u)) * r (γ s))
  have hfun : (fun s ↦ |Real.exp (∫ u in (0 : ℝ)..s, c (γ u)) * r (γ s)|) =
      fun s ↦ Real.exp (∫ u in (0 : ℝ)..s, c (γ u)) * |r (γ s)| := by
    ext s
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  rwa [hfun] at habs

/-- Literal Eq. (29) (`ms.tex:502`, `eq:pde-bc-master`) boundary-data version of
`abs_errFun_le_charGeneralBound`:
when both the exact solution $v$ and the candidate $u$ satisfy the Dirichlet boundary condition
$v|_\Gamma = g$ and $u|_\Gamma = g$, $|\eta(\gamma(s^*))| \le \mathcal{B}(\gamma(s^*))$ for
$s^* \ge 0$. -/
theorem abs_errFun_le_charGeneralBound_of_bcData {a b c : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ}
    {u v f g r : ℝ × ℝ → ℝ} {Γ : Set (ℝ × ℝ)} {sStar : ℝ}
    (hsStar : 0 ≤ sStar)
    (hγ : IsIntegralCurveOn γ (charVecField a b) (Icc 0 sStar))
    (hγ0 : γ 0 ∈ Γ)
    (hv_bc : ∀ p ∈ Γ, v p = g p)
    (hu_bc : ∀ p ∈ Γ, u p = g p)
    (hu : ∀ s ∈ Icc 0 sStar, DifferentiableAt ℝ u (γ s))
    (hv : ∀ s ∈ Icc 0 sStar, DifferentiableAt ℝ v (γ s))
    (hc_cont : ContinuousOn (c ∘ γ) (Icc 0 sStar))
    (hr_cont : ContinuousOn (r ∘ γ) (Icc 0 sStar))
    (hv_eq : ∀ s ∈ Icc 0 sStar, firstOrderPdeOp a b c v (γ s) = f (γ s))
    (hu_eq : ∀ s ∈ Icc 0 sStar, firstOrderPdeOp a b c u (γ s) = f (γ s) + r (γ s)) :
    |errFun u v (γ sStar)| ≤ charGeneralBound c r γ sStar :=
  abs_errFun_le_charGeneralBound hsStar hγ hγ0
    (fun p hp ↦ (hu_bc p hp).trans (hv_bc p hp).symm)
    hu hv hc_cont hr_cont hv_eq hu_eq

/-- Interior-derivative version of `abs_errFun_le_charGeneralBound`: when $\gamma$ is continuous
on $[0, s^*]$ and solves the characteristic ODE on the open interval $(0, s^*)$ with
$\gamma(0) \in \Gamma$, $|\eta(\gamma(s^*))| \le \mathcal{B}(\gamma(s^*))$ for $s^* \ge 0$. -/
theorem abs_errFun_le_charGeneralBound_of_hasDerivAt_Ioo {a b c : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ}
    {u v f r : ℝ × ℝ → ℝ} {Γ : Set (ℝ × ℝ)} {sStar : ℝ}
    (hsStar : 0 ≤ sStar)
    (hγ_cont : ContinuousOn γ (Icc 0 sStar))
    (hγ : IsIntegralCurveOn γ (charVecField a b) (Ioo 0 sStar))
    (hγ0 : γ 0 ∈ Γ)
    (hbc : ∀ p ∈ Γ, u p = v p)
    (hu : ∀ s ∈ Icc 0 sStar, DifferentiableAt ℝ u (γ s))
    (hv : ∀ s ∈ Icc 0 sStar, DifferentiableAt ℝ v (γ s))
    (hc_cont : ContinuousOn (c ∘ γ) (Icc 0 sStar))
    (hr_cont : ContinuousOn (r ∘ γ) (Icc 0 sStar))
    (hv_eq : ∀ s ∈ Ioo 0 sStar, firstOrderPdeOp a b c v (γ s) = f (γ s))
    (hu_eq : ∀ s ∈ Ioo 0 sStar, firstOrderPdeOp a b c u (γ s) = f (γ s) + r (γ s)) :
    |errFun u v (γ sStar)| ≤ charGeneralBound c r γ sStar := by
  have herr_diff : ∀ s ∈ Icc 0 sStar, DifferentiableAt ℝ (errFun u v) (γ s) :=
    fun s hs ↦ by rw [errFun_def]; exact (hu s hs).sub (hv s hs)
  have hy_cont : ContinuousOn (errFun u v ∘ γ) (Icc 0 sStar) :=
    fun s hs ↦ (herr_diff s hs).continuousAt.continuousWithinAt.comp
      (hγ_cont s hs) (mapsTo_image _ _)
  have hϕ0 : (errFun u v ∘ γ) 0 = 0 := by
    simp only [Function.comp_apply, errFun_apply, hbc (γ 0) hγ0, sub_self]
  have hode : ∀ s ∈ Ioo 0 sStar,
      HasDerivAt (errFun u v ∘ γ) (-c (γ s) * (errFun u v ∘ γ) s + r (γ s)) s := by
    intro s hs
    have hs_Icc : s ∈ Icc 0 sStar := Ioo_subset_Icc_self hs
    have hγ_s : HasDerivWithinAt γ (a (γ s), b (γ s)) (Ioo 0 sStar) s := by
      simpa using hγ s hs
    have hd_Ioo := hasDerivWithinAt_comp_char hγ_s (herr_diff s hs_Icc)
    have hval : a (γ s) * fderiv ℝ (errFun u v) (γ s) (1, 0) +
        b (γ s) * fderiv ℝ (errFun u v) (γ s) (0, 1) =
        -c (γ s) * (errFun u v ∘ γ) s + r (γ s) := by
      have hp := firstOrderPdeOp_err_eq a b c (hu s hs_Icc) (hv s hs_Icc)
        (hv_eq s hs) (hu_eq s hs)
      simp only [firstOrderPdeOp_apply] at hp
      change _ = -c (γ s) * errFun u v (γ s) + r (γ s)
      linear_combination hp
    rw [hval] at hd_Ioo
    exact hd_Ioo.hasDerivAt (isOpen_Ioo.mem_nhds hs)
  have heq_if := ODE.eq_forwardIntegratingFactor_of_hasDerivAt_Icc hsStar hc_cont.neg hr_cont
    hy_cont hϕ0 hode sStar (right_mem_Icc.mpr hsStar)
  dsimp only [Function.comp_apply] at heq_if
  have heq : errFun u v (γ sStar) =
      Real.exp (-∫ u in (0 : ℝ)..sStar, c (γ u)) *
        ∫ s in (0 : ℝ)..sStar, Real.exp (∫ u in (0 : ℝ)..s, c (γ u)) * r (γ s) := by
    rw [heq_if, ODE.forwardIntegratingFactor_eq_exp_mul
      ((hc_cont.neg).intervalIntegrable_of_Icc hsStar), zero_add]
    dsimp only [Function.comp_apply, Pi.neg_apply]
    rw [intervalIntegral.integral_neg]
    congr 2
    ext s
    rw [intervalIntegral.integral_neg, neg_neg]
  rw [heq, charGeneralBound_apply_of_continuousOn hsStar hc_cont,
    abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hsStar
    (f := fun s ↦ Real.exp (∫ u in (0 : ℝ)..s, c (γ u)) * r (γ s))
  have hfun : (fun s ↦ |Real.exp (∫ u in (0 : ℝ)..s, c (γ u)) * r (γ s)|) =
      fun s ↦ Real.exp (∫ u in (0 : ℝ)..s, c (γ u)) * |r (γ s)| := by
    ext s
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  rwa [hfun] at habs

/-! ### 4. Repaired Constant PDE Error Bound (Algorithm 5) and Tightness -/

/-- Sharp comparison between the characteristic bound (Algorithm 6) and the constant residual
bound (Algorithm 5) when $c > 0$ along $\gamma([0, s^*])$ and $|r / c| \le B$:
$$\mathcal{B}(\gamma(s^*)) \le
B \left(1 - \exp\!\left(-\int_0^{s^*} c(\gamma(\tau))\,d\tau\right)\right).$$
-/
theorem charGeneralBound_le_constBound_sharp {c r : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {sStar B : ℝ}
    (hsStar : 0 ≤ sStar)
    (hc_cont : ContinuousOn (c ∘ γ) (Icc 0 sStar))
    (hr_cont : ContinuousOn (r ∘ γ) (Icc 0 sStar))
    (hc_pos : ∀ s ∈ Icc 0 sStar, 0 < c (γ s))
    (hB : ∀ s ∈ Icc 0 sStar, |r (γ s) / c (γ s)| ≤ B) :
    charGeneralBound c r γ sStar ≤
      B * (1 - Real.exp (-∫ u in (0 : ℝ)..sStar, c (γ u))) := by
  let A : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, c (γ u)
  let E : ℝ → ℝ := fun s ↦ Real.exp (A s)
  have hA_cont : ContinuousOn A (Icc 0 sStar) := continuousOn_primitive_Icc hsStar hc_cont
  have hE_cont : ContinuousOn E (Icc 0 sStar) := Real.continuous_exp.comp_continuousOn hA_cont
  have h_lhs_cont : ContinuousOn (fun s ↦ E s * |r (γ s)|) (Icc 0 sStar) :=
    hE_cont.mul hr_cont.abs
  have h_rhs_cont : ContinuousOn (fun s ↦ B * (E s * c (γ s))) (Icc 0 sStar) :=
    continuousOn_const.mul (hE_cont.mul hc_cont)
  have h_pt : ∀ s ∈ Icc 0 sStar, E s * |r (γ s)| ≤ B * (E s * c (γ s)) := by
    intro s hs
    have hcs : 0 < c (γ s) := hc_pos s hs
    have hr_le : |r (γ s)| ≤ B * c (γ s) := by
      have hdiv : |r (γ s)| / c (γ s) ≤ B := by
        simpa [abs_div, abs_of_pos hcs] using hB s hs
      exact (div_le_iff₀ hcs).mp hdiv
    calc
      E s * |r (γ s)| ≤ E s * (B * c (γ s)) :=
        mul_le_mul_of_nonneg_left hr_le (Real.exp_pos _).le
      _ = B * (E s * c (γ s)) := by ring
  have hint_le : ∫ s in (0 : ℝ)..sStar, E s * |r (γ s)| ≤
      ∫ s in (0 : ℝ)..sStar, B * (E s * c (γ s)) :=
    intervalIntegral.integral_mono_on hsStar
      (h_lhs_cont.intervalIntegrable_of_Icc hsStar)
      (h_rhs_cont.intervalIntegrable_of_Icc hsStar) h_pt
  have hftc : ∫ s in (0 : ℝ)..sStar, E s * c (γ s) = E sStar - E 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hsStar hE_cont ?_
      ((hE_cont.mul hc_cont).intervalIntegrable_of_Icc hsStar)
    intro s hs
    have hs_Ico : s ∈ Ico 0 sStar := ⟨hs.1.le, hs.2⟩
    exact ((hasDerivWithinAt_primitive_real hc_cont hs_Ico).exp).mono Ioi_subset_Ici_self
  have hE0 : E 0 = 1 := by simp [E, A]
  rw [charGeneralBound_apply_of_continuousOn hsStar hc_cont]
  change Real.exp (-A sStar) * ∫ s in (0 : ℝ)..sStar, E s * |r (γ s)| ≤
    B * (1 - Real.exp (-A sStar))
  calc
    Real.exp (-A sStar) * ∫ s in (0 : ℝ)..sStar, E s * |r (γ s)|
        ≤ Real.exp (-A sStar) * ∫ s in (0 : ℝ)..sStar, B * (E s * c (γ s)) :=
      mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le
    _ = Real.exp (-A sStar) * (B * (E sStar - E 0)) := by
      rw [intervalIntegral.integral_const_mul, hftc]
    _ = B * (Real.exp (-A sStar) * Real.exp (A sStar) - Real.exp (-A sStar)) := by
      rw [hE0]
      dsimp only [E]
      ring
    _ = B * (1 - Real.exp (-A sStar)) := by
      rw [rexp_neg_mul_cancel]

/-- Tightness of the characteristic integral error bound (Algorithm 6) over the constant error
bound (Algorithm 5): under $c > 0$ and $|r / c| \le B$ along $\gamma([0, s^*])$,
$\mathcal{B}(\gamma(s^*)) \le B$. -/
theorem charGeneralBound_le_constBound {c r : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {sStar B : ℝ}
    (hsStar : 0 ≤ sStar)
    (hc_cont : ContinuousOn (c ∘ γ) (Icc 0 sStar))
    (hr_cont : ContinuousOn (r ∘ γ) (Icc 0 sStar))
    (hc_pos : ∀ s ∈ Icc 0 sStar, 0 < c (γ s))
    (hB : ∀ s ∈ Icc 0 sStar, |r (γ s) / c (γ s)| ≤ B) :
    charGeneralBound c r γ sStar ≤ B := by
  have hB_nonneg : 0 ≤ B :=
    (abs_nonneg _).trans (hB 0 (left_mem_Icc.mpr hsStar))
  refine (charGeneralBound_le_constBound_sharp hsStar hc_cont hr_cont hc_pos hB).trans ?_
  have hfactor : 1 - Real.exp (-∫ u in (0 : ℝ)..sStar, c (γ u)) ≤ 1 := by
    linarith [Real.exp_pos (-∫ u in (0 : ℝ)..sStar, c (γ u))]
  simpa using mul_le_mul_of_nonneg_left hfactor hB_nonneg

/-- Exact error identity at a stationary / equilibrium point $(a(p), b(p)) = (0, 0)$ with
$c(p) \neq 0$: $\eta(p) = r(p) / c(p)$. -/
theorem errFun_at_equilibrium {a b c : ℝ × ℝ → ℝ} {u v f r : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (ha : a p = 0) (hb : b p = 0) (hc : c p ≠ 0)
    (hv_eq : firstOrderPdeOp a b c v p = f p)
    (hu_eq : firstOrderPdeOp a b c u p = f p + r p) :
    errFun u v p = r p / c p := by
  simp only [firstOrderPdeOp_apply, ha, hb, zero_mul, add_zero, zero_add] at hv_eq hu_eq
  rw [errFun_apply, eq_div_iff hc]
  linear_combination hu_eq - hv_eq

/-- Pointwise error magnitude at an equilibrium point $(a(p), b(p)) = (0, 0)$ with $c(p) \neq 0$:
$|\eta(p)| = |r(p) / c(p)|$. -/
theorem abs_errFun_at_equilibrium {a b c : ℝ × ℝ → ℝ} {u v f r : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (ha : a p = 0) (hb : b p = 0) (hc : c p ≠ 0)
    (hv_eq : firstOrderPdeOp a b c v p = f p)
    (hu_eq : firstOrderPdeOp a b c u p = f p + r p) :
    |errFun u v p| = |r p / c p| := by
  rw [errFun_at_equilibrium ha hb hc hv_eq hu_eq]

/-- Repaired constant PDE error bound (Algorithm 5, `alg:linear-first-order-pde-constant`):
if $c > 0$ on $\Omega$, $|r / c| \le B$ on $\Omega$, $u = v$ on $\Gamma$, and every $p \in \Omega$
is either an equilibrium point $(a(p), b(p)) = (0, 0)$ or reachable in $\Omega$ along a
characteristic integral curve starting in $\Gamma$, then $|\eta(p)| \le B$ for all $p \in \Omega$.
-/
theorem abs_errFun_le_constBound_of_reach_or_eq {a b c : ℝ × ℝ → ℝ} {u v f r : ℝ × ℝ → ℝ}
    {Ω Γ : Set (ℝ × ℝ)} {B : ℝ}
    (hc_pos : ∀ p ∈ Ω, 0 < c p)
    (hu : ∀ p ∈ Ω, DifferentiableAt ℝ u p)
    (hv : ∀ p ∈ Ω, DifferentiableAt ℝ v p)
    (hv_eq : ∀ p ∈ Ω, firstOrderPdeOp a b c v p = f p)
    (hu_eq : ∀ p ∈ Ω, firstOrderPdeOp a b c u p = f p + r p)
    (hbc : ∀ p ∈ Γ, u p = v p)
    (hB : ∀ p ∈ Ω, |r p / c p| ≤ B)
    (hreach : ∀ p ∈ Ω, (a p = 0 ∧ b p = 0) ∨
      ∃ (sStar : ℝ) (γ : ℝ → ℝ × ℝ),
        0 ≤ sStar ∧ γ 0 ∈ Γ ∧ γ sStar = p ∧
        (∀ s ∈ Icc 0 sStar, γ s ∈ Ω) ∧
        IsIntegralCurveOn γ (charVecField a b) (Icc 0 sStar) ∧
        ContinuousOn (c ∘ γ) (Icc 0 sStar) ∧
        ContinuousOn (r ∘ γ) (Icc 0 sStar)) :
    ∀ p ∈ Ω, |errFun u v p| ≤ B := by
  intro p hp
  rcases hreach p hp with
    ⟨ha, hb⟩ | ⟨sStar, γ, hsStar, hγ0, hγ_end, hγ_mem, hγ, hc_cont, hr_cont⟩
  · rw [abs_errFun_at_equilibrium ha hb (hc_pos p hp).ne' (hv_eq p hp) (hu_eq p hp)]
    exact hB p hp
  · rw [← hγ_end]
    refine (abs_errFun_le_charGeneralBound hsStar hγ hγ0 hbc
      (fun s hs ↦ hu _ (hγ_mem s hs))
      (fun s hs ↦ hv _ (hγ_mem s hs))
      hc_cont hr_cont
      (fun s hs ↦ hv_eq _ (hγ_mem s hs))
      (fun s hs ↦ hu_eq _ (hγ_mem s hs))).trans ?_
    exact charGeneralBound_le_constBound hsStar hc_cont hr_cont
      (fun s hs ↦ hc_pos _ (hγ_mem s hs))
      (fun s hs ↦ hB _ (hγ_mem s hs))

/-- Literal Eq. (29) (`ms.tex:502`, `eq:pde-bc-master`) boundary-data version of
`abs_errFun_le_constBound_of_reach_or_eq` (Algorithm 5, `alg:linear-first-order-pde-constant`):
when $v|_\Gamma = g$ and $u|_\Gamma = g$, $|\eta(p)| \le B$ for all $p \in \Omega$. -/
theorem abs_errFun_le_constBound_of_bcData {a b c : ℝ × ℝ → ℝ} {u v f g r : ℝ × ℝ → ℝ}
    {Ω Γ : Set (ℝ × ℝ)} {B : ℝ}
    (hc_pos : ∀ p ∈ Ω, 0 < c p)
    (hu : ∀ p ∈ Ω, DifferentiableAt ℝ u p)
    (hv : ∀ p ∈ Ω, DifferentiableAt ℝ v p)
    (hv_eq : ∀ p ∈ Ω, firstOrderPdeOp a b c v p = f p)
    (hu_eq : ∀ p ∈ Ω, firstOrderPdeOp a b c u p = f p + r p)
    (hv_bc : ∀ p ∈ Γ, v p = g p)
    (hu_bc : ∀ p ∈ Γ, u p = g p)
    (hB : ∀ p ∈ Ω, |r p / c p| ≤ B)
    (hreach : ∀ p ∈ Ω, (a p = 0 ∧ b p = 0) ∨
      ∃ (sStar : ℝ) (γ : ℝ → ℝ × ℝ),
        0 ≤ sStar ∧ γ 0 ∈ Γ ∧ γ sStar = p ∧
        (∀ s ∈ Icc 0 sStar, γ s ∈ Ω) ∧
        IsIntegralCurveOn γ (charVecField a b) (Icc 0 sStar) ∧
        ContinuousOn (c ∘ γ) (Icc 0 sStar) ∧
        ContinuousOn (r ∘ γ) (Icc 0 sStar)) :
    ∀ p ∈ Ω, |errFun u v p| ≤ B :=
  abs_errFun_le_constBound_of_reach_or_eq hc_pos hu hv hv_eq hu_eq
    (fun p hp ↦ (hu_bc p hp).trans (hv_bc p hp).symm)
    hB hreach

/-- Repaired constant PDE error bound with $B = \sup_{p \in \Omega} |r(p) / c(p)|$ when
$\{|r(p) / c(p)| : p \in \Omega\}$ is bounded above (Eq. (31), `ms.tex:538`). -/
theorem abs_errFun_le_constBound_sSup_of_reach_or_eq {a b c : ℝ × ℝ → ℝ} {u v f r : ℝ × ℝ → ℝ}
    {Ω Γ : Set (ℝ × ℝ)}
    (hc_pos : ∀ p ∈ Ω, 0 < c p)
    (hu : ∀ p ∈ Ω, DifferentiableAt ℝ u p)
    (hv : ∀ p ∈ Ω, DifferentiableAt ℝ v p)
    (hv_eq : ∀ p ∈ Ω, firstOrderPdeOp a b c v p = f p)
    (hu_eq : ∀ p ∈ Ω, firstOrderPdeOp a b c u p = f p + r p)
    (hbc : ∀ p ∈ Γ, u p = v p)
    (hbdd : BddAbove ((fun p ↦ |r p / c p|) '' Ω))
    (hreach : ∀ p ∈ Ω, (a p = 0 ∧ b p = 0) ∨
      ∃ (sStar : ℝ) (γ : ℝ → ℝ × ℝ),
        0 ≤ sStar ∧ γ 0 ∈ Γ ∧ γ sStar = p ∧
        (∀ s ∈ Icc 0 sStar, γ s ∈ Ω) ∧
        IsIntegralCurveOn γ (charVecField a b) (Icc 0 sStar) ∧
        ContinuousOn (c ∘ γ) (Icc 0 sStar) ∧
        ContinuousOn (r ∘ γ) (Icc 0 sStar)) :
    ∀ p ∈ Ω, |errFun u v p| ≤ sSup ((fun p ↦ |r p / c p|) '' Ω) :=
  abs_errFun_le_constBound_of_reach_or_eq hc_pos hu hv hv_eq hu_eq hbc
    (fun _ hp ↦ le_csSup hbdd (mem_image_of_mem _ hp)) hreach

/-- Compact-domain version of `abs_errFun_le_constBound_sSup_of_reach_or_eq` (Eq. (31),
`ms.tex:538`): when $\Omega$ is compact and $c, r$ are continuous on $\Omega$ with $c > 0$,
$\{|r(p) / c(p)| : p \in \Omega\}$ is automatically bounded above and $c \circ \gamma, r \circ
\gamma$
are continuous along every characteristic curve in $\Omega$. -/
theorem abs_errFun_le_constBound_sSup_of_isCompact {a b c : ℝ × ℝ → ℝ} {u v f r : ℝ × ℝ → ℝ}
    {Ω Γ : Set (ℝ × ℝ)}
    (hΩ : IsCompact Ω)
    (hc_pos : ∀ p ∈ Ω, 0 < c p)
    (hc_cont : ContinuousOn c Ω)
    (hr_cont : ContinuousOn r Ω)
    (hu : ∀ p ∈ Ω, DifferentiableAt ℝ u p)
    (hv : ∀ p ∈ Ω, DifferentiableAt ℝ v p)
    (hv_eq : ∀ p ∈ Ω, firstOrderPdeOp a b c v p = f p)
    (hu_eq : ∀ p ∈ Ω, firstOrderPdeOp a b c u p = f p + r p)
    (hbc : ∀ p ∈ Γ, u p = v p)
    (hreach : ∀ p ∈ Ω, (a p = 0 ∧ b p = 0) ∨
      ∃ (sStar : ℝ) (γ : ℝ → ℝ × ℝ),
        0 ≤ sStar ∧ γ 0 ∈ Γ ∧ γ sStar = p ∧
        (∀ s ∈ Icc 0 sStar, γ s ∈ Ω) ∧
        IsIntegralCurveOn γ (charVecField a b) (Icc 0 sStar)) :
    ∀ p ∈ Ω, |errFun u v p| ≤ sSup ((fun p ↦ |r p / c p|) '' Ω) := by
  have hbdd : BddAbove ((fun p ↦ |r p / c p|) '' Ω) :=
    (hΩ.image_of_continuousOn
      ((hr_cont.div hc_cont (fun p hp ↦ (hc_pos p hp).ne')).abs)).bddAbove
  refine abs_errFun_le_constBound_sSup_of_reach_or_eq hc_pos hu hv hv_eq hu_eq hbc hbdd ?_
  intro p hp
  rcases hreach p hp with h0 | ⟨sStar, γ, hsStar, hγ0, hγ_end, hγ_mem, hγ⟩
  · exact Or.inl h0
  · exact Or.inr ⟨sStar, γ, hsStar, hγ0, hγ_end, hγ_mem, hγ,
      hc_cont.comp hγ.continuousOn hγ_mem, hr_cont.comp hγ.continuousOn hγ_mem⟩

end Papers.arxiv_2306_03786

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
public import Papers.arxiv_2306_03786.LinearODE
public import Papers.arxiv_2306_03786.NonlinearODE
public import Papers.arxiv_2306_03786.LinearPDE

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples to Unamended Errata in `arXiv:2306.03786v1`

This module formalizes explicit analytical counterexamples on genuine differential-operator
carriers demonstrating why five unamended formulas and algorithm statements in Shuheng Liu, Xiyue
Huang, and Pavlos Protopapas, *Residual-Based Error Bound for Physics-Informed Neural Networks*
(`arXiv:2306.03786v1`), fail without the repairs established in `LinearODE.lean`,
`NonlinearODE.lean`, and `LinearPDE.lean` (see `README.md` (`## Formalization Notes`), and see
`ErrataSystemNorm.lean` for the system vector-norm counterexamples), all proved under standard Lean
axioms:

1. **Erratum 1 (`ms.tex:243`, Eq. `eq:linear-ode-const-loose-bound`, and `ms.tex:254`, Alg. 1)**:
   `literalMs243LooseCoeff` filters characteristic roots by $\lambda_j \ne 0$ rather than
   $\mathrm{Re}(\lambda_j) \ne 0$. On the harmonic oscillator $v'' + v = 1$ with roots
   $\lambda = \pm i$, both roots are nonzero with $\mathrm{Re}(\lambda_j) = 0$, causing division
   by zero in $\mathbb{R}$ and collapsing the unamended loose bound to $0$ while
   $|\eta(\pi)| = 2$.
2. **Erratum 2 (`ms.tex:327`, Section 5.1.2)**: `literalSec512FirstOrderBound` substitutes
   time-dependent roots $\lambda_1(t) = -a_0(t)$ pointwise into the constant-coefficient operator
   $\mathcal{I}_\lambda$. On $v' + 2t\,v = 0$ over $[0, 1]$ with $u(t) = t$, the unamended
   formula evaluates to $1 - e^{-2} < 1 = |\eta(1)|$.
3. **Erratum 3 (`ms.tex:475, 486`, Algorithm 4)**: `literalAlg4Bound` sums signed powers
   $\varepsilon^j \mathcal{B}_j(t)$ instead of $|\varepsilon|^j \mathcal{B}_j(t)$ (and line 475
   omits $|\cdot|$ on $\eta$). On $v' + v + \varepsilon v^2 = 0$ with $v_j = 0$, $u_0 = 0$,
   $u_1(t) = -t$, and $\varepsilon = -1/2$, we obtain $\eta(1; -1/2) = 1/2$ while the unamended
   bound is $-1/2$, whereas the repaired `nonlinearCompBound` bound holds.
4. **Erratum 4 (`ms.tex:535–553`, Algorithm 5, and `ms.tex:690–705`, Section 7.4.2)**:
   `erratum4a_negative_c_fails` shows that assuming only $c \ne 0$ fails for $c = -1 < 0$ on
   $u_x - u = 0$, where $\max_\Omega |r/c| = 1 < e - 1 = |\eta(1, 0)|$.
   `erratum4b_outflow_boundary_fails` shows on the Section 7.4.2 PDE with $c(x, y) = 3 - 2x \ge 1$
   on $\Omega = [-1, 1]^2$ that omitting forward characteristic reachability from $\Gamma$ allows a
   global $C^1$ boundary-matching perturbation supported near $(1, -1)$ with
   $\sup_\Omega |r/c| \le \frac{3}{4}\delta^2 < \delta^2 = |\eta(1, -1)|$.
5. **Erratum 5 (`ms.tex:570`, Algorithm 6)**: `literalAlg6Bound` uses
   $e^{c(\gamma(s^*))} \int_0^{s^*} r(\gamma(s)) e^{-c(\gamma(s))s}\,ds$, omitting $|r|$,
   inverting the sign of $c$, omitting $s^*$ in the outer exponential, and replacing
   $\int_0^s c(\gamma(\tau))\,d\tau$ by $c(\gamma(s))\,s$. On $v_x + v = 0$ over $[0, 5] \times
   [0, 1]$ with $u(x, y) = \frac{1}{3}(e^{2x} - e^{-x})$, the unamended formula gives
   $e(e^5 - 1) < \frac{1}{3}(e^{10} - e^{-5}) = |\eta(5, 0)|$, whereas the repaired
   `charGeneralBound` bound holds.

## Main declarations

* `Papers.arxiv_2306_03786.literalMs243LooseCoeff`,
  `Papers.arxiv_2306_03786.literalMs243LooseBound`,
  `Papers.arxiv_2306_03786.erratum1_imaginary_roots_div_zero`: literal Eq. (8) formula and
  counterexample for $v'' + v = 1$.
* `Papers.arxiv_2306_03786.literalSec512FirstOrderBound`,
  `Papers.arxiv_2306_03786.erratum2_varCoeff_pointwise_root_fails`: literal Section 5.1.2
  pointwise-root bound and counterexample for $v' + 2t\,v = 0$.
* `Papers.arxiv_2306_03786.literalAlg4Bound`,
  `Papers.arxiv_2306_03786.erratum3_alg4_signed_eps_fails`: literal Algorithm 4
  signed-$\varepsilon$ sum and counterexample for $v' + v + \varepsilon v^2 = 0$.
* `Papers.arxiv_2306_03786.erratum4a_negative_c_fails`,
  `Papers.arxiv_2306_03786.erratum4b_outflow_boundary_fails`: counterexamples to Algorithm 5 for
  $c < 0$ and for outflow regions unreachable by forward characteristics from $\Gamma$.
* `Papers.arxiv_2306_03786.literalAlg6Bound`,
  `Papers.arxiv_2306_03786.erratum5_alg6_wrong_integrating_factor`: literal Algorithm 6
  integrating-factor formula and counterexample for $v_x + v = 0$.

## Source correspondence

* `ms.tex` Section 5.1.1 (`eq:linear-ode-const-loose-bound`, line 243; Algorithm 1, line 254).
* `ms.tex` Section 5.1.2 (line 327).
* `ms.tex` Section 5.2.2 (Algorithm 4, lines 475 and 486).
* `ms.tex` Section 6 (`alg:linear-first-order-pde-constant`, lines 535–553;
  `alg:linear-first-order-pde-general`, line 570) and Section 7.4.2
  (`eq:hard-to-solve-characteristics`, lines 690–705).
-/

public section

namespace Papers.arxiv_2306_03786

open MeasureTheory Polynomial Set Filter
open scoped ContDiff Topology

/-! ### Private Calculus Helpers for Counterexamples -/

private lemma hasDerivAt_rexp_const_mul (r t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (r * s)) (r * Real.exp (r * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ r * s) r t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul r
  simpa only [mul_comm (Real.exp _)] using hlin.exp

private lemma hasFDerivAt_comp_fst {g : ℝ → ℝ} {g' : ℝ} (p : ℝ × ℝ)
    (hg : HasDerivAt g g' p.1) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ g z.1) (g' • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
  simpa [Function.comp_def] using hg.comp_hasFDerivAt p hasFDerivAt_fst

private lemma hasFDerivAt_comp_snd {g : ℝ → ℝ} {g' : ℝ} (p : ℝ × ℝ)
    (hg : HasDerivAt g g' p.2) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ g z.2) (g' • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  simpa [Function.comp_def] using hg.comp_hasFDerivAt p hasFDerivAt_snd

private lemma hasDerivAt_max_zero_sq (z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ (max (0 : ℝ) w) ^ 2) (2 * max (0 : ℝ) z) z := by
  rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
  · have hev : (fun w : ℝ ↦ (max (0 : ℝ) w) ^ 2) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hz_neg] with w hw
      simp [max_eq_left hw.le]
    have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 z := hasDerivAt_const z 0
    have hval : (2 * max (0 : ℝ) z) = 0 := by simp [max_eq_left hz_neg.le]
    rw [hval]
    exact h0.congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [max_self, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, mul_zero]
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ |t|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [mem_compl_singleton_iff] at ht
      rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv, abs_pow]
      have habs_pos : 0 < |t| := abs_pos.mpr ht
      have hmax : max (0 : ℝ) t ≤ |t| := max_le (abs_nonneg t) (le_abs_self t)
      have hmax_nonneg : 0 ≤ max (0 : ℝ) t := le_max_left 0 t
      have hsq : max (0 : ℝ) t ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ hmax_nonneg hmax 2
      have hdiv : |t|⁻¹ * max (0 : ℝ) t ^ 2 ≤ |t|⁻¹ * |t| ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr habs_pos.le)
      have hsimpl : |t|⁻¹ * |t| ^ 2 = |t| := by
        rw [sq, ← mul_assoc, inv_mul_cancel₀ habs_pos.ne', one_mul]
      rw [abs_of_nonneg hmax_nonneg]
      rwa [hsimpl] at hdiv
    · simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · have hev : (fun w : ℝ ↦ (max (0 : ℝ) w) ^ 2) =ᶠ[𝓝 z] fun w : ℝ ↦ w ^ 2 := by
      filter_upwards [Ioi_mem_nhds hz_pos] with w hw
      simp [max_eq_right hw.le]
    have hsq : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * z ^ (2 - 1)) z := hasDerivAt_pow 2 z
    have hval : 2 * max (0 : ℝ) z = 2 * z ^ (2 - 1) := by
      simp [max_eq_right hz_pos.le]
    rw [hval]
    exact hsq.congr_of_eventuallyEq hev

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]

/-! ### 1. Erratum 1: Division by Zero on Purely Imaginary Roots (`ms.tex:243, 254`) -/

/-- Unamended constant-coefficient loose prefactor from `ms.tex:243`
(`eq:linear-ode-const-loose-bound`):
$$C_{\lambda_{1:n}}^{\mathrm{lit}} := \frac{1}{Z!}
\prod_{\substack{j = 1 \\ \lambda_j \ne 0}}^{n} \frac{1}{\mathrm{Re}(-\lambda_j)},$$
filtering by $\lambda_j \ne 0$ instead of $\mathrm{Re}(\lambda_j) \ne 0$. -/
@[nolint defsWithUnderscore]
noncomputable def literalMs243LooseCoeff {n : ℕ} (roots : Fin n → ℂ) : ℝ :=
  ((zeroRealPartCount roots).factorial : ℝ)⁻¹ *
    ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ roots j ≠ 0), (-(roots j).re)⁻¹

/-- Function-level defining formula for `literalMs243LooseCoeff`. -/
theorem literalMs243LooseCoeff_def {n : ℕ} (roots : Fin n → ℂ) :
    literalMs243LooseCoeff roots =
      ((zeroRealPartCount roots).factorial : ℝ)⁻¹ *
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ roots j ≠ 0), (-(roots j).re)⁻¹ := by
  rfl

/-- Pointwise evaluation of `literalMs243LooseCoeff`. -/
@[simp, grind =]
theorem literalMs243LooseCoeff_apply {n : ℕ} (roots : Fin n → ℂ) :
    literalMs243LooseCoeff roots =
      ((zeroRealPartCount roots).factorial : ℝ)⁻¹ *
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ roots j ≠ 0), (-(roots j).re)⁻¹ := by
  rfl

/-- Unamended constant-coefficient loose error bound from `ms.tex:241–243`:
$\mathcal{B}_{\mathrm{loose}}^{\mathrm{lit}}(t) := C_{\lambda_{1:n}}^{\mathrm{lit}}\,R_{\max}\,t^Z$.
-/
@[nolint defsWithUnderscore]
noncomputable def literalMs243LooseBound {n : ℕ} (roots : Fin n → ℂ) (Rmax t : ℝ) : ℝ :=
  literalMs243LooseCoeff roots * Rmax * t ^ zeroRealPartCount roots

/-- Function-level defining formula for `literalMs243LooseBound`. -/
theorem literalMs243LooseBound_def {n : ℕ} (roots : Fin n → ℂ) (Rmax : ℝ) :
    literalMs243LooseBound roots Rmax =
      fun t : ℝ ↦ literalMs243LooseCoeff roots * Rmax * t ^ zeroRealPartCount roots := by
  rfl

/-- Pointwise evaluation of `literalMs243LooseBound`. -/
@[simp, grind =]
theorem literalMs243LooseBound_apply {n : ℕ} (roots : Fin n → ℂ) (Rmax t : ℝ) :
    literalMs243LooseBound roots Rmax t =
      literalMs243LooseCoeff roots * Rmax * t ^ zeroRealPartCount roots := by
  rfl

/-- Counterexample to `ms.tex:243` (`eq:linear-ode-const-loose-bound`): on the second-order
harmonic oscillator $v'' + v = 1$ over $[0, \pi]$ with characteristic roots $\lambda = \pm i$,
every root satisfies $\lambda_j \ne 0$ and $\mathrm{Re}(\lambda_j) = 0 \le 0$. Thus the literal
filter $\lambda_j \ne 0$ divides by $\mathrm{Re}(-\lambda_j) = 0$ in $\mathbb{R}$, yielding
$\mathcal{B}_{\mathrm{loose}}^{\mathrm{lit}}(\pi) = 0 < 2 = |u(\pi) - v(\pi)|$ for $u(t) = 0$ and
$v(t) = 1 - \cos t$, whereas the repaired `looseConstBound` gives $\pi^2 / 2 \ge 2$. -/
theorem erratum1_imaginary_roots_div_zero :
    let P : ℝ[X] := X ^ 2 + 1
    let roots : Fin 2 → ℂ := ![Complex.I, -Complex.I]
    let u : ℝ → ℝ := fun _ ↦ 0
    let v : ℝ → ℝ := fun t ↦ 1 - Real.cos t
    let f : ℝ → ℝ := fun _ ↦ 1
    let r : ℝ → ℝ := fun _ ↦ -1
    (P.map (algebraMap ℝ ℂ) = ∏ j : Fin 2, (X - C (roots j))) ∧
      (∀ j : Fin 2, (roots j).re ≤ 0) ∧
      (∀ j : Fin 2, roots j ≠ 0) ∧
      (∀ j : Fin 2, -(roots j).re = 0) ∧
      (∀ k < 2, iteratedDeriv k u 0 = iteratedDeriv k v 0) ∧
      (∀ t ∈ Icc (0 : ℝ) Real.pi, PaperLib.ODE.realPolyDiffOp P v t = f t) ∧
      (∀ t ∈ Icc (0 : ℝ) Real.pi, PaperLib.ODE.realPolyDiffOp P u t = f t + r t) ∧
      (∀ t ∈ Icc (0 : ℝ) Real.pi, |r t| ≤ 1) ∧
      literalMs243LooseBound roots 1 Real.pi = 0 ∧
      literalMs243LooseBound roots 1 Real.pi < |errFun u v Real.pi| ∧
      |errFun u v Real.pi| ≤ looseConstBound roots 1 Real.pi := by
  intro P roots u v f r
  have hP_fac : P.map (algebraMap ℝ ℂ) = ∏ j : Fin 2, (X - C (roots j)) := by
    rw [Fin.prod_univ_two]
    simp only [P, roots, Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      map_neg, sub_neg_eq_add]
    have hI : (C Complex.I : ℂ[X]) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    calc
      (X ^ 2 + 1 : ℂ[X]) = X ^ 2 - (-1) := by ring
      _ = X ^ 2 - C Complex.I ^ 2 := by rw [hI]
      _ = (X - C Complex.I) * (X + C Complex.I) := by ring
  have hsemi : ∀ j : Fin 2, (roots j).re ≤ 0 := by
    intro j
    fin_cases j <;> simp [roots]
  have hne : ∀ j : Fin 2, roots j ≠ 0 := by
    intro j
    fin_cases j
    · exact Complex.I_ne_zero
    · exact neg_ne_zero.mpr Complex.I_ne_zero
  have hden_zero : ∀ j : Fin 2, -(roots j).re = 0 := by
    intro j
    fin_cases j <;> simp [roots]
  have hu_smooth : ContDiff ℝ 2 u := contDiff_const
  have hv_smooth : ContDiff ℝ 2 v :=
    contDiff_const.sub (Real.contDiff_cos.of_le (by exact_mod_cast le_top))
  have hic : ∀ k < 2, iteratedDeriv k u 0 = iteratedDeriv k v 0 := by
    intro k hk
    interval_cases k
    · simp [u, v]
    · simp only [iteratedDeriv_one]
      have hdu : deriv u 0 = 0 := deriv_const 0 0
      have hdv : deriv v 0 = 0 := by
        have hd : HasDerivAt v (Real.sin 0) 0 := by
          convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (Real.hasDerivAt_cos 0) using 1
          simp
        simpa using hd.deriv
      rw [hdu, hdv]
  have hv_eq : ∀ t ∈ Icc (0 : ℝ) Real.pi, PaperLib.ODE.realPolyDiffOp P v t = f t := by
    intro t _
    have h1 : ContDiffAt ℝ P.natDegree (fun _ : ℝ ↦ (1 : ℝ)) t := contDiffAt_const
    have hcos : ContDiffAt ℝ P.natDegree Real.cos t :=
      (Real.contDiff_cos.of_le (by exact_mod_cast le_top)).contDiffAt
    have hv_fun : v = (fun _ : ℝ ↦ (1 : ℝ)) - Real.cos := rfl
    rw [hv_fun, PaperLib.ODE.realPolyDiffOp_sub P h1 hcos]
    simp only [P, PaperLib.ODE.realPolyDiffOp_add_left, PaperLib.ODE.realPolyDiffOp_one,
      PaperLib.ODE.realPolyDiffOp_X_pow 2, PaperLib.ODE.realPolyDiffOp_X_sq_add_one_cos.2 t,
      sub_zero, f]
    have h2 : iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) t = 0 := by
      have hd1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := funext fun x ↦ deriv_const x 1
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const]
    rw [h2, zero_add]
  have hu_eq : ∀ t ∈ Icc (0 : ℝ) Real.pi, PaperLib.ODE.realPolyDiffOp P u t = f t + r t := by
    intro t _
    have hu_fun : u = (0 : ℝ → ℝ) := rfl
    rw [hu_fun, PaperLib.ODE.realPolyDiffOp_zero_fun]
    norm_num [f, r]
  have hr_le : ∀ t ∈ Icc (0 : ℝ) Real.pi, |r t| ≤ 1 := fun _ _ ↦ by norm_num [r]
  have hlit_zero : literalMs243LooseBound roots 1 Real.pi = 0 := by
    have hfilt : Finset.univ.filter (fun j : Fin 2 ↦ roots j ≠ 0) = Finset.univ := by
      ext j
      simp [hne j]
    simp only [literalMs243LooseBound_apply, literalMs243LooseCoeff_apply, hfilt,
      Fin.prod_univ_two, roots, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.I_re, Complex.neg_re, neg_zero, inv_zero, mul_zero, zero_mul]
  have herr_pi : |errFun u v Real.pi| = 2 := by
    simp only [errFun_apply, u, v, Real.cos_pi]
    norm_num
  have hrep : |errFun u v Real.pi| ≤ looseConstBound roots 1 Real.pi :=
    abs_errFun_le_looseConstBound hsemi hP_fac zero_le_one Real.pi_pos.le
      (fun _ _ ↦ hu_smooth.contDiffAt) (fun _ _ ↦ hv_smooth.contDiffAt) hic
      continuousOn_const hr_le hv_eq hu_eq Real.pi (right_mem_Icc.mpr Real.pi_pos.le)
  refine ⟨hP_fac, hsemi, hne, hden_zero, hic, hv_eq, hu_eq, hr_le, hlit_zero, ?_, hrep⟩
  rw [hlit_zero, herr_pi]
  norm_num

/-! ### 2. Erratum 2: Pointwise Time-Varying Root Substitution (`ms.tex:327`) -/

/-- Unamended first-order variable-coefficient bound from `ms.tex:327` (Section 5.1.2): evaluating
the constant-coefficient operator $\mathcal{I}_{\lambda_1(t)}(|r|)(t)$ with the frozen pointwise
root $\lambda_1(t) = -a_0(t)$ instead of the cumulative integral $\int_0^t a_0(s)\,ds$. -/
@[nolint defsWithUnderscore]
noncomputable def literalSec512FirstOrderBound (a₀ r : ℝ → ℝ) (t : ℝ) : ℝ :=
  realIntOp (-a₀ t) (fun tau ↦ |r tau|) t

/-- Function-level defining formula for `literalSec512FirstOrderBound`. -/
theorem literalSec512FirstOrderBound_def (a₀ r : ℝ → ℝ) :
    literalSec512FirstOrderBound a₀ r = fun t : ℝ ↦ realIntOp (-a₀ t) (fun tau ↦ |r tau|) t := by
  rfl

/-- Pointwise evaluation of `literalSec512FirstOrderBound`. -/
@[simp, grind =]
theorem literalSec512FirstOrderBound_apply (a₀ r : ℝ → ℝ) (t : ℝ) :
    literalSec512FirstOrderBound a₀ r t = realIntOp (-a₀ t) (fun tau ↦ |r tau|) t := by
  rfl

/-- Counterexample to `ms.tex:327` (Section 5.1.2): for $v'(t) + 2t\,v(t) = 0$ on $[0, 1]$ with
exact solution $v(t) = 0$, candidate $u(t) = t$, and residual $r(t) = 1 + 2t^2$, we have
$|\eta(1)| = 1$, whereas the frozen-root bound $\mathcal{I}_{-a_0(1)}(|r|)(1)$ evaluates via the
exact antiderivative $\frac{d}{d\tau}\bigl(e^{2\tau}(\tau^2 - \tau + 1)\bigr) =
e^{2\tau}(1 + 2\tau^2)$ to $1 - e^{-2} < 1$. -/
theorem erratum2_varCoeff_pointwise_root_fails :
    let a₀ : ℝ → ℝ := fun t ↦ 2 * t
    let u : ℝ → ℝ := fun t ↦ t
    let v : ℝ → ℝ := fun _ ↦ 0
    let f : ℝ → ℝ := fun _ ↦ 0
    let r : ℝ → ℝ := fun t ↦ 1 + 2 * t ^ 2
    u 0 = v 0 ∧
      (∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt v (-a₀ t * v t + f t) (Ici t) t) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt u (-a₀ t * u t + (f t + r t)) (Ici t) t) ∧
      literalSec512FirstOrderBound a₀ r 1 = 1 - Real.exp (-2) ∧
      literalSec512FirstOrderBound a₀ r 1 < |errFun u v 1| ∧
      |errFun u v 1| ≤ varFirstOrderIntOp a₀ (fun tau ↦ |r tau|) 1 := by
  intro a₀ u v f r
  have hic : u 0 = v 0 := by simp [u, v]
  have hv_ode : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt v (-a₀ t * v t + f t) (Ici t) t := by
    intro t _
    have h0 : HasDerivWithinAt v 0 (Ici t) t := hasDerivWithinAt_const t (Ici t) (0 : ℝ)
    convert h0 using 1
    simp [a₀, v, f]
  have hu_ode : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt u (-a₀ t * u t + (f t + r t)) (Ici t) t := by
    intro t _
    have h1 : HasDerivWithinAt u 1 (Ici t) t := (hasDerivAt_id' t).hasDerivWithinAt
    convert h1 using 1
    simp only [a₀, u, f, r]
    ring
  have hlit_val : literalSec512FirstOrderBound a₀ r 1 = 1 - Real.exp (-2) := by
    simp only [literalSec512FirstOrderBound_apply, realIntOp_apply, a₀, r]
    have hmul1 : -(2 * (1 : ℝ)) * 1 = -2 := by ring
    rw [hmul1]
    have habs : ∀ tau : ℝ, |1 + 2 * tau ^ 2| = 1 + 2 * tau ^ 2 := fun tau ↦
      abs_of_pos (by positivity)
    have hintegrand :
        (fun tau : ℝ ↦ Real.exp (-(-(2 * (1 : ℝ))) * tau) * |1 + 2 * tau ^ 2|) =
          fun tau : ℝ ↦ Real.exp (2 * tau) * (1 + 2 * tau ^ 2) := by
      ext tau
      rw [habs]
      ring_nf
    rw [hintegrand]
    let F : ℝ → ℝ := fun tau ↦ Real.exp (2 * tau) * (tau ^ 2 - tau + 1)
    have hF_deriv : ∀ tau ∈ uIcc (0 : ℝ) 1,
        HasDerivAt F (Real.exp (2 * tau) * (1 + 2 * tau ^ 2)) tau := by
      intro tau _
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (2 * Real.exp (2 * tau)) tau :=
        hasDerivAt_rexp_const_mul 2 tau
      have hpoly : HasDerivAt (fun s : ℝ ↦ s ^ 2 - s + 1) (2 * tau - 1) tau := by
        have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * tau ^ (2 - 1)) tau := hasDerivAt_pow 2 tau
        convert ((hsq.sub (hasDerivAt_id' tau)).add (hasDerivAt_const tau (1 : ℝ))) using 1
        ring
      convert hexp.mul hpoly using 1
      ring
    have hint_cont : Continuous (fun tau : ℝ ↦ Real.exp (2 * tau) * (1 + 2 * tau ^ 2)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.add (continuous_const.mul (continuous_pow 2)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hint_cont.intervalIntegrable 0 1)]
    have hF1 : F 1 = Real.exp 2 := by simp [F]
    have hF0 : F 0 = 1 := by simp [F]
    rw [hF1, hF0, mul_sub, mul_one, ← Real.exp_add]
    have hzero : (-2 : ℝ) + 2 = 0 := by ring
    rw [hzero, Real.exp_zero]
  have herr_val : |errFun u v 1| = 1 := by simp [errFun_apply, u, v]
  have hrep : |errFun u v 1| ≤ varFirstOrderIntOp a₀ (fun tau ↦ |r tau|) 1 :=
    (abs_errFun_le_varFirstOrder zero_le_one
      ((continuous_const.mul continuous_id).continuousOn)
      continuous_id.continuousOn continuousOn_const
      ((continuous_const.add (continuous_const.mul (continuous_pow 2))).continuousOn)
      hic hv_ode hu_ode).2 1 (right_mem_Icc.mpr zero_le_one)
  refine ⟨hic, hv_ode, hu_ode, hlit_val, ?_, hrep⟩
  rw [hlit_val, herr_val]
  linarith [Real.exp_pos (-2 : ℝ)]

/-! ### 3. Erratum 3: Signed $\varepsilon^j$ in Algorithm 4 (`ms.tex:475, 486`) -/

/-- Unamended Algorithm 4 perturbation bound from `ms.tex:486` (`alg:nonlinear-iterative`):
$$\mathcal{B}^{\mathrm{lit}}(t; \varepsilon) := \sum_{j=0}^{J} \varepsilon^j \mathcal{B}_j(t),$$
using signed powers $\varepsilon^j$ instead of $|\varepsilon|^j$. -/
@[nolint defsWithUnderscore]
def literalAlg4Bound {J : ℕ} (B : ℕ → ℝ → ℝ) (t eps : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (J + 1), eps ^ j * B j t

/-- Function-level defining formula for `literalAlg4Bound`. -/
theorem literalAlg4Bound_def {J : ℕ} (B : ℕ → ℝ → ℝ) :
    literalAlg4Bound (J := J) B =
      fun (t eps : ℝ) ↦ ∑ j ∈ Finset.range (J + 1), eps ^ j * B j t := by
  rfl

/-- Pointwise evaluation of `literalAlg4Bound`. -/
@[simp, grind =]
theorem literalAlg4Bound_apply {J : ℕ} (B : ℕ → ℝ → ℝ) (t eps : ℝ) :
    literalAlg4Bound (J := J) B t eps = ∑ j ∈ Finset.range (J + 1), eps ^ j * B j t := by
  rfl

/-- Counterexample to `ms.tex:475, 486` (Algorithm 4): on $v' + v + \varepsilon v^2 = 0$ with
$v(0) = 0$, the exact expansion has $v_j = 0$ for all $j$ ($v(t; \varepsilon) = 0$). Taking
approximants $u_0(t) = 0$ ($r_0 = 0$, $\mathcal{B}_0 = 0$) and $u_1(t) = -t$ ($r_1(t) = -1 - t$,
$\mathcal{B}_1(t) = \mathcal{I}_{-1}(|r_1|)(t) \ge 0$), truncation order $J = 1$, and
$\varepsilon = -1/2$ yields $\eta(1; -1/2) = 1/2$, while the unamended signed sum gives
$\mathcal{B}^{\mathrm{lit}}(1; -1/2) = -\frac{1}{2}\mathcal{B}_1(1) \le 0 < \frac{1}{2}$,
violating both $\eta \le \mathcal{B}$ (line 475) and $|\eta| \le \mathcal{B}$ (line 486), whereas
the repaired `nonlinearCompBound` bound holds. -/
theorem erratum3_alg4_signed_eps_fails :
    let P : ℝ[X] := X + 1
    let roots : Fin 1 → ℂ := ![(-1 : ℂ)]
    let u₀ : ℝ → ℝ := fun _ ↦ 0
    let u₁ : ℝ → ℝ := fun t ↦ -t
    let r₀ : ℝ → ℝ := fun _ ↦ 0
    let r₁ : ℝ → ℝ := fun t ↦ -1 - t
    let uSeq : ℕ → ℝ → ℝ := fun j ↦ if j = 0 then u₀ else if j = 1 then u₁ else fun _ ↦ 0
    let vSeq : ℕ → ℝ → ℝ := fun _ _ ↦ 0
    let rSeq : ℕ → ℝ → ℝ := fun j ↦ if j = 0 then r₀ else if j = 1 then r₁ else fun _ ↦ 0
    let B : ℕ → ℝ → ℝ := nonlinearCompBound roots rSeq uSeq 2
    let u : ℝ → ℝ → ℝ := fun t eps ↦ u₀ t + eps * u₁ t
    let v : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    (P.map (algebraMap ℝ ℂ) = ∏ j : Fin 1, (X - C (roots j))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, PaperLib.ODE.realPolyDiffOp P u₀ t = r₀ t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, PaperLib.ODE.realPolyDiffOp P u₁ t = r₁ t) ∧
      nonlinearCompBound roots rSeq uSeq 2 0 1 = 0 ∧
      0 ≤ nonlinearCompBound roots rSeq uSeq 2 1 1 ∧
      literalAlg4Bound (J := 1) B 1 (-1 / 2) ≤ 0 ∧
      literalAlg4Bound (J := 1) B 1 (-1 / 2) <
        errFun (fun t ↦ u t (-1 / 2)) (fun t ↦ v t (-1 / 2)) 1 ∧
      literalAlg4Bound (J := 1) B 1 (-1 / 2) <
        |errFun (fun t ↦ u t (-1 / 2)) (fun t ↦ v t (-1 / 2)) 1| ∧
      u₀ 0 = 0 ∧
      u₁ 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        PaperLib.ODE.realPolyDiffOp P (fun _ : ℝ ↦ (0 : ℝ)) t + (-1 / 2 : ℝ) * (0 : ℝ) ^ 2 = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        PaperLib.ODE.realPolyDiffOp P (vSeq 1) t + nlCoeff 2 0 (fun m ↦ vSeq m t) = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        PaperLib.ODE.realPolyDiffOp P u₁ t +
          nlCoeff 2 0 (fun m ↦ if m = 0 then u₀ t else u₁ t) = r₁ t) ∧
      |errFun (fun t ↦ pertApprox uSeq 1 t (-1 / 2)) (fun _ ↦ 0) 1| ≤
        ∑ j ∈ Finset.range 2,
          nonlinearCompBound roots rSeq uSeq 2 j 1 * |(-1 / 2 : ℝ)| ^ j := by
  intro P roots u₀ u₁ r₀ r₁ uSeq vSeq rSeq B u v
  have hP_fac : P.map (algebraMap ℝ ℂ) = ∏ j : Fin 1, (X - C (roots j)) := by
    simp [P, roots, sub_neg_eq_add]
  have hu₀_eq : ∀ t ∈ Icc (0 : ℝ) 1, PaperLib.ODE.realPolyDiffOp P u₀ t = r₀ t := by
    intro t _
    have hu₀_zero : u₀ = (0 : ℝ → ℝ) := rfl
    rw [hu₀_zero, PaperLib.ODE.realPolyDiffOp_zero_fun]
  have hu₁_eq : ∀ t ∈ Icc (0 : ℝ) 1, PaperLib.ODE.realPolyDiffOp P u₁ t = r₁ t := by
    intro t _
    simp only [P, PaperLib.ODE.realPolyDiffOp_add_left, PaperLib.ODE.realPolyDiffOp_X,
      PaperLib.ODE.realPolyDiffOp_one, r₁]
    have hd : deriv u₁ t = -1 := by
      have h : HasDerivAt u₁ (-1) t := by convert (hasDerivAt_id' t).neg using 1
      exact h.deriv
    rw [hd]
    simp only [u₁]
    ring
  have hB0_all : ∀ s : ℝ, nonlinearCompBound roots rSeq uSeq 2 0 s = 0 := by
    intro s
    simp [nonlinearCompBound_zero_apply, realTightConstBound_apply, roots, rSeq, r₀]
  have hB0 : nonlinearCompBound roots rSeq uSeq 2 0 1 = 0 := hB0_all 1
  have hnl_zero : ∀ s : ℝ,
      nlDiffBound 2 0 (fun m ↦ uSeq m s)
        (fun m ↦ nonlinearCompBound roots rSeq uSeq 2 m s) = 0 := by
    intro s
    rw [nlDiffBound_apply]
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    have hsum_c : (Finset.range 2).sum c = 0 := (Finset.mem_finsuppAntidiag.mp hc).1
    have hci : ∀ i ∈ Finset.range 2, c i = 0 := fun i hi ↦
      Nat.eq_zero_of_le_zero (hsum_c ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)
    have hprod :
        ∏ i ∈ Finset.range 2,
            (|uSeq (c i) s| + nonlinearCompBound roots rSeq uSeq 2 (c i) s) =
          ∏ i ∈ Finset.range 2, |uSeq (c i) s| := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [hci i hi, hB0_all s, add_zero]
    rw [hprod, sub_self]
  have hB1_nonneg : 0 ≤ nonlinearCompBound roots rSeq uSeq 2 1 1 := by
    rw [nonlinearCompBound_succ_apply]
    have hzero_term :
        realTightConstBound roots
          (fun s ↦ nlDiffBound 2 0 (fun m ↦ uSeq m s)
            (fun m ↦ nonlinearCompBound roots rSeq uSeq 2 m s)) 1 = 0 := by
      have hfn :
          (fun s ↦ nlDiffBound 2 0 (fun m ↦ uSeq m s)
            (fun m ↦ nonlinearCompBound roots rSeq uSeq 2 m s)) = fun _ ↦ 0 :=
        funext hnl_zero
      rw [hfn]
      simp [realTightConstBound_apply, roots]
    rw [hzero_term, add_zero]
    exact realTightConstBound_nonneg roots zero_le_one
      ((continuous_const.sub continuous_id).continuousOn) (right_mem_Icc.mpr zero_le_one)
  have hlit_le : literalAlg4Bound (J := 1) B 1 (-1 / 2) ≤ 0 := by
    simp only [literalAlg4Bound_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pow_zero, one_mul, pow_one]
    have hB0' : B 0 1 = 0 := hB0
    have hB1' : 0 ≤ B 1 1 := hB1_nonneg
    linarith
  have herr_eq : errFun (fun t ↦ u t (-1 / 2)) (fun t ↦ v t (-1 / 2)) 1 = 1 / 2 := by
    simp only [errFun_apply, u, u₀, u₁, v]
    norm_num
  have herr_abs : |errFun (fun t ↦ u t (-1 / 2)) (fun t ↦ v t (-1 / 2)) 1| = 1 / 2 := by
    rw [herr_eq]
    norm_num
  have hu₀_ic : u₀ 0 = 0 := rfl
  have hu₁_ic : u₁ 0 = 0 := by simp [u₁]
  have hv_nl_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      PaperLib.ODE.realPolyDiffOp P (fun _ : ℝ ↦ (0 : ℝ)) t + (-1 / 2 : ℝ) * (0 : ℝ) ^ 2 = 0 := by
    intro t _
    have h0 : PaperLib.ODE.realPolyDiffOp P (fun _ : ℝ ↦ (0 : ℝ)) t = 0 :=
      PaperLib.ODE.realPolyDiffOp_zero_fun P t
    rw [h0]
    norm_num
  have hv₁_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      PaperLib.ODE.realPolyDiffOp P (vSeq 1) t + nlCoeff 2 0 (fun m ↦ vSeq m t) = 0 := by
    intro t _
    rw [nlCoeff_zero_deg]
    have h0 : PaperLib.ODE.realPolyDiffOp P (vSeq 1) t = 0 :=
      PaperLib.ODE.realPolyDiffOp_zero_fun P t
    rw [h0]
    simp [vSeq]
  have hu₁_nl_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      PaperLib.ODE.realPolyDiffOp P u₁ t +
        nlCoeff 2 0 (fun m ↦ if m = 0 then u₀ t else u₁ t) = r₁ t := by
    intro t ht
    rw [hu₁_eq t ht, nlCoeff_zero_deg]
    simp [u₀]
  have hrep_nl :
      |errFun (fun t ↦ pertApprox uSeq 1 t (-1 / 2)) (fun _ ↦ 0) 1| ≤
        ∑ j ∈ Finset.range 2,
          nonlinearCompBound roots rSeq uSeq 2 j 1 * |(-1 / 2 : ℝ)| ^ j := by
    have hu_cd : ∀ j ≤ 1, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (uSeq j) t := by
      intro j hj t _
      rcases j with _ | _ | j
      · exact contDiffAt_const
      · exact contDiffAt_id.neg
      · omega
    have hv_cd : ∀ j ≤ 1, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (vSeq j) t := fun _ _ _ _ ↦
      contDiffAt_const
    have hic0 : ∀ m < 1, iteratedDeriv m (uSeq 0) 0 = iteratedDeriv m (vSeq 0) 0 := by
      intro m hm
      rw [Nat.lt_one_iff.mp hm]
      simp [uSeq, vSeq, u₀]
    have hicu_succ : ∀ j < 1, ∀ m < 1, iteratedDeriv m (uSeq (j + 1)) 0 = 0 := by
      intro j hj m hm
      rw [Nat.lt_one_iff.mp hj, Nat.lt_one_iff.mp hm]
      simp [uSeq, u₁]
    have hicv_succ : ∀ j < 1, ∀ m < 1, iteratedDeriv m (vSeq (j + 1)) 0 = 0 := by
      intro j _ m hm
      rw [Nat.lt_one_iff.mp hm]
      simp [vSeq]
    have hr_cont : ∀ j ≤ 1, ContinuousOn (rSeq j) (Icc 0 1) := by
      intro j hj
      rcases j with _ | _ | j
      · exact continuousOn_const
      · exact (continuous_const.sub continuous_id).continuousOn
      · omega
    have hv0 : ∀ t ∈ Icc (0 : ℝ) 1, PaperLib.ODE.realPolyDiffOp P (vSeq 0) t = (0 : ℝ) := fun t _ ↦
      PaperLib.ODE.realPolyDiffOp_zero_fun P t
    have hu0 : ∀ t ∈ Icc (0 : ℝ) 1,
        PaperLib.ODE.realPolyDiffOp P (uSeq 0) t = (0 : ℝ) + rSeq 0 t := by
      intro t ht
      simpa [uSeq, rSeq] using hu₀_eq t ht
    have hv_succ : ∀ j < 1, ∀ t ∈ Icc (0 : ℝ) 1,
        PaperLib.ODE.realPolyDiffOp P (vSeq (j + 1)) t + nlCoeff 2 j (fun m ↦ vSeq m t) = 0 := by
      intro j hj t ht
      rw [Nat.lt_one_iff.mp hj]
      exact hv₁_eq t ht
    have hu_succ : ∀ j < 1, ∀ t ∈ Icc (0 : ℝ) 1,
        PaperLib.ODE.realPolyDiffOp P (uSeq (j + 1)) t +
          nlCoeff 2 j (fun m ↦ uSeq m t) = rSeq (j + 1) t := by
      intro j hj t ht
      rw [Nat.lt_one_iff.mp hj]
      have hnl : nlCoeff 2 0 (fun m ↦ uSeq m t) =
          nlCoeff 2 0 (fun m ↦ if m = 0 then u₀ t else u₁ t) := by
        rw [nlCoeff_zero_deg, nlCoeff_zero_deg]
        simp [uSeq]
      simpa [uSeq, rSeq, hnl] using hu₁_nl_eq t ht
    have hbound := abs_pertApprox_sub_le_nonlinearCompBound_of_tail_eq_zero (f := fun _ ↦ 0)
      (eps := -1 / 2) roots hP_fac 2 1 zero_le_one hu_cd hv_cd hic0 hicu_succ hicv_succ
      hr_cont hv0 hu0 hv_succ hu_succ (right_mem_Icc.mpr zero_le_one) (fun _ ↦ rfl)
    simpa [errFun_apply, vSeq] using hbound
  refine ⟨hP_fac, hu₀_eq, hu₁_eq, hB0, hB1_nonneg, hlit_le, ?_, ?_, hu₀_ic, hu₁_ic,
    hv_nl_eq, hv₁_eq, hu₁_nl_eq, hrep_nl⟩
  · rw [herr_eq]
    linarith
  · rw [herr_abs]
    linarith

/-! ### 4. Erratum 4: Constant PDE Bound Without $c > 0$ or Reachability (`ms.tex:535–553`) -/

/-- First counterexample to Algorithm 5 (`alg:linear-first-order-pde-constant`, `ms.tex:535–553`):
requiring only $c \ne 0$ allows $c < 0$, causing exponential growth along characteristics. On
$\Omega = [0, 1]^2$ with $\Gamma = \{0\} \times [0, 1]$, $a = 1$, $b = 0$, $c = -1$, $f = 0$,
$v = 0$, and $u(x, y) = e^x - 1$, we have $c(p) \ne 0$ and $|r(p)/c(p)| = 1$ everywhere on
$\Omega$, yet $|\eta(1, 0)| = e - 1 > 1$. -/
theorem erratum4a_negative_c_fails :
    let Ω : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    let Γ : Set (ℝ × ℝ) := {(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1
    let a : ℝ × ℝ → ℝ := fun _ ↦ 1
    let b : ℝ × ℝ → ℝ := fun _ ↦ 0
    let c : ℝ × ℝ → ℝ := fun _ ↦ -1
    let f : ℝ × ℝ → ℝ := fun _ ↦ 0
    let v : ℝ × ℝ → ℝ := fun _ ↦ 0
    let u : ℝ × ℝ → ℝ := fun p ↦ Real.exp p.1 - 1
    let r : ℝ × ℝ → ℝ := fun _ ↦ 1
    (∀ p ∈ Ω, c p ≠ 0) ∧
      (∀ p ∈ Ω, DifferentiableAt ℝ u p) ∧
      (∀ p ∈ Ω, DifferentiableAt ℝ v p) ∧
      (∀ p ∈ Γ, u p = v p) ∧
      (∀ p ∈ Ω, firstOrderPdeOp a b c v p = f p) ∧
      (∀ p ∈ Ω, firstOrderPdeOp a b c u p = f p + r p) ∧
      (∀ p ∈ Ω, |r p / c p| = 1) ∧
      (1 : ℝ) < |errFun u v (1, 0)| := by
  intro Ω Γ a b c f v u r
  have hu_fderiv : ∀ p : ℝ × ℝ,
      HasFDerivAt u (Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p := fun p ↦
    (hasFDerivAt_comp_fst p (Real.hasDerivAt_exp p.1)).sub_const (1 : ℝ)
  have hbc : ∀ p ∈ Γ, u p = v p := by
    intro p hp
    simp only [Γ, mem_prod, mem_singleton_iff] at hp
    simp [u, v, hp.1]
  have hv_eq : ∀ p ∈ Ω, firstOrderPdeOp a b c v p = f p := fun _ _ ↦ by
    simp [firstOrderPdeOp_apply, a, b, c, v, f]
  have hu_eq : ∀ p ∈ Ω, firstOrderPdeOp a b c u p = f p + r p := by
    intro p _
    simp only [firstOrderPdeOp_apply, (hu_fderiv p).fderiv, ContinuousLinearMap.coe_fst',
      smul_apply, smul_eq_mul, a, b, c, u, f, r]
    ring
  have hrc : ∀ p ∈ Ω, |r p / c p| = 1 := fun _ _ ↦ by norm_num [r, c]
  have herr : |errFun u v (1, 0)| = Real.exp 1 - 1 := by
    simp only [errFun_apply, u, v, sub_zero]
    exact abs_of_pos (by linarith [two_lt_exp_one])
  refine ⟨fun _ _ ↦ by norm_num [c], fun p _ ↦ (hu_fderiv p).differentiableAt,
    fun _ _ ↦ differentiableAt_const 0, hbc, hv_eq, hu_eq, hrc, ?_⟩
  rw [herr]
  linarith [two_lt_exp_one]

/-- Second counterexample to Algorithm 5 (`alg:linear-first-order-pde-constant`, `ms.tex:535–553`)
on the Section 7.4.2 PDE (`eq:hard-to-solve-characteristics`, `ms.tex:692–695`):
$(x^2 + y^2 + 1)v_x + (x^2 - y^2 + 2)v_y + (3 - 2x)v = 6 - 4x$ on $\Omega = [-1, 1]^2$ with
$\Gamma = (\{-1\} \times [-1, 1]) \cup ([-1, 1] \times \{1\})$ and exact solution $v(x, y) = 2$.
Even though $c(x, y) = 3 - 2x \ge 1 > 0$ everywhere on $\Omega$, the inflow boundary $\Gamma$
does not supply forward characteristics reaching the corner $(1, -1) \in \Omega$. A $C^1$
perturbation supported in an $O(\delta)$ neighborhood of $(1, -1)$ matches $v$ on $\Gamma$ and
satisfies $|r(p)/c(p)| \le \frac{3}{4}\delta^2$ on all of $\Omega$ while
$|\eta(1, -1)| = \delta^2$. -/
theorem erratum4b_outflow_boundary_fails :
    let δ : ℝ := 1 / 1000
    let Ω : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
    let Γ : Set (ℝ × ℝ) := ({(-1 : ℝ)} ×ˢ Icc (-1 : ℝ) 1) ∪ (Icc (-1 : ℝ) 1 ×ˢ {(1 : ℝ)})
    let a : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 + p.2 ^ 2 + 1
    let b : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 - p.2 ^ 2 + 2
    let c : ℝ × ℝ → ℝ := fun p ↦ 3 - 2 * p.1
    let f : ℝ × ℝ → ℝ := fun p ↦ 6 - 4 * p.1
    let v : ℝ × ℝ → ℝ := fun _ ↦ 2
    let q : ℝ × ℝ → ℝ := fun p ↦
      δ + 2 * (p.1 - 1) - 3 * (p.2 + 1) - (p.1 - 1) ^ 2 / 3 +
        2 * (p.1 - 1) * (p.2 + 1) + (p.2 + 1) ^ 2
    let u : ℝ × ℝ → ℝ := fun p ↦ 2 + (1 - (p.1 - 1) / 2) * (max (0 : ℝ) (q p)) ^ 2
    let r : ℝ × ℝ → ℝ := fun p ↦ firstOrderPdeOp a b c u p - f p
    (∀ p ∈ Ω, 1 ≤ c p) ∧
      (∀ p ∈ Ω, DifferentiableAt ℝ u p) ∧
      (∀ p ∈ Ω, DifferentiableAt ℝ v p) ∧
      (∀ p ∈ Γ, u p = v p) ∧
      (∀ p ∈ Ω, firstOrderPdeOp a b c v p = f p) ∧
      (∀ p ∈ Ω, firstOrderPdeOp a b c u p = f p + r p) ∧
      (∀ p ∈ Ω, |r p / c p| ≤ (3 / 4) * δ ^ 2) ∧
      ((3 / 4) * δ ^ 2 < |errFun u v (1, -1)|) ∧
      (sSup ((fun p ↦ |r p / c p|) '' Ω) < |errFun u v (1, -1)|) ∧
      ContDiff ℝ 1 u := by
  intro δ Ω Γ a b c f v q u r
  let qx : ℝ × ℝ → ℝ := fun p ↦ 2 - 2 * (p.1 - 1) / 3 + 2 * (p.2 + 1)
  let qy : ℝ × ℝ → ℝ := fun p ↦ -3 + 2 * (p.1 - 1) + 2 * (p.2 + 1)
  have hq_fderiv : ∀ p : ℝ × ℝ,
      HasFDerivAt q
        (qx p • ContinuousLinearMap.fst ℝ ℝ ℝ + qy p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    intro p
    have hξ : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 - 1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      convert (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).sub_const (1 : ℝ) using 1
    have hζ : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2 + 1) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      convert (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).add_const (1 : ℝ) using 1
    have hξ2 : HasFDerivAt (fun z : ℝ × ℝ ↦ (z.1 - 1) ^ 2)
        ((2 * (p.1 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      simpa using hasFDerivAt_comp_fst p (((hasDerivAt_id' p.1).sub_const 1).pow 2)
    have hζ2 : HasFDerivAt (fun z : ℝ × ℝ ↦ (z.2 + 1) ^ 2)
        ((2 * (p.2 + 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      simpa using hasFDerivAt_comp_snd p (((hasDerivAt_id' p.2).add_const 1).pow 2)
    have hξζ : HasFDerivAt (fun z : ℝ × ℝ ↦ (z.1 - 1) * (z.2 + 1))
        ((p.1 - 1) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          (p.2 + 1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      hξ.mul hζ
    have hcomb :=
      (((((hasFDerivAt_const δ p).add (hξ.const_mul 2)).sub (hζ.const_mul 3)).sub
        (hξ2.const_mul (3⁻¹ : ℝ))).add (hξζ.const_mul 2)).add hζ2
    have hq_fun :
        ((((((fun _ : ℝ × ℝ ↦ δ) + fun y ↦ 2 * (y.1 - 1)) - fun y ↦ 3 * (y.2 + 1)) -
            fun y ↦ (3⁻¹ : ℝ) * (y.1 - 1) ^ 2) + fun y ↦ 2 * ((y.1 - 1) * (y.2 + 1))) +
          fun z ↦ (z.2 + 1) ^ 2) = q := by
      ext z
      dsimp only [Pi.add_apply, Pi.sub_apply, q]
      ring
    rw [hq_fun] at hcomb
    refine hcomb.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [add_apply, sub_apply, zero_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, qx, qy]
    ring
  have hu_fderiv : ∀ p : ℝ × ℝ,
      HasFDerivAt u
        ((-((max (0 : ℝ) (q p)) ^ 2) / 2 +
            (1 - (p.1 - 1) / 2) * (2 * max (0 : ℝ) (q p)) * qx p) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((1 - (p.1 - 1) / 2) * (2 * max (0 : ℝ) (q p)) * qy p) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    intro p
    have hw : HasFDerivAt (fun z : ℝ × ℝ ↦ 1 - (z.1 - 1) / 2)
        ((-(1 / 2 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      have h1 := (hasFDerivAt_const (1 : ℝ) p).sub
        (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).sub_const (1 : ℝ)).const_mul (2⁻¹ : ℝ))
      have hw_fun : ((fun _ : ℝ × ℝ ↦ (1 : ℝ)) - fun y ↦ (2⁻¹ : ℝ) * (y.1 - 1)) =
          fun z : ℝ × ℝ ↦ 1 - (z.1 - 1) / 2 := by
        ext z
        dsimp only [Pi.sub_apply]
        ring
      rw [hw_fun] at h1
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [sub_apply, zero_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
      ring
    have hpsi : HasFDerivAt (fun z : ℝ × ℝ ↦ (max (0 : ℝ) (q z)) ^ 2)
        ((2 * max (0 : ℝ) (q p)) •
          (qx p • ContinuousLinearMap.fst ℝ ℝ ℝ + qy p • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      (hasDerivAt_max_zero_sq (q p)).comp_hasFDerivAt p (hq_fderiv p)
    have hprod := (hasFDerivAt_const (2 : ℝ) p).add (hw.mul hpsi)
    have hu_fun : ((fun _ : ℝ × ℝ ↦ (2 : ℝ)) +
          (fun z : ℝ × ℝ ↦ 1 - (z.1 - 1) / 2) * fun z ↦ (max (0 : ℝ) (q z)) ^ 2) = u := by
      ext z
      rfl
    rw [hu_fun] at hprod
    refine hprod.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [add_apply, zero_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  have hu_diff : ∀ p : ℝ × ℝ, DifferentiableAt ℝ u p := fun p ↦ (hu_fderiv p).differentiableAt
  have hbc : ∀ p ∈ Γ, u p = v p := by
    intro p hp
    rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · simp only [mem_singleton_iff] at hx
      have hq_neg : q p ≤ 0 := by
        dsimp only [q, δ]
        rw [hx]
        nlinarith only [hy.1, hy.2]
      simp [u, v, max_eq_left hq_neg]
    · simp only [mem_singleton_iff] at hy
      have hq_neg : q p ≤ 0 := by
        dsimp only [q, δ]
        rw [hy]
        nlinarith only [hx.1, hx.2]
      simp [u, v, max_eq_left hq_neg]
  have hc_ge : ∀ p ∈ Ω, 1 ≤ c p := fun p hp ↦ by
    dsimp only [c]
    linarith [hp.1.2]
  have hv_eq : ∀ p ∈ Ω, firstOrderPdeOp a b c v p = f p := fun p _ ↦ by
    simp only [firstOrderPdeOp_apply, v, fderiv_const_apply, zero_apply,
      mul_zero, add_zero, zero_add, c, f]
    ring
  have hu_pde_formula : ∀ p : ℝ × ℝ,
      r p = (-a p / 2 + c p * (1 - (p.1 - 1) / 2)) * (max (0 : ℝ) (q p)) ^ 2 +
        2 * (1 - (p.1 - 1) / 2) * (a p * qx p + b p * qy p) * max (0 : ℝ) (q p) := by
    intro p
    simp only [r, firstOrderPdeOp_apply, (hu_fderiv p).fderiv, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add, u, c, f]
    ring
  have hr_bound : ∀ p ∈ Ω, |r p / c p| ≤ (3 / 4) * δ ^ 2 := by
    intro p hp
    have hcp : 1 ≤ c p := hc_ge p hp
    have hc_pos : 0 < c p := by linarith
    rw [abs_div, abs_of_pos hc_pos, div_le_iff₀ hc_pos]
    have hr_le : |r p| ≤ (3 / 4) * δ ^ 2 := by
      by_cases hq : q p ≤ 0
      · rw [hu_pde_formula p]
        simp only [max_eq_left hq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, add_zero, abs_zero]
        positivity
      · push Not at hq
        let ξ : ℝ := p.1 - 1
        let ζ : ℝ := p.2 + 1
        have hξ_lo : -2 ≤ ξ := by dsimp only [ξ]; linarith [hp.1.1]
        have hξ_hi : ξ ≤ 0 := by dsimp only [ξ]; linarith [hp.1.2]
        have hζ_lo : 0 ≤ ζ := by dsimp only [ζ]; linarith [hp.2.1]
        have hζ_hi : ζ ≤ 2 := by dsimp only [ζ]; linarith [hp.2.2]
        have hq_le_lin : q p ≤ δ + 2 * ξ - ζ := by
          have h1 : ζ ^ 2 ≤ 2 * ζ := by nlinarith only [hζ_lo, hζ_hi]
          have h2 : ξ * ζ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hξ_hi hζ_lo
          have h3 : 0 ≤ ξ ^ 2 := sq_nonneg ξ
          change δ + 2 * ξ - 3 * ζ - ξ ^ 2 / 3 + 2 * ξ * ζ + ζ ^ 2 ≤ δ + 2 * ξ - ζ
          linarith
        have hq_le_δ : q p ≤ δ := by linarith
        have h2ξ : -δ ≤ 2 * ξ := by linarith
        have hξ_small : -(δ / 2) ≤ ξ := by dsimp only [δ] at h2ξ ⊢; linarith
        have hζ_small : ζ ≤ δ := by linarith
        have ha_eq : a p = 3 + 2 * ξ - 2 * ζ + ξ ^ 2 + ζ ^ 2 := by
          dsimp only [a, ξ, ζ]; ring
        have hc_eq : c p = 1 - 2 * ξ := by dsimp only [c, ξ]; ring
        have ha_lo : 3 - 4 * δ ≤ a p := by
          rw [ha_eq]; dsimp only [δ] at *; nlinarith only [hξ_hi, hξ_small, hζ_lo, hζ_small]
        have ha_hi : a p ≤ 3 + 4 * δ := by
          rw [ha_eq]; dsimp only [δ] at *; nlinarith only [hξ_hi, hξ_small, hζ_lo, hζ_small]
        have hdir_eq : a p * qx p + b p * qy p =
            (5 / 3) * ξ ^ 2 + (40 / 3) * ξ * ζ + 5 * ζ ^ 2 +
              (4 / 3) * ξ ^ 3 + 4 * ξ ^ 2 * ζ - (8 / 3) * ξ * ζ ^ 2 := by
          dsimp only [a, b, qx, qy, ξ, ζ]; ring
        have hξ_sq : ξ ^ 2 ≤ δ ^ 2 := by
          dsimp only [δ] at *; nlinarith only [hξ_hi, hξ_small]
        have hζ_sq : ζ ^ 2 ≤ δ ^ 2 := by
          dsimp only [δ] at *; nlinarith only [hζ_lo, hζ_small]
        have hξζ_lo : -δ ^ 2 ≤ ξ * ζ := by
          dsimp only [δ] at *; nlinarith only [hξ_hi, hξ_small, hζ_lo, hζ_small]
        have hξζ_hi : ξ * ζ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hξ_hi hζ_lo
        have hξ3_lo : -δ ^ 2 ≤ ξ ^ 3 := by
          have : ξ ^ 3 = ξ * ξ ^ 2 := by ring
          rw [this]; dsimp only [δ] at *; nlinarith only [hξ_hi, hξ_small, hξ_sq]
        have hξ3_hi : ξ ^ 3 ≤ 0 := by
          have : ξ ^ 3 = ξ * ξ ^ 2 := by ring
          rw [this]; nlinarith only [hξ_hi, sq_nonneg ξ]
        have hξ2ζ_lo : 0 ≤ ξ ^ 2 * ζ := mul_nonneg (sq_nonneg ξ) hζ_lo
        have hξ2ζ_hi : ξ ^ 2 * ζ ≤ δ ^ 2 := by
          dsimp only [δ] at *; nlinarith only [hξ_sq, hζ_lo, hζ_small]
        have hξζ2_lo : -δ ^ 2 ≤ ξ * ζ ^ 2 := by
          dsimp only [δ] at *; nlinarith only [hξ_hi, hξ_small, hζ_sq]
        have hξζ2_hi : ξ * ζ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hξ_hi (sq_nonneg ζ)
        have hdir_lo : -20 * δ ^ 2 ≤ a p * qx p + b p * qy p := by
          rw [hdir_eq]; dsimp only [δ] at *
          linarith [sq_nonneg ξ, sq_nonneg ζ, hξζ_lo, hξ3_lo, hξ2ζ_lo, hξζ2_hi]
        have hdir_hi : a p * qx p + b p * qy p ≤ 20 * δ ^ 2 := by
          rw [hdir_eq]; dsimp only [δ] at *
          linarith [hξ_sq, hζ_sq, hξζ_hi, hξ3_hi, hξ2ζ_hi, hξζ2_lo]
        have hcoef1_lo : -(1 / 2) - 3 * δ ≤ -a p / 2 + c p * (1 - ξ / 2) := by
          rw [hc_eq]; dsimp only [δ] at *; nlinarith only [ha_hi, hξ_hi, hξ_small]
        have hcoef1_hi : -a p / 2 + c p * (1 - ξ / 2) ≤ -(1 / 2) + 5 * δ := by
          rw [hc_eq]; dsimp only [δ] at *; nlinarith only [ha_lo, hξ_hi, hξ_small]
        have hq_sq_le : q p ^ 2 ≤ δ ^ 2 := by
          nlinarith only [hq, hq_le_δ]
        have hw_lo : 1 ≤ 1 - ξ / 2 := by linarith
        have hw_hi : 1 - ξ / 2 ≤ 1 + δ := by dsimp only [δ] at *; linarith
        have hterm1_lo : -(3 / 5) * δ ^ 2 ≤ (-a p / 2 + c p * (1 - ξ / 2)) * q p ^ 2 := by
          dsimp only [δ] at *; norm_num at hcoef1_lo hcoef1_hi hq_sq_le ⊢
          nlinarith only [hcoef1_lo, hcoef1_hi, hq, hq_le_δ, hq_sq_le]
        have hterm1_hi : (-a p / 2 + c p * (1 - ξ / 2)) * q p ^ 2 ≤ 0 := by
          dsimp only [δ] at *; norm_num at hcoef1_hi ⊢
          nlinarith only [hcoef1_hi, hq]
        have h12_lo : -45 * δ ^ 2 ≤ 2 * (1 - ξ / 2) * (a p * qx p + b p * qy p) := by
          dsimp only [δ] at *; norm_num at hw_hi hdir_lo hdir_hi ⊢
          nlinarith only [hw_lo, hw_hi, hdir_lo, hdir_hi]
        have h12_hi : 2 * (1 - ξ / 2) * (a p * qx p + b p * qy p) ≤ 45 * δ ^ 2 := by
          dsimp only [δ] at *; norm_num at hw_hi hdir_lo hdir_hi ⊢
          nlinarith only [hw_lo, hw_hi, hdir_lo, hdir_hi]
        have hterm2_lo : -45 * δ ^ 3 ≤
            2 * (1 - ξ / 2) * (a p * qx p + b p * qy p) * q p := by
          dsimp only [δ] at *; norm_num at h12_lo h12_hi hq_le_δ ⊢
          nlinarith only [h12_lo, h12_hi, hq, hq_le_δ]
        have hterm2_hi : 2 * (1 - ξ / 2) * (a p * qx p + b p * qy p) * q p ≤
            45 * δ ^ 3 := by
          dsimp only [δ] at *; norm_num at h12_lo h12_hi hq_le_δ ⊢
          nlinarith only [h12_lo, h12_hi, hq, hq_le_δ]
        rw [hu_pde_formula p, max_eq_right hq.le]
        change |(-a p / 2 + c p * (1 - ξ / 2)) * q p ^ 2 +
          2 * (1 - ξ / 2) * (a p * qx p + b p * qy p) * q p| ≤ (3 / 4) * δ ^ 2
        rw [abs_le]
        dsimp only [δ] at hterm1_lo hterm1_hi hterm2_lo hterm2_hi ⊢
        constructor <;> linarith
    have hnonneg : 0 ≤ (3 / 4) * δ ^ 2 := by positivity
    nlinarith only [hr_le, hcp, hnonneg]
  have herr_corner : |errFun u v (1, -1)| = δ ^ 2 := by
    have hq_corner : q (1, -1) = δ := by simp [q]
    have hδ_pos : 0 < δ := by norm_num [δ]
    simp only [errFun_apply, u, v, hq_corner, max_eq_right hδ_pos.le]
    ring_nf
    exact abs_of_pos (sq_pos_of_pos hδ_pos)
  have hu_c1 : ContDiff ℝ 1 u := by
    refine contDiff_one_iff_fderiv.mpr ⟨hu_diff, ?_⟩
    have hfderiv_eq : fderiv ℝ u = fun p : ℝ × ℝ ↦
        (-((max (0 : ℝ) (q p)) ^ 2) / 2 +
            (1 - (p.1 - 1) / 2) * (2 * max (0 : ℝ) (q p)) * qx p) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((1 - (p.1 - 1) / 2) * (2 * max (0 : ℝ) (q p)) * qy p) •
            ContinuousLinearMap.snd ℝ ℝ ℝ :=
      funext fun p ↦ (hu_fderiv p).fderiv
    have hq_cont : Continuous q := by
      dsimp only [q]
      exact (((((continuous_const.add
        (continuous_const.mul (continuous_fst.sub continuous_const))).sub
        (continuous_const.mul (continuous_snd.add continuous_const))).sub
        (((continuous_fst.sub continuous_const).pow 2).div_const 3)).add
        ((continuous_const.mul (continuous_fst.sub continuous_const)).mul
          (continuous_snd.add continuous_const))).add
        ((continuous_snd.add continuous_const).pow 2))
    have hqx_cont : Continuous qx := by
      dsimp only [qx]
      exact (continuous_const.sub
        ((continuous_const.mul (continuous_fst.sub continuous_const)).div_const 3)).add
        (continuous_const.mul (continuous_snd.add continuous_const))
    have hqy_cont : Continuous qy := by
      dsimp only [qy]
      exact (continuous_const.add
        (continuous_const.mul (continuous_fst.sub continuous_const))).add
        (continuous_const.mul (continuous_snd.add continuous_const))
    have hmax_cont : Continuous (fun p : ℝ × ℝ ↦ max (0 : ℝ) (q p)) :=
      continuous_const.max hq_cont
    have hmax_sq_cont : Continuous (fun p : ℝ × ℝ ↦ (max (0 : ℝ) (q p)) ^ 2) :=
      hmax_cont.pow 2
    have hw_cont : Continuous (fun p : ℝ × ℝ ↦ 1 - (p.1 - 1) / 2) :=
      continuous_const.sub ((continuous_fst.sub continuous_const).div_const 2)
    rw [hfderiv_eq]
    exact (((hmax_sq_cont.neg.div_const 2).add
        ((hw_cont.mul (continuous_const.mul hmax_cont)).mul hqx_cont)).smul
        continuous_const).add
      (((hw_cont.mul (continuous_const.mul hmax_cont)).mul hqy_cont).smul continuous_const)
  have hsSup_lt : sSup ((fun p ↦ |r p / c p|) '' Ω) < |errFun u v (1, -1)| := by
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Ω :=
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    have hne : ((fun p ↦ |r p / c p|) '' Ω).Nonempty :=
      ⟨|r (0, 0) / c (0, 0)|, mem_image_of_mem _ h00⟩
    have hsSup_le : sSup ((fun p ↦ |r p / c p|) '' Ω) ≤ (3 / 4) * δ ^ 2 :=
      csSup_le hne fun y hy ↦ by
        rcases hy with ⟨p, hp, rfl⟩
        exact hr_bound p hp
    rw [herr_corner]
    dsimp [δ] at hsSup_le ⊢
    linarith
  refine ⟨hc_ge, fun p _ ↦ hu_diff p, fun _ _ ↦ differentiableAt_const 2,
    hbc, hv_eq, fun p _ ↦ by dsimp [r]; ring, hr_bound, ?_, hsSup_lt, hu_c1⟩
  rw [herr_corner]
  dsimp [δ]
  norm_num

/-! ### 5. Erratum 5: Integrating-Factor Errors in Algorithm 6 (`ms.tex:570`) -/

/-- Unamended Algorithm 6 bound from `ms.tex:570` (`alg:linear-first-order-pde-general`):
$$\mathcal{B}^{\mathrm{lit}}(\gamma(s^*)) := e^{c(\gamma(s^*))}
\int_0^{s^*} r(\gamma(s))\, e^{-c(\gamma(s))\,s}\,ds,$$
omitting $|r|$, inverting the sign of $c$, omitting $s^*$ in the outer exponential, and writing
$c(\gamma(s))\,s$ instead of $\int_0^s c(\gamma(\tau))\,d\tau$. -/
@[nolint defsWithUnderscore]
noncomputable def literalAlg6Bound (c r : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) (sStar : ℝ) : ℝ :=
  Real.exp (c (γ sStar)) * ∫ s in (0 : ℝ)..sStar, r (γ s) * Real.exp (-c (γ s) * s)

/-- Function-level defining formula for `literalAlg6Bound`. -/
theorem literalAlg6Bound_def (c r : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) :
    literalAlg6Bound c r γ = fun sStar : ℝ ↦
      Real.exp (c (γ sStar)) * ∫ s in (0 : ℝ)..sStar, r (γ s) * Real.exp (-c (γ s) * s) := by
  rfl

/-- Pointwise evaluation of `literalAlg6Bound`. -/
@[simp, grind =]
theorem literalAlg6Bound_apply (c r : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) (sStar : ℝ) :
    literalAlg6Bound c r γ sStar =
      Real.exp (c (γ sStar)) * ∫ s in (0 : ℝ)..sStar, r (γ s) * Real.exp (-c (γ s) * s) := by
  rfl

/-- Counterexample to `ms.tex:570` (Algorithm 6): on $v_x + v = 0$ over $\Omega = [0, 5] \times
[0, 1]$ with $\Gamma = \{0\} \times [0, 1]$, exact solution $v(x, y) = 0$, candidate
$u(x, y) = \frac{1}{3}(e^{2x} - e^{-x})$, and residual $r(x, y) = e^{2x}$, along the
characteristic $\gamma(s) = (s, 0)$ at $s^* = 5$ we have
$|\eta(5, 0)| = \frac{1}{3}(e^{10} - e^{-5})$, whereas the unamended Algorithm 6 formula
evaluates to $e(e^5 - 1) < \frac{1}{3}(e^{10} - e^{-5})$ and the repaired `charGeneralBound`
bound holds. -/
theorem erratum5_alg6_wrong_integrating_factor :
    let Ω : Set (ℝ × ℝ) := Icc (0 : ℝ) 5 ×ˢ Icc (0 : ℝ) 1
    let Γ : Set (ℝ × ℝ) := {(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1
    let a : ℝ × ℝ → ℝ := fun _ ↦ 1
    let b : ℝ × ℝ → ℝ := fun _ ↦ 0
    let c : ℝ × ℝ → ℝ := fun _ ↦ 1
    let f : ℝ × ℝ → ℝ := fun _ ↦ 0
    let v : ℝ × ℝ → ℝ := fun _ ↦ 0
    let u : ℝ × ℝ → ℝ := fun p ↦ (1 / 3) * (Real.exp (2 * p.1) - Real.exp (-p.1))
    let r : ℝ × ℝ → ℝ := fun p ↦ Real.exp (2 * p.1)
    let γ : ℝ → ℝ × ℝ := fun s ↦ (s, 0)
    IsIntegralCurveOn γ (charVecField a b) (Icc (0 : ℝ) 5) ∧
      γ 0 ∈ Γ ∧
      γ 5 = (5, 0) ∧
      (∀ s ∈ Icc (0 : ℝ) 5, γ s ∈ Ω) ∧
      (∀ p ∈ Γ, u p = v p) ∧
      (∀ p ∈ Ω, firstOrderPdeOp a b c v p = f p) ∧
      (∀ p ∈ Ω, firstOrderPdeOp a b c u p = f p + r p) ∧
      literalAlg6Bound c r γ 5 = Real.exp 1 * (Real.exp 5 - 1) ∧
      |errFun u v (5, 0)| = (1 / 3) * (Real.exp 10 - Real.exp (-5)) ∧
      literalAlg6Bound c r γ 5 < |errFun u v (5, 0)| ∧
      |errFun u v (5, 0)| ≤ charGeneralBound c r γ 5 := by
  intro Ω Γ a b c f v u r γ
  have hγ : IsIntegralCurveOn γ (charVecField a b) (Icc (0 : ℝ) 5) := by
    intro s _
    have hpair : HasDerivAt γ (1, 0) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s (0 : ℝ))
    simpa [charVecField_apply, a, b] using hpair.hasDerivWithinAt
  have hbc : ∀ p ∈ Γ, u p = v p := by
    intro p hp
    simp only [Γ, mem_prod, mem_singleton_iff] at hp
    simp [u, v, hp.1]
  have hu_fderiv : ∀ p : ℝ × ℝ,
      HasFDerivAt u
        (((1 / 3) * (2 * Real.exp (2 * p.1) + Real.exp (-p.1))) •
          ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    intro p
    have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ Real.exp (2 * z.1))
        ((2 * Real.exp (2 * p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      hasFDerivAt_comp_fst p (hasDerivAt_rexp_const_mul 2 p.1)
    have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ Real.exp (-z.1))
        ((-Real.exp (-p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      convert hasFDerivAt_comp_fst p (hasDerivAt_neg p.1).exp using 1
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, mul_neg, mul_one]
    have hsub := (h1.sub h2).const_mul (1 / 3 : ℝ)
    convert hsub using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [smul_apply, sub_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
    ring
  have hu_eq : ∀ p ∈ Ω, firstOrderPdeOp a b c u p = f p + r p := by
    intro p _
    simp only [firstOrderPdeOp_apply, (hu_fderiv p).fderiv, smul_apply,
      ContinuousLinearMap.coe_fst', smul_eq_mul, a, b, c, u, f, r]
    ring
  have hlit_val : literalAlg6Bound c r γ 5 = Real.exp 1 * (Real.exp 5 - 1) := by
    simp only [literalAlg6Bound_apply, c, r, γ]
    have hintegrand :
        (fun s : ℝ ↦ Real.exp (2 * s) * Real.exp (-1 * s)) = fun s : ℝ ↦ Real.exp s := by
      ext s
      rw [← Real.exp_add]
      have harg : 2 * s + -1 * s = s := by ring
      rw [harg]
    rw [hintegrand, integral_exp, Real.exp_zero]
  have herr_val : |errFun u v (5, 0)| = (1 / 3) * (Real.exp 10 - Real.exp (-5)) := by
    simp only [errFun_apply, u, v, sub_zero]
    have h10 : 2 * (5 : ℝ) = 10 := by ring
    rw [h10]
    refine abs_of_pos ?_
    have hmono : Real.exp (-5) < Real.exp 10 := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hcmp : Real.exp 1 * (Real.exp 5 - 1) < (1 / 3) * (Real.exp 10 - Real.exp (-5)) := by
    have he1 : (2 : ℝ) < Real.exp 1 := two_lt_exp_one
    have he4 : (16 : ℝ) < Real.exp 4 := by
      have hpow : (2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by gcongr
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      exact hpow
    have he5 : (32 : ℝ) < Real.exp 5 := by
      have hpow : (2 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := by gcongr
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      exact hpow
    have he6 : Real.exp 6 = Real.exp 1 * Real.exp 5 := by
      rw [← Real.exp_add]
      norm_num
    have he10 : Real.exp 10 = Real.exp 4 * Real.exp 6 := by
      rw [← Real.exp_add]
      norm_num
    have hem5 : Real.exp (-5) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h6_pos : 0 < Real.exp 6 := Real.exp_pos 6
    nlinarith only [he1, he4, he5, he6, he10, hem5, h6_pos]
  have hv_eq : ∀ p ∈ Ω, firstOrderPdeOp a b c v p = f p := fun _ _ ↦ by
    simp [firstOrderPdeOp_apply, a, b, c, v, f]
  have hr_cont : ContinuousOn (r ∘ γ) (Icc 0 5) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hrep : |errFun u v (5, 0)| ≤ charGeneralBound c r γ 5 :=
    abs_errFun_le_charGeneralBound (by norm_num : (0 : ℝ) ≤ 5) hγ (by simp [Γ, γ]) hbc
      (fun s _ ↦ (hu_fderiv (γ s)).differentiableAt) (fun _ _ ↦ differentiableAt_const 0)
      continuousOn_const hr_cont (fun s hs ↦ hv_eq (γ s) ⟨hs, by simp [γ]⟩)
      (fun s hs ↦ hu_eq (γ s) ⟨hs, by simp [γ]⟩)
  refine ⟨hγ, by simp [Γ, γ], rfl, fun s hs ↦ ⟨hs, by simp [γ]⟩, hbc,
    hv_eq, hu_eq, hlit_val, herr_val, ?_, hrep⟩
  rw [hlit_val, herr_val]
  exact hcmp

end Papers.arxiv_2306_03786

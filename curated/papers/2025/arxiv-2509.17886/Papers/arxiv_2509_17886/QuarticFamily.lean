module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sunder Ram Krishnan,
"Improving Cramér--Rao Bound And Its Variants: An Extrinsic Geometry Perspective",
arXiv:2509.17886, https://arxiv.org/abs/2509.17886.
Original paper copyright (c) 2026 Sunder Ram Krishnan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2509_17886.AugmentedNormal

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# General Asymmetric and Symmetric Quartic Location Family

Analytical foundation for the one-parameter quartic location family
$f_\alpha(x; \theta) = Z(\alpha)^{-1} \exp(-(x - \theta)^4 - \alpha (x - \theta)^3)$ (`\alpha \in
\mathbb{R}`) and its bias-corrected location estimator $T_\alpha(x) = x - \mu_\alpha$ from Section
4.1 (`\label{ex:sat3}`, $\alpha = 0$) and Section 5 (`\label{ex:asym-quartic-aug}`, $\alpha \neq 0$)
of Sunder Ram Krishnan, *Improving Cramér--Rao Bound And Its Variants: An Extrinsic Geometry
Perspective* (`CRB.tex`, `arXiv:2509.17886`).

## Main declarations

- `Papers.arxiv_2509_17886.quarticPartFun`, `Papers.arxiv_2509_17886.quarticDensity`,
  `Papers.arxiv_2509_17886.quarticMeanOffset`, `Papers.arxiv_2509_17886.quarticLocationEst`.
- `Papers.arxiv_2509_17886.integrable_abs_pow_mul_exp_neg_quartic_envelope`,
  `Papers.arxiv_2509_17886.integrable_pow_mul_exp_neg_quartic`,
  `Papers.arxiv_2509_17886.quarticPartFun_pos`, `Papers.arxiv_2509_17886.quarticDensity_pos`,
  `Papers.arxiv_2509_17886.integral_quarticDensity`,
  `Papers.arxiv_2509_17886.integral_eval_mul_cubic_quarticDensity_zero`.
- `Papers.arxiv_2509_17886.quarticJetPoly`,
  `Papers.arxiv_2509_17886.pointwiseJet_quartic_eq_poly`,
  `Papers.arxiv_2509_17886.isRegularStatisticalModel_quartic`,
  `Papers.arxiv_2509_17886.integral_quarticLocationEst`,
  `Papers.arxiv_2509_17886.isUnbiasedRegularEstimator_quartic`.
- `Papers.arxiv_2509_17886.centeredError_quartic`,
  `Papers.arxiv_2509_17886.rawScore_quartic_one`,
  `Papers.arxiv_2509_17886.rawScore_quartic_two`,
  `Papers.arxiv_2509_17886.rawScore_quartic_three`,
  `Papers.arxiv_2509_17886.polynomial_eq_zero_of_ae_mul_sqrtDensity`.

## Source correspondence

Source file: `CRB.tex` (`arXiv:2509.17886`):
- Section 4.1 (`\label{ex:sat3}`, `CRB.tex:665–690`) & Section 5 (`\label{ex:asym-quartic-aug}`,
  `CRB.tex:1307–1360`): `quarticPartFun`, `quarticDensity`, `quarticMeanOffset`,
  `quarticLocationEst`, `quarticPartFun_pos`, `isRegularStatisticalModel_quartic`,
  `isUnbiasedRegularEstimator_quartic`, `centeredError_quartic`, `rawScore_quartic_one`,
  `rawScore_quartic_two`, `rawScore_quartic_three`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17886

open MeasureTheory ProbabilityTheory Combinatorics Filter Polynomial
open scoped InnerProductSpace Matrix Topology ENNReal Submodule

section QuarticFamily

/-- Partition function $Z(\alpha) = \int_{\mathbb{R}} \exp(-u^4 - \alpha u^3)\,du$ of the
asymmetric quartic location family. -/
def quarticPartFun (α : ℝ) : ℝ := ∫ u : ℝ, Real.exp (-u ^ 4 - α * u ^ 3)

/-- Definitional equation for `quarticPartFun`. -/
theorem quarticPartFun_def (α : ℝ) :
    quarticPartFun α = ∫ u : ℝ, Real.exp (-u ^ 4 - α * u ^ 3) := by rfl

/-- Density $f_\alpha(x; \theta) = \exp(-(x - \theta)^4 - \alpha (x - \theta)^3) / Z(\alpha)$ of
the asymmetric quartic location family with asymmetry parameter `α` and location parameter `θ`. -/
def quarticDensity (α θ x : ℝ) : ℝ :=
  Real.exp (-(x - θ) ^ 4 - α * (x - θ) ^ 3) / quarticPartFun α

/-- Definitional equation for `quarticDensity`. -/
theorem quarticDensity_def (α θ : ℝ) :
    quarticDensity α θ =
      fun x ↦ Real.exp (-(x - θ) ^ 4 - α * (x - θ) ^ 3) / quarticPartFun α := by rfl

/-- Pointwise evaluation of `quarticDensity`. -/
@[simp, grind =] theorem quarticDensity_apply (α θ x : ℝ) :
    quarticDensity α θ x = Real.exp (-(x - θ) ^ 4 - α * (x - θ) ^ 3) / quarticPartFun α := by rfl

/-- Mean offset $\mu_\alpha = \mathbb{E}_0[u] = Z(\alpha)^{-1} \int_{\mathbb{R}} u
\exp(-u^4 - \alpha u^3)\,du$ of the asymmetric quartic location family at $\theta = 0$. -/
def quarticMeanOffset (α : ℝ) : ℝ :=
  (∫ u : ℝ, u * Real.exp (-u ^ 4 - α * u ^ 3)) / quarticPartFun α

/-- Definitional equation for `quarticMeanOffset`. -/
theorem quarticMeanOffset_def (α : ℝ) :
    quarticMeanOffset α =
      (∫ u : ℝ, u * Real.exp (-u ^ 4 - α * u ^ 3)) / quarticPartFun α := by rfl

/-- Bias-corrected location estimator $T_\alpha(x) = x - \mu_\alpha$ for the asymmetric quartic
location family. -/
def quarticLocationEst (α x : ℝ) : ℝ := x - quarticMeanOffset α

/-- Definitional equation for `quarticLocationEst`. -/
theorem quarticLocationEst_def (α : ℝ) :
    quarticLocationEst α = fun x ↦ x - quarticMeanOffset α := by rfl

/-- Pointwise evaluation of `quarticLocationEst`. -/
@[simp, grind =] theorem quarticLocationEst_apply (α x : ℝ) :
    quarticLocationEst α x = x - quarticMeanOffset α := by rfl

/-- Any real-valued odd function on `ℝ` has vanishing Lebesgue integral (including the
non-integrable case via Bochner totalization). -/
theorem integral_odd_eq_zero {f : ℝ → ℝ} (hf : ∀ u : ℝ, f (-u) = -f u) : ∫ u : ℝ, f u = 0 := by
  have hneg : ∫ u : ℝ, f (-u) = ∫ u : ℝ, f u := integral_neg_eq_self f volume
  have h1 : ∫ u : ℝ, f (-u) = -∫ u : ℝ, f u := by simp_rw [hf, integral_neg]
  linarith

/-- At $\alpha = 0$, the mean offset $\mu_0$ vanishes by oddness of $u \mapsto u \exp(-u^4)$. -/
@[simp, grind =] theorem quarticMeanOffset_zero : quarticMeanOffset 0 = 0 := by
  rw [quarticMeanOffset_def]
  rw [integral_odd_eq_zero (fun u ↦ by ring_nf), zero_div]

/-- At $\alpha = 0$, the bias-corrected location estimator reduces to `id`. -/
theorem quarticLocationEst_zero : quarticLocationEst 0 = id := by ext x; simp

private def quarticEnvelopeConst (B : ℝ) : ℝ := (B + 2) ^ 2 + B * (B + 2) ^ 3

private theorem neg_quartic_add_abs_cubic_le {B : ℝ} (hB : 0 ≤ B) (u : ℝ) :
    -u ^ 4 + B * |u| ^ 3 ≤ -u ^ 2 + quarticEnvelopeConst B := by
  have hu2 : |u| ^ 2 = u ^ 2 := sq_abs u
  have hu4 : |u| ^ 4 = u ^ 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hu2, ← pow_mul]
  by_cases hle : |u| ≤ B + 2
  · have h1 : u ^ 2 ≤ (B + 2) ^ 2 := hu2 ▸ pow_le_pow_left₀ (abs_nonneg u) hle 2
    have h2 : |u| ^ 3 ≤ (B + 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hle 3
    have h4 : 0 ≤ u ^ 4 := by positivity
    unfold quarticEnvelopeConst; nlinarith
  · push Not at hle
    have hdiff : 2 ≤ |u| - B := by linarith
    have hcube_nonneg : 0 ≤ |u| ^ 3 := by positivity
    have hstep1 : 2 * |u| ^ 3 ≤ |u| ^ 3 * (|u| - B) := by nlinarith
    have hstep2 : u ^ 2 ≤ 2 * |u| ^ 3 := by
      have : |u| ^ 3 = |u| * u ^ 2 := by rw [← hu2]; ring
      nlinarith [sq_nonneg u]
    have hId : |u| ^ 3 * (|u| - B) = u ^ 4 - B * |u| ^ 3 := by rw [← hu4]; ring
    have hEnv : 0 ≤ quarticEnvelopeConst B := by unfold quarticEnvelopeConst; positivity
    linarith

private theorem neg_quartic_le_neg_sq_add {α B : ℝ} (hα : |α| ≤ B) (u : ℝ) :
    -u ^ 4 - α * u ^ 3 ≤ -u ^ 2 + quarticEnvelopeConst B := by
  have hB : 0 ≤ B := (abs_nonneg α).trans hα
  have hprod : -α * u ^ 3 ≤ B * |u| ^ 3 := by
    calc
      -α * u ^ 3 ≤ |-α * u ^ 3| := le_abs_self _
      _ = |α| * |u| ^ 3 := by rw [abs_mul, abs_neg, abs_pow]
      _ ≤ B * |u| ^ 3 := by gcongr
  linarith [neg_quartic_add_abs_cubic_le hB u]

private theorem abs_pow_le_one_add_even_pow (u : ℝ) (k : ℕ) :
    |u| ^ k ≤ 1 + u ^ (2 * k) := by
  have heven : |u| ^ (2 * k) = u ^ (2 * k) := by rw [pow_mul, sq_abs, ← pow_mul]
  by_cases hu : |u| ≤ 1
  · linarith [pow_le_one₀ (n := k) (abs_nonneg u) hu,
      show 0 ≤ u ^ (2 * k) by rw [← heven]; positivity]
  · push Not at hu
    linarith [heven, pow_le_pow_right₀ hu.le (Nat.le_mul_of_pos_left k two_pos)]

/-- Lebesgue integrability of the uniform quartic envelope $|u|^k \exp(-u^4 + B |u|^3)$ for
$B \ge 0$ and $k \in \mathbb{N}$. -/
theorem integrable_abs_pow_mul_exp_neg_quartic_envelope {B : ℝ} (hB : 0 ≤ B) (k : ℕ) :
    Integrable (fun u : ℝ ↦ |u| ^ k * Real.exp (-u ^ 4 + B * |u| ^ 3)) volume := by
  let q : ℝ[X] := 1 + X ^ (2 * k)
  have hdom : Integrable
      (fun u : ℝ ↦ Real.exp (quarticEnvelopeConst B) * (q.eval u * Real.exp (-u ^ 2))) volume :=
    (TauCeti.integrable_eval_mul_exp_neg_sq q).const_mul _
  refine hdom.mono' (by fun_prop) (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (by positivity)]
  have hexp : Real.exp (-u ^ 4 + B * |u| ^ 3) ≤
      Real.exp (quarticEnvelopeConst B) * Real.exp (-u ^ 2) := by
    rw [← Real.exp_add, add_comm (quarticEnvelopeConst B)]
    exact Real.exp_le_exp.mpr (neg_quartic_add_abs_cubic_le hB u)
  have hpoly : |u| ^ k ≤ q.eval u := by simpa [q] using abs_pow_le_one_add_even_pow u k
  have hq_nn : 0 ≤ q.eval u := by linarith [(by positivity : (0 : ℝ) ≤ |u| ^ k), hpoly]
  exact (mul_le_mul hpoly hexp (Real.exp_pos _).le hq_nn).trans_eq (by ring)

/-- Every polynomial moment against $\exp(-u^4 - \alpha u^3)$ is Lebesgue integrable on $\mathbb{R}$
for every $\alpha \in \mathbb{R}$ and $k \in \mathbb{N}$. -/
theorem integrable_pow_mul_exp_neg_quartic (α : ℝ) (k : ℕ) :
    Integrable (fun u : ℝ ↦ u ^ k * Real.exp (-u ^ 4 - α * u ^ 3)) volume := by
  refine (integrable_abs_pow_mul_exp_neg_quartic_envelope (abs_nonneg α) k).mono' (by fun_prop)
    (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  gcongr
  have hprod : -α * u ^ 3 ≤ |α| * |u| ^ 3 :=
    (le_abs_self _).trans_eq (by rw [abs_mul, abs_neg, abs_pow])
  linarith

/-- The partition function $Z(\alpha)$ is strictly positive for every $\alpha \in \mathbb{R}$. -/
theorem quarticPartFun_pos (α : ℝ) : 0 < quarticPartFun α := by
  rw [quarticPartFun_def]
  refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) (by fun_prop) ?_
    (fun u ↦ (Real.exp_pos _).le) (Real.exp_pos _).ne'
  simpa using integrable_pow_mul_exp_neg_quartic α 0

/-- Pointwise strict positivity of `quarticDensity α θ x` for all `α θ x : ℝ`. -/
theorem quarticDensity_pos (α θ x : ℝ) : 0 < quarticDensity α θ x :=
  div_pos (Real.exp_pos _) (quarticPartFun_pos α)

/-- Pointwise strict positivity of `sqrtDensity (quarticDensity α) θ x` for all `α θ x : ℝ`. -/
theorem sqrtDensity_quartic_pos (α θ x : ℝ) : 0 < sqrtDensity (quarticDensity α) θ x := by
  rw [sqrtDensity_apply]; exact Real.sqrt_pos.mpr (quarticDensity_pos α θ x)

/-- Continuity of `x ↦ quarticDensity α θ x` for all `α θ : ℝ`. -/
theorem continuous_quarticDensity_x (α θ : ℝ) : Continuous (quarticDensity α θ) := by
  rw [quarticDensity_def]; fun_prop

private theorem contDiff_quarticDensity_t (α x : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun t ↦ quarticDensity α t x) := by
  simp only [quarticDensity_apply]; fun_prop

private theorem continuous_sqrtDensity_quartic (α θ : ℝ) :
    Continuous (sqrtDensity (quarticDensity α) θ) := by
  rw [sqrtDensity_def, quarticDensity_def]; fun_prop

/-- Unit total mass of `quarticDensity α θ` for all `α θ : ℝ`. -/
theorem integral_quarticDensity (α θ : ℝ) : ∫ x : ℝ, quarticDensity α θ x = 1 := by
  have hshift : (∫ x : ℝ, quarticDensity α θ x) = ∫ u : ℝ, quarticDensity α 0 u := by
    simpa [quarticDensity_apply] using
      integral_sub_right_eq_self (μ := volume) (fun u ↦ quarticDensity α 0 u) θ
  rw [hshift]
  simp only [quarticDensity_apply, sub_zero, div_eq_mul_inv, integral_mul_const,
    ← quarticPartFun_def]
  exact mul_inv_cancel₀ (quarticPartFun_pos α).ne'

/-- Lebesgue integrability of $u^k f_\alpha(u; 0)$ on $\mathbb{R}$ for every $\alpha \in \mathbb{R}$
and $k \in \mathbb{N}$. -/
theorem integrable_pow_quarticDensity_zero (α : ℝ) (k : ℕ) :
    Integrable (fun u : ℝ ↦ u ^ k * quarticDensity α 0 u) volume := by
  simpa only [quarticDensity_apply, sub_zero, mul_div_assoc] using
    (integrable_pow_mul_exp_neg_quartic α k).div_const (quarticPartFun α)

private theorem integrable_pow_sub_densityMeasure_quartic (α θ : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ (x - θ) ^ k) (densityMeasure volume (quarticDensity α) θ) := by
  rw [densityMeasure_def]
  have hmeas : AEMeasurable (quarticDensity α θ) volume :=
    (continuous_quarticDensity_x α θ).aemeasurable
  have hnn : 0 ≤ᵐ[volume] quarticDensity α θ :=
    Eventually.of_forall fun x ↦ (quarticDensity_pos α θ x).le
  rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hmeas hnn]
  have hshift := (integrable_pow_quarticDensity_zero α k).comp_sub_right θ
  refine hshift.congr (Eventually.of_forall fun x ↦ ?_)
  simp [quarticDensity_apply, smul_eq_mul, mul_comm]

private theorem integrable_pow_densityMeasure_quartic (α θ : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (densityMeasure volume (quarticDensity α) θ) := by
  let q : ℝ[X] := (X + C θ) ^ k
  have hq : (fun x : ℝ ↦ x ^ k) = fun x ↦ q.eval (x - θ) := by
    ext x; simp [q]
  rw [hq]
  have hsub : ∀ j ≤ q.natDegree, Integrable (fun x : ℝ ↦ (x - θ) ^ j)
      (densityMeasure volume (quarticDensity α) θ) :=
    fun j _ ↦ integrable_pow_sub_densityMeasure_quartic α θ j
  simp_rw [Polynomial.eval_eq_sum_range]
  exact integrable_finsetSum _ fun j hj ↦
    (hsub j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).const_mul _

/-- Every shifted polynomial `x ↦ P.eval (x - θ)` lies in $L^2(P_{\alpha, \theta})$. -/
theorem memLp_eval_sub_densityMeasure_quartic (α θ : ℝ) (P : ℝ[X]) :
    MemLp (fun x : ℝ ↦ P.eval (x - θ)) 2 (densityMeasure volume (quarticDensity α) θ) := by
  let Q : ℝ[X] := P.comp (X - C θ)
  have hQ : (fun x : ℝ ↦ P.eval (x - θ)) = fun x ↦ Q.eval x := by
    ext x; simp [Q]
  rw [hQ]
  exact TauCeti.memLp_two_eval_of_forall_integrable_pow
    (integrable_pow_densityMeasure_quartic α θ) Q

/-- Every shifted polynomial weighted by `sqrtDensity (quarticDensity α) θ` lies in
$L^2(\mathrm{volume})$. -/
theorem memLp_eval_sub_mul_sqrtDensity_quartic (α θ : ℝ) (P : ℝ[X]) :
    MemLp (fun x : ℝ ↦ sqrtDensity (quarticDensity α) θ x * P.eval (x - θ)) 2 volume := by
  have hcont : Continuous (fun x : ℝ ↦ sqrtDensity (quarticDensity α) θ x * P.eval (x - θ)) :=
    (continuous_sqrtDensity_quartic α θ).mul (by fun_prop)
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  have hint : Integrable (fun u : ℝ ↦ (P ^ 2).eval u * quarticDensity α 0 u) volume := by
    simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, mul_assoc]
    exact integrable_finsetSum _ fun k _ ↦
      (integrable_pow_quarticDensity_zero α k).const_mul _
  refine (hint.comp_sub_right θ).congr (Eventually.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ quarticDensity α θ x := (quarticDensity_pos α θ x).le
  simp only [Polynomial.eval_pow, sqrtDensity_apply]
  calc
    P.eval (x - θ) ^ 2 * quarticDensity α 0 (x - θ)
      = quarticDensity α θ x * P.eval (x - θ) ^ 2 := by
          simp only [quarticDensity_apply, sub_zero]; ring
    _ = (√(quarticDensity α θ x) * √(quarticDensity α θ x)) * P.eval (x - θ) ^ 2 := by
          rw [Real.mul_self_sqrt hnn]
    _ = (√(quarticDensity α θ x) * P.eval (x - θ)) ^ 2 := by ring

private theorem hasDerivAt_const_sub (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x - s) (-1) t := by
  convert (hasDerivAt_const t x).sub (hasDerivAt_id t) using 1
  · rfl
  · norm_num

/-- Stein integration-by-parts identity for the centered quartic density `quarticDensity α 0`:
$\mathbb{E}_{\alpha, 0}[P(u)(4 u^3 + 3 \alpha u^2)] = \mathbb{E}_{\alpha, 0}[P'(u)]$. -/
theorem integral_eval_mul_cubic_quarticDensity_zero (α : ℝ) (P : ℝ[X]) :
    ∫ u : ℝ, P.eval u * (4 * u ^ 3 + 3 * α * u ^ 2) * quarticDensity α 0 u =
      ∫ u : ℝ, (Polynomial.derivative P).eval u * quarticDensity α 0 u := by
  let g : ℝ → ℝ := fun u ↦ P.eval u * quarticDensity α 0 u
  let g' : ℝ → ℝ := fun u ↦
    (Polynomial.derivative P).eval u * quarticDensity α 0 u -
      P.eval u * (4 * u ^ 3 + 3 * α * u ^ 2) * quarticDensity α 0 u
  have hpoly_int : ∀ Q : ℝ[X], Integrable (fun u : ℝ ↦ Q.eval u * quarticDensity α 0 u) volume := by
    intro Q
    simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, mul_assoc]
    exact integrable_finsetSum _ fun k _ ↦ (integrable_pow_quarticDensity_zero α k).const_mul _
  have hg_int : Integrable g volume := hpoly_int P
  have hprod_int : Integrable
      (fun u : ℝ ↦ P.eval u * (4 * u ^ 3 + 3 * α * u ^ 2) * quarticDensity α 0 u) volume := by
    refine (hpoly_int (P * (4 * X ^ 3 + C (3 * α) * X ^ 2))).congr
      (Eventually.of_forall fun u ↦ ?_)
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_ofNat, mul_assoc]
  have hderivP_int :
      Integrable (fun u : ℝ ↦ (Polynomial.derivative P).eval u * quarticDensity α 0 u) volume :=
    hpoly_int (Polynomial.derivative P)
  have hg'_int : Integrable g' volume := hderivP_int.sub hprod_int
  have hderiv : ∀ u : ℝ, HasDerivAt g (g' u) u := by
    intro u
    have hd1 : HasDerivAt (fun t ↦ P.eval t) ((Polynomial.derivative P).eval u) u :=
      P.hasDerivAt u
    have hexp : HasDerivAt (fun t ↦ -t ^ 4 - α * t ^ 3) (-(4 * u ^ 3 + 3 * α * u ^ 2)) u := by
      have h4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * u ^ 3) u := by
        simpa using hasDerivAt_pow 4 u
      have h3 : HasDerivAt (fun t : ℝ ↦ α * t ^ 3) (3 * α * u ^ 2) u := by
        convert (hasDerivAt_pow 3 u).const_mul α using 1; ring
      convert h4.neg.sub h3 using 1; ring
    have hd2 : HasDerivAt (fun t ↦ quarticDensity α 0 t)
        (-(4 * u ^ 3 + 3 * α * u ^ 2) * quarticDensity α 0 u) u := by
      rw [quarticDensity_def]
      convert (hexp.exp).div_const (quarticPartFun α) using 1
      · ext t; simp
      · simp only [sub_zero]; ring
    convert hd1.mul hd2 using 1
    simp only [g']; ring
  have hzero : ∫ u : ℝ, g' u = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hderiv hg'_int hg_int
  rw [integral_sub hderivP_int hprod_int, sub_eq_zero] at hzero
  exact hzero.symm

private theorem deriv_quarticDensity (α θ x : ℝ) :
    deriv (fun t ↦ quarticDensity α t x) θ =
      (4 * (x - θ) ^ 3 + 3 * α * (x - θ) ^ 2) * quarticDensity α θ x := by
  have hsub := hasDerivAt_const_sub x θ
  have h4 : HasDerivAt (fun t : ℝ ↦ (x - t) ^ 4) (-4 * (x - θ) ^ 3) θ := by
    convert hsub.pow 4 using 1; ring
  have h3 : HasDerivAt (fun t : ℝ ↦ α * (x - t) ^ 3) (-3 * α * (x - θ) ^ 2) θ := by
    convert (hsub.pow 3).const_mul α using 1; ring
  have hexp : HasDerivAt (fun t : ℝ ↦ -(x - t) ^ 4 - α * (x - t) ^ 3)
      (4 * (x - θ) ^ 3 + 3 * α * (x - θ) ^ 2) θ := by
    convert h4.neg.sub h3 using 1; ring
  have hd : HasDerivAt (fun t : ℝ ↦ quarticDensity α t x)
      ((4 * (x - θ) ^ 3 + 3 * α * (x - θ) ^ 2) * quarticDensity α θ x) θ := by
    convert hexp.exp.div_const (quarticPartFun α) using 1
    · rfl
    · simp only [quarticDensity_apply]; ring
  exact hd.deriv

private theorem log_quarticDensity (α t x : ℝ) :
    Real.log (quarticDensity α t x) =
      -(x - t) ^ 4 - α * (x - t) ^ 3 - Real.log (quarticPartFun α) := by
  rw [quarticDensity_apply, Real.log_div (Real.exp_pos _).ne' (quarticPartFun_pos α).ne',
    Real.log_exp]

private theorem deriv_log_quarticDensity_one (α x : ℝ) :
    deriv (fun t ↦ Real.log (quarticDensity α t x)) =
      fun t ↦ 4 * (x - t) ^ 3 + 3 * α * (x - t) ^ 2 := by
  ext t
  have hsub := hasDerivAt_const_sub x t
  have h4 : HasDerivAt (fun s : ℝ ↦ (x - s) ^ 4) (-4 * (x - t) ^ 3) t := by
    convert hsub.pow 4 using 1; ring
  have h3 : HasDerivAt (fun s : ℝ ↦ α * (x - s) ^ 3) (-3 * α * (x - t) ^ 2) t := by
    convert (hsub.pow 3).const_mul α using 1; ring
  have h : HasDerivAt (fun s : ℝ ↦ -(x - s) ^ 4 - α * (x - s) ^ 3 - Real.log (quarticPartFun α))
      (4 * (x - t) ^ 3 + 3 * α * (x - t) ^ 2) t := by
    convert (h4.neg.sub h3).sub_const (Real.log (quarticPartFun α)) using 1; ring
  have heq : (fun s ↦ Real.log (quarticDensity α s x)) =
      fun s ↦ -(x - s) ^ 4 - α * (x - s) ^ 3 - Real.log (quarticPartFun α) := by
    ext s; exact log_quarticDensity α s x
  rw [heq, h.deriv]

private theorem deriv_log_quarticDensity_two (α x : ℝ) :
    deriv^[2] (fun t ↦ Real.log (quarticDensity α t x)) =
      fun t ↦ -12 * (x - t) ^ 2 - 6 * α * (x - t) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, deriv_log_quarticDensity_one]
  ext t
  have hsub := hasDerivAt_const_sub x t
  have h3 : HasDerivAt (fun s : ℝ ↦ 4 * (x - s) ^ 3) (-12 * (x - t) ^ 2) t := by
    convert (hsub.pow 3).const_mul 4 using 1; ring
  have h2 : HasDerivAt (fun s : ℝ ↦ 3 * α * (x - s) ^ 2) (-6 * α * (x - t)) t := by
    convert (hsub.pow 2).const_mul (3 * α) using 1; ring
  have h : HasDerivAt (fun s : ℝ ↦ 4 * (x - s) ^ 3 + 3 * α * (x - s) ^ 2)
      (-12 * (x - t) ^ 2 - 6 * α * (x - t)) t := by
    convert h3.add h2 using 1; ring
  exact h.deriv

private theorem deriv_log_quarticDensity_three (α x : ℝ) :
    deriv^[3] (fun t ↦ Real.log (quarticDensity α t x)) =
      fun t ↦ 24 * (x - t) + 6 * α := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply', deriv_log_quarticDensity_two]
  ext t
  have hsub := hasDerivAt_const_sub x t
  have h2 : HasDerivAt (fun s : ℝ ↦ -12 * (x - s) ^ 2) (24 * (x - t)) t := by
    convert (hsub.pow 2).const_mul (-12) using 1; ring
  have h1 : HasDerivAt (fun s : ℝ ↦ 6 * α * (x - s)) (-6 * α) t := by
    convert hsub.const_mul (6 * α) using 1; ring
  have h : HasDerivAt (fun s : ℝ ↦ -12 * (x - s) ^ 2 - 6 * α * (x - s))
      (24 * (x - t) + 6 * α) t := by
    convert h2.sub h1 using 1; ring
  exact h.deriv

private theorem deriv_log_quarticDensity_four (α x : ℝ) :
    deriv^[4] (fun t ↦ Real.log (quarticDensity α t x)) = fun _ ↦ -24 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply', deriv_log_quarticDensity_three]
  ext t
  have hsub := hasDerivAt_const_sub x t
  have h : HasDerivAt (fun s : ℝ ↦ 24 * (x - s) + 6 * α) (-24) t := by
    convert (hsub.const_mul 24).add_const (6 * α) using 1; ring
  exact h.deriv

private theorem deriv_log_quarticDensity_ge_five (α x : ℝ) :
    ∀ m : ℕ, deriv^[m + 5] (fun t ↦ Real.log (quarticDensity α t x)) = fun _ ↦ 0
  | 0 => by
      rw [show (0 + 5 : ℕ) = 4 + 1 from rfl, Function.iterate_succ_apply',
        deriv_log_quarticDensity_four]
      ext t; exact deriv_const t (-24 : ℝ)
  | m + 1 => by
      have ih := deriv_log_quarticDensity_ge_five α x m
      rw [show m + 1 + 5 = (m + 5) + 1 by omega, Function.iterate_succ_apply', ih]
      ext t; exact deriv_const t (0 : ℝ)

/-- Polynomial factor $P_{\alpha, k} \in \mathbb{R}[X]$ representing the $k$-th pointwise jet of
`quarticDensity α` via $\eta_k(x; \theta) = s_\theta(x) P_{\alpha, k}(x - \theta)$. -/
def quarticJetPoly (α : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | k + 1 =>
      -Polynomial.derivative (quarticJetPoly α k) +
        quarticJetPoly α k * (2 * X ^ 3 + C (3 * α / 2) * X ^ 2)

/-- Base case `quarticJetPoly α 0 = 1`. -/
@[simp] theorem quarticJetPoly_zero (α : ℝ) : quarticJetPoly α 0 = 1 := by
  simp [quarticJetPoly]

/-- Recurrence step for `quarticJetPoly α (k + 1)`. -/
theorem quarticJetPoly_succ (α : ℝ) (k : ℕ) :
    quarticJetPoly α (k + 1) =
      -Polynomial.derivative (quarticJetPoly α k) +
        quarticJetPoly α k * (2 * X ^ 3 + C (3 * α / 2) * X ^ 2) := by
  simp [quarticJetPoly]

private theorem hasDerivAt_sqrtDensity_quartic (α x t : ℝ) :
    HasDerivAt (fun s ↦ √(quarticDensity α s x))
      ((2 * (x - t) ^ 3 + (3 * α / 2) * (x - t) ^ 2) * √(quarticDensity α t x)) t := by
  have hd : HasDerivAt (fun s ↦ quarticDensity α s x)
      ((4 * (x - t) ^ 3 + 3 * α * (x - t) ^ 2) * quarticDensity α t x) t := by
    rw [← deriv_quarticDensity]
    exact ((contDiff_quarticDensity_t α x 1).differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hpos : 0 < quarticDensity α t x := quarticDensity_pos α t x
  have hsq := hd.sqrt hpos.ne'
  convert hsq using 1
  have hsqrt_ne : √(quarticDensity α t x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hsqrt_ne]
  rw [Real.sq_sqrt hpos.le]
  ring

private theorem hasDerivAt_sqrtDensity_mul_quarticJetPoly (α : ℝ) (k : ℕ) (x t : ℝ) :
    HasDerivAt (fun s ↦ √(quarticDensity α s x) * (quarticJetPoly α k).eval (x - s))
      (√(quarticDensity α t x) * (quarticJetPoly α (k + 1)).eval (x - t)) t := by
  have hsub := hasDerivAt_const_sub x t
  have hP : HasDerivAt (fun s ↦ (quarticJetPoly α k).eval (x - s))
      (-((Polynomial.derivative (quarticJetPoly α k)).eval (x - t))) t := by
    convert ((quarticJetPoly α k).hasDerivAt (x - t)).comp t hsub using 1
    · rfl
    · ring
  convert (hasDerivAt_sqrtDensity_quartic α x t).mul hP using 1
  simp only [quarticJetPoly_succ, Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
  ring

/-- Exact polynomial factorization of every $k$-th pointwise jet of `quarticDensity α`:
$\eta_k(x; \theta) = s_\theta(x) P_{\alpha, k}(x - \theta)$. -/
theorem pointwiseJet_quartic_eq_poly (α : ℝ) (k : ℕ) (θ x : ℝ) :
    pointwiseJet (quarticDensity α) k θ x =
      sqrtDensity (quarticDensity α) θ x * (quarticJetPoly α k).eval (x - θ) := by
  rw [pointwiseJet_apply, iteratedDeriv_eq_iterate]
  suffices ∀ m : ℕ, deriv^[m] (fun s ↦ √(quarticDensity α s x)) =
      fun s ↦ √(quarticDensity α s x) * (quarticJetPoly α m).eval (x - s) by
    rw [this k, sqrtDensity_apply]
  intro m
  induction m with
  | zero =>
      ext s; simp [quarticJetPoly]
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      ext t
      exact (hasDerivAt_sqrtDensity_mul_quarticJetPoly α m x t).deriv

private theorem abs_eval_le_sum_abs_coeff_mul_sq_add_two_pow (P : ℝ[X]) {v w : ℝ}
    (hvw : |v| ≤ |w| + 1) :
    |P.eval v| ≤
      (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) * (w ^ 2 + 2) ^ P.natDegree := by
  have hv_le : |v| ≤ w ^ 2 + 2 := by
    nlinarith [sq_abs w, sq_nonneg (|w| - 1 / 2)]
  have hone_le : 1 ≤ w ^ 2 + 2 := by nlinarith [sq_nonneg w]
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [abs_mul, abs_pow]
  have hi_le : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : |v| ^ i ≤ (w ^ 2 + 2) ^ P.natDegree :=
    (pow_le_pow_left₀ (abs_nonneg v) hv_le i).trans (pow_le_pow_right₀ hone_le hi_le)
  exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)

private theorem eventually_hasDerivAt_jetLp_quartic (α : ℝ) (k : ℕ) (θ : ℝ) :
    ∀ᶠ t in 𝓝 θ,
      HasDerivAt (jetLp volume (quarticDensity α) k)
        (jetLp volume (quarticDensity α) (k + 1) t) t := by
  have hmem : ∀ m : ℕ, ∀ t : ℝ, MemLp (pointwiseJet (quarticDensity α) m t) 2 volume := by
    intro m t
    have heq : pointwiseJet (quarticDensity α) m t =
        fun x ↦ sqrtDensity (quarticDensity α) t x * (quarticJetPoly α m).eval (x - t) :=
      funext (pointwiseJet_quartic_eq_poly α m t)
    rw [heq]
    exact memLp_eval_sub_mul_sqrtDensity_quartic α t (quarticJetPoly α m)
  let P : ℝ[X] := quarticJetPoly α (k + 1)
  let CP : ℝ := ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|
  let Cenv : ℝ := Real.exp ((quarticEnvelopeConst |α| + 1) / 2) / √(quarticPartFun α)
  let Q : ℝ[X] := C (Cenv * CP) * (X ^ 2 + 2) ^ P.natDegree
  let B : ℝ → ℝ := fun x ↦ Q.eval (x - θ) * Real.exp (-(x - θ) ^ 2 / 4)
  have hB_mem : MemLp B 2 volume := by
    have hcont : Continuous B := by dsimp only [B]; fun_prop
    rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
    have hgauss :=
      (TauCeti.integrable_eval_mul_gaussianEnvelope 0 (Q ^ 2) (w := 1) one_ne_zero).comp_sub_right θ
    refine hgauss.congr (Eventually.of_forall fun x ↦ ?_)
    have hexp_sq : (Real.exp (-(x - θ) ^ 2 / 4)) ^ 2 = Real.exp (-(x - θ) ^ 2 / 2) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    simp only [B, Polynomial.eval_pow, sub_zero, NNReal.coe_one, mul_one]
    calc
      Q.eval (x - θ) ^ 2 * Real.exp (-(x - θ) ^ 2 / 2)
        = Q.eval (x - θ) ^ 2 * (Real.exp (-(x - θ) ^ 2 / 4)) ^ 2 := by rw [hexp_sq]
      _ = (Q.eval (x - θ) * Real.exp (-(x - θ) ^ 2 / 4)) ^ 2 := by ring
  refine eventually_hasDerivAt_jetLp_of_dominated zero_lt_one
    (fun t _ ↦ hmem k t) (fun t _ ↦ hmem (k + 1) t) hB_mem (Eventually.of_forall fun x u hu ↦ ?_)
  have hd : HasDerivAt (fun s ↦ pointwiseJet (quarticDensity α) k s x)
      (pointwiseJet (quarticDensity α) (k + 1) u x) u := by
    have hfun : (fun s ↦ pointwiseJet (quarticDensity α) k s x) =
        fun s ↦ √(quarticDensity α s x) * (quarticJetPoly α k).eval (x - s) := by
      ext s; rw [pointwiseJet_quartic_eq_poly, sqrtDensity_apply]
    rw [hfun, pointwiseJet_quartic_eq_poly, sqrtDensity_apply]
    exact hasDerivAt_sqrtDensity_mul_quarticJetPoly α k x u
  refine ⟨hd, ?_⟩
  have hu_lt : |u - θ| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hu
  have hvw : |x - u| ≤ |x - θ| + 1 := by
    have htri := abs_sub_le x θ u
    have hsym : |θ - u| = |u - θ| := abs_sub_comm θ u
    linarith
  have hsq_shift : -(x - u) ^ 2 ≤ -(x - θ) ^ 2 / 2 + 1 := by
    have hu_sq : (u - θ) ^ 2 ≤ 1 := by nlinarith [abs_lt.mp hu_lt]
    nlinarith [sq_nonneg ((x - u) - (u - θ))]
  have hexp_le : -(x - u) ^ 4 - α * (x - u) ^ 3 ≤
      -(x - θ) ^ 2 / 2 + (quarticEnvelopeConst |α| + 1) :=
    (neg_quartic_le_neg_sq_add (le_refl |α|) (x - u)).trans (by linarith)
  have hZ_pos : 0 < quarticPartFun α := quarticPartFun_pos α
  have hsqrt_le : sqrtDensity (quarticDensity α) u x ≤ Cenv * Real.exp (-(x - θ) ^ 2 / 4) := by
    have hrhs_pos : 0 < Cenv * Real.exp (-(x - θ) ^ 2 / 4) :=
      mul_pos (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hZ_pos)) (Real.exp_pos _)
    have hlhs_nn : 0 ≤ sqrtDensity (quarticDensity α) u x := (sqrtDensity_quartic_pos α u x).le
    have hsq_le : sqrtDensity (quarticDensity α) u x ^ 2 ≤
        (Cenv * Real.exp (-(x - θ) ^ 2 / 4)) ^ 2 := by
      rw [sqrtDensity_apply, Real.sq_sqrt (quarticDensity_pos α u x).le, quarticDensity_apply]
      have hrhs_sq : (Cenv * Real.exp (-(x - θ) ^ 2 / 4)) ^ 2 =
          Real.exp (-(x - θ) ^ 2 / 2 + (quarticEnvelopeConst |α| + 1)) / quarticPartFun α := by
        dsimp only [Cenv]
        rw [mul_pow, div_pow, Real.sq_sqrt hZ_pos.le, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
          div_mul_eq_mul_div, ← Real.exp_add]
        congr 2; ring
      rw [hrhs_sq]
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) hZ_pos.le
    nlinarith
  have hpoly_le := abs_eval_le_sum_abs_coeff_mul_sq_add_two_pow P hvw
  rw [pointwiseJet_quartic_eq_poly, Real.norm_eq_abs, abs_mul,
    abs_of_pos (sqrtDensity_quartic_pos α u x)]
  have hmul := mul_le_mul hsqrt_le hpoly_le (abs_nonneg _)
    (mul_pos (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hZ_pos)) (Real.exp_pos _)).le
  refine hmul.trans_eq ?_
  simp only [B, Q, P, CP, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
  ring

/-- Every asymmetric or symmetric quartic location model `quarticDensity α` satisfies
`IsRegularStatisticalModel` at every differentiation order `N : ℕ` and every parameter `θ : ℝ`. -/
theorem isRegularStatisticalModel_quartic (α : ℝ) (N : ℕ) (θ : ℝ) :
    IsRegularStatisticalModel volume (quarticDensity α) N θ where
  ae_pos := Eventually.of_forall (quarticDensity_pos α θ)
  aemeasurable_density := (continuous_quarticDensity_x α θ).aemeasurable
  integral_density := integral_quarticDensity α θ
  contDiffAt_density := Eventually.of_forall fun x ↦
    (contDiff_quarticDensity_t α x N).contDiffAt
  memLp_jet k _ := by
    rw [funext (pointwiseJet_quartic_eq_poly α k θ)]
    exact memLp_eval_sub_mul_sqrtDensity_quartic α θ (quarticJetPoly α k)
  hasDerivAt_jetLp k _ := eventually_hasDerivAt_jetLp_quartic α k θ
  memLp_rawScore k hk1 _ := by
    have hpoly : ∃ P : ℝ[X], ∀ x : ℝ, rawScore (quarticDensity α) k θ x = P.eval (x - θ) := by
      match k, hk1 with
      | 1, _ =>
          refine ⟨4 * X ^ 3 + C (3 * α) * X ^ 2, fun x ↦ ?_⟩
          rw [rawScore_apply, iteratedDeriv_eq_iterate, Function.iterate_one,
            deriv_log_quarticDensity_one]; simp
      | 2, _ =>
          refine ⟨C (-12) * X ^ 2 - C (6 * α) * X, fun x ↦ ?_⟩
          rw [rawScore_apply, iteratedDeriv_eq_iterate, deriv_log_quarticDensity_two]
          simp [sub_eq_add_neg]
      | 3, _ =>
          refine ⟨24 * X + C (6 * α), fun x ↦ ?_⟩
          rw [rawScore_apply, iteratedDeriv_eq_iterate, deriv_log_quarticDensity_three]; simp
      | 4, _ =>
          refine ⟨C (-24), fun x ↦ ?_⟩
          rw [rawScore_apply, iteratedDeriv_eq_iterate, deriv_log_quarticDensity_four]; simp
      | m + 5, _ =>
          refine ⟨0, fun x ↦ ?_⟩
          rw [rawScore_apply, iteratedDeriv_eq_iterate, deriv_log_quarticDensity_ge_five α x m]
          simp
    obtain ⟨P, hP⟩ := hpoly
    rw [funext hP]
    exact memLp_eval_sub_densityMeasure_quartic α θ P
  integral_deriv_density_eq_zero _ := by
    have heq : (fun x : ℝ ↦ deriv (fun t ↦ quarticDensity α t x) θ) =
        fun x ↦ (1 : ℝ[X]).eval (x - θ) *
          (4 * (x - θ) ^ 3 + 3 * α * (x - θ) ^ 2) * quarticDensity α 0 (x - θ) := by
      ext x; rw [deriv_quarticDensity]; simp [quarticDensity_apply]
    rw [heq, integral_sub_right_eq_self (μ := volume)
      (fun u ↦ (1 : ℝ[X]).eval u * (4 * u ^ 3 + 3 * α * u ^ 2) * quarticDensity α 0 u) θ,
      integral_eval_mul_cubic_quarticDensity_zero]
    simp

/-- Global unbiasedness of `quarticLocationEst α` across all location parameters `t : ℝ`:
$\int_{\mathbb{R}} T_\alpha(x) f_\alpha(x; t)\,dx = t$. -/
theorem integral_quarticLocationEst (α t : ℝ) :
    ∫ x : ℝ, quarticLocationEst α x * quarticDensity α t x = t := by
  have hshift : (∫ x : ℝ, quarticLocationEst α x * quarticDensity α t x) =
      ∫ u : ℝ, ((u + t - quarticMeanOffset α) * quarticDensity α 0 u) := by
    have := integral_sub_right_eq_self (μ := volume)
      (fun u ↦ (u + t - quarticMeanOffset α) * quarticDensity α 0 u) t
    refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans this
    simp only [quarticLocationEst_apply, quarticDensity_apply, sub_zero]
    ring_nf
  rw [hshift]
  have hsplit : (fun u : ℝ ↦ (u + t - quarticMeanOffset α) * quarticDensity α 0 u) =
      fun u ↦ u * quarticDensity α 0 u +
        (t - quarticMeanOffset α) * quarticDensity α 0 u := by
    ext u; ring
  have hu_int : Integrable (fun u : ℝ ↦ u * quarticDensity α 0 u) volume := by
    simpa using integrable_pow_quarticDensity_zero α 1
  have hc_int : Integrable (fun u : ℝ ↦ quarticDensity α 0 u) volume := by
    simpa using integrable_pow_quarticDensity_zero α 0
  rw [hsplit, integral_add hu_int (hc_int.const_mul _), integral_const_mul,
    integral_quarticDensity α 0, mul_one]
  have hmean : ∫ u : ℝ, u * quarticDensity α 0 u = quarticMeanOffset α := by
    simp only [quarticDensity_apply, sub_zero, ← mul_div_assoc, integral_div,
      quarticMeanOffset_def]
  linarith

/-- For every asymmetry parameter `α : ℝ` and location parameter `θ : ℝ`, the bias-corrected
location estimator `quarticLocationEst α` satisfies `IsUnbiasedRegularEstimator`. -/
theorem isUnbiasedRegularEstimator_quartic (α θ : ℝ) :
    IsUnbiasedRegularEstimator volume (quarticDensity α) θ (quarticLocationEst α) where
  memLp_two := by
    let P : ℝ[X] := X + C (θ - quarticMeanOffset α)
    have heq : quarticLocationEst α = fun x ↦ P.eval (x - θ) := by
      ext x; simp [P, quarticLocationEst_apply]
    rw [heq]
    exact memLp_eval_sub_densityMeasure_quartic α θ P
  eventually_unbiased := Eventually.of_forall (integral_quarticLocationEst α)
  hasDerivAt_integral := by
    have hstein : ∫ x : ℝ, quarticLocationEst α x * deriv (fun t ↦ quarticDensity α t x) θ = 1 := by
      let P : ℝ[X] := X + C (θ - quarticMeanOffset α)
      have heq : (fun x : ℝ ↦ quarticLocationEst α x * deriv (fun t ↦ quarticDensity α t x) θ) =
          fun x ↦ P.eval (x - θ) * (4 * (x - θ) ^ 3 + 3 * α * (x - θ) ^ 2) *
            quarticDensity α 0 (x - θ) := by
        ext x
        rw [deriv_quarticDensity]
        simp only [P, quarticLocationEst_apply, quarticDensity_apply, sub_zero,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        ring
      rw [heq, integral_sub_right_eq_self (μ := volume)
        (fun u ↦ P.eval u * (4 * u ^ 3 + 3 * α * u ^ 2) * quarticDensity α 0 u) θ,
        integral_eval_mul_cubic_quarticDensity_zero]
      have hdP : Polynomial.derivative P = 1 := by simp [P]
      rw [hdP]
      simpa using integral_quarticDensity α 0
    have hfun : (fun t : ℝ ↦ ∫ x : ℝ, quarticLocationEst α x * quarticDensity α t x) = id :=
      funext (integral_quarticLocationEst α)
    rw [hfun, hstein]
    exact hasDerivAt_id θ

/-- Centered estimation error $Z_0(x) = (x - \theta) - \mu_\alpha$ for `quarticLocationEst α`. -/
theorem centeredError_quartic (α θ x : ℝ) :
    centeredError (quarticLocationEst α) θ x = (x - θ) - quarticMeanOffset α := by
  rw [centeredError_apply, quarticLocationEst_apply]; ring

/-- First raw score $Y_1(x; \theta) = 4 (x - \theta)^3 + 3 \alpha (x - \theta)^2$ of
`quarticDensity α`. -/
theorem rawScore_quartic_one (α θ x : ℝ) :
    rawScore (quarticDensity α) 1 θ x = 4 * (x - θ) ^ 3 + 3 * α * (x - θ) ^ 2 := by
  rw [rawScore_apply, iteratedDeriv_eq_iterate, Function.iterate_one,
    deriv_log_quarticDensity_one]

/-- Second raw score $Y_2(x; \theta) = -12 (x - \theta)^2 - 6 \alpha (x - \theta)$ of
`quarticDensity α`. -/
theorem rawScore_quartic_two (α θ x : ℝ) :
    rawScore (quarticDensity α) 2 θ x = -12 * (x - θ) ^ 2 - 6 * α * (x - θ) := by
  rw [rawScore_apply, iteratedDeriv_eq_iterate, deriv_log_quarticDensity_two]

/-- Third raw score $Y_3(x; \theta) = 24 (x - \theta) + 6 \alpha$ of `quarticDensity α`. -/
theorem rawScore_quartic_three (α θ x : ℝ) :
    rawScore (quarticDensity α) 3 θ x = 24 * (x - θ) + 6 * α := by
  rw [rawScore_apply, iteratedDeriv_eq_iterate, deriv_log_quarticDensity_three]

/-- If `sqrtDensity (quarticDensity α) θ x * P.eval (x - θ) = 0` holds `volume`-almost everywhere
on `ℝ`, then the polynomial `P` is identically zero. -/
theorem polynomial_eq_zero_of_ae_mul_sqrtDensity {α θ : ℝ} {P : ℝ[X]}
    (hae : ∀ᵐ x ∂volume, sqrtDensity (quarticDensity α) θ x * P.eval (x - θ) = 0) :
    P = 0 := by
  have hae_eval : (fun x : ℝ ↦ P.eval (x - θ)) =ᵐ[volume] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [hae] with x hx
    exact (mul_eq_zero.mp hx).resolve_left (sqrtDensity_quartic_pos α θ x).ne'
  have hcont : Continuous (fun x : ℝ ↦ P.eval (x - θ)) := by fun_prop
  have hall : (fun x : ℝ ↦ P.eval (x - θ)) = fun _ ↦ 0 :=
    (hcont.ae_eq_iff_eq volume continuous_const).mp hae_eval
  exact Polynomial.funext fun u ↦ by
    have h := congrFun hall (u + θ)
    simpa using h

end QuarticFamily

end Papers.arxiv_2509_17886

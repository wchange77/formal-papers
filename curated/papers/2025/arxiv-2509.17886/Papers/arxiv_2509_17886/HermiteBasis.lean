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

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import TauCeti.Probability.Distributions.Gaussian.Hermite.Basis

/-!
# Probabilists' Hermite Polynomials and Five-Mode Hermite--Gaussian $L^2(\mathbb{R})$ Calculus

Probabilists' Hermite polynomial evaluations $H_0, \dots, H_4$, low-order Hermite product
expansions, the standard Gaussian square-root envelope $s_0(x) = (2\pi)^{-1/4} e^{-x^2/4}$,
orthogonality against the standard Gaussian density, and the five-mode Hermite--Gaussian coordinate
combination API in $L^2(\mathrm{volume})$, supporting Section 5, Example 2 of Sunder Ram
Krishnan, *Improving Cramér--Rao Bound And Its
Variants: An Extrinsic Geometry Perspective* (`CRB.tex`,
`arXiv:2509.17886`).

## Main declarations

- `Papers.arxiv_2509_17886.hermiteProbPoly`,
  `Papers.arxiv_2509_17886.hermiteProbPoly_zero`,
  `Papers.arxiv_2509_17886.hermiteProbPoly_one`,
  `Papers.arxiv_2509_17886.hermiteProbPoly_two`,
  `Papers.arxiv_2509_17886.hermiteProbPoly_three`,
  `Papers.arxiv_2509_17886.hermiteProbPoly_four`,
  `Papers.arxiv_2509_17886.hermiteProbPoly_one_add_two_sq`,
  `Papers.arxiv_2509_17886.integral_hermiteProbPoly_mul_gaussianPDFReal`.
- `Papers.arxiv_2509_17886.stdGaussianSqrt`,
  `Papers.arxiv_2509_17886.stdGaussianSqrt_sq`,
  `Papers.arxiv_2509_17886.stdGaussianSqrt_eq`,
  `Papers.arxiv_2509_17886.memLp_hermiteProbPoly_mul_stdGaussianSqrt`,
  `Papers.arxiv_2509_17886.integral_hermiteProbPoly_mul_stdGaussianSqrt_mul`.
- `Papers.arxiv_2509_17886.hermiteComb5`,
  `Papers.arxiv_2509_17886.memLp_hermiteComb5`,
  `Papers.arxiv_2509_17886.integral_hermiteComb5_mul`,
  `Papers.arxiv_2509_17886.inner_of_ae_eq_hermiteComb5`,
  `Papers.arxiv_2509_17886.norm_sq_of_ae_eq_hermiteComb5`,
  `Papers.arxiv_2509_17886.eq_zero_of_ae_eq_hermiteComb5`,
  `Papers.arxiv_2509_17886.linearIndependent_hermiteBasis5`.

## Source correspondence

Source file: `CRB.tex` (`arXiv:2509.17886`):
- Section 5, `\label{ex:scalar-C1C2-gain}` (`CRB.tex:1076–1078`, `CRB.tex:1115–1126`,
  `CRB.tex:1219–1230`): probabilists' Hermite polynomials $H_n$, Gaussian square-root envelope
  $s_0(x) = (2\pi)^{-1/4} e^{-x^2/4}$, Hermite product expansion of $(H_1 + H_2)^2$, and factorial
  orthogonality $\langle H_m s_0, H_n s_0 \rangle = n!\,\delta_{mn}$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17886

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace Matrix Topology ENNReal NNReal

/-! ### 1. Probabilists' Hermite polynomials and low-order product identities -/

/-- Real evaluation $H_n(x)$ of the $n$-th probabilists' Hermite polynomial
`Polynomial.hermite n`. -/
def hermiteProbPoly (n : ℕ) (x : ℝ) : ℝ := Polynomial.aeval x (Polynomial.hermite n)

theorem hermiteProbPoly_def (n : ℕ) :
    hermiteProbPoly n = fun x ↦ Polynomial.aeval x (Polynomial.hermite n) := by rfl

theorem hermiteProbPoly_apply (n : ℕ) (x : ℝ) :
    hermiteProbPoly n x = Polynomial.aeval x (Polynomial.hermite n) := by rfl

/-- Zeroth probabilists' Hermite polynomial: $H_0(x) = 1$. -/
@[simp, grind =] theorem hermiteProbPoly_zero (x : ℝ) : hermiteProbPoly 0 x = 1 := by
  simp [hermiteProbPoly_apply]

/-- First probabilists' Hermite polynomial: $H_1(x) = x$. -/
@[simp, grind =] theorem hermiteProbPoly_one (x : ℝ) : hermiteProbPoly 1 x = x := by
  simp [hermiteProbPoly_apply]

/-- Second probabilists' Hermite polynomial: $H_2(x) = x^2 - 1$. -/
@[simp, grind =] theorem hermiteProbPoly_two (x : ℝ) : hermiteProbPoly 2 x = x ^ 2 - 1 := by
  have h : hermiteProbPoly 2 x = x * x - 1 := by simp [hermiteProbPoly_apply]
  rw [h]; ring

/-- Third probabilists' Hermite polynomial: $H_3(x) = x^3 - 3x$. -/
@[simp, grind =] theorem hermiteProbPoly_three (x : ℝ) :
    hermiteProbPoly 3 x = x ^ 3 - 3 * x := by
  have h : hermiteProbPoly 3 x = x * (x * x - 1) - (x + x) := by simp [hermiteProbPoly_apply]
  rw [h]; ring

/-- Fourth probabilists' Hermite polynomial: $H_4(x) = x^4 - 6x^2 + 3$. -/
@[simp, grind =] theorem hermiteProbPoly_four (x : ℝ) :
    hermiteProbPoly 4 x = x ^ 4 - 6 * x ^ 2 + 3 := by
  have h : hermiteProbPoly 4 x =
      x * (x * (x * x - 1) - (x + x)) - (x * x - 1 + x * (x + x) - (1 + 1)) := by
    simp [hermiteProbPoly_apply]
  rw [h]; ring

/-- Hermite product expansion $H_1(x)^2 = H_2(x) + H_0(x)$. -/
theorem hermiteProbPoly_one_sq (x : ℝ) :
    hermiteProbPoly 1 x ^ 2 = hermiteProbPoly 2 x + hermiteProbPoly 0 x := by
  simp only [hermiteProbPoly_zero, hermiteProbPoly_one, hermiteProbPoly_two]; ring

/-- Hermite product expansion $H_1(x) H_2(x) = H_3(x) + 2 H_1(x)$. -/
theorem hermiteProbPoly_one_mul_two (x : ℝ) :
    hermiteProbPoly 1 x * hermiteProbPoly 2 x =
      hermiteProbPoly 3 x + 2 * hermiteProbPoly 1 x := by
  simp only [hermiteProbPoly_one, hermiteProbPoly_two, hermiteProbPoly_three]; ring

/-- Hermite product expansion $H_2(x)^2 = H_4(x) + 4 H_2(x) + 2 H_0(x)$. -/
theorem hermiteProbPoly_two_sq (x : ℝ) :
    hermiteProbPoly 2 x ^ 2 =
      hermiteProbPoly 4 x + 4 * hermiteProbPoly 2 x + 2 * hermiteProbPoly 0 x := by
  simp only [hermiteProbPoly_zero, hermiteProbPoly_two, hermiteProbPoly_four]; ring

/-- Hermite expansion $(H_1(x) + H_2(x))^2 = H_4(x) + 2 H_3(x) + 5 H_2(x) + 4 H_1(x) +
3 H_0(x)$. -/
theorem hermiteProbPoly_one_add_two_sq (x : ℝ) :
    (hermiteProbPoly 1 x + hermiteProbPoly 2 x) ^ 2 =
      hermiteProbPoly 4 x + 2 * hermiteProbPoly 3 x + 5 * hermiteProbPoly 2 x +
        4 * hermiteProbPoly 1 x + 3 * hermiteProbPoly 0 x := by
  rw [add_sq, hermiteProbPoly_one_sq, mul_assoc, hermiteProbPoly_one_mul_two,
    hermiteProbPoly_two_sq]
  ring

/-- Continuity of the $n$-th probabilists' Hermite polynomial `hermiteProbPoly n`. -/
@[fun_prop]
theorem continuous_hermiteProbPoly (n : ℕ) : Continuous (hermiteProbPoly n) := by
  have heq : hermiteProbPoly n = fun x ↦ (TauCeti.hermiteℝ n).eval x := by
    ext x; rw [hermiteProbPoly_apply]; exact (TauCeti.eval_hermiteℝ n x).symm
  rw [heq]; exact (TauCeti.hermiteℝ n).continuous

/-- Measurability of the $n$-th probabilists' Hermite polynomial `hermiteProbPoly n`. -/
@[fun_prop]
theorem measurable_hermiteProbPoly (n : ℕ) : Measurable (hermiteProbPoly n) :=
  (continuous_hermiteProbPoly n).measurable

/-- Orthogonality of probabilists' Hermite polynomials against the standard Gaussian density:
$\int_{\mathbb{R}} H_m(x) H_n(x) \varphi(x)\,dx = n!\,\delta_{mn}$. -/
theorem integral_hermiteProbPoly_mul_gaussianPDFReal (m n : ℕ) :
    (∫ x : ℝ, hermiteProbPoly m x * hermiteProbPoly n x * gaussianPDFReal 0 1 x) =
      if m = n then (n.factorial : ℝ) else 0 :=
  TauCeti.integral_hermite_mul_hermite_mul_gaussianPDFReal m n

/-! ### 2. Standard Gaussian square-root envelope -/

/-- The standard Gaussian square-root envelope $s_0(x) = \sqrt{\varphi(x)}$, where $\varphi$ is
`ProbabilityTheory.gaussianPDFReal 0 1`. -/
def stdGaussianSqrt (x : ℝ) : ℝ := √(gaussianPDFReal 0 1 x)

theorem stdGaussianSqrt_def : stdGaussianSqrt = fun x ↦ √(gaussianPDFReal 0 1 x) := by rfl

theorem stdGaussianSqrt_apply (x : ℝ) : stdGaussianSqrt x = √(gaussianPDFReal 0 1 x) := by rfl

/-- Strict positivity of the standard Gaussian square-root envelope $s_0(x) > 0$. -/
theorem stdGaussianSqrt_pos (x : ℝ) : 0 < stdGaussianSqrt x := by
  rw [stdGaussianSqrt_apply]
  exact Real.sqrt_pos.mpr (gaussianPDFReal_pos 0 1 x one_ne_zero)

/-- Nonnegativity of the standard Gaussian square-root envelope $s_0(x) \ge 0$. -/
theorem stdGaussianSqrt_nonneg (x : ℝ) : 0 ≤ stdGaussianSqrt x :=
  (stdGaussianSqrt_pos x).le

/-- Nonvanishing of the standard Gaussian square-root envelope $s_0(x) \ne 0$. -/
theorem stdGaussianSqrt_ne_zero (x : ℝ) : stdGaussianSqrt x ≠ 0 :=
  (stdGaussianSqrt_pos x).ne'

/-- Squaring `stdGaussianSqrt` recovers the standard Gaussian density: $s_0(x)^2 = \varphi(x)$. -/
@[simp, grind =] theorem stdGaussianSqrt_sq (x : ℝ) :
    stdGaussianSqrt x ^ 2 = gaussianPDFReal 0 1 x := by
  rw [stdGaussianSqrt_apply]
  exact Real.sq_sqrt (gaussianPDFReal_nonneg 0 1 x)

/-- Pointwise self-product $s_0(x) s_0(x) = \varphi(x)$. -/
@[simp, grind =] theorem stdGaussianSqrt_mul_self (x : ℝ) :
    stdGaussianSqrt x * stdGaussianSqrt x = gaussianPDFReal 0 1 x := by
  rw [stdGaussianSqrt_apply]
  exact Real.mul_self_sqrt (gaussianPDFReal_nonneg 0 1 x)

/-- Explicit Gaussian exponential form $s_0(x) = (2\pi)^{-1/4} e^{-x^2/4}$. -/
theorem stdGaussianSqrt_eq (x : ℝ) :
    stdGaussianSqrt x = (2 * Real.pi) ^ (-(1 : ℝ) / 4) * Real.exp (-x ^ 2 / 4) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [stdGaussianSqrt_apply, TauCeti.Probability.gaussianPDFReal_zero_one,
    Real.sqrt_mul (by positivity), Real.sqrt_inv]
  congr 1
  · rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h2pi.le, ← Real.rpow_neg h2pi.le]
    congr 1
    norm_num
  · have hhalf : Real.exp (-x ^ 2 / 4) * Real.exp (-x ^ 2 / 4) = Real.exp (-(x ^ 2 / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← hhalf]
    exact Real.sqrt_mul_self (Real.exp_pos _).le

/-- Continuity of the standard Gaussian square-root envelope `stdGaussianSqrt`. -/
@[fun_prop]
theorem continuous_stdGaussianSqrt : Continuous stdGaussianSqrt := by
  have heq : stdGaussianSqrt =
      fun x ↦ (2 * Real.pi) ^ (-(1 : ℝ) / 4) * Real.exp (-x ^ 2 / 4) :=
    funext stdGaussianSqrt_eq
  rw [heq]
  fun_prop

/-- Measurability of the standard Gaussian square-root envelope `stdGaussianSqrt`. -/
@[fun_prop]
theorem measurable_stdGaussianSqrt : Measurable stdGaussianSqrt :=
  continuous_stdGaussianSqrt.measurable

/-- Every Hermite--Gaussian basis function $x \mapsto H_n(x) s_0(x)$ lies in
$L^2(\mathrm{volume})$. -/
theorem memLp_hermiteProbPoly_mul_stdGaussianSqrt (n : ℕ) :
    MemLp (fun x ↦ hermiteProbPoly n x * stdGaussianSqrt x) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun x ↦ hermiteProbPoly n x * stdGaussianSqrt x) volume :=
    ((measurable_hermiteProbPoly n).mul measurable_stdGaussianSqrt).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  have hsq : (fun x ↦ (hermiteProbPoly n x * stdGaussianSqrt x) ^ 2) =
      fun x ↦ hermiteProbPoly n x * hermiteProbPoly n x * gaussianPDFReal 0 1 x := by
    ext x
    rw [mul_pow, stdGaussianSqrt_sq, sq]
  rw [hsq]
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_hermiteProbPoly_mul_gaussianPDFReal]
  simp only [↓reduceIte]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

/-- Every product $H_m(x) H_n(x) \varphi(x)$ is integrable with respect to Lebesgue measure. -/
theorem integrable_hermiteProbPoly_mul_gaussianPDFReal (m n : ℕ) :
    Integrable (fun x : ℝ ↦ hermiteProbPoly m x * hermiteProbPoly n x * gaussianPDFReal 0 1 x)
      volume := by
  refine ((memLp_hermiteProbPoly_mul_stdGaussianSqrt m).integrable_mul
    (memLp_hermiteProbPoly_mul_stdGaussianSqrt n)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  calc
    (hermiteProbPoly m x * stdGaussianSqrt x) * (hermiteProbPoly n x * stdGaussianSqrt x)
      = hermiteProbPoly m x * hermiteProbPoly n x * (stdGaussianSqrt x * stdGaussianSqrt x) := by
          ring
    _ = hermiteProbPoly m x * hermiteProbPoly n x * gaussianPDFReal 0 1 x := by
          rw [stdGaussianSqrt_mul_self]

/-- Factorial orthogonality of the Hermite--Gaussian basis functions $H_m s_0$ and $H_n s_0$:
$\int_{\mathbb{R}} (H_m(x) s_0(x)) (H_n(x) s_0(x))\,dx = n!\,\delta_{mn}$. -/
theorem integral_hermiteProbPoly_mul_stdGaussianSqrt_mul (m n : ℕ) :
    (∫ x : ℝ, (hermiteProbPoly m x * stdGaussianSqrt x) *
        (hermiteProbPoly n x * stdGaussianSqrt x)) =
      if m = n then (n.factorial : ℝ) else 0 := by
  have heq : (fun x : ℝ ↦ (hermiteProbPoly m x * stdGaussianSqrt x) *
        (hermiteProbPoly n x * stdGaussianSqrt x)) =
      fun x : ℝ ↦ hermiteProbPoly m x * hermiteProbPoly n x * gaussianPDFReal 0 1 x := by
    ext x
    calc
      (hermiteProbPoly m x * stdGaussianSqrt x) * (hermiteProbPoly n x * stdGaussianSqrt x)
        = hermiteProbPoly m x * hermiteProbPoly n x *
            (stdGaussianSqrt x * stdGaussianSqrt x) := by ring
      _ = hermiteProbPoly m x * hermiteProbPoly n x * gaussianPDFReal 0 1 x := by
            rw [stdGaussianSqrt_mul_self]
  rw [heq, integral_hermiteProbPoly_mul_gaussianPDFReal]

/-! ### 3. Five-mode Hermite--Gaussian coordinate combinations in $L^2(\mathrm{volume})$ -/

/-- Five-mode Hermite--Gaussian linear combination
$\sum_{i=0}^4 v_i H_i(x) s_0(x)$ on $\mathbb{R}$. -/
def hermiteComb5 (v : Fin 5 → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin 5, v i * hermiteProbPoly i.val x * stdGaussianSqrt x

theorem hermiteComb5_def (v : Fin 5 → ℝ) :
    hermiteComb5 v = fun x ↦ ∑ i : Fin 5, v i * hermiteProbPoly i.val x * stdGaussianSqrt x := by
  rfl

/-- Explicit five-term expansion of `hermiteComb5 v x` across Hermite modes $0, \dots, 4$. -/
theorem hermiteComb5_apply (v : Fin 5 → ℝ) (x : ℝ) :
    hermiteComb5 v x =
      v 0 * hermiteProbPoly 0 x * stdGaussianSqrt x +
      v 1 * hermiteProbPoly 1 x * stdGaussianSqrt x +
      v 2 * hermiteProbPoly 2 x * stdGaussianSqrt x +
      v 3 * hermiteProbPoly 3 x * stdGaussianSqrt x +
      v 4 * hermiteProbPoly 4 x * stdGaussianSqrt x := by
  simp only [hermiteComb5, Fin.sum_univ_five]
  rfl

@[simp] theorem hermiteComb5_zero (x : ℝ) : hermiteComb5 0 x = 0 := by
  simp [hermiteComb5_apply]

theorem hermiteComb5_add (v w : Fin 5 → ℝ) (x : ℝ) :
    hermiteComb5 (v + w) x = hermiteComb5 v x + hermiteComb5 w x := by
  simp only [hermiteComb5_apply, Pi.add_apply]; ring

theorem hermiteComb5_sub (v w : Fin 5 → ℝ) (x : ℝ) :
    hermiteComb5 (v - w) x = hermiteComb5 v x - hermiteComb5 w x := by
  simp only [hermiteComb5_apply, Pi.sub_apply]; ring

theorem hermiteComb5_smul (a : ℝ) (v : Fin 5 → ℝ) (x : ℝ) :
    hermiteComb5 (a • v) x = a * hermiteComb5 v x := by
  simp only [hermiteComb5_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Continuity of `hermiteComb5 v` for every coordinate vector `v : Fin 5 → ℝ`. -/
@[fun_prop]
theorem continuous_hermiteComb5 (v : Fin 5 → ℝ) : Continuous (hermiteComb5 v) := by
  rw [hermiteComb5_def]
  fun_prop

/-- Every five-mode Hermite--Gaussian combination `hermiteComb5 v` lies in
$L^2(\mathrm{volume})$. -/
theorem memLp_hermiteComb5 (v : Fin 5 → ℝ) : MemLp (hermiteComb5 v) 2 volume := by
  have ht (k : Fin 5) :
      MemLp (fun x ↦ v k * hermiteProbPoly k.val x * stdGaussianSqrt x) 2 volume :=
    ((memLp_hermiteProbPoly_mul_stdGaussianSqrt k.val).const_mul (v k)).ae_eq
      (Filter.Eventually.of_forall fun x ↦ by ring)
  refine ((((ht 0).add (ht 1)).add (ht 2)).add (ht 3) |>.add (ht 4)).ae_eq ?_
  exact Filter.Eventually.of_forall fun x ↦ (hermiteComb5_apply v x).symm

private theorem integral_sum_fin5 {f : Fin 5 → ℝ → ℝ}
    (hf : ∀ i : Fin 5, Integrable (f i) volume) :
    ∫ x, (∑ i : Fin 5, f i x) = ∑ i : Fin 5, ∫ x, f i x := by
  simp only [Fin.sum_univ_five]
  have h01 : Integrable (fun x ↦ f 0 x + f 1 x) volume := (hf 0).add (hf 1)
  have h012 : Integrable (fun x ↦ f 0 x + f 1 x + f 2 x) volume := h01.add (hf 2)
  have h0123 : Integrable (fun x ↦ f 0 x + f 1 x + f 2 x + f 3 x) volume := h012.add (hf 3)
  rw [integral_add h0123 (hf 4), integral_add h012 (hf 3), integral_add h01 (hf 2),
    integral_add (hf 0) (hf 1)]

private theorem integrable_sum_fin5 {f : Fin 5 → ℝ → ℝ}
    (hf : ∀ i : Fin 5, Integrable (f i) volume) :
    Integrable (fun x ↦ ∑ i : Fin 5, f i x) volume := by
  have heq : (fun x ↦ ∑ i : Fin 5, f i x) =
      fun x ↦ f 0 x + f 1 x + f 2 x + f 3 x + f 4 x := by
    ext x; simp only [Fin.sum_univ_five]
  rw [heq]
  exact ((((hf 0).add (hf 1)).add (hf 2)).add (hf 3)).add (hf 4)

/-- Factorial-weighted inner product integral of two five-mode Hermite--Gaussian combinations:
$\int_{\mathbb{R}} \mathrm{hermiteComb5}(v)(x)\,\mathrm{hermiteComb5}(w)(x)\,dx =
\sum_{i=0}^4 i!\,v_i w_i$. -/
theorem integral_hermiteComb5_mul (v w : Fin 5 → ℝ) :
    ∫ x, hermiteComb5 v x * hermiteComb5 w x =
      ∑ i : Fin 5, v i * w i * (i.val.factorial : ℝ) := by
  have hexpand : (fun x ↦ hermiteComb5 v x * hermiteComb5 w x) =
      fun x ↦ ∑ i : Fin 5, ∑ j : Fin 5,
        (v i * w j) * (hermiteProbPoly i.val x * hermiteProbPoly j.val x *
          gaussianPDFReal 0 1 x) := by
    ext x
    simp only [hermiteComb5_def]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      (v i * hermiteProbPoly i.val x * stdGaussianSqrt x) *
          (w j * hermiteProbPoly j.val x * stdGaussianSqrt x)
        = (v i * w j) * (hermiteProbPoly i.val x * hermiteProbPoly j.val x *
            (stdGaussianSqrt x * stdGaussianSqrt x)) := by ring
      _ = (v i * w j) * (hermiteProbPoly i.val x * hermiteProbPoly j.val x *
            gaussianPDFReal 0 1 x) := by rw [stdGaussianSqrt_mul_self]
  rw [hexpand, integral_sum_fin5 fun i ↦ integrable_sum_fin5 fun j ↦
    (integrable_hermiteProbPoly_mul_gaussianPDFReal i.val j.val).const_mul (v i * w j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_sum_fin5 fun j ↦
    (integrable_hermiteProbPoly_mul_gaussianPDFReal i.val j.val).const_mul (v i * w j)]
  have hterm : ∀ j : Fin 5,
      ∫ x, (v i * w j) *
        (hermiteProbPoly i.val x * hermiteProbPoly j.val x * gaussianPDFReal 0 1 x) =
        if j = i then v i * w j * (j.val.factorial : ℝ) else 0 := by
    intro j
    rw [integral_const_mul, integral_hermiteProbPoly_mul_gaussianPDFReal]
    by_cases hij : j = i
    · subst hij; simp
    · have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h.symm)
      simp [hij, hval]
  simp_rw [hterm]
  simp

/-- Explicit $L^2(\mathrm{volume})$ inner product of two vectors represented almost everywhere by
five-mode Hermite--Gaussian combinations, with weights $(0!, 1!, 2!, 3!, 4!) = (1, 1, 2, 6, 24)$. -/
theorem inner_of_ae_eq_hermiteComb5 {f g : Lp ℝ 2 volume} {v w : Fin 5 → ℝ}
    (hf : (f : ℝ → ℝ) =ᵐ[volume] hermiteComb5 v)
    (hg : (g : ℝ → ℝ) =ᵐ[volume] hermiteComb5 w) :
    ⟪f, g⟫_ℝ = v 0 * w 0 + v 1 * w 1 + 2 * (v 2 * w 2) +
      6 * (v 3 * w 3) + 24 * (v 4 * w 4) := by
  have hint : ⟪f, g⟫_ℝ = ∑ i : Fin 5, v i * w i * (i.val.factorial : ℝ) := by
    rw [L2.inner_def, ← integral_hermiteComb5_mul v w]
    refine integral_congr_ae ?_
    filter_upwards [hf, hg] with x hfx hgx
    simp [hfx, hgx, mul_comm]
  rw [hint, Fin.sum_univ_five]
  have hf0 : ((0 : Fin 5).val.factorial : ℝ) = 1 := by norm_num [Nat.factorial]
  have hf1 : ((1 : Fin 5).val.factorial : ℝ) = 1 := by norm_num [Nat.factorial]
  have hf2 : ((2 : Fin 5).val.factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  have hf3 : ((3 : Fin 5).val.factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  have hf4 : ((4 : Fin 5).val.factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf0, hf1, hf2, hf3, hf4]
  ring

/-- Squared $L^2(\mathrm{volume})$ norm of a vector represented almost everywhere by
`hermiteComb5 v`. -/
theorem norm_sq_of_ae_eq_hermiteComb5 {f : Lp ℝ 2 volume} {v : Fin 5 → ℝ}
    (hf : (f : ℝ → ℝ) =ᵐ[volume] hermiteComb5 v) :
    ‖f‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + 2 * v 2 ^ 2 + 6 * v 3 ^ 2 + 24 * v 4 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_of_ae_eq_hermiteComb5 hf hf]
  ring

/-- Coordinate uniqueness for five-mode Hermite--Gaussian combinations: if `hermiteComb5 v`
vanishes Lebesgue-almost everywhere, then `v = 0`. -/
theorem eq_zero_of_ae_eq_hermiteComb5 {v : Fin 5 → ℝ}
    (hv : hermiteComb5 v =ᵐ[volume] (0 : ℝ → ℝ)) : v = 0 := by
  have hint : ∑ i : Fin 5, v i * v i * (i.val.factorial : ℝ) = 0 := by
    rw [← integral_hermiteComb5_mul]
    refine (integral_congr_ae (g := fun _ : ℝ ↦ (0 : ℝ)) ?_).trans (by simp)
    filter_upwards [hv] with x hx
    simp [hx]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (mul_self_nonneg (v i)) (Nat.cast_nonneg _)).mp hint
  ext i
  have hi := hall i (Finset.mem_univ i)
  have hfac : (i.val.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i.val)
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp hi).resolve_right hfac)

/-- Linear independence of the first five Hermite--Gaussian basis functions
$(H_0 s_0, \dots, H_4 s_0)$. -/
theorem linearIndependent_hermiteBasis5 :
    LinearIndependent ℝ
      (fun (i : Fin 5) (x : ℝ) ↦ hermiteProbPoly i.val x * stdGaussianSqrt x) := by
  rw [Fintype.linearIndependent_iff]
  intro v hv i
  have hae : hermiteComb5 v =ᵐ[volume] (0 : ℝ → ℝ) := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hx := congr_fun hv x
    simpa [hermiteComb5_def, mul_assoc] using hx
  exact congr_fun (eq_zero_of_ae_eq_hermiteComb5 hae) i

end Papers.arxiv_2509_17886

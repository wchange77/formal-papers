module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Pozza and Niel Van Buggenhout,
   "A \star-product solver with spectral accuracy for non-autonomous ordinary differential
   equations", arXiv:2209.15533 (v1, text.tex), https://arxiv.org/abs/2209.15533. Original paper
   copyright (c) 2022 Stefano Pozza and Niel Van Buggenhout, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.LegendreTriple
public import PaperLib.NumericalAnalysis.LinearAlgebra.BandedSylvester

import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis

/-!
# Orthonormal Legendre Discretization of the $\star$-Algebra

Formalizes Sections 3.1–3.3 of Stefano Pozza and Niel Van Buggenhout,
*"A $\star$-product solver with spectral accuracy for non-autonomous ordinary differential
equations"*, `arXiv:2209.15533v1` (with Section 3.4 in
`Papers.arxiv_2209_15533.MatrixStarAlgebra`):

1. **Univariate orthonormal Legendre expansion**: Fourier coefficients
   `legendreFourierCoeff`, truncated and prefix expansions `truncatedLegendreSeries` and
   `legendreSeriesPrefix`, uniform tail error bounds on `[-1, 1]`, Parseval's identity in
   `L²([-1, 1])` via `Polynomial.jacobiHilbertBasis ℂ`, and uniqueness/uniform convergence on
   `[-1, 1]`.
2. **Bivariate Legendre expansion**: double integrals
   `bivariateLegendreCoeff` with Fubini symmetry, finite evaluation vectors `legendreEvalVec`,
   leading principal coefficient matrices `prinLegendreMatrix`, and finite bivariate
   approximations `bivariateLegendreApprox` with exact coefficient recovery.
3. **Basis coefficient matrices and bandedness**: discrepancy witnesses for
   the printed triple-integral expression `printedLegendreTripleFormula`, basis coefficients
   `legendreThetaBasisCoeff` (`b_{k, \ell}^{(d)}`) for `p_d(t) \Theta(t-s)` for both `\ell > 0`
   and `\ell = 0`, banded matrices `legendreBasisMatrix` (`B^{(d)}_M`), tridiagonal Heaviside
   matrix `heavisideLegendreMatrix` (`H_M`) with explicit entries and telescoping action on
   `p(-1)`, and `N`-banded truncated coefficient matrices `truncatedCoeffMatrix` (`F^{(N)}_M`) and
   `1 - F^{(N)}_M`.

## Main declarations

* **Section 3.1**: `legendreFourierCoeff`, `truncatedLegendreSeries`, `legendreSeriesPrefix`,
  `norm_sub_truncatedLegendreSeries_le`, `sSup_norm_sub_truncatedLegendreSeries_le`,
  `hasSum_norm_legendreFourierCoeff_sq`, `eqOn_zero_of_forall_legendreFourierCoeff_eq_zero`,
  `hasSum_legendreFourierCoeff_mul_orthonormalLegendre`.
* **Section 3.2**: `bivariateLegendreCoeff`, `bivariateLegendreCoeff_eq_swap_integral`,
  `legendreEvalVec`, `legendreEvalVec_neg_one`, `prinLegendreMatrix`, `bivariateLegendreApprox`,
  `bivariateLegendreApprox_eq_sum`, `prinLegendreMatrix_bivariateLegendreApprox`.
* **Section 3.3**: `printedLegendreTripleFormula`,
  `printedLegendreTripleFormula_zero_zero_zero_ne`,
  `printedLegendreTripleFormula_one_one_zero_ne`, `legendreThetaBasisCoeff`,
  `legendreThetaBasisCoeff_eq_bivariate`, `legendreThetaBasisCoeff_of_pos`,
  `legendreThetaBasisCoeff_zero`, `one_div_sqrt_three_mul_triple_zero_zero_one_ne_basisCoeff`,
  `legendreThetaBasisCoeff_eq_zero_of_gt_dist`, `legendreBasisMatrix`,
  `isBanded_legendreBasisMatrix`, `heavisideLegendreMatrix`,
  `heavisideLegendreMatrix_eq_sqrt_two_smul`, `heavisideLegendreMatrix_apply`,
  `isBanded_heavisideLegendreMatrix`, `heavisideLegendreMatrix_mulVec_legendreEvalVec_neg_one`,
  `truncatedCoeffMatrix`, `truncatedCoeffMatrix_eq_prinLegendreMatrix`,
  `isBanded_truncatedCoeffMatrix`, `isBanded_one_sub_truncatedCoeffMatrix`.

## Source correspondence

* `text.tex` (`arXiv:2209.15533v1`, Sections 3.1–3.3):
  - `\label{sec:LegPoly}`, Lemma 3.1: proved in
    `PaperLib.Analysis.OrthogonalPolynomials.LegendreTriple` as
    `Polynomial.integral_orthonormalLegendre_of_pos` and
    `Polynomial.integral_orthonormalLegendre_zero`; Fourier expansion, uniform tail bound, and
    `L²([-1, 1])` Parseval completeness in `legendreFourierCoeff` through
    `hasSum_legendreFourierCoeff_mul_orthonormalLegendre`.
  - `\label{sec:expansion}`: `bivariateLegendreCoeff` through
    `prinLegendreMatrix_bivariateLegendreApprox`.
  - `\label{sec:coeffs}`, Lemma 3.2: repaired formula proved in
    `PaperLib.Analysis.OrthogonalPolynomials.LegendreTriple` as
    `Polynomial.orthonormalLegendreTriple_eq` and
    `Polynomial.orthonormalLegendreTriple_eq_ite_abs_sub`, with literal printed expression
    `printedLegendreTripleFormula` and discrepancy witnesses.
  - `\label{sec:coeffs}`, Theorem 3.3 and bandedness of `B^{(d)}`, `H_M`, `F^{(N)}_M`, and
    `I_M - F^{(N)}_M`: `legendreThetaBasisCoeff` through
    `isBanded_one_sub_truncatedCoeffMatrix`.

## Formalization Notes

* **Lemma 3.2 (`\label{prop:intLeg}`, `text.tex` lines 245–259, `arXiv:2209.15533v1`)**: the
  printed non-vanishing prefactor writes `\frac{2(2a+1)(2b+1)(2c+1)}{\sqrt{8}(a+b+c)}` rather than
  `\frac{2\sqrt{(2a+1)(2b+1)(2c+1)}}{\sqrt{8}(a+b+c+1)}`. At `(0, 0, 0)` the printed denominator
  vanishes (`printedLegendreTripleFormula_zero_zero_zero_ne`), and at `(1, 1, 0)` where
  `a + b + c = 2 > 0` it evaluates to `9 / (2 √2)` rather than `1 / √2`
  (`printedLegendreTripleFormula_one_one_zero_ne`). The repaired formula is
  `Polynomial.orthonormalLegendreTriple_eq` / `Polynomial.orthonormalLegendreTriple_eq_ite_abs_sub`.
* **Theorem 3.3 (`\label{theorem:FormulaLegCoeffs}`, `text.tex` lines 265–267,
  `arXiv:2209.15533v1`)**: Equation `\eqref{eq:LegBasisCoeffs}` applies the `\ell > 0` branch of
  Lemma 3.1 without stating the separate `\ell = 0` case from line 170. We prove
  `\eqref{eq:LegBasisCoeffs}` for `0 < l` (`legendreThetaBasisCoeff_of_pos`), supply the exact
  `l = 0` identity `b_{k, 0}^{(d)} = (1 / √3) 𝒫_{d, k, 1} + 𝒫_{d, k, 0}`
  (`legendreThetaBasisCoeff_zero`), and verify that omitting `+ 𝒫_{d, k, 0}` fails at
  `(d, k, l) = (0, 0, 0)` (`one_div_sqrt_three_mul_triple_zero_zero_one_ne_basisCoeff`).
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped ComplexInnerProductSpace Nat

namespace Papers.arxiv_2209_15533

open Polynomial

/-! ### 1. Univariate Orthonormal Legendre Expansion, Uniform Tail Bound, and `L²` Completeness -/

section UnivariateExpansion

private lemma continuous_ofReal_eval_orthonormalLegendre (k : ℕ) :
    Continuous (fun τ : ℝ ↦ (((orthonormalLegendre k).eval τ : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp (orthonormalLegendre k).continuous

private lemma intervalIntegrable_mul_orthonormalLegendre {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume (-1) 1) (k : ℕ) :
    IntervalIntegrable (fun τ : ℝ ↦ f τ * (((orthonormalLegendre k).eval τ : ℝ) : ℂ))
      volume (-1) 1 :=
  hf.mul_continuousOn (continuous_ofReal_eval_orthonormalLegendre k).continuousOn

private lemma integral_ofReal_orthonormalLegendre_mul (j k : ℕ) :
    (∫ τ in (-1 : ℝ)..1,
        (((orthonormalLegendre j).eval τ : ℝ) : ℂ) *
          (((orthonormalLegendre k).eval τ : ℝ) : ℂ)) =
      if j = k then 1 else 0 := by
  have hfun : (fun τ : ℝ ↦
        (((orthonormalLegendre j).eval τ : ℝ) : ℂ) *
          (((orthonormalLegendre k).eval τ : ℝ) : ℂ)) =
      fun τ : ℝ ↦ (((orthonormalLegendre j).eval τ * (orthonormalLegendre k).eval τ : ℝ) : ℂ) := by
    ext τ; push_cast; rfl
  rw [hfun, intervalIntegral.integral_ofReal, integral_orthonormalLegendre_mul]
  split_ifs <;> simp

/-- The `k`-th orthonormal Legendre Fourier coefficient of `f : ℝ → ℂ` on `[-1, 1]`,
`f̃_k = ∫ τ in (-1)..1, f τ * p_k(τ)`. -/
def legendreFourierCoeff (f : ℝ → ℂ) (k : ℕ) : ℂ :=
  ∫ τ in (-1 : ℝ)..1, f τ * (((orthonormalLegendre k).eval τ : ℝ) : ℂ)

/-- Definitional expansion of `Polynomial.legendreFourierCoeff` as a sequence. -/
theorem legendreFourierCoeff_def (f : ℝ → ℂ) :
    legendreFourierCoeff f =
      fun k ↦ ∫ τ in (-1 : ℝ)..1, f τ * (((orthonormalLegendre k).eval τ : ℝ) : ℂ) := (rfl)

/-- Pointwise integral formula for `Polynomial.legendreFourierCoeff`. -/
theorem legendreFourierCoeff_apply (f : ℝ → ℂ) (k : ℕ) :
    legendreFourierCoeff f k =
      ∫ τ in (-1 : ℝ)..1, f τ * (((orthonormalLegendre k).eval τ : ℝ) : ℂ) := (rfl)

@[simp] theorem legendreFourierCoeff_zero (k : ℕ) : legendreFourierCoeff (0 : ℝ → ℂ) k = 0 := by
  simp [legendreFourierCoeff_apply]

/-- Additivity of `legendreFourierCoeff` for interval-integrable functions on `[-1, 1]`. -/
theorem legendreFourierCoeff_add {f g : ℝ → ℂ}
    (hf : IntervalIntegrable f volume (-1) 1) (hg : IntervalIntegrable g volume (-1) 1) (k : ℕ) :
    legendreFourierCoeff (f + g) k = legendreFourierCoeff f k + legendreFourierCoeff g k := by
  simp only [legendreFourierCoeff_apply, Pi.add_apply, add_mul]
  exact intervalIntegral.integral_add (intervalIntegrable_mul_orthonormalLegendre hf k)
    (intervalIntegrable_mul_orthonormalLegendre hg k)

/-- Subtraction of `legendreFourierCoeff` for interval-integrable functions on `[-1, 1]`. -/
theorem legendreFourierCoeff_sub {f g : ℝ → ℂ}
    (hf : IntervalIntegrable f volume (-1) 1) (hg : IntervalIntegrable g volume (-1) 1) (k : ℕ) :
    legendreFourierCoeff (f - g) k = legendreFourierCoeff f k - legendreFourierCoeff g k := by
  simp only [legendreFourierCoeff_apply, Pi.sub_apply, sub_mul]
  exact intervalIntegral.integral_sub (intervalIntegrable_mul_orthonormalLegendre hf k)
    (intervalIntegrable_mul_orthonormalLegendre hg k)

/-- Scalar linearity of `legendreFourierCoeff`. -/
@[simp] theorem legendreFourierCoeff_smul (c : ℂ) (f : ℝ → ℂ) (k : ℕ) :
    legendreFourierCoeff (c • f) k = c * legendreFourierCoeff f k := by
  simp only [legendreFourierCoeff_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact intervalIntegral.integral_const_mul c _

/-- Orthonormality of `legendreFourierCoeff` on basis polynomials `p_j`. -/
@[simp] theorem legendreFourierCoeff_orthonormalLegendre (j k : ℕ) :
    legendreFourierCoeff (fun τ ↦ (((orthonormalLegendre j).eval τ : ℝ) : ℂ)) k =
      if j = k then 1 else 0 := by
  rw [legendreFourierCoeff_apply, integral_ofReal_orthonormalLegendre_mul]

/-- Exact recovery of expansion coefficients from any finite orthonormal Legendre combination
`∑ j ∈ range N, c j * p_j(τ)`. -/
theorem legendreFourierCoeff_sum_orthonormalLegendre (c : ℕ → ℂ) (N k : ℕ) :
    legendreFourierCoeff
        (fun τ ↦ ∑ j ∈ range N, c j * (((orthonormalLegendre j).eval τ : ℝ) : ℂ)) k =
      if k < N then c k else 0 := by
  rw [legendreFourierCoeff_apply]
  have hfun : (fun τ : ℝ ↦
        (∑ j ∈ range N, c j * (((orthonormalLegendre j).eval τ : ℝ) : ℂ)) *
          (((orthonormalLegendre k).eval τ : ℝ) : ℂ)) =
      fun τ : ℝ ↦ ∑ j ∈ range N, c j *
        ((((orthonormalLegendre j).eval τ : ℝ) : ℂ) *
          (((orthonormalLegendre k).eval τ : ℝ) : ℂ)) := by
    ext τ; rw [sum_mul]; refine sum_congr rfl fun j _ ↦ by ring
  rw [hfun, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_ofReal_orthonormalLegendre_mul,
      mul_ite, mul_one, mul_zero]
    by_cases hk : k < N
    · rw [ite_eq_left hk, sum_eq_single k
        (fun j _ hjk ↦ ite_eq_right hjk) (fun hmem ↦ (hmem (mem_range.mpr hk)).elim),
        ite_eq_left rfl]
    · rw [ite_eq_right hk]
      refine sum_eq_zero fun j hj ↦ ite_eq_right fun hjk : j = k ↦ hk (hjk ▸ mem_range.mp hj)
  · intro j _
    exact (((continuous_ofReal_eval_orthonormalLegendre j).mul
      (continuous_ofReal_eval_orthonormalLegendre k)).const_mul (c j)).intervalIntegrable (-1) 1

/-- Degree-`N` truncated orthonormal Legendre series
`f̂_N(x) = ∑ k ∈ range (N + 1), f̃_k p_k(x)` (`0 ≤ k ≤ N`). -/
def truncatedLegendreSeries (f : ℝ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ range (N + 1), legendreFourierCoeff f k * (((orthonormalLegendre k).eval x : ℝ) : ℂ)

/-- Definitional expansion of `Polynomial.truncatedLegendreSeries`. -/
theorem truncatedLegendreSeries_def (f : ℝ → ℂ) (N : ℕ) :
    truncatedLegendreSeries f N = fun x ↦
      ∑ k ∈ range (N + 1), legendreFourierCoeff f k * (((orthonormalLegendre k).eval x : ℝ) : ℂ) :=
  (rfl)

/-- Pointwise evaluation of `Polynomial.truncatedLegendreSeries`. -/
theorem truncatedLegendreSeries_apply (f : ℝ → ℂ) (N : ℕ) (x : ℝ) :
    truncatedLegendreSeries f N x =
      ∑ k ∈ range (N + 1), legendreFourierCoeff f k * (((orthonormalLegendre k).eval x : ℝ) : ℂ) :=
  (rfl)

/-- `N`-term orthonormal Legendre expansion `∑ k ∈ range N, c k * p_k(x)` (`0 ≤ k < N`) for general
interpolating or Fourier coefficient sequences `c : ℕ → ℂ`. -/
def legendreSeriesPrefix (c : ℕ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ range N, c k * (((orthonormalLegendre k).eval x : ℝ) : ℂ)

/-- Definitional expansion of `Polynomial.legendreSeriesPrefix`. -/
theorem legendreSeriesPrefix_def (c : ℕ → ℂ) (N : ℕ) :
    legendreSeriesPrefix c N =
      fun x ↦ ∑ k ∈ range N, c k * (((orthonormalLegendre k).eval x : ℝ) : ℂ) := (rfl)

/-- Pointwise evaluation of `Polynomial.legendreSeriesPrefix`. -/
theorem legendreSeriesPrefix_apply (c : ℕ → ℂ) (N : ℕ) (x : ℝ) :
    legendreSeriesPrefix c N x =
      ∑ k ∈ range N, c k * (((orthonormalLegendre k).eval x : ℝ) : ℂ) := (rfl)

@[simp] theorem legendreSeriesPrefix_zero (c : ℕ → ℂ) (x : ℝ) : legendreSeriesPrefix c 0 x = 0 := by
  simp [legendreSeriesPrefix_apply]

theorem legendreSeriesPrefix_succ (c : ℕ → ℂ) (N : ℕ) (x : ℝ) :
    legendreSeriesPrefix c (N + 1) x =
      legendreSeriesPrefix c N x + c N * (((orthonormalLegendre N).eval x : ℝ) : ℂ) :=
  sum_range_succ _ N

/-- `truncatedLegendreSeries f N` coincides with the `(N + 1)`-term `legendreSeriesPrefix` of
`legendreFourierCoeff f`. -/
theorem truncatedLegendreSeries_eq_legendreSeriesPrefix (f : ℝ → ℂ) (N : ℕ) (x : ℝ) :
    truncatedLegendreSeries f N x = legendreSeriesPrefix (legendreFourierCoeff f) (N + 1) x := (rfl)

/-- Exact recovery of coefficients from `legendreSeriesPrefix c N`. -/
@[simp] theorem legendreFourierCoeff_legendreSeriesPrefix (c : ℕ → ℂ) (N k : ℕ) :
    legendreFourierCoeff (legendreSeriesPrefix c N) k = if k < N then c k else 0 :=
  legendreFourierCoeff_sum_orthonormalLegendre c N k

private lemma summable_tail_weighted_norm {c : ℕ → ℂ}
    (hsumm : Summable (fun k : ℕ ↦ ‖c k‖ * Real.sqrt ((2 * (k : ℝ) + 1) / 2))) (M : ℕ) :
    Summable (fun k : ℕ ↦ ‖c (M + k)‖ * Real.sqrt ((2 * ((M + k : ℕ) : ℝ) + 1) / 2)) :=
  ((summable_nat_add_iff M).mpr hsumm).congr fun k ↦ by rw [add_comm k M]

private lemma norm_mul_orthonormalLegendre_le (c : ℂ) (k : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖c * (((orthonormalLegendre k).eval x : ℝ) : ℂ)‖ ≤
      ‖c‖ * Real.sqrt ((2 * (k : ℝ) + 1) / 2) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_eval_orthonormalLegendre_le k hx) (norm_nonneg c)

/-- **Pointwise Legendre truncation error bound on `[-1, 1]`**: if the orthonormal Legendre series
of `f` sums to `f x` at `x ∈ [-1, 1]` and the weighted coefficient norms
`‖f̃_k‖ √((2k + 1) / 2)` are summable, then `‖f x - truncatedLegendreSeries f N x‖` is bounded by
the tail series starting at `N + 1`. -/
theorem norm_sub_truncatedLegendreSeries_le {f : ℝ → ℂ} {N : ℕ} {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1)
    (hfx : HasSum (fun k ↦ legendreFourierCoeff f k * (((orthonormalLegendre k).eval x : ℝ) : ℂ))
      (f x))
    (hsumm : Summable (fun k : ℕ ↦
      ‖legendreFourierCoeff f k‖ * Real.sqrt ((2 * (k : ℝ) + 1) / 2))) :
    ‖f x - truncatedLegendreSeries f N x‖ ≤
      ∑' k : ℕ, ‖legendreFourierCoeff f (N + 1 + k)‖ *
        Real.sqrt ((2 * ((N + 1 + k : ℕ) : ℝ) + 1) / 2) := by
  have htail : HasSum (fun k : ℕ ↦ legendreFourierCoeff f (N + 1 + k) *
        (((orthonormalLegendre (N + 1 + k)).eval x : ℝ) : ℂ))
      (f x - truncatedLegendreSeries f N x) :=
    ((hasSum_nat_add_iff' (N + 1)).mpr hfx).congr_fun fun k ↦ by rw [add_comm k (N + 1)]
  have hmaj := summable_tail_weighted_norm hsumm (N + 1)
  have hle : ∀ k : ℕ, ‖legendreFourierCoeff f (N + 1 + k) *
        (((orthonormalLegendre (N + 1 + k)).eval x : ℝ) : ℂ)‖ ≤
      ‖legendreFourierCoeff f (N + 1 + k)‖ * Real.sqrt ((2 * ((N + 1 + k : ℕ) : ℝ) + 1) / 2) :=
    fun k ↦ norm_mul_orthonormalLegendre_le _ (N + 1 + k) hx
  rw [← htail.tsum_eq]
  exact (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hmaj hle).norm).trans
    (Summable.tsum_le_tsum hle (Summable.of_norm_bounded hmaj hle).norm hmaj)

/-- The image of `x ↦ ‖f x - truncatedLegendreSeries f N x‖` on `[-1, 1]` is bounded above under
pointwise convergence and summable weighted Legendre coefficients. -/
theorem bddAbove_norm_sub_truncatedLegendreSeries_image_Icc {f : ℝ → ℂ} (N : ℕ)
    (hfx : ∀ x ∈ Icc (-1 : ℝ) 1,
      HasSum (fun k ↦ legendreFourierCoeff f k * (((orthonormalLegendre k).eval x : ℝ) : ℂ))
        (f x))
    (hsumm : Summable (fun k : ℕ ↦
      ‖legendreFourierCoeff f k‖ * Real.sqrt ((2 * (k : ℝ) + 1) / 2))) :
    BddAbove ((fun x ↦ ‖f x - truncatedLegendreSeries f N x‖) '' Icc (-1 : ℝ) 1) := by
  refine ⟨∑' k : ℕ, ‖legendreFourierCoeff f (N + 1 + k)‖ *
      Real.sqrt ((2 * ((N + 1 + k : ℕ) : ℝ) + 1) / 2), ?_⟩
  rintro _ ⟨x, hx, rfl⟩; exact norm_sub_truncatedLegendreSeries_le hx (hfx x hx) hsumm

/-- **Uniform supremum truncation error bound on `[-1, 1]`**: if the orthonormal Legendre series of
`f` converges pointwise to `f` on `[-1, 1]` and `∑_k ‖f̃_k‖ √((2k + 1) / 2)` converges, then
`sup_{x ∈ [-1, 1]} ‖f x - truncatedLegendreSeries f N x‖` is bounded by
`∑'_{k = 0}^∞ ‖f̃_{N + 1 + k}‖ √((2(N + 1 + k) + 1) / 2)`. -/
theorem sSup_norm_sub_truncatedLegendreSeries_le {f : ℝ → ℂ} (N : ℕ)
    (hfx : ∀ x ∈ Icc (-1 : ℝ) 1,
      HasSum (fun k ↦ legendreFourierCoeff f k * (((orthonormalLegendre k).eval x : ℝ) : ℂ))
        (f x))
    (hsumm : Summable (fun k : ℕ ↦
      ‖legendreFourierCoeff f k‖ * Real.sqrt ((2 * (k : ℝ) + 1) / 2))) :
    sSup ((fun x ↦ ‖f x - truncatedLegendreSeries f N x‖) '' Icc (-1 : ℝ) 1) ≤
      ∑' k : ℕ, ‖legendreFourierCoeff f (N + 1 + k)‖ *
        Real.sqrt ((2 * ((N + 1 + k : ℕ) : ℝ) + 1) / 2) := by
  refine csSup_le ⟨‖f 0 - truncatedLegendreSeries f N 0‖, 0, by norm_num, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩; exact norm_sub_truncatedLegendreSeries_le hx (hfx x hx) hsumm

private lemma jacobiMeasure_zero_zero_eq_restrict :
    jacobiMeasure 0 0 = volume.restrict (Ioc (-1 : ℝ) 1) := by
  rw [jacobiMeasure_def]
  have hone : (fun x : ℝ ↦ ENNReal.ofReal (jacobiWeight 0 0 x)) = 1 := by
    ext x
    rw [jacobiWeight_def, Real.rpow_zero, Real.rpow_zero, mul_one, ENNReal.ofReal_one, Pi.one_apply]
  rw [hone, withDensity_one]

private lemma memLp_two_jacobiMeasure_zero_zero_of_continuousOn {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) : MemLp f 2 (jacobiMeasure 0 0) := by
  have h0 : (-1 : ℝ) < 0 := by norm_num
  have : IsFiniteMeasure (jacobiMeasure 0 0) := isFiniteMeasure_jacobiMeasure h0 h0
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have haesm : AEStronglyMeasurable f (jacobiMeasure 0 0) := by
    refine AEStronglyMeasurable.congr (f := (Icc (-1 : ℝ) 1).indicator f) ?_ ?_
    · exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
        (hf.aestronglyMeasurable measurableSet_Icc)
    · filter_upwards [ae_mem_Icc_jacobiMeasure 0 0] with x hx using by simp [hx]
  refine MemLp.of_bound haesm C ?_
  filter_upwards [ae_mem_Icc_jacobiMeasure 0 0] with x hx using hC x hx

private lemma inner_jacobiHilbertBasis_eq_legendreFourierCoeff {f : ℝ → ℂ}
    (hf : MemLp f 2 (jacobiMeasure 0 0)) (k : ℕ) :
    ⟪jacobiHilbertBasis ℂ (by norm_num : (-1 : ℝ) < 0) (by norm_num : (-1 : ℝ) < 0) k,
        hf.toLp f⟫ = legendreFourierCoeff f k := by
  rw [MeasureTheory.L2.inner_def]
  have hcongr :
      ∫ x, ⟪jacobiHilbertBasis ℂ (by norm_num : (-1 : ℝ) < 0) (by norm_num : (-1 : ℝ) < 0) k x,
          hf.toLp f x⟫ ∂(jacobiMeasure 0 0) =
        ∫ x, f x * (((orthonormalLegendre k).eval x : ℝ) : ℂ) ∂(jacobiMeasure 0 0) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_jacobiHilbertBasis ℂ (by norm_num) (by norm_num) k,
      hf.coeFn_toLp] with x hbk hF
    rw [hbk, hF, ← orthonormalLegendre_eq_orthonormalJacobiPoly, RCLike.inner_apply,
      RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal]
    rfl
  rw [hcongr, jacobiMeasure_zero_zero_eq_restrict,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), legendreFourierCoeff_apply]

/-- **Parseval's identity for orthonormal Legendre expansions on `[-1, 1]`**: for every complex
function `f : ℝ → ℂ` continuous on `[-1, 1]`, the squared moduli of its Legendre Fourier
coefficients sum to `∫ x in (-1)..1, ‖f x‖ ^ 2`. -/
theorem hasSum_norm_legendreFourierCoeff_sq {f : ℝ → ℂ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    HasSum (fun k : ℕ ↦ ‖legendreFourierCoeff f k‖ ^ 2) (∫ x in (-1 : ℝ)..1, ‖f x‖ ^ 2) := by
  have h0 : (-1 : ℝ) < 0 := by norm_num
  let b := jacobiHilbertBasis ℂ h0 h0
  have hfLp : MemLp f 2 (jacobiMeasure 0 0) := memLp_two_jacobiMeasure_zero_zero_of_continuousOn hf
  let F : Lp ℂ 2 (jacobiMeasure 0 0) := hfLp.toLp f
  have hparseval := (b.hasSum_inner_mul_inner F F).mapL Complex.reCLM
  have hterm : (fun k : ℕ ↦ Complex.reCLM (⟪F, b k⟫ * ⟪b k, F⟫)) =
      fun k : ℕ ↦ ‖legendreFourierCoeff f k‖ ^ 2 := by
    ext k
    have hk : ⟪b k, F⟫ = legendreFourierCoeff f k :=
      inner_jacobiHilbertBasis_eq_legendreFourierCoeff hfLp k
    have hconj : ⟪F, b k⟫ = starRingEnd ℂ (legendreFourierCoeff f k) := by
      rw [← inner_conj_symm, hk]
    rw [hconj, hk, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.reCLM_apply,
      Complex.ofReal_re]
  have hrhs : Complex.reCLM ⟪F, F⟫ = ∫ x in (-1 : ℝ)..1, ‖f x‖ ^ 2 := by
    rw [MeasureTheory.L2.inner_def]
    have hcongr : ∫ x, ⟪F x, F x⟫ ∂(jacobiMeasure 0 0) =
        ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂(jacobiMeasure 0 0) := by
      refine integral_congr_ae ?_
      filter_upwards [hfLp.coeFn_toLp] with x hF
      rw [hF, RCLike.inner_apply, mul_comm, RCLike.conj_mul]; norm_cast
    rw [hcongr, jacobiMeasure_zero_zero_eq_restrict,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_ofReal]
    exact Complex.ofReal_re _
  rwa [hterm, hrhs] at hparseval

/-- **Completeness of orthonormal Legendre polynomials on `C([-1, 1], ℂ)`**: if `f : ℝ → ℂ` is
continuous on `[-1, 1]` and all of its Legendre Fourier coefficients vanish, then `f` vanishes
identically on `[-1, 1]`. -/
theorem eqOn_zero_of_forall_legendreFourierCoeff_eq_zero {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hzero : ∀ k : ℕ, legendreFourierCoeff f k = 0) :
    EqOn f 0 (Icc (-1 : ℝ) 1) := by
  have h0 : (-1 : ℝ) < 0 := by norm_num
  let b := jacobiHilbertBasis ℂ h0 h0
  have hfLp : MemLp f 2 (jacobiMeasure 0 0) := memLp_two_jacobiMeasure_zero_zero_of_continuousOn hf
  let F : Lp ℂ 2 (jacobiMeasure 0 0) := hfLp.toLp f
  have hrepr : b.repr F = 0 := by
    ext k
    rw [b.repr_apply_apply, inner_jacobiHilbertBasis_eq_legendreFourierCoeff hfLp k, hzero k,
      lp.coeFn_zero, Pi.zero_apply]
  have hae : f =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] 0 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact (ae_jacobiMeasure_iff_ae_Ioo 0 0).mp (hfLp.coeFn_toLp.symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.mp (b.repr.injective (hrepr.trans (map_zero b.repr).symm))))
  exact Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (-1 : ℝ) ≠ 1) hae hf continuousOn_const

/-- **Uniform Legendre series convergence on `[-1, 1]`**: if `f : ℝ → ℂ` is continuous on `[-1, 1]`
and `∑_k ‖f̃_k‖ √((2k + 1) / 2)` converges, then the orthonormal Legendre series of `f` converges
to `f x` at every point `x ∈ [-1, 1]`. -/
theorem hasSum_legendreFourierCoeff_mul_orthonormalLegendre {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hsumm : Summable (fun k : ℕ ↦
      ‖legendreFourierCoeff f k‖ * Real.sqrt ((2 * (k : ℝ) + 1) / 2)))
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun k ↦ legendreFourierCoeff f k * (((orthonormalLegendre k).eval x : ℝ) : ℂ))
      (f x) := by
  have hunif : TendstoUniformlyOn
      (fun (N : ℕ) (t : ℝ) ↦ ∑ k ∈ range N,
        legendreFourierCoeff f k * (((orthonormalLegendre k).eval t : ℝ) : ℂ))
      (fun (t : ℝ) ↦ ∑' k : ℕ,
        legendreFourierCoeff f k * (((orthonormalLegendre k).eval t : ℝ) : ℂ))
      Filter.atTop (Icc (-1 : ℝ) 1) :=
    tendstoUniformlyOn_tsum_nat hsumm fun k t ht ↦ norm_mul_orthonormalLegendre_le _ k ht
  let g : ℝ → ℂ := fun t ↦
    ∑' k : ℕ, legendreFourierCoeff f k * (((orthonormalLegendre k).eval t : ℝ) : ℂ)
  have hg_cont : ContinuousOn g (Icc (-1 : ℝ) 1) :=
    continuousOn_tsum
      (fun k ↦ ((continuous_ofReal_eval_orthonormalLegendre k).const_mul _).continuousOn)
      hsumm (fun k t ht ↦ norm_mul_orthonormalLegendre_le _ k ht)
  have hg_coeff : ∀ n : ℕ, legendreFourierCoeff g n = legendreFourierCoeff f n := fun n ↦ by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-1 : ℝ) 1) (continuous_ofReal_eval_orthonormalLegendre n).continuousOn
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by norm_num))
    have hunif_mul : TendstoUniformlyOn
        (fun (N : ℕ) (t : ℝ) ↦ (∑ k ∈ range N,
            legendreFourierCoeff f k * (((orthonormalLegendre k).eval t : ℝ) : ℂ)) *
          (((orthonormalLegendre n).eval t : ℝ) : ℂ))
        (fun (t : ℝ) ↦ g t * (((orthonormalLegendre n).eval t : ℝ) : ℂ))
        Filter.atTop (uIcc (-1 : ℝ) 1) := by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
      intro ε hε
      have hCpos : 0 < C + 1 := by linarith
      have hεC : 0 < ε / (C + 1) := div_pos hε hCpos
      filter_upwards [hunif (ε / (C + 1)) hεC] with N hN t ht
      rw [dist_eq_norm, ← sub_mul, norm_mul, ← dist_eq_norm]
      refine lt_of_le_of_lt (mul_le_mul (hN t ht).le (hC t ht) (norm_nonneg _) hεC.le) ?_
      simpa only [div_mul_cancel₀ ε hCpos.ne'] using
        mul_lt_mul_of_pos_left (by linarith : C < C + 1) hεC
    have hint_lim := hunif_mul.tendsto_intervalIntegral_of_continuousOn (μ := volume)
      (Filter.Eventually.of_forall fun N ↦
        ((continuous_finsetSum (range N) fun k _ ↦
            (continuous_ofReal_eval_orthonormalLegendre k).const_mul _).mul
          (continuous_ofReal_eval_orthonormalLegendre n)).continuousOn)
    have hev : (fun _ : ℕ ↦ legendreFourierCoeff f n) =ᶠ[Filter.atTop]
        fun N : ℕ ↦ ∫ t in (-1 : ℝ)..1,
          (∑ k ∈ range N, legendreFourierCoeff f k * (((orthonormalLegendre k).eval t : ℝ) : ℂ)) *
            (((orthonormalLegendre n).eval t : ℝ) : ℂ) := by
      filter_upwards [Filter.eventually_gt_atTop n] with N hN
      simpa only [legendreFourierCoeff_apply, hN, ↓reduceIte] using
        (legendreFourierCoeff_sum_orthonormalLegendre (legendreFourierCoeff f) N n).symm
    exact tendsto_nhds_unique hint_lim (tendsto_const_nhds.congr' hev)
  have hsub_zero : EqOn (f - g) 0 (Icc (-1 : ℝ) 1) :=
    eqOn_zero_of_forall_legendreFourierCoeff_eq_zero (hf.sub hg_cont) fun n ↦ by
      rw [legendreFourierCoeff_sub (hf.intervalIntegrable_of_Icc (by norm_num))
        (hg_cont.intervalIntegrable_of_Icc (by norm_num)) n, hg_coeff n, sub_self]
  rw [sub_eq_zero.mp (hsub_zero hx)]
  exact (Summable.of_norm_bounded hsumm fun k ↦ norm_mul_orthonormalLegendre_le _ k hx).hasSum

end UnivariateExpansion

/-! ### 2. Bivariate Legendre Expansion and Principal Truncation -/

section BivariateExpansion

/-- Double orthonormal Legendre Fourier coefficient of a bivariate function `F : ℝ → ℝ → ℂ` on
`[-1, 1] × [-1, 1]`: `f_{k, l} = ∫ τ in (-1)..1, ∫ ρ in (-1)..1, F τ ρ * p_k(τ) * p_l(ρ)`. -/
def bivariateLegendreCoeff (F : ℝ → ℝ → ℂ) (k l : ℕ) : ℂ :=
  ∫ τ in (-1 : ℝ)..1, ∫ ρ in (-1 : ℝ)..1,
    F τ ρ * (((orthonormalLegendre k).eval τ : ℝ) : ℂ) *
      (((orthonormalLegendre l).eval ρ : ℝ) : ℂ)

/-- Definitional expansion of `Polynomial.bivariateLegendreCoeff`. -/
theorem bivariateLegendreCoeff_def (F : ℝ → ℝ → ℂ) :
    bivariateLegendreCoeff F = fun k l ↦ ∫ τ in (-1 : ℝ)..1, ∫ ρ in (-1 : ℝ)..1,
      F τ ρ * (((orthonormalLegendre k).eval τ : ℝ) : ℂ) *
        (((orthonormalLegendre l).eval ρ : ℝ) : ℂ) := (rfl)

/-- Pointwise evaluation formula for `Polynomial.bivariateLegendreCoeff`. -/
theorem bivariateLegendreCoeff_apply (F : ℝ → ℝ → ℂ) (k l : ℕ) :
    bivariateLegendreCoeff F k l = ∫ τ in (-1 : ℝ)..1, ∫ ρ in (-1 : ℝ)..1,
      F τ ρ * (((orthonormalLegendre k).eval τ : ℝ) : ℂ) *
        (((orthonormalLegendre l).eval ρ : ℝ) : ℂ) := (rfl)

/-- Scalar linearity of `bivariateLegendreCoeff`. -/
@[simp] theorem bivariateLegendreCoeff_smul (c : ℂ) (F : ℝ → ℝ → ℂ) (k l : ℕ) :
    bivariateLegendreCoeff (fun τ ρ ↦ c * F τ ρ) k l = c * bivariateLegendreCoeff F k l := by
  simp only [bivariateLegendreCoeff_apply, mul_assoc]; simp_rw [intervalIntegral.integral_const_mul]

/-- Fubini symmetry for `bivariateLegendreCoeff`: when `F` is integrable on `[-1, 1] × [-1, 1]`,
integrating `dρ dτ` coincides with integrating `dτ dρ`. -/
theorem bivariateLegendreCoeff_eq_swap_integral {F : ℝ → ℝ → ℂ}
    (hF : IntegrableOn F.uncurry (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) volume) (k l : ℕ) :
    bivariateLegendreCoeff F k l =
      ∫ ρ in (-1 : ℝ)..1, ∫ τ in (-1 : ℝ)..1,
        F τ ρ * (((orthonormalLegendre k).eval τ : ℝ) : ℂ) *
          (((orthonormalLegendre l).eval ρ : ℝ) : ℂ) := by
  rw [bivariateLegendreCoeff_apply]
  let G : ℝ → ℝ → ℂ := fun τ ρ ↦
    F τ ρ * (((orthonormalLegendre k).eval τ : ℝ) : ℂ) * (((orthonormalLegendre l).eval ρ : ℝ) : ℂ)
  change (∫ τ in (-1 : ℝ)..1, ∫ ρ in (-1 : ℝ)..1, G τ ρ) =
    ∫ ρ in (-1 : ℝ)..1, ∫ τ in (-1 : ℝ)..1, G τ ρ
  refine intervalIntegral_intervalIntegral_swap ?_
  have hsub : uIoc (-1 : ℝ) 1 ×ˢ uIoc (-1 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  refine IntegrableOn.mono_set ?_ hsub
  have hcont : Continuous (fun p : ℝ × ℝ ↦
      (((orthonormalLegendre k).eval p.1 : ℝ) : ℂ) *
        (((orthonormalLegendre l).eval p.2 : ℝ) : ℂ)) :=
    ((continuous_ofReal_eval_orthonormalLegendre k).comp continuous_fst).mul
      ((continuous_ofReal_eval_orthonormalLegendre l).comp continuous_snd)
  have heq : G.uncurry = fun p : ℝ × ℝ ↦ F.uncurry p *
      ((((orthonormalLegendre k).eval p.1 : ℝ) : ℂ) *
        (((orthonormalLegendre l).eval p.2 : ℝ) : ℂ)) := by ext ⟨τ, ρ⟩; simp [G, mul_assoc]
  rw [heq]
  exact hF.mul_continuousOn hcont.continuousOn (isCompact_Icc.prod isCompact_Icc)

/-- Factorization of `bivariateLegendreCoeff` on separable products `g τ * h ρ`. -/
theorem bivariateLegendreCoeff_mul_vars (g h : ℝ → ℂ) (k l : ℕ) :
    bivariateLegendreCoeff (fun τ ρ ↦ g τ * h ρ) k l =
      legendreFourierCoeff g k * legendreFourierCoeff h l := by
  rw [bivariateLegendreCoeff_apply, legendreFourierCoeff_apply, legendreFourierCoeff_apply]
  have hinner : ∀ τ : ℝ,
      (∫ ρ in (-1 : ℝ)..1, g τ * h ρ * (((orthonormalLegendre k).eval τ : ℝ) : ℂ) *
          (((orthonormalLegendre l).eval ρ : ℝ) : ℂ)) =
        (g τ * (((orthonormalLegendre k).eval τ : ℝ) : ℂ)) *
          ∫ ρ in (-1 : ℝ)..1, h ρ * (((orthonormalLegendre l).eval ρ : ℝ) : ℂ) := fun τ ↦ by
    have hfun : (fun ρ : ℝ ↦ g τ * h ρ * (((orthonormalLegendre k).eval τ : ℝ) : ℂ) *
          (((orthonormalLegendre l).eval ρ : ℝ) : ℂ)) =
        fun ρ : ℝ ↦ (g τ * (((orthonormalLegendre k).eval τ : ℝ) : ℂ)) *
          (h ρ * (((orthonormalLegendre l).eval ρ : ℝ) : ℂ)) := by ext ρ; ring
    rw [hfun, intervalIntegral.integral_const_mul]
  simp_rw [hinner, intervalIntegral.integral_mul_const]

/-- Vector `[p_0(x), p_1(x), ..., p_{M - 1}(x)] ∈ ℂ^M` of the first `M` orthonormal Legendre
polynomials evaluated at `x : ℝ`. -/
def legendreEvalVec (M : ℕ) (x : ℝ) : Fin M → ℂ :=
  fun k ↦ (((orthonormalLegendre k.val).eval x : ℝ) : ℂ)

/-- Definitional expansion of `Polynomial.legendreEvalVec`. -/
theorem legendreEvalVec_def (M : ℕ) (x : ℝ) :
    legendreEvalVec M x = fun k ↦ (((orthonormalLegendre k.val).eval x : ℝ) : ℂ) := (rfl)

@[simp, grind =] theorem legendreEvalVec_apply (M : ℕ) (x : ℝ) (k : Fin M) :
    legendreEvalVec M x k = (((orthonormalLegendre k.val).eval x : ℝ) : ℂ) := (rfl)

/-- Endpoint evaluation of `legendreEvalVec M` at `1`: `p_k(1) = √((2k + 1) / 2)`. -/
theorem legendreEvalVec_one (M : ℕ) (k : Fin M) :
    legendreEvalVec M 1 k = (Real.sqrt ((2 * (k.val : ℝ) + 1) / 2) : ℂ) := by
  rw [legendreEvalVec_apply, eval_one_orthonormalLegendre]

/-- Endpoint evaluation of `legendreEvalVec M` at `-1`: `p_k(-1) = (-1)^k √((2k + 1) / 2)`. -/
theorem legendreEvalVec_neg_one (M : ℕ) (k : Fin M) :
    legendreEvalVec M (-1) k =
      (-1 : ℂ) ^ k.val * (Real.sqrt ((2 * (k.val : ℝ) + 1) / 2) : ℂ) := by
  rw [legendreEvalVec_apply, eval_neg_one_orthonormalLegendre]; push_cast; rfl

/-- Leading `M × M` principal coefficient matrix `F_M = [f_{k, l}]_{k, l = 0}^{M - 1}` of the
bivariate orthonormal Legendre expansion of `F : ℝ → ℝ → ℂ`. -/
def prinLegendreMatrix (F : ℝ → ℝ → ℂ) (M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun k l ↦ bivariateLegendreCoeff F k.val l.val

/-- Definitional expansion of `Polynomial.prinLegendreMatrix`. -/
theorem prinLegendreMatrix_def (F : ℝ → ℝ → ℂ) (M : ℕ) :
    prinLegendreMatrix F M = Matrix.of fun k l ↦ bivariateLegendreCoeff F k.val l.val := (rfl)

@[simp, grind =] theorem prinLegendreMatrix_apply (F : ℝ → ℝ → ℂ) (M : ℕ) (k l : Fin M) :
    prinLegendreMatrix F M k l = bivariateLegendreCoeff F k.val l.val := (rfl)

/-- Finite bivariate orthonormal Legendre expansion
`p(t)ᵀ A p(s) = ∑_{k, l < M} A_{k, l} p_k(t) p_l(s)` associated to a coefficient matrix
`A : Matrix (Fin M) (Fin M) ℂ`. -/
def bivariateLegendreApprox {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (t s : ℝ) : ℂ :=
  dotProduct (legendreEvalVec M t) (A.mulVec (legendreEvalVec M s))

/-- Definitional expansion of `Polynomial.bivariateLegendreApprox`. -/
theorem bivariateLegendreApprox_def {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    bivariateLegendreApprox A =
      fun t s ↦ dotProduct (legendreEvalVec M t) (A.mulVec (legendreEvalVec M s)) := (rfl)

/-- Pointwise bilinear form expression for `Polynomial.bivariateLegendreApprox`. -/
theorem bivariateLegendreApprox_apply {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (t s : ℝ) :
    bivariateLegendreApprox A t s =
      dotProduct (legendreEvalVec M t) (A.mulVec (legendreEvalVec M s)) := (rfl)

/-- Double-sum expansion of `bivariateLegendreApprox A t s` in the orthonormal Legendre tensor
basis `p_k(t) p_l(s)`. -/
theorem bivariateLegendreApprox_eq_sum {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (t s : ℝ) :
    bivariateLegendreApprox A t s =
      ∑ k : Fin M, ∑ l : Fin M,
        A k l * (((orthonormalLegendre k.val).eval t : ℝ) : ℂ) *
          (((orthonormalLegendre l.val).eval s : ℝ) : ℂ) := by
  simp only [bivariateLegendreApprox_apply, dotProduct, Matrix.mulVec, legendreEvalVec_apply,
    mul_sum]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring

/-- Exact bivariate Legendre coefficients of `bivariateLegendreApprox A` for all `(k, l) : ℕ × ℕ`.
-/
theorem bivariateLegendreCoeff_bivariateLegendreApprox {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (k l : ℕ) :
    bivariateLegendreCoeff (bivariateLegendreApprox A) k l =
      if hk : k < M then if hl : l < M then A ⟨k, hk⟩ ⟨l, hl⟩ else 0 else 0 := by
  let a : Fin M → Fin M → ℂ := fun i j ↦ A i j
  have hsep : ∀ τ ρ : ℝ,
      bivariateLegendreApprox A τ ρ * (((orthonormalLegendre k).eval τ : ℝ) : ℂ) *
          (((orthonormalLegendre l).eval ρ : ℝ) : ℂ) =
        ∑ i : Fin M, ∑ j : Fin M, (a i j * (((orthonormalLegendre i.val).eval τ : ℝ) : ℂ) *
            (((orthonormalLegendre k).eval τ : ℝ) : ℂ)) *
          ((((orthonormalLegendre j.val).eval ρ : ℝ) : ℂ) *
            (((orthonormalLegendre l).eval ρ : ℝ) : ℂ)) := fun τ ρ ↦ by
    rw [bivariateLegendreApprox_eq_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_mul, sum_mul]; refine sum_congr rfl fun j _ ↦ by dsimp [a]; ring
  have hinner : ∀ τ : ℝ,
      (∫ ρ in (-1 : ℝ)..1,
          bivariateLegendreApprox A τ ρ * (((orthonormalLegendre k).eval τ : ℝ) : ℂ) *
            (((orthonormalLegendre l).eval ρ : ℝ) : ℂ)) =
        ∑ i : Fin M, ∑ j : Fin M, (a i j * (if j.val = l then (1 : ℂ) else 0)) *
          ((((orthonormalLegendre i.val).eval τ : ℝ) : ℂ) *
            (((orthonormalLegendre k).eval τ : ℝ) : ℂ)) := fun τ ↦ by
    simp_rw [hsep τ]
    rw [intervalIntegral.integral_finsetSum]
    · refine sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine sum_congr rfl fun j _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, integral_ofReal_orthonormalLegendre_mul]; ring
      · intro j _
        exact (((continuous_ofReal_eval_orthonormalLegendre j.val).mul
          (continuous_ofReal_eval_orthonormalLegendre l)).const_mul _).intervalIntegrable (-1) 1
    · intro i _
      exact (continuous_finsetSum univ fun j _ ↦
        (((continuous_ofReal_eval_orthonormalLegendre j.val).mul
          (continuous_ofReal_eval_orthonormalLegendre l)).const_mul _)).intervalIntegrable (-1) 1
  rw [bivariateLegendreCoeff_apply]
  simp_rw [hinner]
  rw [intervalIntegral.integral_finsetSum]
  · have hout : ∀ i : Fin M,
        (∫ τ in (-1 : ℝ)..1, ∑ j : Fin M, (a i j * (if j.val = l then (1 : ℂ) else 0)) *
            ((((orthonormalLegendre i.val).eval τ : ℝ) : ℂ) *
              (((orthonormalLegendre k).eval τ : ℝ) : ℂ))) =
          ∑ j : Fin M, a i j * (if i.val = k then 1 else 0) * (if j.val = l then 1 else 0) :=
      fun i ↦ by
        rw [intervalIntegral.integral_finsetSum]
        · refine sum_congr rfl fun j _ ↦ ?_
          rw [intervalIntegral.integral_const_mul, integral_ofReal_orthonormalLegendre_mul]; ring
        · intro j _
          exact (((continuous_ofReal_eval_orthonormalLegendre i.val).mul
            (continuous_ofReal_eval_orthonormalLegendre k)).const_mul _).intervalIntegrable (-1) 1
    simp_rw [hout]
    dsimp only [a]
    split_ifs with hk hl
    · rw [sum_eq_single ⟨k, hk⟩ (fun i _ hik ↦ sum_eq_zero fun j _ ↦ by
          have hv : i.val ≠ k := fun h ↦ hik (Fin.ext h); simp [hv])
        (fun hnot ↦ (hnot (mem_univ _)).elim)]
      rw [sum_eq_single ⟨l, hl⟩ (fun j _ hjl ↦ by
          have hv : j.val ≠ l := fun h ↦ hjl (Fin.ext h); simp [hv])
        (fun hnot ↦ (hnot (mem_univ _)).elim)]
      simp
    · refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
      have hv : j.val ≠ l := fun h ↦ hl (h ▸ j.isLt); simp [hv]
    · refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
      have hv : i.val ≠ k := fun h ↦ hk (h ▸ i.isLt); simp [hv]
  · intro i _
    exact (continuous_finsetSum univ fun j _ ↦
      (((continuous_ofReal_eval_orthonormalLegendre i.val).mul
        (continuous_ofReal_eval_orthonormalLegendre k)).const_mul _)).intervalIntegrable (-1) 1

/-- **Exact coefficient recovery**: the leading `M × M` principal Legendre matrix of
`bivariateLegendreApprox A` recovers `A` identically. -/
@[simp] theorem prinLegendreMatrix_bivariateLegendreApprox {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    prinLegendreMatrix (bivariateLegendreApprox A) M = A := by
  ext k l
  simp [prinLegendreMatrix_apply, bivariateLegendreCoeff_bivariateLegendreApprox, k.isLt, l.isLt]

end BivariateExpansion

/-! ### 3. Basis Coefficient Matrices `B^{(d)}`, Triple-Product Formula, and Bandedness -/

section BasisCoeffMatrices

/-- Literal expression printed on the right-hand side of the triple orthonormal Legendre integral
formula in the source preprint (with prefactor `2(2a + 1)(2b + 1)(2c + 1) / (√8 (a + b + c))`
instead of `2√((2a + 1)(2b + 1)(2c + 1)) / (√8 (a + b + c + 1))`). -/
def printedLegendreTripleFormula (a b c : ℕ) : ℝ :=
  if Odd (a + b + c) ∨ (a + b + c) / 2 < max a (max b c) ∨ (a : ℤ) < |(b : ℤ) - c| then 0
  else
    let s := (a + b + c) / 2
    2 * (2 * (a : ℝ) + 1) * (2 * (b : ℝ) + 1) * (2 * (c : ℝ) + 1) /
      (Real.sqrt 8 * ((a : ℝ) + b + c)) *
      ((2 * (s - a)).choose (s - a) : ℝ) * ((2 * (s - b)).choose (s - b) : ℝ) *
      ((2 * (s - c)).choose (s - c) : ℝ) * ((2 * s).choose s : ℝ)⁻¹

/-- Definitional expansion of `Polynomial.printedLegendreTripleFormula`. -/
theorem printedLegendreTripleFormula_def (a b c : ℕ) :
    printedLegendreTripleFormula a b c =
      if Odd (a + b + c) ∨ (a + b + c) / 2 < max a (max b c) ∨ (a : ℤ) < |(b : ℤ) - c| then 0
      else
        let s := (a + b + c) / 2
        2 * (2 * (a : ℝ) + 1) * (2 * (b : ℝ) + 1) * (2 * (c : ℝ) + 1) /
          (Real.sqrt 8 * ((a : ℝ) + b + c)) *
          ((2 * (s - a)).choose (s - a) : ℝ) * ((2 * (s - b)).choose (s - b) : ℝ) *
          ((2 * (s - c)).choose (s - c) : ℝ) * ((2 * s).choose s : ℝ)⁻¹ := (rfl)

/-- At `(a, b, c) = (0, 0, 0)`, the denominator `√8 (a + b + c)` of
`printedLegendreTripleFormula` vanishes, disagreeing with
`orthonormalLegendreTriple 0 0 0 = 1 / √2`. -/
theorem printedLegendreTripleFormula_zero_zero_zero_ne :
    printedLegendreTripleFormula 0 0 0 ≠ orthonormalLegendreTriple 0 0 0 := by
  rw [printedLegendreTripleFormula_def, ite_eq_right (by decide),
    orthonormalLegendreTriple_zero_zero_zero]
  dsimp only; norm_num; positivity

/-- At `(a, b, c) = (1, 1, 0)` (where `a + b + c = 2 > 0` has nonzero denominator),
`printedLegendreTripleFormula 1 1 0` evaluates to `9 / (2 * √2)`. -/
theorem printedLegendreTripleFormula_one_one_zero :
    printedLegendreTripleFormula 1 1 0 = 9 / (2 * Real.sqrt 2) := by
  rw [printedLegendreTripleFormula_def, ite_eq_right (by decide)]
  dsimp only
  have hc0 : Nat.choose (2 * ((1 + 1 + 0) / 2 - 1)) ((1 + 1 + 0) / 2 - 1) = 1 := by decide
  have hc1 : Nat.choose (2 * ((1 + 1 + 0) / 2)) ((1 + 1 + 0) / 2) = 2 := by decide
  rw [Nat.sub_zero, hc0, hc1]
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq zero_le_two]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  norm_num [h8]; field_simp [h2]; ring

/-- Non-degenerate discrepancy witness at `(1, 1, 0)` (`a + b + c = 2 > 0`):
`printedLegendreTripleFormula 1 1 0 = 9 / (2 √2)` differs from the true triple integral
`orthonormalLegendreTriple 1 1 0 = 1 / √2`. -/
theorem printedLegendreTripleFormula_one_one_zero_ne :
    printedLegendreTripleFormula 1 1 0 ≠ orthonormalLegendreTriple 1 1 0 := by
  rw [printedLegendreTripleFormula_one_one_zero, orthonormalLegendreTriple_one_one_zero]
  intro h
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [h2] at h; linarith

private lemma intervalIntegral_heaviside_mul_of_mem_Icc {τ : ℝ} (hτ : τ ∈ Icc (-1 : ℝ) 1)
    (g : ℝ → ℝ) :
    (∫ ρ in (-1 : ℝ)..1, (if ρ ≤ τ then (1 : ℝ) else 0) * g ρ) = ∫ ρ in (-1 : ℝ)..τ, g ρ := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le hτ.1]
  have hind : (fun ρ : ℝ ↦ (if ρ ≤ τ then (1 : ℝ) else 0) * g ρ) = (Set.Iic τ).indicator g := by
    ext ρ; by_cases hρ : ρ ≤ τ <;> simp [hρ]
  have hset : Set.Iic τ ∩ Ioc (-1 : ℝ) 1 = Ioc (-1 : ℝ) τ := by
    ext ρ; simp only [mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hτ.2⟩⟩
  rw [hind, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, hset]

/-- Basis expansion coefficient `b_{k, l}^{(d)}` of `p_d(t) Θ(t - s)` in the orthonormal Legendre
tensor basis `p_k(t) p_l(s)` on `[-1, 1]²`:
`b_{k, l}^{(d)} = ∫_{-1}^1 p_d(τ) p_k(τ) (∫_{-1}^τ p_l(ρ) dρ) dτ`. -/
def legendreThetaBasisCoeff (d k l : ℕ) : ℝ :=
  ∫ τ in (-1 : ℝ)..1,
    (orthonormalLegendre d).eval τ * (orthonormalLegendre k).eval τ *
      (∫ ρ in (-1 : ℝ)..τ, (orthonormalLegendre l).eval ρ)

/-- Definitional expansion of `Polynomial.legendreThetaBasisCoeff`. -/
theorem legendreThetaBasisCoeff_def (d k l : ℕ) :
    legendreThetaBasisCoeff d k l =
      ∫ τ in (-1 : ℝ)..1,
        (orthonormalLegendre d).eval τ * (orthonormalLegendre k).eval τ *
          (∫ ρ in (-1 : ℝ)..τ, (orthonormalLegendre l).eval ρ) := (rfl)

/-- Double-integral representation of `legendreThetaBasisCoeff d k l` against the Heaviside step
kernel `if ρ ≤ τ then 1 else 0` on `[-1, 1] × [-1, 1]`. -/
theorem legendreThetaBasisCoeff_eq_bivariate (d k l : ℕ) :
    (legendreThetaBasisCoeff d k l : ℂ) =
      ∫ τ in (-1 : ℝ)..1, ∫ ρ in (-1 : ℝ)..1,
        (((orthonormalLegendre d).eval τ : ℝ) : ℂ) * (if ρ ≤ τ then 1 else 0) *
          (((orthonormalLegendre k).eval τ : ℝ) : ℂ) *
          (((orthonormalLegendre l).eval ρ : ℝ) : ℂ) := by
  rw [legendreThetaBasisCoeff_def, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ
  have hfun : (fun ρ : ℝ ↦
        (((orthonormalLegendre d).eval τ : ℝ) : ℂ) * (if ρ ≤ τ then (1 : ℂ) else 0) *
          (((orthonormalLegendre k).eval τ : ℝ) : ℂ) *
          (((orthonormalLegendre l).eval ρ : ℝ) : ℂ)) =
      fun ρ : ℝ ↦
        (((orthonormalLegendre d).eval τ * (orthonormalLegendre k).eval τ : ℝ) : ℂ) *
          (((if ρ ≤ τ then (1 : ℝ) else 0) * (orthonormalLegendre l).eval ρ : ℝ) : ℂ) := by
    ext ρ; by_cases hρ : ρ ≤ τ <;> simp [hρ]
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral_heaviside_mul_of_mem_Icc hτ]
  push_cast; rfl

/-- Identification of `(legendreThetaBasisCoeff d k l : ℂ)` with `bivariateLegendreCoeff` applied
to `(τ, ρ) ↦ p_d(τ) Θ(τ - ρ)`. -/
theorem ofReal_legendreThetaBasisCoeff_eq_bivariateLegendreCoeff (d k l : ℕ) :
    (legendreThetaBasisCoeff d k l : ℂ) =
      bivariateLegendreCoeff
        (fun τ ρ ↦ (((orthonormalLegendre d).eval τ : ℝ) : ℂ) * (if ρ ≤ τ then 1 else 0)) k l := by
  rw [bivariateLegendreCoeff_apply, legendreThetaBasisCoeff_eq_bivariate]

private lemma intervalIntegrable_orthonormalLegendre_triple (d k m : ℕ) :
    IntervalIntegrable
      (fun τ : ℝ ↦ (orthonormalLegendre d).eval τ * (orthonormalLegendre k).eval τ *
        (orthonormalLegendre m).eval τ) volume (-1) 1 :=
  (((orthonormalLegendre d).continuous.mul (orthonormalLegendre k).continuous).mul
    (orthonormalLegendre m).continuous).intervalIntegrable (-1) 1

/-- **Analytic formula for `b_{k, l}^{(d)}` when `0 < l`**: expresses
`legendreThetaBasisCoeff d k l` as a two-term linear combination of orthonormal Legendre triple
integrals `𝒫_{d, k, l + 1}` and `𝒫_{d, k, l - 1}`. -/
theorem legendreThetaBasisCoeff_of_pos (d k : ℕ) {l : ℕ} (hl : 0 < l) :
    legendreThetaBasisCoeff d k l =
      1 / Real.sqrt (2 * (l : ℝ) + 1) *
        (1 / Real.sqrt (2 * (l : ℝ) + 3) * orthonormalLegendreTriple d k (l + 1) -
          1 / Real.sqrt (2 * (l : ℝ) - 1) * orthonormalLegendreTriple d k (l - 1)) := by
  rw [legendreThetaBasisCoeff_def]
  have hfun : (fun τ : ℝ ↦
        (orthonormalLegendre d).eval τ * (orthonormalLegendre k).eval τ *
          (∫ ρ in (-1 : ℝ)..τ, (orthonormalLegendre l).eval ρ)) =
      fun τ : ℝ ↦
        (1 / Real.sqrt (2 * (l : ℝ) + 1) * (1 / Real.sqrt (2 * (l : ℝ) + 3))) *
          ((orthonormalLegendre d).eval τ * (orthonormalLegendre k).eval τ *
            (orthonormalLegendre (l + 1)).eval τ) -
        (1 / Real.sqrt (2 * (l : ℝ) + 1) * (1 / Real.sqrt (2 * (l : ℝ) - 1))) *
          ((orthonormalLegendre d).eval τ * (orthonormalLegendre k).eval τ *
            (orthonormalLegendre (l - 1)).eval τ) := by
    ext τ; rw [integral_orthonormalLegendre_of_pos hl τ]; ring
  rw [hfun, intervalIntegral.integral_sub
      ((intervalIntegrable_orthonormalLegendre_triple d k (l + 1)).const_mul _)
      ((intervalIntegrable_orthonormalLegendre_triple d k (l - 1)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← orthonormalLegendreTriple_def, ← orthonormalLegendreTriple_def]
  ring

/-- **Analytic formula for `b_{k, 0}^{(d)}` (`l = 0` branch)**: expresses
`legendreThetaBasisCoeff d k 0` as `(1 / √3) 𝒫_{d, k, 1} + 𝒫_{d, k, 0}`. -/
theorem legendreThetaBasisCoeff_zero (d k : ℕ) :
    legendreThetaBasisCoeff d k 0 =
      1 / Real.sqrt 3 * orthonormalLegendreTriple d k 1 + orthonormalLegendreTriple d k 0 := by
  rw [legendreThetaBasisCoeff_def]
  have hfun : (fun τ : ℝ ↦
        (orthonormalLegendre d).eval τ * (orthonormalLegendre k).eval τ *
          (∫ ρ in (-1 : ℝ)..τ, (orthonormalLegendre 0).eval ρ)) =
      fun τ : ℝ ↦
        (1 / Real.sqrt 3) * ((orthonormalLegendre d).eval τ * (orthonormalLegendre k).eval τ *
          (orthonormalLegendre 1).eval τ) +
        ((orthonormalLegendre d).eval τ * (orthonormalLegendre k).eval τ *
          (orthonormalLegendre 0).eval τ) := by
    ext τ; rw [integral_orthonormalLegendre_zero τ]; ring
  rw [hfun, intervalIntegral.integral_add
      ((intervalIntegrable_orthonormalLegendre_triple d k 1).const_mul _)
      (intervalIntegrable_orthonormalLegendre_triple d k 0),
    intervalIntegral.integral_const_mul, ← orthonormalLegendreTriple_def,
    ← orthonormalLegendreTriple_def]

/-- Benchmark evaluation `b_{0, 0}^{(0)} = 1 / √2`. -/
theorem legendreThetaBasisCoeff_zero_zero_zero :
    legendreThetaBasisCoeff 0 0 0 = 1 / Real.sqrt 2 := by
  rw [legendreThetaBasisCoeff_zero, orthonormalLegendreTriple_eq_zero_of_odd ⟨0, rfl⟩, mul_zero,
    zero_add, orthonormalLegendreTriple_zero_zero_zero]

/-- Discrepancy witness for the `l = 0` branch: omitting the `+ 𝒫_{d, k, 0}` shift term (or
substituting `p_{-1} := 0` into the `l > 0` formula) gives `(1 / √3) 𝒫_{0, 0, 1} = 0`, which
differs from `legendreThetaBasisCoeff 0 0 0 = 1 / √2`. -/
theorem one_div_sqrt_three_mul_triple_zero_zero_one_ne_basisCoeff :
    1 / Real.sqrt 3 * orthonormalLegendreTriple 0 0 1 ≠ legendreThetaBasisCoeff 0 0 0 := by
  rw [orthonormalLegendreTriple_eq_zero_of_odd ⟨0, rfl⟩, mul_zero,
    legendreThetaBasisCoeff_zero_zero_zero]
  positivity

/-- Bandedness selection rule (integer distance form): `legendreThetaBasisCoeff d k l = 0` whenever
`|(k : ℤ) - (l : ℤ)| > d + 1`. -/
theorem legendreThetaBasisCoeff_eq_zero_of_gt_abs_sub {d k l : ℕ}
    (h : (d + 1 : ℤ) < |(k : ℤ) - (l : ℤ)|) :
    legendreThetaBasisCoeff d k l = 0 := by
  rcases eq_or_ne l 0 with rfl | hl0
  · rw [legendreThetaBasisCoeff_zero]
    have hk : d + 1 < k := by
      simp only [Nat.cast_zero, sub_zero, abs_of_nonneg (Int.natCast_nonneg k)] at h; omega
    have h1 : (d : ℤ) < |(k : ℤ) - (1 : ℕ)| := by rw [Nat.cast_one, abs_of_nonneg (by omega)]; omega
    have h0 : (d : ℤ) < |(k : ℤ) - (0 : ℕ)| := by
      rw [Nat.cast_zero, sub_zero, abs_of_nonneg (by omega)]; omega
    rw [orthonormalLegendreTriple_eq_zero_of_gt_dist h1,
      orthonormalLegendreTriple_eq_zero_of_gt_dist h0, mul_zero, add_zero]
  · have hl : 0 < l := Nat.pos_of_ne_zero hl0
    rw [legendreThetaBasisCoeff_of_pos d k hl]
    have hp : (d : ℤ) < |(k : ℤ) - ((l + 1 : ℕ) : ℤ)| := by
      push_cast; rcases le_or_gt l k with hlk | hkl
      · rw [abs_of_nonneg (by omega)] at h; rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_neg (by omega)] at h; rw [abs_of_neg (by omega)]; omega
    have hm : (d : ℤ) < |(k : ℤ) - ((l - 1 : ℕ) : ℤ)| := by
      rw [Nat.cast_sub hl, Nat.cast_one]; rcases le_or_gt l k with hlk | hkl
      · rw [abs_of_nonneg (by omega)] at h; rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_neg (by omega)] at h; rw [abs_of_neg (by omega)]; omega
    rw [orthonormalLegendreTriple_eq_zero_of_gt_dist hp,
      orthonormalLegendreTriple_eq_zero_of_gt_dist hm, mul_zero, mul_zero, sub_zero, mul_zero]

/-- Bandedness selection rule (`Nat.dist` form): `legendreThetaBasisCoeff d k l = 0` whenever
`d + 1 < Nat.dist k l`. -/
theorem legendreThetaBasisCoeff_eq_zero_of_gt_dist {d k l : ℕ} (h : d + 1 < Nat.dist k l) :
    legendreThetaBasisCoeff d k l = 0 := by
  refine legendreThetaBasisCoeff_eq_zero_of_gt_abs_sub ?_
  rw [Nat.dist_eq_max_sub_min] at h
  rcases le_or_gt l k with hlk | hkl
  · rw [abs_of_nonneg (by omega)]; omega
  · rw [abs_of_neg (by omega)]; omega

/-- Leading `M × M` principal basis coefficient matrix `B^{(d)}_M` with entries
`(b_{k, l}^{(d)} : ℂ)` for `k, l < M`. -/
def legendreBasisMatrix (d M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun k l ↦ (legendreThetaBasisCoeff d k.val l.val : ℂ)

/-- Definitional expansion of `Polynomial.legendreBasisMatrix`. -/
theorem legendreBasisMatrix_def (d M : ℕ) :
    legendreBasisMatrix d M = Matrix.of fun k l ↦ (legendreThetaBasisCoeff d k.val l.val : ℂ) :=
  (rfl)

@[simp, grind =] theorem legendreBasisMatrix_apply (d M : ℕ) (k l : Fin M) :
    legendreBasisMatrix d M k l = (legendreThetaBasisCoeff d k.val l.val : ℂ) := (rfl)

/-- `legendreBasisMatrix d M` equals the `M × M` principal Legendre matrix of `p_d(t) Θ(t - s)`. -/
theorem legendreBasisMatrix_eq_prinLegendreMatrix (d M : ℕ) :
    legendreBasisMatrix d M =
      prinLegendreMatrix
        (fun t s ↦ (((orthonormalLegendre d).eval t : ℝ) : ℂ) * (if s ≤ t then 1 else 0)) M := by
  ext k l
  rw [legendreBasisMatrix_apply, prinLegendreMatrix_apply,
    ofReal_legendreThetaBasisCoeff_eq_bivariateLegendreCoeff]

/-- **Bandedness of `B^{(d)}_M`**: `legendreBasisMatrix d M` has lower and upper bandwidth
`d + 1`. -/
theorem isBanded_legendreBasisMatrix (d M : ℕ) :
    (legendreBasisMatrix d M).IsBanded (d + 1) (d + 1) := by
  rw [Matrix.isBanded_self_iff_natDist]
  intro k l hdist
  rw [legendreBasisMatrix_apply, legendreThetaBasisCoeff_eq_zero_of_gt_dist hdist,
    Complex.ofReal_zero]

private lemma sqrt_two_mul_orthonormalLegendreTriple_zero_left (k m : ℕ) :
    Real.sqrt 2 * orthonormalLegendreTriple 0 k m = if k = m then 1 else 0 := by
  rw [orthonormalLegendreTriple_def]
  have hfun : (fun ρ : ℝ ↦
        (orthonormalLegendre 0).eval ρ * (orthonormalLegendre k).eval ρ *
          (orthonormalLegendre m).eval ρ) =
      fun ρ : ℝ ↦
        (1 / Real.sqrt 2) * ((orthonormalLegendre k).eval ρ * (orthonormalLegendre m).eval ρ) := by
    ext ρ; rw [eval_orthonormalLegendre_zero]; ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_orthonormalLegendre_mul]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  split_ifs
  · field_simp [h2]
  · simp

/-- Leading `M × M` principal Legendre coefficient matrix `H_M` of the Heaviside step kernel
`Θ(t - s) = if s ≤ t then 1 else 0`. -/
def heavisideLegendreMatrix (M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  prinLegendreMatrix (fun t s ↦ if s ≤ t then 1 else 0) M

/-- Definitional expansion of `Polynomial.heavisideLegendreMatrix`. -/
theorem heavisideLegendreMatrix_def (M : ℕ) :
    heavisideLegendreMatrix M = prinLegendreMatrix (fun t s ↦ if s ≤ t then 1 else 0) M := (rfl)

/-- Since `p_0(t) = 1 / √2`, the Heaviside Legendre matrix satisfies `H_M = √2 • B^{(0)}_M`. -/
theorem heavisideLegendreMatrix_eq_sqrt_two_smul (M : ℕ) :
    heavisideLegendreMatrix M = (Real.sqrt 2 : ℂ) • legendreBasisMatrix 0 M := by
  ext k l
  rw [heavisideLegendreMatrix_def, prinLegendreMatrix_apply, Matrix.smul_apply,
    legendreBasisMatrix_apply, smul_eq_mul,
    ofReal_legendreThetaBasisCoeff_eq_bivariateLegendreCoeff, ← bivariateLegendreCoeff_smul]
  congr 1; ext τ ρ
  rw [eval_orthonormalLegendre_zero]
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  push_cast; field_simp [h2]

/-- **Closed-form entries of the Heaviside Legendre matrix `H_M`**: column `0` has `(0, 0)`-entry
`1` and `(1, 0)`-entry `1 / √3`, while every column `l > 0` has subdiagonal `(l + 1, l)`-entry
`1 / √((2l + 1)(2l + 3))` and superdiagonal `(l - 1, l)`-entry `-1 / √((2l + 1)(2l - 1))`. -/
theorem heavisideLegendreMatrix_apply (M : ℕ) (k l : Fin M) :
    heavisideLegendreMatrix M k l =
      if l.val = 0 then
        if k.val = 0 then 1
        else if k.val = 1 then (1 / Real.sqrt 3 : ℂ)
        else 0
      else
        if k.val = l.val + 1 then
          (1 / Real.sqrt ((2 * (l.val : ℝ) + 1) * (2 * (l.val : ℝ) + 3)) : ℂ)
        else if k.val + 1 = l.val then
          -(1 / Real.sqrt ((2 * (l.val : ℝ) + 1) * (2 * (l.val : ℝ) - 1)) : ℂ)
        else 0 := by
  rw [heavisideLegendreMatrix_eq_sqrt_two_smul, Matrix.smul_apply, legendreBasisMatrix_apply,
    smul_eq_mul, ← Complex.ofReal_mul]
  by_cases hl0 : l.val = 0
  · rw [ite_eq_left hl0, hl0, legendreThetaBasisCoeff_zero]
    have hcalc : Real.sqrt 2 *
          (1 / Real.sqrt 3 * orthonormalLegendreTriple 0 k.val 1 +
            orthonormalLegendreTriple 0 k.val 0) =
        1 / Real.sqrt 3 * (Real.sqrt 2 * orthonormalLegendreTriple 0 k.val 1) +
          Real.sqrt 2 * orthonormalLegendreTriple 0 k.val 0 := by ring
    rw [hcalc, sqrt_two_mul_orthonormalLegendreTriple_zero_left,
      sqrt_two_mul_orthonormalLegendreTriple_zero_left]
    by_cases hk0 : k.val = 0
    · simp [hk0]
    · by_cases hk1 : k.val = 1 <;> simp [hk0, hk1]
  · rw [ite_eq_right hl0]
    have hl : 0 < l.val := Nat.pos_of_ne_zero hl0
    have hl1 : (1 : ℝ) ≤ (l.val : ℝ) := by exact_mod_cast hl
    have hp1 : (0 : ℝ) ≤ 2 * (l.val : ℝ) + 1 := by linarith
    rw [legendreThetaBasisCoeff_of_pos 0 k.val hl]
    have hcalc : Real.sqrt 2 *
          (1 / Real.sqrt (2 * (l.val : ℝ) + 1) *
            (1 / Real.sqrt (2 * (l.val : ℝ) + 3) *
                orthonormalLegendreTriple 0 k.val (l.val + 1) -
              1 / Real.sqrt (2 * (l.val : ℝ) - 1) *
                orthonormalLegendreTriple 0 k.val (l.val - 1))) =
        1 / Real.sqrt ((2 * (l.val : ℝ) + 1) * (2 * (l.val : ℝ) + 3)) *
            (Real.sqrt 2 * orthonormalLegendreTriple 0 k.val (l.val + 1)) -
          1 / Real.sqrt ((2 * (l.val : ℝ) + 1) * (2 * (l.val : ℝ) - 1)) *
            (Real.sqrt 2 * orthonormalLegendreTriple 0 k.val (l.val - 1)) := by
      rw [Real.sqrt_mul hp1, Real.sqrt_mul hp1]; ring
    rw [hcalc, sqrt_two_mul_orthonormalLegendreTriple_zero_left,
      sqrt_two_mul_orthonormalLegendreTriple_zero_left]
    by_cases hsub : k.val = l.val + 1
    · have hsup : ¬ k.val = l.val - 1 := by omega
      nth_rw 2 [ite_eq_left hsub]
      rw [ite_eq_left hsub, ite_eq_right hsup]; push_cast; ring
    · nth_rw 2 [ite_eq_right hsub]
      rw [ite_eq_right hsub]
      by_cases hsup' : k.val + 1 = l.val
      · rw [ite_eq_left hsup', ite_eq_left (by omega : k.val = l.val - 1)]; push_cast; ring
      · rw [ite_eq_right hsup', ite_eq_right (by omega : ¬ k.val = l.val - 1)]; push_cast; ring

/-- Entry formula for column `0` (`l.val = 0`) of `heavisideLegendreMatrix M`. -/
theorem heavisideLegendreMatrix_apply_of_eq_zero {M : ℕ} (k : Fin M) {l : Fin M}
    (hl : l.val = 0) :
    heavisideLegendreMatrix M k l =
      if k.val = 0 then 1 else if k.val = 1 then (1 / Real.sqrt 3 : ℂ) else 0 := by
  rw [heavisideLegendreMatrix_apply, ite_eq_left hl]

/-- Entry formula for positive columns (`0 < l.val`) of `heavisideLegendreMatrix M`. -/
theorem heavisideLegendreMatrix_apply_of_pos {M : ℕ} (k : Fin M) {l : Fin M} (hl : 0 < l.val) :
    heavisideLegendreMatrix M k l =
      if k.val = l.val + 1 then
        (1 / Real.sqrt ((2 * (l.val : ℝ) + 1) * (2 * (l.val : ℝ) + 3)) : ℂ)
      else if k.val + 1 = l.val then
        -(1 / Real.sqrt ((2 * (l.val : ℝ) + 1) * (2 * (l.val : ℝ) - 1)) : ℂ)
      else 0 := by
  rw [heavisideLegendreMatrix_apply, ite_eq_right hl.ne']

/-- **Tridiagonality of `H_M`**: `heavisideLegendreMatrix M` is `(1, 1)`-banded. -/
theorem isBanded_heavisideLegendreMatrix (M : ℕ) :
    (heavisideLegendreMatrix M).IsBanded 1 1 := by
  rw [heavisideLegendreMatrix_eq_sqrt_two_smul]
  exact (isBanded_legendreBasisMatrix 0 M).smul _

/-- **Exact telescoping of `H_M` on `p(-1)`**: for every row `k : Fin M` with `k.val + 1 < M`,
`H_M p(-1)` equals `√2` at `k = 0` and `0` for `1 ≤ k < M - 1` (reproducing the exact Legendre
coefficients of the constant solution `u(t) = 1` in all interior rows). -/
theorem heavisideLegendreMatrix_mulVec_legendreEvalVec_neg_one {M : ℕ} {k : Fin M}
    (hk : k.val + 1 < M) :
    (heavisideLegendreMatrix M).mulVec (legendreEvalVec M (-1)) k =
      if k.val = 0 then (Real.sqrt 2 : ℂ) else 0 := by
  rw [Matrix.mulVec, dotProduct]
  by_cases hk0 : k.val = 0
  · rw [ite_eq_left hk0]
    let l0 : Fin M := ⟨0, by omega⟩
    let l1 : Fin M := ⟨1, by omega⟩
    have hl01 : l0 ≠ l1 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [l0, l1] at hv; omega
    rw [← add_sum_erase _ _ (mem_univ l0),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨hl01.symm, mem_univ l1⟩),
      sum_eq_zero fun l hl ↦ by
        have hne1 : l.val ≠ 1 := fun h ↦ (mem_erase.mp hl).1 (Fin.ext h)
        have hne0 : l.val ≠ 0 := fun h ↦ (mem_erase.mp (mem_erase.mp hl).2).1 (Fin.ext h)
        rw [heavisideLegendreMatrix_apply_of_pos k (Nat.pos_of_ne_zero hne0)]
        simp [show k.val ≠ l.val + 1 by omega, show k.val + 1 ≠ l.val by omega],
      add_zero]
    rw [heavisideLegendreMatrix_apply_of_eq_zero k rfl, ite_eq_left hk0,
      heavisideLegendreMatrix_apply_of_pos k (show 0 < l1.val by dsimp [l1]; omega),
      ite_eq_right (show k.val ≠ l1.val + 1 by dsimp [l1]; omega),
      ite_eq_left (show k.val + 1 = l1.val by dsimp [l1]; omega),
      legendreEvalVec_neg_one, legendreEvalVec_neg_one]
    dsimp only [l0, l1]
    rw [pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, mul_zero, zero_add,
      Real.sqrt_div zero_le_one, Real.sqrt_one,
      show Real.sqrt ((2 * (1 : ℝ) + 1) * (2 * (1 : ℝ) - 1)) = Real.sqrt 3 by norm_num,
      show Real.sqrt ((2 * (1 : ℝ) + 1) / 2) = Real.sqrt 3 / Real.sqrt 2 by
        rw [show (2 * (1 : ℝ) + 1) / 2 = 3 / 2 by norm_num, Real.sqrt_div (by norm_num)]]
    have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
    have hs3c : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hs2c : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast; field_simp [hs3c, hs2c]; linear_combination -hsq2
  · rw [ite_eq_right hk0]
    have hkpos : 1 ≤ k.val := Nat.pos_of_ne_zero hk0
    let lm : Fin M := ⟨k.val - 1, by omega⟩
    let lp : Fin M := ⟨k.val + 1, hk⟩
    have hne_mp : lm ≠ lp := fun h ↦ by have hv := congrArg Fin.val h; dsimp [lm, lp] at hv; omega
    rw [← add_sum_erase _ _ (mem_univ lm),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨hne_mp.symm, mem_univ lp⟩),
      sum_eq_zero fun l hl ↦ by
        have hnelp : l.val ≠ k.val + 1 := fun h ↦ (mem_erase.mp hl).1 (Fin.ext h)
        have hnelm : l.val ≠ k.val - 1 := fun h ↦ (mem_erase.mp (mem_erase.mp hl).2).1 (Fin.ext h)
        by_cases hl0 : l.val = 0
        · rw [heavisideLegendreMatrix_apply_of_eq_zero k hl0]
          simp [hk0, show k.val ≠ 1 by omega]
        · rw [heavisideLegendreMatrix_apply_of_pos k (Nat.pos_of_ne_zero hl0)]
          simp [show k.val ≠ l.val + 1 by omega, show k.val + 1 ≠ l.val by omega],
      add_zero]
    have hH_lm : heavisideLegendreMatrix M k lm =
        (1 / Real.sqrt ((2 * (k.val : ℝ) - 1) * (2 * (k.val : ℝ) + 1)) : ℂ) := by
      by_cases hlm0 : lm.val = 0
      · rw [heavisideLegendreMatrix_apply_of_eq_zero k hlm0]
        simp only [show k.val = 1 by dsimp [lm] at hlm0; omega, Nat.one_ne_zero, ↓reduceIte,
          Nat.cast_one]; norm_num
      · rw [heavisideLegendreMatrix_apply_of_pos k (Nat.pos_of_ne_zero hlm0),
          ite_eq_left (show k.val = lm.val + 1 by dsimp [lm]; omega)]
        dsimp only [lm]; rw [Nat.cast_sub hkpos, Nat.cast_one]
        ring_nf
    have hH_lp : heavisideLegendreMatrix M k lp =
        -(1 / Real.sqrt ((2 * (k.val : ℝ) + 3) * (2 * (k.val : ℝ) + 1)) : ℂ) := by
      rw [heavisideLegendreMatrix_apply_of_pos k (show 0 < lp.val by dsimp [lp]; omega),
        ite_eq_right (show k.val ≠ lp.val + 1 by dsimp [lp]; omega),
        ite_eq_left (rfl : k.val + 1 = lp.val)]
      dsimp only [lp]; push_cast; ring_nf
    rw [hH_lm, hH_lp, legendreEvalVec_neg_one, legendreEvalVec_neg_one]
    have hk1r : (1 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hkpos
    have hpos_m : (0 : ℝ) < 2 * (k.val : ℝ) - 1 := by linarith
    have hpos_0 : (0 : ℝ) < 2 * (k.val : ℝ) + 1 := by linarith
    have hpos_p : (0 : ℝ) < 2 * (k.val : ℝ) + 3 := by linarith
    rw [show (-1 : ℂ) ^ lp.val = (-1 : ℂ) ^ lm.val by
        rw [show lp.val = lm.val + 2 by dsimp [lm, lp]; omega, pow_add, neg_one_sq, mul_one],
      show 2 * (lm.val : ℝ) + 1 = 2 * (k.val : ℝ) - 1 by
        dsimp [lm]; rw [Nat.cast_sub hkpos, Nat.cast_one]; ring,
      show 2 * (lp.val : ℝ) + 1 = 2 * (k.val : ℝ) + 3 by dsimp [lp]; push_cast; ring,
      Real.sqrt_mul hpos_m.le, Real.sqrt_mul hpos_p.le,
      Real.sqrt_div hpos_m.le, Real.sqrt_div hpos_p.le]
    have hsm : (Real.sqrt (2 * (k.val : ℝ) - 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos_m).ne'
    have hs0 : (Real.sqrt (2 * (k.val : ℝ) + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos_0).ne'
    have hsp : (Real.sqrt (2 * (k.val : ℝ) + 3) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos_p).ne'
    have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast; field_simp [hsm, hs0, hsp, hs2]; ring

/-- Truncated `M × M` Legendre coefficient matrix `F^{(N)}_M = ∑_{d = 0}^{N - 1} c_d B^{(d)}_M`
built from an `N`-term Legendre expansion coefficient sequence `c : ℕ → ℂ`. -/
def truncatedCoeffMatrix (c : ℕ → ℂ) (N M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  ∑ d ∈ range N, c d • legendreBasisMatrix d M

/-- Definitional expansion of `Polynomial.truncatedCoeffMatrix`. -/
theorem truncatedCoeffMatrix_def (c : ℕ → ℂ) (N M : ℕ) :
    truncatedCoeffMatrix c N M = ∑ d ∈ range N, c d • legendreBasisMatrix d M := (rfl)

@[simp, grind =] theorem truncatedCoeffMatrix_apply (c : ℕ → ℂ) (N M : ℕ) (k l : Fin M) :
    truncatedCoeffMatrix c N M k l =
      ∑ d ∈ range N, c d * (legendreThetaBasisCoeff d k.val l.val : ℂ) := by
  simp [truncatedCoeffMatrix_def, Matrix.sum_apply]

@[simp] theorem truncatedCoeffMatrix_zero_left (c : ℕ → ℂ) (M : ℕ) :
    truncatedCoeffMatrix c 0 M = 0 := by simp [truncatedCoeffMatrix_def]

/-- **Exact kernel representation of `F^{(N)}_M`**: `truncatedCoeffMatrix c N M` equals the `M × M`
principal Legendre matrix of `(t, s) ↦ legendreSeriesPrefix c N t * Θ(t - s)`. -/
theorem truncatedCoeffMatrix_eq_prinLegendreMatrix (c : ℕ → ℂ) (N M : ℕ) :
    truncatedCoeffMatrix c N M =
      prinLegendreMatrix (fun t s ↦ legendreSeriesPrefix c N t * (if s ≤ t then 1 else 0)) M := by
  ext k l
  rw [truncatedCoeffMatrix_apply, prinLegendreMatrix_apply, bivariateLegendreCoeff_apply]
  have hinner : ∀ τ ∈ uIcc (-1 : ℝ) 1,
      (∫ ρ in (-1 : ℝ)..1,
          legendreSeriesPrefix c N τ * (if ρ ≤ τ then (1 : ℂ) else 0) *
            (((orthonormalLegendre k.val).eval τ : ℝ) : ℂ) *
            (((orthonormalLegendre l.val).eval ρ : ℝ) : ℂ)) =
        ∑ d ∈ range N, c d *
          (((orthonormalLegendre d).eval τ * (orthonormalLegendre k.val).eval τ *
              ∫ ρ in (-1 : ℝ)..τ, (orthonormalLegendre l.val).eval ρ : ℝ) : ℂ) := by
    intro τ hτ
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ
    have hfun : (fun ρ : ℝ ↦
          legendreSeriesPrefix c N τ * (if ρ ≤ τ then (1 : ℂ) else 0) *
            (((orthonormalLegendre k.val).eval τ : ℝ) : ℂ) *
            (((orthonormalLegendre l.val).eval ρ : ℝ) : ℂ)) =
        fun ρ : ℝ ↦
          (legendreSeriesPrefix c N τ * (((orthonormalLegendre k.val).eval τ : ℝ) : ℂ)) *
            (((if ρ ≤ τ then (1 : ℝ) else 0) * (orthonormalLegendre l.val).eval ρ : ℝ) : ℂ) := by
      ext ρ; by_cases hρ : ρ ≤ τ <;> simp [hρ]
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral_heaviside_mul_of_mem_Icc hτ, legendreSeriesPrefix_apply, sum_mul, sum_mul]
    refine sum_congr rfl fun d _ ↦ ?_
    push_cast; ring
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun d _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      legendreThetaBasisCoeff_def]
  · intro d _
    have hcont_prim :
        Continuous (fun τ : ℝ ↦ ∫ ρ in (-1 : ℝ)..τ, (orthonormalLegendre l.val).eval ρ) := by
      rcases eq_or_ne l.val 0 with hl0 | hl0
      · simp_rw [hl0, integral_orthonormalLegendre_zero]
        exact ((orthonormalLegendre 1).continuous.const_mul _).add
          (orthonormalLegendre 0).continuous
      · simp_rw [integral_orthonormalLegendre_of_pos (Nat.pos_of_ne_zero hl0)]
        exact (((orthonormalLegendre (l.val + 1)).continuous.const_mul _).sub
          ((orthonormalLegendre (l.val - 1)).continuous.const_mul _)).const_mul _
    exact (Complex.continuous_ofReal.comp
      (((orthonormalLegendre d).continuous.mul (orthonormalLegendre k.val).continuous).mul
        hcont_prim) |>.const_mul (c d)).intervalIntegrable (-1) 1

/-- **Bandedness of `F^{(N)}_M`**: `truncatedCoeffMatrix c N M` has lower and upper bandwidth `N`.
-/
theorem isBanded_truncatedCoeffMatrix (c : ℕ → ℂ) (N M : ℕ) :
    (truncatedCoeffMatrix c N M).IsBanded N N := by
  rw [truncatedCoeffMatrix_def]
  have haux : ∀ m ≤ N, (∑ d ∈ range m, c d • legendreBasisMatrix d M).IsBanded N N := by
    intro m hm
    induction m with
    | zero => simpa using Matrix.IsBanded.zero (R := ℂ) M N N
    | succ m ih =>
      rw [sum_range_succ]
      exact (ih (by omega)).add
        (((isBanded_legendreBasisMatrix m M).smul (c m)).mono (by omega) (by omega))
  exact haux N le_rfl

/-- **Bandedness of the discrete $\star$-resolvent system matrix `I_M - F^{(N)}_M`**:
`1 - truncatedCoeffMatrix c N M` has lower and upper bandwidth `N`. -/
theorem isBanded_one_sub_truncatedCoeffMatrix (c : ℕ → ℂ) (N M : ℕ) :
    (1 - truncatedCoeffMatrix c N M).IsBanded N N := by
  have heq : (1 : Matrix (Fin M) (Fin M) ℂ) - truncatedCoeffMatrix c N M =
      1 + (-1 : ℂ) • truncatedCoeffMatrix c N M := by rw [neg_one_smul, sub_eq_add_neg]
  rw [heq]
  exact (Matrix.IsBanded.one M N N).add ((isBanded_truncatedCoeffMatrix c N M).smul (-1 : ℂ))

end BasisCoeffMatrices

end Papers.arxiv_2209_15533

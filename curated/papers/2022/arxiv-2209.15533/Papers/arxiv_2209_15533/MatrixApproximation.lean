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

public import Papers.arxiv_2209_15533.MatrixStarAlgebra
public import Papers.arxiv_2209_15533.StarAlgebra

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Matrix-Framework ODE Approximation, Banded Accuracy Propagation, and Test Problems

Formalizes Section 4 of Stefano Pozza and Niel Van Buggenhout,
*"A $\star$-product solver with spectral accuracy for non-autonomous ordinary differential
equations"*, `arXiv:2209.15533v1`:

1. **Discrete linear system and Legendre coefficient vector (lines 336–341)**: the resolvent
   system vector `resolventSystemVec c N M = (I_M - F^{(N)}_M)⁻¹ p(-1)` solving
   `(I_M - F^{(N)}_M) y = p(-1)` (`resolventSystemVec_spec`, `resolventSystemVec_unique`) and
   the output Legendre coefficient vector `approxODESolCoeffVec c N M = H_M y`, identifying
   `bivariateLegendreApprox (approxODEMatrix c N M) t (-1)` with
   `∑ k : Fin M, approxODESolCoeffVec c N M k * p_k(t)`
   (`bivariateLegendreApprox_approxODEMatrix_neg_one_eq_sum`).
2. **Truncated solution series and banded accuracy propagation (lines 342–347)**: the truncated
   orthonormal Legendre approximation `approxODESolSeries u L t = ∑_{k=0}^L u_k p_k(t)`, exact
   tridiagonal prefix preservation through `H_M` (`heavisideLegendreMatrix_mulVec_eq_on_prefix`,
   `heavisideLegendreMatrix_mulVec_eq_on_prefix_sub`, reducing `M - K` accurate entries of `y` to
   `L = M - K - 1` accurate entries of `u = H_M y`), trailing-residual representation for linear
   systems (`linear_system_sub_eq_sum_ge`), and uniform `[-1, 1]` approximation error bound
   (`norm_sub_approxODESolSeries_le`).
3. **Closed-form solutions for the Section 4 test ODEs (lines 348 & 392)**: exact analytical
   solutions `cosFourTestSol` and `oscillatoryNMRTestSol` for the cosine test problem
   `f̃(t) = cos(4t)` and the oscillatory NMR Hamiltonian test problem
   `f̃(t) = -2π i (0.1 + cos(6π(t + 1)) + cos(12π(t + 1)))`.

## Main declarations

* `resolventSystemVec`, `resolventSystemVec_spec`, `resolventSystemVec_unique`,
  `approxODESolCoeffVec`, `bivariateLegendreApprox_approxODEMatrix_neg_one_eq_sum`.
* `approxODESolSeries`, `heavisideLegendreMatrix_mulVec_eq_on_prefix`,
  `heavisideLegendreMatrix_mulVec_eq_on_prefix_sub`, `linear_system_sub_eq_sum_ge`,
  `norm_sub_approxODESolSeries_le`.
* `cosFourTestFn`, `cosFourTestSol`, `isScalarODE_cosFourTestSol`, `scalarODESol_cosFourTestFn`,
  `oscillatoryNMRTestFn`, `oscillatoryNMRTestSol`, `isScalarODE_oscillatoryNMRTestSol`,
  `scalarODESol_oscillatoryNMRTestFn`.

## Source correspondence

* `text.tex` (`arXiv:2209.15533v1`, Section 4,
  lines 335–418):
  - Linear system `(I_M - F_M^{(N)}) y = [p_0(-1), ..., p_{M-1}(-1)]^\top` and `u^{(N)} = H_M y`
    (lines 336–341): `resolventSystemVec` through
    `bivariateLegendreApprox_approxODEMatrix_neg_one_eq_sum`.
  - Truncated series `\hat{u}_L(t) := \sum_{k=0}^L u_k p_k(t)` and banded accuracy propagation
    from `M - K` entries of `y` to `L = M - K - 1` entries of `u` via tridiagonal `H_M`
    (lines 342–347): `approxODESolSeries` through `norm_sub_approxODESolSeries_le`.
  - Cosine test problem `\tilde{f}(t) = \cos(4t)` (line 348) and oscillatory NMR test problem
    `\tilde{f}(t) = -2\pi i (0.1 + \cos(6\pi(t+1)) + \cos(12\pi(t+1)))` (line 392):
    `cosFourTestFn` through `scalarODESol_oscillatoryNMRTestFn`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped Nat

namespace Papers.arxiv_2209_15533

open Polynomial

/-! ### 1. Discrete Resolvent Linear System and Coefficient Vector `u^{(N)} = H_M y` -/

section DiscreteLinearSystem

/-- Solution vector `y = (I_M - F^{(N)}_M)⁻¹ [p_0(-1), ..., p_{M-1}(-1)]^\top` of the discrete
$\star$-resolvent linear system (Section 4, line 339). -/
def resolventSystemVec (c : ℕ → ℂ) (N M : ℕ) : Fin M → ℂ :=
  (matrixStarResolvent (truncatedCoeffMatrix c N M)).mulVec (legendreEvalVec M (-1))

/-- Definitional expansion of `resolventSystemVec`. -/
theorem resolventSystemVec_def (c : ℕ → ℂ) (N M : ℕ) :
    resolventSystemVec c N M =
      (matrixStarResolvent (truncatedCoeffMatrix c N M)).mulVec (legendreEvalVec M (-1)) := (rfl)

/-- When `IsUnit (1 - truncatedCoeffMatrix c N M)`, `y = resolventSystemVec c N M` satisfies
`(I_M - F^{(N)}_M) y = p(-1)`. -/
theorem resolventSystemVec_spec {c : ℕ → ℂ} {N M : ℕ}
    (hU : IsUnit (1 - truncatedCoeffMatrix c N M)) :
    (1 - truncatedCoeffMatrix c N M).mulVec (resolventSystemVec c N M) =
      legendreEvalVec M (-1) := by
  rw [resolventSystemVec_def, Matrix.mulVec_mulVec, one_sub_mul_matrixStarResolvent hU,
    Matrix.one_mulVec]

/-- Uniqueness of the solution `y` to `(I_M - F^{(N)}_M) y = p(-1)` when `I_M - F^{(N)}_M` is
invertible. -/
theorem resolventSystemVec_unique {c : ℕ → ℂ} {N M : ℕ}
    (hU : IsUnit (1 - truncatedCoeffMatrix c N M)) {y : Fin M → ℂ}
    (hy : (1 - truncatedCoeffMatrix c N M).mulVec y = legendreEvalVec M (-1)) :
    y = resolventSystemVec c N M := by
  rw [resolventSystemVec_def, ← hy, Matrix.mulVec_mulVec, matrixStarResolvent_mul_one_sub hU,
    Matrix.one_mulVec]

/-- Output Legendre coefficient vector `u^{(N)} = H_M y = H_M (I_M - F^{(N)}_M)⁻¹ p(-1)`
(Section 4, line 341). -/
def approxODESolCoeffVec (c : ℕ → ℂ) (N M : ℕ) : Fin M → ℂ :=
  (heavisideLegendreMatrix M).mulVec (resolventSystemVec c N M)

/-- Definitional expansion of `approxODESolCoeffVec`. -/
theorem approxODESolCoeffVec_def (c : ℕ → ℂ) (N M : ℕ) :
    approxODESolCoeffVec c N M =
      (heavisideLegendreMatrix M).mulVec (resolventSystemVec c N M) := (rfl)

/-- Evaluating `bivariateLegendreApprox (approxODEMatrix c N M) t (-1)` yields the finite
orthonormal Legendre expansion `∑_{k < M} u^{(N)}_k p_k(t)` with coefficients
`u^{(N)} = approxODESolCoeffVec c N M` (Section 4, lines 337–341). -/
theorem bivariateLegendreApprox_approxODEMatrix_neg_one_eq_sum (c : ℕ → ℂ) (N M : ℕ) (t : ℝ) :
    bivariateLegendreApprox (approxODEMatrix c N M) t (-1) =
      ∑ k : Fin M,
        approxODESolCoeffVec c N M k * (((orthonormalLegendre k.val).eval t : ℝ) : ℂ) := by
  rw [bivariateLegendreApprox_approxODEMatrix_neg_one, ← resolventSystemVec_def,
    ← approxODESolCoeffVec_def, dotProduct]
  simp only [legendreEvalVec_apply]
  refine sum_congr rfl fun k _ ↦ by ring

end DiscreteLinearSystem

/-! ### 2. Truncated Approximation Series and Banded Accuracy Propagation -/

section BandedAccuracyPropagation

/-- Degree-`L` truncated approximate solution series
`û_L(t) := ∑_{k=0}^L u_k p_k(t)` formed from the first `L + 1` entries of `u : Fin M → ℂ`
(Section 4, line 342). -/
def approxODESolSeries {M : ℕ} (u : Fin M → ℂ) (L : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (L + 1),
    (if hk : k < M then u ⟨k, hk⟩ else 0) * (((orthonormalLegendre k).eval t : ℝ) : ℂ)

/-- Definitional expansion of `approxODESolSeries`. -/
theorem approxODESolSeries_def {M : ℕ} (u : Fin M → ℂ) (L : ℕ) (t : ℝ) :
    approxODESolSeries u L t =
      ∑ k ∈ range (L + 1),
        (if hk : k < M then u ⟨k, hk⟩ else 0) * (((orthonormalLegendre k).eval t : ℝ) : ℂ) := (rfl)

/-- **Tridiagonal prefix preservation through `H_M` (Section 4, line 347)**:
since `heavisideLegendreMatrix M` is tridiagonal (`IsBanded 1 1`), if two vectors
`y₁ y₂ : Fin M → ℂ` agree on the first `m` entries (`j.val < m`), then `H_M *ᵥ y₁` and
`H_M *ᵥ y₂` agree on the first `m - 1` entries (`i.val + 1 < m`). -/
theorem heavisideLegendreMatrix_mulVec_eq_on_prefix {M m : ℕ} {y₁ y₂ : Fin M → ℂ}
    (hy : ∀ j : Fin M, j.val < m → y₁ j = y₂ j) {i : Fin M} (hi : i.val + 1 < m) :
    (heavisideLegendreMatrix M).mulVec y₁ i = (heavisideLegendreMatrix M).mulVec y₂ i := by
  simp only [Matrix.mulVec, dotProduct]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hband : i.val - j.val ≤ 1 ∧ j.val - i.val ≤ 1
  · have hjm : j.val < m := by omega
    rw [hy j hjm]
  · have hzero : heavisideLegendreMatrix M i j = 0 :=
      isBanded_heavisideLegendreMatrix M i j (by omega)
    rw [hzero, zero_mul, zero_mul]

/-- Specialization of `heavisideLegendreMatrix_mulVec_eq_on_prefix` to `m = M - K` (`0`-indexed
entries `0, ..., M - K - 1`), showing that `M - K` accurate entries in `y` produce
`L = M - K - 1` accurate entries (`0, ..., M - K - 2`) in `u = H_M *ᵥ y` (Section 4, line 347).
-/
theorem heavisideLegendreMatrix_mulVec_eq_on_prefix_sub {M K : ℕ} {y₁ y₂ : Fin M → ℂ}
    (hy : ∀ j : Fin M, j.val < M - K → y₁ j = y₂ j) {i : Fin M} (hi : i.val + 1 < M - K) :
    (heavisideLegendreMatrix M).mulVec y₁ i = (heavisideLegendreMatrix M).mulVec y₂ i :=
  heavisideLegendreMatrix_mulVec_eq_on_prefix hy hi

/-- **Trailing-residual representation for linear systems (Section 4, lines 344–346)**:
if `IsUnit A` and the residual `r = A *ᵥ y₁ - A *ᵥ y₂` vanishes on all leading indices
`k.val < m`, then `(y₁ - y₂) i` depends solely on the trailing indices `k.val ≥ m` weighted by
the inverse entries `A⁻¹ i k`. -/
theorem linear_system_sub_eq_sum_ge {M m : ℕ} {A : Matrix (Fin M) (Fin M) ℂ} (hA : IsUnit A)
    (y₁ y₂ : Fin M → ℂ)
    (hr : ∀ k : Fin M, k.val < m → (A.mulVec y₁ - A.mulVec y₂) k = 0) (i : Fin M) :
    (y₁ - y₂) i =
      ∑ k ∈ univ.filter (fun k : Fin M ↦ m ≤ k.val),
        A⁻¹ i k * (A.mulVec y₁ - A.mulVec y₂) k := by
  have hinv : y₁ - y₂ = A⁻¹.mulVec (A.mulVec y₁ - A.mulVec y₂) := by
    rw [← Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mulVec]
  rw [hinv, Matrix.mulVec, dotProduct, sum_filter]
  refine sum_congr rfl fun k _ ↦ ?_
  by_cases hk : m ≤ k.val
  · simp [hk]
  · simp [hk, hr k (Nat.lt_of_not_ge hk)]

/-- **Uniform `[-1, 1]` error bound for `approxODESolSeries u L t`**:
when `u_true : ℝ → ℂ` is represented at `t ∈ [-1, 1]` by its orthonormal Legendre series and
`L < M`, the pointwise error `‖u_true t - û_L(t)‖` is bounded by the coefficient error on
`0 ≤ k ≤ L` plus the Legendre tail `∑_{k=L+1}^∞ ‖ũ_k‖ √((2k + 1) / 2)`. -/
theorem norm_sub_approxODESolSeries_le {u_true : ℝ → ℂ} {M L : ℕ} (u : Fin M → ℂ)
    (hLM : L < M) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hsum : HasSum (fun k : ℕ ↦ legendreFourierCoeff u_true k *
        (((orthonormalLegendre k).eval t : ℝ) : ℂ)) (u_true t))
    (hsummable : Summable (fun k : ℕ ↦ ‖legendreFourierCoeff u_true (k + L + 1)‖ *
        Real.sqrt ((2 * ((k + L + 1 : ℕ) : ℝ) + 1) / 2))) :
    ‖u_true t - approxODESolSeries u L t‖ ≤
      (∑ k : Fin (L + 1),
          ‖legendreFourierCoeff u_true k.val - u ⟨k.val, Nat.lt_of_lt_of_le k.isLt hLM⟩‖ *
            Real.sqrt ((2 * (k.val : ℝ) + 1) / 2)) +
        ∑' k : ℕ, ‖legendreFourierCoeff u_true (k + L + 1)‖ *
          Real.sqrt ((2 * ((k + L + 1 : ℕ) : ℝ) + 1) / 2) := by
  have hsplit : u_true t - truncatedLegendreSeries u_true L t =
      ∑' k : ℕ, legendreFourierCoeff u_true (k + (L + 1)) *
        (((orthonormalLegendre (k + (L + 1))).eval t : ℝ) : ℂ) := by
    rw [truncatedLegendreSeries_apply]
    exact ((hasSum_nat_add_iff' (L + 1)).mpr hsum).tsum_eq.symm
  have hdiff : u_true t - approxODESolSeries u L t =
      (truncatedLegendreSeries u_true L t - approxODESolSeries u L t) +
        (u_true t - truncatedLegendreSeries u_true L t) := by ring
  rw [hdiff]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [truncatedLegendreSeries_apply, approxODESolSeries_def, ← sum_sub_distrib,
      ← Fin.sum_univ_eq_sum_range]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ ?_)
    have hkM : k.val < M := Nat.lt_of_lt_of_le k.isLt hLM
    rw [dite_eq_left hkM, ← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_eval_orthonormalLegendre_le k.val ht) (norm_nonneg _)
  · rw [hsplit]
    have hindex : (fun k : ℕ ↦ legendreFourierCoeff u_true (k + (L + 1)) *
          (((orthonormalLegendre (k + (L + 1))).eval t : ℝ) : ℂ)) =
        fun k : ℕ ↦ legendreFourierCoeff u_true (k + L + 1) *
          (((orthonormalLegendre (k + L + 1)).eval t : ℝ) : ℂ) := by
      ext k; simp [Nat.add_assoc]
    rw [hindex]
    have hle : ∀ k : ℕ, ‖legendreFourierCoeff u_true (k + L + 1) *
          (((orthonormalLegendre (k + L + 1)).eval t : ℝ) : ℂ)‖ ≤
        ‖legendreFourierCoeff u_true (k + L + 1)‖ *
          Real.sqrt ((2 * ((k + L + 1 : ℕ) : ℝ) + 1) / 2) := fun k ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (abs_eval_orthonormalLegendre_le (k + L + 1) ht) (norm_nonneg _)
    have hsumm' := Summable.of_norm_bounded hsummable hle
    exact (norm_tsum_le_tsum_norm hsumm'.norm).trans
      (Summable.tsum_le_tsum hle hsumm'.norm hsummable)

end BandedAccuracyPropagation

/-! ### 3. Analytical Benchmarks for the Section 4 Numerical Test ODEs -/

section TestODEBenchmarks

/-- First Section 4 test coefficient `f̃(t) = cos(4t)` (line 348). -/
def cosFourTestFn (t : ℝ) : ℂ :=
  Complex.cos (4 * t)

/-- Exact solution `ũ(t) = exp((sin(4t) + sin 4) / 4)` of `u'(t) = cos(4t) u(t)`, `u(-1) = 1`. -/
def cosFourTestSol (t : ℝ) : ℂ :=
  Complex.exp ((Complex.sin (4 * t) + Complex.sin 4) / 4)

/-- `cosFourTestSol` solves `IsScalarODE cosFourTestFn`. -/
theorem isScalarODE_cosFourTestSol : IsScalarODE cosFourTestFn cosFourTestSol := by
  rw [isScalarODE_def]
  refine ⟨fun t _ ↦ ?_, ?_⟩
  · have hlin : HasDerivAt (fun x : ℝ ↦ (4 : ℂ) * x) 4 t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (4 : ℂ)
    have hsin := HasDerivAt.scomp t (Complex.hasDerivAt_sin ((4 : ℂ) * t)) hlin
    have hexp_arg : HasDerivAt (fun x : ℝ ↦ (Complex.sin (4 * x) + Complex.sin 4) / 4)
        (Complex.cos (4 * t)) t := by
      refine ((hsin.add_const (Complex.sin 4)).div_const (4 : ℂ)).congr_deriv ?_
      simp only [smul_eq_mul]
      ring
    dsimp only [cosFourTestSol]
    rw [cosFourTestFn, mul_comm]
    exact hexp_arg.cexp
  · simp [cosFourTestSol, Complex.sin_neg]

/-- `scalarODESol cosFourTestFn` agrees with `cosFourTestSol` on `[-1, 1]`. -/
theorem eqOn_scalarODESol_cosFourTestFn :
    EqOn (scalarODESol cosFourTestFn) cosFourTestSol (Icc (-1 : ℝ) 1) := by
  have hcont : Continuous cosFourTestFn :=
    Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal)
  intro t ht
  exact (eqOn_scalarODESol hcont isScalarODE_cosFourTestSol ht).symm

/-- Second Section 4 oscillatory NMR test coefficient
`f̃(t) = -2π i (0.1 + cos(6π(t + 1)) + cos(12π(t + 1)))` (line 392). -/
def oscillatoryNMRTestFn (t : ℝ) : ℂ :=
  (-2 * (Real.pi : ℂ) * Complex.I) *
    (0.1 + Complex.cos (6 * Real.pi * (t + 1)) + Complex.cos (12 * Real.pi * (t + 1)))

/-- Exact solution of the oscillatory NMR test ODE (`u(-1) = 1`). -/
def oscillatoryNMRTestSol (t : ℝ) : ℂ :=
  Complex.exp ((-2 * (Real.pi : ℂ) * Complex.I) *
    (0.1 * (t + 1) +
      Complex.sin (6 * Real.pi * (t + 1)) / (6 * Real.pi) +
      Complex.sin (12 * Real.pi * (t + 1)) / (12 * Real.pi)))

/-- `oscillatoryNMRTestSol` solves `IsScalarODE oscillatoryNMRTestFn`. -/
theorem isScalarODE_oscillatoryNMRTestSol :
    IsScalarODE oscillatoryNMRTestFn oscillatoryNMRTestSol := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [isScalarODE_def]
  refine ⟨fun t _ ↦ ?_, ?_⟩
  · have hshift : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + 1) 1 t :=
      (Complex.ofRealCLM.hasDerivAt (x := t)).add_const 1
    have h6 : HasDerivAt (fun x : ℝ ↦ Complex.sin (6 * Real.pi * (x + 1)) / (6 * Real.pi))
        (Complex.cos (6 * Real.pi * (t + 1))) t := by
      have hd := HasDerivAt.scomp t
        (Complex.hasDerivAt_sin (6 * (Real.pi : ℂ) * ((t : ℂ) + 1)))
        (hshift.const_mul (6 * (Real.pi : ℂ)))
      refine (hd.div_const (6 * (Real.pi : ℂ))).congr_deriv ?_
      simp only [smul_eq_mul]
      field_simp [hpi]
    have h12 : HasDerivAt (fun x : ℝ ↦ Complex.sin (12 * Real.pi * (x + 1)) / (12 * Real.pi))
        (Complex.cos (12 * Real.pi * (t + 1))) t := by
      have hd := HasDerivAt.scomp t
        (Complex.hasDerivAt_sin (12 * (Real.pi : ℂ) * ((t : ℂ) + 1)))
        (hshift.const_mul (12 * (Real.pi : ℂ)))
      refine (hd.div_const (12 * (Real.pi : ℂ))).congr_deriv ?_
      simp only [smul_eq_mul]
      field_simp [hpi]
    have hlin : HasDerivAt (fun x : ℝ ↦ (0.1 : ℂ) * ((x : ℂ) + 1)) 0.1 t := by
      simpa using hshift.const_mul (0.1 : ℂ)
    have harg := ((hlin.add h6).add h12).const_mul (-2 * (Real.pi : ℂ) * Complex.I)
    dsimp only [oscillatoryNMRTestSol]
    rw [oscillatoryNMRTestFn, mul_comm]
    exact harg.cexp
  · simp [oscillatoryNMRTestSol]

/-- `scalarODESol oscillatoryNMRTestFn` agrees with `oscillatoryNMRTestSol` on `[-1, 1]`. -/
theorem eqOn_scalarODESol_oscillatoryNMRTestFn :
    EqOn (scalarODESol oscillatoryNMRTestFn) oscillatoryNMRTestSol (Icc (-1 : ℝ) 1) := by
  have hcont : Continuous oscillatoryNMRTestFn := by
    have hshift : Continuous (fun t : ℝ ↦ (t : ℂ) + 1) :=
      Complex.continuous_ofReal.add continuous_const
    exact continuous_const.mul ((continuous_const.add
      (Complex.continuous_cos.comp (continuous_const.mul hshift))).add
      (Complex.continuous_cos.comp (continuous_const.mul hshift)))
  intro t ht
  exact (eqOn_scalarODESol hcont isScalarODE_oscillatoryNMRTestSol ht).symm

end TestODEBenchmarks

end Papers.arxiv_2209_15533

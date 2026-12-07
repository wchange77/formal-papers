module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Harsh Sharma, Mayuresh Patil, and Craig Woolsey,
"Hermite-based, One-step, Variational and Galerkin Time Integrators for Mechanical Systems",
arXiv:2201.07327 (v1), https://arxiv.org/abs/2201.07327. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2201_07327.OneStepMethods

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear Stability Analysis of One-Step Variational and Galerkin Integrators

Formalization of Section 4, Subsection 4.1 ("Linear Stability", lines 331–411,
including Figure 2) of Harsh Sharma, Mayuresh Patil, and Craig Woolsey, *Hermite-based, One-step,
Variational and Galerkin Time Integrators for Mechanical Systems* (`arXiv:2201.07327v1`,
`main.tex`), under standard Lean axioms.

## Main declarations

* **Continuous simple harmonic oscillator (lines 338–356)**: `shoLagrangian`, `shoResidual`,
  `forcedELFunctional_shoLagrangian_eq_zero_iff`, `sho_printed_quadratic_ode_counterexample`,
  `shoExactMatrix`, `shoExactMatrix_state_transition`, `shoExactMatrix_mul_transpose`,
  `det_shoExactMatrix`, `hasEigenvalue_shoExactMatrix_iff`, `norm_shoExactEig`.
* **One-step variational amplification & stability (lines 357–372, 386)**:
  `oneStepDiscreteAction_shoLagrangian`, `shoVariationalDenom`, `shoVariationalAmpMatrix`,
  `isScalarOneStepVariationalStep_shoLagrangian_iff`, `existsUnique_shoVariationalStep`,
  `printedShoVariationalAmpMatrix`, `printedShoVariationalAmpMatrix_counterexample`,
  `printedShoVariationalTrace_counterexample`, `det_shoVariationalAmpMatrix`,
  `shoVariationalRadicand`, `shoVariationalEigPlus`, `shoVariationalEigMinus`,
  `hasEigenvalue_shoVariationalAmpMatrix_iff`, `shoVariational_stable_of_mem_region`,
  `shoVariational_dt_stable`, `shoVariational_trajectory_stable`,
  `shoVariational_unstable_of_mem_region`.
* **One-step Petrov–Galerkin amplification & stability (lines 373–378, 386)**:
  `shoGalerkinDenom`, `shoGalerkinAmpMatrix`, `isScalarOneStepGalerkinStep_shoResidual_iff`,
  `existsUnique_shoGalerkinStep`, `printedShoGalerkinAmpMatrix`,
  `printedShoGalerkinAmpMatrix_counterexample`, `det_shoGalerkinAmpMatrix`, `shoGalerkinRadicand`,
  `shoGalerkinEigPlus`, `shoGalerkinEigMinus`, `hasEigenvalue_shoGalerkinAmpMatrix_iff`,
  `shoGalerkin_stable_of_mem_region`, `shoGalerkin_dt_stable`, `shoGalerkin_trajectory_stable`,
  `shoGalerkin_unstable_of_mem_region`, `shoVariational_lt_shoGalerkin_stability_limit`.
* **Midpoint variational integrator comparison (lines 379–385)**:
  `shoMidpointDiscreteLagrangian`, `shoMidpointVIAmpMatrix`, `printedShoMidpointVIAmpMatrix`,
  `shoMidpointDiscreteMomentum_iff_mulVec`, `shoMidpointVI_transpose_contrast`,
  `shoMidpointVIAmpMatrix_orthogonal`, `det_shoMidpointVIAmpMatrix`,
  `shoMidpointVIAmpMatrix_norm_pow_eq`, `shoMidpointVI_trajectory_norm_preserved`.

## Source correspondence

* `main.tex` (, Subsection 4.1, lines 331–411):
  * Eqs. (31)–(33) (lines 340–356): continuous harmonic oscillator Lagrangian, Euler–Lagrange ODE,
    orthogonal analytical state transition matrix $A_\omega$, and unit-circle eigenvalues.
  * Eq. (34) & Item 1 (lines 359–372, 386, Figure 2a): one-step variational amplification matrix
    $A_z$, spectral discriminant, stability regions $0 < z < \sqrt{28/3}$ and
    $\sqrt{10} < z < \sqrt{42}$, and instability intervals $\sqrt{28/3} < z < \sqrt{10}$ and
    $z > \sqrt{42}$.
  * Item 2 (lines 373–378, 386, Figure 2b): one-step Petrov–Galerkin amplification matrix $A_z$,
    eigenvalues, stability regions $0 < z < \sqrt{10}$ and $\sqrt{12} < z < \sqrt{60}$,
    instability intervals $\sqrt{10} < z < \sqrt{12}$ and $z > \sqrt{60}$, and time-step limit
    comparison.
  * Item 3 (lines 379–385): midpoint-rule variational integrator amplification matrix,
    orthogonality, and unconditional norm preservation for all $z \in \mathbb{R}$.

## Formalization Notes

* In `arXiv:2201.07327v1`, Section 4.1, Eq. (32) (line 344) displays $\ddot{q} + \omega^2 q^2 = 0$
  rather than the linear harmonic oscillator equation $\ddot{q} + \omega^2 q = 0$ derived from
  Eq. (31) (line 340) and solved in Eq. (33) (line 348)
  (`sho_printed_quadratic_ode_counterexample`).
* In `arXiv:2201.07327v1`, Section 4.1, line 370 prints $(3z^4 - 104z^2 + 240)/(2z^4 + 18z^2 + 420)$
  in the $(2, 2)$ entry of the variational amplification matrix instead of
  $(7z^4 - 192z^2 + 420)/(2z^4 + 18z^2 + 420)$, and line 372 prints $17z^4 - 192z^2 + 420$ instead
  of $7z^4 - 192z^2 + 420$ before $\pm z\sqrt{15(z^2-10)(3z^2-28)(z^2-42)}$
  (`printedShoVariationalAmpMatrix_counterexample`, `printedShoVariationalTrace_counterexample`).
* In `arXiv:2201.07327v1`, Section 4.1, line 376 writes denominator $3z^4 + 48z^2 + 720$ across all
  four entries of the Petrov–Galerkin matrix rather than $z^4 + 16z^2 + 240$ in entries $(1, 1)$,
  $(1, 2)$, and $(2, 2)$ (`printedShoGalerkinAmpMatrix_counterexample`), whereas line 378 states
  the eigenvalues with the exact denominator $z^4 + 16z^2 + 240$.
* In `arXiv:2201.07327v1`, Section 4.1, line 382 displays the transpose of the `[p, om * q]`
  midpoint variational integrator amplification matrix (`shoMidpointVI_transpose_contrast`); both
  matrices are orthogonal and preserve the Euclidean norm for all $z \in \mathbb{R}$.
-/

public section

open ContinuousLinearMap Filter Matrix MeasureTheory Set
open scoped ContDiff Interval InnerProductSpace

namespace Papers.arxiv_2201_07327

open NumericalAnalysis VariationalIntegrator

/-! ### Shared `2 × 2` Spectral and Power-Boundedness Helpers -/

section PlanarSpectralHelpers

/-- Principal complex square root of `r : ℝ`: `√r` for `0 ≤ r` and `i √(-r)` for `r < 0`. -/
@[expose] noncomputable def complexSqrtReal (r : ℝ) : ℂ :=
  if 0 ≤ r then (Real.sqrt r : ℂ) else Complex.I * (Real.sqrt (-r) : ℂ)

theorem complexSqrtReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    complexSqrtReal r = (Real.sqrt r : ℂ) := by simp [complexSqrtReal, hr]

theorem complexSqrtReal_of_neg {r : ℝ} (hr : r < 0) :
    complexSqrtReal r = Complex.I * (Real.sqrt (-r) : ℂ) := by simp [complexSqrtReal, not_le.2 hr]

@[simp] theorem complexSqrtReal_sq (r : ℝ) : complexSqrtReal r ^ 2 = (r : ℂ) := by
  by_cases hr : 0 ≤ r
  · rw [complexSqrtReal_of_nonneg hr, ← Complex.ofReal_pow, Real.sq_sqrt hr]
  · rw [complexSqrtReal_of_neg (lt_of_not_ge hr), mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (by linarith)]
    push_cast; ring

private theorem complex_eigenvalue_iff_roots (M : Matrix (Fin 2) (Fin 2) ℝ) {μ₁ μ₂ : ℂ}
    (htr : μ₁ + μ₂ = (M.trace : ℂ)) (hdet : μ₁ * μ₂ = (M.det : ℂ)) (μ : ℂ) :
    Module.End.HasEigenvalue ((M.map (algebraMap ℝ ℂ)).toLin') μ ↔ μ = μ₁ ∨ μ = μ₂ := by
  open Polynomial in
  let Mc : Matrix (Fin 2) (Fin 2) ℂ := M.map (algebraMap ℝ ℂ)
  have htr' : Mc.trace = μ₁ + μ₂ := by rw [htr]; simp [Mc, Matrix.trace_fin_two]
  have hdet' : Mc.det = μ₁ * μ₂ := by rw [hdet]; simp [Mc, Matrix.det_fin_two]
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    Matrix.charpoly_toLin', Matrix.charpoly_fin_two, htr', hdet']
  simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C]
  rw [show μ ^ 2 - (μ₁ + μ₂) * μ + μ₁ * μ₂ = (μ - μ₁) * (μ - μ₂) by ring, mul_eq_zero,
    sub_eq_zero, sub_eq_zero]

private theorem sq_lt_of_lt_sqrt {z c : ℝ} (hz : 0 ≤ z) {hc : 0 ≤ c} (h : z < Real.sqrt c) :
    z ^ 2 < c := by rw [sq, ← Real.mul_self_sqrt hc]; exact mul_self_lt_mul_self hz h

private theorem lt_sq_of_sqrt_lt {z c : ℝ} {hc : 0 ≤ c} (h : Real.sqrt c < z) : c < z ^ 2 := by
  rw [sq, ← Real.mul_self_sqrt hc]; exact mul_self_lt_mul_self (Real.sqrt_nonneg c) h

private theorem cubic_radicand_neg {x r₁ r₂ r₃ c : ℝ} (hc : 0 < c) (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (hx : x < r₁ ∨ (r₂ < x ∧ x < r₃)) : c * (x - r₁) * (x - r₂) * (x - r₃) < 0 := by
  rcases hx with hlt | ⟨hlo, hhi⟩
  · exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg hc (by linarith)) (by linarith)) (by linarith)
  · exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hc (by linarith)) (by linarith)) (by linarith)

private theorem cubic_radicand_pos {x r₁ r₂ r₃ c : ℝ} (hc : 0 < c) (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (hx : (r₁ < x ∧ x < r₂) ∨ r₃ < x) : 0 < c * (x - r₁) * (x - r₂) * (x - r₃) := by
  rcases hx with ⟨hlo, hhi⟩ | hgt
  · exact mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (mul_pos hc (by linarith)) (by linarith)) (by linarith)
  · exact mul_pos (mul_pos (mul_pos hc (by linarith)) (by linarith)) (by linarith)

private theorem power_stable_of_unimodular_symm_diag {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hdiag : A 1 1 = A 0 0) (hdet : A.det = 1) (ha : (A 0 0) ^ 2 < 1) :
    ∃ C > 0, ∀ (k : ℕ) (w : Fin 2 → ℝ), ‖(A ^ k).mulVec w‖ ≤ C * ‖w‖ := by
  let a := A 0 0; let b := A 0 1; let c := A 1 0
  have hdet' : a ^ 2 - b * c = 1 := by
    have hd := Matrix.det_fin_two A; dsimp [a, b, c]; linarith [hd, congrArg (A 0 0 * ·) hdiag]
  have hbc : 1 - a ^ 2 = -b * c := by linarith
  have h1a : 0 < 1 - a ^ 2 := by linarith
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero fun hc0 ↦ by rw [hc0, mul_zero] at hbc; linarith
  let Q : (Fin 2 → ℝ) → ℝ := fun u ↦ c ^ 2 * (u 0) ^ 2 + (1 - a ^ 2) * (u 1) ^ 2
  have hQ_step (u : Fin 2 → ℝ) : Q (A.mulVec u) = Q u := by
    have hu0 : (A.mulVec u) 0 = a * u 0 + b * u 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b]
    have hu1 : (A.mulVec u) 1 = c * u 0 + a * u 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hdiag, a, c]
    dsimp only [Q]; rw [hu0, hu1, hbc]
    linear_combination (c ^ 2 * (u 0) ^ 2 - b * c * (u 1) ^ 2) * hdet'
  have hQ_pow (k : ℕ) (w : Fin 2 → ℝ) : Q ((A ^ k).mulVec w) = Q w := by
    induction k generalizing w with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, ih (A.mulVec w), hQ_step]
  let m := min (c ^ 2) (1 - a ^ 2); let S := c ^ 2 + (1 - a ^ 2)
  have hm : 0 < m := lt_min hc2 h1a; have hS : 0 < S := add_pos hc2 h1a
  refine ⟨Real.sqrt (S / m), Real.sqrt_pos.2 (div_pos hS hm), fun k w ↦ ?_⟩
  let u := (A ^ k).mulVec w
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  have hw0 : (w 0) ^ 2 ≤ ‖w‖ ^ 2 := sq_le_sq.2 (by simpa using norm_le_pi_norm w 0)
  have hw1 : (w 1) ^ 2 ≤ ‖w‖ ^ 2 := sq_le_sq.2 (by simpa using norm_le_pi_norm w 1)
  have hQu : Q u ≤ S * ‖w‖ ^ 2 := by rw [hQ_pow]; dsimp only [Q, S]; nlinarith
  have hui : m * ‖u i‖ ^ 2 ≤ Q u := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Real.norm_eq_abs, sq_abs]
    · have hm1 : m ≤ c ^ 2 := min_le_left _ _
      dsimp only [Q]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    · have hm2 : m ≤ 1 - a ^ 2 := min_le_right _ _
      dsimp only [Q]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have hsq : ‖u i‖ ^ 2 ≤ (Real.sqrt (S / m) * ‖w‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_pos hS hm).le]
    have hmul : m * (S / m * ‖w‖ ^ 2) = S * ‖w‖ ^ 2 := by field_simp [hm.ne']
    nlinarith
  nlinarith [norm_nonneg (u i), show 0 ≤ Real.sqrt (S / m) * ‖w‖ by positivity]

private theorem symm_amp_stable {A : Matrix (Fin 2) (Fin 2) ℝ} {N s R D : ℝ}
    (hdiag : A 1 1 = A 0 0) (hdet : A.det = 1) (hA00 : A 0 0 = N / D) (hD : 0 < D) (hs : s ≠ 0)
    (hR : R < 0) (hid : N ^ 2 - s ^ 2 * R = D ^ 2) :
    let eigPos : ℂ := ((N : ℂ) + (s : ℂ) * complexSqrtReal R) / (D : ℂ)
    let eigNeg : ℂ := ((N : ℂ) - (s : ℂ) * complexSqrtReal R) / (D : ℂ)
    ‖eigPos‖ = 1 ∧ ‖eigNeg‖ = 1 ∧ eigPos ≠ eigNeg ∧
      ∃ C > 0, ∀ (k : ℕ) (w : Fin 2 → ℝ), ‖(A ^ k).mulVec w‖ ≤ C * ‖w‖ := by
  intro eigPos eigNeg
  have hneg : 0 < -R := neg_pos.2 hR
  have hsq : Real.sqrt (-R) ^ 2 = -R := Real.sq_sqrt hneg.le
  have hrew : (s : ℂ) * complexSqrtReal R = Complex.I * (s * Real.sqrt (-R) : ℝ) := by
    rw [complexSqrtReal_of_neg hR]; push_cast; ring
  have hnorm_D : ‖(D : ℂ)‖ = D := by rw [Complex.norm_real, Real.norm_of_nonneg hD.le]
  have hn_pos : ‖(N : ℂ) + Complex.I * (s * Real.sqrt (-R) : ℝ)‖ = D := by
    have hmk : (N : ℂ) + Complex.I * (s * Real.sqrt (-R) : ℝ) = ⟨N, s * Real.sqrt (-R)⟩ := by
      apply Complex.ext <;> simp
    rw [hmk, Complex.norm_def, Complex.normSq_mk,
      show N * N + s * Real.sqrt (-R) * (s * Real.sqrt (-R)) = D ^ 2 by nlinarith [hsq, hid],
      Real.sqrt_sq hD.le]
  have hn_neg : ‖(N : ℂ) - Complex.I * (s * Real.sqrt (-R) : ℝ)‖ = D := by
    have hmk : (N : ℂ) - Complex.I * (s * Real.sqrt (-R) : ℝ) = ⟨N, -(s * Real.sqrt (-R))⟩ := by
      apply Complex.ext <;> simp
    rw [hmk, Complex.norm_def, Complex.normSq_mk,
      show N * N + -(s * Real.sqrt (-R)) * -(s * Real.sqrt (-R)) = D ^ 2 by nlinarith [hsq, hid],
      Real.sqrt_sq hD.le]
  have hne : eigPos ≠ eigNeg := fun heq ↦ by
    have him : (eigPos - eigNeg).im = 2 * s * Real.sqrt (-R) / D := by
      dsimp only [eigPos, eigNeg]; rw [hrew, ← sub_div,
        show ((N : ℂ) + Complex.I * ↑(s * Real.sqrt (-R)) -
          ((N : ℂ) - Complex.I * ↑(s * Real.sqrt (-R)))) / (D : ℂ) =
          Complex.I * ((2 * s * Real.sqrt (-R) / D : ℝ) : ℂ) by push_cast; ring]
      simp
    rw [heq, sub_self, Complex.zero_im] at him
    exact (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hs) (Real.sqrt_pos.2 hneg).ne')
      hD.ne') him.symm
  have ha2 : (A 0 0) ^ 2 < 1 := by
    rw [hA00, div_pow, div_lt_one (sq_pos_of_pos hD)]
    nlinarith [sq_pos_of_ne_zero hs, hR, hid]
  exact ⟨by dsimp [eigPos]; rw [hrew, norm_div, hn_pos, hnorm_D, div_self hD.ne'],
    by dsimp [eigNeg]; rw [hrew, norm_div, hn_neg, hnorm_D, div_self hD.ne'], hne,
    power_stable_of_unimodular_symm_diag hdiag hdet ha2⟩

private theorem symm_amp_unstable {A : Matrix (Fin 2) (Fin 2) ℝ} {N s R D : ℝ}
    (hdiag : A 1 1 = A 0 0) (hdet : A.det = 1) (hA00 : A 0 0 = N / D) (hD : 0 < D) (hs : s ≠ 0)
    (hR : 0 < R) (hid : N ^ 2 - s ^ 2 * R = D ^ 2) :
    1 < max ‖(((N : ℂ) + (s : ℂ) * complexSqrtReal R) / (D : ℂ))‖
        ‖(((N : ℂ) - (s : ℂ) * complexSqrtReal R) / (D : ℂ))‖ ∧
      (∃ r : ℝ, 1 < |r| ∧ Module.End.HasEigenvalue A.toLin' r) ∧
      ∀ C : ℝ, ∃ (k : ℕ) (w : Fin 2 → ℝ), w ≠ 0 ∧ C * ‖w‖ < ‖(A ^ k).mulVec w‖ := by
  have hmax : 1 < max ‖(((N : ℂ) + (s : ℂ) * complexSqrtReal R) / (D : ℂ))‖
      ‖(((N : ℂ) - (s : ℂ) * complexSqrtReal R) / (D : ℂ))‖ := by
    rw [complexSqrtReal_of_nonneg hR.le]
    let rPos : ℝ := (N + s * Real.sqrt R) / D; let rNeg : ℝ := (N - s * Real.sqrt R) / D
    have hc1 : (((N : ℂ) + (s : ℂ) * (Real.sqrt R : ℂ)) / (D : ℂ)) = (rPos : ℂ) := by
      dsimp [rPos]; push_cast; ring
    have hc2 : (((N : ℂ) - (s : ℂ) * (Real.sqrt R : ℂ)) / (D : ℂ)) = (rNeg : ℂ) := by
      dsimp [rNeg]; push_cast; ring
    rw [hc1, hc2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hNsq : D ^ 2 < N ^ 2 := by linarith [mul_pos (sq_pos_of_ne_zero hs) hR]
    have habsN : 1 < |N / D| := by
      rw [abs_div, abs_of_pos hD, one_lt_div hD]; nlinarith [sq_abs N, abs_nonneg N, hNsq]
    by_contra! hle
    have htri : |2 * (N / D)| ≤ |rPos| + |rNeg| := by
      simpa [show rPos + rNeg = 2 * (N / D) by dsimp [rPos, rNeg]; ring] using abs_add_le rPos rNeg
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)] at htri
    linarith [le_max_left |rPos| |rNeg|, le_max_right |rPos| |rNeg|]
  let a := A 0 0; let b := A 0 1; let c := A 1 0
  have ha2 : 1 < a ^ 2 := by
    dsimp [a]; rw [hA00, div_pow, one_lt_div (sq_pos_of_pos hD)]
    nlinarith [sq_pos_of_ne_zero hs, hR, hid]
  have hdet' : a ^ 2 - b * c = 1 := by
    have hd := Matrix.det_fin_two A; dsimp [a, b, c]; linarith [hd, congrArg (A 0 0 * ·) hdiag]
  have hb_ne : b ≠ 0 := fun hb0 ↦ by rw [hb0, zero_mul] at hdet'; linarith
  let δ := Real.sqrt (a ^ 2 - 1)
  have hδ_pos : 0 < δ := Real.sqrt_pos.2 (by linarith)
  have hδ_sq : δ ^ 2 = b * c := by rw [Real.sq_sqrt (by linarith)]; linarith
  let r : ℝ := if 0 ≤ a then a + δ else a - δ
  have hr_sq : (r - a) ^ 2 = b * c := by dsimp only [r]; split_ifs <;> linear_combination hδ_sq
  have hr_abs : 1 < |r| := by
    dsimp only [r]; split_ifs with ha0
    · exact lt_of_lt_of_le (by nlinarith) (le_abs_self _)
    · exact lt_of_lt_of_le (by nlinarith) (neg_le_abs _)
  let v : Fin 2 → ℝ := ![b, r - a]
  have hv_ne : v ≠ 0 := fun hv0 ↦ hb_ne (congrFun hv0 0)
  have hAv : A.mulVec v = r • v := by
    ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v, a, b]; ring
    · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, hdiag,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, v, a]
      linear_combination -hr_sq
  have heig : Module.End.HasEigenvalue A.toLin' r :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (by change A.mulVec v = r • v; exact hAv), hv_ne⟩
  have hpow (k : ℕ) : (A ^ k).mulVec v = (r ^ k) • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAv, smul_smul, ← pow_succ]
  refine ⟨hmax, ⟨r, hr_abs, heig⟩, fun C ↦ ?_⟩
  have hbern (k : ℕ) : 1 + (k : ℝ) * (|r| - 1) ≤ |r| ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast; rw [pow_succ]; nlinarith [show 0 ≤ (k : ℝ) * (|r| - 1) by positivity]
  obtain ⟨k, hk⟩ := exists_nat_gt (C / (|r| - 1))
  refine ⟨k, v, hv_ne, ?_⟩
  rw [hpow k, norm_smul, Real.norm_eq_abs, abs_pow]
  have hCk : C < |r| ^ k := lt_of_lt_of_le
    (by linarith [(div_lt_iff₀ (sub_pos.2 hr_abs)).1 hk]) (hbern k)
  exact mul_lt_mul_of_pos_right hCk (norm_pos_iff.2 hv_ne)

end PlanarSpectralHelpers

/-! ### 1. Simple Harmonic Oscillator Continuous Dynamics (Subsection 4.1, lines 338–356) -/

section ContinuousSHO

/-- Simple harmonic oscillator Lagrangian $L(q, \dot{q}) = \frac{1}{2}\dot{q}^2 -
\frac{1}{2}\omega^2 q^2$. -/
@[expose] noncomputable def shoLagrangian (om : ℝ) (qv : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * qv.2 ^ 2 - (1 / 2 : ℝ) * om ^ 2 * qv.1 ^ 2

theorem shoLagrangian_def (om : ℝ) (qv : ℝ × ℝ) :
    shoLagrangian om qv = (1 / 2 : ℝ) * qv.2 ^ 2 - (1 / 2 : ℝ) * om ^ 2 * qv.1 ^ 2 := rfl

@[simp, grind =] theorem shoLagrangian_apply (om q v : ℝ) :
    shoLagrangian om (q, v) = (1 / 2 : ℝ) * v ^ 2 - (1 / 2 : ℝ) * om ^ 2 * q ^ 2 := rfl

/-- Simple harmonic oscillator equation-of-motion residual $\ddot{q} + \omega^2 q$. -/
@[expose] def shoResidual (om : ℝ) : ℝ → ℝ → ℝ → ℝ := fun q _ q'' ↦ q'' + om ^ 2 * q

theorem shoResidual_def (om : ℝ) (q q' q'' : ℝ) : shoResidual om q q' q'' = q'' + om ^ 2 * q := rfl

/-- Exact Euler–Lagrange characterization for `shoLagrangian`: `forcedELFunctional` vanishes at `t`
iff $\ddot{q}(t) + \omega^2 q(t) = 0$. -/
theorem forcedELFunctional_shoLagrangian_eq_zero_iff (om : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    forcedELFunctional (shoLagrangian om) 0 q t = 0 ↔ deriv (deriv q) t + om ^ 2 * q t = 0 := by
  have hpos (x v : ℝ) : fderiv ℝ (fun y ↦ shoLagrangian om (y, v)) x =
      innerSL ℝ (-(om ^ 2 * x)) := by
    have hd : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * v ^ 2 - (1 / 2 : ℝ) * om ^ 2 * y ^ 2)
        (-(om ^ 2 * x)) x :=
      ((hasDerivAt_const x ((1 / 2 : ℝ) * v ^ 2)).sub
        ((hasDerivAt_pow 2 x).const_mul ((1 / 2 : ℝ) * om ^ 2))).congr_deriv (by ring)
    exact hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext_ring (by simp)) |>.fderiv
  have hvel (x v : ℝ) : fderiv ℝ (fun w ↦ shoLagrangian om (x, w)) v = innerSL ℝ v := by
    have hd : HasDerivAt (fun w : ℝ ↦ (1 / 2 : ℝ) * w ^ 2 - (1 / 2 : ℝ) * om ^ 2 * x ^ 2)
        v v :=
      (((hasDerivAt_pow 2 v).const_mul (1 / 2 : ℝ)).sub
        (hasDerivAt_const v ((1 / 2 : ℝ) * om ^ 2 * x ^ 2))).congr_deriv (by ring)
    exact hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext_ring (by simp)) |>.fderiv
  let e : ℝ ≃L[ℝ] StrongDual ℝ ℝ := (InnerProductSpace.toDual ℝ ℝ).toContinuousLinearEquiv
  have hmom : (fun s ↦ fderiv ℝ (fun v ↦ shoLagrangian om (q s, v)) (deriv q s)) =
      fun s ↦ e (deriv q s) := funext fun s ↦ hvel (q s) (deriv q s)
  have hder : deriv (fun s ↦ e (deriv q s)) t = e (deriv (deriv q) t) := by
    rw [← fderiv_apply_one_eq_deriv, ← fderiv_apply_one_eq_deriv,
      show (fun s ↦ e (deriv q s)) = e ∘ deriv q from rfl, e.comp_fderiv]
    rfl
  rw [forcedELFunctional_zero_force, hpos, hmom, hder]
  refine ⟨fun h ↦ ?_, fun h ↦ ContinuousLinearMap.ext_ring ?_⟩
  · have h1 := DFunLike.congr_fun h 1
    simp [e] at h1; linarith
  · simp [e]; linarith

/-- Discrepancy witness for the quadratic vs. linear harmonic oscillator ODE: for `om ≠ 0`,
`q(t) = cos(om * t)` solves the exact Euler–Lagrange equation of `shoLagrangian om` everywhere,
whereas the quadratic expression $\ddot{q} + \omega^2 q^2$ evaluates to $2\omega^2 \neq 0$ at
$t = \pi / \omega$. -/
theorem sho_printed_quadratic_ode_counterexample {om : ℝ} (hom : om ≠ 0) :
    let q : ℝ → ℝ := fun t ↦ Real.cos (om * t)
    ContDiff ℝ ∞ q ∧ (∀ t : ℝ, forcedELFunctional (shoLagrangian om) 0 q t = 0) ∧
      deriv (deriv q) (Real.pi / om) + om ^ 2 * (q (Real.pi / om)) ^ 2 = 2 * om ^ 2 ∧
      deriv (deriv q) (Real.pi / om) + om ^ 2 * (q (Real.pi / om)) ^ 2 ≠ 0 := by
  intro q
  have hq' : deriv q = fun t ↦ -om * Real.sin (om * t) := funext fun t ↦ by
    simpa [q, Function.comp_def, mul_comm] using (Real.hasDerivAt_cos (om * t)).scomp t
      ((hasDerivAt_id t).const_mul om) |>.deriv
  have hq'' : deriv (deriv q) = fun t ↦ -(om ^ 2) * Real.cos (om * t) := funext fun t ↦ by
    rw [hq']
    exact (((Real.hasDerivAt_sin (om * t)).scomp t
      ((hasDerivAt_id t).const_mul om)).const_mul (-om)).congr_deriv
      (by simp [smul_eq_mul]; ring) |>.deriv
  have hval : deriv (deriv q) (Real.pi / om) + om ^ 2 * (q (Real.pi / om)) ^ 2 = 2 * om ^ 2 := by
    rw [hq'']; dsimp [q]; rw [mul_div_cancel₀ _ hom, Real.cos_pi]; ring
  refine ⟨Real.contDiff_cos.comp (contDiff_const.mul contDiff_id), fun t ↦ ?_, hval, ?_⟩
  · rw [forcedELFunctional_shoLagrangian_eq_zero_iff, hq'']; dsimp [q]; ring
  · rw [hval]; exact mul_ne_zero two_ne_zero (sq_pos_of_ne_zero hom).ne'

/-- Exact analytical state-transition matrix $A_\omega(t)$ of the simple harmonic oscillator. -/
@[expose] noncomputable def shoExactMatrix (om t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos (om * t) else -Real.sin (om * t))
    else (if j = 0 then Real.sin (om * t) else Real.cos (om * t))

theorem shoExactMatrix_def (om t : ℝ) :
    shoExactMatrix om t = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then Real.cos (om * t) else -Real.sin (om * t))
      else (if j = 0 then Real.sin (om * t) else Real.cos (om * t)) := rfl

@[simp] theorem shoExactMatrix_zero_right (om : ℝ) : shoExactMatrix om 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [shoExactMatrix_def]

/-- **Exact state-transition theorem**: every `C²` solution of $\ddot{q} + \omega^2 q = 0$
satisfies `![deriv q t, om * q t] = (shoExactMatrix om t).mulVec ![deriv q 0, om * q 0]`. -/
theorem shoExactMatrix_state_transition {om : ℝ} {q : ℝ → ℝ} (hq : ContDiff ℝ 2 q)
    (hode : ∀ s : ℝ, deriv (deriv q) s + om ^ 2 * q s = 0) (t : ℝ) :
    ![deriv q t, om * q t] = (shoExactMatrix om t).mulVec ![deriv q 0, om * q 0] := by
  have hq_d : Differentiable ℝ q := hq.differentiable (by simp)
  have hq'_d : Differentiable ℝ (deriv q) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 hq).2.2.differentiable one_ne_zero
  by_cases hom : om = 0
  · subst hom
    have hc : deriv q t = deriv q 0 :=
      is_const_of_deriv_eq_zero hq'_d (fun s ↦ by simpa using hode s) t 0
    ext i; fin_cases i <;>
      simp [shoExactMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc]
  · let g : ℝ → ℝ := fun s ↦ q 0 * Real.cos (om * s) + (deriv q 0 / om) * Real.sin (om * s)
    have hg_d (s : ℝ) :
        HasDerivAt g (-om * q 0 * Real.sin (om * s) + deriv q 0 * Real.cos (om * s)) s := by
      refine ((((Real.hasDerivAt_cos (om * s)).scomp s ((hasDerivAt_id s).const_mul om)).const_mul
        (q 0)).add (((Real.hasDerivAt_sin (om * s)).scomp s
        ((hasDerivAt_id s).const_mul om)).const_mul (deriv q 0 / om))).congr_deriv ?_
      simp only [smul_eq_mul]; field_simp [hom]
    have hg' : deriv g = fun s ↦ -om * q 0 * Real.sin (om * s) + deriv q 0 * Real.cos (om * s) :=
      funext fun s ↦ (hg_d s).deriv
    have hg'_d (s : ℝ) : HasDerivAt (deriv g) (-(om ^ 2) * g s) s := by
      rw [hg']
      refine ((((Real.hasDerivAt_sin (om * s)).scomp s ((hasDerivAt_id s).const_mul om)).const_mul
        (-om * q 0)).add (((Real.hasDerivAt_cos (om * s)).scomp s
        ((hasDerivAt_id s).const_mul om)).const_mul (deriv q 0))).congr_deriv ?_
      dsimp only [g]; simp only [smul_eq_mul]; field_simp [hom]; ring
    let e : ℝ → ℝ := fun s ↦ q s - g s
    have he_d (s : ℝ) : HasDerivAt e (deriv q s - deriv g s) s :=
      (hq_d s).hasDerivAt.sub (hg_d s).differentiableAt.hasDerivAt
    have he' : deriv e = fun s ↦ deriv q s - deriv g s := funext fun s ↦ (he_d s).deriv
    have he'_d (s : ℝ) : HasDerivAt (deriv e) (-(om ^ 2) * e s) s := by
      rw [he']
      exact ((hq'_d s).hasDerivAt.sub (hg'_d s)).congr_deriv (by dsimp [e]; linarith [hode s])
    let E : ℝ → ℝ := fun s ↦ (deriv e s) ^ 2 + om ^ 2 * (e s) ^ 2
    have hE_d (s : ℝ) : HasDerivAt E 0 s :=
      ((he'_d s).pow 2 |>.add (((he_d s).pow 2).const_mul (om ^ 2))).congr_deriv
        (by rw [he']; ring)
    have hEt : E t = 0 := by
      rw [is_const_of_deriv_eq_zero (fun s ↦ (hE_d s).differentiableAt)
        (fun s ↦ (hE_d s).deriv) t 0]; dsimp [E, e]; rw [he']; simp [g, hg']
    have he_t : e t = 0 := sq_eq_zero_iff.1 ((mul_eq_zero.1
      (by dsimp [E] at hEt; nlinarith [sq_nonneg (deriv e t), sq_nonneg (om * e t)] :
        om ^ 2 * (e t) ^ 2 = 0)).resolve_left (sq_pos_of_ne_zero hom).ne')
    have he'_t : deriv e t = 0 := by dsimp [E] at hEt; rw [he_t] at hEt; simpa using hEt
    have hqt : q t = g t := sub_eq_zero.1 he_t
    have hvt : deriv q t = deriv g t := sub_eq_zero.1 (by rwa [he'] at he'_t)
    ext i; fin_cases i
    · simp [shoExactMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hvt, hg']; ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, shoExactMatrix_def,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, one_ne_zero, ↓reduceIte,
        hqt, g]; field_simp [hom]; ring

/-- Orthogonality $A_\omega A_\omega^\top = I$ of `shoExactMatrix`. -/
theorem shoExactMatrix_mul_transpose (om t : ℝ) :
    shoExactMatrix om t * (shoExactMatrix om t).transpose = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [shoExactMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
  · linarith [Real.cos_sq_add_sin_sq (om * t)]
  · ring
  · ring
  · linarith [Real.cos_sq_add_sin_sq (om * t)]

/-- Determinant $\det A_\omega = 1$ of `shoExactMatrix`. -/
@[simp] theorem det_shoExactMatrix (om t : ℝ) : (shoExactMatrix om t).det = 1 := by
  rw [Matrix.det_fin_two]; simp [shoExactMatrix_def]; linarith [Real.cos_sq_add_sin_sq (om * t)]

/-- Complex eigenvalues of `shoExactMatrix om t` are $e^{\pm i \omega t}$. -/
theorem hasEigenvalue_shoExactMatrix_iff (om t : ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue (((shoExactMatrix om t).map (algebraMap ℝ ℂ)).toLin') μ ↔
      μ = Complex.exp (Complex.I * om * t) ∨ μ = Complex.exp (-Complex.I * om * t) := by
  refine complex_eigenvalue_iff_roots (shoExactMatrix om t) ?_ ?_ μ
  · rw [Matrix.trace_fin_two, show Complex.I * om * t = ((om * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, show -Complex.I * om * t = (((-(om * t) : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_mul_I, Complex.exp_mul_I]
    simp [shoExactMatrix_def]; ring
  · rw [det_shoExactMatrix, ← Complex.exp_add]
    simp

/-- Both complex eigenvalues $e^{\pm i \omega t}$ of `shoExactMatrix om t` lie on the unit
circle. -/
theorem norm_shoExactEig (om t : ℝ) :
    ‖Complex.exp (Complex.I * om * t)‖ = 1 ∧ ‖Complex.exp (-Complex.I * om * t)‖ = 1 :=
  ⟨by rw [show Complex.I * om * t = ((om * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (om * t),
   by rw [show -Complex.I * om * t = ((-(om * t) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (-(om * t))⟩

end ContinuousSHO

/-! ### 2. One-Step Variational Amplification Matrix & Stability (lines 357–372, 386) -/

section OneStepVariationalSHO

private theorem deriv_of_quad_eq {f : ℝ → ℝ} {A B x : ℝ}
    (hf : ∀ w, f w - f 0 = A * w ^ 2 + B * w) : deriv f x = 2 * A * x + B := by
  have hf' : f = fun w ↦ A * w ^ 2 + B * w + f 0 := funext fun w ↦ by linarith [hf w]
  rw [hf']
  exact (((((hasDerivAt_pow 2 x).const_mul A).congr_deriv (by ring)).add
    (((hasDerivAt_id x).const_mul B).congr_deriv (by ring))).add_const (f 0)).deriv

/-- Exact closed-form cubic Hermite discrete action $S_{\mathrm{d}}(q_0, v_0, q_1, v_1)$ of the
simple harmonic oscillator over `[0, dt]` (`dt ≠ 0`). -/
theorem oneStepDiscreteAction_shoLagrangian (om : ℝ) {dt : ℝ} (hdt : dt ≠ 0) (q₀ v₀ q₁ v₁ : ℝ) :
    oneStepDiscreteAction (shoLagrangian om) dt q₀ v₀ q₁ v₁ =
      (1 / 2 : ℝ) * ((6 / (5 * dt)) * (q₀ - q₁) ^ 2 + (1 / 5 : ℝ) * (q₀ - q₁) * (v₀ + v₁) +
          (2 * dt / 15) * (v₀ ^ 2 + v₁ ^ 2) - (dt / 15) * v₀ * v₁) -
        (1 / 2 : ℝ) * om ^ 2 * ((13 * dt / 35) * (q₀ ^ 2 + q₁ ^ 2) + (9 * dt / 35) * q₀ * q₁ +
          (11 * dt ^ 2 / 105) * (q₀ * v₀ - q₁ * v₁) + (13 * dt ^ 2 / 210) * (q₁ * v₀ - q₀ * v₁) +
          (dt ^ 3 / 105) * (v₀ ^ 2 + v₁ ^ 2) - (dt ^ 3 / 70) * v₀ * v₁) := by
  let qd := panelCubicHermite dt q₀ v₀ q₁ v₁
  have hc := contDiff_panelCubicHermite (E := ℝ) dt q₀ v₀ q₁ v₁
  have hi1 : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * (deriv qd t) ^ 2) volume 0 dt :=
    (continuous_const.mul ((hc.continuous_deriv (by simp)).pow 2)).intervalIntegrable 0 dt
  have hi2 : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * om ^ 2 * (qd t) ^ 2) volume 0 dt :=
    (continuous_const.mul (hc.continuous.pow 2)).intervalIntegrable 0 dt
  have hkin := integral_inner_deriv_panelCubicHermite_self hdt q₀ v₀ q₁ v₁
  simp only [RCLike.inner_apply, conj_trivial] at hkin
  have hkin' : (∫ t in (0 : ℝ)..dt, (deriv qd t) ^ 2) =
      (6 / (5 * dt)) * (q₀ - q₁) ^ 2 + (1 / 5 : ℝ) * (q₀ - q₁) * (v₀ + v₁) +
        (2 * dt / 15) * (v₀ ^ 2 + v₁ ^ 2) - (dt / 15) * v₀ * v₁ := by
    dsimp only [qd]; simp_rw [sq]; rw [hkin]; ring
  rw [oneStepDiscreteAction_def]
  change (∫ t in (0 : ℝ)..dt,
      ((1 / 2 : ℝ) * (deriv qd t) ^ 2 - (1 / 2 : ℝ) * om ^ 2 * (qd t) ^ 2)) = _
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hkin', integral_panelCubicHermite_sq hdt]

/-- Strictly positive denominator $D(z) = 2z^4 + 18z^2 + 420$ of `shoVariationalAmpMatrix`. -/
@[expose] def shoVariationalDenom (z : ℝ) : ℝ := 2 * z ^ 4 + 18 * z ^ 2 + 420

theorem shoVariationalDenom_pos (z : ℝ) : 0 < shoVariationalDenom z := by
  dsimp [shoVariationalDenom]; positivity

/-- Exact amplification matrix $A_z$ of the cubic Hermite one-step variational integrator for the
simple harmonic oscillator (`z = dt * om`). -/
@[expose] noncomputable def shoVariationalAmpMatrix (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then (7 * z ^ 4 - 192 * z ^ 2 + 420) / shoVariationalDenom z
      else 15 * z * (3 * z ^ 2 - 28) / shoVariationalDenom z
    else
      if j = 0 then z * (z ^ 4 - 52 * z ^ 2 + 420) / shoVariationalDenom z
      else (7 * z ^ 4 - 192 * z ^ 2 + 420) / shoVariationalDenom z

theorem shoVariationalAmpMatrix_def (z : ℝ) :
    shoVariationalAmpMatrix z = Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then (7 * z ^ 4 - 192 * z ^ 2 + 420) / shoVariationalDenom z
        else 15 * z * (3 * z ^ 2 - 28) / shoVariationalDenom z
      else
        if j = 0 then z * (z ^ 4 - 52 * z ^ 2 + 420) / shoVariationalDenom z
        else (7 * z ^ 4 - 192 * z ^ 2 + 420) / shoVariationalDenom z := rfl

@[simp] theorem shoVariationalAmpMatrix_zero : shoVariationalAmpMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [shoVariationalAmpMatrix_def, shoVariationalDenom]

/-- **Exact equivalence between `IsScalarOneStepVariationalStep` and `shoVariationalAmpMatrix`**
for `0 < dt` and `0 < om` (`z = dt * om`). -/
theorem isScalarOneStepVariationalStep_shoLagrangian_iff {dt om : ℝ} (hdt : 0 < dt) (hom : 0 < om)
    (q₀ v₀ q₁ v₁ : ℝ) :
    IsScalarOneStepVariationalStep (shoLagrangian om) 0 dt q₀ v₀ q₁ v₁ ↔
      ![v₁, om * q₁] = (shoVariationalAmpMatrix (dt * om)).mulVec ![v₀, om * q₀] := by
  have hd0 : deriv (fun w₀ ↦ oneStepDiscreteAction (shoLagrangian om) dt q₀ w₀ q₁ v₁) v₀ =
      (1 / 10 : ℝ) * (q₀ - q₁) + (2 * dt / 15) * v₀ - (dt / 30) * v₁ -
        om ^ 2 * ((11 * dt ^ 2 / 210) * q₀ + (13 * dt ^ 2 / 420) * q₁ +
          (dt ^ 3 / 105) * v₀ - (dt ^ 3 / 140) * v₁) := by
    rw [deriv_of_quad_eq (A := dt / 15 - om ^ 2 * dt ^ 3 / 210)
      (B := (1 / 10 : ℝ) * (q₀ - q₁) - (dt / 30) * v₁ -
        om ^ 2 * ((11 * dt ^ 2 / 210) * q₀ + (13 * dt ^ 2 / 420) * q₁ - (dt ^ 3 / 140) * v₁))
      (fun w₀ ↦ by simp only [oneStepDiscreteAction_shoLagrangian om hdt.ne']; ring)]; ring
  have hd1 : deriv (fun w₁ ↦ oneStepDiscreteAction (shoLagrangian om) dt q₀ v₀ q₁ w₁) v₁ =
      (1 / 10 : ℝ) * (q₀ - q₁) - (dt / 30) * v₀ + (2 * dt / 15) * v₁ -
        om ^ 2 * (-(13 * dt ^ 2 / 420) * q₀ - (11 * dt ^ 2 / 210) * q₁ -
          (dt ^ 3 / 140) * v₀ + (dt ^ 3 / 105) * v₁) := by
    rw [deriv_of_quad_eq (A := dt / 15 - om ^ 2 * dt ^ 3 / 210)
      (B := (1 / 10 : ℝ) * (q₀ - q₁) - (dt / 30) * v₀ -
        om ^ 2 * (-(13 * dt ^ 2 / 420) * q₀ - (11 * dt ^ 2 / 210) * q₁ - (dt ^ 3 / 140) * v₀))
      (fun w₁ ↦ by simp only [oneStepDiscreteAction_shoLagrangian om hdt.ne']; ring)]; ring
  rw [isScalarOneStepVariationalStep_zero_force, hd0, hd1]
  set z := dt * om
  have hz : 0 < z := mul_pos hdt hom
  have hD : shoVariationalDenom z ≠ 0 := (shoVariationalDenom_pos z).ne'
  have hmvec : ![v₁, om * q₁] = (shoVariationalAmpMatrix z).mulVec ![v₀, om * q₀] ↔
      shoVariationalDenom z * v₁ =
          (7 * z ^ 4 - 192 * z ^ 2 + 420) * v₀ + 15 * z * (3 * z ^ 2 - 28) * (om * q₀) ∧
        shoVariationalDenom z * (om * q₁) =
          z * (z ^ 4 - 52 * z ^ 2 + 420) * v₀ + (7 * z ^ 4 - 192 * z ^ 2 + 420) * (om * q₀) := by
    refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
    · have h0 := congrFun h 0; have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, shoVariationalAmpMatrix_def,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, one_ne_zero, ↓reduceIte]
        at h0 h1
      exact ⟨by field_simp [hD] at h0; linear_combination h0,
        by field_simp [hD] at h1; linear_combination h1⟩
    · ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          shoVariationalAmpMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, one_ne_zero, ↓reduceIte] <;> field_simp [hD]
      · linear_combination h0
      · linear_combination h1
  rw [hmvec]; dsimp only [shoVariationalDenom]
  constructor
  · rintro ⟨e0, e1⟩
    have e0' : z * (3 * z ^ 2 - 14) * v₁ - (13 * z ^ 2 + 42) * (om * q₁) =
        z * (4 * z ^ 2 - 56) * v₀ + (22 * z ^ 2 - 42) * (om * q₀) := by
      dsimp only [z]; linear_combination 420 * om * e0
    have e1' : z * (56 - 4 * z ^ 2) * v₁ + (22 * z ^ 2 - 42) * (om * q₁) =
        -z * (3 * z ^ 2 - 14) * v₀ - (13 * z ^ 2 + 42) * (om * q₀) := by
      dsimp only [z]; linear_combination 420 * om * e1
    have hv1 : 7 * z * ((2 * z ^ 4 + 18 * z ^ 2 + 420) * v₁ -
        ((7 * z ^ 4 - 192 * z ^ 2 + 420) * v₀ + 15 * z * (3 * z ^ 2 - 28) * (om * q₀))) = 0 := by
      linear_combination (22 * z ^ 2 - 42) * e0' + (13 * z ^ 2 + 42) * e1'
    have hq1 : 7 * z * ((2 * z ^ 4 + 18 * z ^ 2 + 420) * (om * q₁) -
        (z * (z ^ 4 - 52 * z ^ 2 + 420) * v₀ +
          (7 * z ^ 4 - 192 * z ^ 2 + 420) * (om * q₀))) = 0 := by
      linear_combination -z * (56 - 4 * z ^ 2) * e0' + z * (3 * z ^ 2 - 14) * e1'
    have h7z : 7 * z ≠ 0 := mul_ne_zero (by norm_num) hz.ne'
    exact ⟨sub_eq_zero.1 ((mul_eq_zero.1 hv1).resolve_left h7z),
      sub_eq_zero.1 ((mul_eq_zero.1 hq1).resolve_left h7z)⟩
  · rintro ⟨hv1, hq1⟩
    have e0' := (mul_eq_zero.1 (by
        linear_combination z * (3 * z ^ 2 - 14) * hv1 - (13 * z ^ 2 + 42) * hq1 :
      (2 * z ^ 4 + 18 * z ^ 2 + 420) *
        (z * (3 * z ^ 2 - 14) * v₁ - (13 * z ^ 2 + 42) * (om * q₁) -
          (z * (4 * z ^ 2 - 56) * v₀ + (22 * z ^ 2 - 42) * (om * q₀))) = 0)).resolve_left hD
    have e1' := (mul_eq_zero.1 (by
        linear_combination z * (56 - 4 * z ^ 2) * hv1 + (22 * z ^ 2 - 42) * hq1 :
      (2 * z ^ 4 + 18 * z ^ 2 + 420) *
        (z * (56 - 4 * z ^ 2) * v₁ + (22 * z ^ 2 - 42) * (om * q₁) -
          (-z * (3 * z ^ 2 - 14) * v₀ - (13 * z ^ 2 + 42) * (om * q₀))) = 0)).resolve_left hD
    have h420 : 420 * om ≠ 0 := mul_ne_zero (by norm_num) hom.ne'
    refine ⟨mul_left_cancel₀ h420 ?_, mul_left_cancel₀ h420 ?_⟩
    · dsimp only [z] at e0'; linear_combination e0'
    · dsimp only [z] at e1'; linear_combination e1'

/-- Unconditional existence and uniqueness of `(q₁, v₁)` for the one-step variational integrator
on `shoLagrangian om` for every `dt > 0` and `om > 0`. -/
theorem existsUnique_shoVariationalStep {dt om : ℝ} (hdt : 0 < dt) (hom : 0 < om) (q₀ v₀ : ℝ) :
    ∃! qv₁ : ℝ × ℝ, IsScalarOneStepVariationalStep (shoLagrangian om) 0 dt q₀ v₀ qv₁.1 qv₁.2 := by
  let y := (shoVariationalAmpMatrix (dt * om)).mulVec ![v₀, om * q₀]
  refine ⟨(y 1 / om, y 0), ?_, fun ⟨q₁, v₁⟩ hstep ↦ ?_⟩
  · dsimp only; rw [isScalarOneStepVariationalStep_shoLagrangian_iff hdt hom]
    ext i; fin_cases i <;> simp [y, mul_div_cancel₀ _ hom.ne']
  · dsimp only at hstep; rw [isScalarOneStepVariationalStep_shoLagrangian_iff hdt hom] at hstep
    have h0 := congrFun hstep 0; have h1 := congrFun hstep 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext; · dsimp [y]; rw [← h1, mul_div_cancel_left₀ _ hom.ne']
    · exact h0

/-- Variational amplification matrix expression carrying the Petrov–Galerkin numerator in entry
`(1, 1)`. -/
@[expose] noncomputable def printedShoVariationalAmpMatrix (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then (7 * z ^ 4 - 192 * z ^ 2 + 420) / shoVariationalDenom z
      else 15 * z * (3 * z ^ 2 - 28) / shoVariationalDenom z
    else
      if j = 0 then z * (z ^ 4 - 52 * z ^ 2 + 420) / shoVariationalDenom z
      else (3 * z ^ 4 - 104 * z ^ 2 + 240) / shoVariationalDenom z

/-- Discrepancy witness for `printedShoVariationalAmpMatrix`: its `(1, 1)` entry equals
`4 / 7 ≠ 1` at `z = 0`, and it violates `IsScalarOneStepVariationalStep` at `dt = 1, om = 1`. -/
theorem printedShoVariationalAmpMatrix_counterexample :
    printedShoVariationalAmpMatrix 0 1 1 = 4 / 7 ∧ printedShoVariationalAmpMatrix 0 ≠ 1 ∧
      ¬ IsScalarOneStepVariationalStep (shoLagrangian 1) 0 1 1 0
          ((printedShoVariationalAmpMatrix 1).mulVec ![0, 1] 1)
          ((printedShoVariationalAmpMatrix 1).mulVec ![0, 1] 0) := by
  refine ⟨by norm_num [printedShoVariationalAmpMatrix, shoVariationalDenom], fun h ↦ ?_, ?_⟩
  · have h11 := congrFun (congrFun h 1) 1
    norm_num [printedShoVariationalAmpMatrix, shoVariationalDenom] at h11
  · rw [isScalarOneStepVariationalStep_shoLagrangian_iff zero_lt_one zero_lt_one]
    intro h; have h1 := congrFun h 1
    norm_num [printedShoVariationalAmpMatrix, shoVariationalAmpMatrix_def, shoVariationalDenom,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1

/-- Discrepancy witness for the variational half-trace numerator: at `z = 1`,
`17 * z ^ 4 - 192 * z ^ 2 + 420` differs from
`shoVariationalDenom 1 * (shoVariationalAmpMatrix 1).trace / 2`. -/
theorem printedShoVariationalTrace_counterexample :
    (∀ z : ℝ, shoVariationalDenom z * (shoVariationalAmpMatrix z).trace / 2 =
      7 * z ^ 4 - 192 * z ^ 2 + 420) ∧
      (17 * (1 : ℝ) ^ 4 - 192 * (1 : ℝ) ^ 2 + 420) ≠
        shoVariationalDenom 1 * (shoVariationalAmpMatrix 1).trace / 2 := by
  have htr (z : ℝ) : shoVariationalDenom z * (shoVariationalAmpMatrix z).trace / 2 =
      7 * z ^ 4 - 192 * z ^ 2 + 420 := by
    have hD := (shoVariationalDenom_pos z).ne'
    rw [Matrix.trace_fin_two]
    simp only [shoVariationalAmpMatrix_def, Matrix.of_apply, one_ne_zero, ↓reduceIte]
    field_simp [hD]; ring
  exact ⟨htr, by rw [htr 1]; norm_num⟩

/-- Exact unimodularity $\det A_z = 1$ of `shoVariationalAmpMatrix z` for all `z : ℝ`. -/
@[simp] theorem det_shoVariationalAmpMatrix (z : ℝ) : (shoVariationalAmpMatrix z).det = 1 := by
  have hD := (shoVariationalDenom_pos z).ne'
  rw [Matrix.det_fin_two]; simp only [shoVariationalAmpMatrix_def, Matrix.of_apply, one_ne_zero,
    ↓reduceIte]; dsimp only [shoVariationalDenom] at hD ⊢; field_simp [hD]; ring

/-- Quartic discriminant factor $15(z^2 - 10)(3z^2 - 28)(z^2 - 42)$ of `shoVariationalAmpMatrix`. -/
@[expose] def shoVariationalRadicand (z : ℝ) : ℝ :=
  15 * (z ^ 2 - 10) * (3 * z ^ 2 - 28) * (z ^ 2 - 42)

/-- Plus-branch eigenvalue $\lambda_+(z)$ of `shoVariationalAmpMatrix z`. -/
@[expose] noncomputable def shoVariationalEigPlus (z : ℝ) : ℂ :=
  ((7 * z ^ 4 - 192 * z ^ 2 + 420 : ℝ) + (z : ℂ) * complexSqrtReal (shoVariationalRadicand z)) /
    (shoVariationalDenom z : ℂ)

/-- Minus-branch eigenvalue $\lambda_-(z)$ of `shoVariationalAmpMatrix z`. -/
@[expose] noncomputable def shoVariationalEigMinus (z : ℝ) : ℂ :=
  ((7 * z ^ 4 - 192 * z ^ 2 + 420 : ℝ) - (z : ℂ) * complexSqrtReal (shoVariationalRadicand z)) /
    (shoVariationalDenom z : ℂ)

/-- Exact complex eigenvalue characterization of `shoVariationalAmpMatrix z` for all `z : ℝ`. -/
theorem hasEigenvalue_shoVariationalAmpMatrix_iff (z : ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue (((shoVariationalAmpMatrix z).map (algebraMap ℝ ℂ)).toLin') μ ↔
      μ = shoVariationalEigPlus z ∨ μ = shoVariationalEigMinus z := by
  have hD : (shoVariationalDenom z : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (shoVariationalDenom_pos z).ne'
  refine complex_eigenvalue_iff_roots (shoVariationalAmpMatrix z) ?_ ?_ μ
  · rw [Matrix.trace_fin_two]; simp only [shoVariationalEigPlus, shoVariationalEigMinus,
      shoVariationalAmpMatrix_def, Matrix.of_apply, one_ne_zero, ↓reduceIte]
    push_cast; field_simp [hD]; ring
  · rw [det_shoVariationalAmpMatrix]; dsimp only [shoVariationalEigPlus, shoVariationalEigMinus]
    rw [div_mul_div_comm, show ((7 * z ^ 4 - 192 * z ^ 2 + 420 : ℝ) +
        (z : ℂ) * complexSqrtReal (shoVariationalRadicand z)) *
        ((7 * z ^ 4 - 192 * z ^ 2 + 420 : ℝ) -
          (z : ℂ) * complexSqrtReal (shoVariationalRadicand z)) =
        ((7 * z ^ 4 - 192 * z ^ 2 + 420 : ℝ) : ℂ) ^ 2 -
          (z : ℂ) ^ 2 * complexSqrtReal (shoVariationalRadicand z) ^ 2 by ring, complexSqrtReal_sq]
    push_cast; field_simp [hD]
    dsimp only [shoVariationalRadicand, shoVariationalDenom]; push_cast; ring

/-- **Complete spectral and uniform power stability of the one-step variational integrator** on
`0 < z < √(28/3)` and `√10 < z < √42`. -/
theorem shoVariational_stable_of_mem_region {z : ℝ}
    (hz : (0 < z ∧ z < Real.sqrt (28 / 3)) ∨ (Real.sqrt 10 < z ∧ z < Real.sqrt 42)) :
    ‖shoVariationalEigPlus z‖ = 1 ∧ ‖shoVariationalEigMinus z‖ = 1 ∧
      shoVariationalEigPlus z ≠ shoVariationalEigMinus z ∧
      ∃ C > 0, ∀ (k : ℕ) (w : Fin 2 → ℝ),
        ‖((shoVariationalAmpMatrix z) ^ k).mulVec w‖ ≤ C * ‖w‖ := by
  have hz_pos : 0 < z :=
    hz.elim (·.1) fun h ↦ lt_trans (Real.sqrt_pos.2 (by norm_num)) h.1
  have hR_neg : shoVariationalRadicand z < 0 := by
    rw [show shoVariationalRadicand z = 45 * (z ^ 2 - 28 / 3) * (z ^ 2 - 10) * (z ^ 2 - 42) by
      dsimp [shoVariationalRadicand]; ring]
    refine cubic_radicand_neg (by norm_num) (by norm_num) (by norm_num) ?_
    exact hz.imp (fun h ↦ sq_lt_of_lt_sqrt hz_pos.le (hc := by norm_num) h.2)
      fun h ↦ ⟨lt_sq_of_sqrt_lt (hc := by norm_num) h.1,
        sq_lt_of_lt_sqrt hz_pos.le (hc := by norm_num) h.2⟩
  exact symm_amp_stable (by simp [shoVariationalAmpMatrix_def]) (det_shoVariationalAmpMatrix z)
    (by simp [shoVariationalAmpMatrix_def]) (shoVariationalDenom_pos z) hz_pos.ne' hR_neg
    (by dsimp [shoVariationalRadicand, shoVariationalDenom]; ring)

/-- Primary time-step linear stability for the one-step variational method:
`0 < dt < √(28/3) / om`. -/
theorem shoVariational_dt_stable {dt om : ℝ} (hom : 0 < om) (hdt : 0 < dt)
    (hlim : dt < Real.sqrt (28 / 3) / om) :
    ‖shoVariationalEigPlus (dt * om)‖ = 1 ∧ ‖shoVariationalEigMinus (dt * om)‖ = 1 ∧
      shoVariationalEigPlus (dt * om) ≠ shoVariationalEigMinus (dt * om) ∧
      ∃ C > 0, ∀ (k : ℕ) (w : Fin 2 → ℝ),
        ‖((shoVariationalAmpMatrix (dt * om)) ^ k).mulVec w‖ ≤ C * ‖w‖ :=
  shoVariational_stable_of_mem_region (Or.inl ⟨mul_pos hdt hom, (lt_div_iff₀ hom).1 hlim⟩)

/-- Multi-step trajectory representation and uniform boundedness for the one-step variational
integrator on the simple harmonic oscillator when `0 < dt < √(28/3) / om`. -/
theorem shoVariational_trajectory_stable {dt om : ℝ} (hom : 0 < om) (hdt : 0 < dt)
    (hlim : dt < Real.sqrt (28 / 3) / om) {q v : ℕ → ℝ}
    (htraj : ∀ k : ℕ, IsScalarOneStepVariationalStep (shoLagrangian om) 0 dt
      (q k) (v k) (q (k + 1)) (v (k + 1))) :
    (∀ k : ℕ, ![v k, om * q k] =
        ((shoVariationalAmpMatrix (dt * om)) ^ k).mulVec ![v 0, om * q 0]) ∧
      ∃ C > 0, ∀ k : ℕ, ‖![v k, om * q k]‖ ≤ C * ‖![v 0, om * q 0]‖ := by
  have hvec : ∀ k : ℕ, ![v k, om * q k] =
      ((shoVariationalAmpMatrix (dt * om)) ^ k).mulVec ![v 0, om * q 0] := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := (isScalarOneStepVariationalStep_shoLagrangian_iff hdt hom
        (q k) (v k) (q (k + 1)) (v (k + 1))).1 (htraj k)
      rw [hstep, ih, Matrix.mulVec_mulVec, ← pow_succ']
  obtain ⟨_, _, _, C, hC, hbound⟩ := shoVariational_dt_stable hom hdt hlim
  exact ⟨hvec, C, hC, fun k ↦ by rw [hvec k]; exact hbound k ![v 0, om * q 0]⟩

/-- **Instability of the one-step variational integrator** on `√(28/3) < z < √10` and `z > √42`:
real eigenvalue of modulus `> 1` and unbounded matrix powers. -/
theorem shoVariational_unstable_of_mem_region {z : ℝ}
    (hz : (Real.sqrt (28 / 3) < z ∧ z < Real.sqrt 10) ∨ Real.sqrt 42 < z) :
    1 < max ‖shoVariationalEigPlus z‖ ‖shoVariationalEigMinus z‖ ∧
      (∃ r : ℝ, 1 < |r| ∧ Module.End.HasEigenvalue (shoVariationalAmpMatrix z).toLin' r) ∧
      ∀ C : ℝ, ∃ (k : ℕ) (w : Fin 2 → ℝ),
        w ≠ 0 ∧ C * ‖w‖ < ‖((shoVariationalAmpMatrix z) ^ k).mulVec w‖ := by
  have hz_pos : 0 < z := hz.elim (fun h ↦ lt_trans (Real.sqrt_pos.2 (by norm_num)) h.1)
    fun h ↦ lt_trans (Real.sqrt_pos.2 (by norm_num)) h
  have hR_pos : 0 < shoVariationalRadicand z := by
    rw [show shoVariationalRadicand z = 45 * (z ^ 2 - 28 / 3) * (z ^ 2 - 10) * (z ^ 2 - 42) by
      dsimp [shoVariationalRadicand]; ring]
    refine cubic_radicand_pos (by norm_num) (by norm_num) (by norm_num) ?_
    exact hz.imp (fun h ↦ ⟨lt_sq_of_sqrt_lt (hc := by norm_num) h.1,
        sq_lt_of_lt_sqrt hz_pos.le (hc := by norm_num) h.2⟩)
      fun h ↦ lt_sq_of_sqrt_lt (hc := by norm_num) h
  exact symm_amp_unstable (by simp [shoVariationalAmpMatrix_def]) (det_shoVariationalAmpMatrix z)
    (by simp [shoVariationalAmpMatrix_def]) (shoVariationalDenom_pos z) hz_pos.ne' hR_pos
    (by dsimp [shoVariationalRadicand, shoVariationalDenom]; ring)

end OneStepVariationalSHO

/-! ### 3. One-Step Petrov–Galerkin Amplification Matrix & Stability (lines 373–378, 386) -/

section OneStepGalerkinSHO

/-- Strictly positive denominator $D_1(z) = z^4 + 16z^2 + 240$ of `shoGalerkinAmpMatrix`. -/
@[expose] def shoGalerkinDenom (z : ℝ) : ℝ := z ^ 4 + 16 * z ^ 2 + 240

theorem shoGalerkinDenom_pos (z : ℝ) : 0 < shoGalerkinDenom z := by
  dsimp [shoGalerkinDenom]; positivity

/-- Exact amplification matrix $A_z$ of the cubic Hermite one-step Petrov–Galerkin integrator for
the simple harmonic oscillator (`z = dt * om`). -/
@[expose] noncomputable def shoGalerkinAmpMatrix (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then (3 * z ^ 4 - 104 * z ^ 2 + 240) / shoGalerkinDenom z
      else 24 * z * (z ^ 2 - 10) / shoGalerkinDenom z
    else
      if j = 0 then z * (z ^ 4 - 72 * z ^ 2 + 720) / (3 * shoGalerkinDenom z)
      else (3 * z ^ 4 - 104 * z ^ 2 + 240) / shoGalerkinDenom z

theorem shoGalerkinAmpMatrix_def (z : ℝ) :
    shoGalerkinAmpMatrix z = Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then (3 * z ^ 4 - 104 * z ^ 2 + 240) / shoGalerkinDenom z
        else 24 * z * (z ^ 2 - 10) / shoGalerkinDenom z
      else
        if j = 0 then z * (z ^ 4 - 72 * z ^ 2 + 720) / (3 * shoGalerkinDenom z)
        else (3 * z ^ 4 - 104 * z ^ 2 + 240) / shoGalerkinDenom z := rfl

@[simp] theorem shoGalerkinAmpMatrix_zero : shoGalerkinAmpMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [shoGalerkinAmpMatrix_def, shoGalerkinDenom]

/-- **Exact equivalence between `IsScalarOneStepGalerkinStep` and `shoGalerkinAmpMatrix`** for
`0 < dt` and `0 < om` (`z = dt * om`). -/
theorem isScalarOneStepGalerkinStep_shoResidual_iff {dt om : ℝ} (hdt : 0 < dt) (hom : 0 < om)
    (q₀ v₀ q₁ v₁ : ℝ) :
    IsScalarOneStepGalerkinStep (shoResidual om) dt q₀ v₀ q₁ v₁ ↔
      ![v₁, om * q₁] = (shoGalerkinAmpMatrix (dt * om)).mulVec ![v₀, om * q₀] := by
  let qd := panelCubicHermite dt q₀ v₀ q₁ v₁
  have hc := contDiff_panelCubicHermite (E := ℝ) dt q₀ v₀ q₁ v₁
  have hc'' : Continuous (iteratedDeriv 2 qd) := by
    rw [show iteratedDeriv 2 qd = deriv (deriv qd) from funext fun _ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one] ]
    exact (((contDiff_succ_iff_deriv (n := 1)).1 (hc.of_le (by simp))).2.2).continuous_deriv le_rfl
  have hp1_c : Continuous (fun t : ℝ ↦ (2 * t - dt) / dt) := by fun_prop
  have h_i0a : IntervalIntegrable (fun t ↦ iteratedDeriv 2 qd t) volume 0 dt :=
    hc''.intervalIntegrable 0 dt
  have h_i0b : IntervalIntegrable (fun t ↦ om ^ 2 * qd t) volume 0 dt :=
    (continuous_const.mul hc.continuous).intervalIntegrable 0 dt
  have hi_p0 : (∫ t in (0 : ℝ)..dt, (iteratedDeriv 2 qd t + om ^ 2 * qd t)) =
      (v₁ - v₀) + om ^ 2 * ((dt / 2) * (q₀ + q₁) + (dt ^ 2 / 12) * (v₀ - v₁)) := by
    rw [intervalIntegral.integral_add h_i0a h_i0b, intervalIntegral.integral_const_mul]
    dsimp only [qd]
    rw [integral_iteratedDeriv_two_panelCubicHermite hdt.ne',
      integral_panelCubicHermite hdt.ne']
    simp [smul_eq_mul]
  have h_i1a :
      IntervalIntegrable (fun t ↦ ((2 * t - dt) / dt) • iteratedDeriv 2 qd t) volume 0 dt :=
    (hp1_c.smul hc'').intervalIntegrable 0 dt
  have h_i1b : IntervalIntegrable (fun t ↦ om ^ 2 * (((2 * t - dt) / dt) • qd t)) volume 0 dt :=
    (continuous_const.mul (hp1_c.smul hc.continuous)).intervalIntegrable 0 dt
  have hi_p1 :
      (∫ t in (0 : ℝ)..dt, ((2 * t - dt) / dt) * (iteratedDeriv 2 qd t + om ^ 2 * qd t)) =
      ((2 / dt) * (q₀ - q₁) + v₀ + v₁) +
        om ^ 2 * ((dt / 5) * (q₁ - q₀) - (dt ^ 2 / 60) * (v₀ + v₁)) := by
    rw [show (fun t ↦ ((2 * t - dt) / dt) * (iteratedDeriv 2 qd t + om ^ 2 * qd t)) =
        fun t ↦ ((2 * t - dt) / dt) • iteratedDeriv 2 qd t +
          om ^ 2 * (((2 * t - dt) / dt) • qd t)
        from funext fun _ ↦ by simp [smul_eq_mul]; ring,
      intervalIntegral.integral_add h_i1a h_i1b, intervalIntegral.integral_const_mul]
    dsimp only [qd]
    rw [integral_p1_smul_iteratedDeriv_two_panelCubicHermite hdt.ne',
      integral_p1_smul_panelCubicHermite hdt.ne']
    simp [smul_eq_mul]
  rw [isScalarOneStepGalerkinStep_iff]
  change (∫ t in (0 : ℝ)..dt, (iteratedDeriv 2 qd t + om ^ 2 * qd t)) = 0 ∧
    (∫ t in (0 : ℝ)..dt, ((2 * t - dt) / dt) * (iteratedDeriv 2 qd t + om ^ 2 * qd t)) = 0 ↔ _
  rw [hi_p0, hi_p1]
  set z := dt * om
  have hD : shoGalerkinDenom z ≠ 0 := (shoGalerkinDenom_pos z).ne'
  have hmvec : ![v₁, om * q₁] = (shoGalerkinAmpMatrix z).mulVec ![v₀, om * q₀] ↔
      shoGalerkinDenom z * v₁ =
          (3 * z ^ 4 - 104 * z ^ 2 + 240) * v₀ + 24 * z * (z ^ 2 - 10) * (om * q₀) ∧
        3 * shoGalerkinDenom z * (om * q₁) =
          z * (z ^ 4 - 72 * z ^ 2 + 720) * v₀ +
            3 * (3 * z ^ 4 - 104 * z ^ 2 + 240) * (om * q₀) := by
    refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
    · have h0 := congrFun h 0; have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, shoGalerkinAmpMatrix_def, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Matrix.of_apply, one_ne_zero, ↓reduceIte] at h0 h1
      exact ⟨by field_simp [hD] at h0; linear_combination h0,
        by field_simp [hD] at h1; linear_combination h1⟩
    · ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          shoGalerkinAmpMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          one_ne_zero, ↓reduceIte] <;> field_simp [hD]
      · linear_combination h0
      · linear_combination h1
  rw [hmvec]; dsimp only [shoGalerkinDenom]
  have hdt2 : dt * (2 / dt) = 2 := mul_div_cancel₀ 2 hdt.ne'
  constructor
  · rintro ⟨e0, e1⟩
    have e0' : (12 - z ^ 2) * v₁ + 6 * z * (om * q₁) = (12 - z ^ 2) * v₀ - 6 * z * (om * q₀) := by
      dsimp only [z]; linear_combination 12 * e0
    have e1' : z * (60 - z ^ 2) * v₁ + 12 * (z ^ 2 - 10) * (om * q₁) =
        -z * (60 - z ^ 2) * v₀ + 12 * (z ^ 2 - 10) * (om * q₀) := by
      dsimp only [z]; linear_combination 60 * om * dt * e1 - 60 * om * (q₀ - q₁) * hdt2
    have hv1 : -6 * ((z ^ 4 + 16 * z ^ 2 + 240) * v₁ -
        ((3 * z ^ 4 - 104 * z ^ 2 + 240) * v₀ + 24 * z * (z ^ 2 - 10) * (om * q₀))) = 0 := by
      linear_combination 12 * (z ^ 2 - 10) * e0' - 6 * z * e1'
    have hq1 : -2 * (3 * (z ^ 4 + 16 * z ^ 2 + 240) * (om * q₁) -
        (z * (z ^ 4 - 72 * z ^ 2 + 720) * v₀ +
           3 * (3 * z ^ 4 - 104 * z ^ 2 + 240) * (om * q₀))) = 0 := by
      linear_combination -z * (60 - z ^ 2) * e0' + (12 - z ^ 2) * e1'
    exact ⟨by linear_combination (-1 / 6 : ℝ) * hv1, by linear_combination (-1 / 2 : ℝ) * hq1⟩
  · rintro ⟨hv1, hq1⟩
    have e0' := (mul_eq_zero.1 (by linear_combination (12 - z ^ 2) * hv1 + (2 * z) * hq1 :
      (z ^ 4 + 16 * z ^ 2 + 240) * ((12 - z ^ 2) * v₁ + 6 * z * (om * q₁) -
        ((12 - z ^ 2) * v₀ - 6 * z * (om * q₀))) = 0)).resolve_left hD
    have e1' := (mul_eq_zero.1 (by
        linear_combination z * (60 - z ^ 2) * hv1 + 4 * (z ^ 2 - 10) * hq1 :
      (z ^ 4 + 16 * z ^ 2 + 240) * (z * (60 - z ^ 2) * v₁ + 12 * (z ^ 2 - 10) * (om * q₁) -
        (-z * (60 - z ^ 2) * v₀ + 12 * (z ^ 2 - 10) * (om * q₀))) = 0)).resolve_left hD
    have h60z : 60 * (dt * om) ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero hdt.ne' hom.ne')
    refine ⟨by dsimp only [z] at e0'; linear_combination (1 / 12 : ℝ) * e0',
      mul_left_cancel₀ h60z ?_⟩
    dsimp only [z] at e1'
    linear_combination e1' + 60 * om * (q₀ - q₁) * hdt2

/-- Unconditional existence and uniqueness of `(q₁, v₁)` for the one-step Petrov–Galerkin
integrator on `shoResidual om` for every `dt > 0` and `om > 0`. -/
theorem existsUnique_shoGalerkinStep {dt om : ℝ} (hdt : 0 < dt) (hom : 0 < om) (q₀ v₀ : ℝ) :
    ∃! qv₁ : ℝ × ℝ, IsScalarOneStepGalerkinStep (shoResidual om) dt q₀ v₀ qv₁.1 qv₁.2 := by
  let y := (shoGalerkinAmpMatrix (dt * om)).mulVec ![v₀, om * q₀]
  refine ⟨(y 1 / om, y 0), ?_, fun ⟨q₁, v₁⟩ hstep ↦ ?_⟩
  · dsimp only; rw [isScalarOneStepGalerkinStep_shoResidual_iff hdt hom]
    ext i; fin_cases i <;> simp [y, mul_div_cancel₀ _ hom.ne']
  · dsimp only at hstep; rw [isScalarOneStepGalerkinStep_shoResidual_iff hdt hom] at hstep
    have h0 := congrFun hstep 0; have h1 := congrFun hstep 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext; · dsimp [y]; rw [← h1, mul_div_cancel_left₀ _ hom.ne']
    · exact h0

/-- Petrov–Galerkin amplification matrix expression carrying the factor `3` across all four
denominators. -/
@[expose] noncomputable def printedShoGalerkinAmpMatrix (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then (3 * z ^ 4 - 104 * z ^ 2 + 240) / (3 * shoGalerkinDenom z)
      else 24 * z * (z ^ 2 - 10) / (3 * shoGalerkinDenom z)
    else
      if j = 0 then z * (z ^ 4 - 72 * z ^ 2 + 720) / (3 * shoGalerkinDenom z)
      else (3 * z ^ 4 - 104 * z ^ 2 + 240) / (3 * shoGalerkinDenom z)

/-- Discrepancy witness for `printedShoGalerkinAmpMatrix`: its `(0, 0)` entry equals `1 / 3 ≠ 1`
at `z = 0`, and it violates `IsScalarOneStepGalerkinStep` at `dt = 1, om = 1`. -/
theorem printedShoGalerkinAmpMatrix_counterexample :
    printedShoGalerkinAmpMatrix 0 0 0 = 1 / 3 ∧ printedShoGalerkinAmpMatrix 0 ≠ 1 ∧
      ¬ IsScalarOneStepGalerkinStep (shoResidual 1) 1 0 1
          ((printedShoGalerkinAmpMatrix 1).mulVec ![1, 0] 1)
          ((printedShoGalerkinAmpMatrix 1).mulVec ![1, 0] 0) := by
  refine ⟨by norm_num [printedShoGalerkinAmpMatrix, shoGalerkinDenom], fun h ↦ ?_, ?_⟩
  · have h00 := congrFun (congrFun h 0) 0
    norm_num [printedShoGalerkinAmpMatrix, shoGalerkinDenom] at h00
  · rw [isScalarOneStepGalerkinStep_shoResidual_iff zero_lt_one zero_lt_one]
    intro h; have h0 := congrFun h 0
    norm_num [printedShoGalerkinAmpMatrix, shoGalerkinAmpMatrix_def, shoGalerkinDenom,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0

/-- Exact unimodularity $\det A_z = 1$ of `shoGalerkinAmpMatrix z` for all `z : ℝ`. -/
@[simp] theorem det_shoGalerkinAmpMatrix (z : ℝ) : (shoGalerkinAmpMatrix z).det = 1 := by
  have hD := (shoGalerkinDenom_pos z).ne'
  rw [Matrix.det_fin_two]; simp only [shoGalerkinAmpMatrix_def, Matrix.of_apply, one_ne_zero,
    ↓reduceIte]; dsimp only [shoGalerkinDenom] at hD ⊢; field_simp [hD]; ring

/-- Discriminant factor $2(z^2 - 10)(z^2 - 12)(z^2 - 60)$ of `shoGalerkinAmpMatrix`. -/
@[expose] def shoGalerkinRadicand (z : ℝ) : ℝ := 2 * (z ^ 2 - 10) * (z ^ 2 - 12) * (z ^ 2 - 60)

/-- Plus-branch eigenvalue $\lambda_+(z)$ of `shoGalerkinAmpMatrix z`. -/
@[expose] noncomputable def shoGalerkinEigPlus (z : ℝ) : ℂ :=
  ((3 * z ^ 4 - 104 * z ^ 2 + 240 : ℝ) +
      (2 * z : ℝ) * complexSqrtReal (shoGalerkinRadicand z)) / (shoGalerkinDenom z : ℂ)

/-- Minus-branch eigenvalue $\lambda_-(z)$ of `shoGalerkinAmpMatrix z`. -/
@[expose] noncomputable def shoGalerkinEigMinus (z : ℝ) : ℂ :=
  ((3 * z ^ 4 - 104 * z ^ 2 + 240 : ℝ) -
      (2 * z : ℝ) * complexSqrtReal (shoGalerkinRadicand z)) / (shoGalerkinDenom z : ℂ)

/-- Exact complex eigenvalue characterization of `shoGalerkinAmpMatrix z` for all `z : ℝ`. -/
theorem hasEigenvalue_shoGalerkinAmpMatrix_iff (z : ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue (((shoGalerkinAmpMatrix z).map (algebraMap ℝ ℂ)).toLin') μ ↔
      μ = shoGalerkinEigPlus z ∨ μ = shoGalerkinEigMinus z := by
  have hD : (shoGalerkinDenom z : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (shoGalerkinDenom_pos z).ne'
  refine complex_eigenvalue_iff_roots (shoGalerkinAmpMatrix z) ?_ ?_ μ
  · rw [Matrix.trace_fin_two]; simp only [shoGalerkinEigPlus, shoGalerkinEigMinus,
      shoGalerkinAmpMatrix_def, Matrix.of_apply, one_ne_zero, ↓reduceIte]
    push_cast; field_simp [hD]; ring
  · rw [det_shoGalerkinAmpMatrix]; dsimp only [shoGalerkinEigPlus, shoGalerkinEigMinus]
    rw [div_mul_div_comm, show ((3 * z ^ 4 - 104 * z ^ 2 + 240 : ℝ) +
        (2 * z : ℝ) * complexSqrtReal (shoGalerkinRadicand z)) *
        ((3 * z ^ 4 - 104 * z ^ 2 + 240 : ℝ) -
          (2 * z : ℝ) * complexSqrtReal (shoGalerkinRadicand z)) =
        ((3 * z ^ 4 - 104 * z ^ 2 + 240 : ℝ) : ℂ) ^ 2 -
          ((2 * z : ℝ) : ℂ) ^ 2 * complexSqrtReal (shoGalerkinRadicand z) ^ 2 by ring,
      complexSqrtReal_sq]
    push_cast; field_simp [hD]
    dsimp only [shoGalerkinRadicand, shoGalerkinDenom]; push_cast; ring

/-- **Complete spectral and uniform power stability of the one-step Petrov–Galerkin integrator**
on `0 < z < √10` and `√12 < z < √60`. -/
theorem shoGalerkin_stable_of_mem_region {z : ℝ}
    (hz : (0 < z ∧ z < Real.sqrt 10) ∨ (Real.sqrt 12 < z ∧ z < Real.sqrt 60)) :
    ‖shoGalerkinEigPlus z‖ = 1 ∧ ‖shoGalerkinEigMinus z‖ = 1 ∧
      shoGalerkinEigPlus z ≠ shoGalerkinEigMinus z ∧
      ∃ C > 0, ∀ (k : ℕ) (w : Fin 2 → ℝ),
        ‖((shoGalerkinAmpMatrix z) ^ k).mulVec w‖ ≤ C * ‖w‖ := by
  have hz_pos : 0 < z :=
    hz.elim (·.1) fun h ↦ lt_trans (Real.sqrt_pos.2 (by norm_num)) h.1
  have hR_neg : shoGalerkinRadicand z < 0 :=
    cubic_radicand_neg (by norm_num) (by norm_num) (by norm_num)
      (hz.imp (fun h ↦ sq_lt_of_lt_sqrt hz_pos.le (hc := by norm_num) h.2)
        fun h ↦ ⟨lt_sq_of_sqrt_lt (hc := by norm_num) h.1,
          sq_lt_of_lt_sqrt hz_pos.le (hc := by norm_num) h.2⟩)
  exact symm_amp_stable (by simp [shoGalerkinAmpMatrix_def]) (det_shoGalerkinAmpMatrix z)
    (by simp [shoGalerkinAmpMatrix_def]) (shoGalerkinDenom_pos z)
    (mul_ne_zero two_ne_zero hz_pos.ne') hR_neg
    (by dsimp [shoGalerkinRadicand, shoGalerkinDenom]; ring)

/-- Primary time-step linear stability for the one-step Petrov–Galerkin method:
`0 < dt < √10 / om`. -/
theorem shoGalerkin_dt_stable {dt om : ℝ} (hom : 0 < om) (hdt : 0 < dt)
    (hlim : dt < Real.sqrt 10 / om) :
    ‖shoGalerkinEigPlus (dt * om)‖ = 1 ∧ ‖shoGalerkinEigMinus (dt * om)‖ = 1 ∧
      shoGalerkinEigPlus (dt * om) ≠ shoGalerkinEigMinus (dt * om) ∧
      ∃ C > 0, ∀ (k : ℕ) (w : Fin 2 → ℝ),
        ‖((shoGalerkinAmpMatrix (dt * om)) ^ k).mulVec w‖ ≤ C * ‖w‖ :=
  shoGalerkin_stable_of_mem_region (Or.inl ⟨mul_pos hdt hom, (lt_div_iff₀ hom).1 hlim⟩)

/-- Multi-step trajectory representation and uniform boundedness for the one-step Petrov–Galerkin
integrator on the simple harmonic oscillator when `0 < dt < √10 / om`. -/
theorem shoGalerkin_trajectory_stable {dt om : ℝ} (hom : 0 < om) (hdt : 0 < dt)
    (hlim : dt < Real.sqrt 10 / om) {q v : ℕ → ℝ}
    (htraj : ∀ k : ℕ, IsScalarOneStepGalerkinStep (shoResidual om) dt
      (q k) (v k) (q (k + 1)) (v (k + 1))) :
    (∀ k : ℕ, ![v k, om * q k] =
        ((shoGalerkinAmpMatrix (dt * om)) ^ k).mulVec ![v 0, om * q 0]) ∧
      ∃ C > 0, ∀ k : ℕ, ‖![v k, om * q k]‖ ≤ C * ‖![v 0, om * q 0]‖ := by
  have hvec : ∀ k : ℕ, ![v k, om * q k] =
      ((shoGalerkinAmpMatrix (dt * om)) ^ k).mulVec ![v 0, om * q 0] := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := (isScalarOneStepGalerkinStep_shoResidual_iff hdt hom
        (q k) (v k) (q (k + 1)) (v (k + 1))).1 (htraj k)
      rw [hstep, ih, Matrix.mulVec_mulVec, ← pow_succ']
  obtain ⟨_, _, _, C, hC, hbound⟩ := shoGalerkin_dt_stable hom hdt hlim
  exact ⟨hvec, C, hC, fun k ↦ by rw [hvec k]; exact hbound k ![v 0, om * q 0]⟩

/-- **Instability of the one-step Petrov–Galerkin integrator** on `√10 < z < √12` and `z > √60`:
real eigenvalue of modulus `> 1` and unbounded matrix powers. -/
theorem shoGalerkin_unstable_of_mem_region {z : ℝ}
    (hz : (Real.sqrt 10 < z ∧ z < Real.sqrt 12) ∨ Real.sqrt 60 < z) :
    1 < max ‖shoGalerkinEigPlus z‖ ‖shoGalerkinEigMinus z‖ ∧
      (∃ r : ℝ, 1 < |r| ∧ Module.End.HasEigenvalue (shoGalerkinAmpMatrix z).toLin' r) ∧
      ∀ C : ℝ, ∃ (k : ℕ) (w : Fin 2 → ℝ),
        w ≠ 0 ∧ C * ‖w‖ < ‖((shoGalerkinAmpMatrix z) ^ k).mulVec w‖ := by
  have hz_pos : 0 < z := hz.elim (fun h ↦ lt_trans (Real.sqrt_pos.2 (by norm_num)) h.1)
    fun h ↦ lt_trans (Real.sqrt_pos.2 (by norm_num)) h
  have hR_pos : 0 < shoGalerkinRadicand z :=
    cubic_radicand_pos (by norm_num) (by norm_num) (by norm_num)
      (hz.imp (fun h ↦ ⟨lt_sq_of_sqrt_lt (hc := by norm_num) h.1,
          sq_lt_of_lt_sqrt hz_pos.le (hc := by norm_num) h.2⟩)
        fun h ↦ lt_sq_of_sqrt_lt (hc := by norm_num) h)
  exact symm_amp_unstable (by simp [shoGalerkinAmpMatrix_def]) (det_shoGalerkinAmpMatrix z)
    (by simp [shoGalerkinAmpMatrix_def]) (shoGalerkinDenom_pos z)
    (mul_ne_zero two_ne_zero hz_pos.ne') hR_pos
    (by dsimp [shoGalerkinRadicand, shoGalerkinDenom]; ring)

/-- Primary stability threshold comparison: `√(28/3) < √10`. -/
theorem shoVariational_lt_shoGalerkin_stability_limit :
    Real.sqrt (28 / 3) < Real.sqrt 10 ∧
      ∀ {om : ℝ}, 0 < om → Real.sqrt (28 / 3) / om < Real.sqrt 10 / om :=
  have hlt : Real.sqrt (28 / 3) < Real.sqrt 10 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  ⟨hlt, fun hom ↦ div_lt_div_of_pos_right hlt hom⟩

end OneStepGalerkinSHO

/-! ### 4. Midpoint Variational Integrator Comparison (Subsection 4.1, Item 3, lines 379–385) -/

section MidpointVIComparison

/-- Midpoint-rule discrete Lagrangian $L_{\mathrm{d}}(q_0, q_1) = \Delta t\, L\bigl(
\frac{q_0 + q_1}{2}, \frac{q_1 - q_0}{\Delta t}\bigr)$ for `shoLagrangian om`. -/
@[expose] noncomputable def shoMidpointDiscreteLagrangian (om dt q₀ q₁ : ℝ) : ℝ :=
  dt * shoLagrangian om ((q₀ + q₁) / 2, (q₁ - q₀) / dt)

/-- Exact `[p, om * q]` amplification matrix of the midpoint variational integrator. -/
@[expose] noncomputable def shoMidpointVIAmpMatrix (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (4 - z ^ 2) / (z ^ 2 + 4) else -4 * z / (z ^ 2 + 4))
    else (if j = 0 then 4 * z / (z ^ 2 + 4) else (4 - z ^ 2) / (z ^ 2 + 4))

/-- Transpose midpoint variational integrator amplification matrix in state ordering
`[om * q, p]`. -/
@[expose] noncomputable def printedShoMidpointVIAmpMatrix (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (shoMidpointVIAmpMatrix z).transpose

/-- **Exact equivalence between discrete Legendre transforms (`scalarDiscreteMomentumMinus`/`Plus`)
and `shoMidpointVIAmpMatrix`** for `dt ≠ 0` and `om ≠ 0`. -/
theorem shoMidpointDiscreteMomentum_iff_mulVec {dt om : ℝ} (hdt : dt ≠ 0) (hom : om ≠ 0)
    (q₀ p₀ q₁ p₁ : ℝ) :
    (p₀ = scalarDiscreteMomentumMinus (shoMidpointDiscreteLagrangian om dt) q₀ q₁ ∧
        p₁ = scalarDiscreteMomentumPlus (shoMidpointDiscreteLagrangian om dt) q₀ q₁) ↔
      ![p₁, om * q₁] = (shoMidpointVIAmpMatrix (dt * om)).mulVec ![p₀, om * q₀] := by
  have hd1 : deriv (fun x ↦ shoMidpointDiscreteLagrangian om dt x q₁) q₀ =
      -(q₁ - q₀) / dt - (dt * om ^ 2 / 4) * (q₀ + q₁) := by
    rw [deriv_of_quad_eq (A := 1 / (2 * dt) - dt * om ^ 2 / 8)
      (B := -q₁ / dt - dt * om ^ 2 * q₁ / 4)
      (fun x ↦ by dsimp [shoMidpointDiscreteLagrangian, shoLagrangian]; field_simp [hdt]; ring)]
    field_simp [hdt]; ring
  have hd2 : deriv (fun y ↦ shoMidpointDiscreteLagrangian om dt q₀ y) q₁ =
      (q₁ - q₀) / dt - (dt * om ^ 2 / 4) * (q₀ + q₁) := by
    rw [deriv_of_quad_eq (A := 1 / (2 * dt) - dt * om ^ 2 / 8)
      (B := -q₀ / dt - dt * om ^ 2 * q₀ / 4)
      (fun y ↦ by dsimp [shoMidpointDiscreteLagrangian, shoLagrangian]; field_simp [hdt]; ring)]
    field_simp [hdt]; ring
  rw [scalarDiscreteMomentumMinus_def, scalarDiscreteMomentumPlus_def, hd1, hd2]
  set z := dt * om
  have hz : z ≠ 0 := mul_ne_zero hdt hom
  have hD : z ^ 2 + 4 ≠ 0 := by positivity
  constructor
  · rintro ⟨hp0, hp1⟩
    have e0 : 4 * z * p₀ = (z ^ 2 + 4) * (om * q₁) + (z ^ 2 - 4) * (om * q₀) := by
      rw [hp0]; dsimp only [z]; field_simp [hdt]; ring
    have e1 : 4 * z * p₁ = (4 - z ^ 2) * (om * q₁) - (z ^ 2 + 4) * (om * q₀) := by
      rw [hp1]; dsimp only [z]; field_simp [hdt]; ring
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, shoMidpointVIAmpMatrix, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_one, one_ne_zero,
        ↓reduceIte]
      field_simp [hD]
      have h4z : 4 * z * ((z ^ 2 + 4) * p₁ - ((4 - z ^ 2) * p₀ - 4 * z * (om * q₀))) = 0 := by
        linear_combination (z ^ 2 + 4) * e1 - (4 - z ^ 2) * e0
      linear_combination (mul_eq_zero.1 h4z).resolve_left (mul_ne_zero (by norm_num) hz)
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, shoMidpointVIAmpMatrix,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, one_ne_zero, ↓reduceIte]
      field_simp [hD]; linarith
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, shoMidpointVIAmpMatrix, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, one_ne_zero, ↓reduceIte] at h0 h1
    field_simp [hD] at h0 h1
    have hp0_z : 4 * z * p₀ = (z ^ 2 + 4) * (om * q₁) + (z ^ 2 - 4) * (om * q₀) := by linarith
    have hp1_z : 4 * z * p₁ = (4 - z ^ 2) * (om * q₁) - (z ^ 2 + 4) * (om * q₀) := sub_eq_zero.1
      ((mul_eq_zero.1 (by linear_combination 4 * z * h0 + (4 - z ^ 2) * hp0_z :
        (z ^ 2 + 4) * (4 * z * p₁ - ((4 - z ^ 2) * (om * q₁) - (z ^ 2 + 4) * (om * q₀))) = 0))
        |>.resolve_left hD)
    constructor
    · dsimp only [z] at hp0_z; field_simp [hdt]
      linarith [(mul_eq_zero.1 (by linear_combination 4 * hp0_z :
        4 * om * (4 * dt * p₀ - (4 * (q₁ - q₀) + dt ^ 2 * om ^ 2 * (q₀ + q₁))) = 0)).resolve_left
        (mul_ne_zero (by norm_num) hom)]
    · dsimp only [z] at hp1_z; field_simp [hdt]
      linarith [(mul_eq_zero.1 (by linear_combination 4 * hp1_z :
        4 * om * (4 * dt * p₁ - (4 * (q₁ - q₀) - dt ^ 2 * om ^ 2 * (q₀ + q₁))) = 0)).resolve_left
        (mul_ne_zero (by norm_num) hom)]

/-- State-ordering transpose relation (`![om * q, p]` vs `![p, om * q]`) between
`printedShoMidpointVIAmpMatrix` and `shoMidpointVIAmpMatrix`. -/
theorem shoMidpointVI_transpose_contrast {dt om : ℝ} (hdt : dt ≠ 0) (hom : om ≠ 0)
    (q₀ p₀ q₁ p₁ : ℝ) :
    ((p₀ = scalarDiscreteMomentumMinus (shoMidpointDiscreteLagrangian om dt) q₀ q₁ ∧
        p₁ = scalarDiscreteMomentumPlus (shoMidpointDiscreteLagrangian om dt) q₀ q₁) ↔
      ![om * q₁, p₁] = (printedShoMidpointVIAmpMatrix (dt * om)).mulVec ![om * q₀, p₀]) ∧
      (printedShoMidpointVIAmpMatrix 1).mulVec ![0, 1] ≠
        (shoMidpointVIAmpMatrix 1).mulVec ![0, 1] := by
  rw [shoMidpointDiscreteMomentum_iff_mulVec hdt hom]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun h ↦ ?_⟩
  · have h0 := congrFun h 0; have h1 := congrFun h 1
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, printedShoMidpointVIAmpMatrix, Matrix.transpose_apply,
      shoMidpointVIAmpMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      one_ne_zero, ↓reduceIte] at h0 h1 ⊢ <;> linarith
  · have h0 := congrFun h 0; have h1 := congrFun h 1
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, printedShoMidpointVIAmpMatrix, Matrix.transpose_apply,
      shoMidpointVIAmpMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      one_ne_zero, ↓reduceIte] at h0 h1 ⊢ <;> linarith
  · have h0 := congrFun h 0
    norm_num [printedShoMidpointVIAmpMatrix, shoMidpointVIAmpMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] at h0

/-- Orthogonality of `shoMidpointVIAmpMatrix z` and `printedShoMidpointVIAmpMatrix z` for all `z`.
-/
theorem shoMidpointVIAmpMatrix_orthogonal (z : ℝ) :
    shoMidpointVIAmpMatrix z * (shoMidpointVIAmpMatrix z).transpose = 1 ∧
      (shoMidpointVIAmpMatrix z).transpose * shoMidpointVIAmpMatrix z = 1 ∧
      printedShoMidpointVIAmpMatrix z * (printedShoMidpointVIAmpMatrix z).transpose = 1 ∧
      (printedShoMidpointVIAmpMatrix z).transpose * printedShoMidpointVIAmpMatrix z = 1 := by
  have hD : z ^ 2 + 4 ≠ 0 := by positivity
  have h1 : shoMidpointVIAmpMatrix z * (shoMidpointVIAmpMatrix z).transpose = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [shoMidpointVIAmpMatrix, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte] <;> field_simp [hD] <;> ring
  have h2 : (shoMidpointVIAmpMatrix z).transpose * shoMidpointVIAmpMatrix z = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [shoMidpointVIAmpMatrix, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte] <;> field_simp [hD] <;> ring
  exact ⟨h1, h2, by simpa [printedShoMidpointVIAmpMatrix] using h2,
    by simpa [printedShoMidpointVIAmpMatrix] using h1⟩

/-- Exact determinant $\det M = 1$ for both midpoint matrices for all `z : ℝ`. -/
@[simp] theorem det_shoMidpointVIAmpMatrix (z : ℝ) :
    (shoMidpointVIAmpMatrix z).det = 1 ∧ (printedShoMidpointVIAmpMatrix z).det = 1 := by
  have hD : z ^ 2 + 4 ≠ 0 := by positivity
  have h1 : (shoMidpointVIAmpMatrix z).det = 1 := by
    rw [Matrix.det_fin_two]; simp only [shoMidpointVIAmpMatrix, Matrix.of_apply, one_ne_zero,
      ↓reduceIte]; field_simp [hD]; ring
  exact ⟨h1, by rw [printedShoMidpointVIAmpMatrix, Matrix.det_transpose, h1]⟩

private theorem euclidean_norm_pow_eq_of_transpose_mul_self {M : Matrix (Fin 2) (Fin 2) ℝ}
    (horth : M.transpose * M = 1) (k : ℕ) (w : Fin 2 → ℝ) :
    ‖(WithLp.toLp 2 ((M ^ k).mulVec w) : EuclideanSpace ℝ (Fin 2))‖ =
      ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin 2))‖ := by
  have hstep (u : Fin 2 → ℝ) : dotProduct (M.mulVec u) (M.mulVec u) = dotProduct u u := by
    have hv : vecMul (M.mulVec u) M = M.transpose.mulVec (M.mulVec u) := by
      ext j; simp [vecMul, mulVec, dotProduct, mul_comm]
    rw [Matrix.dotProduct_mulVec, hv, Matrix.mulVec_mulVec, horth, Matrix.one_mulVec]
  have hpow : dotProduct ((M ^ k).mulVec w) ((M ^ k).mulVec w) = dotProduct w w := by
    induction k generalizing w with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, ih (M.mulVec w), hstep]
  have hsq : ‖(WithLp.toLp 2 ((M ^ k).mulVec w) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    simpa [dotProduct, Fin.sum_univ_two, sq] using hpow
  nlinarith [norm_nonneg (WithLp.toLp 2 ((M ^ k).mulVec w) : EuclideanSpace ℝ (Fin 2)),
    norm_nonneg (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin 2))]

/-- **Unconditional Euclidean norm preservation for all `z : ℝ` and `k : ℕ`** for both
`shoMidpointVIAmpMatrix z` and `printedShoMidpointVIAmpMatrix z`. -/
theorem shoMidpointVIAmpMatrix_norm_pow_eq (z : ℝ) (k : ℕ) (w : Fin 2 → ℝ) :
    let e := WithLp.toLp (p := 2) (V := Fin 2 → ℝ)
    ‖(e (((shoMidpointVIAmpMatrix z) ^ k).mulVec w) : EuclideanSpace ℝ (Fin 2))‖ = ‖e w‖ ∧
      ‖(e (((printedShoMidpointVIAmpMatrix z) ^ k).mulVec w) : EuclideanSpace ℝ (Fin 2))‖ = ‖e w‖ :=
  ⟨euclidean_norm_pow_eq_of_transpose_mul_self (shoMidpointVIAmpMatrix_orthogonal z).2.1 k w,
   euclidean_norm_pow_eq_of_transpose_mul_self (shoMidpointVIAmpMatrix_orthogonal z).2.2.2 k w⟩

/-- Exact Euclidean norm preservation along discrete trajectories of the midpoint variational
integrator for the simple harmonic oscillator for all nonzero `dt` and `om`. -/
theorem shoMidpointVI_trajectory_norm_preserved {dt om : ℝ} (hdt : dt ≠ 0) (hom : om ≠ 0)
    {q p : ℕ → ℝ}
    (htraj : ∀ k : ℕ,
      p k = scalarDiscreteMomentumMinus (shoMidpointDiscreteLagrangian om dt) (q k) (q (k + 1)) ∧
        p (k + 1) =
          scalarDiscreteMomentumPlus (shoMidpointDiscreteLagrangian om dt) (q k) (q (k + 1))) :
    ∀ k : ℕ,
      ‖(WithLp.toLp (p := 2) (V := Fin 2 → ℝ) ![p k, om * q k] : EuclideanSpace ℝ (Fin 2))‖ =
        ‖(WithLp.toLp (p := 2) (V := Fin 2 → ℝ) ![p 0, om * q 0] : EuclideanSpace ℝ (Fin 2))‖ := by
  have hvec : ∀ k : ℕ, ![p k, om * q k] =
      ((shoMidpointVIAmpMatrix (dt * om)) ^ k).mulVec ![p 0, om * q 0] := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := (shoMidpointDiscreteMomentum_iff_mulVec hdt hom
        (q k) (p k) (q (k + 1)) (p (k + 1))).1 (htraj k)
      rw [hstep, ih, Matrix.mulVec_mulVec, ← pow_succ']
  intro k
  rw [hvec k]
  exact (shoMidpointVIAmpMatrix_norm_pow_eq (dt * om) k ![p 0, om * q 0]).1

end MidpointVIComparison

end Papers.arxiv_2201_07327

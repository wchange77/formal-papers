module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor Gelsleichter Probst Curtarelli,
   Stephan Paul, and Anderson Wedderhoff Spengler, "Direction-of-Arrival and Noise Covariance
   Matrix joint estimation for beamforming", arXiv:2511.10639 (v1),
   https://arxiv.org/abs/2511.10639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2511_10639.DoaGradient
public import Papers.arxiv_2511_10639.SignalModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Simplified DoA Derivative Discrepancy, Coordinate-Singularity Roots, and Array Reductions

Formalizes the simplified paired-derivative analysis of Section 3.2 (Eq. (28)) together with
Sections 3.2.1 and 3.2.2 of Curtarelli, Paul, and Spengler, *"Direction-of-Arrival and
Noise Covariance Matrix joint estimation for beamforming"* (`arXiv:2511.10639v1`), proved under
standard Lean axioms:

1. **Printed simplified derivative erratum witness**: `printedDoaDerivTheta`, `printedDoaDerivPhi`,
   and the physical planar `2`-sensor counterexample `exists_pdv_cost_angles_simplified_ne` showing
   that omitting `-(4π f₀ / (K c))` in Eq. (28) reverses the sign of both partial derivatives.
2. **Coordinate-singularity nulls, root equivalence, and minimizer root analysis**:
   planar-Hermitian derivative vanishing at `cos φ = 0` and `sin φ = 0`, root equivalence away
   from those coordinate singularities, unconditional minimizer root preservation
   (`approxGradTheta_eq_zero_of_isMin_zero` at `φ = 0` and
   `approxGradPhi_eq_zero_of_isMin_pi_div_two` at `φ = π / 2`), zero-residual vanishing
   `approxGrad_eq_zero_of_zero_residual`, and a physical planar `2`-sensor counterexample
   `exists_planar_globalMin_zero_phi_approxGradPhi_ne_zero` showing that a global minimizer of
   `doaBroadbandCost` at `φ = 0` with nonzero minimum residual can satisfy `approxGradPhi ≠ 0`.
3. **Planar and linear array gradient factorizations**:
   constant-elevation factorization `approxGrad_const_elevation` and single-variable linear-array
   gradient `linearApproxGradTheta` with `approxGradTheta_eq_sin_mul_linearApproxGradTheta`.

## Main declarations

- `Papers.arxiv_2511_10639.printedDoaDerivTheta`,
  `Papers.arxiv_2511_10639.printedDoaDerivPhi`,
  `Papers.arxiv_2511_10639.exists_pdv_cost_angles_simplified_ne`.
- `Papers.arxiv_2511_10639.hasDerivAt_doaLagrangian_theta_eq_zero_of_cos_eq_zero`,
  `Papers.arxiv_2511_10639.hasDerivAt_doaLagrangian_phi_eq_zero_of_sin_eq_zero`,
  `Papers.arxiv_2511_10639.approxGradTheta_eq_zero_iff_deriv_eq_zero`,
  `Papers.arxiv_2511_10639.approxGradPhi_eq_zero_iff_deriv_eq_zero`,
  `Papers.arxiv_2511_10639.approxGradTheta_eq_zero_of_isMin_zero`,
  `Papers.arxiv_2511_10639.approxGradPhi_eq_zero_of_isMin_pi_div_two`,
  `Papers.arxiv_2511_10639.approxGrad_eq_zero_of_zero_residual`,
  `Papers.arxiv_2511_10639.exists_planar_globalMin_zero_phi_approxGradPhi_ne_zero`.
- `Papers.arxiv_2511_10639.approxGrad_const_elevation`,
  `Papers.arxiv_2511_10639.linearApproxGradTheta`,
  `Papers.arxiv_2511_10639.approxGradTheta_eq_sin_mul_linearApproxGradTheta`.

## Source correspondence

- `parts/3.DoaEstimation.tex` (`arXiv:2511.10639v1`): simplified paired derivatives
  (`\label{eqs:sec3:pdv_cost_angles_simplified}`, lines 169–173), general coordinate-singularity
  gradient approximations (`\label{subsec:sec3:approximations_specific-array_considerations}`,
  lines 181–189), and planar/linear array reductions (`\label{subsubsec:planar_arrays}`,
  lines 190–203).

## Formalization Notes

Documents and resolves two verified discrepancies in `parts/3.DoaEstimation.tex` of
`arXiv:2511.10639v1` (see `README.md#formalization-notes`):
1. Equations `eqs:sec3:pdv_cost_angles_simplified:subeq1`–`subeq2` (lines 171–172) omit
   `-(4π f₀ / (K c))`, reversing the sign of `∂ℒ/∂θ_b` and `∂ℒ/∂φ_b`
   (`exists_pdv_cost_angles_simplified_ne`).
2. Lines 187–188 claim that if `φ_b = 0` or `φ_b = π / 2` minimizes the cost function, it is also
   a root of the trigonometric-stripped gradient approximation. While `approxGradTheta = 0` at any
   minimizer `(θ, 0)` (`approxGradTheta_eq_zero_of_isMin_zero`) and `approxGradPhi = 0` at any
   minimizer `(θ, π / 2)` (`approxGradPhi_eq_zero_of_isMin_pi_div_two`), dividing out `sin φ`
   removes the geometric horizon factor so a global minimizer `(0, 0)` with nonzero residual can
   have `approxGradPhi ≠ 0` (`exists_planar_globalMin_zero_phi_approxGradPhi_ne_zero`).
-/

public section

open Complex Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2511_10639

/-! ### 1. Printed simplified derivative erratum witness -/

private lemma exp_neg_ofReal_mul_I (x : ℝ) :
    Complex.exp (-((x : ℝ) : ℂ) * Complex.I) = Real.cos x - Real.sin x * Complex.I := by
  rw [show -((x : ℝ) : ℂ) * Complex.I = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring

private lemma doaPairG_two_bins_one {M : ℕ}
    (Ry barRx barRγ barRv : Fin 2 → Matrix (Fin M) (Fin M) ℂ)
    (r ψ lam : Fin M → Fin M → ℝ) (θ φ : ℝ) (i j : Fin M) :
    doaPairG Ry barRx barRγ barRv 343 343 r ψ lam 1 (fun _ _ ↦ 1) θ φ i j =
      r i j * (star (modelResidual (Ry 1) (barRx 1)
          (binRelBarRp 1 343 2 343 r ψ lam θ φ) (barRγ 1) (barRv 1) 1 (fun _ ↦ 1) i j) *
        relBarRpEntry (waveNumberBin 1 343 2 343) (r i j) (ψ i j) (lam i j) θ φ).im := by
  rw [doaPairG_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, Fin.val_one, Nat.cast_one, one_mul, zero_add]

/-- Unscaled paired azimuth expression `2 cos φ ∑_{i < j} sin(θ - ψ_{ij}) cos(λ_{ij}) G_{ij}`
omitting the negative wavenumber prefactor `-(4π f₀ / (K c))`. -/
noncomputable def printedDoaDerivTheta {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (σs : Fin K → SourceTag → ℝ) (θ φ : ℝ) : ℝ :=
  2 * Real.cos φ * approxGradTheta Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ

theorem printedDoaDerivTheta_def {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (σs : Fin K → SourceTag → ℝ) (θ φ : ℝ) :
    printedDoaDerivTheta Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ =
      2 * Real.cos φ * approxGradTheta Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ := by rfl

/-- Unscaled paired elevation expression `2 sin φ ∑_{i < j} cos(θ - ψ_{ij}) cos(λ_{ij}) G_{ij}`
omitting the negative wavenumber prefactor `-(4π f₀ / (K c))`. -/
noncomputable def printedDoaDerivPhi {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (σs : Fin K → SourceTag → ℝ) (θ φ : ℝ) : ℝ :=
  2 * Real.sin φ * approxGradPhi Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ

theorem printedDoaDerivPhi_def {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (σs : Fin K → SourceTag → ℝ) (θ φ : ℝ) :
    printedDoaDerivPhi Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ =
      2 * Real.sin φ * approxGradPhi Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ := by rfl

/-- Physical `2`-sensor planar array counterexample (`K = 2`, `M = 2`, `f₀ = c = 343`, `ε = 1 > 0`,
`θ = φ = π / 4`) with `arr.IsPlanar`, `arr.sensors 0 = ⟨0, 0, 0⟩`, nonnegative radii, Euclidean
relative displacements, `0 < r 0 1`, `barRx` from `binSteeringVec`, `barRγ` from
`sphericalIsotropicCov`, `barRv = 1`, and `Ry ≻ 0`, showing both `printedDoaDerivTheta` and
`printedDoaDerivPhi` differ from the true derivatives of `doaLagrangian` and have opposite sign. -/
theorem exists_pdv_cost_angles_simplified_ne :
    ∃ (arr : SensorArray 2) (Ry barRx barRγ barRv : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (r ψ lam : Fin 2 → Fin 2 → ℝ) (σs ζ μ : Fin 2 → SourceTag → ℝ) (θ_d φ_d ε d_theta d_phi : ℝ),
      arr.IsPlanar ∧ arr.sensors 0 = ⟨0, 0, 0⟩ ∧ (∀ m, 0 ≤ (arr.sensors m).radius) ∧
      0 < r 0 1 ∧ 0 < ε ∧
      (∀ i j, arr.euclideanPos i - arr.euclideanPos j =
        (⟨r i j, ψ i j, lam i j⟩ : SphericalCoord).toEuclideanPos) ∧
      (∀ k, barRx k = outerSelf (binSteeringVec arr k.1 343 2 343 θ_d φ_d)) ∧
      (∀ k, barRγ k = sphericalIsotropicCov arr (waveNumberBin k.1 343 2 343)) ∧
      (∀ k, barRv k = 1) ∧ (∀ k, (Ry k).PosDef) ∧ (∀ k, (barRx k).IsHermitian) ∧
      (∀ k, (barRγ k).IsHermitian) ∧ (∀ k, (barRv k).IsHermitian) ∧
      (∀ k z, 0 < σs k z) ∧ (∀ i, r i i = 0) ∧ (∀ i j, i < j → r j i = r i j) ∧
      (∀ i j, i < j → ψ j i = ψ i j + Real.pi) ∧ (∀ i j, lam i j = 0) ∧
      HasDerivAt
        (fun t : ℝ ↦ doaLagrangian Ry barRx barRγ barRv 343 343 r ψ lam ε σs ζ μ t (Real.pi / 4))
        d_theta (Real.pi / 4) ∧
      HasDerivAt
        (fun t : ℝ ↦ doaLagrangian Ry barRx barRγ barRv 343 343 r ψ lam ε σs ζ μ (Real.pi / 4) t)
        d_phi (Real.pi / 4) ∧
      d_theta ≠ printedDoaDerivTheta Ry barRx barRγ barRv 343 343 r ψ lam ε σs
        (Real.pi / 4) (Real.pi / 4) ∧
      d_theta * printedDoaDerivTheta Ry barRx barRγ barRv 343 343 r ψ lam ε σs
        (Real.pi / 4) (Real.pi / 4) < 0 ∧
      d_phi ≠ printedDoaDerivPhi Ry barRx barRγ barRv 343 343 r ψ lam ε σs
        (Real.pi / 4) (Real.pi / 4) ∧
      d_phi * printedDoaDerivPhi Ry barRx barRγ barRv 343 343 r ψ lam ε σs
        (Real.pi / 4) (Real.pi / 4) < 0 := by
  let arr : SensorArray 2 := ⟨![⟨0, 0, 0⟩, ⟨1, Real.pi, 0⟩]⟩
  let r : Fin 2 → Fin 2 → ℝ := Matrix.of ![![0, 1], ![1, 0]]
  let ψ : Fin 2 → Fin 2 → ℝ := Matrix.of ![![0, 0], ![Real.pi, 0]]
  let barRx : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun k ↦ outerSelf (binSteeringVec arr k.1 343 2 343 (Real.pi / 2) 0)
  let barRγ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun k ↦ sphericalIsotropicCov arr (waveNumberBin k.1 343 2 343)
  let Ry : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hdisp : ∀ i j, arr.euclideanPos i - arr.euclideanPos j =
      (⟨r i j, ψ i j, 0⟩ : SphericalCoord).toEuclideanPos := fun i j ↦ by
    ext m; fin_cases i <;> fin_cases j <;> fin_cases m <;>
      simp [SensorArray.euclideanPos_def, SphericalCoord.toEuclideanPos_def, arr, r, ψ]
  have hdiag : ∀ i, r i i = 0 := fun i ↦ by fin_cases i <;> rfl
  have hr : ∀ i j, i < j → r j i = r i j := fun i j _ ↦ by fin_cases i <;> fin_cases j <;> rfl
  have hψ : ∀ i j, i < j → ψ j i = ψ i j + Real.pi := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [ψ]
  have hRy_pos : ∀ k, (Ry k).PosDef := fun _ ↦
    Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (by norm_num))
  have hd_theta := hasDerivAt_doaLagrangian_theta_paired_planar Ry barRx barRγ (fun _ ↦ 1)
    343 343 r ψ hdiag hr hψ (fun k ↦ (hRy_pos k).isHermitian) (fun _ ↦ isHermitian_outerSelf _)
    (fun _ ↦ isHermitian_sphericalIsotropicCov _ _) (fun _ ↦ Matrix.isHermitian_one) 1
    (fun _ _ ↦ 1) 0 0 (Real.pi / 4) (Real.pi / 4)
  have hd_phi := hasDerivAt_doaLagrangian_phi_paired_planar Ry barRx barRγ (fun _ ↦ 1)
    343 343 r ψ hdiag hr hψ (fun k ↦ (hRy_pos k).isHermitian) (fun _ ↦ isHermitian_outerSelf _)
    (fun _ ↦ isHermitian_sphericalIsotropicCov _ _) (fun _ ↦ Matrix.isHermitian_one) 1
    (fun _ _ ↦ 1) 0 0 (Real.pi / 4) (Real.pi / 4)
  have hsq2 : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hwn1 : waveNumberBin 1 343 2 343 = Real.pi := by rw [waveNumberBin_def]; norm_num; ring
  have hdist : ‖arr.euclideanPos 0 - arr.euclideanPos 1‖ = 1 := by
    have hsq : ‖arr.euclideanPos 0 - arr.euclideanPos 1‖ ^ 2 = 1 := by
      rw [hdisp 0 1, PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_three, r, ψ]
    nlinarith [norm_nonneg (arr.euclideanPos 0 - arr.euclideanPos 1)]
  have hRγ1 : barRγ 1 = 1 := by
    dsimp only [barRγ, Fin.val_one]; rw [hwn1]
    ext i j; fin_cases i <;> fin_cases j
    · simp
    · simp only [Fin.zero_eta, Fin.mk_one, sphericalIsotropicCov_apply]
      rw [hdist, mul_one, Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]; simp
    · simp only [Fin.zero_eta, Fin.mk_one, sphericalIsotropicCov_apply]
      rw [norm_sub_rev, hdist, mul_one, Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]
      simp
    · simp
  have hRx1 : barRx 1 = outerSelf ![1, 1] := by
    dsimp only [barRx, Fin.val_one]; congr 1; ext m; fin_cases m
    · simp [steeringVec_def, arr]
    · simp only [Fin.mk_one, binSteeringVec_apply, steeringVec_def, arr, Matrix.cons_val_one,
        Matrix.cons_val_zero, sub_zero, Real.cos_zero, mul_one]
      rw [show Real.pi / 2 - Real.pi = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
      simp
  have hrel01 : relBarRpEntry (waveNumberBin 1 343 2 343) (r 0 1) (ψ 0 1) 0
      (Real.pi / 4) (Real.pi / 4) = -Complex.I := by
    rw [relBarRpEntry_def, hwn1, show r 0 1 = 1 from rfl, show ψ 0 1 = 0 from rfl, sub_zero,
      Real.cos_pi_div_four, show Real.pi * 1 * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = Real.pi / 2
        by linear_combination Real.pi * hsq2,
      exp_neg_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hres01 : modelResidual (Ry 1) (barRx 1)
      (binRelBarRp 1 343 2 343 r ψ 0 (Real.pi / 4) (Real.pi / 4)) (barRγ 1) 1 1
      (fun _ ↦ 1) 0 1 = 1 - Complex.I := by
    rw [hRx1, hRγ1, modelResidual_def, shiftedObsCov_def, sum_sourceTag]
    simp [Ry, binRelBarRp_apply, hrel01]; ring
  have hG01 : doaPairG Ry barRx barRγ (fun _ ↦ 1) 343 343 r ψ 0 1 (fun _ _ ↦ 1)
      (Real.pi / 4) (Real.pi / 4) 0 1 = -1 := by
    rw [doaPairG_two_bins_one, hres01, Pi.zero_apply, Pi.zero_apply, hrel01,
      show r 0 1 = 1 from rfl]
    simp
  have hf0 : Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} := by decide
  have hf1 : Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by decide
  have happrox_theta : approxGradTheta Ry barRx barRγ (fun _ ↦ 1) 343 343 r ψ 0 1
      (fun _ _ ↦ 1) (Real.pi / 4) (Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [approxGradTheta_def, Fin.sum_univ_two, hf0, hf1, Finset.sum_singleton, Finset.sum_empty,
      add_zero, show ψ 0 1 = 0 from rfl, Pi.zero_apply, Pi.zero_apply, sub_zero, Real.cos_zero,
      mul_one, Real.sin_pi_div_four, hG01]; ring
  have happrox_phi : approxGradPhi Ry barRx barRγ (fun _ ↦ 1) 343 343 r ψ 0 1
      (fun _ _ ↦ 1) (Real.pi / 4) (Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [approxGradPhi_def, Fin.sum_univ_two, hf0, hf1, Finset.sum_singleton, Finset.sum_empty,
      add_zero, show ψ 0 1 = 0 from rfl, Pi.zero_apply, Pi.zero_apply, sub_zero, Real.cos_zero,
      mul_one, Real.cos_pi_div_four, hG01]; ring
  have htrue_val : -(8 * Real.pi * 343 / (((2 : ℕ) : ℝ) * 343)) * (Real.sqrt 2 / 2) *
      -(Real.sqrt 2 / 2) = 2 * Real.pi := by
    rw [Nat.cast_ofNat]; linear_combination 4 * Real.pi * hsq2
  have hprint_val : 2 * (Real.sqrt 2 / 2) * -(Real.sqrt 2 / 2) = -1 := by nlinarith [hsq2]
  have hpl : arr.IsPlanar := (SensorArray.isPlanar_iff arr).mpr fun m ↦ by fin_cases m <;> rfl
  refine ⟨arr, Ry, barRx, barRγ, fun _ ↦ 1, r, ψ, 0, fun _ _ ↦ 1, 0, 0, Real.pi / 2, 0, 1,
    _, _, hpl, rfl, fun m ↦ by fin_cases m <;> norm_num [arr],
    zero_lt_one, zero_lt_one, hdisp, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, hRy_pos,
    fun _ ↦ isHermitian_outerSelf _, fun _ ↦ isHermitian_sphericalIsotropicCov _ _,
    fun _ ↦ Matrix.isHermitian_one, fun _ _ ↦ zero_lt_one, hdiag, hr, hψ, fun _ _ ↦ rfl,
    hd_theta, hd_phi, ?_, ?_, ?_, ?_⟩ <;>
  · first
    | (rw [printedDoaDerivTheta_def, happrox_theta, Real.cos_pi_div_four, htrue_val, hprint_val];
        linarith [Real.pi_pos])
    | (rw [printedDoaDerivPhi_def, happrox_phi, Real.sin_pi_div_four, htrue_val, hprint_val];
        linarith [Real.pi_pos])

/-! ### 2. Coordinate-singularity nulls, root equivalence, and minimizer root analysis -/

/-- On a planar array (`lam = 0`) with Hermitian covariance matrices, the exact azimuth partial
derivative of `doaLagrangian` vanishes identically at elevation poles `cos φ = 0`. -/
theorem hasDerivAt_doaLagrangian_theta_eq_zero_of_cos_eq_zero {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ : Fin M → Fin M → ℝ) (hdiag : ∀ i, r i i = 0)
    (hr : ∀ i j, i < j → r j i = r i j) (hψ : ∀ i j, i < j → ψ j i = ψ i j + Real.pi)
    (hRy : ∀ k, (Ry k).IsHermitian) (hRx : ∀ k, (barRx k).IsHermitian)
    (hRγ : ∀ k, (barRγ k).IsHermitian) (hRv : ∀ k, (barRv k).IsHermitian)
    (ε : ℝ) (σs ζ μ : Fin K → SourceTag → ℝ) (θ : ℝ) {φ : ℝ} (hcos : Real.cos φ = 0) :
    HasDerivAt
      (fun t : ℝ ↦ doaLagrangian Ry barRx barRγ barRv f₀ c r ψ 0 ε σs ζ μ t φ) 0 θ := by
  have hd := hasDerivAt_doaLagrangian_theta_paired_planar Ry barRx barRγ barRv f₀ c r ψ hdiag hr
    hψ hRy hRx hRγ hRv ε σs ζ μ θ φ
  simpa [hcos] using hd

/-- On a planar array (`lam = 0`) with Hermitian covariance matrices, the exact elevation partial
derivative of `doaLagrangian` vanishes identically at horizontal elevation `sin φ = 0`. -/
theorem hasDerivAt_doaLagrangian_phi_eq_zero_of_sin_eq_zero {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ : Fin M → Fin M → ℝ) (hdiag : ∀ i, r i i = 0)
    (hr : ∀ i j, i < j → r j i = r i j) (hψ : ∀ i j, i < j → ψ j i = ψ i j + Real.pi)
    (hRy : ∀ k, (Ry k).IsHermitian) (hRx : ∀ k, (barRx k).IsHermitian)
    (hRγ : ∀ k, (barRγ k).IsHermitian) (hRv : ∀ k, (barRv k).IsHermitian)
    (ε : ℝ) (σs ζ μ : Fin K → SourceTag → ℝ) (θ : ℝ) {φ : ℝ} (hsin : Real.sin φ = 0) :
    HasDerivAt
      (fun t : ℝ ↦ doaLagrangian Ry barRx barRγ barRv f₀ c r ψ 0 ε σs ζ μ θ t) 0 φ := by
  have hd := hasDerivAt_doaLagrangian_phi_paired_planar Ry barRx barRγ barRv f₀ c r ψ hdiag hr hψ
    hRy hRx hRγ hRv ε σs ζ μ θ φ
  simpa [hsin] using hd

/-- Away from elevation poles `cos φ = 0` on a planar Hermitian instance (`0 < f₀`, `0 < K`,
`0 < c`), `approxGradTheta` has the exact same zeros as the azimuth derivative of
`doaLagrangian`. -/
theorem approxGradTheta_eq_zero_iff_deriv_eq_zero {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) {f₀ c : ℝ}
    (hf₀ : 0 < f₀) (hK : 0 < K) (hc : 0 < c)
    (r ψ : Fin M → Fin M → ℝ) (hdiag : ∀ i, r i i = 0)
    (hr : ∀ i j, i < j → r j i = r i j) (hψ : ∀ i j, i < j → ψ j i = ψ i j + Real.pi)
    (hRy : ∀ k, (Ry k).IsHermitian) (hRx : ∀ k, (barRx k).IsHermitian)
    (hRγ : ∀ k, (barRγ k).IsHermitian) (hRv : ∀ k, (barRv k).IsHermitian)
    (ε : ℝ) (σs ζ μ : Fin K → SourceTag → ℝ) (θ : ℝ) {φ : ℝ} (hcos : Real.cos φ ≠ 0) :
    approxGradTheta Ry barRx barRγ barRv f₀ c r ψ 0 ε σs θ φ = 0 ↔
      deriv (fun t : ℝ ↦ doaLagrangian Ry barRx barRγ barRv f₀ c r ψ 0 ε σs ζ μ t φ) θ = 0 := by
  have hd := hasDerivAt_doaLagrangian_theta_paired_planar Ry barRx barRγ barRv f₀ c r ψ hdiag hr
    hψ hRy hRx hRγ hRv ε σs ζ μ θ φ
  rw [hd.deriv]
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hscale : -(8 * Real.pi * f₀ / ((K : ℝ) * c)) * Real.cos φ ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      Real.pi_ne_zero) hf₀.ne') (mul_ne_zero hKpos.ne' hc.ne'))) hcos
  rw [mul_eq_zero, or_iff_right hscale]

/-- Away from `sin φ = 0` on a planar Hermitian instance (`0 < f₀`, `0 < K`, `0 < c`),
`approxGradPhi` has the exact same zeros as the elevation derivative of `doaLagrangian`. -/
theorem approxGradPhi_eq_zero_iff_deriv_eq_zero {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) {f₀ c : ℝ}
    (hf₀ : 0 < f₀) (hK : 0 < K) (hc : 0 < c)
    (r ψ : Fin M → Fin M → ℝ) (hdiag : ∀ i, r i i = 0)
    (hr : ∀ i j, i < j → r j i = r i j) (hψ : ∀ i j, i < j → ψ j i = ψ i j + Real.pi)
    (hRy : ∀ k, (Ry k).IsHermitian) (hRx : ∀ k, (barRx k).IsHermitian)
    (hRγ : ∀ k, (barRγ k).IsHermitian) (hRv : ∀ k, (barRv k).IsHermitian)
    (ε : ℝ) (σs ζ μ : Fin K → SourceTag → ℝ) (θ : ℝ) {φ : ℝ} (hsin : Real.sin φ ≠ 0) :
    approxGradPhi Ry barRx barRγ barRv f₀ c r ψ 0 ε σs θ φ = 0 ↔
      deriv (fun t : ℝ ↦ doaLagrangian Ry barRx barRγ barRv f₀ c r ψ 0 ε σs ζ μ θ t) φ = 0 := by
  have hd := hasDerivAt_doaLagrangian_phi_paired_planar Ry barRx barRγ barRv f₀ c r ψ hdiag hr hψ
    hRy hRx hRγ hRv ε σs ζ μ θ φ
  rw [hd.deriv]
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hscale : -(8 * Real.pi * f₀ / ((K : ℝ) * c)) * Real.sin φ ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      Real.pi_ne_zero) hf₀.ne') (mul_ne_zero hKpos.ne' hc.ne'))) hsin
  rw [mul_eq_zero, or_iff_right hscale]

private lemma deriv_eq_zero_of_isGlobalMin {f : ℝ → ℝ} {x d : ℝ}
    (hd : HasDerivAt f d x) (hmin : ∀ y : ℝ, f x ≤ f y) : d = 0 := by
  by_contra hne
  have hg : HasDerivAt (fun η : ℝ ↦ x - η * d) (-d) 0 := by
    simpa [sub_eq_add_neg] using ((hasDerivAt_id (0 : ℝ)).mul_const d).neg.const_add x
  have h0 : x - (0 : ℝ) * d = x := by ring
  have hd0 : HasDerivAt f d (x - (0 : ℝ) * d) := by simpa [h0] using hd
  have hcomp := hd0.comp (0 : ℝ) hg
  have hneg : d * -d < 0 := by nlinarith [sq_pos_of_ne_zero hne]
  have htend := hcomp.tendsto_slope_zero_right.eventually (Iio_mem_nhds hneg)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp htend
  have hη_pos : 0 < δ / 2 := half_pos hδ_pos
  have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi (0 : ℝ) := by
    refine ⟨?_, hη_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη_pos]
    exact half_lt_self hδ_pos
  have hslope : (δ / 2)⁻¹ * (f (x - (0 + δ / 2) * d) - f (x - 0 * d)) < 0 := by
    simpa [Function.comp_def, smul_eq_mul] using hball hmem
  have hmul := mul_neg_of_pos_of_neg hη_pos hslope
  rw [← mul_assoc, mul_inv_cancel₀ hη_pos.ne', one_mul, zero_add, h0] at hmul
  linarith [hmin (x - δ / 2 * d)]

/-- Unconditional minimizer root theorem at `φ = 0`: whenever `(θ, 0)` minimizes `doaBroadbandCost`
on a planar Hermitian instance (`0 < f₀`, `0 < K`, `0 < c`), `approxGradTheta` vanishes at
`(θ, 0)` without assuming zero covariance residual. -/
theorem approxGradTheta_eq_zero_of_isMin_zero {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) {f₀ c : ℝ}
    (hf₀ : 0 < f₀) (hK : 0 < K) (hc : 0 < c)
    (r ψ : Fin M → Fin M → ℝ) (hdiag : ∀ i, r i i = 0)
    (hr : ∀ i j, i < j → r j i = r i j) (hψ : ∀ i j, i < j → ψ j i = ψ i j + Real.pi)
    (hRy : ∀ k, (Ry k).IsHermitian) (hRx : ∀ k, (barRx k).IsHermitian)
    (hRγ : ∀ k, (barRγ k).IsHermitian) (hRv : ∀ k, (barRv k).IsHermitian)
    (ε : ℝ) (σs : Fin K → SourceTag → ℝ) {θ : ℝ}
    (hmin : ∀ θ' φ' : ℝ,
      doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ 0 ε σs θ 0 ≤
        doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ 0 ε σs θ' φ') :
    approxGradTheta Ry barRx barRγ barRv f₀ c r ψ 0 ε σs θ 0 = 0 := by
  have hd := hasDerivAt_doaLagrangian_theta_paired_planar Ry barRx barRγ barRv f₀ c r ψ hdiag hr
    hψ hRy hRx hRγ hRv ε σs 0 0 θ 0
  simp only [doaLagrangian_zero_zeta, Real.cos_zero, mul_one] at hd
  have hd0 := deriv_eq_zero_of_isGlobalMin hd (fun θ' ↦ hmin θ' 0)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hscale : -(8 * Real.pi * f₀ / ((K : ℝ) * c)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      Real.pi_ne_zero) hf₀.ne') (mul_ne_zero hKpos.ne' hc.ne'))
  exact (mul_eq_zero.mp hd0).resolve_left hscale

/-- Unconditional minimizer root theorem at `φ = π / 2`: whenever `(θ, π / 2)` minimizes
`doaBroadbandCost` on a planar Hermitian instance (`0 < f₀`, `0 < K`, `0 < c`), `approxGradPhi`
vanishes at `(θ, π / 2)` without assuming zero covariance residual. -/
theorem approxGradPhi_eq_zero_of_isMin_pi_div_two {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) {f₀ c : ℝ}
    (hf₀ : 0 < f₀) (hK : 0 < K) (hc : 0 < c)
    (r ψ : Fin M → Fin M → ℝ) (hdiag : ∀ i, r i i = 0)
    (hr : ∀ i j, i < j → r j i = r i j) (hψ : ∀ i j, i < j → ψ j i = ψ i j + Real.pi)
    (hRy : ∀ k, (Ry k).IsHermitian) (hRx : ∀ k, (barRx k).IsHermitian)
    (hRγ : ∀ k, (barRγ k).IsHermitian) (hRv : ∀ k, (barRv k).IsHermitian)
    (ε : ℝ) (σs : Fin K → SourceTag → ℝ) {θ : ℝ}
    (hmin : ∀ θ' φ' : ℝ,
      doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ 0 ε σs θ (Real.pi / 2) ≤
        doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ 0 ε σs θ' φ') :
    approxGradPhi Ry barRx barRγ barRv f₀ c r ψ 0 ε σs θ (Real.pi / 2) = 0 := by
  have hd := hasDerivAt_doaLagrangian_phi_paired_planar Ry barRx barRγ barRv f₀ c r ψ hdiag hr hψ
    hRy hRx hRγ hRv ε σs 0 0 θ (Real.pi / 2)
  simp only [doaLagrangian_zero_zeta, Real.sin_pi_div_two, mul_one] at hd
  have hd0 := deriv_eq_zero_of_isGlobalMin hd (fun φ' ↦ hmin θ φ')
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hscale : -(8 * Real.pi * f₀ / ((K : ℝ) * c)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      Real.pi_ne_zero) hf₀.ne') (mul_ne_zero hKpos.ne' hc.ne'))
  exact (mul_eq_zero.mp hd0).resolve_left hscale

/-- At an exact zero-residual match across all frequency bins, every pair term `doaPairG` vanishes
and both `approxGradTheta` and `approxGradPhi` vanish identically (including at `φ = 0` or
`φ = ±π / 2`). -/
theorem approxGrad_eq_zero_of_zero_residual {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (σs : Fin K → SourceTag → ℝ) (θ φ : ℝ)
    (hres : ∀ k : Fin K,
      modelResidual (Ry k) (barRx k) (binRelBarRp k.1 f₀ K c r ψ lam θ φ)
        (barRγ k) (barRv k) ε (σs k) = 0) :
    approxGradTheta Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ = 0 ∧
      approxGradPhi Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ = 0 := by
  have hG0 : ∀ i j, doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ i j = 0 := fun i j ↦ by
    simp [doaPairG_def, hres]
  simp [approxGradTheta_def, approxGradPhi_def, hG0]

/-- Physical `2`-sensor planar array counterexample (`K = 2`, `f₀ = c = 343`, `ε = 1 > 0`,
`r_{01} = 1 / 4 > 0`) satisfying all standing geometry and positive-definite covariance assumptions
where `(θ_b, φ_b) = (0, 0)` globally minimizes `doaBroadbandCost` over all `(θ, φ) : ℝ × ℝ`, yet
`approxGradPhi` at `(0, 0)` is strictly nonzero (`-(√2 / 8) ≠ 0`) because stripping `sin φ` removes
the horizon stationarity factor when the minimum residual is nonzero. -/
theorem exists_planar_globalMin_zero_phi_approxGradPhi_ne_zero :
    ∃ (arr : SensorArray 2) (Ry barRx barRγ barRv : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (r ψ : Fin 2 → Fin 2 → ℝ) (σs : Fin 2 → SourceTag → ℝ) (θ_d φ_d ε : ℝ),
      arr.IsPlanar ∧ arr.sensors 0 = ⟨0, 0, 0⟩ ∧ (∀ m, 0 ≤ (arr.sensors m).radius) ∧
      0 < r 0 1 ∧ 0 < ε ∧
      (∀ i j, arr.euclideanPos i - arr.euclideanPos j =
        (⟨r i j, ψ i j, 0⟩ : SphericalCoord).toEuclideanPos) ∧
      (∀ k, barRx k = outerSelf (binSteeringVec arr k.1 343 2 343 θ_d φ_d)) ∧
      (∀ k, barRγ k = sphericalIsotropicCov arr (waveNumberBin k.1 343 2 343)) ∧
      (∀ k, barRv k = 1) ∧ (∀ k, (Ry k).PosDef) ∧ (∀ k, (barRγ k).PosSemidef) ∧
      (∀ k z, 0 < σs k z) ∧ (∀ i, r i i = 0) ∧ (∀ i j, i < j → r j i = r i j) ∧
      (∀ i j, i < j → ψ j i = ψ i j + Real.pi) ∧
      (∀ θ φ : ℝ, doaBroadbandCost Ry barRx barRγ barRv 343 343 r ψ 0 ε σs 0 0 ≤
        doaBroadbandCost Ry barRx barRγ barRv 343 343 r ψ 0 ε σs θ φ) ∧
      approxGradPhi Ry barRx barRγ barRv 343 343 r ψ 0 ε σs 0 0 ≠ 0 := by
  let arr : SensorArray 2 := ⟨![⟨0, 0, 0⟩, ⟨1 / 4, Real.pi, 0⟩]⟩
  let r : Fin 2 → Fin 2 → ℝ := ![![0, 1 / 4], ![1 / 4, 0]]
  let ψ : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![Real.pi, 0]]
  let barRx : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun k ↦ outerSelf (binSteeringVec arr k.1 343 2 343 (Real.pi / 2) 0)
  let barRγ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun k ↦ sphericalIsotropicCov arr (waveNumberBin k.1 343 2 343)
  let s : ℝ := Real.sinc (Real.pi / 4)
  let Ry : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦
    if k = 0 then (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    else ((1 + s : ℝ) : ℂ) • outerSelf ![1, 1] + outerSelf ![1, Complex.I] +
      (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hdisp : ∀ i j, arr.euclideanPos i - arr.euclideanPos j =
      (⟨r i j, ψ i j, 0⟩ : SphericalCoord).toEuclideanPos := fun i j ↦ by
    ext m; fin_cases i <;> fin_cases j <;> fin_cases m <;>
      simp [SensorArray.euclideanPos_def, SphericalCoord.toEuclideanPos_def, arr, r, ψ]
  have hwn0 : waveNumberBin 0 343 2 343 = 0 := by simp [waveNumberBin_def]
  have hwn1 : waveNumberBin 1 343 2 343 = Real.pi := by rw [waveNumberBin_def]; norm_num; ring
  have hdist : ‖arr.euclideanPos 0 - arr.euclideanPos 1‖ = 1 / 4 := by
    have hsq : ‖arr.euclideanPos 0 - arr.euclideanPos 1‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
      rw [hdisp 0 1, PiLp.norm_sq_eq_of_L2]
      simp only [Fin.sum_univ_three, SphericalCoord.toEuclideanPos_zero,
        SphericalCoord.toEuclideanPos_one, SphericalCoord.toEuclideanPos_two, Real.norm_eq_abs,
        sq_abs, r, ψ]
      norm_num
    nlinarith [norm_nonneg (arr.euclideanPos 0 - arr.euclideanPos 1)]
  have hs_eq : s = 2 * Real.sqrt 2 / Real.pi := by
    dsimp only [s]
    rw [Real.sinc_of_ne_zero (by positivity), Real.sin_pi_div_four]
    field_simp; ring
  have hs_nonneg : 0 ≤ s := by rw [hs_eq]; positivity
  have hs_le_one : s ≤ 1 := by
    have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    rw [hs_eq, div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hRγ1_eq : barRγ 1 = Matrix.of ![![1, (s : ℂ)], ![(s : ℂ), 1]] := by
    dsimp only [barRγ, Fin.val_one]; rw [hwn1]
    ext i j; fin_cases i <;> fin_cases j
    · simp
    · simp only [Fin.zero_eta, Fin.mk_one, sphericalIsotropicCov_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hdist, show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring]
    · simp only [Fin.zero_eta, Fin.mk_one, sphericalIsotropicCov_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [norm_sub_rev, hdist, show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring]
    · simp
  have hRγ_psd : ∀ k, (barRγ k).PosSemidef := fun k ↦ by
    fin_cases k
    · dsimp only [Fin.zero_eta, barRγ, Fin.val_zero]
      rw [hwn0, sphericalIsotropicCov_zero]
      exact posSemidef_outerSelf _
    · rw [Fin.mk_one, hRγ1_eq]
      have hdecomp : Matrix.of ![![(1 : ℂ), (s : ℂ)], ![(s : ℂ), 1]] =
          (((1 - s) / 2 : ℝ) : ℂ) • outerSelf ![1, -1] +
            (((1 + s) / 2 : ℝ) : ℂ) • outerSelf ![1, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [outerSelf_apply] <;> ring
      rw [hdecomp]
      exact ((posSemidef_outerSelf _).smul (Complex.zero_le_real.mpr (by linarith))).add
        ((posSemidef_outerSelf _).smul (Complex.zero_le_real.mpr (by linarith)))
  have hRy_pos : ∀ k, (Ry k).PosDef := fun k ↦ by
    fin_cases k
    · simp only [Fin.zero_eta, Ry, ↓reduceIte]
      exact Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (by norm_num))
    · simp only [Fin.mk_one, Ry, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      have hp1 : ((((1 + s : ℝ) : ℂ) • outerSelf ![(1 : ℂ), 1]) +
          outerSelf ![1, Complex.I]).PosSemidef :=
        ((posSemidef_outerSelf _).smul (Complex.zero_le_real.mpr (by linarith))).add
          (posSemidef_outerSelf _)
      exact Matrix.PosDef.posSemidef_add hp1
        (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (by norm_num)))
  have hRx_eq : ∀ k, barRx k = outerSelf ![1, 1] := fun k ↦ by
    dsimp only [barRx]; congr 1; ext m; fin_cases m
    · simp [steeringVec_def, arr]
    · simp only [Fin.mk_one, binSteeringVec_apply, steeringVec_def, arr, Matrix.cons_val_one,
        Matrix.cons_val_zero, sub_zero, Real.cos_zero, mul_one]
      rw [show Real.pi / 2 - Real.pi = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
      simp
  have hbin0 : ∀ θ φ : ℝ, binRelBarRp 0 343 2 343 r ψ 0 θ φ = outerSelf ![1, 1] := fun θ φ ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [binRelBarRp_apply, relBarRpEntry_def, hwn0]
  have hbin1 : ∀ θ φ : ℝ,
      let u := Real.pi / 4 * Real.cos θ * Real.cos φ
      binRelBarRp 1 343 2 343 r ψ 0 θ φ =
        Matrix.of ![![1, Complex.exp (-((u : ℝ) : ℂ) * Complex.I)],
          ![Complex.exp (((u : ℝ) : ℂ) * Complex.I), 1]] := fun θ φ ↦ by
    intro u
    ext i j; fin_cases i <;> fin_cases j
    · simp [binRelBarRp_apply, relBarRpEntry_def, r]
    · simp only [Fin.zero_eta, Fin.mk_one, binRelBarRp_apply, relBarRpEntry_def, hwn1, r, ψ,
        Pi.zero_apply, sub_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show Real.pi * (1 / 4) * Real.cos θ * Real.cos φ = u by ring]
    · simp only [Fin.zero_eta, Fin.mk_one, binRelBarRp_apply, relBarRpEntry_def, hwn1, r, ψ,
        Pi.zero_apply, sub_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Real.cos_sub_pi]
      congr 1
      simp only [u, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg,
        Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_cos]
      ring
    · simp [binRelBarRp_apply, relBarRpEntry_def, r]
  have hres1 : ∀ θ φ : ℝ,
      let u := Real.pi / 4 * Real.cos θ * Real.cos φ
      modelResidual (Ry 1) (barRx 1) (binRelBarRp 1 343 2 343 r ψ 0 θ φ)
        (barRγ 1) 1 1 (fun _ ↦ 1) =
      Matrix.of ![![((-s : ℝ) : ℂ), Complex.exp (-((u : ℝ) : ℂ) * Complex.I) + Complex.I],
        ![Complex.exp (((u : ℝ) : ℂ) * Complex.I) - Complex.I, ((-s : ℝ) : ℂ)]] := fun θ φ ↦ by
    intro u
    rw [hRx_eq 1, hRγ1_eq, hbin1 θ φ]
    ext i j; fin_cases i <;> fin_cases j
    · simp [modelResidual_def, shiftedObsCov_def, sum_sourceTag, Ry]; ring
    · simp [modelResidual_def, shiftedObsCov_def, sum_sourceTag, Ry]
      simp only [u, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
        Complex.ofReal_cos]
      ring
    · simp [modelResidual_def, shiftedObsCov_def, sum_sourceTag, Ry]
      ring_nf; congr 1; congr 1
      simp only [u, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
        Complex.ofReal_cos]
      ring
    · simp [modelResidual_def, shiftedObsCov_def, sum_sourceTag, Ry]; ring
  have hcost1 : ∀ θ φ : ℝ,
      freqCost (Ry 1) (barRx 1) (binRelBarRp 1 343 2 343 r ψ 0 θ φ) (barRγ 1) 1 1 (fun _ ↦ 1) =
        2 * s ^ 2 + 4 - 4 * Real.sin (Real.pi / 4 * Real.cos θ * Real.cos φ) := fun θ φ ↦ by
    let u : ℝ := Real.pi / 4 * Real.cos θ * Real.cos φ
    have hnorm01 : Complex.normSq (Complex.exp (-((u : ℝ) : ℂ) * Complex.I) + Complex.I) =
        2 - 2 * Real.sin u := by
      rw [exp_neg_ofReal_mul_I, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      nlinarith [Real.cos_sq_add_sin_sq u]
    have hnorm10 : Complex.normSq (Complex.exp (((u : ℝ) : ℂ) * Complex.I) - Complex.I) =
        2 - 2 * Real.sin u := by
      rw [Complex.exp_ofReal_mul_I, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      nlinarith [Real.cos_sq_add_sin_sq u]
    rw [freqCost_def, hres1 θ φ, Matrix.frobenius_norm_sq_eq_sum_normSq,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hnorm01, hnorm10, Complex.normSq_ofReal]
    dsimp only [u]
    ring
  have hmin : ∀ θ φ : ℝ, doaBroadbandCost Ry barRx barRγ (fun _ ↦ 1) 343 343 r ψ 0 1
      (fun _ _ ↦ 1) 0 0 ≤
      doaBroadbandCost Ry barRx barRγ (fun _ ↦ 1) 343 343 r ψ 0 1 (fun _ _ ↦ 1) θ φ :=
    fun θ φ ↦ by
      rw [doaBroadbandCost_def, doaBroadbandCost_def, broadbandCost_def, broadbandCost_def,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, hbin0 0 0, hbin0 θ φ, hcost1 0 0, hcost1 θ φ,
        Real.cos_zero, mul_one]
      have habs : |Real.cos θ * Real.cos φ| ≤ 1 := by
        rw [abs_mul]
        nlinarith [Real.abs_cos_le_one θ, Real.abs_cos_le_one φ, abs_nonneg (Real.cos θ),
          abs_nonneg (Real.cos φ)]
      have hbounds := abs_le.mp habs
      have hu_ge : -(Real.pi / 2) ≤ Real.pi / 4 * Real.cos θ * Real.cos φ := by
        nlinarith [Real.pi_pos, hbounds.1]
      have hu_le : Real.pi / 4 * Real.cos θ * Real.cos φ ≤ Real.pi / 4 := by
        nlinarith [Real.pi_pos, hbounds.2]
      have hsin_le : Real.sin (Real.pi / 4 * Real.cos θ * Real.cos φ) ≤ Real.sin (Real.pi / 4) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two hu_ge (by linarith [Real.pi_pos]) hu_le
      linarith
  have hgrad_ne : approxGradPhi Ry barRx barRγ (fun _ ↦ 1) 343 343 r ψ 0 1
      (fun _ _ ↦ 1) 0 0 ≠ 0 := by
    have hf0 : Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} := by decide
    have hf1 : Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by decide
    have hrel01 : relBarRpEntry (waveNumberBin 1 343 2 343) (r 0 1) (ψ 0 1) 0 0 0 =
        Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
      rw [relBarRpEntry_def, hwn1, show r 0 1 = 1 / 4 from rfl, show ψ 0 1 = 0 from rfl, sub_zero,
        Real.cos_zero, show Real.pi * (1 / 4) * 1 * 1 = Real.pi / 4 by ring]
    have hres00 := congrArg (fun M ↦ M 0 1) (hres1 0 0)
    simp only [Real.cos_zero, mul_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hres00
    have him : (star (Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I) + Complex.I) *
        Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I)).im = -(Real.sqrt 2 / 2) := by
      rw [exp_neg_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four, Complex.star_def]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.conj_re, Complex.conj_im]
      ring
    have hG01 : doaPairG Ry barRx barRγ (fun _ ↦ 1) 343 343 r ψ 0 1 (fun _ _ ↦ 1) 0 0 0 1 =
        -(Real.sqrt 2 / 8) := by
      rw [doaPairG_two_bins_one, hres00, Pi.zero_apply, Pi.zero_apply, hrel01,
        show r 0 1 = 1 / 4 from rfl, him]
      ring
    rw [approxGradPhi_def, Fin.sum_univ_two, hf0, hf1, Finset.sum_singleton, Finset.sum_empty,
      add_zero, show ψ 0 1 = 0 from rfl, Pi.zero_apply, Pi.zero_apply, sub_zero, Real.cos_zero,
      mul_one, one_mul, hG01]
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hpl : arr.IsPlanar := (SensorArray.isPlanar_iff arr).mpr fun m ↦ by fin_cases m <;> rfl
  refine ⟨arr, Ry, barRx, barRγ, fun _ ↦ 1, r, ψ, fun _ _ ↦ 1, Real.pi / 2, 0, 1,
    hpl, rfl, fun m ↦ by fin_cases m <;> norm_num [arr], by norm_num [r], zero_lt_one, hdisp,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, hRy_pos, hRγ_psd, fun _ _ ↦ zero_lt_one,
    fun i ↦ by fin_cases i <;> rfl, fun i j _ ↦ by fin_cases i <;> fin_cases j <;> rfl,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [ψ], hmin, hgrad_ne⟩

/-! ### 3. Planar and linear array gradient factorizations -/

/-- Constant-elevation factorization: whenever `∀ i j, lam i j = lam₀`, `cos lam₀` factors out of
both `approxGradTheta` and `approxGradPhi`. -/
theorem approxGrad_const_elevation {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) {lam₀ : ℝ} (hlam : ∀ i j, lam i j = lam₀)
    (ε : ℝ) (σs : Fin K → SourceTag → ℝ) (θ φ : ℝ) :
    approxGradTheta Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ =
      Real.cos lam₀ * ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        Real.sin (θ - ψ i j) * doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ i j ∧
    approxGradPhi Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ =
      Real.cos lam₀ * ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        Real.cos (θ - ψ i j) * doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ i j := by
  constructor
  · rw [approxGradTheta_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hlam i j]; ring
  · rw [approxGradPhi_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hlam i j]; ring

/-- Single-variable linear-array reduced azimuth gradient `∑_{i < j} G_{ij}(θ, 0)`. -/
noncomputable def linearApproxGradTheta {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (σs : Fin K → SourceTag → ℝ) (θ : ℝ) : ℝ :=
  ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
    doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ 0 i j

theorem linearApproxGradTheta_def {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (σs : Fin K → SourceTag → ℝ) (θ : ℝ) :
    linearApproxGradTheta Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ =
      ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ 0 i j := by rfl

/-- On a linear array at `φ = 0` with constant pair elevation `lam = 0` and constant upper-pair
azimuth `ψ_{ij} = ψ₀` for `i < j`, `sin(θ - ψ₀)` factors out of `approxGradTheta`. -/
theorem approxGradTheta_eq_sin_mul_linearApproxGradTheta {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) {ψ₀ : ℝ}
    (hψ : ∀ i j, i < j → ψ i j = ψ₀) (hlam : ∀ i j, lam i j = 0)
    (ε : ℝ) (σs : Fin K → SourceTag → ℝ) (θ : ℝ) :
    approxGradTheta Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ 0 =
      Real.sin (θ - ψ₀) * linearApproxGradTheta Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ := by
  rw [approxGradTheta_def, linearApproxGradTheta_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  rw [hψ i j hij, hlam i j, Real.cos_zero, mul_one]

end Papers.arxiv_2511_10639

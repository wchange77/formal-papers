module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mirza Karamehmedovic, Pierre Marechal, Martin Saebye Caroe, and Lara Baalbaki,
"Multi-resolution deconvolution", arXiv:2512.23342, https://arxiv.org/abs/2512.23342
(Inverse Problems, DOI: https://doi.org/10.1088/1361-6420/ae832b). Original paper copyright (c)
2025-2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2512_23342.ConvergenceRates
public import Papers.arxiv_2512_23342.Defs
public import Papers.arxiv_2512_23342.PointwiseConvergence
public import Papers.arxiv_2512_23342.StabilityTradeoff
public import Papers.arxiv_2512_23342.VariationalOptimality

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Intended-Domain Witnesses for Multi-Resolution Deconvolution

Concrete intended-domain witnesses jointly satisfying all hypotheses of Section 1
(`\label{variational-mollif}`), Assumption 1, and Theorems 1–4 of Karamehmedović, Maréchal, Carøe,
and Baalbaki (*Multi-resolution deconvolution*, `arXiv:2512.23342`), using non-constant piecewise
two-valued resolution profiles `β` from Section 3.3 together with Gaussian and two-sided exponential
(Lorentzian) convolution kernels across dimensions `n ≥ 1` (including `n = 1` and `n = 2`).

## Main declarations

* `Papers.«arxiv-2512.23342».gaussKernel`, `Papers.«arxiv-2512.23342».fourier_gaussKernel`,
  `Papers.«arxiv-2512.23342».contDiff_gaussKernel`,
  `Papers.«arxiv-2512.23342».isAdmissibleMollifier_gaussKernel`: the normalized Gaussian
  `γ(x) = exp(-π ‖x‖²)` on `ℝⁿ` with `𝓕 γ ξ = exp(-π ‖ξ‖²)`, lying in `C^∞ ∩ L¹ ∩ L²` and
  satisfying `IsAdmissibleMollifier`.
* `Papers.«arxiv-2512.23342».euc1Iso`, `Papers.«arxiv-2512.23342».expAbsKernel`,
  `Papers.«arxiv-2512.23342».fourier_expAbsKernel`: the two-sided exponential kernel
  `x ↦ (1/2) * exp(-|x 0|)` on `ℝ¹`, whose Fourier transform is the Lorentzian `(1 + (2π ξ)²)⁻¹`,
  satisfying `a⁻¹ ⟨ξ⟩⁻² ≤ ‖𝓕 γ ξ‖` and `‖1 - 𝓕 φ ξ‖ ≤ (2π)² ‖ξ‖²`.
* `Papers.«arxiv-2512.23342».twoValuedBeta`,
  `Papers.«arxiv-2512.23342».isBoundedResolution_twoValuedBeta`: the piecewise-constant
  variable-resolution profile `β` from Section 3.3 taking value `β₁` on `Ω₁` and `β₂` on `Ω₁ᶜ`.
* `Papers.«arxiv-2512.23342».intendedDomain_variational_witness`: multi-dimensional (`n ≥ 1`)
  non-zero `L²` variational optimality witness for `\label{variational-mollif}` (both mollified and
  unmollified functionals, uniqueness, and a.e. agreement with `reconstructOp`).
* `Papers.«arxiv-2512.23342».intendedDomain_consistency_witness`: multi-dimensional (`n ≥ 1`)
  joint satisfiability witness for Assumption 1 and Theorems 1–2 with Gaussian `γ, φ, f` and
  genuinely non-constant `twoValuedBeta`.
* `Papers.«arxiv-2512.23342».intendedDomain_rate_witness`,
  `Papers.«arxiv-2512.23342».intendedDomain_noisy_rate_witness`: joint satisfiability witnesses for
  Theorem 3 (both noiseless and nonzero scaled-noise `δ ≠ 0`, pointwise and finite non-top `Lᵖ(Ω)`
  error bounds) with two-sided exponential `γ, φ`, non-constant `twoValuedBeta`, and Gaussian `f`.
* `Papers.«arxiv-2512.23342».intendedDomain_stability_witness`,
  `Papers.«arxiv-2512.23342».intendedDomain_multidim_stability_witness`: joint satisfiability
  witnesses for Theorem 4 on `Ω = ball 0 1` (both on `ℝ¹` with `γ̂ = 𝓕 expAbsKernel` and in all
  dimensions `n ≥ 1`, including `n = 2`, with strictly positive finite `Lᵖ(Ω)` norms and
  non-constant `β` attaining `sInf (β '' Ω) = 1/2`).

## Source correspondence

* `main.tex`:
  - Section 1 (`\label{variational-mollif}`):
    `Papers.«arxiv-2512.23342».intendedDomain_variational_witness`.
  - Section 3.3 (`β(x)` two-valued ROI profile): `Papers.«arxiv-2512.23342».twoValuedBeta`,
    `Papers.«arxiv-2512.23342».isBoundedResolution_twoValuedBeta`.
  - Theorems 1–4 joint intended-domain witnesses:
    `Papers.«arxiv-2512.23342».intendedDomain_consistency_witness`,
    `Papers.«arxiv-2512.23342».intendedDomain_rate_witness`,
    `Papers.«arxiv-2512.23342».intendedDomain_noisy_rate_witness`,
    `Papers.«arxiv-2512.23342».intendedDomain_stability_witness`,
    `Papers.«arxiv-2512.23342».intendedDomain_multidim_stability_witness`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Module Real Set Topology
open scoped Convolution ENNReal FourierTransform RealInnerProductSpace

namespace Papers.arxiv_2512_23342

section GaussianAndExponentialWitnesses

variable {n : ℕ}

/-- Normalized Gaussian function `γ(x) = exp(-π ‖x‖²)` on `ℝⁿ`. -/
def gaussKernel (x : Euc n) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ))

/-- Pointwise unfolding formula for `gaussKernel`. -/
theorem gaussKernel_def (x : Euc n) :
    gaussKernel x = Complex.exp (-(Real.pi : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
  rfl

/-- Exact Fourier transform `𝓕 (gaussKernel) ξ = exp(-π ‖ξ‖²) = gaussKernel ξ`. -/
theorem fourier_gaussKernel (ξ : Euc n) :
    𝓕 (gaussKernel (n := n)) ξ = gaussKernel ξ := by
  have hb : (0 : ℝ) < ((Real.pi : ℂ)).re := by simp [Real.pi_pos]
  have h := fourier_gaussian_innerProductSpace (V := Euc n) hb ξ
  have hfin : Module.finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
  rw [hfin] at h
  have hpi : ((Real.pi : ℂ) / (Real.pi : ℂ)) = 1 :=
    div_self (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  rw [hpi, Complex.one_cpow, one_mul] at h
  have hfun : (fun v : Euc n ↦ Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)) = gaussKernel := by
    ext v
    simp [gaussKernel_def]
  rw [hfun] at h
  rw [h, gaussKernel_def]
  congr 1
  have hne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast
  field_simp [hne]

/-- Evaluation of `gaussKernel` at the origin: `gaussKernel 0 = 1`. -/
@[simp]
theorem gaussKernel_zero : gaussKernel (0 : Euc n) = 1 := by
  simp [gaussKernel]

/-- The normalized Gaussian `gaussKernel` is infinitely smooth (`C^∞`) on `ℝⁿ`. -/
theorem contDiff_gaussKernel : ContDiff ℝ (⊤ : ℕ∞) (gaussKernel (n := n)) := by
  have heq : (gaussKernel (n := n)) =
      fun x : Euc n ↦ Complex.ofRealCLM (Real.exp (-Real.pi * ‖x‖ ^ 2)) := by
    ext x
    rw [gaussKernel_def, Complex.ofRealCLM_apply, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [heq]
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_norm_sq ℝ)).exp

/-- Continuity of the normalized Gaussian `gaussKernel` on `ℝⁿ`. -/
theorem continuous_gaussKernel : Continuous (gaussKernel (n := n)) :=
  contDiff_gaussKernel.continuous

/-- Uniform pointwise bound `‖gaussKernel x‖ ≤ 1` for all `x ∈ ℝⁿ`. -/
theorem norm_gaussKernel_le_one (x : Euc n) : ‖gaussKernel x‖ ≤ 1 := by
  have hreal : gaussKernel x = (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℂ) := by
    rw [gaussKernel_def, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hreal, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg ‖x‖])

/-- Lebesgue integrability of `gaussKernel` on `ℝⁿ`. -/
theorem integrable_gaussKernel : Integrable (gaussKernel (n := n)) := by
  have hb : (0 : ℝ) < ((Real.pi : ℂ)).re := by simp [Real.pi_pos]
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Euc n) hb 0 0
  have heq : (fun v : Euc n ↦
      Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2 + 0 * ↑⟪(0 : Euc n), v⟫)) =
      gaussKernel := by
    ext v
    simp [gaussKernel_def]
  rwa [heq] at h

/-- Square-integrability (`MemLp _ 2 volume`) of `gaussKernel` on `ℝⁿ`. -/
theorem memLp_two_gaussKernel : MemLp (gaussKernel (n := n)) 2 volume := by
  have hmeas : AEStronglyMeasurable (gaussKernel (n := n)) volume :=
    continuous_gaussKernel.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hb : (0 : ℝ) < ((2 * Real.pi : ℝ) : ℂ).re := by simp [Real.pi_pos]
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Euc n) hb 0 0
  refine h.norm.congr (.of_forall fun x ↦ ?_)
  dsimp only
  have hreal : gaussKernel x = (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℂ) := by
    rw [gaussKernel_def, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hreal, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have he1 : -((2 * Real.pi : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * ↑⟪(0 : Euc n), x⟫ =
      ((-(2 * Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he1, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [show Real.exp (-Real.pi * ‖x‖ ^ 2) ^ 2 =
      Real.exp (-Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2) from sq _, ← Real.exp_add]
  congr 1
  ring

/-- The normalized Gaussian is an admissible mollifier: `𝓕 gaussKernel ξ = 1 ↔ ξ = 0`. -/
theorem isAdmissibleMollifier_gaussKernel : IsAdmissibleMollifier (gaussKernel (n := n)) := by
  rw [isAdmissibleMollifier_iff]
  intro ξ
  rw [fourier_gaussKernel]
  have hreal : gaussKernel ξ = (Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℂ) := by
    rw [gaussKernel_def, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hreal]
  constructor
  · intro h
    have h1 : Real.exp (-Real.pi * ‖ξ‖ ^ 2) = 1 := by exact_mod_cast h
    rw [Real.exp_eq_one_iff] at h1
    have hnorm : ‖ξ‖ ^ 2 = 0 := by nlinarith [Real.pi_pos]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  · intro h
    rw [h]
    simp

/-- Canonical linear isometry equivalence identifying `EuclideanSpace ℝ (Fin 1)` with `ℝ`. -/
def euc1Iso : Euc 1 ≃ₗᵢ[ℝ] ℝ where
  toFun := fun x ↦ x 0
  invFun := fun r ↦ !₂[r]
  left_inv := fun x ↦ by
    ext i
    fin_cases i
    rfl
  right_inv := fun _ ↦ rfl
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl
  norm_map' := fun x ↦ by
    rw [EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
      sq_abs, Real.sqrt_sq_eq_abs]
    rfl

/-- Coordinate evaluation of `euc1Iso`. -/
@[simp, grind =]
theorem euc1Iso_apply (x : Euc 1) : euc1Iso x = x 0 := by rfl

/-- Inverse evaluation of `euc1Iso`. -/
@[simp, grind =]
theorem euc1Iso_symm_apply (r : ℝ) : euc1Iso.symm r = !₂[r] := by rfl

/-- Two-sided exponential kernel on `ℝ¹`: `expAbsKernel(x) = (1/2) * exp(-|x 0|)`.
Its Fourier transform is the Lorentzian `(1 + (2π ‖ξ‖)²)⁻¹`, satisfying both polynomial
upper and lower bounds `a⁻¹ ⟨ξ⟩⁻² ≤ ‖𝓕 γ ξ‖`. -/
def expAbsKernel (x : Euc 1) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * (Real.exp (-|x 0|) : ℂ)

/-- Pointwise unfolding formula for `expAbsKernel`. -/
theorem expAbsKernel_def (x : Euc 1) :
    expAbsKernel x = ((1 / 2 : ℝ) : ℂ) * (Real.exp (-|x 0|) : ℂ) := by
  rfl

/-- Continuity of the two-sided exponential kernel `expAbsKernel` on `ℝ¹`. -/
theorem continuous_expAbsKernel : Continuous expAbsKernel := by
  have hfun : expAbsKernel = fun x : Euc 1 ↦ ((1 / 2 : ℝ) : ℂ) * (Real.exp (-|x 0|) : ℂ) :=
    funext expAbsKernel_def
  rw [hfun]
  fun_prop

/-- Uniform pointwise bound `‖expAbsKernel x‖ ≤ 1 / 2` on `ℝ¹`. -/
theorem norm_expAbsKernel_le (x : Euc 1) : ‖expAbsKernel x‖ ≤ 1 / 2 := by
  rw [expAbsKernel_def, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : Real.exp (-|x 0|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  linarith

/-- Lebesgue integrability of `expAbsKernel` on `ℝ¹`. -/
theorem integrable_expAbsKernel : Integrable expAbsKernel := by
  have h1 := TauCeti.integrable_exp_mul_I_mul_exp_neg_mul_abs zero_lt_one 0
  have h1r : Integrable (fun r : ℝ ↦ ((1 / 2 : ℝ) : ℂ) * (Real.exp (-|r|) : ℂ)) := by
    have heq : (fun r : ℝ ↦ (Real.exp (-(1 * |r|)) : ℂ)) =
        fun r : ℝ ↦ Complex.exp ((0 : ℝ) * r * Complex.I) * (Real.exp (-(1 * |r|)) : ℂ) := by
      ext r; simp
    have hbase : Integrable (fun r : ℝ ↦ (Real.exp (-|r|) : ℂ)) := by
      simpa [one_mul, heq] using h1
    exact hbase.const_mul _
  have heq : expAbsKernel =
      (fun r : ℝ ↦ ((1 / 2 : ℝ) : ℂ) * (Real.exp (-|r|) : ℂ)) ∘ euc1Iso := by
    ext x
    rw [Function.comp_apply, euc1Iso_apply, expAbsKernel_def]
  rw [heq]
  exact (euc1Iso.measurePreserving.integrable_comp_emb
    euc1Iso.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr h1r

/-- Square-integrability (`MemLp _ 2 volume`) of `expAbsKernel` on `ℝ¹`. -/
theorem memLp_two_expAbsKernel : MemLp expAbsKernel 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm continuous_expAbsKernel.aestronglyMeasurable]
  refine (integrable_expAbsKernel.norm.const_mul (1 / 2 : ℝ)).mono'
    (continuous_expAbsKernel.norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (norm_expAbsKernel_le x) (norm_nonneg _)

/-- Exact Fourier transform of `expAbsKernel`:
`𝓕 expAbsKernel ξ = (1 + (2 π ξ 0)²)⁻¹`. -/
theorem fourier_expAbsKernel (ξ : Euc 1) :
    𝓕 expAbsKernel ξ = (((1 + (2 * Real.pi * ξ 0) ^ 2)⁻¹ : ℝ) : ℂ) := by
  have hcov : 𝓕 expAbsKernel ξ =
      𝓕 (fun r : ℝ ↦ ((1 / 2 : ℝ) : ℂ) * (Real.exp (-(1 * |r|)) : ℂ)) (ξ 0) := by
    rw [Real.fourier_eq, Real.fourier_eq]
    have hint_eq : ∀ x : Euc 1,
        𝐞 (-⟪x, ξ⟫) • expAbsKernel x =
          (fun r : ℝ ↦ 𝐞 (-⟪r, ξ 0⟫) •
            (((1 / 2 : ℝ) : ℂ) * (Real.exp (-(1 * |r|)) : ℂ))) (euc1Iso x) := by
      intro x
      have hin : ⟪x, ξ⟫ = ⟪euc1Iso x, ξ 0⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, RCLike.inner_apply, euc1Iso_apply]
        simp only [dotProduct, star_trivial, Fin.sum_univ_one]
        rfl
      simp only [hin, expAbsKernel_def, euc1Iso_apply, one_mul]
    simp_rw [hint_eq]
    exact euc1Iso.measurePreserving.integral_comp
      euc1Iso.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun r : ℝ ↦ 𝐞 (-⟪r, ξ 0⟫) • (((1 / 2 : ℝ) : ℂ) * (Real.exp (-(1 * |r|)) : ℂ)))
  rw [hcov]
  have hsmul : (fun r : ℝ ↦ ((1 / 2 : ℝ) : ℂ) * (Real.exp (-(1 * |r|)) : ℂ)) =
      ((1 / 2 : ℝ) : ℂ) • (fun r : ℝ ↦ (Real.exp (-(1 * |r|)) : ℂ)) := by
    ext r
    simp [smul_eq_mul]
  rw [hsmul, Real.fourier_const_smul]
  dsimp only [Pi.smul_apply]
  rw [TauCeti.fourier_exp_neg_mul_abs zero_lt_one (ξ 0), smul_eq_mul, ← Complex.ofReal_mul]
  congr 1
  field_simp

/-- Norm of the Fourier transform of `expAbsKernel`:
`‖𝓕 expAbsKernel ξ‖ = (1 + (2π ‖ξ‖)²)⁻¹`. -/
theorem norm_fourier_expAbsKernel_eq (ξ : Euc 1) :
    ‖𝓕 expAbsKernel ξ‖ = (1 + (2 * Real.pi * ‖ξ‖) ^ 2)⁻¹ := by
  rw [fourier_expAbsKernel, Complex.norm_real]
  have hnorm : ‖ξ‖ = |ξ 0| := by
    rw [EuclideanSpace.norm_eq]
    simp [Finset.univ_unique, Real.sqrt_sq_eq_abs]
  have hsq : (2 * Real.pi * ‖ξ‖) ^ 2 = (2 * Real.pi * ξ 0) ^ 2 := by
    rw [hnorm, mul_pow, sq_abs, ← mul_pow]
  rw [hsq, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]

/-- Polynomial lower bound `(4π²)⁻¹ ⟨ξ⟩⁻² ≤ ‖𝓕 expAbsKernel ξ‖` on `ℝ¹`. -/
theorem fourier_expAbsKernel_lower_bound (ξ : Euc 1) :
    (4 * Real.pi ^ 2)⁻¹ * (bracket ξ) ^ (-2 : ℝ) ≤ ‖𝓕 expAbsKernel ξ‖ := by
  rw [norm_fourier_expAbsKernel_eq]
  have hpi2 : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  have h1 : 1 + (2 * Real.pi * ‖ξ‖) ^ 2 ≤ 4 * Real.pi ^ 2 * (1 + ‖ξ‖) ^ 2 := by
    have hmul : (2 * Real.pi * ‖ξ‖) ^ 2 = 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by ring
    have hsq : 1 + ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := by nlinarith [norm_nonneg ξ]
    nlinarith
  have hinv := one_div_le_one_div_of_le (show 0 < 1 + (2 * Real.pi * ‖ξ‖) ^ 2 by positivity) h1
  simp only [one_div] at hinv
  have hbr : (bracket ξ) ^ (-2 : ℝ) = ((1 + ‖ξ‖) ^ 2)⁻¹ := by
    rw [bracket_def, Real.rpow_neg (by positivity)]
    norm_cast
  rw [hbr]
  calc
    (4 * Real.pi ^ 2)⁻¹ * ((1 + ‖ξ‖) ^ 2)⁻¹ = (4 * Real.pi ^ 2 * (1 + ‖ξ‖) ^ 2)⁻¹ := by
          field_simp
    _ ≤ (1 + (2 * Real.pi * ‖ξ‖) ^ 2)⁻¹ := hinv

/-- Polynomial upper bound `‖𝓕 expAbsKernel ξ‖ ≤ 2 ⟨ξ⟩⁻²` on `ℝ¹`. -/
theorem norm_fourier_expAbsKernel_le_two_mul_bracket_rpow (ξ : Euc 1) :
    ‖𝓕 expAbsKernel ξ‖ ≤ 2 * (bracket ξ) ^ (-2 : ℝ) := by
  rw [norm_fourier_expAbsKernel_eq, bracket_def, Real.rpow_neg (by positivity)]
  norm_cast
  have hden : (1 + ‖ξ‖) ^ 2 ≤ 2 * (1 + (2 * Real.pi * ‖ξ‖) ^ 2) := by
    have hpi : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
    have hmul : (2 * Real.pi * ‖ξ‖) ^ 2 = 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by ring
    have h1 : (1 + ‖ξ‖) ^ 2 ≤ 2 * (1 + ‖ξ‖ ^ 2) := by nlinarith [sq_nonneg (‖ξ‖ - 1)]
    nlinarith [sq_nonneg ‖ξ‖]
  have hpos1 : 0 < 1 + (2 * Real.pi * ‖ξ‖) ^ 2 := by positivity
  have hpos2 : 0 < (1 + ‖ξ‖) ^ 2 := by positivity
  rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ hpos1 hpos2]
  linarith

/-- Quadratic low-frequency bound `‖1 - 𝓕 expAbsKernel ζ‖ ≤ 4π² ‖ζ‖²` on `ℝ¹`. -/
theorem norm_one_sub_fourier_expAbsKernel_le (ζ : Euc 1) :
    ‖(1 : ℂ) - 𝓕 expAbsKernel ζ‖ ≤ (4 * Real.pi ^ 2) * ‖ζ‖ ^ (2 : ℝ) := by
  rw [fourier_expAbsKernel]
  have hnorm : ‖ζ‖ = |ζ 0| := by
    rw [EuclideanSpace.norm_eq]
    simp [Finset.univ_unique, Real.sqrt_sq_eq_abs]
  have hsq : ‖ζ‖ ^ (2 : ℝ) = (ζ 0) ^ 2 := by
    rw [hnorm, Real.rpow_two, sq_abs]
  have hden_pos : 0 < 1 + (2 * Real.pi * ζ 0) ^ 2 := by positivity
  have hid_real : (1 : ℝ) - (1 + (2 * Real.pi * ζ 0) ^ 2)⁻¹ =
      (2 * Real.pi * ζ 0) ^ 2 / (1 + (2 * Real.pi * ζ 0) ^ 2) := by
    have hne : 1 + (2 * Real.pi * ζ 0) ^ 2 ≠ 0 := hden_pos.ne'
    field_simp [hne]
    ring
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, hid_real, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hden_pos.le), hsq]
  have hle : (2 * Real.pi * ζ 0) ^ 2 / (1 + (2 * Real.pi * ζ 0) ^ 2) ≤ (2 * Real.pi * ζ 0) ^ 2 :=
    div_le_self (sq_nonneg _) (by linarith [sq_nonneg (2 * Real.pi * ζ 0)])
  refine hle.trans_eq (by ring)

/-- Admissibility of `expAbsKernel` as a mollifier (`𝓕 expAbsKernel ξ = 1 ↔ ξ = 0`). -/
theorem isAdmissibleMollifier_expAbsKernel : IsAdmissibleMollifier expAbsKernel := by
  rw [isAdmissibleMollifier_iff]
  intro ξ
  rw [fourier_expAbsKernel]
  constructor
  · intro h
    have h1 : (1 + (2 * Real.pi * ξ 0) ^ 2)⁻¹ = 1 := by exact_mod_cast h
    have h2 : 1 + (2 * Real.pi * ξ 0) ^ 2 = 1 := inv_eq_one.mp h1
    have hsq : (2 * Real.pi * ξ 0) ^ 2 = 0 := by linarith
    have hmul : 2 * Real.pi * ξ 0 = 0 := sq_eq_zero_iff.mp hsq
    have hξ0 : ξ 0 = 0 := (mul_eq_zero.mp hmul).resolve_left (by positivity)
    ext i
    fin_cases i
    exact hξ0
  · intro h
    rw [h]
    simp

/-- Piecewise-constant two-valued variable-resolution function `β`:
`β(x) = β₁` on the region of interest `Ω₁` and `β(x) = β₂` on `Ω₁ᶜ`. -/
def twoValuedBeta (Ω₁ : Set (Euc n)) (β₁ β₂ : ℝ) (x : Euc n) : ℝ :=
  Ω₁.indicator (fun _ ↦ β₁) x + Ω₁ᶜ.indicator (fun _ ↦ β₂) x

/-- Pointwise unfolding formula for `twoValuedBeta`. -/
theorem twoValuedBeta_def (Ω₁ : Set (Euc n)) (β₁ β₂ : ℝ) (x : Euc n) :
    twoValuedBeta Ω₁ β₁ β₂ x =
      Ω₁.indicator (fun _ ↦ β₁) x + Ω₁ᶜ.indicator (fun _ ↦ β₂) x := by
  rfl

/-- Inside `Ω₁`, `twoValuedBeta Ω₁ β₁ β₂ x = β₁`. -/
@[simp, grind =]
theorem twoValuedBeta_of_mem {Ω₁ : Set (Euc n)} {β₁ β₂ : ℝ} {x : Euc n} (hx : x ∈ Ω₁) :
    twoValuedBeta Ω₁ β₁ β₂ x = β₁ := by
  simp [twoValuedBeta_def, Set.indicator_of_mem hx,
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]

/-- Outside `Ω₁`, `twoValuedBeta Ω₁ β₁ β₂ x = β₂`. -/
@[simp, grind =]
theorem twoValuedBeta_of_notMem {Ω₁ : Set (Euc n)} {β₁ β₂ : ℝ} {x : Euc n} (hx : x ∉ Ω₁) :
    twoValuedBeta Ω₁ β₁ β₂ x = β₂ := by
  simp [twoValuedBeta_def, Set.indicator_of_notMem hx, Set.indicator_of_mem (Set.mem_compl hx)]

/-- Every two-valued profile with positive constants `β₁, β₂ > 0` satisfies
`IsBoundedResolution`. -/
theorem isBoundedResolution_twoValuedBeta (Ω₁ : Set (Euc n)) {β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    IsBoundedResolution (twoValuedBeta Ω₁ β₁ β₂) := by
  rw [isBoundedResolution_iff]
  refine ⟨min β₁ β₂, max β₁ β₂, lt_min hβ₁ hβ₂, fun x ↦ ?_⟩
  by_cases hx : x ∈ Ω₁
  · rw [twoValuedBeta_of_mem hx]
    exact ⟨min_le_left _ _, le_max_left _ _⟩
  · rw [twoValuedBeta_of_notMem hx]
    exact ⟨min_le_right _ _, le_max_right _ _⟩

/-- Measurability of `twoValuedBeta Ω₁ β₁ β₂` for measurable `Ω₁`. -/
theorem measurable_twoValuedBeta {Ω₁ : Set (Euc n)} (hΩ₁ : MeasurableSet Ω₁) (β₁ β₂ : ℝ) :
    Measurable (twoValuedBeta Ω₁ β₁ β₂) := by
  have hfun : twoValuedBeta Ω₁ β₁ β₂ =
      fun x : Euc n ↦ Ω₁.indicator (fun _ ↦ β₁) x + Ω₁ᶜ.indicator (fun _ ↦ β₂) x :=
    funext (twoValuedBeta_def Ω₁ β₁ β₂)
  rw [hfun]
  exact (measurable_const.indicator hΩ₁).add (measurable_const.indicator hΩ₁.compl)

private def firstAxisVec (hn : 0 < n) (r : ℝ) : Euc n :=
  WithLp.toLp 2 (Function.update (0 : Fin n → ℝ) ⟨0, hn⟩ r)

private lemma norm_firstAxisVec (hn : 0 < n) (r : ℝ) :
    ‖firstAxisVec hn r‖ = |r| := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ i : Fin n, ‖(firstAxisVec hn r) i‖ ^ 2) = r ^ 2 := by
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp [firstAxisVec]
    · intro j _ hj
      simp [firstAxisVec, hj]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  rw [hsum, Real.sqrt_sq_eq_abs]

private lemma memLp_two_convolution_of_norm_le {a b : Euc n → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (ha_bdd : ∀ x : Euc n, ‖a x‖ ≤ M) (ha₁ : Integrable a) (hb₁ : Integrable b) :
    Integrable (a ⋆[ContinuousLinearMap.mul ℂ ℂ] b) ∧
      MemLp (a ⋆[ContinuousLinearMap.mul ℂ ℂ] b) 2 volume := by
  have hc₁ : Integrable (a ⋆[ContinuousLinearMap.mul ℂ ℂ] b) :=
    ha₁.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ) hb₁
  refine ⟨hc₁, ?_⟩
  rw [memLp_two_iff_integrable_sq_norm hc₁.aestronglyMeasurable]
  let B : ℝ := M * ∫ y : Euc n, ‖b y‖
  have hB : 0 ≤ B := mul_nonneg hM (integral_nonneg fun _ ↦ norm_nonneg _)
  have hbdd : ∀ x : Euc n, ‖(a ⋆[ContinuousLinearMap.mul ℂ ℂ] b) x‖ ≤ B := by
    intro x
    rw [MeasureTheory.convolution_def]
    have hdom : Integrable (fun t : Euc n ↦ M * ‖b (x - t)‖) := by
      have hmp : MeasurePreserving (fun t : Euc n ↦ x - t) volume volume := by
        simpa only [Function.comp_def, ← sub_eq_add_neg] using
          (measurePreserving_add_left (volume : Measure (Euc n)) x).comp
            (Measure.measurePreserving_neg volume)
      exact (hmp.integrable_comp_of_integrable hb₁).norm.const_mul M
    have hle := norm_integral_le_integral_norm (μ := volume)
      (fun t : Euc n ↦ ContinuousLinearMap.mul ℂ ℂ (a t) (b (x - t)))
    have h1 : (∫ t : Euc n, ‖ContinuousLinearMap.mul ℂ ℂ (a t) (b (x - t))‖) ≤
        ∫ t : Euc n, M * ‖b (x - t)‖ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom
        (ae_of_all _ fun t ↦ ?_)
      simp only [ContinuousLinearMap.mul_apply', norm_mul]
      exact mul_le_mul_of_nonneg_right (ha_bdd t) (norm_nonneg _)
    have h2 : ∫ t : Euc n, M * ‖b (x - t)‖ = B := by
      rw [integral_const_mul]
      congr 1
      have hmp : MeasurePreserving (fun t : Euc n ↦ x - t) volume volume := by
        simpa only [Function.comp_def, ← sub_eq_add_neg] using
          (measurePreserving_add_left (volume : Measure (Euc n)) x).comp
            (Measure.measurePreserving_neg volume)
      let e : Euc n ≃ₜ Euc n :=
        { toFun := fun t ↦ x - t
          invFun := fun t ↦ x - t
          left_inv := fun t ↦ sub_sub_cancel x t
          right_inv := fun t ↦ sub_sub_cancel x t
          continuous_toFun := continuous_const.sub continuous_id
          continuous_invFun := continuous_const.sub continuous_id }
      exact hmp.integral_comp e.measurableEmbedding (fun t : Euc n ↦ ‖b t‖)
    exact hle.trans (h1.trans_eq h2)
  refine (hc₁.norm.const_mul B).mono' (hc₁.aestronglyMeasurable.norm.pow 2) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hbdd x) (norm_nonneg _)

/-- **Multi-dimensional intended-domain consistency witness (`n ≥ 1`, including `n = 2`)**:
On `ℝⁿ` (`0 < n`), with Gaussian kernel `γ = gaussKernel`, Gaussian mollifier `φ = gaussKernel`,
genuinely non-constant two-valued resolution `β = twoValuedBeta (ball 0 1) (4/5) (32/5)`,
target `f = gaussKernel`, and exact data `g = γ ⋆ f`: all standing bounded-resolution,
admissibility, and integrability hypotheses (`IsBoundedResolution`, `IsAdmissibleMollifier`,
`𝓕 γ 0 ≠ 0`, `f, g ∈ L¹ ∩ L²`) hold simultaneously, `β` attains distinct values `4/5` and `32/5`,
and `R_{α,β} g x → f x` as `α ↘ 0` at every `x : Euc n`. -/
theorem intendedDomain_consistency_witness (hn : 0 < n) :
    let β : Euc n → ℝ := twoValuedBeta (Metric.ball 0 1) (4 / 5) (32 / 5)
    let γ : Euc n → ℂ := gaussKernel (n := n)
    let φ : Euc n → ℂ := gaussKernel (n := n)
    let f : Euc n → ℂ := gaussKernel (n := n)
    let g : Euc n → ℂ := γ ⋆[ContinuousLinearMap.mul ℂ ℂ] f
    IsBoundedResolution β ∧
      (∃ x₁ x₂ : Euc n, β x₁ ≠ β x₂) ∧
      IsAdmissibleMollifier φ ∧
      𝓕 γ 0 ≠ 0 ∧
      Integrable f ∧ MemLp f 2 volume ∧
      Integrable g ∧ MemLp g 2 volume ∧
      (∀ x : Euc n,
        Tendsto (fun α : ℝ ↦ reconstructOp (𝓕 γ) (𝓕 φ) α β g x)
          (𝓝[>] (0 : ℝ)) (𝓝 (f x))) := by
  intro β γ φ f g
  have hβ : IsBoundedResolution β :=
    isBoundedResolution_twoValuedBeta (Metric.ball 0 1) (by norm_num) (by norm_num)
  have hβ_nonconst : ∃ x₁ x₂ : Euc n, β x₁ ≠ β x₂ := by
    refine ⟨0, firstAxisVec hn 2, ?_⟩
    have hx₁ : (0 : Euc n) ∈ Metric.ball (0 : Euc n) 1 := Metric.mem_ball_self zero_lt_one
    have hx₂ : firstAxisVec hn 2 ∉ Metric.ball (0 : Euc n) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_firstAxisVec]
      norm_num
    rw [show β 0 = 4 / 5 from twoValuedBeta_of_mem hx₁,
      show β (firstAxisVec hn 2) = 32 / 5 from twoValuedBeta_of_notMem hx₂]
    norm_num
  have hg : Integrable g ∧ MemLp g 2 volume :=
    memLp_two_convolution_of_norm_le zero_le_one norm_gaussKernel_le_one
      integrable_gaussKernel integrable_gaussKernel
  have hγ0 : 𝓕 γ 0 ≠ 0 := by
    rw [fourier_gaussKernel, gaussKernel_zero]
    exact one_ne_zero
  have hfF : Integrable (𝓕 f) := by
    have heq : 𝓕 (gaussKernel (n := n)) = gaussKernel := funext fourier_gaussKernel
    rw [show f = gaussKernel (n := n) from rfl, heq]
    exact integrable_gaussKernel
  have hγ_ne : ∀ᵐ ξ : Euc n, 𝓕 γ ξ ≠ 0 := by
    refine ae_of_all _ fun ξ ↦ ?_
    rw [show γ = gaussKernel (n := n) from rfl, fourier_gaussKernel, gaussKernel_def]
    exact Complex.exp_ne_zero _
  have hg_fourier : ∀ᵐ ξ : Euc n, 𝓕 g ξ = 𝓕 γ ξ * 𝓕 f ξ :=
    ae_of_all _ fun ξ ↦ fourier_convolution_eq integrable_gaussKernel integrable_gaussKernel ξ
  refine ⟨hβ, hβ_nonconst, isAdmissibleMollifier_gaussKernel, hγ0, integrable_gaussKernel,
    memLp_two_gaussKernel, hg.1, hg.2, fun x ↦ ?_⟩
  exact tendsto_reconstructOp_pointwise_of_integrable
    integrable_gaussKernel isAdmissibleMollifier_gaussKernel
    integrable_gaussKernel hfF continuous_gaussKernel.continuousAt
    integrable_gaussKernel.continuous_fourier.aestronglyMeasurable
    hγ_ne hg_fourier

private lemma memFourierWeightSpace_gaussKernel (s : ℝ) (hs : 0 ≤ s) :
    MemFourierWeightSpace s (gaussKernel (n := n)) := by
  rw [memFourierWeightSpace_iff]
  have heq : (fun ξ : Euc n ↦ ‖ξ‖ ^ s * ‖𝓕 (gaussKernel (n := n)) ξ‖) =
      fun ξ : Euc n ↦ ‖ξ‖ ^ s * ‖gaussKernel ξ‖ := by
    ext ξ; rw [fourier_gaussKernel]
  rw [heq]
  have hb : (0 : ℝ) < ((Real.pi / 2 : ℝ) : ℂ).re := by simp [Real.pi_pos]
  have hbase := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Euc n) hb 0 0
  have hreal_int : Integrable (fun ξ : Euc n ↦ Real.exp (-(Real.pi / 2) * ‖ξ‖ ^ 2)) := by
    refine hbase.norm.congr (.of_forall fun ξ ↦ ?_)
    dsimp only
    have he1 : -((Real.pi / 2 : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2 + 0 * ↑⟪(0 : Euc n), ξ⟫ =
        ((-(Real.pi / 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [he1, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    ring_nf
  set k : ℕ := ⌈s⌉₊
  have hk_pow : ∀ ξ : Euc n, ‖ξ‖ ^ s ≤ 1 + ‖ξ‖ ^ k := by
    intro ξ
    by_cases h1 : ‖ξ‖ ≤ 1
    · exact (Real.rpow_le_one (norm_nonneg ξ) h1 hs).trans
        (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _))
    · push Not at h1
      have hle := Real.rpow_le_rpow_of_exponent_le h1.le (Nat.le_ceil s)
      rw [Real.rpow_natCast] at hle
      exact hle.trans (le_add_of_nonneg_left zero_le_one)
  have hpoly_exp : ∀ r : ℝ, 0 ≤ r → r ^ k * Real.exp (-(Real.pi / 2) * r ^ 2) ≤
      ((k : ℝ) / Real.pi) ^ ((k : ℝ) / 2) := by
    intro r hr
    by_cases hk0 : k = 0
    · simp only [hk0, pow_zero, Nat.cast_zero, zero_div, Real.rpow_zero, one_mul]
      exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg r])
    · have hpos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      by_cases hr0 : r = 0
      · subst hr0
        rw [zero_pow hk0, zero_mul]
        positivity
      · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
        have hlt : 0 < Real.pi / 2 * r ^ 2 := by positivity
        have hmin : (k : ℝ) / 2 * Real.log (Real.pi / 2 * r ^ 2) - Real.pi / 2 * r ^ 2 ≤
            (k : ℝ) / 2 * Real.log ((k : ℝ) / 2) - (k : ℝ) / 2 := by
          have hlog := Real.log_le_sub_one_of_pos
            (show 0 < (Real.pi / 2 * r ^ 2) / ((k : ℝ) / 2) by positivity)
          rw [Real.log_div hlt.ne' (by positivity)] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (k : ℝ) / 2)
          have hne : ((k : ℝ) / 2) ≠ 0 := by positivity
          have hrw : (k : ℝ) / 2 * (Real.pi / 2 * r ^ 2 / ((k : ℝ) / 2) - 1) =
              Real.pi / 2 * r ^ 2 - (k : ℝ) / 2 := by
            field_simp [hne]
          rw [hrw] at hmul
          linarith
        have h_rk : r ^ k = (Real.pi / 2) ^ (-(k : ℝ) / 2) *
            (Real.pi / 2 * r ^ 2) ^ ((k : ℝ) / 2) := by
          rw [Real.mul_rpow (by positivity) (sq_nonneg r),
            ← Real.rpow_natCast r 2, ← Real.rpow_mul hr,
            show (2 : ℕ) * ((k : ℝ) / 2) = (k : ℝ) by push_cast; ring, Real.rpow_natCast,
            ← mul_assoc, ← Real.rpow_add (by positivity)]
          have : -(k : ℝ) / 2 + (k : ℝ) / 2 = 0 := by ring
          rw [this, Real.rpow_zero, one_mul]
        have hpow_le : (Real.pi / 2 * r ^ 2) ^ ((k : ℝ) / 2) * Real.exp (-(Real.pi / 2 * r ^ 2)) ≤
            ((k : ℝ) / 2) ^ ((k : ℝ) / 2) * Real.exp (-((k : ℝ) / 2)) := by
          rw [← Real.exp_log (Real.rpow_pos_of_pos hlt _), ← Real.exp_add,
            ← Real.exp_log (Real.rpow_pos_of_pos (by positivity : 0 < (k : ℝ) / 2) _),
            ← Real.exp_add, Real.log_rpow hlt, Real.log_rpow (by positivity)]
          exact Real.exp_le_exp.mpr hmin
        have h_e : Real.exp (-((k : ℝ) / 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith)
        have h_all : (Real.pi / 2 * r ^ 2) ^ ((k : ℝ) / 2) * Real.exp (-(Real.pi / 2) * r ^ 2) ≤
            ((k : ℝ) / 2) ^ ((k : ℝ) / 2) := by
          calc
            (Real.pi / 2 * r ^ 2) ^ ((k : ℝ) / 2) * Real.exp (-(Real.pi / 2) * r ^ 2)
                = (Real.pi / 2 * r ^ 2) ^ ((k : ℝ) / 2) * Real.exp (-(Real.pi / 2 * r ^ 2)) := by
                    ring_nf
            _ ≤ ((k : ℝ) / 2) ^ ((k : ℝ) / 2) * Real.exp (-((k : ℝ) / 2)) := hpow_le
            _ ≤ ((k : ℝ) / 2) ^ ((k : ℝ) / 2) * 1 :=
                  mul_le_mul_of_nonneg_left h_e (by positivity)
            _ = ((k : ℝ) / 2) ^ ((k : ℝ) / 2) := mul_one _
        calc
          r ^ k * Real.exp (-(Real.pi / 2) * r ^ 2)
              = (Real.pi / 2) ^ (-(k : ℝ) / 2) *
                  ((Real.pi / 2 * r ^ 2) ^ ((k : ℝ) / 2) * Real.exp (-(Real.pi / 2) * r ^ 2)) := by
                  rw [h_rk]; ring
          _ ≤ (Real.pi / 2) ^ (-(k : ℝ) / 2) * ((k : ℝ) / 2) ^ ((k : ℝ) / 2) :=
                mul_le_mul_of_nonneg_left h_all (by positivity)
          _ = ((k : ℝ) / Real.pi) ^ ((k : ℝ) / 2) := by
                rw [show -(k : ℝ) / 2 = -((k : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
                  ← Real.inv_rpow (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
                congr 1
                field_simp
  let M : ℝ := 1 + ((k : ℝ) / Real.pi) ^ ((k : ℝ) / 2)
  have hdom : Integrable (fun ξ : Euc n ↦ M * Real.exp (-(Real.pi / 2) * ‖ξ‖ ^ 2)) :=
    hreal_int.const_mul M
  have hmeas : AEStronglyMeasurable (fun ξ : Euc n ↦ ‖ξ‖ ^ s * ‖gaussKernel ξ‖) volume :=
    ((continuous_norm.rpow_const fun _ ↦ Or.inr hs).mul
      continuous_gaussKernel.norm).aestronglyMeasurable
  refine hdom.mono' hmeas (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
  have hg_norm : ‖gaussKernel ξ‖ = Real.exp (-(Real.pi / 2) * ‖ξ‖ ^ 2) *
      Real.exp (-(Real.pi / 2) * ‖ξ‖ ^ 2) := by
    have hreal : gaussKernel ξ = (Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℂ) := by
      rw [gaussKernel_def, Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [hreal, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf
  rw [hg_norm]
  have hsplit : ‖ξ‖ ^ s * (Real.exp (-(Real.pi / 2) * ‖ξ‖ ^ 2) *
      Real.exp (-(Real.pi / 2) * ‖ξ‖ ^ 2)) ≤
      (1 + ‖ξ‖ ^ k * Real.exp (-(Real.pi / 2) * ‖ξ‖ ^ 2)) *
        Real.exp (-(Real.pi / 2) * ‖ξ‖ ^ 2) := by
    have h1 := hk_pow ξ
    have hle1 : Real.exp (-(Real.pi / 2) * ‖ξ‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg ‖ξ‖])
    have ha : ‖ξ‖ ^ s * Real.exp (-(Real.pi / 2) * ‖ξ‖ ^ 2) ≤
        (1 + ‖ξ‖ ^ k) * Real.exp (-(Real.pi / 2) * ‖ξ‖ ^ 2) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have hb : (1 + ‖ξ‖ ^ k) * Real.exp (-(Real.pi / 2) * ‖ξ‖ ^ 2) ≤
        1 + ‖ξ‖ ^ k * Real.exp (-(Real.pi / 2) * ‖ξ‖ ^ 2) := by
      nlinarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha.trans hb) (Real.exp_pos _).le
  exact hsplit.trans (mul_le_mul_of_nonneg_right
    (by linarith [hpoly_exp ‖ξ‖ (norm_nonneg _)]) (Real.exp_pos _).le)

/-- **Intended-domain convergence rate witness (pointwise and finite `Lᵖ(Ω)` error)**:
On `ℝ¹`, with two-sided exponential kernel `γ = expAbsKernel` (`a⁻¹ ⟨ξ⟩⁻² ≤ |γ̂(ξ)|`),
two-sided exponential mollifier `φ = expAbsKernel` (`|1 - φ̂(ξ)| ≤ (2π)² ‖ξ‖²`), non-constant
`β = twoValuedBeta (ball 0 1) (1/2) 1`, target `f = gaussKernel`, and `g = γ ⋆ f`:
all standing assumptions (`IsBoundedResolution`, `IsAdmissibleMollifier`, `𝓕 γ 0 ≠ 0`,
`f, g ∈ L¹ ∩ L²`) and the noiseless convergence-rate hypotheses hold simultaneously, yielding both
the pointwise `O((α β x)²)` rate and a finite (`< ⊤`) `Lᵖ(ball 0 1)` rate bound for every `p`. -/
theorem intendedDomain_rate_witness {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (p : ℝ≥0∞) (x : Euc 1) :
    let Ω : Set (Euc 1) := Metric.ball 0 1
    let β := twoValuedBeta Ω (1 / 2) 1
    let g := expAbsKernel ⋆[ContinuousLinearMap.mul ℂ ℂ] gaussKernel (n := 1)
    let K := (4 * Real.pi ^ 2) *
      (1 + (4 * Real.pi ^ 2) ^ 2 * (4 * Real.pi ^ 2) * (1 : ℝ) ^ (2 : ℝ)) *
      ∫ ξ : Euc 1, (bracket ξ) ^ (2 * ((2 : ℝ) + 2)) * ‖𝓕 (gaussKernel (n := 1)) ξ‖
    IsBoundedResolution β ∧
      IsAdmissibleMollifier expAbsKernel ∧
      𝓕 expAbsKernel 0 ≠ 0 ∧
      Integrable g ∧ MemLp g 2 volume ∧
      ‖gaussKernel (n := 1) x - reconstructOp (𝓕 expAbsKernel) (𝓕 expAbsKernel) α β g x‖ ≤
        (α * β x) ^ (2 : ℝ) * K ∧
      eLpNorm (fun y ↦ gaussKernel (n := 1) y -
          reconstructOp (𝓕 expAbsKernel) (𝓕 expAbsKernel) α β g y)
        p (volume.restrict Ω) ≤
        ENNReal.ofReal K * eLpNorm (fun y ↦ (α * β y) ^ (2 : ℝ)) p (volume.restrict Ω) ∧
      eLpNorm (fun y ↦ (α * β y) ^ (2 : ℝ)) p (volume.restrict Ω) < ⊤ := by
  intro Ω β g K
  have hβ : IsBoundedResolution β :=
    isBoundedResolution_twoValuedBeta Ω (by norm_num) zero_lt_one
  have hβ_meas : Measurable β := measurable_twoValuedBeta Metric.isOpen_ball.measurableSet _ _
  have hγ0 : 𝓕 expAbsKernel 0 ≠ 0 := by
    rw [fourier_expAbsKernel]
    simp
  have hg : Integrable g ∧ MemLp g 2 volume :=
    memLp_two_convolution_of_norm_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      norm_expAbsKernel_le integrable_expAbsKernel integrable_gaussKernel
  have ha : 1 ≤ (4 * Real.pi ^ 2) := by nlinarith [Real.two_le_pi]
  have hβ_pos : ∀ y : Euc 1, 0 < β y := fun y ↦ by
    by_cases hy : y ∈ Ω
    · rw [show β y = 1 / 2 from twoValuedBeta_of_mem hy]; norm_num
    · rw [show β y = 1 from twoValuedBeta_of_notMem hy]; norm_num
  have hβ_le : ∀ y : Euc 1, β y ≤ 1 := fun y ↦ by
    by_cases hy : y ∈ Ω
    · rw [show β y = 1 / 2 from twoValuedBeta_of_mem hy]; norm_num
    · rw [show β y = 1 from twoValuedBeta_of_notMem hy]
  have hg_fourier : ∀ᵐ ξ : Euc 1, 𝓕 g ξ = 𝓕 expAbsKernel ξ * 𝓕 (gaussKernel (n := 1)) ξ :=
    ae_of_all _ fun ξ ↦ fourier_convolution_eq integrable_expAbsKernel integrable_gaussKernel ξ
  have hΩ_fin : volume Ω < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : Euc 1) 1).measure_lt_top
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hΩ_fin]⟩
  have hfin_rhs : eLpNorm (fun y ↦ (α * β y) ^ (2 : ℝ)) p (volume.restrict Ω) < ⊤ := by
    have hmem : MemLp (fun y : Euc 1 ↦ (α * β y) ^ (2 : ℝ)) p (volume.restrict Ω) := by
      refine MemLp.of_bound
        (((measurable_const.mul hβ_meas).pow_const (2 : ℝ)).aestronglyMeasurable) 1
        (.of_forall fun y ↦ ?_)
      have hnn : 0 ≤ α * β y := mul_nonneg hα_pos.le (hβ_pos y).le
      have hle1 : α * β y ≤ 1 := by nlinarith [hβ_le y]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _)]
      exact Real.rpow_le_one hnn hle1 (by norm_num)
    exact hmem.eLpNorm_lt_top
  refine ⟨hβ, isAdmissibleMollifier_expAbsKernel, hγ0, hg.1, hg.2, ?_, ?_, hfin_rhs⟩
  · exact norm_sub_reconstructOp_noiseless_le ha (by norm_num) (by positivity) (by norm_num)
      hα_pos hα_le (hβ_pos x) (hβ_le x)
      integrable_expAbsKernel.continuous_fourier.aestronglyMeasurable
      fourier_expAbsKernel_lower_bound
      integrable_expAbsKernel.continuous_fourier.measurable
      norm_one_sub_fourier_expAbsKernel_le integrable_gaussKernel
      (memFourierWeightSpace_gaussKernel (2 * ((2 : ℝ) + 2)) (by norm_num))
      continuous_gaussKernel.continuousAt hg_fourier
  · exact eLpNorm_sub_reconstructOp_noiseless_le ha (by norm_num) (by positivity) (by norm_num)
      hα_pos hα_le hβ_meas hβ_pos hβ_le
      integrable_expAbsKernel.continuous_fourier.measurable
      fourier_expAbsKernel_lower_bound
      integrable_expAbsKernel.continuous_fourier.measurable
      norm_one_sub_fourier_expAbsKernel_le integrable_gaussKernel
      (memFourierWeightSpace_gaussKernel (2 * ((2 : ℝ) + 2)) (by norm_num))
      continuous_gaussKernel hg.1 hg_fourier p (volume.restrict Ω)

/-- **Intended-domain stability trade-off witness on `ℝ¹` (`γ = expAbsKernel`)**:
On `Ω = ball 0 1 ⊆ ℝ¹`, with two-sided exponential kernel `γ̂ = 𝓕 expAbsKernel` (`b = 2`),
radial power-decay mollifier `Φ(t) = (1 + t)⁻⁴` (`d = 4 > 1 + 2 = n + b`), non-constant
`β = twoValuedBeta (ball 0 (1/2)) (1/2) 1`, and `α = 1`: all Schur stability hypotheses
hold simultaneously, `sInf (β '' Ω) = 1 / 2`, and `eLpNorm_reconstructOp_sub_le_cInf` yields the
uniform `Lᵖ(Ω)` stability bound for any `p ≥ 1` and `g₁, g₂ ∈ L¹(ℝ¹)` supported in `Ω`. -/
theorem intendedDomain_stability_witness {p : ℝ≥0∞} (hp : 1 ≤ p) {g₁ g₂ : Euc 1 → ℂ}
    (hg₁_int : Integrable g₁) (hg₂_int : Integrable g₂)
    (hg₁_supp : ∀ y ∉ Metric.ball (0 : Euc 1) 1, g₁ y = 0)
    (hg₂_supp : ∀ y ∉ Metric.ball (0 : Euc 1) 1, g₂ y = 0) :
    let Ω : Set (Euc 1) := Metric.ball 0 1
    let β := twoValuedBeta (Metric.ball 0 (1 / 2)) (1 / 2) 1
    let φhat : Euc 1 → ℂ := fun ζ ↦ ((((1 : ℝ) + ‖ζ‖) ^ (-4 : ℝ) : ℝ) : ℂ)
    IsBoundedResolution β ∧
      𝓕 expAbsKernel 0 ≠ 0 ∧
      (∀ ζ : Euc 1, φhat ζ = 1 ↔ ζ = 0) ∧
      sInf (β '' Ω) = (1 / 2 : ℝ) ∧
      eLpNorm (fun x : Euc 1 ↦
          reconstructOp (𝓕 expAbsKernel) φhat 1 β g₁ x -
          reconstructOp (𝓕 expAbsKernel) φhat 1 β g₂ x)
        p (volume.restrict Ω) ≤
        ENNReal.ofReal
          ((4 * Real.pi ^ 2) ^ 3 * 1 * (volume Ω).toReal *
            (2 * Real.pi ^ ((1 : ℝ) / 2) / (Real.Gamma ((1 : ℝ) / 2) * (4 - (1 : ℝ) - 2))) *
            (1 * sInf (β '' Ω)) ^ (-(1 : ℝ) - 2)) *
          eLpNorm (fun y ↦ g₁ y - g₂ y) p (volume.restrict Ω) := by
  intro Ω β φhat
  have hΩ_meas : MeasurableSet Ω := Metric.isOpen_ball.measurableSet
  have hΩ_ne : Ω.Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hΩ_fin : volume Ω ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : Euc 1) 1).measure_lt_top).ne
  have ha : 1 ≤ (4 * Real.pi ^ 2) := by nlinarith [Real.two_le_pi]
  have hβ_bdd : IsBoundedResolution β :=
    isBoundedResolution_twoValuedBeta (Metric.ball 0 (1 / 2)) (by norm_num) zero_lt_one
  have hβ_meas : Measurable β := measurable_twoValuedBeta Metric.isOpen_ball.measurableSet _ _
  have hγ0 : 𝓕 expAbsKernel 0 ≠ 0 := by
    rw [fourier_expAbsKernel]
    simp
  have hφ_adm : ∀ ζ : Euc 1, φhat ζ = 1 ↔ ζ = 0 := by
    intro ζ
    dsimp only [φhat]
    constructor
    · intro h
      have h1 : (1 + ‖ζ‖) ^ (-4 : ℝ) = 1 := by exact_mod_cast h
      have hpos : 0 < 1 + ‖ζ‖ := by linarith [norm_nonneg ζ]
      have hlog := congrArg Real.log h1
      rw [Real.log_rpow hpos, Real.log_one] at hlog
      have hlog0 : Real.log (1 + ‖ζ‖) = 0 := (mul_eq_zero.mp hlog).resolve_left (by norm_num)
      have h1norm : 1 + ‖ζ‖ = 1 := by
        rw [← Real.exp_log hpos, hlog0, Real.exp_zero]
      have hnorm0 : ‖ζ‖ = 0 := by linarith
      exact norm_eq_zero.mp hnorm0
    · intro h
      rw [h, norm_zero, add_zero, Real.one_rpow]
      norm_num
  have hinf_eq : sInf (β '' Ω) = (1 / 2 : ℝ) := by
    refine le_antisymm ?_ ?_
    · refine csInf_le (hβ_bdd.bddBelow.mono (Set.image_subset_range _ _)) ?_
      refine ⟨0, Metric.mem_ball_self zero_lt_one, ?_⟩
      exact twoValuedBeta_of_mem (Metric.mem_ball_self (by norm_num))
    · refine le_csInf (hΩ_ne.image β) ?_
      rintro _ ⟨x, _, rfl⟩
      dsimp only [β]
      by_cases hx : x ∈ Metric.ball (0 : Euc 1) (1 / 2)
      · rw [twoValuedBeta_of_mem hx]
      · rw [twoValuedBeta_of_notMem hx]
        norm_num
  have hB_le : 1 * sInf (β '' Ω) ≤ 1 := by
    rw [one_mul, hinf_eq]
    norm_num
  have hγ_meas : Measurable (𝓕 expAbsKernel) :=
    integrable_expAbsKernel.continuous_fourier.measurable
  have hΦ_meas : Measurable (fun t : ℝ ↦ (1 + t) ^ (-4 : ℝ)) :=
    (measurable_const.add measurable_id).pow_const (-4 : ℝ)
  have h := eLpNorm_reconstructOp_sub_le_cInf Nat.zero_lt_one hΩ_meas hΩ_ne hΩ_fin
    ha (by norm_num) zero_le_one (by norm_num : ((1 : ℕ) : ℝ) + 2 < 4)
    zero_lt_one hβ_bdd hβ_meas hB_le hγ_meas fourier_expAbsKernel_lower_bound
    hΦ_meas (fun t ht ↦ by rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul])
    hp hg₁_int hg₂_int hg₁_supp hg₂_supp
  refine ⟨hβ_bdd, hγ0, hφ_adm, hinf_eq, ?_⟩
  simpa only [Nat.cast_one] using h

/-- **Multi-dimensional stability witness (`n ≥ 1`, including `n = 2`) with non-degenerate `Lᵖ`
data**: on `Ω = ball 0 1 ⊆ ℝⁿ` (`0 < n`), with `β = twoValuedBeta (ball 0 (1/2)) (1/2) 1`,
`γ̂(ξ) = ⟨ξ⟩⁻²`, `Φ(t) = (1 + t)^(-(n + 3))` (`d = n + 3 > n + 2`), `g₁ = Ω.indicator gaussKernel`,
and `g₂ = 0`, `β` takes distinct values `1/2` and `1` inside `Ω`, `sInf (β '' Ω) = 1/2`,
`0 < ‖g₁ - g₂‖_{Lᵖ(Ω)} < ⊤` (preventing both `0 ≤ 0` and `_ ≤ ⊤` vacuity), and the uniform
`Lᵖ(Ω)` Schur stability bound holds for every `p ∈ [1, ∞]`. -/
theorem intendedDomain_multidim_stability_witness (hn : 0 < n) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    let Ω : Set (Euc n) := Metric.ball 0 1
    let β := twoValuedBeta (Metric.ball (0 : Euc n) (1 / 2)) (1 / 2) 1
    let γhat : Euc n → ℂ := fun ξ ↦ (((bracket ξ) ^ (-2 : ℝ) : ℝ) : ℂ)
    let Φ : ℝ → ℝ := fun t ↦ (1 + t) ^ (-((n : ℝ) + 3))
    let g₁ : Euc n → ℂ := Ω.indicator (gaussKernel (n := n))
    let g₂ : Euc n → ℂ := 0
    IsBoundedResolution β ∧
      (∃ x₁ ∈ Ω, ∃ x₂ ∈ Ω, β x₁ ≠ β x₂) ∧
      sInf (β '' Ω) = (1 / 2 : ℝ) ∧
      0 < eLpNorm (fun y ↦ g₁ y - g₂ y) p (volume.restrict Ω) ∧
      eLpNorm (fun y ↦ g₁ y - g₂ y) p (volume.restrict Ω) < ⊤ ∧
      eLpNorm (fun x : Euc n ↦
          reconstructOp γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) 1 β g₁ x -
          reconstructOp γhat (fun ζ ↦ (Φ ‖ζ‖ : ℂ)) 1 β g₂ x)
        p (volume.restrict Ω) ≤
        ENNReal.ofReal
          (1 ^ 3 * 1 * (volume Ω).toReal *
            (2 * Real.pi ^ ((n : ℝ) / 2) /
              (Real.Gamma ((n : ℝ) / 2) * (((n : ℝ) + 3) - (n : ℝ) - 2))) *
            (1 * sInf (β '' Ω)) ^ (-(n : ℝ) - 2)) *
          eLpNorm (fun y ↦ g₁ y - g₂ y) p (volume.restrict Ω) := by
  intro Ω β γhat Φ g₁ g₂
  have hΩ_meas : MeasurableSet Ω := Metric.isOpen_ball.measurableSet
  have hΩ_ne : Ω.Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hΩ_lt : volume Ω < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : Euc n) 1).measure_lt_top
  have hΩ_fin : volume Ω ≠ ⊤ := hΩ_lt.ne
  have hβ_bdd : IsBoundedResolution β :=
    isBoundedResolution_twoValuedBeta _ (by norm_num) zero_lt_one
  have hβ_meas : Measurable β := measurable_twoValuedBeta Metric.isOpen_ball.measurableSet _ _
  have hβ_var : ∃ x₁ ∈ Ω, ∃ x₂ ∈ Ω, β x₁ ≠ β x₂ := by
    refine ⟨0, Metric.mem_ball_self zero_lt_one, firstAxisVec hn (3 / 4), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_firstAxisVec]
      norm_num
    · have hx₁ : (0 : Euc n) ∈ Metric.ball (0 : Euc n) (1 / 2) :=
        Metric.mem_ball_self (by norm_num)
      have hx₂ : firstAxisVec hn (3 / 4) ∉ Metric.ball (0 : Euc n) (1 / 2) := by
        rw [Metric.mem_ball, dist_zero_right, norm_firstAxisVec]
        norm_num
      rw [show β 0 = 1 / 2 from twoValuedBeta_of_mem hx₁,
        show β (firstAxisVec hn (3 / 4)) = 1 from twoValuedBeta_of_notMem hx₂]
      norm_num
  have hinf_eq : sInf (β '' Ω) = (1 / 2 : ℝ) := by
    refine le_antisymm ?_ ?_
    · refine csInf_le (hβ_bdd.bddBelow.mono (Set.image_subset_range _ _)) ?_
      exact ⟨0, Metric.mem_ball_self zero_lt_one,
        twoValuedBeta_of_mem (Metric.mem_ball_self (by norm_num))⟩
    · refine le_csInf (hΩ_ne.image β) ?_
      rintro _ ⟨x, _, rfl⟩
      by_cases hx : x ∈ Metric.ball (0 : Euc n) (1 / 2)
      · rw [show β x = 1 / 2 from twoValuedBeta_of_mem hx]
      · rw [show β x = 1 from twoValuedBeta_of_notMem hx]; norm_num
  have hg₁_int : Integrable g₁ := integrable_gaussKernel.indicator hΩ_meas
  have hg₂_int : Integrable g₂ := integrable_zero _ _ _
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hΩ_lt]⟩
  have hg_memLp : MemLp (fun y ↦ g₁ y - g₂ y) p (volume.restrict Ω) := by
    refine MemLp.of_bound
      ((hg₁_int.aestronglyMeasurable.sub hg₂_int.aestronglyMeasurable).restrict) 1
      (.of_forall fun y ↦ ?_)
    dsimp only [g₁, g₂, Pi.zero_apply]
    rw [sub_zero]
    by_cases hy : y ∈ Ω
    · rw [Set.indicator_of_mem hy]
      exact norm_gaussKernel_le_one y
    · rw [Set.indicator_of_notMem hy, norm_zero]
      exact zero_le_one
  have hg_pos : 0 < eLpNorm (fun y ↦ g₁ y - g₂ y) p (volume.restrict Ω) := by
    rw [pos_iff_ne_zero]
    intro hzero
    have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
    rw [eLpNorm_eq_zero_iff hp0] at hzero
    have hΩ_pos : 0 < volume Ω := Metric.measure_ball_pos volume (0 : Euc n) zero_lt_one
    have : Filter.NeBot (ae (volume.restrict Ω)) :=
      ae_neBot.mpr (by simpa [Measure.restrict_apply_univ] using hΩ_pos.ne')
    have hmem_ae : ∀ᵐ y ∂volume.restrict Ω, y ∈ Ω ∧ (g₁ y - g₂ y) = 0 :=
      (ae_restrict_mem hΩ_meas).and hzero
    obtain ⟨y, hyΩ, hy0⟩ := hmem_ae.exists
    dsimp only [g₁, g₂, Pi.zero_apply] at hy0
    rw [sub_zero, Set.indicator_of_mem hyΩ, gaussKernel_def] at hy0
    exact Complex.exp_ne_zero _ hy0
  have hB_le : 1 * sInf (β '' Ω) ≤ 1 := by rw [one_mul, hinf_eq]; norm_num
  have hγ_meas : Measurable γhat :=
    Complex.measurable_ofReal.comp (measurable_bracket.pow_const (-2 : ℝ))
  have hγ_low : ∀ ξ : Euc n, (1 : ℝ)⁻¹ * (bracket ξ) ^ (-2 : ℝ) ≤ ‖γhat ξ‖ := fun ξ ↦ by
    dsimp only [γhat]
    rw [inv_one, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (bracket_nonneg ξ) _)]
  have hΦ_meas : Measurable Φ :=
    (measurable_const.add measurable_id).pow_const (-((n : ℝ) + 3))
  have hΦ_le : ∀ t ≥ 0, |Φ t| ≤ 1 * (1 + t) ^ (-((n : ℝ) + 3)) := fun t ht ↦ by
    dsimp only [Φ]
    rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul]
  refine ⟨hβ_bdd, hβ_var, hinf_eq, hg_pos, hg_memLp.eLpNorm_lt_top, ?_⟩
  exact eLpNorm_reconstructOp_sub_le_cInf hn hΩ_meas hΩ_ne hΩ_fin
    le_rfl (by norm_num) zero_le_one (by linarith)
    zero_lt_one hβ_bdd hβ_meas hB_le hγ_meas hγ_low hΦ_meas hΦ_le hp
    hg₁_int hg₂_int (fun y hy ↦ Set.indicator_of_notMem hy _) (fun _ _ ↦ rfl)

/-- **Multi-dimensional variational optimality witness**:
For every dimension `n` and constant resolution `β > 0`, with Gaussian `γ = φ = f = gaussKernel`
and `g = γ ⋆ f ∈ L¹(ℝⁿ) ∩ L²(ℝⁿ)`, both `variationalMinimizerLp` and
`variationalUnmollifiedMinimizerLp` are non-zero in `Lp ℂ 2 volume`, uniquely minimize the
mollified and unmollified `L²` variational functionals over all `u ∈ L²(ℝⁿ)`, and `u₀` agrees
almost everywhere with `reconstructOp (𝓕 γ) (𝓕 φ) 1 (fun _ ↦ β) g`. -/
theorem intendedDomain_variational_witness {β : ℝ} (hβ : 0 < β) :
    let γ := gaussKernel (n := n)
    let φ := gaussKernel (n := n)
    let f := gaussKernel (n := n)
    let g := γ ⋆[ContinuousLinearMap.mul ℂ ℂ] f
    let hγ₁ : Integrable γ := integrable_gaussKernel
    let hγ0 : 𝓕 γ 0 ≠ 0 := by rw [fourier_gaussKernel, gaussKernel_zero]; exact one_ne_zero
    let hφ₁ : Integrable φ := integrable_gaussKernel
    let hφ_adm : IsAdmissibleMollifier φ := isAdmissibleMollifier_gaussKernel
    let hg₂ : MemLp g 2 volume := memLp_two_convolution_of_integrable_left hγ₁ memLp_two_gaussKernel
    let u₀ := variationalMinimizerLp hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂
    let u₀_unmoll := variationalUnmollifiedMinimizerLp hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂
    let φβ := dilateMollifier φ β
    0 < ‖u₀‖ ∧
      (∀ (u : Euc n → ℂ), MemLp u 2 volume →
        ((∫ x : Euc n, ‖(γ ⋆[ContinuousLinearMap.mul ℂ ℂ] u₀) x -
            (φβ ⋆[ContinuousLinearMap.mul ℂ ℂ] g) x‖ ^ 2) +
          (∫ x : Euc n, ‖(u₀ : Euc n → ℂ) x -
            (φβ ⋆[ContinuousLinearMap.mul ℂ ℂ] u₀) x‖ ^ 2) ≤
        (∫ x : Euc n, ‖(γ ⋆[ContinuousLinearMap.mul ℂ ℂ] u) x -
            (φβ ⋆[ContinuousLinearMap.mul ℂ ℂ] g) x‖ ^ 2) +
          ∫ x : Euc n, ‖u x - (φβ ⋆[ContinuousLinearMap.mul ℂ ℂ] u) x‖ ^ 2) ∧
        (((∫ x : Euc n, ‖(γ ⋆[ContinuousLinearMap.mul ℂ ℂ] u) x -
            (φβ ⋆[ContinuousLinearMap.mul ℂ ℂ] g) x‖ ^ 2) +
          (∫ x : Euc n, ‖u x - (φβ ⋆[ContinuousLinearMap.mul ℂ ℂ] u) x‖ ^ 2) ≤
        (∫ x : Euc n, ‖(γ ⋆[ContinuousLinearMap.mul ℂ ℂ] u₀) x -
            (φβ ⋆[ContinuousLinearMap.mul ℂ ℂ] g) x‖ ^ 2) +
          ∫ x : Euc n, ‖(u₀ : Euc n → ℂ) x -
            (φβ ⋆[ContinuousLinearMap.mul ℂ ℂ] u₀) x‖ ^ 2) ↔
          u =ᵐ[volume] (u₀ : Euc n → ℂ))) ∧
      (∀ (u : Euc n → ℂ), MemLp u 2 volume →
        ((∫ x : Euc n, ‖(γ ⋆[ContinuousLinearMap.mul ℂ ℂ] u₀_unmoll) x - g x‖ ^ 2) +
          (∫ x : Euc n, ‖(u₀_unmoll : Euc n → ℂ) x -
            (φβ ⋆[ContinuousLinearMap.mul ℂ ℂ] u₀_unmoll) x‖ ^ 2) ≤
        (∫ x : Euc n, ‖(γ ⋆[ContinuousLinearMap.mul ℂ ℂ] u) x - g x‖ ^ 2) +
          ∫ x : Euc n, ‖u x - (φβ ⋆[ContinuousLinearMap.mul ℂ ℂ] u) x‖ ^ 2) ∧
        (((∫ x : Euc n, ‖(γ ⋆[ContinuousLinearMap.mul ℂ ℂ] u) x - g x‖ ^ 2) +
          (∫ x : Euc n, ‖u x - (φβ ⋆[ContinuousLinearMap.mul ℂ ℂ] u) x‖ ^ 2) ≤
        (∫ x : Euc n, ‖(γ ⋆[ContinuousLinearMap.mul ℂ ℂ] u₀_unmoll) x - g x‖ ^ 2) +
          ∫ x : Euc n, ‖(u₀_unmoll : Euc n → ℂ) x -
            (φβ ⋆[ContinuousLinearMap.mul ℂ ℂ] u₀_unmoll) x‖ ^ 2) ↔
          u =ᵐ[volume] (u₀_unmoll : Euc n → ℂ))) ∧
      ((u₀ : Euc n → ℂ) =ᵐ[volume] reconstructOp (𝓕 γ) (𝓕 φ) 1 (fun _ ↦ β) g) := by
  intro γ φ f g hγ₁ hγ0 hφ₁ hφ_adm hg₂ u₀ u₀_unmoll φβ
  have hg₁ : Integrable g :=
    hγ₁.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ) integrable_gaussKernel
  have hg_fourier : ∀ᵐ ξ : Euc n, 𝓕 g ξ = 𝓕 γ ξ * 𝓕 f ξ :=
    ae_of_all _ fun ξ ↦ fourier_convolution_eq hγ₁ integrable_gaussKernel ξ
  have hu₀_pos : 0 < ‖u₀‖ := by
    rw [norm_pos_iff]
    intro hu₀_zero
    have hF_zero : (𝓕 u₀ : Lp ℂ 2 (volume : Measure (Euc n))) = 0 := by
      rw [hu₀_zero]
      exact (Lp.fourierTransformₗᵢ (Euc n) ℂ).map_zero
    have hball_pos : 0 < volume (Metric.ball (0 : Euc n) 1) :=
      Metric.measure_ball_pos volume (0 : Euc n) zero_lt_one
    have huniv_ne : volume (Set.univ : Set (Euc n)) ≠ 0 :=
      (lt_of_lt_of_le hball_pos (measure_mono (Set.subset_univ _))).ne'
    have hvol_ne : (volume : Measure (Euc n)) ≠ 0 := fun h0 ↦ huniv_ne (by simp [h0])
    have : Filter.NeBot (ae (volume : Measure (Euc n))) := ae_neBot.mpr hvol_ne
    have hae : ∀ᵐ ξ : Euc n,
        deconvSymbol (𝓕 γ) (𝓕 φ) 1 (fun _ ↦ β) 0 ξ * 𝓕 g ξ = 0 := by
      filter_upwards [variationalMinimizerLp_fourier_ae hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂,
        hg₁.coeFn_fourier_toLp hg₂, Lp.coeFn_zero ℂ 2 (volume : Measure (Euc n))] with ξ h1 h2 h0
      rw [hF_zero] at h1
      rw [← h2, ← h1, h0, Pi.zero_apply]
    obtain ⟨ξ, hξ⟩ := hae.exists
    have hgauss_ne : ∀ z : Euc n, gaussKernel z ≠ 0 := fun z ↦ by
      rw [gaussKernel_def]
      exact Complex.exp_ne_zero _
    have hγξ_ne : 𝓕 γ ξ ≠ 0 := by
      dsimp only [γ]; rw [fourier_gaussKernel]; exact hgauss_ne ξ
    have hφξ_ne : 𝓕 φ ((1 * β) • ξ) ≠ 0 := by
      dsimp only [φ]; rw [fourier_gaussKernel]; exact hgauss_ne _
    have hgξ_ne : 𝓕 g ξ ≠ 0 := by
      dsimp only [g, γ, f]
      rw [fourier_convolution_eq integrable_gaussKernel integrable_gaussKernel ξ,
        fourier_gaussKernel]
      exact mul_ne_zero (hgauss_ne ξ) (hgauss_ne ξ)
    have hden_pos : 0 < filterDenom (𝓕 γ ξ) (𝓕 φ ((1 * β) • ξ)) := by
      rw [filterDenom_def]
      have : 0 < ‖𝓕 γ ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hγξ_ne)
      nlinarith [sq_nonneg ‖(1 : ℂ) - 𝓕 φ ((1 * β) • ξ)‖]
    have hsym_ne : deconvSymbol (𝓕 γ) (𝓕 φ) 1 (fun _ ↦ β) 0 ξ ≠ 0 := by
      rw [deconvSymbol_def]
      have hconj_ne : (starRingEnd ℂ) (𝓕 γ ξ) ≠ 0 :=
        fun hc ↦ hγξ_ne (by simpa using congrArg (starRingEnd ℂ) hc)
      exact div_ne_zero (mul_ne_zero hconj_ne hφξ_ne)
        (Complex.ofReal_ne_zero.mpr hden_pos.ne')
    exact mul_ne_zero hsym_ne hgξ_ne hξ
  refine ⟨hu₀_pos,
    fun u hu₂ ↦ ⟨variationalFunctional_lp_min hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂ hu₂,
      variationalFunctional_lp_unique hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂ hu₂⟩,
    fun u hu₂ ↦ ⟨variationalUnmollified_lp_min hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂ hu₂,
      variationalUnmollified_lp_unique hβ hγ₁ hγ0 hφ₁ hφ_adm hg₂ hu₂⟩,
    variationalMinimizerLp_ae_eq_reconstructOp hβ hγ₁ memLp_two_gaussKernel hγ0 hφ₁ hφ_adm
      hg₁ hg₂ integrable_gaussKernel memLp_two_gaussKernel hg_fourier⟩

/-- **Intended-domain noisy convergence rate witness (`δ ≠ 0`, scaled noise `E ≤ E₀ * α²`)**:
On `ℝ¹`, with two-sided exponential kernel and mollifier `γ = φ = expAbsKernel`, non-constant
`β = twoValuedBeta (ball 0 1) (1/2) 1`, Gaussian target `f = gaussKernel`, noiseless data
`g = γ ⋆ f`, and nonzero scaled additive noise
`δ = α² • (expAbsKernel ⋆ (expAbsKernel ⋆ expAbsKernel))` (`𝓕 δ 0 = α² ≠ 0`,
`‖𝓕 δ ξ‖ ≤ (8 α²) ⟨ξ⟩⁻⁶` with `σ = -6 < -1 - 2 - 2`), both the `M_φ`-free pointwise `O((α β x)²)`
bound and the finite (`< ⊤`) `Lᵖ(ball 0 1)` rate bound hold simultaneously. -/
theorem intendedDomain_noisy_rate_witness {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (p : ℝ≥0∞) (x : Euc 1) :
    let Ω : Set (Euc 1) := Metric.ball 0 1
    let β := twoValuedBeta Ω (1 / 2) 1
    let g := expAbsKernel ⋆[ContinuousLinearMap.mul ℂ ℂ] gaussKernel (n := 1)
    let δ₀ := expAbsKernel ⋆[ContinuousLinearMap.mul ℂ ℂ]
      (expAbsKernel ⋆[ContinuousLinearMap.mul ℂ ℂ] expAbsKernel)
    let δ : Euc 1 → ℂ := ((α ^ (2 : ℝ) : ℝ) : ℂ) • δ₀
    let K := (4 * Real.pi ^ 2) *
        (1 + (4 * Real.pi ^ 2) ^ 2 * (4 * Real.pi ^ 2) * (1 : ℝ) ^ (2 : ℝ)) *
        (∫ ξ : Euc 1, (bracket ξ) ^ (2 * ((2 : ℝ) + 2)) * ‖𝓕 (gaussKernel (n := 1)) ξ‖) +
      (4 * Real.pi ^ 2) * (1 + (4 * Real.pi ^ 2) * (1 : ℝ) ^ (2 : ℝ)) * 8 * (1 / 2 : ℝ) ^ (-2 : ℝ) *
        (2 * Real.pi ^ (((1 : ℕ) : ℝ) / 2) /
          (Real.Gamma (((1 : ℕ) : ℝ) / 2) * |(2 : ℝ) + 2 + (-6 : ℝ) + ((1 : ℕ) : ℝ)|))
    IsBoundedResolution β ∧
      Integrable δ ∧ MemLp δ 2 volume ∧
      𝓕 δ 0 ≠ 0 ∧
      (∀ ξ : Euc 1, ‖𝓕 δ ξ‖ ≤ (8 * α ^ (2 : ℝ)) * (bracket ξ) ^ (-6 : ℝ)) ∧
      ‖gaussKernel (n := 1) x -
          reconstructOp (𝓕 expAbsKernel) (𝓕 expAbsKernel) α β (g + δ) x‖ ≤
        (α * β x) ^ (2 : ℝ) * K ∧
      eLpNorm (fun y ↦ gaussKernel (n := 1) y -
          reconstructOp (𝓕 expAbsKernel) (𝓕 expAbsKernel) α β (g + δ) y)
        p (volume.restrict Ω) ≤
        ENNReal.ofReal K * eLpNorm (fun y ↦ (α * β y) ^ (2 : ℝ)) p (volume.restrict Ω) ∧
      eLpNorm (fun y ↦ (α * β y) ^ (2 : ℝ)) p (volume.restrict Ω) < ⊤ := by
  intro Ω β g δ₀ δ K
  obtain ⟨hβ, _, _, hg₁, _, _, _, hfin_rhs⟩ := intendedDomain_rate_witness hα_pos hα_le p x
  have hβ_meas : Measurable β := measurable_twoValuedBeta Metric.isOpen_ball.measurableSet _ _
  have hβ_ge : ∀ y : Euc 1, (1 / 2 : ℝ) ≤ β y := fun y ↦ by
    by_cases hy : y ∈ Ω
    · rw [show β y = 1 / 2 from twoValuedBeta_of_mem hy]
    · rw [show β y = 1 from twoValuedBeta_of_notMem hy]; norm_num
  have hβ_le : ∀ y : Euc 1, β y ≤ 1 := fun y ↦ by
    by_cases hy : y ∈ Ω
    · rw [show β y = 1 / 2 from twoValuedBeta_of_mem hy]; norm_num
    · rw [show β y = 1 from twoValuedBeta_of_notMem hy]
  have hδ₂_int : Integrable (expAbsKernel ⋆[ContinuousLinearMap.mul ℂ ℂ] expAbsKernel) :=
    integrable_expAbsKernel.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ)
      integrable_expAbsKernel
  have hδ₀_int : Integrable δ₀ :=
    integrable_expAbsKernel.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ) hδ₂_int
  have hδ₂_lp : MemLp (expAbsKernel ⋆[ContinuousLinearMap.mul ℂ ℂ] expAbsKernel) 2 volume :=
    memLp_two_convolution_of_integrable_left integrable_expAbsKernel memLp_two_expAbsKernel
  have hδ₀_lp : MemLp δ₀ 2 volume :=
    memLp_two_convolution_of_integrable_left integrable_expAbsKernel hδ₂_lp
  have hδ_int : Integrable δ := hδ₀_int.smul _
  have hδ_lp : MemLp δ 2 volume := hδ₀_lp.const_smul _
  have hFδ : ∀ ξ : Euc 1,
      𝓕 δ ξ = ((α ^ (2 : ℝ) : ℝ) : ℂ) *
        (𝓕 expAbsKernel ξ * (𝓕 expAbsKernel ξ * 𝓕 expAbsKernel ξ)) := fun ξ ↦ by
    have hsmul : 𝓕 δ ξ = ((α ^ (2 : ℝ) : ℝ) : ℂ) * 𝓕 δ₀ ξ := by
      dsimp only [δ]
      rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun v ↦ ?_)
      dsimp only
      rw [Pi.smul_apply, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hsmul]
    dsimp only [δ₀]
    rw [fourier_convolution_eq integrable_expAbsKernel hδ₂_int ξ,
      fourier_convolution_eq integrable_expAbsKernel integrable_expAbsKernel ξ]
  have hδ_ne : 𝓕 δ 0 ≠ 0 := by
    have hF0 : 𝓕 expAbsKernel 0 = 1 := by
      rw [fourier_expAbsKernel]
      have h0 : (0 : Euc 1) 0 = 0 := rfl
      rw [h0]
      norm_num
    rw [hFδ 0, hF0, mul_one, mul_one, mul_one]
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hα_pos (2 : ℝ)).ne'
  have hδ_bound : ∀ ξ : Euc 1, ‖𝓕 δ ξ‖ ≤ (8 * α ^ (2 : ℝ)) * (bracket ξ) ^ (-6 : ℝ) := fun ξ ↦ by
    rw [hFδ ξ, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hα_pos.le _)]
    have h1 := norm_fourier_expAbsKernel_le_two_mul_bracket_rpow ξ
    have hbr_nn : 0 ≤ 2 * (bracket ξ) ^ (-2 : ℝ) :=
      mul_nonneg zero_le_two (Real.rpow_nonneg (bracket_nonneg ξ) _)
    have h2 : ‖𝓕 expAbsKernel ξ‖ * ‖𝓕 expAbsKernel ξ‖ ≤
        (2 * (bracket ξ) ^ (-2 : ℝ)) * (2 * (bracket ξ) ^ (-2 : ℝ)) :=
      mul_le_mul h1 h1 (norm_nonneg _) hbr_nn
    have h3 : ‖𝓕 expAbsKernel ξ‖ * (‖𝓕 expAbsKernel ξ‖ * ‖𝓕 expAbsKernel ξ‖) ≤
        (2 * (bracket ξ) ^ (-2 : ℝ)) *
          ((2 * (bracket ξ) ^ (-2 : ℝ)) * (2 * (bracket ξ) ^ (-2 : ℝ))) :=
      mul_le_mul h1 h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hbr_nn
    have hmul := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hα_pos.le (2 : ℝ))
    refine hmul.trans_eq ?_
    have hbr : (bracket ξ) ^ (-2 : ℝ) * ((bracket ξ) ^ (-2 : ℝ) * (bracket ξ) ^ (-2 : ℝ)) =
        (bracket ξ) ^ (-6 : ℝ) := by
      rw [← Real.rpow_add (bracket_pos ξ), ← Real.rpow_add (bracket_pos ξ)]
      norm_num
    calc
      α ^ (2 : ℝ) * ((2 * (bracket ξ) ^ (-2 : ℝ)) *
            ((2 * (bracket ξ) ^ (-2 : ℝ)) * (2 * (bracket ξ) ^ (-2 : ℝ))))
          = (8 * α ^ (2 : ℝ)) *
              ((bracket ξ) ^ (-2 : ℝ) * ((bracket ξ) ^ (-2 : ℝ) * (bracket ξ) ^ (-2 : ℝ))) := by
            ring
      _ = (8 * α ^ (2 : ℝ)) * (bracket ξ) ^ (-6 : ℝ) := by rw [hbr]
  have ha : 1 ≤ (4 * Real.pi ^ 2) := by nlinarith [Real.two_le_pi]
  have hg_fourier : ∀ᵐ ξ : Euc 1, 𝓕 g ξ = 𝓕 expAbsKernel ξ * 𝓕 (gaussKernel (n := 1)) ξ :=
    ae_of_all _ fun ξ ↦ fourier_convolution_eq integrable_expAbsKernel integrable_gaussKernel ξ
  refine ⟨hβ, hδ_int, hδ_lp, hδ_ne, hδ_bound, ?_, ?_, hfin_rhs⟩
  · exact norm_sub_reconstructOp_noisy_scaled_le Nat.zero_lt_one ha (by norm_num) (by positivity)
      (by norm_num) hα_pos hα_le (by norm_num) (hβ_ge x) (hβ_le x)
      (by positivity) le_rfl (by norm_num)
      integrable_expAbsKernel.continuous_fourier.aestronglyMeasurable
      fourier_expAbsKernel_lower_bound
      integrable_expAbsKernel.continuous_fourier.measurable
      norm_one_sub_fourier_expAbsKernel_le integrable_gaussKernel
      (memFourierWeightSpace_gaussKernel (2 * ((2 : ℝ) + 2)) (by norm_num))
      continuous_gaussKernel.continuousAt hg₁ hδ_int hg_fourier hδ_bound
  · exact eLpNorm_sub_reconstructOp_noisy_scaled_le Nat.zero_lt_one ha (by norm_num)
      (by positivity) (by norm_num) hα_pos hα_le (by norm_num) hβ_meas hβ_ge hβ_le
      (by positivity) le_rfl (by norm_num)
      integrable_expAbsKernel.continuous_fourier.measurable
      fourier_expAbsKernel_lower_bound
      integrable_expAbsKernel.continuous_fourier.measurable
      norm_one_sub_fourier_expAbsKernel_le integrable_gaussKernel
      (memFourierWeightSpace_gaussKernel (2 * ((2 : ℝ) + 2)) (by norm_num))
      continuous_gaussKernel hg₁ hδ_int hg_fourier hδ_bound p (volume.restrict Ω)

end GaussianAndExponentialWitnesses

end Papers.arxiv_2512_23342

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

public import Papers.arxiv_2511_10639.SignalModel

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Linearly Constrained and Minimum-Variance Distortionless Beamforming

Formalizes Section 4 of Curtarelli, Paul, and Spengler, *"Direction-of-Arrival and Noise
Covariance Matrix joint estimation for beamforming"* (`arXiv:2511.10639v1`), including the
signal-level filtering identities and the variational optimality and uniqueness theorems for the
LCMV, MVDR, and LCMP beamformers, proved under standard Lean axioms:

1. **Signal-level linear spatial filtering and quadratic output power**:
   `applyFilter`, signal-plus-noise decomposition on `modeledObservedVec`, distortionless desired
   signal preservation (`star h ⬝ᵥ d = 1`), exact direct-path interference cancellation under null
   steering (`star h ⬝ᵥ b = 0`), quadratic power forms `beamPower` and `beamPowerReal`, and the
   window-averaged bridge `finiteMean_normSq_applyFilter_eq_beamPowerReal`.
2. **General linearly constrained quadratic minimization**:
   `lcmvGeneral`, Gram-matrix positive definiteness (`posDef_gram_inv`), constraint feasibility
   (`lcmvGeneral_feasible`), orthogonal residual Pythagorean decomposition
   (`beamPowerReal_eq_lcmvGeneral_add`), closed-form minimum power (`beamPower_lcmvGeneral_eq`),
   and global optimality and uniqueness (`beamPowerReal_lcmvGeneral_le`,
   `eq_lcmvGeneral_of_isMinOn`).
3. **LCMV, MVDR, and LCMP beamformers**:
   `constraintPair`, `lcmvBeamformer`, `mvdrBeamformer` (with inverse noise covariance matrix),
   and `lcmpBeamformer`, together with distortionless and null-steering guarantees, direct
   optimality and uniqueness characterizations, variance ordering between MVDR and LCMV, and exact
   equivalence of LCMP and LCMV on ideal uncorrelated signal-plus-noise covariance matrices
   (`lcmpBeamformer_eq_lcmvBeamformer_of_ideal` and
   `lcmpBeamformer_modeledCM_eq_lcmvBeamformer_modeledNCM`).
4. **MVDR equation erratum witness**:
   `printedMvdrBeamformer` and `printedMvdrBeamformer_suboptimal_witness`, exhibiting a `2`-sensor
   linear array with genuine acoustic steering vectors `d` and `b` and `R_η = b bᴴ + I ≻ 0` on
   which the printed formula without matrix inversion attains noise power `7 / 4` whereas
   `mvdrBeamformer` achieves the minimum `3 / 4 < 7 / 4`.

## Main declarations

- `Papers.arxiv_2511_10639.applyFilter`,
  `Papers.arxiv_2511_10639.applyFilter_modeledObservedVec`,
  `Papers.arxiv_2511_10639.applyFilter_modeledObservedVec_of_distortionless`,
  `Papers.arxiv_2511_10639.applyFilter_modeledObservedVec_of_distortionless_and_null`,
  `Papers.arxiv_2511_10639.beamPower`, `Papers.arxiv_2511_10639.beamPowerReal`,
  `Papers.arxiv_2511_10639.finiteMean_normSq_applyFilter_eq_beamPowerReal`.
- `Papers.arxiv_2511_10639.lcmvGeneral`,
  `Papers.arxiv_2511_10639.lcmvGeneral_feasible`,
  `Papers.arxiv_2511_10639.beamPowerReal_lcmvGeneral_le`,
  `Papers.arxiv_2511_10639.eq_lcmvGeneral_of_isMinOn`.
- `Papers.arxiv_2511_10639.constraintPair`,
  `Papers.arxiv_2511_10639.lcmvBeamformer`,
  `Papers.arxiv_2511_10639.beamPowerReal_lcmvBeamformer_le`,
  `Papers.arxiv_2511_10639.eq_lcmvBeamformer_of_isMinOn`,
  `Papers.arxiv_2511_10639.mvdrBeamformer`,
  `Papers.arxiv_2511_10639.beamPowerReal_mvdrBeamformer_le`,
  `Papers.arxiv_2511_10639.eq_mvdrBeamformer_of_isMinOn`,
  `Papers.arxiv_2511_10639.beamPowerReal_mvdrBeamformer_le_lcmvBeamformer`,
  `Papers.arxiv_2511_10639.lcmpBeamformer`,
  `Papers.arxiv_2511_10639.lcmpBeamformer_eq_lcmvBeamformer_of_ideal`,
  `Papers.arxiv_2511_10639.lcmpBeamformer_modeledCM_eq_lcmvBeamformer_modeledNCM`.
- `Papers.arxiv_2511_10639.printedMvdrBeamformer`,
  `Papers.arxiv_2511_10639.printedMvdrBeamformer_suboptimal_witness`.

## Source correspondence

- `parts/4.Filtering.tex` (`arXiv:2511.10639v1`): linear spatial filter `x̃ = hᴴ y = hᴴ d x₁ + hᴴ η`
  (lines 5–10), distortionless constraint `hᴴ d = 1` (line 12), LCMV beamformer
  (`\label{eq:sec4:beamformer_lcmv}`, lines 18–21), MVDR beamformer
  (`\label{eq:sec4:beamformer_mvdr}`, lines 23–27), framework flowchart
  (`\label{fig:sec4:proposed_flowchart}`, line 33), and LCMP beamformer and ideal LCMV equivalence
  (`\label{eq:sec4:beamformer_lcmp}`, lines 37–43).

## Formalization Notes

- Equation `\label{eq:sec4:beamformer_mvdr}` (`parts/4.Filtering.tex`, line 25) prints
  `h_MVDR = (R_{η̃} d) / (dᴴ R_{η̃} d)`, omitting the matrix inverse `(·)⁻¹` on `R_{η̃}`. While
  `printedMvdrBeamformer` satisfies `hᴴ d = 1`, `printedMvdrBeamformer_suboptimal_witness` proves
  on a `2`-sensor linear array that it fails to minimize `beamPowerReal R_eta`; the unique minimum
  variance distortionless filter is `mvdrBeamformer` (`beamPowerReal_mvdrBeamformer_le`,
  `eq_mvdrBeamformer_of_isMinOn`). See `README.md#formalization-notes`.
-/

public section

open Complex Matrix
open scoped BigOperators ComplexOrder

namespace Papers.arxiv_2511_10639

/-! ### 1. Signal-level spatial filtering and Hermitian quadratic output power -/

/-- Linear spatial filter output `hᴴ y` estimating the reference-sensor signal from sensor-array
observations `y`. -/
def applyFilter {M : ℕ} (h y : Fin M → ℂ) : ℂ :=
  star h ⬝ᵥ y

theorem applyFilter_def {M : ℕ} (h y : Fin M → ℂ) :
    applyFilter h y = star h ⬝ᵥ y := by
  rfl

/-- Signal-level decomposition of `applyFilter` on `modeledObservedVec`:
`hᴴ ỹ = (hᴴ d) x₁ + hᴴ η̃`. -/
theorem applyFilter_modeledObservedVec {M : ℕ} (h d b γ v : Fin M → ℂ) (x₁ p₁ : ℂ) :
    applyFilter h (modeledObservedVec d b γ v x₁ p₁) =
      (star h ⬝ᵥ d) * x₁ + applyFilter h (modeledGlobalNoise b γ v p₁) := by
  rw [applyFilter_def, applyFilter_def, modeledObservedVec_def, dotProduct_add, dotProduct_smul,
    smul_eq_mul, mul_comm x₁]

/-- Under the distortionless constraint `hᴴ d = 1`, `applyFilter` preserves the desired direct-path
signal `x₁` up to additive filtered global noise `hᴴ η̃`. -/
theorem applyFilter_modeledObservedVec_of_distortionless {M : ℕ} {h d : Fin M → ℂ}
    (hd : star h ⬝ᵥ d = 1) (b γ v : Fin M → ℂ) (x₁ p₁ : ℂ) :
    applyFilter h (modeledObservedVec d b γ v x₁ p₁) =
      x₁ + applyFilter h (modeledGlobalNoise b γ v p₁) := by
  rw [applyFilter_modeledObservedVec, hd, one_mul]

/-- Under both the distortionless constraint `hᴴ d = 1` and the interference null `hᴴ b = 0`,
`applyFilter` cancels the direct-path interferer `p₁ • b` completely, leaving `x₁ + hᴴ (γ + v)`. -/
theorem applyFilter_modeledObservedVec_of_distortionless_and_null {M : ℕ} {h d b : Fin M → ℂ}
    (hd : star h ⬝ᵥ d = 1) (hb : star h ⬝ᵥ b = 0) (γ v : Fin M → ℂ) (x₁ p₁ : ℂ) :
    applyFilter h (modeledObservedVec d b γ v x₁ p₁) = x₁ + star h ⬝ᵥ (γ + v) := by
  rw [applyFilter_modeledObservedVec_of_distortionless hd, applyFilter_def, modeledGlobalNoise_def,
    add_assoc, dotProduct_add, dotProduct_smul, hb, smul_zero, zero_add]

/-- Complex quadratic form `hᴴ R h` measuring filtered signal or noise power. -/
def beamPower {M : ℕ} (R : Matrix (Fin M) (Fin M) ℂ) (h : Fin M → ℂ) : ℂ :=
  star h ⬝ᵥ (R *ᵥ h)

theorem beamPower_def {M : ℕ} (R : Matrix (Fin M) (Fin M) ℂ) (h : Fin M → ℂ) :
    beamPower R h = star h ⬝ᵥ (R *ᵥ h) := by
  rfl

/-- Real part `Re (hᴴ R h)` of the quadratic output power. -/
def beamPowerReal {M : ℕ} (R : Matrix (Fin M) (Fin M) ℂ) (h : Fin M → ℂ) : ℝ :=
  (beamPower R h).re

theorem beamPowerReal_def {M : ℕ} (R : Matrix (Fin M) (Fin M) ℂ) (h : Fin M → ℂ) :
    beamPowerReal R h = (beamPower R h).re := by
  rfl

/-- Window-averaged output power of `applyFilter h` across `L` frames equals the quadratic form
`beamPowerReal (TauCeti.sampleSecondMoment z) h`. -/
theorem finiteMean_normSq_applyFilter_eq_beamPowerReal {M L : ℕ} (h : Fin M → ℂ)
    (z : Fin L → Fin M → ℂ) :
    TauCeti.finiteMean ℝ (fun l ↦ Complex.normSq (applyFilter h (z l))) =
      beamPowerReal (TauCeti.sampleSecondMoment z) h := by
  have hframe : ∀ l : Fin L,
      Complex.normSq (applyFilter h (z l)) = (beamPower (outerSelf (z l)) h).re := by
    intro l
    have hsq : ((Complex.normSq (applyFilter h (z l)) : ℝ) : ℂ) =
        beamPower (outerSelf (z l)) h := by
      rw [← Complex.mul_conj, ← Complex.star_def, applyFilter_def, beamPower_def]
      have hstar : star (star h ⬝ᵥ z l) = ∑ j : Fin M, star (z l j) * h j := by
        simp [dotProduct, mul_comm]
      rw [hstar]
      simp only [dotProduct, mulVec, outerSelf_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    exact congrArg Complex.re hsq
  have hsum : star h ⬝ᵥ ((∑ l : Fin L, Matrix.vecMulVec (z l) (star (z l))) *ᵥ h) =
      ∑ l : Fin L, beamPower (outerSelf (z l)) h := by
    simp only [beamPower_def, dotProduct, mulVec, Matrix.sum_apply, Matrix.vecMulVec_apply,
      outerSelf_apply, Finset.sum_mul, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul, beamPowerReal_def,
    beamPower_def, TauCeti.sampleSecondMoment_def, TauCeti.finiteMean_eq_inv_smul_sum,
    Fintype.card_fin, smul_mulVec, dotProduct_smul, smul_eq_mul, hsum, Complex.mul_re,
    Complex.inv_re, Complex.natCast_re, Complex.normSq_natCast, Complex.inv_im, Complex.natCast_im,
    neg_zero, zero_div, zero_mul, sub_zero, Complex.re_sum]
  have hinv : (L : ℝ) / ((L : ℝ) * (L : ℝ)) = (L : ℝ)⁻¹ := by
    by_cases hL : (L : ℝ) = 0
    · simp [hL]
    · field_simp
  rw [hinv]
  simp_rw [hframe]

/-- For a Hermitian matrix `R`, `beamPower R h` is real-valued. -/
theorem coe_beamPowerReal_eq_beamPower {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ}
    (hR : R.IsHermitian) (h : Fin M → ℂ) :
    ((beamPowerReal R h : ℝ) : ℂ) = beamPower R h := by
  have hstar : star (beamPower R h) = beamPower R h := by
    simpa [beamPower_def] using hR.star_dotProduct_mulVec_comm h h
  exact Complex.conj_eq_iff_re.mp hstar

/-- For a positive-semidefinite matrix `R`, `0 ≤ beamPowerReal R h`. -/
theorem beamPowerReal_nonneg_of_posSemidef {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ}
    (hR : R.PosSemidef) (h : Fin M → ℂ) : 0 ≤ beamPowerReal R h := by
  rw [beamPowerReal_def, beamPower_def]
  exact hR.re_dotProduct_nonneg h

/-- For a positive-definite matrix `R` and nonzero `h`, `0 < beamPowerReal R h`. -/
theorem beamPowerReal_pos_of_posDef {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ}
    (hR : R.PosDef) {h : Fin M → ℂ} (hh : h ≠ 0) : 0 < beamPowerReal R h := by
  rw [beamPowerReal_def, beamPower_def]
  exact hR.re_dotProduct_pos hh

/-- Quadratic expansion of `beamPower` for a Hermitian matrix `R`. -/
theorem beamPower_add {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.IsHermitian)
    (h₁ h₂ : Fin M → ℂ) :
    beamPower R (h₁ + h₂) =
      beamPower R h₁ + (star h₂ ⬝ᵥ (R *ᵥ h₁)) + star (star h₂ ⬝ᵥ (R *ᵥ h₁)) + beamPower R h₂ := by
  simp only [beamPower_def, star_add, mulVec_add, add_dotProduct, dotProduct_add]
  have hcomm : star h₁ ⬝ᵥ (R *ᵥ h₂) = star (star h₂ ⬝ᵥ (R *ᵥ h₁)) :=
    (hR.star_dotProduct_mulVec_comm h₂ h₁).symm
  rw [hcomm]
  ring

/-! ### 2. General LCMV optimal quadratic filter -/

/-- General linearly constrained minimum-variance/power beamformer
`R⁻¹ C (Cᴴ R⁻¹ C)⁻¹ f`. -/
noncomputable def lcmvGeneral {M P : ℕ} (R : Matrix (Fin M) (Fin M) ℂ)
    (C : Matrix (Fin M) (Fin P) ℂ) (f : Fin P → ℂ) : Fin M → ℂ :=
  R⁻¹ *ᵥ (C *ᵥ ((Cᴴ * R⁻¹ * C)⁻¹ *ᵥ f))

theorem lcmvGeneral_def {M P : ℕ} (R : Matrix (Fin M) (Fin M) ℂ)
    (C : Matrix (Fin M) (Fin P) ℂ) (f : Fin P → ℂ) :
    lcmvGeneral R C f = R⁻¹ *ᵥ (C *ᵥ ((Cᴴ * R⁻¹ * C)⁻¹ *ᵥ f)) := by
  rfl

/-- Gram matrix `Cᴴ R⁻¹ C` is positive definite when `R.PosDef` and `C.mulVec` is injective. -/
theorem posDef_gram_inv {M P : ℕ} {R : Matrix (Fin M) (Fin M) ℂ} {C : Matrix (Fin M) (Fin P) ℂ}
    (hR : R.PosDef) (hC : Function.Injective C.mulVec) : (Cᴴ * R⁻¹ * C).PosDef := by
  exact hR.inv.conjTranspose_mul_mul_same hC

/-- `lcmvGeneral R C f` satisfies the linear constraint `Cᴴ h = f`. -/
theorem lcmvGeneral_feasible {M P : ℕ} {R : Matrix (Fin M) (Fin M) ℂ}
    {C : Matrix (Fin M) (Fin P) ℂ} (hR : R.PosDef) (hC : Function.Injective C.mulVec)
    (f : Fin P → ℂ) :
    Cᴴ *ᵥ lcmvGeneral R C f = f := by
  let _ := (posDef_gram_inv hR hC).isUnit.invertible
  rw [lcmvGeneral_def, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mul_inv_of_invertible,
    one_mulVec]

/-- Orthogonality of every feasible perturbation `h - h₀` to `R *ᵥ h₀`. -/
theorem dotProduct_mulVec_lcmvGeneral_of_feasible {M P : ℕ} {R : Matrix (Fin M) (Fin M) ℂ}
    {C : Matrix (Fin M) (Fin P) ℂ} (hR : R.PosDef) (hC : Function.Injective C.mulVec)
    {f : Fin P → ℂ} {h : Fin M → ℂ} (hh : Cᴴ *ᵥ h = f) :
    star (h - lcmvGeneral R C f) ⬝ᵥ (R *ᵥ lcmvGeneral R C f) = 0 := by
  let _ := hR.isUnit.invertible
  have hfeas : Cᴴ *ᵥ (h - lcmvGeneral R C f) = 0 := by
    rw [mulVec_sub, hh, lcmvGeneral_feasible hR hC f, sub_self]
  have hRh₀ : R *ᵥ lcmvGeneral R C f = C *ᵥ ((Cᴴ * R⁻¹ * C)⁻¹ *ᵥ f) := by
    rw [lcmvGeneral_def, mulVec_mulVec, mul_inv_of_invertible, one_mulVec]
  have hconj : star (h - lcmvGeneral R C f) ᵥ* C = star (Cᴴ *ᵥ (h - lcmvGeneral R C f)) := by
    rw [star_mulVec, conjTranspose_conjTranspose]
  rw [hRh₀, dotProduct_mulVec, hconj, hfeas, star_zero, zero_dotProduct]

/-- Orthogonal decomposition of output power for any feasible filter `h`. -/
theorem beamPowerReal_eq_lcmvGeneral_add {M P : ℕ} {R : Matrix (Fin M) (Fin M) ℂ}
    {C : Matrix (Fin M) (Fin P) ℂ} (hR : R.PosDef) (hC : Function.Injective C.mulVec)
    {f : Fin P → ℂ} {h : Fin M → ℂ} (hh : Cᴴ *ᵥ h = f) :
    beamPowerReal R h =
      beamPowerReal R (lcmvGeneral R C f) + beamPowerReal R (h - lcmvGeneral R C f) := by
  have hsplit : h = lcmvGeneral R C f + (h - lcmvGeneral R C f) :=
    (add_sub_cancel (lcmvGeneral R C f) h).symm
  have hpow : beamPower R h =
      beamPower R (lcmvGeneral R C f) + beamPower R (h - lcmvGeneral R C f) := by
    conv_lhs => rw [hsplit]
    rw [beamPower_add hR.isHermitian, dotProduct_mulVec_lcmvGeneral_of_feasible hR hC hh,
      star_zero, add_zero, add_zero]
  rw [beamPowerReal_def, hpow, Complex.add_re, beamPowerReal_def, beamPowerReal_def]

/-- Exact closed-form minimum quadratic power of `lcmvGeneral R C f`. -/
theorem beamPower_lcmvGeneral_eq {M P : ℕ} {R : Matrix (Fin M) (Fin M) ℂ}
    {C : Matrix (Fin M) (Fin P) ℂ} (hR : R.PosDef) (hC : Function.Injective C.mulVec)
    (f : Fin P → ℂ) :
    beamPower R (lcmvGeneral R C f) = star f ⬝ᵥ ((Cᴴ * R⁻¹ * C)⁻¹ *ᵥ f) := by
  let _ := hR.isUnit.invertible
  have hRh₀ : R *ᵥ lcmvGeneral R C f = C *ᵥ ((Cᴴ * R⁻¹ * C)⁻¹ *ᵥ f) := by
    rw [lcmvGeneral_def, mulVec_mulVec, mul_inv_of_invertible, one_mulVec]
  have hconj : star (lcmvGeneral R C f) ᵥ* C = star (Cᴴ *ᵥ lcmvGeneral R C f) := by
    rw [star_mulVec, conjTranspose_conjTranspose]
  rw [beamPower_def, hRh₀, dotProduct_mulVec, hconj, lcmvGeneral_feasible hR hC f]

/-- Global optimality of `lcmvGeneral R C f` over all filters satisfying `Cᴴ h = f`. -/
theorem beamPowerReal_lcmvGeneral_le {M P : ℕ} {R : Matrix (Fin M) (Fin M) ℂ}
    {C : Matrix (Fin M) (Fin P) ℂ} (hR : R.PosDef) (hC : Function.Injective C.mulVec)
    {f : Fin P → ℂ} {h : Fin M → ℂ} (hh : Cᴴ *ᵥ h = f) :
    beamPowerReal R (lcmvGeneral R C f) ≤ beamPowerReal R h := by
  rw [beamPowerReal_eq_lcmvGeneral_add hR hC hh]
  exact le_add_of_nonneg_right (beamPowerReal_nonneg_of_posSemidef hR.posSemidef _)

/-- Uniqueness of the optimal constrained filter `lcmvGeneral R C f`. -/
theorem eq_lcmvGeneral_of_beamPowerReal_eq {M P : ℕ} {R : Matrix (Fin M) (Fin M) ℂ}
    {C : Matrix (Fin M) (Fin P) ℂ} (hR : R.PosDef) (hC : Function.Injective C.mulVec)
    {f : Fin P → ℂ} {h : Fin M → ℂ} (hh : Cᴴ *ᵥ h = f)
    (heq : beamPowerReal R h = beamPowerReal R (lcmvGeneral R C f)) :
    h = lcmvGeneral R C f := by
  rw [beamPowerReal_eq_lcmvGeneral_add hR hC hh] at heq
  have hdiff0 : beamPowerReal R (h - lcmvGeneral R C f) = 0 := by linarith
  by_contra hne
  have hpos := beamPowerReal_pos_of_posDef hR (sub_ne_zero.mpr hne)
  linarith

/-- Characterization of minimizers of `beamPowerReal R` on `{h | Cᴴ *ᵥ h = f}`. -/
theorem eq_lcmvGeneral_of_isMinOn {M P : ℕ} {R : Matrix (Fin M) (Fin M) ℂ}
    {C : Matrix (Fin M) (Fin P) ℂ} (hR : R.PosDef) (hC : Function.Injective C.mulVec)
    {f : Fin P → ℂ} {h : Fin M → ℂ} (hh : Cᴴ *ᵥ h = f)
    (hmin : ∀ w : Fin M → ℂ, Cᴴ *ᵥ w = f → beamPowerReal R h ≤ beamPowerReal R w) :
    h = lcmvGeneral R C f := by
  have hle₁ : beamPowerReal R h ≤ beamPowerReal R (lcmvGeneral R C f) :=
    hmin (lcmvGeneral R C f) (lcmvGeneral_feasible hR hC f)
  have hle₂ : beamPowerReal R (lcmvGeneral R C f) ≤ beamPowerReal R h :=
    beamPowerReal_lcmvGeneral_le hR hC hh
  exact eq_lcmvGeneral_of_beamPowerReal_eq hR hC hh (le_antisymm hle₁ hle₂)

/-! ### 3. LCMV, MVDR, and LCMP beamformers -/

/-- Two-column constraint matrix `C = [d, b]` for distortionless and null-steering filters. -/
def constraintPair {M : ℕ} (d b : Fin M → ℂ) : Matrix (Fin M) (Fin 2) ℂ :=
  Matrix.of fun m j ↦ if j = 0 then d m else b m

theorem constraintPair_def {M : ℕ} (d b : Fin M → ℂ) :
    constraintPair d b = Matrix.of fun m j ↦ if j = 0 then d m else b m := by
  rfl

@[simp]
theorem constraintPair_apply_zero {M : ℕ} (d b : Fin M → ℂ) (m : Fin M) :
    constraintPair d b m 0 = d m := by
  rfl

@[simp]
theorem constraintPair_apply_one {M : ℕ} (d b : Fin M → ℂ) (m : Fin M) :
    constraintPair d b m 1 = b m := by
  rfl

/-- Applying `(constraintPair d b)ᴴ` to a filter `h` yields `![dᴴ h, bᴴ h]`, matching the pair
of constraints `hᴴ d = 1` and `hᴴ b = 0`. -/
theorem conjTranspose_constraintPair_mulVec_eq_iff {M : ℕ} (d b h : Fin M → ℂ) :
    (constraintPair d b)ᴴ *ᵥ h = ![1, 0] ↔ star h ⬝ᵥ d = 1 ∧ star h ⬝ᵥ b = 0 := by
  have hstar_comm : ∀ u v : Fin M → ℂ, star u ⬝ᵥ v = star (star v ⬝ᵥ u) := fun u v ↦ by
    calc star u ⬝ᵥ v
        = ∑ i, star (u i) * v i := rfl
      _ = ∑ i, star (star (v i) * u i) := by simp [mul_comm]
      _ = star (star v ⬝ᵥ u) := by simp [dotProduct]
  have h0_eq : ((constraintPair d b)ᴴ *ᵥ h) 0 = star d ⬝ᵥ h := by
    simp [constraintPair_def, mulVec, dotProduct]
  have h1_eq : ((constraintPair d b)ᴴ *ᵥ h) 1 = star b ⬝ᵥ h := by
    simp [constraintPair_def, mulVec, dotProduct]
  constructor
  · intro heq
    have h0 := h0_eq.symm.trans (congrFun heq 0)
    have h1 := h1_eq.symm.trans (congrFun heq 1)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    refine ⟨?_, ?_⟩
    · rw [hstar_comm h d, h0, star_one]
    · rw [hstar_comm h b, h1, star_zero]
  · rintro ⟨hd, hb⟩
    ext j
    fin_cases j
    · dsimp
      rw [h0_eq, hstar_comm d h, hd, star_one]
    · dsimp
      rw [h1_eq, hstar_comm b h, hb, star_zero]

/-- `constraintPair d b` has injective `mulVec` iff `d` and `b` are linearly independent over
`ℂ`. -/
theorem injective_mulVec_constraintPair_iff {M : ℕ} (d b : Fin M → ℂ) :
    Function.Injective (constraintPair d b).mulVec ↔
      ∀ c₀ c₁ : ℂ, c₀ • d + c₁ • b = 0 → c₀ = 0 ∧ c₁ = 0 := by
  have hcol : ∀ x : Fin 2 → ℂ, (constraintPair d b) *ᵥ x = x 0 • d + x 1 • b := fun x ↦ by
    ext m
    simp [constraintPair_def, mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  constructor
  · intro hinj c₀ c₁ hsum
    have hmul : (constraintPair d b) *ᵥ ![c₀, c₁] = (constraintPair d b) *ᵥ 0 := by
      rw [hcol ![c₀, c₁], mulVec_zero]
      simpa using hsum
    have hvec := hinj hmul
    exact ⟨congrFun hvec 0, congrFun hvec 1⟩
  · intro hli u v huv
    have hsub : (constraintPair d b) *ᵥ (u - v) = 0 := by
      rw [mulVec_sub, huv, sub_self]
    rw [hcol] at hsub
    obtain ⟨h0, h1⟩ := hli (u 0 - v 0) (u 1 - v 1) hsub
    ext j
    fin_cases j
    · exact sub_eq_zero.mp h0
    · exact sub_eq_zero.mp h1

/-- LCMV beamformer constructed from a noise covariance matrix `R_eta`:
`h_LCMV = R_eta⁻¹ C (Cᴴ R_eta⁻¹ C)⁻¹ [1, 0]ᵀ`. -/
noncomputable def lcmvBeamformer {M : ℕ} (R_eta : Matrix (Fin M) (Fin M) ℂ)
    (d b : Fin M → ℂ) : Fin M → ℂ :=
  lcmvGeneral R_eta (constraintPair d b) ![1, 0]

theorem lcmvBeamformer_def {M : ℕ} (R_eta : Matrix (Fin M) (Fin M) ℂ) (d b : Fin M → ℂ) :
    lcmvBeamformer R_eta d b = lcmvGeneral R_eta (constraintPair d b) ![1, 0] := by
  rfl

/-- `lcmvBeamformer` satisfies the distortionless constraint `hᴴ d = 1`. -/
theorem lcmvBeamformer_distortionless {M : ℕ} {R_eta : Matrix (Fin M) (Fin M) ℂ}
    {d b : Fin M → ℂ} (hR : R_eta.PosDef) (hC : Function.Injective (constraintPair d b).mulVec) :
    star (lcmvBeamformer R_eta d b) ⬝ᵥ d = 1 := by
  rw [lcmvBeamformer_def]
  exact ((conjTranspose_constraintPair_mulVec_eq_iff d b _).mp
    (lcmvGeneral_feasible hR hC ![1, 0])).1

/-- `lcmvBeamformer` places an exact null in the interferer direction `hᴴ b = 0`. -/
theorem lcmvBeamformer_null {M : ℕ} {R_eta : Matrix (Fin M) (Fin M) ℂ}
    {d b : Fin M → ℂ} (hR : R_eta.PosDef) (hC : Function.Injective (constraintPair d b).mulVec) :
    star (lcmvBeamformer R_eta d b) ⬝ᵥ b = 0 := by
  rw [lcmvBeamformer_def]
  exact ((conjTranspose_constraintPair_mulVec_eq_iff d b _).mp
    (lcmvGeneral_feasible hR hC ![1, 0])).2

/-- Global optimality of `lcmvBeamformer` over all distortionless null-steering filters
`star h ⬝ᵥ d = 1 ∧ star h ⬝ᵥ b = 0`. -/
theorem beamPowerReal_lcmvBeamformer_le {M : ℕ} {R_eta : Matrix (Fin M) (Fin M) ℂ}
    {d b h : Fin M → ℂ} (hR : R_eta.PosDef)
    (hC : Function.Injective (constraintPair d b).mulVec)
    (hh : star h ⬝ᵥ d = 1 ∧ star h ⬝ᵥ b = 0) :
    beamPowerReal R_eta (lcmvBeamformer R_eta d b) ≤ beamPowerReal R_eta h := by
  rw [lcmvBeamformer_def]
  exact beamPowerReal_lcmvGeneral_le hR hC
    ((conjTranspose_constraintPair_mulVec_eq_iff d b h).mpr hh)

/-- Uniqueness of `lcmvBeamformer` as the global minimizer of `beamPowerReal R_eta` over
`{h | star h ⬝ᵥ d = 1 ∧ star h ⬝ᵥ b = 0}`. -/
theorem eq_lcmvBeamformer_of_isMinOn {M : ℕ} {R_eta : Matrix (Fin M) (Fin M) ℂ}
    {d b h : Fin M → ℂ} (hR : R_eta.PosDef)
    (hC : Function.Injective (constraintPair d b).mulVec)
    (hh : star h ⬝ᵥ d = 1 ∧ star h ⬝ᵥ b = 0)
    (hmin : ∀ w : Fin M → ℂ, star w ⬝ᵥ d = 1 ∧ star w ⬝ᵥ b = 0 →
      beamPowerReal R_eta h ≤ beamPowerReal R_eta w) :
    h = lcmvBeamformer R_eta d b := by
  rw [lcmvBeamformer_def]
  refine eq_lcmvGeneral_of_isMinOn hR hC
    ((conjTranspose_constraintPair_mulVec_eq_iff d b h).mpr hh) fun w hw ↦ ?_
  exact hmin w ((conjTranspose_constraintPair_mulVec_eq_iff d b w).mp hw)

/-- Minimum-variance distortionless response (MVDR) beamformer using the inverse noise covariance
matrix: `h_MVDR = (R_eta⁻¹ d) / (dᴴ R_eta⁻¹ d)`. -/
noncomputable def mvdrBeamformer {M : ℕ} (R_eta : Matrix (Fin M) (Fin M) ℂ)
    (d : Fin M → ℂ) : Fin M → ℂ :=
  (star d ⬝ᵥ (R_eta⁻¹ *ᵥ d))⁻¹ • (R_eta⁻¹ *ᵥ d)

theorem mvdrBeamformer_def {M : ℕ} (R_eta : Matrix (Fin M) (Fin M) ℂ) (d : Fin M → ℂ) :
    mvdrBeamformer R_eta d = (star d ⬝ᵥ (R_eta⁻¹ *ᵥ d))⁻¹ • (R_eta⁻¹ *ᵥ d) := by
  rfl

private lemma injective_mulVec_replicateCol_fin1 {M : ℕ} {d : Fin M → ℂ} (hd : d ≠ 0) :
    Function.Injective (Matrix.replicateCol (Fin 1) d).mulVec := by
  intro u v huv
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hd
  have hfm := congrFun huv m
  simp only [mulVec, dotProduct, Matrix.replicateCol_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton] at hfm
  have h0 : u 0 = v 0 := mul_left_cancel₀ hm hfm
  ext i
  fin_cases i
  exact h0

private lemma conjTranspose_replicateCol_fin1_mulVec_eq {M : ℕ} {d h : Fin M → ℂ}
    (hh : star h ⬝ᵥ d = 1) :
    (Matrix.replicateCol (Fin 1) d)ᴴ *ᵥ h = fun _ ↦ 1 := by
  ext i
  fin_cases i
  have hs := congrArg star hh
  simpa [mulVec, dotProduct, conjTranspose_apply, star_dotProduct, mul_comm] using hs

private lemma mvdrBeamformer_eq_lcmvGeneral {M : ℕ} {R_eta : Matrix (Fin M) (Fin M) ℂ}
    (hR : R_eta.PosDef) {d : Fin M → ℂ} (hd : d ≠ 0) :
    mvdrBeamformer R_eta d =
      lcmvGeneral R_eta (Matrix.replicateCol (Fin 1) d) (fun _ ↦ 1) := by
  let C1 : Matrix (Fin M) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) d
  have hscalar : (C1ᴴ * R_eta⁻¹ * C1) 0 0 = star d ⬝ᵥ (R_eta⁻¹ *ᵥ d) := by
    simp only [C1, Matrix.mul_apply, conjTranspose_apply, Matrix.replicateCol_apply,
      Pi.star_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have hfin1 : (C1ᴴ * R_eta⁻¹ * C1)⁻¹ *ᵥ (fun _ : Fin 1 ↦ (1 : ℂ)) =
      fun _ ↦ (star d ⬝ᵥ (R_eta⁻¹ *ᵥ d))⁻¹ := by
    let _ := (posDef_gram_inv hR (injective_mulVec_replicateCol_fin1 hd)).isUnit.invertible
    have hmul : (C1ᴴ * R_eta⁻¹ * C1) *ᵥ (fun _ : Fin 1 ↦ (star d ⬝ᵥ (R_eta⁻¹ *ᵥ d))⁻¹) =
        fun _ ↦ (1 : ℂ) := by
      ext i
      fin_cases i
      have hne : star d ⬝ᵥ (R_eta⁻¹ *ᵥ d) ≠ 0 := (hR.inv.dotProduct_mulVec_pos hd).ne'
      rw [mulVec, dotProduct, Fin.sum_univ_one]
      simpa [hscalar] using mul_inv_cancel₀ hne
    calc (C1ᴴ * R_eta⁻¹ * C1)⁻¹ *ᵥ (fun _ : Fin 1 ↦ (1 : ℂ))
        = (C1ᴴ * R_eta⁻¹ * C1)⁻¹ *ᵥ ((C1ᴴ * R_eta⁻¹ * C1) *ᵥ
            (fun _ : Fin 1 ↦ (star d ⬝ᵥ (R_eta⁻¹ *ᵥ d))⁻¹)) := by rw [hmul]
      _ = fun _ ↦ (star d ⬝ᵥ (R_eta⁻¹ *ᵥ d))⁻¹ := by
            rw [mulVec_mulVec, inv_mul_of_invertible, one_mulVec]
  rw [lcmvGeneral_def, hfin1]
  have hCd : C1 *ᵥ (fun _ : Fin 1 ↦ (star d ⬝ᵥ (R_eta⁻¹ *ᵥ d))⁻¹) =
      (star d ⬝ᵥ (R_eta⁻¹ *ᵥ d))⁻¹ • d := by
    ext m
    simp [C1, mulVec, dotProduct, mul_comm]
  rw [hCd, mulVec_smul, mvdrBeamformer_def]

/-- `mvdrBeamformer` satisfies the distortionless constraint `hᴴ d = 1`. -/
theorem mvdrBeamformer_distortionless {M : ℕ} {R_eta : Matrix (Fin M) (Fin M) ℂ}
    (hR : R_eta.PosDef) {d : Fin M → ℂ} (hd : d ≠ 0) :
    star (mvdrBeamformer R_eta d) ⬝ᵥ d = 1 := by
  rw [mvdrBeamformer_eq_lcmvGeneral hR hd]
  have hfeas := lcmvGeneral_feasible hR (injective_mulVec_replicateCol_fin1 hd) (fun _ ↦ 1)
  have h0 := congrArg star (congrFun hfeas 0)
  simpa [mulVec, dotProduct, conjTranspose_apply, star_dotProduct, mul_comm] using h0

/-- Closed-form minimum noise power `(Re (dᴴ R_eta⁻¹ d))⁻¹` achieved by `mvdrBeamformer`. -/
theorem beamPowerReal_mvdrBeamformer_eq {M : ℕ} {R_eta : Matrix (Fin M) (Fin M) ℂ}
    (hR : R_eta.PosDef) {d : Fin M → ℂ} (hd : d ≠ 0) :
    beamPowerReal R_eta (mvdrBeamformer R_eta d) = (star d ⬝ᵥ (R_eta⁻¹ *ᵥ d)).re⁻¹ := by
  let _ := hR.isUnit.invertible
  set s : ℂ := star d ⬝ᵥ (R_eta⁻¹ *ᵥ d)
  have hs_real : star s = s := hR.inv.isHermitian.star_dotProduct_mulVec_comm d d
  have hs_pos : 0 < s.re := hR.inv.re_dotProduct_pos hd
  have hs_coe : ((s.re : ℝ) : ℂ) = s := Complex.conj_eq_iff_re.mp hs_real
  have hpow : beamPower R_eta (mvdrBeamformer R_eta d) = s⁻¹ := by
    rw [beamPower_def, mvdrBeamformer_def, star_smul, mulVec_smul, smul_dotProduct,
      dotProduct_smul, mulVec_mulVec, mul_inv_of_invertible, one_mulVec, star_inv₀, hs_real]
    change s⁻¹ • (s⁻¹ • (star (R_eta⁻¹ *ᵥ d) ⬝ᵥ d)) = s⁻¹
    have hcomm : star (R_eta⁻¹ *ᵥ d) ⬝ᵥ d = s := by
      rw [← star_star (star (R_eta⁻¹ *ᵥ d) ⬝ᵥ d), star_dotProduct, star_star]
      simpa [s, dotProduct, mul_comm] using hs_real
    rw [hcomm, smul_eq_mul, smul_eq_mul]
    have hs_ne : s ≠ 0 := fun h0 ↦ hs_pos.ne' (by rw [h0, Complex.zero_re])
    field_simp [hs_ne]
  rw [beamPowerReal_def, hpow, ← hs_coe]
  simp

/-- Optimality of `mvdrBeamformer`: it minimizes `beamPowerReal R_eta h` among all distortionless
filters `hᴴ d = 1`. -/
theorem beamPowerReal_mvdrBeamformer_le {M : ℕ} {R_eta : Matrix (Fin M) (Fin M) ℂ}
    (hR : R_eta.PosDef) {d h : Fin M → ℂ} (hd : d ≠ 0) (hh : star h ⬝ᵥ d = 1) :
    beamPowerReal R_eta (mvdrBeamformer R_eta d) ≤ beamPowerReal R_eta h := by
  rw [mvdrBeamformer_eq_lcmvGeneral hR hd]
  exact beamPowerReal_lcmvGeneral_le hR (injective_mulVec_replicateCol_fin1 hd)
    (conjTranspose_replicateCol_fin1_mulVec_eq hh)

/-- Uniqueness of `mvdrBeamformer` as the global minimizer of `beamPowerReal R_eta` over all
distortionless filters `star h ⬝ᵥ d = 1`. -/
theorem eq_mvdrBeamformer_of_isMinOn {M : ℕ} {R_eta : Matrix (Fin M) (Fin M) ℂ}
    (hR : R_eta.PosDef) {d h : Fin M → ℂ} (hd : d ≠ 0) (hh : star h ⬝ᵥ d = 1)
    (hmin : ∀ w : Fin M → ℂ, star w ⬝ᵥ d = 1 → beamPowerReal R_eta h ≤ beamPowerReal R_eta w) :
    h = mvdrBeamformer R_eta d := by
  have hle₁ : beamPowerReal R_eta h ≤ beamPowerReal R_eta (mvdrBeamformer R_eta d) :=
    hmin (mvdrBeamformer R_eta d) (mvdrBeamformer_distortionless hR hd)
  have hle₂ : beamPowerReal R_eta (mvdrBeamformer R_eta d) ≤ beamPowerReal R_eta h :=
    beamPowerReal_mvdrBeamformer_le hR hd hh
  rw [mvdrBeamformer_eq_lcmvGeneral hR hd]
  refine eq_lcmvGeneral_of_beamPowerReal_eq hR (injective_mulVec_replicateCol_fin1 hd)
    (conjTranspose_replicateCol_fin1_mulVec_eq hh) ?_
  rw [← mvdrBeamformer_eq_lcmvGeneral hR hd]
  exact le_antisymm hle₁ hle₂

/-- Imposing the additional interferer null constraint `hᴴ b = 0` cannot decrease minimum output
noise variance:
`beamPowerReal R_eta (mvdrBeamformer R_eta d) ≤ beamPowerReal R_eta (lcmvBeamformer R_eta d b)`. -/
theorem beamPowerReal_mvdrBeamformer_le_lcmvBeamformer {M : ℕ} {R_eta : Matrix (Fin M) (Fin M) ℂ}
    {d b : Fin M → ℂ} (hR : R_eta.PosDef) (hC : Function.Injective (constraintPair d b).mulVec) :
    beamPowerReal R_eta (mvdrBeamformer R_eta d) ≤
      beamPowerReal R_eta (lcmvBeamformer R_eta d b) := by
  have hd : d ≠ 0 := by
    intro h0
    have hli := (injective_mulVec_constraintPair_iff d b).mp hC 1 0 (by simp [h0])
    exact one_ne_zero hli.1
  exact beamPowerReal_mvdrBeamformer_le hR hd (lcmvBeamformer_distortionless hR hC)

/-- Linearly constrained minimum-power (LCMP) beamformer constructed directly from the observed
covariance matrix `R_y`: `h_LCMP = R_y⁻¹ C (Cᴴ R_y⁻¹ C)⁻¹ [1, 0]ᵀ`. -/
noncomputable def lcmpBeamformer {M : ℕ} (R_y : Matrix (Fin M) (Fin M) ℂ)
    (d b : Fin M → ℂ) : Fin M → ℂ :=
  lcmvGeneral R_y (constraintPair d b) ![1, 0]

theorem lcmpBeamformer_def {M : ℕ} (R_y : Matrix (Fin M) (Fin M) ℂ) (d b : Fin M → ℂ) :
    lcmpBeamformer R_y d b = lcmvGeneral R_y (constraintPair d b) ![1, 0] := by
  rfl

/-- Strict equivalence of LCMP and LCMV under ideal uncorrelated signal-plus-noise covariance:
whenever `R_y = σx • outerSelf d + R_eta` with `0 ≤ σx`, `R_eta.PosDef`, and linearly independent
`(d, b)`, `lcmpBeamformer R_y d b = lcmvBeamformer R_eta d b`. -/
theorem lcmpBeamformer_eq_lcmvBeamformer_of_ideal {M : ℕ} {R_eta : Matrix (Fin M) (Fin M) ℂ}
    {d b : Fin M → ℂ} {σx : ℝ} (hσx : 0 ≤ σx) (hR : R_eta.PosDef)
    (hC : Function.Injective (constraintPair d b).mulVec) :
    lcmpBeamformer ((σx : ℂ) • outerSelf d + R_eta) d b = lcmvBeamformer R_eta d b := by
  set R_y : Matrix (Fin M) (Fin M) ℂ := (σx : ℂ) • outerSelf d + R_eta
  have hRy : R_y.PosDef :=
    Matrix.PosDef.posSemidef_add ((posSemidef_outerSelf d).smul (Complex.zero_le_real.mpr hσx)) hR
  have hpow_rel : ∀ w : Fin M → ℂ, (constraintPair d b)ᴴ *ᵥ w = ![1, 0] →
      beamPowerReal R_y w = σx + beamPowerReal R_eta w := by
    intro w hw
    have hd_one : star w ⬝ᵥ d = 1 := ((conjTranspose_constraintPair_mulVec_eq_iff d b w).mp hw).1
    have hd_star : star d ⬝ᵥ w = 1 := by
      have hs := congrArg star hd_one
      simpa [dotProduct, mul_comm] using hs
    have houter : beamPower (outerSelf d) w = 1 := by
      have hmul : outerSelf d *ᵥ w = d := by
        ext m
        simp only [mulVec, dotProduct, outerSelf_apply, mul_assoc, ← Finset.mul_sum]
        rw [show ∑ i, star (d i) * w i = star d ⬝ᵥ w from rfl, hd_star, mul_one]
      rw [beamPower_def, hmul, hd_one]
    have hsum : beamPower R_y w = (σx : ℂ) * 1 + beamPower R_eta w := by
      simp only [R_y, beamPower_def, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
      rw [show star w ⬝ᵥ (outerSelf d *ᵥ w) = beamPower (outerSelf d) w from rfl, houter]
    rw [beamPowerReal_def, hsum]
    simp [beamPowerReal_def]
  rw [lcmpBeamformer_def, lcmvBeamformer_def]
  symm
  refine eq_lcmvGeneral_of_isMinOn hRy hC (lcmvGeneral_feasible hR hC ![1, 0]) fun w hw ↦ ?_
  rw [hpow_rel _ (lcmvGeneral_feasible hR hC ![1, 0]), hpow_rel w hw]
  exact add_le_add (le_refl σx) (beamPowerReal_lcmvGeneral_le hR hC hw)

/-- Specialization of LCMP/LCMV equivalence to `modeledCM` and `modeledNCM`: under nonnegative
variances and `0 < ε`, `lcmpBeamformer (modeledCM (outerSelf d) ...) d b` coincides identically
with `lcmvBeamformer (modeledNCM ...) d b`. -/
theorem lcmpBeamformer_modeledCM_eq_lcmvBeamformer_modeledNCM {M : ℕ}
    {barRp barRγ : Matrix (Fin M) (Fin M) ℂ} {d b : Fin M → ℂ}
    (hp : barRp.PosSemidef) (hγ : barRγ.PosSemidef)
    {σx σp σγ σv ε : ℝ} (hσx : 0 ≤ σx) (hσp : 0 ≤ σp) (hσγ : 0 ≤ σγ) (hσv : 0 ≤ σv)
    (hε : 0 < ε) (hC : Function.Injective (constraintPair d b).mulVec) :
    lcmpBeamformer (modeledCM (outerSelf d) barRp barRγ σx σp σγ σv ε) d b =
      lcmvBeamformer (modeledNCM barRp barRγ σp σγ σv ε) d b := by
  rw [modeledCM_def]
  exact lcmpBeamformer_eq_lcmvBeamformer_of_ideal hσx
    (posDef_modeledNCM hp hγ hσp hσγ hσv hε) hC

/-! ### 4. Printed MVDR formula counterexample on genuine acoustic steering vectors -/

/-- Uninverted expression `(R_eta d) / (dᴴ R_eta d)` omitting the matrix inverse on `R_eta`. -/
noncomputable def printedMvdrBeamformer {M : ℕ} (R_eta : Matrix (Fin M) (Fin M) ℂ)
    (d : Fin M → ℂ) : Fin M → ℂ :=
  (star d ⬝ᵥ (R_eta *ᵥ d))⁻¹ • (R_eta *ᵥ d)

theorem printedMvdrBeamformer_def {M : ℕ} (R_eta : Matrix (Fin M) (Fin M) ℂ) (d : Fin M → ℂ) :
    printedMvdrBeamformer R_eta d = (star d ⬝ᵥ (R_eta *ᵥ d))⁻¹ • (R_eta *ᵥ d) := by
  rfl

/-- Concrete `2`-sensor linear array counterexample with genuine acoustic steering vectors
`d = steeringVec arr (π / 2) (π / 2) 0` and `b = steeringVec arr (π / 2) π 0`: on the positive
definite modeled noise covariance `R_eta = b bᴴ + I`, `printedMvdrBeamformer` satisfies the
distortionless constraint `hᴴ d = 1` yet attains noise power `7 / 4`, strictly larger than the
minimum `3 / 4` achieved by `mvdrBeamformer`. -/
theorem printedMvdrBeamformer_suboptimal_witness :
    ∃ (arr : SensorArray 2) (R_eta : Matrix (Fin 2) (Fin 2) ℂ) (d b : Fin 2 → ℂ),
      arr.IsLinear ∧
      d = steeringVec arr (Real.pi / 2) (Real.pi / 2) 0 ∧
      b = steeringVec arr (Real.pi / 2) Real.pi 0 ∧
      R_eta = modeledNCM (outerSelf b) 1 1 0 0 1 ∧
      R_eta.PosDef ∧
      star (printedMvdrBeamformer R_eta d) ⬝ᵥ d = 1 ∧
      beamPowerReal R_eta (mvdrBeamformer R_eta d) = 3 / 4 ∧
      beamPowerReal R_eta (printedMvdrBeamformer R_eta d) = 7 / 4 ∧
      beamPowerReal R_eta (mvdrBeamformer R_eta d) <
        beamPowerReal R_eta (printedMvdrBeamformer R_eta d) := by
  let arr : SensorArray 2 := ⟨![⟨0, 0, 0⟩, ⟨1, 0, 0⟩]⟩
  let d : Fin 2 → ℂ := steeringVec arr (Real.pi / 2) (Real.pi / 2) 0
  let b : Fin 2 → ℂ := steeringVec arr (Real.pi / 2) Real.pi 0
  let R_eta : Matrix (Fin 2) (Fin 2) ℂ := modeledNCM (outerSelf b) 1 1 0 0 1
  have harr_lin : arr.IsLinear := by
    rw [SensorArray.isLinear_iff]
    intro m
    fin_cases m <;> simp [arr]
  have hd_val : d = ![1, 1] := by
    ext m
    fin_cases m <;> simp [d, steeringVec_def, arr]
  have hb_val : b = ![1, Complex.I] := by
    ext m
    fin_cases m
    · simp [b, steeringVec_def, arr]
    · change steeringVec arr (Real.pi / 2) Real.pi 0 1 = Complex.I
      rw [steeringVec_def]
      have hphase : -((Real.pi / 2 * (arr.sensors 1).radius *
            Real.cos (Real.pi - (arr.sensors 1).azimuth) *
            Real.cos (0 - (arr.sensors 1).elevation) : ℝ) : ℂ) * Complex.I =
          ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        simp [arr]
      rw [hphase, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
  have hR_pos : R_eta.PosDef :=
    posDef_modeledNCM (posSemidef_outerSelf b) Matrix.PosSemidef.one zero_le_one le_rfl le_rfl
      zero_lt_one
  have hR_eval : R_eta = Matrix.of ![![2, -Complex.I], ![Complex.I, 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R_eta, modeledNCM_def, modeledNCMWith_def, outerSelf_apply, hb_val] <;> ring
  have hRinv_eval : R_eta⁻¹ = ((1 / 3 : ℂ) • Matrix.of ![![2, Complex.I], ![-Complex.I, 2]]) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hR_eval, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> norm_num [Complex.I_sq]
  have hR_d : R_eta *ᵥ d = ![2 - Complex.I, 2 + Complex.I] := by
    ext i
    fin_cases i <;> simp [hR_eval, hd_val, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hd_Rd : star d ⬝ᵥ (R_eta *ᵥ d) = 4 := by
    rw [hR_d, hd_val]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  have hd_Rinv_d : star d ⬝ᵥ (R_eta⁻¹ *ᵥ d) = 4 / 3 := by
    have hRinv_d : R_eta⁻¹ *ᵥ d = ![(2 + Complex.I) / 3, (2 - Complex.I) / 3] := by
      ext i
      fin_cases i <;>
        simp [hRinv_eval, hd_val, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    rw [hRinv_d, hd_val]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  have hfeas : star (printedMvdrBeamformer R_eta d) ⬝ᵥ d = 1 := by
    rw [printedMvdrBeamformer_def, hd_Rd, hR_d, hd_val, star_smul, smul_dotProduct]
    apply Complex.ext <;>
      simp [dotProduct, Fin.sum_univ_two]; norm_num
  have hmvdr : beamPowerReal R_eta (mvdrBeamformer R_eta d) = 3 / 4 := by
    have hd_ne : d ≠ 0 := fun h0 ↦ by simpa [hd_val] using congrFun h0 0
    rw [beamPowerReal_mvdrBeamformer_eq hR_pos hd_ne, hd_Rinv_d]
    norm_num
  have hprint : beamPowerReal R_eta (printedMvdrBeamformer R_eta d) = 7 / 4 := by
    have hRd_R_Rd : star (R_eta *ᵥ d) ⬝ᵥ (R_eta *ᵥ (R_eta *ᵥ d)) = 28 := by
      have hR2d : R_eta *ᵥ (R_eta *ᵥ d) = ![5 - 4 * Complex.I, 5 + 4 * Complex.I] := by
        rw [hR_d, hR_eval]
        ext i
        fin_cases i <;>
          simp [mulVec, dotProduct, Fin.sum_univ_two] <;>
          ring_nf <;> norm_num [Complex.I_sq] <;> ring
      rw [hR2d, hR_d]
      apply Complex.ext <;>
        simp [dotProduct, Fin.sum_univ_two] <;> norm_num
    rw [beamPowerReal_def, beamPower_def, printedMvdrBeamformer_def, hd_Rd, star_smul,
      mulVec_smul, smul_dotProduct, dotProduct_smul, hRd_R_Rd]
    norm_num
  refine ⟨arr, R_eta, d, b, harr_lin, rfl, rfl, rfl, hR_pos, hfeas, hmvdr, hprint, by linarith⟩

end Papers.arxiv_2511_10639
